/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KopS17TMSimulationEvalCore

/-!
# Turing Machine Simulation Theorem (`E_K TIME <= ConsFree(K)`, Kop & Simonsen 2017, Sec. 4)

Self-contained Lean 4 formalization of the Figure 2 stepwise simulation invariant and Theorem 4.8
(`InEKTime K L -> DecidableByConsFreeATRS K L`) for deterministic single-tape Turing machines,
from:
- Cynthia Kop and Jakob Grue Simonsen,
  *"Complexity Hierarchies and Higher-order Cons-free Term Rewriting"*,
  *Logical Methods in Computer Science* (LMCS), Vol. 13(3:8), 2017,
  `doi:10.23638/lmcs-13(3:8)2017`, `arXiv:1611.10334`.

## Contents

1. **Tape and Control-Loop Evaluation (`tm_tapey_step`, `tm_state0_eval`, `tm_statex_step`, `tm_decide_step`):**
   - Stepwise `AppEquiv` evaluation for tape updates, counter decrement, and answer extraction.
2. **Stepwise TM Invariant and Theorem 4.8 (`tm_sim_invariant`, `thm48_tm_sim_equiv`, `thm48_ektime_subset_consFree`):**
   - Inductive invariant matching `tmRun M n (initConfig M x)` for all `n <= P |x| - 1`,
     choice-free reduction equivalence via `redStar_data_iff_semiOutermost`, and the full
     `InEKTime K L -> DecidableByConsFreeATRS K L` inclusion theorem.
-/

set_option autoImplicit false

namespace PNP.KopS17

open PNP.Huet80AbstractRewritingCore

/-! ## Section 3 (cont.): Tape and Control-Loop Evaluation -/

/-- Combined `TypedSubst` and spine lookup helper for `csT :: (nVec ++ pVec ++ extraVals)`. -/
private theorem substOfPairs_cs_np_extra {M : KopTM} {CM : CountingModule}
    {csT : Term (tmSig M CM)} {nVec pVec extraVals : List (Term (tmSig M CM))}
    {extraTys : List (SType TMSort)}
    (hcs : HasType csT (.base (.base .list)))
    (hn : nVec.length = (tmVecTys CM).length)
    (hnT : forall i (hi : i < (tmVecTys CM).length), HasType (nVec[i]'(by rw [hn]; exact hi)) ((tmVecTys CM)[i]'hi))
    (hp : pVec.length = (tmVecTys CM).length)
    (hpT : forall i (hi : i < (tmVecTys CM).length), HasType (pVec[i]'(by rw [hp]; exact hi)) ((tmVecTys CM)[i]'hi))
    (heLen : extraVals.length = extraTys.length)
    (heT : forall i (hi : i < extraTys.length), HasType (extraVals[i]'(by rw [heLen]; exact hi)) (extraTys[i]'hi)) :
    let vt := tmVecTys CM
    let tys := SType.base (TMSort.base .list) :: (vt ++ vt ++ extraTys)
    let vs : List (Var (tmSig M CM)) := mkVars 0 tys
    let vals := csT :: (nVec ++ pVec ++ extraVals)
    let g := substOfPairs (vs.zip vals)
    TypedSubst g /\ g (0, .base (.base .list)) = csT /\
    (mkVars 1 vt).map g = nVec /\ (mkVars (1 + vt.length) vt).map g = pVec /\
    (mkVars (1 + vt.length + vt.length) extraTys).map g = extraVals := by
  intro vt tys vs vals g
  have hlenV : vals.length = vs.length := by
    dsimp only [vals, vs, tys, vt]; simp only [List.length_cons, List.length_append, mkVars_length, hn, hp, heLen]
  have hlenT : vals.length = tys.length := by rw [hlenV]; exact mkVars_length 0 tys
  have hg : TypedSubst g := typedSubst_substOfPairs (fun p hpM => by
    match List.mem_iff_getElem.mp hpM with
    | Exists.intro idx (Exists.intro hidx ep) =>
      have hia : idx < tys.length := by
        dsimp only [vs] at hidx; rw [List.length_zip, hlenV, Nat.min_self, mkVars_length] at hidx; exact hidx
      rw [<- ep, List.getElem_zip]
      have hsnd : (vs[idx]'(by dsimp only [vs]; rw [mkVars_length]; exact hia)).2 = tys[idx]'hia :=
        congrArg Prod.snd (getElem_mkVars 0 tys idx (by rw [mkVars_length]; exact hia))
      rw [hsnd]
      cases idx with
      | zero => exact hcs
      | succ k =>
        let a := vt.length
        have hk : k < a + a + extraTys.length := by
          simpa only [tys, List.length_cons, List.length_append, a] using Nat.lt_of_succ_lt_succ hia
        simp only [vals, tys, List.getElem_cons_succ]
        cases Nat.lt_or_ge k (a + a) with
        | inl hlt2 =>
          have hlt2_v : k < (nVec ++ pVec).length := by rw [List.length_append, hn, hp]; exact hlt2
          have hlt2_t : k < (vt ++ vt).length := by rw [List.length_append]; exact hlt2
          rw [List.getElem_append_left hlt2_v, List.getElem_append_left hlt2_t]
          cases Nat.lt_or_ge k a with
          | inl hka =>
            have hka_v : k < nVec.length := by rw [hn]; exact hka
            have hka_t : k < vt.length := hka
            rw [List.getElem_append_left hka_v, List.getElem_append_left hka_t]; exact hnT k hka
          | inr hge =>
            have hge_v : nVec.length <= k := by rw [hn]; exact hge
            have hge_t : vt.length <= k := hge
            rw [List.getElem_append_right hge_v, List.getElem_append_right hge_t]; simp only [hn]
            exact hpT (k - a) (Nat.sub_lt_left_of_lt_add hge hlt2)
        | inr hge2 =>
          have hge2_v : (nVec ++ pVec).length <= k := by rw [List.length_append, hn, hp]; exact hge2
          have hge2_t : (vt ++ vt).length <= k := by rw [List.length_append]; exact hge2
          rw [List.getElem_append_right hge2_v, List.getElem_append_right hge2_t]
          simp only [List.length_append, hn, hp]
          exact heT (k - (a + a)) (Nat.sub_lt_left_of_lt_add hge2 hk))
  have hmapAll : vs.map g = vals := map_substOfPairs_zip (noDup_mkVars 0 tys) hlenV
  have htail := (List.cons.inj hmapAll).2
  dsimp only [vs, tys, vals] at htail
  rw [mkVars_append 1 (vt ++ vt) extraTys, List.map_append] at htail
  have hnp_e := List.append_inj htail
    (by rw [List.length_map, mkVars_length, List.length_append, List.length_append, hn, hp])
  have hnp0 := hnp_e.1
  rw [mkVars_append 1 vt vt, List.map_append] at hnp0
  have hnp := List.append_inj hnp0 (by rw [List.length_map, mkVars_length]; exact hn.symm)
  refine And.intro hg (And.intro (List.cons.inj hmapAll).1 (And.intro hnp.1 (And.intro hnp.2 ?_)))
  simpa only [List.length_append, Nat.add_assoc] using hnp_e.2

/-- Observational equivalence step for `tapey`: returns `w` on `action`, or calls `tape` on `NA`/`endTr`. -/
private theorem tm_tapey_step {M : KopTM} {CM : CountingModule}
    {csT trTerm : Term (tmSig M CM)} {nVec pVec : List (Term (tmSig M CM))} {v : TMTransVal M}
    (hcs : HasType csT (.base (.base .list)))
    (hn : nVec.length = (tmVecTys CM).length)
    (hnT : forall i (hi : i < (tmVecTys CM).length), HasType (nVec[i]'(by rw [hn]; exact hi)) ((tmVecTys CM)[i]'hi))
    (hp : pVec.length = (tmVecTys CM).length)
    (hpT : forall i (hi : i < (tmVecTys CM).length), HasType (pVec[i]'(by rw [hp]; exact hi)) ((tmVecTys CM)[i]'hi))
    (htr : EvalOnly (FinATRS.mk (tmAllRules M CM)).toRuleSet trTerm (v.toTerm CM)) :
    AppEquiv (FinATRS.mk (tmAllRules M CM)).toRuleSet
      (Term.mkApps (.sym (.defn .tapey : TMSym M CM)) (csT :: (nVec ++ pVec ++ [trTerm])))
      (match v with
       | .act w _ _ => tmSymTerm M CM w
       | .na | .endTr _ => Term.mkApps (.sym (.defn .tape : TMSym M CM)) (csT :: (nVec ++ pVec))) := by
  let S := tmSig M CM; let R := (FinATRS.mk (tmAllRules M CM)).toRuleSet
  let vt := tmVecTys CM; let a := vt.length
  let sList : SType TMSort := .base (.base .list); let sSymb : SType TMSort := .base (.base .symb)
  let sDir : SType TMSort := .base .dir; let sState : SType TMSort := .base .state
  let sArgs := csT :: (nVec ++ pVec ++ [trTerm])
  let nTs : List (Term S) := (mkVars 1 vt).map Term.var; let pTs : List (Term S) := (mkVars (1 + a) vt).map Term.var
  have hArgsLen : sArgs.length = a + (a + 1) + 1 := by
    dsimp only [sArgs, a, vt]
    simp only [List.length_cons, List.length_append, List.length_nil, Nat.zero_add, hn, hp, Nat.add_assoc]
  have hpatLen : forall pat : Term S, (.var (0, sList) :: (nTs ++ pTs ++ [pat])).length = a + (a + 1) + 1 :=
    fun pat => by
      dsimp only [nTs, pTs, a, vt]
      simp only [List.length_cons, List.length_append, List.length_map, mkVars_length,
        List.length_nil, Nat.zero_add, Nat.add_assoc]
  have harity : forall pats' rhs',
      R (Rule.mk (Term.mkApps (.sym (.defn .tapey : TMSym M CM)) pats') rhs') -> pats'.length = a + (a + 1) + 1 := by
    intro pats' rhs' hm'; have ho := tmOwn_allowed_of_mem (d := .tapey) hm'; unfold TMAllowed at ho
    rcases ho with e | e | e <;> (injection e with hl _; rw [(Term.mkApps_sym_inj hl).2]; exact hpatLen _)
  have hlastIdx : a + a + 1 < a + (a + 1) + 1 :=
    Nat.succ_lt_succ (Nat.add_lt_add_left (Nat.lt_succ_self a) a)
  have hvarPrefix : forall (pat : Term S) {g' : Subst S}
      (hlp : (.var (0, sList) :: (nTs ++ pTs ++ [pat])).length = a + (a + 1) + 1)
      (hv : forall j (hj : j < (.var (0, sList) :: (nTs ++ pTs ++ [pat])).length) w,
        (.var (0, sList) :: (nTs ++ pTs ++ [pat]))[j]'hj = .var w ->
        sArgs[j]'(by rw [hArgsLen, <- hlp]; exact hj) = g' w),
      g' (0, sList) = csT /\ (mkVars 1 vt).map g' = nVec /\ (mkVars (1 + a) vt).map g' = pVec := by
    intro pat g' hlp hv
    refine And.intro (hv 0 (Nat.zero_lt_succ _) (0, sList) rfl).symm (And.intro ?_ ?_)
    . refine List.ext_getElem (by rw [List.length_map, mkVars_length]; exact hn.symm) (fun i hi _ => ?_)
      have hia : i < a := by rw [List.length_map, mkVars_length] at hi; exact hi
      have hidx : i + 1 < (.var (0, sList) :: (nTs ++ pTs ++ [pat])).length := by
        rw [hlp]; exact Nat.succ_lt_succ (Nat.lt_of_lt_of_le hia (Nat.le_add_right a (a + 1)))
      have hpatE : (.var (0, sList) :: (nTs ++ pTs ++ [pat]))[i + 1]'hidx =
          .var ((mkVars 1 vt)[i]'(by rw [mkVars_length]; exact hia)) := by
        dsimp only [nTs, pTs]
        rw [List.getElem_cons_succ, List.getElem_append_left
          (by simp only [List.length_append, List.length_map, mkVars_length]
              exact Nat.lt_of_lt_of_le hia (Nat.le_add_right a a))]
        rw [List.getElem_append_left (by simp only [List.length_map, mkVars_length]; exact hia), List.getElem_map]
      have hvarE := hv (i + 1) hidx _ hpatE
      have hargE : sArgs[i + 1]'(by rw [hArgsLen, <- hlp]; exact hidx) = nVec[i]'(by rw [hn]; exact hia) := by
        dsimp only [sArgs]
        rw [List.getElem_cons_succ, List.getElem_append_left
          (by rw [List.length_append, hn, hp]; exact Nat.lt_of_lt_of_le hia (Nat.le_add_right a a))]
        rw [List.getElem_append_left (by rw [hn]; exact hia)]
      rw [List.getElem_map, <- hvarE, hargE]
    . refine List.ext_getElem (by rw [List.length_map, mkVars_length]; exact hp.symm) (fun j hj _ => ?_)
      have hja : j < a := by rw [List.length_map, mkVars_length] at hj; exact hj
      have hidx : a + j + 1 < (.var (0, sList) :: (nTs ++ pTs ++ [pat])).length := by
        rw [hlp]; exact Nat.succ_lt_succ (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hja (Nat.le_succ a)) a)
      have hpatE : (.var (0, sList) :: (nTs ++ pTs ++ [pat]))[a + j + 1]'hidx =
          .var ((mkVars (1 + a) vt)[j]'(by rw [mkVars_length]; exact hja)) := by
        dsimp only [nTs, pTs]
        rw [List.getElem_cons_succ, List.getElem_append_left
          (by simp only [List.length_append, List.length_map, mkVars_length]; exact Nat.add_lt_add_left hja a)]
        rw [List.getElem_append_right (by simp only [List.length_map, mkVars_length, a]; exact Nat.le_add_right a j)]
        simp only [List.length_map, mkVars_length, a, Nat.add_sub_cancel_left, List.getElem_map]
      have hvarE := hv (a + j + 1) hidx _ hpatE
      have hargE : sArgs[a + j + 1]'(by rw [hArgsLen, <- hlp]; exact hidx) = pVec[j]'(by rw [hp]; exact hja) := by
        dsimp only [sArgs]
        rw [List.getElem_cons_succ, List.getElem_append_left
          (by rw [List.length_append, hn, hp]; exact Nat.add_lt_add_left hja a)]
        rw [List.getElem_append_right (by rw [hn]; exact Nat.le_add_right a j)]
        simp only [hn, a, vt, Nat.add_sub_cancel_left]
      rw [List.getElem_map, <- hvarE, hargE]
  have hmatchLast : forall (pat : Term S) {g' : Subst S}
      (hlp : (.var (0, sList) :: (nTs ++ pTs ++ [pat])).length = a + (a + 1) + 1)
      (hnp : Not (Exists fun w => pat = .var w))
      (hnv' : forall j (hj : j < (.var (0, sList) :: (nTs ++ pTs ++ [pat])).length),
        Not (Exists fun w => (.var (0, sList) :: (nTs ++ pTs ++ [pat]))[j]'hj = .var w) ->
        IsData (((.var (0, sList) :: (nTs ++ pTs ++ [pat]))[j]'hj).subst g') /\
        SemiOutermost R (sArgs[j]'(by rw [hArgsLen, <- hlp]; exact hj))
            (((.var (0, sList) :: (nTs ++ pTs ++ [pat]))[j]'hj).subst g')),
      pat.subst g' = v.toTerm CM := by
    intro pat g' hlp hnp hnv'
    have hpatL : (.var (0, sList) :: (nTs ++ pTs ++ [pat]))[a + a + 1]'(by rw [hlp]; exact hlastIdx) = pat := by
      dsimp only [nTs, pTs]; rw [List.getElem_cons_succ, List.getElem_append_right
        (by simp only [List.length_append, List.length_map, mkVars_length, a, Nat.le_refl])]
      simp only [List.length_append, List.length_map, mkVars_length, a, Nat.sub_self, List.getElem_cons_zero]
    have hargL : sArgs[a + a + 1]'(by rw [hArgsLen]; exact hlastIdx) = trTerm := by
      dsimp only [sArgs]; rw [List.getElem_cons_succ, List.getElem_append_right
        (by simp only [List.length_append, hn, hp, a, vt, Nat.le_refl])]
      simp only [List.length_append, hn, hp, a, vt, Nat.sub_self, List.getElem_cons_zero]
    have hso := hnv' (a + a + 1) (by rw [hlp]; exact hlastIdx) (fun hex =>
      match hex with | Exists.intro w hw => hnp (Exists.intro w (by rw [<- hpatL]; exact hw)))
    rw [hpatL] at hso; have hso' : IsData (pat.subst g') /\ SemiOutermost R trTerm (pat.subst g') := by
      simpa only [hargL] using hso
    exact (htr.2 _ hso'.1).mp hso'.2
  have huniqCommon : forall (pats' : List (Term S)) (rhs' : Term S) (g' : Subst S)
      (hlp : pats'.length = a + (a + 1) + 1),
      R (Rule.mk (Term.mkApps (.sym (.defn .tapey : TMSym M CM)) pats') rhs') -> TypedSubst g' ->
      (forall j (hj : j < pats'.length) w, pats'[j]'hj = .var w ->
        sArgs[j]'(by rw [hArgsLen, <- hlp]; exact hj) = g' w) ->
      (forall j (hj : j < pats'.length), Not (Exists fun w => pats'[j]'hj = .var w) ->
        IsData ((pats'[j]'hj).subst g') /\
        SemiOutermost R (sArgs[j]'(by rw [hArgsLen, <- hlp]; exact hj)) ((pats'[j]'hj).subst g')) ->
      rhs'.subst g' = (match v with
        | .act w _ _ => tmSymTerm M CM w
        | .na | .endTr _ => Term.mkApps (.sym (.defn .tape : TMSym M CM)) (csT :: (nVec ++ pVec))) := by
    intro pats' rhs' g' hlp hm' _ hv' hnv'
    have ho := tmOwn_allowed_of_mem (d := .tapey) hm'; unfold TMAllowed at ho
    rcases ho with e | e | e <;> (injection e with hl hr; have hpeq := (Term.mkApps_sym_inj hl).2; subst hpeq; subst hr)
    . have hmL := hmatchLast _ hlp
        (fun hex => match hex with | Exists.intro _ hw => by simp only [Term.mkApps] at hw; cases hw) hnv'
      cases v with
      | na | endTr _ => cases hmL
      | act w d q =>
        simp only [TMTransVal.toTerm, mkVars, List.map_cons, List.map_nil, Term.mkApps] at hmL
        exact (Term.app.inj (Term.app.inj (Term.app.inj hmL).1).1).2
    . have hmL := hmatchLast (.sym (.ctor .na : TMSym M CM)) hlp
        (fun hex => match hex with | Exists.intro _ hw => by cases hw) hnv'
      cases v with
      | act _ _ _ | endTr _ => cases hmL
      | na =>
        have hpfx := hvarPrefix _ hlp hv'
        have hmn : nTs.map (Term.subst g') = nVec := by
          rw [show nTs = (mkVars 1 vt).map Term.var from rfl, map_subst_var_mkVars]; exact hpfx.2.1
        have hmp : pTs.map (Term.subst g') = pVec := by
          rw [show pTs = (mkVars (1 + a) vt).map Term.var from rfl, map_subst_var_mkVars]; exact hpfx.2.2
        change (Term.mkApps (.sym (.defn .tape : TMSym M CM)) (Term.var (0, sList) :: (nTs ++ pTs))).subst g' = _
        simp only [Term.subst_mkApps, Term.subst, List.map_cons, List.map_append, hpfx.1, hmn, hmp]
    . have hmL := hmatchLast _ hlp
        (fun hex => match hex with | Exists.intro _ hw => by simp only [Term.mkApps] at hw; cases hw) hnv'
      cases v with
      | na | act _ _ _ => cases hmL
      | endTr q =>
        have hpfx := hvarPrefix _ hlp hv'
        have hmn : nTs.map (Term.subst g') = nVec := by
          rw [show nTs = (mkVars 1 vt).map Term.var from rfl, map_subst_var_mkVars]; exact hpfx.2.1
        have hmp : pTs.map (Term.subst g') = pVec := by
          rw [show pTs = (mkVars (1 + a) vt).map Term.var from rfl, map_subst_var_mkVars]; exact hpfx.2.2
        change (Term.mkApps (.sym (.defn .tape : TMSym M CM)) (Term.var (0, sList) :: (nTs ++ pTs))).subst g' = _
        simp only [Term.subst_mkApps, Term.subst, List.map_cons, List.map_append, hpfx.1, hmn, hmp]
  have hmemCore : forall i (hi : i < 16), R ((tmOwnRules M CM)[i]'(tmOwn_lt hi)) :=
    fun i hi => List.mem_append_right _ (List.getElem_mem (tmOwn_lt hi))
  have hpatBase : forall (pat : Term S), IsPattern pat ->
      forall p, Membership.mem (.var (0, sList) :: (nTs ++ pTs ++ [pat])) p -> IsPattern p := fun pat hp0 p hpM => by
    rcases List.mem_cons.mp hpM with rfl | hpM; exact IsPattern.var _
    rcases List.mem_append.mp hpM with hpNP | hpL
    . rcases List.mem_append.mp hpNP with hpN | hpP
      . match List.mem_map.mp hpN with | Exists.intro w (And.intro _ e) => rw [<- e]; exact IsPattern.var w
      . match List.mem_map.mp hpP with | Exists.intro w (And.intro _ e) => rw [<- e]; exact IsPattern.var w
    . rcases List.mem_cons.mp hpL with rfl | hn; exact hp0; exact False.elim (List.not_mem_nil hn)
  have hvarBase : forall (pat : Term S) (g : Subst S),
      (forall w, pat = .var w -> False) ->
      g (0, sList) = csT -> (mkVars 1 vt).map g = nVec -> (mkVars (1 + a) vt).map g = pVec ->
      forall i (hi : i < (.var (0, sList) :: (nTs ++ pTs ++ [pat])).length) w,
        (.var (0, sList) :: (nTs ++ pTs ++ [pat]))[i]'hi = .var w ->
        sArgs[i]'(by rw [hArgsLen, <- hpatLen pat]; exact hi) = g w := by
    intro pat g hnp hg0 hgN hgP i hi w hw
    cases i with
    | zero => injection hw with e; subst e; exact hg0.symm
    | succ k =>
      have hk : k < a + a + 1 := by rw [hpatLen pat, Nat.add_assoc] at hi; exact Nat.lt_of_succ_lt_succ hi
      cases Nat.lt_or_ge k (a + a) with
      | inl hlt2 =>
        have hlt2_p : k < (nTs ++ pTs).length := by
          simp only [nTs, pTs, List.length_append, List.length_map, mkVars_length, a]; exact hlt2
        have hlt2_v : k < (nVec ++ pVec).length := by simp only [List.length_append, hn, hp]; exact hlt2
        rw [List.getElem_cons_succ, List.getElem_append_left hlt2_p] at hw
        dsimp only [sArgs]; rw [List.getElem_cons_succ, List.getElem_append_left hlt2_v]
        cases Nat.lt_or_ge k a with
        | inl hka =>
          have hka_n : k < nTs.length := by simp only [nTs, List.length_map, mkVars_length]; exact hka
          have hka_v : k < nVec.length := by rw [hn]; exact hka
          rw [List.getElem_append_left hka_n] at hw
          simp only [nTs, List.getElem_map] at hw; injection hw with e; subst e
          rw [List.getElem_append_left hka_v]
          have hget := congrArg (fun l => l[k]?) hgN
          rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [mkVars_length]; exact hka),
            List.getElem?_eq_getElem (by rw [hn]; exact hka)] at hget
          exact (Option.some.inj hget).symm
        | inr hge =>
          have hge_n : nTs.length <= k := by simp only [nTs, List.length_map, mkVars_length]; exact hge
          have hge_v : nVec.length <= k := by rw [hn]; exact hge
          have hka2 : k - a < a := Nat.sub_lt_left_of_lt_add hge hlt2
          rw [List.getElem_append_right hge_n] at hw
          simp only [nTs, pTs, List.length_map, mkVars_length, a, List.getElem_map] at hw
          injection hw with e; subst e
          rw [List.getElem_append_right hge_v]; simp only [hn]
          have hget := congrArg (fun l => l[k - a]?) hgP
          rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [mkVars_length]; exact hka2),
            List.getElem?_eq_getElem (by rw [hp]; exact hka2)] at hget
          exact (Option.some.inj hget).symm
      | inr hge2 =>
        have heq0 : k - (a + a) = 0 :=
          Nat.le_antisymm (Nat.le_of_lt_succ (Nat.sub_lt_left_of_lt_add hge2 hk)) (Nat.zero_le _)
        have hge2_p : (nTs ++ pTs).length <= k := by
          simp only [nTs, pTs, List.length_append, List.length_map, mkVars_length, a]; exact hge2
        rw [List.getElem_cons_succ, List.getElem_append_right hge2_p] at hw
        simp only [nTs, pTs, List.length_append, List.length_map, mkVars_length, a, heq0, List.getElem_cons_zero] at hw
        exact False.elim (hnp w hw)
  have hnvBase : forall (pat : Term S) (g : Subst S), pat.subst g = v.toTerm CM ->
      forall i (hi : i < (.var (0, sList) :: (nTs ++ pTs ++ [pat])).length),
        Not (Exists fun w => (.var (0, sList) :: (nTs ++ pTs ++ [pat]))[i]'hi = .var w) ->
        EvalOnly R (sArgs[i]'(by rw [hArgsLen, <- hpatLen pat]; exact hi))
          (((.var (0, sList) :: (nTs ++ pTs ++ [pat]))[i]'hi).subst g) := by
    intro pat g hpeq i hi hnv
    cases i with
    | zero => exact False.elim (hnv (Exists.intro _ rfl))
    | succ k =>
      have hk : k < a + a + 1 := by rw [hpatLen pat, Nat.add_assoc] at hi; exact Nat.lt_of_succ_lt_succ hi
      cases Nat.lt_or_ge k (a + a) with
      | inl hlt2 =>
        have hlt2_p : k < (nTs ++ pTs).length := by
          simp only [nTs, pTs, List.length_append, List.length_map, mkVars_length, a]; exact hlt2
        cases Nat.lt_or_ge k a with
        | inl hka =>
          exact False.elim (hnv (Exists.intro _ (by
            rw [List.getElem_cons_succ, List.getElem_append_left hlt2_p,
              List.getElem_append_left (by simp only [nTs, List.length_map, mkVars_length]; exact hka),
              List.getElem_map])))
        | inr hge =>
          exact False.elim (hnv (Exists.intro _ (by
            rw [List.getElem_cons_succ, List.getElem_append_left hlt2_p,
              List.getElem_append_right (by simp only [nTs, List.length_map, mkVars_length]; exact hge),
              List.getElem_map])))
      | inr hge2 =>
        have heq0 : k - (a + a) = 0 :=
          Nat.le_antisymm (Nat.le_of_lt_succ (Nat.sub_lt_left_of_lt_add hge2 hk)) (Nat.zero_le _)
        have hge2_p : (nTs ++ pTs).length <= k := by
          simp only [nTs, pTs, List.length_append, List.length_map, mkVars_length, a]; exact hge2
        have hge2_v : (nVec ++ pVec).length <= k := by simp only [List.length_append, hn, hp]; exact hge2
        have hpL1 : (.var (0, sList) :: (nTs ++ pTs ++ [pat]))[k + 1]'hi = pat := by
          rw [List.getElem_cons_succ, List.getElem_append_right hge2_p]
          simp only [nTs, pTs, List.length_append, List.length_map, mkVars_length, a, heq0, List.getElem_cons_zero]
        have hsL1 : sArgs[k + 1]'(by rw [hArgsLen, <- hpatLen pat]; exact hi) = trTerm := by
          dsimp only [sArgs]; rw [List.getElem_cons_succ, List.getElem_append_right hge2_v]
          simp only [List.length_append, hn, hp, a, vt, heq0, List.getElem_cons_zero]
        rw [hpL1, hsL1, hpeq]; exact htr
  cases v with
  | act w d q =>
    let extraVals : List (Term S) := [tmSymTerm M CM w, tmDirTerm M CM d, .sym (.ctor (.state q))]
    have hsp := substOfPairs_cs_np_extra (extraTys := [sSymb, sDir, sState]) (extraVals := extraVals)
      hcs hn hnT hp hpT rfl (fun k hk => by
        cases k with
        | zero =>
          dsimp only [extraVals]; unfold tmSymTerm HasType Term.typeOf?
          exact congrArg some (tmSymCtor_type M CM w)
        | succ j => cases j with
          | zero => cases d <;> rfl
          | succ m => cases m with
            | zero => rfl
            | succ _ =>
              exact False.elim (Nat.not_lt_zero _
                (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)))))
    let vsA : List (Var S) := mkVars 0 (sList :: (vt ++ vt ++ [sSymb, sDir, sState]))
    let g := substOfPairs (vsA.zip (csT :: (nVec ++ pVec ++ extraVals)))
    have hgE := hsp.2.2.2.2; have h2a : 1 + 2 * a = 1 + a + a := by rw [Nat.two_mul, Nat.add_assoc]
    have hgE0 : g (1 + 2 * a, sSymb) = tmSymTerm M CM w := by rw [h2a]; exact (List.cons.inj hgE).1
    have hgE1 : g (1 + 2 * a + 1, sDir) = tmDirTerm M CM d := by rw [h2a]; exact (List.cons.inj (List.cons.inj hgE).2).1
    have hgE2 : g (1 + 2 * a + 2, sState) = .sym (.ctor (.state q)) := by
      rw [h2a]; exact (List.cons.inj (List.cons.inj (List.cons.inj hgE).2).2).1
    let trActionPat : Term S := Term.mkApps (.sym (.ctor .action : TMSym M CM))
      ((mkVars (1 + 2 * a) [sSymb, sDir, sState]).map Term.var)
    have hpatAct : IsPattern trActionPat := IsPattern.ctor (sig := S) (.ctor .action) _ .trans rfl
      (hasType_mkApps_of_foldr (sig := S) (tys := [sSymb, sDir, sState]) rfl
          (by simp only [List.length_map, mkVars_length])
        (fun i hi => by
          cases i with
          | zero => rfl
          | succ j => cases j with
            | zero => rfl
            | succ m => cases m with
              | zero => rfl
              | succ _ =>
                exact False.elim (Nat.not_lt_zero _
                  (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi))))))
      (fun p hpM => by
        match List.mem_map.mp hpM with
        | Exists.intro w (And.intro _ e) => rw [<- e]; exact IsPattern.var w)
    have hpeqAct : trActionPat.subst g = TMTransVal.toTerm CM (.act w d q) := by
      dsimp only [trActionPat, TMTransVal.toTerm]
      simp only [Term.subst_mkApps, Term.subst, mkVars, List.map_cons, List.map_nil, hgE0, hgE1, hgE2]
    have hstep := appEquiv_of_matched_rule (sig := S) (R := R) (f := .defn .tapey) rfl
      (hmemCore 6 (by decide)) (hpatBase trActionPat hpatAct) (hArgsLen.trans (hpatLen _).symm)
      hsp.1 (hvarBase trActionPat g (fun _ h => by simp only [trActionPat, Term.mkApps] at h; cases h)
        hsp.2.1 hsp.2.2.1 hsp.2.2.2.1)
      (hnvBase trActionPat g hpeqAct) (fun p' r' hm' => (harity p' r' hm').trans (hpatLen _).symm)
      (fun p' r' g' hlp hm' hgt' hv' hnv' => by
        have hu := huniqCommon p' r' g' (by rw [hlp, hpatLen]) hm' hgt' hv' hnv'
        change r'.subst g' = g (1 + 2 * a, sSymb)
        rw [hgE0]; exact hu)
    change AppEquiv R _ (g (1 + 2 * a, sSymb)) at hstep
    rw [hgE0] at hstep; exact hstep
  | na =>
    have hsp := substOfPairs_cs_np_extra (extraTys := []) (extraVals := []) hcs hn hnT hp hpT rfl
      (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
    let vsN : List (Var S) := mkVars 0 (sList :: (vt ++ vt ++ []))
    let g := substOfPairs (vsN.zip (csT :: (nVec ++ pVec ++ [])))
    have hg0' : g (0, sList) = csT := hsp.2.1
    have hmn : nTs.map (Term.subst g) = nVec := by
      rw [show nTs = (mkVars 1 vt).map Term.var from rfl, map_subst_var_mkVars]; exact hsp.2.2.1
    have hmp : pTs.map (Term.subst g) = pVec := by
      rw [show pTs = (mkVars (1 + a) vt).map Term.var from rfl, map_subst_var_mkVars]; exact hsp.2.2.2.1
    have hrhsTape : (Term.mkApps (.sym (.defn .tape : TMSym M CM)) (.var (0, sList) :: (nTs ++ pTs))).subst g =
        Term.mkApps (.sym (.defn .tape : TMSym M CM)) (csT :: (nVec ++ pVec)) := by
      simp only [Term.subst_mkApps, Term.subst, List.map_cons, List.map_append, hg0', hmn, hmp]
    have hstep := appEquiv_of_matched_rule (sig := S) (R := R) (f := .defn .tapey) rfl
      (hmemCore 7 (by decide)) (hpatBase _ (TMTransVal.toTerm_isData CM .na).1)
      (hArgsLen.trans (hpatLen _).symm) hsp.1
      (hvarBase _ g (fun _ h => by cases h) hsp.2.1 hsp.2.2.1 hsp.2.2.2.1)
      (hnvBase _ g rfl) (fun p' r' hm' => (harity p' r' hm').trans (hpatLen _).symm)
      (fun p' r' g' hlp hm' hgt' hv' hnv' =>
        (huniqCommon p' r' g' (by rw [hlp, hpatLen]) hm' hgt' hv' hnv').trans hrhsTape.symm)
    change AppEquiv R _ ((Term.mkApps (.sym (.defn .tape : TMSym M CM))
        (.var (0, sList) :: (nTs ++ pTs))).subst g) at hstep
    rw [hrhsTape] at hstep; exact hstep
  | endTr q =>
    have hsp := substOfPairs_cs_np_extra (extraTys := [sState]) (extraVals := [.sym (.ctor (.state q))])
      hcs hn hnT hp hpT rfl (fun k hk => by
        cases k with | zero => rfl | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hk)))
    let vsE : List (Var S) := mkVars 0 (sList :: (vt ++ vt ++ [sState]))
    let g := substOfPairs (vsE.zip (csT :: (nVec ++ pVec ++ [.sym (.ctor (.state q))])))
    have h2a : 1 + 2 * a = 1 + a + a := by rw [Nat.two_mul, Nat.add_assoc]
    have hgQ : g (1 + 2 * a, sState) = .sym (.ctor (.state q)) := by rw [h2a]; exact (List.cons.inj hsp.2.2.2.2).1
    let trEndPat : Term S := Term.mkApps (.sym (.ctor .endTr : TMSym M CM)) ((mkVars (1 + 2 * a) [sState]).map Term.var)
    have hpatEnd : IsPattern trEndPat := IsPattern.ctor (sig := S) (.ctor .endTr) _ .trans rfl
      (hasType_mkApps_of_foldr (sig := S) (tys := [sState]) rfl (by simp only [List.length_map, mkVars_length])
        (fun i hi => by
          cases i with
          | zero => rfl
          | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hi))))
      (fun p hpM => by
        match List.mem_map.mp hpM with
        | Exists.intro w (And.intro _ e) => rw [<- e]; exact IsPattern.var w)
    have hpeqEnd : trEndPat.subst g = TMTransVal.toTerm CM (.endTr q) := by
      dsimp only [trEndPat, TMTransVal.toTerm]; simp only [Term.subst_mkApps, Term.subst, mkVars, List.map_cons,
          List.map_nil, hgQ]
    have hg0' : g (0, sList) = csT := hsp.2.1
    have hmn : nTs.map (Term.subst g) = nVec := by
      rw [show nTs = (mkVars 1 vt).map Term.var from rfl, map_subst_var_mkVars]; exact hsp.2.2.1
    have hmp : pTs.map (Term.subst g) = pVec := by
      rw [show pTs = (mkVars (1 + a) vt).map Term.var from rfl, map_subst_var_mkVars]; exact hsp.2.2.2.1
    have hrhsTape : (Term.mkApps (.sym (.defn .tape : TMSym M CM)) (.var (0, sList) :: (nTs ++ pTs))).subst g =
        Term.mkApps (.sym (.defn .tape : TMSym M CM)) (csT :: (nVec ++ pVec)) := by
      simp only [Term.subst_mkApps, Term.subst, List.map_cons, List.map_append, hg0', hmn, hmp]
    have hstep := appEquiv_of_matched_rule (sig := S) (R := R) (f := .defn .tapey) rfl
      (hmemCore 8 (by decide)) (hpatBase trEndPat hpatEnd) (hArgsLen.trans (hpatLen _).symm)
      hsp.1 (hvarBase trEndPat g (fun _ h => by simp only [trEndPat, Term.mkApps] at h; cases h)
        hsp.2.1 hsp.2.2.1 hsp.2.2.2.1)
      (hnvBase trEndPat g hpeqEnd) (fun p' r' hm' => (harity p' r' hm').trans (hpatLen _).symm)
      (fun p' r' g' hlp hm' hgt' hv' hnv' =>
        (huniqCommon p' r' g' (by rw [hlp, hpatLen]) hm' hgt' hv' hnv').trans hrhsTape.symm)
    change AppEquiv R _ ((Term.mkApps (.sym (.defn .tape : TMSym M CM))
        (.var (0, sList) :: (nTs ++ pTs))).subst g) at hstep
    rw [hrhsTape] at hstep; exact hstep

/-- Shared `AppEquiv` step for single-rule all-variable `(csT :: (nVec ++ pVec))` `tmOwnRules`. -/
private theorem tm_np_varRule_equiv {M : KopTM} {CM : CountingModule}
    {d : TMOwnDef} {i : Nat} (hi : i < 16)
    (hlhs : ((tmOwnRules M CM)[i]'(tmOwn_lt hi)).lhs = Term.mkApps (.sym (.defn d : TMSym M CM))
      (.var (0, (.base (.base .list) : SType TMSort)) :: ((mkVars 1 (tmVecTys CM)).map Term.var ++
        (mkVars (1 + (tmVecTys CM).length) (tmVecTys CM)).map Term.var)))
    (hmem_eq : forall pats' rhs',
      (FinATRS.mk (tmAllRules M CM)).toRuleSet (Rule.mk (Term.mkApps (.sym (.defn d : TMSym M CM)) pats') rhs') ->
      Rule.mk (Term.mkApps (.sym (.defn d : TMSym M CM)) pats') rhs' = (tmOwnRules M CM)[i]'(tmOwn_lt hi))
    {csT : Term (tmSig M CM)} {nVec pVec : List (Term (tmSig M CM))}
    (hcs : HasType csT (.base (.base .list)))
    (hn : nVec.length = (tmVecTys CM).length)
    (hnT : forall k (hk : k < (tmVecTys CM).length), HasType (nVec[k]'(by rw [hn]; exact hk)) ((tmVecTys CM)[k]'hk))
    (hp : pVec.length = (tmVecTys CM).length)
    (hpT : forall k (hk : k < (tmVecTys CM).length), HasType (pVec[k]'(by rw [hp]; exact hk)) ((tmVecTys CM)[k]'hk)) :
    let g := substOfPairs ((mkVars 0 (SType.base (TMSort.base .list) :: (tmVecTys CM ++ tmVecTys CM))).zip
      (csT :: (nVec ++ pVec)))
    AppEquiv (FinATRS.mk (tmAllRules M CM)).toRuleSet
      (Term.mkApps (.sym (.defn d : TMSym M CM)) (csT :: (nVec ++ pVec)))
      (((tmOwnRules M CM)[i]'(tmOwn_lt hi)).rhs.subst g) := by
  let vt := tmVecTys CM; let sList : SType TMSort := .base (.base .list)
  have hvs : ((mkVars 0 (sList :: (vt ++ vt))).map Term.var : List (Term (tmSig M CM))) =
      .var (0, sList) :: ((mkVars 1 vt).map Term.var ++ (mkVars (1 + vt.length) vt).map Term.var) := by
    simp only [mkVars, List.map_cons, mkVars_append 1 vt vt, List.map_append]
  have hmemRule : Membership.mem (tmOwnRules M CM)
      (Rule.mk (Term.mkApps (.sym (.defn d : TMSym M CM)) ((mkVars 0 (sList :: (vt ++ vt))).map Term.var))
        ((tmOwnRules M CM)[i]'(tmOwn_lt hi)).rhs) := by
    rw [hvs, <- hlhs]; exact List.getElem_mem (tmOwn_lt hi)
  have huniq : forall pats' rhs',
      (FinATRS.mk (tmAllRules M CM)).toRuleSet (Rule.mk (Term.mkApps (.sym (.defn d : TMSym M CM)) pats') rhs') ->
      pats' = (mkVars 0 (sList :: (vt ++ vt))).map Term.var /\ rhs' = ((tmOwnRules M CM)[i]'(tmOwn_lt hi)).rhs := by
    intro pats' rhs' hm'; have heq := (hmem_eq pats' rhs' hm').symm
    have hl := congrArg Rule.lhs heq; rw [hlhs, <- hvs] at hl
    exact And.intro (Term.mkApps_sym_inj hl).2.symm (congrArg Rule.rhs heq).symm
  exact tm_varRule_equiv hmemRule huniq (args := csT :: (nVec ++ pVec))
    (by simp only [List.length_cons, List.length_append, hn, hp, vt]) (ht_cs_pair hcs hn hp hnT hpT)

/-- Evaluates `transition csT (nVec ++ pVec)` from `EvalOnly` on `state` and `tape`. -/
private theorem tm_transition_eval {M : KopTM} {CM : CountingModule}
    {csT : Term (tmSig M CM)} {nVec pVec : List (Term (tmSig M CM))}
    {sv : TMStateVal M} {r : Fin M.numSyms}
    (hcs : HasType csT (.base (.base .list)))
    (hn : nVec.length = (tmVecTys CM).length)
    (hnT : forall i (hi : i < (tmVecTys CM).length), HasType (nVec[i]'(by rw [hn]; exact hi)) ((tmVecTys CM)[i]'hi))
    (hp : pVec.length = (tmVecTys CM).length)
    (hpT : forall i (hi : i < (tmVecTys CM).length), HasType (pVec[i]'(by rw [hp]; exact hi)) ((tmVecTys CM)[i]'hi))
    (hst : EvalOnly (FinATRS.mk (tmAllRules M CM)).toRuleSet
      (Term.mkApps (.sym (.defn .state : TMSym M CM)) (csT :: (nVec ++ pVec))) (sv.toTerm CM))
    (htp : EvalOnly (FinATRS.mk (tmAllRules M CM)).toRuleSet
      (Term.mkApps (.sym (.defn .tape : TMSym M CM)) (csT :: (nVec ++ pVec))) (tmSymTerm M CM r)) :
    EvalOnly (FinATRS.mk (tmAllRules M CM)).toRuleSet
      (Term.mkApps (.sym (.defn .transition : TMSym M CM)) (csT :: (nVec ++ pVec)))
      ((evalTransitionHelp M sv r).toTerm CM) := by
  let vt := tmVecTys CM; let sList : SType TMSort := .base (.base .list)
  have hstep := tm_np_varRule_equiv (M := M) (CM := CM) (d := .transition) (i := 0) (by decide) rfl
    (fun _ _ hm' => tmOwn_allowed_of_mem hm') hcs hn hnT hp hpT
  let vs : List (Var (tmSig M CM)) := mkVars 0 (sList :: (vt ++ vt))
  let g := substOfPairs (vs.zip (csT :: (nVec ++ pVec)))
  have htp' := substOfPairs_tail_pair sList vt csT nVec pVec hn hp
  have hg0' : g (0, sList) = csT := htp'.1
  have hmn : ((mkVars 1 vt).map Term.var).map (Term.subst g) = nVec := by rw [map_subst_var_mkVars]; exact htp'.2.1
  have hmp : ((mkVars (1 + vt.length) vt).map Term.var).map (Term.subst g) = pVec := by
    rw [map_subst_var_mkVars]; exact htp'.2.2
  have hstTy := hasType_tmOwn_np (d := .state) (ret := .base .state) rfl hcs hn hp hnT hpT
  have htpTy := hasType_tmOwn_np (d := .tape) (ret := .base (.base .symb)) rfl hcs hn hp hnT hpT
  have hrhs : ((tmOwnRules M CM)[0]'tmOwn_lt).rhs.subst g = Term.mkApps (.sym (.defn .transitionhelp : TMSym M CM))
      [Term.mkApps (.sym (.defn .state : TMSym M CM)) (csT :: (nVec ++ pVec)),
       Term.mkApps (.sym (.defn .tape : TMSym M CM)) (csT :: (nVec ++ pVec))] := by
    change (Term.mkApps (.sym (.defn .transitionhelp : TMSym M CM))
      [Term.mkApps (.sym (.defn .state : TMSym M CM)) (.var (0, sList) :: ((mkVars 1 vt).map Term.var ++
         (mkVars (1 + vt.length) vt).map Term.var)),
       Term.mkApps (.sym (.defn .tape : TMSym M CM)) (.var (0, sList) :: ((mkVars 1 vt).map Term.var ++
         (mkVars (1 + vt.length) vt).map Term.var))]).subst g =
      Term.mkApps (.sym (.defn .transitionhelp : TMSym M CM))
        [Term.mkApps (.sym (.defn .state : TMSym M CM)) (csT :: (nVec ++ pVec)),
         Term.mkApps (.sym (.defn .tape : TMSym M CM)) (csT :: (nVec ++ pVec))]
    simp only [Term.subst_mkApps, Term.subst, List.map_cons, List.map_nil, List.map_append, hg0', hmn, hmp]
  change AppEquiv (FinATRS.mk (tmAllRules M CM)).toRuleSet _ (((tmOwnRules M CM)[0]'tmOwn_lt).rhs.subst g) at hstep
  rw [hrhs] at hstep
  exact hstep.evalOnly (tm_transitionhelp_eval hstTy htpTy hst htp)

/-- Evaluates `state0 csT pVec` exclusively to `M.startState` if `p = 0`, else `fail`. -/
private theorem tm_state0_eval {M : KopTM} {CM : CountingModule} {x : List Bool}
    {pVec : List (Term (tmSig M CM))} {p : Nat}
    (hrep : CM.Rep (tmLift M CM) (FinATRS.mk (tmAllRules M CM)).toRuleSet (tmLift_extendsDisjoint M CM) x pVec p) :
    EvalOnly (FinATRS.mk (tmAllRules M CM)).toRuleSet
      (Term.mkApps (.sym (.defn .state0 : TMSym M CM)) ((tmLift M CM).mapTerm (encodeBitsBase x) :: pVec))
      ((if decide (p = 0) then TMStateVal.st M.startState else .fail).toTerm CM) := by
  let R := (FinATRS.mk (tmAllRules M CM)).toRuleSet; let emb := tmLift M CM
  let vt := tmVecTys CM; let sList : SType TMSort := .base (.base .list)
  let csT := emb.mapTerm (encodeBitsBase (dType := CM.defType) x)
  have hcsTy : HasType csT sList := emb.hasType_mapTerm (encodeBitsBase_hasType x)
  have hrt_ := rep_tm_types hrep; have hlen := hrt_.1; have hvecTy := hrt_.2
  have huniq : forall pats' rhs', R (Rule.mk (Term.mkApps (.sym (.defn .state0)) pats') rhs') ->
      pats' = (mkVars 0 (sList :: vt)).map Term.var /\ rhs' = ((tmOwnRules M CM)[2]'tmOwn_lt).rhs := by
    intro pats' rhs' hm'; have ho := tmOwn_allowed_of_mem hm'; unfold TMAllowed at ho
    injection ho with hl hr; exact And.intro (Term.mkApps_sym_inj hl).2 hr
  have hstep := tm_varRule_equiv (M := M) (CM := CM) (d := .state0) (tys := sList :: vt)
    (List.getElem_mem (tmOwn_lt (i := 2))) huniq (args := csT :: pVec)
    (by simp [hlen, vt]) (ht_cs_single hcsTy hlen hvecTy)
  let vs : List (Var (tmSig M CM)) := mkVars 0 (sList :: vt)
  let g := substOfPairs (vs.zip (csT :: pVec))
  have hg0 := substOfPairs_zero_head sList vt csT pVec hlen
  have hmp : ((mkVars 1 vt).map Term.var).map (Term.subst g) = pVec := by
    rw [map_subst_var_mkVars]; exact substOfPairs_tail_single sList vt csT pVec hlen
  let zeroCall := Term.mkApps (.sym (.base (.defn CM.zeroSym) : TMSym M CM)) (csT :: pVec)
  have hrhs : ((tmOwnRules M CM)[2]'tmOwn_lt).rhs.subst g =
      Term.mkApps (.sym (.defn .ifteState : TMSym M CM))
        [zeroCall, .sym (.ctor (.state M.startState) : TMSym M CM), .sym (.ctor .fail : TMSym M CM)] := by
    dsimp only [zeroCall]
    change (Term.mkApps (.sym (.defn .ifteState : TMSym M CM))
      [Term.mkApps (.sym (.base (.defn CM.zeroSym) : TMSym M CM)) (.var (0, sList) :: (mkVars 1 vt).map Term.var),
       .sym (.ctor (.state M.startState) : TMSym M CM),
       .sym (.ctor .fail : TMSym M CM)]).subst g = _
    have hg0' : g (0, sList) = csT := hg0
    simp only [Term.subst_mkApps, Term.subst, List.map_cons, List.map_nil, hg0', hmp]
  change AppEquiv R _ (((tmOwnRules M CM)[2]'tmOwn_lt).rhs.subst g) at hstep
  rw [hrhs] at hstep
  have hifte := tm_ifte_equiv (M := M) (CM := CM) (Or.inl (And.intro rfl rfl))
    (rfl : HasType (.sym (.ctor (.state M.startState)) : Term (tmSig M CM)) (.base .state))
    (rfl : HasType (.sym (.ctor .fail) : Term (tmSig M CM)) (.base .state)) (bv := decide (p = 0)) (CM.rep_zero hrep)
  have heqv : AppEquiv R (Term.mkApps (.sym (.defn .state0 : TMSym M CM)) (csT :: pVec))
      (if decide (p = 0) then .sym (.ctor (.state M.startState)) else .sym (.ctor .fail)) := by
    cases h : decide (p = 0) <;> (rw [h] at hifte; exact hstep.trans hifte)
  cases h : decide (p = 0) with
  | false =>
    simp only [h, Bool.false_eq_true, ite_false] at heqv
    simp only [Bool.false_eq_true, ite_false]
    exact heqv.evalOnly (evalOnly_of_data (tmLift_extendsDisjoint M CM).no_ctor_rules
        (TMStateVal.toTerm_isData CM .fail))
  | true =>
    simp only [h, ite_true] at heqv
    simp only [ite_true]
    exact heqv.evalOnly (evalOnly_of_data (tmLift_extendsDisjoint M CM).no_ctor_rules
      (TMStateVal.toTerm_isData CM (.st M.startState)))

/-- Unified zero-branch step for `state` (`state0` / `statex`) and `tape` (`inputtape` / `tapex`). -/
private theorem tm_zero_dispatch {M : KopTM} {CM : CountingModule} {x : List Bool}
    (isState : Bool)
    {nVec pVec : List (Term (tmSig M CM))} {n p : Nat}
    (hn : CM.Rep (tmLift M CM) (FinATRS.mk (tmAllRules M CM)).toRuleSet (tmLift_extendsDisjoint M CM) x nVec n)
    (hp : CM.Rep (tmLift M CM) (FinATRS.mk (tmAllRules M CM)).toRuleSet (tmLift_extendsDisjoint M CM) x pVec p) :
    let csT := (tmLift M CM).mapTerm (encodeBitsBase (dType := CM.defType) x)
    let predsN := List.ofFn fun i : Fin CM.argTys.length =>
      Term.mkApps (.sym (.base (.defn (CM.predSym i)) : TMSym M CM)) (csT :: nVec)
    AppEquiv (FinATRS.mk (tmAllRules M CM)).toRuleSet
      (Term.mkApps (.sym (.defn (if isState then .state else .tape) : TMSym M CM)) (csT :: (nVec ++ pVec)))
      (if decide (n = 0) then
         Term.mkApps (.sym (.defn (if isState then .state0 else .inputtape) : TMSym M CM)) (csT :: pVec)
       else
         Term.mkApps (.sym (.defn (if isState then .statex else .tapex) : TMSym M CM)) (csT :: (predsN ++ pVec))) := by
  let emb := tmLift M CM; let vt := tmVecTys CM; let sList : SType TMSort := .base (.base .list)
  let csT := emb.mapTerm (encodeBitsBase (dType := CM.defType) x)
  have hcsTy : HasType csT sList := emb.hasType_mapTerm (encodeBitsBase_hasType x)
  have hnt_ := rep_tm_types hn
  have hnL := hnt_.1
  have hnT := hnt_.2
  have hpt_ := rep_tm_types hp
  have hpL := hpt_.1
  have hpT := hpt_.2
  have hpr := hasType_vecOp CM.predSym CM.predSym_type hcsTy hnL hnT
  let vs : List (Var (tmSig M CM)) := mkVars 0 (sList :: (vt ++ vt))
  let g := substOfPairs (vs.zip (csT :: (nVec ++ pVec)))
  have htp := substOfPairs_tail_pair sList vt csT nVec pVec hnL hpL
  have hg0' : g (0, sList) = csT := htp.1
  have hmn : ((mkVars 1 vt).map Term.var).map (Term.subst g) = nVec := by rw [map_subst_var_mkVars]; exact htp.2.1
  have hmp : ((mkVars (1 + vt.length) vt).map Term.var).map (Term.subst g) = pVec := by
    rw [map_subst_var_mkVars]; exact htp.2.2
  let predsN := List.ofFn fun i : Fin CM.argTys.length =>
    Term.mkApps (.sym (.base (.defn (CM.predSym i)) : TMSym M CM)) (csT :: nVec)
  cases isState with
  | true =>
    have hstep := tm_np_varRule_equiv (M := M) (CM := CM) (d := .state) (i := 1) (by decide) rfl
      (fun _ _ hm' => tmOwn_allowed_of_mem hm') hcsTy hnL hnT hpL hpT
    have hrhs : ((tmOwnRules M CM)[1]'tmOwn_lt).rhs.subst g = Term.mkApps (.sym (.defn .ifteState : TMSym M CM))
        [Term.mkApps (.sym (.base (.defn CM.zeroSym) : TMSym M CM)) (csT :: nVec),
         Term.mkApps (.sym (.defn .state0 : TMSym M CM)) (csT :: pVec),
         Term.mkApps (.sym (.defn .statex : TMSym M CM)) (csT :: (predsN ++ pVec))] := by
      change (Term.mkApps (.sym (.defn .ifteState : TMSym M CM))
        [Term.mkApps (.sym (.base (.defn CM.zeroSym) : TMSym M CM)) (.var (0, sList) :: (mkVars 1 vt).map Term.var),
         Term.mkApps (.sym (.defn .state0 : TMSym M CM)) (.var (0, sList) :: (mkVars (1 + vt.length) vt).map Term.var),
         Term.mkApps (.sym (.defn .statex : TMSym M CM)) (.var (0, sList) ::
           ((List.ofFn fun i : Fin CM.argTys.length => Term.mkApps (.sym (.base (.defn (CM.predSym i)) : TMSym M CM))
              (.var (0, sList) :: (mkVars 1 vt).map Term.var)) ++ (mkVars (1 + vt.length) vt).map Term.var))]).subst g =
        Term.mkApps (.sym (.defn .ifteState : TMSym M CM))
          [Term.mkApps (.sym (.base (.defn CM.zeroSym) : TMSym M CM)) (csT :: nVec),
           Term.mkApps (.sym (.defn .state0 : TMSym M CM)) (csT :: pVec),
           Term.mkApps (.sym (.defn .statex : TMSym M CM)) (csT :: (predsN ++ pVec))]
      simp only [Term.subst_mkApps, Term.subst, List.map_cons, List.map_nil, List.map_append, hg0', hmn, hmp]
      rw [subst_vecOp g (.var (0, sList)) ((mkVars 1 vt).map Term.var) csT nVec hg0' hmn CM.predSym]
    change AppEquiv (FinATRS.mk (tmAllRules M CM)).toRuleSet _ (((tmOwnRules M CM)[1]'tmOwn_lt).rhs.subst g) at hstep
    rw [hrhs] at hstep
    have hifte := tm_ifte_equiv (M := M) (CM := CM) (Or.inl (And.intro rfl rfl))
      (hasType_tmOwn_single (d := .state0) (ret := .base .state) rfl hcsTy hpL hpT)
      (hasType_tmOwn_np (d := .statex) (ret := .base .state) rfl hcsTy hpr.1 hpL hpr.2 hpT)
      (bv := decide (n = 0)) (CM.rep_zero hn)
    cases h : decide (n = 0) <;> (rw [h] at hifte; exact hstep.trans hifte)
  | false =>
    have hstep := tm_np_varRule_equiv (M := M) (CM := CM) (d := .tape) (i := 4) (by decide) rfl
      (fun _ _ hm' => tmOwn_allowed_of_mem hm') hcsTy hnL hnT hpL hpT
    have hrhs : ((tmOwnRules M CM)[4]'tmOwn_lt).rhs.subst g = Term.mkApps (.sym (.defn .ifteSymb : TMSym M CM))
        [Term.mkApps (.sym (.base (.defn CM.zeroSym) : TMSym M CM)) (csT :: nVec),
         Term.mkApps (.sym (.defn .inputtape : TMSym M CM)) (csT :: pVec),
         Term.mkApps (.sym (.defn .tapex : TMSym M CM)) (csT :: (predsN ++ pVec))] := by
      change (Term.mkApps (.sym (.defn .ifteSymb : TMSym M CM))
        [Term.mkApps (.sym (.base (.defn CM.zeroSym) : TMSym M CM)) (.var (0, sList) :: (mkVars 1 vt).map Term.var),
         Term.mkApps (.sym (.defn .inputtape : TMSym M CM))
             (.var (0, sList) :: (mkVars (1 + vt.length) vt).map Term.var),
         Term.mkApps (.sym (.defn .tapex : TMSym M CM)) (.var (0, sList) ::
           ((List.ofFn fun i : Fin CM.argTys.length => Term.mkApps (.sym (.base (.defn (CM.predSym i)) : TMSym M CM))
              (.var (0, sList) :: (mkVars 1 vt).map Term.var)) ++ (mkVars (1 + vt.length) vt).map Term.var))]).subst g =
        Term.mkApps (.sym (.defn .ifteSymb : TMSym M CM))
          [Term.mkApps (.sym (.base (.defn CM.zeroSym) : TMSym M CM)) (csT :: nVec),
           Term.mkApps (.sym (.defn .inputtape : TMSym M CM)) (csT :: pVec),
           Term.mkApps (.sym (.defn .tapex : TMSym M CM)) (csT :: (predsN ++ pVec))]
      simp only [Term.subst_mkApps, Term.subst, List.map_cons, List.map_nil, List.map_append, hg0', hmn, hmp]
      rw [subst_vecOp g (.var (0, sList)) ((mkVars 1 vt).map Term.var) csT nVec hg0' hmn CM.predSym]
    change AppEquiv (FinATRS.mk (tmAllRules M CM)).toRuleSet _ (((tmOwnRules M CM)[4]'tmOwn_lt).rhs.subst g) at hstep
    rw [hrhs] at hstep
    have hifte := tm_ifte_equiv (M := M) (CM := CM) (Or.inr (Or.inl (And.intro rfl rfl)))
      (hasType_tmOwn_single (d := .inputtape) (ret := .base (.base .symb)) rfl hcsTy hpL hpT)
      (hasType_tmOwn_np (d := .tapex) (ret := .base (.base .symb)) rfl hcsTy hpr.1 hpL hpr.2 hpT)
      (bv := decide (n = 0)) (CM.rep_zero hn)
    cases h : decide (n = 0) <;> (rw [h] at hifte; exact hstep.trans hifte)

/-- Step lemma for `statex csT (nVec ++ pVec)`: unfolds to `statey` with `ifteTrans`, `transition`, and `succ`. -/
private theorem tm_statex_step {M : KopTM} {CM : CountingModule}
    {csT : Term (tmSig M CM)} {nVec pVec : List (Term (tmSig M CM))}
    (hcs : HasType csT (.base (.base .list)))
    (hn : nVec.length = (tmVecTys CM).length)
    (hnT : forall i (hi : i < (tmVecTys CM).length), HasType (nVec[i]'(by rw [hn]; exact hi)) ((tmVecTys CM)[i]'hi))
    (hp : pVec.length = (tmVecTys CM).length)
    (hpT : forall i (hi : i < (tmVecTys CM).length), HasType (pVec[i]'(by rw [hp]; exact hi)) ((tmVecTys CM)[i]'hi)) :
    let predsP := List.ofFn fun i : Fin CM.argTys.length =>
      Term.mkApps (.sym (.base (.defn (CM.predSym i)) : TMSym M CM)) (csT :: pVec)
    let succsP := List.ofFn fun i : Fin CM.argTys.length =>
      Term.mkApps (.sym (.base (.defn (CM.succSym i)) : TMSym M CM)) (csT :: pVec)
    AppEquiv (FinATRS.mk (tmAllRules M CM)).toRuleSet
      (Term.mkApps (.sym (.defn .statex : TMSym M CM)) (csT :: (nVec ++ pVec)))
      (Term.mkApps (.sym (.defn .statey : TMSym M CM))
        [Term.mkApps (.sym (.defn .ifteTrans : TMSym M CM))
           [Term.mkApps (.sym (.base (.defn CM.zeroSym) : TMSym M CM)) (csT :: pVec),
            .sym (.ctor .na),
            Term.mkApps (.sym (.defn .transition : TMSym M CM)) (csT :: (nVec ++ predsP))],
         Term.mkApps (.sym (.defn .transition : TMSym M CM)) (csT :: (nVec ++ pVec)),
         Term.mkApps (.sym (.defn .transition : TMSym M CM)) (csT :: (nVec ++ succsP))]) := by
  let vt := tmVecTys CM; let sList : SType TMSort := .base (.base .list)
  have hstep := tm_np_varRule_equiv (M := M) (CM := CM) (d := .statex) (i := 3) (by decide) rfl
    (fun _ _ hm' => tmOwn_allowed_of_mem hm') hcs hn hnT hp hpT
  let vs : List (Var (tmSig M CM)) := mkVars 0 (sList :: (vt ++ vt))
  let g := substOfPairs (vs.zip (csT :: (nVec ++ pVec)))
  have htp := substOfPairs_tail_pair sList vt csT nVec pVec hn hp
  have hg0' : g (0, sList) = csT := htp.1
  have hmn : ((mkVars 1 vt).map Term.var).map (Term.subst g) = nVec := by rw [map_subst_var_mkVars]; exact htp.2.1
  have hmp : ((mkVars (1 + vt.length) vt).map Term.var).map (Term.subst g) = pVec := by
    rw [map_subst_var_mkVars]; exact htp.2.2
  let predsP := List.ofFn fun i : Fin CM.argTys.length =>
    Term.mkApps (.sym (.base (.defn (CM.predSym i)) : TMSym M CM)) (csT :: pVec)
  let succsP := List.ofFn fun i : Fin CM.argTys.length =>
    Term.mkApps (.sym (.base (.defn (CM.succSym i)) : TMSym M CM)) (csT :: pVec)
  have hrhs : ((tmOwnRules M CM)[3]'tmOwn_lt).rhs.subst g = Term.mkApps (.sym (.defn .statey : TMSym M CM))
      [Term.mkApps (.sym (.defn .ifteTrans : TMSym M CM))
         [Term.mkApps (.sym (.base (.defn CM.zeroSym) : TMSym M CM)) (csT :: pVec),
          .sym (.ctor .na : TMSym M CM),
          Term.mkApps (.sym (.defn .transition : TMSym M CM)) (csT :: (nVec ++ predsP))],
       Term.mkApps (.sym (.defn .transition : TMSym M CM)) (csT :: (nVec ++ pVec)),
       Term.mkApps (.sym (.defn .transition : TMSym M CM)) (csT :: (nVec ++ succsP))] := by
    change (Term.mkApps (.sym (.defn .statey : TMSym M CM))
      [Term.mkApps (.sym (.defn .ifteTrans : TMSym M CM))
         [Term.mkApps (.sym (.base (.defn CM.zeroSym) : TMSym M CM))
             (.var (0, sList) :: (mkVars (1 + vt.length) vt).map Term.var),
          .sym (.ctor .na : TMSym M CM),
          Term.mkApps (.sym (.defn .transition : TMSym M CM)) (.var (0, sList) :: ((mkVars 1 vt).map Term.var ++
            List.ofFn fun i : Fin CM.argTys.length => Term.mkApps (.sym (.base (.defn (CM.predSym i)) : TMSym M CM))
              (.var (0, sList) :: (mkVars (1 + vt.length) vt).map Term.var)))],
       Term.mkApps (.sym (.defn .transition : TMSym M CM)) (.var (0, sList) :: ((mkVars 1 vt).map Term.var ++
         (mkVars (1 + vt.length) vt).map Term.var)),
       Term.mkApps (.sym (.defn .transition : TMSym M CM)) (.var (0, sList) :: ((mkVars 1 vt).map Term.var ++
         List.ofFn fun i : Fin CM.argTys.length => Term.mkApps (.sym (.base (.defn (CM.succSym i)) : TMSym M CM))
           (.var (0, sList) :: (mkVars (1 + vt.length) vt).map Term.var)))]).subst g =
      Term.mkApps (.sym (.defn .statey : TMSym M CM))
        [Term.mkApps (.sym (.defn .ifteTrans : TMSym M CM))
           [Term.mkApps (.sym (.base (.defn CM.zeroSym) : TMSym M CM)) (csT :: pVec),
            .sym (.ctor .na : TMSym M CM),
            Term.mkApps (.sym (.defn .transition : TMSym M CM)) (csT :: (nVec ++ predsP))],
         Term.mkApps (.sym (.defn .transition : TMSym M CM)) (csT :: (nVec ++ pVec)),
         Term.mkApps (.sym (.defn .transition : TMSym M CM)) (csT :: (nVec ++ succsP))]
    simp only [Term.subst_mkApps, Term.subst, List.map_cons, List.map_nil, List.map_append, hg0', hmn, hmp]
    rw [subst_vecOp g (.var (0, sList)) ((mkVars (1 + vt.length) vt).map Term.var) csT pVec hg0' hmp CM.predSym,
      subst_vecOp g (.var (0, sList)) ((mkVars (1 + vt.length) vt).map Term.var) csT pVec hg0' hmp CM.succSym]
  change AppEquiv (FinATRS.mk (tmAllRules M CM)).toRuleSet _ (((tmOwnRules M CM)[3]'tmOwn_lt).rhs.subst g) at hstep
  rw [hrhs] at hstep; exact hstep

/-- Step lemma for `tapex csT (nVec ++ pVec)`: unfolds to `tapey csT (nVec ++ pVec ++ [transition ...])`. -/
private theorem tm_tapex_step {M : KopTM} {CM : CountingModule}
    {csT : Term (tmSig M CM)} {nVec pVec : List (Term (tmSig M CM))}
    (hcs : HasType csT (.base (.base .list)))
    (hn : nVec.length = (tmVecTys CM).length)
    (hnT : forall i (hi : i < (tmVecTys CM).length), HasType (nVec[i]'(by rw [hn]; exact hi)) ((tmVecTys CM)[i]'hi))
    (hp : pVec.length = (tmVecTys CM).length)
    (hpT : forall i (hi : i < (tmVecTys CM).length), HasType (pVec[i]'(by rw [hp]; exact hi)) ((tmVecTys CM)[i]'hi)) :
    AppEquiv (FinATRS.mk (tmAllRules M CM)).toRuleSet
      (Term.mkApps (.sym (.defn .tapex : TMSym M CM)) (csT :: (nVec ++ pVec)))
      (Term.mkApps (.sym (.defn .tapey : TMSym M CM))
        (csT :: (nVec ++ pVec ++ [Term.mkApps (.sym (.defn .transition : TMSym M CM)) (csT :: (nVec ++ pVec))]))) := by
  let vt := tmVecTys CM; let sList : SType TMSort := .base (.base .list)
  have hstep := tm_np_varRule_equiv (M := M) (CM := CM) (d := .tapex) (i := 5) (by decide) rfl
    (fun _ _ hm' => tmOwn_allowed_of_mem hm') hcs hn hnT hp hpT
  let vs : List (Var (tmSig M CM)) := mkVars 0 (sList :: (vt ++ vt))
  let g := substOfPairs (vs.zip (csT :: (nVec ++ pVec)))
  have htp := substOfPairs_tail_pair sList vt csT nVec pVec hn hp
  have hg0' : g (0, sList) = csT := htp.1
  have hmn : ((mkVars 1 vt).map Term.var).map (Term.subst g) = nVec := by rw [map_subst_var_mkVars]; exact htp.2.1
  have hmp : ((mkVars (1 + vt.length) vt).map Term.var).map (Term.subst g) = pVec := by
    rw [map_subst_var_mkVars]; exact htp.2.2
  have hrhs : ((tmOwnRules M CM)[5]'tmOwn_lt).rhs.subst g =
      Term.mkApps (.sym (.defn .tapey : TMSym M CM))
        (csT :: (nVec ++ pVec ++ [Term.mkApps (.sym (.defn .transition : TMSym M CM)) (csT :: (nVec ++ pVec))])) := by
    change (Term.mkApps (.sym (.defn .tapey : TMSym M CM)) (.var (0, sList) :: ((mkVars 1 vt).map Term.var ++
      (mkVars (1 + vt.length) vt).map Term.var ++ [Term.mkApps (.sym (.defn .transition : TMSym M CM))
        (.var (0, sList) :: ((mkVars 1 vt).map Term.var ++ (mkVars (1 + vt.length) vt).map Term.var))]))).subst g =
      Term.mkApps (.sym (.defn .tapey : TMSym M CM))
        (csT :: (nVec ++ pVec ++ [Term.mkApps (.sym (.defn .transition : TMSym M CM)) (csT :: (nVec ++ pVec))]))
    simp only [Term.subst_mkApps, Term.subst, List.map_cons, List.map_nil, List.map_append, hg0', hmn, hmp]
  change AppEquiv (FinATRS.mk (tmAllRules M CM)).toRuleSet _ (((tmOwnRules M CM)[5]'tmOwn_lt).rhs.subst g) at hstep
  rw [hrhs] at hstep; exact hstep

/-- Step lemma for `decide csT`: unfolds to `findanswer csT fail (seeds ++ seeds)`. -/
private theorem tm_decide_step {M : KopTM} {CM : CountingModule} {csT : Term (tmSig M CM)}
    (hcs : HasType csT (.base (.base .list))) :
    let seeds := List.ofFn fun i : Fin CM.argTys.length =>
      Term.app (.sym (.base (.defn (CM.seedSym i)) : TMSym M CM)) csT
    AppEquiv (FinATRS.mk (tmAllRules M CM)).toRuleSet
      (Term.mkApps (.sym (.defn .decide : TMSym M CM)) [csT])
      (Term.mkApps (.sym (.defn .findanswer : TMSym M CM)) (csT :: .sym (.ctor .fail) :: (seeds ++ seeds))) := by
  let R := (FinATRS.mk (tmAllRules M CM)).toRuleSet; let sList : SType TMSort := .base (.base .list)
  have huniq : forall pats' rhs', R (Rule.mk (Term.mkApps (.sym (.defn .decide)) pats') rhs') ->
      pats' = (mkVars 0 [sList]).map Term.var /\ rhs' = ((tmOwnRules M CM)[12]'tmOwn_lt).rhs := by
    intro pats' rhs' hm'; have ho := tmOwn_allowed_of_mem hm'; unfold TMAllowed at ho
    injection ho with hl hr; exact And.intro (Term.mkApps_sym_inj hl).2 hr
  have hstep := tm_varRule_equiv (M := M) (CM := CM) (d := .decide) (tys := [sList])
    (List.getElem_mem (tmOwn_lt (i := 12))) huniq (args := [csT]) rfl
    (fun i hi => by
      cases i with
      | zero => exact hcs
      | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hi)))
  let vs : List (Var (tmSig M CM)) := mkVars 0 [sList]
  let g := substOfPairs (vs.zip [csT])
  have hg0 : g (0, sList) = csT := substOfPairs_zero_head sList [] csT [] rfl
  let seeds := List.ofFn fun i : Fin CM.argTys.length =>
    Term.app (.sym (.base (.defn (CM.seedSym i)) : TMSym M CM)) csT
  have hrhs : ((tmOwnRules M CM)[12]'tmOwn_lt).rhs.subst g =
      Term.mkApps (.sym (.defn .findanswer : TMSym M CM)) (csT :: .sym (.ctor .fail) :: (seeds ++ seeds)) := by
    change (Term.mkApps (.sym (.defn .findanswer : TMSym M CM)) (.var (0, sList) ::
      (.sym (.ctor .fail) : Term (tmSig M CM)) ::
      ((List.ofFn fun i : Fin CM.argTys.length =>
          Term.app (.sym (.base (.defn (CM.seedSym i)) : TMSym M CM)) (.var (0, sList))) ++
       (List.ofFn fun i : Fin CM.argTys.length =>
          Term.app (.sym (.base (.defn (CM.seedSym i)) : TMSym M CM)) (.var (0, sList)))))).subst g =
      Term.mkApps (.sym (.defn .findanswer : TMSym M CM)) (csT :: .sym (.ctor .fail) :: (seeds ++ seeds))
    simp only [Term.subst_mkApps, Term.subst, List.map_cons, List.map_append, hg0]
    rw [subst_seeds g (.var (0, sList)) csT hg0]
  change AppEquiv R _ (((tmOwnRules M CM)[12]'tmOwn_lt).rhs.subst g) at hstep
  rw [hrhs] at hstep; exact hstep

/-- Unified observational equivalence step for `findanswer` on `fail`, `acceptState`, and `rejectState`. -/
private theorem tm_findanswer_equiv {M : KopTM} {CM : CountingModule}
    {csT stTerm : Term (tmSig M CM)} {nVec pVec : List (Term (tmSig M CM))}
    {sv : TMStateVal M} (hsv : sv = .fail \/ sv = .st M.acceptState \/ sv = .st M.rejectState)
    (hcs : HasType csT (.base (.base .list)))
    (hn : nVec.length = (tmVecTys CM).length)
    (hnT : forall i (hi : i < (tmVecTys CM).length), HasType (nVec[i]'(by rw [hn]; exact hi)) ((tmVecTys CM)[i]'hi))
    (hp : pVec.length = (tmVecTys CM).length)
    (hpT : forall i (hi : i < (tmVecTys CM).length), HasType (pVec[i]'(by rw [hp]; exact hi)) ((tmVecTys CM)[i]'hi))
    (hst : EvalOnly (FinATRS.mk (tmAllRules M CM)).toRuleSet stTerm (sv.toTerm CM)) :
    let predsP := List.ofFn fun i : Fin CM.argTys.length =>
      Term.mkApps (.sym (.base (.defn (CM.predSym i)) : TMSym M CM)) (csT :: pVec)
    AppEquiv (FinATRS.mk (tmAllRules M CM)).toRuleSet
      (Term.mkApps (.sym (.defn .findanswer : TMSym M CM)) (csT :: stTerm :: (nVec ++ pVec)))
      (match sv with
       | .fail => Term.mkApps (.sym (.defn .findanswer : TMSym M CM))
           (csT :: Term.mkApps (.sym (.defn .state : TMSym M CM)) (csT :: (nVec ++ pVec)) :: (nVec ++ predsP))
       | .st q => .sym (.base (.ctor (if decide (q = M.acceptState) then .cTrue else .cFalse)))) := by
  let S := tmSig M CM; let R := (FinATRS.mk (tmAllRules M CM)).toRuleSet
  let vt := tmVecTys CM; let a := vt.length; let sList : SType TMSort := .base (.base .list)
  let nTs : List (Term S) := (mkVars 1 vt).map Term.var; let pTs : List (Term S) := (mkVars (1 + a) vt).map Term.var
  let sArgs := csT :: stTerm :: (nVec ++ pVec)
  have hArgsLen : sArgs.length = a + a + 2 := by
    dsimp only [sArgs, a, vt]; simp only [List.length_cons, List.length_append, hn, hp]
  have hpatLen : forall c : Term S, (.var (0, sList) :: c :: (nTs ++ pTs)).length = a + a + 2 := fun c => by
    dsimp only [nTs, pTs]; simp only [List.length_cons, List.length_append, List.length_map, mkVars_length, a]
  have harity : forall pats' rhs',
      R (Rule.mk (Term.mkApps (.sym (.defn .findanswer : TMSym M CM)) pats') rhs') -> pats'.length = a + a + 2 := by
    intro pats' rhs' hm'; have ho := tmOwn_allowed_of_mem (d := .findanswer) hm'; unfold TMAllowed at ho
    rcases ho with e | e | e <;> (injection e with hl _; rw [(Term.mkApps_sym_inj hl).2]; exact hpatLen _)
  let vs : List (Var S) := mkVars 0 (sList :: (vt ++ vt)); let g := substOfPairs (vs.zip (csT :: (nVec ++ pVec)))
  have hlenV : (csT :: (nVec ++ pVec)).length = vs.length := by
    dsimp only [vs, vt]; simp only [List.length_cons, List.length_append, mkVars_length, hn, hp]
  have hg : TypedSubst g := typedSubst_substOfPairs (fun p hpM => by
    match List.mem_iff_getElem.mp hpM with
    | Exists.intro idx (Exists.intro hidx ep) =>
      have hia : idx < (sList :: (vt ++ vt)).length := by
        dsimp only [vs] at hidx; rw [List.length_zip, hlenV, Nat.min_self, mkVars_length] at hidx; exact hidx
      rw [<- ep, List.getElem_zip]
      have hsnd : (vs[idx]'(by dsimp only [vs]; rw [mkVars_length]; exact hia)).2 = (sList :: (vt ++ vt))[idx]'hia :=
        congrArg Prod.snd (getElem_mkVars 0 _ idx (by rw [mkVars_length]; exact hia))
      rw [hsnd]; exact ht_cs_pair hcs hn hp hnT hpT idx (by simpa [List.length_cons, List.length_append, a] using hia))
  have htp := substOfPairs_tail_pair sList vt csT nVec pVec hn hp
  have hmemCore : forall i (hi : i < 16), R ((tmOwnRules M CM)[i]'(tmOwn_lt hi)) :=
    fun i hi => List.mem_append_right _ (List.getElem_mem (tmOwn_lt hi))
  have hpatBase : forall (sv0 : TMStateVal M) p,
      Membership.mem (.var (0, sList) :: sv0.toTerm CM :: (nTs ++ pTs)) p -> IsPattern p := fun sv0 p hpM => by
    rcases List.mem_cons.mp hpM with rfl | hpM; exact IsPattern.var _
    rcases List.mem_cons.mp hpM with rfl | hpM; exact (TMStateVal.toTerm_isData CM sv0).1
    rcases List.mem_append.mp hpM with hpN | hpP
    . match List.mem_map.mp hpN with | Exists.intro w (And.intro _ e) => rw [<- e]; exact IsPattern.var w
    . match List.mem_map.mp hpP with | Exists.intro w (And.intro _ e) => rw [<- e]; exact IsPattern.var w
  have hvarPrefix : forall (c : Term S) {g' : Subst S}
      (hlp : (.var (0, sList) :: c :: (nTs ++ pTs)).length = a + a + 2)
      (hv : forall j (hj : j < (.var (0, sList) :: c :: (nTs ++ pTs)).length) w,
        (.var (0, sList) :: c :: (nTs ++ pTs))[j]'hj = .var w ->
        sArgs[j]'(by rw [hArgsLen, <- hlp]; exact hj) = g' w),
      g' (0, sList) = csT /\ (mkVars 1 vt).map g' = nVec /\ (mkVars (1 + a) vt).map g' = pVec := by
    intro c g' hlp hv
    refine And.intro (hv 0 (Nat.zero_lt_succ _) (0, sList) rfl).symm (And.intro ?_ ?_)
    . refine List.ext_getElem (by rw [List.length_map, mkVars_length]; exact hn.symm) (fun i hi _ => ?_)
      have hia : i < a := by rw [List.length_map, mkVars_length] at hi; exact hi
      have hidx : i + 2 < (.var (0, sList) :: c :: (nTs ++ pTs)).length := by
        rw [hlp]; exact Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.lt_of_lt_of_le hia (Nat.le_add_right a a)))
      have hpatE : (.var (0, sList) :: c :: (nTs ++ pTs))[i + 2]'hidx =
          .var ((mkVars 1 vt)[i]'(by rw [mkVars_length]; exact hia)) := by
        dsimp only [nTs]; rw [List.getElem_cons_succ, List.getElem_cons_succ,
          List.getElem_append_left (by simp only [List.length_map, mkVars_length]; exact hia), List.getElem_map]
      have hvarE := hv (i + 2) hidx _ hpatE
      have hargE : sArgs[i + 2]'(by rw [hArgsLen, <- hlp]; exact hidx) = nVec[i]'(by rw [hn]; exact hia) := by
        dsimp only [sArgs]; rw [List.getElem_cons_succ, List.getElem_cons_succ,
            List.getElem_append_left (by rw [hn]; exact hia)]
      rw [List.getElem_map, <- hvarE, hargE]
    . refine List.ext_getElem (by rw [List.length_map, mkVars_length]; exact hp.symm) (fun j hj _ => ?_)
      have hja : j < a := by rw [List.length_map, mkVars_length] at hj; exact hj
      have hidx : a + j + 2 < (.var (0, sList) :: c :: (nTs ++ pTs)).length := by
        rw [hlp]; exact Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.add_lt_add_left hja a))
      have hpatE : (.var (0, sList) :: c :: (nTs ++ pTs))[a + j + 2]'hidx =
          .var ((mkVars (1 + a) vt)[j]'(by rw [mkVars_length]; exact hja)) := by
        dsimp only [nTs, pTs]; rw [List.getElem_cons_succ, List.getElem_cons_succ,
          List.getElem_append_right (by simp only [List.length_map, mkVars_length, a]; exact Nat.le_add_right a j)]
        simp only [List.length_map, mkVars_length, a, Nat.add_sub_cancel_left, List.getElem_map]
      have hvarE := hv (a + j + 2) hidx _ hpatE
      have hargE : sArgs[a + j + 2]'(by rw [hArgsLen, <- hlp]; exact hidx) = pVec[j]'(by rw [hp]; exact hja) := by
        dsimp only [sArgs]; rw [List.getElem_cons_succ, List.getElem_cons_succ,
          List.getElem_append_right (by rw [hn]; exact Nat.le_add_right a j)]
        simp only [hn, a, vt, Nat.add_sub_cancel_left]
      rw [List.getElem_map, <- hvarE, hargE]
  have hvarBase : forall (sv0 : TMStateVal M),
      forall i (hi : i < (.var (0, sList) :: sv0.toTerm CM :: (nTs ++ pTs)).length) w,
        (.var (0, sList) :: sv0.toTerm CM :: (nTs ++ pTs))[i]'hi = .var w ->
        sArgs[i]'(by rw [hArgsLen, <- hpatLen (sv0.toTerm CM)]; exact hi) = g w := by
    intro sv0 i hi w hw
    cases i with
    | zero => injection hw with e; subst e; exact htp.1.symm
    | succ j => cases j with
      | zero => cases sv0 <;> cases hw
      | succ k =>
        have hk : k < a + a := by
          rw [hpatLen (sv0.toTerm CM)] at hi; exact Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)
        cases Nat.lt_or_ge k a with
        | inl hka =>
          have hw' : nTs[k]'(by simp only [nTs, List.length_map, mkVars_length]; exact hka) = .var w := by
            rw [List.getElem_cons_succ, List.getElem_cons_succ,
              List.getElem_append_left (by simp only [nTs, List.length_map, mkVars_length]; exact hka)] at hw; exact hw
          simp only [nTs, List.getElem_map] at hw'; injection hw' with e; subst e
          dsimp only [sArgs]; rw [List.getElem_cons_succ, List.getElem_cons_succ,
              List.getElem_append_left (by rw [hn]; exact hka)]
          have hget := congrArg (fun l => l[k]?) htp.2.1
          rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [mkVars_length]; exact hka),
            List.getElem?_eq_getElem (by rw [hn]; exact hka)] at hget
          exact (Option.some.inj hget).symm
        | inr hge =>
          have hka2 : k - a < a := Nat.sub_lt_left_of_lt_add hge hk
          have hw' : pTs[k - a]'(by simp only [pTs, List.length_map, mkVars_length]; exact hka2) = .var w := by
            rw [List.getElem_cons_succ, List.getElem_cons_succ,
              List.getElem_append_right (by simp only [nTs, List.length_map, mkVars_length]; exact hge)] at hw
            simpa only [nTs, List.length_map, mkVars_length] using hw
          simp only [pTs, List.getElem_map] at hw'; injection hw' with e; subst e
          dsimp only [sArgs]
          rw [List.getElem_cons_succ, List.getElem_cons_succ, List.getElem_append_right (by rw [hn]; exact hge)]
          simp only [hn]
          have hget := congrArg (fun l => l[k - a]?) htp.2.2
          rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [mkVars_length]; exact hka2),
            List.getElem?_eq_getElem (by rw [hp]; exact hka2)] at hget
          exact (Option.some.inj hget).symm
  have hnvBase : forall (sv0 : TMStateVal M), sv0 = sv ->
      forall i (hi : i < (.var (0, sList) :: sv0.toTerm CM :: (nTs ++ pTs)).length),
        Not (Exists fun w => (.var (0, sList) :: sv0.toTerm CM :: (nTs ++ pTs))[i]'hi = .var w) ->
        EvalOnly R (sArgs[i]'(by rw [hArgsLen, <- hpatLen (sv0.toTerm CM)]; exact hi))
          (((.var (0, sList) :: sv0.toTerm CM :: (nTs ++ pTs))[i]'hi).subst g) := by
    intro sv0 heq i hi hnv; subst heq
    cases i with
    | zero => exact False.elim (hnv (Exists.intro _ rfl))
    | succ j => cases j with
      | zero =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero]
        have hsub : (sv0.toTerm CM).subst g = sv0.toTerm CM := by cases sv0 <;> rfl
        rw [hsub]; exact hst
      | succ k =>
        have hk : k < a + a := by
          rw [hpatLen (sv0.toTerm CM)] at hi; exact Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)
        cases Nat.lt_or_ge k a with
        | inl hka =>
          exact False.elim (hnv (Exists.intro _ (by
            rw [List.getElem_cons_succ, List.getElem_cons_succ,
              List.getElem_append_left (by simp only [nTs, List.length_map, mkVars_length]; exact hka),
                  List.getElem_map])))
        | inr hge =>
          exact False.elim (hnv (Exists.intro _ (by
            rw [List.getElem_cons_succ, List.getElem_cons_succ,
              List.getElem_append_right (by simp only [nTs, List.length_map, mkVars_length]; exact hge),
                  List.getElem_map])))
  have hmatch1 : forall (sv0 : TMStateVal M) {g' : Subst S}
      (hlp : (.var (0, sList) :: sv0.toTerm CM :: (nTs ++ pTs)).length = a + a + 2)
      (hnv' : forall j (hj : j < (.var (0, sList) :: sv0.toTerm CM :: (nTs ++ pTs)).length),
        Not (Exists fun w => (.var (0, sList) :: sv0.toTerm CM :: (nTs ++ pTs))[j]'hj = .var w) ->
        IsData (((.var (0, sList) :: sv0.toTerm CM :: (nTs ++ pTs))[j]'hj).subst g') /\
        SemiOutermost R (sArgs[j]'(by rw [hArgsLen, <- hlp]; exact hj))
          (((.var (0, sList) :: sv0.toTerm CM :: (nTs ++ pTs))[j]'hj).subst g')),
      sv0 = sv := by
    intro sv0 g' hlp hnv'
    have hso := hnv' 1 (by rw [hlp]; exact Nat.succ_lt_succ (Nat.zero_lt_succ _)) (fun hex =>
      match hex with | Exists.intro _ hw => by cases sv0 <;> cases hw)
    have hsub : (sv0.toTerm CM).subst g' = sv0.toTerm CM := by cases sv0 <;> rfl
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, hsub] at hso
    exact TMStateVal.toTerm_inj CM ((hst.2 _ hso.1).mp hso.2)
  have hrhs13 : ((tmOwnRules M CM)[13]'tmOwn_lt).rhs.subst g =
      Term.mkApps (.sym (.defn .findanswer : TMSym M CM)) (csT ::
        Term.mkApps (.sym (.defn .state : TMSym M CM)) (csT :: (nVec ++ pVec)) ::
        (nVec ++ List.ofFn fun i : Fin CM.argTys.length =>
          Term.mkApps (.sym (.base (.defn (CM.predSym i)) : TMSym M CM)) (csT :: pVec))) := by
    change (Term.mkApps (.sym (.defn .findanswer : TMSym M CM)) (.var (0, sList) ::
      Term.mkApps (.sym (.defn .state : TMSym M CM)) (.var (0, sList) :: (nTs ++ pTs)) ::
      (nTs ++ List.ofFn fun i : Fin CM.argTys.length =>
        Term.mkApps (.sym (.base (.defn (CM.predSym i)) : TMSym M CM)) (.var (0, sList) :: pTs)))).subst g =
      Term.mkApps (.sym (.defn .findanswer : TMSym M CM)) (csT ::
        Term.mkApps (.sym (.defn .state : TMSym M CM)) (csT :: (nVec ++ pVec)) ::
        (nVec ++ List.ofFn fun i : Fin CM.argTys.length =>
          Term.mkApps (.sym (.base (.defn (CM.predSym i)) : TMSym M CM)) (csT :: pVec)))
    have hg0' : g (0, sList) = csT := htp.1
    have hmn : nTs.map (Term.subst g) = nVec := by
      rw [show nTs = (mkVars 1 vt).map Term.var from rfl, map_subst_var_mkVars]; exact htp.2.1
    have hmp : pTs.map (Term.subst g) = pVec := by
      rw [show pTs = (mkVars (1 + a) vt).map Term.var from rfl, map_subst_var_mkVars]; exact htp.2.2
    simp only [Term.subst_mkApps, Term.subst, List.map_cons, List.map_append, hg0', hmn, hmp]
    rw [subst_vecOp g (.var (0, sList)) pTs csT pVec hg0' hmp CM.predSym]
  have huniq : forall (sv0 : TMStateVal M) (hsv0 : sv0 = sv) pats' rhs' (g' : Subst S) (hlp : pats'.length = a + a + 2),
      R (Rule.mk (Term.mkApps (.sym (.defn .findanswer : TMSym M CM)) pats') rhs') -> TypedSubst g' ->
      (forall j (hj : j < pats'.length) w, pats'[j]'hj = .var w ->
        sArgs[j]'(by rw [hArgsLen, <- hlp]; exact hj) = g' w) ->
      (forall j (hj : j < pats'.length), Not (Exists fun w => pats'[j]'hj = .var w) ->
        IsData ((pats'[j]'hj).subst g') /\
        SemiOutermost R (sArgs[j]'(by rw [hArgsLen, <- hlp]; exact hj)) ((pats'[j]'hj).subst g')) ->
      rhs'.subst g' = (match sv0 with
        | .fail => ((tmOwnRules M CM)[13]'tmOwn_lt).rhs.subst g
        | .st q => .sym (.base (.ctor (if decide (q = M.acceptState) then .cTrue else .cFalse)))) := by
    intro sv0 hsv0 pats' rhs' g' hlp hm' _ hv' hnv'; subst hsv0
    have ho := tmOwn_allowed_of_mem (d := .findanswer) hm'; unfold TMAllowed at ho
    rcases ho with e | e | e <;> (injection e with hl hr; have hpeq := (Term.mkApps_sym_inj hl).2; subst hpeq; subst hr)
    . have heq := hmatch1 .fail hlp hnv'
      subst heq
      have hpfx := hvarPrefix (.sym (.ctor .fail)) hlp hv'
      have hmn' : nTs.map (Term.subst g') = nVec := by
        rw [show nTs = (mkVars 1 vt).map Term.var from rfl, map_subst_var_mkVars]; exact hpfx.2.1
      have hmp' : pTs.map (Term.subst g') = pVec := by
        rw [show pTs = (mkVars (1 + a) vt).map Term.var from rfl, map_subst_var_mkVars]; exact hpfx.2.2
      rw [hrhs13]; change (Term.mkApps (.sym (.defn .findanswer : TMSym M CM)) (.var (0, sList) ::
        Term.mkApps (.sym (.defn .state : TMSym M CM)) (.var (0, sList) :: (nTs ++ pTs)) ::
        (nTs ++ List.ofFn fun i : Fin CM.argTys.length =>
          Term.mkApps (.sym (.base (.defn (CM.predSym i)) : TMSym M CM)) (.var (0, sList) :: pTs)))).subst g' = _
      simp only [Term.subst_mkApps, Term.subst, List.map_cons, List.map_append, hpfx.1, hmn', hmp']
      rw [subst_vecOp g' (.var (0, sList)) pTs csT pVec hpfx.1 hmp' CM.predSym]
    . have heq := hmatch1 (.st M.acceptState) hlp hnv'
      subst heq; simp only [decide_true, ite_true]; rfl
    . have heq := hmatch1 (.st M.rejectState) hlp hnv'
      subst heq; simp only [decide_eq_false (Ne.symm M.accept_ne_reject), Bool.false_eq_true, ite_false]; rfl
  rcases hsv with rfl | rfl | rfl
  . have hstep := appEquiv_of_matched_rule (sig := S) (R := R) (f := .defn .findanswer) rfl
      (hmemCore 13 (by decide)) (hpatBase .fail) (hArgsLen.trans (hpatLen _).symm)
      hg (hvarBase .fail) (hnvBase .fail rfl)
      (fun p' r' hm' => (harity p' r' hm').trans (hpatLen _).symm)
      (fun p' r' g' hlp hm' => huniq .fail rfl p' r' g' (by rw [hlp, hpatLen]) hm')
    change AppEquiv R _ (((tmOwnRules M CM)[13]'tmOwn_lt).rhs.subst g) at hstep
    rw [hrhs13] at hstep; exact hstep
  . have hstep := appEquiv_of_matched_rule (sig := S) (R := R) (f := .defn .findanswer) rfl
      (hmemCore 14 (by decide)) (hpatBase (.st M.acceptState)) (hArgsLen.trans (hpatLen _).symm)
      hg (hvarBase (.st M.acceptState)) (hnvBase (.st M.acceptState) rfl)
      (fun p' r' hm' => (harity p' r' hm').trans (hpatLen _).symm)
      (fun p' r' g' hlp hm' => huniq (.st M.acceptState) rfl p' r' g' (by rw [hlp, hpatLen]) hm')
    simpa only [Term.subst, decide_true, ite_true] using hstep
  . have hstep := appEquiv_of_matched_rule (sig := S) (R := R) (f := .defn .findanswer) rfl
      (hmemCore 15 (by decide)) (hpatBase (.st M.rejectState)) (hArgsLen.trans (hpatLen _).symm)
      hg (hvarBase (.st M.rejectState)) (hnvBase (.st M.rejectState) rfl)
      (fun p' r' hm' => (harity p' r' hm').trans (hpatLen _).symm)
      (fun p' r' g' hlp hm' => huniq (.st M.rejectState) rfl p' r' g' (by rw [hlp, hpatLen]) hm')
    simpa only [Term.subst, decide_eq_false (Ne.symm M.accept_ne_reject), Bool.false_eq_true, ite_false] using hstep


/-! ## Section 4: Stepwise TM Invariant and Theorem 4.8 (`InEKTime K L -> DecidableByConsFreeATRS K L`) -/

/-- Algebraic transition value at tape cell `p` of configuration `cfg`. -/
def evalTransitionCfg (M : KopTM) (cfg : TMConfig M) (p : Nat) : TMTransVal M :=
  if decide (p = cfg.head) then evalTransitionHelp M (.st cfg.state) (cfg.tape p) else .na

/-- One-step soundness of `evalStatey`: matches `tmStep M cfg = some cfg'` for all cells `p`,
handling saturated `succ` (`Nat.min (p + 1) cap`) whenever `cfg.head < cap`. -/
private theorem evalStatey_tmStep {M : KopTM} {cfg cfg' : TMConfig M} {cap p : Nat}
    (hstep : tmStep M cfg = some cfg') (hcap : cfg.head < cap) :
    evalStatey M
      (if decide (p = 0) then .na else evalTransitionCfg M cfg (p - 1))
      (evalTransitionCfg M cfg p)
      (evalTransitionCfg M cfg (Nat.min (p + 1) cap)) =
    if decide (p = cfg'.head) then .st cfg'.state else .fail := by
  have hevNa : forall k, Ne k cfg.head -> evalTransitionCfg M cfg k = .na := fun k hne => by
    simp only [evalTransitionCfg, decide_eq_false hne, Bool.false_eq_true, ite_false]
  have hevEnd : forall k, k = cfg.head -> (cfg.state = M.acceptState \/ cfg.state = M.rejectState) ->
      evalTransitionCfg M cfg k = .endTr cfg.state := fun k hk hhP => by
    subst hk; unfold evalTransitionCfg evalTransitionHelp; simp only [decide_true, decide_eq_true hhP, ite_true]
  have hevAct : forall k, k = cfg.head -> Not (cfg.state = M.acceptState \/ cfg.state = M.rejectState) ->
      let tr := M.delta cfg.state (cfg.tape cfg.head)
      evalTransitionCfg M cfg k = .act tr.1 tr.2.1 tr.2.2 := fun k hk hhN => by
    subst hk; unfold evalTransitionCfg evalTransitionHelp
    simp only [decide_true, decide_eq_false hhN, Bool.false_eq_true, ite_true, ite_false]
  have hsucc : evalTransitionCfg M cfg (Nat.min (p + 1) cap) = evalTransitionCfg M cfg (p + 1) := by
    dsimp only [Min.min, Nat.min]
    cases Nat.lt_or_ge cap (p + 1) with
    | inl hlt =>
      rw [ite_of_false (Nat.not_le_of_gt hlt),
        hevNa (p + 1) (Nat.ne_of_gt (Nat.lt_trans hcap hlt)),
        hevNa cap (Nat.ne_of_gt hcap)]
    | inr hle => rw [ite_of_true hle]
  rw [hsucc]
  unfold tmStep at hstep
  cases hh : decide (cfg.state = M.acceptState \/ cfg.state = M.rejectState) with
  | true =>
    have hhP : cfg.state = M.acceptState \/ cfg.state = M.rejectState := of_decide_eq_true hh
    rw [ite_of_true hhP] at hstep; cases Option.some.inj hstep
    cases Nat.lt_trichotomy p cfg.head with
    | inl hlt =>
      have harg0 : (if decide (p = 0) then TMTransVal.na else evalTransitionCfg M cfg (p - 1)) = .na := by
        cases p with
        | zero => rfl
        | succ k =>
          simp only [Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ite_false, Nat.succ_sub_one]
          exact hevNa k (Nat.ne_of_lt (Nat.lt_trans (Nat.lt_succ_self k) hlt))
      rw [harg0, hevNa p (Nat.ne_of_lt hlt)]
      simp only [decide_eq_false (Nat.ne_of_lt hlt), Bool.false_eq_true, ite_false]
      cases hp1 : decide (p + 1 = cfg.head) with
      | false => rw [hevNa (p + 1) (of_decide_eq_false hp1)]; rfl
      | true => rw [hevEnd (p + 1) (of_decide_eq_true hp1) hhP]; rfl
    | inr hor => cases hor with
      | inl heq =>
        have harg0 : (if decide (p = 0) then TMTransVal.na else evalTransitionCfg M cfg (p - 1)) = .na := by
          cases p with
          | zero => rfl
          | succ k =>
            simp only [Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ite_false, Nat.succ_sub_one]
            exact hevNa k (by rw [<- heq]; exact Nat.ne_of_lt (Nat.lt_succ_self k))
        rw [harg0, hevEnd p heq hhP, hevNa (p + 1) (by rw [heq]; exact Nat.ne_of_gt (Nat.lt_succ_self _))]
        simp only [decide_eq_true heq, ite_true, evalStatey]
      | inr hgt =>
        have hp0 : Ne p 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hgt)
        rw [hevNa p (Nat.ne_of_gt hgt), hevNa (p + 1) (Nat.ne_of_gt (Nat.lt_trans hgt (Nat.lt_succ_self p)))]
        simp only [decide_eq_false hp0, decide_eq_false (Nat.ne_of_gt hgt), Bool.false_eq_true, ite_false]
        cases hp1 : decide (p - 1 = cfg.head) with
        | false => rw [hevNa (p - 1) (of_decide_eq_false hp1)]; rfl
        | true => rw [hevEnd (p - 1) (of_decide_eq_true hp1) hhP]; rfl
  | false =>
    have hhN : Not (cfg.state = M.acceptState \/ cfg.state = M.rejectState) := of_decide_eq_false hh
    rw [ite_of_false hhN] at hstep; dsimp only at hstep
    cases hdir : (M.delta cfg.state (cfg.tape cfg.head)).2.1 with
    | R =>
      rw [hdir] at hstep; cases Option.some.inj hstep
      cases hp1 : decide (p = cfg.head + 1) with
      | true =>
        have heq : p = cfg.head + 1 := of_decide_eq_true hp1
        have hp0 : Ne p 0 := by rw [heq]; exact Nat.succ_ne_zero _
        simp only [decide_eq_false hp0, Bool.false_eq_true, ite_false, ite_true]
        rw [hevAct (p - 1) (by rw [heq, Nat.add_sub_cancel]) hhN]
        rw [hdir]; rfl
      | false =>
        have hne1 : Ne p (cfg.head + 1) := of_decide_eq_false hp1
        have harg0 : (if decide (p = 0) then TMTransVal.na else evalTransitionCfg M cfg (p - 1)) = .na := by
          cases p with
          | zero => rfl
          | succ k =>
            simp only [Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ite_false, Nat.succ_sub_one]
            exact hevNa k (fun e => hne1 (congrArg Nat.succ e))
        rw [harg0]
        simp only [Bool.false_eq_true, ite_false]
        cases hp0 : decide (p = cfg.head) with
        | true =>
          have hpeq := of_decide_eq_true hp0
          rw [hevAct p hpeq hhN, hevNa (p + 1) (by rw [hpeq]; exact Nat.ne_of_gt (Nat.lt_succ_self _))]; rfl
        | false =>
          rw [hevNa p (of_decide_eq_false hp0)]
          cases hp2 : decide (p + 1 = cfg.head) with
          | true => rw [hevAct (p + 1) (of_decide_eq_true hp2) hhN, hdir]; rfl
          | false => rw [hevNa (p + 1) (of_decide_eq_false hp2)]; rfl
    | L =>
      rw [hdir] at hstep
      cases hhd : cfg.head with
      | zero => rw [hhd] at hstep; cases hstep
      | succ h' =>
        rw [hhd] at hstep; cases Option.some.inj hstep
        cases hp0 : decide (p = h') with
        | true =>
          have heq : p = h' := of_decide_eq_true hp0
          have harg0 : (if decide (p = 0) then TMTransVal.na else evalTransitionCfg M cfg (p - 1)) = .na := by
            cases p with
            | zero => rfl
            | succ k =>
              simp only [Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ite_false, Nat.succ_sub_one]
              exact hevNa k (by
                rw [hhd, <- heq]
                exact Nat.ne_of_lt (Nat.lt_trans (Nat.lt_succ_self k) (Nat.lt_succ_self _)))
          rw [harg0, hevNa p (by rw [hhd, heq]; exact Nat.ne_of_lt (Nat.lt_succ_self _)),
            hevAct (p + 1) (by rw [hhd, heq]) hhN]
          simp only [ite_true]; rw [hdir, hhd]; rfl
        | false =>
          have hne' : Ne p h' := of_decide_eq_false hp0
          rw [hevNa (p + 1) (by rw [hhd]; exact fun e => hne' (Nat.succ.inj e))]
          simp only [Bool.false_eq_true, ite_false]
          cases hpz : decide (p = 0) with
          | true =>
            simp only [ite_true]; rw [hevNa p
                (by rw [hhd, of_decide_eq_true hpz]; exact Nat.ne_of_lt (Nat.succ_pos _))]; rfl
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            cases hpm1 : decide (p - 1 = cfg.head) with
            | true => rw [hevAct (p - 1) (of_decide_eq_true hpm1) hhN, hdir]; rfl
            | false =>
              rw [hevNa (p - 1) (of_decide_eq_false hpm1)]
              cases hpeq : decide (p = cfg.head) with
              | true => rw [hevAct p (of_decide_eq_true hpeq) hhN]; rfl
              | false => rw [hevNa p (of_decide_eq_false hpeq)]; rfl

/-- Stepwise simulation invariant for all `n <= CM.P x.length - 1`: `state`, `tape`, and `transition`
evaluate exclusively to the exact `TMConfig` at step `n`. -/
private theorem tm_sim_invariant (M : KopTM) (CM : CountingModule) (x : List Bool) :
    forall (n : Nat), n <= CM.P x.length - 1 ->
    forall {cfg : TMConfig M}, tmRun M n (initConfig M x) = some cfg ->
    forall {nVec pVec : List (Term (tmSig M CM))} {p : Nat},
      CM.Rep (tmLift M CM) (FinATRS.mk (tmAllRules M CM)).toRuleSet (tmLift_extendsDisjoint M CM) x nVec n ->
      CM.Rep (tmLift M CM) (FinATRS.mk (tmAllRules M CM)).toRuleSet (tmLift_extendsDisjoint M CM) x pVec p ->
      EvalOnly (FinATRS.mk (tmAllRules M CM)).toRuleSet
        (Term.mkApps (.sym (.defn .state : TMSym M CM)) ((tmLift M CM).mapTerm (encodeBitsBase x) :: (nVec ++ pVec)))
        ((if decide (p = cfg.head) then TMStateVal.st cfg.state else .fail).toTerm CM) /\
      EvalOnly (FinATRS.mk (tmAllRules M CM)).toRuleSet
        (Term.mkApps (.sym (.defn .tape : TMSym M CM)) ((tmLift M CM).mapTerm (encodeBitsBase x) :: (nVec ++ pVec)))
        (tmSymTerm M CM (cfg.tape p)) /\
      EvalOnly (FinATRS.mk (tmAllRules M CM)).toRuleSet
        (Term.mkApps (.sym (.defn .transition : TMSym M CM))
            ((tmLift M CM).mapTerm (encodeBitsBase x) :: (nVec ++ pVec)))
        ((evalTransitionCfg M cfg p).toTerm CM) := by
  let R := (FinATRS.mk (tmAllRules M CM)).toRuleSet; let emb := tmLift M CM
  let csT := emb.mapTerm (encodeBitsBase (dType := CM.defType) x)
  have hcsTy : HasType csT (.base (.base .list)) := emb.hasType_mapTerm (encodeBitsBase_hasType x)
  have hMkTrans : forall {n0 : Nat} {cfg : TMConfig M} {nVec pVec : List (Term (tmSig M CM))} {p : Nat}
      (hn : CM.Rep emb R (tmLift_extendsDisjoint M CM) x nVec n0)
      (hp : CM.Rep emb R (tmLift_extendsDisjoint M CM) x pVec p)
      (hst : EvalOnly R (Term.mkApps (.sym (.defn .state : TMSym M CM)) (csT :: (nVec ++ pVec)))
        ((if decide (p = cfg.head) then TMStateVal.st cfg.state else .fail).toTerm CM))
      (htp : EvalOnly R (Term.mkApps (.sym (.defn .tape : TMSym M CM)) (csT :: (nVec ++ pVec)))
        (tmSymTerm M CM (cfg.tape p))),
      EvalOnly R (Term.mkApps (.sym (.defn .transition : TMSym M CM)) (csT :: (nVec ++ pVec)))
        ((evalTransitionCfg M cfg p).toTerm CM) := by
    intro n0 cfg nVec pVec p hn hp hst htp
    have hnt_ := rep_tm_types hn
    have hnL := hnt_.1
    have hnT := hnt_.2
    have hpt_ := rep_tm_types hp
    have hpL := hpt_.1
    have hpT := hpt_.2
    have htr := tm_transition_eval hcsTy hnL hnT hpL hpT hst htp
    have heq : evalTransitionHelp M (if decide (p = cfg.head) then .st cfg.state else .fail) (cfg.tape p) =
        evalTransitionCfg M cfg p := by
      cases h : decide (p = cfg.head) with
      | false => unfold evalTransitionCfg; simp only [h, Bool.false_eq_true, ite_false]; rfl
      | true => unfold evalTransitionCfg; simp only [h, ite_true]
    rw [heq] at htr; exact htr
  intro n
  induction n with
  | zero =>
    intro _ cfg hrun nVec pVec p hn hp
    cases Option.some.inj hrun
    have hst := (tm_zero_dispatch true hn hp).evalOnly (tm_state0_eval hp)
    have htp := (tm_zero_dispatch false hn hp).evalOnly (tm_inputtape_eval hp)
    exact And.intro hst (And.intro htp (hMkTrans hn hp hst htp))
  | succ k ih =>
    intro hkle cfg hrun nVec pVec p hn hp
    have hk_lt : k < CM.P x.length - 1 := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hkle
    have hk_le : k <= CM.P x.length - 1 := Nat.le_of_lt hk_lt
    unfold tmRun at hrun
    cases hprev : tmRun M k (initConfig M x) with
    | none => rw [hprev] at hrun; cases hrun
    | some cfgK =>
      rw [hprev] at hrun; dsimp only at hrun
      have hheadK := tmRun_head_le M x k hprev
      have hcap : cfgK.head < CM.P x.length - 1 := Nat.lt_of_le_of_lt hheadK hk_lt
      have hpredN := CM.rep_pred hn; rw [Nat.succ_sub_one] at hpredN
      have hpredP := CM.rep_pred hp; have hsuccP := CM.rep_succ hp
      have hnt_ := rep_tm_types hn
      have hnL := hnt_.1
      have hnT := hnt_.2
      have hpt_ := rep_tm_types hp
      have hpL := hpt_.1
      have hpT := hpt_.2
      have hpnt_ := rep_tm_types hpredN; have hpnL := hpnt_.1; have hpnT := hpnt_.2
      have hppt_ := rep_tm_types hpredP
      have hppL := hppt_.1
      have hppT := hppt_.2
      have hspt_ := rep_tm_types hsuccP
      have hspL := hspt_.1
      have hspT := hspt_.2
      have hih0 := (ih hk_le hprev hpredN hpredP).2.2
      have hih1 := (ih hk_le hprev hpredN hp).2.2
      have hih2 := (ih hk_le hprev hpredN hsuccP).2.2
      have htpK := (ih hk_le hprev hpredN hp).2.1
      have hst : EvalOnly R (Term.mkApps (.sym (.defn .state : TMSym M CM)) (csT :: (nVec ++ pVec)))
          ((if decide (p = cfg.head) then TMStateVal.st cfg.state else .fail).toTerm CM) := by
        have hs1 := tm_zero_dispatch true hn hp
        simp only [Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ite_false] at hs1
        have hpredEq : (List.ofFn fun i : Fin CM.argTys.length =>
            Term.mkApps (.sym (.base (.defn (CM.predSym i)) : TMSym M CM)) (csT :: nVec)) =
            List.ofFn fun i : Fin CM.argTys.length =>
              Term.mkApps (.app (.sym ((tmLift M CM).mapSym (.defn (CM.predSym i)))) csT) nVec := rfl
        have hs2 := tm_statex_step hcsTy hpnL hpnT hpL hpT
        have htr0Ty := hasType_tmOwn_np (d := .transition) (ret := .base .trans) rfl hcsTy hpnL hppL hpnT hppT
        have htr1Ty := hasType_tmOwn_np (d := .transition) (ret := .base .trans) rfl hcsTy hpnL hpL hpnT hpT
        have htr2Ty := hasType_tmOwn_np (d := .transition) (ret := .base .trans) rfl hcsTy hpnL hspL hpnT hspT
        have hifte := tm_ifte_equiv (M := M) (CM := CM) (Or.inr (Or.inr (And.intro rfl rfl)))
          (rfl : HasType (.sym (.ctor .na) : Term (tmSig M CM)) (.base .trans)) htr0Ty (bv := decide (p = 0))
          (CM.rep_zero hp)
        have hzeroTy : HasType (Term.mkApps (.sym (.base (.defn CM.zeroSym) : TMSym M CM)) (csT :: pVec))
            (.base (.base .bool)) :=
          hasType_mkApps_of_foldr (sig := tmSig M CM) (tys := .base (.base .list) :: tmVecTys CM)
            (by unfold HasType Term.typeOf?; change some (SType.map TMSort.base (CM.defType CM.zeroSym)) = _
                rw [CM.zeroSym_type, <- SType.foldr_arr_base, SType.map_foldr_arr]; rfl)
            (by simp only [List.length_cons, hpL])
            (fun m hm =>
                ht_cs_single hcsTy hpL hpT m
                    (by simp only [List.length_cons, hpL] at hm; simp only [List.length_cons]; exact hm))
        let predN := List.ofFn fun i : Fin CM.argTys.length =>
          Term.mkApps (.sym ((tmLift M CM).mapSym (.defn (CM.predSym i)))) (csT :: nVec)
        let predP := List.ofFn fun i : Fin CM.argTys.length =>
          Term.mkApps (.sym ((tmLift M CM).mapSym (.defn (CM.predSym i)))) (csT :: pVec)
        have harg0Ty : HasType (Term.mkApps (.sym (.defn .ifteTrans : TMSym M CM))
            [Term.mkApps (.sym (.base (.defn CM.zeroSym) : TMSym M CM)) (csT :: pVec),
             .sym (.ctor .na),
             Term.mkApps (.sym (.defn .transition : TMSym M CM)) (csT :: (predN ++ predP))]) (.base .trans) :=
          hasType_mkApps_of_foldr (sig := tmSig M CM) (tys := [.base (.base .bool), .base .trans, .base .trans]) rfl rfl
            (fun j hj => by
              cases j with
              | zero => exact hzeroTy
              | succ m => cases m with
                | zero => exact rfl
                | succ r => cases r with
                  | zero => exact htr0Ty
                  | succ _ => exact False.elim (Nat.not_lt_zero _
                      (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)))))
        have harg0 : EvalOnly R (Term.mkApps (.sym (.defn .ifteTrans : TMSym M CM))
            [Term.mkApps (.sym (.base (.defn CM.zeroSym) : TMSym M CM)) (csT :: pVec),
             .sym (.ctor .na),
             Term.mkApps (.sym (.defn .transition : TMSym M CM)) (csT :: (predN ++ predP))])
            ((if decide (p = 0) then TMTransVal.na else evalTransitionCfg M cfgK (p - 1)).toTerm CM) := by
          cases hz : decide (p = 0) with
          | false =>
            simp only [hz, Bool.false_eq_true, ite_false] at hifte
            exact hifte.evalOnly hih0
          | true =>
            simp only [hz, ite_true] at hifte
            exact hifte.evalOnly (evalOnly_of_data (tmLift_extendsDisjoint M CM).no_ctor_rules
              (TMTransVal.toTerm_isData CM .na))
        have hsy := tm_statey_eval harg0Ty htr1Ty htr2Ty harg0 hih1 hih2
        rw [evalStatey_tmStep hrun hcap] at hsy
        rw [hpredEq] at hs1
        exact (hs1.trans hs2).evalOnly hsy
      have htp : EvalOnly R (Term.mkApps (.sym (.defn .tape : TMSym M CM)) (csT :: (nVec ++ pVec)))
          (tmSymTerm M CM (cfg.tape p)) := by
        have ht1 := tm_zero_dispatch false hn hp
        simp only [Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ite_false] at ht1
        have hpredEq : (List.ofFn fun i : Fin CM.argTys.length =>
            Term.mkApps (.sym (.base (.defn (CM.predSym i)) : TMSym M CM)) (csT :: nVec)) =
            List.ofFn fun i : Fin CM.argTys.length =>
              Term.mkApps (.app (.sym ((tmLift M CM).mapSym (.defn (CM.predSym i)))) csT) nVec := rfl
        rw [hpredEq] at ht1
        have ht2 := tm_tapex_step hcsTy hpnL hpnT hpL hpT
        unfold tmStep at hrun
        cases hh : decide (cfgK.state = M.acceptState \/ cfgK.state = M.rejectState) with
        | true =>
          have hhP := of_decide_eq_true hh
          have hval : evalTransitionCfg M cfgK p =
              if decide (p = cfgK.head) then .endTr cfgK.state else .na := by
            cases hpK : decide (p = cfgK.head) with
            | false => unfold evalTransitionCfg; simp only [hpK, Bool.false_eq_true, ite_false]
            | true => unfold evalTransitionCfg evalTransitionHelp; simp only [hpK, hh, ite_true]
          rw [hval] at hih1
          cases hpK : decide (p = cfgK.head) with
          | true =>
            simp only [hpK, ite_true] at hih1
            have htAll := ht1.trans (ht2.trans (tm_tapey_step hcsTy hpnL hpnT hpL hpT hih1))
            rw [ite_of_true hhP] at hrun; cases Option.some.inj hrun
            exact htAll.evalOnly htpK
          | false =>
            simp only [hpK, Bool.false_eq_true, ite_false] at hih1
            have htAll := ht1.trans (ht2.trans (tm_tapey_step hcsTy hpnL hpnT hpL hpT hih1))
            rw [ite_of_true hhP] at hrun; cases Option.some.inj hrun
            exact htAll.evalOnly htpK
        | false =>
          have hhN := of_decide_eq_false hh
          have hval : evalTransitionCfg M cfgK p = if decide (p = cfgK.head) then
              .act (M.delta cfgK.state (cfgK.tape cfgK.head)).1
                (M.delta cfgK.state (cfgK.tape cfgK.head)).2.1
                (M.delta cfgK.state (cfgK.tape cfgK.head)).2.2 else .na := by
            cases hpK : decide (p = cfgK.head) with
            | false => unfold evalTransitionCfg; simp only [hpK, Bool.false_eq_true, ite_false]
            | true =>
              have hpEq := of_decide_eq_true hpK
              unfold evalTransitionCfg evalTransitionHelp
              simp only [hpEq, decide_true, hh, Bool.false_eq_true, ite_false, ite_true]
          rw [hval] at hih1
          rw [ite_of_false hhN] at hrun; dsimp only at hrun
          have htapeEq : cfg.tape p = if p = cfgK.head then (M.delta cfgK.state (cfgK.tape cfgK.head)).1
              else cfgK.tape p := by
            cases hdir : (M.delta cfgK.state (cfgK.tape cfgK.head)).2.1 with
            | R => rw [hdir] at hrun; cases Option.some.inj hrun; rfl
            | L =>
              rw [hdir] at hrun
              cases hhd : cfgK.head with
              | zero => rw [hhd] at hrun; cases hrun
              | succ h' => rw [hhd] at hrun; cases Option.some.inj hrun; rfl
          cases hpK : decide (p = cfgK.head) with
          | true =>
            have heq : p = cfgK.head := of_decide_eq_true hpK
            simp only [hpK, ite_true] at hih1
            have htAll := ht1.trans (ht2.trans (tm_tapey_step hcsTy hpnL hpnT hpL hpT hih1))
            rw [htapeEq, ite_of_true heq]
            exact htAll.evalOnly (evalOnly_of_data (tmLift_extendsDisjoint M CM).no_ctor_rules
              (tmSymTerm_isData M CM _))
          | false =>
            have hne : Not (p = cfgK.head) := of_decide_eq_false hpK
            simp only [hpK, Bool.false_eq_true, ite_false] at hih1
            have htAll := ht1.trans (ht2.trans (tm_tapey_step hcsTy hpnL hpnT hpL hpT hih1))
            rw [htapeEq, ite_of_false hne]
            exact htAll.evalOnly htpK
      exact And.intro hst (And.intro htp (hMkTrans hn hp hst htp))

/-- Evaluates `findanswer csT stTerm (sVec ++ pVec)` to `.cTrue` or `.cFalse` when `cfgS` halted at
step `S = CM.P x.length - 1`, `cfgS.head <= p`, and `stTerm` evaluates to `fail`. -/
private theorem tm_findanswer_eval {M : KopTM} {CM : CountingModule} {x : List Bool}
    {cfgS : TMConfig M} (hrunS : tmRun M (CM.P x.length - 1) (initConfig M x) = some cfgS)
    (hh : cfgS.state = M.acceptState \/ cfgS.state = M.rejectState)
    {sVec : List (Term (tmSig M CM))}
    (hs : CM.Rep (tmLift M CM) (FinATRS.mk (tmAllRules M CM)).toRuleSet (tmLift_extendsDisjoint M CM)
      x sVec (CM.P x.length - 1)) :
    forall (p : Nat) {pVec : List (Term (tmSig M CM))} {stTerm : Term (tmSig M CM)},
      cfgS.head <= p ->
      CM.Rep (tmLift M CM) (FinATRS.mk (tmAllRules M CM)).toRuleSet (tmLift_extendsDisjoint M CM) x pVec p ->
      EvalOnly (FinATRS.mk (tmAllRules M CM)).toRuleSet stTerm (.sym (.ctor .fail)) ->
      EvalOnly (FinATRS.mk (tmAllRules M CM)).toRuleSet
        (Term.mkApps (.sym (.defn .findanswer : TMSym M CM))
          ((tmLift M CM).mapTerm (encodeBitsBase x) :: stTerm :: (sVec ++ pVec)))
        (.sym (.base (.ctor (if decide (cfgS.state = M.acceptState) then .cTrue else .cFalse)))) := by
  let R := (FinATRS.mk (tmAllRules M CM)).toRuleSet; let emb := tmLift M CM
  let csT := emb.mapTerm (encodeBitsBase (dType := CM.defType) x)
  have hcsTy : HasType csT (.base (.base .list)) := emb.hasType_mapTerm (encodeBitsBase_hasType x)
  have hst_ := rep_tm_types hs; have hsL := hst_.1; have hsT := hst_.2
  have hAnsData : IsData (.sym (.base (.ctor (if decide (cfgS.state = M.acceptState) then .cTrue else .cFalse))) :
      Term (tmSig M CM)) := by
    cases h : decide (cfgS.state = M.acceptState) <;>
      exact And.intro (IsPattern.ctor (sig := tmSig M CM) _ [] (.base .bool) rfl rfl
        (fun _ hm => False.elim (List.not_mem_nil hm))) rfl
  intro p
  induction p with
  | zero =>
    intro pVec stTerm hle hp hfail
    have hhd0 : cfgS.head = 0 := Nat.eq_zero_of_le_zero hle
    have hpt_ := rep_tm_types hp; have hpL := hpt_.1; have hpT := hpt_.2
    have hstep := tm_findanswer_equiv (hsv := Or.inl rfl) hcsTy hsL hsT hpL hpT hfail
    have hst := (tm_sim_invariant M CM x (CM.P x.length - 1) (Nat.le_refl _) hrunS hs hp).1
    simp only [hhd0, decide_true, ite_true] at hst
    have hpr := CM.rep_pred hp; have hprt_ := rep_tm_types hpr; have hprL := hprt_.1; have hprT := hprt_.2
    have hsv : TMStateVal.st cfgS.state = .fail \/ TMStateVal.st cfgS.state = .st M.acceptState \/
        TMStateVal.st cfgS.state = .st M.rejectState := by
      rcases hh with ha | hr; exact Or.inr (Or.inl (congrArg TMStateVal.st ha))
      exact Or.inr (Or.inr (congrArg TMStateVal.st hr))
    have hfin := tm_findanswer_equiv hsv hcsTy hsL hsT hprL hprT hst
    exact (hstep.trans hfin).evalOnly (evalOnly_of_data (tmLift_extendsDisjoint M CM).no_ctor_rules hAnsData)
  | succ k ih =>
    intro pVec stTerm hle hp hfail
    have hpt_ := rep_tm_types hp; have hpL := hpt_.1; have hpT := hpt_.2
    have hstep := tm_findanswer_equiv (hsv := Or.inl rfl) hcsTy hsL hsT hpL hpT hfail
    have hpr := CM.rep_pred hp; rw [Nat.succ_sub_one] at hpr
    have hst := (tm_sim_invariant M CM x (CM.P x.length - 1) (Nat.le_refl _) hrunS hs hp).1
    cases hkh : decide (k + 1 = cfgS.head) with
    | true =>
      have heq := of_decide_eq_true hkh
      simp only [heq, decide_true, ite_true] at hst
      have hprt_ := rep_tm_types hpr; have hprL := hprt_.1; have hprT := hprt_.2
      have hsv : TMStateVal.st cfgS.state = .fail \/ TMStateVal.st cfgS.state = .st M.acceptState \/
          TMStateVal.st cfgS.state = .st M.rejectState := by
        rcases hh with ha | hr; exact Or.inr (Or.inl (congrArg TMStateVal.st ha))
        exact Or.inr (Or.inr (congrArg TMStateVal.st hr))
      have hfin := tm_findanswer_equiv hsv hcsTy hsL hsT hprL hprT hst
      exact (hstep.trans hfin).evalOnly (evalOnly_of_data (tmLift_extendsDisjoint M CM).no_ctor_rules hAnsData)
    | false =>
      have hne : Ne (k + 1) cfgS.head := of_decide_eq_false hkh
      simp only [hkh, Bool.false_eq_true, ite_false] at hst
      have hkle : cfgS.head <= k := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hle (Ne.symm hne))
      exact hstep.evalOnly (ih hkle hpr hst)

/-- Evaluates `decide csT` exclusively to `.cTrue` or `.cFalse` whenever `M` halts in `T <= CM.P x.length - 1` steps. -/
private theorem tm_decide_eval {M : KopTM} {CM : CountingModule} {x : List Bool} {T : Nat} {cfgT : TMConfig M}
    (hT : T <= CM.P x.length - 1) (hrun : tmRun M T (initConfig M x) = some cfgT)
    (hh : cfgT.state = M.acceptState \/ cfgT.state = M.rejectState) :
    EvalOnly (FinATRS.mk (tmAllRules M CM)).toRuleSet
      (.app (.sym (.defn .decide : TMSym M CM)) ((tmLift M CM).mapTerm (encodeBitsBase x)))
      (.sym (.base (.ctor (if decide (cfgT.state = M.acceptState) then .cTrue else .cFalse)))) := by
  let R := (FinATRS.mk (tmAllRules M CM)).toRuleSet; let emb := tmLift M CM
  let csT := emb.mapTerm (encodeBitsBase (dType := CM.defType) x)
  have hcsTy : HasType csT (.base (.base .list)) := emb.hasType_mapTerm (encodeBitsBase_hasType x)
  have hS : T + (CM.P x.length - 1 - T) = CM.P x.length - 1 := Nat.add_sub_cancel' hT
  have hrunS : tmRun M (CM.P x.length - 1) (initConfig M x) = some cfgT := by
    rw [<- hS]; exact tmRun_stationary M hrun hh _
  have hhdS : cfgT.head <= CM.P x.length - 1 := tmRun_head_le M x _ hrunS
  have hfail : EvalOnly R (.sym (.ctor .fail)) (TMStateVal.fail.toTerm CM) :=
    evalOnly_of_data (tmLift_extendsDisjoint M CM).no_ctor_rules (TMStateVal.toTerm_isData CM .fail)
  have hstep := tm_decide_step (M := M) (CM := CM) hcsTy
  have hfind := tm_findanswer_eval hrunS hh (CM.rep_seed emb R (tmLift_extendsDisjoint M CM) x)
    (CM.P x.length - 1) hhdS (CM.rep_seed emb R (tmLift_extendsDisjoint M CM) x) hfail
  exact hstep.evalOnly hfind

/-- Packages the repaired Figure 2 simulation ATRS for `M` and `CM` as a `DeciderATRS`. -/
def tmDeciderATRS (M : KopTM) (CM : CountingModule) : DeciderATRS where
  sig := tmSig M CM
  allSorts := TMSort.allSorts
  allSorts_complete := TMSort.allSorts_complete
  allSyms := tmAllSyms M CM
  allSyms_complete := tmAllSyms_complete M CM
  atrs := FinATRS.mk (tmAllRules M CM)
  sortList := .base .list
  sortSymb := .base .symb
  sortBool := .base .bool
  cNil := .base (.ctor .cNil)
  cCons := .base (.ctor .cCons)
  cBit0 := .base (.ctor .cBit0)
  cBit1 := .base (.ctor .cBit1)
  cTrue := .base (.ctor .cTrue)
  cFalse := .base (.ctor .cFalse)
  dDecide := .defn .decide
  cNil_ctor := rfl
  cNil_type := rfl
  cCons_ctor := rfl
  cCons_type := rfl
  cBit0_ctor := rfl
  cBit0_type := rfl
  cBit1_ctor := rfl
  cBit1_type := rfl
  cTrue_ctor := rfl
  cTrue_type := rfl
  cFalse_ctor := rfl
  cFalse_type := rfl
  cTrue_ne_cFalse := fun h => nomatch h
  cBit0_ne_cBit1 := fun h => nomatch h
  dDecide_defn := rfl
  dDecide_type := rfl

/-- The order of `tmDeciderATRS M CM` is bounded by `CM.orderBound`. -/
theorem tmDeciderATRS_order_le (M : KopTM) (CM : CountingModule) :
    (tmDeciderATRS M CM).order <= CM.orderBound :=
  tmSig_order_le M CM

/-- `DeciderATRS.encodeBits` agrees with the lifted `encodeBitsBase` representation. -/
theorem tmDeciderATRS_encodeBits_eq (M : KopTM) (CM : CountingModule) :
    forall x : List Bool,
      (tmDeciderATRS M CM).encodeBits x =
        (tmLift M CM).mapTerm (encodeBitsBase (dType := CM.defType) x)
  | [] => rfl
  | b :: bs => by
    have ih := tmDeciderATRS_encodeBits_eq M CM bs
    cases b with
    | false => dsimp only [DeciderATRS.encodeBits, encodeBitsBase, SigLift.mapTerm, tmLift]; rw [ih]; rfl
    | true => dsimp only [DeciderATRS.encodeBits, encodeBitsBase, SigLift.mapTerm, tmLift]; rw [ih]; rfl

/-- **Choice-Free Simulation Equivalence (`thm48_tm_sim_equiv`):**
If `M` halts at step `T <= CM.P x.length - 1` in `cfgT`, then `decide (encodeBits x)` reduces to
`true` iff `cfgT.state = M.acceptState`, and to `false` iff `cfgT.state = M.rejectState`. -/
theorem thm48_tm_sim_equiv (M : KopTM) (CM : CountingModule) (x : List Bool) {T : Nat} {cfgT : TMConfig M}
    (hT : T <= CM.P x.length - 1) (hrun : tmRun M T (initConfig M x) = some cfgT)
    (hh : cfgT.state = M.acceptState \/ cfgT.state = M.rejectState) :
    (RedStar (Step (tmDeciderATRS M CM).atrs.toRuleSet)
       (.app (.sym (tmDeciderATRS M CM).dDecide) ((tmDeciderATRS M CM).encodeBits x))
       (.sym (tmDeciderATRS M CM).cTrue) <-> cfgT.state = M.acceptState) /\
    (RedStar (Step (tmDeciderATRS M CM).atrs.toRuleSet)
       (.app (.sym (tmDeciderATRS M CM).dDecide) ((tmDeciderATRS M CM).encodeBits x))
       (.sym (tmDeciderATRS M CM).cFalse) <-> cfgT.state = M.rejectState) := by
  let D := tmDeciderATRS M CM
  let s : Term D.sig := .app (.sym D.dDecide) (D.encodeBits x)
  have hwt : WellTyped s := Exists.intro (.base D.sortBool)
    (HasType.app (by unfold HasType Term.typeOf?; rw [D.dDecide_type]) (D.encodeBits_hasType x))
  have hbasic : IsBasic s := Exists.intro D.dDecide (Exists.intro [D.encodeBits x] (Exists.intro D.sortBool
    (And.intro D.dDecide_defn (And.intro rfl (And.intro
      (HasType.app (by unfold HasType Term.typeOf?; rw [D.dDecide_type]) (D.encodeBits_hasType x))
      (fun a ha => by
        cases List.mem_cons.mp ha with
        | inl e => subst e; exact D.encodeBits_isData x
        | inr hn => exact False.elim (List.not_mem_nil hn)))))))
  have hredIff : forall d : Term D.sig, IsData d ->
      (RedStar (Step D.atrs.toRuleSet) s d <-> SemiOutermost D.atrs.toRuleSet s d) :=
    fun d hd => redStar_data_iff_semiOutermost (tmAllRules_validCF M CM) (firstOrderCtors_tmSig M CM)
      (bList_validBSet D.atrs s) hwt (IsBasic.bSafe_bList D.atrs hbasic) hd
  have hev := tm_decide_eval hT hrun hh
  rw [<- tmDeciderATRS_encodeBits_eq M CM x] at hev
  have hdT : IsData (.sym D.cTrue) := And.intro (IsPattern.ctor D.cTrue [] D.sortBool D.cTrue_ctor
    rfl (fun _ h => False.elim (List.not_mem_nil h))) rfl
  have hdF : IsData (.sym D.cFalse) := And.intro (IsPattern.ctor D.cFalse [] D.sortBool D.cFalse_ctor
    rfl (fun _ h => False.elim (List.not_mem_nil h))) rfl
  refine And.intro ?_ ?_
  . refine (hredIff _ hdT).trans ((hev.2 _ hdT).trans ?_)
    cases h : decide (cfgT.state = M.acceptState) with
    | true => simp only [ite_true]; exact Iff.intro (fun _ => of_decide_eq_true h) (fun _ => rfl)
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact Iff.intro (fun hc => False.elim (nomatch hc)) (fun ha => False.elim (of_decide_eq_false h ha))
  . refine (hredIff _ hdF).trans ((hev.2 _ hdF).trans ?_)
    cases h : decide (cfgT.state = M.acceptState) with
    | true =>
      simp only [ite_true]
      exact Iff.intro (fun hc => False.elim (nomatch hc))
        (fun hr => False.elim (M.accept_ne_reject ((of_decide_eq_true h).symm.trans hr)))
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine Iff.intro (fun _ => ?_) (fun _ => rfl)
      rcases hh with ha | hr
      . exact False.elim (of_decide_eq_false h ha)
      . exact hr

/-- **Theorem 4.8 (`E_K TIME <= ConsFree(K)`, Kop & Simonsen 2017):**
Every binary language `L` decided in time `O(exp_2^K(a * n))` (`K >= 1`) by a single-tape Turing
machine is decided by a left-linear cons-free constructor ATRS of type order at most `K`. -/
theorem thm48_ektime_subset_consFree {K : Nat} {L : List Bool -> Prop}
    (h : InEKTime K L) : DecidableByConsFreeATRS K L := by
  cases h with | intro hK h1 =>
  cases h1 with | intro M h2 =>
  cases h2 with | intro a h3 =>
  cases h3 with | intro c hdec =>
  let CM := towerCountingModule K (a + c + 1) hK
  let D := tmDeciderATRS M CM
  refine Exists.intro D (And.intro (tmAllRules_validCF M CM) (And.intro
    (Nat.le_trans (tmDeciderATRS_order_le M CM) (towerCountingModule_order_le K (a + c + 1) hK)) ?_))
  have hdecHalf : forall x : List Bool, 1 <= x.length ->
      (RedStar (Step D.atrs.toRuleSet) (.app (.sym D.dDecide) (D.encodeBits x)) (.sym D.cTrue) <-> L x) /\
      (RedStar (Step D.atrs.toRuleSet) (.app (.sym D.dDecide) (D.encodeBits x)) (.sym D.cFalse) <-> Not (L x)) := by
    intro x hx
    cases hdec x hx with | intro cfgT h1 => cases h1 with | intro hrun h2 => cases h2 with | intro hL hNL =>
    have hcap : c * exp2Tower K (a * x.length) <= CM.P x.length - 1 :=
      Nat.le_sub_of_add_le (towerCountingModule_ek_cap K a c hK x.length)
    have hh : cfgT.state = M.acceptState \/ cfgT.state = M.rejectState := by
      cases h : decide (cfgT.state = M.acceptState) with
      | true => exact Or.inl (of_decide_eq_true h)
      | false => exact Or.inr (hNL (fun hlx => of_decide_eq_false h (hL hlx)))
    have heq := thm48_tm_sim_equiv M CM x hcap hrun hh
    refine And.intro (heq.1.trans (Iff.intro (fun ha => ?_) hL)) (heq.2.trans (Iff.intro (fun hr hlx => ?_) hNL))
    . exact Classical.byContradiction (fun hnl => M.accept_ne_reject (ha.symm.trans (hNL hnl)))
    . exact M.accept_ne_reject ((hL hlx).symm.trans hr)
  exact And.intro (fun x hx => (hdecHalf x hx).1) (fun x hx => (hdecHalf x hx).2)

end PNP.KopS17
