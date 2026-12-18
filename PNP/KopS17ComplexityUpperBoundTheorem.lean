/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KopS17AlgDecideStep2bCore
import PNP.KopS17Lemma55Core
import PNP.KopS17TMSimulationTheorem

/-!
# Complexity Upper Bound and `E_K TIME` Characterization (Kop & Simonsen 2017, Sec. 5.2)

Self-contained core-Lean proof of Theorem 5.12 and Corollary 5.13 from:
- Cynthia Kop and Jakob Grue Simonsen,
  *"Complexity Hierarchies and Higher-order Cons-free Term Rewriting"*,
  *Logical Methods in Computer Science* (LMCS), Vol. 13(3:8), 2017,
  `doi:10.23638/lmcs-13(3:8)2017`, `arXiv:1611.10334`.

## Contents

1. **Pure Equivalence Between Compiled `NFPlan`/`iterConfList` and `nfVal`/`algDecide`:**
   - `evalNFPlan_eq_nfVal`, `anyMatchPatPure_eq_any_enumMatchBindings`,
     `anyRuleMatchPure_eq_any_ruleMatches`, and `memBool_iterConfList_eq_algDecide`.
2. **`STypeBounded`, `PlanWellBounded`, and `AlgBounds` Instantiation:**
   - Tower-bounded `STypeBounded_of_order_le`, `PlanWellBounded_compileNFPlan`, and
     uniform `AlgBounds` construction at `M = exp2Tower K (a0 * x.length)`.
3. **Theorem 5.12 and Corollary 5.13:**
   - `thm512_consFree_subset_ektime`, `thm512_decidable_subset_ektime`,
     `cor513_ektime_eq_consFree`, `cor513_ektime_eq_consFree_accept`, and
     `cor513_acceptable_iff_decidable`.
-/

set_option autoImplicit false

namespace PNP.KopS17

open PNP.Huet80AbstractRewritingCore

/-! ## Section 1: Pure Equivalence with `KopS17UpperBoundMemoCore` -/

/-- Typing, pattern-arity, and variable-containment invariants for `rhsBody` of a valid rule. -/
private theorem rhsBody_invariants {sig : Sig} {rl : Rule sig} {f : sig.Sym}
    (hcf : rl.Valid /\ rl.IsCtorRule /\ rl.IsLeftLinear /\ rl.IsConsFree)
    (hhd : rl.lhs.head = .sym f) :
    let pats := rl.lhs.args
    let fvs := freshVars rl ((sig.symType f).argTypes.drop pats.length)
    let rhsBody := Term.mkApps rl.rhs (fvs.map Term.var)
    (forall p, Membership.mem pats p -> IsPattern p) /\
    NoDup (pats.map Term.vars).flatten /\
    pats.length <= (sig.symType f).argTypes.length /\
    (forall i (hi : i < pats.length),
      HasType (pats[i]'hi) ((sig.symType f).argTypes[i]'(Nat.lt_of_lt_of_le hi (by
        match hcf.1.1, hcf.2.1 with
        | Exists.intro ty0 (And.intro hlhs_ty _),
          Exists.intro f0 (Exists.intro pats0 (And.intro _ (And.intro hlhs_eq _))) =>
          have hf0 : f = f0 := by
            have hh := congrArg Term.head hlhs_eq; rw [hhd, Term.head_mkApps] at hh; cases hh; rfl
          subst hf0
          have hpats_eq : pats = pats0 := by dsimp only [pats]; rw [hlhs_eq, Term.args_mkApps]; simp [Term.args]
          have hlhs_m : HasType (Term.mkApps (.sym f) pats) ty0 := by rw [hpats_eq, <- hlhs_eq]; exact hlhs_ty
          match HasType.mkApps_iff.mp hlhs_m with
          | Exists.intro argTys (Exists.intro hlen (And.intro hfsym _)) =>
            have hf_eq : sig.symType f = argTys.foldr SType.arr ty0 := Option.some.inj hfsym
            rw [hf_eq, SType.argTypes_foldr_arr, List.length_append, hlen]; exact Nat.le_add_right _ _)))) /\
    HasType rhsBody (.base (sig.symType f).targetSort) /\
    (forall v, Membership.mem rhsBody.vars v ->
      Membership.mem (pats.map Term.vars).flatten v \/ Membership.mem fvs v) := by
  intro pats fvs rhsBody
  match hcf.2.1 with
  | Exists.intro f0 (Exists.intro pats0 (And.intro _ (And.intro hlhs_eq hpat0))) =>
    have hf0 : f = f0 := by
      have hh := congrArg Term.head hlhs_eq; rw [hhd, Term.head_mkApps] at hh; cases hh; rfl
    subst hf0
    have hpats_eq : pats = pats0 := by dsimp only [pats]; rw [hlhs_eq, Term.args_mkApps]; simp [Term.args]
    have hpat : forall p, Membership.mem pats p -> IsPattern p := fun p hp =>
      hpat0 p (by rw [<- hpats_eq]; exact hp)
    have hnd : NoDup (pats.map Term.vars).flatten := by
      have hll : NoDup rl.lhs.vars := hcf.2.2.1
      rw [hlhs_eq, Term.vars_mkApps, Term.vars, List.nil_append, <- hpats_eq] at hll; exact hll
    match hcf.1.1 with
    | Exists.intro ty0 (And.intro hlhs_ty hrhs_ty) =>
      have hlhs_m : HasType (Term.mkApps (.sym f) pats) ty0 := by rw [hpats_eq, <- hlhs_eq]; exact hlhs_ty
      match HasType.mkApps_iff.mp hlhs_m with
      | Exists.intro argTys (Exists.intro hlen (And.intro hfsym hargTys)) =>
        have hf_eq : sig.symType f = argTys.foldr SType.arr ty0 := Option.some.inj hfsym
        have harg_eq : (sig.symType f).argTypes = argTys ++ ty0.argTypes := by rw [hf_eq, SType.argTypes_foldr_arr]
        have hple : pats.length <= (sig.symType f).argTypes.length := by
          rw [harg_eq, List.length_append, hlen]; exact Nat.le_add_right _ _
        have hdrop : (sig.symType f).argTypes.drop pats.length = ty0.argTypes := by
          rw [harg_eq, <- hlen, List.drop_left]
        have htar : (sig.symType f).targetSort = ty0.targetSort := by rw [hf_eq, SType.targetSort_foldr_arr]
        have hrhs_ty' : HasType rl.rhs
            (((sig.symType f).argTypes.drop pats.length).foldr SType.arr (.base (sig.symType f).targetSort)) := by
          rw [hdrop, htar, SType.foldr_arr_base, SType.mkArr_argTypes_targetSort]; exact hrhs_ty
        have hfv_tys : fvs.map Prod.snd = (sig.symType f).argTypes.drop pats.length := by
          refine List.ext_getElem (by simp [fvs, freshVars, mkVars_length]) (fun i hi1 hi2 => ?_)
          have hi : i < fvs.length := by simp at hi1; exact hi1
          rw [List.getElem_map]
          exact congrArg Prod.snd (getElem_mkVars (Nat.max (maxVarId rl.lhs) (maxVarId rl.rhs) + 1)
            ((sig.symType f).argTypes.drop pats.length) i (by rw [mkVars_length]; exact hi2))
        have hbody_ty : HasType rhsBody (.base (sig.symType f).targetSort) := by
          dsimp only [rhsBody]
          refine hasType_mkApps_of_foldr (tys := fvs.map Prod.snd) (by rw [hfv_tys]; exact hrhs_ty')
            (by simp) (fun i hi => by simp only [List.getElem_map]; rfl)
        refine And.intro hpat (And.intro hnd (And.intro hple (And.intro ?_ (And.intro hbody_ty ?_))))
        . intro i hi
          have hi_a : i < argTys.length := by rw [hlen]; exact hi
          have hty_eq : (sig.symType f).argTypes[i]'(Nat.lt_of_lt_of_le hi hple) = argTys[i]'hi_a := by
            simp only [harg_eq]; rw [List.getElem_append_left hi_a]
          rw [hty_eq]; exact hargTys i hi
        . intro v hv
          dsimp only [rhsBody] at hv; rw [Term.vars_mkApps] at hv
          cases List.mem_append.mp hv with
          | inl hvr =>
            left
            have hvl := hcf.1.2 v hvr
            rw [hlhs_eq, Term.vars_mkApps, Term.vars, List.nil_append, <- hpats_eq] at hvl; exact hvl
          | inr hvf =>
            right
            match List.mem_flatten.mp hvf with
            | Exists.intro l (And.intro hl hvl) =>
              match List.mem_map.mp hl with
              | Exists.intro u (And.intro hu hue) =>
                subst hue
                match List.mem_map.mp hu with
                | Exists.intro w (And.intro hw hwe) =>
                  subst hwe
                  cases List.mem_cons.mp hvl with
                  | inl e => subst e; exact hw
                  | inr hn => exact False.elim (List.not_mem_nil hn)

/-- Structural induction proving `evalNFPlan` matches `nfVal` on every subterm of `rhsBody`. -/
private theorem evalNFPlan_eq_nfVal_aux (D : DeciderATRS) (B : List (Term D.sig))
    (conf : D.sig.Sym -> List Nat -> Term D.sig -> Bool)
    (hB : ValidBSet D.atrs.toRuleSet (fun u => Membership.mem B u))
    {rl : Rule D.sig} (hcf : rl.Valid /\ rl.IsCtorRule /\ rl.IsLeftLinear /\ rl.IsConsFree)
    {f : D.sig.Sym} (hhd_rl : rl.lhs.head = .sym f)
    (args : List Nat) (bs : List (Prod (Var D.sig) (Term D.sig)))
    (hbs : Membership.mem (enumMatchBindings B rl.lhs.args (args.take rl.lhs.args.length)) bs) :
    let pats := rl.lhs.args
    let fvs := freshVars rl ((D.sig.symType f).argTypes.drop pats.length)
    forall (n : Nat) (t : Term D.sig) (ty : SType D.sig.SortId),
      t.size <= n -> HasType t ty ->
      IsBSafe (fun u => Membership.mem B u) (t.subst (substOfPairs bs)) ->
      (forall v, Membership.mem t.vars v ->
        Membership.mem (pats.map Term.vars).flatten v \/ Membership.mem fvs v) ->
      evalNFPlan B conf args bs (compileNFPlan D pats fvs t) =
        nfVal B conf (mkEta pats fvs args) (t.subst (substOfPairs bs)) := by
  intro pats fvs
  have hinv := rhsBody_invariants hcf hhd_rl
  have hsnd := enumMatchBindings_sound hB.is_data hB.subterm_closed pats (args.take pats.length) hinv.1 hinv.2.1 bs hbs
  have hg_ty : TypedSubst (substOfPairs bs) := typedSubst_substOfPairs (fun q hq => (hsnd.2.2.1 q hq).2.2)
  intro n
  induction n with
  | zero =>
    intro t _ hsz _ _ _
    exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans (Term.size_pos t) hsz))
  | succ k ih =>
    intro t ty hsz hty hsafe hvars
    have heq := Term.mkApps_head_args t
    have hsub_arg : forall a, Membership.mem t.args a -> StrictSubterm t a := fun a ha => by
      have h0 : StrictSubterm (Term.mkApps t.head t.args) a :=
        strictSubterm_mkApps_iff.mpr (Or.inr (Exists.intro a (And.intro ha (Or.inl rfl))))
      rw [heq] at h0; exact h0
    have hmap_ih : forall (argTys : List (SType D.sig.SortId)) (hlen : argTys.length = t.args.length),
        (forall i (hi : i < t.args.length), HasType (t.args[i]'hi) (argTys[i]'(by rw [hlen]; exact hi))) ->
        evalNFPlanList B conf args bs (t.args.attach.map (fun a => compileNFPlan D pats fvs a.1)) =
          (t.args.map (Term.subst (substOfPairs bs))).map (nfVal B conf (mkEta pats fvs args)) := by
      intro argTys hlen hargTys
      rw [evalNFPlanList_eq_map, list_attach_map_eq, List.map_map, List.map_map]
      refine List.ext_getElem (by simp) (fun i hi1 _ => ?_)
      have hi : i < t.args.length := by rw [List.length_map] at hi1; exact hi1
      simp only [List.getElem_map, Function.comp]
      have hst := hsub_arg (t.args[i]'hi) (List.getElem_mem hi)
      have ha_sz : (t.args[i]'hi).size <= k :=
        Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (StrictSubterm.size_lt hst) hsz)
      have ha_safe : IsBSafe (fun u => Membership.mem B u) ((t.args[i]'hi).subst (substOfPairs bs)) :=
        hsafe.of_subterm (Subterm.subst (substOfPairs bs) (Or.inr hst))
      have ha_vars : forall v, Membership.mem (t.args[i]'hi).vars v ->
          Membership.mem (pats.map Term.vars).flatten v \/ Membership.mem fvs v :=
        fun v hv => hvars v (mem_vars_of_subterm (Or.inr hst) hv)
      exact ih (t.args[i]'hi) (argTys[i]'(by rw [hlen]; exact hi)) ha_sz (hargTys i hi) ha_safe ha_vars
    unfold compileNFPlan
    cases hhd : t.head with
    | app a b => exact False.elim (Term.head_not_app t a b hhd)
    | sym g =>
      cases hcg : D.sig.isCtor g with
      | true =>
        simp only [hcg, ite_true, evalNFPlan]
        have hsub_eq : t.subst (substOfPairs bs) =
            Term.mkApps (.sym g) (t.args.map (Term.subst (substOfPairs bs))) := by
          conv => lhs; rw [<- heq, hhd, Term.subst_mkApps]
          rfl
        have hch : HasCtorHead (t.subst (substOfPairs bs)) :=
          Exists.intro g (Exists.intro (t.args.map (Term.subst (substOfPairs bs))) (And.intro hcg hsub_eq))
        have hmemB := hsafe (t.subst (substOfPairs bs)) (Or.inl rfl) hch
        have hd_sub := hB.is_data _ hmemB
        match hd_sub.base_type with
        | Exists.intro iota hiota =>
          have hty_sub : HasType (t.subst (substOfPairs bs)) ty := HasType.subst hg_ty hty
          have hty_eq : ty = .base iota := HasType.unique hty_sub hiota
          have htof : t.typeOf? = some (.base iota) := by rw [<- hty_eq]; exact hty
          rw [htof]; dsimp only
          exact (nfVal_of_data B conf (mkEta pats fvs args) hd_sub hiota).symm
      | false =>
        simp only [hcg, Bool.false_eq_true, ite_false, evalNFPlan]
        have htof : t.typeOf? = some ty := hty
        rw [htof]; dsimp only
        have hty_m : HasType (Term.mkApps (.sym g) t.args) ty := by rw [<- hhd, heq]; exact hty
        match HasType.mkApps_iff.mp hty_m with
        | Exists.intro argTys (Exists.intro hlen (And.intro hgsym hargTys)) =>
          have hg_eq : D.sig.symType g = argTys.foldr SType.arr ty := Option.some.inj hgsym
          have hdrop : (D.sig.symType g).argTypes.drop (t.args.map (Term.subst (substOfPairs bs))).length =
              ty.argTypes := by
            rw [List.length_map, hg_eq, SType.argTypes_foldr_arr, <- hlen, List.drop_left]
          have htar : (D.sig.symType g).targetSort = ty.targetSort := by
            rw [hg_eq, SType.targetSort_foldr_arr]
          have hsub_eq : t.subst (substOfPairs bs) =
              Term.mkApps (.sym g) (t.args.map (Term.subst (substOfPairs bs))) := by
            conv => lhs; rw [<- heq, hhd, Term.subst_mkApps]
            rfl
          rw [hmap_ih argTys hlen hargTys, packCurryByTy_eq_packCurry, hsub_eq,
            nfVal_of_defn_mkApps B conf (mkEta pats fvs args) hcg, hdrop, htar]
    | var v =>
      dsimp only
      have hty_m : HasType (Term.mkApps (.var v) t.args) ty := by rw [<- hhd, heq]; exact hty
      match HasType.mkApps_iff.mp hty_m with
      | Exists.intro argTys (Exists.intro hlen (And.intro hvsym hargTys)) =>
        cases hp : findVarPatIdx pats 0 v with
        | some idx =>
          dsimp only [evalNFPlan]
          have hsp := findVarPatIdx_some pats 0 v idx hp; rw [Nat.sub_zero] at hsp
          have hnot_bs : Not (Membership.mem (bs.map Prod.fst) v) := fun hv =>
            (hsnd.2.1 v hv).2 (Exists.intro idx (Exists.intro hsp.2.1 hsp.2.2))
          have hgv : substOfPairs bs v = .var v := substOfPairs_not_mem hnot_bs
          have hsub_eq : t.subst (substOfPairs bs) =
              Term.mkApps (.var v) (t.args.map (Term.subst (substOfPairs bs))) := by
            conv => lhs; rw [<- heq, hhd, Term.subst_mkApps]; simp only [Term.subst, hgv]
          rw [hmap_ih argTys hlen hargTys, hsub_eq, nfVal_of_var_mkApps]
          unfold mkEta; rw [hp]
        | none =>
          dsimp only
          cases hf : findVarIdx fvs 0 v with
          | some idx =>
            dsimp only [evalNFPlan]
            have hsf := (findVarIdx_spec fvs 0 v).1 idx hf; rw [Nat.sub_zero] at hsf
            have hv_fv : Membership.mem fvs v := by rw [<- hsf.2.2]; exact List.getElem_mem hsf.2.1
            have hnot_bs : Not (Membership.mem (bs.map Prod.fst) v) := fun hv => by
              have hv_pat := (hsnd.2.1 v hv).1
              match hcf.2.1 with
              | Exists.intro f0 (Exists.intro pats0 (And.intro _ (And.intro hlhs_eq _))) =>
                have hf0 : f = f0 := by
                  have hh := congrArg Term.head hlhs_eq; rw [hhd_rl, Term.head_mkApps] at hh; cases hh; rfl
                subst hf0
                have hpats_eq : pats = pats0 := by
                  dsimp only [pats]; rw [hlhs_eq, Term.args_mkApps]; simp [Term.args]
                have hv_lhs : Membership.mem rl.lhs.vars v := by
                  rw [hlhs_eq, Term.vars_mkApps, Term.vars, List.nil_append, <- hpats_eq]; exact hv_pat
                exact freshVars_not_mem_lhs hv_fv hv_lhs
            have hgv : substOfPairs bs v = .var v := substOfPairs_not_mem hnot_bs
            have hsub_eq : t.subst (substOfPairs bs) =
                Term.mkApps (.var v) (t.args.map (Term.subst (substOfPairs bs))) := by
              conv => lhs; rw [<- heq, hhd, Term.subst_mkApps]; simp only [Term.subst, hgv]
            rw [hmap_ih argTys hlen hargTys, hsub_eq, nfVal_of_var_mkApps]
            unfold mkEta; rw [hp, hf]
          | none =>
            dsimp only [evalNFPlan]
            have hv_in_t : Membership.mem t.vars v := by
              rw [<- heq, hhd, Term.vars_mkApps]; exact List.mem_append_left _ (List.mem_cons_self ..)
            have hv_pat : Membership.mem (pats.map Term.vars).flatten v := by
              cases hvars v hv_in_t with
              | inl hl => exact hl
              | inr hr =>
                match (findVarIdx_spec fvs 0 v).2 hr with
                | Exists.intro idx hidx => rw [hidx] at hf; cases hf
            have hv_in_bs : Membership.mem (bs.map Prod.fst) v := by
              match List.mem_flatten.mp hv_pat with
              | Exists.intro vs (And.intro hvs hvv) =>
                match List.mem_map.mp hvs with
                | Exists.intro p (And.intro hpm hpeq) =>
                  rw [<- hpeq] at hvv
                  match List.getElem_of_mem hpm with
                  | Exists.intro j (Exists.intro hj hjeq) =>
                    cases hpv : pats[j]'hj with
                    | var w =>
                      have hwv : w = v := by
                        rw [<- hjeq, hpv] at hvv
                        cases List.mem_cons.mp hvv with
                        | inl e => exact e.symm | inr hn => exact False.elim (List.not_mem_nil hn)
                      subst hwv
                      match findVarPatIdx_of_mem pats 0 w (by rw [<- hpv]; exact List.getElem_mem hj) with
                      | Exists.intro idx hidx => rw [hidx] at hp; cases hp
                    | sym _ =>
                      exact hsnd.2.2.2.2 j hj
                        (fun hex => match hex with | Exists.intro _ e => by rw [hpv] at e; cases e)
                        v (by rw [hjeq]; exact hvv)
                    | app _ _ =>
                      exact hsnd.2.2.2.2 j hj
                        (fun hex => match hex with | Exists.intro _ e => by rw [hpv] at e; cases e)
                        v (by rw [hjeq]; exact hvv)
            match List.mem_map.mp hv_in_bs with
            | Exists.intro q (And.intro hqb hq1) =>
              have hgv : substOfPairs bs v = q.2 :=
                substOfPairs_mem hsnd.1 (by cases q; dsimp at hq1; rw [<- hq1]; exact hqb)
              have hqd := (hsnd.2.2.1 q hqb).2.1
              have hqt : HasType q.2 v.2 := by rw [<- hq1]; exact (hsnd.2.2.1 q hqb).2.2
              match hqd.base_type with
              | Exists.intro iota hiota =>
                have hvty : v.2 = .base iota := HasType.unique hqt hiota
                have hargs_nil : t.args = [] := by
                  have hfold : v.2 = argTys.foldr SType.arr ty := Option.some.inj hvsym
                  rw [hvty] at hfold
                  cases haT : argTys with
                  | nil =>
                    rw [haT] at hlen
                    cases hta : t.args with
                    | nil => rfl
                    | cons _ _ => rw [hta] at hlen; cases hlen
                  | cons _ _ => rw [haT] at hfold; cases hfold
                have ht_eq : t = .var v := by rw [<- heq, hhd, hargs_nil]; rfl
                have htsub : t.subst (substOfPairs bs) = q.2 := by rw [ht_eq]; exact hgv
                rw [hvty]; dsimp only
                rw [htsub, nfVal_of_data B conf (mkEta pats fvs args) hqd hiota]

/-- Compiled RHS plan evaluation agrees with `nfVal` on every matching substitution of a valid rule. -/
theorem evalNFPlan_eq_nfVal (D : DeciderATRS) (B : List (Term D.sig))
    (conf : D.sig.Sym -> List Nat -> Term D.sig -> Bool)
    (hR : ValidConsFreeATRS D.atrs.toRuleSet)
    (hB : ValidBSet D.atrs.toRuleSet (fun u => Membership.mem B u))
    {rl : Rule D.sig} (hrl : Membership.mem D.atrs.rules rl)
    {f : D.sig.Sym} (hhd : rl.lhs.head = .sym f)
    {args : List Nat} (hlen_ar : args.length = (D.sig.symType f).argTypes.length)
    (hargs_ok : forall i (hi : i < (D.sig.symType f).argTypes.length),
      args[i]'(by rw [hlen_ar]; exact hi) < semCard B ((D.sig.symType f).argTypes[i]'hi))
    (hle : rl.lhs.args.length <= args.length)
    {bs : List (Prod (Var D.sig) (Term D.sig))}
    (hbs : Membership.mem (enumMatchBindings B rl.lhs.args (args.take rl.lhs.args.length)) bs) :
    let pats := rl.lhs.args
    let fvs := freshVars rl ((D.sig.symType f).argTypes.drop pats.length)
    let rhsBody := Term.mkApps rl.rhs (fvs.map Term.var)
    evalNFPlan B conf args bs (compileNFPlan D pats fvs rhsBody) =
      nfVal B conf (mkEta pats fvs args) (rhsBody.subst (substOfPairs bs)) := by
  intro pats fvs rhsBody
  have hinv := rhsBody_invariants (hR rl hrl) hhd
  have hbsafe := bSafe_rhsBody_subst hR hB hrl hhd hlen_ar hargs_ok hle hbs
  exact evalNFPlan_eq_nfVal_aux D B conf hB (hR rl hrl) hhd args bs hbs rhsBody.size rhsBody
    (.base (D.sig.symType f).targetSort) (Nat.le_refl _) hinv.2.2.2.2.1 hbsafe.2.1 hinv.2.2.2.2.2

/-- Membership-aware pointwise congruence for `List.any`. -/
private theorem kops17_any_congr {alpha : Type} {p q : alpha -> Bool} :
    forall xs : List alpha, (forall x, Membership.mem xs x -> p x = q x) -> xs.any p = xs.any q
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.any_cons, h x (List.mem_cons_self ..),
      kops17_any_congr xs (fun y hy => h y (List.mem_cons_of_mem x hy))]

/-- Streaming pattern search `anyMatchPatPure` agrees with `enumMatchBindings.any`. -/
theorem anyMatchPatPure_eq_any_enumMatchBindings {sig : Sig} (B : List (Term sig))
    (check : List (Prod (Var sig) (Term sig)) -> Bool) :
    forall (pats : List (Term sig)) (args : List Nat) (accBs : List (Prod (Var sig) (Term sig))),
      pats.length <= args.length ->
      anyMatchPatPure B check (pats.map compilePatSpec) args accBs =
        (enumMatchBindings B pats (args.take pats.length)).any (fun bs => check (accBs ++ bs)) := by
  intro pats
  induction pats with
  | nil =>
    intro args accBs _
    simp only [List.map_nil, anyMatchPatPure, enumMatchBindings,
      List.any_cons, List.any_nil, List.append_nil, Bool.or_false]
  | cons p ps ih =>
    intro args accBs hle
    cases args with
    | nil => cases hle
    | cons a restA =>
      have hle' : ps.length <= restA.length := Nat.le_of_succ_le_succ hle
      have htake : (a :: restA).take (p :: ps).length = a :: restA.take ps.length := rfl
      rw [htake]
      have hnv_step : forall (hnv : forall v, Not (p = .var v)),
          anyMatchPatPure B check ((p :: ps).map compilePatSpec) (a :: restA) accBs =
            (match p.typeOf? with
              | some (.base iota) =>
                ((baseBucket B iota).filter (fun d => semMemBool B iota a d)).flatMap fun d =>
                  match matchPattern p d with
                  | some bs => (enumMatchBindings B ps (restA.take ps.length)).map (fun rest => bs ++ rest)
                  | none => []
              | _ => []).any (fun bs => check (accBs ++ bs)) := by
        intro hnv
        have hcp : compilePatSpec p = match p.typeOf? with
            | some (.base iota) => .dataPat iota p | _ => .badPat := by
          cases p with | var v => exact False.elim (hnv v rfl) | sym _ => rfl | app _ _ => rfl
        simp only [List.map_cons, hcp]
        cases hty : p.typeOf? with
        | none => simp [anyMatchPatPure]
        | some tyP =>
          cases tyP with
          | arr _ _ => simp [anyMatchPatPure]
          | base iota =>
            dsimp only
            rw [anyMatchPatPure_dataPat]
            have hbuck : forall (ds pref : List (Term sig)),
                baseBucket B iota = pref ++ ds ->
                anyMatchBucketPure B check p a (ps.map compilePatSpec) restA accBs pref.length ds =
                  ((ds.filter (fun d => semMemBool B iota a d)).flatMap fun d =>
                    match matchPattern p d with
                    | some bs0 => (enumMatchBindings B ps (restA.take ps.length)).map (fun rest => bs0 ++ rest)
                    | none => []).any (fun bs => check (accBs ++ bs)) := by
              intro ds
              induction ds with
              | nil => intro _ _; simp [anyMatchBucketPure]
              | cons d ds' ihd =>
                intro pref heqB
                have hidx_lt : pref.length < (baseBucket B iota).length := by
                  rw [heqB, List.length_append, List.length_cons]
                  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self pref.length)
                    (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) pref.length)
                have hget : (baseBucket B iota)[pref.length]'hidx_lt = d := by
                  have haux : forall (l : List (Term sig)) (hl : pref.length < l.length),
                      l = pref ++ d :: ds' -> l[pref.length]'hl = d := by
                    intro l hl he; subst he; simp [List.getElem_append_right]
                  exact haux (baseBucket B iota) hidx_lt heqB
                have hidx_eq : idxOf? d (baseBucket B iota) = some pref.length := by
                  have h0 := idxOf?_getElem (noDup_baseBucket B iota) pref.length hidx_lt
                  rw [hget] at h0; exact h0
                have hsem_eq : semMemBool B iota a d = decide (getDigit 2 a pref.length = 1) := by
                  unfold semMemBool; rw [hidx_eq]
                have hnextB : baseBucket B iota = (pref ++ [d]) ++ ds' := by
                  rw [List.append_assoc, List.singleton_append]; exact heqB
                have htail := ihd (pref ++ [d]) hnextB
                rw [List.length_append, List.length_singleton] at htail
                unfold anyMatchBucketPure
                rw [htail, List.filter_cons, hsem_eq]
                cases hbit : decide (getDigit 2 a pref.length = 1) with
                | false => simp
                | true =>
                  simp only [Bool.true_and, ite_true, List.flatMap_cons, List.any_append]
                  congr 1
                  cases hmp : matchPattern p d with
                  | none => rfl
                  | some bs0 =>
                    dsimp only
                    rw [ih restA (accBs ++ bs0) hle', List.any_map]
                    refine List.any_congr rfl (fun rest => ?_)
                    simp only [Function.comp, List.append_assoc]
            exact hbuck (baseBucket B iota) [] rfl
      cases p with
      | var v =>
        simp only [List.map_cons, compilePatSpec, anyMatchPatPure, enumMatchBindings]
        exact ih restA accBs hle'
      | sym c => exact hnv_step (fun _ e => nomatch e)
      | app p1 p2 => exact hnv_step (fun _ e => nomatch e)

/-- Pure compiled-rule disjunction agrees with `List.any (ruleMatches ...)`. -/
theorem anyRuleMatchPure_eq_any_ruleMatches (D : DeciderATRS) (B : List (Term D.sig))
    (conf : D.sig.Sym -> List Nat -> Term D.sig -> Bool)
    (hR : ValidConsFreeATRS D.atrs.toRuleSet)
    (hB : ValidBSet D.atrs.toRuleSet (fun u => Membership.mem B u))
    (f : D.sig.Sym) (args : List Nat) (t : Term D.sig)
    (hlen_ar : args.length = (D.sig.symType f).argTypes.length)
    (hargs_ok : forall i (hi : i < (D.sig.symType f).argTypes.length),
      args[i]'(by rw [hlen_ar]; exact hi) < semCard B ((D.sig.symType f).argTypes[i]'hi)) :
    anyRuleMatchPure B conf f args t (compiledRules D) =
      D.atrs.rules.any (fun rl => ruleMatches B conf f rl args t) := by
  have hgen : forall rs : List (Rule D.sig),
      (forall rl, Membership.mem rs rl -> Membership.mem D.atrs.rules rl) ->
      anyRuleMatchPure B conf f args t (rs.filterMap fun rl =>
        match rl.lhs.head with
        | .sym g =>
          let pats := rl.lhs.args
          let fvs := freshVars rl ((D.sig.symType g).argTypes.drop pats.length)
          let rhsBody := Term.mkApps rl.rhs (fvs.map Term.var)
          some { headSym := g, arity := pats.length,
                 patSpecs := pats.map compilePatSpec, plan := compileNFPlan D pats fvs rhsBody }
        | _ => none) =
      rs.any (fun rl => ruleMatches B conf f rl args t) := by
    intro rs
    induction rs with
    | nil => intro _; rfl
    | cons rl rls ih =>
      intro hrs
      have hrl_in := hrs rl (List.mem_cons_self ..)
      have hrls_in : forall r, Membership.mem rls r -> Membership.mem D.atrs.rules r :=
        fun r hr => hrs r (List.mem_cons_of_mem rl hr)
      simp only [List.filterMap_cons, List.any_cons]
      cases hhd : rl.lhs.head with
      | var _ =>
        dsimp only; rw [ih hrls_in]; unfold ruleMatches; rw [hhd, ite_of_false (fun h => nomatch h)]; rfl
      | app _ _ =>
        dsimp only; rw [ih hrls_in]; unfold ruleMatches; rw [hhd, ite_of_false (fun h => nomatch h)]; rfl
      | sym g =>
        dsimp only [anyRuleMatchPure]
        rw [ih hrls_in]; congr 1
        unfold ruleMatches; rw [hhd]
        cases hgf : decide (g = f) with
        | false =>
          have hne := of_decide_eq_false hgf
          rw [ite_of_false (fun h => hne (Term.sym.inj h))]; simp
        | true =>
          have heq := of_decide_eq_true hgf; subst heq
          rw [ite_of_true rfl]; simp only [Bool.true_and]
          cases hle : decide (rl.lhs.args.length <= args.length) with
          | false => rw [ite_of_false (of_decide_eq_false hle)]; simp
          | true =>
            have hlep := of_decide_eq_true hle
            rw [ite_of_true hlep]; simp only [Bool.true_and]
            rw [anyMatchPatPure_eq_any_enumMatchBindings B _ rl.lhs.args args [] hlep]
            refine kops17_any_congr _ (fun bs hbs => ?_)
            simp only [List.nil_append]
            rw [evalNFPlan_eq_nfVal D B conf hR hB hrl_in hhd hlen_ar hargs_ok hlep hbs]
  exact hgen D.atrs.rules (fun _ h => h)

/-- Helper: `ruleMatches` is invariant under confirmation tables agreeing on `allStmts`. -/
private theorem ruleMatches_congr_conf (D : DeciderATRS) (B : List (Term D.sig))
    (hR : ValidConsFreeATRS D.atrs.toRuleSet)
    (hB : ValidBSet D.atrs.toRuleSet (fun u => Membership.mem B u))
    {conf1 conf2 : D.sig.Sym -> List Nat -> Term D.sig -> Bool}
    (hagree : forall k, Membership.mem (allStmts B D.allSyms) k ->
      conf1 k.1 k.2.1 k.2.2 = conf2 k.1 k.2.1 k.2.2)
    {rl : Rule D.sig} (hrl : Membership.mem D.atrs.rules rl)
    {k : Prod D.sig.Sym (Prod (List Nat) (Term D.sig))} (hk : Membership.mem (allStmts B D.allSyms) k) :
    ruleMatches B conf1 k.1 rl k.2.1 k.2.2 = ruleMatches B conf2 k.1 rl k.2.1 k.2.2 := by
  have hmk := (mem_allStmts_iff B D.allSyms k).mp hk
  match hmk.2.2.1 with
  | Exists.intro hlen_k hok_k =>
    unfold ruleMatches
    cases hhd_d : decide (rl.lhs.head = .sym k.1) with
    | false => have hne := of_decide_eq_false hhd_d; rw [ite_of_false hne, ite_of_false hne]
    | true =>
      have hhd := of_decide_eq_true hhd_d; rw [ite_of_true hhd, ite_of_true hhd]
      cases hle_d : decide (rl.lhs.args.length <= k.2.1.length) with
      | false => have hne := of_decide_eq_false hle_d; rw [ite_of_false hne, ite_of_false hne]
      | true =>
        have hle := of_decide_eq_true hle_d; rw [ite_of_true hle, ite_of_true hle]
        refine kops17_any_congr _ (fun bs hbs => ?_)
        have hbs_ok := bSafe_rhsBody_subst hR hB hrl hhd hlen_k hok_k hle hbs
        have hconf_eq : forall f (args : List Nat) u, D.sig.isCtor f = false ->
            (hlen : args.length = (D.sig.symType f).argTypes.length) ->
            (forall i (hi : i < (D.sig.symType f).argTypes.length),
              args[i]'(by rw [hlen]; exact hi) < semCard B ((D.sig.symType f).argTypes[i]'hi)) ->
            Membership.mem (baseBucket B (D.sig.symType f).targetSort) u ->
            conf1 f args u = conf2 f args u := fun f args u hnc hlen hok hu =>
          hagree (f, (args, u)) ((mem_allStmts_iff B D.allSyms (f, (args, u))).mpr
            (And.intro (D.allSyms_complete f) (And.intro hnc (And.intro (Exists.intro hlen hok) hu))))
        rw [nfVal_congr_conf B _ hconf_eq _ _ (.base (D.sig.symType k.1).targetSort) (Nat.le_refl _)
          hbs_ok.1 hbs_ok.2.1 hbs_ok.2.2]

/-- Every key in `iterConfList B crs allK n conf` lies in `allK` when `conf` lies in `allK`. -/
private theorem iterConfList_subset {sig : Sig} (B : List (Term sig)) (crs : List (CompiledRule sig))
    (allK : List (Prod sig.Sym (Prod (List Nat) (Term sig)))) :
    forall (n : Nat) (conf : List (Prod sig.Sym (Prod (List Nat) (Term sig)))),
      (forall k, Membership.mem conf k -> Membership.mem allK k) ->
      forall k, Membership.mem (iterConfList B crs allK n conf) k -> Membership.mem allK k
  | 0, _, hsub, k, hk => hsub k hk
  | n + 1, conf, _, k, hk =>
    iterConfList_subset B crs allK n (stepConfList B crs conf allK)
      (stepConfList_sublist B crs conf allK).1 k hk

/-- Inductively relates `memBool k (iterConfList ...)` to `confAt D.atrs B (i + n)` on `allStmts`. -/
theorem memBool_iterConfList_eq_confAt (D : DeciderATRS) (B : List (Term D.sig))
    (hR : ValidConsFreeATRS D.atrs.toRuleSet)
    (hB : ValidBSet D.atrs.toRuleSet (fun u => Membership.mem B u)) :
    forall (n i : Nat) (conf : List (Prod D.sig.Sym (Prod (List Nat) (Term D.sig)))),
      (forall k, Membership.mem (allStmts B D.allSyms) k ->
        memBool k conf = confAt D.atrs B i k.1 k.2.1 k.2.2) ->
      forall k, Membership.mem (allStmts B D.allSyms) k ->
        memBool k (iterConfList B (compiledRules D) (allStmts B D.allSyms) n conf) =
          confAt D.atrs B (i + n) k.1 k.2.1 k.2.2 := by
  intro n
  induction n with
  | zero => intro i conf h k hk; rw [Nat.add_zero]; exact h k hk
  | succ m ih =>
    intro i conf h k hk
    have hstep : forall k0, Membership.mem (allStmts B D.allSyms) k0 ->
        memBool k0 (stepConfList B (compiledRules D) conf (allStmts B D.allSyms)) =
          confAt D.atrs B (i + 1) k0.1 k0.2.1 k0.2.2 := by
      intro k0 hk0
      have hmk := (mem_allStmts_iff B D.allSyms k0).mp hk0
      match hmk.2.2.1 with
      | Exists.intro hlen_k hok_k =>
        have hmb : memBool k0 (stepConfList B (compiledRules D) conf (allStmts B D.allSyms)) =
            (memBool k0 conf || anyRuleMatchPure B (fun f a u => memBool (f, (a, u)) conf)
              k0.1 k0.2.1 k0.2.2 (compiledRules D)) := by
          cases hd : (memBool k0 conf || anyRuleMatchPure B (fun f a u => memBool (f, (a, u)) conf)
              k0.1 k0.2.1 k0.2.2 (compiledRules D)) with
          | true =>
            exact (memBool_eq_true_iff _ _).mpr
              ((mem_stepConfList_iff B (compiledRules D) conf k0 (allStmts B D.allSyms)).mpr (And.intro hk0 hd))
          | false =>
            cases hm : memBool k0 (stepConfList B (compiledRules D) conf (allStmts B D.allSyms)) with
            | false => rfl
            | true =>
              have h2 := ((mem_stepConfList_iff B (compiledRules D) conf k0 (allStmts B D.allSyms)).mp
                ((memBool_eq_true_iff _ _).mp hm)).2
              rw [hd] at h2; cases h2
        rw [hmb, h k0 hk0, anyRuleMatchPure_eq_any_ruleMatches D B _ hR hB k0.1 k0.2.1 k0.2.2 hlen_k hok_k]
        change (confAt D.atrs B i k0.1 k0.2.1 k0.2.2 || _) =
          (confAt D.atrs B i k0.1 k0.2.1 k0.2.2 || _)
        congr 1
        refine kops17_any_congr _ (fun rl hrl => ?_)
        exact ruleMatches_congr_conf D B hR hB h hrl hk0
    have hrec := ih (i + 1) (stepConfList B (compiledRules D) conf (allStmts B D.allSyms)) hstep k hk
    have hidx : i + 1 + m = i + (m + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 m]
    rw [hidx] at hrec; exact hrec

/-- Unconditional equivalence between the `iterConfList` decision query and `algDecide D x`. -/
theorem memBool_iterConfList_eq_algDecide (D : DeciderATRS)
    (hR : ValidConsFreeATRS D.atrs.toRuleSet) (x : List Bool) :
    let B := bList D.atrs (.app (.sym D.dDecide) (D.encodeBits x))
    memBool (D.dDecide, ([semSingleton B D.sortList (D.encodeBits x)], .sym D.cTrue))
      (iterConfList B (compiledRules D) (allStmts B D.allSyms) (allStmts B D.allSyms).length []) =
      algDecide D x := by
  intro B
  let s : Term D.sig := .app (.sym D.dDecide) (D.encodeBits x)
  let allK := allStmts B D.allSyms
  let q : Prod D.sig.Sym (Prod (List Nat) (Term D.sig)) :=
    (D.dDecide, ([semSingleton B D.sortList (D.encodeBits x)], Term.sym D.cTrue))
  have hB : ValidBSet D.atrs.toRuleSet (fun u => Membership.mem B u) := bList_validBSet D.atrs s
  cases hbt : memBool (Term.sym D.cTrue : Term D.sig) (baseBucket B D.sortBool) with
  | true =>
    have ht_buck : Membership.mem (baseBucket B D.sortBool) (.sym D.cTrue) := (memBool_eq_true_iff _ _).mp hbt
    have hq_mem : Membership.mem allK q := by
      refine (mem_allStmts_iff B D.allSyms q).mpr
        (And.intro (D.allSyms_complete D.dDecide) (And.intro D.dDecide_defn (And.intro ?_ ?_)))
      . refine Exists.intro (by simp [q, D.dDecide_type, SType.argTypes]) (fun i hi => ?_)
        cases i with
        | zero =>
          have hty0 : (D.sig.symType D.dDecide).argTypes[0]'hi = .base D.sortList := by
            simp [D.dDecide_type, SType.argTypes]
          rw [hty0]; exact semSingleton_lt B D.sortList (D.encodeBits x)
        | succ k =>
          have hlen1 : (D.sig.symType D.dDecide).argTypes.length = 1 := by simp [D.dDecide_type, SType.argTypes]
          rw [hlen1] at hi; exact False.elim (Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ hi))
      . dsimp only [q]; rw [D.dDecide_type]; exact ht_buck
    have hiter := memBool_iterConfList_eq_confAt D B hR hB allK.length 0 [] (fun _ _ => rfl) q hq_mem
    rw [Nat.zero_add] at hiter
    have hge : algFixpoint D.atrs B D.allSyms <= allK.length := by
      rw [allStmts_length_eq]; exact (algFixpoint_spec D.atrs B D.allSyms).1
    have hfix := confAt_ge_algFixpoint D.atrs B D.allSyms D.allSyms_complete hR hB allK.length q hge hq_mem
    exact hiter.trans hfix
  | false =>
    have hnot_buck : Not (Membership.mem (baseBucket B D.sortBool) (.sym D.cTrue)) := fun h => by
      have ht := (memBool_eq_true_iff _ _).mpr h; rw [hbt] at ht; cases ht
    have hq_not_all : Not (Membership.mem allK q) := fun hq => by
      have ht := ((mem_allStmts_iff B D.allSyms q).mp hq).2.2.2
      dsimp only [q] at ht; rw [D.dDecide_type] at ht; exact hnot_buck ht
    have hL : memBool q (iterConfList B (compiledRules D) allK allK.length []) = false := by
      cases hm : memBool q (iterConfList B (compiledRules D) allK allK.length []) with
      | false => rfl
      | true =>
        exact False.elim (hq_not_all (iterConfList_subset B (compiledRules D) allK allK.length []
          (fun _ h => False.elim (List.not_mem_nil h)) q ((memBool_eq_true_iff _ _).mp hm)))
    have hR_eq : algDecide D x = false := by
      cases ha : algDecide D x with
      | false => rfl
      | true =>
        have ht := mem_baseBucket_of_confAt_true D.atrs B (algFixpoint D.atrs B D.allSyms) ha
        rw [D.dDecide_type] at ht; exact False.elim (hnot_buck ht)
    exact hL.trans hR_eq.symm

/-! ## Section 2: `STypeBounded`, `PlanWellBounded`, and `AlgBounds` Instantiation -/

/-- Any type of order `<= K - 1` and `maxSeqLen <= d` satisfies `STypeBounded` at
`U = exp2Tower K (d ^ (K - 1) * B.length)`. -/
theorem STypeBounded_of_order_le {sig : Sig} (B : List (Term sig)) {K d : Nat} (hK : 1 <= K) :
    forall ty : SType sig.SortId,
      ty.order <= K - 1 -> ty.maxSeqLen <= d ->
      STypeBounded B (exp2Tower K (d ^ (K - 1) * B.length)) ty := by
  have hKeq : (K - 1) + 1 = K := Nat.sub_add_cancel hK
  intro ty
  induction ty with
  | base iota =>
    intro hord hseq
    unfold STypeBounded
    have h0 := semCard_le_exp2Tower B (K - 1) d (.base iota) hord hseq
    rw [hKeq] at h0; exact h0
  | arr a b iha ihb =>
    intro hord hseq
    unfold STypeBounded
    have hcard := semCard_le_exp2Tower B (K - 1) d (.arr a b) hord hseq
    rw [hKeq] at hcard
    have hord_sp := Nat.max_le.mp hord
    have hseq_sp := Nat.max_le.mp (Nat.max_le.mp hseq).1
    exact And.intro hcard
      (And.intro (iha (Nat.le_trans (Nat.le_succ a.order) hord_sp.1) hseq_sp.1)
                 (ihb hord_sp.2 hseq_sp.2))

/-- Helper: every compiled RHS plan node satisfies `PlanWellBounded` when `D.order <= K` (`1 <= K`). -/
private theorem planWellBounded_compileNFPlan_aux (D : DeciderATRS) (B : List (Term D.sig))
    {K : Nat} (hK : 1 <= K) (hord : D.order <= K)
    {rl : Rule D.sig} (hcf : rl.Valid /\ rl.IsCtorRule /\ rl.IsLeftLinear /\ rl.IsConsFree)
    {f : D.sig.Sym} (hhd_rl : rl.lhs.head = .sym f) :
    let d := maxSeqLenOfSyms D.allSyms
    let U := exp2Tower K (d ^ (K - 1) * B.length)
    let pats := rl.lhs.args
    let fvs := freshVars rl ((D.sig.symType f).argTypes.drop pats.length)
    forall (n : Nat) (t : Term D.sig) (ty : SType D.sig.SortId),
      t.size <= n -> HasType t ty -> ty.order <= K - 1 -> ty.maxSeqLen <= d ->
      PlanWellBounded B U (compileNFPlan D pats fvs t) := by
  intro d U pats fvs
  have hinv := rhsBody_invariants hcf hhd_rl
  have hf_ord : (D.sig.symType f).order <= K :=
    Nat.le_trans (Sig.order_le_orderOfSyms (D.allSyms_complete f)) hord
  have hf_seq : (D.sig.symType f).maxSeqLen <= d := maxSeqLen_le_maxSeqLenOfSyms (D.allSyms_complete f)
  have hbase_ok : forall iota : D.sig.SortId, semCard B (.base iota) <= U := fun iota =>
    STypeBounded_of_order_le B hK (.base iota) (Nat.zero_le _) (one_le_maxSeqLenOfSyms D.allSyms)
  intro n
  induction n with
  | zero =>
    intro t _ hsz _ _ _
    exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans (Term.size_pos t) hsz))
  | succ k ih =>
    intro t ty hsz hty htyO htyS
    have heq := Term.mkApps_head_args t
    have hsub_arg : forall a, Membership.mem t.args a -> StrictSubterm t a := fun a ha => by
      have h0 : StrictSubterm (Term.mkApps t.head t.args) a :=
        strictSubterm_mkApps_iff.mpr (Or.inr (Exists.intro a (And.intro ha (Or.inl rfl))))
      rw [heq] at h0; exact h0
    have hlist_ok : forall (argTys : List (SType D.sig.SortId)) (hlen : argTys.length = t.args.length),
        (forall i (hi : i < t.args.length), HasType (t.args[i]'hi) (argTys[i]'(by rw [hlen]; exact hi))) ->
        (forall aTy, Membership.mem argTys aTy -> aTy.order <= K - 1 /\ aTy.maxSeqLen <= d) ->
        PlanListWellBounded B U (t.args.attach.map (fun a => compileNFPlan D pats fvs a.1)) := by
      intro argTys hlen hargTys hargBnd
      have hgen : forall (xs : List { x // Membership.mem t.args x }),
          PlanListWellBounded B U (xs.map (fun a => compileNFPlan D pats fvs a.1)) := by
        intro xs
        induction xs with
        | nil => exact True.intro
        | cons a rest ihx =>
          simp only [List.map_cons, PlanListWellBounded]
          refine And.intro ?_ ihx
          match List.getElem_of_mem a.2 with
          | Exists.intro i (Exists.intro hi hieq) =>
            have hi_ty : i < argTys.length := by rw [hlen]; exact hi
            have ha_ty : HasType a.1 (argTys[i]'hi_ty) := by rw [<- hieq]; exact hargTys i hi
            have hst := hsub_arg a.1 a.2
            have ha_sz : a.1.size <= k := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (StrictSubterm.size_lt hst) hsz)
            have hbnd := hargBnd (argTys[i]'hi_ty) (List.getElem_mem hi_ty)
            exact ih a.1 (argTys[i]'hi_ty) ha_sz ha_ty hbnd.1 hbnd.2
      exact hgen t.args.attach
    unfold compileNFPlan
    cases hhd : t.head with
    | app _ _ => exact hbase_ok D.sortBool
    | sym g =>
      cases hcg : D.sig.isCtor g with
      | true => simp only [hcg, ite_true, PlanWellBounded]; exact hbase_ok _
      | false =>
        simp only [hcg, Bool.false_eq_true, ite_false, PlanWellBounded]
        have htof : t.typeOf? = some ty := hty
        rw [htof]; dsimp only
        refine And.intro (STypeBounded_of_order_le B hK ty htyO htyS) ?_
        have hty_m : HasType (Term.mkApps (.sym g) t.args) ty := by rw [<- hhd, heq]; exact hty
        match HasType.mkApps_iff.mp hty_m with
        | Exists.intro argTys (Exists.intro hlen (And.intro hgsym hargTys)) =>
          have hg_eq : D.sig.symType g = argTys.foldr SType.arr ty := Option.some.inj hgsym
          have hg_ord : (D.sig.symType g).order <= K :=
            Nat.le_trans (Sig.order_le_orderOfSyms (D.allSyms_complete g)) hord
          have hg_seq : (D.sig.symType g).maxSeqLen <= d := maxSeqLen_le_maxSeqLenOfSyms (D.allSyms_complete g)
          refine hlist_ok argTys hlen hargTys (fun aTy haTy => ?_)
          have ha_in : Membership.mem (D.sig.symType g).argTypes aTy := by
            rw [hg_eq, SType.argTypes_foldr_arr]; exact List.mem_append_left _ haTy
          exact And.intro
            (Nat.le_sub_of_add_le (Nat.le_trans (SType.order_arg_lt ha_in) hg_ord))
            (Nat.le_trans (SType.maxSeqLen_arg_le ha_in) hg_seq)
    | var v =>
      dsimp only
      have hvar_ok : v.2.order <= K - 1 -> v.2.maxSeqLen <= d ->
          STypeBounded B U v.2 /\
            PlanListWellBounded B U (t.args.attach.map (fun a => compileNFPlan D pats fvs a.1)) := by
        intro hvO hvS
        refine And.intro (STypeBounded_of_order_le B hK v.2 hvO hvS) ?_
        have hty_m : HasType (Term.mkApps (.var v) t.args) ty := by rw [<- hhd, heq]; exact hty
        match HasType.mkApps_iff.mp hty_m with
        | Exists.intro argTys (Exists.intro hlen (And.intro hvsym hargTys)) =>
          have hv_eq : v.2 = argTys.foldr SType.arr ty := Option.some.inj hvsym
          refine hlist_ok argTys hlen hargTys (fun aTy haTy => ?_)
          have ha_in : Membership.mem v.2.argTypes aTy := by
            rw [hv_eq, SType.argTypes_foldr_arr]; exact List.mem_append_left _ haTy
          exact And.intro
            (Nat.le_trans (Nat.le_succ aTy.order) (Nat.le_trans (SType.order_arg_lt ha_in) hvO))
            (Nat.le_trans (SType.maxSeqLen_arg_le ha_in) hvS)
      cases hp : findVarPatIdx pats 0 v with
      | some idx =>
        dsimp only [PlanWellBounded]
        have hsp := findVarPatIdx_some pats 0 v idx hp; rw [Nat.sub_zero] at hsp
        have hpty := hinv.2.2.2.1 idx hsp.2.1; rw [hsp.2.2] at hpty
        have hv_eq : v.2 = (D.sig.symType f).argTypes[idx]'(Nat.lt_of_lt_of_le hsp.2.1 hinv.2.2.1) :=
          Option.some.inj hpty
        have hv_in : Membership.mem (D.sig.symType f).argTypes v.2 := by rw [hv_eq]; exact List.getElem_mem _
        exact hvar_ok
          (Nat.le_sub_of_add_le (Nat.le_trans (SType.order_arg_lt hv_in) hf_ord))
          (Nat.le_trans (SType.maxSeqLen_arg_le hv_in) hf_seq)
      | none =>
        dsimp only
        cases hf : findVarIdx fvs 0 v with
        | some idx =>
          dsimp only [PlanWellBounded]
          have hsf := (findVarIdx_spec fvs 0 v).1 idx hf; rw [Nat.sub_zero] at hsf
          have hi_drop : idx < ((D.sig.symType f).argTypes.drop pats.length).length := by
            have hl := hsf.2.1; dsimp only [fvs, freshVars] at hl; rw [mkVars_length] at hl; exact hl
          have hget := congrArg Prod.snd (getElem_mkVars (Nat.max (maxVarId rl.lhs) (maxVarId rl.rhs) + 1)
            ((D.sig.symType f).argTypes.drop pats.length) idx (by rw [mkVars_length]; exact hi_drop))
          have hv_eq : v.2 = ((D.sig.symType f).argTypes.drop pats.length)[idx]'hi_drop := by
            have h0 : (fvs[idx]'hsf.2.1).2 = ((D.sig.symType f).argTypes.drop pats.length)[idx]'hi_drop := hget
            rw [hsf.2.2] at h0; exact h0
          have hv_in : Membership.mem (D.sig.symType f).argTypes v.2 := by
            rw [hv_eq, List.getElem_drop]; exact List.getElem_mem _
          exact hvar_ok
            (Nat.le_sub_of_add_le (Nat.le_trans (SType.order_arg_lt hv_in) hf_ord))
            (Nat.le_trans (SType.maxSeqLen_arg_le hv_in) hf_seq)
        | none =>
          dsimp only [PlanWellBounded]; exact hbase_ok _

/-- Every compiled rule in `compiledRules D` satisfies `PlanWellBounded B U cr.plan`. -/
theorem planWellBounded_compiledRules (D : DeciderATRS) (B : List (Term D.sig))
    {K : Nat} (hK : 1 <= K) (hR : ValidConsFreeATRS D.atrs.toRuleSet) (hord : D.order <= K) :
    let d := maxSeqLenOfSyms D.allSyms
    let U := exp2Tower K (d ^ (K - 1) * B.length)
    forall cr, Membership.mem (compiledRules D) cr -> PlanWellBounded B U cr.plan := by
  intro d U cr hcr
  match List.mem_filterMap.mp hcr with
  | Exists.intro rl (And.intro hrl hsome) =>
    cases hhd : rl.lhs.head with
    | var _ => rw [hhd] at hsome; cases hsome
    | app _ _ => rw [hhd] at hsome; cases hsome
    | sym f =>
      rw [hhd] at hsome
      have heq := Option.some.inj hsome; subst heq
      have hinv := rhsBody_invariants (hR rl hrl) hhd
      exact planWellBounded_compileNFPlan_aux D B hK hord (hR rl hrl) hhd
        _ _ (.base (D.sig.symType f).targetSort) (Nat.le_refl _) hinv.2.2.2.2.1
        (Nat.zero_le _) (one_le_maxSeqLenOfSyms D.allSyms)

/-- Exact term size of `D.encodeBits y`. -/
private theorem encodeBits_size (D : DeciderATRS) :
    forall y : List Bool, (D.encodeBits y).size = 4 * y.length + 1
  | [] => rfl
  | b :: bs => by
    have ih := encodeBits_size D bs
    simp only [DeciderATRS.encodeBits, Term.size, List.length_cons, ih]
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (1 + 1 + 1) (4 * bs.length + 1),
      Nat.add_assoc (4 * bs.length) 1 3, Nat.add_assoc (4 * bs.length) 4 1,
      Nat.add_comm (4 * bs.length + 4) 1]

/-- Length bound on `inputBucketPure D bL bS y`. -/
private theorem inputBucketPure_length_le (D : DeciderATRS) (bL bS : Bool) :
    forall y : List Bool, (inputBucketPure D bL bS y).length <= 2 * y.length + 1
  | [] => by unfold inputBucketPure; cases bL <;> simp
  | b :: bs => by
    have ih := inputBucketPure_length_le D bL bS bs
    unfold inputBucketPure; dsimp only
    have h1 : (if bS = true then Term.sym (if b = true then D.cBit1 else D.cBit0) :: inputBucketPure D bL bS bs
        else inputBucketPure D bL bS bs).length <= 2 * bs.length + 2 := by
      cases bS with
      | false => exact Nat.le_trans ih (Nat.le_succ _)
      | true => exact Nat.succ_le_succ ih
    rw [List.length_cons, Nat.mul_add, Nat.mul_one]
    cases bL with
    | false => exact Nat.le_trans h1 (Nat.le_succ _)
    | true => exact Nat.succ_le_succ h1

/-- Every term in `inputBucketPure D bL bS y` has encoded size at most
`(2 * D.allSyms.length + 5) * (4 * y.length + 1)`. -/
private theorem inputBucketPure_encTerm_size_le (D : DeciderATRS) (bL bS : Bool) :
    forall (y : List Bool) (t : Term D.sig),
      Membership.mem (inputBucketPure D bL bS y) t ->
      (encTerm D t).size <= (2 * D.allSyms.length + 5) * (4 * y.length + 1)
  | [], t, hm => by
    unfold inputBucketPure at hm
    cases bL with
    | false => exact False.elim (List.not_mem_nil hm)
    | true =>
      cases List.mem_cons.mp hm with
      | inl e => subst e; exact encTerm_size_le_of_ground D (.sym D.cNil) rfl
      | inr hn => exact False.elim (List.not_mem_nil hn)
  | b :: bs, t, hm => by
    let C := 2 * D.allSyms.length + 5
    have hbit : (encTerm D (.sym (if b then D.cBit1 else D.cBit0))).size <= C * (4 * (b :: bs).length + 1) :=
      Nat.le_trans (encTerm_size_le_of_ground D _ rfl)
        (Nat.mul_le_mul_left C (Nat.succ_le_succ (Nat.zero_le _)))
    have hcur : (encTerm D (D.encodeBits (b :: bs))).size <= C * (4 * (b :: bs).length + 1) := by
      have h0 := encTerm_size_le_of_ground D (D.encodeBits (b :: bs)) (D.encodeBits_isData (b :: bs)).2
      rw [encodeBits_size] at h0; exact h0
    have htail : Membership.mem (inputBucketPure D bL bS bs) t ->
        (encTerm D t).size <= C * (4 * (b :: bs).length + 1) := fun h =>
      Nat.le_trans (inputBucketPure_encTerm_size_le D bL bS bs t h)
        (Nat.mul_le_mul_left C (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.le_succ bs.length)) 1))
    unfold inputBucketPure at hm; dsimp only at hm
    cases bL with
    | false =>
      cases bS with
      | false => exact htail hm
      | true =>
        cases List.mem_cons.mp hm with
        | inl e => subst e; exact hbit
        | inr hr => exact htail hr
    | true =>
      cases List.mem_cons.mp hm with
      | inl e => subst e; exact hcur
      | inr hr =>
        cases bS with
        | false => exact htail hr
        | true =>
          cases List.mem_cons.mp hr with
          | inl e => subst e; exact hbit
          | inr hr2 => exact htail hr2

/-- Any subterm `t` of `u` has `t.size <= u.size`. -/
private theorem subterm_size_le {sig : Sig} {u t : Term sig} (h : Subterm u t) : t.size <= u.size :=
  match h with
  | Or.inl e => by subst e; exact Nat.le_refl _
  | Or.inr hs => Nat.le_of_lt (StrictSubterm.size_lt hs)

/-- Any rule `rl in A.rules` satisfies `rl.rhs.size <= A.totalRhsSize`. -/
private theorem rhs_size_le_totalRhsSize {sig : Sig} (A : FinATRS sig)
    {rl : Rule sig} (hrl : Membership.mem A.rules rl) : rl.rhs.size <= A.totalRhsSize := by
  have hgen : forall (rs : List (Rule sig)) (acc : Nat),
      acc <= rs.foldl (fun a r => a + r.rhs.size) acc /\
      (forall r, Membership.mem rs r -> r.rhs.size <= rs.foldl (fun a r => a + r.rhs.size) acc) := by
    intro rs
    induction rs with
    | nil => intro acc; exact And.intro (Nat.le_refl _) (fun _ h => False.elim (List.not_mem_nil h))
    | cons r rs' ih =>
      intro acc
      have hrec := ih (acc + r.rhs.size)
      refine And.intro (Nat.le_trans (Nat.le_add_right acc r.rhs.size) hrec.1) (fun x hx => ?_)
      cases List.mem_cons.mp hx with
      | inl e => subst e; exact Nat.le_trans (Nat.le_add_left x.rhs.size acc) hrec.1
      | inr hr => exact hrec.2 x hr
  exact (hgen A.rules 0).2 rl hrl

/-- Every element of a `Nat` list is bounded by its sum. -/
private theorem mem_le_list_sum : forall {xs : List Nat} {a : Nat}, Membership.mem xs a -> a <= xs.sum
  | [], _, h => False.elim (List.not_mem_nil h)
  | x :: xs, a, h => by
    cases List.mem_cons.mp h with
    | inl e => subst e; exact Nat.le_add_right a xs.sum
    | inr hr => exact Nat.le_trans (mem_le_list_sum hr) (Nat.le_add_left xs.sum x)

/-- Absorbs `C * exp2Tower K (a * n) ^ p` into a single pure tower `exp2Tower K (a0 * n)`. -/
private theorem poly_exp2Tower_le_exp2Tower (K a C p : Nat) (hK : 1 <= K) :
    Exists fun a0 : Nat => forall n : Nat, 1 <= n ->
      C * (exp2Tower K (a * n)) ^ p <= exp2Tower K (a0 * n) := by
  match exp2Tower_poly_absorb K a C p hK with
  | Exists.intro a' (Exists.intro c' habs) =>
    cases hKeq : K with
    | zero => rw [hKeq] at hK; exact False.elim (Nat.not_succ_le_zero 0 hK)
    | succ k' =>
      rw [hKeq] at habs
      refine Exists.intro (2 * (a' + c' + 1)) (fun n hn => ?_)
      have h1 : C * (exp2Tower (k' + 1) (a * n)) ^ p <= C * (exp2Tower (k' + 1) (a * n) + n + 1) ^ p :=
        Nat.mul_le_mul_left C (Nat.pow_le_pow_left
          (Nat.le_trans (Nat.le_add_right _ n) (Nat.le_add_right _ 1)) p)
      have h2 := habs n hn
      have h3 := Nat.le_trans (Nat.le_succ _) (mul_exp2Tower_add_one_le k' c' a' n)
      have hn2 : n + 1 <= 2 * n := by rw [Nat.two_mul]; exact Nat.add_le_add_left hn n
      have h4 : (a' + c' + 1) * (n + 1) <= 2 * (a' + c' + 1) * n := by
        rw [Nat.mul_comm 2 (a' + c' + 1), Nat.mul_assoc]
        exact Nat.mul_le_mul_left (a' + c' + 1) hn2
      exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 (exp2Tower_mono (k' + 1) h4)))

/-- Helper: `a * E + 1 <= (a + 1) * E` whenever `1 <= E`. -/
private theorem mul_add_one_le {a E : Nat} (hE : 1 <= E) : a * E + 1 <= (a + 1) * E := by
  rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_left hE _

/-- Helper: absorbs encoded statement-key size terms into `(a + b + c + 4) * E`. -/
private theorem key_sum_le (a b c E : Nat) :
    a * E + ((b + 1) * E + c * E + E) + E <= (a + b + c + 4) * E := by
  have h1 : (b + 1) * E + c * E = (b + c + 1) * E := by
    rw [<- Nat.add_mul, Nat.add_assoc b 1 c, Nat.add_comm 1 c, <- Nat.add_assoc b c 1]
  have h2 : (b + c + 1) * E + E = (b + c + 2) * E := by
    change (b + c + 1) * E + E = (b + c + 1 + 1) * E
    conv => rhs; rw [Nat.add_mul, Nat.one_mul]
  have h3 : a * E + (b + c + 2) * E + E = (a + b + c + 3) * E := by
    rw [<- Nat.add_mul]
    have h3a : (a + (b + c + 2)) * E + E = (a + (b + c + 2) + 1) * E := by
      conv => rhs; rw [Nat.add_mul, Nat.one_mul]
    rw [h3a]; congr 1; simp only [Nat.add_assoc]
  rw [h1, h2, h3]
  exact Nat.mul_le_mul_right E (Nat.add_le_add_left (by decide : 3 <= 4) _)

/-- Helper: `(a * x ^ p) * (b * x ^ p) = (a * b) * x ^ (2 * p)`. -/
private theorem mul_pow2_eq (a b x p : Nat) : a * x ^ p * (b * x ^ p) = a * b * x ^ (2 * p) := by
  rw [Nat.two_mul p, Nat.pow_add, Nat.mul_assoc a (x ^ p), <- Nat.mul_assoc (x ^ p) b,
    Nat.mul_comm (x ^ p) b, Nat.mul_assoc b (x ^ p), <- Nat.mul_assoc a b]

/-- Lifts `c * E ^ r` into `C * E ^ p` when `1 <= E`, `c <= C`, and `r <= p`. -/
private theorem mono_mul_pow {c C E r p : Nat} (hE : 1 <= E) (hc : c <= C) (hr : r <= p) :
    c * E ^ r <= C * E ^ p :=
  Nat.mul_le_mul hc (Nat.pow_le_pow_right hE hr)

/-- Uniform tower master-bound construction satisfying `AlgBounds`, `STypeBounded`, and
`PlanWellBounded` for all non-empty inputs `x` whenever `1 <= K` and `D.order <= K`. -/
theorem algBounds_exists (D : DeciderATRS) {K : Nat} (hK : 1 <= K)
    (hR : ValidConsFreeATRS D.atrs.toRuleSet) (hord : D.order <= K) :
    Exists fun a0 : Nat => forall (x : List Bool), 1 <= x.length ->
      let B := bList D.atrs (.app (.sym D.dDecide) (D.encodeBits x))
      let U := exp2Tower K ((maxSeqLenOfSyms D.allSyms) ^ (K - 1) * B.length)
      let M := exp2Tower K (a0 * x.length)
      AlgBounds D x B U M /\
      (forall f, D.sig.isCtor f = false ->
        forall a, Membership.mem (D.sig.symType f).argTypes a -> STypeBounded B U a) /\
      (forall cr, Membership.mem (compiledRules D) cr -> PlanWellBounded B U cr.plan) := by
  let d := maxSeqLenOfSyms D.allSyms
  let aMax := maxArityOfSyms D.allSyms
  let cB := 7 + D.atrs.totalRhsSize
  let cT := (2 * D.allSyms.length + 5) * cB
  let aBase := (d ^ (K - 1) * (aMax + 1) + 1) * cB
  let Cconst :=
    (encSortSpecs D).size + (encDefnSymSpecs D).size + (encCompiledRules D).size +
    (encSymTargetSorts D).size + (2 * D.allSorts.length + 1) + (2 * D.allSyms.length + 1) +
    (encTerm D (.sym D.cNil)).size + (encTerm D (.sym D.cBit0)).size +
    (encTerm D (.sym D.cBit1)).size + (encTerm D (.sym D.cCons)).size +
    (encTerm D (.sym D.cTrue)).size +
    (D.allSorts.map (fun s => (encList (encTerm D) (rhsBucketForSort D s)).size)).sum + 1
  let Cbuck := cB * (cT + 1) + 1
  let CinBuck := 3 * (cT + 1) + 1
  let Ckey := Cconst + aMax * 4 + cT + 4
  let Cbig :=
    Cconst + cB + cT + 5 + (D.allSorts.length * (Cconst + 5) + 1) +
    (D.allSorts.length * (Cconst + Cbuck + 2) + 1) +
    (D.allSyms.length * (Ckey + 1) + 1) + CinBuck + Cbuck + (4 * aMax + 3)
  let pBig := aMax + 3
  match poly_exp2Tower_le_exp2Tower K aBase Cbig pBig hK with
  | Exists.intro a0 ha0 =>
    refine Exists.intro a0 (fun x hx => ?_)
    intro B U M
    have hKeq : (K - 1) + 1 = K := Nat.sub_add_cancel hK
    have hU : 1 <= U := by dsimp only [U]; rw [<- hKeq]; exact exp2Tower_pos (K - 1) _
    have hargTys : forall f, D.sig.isCtor f = false ->
        forall a, Membership.mem (D.sig.symType f).argTypes a -> STypeBounded B U a := by
      intro f _ a ha
      have hf_ord : (D.sig.symType f).order <= K :=
        Nat.le_trans (Sig.order_le_orderOfSyms (D.allSyms_complete f)) hord
      have hf_seq : (D.sig.symType f).maxSeqLen <= d := maxSeqLen_le_maxSeqLenOfSyms (D.allSyms_complete f)
      exact STypeBounded_of_order_le B hK a
        (Nat.le_sub_of_add_le (Nat.le_trans (SType.order_arg_lt ha) hf_ord))
        (Nat.le_trans (SType.maxSeqLen_arg_le ha) hf_seq)
    have hpb : forall cr, Membership.mem (compiledRules D) cr -> PlanWellBounded B U cr.plan :=
      planWellBounded_compiledRules D B hK hR hord
    refine And.intro ?_ (And.intro hargTys hpb)
    let E := exp2Tower K (aBase * x.length)
    have hE : 1 <= E := by dsimp only [E]; rw [<- hKeq]; exact exp2Tower_pos (K - 1) _
    have hEM : Cbig * E ^ pBig <= M := ha0 x.length hx
    have hlift : forall {q c r : Nat}, q <= c * E ^ r -> c <= Cbig -> r <= pBig -> q <= M :=
      fun hq hc hr => Nat.le_trans hq (Nat.le_trans (mono_mul_pow hE hc hr) hEM)
    have hconst_le : forall {q : Nat}, q <= Cconst -> q <= M := fun hq =>
      hlift (by
        rw [Nat.pow_zero, Nat.mul_one]; exact hq)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
              (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
                (Nat.le_add_right _ _)))))))))
        (Nat.zero_le _)
    have hs_sz : (Term.app (.sym D.dDecide) (D.encodeBits x)).size = 4 * x.length + 3 := by
      simp only [Term.size, encodeBits_size]
      rw [Nat.add_comm 1 (4 * x.length + 1), Nat.add_assoc (4 * x.length) 1 1, Nat.add_assoc (4 * x.length) 2 1]
    have hB_pos : 1 <= B.length := by
      have hnil_mem : Membership.mem B (.sym D.cNil) := by
        dsimp only [B]; rw [bList_input_eq]
        refine List.mem_append_left _ ?_
        have haux : forall y : List Bool, Membership.mem (inputDataSubterms D y) (.sym D.cNil) := by
          intro y; induction y with
          | nil => exact List.mem_cons_self ..
          | cons _ _ ihy => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ihy)
        exact haux x
      cases hBe : B with
      | nil => rw [hBe] at hnil_mem; exact False.elim (List.not_mem_nil hnil_mem)
      | cons _ _ => exact Nat.zero_lt_succ _
    have hB_le : B.length <= cB * x.length := by
      have h1 := bList_length_le D.atrs (.app (.sym D.dDecide) (D.encodeBits x))
      rw [hs_sz] at h1
      have h2 : 4 * x.length + 3 + D.atrs.totalRhsSize <= (4 + 3 + D.atrs.totalRhsSize) * x.length := by
        rw [Nat.add_mul, Nat.add_mul]
        have h3 : 3 <= 3 * x.length := const_le_mul_of_pos hx
        have hr : D.atrs.totalRhsSize <= D.atrs.totalRhsSize * x.length := const_le_mul_of_pos hx
        exact Nat.add_le_add (Nat.add_le_add_left h3 _) hr
      exact Nat.le_trans h1 h2
    have hxE : x.length <= E := by
      have hcB_pos : 1 <= cB := Nat.le_trans (by decide : 1 <= 7) (Nat.le_add_right 7 _)
      have ha_pos : 1 <= aBase := Nat.mul_pos (Nat.succ_le_succ (Nat.zero_le _)) hcB_pos
      have h1 : x.length <= aBase * x.length := by
        have h := Nat.mul_le_mul_right x.length ha_pos; rw [Nat.one_mul] at h; exact h
      exact Nat.le_trans h1 (le_exp2Tower K (aBase * x.length))
    have hUE : U <= E := by
      refine exp2Tower_mono K (Nat.le_trans (Nat.mul_le_mul_left (d ^ (K - 1)) hB_le) ?_)
      rw [<- Nat.mul_assoc]
      refine Nat.mul_le_mul_right x.length (Nat.mul_le_mul_right cB ?_)
      have h1 : d ^ (K - 1) <= d ^ (K - 1) * (aMax + 1) := by
        have h := Nat.mul_le_mul_left (d ^ (K - 1)) (Nat.succ_le_succ (Nat.zero_le aMax))
        rw [Nat.mul_one] at h; exact h
      exact Nat.le_trans h1 (Nat.le_succ _)
    have htermB_sz : forall t : Term D.sig, Membership.mem B t -> (encTerm D t).size <= cT * x.length := by
      intro t ht
      have hdt := (bList_validBSet D.atrs (.app (.sym D.dDecide) (D.encodeBits x))).is_data t ht
      have htsz : t.size <= cB * x.length := by
        have hm := (List.mem_filter.mp ht).1
        have hsz1 : t.size <= (Term.app (.sym D.dDecide) (D.encodeBits x)).size + D.atrs.totalRhsSize := by
          cases List.mem_append.mp hm with
          | inl hs => exact Nat.le_trans (subterm_size_le (mem_subterms_iff.mp hs)) (Nat.le_add_right _ _)
          | inr hr =>
            match List.mem_flatten.mp hr with
            | Exists.intro subs (And.intro hsubs hts) =>
              match List.mem_map.mp hsubs with
              | Exists.intro rl (And.intro hrl heq) =>
                rw [<- heq] at hts
                exact Nat.le_trans (subterm_size_le (mem_subterms_iff.mp hts))
                  (Nat.le_trans (rhs_size_le_totalRhsSize D.atrs hrl) (Nat.le_add_left _ _))
        rw [hs_sz] at hsz1
        have h2 : 4 * x.length + 3 + D.atrs.totalRhsSize <= cB * x.length := by
          dsimp only [cB]; rw [Nat.add_mul]
          have h43 : 4 * x.length + 3 <= 7 * x.length := by
            have h3 : 3 <= 3 * x.length := const_le_mul_of_pos hx
            have h43e : 4 * x.length + 3 * x.length = 7 * x.length := (Nat.add_mul 4 3 x.length).symm
            rw [<- h43e]; exact Nat.add_le_add_left h3 _
          exact Nat.add_le_add h43 (const_le_mul_of_pos hx)
        exact Nat.le_trans hsz1 h2
      have henc := encTerm_size_le_of_ground D t hdt.2
      dsimp only [cT]; rw [Nat.mul_assoc]; exact Nat.le_trans henc (Nat.mul_le_mul_left _ htsz)
    have hsortId_le : forall s : D.sig.SortId, (encNat (sortId D s)).size <= Cconst := fun s => by
      rw [encNat_size]
      have h1 : 2 * sortId D s + 1 <= 2 * D.allSorts.length + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_of_lt (sortId_lt D s))) 1
      exact Nat.le_trans h1 (Nat.le_trans (Nat.le_add_left _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
              (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))))))))
    have hsymId_le : forall f : D.sig.Sym, (encNat (symId D f)).size <= Cconst := fun f => by
      rw [encNat_size]
      have h1 : 2 * symId D f + 1 <= 2 * D.allSyms.length + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_of_lt (symId_lt D f))) 1
      exact Nat.le_trans h1 (Nat.le_trans (Nat.le_add_left _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
              (Nat.le_add_right _ _))))))))
    have hbuck_E2 : forall s : D.sig.SortId, (encList (encTerm D) (baseBucket B s)).size <= Cbuck * E ^ 2 := by
      intro s
      have h1 := encList_size_le (encTerm D) (cT * x.length) (baseBucket B s)
        (fun t ht => htermB_sz t (mem_baseBucket_iff.mp ht).1)
      have hlen : (baseBucket B s).length <= cB * E :=
        Nat.le_trans (baseBucket_length_le B s) (Nat.le_trans hB_le (Nat.mul_le_mul_left cB hxE))
      have hct : cT * x.length + 1 <= (cT + 1) * E := by
        rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add (Nat.mul_le_mul_left cT hxE) hE
      have hmul : (baseBucket B s).length * (cT * x.length + 1) <= cB * (cT + 1) * E ^ 2 := by
        have h := Nat.mul_le_mul hlen hct
        have heq : cB * E * ((cT + 1) * E) = cB * (cT + 1) * E ^ 2 := by
          rw [Nat.pow_two, Nat.mul_assoc cB E ((cT + 1) * E), <- Nat.mul_assoc E (cT + 1) E,
            Nat.mul_comm E (cT + 1), Nat.mul_assoc (cT + 1) E E, <- Nat.mul_assoc cB (cT + 1) (E * E)]
        rw [heq] at h; exact h
      have h1E2 : 1 <= 1 * E ^ 2 := by rw [Nat.one_mul]; exact Nat.pow_pos hE
      dsimp only [Cbuck]; rw [Nat.add_mul]
      exact Nat.le_trans h1 (Nat.add_le_add hmul h1E2)
    have htotStmt : totalStmtCount B D.allSyms <= D.allSyms.length * E := by
      have h1 := totalStmtCount_le_exp2Tower B D.allSyms K hK hB_pos hord
      refine Nat.le_trans h1 (Nat.mul_le_mul_left D.allSyms.length (exp2Tower_mono K ?_))
      refine Nat.le_trans (Nat.mul_le_mul_left _ hB_le) ?_
      rw [<- Nat.mul_assoc]
      refine Nat.mul_le_mul_right x.length (Nat.mul_le_mul_right cB ?_)
      exact Nat.add_le_add_right (Nat.mul_le_mul_left (d ^ (K - 1)) (Nat.le_succ aMax)) 1
    have hbaseCard_le : forall s : D.sig.SortId, semCard B (.base s) <= U := fun s =>
      STypeBounded_of_order_le B hK (.base s) (Nat.zero_le _) (one_le_maxSeqLenOfSyms D.allSyms)
    have hp1 : 1 <= pBig := Nat.le_trans (by decide : 1 <= 3) (Nat.le_add_left 3 aMax)
    have hp2 : 2 <= pBig := Nat.le_trans (by decide : 2 <= 3) (Nat.le_add_left 3 aMax)
    have hpA : aMax + 1 <= pBig := Nat.add_le_add_left (by decide : 1 <= 3) aMax
    refine {
      hU := hU
      hUM := hlift (c := 1) (r := 1) (by rw [Nat.one_mul, Nat.pow_one]; exact hUE)
        (Nat.le_trans (by decide : 1 <= 5) (Nat.le_trans (Nat.le_add_left _ _)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
              (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))))))) hp1
      hB := hlift (c := cB) (r := 1) (by rw [Nat.pow_one]; exact Nat.le_trans hB_le (Nat.mul_le_mul_left cB hxE))
        (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
              (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
                (Nat.le_add_right _ _))))))))) hp1
      hx := hlift (c := 5) (r := 1) (by
          rw [Nat.pow_one]
          have h1 : x.length + 1 <= 2 * E := by rw [Nat.two_mul]; exact Nat.add_le_add hxE hE
          exact Nat.le_trans h1 (Nat.mul_le_mul_right E (by decide : 2 <= 5)))
        (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
              (Nat.le_add_right _ _))))))) hp1
      hBits := hlift (c := 5) (r := 1) (by
          rw [Nat.pow_one]
          have h1 := encBitList_size_le x
          have h2 : 4 * x.length + 1 <= 5 * E := by
            change 4 * x.length + 1 <= (4 + 1) * E; rw [Nat.add_mul, Nat.one_mul]
            exact Nat.add_le_add (Nat.mul_le_mul_left 4 hxE) hE
          exact Nat.le_trans h1 h2)
        (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
              (Nat.le_add_right _ _))))))) hp1
      hBaseCards := hlift (c := D.allSorts.length * (Cconst + 5) + 1) (r := 1) (by
          rw [Nat.pow_one]
          have he : forall s, Membership.mem D.allSorts s ->
              (Val.pair (encNat (sortId D s)) (encNat (semCard B (.base s)))).size <= (Cconst + 4) * E := fun s _ => by
            simp only [Val.size, encNat_size]
            have h1 : (2 * sortId D s + 1) <= Cconst * E := by
              have hs := hsortId_le s; rw [encNat_size] at hs; exact Nat.le_trans hs (const_le_mul_of_pos hE)
            have h2 : 2 * semCard B (.base s) + 1 + 1 <= 4 * E := by
              have hc := Nat.mul_le_mul_left 2 (Nat.le_trans (hbaseCard_le s) hUE)
              have h4 : 2 * E + 2 * E = 4 * E := by rw [<- Nat.add_mul]
              rw [<- h4, Nat.add_assoc]; exact Nat.add_le_add hc (const_le_mul_of_pos (c := 2) hE)
            rw [Nat.add_mul, Nat.add_assoc]; exact Nat.add_le_add h1 h2
          have hlist := encList_size_le _ ((Cconst + 4) * E) D.allSorts he
          have hadd : (Cconst + 4) * E + 1 <= (Cconst + 5) * E := mul_add_one_le hE
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
          exact Nat.le_trans hlist (Nat.add_le_add (Nat.mul_le_mul_left _ hadd) hE))
        (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))))) hp1
      hBuckets := hlift (c := D.allSorts.length * (Cconst + Cbuck + 2) + 1) (r := 2) (by
          have hE2 : 1 <= E ^ 2 := Nat.pow_pos hE
          have he : forall s, Membership.mem D.allSorts s ->
              (Val.pair (encNat (sortId D s)) (encList (encTerm D) (baseBucket B s))).size <=
                (Cconst + Cbuck + 1) * E ^ 2 := fun s _ => by
            simp only [Val.size]
            have h1 : (encNat (sortId D s)).size <= Cconst * E ^ 2 :=
              Nat.le_trans (hsortId_le s) (const_le_mul_of_pos hE2)
            rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
            exact Nat.add_le_add (Nat.add_le_add h1 (hbuck_E2 s)) hE2
          have hlist := encList_size_le _ ((Cconst + Cbuck + 1) * E ^ 2) D.allSorts he
          have hadd : (Cconst + Cbuck + 1) * E ^ 2 + 1 <= (Cconst + Cbuck + 2) * E ^ 2 := mul_add_one_le hE2
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
          exact Nat.le_trans hlist (Nat.add_le_add (Nat.mul_le_mul_left _ hadd) hE2))
        (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
            (Nat.le_add_right _ _))))) hp2
      hAllKeys := hlift (c := D.allSyms.length * (Ckey + 1) + 1) (r := 2) (by
          have hE2 : 1 <= E ^ 2 := Nat.pow_pos hE
          have he : forall k, Membership.mem (allStmts B D.allSyms) k -> (encStmtKey D k).size <= Ckey * E := by
            intro k hk
            have hmk := (mem_allStmts_iff B D.allSyms k).mp hk
            match hmk.2.2.1 with
            | Exists.intro hlen_k hok_k =>
              have hf_id : (encNat (symId D k.1)).size <= Cconst * E :=
                Nat.le_trans (hsymId_le k.1) (const_le_mul_of_pos hE)
              have hargs_el : forall a, Membership.mem k.2.1 a -> (encNat a).size <= 3 * E := by
                intro a ha
                match List.getElem_of_mem ha with
                | Exists.intro i (Exists.intro hi hieq) =>
                  have hi_ar : i < (D.sig.symType k.1).argTypes.length := by rw [<- hlen_k]; exact hi
                  have hlt := hok_k i hi_ar; rw [hieq] at hlt
                  have haU : a <= E := Nat.le_trans (Nat.le_of_lt hlt)
                    (Nat.le_trans (hargTys k.1 hmk.2.1 _ (List.getElem_mem hi_ar)).le hUE)
                  rw [encNat_size]; change 2 * a + 1 <= (2 + 1) * E; rw [Nat.add_mul, Nat.one_mul]
                  exact Nat.add_le_add (Nat.mul_le_mul_left 2 haU) hE
              have hargs_sz : (encList encNat k.2.1).size <= (aMax * 4 + 1) * E := by
                have h1 := encList_size_le encNat (3 * E) k.2.1 hargs_el
                have hlen_m : k.2.1.length <= aMax := by
                  rw [hlen_k]; exact argTypes_length_le_maxArity hmk.1
                have h31 : 3 * E + 1 <= 4 * E := by
                  change 3 * E + 1 <= (3 + 1) * E; rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_left hE _
                rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
                exact Nat.le_trans h1 (Nat.add_le_add (Nat.mul_le_mul hlen_m h31) hE)
              have ht_sz : (encTerm D k.2.2).size <= cT * E :=
                Nat.le_trans (htermB_sz k.2.2 (mem_baseBucket_iff.mp hmk.2.2.2).1) (Nat.mul_le_mul_left cT hxE)
              unfold encStmtKey; simp only [Val.size]
              have hsum : (encNat (symId D k.1)).size +
                    ((encList encNat k.2.1).size + (encTerm D k.2.2).size + 1) + 1 <=
                  Cconst * E + ((aMax * 4 + 1) * E + cT * E + E) + E :=
                Nat.add_le_add (Nat.add_le_add hf_id (Nat.add_le_add (Nat.add_le_add hargs_sz ht_sz) hE)) hE
              exact Nat.le_trans hsum (key_sum_le Cconst (aMax * 4) cT E)
          have hlist := encList_size_le (encStmtKey D) (Ckey * E) (allStmts B D.allSyms) he
          rw [allStmts_length_eq] at hlist
          have hadd : Ckey * E + 1 <= (Ckey + 1) * E := mul_add_one_le hE
          have hmul : totalStmtCount B D.allSyms * (Ckey * E + 1) <= D.allSyms.length * (Ckey + 1) * E ^ 2 := by
            have h := Nat.mul_le_mul htotStmt hadd
            have heq : D.allSyms.length * E * ((Ckey + 1) * E) = D.allSyms.length * (Ckey + 1) * E ^ 2 := by
              rw [Nat.pow_two, Nat.mul_assoc D.allSyms.length E ((Ckey + 1) * E), <- Nat.mul_assoc E (Ckey + 1) E,
                Nat.mul_comm E (Ckey + 1), Nat.mul_assoc (Ckey + 1) E E, <- Nat.mul_assoc D.allSyms.length (Ckey + 1)]
            rw [heq] at h; exact h
          rw [Nat.add_mul, Nat.one_mul]
          exact Nat.le_trans hlist (Nat.add_le_add hmul hE2))
        (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))) hp2
      hSortSpecs := hconst_le (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
              (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
                (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))))))))))
      hDefnSpecs := hconst_le (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
              (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
                (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))))))))))
      hCompRules := hconst_le (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
              (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
                (Nat.le_add_right _ _)))))))))))
      hSymTargets := hconst_le (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
              (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))))))))
      hBaseCardLt := hbaseCard_le
      hTermB := fun t ht => hlift (c := cT) (r := 1) (by
          rw [Nat.pow_one]; exact Nat.le_trans (htermB_sz t ht) (Nat.mul_le_mul_left cT hxE))
        (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
              (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))))))) hp1
      hSortId := fun s => hconst_le (hsortId_le s)
      hSymId := fun f => hconst_le (hsymId_le f)
      hCtorTerm := And.intro
        (hconst_le (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
              (Nat.le_add_right _ _))))))))
        (And.intro
          (hconst_le (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _)
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
              (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))))))
          (And.intro
            (hconst_le (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _)
              (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
                (Nat.le_add_right _ _))))))
            (And.intro
              (hconst_le (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _)
                (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))))
              (hconst_le (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _)
                (Nat.le_add_right _ _)))))))
      hInBuck := fun bL bS y hy => And.intro
        (hlift (c := cT) (r := 1) (by
            rw [Nat.pow_one]
            have h1 := encTerm_size_le_of_ground D (D.encodeBits y) (D.encodeBits_isData y).2
            rw [encodeBits_size] at h1
            have h4y : 4 * y.length + 1 <= cB * x.length := by
              have hle1 : 4 * y.length + 1 <= 4 * x.length + 1 :=
                Nat.add_le_add_right (Nat.mul_le_mul_left 4 hy) 1
              have hle2 : 4 * x.length + 1 <= 7 * x.length := by
                have h3 : 1 <= 3 * x.length := Nat.le_trans (by decide : 1 <= 3) (const_le_mul_of_pos hx)
                have h43e : 4 * x.length + 3 * x.length = 7 * x.length := (Nat.add_mul 4 3 x.length).symm
                rw [<- h43e]; exact Nat.add_le_add_left h3 _
              exact Nat.le_trans hle1 (Nat.le_trans hle2 (Nat.mul_le_mul_right x.length (Nat.le_add_right 7 _)))
            exact Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_left _ h4y)
              (by dsimp only [cT]; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left cB hxE))))
          (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _)
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
              (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
                (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))))))) hp1)
        (hlift (c := CinBuck) (r := 2) (by
            have h1 := encList_size_le (encTerm D) (cT * x.length) (inputBucketPure D bL bS y) (fun t ht => by
              have h0 := inputBucketPure_encTerm_size_le D bL bS y t ht
              have h4y : 4 * y.length + 1 <= cB * x.length := by
                have hle1 : 4 * y.length + 1 <= 4 * x.length + 1 :=
                  Nat.add_le_add_right (Nat.mul_le_mul_left 4 hy) 1
                have hle2 : 4 * x.length + 1 <= 7 * x.length := by
                  have h3 : 1 <= 3 * x.length := Nat.le_trans (by decide : 1 <= 3) (const_le_mul_of_pos hx)
                  have h43e : 4 * x.length + 3 * x.length = 7 * x.length := (Nat.add_mul 4 3 x.length).symm
                  rw [<- h43e]; exact Nat.add_le_add_left h3 _
                exact Nat.le_trans hle1 (Nat.le_trans hle2 (Nat.mul_le_mul_right x.length (Nat.le_add_right 7 _)))
              exact Nat.le_trans h0 (by dsimp only [cT]; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h4y))
            have hlen : (inputBucketPure D bL bS y).length <= 3 * E := by
              have h2y : 2 * y.length + 1 <= 3 * x.length := by
                have hle1 : 2 * y.length + 1 <= 2 * x.length + 1 :=
                  Nat.add_le_add_right (Nat.mul_le_mul_left 2 hy) 1
                change 2 * y.length + 1 <= (2 + 1) * x.length; rw [Nat.add_mul, Nat.one_mul]
                exact Nat.le_trans hle1 (Nat.add_le_add_left hx _)
              exact Nat.le_trans (inputBucketPure_length_le D bL bS y)
                (Nat.le_trans h2y (Nat.mul_le_mul_left 3 hxE))
            have hct : cT * x.length + 1 <= (cT + 1) * E := by
              rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add (Nat.mul_le_mul_left cT hxE) hE
            have hmul : (inputBucketPure D bL bS y).length * (cT * x.length + 1) <= 3 * (cT + 1) * E ^ 2 := by
              have h := Nat.mul_le_mul hlen hct
              have heq : 3 * E * ((cT + 1) * E) = 3 * (cT + 1) * E ^ 2 := by
                rw [Nat.pow_two, Nat.mul_assoc 3 E ((cT + 1) * E), <- Nat.mul_assoc E (cT + 1) E,
                  Nat.mul_comm E (cT + 1), Nat.mul_assoc (cT + 1) E E, <- Nat.mul_assoc 3 (cT + 1) (E * E)]
              rw [heq] at h; exact h
            dsimp only [CinBuck]; rw [Nat.add_mul, Nat.one_mul]
            exact Nat.le_trans h1 (Nat.add_le_add hmul (Nat.pow_pos hE)))
          (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) hp2)
      hBuckSize := fun s => hlift (hbuck_E2 s)
        (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) hp2
      hRhsBuck := fun s => hconst_le (Nat.le_trans
        (mem_le_list_sum (List.mem_map.mpr (Exists.intro s (And.intro (D.allSorts_complete s) rfl))))
        (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))
      hArgLists := fun f hf => by
        have hok : forall a, Membership.mem (D.sig.symType f).argTypes a -> semCard B a <= U :=
          fun a ha => (hargTys f hf a ha).le
        have hokM : forall b, Membership.mem ((D.sig.symType f).argTypes.map (semCard B)) b -> b <= U := by
          intro b hb
          match List.mem_map.mp hb with
          | Exists.intro a (And.intro ha heq) => rw [<- heq]; exact hok a ha
        have hlen_f : (D.sig.symType f).argTypes.length <= aMax :=
          argTypes_length_le_maxArity (D.allSyms_complete f)
        refine And.intro ?_ (And.intro hok ?_)
        . refine hlift (c := 4 * aMax + 3) (r := aMax + 1) ?_ (Nat.le_add_left _ _) hpA
          have h1 := enumNatList_val_size_le U ((D.sig.symType f).argTypes.map (semCard B)) hokM
          rw [List.length_map] at h1
          have hUp : U ^ (D.sig.symType f).argTypes.length <= E ^ aMax :=
            Nat.le_trans (Nat.pow_le_pow_right hU hlen_f) (Nat.pow_le_pow_left hUE aMax)
          have hfac : (D.sig.symType f).argTypes.length * (2 * U + 2) + 2 <= (4 * aMax + 2) * E := by
            have h2u : 2 * U + 2 <= 4 * E := by
              change 2 * U + 2 <= (2 + 2) * E; rw [Nat.add_mul]
              exact Nat.add_le_add (Nat.mul_le_mul_left 2 hUE) (const_le_mul_of_pos (c := 2) hE)
            rw [Nat.add_mul, Nat.mul_comm 4 aMax, Nat.mul_assoc]
            exact Nat.add_le_add (Nat.mul_le_mul hlen_f h2u) (const_le_mul_of_pos (c := 2) hE)
          have hmul : U ^ (D.sig.symType f).argTypes.length *
              ((D.sig.symType f).argTypes.length * (2 * U + 2) + 2) <= (4 * aMax + 2) * E ^ (aMax + 1) := by
            have h := Nat.mul_le_mul hUp hfac
            have heq : E ^ aMax * ((4 * aMax + 2) * E) = (4 * aMax + 2) * E ^ (aMax + 1) := by
              rw [Nat.pow_succ, Nat.mul_comm (E ^ aMax) ((4 * aMax + 2) * E),
                Nat.mul_assoc (4 * aMax + 2) E (E ^ aMax), Nat.mul_comm E (E ^ aMax)]
            rw [heq] at h; exact h
          change _ <= (4 * aMax + 2 + 1) * E ^ (aMax + 1); rw [Nat.add_mul, Nat.one_mul]
          exact Nat.le_trans h1 (Nat.add_le_add hmul (Nat.pow_pos hE))
        . refine hlift (c := 4 * aMax + 3) (r := 1) ?_ (Nat.le_add_left _ _) hp1
          rw [Nat.pow_one]
          have h1 := encList_size_le encNat (2 * U + 1) ((D.sig.symType f).argTypes.map (semCard B))
            (fun b hb => by rw [encNat_size]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hokM b hb)) 1)
          rw [List.length_map] at h1
          have h2u : 2 * U + 1 + 1 <= 4 * E := by
            rw [Nat.add_assoc]; change 2 * U + 2 <= (2 + 2) * E; rw [Nat.add_mul]
            exact Nat.add_le_add (Nat.mul_le_mul_left 2 hUE) (const_le_mul_of_pos (c := 2) hE)
          have hmul : (D.sig.symType f).argTypes.length * (2 * U + 1 + 1) <= 4 * aMax * E := by
            rw [Nat.mul_comm 4 aMax, Nat.mul_assoc]; exact Nat.mul_le_mul hlen_f h2u
          rw [Nat.add_mul]
          exact Nat.le_trans h1
            (Nat.add_le_add hmul (Nat.le_trans (by decide : 1 <= 3) (const_le_mul_of_pos (c := 3) hE)))
    }

/-! ## Section 3: Theorem 5.12 and Corollary 5.13 (`E_K TIME = ConsFree(K)`) -/

/-- Pure arithmetic bound absorbing quadratic single-tape TM overhead into a polynomial in `E + n + 1`. -/
private theorem tm_step_quad_bound (C0 erun n E : Nat) :
    let S := E + n + 1
    let C1 := C0 + 56
    let p1 := erun + 1
    let totalVM := C0 * E ^ erun + 35 * n + 20
    (2 * n + 3) + totalVM * (2 * (n + totalVM) + 3) <= (5 + C1 * (2 * C1 + 5)) * S ^ (2 * p1) := by
  intro S C1 p1 totalVM
  have hS : 1 <= S := Nat.le_add_left 1 _
  have hnS : n <= S := Nat.le_trans (Nat.le_add_left n E) (Nat.le_add_right _ 1)
  have hES : E <= S := Nat.le_trans (Nat.le_add_right E n) (Nat.le_add_right _ 1)
  have hSp1 : S <= S ^ p1 := le_pow_of_pos hS p1 (Nat.zero_lt_succ erun)
  have hS1p : 1 <= S ^ p1 := Nat.pow_pos hS
  have hT_le : C0 * E ^ erun <= C0 * S ^ p1 :=
    Nat.mul_le_mul_left C0
      (Nat.le_trans (Nat.pow_le_pow_left hES erun) (Nat.pow_le_pow_right hS (Nat.le_succ erun)))
  have htot_le : totalVM <= C1 * S ^ p1 := by
    have h35 : 35 * n <= 35 * S ^ p1 := Nat.mul_le_mul_left 35 (Nat.le_trans hnS hSp1)
    have h20 : 20 <= 21 * S ^ p1 := Nat.le_trans (by decide : 20 <= 21) (const_le_mul_of_pos hS1p)
    have hsum := Nat.add_le_add (Nat.add_le_add hT_le h35) h20
    have heq : C0 * S ^ p1 + 35 * S ^ p1 + 21 * S ^ p1 = C1 * S ^ p1 := by
      dsimp only [C1]
      rw [<- Nat.add_mul C0 35, <- Nat.add_mul (C0 + 35) 21, Nat.add_assoc C0 35 21]
    rw [heq] at hsum; exact hsum
  have hntot : n + totalVM <= (C1 + 1) * S ^ p1 := by
    rw [Nat.add_mul C1 1, Nat.one_mul, Nat.add_comm (C1 * S ^ p1) (S ^ p1)]
    exact Nat.add_le_add (Nat.le_trans hnS hSp1) htot_le
  have h2ntot : 2 * (n + totalVM) + 3 <= (2 * C1 + 5) * S ^ p1 := by
    have h1 : 2 * (n + totalVM) <= (2 * C1 + 2) * S ^ p1 := by
      have hm := Nat.mul_le_mul_left 2 hntot
      have heq : 2 * ((C1 + 1) * S ^ p1) = (2 * C1 + 2) * S ^ p1 := by
        rw [<- Nat.mul_assoc 2 (C1 + 1), Nat.mul_add 2 C1 1, Nat.mul_one]
      rw [heq] at hm; exact hm
    have h3 : 3 <= 3 * S ^ p1 := const_le_mul_of_pos hS1p
    have h2 := Nat.add_le_add h1 h3
    rw [<- Nat.add_mul (2 * C1 + 2) 3, Nat.add_assoc (2 * C1) 2 3] at h2; exact h2
  have h2n3 : 2 * n + 3 <= 5 * S ^ (2 * p1) := by
    have hS2 : S <= S ^ (2 * p1) := le_pow_of_pos hS (2 * p1) (Nat.mul_pos Nat.zero_lt_two (Nat.zero_lt_succ _))
    have h1 : 2 * n + 3 <= 2 * S ^ (2 * p1) + 3 * S ^ (2 * p1) :=
      Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.le_trans hnS hS2)) (const_le_mul_of_pos (Nat.pow_pos hS))
    rw [<- Nat.add_mul 2 3] at h1; exact h1
  have hprod : totalVM * (2 * (n + totalVM) + 3) <= C1 * (2 * C1 + 5) * S ^ (2 * p1) := by
    have h := Nat.mul_le_mul htot_le h2ntot
    rw [mul_pow2_eq C1 (2 * C1 + 5) S p1] at h; exact h
  rw [Nat.add_mul 5 (C1 * (2 * C1 + 5))]; exact Nat.add_le_add h2n3 hprod

/-- **Theorem 5.12 (`ConsFree_accept(K) <= E_K TIME`, Kop & Simonsen 2017):**
Every language accepted by a left-linear cons-free constructor ATRS of type order at most `K`
(`K >= 1`) is decidable by a single-tape Turing machine in `E_K TIME`. -/
theorem thm512_consFree_subset_ektime {K : Nat} {L : List Bool -> Prop}
    (hK : 1 <= K) (hacc : AcceptableByConsFreeATRS K L) : InEKTime K L := by
  match hacc with
  | Exists.intro D (And.intro hR (And.intro hord haccD)) =>
    let Dfo := foDecider D
    have hR_fo : ValidConsFreeATRS Dfo.atrs.toRuleSet := foATRS_validConsFree hR
    have hord_fo : Dfo.order <= K := hord
    match algDecideEntryV2_runs Dfo, algBounds_exists Dfo hK hR_fo hord_fo with
    | Exists.intro Crun (Exists.intro erun hrun), Exists.intro a0 ha0 =>
      let C0 := Crun * retScale (algDecideProgV2 Dfo)
      let T : Nat -> Nat := fun n => C0 * (exp2Tower K (a0 * n)) ^ erun
      have hspec : forall x : List Bool, 1 <= x.length ->
          Exists fun b : Bool => Exists fun cost : Nat =>
            FExec (algDecideProgV2 Dfo) [encBitList x]
              ((algDecideProgV2 Dfo)[0]'(Nat.lt_of_lt_of_le Nat.zero_lt_one (algDecideProgV2_len_pos Dfo)))
              (encBool b) cost /\ (b = true <-> L x) /\ cost <= T x.length := by
        intro x hx
        have hbd := ha0 x hx
        have hfr := hrun x _ (exp2Tower K (a0 * x.length)) hbd.1 hbd.2.1 hbd.2.2
        rw [memBool_iterConfList_eq_algDecide Dfo hR_fo x] at hfr
        match hfr with
        | Exists.intro cost (And.intro hcost hex) =>
          exact Exists.intro (algDecide Dfo x) (Exists.intro cost
            (And.intro hex (And.intro (algDecide_iff_accepts hR haccD hx) hcost)))
      have htm := compileFExpr_decides_kopTM (algDecideProgV2 Dfo) (algDecideProgV2_len_pos Dfo) L T hspec
      let C1 := C0 + 56
      let p1 := erun + 1
      let Cfin := 5 + C1 * (2 * C1 + 5)
      refine inEKTime_of_poly_exp2Tower (a := a0) (C := Cfin) (p := 2 * p1)
        (M := vmToKopTM (compileProg (algDecideProgV2 Dfo))) hK (fun x hx => ?_)
      match htm x hx with
      | Exists.intro steps (Exists.intro cfg (And.intro hsteps (And.intro hr (And.intro hL (And.intro hNL hh))))) =>
        exact Exists.intro steps (Exists.intro cfg
          (And.intro (Nat.le_trans hsteps (tm_step_quad_bound C0 erun x.length (exp2Tower K (a0 * x.length))))
            (And.intro hr (And.intro hL (And.intro hNL hh)))))

/-- **Theorem 5.12 (Decidable Variant):**
Every language decided by a left-linear cons-free constructor ATRS of order `<= K` lies in `E_K TIME`. -/
theorem thm512_decidable_subset_ektime {K : Nat} {L : List Bool -> Prop}
    (hK : 1 <= K) (hdec : DecidableByConsFreeATRS K L) : InEKTime K L :=
  thm512_consFree_subset_ektime hK (acceptable_of_decidable hdec)

/-- **Corollary 5.13 (`E_K TIME = ConsFree_decide(K)`, Kop & Simonsen 2017):**
For every `K >= 1`, `E_K TIME` coincides with the class of languages decided by left-linear
cons-free constructor ATRSs of type order at most `K`. -/
theorem cor513_ektime_eq_consFree {K : Nat} {L : List Bool -> Prop} (hK : 1 <= K) :
    InEKTime K L <-> DecidableByConsFreeATRS K L :=
  Iff.intro thm48_ektime_subset_consFree (thm512_decidable_subset_ektime hK)

/-- **Corollary 5.13 (Acceptance Characterization, `E_K TIME = ConsFree_accept(K)`):**
For every `K >= 1`, `E_K TIME` coincides with the class of languages accepted by left-linear
cons-free constructor ATRSs of type order at most `K`. -/
theorem cor513_ektime_eq_consFree_accept {K : Nat} {L : List Bool -> Prop} (hK : 1 <= K) :
    InEKTime K L <-> AcceptableByConsFreeATRS K L :=
  Iff.intro (fun h => acceptable_of_decidable (thm48_ektime_subset_consFree h))
    (thm512_consFree_subset_ektime hK)

/-- **Corollary 5.13 (Acceptance Equals Decidability):**
For every `K >= 1`, acceptance and decidability coincide for left-linear cons-free constructor
ATRSs of type order at most `K`. -/
theorem cor513_acceptable_iff_decidable {K : Nat} {L : List Bool -> Prop} (hK : 1 <= K) :
    AcceptableByConsFreeATRS K L <-> DecidableByConsFreeATRS K L :=
  (cor513_ektime_eq_consFree_accept hK).symm.trans (cor513_ektime_eq_consFree hK)

end PNP.KopS17
