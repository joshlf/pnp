/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KopS17SemSpaceAndCardCore

/-!
# Bottom-Up Higher-Order Memoization Core (Kop & Simonsen 2017, Sec. 5)

Self-contained Lean 4 formalization of Definition 5.1 (`mkEta`) and Algorithm 5.2
(`nfVal`, `matchPattern`, `enumMatchBindings`, `stepConf`, `confAt`, `algFixpoint`),
including soundness/completeness of pattern matching, `B`-safety preservation on rule
right-hand sides, and bounded fixpoint convergence, from:
- Cynthia Kop and Jakob Grue Simonsen,
  *"Complexity Hierarchies and Higher-order Cons-free Term Rewriting"*,
  *Logical Methods in Computer Science* (LMCS), Vol. 13(3:8), 2017,
  `doi:10.23638/lmcs-13(3:8)2017`, `arXiv:1611.10334`.

## Contents

1. **Computable Evaluator `nfVal` (`nfVal_lt`, `nfVal_congr_eta`, `nfVal_congr_conf`):**
   - Well-boundedness in `[[ty]]_B` and extensionality under environments and confirmation tables.
2. **Pattern Matching and Algorithm 5.2 Fixpoint (`algFixpoint_spec`, `confAt_ge_algFixpoint`):**
   - Soundness/completeness of `matchPattern` and `enumMatchBindings`, `B`-safety preservation,
     and convergence of `Confirmed^i` at `algFixpoint A B syms <= totalStmtCount B syms`.
-/

set_option autoImplicit false

namespace PNP.KopS17

open PNP.Huet80AbstractRewritingCore

/-! ## Section 3: Algorithm 5.2 (`nfVal`, Pattern Matching, `mkEta`, and Monotone Fixpoint) -/

/-- Recursive evaluator `NF` for `B`-safe terms against a confirmation table `conf` and variable map `eta`. -/
def nfVal {sig : Sig} (B : List (Term sig)) (conf : sig.Sym -> List Nat -> Term sig -> Bool)
    (eta : Var sig -> Nat) (t : Term sig) : Nat :=
  if t.isDataBool then
    match t.typeOf? with
    | some (.base iota) => semSingleton B iota t
    | _ => 0
  else
    let cs := t.args.attach.map (fun a => nfVal B conf eta a.1)
    match t.head with
    | .sym f =>
      if sig.isCtor f then 0
      else
        let argTys := (sig.symType f).argTypes
        let remTys := argTys.drop t.args.length
        let iota := (sig.symType f).targetSort
        packCurry B remTys (.base iota) (fun rest =>
          semOfPred B iota (fun u => conf f (cs ++ rest) u))
    | .var x => applyList B x.2 (eta x) cs
    | .app _ _ => 0
termination_by t.size
decreasing_by
  have hsub0 : StrictSubterm (Term.mkApps t.head t.args) a.1 :=
    strictSubterm_mkApps_iff.mpr (Or.inr (Exists.intro a.1 (And.intro a.2 (Or.inl rfl))))
  have hsub : StrictSubterm t a.1 :=
    Eq.mp (congrArg (fun x => StrictSubterm x a.1) (Term.mkApps_head_args t)) hsub0
  exact StrictSubterm.size_lt hsub

/-- Evaluation of `nfVal` on a data term `d` of base sort `iota`. -/
theorem nfVal_of_data {sig : Sig} (B : List (Term sig)) (conf : sig.Sym -> List Nat -> Term sig -> Bool)
    (eta : Var sig -> Nat) {d : Term sig} {iota : sig.SortId} (hd : IsData d) (ht : HasType d (.base iota)) :
    nfVal B conf eta d = semSingleton B iota d := by
  unfold nfVal
  have hdb : d.isDataBool = true := (isDataBool_eq_true_iff d).mpr hd
  have hty : d.typeOf? = some (.base iota) := ht
  rw [hdb, ite_of_true rfl, hty]

/-- Mapping a function over `xs.attach` agrees with mapping it over `xs`. -/
theorem list_attach_map_eq {alpha beta : Type} (f : alpha -> beta) (xs : List alpha) :
    xs.attach.map (fun a => f a.1) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons _ _ => simp [List.attach_cons]

/-- Evaluation of `nfVal` on a variable-headed application `mkApps (.var x) ts`. -/
theorem nfVal_of_var_mkApps {sig : Sig} (B : List (Term sig))
    (conf : sig.Sym -> List Nat -> Term sig -> Bool) (eta : Var sig -> Nat)
    (x : Var sig) (ts : List (Term sig)) :
    nfVal B conf eta (Term.mkApps (.var x) ts) =
      applyList B x.2 (eta x) (ts.map (nfVal B conf eta)) := by
  have hnot : (Term.mkApps (.var x) ts).isDataBool = false := by
    cases hb : (Term.mkApps (.var x) ts).isDataBool with
    | false => rfl
    | true =>
      have hd := (isDataBool_eq_true_iff _).mp hb
      have hvars := hd.2
      rw [Term.vars_mkApps] at hvars; cases hvars
  have hhd : (Term.mkApps (.var x) ts).head = .var x := by rw [Term.head_mkApps]; rfl
  have hargs : (Term.mkApps (.var x) ts).args = ts := by rw [Term.args_mkApps]; rfl
  conv => lhs; unfold nfVal
  rw [hnot, ite_of_false (by simp), hhd]
  dsimp only
  rw [list_attach_map_eq, hargs]

/-- Evaluation of `nfVal` on a defined-symbol application `mkApps (.sym f) ts`. -/
theorem nfVal_of_defn_mkApps {sig : Sig} (B : List (Term sig))
    (conf : sig.Sym -> List Nat -> Term sig -> Bool) (eta : Var sig -> Nat)
    {f : sig.Sym} (hf : sig.isCtor f = false) (ts : List (Term sig)) :
    nfVal B conf eta (Term.mkApps (.sym f) ts) =
      packCurry B ((sig.symType f).argTypes.drop ts.length) (.base (sig.symType f).targetSort)
        (fun rest => semOfPred B (sig.symType f).targetSort
          (fun u => conf f (ts.map (nfVal B conf eta) ++ rest) u)) := by
  have hnot : (Term.mkApps (.sym f) ts).isDataBool = false := by
    cases hb : (Term.mkApps (.sym f) ts).isDataBool with
    | false => rfl
    | true => exact False.elim (not_isData_of_defn hf ts ((isDataBool_eq_true_iff _).mp hb))
  have hhd : (Term.mkApps (.sym f) ts).head = .sym f := by rw [Term.head_mkApps]; rfl
  have hargs : (Term.mkApps (.sym f) ts).args = ts := by rw [Term.args_mkApps]; rfl
  conv => lhs; unfold nfVal
  rw [hnot, ite_of_false (by simp), hhd]
  dsimp only
  rw [hf, ite_of_false (by simp)]
  rw [list_attach_map_eq, hargs]

/-- Well-boundedness invariant: `nfVal B conf eta t < semCard B ty` for `B`-safe well-typed `t`. -/
theorem nfVal_lt {sig : Sig} (B : List (Term sig)) (conf : sig.Sym -> List Nat -> Term sig -> Bool)
    (eta : Var sig -> Nat) :
    forall (n : Nat) (t : Term sig) (ty : SType sig.SortId),
      t.size <= n -> HasType t ty -> IsBSafe (fun u => Membership.mem B u) t ->
      (forall v, Membership.mem t.vars v -> eta v < semCard B v.2) ->
      nfVal B conf eta t < semCard B ty
  | 0, t, _, hsz, _, _, _ => False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans (Term.size_pos t) hsz))
  | _ + 1, t, ty, _, hty, hsafe, heta => by
    cases hdb : t.isDataBool with
    | true =>
      have hd := (isDataBool_eq_true_iff t).mp hdb
      match hd.base_type with
      | Exists.intro iota hiota =>
        have hte := HasType.unique hty hiota
        rw [hte, nfVal_of_data B conf eta hd hiota]
        exact semSingleton_lt B iota t
    | false =>
      have heq := Term.mkApps_head_args t
      cases hhd : t.head with
      | app a b => exact False.elim (Term.head_not_app t a b hhd)
      | var x =>
        rw [<- heq, hhd, nfVal_of_var_mkApps]
        have hty_m : HasType (Term.mkApps (.var x) t.args) ty := by rw [<- hhd, heq]; exact hty
        match HasType.mkApps_iff.mp hty_m with
        | Exists.intro argTys (Exists.intro hlen (And.intro hx _)) =>
          have hx_eq : x.2 = argTys.foldr SType.arr ty := Option.some.inj hx
          have hx_in : Membership.mem t.vars x := by
            rw [<- heq, hhd, Term.vars_mkApps]; exact List.mem_append_left _ (List.mem_cons_self ..)
          rw [hx_eq]
          refine applyList_lt B argTys ty (eta x) (t.args.map (nfVal B conf eta)) (by simp [hlen]) ?_
          rw [<- hx_eq]; exact heta x hx_in
      | sym f =>
        cases hcf : sig.isCtor f with
        | true =>
          have hch : HasCtorHead t := Exists.intro f (Exists.intro t.args (And.intro hcf (by rw [<- hhd, heq])))
          have hmemB := hsafe t (Or.inl rfl) hch
          unfold nfVal; rw [hdb, ite_of_false (by simp), hhd]; dsimp only; rw [hcf, ite_of_true rfl]
          exact semCard_pos B ty
        | false =>
          rw [<- heq, hhd, nfVal_of_defn_mkApps B conf eta hcf]
          have hty_m : HasType (Term.mkApps (.sym f) t.args) ty := by rw [<- hhd, heq]; exact hty
          match HasType.mkApps_iff.mp hty_m with
          | Exists.intro argTys (Exists.intro hlen (And.intro hsym _)) =>
            have hf_eq : sig.symType f = argTys.foldr SType.arr ty := Option.some.inj hsym
            have hdrop : (sig.symType f).argTypes.drop t.args.length = ty.argTypes := by
              rw [hf_eq, SType.argTypes_foldr_arr, <- hlen, List.drop_left]
            have htar : (sig.symType f).targetSort = ty.targetSort := by
              rw [hf_eq, SType.targetSort_foldr_arr]
            have hty_eq : ty = ty.argTypes.foldr SType.arr (.base ty.targetSort) := by
              rw [SType.foldr_arr_base]; exact (SType.mkArr_argTypes_targetSort ty).symm
            rw [hdrop, htar]
            conv => rhs; rw [hty_eq]
            exact packCurry_lt B ty.argTypes (.base ty.targetSort) _ (fun _ _ _ => semOfPred_lt B _ _)

/-- Extensionality of `nfVal` under variable environments agreeing on `t.vars`. -/
theorem nfVal_congr_eta {sig : Sig} (B : List (Term sig)) (conf : sig.Sym -> List Nat -> Term sig -> Bool)
    {eta1 eta2 : Var sig -> Nat} :
    forall (n : Nat) (t : Term sig),
      t.size <= n -> (forall v, Membership.mem t.vars v -> eta1 v = eta2 v) ->
      nfVal B conf eta1 t = nfVal B conf eta2 t
  | 0, t, hsz, _ => False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans (Term.size_pos t) hsz))
  | k + 1, t, hsz, heta => by
    cases hdb : t.isDataBool with
    | true => unfold nfVal; simp only [hdb, ite_true]
    | false =>
      have heq := Term.mkApps_head_args t
      have harg_eq : t.args.attach.map (fun a => nfVal B conf eta1 a.1) =
          t.args.attach.map (fun a => nfVal B conf eta2 a.1) := by
        refine List.map_congr_left (fun a _ => ?_)
        have hsub : StrictSubterm t a.1 := by
          have h0 : StrictSubterm (Term.mkApps t.head t.args) a.1 :=
            strictSubterm_mkApps_iff.mpr (Or.inr (Exists.intro a.1 (And.intro a.2 (Or.inl rfl))))
          rw [heq] at h0; exact h0
        have ha_sz : a.1.size <= k := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (StrictSubterm.size_lt hsub) hsz)
        exact nfVal_congr_eta B conf k a.1 ha_sz (fun v hv => heta v (mem_vars_of_subterm (Or.inr hsub) hv))
      unfold nfVal; simp only [hdb, Bool.false_eq_true, ite_false]
      rw [harg_eq]
      cases hhd : t.head with
      | sym _ => rfl
      | app _ _ => rfl
      | var x =>
        have hx : Membership.mem t.vars x := by
          rw [<- heq, hhd, Term.vars_mkApps]; exact List.mem_append_left _ (List.mem_cons_self ..)
        dsimp only; rw [heta x hx]

/-- Congruence of `semOfPred` when predicates agree on `baseBucket B iota`. -/
theorem semOfPred_congr {sig : Sig} (B : List (Term sig)) (iota : sig.SortId)
    {p1 p2 : Term sig -> Bool} (hp : forall u, Membership.mem (baseBucket B iota) u -> p1 u = p2 u) :
    semOfPred B iota p1 = semOfPred B iota p2 := by
  refine semVal_base_ext B iota (semOfPred_lt B iota p1) (semOfPred_lt B iota p2) (fun u => ?_)
  unfold semMem
  cases hu : memBool u (baseBucket B iota) with
  | true =>
    have hmem := (memBool_eq_true_iff u (baseBucket B iota)).mp hu
    rw [semMemBool_semOfPred B iota p1 hmem, semMemBool_semOfPred B iota p2 hmem, hp u hmem]
  | false =>
    have hnot : Not (Membership.mem (baseBucket B iota) u) := fun h => by
      have ht := (memBool_eq_true_iff u (baseBucket B iota)).mpr h
      rw [hu] at ht; cases ht
    have hnone : idxOf? u (baseBucket B iota) = none := by
      cases hi : idxOf? u (baseBucket B iota) with
      | none => rfl
      | some j =>
        match idxOf?_some_inv hi with
        | Exists.intro hj he => exact False.elim (hnot (by rw [<- he]; exact List.getElem_mem hj))
    unfold semMemBool; rw [hnone]

/-- Congruence of `packCurry` on bounded argument tuples. -/
theorem packCurry_congr {sig : Sig} (B : List (Term sig)) :
    forall (tys : List (SType sig.SortId)) (ret : SType sig.SortId) (fn1 fn2 : List Nat -> Nat),
      (forall xs (hlen : xs.length = tys.length),
        (forall i (hi : i < tys.length), xs[i]'(by rw [hlen]; exact hi) < semCard B (tys[i]'hi)) ->
        fn1 xs < semCard B ret /\ fn2 xs < semCard B ret /\ fn1 xs = fn2 xs) ->
      packCurry B tys ret fn1 = packCurry B tys ret fn2
  | [], _, fn1, fn2, h => (h [] rfl (fun i hi => False.elim (Nat.not_lt_zero i hi))).2.2
  | a :: as, ret, fn1, fn2, h => by
    simp only [packCurry]
    refine semVal_arr_ext B a (as.foldr SType.arr ret) (semLam_lt B a _ _) (semLam_lt B a _ _) (fun x hx => ?_)
    have hsub : forall (xs : List Nat) (hlen : xs.length = as.length),
        (forall i (hi : i < as.length), xs[i]'(by rw [hlen]; exact hi) < semCard B (as[i]'hi)) ->
        fn1 (x :: xs) < semCard B ret /\ fn2 (x :: xs) < semCard B ret /\ fn1 (x :: xs) = fn2 (x :: xs) :=
      fun xs hlen hok => h (x :: xs) (congrArg Nat.succ hlen) (fun i hi => by
        cases i with | zero => exact hx | succ k => exact hok k (Nat.lt_of_succ_lt_succ hi))
    have h1_lt : packCurry B as ret (fun xs => fn1 (x :: xs)) < semCard B (as.foldr SType.arr ret) :=
      packCurry_lt B as ret (fun xs => fn1 (x :: xs)) (fun xs hlen hok => (hsub xs hlen hok).1)
    have h2_lt : packCurry B as ret (fun xs => fn2 (x :: xs)) < semCard B (as.foldr SType.arr ret) :=
      packCurry_lt B as ret (fun xs => fn2 (x :: xs)) (fun xs hlen hok => (hsub xs hlen hok).2.1)
    rw [semApp_semLam B a _ hx h1_lt, semApp_semLam B a _ hx h2_lt]
    exact packCurry_congr B as ret (fun xs => fn1 (x :: xs)) (fun xs => fn2 (x :: xs)) hsub

/-- Helper: strict subterm and typing for elements of `t.args`. -/
theorem hasType_args_elem {sig : Sig} {t h : Term sig} {args : List (Term sig)} {argTys : List (SType sig.SortId)}
    (heq : Term.mkApps h args = t) (hlen : argTys.length = args.length)
    (hargTys : forall i (hi : i < args.length), HasType (args[i]'hi) (argTys[i]'(by rw [hlen]; exact hi)))
    {i : Nat} (hi : i < args.length) :
    StrictSubterm t (args[i]'hi) /\ HasType (args[i]'hi) (argTys[i]'(by rw [hlen]; exact hi)) :=
  And.intro (by
    rw [<- heq]
    exact strictSubterm_mkApps_iff.mpr (Or.inr (Exists.intro _ (And.intro (List.getElem_mem hi) (Or.inl rfl)))))
    (hargTys i hi)

/-- Extensionality of `nfVal` when `conf1` and `conf2` agree on well-bounded statement keys. -/
theorem nfVal_congr_conf {sig : Sig} (B : List (Term sig)) (eta : Var sig -> Nat)
    {conf1 conf2 : sig.Sym -> List Nat -> Term sig -> Bool}
    (hconf : forall f (args : List Nat) u, sig.isCtor f = false ->
      (hlen : args.length = (sig.symType f).argTypes.length) ->
      (forall i (hi : i < (sig.symType f).argTypes.length),
        args[i]'(by rw [hlen]; exact hi) < semCard B ((sig.symType f).argTypes[i]'hi)) ->
      Membership.mem (baseBucket B (sig.symType f).targetSort) u ->
      conf1 f args u = conf2 f args u) :
    forall (n : Nat) (t : Term sig) (ty : SType sig.SortId),
      t.size <= n -> HasType t ty -> IsBSafe (fun u => Membership.mem B u) t ->
      (forall v, Membership.mem t.vars v -> eta v < semCard B v.2) ->
      nfVal B conf1 eta t = nfVal B conf2 eta t
  | 0, t, _, hsz, _, _, _ => False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans (Term.size_pos t) hsz))
  | k + 1, t, ty, hsz, hty, hsafe, heta => by
    cases hdb : t.isDataBool with
    | true => unfold nfVal; simp only [hdb, ite_true]
    | false =>
      have heq := Term.mkApps_head_args t
      cases hhd : t.head with
      | app a b => exact False.elim (Term.head_not_app t a b hhd)
      | var x =>
        rw [<- heq, hhd, nfVal_of_var_mkApps, nfVal_of_var_mkApps]
        have hty_m : HasType (Term.mkApps (.var x) t.args) ty := by rw [<- hhd, heq]; exact hty
        match HasType.mkApps_iff.mp hty_m with
        | Exists.intro argTys (Exists.intro hlen (And.intro _ hargTys)) =>
          congr 1; refine List.ext_getElem (by simp) (fun i hi1 _ => ?_)
          have hi : i < t.args.length := by rw [List.length_map] at hi1; exact hi1
          have hsub : StrictSubterm t (t.args[i]'hi) :=
            (hasType_args_elem (h := Term.var x) (by rw [<- hhd]; exact heq) hlen hargTys hi).1
          rw [List.getElem_map, List.getElem_map]
          exact nfVal_congr_conf B eta hconf k (t.args[i]'hi) (argTys[i]'(by rw [hlen]; exact hi))
            (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (StrictSubterm.size_lt hsub) hsz))
            (hargTys i hi) (hsafe.of_subterm (Or.inr hsub))
            (fun v hv => heta v (mem_vars_of_subterm (Or.inr hsub) hv))
      | sym f =>
        cases hcf : sig.isCtor f with
        | true =>
          unfold nfVal; simp only [hdb, Bool.false_eq_true, ite_false, hhd, hcf, ite_true]
        | false =>
          rw [<- heq, hhd, nfVal_of_defn_mkApps B conf1 eta hcf, nfVal_of_defn_mkApps B conf2 eta hcf]
          have hty_m : HasType (Term.mkApps (.sym f) t.args) ty := by rw [<- hhd, heq]; exact hty
          match HasType.mkApps_iff.mp hty_m with
          | Exists.intro argTys (Exists.intro hlen (And.intro hsym hargTys)) =>
            have hf_eq : sig.symType f = argTys.foldr SType.arr ty := Option.some.inj hsym
            have harg_eq : (sig.symType f).argTypes = argTys ++ ty.argTypes := by rw [hf_eq, SType.argTypes_foldr_arr]
            have hdrop : (sig.symType f).argTypes.drop t.args.length = ty.argTypes := by
              rw [harg_eq, <- hlen, List.drop_left]
            have helem : forall j (hj : j < t.args.length),
                nfVal B conf1 eta (t.args[j]'hj) = nfVal B conf2 eta (t.args[j]'hj) /\
                nfVal B conf2 eta (t.args[j]'hj) < semCard B (argTys[j]'(by rw [hlen]; exact hj)) := by
              intro j hj
              have hsub : StrictSubterm t (t.args[j]'hj) :=
                (hasType_args_elem (h := Term.sym f) (by rw [<- hhd]; exact heq) hlen hargTys hj).1
              have hszj : (t.args[j]'hj).size <= k :=
                Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (StrictSubterm.size_lt hsub) hsz)
              have hsj := hsafe.of_subterm (Or.inr hsub)
              have hvj : forall v, Membership.mem (t.args[j]'hj).vars v -> eta v < semCard B v.2 :=
                fun v hv => heta v (mem_vars_of_subterm (Or.inr hsub) hv)
              exact And.intro (nfVal_congr_conf B eta hconf k _ _ hszj (hargTys j hj) hsj hvj)
                (nfVal_lt B conf2 eta k _ _ hszj (hargTys j hj) hsj hvj)
            have hcs_eq : t.args.map (nfVal B conf1 eta) = t.args.map (nfVal B conf2 eta) :=
              List.ext_getElem (by simp) (fun i hi1 _ => by
                have hi : i < t.args.length := by rw [List.length_map] at hi1; exact hi1
                rw [List.getElem_map, List.getElem_map]; exact (helem i hi).1)
            rw [hcs_eq, hdrop]
            refine packCurry_congr B ty.argTypes (.base (sig.symType f).targetSort) _ _ (fun rest hrest hrok => ?_)
            refine And.intro (semOfPred_lt B _ _) (And.intro (semOfPred_lt B _ _) ?_)
            refine semOfPred_congr B (sig.symType f).targetSort (fun u hu => ?_)
            have hfull_len : (t.args.map (nfVal B conf2 eta) ++ rest).length = (sig.symType f).argTypes.length := by
              rw [List.length_append, List.length_map, hrest, harg_eq, List.length_append, hlen]
            refine hconf f (t.args.map (nfVal B conf2 eta) ++ rest) u hcf hfull_len (fun i hi => ?_) hu
            have hidx_len : (t.args.map (nfVal B conf2 eta)).length = argTys.length := by rw [List.length_map, hlen]
            cases hd : decide (i < argTys.length) with
            | true =>
              have hilt := of_decide_eq_true hd
              rw [List.getElem_append_left (by rw [hidx_len]; exact hilt), List.getElem_map]
              have hty_i : (sig.symType f).argTypes[i]'hi = argTys[i]'hilt := by
                simp only [harg_eq]; rw [List.getElem_append_left hilt]
              rw [hty_i]; exact (helem i (by rw [<- hlen]; exact hilt)).2
            | false =>
              have hge := Nat.le_of_not_lt (of_decide_eq_false hd)
              rw [List.getElem_append_right (by rw [hidx_len]; exact hge)]
              have hisub : i - argTys.length < ty.argTypes.length := by
                simp only [harg_eq, List.length_append] at hi; exact Nat.sub_lt_left_of_lt_add hge hi
              have hty_i : (sig.symType f).argTypes[i]'hi = ty.argTypes[i - argTys.length]'hisub := by
                simp only [harg_eq]; rw [List.getElem_append_right hge]
              rw [hty_i]; simpa only [hidx_len] using hrok (i - argTys.length) hisub

/-- Computable structural pattern matching of a pattern `p` against a term `d`. -/
def matchPattern {sig : Sig} : Term sig -> Term sig -> Option (List (Prod (Var sig) (Term sig)))
  | .var v, d => some [(v, d)]
  | .sym c1, .sym c2 => if c1 = c2 then some [] else none
  | .app p1 p2, .app d1 d2 =>
    match matchPattern p1 d1, matchPattern p2 d2 with
    | some l1, some l2 => some (l1 ++ l2)
    | _, _ => none
  | _, _ => none

/-- Keys returned by `matchPattern p d` equal `p.vars`. -/
theorem matchPattern_vars {sig : Sig} :
    forall {p d : Term sig} {ps : List (Prod (Var sig) (Term sig))},
      matchPattern p d = some ps -> ps.map Prod.fst = p.vars
  | .var _, _, _, h => by cases Option.some.inj h; rfl
  | .sym c1, .sym c2, _, h => by
    unfold matchPattern at h
    cases hc : decide (c1 = c2) with
    | true => rw [ite_of_true (of_decide_eq_true hc)] at h; cases Option.some.inj h; rfl
    | false => rw [ite_of_false (of_decide_eq_false hc)] at h; cases h
  | .sym _, .var _, _, h => False.elim (nomatch h)
  | .sym _, .app _ _, _, h => False.elim (nomatch h)
  | .app _ _, .var _, _, h => False.elim (nomatch h)
  | .app _ _, .sym _, _, h => False.elim (nomatch h)
  | .app p1 p2, .app d1 d2, _, h => by
    unfold matchPattern at h
    cases h1 : matchPattern p1 d1 with
    | none => rw [h1] at h; cases h
    | some l1 =>
      rw [h1] at h
      cases h2 : matchPattern p2 d2 with
      | none => rw [h2] at h; cases h
      | some l2 =>
        rw [h2] at h; cases Option.some.inj h
        simp only [List.map_append, Term.vars]
        rw [matchPattern_vars h1, matchPattern_vars h2]

/-- Soundness of `matchPattern` for substitution reconstruction under `NoDup p.vars`. -/
theorem matchPattern_subst {sig : Sig} :
    forall (p d : Term sig) (ps : List (Prod (Var sig) (Term sig))) (g : Subst sig),
      matchPattern p d = some ps -> NoDup p.vars ->
      (forall v t, Membership.mem ps (v, t) -> g v = t) -> p.subst g = d
  | .var v, d, _, _, h, _, hg => by
    cases Option.some.inj h; exact hg v d (List.mem_cons_self ..)
  | .sym c1, .sym c2, _, _, h, _, _ => by
    unfold matchPattern at h
    cases hc : decide (c1 = c2) with
    | true => have e := of_decide_eq_true hc; subst e; rfl
    | false => rw [ite_of_false (of_decide_eq_false hc)] at h; cases h
  | .sym _, .var _, _, _, h, _, _ => False.elim (nomatch h)
  | .sym _, .app _ _, _, _, h, _, _ => False.elim (nomatch h)
  | .app _ _, .var _, _, _, h, _, _ => False.elim (nomatch h)
  | .app _ _, .sym _, _, _, h, _, _ => False.elim (nomatch h)
  | .app p1 p2, .app d1 d2, _, g, h, hnd, hg => by
    unfold matchPattern at h
    cases h1 : matchPattern p1 d1 with
    | none => rw [h1] at h; cases h
    | some l1 =>
      rw [h1] at h
      cases h2 : matchPattern p2 d2 with
      | none => rw [h2] at h; cases h
      | some l2 =>
        rw [h2] at h; cases Option.some.inj h
        have hs := (noDup_append_iff (xs := p1.vars) (ys := p2.vars)).mp hnd
        simp only [Term.subst]
        rw [matchPattern_subst p1 d1 l1 g h1 hs.1 (fun v t hm => hg v t (List.mem_append_left l2 hm)),
            matchPattern_subst p2 d2 l2 g h2 hs.2.1 (fun v t hm => hg v t (List.mem_append_right l1 hm))]

/-- Size-bounded helper for completeness of `matchPattern` on patterns. -/
theorem matchPattern_complete_aux {sig : Sig} :
    forall (n : Nat) (p : Term sig) (g : Subst sig), p.size <= n -> IsPattern p ->
      matchPattern p (p.subst g) = some (p.vars.map (fun v => (v, g v)))
  | 0, p, _, hsz, _ => False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans (Term.size_pos p) hsz))
  | _, .var _, _, _, _ => rfl
  | _, .sym _, _, _, _ => by
    simp only [Term.subst, matchPattern, ite_true, Term.vars, List.map_nil]
  | k + 1, .app p1 p2, g, hsz, hp => by
    match hp.inv with
    | Or.inl (Exists.intro _ e) => cases e
    | Or.inr (Exists.intro c (Exists.intro args (Exists.intro _ (And.intro heq (And.intro _ (And.intro _ hargs)))))) =>
      have hmk : forall (c0 : sig.Sym) (xs : List (Term sig)),
          (forall a, Membership.mem xs a -> IsPattern a /\ a.size <= k) ->
          matchPattern (Term.mkApps (.sym c0) xs) ((Term.mkApps (.sym c0) xs).subst g) =
            some ((Term.mkApps (.sym c0) xs).vars.map (fun v => (v, g v))) := by
        intro c0 xs hxs
        refine list_reverse_rec (P := fun ys =>
            (forall a, Membership.mem ys a -> IsPattern a /\ a.size <= k) ->
            matchPattern (Term.mkApps (.sym c0) ys) ((Term.mkApps (.sym c0) ys).subst g) =
              some ((Term.mkApps (.sym c0) ys).vars.map (fun v => (v, g v)))) ?_ ?_ xs hxs
        . intro _
          simp only [Term.mkApps, List.foldl, Term.subst, matchPattern, ite_true, Term.vars, List.map_nil]
        . intro ys a ih hya
          rw [Term.mkApps_concat, Term.subst, matchPattern]
          have ha := hya a (List.mem_append_right ys (List.mem_cons_self ..))
          have h1 := ih (fun x hx => hya x (List.mem_append_left [a] hx))
          have h2 := matchPattern_complete_aux k a g ha.2 ha.1
          rw [h1, h2]
          simp only [Term.vars, List.map_append]
      rw [heq]; refine hmk c args (fun a ha => ?_)
      have hsub0 : StrictSubterm (Term.mkApps (.sym c) args) a :=
        strictSubterm_mkApps_iff.mpr (Or.inr (Exists.intro a (And.intro ha (Or.inl rfl))))
      have hsub : StrictSubterm (p1.app p2) a := by rw [heq]; exact hsub0
      exact And.intro (hargs a ha) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (StrictSubterm.size_lt hsub) hsz))

/-- Completeness of `matchPattern` for any pattern `p` under substitution `g`. -/
theorem matchPattern_complete {sig : Sig} (p : Term sig) (g : Subst sig) (hp : IsPattern p) :
    matchPattern p (p.subst g) = some (p.vars.map (fun v => (v, g v))) :=
  matchPattern_complete_aux p.size p g (Nat.le_refl _) hp

/-- Well-typed `mkApps (.sym h)` terms of equal spine length have identical types. -/
theorem typeOf?_mkApps_eq_of_len {sig : Sig} {h : sig.Sym} {as bs : List (Term sig)}
    {ta tb : SType sig.SortId} (ha : HasType (Term.mkApps (.sym h) as) ta)
    (hb : HasType (Term.mkApps (.sym h) bs) tb) (hlen : as.length = bs.length) : ta = tb := by
  match HasType.mkApps_iff.mp ha, HasType.mkApps_iff.mp hb with
  | Exists.intro tA (Exists.intro lA (And.intro hA _)), Exists.intro tB (Exists.intro lB (And.intro hB _)) =>
    have hfA : sig.symType h = tA.foldr SType.arr ta := Option.some.inj hA
    have hfB : sig.symType h = tB.foldr SType.arr tb := Option.some.inj hB
    have haT : ta.argTypes = tb.argTypes := by
      have h1 := congrArg SType.argTypes (hfA.symm.trans hfB)
      rw [SType.argTypes_foldr_arr, SType.argTypes_foldr_arr] at h1
      have h2 := congrArg (List.drop tA.length) h1
      rw [List.drop_left, lA, hlen, <- lB, List.drop_left] at h2; exact h2
    have htS : ta.targetSort = tb.targetSort := by
      have h1 := congrArg SType.targetSort (hfA.symm.trans hfB)
      rw [SType.targetSort_foldr_arr, SType.targetSort_foldr_arr] at h1; exact h1
    rw [<- SType.mkArr_argTypes_targetSort ta, <- SType.mkArr_argTypes_targetSort tb, haT, htS]

/-- Helper: `matchPattern p d = some l` preserves non-variable head symbol and argument count. -/
theorem matchPattern_head_len {sig : Sig} (c : sig.Sym) :
    forall (p d : Term sig) (l : List (Prod (Var sig) (Term sig))),
      p.head = .sym c -> matchPattern p d = some l -> d.head = .sym c /\ p.args.length = d.args.length
  | .var _, _, _, hp, _ => False.elim (nomatch hp)
  | .sym c1, d, l, hp, hm => by
    cases hp
    cases d with
    | var _ => cases hm
    | app _ _ => cases hm
    | sym c2 =>
      unfold matchPattern at hm
      cases hc : decide (c = c2) with
      | false => rw [ite_of_false (of_decide_eq_false hc)] at hm; cases hm
      | true => rw [of_decide_eq_true hc]; exact And.intro rfl rfl
  | .app p1 p2, d, l, hp, hm => by
    cases d with
    | var _ => cases hm
    | sym _ => cases hm
    | app d1 d2 =>
      unfold matchPattern at hm
      cases m1 : matchPattern p1 d1 with
      | none => rw [m1] at hm; cases hm
      | some l1 =>
        rw [m1] at hm
        cases m2 : matchPattern p2 d2 with
        | none => rw [m2] at hm; cases hm
        | some l2 =>
          have h1 := matchPattern_head_len c p1 d1 l1 hp m1
          exact And.intro h1.1 (by simp [Term.args, h1.2])

/-- Structural predicate satisfied by every pattern and every left-spine prefix of a pattern. -/
def PatternLike {sig : Sig} : Term sig -> Prop
  | .var _ => True
  | .sym _ => True
  | .app a b => (Exists fun c => a.head = .sym c) /\ PatternLike a /\ PatternLike b

/-- Every `IsPattern p` satisfies `PatternLike p`. -/
theorem IsPattern.patternLike {sig : Sig} : forall {p : Term sig}, IsPattern p -> PatternLike p
  | _, .var _ => True.intro
  | _, .ctor c args _ _ _ hargs => by
    refine list_reverse_rec (P := fun xs =>
        (forall a, Membership.mem xs a -> PatternLike a) -> PatternLike (Term.mkApps (.sym c) xs)) ?_ ?_ args
      (fun a ha => (hargs a ha).patternLike)
    . intro _; exact True.intro
    . intro xs a ih hxa
      rw [Term.mkApps_concat]
      refine And.intro (Exists.intro c (by rw [Term.head_mkApps]; rfl)) (And.intro ?_ ?_)
      . exact ih (fun x hx => hxa x (List.mem_append_left [a] hx))
      . exact hxa a (List.mem_append_right xs (List.mem_cons_self ..))

/-- Helper: non-variable `PatternLike` matches yield strict subterms of matching type. -/
theorem matchPattern_subterm_aux {sig : Sig} :
    forall (p d : Term sig) (ps : List (Prod (Var sig) (Term sig))) (ty : SType sig.SortId),
      PatternLike p -> matchPattern p d = some ps -> HasType p ty -> HasType d ty ->
      (forall v, Not (p = .var v)) ->
      forall v t, Membership.mem ps (v, t) -> StrictSubterm d t /\ HasType t v.2
  | .var v, _, _, _, _, _, _, _, hnv, _, _, _ => False.elim (hnv v rfl)
  | .sym c1, d, ps, _, _, hm, _, _, _, v, t, hmem => by
    cases d with
    | var _ => cases hm
    | app _ _ => cases hm
    | sym c2 =>
      unfold matchPattern at hm
      cases hc : decide (c1 = c2) with
      | false => rw [ite_of_false (of_decide_eq_false hc)] at hm; cases hm
      | true => rw [ite_of_true (of_decide_eq_true hc)] at hm; cases Option.some.inj hm; cases hmem
  | .app p1 p2, d, ps, ty, hpl, hm, htp, htd, _, v, t, hmem => by
    cases d with
    | var _ => cases hm
    | sym _ => cases hm
    | app d1 d2 =>
      unfold matchPattern at hm
      cases m1 : matchPattern p1 d1 with
      | none => rw [m1] at hm; cases hm
      | some l1 =>
        rw [m1] at hm
        cases m2 : matchPattern p2 d2 with
        | none => rw [m2] at hm; cases hm
        | some l2 =>
          rw [m2] at hm; cases Option.some.inj hm
          match hpl with
          | And.intro (Exists.intro c hc1) (And.intro hpl1 hpl2) =>
            match HasType.app_inv htp, HasType.app_inv htd with
            | Exists.intro aP (And.intro hp1 hp2), Exists.intro aD (And.intro hd1 hd2) =>
              have hml := matchPattern_head_len c p1 d1 l1 hc1 m1
              have hp1_m : HasType (Term.mkApps (.sym c) p1.args) (.arr aP ty) := by
                have e := Term.mkApps_head_args p1; rw [hc1] at e; rw [e]; exact hp1
              have hd1_m : HasType (Term.mkApps (.sym c) d1.args) (.arr aD ty) := by
                have e := Term.mkApps_head_args d1; rw [hml.1] at e; rw [e]; exact hd1
              have hty_eq := typeOf?_mkApps_eq_of_len hp1_m hd1_m hml.2
              injection hty_eq with ha_eq _; subst ha_eq
              cases List.mem_append.mp hmem with
              | inl hm1 =>
                have hnv1 : forall w, Not (p1 = .var w) := fun w ew => by rw [ew] at hc1; cases hc1
                have hr := matchPattern_subterm_aux p1 d1 l1 (.arr aP ty) hpl1 m1 hp1 hd1 hnv1 v t hm1
                exact And.intro (Or.inl hr.1) hr.2
              | inr hm2 =>
                cases p2 with
                | var w =>
                  cases Option.some.inj m2
                  cases List.mem_cons.mp hm2 with
                  | inr hn => exact False.elim (List.not_mem_nil hn)
                  | inl e =>
                    injection e with hv ht; subst hv; subst ht
                    have hw : v.2 = aP := Option.some.inj hp2
                    rw [hw]; exact And.intro (Or.inr (Or.inl rfl)) hd2
                | sym c2 =>
                  have hr := matchPattern_subterm_aux (.sym c2) d2 l2 aP hpl2 m2 hp2 hd2
                    (fun w ew => nomatch ew) v t hm2
                  exact And.intro (Or.inr (Or.inr hr.1)) hr.2
                | app q1 q2 =>
                  have hr := matchPattern_subterm_aux (.app q1 q2) d2 l2 aP hpl2 m2 hp2 hd2
                    (fun w ew => nomatch ew) v t hm2
                  exact And.intro (Or.inr (Or.inr hr.1)) hr.2

/-- Soundness of `matchPattern` for subterm containment and typing when `p` is a pattern and `d` is data. -/
theorem matchPattern_data_subterm {sig : Sig} {p d : Term sig}
    {ps : List (Prod (Var sig) (Term sig))} {ty : SType sig.SortId}
    (hm : matchPattern p d = some ps) (hp : IsPattern p) (hd : IsData d)
    (htp : HasType p ty) (htd : HasType d ty) :
    forall v t, Membership.mem ps (v, t) -> Subterm d t /\ IsData t /\ HasType t v.2 := by
  intro v t hmem
  cases p with
  | var w =>
    cases Option.some.inj hm
    cases List.mem_cons.mp hmem with
    | inr hn => exact False.elim (List.not_mem_nil hn)
    | inl e =>
      injection e with hv ht; subst hv; subst ht
      have hw : v.2 = ty := Option.some.inj htp
      rw [hw]; exact And.intro (Or.inl rfl) (And.intro hd htd)
  | sym c =>
    have hr := matchPattern_subterm_aux (.sym c) d ps ty hp.patternLike hm htp htd
      (fun w ew => nomatch ew) v t hmem
    exact And.intro (Or.inr hr.1) (And.intro (hd.of_subterm (Or.inr hr.1)) hr.2)
  | app p1 p2 =>
    have hr := matchPattern_subterm_aux (.app p1 p2) d ps ty hp.patternLike hm htp htd
      (fun w ew => nomatch ew) v t hmem
    exact And.intro (Or.inr hr.1) (And.intro (hd.of_subterm (Or.inr hr.1)) hr.2)


/-- Variable ID upper bound in a term. -/
def maxVarId {sig : Sig} : Term sig -> Nat
  | .var v => v.1
  | .sym _ => 0
  | .app a b => Nat.max (maxVarId a) (maxVarId b)

/-- Every variable occurring in `t` has ID `<= maxVarId t`. -/
theorem mem_vars_le_maxVarId {sig : Sig} :
    forall {t : Term sig} {v : Var sig}, Membership.mem t.vars v -> v.1 <= maxVarId t
  | .var w, v, h => by
    cases List.mem_cons.mp h with
    | inl e => subst e; exact Nat.le_refl _
    | inr hn => exact False.elim (List.not_mem_nil hn)
  | .sym _, _, h => False.elim (List.not_mem_nil h)
  | .app a b, v, h => by
    cases List.mem_append.mp h with
    | inl ha => exact Nat.le_trans (mem_vars_le_maxVarId ha) (Nat.le_max_left _ _)
    | inr hb => exact Nat.le_trans (mem_vars_le_maxVarId hb) (Nat.le_max_right _ _)

/-- Fresh variables `x_{k+1}, ..., x_m` for rule `rl` in Definition 5.1. -/
def freshVars {sig : Sig} (rl : Rule sig) (remTys : List (SType sig.SortId)) : List (Var sig) :=
  mkVars (Nat.max (maxVarId rl.lhs) (maxVarId rl.rhs) + 1) remTys

/-- Fresh variables never occur in `rl.lhs`. -/
theorem freshVars_not_mem_lhs {sig : Sig} {rl : Rule sig} {remTys : List (SType sig.SortId)} {v : Var sig}
    (hv : Membership.mem (freshVars rl remTys) v) : Not (Membership.mem rl.lhs.vars v) := fun hm =>
  Nat.not_lt_of_ge (mkVars_ge hv)
    (Nat.lt_succ_of_le (Nat.le_trans (mem_vars_le_maxVarId hm) (Nat.le_max_left _ _)))

/-- Fresh variables never occur in `rl.rhs`. -/
theorem freshVars_not_mem_rhs {sig : Sig} {rl : Rule sig} {remTys : List (SType sig.SortId)} {v : Var sig}
    (hv : Membership.mem (freshVars rl remTys) v) : Not (Membership.mem rl.rhs.vars v) := fun hm =>
  Nat.not_lt_of_ge (mkVars_ge hv)
    (Nat.lt_succ_of_le (Nat.le_trans (mem_vars_le_maxVarId hm) (Nat.le_max_right _ _)))

/-- Finds the 0-based index of a top-level variable pattern `.var v` in `pats`. -/
def findVarPatIdx {sig : Sig} : List (Term sig) -> Nat -> Var sig -> Option Nat
  | [], _, _ => none
  | .var w :: ps, k, v => if w = v then some k else findVarPatIdx ps (k + 1) v
  | _ :: ps, k, v => findVarPatIdx ps (k + 1) v

/-- Finds the 0-based index of `v` in a variable list `vs`. -/
def findVarIdx {sig : Sig} : List (Var sig) -> Nat -> Var sig -> Option Nat
  | [], _, _ => none
  | w :: ws, k, v => if w = v then some k else findVarIdx ws (k + 1) v

/-- Mapping `eta` associated to rule `rho`, `freshVs`, and `args` (Definition 5.1). -/
def mkEta {sig : Sig} (pats : List (Term sig)) (freshVs : List (Var sig)) (args : List Nat) :
    Var sig -> Nat := fun v =>
  match findVarPatIdx pats 0 v with
  | some idx => args.getD idx 0
  | none =>
    match findVarIdx freshVs 0 v with
    | some idx => args.getD (pats.length + idx) 0
    | none => 0

/-- Enumerates all `B`-substitutions `gamma` matching non-variable patterns in `pats` against `args`. -/
def enumMatchBindings {sig : Sig} (B : List (Term sig)) :
    List (Term sig) -> List Nat -> List (List (Prod (Var sig) (Term sig)))
  | [], _ => [[]]
  | p :: ps, a :: as =>
    match p with
    | .var _ => enumMatchBindings B ps as
    | _ =>
      match p.typeOf? with
      | some (.base iota) =>
        ((baseBucket B iota).filter (fun d => semMemBool B iota a d)).flatMap fun d =>
          match matchPattern p d with
          | some bs => (enumMatchBindings B ps as).map (fun rest => bs ++ rest)
          | none => []
      | _ => []
  | _ :: _, [] => []

/-- Single-rule confirmation check in Algorithm 5.2. -/
def ruleMatches {sig : Sig} (B : List (Term sig)) (conf : sig.Sym -> List Nat -> Term sig -> Bool)
    (f : sig.Sym) (rl : Rule sig) (args : List Nat) (t : Term sig) : Bool :=
  if rl.lhs.head = .sym f then
    let pats := rl.lhs.args
    if pats.length <= args.length then
      let freshVs := freshVars rl ((sig.symType f).argTypes.drop pats.length)
      let eta := mkEta pats freshVs args
      let rhsBody := Term.mkApps rl.rhs (freshVs.map Term.var)
      (enumMatchBindings B pats (args.take pats.length)).any (fun bs =>
        semMemBool B (sig.symType f).targetSort (nfVal B conf eta (rhsBody.subst (substOfPairs bs))) t)
    else false
  else false

/-- One monotone bottom-up step `Confirmed^i -> Confirmed^{i+1}` of Algorithm 5.2. -/
def stepConf {sig : Sig} (A : FinATRS sig) (B : List (Term sig))
    (conf : sig.Sym -> List Nat -> Term sig -> Bool) :
    sig.Sym -> List Nat -> Term sig -> Bool :=
  fun f args t => conf f args t || A.rules.any (fun rl => ruleMatches B conf f rl args t)

/-- `i`-th confirmation table `Confirmed^i` of Algorithm 5.2. -/
def confAt {sig : Sig} (A : FinATRS sig) (B : List (Term sig)) :
    Nat -> sig.Sym -> List Nat -> Term sig -> Bool
  | 0 => fun _ _ _ => false
  | i + 1 => stepConf A B (confAt A B i)

/-- Monotonicity of `confAt` in `i`: `Confirmed^i` persists to `Confirmed^{i+1}`. -/
theorem confAt_succ_of_true {sig : Sig} (A : FinATRS sig) (B : List (Term sig)) {i : Nat}
    {f : sig.Sym} {args : List Nat} {t : Term sig} (h : confAt A B i f args t = true) :
    confAt A B (i + 1) f args t = true := by
  unfold confAt stepConf; simp [h]

/-- Monotonicity of `confAt` for arbitrary `i <= j`. -/
theorem confAt_mono {sig : Sig} (A : FinATRS sig) (B : List (Term sig)) {i j : Nat} (hle : i <= j)
    {f : sig.Sym} {args : List Nat} {t : Term sig} (h : confAt A B i f args t = true) :
    confAt A B j f args t = true := by
  have hd : i + (j - i) = j := Nat.add_sub_cancel' hle
  rw [<- hd]
  induction (j - i) with
  | zero => exact h
  | succ k ih => rw [<- Nat.add_assoc]; exact confAt_succ_of_true A B ih

/-- Cartesian enumeration of `List Nat` tuples bounded componentwise by `bounds`. -/
def enumNatList : List Nat -> List (List Nat)
  | [] => [[]]
  | c :: cs => (List.range c).flatMap (fun x => (enumNatList cs).map (fun xs => x :: xs))

/-- Length of `enumNatList (tys.map (semCard B))` equals `prodSemCard B tys`. -/
theorem enumNatList_length {sig : Sig} (B : List (Term sig)) :
    forall tys : List (SType sig.SortId), (enumNatList (tys.map (semCard B))).length = prodSemCard B tys
  | [] => rfl
  | a :: as => by
    simp only [List.map_cons, enumNatList, prodSemCard, List.length_flatMap, List.length_map,
      enumNatList_length B as]
    have hsum : forall (n m : Nat), ((List.range n).map (fun _ => m)).sum = n * m := by
      intro n m; induction n with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih]
        simp [Nat.succ_mul]
    exact hsum (semCard B a) (prodSemCard B as)

/-- Membership characterization for `enumNatList bounds`. -/
theorem mem_enumNatList_iff :
    forall (bounds xs : List Nat),
      Membership.mem (enumNatList bounds) xs <->
        Exists fun hlen : xs.length = bounds.length =>
          forall i (hi : i < bounds.length), xs[i]'(by rw [hlen]; exact hi) < bounds[i]'hi
  | [], xs => by
    cases xs with
    | nil =>
      exact Iff.intro (fun _ => Exists.intro rfl (fun i hi => False.elim (Nat.not_lt_zero i hi)))
        (fun _ => List.mem_cons_self ..)
    | cons _ _ =>
      exact Iff.intro (fun h => by cases List.mem_cons.mp h with | inl e => cases e | inr hn => cases hn)
        (fun h => match h with | Exists.intro hl _ => nomatch hl)
  | c :: cs, xs => by
    unfold enumNatList
    constructor
    . intro hm
      match List.mem_flatMap.mp hm with
      | Exists.intro x (And.intro hx hm2) =>
        match List.mem_map.mp hm2 with
        | Exists.intro ys (And.intro hys heq) =>
          subst heq
          have hxc := List.mem_range.mp hx
          match (mem_enumNatList_iff cs ys).mp hys with
          | Exists.intro hlen hys_ok =>
            refine Exists.intro (congrArg Nat.succ hlen) (fun i hi => ?_)
            cases i with | zero => exact hxc | succ k => exact hys_ok k (Nat.lt_of_succ_lt_succ hi)
    . intro hex
      match hex with
      | Exists.intro hlen hok =>
        cases xs with
        | nil => cases hlen
        | cons x ys =>
          refine List.mem_flatMap.mpr (Exists.intro x (And.intro (List.mem_range.mpr (hok 0 (Nat.zero_lt_succ _))) ?_))
          refine List.mem_map.mpr (Exists.intro ys (And.intro ?_ rfl))
          exact (mem_enumNatList_iff cs ys).mpr
            (Exists.intro (Nat.succ.inj hlen) (fun i hi => hok (i + 1) (Nat.succ_lt_succ hi)))

/-- Explicit finite enumeration of all Algorithm 5.2 statement keys `(f, args, t)`. -/
def allStmts {sig : Sig} (B : List (Term sig)) (syms : List sig.Sym) :
    List (Prod sig.Sym (Prod (List Nat) (Term sig))) :=
  (syms.filter (fun f => !(sig.isCtor f))).flatMap fun f =>
    let argLists := enumNatList ((sig.symType f).argTypes.map (semCard B))
    let bucket := baseBucket B (sig.symType f).targetSort
    argLists.flatMap fun args => bucket.map fun t => (f, (args, t))

/-- Length of `allStmts B syms` equals `totalStmtCount B syms`. -/
theorem allStmts_length_eq {sig : Sig} (B : List (Term sig)) (syms : List sig.Sym) :
    (allStmts B syms).length = totalStmtCount B syms := by
  have hgen : forall (l : List sig.Sym) (acc : Nat),
      acc + ((l.filter (fun f => !(sig.isCtor f))).flatMap fun f =>
        (enumNatList ((sig.symType f).argTypes.map (semCard B))).flatMap fun args =>
          (baseBucket B (sig.symType f).targetSort).map fun t => (f, (args, t))).length =
      l.foldl (fun a f => if sig.isCtor f then a else a + symStmtCount B f) acc := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons f fs ih =>
      intro acc
      simp only [List.filter_cons, List.foldl_cons]
      cases hc : sig.isCtor f with
      | true => simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]; exact ih acc
      | false =>
        simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false, List.flatMap_cons,
          List.length_append]
        have hlen_f : ((enumNatList ((sig.symType f).argTypes.map (semCard B))).map
            (fun args => ((baseBucket B (sig.symType f).targetSort).map
              (fun t => (f, (args, t)))).length)).sum = symStmtCount B f := by
          have hsum : forall (k : Nat) (l0 : List (List Nat)),
              (l0.map (fun _ => k)).sum = l0.length * k := by
            intro k l0; induction l0 with
            | nil => simp
            | cons _ _ ih0 => simp [ih0, Nat.succ_mul, Nat.add_comm]
          simp only [List.length_map]
          rw [hsum (baseBucket B (sig.symType f).targetSort).length, enumNatList_length]; rfl
        rw [List.length_flatMap, hlen_f, <- Nat.add_assoc]
        exact ih (acc + symStmtCount B f)
  have h0 := hgen syms 0; rw [Nat.zero_add] at h0; exact h0

/-- Number of confirmed statements in `allStmts B syms` under `conf`. -/
def trueCount {sig : Sig} (B : List (Term sig)) (syms : List sig.Sym)
    (conf : sig.Sym -> List Nat -> Term sig -> Bool) : Nat :=
  ((allStmts B syms).filter (fun k => conf k.1 k.2.1 k.2.2)).length

/-- Bounded fixpoint search up to `totalStmtCount B syms` steps. -/
def algFixpointLoop {sig : Sig} (A : FinATRS sig) (B : List (Term sig)) (syms : List sig.Sym) :
    Nat -> Nat -> Nat
  | 0, i => i
  | fuel + 1, i =>
    if (allStmts B syms).all (fun k =>
        decide (confAt A B (i + 1) k.1 k.2.1 k.2.2 = confAt A B i k.1 k.2.1 k.2.2))
    then i
    else algFixpointLoop A B syms fuel (i + 1)

/-- Fixpoint step index `I` of Algorithm 5.2. -/
def algFixpoint {sig : Sig} (A : FinATRS sig) (B : List (Term sig)) (syms : List sig.Sym) : Nat :=
  algFixpointLoop A B syms (totalStmtCount B syms) 0

/-- Strict count increase whenever a monotone `Bool` predicate adds at least one `true` key. -/
theorem filter_length_lt_of_mono {alpha : Type} (p q : alpha -> Bool)
    (hmono : forall x, p x = true -> q x = true) :
    forall (xs : List alpha),
      (xs.filter p).length <= (xs.filter q).length /\
      ((Exists fun x => Membership.mem xs x /\ p x = false /\ q x = true) ->
        (xs.filter p).length < (xs.filter q).length)
  | [] => And.intro (Nat.le_refl 0)
      (fun hex => match hex with | Exists.intro _ (And.intro h _) => False.elim (List.not_mem_nil h))
  | y :: ys => by
    have ih := filter_length_lt_of_mono p q hmono ys
    simp only [List.filter_cons]
    cases hp : p y with
    | true =>
      have hq := hmono y hp
      simp only [hq, ite_true, List.length_cons]
      refine And.intro (Nat.succ_le_succ ih.1) (fun hex => ?_)
      match hex with
      | Exists.intro z (And.intro hz (And.intro hzp hzq)) =>
        cases List.mem_cons.mp hz with
        | inl e => subst e; rw [hp] at hzp; cases hzp
        | inr hmy => exact Nat.succ_lt_succ (ih.2 (Exists.intro z (And.intro hmy (And.intro hzp hzq))))
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      cases hq : q y with
      | true =>
        simp only [ite_true, List.length_cons]
        exact And.intro (Nat.le_trans ih.1 (Nat.le_succ _)) (fun _ => Nat.lt_succ_of_le ih.1)
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        refine And.intro ih.1 (fun hex => ?_)
        match hex with
        | Exists.intro z (And.intro hz (And.intro hzp hzq)) =>
          cases List.mem_cons.mp hz with
          | inl e => subst e; rw [hq] at hzq; cases hzq
          | inr hmy => exact ih.2 (Exists.intro z (And.intro hmy (And.intro hzp hzq)))

/-- Membership characterization for `allStmts B syms`. -/
theorem mem_allStmts_iff {sig : Sig} (B : List (Term sig)) (syms : List sig.Sym)
    (k : Prod sig.Sym (Prod (List Nat) (Term sig))) :
    Membership.mem (allStmts B syms) k <->
      Membership.mem syms k.1 /\ sig.isCtor k.1 = false /\
      (Exists fun hlen : k.2.1.length = (sig.symType k.1).argTypes.length =>
        forall i (hi : i < (sig.symType k.1).argTypes.length),
          k.2.1[i]'(by rw [hlen]; exact hi) < semCard B ((sig.symType k.1).argTypes[i]'hi)) /\
      Membership.mem (baseBucket B (sig.symType k.1).targetSort) k.2.2 := by
  unfold allStmts
  constructor
  . intro hm
    match List.mem_flatMap.mp hm with
    | Exists.intro f (And.intro hff hm2) =>
      have hf_sp := List.mem_filter.mp hff
      have hnc : sig.isCtor f = false := by cases hc : sig.isCtor f <;> simp_all
      match List.mem_flatMap.mp hm2 with
      | Exists.intro args (And.intro hargs hm3) =>
        match List.mem_map.mp hm3 with
        | Exists.intro t (And.intro ht heq) =>
          rw [<- heq]
          refine And.intro hf_sp.1 (And.intro hnc (And.intro ?_ ht))
          match (mem_enumNatList_iff ((sig.symType f).argTypes.map (semCard B)) args).mp hargs with
          | Exists.intro hlen hok =>
            refine Exists.intro (by simpa [List.length_map] using hlen) (fun i hi => ?_)
            have h0 := hok i (by simpa [List.length_map] using hi)
            simp only [List.getElem_map] at h0; exact h0
  . intro h
    have hf_f : Membership.mem (syms.filter (fun f => !(sig.isCtor f))) k.1 :=
      List.mem_filter.mpr (And.intro h.1 (by simp [h.2.1]))
    refine List.mem_flatMap.mpr (Exists.intro k.1 (And.intro hf_f ?_))
    match h.2.2.1 with
    | Exists.intro hlen hok =>
      have hargs : Membership.mem (enumNatList ((sig.symType k.1).argTypes.map (semCard B))) k.2.1 :=
        (mem_enumNatList_iff _ k.2.1).mpr (Exists.intro (by simpa [List.length_map] using hlen) (fun i hi => by
          simp only [List.length_map] at hi; simp only [List.getElem_map]; exact hok i hi))
      exact List.mem_flatMap.mpr (Exists.intro k.2.1 (And.intro hargs
        (List.mem_map.mpr (Exists.intro k.2.2 (And.intro h.2.2.2 (by cases k with | mk _ p => cases p; rfl))))))

/-- Fixpoint theorem: at `I = algFixpoint A B syms`, `Confirmed^{I+1}` agrees with `Confirmed^I` on `allStmts`,
and `I <= totalStmtCount B syms`. -/
theorem algFixpoint_spec {sig : Sig} (A : FinATRS sig) (B : List (Term sig)) (syms : List sig.Sym) :
    let I := algFixpoint A B syms
    I <= totalStmtCount B syms /\
    forall k, Membership.mem (allStmts B syms) k ->
      confAt A B (I + 1) k.1 k.2.1 k.2.2 = confAt A B I k.1 k.2.1 k.2.2 := by
  have hloop : forall (fuel i : Nat),
      trueCount B syms (confAt A B i) + fuel >= totalStmtCount B syms ->
      let I := algFixpointLoop A B syms fuel i
      I <= i + fuel /\
      forall k, Membership.mem (allStmts B syms) k ->
        confAt A B (I + 1) k.1 k.2.1 k.2.2 = confAt A B I k.1 k.2.1 k.2.2 := by
    intro fuel
    induction fuel with
    | zero =>
      intro i hge
      simp only [algFixpointLoop, Nat.add_zero] at hge |-
      refine And.intro (Nat.le_refl i) (fun k hk => ?_)
      have hfull : trueCount B syms (confAt A B i) = (allStmts B syms).length := by
        rw [allStmts_length_eq]; exact Nat.le_antisymm
          (by rw [<- allStmts_length_eq]; exact List.length_filter_le _ _) hge
      cases hc1 : confAt A B i k.1 k.2.1 k.2.2 with
      | true => exact confAt_succ_of_true A B hc1
      | false =>
        have hlt := (filter_length_lt_of_mono (fun x => confAt A B i x.1 x.2.1 x.2.2) (fun _ => true)
          (fun _ _ => rfl) (allStmts B syms)).2 (Exists.intro k (And.intro hk (And.intro hc1 rfl)))
        have hlen : ((allStmts B syms).filter (fun _ => true)).length = (allStmts B syms).length := by
          simp
        rw [hlen] at hlt
        change trueCount B syms (confAt A B i) < (allStmts B syms).length at hlt
        rw [hfull] at hlt; exact False.elim (Nat.lt_irrefl _ hlt)
    | succ f' ih =>
      intro i hge
      unfold algFixpointLoop
      cases hall : (allStmts B syms).all (fun k =>
          decide (confAt A B (i + 1) k.1 k.2.1 k.2.2 = confAt A B i k.1 k.2.1 k.2.2)) with
      | true =>
        simp only [ite_true]
        refine And.intro (Nat.le_add_right i (f' + 1)) (fun k hk => ?_)
        exact of_decide_eq_true (List.all_eq_true.mp hall k hk)
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have hnot : Exists fun k => Membership.mem (allStmts B syms) k /\
            Not (confAt A B (i + 1) k.1 k.2.1 k.2.2 = confAt A B i k.1 k.2.1 k.2.2) := by
          have hall_inv : forall (l : List (Prod sig.Sym (Prod (List Nat) (Term sig))))
              (p : Prod sig.Sym (Prod (List Nat) (Term sig)) -> Bool),
              l.all p = false -> Exists fun k => Membership.mem l k /\ p k = false := by
            intro l p hl
            induction l with
            | nil => cases hl
            | cons x xs ihx =>
              simp only [List.all_cons, Bool.and_eq_false_iff] at hl
              cases hl with
              | inl hx => exact Exists.intro x (And.intro (List.mem_cons_self ..) hx)
              | inr hxs =>
                match ihx hxs with
                | Exists.intro y (And.intro hy hpy) =>
                  exact Exists.intro y (And.intro (List.mem_cons_of_mem x hy) hpy)
          match hall_inv _ _ hall with
          | Exists.intro k (And.intro hk hb) =>
            exact Exists.intro k (And.intro hk (fun e => by simp [e] at hb))
        have hstrict : trueCount B syms (confAt A B i) < trueCount B syms (confAt A B (i + 1)) := by
          refine (filter_length_lt_of_mono (fun x => confAt A B i x.1 x.2.1 x.2.2)
            (fun x => confAt A B (i + 1) x.1 x.2.1 x.2.2)
            (fun _ h => confAt_succ_of_true A B h) (allStmts B syms)).2 ?_
          match hnot with
          | Exists.intro k (And.intro hk hne) =>
            cases hci : confAt A B i k.1 k.2.1 k.2.2 with
            | true => exact False.elim (hne ((confAt_succ_of_true A B hci).trans hci.symm))
            | false =>
              cases hci1 : confAt A B (i + 1) k.1 k.2.1 k.2.2 with
              | false => exact False.elim (hne (hci1.trans hci.symm))
              | true => exact Exists.intro k (And.intro hk (And.intro hci hci1))
        have hge' : trueCount B syms (confAt A B (i + 1)) + f' >= totalStmtCount B syms :=
          Nat.le_trans hge (by
            rw [Nat.add_comm f' 1, <- Nat.add_assoc]; exact Nat.add_le_add_right hstrict f')
        have hr := ih (i + 1) hge'
        rw [Nat.add_assoc, Nat.add_comm 1 f'] at hr; exact hr
  have h0 := hloop (totalStmtCount B syms) 0 (Nat.le_add_left _ _)
  rw [Nat.zero_add] at h0; exact h0

/-- Helper: lookup in `substOfPairs (l1 ++ l2)` skips `l1` when `v` is not in `l1.map Prod.fst`. -/
theorem substOfPairs_append_right {sig : Sig} {l1 l2 : List (Prod (Var sig) (Term sig))} {v : Var sig}
    (hnot : Not (Membership.mem (l1.map Prod.fst) v)) :
    substOfPairs (l1 ++ l2) v = substOfPairs l2 v := by
  induction l1 with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | mk w t =>
      have hne : Not (v = w) := fun e => by subst e; exact hnot (List.mem_cons_self ..)
      have hnot' : Not (Membership.mem (ps.map Prod.fst) v) := fun hm => hnot (List.mem_cons_of_mem w hm)
      simp only [List.cons_append, substOfPairs]; rw [ite_of_false hne]; exact ih hnot'

/-- Helper: if `v` is not in `ps.map Prod.fst`, `substOfPairs ps v = .var v`. -/
theorem substOfPairs_not_mem {sig : Sig} {ps : List (Prod (Var sig) (Term sig))} {v : Var sig}
    (hnot : Not (Membership.mem (ps.map Prod.fst) v)) : substOfPairs ps v = .var v := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    cases p with
    | mk w t =>
      have hne : Not (v = w) := fun e => by subst e; exact hnot (List.mem_cons_self ..)
      unfold substOfPairs; rw [ite_of_false hne]
      exact ih (fun hm => hnot (List.mem_cons_of_mem w hm))

/-- Variables bound in `enumMatchBindings B pats args` all come from `(pats.map Term.vars).flatten`. -/
theorem enumMatchBindings_vars_subset {sig : Sig} (B : List (Term sig)) :
    forall (pats : List (Term sig)) (args : List Nat) (bs : List (Prod (Var sig) (Term sig))),
      Membership.mem (enumMatchBindings B pats args) bs ->
      forall v, Membership.mem (bs.map Prod.fst) v -> Membership.mem (pats.map Term.vars).flatten v
  | [], _, bs, hbs, v, hv => by
    cases List.mem_cons.mp hbs with
    | inl e => subst e; cases hv
    | inr hn => exact False.elim (List.not_mem_nil hn)
  | _ :: _, [], bs, hbs, _, _ => by unfold enumMatchBindings at hbs; exact False.elim (List.not_mem_nil hbs)
  | p :: ps, a :: as, bs, hbs, v, hv => by
    have hstep : Membership.mem (match p.typeOf? with
        | some (.base iota) =>
          ((baseBucket B iota).filter (fun d => semMemBool B iota a d)).flatMap fun d =>
            match matchPattern p d with
            | some bs0 => (enumMatchBindings B ps as).map (fun rest => bs0 ++ rest)
            | none => []
        | _ => []) bs ->
        Membership.mem ((p :: ps).map Term.vars).flatten v := by
      intro hm
      cases hty : p.typeOf? with
      | none => rw [hty] at hm; exact False.elim (List.not_mem_nil hm)
      | some tyP =>
        rw [hty] at hm
        cases tyP with
        | arr _ _ => exact False.elim (List.not_mem_nil hm)
        | base iota =>
          match List.mem_flatMap.mp hm with
          | Exists.intro d (And.intro _ hrest) =>
            cases hmp : matchPattern p d with
            | none => rw [hmp] at hrest; exact False.elim (List.not_mem_nil hrest)
            | some bs0 =>
              rw [hmp] at hrest
              match List.mem_map.mp hrest with
              | Exists.intro rest (And.intro hrest_m heq) =>
                subst heq
                rw [List.map_append, List.mem_append] at hv
                cases hv with
                | inl hv0 =>
                  rw [matchPattern_vars hmp] at hv0
                  exact List.mem_append_left _ hv0
                | inr hvr => exact List.mem_append_right _ (enumMatchBindings_vars_subset B ps as rest hrest_m v hvr)
    cases p with
    | var _ =>
      unfold enumMatchBindings at hbs
      exact List.mem_append_right _ (enumMatchBindings_vars_subset B ps as bs hbs v hv)
    | sym _ => exact hstep (by unfold enumMatchBindings at hbs; exact hbs)
    | app _ _ => exact hstep (by unfold enumMatchBindings at hbs; exact hbs)

/-- Soundness of `enumMatchBindings`: every returned pair list `bs` matches `pats` cleanly into `B`. -/
theorem enumMatchBindings_sound {sig : Sig} {B : List (Term sig)}
    (hB_data : forall u, Membership.mem B u -> IsData u)
    (hB_sub : forall u v, Membership.mem B u -> Subterm u v -> Membership.mem B v) :
    forall (pats : List (Term sig)) (args : List Nat)
      (_hpat : forall p, Membership.mem pats p -> IsPattern p)
      (_hnd : NoDup (pats.map Term.vars).flatten)
      (bs : List (Prod (Var sig) (Term sig))),
      Membership.mem (enumMatchBindings B pats args) bs ->
      NoDup (bs.map Prod.fst) /\
      (forall v, Membership.mem (bs.map Prod.fst) v ->
        Membership.mem (pats.map Term.vars).flatten v /\
        Not (Exists fun j => Exists fun (hj : j < pats.length) => pats[j]'hj = .var v)) /\
      (forall q, Membership.mem bs q -> Membership.mem B q.2 /\ IsData q.2 /\ HasType q.2 q.1.2) /\
      (forall j (hj : j < pats.length) (hjA : j < args.length) (iota : sig.SortId),
        Not (Exists fun v => pats[j]'hj = .var v) ->
        HasType (pats[j]'hj) (.base iota) ->
        semMem B iota (args[j]'hjA) ((pats[j]'hj).subst (substOfPairs bs)) /\
        Membership.mem B ((pats[j]'hj).subst (substOfPairs bs)) /\
        IsData ((pats[j]'hj).subst (substOfPairs bs))) /\
      (forall j (hj : j < pats.length),
        Not (Exists fun v => pats[j]'hj = .var v) ->
        forall v, Membership.mem (pats[j]'hj).vars v -> Membership.mem (bs.map Prod.fst) v) := by
  intro pats
  induction pats with
  | nil =>
    intro args _ _ bs hbs
    cases List.mem_cons.mp hbs with
    | inr hn => exact False.elim (List.not_mem_nil hn)
    | inl e =>
      subst e
      exact And.intro NoDup.nil (And.intro (fun _ h => False.elim (List.not_mem_nil h))
        (And.intro (fun _ h => False.elim (List.not_mem_nil h))
          (And.intro (fun j hj => False.elim (Nat.not_lt_zero j hj))
            (fun j hj => False.elim (Nat.not_lt_zero j hj)))))
  | cons p ps ih =>
    intro args hpat hnd bs hbs
    cases args with
    | nil => unfold enumMatchBindings at hbs; exact False.elim (List.not_mem_nil hbs)
    | cons a as =>
      have hp := hpat p (List.mem_cons_self ..)
      have hps_pat : forall q, Membership.mem ps q -> IsPattern q := fun q hq => hpat q (List.mem_cons_of_mem p hq)
      have hnd_sp := (noDup_append_iff (xs := p.vars) (ys := (ps.map Term.vars).flatten)).mp hnd
      have hrest_step : forall (hnv : Not (Exists fun v => p = .var v))
          (hm : Membership.mem (match p.typeOf? with
            | some (.base iota) =>
              ((baseBucket B iota).filter (fun d => semMemBool B iota a d)).flatMap fun d =>
                match matchPattern p d with
                | some bs0 => (enumMatchBindings B ps as).map (fun rest => bs0 ++ rest)
                | none => []
            | _ => []) bs),
          NoDup (bs.map Prod.fst) /\
          (forall v, Membership.mem (bs.map Prod.fst) v ->
            Membership.mem ((p :: ps).map Term.vars).flatten v /\
            Not (Exists fun j => Exists fun (hj : j < (p :: ps).length) => (p :: ps)[j]'hj = .var v)) /\
          (forall q, Membership.mem bs q -> Membership.mem B q.2 /\ IsData q.2 /\ HasType q.2 q.1.2) /\
          (forall j (hj : j < (p :: ps).length) (hjA : j < (a :: as).length) (iota : sig.SortId),
            Not (Exists fun v => (p :: ps)[j]'hj = .var v) ->
            HasType ((p :: ps)[j]'hj) (.base iota) ->
            semMem B iota ((a :: as)[j]'hjA) (((p :: ps)[j]'hj).subst (substOfPairs bs)) /\
            Membership.mem B (((p :: ps)[j]'hj).subst (substOfPairs bs)) /\
            IsData (((p :: ps)[j]'hj).subst (substOfPairs bs))) /\
          (forall j (hj : j < (p :: ps).length),
            Not (Exists fun v => (p :: ps)[j]'hj = .var v) ->
            forall v, Membership.mem ((p :: ps)[j]'hj).vars v -> Membership.mem (bs.map Prod.fst) v) := by
        intro hnv hm
        cases hty : p.typeOf? with
        | none => rw [hty] at hm; exact False.elim (List.not_mem_nil hm)
        | some tyP =>
          rw [hty] at hm
          cases tyP with
          | arr _ _ => exact False.elim (List.not_mem_nil hm)
          | base iota0 =>
            match List.mem_flatMap.mp hm with
            | Exists.intro d (And.intro hd_mem hrest) =>
              have hd_sp := List.mem_filter.mp hd_mem
              have hd_B := mem_B_of_semMem hd_sp.2
              have hd_data := hB_data d hd_B.1
              cases hmp : matchPattern p d with
              | none => rw [hmp] at hrest; exact False.elim (List.not_mem_nil hrest)
              | some bs0 =>
                rw [hmp] at hrest
                match List.mem_map.mp hrest with
                | Exists.intro rest (And.intro hrest_m heq) =>
                  subst heq
                  have hrec := ih as hps_pat hnd_sp.2.1 rest hrest_m
                  have hvars0 := matchPattern_vars hmp
                  have hnd_all : NoDup ((bs0 ++ rest).map Prod.fst) := by
                    rw [List.map_append]; refine noDup_append_iff.mpr (And.intro (by rw [hvars0]; exact hnd_sp.1)
                      (And.intro hrec.1 (fun v hv0 hvr => hnd_sp.2.2 v (by rw [<- hvars0]; exact hv0)
                        (hrec.2.1 v hvr).1)))
                  have hsub0 := matchPattern_data_subterm hmp hp hd_data hty hd_B.2
                  refine And.intro hnd_all (And.intro (fun v hv => ?_) (And.intro (fun q hq => ?_)
                    (And.intro (fun j hj hjA iota hnvj htyj => ?_) (fun j hj hnvj v hv => ?_))))
                  . rw [List.map_append, List.mem_append] at hv
                    cases hv with
                    | inl hv0 =>
                      have hvp : Membership.mem p.vars v := by rw [<- hvars0]; exact hv0
                      refine And.intro (List.mem_append_left _ hvp) (fun hex => ?_)
                      match hex with
                      | Exists.intro j (Exists.intro hj ej) =>
                        cases j with
                        | zero => exact hnv (Exists.intro v ej)
                        | succ k =>
                          have hkv : Membership.mem ((ps[k]'(Nat.lt_of_succ_lt_succ hj)).vars) v := by
                            simp only [List.getElem_cons_succ] at ej
                            rw [ej]; exact List.mem_cons_self ..
                          exact hnd_sp.2.2 v hvp (List.mem_flatten.mpr
                            (Exists.intro ((ps[k]'(Nat.lt_of_succ_lt_succ hj)).vars)
                              (And.intro (List.mem_map.mpr (Exists.intro _ (And.intro (List.getElem_mem _) rfl)))
                                hkv)))
                    | inr hvr =>
                      have hr1 := hrec.2.1 v hvr
                      refine And.intro (List.mem_append_right _ hr1.1) (fun hex => ?_)
                      match hex with
                      | Exists.intro j (Exists.intro hj ej) =>
                        cases j with
                        | zero =>
                          have hvp : Membership.mem p.vars v := by
                            simp only [List.getElem_cons_zero] at ej
                            rw [ej]; exact List.mem_cons_self ..
                          exact hnd_sp.2.2 v hvp hr1.1
                        | succ k => exact hr1.2 (Exists.intro k (Exists.intro (Nat.lt_of_succ_lt_succ hj) ej))
                  . cases List.mem_append.mp hq with
                    | inl hq0 =>
                      have h0 := hsub0 q.1 q.2 (by cases q; exact hq0)
                      exact And.intro (hB_sub d q.2 hd_B.1 h0.1) h0.2
                    | inr hqr => exact hrec.2.2.1 q hqr
                  . cases j with
                    | zero =>
                      have hi_eq : iota = iota0 := SType.base.inj (HasType.unique htyj hty)
                      subst hi_eq
                      have hp_sub : p.subst (substOfPairs (bs0 ++ rest)) = d :=
                        matchPattern_subst p d bs0 _ hmp hnd_sp.1
                          (fun v t hvt => substOfPairs_mem hnd_all (List.mem_append_left rest hvt))
                      simp only [List.getElem_cons_zero]; rw [hp_sub]
                      exact And.intro hd_sp.2 (And.intro hd_B.1 hd_data)
                    | succ k =>
                      have hk_eq : ((p :: ps)[k + 1]'hj).subst (substOfPairs (bs0 ++ rest)) =
                          ((p :: ps)[k + 1]'hj).subst (substOfPairs rest) := by
                        refine Term.subst_congr (fun v hv => substOfPairs_append_right (fun hm0 => ?_))
                        have hvp : Membership.mem p.vars v := by rw [<- hvars0]; exact hm0
                        exact hnd_sp.2.2 v hvp (List.mem_flatten.mpr
                          (Exists.intro (ps[k]'(Nat.lt_of_succ_lt_succ hj)).vars
                            (And.intro (List.mem_map.mpr (Exists.intro _ (And.intro (List.getElem_mem _) rfl))) hv)))
                      simp only [List.getElem_cons_succ] at hk_eq htyj hnvj |-
                      rw [hk_eq]
                      exact hrec.2.2.2.1 k (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hjA) iota hnvj htyj
                  . rw [List.map_append, List.mem_append]
                    cases j with
                    | zero => left; rw [hvars0]; exact hv
                    | succ k => right; exact hrec.2.2.2.2 k (Nat.lt_of_succ_lt_succ hj) hnvj v hv
      cases p with
      | var w0 =>
        unfold enumMatchBindings at hbs
        have hrec := ih as hps_pat hnd_sp.2.1 bs hbs
        refine And.intro hrec.1 (And.intro (fun w hw => ?_) (And.intro hrec.2.2.1
          (And.intro (fun j hj hjA iota hnv htyj => ?_) (fun j hj hnv v hv => ?_))))
        . have hr1 := hrec.2.1 w hw
          refine And.intro (List.mem_append_right _ hr1.1) (fun hex => ?_)
          match hex with
          | Exists.intro j (Exists.intro hj ej) =>
            cases j with
            | zero =>
              have hw0 : w0 = w := by
                simp only [List.getElem_cons_zero] at ej; exact Term.var.inj ej
              subst hw0; exact hnd_sp.2.2 w0 (List.mem_cons_self ..) hr1.1
            | succ k => exact hr1.2 (Exists.intro k (Exists.intro (Nat.lt_of_succ_lt_succ hj) ej))
        . cases j with
          | zero => exact False.elim (hnv (Exists.intro w0 rfl))
          | succ k => exact hrec.2.2.2.1 k (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hjA) iota hnv htyj
        . cases j with
          | zero => exact False.elim (hnv (Exists.intro w0 rfl))
          | succ k => exact hrec.2.2.2.2 k (Nat.lt_of_succ_lt_succ hj) hnv v hv
      | sym c =>
        exact hrest_step (fun hex => match hex with | Exists.intro _ e => nomatch e)
          (by unfold enumMatchBindings at hbs; exact hbs)
      | app p1 p2 =>
        exact hrest_step (fun hex => match hex with | Exists.intro _ e => nomatch e)
          (by unfold enumMatchBindings at hbs; exact hbs)

/-- Lookup in `substOfPairs (l1 ++ l2)` matches `l1` when `v` is in `l1.map Prod.fst`. -/
theorem substOfPairs_append_left {sig : Sig} {l1 l2 : List (Prod (Var sig) (Term sig))} {v : Var sig}
    (hmem : Membership.mem (l1.map Prod.fst) v) :
    substOfPairs (l1 ++ l2) v = substOfPairs l1 v := by
  induction l1 with
  | nil => exact False.elim (List.not_mem_nil hmem)
  | cons p ps ih =>
    cases p with
    | mk w t =>
      simp only [List.cons_append, substOfPairs]
      cases hd : decide (v = w) with
      | true => rw [ite_of_true (of_decide_eq_true hd), ite_of_true (of_decide_eq_true hd)]
      | false =>
        have hne := of_decide_eq_false hd
        rw [ite_of_false hne, ite_of_false hne]
        cases List.mem_cons.mp hmem with
        | inl e => exact False.elim (hne e)
        | inr hm => exact ih hm

/-- Completeness of `enumMatchBindings`: any substitution matching non-variable `pats` into `args`
is found in `enumMatchBindings B pats args`. -/
theorem enumMatchBindings_complete {sig : Sig} {B : List (Term sig)} :
    forall (pats : List (Term sig)) (args : List Nat) (g : Subst sig)
      (hlen : pats.length <= args.length),
      (forall p, Membership.mem pats p -> IsPattern p) ->
      NoDup (pats.map Term.vars).flatten ->
      (forall j (hj : j < pats.length),
        Not (Exists fun v => pats[j]'hj = .var v) ->
        Exists fun iota : sig.SortId =>
          HasType (pats[j]'hj) (.base iota) /\
          semMem B iota (args[j]'(Nat.lt_of_lt_of_le hj hlen)) ((pats[j]'hj).subst g)) ->
      Exists fun bs : List (Prod (Var sig) (Term sig)) =>
        Membership.mem (enumMatchBindings B pats args) bs /\
        (forall v, Membership.mem (bs.map Prod.fst) v -> substOfPairs bs v = g v) /\
        (forall j (hj : j < pats.length),
          Not (Exists fun v => pats[j]'hj = .var v) ->
          forall v, Membership.mem (pats[j]'hj).vars v -> Membership.mem (bs.map Prod.fst) v) := by
  intro pats
  induction pats with
  | nil =>
    intro args g _ _ _ _
    exact Exists.intro [] (And.intro (List.mem_cons_self ..)
      (And.intro (fun _ h => False.elim (List.not_mem_nil h))
        (fun j hj => False.elim (Nat.not_lt_zero j hj))))
  | cons p ps ih =>
    intro args g hlen hpat hnd hmatch
    cases args with
    | nil => cases hlen
    | cons a as =>
      have hp := hpat p (List.mem_cons_self ..)
      have hps_pat : forall q, Membership.mem ps q -> IsPattern q := fun q hq => hpat q (List.mem_cons_of_mem p hq)
      have hnd_sp := (noDup_append_iff (xs := p.vars) (ys := (ps.map Term.vars).flatten)).mp hnd
      have hrec := ih as g (Nat.le_of_succ_le_succ hlen) hps_pat hnd_sp.2.1
        (fun k hk hnv => hmatch (k + 1) (Nat.succ_lt_succ hk) hnv)
      match hrec with
      | Exists.intro rest (And.intro hrest_m (And.intro hrest_g hrest_v)) =>
        have hstep_nv : forall (hnv : Not (Exists fun v => p = .var v)),
            Exists fun bs =>
              Membership.mem (match p.typeOf? with
                | some (.base iota) =>
                  ((baseBucket B iota).filter (fun d => semMemBool B iota a d)).flatMap fun d =>
                    match matchPattern p d with
                    | some bs0 => (enumMatchBindings B ps as).map (fun r => bs0 ++ r)
                    | none => []
                | _ => []) bs /\
              (forall v, Membership.mem (bs.map Prod.fst) v -> substOfPairs bs v = g v) /\
              (forall j (hj : j < (p :: ps).length),
                Not (Exists fun v => (p :: ps)[j]'hj = .var v) ->
                forall v, Membership.mem ((p :: ps)[j]'hj).vars v -> Membership.mem (bs.map Prod.fst) v) := by
          intro hnv
          match hmatch 0 (Nat.zero_lt_succ _) hnv with
          | Exists.intro iota0 (And.intro hty0 hsem0) =>
            have hty_eq : p.typeOf? = some (.base iota0) := hty0
            rw [hty_eq]
            have hd_B := mem_B_of_semMem hsem0
            have hd_buck : Membership.mem (baseBucket B iota0) (p.subst g) := mem_baseBucket_iff.mpr hd_B
            have hd_filt : Membership.mem ((baseBucket B iota0).filter (fun d => semMemBool B iota0 a d)) (p.subst g) :=
              List.mem_filter.mpr (And.intro hd_buck hsem0)
            have hcomp := matchPattern_complete p g hp
            let bs0 := p.vars.map (fun v => (v, g v))
            have hbs0_vars : bs0.map Prod.fst = p.vars := by
              dsimp only [bs0]; rw [List.map_map]; exact List.map_id'' (fun _ => rfl) p.vars
            have hmem_bs : Membership.mem (
                ((baseBucket B iota0).filter (fun d => semMemBool B iota0 a d)).flatMap fun d =>
                  match matchPattern p d with
                  | some bs1 => (enumMatchBindings B ps as).map (fun r => bs1 ++ r)
                  | none => []) (bs0 ++ rest) :=
              List.mem_flatMap.mpr (Exists.intro (p.subst g) (And.intro hd_filt (by
                rw [hcomp]; exact List.mem_map.mpr (Exists.intro rest (And.intro hrest_m rfl)))))
            refine Exists.intro (bs0 ++ rest)
              (And.intro hmem_bs (And.intro (fun v hv => ?_) (fun j hj hnvj v hv => ?_)))
            . rw [List.map_append, List.mem_append] at hv
              cases hv with
              | inl hv0 =>
                have hvp : Membership.mem p.vars v := by rw [<- hbs0_vars]; exact hv0
                rw [substOfPairs_append_left hv0]
                exact substOfPairs_mem (by rw [hbs0_vars]; exact hnd_sp.1)
                  (List.mem_map.mpr (Exists.intro v (And.intro hvp rfl)))
              | inr hvr =>
                have hnot0 : Not (Membership.mem (bs0.map Prod.fst) v) := fun hm0 =>
                  hnd_sp.2.2 v (by rw [<- hbs0_vars]; exact hm0)
                    (enumMatchBindings_vars_subset B ps as rest hrest_m v hvr)
                rw [substOfPairs_append_right hnot0]; exact hrest_g v hvr
            . rw [List.map_append, List.mem_append]
              cases j with
              | zero => left; rw [hbs0_vars]; exact hv
              | succ k => right; exact hrest_v k (Nat.lt_of_succ_lt_succ hj) hnvj v hv
        cases p with
        | var v =>
          refine Exists.intro rest (And.intro (by unfold enumMatchBindings; exact hrest_m)
            (And.intro hrest_g (fun j hj hnvj w hw => ?_)))
          cases j with
          | zero => exact False.elim (hnvj (Exists.intro v rfl))
          | succ k => exact hrest_v k (Nat.lt_of_succ_lt_succ hj) hnvj w hw
        | sym _ => exact hstep_nv (fun hex => match hex with | Exists.intro _ e => nomatch e)
        | app _ _ => exact hstep_nv (fun hex => match hex with | Exists.intro _ e => nomatch e)

/-- Every subterm of a well-typed term is well-typed. -/
theorem wellTyped_of_subterm {sig : Sig} :
    forall {s u : Term sig} {ty : SType sig.SortId},
      HasType s ty -> Subterm s u -> Exists fun tyU => HasType u tyU
  | s, _, ty, hs, Or.inl e => by subst e; exact Exists.intro ty hs
  | .var _, _, _, _, Or.inr h => False.elim h
  | .sym _, _, _, _, Or.inr h => False.elim h
  | .app s1 s2, u, _, hs, Or.inr h =>
    match HasType.app_inv hs with
    | Exists.intro a (And.intro h1 h2) =>
      match h with
      | Or.inl hs1 => wellTyped_of_subterm h1 (Or.inr hs1)
      | Or.inr (Or.inl e) => by subst e; exact Exists.intro a h2
      | Or.inr (Or.inr hs2) => wellTyped_of_subterm h2 (Or.inr hs2)

/-- Every variable of `t.subst g` occurs in `g w` for some variable `w` of `t`. -/
theorem mem_vars_subst_iff {sig : Sig} {g : Subst sig} :
    forall {t : Term sig} {v : Var sig},
      Membership.mem (t.subst g).vars v <->
        Exists fun w => Membership.mem t.vars w /\ Membership.mem (g w).vars v
  | .var w, v =>
    Iff.intro (fun h => Exists.intro w (And.intro (List.mem_cons_self ..) h))
      (fun hex => by
        match hex with
        | Exists.intro u (And.intro hu hgv) =>
          cases List.mem_cons.mp hu with
          | inl e => subst e; exact hgv
          | inr hn => exact False.elim (List.not_mem_nil hn))
  | .sym _, _ =>
    Iff.intro (fun h => False.elim (List.not_mem_nil h))
      (fun hex => match hex with | Exists.intro _ (And.intro h _) => False.elim (List.not_mem_nil h))
  | .app s t, v => by
    simp only [Term.subst, Term.vars, List.mem_append, mem_vars_subst_iff]
    constructor
    . intro h; cases h with
      | inl hex => match hex with | Exists.intro w (And.intro hw hv) => exact Exists.intro w (And.intro (Or.inl hw) hv)
      | inr hex => match hex with | Exists.intro w (And.intro hw hv) => exact Exists.intro w (And.intro (Or.inr hw) hv)
    . intro hex; match hex with
      | Exists.intro w (And.intro (Or.inl hw) hv) => exact Or.inl (Exists.intro w (And.intro hw hv))
      | Exists.intro w (And.intro (Or.inr hw) hv) => exact Or.inr (Exists.intro w (And.intro hw hv))

/-- Soundness of `findVarPatIdx`: any `some idx` points to `.var v` in `pats`. -/
theorem findVarPatIdx_some {sig : Sig} :
    forall (pats : List (Term sig)) (k : Nat) (v : Var sig) (idx : Nat),
      findVarPatIdx pats k v = some idx ->
      k <= idx /\ Exists fun hi : idx - k < pats.length => pats[idx - k]'hi = .var v
  | [], _, _, _, h => False.elim (nomatch h)
  | .var w :: ps, k, v, idx, h => by
    unfold findVarPatIdx at h
    cases hd : decide (w = v) with
    | true =>
      have e := of_decide_eq_true hd; rw [ite_of_true e] at h; cases Option.some.inj h
      rw [e, Nat.sub_self]; exact And.intro (Nat.le_refl _) (Exists.intro (Nat.zero_lt_succ _) rfl)
    | false =>
      have hne := of_decide_eq_false hd; rw [ite_of_false hne] at h
      have hr := findVarPatIdx_some ps (k + 1) v idx h
      have hsub : idx - k = (idx - (k + 1)) + 1 := by
        cases e : idx - k with
        | zero => exact False.elim (Nat.not_lt_of_ge (Nat.le_of_sub_eq_zero e) hr.1)
        | succ m =>
          have hm : idx - (k + 1) = m := by rw [Nat.sub_succ, e]; rfl
          rw [hm]
      refine And.intro (Nat.le_trans (Nat.le_succ k) hr.1)
        (Exists.intro (by rw [hsub]; exact Nat.succ_lt_succ hr.2.1) ?_)
      simp only [hsub, List.getElem_cons_succ]; exact hr.2.2
  | .sym _ :: ps, k, v, idx, h => by
    unfold findVarPatIdx at h
    have hr := findVarPatIdx_some ps (k + 1) v idx h
    have hsub : idx - k = (idx - (k + 1)) + 1 := by
      cases e : idx - k with
      | zero => exact False.elim (Nat.not_lt_of_ge (Nat.le_of_sub_eq_zero e) hr.1)
      | succ m =>
        have hm : idx - (k + 1) = m := by rw [Nat.sub_succ, e]; rfl
        rw [hm]
    refine And.intro (Nat.le_trans (Nat.le_succ k) hr.1)
      (Exists.intro (by rw [hsub]; exact Nat.succ_lt_succ hr.2.1) ?_)
    simp only [hsub, List.getElem_cons_succ]; exact hr.2.2
  | .app _ _ :: ps, k, v, idx, h => by
    unfold findVarPatIdx at h
    have hr := findVarPatIdx_some ps (k + 1) v idx h
    have hsub : idx - k = (idx - (k + 1)) + 1 := by
      cases e : idx - k with
      | zero => exact False.elim (Nat.not_lt_of_ge (Nat.le_of_sub_eq_zero e) hr.1)
      | succ m =>
        have hm : idx - (k + 1) = m := by rw [Nat.sub_succ, e]; rfl
        rw [hm]
    refine And.intro (Nat.le_trans (Nat.le_succ k) hr.1)
      (Exists.intro (by rw [hsub]; exact Nat.succ_lt_succ hr.2.1) ?_)
    simp only [hsub, List.getElem_cons_succ]; exact hr.2.2

/-- Completeness of `findVarPatIdx`: whenever `.var v` appears in `pats`, `findVarPatIdx` returns `some idx`. -/
theorem findVarPatIdx_of_mem {sig : Sig} :
    forall (pats : List (Term sig)) (k : Nat) (v : Var sig),
      Membership.mem pats (.var v) -> Exists fun idx => findVarPatIdx pats k v = some idx
  | [], _, _, h => False.elim (List.not_mem_nil h)
  | .var w :: ps, k, v, hm => by
    unfold findVarPatIdx
    cases hd : decide (w = v) with
    | true => rw [ite_of_true (of_decide_eq_true hd)]; exact Exists.intro k rfl
    | false =>
      have hne := of_decide_eq_false hd; rw [ite_of_false hne]
      cases List.mem_cons.mp hm with
      | inl e => injection e with ew; exact False.elim (hne ew.symm)
      | inr hr => exact findVarPatIdx_of_mem ps (k + 1) v hr
  | .sym _ :: ps, k, v, hm =>
    findVarPatIdx_of_mem ps (k + 1) v (by cases List.mem_cons.mp hm with | inl e => cases e | inr hr => exact hr)
  | .app _ _ :: ps, k, v, hm =>
    findVarPatIdx_of_mem ps (k + 1) v (by cases List.mem_cons.mp hm with | inl e => cases e | inr hr => exact hr)

/-- Soundness and completeness of `findVarIdx`. -/
theorem findVarIdx_spec {sig : Sig} :
    forall (ws : List (Var sig)) (k : Nat) (v : Var sig),
      (forall idx, findVarIdx ws k v = some idx ->
        k <= idx /\ Exists fun hi : idx - k < ws.length => ws[idx - k]'hi = v) /\
      (Membership.mem ws v -> Exists fun idx => findVarIdx ws k v = some idx)
  | [], _, _ => And.intro (fun _ h => False.elim (nomatch h)) (fun h => False.elim (List.not_mem_nil h))
  | w :: ws, k, v => by
    have ih := findVarIdx_spec ws (k + 1) v
    unfold findVarIdx
    cases hd : decide (w = v) with
    | true =>
      have e := of_decide_eq_true hd; rw [ite_of_true e]
      refine And.intro (fun idx hi => by
        cases Option.some.inj hi; rw [e, Nat.sub_self]
        exact And.intro (Nat.le_refl _) (Exists.intro (Nat.zero_lt_succ _) rfl))
        (fun _ => Exists.intro k rfl)
    | false =>
      have hne := of_decide_eq_false hd; rw [ite_of_false hne]
      refine And.intro (fun idx hi => ?_) (fun hm => ih.2 (by
        cases List.mem_cons.mp hm with | inl e => exact False.elim (hne e.symm) | inr hr => exact hr))
      have hr := ih.1 idx hi
      have hsub : idx - k = (idx - (k + 1)) + 1 := by
        cases e : idx - k with
        | zero => exact False.elim (Nat.not_lt_of_ge (Nat.le_of_sub_eq_zero e) hr.1)
        | succ m =>
          have hm : idx - (k + 1) = m := by rw [Nat.sub_succ, e]; rfl
          rw [hm]
      refine And.intro (Nat.le_trans (Nat.le_succ k) hr.1)
        (Exists.intro (by rw [hsub]; exact Nat.succ_lt_succ hr.2.1) ?_)
      simp only [hsub, List.getElem_cons_succ]; exact hr.2.2

/-- If a well-typed non-variable term gains a constructor head under a data-or-var substitution,
then the term itself already has a constructor head. -/
theorem hasCtorHead_of_subst {sig : Sig} {g : Subst sig} (hg_ty : TypedSubst g)
    (hg_dv : forall v, IsData (g v) \/ g v = .var v)
    {s' : Term sig} {ty' : SType sig.SortId} (hty : HasType s' ty')
    (hnv : Not (Exists fun v => s' = .var v)) (hch : HasCtorHead (s'.subst g)) : HasCtorHead s' := by
  have heq := Term.mkApps_head_args s'
  match hch with
  | Exists.intro c (Exists.intro cargs (And.intro hc hce)) =>
    cases hhd : s'.head with
    | app a b => exact False.elim (Term.head_not_app s' a b hhd)
    | sym f =>
      have hsub_eq : s'.subst g = Term.mkApps (.sym f) (s'.args.map (Term.subst g)) := by
        conv => lhs; rw [<- heq, hhd, Term.subst_mkApps]
        simp only [Term.subst]
      have hhd_eq := congrArg Term.head (hsub_eq.symm.trans hce)
      rw [Term.head_mkApps, Term.head_mkApps] at hhd_eq
      injection hhd_eq with hfc; subst hfc
      exact Exists.intro f (Exists.intro s'.args (And.intro hc (by rw [<- hhd, heq])))
    | var w =>
      have hty_m : HasType (Term.mkApps (.var w) s'.args) ty' := by rw [<- hhd, heq]; exact hty
      match HasType.mkApps_iff.mp hty_m with
      | Exists.intro argTys (Exists.intro hlen (And.intro hw _)) =>
        cases ha : s'.args with
        | nil => rw [ha, hhd] at heq; exact False.elim (hnv (Exists.intro w heq.symm))
        | cons a0 as0 =>
          rw [ha, List.length_cons] at hlen
          have hwt : w.2 = argTys.foldr SType.arr ty' := Option.some.inj hw
          cases hg_dv w with
          | inl hd =>
            match hd.base_type with
            | Exists.intro iota hiota =>
              have hweq := HasType.unique (hg_ty w) hiota
              rw [hwt] at hweq
              cases argTys with
              | nil => cases hlen
              | cons _ _ => cases hweq
          | inr hgv =>
            have hsub_eq : s'.subst g = Term.mkApps (.var w) (s'.args.map (Term.subst g)) := by
              conv => lhs; rw [<- heq, hhd, Term.subst_mkApps]; simp only [Term.subst, hgv]
            have hhd_eq := congrArg Term.head (hsub_eq.symm.trans hce)
            rw [Term.head_mkApps, Term.head_mkApps] at hhd_eq; cases hhd_eq

/-- Applying a `B`-safe function term to trailing variables preserves `B`-safety when well-typed. -/
theorem isBSafe_mkApps_vars {sig : Sig} {R : RuleSet sig} {B : Term sig -> Prop}
    (hB : ValidBSet R B) {r : Term sig} :
    forall (ys : List (Var sig)) (ty : SType sig.SortId),
      IsBSafe B r -> HasType (Term.mkApps r (ys.map Term.var)) ty ->
      IsBSafe B (Term.mkApps r (ys.map Term.var)) := by
  intro ys
  refine list_reverse_rec (P := fun xs => forall ty : SType sig.SortId,
      IsBSafe B r -> HasType (Term.mkApps r (xs.map Term.var)) ty ->
      IsBSafe B (Term.mkApps r (xs.map Term.var))) ?_ ?_ ys
  . intro _ hr _; exact hr
  . intro xs y ih ty hr hty
    simp only [List.map_append, List.map_cons, List.map_nil, Term.mkApps_concat] at hty |-
    match HasType.app_inv hty with
    | Exists.intro a (And.intro hu _) =>
      have hsU := ih (.arr a ty) hr hu
      intro t hsub hch
      cases hsub with
      | inl e =>
        subst e
        match hch with
        | Exists.intro c (Exists.intro cargs (And.intro hc hce)) =>
          have hhd_eq : (Term.mkApps r (xs.map Term.var)).head = .sym c := by
            have hh := congrArg Term.head hce
            rw [Term.head_mkApps] at hh; exact hh
          have huch : HasCtorHead (Term.mkApps r (xs.map Term.var)) :=
            Exists.intro c (Exists.intro (Term.mkApps r (xs.map Term.var)).args
              (And.intro hc (by rw [<- hhd_eq, Term.mkApps_head_args])))
          have hmB := hsU _ (Or.inl rfl) huch
          match (hB.is_data _ hmB).base_type with
          | Exists.intro iota hiota => exact False.elim (HasType.not_app_of_base hiota hty)
      | inr hs =>
        cases hs with
        | inl hs1 => exact hsU t (Or.inr hs1) hch
        | inr hs2 =>
          cases hs2 with
          | inl e =>
            subst e
            match hch with
            | Exists.intro _ (Exists.intro _ (And.intro _ hce)) =>
              have hh := congrArg Term.head hce; rw [Term.head_mkApps] at hh; cases hh
          | inr hs3 => exact False.elim hs3

/-- `B`-safety and typing of `rhsBody.subst (substOfPairs bs)` in `ruleMatches`. -/
theorem bSafe_rhsBody_subst {sig : Sig} {A : FinATRS sig} {B : List (Term sig)}
    (hR : ValidConsFreeATRS A.toRuleSet) (hB : ValidBSet A.toRuleSet (fun t => Membership.mem B t))
    {rl : Rule sig} (hrl : Membership.mem A.rules rl) {f : sig.Sym} (hhd : rl.lhs.head = .sym f)
    {args : List Nat} (hlen_ar : args.length = (sig.symType f).argTypes.length)
    (hargs_ok : forall i (hi : i < (sig.symType f).argTypes.length),
      args[i]'(by rw [hlen_ar]; exact hi) < semCard B ((sig.symType f).argTypes[i]'hi))
    (hle : rl.lhs.args.length <= args.length)
    {bs : List (Prod (Var sig) (Term sig))}
    (hbs : Membership.mem (enumMatchBindings B rl.lhs.args (args.take rl.lhs.args.length)) bs) :
    let pats := rl.lhs.args
    let freshVs := freshVars rl ((sig.symType f).argTypes.drop pats.length)
    let rhsBody := Term.mkApps rl.rhs (freshVs.map Term.var)
    let g := substOfPairs bs
    HasType (rhsBody.subst g) (.base (sig.symType f).targetSort) /\
    IsBSafe (fun u => Membership.mem B u) (rhsBody.subst g) /\
    (forall v, Membership.mem (rhsBody.subst g).vars v -> mkEta pats freshVs args v < semCard B v.2) := by
  intro pats freshVs rhsBody g
  have hrl_cf := hR rl hrl
  have hval := hrl_cf.1
  have hctor := hrl_cf.2.1
  have hll := hrl_cf.2.2.1
  have hcf := hrl_cf.2.2.2
  match hctor with
  | Exists.intro f0 (Exists.intro pats0 (And.intro _ (And.intro hlhs_eq hpat0))) =>
    have hf0 : f = f0 := by
      have hh := congrArg Term.head hlhs_eq
      rw [hhd, Term.head_mkApps] at hh; cases hh; rfl
    subst hf0
    have hpats_eq : pats = pats0 := by
      dsimp only [pats]; rw [hlhs_eq, Term.args_mkApps]; simp [Term.args]
    have hpat : forall p, Membership.mem pats p -> IsPattern p := fun p hp =>
      hpat0 p (by rw [<- hpats_eq]; exact hp)
    have hnd_pats : NoDup (pats.map Term.vars).flatten := by
      have hll0 : NoDup rl.lhs.vars := hll
      rw [hlhs_eq, Term.vars_mkApps, Term.vars, List.nil_append, <- hpats_eq] at hll0
      exact hll0
    have hsnd := enumMatchBindings_sound hB.is_data hB.subterm_closed pats (args.take pats.length) hpat hnd_pats bs hbs
    have hg_ty : TypedSubst g := typedSubst_substOfPairs (fun q hq => (hsnd.2.2.1 q hq).2.2)
    have hg_dv : forall v, IsData (g v) \/ g v = .var v := by
      intro v
      cases hm : memBool v (bs.map Prod.fst) with
      | true =>
        have hmem := (memBool_eq_true_iff v (bs.map Prod.fst)).mp hm
        match List.mem_map.mp hmem with
        | Exists.intro q (And.intro hqb hq1) =>
          have hqeq : g v = q.2 :=
            substOfPairs_mem hsnd.1 (by cases q; dsimp at hq1; rw [<- hq1]; exact hqb)
          rw [hqeq]; exact Or.inl (hsnd.2.2.1 q hqb).2.1
      | false =>
        have hnot : Not (Membership.mem (bs.map Prod.fst) v) := fun h => by
          have ht := (memBool_eq_true_iff v (bs.map Prod.fst)).mpr h; rw [hm] at ht; cases ht
        exact Or.inr (substOfPairs_not_mem hnot)
    match hval.1 with
    | Exists.intro ty0 (And.intro hlhs_ty hrhs_ty) =>
      have hlhs_ty_m : HasType (Term.mkApps (.sym f) pats) ty0 := by
        rw [<- hpats_eq] at hlhs_eq; rw [<- hlhs_eq]; exact hlhs_ty
      match HasType.mkApps_iff.mp hlhs_ty_m with
      | Exists.intro argTys (Exists.intro hlen_aT (And.intro hfsym hargTys)) =>
        have hf_eq : sig.symType f = argTys.foldr SType.arr ty0 := Option.some.inj hfsym
        have hdrop_eq : (sig.symType f).argTypes.drop pats.length = ty0.argTypes := by
          rw [hf_eq, SType.argTypes_foldr_arr, <- hlen_aT, List.drop_left]
        have htar_eq : (sig.symType f).targetSort = ty0.targetSort := by
          rw [hf_eq, SType.targetSort_foldr_arr]
        have hrhs_ty' : HasType rl.rhs (((sig.symType f).argTypes.drop pats.length).foldr SType.arr
            (.base (sig.symType f).targetSort)) := by
          rw [hdrop_eq, htar_eq, SType.foldr_arr_base, SType.mkArr_argTypes_targetSort]
          exact hrhs_ty
        have hfresh_len : (freshVs.map Prod.snd).length = (freshVs.map Term.var).length := by simp
        have hfresh_tys : freshVs.map Prod.snd = (sig.symType f).argTypes.drop pats.length := by
          refine List.ext_getElem (by simp [freshVs, freshVars, mkVars_length]) (fun i hi1 hi2 => ?_)
          have hi : i < freshVs.length := by simp at hi1; exact hi1
          rw [List.getElem_map]
          exact congrArg Prod.snd (getElem_mkVars (Nat.max (maxVarId rl.lhs) (maxVarId rl.rhs) + 1)
            ((sig.symType f).argTypes.drop pats.length) i (by rw [mkVars_length]; exact hi2))
        have hrhsBody_ty : HasType rhsBody (.base (sig.symType f).targetSort) := by
          dsimp only [rhsBody]
          refine hasType_mkApps_of_foldr (tys := freshVs.map Prod.snd) (by rw [hfresh_tys]; exact hrhs_ty')
            hfresh_len (fun i hi => by
              have hvi : i < freshVs.length := by simp at hi; exact hi
              simp only [List.getElem_map]; rfl)
        have hbody_sub_ty : HasType (rhsBody.subst g) (.base (sig.symType f).targetSort) :=
          HasType.subst hg_ty hrhsBody_ty
        have hfresh_fix : (freshVs.map Term.var).map (Term.subst g) = freshVs.map Term.var := by
          refine List.ext_getElem (by simp) (fun i hi1 hi2 => ?_)
          have hi : i < freshVs.length := by simp at hi1; exact hi1
          simp only [List.getElem_map, Term.subst]
          refine substOfPairs_not_mem (fun hm => ?_)
          have hv_pat := (hsnd.2.1 _ hm).1
          have hv_lhs : Membership.mem rl.lhs.vars (freshVs[i]'hi) := by
            rw [hlhs_eq, Term.vars_mkApps, Term.vars, List.nil_append, <- hpats_eq]; exact hv_pat
          exact freshVars_not_mem_lhs (List.getElem_mem hi) hv_lhs
        have hbody_sub_eq : rhsBody.subst g = Term.mkApps (rl.rhs.subst g) (freshVs.map Term.var) := by
          dsimp only [rhsBody]; rw [Term.subst_mkApps, hfresh_fix]
        have hrhs_g_safe : IsBSafe (fun u => Membership.mem B u) (rl.rhs.subst g) := by
          intro t hsub hch
          cases subterm_subst_cases hsub with
          | inl hex =>
            match hex with
            | Exists.intro w (And.intro _ hsub_gw) =>
              cases hm : memBool w (bs.map Prod.fst) with
              | true =>
                match List.mem_map.mp ((memBool_eq_true_iff w (bs.map Prod.fst)).mp hm) with
                | Exists.intro q (And.intro hqb hq1) =>
                  have hgw : g w = q.2 := substOfPairs_mem hsnd.1 (by cases q; dsimp at hq1; rw [<- hq1]; exact hqb)
                  rw [hgw] at hsub_gw
                  exact hB.subterm_closed q.2 t (hsnd.2.2.1 q hqb).1 hsub_gw
              | false =>
                have hnot : Not (Membership.mem (bs.map Prod.fst) w) := fun h => by
                  have ht := (memBool_eq_true_iff w (bs.map Prod.fst)).mpr h; rw [hm] at ht; cases ht
                dsimp only [g] at hsub_gw
                rw [substOfPairs_not_mem hnot] at hsub_gw
                have heq_t : t = .var w := by
                  cases hsub_gw with | inl e => exact e.symm | inr h => exact False.elim h
                rw [heq_t] at hch
                match hch with
                | Exists.intro _ (Exists.intro _ (And.intro _ hce)) =>
                  have hh := congrArg Term.head hce; rw [Term.head_mkApps] at hh; cases hh
          | inr hex =>
            match hex with
            | Exists.intro s' (And.intro hs'_sub (And.intro hs'_nv hs'_eq)) =>
              match wellTyped_of_subterm hrhs_ty hs'_sub with
              | Exists.intro ty' hty' =>
                have hs'_ch : HasCtorHead s' :=
                  hasCtorHead_of_subst hg_ty hg_dv hty' hs'_nv (by rw [<- hs'_eq]; exact hch)
                cases hcf s' hs'_sub hs'_ch with
                | inl hd_s' =>
                  rw [Term.subst_of_ground hd_s'.2 g] at hs'_eq
                  rw [hs'_eq]; exact hB.rhs_data rl hrl s' hs'_sub hd_s'
                | inr hstrict =>
                  have hstrict0 : StrictSubterm (Term.mkApps (.sym f) pats) s' := by
                    rw [hpats_eq, <- hlhs_eq]; exact hstrict
                  cases strictSubterm_mkApps_iff.mp hstrict0 with
                  | inl hsym => exact False.elim hsym
                  | inr hexp =>
                    match hexp with
                    | Exists.intro p (And.intro hp_m hp_sub) =>
                      match List.getElem_of_mem hp_m with
                      | Exists.intro j (Exists.intro hj hj_eq) =>
                        have hnvp : Not (Exists fun v => pats[j]'hj = .var v) := by
                          intro hvar
                          match hvar with
                          | Exists.intro w ew =>
                            rw [<- hj_eq, ew] at hp_sub
                            have es : s' = .var w := by
                              cases hp_sub with | inl e => exact e.symm | inr h => exact False.elim h
                            exact hs'_nv (Exists.intro w es)
                        have hpj_pat := hpat (pats[j]'hj) (List.getElem_mem hj)
                        cases hpj_pat.inv with
                        | inl hv => exact False.elim (hnvp hv)
                        | inr hex_c =>
                          match hex_c with
                          | Exists.intro _ (Exists.intro _ (Exists.intro iota
                              (And.intro _ (And.intro _ (And.intro hty_p _))))) =>
                            have hjA : j < (args.take pats.length).length := by
                              rw [List.length_take_of_le hle]; exact hj
                            have hmemB := (hsnd.2.2.2.1 j hj hjA iota hnvp hty_p).2.1
                            rw [hj_eq] at hmemB
                            have hsub_t : Subterm (p.subst g) t := by
                              rw [hs'_eq]; exact Subterm.subst g hp_sub
                            exact hB.subterm_closed (p.subst g) t hmemB hsub_t
        have hbody_safe : IsBSafe (fun u => Membership.mem B u) (rhsBody.subst g) := by
          rw [hbody_sub_eq]
          exact isBSafe_mkApps_vars hB freshVs (.base (sig.symType f).targetSort) hrhs_g_safe
            (by rw [<- hbody_sub_eq]; exact hbody_sub_ty)
        refine And.intro hbody_sub_ty (And.intro hbody_safe (fun v hv => ?_))
        rw [hbody_sub_eq, Term.vars_mkApps] at hv
        cases List.mem_append.mp hv with
        | inl hvr =>
          match mem_vars_subst_iff.mp hvr with
          | Exists.intro w (And.intro hw hvw) =>
            cases hm : memBool w (bs.map Prod.fst) with
            | true =>
              match List.mem_map.mp ((memBool_eq_true_iff w (bs.map Prod.fst)).mp hm) with
              | Exists.intro q (And.intro hqb hq1) =>
                have hgw : g w = q.2 := substOfPairs_mem hsnd.1 (by cases q; dsimp at hq1; rw [<- hq1]; exact hqb)
                rw [hgw, (hsnd.2.2.1 q hqb).2.1.2] at hvw
                exact False.elim (List.not_mem_nil hvw)
            | false =>
              have hnot : Not (Membership.mem (bs.map Prod.fst) w) := fun h => by
                have ht := (memBool_eq_true_iff w (bs.map Prod.fst)).mpr h; rw [hm] at ht; cases ht
              dsimp only [g] at hvw
              rw [substOfPairs_not_mem hnot] at hvw
              have hv_eq : v = w := by
                cases List.mem_cons.mp hvw with | inl e => exact e | inr hn => exact False.elim (List.not_mem_nil hn)
              subst hv_eq
              have hv_lhs : Membership.mem (pats.map Term.vars).flatten v := by
                have hl := hval.2 v hw
                rw [hlhs_eq, Term.vars_mkApps, Term.vars, List.nil_append, <- hpats_eq] at hl; exact hl
              have hv_in_pats : Membership.mem pats (.var v) := by
                match List.mem_flatten.mp hv_lhs with
                | Exists.intro vs (And.intro hvs hvv) =>
                  match List.mem_map.mp hvs with
                  | Exists.intro p (And.intro hp hpeq) =>
                    rw [<- hpeq] at hvv
                    match List.getElem_of_mem hp with
                    | Exists.intro j (Exists.intro hj hj_eq) =>
                      cases hpv : pats[j]'hj with
                      | var u =>
                        have hvu : u = v := by
                          rw [<- hj_eq, hpv] at hvv
                          cases List.mem_cons.mp hvv with
                          | inl e => exact e.symm | inr hn => exact False.elim (List.not_mem_nil hn)
                        subst hvu; rw [<- hpv]; exact List.getElem_mem hj
                      | sym _ =>
                        have hnvc : Not (Exists fun x => pats[j]'hj = .var x) := fun hex => by
                          match hex with | Exists.intro _ e => rw [hpv] at e; cases e
                        exact False.elim (hnot (hsnd.2.2.2.2 j hj hnvc v (by rw [hj_eq]; exact hvv)))
                      | app _ _ =>
                        have hnvc : Not (Exists fun x => pats[j]'hj = .var x) := fun hex => by
                          match hex with | Exists.intro _ e => rw [hpv] at e; cases e
                        exact False.elim (hnot (hsnd.2.2.2.2 j hj hnvc v (by rw [hj_eq]; exact hvv)))
              match findVarPatIdx_of_mem pats 0 v hv_in_pats with
              | Exists.intro idx hidx =>
                have hsp := findVarPatIdx_some pats 0 v idx hidx
                rw [Nat.sub_zero] at hsp
                have hi_ar : idx < (sig.symType f).argTypes.length :=
                  Nat.lt_of_lt_of_le hsp.2.1 (by rw [<- hlen_ar]; exact hle)
                have hty_p := hargTys idx hsp.2.1
                rw [hsp.2.2] at hty_p
                have hv_ty : v.2 = (sig.symType f).argTypes[idx]'hi_ar := by
                  have h1 : v.2 = argTys[idx]'(by rw [hlen_aT]; exact hsp.2.1) := Option.some.inj hty_p
                  have h2 : (sig.symType f).argTypes[idx]'hi_ar = argTys[idx]'(by rw [hlen_aT]; exact hsp.2.1) := by
                    simp only [hf_eq, SType.argTypes_foldr_arr]
                    rw [List.getElem_append_left (by rw [hlen_aT]; exact hsp.2.1)]
                  exact h1.trans h2.symm
                dsimp only [mkEta]; rw [hidx]; dsimp only
                have hgd : args.getD idx 0 = args[idx]'(by rw [hlen_ar]; exact hi_ar) := by
                  simp [List.getD, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hsp.2.1 hle)]
                rw [hgd, hv_ty]; exact hargs_ok idx hi_ar
        | inr hvf =>
          have hv_fresh : Membership.mem freshVs v := by
            match List.mem_flatten.mp hvf with
            | Exists.intro l (And.intro hl hvl) =>
              match List.mem_map.mp hl with
              | Exists.intro t (And.intro ht hte) =>
                subst hte
                match List.mem_map.mp ht with
                | Exists.intro x (And.intro hx hxe) =>
                  subst hxe
                  cases List.mem_cons.mp hvl with
                  | inl e => subst e; exact hx
                  | inr hn => exact False.elim (List.not_mem_nil hn)
          have hnot_pat : findVarPatIdx pats 0 v = none := by
            cases hp0 : findVarPatIdx pats 0 v with
            | none => rfl
            | some idx =>
              have hsp := findVarPatIdx_some pats 0 v idx hp0
              rw [Nat.sub_zero] at hsp
              have hm_lhs : Membership.mem rl.lhs.vars v := by
                rw [hlhs_eq, Term.vars_mkApps, Term.vars, List.nil_append, <- hpats_eq]
                have hel : Membership.mem (pats.map Term.vars) (Term.var v).vars :=
                  List.mem_map.mpr (Exists.intro (Term.var v)
                    (And.intro (by rw [<- hsp.2.2]; exact List.getElem_mem hsp.2.1) rfl))
                exact List.mem_flatten.mpr (Exists.intro [v] (And.intro hel (List.mem_cons_self ..)))
              exact False.elim (freshVars_not_mem_lhs hv_fresh hm_lhs)
          match (findVarIdx_spec freshVs 0 v).2 hv_fresh with
          | Exists.intro idx hidx =>
            have hsi := (findVarIdx_spec freshVs 0 v).1 idx hidx
            rw [Nat.sub_zero] at hsi
            have hlen_f : freshVs.length = (sig.symType f).argTypes.length - pats.length := by
              dsimp only [freshVs, freshVars]; rw [mkVars_length, List.length_drop]
            have hi_f : idx < freshVs.length := hsi.2.1
            have hsi_eq : freshVs[idx]'hi_f = v := hsi.2.2
            have hi_drop : idx < ((sig.symType f).argTypes.drop pats.length).length := by
              rw [List.length_drop, <- hlen_f]; exact hi_f
            have hi_ar : pats.length + idx < (sig.symType f).argTypes.length := by
              rw [hlen_f] at hi_f; exact Nat.add_lt_of_lt_sub' hi_f
            have hv_ty : v.2 = (sig.symType f).argTypes[pats.length + idx]'hi_ar := by
              have hget := congrArg Prod.snd (getElem_mkVars (Nat.max (maxVarId rl.lhs) (maxVarId rl.rhs) + 1)
                ((sig.symType f).argTypes.drop pats.length) idx (by rw [mkVars_length]; exact hi_drop))
              have hget' : (freshVs[idx]'hi_f).2 =
                  ((sig.symType f).argTypes.drop pats.length)[idx]'hi_drop := hget
              rw [hsi_eq, List.getElem_drop] at hget'; exact hget'
            dsimp only [mkEta]; rw [hnot_pat, hidx]; dsimp only
            have hgd : args.getD (pats.length + idx) 0 =
                args[pats.length + idx]'(by rw [hlen_ar]; exact hi_ar) := by
              simp [List.getD, List.getElem?_eq_getElem (by rw [hlen_ar]; exact hi_ar)]
            rw [hgd, hv_ty]; exact hargs_ok (pats.length + idx) hi_ar

/-- For `I = algFixpoint A B syms`, every step `j >= I` agrees with `I` on `allStmts B syms`. -/
theorem confAt_ge_algFixpoint {sig : Sig} (A : FinATRS sig) (B : List (Term sig)) (syms : List sig.Sym)
    (hsym : forall f : sig.Sym, Membership.mem syms f)
    (hR : ValidConsFreeATRS A.toRuleSet) (hB : ValidBSet A.toRuleSet (fun t => Membership.mem B t)) :
    forall (j : Nat) (k : Prod sig.Sym (Prod (List Nat) (Term sig))),
      algFixpoint A B syms <= j -> Membership.mem (allStmts B syms) k ->
      confAt A B j k.1 k.2.1 k.2.2 = confAt A B (algFixpoint A B syms) k.1 k.2.1 k.2.2 := by
  let I := algFixpoint A B syms
  have hspec := algFixpoint_spec A B syms
  have hdelta : forall d : Nat, forall k, Membership.mem (allStmts B syms) k ->
      confAt A B (I + d) k.1 k.2.1 k.2.2 = confAt A B I k.1 k.2.1 k.2.2 := by
    intro d
    induction d with
    | zero => intro _ _; rfl
    | succ d' ih =>
      intro k hk
      have hagree : forall f (args : List Nat) u, sig.isCtor f = false ->
          (hlen : args.length = (sig.symType f).argTypes.length) ->
          (forall i (hi : i < (sig.symType f).argTypes.length),
            args[i]'(by rw [hlen]; exact hi) < semCard B ((sig.symType f).argTypes[i]'hi)) ->
          Membership.mem (baseBucket B (sig.symType f).targetSort) u ->
          confAt A B (I + d') f args u = confAt A B I f args u := by
        intro f args u hnc hlen hok hu
        exact ih (f, (args, u)) ((mem_allStmts_iff B syms (f, (args, u))).mpr
          (And.intro (hsym f) (And.intro hnc (And.intro (Exists.intro hlen hok) hu))))
      have hm := (mem_allStmts_iff B syms k).mp hk
      match hm.2.2.1 with
      | Exists.intro hlen_k hok_k =>
        have hstep_eq : stepConf A B (confAt A B (I + d')) k.1 k.2.1 k.2.2 =
            stepConf A B (confAt A B I) k.1 k.2.1 k.2.2 := by
          unfold stepConf
          rw [ih k hk]
          congr 1
          have hany : forall (l : List (Rule sig)),
              (forall rl, Membership.mem l rl -> Membership.mem A.rules rl) ->
              l.any (fun rl => ruleMatches B (confAt A B (I + d')) k.1 rl k.2.1 k.2.2) =
                l.any (fun rl => ruleMatches B (confAt A B I) k.1 rl k.2.1 k.2.2) := by
            intro l hl
            induction l with
            | nil => rfl
            | cons rl rls ihl =>
              simp only [List.any_cons]
              have hrl_in := hl rl (List.mem_cons_self ..)
              rw [ihl (fun r hr => hl r (List.mem_cons_of_mem rl hr))]
              congr 1
              unfold ruleMatches
              cases hhd_d : decide (rl.lhs.head = .sym k.1) with
              | false =>
                have hne := of_decide_eq_false hhd_d
                rw [ite_of_false hne, ite_of_false hne]
              | true =>
                have hhd := of_decide_eq_true hhd_d
                rw [ite_of_true hhd, ite_of_true hhd]
                cases hle_d : decide (rl.lhs.args.length <= k.2.1.length) with
                | false =>
                  have hne := of_decide_eq_false hle_d
                  rw [ite_of_false hne, ite_of_false hne]
                | true =>
                  have hle := of_decide_eq_true hle_d
                  rw [ite_of_true hle, ite_of_true hle]
                  have hany_bs : forall (bss : List (List (Prod (Var sig) (Term sig)))),
                      (forall bs, Membership.mem bss bs ->
                        Membership.mem (enumMatchBindings B rl.lhs.args (k.2.1.take rl.lhs.args.length)) bs) ->
                      let fvs := freshVars rl ((sig.symType k.1).argTypes.drop rl.lhs.args.length)
                      bss.any (fun bs => semMemBool B (sig.symType k.1).targetSort
                        (nfVal B (confAt A B (I + d'))
                          (mkEta rl.lhs.args fvs k.2.1)
                          ((Term.mkApps rl.rhs (fvs.map Term.var)).subst (substOfPairs bs)))
                        k.2.2) =
                      bss.any (fun bs => semMemBool B (sig.symType k.1).targetSort
                        (nfVal B (confAt A B I)
                          (mkEta rl.lhs.args fvs k.2.1)
                          ((Term.mkApps rl.rhs (fvs.map Term.var)).subst (substOfPairs bs)))
                        k.2.2) := by
                    intro bss hbss
                    induction bss with
                    | nil => rfl
                    | cons bs brs ihb =>
                      simp only [List.any_cons]
                      have hbs_ok := bSafe_rhsBody_subst hR hB hrl_in hhd hlen_k hok_k hle
                        (hbss bs (List.mem_cons_self ..))
                      have hnf := nfVal_congr_conf B
                        (mkEta rl.lhs.args (freshVars rl ((sig.symType k.1).argTypes.drop rl.lhs.args.length)) k.2.1)
                        hagree _ _ (.base (sig.symType k.1).targetSort) (Nat.le_refl _)
                        hbs_ok.1 hbs_ok.2.1 hbs_ok.2.2
                      rw [hnf, ihb (fun b hb => hbss b (List.mem_cons_of_mem bs hb))]
                  exact hany_bs _ (fun _ h => h)
          exact hany A.rules (fun _ h => h)
        change confAt A B (I + d' + 1) k.1 k.2.1 k.2.2 = confAt A B I k.1 k.2.1 k.2.2
        have h1 : confAt A B (I + d' + 1) k.1 k.2.1 k.2.2 = stepConf A B (confAt A B (I + d')) k.1 k.2.1 k.2.2 := rfl
        have h2 : confAt A B (I + 1) k.1 k.2.1 k.2.2 = stepConf A B (confAt A B I) k.1 k.2.1 k.2.2 := rfl
        rw [h1, hstep_eq, <- h2]; exact hspec.2 k hk
  intro j k hle hk
  have hd : I + (j - I) = j := Nat.add_sub_cancel' hle
  rw [<- hd]; exact hdelta (j - I) k hk

end PNP.KopS17



