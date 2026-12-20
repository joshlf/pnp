/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClementePSW15KrivineEncodingTheorem

/-!
# Krivine Machine Backward Reachability and Complexity Bounds

This module establishes forward and backward simulation between a Krivine
machine `M : KM Gamma Q` (`KMStep`, `KMPreStar`) and its flat alternating
order-2 tree pushdown system `krivToAOTPS M` (Section 4.3 of Clemente, Parys,
Salvati, and Walukiewicz 2015), together with the resulting `(l - 1)`-EXPTIME
and alternating `l`-EXPTIME upper bounds and verified witness instances.

## Main Definitions and Theorems

1. **Simulation and Backward Reachability (`target'`, `kriv_step_fwd_*`,
   `kriv_step_bwd`, `kriv_wait_step_bwd`, `kriv_preStar_iff`,
   `kriv_preStar_ctrl_iff`)**: one-step correspondence for `var`, `app`,
   `fix`, and `lam`, two-step `(const1 -> wait -> const2)` branching
   inversion via depth-indexed `IndPreStarN`, and full iff preservation
   between `PreStar (krivToAOTPS M)` and `KMPreStar M`.
2. **Control Automaton and Complexity (`krivCtrlAut`, `kriv_l_exptime_thm3`,
   `kriv_nondet_l_minus_1_exptime_thm4`, `kriv_aotps_pure_to_kamStepStar`)**:
   alternating `l`-EXPTIME control-state reachability via saturation, tightened
   `(l - 1)`-EXPTIME reachability for non-deterministic Krivine machines of
   order `l >= 2`, and the pure-lambda bridge to Krivine (2007) machine runs.
3. **Verified Witnesses**: an alternating rank-2 `const` witness exercising
   two-branch `const1 -> wait -> const2Look` and a non-deterministic order-2
   (`l = 2`) beta-reduction witness instantiating
   `kriv_nondet_l_minus_1_exptime_thm4`.
-/

set_option autoImplicit false

namespace PNP.ClementePSW15

open PNP.Baudru21 PNP.SaitoHirokawa24TermsAndSemLabCore PNP.Krivine07MachineStateCore

local instance instFinAlphaFinKriv (n : Nat) : FinAlpha (Fin n) :=
  { univ := finPosList n, mem_univ := mem_finPosList, nodup_univ := nodup_finPosList n }

local instance instFinAlphaSumKriv {alpha beta : Type} [FinAlpha alpha] [FinAlpha beta] :
    FinAlpha (Sum alpha beta) where
  univ := (FinAlpha.univ : List alpha).map Sum.inl ++ (FinAlpha.univ : List beta).map Sum.inr
  mem_univ x := by cases x with
    | inl a => exact List.mem_append_left _ (List.mem_map.mpr (Exists.intro a (And.intro (FinAlpha.mem_univ a) rfl)))
    | inr b => exact List.mem_append_right _ (List.mem_map.mpr (Exists.intro b (And.intro (FinAlpha.mem_univ b) rfl)))
  nodup_univ := by
    refine List.nodup_append.mpr (And.intro (nodup_map_of_inj (fun _ _ h => Sum.inl.inj h) FinAlpha.nodup_univ)
      (And.intro (nodup_map_of_inj (fun _ _ h => Sum.inr.inj h) FinAlpha.nodup_univ) ?_))
    intro x hx y hy hxy; match List.mem_map.mp hx, List.mem_map.mp hy with
    | Exists.intro _ (And.intro _ ha), Exists.intro _ (And.intro _ hb) => subst ha; subst hb; cases hxy

/-! ## Section 1: Encoding Properties, Substitution Helpers, and Step Simulation -/

/-- Target predicate lifted from Krivine machine states to AOTPS configurations:
    either the global acceptance state `.acc` has been reached, or the encoded
    well-formed Krivine state satisfies `target`. -/
def target' {Gamma Q : Type} [FinAlpha Gamma] (M : KM Gamma Q) (target : AnnotatedKAMState M.prog Q -> Prop)
    (c' : AOTPSConfig (krivOrdSym M.prog) (KCtrl Q M.ata.trans.length (kmMaxRank M))) : Prop :=
  c'.1 = .acc \/ Exists (fun d : AnnotatedKAMState M.prog Q => d.WellFormed /\ c' = encKCfg M d /\ target d)

private theorem genPreStar_mono_tg {Cfg : Type} {step : Cfg -> List Cfg -> Prop}
    {t1 t2 : Cfg -> Prop} (hsub : forall x, t1 x -> t2 x) {c : Cfg} (h : GenPreStar step t1 c) :
    GenPreStar step t2 c := by
  rw [genPreStar_iff_ind] at h |-
  induction h with | base hx => exact GenIndPreStar.base (hsub _ hx) | step hs _ ih => exact GenIndPreStar.step hs ih

private theorem aotps_preStar_mono {Sigma P : Type} {sys : AOTPS Sigma P}
    {t1 t2 : AOTPSConfig sys.sym P -> Prop} (hsub : forall x, t1 x -> t2 x)
    {c : AOTPSConfig sys.sym P} (h : PreStar sys t1 c) : PreStar sys t2 c := by
  rw [preStar_iff_indPreStar] at h |-
  induction h with | base hx => exact IndPreStar.base (hsub _ hx) | step hs _ ih => exact IndPreStar.step hs ih

private def krivDefaultTree {Gamma : Type} (P : KProg Gamma) : GTree (krivOrdSym P) :=
  GTree.mkApp (krivOrdSym P) (.bot { val := 0, isLt := P.level_pos }) [] rfl

private theorem kclosureValid_mk_inv {Gamma : Type} {P : KProg Gamma} {ty : KTy}
    {v : Fin P.numNodes} {env : List (KClosure P)} (hv : KClosure.Valid P ty (.mk v env)) :
    (P.nodes v).ty = ty /\ KEnvValid P (freeVarsList P v) env := hv

private def krivEnvTree {Gamma : Type} (P : KProg Gamma) (v : Fin P.numNodes) (env : List (KClosure P))
    (j : Fin P.numVars) : GTree (krivOrdSym P) :=
  match lookupKEnv (freeVarsList P v) env j with | some cl => encKClosure P cl | none => encBotTree P j

private theorem krivEnvTree_order {Gamma : Type} (P : KProg Gamma) (v : Fin P.numNodes)
    (env : List (KClosure P)) (henv : KEnvValid P (freeVarsList P v) env) (j : Fin P.numVars) :
    (krivEnvTree P v env j).order = KTy.ord P.levelBound (P.varTy j) := by
  dsimp only [krivEnvTree]; cases hlu : lookupKEnv (freeVarsList P v) env j with
  | none => exact encBotTree_order P j
  | some _ => exact encKClosure_order P (henv.lookup_valid hlu) (P.var_level_lt j)

private theorem encEnvChildren_eq_map_krivEnvTree {Gamma : Type} (P : KProg Gamma)
    (v : Fin P.numNodes) (env : List (KClosure P)) :
    encEnvChildren P v (env.map (encKClosure P)) = (finPosList P.numVars).map (krivEnvTree P v env) := by
  unfold encEnvChildren; refine List.map_congr_left (fun j _ => ?_)
  dsimp only [krivEnvTree]; rw [lookupKEnv_map_eq (encKClosure P) (freeVarsList P v) env j]
  cases lookupKEnv (freeVarsList P v) env j <;> rfl

private theorem map_finPosList_inj {alpha : Type} (n : Nat) (f g : Fin n -> alpha)
    (heq : (finPosList n).map f = (finPosList n).map g) (j : Fin n) : f j = g j := by
  rw [finPosList_split n j, List.append_assoc] at heq; repeat rw [List.map_append] at heq
  have hlen : ((finLeft n j).map f).length = ((finLeft n j).map g).length := by rw [List.length_map, List.length_map]
  have hrest := (List.append_inj heq hlen).2
  simp only [List.map_cons, List.map_nil, List.singleton_append] at hrest; exact (List.cons.inj hrest).1

private def krivSubst {Gamma : Type} (P : KProg Gamma) (fx fz : Fin P.numVars -> GTree (krivOrdSym P))
    (fy : Nat -> GTree (krivOrdSym P)) : Subst (KSym P) OVar := fun ov =>
  if _ : ov.name % 4 = 0 then
    if h : ov.name / 4 < P.numVars then (fx { val := ov.name / 4, isLt := h }).term else Term.var ov
  else if _ : ov.name % 4 = 1 then
    if h : ov.name / 4 < P.numVars then (fz { val := ov.name / 4, isLt := h }).term else Term.var ov
  else if _ : ov.name % 4 = 2 then (fy (ov.name / 4)).term else Term.var ov

private theorem krivSubst_xVar {Gamma : Type} (P : KProg Gamma) (fx fz : Fin P.numVars -> GTree (krivOrdSym P))
    (fy : Nat -> GTree (krivOrdSym P)) (j : Fin P.numVars) : krivSubst P fx fz fy (xVar P j) = (fx j).term := by
  dsimp only [krivSubst, xVar]; have hdiv : (4 * j.1) / 4 = j.1 := Nat.mul_div_right j.1 (by decide : 0 < 4)
  rw [dite_eq_left_of_eq_true (eq_true (Nat.mul_mod_right ..)),
      dite_eq_left_of_eq_true (eq_true (by rw [hdiv]; exact j.isLt))]
  exact congrArg (fun k : Fin P.numVars => (fx k).term) (Fin.ext hdiv)

private theorem krivSubst_zVar {Gamma : Type} (P : KProg Gamma)
    (fx fz : Fin P.numVars -> GTree (krivOrdSym P)) (fy : Nat -> GTree (krivOrdSym P))
    (j : Fin P.numVars) : krivSubst P fx fz fy (zVar P j) = (fz j).term := by
  dsimp only [krivSubst, zVar]
  have hmod0 : Not ((4 * j.1 + 1) % 4 = 0) := fun h => by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_right] at h; cases h
  have hmod1 : (4 * j.1 + 1) % 4 = 1 := by rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_right]
  have hdiv : (4 * j.1 + 1) / 4 = j.1 := by rw [Nat.add_comm, Nat.add_mul_div_left 1 j.1 (by decide : 0 < 4)]; simp
  rw [dite_eq_right_of_eq_false (eq_false hmod0), dite_eq_left_of_eq_true (eq_true hmod1),
      dite_eq_left_of_eq_true (eq_true (by rw [hdiv]; exact j.isLt))]
  exact congrArg (fun k : Fin P.numVars => (fz k).term) (Fin.ext hdiv)

private theorem krivSubst_yVar {Gamma : Type} (P : KProg Gamma)
    (fx fz : Fin P.numVars -> GTree (krivOrdSym P)) (fy : Nat -> GTree (krivOrdSym P))
    (l r : Nat) (ty : KTy) : krivSubst P fx fz fy (yVar l r ty) = (fy r).term := by
  dsimp only [krivSubst, yVar]
  have hmod0 : Not ((4 * r + 2) % 4 = 0) := fun h => by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_right] at h; cases h
  have hmod1 : Not ((4 * r + 2) % 4 = 1) := fun h => by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_right] at h; cases h
  have hmod2 : (4 * r + 2) % 4 = 2 := by rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_right]
  have hdiv : (4 * r + 2) / 4 = r := by rw [Nat.add_comm, Nat.add_mul_div_left 2 r (by decide : 0 < 4)]; simp
  rw [dite_eq_right_of_eq_false (eq_false hmod0), dite_eq_right_of_eq_false (eq_false hmod1),
      dite_eq_left_of_eq_true (eq_true hmod2), hdiv]

private theorem subst_finVar_map {Gamma : Type} (P : KProg Gamma)
    (sigma : Subst (KSym P) OVar) (mk : Fin P.numVars -> OVar) (f : Fin P.numVars -> GTree (krivOrdSym P))
    (hmk : forall j : Fin P.numVars, sigma (mk j) = (f j).term) (js : List (Fin P.numVars)) :
    (js.map (fun j => (Term.var (mk j) : Term (KSym P) OVar))).map (Term.subst sigma) =
      (js.map f).map GTree.term := by
  rw [List.map_map, List.map_map]
  exact List.map_congr_left (fun j _ => by dsimp only [Function.comp]; rw [Term.subst_var]; exact hmk j)

private theorem subst_xVarList_gen {Gamma : Type} (P : KProg Gamma)
    (sigma : Subst (KSym P) OVar) (fx : Fin P.numVars -> GTree (krivOrdSym P))
    (hfx : forall j : Fin P.numVars, sigma (xVar P j) = (fx j).term) :
    (xVarList P).map (Term.subst sigma) = ((finPosList P.numVars).map fx).map GTree.term :=
  subst_finVar_map P sigma (xVar P) fx hfx (finPosList P.numVars)

private def argTreeAt {Gamma : Type} (P : KProg Gamma) (args : List (KClosure P)) (r : Nat) : GTree (krivOrdSym P) :=
  match args[r]? with | some arg => encKClosure P arg | none => krivDefaultTree P

private theorem subst_yVarList_drop {Gamma : Type} (P : KProg Gamma)
    (fx fz : Fin P.numVars -> GTree (krivOrdSym P)) (args : List (KClosure P)) :
    forall (tys : List KTy) (r : Nat), tys.length = (args.drop r).length ->
      (yVarList P.levelBound r tys).map (Term.subst (krivSubst P fx fz (argTreeAt P args))) =
        ((args.drop r).map (encKClosure P)).map GTree.term
  | [], r, hdrop => by rw [List.eq_nil_of_length_eq_zero hdrop.symm]; rfl
  | _ :: tys, r, hdrop => by
    cases hget : args[r]? with
    | none => rw [List.drop_of_length_le (List.getElem?_eq_none_iff.mp hget)] at hdrop; cases hdrop
    | some arg =>
      have hr_lt : r < args.length := by
        cases Nat.lt_or_ge r args.length with
        | inl hlt => exact hlt | inr hge => rw [List.getElem?_eq_none hge] at hget; cases hget
      have hdrop_cons : args.drop r = args[r]'hr_lt :: args.drop (r + 1) := List.drop_eq_getElem_cons hr_lt
      have harg_eq : arg = args[r]'hr_lt := by
        rw [List.getElem?_eq_getElem hr_lt] at hget; exact Option.some.inj hget.symm
      have hdrop_len : tys.length = (args.drop (r + 1)).length := by rw [hdrop_cons] at hdrop; exact Nat.succ.inj hdrop
      dsimp only [yVarList]
      rw [List.map_cons, Term.subst_var, krivSubst_yVar, hdrop_cons, List.map_cons, List.map_cons]
      have hhead : (argTreeAt P args r).term = (encKClosure P (args[r]'hr_lt)).term := by
        dsimp only [argTreeAt]; rw [hget, harg_eq]
      rw [hhead]; exact congrArg (List.cons _) (subst_yVarList_drop P fx fz args tys (r + 1) hdrop_len)

private theorem subst_yVarList_zero {Gamma : Type} (P : KProg Gamma)
    (fx fz : Fin P.numVars -> GTree (krivOrdSym P)) (args : List (KClosure P))
    (tys : List KTy) (hlen : tys.length = args.length) :
    (yVarList P.levelBound 0 tys).map (Term.subst (krivSubst P fx fz (argTreeAt P args))) =
      (args.map (encKClosure P)).map GTree.term := by
  simpa only [List.drop_zero] using subst_yVarList_drop P fx fz args tys 0 (by simpa only [List.drop_zero] using hlen)

private theorem yVarList_append (l : Nat) {Sigma : Type} :
    forall (xs ys : List KTy) (r : Nat),
      yVarList l (Sigma := Sigma) r (xs ++ ys) = yVarList l r xs ++ yVarList l (r + xs.length) ys
  | [], _, _ => by simp [yVarList]
  | _ :: xs, ys, r => by
    dsimp only [List.cons_append, yVarList, List.length_cons]
    have hidx : (r + 1) + xs.length = r + (xs.length + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 xs.length]
    rw [yVarList_append l (Sigma := Sigma) xs ys (r + 1), hidx]

private theorem subst_yVarList_take {Gamma : Type} (P : KProg Gamma)
    (fx fz : Fin P.numVars -> GTree (krivOrdSym P)) (args : List (KClosure P))
    (k : Nat) (hk : k <= args.length) :
    (yVarList P.levelBound 0 (List.replicate k KTy.base)).map
        (Term.subst (krivSubst P fx fz (argTreeAt P args))) = ((args.take k).map (encKClosure P)).map GTree.term := by
  let sigma := krivSubst P fx fz (argTreeAt P args)
  have hlen_rep : (List.replicate k KTy.base ++ List.replicate (args.length - k) KTy.base).length =
      (args.drop 0).length := by
    rw [List.length_append, List.length_replicate, List.length_replicate, List.drop_zero]; exact Nat.add_sub_of_le hk
  have hfull := subst_yVarList_drop P fx fz args
    (List.replicate k KTy.base ++ List.replicate (args.length - k) KTy.base) 0 hlen_rep
  rw [List.drop_zero] at hfull; conv at hfull => rhs; rw [<- List.take_append_drop k args]
  rw [yVarList_append P.levelBound (Sigma := KSym P) (List.replicate k KTy.base) _ 0,
      List.map_append, List.map_append, List.map_append] at hfull
  have hleft_len : ((yVarList P.levelBound 0 (List.replicate k KTy.base)).map (Term.subst sigma)).length =
      (((args.take k).map (encKClosure P)).map GTree.term).length := by
    rw [List.length_map, yVarList_length, List.length_replicate, List.length_map,
        List.length_map, List.length_take_of_le hk]
  exact (List.append_inj hfull hleft_len).1

private theorem gtree_groundSubst_pack {Sigma : Type} {sym : OrdSym Sigma}
    (g : GTree sym) {t : Term Sigma OVar} {ord : Nat} (ht : t = g.term) (hord : g.order = ord) :
    t.WellArity sym.rank /\ termOrder sym t = ord /\ t.Ground := by
  subst ht; exact And.intro g.wellArity (And.intro hord g.ground)

private theorem groundSubstOn_finVar_map {Gamma : Type} (P : KProg Gamma)
    (sigma : Subst (KSym P) OVar) (mk : Fin P.numVars -> OVar) (f : Fin P.numVars -> GTree (krivOrdSym P))
    (hmk : forall j : Fin P.numVars, sigma (mk j) = (f j).term)
    (hord : forall j : Fin P.numVars, (f j).order = (mk j).order) (js : List (Fin P.numVars)) :
    forall x : OVar,
      Membership.mem ((js.map (fun j => (Term.var (mk j) : Term (KSym P) OVar))).flatMap Term.varList) x ->
      (sigma x).WellArity (krivOrdSym P).rank /\ termOrder (krivOrdSym P) (sigma x) = x.order /\ (sigma x).Ground := by
  intro x hx; rw [List.mem_flatMap] at hx
  match hx with
  | Exists.intro _ (And.intro ht htx) =>
    rw [List.mem_map] at ht
    match ht with
    | Exists.intro j (And.intro _ htj) =>
      subst htj; simp only [Term.varList] at htx
      cases htx with | head => exact gtree_groundSubst_pack (f j) (hmk j) (hord j) | tail _ hnot => cases hnot

private theorem groundSubstOn_yVarList_drop {Gamma : Type} (P : KProg Gamma)
    (fx fz : Fin P.numVars -> GTree (krivOrdSym P)) (args : List (KClosure P)) :
    forall (tys : List KTy) (r : Nat),
      ListRel (fun ty cl => KClosure.Valid P ty cl /\ ty.level < P.levelBound) tys (args.drop r) ->
      forall x : OVar, Membership.mem ((yVarList P.levelBound (Sigma := KSym P) r tys).flatMap Term.varList) x ->
        let t := krivSubst P fx fz (argTreeAt P args) x
        t.WellArity (krivOrdSym P).rank /\ termOrder (krivOrdSym P) t = x.order /\ t.Ground
  | [], _, _, _, hx => by simp only [yVarList, List.flatMap_nil] at hx; cases hx
  | ty :: tys, r, hrel, x, hx => by
    cases hget : args[r]? with
    | none => rw [List.drop_of_length_le (List.getElem?_eq_none_iff.mp hget)] at hrel; cases hrel
    | some arg =>
      have hr_lt : r < args.length := by
        cases Nat.lt_or_ge r args.length with
        | inl hlt => exact hlt | inr hge => rw [List.getElem?_eq_none hge] at hget; cases hget
      have hdrop_cons : args.drop r = args[r]'hr_lt :: args.drop (r + 1) := List.drop_eq_getElem_cons hr_lt
      have harg_eq : arg = args[r]'hr_lt := by
        rw [List.getElem?_eq_getElem hr_lt] at hget; exact Option.some.inj hget.symm
      rw [hdrop_cons] at hrel
      cases hrel with
      | cons hhd htl =>
        dsimp only [yVarList, List.flatMap_cons] at hx
        cases List.mem_append.mp hx with
        | inl hx_head =>
          simp only [Term.varList] at hx_head
          cases hx_head with
          | head =>
            have hord1 : (argTreeAt P args r).order = (encKClosure P (args[r]'hr_lt)).order := by
              dsimp only [argTreeAt]; rw [hget, harg_eq]
            exact gtree_groundSubst_pack (argTreeAt P args r)
              (krivSubst_yVar P fx fz (argTreeAt P args) P.levelBound r ty)
              (hord1.trans (encKClosure_order P hhd.1 hhd.2))
          | tail _ hnot => cases hnot
        | inr hx_tail => exact groundSubstOn_yVarList_drop P fx fz args tys (r + 1) htl x hx_tail

private theorem mem_deep_hasVar {Sigma : Type} {f m : Sigma} {ls ms rs : List (Term Sigma OVar)} {ov : OVar}
    (hov : (RuleLHS.deep f ls m ms rs).toTerm.hasVar ov) :
    Membership.mem (ls.flatMap Term.varList) ov \/ Membership.mem (ms.flatMap Term.varList) ov \/
      Membership.mem (rs.flatMap Term.varList) ov := by
  dsimp only [RuleLHS.toTerm, Term.hasVar] at hov
  rw [Term.varList_app, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Term.varList_app] at hov
  cases List.mem_append.mp hov with
  | inl h1 => cases List.mem_append.mp h1 with | inl hls => exact Or.inl hls | inr hms => exact Or.inr (Or.inl hms)
  | inr hrs => exact Or.inr (Or.inr hrs)

private theorem listRel_valid_level_lt {Gamma : Type} (P : KProg Gamma) :
    forall {tys : List KTy} {args : List (KClosure P)},
      (forall ty, Membership.mem tys ty -> ty.level < P.levelBound) -> ListRel (KClosure.Valid P) tys args ->
      ListRel (fun ty cl => KClosure.Valid P ty cl /\ ty.level < P.levelBound) tys args
  | [], [], _, _ => ListRel.nil
  | ty :: _, _ :: _, hlt, ListRel.cons h1 h2 =>
    ListRel.cons (And.intro h1 (hlt ty (List.mem_cons_self ..)))
      (listRel_valid_level_lt P (fun t ht => hlt t (List.mem_cons_of_mem ty ht)) h2)

private theorem listRel_take_replicate {alpha : Type} {R : KTy -> alpha -> Prop} :
    forall (k m : Nat) (xs : List alpha), ListRel R (List.replicate (k + m) KTy.base) xs ->
      ListRel R (List.replicate k KTy.base) (xs.take k) /\ ListRel R (List.replicate m KTy.base) (xs.drop k)
  | 0, _, _, hrel => And.intro ListRel.nil (by simpa only [Nat.zero_add, List.drop_zero] using hrel)
  | _ + 1, _, [], hrel => by rw [Nat.succ_add, List.replicate_succ] at hrel; cases hrel
  | k + 1, m, _ :: xs, hrel => by
    rw [Nat.succ_add, List.replicate_succ] at hrel
    cases hrel with
    | cons hhd htl =>
      have ih := listRel_take_replicate k m xs htl
      simp only [List.replicate_succ, List.take_succ_cons, List.drop_succ_cons]
      exact And.intro (ListRel.cons hhd ih.1) ih.2

private theorem list_replicate_add {alpha : Type} (a : alpha) :
    forall m n : Nat, List.replicate (m + n) a = List.replicate m a ++ List.replicate n a
  | 0, n => by rw [Nat.zero_add]; rfl
  | m + 1, n => by
      rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, list_replicate_add a m n]; rfl

private theorem listRel_flip_map_right {Sigma Q : Type} {sym : OrdSym Sigma} (A : AltTreeAutomaton sym Q) :
    forall {ts : List (GTree sym)} {rs : List (RunTree Q)},
      ListRel (fun t r => r.root = [] /\ ValidRunTree A r t.term) ts rs ->
      ListRel (ValidRunTree A) rs (ts.map GTree.term)
  | [], [], _ => ListRel.nil
  | _ :: _, _ :: _, ListRel.cons h1 h2 => ListRel.cons h1.2 (listRel_flip_map_right A h2)

private theorem listRel_mono_right {alpha beta : Type} {R S : alpha -> beta -> Prop}
    (h : forall a b, R a b -> S a b) : forall {xs : List alpha} {ys : List beta}, ListRel R xs ys -> ListRel S xs ys
  | [], [], _ => ListRel.nil
  | _ :: _, _ :: _, ListRel.cons h1 h2 => ListRel.cons (h _ _ h1) (listRel_mono_right h h2)

private theorem subst_restrictXVars_eq {Gamma : Type} (P : KProg Gamma)
    (v w : Fin P.numNodes) (env : List (KClosure P)) (henv : KEnvValid P (freeVarsList P v) env)
    (sigma : Subst (KSym P) OVar) (hsigma : forall j, sigma (xVar P j) = (krivEnvTree P v env j).term)
    (hmask : forall j, (P.nodes w).freeMask j = true -> (P.nodes v).freeMask j = true) :
    (restrictXVars P w).map (Term.subst sigma) =
      (encEnvChildren P w ((restrictKEnv P (freeVarsList P w) (freeVarsList P v) env).map
        (encKClosure P))).map GTree.term := by
  rw [encEnvChildren_eq_map_krivEnvTree]
  unfold restrictXVars; rw [List.map_map, List.map_map]
  refine List.map_congr_left (fun j _ => ?_)
  dsimp only [Function.comp, krivEnvTree]
  cases hmw : (P.nodes w).freeMask j with
  | false =>
    have hnot : Not (Membership.mem (freeVarsList P w) j) :=
      fun hmem => by rw [(mem_freeVarsList_iff P w j).mp hmem] at hmw; cases hmw
    rw [lookupKEnv_none_of_not_mem (cs := restrictKEnv P (freeVarsList P w) (freeVarsList P v) env) hnot]
    simp only [Bool.false_eq_true, ite_false, Term.subst_app, List.map_nil]; rfl
  | true =>
    have hsub : forall y, Membership.mem (freeVarsList P w) y -> Membership.mem (freeVarsList P v) y :=
      fun y hy => (mem_freeVarsList_iff P v y).mpr (hmask y ((mem_freeVarsList_iff P w y).mp hy))
    simp only [ite_true]; rw [Term.subst_var, hsigma j]
    rw [lookupKEnv_restrict P (freeVarsList P w) (freeVarsList P v) env henv.length_eq hsub
      ((mem_freeVarsList_iff P w j).mpr hmw)]; rfl

private theorem lookupKEnv_cons_eq {n : Nat} {alpha : Type} (x : Fin n) (xs : List (Fin n))
    (c0 : alpha) (cs : List alpha) (j : Fin n) :
    lookupKEnv (x :: xs) (c0 :: cs) j = if j == x then some c0 else lookupKEnv xs cs j := by
  dsimp only [lookupKEnv]; cases hjx : j == x with
  | true => rw [beq_iff_eq.mpr (beq_iff_eq.mp hjx).symm]
  | false =>
    have hxne : (x == j) = false := by
      cases hxj : x == j with | false => rfl | true => rw [beq_iff_eq.mpr (beq_iff_eq.mp hxj).symm] at hjx; cases hjx
    rw [hxne]

private theorem subst_absXVars_eq {Gamma : Type} (P : KProg Gamma)
    (v body : Fin P.numNodes) (x : Fin P.numVars) (env : List (KClosure P)) (c0 : KClosure P)
    (henv : KEnvValid P (freeVarsList P v) env) (hlam : (P.nodes v).kind = .lam x body)
    (sigma : Subst (KSym P) OVar) (hsigma_x : forall j, sigma (xVar P j) = (krivEnvTree P v env j).term)
    (hsigma_y : sigma (yVar P.levelBound 0 (P.varTy x)) = (encKClosure P c0).term) :
    (absXVars P body x).map (Term.subst sigma) = (encEnvChildren P body ((restrictKEnv P (freeVarsList P body)
      (x :: freeVarsList P v) (c0 :: env)).map (encKClosure P))).map GTree.term := by
  rw [encEnvChildren_eq_map_krivEnvTree]; unfold absXVars; rw [List.map_map, List.map_map]
  refine List.map_congr_left (fun j _ => ?_); dsimp only [Function.comp, krivEnvTree]
  cases hmb : (P.nodes body).freeMask j with
  | false =>
    have hnot : Not (Membership.mem (freeVarsList P body) j) :=
      fun hmem => by rw [(mem_freeVarsList_iff P body j).mp hmem] at hmb; cases hmb
    rw [lookupKEnv_none_of_not_mem
      (cs := restrictKEnv P (freeVarsList P body) (x :: freeVarsList P v) (c0 :: env)) hnot]
    simp only [Bool.false_eq_true, ite_false, Term.subst_app, List.map_nil]; rfl
  | true =>
    have hsub : forall y, Membership.mem (freeVarsList P body) y -> Membership.mem (x :: freeVarsList P v) y := by
      intro y hy
      cases hyx : y == x with
      | true => rw [beq_iff_eq.mp hyx]; exact List.mem_cons_self ..
      | false =>
        have hmv := (P.lam_wf v x body hlam).2.2.2.1 y (by simp [bne, hyx])
        rw [(mem_freeVarsList_iff P body y).mp hy] at hmv
        exact List.mem_cons_of_mem x ((mem_freeVarsList_iff P v y).mpr hmv)
    rw [lookupKEnv_restrict P (freeVarsList P body) (x :: freeVarsList P v) (c0 :: env)
      (congrArg Nat.succ henv.length_eq) hsub ((mem_freeVarsList_iff P body j).mpr hmb), lookupKEnv_cons_eq]
    simp only [ite_true]
    cases hjx : j == x with
    | true => simp only [ite_true]; rw [Term.subst_var, hsigma_y]
    | false => simp only [Bool.false_eq_true, ite_false]; rw [Term.subst_var, hsigma_x j]; rfl

private theorem kriv_const_wf_invs {Gamma Q : Type} [FinAlpha Gamma] (M : KM Gamma Q)
    {c : AnnotatedKAMState M.prog Q} {v : Fin M.prog.numNodes} {env : List (KClosure M.prog)}
    {a : Gamma} (hc : c.WellFormed) (hhead : c.head = .mk v env) (hconst : (M.prog.nodes v).kind = .const a) :
    freeVarsList M.prog v = [] /\ env = [] /\
      (M.prog.nodes v).ty = KTy.baseChain (M.prog.gammaRank a) /\
      (M.prog.nodes v).ty.argTys = List.replicate (M.prog.gammaRank a) KTy.base /\
      ListRel (KClosure.Valid M.prog) (List.replicate (M.prog.gammaRank a) KTy.base) c.args /\
      c.args.length = M.prog.gammaRank a := by
  have hfree : freeVarsList M.prog v = [] := by
    unfold freeVarsList; rw [List.filter_eq_nil_iff]
    intro x _; rw [(M.prog.const_wf v a hconst).2 x]; intro h; cases h
  match hc with
  | Exists.intro alpha (And.intro hval hrel) =>
    rw [hhead] at hval; have hinv := kclosureValid_mk_inv hval
    have henv_nil : env = [] := List.eq_nil_of_length_eq_zero (by rw [hinv.2.length_eq, hfree]; rfl)
    have hty := (M.prog.const_wf v a hconst).1; rw [hinv.1.symm.trans hty, KTy.baseChain_argTys] at hrel
    have hlen_args : c.args.length = M.prog.gammaRank a := by
      have h1 := ListRel.length_eq hrel; rw [List.length_replicate] at h1; exact h1.symm
    exact And.intro hfree (And.intro henv_nil (And.intro hty
      (And.intro (const_argTys M.prog v a hconst) (And.intro hrel hlen_args))))

private theorem encKTree_term_eq {Gamma Q : Type} [FinAlpha Gamma] (M : KM Gamma Q)
    {c : AnnotatedKAMState M.prog Q} {v : Fin M.prog.numNodes} {env : List (KClosure M.prog)}
    (hc : c.WellFormed) (hhead : c.head = .mk v env) :
    (encKTree M c).term = Term.app (.marked v)
      (((finPosList M.prog.numVars).map (krivEnvTree M.prog v env)).map GTree.term ++
        (c.args.map (encKClosure M.prog)).map GTree.term) := by
  match encKTree_wf M hc hhead with
  | Exists.intro _ hgt => rw [hgt]; dsimp only [GTree.mkApp]; rw [List.map_append, encEnvChildren_eq_map_krivEnvTree]

private theorem krivShallow_fwd {Gamma Q : Type} [FinAlpha Gamma] [FinAlpha Q] [DecidableEq Gamma]
    (M : KM Gamma Q) {c : AnnotatedKAMState M.prog Q} {v : Fin M.prog.numNodes} {env : List (KClosure M.prog)}
    {src0 : KCtrl Q M.ata.trans.length (kmMaxRank M)} (hc : c.WellFormed) (hhead : c.head = .mk v env)
    (rl : AOTPSRule (krivOrdSym M.prog) (KCtrl Q M.ata.trans.length (kmMaxRank M)))
    (hrl_in : Membership.mem (krivToAOTPS M).rules rl) (hsrc : rl.src = src0)
    (hlhs_eq : rl.lhs = krivShallowLhs M.prog v) {u : GTree (krivOrdSym M.prog)}
    (hu_eq : u.term = rl.rhs.subst (krivSubst M.prog (krivEnvTree M.prog v env)
      (krivEnvTree M.prog v env) (argTreeAt M.prog c.args))) :
    StepCfg (krivToAOTPS M) (src0, encKTree M c) (rl.dst.map (fun q => (q, u))) := by
  let P := M.prog; let fx := krivEnvTree P v env; let sigma := krivSubst P fx fx (argTreeAt P c.args)
  match hc with
  | Exists.intro alpha (And.intro hval hrel) =>
    rw [hhead] at hval; have hinv := kclosureValid_mk_inv hval
    have hgs : GroundSubstOn (krivOrdSym P) rl.lhs.toTerm.hasVar sigma := by
      intro ov hov; rw [hlhs_eq] at hov; dsimp only [krivShallowLhs, RuleLHS.toTerm, Term.hasVar] at hov
      rw [Term.varList_app, List.flatMap_append, List.mem_append] at hov
      cases hov with
      | inl hov_x =>
        exact groundSubstOn_finVar_map P sigma (xVar P) fx (krivSubst_xVar P fx fx (argTreeAt P c.args))
          (krivEnvTree_order P v env hinv.2) (finPosList P.numVars) ov hov_x
      | inr hov_y =>
        have hrel' := listRel_valid_level_lt P (fun ty hty => by
          rw [<- hinv.1] at hty; exact Nat.lt_of_lt_of_le (KTy.arg_level_lt hty) (P.node_level_le v)) hrel
        rw [<- hinv.1] at hrel'
        exact groundSubstOn_yVarList_drop P fx fx c.args (P.nodes v).ty.argTys 0
          (by simpa only [List.drop_zero] using hrel') ov hov_y
    have hlhs : (encKTree M c).term = rl.lhs.toTerm.subst sigma := by
      rw [encKTree_term_eq M hc hhead, hlhs_eq]; dsimp only [krivShallowLhs, RuleLHS.toTerm]
      rw [Term.subst_app, List.map_append, subst_xVarList_gen P sigma fx (krivSubst_xVar P fx fx (argTreeAt P c.args)),
          subst_yVarList_zero P fx fx c.args (P.nodes v).ty.argTys (by rw [hinv.1]; exact ListRel.length_eq hrel)]
    exact Exists.intro rl (And.intro hrl_in (And.intro hsrc (Exists.intro sigma
      (And.intro hgs (And.intro hlhs (Exists.intro u (And.intro hu_eq rfl)))))))

/-- Forward AOTPS simulation step for variable lookup (`.var x`). -/
theorem kriv_step_fwd_var {Gamma Q : Type} [FinAlpha Gamma] [FinAlpha Q] [DecidableEq Gamma]
    (M : KM Gamma Q) {c : AnnotatedKAMState M.prog Q} {v : Fin M.prog.numNodes}
    {env : List (KClosure M.prog)} {x : Fin M.prog.numVars} {cl : KClosure M.prog}
    (hc : c.WellFormed) (hhead : c.head = .mk v env) (hvar : (M.prog.nodes v).kind = .var x)
    (hlu : lookupKEnv (freeVarsList M.prog v) env x = some cl) :
    StepCfg (krivToAOTPS M) (encKCfg M c) [encKCfg M (AnnotatedKAMState.mk c.ctrl cl c.args)] := by
  let P := M.prog; let d : AnnotatedKAMState P Q := AnnotatedKAMState.mk c.ctrl cl c.args
  have hkms : KMStep M c [d] := by
    dsimp only [KMStep]; rw [hhead]; dsimp only; rw [hvar]; exact Exists.intro cl (And.intro hlu rfl)
  have hd := kmStep_wellFormed M hc hkms d (List.mem_singleton.mpr rfl)
  match hcl : cl with
  | .mk u env_cl =>
  match hc with
  | Exists.intro alpha (And.intro hval hrel) =>
    rw [hhead] at hval; have hinv := kclosureValid_mk_inv hval
    have hcl_inv := kclosureValid_mk_inv (hinv.2.lookup_valid hlu)
    have hrl_in : Membership.mem (krivToAOTPS M).rules (krivVarRule M c.ctrl v x u) := by
      unfold krivToAOTPS; dsimp only; rw [List.mem_flatMap]; refine Exists.intro v (And.intro (mem_finPosList v) ?_)
      dsimp only [krivNodeRules]; rw [hvar, List.mem_flatMap]
      refine Exists.intro c.ctrl (And.intro (FinAlpha.mem_univ c.ctrl) (List.mem_flatMap.mpr
        (Exists.intro u (And.intro (mem_finPosList u) ?_))))
      rw [decide_eq_true (hcl_inv.1.trans (P.var_wf v x hvar).1.symm)]; exact List.mem_singleton.mpr rfl
    let fx := krivEnvTree P u env_cl; let fz := krivEnvTree P v env; let sigma := krivSubst P fx fz (argTreeAt P c.args)
    have hgs : GroundSubstOn (krivOrdSym P) (krivVarRule M c.ctrl v x u).lhs.toTerm.hasVar sigma := by
      intro ov hov
      cases mem_deep_hasVar hov with
      | inl hl =>
        exact groundSubstOn_finVar_map P sigma (zVar P) fz (krivSubst_zVar P fx fz (argTreeAt P c.args))
          (krivEnvTree_order P v env hinv.2) (finLeft P.numVars x) ov hl
      | inr hr =>
        cases hr with
        | inl hm =>
          exact groundSubstOn_finVar_map P sigma (xVar P) fx (krivSubst_xVar P fx fz (argTreeAt P c.args))
            (krivEnvTree_order P u env_cl hcl_inv.2) (finPosList P.numVars) ov hm
        | inr htail =>
          rw [List.flatMap_append, List.mem_append] at htail
          cases htail with
          | inl hzr =>
            exact groundSubstOn_finVar_map P sigma (zVar P) fz (krivSubst_zVar P fx fz (argTreeAt P c.args))
              (krivEnvTree_order P v env hinv.2) (finRight P.numVars x) ov hzr
          | inr hy =>
            have hrel' := listRel_valid_level_lt P (fun ty hty => by
              rw [<- hinv.1] at hty; exact Nat.lt_of_lt_of_le (KTy.arg_level_lt hty) (P.node_level_le v)) hrel
            rw [<- hinv.1] at hrel'
            exact groundSubstOn_yVarList_drop P fx fz c.args (P.nodes v).ty.argTys 0
              (by simpa only [List.drop_zero] using hrel') ov hy
    have hlen_y : (P.nodes v).ty.argTys.length = c.args.length := by rw [hinv.1]; exact ListRel.length_eq hrel
    have hlhs : (encKTree M c).term = (krivVarRule M c.ctrl v x u).lhs.toTerm.subst sigma := by
      rw [encKTree_term_eq M hc hhead]; dsimp only [krivVarRule, RuleLHS.toTerm]
      simp only [Term.subst_app, List.map_append, List.map_cons, List.map_nil]
      rw [subst_finVar_map P sigma (zVar P) fz (krivSubst_zVar P fx fz (argTreeAt P c.args)),
          subst_finVar_map P sigma (zVar P) fz (krivSubst_zVar P fx fz (argTreeAt P c.args)),
          subst_xVarList_gen P sigma fx (krivSubst_xVar P fx fz (argTreeAt P c.args)),
          subst_yVarList_zero P fx fz c.args (P.nodes v).ty.argTys hlen_y]
      have hfz_x : (fz x).term = Term.app (.unmarked u) (((finPosList P.numVars).map fx).map GTree.term) := by
        dsimp only [fz, krivEnvTree]; rw [hlu]; dsimp only; rw [encKClosure_mk]
        dsimp only [GTree.mkApp]; rw [encEnvChildren_eq_map_krivEnvTree]
      conv => lhs; rw [finPosList_split P.numVars x]
      simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append, List.nil_append]
      rw [hfz_x]; all_goals rfl
    have hrhs : (encKTree M d).term = (krivVarRule M c.ctrl v x u).rhs.subst sigma := by
      rw [encKTree_term_eq M hd hcl]; dsimp only [krivVarRule, d]
      rw [Term.subst_app, List.map_append, subst_xVarList_gen P sigma fx (krivSubst_xVar P fx fz (argTreeAt P c.args)),
          subst_yVarList_zero P fx fz c.args (P.nodes v).ty.argTys hlen_y]
    exact Exists.intro (krivVarRule M c.ctrl v x u) (And.intro hrl_in (And.intro rfl
      (Exists.intro sigma (And.intro hgs (And.intro hlhs (Exists.intro (encKTree M d)
        (And.intro hrhs (by dsimp only [krivVarRule, d]; rw [hcl]; rfl))))))))

/-- Forward AOTPS simulation step for application (`.app fn arg`). -/
theorem kriv_step_fwd_app {Gamma Q : Type} [FinAlpha Gamma] [FinAlpha Q] [DecidableEq Gamma]
    (M : KM Gamma Q) {c : AnnotatedKAMState M.prog Q} {v fn arg : Fin M.prog.numNodes}
    {env : List (KClosure M.prog)} (hc : c.WellFormed) (hhead : c.head = .mk v env)
    (happ : (M.prog.nodes v).kind = .app fn arg) :
    StepCfg (krivToAOTPS M) (encKCfg M c)
      [encKCfg M (AnnotatedKAMState.mk c.ctrl
        (.mk fn (restrictKEnv M.prog (freeVarsList M.prog fn) (freeVarsList M.prog v) env))
        (.mk arg (restrictKEnv M.prog (freeVarsList M.prog arg) (freeVarsList M.prog v) env) :: c.args))] := by
  let P := M.prog
  let envFn := restrictKEnv P (freeVarsList P fn) (freeVarsList P v) env
  let envArg := restrictKEnv P (freeVarsList P arg) (freeVarsList P v) env
  let d : AnnotatedKAMState P Q := AnnotatedKAMState.mk c.ctrl (.mk fn envFn) (.mk arg envArg :: c.args)
  have hkms : KMStep M c [d] := by dsimp only [KMStep]; rw [hhead]; dsimp only; rw [happ]
  have hd := kmStep_wellFormed M hc hkms d (List.mem_singleton.mpr rfl)
  match hc with
  | Exists.intro alpha (And.intro hval hrel) =>
      rw [hhead] at hval; have hinv := kclosureValid_mk_inv hval
      have hrl_in : Membership.mem (krivToAOTPS M).rules (krivAppRule M c.ctrl v fn arg) := by
        unfold krivToAOTPS; dsimp only; rw [List.mem_flatMap]
        refine Exists.intro v (And.intro (mem_finPosList v) ?_)
        dsimp only [krivNodeRules]; rw [happ, List.mem_map]
        exact Exists.intro c.ctrl (And.intro (FinAlpha.mem_univ c.ctrl) rfl)
      let fx := krivEnvTree P v env; let sigma := krivSubst P fx fx (argTreeAt P c.args)
      have hrhs : (encKTree M d).term = (krivAppRule M c.ctrl v fn arg).rhs.subst sigma := by
        rw [encKTree_term_eq M hd rfl]; dsimp only [krivAppRule, d]
        simp only [Term.subst_app, List.map_append, List.map_cons, List.append_assoc, List.cons_append, List.nil_append]
        rw [subst_yVarList_zero P fx fx c.args (P.nodes v).ty.argTys (by rw [hinv.1]; exact ListRel.length_eq hrel),
            subst_restrictXVars_eq P v fn env hinv.2 sigma (krivSubst_xVar P fx fx (argTreeAt P c.args))
              (fun j hj => by rw [(P.app_wf v fn arg happ).2.2.2.1 j, hj]; rfl),
            subst_restrictXVars_eq P v arg env hinv.2 sigma (krivSubst_xVar P fx fx (argTreeAt P c.args))
              (fun j hj => by rw [(P.app_wf v fn arg happ).2.2.2.1 j, hj, Bool.or_true])]
        have harg_enc : (encKClosure P (.mk arg envArg)).term =
            Term.app (.unmarked arg) ((encEnvChildren P arg (envArg.map (encKClosure P))).map GTree.term) := by
          rw [encKClosure_mk]; rfl
        rw [<- encEnvChildren_eq_map_krivEnvTree P fn envFn, harg_enc]
      exact krivShallow_fwd M hc hhead (krivAppRule M c.ctrl v fn arg) hrl_in rfl rfl hrhs

/-- Forward AOTPS simulation step for fixed-point unfolding (`.fix body`). -/
theorem kriv_step_fwd_fix {Gamma Q : Type} [FinAlpha Gamma] [FinAlpha Q] [DecidableEq Gamma]
    (M : KM Gamma Q) {c : AnnotatedKAMState M.prog Q} {v body : Fin M.prog.numNodes}
    {env : List (KClosure M.prog)} (hc : c.WellFormed) (hhead : c.head = .mk v env)
    (hfix : (M.prog.nodes v).kind = .fix body) :
    StepCfg (krivToAOTPS M) (encKCfg M c)
      [encKCfg M (AnnotatedKAMState.mk c.ctrl (.mk body env) (c.head :: c.args))] := by
  let P := M.prog
  let d : AnnotatedKAMState P Q := AnnotatedKAMState.mk c.ctrl (.mk body env) (c.head :: c.args)
  have hkms : KMStep M c [d] := by dsimp only [KMStep, d]; rw [hhead]; dsimp only; rw [hfix]
  have hd := kmStep_wellFormed M hc hkms d (List.mem_singleton.mpr rfl)
  match hc with
  | Exists.intro alpha (And.intro hval hrel) =>
        rw [hhead] at hval; have hinv := kclosureValid_mk_inv hval
        have hrl_in : Membership.mem (krivToAOTPS M).rules (krivFixRule M c.ctrl v body) := by
          unfold krivToAOTPS; dsimp only; rw [List.mem_flatMap]
          refine Exists.intro v (And.intro (mem_finPosList v) ?_)
          dsimp only [krivNodeRules]; rw [hfix, List.mem_map]
          exact Exists.intro c.ctrl (And.intro (FinAlpha.mem_univ c.ctrl) rfl)
        let fx := krivEnvTree P v env; let sigma := krivSubst P fx fx (argTreeAt P c.args)
        have hfvs_eq : freeVarsList P body = freeVarsList P v := by
          unfold freeVarsList; exact List.filter_congr (fun j _ => by rw [(P.fix_wf v body hfix).2.2.1 j])
        have hrhs : (encKTree M d).term = (krivFixRule M c.ctrl v body).rhs.subst sigma := by
          rw [encKTree_term_eq M hd rfl]; dsimp only [krivFixRule, d]
          simp only [Term.subst_app, List.map_append, List.map_cons, List.append_assoc,
            List.cons_append, List.nil_append]
          rw [subst_xVarList_gen P sigma fx (krivSubst_xVar P fx fx (argTreeAt P c.args)),
              subst_yVarList_zero P fx fx c.args (P.nodes v).ty.argTys (by rw [hinv.1]; exact ListRel.length_eq hrel)]
          have hbody_env : (finPosList P.numVars).map (krivEnvTree P body env) = (finPosList P.numVars).map fx :=
            List.map_congr_left (fun j _ => by dsimp only [fx, krivEnvTree]; rw [hfvs_eq])
          have hhead_enc : (encKClosure P c.head).term =
              Term.app (.unmarked v) (((finPosList P.numVars).map fx).map GTree.term) := by
            rw [hhead, encKClosure_mk]; dsimp only [GTree.mkApp]; rw [encEnvChildren_eq_map_krivEnvTree]
          rw [hbody_env, hhead_enc]
        exact krivShallow_fwd M hc hhead (krivFixRule M c.ctrl v body) hrl_in rfl rfl hrhs

/-- Forward AOTPS simulation step for lambda abstraction (`.lam x body`). -/
theorem kriv_step_fwd_lam {Gamma Q : Type} [FinAlpha Gamma] [FinAlpha Q] [DecidableEq Gamma]
    (M : KM Gamma Q) {c : AnnotatedKAMState M.prog Q} {v body : Fin M.prog.numNodes}
    {x : Fin M.prog.numVars} {env : List (KClosure M.prog)}
    {c0 : KClosure M.prog} {rest : List (KClosure M.prog)}
    (hc : c.WellFormed) (hhead : c.head = .mk v env)
    (hlam : (M.prog.nodes v).kind = .lam x body) (hargs : c.args = c0 :: rest) :
    StepCfg (krivToAOTPS M) (encKCfg M c)
      [encKCfg M (AnnotatedKAMState.mk c.ctrl
        (.mk body (restrictKEnv M.prog (freeVarsList M.prog body)
          (x :: freeVarsList M.prog v) (c0 :: env))) rest)] := by
  let P := M.prog
  let env' := restrictKEnv P (freeVarsList P body) (x :: freeVarsList P v) (c0 :: env)
  let d : AnnotatedKAMState P Q := AnnotatedKAMState.mk c.ctrl (.mk body env') rest
  have hkms : KMStep M c [d] := by dsimp only [KMStep]; rw [hhead]; dsimp only; rw [hlam, hargs]
  have hd := kmStep_wellFormed M hc hkms d (List.mem_singleton.mpr rfl)
  match hc with
  | Exists.intro alpha (And.intro hval hrel) =>
    rw [hhead] at hval; have hinv := kclosureValid_mk_inv hval
    have hrl_in : Membership.mem (krivToAOTPS M).rules (krivAbsRule M c.ctrl v x body) := by
      unfold krivToAOTPS; dsimp only; rw [List.mem_flatMap]
      refine Exists.intro v (And.intro (mem_finPosList v) ?_)
      dsimp only [krivNodeRules]; rw [hlam, List.mem_map]
      exact Exists.intro c.ctrl (And.intro (FinAlpha.mem_univ c.ctrl) rfl)
    let fx := krivEnvTree P v env; let sigma := krivSubst P fx fx (argTreeAt P c.args)
    have hlen_y_lam : (P.nodes body).ty.argTys.length = rest.length := by
      have h1 : (P.nodes v).ty.argTys.length = c.args.length := by rw [hinv.1]; exact ListRel.length_eq hrel
      rw [(P.lam_wf v x body hlam).2.1] at h1; dsimp only [KTy.argTys] at h1
      rw [hargs, List.length_cons, List.length_cons] at h1; exact Nat.succ.inj h1
    have hy_tail := subst_yVarList_drop P fx fx c.args (P.nodes body).ty.argTys 1
      (by rw [hargs, List.drop_succ_cons, List.drop_zero]; exact hlen_y_lam)
    rw [show c.args.drop 1 = rest by rw [hargs]; rfl] at hy_tail
    have hsigma_y0 : sigma (yVar P.levelBound 0 (P.varTy x)) = (encKClosure P c0).term := by
      dsimp only [sigma, argTreeAt]; rw [krivSubst_yVar, hargs]; rfl
    have hrhs : (encKTree M d).term = (krivAbsRule M c.ctrl v x body).rhs.subst sigma := by
      rw [encKTree_term_eq M hd rfl]; dsimp only [krivAbsRule, d]
      rw [Term.subst_app, List.map_append, hy_tail,
          subst_absXVars_eq P v body x env c0 hinv.2 hlam sigma
            (krivSubst_xVar P fx fx (argTreeAt P c.args)) hsigma_y0, <- encEnvChildren_eq_map_krivEnvTree]
    exact krivShallow_fwd M hc hhead (krivAbsRule M c.ctrl v x body) hrl_in rfl rfl hrhs

private theorem kmConst_zip_flatMap_mem {Gamma Q : Type} [FinAlpha Gamma] (M : KM Gamma Q)
    (tIdx : Fin M.ata.trans.length) (args : List (KClosure M.prog))
    (hlen : args.length = M.prog.gammaRank (M.ata.trans[tIdx.1]'tIdx.isLt).sym)
    (d : AnnotatedKAMState M.prog Q) :
    Membership.mem (((M.ata.trans[tIdx.1]'tIdx.isLt).children.zip args).flatMap
        (fun pr => pr.1.map (fun q => AnnotatedKAMState.mk q pr.2 []))) d <->
      Exists (fun i : Fin (M.prog.gammaRank (M.ata.trans[tIdx.1]'tIdx.isLt).sym) =>
        Exists (fun q : Q => Membership.mem (kmChildStates M tIdx i) q /\
          d = AnnotatedKAMState.mk q (args[i.1]'(by rw [hlen]; exact i.isLt)) [])) := by
  let tr := M.ata.trans[tIdx.1]'tIdx.isLt
  have hch_len : tr.children.length = M.prog.gammaRank tr.sym := by
    rw [M.ata.trans_arity tr (List.getElem_mem tIdx.isLt), M.gammaRank_eq tr.sym]
  constructor
  . intro hd; rw [List.mem_flatMap] at hd
    match hd with
    | Exists.intro pr (And.intro hpr hdpr) =>
      rw [List.mem_map] at hdpr
      match hdpr with
      | Exists.intro q (And.intro hq hdeq) =>
        match List.mem_iff_getElem.mp hpr with
        | Exists.intro idx (Exists.intro hidx_lt hget) =>
          dsimp only at hget
          have hzip_lt : idx < tr.children.length /\ idx < args.length := by
            rw [List.length_zip] at hidx_lt; exact Nat.lt_min.mp hidx_lt
          rw [List.getElem_zip] at hget
          let iFin : Fin (M.prog.gammaRank tr.sym) := { val := idx, isLt := by rw [<- hch_len]; exact hzip_lt.1 }
          have hfst : pr.1 = (M.ata.trans[tIdx.1]'tIdx.isLt).children[idx]'hzip_lt.1 := (congrArg Prod.fst hget).symm
          have hsnd : pr.2 = args[idx]'hzip_lt.2 := (congrArg Prod.snd hget).symm
          refine Exists.intro iFin (Exists.intro q (And.intro ?_ ?_))
          . dsimp only [kmChildStates, iFin, tr]; rw [<- hfst]; exact hq
          . dsimp only [iFin]; rw [<- hdeq, hsnd]
  . intro hex
    match hex with
    | Exists.intro i (Exists.intro q (And.intro hq hdeq)) =>
      have h1 : i.1 < tr.children.length := by rw [hch_len]; exact i.isLt
      have h2 : i.1 < args.length := by rw [hlen]; exact i.isLt
      have hpair_in : Membership.mem (tr.children.zip args) (tr.children[i.1]'h1, args[i.1]'h2) := by
        have hg := List.getElem_mem (by rw [List.length_zip]; exact Nat.lt_min.mpr (And.intro h1 h2))
        rw [List.getElem_zip] at hg; exact hg
      rw [List.mem_flatMap]
      exact Exists.intro _ (And.intro hpair_in (List.mem_map.mpr (Exists.intro q (And.intro hq hdeq.symm))))

private theorem krivConstShallow_rhs_eq {Gamma Q : Type} [FinAlpha Gamma] (M : KM Gamma Q)
    {c : AnnotatedKAMState M.prog Q} {v : Fin M.prog.numNodes} {env : List (KClosure M.prog)} {a : Gamma}
    (hc : c.WellFormed) (hhead : c.head = .mk v env) (hconst : (M.prog.nodes v).kind = .const a) :
    let P := M.prog; let fx := krivEnvTree P v env; let sigma := krivSubst P fx fx (argTreeAt P c.args)
    (encKTree M c).term = (Term.app (.marked v)
      (xVarList P ++ yVarList P.levelBound 0 (P.nodes v).ty.argTys)).subst sigma := by
  intro P fx sigma; have hinvs := kriv_const_wf_invs M hc hhead hconst
  rw [encKTree_term_eq M hc hhead, Term.subst_app, List.map_append,
      subst_xVarList_gen P sigma fx (krivSubst_xVar P fx fx (argTreeAt P c.args)),
      subst_yVarList_zero P fx fx c.args (P.nodes v).ty.argTys
        (by rw [hinvs.2.2.2.1, List.length_replicate, hinvs.2.2.2.2.2])]

/-- Forward AOTPS simulation step for `krivConst1Rule` (`.const a` dispatch). -/
theorem kriv_step_fwd_const1 {Gamma Q : Type} [FinAlpha Gamma] [FinAlpha Q] [DecidableEq Gamma]
    (M : KM Gamma Q) {c : AnnotatedKAMState M.prog Q} {v : Fin M.prog.numNodes}
    {env : List (KClosure M.prog)} {a : Gamma} (tIdx : Fin M.ata.trans.length)
    (hc : c.WellFormed) (hhead : c.head = .mk v env) (hconst : (M.prog.nodes v).kind = .const a)
    (hsym : (M.ata.trans[tIdx.1]'tIdx.isLt).sym = a) (hst : (M.ata.trans[tIdx.1]'tIdx.isLt).state = c.ctrl) :
    StepCfg (krivToAOTPS M) (encKCfg M c) ((krivConst1Rule M v tIdx).dst.map (fun q => (q, encKTree M c))) := by
  have hrl_in : Membership.mem (krivToAOTPS M).rules (krivConst1Rule M v tIdx) := by
    unfold krivToAOTPS; dsimp only; rw [List.mem_flatMap]; refine Exists.intro v (And.intro (mem_finPosList v) ?_)
    dsimp only [krivNodeRules]; rw [hconst, List.mem_flatMap]
    exact Exists.intro tIdx (And.intro (mem_finPosList tIdx) (by rw [decide_eq_true hsym]; exact List.mem_cons_self ..))
  exact krivShallow_fwd M hc hhead (krivConst1Rule M v tIdx) hrl_in (congrArg KCtrl.ctrl hst) rfl
    (krivConstShallow_rhs_eq M hc hhead hconst)

/-- Forward AOTPS simulation step for `krivConst2ZeroRule` when child state list `i` is empty. -/
theorem kriv_step_fwd_const2Zero {Gamma Q : Type} [FinAlpha Gamma] [FinAlpha Q] [DecidableEq Gamma]
    (M : KM Gamma Q) {c : AnnotatedKAMState M.prog Q} {v : Fin M.prog.numNodes}
    {env : List (KClosure M.prog)} {a : Gamma} (tIdx : Fin M.ata.trans.length)
    (i : Fin (M.prog.gammaRank (M.ata.trans[tIdx.1]'tIdx.isLt).sym))
    (hc : c.WellFormed) (hhead : c.head = .mk v env) (hconst : (M.prog.nodes v).kind = .const a)
    (hsym : (M.ata.trans[tIdx.1]'tIdx.isLt).sym = a) (hempty : (kmChildStates M tIdx i).isEmpty = true) :
    StepCfg (krivToAOTPS M) (.wait tIdx (finToMaxRank M (M.ata.trans[tIdx.1]'tIdx.isLt).sym i), encKTree M c)
      [(.acc, encKTree M c)] := by
  have hrl_in : Membership.mem (krivToAOTPS M).rules (krivConst2ZeroRule M v tIdx i) := by
    unfold krivToAOTPS; dsimp only; rw [List.mem_flatMap]; refine Exists.intro v (And.intro (mem_finPosList v) ?_)
    dsimp only [krivNodeRules]; rw [hconst, List.mem_flatMap]
    refine Exists.intro tIdx (And.intro (mem_finPosList tIdx) ?_)
    rw [decide_eq_true hsym]
    refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr (Exists.intro i (And.intro (mem_finPosList i) ?_)))
    rw [hempty]; exact List.mem_singleton.mpr rfl
  exact krivShallow_fwd M hc hhead (krivConst2ZeroRule M v tIdx i) hrl_in rfl rfl
    (krivConstShallow_rhs_eq M hc hhead hconst)

/-- Forward AOTPS simulation step for `krivConst2LookRule` projecting argument `i` of a `.const a` node. -/
theorem kriv_step_fwd_const2Look {Gamma Q : Type} [FinAlpha Gamma] [FinAlpha Q] [DecidableEq Gamma]
    (M : KM Gamma Q) {c : AnnotatedKAMState M.prog Q} {v : Fin M.prog.numNodes}
    {env : List (KClosure M.prog)} {a : Gamma} (tIdx : Fin M.ata.trans.length)
    (i : Fin (M.prog.gammaRank (M.ata.trans[tIdx.1]'tIdx.isLt).sym))
    (hc : c.WellFormed) (hhead : c.head = .mk v env) (hconst : (M.prog.nodes v).kind = .const a)
    (hsym : (M.ata.trans[tIdx.1]'tIdx.isLt).sym = a) (hnonempty : (kmChildStates M tIdx i).isEmpty = false) :
    let hi_args : i.1 < c.args.length := by
      have hinvs := kriv_const_wf_invs M hc hhead hconst; rw [hinvs.2.2.2.2.2, <- hsym]; exact i.isLt
    StepCfg (krivToAOTPS M) (.wait tIdx (finToMaxRank M (M.ata.trans[tIdx.1]'tIdx.isLt).sym i), encKTree M c)
      ((kmChildStates M tIdx i).map (fun q => encKCfg M (AnnotatedKAMState.mk q (c.args[i.1]'hi_args) []))) := by
  intro hi_args; let P := M.prog; have hinvs := kriv_const_wf_invs M hc hhead hconst
  have hrel := hinvs.2.2.2.2.1; have hlen_args := hinvs.2.2.2.2.2
  have harg_val : KClosure.Valid P KTy.base (c.args[i.1]'hi_args) :=
    match listRel_mem_right hrel (List.getElem_mem hi_args) with
    | Exists.intro _ (And.intro hmem1 hmem2) => by cases (List.mem_replicate.mp hmem1).2; exact hmem2
  match harg_eq : c.args[i.1]'hi_args with
  | .mk u env_u =>
    have harg_inv := kclosureValid_mk_inv (by have h1 := harg_val; rw [harg_eq] at h1; exact h1)
    have hrl_in : Membership.mem (krivToAOTPS M).rules (krivConst2LookRule M v tIdx i u) := by
      unfold krivToAOTPS; dsimp only; rw [List.mem_flatMap]; refine Exists.intro v (And.intro (mem_finPosList v) ?_)
      dsimp only [krivNodeRules]; rw [hconst, List.mem_flatMap]
      refine Exists.intro tIdx (And.intro (mem_finPosList tIdx) ?_); rw [decide_eq_true hsym]
      refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr (Exists.intro i (And.intro (mem_finPosList i) ?_)))
      simp only [hnonempty, Bool.false_eq_true, ite_false, List.mem_flatMap]
      refine Exists.intro u (And.intro (mem_finPosList u) ?_)
      rw [decide_eq_true harg_inv.1]; exact List.mem_singleton.mpr rfl
    let fx := krivEnvTree P u env_u; let fz := krivEnvTree P v env; let sigma := krivSubst P fx fz (argTreeAt P c.args)
    let k := P.gammaRank (M.ata.trans[tIdx.1]'tIdx.isLt).sym
    have hgs : GroundSubstOn (krivOrdSym P) (krivConst2LookRule M v tIdx i u).lhs.toTerm.hasVar sigma := by
      intro ov hov
      have hbase_lt : KTy.base.level < P.levelBound := Nat.lt_of_lt_of_le (by decide : KTy.base.level < 1) P.level_pos
      have hrel' : ListRel (fun ty c' => KClosure.Valid P ty c' /\ ty.level < P.levelBound)
          (List.replicate k KTy.base) c.args := by
        dsimp only [k]; rw [hsym]
        exact listRel_valid_level_lt P (fun ty hty => by rw [(List.mem_replicate.mp hty).2]; exact hbase_lt) hrel
      cases mem_deep_hasVar hov with
      | inl hov_l =>
        rw [List.flatMap_append, List.mem_append] at hov_l
        cases hov_l with
        | inl hov_z =>
          exact groundSubstOn_finVar_map P sigma (zVar P) fz (krivSubst_zVar P fx fz (argTreeAt P c.args))
            (fun j => by dsimp only [fz, krivEnvTree]; rw [hinvs.1]; exact encBotTree_order P j)
            (finPosList P.numVars) ov hov_z
        | inr hov_yp =>
          have hk_split : k = i.1 + (k - i.1) := (Nat.add_sub_of_le (Nat.le_of_lt i.isLt)).symm
          have hrel_full : ListRel (fun ty c' => KClosure.Valid P ty c' /\ ty.level < P.levelBound)
              (List.replicate i.1 KTy.base ++ List.replicate (k - i.1) KTy.base) c.args := by
            rw [<- list_replicate_add, <- hk_split]; exact hrel'
          have hmem_full : Membership.mem ((yVarList P.levelBound (Sigma := KSym P) 0
              (List.replicate i.1 KTy.base ++ List.replicate (k - i.1) KTy.base)).flatMap Term.varList) ov := by
            rw [yVarList_append P.levelBound (Sigma := KSym P) (List.replicate i.1 KTy.base) _ 0,
                List.flatMap_append, List.mem_append]; exact Or.inl hov_yp
          exact groundSubstOn_yVarList_drop P fx fz c.args
            (List.replicate i.1 KTy.base ++ List.replicate (k - i.1) KTy.base) 0
            (by simpa only [List.drop_zero] using hrel_full) ov hmem_full
      | inr hov_r =>
        cases hov_r with
        | inl hov_m =>
          exact groundSubstOn_finVar_map P sigma (xVar P) fx (krivSubst_xVar P fx fz (argTreeAt P c.args))
            (krivEnvTree_order P u env_u harg_inv.2) (finPosList P.numVars) ov hov_m
        | inr hov_ys =>
          have hsplit := listRel_take_replicate (i.1 + 1) (k - (i.1 + 1)) c.args
            (by rw [Nat.add_sub_of_le i.isLt]; exact hrel')
          exact groundSubstOn_yVarList_drop P fx fz c.args (List.replicate (k - (i.1 + 1)) KTy.base) (i.1 + 1)
            hsplit.2 ov hov_ys
    have hlhs : (encKTree M c).term = (krivConst2LookRule M v tIdx i u).lhs.toTerm.subst sigma := by
      rw [encKTree_term_eq M hc hhead]; dsimp only [krivConst2LookRule, RuleLHS.toTerm, zVarList, P]
      simp only [Term.subst_app, List.map_append, List.map_cons, List.map_nil]
      have hk_a : k = M.prog.gammaRank a := congrArg M.prog.gammaRank hsym
      rw [subst_finVar_map P sigma (zVar P) fz (krivSubst_zVar P fx fz (argTreeAt P c.args)),
          subst_xVarList_gen P sigma fx (krivSubst_xVar P fx fz (argTreeAt P c.args)),
          subst_yVarList_take P fx fz c.args i.1 (Nat.le_of_lt hi_args),
          subst_yVarList_drop P fx fz c.args (List.replicate (k - (i.1 + 1)) KTy.base) (i.1 + 1)
              (by rw [List.length_replicate, List.length_drop, hlen_args, <- hk_a])]
      let P := M.prog; have hmid : Term.app (.unmarked u) (((finPosList P.numVars).map fx).map GTree.term) =
          (encKClosure P (c.args[i.1]'hi_args)).term := by
        rw [harg_eq, encKClosure_mk]; dsimp only [GTree.mkApp]; rw [encEnvChildren_eq_map_krivEnvTree]
      rw [hmid]
      have hargs_split : c.args = c.args.take i.1 ++ [c.args[i.1]'hi_args] ++ c.args.drop (i.1 + 1) := by
        rw [List.append_assoc, List.cons_append, List.nil_append,
            <- List.drop_eq_getElem_cons hi_args, List.take_append_drop]
      conv => lhs; rw [hargs_split]; repeat rw [List.map_append]
      rw [List.append_assoc, List.append_assoc, List.append_assoc]; rfl
    have harg_wf : forall q : Q, (AnnotatedKAMState.mk q (c.args[i.1]'hi_args) []).WellFormed :=
      fun q => Exists.intro KTy.base (And.intro harg_val ListRel.nil)
    let baseTree := encKTree M (AnnotatedKAMState.mk M.ata.trans[tIdx.1].state (c.args[i.1]'hi_args) [])
    have hbase_term : baseTree.term = (krivConst2LookRule M v tIdx i u).rhs.subst sigma := by
      rw [encKTree_term_eq M (harg_wf M.ata.trans[tIdx.1].state) harg_eq]; dsimp only [krivConst2LookRule]
      rw [Term.subst_app, subst_xVarList_gen P sigma fx (krivSubst_xVar P fx fz (argTreeAt P c.args))]
      simp only [List.map_nil, List.append_nil]; rfl
    have hd_map : (kmChildStates M tIdx i).map (fun q => encKCfg M (AnnotatedKAMState.mk q (c.args[i.1]'hi_args) [])) =
        (krivConst2LookRule M v tIdx i u).dst.map (fun q => (q, baseTree)) := by
      dsimp only [krivConst2LookRule]; rw [List.map_map]
      refine List.map_congr_left (fun q _ => congrArg (fun gt => (KCtrl.ctrl q, gt)) (GTree.ext ?_))
      rw [encKTree_term_eq M (harg_wf q) harg_eq, encKTree_term_eq M (harg_wf M.ata.trans[tIdx.1].state) harg_eq]
    exact Exists.intro (krivConst2LookRule M v tIdx i u) (And.intro hrl_in (And.intro rfl
      (Exists.intro sigma (And.intro hgs (And.intro hlhs (Exists.intro baseTree (And.intro hbase_term
        (by dsimp only [krivToAOTPS]; simpa only [harg_eq] using hd_map))))))))

private theorem krivNodeRules_lhs_root {Gamma Q : Type} [FinAlpha Gamma] [FinAlpha Q] [DecidableEq Gamma]
    (M : KM Gamma Q) (v' : Fin M.prog.numNodes)
    {rl : AOTPSRule (krivOrdSym M.prog) (KCtrl Q M.ata.trans.length (kmMaxRank M))}
    (hrl : Membership.mem (krivNodeRules M v') rl) :
    Exists (fun ts : List (Term (KSym M.prog) OVar) => rl.lhs.toTerm = Term.app (.marked v') ts) := by
  dsimp only [krivNodeRules] at hrl
  cases hk : (M.prog.nodes v').kind with
  | var _ =>
      rw [hk, List.mem_flatMap] at hrl
      match hrl with
      | Exists.intro _ (And.intro _ hp) =>
          rw [List.mem_flatMap] at hp
          match hp with
          | Exists.intro u (And.intro _ hu) =>
            cases hdec : decide ((M.prog.nodes u).ty = (M.prog.nodes v').ty) with
            | false => rw [hdec] at hu; cases hu
            | true => rw [hdec] at hu; rw [List.mem_singleton.mp hu]; exact Exists.intro _ rfl
  | app _ _ | fix _ | lam _ _ =>
    rw [hk, List.mem_map] at hrl
    match hrl with | Exists.intro _ (And.intro _ hp) => rw [<- hp]; exact Exists.intro _ rfl
  | const a =>
    rw [hk, List.mem_flatMap] at hrl
    match hrl with
    | Exists.intro tIdx (And.intro _ ht) =>
      cases hdec : decide ((M.ata.trans[tIdx.1]'tIdx.isLt).sym = a) with
      | false => rw [hdec] at ht; cases ht
      | true =>
        rw [hdec] at ht
        cases ht with
        | head => exact Exists.intro _ rfl
        | tail _ ht2 =>
          match List.mem_flatMap.mp ht2 with
          | Exists.intro i (And.intro _ hi) =>
            cases hemp : (kmChildStates M tIdx i).isEmpty with
            | true => rw [hemp] at hi; rw [List.mem_singleton.mp hi]; exact Exists.intro _ rfl
            | false =>
              simp only [hemp, Bool.false_eq_true, ite_false, List.mem_flatMap] at hi
              match hi with
              | Exists.intro u (And.intro _ hu) =>
                cases hdu : decide ((M.prog.nodes u).ty = KTy.base) with
                | false => rw [hdu] at hu; cases hu
                | true => rw [hdu] at hu; rw [List.mem_singleton.mp hu]; exact Exists.intro _ rfl

private theorem kriv_rule_at_node {Gamma Q : Type} [FinAlpha Gamma] [FinAlpha Q] [DecidableEq Gamma]
    (M : KM Gamma Q) {c : AnnotatedKAMState M.prog Q} {v : Fin M.prog.numNodes} {env : List (KClosure M.prog)}
    (rl : AOTPSRule (krivOrdSym M.prog) (KCtrl Q M.ata.trans.length (kmMaxRank M)))
    {sigma : Subst (KSym M.prog) OVar} (hc : c.WellFormed) (hhead : c.head = .mk v env)
    (hrl : Membership.mem (krivToAOTPS M).rules rl) (hlhs : (encKTree M c).term = rl.lhs.toTerm.subst sigma) :
    Membership.mem (krivNodeRules M v) rl := by
  match List.mem_flatMap.mp (by exact hrl :
      Membership.mem ((finPosList M.prog.numNodes).flatMap (krivNodeRules M)) rl) with
  | Exists.intro v' (And.intro _ hv') =>
    match krivNodeRules_lhs_root M v' hv' with
    | Exists.intro _ hrt =>
      rw [encKTree_term_eq M hc hhead, hrt, Term.subst_app] at hlhs
      rw [KSym.marked.inj (Term.app.inj hlhs).1]; exact hv'

private theorem subst_xVarList_inv {Gamma : Type} (P : KProg Gamma) (sigma : Subst (KSym P) OVar)
    (f : Fin P.numVars -> GTree (krivOrdSym P))
    (heq : (xVarList P).map (Term.subst sigma) = ((finPosList P.numVars).map f).map GTree.term)
    (j : Fin P.numVars) : sigma (xVar P j) = (f j).term := by
  have heq1 : (xVarList P).map (Term.subst sigma) = (finPosList P.numVars).map (fun k => sigma (xVar P k)) := by
    unfold xVarList; rw [List.map_map]; exact List.map_congr_left (fun k _ => Term.subst_var sigma (xVar P k))
  rw [heq1, List.map_map] at heq
  exact map_finPosList_inj P.numVars (fun k => sigma (xVar P k)) (fun k => (f k).term) heq j

private theorem krivShallowLhs_match_inv {Gamma Q : Type} [FinAlpha Gamma] (M : KM Gamma Q)
    {c : AnnotatedKAMState M.prog Q} {v : Fin M.prog.numNodes} {env : List (KClosure M.prog)}
    {alpha : KTy} (hc : c.WellFormed) (hhead : c.head = .mk v env)
    (_hval : KClosure.Valid M.prog alpha (.mk v env)) (_hrel : ListRel (KClosure.Valid M.prog) alpha.argTys c.args)
    (sigma : Subst (KSym M.prog) OVar) (hlhs : (encKTree M c).term = (krivShallowLhs M.prog v).toTerm.subst sigma) :
    (forall j : Fin M.prog.numVars, sigma (xVar M.prog j) = (krivEnvTree M.prog v env j).term) /\
    (yVarList M.prog.levelBound 0 (M.prog.nodes v).ty.argTys).map (Term.subst sigma) =
      (c.args.map (encKClosure M.prog)).map GTree.term := by
  let P := M.prog; rw [encKTree_term_eq M hc hhead] at hlhs; dsimp only [krivShallowLhs, RuleLHS.toTerm] at hlhs
  rw [Term.subst_app, List.map_append] at hlhs
  have hxlen : (xVarList P).length = P.numVars := by dsimp only [xVarList]; rw [List.length_map, finPosList_length]
  have hlen : (((finPosList P.numVars).map (krivEnvTree P v env)).map GTree.term).length =
      ((xVarList P).map (Term.subst sigma)).length := by
    rw [List.length_map, List.length_map, finPosList_length, List.length_map, hxlen]
  have hsp := List.append_inj (Term.app.inj hlhs).2 hlen
  exact And.intro (subst_xVarList_inv P sigma (krivEnvTree P v env) hsp.1.symm) hsp.2.symm

/-- Backward step inversion at an encoded Krivine configuration `encKCfg M c` (`c.WellFormed`). -/
theorem kriv_step_bwd {Gamma Q : Type} [FinAlpha Gamma] [FinAlpha Q] [DecidableEq Gamma]
    (M : KM Gamma Q) {c : AnnotatedKAMState M.prog Q}
    {U' : List (AOTPSConfig (krivOrdSym M.prog) (KCtrl Q M.ata.trans.length (kmMaxRank M)))}
    (hc : c.WellFormed) (hstep : StepCfg (krivToAOTPS M) (encKCfg M c) U') :
    Exists (fun d : AnnotatedKAMState M.prog Q => KMStep M c [d] /\ U' = [encKCfg M d]) \/
    Exists (fun tIdx : Fin M.ata.trans.length => Exists (fun a : Gamma =>
      (M.prog.nodes c.head.node).kind = .const a /\ (M.ata.trans[tIdx.1]'tIdx.isLt).sym = a /\
      (M.ata.trans[tIdx.1]'tIdx.isLt).state = c.ctrl /\
      U' = (krivConst1Rule M c.head.node tIdx).dst.map (fun q => (q, encKTree M c)))) := by
  match hc with
  | Exists.intro alpha (And.intro hval hrel) =>
    cases hhead : c.head with
    | mk v env =>
      have hc' : c.WellFormed := hc; rw [hhead] at hval; have hinv := kclosureValid_mk_inv hval
      match hstep with
      | Exists.intro rl (And.intro hrl_in (And.intro hsrc
          (Exists.intro sigma (And.intro _ (And.intro hlhs (Exists.intro u (And.intro hu hU'))))))) =>
        let rl0 : AOTPSRule (krivOrdSym M.prog) (KCtrl Q M.ata.trans.length (kmMaxRank M)) :=
          AOTPSRule.mk rl.src rl.lhs rl.dst rl.rhs
        have hrl_v := kriv_rule_at_node M rl0 hc' hhead (by exact hrl_in) hlhs
        have hsrc0 : rl0.src = KCtrl.ctrl c.ctrl := hsrc
        have hlhs0 : (encKTree M c).term = rl0.lhs.toTerm.subst sigma := hlhs
        have hu0 : u.term = rl0.rhs.subst sigma := hu; have hU0 : U' = rl0.dst.map (fun q => (q, u)) := hU'
        dsimp only [krivNodeRules] at hrl_v
        cases hk : (M.prog.nodes v).kind with
              | var x =>
                  rw [hk] at hrl_v; dsimp only at hrl_v; rw [List.mem_flatMap] at hrl_v
                  match hrl_v with
                  | Exists.intro _ (And.intro _ hp) =>
                      rw [List.mem_flatMap] at hp
                      match hp with
                      | Exists.intro u0 (And.intro _ hu0_mem) =>
                          cases hdec : decide ((M.prog.nodes u0).ty = (M.prog.nodes v).ty) with
                          | false => rw [hdec] at hu0_mem; cases hu0_mem
                          | true =>
                            rw [hdec] at hu0_mem; rw [List.mem_singleton.mp hu0_mem] at hsrc0 hlhs0 hu0 hU0
                            dsimp only [krivVarRule] at hsrc0 hlhs0 hu0 hU0
                            rw [encKTree_term_eq M hc' hhead] at hlhs0; dsimp only [RuleLHS.toTerm] at hlhs0
                            rw [Term.subst_app] at hlhs0; repeat rw [List.map_append] at hlhs0
                            rw [List.map_cons, List.map_nil, Term.subst_app,
                              List.append_assoc, List.singleton_append] at hlhs0
                            have hkids := (Term.app.inj hlhs0).2
                            rw [finPosList_split M.prog.numVars x, List.append_assoc] at hkids
                            repeat rw [List.map_append] at hkids
                            rw [List.append_assoc] at hkids
                            have hlen_l : ((finLeft M.prog.numVars x).map (krivEnvTree M.prog v env) |>.map
                                GTree.term).length = ((finLeft M.prog.numVars x).map
                                (fun j => Term.var (zVar M.prog j)) |>.map (Term.subst sigma)).length := by
                              repeat rw [List.length_map]
                            have hsp1 := (List.append_inj hkids hlen_l).2
                            simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hsp1
                            have hmid := (List.cons.inj hsp1).1
                            have hlen_r : ((finRight M.prog.numVars x).map (krivEnvTree M.prog v env) |>.map
                                GTree.term).length = ((finRight M.prog.numVars x).map
                                (fun j => Term.var (zVar M.prog j)) |>.map (Term.subst sigma)).length := by
                              repeat rw [List.length_map]
                            have hy_eq := (List.append_inj (List.cons.inj hsp1).2 hlen_r).2.symm
                            have hmem_x : Membership.mem (freeVarsList M.prog v) x :=
                              (mem_freeVarsList_iff M.prog v x).mpr
                                (by rw [(M.prog.var_wf v x hk).2 x]; exact beq_self_eq_true x)
                            match lookupKEnv_some_of_mem hinv.2.length_eq hmem_x with
                            | Exists.intro cl hlu =>
                              let d := AnnotatedKAMState.mk c.ctrl cl c.args
                              have hkms : KMStep M c [d] := by
                                dsimp only [KMStep]; rw [hhead]; dsimp only; rw [hk]
                                exact Exists.intro cl (And.intro hlu rfl)
                              have hd := kmStep_wellFormed M hc' hkms d (List.mem_singleton.mpr rfl)
                              match hcl : cl with
                              | .mk u_cl env_cl =>
                                have hmid' : (encKClosure M.prog (.mk u_cl env_cl)).term =
                                    Term.app (.unmarked u0) ((xVarList M.prog).map (Term.subst sigma)) := by
                                  rw [<- hcl, <- hmid]; dsimp only [krivEnvTree]; rw [hlu]; dsimp only; rw [hcl]
                                rw [encKClosure_mk] at hmid'; dsimp only [GTree.mkApp] at hmid'
                                have hu0_eq := KSym.unmarked.inj (Term.app.inj hmid').1; subst hu0_eq
                                have hu_eq : u = encKTree M d := GTree.ext (by
                                  rw [hu0, Term.subst_app, List.map_append, (Term.app.inj hmid').2.symm, hy_eq,
                                      encKTree_term_eq M hd hcl, encEnvChildren_eq_map_krivEnvTree])
                                refine Or.inl (Exists.intro d (And.intro hkms ?_))
                                rw [hU0, List.map_singleton, KCtrl.ctrl.inj hsrc0, hu_eq]; rfl
              | app fn arg =>
                rw [hk] at hrl_v; dsimp only at hrl_v; rw [List.mem_map] at hrl_v
                match hrl_v with
                | Exists.intro _ (And.intro _ hp) =>
                  rw [<- hp] at hsrc0 hlhs0 hu0 hU0; dsimp only [krivAppRule] at hsrc0 hlhs0 hu0 hU0
                  have hm := krivShallowLhs_match_inv M hc' hhead hval hrel sigma hlhs0
                  let envFn := restrictKEnv M.prog (freeVarsList M.prog fn) (freeVarsList M.prog v) env
                  let envArg := restrictKEnv M.prog (freeVarsList M.prog arg) (freeVarsList M.prog v) env
                  let d := AnnotatedKAMState.mk c.ctrl (.mk fn envFn) (.mk arg envArg :: c.args)
                  have hkms : KMStep M c [d] := by dsimp only [KMStep]; rw [hhead]; dsimp only; rw [hk]
                  have hd := kmStep_wellFormed M hc' hkms d (List.mem_singleton.mpr rfl)
                  have hu_eq : u = encKTree M d := GTree.ext (by
                    rw [hu0]; simp only [Term.subst_app, List.map_append, List.map_cons,
                      List.append_assoc, List.cons_append, List.nil_append]
                    rw [hm.2, subst_restrictXVars_eq M.prog v fn env hinv.2 sigma hm.1
                          (fun j hj => by rw [(M.prog.app_wf v fn arg hk).2.2.2.1 j, hj]; rfl),
                        subst_restrictXVars_eq M.prog v arg env hinv.2 sigma hm.1
                          (fun j hj => by rw [(M.prog.app_wf v fn arg hk).2.2.2.1 j, hj, Bool.or_true]),
                        encKTree_term_eq M hd rfl, encEnvChildren_eq_map_krivEnvTree]
                    dsimp only [d]; repeat rw [List.map_cons]
                    have harg_enc : (encKClosure M.prog (.mk arg envArg)).term = Term.app (.unmarked arg)
                        ((encEnvChildren M.prog arg (envArg.map (encKClosure M.prog))).map GTree.term) := by
                      rw [encKClosure_mk]; rfl
                    rw [harg_enc])
                  refine Or.inl (Exists.intro d (And.intro hkms ?_))
                  rw [hU0, List.map_singleton, KCtrl.ctrl.inj hsrc0, hu_eq]; rfl
              | fix body =>
                rw [hk] at hrl_v; dsimp only at hrl_v; rw [List.mem_map] at hrl_v
                match hrl_v with
                | Exists.intro _ (And.intro _ hp) =>
                  rw [<- hp] at hsrc0 hlhs0 hu0 hU0; dsimp only [krivFixRule] at hsrc0 hlhs0 hu0 hU0
                  have hm := krivShallowLhs_match_inv M hc' hhead hval hrel sigma hlhs0
                  let d := AnnotatedKAMState.mk c.ctrl (.mk body env) (c.head :: c.args)
                  have hkms : KMStep M c [d] := by dsimp only [KMStep, d]; rw [hhead]; dsimp only; rw [hk]
                  have hd := kmStep_wellFormed M hc' hkms d (List.mem_singleton.mpr rfl)
                  have hfvs_eq : freeVarsList M.prog body = freeVarsList M.prog v := by
                    unfold freeVarsList; exact List.filter_congr (fun j _ => by rw [(M.prog.fix_wf v body hk).2.2.1 j])
                  have hu_eq : u = encKTree M d := GTree.ext (by
                    rw [hu0]; simp only [Term.subst_app, List.map_append, List.map_cons,
                      List.append_assoc, List.cons_append, List.nil_append]
                    rw [subst_xVarList_gen M.prog sigma (krivEnvTree M.prog v env) hm.1, hm.2,
                        encKTree_term_eq M hd rfl, List.map_cons, List.map_cons]
                    have hbody_env : (finPosList M.prog.numVars).map (krivEnvTree M.prog body env) =
                        (finPosList M.prog.numVars).map (krivEnvTree M.prog v env) :=
                      List.map_congr_left (fun j _ => by dsimp only [krivEnvTree]; rw [hfvs_eq])
                    have hhead_enc : (encKClosure M.prog c.head).term = Term.app (.unmarked v)
                        (((finPosList M.prog.numVars).map (krivEnvTree M.prog v env)).map GTree.term) := by
                      rw [hhead, encKClosure_mk]; dsimp only [GTree.mkApp]; rw [encEnvChildren_eq_map_krivEnvTree]
                    rw [hbody_env, hhead_enc])
                  refine Or.inl (Exists.intro d (And.intro hkms ?_))
                  rw [hU0, List.map_singleton, KCtrl.ctrl.inj hsrc0, hu_eq]; rfl
              | lam x body =>
                  rw [hk] at hrl_v; dsimp only at hrl_v; rw [List.mem_map] at hrl_v
                  match hrl_v with
                  | Exists.intro _ (And.intro _ hp) =>
                      rw [<- hp] at hsrc0 hlhs0 hu0 hU0; dsimp only [krivAbsRule] at hsrc0 hlhs0 hu0 hU0
                      have hm := krivShallowLhs_match_inv M hc' hhead hval hrel sigma hlhs0
                      cases hargs : c.args with
                      | nil => rw [hargs, <- hinv.1, (M.prog.lam_wf v x body hk).2.1] at hrel; cases hrel
                      | cons c0 rest =>
                          rw [hargs] at hm; have hy_lam := hm.2
                          rw [yVarList_lam M.prog v body x hk, List.map_cons, Term.subst_var,
                              List.map_cons, List.map_cons] at hy_lam
                          let env' := restrictKEnv M.prog (freeVarsList M.prog body)
                            (x :: freeVarsList M.prog v) (c0 :: env)
                          let d := AnnotatedKAMState.mk c.ctrl (.mk body env') rest
                          have hkms : KMStep M c [d] := by
                            dsimp only [KMStep]; rw [hhead]; dsimp only; rw [hk, hargs]
                          have hd := kmStep_wellFormed M hc' hkms d (List.mem_singleton.mpr rfl)
                          have hu_eq : u = encKTree M d := GTree.ext (by
                            rw [hu0, Term.subst_app, List.map_append, (List.cons.inj hy_lam).2,
                                subst_absXVars_eq M.prog v body x env c0 hinv.2 hk sigma hm.1
                                  (List.cons.inj hy_lam).1,
                                encKTree_term_eq M hd rfl, encEnvChildren_eq_map_krivEnvTree])
                          refine Or.inl (Exists.intro d (And.intro hkms ?_))
                          rw [hU0, List.map_singleton, KCtrl.ctrl.inj hsrc0, hu_eq]; rfl
              | const a =>
                  rw [hk] at hrl_v; dsimp only at hrl_v; rw [List.mem_flatMap] at hrl_v
                  match hrl_v with
                  | Exists.intro tIdx (And.intro _ ht) =>
                    cases hdec : decide ((M.ata.trans[tIdx.1]'tIdx.isLt).sym = a) with
                    | false => rw [hdec] at ht; cases ht
                    | true =>
                      rw [hdec] at ht
                      cases List.mem_cons.mp ht with
                      | inl hrl_eq =>
                        rw [hrl_eq] at hsrc0 hlhs0 hu0 hU0; dsimp only [krivConst1Rule] at hsrc0 hlhs0 hu0 hU0
                        have hu_eq : u = encKTree M c := GTree.ext (hu0.trans hlhs0.symm)
                        refine Or.inr (Exists.intro tIdx (Exists.intro a (And.intro
                          (by dsimp only [KClosure.node]; exact hk) (And.intro (of_decide_eq_true hdec)
                            (And.intro (KCtrl.ctrl.inj hsrc0) (by rw [hU0, hu_eq]; rfl))))))
                      | inr ht2 =>
                        match List.mem_flatMap.mp ht2 with
                        | Exists.intro i (And.intro _ hi) =>
                          cases hemp : (kmChildStates M tIdx i).isEmpty with
                          | true => rw [hemp] at hi; rw [List.mem_singleton.mp hi] at hsrc0; cases hsrc0
                          | false =>
                            simp only [hemp, Bool.false_eq_true, ite_false, List.mem_flatMap] at hi
                            match hi with
                            | Exists.intro u0 (And.intro _ hu0_mem) =>
                              cases hdu : decide ((M.prog.nodes u0).ty = KTy.base) with
                              | false => rw [hdu] at hu0_mem; cases hu0_mem
                              | true => rw [hdu] at hu0_mem; rw [List.mem_singleton.mp hu0_mem] at hsrc0; cases hsrc0

/-- Backward step inversion from a `.wait tIdx _` state on a well-formed `.const a` configuration. -/
theorem kriv_wait_step_bwd {Gamma Q : Type} [FinAlpha Gamma] [FinAlpha Q] [DecidableEq Gamma]
    (M : KM Gamma Q) {c : AnnotatedKAMState M.prog Q} {a : Gamma} (tIdx : Fin M.ata.trans.length)
    (i : Fin (M.prog.gammaRank (M.ata.trans[tIdx.1]'tIdx.isLt).sym))
    {U' : List (AOTPSConfig (krivOrdSym M.prog) (KCtrl Q M.ata.trans.length (kmMaxRank M)))}
    (hc : c.WellFormed) (hconst : (M.prog.nodes c.head.node).kind = .const a)
    (hsym : (M.ata.trans[tIdx.1]'tIdx.isLt).sym = a)
    (hstep : StepCfg (krivToAOTPS M)
      (.wait tIdx (finToMaxRank M (M.ata.trans[tIdx.1]'tIdx.isLt).sym i), encKTree M c) U') :
    ((kmChildStates M tIdx i).isEmpty = true /\ U' = [(.acc, encKTree M c)]) \/
    ((kmChildStates M tIdx i).isEmpty = false /\
      Exists (fun hi : i.1 < c.args.length =>
        U' = (kmChildStates M tIdx i).map (fun q => encKCfg M (AnnotatedKAMState.mk q (c.args[i.1]'hi) [])))) := by
  match hc with
  | Exists.intro _ (And.intro _ _) =>
    cases hhead : c.head with
    | mk v env =>
      have hc' : c.WellFormed := hc
      have hconst' : (M.prog.nodes v).kind = .const a := by rw [<- (by rw [hhead]; rfl : c.head.node = v)]; exact hconst
      have hinvs := kriv_const_wf_invs M hc' hhead hconst'
      match hstep with
      | Exists.intro rl (And.intro hrl_in (And.intro hsrc
          (Exists.intro sigma (And.intro _ (And.intro hlhs (Exists.intro u (And.intro hu hU'))))))) =>
        let rl0 : AOTPSRule (krivOrdSym M.prog) (KCtrl Q M.ata.trans.length (kmMaxRank M)) :=
          AOTPSRule.mk rl.src rl.lhs rl.dst rl.rhs
        have hrl_v := kriv_rule_at_node M rl0 hc' hhead (by exact hrl_in) hlhs
        have hsrc0 : rl0.src = .wait tIdx (finToMaxRank M (M.ata.trans[tIdx.1]'tIdx.isLt).sym i) := hsrc
        have hlhs0 : (encKTree M c).term = rl0.lhs.toTerm.subst sigma := hlhs
        have hu0 : u.term = rl0.rhs.subst sigma := hu; have hU0 : U' = rl0.dst.map (fun q => (q, u)) := hU'
        dsimp only [krivNodeRules] at hrl_v; rw [hconst'] at hrl_v; dsimp only at hrl_v; rw [List.mem_flatMap] at hrl_v
        match hrl_v with
        | Exists.intro tIdx' (And.intro _ ht) =>
          cases hdec : decide ((M.ata.trans[tIdx'.1]'tIdx'.isLt).sym = a) with
          | false => rw [hdec] at ht; cases ht
          | true =>
            rw [hdec] at ht
            cases List.mem_cons.mp ht with
            | inl hrl_eq => rw [hrl_eq] at hsrc0; cases hsrc0
            | inr ht2 =>
              match List.mem_flatMap.mp ht2 with
              | Exists.intro i' (And.intro _ hi') =>
                have hw_eq : forall (lhs : RuleLHS (KSym M.prog)) (rhs : Term (KSym M.prog) OVar) (dst : List _),
                    rl0 = { src := .wait tIdx' (finToMaxRank M _ i'), lhs := lhs, dst := dst, rhs := rhs } ->
                    tIdx' = tIdx /\ i'.1 = i.1 := by
                  intro _ _ _ hreq; have hs1 := hsrc0; rw [hreq] at hs1; have hwait := KCtrl.wait.inj hs1
                  have hwt := hwait.1; subst hwt; exact And.intro rfl (congrArg (@Fin.val (kmMaxRank M)) hwait.2)
                cases hemp : (kmChildStates M tIdx' i').isEmpty with
                | true =>
                  rw [hemp] at hi'; have hrl_eq := List.mem_singleton.mp hi'
                  have hpair := hw_eq _ _ _ hrl_eq; have ht_eq := hpair.1; subst ht_eq
                  have hi_eq : i' = i := Fin.ext hpair.2; subst hi_eq; rw [hrl_eq] at hlhs0 hu0 hU0
                  have hu_eq : u = encKTree M c := GTree.ext (hu0.trans hlhs0.symm)
                  refine Or.inl (And.intro hemp ?_); rw [hU0, hu_eq]; rfl
                | false =>
                  simp only [hemp, Bool.false_eq_true, ite_false, List.mem_flatMap] at hi'
                  match hi' with
                  | Exists.intro u0 (And.intro _ hu0_mem) =>
                    cases hdu : decide ((M.prog.nodes u0).ty = KTy.base) with
                    | false => rw [hdu] at hu0_mem; cases hu0_mem
                    | true =>
                      rw [hdu] at hu0_mem; have hrl_eq := List.mem_singleton.mp hu0_mem
                      have hpair := hw_eq _ _ _ hrl_eq; have ht_eq := hpair.1; subst ht_eq
                      have hi_eq : i' = i := Fin.ext hpair.2; subst hi_eq; rw [hrl_eq] at hlhs0 hu0 hU0
                      have hi_args : i'.1 < c.args.length := by rw [hinvs.2.2.2.2.2, <- hsym]; exact i'.isLt
                      let argCl := c.args[i'.1]'hi_args
                      dsimp only [krivConst2LookRule] at hlhs0 hu0 hU0
                      rw [encKTree_term_eq M hc' hhead] at hlhs0; dsimp only [RuleLHS.toTerm, zVarList] at hlhs0
                      simp only [Term.subst_app, List.map_append, List.map_cons,
                        List.append_assoc, List.cons_append, List.nil_append] at hlhs0
                      have hkids := (Term.app.inj hlhs0).2
                      have hlen_env : (((finPosList M.prog.numVars).map (krivEnvTree M.prog v env)).map
                          GTree.term).length = (((finPosList M.prog.numVars).map
                          (fun j => Term.var (zVar M.prog j))).map (Term.subst sigma)).length := by
                        repeat rw [List.length_map]
                      have hargs_split : c.args = c.args.take i'.1 ++ [argCl] ++ c.args.drop (i'.1 + 1) := by
                        rw [List.append_assoc, List.cons_append, List.nil_append,
                            <- List.drop_eq_getElem_cons hi_args, List.take_append_drop]
                      have hargs_kids : (c.args.map (encKClosure M.prog)).map GTree.term =
                          ((c.args.take i'.1).map (encKClosure M.prog)).map GTree.term ++
                          (encKClosure M.prog argCl).term ::
                          ((c.args.drop (i'.1 + 1)).map (encKClosure M.prog)).map GTree.term := by
                        conv => lhs; rw [hargs_split]
                        simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append, List.nil_append]
                      have hsp1 := (List.append_inj hkids hlen_env).2; rw [hargs_kids] at hsp1
                      have hlen_yp : (((c.args.take i'.1).map (encKClosure M.prog)).map GTree.term).length =
                          ((yVarList M.prog.levelBound 0 (List.replicate i'.1 KTy.base)).map
                          (Term.subst sigma)).length := by
                        rw [List.length_map, List.length_map, List.length_take_of_le (Nat.le_of_lt hi_args),
                            List.length_map, yVarList_length, List.length_replicate]
                      have hmid := (List.cons.inj (List.append_inj hsp1 hlen_yp).2).1
                      have harg_val : KClosure.Valid M.prog KTy.base argCl :=
                        match listRel_mem_right hinvs.2.2.2.2.1 (List.getElem_mem hi_args) with
                        | Exists.intro _ (And.intro hm1 hm2) => by cases (List.mem_replicate.mp hm1).2; exact hm2
                      match harg_eq : argCl with
                      | .mk u_arg env_arg =>
                        rw [encKClosure_mk] at hmid; dsimp only [GTree.mkApp] at hmid
                        have hu0_eq := KSym.unmarked.inj (Term.app.inj hmid).1; subst hu0_eq
                        refine Or.inr (And.intro hemp (Exists.intro hi_args ?_)); rw [hU0, List.map_map]
                        refine List.map_congr_left (fun q _ => congrArg (fun gt => (KCtrl.ctrl q, gt)) (GTree.ext ?_))
                        have hwf_q : (AnnotatedKAMState.mk q argCl []).WellFormed :=
                          Exists.intro KTy.base (And.intro (by rw [harg_eq]; exact harg_val) ListRel.nil)
                        rw [hu0, Term.subst_app, (Term.app.inj hmid).2.symm, encKTree_term_eq M hwf_q harg_eq,
                            encEnvChildren_eq_map_krivEnvTree]
                        simp only [List.map_nil, List.append_nil]

/-- Control-state target set for Krivine machine reachability (`acc` plus `T.map KCtrl.ctrl`). -/
def krivTargetCtrls {Gamma Q : Type} [FinAlpha Gamma] (M : KM Gamma Q) (T : List Q) :
    List (KCtrl Q M.ata.trans.length (kmMaxRank M)) :=
  .acc :: T.map KCtrl.ctrl

private theorem kriv_step_fwd_ind {Gamma Q : Type} [FinAlpha Gamma] [FinAlpha Q] [DecidableEq Gamma]
    (M : KM Gamma Q)
    (tg' : AOTPSConfig (krivOrdSym M.prog) (KCtrl Q M.ata.trans.length (kmMaxRank M)) -> Prop)
    (hacc : forall d : AnnotatedKAMState M.prog Q, d.WellFormed -> tg' (.acc, encKTree M d))
    {c0 : AnnotatedKAMState M.prog Q} {U : List (AnnotatedKAMState M.prog Q)}
    (hstep : KMStep M c0 U) (hc : c0.WellFormed)
    (ih : forall d, Membership.mem U d -> d.WellFormed -> IndPreStar (krivToAOTPS M) tg' (encKCfg M d)) :
    IndPreStar (krivToAOTPS M) tg' (encKCfg M c0) := by
  have hstep0 := hstep; dsimp only [KMStep] at hstep
  cases hhead : c0.head with
  | mk v env =>
      rw [hhead] at hstep; dsimp only at hstep
      cases hk : (M.prog.nodes v).kind with
      | var x =>
          rw [hk] at hstep
          match hstep with
          | Exists.intro cl (And.intro hlu hU) =>
              let d := AnnotatedKAMState.mk c0.ctrl cl c0.args
              have hd_in : Membership.mem U d := by rw [hU]; exact List.mem_singleton.mpr rfl
              refine IndPreStar.step (kriv_step_fwd_var M hc hhead hk hlu) (fun u' hu' => by
                rw [List.mem_singleton.mp hu']; exact ih d hd_in (kmStep_wellFormed M hc hstep0 d hd_in))
      | app fn arg =>
          rw [hk] at hstep
          let d := AnnotatedKAMState.mk c0.ctrl
            (.mk fn (restrictKEnv M.prog (freeVarsList M.prog fn) (freeVarsList M.prog v) env))
            (.mk arg (restrictKEnv M.prog (freeVarsList M.prog arg) (freeVarsList M.prog v) env) :: c0.args)
          have hd_in : Membership.mem U d := by rw [hstep]; exact List.mem_singleton.mpr rfl
          refine IndPreStar.step (kriv_step_fwd_app M hc hhead hk) (fun u' hu' => by
            rw [List.mem_singleton.mp hu']; exact ih d hd_in (kmStep_wellFormed M hc hstep0 d hd_in))
      | fix body =>
          rw [hk] at hstep
          let d := AnnotatedKAMState.mk c0.ctrl (.mk body env) (c0.head :: c0.args)
          have hd_in : Membership.mem U d := by
            rw [hstep]; dsimp only [d]; rw [hhead]; exact List.mem_singleton.mpr rfl
          refine IndPreStar.step (kriv_step_fwd_fix M hc hhead hk) (fun u' hu' => by
            rw [List.mem_singleton.mp hu']; exact ih d hd_in (kmStep_wellFormed M hc hstep0 d hd_in))
      | lam x body =>
          rw [hk] at hstep
          cases hargs : c0.args with
          | nil => rw [hargs] at hstep; cases hstep
          | cons c1 rest =>
              rw [hargs] at hstep
              let d := AnnotatedKAMState.mk c0.ctrl (.mk body
                (restrictKEnv M.prog (freeVarsList M.prog body) (x :: freeVarsList M.prog v) (c1 :: env))) rest
              have hd_in : Membership.mem U d := by rw [hstep]; exact List.mem_singleton.mpr rfl
              refine IndPreStar.step (kriv_step_fwd_lam M hc hhead hk hargs) (fun u' hu' => by
                rw [List.mem_singleton.mp hu']; exact ih d hd_in (kmStep_wellFormed M hc hstep0 d hd_in))
      | const a =>
          rw [hk] at hstep
          match hstep with
          | Exists.intro tr (And.intro htr_in (And.intro hst (And.intro hsym hU))) =>
              match List.mem_iff_getElem.mp htr_in with
              | Exists.intro tIdx (Exists.intro ht_lt htr_eq) =>
                  let tFin : Fin M.ata.trans.length := { val := tIdx, isLt := ht_lt }
                  have hsym' : (M.ata.trans[tFin.1]'tFin.isLt).sym = a := by
                    dsimp only [tFin]; rw [htr_eq]; exact hsym
                  have hst' : (M.ata.trans[tFin.1]'tFin.isLt).state = c0.ctrl := by
                    dsimp only [tFin]; rw [htr_eq]; exact hst
                  refine IndPreStar.step (kriv_step_fwd_const1 M tFin hc hhead hk hsym' hst') (fun u' hu' => ?_)
                  dsimp only [krivConst1Rule] at hu'
                  cases hzero : (M.prog.gammaRank (M.ata.trans[tFin.1]'tFin.isLt).sym == 0) with
                  | true =>
                    simp only [hzero, ite_true, List.map_singleton] at hu'
                    rw [List.mem_singleton.mp hu']; exact IndPreStar.base (hacc c0 hc)
                  | false =>
                    simp only [hzero, Bool.false_eq_true, ite_false, List.map_map] at hu'; rw [List.mem_map] at hu'
                    match hu' with
                    | Exists.intro i (And.intro _ hi_eq) =>
                      subst hi_eq
                      cases hemp : (kmChildStates M tFin i).isEmpty with
                      | true =>
                        refine IndPreStar.step (kriv_step_fwd_const2Zero M tFin i hc hhead hk hsym' hemp)
                          (fun u'' hu'' => by rw [List.mem_singleton.mp hu'']; exact IndPreStar.base (hacc c0 hc))
                      | false =>
                        refine IndPreStar.step (kriv_step_fwd_const2Look M tFin i hc hhead hk hsym' hemp) (fun _ hu'' =>
                          match List.mem_map.mp hu'' with
                          | Exists.intro q (And.intro hq hu''_eq) => by
                            subst hu''_eq
                            have hlen_u : c0.args.length = M.prog.gammaRank (M.ata.trans[tFin.1]'tFin.isLt).sym := by
                              rw [hsym']; exact (kriv_const_wf_invs M hc hhead hk).2.2.2.2.2
                            let d := AnnotatedKAMState.mk q (c0.args[i.1]'(by rw [hlen_u]; exact i.isLt)) []
                            have hd_in : Membership.mem U d := by
                              rw [hU]; simpa only [tFin, htr_eq] using
                                ((kmConst_zip_flatMap_mem M tFin c0.args hlen_u d).mpr
                                  (Exists.intro i (Exists.intro q (And.intro hq rfl))))
                            exact ih d hd_in (kmStep_wellFormed M hc hstep0 d hd_in))

private theorem kriv_indPreStar_fwd {Gamma Q : Type} [FinAlpha Gamma] [FinAlpha Q] [DecidableEq Gamma]
    (M : KM Gamma Q) (target : AnnotatedKAMState M.prog Q -> Prop)
    (tg' : AOTPSConfig (krivOrdSym M.prog) (KCtrl Q M.ata.trans.length (kmMaxRank M)) -> Prop)
    (hbase : forall d : AnnotatedKAMState M.prog Q, d.WellFormed -> target d -> tg' (encKCfg M d))
    (hacc : forall d : AnnotatedKAMState M.prog Q, d.WellFormed -> tg' (.acc, encKTree M d)) :
    forall c : AnnotatedKAMState M.prog Q,
      GenIndPreStar (KMStep M) target c -> c.WellFormed -> IndPreStar (krivToAOTPS M) tg' (encKCfg M c) := by
  intro c hgen
  induction hgen with
  | base htarget => intro hc; exact IndPreStar.base (hbase _ hc htarget)
  | step hstep _ ih => intro hc; exact kriv_step_fwd_ind M tg' hacc hstep hc ih

private theorem kriv_indPreStarN_bwd_aux {Gamma Q : Type} [FinAlpha Gamma] [FinAlpha Q] [DecidableEq Gamma]
    (M : KM Gamma Q) (target : AnnotatedKAMState M.prog Q -> Prop)
    (tg' : AOTPSConfig (krivOrdSym M.prog) (KCtrl Q M.ata.trans.length (kmMaxRank M)) -> Prop)
    (hbase : forall c : AnnotatedKAMState M.prog Q, c.WellFormed -> tg' (encKCfg M c) -> target c)
    (hnowait : forall tIdx m tree, Not (tg' (.wait tIdx m, tree))) :
    forall (N m : Nat), m <= N ->
      forall (cfg : AOTPSConfig (krivToAOTPS M).sym (KCtrl Q M.ata.trans.length (kmMaxRank M)))
        (c : AnnotatedKAMState M.prog Q),
        cfg = encKCfg M c -> c.WellFormed ->
        IndPreStarN (krivToAOTPS M) tg' m cfg -> GenIndPreStar (KMStep M) target c := by
  intro N
  induction N with
  | zero =>
      intro m hm cfg c hcfg hc hpre
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
      cases hpre with
      | base htg => rw [hcfg] at htg; exact GenIndPreStar.base (hbase c hc htg)
      | step _ _ => exact absurd hm0 (Nat.succ_ne_zero _)
  | succ N ih =>
      intro m hm cfg st hcfg hst hpre
      cases hpre with
      | base htg => rw [hcfg] at htg; exact GenIndPreStar.base (hbase st hst htg)
      | step hstep hsub =>
          rename_i N1 U'
          subst hcfg
          have hN1_le : N1 <= N := Nat.le_of_succ_le_succ hm
          cases kriv_step_bwd M hst hstep with
          | inl h1 =>
              match h1 with
              | Exists.intro d (And.intro hkms hU') =>
                  refine GenIndPreStar.step hkms (fun u hu => by
                    rw [List.mem_singleton.mp hu]
                    exact ih N1 hN1_le (encKCfg M d) d rfl
                      (kmStep_wellFormed M hst hkms d (List.mem_singleton.mpr rfl))
                      (hsub (encKCfg M d) (by rw [hU']; exact List.mem_singleton.mpr rfl)))
          | inr hconst =>
              match hconst with
              | Exists.intro tIdx (Exists.intro a (And.intro hnd (And.intro hsym (And.intro hst_eq hU')))) =>
                  cases hhead : st.head with
                  | mk v env =>
                      have hnd0 : st.head.node = v := by rw [hhead]; rfl
                      have hnd' : (M.prog.nodes v).kind = .const a := by rw [<- hnd0]; exact hnd
                      have hlen_u : st.args.length = M.prog.gammaRank (M.ata.trans[tIdx.1]'tIdx.isLt).sym := by
                        rw [hsym]; exact (kriv_const_wf_invs M hst hhead hnd').2.2.2.2.2
                      let tr := M.ata.trans[tIdx.1]'tIdx.isLt
                      let U := (tr.children.zip st.args).flatMap
                        (fun pr => pr.1.map (fun q => AnnotatedKAMState.mk q pr.2 []))
                      have hkms : KMStep M st U := by
                        dsimp only [KMStep]; rw [hhead]; dsimp only; rw [hnd']
                        exact Exists.intro tr (And.intro (List.getElem_mem tIdx.isLt)
                          (And.intro hst_eq (And.intro hsym rfl)))
                      refine GenIndPreStar.step hkms (fun d hd_in => ?_)
                      match (kmConst_zip_flatMap_mem M tIdx st.args hlen_u d).mp hd_in with
                      | Exists.intro i (Exists.intro q (And.intro hq hd_eq)) =>
                        have hwait0 : Membership.mem
                            ((krivConst1Rule M v tIdx).dst.map (fun q' => (q', encKTree M st)))
                            (.wait tIdx (finToMaxRank M tr.sym i), encKTree M st) := by
                          dsimp only [krivConst1Rule]
                          have hnz : (M.prog.gammaRank tr.sym == 0) = false := by
                            cases hz : (M.prog.gammaRank tr.sym == 0) with
                            | false => rfl
                            | true => exact absurd (by rw [<- beq_iff_eq.mp hz]; exact i.isLt) (Nat.not_lt_zero _)
                          rw [hnz]; simp only [Bool.false_eq_true, ite_false, List.map_map]
                          exact List.mem_map.mpr (Exists.intro i (And.intro (mem_finPosList i) rfl))
                        have hwait_in : Membership.mem U' (.wait tIdx (finToMaxRank M tr.sym i), encKTree M st) :=
                          Eq.mpr (congrArg (fun xs => Membership.mem xs _) hU') hwait0
                        cases hsub (.wait tIdx (finToMaxRank M tr.sym i), encKTree M st) hwait_in with
                        | base htg => exact False.elim (hnowait tIdx (finToMaxRank M tr.sym i) (encKTree M st) htg)
                        | step hstep2 hsub2 =>
                          rename_i N2 U''
                          have hemp_f : (kmChildStates M tIdx i).isEmpty = false := by
                            cases he : (kmChildStates M tIdx i).isEmpty with
                            | false => rfl | true => rw [List.isEmpty_iff.mp he] at hq; cases hq
                          cases kriv_wait_step_bwd M tIdx i hst hnd hsym hstep2 with
                          | inl hz => rw [hz.1] at hemp_f; cases hemp_f
                          | inr hl =>
                            match hl.2 with
                            | Exists.intro hi_lt hU'' =>
                              have hm0 : Membership.mem ((kmChildStates M tIdx i).map
                                  (fun q' => encKCfg M (AnnotatedKAMState.mk q' (st.args[i.1]'hi_lt) [])))
                                  (encKCfg M d) := List.mem_map.mpr (Exists.intro q (And.intro hq (by rw [hd_eq])))
                              exact ih N2 (Nat.le_trans (Nat.le_succ N2) hN1_le) (encKCfg M d) d rfl
                                (kmStep_wellFormed M hst hkms d hd_in)
                                (hsub2 (encKCfg M d) (Eq.mpr (congrArg (fun xs => Membership.mem xs _) hU'') hm0))

private theorem kriv_indPreStarN_bwd {Gamma Q : Type} [FinAlpha Gamma] [FinAlpha Q] [DecidableEq Gamma]
    (M : KM Gamma Q) (target : AnnotatedKAMState M.prog Q -> Prop)
    (tg' : AOTPSConfig (krivOrdSym M.prog) (KCtrl Q M.ata.trans.length (kmMaxRank M)) -> Prop)
    (hbase : forall c : AnnotatedKAMState M.prog Q, c.WellFormed -> tg' (encKCfg M c) -> target c)
    (hnowait : forall tIdx m tree, Not (tg' (.wait tIdx m, tree))) :
    forall (N m : Nat), m <= N -> forall (c : AnnotatedKAMState M.prog Q),
      c.WellFormed -> IndPreStarN (krivToAOTPS M) tg' m (encKCfg M c) -> GenIndPreStar (KMStep M) target c :=
  fun N m hm c hc hpre => kriv_indPreStarN_bwd_aux M target tg' hbase hnowait N m hm (encKCfg M c) c rfl hc hpre

/-- Backward reachability preservation between `krivToAOTPS M` and `KMPreStar M` with lifted target `target'`. -/
theorem kriv_preStar_iff {Gamma Q : Type} [FinAlpha Gamma] [FinAlpha Q] [DecidableEq Gamma]
    (M : KM Gamma Q) (target : AnnotatedKAMState M.prog Q -> Prop)
    {c : AnnotatedKAMState M.prog Q} (hc : c.WellFormed) :
    PreStar (krivToAOTPS M) (target' M target) (encKCfg M c) <-> KMPreStar M target c := by
  let sys := krivToAOTPS M
  constructor
  . intro hpre
    match (indPreStar_iff_exists_indPreStarN (sys := sys)).mp ((preStar_iff_indPreStar (sys := sys)).mp hpre) with
    | Exists.intro N hN =>
      rw [KMPreStar, genPreStar_iff_ind]
      refine kriv_indPreStarN_bwd M target (target' M target) ?_ ?_ N N (Nat.le_refl N) c hc hN
      . intro d hd htg
        cases htg with
        | inl hacc => cases hacc
        | inr hex =>
          match hex with
          | Exists.intro d0 (And.intro hd0 (And.intro heq htd0)) => rw [encKCfg_inj M hd hd0 heq]; exact htd0
      . intro _ _ _ htg
        cases htg with
        | inl hacc => cases hacc
        | inr hex => match hex with | Exists.intro _ (And.intro _ (And.intro heq _)) => cases congrArg Prod.fst heq
  . intro hkm
    rw [KMPreStar, genPreStar_iff_ind] at hkm
    exact (preStar_iff_indPreStar (sys := sys)).mpr (kriv_indPreStar_fwd M target (target' M target)
      (fun d hd htd => Or.inr (Exists.intro d (And.intro hd (And.intro rfl htd))))
      (fun _ _ => Or.inl rfl) c hkm hc)

/-- Backward control-state reachability preservation between `krivToAOTPS M` and `KMPreStar M`. -/
theorem kriv_preStar_ctrl_iff {Gamma Q : Type} [FinAlpha Gamma] [FinAlpha Q] [DecidableEq Gamma]
    (M : KM Gamma Q) (T : List Q) {c : AnnotatedKAMState M.prog Q} (hc : c.WellFormed) :
    PreStar (krivToAOTPS M) (fun c' => Membership.mem (krivTargetCtrls M T) c'.1) (encKCfg M c) <->
      KMPreStar M (fun d => Membership.mem T d.ctrl) c := by
  let sys := krivToAOTPS M
  let tg : AOTPSConfig (krivOrdSym M.prog) (KCtrl Q M.ata.trans.length (kmMaxRank M)) -> Prop :=
    fun c' => Membership.mem (krivTargetCtrls M T) c'.1
  constructor
  . intro hpre
    match (indPreStar_iff_exists_indPreStarN (sys := sys)).mp ((preStar_iff_indPreStar (sys := sys)).mp hpre) with
    | Exists.intro N hN =>
      rw [KMPreStar, genPreStar_iff_ind]
      refine kriv_indPreStarN_bwd M (fun d => Membership.mem T d.ctrl) tg ?_ ?_ N N (Nat.le_refl N) c hc hN
      . intro _ _ htg; dsimp only [tg, krivTargetCtrls, encKCfg] at htg
        cases htg with
        | tail _ hm => match List.mem_map.mp hm with
          | Exists.intro q (And.intro hq hc) => rw [<- KCtrl.ctrl.inj hc]; exact hq
      . intro _ _ _ htg; dsimp only [tg, krivTargetCtrls] at htg
        cases htg with | tail _ hm => match List.mem_map.mp hm with | Exists.intro _ (And.intro _ hc) => cases hc
  . intro hkm
    rw [KMPreStar, genPreStar_iff_ind] at hkm
    exact (preStar_iff_indPreStar (sys := sys)).mpr (kriv_indPreStar_fwd M (fun d => Membership.mem T d.ctrl) tg
      (fun d _ hd => List.mem_cons_of_mem KCtrl.acc (List.mem_map.mpr (Exists.intro d.ctrl (And.intro hd rfl))))
      (fun _ _ => List.mem_cons_self ..) c hkm hc)

/-! ## Section 2: Control Automaton, Complexity Upper Bounds, and Krivine07 Bridge -/

/-- Control alternating tree automaton `krivCtrlAut M T` over
    `Sum (KCtrl Q M.ata.trans.length (kmMaxRank M)) (Fin M.prog.levelBound)`. -/
def krivCtrlAut {Gamma Q : Type} [FinAlpha Gamma] [FinAlpha Q] [DecidableEq Gamma] [DecidableEq Q]
    (M : KM Gamma Q) (T : List Q) :
    AltTreeAutomaton (krivToAOTPS M).sym
      (Sum (KCtrl Q M.ata.trans.length (kmMaxRank M)) (Fin M.prog.levelBound)) where
  stateOrd q := match q with | .inl _ => M.prog.levelBound | .inr k => k.1 + 1
  trans :=
    ((krivTargetCtrls M T).flatMap (fun p => (finPosList M.prog.numNodes).map (fun v =>
      ATATrans.mk (.inl p) (.marked v) (List.replicate (M.prog.numVars + (M.prog.nodes v).ty.arity) [])))) ++
    ((finPosList M.prog.levelBound).map (fun k => ATATrans.mk (.inr k) (.bot k) []))
  trans_arity tr htr := by
    cases List.mem_append.mp htr with
    | inl hl => rw [List.mem_flatMap] at hl; match hl with
      | Exists.intro _ (And.intro _ hp) =>
        rw [List.mem_map] at hp
        match hp with | Exists.intro _ (And.intro _ hv) => subst hv; exact List.length_replicate
    | inr hr => rw [List.mem_map] at hr; match hr with | Exists.intro _ (And.intro _ hk) => subst hk; rfl
  trans_ordered tr htr := by
    cases List.mem_append.mp htr with
    | inl hl => rw [List.mem_flatMap] at hl; match hl with
      | Exists.intro _ (And.intro _ hp) =>
        rw [List.mem_map] at hp; match hp with | Exists.intro _ (And.intro _ hv) => subst hv; rfl
    | inr hr => rw [List.mem_map] at hr; match hr with | Exists.intro _ (And.intro _ hk) => subst hk; rfl

private theorem list_foldl_max_le {alpha : Type} (f : alpha -> Nat) :
    forall (xs : List alpha) (acc B : Nat), acc <= B -> (forall x, Membership.mem xs x -> f x <= B) ->
      xs.foldl (fun a x => Nat.max a (f x)) acc <= B
  | [], _, _, hacc, _ => hacc
  | x :: xs, acc, B, hacc, hx => by
    dsimp only [List.foldl]
    exact list_foldl_max_le f xs (Nat.max acc (f x)) B
      (Nat.max_le.mpr (And.intro hacc (hx x (List.mem_cons_self ..)))) (fun y hy => hx y (List.mem_cons_of_mem x hy))

/-- Order positivity and saturation readiness of `krivCtrlAut M T`. -/
theorem krivCtrlAut_ready {Gamma Q : Type} [FinAlpha Gamma] [FinAlpha Q] [DecidableEq Gamma] [DecidableEq Q]
    (M : KM Gamma Q) (T : List Q) :
    SaturationReady (krivToAOTPS M) (krivCtrlAut M T) Sum.inl (krivTargetCtrls M T) /\
    OrderPositive (krivToAOTPS M) (krivCtrlAut M T) /\
    satMaxOrd (krivToAOTPS M) (krivCtrlAut M T) = M.prog.levelBound := by
  have hready : SaturationReady (krivToAOTPS M) (krivCtrlAut M T) Sum.inl (krivTargetCtrls M T) := by
    refine SaturationReady.mk (fun {p1 p2} h => Sum.inl.inj h) ?_ ?_ ?_
    . intro tr htr cs hcs p hp; dsimp only [krivCtrlAut] at htr
      cases List.mem_append.mp htr with
      | inl hl => rw [List.mem_flatMap] at hl; match hl with
        | Exists.intro _ (And.intro _ hp0) => rw [List.mem_map] at hp0; match hp0 with
          | Exists.intro _ (And.intro _ hv) =>
            subst hv; dsimp only at hcs; rw [(List.mem_replicate.mp hcs).2] at hp; cases hp
      | inr hr => rw [List.mem_map] at hr; match hr with | Exists.intro _ (And.intro _ hk) => subst hk; cases hcs
    . intro tr htr p hst; dsimp only [krivCtrlAut] at htr
      cases List.mem_append.mp htr with
      | inl hl => rw [List.mem_flatMap] at hl; match hl with
        | Exists.intro p0 (And.intro hp0 hv) =>
              rw [List.mem_map] at hv
              match hv with | Exists.intro _ (And.intro _ hv_eq) => subst hv_eq; rw [Sum.inl.inj hst] at hp0; exact hp0
      | inr hr => rw [List.mem_map] at hr; match hr with | Exists.intro _ (And.intro _ hk) => subst hk; cases hst
    . intro rl hrl
      match List.mem_flatMap.mp (by exact hrl :
          Membership.mem ((finPosList M.prog.numNodes).flatMap (krivNodeRules M)) rl) with
      | Exists.intro v (And.intro _ hv) =>
          match krivNodeRules_lhs_root M v hv with
          | Exists.intro _ hts =>
              have hord1 : (krivCtrlAut M T).stateOrd (Sum.inl rl.src) = M.prog.levelBound := rfl
              have hord2 : RuleLHS.rootOrder (krivToAOTPS M).sym rl.lhs = M.prog.levelBound := by
                dsimp only [RuleLHS.rootOrder]
                cases hrl_lhs : rl.lhs with
                | shallow _ _ => rw [hrl_lhs] at hts; rw [(Term.app.inj hts).1]; rfl
                | deep _ _ _ _ _ => rw [hrl_lhs] at hts; rw [(Term.app.inj hts).1]; rfl
              exact hord1.trans hord2.symm
  have hpos : OrderPositive (krivToAOTPS M) (krivCtrlAut M T) :=
    And.intro (krivToAOTPS_sym_pos M) (fun q => by
      cases q with | inl _ => exact M.prog.level_pos | inr k => exact Nat.succ_pos k.1)
  have hmax : satMaxOrd (krivToAOTPS M) (krivCtrlAut M T) = M.prog.levelBound := by
    unfold satMaxOrd
    exact Nat.max_eq_left (list_foldl_max_le (krivCtrlAut M T).stateOrd _ 0 M.prog.levelBound (Nat.zero_le _)
      (fun q _ => by cases q with | inl _ => exact Nat.le_refl _ | inr k => exact k.isLt))
  exact And.intro hready (And.intro hpos hmax)

private theorem runTreeList_root_eq_replicate {Sigma Q : Type} {sym : OrdSym Sigma} (A : AltTreeAutomaton sym Q) :
    forall {ts : List (GTree sym)} {rs : List (RunTree Q)},
      ListRel (fun t r => r.root = [] /\ ValidRunTree A r t.term) ts rs ->
      rs.map RunTree.root = List.replicate ts.length []
  | [], [], _ => rfl
  | _ :: _, _ :: _, ListRel.cons hhd htl => by
    rw [List.map_cons, List.length_cons, List.replicate_succ, hhd.1, runTreeList_root_eq_replicate A htl]

/-- Language characterization of `krivCtrlAut M T` on encoded well-formed Krivine trees:
    `LangState (krivCtrlAut M T) [Sum.inl q] (encKTree M c)` iff `q in krivTargetCtrls M T`. -/
theorem krivCtrlAut_lang_enc_iff {Gamma Q : Type} [FinAlpha Gamma] [FinAlpha Q] [DecidableEq Gamma] [DecidableEq Q]
    (M : KM Gamma Q) (T : List Q) (q : KCtrl Q M.ata.trans.length (kmMaxRank M))
    {c : AnnotatedKAMState M.prog Q} (hc : c.WellFormed) :
    LangState (krivCtrlAut M T) [Sum.inl q] (encKTree M c) <-> Membership.mem (krivTargetCtrls M T) q := by
  let A := krivCtrlAut M T
  match hhead : c.head with
  | .mk v env =>
    constructor
    . intro hlang
      match hlang with
      | Exists.intro rt (And.intro hrt hval) =>
        match encKTree_wf M hc hhead with
        | Exists.intro _ hgt =>
          rw [hgt] at hval; dsimp only [GTree.mkApp] at hval
          cases rt with
          | leaf _ => cases hval
          | node _ rs =>
            dsimp only [RunTree.root] at hrt; subst hrt
            match (validRunTree_app_iff A [Sum.inl q] rs (.marked v) _).mp hval with
            | And.intro _ (And.intro _ (And.intro hstep _)) =>
              match hstep.2 with
              | Exists.intro _ (And.intro hrel _) =>
                cases hrel with | cons htr _ => exact (krivCtrlAut_ready M T).1.out_only_in_Ps _ htr.1 q htr.2.1
    . intro hq
      match encKTree_wf M hc hhead with
      | Exists.intro hlen hgt =>
        let children := encEnvChildren M.prog v (env.map (encKClosure M.prog)) ++ c.args.map (encKClosure M.prog)
        have hchild_run : forall t : GTree (krivOrdSym M.prog), Membership.mem children t ->
            Exists (fun rt : RunTree _ => rt.root = [] /\ ValidRunTree A rt t.term) :=
          fun t _ => (hasRun_iff_forall_mem A t.wellArity []).mpr (fun _ hm => False.elim (List.not_mem_nil hm))
        match exists_witnessList hchild_run with
        | Exists.intro rs hrs =>
          have hrt_app := runTreeList_root_eq_replicate A hrs
          let tr0 := ATATrans.mk (Sum.inl q : Sum (KCtrl Q M.ata.trans.length (kmMaxRank M)) (Fin M.prog.levelBound))
            (KSym.marked v) (List.replicate (M.prog.numVars + (M.prog.nodes v).ty.arity) [])
          have htr_in : Membership.mem A.trans tr0 := by
            dsimp only [A, krivCtrlAut, tr0]
            refine List.mem_append_left _ (List.mem_flatMap.mpr (Exists.intro q (And.intro hq ?_)))
            rw [List.mem_map]; exact Exists.intro v (And.intro (mem_finPosList v) rfl)
          have hrank : (krivToAOTPS M).sym.rank (.marked v) = M.prog.numVars + (M.prog.nodes v).ty.arity := rfl
          have hlen' : children.length = M.prog.numVars + (M.prog.nodes v).ty.arity := hlen
          have hstep : SetStep A [Sum.inl q] (.marked v) (rs.map RunTree.root) := by
            refine And.intro (by rw [hrank, List.length_map, (ListRel.length_eq hrs).symm]; exact hlen)
              (Exists.intro [tr0] (And.intro (ListRel.cons (And.intro htr_in (And.intro rfl rfl)) ListRel.nil) ?_))
            intro j _
            have hlen_nat : @List.length (GTree (krivToAOTPS M).sym) children =
                M.prog.numVars + (M.prog.nodes v).ty.arity := hlen'
            rw [hrt_app, hlen_nat, List.flatMap_cons, List.flatMap_nil, List.append_nil]; dsimp only [tr0]
            exact setEq_refl _
          have hrs2 : ListRel (ValidRunTree A) rs (children.map GTree.term) := listRel_flip_map_right A hrs
          refine Exists.intro (RunTree.node [Sum.inl q] rs) (And.intro rfl ?_); rw [hgt]
          exact (validRunTree_app_iff A [Sum.inl q] rs (.marked v) _).mpr
            (And.intro (by rw [hrank, List.length_map]; exact hlen)
              (And.intro (by rw [List.length_map]; exact (ListRel.length_eq hrs).symm) (And.intro hstep hrs2)))

/-- Theorem 3 (Clemente et al. 2015, Section 4.3): alternating `l`-EXPTIME
    control-state reachability for any Krivine machine `M : KM Gamma Q`. -/
theorem kriv_l_exptime_thm3 {Gamma Q : Type} [FinAlpha Gamma] [FinAlpha Q] [DecidableEq Gamma] [DecidableEq Q]
    (M : KM Gamma Q) (T : List Q) :
    let sys := krivToAOTPS M
    let A := krivCtrlAut M T
    let ready := krivCtrlAut_ready M T
    have B := satAutB sys A Sum.inl ready.1.rule_ord_match
    (forall (c : AnnotatedKAMState M.prog Q), c.WellFormed ->
      (LangState B [origSat sys A (Sum.inl (.ctrl c.ctrl))] (encKTree M c) <->
        KMPreStar M (fun d => Membership.mem T d.ctrl) c)) /\
    (satStateAllList sys A).length <= nexp (M.prog.levelBound - 1) (thm3Seed sys A) + 1 /\
    B.trans.length <= (satAut0 sys A).trans.length +
      nexp M.prog.levelBound
        (thm3Seed sys A + (FinAlpha.univ : List (KSym M.prog)).length + maxSymbolRank sys + 4) := by
  intro sys A ready B
  have hpos := ready.2.1; have hmax := ready.2.2
  have hmax_pos : 1 <= satMaxOrd sys A := by rw [hmax]; exact M.prog.level_pos
  refine And.intro (fun c hc => ?_) (And.intro ?_ ?_)
  . rw [lem2_saturation_correct ready.1 (.ctrl c.ctrl) (encKTree M c)]
    constructor
    . intro hpre; exact (kriv_preStar_ctrl_iff M T hc).mp (aotps_preStar_mono (fun _ hlc => hlc.1) hpre)
    . intro hkm
      rw [KMPreStar, genPreStar_iff_ind] at hkm
      refine (preStar_iff_indPreStar (sys := sys)).mpr ?_
      exact kriv_indPreStar_fwd M (fun d => Membership.mem T d.ctrl) (LangConfig A Sum.inl (krivTargetCtrls M T))
        (fun d hd htd => And.intro
          (List.mem_cons_of_mem KCtrl.acc (List.mem_map.mpr (Exists.intro d.ctrl (And.intro htd rfl))))
          ((krivCtrlAut_lang_enc_iff M T (.ctrl d.ctrl) hd).mpr
            (List.mem_cons_of_mem KCtrl.acc (List.mem_map.mpr (Exists.intro d.ctrl (And.intro htd rfl))))))
        (fun d hd => And.intro (List.mem_cons_self ..)
          ((krivCtrlAut_lang_enc_iff M T KCtrl.acc hd).mpr (List.mem_cons_self ..)))
        c hkm hc
  . have h1 := thm3_satState_tower_bound sys A hpos hmax_pos
    exact Nat.le_trans h1 (Nat.le_of_eq (congrArg (fun k => nexp (k - 1) (thm3Seed sys A) + 1) hmax))
  . have h2 := thm3_satAutB_trans_tower_bound sys A Sum.inl ready.1.rule_ord_match hpos hmax_pos
    exact Nat.le_trans h2 (Nat.add_le_add_left (Nat.le_of_eq (congrArg (fun k =>
      nexp k (thm3Seed sys A + (FinAlpha.univ : List (KSym M.prog)).length + maxSymbolRank sys + 4)) hmax)) _)

/-- Theorem 4 (Clemente et al. 2015, Section 4.3): tightened `(l - 1)`-EXPTIME
    control-state reachability for non-deterministic Krivine machines `M` (`M.IsNonDet`)
    of order `l = M.prog.levelBound >= 2`. -/
theorem kriv_nondet_l_minus_1_exptime_thm4 {Gamma Q : Type} [FinAlpha Gamma] [FinAlpha Q]
    [DecidableEq Gamma] [DecidableEq Q]
    (M : KM Gamma Q) (hl2 : 2 <= M.prog.levelBound) (hnd : M.IsNonDet) (T : List Q) :
    let sys := krivToAOTPS M
    let sSys := splitPosSys sys (krivToAOTPS_sym_pos M) (krivToAOTPS_var_pos M)
    let cAut := ctrlAut sys (krivToAOTPS_sym_pos M) (krivTargetCtrls M T)
    let hordM : forall rl, Membership.mem sSys.rules rl ->
        cAut.stateOrd rl.src = RuleLHS.rootOrder sSys.sym rl.lhs := fun rl hrl =>
      match List.mem_map.mp hrl with
      | Exists.intro pr (And.intro _ heq) =>
          Eq.ndrec (motive := fun r => Membership.mem sSys.rules r ->
              cAut.stateOrd r.src = RuleLHS.rootOrder sSys.sym r.lhs)
            (fun _ => by
              dsimp only [cAut, ctrlAut, RuleLHS.rootOrder, sSys, splitPosSys]
              exact Nat.sub_add_cancel (krivToAOTPS_sym_pos M pr.1.lhs.rootSym)) heq hrl
    have activeTrans := listDedup (((satAutB sSys cAut (fun x => x) hordM).trans.filter
      (fun tr => isNonPatHead tr.state.1)).map (fun tr =>
        ({ state := tr.state.1, sym := tr.sym,
           children := tr.children.map (fun cs => (q2CanonUniv sSys cAut).filter
             (fun r => (cs.map Subtype.val).contains r)) } :
          ATATrans (KSym M.prog) (RawSatState (KSym M.prog) (SplitPosP (KCtrl Q M.ata.trans.length (kmMaxRank M))
            sys.orderBound) (SplitPosP (KCtrl Q M.ata.trans.length (kmMaxRank M)) sys.orderBound)))))
    (forall (c : AnnotatedKAMState M.prog Q), c.WellFormed ->
      (LangState (satAutB sSys cAut (fun x => x) hordM)
          [origSat sSys cAut (.ctrl c.ctrl,
            { val := M.prog.levelBound - 1, isLt := Nat.sub_lt M.prog.level_pos (Nat.zero_lt_succ 0) })]
          (encKTree M c) <->
        KMPreStar M (fun d => Membership.mem T d.ctrl) c)) /\
    (q2CanonUniv sSys cAut).length <= nexp (M.prog.levelBound - 2) (thm15Seed sSys cAut) + 1 /\
    activeTrans.length <= nexp (M.prog.levelBound - 1)
      (thm15Seed sSys cAut + (FinAlpha.univ : List (KSym M.prog)).length + maxSymbolRank sSys + 4) := by
  intro sys sSys cAut hordM activeTrans
  have hthm4 := thm4_control_state_reachability_n_minus_1_exp sys (krivToAOTPS_sym_pos M)
    (krivToAOTPS_var_pos M) hl2 (krivToAOTPS_isFlat M) (krivToAOTPS_isNonDet M hnd) (krivTargetCtrls M T)
  refine And.intro (fun c hc => ?_) (And.intro hthm4.2.1 hthm4.2.2)
  have h1 := hthm4.1 (.ctrl c.ctrl) (encKTree M c); have htOrd := encKTree_order M hc
  have hpos_t : 1 <= (encKTree M c).order := by rw [htOrd]; exact M.prog.level_pos
  have hlt1 : (encKTree M c).order - 1 < sSys.orderBound := by
    rw [htOrd]; exact Nat.sub_lt M.prog.level_pos (Nat.zero_lt_succ 0)
  have hfin : ({ val := (encKTree M c).order - 1, isLt := hlt1 } : Fin sSys.orderBound) =
      ({ val := M.prog.levelBound - 1,
         isLt := Nat.sub_lt M.prog.level_pos (Nat.zero_lt_succ 0) } : Fin sSys.orderBound) :=
    Fin.ext (congrArg (fun m => m - 1) htOrd)
  have horig := congrArg (fun idx => origSat sSys cAut (.ctrl c.ctrl, idx)) hfin
  have hl := Eq.mpr (congrArg (fun st => LangState (satAutB sSys cAut (fun x => x) hordM) [st] (encKTree M c) <->
    PreStar sys (fun c' => Membership.mem (krivTargetCtrls M T) c'.1) (encKCfg M c)) horig.symm) h1
  exact Iff.trans hl (kriv_preStar_ctrl_iff M T hc)

/-- Krivine (2007) bridge for pure lambda programs: `PreStar (krivToAOTPS M) (target' M target) (encKCfg M c)`
    implies the existence of a target state `d` reachable by genuine Krivine (2007) machine transitions
    `KAMStepStar c.toKAMState kam'` up to bisimulation `KAMStateBisim` and identical term readback. -/
theorem kriv_aotps_pure_to_kamStepStar {Gamma Q : Type} [FinAlpha Gamma] [FinAlpha Q] [DecidableEq Gamma]
    (M : KM Gamma Q) (hpure : M.prog.IsPureLam) (target : AnnotatedKAMState M.prog Q -> Prop)
    (c : AnnotatedKAMState M.prog Q) (hc : c.WellFormed)
    (hpre : PreStar (krivToAOTPS M) (target' M target) (encKCfg M c)) :
    Exists (fun d : AnnotatedKAMState M.prog Q => target d /\ d.WellFormed /\
      Exists (fun kam' : KAMState => KAMStepStar c.toKAMState kam' /\
        KAMStateBisim d.toKAMState kam' /\ readbackState d.toKAMState = readbackState kam')) := by
  have hkm := (kriv_preStar_iff M target hc).mp hpre; rw [KMPreStar, genPreStar_iff_ind] at hkm
  exact kmPreStar_pure_to_kamStepStar M hpure target c hc hkm

/-! ## Section 3: Verified Krivine Machine Witnesses -/

local instance instFinAlphaBoolKriv : FinAlpha Bool where
  univ := [false, true]
  mem_univ b := by cases b <;> decide
  nodup_univ := by decide

private inductive WitAltGamma : Type where | leaf0 | leaf1 | branch2 deriving DecidableEq

private instance instFinAlphaWitAltGamma : FinAlpha WitAltGamma where
  univ := [.leaf0, .leaf1, .branch2]
  mem_univ a := by cases a <;> decide
  nodup_univ := by decide

private def witAltNodes (v : Fin 5) : KNode WitAltGamma 0 5 :=
  match v.1 with
  | 0 => { kind := .const .leaf0, ty := .base, freeMask := fun _ => false, binders := [] }
  | 1 => { kind := .const .leaf1, ty := .base, freeMask := fun _ => false, binders := [] }
  | 2 => { kind := .const .branch2, ty := KTy.baseChain 2, freeMask := fun _ => false, binders := [] }
  | 3 => { kind := .app { val := 2, isLt := by decide } { val := 0, isLt := by decide },
           ty := KTy.arr .base .base, freeMask := fun _ => false, binders := [] }
  | _ => { kind := .app { val := 3, isLt := by decide } { val := 1, isLt := by decide },
           ty := .base, freeMask := fun _ => false, binders := [] }

private def witAltProg : KProg WitAltGamma where
  levelBound := 1; level_pos := Nat.le_refl 1
  gammaRank := fun | .leaf0 => 0 | .leaf1 => 0 | .branch2 => 2
  numVars := 0; varTy x := False.elim (Nat.not_lt_zero _ x.isLt)
  var_level_lt x := False.elim (Nat.not_lt_zero _ x.isLt)
  numNodes := 5; numNodes_pos := (by decide); nodes := witAltNodes
  root := { val := 4, isLt := by decide }; root_ty := rfl; root_closed _ := rfl; root_binders := rfl
  node_level_le v := by revert v; decide
  free_in_binders _ x := False.elim (Nat.not_lt_zero _ x.isLt)
  const_wf v a h := by match v with
    | { val := 0, .. } | { val := 1, .. } | { val := 2, .. } =>
        cases h; exact And.intro rfl (fun x => False.elim (Nat.not_lt_zero _ x.isLt))
    | { val := 3, .. } | { val := 4, .. } => cases h
  var_wf v _ h := by match v with
    | { val := 0, .. } | { val := 1, .. } | { val := 2, .. } | { val := 3, .. } | { val := 4, .. } => cases h
  lam_wf v _ _ h := by match v with
    | { val := 0, .. } | { val := 1, .. } | { val := 2, .. } | { val := 3, .. } | { val := 4, .. } => cases h
  app_wf v _ _ h := by match v with
    | { val := 0, .. } | { val := 1, .. } | { val := 2, .. } => cases h
    | { val := 3, .. } => cases h; exact And.intro (by simp) (And.intro (by simp)
        (And.intro rfl (And.intro (fun x => False.elim (Nat.not_lt_zero _ x.isLt)) (And.intro rfl rfl))))
    | { val := 4, .. } => cases h; exact And.intro (by simp) (And.intro (by simp)
        (And.intro rfl (And.intro (fun x => False.elim (Nat.not_lt_zero _ x.isLt)) (And.intro rfl rfl))))
  fix_wf v _ h := by match v with
    | { val := 0, .. } | { val := 1, .. } | { val := 2, .. } | { val := 3, .. } | { val := 4, .. } => cases h

private def witAltSym : OrdSym WitAltGamma where rank := fun | .leaf0 => 0 | .leaf1 => 0 | .branch2 => 2; ord _ := 1

private def witAltATA : AltTreeAutomaton witAltSym Bool where
  stateOrd _ := 1
  trans := [{ state := false, sym := .branch2, children := [[true], [true]] },
            { state := true, sym := .leaf0, children := [] }, { state := true, sym := .leaf1, children := [] }]
  trans_arity _ htr := by
    cases htr with
    | head => rfl | tail _ ht => cases ht with | head => rfl | tail _ h2 => rw [List.mem_singleton.mp h2]; rfl
  trans_ordered _ _ := rfl

private def witAltM : KM WitAltGamma Bool where
  prog := witAltProg; gammaSym := witAltSym; gammaRank_eq a := by cases a <;> rfl
  gammaOrd_eq _ := rfl; ata := witAltATA

/-- Verified alternating rank-2 `const` witness exercising two-branch `const1 -> wait -> const2Look`. -/
theorem witAlt_reachability_verified :
    let c0 := initAnnotatedKAM witAltProg false
    c0.WellFormed /\ KMPreStar witAltM (fun d => Membership.mem [true] d.ctrl) c0 /\
    PreStar (krivToAOTPS witAltM) (target' witAltM (fun d => Membership.mem [true] d.ctrl)) (encKCfg witAltM c0) /\
    LangState (satAutB (krivToAOTPS witAltM) (krivCtrlAut witAltM [true]) Sum.inl
        (krivCtrlAut_ready witAltM [true]).1.rule_ord_match)
      [origSat (krivToAOTPS witAltM) (krivCtrlAut witAltM [true]) (Sum.inl (.ctrl c0.ctrl))]
      (encKTree witAltM c0) := by
  let c0 : AnnotatedKAMState witAltM.prog Bool := initAnnotatedKAM witAltProg false
  have hc0 : c0.WellFormed := initAnnotatedKAM_wellFormed witAltProg false
  let c1 : AnnotatedKAMState witAltM.prog Bool := AnnotatedKAMState.mk false
    (.mk { val := 3, isLt := by decide } []) [(.mk { val := 1, isLt := by decide } [] : KClosure witAltProg)]
  let c2 : AnnotatedKAMState witAltM.prog Bool := AnnotatedKAMState.mk false
    (.mk { val := 2, isLt := by decide } [])
    [(.mk { val := 0, isLt := by decide } [] : KClosure witAltProg),
     (.mk { val := 1, isLt := by decide } [] : KClosure witAltProg)]
  let leafA : AnnotatedKAMState witAltM.prog Bool :=
    AnnotatedKAMState.mk true (.mk { val := 0, isLt := by decide } []) []
  let leafB : AnnotatedKAMState witAltM.prog Bool :=
    AnnotatedKAMState.mk true (.mk { val := 1, isLt := by decide } []) []
  have hkm : KMPreStar witAltM (fun d => Membership.mem [true] d.ctrl) c0 := by
    unfold KMPreStar; rw [genPreStar_iff_ind]
    refine GenIndPreStar.step (c := c0) (U := [c1]) rfl (fun d hd => ?_); rw [List.mem_singleton.mp hd]
    refine GenIndPreStar.step (c := c1) (U := [c2]) rfl (fun d2 hd2 => ?_); rw [List.mem_singleton.mp hd2]
    refine GenIndPreStar.step (c := c2) (U := [leafA, leafB]) ?_ (fun d3 hd3 => ?_)
    . exact Exists.intro { state := false, sym := .branch2, children := [[true], [true]] }
        (And.intro (List.mem_cons_self ..) (And.intro rfl (And.intro rfl rfl)))
    . cases hd3 with
      | head => exact GenIndPreStar.base (List.mem_cons_self ..)
      | tail _ htl => rw [List.mem_singleton.mp htl]; exact GenIndPreStar.base (List.mem_cons_self ..)
  exact And.intro hc0 (And.intro hkm (And.intro ((kriv_preStar_iff witAltM _ hc0).mpr hkm)
    (((kriv_l_exptime_thm3 witAltM [true]).1 c0 hc0).mpr hkm)))

private def witNonDet2Nodes (v : Fin 7) : KNode Bool 2 7 :=
  match v.1 with
  | 0 => { kind := .const false, ty := .base, freeMask := fun _ => false, binders := [{ val := 1, isLt := by decide }] }
  | 1 => { kind := .var { val := 1, isLt := by decide }, ty := KTy.arr .base .base,
           freeMask := fun y => y == { val := 1, isLt := by decide }, binders := [{ val := 1, isLt := by decide }] }
  | 2 => { kind := .app { val := 1, isLt := by decide } { val := 0, isLt := by decide }, ty := .base,
           freeMask := fun y => y == { val := 1, isLt := by decide }, binders := [{ val := 1, isLt := by decide }] }
  | 3 => { kind := .lam { val := 1, isLt := by decide } { val := 2, isLt := by decide },
           ty := KTy.arr (KTy.arr .base .base) .base, freeMask := fun _ => false, binders := [] }
  | 4 => { kind := .var { val := 0, isLt := by decide }, ty := .base,
           freeMask := fun y => y == { val := 0, isLt := by decide }, binders := [{ val := 0, isLt := by decide }] }
  | 5 => { kind := .lam { val := 0, isLt := by decide } { val := 4, isLt := by decide },
           ty := KTy.arr .base .base, freeMask := fun _ => false, binders := [] }
  | _ => { kind := .app { val := 3, isLt := by decide } { val := 5, isLt := by decide },
           ty := .base, freeMask := fun _ => false, binders := [] }

private def witNonDet2Prog : KProg Bool where
  levelBound := 2; level_pos := (by decide); gammaRank _ := 0; numVars := 2
  varTy x := if x.1 == 0 then .base else KTy.arr .base .base
  var_level_lt x := (by revert x; decide)
  numNodes := 7; numNodes_pos := (by decide); nodes := witNonDet2Nodes
  root := { val := 6, isLt := by decide }; root_ty := rfl; root_closed _ := rfl; root_binders := rfl
  node_level_le v := (by revert v; decide)
  free_in_binders v x h := by revert v x h; decide
  const_wf v _ h := by match v with
    | { val := 0, .. } => cases h; exact And.intro rfl (fun _ => rfl)
    | { val := 1, .. } | { val := 2, .. } | { val := 3, .. } | { val := 4, .. } | { val := 5, .. }
    | { val := 6, .. } => cases h
  var_wf v _ h := by match v with
    | { val := 0, .. } | { val := 2, .. } | { val := 3, .. } | { val := 5, .. } | { val := 6, .. } => cases h
    | { val := 1, .. } | { val := 4, .. } =>
        cases h; exact And.intro rfl (fun y => by match y with | { val := 0, .. } | { val := 1, .. } => rfl)
  lam_wf v _ _ h := by match v with
    | { val := 0, .. } | { val := 1, .. } | { val := 2, .. } | { val := 4, .. } | { val := 6, .. } => cases h
    | { val := 3, .. } => cases h; refine And.intro (by simp) (And.intro rfl (And.intro rfl (And.intro
        (fun y hy => by match y with | { val := 0, .. } => rfl | { val := 1, .. } => cases hy) rfl)))
    | { val := 5, .. } => cases h; refine And.intro (by simp) (And.intro rfl (And.intro rfl (And.intro
        (fun y hy => by match y with | { val := 0, .. } => cases hy | { val := 1, .. } => rfl) rfl)))
  app_wf v _ _ h := by match v with
    | { val := 0, .. } | { val := 1, .. } | { val := 3, .. } | { val := 4, .. } | { val := 5, .. } => cases h
    | { val := 2, .. } | { val := 6, .. } =>
        cases h; exact And.intro (by simp) (And.intro (by simp) (And.intro rfl
          (And.intro (fun y => by match y with | { val := 0, .. } | { val := 1, .. } => rfl) (And.intro rfl rfl))))
  fix_wf v _ h := by match v with
    | { val := 0, .. } | { val := 1, .. } | { val := 2, .. } | { val := 3, .. }
    | { val := 4, .. } | { val := 5, .. } | { val := 6, .. } => cases h

private def witNonDet2Sym : OrdSym Bool where rank _ := 0; ord _ := 1

private def witNonDet2ATA : AltTreeAutomaton witNonDet2Sym Bool :=
  { stateOrd := fun _ => 1, trans := [{ state := true, sym := false, children := [] }],
    trans_arity := fun _ htr => (by rw [List.mem_singleton.mp htr]; rfl), trans_ordered := fun _ _ => rfl }

private def witNonDet2M : KM Bool Bool where
  prog := witNonDet2Prog; gammaSym := witNonDet2Sym; gammaRank_eq _ := rfl; gammaOrd_eq _ := rfl; ata := witNonDet2ATA

/-- Verified non-deterministic `l = 2` Krivine machine witness instantiating
    `kriv_nondet_l_minus_1_exptime_thm4` and `kriv_preStar_iff`. -/
theorem witNonDet2_reachability_verified :
    witNonDet2M.IsNonDet /\ 2 <= witNonDet2M.prog.levelBound /\
    let c0 := initAnnotatedKAM witNonDet2Prog true
    c0.WellFormed /\ KMPreStar witNonDet2M (fun d => Membership.mem [true] d.ctrl /\ d.head.node.1 = 0) c0 /\
    PreStar (krivToAOTPS witNonDet2M)
      (target' witNonDet2M (fun d => Membership.mem [true] d.ctrl /\ d.head.node.1 = 0))
      (encKCfg witNonDet2M c0) := by
  have hnd : witNonDet2M.IsNonDet := And.intro
    (fun _ htr _ hcs => by rw [List.mem_singleton.mp htr] at hcs; cases hcs) (fun _ => Nat.zero_le 1)
  have hl2 : 2 <= witNonDet2M.prog.levelBound := by decide
  let c0 : AnnotatedKAMState witNonDet2M.prog Bool := initAnnotatedKAM witNonDet2Prog true
  have hc0 : c0.WellFormed := initAnnotatedKAM_wellFormed witNonDet2Prog true
  let argId : KClosure witNonDet2M.prog := .mk { val := 5, isLt := by decide } []
  let argLeaf : KClosure witNonDet2M.prog := .mk { val := 0, isLt := by decide } []
  let c1 : AnnotatedKAMState witNonDet2M.prog Bool := .mk true (.mk { val := 3, isLt := by decide } []) [argId]
  let c2 : AnnotatedKAMState witNonDet2M.prog Bool := .mk true (.mk { val := 2, isLt := by decide } [argId]) []
  let c3 : AnnotatedKAMState witNonDet2M.prog Bool := .mk true (.mk { val := 1, isLt := by decide } [argId]) [argLeaf]
  let c4 : AnnotatedKAMState witNonDet2M.prog Bool := .mk true argId [argLeaf]
  let c5 : AnnotatedKAMState witNonDet2M.prog Bool := .mk true (.mk { val := 4, isLt := by decide } [argLeaf]) []
  let c6 : AnnotatedKAMState witNonDet2M.prog Bool := .mk true argLeaf []
  have hkm : KMPreStar witNonDet2M (fun d => Membership.mem [true] d.ctrl /\ d.head.node.1 = 0) c0 := by
    unfold KMPreStar; rw [genPreStar_iff_ind]
    refine GenIndPreStar.step (c := c0) (U := [c1]) rfl (fun d1 hd1 => ?_); rw [List.mem_singleton.mp hd1]
    refine GenIndPreStar.step (c := c1) (U := [c2]) rfl (fun d2 hd2 => ?_); rw [List.mem_singleton.mp hd2]
    refine GenIndPreStar.step (c := c2) (U := [c3]) rfl (fun d3 hd3 => ?_); rw [List.mem_singleton.mp hd3]
    refine GenIndPreStar.step (c := c3) (U := [c4]) (Exists.intro argId (And.intro rfl rfl)) (fun d4 hd4 => ?_)
    rw [List.mem_singleton.mp hd4]
    refine GenIndPreStar.step (c := c4) (U := [c5]) rfl (fun d5 hd5 => ?_); rw [List.mem_singleton.mp hd5]
    refine GenIndPreStar.step (c := c5) (U := [c6]) (Exists.intro argLeaf (And.intro rfl rfl)) (fun d6 hd6 => ?_)
    rw [List.mem_singleton.mp hd6]
    exact GenIndPreStar.base (And.intro (List.mem_cons_self ..) rfl)
  have _ := (kriv_nondet_l_minus_1_exptime_thm4 witNonDet2M hl2 hnd [true]).1 c0 hc0 |>.mpr
    (genPreStar_mono_tg (fun _ h => h.1) hkm)
  exact And.intro hnd (And.intro hl2 (And.intro hc0 (And.intro hkm ((kriv_preStar_iff witNonDet2M _ hc0).mpr hkm))))

end PNP.ClementePSW15
