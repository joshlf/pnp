/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClementePSW15KrivineEncodingCore

/-!
# Krivine Machine to Flat Order-`l` AOTPS Compilation (`Clemente et al. 2015`, Section 4.3)

Self-contained pure Lean 4 formalization of the `Section 4.3` tree encoding and flat
positive-order `AOTPS` compilation from alternating simply-typed `lambda Y` Krivine
machines with states (`KM`):
- Lorenzo Clemente, Pawel Parys, Sylvain Salvati, and Igor Walukiewicz,
  *"Ordered Tree-Pushdown Systems"*, *FSTTCS 2015* (`doi:10.4230/LIPIcs.FSTTCS.2015.163`,
  full version `arXiv:1510.03278v1`), Section 4.3.

## Contents

1. **`FinAlpha` Instances, Closure/Configuration Tree Encodings, & Injectivity:**
   - `FinAlpha` instances for `KCtrl` and `KSym`.
   - Total `GTree` encodings `encKClosure`, `encKTree`, and `encKCfg` with order preservation
     and injectivity (`encKClosure_inj`, `encKTree_inj`, `encKCfg_inj`).
2. **Flat Order-`l` AOTPS Compilation (`krivToAOTPS`):**
   - Modulo-4 disjoint variable layout (`xVar`, `zVar`, `yVar`), free-variable restriction and
     abstraction substitution terms (`restrictXVars`, `absXVars`), and well-formed rules
     (`var`, `app`, `fix`, `abs`, `const1`, `const2Zero`, `const2Look`).
   - Full `krivToAOTPS` preservation of `IsFlat`, `IsNonDet`, symbol order positivity, and
     LHS variable order positivity. Operational simulation and complexity bounds build on
     these definitions in a companion module.
-/

set_option autoImplicit false

namespace PNP.ClementePSW15

open PNP.Huet80AbstractRewritingCore
open PNP.SaitoHirokawa24TermsAndSemLabCore
open PNP.Baudru21
open PNP.Krivine07MachineStateCore (KTerm Closure Env Stack KAMState initKAM KAMStep KAMStepStar
  readbackState)

/-! ## Section 1: `FinAlpha` Instances, Encodings, and Injectivity -/

/-- `Nodup` preservation for `flatMap` over pairwise disjoint image lists. -/
theorem nodup_flatMap_disjoint_k {alpha beta : Type} (f : alpha -> List beta) :
    forall (xs : List alpha), xs.Nodup ->
      (forall a, (f a).Nodup) ->
      (forall a1 a2 b, Membership.mem xs a1 -> Membership.mem xs a2 ->
        Membership.mem (f a1) b -> Membership.mem (f a2) b -> a1 = a2) ->
      (xs.flatMap f).Nodup
  | [], _, _, _ => List.nodup_nil
  | a :: xs, hnd, hndF, hdisj => by
      simp only [List.flatMap_cons]
      have hc := List.nodup_cons.mp hnd
      refine List.nodup_append.mpr (And.intro (hndF a) (And.intro
        (nodup_flatMap_disjoint_k f xs hc.2 hndF (fun a1 a2 b h1 h2 =>
          hdisj a1 a2 b (List.mem_cons_of_mem a h1) (List.mem_cons_of_mem a h2)))
        (fun b1 hb1 b2 hb2 heq => by
          subst heq
          match List.mem_flatMap.mp hb2 with
          | Exists.intro a2 (And.intro ha2 hba2) =>
              have he := hdisj a a2 b1 (List.mem_cons_self ..)
                (List.mem_cons_of_mem a ha2) hb1 hba2
              subst he; exact hc.1 ha2)))

/-- `Nodup` for three-way list concatenation with pairwise disjoint components. -/
theorem nodup_append_three {alpha : Type} {xs ys zs : List alpha}
    (hx : xs.Nodup) (hy : ys.Nodup) (hz : zs.Nodup)
    (hxy : forall a b : alpha, Membership.mem xs a -> Membership.mem ys b -> a = b -> False)
    (hxz : forall a c : alpha, Membership.mem xs a -> Membership.mem zs c -> a = c -> False)
    (hyz : forall b c : alpha, Membership.mem ys b -> Membership.mem zs c -> b = c -> False) :
    (xs ++ ys ++ zs).Nodup := by
  have h12 : (xs ++ ys).Nodup :=
    List.nodup_append.mpr (And.intro hx (And.intro hy (fun a ha b hb he => hxy a b ha hb he)))
  refine List.nodup_append.mpr (And.intro h12 (And.intro hz (fun u hu c hc he => ?_)))
  cases List.mem_append.mp hu with
  | inl hux => exact hxz u c hux hc he
  | inr huy => exact hyz u c huy hc he

/-- Disjointness helper for mapped lists `xs.map f` and `ys.map g`. -/
private theorem map_disj {a1 a2 b : Type} (xs : List a1) (ys : List a2)
    (f : a1 -> b) (g : a2 -> b) (hfg : forall x y, f x = g y -> False) :
    forall u v, Membership.mem (xs.map f) u -> Membership.mem (ys.map g) v -> u = v -> False := by
  intro _ _ hu hv he
  match List.mem_map.mp hu, List.mem_map.mp hv with
  | Exists.intro _ (And.intro _ he1), Exists.intro _ (And.intro _ he2) =>
      exact hfg _ _ (he1.trans (he.trans he2.symm))

/-- `FinAlpha` instance for `KCtrl Q deltaLen maxRank`. -/
instance instFinAlphaKCtrl {Q : Type} [FinAlpha Q] [DecidableEq Q] (deltaLen maxRank : Nat) :
    FinAlpha (KCtrl Q deltaLen maxRank) where
  univ := [KCtrl.acc] ++ (FinAlpha.univ : List Q).map KCtrl.ctrl ++
    (finPosList deltaLen).flatMap (fun t => (finPosList maxRank).map (KCtrl.wait t))
  mem_univ := fun q => by
    cases q with
    | acc => exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..))
    | ctrl p =>
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr (Exists.intro p (And.intro (FinAlpha.mem_univ p) rfl))))
    | wait t i =>
        exact List.mem_append_right _ (List.mem_flatMap.mpr (Exists.intro t
          (And.intro (mem_finPosList t)
            (List.mem_map.mpr (Exists.intro i (And.intro (mem_finPosList i) rfl))))))
  nodup_univ := by
    have hndAcc : ([KCtrl.acc (Q := Q) (deltaLen := deltaLen) (maxRank := maxRank)]).Nodup :=
      List.nodup_cons.mpr (And.intro List.not_mem_nil List.nodup_nil)
    have hndCtrl : ((FinAlpha.univ : List Q).map
        (KCtrl.ctrl (deltaLen := deltaLen) (maxRank := maxRank))).Nodup :=
      nodup_map_of_inj (fun _ _ h => by cases h; rfl) FinAlpha.nodup_univ
    have hndWait : ((finPosList deltaLen).flatMap (fun t =>
        (finPosList maxRank).map (KCtrl.wait (Q := Q) t))).Nodup := by
      refine nodup_flatMap_disjoint_k _ (finPosList deltaLen) (nodup_finPosList deltaLen)
        (fun t => nodup_map_of_inj (fun _ _ h => by cases h; rfl) (nodup_finPosList maxRank))
        (fun _ _ _ _ _ h1 h2 => by
          match List.mem_map.mp h1, List.mem_map.mp h2 with
          | Exists.intro _ (And.intro _ he1), Exists.intro _ (And.intro _ he2) =>
              have h := he1.trans he2.symm; cases h; rfl)
    refine nodup_append_three hndAcc hndCtrl hndWait ?_ ?_ ?_
    . intro _ _ ha hb he; rw [List.mem_singleton.mp ha] at he
      match List.mem_map.mp hb with | Exists.intro _ (And.intro _ he1) => rw [<- he1] at he; cases he
    . intro _ _ ha hc he; rw [List.mem_singleton.mp ha] at he
      match List.mem_flatMap.mp hc with
      | Exists.intro _ (And.intro _ hm) =>
          match List.mem_map.mp hm with | Exists.intro _ (And.intro _ he1) => rw [<- he1] at he; cases he
    . intro _ _ hb hc he
      match List.mem_map.mp hb with
      | Exists.intro _ (And.intro _ he1) =>
          match List.mem_flatMap.mp hc with
          | Exists.intro _ (And.intro _ hm) =>
              match List.mem_map.mp hm with
              | Exists.intro _ (And.intro _ he2) => rw [<- he1, <- he2] at he; cases he

/-- `FinAlpha` instance for `KSym P`. -/
instance instFinAlphaKSym {Gamma : Type} (P : KProg Gamma) : FinAlpha (KSym P) where
  univ := (finPosList P.numNodes).map KSym.marked ++
    (finPosList P.numNodes).map KSym.unmarked ++
    (finPosList P.levelBound).map KSym.bot
  mem_univ := fun s => by
    cases s with
    | marked v =>
        exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr (Exists.intro v (And.intro (mem_finPosList v) rfl))))
    | unmarked u =>
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr (Exists.intro u (And.intro (mem_finPosList u) rfl))))
    | bot o =>
        exact List.mem_append_right _
          (List.mem_map.mpr (Exists.intro o (And.intro (mem_finPosList o) rfl)))
  nodup_univ := by
    have hndM : ((finPosList P.numNodes).map (KSym.marked (P := P))).Nodup :=
      nodup_map_of_inj (fun _ _ h => by cases h; rfl) (nodup_finPosList P.numNodes)
    have hndU : ((finPosList P.numNodes).map (KSym.unmarked (P := P))).Nodup :=
      nodup_map_of_inj (fun _ _ h => by cases h; rfl) (nodup_finPosList P.numNodes)
    have hndB : ((finPosList P.levelBound).map (KSym.bot (P := P))).Nodup :=
      nodup_map_of_inj (fun _ _ h => by cases h; rfl) (nodup_finPosList P.levelBound)
    refine nodup_append_three hndM hndU hndB
      (map_disj _ _ _ _ (fun _ _ h => by cases h))
      (map_disj _ _ _ _ (fun _ _ h => by cases h))
      (map_disj _ _ _ _ (fun _ _ h => by cases h))

/-- `Fin` index encoding the positive AOTPS order `KTy.ord P.levelBound ty - 1` whenever
    `ty.level < P.levelBound`. -/
def tyOrdFin {Gamma : Type} (P : KProg Gamma) (ty : KTy) (hlt : ty.level < P.levelBound) :
    Fin P.levelBound :=
  Fin.mk (KTy.ord P.levelBound ty - 1)
    (sub_one_lt_of_pos_le (Nat.sub_pos_of_lt hlt) (Nat.sub_le _ _))

/-- `(tyOrdFin P ty hlt).1 + 1 = KTy.ord P.levelBound ty`. -/
theorem tyOrdFin_succ {Gamma : Type} (P : KProg Gamma) (ty : KTy) (hlt : ty.level < P.levelBound) :
    (tyOrdFin P ty hlt).1 + 1 = KTy.ord P.levelBound ty :=
  Nat.sub_add_cancel (Nat.sub_pos_of_lt hlt)

/-- `Fin` index for the empty-slot order of variable `x : Fin P.numVars`. -/
def varOrdFin {Gamma : Type} (P : KProg Gamma) (x : Fin P.numVars) : Fin P.levelBound :=
  tyOrdFin P (P.varTy x) (P.var_level_lt x)

/-- `(varOrdFin P x).1 + 1 = KTy.ord P.levelBound (P.varTy x)`. -/
theorem varOrdFin_succ {Gamma : Type} (P : KProg Gamma) (x : Fin P.numVars) :
    (varOrdFin P x).1 + 1 = KTy.ord P.levelBound (P.varTy x) :=
  tyOrdFin_succ P (P.varTy x) (P.var_level_lt x)

/-- Ground tree leaf `.bot (varOrdFin P x)` encoding an absent variable slot `x`. -/
def encBotTree {Gamma : Type} (P : KProg Gamma) (x : Fin P.numVars) : GTree (krivOrdSym P) :=
  GTree.mkApp (krivOrdSym P) (.bot (varOrdFin P x)) [] rfl

/-- Order of `encBotTree P x` equals `KTy.ord P.levelBound (P.varTy x)`. -/
theorem encBotTree_order {Gamma : Type} (P : KProg Gamma) (x : Fin P.numVars) :
    (encBotTree P x).order = KTy.ord P.levelBound (P.varTy x) :=
  varOrdFin_succ P x

/-- Build the `P.numVars` environment child trees for subterm `v` given already-encoded
    trees `envTrees` paired with `freeVarsList P v`. -/
def encEnvChildren {Gamma : Type} (P : KProg Gamma) (v : Fin P.numNodes)
    (envTrees : List (GTree (krivOrdSym P))) : List (GTree (krivOrdSym P)) :=
  (finPosList P.numVars).map (fun x =>
    match lookupKEnv (freeVarsList P v) envTrees x with
    | some gt => gt
    | none => encBotTree P x)

/-- `encEnvChildren P v envTrees` always has length `P.numVars`. -/
theorem encEnvChildren_length {Gamma : Type} (P : KProg Gamma) (v : Fin P.numNodes)
    (envTrees : List (GTree (krivOrdSym P))) :
    (encEnvChildren P v envTrees).length = P.numVars := by
  dsimp only [encEnvChildren]; rw [list_map_length, finPosList_length]

/- Mutual structural encoding of `KClosure P` and `List (KClosure P)` as `GTree (krivOrdSym P)`. -/
mutual
  /-- Encode a closure `(v, env)` as the ground tree `.unmarked v` with `P.numVars` children. -/
  def encKClosure {Gamma : Type} (P : KProg Gamma) : KClosure P -> GTree (krivOrdSym P)
    | .mk v env =>
        GTree.mkApp (krivOrdSym P) (.unmarked v)
          (encEnvChildren P v (encKClosureList P env)) (encEnvChildren_length P v _)

  /-- Encode an environment closure list structurally into ground trees. -/
  def encKClosureList {Gamma : Type} (P : KProg Gamma) :
      List (KClosure P) -> List (GTree (krivOrdSym P))
    | [] => []
    | c :: cs => encKClosure P c :: encKClosureList P cs
end

/-- `encKClosureList P env` equals `env.map (encKClosure P)`. -/
theorem encKClosureList_eq_map {Gamma : Type} (P : KProg Gamma) :
    forall env : List (KClosure P), encKClosureList P env = env.map (encKClosure P)
  | [] => rfl
  | _ :: env => congrArg (List.cons _) (encKClosureList_eq_map P env)

/-- Unfolding equation for `encKClosure P (.mk v env)`. -/
theorem encKClosure_mk {Gamma : Type} (P : KProg Gamma)
    (v : Fin P.numNodes) (env : List (KClosure P)) :
    encKClosure P (.mk v env) =
      GTree.mkApp (krivOrdSym P) (.unmarked v)
        (encEnvChildren P v (env.map (encKClosure P))) (encEnvChildren_length P v _) := by
  refine GTree.ext ?_
  dsimp only [encKClosure, GTree.mkApp]
  rw [encKClosureList_eq_map P env]

/-- Order of `encKClosure P c` when `KClosure.Valid P ty c` and `ty.level < P.levelBound`. -/
theorem encKClosure_order {Gamma : Type} (P : KProg Gamma) {ty : KTy} {c : KClosure P}
    (hc : KClosure.Valid P ty c) (hlt : ty.level < P.levelBound) :
    (encKClosure P c).order = KTy.ord P.levelBound ty := by
  cases c with
  | mk v env =>
      have hty : (P.nodes v).ty = ty := hc.1
      rw [encKClosure_mk]
      dsimp only [GTree.order, GTree.mkApp, termOrder, krivOrdSym]
      have hord : Nat.max 1 (KTy.ord P.levelBound (P.nodes v).ty) = KTy.ord P.levelBound ty := by
        rw [hty]; exact Nat.max_eq_right (Nat.sub_pos_of_lt hlt)
      exact hord

/-- Encode a Krivine configuration `(ctrl, (v, env), args)` into `GTree (krivOrdSym M.prog)`
    (falling back to `.bot 0` on ill-typed configurations with mismatched arity). -/
def encKTree {Gamma Q : Type} [FinAlpha Gamma] (M : KM Gamma Q) (c : AnnotatedKAMState M.prog Q) :
    GTree (krivOrdSym M.prog) :=
  match c.head with
  | .mk v env =>
      let children := encEnvChildren M.prog v (env.map (encKClosure M.prog)) ++
        c.args.map (encKClosure M.prog)
      if h : children.length = (krivOrdSym M.prog).rank (.marked v) then
        GTree.mkApp (krivOrdSym M.prog) (.marked v) children h
      else
        GTree.mkApp (krivOrdSym M.prog) (.bot (Fin.mk 0 M.prog.level_pos)) [] rfl

/-- Encode a Krivine configuration `c` into an AOTPS configuration `(.ctrl c.ctrl, encKTree M c)`. -/
def encKCfg {Gamma Q : Type} [FinAlpha Gamma] (M : KM Gamma Q) (c : AnnotatedKAMState M.prog Q) :
    AOTPSConfig (krivOrdSym M.prog) (KCtrl Q M.ata.trans.length (kmMaxRank M)) :=
  (.ctrl c.ctrl, encKTree M c)

/-- Length equality for well-formed Krivine argument stacks: `c.args.length = (nodes v).ty.arity`. -/
theorem wf_args_length {Gamma Q : Type} {P : KProg Gamma} {c : AnnotatedKAMState P Q}
    {v : Fin P.numNodes} {env : List (KClosure P)}
    (hwf : c.WellFormed) (hhd : c.head = .mk v env) :
    c.args.length = (P.nodes v).ty.arity := by
  match hwf with
  | Exists.intro alpha (And.intro hhead hargs) =>
      rw [hhd] at hhead
      have hty : (P.nodes v).ty = alpha := hhead.1
      rw [hty, <- KTy.argTys_length alpha]
      exact hargs.length_eq.symm

/-- Exact unfolding of `encKTree M c` for well-formed configurations. -/
theorem encKTree_wf {Gamma Q : Type} [FinAlpha Gamma] (M : KM Gamma Q) {c : AnnotatedKAMState M.prog Q}
    {v : Fin M.prog.numNodes} {env : List (KClosure M.prog)}
    (hwf : c.WellFormed) (hhd : c.head = .mk v env) :
    Exists (fun hlen : (encEnvChildren M.prog v (env.map (encKClosure M.prog)) ++
        c.args.map (encKClosure M.prog)).length = (krivOrdSym M.prog).rank (.marked v) =>
      encKTree M c =
        GTree.mkApp (krivOrdSym M.prog) (.marked v)
          (encEnvChildren M.prog v (env.map (encKClosure M.prog)) ++
            c.args.map (encKClosure M.prog)) hlen) := by
  have hlen : (encEnvChildren M.prog v (env.map (encKClosure M.prog)) ++
      c.args.map (encKClosure M.prog)).length = (krivOrdSym M.prog).rank (.marked v) := by
    rw [List.length_append, encEnvChildren_length, list_map_length, wf_args_length hwf hhd]; rfl
  refine Exists.intro hlen ?_
  dsimp only [encKTree]; rw [hhd]
  exact dite_eq_left_of_eq_true (eq_true hlen)

/-- Order of `encKTree M c` for any well-formed `AnnotatedKAMState` equals `M.prog.levelBound`. -/
theorem encKTree_order {Gamma Q : Type} [FinAlpha Gamma] (M : KM Gamma Q) {c : AnnotatedKAMState M.prog Q}
    (hwf : c.WellFormed) : (encKTree M c).order = M.prog.levelBound := by
  cases hhd : c.head with
  | mk v env =>
      match encKTree_wf M hwf hhd with
      | Exists.intro hlen heq => rw [heq]; rfl

/-- Helper mapping `map_eq_map_mem` over `List.map`: equality on mapped terms implies
    elementwise `GTree` equality. -/
private theorem list_map_gtree_inj {Sigma : Type} {sym : OrdSym Sigma} :
    forall {xs ys : List (GTree sym)}, xs.map GTree.term = ys.map GTree.term -> xs = ys
  | [], [], _ => rfl
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | _ :: _, _ :: _, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      exact congr (congrArg List.cons (GTree.ext h.1)) (list_map_gtree_inj h.2)

/-- Helper: `xs.map f1 = xs.map f2` implies pointwise agreement on every member of `xs`. -/
private theorem map_eq_map_mem_k {alpha beta : Type} {f1 f2 : alpha -> beta} :
    forall {xs : List alpha}, xs.map f1 = xs.map f2 ->
      forall x : alpha, Membership.mem xs x -> f1 x = f2 x
  | [], _, _, hx => False.elim (List.not_mem_nil hx)
  | y :: ys, h, x, hx => by
      simp only [List.map_cons, List.cons.injEq] at h
      cases List.mem_cons.mp hx with
      | inl heq => subst heq; exact h.1
      | inr htail => exact map_eq_map_mem_k h.2 x htail

/-- If `lookupKEnv xs cs x = some c`, then `c` is a member of `cs`. -/
theorem lookupKEnv_mem {n : Nat} {alpha : Type} :
    forall (xs : List (Fin n)) (cs : List alpha) (x : Fin n) (c : alpha),
      lookupKEnv xs cs x = some c -> Membership.mem cs c
  | [], _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | y :: ys, d :: ds, x, c, h => by
      dsimp only [lookupKEnv] at h
      cases hxy : (y == x) with
      | true =>
          rw [hxy] at h; injection h with he; subst he; exact List.mem_cons_self ..
      | false =>
          rw [hxy] at h
          exact List.mem_cons_of_mem d (lookupKEnv_mem ys ds x c h)

/-- Helper: strict `sizeOf` decrease for list elements. -/
private theorem mem_list_sizeOf_lt {alpha : Type} [SizeOf alpha] :
    forall {xs : List alpha} {x : alpha}, Membership.mem xs x -> sizeOf x < sizeOf xs
  | [], _, h => False.elim (List.not_mem_nil h)
  | y :: ys, x, h => by
      cases List.mem_cons.mp h with
      | inl he =>
          subst he
          have h1 : sizeOf x < 1 + sizeOf x := by
            rw [Nat.add_comm]; exact Nat.lt_succ_self _
          exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)
      | inr ht =>
          exact Nat.lt_of_lt_of_le (mem_list_sizeOf_lt ht) (Nat.le_add_left _ _)

/-- `lookupKEnv` into `cs.map f` commutes with `Option.map f`. -/
theorem lookupKEnv_map_eq {n : Nat} {alpha beta : Type} (f : alpha -> beta) :
    forall (xs : List (Fin n)) (cs : List alpha) (x : Fin n),
      lookupKEnv xs (cs.map f) x = (lookupKEnv xs cs x).map f
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | y :: ys, c :: cs, x => by
      rw [List.map_cons]; dsimp only [lookupKEnv]
      cases (y == x) with
      | true => rfl
      | false => exact lookupKEnv_map_eq f ys cs x

/-- Injectivity of `encKClosure` on valid closures. -/
theorem encKClosure_inj {Gamma : Type} (P : KProg Gamma) :
    forall {t1 t2 : KTy} {c1 c2 : KClosure P},
      KClosure.Valid P t1 c1 -> KClosure.Valid P t2 c2 ->
      encKClosure P c1 = encKClosure P c2 -> c1 = c2
  | _, _, .mk v1 env1, .mk v2 env2, h1, h2, heq => by
      rw [encKClosure_mk, encKClosure_mk] at heq
      have hterm := congrArg GTree.term heq
      dsimp only [GTree.mkApp] at hterm
      simp only [Term.app.injEq] at hterm
      cases hterm.1
      have hch : encEnvChildren P v1 (env1.map (encKClosure P)) =
          encEnvChildren P v1 (env2.map (encKClosure P)) :=
        list_map_gtree_inj hterm.2
      have hagree : forall x : Fin P.numVars, Membership.mem (freeVarsList P v1) x ->
          lookupKEnv (freeVarsList P v1) env1 x = lookupKEnv (freeVarsList P v1) env2 x := by
        intro x hx
        have hmem := (map_eq_map_mem_k hch x (mem_finPosList x))
        rw [lookupKEnv_map_eq, lookupKEnv_map_eq] at hmem
        match lookupKEnv_some_of_mem h1.2.length_eq hx,
            lookupKEnv_some_of_mem h2.2.length_eq hx with
        | Exists.intro cl1 hlk1, Exists.intro cl2 hlk2 =>
            rw [hlk1, hlk2] at hmem |-
            change encKClosure P cl1 = encKClosure P cl2 at hmem
            have hcl1 := h1.2.lookup_valid hlk1
            have hcl2 := h2.2.lookup_valid hlk2
            have hcl_lt : sizeOf cl1 < sizeOf (KClosure.mk v1 env1) := by
              have h1' : sizeOf cl1 < sizeOf env1 := mem_list_sizeOf_lt (lookupKEnv_mem _ _ _ _ hlk1)
              have h2' : sizeOf env1 <= sizeOf (KClosure.mk v1 env1) := by
                simp only [KClosure.mk.sizeOf_spec]; exact Nat.le_add_left _ _
              exact Nat.lt_of_lt_of_le h1' h2'
            exact congrArg some (encKClosure_inj P hcl1 hcl2 hmem)
      exact congrArg (KClosure.mk v1)
        (KEnvValid.eq_of_lookup_eq (nodup_freeVarsList P v1) h1.2 h2.2 hagree)
termination_by _ _ c1 => sizeOf c1
decreasing_by exact hcl_lt

/-- Injectivity of `encKTree` on well-formed Krivine configurations `(head, args)`. -/
theorem encKTree_inj {Gamma Q : Type} [FinAlpha Gamma] (M : KM Gamma Q)
    {c1 c2 : AnnotatedKAMState M.prog Q} (hc1 : c1.WellFormed) (hc2 : c2.WellFormed)
    (heq : encKTree M c1 = encKTree M c2) :
    c1.head = c2.head /\ c1.args = c2.args := by
  cases hc1 with
  | intro alpha1 ha1 =>
      cases hc2 with
      | intro alpha2 ha2 =>
          cases h1 : c1.head with
          | mk v1 env1 =>
              cases h2 : c2.head with
              | mk v2 env2 =>
                  have hwf1 : c1.WellFormed := Exists.intro alpha1 ha1
                  have hwf2 : c2.WellFormed := Exists.intro alpha2 ha2
                  match encKTree_wf M hwf1 h1, encKTree_wf M hwf2 h2 with
                  | Exists.intro _ heq1, Exists.intro _ heq2 =>
                      rw [heq1, heq2] at heq
                      have hterm := congrArg GTree.term heq
                      dsimp only [GTree.mkApp] at hterm
                      simp only [Term.app.injEq] at hterm
                      cases hterm.1
                      have hch : encEnvChildren M.prog v1 (env1.map (encKClosure M.prog)) ++
                          c1.args.map (encKClosure M.prog) =
                          encEnvChildren M.prog v1 (env2.map (encKClosure M.prog)) ++
                          c2.args.map (encKClosure M.prog) :=
                        list_map_gtree_inj hterm.2
                      have hsplit := List.append_inj hch (by
                        rw [encEnvChildren_length, encEnvChildren_length])
                      have henv1 : KClosure.Valid M.prog alpha1 (.mk v1 env1) := by
                        rw [<- h1]; exact ha1.1
                      have henv2 : KClosure.Valid M.prog alpha2 (.mk v1 env2) := by
                        rw [<- h2]; exact ha2.1
                      have hhd : KClosure.mk v1 env1 = KClosure.mk v1 env2 :=
                        encKClosure_inj M.prog henv1 henv2 (by
                          rw [encKClosure_mk, encKClosure_mk]
                          exact GTree.ext (by dsimp only [GTree.mkApp]; rw [hsplit.1]))
                      have hargs : c1.args = c2.args := by
                        have hgen : forall {ts1 ts2 : List KTy} {cs1 cs2 : List (KClosure M.prog)},
                            ListRel (fun ty c => KClosure.Valid M.prog ty c) ts1 cs1 ->
                            ListRel (fun ty c => KClosure.Valid M.prog ty c) ts2 cs2 ->
                            cs1.map (encKClosure M.prog) = cs2.map (encKClosure M.prog) ->
                            cs1 = cs2 := by
                          intro ts1 ts2 cs1 cs2 hr1 hr2 hm
                          induction hr1 generalizing ts2 cs2 with
                          | nil => cases hr2 with | nil => rfl | cons _ _ => cases hm
                          | cons hc1' _ ih =>
                              cases hr2 with
                              | nil => cases hm
                              | cons hc2' htl2 =>
                                  simp only [List.map_cons, List.cons.injEq] at hm
                                  exact congr (congrArg List.cons (encKClosure_inj M.prog hc1' hc2' hm.1))
                                    (ih htl2 hm.2)
                        exact hgen ha1.2 ha2.2 hsplit.2
                      exact And.intro (congrArg KClosure.mk (congrArg KClosure.node hhd) |> fun _ => hhd)
                        hargs

/-- Injectivity of `encKCfg` on well-formed Krivine configurations. -/
theorem encKCfg_inj {Gamma Q : Type} [FinAlpha Gamma] (M : KM Gamma Q)
    {c1 c2 : AnnotatedKAMState M.prog Q} (hc1 : c1.WellFormed) (hc2 : c2.WellFormed)
    (heq : encKCfg M c1 = encKCfg M c2) : c1 = c2 := by
  dsimp only [encKCfg] at heq
  injection heq with hctrl htree
  injection hctrl with hctrl'
  have hha := encKTree_inj M hc1 hc2 htree
  cases c1; cases c2; dsimp only at hctrl' hha
  subst hctrl'; rw [hha.1, hha.2]

/-! ## Section 2: Disjoint Variable Scheme and Flat AOTPS Compilation -/

/-- Variable encoding `x_j` for environment slot `j : Fin P.numVars` (`name = 4 * j`). -/
def xVar {Gamma : Type} (P : KProg Gamma) (j : Fin P.numVars) : OVar :=
  { order := KTy.ord P.levelBound (P.varTy j), name := 4 * j.1 }

/-- Variable encoding `z_j` for unused/discarded environment slot `j` in deep rules
    (`name = 4 * j + 1`). -/
def zVar {Gamma : Type} (P : KProg Gamma) (j : Fin P.numVars) : OVar :=
  { order := KTy.ord P.levelBound (P.varTy j), name := 4 * j.1 + 1 }

/-- Variable encoding `y_r` for stack argument position `r` of type `ty` (`name = 4 * r + 2`). -/
def yVar (l r : Nat) (ty : KTy) : OVar :=
  { order := KTy.ord l ty, name := 4 * r + 2 }

/-- Full `P.numVars` tuple of `xVar` variable terms. -/
def xVarList {Gamma : Type} (P : KProg Gamma) : List (Term (KSym P) OVar) :=
  (finPosList P.numVars).map (fun j => Term.var (xVar P j))

/-- Full `P.numVars` tuple of `zVar` variable terms. -/
def zVarList {Gamma : Type} (P : KProg Gamma) : List (Term (KSym P) OVar) :=
  (finPosList P.numVars).map (fun j => Term.var (zVar P j))

/-- Curried list of `yVar` terms starting at stack offset `start` over argument types `tys`. -/
def yVarList (l : Nat) {Sigma : Type} : Nat -> List KTy -> List (Term Sigma OVar)
  | _, [] => []
  | start, ty :: tys => Term.var (yVar l start ty) :: yVarList l (start + 1) tys

/-- `yVarList` preserves list length. -/
theorem yVarList_length (l : Nat) {Sigma : Type} :
    forall (start : Nat) (tys : List KTy), (yVarList (Sigma := Sigma) l start tys).length = tys.length
  | _, [] => rfl
  | start, _ :: tys => congrArg Nat.succ (yVarList_length l (start + 1) tys)

/-- Variables occurring in `yVarList` have `name = 4 * r + 2` for some `r >= start`. -/
theorem mem_varList_yVarList (l : Nat) {Sigma : Type} :
    forall (start : Nat) (tys : List KTy) (v : OVar),
      Membership.mem ((yVarList (Sigma := Sigma) l start tys).flatMap Term.varList) v ->
      Exists (fun idx : Fin tys.length =>
        v = yVar l (start + idx.1) (tys.get idx))
  | _, [], _, h => False.elim (List.not_mem_nil h)
  | start, ty :: tys, v, h => by
      dsimp only [yVarList] at h
      rw [List.flatMap_cons, Term.varList, List.singleton_append] at h
      cases List.mem_cons.mp h with
      | inl he =>
          subst he
          refine Exists.intro (Fin.mk 0 (Nat.zero_lt_succ _)) ?_
          rw [Nat.add_zero]; rfl
      | inr htl =>
          match mem_varList_yVarList l (start + 1) tys v htl with
          | Exists.intro idx hidx =>
              refine Exists.intro (Fin.mk (idx.1 + 1) (Nat.succ_lt_succ idx.isLt)) ?_
              dsimp only at hidx |-
              rw [Nat.add_assoc, Nat.add_comm 1 idx.1] at hidx
              exact hidx

/-- Helper: `finLeft n x` lists all `Fin n` indices strictly below `x`. -/
def finLeft (n : Nat) (x : Fin n) : List (Fin n) :=
  (finPosList x.1).map (fun j => Fin.mk j.1 (Nat.lt_trans j.isLt x.isLt))

/-- Arithmetic helper `x.1 + 1 + j < n` for `j < n - (x.1 + 1)`. -/
private theorem add_succ_lt_of_lt_sub {n : Nat} (x : Fin n) {j : Nat} (hj : j < n - (x.1 + 1)) :
    x.1 + 1 + j < n := by
  have hx1 : x.1 + 1 <= n := Nat.succ_le_of_lt x.isLt
  have h1 := Nat.add_lt_add_left hj (x.1 + 1)
  rw [Nat.add_sub_cancel' hx1] at h1
  exact h1

/-- Helper: `finRight n x` lists all `Fin n` indices strictly above `x`. -/
def finRight (n : Nat) (x : Fin n) : List (Fin n) :=
  (finPosList (n - (x.1 + 1))).map (fun j => Fin.mk (x.1 + 1 + j.1) (add_succ_lt_of_lt_sub x j.isLt))

/-- Length of `finLeft n x`. -/
theorem finLeft_length (n : Nat) (x : Fin n) : (finLeft n x).length = x.1 := by
  dsimp only [finLeft]; rw [list_map_length, finPosList_length]

/-- Length of `finRight n x`. -/
theorem finRight_length (n : Nat) (x : Fin n) : (finRight n x).length = n - (x.1 + 1) := by
  dsimp only [finRight]; rw [list_map_length, finPosList_length]

/-- Helper: `finPosList (n + 1)` shifts `(finPosList n).map Fin.succ`. -/
private theorem finPosList_succ_eq (n : Nat) :
    finPosList (n + 1) = Fin.mk 0 (Nat.zero_lt_succ n) :: (finPosList n).map Fin.succ := rfl

/-- `finPosList n` splits at `x` into `finLeft n x ++ [x] ++ finRight n x`. -/
theorem finPosList_split :
    forall (n : Nat) (x : Fin n), finPosList n = finLeft n x ++ [x] ++ finRight n x
  | 0, x => Fin.elim0 x
  | n + 1, Fin.mk 0 hlt => by
      dsimp only [finLeft, finPosList, List.map_nil, List.nil_append, List.singleton_append, finRight]
      have hsub : n + 1 - (0 + 1) = n := Nat.add_sub_cancel_left 1 n |> fun h => by
        rw [Nat.add_comm] at h; exact h
      have hcongr : forall (m1 m2 : Nat) (hm : m1 = m2)
          (f1 : Fin m1 -> Fin (n + 1)) (f2 : Fin m2 -> Fin (n + 1)),
          (forall (k : Nat) (hk1 : k < m1) (hk2 : k < m2),
            f1 (Fin.mk k hk1) = f2 (Fin.mk k hk2)) ->
          (finPosList m1).map f1 = (finPosList m2).map f2 := by
        intro m1 m2 hm; subst hm
        intro f1 f2 hf
        refine List.map_congr_left (fun j _ => hf j.1 j.isLt j.isLt)
      exact congrArg (List.cons (Fin.mk 0 hlt)) (hcongr n (n + 1 - (0 + 1)) hsub.symm
        Fin.succ (fun j => Fin.mk (0 + 1 + j.1) (add_succ_lt_of_lt_sub (Fin.mk 0 hlt) j.isLt))
        (fun k _ _ => Fin.ext (by dsimp only [Fin.succ]; rw [Nat.zero_add, Nat.add_comm])))
  | n + 1, Fin.mk (k + 1) hlt => by
      have hk : k < n := Nat.lt_of_succ_lt_succ hlt
      have ih := finPosList_split n (Fin.mk k hk)
      have hmap : (finPosList (n + 1)) =
          Fin.mk 0 (Nat.zero_lt_succ n) :: (finLeft n (Fin.mk k hk)).map Fin.succ ++
            [Fin.mk (k + 1) hlt] ++ (finRight n (Fin.mk k hk)).map Fin.succ := by
        rw [finPosList_succ_eq, ih, List.map_append, List.map_append, List.map_cons,
          List.map_nil, List.cons_append, List.cons_append]; rfl
      rw [hmap]
      have hL : finLeft (n + 1) (Fin.mk (k + 1) hlt) =
          Fin.mk 0 (Nat.zero_lt_succ n) :: (finLeft n (Fin.mk k hk)).map Fin.succ := by
        dsimp only [finLeft]
        rw [finPosList_succ_eq, List.map_cons, List.map_map, List.map_map]
        refine congrArg (List.cons (Fin.mk 0 (Nat.zero_lt_succ n))) (List.map_congr_left (fun j _ => rfl))
      have hR : finRight (n + 1) (Fin.mk (k + 1) hlt) = (finRight n (Fin.mk k hk)).map Fin.succ := by
        dsimp only [finRight]
        have hsub : n + 1 - (k + 1 + 1) = n - (k + 1) := by
          rw [Nat.add_comm k 1, Nat.succ_sub_succ_eq_sub]
        have hcongr : forall (m1 m2 : Nat) (hm : m1 = m2)
            (f1 : Fin m1 -> Fin (n + 1)) (f2 : Fin m2 -> Fin (n + 1)),
            (forall (j : Nat) (hj1 : j < m1) (hj2 : j < m2),
              f1 (Fin.mk j hj1) = f2 (Fin.mk j hj2)) ->
            (finPosList m1).map f1 = (finPosList m2).map f2 := by
          intro m1 m2 hm; subst hm
          intro f1 f2 hf; exact List.map_congr_left (fun j _ => hf j.1 j.isLt j.isLt)
        rw [List.map_map]
        exact hcongr (n + 1 - (k + 1 + 1)) (n - (k + 1)) hsub _ _ (fun j _ _ =>
          Fin.ext (by dsimp only [Fin.succ, Function.comp_def]; rw [Nat.add_right_comm (k + 1) 1 j]))
      rw [hL, hR]

/-! ## Section 2: Flat Order-`l` AOTPS Compilation (`krivToAOTPS`) -/

/-- Modulo-4 uniqueness for `4 * a + r` with remainders `< 4`. -/
private theorem mul4_add_inj {a b r1 r2 : Nat} (hr1 : r1 < 4) (hr2 : r2 < 4)
    (heq : 4 * a + r1 = 4 * b + r2) : a = b /\ r1 = r2 := by
  have hm1 : (4 * a + r1) % 4 = r1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1]
  have hm2 : (4 * b + r2) % 4 = r2 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr2]
  have hr : r1 = r2 := by rw [<- hm1, <- hm2, heq]
  subst hr
  exact And.intro (Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 3) (Nat.add_right_cancel heq)) rfl

/-- Injectivity of `xVar P`. -/
theorem xVar_inj {Gamma : Type} (P : KProg Gamma) {j1 j2 : Fin P.numVars}
    (h : xVar P j1 = xVar P j2) : j1 = j2 := by
  have hn : 4 * j1.1 + 0 = 4 * j2.1 + 0 := congrArg OVar.name h
  exact Fin.ext (mul4_add_inj (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 3) hn).1

/-- Injectivity of `zVar P`. -/
theorem zVar_inj {Gamma : Type} (P : KProg Gamma) {j1 j2 : Fin P.numVars}
    (h : zVar P j1 = zVar P j2) : j1 = j2 :=
  Fin.ext (mul4_add_inj (Nat.succ_lt_succ (Nat.zero_lt_succ 2))
    (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) (congrArg OVar.name h)).1

/-- Disjointness of `xVar` and `zVar` variables. -/
theorem xVar_ne_zVar {Gamma : Type} (P : KProg Gamma) (j1 j2 : Fin P.numVars) :
    xVar P j1 = zVar P j2 -> False := by
  intro h; have hn : 4 * j1.1 + 0 = 4 * j2.1 + 1 := congrArg OVar.name h
  cases (mul4_add_inj (Nat.zero_lt_succ 3) (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) hn).2

/-- Disjointness of `xVar` and `yVar` variables. -/
theorem xVar_ne_yVar {Gamma : Type} (P : KProg Gamma) (j : Fin P.numVars) (l r : Nat) (ty : KTy) :
    xVar P j = yVar l r ty -> False := by
  intro h; have hn : 4 * j.1 + 0 = 4 * r + 2 := congrArg OVar.name h
  cases (mul4_add_inj (Nat.zero_lt_succ 3)
    (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))) hn).2

/-- Disjointness of `zVar` and `yVar` variables. -/
theorem zVar_ne_yVar {Gamma : Type} (P : KProg Gamma) (j : Fin P.numVars) (l r : Nat) (ty : KTy) :
    zVar P j = yVar l r ty -> False := by
  intro h
  cases (mul4_add_inj (Nat.succ_lt_succ (Nat.zero_lt_succ 2))
    (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))) (congrArg OVar.name h)).2

/-- `varList` of `(xs.map (fun j => Term.var (f j)))` equals `xs.map f`. -/
theorem map_var_varList {Sigma alpha : Type} (f : alpha -> OVar) :
    forall xs : List alpha,
      (xs.map (fun j => Term.var (F := Sigma) (f j))).flatMap Term.varList = xs.map f
  | [] => rfl
  | x :: xs => by
      rw [List.map_cons, List.flatMap_cons, Term.varList, List.singleton_append,
        List.map_cons, map_var_varList f xs]

private theorem wellArity_map_var {Sigma alpha : Type} (rank : Sigma -> Nat) (f : alpha -> OVar)
    (xs : List alpha) (u : Term Sigma OVar)
    (hu : Membership.mem (xs.map (fun j => Term.var (f j))) u) : u.WellArity rank := by
  match List.mem_map.mp hu with | Exists.intro _ (And.intro _ heq) => subst heq; exact Term.WellArity.var _

private theorem all_isVar_map_var {Sigma alpha : Type} (f : alpha -> OVar) :
    forall xs : List alpha, (xs.map (fun j => Term.var (F := Sigma) (f j))).all Term.isVar = true
  | [] => rfl
  | _ :: xs => by rw [List.map_cons, List.all_cons, Term.isVar, Bool.true_and]; exact all_isVar_map_var f xs

private theorem varOrRel_map_var {Sigma alpha : Type} (f : alpha -> OVar) (xs : List alpha)
    (r u : Term Sigma OVar) (hu : Membership.mem (xs.map (fun j => Term.var (f j))) u) :
    IsVarOrRelGround u r := by
  match List.mem_map.mp hu with | Exists.intro a (And.intro _ heq) => subst heq; exact Or.inl (Exists.intro (f a) rfl)

private theorem wellArity_yVarList (l : Nat) {Sigma : Type} (rank : Sigma -> Nat) :
    forall (start : Nat) (tys : List KTy) (u : Term Sigma OVar),
      Membership.mem (yVarList (Sigma := Sigma) l start tys) u -> u.WellArity rank
  | _, [], _, h => False.elim (List.not_mem_nil h)
  | start, _ :: tys, u, h => by
      dsimp only [yVarList] at h
      cases List.mem_cons.mp h with
      | inl he => subst he; exact Term.WellArity.var _
      | inr htl => exact wellArity_yVarList l rank (start + 1) tys u htl

private theorem all_isVar_yVarList (l : Nat) {Sigma : Type} :
    forall (start : Nat) (tys : List KTy),
      (yVarList (Sigma := Sigma) l start tys).all Term.isVar = true
  | _, [] => rfl
  | start, _ :: tys => by
      dsimp only [yVarList]; rw [List.all_cons, Term.isVar, Bool.true_and]
      exact all_isVar_yVarList l (start + 1) tys

private theorem varOrRel_yVarList (l : Nat) {Sigma : Type} (r : Term Sigma OVar) :
    forall (start : Nat) (tys : List KTy) (u : Term Sigma OVar),
      Membership.mem (yVarList (Sigma := Sigma) l start tys) u -> IsVarOrRelGround u r
  | _, [], _, h => False.elim (List.not_mem_nil h)
  | start, _ :: tys, u, h => by
      dsimp only [yVarList] at h
      cases List.mem_cons.mp h with
      | inl he => subst he; exact Or.inl (Exists.intro _ rfl)
      | inr htl => exact varOrRel_yVarList l r (start + 1) tys u htl

private theorem nodup_varList_yVarList (l : Nat) {Sigma : Type} :
    forall (start : Nat) (tys : List KTy),
      ((yVarList (Sigma := Sigma) l start tys).flatMap Term.varList).Nodup
  | _, [] => List.nodup_nil
  | start, ty :: tys => by
      dsimp only [yVarList]
      rw [List.flatMap_cons, Term.varList, List.singleton_append, List.nodup_cons]
      refine And.intro ?_ (nodup_varList_yVarList l (start + 1) tys)
      intro hmem
      match mem_varList_yVarList l (start + 1) tys (yVar l start ty) hmem with
      | Exists.intro idx hidx =>
          have hm := mul4_add_inj (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))
            (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))) (congrArg OVar.name hidx)
          rw [Nat.add_assoc] at hm
          exact Nat.ne_of_lt (Nat.lt_add_of_pos_right (Nat.add_pos_left (Nat.zero_lt_succ 0) idx.1)) hm.1

private theorem nodup_append_disj {alpha : Type} {xs ys : List alpha}
    (hx : xs.Nodup) (hy : ys.Nodup)
    (hdisj : forall a, Membership.mem xs a -> Membership.mem ys a -> False) :
    (xs ++ ys).Nodup :=
  List.nodup_append.mpr (And.intro hx (And.intro hy (fun a ha b hb he => by subst he; exact hdisj a ha hb)))

private theorem ord_bounds_of_lt (l : Nat) {ty : KTy} (hlt : ty.level < l) :
    1 <= KTy.ord l ty /\ KTy.ord l ty <= l :=
  And.intro (Nat.sub_pos_of_lt hlt) (Nat.sub_le l ty.level)

/-- Environment restriction term `restrictXVars P u` replacing non-free variables of `u` with `.bot`. -/
def restrictXVars {Gamma : Type} (P : KProg Gamma) (u : Fin P.numNodes) : List (Term (KSym P) OVar) :=
  (finPosList P.numVars).map (fun j =>
    if (P.nodes u).freeMask j then Term.var (xVar P j)
    else Term.app (.bot (varOrdFin P j)) [])

/-- Length of `restrictXVars P u` equals `P.numVars`. -/
theorem restrictXVars_length {Gamma : Type} (P : KProg Gamma) (u : Fin P.numNodes) :
    (restrictXVars P u).length = P.numVars := by
  dsimp only [restrictXVars]; rw [list_map_length, finPosList_length]

private theorem wellArity_restrictXVars {Gamma : Type} (P : KProg Gamma) (u : Fin P.numNodes) :
    forall t : Term (KSym P) OVar, Membership.mem (restrictXVars P u) t ->
      t.WellArity (krivOrdSym P).rank := by
  intro t ht; dsimp only [restrictXVars] at ht
  match List.mem_map.mp ht with
  | Exists.intro j (And.intro _ heq) =>
      subst heq; cases (P.nodes u).freeMask j with
      | true => exact Term.WellArity.var _
      | false => exact Term.WellArity.app rfl (fun _ h => False.elim (List.not_mem_nil h))

private theorem mem_varList_restrictXVars {Gamma : Type} (P : KProg Gamma) (u : Fin P.numNodes)
    (v : OVar) (hv : Membership.mem ((restrictXVars P u).flatMap Term.varList) v) :
    Exists (fun j : Fin P.numVars => v = xVar P j) := by
  dsimp only [restrictXVars] at hv
  match List.mem_flatMap.mp hv with
  | Exists.intro t (And.intro ht hvt) =>
      match List.mem_map.mp ht with
      | Exists.intro j (And.intro _ heq) =>
          subst heq; cases hfm : (P.nodes u).freeMask j with
          | true =>
              rw [hfm] at hvt; simp only [ite_true, Term.varList_var, List.mem_singleton] at hvt
              exact Exists.intro j hvt
          | false =>
              rw [hfm] at hvt; simp only [Bool.false_eq_true, ite_false, Term.varList_app] at hvt
              cases hvt

/-- Abstraction substitution term `absXVars P body x` feeding `y_0` into `x` and forwarding
    `body`'s remaining free variables from `x_*`, filling absent slots with `.bot`. -/
def absXVars {Gamma : Type} (P : KProg Gamma) (body : Fin P.numNodes) (x : Fin P.numVars) :
    List (Term (KSym P) OVar) :=
  (finPosList P.numVars).map (fun j =>
    if (P.nodes body).freeMask j then
      if j == x then Term.var (yVar P.levelBound 0 (P.varTy x)) else Term.var (xVar P j)
    else Term.app (.bot (varOrdFin P j)) [])

/-- Length of `absXVars P body x` equals `P.numVars`. -/
theorem absXVars_length {Gamma : Type} (P : KProg Gamma) (body : Fin P.numNodes) (x : Fin P.numVars) :
    (absXVars P body x).length = P.numVars := by
  dsimp only [absXVars]; rw [list_map_length, finPosList_length]

private theorem wellArity_absXVars {Gamma : Type} (P : KProg Gamma) (body : Fin P.numNodes)
    (x : Fin P.numVars) :
    forall t : Term (KSym P) OVar, Membership.mem (absXVars P body x) t ->
      t.WellArity (krivOrdSym P).rank := by
  intro t ht; dsimp only [absXVars] at ht
  match List.mem_map.mp ht with
  | Exists.intro j (And.intro _ heq) =>
      subst heq; cases (P.nodes body).freeMask j with
      | false => exact Term.WellArity.app rfl (fun _ h => False.elim (List.not_mem_nil h))
      | true => cases (j == x) <;> exact Term.WellArity.var _

private theorem mem_varList_absXVars {Gamma : Type} (P : KProg Gamma) (body : Fin P.numNodes)
    (x : Fin P.numVars) (hv' : OVar)
    (hv : Membership.mem ((absXVars P body x).flatMap Term.varList) hv') :
    hv' = yVar P.levelBound 0 (P.varTy x) \/ Exists (fun j : Fin P.numVars => hv' = xVar P j) := by
  dsimp only [absXVars] at hv
  match List.mem_flatMap.mp hv with
  | Exists.intro t (And.intro ht hvt) =>
      match List.mem_map.mp ht with
      | Exists.intro j (And.intro _ heq) =>
          subst heq; cases hfm : (P.nodes body).freeMask j with
          | false =>
              rw [hfm] at hvt; simp only [Bool.false_eq_true, ite_false, Term.varList_app] at hvt
              cases hvt
          | true =>
              rw [hfm] at hvt; simp only [ite_true] at hvt
              cases hjx : (j == x) with
              | true =>
                  rw [hjx] at hvt; simp only [ite_true, Term.varList_var, List.mem_singleton] at hvt
                  exact Or.inl hvt
              | false =>
                  rw [hjx] at hvt
                  simp only [Bool.false_eq_true, ite_false, Term.varList_var, List.mem_singleton] at hvt
                  exact Or.inr (Exists.intro j hvt)

/-- Uniform LHS builder for shallow rules `(app)`, `(fix)`, `(lam)`, `(const1)`, `(const2Zero)`. -/
def krivShallowLhs {Gamma : Type} (P : KProg Gamma) (v : Fin P.numNodes) : RuleLHS (KSym P) :=
  RuleLHS.shallow (.marked v) (xVarList P ++ yVarList P.levelBound 0 (P.nodes v).ty.argTys)

private theorem krivShallowLhs_props {Gamma : Type} (P : KProg Gamma) (v : Fin P.numNodes)
    (rhs : Term (KSym P) OVar) :
    let lhs := krivShallowLhs P v
    lhs.toTerm.WellArity (krivOrdSym P).rank /\
    IsLinearTerm lhs.toTerm /\
    (forall x : OVar, lhs.toTerm.hasVar x -> 1 <= x.order /\ x.order <= P.levelBound) /\
    lhs.isFlat = true /\
    (forall u : Term (KSym P) OVar,
      Membership.mem (xVarList P ++ yVarList P.levelBound 0 (P.nodes v).ty.argTys) u ->
      IsVarOrRelGround u rhs) := by
  dsimp only [krivShallowLhs]
  have hwa : (RuleLHS.shallow (.marked v)
      (xVarList P ++ yVarList P.levelBound 0 (P.nodes v).ty.argTys)).toTerm.WellArity
      (krivOrdSym P).rank := by
    refine Term.WellArity.app ?_ (fun u hu => ?_)
    . dsimp only [krivOrdSym, xVarList]
      rw [List.length_append, list_map_length, finPosList_length, yVarList_length, KTy.argTys_length]
    . cases List.mem_append.mp hu with
      | inl hx => exact wellArity_map_var (krivOrdSym P).rank (xVar P) (finPosList P.numVars) u hx
      | inr hy => exact wellArity_yVarList P.levelBound (krivOrdSym P).rank 0 _ u hy
  have hlin : IsLinearTerm
      (RuleLHS.shallow (.marked v)
        (xVarList P ++ yVarList P.levelBound 0 (P.nodes v).ty.argTys)).toTerm := by
    unfold IsLinearTerm RuleLHS.toTerm
    rw [Term.varList_app, List.flatMap_append]
    dsimp only [xVarList]; rw [map_var_varList]
    refine nodup_append_disj (nodup_map_of_inj (fun _ _ h => xVar_inj P h) (nodup_finPosList P.numVars))
      (nodup_varList_yVarList P.levelBound 0 _) (fun a ha hb => ?_)
    match List.mem_map.mp ha, mem_varList_yVarList P.levelBound 0 _ a hb with
    | Exists.intro j (And.intro _ he1), Exists.intro idx he2 =>
        exact xVar_ne_yVar P j P.levelBound (0 + idx.1) _ (he1.trans he2)
  have hord : forall x : OVar,
      (RuleLHS.shallow (.marked v)
        (xVarList P ++ yVarList P.levelBound 0 (P.nodes v).ty.argTys)).toTerm.hasVar x ->
      1 <= x.order /\ x.order <= P.levelBound := by
    intro x hx
    simp only [Term.hasVar, RuleLHS.toTerm, Term.varList_app, List.flatMap_append] at hx
    dsimp only [xVarList] at hx; rw [map_var_varList] at hx
    cases List.mem_append.mp hx with
    | inl hx1 =>
        match List.mem_map.mp hx1 with
        | Exists.intro j (And.intro _ heq) => subst heq; exact ord_bounds_of_lt P.levelBound (P.var_level_lt j)
    | inr hy1 =>
        match mem_varList_yVarList P.levelBound 0 _ x hy1 with
        | Exists.intro idx hidx =>
            subst hidx; exact ord_bounds_of_lt P.levelBound
              (Nat.lt_of_lt_of_le (KTy.arg_level_lt (List.get_mem _ idx)) (P.node_level_le v))
  have hflat : (RuleLHS.shallow (.marked v)
      (xVarList P ++ yVarList P.levelBound 0 (P.nodes v).ty.argTys)).isFlat = true := by
    dsimp only [RuleLHS.isFlat, xVarList]
    rw [List.all_append, all_isVar_map_var, all_isVar_yVarList]; rfl
  have horRel : forall u : Term (KSym P) OVar,
      Membership.mem (xVarList P ++ yVarList P.levelBound 0 (P.nodes v).ty.argTys) u ->
      IsVarOrRelGround u rhs := by
    intro u hu; cases List.mem_append.mp hu with
    | inl hx => exact varOrRel_map_var (xVar P) (finPosList P.numVars) rhs u hx
    | inr hy => exact varOrRel_yVarList P.levelBound rhs 0 _ u hy
  exact And.intro hwa (And.intro hlin (And.intro hord (And.intro hflat horRel)))

/-- Common property predicate for rules emitted by `krivToAOTPS M`. -/
def KrivRuleProps {Gamma Q : Type} [FinAlpha Gamma] (M : KM Gamma Q)
    (rl : AOTPSRule (krivOrdSym M.prog) (KCtrl Q M.ata.trans.length (kmMaxRank M))) : Prop :=
  rl.WellFormed M.prog.levelBound /\ rl.lhs.isFlat = true /\
  (forall x : OVar, rl.lhs.toTerm.hasVar x -> 1 <= x.order) /\
  (M.IsNonDet -> rl.dst.length = 1)

private theorem krivShallowRule_props {Gamma Q : Type} [FinAlpha Gamma] (M : KM Gamma Q)
    (v : Fin M.prog.numNodes) (src : KCtrl Q M.ata.trans.length (kmMaxRank M))
    (rhs : Term (KSym M.prog) OVar) (dst : List (KCtrl Q M.ata.trans.length (kmMaxRank M)))
    (hwaR : rhs.WellArity (krivOrdSym M.prog).rank)
    (hvr : forall y : OVar, rhs.hasVar y -> (krivShallowLhs M.prog v).toTerm.hasVar y)
    (hnd : M.IsNonDet -> dst.length = 1) :
    KrivRuleProps M { lhs := krivShallowLhs M.prog v, src := src, rhs := rhs, dst := dst } := by
  have hsh := krivShallowLhs_props M.prog v rhs
  exact And.intro (And.intro hsh.1 (And.intro hwaR (And.intro hsh.2.1 (And.intro hvr
    (And.intro (fun y hy => (hsh.2.2.1 y hy).2) hsh.2.2.2.2)))))
    (And.intro hsh.2.2.2.1 (And.intro (fun y hy => (hsh.2.2.1 y hy).1) hnd))

/-- Variable rule `(var)`: matches closure `(unmarked u, x_*)` at free variable slot `x` of `v`
    where `nodes[u].ty = nodes[v].ty`, replacing head `v` with `u`. -/
def krivVarRule {Gamma Q : Type} [FinAlpha Gamma] (M : KM Gamma Q) (p : Q)
    (v : Fin M.prog.numNodes) (x : Fin M.prog.numVars) (u : Fin M.prog.numNodes) :
    AOTPSRule (krivOrdSym M.prog) (KCtrl Q M.ata.trans.length (kmMaxRank M)) where
  lhs := RuleLHS.deep (.marked v)
    ((finLeft M.prog.numVars x).map (fun j => Term.var (zVar M.prog j)))
    (.unmarked u)
    (xVarList M.prog)
    ((finRight M.prog.numVars x).map (fun j => Term.var (zVar M.prog j)) ++
      yVarList M.prog.levelBound 0 (M.prog.nodes v).ty.argTys)
  src := .ctrl p
  rhs := Term.app (.marked u)
    (xVarList M.prog ++ yVarList M.prog.levelBound 0 (M.prog.nodes v).ty.argTys)
  dst := [.ctrl p]

/-- Well-formedness, flatness, order positivity, and singleton `dst` for `krivVarRule`. -/
theorem krivVarRule_props {Gamma Q : Type} [FinAlpha Gamma] (M : KM Gamma Q) (p : Q)
    (v : Fin M.prog.numNodes) (x : Fin M.prog.numVars) (u : Fin M.prog.numNodes)
    (hvar : (M.prog.nodes v).kind = .var x)
    (hty : (M.prog.nodes u).ty = (M.prog.nodes v).ty) :
    KrivRuleProps M (krivVarRule M p v x u) := by
  let P := M.prog
  have hwaL : (krivVarRule M p v x u).lhs.toTerm.WellArity (krivOrdSym P).rank := by
    refine Term.WellArity.app ?_ (fun t ht => ?_)
    . dsimp only [krivVarRule, krivOrdSym]
      rw [List.length_append, List.length_append, List.length_singleton, List.length_append,
        list_map_length, list_map_length, finLeft_length, finRight_length, yVarList_length, KTy.argTys_length]
      calc x.1 + 1 + (P.numVars - (x.1 + 1) + (P.nodes v).ty.arity)
          = (x.1 + 1 + (P.numVars - (x.1 + 1))) + (P.nodes v).ty.arity :=
            (Nat.add_assoc (x.1 + 1) (P.numVars - (x.1 + 1)) _).symm
        _ = P.numVars + (P.nodes v).ty.arity := by rw [Nat.add_sub_cancel' (Nat.succ_le_of_lt x.isLt)]
    . cases List.mem_append.mp ht with
      | inl h1 =>
          cases List.mem_append.mp h1 with
          | inl hl => exact wellArity_map_var (krivOrdSym P).rank (zVar P) _ t hl
          | inr hm =>
              rw [List.mem_singleton.mp hm]
              exact Term.WellArity.app
                (by dsimp only [krivOrdSym, xVarList]; rw [list_map_length, finPosList_length])
                (fun w hw => wellArity_map_var (krivOrdSym P).rank (xVar P) _ w hw)
      | inr hr =>
          cases List.mem_append.mp hr with
          | inl hr1 => exact wellArity_map_var (krivOrdSym P).rank (zVar P) _ t hr1
          | inr hr2 => exact wellArity_yVarList P.levelBound (krivOrdSym P).rank 0 _ t hr2
  have hwaR : (krivVarRule M p v x u).rhs.WellArity (krivOrdSym P).rank := by
    refine Term.WellArity.app ?_ (fun t ht => ?_)
    . dsimp only [krivVarRule, krivOrdSym, xVarList]
      rw [List.length_append, list_map_length, finPosList_length, yVarList_length, KTy.argTys_length, hty]
    . cases List.mem_append.mp ht with
      | inl hx1 => exact wellArity_map_var (krivOrdSym P).rank (xVar P) _ t hx1
      | inr hy1 => exact wellArity_yVarList P.levelBound (krivOrdSym P).rank 0 _ t hy1
  have hvlR : (krivVarRule M p v x u).rhs.varList =
      (finPosList P.numVars).map (xVar P) ++
        (yVarList (Sigma := KSym P) P.levelBound 0 (P.nodes v).ty.argTys).flatMap Term.varList := by
    dsimp only [krivVarRule, xVarList]; rw [Term.varList_app, List.flatMap_append, map_var_varList]
  have hlinL : IsLinearTerm (krivVarRule M p v x u).lhs.toTerm := by
    unfold IsLinearTerm krivVarRule RuleLHS.toTerm; dsimp only
    rw [Term.varList_app, List.flatMap_append, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, Term.varList_app, List.flatMap_append]
    dsimp only [xVarList]; rw [map_var_varList, map_var_varList, map_var_varList]
    have hndZ1 : ((finLeft P.numVars x).map (zVar P)).Nodup :=
      nodup_map_of_inj (fun _ _ h => zVar_inj P h)
        (nodup_map_of_inj (fun _ _ h => Fin.ext (Fin.mk.inj h)) (nodup_finPosList x.1))
    have hndZ2 : ((finRight P.numVars x).map (zVar P)).Nodup :=
      nodup_map_of_inj (fun _ _ h => zVar_inj P h)
        (nodup_map_of_inj (fun _ _ h => Fin.ext (Nat.add_left_cancel (Fin.mk.inj h))) (nodup_finPosList _))
    have hndX : ((finPosList P.numVars).map (xVar P)).Nodup :=
      nodup_map_of_inj (fun _ _ h => xVar_inj P h) (nodup_finPosList P.numVars)
    have h12 : ((finLeft P.numVars x).map (zVar P) ++ (finPosList P.numVars).map (xVar P)).Nodup :=
      nodup_append_disj hndZ1 hndX (fun a ha hb => by
        match List.mem_map.mp ha, List.mem_map.mp hb with
        | Exists.intro _ (And.intro _ e1), Exists.intro _ (And.intro _ e2) =>
            exact xVar_ne_zVar P _ _ (e2.trans e1.symm))
    have h34 : ((finRight P.numVars x).map (zVar P) ++
        (yVarList (Sigma := KSym P) P.levelBound 0 (P.nodes v).ty.argTys).flatMap Term.varList).Nodup :=
      nodup_append_disj hndZ2 (nodup_varList_yVarList P.levelBound 0 _) (fun a ha hb => by
        match List.mem_map.mp ha, mem_varList_yVarList P.levelBound 0 _ a hb with
        | Exists.intro _ (And.intro _ e1), Exists.intro _ e2 =>
            exact zVar_ne_yVar P _ _ _ _ (e1.trans e2))
    refine nodup_append_disj h12 h34 (fun a ha hb => ?_)
    cases List.mem_append.mp ha with
    | inl hal =>
        cases List.mem_append.mp hb with
        | inl hbl =>
            match List.mem_map.mp hal, List.mem_map.mp hbl with
            | Exists.intro j1 (And.intro hj1 e1), Exists.intro j2 (And.intro hj2 e2) =>
                have hj := zVar_inj P (e1.trans e2.symm); subst hj
                match List.mem_map.mp hj1, List.mem_map.mp hj2 with
                | Exists.intro a1 (And.intro _ ea1), Exists.intro a2 (And.intro _ ea2) =>
                    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le a1.isLt
                      (Nat.le_trans (Nat.le_succ x.1) (Nat.le_add_right _ a2.1)))
                      ((congrArg Fin.val ea1).trans (congrArg Fin.val ea2).symm)
        | inr hbr =>
            match List.mem_map.mp hal, mem_varList_yVarList P.levelBound 0 _ a hbr with
            | Exists.intro _ (And.intro _ e1), Exists.intro _ e2 => exact zVar_ne_yVar P _ _ _ _ (e1.trans e2)
    | inr har =>
        cases List.mem_append.mp hb with
        | inl hbl =>
            match List.mem_map.mp har, List.mem_map.mp hbl with
            | Exists.intro _ (And.intro _ e1), Exists.intro _ (And.intro _ e2) =>
                exact xVar_ne_zVar P _ _ (e1.trans e2.symm)
        | inr hbr =>
            match List.mem_map.mp har, mem_varList_yVarList P.levelBound 0 _ a hbr with
            | Exists.intro _ (And.intro _ e1), Exists.intro _ e2 => exact xVar_ne_yVar P _ _ _ _ (e1.trans e2)
  have hvr : forall y : OVar, (krivVarRule M p v x u).rhs.hasVar y ->
      (krivVarRule M p v x u).lhs.toTerm.hasVar y := by
    intro y hy; simp only [Term.hasVar] at hy |-; rw [hvlR] at hy
    dsimp only [krivVarRule, RuleLHS.toTerm]; rw [Term.varList_app, List.flatMap_append, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, Term.varList_app, List.flatMap_append]
    cases List.mem_append.mp hy with
    | inl hy1 => exact List.mem_append_left _ (List.mem_append_right _ (by
        dsimp only [xVarList]; rw [map_var_varList]; exact hy1))
    | inr hy2 => exact List.mem_append_right _ (List.mem_append_right _ hy2)
  have hord : forall y : OVar, (krivVarRule M p v x u).lhs.toTerm.hasVar y ->
      1 <= y.order /\ y.order <= P.levelBound := by
    intro y hy
    simp only [Term.hasVar, krivVarRule, RuleLHS.toTerm, Term.varList_app, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, xVarList, map_var_varList] at hy
    rcases List.mem_append.mp hy with hy1 | hy2
    . rcases List.mem_append.mp hy1 with hz1 | hx1
      . match List.mem_map.mp hz1 with
        | Exists.intro j (And.intro _ he) => subst he; exact ord_bounds_of_lt P.levelBound (P.var_level_lt j)
      . match List.mem_map.mp hx1 with
        | Exists.intro j (And.intro _ he) => subst he; exact ord_bounds_of_lt P.levelBound (P.var_level_lt j)
    . rcases List.mem_append.mp hy2 with hz2 | hy2'
      . match List.mem_map.mp hz2 with
        | Exists.intro j (And.intro _ he) => subst he; exact ord_bounds_of_lt P.levelBound (P.var_level_lt j)
      . match mem_varList_yVarList P.levelBound 0 _ y hy2' with
        | Exists.intro idx he =>
            subst he; exact ord_bounds_of_lt P.levelBound
              (Nat.lt_of_lt_of_le (KTy.arg_level_lt (List.get_mem _ idx)) (P.node_level_le v))
  have houter : forall t, Membership.mem
      ((finLeft P.numVars x).map (fun j => Term.var (zVar P j)) ++
        ((finRight P.numVars x).map (fun j => Term.var (zVar P j)) ++
          yVarList P.levelBound 0 (P.nodes v).ty.argTys)) t ->
      IsVarOrRelGround t (krivVarRule M p v x u).rhs := by
    intro t ht; cases List.mem_append.mp ht with
    | inl hl => exact varOrRel_map_var (zVar P) _ _ t hl
    | inr hr =>
        cases List.mem_append.mp hr with
        | inl hr1 => exact varOrRel_map_var (zVar P) _ _ t hr1
        | inr hr2 => exact varOrRel_yVarList P.levelBound _ 0 _ t hr2
  have hordCond : forall t, Membership.mem
      ((finLeft P.numVars x).map (fun j => Term.var (zVar P j)) ++
        ((finRight P.numVars x).map (fun j => Term.var (zVar P j)) ++
          yVarList P.levelBound 0 (P.nodes v).ty.argTys)) t ->
      termOrder (krivOrdSym P) t <= (krivOrdSym P).ord (.unmarked u) ->
      RelGround t (krivVarRule M p v x u).rhs := by
    intro t ht hle
    have hnotZ : forall j : Fin P.numVars,
        RelGround (Term.var (F := KSym P) (zVar P j)) (krivVarRule M p v x u).rhs := by
      intro j y hy hhas
      rw [Term.hasVar, Term.varList, List.mem_singleton] at hy; subst hy
      rw [Term.hasVar, hvlR] at hhas
      cases List.mem_append.mp hhas with
      | inl hx1 => match List.mem_map.mp hx1 with | Exists.intro _ (And.intro _ he) => exact xVar_ne_zVar P _ _ he
      | inr hy1 =>
          match mem_varList_yVarList P.levelBound 0 _ (zVar P j) hy1 with
          | Exists.intro _ he => exact zVar_ne_yVar P _ _ _ _ he
    cases List.mem_append.mp ht with
    | inl hl => match List.mem_map.mp hl with | Exists.intro j (And.intro _ he) => subst he; exact hnotZ j
    | inr hr =>
        cases List.mem_append.mp hr with
        | inl hr1 => match List.mem_map.mp hr1 with | Exists.intro j (And.intro _ he) => subst he; exact hnotZ j
        | inr hr2 =>
            exfalso
            cases t with
            | app _ _ =>
                have hal := List.all_eq_true.mp (all_isVar_yVarList P.levelBound (Sigma := KSym P) 0 _) _ hr2
                cases hal
            | var o =>
                have ho : Membership.mem
                    ((yVarList (Sigma := KSym P) P.levelBound 0 (P.nodes v).ty.argTys).flatMap Term.varList) o :=
                  List.mem_flatMap.mpr (Exists.intro (.var o) (And.intro hr2
                    (by rw [Term.varList_var]; exact List.mem_singleton_self _)))
                match mem_varList_yVarList P.levelBound 0 _ o ho with
                | Exists.intro idx he =>
                    subst he; dsimp only [termOrder, yVar] at hle
                    have hult : (P.nodes u).ty.level < P.levelBound := by
                      rw [hty, (P.var_wf v x hvar).1]; exact P.var_level_lt x
                    rw [krivOrdSym_unmarked_of_lt P u hult, hty] at hle
                    exact Nat.not_le_of_gt
                      (KTy.ord_gt_of_mem_argTys (P.node_level_le v) (List.get_mem _ idx)).2 hle
  have hflat : (krivVarRule M p v x u).lhs.isFlat = true := by
    dsimp only [krivVarRule, RuleLHS.isFlat, xVarList]
    rw [all_isVar_map_var, all_isVar_map_var, List.all_append, all_isVar_map_var, all_isVar_yVarList]; rfl
  exact And.intro
    (And.intro hwaL (And.intro hwaR (And.intro hlinL (And.intro hvr
      (And.intro (fun y hy => (hord y hy).2) (And.intro houter
        (And.intro (fun t ht => varOrRel_map_var (xVar P) _ _ t ht) hordCond)))))))
    (And.intro hflat (And.intro (fun y hy => (hord y hy).1) (fun _ => rfl)))

/-- Application rule `(app)`: replaces `.marked v` with `.marked fn` pushing `.unmarked arg` closure. -/
def krivAppRule {Gamma Q : Type} [FinAlpha Gamma] (M : KM Gamma Q) (p : Q)
    (v fn arg : Fin M.prog.numNodes) :
    AOTPSRule (krivOrdSym M.prog) (KCtrl Q M.ata.trans.length (kmMaxRank M)) where
  lhs := krivShallowLhs M.prog v
  src := .ctrl p
  rhs := Term.app (.marked fn)
    (restrictXVars M.prog fn ++ [Term.app (.unmarked arg) (restrictXVars M.prog arg)] ++
      yVarList M.prog.levelBound 0 (M.prog.nodes v).ty.argTys)
  dst := [.ctrl p]

/-- Well-formedness, flatness, order positivity, and singleton `dst` for `krivAppRule`. -/
theorem krivAppRule_props {Gamma Q : Type} [FinAlpha Gamma] (M : KM Gamma Q) (p : Q)
    (v fn arg : Fin M.prog.numNodes) (happ : (M.prog.nodes v).kind = .app fn arg) :
    KrivRuleProps M (krivAppRule M p v fn arg) := by
  let P := M.prog
  have hwf := P.app_wf v fn arg happ
  refine krivShallowRule_props M v (.ctrl p) (krivAppRule M p v fn arg).rhs [.ctrl p] ?_ ?_ (fun _ => rfl)
  . refine Term.WellArity.app ?_ (fun t ht => ?_)
    . dsimp only [krivAppRule, krivOrdSym]
      rw [List.length_append, List.length_append, List.length_singleton,
        restrictXVars_length, yVarList_length, KTy.argTys_length, hwf.2.2.1]
      exact Nat.add_assoc _ _ _
    . cases List.mem_append.mp ht with
      | inl h1 =>
          cases List.mem_append.mp h1 with
          | inl hf => exact wellArity_restrictXVars P fn t hf
          | inr ha =>
              rw [List.mem_singleton.mp ha]
              exact Term.WellArity.app (by dsimp only [krivOrdSym]; exact restrictXVars_length P arg)
                (fun w hw => wellArity_restrictXVars P arg w hw)
      | inr hy => exact wellArity_yVarList P.levelBound (krivOrdSym P).rank 0 _ t hy
  . intro y hy
    simp only [Term.hasVar, krivAppRule, Term.varList_app, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil] at hy
    rw [Term.hasVar]; dsimp only [krivShallowLhs, RuleLHS.toTerm]
    rw [Term.varList_app, List.flatMap_append]
    rcases List.mem_append.mp hy with h1 | hy3
    . rcases List.mem_append.mp h1 with hf | ha
      . match mem_varList_restrictXVars P fn y hf with
        | Exists.intro j he =>
            subst he; refine List.mem_append_left _ ?_
            dsimp only [xVarList]; rw [map_var_varList]
            exact List.mem_map.mpr (Exists.intro j (And.intro (mem_finPosList j) rfl))
      . match mem_varList_restrictXVars P arg y ha with
        | Exists.intro j he =>
            subst he; refine List.mem_append_left _ ?_
            dsimp only [xVarList]; rw [map_var_varList]
            exact List.mem_map.mpr (Exists.intro j (And.intro (mem_finPosList j) rfl))
    . exact List.mem_append_right _ hy3

/-- Fixpoint rule `(fix)`: replaces `.marked v` with `.marked body` pushing `.unmarked v` closure. -/
def krivFixRule {Gamma Q : Type} [FinAlpha Gamma] (M : KM Gamma Q) (p : Q)
    (v body : Fin M.prog.numNodes) :
    AOTPSRule (krivOrdSym M.prog) (KCtrl Q M.ata.trans.length (kmMaxRank M)) where
  lhs := krivShallowLhs M.prog v
  src := .ctrl p
  rhs := Term.app (.marked body)
    (xVarList M.prog ++ [Term.app (.unmarked v) (xVarList M.prog)] ++
      yVarList M.prog.levelBound 0 (M.prog.nodes v).ty.argTys)
  dst := [.ctrl p]

/-- Well-formedness, flatness, order positivity, and singleton `dst` for `krivFixRule`. -/
theorem krivFixRule_props {Gamma Q : Type} [FinAlpha Gamma] (M : KM Gamma Q) (p : Q)
    (v body : Fin M.prog.numNodes) (hfix : (M.prog.nodes v).kind = .fix body) :
    KrivRuleProps M (krivFixRule M p v body) := by
  let P := M.prog
  have hwf := P.fix_wf v body hfix
  refine krivShallowRule_props M v (.ctrl p) (krivFixRule M p v body).rhs [.ctrl p] ?_ ?_ (fun _ => rfl)
  . refine Term.WellArity.app ?_ (fun t ht => ?_)
    . dsimp only [krivFixRule, krivOrdSym, xVarList]
      rw [List.length_append, List.length_append, List.length_singleton,
        list_map_length, finPosList_length, yVarList_length, KTy.argTys_length, hwf.2.1]
      exact Nat.add_assoc _ _ _
    . cases List.mem_append.mp ht with
      | inl h1 =>
          cases List.mem_append.mp h1 with
          | inl hx => exact wellArity_map_var (krivOrdSym P).rank (xVar P) _ t hx
          | inr hv =>
              rw [List.mem_singleton.mp hv]
              exact Term.WellArity.app (by dsimp only [krivOrdSym, xVarList]; rw [list_map_length, finPosList_length])
                (fun w hw => wellArity_map_var (krivOrdSym P).rank (xVar P) _ w hw)
      | inr hy => exact wellArity_yVarList P.levelBound (krivOrdSym P).rank 0 _ t hy
  . intro y hy
    simp only [Term.hasVar, krivFixRule, Term.varList_app, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, xVarList, map_var_varList] at hy
    rw [Term.hasVar]; dsimp only [krivShallowLhs, RuleLHS.toTerm]
    rw [Term.varList_app, List.flatMap_append]; dsimp only [xVarList]; rw [map_var_varList]
    rcases List.mem_append.mp hy with h1 | hy3
    . rcases List.mem_append.mp h1 with hx1 | hx2
      . exact List.mem_append_left _ hx1
      . exact List.mem_append_left _ hx2
    . exact List.mem_append_right _ hy3

/-- Expansion of `yVarList` on a `.lam` node's argument type list. -/
theorem yVarList_lam {Gamma : Type} (P : KProg Gamma) (v body : Fin P.numNodes) (x : Fin P.numVars)
    (hlam : (P.nodes v).kind = .lam x body) :
    yVarList (Sigma := KSym P) P.levelBound 0 (P.nodes v).ty.argTys =
      Term.var (yVar P.levelBound 0 (P.varTy x)) :: yVarList P.levelBound 1 (P.nodes body).ty.argTys := by
  rw [(P.lam_wf v x body hlam).2.1]; rfl

/-- Abstraction rule `(abs)`: consumes `y_0`, placing it in `x` (if free in `body`) and forwarding
    remaining free variables of `body` from `x_*`. -/
def krivAbsRule {Gamma Q : Type} [FinAlpha Gamma] (M : KM Gamma Q) (p : Q)
    (v : Fin M.prog.numNodes) (x : Fin M.prog.numVars) (body : Fin M.prog.numNodes) :
    AOTPSRule (krivOrdSym M.prog) (KCtrl Q M.ata.trans.length (kmMaxRank M)) where
  lhs := krivShallowLhs M.prog v
  src := .ctrl p
  rhs := Term.app (.marked body)
    (absXVars M.prog body x ++ yVarList M.prog.levelBound 1 (M.prog.nodes body).ty.argTys)
  dst := [.ctrl p]

/-- Well-formedness, flatness, order positivity, and singleton `dst` for `krivAbsRule`. -/
theorem krivAbsRule_props {Gamma Q : Type} [FinAlpha Gamma] (M : KM Gamma Q) (p : Q)
    (v : Fin M.prog.numNodes) (x : Fin M.prog.numVars) (body : Fin M.prog.numNodes)
    (hlam : (M.prog.nodes v).kind = .lam x body) :
    KrivRuleProps M (krivAbsRule M p v x body) := by
  let P := M.prog
  refine krivShallowRule_props M v (.ctrl p) (krivAbsRule M p v x body).rhs [.ctrl p] ?_ ?_ (fun _ => rfl)
  . refine Term.WellArity.app ?_ (fun t ht => ?_)
    . dsimp only [krivAbsRule, krivOrdSym]
      rw [List.length_append, absXVars_length, yVarList_length, KTy.argTys_length]
    . cases List.mem_append.mp ht with
      | inl ha => exact wellArity_absXVars P body x t ha
      | inr hy => exact wellArity_yVarList P.levelBound (krivOrdSym P).rank 1 _ t hy
  . intro y hy
    simp only [Term.hasVar, krivAbsRule, Term.varList_app, List.flatMap_append] at hy
    rw [Term.hasVar]; dsimp only [krivShallowLhs, RuleLHS.toTerm]
    rw [Term.varList_app, List.flatMap_append, yVarList_lam P v body x hlam,
      List.flatMap_cons, Term.varList, List.singleton_append]
    cases List.mem_append.mp hy with
    | inl ha =>
        cases mem_varList_absXVars P body x y ha with
        | inl hy0 => subst hy0; exact List.mem_append_right _ (List.mem_cons_self ..)
        | inr hxj =>
            match hxj with
            | Exists.intro j he =>
                subst he; refine List.mem_append_left _ ?_
                dsimp only [xVarList]; rw [map_var_varList]
                exact List.mem_map.mpr (Exists.intro j (And.intro (mem_finPosList j) rfl))
    | inr hy1 => exact List.mem_append_right _ (List.mem_cons_of_mem _ hy1)

/-- Argument type list equation for a `.const` node. -/
theorem const_argTys {Gamma : Type} (P : KProg Gamma) (v : Fin P.numNodes) (a : Gamma)
    (hconst : (P.nodes v).kind = .const a) :
    (P.nodes v).ty.argTys = List.replicate (P.gammaRank a) .base := by
  rw [(P.const_wf v a hconst).1, KTy.baseChain_argTys]

/-- Embed constant argument index `i < gammaRank a` into `Fin (kmMaxRank M)`. -/
def finToMaxRank {Gamma Q : Type} [FinAlpha Gamma] (M : KM Gamma Q) (a : Gamma)
    (i : Fin (M.prog.gammaRank a)) : Fin (kmMaxRank M) :=
  Fin.mk i.1 (Nat.lt_of_lt_of_le i.isLt (kmMaxRank_le M a))

/-- First alternating constant rule `(const1)`: branches from `.ctrl tr.state` to `[.acc]` when
    `gammaRank a = 0`, or to `.wait tIdx i` for `i < gammaRank a`. -/
def krivConst1Rule {Gamma Q : Type} [FinAlpha Gamma] (M : KM Gamma Q)
    (v : Fin M.prog.numNodes) (tIdx : Fin M.ata.trans.length) :
    AOTPSRule (krivOrdSym M.prog) (KCtrl Q M.ata.trans.length (kmMaxRank M)) :=
  let tr := M.ata.trans[tIdx.1]'tIdx.isLt
  let k := M.prog.gammaRank tr.sym
  { lhs := krivShallowLhs M.prog v
    src := .ctrl tr.state
    rhs := Term.app (.marked v)
      (xVarList M.prog ++ yVarList M.prog.levelBound 0 (M.prog.nodes v).ty.argTys)
    dst := if k == 0 then [.acc] else (finPosList k).map (fun i => .wait tIdx (finToMaxRank M tr.sym i)) }

/-- Well-formedness, flatness, order positivity, and non-det `dst.length = 1` for `krivConst1Rule`. -/
theorem krivConst1Rule_props {Gamma Q : Type} [FinAlpha Gamma] (M : KM Gamma Q)
    (v : Fin M.prog.numNodes) (tIdx : Fin M.ata.trans.length) :
    KrivRuleProps M (krivConst1Rule M v tIdx) := by
  let P := M.prog
  let tr := M.ata.trans[tIdx.1]'tIdx.isLt
  refine krivShallowRule_props M v (.ctrl tr.state) _ _
    (krivShallowLhs_props P v (krivConst1Rule M v tIdx).rhs).1 (fun _ hy => hy) ?_
  intro hndM
  cases hk : (P.gammaRank tr.sym == 0) with
  | true => simp only [ite_true, List.length_singleton]
  | false =>
      simp only [Bool.false_eq_true, ite_false, list_map_length, finPosList_length]
      exact Nat.le_antisymm (hndM.2 tr.sym) (Nat.pos_of_ne_zero (fun hz => by rw [hz] at hk; cases hk))

/-- Second constant rule when `tr.children[i] = []`: immediately sinks to `[.acc]`. -/
def krivConst2ZeroRule {Gamma Q : Type} [FinAlpha Gamma] (M : KM Gamma Q)
    (v : Fin M.prog.numNodes) (tIdx : Fin M.ata.trans.length)
    (i : Fin (M.prog.gammaRank (M.ata.trans[tIdx.1]'tIdx.isLt).sym)) :
    AOTPSRule (krivOrdSym M.prog) (KCtrl Q M.ata.trans.length (kmMaxRank M)) where
  lhs := krivShallowLhs M.prog v
  src := .wait tIdx (finToMaxRank M (M.ata.trans[tIdx.1]'tIdx.isLt).sym i)
  rhs := Term.app (.marked v)
    (xVarList M.prog ++ yVarList M.prog.levelBound 0 (M.prog.nodes v).ty.argTys)
  dst := [.acc]

/-- Well-formedness, flatness, order positivity, and singleton `dst` for `krivConst2ZeroRule`. -/
theorem krivConst2ZeroRule_props {Gamma Q : Type} [FinAlpha Gamma] (M : KM Gamma Q)
    (v : Fin M.prog.numNodes) (tIdx : Fin M.ata.trans.length)
    (i : Fin (M.prog.gammaRank (M.ata.trans[tIdx.1]'tIdx.isLt).sym)) :
    KrivRuleProps M (krivConst2ZeroRule M v tIdx i) :=
  krivShallowRule_props M v _ _ [.acc]
    (krivShallowLhs_props M.prog v (krivConst2ZeroRule M v tIdx i).rhs).1 (fun _ h => h) (fun _ => rfl)

/-- Child state list at position `i` of transition `tIdx` in `M.ata.trans`. -/
def kmChildStates {Gamma Q : Type} (M : KM Gamma Q) (tIdx : Fin M.ata.trans.length)
    (i : Fin (M.prog.gammaRank (M.ata.trans[tIdx.1]'tIdx.isLt).sym)) : List Q :=
  let tr := M.ata.trans[tIdx.1]'tIdx.isLt
  have hi : i.1 < tr.children.length := by
    rw [M.ata.trans_arity tr (List.getElem_mem tIdx.isLt), M.gammaRank_eq]; exact i.isLt
  tr.children[i.1]'hi

/-- Second constant rule when `tr.children[i]` is non-empty: inspects `i`-th base closure
    `(unmarked u, x_*)` and steps to `childStates.map .ctrl`. -/
def krivConst2LookRule {Gamma Q : Type} [FinAlpha Gamma] (M : KM Gamma Q)
    (v : Fin M.prog.numNodes) (tIdx : Fin M.ata.trans.length)
    (i : Fin (M.prog.gammaRank (M.ata.trans[tIdx.1]'tIdx.isLt).sym)) (u : Fin M.prog.numNodes) :
    AOTPSRule (krivOrdSym M.prog) (KCtrl Q M.ata.trans.length (kmMaxRank M)) :=
  let tr := M.ata.trans[tIdx.1]'tIdx.isLt
  let k := M.prog.gammaRank tr.sym
  { lhs := RuleLHS.deep (.marked v)
      (zVarList M.prog ++ yVarList M.prog.levelBound 0 (List.replicate i.1 .base))
      (.unmarked u)
      (xVarList M.prog)
      (yVarList M.prog.levelBound (i.1 + 1) (List.replicate (k - (i.1 + 1)) .base))
    src := .wait tIdx (finToMaxRank M tr.sym i)
    rhs := Term.app (.marked u) (xVarList M.prog)
    dst := (kmChildStates M tIdx i).map KCtrl.ctrl }

/-- Well-formedness, flatness, order positivity, and non-det `dst.length = 1` for `krivConst2LookRule`. -/
theorem krivConst2LookRule_props {Gamma Q : Type} [FinAlpha Gamma] (M : KM Gamma Q)
    (v : Fin M.prog.numNodes) (tIdx : Fin M.ata.trans.length)
    (i : Fin (M.prog.gammaRank (M.ata.trans[tIdx.1]'tIdx.isLt).sym)) (u : Fin M.prog.numNodes)
    (hconst : (M.prog.nodes v).kind = .const (M.ata.trans[tIdx.1]'tIdx.isLt).sym)
    (htyU : (M.prog.nodes u).ty = .base)
    (hne : (kmChildStates M tIdx i).isEmpty = false) :
    KrivRuleProps M (krivConst2LookRule M v tIdx i u) := by
  let P := M.prog
  let tr := M.ata.trans[tIdx.1]'tIdx.isLt
  let k := P.gammaRank tr.sym
  have hvAr : (P.nodes v).ty.arity = k := by rw [(P.const_wf v tr.sym hconst).1, KTy.baseChain_arity]
  have huAr : (P.nodes u).ty.arity = 0 := by rw [htyU]; rfl
  have hwaL : (krivConst2LookRule M v tIdx i u).lhs.toTerm.WellArity (krivOrdSym P).rank := by
    refine Term.WellArity.app ?_ (fun t ht => ?_)
    . dsimp only [krivConst2LookRule, krivOrdSym, zVarList]
      rw [hvAr, List.length_append, List.length_append, List.length_singleton, List.length_append,
        list_map_length, finPosList_length, yVarList_length, List.length_replicate,
        yVarList_length, List.length_replicate, Nat.add_assoc P.numVars i.1 1,
        Nat.add_assoc P.numVars (i.1 + 1) _, Nat.add_sub_cancel' i.isLt]
    . cases List.mem_append.mp ht with
      | inl h1 =>
          cases List.mem_append.mp h1 with
          | inl hl =>
              cases List.mem_append.mp hl with
              | inl hz => exact wellArity_map_var (krivOrdSym P).rank (zVar P) _ t hz
              | inr hy1 => exact wellArity_yVarList P.levelBound (krivOrdSym P).rank 0 _ t hy1
          | inr hm =>
              rw [List.mem_singleton.mp hm]
              exact Term.WellArity.app
                (by dsimp only [krivOrdSym, xVarList]; rw [list_map_length, finPosList_length])
                (fun w hw => wellArity_map_var (krivOrdSym P).rank (xVar P) _ w hw)
      | inr hy2 => exact wellArity_yVarList P.levelBound (krivOrdSym P).rank (i.1 + 1) _ t hy2
  have hwaR : (krivConst2LookRule M v tIdx i u).rhs.WellArity (krivOrdSym P).rank := by
    refine Term.WellArity.app ?_ (fun t ht => wellArity_map_var (krivOrdSym P).rank (xVar P) _ t ht)
    dsimp only [krivConst2LookRule, krivOrdSym, xVarList]
    rw [huAr, Nat.add_zero, list_map_length, finPosList_length]
  have hvlR : (krivConst2LookRule M v tIdx i u).rhs.varList = (finPosList P.numVars).map (xVar P) := by
    dsimp only [krivConst2LookRule, xVarList]; rw [Term.varList_app, map_var_varList]
  have hlinL : IsLinearTerm (krivConst2LookRule M v tIdx i u).lhs.toTerm := by
    unfold IsLinearTerm krivConst2LookRule RuleLHS.toTerm; dsimp only
    rw [Term.varList_app, List.flatMap_append, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, Term.varList_app, List.flatMap_append]
    dsimp only [zVarList, xVarList]; rw [map_var_varList, map_var_varList]
    have hndZ := nodup_map_of_inj (fun _ _ h => zVar_inj P h) (nodup_finPosList P.numVars)
    have hndX := nodup_map_of_inj (fun _ _ h => xVar_inj P h) (nodup_finPosList P.numVars)
    have h12 := nodup_append_disj hndZ
      (nodup_varList_yVarList P.levelBound (Sigma := KSym P) 0 (List.replicate i.1 .base))
      (fun a ha hb => by
        match List.mem_map.mp ha,
            mem_varList_yVarList P.levelBound (Sigma := KSym P) 0 (List.replicate i.1 .base) a hb with
        | Exists.intro _ (And.intro _ e1), Exists.intro _ e2 => exact zVar_ne_yVar P _ _ _ _ (e1.trans e2))
    have h123 := nodup_append_disj h12 hndX (fun a ha hb => by
      match List.mem_map.mp hb with
      | Exists.intro _ (And.intro _ e2) =>
          cases List.mem_append.mp ha with
          | inl ha1 =>
              match List.mem_map.mp ha1 with
              | Exists.intro _ (And.intro _ e1) => exact xVar_ne_zVar P _ _ (e2.trans e1.symm)
          | inr ha2 =>
              match mem_varList_yVarList P.levelBound (Sigma := KSym P) 0 (List.replicate i.1 .base) a ha2 with
              | Exists.intro _ e1 => exact xVar_ne_yVar P _ _ _ _ (e2.trans e1))
    refine nodup_append_disj h123
      (nodup_varList_yVarList P.levelBound (Sigma := KSym P) (i.1 + 1) (List.replicate (k - (i.1 + 1)) .base))
      (fun a ha hb => ?_)
    match mem_varList_yVarList P.levelBound (Sigma := KSym P) (i.1 + 1) (List.replicate (k - (i.1 + 1)) .base) a hb with
    | Exists.intro idx2 e2 =>
        cases List.mem_append.mp ha with
        | inl ha12 =>
            cases List.mem_append.mp ha12 with
            | inl ha1 =>
                match List.mem_map.mp ha1 with
                | Exists.intro _ (And.intro _ e1) => exact zVar_ne_yVar P _ _ _ _ (e1.trans e2)
            | inr ha2 =>
                match mem_varList_yVarList P.levelBound (Sigma := KSym P) 0 (List.replicate i.1 .base) a ha2 with
                | Exists.intro idx1 e1 =>
                    have hm := mul4_add_inj (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))
                      (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))
                      (congrArg OVar.name (e1.symm.trans e2))
                    have hlt1 : 0 + idx1.1 < i.1 := by
                      rw [Nat.zero_add]; exact Nat.lt_of_lt_of_eq idx1.isLt (List.length_replicate ..)
                    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt1
                      (Nat.le_trans (Nat.le_succ i.1) (Nat.le_add_right _ idx2.1))) hm.1
        | inr ha3 =>
            match List.mem_map.mp ha3 with
            | Exists.intro _ (And.intro _ e1) => exact xVar_ne_yVar P _ _ _ _ (e1.trans e2)
  have hvr : forall y : OVar, (krivConst2LookRule M v tIdx i u).rhs.hasVar y ->
      (krivConst2LookRule M v tIdx i u).lhs.toTerm.hasVar y := by
    intro y hy; rw [Term.hasVar, hvlR] at hy
    rw [Term.hasVar]; dsimp only [krivConst2LookRule, RuleLHS.toTerm]
    rw [Term.varList_app, List.flatMap_append, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, Term.varList_app]
    dsimp only [xVarList]; rw [map_var_varList]
    exact List.mem_append_left _ (List.mem_append_right _ hy)
  have hord : forall y : OVar, (krivConst2LookRule M v tIdx i u).lhs.toTerm.hasVar y ->
      1 <= y.order /\ y.order <= P.levelBound := by
    intro y hy
    simp only [Term.hasVar, krivConst2LookRule, RuleLHS.toTerm, Term.varList_app, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, zVarList, xVarList, map_var_varList] at hy
    rcases List.mem_append.mp hy with h123 | hy2
    . rcases List.mem_append.mp h123 with h12 | hx1
      . rcases List.mem_append.mp h12 with hz | hy1
        . match List.mem_map.mp hz with
          | Exists.intro j (And.intro _ he) => subst he; exact ord_bounds_of_lt P.levelBound (P.var_level_lt j)
        . match mem_varList_yVarList P.levelBound 0 _ y hy1 with
          | Exists.intro idx he =>
              subst he; have hb : (List.replicate i.1 KTy.base).get idx = .base := List.getElem_replicate ..
              dsimp only [yVar]; rw [hb]; exact ord_bounds_of_lt P.levelBound P.level_pos
      . match List.mem_map.mp hx1 with
        | Exists.intro j (And.intro _ he) => subst he; exact ord_bounds_of_lt P.levelBound (P.var_level_lt j)
    . match mem_varList_yVarList P.levelBound (i.1 + 1) _ y hy2 with
      | Exists.intro idx he =>
          subst he; have hb : (List.replicate (k - (i.1 + 1)) KTy.base).get idx = .base := List.getElem_replicate ..
          dsimp only [yVar]; rw [hb]; exact ord_bounds_of_lt P.levelBound P.level_pos
  have houter : forall t, Membership.mem
      ((zVarList P ++ yVarList P.levelBound 0 (List.replicate i.1 .base)) ++
        yVarList P.levelBound (i.1 + 1) (List.replicate (k - (i.1 + 1)) .base)) t ->
      IsVarOrRelGround t (krivConst2LookRule M v tIdx i u).rhs := by
    intro t ht; cases List.mem_append.mp ht with
    | inl h1 =>
        cases List.mem_append.mp h1 with
        | inl hz => exact varOrRel_map_var (zVar P) _ _ t hz
        | inr hy1 => exact varOrRel_yVarList P.levelBound _ 0 _ t hy1
    | inr hy2 => exact varOrRel_yVarList P.levelBound _ (i.1 + 1) _ t hy2
  have hordCond : forall t, Membership.mem
      ((zVarList P ++ yVarList P.levelBound 0 (List.replicate i.1 .base)) ++
        yVarList P.levelBound (i.1 + 1) (List.replicate (k - (i.1 + 1)) .base)) t ->
      termOrder (krivOrdSym P) t <= (krivOrdSym P).ord (.unmarked u) ->
      RelGround t (krivConst2LookRule M v tIdx i u).rhs := by
    intro t ht _ y hy hhas
    rw [Term.hasVar, hvlR] at hhas
    match List.mem_map.mp hhas with
    | Exists.intro j (And.intro _ he) =>
        subst he; rw [Term.hasVar] at hy
        cases List.mem_append.mp ht with
        | inl h1 =>
            cases List.mem_append.mp h1 with
            | inl hz =>
                match List.mem_map.mp hz with
                | Exists.intro jz (And.intro _ ez) =>
                    subst ez; rw [Term.varList_var, List.mem_singleton] at hy
                    exact xVar_ne_zVar P j jz hy
            | inr hy1 =>
                match mem_varList_yVarList P.levelBound (Sigma := KSym P) 0 (List.replicate i.1 .base) (xVar P j)
                    (List.mem_flatMap.mpr (Exists.intro t (And.intro hy1 hy))) with
                | Exists.intro _ ey => exact xVar_ne_yVar P j _ _ _ ey
        | inr hy2 =>
            match mem_varList_yVarList P.levelBound (Sigma := KSym P) (i.1 + 1)
                (List.replicate (k - (i.1 + 1)) .base) (xVar P j)
                (List.mem_flatMap.mpr (Exists.intro t (And.intro hy2 hy))) with
            | Exists.intro _ ey => exact xVar_ne_yVar P j _ _ _ ey
  have hflat : (krivConst2LookRule M v tIdx i u).lhs.isFlat = true := by
    dsimp only [krivConst2LookRule, RuleLHS.isFlat, zVarList, xVarList]
    rw [List.all_append, all_isVar_map_var, all_isVar_yVarList, all_isVar_map_var, all_isVar_yVarList]; rfl
  have hnd : M.IsNonDet -> (krivConst2LookRule M v tIdx i u).dst.length = 1 := by
    intro hndM; dsimp only [krivConst2LookRule]; rw [list_map_length]
    have hle := hndM.1 tr (List.getElem_mem tIdx.isLt) (kmChildStates M tIdx i) (List.getElem_mem _)
    have hpos : 0 < (kmChildStates M tIdx i).length := by
      cases hc : kmChildStates M tIdx i with
      | nil => rw [hc] at hne; cases hne
      | cons _ _ => exact Nat.zero_lt_succ _
    exact Nat.le_antisymm hle hpos
  exact And.intro
    (And.intro hwaL (And.intro hwaR (And.intro hlinL (And.intro hvr
      (And.intro (fun y hy => (hord y hy).2) (And.intro houter
        (And.intro (fun t ht => varOrRel_map_var (xVar P) _ _ t ht) hordCond)))))))
    (And.intro hflat (And.intro (fun y hy => (hord y hy).1) hnd))

/-- Rule list compiled for AST node `v : Fin M.prog.numNodes`. -/
def krivNodeRules {Gamma Q : Type} [FinAlpha Gamma] [FinAlpha Q] [DecidableEq Gamma]
    (M : KM Gamma Q) (v : Fin M.prog.numNodes) :
    List (AOTPSRule (krivOrdSym M.prog) (KCtrl Q M.ata.trans.length (kmMaxRank M))) :=
  match (M.prog.nodes v).kind with
  | .var x => (FinAlpha.univ : List Q).flatMap (fun p =>
      (finPosList M.prog.numNodes).flatMap (fun u =>
        if decide ((M.prog.nodes u).ty = (M.prog.nodes v).ty) then [krivVarRule M p v x u] else []))
  | .app fn arg => (FinAlpha.univ : List Q).map (fun p => krivAppRule M p v fn arg)
  | .fix body => (FinAlpha.univ : List Q).map (fun p => krivFixRule M p v body)
  | .lam x body => (FinAlpha.univ : List Q).map (fun p => krivAbsRule M p v x body)
  | .const a => (finPosList M.ata.trans.length).flatMap (fun tIdx =>
      let tr := M.ata.trans[tIdx.1]'tIdx.isLt
      if decide (tr.sym = a) then
        krivConst1Rule M v tIdx ::
          (finPosList (M.prog.gammaRank tr.sym)).flatMap (fun i =>
            if (kmChildStates M tIdx i).isEmpty then [krivConst2ZeroRule M v tIdx i]
            else (finPosList M.prog.numNodes).flatMap (fun u =>
              if decide ((M.prog.nodes u).ty = (.base : KTy)) then [krivConst2LookRule M v tIdx i u] else []))
      else [])

/-- Every rule in `krivNodeRules M v` satisfies `KrivRuleProps M`. -/
theorem krivNodeRules_props {Gamma Q : Type} [FinAlpha Gamma] [FinAlpha Q] [DecidableEq Gamma]
    (M : KM Gamma Q) (v : Fin M.prog.numNodes) :
    forall rl, Membership.mem (krivNodeRules M v) rl -> KrivRuleProps M rl := by
  intro rl hrl; dsimp only [krivNodeRules] at hrl
  cases hkind : (M.prog.nodes v).kind with
  | var x =>
      rw [hkind] at hrl
      match List.mem_flatMap.mp hrl with
      | Exists.intro p (And.intro _ h1) =>
          match List.mem_flatMap.mp h1 with
          | Exists.intro u (And.intro _ h2) =>
              cases hty : decide ((M.prog.nodes u).ty = (M.prog.nodes v).ty) with
              | false => rw [hty] at h2; simp only [Bool.false_eq_true, ite_false] at h2; cases h2
              | true =>
                  rw [hty] at h2; simp only [ite_true, List.mem_singleton] at h2
                  subst h2; exact krivVarRule_props M p v x u hkind (of_decide_eq_true hty)
  | app fn arg =>
      rw [hkind] at hrl
      match List.mem_map.mp hrl with
      | Exists.intro p (And.intro _ he) => subst he; exact krivAppRule_props M p v fn arg hkind
  | fix body =>
      rw [hkind] at hrl
      match List.mem_map.mp hrl with
      | Exists.intro p (And.intro _ he) => subst he; exact krivFixRule_props M p v body hkind
  | lam x body =>
      rw [hkind] at hrl
      match List.mem_map.mp hrl with
      | Exists.intro p (And.intro _ he) => subst he; exact krivAbsRule_props M p v x body hkind
  | const a =>
      rw [hkind] at hrl
      match List.mem_flatMap.mp hrl with
      | Exists.intro tIdx (And.intro _ h1) =>
          cases hsym : decide ((M.ata.trans[tIdx.1]'tIdx.isLt).sym = a) with
          | false => rw [hsym] at h1; simp only [Bool.false_eq_true, ite_false] at h1; cases h1
          | true =>
              rw [hsym] at h1; simp only [ite_true, List.mem_cons] at h1
              have hconTr : (M.prog.nodes v).kind = .const (M.ata.trans[tIdx.1]'tIdx.isLt).sym := by
                rw [of_decide_eq_true hsym]; exact hkind
              cases h1 with
              | inl he => subst he; exact krivConst1Rule_props M v tIdx
              | inr h2 =>
                  match List.mem_flatMap.mp h2 with
                  | Exists.intro i (And.intro _ h3) =>
                      cases hc : (kmChildStates M tIdx i).isEmpty with
                      | true =>
                          rw [hc] at h3; simp only [ite_true, List.mem_singleton] at h3
                          subst h3; exact krivConst2ZeroRule_props M v tIdx i
                      | false =>
                          rw [hc] at h3; simp only [Bool.false_eq_true, ite_false] at h3
                          match List.mem_flatMap.mp h3 with
                          | Exists.intro u (And.intro _ h4) =>
                              cases hbu : decide ((M.prog.nodes u).ty = (.base : KTy)) with
                              | false => rw [hbu] at h4; simp only [Bool.false_eq_true, ite_false] at h4; cases h4
                              | true =>
                                  rw [hbu] at h4; simp only [ite_true, List.mem_singleton] at h4; subst h4
                                  exact krivConst2LookRule_props M v tIdx i u hconTr (of_decide_eq_true hbu) hc

/-- Compiled order-`l` flat AOTPS `krivToAOTPS M` for an alternating Krivine machine `M` (`Section 4.3`). -/
def krivToAOTPS {Gamma Q : Type} [FinAlpha Gamma] [FinAlpha Q] [DecidableEq Gamma]
    (M : KM Gamma Q) :
    AOTPS (KSym M.prog) (KCtrl Q M.ata.trans.length (kmMaxRank M)) where
  orderBound := M.prog.levelBound
  sym := krivOrdSym M.prog
  sym_order_le := krivOrdSym_le M.prog
  rules := (finPosList M.prog.numNodes).flatMap (krivNodeRules M)
  rules_wf := fun rl hrl => by
    match List.mem_flatMap.mp hrl with | Exists.intro v (And.intro _ hv) => exact (krivNodeRules_props M v rl hv).1

/-- `krivToAOTPS M` is always flat (`IsFlat`). -/
theorem krivToAOTPS_isFlat {Gamma Q : Type} [FinAlpha Gamma] [FinAlpha Q] [DecidableEq Gamma]
    (M : KM Gamma Q) : IsFlat (krivToAOTPS M) := by
  intro rl hrl
  match List.mem_flatMap.mp hrl with
  | Exists.intro v (And.intro _ hv) => exact (krivNodeRules_props M v rl hv).2.1

/-- `krivToAOTPS M` preserves non-determinism (`KM.IsNonDet -> IsNonDet`). -/
theorem krivToAOTPS_isNonDet {Gamma Q : Type} [FinAlpha Gamma] [FinAlpha Q] [DecidableEq Gamma]
    (M : KM Gamma Q) (hnd : M.IsNonDet) : IsNonDet (krivToAOTPS M) := by
  intro rl hrl
  match List.mem_flatMap.mp hrl with
  | Exists.intro v (And.intro _ hv) => exact (krivNodeRules_props M v rl hv).2.2.2 hnd

/-- Every alphabet symbol in `krivToAOTPS M` has positive order (`>= 1`). -/
theorem krivToAOTPS_sym_pos {Gamma Q : Type} [FinAlpha Gamma] [FinAlpha Q] [DecidableEq Gamma]
    (M : KM Gamma Q) : forall s : KSym M.prog, 1 <= (krivToAOTPS M).sym.ord s :=
  krivOrdSym_pos M.prog

/-- Every LHS variable in `krivToAOTPS M` has positive order (`>= 1`). -/
theorem krivToAOTPS_var_pos {Gamma Q : Type} [FinAlpha Gamma] [FinAlpha Q] [DecidableEq Gamma]
    (M : KM Gamma Q) :
    forall rl, Membership.mem (krivToAOTPS M).rules rl ->
      forall x : OVar, rl.lhs.toTerm.hasVar x -> 1 <= x.order := by
  intro rl hrl x hx
  match List.mem_flatMap.mp hrl with
  | Exists.intro v (And.intro _ hv) => exact (krivNodeRules_props M v rl hv).2.2.1 x hx

end PNP.ClementePSW15
