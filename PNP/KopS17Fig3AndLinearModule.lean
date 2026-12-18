/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KopS17CountingModulesCore

/-!
# Figure 3 (`equal`, `succ`) and Linear Counting Module `C_lin` (Kop & Simonsen 2017, Sec. 4.2)

Self-contained Lean 4 formalization of the generic Figure 3 derivation of equality and bounded
successor for arbitrary counting modules, together with the base first-order linear counting
module `C_lin` (Example 4.3, `P(n) = n + 1`, order `1`), from:
- Cynthia Kop and Jakob Grue Simonsen,
  *"Complexity Hierarchies and Higher-order Cons-free Term Rewriting"*,
  *Logical Methods in Computer Science* (LMCS), Vol. 13(3:8), 2017,
  `doi:10.23638/lmcs-13(3:8)2017`, `arXiv:1611.10334`.

## Contents

1. **Figure 3 Generic Derivation (`addEqualAndSucc`):**
   - `SuccDef`, `succDefType`, `succDefType_order_le`, `succLift`, `succEqualRule`,
     `succCompRules`, `succOwnRules`, `succAllRules`, `succAllRules_validCF`,
     `SuccOwnAllowed`, `succOwn_allowed_of_mem`, and `addEqualAndSucc`.
2. **Linear Counting Module `C_lin` (Example 4.3):**
   - `LinDef`, `linDefType`, `linRules`, `linRules_validCF`, `LinAllowed`,
     `linRules_allowed_of_mem`, `linCountingModule`, and `linFullCountingModule`.
-/

set_option autoImplicit false

namespace PNP.KopS17

open PNP.Huet80AbstractRewritingCore

/-! ### Figure 3: Generic Derivation of `equal` and `succ` (`addEqualAndSucc`) -/

/-- Defined symbols added by Figure 3 (`equal`, `succ^i`, `succ2^i`, `succ3^i`, `ifteBool`, `ifte^i`). -/
inductive SuccDef (D : Type) (a : Nat) : Type where
  | inner (d : D) : SuccDef D a
  | equal : SuccDef D a
  | succ (i : Fin a) : SuccDef D a
  | succ2 (i : Fin a) : SuccDef D a
  | succ3 (i : Fin a) : SuccDef D a
  | ifteBool : SuccDef D a
  | ifte (i : Fin a) : SuccDef D a
  deriving DecidableEq

/-- Complete finite list of Figure 3 defined symbols. -/
def SuccDef.allDefs {D : Type} (innerAll : List D) (a : Nat) : List (SuccDef D a) :=
  innerAll.map .inner ++
    [.equal, .ifteBool] ++
    (List.finRange a).map .succ ++
    (List.finRange a).map .succ2 ++
    (List.finRange a).map .succ3 ++
    (List.finRange a).map .ifte

/-- Completeness of `SuccDef.allDefs`. -/
theorem SuccDef.allDefs_complete {D : Type} {innerAll : List D}
    (hInner : forall d, Membership.mem innerAll d) (a : Nat) (s : SuccDef D a) :
    Membership.mem (SuccDef.allDefs innerAll a) s := by
  unfold SuccDef.allDefs
  cases s with
  | inner d =>
    repeat (apply List.mem_append_left)
    exact List.mem_map.mpr (Exists.intro d (And.intro (hInner d) rfl))
  | equal =>
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    apply List.mem_append_right; exact List.mem_cons_self ..
  | ifteBool =>
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    apply List.mem_append_right; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  | succ i =>
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    apply List.mem_append_right; exact List.mem_map.mpr (Exists.intro i (And.intro (List.mem_finRange i) rfl))
  | succ2 i =>
    apply List.mem_append_left; apply List.mem_append_left
    apply List.mem_append_right; exact List.mem_map.mpr (Exists.intro i (And.intro (List.mem_finRange i) rfl))
  | succ3 i =>
    apply List.mem_append_left
    apply List.mem_append_right; exact List.mem_map.mpr (Exists.intro i (And.intro (List.mem_finRange i) rfl))
  | ifte i =>
    apply List.mem_append_right; exact List.mem_map.mpr (Exists.intro i (And.intro (List.mem_finRange i) rfl))

/-- Type assignment for Figure 3 defined symbols extending `M`. -/
def succDefType (M : PreCountingModule) : SuccDef M.Def M.argTys.length -> SType BaseSort
  | .inner d => M.defType d
  | .equal => SType.mkArr (.base .list :: (M.argTys ++ M.argTys)) .bool
  | .succ i => (.base .list :: M.argTys).foldr SType.arr (M.argTys[i.1]'i.2)
  | .succ2 i => (.base .list :: (M.argTys ++ M.argTys)).foldr SType.arr (M.argTys[i.1]'i.2)
  | .succ3 i => (.base .list :: (M.argTys ++ (M.argTys[i.1]'i.2 :: M.argTys))).foldr SType.arr (M.argTys[i.1]'i.2)
  | .ifteBool => .arr (.base .bool) (.arr (.base .bool) (.arr (.base .bool) (.base .bool)))
  | .ifte i => .arr (.base .bool) (.arr (M.argTys[i.1]'i.2) (.arr (M.argTys[i.1]'i.2) (M.argTys[i.1]'i.2)))

/-- Order bound for every symbol in `succDefType M`. -/
theorem succDefType_order_le (M : PreCountingModule) (s : SuccDef M.Def M.argTys.length) :
    (succDefType M s).order <= M.orderBound := by
  have h1 : 1 <= M.orderBound := M.orderBound_pos
  have hlist : (SType.base BaseSort.list).order + 1 <= M.orderBound := h1
  have hmem_i : forall i : Fin M.argTys.length, (M.argTys[i.1]'i.2).order + 1 <= M.orderBound :=
    fun i => M.argTys_order_lt _ (List.getElem_mem i.2)
  have hmem_ile : forall i : Fin M.argTys.length, (M.argTys[i.1]'i.2).order <= M.orderBound :=
    fun i => Nat.le_trans (Nat.le_succ _) (hmem_i i)
  cases s with
  | inner d => exact M.defType_order_le d
  | ifteBool => exact h1
  | ifte i =>
    simp only [succDefType, SType.order, Nat.max_le]
    exact And.intro h1 (And.intro (hmem_i i) (And.intro (hmem_i i) (hmem_ile i)))
  | equal =>
    apply SType.order_mkArr_le_iff.mpr; intro a ha
    cases List.mem_cons.mp ha with
    | inl e => subst e; exact hlist
    | inr h2 =>
      cases List.mem_append.mp h2 with
      | inl hl => exact M.argTys_order_lt a hl
      | inr hr => exact M.argTys_order_lt a hr
  | succ i =>
    apply SType.order_foldr_arr_le_iff.mpr; refine And.intro (hmem_ile i) (fun a ha => ?_)
    cases List.mem_cons.mp ha with | inl e => subst e; exact hlist | inr hm => exact M.argTys_order_lt a hm
  | succ2 i =>
    apply SType.order_foldr_arr_le_iff.mpr; refine And.intro (hmem_ile i) (fun a ha => ?_)
    cases List.mem_cons.mp ha with
    | inl e => subst e; exact hlist
    | inr h2 =>
      cases List.mem_append.mp h2 with
      | inl hl => exact M.argTys_order_lt a hl
      | inr hr => exact M.argTys_order_lt a hr
  | succ3 i =>
    apply SType.order_foldr_arr_le_iff.mpr; refine And.intro (hmem_ile i) (fun a ha => ?_)
    cases List.mem_cons.mp ha with
    | inl e => subst e; exact hlist
    | inr h2 =>
      cases List.mem_append.mp h2 with
      | inl hl => exact M.argTys_order_lt a hl
      | inr hr =>
        cases List.mem_cons.mp hr with
        | inl e => subst e; exact hmem_i i
        | inr hm => exact M.argTys_order_lt a hm

/-- Signature embedding from `M` into `addEqualAndSucc M`. -/
def succLift (M : PreCountingModule) :
    SigLift (mkBaseSig M.Def M.defType) (mkBaseSig (SuccDef M.Def M.argTys.length) (succDefType M)) :=
  SigLift.ofDefMap SuccDef.inner (fun _ _ h => by cases h; rfl) (fun _ => rfl)

/-- Helper: builds Figure 3 `equal` rule for `M`. -/
def succEqualRule (M : PreCountingModule) :
    Rule (mkBaseSig (SuccDef M.Def M.argTys.length) (succDefType M)) :=
  let S := mkBaseSig (SuccDef M.Def M.argTys.length) (succDefType M)
  let a := M.argTys.length
  let sym : SuccDef M.Def a -> Term S := fun d => .sym (.defn d)
  let vCs : Var S := (0, .base .list)
  let nTs : List (Term S) := (mkVars 1 M.argTys).map Term.var
  let mTs : List (Term S) := (mkVars (1 + a) M.argTys).map Term.var
  let zeroN := Term.mkApps (sym (.inner M.zeroSym)) (.var vCs :: nTs)
  let zeroM := Term.mkApps (sym (.inner M.zeroSym)) (.var vCs :: mTs)
  let predN := List.ofFn fun i : Fin a => Term.mkApps (sym (.inner (M.predSym i))) (.var vCs :: nTs)
  let predM := List.ofFn fun i : Fin a => Term.mkApps (sym (.inner (M.predSym i))) (.var vCs :: mTs)
  let recCall := Term.mkApps (sym .equal) (.var vCs :: (predN ++ predM))
  let rhs := Term.mkApps (sym .ifteBool)
    [zeroN, zeroM, Term.mkApps (sym .ifteBool) [zeroM, .sym (.ctor .cFalse), recCall]]
  Rule.mk (Term.mkApps (sym .equal) (.var vCs :: (nTs ++ mTs))) rhs

/-- Helper: builds the `succ`, `succ2`, `succ3` rules for component `i` of Figure 3. -/
def succCompRules (M : PreCountingModule) (i : Fin M.argTys.length) :
    List (Rule (mkBaseSig (SuccDef M.Def M.argTys.length) (succDefType M))) :=
  let S := mkBaseSig (SuccDef M.Def M.argTys.length) (succDefType M)
  let a := M.argTys.length
  let sym : SuccDef M.Def a -> Term S := fun d => .sym (.defn d)
  let tyI := M.argTys[i.1]'i.2
  let vCs : Var S := (0, .base .list)
  let nVs := mkVars 1 M.argTys
  let mVs := mkVars (1 + a) M.argTys
  let vMi : Var S := (1 + a, tyI)
  let mpVs := mkVars (2 + a) M.argTys
  let nTs : List (Term S) := nVs.map Term.var
  let mTs : List (Term S) := mVs.map Term.var
  let mpTs : List (Term S) := mpVs.map Term.var
  let seeds := List.ofFn fun j : Fin a => Term.app (sym (.inner (M.seedSym j))) (.var vCs)
  let predsM := List.ofFn fun j : Fin a => Term.mkApps (sym (.inner (M.predSym j))) (.var vCs :: mTs)
  let rSucc : Rule S := Rule.mk
    (Term.mkApps (sym (.succ i)) (.var vCs :: nTs))
    (Term.mkApps (sym (.succ2 i)) (.var vCs :: (nTs ++ seeds)))
  let rSucc2 : Rule S := Rule.mk
    (Term.mkApps (sym (.succ2 i)) (.var vCs :: (nTs ++ mTs)))
    (Term.mkApps (sym (.ifte i))
      [ Term.mkApps (sym (.inner M.zeroSym)) (.var vCs :: mTs),
        Term.app (sym (.inner (M.seedSym i))) (.var vCs),
        Term.mkApps (sym (.succ3 i)) (.var vCs :: (nTs ++
          (.var (mVs[i.1]'(by rw [mkVars_length]; exact i.2)) :: predsM))) ])
  let rSucc3 : Rule S := Rule.mk
    (Term.mkApps (sym (.succ3 i)) (.var vCs :: (nTs ++ (.var vMi :: mpTs))))
    (Term.mkApps (sym (.ifte i))
      [ Term.mkApps (sym .equal) (.var vCs :: (nTs ++ mpTs)),
        .var vMi,
        Term.mkApps (sym (.succ2 i)) (.var vCs :: (nTs ++ mpTs)) ])
  [rSucc, rSucc2, rSucc3]

/-- Full Figure 3 own-rule list (without the embedded `M.rules`). -/
def succOwnRules (M : PreCountingModule) :
    List (Rule (mkBaseSig (SuccDef M.Def M.argTys.length) (succDefType M))) :=
  mkIfteRules (dType := succDefType M) .ifteBool (.base .bool) ++
  [succEqualRule M] ++
  ((List.finRange M.argTys.length).map fun i =>
    mkIfteRules (dType := succDefType M) (.ifte i) (M.argTys[i.1]'i.2)).flatten ++
  ((List.finRange M.argTys.length).map fun i => succCompRules M i).flatten

/-- Full rule list of Figure 3 (`M.rules` lifted + `succOwnRules M`). -/
def succAllRules (M : PreCountingModule) :
    List (Rule (mkBaseSig (SuccDef M.Def M.argTys.length) (succDefType M))) :=
  M.rules.map (succLift M).mapRule ++ succOwnRules M


/-- Helper classifying every rule in `succOwnRules M` by its explicit case. -/
theorem mem_succOwnRules_cases (M : PreCountingModule)
    {rl : Rule (mkBaseSig (SuccDef M.Def M.argTys.length) (succDefType M))}
    (hrl : Membership.mem (succOwnRules M) rl) :
    Membership.mem (mkIfteRules (dType := succDefType M) .ifteBool (.base .bool)) rl \/
    rl = succEqualRule M \/
    (Exists fun i : Fin M.argTys.length =>
      Membership.mem (mkIfteRules (dType := succDefType M) (.ifte i) (M.argTys[i.1]'i.2)) rl) \/
    (Exists fun i : Fin M.argTys.length => Membership.mem (succCompRules M i) rl) := by
  unfold succOwnRules at hrl
  cases List.mem_append.mp hrl with
  | inr hc =>
    match List.mem_flatten.mp hc with
    | Exists.intro rs (And.intro hrs hm) =>
      match List.mem_map.mp hrs with
      | Exists.intro i (And.intro _ e) => exact Or.inr (Or.inr (Or.inr (Exists.intro i (by rw [e]; exact hm))))
  | inl h1 =>
    cases List.mem_append.mp h1 with
    | inr hi =>
      match List.mem_flatten.mp hi with
      | Exists.intro rs (And.intro hrs hm) =>
        match List.mem_map.mp hrs with
        | Exists.intro i (And.intro _ e) => exact Or.inr (Or.inr (Or.inl (Exists.intro i (by rw [e]; exact hm))))
    | inl h2 =>
      cases List.mem_append.mp h2 with
      | inl hib => exact Or.inl hib
      | inr heq =>
        cases List.mem_cons.mp heq with
        | inl e => exact Or.inr (Or.inl e)
        | inr hn => exact False.elim (List.not_mem_nil hn)

/-- Disjointness of `succLift M` in `succAllRules M`. -/
theorem succLift_extendsDisjoint (M : PreCountingModule)
    (hcf : ValidConsFreeATRS (FinATRS.mk (succAllRules M)).toRuleSet) :
    ExtendsDisjoint (succLift M) (FinATRS.mk M.rules).toRuleSet
      (FinATRS.mk (succAllRules M)).toRuleSet := by
  refine extendsDisjoint_append_left (succLift M) M.rules (succOwnRules M)
    (fun rl hrl => (hcf rl hrl).2.1) (fun rl hrl f hf heq => ?_)
  cases f with
  | ctor _ => cases hf
  | defn d =>
    have hne : forall s : SuccDef M.Def M.argTys.length,
        rl.lhs.head = .sym (.defn s) -> Not (s = .inner d) -> False := fun s hs h => by
      rw [hs] at heq; injection heq with h1; injection h1 with h2; exact h h2
    rcases mem_succOwnRules_cases M hrl with hib | heqR | hif | hcp
    . rcases List.mem_cons.mp hib with rfl | h2
      . exact hne .ifteBool (by simp [Term.head]) (fun h => nomatch h)
      . rcases List.mem_cons.mp h2 with rfl | hn
        . exact hne .ifteBool (by simp [Term.head]) (fun h => nomatch h)
        . exact List.not_mem_nil hn
    . subst heqR
      exact hne .equal (by simp [succEqualRule, Term.head_mkApps, Term.head]) (fun h => nomatch h)
    . match hif with
      | Exists.intro i hi =>
        rcases List.mem_cons.mp hi with rfl | h2
        . exact hne (.ifte i) (by simp [Term.head]) (fun h => nomatch h)
        . rcases List.mem_cons.mp h2 with rfl | hn
          . exact hne (.ifte i) (by simp [Term.head]) (fun h => nomatch h)
          . exact List.not_mem_nil hn
    . match hcp with
      | Exists.intro i hc =>
        unfold succCompRules at hc
        rcases List.mem_cons.mp hc with rfl | h2
        . exact hne (.succ i) (by simp [Term.head_mkApps, Term.head]) (fun h => nomatch h)
        . rcases List.mem_cons.mp h2 with rfl | h3
          . exact hne (.succ2 i) (by simp [Term.head_mkApps, Term.head]) (fun h => nomatch h)
          . rcases List.mem_cons.mp h3 with rfl | hn
            . exact hne (.succ3 i) (by simp [Term.head_mkApps, Term.head]) (fun h => nomatch h)
            . exact List.not_mem_nil hn

/-- Cons-free validity of `succAllRules M`. -/
theorem succAllRules_validCF (M : PreCountingModule) :
    ValidConsFreeATRS (FinATRS.mk (succAllRules M)).toRuleSet := by
  let S := mkBaseSig (SuccDef M.Def M.argTys.length) (succDefType M)
  let a := M.argTys.length
  let sym : SuccDef M.Def a -> Term S := fun d => .sym (.defn d)
  have hgt_varMap : forall (vs : List (Var S)) (k : Nat),
      (forall v, Membership.mem (mkVars k M.argTys) v -> Membership.mem vs v) ->
      forall j (hj : j < a),
        GoodTerm (sig := S) vs (((mkVars k M.argTys).map Term.var)[j]'(by simp [mkVars_length]; exact hj))
          (M.argTys[j]'hj) := by
    intro vs k hsub j hj
    simp only [List.getElem_map]
    have hm : Membership.mem vs ((mkVars k M.argTys)[j]'(by rw [mkVars_length]; exact hj)) :=
      hsub _ (List.getElem_mem _)
    have hsnd : ((mkVars k M.argTys)[j]'(by rw [mkVars_length]; exact hj)).2 = M.argTys[j]'hj :=
      congrArg Prod.snd (getElem_mkVars k M.argTys j (by rw [mkVars_length]; exact hj))
    exact Eq.mp (congrArg (GoodTerm (sig := S) vs _) hsnd) (GoodTerm.var (sig := S) hm)
  have hgt_zero : forall (vs : List (Var S)) (k : Nat),
      Membership.mem vs (0, .base .list) ->
      (forall v, Membership.mem (mkVars k M.argTys) v -> Membership.mem vs v) ->
      GoodTerm (sig := S) vs
        (Term.mkApps (sym (.inner M.zeroSym)) (.var (0, .base .list) :: (mkVars k M.argTys).map Term.var))
        (.base .bool) := by
    intro vs k hcs hsub
    refine GoodTerm.mkApps (sig := S) (tys := .base .list :: M.argTys) (ret := .base .bool)
      (GoodTerm.sym_defn (sig := S) rfl
        (by simp only [S, mkBaseSig, succDefType, M.zeroSym_type, SType.foldr_arr_base]))
      (by simp [mkVars_length]) (fun j hj => ?_)
    cases j with
    | zero => exact GoodTerm.var hcs
    | succ r => exact hgt_varMap vs k hsub r (by simp [mkVars_length] at hj; exact hj)
  have hgt_pred : forall (vs : List (Var S)) (k : Nat) (i : Fin a),
      Membership.mem vs (0, .base .list) ->
      (forall v, Membership.mem (mkVars k M.argTys) v -> Membership.mem vs v) ->
      GoodTerm (sig := S) vs
        (Term.mkApps (sym (.inner (M.predSym i)))
          (.var (0, .base .list) :: (mkVars k M.argTys).map Term.var))
        (M.argTys[i.1]'i.2) := by
    intro vs k i hcs hsub
    refine GoodTerm.mkApps (sig := S) (tys := .base .list :: M.argTys) (ret := M.argTys[i.1]'i.2)
      (GoodTerm.sym_defn (sig := S) rfl (by simp only [S, mkBaseSig, succDefType, M.predSym_type]))
      (by simp [mkVars_length]) (fun j hj => ?_)
    cases j with
    | zero => exact GoodTerm.var hcs
    | succ r => exact hgt_varMap vs k hsub r (by simp [mkVars_length] at hj; exact hj)
  have hgt_seed : forall (vs : List (Var S)) (i : Fin a), Membership.mem vs (0, .base .list) ->
      GoodTerm (sig := S) vs (.app (sym (.inner (M.seedSym i))) (.var (0, .base .list))) (M.argTys[i.1]'i.2) :=
    fun vs i hcs => GoodTerm.app
      (GoodTerm.sym_defn (sig := S) rfl (by simp only [S, mkBaseSig, succDefType, M.seedSym_type]))
      (GoodTerm.var hcs)
  have hgt_pair : forall (vs : List (Var S)) (d : SuccDef M.Def a) (ret : SType BaseSort)
      (hd : succDefType M d = (.base .list :: (M.argTys ++ M.argTys)).foldr SType.arr ret)
      (us ws : List (Term S)) (hus : us.length = a) (hws : ws.length = a),
      Membership.mem vs (0, .base .list) ->
      (forall j (hj : j < a), GoodTerm (sig := S) vs (us[j]'(by rw [hus]; exact hj)) (M.argTys[j]'hj)) ->
      (forall j (hj : j < a), GoodTerm (sig := S) vs (ws[j]'(by rw [hws]; exact hj)) (M.argTys[j]'hj)) ->
      GoodTerm (sig := S) vs (Term.mkApps (sym d) (.var (0, .base .list) :: (us ++ ws))) ret := by
    intro vs d ret hd us ws hus hws hcs hu hw
    refine GoodTerm.mkApps (sig := S) (tys := .base .list :: (M.argTys ++ M.argTys)) (ret := ret)
      (GoodTerm.sym_defn (sig := S) rfl hd) (by simp [hus, hws, a]) (fun j hj => ?_)
    cases j with
    | zero => exact GoodTerm.var hcs
    | succ r =>
      simp only [List.getElem_cons_succ]
      by_cases hr : r < a
      . rw [List.getElem_append_left (by rw [hus]; exact hr), List.getElem_append_left hr]; exact hu r hr
      . have hge := Nat.le_of_not_lt hr
        have hr2 : r - a < a := by
          simp only [List.length_cons, List.length_append, hus, hws] at hj
          exact Nat.sub_lt_left_of_lt_add hge (Nat.lt_of_succ_lt_succ hj)
        rw [List.getElem_append_right (by rw [hus]; exact hge), List.getElem_append_right hge]
        simp only [hus]; exact hw (r - a) hr2
  intro rl hrl
  cases List.mem_append.mp hrl with
  | inl hm =>
    match List.mem_map.mp hm with
    | Exists.intro rl0 (And.intro hrl0 e) => rw [<- e]; exact (succLift M).validConsFree_mapRule (M.validCF rl0 hrl0)
  | inr hown =>
    rcases mem_succOwnRules_cases M hown with hib | heqR | hif | hcp
    . exact validCF_mkIfteRules (dType := succDefType M) (f := .ifteBool) (ty := .base .bool) rfl rl hib
    . subst heqR
      let vsAll : List (Var S) := mkVars 0 (.base .list :: (M.argTys ++ M.argTys))
      have hvs : vsAll = (0, .base .list) :: (mkVars 1 M.argTys ++ mkVars (1 + a) M.argTys) := by
        change (0, .base .list) :: mkVars 1 (M.argTys ++ M.argTys) = _; rw [mkVars_append]
      have hcs : Membership.mem vsAll (0, .base .list) := by rw [hvs]; exact List.mem_cons_self ..
      have hsn : forall v, Membership.mem (mkVars 1 M.argTys) v -> Membership.mem vsAll v :=
        fun v hv => by rw [hvs]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hv)
      have hsm : forall v, Membership.mem (mkVars (1 + a) M.argTys) v -> Membership.mem vsAll v :=
        fun v hv => by rw [hvs]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hv)
      have hrl_eq : succEqualRule M =
          Rule.mk (Term.mkApps (sym .equal) (vsAll.map Term.var)) (succEqualRule M).rhs := by
        unfold succEqualRule; rw [hvs]; simp only [List.map_cons, List.map_append]; rfl
      rw [hrl_eq]
      refine GoodTerm.toValidCF_varRule (sig := S) (f := .defn .equal) rfl (vs := vsAll)
        (ret := .base .bool)
        (by simp only [S, mkBaseSig, succDefType, vsAll, map_snd_mkVars, SType.foldr_arr_base])
        (noDup_mkVars 0 _) ?_
      have hzn := hgt_zero vsAll 1 hcs hsn
      have hzm := hgt_zero vsAll (1 + a) hcs hsm
      have hrec := hgt_pair vsAll .equal (.base .bool)
        (by simp only [succDefType, SType.foldr_arr_base])
        (List.ofFn fun i : Fin a =>
          Term.mkApps (sym (.inner (M.predSym i)))
            (.var (0, .base .list) :: (mkVars 1 M.argTys).map Term.var))
        (List.ofFn fun i : Fin a =>
          Term.mkApps (sym (.inner (M.predSym i)))
            (.var (0, .base .list) :: (mkVars (1 + a) M.argTys).map Term.var))
        (by simp) (by simp) hcs
        (fun j hj => by simp only [List.getElem_ofFn]; exact hgt_pred vsAll 1 (Fin.mk j hj) hcs hsn)
        (fun j hj => by
          simp only [List.getElem_ofFn]; exact hgt_pred vsAll (1 + a) (Fin.mk j hj) hcs hsm)
      have hif : GoodTerm (sig := S) vsAll (sym .ifteBool)
          (.arr (.base .bool) (.arr (.base .bool) (.arr (.base .bool) (.base .bool)))) :=
        GoodTerm.sym_defn (sig := S) rfl rfl
      exact ((hif.app hzn).app hzm).app
        (((hif.app hzm).app (GoodTerm.sym_baseCtor (sig := S) (s := .bool) rfl)).app hrec)
    . match hif with
      | Exists.intro i hi =>
        exact validCF_mkIfteRules (dType := succDefType M) (f := .ifte i)
          (ty := M.argTys[i.1]'i.2) rfl rl hi
    . match hcp with
      | Exists.intro i hc =>
        unfold succCompRules at hc
        rcases List.mem_cons.mp hc with rfl | h2
        . let vs1 : List (Var S) := mkVars 0 (.base .list :: M.argTys)
          have hcs : Membership.mem vs1 (0, .base .list) := List.mem_cons_self ..
          have hsn : forall v, Membership.mem (mkVars 1 M.argTys) v -> Membership.mem vs1 v :=
            fun v hv => List.mem_cons_of_mem _ hv
          refine GoodTerm.toValidCF_varRule (sig := S) (f := .defn (.succ i)) rfl (vs := vs1)
            (ret := M.argTys[i.1]'i.2)
            (by simp only [S, mkBaseSig, succDefType, vs1, map_snd_mkVars]) (noDup_mkVars 0 _) ?_
          exact hgt_pair vs1 (.succ2 i) (M.argTys[i.1]'i.2) rfl
            ((mkVars 1 M.argTys).map Term.var)
            (List.ofFn fun j : Fin a =>
              Term.app (sym (.inner (M.seedSym j))) (.var (0, .base .list)))
            (by rw [List.length_map, mkVars_length]) (by simp) hcs
            (hgt_varMap vs1 1 hsn)
            (fun j hj => by simp only [List.getElem_ofFn]; exact hgt_seed vs1 (Fin.mk j hj) hcs)
        . rcases List.mem_cons.mp h2 with rfl | h3
          . let vs2 : List (Var S) := mkVars 0 (.base .list :: (M.argTys ++ M.argTys))
            have hvs : vs2 = (0, .base .list) :: (mkVars 1 M.argTys ++ mkVars (1 + a) M.argTys) := by
              change (0, .base .list) :: mkVars 1 (M.argTys ++ M.argTys) = _; rw [mkVars_append]
            have hcs : Membership.mem vs2 (0, .base .list) := by rw [hvs]; exact List.mem_cons_self ..
            have hsn : forall v, Membership.mem (mkVars 1 M.argTys) v -> Membership.mem vs2 v :=
              fun v hv => by rw [hvs]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hv)
            have hsm : forall v, Membership.mem (mkVars (1 + a) M.argTys) v -> Membership.mem vs2 v :=
              fun v hv => by rw [hvs]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hv)
            have hl2 : Term.mkApps (sym (.succ2 i))
                (.var (0, .base .list) ::
                  ((mkVars 1 M.argTys).map Term.var ++ (mkVars (1 + a) M.argTys).map Term.var)) =
                Term.mkApps (sym (.succ2 i)) (vs2.map Term.var) := by
              rw [hvs]; simp [List.map_cons, List.map_append]
            rw [hl2]
            refine GoodTerm.toValidCF_varRule (sig := S) (f := .defn (.succ2 i)) rfl (vs := vs2)
              (ret := M.argTys[i.1]'i.2)
              (by simp only [S, mkBaseSig, succDefType, vs2, map_snd_mkVars]) (noDup_mkVars 0 _) ?_
            have hzm := hgt_zero vs2 (1 + a) hcs hsm
            have hsd := hgt_seed vs2 i hcs
            have hs3 : GoodTerm (sig := S) vs2
                (Term.mkApps (sym (.succ3 i)) (.var (0, .base .list) ::
                  ((mkVars 1 M.argTys).map Term.var ++
                    (.var ((mkVars (1 + a) M.argTys)[i.1]'(by rw [mkVars_length]; exact i.2)) ::
                      List.ofFn (fun j : Fin a =>
                        Term.mkApps (sym (.inner (M.predSym j)))
                          (.var (0, .base .list) :: (mkVars (1 + a) M.argTys).map Term.var))))))
                (M.argTys[i.1]'i.2) := by
              refine GoodTerm.mkApps (sig := S)
                (tys := .base .list :: (M.argTys ++ (M.argTys[i.1]'i.2 :: M.argTys)))
                (ret := M.argTys[i.1]'i.2) (GoodTerm.sym_defn (sig := S) rfl rfl)
                (by simp [mkVars_length, a]) (fun idx hidx => ?_)
              cases idx with
              | zero => exact GoodTerm.var hcs
              | succ k =>
                simp only [List.getElem_cons_succ]
                by_cases hk : k < a
                . rw [List.getElem_append_left (by rw [List.length_map, mkVars_length]; exact hk),
                    List.getElem_append_left hk]
                  exact hgt_varMap vs2 1 hsn k hk
                . have hge := Nat.le_of_not_lt hk
                  rw [List.getElem_append_right (by rw [List.length_map, mkVars_length]; exact hge),
                    List.getElem_append_right hge]
                  simp only [List.length_map, mkVars_length]
                  have hsublt : k - a < a + 1 := by
                    simp only [List.length_cons, List.length_append, List.length_map,
                      mkVars_length, List.length_ofFn] at hidx
                    exact Nat.sub_lt_left_of_lt_add hge (Nat.lt_of_succ_lt_succ hidx)
                  have hsub_case : forall (m : Nat) (hm : m < a + 1),
                      GoodTerm (sig := S) vs2
                        ((.var ((mkVars (1 + a) M.argTys)[i.1]'(by rw [mkVars_length]; exact i.2)) ::
                          List.ofFn (fun j : Fin a =>
                            Term.mkApps (sym (.inner (M.predSym j)))
                              (.var (0, .base .list) ::
                                (mkVars (1 + a) M.argTys).map Term.var)))[m]'(by simp [hm]))
                        ((M.argTys[i.1]'i.2 :: M.argTys)[m]'(by simp only [List.length_cons]; exact hm)) := by
                    intro m hm; cases m with
                    | zero =>
                      simp only [List.getElem_cons_zero]
                      have hm0 : Membership.mem vs2
                          ((mkVars (1 + a) M.argTys)[i.1]'(by rw [mkVars_length]; exact i.2)) :=
                        hsm _ (List.getElem_mem _)
                      have hsnd0 :
                          ((mkVars (1 + a) M.argTys)[i.1]'(by rw [mkVars_length]; exact i.2)).2 =
                          M.argTys[i.1]'i.2 :=
                        congrArg Prod.snd
                          (getElem_mkVars (1 + a) M.argTys i.1 (by rw [mkVars_length]; exact i.2))
                      exact Eq.mp (congrArg (GoodTerm (sig := S) vs2 _) hsnd0)
                        (GoodTerm.var (sig := S) hm0)
                    | succ r =>
                      simp only [List.getElem_cons_succ, List.getElem_ofFn]
                      exact hgt_pred vs2 (1 + a) (Fin.mk r (Nat.lt_of_succ_lt_succ hm)) hcs hsm
                  exact hsub_case (k - a) hsublt
            have hif : GoodTerm (sig := S) vs2 (sym (.ifte i))
                (.arr (.base .bool)
                  (.arr (M.argTys[i.1]'i.2) (.arr (M.argTys[i.1]'i.2) (M.argTys[i.1]'i.2)))) :=
              GoodTerm.sym_defn (sig := S) rfl rfl
            exact ((hif.app hzm).app hsd).app hs3
          . rcases List.mem_cons.mp h3 with rfl | hn
            . let vs3 : List (Var S) :=
                mkVars 0 (.base .list :: (M.argTys ++ (M.argTys[i.1]'i.2 :: M.argTys)))
              have hvs : vs3 = (0, .base .list) ::
                  (mkVars 1 M.argTys ++
                    ((1 + a, M.argTys[i.1]'i.2) :: mkVars (2 + a) M.argTys)) := by
                change (0, .base .list) ::
                  mkVars 1 (M.argTys ++ (M.argTys[i.1]'i.2 :: M.argTys)) = _
                rw [mkVars_append]; simp only [mkVars, a]
                rw [Nat.add_comm 1 a, Nat.add_comm 2 a]
              have hcs : Membership.mem vs3 (0, .base .list) := by rw [hvs]; exact List.mem_cons_self ..
              have hsn : forall v, Membership.mem (mkVars 1 M.argTys) v -> Membership.mem vs3 v :=
                fun v hv => by rw [hvs]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hv)
              have hmi : Membership.mem vs3 (1 + a, M.argTys[i.1]'i.2) := by
                rw [hvs]
                exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..))
              have hsmp : forall v, Membership.mem (mkVars (2 + a) M.argTys) v ->
                  Membership.mem vs3 v :=
                fun v hv => by
                  rw [hvs]
                  exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hv))
              have hl3 : Term.mkApps (sym (.succ3 i))
                  (.var (0, .base .list) ::
                    ((mkVars 1 M.argTys).map Term.var ++
                      (.var (1 + a, M.argTys[i.1]'i.2) :: (mkVars (2 + a) M.argTys).map Term.var))) =
                  Term.mkApps (sym (.succ3 i)) (vs3.map Term.var) := by
                rw [hvs]; simp [List.map_cons, List.map_append]
              rw [hl3]
              refine GoodTerm.toValidCF_varRule (sig := S) (f := .defn (.succ3 i)) rfl (vs := vs3)
                (ret := M.argTys[i.1]'i.2)
                (by simp only [S, mkBaseSig, succDefType, vs3, map_snd_mkVars]) (noDup_mkVars 0 _) ?_
              have heqT := hgt_pair vs3 .equal (.base .bool)
                (by simp only [succDefType, SType.foldr_arr_base])
                ((mkVars 1 M.argTys).map Term.var) ((mkVars (2 + a) M.argTys).map Term.var)
                (by rw [List.length_map, mkVars_length]) (by rw [List.length_map, mkVars_length])
                hcs (hgt_varMap vs3 1 hsn) (hgt_varMap vs3 (2 + a) hsmp)
              have hs2T := hgt_pair vs3 (.succ2 i) (M.argTys[i.1]'i.2) rfl
                ((mkVars 1 M.argTys).map Term.var) ((mkVars (2 + a) M.argTys).map Term.var)
                (by rw [List.length_map, mkVars_length]) (by rw [List.length_map, mkVars_length])
                hcs (hgt_varMap vs3 1 hsn) (hgt_varMap vs3 (2 + a) hsmp)
              have hif : GoodTerm (sig := S) vs3 (sym (.ifte i))
                  (.arr (.base .bool)
                    (.arr (M.argTys[i.1]'i.2) (.arr (M.argTys[i.1]'i.2) (M.argTys[i.1]'i.2)))) :=
                GoodTerm.sym_defn (sig := S) rfl rfl
              exact ((hif.app heqT).app (GoodTerm.var hmi)).app hs2T
            . exact False.elim (List.not_mem_nil hn)


/-- `succLift M` preserves `encodeBitsBase`. -/
theorem succLift_mapTerm_encodeBitsBase (M : PreCountingModule) (cs : List Bool) :
    (succLift M).mapTerm (encodeBitsBase (dType := M.defType) cs) =
      encodeBitsBase (dType := succDefType M) cs :=
  mapTerm_encodeBitsBase SuccDef.inner (fun _ _ h => by cases h; rfl) (fun _ => rfl) cs

/-- `succLift M` preserves `boolTermBase`. -/
theorem succLift_mapTerm_boolTermBase (M : PreCountingModule) (b : Bool) :
    (succLift M).mapTerm (boolTermBase (dType := M.defType) b) =
      boolTermBase (dType := succDefType M) b := rfl

/-- Rule-head isolation for non-`.inner` Figure 3 symbols inside any disjoint extension `RBig`. -/
theorem succOwn_head_inv (M : PreCountingModule) {sigBig : Sig}
    {emb : SigLift (mkBaseSig (SuccDef M.Def M.argTys.length) (succDefType M)) sigBig}
    {RBig : RuleSet sigBig}
    (hExt : ExtendsDisjoint emb (FinATRS.mk (succAllRules M)).toRuleSet RBig)
    {d : SuccDef M.Def M.argTys.length} (hNotInner : forall x, Not (d = .inner x))
    {pats : List (Term sigBig)} {rhs : Term sigBig}
    (hmem : RBig (Rule.mk (Term.mkApps (.sym (emb.mapSym (.defn d))) pats) rhs)) :
    Exists fun rl => Membership.mem (succOwnRules M) rl /\
      Term.mkApps (.sym (emb.mapSym (.defn d))) pats = emb.mapTerm rl.lhs /\
      rhs = emb.mapTerm rl.rhs := by
  match hExt.head_inv_fin (f := .defn d) rfl hmem with
  | Exists.intro rl (And.intro hrl (And.intro hl hr)) =>
    cases List.mem_append.mp hrl with
    | inr hown => exact Exists.intro rl (And.intro hown (And.intro hl hr))
    | inl hm =>
      match List.mem_map.mp hm with
      | Exists.intro rl0 (And.intro hrl0 erl) =>
        match (M.validCF rl0 hrl0).2.1 with
        | Exists.intro f0 (Exists.intro _ (And.intro hf0 (And.intro hl0 _))) =>
          cases f0 with
          | ctor _ => cases hf0
          | defn d0 =>
            rw [<- erl, SigLift.mapRule] at hl; simp only [hl0, SigLift.mapTerm_mkApps] at hl
            have heq0 := emb.mapSym_inj _ _ (Term.mkApps_sym_inj hl).1
            cases heq0; exact False.elim (hNotInner d0 rfl)

/-- Exact allowed rule(s) in `succOwnRules M` for each non-`.inner` Figure 3 defined symbol. -/
def SuccOwnAllowed (M : PreCountingModule)
    (rl : Rule (mkBaseSig (SuccDef M.Def M.argTys.length) (succDefType M))) :
    SuccDef M.Def M.argTys.length -> Prop
  | .inner _ => False
  | .ifteBool => Membership.mem (mkIfteRules (dType := succDefType M) .ifteBool (.base .bool)) rl
  | .equal => rl = succEqualRule M
  | .ifte i => Membership.mem (mkIfteRules (dType := succDefType M) (.ifte i) (M.argTys[i.1]'i.2)) rl
  | .succ i => rl = (succCompRules M i)[0]'(by simp [succCompRules])
  | .succ2 i => rl = (succCompRules M i)[1]'(by simp [succCompRules])
  | .succ3 i => rl = (succCompRules M i)[2]'(by simp [succCompRules])

/-- Classifies any ambient `RBig` rule matching a non-`.inner` Figure 3 head symbol. -/
theorem succOwn_allowed_of_mem (M : PreCountingModule) {sigBig : Sig}
    {emb : SigLift (mkBaseSig (SuccDef M.Def M.argTys.length) (succDefType M)) sigBig}
    {RBig : RuleSet sigBig}
    (hExt : ExtendsDisjoint emb (FinATRS.mk (succAllRules M)).toRuleSet RBig)
    {d : SuccDef M.Def M.argTys.length} (hNotInner : forall x, Not (d = .inner x))
    {pats : List (Term sigBig)} {rhs : Term sigBig}
    (hmem : RBig (Rule.mk (Term.mkApps (.sym (emb.mapSym (.defn d))) pats) rhs)) :
    Exists fun rl => SuccOwnAllowed M rl d /\
      Term.mkApps (.sym (emb.mapSym (.defn d))) pats = emb.mapTerm rl.lhs /\
      rhs = emb.mapTerm rl.rhs := by
  match succOwn_head_inv M hExt hNotInner hmem with
  | Exists.intro rl (And.intro hown (And.intro hl hr)) =>
    have hhd : forall s : SuccDef M.Def M.argTys.length,
        rl.lhs.head = .sym (.defn s) -> d = s := fun s hs => by
      have h0 := congrArg Term.head hl
      rw [Term.head_mkApps, emb.head_mapTerm, hs] at h0
      simp only [Term.head, SigLift.mapTerm] at h0
      injection h0 with h1; have h2 := emb.mapSym_inj _ _ h1; injection h2
    rcases mem_succOwnRules_cases M hown with hib | heqR | hif | hcp
    . have hds : d = .ifteBool := by
        rcases List.mem_cons.mp hib with rfl | h2
        . exact hhd .ifteBool rfl
        . rcases List.mem_cons.mp h2 with rfl | hn
          . exact hhd .ifteBool rfl
          . exact False.elim (List.not_mem_nil hn)
      subst hds; exact Exists.intro rl (And.intro hib (And.intro hl hr))
    . subst heqR
      have hds := hhd .equal (by simp [succEqualRule, Term.head_mkApps, Term.head])
      subst hds; exact Exists.intro _ (And.intro rfl (And.intro hl hr))
    . match hif with
      | Exists.intro i hi =>
        have hds : d = .ifte i := by
          rcases List.mem_cons.mp hi with rfl | h2
          . exact hhd (.ifte i) rfl
          . rcases List.mem_cons.mp h2 with rfl | hn
            . exact hhd (.ifte i) rfl
            . exact False.elim (List.not_mem_nil hn)
        subst hds; exact Exists.intro rl (And.intro hi (And.intro hl hr))
    . match hcp with
      | Exists.intro i hc =>
        unfold succCompRules at hc
        rcases List.mem_cons.mp hc with rfl | h2
        . have hds := hhd (.succ i) (by simp [Term.head_mkApps, Term.head])
          subst hds; exact Exists.intro _ (And.intro rfl (And.intro hl hr))
        . rcases List.mem_cons.mp h2 with rfl | h3
          . have hds := hhd (.succ2 i) (by simp [Term.head_mkApps, Term.head])
            subst hds; exact Exists.intro _ (And.intro rfl (And.intro hl hr))
          . rcases List.mem_cons.mp h3 with rfl | hn
            . have hds := hhd (.succ3 i) (by simp [Term.head_mkApps, Term.head])
              subst hds; exact Exists.intro _ (And.intro rfl (And.intro hl hr))
            . exact False.elim (List.not_mem_nil hn)

/-- **Figure 3 (`addEqualAndSucc`, Kop & Simonsen 2017):** Derives a full `CountingModule`
(with `equal` and `succ`) generically from any `PreCountingModule`, preserving `P` and `orderBound`. -/
def addEqualAndSucc (M : PreCountingModule) : CountingModule := by
  let S := mkBaseSig (SuccDef M.Def M.argTys.length) (succDefType M)
  let a := M.argTys.length
  have hcf : ValidConsFreeATRS (FinATRS.mk (succAllRules M)).toRuleSet := succAllRules_validCF M
  have hExtInner : ExtendsDisjoint (succLift M) (FinATRS.mk M.rules).toRuleSet
      (FinATRS.mk (succAllRules M)).toRuleSet := succLift_extendsDisjoint M hcf
  have hmem_own : forall rl, Membership.mem (succOwnRules M) rl -> Membership.mem (succAllRules M) rl :=
    fun rl h => List.mem_append_right _ h
  have hcomp_mem : forall (i : Fin a) r,
      Membership.mem (succCompRules M i) r -> Membership.mem (succOwnRules M) r := fun i r hr => by
    unfold succOwnRules; apply List.mem_append_right
    exact List.mem_flatten.mpr (Exists.intro _
      (And.intro (List.mem_map.mpr (Exists.intro i (And.intro (List.mem_finRange i) rfl))) hr))
  have hcsLift : forall {sigBig : Sig} (emb : SigLift S sigBig) (cs : List Bool),
      (emb.comp (succLift M)).mapTerm (encodeBitsBase (dType := M.defType) cs) =
        emb.mapTerm (encodeBitsBase (dType := succDefType M) cs) := fun emb cs => by
    rw [<- SigLift.mapTerm_comp, succLift_mapTerm_encodeBitsBase]
  have hboolLift : forall {sigBig : Sig} (emb : SigLift S sigBig) (b : Bool),
      (emb.comp (succLift M)).mapTerm (boolTermBase (dType := M.defType) b) =
        emb.mapTerm (boolTermBase (dType := succDefType M) b) := fun emb b => by
    rw [<- SigLift.mapTerm_comp, succLift_mapTerm_boolTermBase]
  have hifte_bool : forall {sigBig : Sig} (emb : SigLift S sigBig) (RBig : RuleSet sigBig)
      (hExt : ExtendsDisjoint emb (FinATRS.mk (succAllRules M)).toRuleSet RBig)
      {b y z : Term sigBig} {bv : Bool},
      HasType y (.base (emb.mapSort .bool)) -> HasType z (.base (emb.mapSort .bool)) ->
      EvalOnly RBig b (emb.mapTerm (boolTermBase (dType := succDefType M) bv)) ->
      AppEquiv RBig (Term.mkApps (.sym (emb.mapSym (.defn .ifteBool))) [b, y, z])
        (if bv then y else z) := fun {_} emb RBig hExt {_ _ _ _} hy hz hb =>
    appEquiv_ifte (dType := succDefType M) (emb := emb) (RBig := RBig) (f := .ifteBool) (ty := .base .bool)
      (hExt.mem_map _ (hmem_own _ (by unfold succOwnRules mkIfteRules; simp)))
      (hExt.mem_map _ (hmem_own _ (by unfold succOwnRules mkIfteRules; simp)))
      (fun pats' rhs' hmem' => by
        match succOwn_allowed_of_mem M hExt (d := .ifteBool) (fun _ h => nomatch h) hmem' with
        | Exists.intro rl (And.intro hrl (And.intro hl hr)) =>
          unfold SuccOwnAllowed mkIfteRules at hrl
          rcases List.mem_cons.mp hrl with rfl | h2
          . exact Or.inl (And.intro (Term.mkApps_sym_inj hl).2 hr)
          . rcases List.mem_cons.mp h2 with rfl | hn
            . exact Or.inr (And.intro (Term.mkApps_sym_inj hl).2 hr)
            . exact False.elim (List.not_mem_nil hn))
      hy hz hb
  have hifte_i : forall {sigBig : Sig} (emb : SigLift S sigBig) (RBig : RuleSet sigBig)
      (hExt : ExtendsDisjoint emb (FinATRS.mk (succAllRules M)).toRuleSet RBig)
      (i : Fin a) {b y z : Term sigBig} {bv : Bool},
      HasType y (emb.mapType (M.argTys[i.1]'i.2)) -> HasType z (emb.mapType (M.argTys[i.1]'i.2)) ->
      EvalOnly RBig b (emb.mapTerm (boolTermBase (dType := succDefType M) bv)) ->
      AppEquiv RBig (Term.mkApps (.sym (emb.mapSym (.defn (.ifte i)))) [b, y, z])
        (if bv then y else z) := fun {_} emb RBig hExt i {_ _ _ _} hy hz hb => by
    have hmi : forall r,
        Membership.mem (mkIfteRules (dType := succDefType M) (.ifte i) (M.argTys[i.1]'i.2)) r ->
        Membership.mem (succOwnRules M) r := fun r hr => by
      unfold succOwnRules; apply List.mem_append_left; apply List.mem_append_right
      exact List.mem_flatten.mpr (Exists.intro _
        (And.intro (List.mem_map.mpr (Exists.intro i (And.intro (List.mem_finRange i) rfl))) hr))
    refine appEquiv_ifte (dType := succDefType M) (emb := emb) (RBig := RBig)
      (f := .ifte i) (ty := M.argTys[i.1]'i.2)
      (hExt.mem_map _ (hmem_own _ (hmi _ (List.mem_cons_self ..))))
      (hExt.mem_map _ (hmem_own _ (hmi _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))) ?_ hy hz hb
    intro pats' rhs' hmem'
    match succOwn_allowed_of_mem M hExt (d := .ifte i) (fun _ h => nomatch h) hmem' with
    | Exists.intro rl (And.intro hrl (And.intro hl hr)) =>
      unfold SuccOwnAllowed mkIfteRules at hrl
      rcases List.mem_cons.mp hrl with rfl | h2
      . exact Or.inl (And.intro (Term.mkApps_sym_inj hl).2 hr)
      . rcases List.mem_cons.mp h2 with rfl | hn
        . exact Or.inr (And.intro (Term.mkApps_sym_inj hl).2 hr)
        . exact False.elim (List.not_mem_nil hn)
  have hrep_pair_ty : forall {sigBig : Sig} (emb : SigLift S sigBig) (RBig : RuleSet sigBig)
      (hExt : ExtendsDisjoint emb (FinATRS.mk (succAllRules M)).toRuleSet RBig)
      (cs : List Bool) {u v : List (Term sigBig)} {n m : Nat}
      (hu : M.Rep (emb.comp (succLift M)) RBig (hExt.comp hExtInner) cs u n)
      (hv : M.Rep (emb.comp (succLift M)) RBig (hExt.comp hExtInner) cs v m),
      forall j (hj : j < (.base .list :: (M.argTys ++ M.argTys)).length),
        HasType ((emb.mapTerm (encodeBitsBase (dType := succDefType M) cs) :: (u ++ v))[j]'(by
            simp [M.rep_len hu, M.rep_len hv] at *; exact hj))
          (emb.mapType ((.base .list :: (M.argTys ++ M.argTys))[j]'hj)) := by
    intro sigBig emb RBig hExt cs u v n m hu hv j hj
    cases j with
    | zero => exact emb.hasType_mapTerm (encodeBitsBase_hasType cs)
    | succ r =>
      simp only [List.getElem_cons_succ]
      by_cases hlt : r < a
      . rw [List.getElem_append_left (by rw [M.rep_len hu]; exact hlt), List.getElem_append_left hlt]
        exact M.rep_typed hu r hlt
      . have hge := Nat.le_of_not_lt hlt
        have hr2 : r - a < a := by
          simp only [List.length_cons, List.length_append] at hj
          exact Nat.sub_lt_left_of_lt_add hge (Nat.lt_of_succ_lt_succ hj)
        rw [List.getElem_append_right (by rw [M.rep_len hu]; exact hge), List.getElem_append_right hge]
        simp only [M.rep_len hu]; exact M.rep_typed hv (r - a) hr2
  have hrep_pred' : forall {sigBig : Sig} (emb : SigLift S sigBig) (RBig : RuleSet sigBig)
      (hExt : ExtendsDisjoint emb (FinATRS.mk (succAllRules M)).toRuleSet RBig)
      {cs : List Bool} {w : List (Term sigBig)} {k : Nat},
      M.Rep (emb.comp (succLift M)) RBig (hExt.comp hExtInner) cs w k ->
      M.Rep (emb.comp (succLift M)) RBig (hExt.comp hExtInner) cs
        (List.ofFn fun i : Fin a =>
          Term.mkApps (.sym (emb.mapSym (.defn (.inner (M.predSym i)))))
            (emb.mapTerm (encodeBitsBase cs) :: w))
        (k - 1) := fun {_} emb _ _ {_ _ _} hw => by
    have h0 := M.rep_pred hw; rw [hcsLift emb] at h0; exact h0
  have hrep_zero' : forall {sigBig : Sig} (emb : SigLift S sigBig) (RBig : RuleSet sigBig)
      (hExt : ExtendsDisjoint emb (FinATRS.mk (succAllRules M)).toRuleSet RBig)
      {cs : List Bool} {w : List (Term sigBig)} {k : Nat},
      M.Rep (emb.comp (succLift M)) RBig (hExt.comp hExtInner) cs w k ->
      EvalOnly RBig
        (Term.mkApps (.sym (emb.mapSym (.defn (.inner M.zeroSym))))
          (emb.mapTerm (encodeBitsBase cs) :: w))
        (emb.mapTerm (boolTermBase (dType := succDefType M) (decide (k = 0)))) :=
    fun {_} emb _ _ {_ _ _} hw => by
    have h0 := M.rep_zero hw; rw [hcsLift emb, hboolLift emb] at h0; exact h0
  have hrep_seed' : forall {sigBig : Sig} (emb : SigLift S sigBig) (RBig : RuleSet sigBig)
      (hExt : ExtendsDisjoint emb (FinATRS.mk (succAllRules M)).toRuleSet RBig) (cs : List Bool),
      M.Rep (emb.comp (succLift M)) RBig (hExt.comp hExtInner) cs
        (List.ofFn fun i : Fin a =>
          .app (.sym (emb.mapSym (.defn (.inner (M.seedSym i))))) (emb.mapTerm (encodeBitsBase cs)))
        (M.P cs.length - 1) := fun emb RBig hExt cs => by
    have h0 := M.rep_seed (emb.comp (succLift M)) RBig (hExt.comp hExtInner) cs
    rw [hcsLift emb] at h0; exact h0
  have hrep_eq : forall {sigBig : Sig} (emb : SigLift S sigBig) (RBig : RuleSet sigBig)
      (hExt : ExtendsDisjoint emb (FinATRS.mk (succAllRules M)).toRuleSet RBig)
      (cs : List Bool) (n m : Nat) (u v : List (Term sigBig)),
      M.Rep (emb.comp (succLift M)) RBig (hExt.comp hExtInner) cs u n ->
      M.Rep (emb.comp (succLift M)) RBig (hExt.comp hExtInner) cs v m ->
      EvalOnly RBig
        (Term.mkApps (.sym (emb.mapSym (.defn .equal)))
          (emb.mapTerm (encodeBitsBase cs) :: (u ++ v)))
        (emb.mapTerm (boolTermBase (dType := succDefType M) (decide (n = m)))) := by
    intro sigBig emb RBig hExt cs
    let embM := emb.comp (succLift M); let hExtM := hExt.comp hExtInner
    let csT := emb.mapTerm (encodeBitsBase (dType := succDefType M) cs)
    have htyCs : HasType csT (.base (emb.mapSort .list)) := emb.hasType_mapTerm (encodeBitsBase_hasType cs)
    have htyZ : forall w k, M.Rep embM RBig hExtM cs w k ->
        HasType (Term.mkApps (.sym (emb.mapSym (.defn (.inner M.zeroSym)))) (csT :: w))
          (.base (emb.mapSort .bool)) := fun w k hw =>
      hasType_emb_mkApps emb (d := .inner M.zeroSym) (tys := .base .list :: M.argTys) (ret := .base .bool)
        (by simp only [succDefType, M.zeroSym_type, SType.foldr_arr_base]) (by simp [M.rep_len hw])
        (fun j hj => match j, hj with
          | 0, _ => htyCs | r + 1, hj => M.rep_typed hw r (Nat.lt_of_succ_lt_succ hj))
    have htyEq : forall u v n m, M.Rep embM RBig hExtM cs u n -> M.Rep embM RBig hExtM cs v m ->
        HasType (Term.mkApps (.sym (emb.mapSym (.defn .equal))) (csT :: (u ++ v)))
          (.base (emb.mapSort .bool)) := fun u v n m hu hv =>
      hasType_emb_mkApps emb (d := .equal) (tys := .base .list :: (M.argTys ++ M.argTys))
        (ret := .base .bool) (by simp only [succDefType, SType.foldr_arr_base])
        (by simp [M.rep_len hu, M.rep_len hv]) (hrep_pair_ty emb RBig hExt cs hu hv)
    have hf_ty : HasType (.sym (emb.mapSym (.ctor .cFalse))) (.base (emb.mapSort .bool)) :=
      emb.hasType_mapTerm (t := .sym (.ctor .cFalse)) (ty := .base .bool) rfl
    have hif_ty : HasType (.sym (emb.mapSym (.defn .ifteBool)))
        (.arr (.base (emb.mapSort .bool))
          (.arr (.base (emb.mapSort .bool)) (.arr (.base (emb.mapSort .bool)) (.base (emb.mapSort .bool))))) :=
      emb.hasType_mapTerm (t := .sym (.defn .ifteBool))
        (ty := .arr (.base .bool) (.arr (.base .bool) (.arr (.base .bool) (.base .bool)))) rfl
    have heq_step : forall u v n m,
        M.Rep embM RBig hExtM cs u n -> M.Rep embM RBig hExtM cs v m ->
        AppEquiv RBig
          (Term.mkApps (.sym (emb.mapSym (.defn .equal))) (csT :: (u ++ v)))
          (Term.mkApps (.sym (emb.mapSym (.defn .ifteBool)))
            [ Term.mkApps (.sym (emb.mapSym (.defn (.inner M.zeroSym)))) (csT :: u),
              Term.mkApps (.sym (emb.mapSym (.defn (.inner M.zeroSym)))) (csT :: v),
              Term.mkApps (.sym (emb.mapSym (.defn .ifteBool)))
                [ Term.mkApps (.sym (emb.mapSym (.defn (.inner M.zeroSym)))) (csT :: v),
                  .sym (emb.mapSym (.ctor .cFalse)),
                  Term.mkApps (.sym (emb.mapSym (.defn .equal)))
                    (csT :: (List.ofFn (fun i : Fin a =>
                        Term.mkApps (.sym (emb.mapSym (.defn (.inner (M.predSym i))))) (csT :: u)) ++
                      List.ofFn (fun i : Fin a =>
                        Term.mkApps (.sym (emb.mapSym (.defn (.inner (M.predSym i))))) (csT :: v)))) ] ]) := by
      intro u v n m hu hv
      let tysEq := .base .list :: (M.argTys ++ M.argTys)
      have hvs : mkVars 0 tysEq = (0, .base .list) :: (mkVars 1 M.argTys ++ mkVars (1 + a) M.argTys) := by
        change (0, .base .list) :: mkVars 1 (M.argTys ++ M.argTys) = _; rw [mkVars_append]
      have hlhs : (succEqualRule M).lhs =
          Term.mkApps (.sym (BaseSym.defn .equal)) ((mkVars 0 tysEq).map Term.var) := by
        unfold succEqualRule; rw [hvs]; simp only [List.map_cons, List.map_append]; rfl
      have hst := appEquiv_of_ext_mkVars_rule emb (RBig := RBig) (f := BaseSym.defn .equal) rfl
        (tys := tysEq) (rl := succEqualRule M) hlhs
        (hExt.mem_map _ (hmem_own _ (by unfold succOwnRules; simp)))
        (hcf (succEqualRule M) (hmem_own _ (by unfold succOwnRules; simp))).1.2
        (fun pats' rhs' hm' => by
          match succOwn_allowed_of_mem M hExt (d := .equal) (fun _ h => nomatch h) hm' with
          | Exists.intro rl (And.intro hrl (And.intro hl hr)) =>
            unfold SuccOwnAllowed at hrl; subst hrl; exact And.intro hl hr)
        (args := csT :: (u ++ v)) (by simp [tysEq, M.rep_len hu, M.rep_len hv])
        (hrep_pair_ty emb RBig hExt cs hu hv)
      let g := substOfPairs (((mkVars 0 tysEq).map emb.mapVar).zip (csT :: (u ++ v)))
      have hmapG : (mkVars 0 tysEq).map (fun v => g (emb.mapVar v)) = csT :: (u ++ v) :=
        map_substOfPairs_zip_emb emb (noDup_mkVars 0 tysEq)
          (by simp [tysEq, mkVars_length, M.rep_len hu, M.rep_len hv])
      rw [hvs, List.map_cons, List.map_append] at hmapG
      injection hmapG with hg0 hrest
      have hpair := List.append_inj hrest (by simp [mkVars_length, M.rep_len hu])
      refine Eq.mp (congrArg (AppEquiv RBig _) ?_) hst
      change (emb.mapTerm (succEqualRule M).rhs).subst g = _
      unfold succEqualRule
      simp only [subst_mapTerm_mkApps, List.map_cons, List.map_nil, List.map_append, List.map_ofFn,
        SigLift.mapTerm, Term.subst, List.map_map, Function.comp_def, hg0]
      rw [hpair.1, hpair.2]
    intro n; induction n with
    | zero =>
      intro m u v hu hv
      have hpu := hrep_pred' emb RBig hExt hu; have hpv := hrep_pred' emb RBig hExt hv
      have hinner_ty := HasType.app (HasType.app (HasType.app hif_ty (htyZ v m hv)) hf_ty)
        (htyEq _ _ 0 (m - 1) hpu hpv)
      have hif := hifte_bool emb RBig hExt (bv := true) (htyZ v m hv) hinner_ty
        (hrep_zero' emb RBig hExt hu)
      have hdec : decide (0 = m) = decide (m = 0) := by
        by_cases hm : m = 0
        . subst hm; rfl
        . have hne : Not (0 = m) := fun e => hm e.symm
          simp [hm, hne]
      rw [hdec]; exact ((heq_step u v 0 m hu hv).trans hif).evalOnly (hrep_zero' emb RBig hExt hv)
    | succ n' ih =>
      intro m u v hu hv
      have hpu := hrep_pred' emb RBig hExt hu; simp only [Nat.add_sub_cancel] at hpu
      have hpv := hrep_pred' emb RBig hExt hv
      have hrec_ty := htyEq _ _ n' (m - 1) hpu hpv
      have hinner_ty := HasType.app (HasType.app (HasType.app hif_ty (htyZ v m hv)) hf_ty) hrec_ty
      have hif1 := hifte_bool emb RBig hExt (bv := false) (htyZ v m hv) hinner_ty
        (hrep_zero' emb RBig hExt hu)
      have hif2 := hifte_bool emb RBig hExt (bv := decide (m = 0)) hf_ty hrec_ty
        (hrep_zero' emb RBig hExt hv)
      cases m with
      | zero =>
        simp only [decide_true, ite_true] at hif2
        exact ((heq_step u v (n' + 1) 0 hu hv).trans (hif1.trans hif2)).evalOnly
          (evalOnly_of_data hExt.no_ctor_rules (emb.isData_mapTerm (boolTermBase_isData false)))
      | succ m' =>
        have hne0 : decide (m' + 1 = 0) = false := by simp
        rw [hne0] at hif2
        have hdec : decide (n' + 1 = m' + 1) = decide (n' = m') := by
          by_cases heq : n' = m'
          . subst heq; simp
          . simp [heq]
        rw [hdec]; simp only [Nat.add_sub_cancel] at hpv
        exact ((heq_step u v (n' + 1) (m' + 1) hu hv).trans (hif1.trans hif2)).evalOnly
          (ih m' _ _ hpu hpv)
  have hrep_succ : forall {sigBig : Sig} (emb : SigLift S sigBig) (RBig : RuleSet sigBig)
      (hExt : ExtendsDisjoint emb (FinATRS.mk (succAllRules M)).toRuleSet RBig)
      (cs : List Bool) (vec : List (Term sigBig)) (n : Nat),
      M.Rep (emb.comp (succLift M)) RBig (hExt.comp hExtInner) cs vec n ->
      M.Rep (emb.comp (succLift M)) RBig (hExt.comp hExtInner) cs
        (List.ofFn fun i : Fin a =>
          Term.mkApps (.sym (emb.mapSym (.defn (.succ i))))
            (emb.mapTerm (encodeBitsBase cs) :: vec))
        (Nat.min (n + 1) (M.P cs.length - 1)) := by
    intro sigBig emb RBig hExt cs vec n hn
    let embM := emb.comp (succLift M); let hExtM := hExt.comp hExtInner
    let csT := emb.mapTerm (encodeBitsBase (dType := succDefType M) cs)
    have htyCs : HasType csT (.base (emb.mapSort .list)) := emb.hasType_mapTerm (encodeBitsBase_hasType cs)
    have hty_succ : forall i : Fin a,
        HasType (Term.mkApps (.sym (emb.mapSym (.defn (.succ i)))) (csT :: vec))
          (emb.mapType (M.argTys[i.1]'i.2)) := fun i =>
      hasType_emb_mkApps emb (d := .succ i) (tys := .base .list :: M.argTys)
        (ret := M.argTys[i.1]'i.2) rfl (by simp [M.rep_len hn]) (fun j hj => by
          cases j with | zero => exact htyCs | succ r => exact M.rep_typed hn r (Nat.lt_of_succ_lt_succ hj))
    have hty_succ2 : forall (i : Fin a) (w : List (Term sigBig)) (m : Nat),
        M.Rep embM RBig hExtM cs w m ->
        HasType (Term.mkApps (.sym (emb.mapSym (.defn (.succ2 i)))) (csT :: (vec ++ w)))
          (emb.mapType (M.argTys[i.1]'i.2)) := fun i w m hw =>
      hasType_emb_mkApps emb (d := .succ2 i) (tys := .base .list :: (M.argTys ++ M.argTys))
        (ret := M.argTys[i.1]'i.2) rfl (by simp [M.rep_len hn, M.rep_len hw])
        (hrep_pair_ty emb RBig hExt cs hn hw)
    have hty_succ3_args : forall (i : Fin a) (mi : Term sigBig) (w : List (Term sigBig)) (m : Nat),
        HasType mi (emb.mapType (M.argTys[i.1]'i.2)) ->
        forall (hw : M.Rep embM RBig hExtM cs w m),
        forall j (hj : j < (.base .list :: (M.argTys ++ (M.argTys[i.1]'i.2 :: M.argTys))).length),
          HasType ((csT :: (vec ++ (mi :: w)))[j]'(by
              simp only [List.length_cons, List.length_append, M.rep_len hn, M.rep_len hw]
              simp only [List.length_cons, List.length_append] at hj; exact hj))
            (emb.mapType ((.base .list :: (M.argTys ++ (M.argTys[i.1]'i.2 :: M.argTys)))[j]'hj)) := by
      intro i mi w m hmi hw j hj
      cases j with
      | zero => exact htyCs
      | succ r =>
        simp only [List.getElem_cons_succ]
        by_cases hlt : r < a
        . rw [List.getElem_append_left (by rw [M.rep_len hn]; exact hlt), List.getElem_append_left hlt]
          exact M.rep_typed hn r hlt
        . have hge := Nat.le_of_not_lt hlt
          rw [List.getElem_append_right (by rw [M.rep_len hn]; exact hge), List.getElem_append_right hge]
          simp only [M.rep_len hn]
          have hsublt : r - a < a + 1 := by
            simp only [List.length_cons, List.length_append] at hj
            exact Nat.sub_lt_left_of_lt_add hge (Nat.lt_of_succ_lt_succ hj)
          have hcase : forall (t : Nat) (ht : t < a + 1),
              HasType ((mi :: w)[t]'(by simp [M.rep_len hw]; exact ht))
                (emb.mapType ((M.argTys[i.1]'i.2 :: M.argTys)[t]'(by simp only [List.length_cons]; exact ht))) := by
            intro t ht; cases t with
            | zero => exact hmi | succ q => exact M.rep_typed hw q (Nat.lt_of_succ_lt_succ ht)
          exact hcase (r - a) hsublt
    have hty_seedI : forall i : Fin a,
        HasType (.app (.sym (emb.mapSym (.defn (.inner (M.seedSym i))))) csT)
          (emb.mapType (M.argTys[i.1]'i.2)) := fun i => by
      have h0 := M.hasType_seed embM cs i; rw [hcsLift emb] at h0; exact h0
    have hty_succ3_pred : forall (i : Fin a) (w : List (Term sigBig)) (k : Nat)
        (hw : M.Rep embM RBig hExtM cs w k),
        HasType (Term.mkApps (.sym (emb.mapSym (.defn (.succ3 i))))
          (csT :: (vec ++ (w[i.1]'(by rw [M.rep_len hw]; exact i.2) ::
            List.ofFn (fun j : Fin a =>
              Term.mkApps (.sym (emb.mapSym (.defn (.inner (M.predSym j))))) (csT :: w))))))
          (emb.mapType (M.argTys[i.1]'i.2)) := fun i w k hw =>
      hasType_emb_mkApps emb (d := .succ3 i)
        (tys := .base .list :: (M.argTys ++ (M.argTys[i.1]'i.2 :: M.argTys)))
        (ret := M.argTys[i.1]'i.2) rfl (by simp [M.rep_len hn, a])
        (hty_succ3_args i _ _ (k - 1) (M.rep_typed hw i.1 i.2) (hrep_pred' emb RBig hExt hw))
    have hsucc2_step : forall (i : Fin a) (vecK : List (Term sigBig)) (k : Nat)
        (hk : M.Rep embM RBig hExtM cs vecK k),
        AppEquiv RBig
          (Term.mkApps (.sym (emb.mapSym (.defn (.succ2 i)))) (csT :: (vec ++ vecK)))
          (Term.mkApps (.sym (emb.mapSym (.defn (.ifte i))))
            [ Term.mkApps (.sym (emb.mapSym (.defn (.inner M.zeroSym)))) (csT :: vecK),
              .app (.sym (emb.mapSym (.defn (.inner (M.seedSym i))))) csT,
              Term.mkApps (.sym (emb.mapSym (.defn (.succ3 i))))
                (csT :: (vec ++ (vecK[i.1]'(by rw [M.rep_len hk]; exact i.2) ::
                  List.ofFn (fun j : Fin a =>
                    Term.mkApps (.sym (emb.mapSym (.defn (.inner (M.predSym j))))) (csT :: vecK))))) ]) := by
      intro i vecK k hk
      let tys2 := .base .list :: (M.argTys ++ M.argTys)
      let rl2 := (succCompRules M i)[1]'(by simp [succCompRules])
      have hvs2 : mkVars 0 tys2 = (0, .base .list) :: (mkVars 1 M.argTys ++ mkVars (1 + a) M.argTys) := by
        change (0, .base .list) :: mkVars 1 (M.argTys ++ M.argTys) = _; rw [mkVars_append]
      have hlhs2 : rl2.lhs =
          Term.mkApps (.sym (BaseSym.defn (.succ2 i))) ((mkVars 0 tys2).map Term.var) := by
        simp only [rl2, succCompRules, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [hvs2]; simp only [List.map_cons, List.map_append]; rfl
      have hst := appEquiv_of_ext_mkVars_rule emb (RBig := RBig) (f := BaseSym.defn (.succ2 i)) rfl
        (tys := tys2) (rl := rl2) hlhs2
        (hExt.mem_map _ (hmem_own _ (hcomp_mem i rl2 (List.getElem_mem _))))
        (hcf rl2 (hmem_own _ (hcomp_mem i rl2 (List.getElem_mem _)))).1.2
        (fun pats' rhs' hm' => by
          match succOwn_allowed_of_mem M hExt (d := .succ2 i) (fun _ h => nomatch h) hm' with
          | Exists.intro rl (And.intro hrl (And.intro hl hr)) =>
            unfold SuccOwnAllowed at hrl; subst hrl; exact And.intro hl hr)
        (args := csT :: (vec ++ vecK)) (by simp [tys2, M.rep_len hn, M.rep_len hk])
        (hrep_pair_ty emb RBig hExt cs hn hk)
      let g := substOfPairs (((mkVars 0 tys2).map emb.mapVar).zip (csT :: (vec ++ vecK)))
      have hmapG : (mkVars 0 tys2).map (fun v => g (emb.mapVar v)) = csT :: (vec ++ vecK) :=
        map_substOfPairs_zip_emb emb (noDup_mkVars 0 tys2)
          (by simp [tys2, mkVars_length, M.rep_len hn, M.rep_len hk])
      rw [hvs2, List.map_cons, List.map_append] at hmapG
      injection hmapG with hg0 hrest
      have hpair := List.append_inj hrest (by simp [mkVars_length, M.rep_len hn])
      have hmi_eq : g (emb.mapVar ((mkVars (1 + a) M.argTys)[i.1]'(by rw [mkVars_length]; exact i.2))) =
          vecK[i.1]'(by rw [M.rep_len hk]; exact i.2) := by
        have hq := congrArg (fun l => l[i.1]?) hpair.2
        rw [List.getElem?_eq_getElem (by rw [List.length_map, mkVars_length]; exact i.2),
          List.getElem_map, List.getElem?_eq_getElem (by rw [M.rep_len hk]; exact i.2)] at hq
        exact Option.some.inj hq
      refine Eq.mp (congrArg (AppEquiv RBig _) ?_) hst
      change (emb.mapTerm rl2.rhs).subst g = _
      simp only [rl2, succCompRules, List.getElem_cons_succ, List.getElem_cons_zero,
        subst_mapTerm_mkApps, List.map_cons, List.map_nil, List.map_append, List.map_ofFn,
        SigLift.mapTerm, Term.subst, List.map_map, Function.comp_def, hg0]
      rw [hpair.1, hpair.2, hmi_eq]
    have hsucc3_step : forall (i : Fin a) (mi : Term sigBig) (w : List (Term sigBig)) (m : Nat)
        (hmi : HasType mi (emb.mapType (M.argTys[i.1]'i.2)))
        (hw : M.Rep embM RBig hExtM cs w m),
        AppEquiv RBig
          (Term.mkApps (.sym (emb.mapSym (.defn (.succ3 i)))) (csT :: (vec ++ (mi :: w))))
          (Term.mkApps (.sym (emb.mapSym (.defn (.ifte i))))
            [ Term.mkApps (.sym (emb.mapSym (.defn .equal))) (csT :: (vec ++ w)),
              mi,
              Term.mkApps (.sym (emb.mapSym (.defn (.succ2 i)))) (csT :: (vec ++ w)) ]) := by
      intro i mi w m hmi hw
      let tys3 := .base .list :: (M.argTys ++ (M.argTys[i.1]'i.2 :: M.argTys))
      let rl3 := (succCompRules M i)[2]'(by simp [succCompRules])
      have hvs3 : mkVars 0 tys3 = (0, .base .list) ::
          (mkVars 1 M.argTys ++ ((1 + a, M.argTys[i.1]'i.2) :: mkVars (2 + a) M.argTys)) := by
        change (0, .base .list) :: mkVars 1 (M.argTys ++ (M.argTys[i.1]'i.2 :: M.argTys)) = _
        rw [mkVars_append]; simp only [mkVars, a]; rw [Nat.add_comm 1 a, Nat.add_comm 2 a]
      have hlhs3 : rl3.lhs =
          Term.mkApps (.sym (BaseSym.defn (.succ3 i))) ((mkVars 0 tys3).map Term.var) := by
        simp only [rl3, succCompRules, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [hvs3]; simp only [List.map_cons, List.map_append]; rfl
      have hst := appEquiv_of_ext_mkVars_rule emb (RBig := RBig) (f := BaseSym.defn (.succ3 i)) rfl
        (tys := tys3) (rl := rl3) hlhs3
        (hExt.mem_map _ (hmem_own _ (hcomp_mem i rl3 (List.getElem_mem _))))
        (hcf rl3 (hmem_own _ (hcomp_mem i rl3 (List.getElem_mem _)))).1.2
        (fun pats' rhs' hm' => by
          match succOwn_allowed_of_mem M hExt (d := .succ3 i) (fun _ h => nomatch h) hm' with
          | Exists.intro rl (And.intro hrl (And.intro hl hr)) =>
            unfold SuccOwnAllowed at hrl; subst hrl; exact And.intro hl hr)
        (args := csT :: (vec ++ (mi :: w))) (by simp [tys3, M.rep_len hn, M.rep_len hw])
        (hty_succ3_args i mi w m hmi hw)
      let g := substOfPairs (((mkVars 0 tys3).map emb.mapVar).zip (csT :: (vec ++ (mi :: w))))
      have hmapG : (mkVars 0 tys3).map (fun v => g (emb.mapVar v)) = csT :: (vec ++ (mi :: w)) :=
        map_substOfPairs_zip_emb emb (noDup_mkVars 0 tys3)
          (by simp [tys3, mkVars_length, M.rep_len hn, M.rep_len hw])
      rw [hvs3, List.map_cons, List.map_append, List.map_cons] at hmapG
      injection hmapG with hg0 hrest
      have hpair := List.append_inj hrest (by simp [mkVars_length, M.rep_len hn])
      injection hpair.2 with hgm hgw
      refine Eq.mp (congrArg (AppEquiv RBig _) ?_) hst
      change (emb.mapTerm rl3.rhs).subst g = _
      simp only [rl3, succCompRules, List.getElem_cons_succ, List.getElem_cons_zero,
        subst_mapTerm_mkApps, List.map_cons, List.map_nil, List.map_append,
        SigLift.mapTerm, Term.subst, List.map_map, Function.comp_def, hg0]
      rw [hpair.1, hgm, hgw]
    have hsucc2_rep : forall (k : Nat) (vecK : List (Term sigBig)),
        M.Rep embM RBig hExtM cs vecK k ->
        M.Rep embM RBig hExtM cs
          (List.ofFn fun i : Fin a =>
            Term.mkApps (.sym (emb.mapSym (.defn (.succ2 i)))) (csT :: (vec ++ vecK)))
          (if n < k then n + 1 else M.P cs.length - 1) := by
      intro k; induction k with
      | zero =>
        intro vecK hk
        rw [ite_of_false (Nat.not_lt_zero n)]
        refine M.rep_appEquiv (hrep_seed' emb RBig hExt cs) (by simp [a]) (fun idx hidx => ?_)
          (fun idx hidx => by simp only [List.getElem_ofFn]; exact hty_succ2 (Fin.mk idx hidx) vecK 0 hk)
        simp only [List.getElem_ofFn]
        let i : Fin a := Fin.mk idx hidx
        exact (hsucc2_step i vecK 0 hk).trans
          (hifte_i emb RBig hExt i (bv := true) (hty_seedI i) (hty_succ3_pred i vecK 0 hk)
            (hrep_zero' emb RBig hExt hk))
      | succ k' ihk =>
        intro vecK hk
        have hpredK := hrep_pred' emb RBig hExt hk; simp only [Nat.add_sub_cancel] at hpredK
        have heqNK := hrep_eq emb RBig hExt cs n k' vec _ hn hpredK
        have hstep23 : forall i : Fin a,
            AppEquiv RBig
              (Term.mkApps (.sym (emb.mapSym (.defn (.succ2 i)))) (csT :: (vec ++ vecK)))
              (if decide (n = k') then vecK[i.1]'(by rw [M.rep_len hk]; exact i.2)
               else Term.mkApps (.sym (emb.mapSym (.defn (.succ2 i))))
                 (csT :: (vec ++ List.ofFn (fun j : Fin a =>
                   Term.mkApps (.sym (emb.mapSym (.defn (.inner (M.predSym j))))) (csT :: vecK))))) :=
          fun i => ((hsucc2_step i vecK (k' + 1) hk).trans
            (hifte_i emb RBig hExt i (bv := false) (hty_seedI i) (hty_succ3_pred i vecK (k' + 1) hk)
              (hrep_zero' emb RBig hExt hk))).trans
            ((hsucc3_step i _ _ k' (M.rep_typed hk i.1 i.2) hpredK).trans
              (hifte_i emb RBig hExt i (bv := decide (n = k'))
                (M.rep_typed hk i.1 i.2) (hty_succ2 i _ k' hpredK) heqNK))
        by_cases hnk : n = k'
        . subst hnk; rw [ite_of_true (Nat.lt_succ_self n)]
          refine M.rep_appEquiv hk (by simp [a]) (fun idx hidx => ?_)
            (fun idx hidx => by simp only [List.getElem_ofFn]; exact hty_succ2 (Fin.mk idx hidx) vecK (n + 1) hk)
          simp only [List.getElem_ofFn]
          have h := hstep23 (Fin.mk idx hidx); simp only [decide_true, ite_true] at h; exact h
        . have hiff : n < k' + 1 <-> n < k' :=
            Iff.intro (fun h => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hnk) (fun h => Nat.lt_succ_of_lt h)
          have hite_eq : (if n < k' + 1 then n + 1 else M.P cs.length - 1) =
              (if n < k' then n + 1 else M.P cs.length - 1) := by
            by_cases hlt : n < k'
            . rw [ite_of_true (hiff.mpr hlt), ite_of_true hlt]
            . rw [ite_of_false (fun h => hlt (hiff.mp h)), ite_of_false hlt]
          rw [hite_eq]
          refine M.rep_appEquiv (ihk _ hpredK) (by simp [a]) (fun idx hidx => ?_)
            (fun idx hidx => by simp only [List.getElem_ofFn]; exact hty_succ2 (Fin.mk idx hidx) vecK (k' + 1) hk)
          simp only [List.getElem_ofFn]
          have h := hstep23 (Fin.mk idx hidx)
          have hdecF : decide (n = k') = false := by simp [hnk]
          rw [hdecF] at h; exact h
    have hs2 := hsucc2_rep (M.P cs.length - 1) _ (hrep_seed' emb RBig hExt cs)
    have hmin_eq : Nat.min (n + 1) (M.P cs.length - 1) =
        if n < M.P cs.length - 1 then n + 1 else M.P cs.length - 1 := by
      by_cases hlt : n < M.P cs.length - 1
      . rw [ite_of_true hlt]; exact Nat.min_eq_left hlt
      . rw [ite_of_false hlt]; exact Nat.min_eq_right (Nat.le_trans (Nat.le_of_not_lt hlt) (Nat.le_succ n))
    rw [hmin_eq]
    refine M.rep_appEquiv hs2 (by simp [a]) (fun idx hidx => ?_)
      (fun idx hidx => by simp only [List.getElem_ofFn]; exact hty_succ (Fin.mk idx hidx))
    simp only [List.getElem_ofFn]
    let i : Fin a := Fin.mk idx hidx
    let tys1 := .base .list :: M.argTys
    let rl1 := (succCompRules M i)[0]'(by simp [succCompRules])
    have hst1 := appEquiv_of_ext_mkVars_rule emb (RBig := RBig) (f := BaseSym.defn (.succ i)) rfl
      (tys := tys1) (rl := rl1) rfl
      (hExt.mem_map _ (hmem_own _ (hcomp_mem i rl1 (List.getElem_mem _))))
      (hcf rl1 (hmem_own _ (hcomp_mem i rl1 (List.getElem_mem _)))).1.2
      (fun pats' rhs' hm' => by
        match succOwn_allowed_of_mem M hExt (d := .succ i) (fun _ h => nomatch h) hm' with
        | Exists.intro rl (And.intro hrl (And.intro hl hr)) =>
          unfold SuccOwnAllowed at hrl; subst hrl; exact And.intro hl hr)
      (args := csT :: vec) (by simp [tys1, M.rep_len hn]) (fun j hj => by
        cases j with | zero => exact htyCs | succ r => exact M.rep_typed hn r (Nat.lt_of_succ_lt_succ hj))
    let g1 := substOfPairs (((mkVars 0 tys1).map emb.mapVar).zip (csT :: vec))
    have hmapG1 : (mkVars 0 tys1).map (fun v => g1 (emb.mapVar v)) = csT :: vec :=
      map_substOfPairs_zip_emb emb (noDup_mkVars 0 tys1) (by simp [tys1, mkVars_length, M.rep_len hn])
    change (g1 (emb.mapVar (0, .base .list)) :: (mkVars 1 M.argTys).map (fun v => g1 (emb.mapVar v))) =
      csT :: vec at hmapG1
    injection hmapG1 with hg0 hgv
    refine Eq.mp (congrArg (AppEquiv RBig _) ?_) hst1
    change (emb.mapTerm rl1.rhs).subst g1 = _
    simp only [rl1, succCompRules, List.getElem_cons_zero, subst_mapTerm_mkApps, List.map_cons,
      List.map_append, List.map_ofFn, SigLift.mapTerm, Term.subst, List.map_map, Function.comp_def, hg0]
    rw [hgv]
  exact {
    Def := SuccDef M.Def M.argTys.length
    decDef := inferInstance
    allDefs := SuccDef.allDefs M.allDefs M.argTys.length
    allDefs_complete := SuccDef.allDefs_complete M.allDefs_complete M.argTys.length
    defType := succDefType M
    rules := succAllRules M
    validCF := hcf
    argTys := M.argTys
    P := M.P
    P_pos := M.P_pos
    orderBound := M.orderBound
    orderBound_pos := M.orderBound_pos
    defType_order_le := succDefType_order_le M
    argTys_order_lt := M.argTys_order_lt
    seedSym := fun i => .inner (M.seedSym i)
    zeroSym := .inner M.zeroSym
    predSym := fun i => .inner (M.predSym i)
    seedSym_type := M.seedSym_type
    zeroSym_type := M.zeroSym_type
    predSym_type := M.predSym_type
    Rep := fun emb RBig hExt => M.Rep (emb.comp (succLift M)) RBig (hExt.comp hExtInner)
    rep_len := M.rep_len
    rep_lt := M.rep_lt
    rep_typed := fun hrep i hi => M.rep_typed hrep i hi
    rep_appEquiv := fun hrep hlen ha ht => M.rep_appEquiv hrep hlen ha ht
    rep_seed := fun emb RBig hExt cs => hrep_seed' emb RBig hExt cs
    rep_zero := fun {sigBig emb RBig hExt cs vec m} hrep => hrep_zero' emb RBig hExt hrep
    rep_pred := fun {sigBig emb RBig hExt cs vec m} hrep => hrep_pred' emb RBig hExt hrep
    equalSym := .equal
    succSym := .succ
    equalSym_type := rfl
    succSym_type := fun _ => rfl
    rep_equal := fun {sigBig emb RBig hExt cs u v n m} hu hv => hrep_eq emb RBig hExt cs n m u v hu hv
    rep_succ := fun {sigBig emb RBig hExt cs vec m} hrep => hrep_succ emb RBig hExt cs vec m hrep
  }

/-! ## Section 4: Linear Counting Module `C_lin` (Example 4.3) -/

/-- Defined symbols of the linear counting module `C_lin` (`seed`, `pred`, `zero`). -/
inductive LinDef : Type where
  | seed : LinDef
  | pred : LinDef
  | zero : LinDef
  deriving DecidableEq, Repr

/-- Type assignment for `C_lin` defined symbols (all order `1`). -/
def linDefType : LinDef -> SType BaseSort
  | .seed => .arr (.base .list) (.base .list)
  | .pred => .arr (.base .list) (.arr (.base .list) (.base .list))
  | .zero => .arr (.base .list) (.arr (.base .list) (.base .bool))

/-- Explicit 5-rule list of `C_lin` (Example 4.3). -/
def linRules : List (Rule (mkBaseSig LinDef linDefType)) :=
  let vCs : Var (mkBaseSig LinDef linDefType) := (0, .base .list)
  let vX : Var (mkBaseSig LinDef linDefType) := (1, .base .symb)
  let vXs : Var (mkBaseSig LinDef linDefType) := (2, .base .list)
  let consPat : Term (mkBaseSig LinDef linDefType) :=
    Term.mkApps (.sym (.ctor .cCons)) [.var vX, .var vXs]
  [ Rule.mk (Term.mkApps (.sym (.defn .seed)) [.var vCs]) (.var vCs),
    Rule.mk (Term.mkApps (.sym (.defn .pred)) [.var vCs, .sym (.ctor .cNil)]) (.sym (.ctor .cNil)),
    Rule.mk (Term.mkApps (.sym (.defn .pred)) [.var vCs, consPat]) (.var vXs),
    Rule.mk (Term.mkApps (.sym (.defn .zero)) [.var vCs, .sym (.ctor .cNil)]) (.sym (.ctor .cTrue)),
    Rule.mk (Term.mkApps (.sym (.defn .zero)) [.var vCs, consPat]) (.sym (.ctor .cFalse)) ]

/-- Cons-free validity of `linRules`. -/
theorem linRules_validCF : ValidConsFreeATRS (FinATRS.mk linRules).toRuleSet := by
  let S := mkBaseSig LinDef linDefType
  let vCs : Var S := (0, .base .list); let vX : Var S := (1, .base .symb); let vXs : Var S := (2, .base .list)
  have hnd3 : NoDup [vCs, vX, vXs] :=
    NoDup.cons (fun h => by simp [vCs, vX, vXs] at h)
      (NoDup.cons (fun h => by simp [vX, vXs] at h) (NoDup.cons (fun h => List.not_mem_nil h) NoDup.nil))
  have hnd1 : NoDup [vCs] := NoDup.cons (fun h => List.not_mem_nil h) NoDup.nil
  have hconsPat : IsPattern (Term.mkApps (.sym (.ctor .cCons)) [.var vX, .var vXs] : Term S) :=
    IsPattern.ctor (sig := S) (.ctor .cCons) _ .list rfl rfl (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | h2
      . exact IsPattern.var vX
      . rcases List.mem_cons.mp h2 with rfl | hn
        . exact IsPattern.var vXs
        . exact False.elim (List.not_mem_nil hn))
  have hp2 : forall p,
      Membership.mem ([.var vCs, Term.mkApps (.sym (BaseSym.ctor .cCons)) [.var vX, .var vXs]] : List (Term S)) p ->
      IsPattern p := fun p hp => by
    rcases List.mem_cons.mp hp with rfl | h5
    . exact IsPattern.var vCs
    . rcases List.mem_cons.mp h5 with rfl | hn
      . exact hconsPat
      . exact False.elim (List.not_mem_nil hn)
  intro rl hrl; unfold linRules at hrl
  rcases List.mem_cons.mp hrl with rfl | h2
  . exact GoodTerm.toValidCF_varRule (sig := S) (f := .defn .seed) rfl (vs := [vCs]) (ret := .base .list)
      rfl hnd1 (GoodTerm.var (List.mem_cons_self ..))
  . rcases List.mem_cons.mp h2 with rfl | h3
    . exact GoodTerm.toValidCF_ctorRule (sig := S) (f := .defn .pred) (c := .ctor .cNil) (sC := .list)
        rfl rfl rfl (preVs := [vCs]) (postVs := []) (ret := .base .list) rfl hnd1
        (GoodTerm.sym_baseCtor (sig := S) (s := .list) rfl)
    . rcases List.mem_cons.mp h3 with rfl | h4
      . exact And.intro (And.intro (Exists.intro (.base .list) (And.intro rfl rfl)) (fun v hv => by
            simp only [Term.vars, List.mem_cons, List.not_mem_nil, or_false] at hv; subst hv
            simp [Term.mkApps, Term.vars]))
          (And.intro (Exists.intro (.defn .pred) (Exists.intro _ (And.intro rfl (And.intro rfl hp2))))
            (And.intro hnd3 (isConsFree_of_onlyBaseCtors (Exists.intro (.base .list) rfl) True.intro)))
      . rcases List.mem_cons.mp h4 with rfl | h5
        . exact GoodTerm.toValidCF_ctorRule (sig := S) (f := .defn .zero) (c := .ctor .cNil) (sC := .list)
            rfl rfl rfl (preVs := [vCs]) (postVs := []) (ret := .base .bool) rfl hnd1
            (GoodTerm.sym_baseCtor (sig := S) (s := .bool) rfl)
        . rcases List.mem_cons.mp h5 with rfl | hn
          . exact And.intro (And.intro (Exists.intro (.base .bool) (And.intro rfl rfl))
                (fun _ hv => False.elim (List.not_mem_nil hv)))
              (And.intro (Exists.intro (.defn .zero) (Exists.intro _ (And.intro rfl (And.intro rfl hp2))))
                (And.intro hnd3 (isConsFree_of_onlyBaseCtors (Exists.intro (.base .bool) rfl)
                  (fun _ => Exists.intro .bool rfl))))
          . exact False.elim (List.not_mem_nil hn)

/-- Exact allowed rule(s) in `linRules` for each `LinDef` symbol. -/
def LinAllowed (rl : Rule (mkBaseSig LinDef linDefType)) : LinDef -> Prop
  | .seed => rl = linRules[0]'(by simp [linRules])
  | .pred => rl = linRules[1]'(by simp [linRules]) \/ rl = linRules[2]'(by simp [linRules])
  | .zero => rl = linRules[3]'(by simp [linRules]) \/ rl = linRules[4]'(by simp [linRules])

/-- Classifies any ambient `RBig` rule matching a `LinDef` head symbol. -/
theorem linRules_allowed_of_mem {sigBig : Sig}
    {emb : SigLift (mkBaseSig LinDef linDefType) sigBig} {RBig : RuleSet sigBig}
    (hExt : ExtendsDisjoint emb (FinATRS.mk linRules).toRuleSet RBig)
    {d : LinDef} {pats : List (Term sigBig)} {rhs : Term sigBig}
    (hmem : RBig (Rule.mk (Term.mkApps (.sym (emb.mapSym (.defn d))) pats) rhs)) :
    Exists fun rl => LinAllowed rl d /\
      Term.mkApps (.sym (emb.mapSym (.defn d))) pats = emb.mapTerm rl.lhs /\
      rhs = emb.mapTerm rl.rhs := by
  match hExt.head_inv_fin (f := .defn d) rfl hmem with
  | Exists.intro rl (And.intro hrl (And.intro hl hr)) =>
    have hhd : forall s : LinDef, rl.lhs.head = .sym (.defn s) -> d = s := fun s hs => by
      have h0 := congrArg Term.head hl
      rw [Term.head_mkApps, emb.head_mapTerm, hs] at h0
      simp only [Term.head, SigLift.mapTerm] at h0
      injection h0 with h1; have h2 := emb.mapSym_inj _ _ h1; injection h2
    unfold linRules at hrl
    rcases List.mem_cons.mp hrl with rfl | h2
    . have hds := hhd .seed rfl; subst hds; exact Exists.intro _ (And.intro rfl (And.intro hl hr))
    . rcases List.mem_cons.mp h2 with rfl | h3
      . have hds := hhd .pred rfl; subst hds; exact Exists.intro _ (And.intro (Or.inl rfl) (And.intro hl hr))
      . rcases List.mem_cons.mp h3 with rfl | h4
        . have hds := hhd .pred rfl; subst hds; exact Exists.intro _ (And.intro (Or.inr rfl) (And.intro hl hr))
        . rcases List.mem_cons.mp h4 with rfl | h5
          . have hds := hhd .zero rfl; subst hds; exact Exists.intro _ (And.intro (Or.inl rfl) (And.intro hl hr))
          . rcases List.mem_cons.mp h5 with rfl | hn
            . have hds := hhd .zero rfl; subst hds; exact Exists.intro _ (And.intro (Or.inr rfl) (And.intro hl hr))
            . exact False.elim (List.not_mem_nil hn)

/-- **Example 4.3 (`C_lin`, Kop & Simonsen 2017):** First-order `(fun n => n + 1)`-pre-counting module
representing `m <= |cs|` by terms evaluating exclusively to the suffix `bitSuffix cs m`. -/
def linCountingModule : PreCountingModule := by
  let S := mkBaseSig LinDef linDefType
  let RepLin : forall {sigBig : Sig} (emb : SigLift S sigBig) (RBig : RuleSet sigBig),
      ExtendsDisjoint emb (FinATRS.mk linRules).toRuleSet RBig ->
      List Bool -> List (Term sigBig) -> Nat -> Prop :=
    fun {sigBig} emb RBig _ cs vec m =>
      Exists fun hlen : vec.length = 1 =>
        m <= cs.length /\
        HasType (vec[0]'(by rw [hlen]; exact Nat.zero_lt_one)) (.base (emb.mapSort .list)) /\
        EvalOnly RBig (vec[0]'(by rw [hlen]; exact Nat.zero_lt_one))
          (emb.mapTerm (encodeBitsBase (dType := linDefType) (bitSuffix cs m)))
  have hvec1 : forall {a : Type} {vec : List a} (hlen : vec.length = 1),
      vec = [vec[0]'(by rw [hlen]; exact Nat.zero_lt_one)] := fun hlen =>
    List.ext_getElem (by simp [hlen]) (fun i hi _ => match i, hi with
      | 0, _ => rfl
      | _ + 1, hi => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (by rw [hlen] at hi; exact hi))))
  exact {
    Def := LinDef
    decDef := inferInstance
    allDefs := [.seed, .pred, .zero]
    allDefs_complete := fun d => by cases d <;> simp
    defType := linDefType
    rules := linRules
    validCF := linRules_validCF
    argTys := [.base .list]
    P := fun n => n + 1
    P_pos := fun n => Nat.succ_le_succ (Nat.zero_le n)
    orderBound := 1
    orderBound_pos := Nat.le_refl 1
    defType_order_le := fun d => by cases d <;> decide
    argTys_order_lt := fun ty h => by
      cases List.mem_cons.mp h with
      | inl e => subst e; exact Nat.le_refl 1 | inr hn => exact False.elim (List.not_mem_nil hn)
    seedSym := fun _ => .seed
    zeroSym := .zero
    predSym := fun _ => .pred
    seedSym_type := fun i => match i with
      | Fin.mk 0 _ => rfl | Fin.mk (_ + 1) hk => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hk))
    zeroSym_type := rfl
    predSym_type := fun i => match i with
      | Fin.mk 0 _ => rfl | Fin.mk (_ + 1) hk => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hk))
    Rep := RepLin
    rep_len := fun h => h.1
    rep_lt := fun h => Nat.lt_succ_of_le h.2.1
    rep_typed := fun h i hi => match i, hi with
      | 0, _ => h.2.2.1 | _ + 1, hi => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hi))
    rep_appEquiv := fun hrep hlen ha ht =>
      Exists.intro hlen (And.intro hrep.2.1 (And.intro (ht 0 Nat.zero_lt_one)
        ((ha 0 Nat.zero_lt_one).evalOnly hrep.2.2.2)))
    rep_seed := fun {sigBig} emb RBig hExt cs => by
      refine Exists.intro rfl (And.intro (Nat.le_refl cs.length) (And.intro ?_ ?_))
      . exact HasType.app
          (emb.hasType_mapTerm (t := .sym (.defn .seed)) (ty := .arr (.base .list) (.base .list)) rfl)
          (emb.hasType_mapTerm (encodeBitsBase_hasType cs))
      . let csT := emb.mapTerm (encodeBitsBase (dType := linDefType) cs)
        have hst := appEquiv_of_ext_mkVars_rule emb (RBig := RBig) (f := .defn .seed) rfl
          (tys := [.base .list]) (rl := linRules[0]'(by simp [linRules])) rfl
          (hExt.mem_map _ (List.getElem_mem _)) (linRules_validCF _ (List.getElem_mem _)).1.2
          (fun pats' rhs' hm' => by
            match linRules_allowed_of_mem hExt (d := .seed) hm' with
            | Exists.intro rl (And.intro hrl (And.intro hl hr)) =>
              unfold LinAllowed at hrl; subst hrl; exact And.intro hl hr)
          (args := [csT]) rfl (fun i hi => match i, hi with
            | 0, _ => emb.hasType_mapTerm (encodeBitsBase_hasType cs)
            | _ + 1, hi => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hi)))
        have hmapG : (mkVars 0 ([.base BaseSort.list] : List (SType BaseSort))).map
            (fun v => substOfPairs (((mkVars 0 [.base BaseSort.list]).map emb.mapVar).zip [csT])
              (emb.mapVar v)) = [csT] :=
          map_substOfPairs_zip_emb emb (noDup_mkVars 0 ([.base BaseSort.list] : List (SType BaseSort))) rfl
        injection hmapG with hg0 _
        simp only [linRules, List.getElem_cons_zero, SigLift.mapTerm, Term.subst, hg0] at hst
        simp only [Nat.add_sub_cancel, bitSuffix_length, List.getElem_ofFn]
        exact hst.evalOnly (evalOnly_of_data hExt.no_ctor_rules (emb.isData_mapTerm (encodeBitsBase_isData cs)))
    rep_zero := fun {sigBig emb RBig hExt cs vec m} hrep => by
      match hrep with
      | Exists.intro hlen (And.intro hle (And.intro _ hev0)) =>
        rw [hvec1 hlen]
        have hcsTy := emb.hasType_mapTerm (encodeBitsBase_hasType (dType := linDefType) cs)
        have huniqZ : forall pats' rhs',
            RBig (Rule.mk (Term.mkApps (.sym (emb.mapSym (.defn .zero))) pats') rhs') ->
            (Term.mkApps (.sym (emb.mapSym (.defn .zero))) pats' =
              emb.mapTerm (Term.mkApps (.sym (.defn .zero)) [.var (0, .base .list), .sym (.ctor .cNil)]) /\
              rhs' = emb.mapTerm (.sym (.ctor .cTrue))) \/
            (Term.mkApps (.sym (emb.mapSym (.defn .zero))) pats' =
              emb.mapTerm (Term.mkApps (.sym (.defn .zero))
                [.var (0, .base .list),
                  Term.mkApps (.sym (.ctor .cCons)) [.var (1, .base .symb), .var (2, .base .list)]]) /\
              rhs' = emb.mapTerm (.sym (.ctor .cFalse))) := fun pats' rhs' hm' => by
          match linRules_allowed_of_mem hExt (d := .zero) hm' with
          | Exists.intro rl (And.intro hrl (And.intro hl hr)) =>
            unfold LinAllowed at hrl
            cases hrl with
            | inl e => subst e; exact Or.inl (And.intro hl hr)
            | inr e => subst e; exact Or.inr (And.intro hl hr)
        cases m with
        | zero =>
          rw [bitSuffix_zero] at hev0
          exact (appEquiv_list_nil emb (RBig := RBig) (d := .zero)
            (rhsNil := .sym (.ctor .cTrue)) (rhsCons := .sym (.ctor .cFalse))
            (hExt.mem_map _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_self ..))))) huniqZ
            (fun _ h => False.elim (List.not_mem_nil h)) hcsTy hev0).evalOnly
            (evalOnly_of_data hExt.no_ctor_rules (emb.isData_mapTerm (boolTermBase_isData true)))
        | succ m' =>
          match bitSuffix_succ hle with
          | Exists.intro b hb =>
            rw [hb] at hev0
            have hst := appEquiv_list_cons emb (RBig := RBig) (d := .zero)
              (rhsNil := .sym (.ctor .cTrue)) (rhsCons := .sym (.ctor .cFalse))
              (hExt.mem_map _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))) huniqZ
              (fun _ h => False.elim (List.not_mem_nil h)) hcsTy hev0
            have hdecF : decide (m' + 1 = 0) = false := by simp
            rw [hdecF]
            exact hst.evalOnly (evalOnly_of_data hExt.no_ctor_rules (emb.isData_mapTerm (boolTermBase_isData false)))
    rep_pred := fun {sigBig emb RBig hExt cs vec m} hrep => by
      match hrep with
      | Exists.intro hlen (And.intro hle (And.intro hty0 hev0)) =>
        have hcsTy := emb.hasType_mapTerm (encodeBitsBase_hasType (dType := linDefType) cs)
        have hpredTy : HasType (Term.mkApps (.sym (emb.mapSym (.defn .pred)))
            (emb.mapTerm (encodeBitsBase (dType := linDefType) cs) :: vec)) (.base (emb.mapSort .list)) := by
          rw [hvec1 hlen]
          exact hasType_emb_mkApps emb (d := .pred) (tys := [.base .list, .base .list]) (ret := .base .list)
            rfl rfl (fun j hj => match j, hj with
              | 0, _ => hcsTy | 1, _ => hty0
              | _ + 2, hj => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj))))
        refine Exists.intro rfl (And.intro (Nat.le_trans (Nat.sub_le m 1) hle)
          (And.intro (by simp only [List.getElem_ofFn]; exact hpredTy) ?_))
        simp only [List.getElem_ofFn]; rw [hvec1 hlen]
        have huniqP : forall pats' rhs',
            RBig (Rule.mk (Term.mkApps (.sym (emb.mapSym (.defn .pred))) pats') rhs') ->
            (Term.mkApps (.sym (emb.mapSym (.defn .pred))) pats' =
              emb.mapTerm (Term.mkApps (.sym (.defn .pred)) [.var (0, .base .list), .sym (.ctor .cNil)]) /\
              rhs' = emb.mapTerm (.sym (.ctor .cNil))) \/
            (Term.mkApps (.sym (emb.mapSym (.defn .pred))) pats' =
              emb.mapTerm (Term.mkApps (.sym (.defn .pred))
                [.var (0, .base .list),
                  Term.mkApps (.sym (.ctor .cCons)) [.var (1, .base .symb), .var (2, .base .list)]]) /\
              rhs' = emb.mapTerm (.var (2, .base .list))) := fun pats' rhs' hm' => by
          match linRules_allowed_of_mem hExt (d := .pred) hm' with
          | Exists.intro rl (And.intro hrl (And.intro hl hr)) =>
            unfold LinAllowed at hrl
            cases hrl with
            | inl e => subst e; exact Or.inl (And.intro hl hr)
            | inr e => subst e; exact Or.inr (And.intro hl hr)
        cases m with
        | zero =>
          rw [bitSuffix_zero] at hev0; simp only [Nat.zero_sub, bitSuffix_zero]
          exact (appEquiv_list_nil emb (RBig := RBig) (d := .pred)
            (rhsNil := .sym (.ctor .cNil)) (rhsCons := .var (2, .base .list))
            (hExt.mem_map _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) huniqP
            (fun _ h => False.elim (List.not_mem_nil h)) hcsTy hev0).evalOnly
            (evalOnly_of_data hExt.no_ctor_rules (emb.isData_mapTerm (encodeBitsBase_isData [])))
        | succ m' =>
          match bitSuffix_succ hle with
          | Exists.intro b hb =>
            rw [hb] at hev0; simp only [Nat.add_sub_cancel]
            have hst := appEquiv_list_cons emb (RBig := RBig) (d := .pred)
              (rhsNil := .sym (.ctor .cNil)) (rhsCons := .var (2, .base .list))
              (hExt.mem_map _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
              huniqP (fun v hv => by
                rcases List.mem_cons.mp hv with rfl | hn
                . exact Or.inr (Or.inr rfl)
                . exact False.elim (List.not_mem_nil hn))
              hcsTy hev0
            have hg2 : substOfPairs
                [(emb.mapVar (0, .base .list), emb.mapTerm (encodeBitsBase (dType := linDefType) cs)),
                 (emb.mapVar (1, .base .symb),
                  emb.mapTerm (.sym (.ctor (if b then .cBit1 else .cBit0)) : Term (mkBaseSig LinDef linDefType))),
                 (emb.mapVar (2, .base .list),
                  emb.mapTerm (encodeBitsBase (dType := linDefType) (bitSuffix cs m')))]
                (emb.mapVar (2, .base .list)) =
                emb.mapTerm (encodeBitsBase (dType := linDefType) (bitSuffix cs m')) :=
              substOfPairs_mem noDup_three_vars
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
            simp only [SigLift.mapTerm, Term.subst] at hst
            simp only [SigLift.mapTerm] at hg2
            rw [hg2] at hst
            exact hst.evalOnly (evalOnly_of_data hExt.no_ctor_rules
              (emb.isData_mapTerm (encodeBitsBase_isData (bitSuffix cs m'))))
  }

/-- Full linear counting module `addEqualAndSucc linCountingModule` (Example 4.3 + Figure 3). -/
def linFullCountingModule : CountingModule := addEqualAndSucc linCountingModule

end PNP.KopS17
