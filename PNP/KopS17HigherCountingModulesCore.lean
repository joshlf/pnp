/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KopS17PowCountingModule

/-!
# Higher Counting Modules (`C_e` and Counting Towers, Kop & Simonsen 2017, Sec. 4.3)

Self-contained Lean 4 formalization of the non-deterministic first-order exponential counting
module `C_e` (Lemma 4.7, `P(n) = 2^(n + 1)`, order `1`) and the arbitrary-height counting
module tower `towerCountingModule` (Theorem 4.8, order `<= K` and
`P(n) >= exp2Tower K (a * (n + 1)) + 1`), from:
- Cynthia Kop and Jakob Grue Simonsen,
  *"Complexity Hierarchies and Higher-order Cons-free Term Rewriting"*,
  *Logical Methods in Computer Science* (LMCS), Vol. 13(3:8), 2017,
  `doi:10.23638/lmcs-13(3:8)2017`, `arXiv:1611.10334`.

## Contents

1. **Bitvector Borrow Helper (`sub1UpTo`):**
   - `sub1UpTo`, `sub1UpTo_gt`, `bitSum_sub1UpTo`, and `encodeBitsBase_inj`.
2. **Exponential First-Order Module `C_e` (`exp1CountingModule`, Lemma 4.7):**
   - `Exp1Def`, `exp1DefType`, `exp1Lift`, `exp1OwnRules`, `exp1AllRules`, `exp1AllRules_validCF`,
     `Exp1Allowed`, `exp1Own_allowed_of_mem`, semi-outermost non-deterministic pair invariants
     (`RepND`), and `exp1CountingModule`.
3. **Counting Module Tower (`towerCountingModule`, Theorem 4.8):**
   - `prodPowPreModule`, `iterPowModule`, `towerCountingModule`, `towerCountingModule_order_le`,
     `towerCountingModule_cap_ge`, and `towerCountingModule_ek_cap`.
-/

set_option autoImplicit false

namespace PNP.KopS17

open PNP.Huet80AbstractRewritingCore

/-! ## Section 1: Big-Endian Borrow Decrement Helper (`sub1UpTo`) -/

/-- Big-endian decrement across prefix indices `0 .. k`: flips the rightmost `true` bit `<= k`
from `true` to `false` and all trailing `false` bits after it up to `k` from `false` to `true`. -/
def sub1UpTo : Nat -> (Nat -> Bool) -> (Nat -> Bool)
  | 0, b => flipAt 0 b
  | k + 1, b => if b (k + 1) then flipAt (k + 1) b else flipAt (k + 1) (sub1UpTo k b)

/-- `sub1UpTo k b` leaves every index `j > k` unchanged. -/
theorem sub1UpTo_gt : forall (k j : Nat) (b : Nat -> Bool), k < j -> sub1UpTo k b j = b j
  | 0, j, b, hj => by unfold sub1UpTo flipAt; exact ite_of_false (Nat.ne_of_gt hj)
  | k + 1, j, b, hj => by
    unfold sub1UpTo; have hne : Not (j = k + 1) := Nat.ne_of_gt hj
    cases b (k + 1) with
    | true => rw [ite_of_true rfl]; unfold flipAt; exact ite_of_false hne
    | false =>
      rw [ite_of_false Bool.false_ne_true]; unfold flipAt
      rw [ite_of_false hne, sub1UpTo_gt k j b (Nat.lt_trans (Nat.lt_succ_self k) hj)]

/-- If `b (k + 1) = false` and some index `<= k + 1` is `true`, then some index `<= k` is `true`. -/
private theorem exists_le_pred {k : Nat} {b : Nat -> Bool}
    (hex : Exists fun i => i <= k + 1 /\ b i = true) (hbk : b (k + 1) = false) :
    Exists fun i => i <= k /\ b i = true :=
  match hex with
  | Exists.intro i (And.intro hi hbi) => match Nat.eq_or_lt_of_le hi with
    | Or.inl he => False.elim (by rw [he, hbk] at hbi; cases hbi)
    | Or.inr hlt => Exists.intro i (And.intro (Nat.le_of_lt_succ hlt) hbi)

/-- Decrementing a `k + 1`-bit suffix with a `true` bit at `<= k` drops `bitSum M` by `2^(M - 1 - k)`. -/
theorem bitSum_sub1UpTo : forall (M k : Nat) (b : Nat -> Bool),
    k < M -> (Exists fun i => i <= k /\ b i = true) ->
    bitSum M (sub1UpTo k b) + 2 ^ (M - 1 - k) = bitSum M b
  | M, 0, b, hk, hex => by
    have hb0 : b 0 = true := by
      match hex with | Exists.intro i (And.intro hi hbi) => have hi0 := Nat.eq_zero_of_le_zero hi; subst hi0; exact hbi
    unfold sub1UpTo; exact bitSum_flipAt_true M 0 b hk hb0
  | M, k + 1, b, hk, hex => by
    unfold sub1UpTo
    cases hbk : b (k + 1) with
    | true => rw [ite_of_true rfl]; exact bitSum_flipAt_true M (k + 1) b hk hbk
    | false =>
      rw [ite_of_false Bool.false_ne_true]
      have ih := bitSum_sub1UpTo M k b (Nat.lt_of_succ_lt hk) (exists_le_pred hex hbk)
      have hfalse : sub1UpTo k b (k + 1) = false := by rw [sub1UpTo_gt k (k + 1) b (Nat.lt_succ_self k)]; exact hbk
      have hfl := bitSum_flipAt_false M (k + 1) (sub1UpTo k b) hk hfalse
      have hpow : M - 1 - k = (M - 1 - (k + 1)) + 1 := by
        rw [<- Nat.sub_sub]
        exact (Nat.sub_add_cancel (Nat.sub_pos_of_lt (Nat.lt_of_succ_le (Nat.le_sub_one_of_lt hk)))).symm
      rw [hpow, Nat.pow_succ, Nat.mul_two, <- Nat.add_assoc] at ih; rw [hfl]; exact ih

/-- Injectivity of `encodeBitsBase` on binary lists. -/
theorem encodeBitsBase_inj {D : Type} [DecidableEq D] {dType : D -> SType BaseSort} :
    forall {l1 l2 : List Bool}, encodeBitsBase (dType := dType) l1 = encodeBitsBase (dType := dType) l2 -> l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | b1 :: t1, b2 :: t2, h => by
    unfold encodeBitsBase at h; injection h with h1 ht
    cases b1 <;> cases b2 <;> first | exact congrArg (fun xs => _ :: xs) (encodeBitsBase_inj ht) | cases h1

/-! ## Section 2: Non-Deterministic Exponential Counting Module `C_e` (Lemma 4.7) -/

/-- Defined symbols of the non-deterministic first-order module `C_e` (Lemma 4.7). -/
inductive Exp1Def : Type where
  | lin (d : LinDef) : Exp1Def
  | ifteBool | ifteList | either | bot | seed1 | seed2 | all | eqLen | bitset | checkreducts
  | zero | zo | copy | addif | pred1 | pred2 | pr1 | pr2
  deriving DecidableEq, Repr

/-- Complete finite enumeration of `Exp1Def`. -/
def Exp1Def.allDefs : List Exp1Def :=
  [ .lin .seed, .lin .pred, .lin .zero, .ifteBool, .ifteList, .either, .bot, .seed1, .seed2, .all,
    .eqLen, .bitset, .checkreducts, .zero, .zo, .copy, .addif, .pred1, .pred2, .pr1, .pr2 ]

/-- Completeness of `Exp1Def.allDefs`. -/
theorem Exp1Def.allDefs_complete (d : Exp1Def) : Membership.mem Exp1Def.allDefs d := by
  unfold Exp1Def.allDefs; cases d with | lin x => cases x <;> simp | _ => simp

/-- Type assignment for `Exp1Def` (all symbols have order `<= 1`). -/
def exp1DefType : Exp1Def -> SType BaseSort
  | .lin d => linDefType d
  | .ifteBool => SType.mkArr [.base .bool, .base .bool, .base .bool] .bool
  | .ifteList => SType.mkArr [.base .bool, .base .list, .base .list] .list
  | .either => SType.mkArr [.base .list, .base .list] .list
  | .bot => .base .list
  | .seed1 => SType.mkArr [.base .list] .list
  | .seed2 => SType.mkArr [.base .list] .list
  | .all => SType.mkArr [.base .list, .base .list, .base .list] .list
  | .eqLen => SType.mkArr [.base .list, .base .list] .bool
  | .bitset => SType.mkArr [.base .list, .base .list, .base .list] .bool
  | .checkreducts => SType.mkArr [.base .bool, .base .bool] .bool
  | .zero => SType.mkArr [.base .list, .base .list, .base .list] .bool
  | .zo => SType.mkArr [.base .list, .base .list, .base .list, .base .list] .bool
  | .copy => SType.mkArr [.base .list, .base .list, .base .list, .base .list, .base .bool] .list
  | .addif => SType.mkArr [.base .bool, .base .list, .base .list] .list
  | .pred1 => SType.mkArr [.base .list, .base .list, .base .list] .list
  | .pred2 => SType.mkArr [.base .list, .base .list, .base .list] .list
  | .pr1 => SType.mkArr [.base .list, .base .list, .base .list, .base .list] .list
  | .pr2 => SType.mkArr [.base .list, .base .list, .base .list, .base .list] .list

/-- Every symbol of `C_e` has type order `<= 1`. -/
theorem exp1DefType_order_le (d : Exp1Def) : (exp1DefType d).order <= 1 := by
  cases d with | lin x => cases x <;> decide | _ => decide

/-- Signature embedding of `C_lin` into `C_e`. -/
def exp1Lift : SigLift (mkBaseSig LinDef linDefType) (mkBaseSig Exp1Def exp1DefType) :=
  SigLift.ofDefMap Exp1Def.lin (fun _ _ h => by cases h; rfl) (fun _ => rfl)

/-- Own rewrite rules of `C_e` (Lemma 4.7), using `zero^1_lin` consistently in `copy`, `pr^1`, and `pr^2`. -/
def exp1OwnRules : List (Rule (mkBaseSig Exp1Def exp1DefType)) :=
  let S := mkBaseSig Exp1Def exp1DefType; let sym : Exp1Def -> Term S := fun d => .sym (.defn d)
  let mA := Term.mkApps; let mkV : Nat -> SType BaseSort -> Term S := fun k s => .var (k, s)
  let vCs := mkV 0 (.base .list); let vN := mkV 1 (.base .list)
  let vYss := mkV 2 (.base .list); let vZss := mkV 3 (.base .list)
  let v0B := mkV 0 (.base .bool); let vX := mkV 0 (.base .symb); let vY := mkV 2 (.base .symb)
  let cT : Term S := .sym (.ctor .cTrue); let cF : Term S := .sym (.ctor .cFalse)
  let cNil : Term S := .sym (.ctor .cNil); let cCons : Term S := .sym (.ctor .cCons)
  let lSeed : Term S -> Term S := fun cs => .app (sym (.lin .seed)) cs
  let lPred : Term S -> Term S -> Term S := fun cs n => mA (sym (.lin .pred)) [cs, n]
  let lZero : Term S -> Term S -> Term S := fun cs n => mA (sym (.lin .zero)) [cs, n]
  let bitT : Term S -> Term S -> Term S -> Term S := fun n y z => mA (sym .bitset) [n, y, z]
  let ifteB : Term S -> Term S -> Term S -> Term S := fun b y z => mA (sym .ifteBool) [b, y, z]
  let ifteL : Term S -> Term S -> Term S -> Term S := fun b y z => mA (sym .ifteList) [b, y, z]
  let eith : Term S -> Term S -> Term S := fun y z => mA (sym .either) [y, z]
  let copyT : Term S -> Term S -> Term S -> Term S -> Term S -> Term S :=
    fun cs n y z f => mA (sym .copy) [cs, n, y, z, f]
  mkIfteRules (dType := exp1DefType) .ifteBool (.base .bool) ++
  mkIfteRules (dType := exp1DefType) .ifteList (.base .list) ++
  [ Rule.mk (eith vCs vN) vCs, Rule.mk (eith vCs vN) vN, Rule.mk (sym .bot) (sym .bot),
    Rule.mk (mA (sym .seed1) [vCs]) (mA (sym .all) [vCs, lSeed vCs, sym .bot]),
    Rule.mk (mA (sym .seed2) [vCs]) (sym .bot),
    Rule.mk (mA (sym .all) [vCs, vN, vYss])
      (ifteL (lZero vCs vN) (eith vN vYss) (mA (sym .all) [vCs, lPred vCs vN, eith vN vYss])),
    Rule.mk (mA (sym .eqLen) [cNil, cNil]) cT,
    Rule.mk (mA (sym .eqLen) [cNil, mA cCons [vY, vZss]]) cF,
    Rule.mk (mA (sym .eqLen) [mA cCons [vX, vN], mA cCons [vY, vZss]]) (mA (sym .eqLen) [vN, vZss]),
    Rule.mk (mA (sym .eqLen) [mA cCons [vX, vN], cNil]) cF,
    Rule.mk (mA (sym .bitset) [vCs, vN, vYss])
      (mA (sym .checkreducts) [mA (sym .eqLen) [vCs, vN], mA (sym .eqLen) [vCs, vYss]]),
    Rule.mk (mA (sym .checkreducts) [cT, v0B]) cT, Rule.mk (mA (sym .checkreducts) [v0B, cT]) cF,
    Rule.mk (mA (sym .zero) [vCs, vN, vYss]) (mA (sym .zo) [vCs, lSeed vCs, vN, vYss]),
    Rule.mk (mA (sym .zo) [vCs, vN, vYss, vZss])
      (ifteB (bitT vN vYss vZss) cF (ifteB (lZero vCs vN) cT (mA (sym .zo) [vCs, lPred vCs vN, vYss, vZss]))),
    Rule.mk (copyT vCs vN vYss vZss cF)
      (mA (sym .addif) [bitT vN vYss vZss, vN, copyT vCs (lPred vCs vN) vYss vZss (lZero vCs vN)]),
    Rule.mk (copyT vCs vN vYss vZss cT) (sym .bot),
    Rule.mk (mA (sym .addif) [cT, vCs, vN]) (eith vCs vN), Rule.mk (mA (sym .addif) [cF, vCs, vN]) vN,
    Rule.mk (mA (sym .pred1) [vCs, vN, vYss])
      (ifteL (mA (sym .zero) [vCs, vN, vYss]) vN (mA (sym .pr1) [vCs, lSeed vCs, vN, vYss])),
    Rule.mk (mA (sym .pred2) [vCs, vN, vYss])
      (ifteL (mA (sym .zero) [vCs, vN, vYss]) vYss (mA (sym .pr2) [vCs, lSeed vCs, vN, vYss])),
    Rule.mk (mA (sym .pr1) [vCs, vN, vYss, vZss])
      (ifteL (bitT vN vYss vZss) (copyT vCs (lPred vCs vN) vYss vZss (lZero vCs vN))
        (eith vN (mA (sym .pr1) [vCs, lPred vCs vN, vYss, vZss]))),
    Rule.mk (mA (sym .pr2) [vCs, vN, vYss, vZss])
      (ifteL (bitT vN vYss vZss) (eith vN (copyT vCs (lPred vCs vN) vZss vYss (lZero vCs vN)))
        (mA (sym .pr2) [vCs, lPred vCs vN, vYss, vZss])) ]

/-- Bounds proof for indexing into the 27 rules of `exp1OwnRules`. -/
private theorem exp1Own_lt {i : Nat} (hi : i < 27 := by decide) : i < exp1OwnRules.length := hi

/-- False elimination for an impossible bounded index `n + k < k`. -/
private def idx_ge_absurd {alpha : Sort _} {n k : Nat} (h : n + k < k) : alpha :=
  False.elim ((Nat.not_lt.mpr (Nat.le_add_left k n)) h)

/-- Full rule list of `C_e` (`linRules` lifted + `exp1OwnRules`). -/
def exp1AllRules : List (Rule (mkBaseSig Exp1Def exp1DefType)) :=
  linRules.map exp1Lift.mapRule ++ exp1OwnRules

/-- Computable check that an `Exp1Def` rule head is not `.lin _`. -/
private def isNonLinHead (rl : Rule (mkBaseSig Exp1Def exp1DefType)) : Bool :=
  match rl.lhs.head with
  | .sym (.defn (.lin _)) => false
  | .sym (.defn _) => true
  | _ => false

/-- Disjointness of `exp1Lift` inside `exp1AllRules`. -/
theorem exp1Lift_extendsDisjoint (hcf : ValidConsFreeATRS (FinATRS.mk exp1AllRules).toRuleSet) :
    ExtendsDisjoint exp1Lift (FinATRS.mk linRules).toRuleSet (FinATRS.mk exp1AllRules).toRuleSet := by
  refine extendsDisjoint_append_left exp1Lift linRules exp1OwnRules
    (fun rl hrl => (hcf rl hrl).2.1) (fun rl hrl f hf heq => ?_)
  cases f with
  | ctor _ => cases hf
  | defn d =>
    have hall : exp1OwnRules.all isNonLinHead = true := by decide
    have hrlB := List.all_eq_true.mp hall rl hrl; unfold isNonLinHead at hrlB
    cases hhd : rl.lhs.head with
    | var _ => rw [hhd] at hrlB; cases hrlB
    | app _ _ => rw [hhd] at hrlB; cases hrlB
    | sym s =>
      have heq' : Term.sym s = Term.sym (exp1Lift.mapSym (BaseSym.defn d)) := by rw [<- hhd]; exact heq
      injection heq' with h1; rw [hhd, h1] at hrlB; cases hrlB

/-- Cons-free validity helper for two-pattern `Exp1Def` rules. -/
private theorem validCF_twoPats (f : Exp1Def) (p1 p2 rhs : Term (mkBaseSig Exp1Def exp1DefType))
    (ret : SType BaseSort) (vs : List (Var (mkBaseSig Exp1Def exp1DefType)))
    (hf : exp1DefType f = .arr (.base BaseSort.list) (.arr (.base BaseSort.list) ret))
    (hp1 : HasType p1 (.base BaseSort.list)) (hp2 : HasType p2 (.base BaseSort.list))
    (hpat1 : IsPattern p1) (hpat2 : IsPattern p2) (hvs : p1.vars ++ p2.vars = vs) (hnd : NoDup vs)
    (hgrhs : GoodTerm (sig := mkBaseSig Exp1Def exp1DefType) vs rhs ret) :
    let rl := Rule.mk (Term.mkApps (.sym (BaseSym.defn f)) [p1, p2]) rhs
    rl.Valid /\ rl.IsCtorRule /\ rl.IsLeftLinear /\ rl.IsConsFree := by
  let S := mkBaseSig Exp1Def exp1DefType; have hhdTy : HasType (sig := S) (.sym (BaseSym.defn f))
      (List.foldr SType.arr ret [.base BaseSort.list, .base BaseSort.list]) := by
    unfold HasType Term.typeOf?; exact congrArg some hf
  have htyL : HasType (Term.mkApps (.sym (BaseSym.defn f) : Term S) [p1, p2]) ret :=
    hasType_mkApps_of_foldr (sig := S) (h := .sym (BaseSym.defn f)) (args := [p1, p2])
      (tys := [.base BaseSort.list, .base BaseSort.list]) (ret := ret) hhdTy rfl (fun i hi => by
        match i, hi with | 0, _ => exact hp1 | 1, _ => exact hp2 | _ + 2, hi => exact idx_ge_absurd hi)
  have hvarsL : (Term.mkApps (.sym (BaseSym.defn f) : Term S) [p1, p2]).vars = vs := by
    rw [Term.vars_mkApps]; simp only [Term.vars, List.nil_append, List.map_cons, List.map_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil]; exact hvs
  refine And.intro (And.intro (Exists.intro ret (And.intro htyL hgrhs.1)) ?_)
    (And.intro (Exists.intro (BaseSym.defn f) (Exists.intro [p1, p2] (And.intro rfl (And.intro rfl ?_))))
      (And.intro (by unfold Rule.IsLeftLinear; simp only [hvarsL]; exact hnd)
        (isConsFree_of_onlyBaseCtors (Exists.intro ret hgrhs.1) hgrhs.2.2)))
  . intro v hv; simp only [hvarsL]; exact hgrhs.2.1 v hv
  . intro p hp; rcases List.mem_cons.mp hp with rfl | h2; exact hpat1
    rcases List.mem_cons.mp h2 with rfl | hn; exact hpat2; exact False.elim (List.not_mem_nil hn)

/-- Cons-free validity of `exp1AllRules`. -/
theorem exp1AllRules_validCF : ValidConsFreeATRS (FinATRS.mk exp1AllRules).toRuleSet := by
  let S := mkBaseSig Exp1Def exp1DefType
  let bL : SType BaseSort := .base .list; let bS : SType BaseSort := .base .symb; let bB : SType BaseSort := .base .bool
  let vL : Nat -> Var S := fun k => (k, bL); let vS : Nat -> Var S := fun k => (k, bS)
  let sym : Exp1Def -> Term S := fun d => .sym (.defn d)
  let gv : forall (vs : List (Var S)) (v : Var S), Membership.mem vs v -> GoodTerm (sig := S) vs (.var v) v.2 :=
    fun _ _ hv => GoodTerm.var hv
  let gSym vs (d : Exp1Def) : GoodTerm vs (sym d) (exp1DefType d) := GoodTerm.sym_defn rfl rfl
  let gB vs : GoodTerm (sig := S) vs (.sym (BaseSym.ctor .cTrue)) bB :=
    GoodTerm.sym_baseCtor (sig := S) (s := BaseSort.bool) rfl
  let gSeed vs {cs : Term S} (h : GoodTerm vs cs bL) := (gSym vs (.lin .seed)).app h
  let gPred vs {cs n} (hcs : GoodTerm vs cs bL) (hn : GoodTerm vs n bL) := ((gSym vs (.lin .pred)).app hcs).app hn
  let gZero vs {cs n} (hcs : GoodTerm vs cs bL) (hn : GoodTerm vs n bL) := ((gSym vs (.lin .zero)).app hcs).app hn
  let gIfL vs {b y z : Term S} (hb : GoodTerm vs b bB) (hy : GoodTerm vs y bL) (hz : GoodTerm vs z bL) :=
    (((gSym vs .ifteList).app hb).app hy).app hz
  let gIfB vs {b y z : Term S} (hb : GoodTerm vs b bB) (hy : GoodTerm vs y bB) (hz : GoodTerm vs z bB) :=
    (((gSym vs .ifteBool).app hb).app hy).app hz
  let gEither vs {y z : Term S} (hy : GoodTerm vs y bL) (hz : GoodTerm vs z bL) := ((gSym vs .either).app hy).app hz
  let gBitset vs {n y z : Term S} (hn : GoodTerm vs n bL) (hy : GoodTerm vs y bL) (hz : GoodTerm vs z bL) :=
    (((gSym vs .bitset).app hn).app hy).app hz
  let gCopy vs {cs n y z f : Term S} (hcs : GoodTerm vs cs bL) (hn : GoodTerm vs n bL) (hy : GoodTerm vs y bL)
      (hz : GoodTerm vs z bL) (hf : GoodTerm vs f bB) := (((((gSym vs .copy).app hcs).app hn).app hy).app hz).app hf
  have hconsTy (vx vxs : Var S) (hx : vx.2 = bS) (hxs : vxs.2 = bL) :
      HasType (Term.mkApps (.sym (BaseSym.ctor .cCons)) [.var vx, .var vxs] : Term S) bL :=
    hasType_mkApps_of_foldr (sig := S) (h := .sym (BaseSym.ctor .cCons)) (args := [.var vx, .var vxs])
      (tys := [bS, bL]) (ret := bL) (rfl : HasType (sig := S) (.sym (BaseSym.ctor .cCons)) _) rfl (fun i hi => by
        match i, hi with
        | 0, _ => exact congrArg some hx | 1, _ => exact congrArg some hxs
        | _ + 2, hi => exact idx_ge_absurd hi)
  have hconsPat (vx vxs : Var S) (hx : vx.2 = bS) (hxs : vxs.2 = bL) :
      IsPattern (Term.mkApps (.sym (BaseSym.ctor .cCons)) [.var vx, .var vxs] : Term S) :=
    IsPattern.ctor (sig := S) (.ctor .cCons) _ .list rfl (hconsTy vx vxs hx hxs) (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | h2; exact IsPattern.var vx
      rcases List.mem_cons.mp h2 with rfl | hn; exact IsPattern.var vxs; exact False.elim (List.not_mem_nil hn))
  have hnilPat : IsPattern (.sym (BaseSym.ctor .cNil) : Term S) :=
    IsPattern.ctor (sig := S) (.ctor .cNil) [] .list rfl rfl (fun _ h => False.elim (List.not_mem_nil h))
  have hm0 {a : Type} {x : a} {l : List a} : Membership.mem (x :: l) x := List.mem_cons_self ..
  have hm1 {a : Type} {x y : a} {l : List a} : Membership.mem (x :: y :: l) y := List.mem_cons_of_mem _ hm0
  have hm2 {a : Type} {x y z : a} {l : List a} : Membership.mem (x :: y :: z :: l) z := List.mem_cons_of_mem _ hm1
  have hm3 {a : Type} {x y z w : a} {l} : Membership.mem (x :: y :: z :: w :: l) w := List.mem_cons_of_mem _ hm2
  intro rl hrl
  cases List.mem_append.mp hrl with
  | inl hm =>
    match List.mem_map.mp hm with
    | Exists.intro rl0 (And.intro hrl0 e) => rw [<- e]; exact exp1Lift.validConsFree_mapRule (linRules_validCF rl0 hrl0)
  | inr hown =>
    unfold exp1OwnRules at hown
    rcases List.mem_append.mp hown with h1 | hrest
    . rcases List.mem_append.mp h1 with hib | hil
      . exact validCF_mkIfteRules (dType := exp1DefType) (f := .ifteBool) (ty := bB) rfl rl hib
      . exact validCF_mkIfteRules (dType := exp1DefType) (f := .ifteList) (ty := bL) rfl rl hil
    let vsL1 := mkVars 0 [bL]; let vsL2 := mkVars 0 [bL, bL]; let vsL3 := mkVars 0 [bL, bL, bL]
    let vsL4 := mkVars 0 [bL, bL, bL, bL]; let vsB1 := mkVars 0 [bB]; let nd1 := noDup_mkVars 0 [bL]
    let nd2 := noDup_mkVars 0 [bL, bL]; let nd3 := noDup_mkVars 0 [bL, bL, bL]
    let nd4 := noDup_mkVars 0 [bL, bL, bL, bL]; let ndB := noDup_mkVars 0 [bB]
    let cT : Term S := .sym (.ctor .cTrue); let cF : Term S := .sym (.ctor .cFalse)
    let cNil : Term S := .sym (.ctor .cNil); let cCons : Term S := .sym (.ctor .cCons)
    have hvC : forall (vx vxs : Var S), (Term.mkApps cCons [.var vx, .var vxs] : Term S).vars = [vx, vxs] :=
      fun _ _ => by simp only [cCons, Term.vars_mkApps, Term.vars, List.nil_append, List.map_cons, List.map_nil,
        List.flatten_cons, List.flatten_nil, List.append_nil]; rfl
    have hvN : (cNil : Term S).vars = [] := rfl
    let vCF {d : Exp1Def} {vs : List (Var S)} {rhs : Term S} {ret : SType BaseSort}
        (htf : exp1DefType d = (vs.map Prod.snd).foldr SType.arr ret) (hnd : NoDup vs) (hg : GoodTerm vs rhs ret) :=
      GoodTerm.toValidCF_varRule (sig := S) (f := BaseSym.defn d) rfl htf hnd hg
    let cCF {d : Exp1Def} {c : BaseCtor} {preVs postVs : List (Var S)} {rhs : Term S} {ret : SType BaseSort}
        (hcty : S.symType (BaseSym.ctor c) = .base .bool)
        (htf : exp1DefType d = (preVs.map Prod.snd ++ .base .bool :: postVs.map Prod.snd).foldr SType.arr ret)
        (hnd : NoDup (preVs ++ postVs)) (hg : GoodTerm (preVs ++ postVs) rhs ret) :=
      GoodTerm.toValidCF_ctorRule (sig := S) (f := BaseSym.defn d) (c := BaseSym.ctor c) rfl rfl hcty htf hnd hg
    let v3_0 := gv vsL3 (vL 0) hm0; let v3_1 := gv vsL3 (vL 1) hm1; let v3_2 := gv vsL3 (vL 2) hm2
    let v4_0 := gv vsL4 (vL 0) hm0; let v4_1 := gv vsL4 (vL 1) hm1
    let v4_2 := gv vsL4 (vL 2) hm2; let v4_3 := gv vsL4 (vL 3) hm3
    rcases List.mem_cons.mp hrest with rfl | hrest
    . exact vCF (d := .either) (vs := vsL2) (ret := bL) rfl nd2 (gv vsL2 (vL 0) hm0)
    rcases List.mem_cons.mp hrest with rfl | hrest
    . exact vCF (d := .either) (vs := vsL2) (ret := bL) rfl nd2 (gv vsL2 (vL 1) hm1)
    rcases List.mem_cons.mp hrest with rfl | hrest
    . exact vCF (d := .bot) (vs := []) (ret := bL) rfl NoDup.nil (gSym [] .bot)
    rcases List.mem_cons.mp hrest with rfl | hrest
    . exact vCF (d := .seed1) (vs := vsL1) (ret := bL) rfl nd1
        ((((gSym vsL1 .all).app (gv vsL1 (vL 0) hm0)).app (gSeed vsL1 (gv vsL1 (vL 0) hm0))).app (gSym vsL1 .bot))
    rcases List.mem_cons.mp hrest with rfl | hrest
    . exact vCF (d := .seed2) (vs := vsL1) (ret := bL) rfl nd1 (gSym vsL1 .bot)
    rcases List.mem_cons.mp hrest with rfl | hrest
    . exact vCF (d := .all) (vs := vsL3) (ret := bL) rfl nd3
        (gIfL vsL3 (gZero vsL3 v3_0 v3_1) (gEither vsL3 v3_1 v3_2)
          ((((gSym vsL3 .all).app v3_0).app (gPred vsL3 v3_0 v3_1)).app (gEither vsL3 v3_1 v3_2)))
    rcases List.mem_cons.mp hrest with rfl | hrest
    . exact validCF_twoPats .eqLen _ _ cT bB [] rfl rfl rfl hnilPat hnilPat rfl NoDup.nil (gB [])
    rcases List.mem_cons.mp hrest with rfl | hrest
    . let vs := [vS 2, vL 3]
      have hnd : NoDup vs := NoDup.cons (fun h => by rcases List.mem_cons.mp h with e | hn <;> first | cases e |
        exact False.elim (List.not_mem_nil hn)) (NoDup.cons (fun h => List.not_mem_nil h) NoDup.nil)
      exact validCF_twoPats .eqLen cNil (Term.mkApps cCons [.var (vS 2), .var (vL 3)]) cF bB vs rfl rfl
        (hconsTy (vS 2) (vL 3) rfl rfl) hnilPat (hconsPat (vS 2) (vL 3) rfl rfl)
        (by rw [hvN, hvC]; rfl) hnd (gB vs)
    rcases List.mem_cons.mp hrest with rfl | hrest
    . let vs := mkVars 0 [bS, bL, bS, bL]
      exact validCF_twoPats .eqLen (Term.mkApps cCons [.var (vS 0), .var (vL 1)])
        (Term.mkApps cCons [.var (vS 2), .var (vL 3)]) (((sym .eqLen).app (.var (vL 1))).app (.var (vL 3)))
        bB vs rfl (hconsTy (vS 0) (vL 1) rfl rfl) (hconsTy (vS 2) (vL 3) rfl rfl)
        (hconsPat (vS 0) (vL 1) rfl rfl) (hconsPat (vS 2) (vL 3) rfl rfl) (by rw [hvC, hvC]; rfl)
        (noDup_mkVars 0 [bS, bL, bS, bL]) (((gSym vs .eqLen).app (gv vs (vL 1) hm1)).app (gv vs (vL 3) hm3))
    rcases List.mem_cons.mp hrest with rfl | hrest
    . let vs := mkVars 0 [bS, bL]
      exact validCF_twoPats .eqLen (Term.mkApps cCons [.var (vS 0), .var (vL 1)]) cNil cF bB vs rfl
        (hconsTy (vS 0) (vL 1) rfl rfl) rfl (hconsPat (vS 0) (vL 1) rfl rfl) hnilPat
        (by rw [hvC, hvN]; rfl) (noDup_mkVars 0 [bS, bL]) (gB vs)
    rcases List.mem_cons.mp hrest with rfl | hrest
    . exact vCF (d := .bitset) (vs := vsL3) (ret := bB) rfl nd3
        (((gSym vsL3 .checkreducts).app (((gSym vsL3 .eqLen).app v3_0).app v3_1)).app
          (((gSym vsL3 .eqLen).app v3_0).app v3_2))
    rcases List.mem_cons.mp hrest with rfl | hrest
    . exact cCF (d := .checkreducts) (c := .cTrue) (preVs := []) (postVs := vsB1) (ret := bB) rfl rfl ndB (gB vsB1)
    rcases List.mem_cons.mp hrest with rfl | hrest
    . exact cCF (d := .checkreducts) (c := .cTrue) (preVs := vsB1) (postVs := []) (ret := bB) rfl rfl ndB (gB vsB1)
    rcases List.mem_cons.mp hrest with rfl | hrest
    . exact vCF (d := .zero) (vs := vsL3) (ret := bB) rfl nd3
        ((((gSym vsL3 .zo).app v3_0).app (gSeed vsL3 v3_0)).app v3_1 |>.app v3_2)
    rcases List.mem_cons.mp hrest with rfl | hrest
    . exact vCF (d := .zo) (vs := vsL4) (ret := bB) rfl nd4
        (gIfB vsL4 (gBitset vsL4 v4_1 v4_2 v4_3) (gB vsL4) (gIfB vsL4 (gZero vsL4 v4_0 v4_1) (gB vsL4)
          ((((gSym vsL4 .zo).app v4_0).app (gPred vsL4 v4_0 v4_1)).app v4_2 |>.app v4_3)))
    rcases List.mem_cons.mp hrest with rfl | hrest
    . exact cCF (d := .copy) (c := .cFalse) (preVs := vsL4) (postVs := []) (ret := bL) rfl rfl nd4
        ((((gSym vsL4 .addif).app (gBitset vsL4 v4_1 v4_2 v4_3)).app v4_1).app
          (gCopy vsL4 v4_0 (gPred vsL4 v4_0 v4_1) v4_2 v4_3 (gZero vsL4 v4_0 v4_1)))
    rcases List.mem_cons.mp hrest with rfl | hrest
    . exact cCF (d := .copy) (c := .cTrue) (preVs := vsL4) (postVs := []) (ret := bL) rfl rfl nd4 (gSym vsL4 .bot)
    rcases List.mem_cons.mp hrest with rfl | hrest
    . exact cCF (d := .addif) (c := .cTrue) (preVs := []) (postVs := vsL2) (ret := bL) rfl rfl nd2
        (gEither vsL2 (gv vsL2 (vL 0) hm0) (gv vsL2 (vL 1) hm1))
    rcases List.mem_cons.mp hrest with rfl | hrest
    . exact cCF (d := .addif) (c := .cFalse) (preVs := []) (postVs := vsL2) (ret := bL) rfl rfl nd2 (gv vsL2 (vL 1) hm1)
    rcases List.mem_cons.mp hrest with rfl | hrest
    . exact vCF (d := .pred1) (vs := vsL3) (ret := bL) rfl nd3
        (gIfL vsL3 (((gSym vsL3 .zero).app v3_0).app v3_1 |>.app v3_2) v3_1
          ((((gSym vsL3 .pr1).app v3_0).app (gSeed vsL3 v3_0)).app v3_1 |>.app v3_2))
    rcases List.mem_cons.mp hrest with rfl | hrest
    . exact vCF (d := .pred2) (vs := vsL3) (ret := bL) rfl nd3
        (gIfL vsL3 (((gSym vsL3 .zero).app v3_0).app v3_1 |>.app v3_2) v3_2
          ((((gSym vsL3 .pr2).app v3_0).app (gSeed vsL3 v3_0)).app v3_1 |>.app v3_2))
    rcases List.mem_cons.mp hrest with rfl | hrest
    . exact vCF (d := .pr1) (vs := vsL4) (ret := bL) rfl nd4
        (gIfL vsL4 (gBitset vsL4 v4_1 v4_2 v4_3)
          (gCopy vsL4 v4_0 (gPred vsL4 v4_0 v4_1) v4_2 v4_3 (gZero vsL4 v4_0 v4_1))
          (gEither vsL4 v4_1 ((((gSym vsL4 .pr1).app v4_0).app (gPred vsL4 v4_0 v4_1)).app v4_2 |>.app v4_3)))
    rcases List.mem_cons.mp hrest with rfl | hrest
    . exact vCF (d := .pr2) (vs := vsL4) (ret := bL) rfl nd4
        (gIfL vsL4 (gBitset vsL4 v4_1 v4_2 v4_3)
          (gEither vsL4 v4_1 (gCopy vsL4 v4_0 (gPred vsL4 v4_0 v4_1) v4_3 v4_2 (gZero vsL4 v4_0 v4_1)))
          ((((gSym vsL4 .pr2).app v4_0).app (gPred vsL4 v4_0 v4_1)).app v4_2 |>.app v4_3))
    exact False.elim (List.not_mem_nil hrest)

/-- Exact allowed rule(s) in `exp1OwnRules` for each `Exp1Def` head symbol. -/
def Exp1Allowed (rl : Rule (mkBaseSig Exp1Def exp1DefType)) : Exp1Def -> Prop
  | .lin _ => False
  | .ifteBool => rl = exp1OwnRules[0]'exp1Own_lt \/ rl = exp1OwnRules[1]'exp1Own_lt
  | .ifteList => rl = exp1OwnRules[2]'exp1Own_lt \/ rl = exp1OwnRules[3]'exp1Own_lt
  | .either => rl = exp1OwnRules[4]'exp1Own_lt \/ rl = exp1OwnRules[5]'exp1Own_lt
  | .bot => rl = exp1OwnRules[6]'exp1Own_lt
  | .seed1 => rl = exp1OwnRules[7]'exp1Own_lt
  | .seed2 => rl = exp1OwnRules[8]'exp1Own_lt
  | .all => rl = exp1OwnRules[9]'exp1Own_lt
  | .eqLen => rl = exp1OwnRules[10]'exp1Own_lt \/ rl = exp1OwnRules[11]'exp1Own_lt \/
      rl = exp1OwnRules[12]'exp1Own_lt \/ rl = exp1OwnRules[13]'exp1Own_lt
  | .bitset => rl = exp1OwnRules[14]'exp1Own_lt
  | .checkreducts => rl = exp1OwnRules[15]'exp1Own_lt \/ rl = exp1OwnRules[16]'exp1Own_lt
  | .zero => rl = exp1OwnRules[17]'exp1Own_lt
  | .zo => rl = exp1OwnRules[18]'exp1Own_lt
  | .copy => rl = exp1OwnRules[19]'exp1Own_lt \/ rl = exp1OwnRules[20]'exp1Own_lt
  | .addif => rl = exp1OwnRules[21]'exp1Own_lt \/ rl = exp1OwnRules[22]'exp1Own_lt
  | .pred1 => rl = exp1OwnRules[23]'exp1Own_lt
  | .pred2 => rl = exp1OwnRules[24]'exp1Own_lt
  | .pr1 => rl = exp1OwnRules[25]'exp1Own_lt
  | .pr2 => rl = exp1OwnRules[26]'exp1Own_lt

/-- Helper packaging an `Exp1Allowed` match from a rule-head equality. -/
private theorem exp1Allowed_intro {sigBig : Sig}
    {emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig}
    {d s : Exp1Def} {rl : Rule (mkBaseSig Exp1Def exp1DefType)} {lhs rhs : Term sigBig}
    (hhd : forall s : Exp1Def, rl.lhs.head = .sym (.defn s) -> d = s)
    (hs : rl.lhs.head = .sym (.defn s)) (ha : Exp1Allowed rl s)
    (hl : lhs = emb.mapTerm rl.lhs) (hr : rhs = emb.mapTerm rl.rhs) :
    Exists fun rl0 => Exp1Allowed rl0 d /\ lhs = emb.mapTerm rl0.lhs /\ rhs = emb.mapTerm rl0.rhs := by
  have he := hhd s hs; subst he; exact Exists.intro rl (And.intro ha (And.intro hl hr))

/-- Classifies any ambient `RBig` rule matching an own `Exp1Def` head symbol. -/
theorem exp1Own_allowed_of_mem {sigBig : Sig}
    {emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig} {RBig : RuleSet sigBig}
    (hExt : ExtendsDisjoint emb (FinATRS.mk exp1AllRules).toRuleSet RBig)
    {d : Exp1Def} (hnot : forall x, Not (d = .lin x))
    {pats : List (Term sigBig)} {rhs : Term sigBig}
    (hmem : RBig (Rule.mk (Term.mkApps (.sym (emb.mapSym (BaseSym.defn d))) pats) rhs)) :
    Exists fun rl => Exp1Allowed rl d /\
      Term.mkApps (.sym (emb.mapSym (BaseSym.defn d))) pats = emb.mapTerm rl.lhs /\ rhs = emb.mapTerm rl.rhs := by
  match hExt.head_inv_fin (f := BaseSym.defn d) rfl hmem with
  | Exists.intro rl (And.intro hrl (And.intro hl hr)) =>
    have hhd : forall s : Exp1Def, rl.lhs.head = Term.sym (BaseSym.defn s) -> d = s := fun s hs => by
      have h0 := congrArg Term.head hl; rw [Term.head_mkApps, emb.head_mapTerm, hs] at h0
      simp only [Term.head, SigLift.mapTerm] at h0
      injection h0 with h1; have h2 := emb.mapSym_inj _ _ h1; injection h2
    unfold exp1AllRules at hrl
    cases List.mem_append.mp hrl with
    | inl hm =>
      match List.mem_map.mp hm with
      | Exists.intro rl0 (And.intro _ e) =>
        have hhd0 : rl.lhs.head = Term.sym (BaseSym.defn (Exp1Def.lin (match rl0.lhs.head with
            | Term.sym (BaseSym.defn ld) => ld | _ => LinDef.seed))) := by
          rw [<- e]; unfold SigLift.mapRule; dsimp only; rw [SigLift.head_mapTerm]; have h0 := congrArg Term.head hl
          rw [Term.head_mkApps, emb.head_mapTerm, <- e] at h0; unfold SigLift.mapRule at h0; dsimp only at h0
          cases rl0_h : rl0.lhs.head with
          | var _ => rw [SigLift.head_mapTerm, rl0_h] at h0; cases h0
          | app a b => exact False.elim (Term.head_not_app rl0.lhs a b rl0_h)
          | sym s0 => cases s0 with
            | ctor _ =>
              rw [SigLift.head_mapTerm, rl0_h] at h0; simp only [SigLift.mapTerm] at h0
              injection h0 with h1; exact False.elim (by cases emb.mapSym_inj _ _ h1)
            | defn _ => rfl
        exact False.elim (hnot _ (hhd _ hhd0))
    | inr hown =>
      unfold exp1OwnRules mkIfteRules at hown
      rcases List.mem_cons.mp hown with rfl | hown; exact exp1Allowed_intro hhd rfl (Or.inl rfl) hl hr
      rcases List.mem_cons.mp hown with rfl | hown; exact exp1Allowed_intro hhd rfl (Or.inr rfl) hl hr
      rcases List.mem_cons.mp hown with rfl | hown; exact exp1Allowed_intro hhd rfl (Or.inl rfl) hl hr
      rcases List.mem_cons.mp hown with rfl | hown; exact exp1Allowed_intro hhd rfl (Or.inr rfl) hl hr
      rcases List.mem_cons.mp hown with rfl | hown; exact exp1Allowed_intro hhd rfl (Or.inl rfl) hl hr
      rcases List.mem_cons.mp hown with rfl | hown; exact exp1Allowed_intro hhd rfl (Or.inr rfl) hl hr
      rcases List.mem_cons.mp hown with rfl | hown; exact exp1Allowed_intro hhd rfl rfl hl hr
      rcases List.mem_cons.mp hown with rfl | hown; exact exp1Allowed_intro hhd rfl rfl hl hr
      rcases List.mem_cons.mp hown with rfl | hown; exact exp1Allowed_intro hhd rfl rfl hl hr
      rcases List.mem_cons.mp hown with rfl | hown; exact exp1Allowed_intro hhd rfl rfl hl hr
      rcases List.mem_cons.mp hown with rfl | hown; exact exp1Allowed_intro hhd rfl (Or.inl rfl) hl hr
      rcases List.mem_cons.mp hown with rfl | hown; exact exp1Allowed_intro hhd rfl (Or.inr (Or.inl rfl)) hl hr
      rcases List.mem_cons.mp hown with rfl | hown
      exact exp1Allowed_intro hhd rfl (Or.inr (Or.inr (Or.inl rfl))) hl hr
      rcases List.mem_cons.mp hown with rfl | hown
      exact exp1Allowed_intro hhd rfl (Or.inr (Or.inr (Or.inr rfl))) hl hr
      rcases List.mem_cons.mp hown with rfl | hown; exact exp1Allowed_intro hhd rfl rfl hl hr
      rcases List.mem_cons.mp hown with rfl | hown; exact exp1Allowed_intro hhd rfl (Or.inl rfl) hl hr
      rcases List.mem_cons.mp hown with rfl | hown; exact exp1Allowed_intro hhd rfl (Or.inr rfl) hl hr
      rcases List.mem_cons.mp hown with rfl | hown; exact exp1Allowed_intro hhd rfl rfl hl hr
      rcases List.mem_cons.mp hown with rfl | hown; exact exp1Allowed_intro hhd rfl rfl hl hr
      rcases List.mem_cons.mp hown with rfl | hown; exact exp1Allowed_intro hhd rfl (Or.inl rfl) hl hr
      rcases List.mem_cons.mp hown with rfl | hown; exact exp1Allowed_intro hhd rfl (Or.inr rfl) hl hr
      rcases List.mem_cons.mp hown with rfl | hown; exact exp1Allowed_intro hhd rfl (Or.inl rfl) hl hr
      rcases List.mem_cons.mp hown with rfl | hown; exact exp1Allowed_intro hhd rfl (Or.inr rfl) hl hr
      rcases List.mem_cons.mp hown with rfl | hown; exact exp1Allowed_intro hhd rfl rfl hl hr
      rcases List.mem_cons.mp hown with rfl | hown; exact exp1Allowed_intro hhd rfl rfl hl hr
      rcases List.mem_cons.mp hown with rfl | hown; exact exp1Allowed_intro hhd rfl rfl hl hr
      rcases List.mem_cons.mp hown with rfl | hown; exact exp1Allowed_intro hhd rfl rfl hl hr
      exact False.elim (List.not_mem_nil hown)

/-- Non-deterministic bitvector representation invariant for `C_e` over `(yss, zss)`. -/
def RepND {sigBig : Sig} (emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig)
    (RBig : RuleSet sigBig) (cs : List Bool) (yss zss : Term sigBig) (b : Nat -> Bool) : Prop :=
  HasType yss (.base (emb.mapSort BaseSort.list)) /\
  HasType zss (.base (emb.mapSort BaseSort.list)) /\
  (forall u : Term sigBig, IsData u ->
    (SemiOutermost RBig yss u <-> Exists fun j => j <= cs.length /\ b j = true /\
      u = emb.mapTerm (encodeBitsBase (dType := exp1DefType) (bitSuffix cs j)))) /\
  (forall u : Term sigBig, IsData u ->
    (SemiOutermost RBig zss u <-> Exists fun j => j <= cs.length /\ b j = false /\
      u = emb.mapTerm (encodeBitsBase (dType := exp1DefType) (bitSuffix cs j))))

/-- Swapping `yss` and `zss` in `RepND` negates the represented boolean predicate `b`. -/
theorem RepND.swap {sigBig : Sig} {emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig}
    {RBig : RuleSet sigBig} {cs : List Bool} {yss zss : Term sigBig} {b : Nat -> Bool}
    (h : RepND emb RBig cs yss zss b) : RepND emb RBig cs zss yss (fun j => !b j) := by
  have hneg : forall {t : Term sigBig} {f : Nat -> Bool} {v : Bool},
      (forall u, IsData u -> (SemiOutermost RBig t u <-> Exists fun j => j <= cs.length /\ f j = v /\
        u = emb.mapTerm (encodeBitsBase (dType := exp1DefType) (bitSuffix cs j)))) ->
      (forall u, IsData u -> (SemiOutermost RBig t u <-> Exists fun j => j <= cs.length /\ (!f j) = !v /\
        u = emb.mapTerm (encodeBitsBase (dType := exp1DefType) (bitSuffix cs j)))) := fun {t f v} h1 u hu => by
    rw [h1 u hu]; constructor
    . intro hex; match hex with
      | Exists.intro j (And.intro hj (And.intro hb eu)) =>
        exact Exists.intro j (And.intro hj (And.intro (by rw [hb]) eu))
    . intro hex; match hex with
      | Exists.intro j (And.intro hj (And.intro hb eu)) =>
        exact Exists.intro j (And.intro hj (And.intro (by simpa only [Bool.not_not] using congrArg Bool.not hb) eu))
  exact And.intro h.2.1 (And.intro h.1 (And.intro (hneg h.2.2.2) (hneg h.2.2.1)))

/-- `bot` has no semi-outermost reductions to any data term. -/
theorem semiOutermost_bot_false {sigBig : Sig}
    {emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig} {RBig : RuleSet sigBig}
    (hExt : ExtendsDisjoint emb (FinATRS.mk exp1AllRules).toRuleSet RBig) :
    forall (extra : List (Term sigBig)) (d : Term sigBig),
      SemiOutermost RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .bot))) extra) d -> False := by
  intro extra d hso
  generalize ht : Term.mkApps (.sym (emb.mapSym (BaseSym.defn Exp1Def.bot))) extra = t at hso
  induction hso generalizing extra with
  | refl hd => rw [<- ht] at hd; exact not_isData_of_defn (emb.isCtor_map (.defn .bot)) extra hd
  | @rule f pats rhs sArgs _ hmem _ _ g _ _ _ _ _ _ ih_cont =>
    have hpair := Term.mkApps_sym_inj ht; cases hpair.1; cases hpair.2
    match exp1Own_allowed_of_mem hExt (d := .bot) (fun _ h => nomatch h) hmem with
    | Exists.intro rl (And.intro hrl (And.intro hl hr)) =>
      unfold Exp1Allowed at hrl; have hl0 : rl.lhs = .sym (BaseSym.defn .bot) := by rw [hrl]; rfl
      have hr0 : rl.rhs = .sym (BaseSym.defn .bot) := by rw [hrl]; rfl
      rw [hl0] at hl; have hp0 := (Term.mkApps_sym_inj (as := pats) (bs := []) hl).2; subst hp0
      rw [hr0] at hr; rw [hr] at ih_cont
      simp only [SigLift.mapTerm, Term.subst, List.length_nil, List.drop_zero] at ih_cont; exact ih_cont sArgs rfl

/-- Exact semi-outermost characterization of `either s1 s2`. -/
theorem semiOutermost_either_iff {sigBig : Sig}
    {emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig} {RBig : RuleSet sigBig}
    (hExt : ExtendsDisjoint emb (FinATRS.mk exp1AllRules).toRuleSet RBig)
    {s1 s2 : Term sigBig}
    (hs1 : HasType s1 (.base (emb.mapSort BaseSort.list))) (hs2 : HasType s2 (.base (emb.mapSort BaseSort.list)))
    (extra : List (Term sigBig)) (d : Term sigBig) :
    SemiOutermost RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .either))) (s1 :: s2 :: extra)) d <->
      SemiOutermost RBig (Term.mkApps s1 extra) d \/ SemiOutermost RBig (Term.mkApps s2 extra) d := by
  let rlE0 := exp1OwnRules[4]'exp1Own_lt; let rlE1 := exp1OwnRules[5]'exp1Own_lt
  have hmE0 : RBig (emb.mapRule rlE0) := hExt.mem_map _ (List.mem_append_right _ (List.getElem_mem _))
  have hmE1 : RBig (emb.mapRule rlE1) := hExt.mem_map _ (List.mem_append_right _ (List.getElem_mem _))
  let v0B := emb.mapVar (0, SType.base BaseSort.list); let v1B := emb.mapVar (1, SType.base BaseSort.list)
  constructor
  . intro hso
    generalize ht : Term.mkApps (.sym (emb.mapSym (BaseSym.defn Exp1Def.either))) (s1 :: s2 :: extra) = t at hso
    cases hso with
    | refl hd => rw [<- ht] at hd; exact False.elim (not_isData_of_defn (emb.isCtor_map (.defn .either)) _ hd)
    | @rule f pats rhs sArgs _ hmem _ hlen g _ hvar _ _ hcont =>
      have hpair := Term.mkApps_sym_inj ht; cases hpair.1; cases hpair.2
      match exp1Own_allowed_of_mem hExt (d := .either) (fun _ h => nomatch h) hmem with
      | Exists.intro rl (And.intro hrl (And.intro hl hr)) =>
        unfold Exp1Allowed at hrl
        cases hrl with
        | inl e =>
          subst e; have hl0 : rlE0.lhs = Term.mkApps (.sym (BaseSym.defn .either))
              [Term.var (0, SType.base BaseSort.list), Term.var (1, SType.base BaseSort.list)] := rfl
          rw [hl0, emb.mapTerm_mkApps] at hl; have hp := (Term.mkApps_sym_inj hl).2; subst hp
          have hv0 := hvar 0 (Nat.zero_lt_succ 1) v0B rfl; simp only [List.getElem_cons_zero] at hv0
          have hr0 : rlE0.rhs = Term.var (0, SType.base BaseSort.list) := rfl
          rw [hr, hr0] at hcont; simp only [SigLift.mapTerm, Term.subst] at hcont
          rw [<- hv0] at hcont; exact Or.inl hcont
        | inr e =>
          subst e; have hl1 : rlE1.lhs = Term.mkApps (.sym (BaseSym.defn .either))
              [Term.var (0, SType.base BaseSort.list), Term.var (1, SType.base BaseSort.list)] := rfl
          rw [hl1, emb.mapTerm_mkApps] at hl; have hp := (Term.mkApps_sym_inj hl).2; subst hp
          have hv1 := hvar 1 (Nat.succ_lt_succ Nat.zero_lt_one) v1B rfl
          simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hv1
          have hr1 : rlE1.rhs = Term.var (1, SType.base BaseSort.list) := rfl
          rw [hr, hr1] at hcont; simp only [SigLift.mapTerm, Term.subst] at hcont
          rw [<- hv1] at hcont; exact Or.inr hcont
  . intro hor
    let tys : List (SType BaseSort) := [.base .list, .base .list]
    let g := substOfPairs (((mkVars 0 tys).map emb.mapVar).zip [s1, s2])
    have hg : TypedSubst g := typedSubst_substOfPairs (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | h2; exact hs1
      rcases List.mem_cons.mp h2 with rfl | hn; exact hs2; exact False.elim (List.not_mem_nil hn))
    have hmapG : (mkVars 0 tys).map (fun w => g (emb.mapVar w)) = [s1, s2] :=
      map_substOfPairs_zip_emb emb (noDup_mkVars 0 tys) rfl
    change [g v0B, g v1B] = [s1, s2] at hmapG; injection hmapG with hg0 h1; injection h1 with hg1 _
    have hpat : forall p, Membership.mem [Term.var v0B, Term.var v1B] p -> IsPattern p := fun p hp => by
      rcases List.mem_cons.mp hp with rfl | h2; exact IsPattern.var v0B
      rcases List.mem_cons.mp h2 with rfl | hn; exact IsPattern.var v1B; exact False.elim (List.not_mem_nil hn)
    have hvar : forall (i : Nat) (hi : i < 2) (v : Var sigBig),
        ([Term.var v0B, Term.var v1B][i]'hi = .var v) ->
        (s1 :: s2 :: extra)[i]'(Nat.lt_of_lt_of_le hi (Nat.le_add_left 2 extra.length)) = g v := fun i hi v hv => by
      match i, hi, hv with
      | 0, _, hv => injection hv with e; subst e; exact hg0.symm
      | 1, _, hv => injection hv with e; subst e; exact hg1.symm | _ + 2, hi, _ => exact idx_ge_absurd hi
    have hnv : forall (i : Nat) (hi : i < 2),
        (Not (Exists fun v => [Term.var v0B, Term.var v1B][i]'hi = .var v)) -> False := fun i hi hfn => by
      match i, hi with
      | 0, _ => exact hfn (Exists.intro v0B rfl) | 1, _ => exact hfn (Exists.intro v1B rfl)
      | _ + 2, hi => exact idx_ge_absurd hi
    have mkE : forall {rl : Rule _} {vR : Var sigBig} {t : Term sigBig}, RBig (emb.mapRule rl) ->
        emb.mapTerm rl.lhs = Term.mkApps (.sym (emb.mapSym (BaseSym.defn .either))) [.var v0B, .var v1B] ->
        emb.mapTerm rl.rhs = .var vR -> g vR = t -> SemiOutermost RBig (Term.mkApps t extra) d ->
        SemiOutermost RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .either))) (s1 :: s2 :: extra)) d :=
      fun {rl vR _} hm hl hr hgv hc => by
        have hm' : RBig (Rule.mk (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .either))) [.var v0B, .var v1B])
            (.var vR)) := by unfold SigLift.mapRule at hm; rw [hl, hr] at hm; exact hm
        exact SemiOutermost.rule hm' hpat (Nat.le_add_left 2 extra.length) g hg hvar
          (fun i hi hfn => False.elim (hnv i hi hfn)) (fun i hi hfn => False.elim (hnv i hi hfn))
          (by simp only [Term.subst, hgv, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero]
              exact hc)
    cases hor with
    | inl h1 => exact mkE hmE0 rfl rfl hg0 h1
    | inr h2 => exact mkE hmE1 rfl rfl hg1 h2

/-- Extracts pattern-ness for every LHS argument of an `exp1AllRules` rule embedded via `emb`. -/
private theorem exp1_lhs_args_isPattern {sigBig : Sig}
    (emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig)
    {rl : Rule (mkBaseSig Exp1Def exp1DefType)} (hrl : Membership.mem exp1AllRules rl)
    {f : Exp1Def} {pats : List (Term sigBig)}
    (hl : emb.mapTerm rl.lhs = Term.mkApps (.sym (emb.mapSym (BaseSym.defn f))) pats)
    {p : Term sigBig} (hp : Membership.mem pats p) : IsPattern p := by
  match (exp1AllRules_validCF rl hrl).2.1 with
  | Exists.intro s (Exists.intro ps (And.intro _ (And.intro hrlL hps))) =>
    have hl' : emb.mapTerm rl.lhs = Term.mkApps (.sym (emb.mapSym s)) (ps.map emb.mapTerm) := by
      rw [hrlL, emb.mapTerm_mkApps]; rfl
    rw [hl'] at hl; have hpats : ps.map emb.mapTerm = pats := (Term.mkApps_sym_inj hl).2; rw [<- hpats] at hp
    match List.mem_map.mp hp with | Exists.intro q (And.intro hq e) => rw [<- e]; exact emb.isPattern_mapTerm (hps q hq)

/-- One-step `eqLen` semi-outermost constructor for `([], []) -> true`. -/
private theorem eqLen_step_nn {sigBig : Sig}
    {emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig} {RBig : RuleSet sigBig}
    (hExt : ExtendsDisjoint emb (FinATRS.mk exp1AllRules).toRuleSet RBig) {u v : Term sigBig}
    (hu : SemiOutermost RBig u (.sym (emb.mapSym (BaseSym.ctor .cNil))))
    (hv : SemiOutermost RBig v (.sym (emb.mapSym (BaseSym.ctor .cNil)))) :
    SemiOutermost RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .eqLen))) [u, v])
      (emb.mapTerm (boolTermBase (dType := exp1DefType) true)) := by
  let rl00 := exp1OwnRules[10]'exp1Own_lt
  have hm00 : RBig (emb.mapRule rl00) := hExt.mem_map _ (List.mem_append_right _ (List.getElem_mem _))
  have hl0 : emb.mapTerm rl00.lhs = Term.mkApps (.sym (emb.mapSym (BaseSym.defn .eqLen)))
      [.sym (emb.mapSym (BaseSym.ctor .cNil)), .sym (emb.mapSym (BaseSym.ctor .cNil))] := rfl
  have hr0 : emb.mapTerm rl00.rhs = emb.mapTerm (boolTermBase (dType := exp1DefType) true) := rfl
  have hm' : RBig (Rule.mk (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .eqLen)))
      [.sym (emb.mapSym (BaseSym.ctor .cNil)), .sym (emb.mapSym (BaseSym.ctor .cNil))])
      (emb.mapTerm (boolTermBase (dType := exp1DefType) true))) := by
    unfold SigLift.mapRule at hm00; rw [hl0, hr0] at hm00; exact hm00
  have hnilD : IsData (.sym (emb.mapSym (BaseSym.ctor .cNil)) : Term sigBig) :=
    emb.isData_mapTerm (encodeBitsBase_isData (dType := exp1DefType) [])
  refine SemiOutermost.rule hm' (fun p hp =>
    exp1_lhs_args_isPattern emb (List.mem_append_right _ (List.getElem_mem _)) hl0 hp)
    (Nat.le_refl 2) (Subst.id sigBig) (typedSubst_id sigBig)
    (fun i hi _ hv => by
      match i, hi with | 0, _ => simp at hv | 1, _ => simp at hv | _ + 2, hi => exact idx_ge_absurd hi)
    (fun i hi _ => by
      match i, hi with | 0, _ => exact hnilD | 1, _ => exact hnilD | _ + 2, hi => exact idx_ge_absurd hi)
    (fun i hi _ => by
      match i, hi with | 0, _ => exact hu | 1, _ => exact hv | _ + 2, hi => exact idx_ge_absurd hi)
    (SemiOutermost.refl (emb.isData_mapTerm (boolTermBase_isData true)))

/-- One-step `eqLen` semi-outermost constructor for `(x :: xs, y :: ys) -> eqLen xs ys`. -/
private theorem eqLen_step_cc {sigBig : Sig}
    {emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig} {RBig : RuleSet sigBig}
    (hExt : ExtendsDisjoint emb (FinATRS.mk exp1AllRules).toRuleSet RBig)
    {u v xT xsT yT ysT d : Term sigBig}
    (hxTy : HasType xT (.base (emb.mapSort BaseSort.symb))) (hxsTy : HasType xsT (.base (emb.mapSort BaseSort.list)))
    (hyTy : HasType yT (.base (emb.mapSort BaseSort.symb))) (hysTy : HasType ysT (.base (emb.mapSort BaseSort.list)))
    (hcd1 : IsData (Term.mkApps (.sym (emb.mapSym (BaseSym.ctor .cCons))) [xT, xsT]))
    (hcd2 : IsData (Term.mkApps (.sym (emb.mapSym (BaseSym.ctor .cCons))) [yT, ysT]))
    (hu : SemiOutermost RBig u (Term.mkApps (.sym (emb.mapSym (BaseSym.ctor .cCons))) [xT, xsT]))
    (hv : SemiOutermost RBig v (Term.mkApps (.sym (emb.mapSym (BaseSym.ctor .cCons))) [yT, ysT]))
    (hcont : SemiOutermost RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .eqLen))) [xsT, ysT]) d) :
    SemiOutermost RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .eqLen))) [u, v]) d := by
  let rl11 := exp1OwnRules[12]'exp1Own_lt
  have hm11 : RBig (emb.mapRule rl11) := hExt.mem_map _ (List.mem_append_right _ (List.getElem_mem _))
  let vXB := emb.mapVar (0, SType.base BaseSort.symb); let vXsB := emb.mapVar (1, SType.base BaseSort.list)
  let vYB := emb.mapVar (2, SType.base BaseSort.symb); let vYsB := emb.mapVar (3, SType.base BaseSort.list)
  let patC1 := Term.mkApps (.sym (emb.mapSym (BaseSym.ctor .cCons))) [.var vXB, .var vXsB]
  let patC2 := Term.mkApps (.sym (emb.mapSym (BaseSym.ctor .cCons))) [.var vYB, .var vYsB]
  have hl2 : emb.mapTerm rl11.lhs = Term.mkApps (.sym (emb.mapSym (BaseSym.defn .eqLen))) [patC1, patC2] := rfl
  have hr2 : emb.mapTerm rl11.rhs = Term.mkApps (.sym (emb.mapSym (BaseSym.defn .eqLen))) [.var vXsB, .var vYsB] := rfl
  have hm' : RBig (Rule.mk (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .eqLen))) [patC1, patC2])
      (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .eqLen))) [.var vXsB, .var vYsB])) := by
    unfold SigLift.mapRule at hm11; rw [hl2, hr2] at hm11; exact hm11
  let tys : List (SType BaseSort) := [.base .symb, .base .list, .base .symb, .base .list]
  let g := substOfPairs (((mkVars 0 tys).map emb.mapVar).zip [xT, xsT, yT, ysT])
  have hg : TypedSubst g := typedSubst_substOfPairs (fun p hp => by
    rcases List.mem_cons.mp hp with rfl | h2; exact hxTy
    rcases List.mem_cons.mp h2 with rfl | h3; exact hxsTy
    rcases List.mem_cons.mp h3 with rfl | h4; exact hyTy
    rcases List.mem_cons.mp h4 with rfl | hn; exact hysTy; exact False.elim (List.not_mem_nil hn))
  have hmapG : (mkVars 0 tys).map (fun w => g (emb.mapVar w)) = [xT, xsT, yT, ysT] :=
    map_substOfPairs_zip_emb emb (noDup_mkVars 0 tys) rfl
  change [g vXB, g vXsB, g vYB, g vYsB] = [xT, xsT, yT, ysT] at hmapG
  injection hmapG with hgX h1; injection h1 with hgXs h2; injection h2 with hgY h3; injection h3 with hgYs _
  have hsub1 : patC1.subst g = Term.mkApps (.sym (emb.mapSym (BaseSym.ctor .cCons))) [xT, xsT] := by
    simp only [patC1, Term.subst_mkApps, Term.subst, List.map_cons, List.map_nil, hgX, hgXs]
  have hsub2 : patC2.subst g = Term.mkApps (.sym (emb.mapSym (BaseSym.ctor .cCons))) [yT, ysT] := by
    simp only [patC2, Term.subst_mkApps, Term.subst, List.map_cons, List.map_nil, hgY, hgYs]
  have hsubR : (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .eqLen))) [.var vXsB, .var vYsB]).subst g =
      Term.mkApps (.sym (emb.mapSym (BaseSym.defn .eqLen))) [xsT, ysT] := by
    simp only [Term.subst_mkApps, Term.subst, List.map_cons, List.map_nil, hgXs, hgYs]
  refine SemiOutermost.rule hm' (fun p hp =>
    exp1_lhs_args_isPattern emb (List.mem_append_right _ (List.getElem_mem _)) hl2 hp) (Nat.le_refl 2) g hg
    (fun i hi _ hv0 => by
      match i, hi with
      | 0, _ => simp [patC1] at hv0 | 1, _ => simp [patC2] at hv0
      | _ + 2, hi => exact idx_ge_absurd hi)
    (fun i hi _ => by
      match i, hi with
      | 0, _ => simp only [List.getElem_cons_zero]; rw [hsub1]; exact hcd1
      | 1, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; rw [hsub2]; exact hcd2
      | _ + 2, hi => exact idx_ge_absurd hi)
    (fun i hi _ => by
      match i, hi with
      | 0, _ => simp only [List.getElem_cons_zero]; rw [hsub1]; exact hu
      | 1, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; rw [hsub2]; exact hv
      | _ + 2, hi => exact idx_ge_absurd hi)
    (by simp only [List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, Term.mkApps_nil]
        rw [hsubR]; exact hcont)

/-- Inversion lemma for any semi-outermost reduction of `eqLen u v` to a data term `d`. -/
private theorem semiOutermost_eqLen_inv {sigBig : Sig}
    {emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig} {RBig : RuleSet sigBig}
    (hExt : ExtendsDisjoint emb (FinATRS.mk exp1AllRules).toRuleSet RBig)
    {u v d : Term sigBig} (hd : IsData d)
    (hso : SemiOutermost RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .eqLen))) [u, v]) d) :
    (SemiOutermost RBig u (.sym (emb.mapSym (BaseSym.ctor .cNil))) /\
       SemiOutermost RBig v (.sym (emb.mapSym (BaseSym.ctor .cNil))) /\
       d = emb.mapTerm (boolTermBase (dType := exp1DefType) true)) \/
    (Exists fun x => Exists fun xs => Exists fun y => Exists fun ys =>
       IsData (Term.mkApps (.sym (emb.mapSym (BaseSym.ctor .cCons))) [x, xs]) /\
       IsData (Term.mkApps (.sym (emb.mapSym (BaseSym.ctor .cCons))) [y, ys]) /\
       SemiOutermost RBig u (Term.mkApps (.sym (emb.mapSym (BaseSym.ctor .cCons))) [x, xs]) /\
       SemiOutermost RBig v (Term.mkApps (.sym (emb.mapSym (BaseSym.ctor .cCons))) [y, ys]) /\
       SemiOutermost RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .eqLen))) [xs, ys]) d) \/
    d = emb.mapTerm (boolTermBase (dType := exp1DefType) false) := by
  let rl00 := exp1OwnRules[10]'exp1Own_lt; let rl01 := exp1OwnRules[11]'exp1Own_lt
  let rl11 := exp1OwnRules[12]'exp1Own_lt; let rl10 := exp1OwnRules[13]'exp1Own_lt
  have hbT : IsData (emb.mapTerm (boolTermBase true)) := emb.isData_mapTerm (boolTermBase_isData true)
  have hbF : IsData (emb.mapTerm (boolTermBase false)) := emb.isData_mapTerm (boolTermBase_isData false)
  generalize ht : Term.mkApps (.sym (emb.mapSym (BaseSym.defn Exp1Def.eqLen))) [u, v] = t at hso
  cases hso with
  | refl hdt => rw [<- ht] at hdt; exact False.elim (not_isData_of_defn (emb.isCtor_map (.defn .eqLen)) _ hdt)
  | @rule f pats rhs sArgs _ hmem _ hlen g _ _ hnv hargs hcont =>
    have hpair := Term.mkApps_sym_inj ht; cases hpair.1; cases hpair.2
    match exp1Own_allowed_of_mem hExt (d := .eqLen) (fun _ h => nomatch h) hmem with
    | Exists.intro rl (And.intro hrl (And.intro hl hr)) =>
      unfold Exp1Allowed at hrl; rcases hrl with rfl | rfl | rfl | rfl
      . have hl0 : rl00.lhs = Term.mkApps (.sym (BaseSym.defn .eqLen))
            [.sym (BaseSym.ctor .cNil), .sym (BaseSym.ctor .cNil)] := rfl
        rw [hl0, emb.mapTerm_mkApps] at hl; have hp := (Term.mkApps_sym_inj hl).2; subst hp
        have h0 := hargs 0 (Nat.zero_lt_succ 1) (fun h => by cases h with | intro _ e => cases e)
        have h1 := hargs 1 (Nat.succ_lt_succ Nat.zero_lt_one) (fun h => by cases h with | intro _ e => cases e)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
        have hr0 : rl00.rhs = .sym (BaseSym.ctor .cTrue) := rfl; rw [hr, hr0] at hcont
        exact Or.inl (And.intro h0 (And.intro h1 (((evalOnly_of_data hExt.no_ctor_rules hbT).2 d hd).mp hcont)))
      . have hl1 : rl01.lhs = Term.mkApps (.sym (BaseSym.defn .eqLen)) [.sym (BaseSym.ctor .cNil), Term.mkApps
            (.sym (BaseSym.ctor .cCons)) [.var (2, .base BaseSort.symb), .var (3, .base BaseSort.list)]] := rfl
        rw [hl1, emb.mapTerm_mkApps] at hl; have hp := (Term.mkApps_sym_inj hl).2; subst hp
        have hr1 : rl01.rhs = .sym (BaseSym.ctor .cFalse) := rfl; rw [hr, hr1] at hcont; dsimp only at hcont
        exact Or.inr (Or.inr (((evalOnly_of_data hExt.no_ctor_rules hbF).2 d hd).mp hcont))
      . have hl2 : rl11.lhs = Term.mkApps (.sym (BaseSym.defn .eqLen))
            [Term.mkApps (.sym (BaseSym.ctor .cCons))
               [.var (0, SType.base BaseSort.symb), .var (1, SType.base BaseSort.list)],
             Term.mkApps (.sym (BaseSym.ctor .cCons))
               [.var (2, SType.base BaseSort.symb), .var (3, SType.base BaseSort.list)]] := rfl
        rw [hl2, emb.mapTerm_mkApps] at hl; have hp := (Term.mkApps_sym_inj hl).2; subst hp
        have h0 := hargs 0 (Nat.zero_lt_succ 1) (fun h => by cases h with | intro _ e => cases e)
        have hnd0 := hnv 0 (Nat.zero_lt_succ 1) (fun h => by cases h with | intro _ e => cases e)
        have h1 := hargs 1 (Nat.succ_lt_succ Nat.zero_lt_one) (fun h => by cases h with | intro _ e => cases e)
        have hnd1 := hnv 1 (Nat.succ_lt_succ Nat.zero_lt_one) (fun h => by cases h with | intro _ e => cases e)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 hnd0 h1 hnd1
        have hr2 : rl11.rhs = Term.mkApps (.sym (BaseSym.defn .eqLen))
            [.var (1, SType.base BaseSort.list), .var (3, SType.base BaseSort.list)] := rfl
        rw [hr, hr2] at hcont; dsimp only at hcont
        exact Or.inr (Or.inl (Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _
          (And.intro hnd0 (And.intro hnd1 (And.intro h0 (And.intro h1 hcont)))))))))
      . have hl3 : rl10.lhs = Term.mkApps (.sym (BaseSym.defn .eqLen)) [Term.mkApps (.sym (BaseSym.ctor .cCons))
            [.var (0, .base BaseSort.symb), .var (1, .base BaseSort.list)], .sym (BaseSym.ctor .cNil)] := rfl
        rw [hl3, emb.mapTerm_mkApps] at hl; have hp := (Term.mkApps_sym_inj hl).2; subst hp
        have hr3 : rl10.rhs = .sym (BaseSym.ctor .cFalse) := rfl; rw [hr, hr3] at hcont; dsimp only at hcont
        exact Or.inr (Or.inr (((evalOnly_of_data hExt.no_ctor_rules hbF).2 d hd).mp hcont))

/-- Direct `eqLen` semi-outermost `true` characterization on encoded bitlists. -/
theorem eqLen_encodeBitsBase_true {sigBig : Sig}
    {emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig} {RBig : RuleSet sigBig}
    (hExt : ExtendsDisjoint emb (FinATRS.mk exp1AllRules).toRuleSet RBig) :
    forall (l1 l2 : List Bool),
      SemiOutermost RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .eqLen)))
        [emb.mapTerm (encodeBitsBase (dType := exp1DefType) l1),
         emb.mapTerm (encodeBitsBase (dType := exp1DefType) l2)])
        (emb.mapTerm (boolTermBase (dType := exp1DefType) true)) <-> l1.length = l2.length := by
  let S := mkBaseSig Exp1Def exp1DefType
  have hbT : IsData (emb.mapTerm (boolTermBase (dType := exp1DefType) true)) :=
    emb.isData_mapTerm (boolTermBase_isData true)
  let mkD := fun l => emb.isData_mapTerm (encodeBitsBase_isData (dType := exp1DefType) l)
  let eo := fun {a b : Term sigBig} (ha : IsData a) (hb : IsData b) (h : SemiOutermost RBig a b) =>
    ((evalOnly_of_data hExt.no_ctor_rules ha).2 b hb).mp h
  have hTF_ne : emb.mapTerm (boolTermBase (dType := exp1DefType) false) =
      emb.mapTerm (boolTermBase (dType := exp1DefType) true) -> False := fun h =>
    by cases emb.mapSym_inj _ _ (Term.mkApps_sym_inj (as := []) (bs := []) h).1
  have hcons_ne_nil : forall {a b : Term sigBig},
      .sym (emb.mapSym (BaseSym.ctor .cNil)) =
        Term.mkApps (.sym (emb.mapSym (BaseSym.ctor .cCons))) [a, b] -> False := fun h =>
    by cases emb.mapSym_inj _ _ (Term.mkApps_sym_inj (as := []) (bs := [_, _]) h).1
  have hnilE : emb.mapTerm (encodeBitsBase (dType := exp1DefType) []) = .sym (emb.mapSym (BaseSym.ctor .cNil)) := rfl
  have hconsE : forall (b : Bool) (t : List Bool),
      emb.mapTerm (encodeBitsBase (dType := exp1DefType) (b :: t)) =
        Term.mkApps (.sym (emb.mapSym (BaseSym.ctor .cCons)))
          [emb.mapTerm (Term.sym (BaseSym.ctor (if b then .cBit1 else .cBit0)) : Term S),
           emb.mapTerm (encodeBitsBase (dType := exp1DefType) t)] := fun _ _ => rfl
  intro l1; induction l1 with
  | nil =>
    intro l2; constructor
    . intro hso
      cases semiOutermost_eqLen_inv hExt hbT hso with
      | inl h =>
        cases l2 with
        | nil => rfl
        | cons b2 t2 =>
          have heq := eo (mkD (b2 :: t2)) (mkD []) h.2.1; rw [hnilE, hconsE] at heq; cases hcons_ne_nil heq
      | inr hr => cases hr with
        | inl hex =>
          match hex with
          | Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _ h))) =>
            have heq := eo (mkD []) h.1 h.2.2.1; rw [hnilE] at heq; cases hcons_ne_nil heq.symm
        | inr hF => exact False.elim (hTF_ne hF.symm)
    . intro hlen; cases l2 with
      | nil => exact eqLen_step_nn hExt (SemiOutermost.refl (mkD [])) (SemiOutermost.refl (mkD []))
      | cons _ _ => cases hlen
  | cons b1 t1 ih =>
    intro l2; constructor
    . intro hso
      cases semiOutermost_eqLen_inv hExt hbT hso with
      | inl h => have heq := eo (mkD (b1 :: t1)) (mkD []) h.1; rw [hnilE, hconsE] at heq; cases hcons_ne_nil heq
      | inr hr => cases hr with
        | inl hex =>
          match hex with
          | Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _ h))) =>
            cases l2 with
            | nil => have heq := eo (mkD []) h.2.1 h.2.2.2.1; rw [hnilE] at heq; cases hcons_ne_nil heq.symm
            | cons b2 t2 =>
              have heq1 := eo (mkD (b1 :: t1)) h.1 h.2.2.1; have heq2 := eo (mkD (b2 :: t2)) h.2.1 h.2.2.2.1
              rw [hconsE] at heq1 heq2
              have hp1 := (Term.mkApps_sym_inj heq1).2; injection hp1 with _ ht1; injection ht1 with hxs _
              have hp2 := (Term.mkApps_sym_inj heq2).2; injection hp2 with _ ht2; injection ht2 with hys _
              rw [hxs, hys] at h; exact congrArg Nat.succ ((ih t2).mp h.2.2.2.2)
        | inr hF => exact False.elim (hTF_ne hF.symm)
    . intro hlen; cases l2 with
      | nil => cases hlen
      | cons b2 t2 =>
        exact eqLen_step_cc hExt (emb.hasType_mapTerm (ty := SType.base BaseSort.symb) (by cases b1 <;> rfl))
          (emb.hasType_mapTerm (encodeBitsBase_hasType t1))
          (emb.hasType_mapTerm (ty := SType.base BaseSort.symb) (by cases b2 <;> rfl))
          (emb.hasType_mapTerm (encodeBitsBase_hasType t2)) (mkD (b1 :: t1)) (mkD (b2 :: t2))
          (SemiOutermost.refl (mkD (b1 :: t1))) (SemiOutermost.refl (mkD (b2 :: t2)))
          ((ih t2).mpr (Nat.succ.inj hlen))

/-- Semi-outermost characterization of `eqLen u v ->*_so true`. -/
theorem semiOutermost_eqLen_true_iff {sigBig : Sig}
    {emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig} {RBig : RuleSet sigBig}
    (hExt : ExtendsDisjoint emb (FinATRS.mk exp1AllRules).toRuleSet RBig) {u v : Term sigBig}
    (hu : forall d, IsData d -> SemiOutermost RBig u d ->
      Exists fun l1 => d = emb.mapTerm (encodeBitsBase (dType := exp1DefType) l1))
    (hv : forall d, IsData d -> SemiOutermost RBig v d ->
      Exists fun l2 => d = emb.mapTerm (encodeBitsBase (dType := exp1DefType) l2)) :
    SemiOutermost RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .eqLen))) [u, v])
      (emb.mapTerm (boolTermBase (dType := exp1DefType) true)) <->
    Exists fun l1 => Exists fun l2 => l1.length = l2.length /\
      SemiOutermost RBig u (emb.mapTerm (encodeBitsBase (dType := exp1DefType) l1)) /\
      SemiOutermost RBig v (emb.mapTerm (encodeBitsBase (dType := exp1DefType) l2)) := by
  let S := mkBaseSig Exp1Def exp1DefType
  have hbT : IsData (emb.mapTerm (boolTermBase (dType := exp1DefType) true)) :=
    emb.isData_mapTerm (boolTermBase_isData true)
  have hTF_ne : emb.mapTerm (boolTermBase (dType := exp1DefType) false) =
      emb.mapTerm (boolTermBase (dType := exp1DefType) true) -> False :=
    fun h => by cases emb.mapSym_inj _ _ (Term.mkApps_sym_inj (as := []) (bs := []) h).1
  have hconsE : forall (b : Bool) (t : List Bool),
      emb.mapTerm (encodeBitsBase (dType := exp1DefType) (b :: t)) =
        Term.mkApps (.sym (emb.mapSym (BaseSym.ctor .cCons)))
          [emb.mapTerm (Term.sym (BaseSym.ctor (if b then .cBit1 else .cBit0)) : Term S),
           emb.mapTerm (encodeBitsBase (dType := exp1DefType) t)] := fun _ _ => rfl
  constructor
  . intro hso
    cases semiOutermost_eqLen_inv hExt hbT hso with
    | inl h => exact Exists.intro [] (Exists.intro [] (And.intro rfl (And.intro h.1 h.2.1)))
    | inr hr => cases hr with
      | inl hex =>
        match hex with
        | Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _ h))) =>
          match hu _ h.1 h.2.2.1, hv _ h.2.1 h.2.2.2.1 with
          | Exists.intro l1 hl1e, Exists.intro l2 hl2e =>
            cases l1 with
            | nil => cases emb.mapSym_inj _ _ (Term.mkApps_sym_inj (as := [_, _]) (bs := []) hl1e).1
            | cons b1 t1 =>
              cases l2 with
              | nil => cases emb.mapSym_inj _ _ (Term.mkApps_sym_inj (as := [_, _]) (bs := []) hl2e).1
              | cons b2 t2 =>
                have hl1s := hl1e; have hl2s := hl2e; rw [hconsE] at hl1s hl2s
                have hp0 := (Term.mkApps_sym_inj hl1s).2; injection hp0 with _ htl0; injection htl0 with hxs _
                have hp1 := (Term.mkApps_sym_inj hl2s).2; injection hp1 with _ htl1; injection htl1 with hys _
                have hc := h.2.2.2.2; rw [hxs, hys] at hc; rw [hl1e] at h; rw [hl2e] at h
                exact Exists.intro (b1 :: t1) (Exists.intro (b2 :: t2)
                  (And.intro (congrArg Nat.succ ((eqLen_encodeBitsBase_true hExt t1 t2).mp hc))
                    (And.intro h.2.2.1 h.2.2.2.1)))
      | inr hF => exact False.elim (hTF_ne hF.symm)
  . intro hex
    match hex with
    | Exists.intro l1 (Exists.intro l2 (And.intro hlen (And.intro hu1 hv2))) =>
      cases l1 with
      | nil => cases l2 with | nil => exact eqLen_step_nn hExt hu1 hv2 | cons _ _ => cases hlen
      | cons b1 t1 =>
        cases l2 with
        | nil => cases hlen
        | cons b2 t2 =>
        exact eqLen_step_cc hExt (emb.hasType_mapTerm (ty := SType.base BaseSort.symb) (by cases b1 <;> rfl))
          (emb.hasType_mapTerm (encodeBitsBase_hasType t1))
          (emb.hasType_mapTerm (ty := SType.base BaseSort.symb) (by cases b2 <;> rfl))
          (emb.hasType_mapTerm (encodeBitsBase_hasType t2)) (emb.isData_mapTerm (encodeBitsBase_isData (b1 :: t1)))
          (emb.isData_mapTerm (encodeBitsBase_isData (b2 :: t2)))
          hu1 hv2 ((eqLen_encodeBitsBase_true hExt t1 t2).mpr (Nat.succ.inj hlen))

/-- Semi-outermost characterization of `checkreducts p q ->*_so d`. -/
theorem semiOutermost_checkreducts_iff {sigBig : Sig}
    {emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig} {RBig : RuleSet sigBig}
    (hExt : ExtendsDisjoint emb (FinATRS.mk exp1AllRules).toRuleSet RBig) {p q d : Term sigBig}
    (hpTy : HasType p (.base (emb.mapSort BaseSort.bool))) (hqTy : HasType q (.base (emb.mapSort BaseSort.bool)))
    (hd : IsData d) :
    SemiOutermost RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .checkreducts))) [p, q]) d <->
      (SemiOutermost RBig p (emb.mapTerm (boolTermBase (dType := exp1DefType) true)) /\
        d = emb.mapTerm (boolTermBase (dType := exp1DefType) true)) \/
      (SemiOutermost RBig q (emb.mapTerm (boolTermBase (dType := exp1DefType) true)) /\
        d = emb.mapTerm (boolTermBase (dType := exp1DefType) false)) := by
  let rlT := exp1OwnRules[15]'exp1Own_lt; let rlF := exp1OwnRules[16]'exp1Own_lt
  have hmT : RBig (emb.mapRule rlT) := hExt.mem_map _ (List.mem_append_right _ (List.getElem_mem _))
  have hmF : RBig (emb.mapRule rlF) := hExt.mem_map _ (List.mem_append_right _ (List.getElem_mem _))
  let v0B := emb.mapVar (0, SType.base BaseSort.bool)
  let hcT := emb.mapTerm (boolTermBase (dType := exp1DefType) true)
  let hcF := emb.mapTerm (boolTermBase (dType := exp1DefType) false)
  have hcT_data : IsData hcT := emb.isData_mapTerm (boolTermBase_isData true)
  have hcF_data : IsData hcF := emb.isData_mapTerm (boolTermBase_isData false)
  constructor
  . intro hso
    generalize ht : Term.mkApps (.sym (emb.mapSym (BaseSym.defn Exp1Def.checkreducts))) [p, q] = t at hso
    cases hso with
    | refl hd0 => rw [<- ht] at hd0; exact False.elim (not_isData_of_defn (emb.isCtor_map (.defn .checkreducts)) _ hd0)
    | @rule f pats rhs sArgs _ hmem _ hlen g _ _ _ hargs hcont =>
      have hpair := Term.mkApps_sym_inj ht; cases hpair.1; cases hpair.2
      match exp1Own_allowed_of_mem hExt (d := .checkreducts) (fun _ h => nomatch h) hmem with
      | Exists.intro rl (And.intro hrl (And.intro hl hr)) =>
        unfold Exp1Allowed at hrl; cases hrl with
        | inl e =>
          subst e; have hlT : rlT.lhs = Term.mkApps (.sym (BaseSym.defn .checkreducts))
              [.sym (BaseSym.ctor .cTrue), .var (0, SType.base BaseSort.bool)] := rfl
          rw [hlT, emb.mapTerm_mkApps] at hl; have hp := (Term.mkApps_sym_inj hl).2; subst hp
          have h0 := hargs 0 (Nat.zero_lt_succ 1) (fun h => by cases h with | intro _ e => cases e)
          simp only [List.getElem_cons_zero] at h0
          have hrT : rlT.rhs = .sym (BaseSym.ctor .cTrue) := rfl; rw [hr, hrT] at hcont; dsimp only at hcont
          exact Or.inl (And.intro h0 (((evalOnly_of_data hExt.no_ctor_rules hcT_data).2 d hd).mp hcont))
        | inr e =>
          subst e; have hlF : rlF.lhs = Term.mkApps (.sym (BaseSym.defn .checkreducts))
              [.var (0, SType.base BaseSort.bool), .sym (BaseSym.ctor .cTrue)] := rfl
          rw [hlF, emb.mapTerm_mkApps] at hl; have hp := (Term.mkApps_sym_inj hl).2; subst hp
          have h1 := hargs 1 (Nat.succ_lt_succ Nat.zero_lt_one) (fun h => by cases h with | intro _ e => cases e)
          simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1
          have hrF : rlF.rhs = .sym (BaseSym.ctor .cFalse) := rfl; rw [hr, hrF] at hcont; dsimp only at hcont
          exact Or.inr (And.intro h1 (((evalOnly_of_data hExt.no_ctor_rules hcF_data).2 d hd).mp hcont))
  . intro hor; cases hor with
    | inl h1 =>
      have hlT : emb.mapTerm rlT.lhs = Term.mkApps (.sym (emb.mapSym (BaseSym.defn .checkreducts)))
          [hcT, .var v0B] := rfl
      have hrT : emb.mapTerm rlT.rhs = hcT := rfl; have hmT' : RBig (Rule.mk
          (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .checkreducts))) [hcT, .var v0B]) hcT) := by
        unfold SigLift.mapRule at hmT; rw [hlT, hrT] at hmT; exact hmT
      let g := substOfPairs [(v0B, q)]; have hg : TypedSubst g := typedSubst_substOfPairs (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hn; exact hqTy; exact False.elim (List.not_mem_nil hn))
      have hg0 : g v0B = q :=
        substOfPairs_mem (ps := [(v0B, q)]) (NoDup.cons (fun h => List.not_mem_nil h) NoDup.nil) (List.mem_cons_self ..)
      rw [h1.2]; refine SemiOutermost.rule hmT' (fun p hp =>
        exp1_lhs_args_isPattern emb (List.mem_append_right _ (List.getElem_mem _)) hlT hp) (Nat.le_refl 2) g hg
        (fun i hi _ hv => by
          match i, hi, hv with
          | 0, _, hv => exact False.elim (by cases hv)
          | 1, _, hv => injection hv with e; subst e; exact hg0.symm | _ + 2, hi, _ => exact idx_ge_absurd hi)
        (fun i hi hnv => by
          match i, hi with
          | 0, _ => exact hcT_data | 1, _ => exact False.elim (hnv (Exists.intro v0B rfl))
          | _ + 2, hi => exact idx_ge_absurd hi)
        (fun i hi hnv => by
          match i, hi with
          | 0, _ => exact h1.1 | 1, _ => exact False.elim (hnv (Exists.intro v0B rfl))
          | _ + 2, hi => exact idx_ge_absurd hi)
        (SemiOutermost.refl hcT_data)
    | inr h2 =>
      have hlF : emb.mapTerm rlF.lhs = Term.mkApps (.sym (emb.mapSym (BaseSym.defn .checkreducts)))
          [.var v0B, hcT] := rfl
      have hrF : emb.mapTerm rlF.rhs = hcF := rfl; have hmF' : RBig (Rule.mk
          (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .checkreducts))) [.var v0B, hcT]) hcF) := by
        unfold SigLift.mapRule at hmF; rw [hlF, hrF] at hmF; exact hmF
      let g := substOfPairs [(v0B, p)]; have hg : TypedSubst g := typedSubst_substOfPairs (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hn; exact hpTy; exact False.elim (List.not_mem_nil hn))
      have hg0 : g v0B = p :=
        substOfPairs_mem (ps := [(v0B, p)]) (NoDup.cons (fun h => List.not_mem_nil h) NoDup.nil) (List.mem_cons_self ..)
      rw [h2.2]; refine SemiOutermost.rule hmF' (fun p hp =>
        exp1_lhs_args_isPattern emb (List.mem_append_right _ (List.getElem_mem _)) hlF hp) (Nat.le_refl 2) g hg
        (fun i hi _ hv => by
          match i, hi, hv with
          | 0, _, hv => injection hv with e; subst e; exact hg0.symm
          | 1, _, hv => exact False.elim (by cases hv) | _ + 2, hi, _ => exact idx_ge_absurd hi)
        (fun i hi hnv => by
          match i, hi with
          | 0, _ => exact False.elim (hnv (Exists.intro v0B rfl)) | 1, _ => exact hcT_data
          | _ + 2, hi => exact idx_ge_absurd hi)
        (fun i hi hnv => by
          match i, hi with
          | 0, _ => exact False.elim (hnv (Exists.intro v0B rfl)) | 1, _ => exact h2.1
          | _ + 2, hi => exact idx_ge_absurd hi)
        (SemiOutermost.refl hcF_data)

/-! ### Private `C_e` Step and Simulation Helpers -/

/-- `ExtendsDisjoint` for lifting `C_lin` rules into `C_e`. -/
private theorem exp1_extLin :
    ExtendsDisjoint exp1Lift (FinATRS.mk linRules).toRuleSet (FinATRS.mk exp1AllRules).toRuleSet :=
  exp1Lift_extendsDisjoint exp1AllRules_validCF

/-- Shared bitlist-embedding equality under `exp1Lift`. -/
private theorem exp1_lift_encodeBits {sigBig : Sig}
    (emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig) (cs : List Bool) :
    (emb.comp exp1Lift).mapTerm (encodeBitsBase (dType := linDefType) cs) =
      emb.mapTerm (encodeBitsBase (dType := exp1DefType) cs) := by
  rw [<- SigLift.mapTerm_comp]; unfold exp1Lift
  exact congrArg emb.mapTerm (mapTerm_encodeBitsBase Exp1Def.lin (fun _ _ h => by cases h; rfl) (fun _ => rfl) cs)

/-- Typing helper for 2-argument embedded `Exp1Def` applications. -/
private theorem ht_emb2 {sigBig : Sig} (emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig)
    {d : Exp1Def} {t0 t1 ret : SType BaseSort} {a0 a1 : Term sigBig}
    (ht : exp1DefType d = .arr t0 (.arr t1 ret))
    (h0 : HasType a0 (emb.mapType t0)) (h1 : HasType a1 (emb.mapType t1)) :
    HasType (Term.mkApps (.sym (emb.mapSym (BaseSym.defn d))) [a0, a1]) (emb.mapType ret) :=
  hasType_emb_mkApps emb (d := d) (tys := [t0, t1]) (ret := ret) (by rw [ht]; rfl) rfl
    (fun i hi => by match i, hi with | 0, _ => exact h0 | 1, _ => exact h1 | _ + 2, hi => exact idx_ge_absurd hi)

/-- Typing helper for 3-argument embedded `Exp1Def` applications. -/
private theorem ht_emb3 {sigBig : Sig} (emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig)
    {d : Exp1Def} {t0 t1 t2 ret : SType BaseSort} {a0 a1 a2 : Term sigBig}
    (ht : exp1DefType d = .arr t0 (.arr t1 (.arr t2 ret)))
    (h0 : HasType a0 (emb.mapType t0)) (h1 : HasType a1 (emb.mapType t1)) (h2 : HasType a2 (emb.mapType t2)) :
    HasType (Term.mkApps (.sym (emb.mapSym (BaseSym.defn d))) [a0, a1, a2]) (emb.mapType ret) :=
  hasType_emb_mkApps emb (d := d) (tys := [t0, t1, t2]) (ret := ret) (by rw [ht]; rfl) rfl (fun i hi => by
    match i, hi with | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | _ + 3, hi => exact idx_ge_absurd hi)

/-- Typing helper for 4-argument embedded `Exp1Def` applications. -/
private theorem ht_emb4 {sigBig : Sig} (emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig)
    {d : Exp1Def} {t0 t1 t2 t3 ret : SType BaseSort} {a0 a1 a2 a3 : Term sigBig}
    (ht : exp1DefType d = .arr t0 (.arr t1 (.arr t2 (.arr t3 ret))))
    (h0 : HasType a0 (emb.mapType t0)) (h1 : HasType a1 (emb.mapType t1))
    (h2 : HasType a2 (emb.mapType t2)) (h3 : HasType a3 (emb.mapType t3)) :
    HasType (Term.mkApps (.sym (emb.mapSym (BaseSym.defn d))) [a0, a1, a2, a3]) (emb.mapType ret) :=
  hasType_emb_mkApps emb (d := d) (tys := [t0, t1, t2, t3]) (ret := ret) (by rw [ht]; rfl) rfl (fun i hi => by
    match i, hi with
    | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3 | _ + 4, hi => exact idx_ge_absurd hi)

/-- Typing helper for 5-argument embedded `Exp1Def` applications. -/
private theorem ht_emb5 {sigBig : Sig} (emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig)
    {d : Exp1Def} {t0 t1 t2 t3 t4 ret : SType BaseSort} {a0 a1 a2 a3 a4 : Term sigBig}
    (ht : exp1DefType d = .arr t0 (.arr t1 (.arr t2 (.arr t3 (.arr t4 ret)))))
    (h0 : HasType a0 (emb.mapType t0)) (h1 : HasType a1 (emb.mapType t1)) (h2 : HasType a2 (emb.mapType t2))
    (h3 : HasType a3 (emb.mapType t3)) (h4 : HasType a4 (emb.mapType t4)) :
    HasType (Term.mkApps (.sym (emb.mapSym (BaseSym.defn d))) [a0, a1, a2, a3, a4]) (emb.mapType ret) :=
  hasType_emb_mkApps emb (d := d) (tys := [t0, t1, t2, t3, t4]) (ret := ret) (by rw [ht]; rfl) rfl (fun i hi => by
    match i, hi with
    | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3 | 4, _ => exact h4
    | _ + 5, hi => exact idx_ge_absurd hi)

/-- Indexed typing proof for 4 `list`-sorted arguments. -/
private theorem ht_args4L {sigBig : Sig} (emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig)
    {a0 a1 a2 a3 : Term sigBig}
    (h0 : HasType a0 (.base (emb.mapSort BaseSort.list))) (h1 : HasType a1 (.base (emb.mapSort BaseSort.list)))
    (h2 : HasType a2 (.base (emb.mapSort BaseSort.list))) (h3 : HasType a3 (.base (emb.mapSort BaseSort.list))) :
    forall i (hi : i < [a0, a1, a2, a3].length),
      HasType ([a0, a1, a2, a3][i]'hi)
        (emb.mapType (([.base BaseSort.list, .base .list, .base .list, .base .list] :
          List (SType BaseSort))[i]'hi)) := fun i hi => by
  match i, hi with
  | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3 | _ + 4, hi => exact idx_ge_absurd hi

/-- Generic `AppEquiv` step for any single-rule all-variable `Exp1Def` rule. -/
private theorem exp1_mkVars_step {sigBig : Sig}
    {emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig} {RBig : RuleSet sigBig}
    (hExt : ExtendsDisjoint emb (FinATRS.mk exp1AllRules).toRuleSet RBig)
    {d : Exp1Def} (hnot : forall x, Not (d = .lin x))
    {tys : List (SType BaseSort)} (idx : Nat) (hidx : idx < exp1OwnRules.length)
    (huniq : forall rl0, Exp1Allowed rl0 d -> rl0 = exp1OwnRules[idx]'hidx)
    (hlhs : (exp1OwnRules[idx]'hidx).lhs = Term.mkApps (.sym (BaseSym.defn d)) ((mkVars 0 tys).map Term.var))
    {args : List (Term sigBig)} (hlen : args.length = tys.length)
    (htys : forall i (hi : i < tys.length),
      HasType (args[i]'(by rw [hlen]; exact hi)) (emb.mapType (tys[i]'hi)))
    {rhs' : Term sigBig}
    (hrhs : forall g : Subst sigBig, (mkVars 0 tys).map (fun w => g (emb.mapVar w)) = args ->
      (emb.mapTerm (exp1OwnRules[idx]'hidx).rhs).subst g = rhs') :
    AppEquiv RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn d))) args) rhs' := by
  let rl := exp1OwnRules[idx]'hidx
  have hst := appEquiv_of_ext_mkVars_rule emb (RBig := RBig) (f := BaseSym.defn d) rfl
    (tys := tys) (rl := rl) hlhs (hExt.mem_map _ (List.mem_append_right _ (List.getElem_mem _)))
    (exp1AllRules_validCF rl (List.mem_append_right _ (List.getElem_mem _))).1.2
    (fun pats' rhs'' hm' => by
      match exp1Own_allowed_of_mem hExt (d := d) hnot hm' with
      | Exists.intro rl0 (And.intro hrl0 (And.intro hl hr)) => rw [huniq rl0 hrl0] at hl hr; exact And.intro hl hr)
    (args := args) hlen htys
  let g := substOfPairs (((mkVars 0 tys).map emb.mapVar).zip args)
  have hmapG : (mkVars 0 tys).map (fun w => g (emb.mapVar w)) = args :=
    map_substOfPairs_zip_emb emb (noDup_mkVars 0 tys) (by rw [mkVars_length]; exact hlen)
  rw [hrhs g hmapG] at hst; exact hst

/-- Specialized `AppEquiv` step for 3-list-argument single-rule `Exp1Def` symbols. -/
private theorem exp1_step3L {sigBig : Sig}
    {emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig} {RBig : RuleSet sigBig}
    (hExt : ExtendsDisjoint emb (FinATRS.mk exp1AllRules).toRuleSet RBig)
    {d : Exp1Def} (hnot : forall x, Not (d = .lin x))
    (idx : Nat) (hidx : idx < exp1OwnRules.length)
    (huniq : forall rl0, Exp1Allowed rl0 d -> rl0 = exp1OwnRules[idx]'hidx)
    {a0 a1 a2 rhs' : Term sigBig} (h0 : HasType a0 (.base (emb.mapSort BaseSort.list)))
    (h1 : HasType a1 (.base (emb.mapSort BaseSort.list))) (h2 : HasType a2 (.base (emb.mapSort BaseSort.list)))
    (hlhs : (exp1OwnRules[idx]'hidx).lhs = Term.mkApps (.sym (BaseSym.defn d))
      [Term.var (0, SType.base BaseSort.list), Term.var (1, SType.base BaseSort.list),
       Term.var (2, SType.base BaseSort.list)])
    (hrhs : forall g : Subst sigBig, g (emb.mapVar (0, SType.base BaseSort.list)) = a0 ->
      g (emb.mapVar (1, SType.base BaseSort.list)) = a1 -> g (emb.mapVar (2, SType.base BaseSort.list)) = a2 ->
      (emb.mapTerm (exp1OwnRules[idx]'hidx).rhs).subst g = rhs') :
    AppEquiv RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn d))) [a0, a1, a2]) rhs' :=
  exp1_mkVars_step hExt hnot (tys := [.base .list, .base .list, .base .list]) idx hidx huniq hlhs
    (args := [a0, a1, a2]) rfl (fun i hi => by
      match i, hi with | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | _ + 3, hi => exact idx_ge_absurd hi)
    (fun g hmapG => by
      change [g (emb.mapVar (0, SType.base BaseSort.list)), g (emb.mapVar (1, SType.base BaseSort.list)),
        g (emb.mapVar (2, SType.base BaseSort.list))] = [a0, a1, a2] at hmapG
      injection hmapG with hg0 t1; injection t1 with hg1 t2; injection t2 with hg2 _; exact hrhs g hg0 hg1 hg2)

/-- Specialized `AppEquiv` step for 4-list-argument single-rule `Exp1Def` symbols. -/
private theorem exp1_step4L {sigBig : Sig}
    {emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig} {RBig : RuleSet sigBig}
    (hExt : ExtendsDisjoint emb (FinATRS.mk exp1AllRules).toRuleSet RBig)
    {d : Exp1Def} (hnot : forall x, Not (d = .lin x))
    (idx : Nat) (hidx : idx < exp1OwnRules.length)
    (huniq : forall rl0, Exp1Allowed rl0 d -> rl0 = exp1OwnRules[idx]'hidx)
    {a0 a1 a2 a3 rhs' : Term sigBig} (h0 : HasType a0 (.base (emb.mapSort BaseSort.list)))
    (h1 : HasType a1 (.base (emb.mapSort BaseSort.list))) (h2 : HasType a2 (.base (emb.mapSort BaseSort.list)))
    (h3 : HasType a3 (.base (emb.mapSort BaseSort.list)))
    (hlhs : (exp1OwnRules[idx]'hidx).lhs = Term.mkApps (.sym (BaseSym.defn d))
      [Term.var (0, SType.base BaseSort.list), Term.var (1, SType.base BaseSort.list),
       Term.var (2, SType.base BaseSort.list), Term.var (3, SType.base BaseSort.list)])
    (hrhs : forall g : Subst sigBig, g (emb.mapVar (0, SType.base BaseSort.list)) = a0 ->
      g (emb.mapVar (1, SType.base BaseSort.list)) = a1 -> g (emb.mapVar (2, SType.base BaseSort.list)) = a2 ->
      g (emb.mapVar (3, SType.base BaseSort.list)) = a3 -> (emb.mapTerm (exp1OwnRules[idx]'hidx).rhs).subst g = rhs') :
    AppEquiv RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn d))) [a0, a1, a2, a3]) rhs' :=
  exp1_mkVars_step hExt hnot (tys := [.base .list, .base .list, .base .list, .base .list])
    idx hidx huniq hlhs (args := [a0, a1, a2, a3]) rfl (ht_args4L emb h0 h1 h2 h3)
    (fun g hmapG => by
      change [g (emb.mapVar (0, SType.base BaseSort.list)), g (emb.mapVar (1, SType.base BaseSort.list)),
        g (emb.mapVar (2, SType.base BaseSort.list)), g (emb.mapVar (3, SType.base BaseSort.list))] =
        [a0, a1, a2, a3] at hmapG
      injection hmapG with hg0 t1; injection t1 with hg1 t2; injection t2 with hg2 t3; injection t3 with hg3 _
      exact hrhs g hg0 hg1 hg2 hg3)

/-- Specialized `AppEquiv` equivalence on data terms with empty extra argument lists. -/
private theorem appEquiv_iff_nil {sig : Sig} {R : RuleSet sig} {t s d : Term sig}
    (h : AppEquiv R t s) (hd : IsData d) : SemiOutermost R t d <-> SemiOutermost R s d := by
  simpa only [Term.mkApps_nil] using h [] d hd

/-- Unpacking `linCountingModule.Rep` across `exp1Lift`. -/
private theorem exp1_linRep {sigBig : Sig}
    {emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig} {RBig : RuleSet sigBig}
    (hExt : ExtendsDisjoint emb (FinATRS.mk exp1AllRules).toRuleSet RBig)
    {cs : List Bool} {nT : Term sigBig} {k : Nat}
    (hn : linCountingModule.Rep (emb.comp exp1Lift) RBig (hExt.comp exp1_extLin) cs [nT] k) :
    k <= cs.length /\ HasType nT (.base (emb.mapSort BaseSort.list)) /\
    EvalOnly RBig nT (emb.mapTerm (encodeBitsBase (dType := exp1DefType) (bitSuffix cs k))) := by
  have h0 : k <= cs.length /\ HasType nT (.base ((emb.comp exp1Lift).mapSort BaseSort.list)) /\
      EvalOnly RBig nT ((emb.comp exp1Lift).mapTerm
        (encodeBitsBase (dType := linDefType) (bitSuffix cs k))) :=
    And.intro hn.2.1 (And.intro hn.2.2.1 hn.2.2.2)
  rw [exp1_lift_encodeBits] at h0; exact h0

/-- Lifting `linCountingModule.rep_zero` across `exp1Lift`. -/
private theorem exp1_linZero {sigBig : Sig}
    {emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig} {RBig : RuleSet sigBig}
    (hExt : ExtendsDisjoint emb (FinATRS.mk exp1AllRules).toRuleSet RBig)
    {cs : List Bool} {nT : Term sigBig} {k : Nat}
    (hn : linCountingModule.Rep (emb.comp exp1Lift) RBig (hExt.comp exp1_extLin) cs [nT] k) :
    EvalOnly RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.lin .zero))))
      [emb.mapTerm (encodeBitsBase (dType := exp1DefType) cs), nT])
      (emb.mapTerm (boolTermBase (dType := exp1DefType) (decide (k = 0)))) := by
  have h0 : EvalOnly RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.lin .zero))))
      [(emb.comp exp1Lift).mapTerm (encodeBitsBase (dType := linDefType) cs), nT])
      ((emb.comp exp1Lift).mapTerm (boolTermBase (dType := linDefType) (decide (k = 0)))) :=
    linCountingModule.rep_zero hn
  have hbool : (emb.comp exp1Lift).mapTerm (boolTermBase (dType := linDefType) (decide (k = 0))) =
      emb.mapTerm (boolTermBase (dType := exp1DefType) (decide (k = 0))) := rfl
  rw [exp1_lift_encodeBits, hbool] at h0; exact h0

/-- Lifting `linCountingModule.rep_pred` across `exp1Lift`. -/
private theorem exp1_linPred {sigBig : Sig}
    {emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig} {RBig : RuleSet sigBig}
    (hExt : ExtendsDisjoint emb (FinATRS.mk exp1AllRules).toRuleSet RBig)
    {cs : List Bool} {nT : Term sigBig} {k : Nat}
    (hn : linCountingModule.Rep (emb.comp exp1Lift) RBig (hExt.comp exp1_extLin) cs [nT] k) :
    linCountingModule.Rep (emb.comp exp1Lift) RBig (hExt.comp exp1_extLin) cs
      [Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.lin .pred))))
        [emb.mapTerm (encodeBitsBase (dType := exp1DefType) cs), nT]] (k - 1) := by
  have h0 : linCountingModule.Rep (emb.comp exp1Lift) RBig (hExt.comp exp1_extLin) cs
      [Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.lin .pred))))
        [(emb.comp exp1Lift).mapTerm (encodeBitsBase (dType := linDefType) cs), nT]] (k - 1) :=
    linCountingModule.rep_pred hn
  rw [exp1_lift_encodeBits] at h0; exact h0

/-- Lifting `linCountingModule.rep_seed` across `exp1Lift`. -/
private theorem exp1_linSeed {sigBig : Sig}
    (emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig) (RBig : RuleSet sigBig)
    (hExt : ExtendsDisjoint emb (FinATRS.mk exp1AllRules).toRuleSet RBig) (cs : List Bool) :
    linCountingModule.Rep (emb.comp exp1Lift) RBig (hExt.comp exp1_extLin) cs
      [.app (.sym (emb.mapSym (BaseSym.defn (.lin .seed))))
        (emb.mapTerm (encodeBitsBase (dType := exp1DefType) cs))] cs.length := by
  have h0 : linCountingModule.Rep (emb.comp exp1Lift) RBig (hExt.comp exp1_extLin) cs
      [.app (.sym (emb.mapSym (BaseSym.defn (.lin .seed))))
        ((emb.comp exp1Lift).mapTerm (encodeBitsBase (dType := linDefType) cs))] cs.length :=
    linCountingModule.rep_seed (emb.comp exp1Lift) RBig (hExt.comp exp1_extLin) cs
  rw [exp1_lift_encodeBits] at h0; exact h0

/-- Uniqueness of matching `Exp1Allowed` for any 2-rule `Exp1Def` symbol. -/
private theorem exp1_twoRule_uniq {sigBig : Sig}
    {emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig} {RBig : RuleSet sigBig}
    (hExt : ExtendsDisjoint emb (FinATRS.mk exp1AllRules).toRuleSet RBig)
    {d : Exp1Def} (hnot : forall x, Not (d = .lin x))
    (i1 i2 : Nat) (h1 : i1 < exp1OwnRules.length) (h2 : i2 < exp1OwnRules.length)
    (hdisj : forall rl, Exp1Allowed rl d -> rl = exp1OwnRules[i1]'h1 \/ rl = exp1OwnRules[i2]'h2) :
    forall pats' rhs', RBig (Rule.mk (Term.mkApps (.sym (emb.mapSym (BaseSym.defn d))) pats') rhs') ->
      (Term.mkApps (.sym (emb.mapSym (BaseSym.defn d))) pats' = emb.mapTerm (exp1OwnRules[i1]'h1).lhs /\
        rhs' = emb.mapTerm (exp1OwnRules[i1]'h1).rhs) \/
      (Term.mkApps (.sym (emb.mapSym (BaseSym.defn d))) pats' = emb.mapTerm (exp1OwnRules[i2]'h2).lhs /\
        rhs' = emb.mapTerm (exp1OwnRules[i2]'h2).rhs) := by
  intro pats' rhs' hm'
  match exp1Own_allowed_of_mem hExt (d := d) hnot hm' with
  | Exists.intro rl (And.intro hrl (And.intro hl hr)) =>
  cases hdisj rl hrl with
  | inl e => subst e; exact Or.inl (And.intro hl hr)
  | inr e => subst e; exact Or.inr (And.intro hl hr)

/-- Conditional `AppEquiv` for `ifteBool` and `ifteList`. -/
private theorem exp1_ifte {sigBig : Sig}
    {emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig} {RBig : RuleSet sigBig}
    (hExt : ExtendsDisjoint emb (FinATRS.mk exp1AllRules).toRuleSet RBig)
    {f : Exp1Def} {ty : SType BaseSort} (hif : f = .ifteBool \/ f = .ifteList)
    (hmap : exp1DefType f = .arr (.base BaseSort.bool) (.arr ty (.arr ty ty)))
    {cond y z : Term sigBig} {bv : Bool}
    (hy : HasType y (emb.mapType ty)) (hz : HasType z (emb.mapType ty))
    (hb : EvalOnly RBig cond (emb.mapTerm (boolTermBase (dType := exp1DefType) bv))) :
    AppEquiv RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn f))) [cond, y, z]) (if bv then y else z) := by
  let extM := fun {i : Nat} (hi : i < exp1OwnRules.length) =>
    hExt.mem_map _ (List.mem_append_right _ (List.getElem_mem hi))
  rcases hif with rfl | rfl
  . have hty : ty = .base .bool := by
      have h0 : exp1DefType .ifteBool =
          .arr (.base .bool) (.arr (.base .bool) (.arr (.base .bool) (.base .bool))) := rfl
      rw [h0] at hmap; injection hmap with _ h1; injection h1 with h2 _; exact h2.symm
    subst hty
    exact appEquiv_ifte (dType := exp1DefType) (emb := emb) (RBig := RBig) (f := .ifteBool) (ty := .base .bool)
      (extM (i := 0) exp1Own_lt) (extM (i := 1) exp1Own_lt) (fun pats' rhs' hm' => by
        cases exp1_twoRule_uniq hExt (d := .ifteBool) (fun _ h => nomatch h) 0 1
          exp1Own_lt exp1Own_lt (fun _ h => h) pats' rhs' hm' with
        | inl h =>
          have hl0 : (exp1OwnRules[0]'exp1Own_lt).lhs = Term.mkApps (.sym (BaseSym.defn .ifteBool))
              [.sym (BaseSym.ctor .cTrue), .var (0, .base BaseSort.bool), .var (1, .base BaseSort.bool)] := rfl
          rw [hl0, SigLift.mapTerm_mkApps] at h
          exact Or.inl (And.intro (by simpa only [SigLift.mapTerm, SigLift.mapVar, List.map_cons, List.map_nil]
            using (Term.mkApps_sym_inj h.1).2) h.2)
        | inr h =>
          have hl1 : (exp1OwnRules[1]'exp1Own_lt).lhs = Term.mkApps (.sym (BaseSym.defn .ifteBool))
              [.sym (BaseSym.ctor .cFalse), .var (0, .base BaseSort.bool), .var (1, .base BaseSort.bool)] := rfl
          rw [hl1, SigLift.mapTerm_mkApps] at h
          exact Or.inr (And.intro (by simpa only [SigLift.mapTerm, SigLift.mapVar, List.map_cons, List.map_nil]
            using (Term.mkApps_sym_inj h.1).2) h.2))
      hy hz hb
  . have hty : ty = .base .list := by
      have h0 : exp1DefType .ifteList =
          .arr (.base .bool) (.arr (.base .list) (.arr (.base .list) (.base .list))) := rfl
      rw [h0] at hmap; injection hmap with _ h1; injection h1 with h2 _; exact h2.symm
    subst hty
    exact appEquiv_ifte (dType := exp1DefType) (emb := emb) (RBig := RBig) (f := .ifteList) (ty := .base .list)
      (extM (i := 2) exp1Own_lt) (extM (i := 3) exp1Own_lt) (fun pats' rhs' hm' => by
        cases exp1_twoRule_uniq hExt (d := .ifteList) (fun _ h => nomatch h) 2 3
          exp1Own_lt exp1Own_lt (fun _ h => h) pats' rhs' hm' with
        | inl h =>
          have hl2 : (exp1OwnRules[2]'exp1Own_lt).lhs = Term.mkApps (.sym (BaseSym.defn .ifteList))
              [.sym (BaseSym.ctor .cTrue), .var (0, .base BaseSort.list), .var (1, .base BaseSort.list)] := rfl
          rw [hl2, SigLift.mapTerm_mkApps] at h
          exact Or.inl (And.intro (by simpa only [SigLift.mapTerm, SigLift.mapVar, List.map_cons, List.map_nil]
            using (Term.mkApps_sym_inj h.1).2) h.2)
        | inr h =>
          have hl3 : (exp1OwnRules[3]'exp1Own_lt).lhs = Term.mkApps (.sym (BaseSym.defn .ifteList))
              [.sym (BaseSym.ctor .cFalse), .var (0, .base BaseSort.list), .var (1, .base BaseSort.list)] := rfl
          rw [hl3, SigLift.mapTerm_mkApps] at h
          exact Or.inr (And.intro (by simpa only [SigLift.mapTerm, SigLift.mapVar, List.map_cons, List.map_nil]
            using (Term.mkApps_sym_inj h.1).2) h.2))
      hy hz hb

/-- Extends a prefix bit-match witness from `j <= k` to `j <= k + 1` when `g (k + 1) != target`. -/
private theorem range_lift_ne {sigBig : Sig} (emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig)
    {cs : List Bool} {k : Nat} {g : Nat -> Bool} {target : Bool} {u : Term sigBig}
    (hne : g (k + 1) != target) :
    (Exists fun j => j <= k /\ g j = target /\
       u = emb.mapTerm (encodeBitsBase (dType := exp1DefType) (bitSuffix cs j))) <->
    (Exists fun j => j <= k + 1 /\ g j = target /\
       u = emb.mapTerm (encodeBitsBase (dType := exp1DefType) (bitSuffix cs j))) := by
  constructor
  . intro hex
    match hex with | Exists.intro j (And.intro hj hr) => exact Exists.intro j (And.intro (Nat.le_succ_of_le hj) hr)
  . intro hex
    match hex with
    | Exists.intro j (And.intro hj (And.intro hgj e)) =>
    cases Nat.eq_or_lt_of_le hj with
    | inl he => subst he; rw [hgj] at hne; cases target <;> cases hne
    | inr hlt => exact Exists.intro j (And.intro (Nat.le_of_lt_succ hlt) (And.intro hgj e))

/-- Joins the `(k + 1)`-st witness with a `<= k` range when `g (k + 1) = target`. -/
private theorem range_cons_eq {sigBig : Sig} (emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig)
    {cs : List Bool} {k : Nat} {g : Nat -> Bool} {target : Bool} {u : Term sigBig}
    (heq : g (k + 1) = target) :
    (u = emb.mapTerm (encodeBitsBase (dType := exp1DefType) (bitSuffix cs (k + 1))) \/
     Exists fun j => j <= k /\ g j = target /\
       u = emb.mapTerm (encodeBitsBase (dType := exp1DefType) (bitSuffix cs j))) <->
    (Exists fun j => j <= k + 1 /\ g j = target /\
       u = emb.mapTerm (encodeBitsBase (dType := exp1DefType) (bitSuffix cs j))) := by
  constructor
  . intro hor; cases hor with
    | inl e => exact Exists.intro (k + 1) (And.intro (Nat.le_refl _) (And.intro heq e))
    | inr hex =>
      match hex with | Exists.intro j (And.intro hj hr) => exact Exists.intro j (And.intro (Nat.le_succ_of_le hj) hr)
  . intro hex
    match hex with
    | Exists.intro j (And.intro hj (And.intro hgj e)) =>
    cases Nat.eq_or_lt_of_le hj with
    | inl he => subst he; exact Or.inl e
    | inr hlt => exact Or.inr (Exists.intro j (And.intro (Nat.le_of_lt_succ hlt) (And.intro hgj e)))

/-- Rewrites bit-match predicates across `<= k` under `flipAt (k + 1)`. -/
private theorem range_flip_congr {sigBig : Sig} (emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig)
    {cs : List Bool} {k : Nat} {f : Nat -> Bool} {target : Bool} {u : Term sigBig} :
    (Exists fun j => j <= k /\ f j = target /\
       u = emb.mapTerm (encodeBitsBase (dType := exp1DefType) (bitSuffix cs j))) <->
    (Exists fun j => j <= k /\ flipAt (k + 1) f j = target /\
       u = emb.mapTerm (encodeBitsBase (dType := exp1DefType) (bitSuffix cs j))) := by
  have hfl : forall j, j <= k -> flipAt (k + 1) f j = f j := fun j hj => by
    unfold flipAt; exact ite_of_false (Nat.ne_of_lt (Nat.lt_succ_of_le hj))
  constructor
  . intro hex; match hex with
    | Exists.intro j (And.intro hj (And.intro hfj e)) =>
      exact Exists.intro j (And.intro hj (And.intro (by rw [hfl j hj]; exact hfj) e))
  . intro hex; match hex with
    | Exists.intro j (And.intro hj (And.intro hfj e)) =>
      exact Exists.intro j (And.intro hj (And.intro (by rw [hfl j hj] at hfj; exact hfj) e))

/-- Shared length-equality characterization helper for one side (`yss` or `zss`) of `bitset`. -/
private theorem bitset_side_iff {sigBig : Sig}
    {emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig} {RBig : RuleSet sigBig}
    (hExt : ExtendsDisjoint emb (FinATRS.mk exp1AllRules).toRuleSet RBig)
    {cs : List Bool} {nT xss : Term sigBig} {k : Nat}
    (hn : linCountingModule.Rep (emb.comp exp1Lift) RBig (hExt.comp exp1_extLin) cs [nT] k)
    {b : Nat -> Bool} {target : Bool}
    (hxss : forall u : Term sigBig, IsData u ->
      (SemiOutermost RBig xss u <-> Exists fun j => j <= cs.length /\ b j = target /\
        u = emb.mapTerm (encodeBitsBase (dType := exp1DefType) (bitSuffix cs j)))) :
    SemiOutermost RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .eqLen))) [nT, xss])
      (emb.mapTerm (boolTermBase (dType := exp1DefType) true)) <-> b k = target := by
  have hnu := exp1_linRep hExt hn; have hiff := semiOutermost_eqLen_true_iff hExt (u := nT) (v := xss)
    (fun d hd hs => Exists.intro (bitSuffix cs k) ((hnu.2.2.2 d hd).mp hs))
    (fun d hd hs => by
      match (hxss d hd).mp hs with
      | Exists.intro j (And.intro _ (And.intro _ e)) => exact Exists.intro (bitSuffix cs j) e)
  rw [hiff]; constructor
  . intro hex
    match hex with
    | Exists.intro l1 (Exists.intro l2 (And.intro hlen (And.intro hsn hsx))) =>
      have heq1 := encodeBitsBase_inj (emb.mapTerm_inj ((hnu.2.2.2 _
        (emb.isData_mapTerm (encodeBitsBase_isData l1))).mp hsn))
      match (hxss _ (emb.isData_mapTerm (encodeBitsBase_isData l2))).mp hsx with
      | Exists.intro j (And.intro hj (And.intro hbj heq2')) =>
        have heq2 := encodeBitsBase_inj (emb.mapTerm_inj heq2')
        have hkj : k = j := by rw [heq1, heq2, bitSuffix_len hnu.1, bitSuffix_len hj] at hlen; exact hlen
        rw [hkj]; exact hbj
  . intro hbk
    refine Exists.intro (bitSuffix cs k) (Exists.intro (bitSuffix cs k) (And.intro rfl (And.intro ?_ ?_)))
    . exact (hnu.2.2.2 _ (emb.isData_mapTerm (encodeBitsBase_isData _))).mpr rfl
    . exact (hxss _ (emb.isData_mapTerm (encodeBitsBase_isData _))).mpr
        (Exists.intro k (And.intro hnu.1 (And.intro hbk rfl)))

/-- `bitset n yss zss` deterministically evaluates to `b k`. -/
private theorem exp1_bitset_eval {sigBig : Sig}
    {emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig} {RBig : RuleSet sigBig}
    (hExt : ExtendsDisjoint emb (FinATRS.mk exp1AllRules).toRuleSet RBig)
    {cs : List Bool} {nT yss zss : Term sigBig} {k : Nat} {b : Nat -> Bool}
    (hn : linCountingModule.Rep (emb.comp exp1Lift) RBig (hExt.comp exp1_extLin) cs [nT] k)
    (hnd : RepND emb RBig cs yss zss b) :
    EvalOnly RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .bitset))) [nT, yss, zss])
      (emb.mapTerm (boolTermBase (dType := exp1DefType) (b k))) := by
  have hnu := exp1_linRep hExt hn; have hstep := exp1_step3L hExt (d := .bitset) (fun _ h => nomatch h) 14
    exp1Own_lt (fun _ h => h) hnu.2.1 hnd.1 hnd.2.1 rfl
    (fun g hg0 hg1 hg2 => by
      let v : Nat -> Term (mkBaseSig Exp1Def exp1DefType) := fun k => .var (k, .base .list)
      have hr : (exp1OwnRules[14]'exp1Own_lt).rhs = Term.mkApps (.sym (BaseSym.defn .checkreducts))
          [Term.mkApps (.sym (BaseSym.defn .eqLen)) [v 0, v 1],
           Term.mkApps (.sym (BaseSym.defn .eqLen)) [v 0, v 2]] := rfl
      rw [hr]; simp only [v, subst_mapTerm_mkApps, List.map_cons, List.map_nil,
        SigLift.mapTerm, Term.subst, hg0, hg1, hg2]; rfl)
  have hpTy := ht_emb2 emb (d := .eqLen) rfl hnu.2.1 hnd.1; have hqTy := ht_emb2 emb (d := .eqLen) rfl hnu.2.1 hnd.2.1
  have hy := bitset_side_iff hExt hn hnd.2.2.1; have hz := bitset_side_iff hExt hn hnd.2.2.2
  refine hstep.evalOnly (And.intro (emb.isData_mapTerm (boolTermBase_isData (b k))) (fun u hu => ?_))
  rw [semiOutermost_checkreducts_iff hExt hpTy hqTy hu, hy, hz]
  cases hbk : b k with
  | true =>
    constructor
    . intro hor; cases hor with | inl h => exact h.2 | inr h => cases h.1
    . intro e; subst e; exact Or.inl (And.intro rfl rfl)
  | false =>
    constructor
    . intro hor; cases hor with | inl h => cases h.1 | inr h => exact h.2
    . intro e; subst e; exact Or.inr (And.intro rfl rfl)

/-- Semi-outermost reducts of `all cs n xss` are `{cs_j | j <= k} union reducts(xss)`. -/
private theorem exp1_all_reducts {sigBig : Sig}
    {emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig} {RBig : RuleSet sigBig}
    (hExt : ExtendsDisjoint emb (FinATRS.mk exp1AllRules).toRuleSet RBig)
    (cs : List Bool) : forall (k : Nat) (nT xss : Term sigBig),
    linCountingModule.Rep (emb.comp exp1Lift) RBig (hExt.comp exp1_extLin) cs [nT] k ->
    HasType xss (.base (emb.mapSort BaseSort.list)) -> forall d, IsData d ->
      (SemiOutermost RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .all)))
        [emb.mapTerm (encodeBitsBase (dType := exp1DefType) cs), nT, xss]) d <->
        (Exists fun j => j <= k /\
          d = emb.mapTerm (encodeBitsBase (dType := exp1DefType) (bitSuffix cs j))) \/
        SemiOutermost RBig xss d) := by
  let csT := emb.mapTerm (encodeBitsBase (dType := exp1DefType) cs)
  have hcsTy : HasType csT (.base (emb.mapSort BaseSort.list)) := emb.hasType_mapTerm (encodeBitsBase_hasType cs)
  have hstep_all : forall {k : Nat} {nT xss : Term sigBig},
      linCountingModule.Rep (emb.comp exp1Lift) RBig (hExt.comp exp1_extLin) cs [nT] k ->
      HasType xss (.base (emb.mapSort BaseSort.list)) ->
      AppEquiv RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .all))) [csT, nT, xss])
        (if decide (k = 0) then Term.mkApps (.sym (emb.mapSym (BaseSym.defn .either))) [nT, xss]
         else Term.mkApps (.sym (emb.mapSym (BaseSym.defn .all)))
           [csT, Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.lin .pred)))) [csT, nT],
            Term.mkApps (.sym (emb.mapSym (BaseSym.defn .either))) [nT, xss]]) := fun {k nT xss} hn hxss => by
    have hnu := exp1_linRep hExt hn; have hpredTy := (exp1_linRep hExt (exp1_linPred hExt hn)).2.1
    have heithTy := ht_emb2 emb (d := .either) rfl hnu.2.1 hxss
    have hallTy := ht_emb3 emb (d := .all) rfl hcsTy hpredTy heithTy
    have hst := exp1_step3L hExt (d := .all) (fun _ h => nomatch h) 9 exp1Own_lt (fun _ h => h) hcsTy hnu.2.1 hxss rfl
      (fun g hg0 hg1 hg2 => by
        let v : Nat -> Term (mkBaseSig Exp1Def exp1DefType) := fun k => .var (k, .base .list)
        have hr : (exp1OwnRules[9]'exp1Own_lt).rhs = Term.mkApps (.sym (BaseSym.defn .ifteList))
            [Term.mkApps (.sym (BaseSym.defn (.lin .zero))) [v 0, v 1],
             Term.mkApps (.sym (BaseSym.defn .either)) [v 1, v 2],
             Term.mkApps (.sym (BaseSym.defn .all)) [v 0, Term.mkApps (.sym (BaseSym.defn (.lin .pred))) [v 0, v 1],
               Term.mkApps (.sym (BaseSym.defn .either)) [v 1, v 2]]] := rfl
        rw [hr]; simp only [v, subst_mapTerm_mkApps, List.map_cons, List.map_nil,
          SigLift.mapTerm, Term.subst, hg0, hg1, hg2]; rfl)
    exact hst.trans (exp1_ifte hExt (Or.inr rfl) rfl heithTy hallTy (exp1_linZero hExt hn))
  intro k; induction k with
  | zero =>
    intro nT xss hn hxss d hd; have hnu := exp1_linRep hExt hn
    have hae := hstep_all hn hxss; simp only [decide_true, ite_true] at hae
    rw [appEquiv_iff_nil hae hd, semiOutermost_either_iff hExt hnu.2.1 hxss [] d, Term.mkApps_nil, hnu.2.2.2 d hd]
    constructor
    . intro hor; cases hor with
      | inl e => exact Or.inl (Exists.intro 0 (And.intro (Nat.le_refl 0) e)) | inr hx => exact Or.inr hx
    . intro hor; cases hor with
      | inl hex =>
        match hex with | Exists.intro j (And.intro hj e) => rw [Nat.eq_zero_of_le_zero hj] at e; exact Or.inl e
      | inr hx => exact Or.inr hx
  | succ k' ih =>
    intro nT xss hn hxss d hd; have hnu := exp1_linRep hExt hn; have hae := hstep_all hn hxss
    have hdecF : decide (k' + 1 = 0) = false := by simp
    rw [hdecF, ite_of_false Bool.false_ne_true] at hae
    have hpred := exp1_linPred hExt hn; have heithTy := ht_emb2 emb (d := .either) rfl hnu.2.1 hxss
    rw [appEquiv_iff_nil hae hd, ih _ _ hpred heithTy d hd,
      semiOutermost_either_iff hExt hnu.2.1 hxss [] d, Term.mkApps_nil, hnu.2.2.2 d hd]
    constructor
    . intro hor; cases hor with
      | inl hex =>
        match hex with
        | Exists.intro j (And.intro hj ej) => exact Or.inl (Exists.intro j (And.intro (Nat.le_succ_of_le hj) ej))
      | inr hor' => cases hor' with
        | inl e => exact Or.inl (Exists.intro (k' + 1) (And.intro (Nat.le_refl _) e)) | inr hx => exact Or.inr hx
    . intro hor; cases hor with
      | inl hex =>
        match hex with
        | Exists.intro j (And.intro hj ej) =>
          cases Nat.eq_or_lt_of_le hj with
          | inl he => subst he; exact Or.inr (Or.inl ej)
          | inr hlt => exact Or.inl (Exists.intro j (And.intro (Nat.le_of_lt_succ hlt) ej))
      | inr hx => exact Or.inr (Or.inr hx)

/-- `zo cs n yss zss` deterministically evaluates to `allFalseUpTo k b`. -/
private theorem exp1_zo_eval {sigBig : Sig}
    {emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig} {RBig : RuleSet sigBig}
    (hExt : ExtendsDisjoint emb (FinATRS.mk exp1AllRules).toRuleSet RBig)
    (cs : List Bool) : forall (k : Nat) (nT yss zss : Term sigBig) (b : Nat -> Bool),
    linCountingModule.Rep (emb.comp exp1Lift) RBig (hExt.comp exp1_extLin) cs [nT] k ->
    RepND emb RBig cs yss zss b ->
    EvalOnly RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .zo)))
      [emb.mapTerm (encodeBitsBase (dType := exp1DefType) cs), nT, yss, zss])
      (emb.mapTerm (boolTermBase (dType := exp1DefType) (allFalseUpTo k b))) := by
  let csT := emb.mapTerm (encodeBitsBase (dType := exp1DefType) cs)
  have hcsTy : HasType csT (.base (emb.mapSort BaseSort.list)) := emb.hasType_mapTerm (encodeBitsBase_hasType cs)
  have hT_ty : HasType (emb.mapTerm (boolTermBase (dType := exp1DefType) true)) (.base (emb.mapSort BaseSort.bool)) :=
    emb.hasType_mapTerm (t := .sym (BaseSym.ctor .cTrue)) (ty := SType.base BaseSort.bool) rfl
  have hF_ty : HasType (emb.mapTerm (boolTermBase (dType := exp1DefType) false)) (.base (emb.mapSort BaseSort.bool)) :=
    emb.hasType_mapTerm (t := .sym (BaseSym.ctor .cFalse)) (ty := SType.base BaseSort.bool) rfl
  have hstep_zo : forall {k : Nat} {nT yss zss : Term sigBig} {b : Nat -> Bool},
      linCountingModule.Rep (emb.comp exp1Lift) RBig (hExt.comp exp1_extLin) cs [nT] k ->
      RepND emb RBig cs yss zss b ->
      AppEquiv RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .zo))) [csT, nT, yss, zss])
        (if b k then emb.mapTerm (boolTermBase (dType := exp1DefType) false)
         else if decide (k = 0) then emb.mapTerm (boolTermBase (dType := exp1DefType) true)
         else Term.mkApps (.sym (emb.mapSym (BaseSym.defn .zo)))
           [csT, Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.lin .pred)))) [csT, nT], yss, zss]) :=
    fun {k nT yss zss b} hn hnd => by
      have hnu := exp1_linRep hExt hn; have hpredTy := (exp1_linRep hExt (exp1_linPred hExt hn)).2.1
      have hzoRecTy := ht_emb4 emb (d := .zo) rfl hcsTy hpredTy hnd.1 hnd.2.1
      have hinnerTy := ht_emb3 emb (d := .ifteBool) rfl (ht_emb2 emb (d := .lin .zero) rfl hcsTy hnu.2.1)
        hT_ty hzoRecTy
      have hst := exp1_step4L hExt (d := .zo) (fun _ h => nomatch h) 18
        exp1Own_lt (fun _ h => h) hcsTy hnu.2.1 hnd.1 hnd.2.1 rfl
        (fun g hg0 hg1 hg2 hg3 => by
          let v : Nat -> Term (mkBaseSig Exp1Def exp1DefType) := fun k => .var (k, .base .list)
          have hr : (exp1OwnRules[18]'exp1Own_lt).rhs = Term.mkApps (.sym (BaseSym.defn .ifteBool))
              [Term.mkApps (.sym (BaseSym.defn .bitset)) [v 1, v 2, v 3], .sym (BaseSym.ctor .cFalse),
               Term.mkApps (.sym (BaseSym.defn .ifteBool))
                 [Term.mkApps (.sym (BaseSym.defn (.lin .zero))) [v 0, v 1], .sym (BaseSym.ctor .cTrue),
                  Term.mkApps (.sym (BaseSym.defn .zo))
                    [v 0, Term.mkApps (.sym (BaseSym.defn (.lin .pred))) [v 0, v 1], v 2, v 3]]] := rfl
          rw [hr]; simp only [v, subst_mapTerm_mkApps, List.map_cons, List.map_nil,
            SigLift.mapTerm, Term.subst, hg0, hg1, hg2, hg3]; rfl)
      have hae := hst.trans (exp1_ifte hExt (Or.inl rfl) rfl hF_ty hinnerTy (exp1_bitset_eval hExt hn hnd))
      cases hbk : b k with
      | true => rw [ite_of_true hbk] at hae; rw [ite_of_true rfl]; exact hae
      | false =>
        rw [ite_of_false (by simp [hbk])] at hae; rw [ite_of_false Bool.false_ne_true]
        exact hae.trans (exp1_ifte hExt (Or.inl rfl) rfl hT_ty hzoRecTy (exp1_linZero hExt hn))
  let eoB := fun flag : Bool => evalOnly_of_data hExt.no_ctor_rules (emb.isData_mapTerm (boolTermBase_isData flag))
  intro k; induction k with
  | zero =>
    intro nT yss zss b hn hnd; have hae := hstep_zo hn hnd; simp only [decide_true, ite_true] at hae
    cases hbk : b 0 with
    | true =>
      rw [ite_of_true hbk] at hae; have haf : allFalseUpTo 0 b = false := by unfold allFalseUpTo; simp [hbk]
      rw [haf]; exact hae.evalOnly (eoB false)
    | false =>
      rw [ite_of_false (by simp [hbk])] at hae; have haf : allFalseUpTo 0 b = true := by unfold allFalseUpTo; simp [hbk]
      rw [haf]; exact hae.evalOnly (eoB true)
  | succ k' ih =>
    intro nT yss zss b hn hnd; have hae := hstep_zo hn hnd; have hdecF : decide (k' + 1 = 0) = false := by simp
    rw [hdecF, ite_of_false Bool.false_ne_true] at hae
    cases hbk : b (k' + 1) with
    | true =>
      rw [ite_of_true hbk] at hae; have haf : allFalseUpTo (k' + 1) b = false := by unfold allFalseUpTo; simp [hbk]
      rw [haf]; exact hae.evalOnly (eoB false)
    | false =>
      rw [ite_of_false (by simp [hbk])] at hae; have haf : allFalseUpTo (k' + 1) b = allFalseUpTo k' b := by
        rw [show allFalseUpTo (k' + 1) b = (allFalseUpTo k' b && !b (k' + 1)) from rfl,
          hbk, Bool.not_false, Bool.and_true]
      rw [haf]; exact hae.evalOnly (ih _ yss zss b (exp1_linPred hExt hn) hnd)

/-- Conditional `AppEquiv` for `addif cond nT xss`. -/
private theorem exp1_addif_equiv {sigBig : Sig}
    {emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig} {RBig : RuleSet sigBig}
    (hExt : ExtendsDisjoint emb (FinATRS.mk exp1AllRules).toRuleSet RBig)
    {cond nT xss : Term sigBig} {bv : Bool}
    (hnTy : HasType nT (.base (emb.mapSort BaseSort.list))) (hxTy : HasType xss (.base (emb.mapSort BaseSort.list)))
    (hc : EvalOnly RBig cond (emb.mapTerm (boolTermBase (dType := exp1DefType) bv))) :
    AppEquiv RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .addif))) [cond, nT, xss])
      (if bv then Term.mkApps (.sym (emb.mapSym (BaseSym.defn .either))) [nT, xss] else xss) := by
  let rlT := exp1OwnRules[21]'exp1Own_lt; let rlF := exp1OwnRules[22]'exp1Own_lt
  let postTys : List (SType BaseSort) := [.base .list, .base .list]
  let g := substOfPairs (((mkVars 0 postTys).map emb.mapVar).zip [nT, xss])
  have hmapG : (mkVars 0 postTys).map (fun w => g (emb.mapVar w)) = [nT, xss] :=
    map_substOfPairs_zip_emb emb (noDup_mkVars 0 postTys) rfl
  change [g (emb.mapVar (0, SType.base BaseSort.list)), g (emb.mapVar (1, SType.base BaseSort.list))] =
    [nT, xss] at hmapG
  injection hmapG with hg0 h1; injection h1 with hg1 _; dsimp only [g] at hg0 hg1
  have hpost : forall i (hi : i < [nT, xss].length), HasType ([nT, xss][i]'hi) (emb.mapType (postTys[i]'hi)) :=
    fun i hi => by match i, hi with | 0, _ => exact hnTy | 1, _ => exact hxTy | _ + 2, hi => exact idx_ge_absurd hi
  have huniq := exp1_twoRule_uniq hExt (d := .addif) (fun _ h => nomatch h) 21 22 exp1Own_lt exp1Own_lt (fun _ h => h)
  let extOwn := fun {i : Nat} (hi : i < exp1OwnRules.length) =>
    hExt.mem_map _ (List.mem_append_right _ (List.getElem_mem hi))
  let vCFOwn := fun {i : Nat} (hi : i < exp1OwnRules.length) =>
    (exp1AllRules_validCF (exp1OwnRules[i]'hi) (List.mem_append_right _ (List.getElem_mem hi))).1.2
  cases bv with
  | true =>
    have hst := appEquiv_of_ext_bool_rule emb (RBig := RBig) (f := .addif) (bv := true) (preTys := [])
      (postTys := postTys) (rlM := rlT) (rlO := rlF) rfl rfl (extOwn exp1Own_lt) (vCFOwn exp1Own_lt) huniq
      (preArgs := []) (postArgs := [nT, xss]) (bTerm := cond) rfl rfl
      (fun _ hi => False.elim (Nat.not_lt_zero _ hi)) hpost hc
    have hr : rlT.rhs = Term.mkApps (.sym (BaseSym.defn .either))
        [.var (0, SType.base BaseSort.list), .var (1, SType.base BaseSort.list)] := rfl
    rw [hr, subst_mapTerm_mkApps] at hst; rw [ite_of_true rfl]
    simpa only [List.nil_append, List.map_cons, List.map_nil, SigLift.mapTerm, Term.subst, hg0, hg1] using hst
  | false =>
    have hst := appEquiv_of_ext_bool_rule emb (RBig := RBig) (f := .addif) (bv := false) (preTys := [])
      (postTys := postTys) (rlM := rlF) (rlO := rlT) rfl rfl (extOwn exp1Own_lt) (vCFOwn exp1Own_lt)
      (fun pats' rhs' hm' => (huniq pats' rhs' hm').symm) (preArgs := []) (postArgs := [nT, xss]) (bTerm := cond)
      rfl rfl (fun _ hi => False.elim (Nat.not_lt_zero _ hi)) hpost hc
    have hr : rlF.rhs = .var (1, SType.base BaseSort.list) := rfl; rw [hr] at hst; rw [ite_of_false Bool.false_ne_true]
    simpa only [List.nil_append, SigLift.mapTerm, Term.subst, hg1] using hst

/-- When the flag reduces to `true`, `copy` reduces to `bot` and has no data reducts. -/
private theorem exp1_copy_true_false {sigBig : Sig}
    {emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig} {RBig : RuleSet sigBig}
    (hExt : ExtendsDisjoint emb (FinATRS.mk exp1AllRules).toRuleSet RBig) {csT nT a1 a2 flag d : Term sigBig}
    (hcsTy : HasType csT (.base (emb.mapSort BaseSort.list))) (hnTy : HasType nT (.base (emb.mapSort BaseSort.list)))
    (ha1Ty : HasType a1 (.base (emb.mapSort BaseSort.list))) (ha2Ty : HasType a2 (.base (emb.mapSort BaseSort.list)))
    (hf : EvalOnly RBig flag (emb.mapTerm (boolTermBase (dType := exp1DefType) true))) (hd : IsData d) :
    SemiOutermost RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .copy))) [csT, nT, a1, a2, flag]) d -> False := by
  intro hso; let rlCF := exp1OwnRules[19]'exp1Own_lt; let rlCT := exp1OwnRules[20]'exp1Own_lt
  let preTys : List (SType BaseSort) := [.base .list, .base .list, .base .list, .base .list]
  have huniq := exp1_twoRule_uniq hExt (d := .copy) (fun _ h => nomatch h) 19 20 exp1Own_lt exp1Own_lt (fun _ h => h)
  have hst := appEquiv_of_ext_bool_rule emb (RBig := RBig) (f := .copy) (bv := true) (preTys := preTys)
    (postTys := []) (rlM := rlCT) (rlO := rlCF) rfl rfl (hExt.mem_map _ (List.mem_append_right _ (List.getElem_mem _)))
    (exp1AllRules_validCF rlCT (List.mem_append_right _ (List.getElem_mem _))).1.2
    (fun pats' rhs' hm' => (huniq pats' rhs' hm').symm) (preArgs := [csT, nT, a1, a2]) (postArgs := [])
    (bTerm := flag) rfl rfl (ht_args4L emb hcsTy hnTy ha1Ty ha2Ty) (fun _ hi => False.elim (Nat.not_lt_zero _ hi)) hf
  exact semiOutermost_bot_false hExt [] d ((appEquiv_iff_nil hst hd).mp hso)

/-- Semi-outermost reducts of `copy cs n a1 a2 false` are `{cs_j | j <= k /\ ba j = true}`. -/
private theorem exp1_copy_false_reducts {sigBig : Sig}
    {emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig} {RBig : RuleSet sigBig}
    (hExt : ExtendsDisjoint emb (FinATRS.mk exp1AllRules).toRuleSet RBig)
    (cs : List Bool) : forall (k : Nat) (nT a1 a2 flag : Term sigBig) (ba : Nat -> Bool),
    linCountingModule.Rep (emb.comp exp1Lift) RBig (hExt.comp exp1_extLin) cs [nT] k ->
    RepND emb RBig cs a1 a2 ba ->
    EvalOnly RBig flag (emb.mapTerm (boolTermBase (dType := exp1DefType) false)) -> forall d, IsData d ->
      (SemiOutermost RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .copy)))
        [emb.mapTerm (encodeBitsBase (dType := exp1DefType) cs), nT, a1, a2, flag]) d <->
        Exists fun j => j <= k /\ ba j = true /\
          d = emb.mapTerm (encodeBitsBase (dType := exp1DefType) (bitSuffix cs j))) := by
  let csT := emb.mapTerm (encodeBitsBase (dType := exp1DefType) cs)
  have hcsTy : HasType csT (.base (emb.mapSort BaseSort.list)) := emb.hasType_mapTerm (encodeBitsBase_hasType cs)
  have hstep_copy : forall {k : Nat} {nT a1 a2 flag : Term sigBig} {ba : Nat -> Bool},
      linCountingModule.Rep (emb.comp exp1Lift) RBig (hExt.comp exp1_extLin) cs [nT] k ->
      RepND emb RBig cs a1 a2 ba -> EvalOnly RBig flag (emb.mapTerm (boolTermBase (dType := exp1DefType) false)) ->
      let predT := Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.lin .pred)))) [csT, nT]
      let zeroT := Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.lin .zero)))) [csT, nT]
      let copyRec := Term.mkApps (.sym (emb.mapSym (BaseSym.defn .copy))) [csT, predT, a1, a2, zeroT]
      AppEquiv RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .copy))) [csT, nT, a1, a2, flag])
        (if ba k then Term.mkApps (.sym (emb.mapSym (BaseSym.defn .either))) [nT, copyRec] else copyRec) :=
    fun {k nT a1 a2 flag ba} hn hnd hf => by
      have hnu := exp1_linRep hExt hn; have hpredTy := (exp1_linRep hExt (exp1_linPred hExt hn)).2.1
      have hcopyRecTy := ht_emb5 emb (d := .copy) rfl hcsTy hpredTy hnd.1 hnd.2.1
        (ht_emb2 emb (d := .lin .zero) rfl hcsTy hnu.2.1)
      let rlCF := exp1OwnRules[19]'exp1Own_lt; let rlCT := exp1OwnRules[20]'exp1Own_lt
      let preTys : List (SType BaseSort) := [.base .list, .base .list, .base .list, .base .list]
      have hst := appEquiv_of_ext_bool_rule emb (RBig := RBig) (f := .copy) (bv := false)
        (preTys := preTys) (postTys := []) (rlM := rlCF) (rlO := rlCT) rfl rfl
        (hExt.mem_map _ (List.mem_append_right _ (List.getElem_mem _)))
        (exp1AllRules_validCF rlCF (List.mem_append_right _ (List.getElem_mem _))).1.2
        (exp1_twoRule_uniq hExt (d := .copy) (fun _ h => nomatch h) 19 20 exp1Own_lt exp1Own_lt (fun _ h => h))
        (preArgs := [csT, nT, a1, a2]) (postArgs := []) (bTerm := flag) rfl rfl
        (ht_args4L emb hcsTy hnu.2.1 hnd.1 hnd.2.1) (fun _ hi => False.elim (Nat.not_lt_zero _ hi)) hf
      simp only [List.append_nil] at hst
      let g := substOfPairs (((mkVars 0 preTys).map emb.mapVar).zip [csT, nT, a1, a2])
      have hmapG : (mkVars 0 preTys).map (fun w => g (emb.mapVar w)) = [csT, nT, a1, a2] :=
        map_substOfPairs_zip_emb emb (noDup_mkVars 0 preTys) rfl
      change [g (emb.mapVar (0, SType.base BaseSort.list)), g (emb.mapVar (1, SType.base BaseSort.list)),
        g (emb.mapVar (2, SType.base BaseSort.list)), g (emb.mapVar (3, SType.base BaseSort.list))] =
        [csT, nT, a1, a2] at hmapG
      injection hmapG with hg0 h1; injection h1 with hg1 h2; injection h2 with hg2 h3; injection h3 with hg3 _
      have hrhsEq : (emb.mapTerm rlCF.rhs).subst g = Term.mkApps (.sym (emb.mapSym (BaseSym.defn .addif)))
          [Term.mkApps (.sym (emb.mapSym (BaseSym.defn .bitset))) [nT, a1, a2], nT,
           Term.mkApps (.sym (emb.mapSym (BaseSym.defn .copy))) [csT,
             Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.lin .pred)))) [csT, nT], a1, a2,
             Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.lin .zero)))) [csT, nT]]] := by
        let v : Nat -> Term (mkBaseSig Exp1Def exp1DefType) := fun k => .var (k, .base .list)
        have hr : rlCF.rhs = Term.mkApps (.sym (BaseSym.defn .addif))
            [Term.mkApps (.sym (BaseSym.defn .bitset)) [v 1, v 2, v 3], v 1,
             Term.mkApps (.sym (BaseSym.defn .copy)) [v 0, Term.mkApps (.sym (BaseSym.defn (.lin .pred))) [v 0, v 1],
               v 2, v 3, Term.mkApps (.sym (BaseSym.defn (.lin .zero))) [v 0, v 1]]] := rfl
        rw [hr]; simp only [v, subst_mapTerm_mkApps, List.map_cons, List.map_nil,
          SigLift.mapTerm, Term.subst, hg0, hg1, hg2, hg3]
      rw [hrhsEq] at hst; exact hst.trans (exp1_addif_equiv hExt hnu.2.1 hcopyRecTy (exp1_bitset_eval hExt hn hnd))
  intro k; induction k with
  | zero =>
    intro nT a1 a2 flag ba hn hnd hf d hd; have hnu := exp1_linRep hExt hn
    have hpredTy := (exp1_linRep hExt (exp1_linPred hExt hn)).2.1
    have hzero_lin := exp1_linZero hExt hn; simp only [decide_true] at hzero_lin
    have hae := hstep_copy hn hnd hf; rw [appEquiv_iff_nil hae hd]
    cases hbk : ba 0 with
    | true =>
      have hcopyRecTy := ht_emb5 emb (d := .copy) rfl hcsTy hpredTy hnd.1 hnd.2.1
        (ht_emb2 emb (d := .lin .zero) rfl hcsTy hnu.2.1)
      rw [ite_of_true rfl, semiOutermost_either_iff hExt hnu.2.1 hcopyRecTy [] d, Term.mkApps_nil]; constructor
      . intro hor; cases hor with
        | inl hn0 => exact Exists.intro 0 (And.intro (Nat.le_refl 0) (And.intro hbk ((hnu.2.2.2 d hd).mp hn0)))
        | inr hc => exact False.elim (exp1_copy_true_false hExt hcsTy hpredTy hnd.1 hnd.2.1 hzero_lin hd hc)
      . intro hex
        match hex with
        | Exists.intro j (And.intro hj (And.intro _ e)) =>
          have hj0 := Nat.eq_zero_of_le_zero hj; subst hj0; exact Or.inl ((hnu.2.2.2 d hd).mpr e)
    | false =>
      rw [ite_of_false Bool.false_ne_true]; constructor
      . intro hc; exact False.elim (exp1_copy_true_false hExt hcsTy hpredTy hnd.1 hnd.2.1 hzero_lin hd hc)
      . intro hex
        match hex with
        | Exists.intro j (And.intro hj (And.intro hbj _)) =>
          have hj0 := Nat.eq_zero_of_le_zero hj; subst hj0; rw [hbk] at hbj; cases hbj
  | succ k' ih =>
    intro nT a1 a2 flag ba hn hnd hf d hd; have hnu := exp1_linRep hExt hn; have hpred := exp1_linPred hExt hn
    have hpredTy := (exp1_linRep hExt hpred).2.1; have hzero_lin := exp1_linZero hExt hn
    have hdecF : decide (k' + 1 = 0) = false := by simp
    rw [hdecF] at hzero_lin; have hae := hstep_copy hn hnd hf; rw [appEquiv_iff_nil hae hd]
    have hcopyRecTy := ht_emb5 emb (d := .copy) rfl hcsTy hpredTy hnd.1 hnd.2.1
      (ht_emb2 emb (d := .lin .zero) rfl hcsTy hnu.2.1)
    have ihc := ih _ a1 a2 _ ba hpred hnd hzero_lin d hd
    cases hbk : ba (k' + 1) with
    | true =>
      rw [ite_of_true rfl, semiOutermost_either_iff hExt hnu.2.1 hcopyRecTy [] d]
      simp only [Term.mkApps_nil]; dsimp only [csT]; rw [ihc, hnu.2.2.2 d hd]; exact range_cons_eq emb hbk
    | false => rw [ite_of_false Bool.false_ne_true, ihc]; exact range_lift_ne emb (by simp [hbk])

/-- `pr1` semi-outermost reducts encode the first component of `sub1UpTo k b`. -/
private theorem exp1_pr1_reducts {sigBig : Sig}
    {emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig} {RBig : RuleSet sigBig}
    (hExt : ExtendsDisjoint emb (FinATRS.mk exp1AllRules).toRuleSet RBig)
    (cs : List Bool) : forall (k : Nat) (nT yss zss : Term sigBig) (b : Nat -> Bool),
    linCountingModule.Rep (emb.comp exp1Lift) RBig (hExt.comp exp1_extLin) cs [nT] k ->
    RepND emb RBig cs yss zss b -> (Exists fun i => i <= k /\ b i = true) -> forall d, IsData d ->
      (SemiOutermost RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .pr1)))
        [emb.mapTerm (encodeBitsBase (dType := exp1DefType) cs), nT, yss, zss]) d <->
        Exists fun j => j <= k /\ sub1UpTo k b j = true /\
          d = emb.mapTerm (encodeBitsBase (dType := exp1DefType) (bitSuffix cs j))) := by
  let csT := emb.mapTerm (encodeBitsBase (dType := exp1DefType) cs)
  have hcsTy : HasType csT (.base (emb.mapSort BaseSort.list)) := emb.hasType_mapTerm (encodeBitsBase_hasType cs)
  have hstep_pr1 : forall {k : Nat} {nT yss zss : Term sigBig} {b : Nat -> Bool},
      linCountingModule.Rep (emb.comp exp1Lift) RBig (hExt.comp exp1_extLin) cs [nT] k ->
      RepND emb RBig cs yss zss b ->
      let predT := Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.lin .pred)))) [csT, nT]
      let zeroT := Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.lin .zero)))) [csT, nT]
      let copyT := Term.mkApps (.sym (emb.mapSym (BaseSym.defn .copy))) [csT, predT, yss, zss, zeroT]
      let eithT := Term.mkApps (.sym (emb.mapSym (BaseSym.defn .either)))
        [nT, Term.mkApps (.sym (emb.mapSym (BaseSym.defn .pr1))) [csT, predT, yss, zss]]
      AppEquiv RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .pr1))) [csT, nT, yss, zss])
        (if b k then copyT else eithT) := fun {k nT yss zss b} hn hnd => by
    have hnu := exp1_linRep hExt hn; have hpredTy := (exp1_linRep hExt (exp1_linPred hExt hn)).2.1
    have hcopyTy := ht_emb5 emb (d := .copy) rfl hcsTy hpredTy hnd.1 hnd.2.1
      (ht_emb2 emb (d := .lin .zero) rfl hcsTy hnu.2.1)
    have heithTy := ht_emb2 emb (d := .either) rfl hnu.2.1
      (ht_emb4 emb (d := .pr1) rfl hcsTy hpredTy hnd.1 hnd.2.1)
    have hst := exp1_step4L hExt (d := .pr1) (fun _ h => nomatch h) 25
      exp1Own_lt (fun _ h => h) hcsTy hnu.2.1 hnd.1 hnd.2.1 rfl
      (fun g hg0 hg1 hg2 hg3 => by
        let v : Nat -> Term (mkBaseSig Exp1Def exp1DefType) := fun k => .var (k, .base .list)
        have hr : (exp1OwnRules[25]'exp1Own_lt).rhs = Term.mkApps (.sym (BaseSym.defn .ifteList))
            [Term.mkApps (.sym (BaseSym.defn .bitset)) [v 1, v 2, v 3],
             Term.mkApps (.sym (BaseSym.defn .copy)) [v 0, Term.mkApps (.sym (BaseSym.defn (.lin .pred))) [v 0, v 1],
               v 2, v 3, Term.mkApps (.sym (BaseSym.defn (.lin .zero))) [v 0, v 1]],
             Term.mkApps (.sym (BaseSym.defn .either)) [v 1, Term.mkApps (.sym (BaseSym.defn .pr1))
               [v 0, Term.mkApps (.sym (BaseSym.defn (.lin .pred))) [v 0, v 1], v 2, v 3]]] := rfl
        rw [hr]; simp only [v, subst_mapTerm_mkApps, List.map_cons, List.map_nil,
          SigLift.mapTerm, Term.subst, hg0, hg1, hg2, hg3]; rfl)
    exact hst.trans (exp1_ifte hExt (Or.inr rfl) rfl hcopyTy heithTy (exp1_bitset_eval hExt hn hnd))
  intro k; induction k with
  | zero =>
    intro nT yss zss b hn hnd hex d hd; have hb0 : b 0 = true := by
      match hex with | Exists.intro i (And.intro hi hbi) => have hi0 := Nat.eq_zero_of_le_zero hi; subst hi0; exact hbi
    have hpredTy := (exp1_linRep hExt (exp1_linPred hExt hn)).2.1
    have hzero_lin := exp1_linZero hExt hn; simp only [decide_true] at hzero_lin
    have hae := hstep_pr1 hn hnd; rw [appEquiv_iff_nil hae hd, hb0, ite_of_true rfl]
    have hfl0 : sub1UpTo 0 b 0 = false := by unfold sub1UpTo flipAt; simp [hb0]
    constructor
    . intro hc; exact False.elim (exp1_copy_true_false hExt hcsTy hpredTy hnd.1 hnd.2.1 hzero_lin hd hc)
    . intro hex'; match hex' with
      | Exists.intro j (And.intro hj (And.intro hfj _)) => rw [Nat.eq_zero_of_le_zero hj, hfl0] at hfj; cases hfj
  | succ k' ih =>
    intro nT yss zss b hn hnd hex d hd; have hnu := exp1_linRep hExt hn; have hpred := exp1_linPred hExt hn
    have hpredTy := (exp1_linRep hExt hpred).2.1; have hzero_lin := exp1_linZero hExt hn
    have hdecF : decide (k' + 1 = 0) = false := by simp
    rw [hdecF] at hzero_lin; have hae := hstep_pr1 hn hnd; rw [appEquiv_iff_nil hae hd]
    cases hbk : b (k' + 1) with
    | true =>
      have hsub_eq : sub1UpTo (k' + 1) b = flipAt (k' + 1) b := by unfold sub1UpTo; rw [ite_of_true (by simp [hbk])]
      have hflk : flipAt (k' + 1) b (k' + 1) = false := by unfold flipAt; simp [hbk]
      rw [ite_of_true rfl]; dsimp only [csT]
      rw [exp1_copy_false_reducts hExt cs k' _ yss zss _ b hpred hnd hzero_lin d hd, hsub_eq, range_flip_congr emb]
      exact range_lift_ne emb (by simp [hflk])
    | false =>
      have hpr1Ty := ht_emb4 emb (d := .pr1) rfl hcsTy hpredTy hnd.1 hnd.2.1; have hex' := exists_le_pred hex hbk
      have hsub_eq : sub1UpTo (k' + 1) b = flipAt (k' + 1) (sub1UpTo k' b) := by
        change (if b (k' + 1) then flipAt (k' + 1) b else flipAt (k' + 1) (sub1UpTo k' b)) = _; simp [hbk]
      have hflk : flipAt (k' + 1) (sub1UpTo k' b) (k' + 1) = true := by
        unfold flipAt; simp [sub1UpTo_gt k' (k' + 1) b (Nat.lt_succ_self k'), hbk]
      rw [ite_of_false Bool.false_ne_true, semiOutermost_either_iff hExt hnu.2.1 hpr1Ty [] d]
      simp only [Term.mkApps_nil]; dsimp only [csT]
      rw [ih _ yss zss b hpred hnd hex' d hd, hnu.2.2.2 d hd, hsub_eq, range_flip_congr emb]
      exact range_cons_eq emb hflk

/-- `pr2` semi-outermost reducts encode the complementary second component of `sub1UpTo k b`. -/
private theorem exp1_pr2_reducts {sigBig : Sig}
    {emb : SigLift (mkBaseSig Exp1Def exp1DefType) sigBig} {RBig : RuleSet sigBig}
    (hExt : ExtendsDisjoint emb (FinATRS.mk exp1AllRules).toRuleSet RBig)
    (cs : List Bool) : forall (k : Nat) (nT yss zss : Term sigBig) (b : Nat -> Bool),
    linCountingModule.Rep (emb.comp exp1Lift) RBig (hExt.comp exp1_extLin) cs [nT] k ->
    RepND emb RBig cs yss zss b -> (Exists fun i => i <= k /\ b i = true) -> forall d, IsData d ->
      (SemiOutermost RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .pr2)))
        [emb.mapTerm (encodeBitsBase (dType := exp1DefType) cs), nT, yss, zss]) d <->
        Exists fun j => j <= k /\ sub1UpTo k b j = false /\
          d = emb.mapTerm (encodeBitsBase (dType := exp1DefType) (bitSuffix cs j))) := by
  let csT := emb.mapTerm (encodeBitsBase (dType := exp1DefType) cs)
  have hcsTy : HasType csT (.base (emb.mapSort BaseSort.list)) := emb.hasType_mapTerm (encodeBitsBase_hasType cs)
  have hstep_pr2 : forall {k : Nat} {nT yss zss : Term sigBig} {b : Nat -> Bool},
      linCountingModule.Rep (emb.comp exp1Lift) RBig (hExt.comp exp1_extLin) cs [nT] k ->
      RepND emb RBig cs yss zss b ->
      let predT := Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.lin .pred)))) [csT, nT]
      let zeroT := Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.lin .zero)))) [csT, nT]
      let copySwap := Term.mkApps (.sym (emb.mapSym (BaseSym.defn .copy))) [csT, predT, zss, yss, zeroT]
      let eithT := Term.mkApps (.sym (emb.mapSym (BaseSym.defn .either))) [nT, copySwap]
      let pr2Rec := Term.mkApps (.sym (emb.mapSym (BaseSym.defn .pr2))) [csT, predT, yss, zss]
      AppEquiv RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .pr2))) [csT, nT, yss, zss])
        (if b k then eithT else pr2Rec) := fun {k nT yss zss b} hn hnd => by
    have hnu := exp1_linRep hExt hn; have hpredTy := (exp1_linRep hExt (exp1_linPred hExt hn)).2.1
    have hcopyTy := ht_emb5 emb (d := .copy) rfl hcsTy hpredTy hnd.2.1 hnd.1
      (ht_emb2 emb (d := .lin .zero) rfl hcsTy hnu.2.1)
    have heithTy := ht_emb2 emb (d := .either) rfl hnu.2.1 hcopyTy
    have hpr2Ty := ht_emb4 emb (d := .pr2) rfl hcsTy hpredTy hnd.1 hnd.2.1
    have hst := exp1_step4L hExt (d := .pr2) (fun _ h => nomatch h) 26
      exp1Own_lt (fun _ h => h) hcsTy hnu.2.1 hnd.1 hnd.2.1 rfl
      (fun g hg0 hg1 hg2 hg3 => by
        let v : Nat -> Term (mkBaseSig Exp1Def exp1DefType) := fun k => .var (k, .base .list)
        have hr : (exp1OwnRules[26]'exp1Own_lt).rhs = Term.mkApps (.sym (BaseSym.defn .ifteList))
            [Term.mkApps (.sym (BaseSym.defn .bitset)) [v 1, v 2, v 3],
             Term.mkApps (.sym (BaseSym.defn .either)) [v 1, Term.mkApps (.sym (BaseSym.defn .copy))
               [v 0, Term.mkApps (.sym (BaseSym.defn (.lin .pred))) [v 0, v 1],
                v 3, v 2, Term.mkApps (.sym (BaseSym.defn (.lin .zero))) [v 0, v 1]]],
             Term.mkApps (.sym (BaseSym.defn .pr2)) [v 0, Term.mkApps (.sym (BaseSym.defn (.lin .pred))) [v 0, v 1],
               v 2, v 3]] := rfl
        rw [hr]; simp only [v, subst_mapTerm_mkApps, List.map_cons, List.map_nil,
          SigLift.mapTerm, Term.subst, hg0, hg1, hg2, hg3]; rfl)
    exact hst.trans (exp1_ifte hExt (Or.inr rfl) rfl heithTy hpr2Ty (exp1_bitset_eval hExt hn hnd))
  intro k; induction k with
  | zero =>
    intro nT yss zss b hn hnd hex d hd; have hb0 : b 0 = true := by
      match hex with | Exists.intro i (And.intro hi hbi) => have hi0 := Nat.eq_zero_of_le_zero hi; subst hi0; exact hbi
    have hnu := exp1_linRep hExt hn; have hpredTy := (exp1_linRep hExt (exp1_linPred hExt hn)).2.1
    have hzero_lin := exp1_linZero hExt hn; simp only [decide_true] at hzero_lin
    have hcopyTy := ht_emb5 emb (d := .copy) rfl hcsTy hpredTy hnd.2.1 hnd.1
      (ht_emb2 emb (d := .lin .zero) rfl hcsTy hnu.2.1)
    have hae := hstep_pr2 hn hnd; rw [appEquiv_iff_nil hae hd, hb0, ite_of_true rfl,
      semiOutermost_either_iff hExt hnu.2.1 hcopyTy [] d, Term.mkApps_nil, hnu.2.2.2 d hd]
    have hfl0 : sub1UpTo 0 b 0 = false := by unfold sub1UpTo flipAt; simp [hb0]
    constructor
    . intro hor; cases hor with
      | inl e => exact Exists.intro 0 (And.intro (Nat.le_refl 0) (And.intro hfl0 e))
      | inr hc => exact False.elim (exp1_copy_true_false hExt hcsTy hpredTy hnd.2.1 hnd.1 hzero_lin hd hc)
    . intro hex'; match hex' with
      | Exists.intro j (And.intro hj (And.intro _ e)) => rw [Nat.eq_zero_of_le_zero hj] at e; exact Or.inl e
  | succ k' ih =>
    intro nT yss zss b hn hnd hex d hd; have hnu := exp1_linRep hExt hn; have hpred := exp1_linPred hExt hn
    have hpredTy := (exp1_linRep hExt hpred).2.1; have hzero_lin := exp1_linZero hExt hn
    have hdecF : decide (k' + 1 = 0) = false := by simp
    rw [hdecF] at hzero_lin; have hae := hstep_pr2 hn hnd; rw [appEquiv_iff_nil hae hd]
    cases hbk : b (k' + 1) with
    | true =>
      have hcopyTy := ht_emb5 emb (d := .copy) rfl hcsTy hpredTy hnd.2.1 hnd.1
        (ht_emb2 emb (d := .lin .zero) rfl hcsTy hnu.2.1)
      have hsub_eq : sub1UpTo (k' + 1) b = flipAt (k' + 1) b := by unfold sub1UpTo; rw [ite_of_true (by simp [hbk])]
      have hflk : flipAt (k' + 1) b (k' + 1) = false := by unfold flipAt; simp [hbk]
      have hneg : forall x : Bool, ((!x) = true) <-> (x = false) := fun x => by cases x <;> simp
      rw [ite_of_true rfl, semiOutermost_either_iff hExt hnu.2.1 hcopyTy [] d]
      simp only [Term.mkApps_nil]; dsimp only [csT]
      rw [exp1_copy_false_reducts hExt cs k' _ zss yss _ (fun j => !b j) hpred hnd.swap hzero_lin d hd,
        hnu.2.2.2 d hd, hsub_eq]
      simp only [hneg]; rw [range_flip_congr emb]; exact range_cons_eq emb hflk
    | false =>
      have hex' := exists_le_pred hex hbk; have hsub_eq : sub1UpTo (k' + 1) b = flipAt (k' + 1) (sub1UpTo k' b) := by
        change (if b (k' + 1) then flipAt (k' + 1) b else flipAt (k' + 1) (sub1UpTo k' b)) = _; simp [hbk]
      have hflk : flipAt (k' + 1) (sub1UpTo k' b) (k' + 1) = true := by
        unfold flipAt; simp [sub1UpTo_gt k' (k' + 1) b (Nat.lt_succ_self k'), hbk]
      rw [ite_of_false Bool.false_ne_true, ih _ yss zss b hpred hnd hex' d hd, hsub_eq, range_flip_congr emb]
      exact range_lift_ne emb (by simp [hflk])

/-- **Example 4.7 (`C_e`, Lemma 4.7):** Non-deterministic first-order `(fun n => 2^(n + 1))`-pre-counting module. -/
def exp1CountingModule : PreCountingModule := by
  let S := mkBaseSig Exp1Def exp1DefType
  let RepExp1 : forall {sigBig : Sig} (emb : SigLift S sigBig) (RBig : RuleSet sigBig),
      ExtendsDisjoint emb (FinATRS.mk exp1AllRules).toRuleSet RBig ->
      List Bool -> List (Term sigBig) -> Nat -> Prop :=
    fun {sigBig} emb RBig _ cs vec m => Exists fun hlen : vec.length = 2 => Exists fun b : Nat -> Bool =>
      RepND emb RBig cs (vec[0]'(by rw [hlen]; exact Nat.zero_lt_succ 1))
        (vec[1]'(by rw [hlen]; exact Nat.succ_lt_succ Nat.zero_lt_one)) b /\ m = bitSum (cs.length + 1) b
  have hvec2 : forall {alpha : Type} {vec : List alpha} (hlen : vec.length = 2),
      vec = [vec[0]'(by rw [hlen]; exact Nat.zero_lt_succ 1),
             vec[1]'(by rw [hlen]; exact Nat.succ_lt_succ Nat.zero_lt_one)] := fun hlen =>
    List.ext_getElem (by simp [hlen]) (fun i hi _ => by
      match i, hi with | 0, _ => rfl | 1, _ => rfl | _ + 2, hi => exact idx_ge_absurd (by rw [hlen] at hi; exact hi))
  have hrep_seed : forall {sigBig : Sig} (emb : SigLift S sigBig) (RBig : RuleSet sigBig)
      (hExt : ExtendsDisjoint emb (FinATRS.mk exp1AllRules).toRuleSet RBig) (cs : List Bool),
      RepExp1 emb RBig hExt cs
        [ .app (.sym (emb.mapSym (BaseSym.defn .seed1))) (emb.mapTerm (encodeBitsBase cs)),
          .app (.sym (emb.mapSym (BaseSym.defn .seed2))) (emb.mapTerm (encodeBitsBase cs)) ]
        (2 ^ (cs.length + 1) - 1) := by
    intro sigBig emb RBig hExt cs; let csT := emb.mapTerm (encodeBitsBase (dType := exp1DefType) cs)
    have hcsTy : HasType csT (.base (emb.mapSort BaseSort.list)) := emb.hasType_mapTerm (encodeBitsBase_hasType cs)
    have hs1Ty : HasType (.app (.sym (emb.mapSym (BaseSym.defn .seed1))) csT) (.base (emb.mapSort BaseSort.list)) :=
      HasType.app (emb.hasType_mapTerm (t := .sym (BaseSym.defn .seed1))
        (ty := SType.arr (SType.base BaseSort.list) (SType.base BaseSort.list)) rfl) hcsTy
    have hs2Ty : HasType (.app (.sym (emb.mapSym (BaseSym.defn .seed2))) csT) (.base (emb.mapSort BaseSort.list)) :=
      HasType.app (emb.hasType_mapTerm (t := .sym (BaseSym.defn .seed2))
        (ty := SType.arr (SType.base BaseSort.list) (SType.base BaseSort.list)) rfl) hcsTy
    have hstep1 := exp1_mkVars_step hExt (d := .seed1) (fun _ h => nomatch h)
      (tys := [.base .list]) 7 exp1Own_lt (fun _ h => h) rfl (args := [csT]) rfl
      (fun i hi => by match i, hi with | 0, _ => exact hcsTy | _ + 1, hi => exact idx_ge_absurd hi)
      (fun g hmapG => by
        change [g (emb.mapVar (0, SType.base BaseSort.list))] = [csT] at hmapG; injection hmapG with hg0 _
        let v0 : Term (mkBaseSig Exp1Def exp1DefType) := .var (0, .base .list)
        have hr : (exp1OwnRules[7]'exp1Own_lt).rhs =
            Term.mkApps (.sym (BaseSym.defn .all)) [v0, .app (.sym (BaseSym.defn (.lin .seed))) v0,
              .sym (BaseSym.defn .bot)] := rfl
        rw [hr]; simp only [v0, subst_mapTerm_mkApps, List.map_cons, List.map_nil,
          SigLift.mapTerm, Term.subst, hg0]; rfl)
    have hstep2 := exp1_mkVars_step hExt (d := .seed2) (fun _ h => nomatch h)
      (tys := [.base .list]) 8 exp1Own_lt (fun _ h => h) rfl (args := [csT]) rfl
      (fun i hi => by match i, hi with | 0, _ => exact hcsTy | _ + 1, hi => exact idx_ge_absurd hi)
      (fun _ _ => rfl)
    have hbotTy : HasType (.sym (emb.mapSym (BaseSym.defn .bot))) (.base (emb.mapSort BaseSort.list)) :=
      emb.hasType_mapTerm (t := .sym (BaseSym.defn .bot)) (ty := SType.base BaseSort.list) rfl
    refine Exists.intro rfl (Exists.intro (fun _ => true)
      (And.intro (And.intro hs1Ty (And.intro hs2Ty (And.intro ?_ ?_))) (bitSum_all_true _).symm))
    . intro u hu; change SemiOutermost RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .seed1))) [csT]) u <-> _
      rw [appEquiv_iff_nil hstep1 hu,
        exp1_all_reducts hExt cs cs.length _ _ (exp1_linSeed emb RBig hExt cs) hbotTy u hu]
      constructor
      . intro hor; cases hor with
        | inl hex =>
          match hex with
          | Exists.intro j (And.intro hj e) => exact Exists.intro j (And.intro hj (And.intro rfl e))
        | inr hbot => exact False.elim (semiOutermost_bot_false hExt [] u hbot)
      . intro hex
        match hex with
        | Exists.intro j (And.intro hj (And.intro _ e)) => exact Or.inl (Exists.intro j (And.intro hj e))
    . intro u hu; change SemiOutermost RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .seed2))) [csT]) u <-> _
      rw [appEquiv_iff_nil hstep2 hu]; constructor
      . intro hbot; exact False.elim (semiOutermost_bot_false hExt [] u hbot)
      . intro hex
        match hex with | Exists.intro _ (And.intro _ (And.intro hf _)) => cases hf
  have hrep_zero : forall {sigBig : Sig} (emb : SigLift S sigBig) (RBig : RuleSet sigBig)
      (hExt : ExtendsDisjoint emb (FinATRS.mk exp1AllRules).toRuleSet RBig)
      {cs : List Bool} {vec : List (Term sigBig)} {m : Nat}, RepExp1 emb RBig hExt cs vec m ->
      EvalOnly RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .zero))) (emb.mapTerm (encodeBitsBase cs) :: vec))
        (emb.mapTerm (boolTermBase (decide (m = 0)))) := by
    intro sigBig emb RBig hExt cs vec m hrep
    match hrep with
    | Exists.intro hlen (Exists.intro b (And.intro hnd hm)) =>
    let yss := vec[0]'(by rw [hlen]; exact Nat.zero_lt_succ 1)
    let zss := vec[1]'(by rw [hlen]; exact Nat.succ_lt_succ Nat.zero_lt_one)
    let csT := emb.mapTerm (encodeBitsBase (dType := exp1DefType) cs)
    have hcsTy : HasType csT (.base (emb.mapSort BaseSort.list)) := emb.hasType_mapTerm (encodeBitsBase_hasType cs)
    rw [hvec2 hlen]; have hstep := exp1_step3L hExt (d := .zero) (fun _ h => nomatch h) 17 exp1Own_lt
      (fun _ h => h) hcsTy hnd.1 hnd.2.1 rfl
      (fun g hg0 hg1 hg2 => by
        let v : Nat -> Term (mkBaseSig Exp1Def exp1DefType) := fun k => .var (k, .base .list)
        have hr : (exp1OwnRules[17]'exp1Own_lt).rhs = Term.mkApps (.sym (BaseSym.defn .zo))
            [v 0, .app (.sym (BaseSym.defn (.lin .seed))) (v 0), v 1, v 2] := rfl
        rw [hr]; simp only [v, subst_mapTerm_mkApps, List.map_cons, List.map_nil,
          SigLift.mapTerm, Term.subst, hg0, hg1, hg2]; rfl)
    have hzo := exp1_zo_eval hExt cs cs.length _ yss zss b (exp1_linSeed emb RBig hExt cs) hnd
    have hboolEq : allFalseUpTo cs.length b = decide (m = 0) := by
      have hiff : allFalseUpTo cs.length b = true <-> m = 0 := by
        rw [allFalseUpTo_eq_true_iff, hm, bitSum_eq_zero_iff (cs.length + 1) b]
        exact Iff.intro (fun h i hi => h i (Nat.le_of_lt_succ hi)) (fun h i hi => h i (Nat.lt_succ_of_le hi))
      cases haf : allFalseUpTo cs.length b with
      | true => simp [hiff.mp haf]
      | false => cases hm0 : m with | zero => rw [hiff.mpr hm0] at haf; cases haf | succ _ => simp
    rw [<- hboolEq]; exact hstep.evalOnly hzo
  have hrep_pred : forall {sigBig : Sig} (emb : SigLift S sigBig) (RBig : RuleSet sigBig)
      (hExt : ExtendsDisjoint emb (FinATRS.mk exp1AllRules).toRuleSet RBig)
      {cs : List Bool} {vec : List (Term sigBig)} {m : Nat}, RepExp1 emb RBig hExt cs vec m ->
      RepExp1 emb RBig hExt cs
        [ Term.mkApps (.sym (emb.mapSym (BaseSym.defn .pred1))) (emb.mapTerm (encodeBitsBase cs) :: vec),
          Term.mkApps (.sym (emb.mapSym (BaseSym.defn .pred2))) (emb.mapTerm (encodeBitsBase cs) :: vec) ] (m - 1) := by
    intro sigBig emb RBig hExt cs vec m hrep; have hz_all := hrep_zero emb RBig hExt hrep
    match hrep with
    | Exists.intro hlen (Exists.intro b (And.intro hnd hm)) =>
    let yss := vec[0]'(by rw [hlen]; exact Nat.zero_lt_succ 1)
    let zss := vec[1]'(by rw [hlen]; exact Nat.succ_lt_succ Nat.zero_lt_one)
    let csT := emb.mapTerm (encodeBitsBase (dType := exp1DefType) cs)
    have hcsTy : HasType csT (.base (emb.mapSort BaseSort.list)) := emb.hasType_mapTerm (encodeBitsBase_hasType cs)
    rw [hvec2 hlen] at hz_all |-; have hst1 := exp1_step3L hExt (d := .pred1) (fun _ h => nomatch h) 23
      exp1Own_lt (fun _ h => h) hcsTy hnd.1 hnd.2.1 rfl
      (fun g hg0 hg1 hg2 => by
        let v : Nat -> Term (mkBaseSig Exp1Def exp1DefType) := fun k => .var (k, .base .list)
        have hr : (exp1OwnRules[23]'exp1Own_lt).rhs = Term.mkApps (.sym (BaseSym.defn .ifteList))
            [Term.mkApps (.sym (BaseSym.defn .zero)) [v 0, v 1, v 2], v 1, Term.mkApps (.sym (BaseSym.defn .pr1))
              [v 0, .app (.sym (BaseSym.defn (.lin .seed))) (v 0), v 1, v 2]] := rfl
        rw [hr]; simp only [v, subst_mapTerm_mkApps, List.map_cons, List.map_nil,
          SigLift.mapTerm, Term.subst, hg0, hg1, hg2]; rfl)
    have hst2 := exp1_step3L hExt (d := .pred2) (fun _ h => nomatch h) 24 exp1Own_lt
      (fun _ h => h) hcsTy hnd.1 hnd.2.1 rfl
      (fun g hg0 hg1 hg2 => by
        let v : Nat -> Term (mkBaseSig Exp1Def exp1DefType) := fun k => .var (k, .base .list)
        have hr : (exp1OwnRules[24]'exp1Own_lt).rhs = Term.mkApps (.sym (BaseSym.defn .ifteList))
            [Term.mkApps (.sym (BaseSym.defn .zero)) [v 0, v 1, v 2], v 2, Term.mkApps (.sym (BaseSym.defn .pr2))
              [v 0, .app (.sym (BaseSym.defn (.lin .seed))) (v 0), v 1, v 2]] := rfl
        rw [hr]; simp only [v, subst_mapTerm_mkApps, List.map_cons, List.map_nil,
          SigLift.mapTerm, Term.subst, hg0, hg1, hg2]; rfl)
    have hseed := exp1_linSeed emb RBig hExt cs; have hseedTy := (exp1_linRep hExt hseed).2.1
    have hpr1Ty := ht_emb4 emb (d := .pr1) rfl hcsTy hseedTy hnd.1 hnd.2.1
    have hpr2Ty := ht_emb4 emb (d := .pr2) rfl hcsTy hseedTy hnd.1 hnd.2.1
    have hpred1Ty := ht_emb3 emb (d := .pred1) rfl hcsTy hnd.1 hnd.2.1
    have hpred2Ty := ht_emb3 emb (d := .pred2) rfl hcsTy hnd.1 hnd.2.1
    cases hm_case : m with
    | zero =>
      subst hm_case; simp only [decide_true] at hz_all
      have hae1 := hst1.trans (exp1_ifte hExt (Or.inr rfl) rfl hnd.1 hpr1Ty hz_all)
      have hae2 := hst2.trans (exp1_ifte hExt (Or.inr rfl) rfl hnd.2.1 hpr2Ty hz_all)
      simp only [ite_true] at hae1 hae2
      refine Exists.intro rfl (Exists.intro b
        (And.intro (And.intro hpred1Ty (And.intro hpred2Ty (And.intro ?_ ?_))) (by rw [<- hm])))
      . intro u hu
        change SemiOutermost RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .pred1))) [csT, yss, zss]) u <-> _
        rw [appEquiv_iff_nil hae1 hu]; exact hnd.2.2.1 u hu
      . intro u hu
        change SemiOutermost RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .pred2))) [csT, yss, zss]) u <-> _
        rw [appEquiv_iff_nil hae2 hu]; exact hnd.2.2.2 u hu
    | succ m' =>
      have hdecF : decide (m' + 1 = 0) = false := by simp
      rw [hm_case, hdecF] at hz_all; have hae1 := hst1.trans (exp1_ifte hExt (Or.inr rfl) rfl hnd.1 hpr1Ty hz_all)
      have hae2 := hst2.trans (exp1_ifte hExt (Or.inr rfl) rfl hnd.2.1 hpr2Ty hz_all)
      rw [ite_of_false Bool.false_ne_true] at hae1 hae2; have hex : Exists fun i => i <= cs.length /\ b i = true := by
        match exists_true_of_bitSum_pos (cs.length + 1) b
            (by rw [<- hm, hm_case]; exact Nat.zero_lt_succ m') with
        | Exists.intro i (And.intro hi hbi) => exact Exists.intro i (And.intro (Nat.le_of_lt_succ hi) hbi)
      have hsum := bitSum_sub1UpTo (cs.length + 1) cs.length b (Nat.lt_succ_self cs.length) hex
      rw [Nat.add_sub_cancel, Nat.sub_self, Nat.pow_zero, <- hm, hm_case] at hsum
      have hsum_eq : bitSum (cs.length + 1) (sub1UpTo cs.length b) = m' := Nat.succ.inj hsum
      refine Exists.intro rfl (Exists.intro (sub1UpTo cs.length b)
        (And.intro (And.intro hpred1Ty (And.intro hpred2Ty (And.intro ?_ ?_))) (by simp [hsum_eq])))
      . intro u hu
        change SemiOutermost RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .pred1))) [csT, yss, zss]) u <-> _
        rw [appEquiv_iff_nil hae1 hu]; exact exp1_pr1_reducts hExt cs cs.length _ yss zss b hseed hnd hex u hu
      . intro u hu
        change SemiOutermost RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .pred2))) [csT, yss, zss]) u <-> _
        rw [appEquiv_iff_nil hae2 hu]; exact exp1_pr2_reducts hExt cs cs.length _ yss zss b hseed hnd hex u hu
  exact {
    Def := Exp1Def, decDef := inferInstance, allDefs := Exp1Def.allDefs
    allDefs_complete := Exp1Def.allDefs_complete, defType := exp1DefType, rules := exp1AllRules
    validCF := exp1AllRules_validCF, argTys := [.base .list, .base .list], P := fun n => 2 ^ (n + 1)
    P_pos := fun _ => Nat.pow_pos Nat.zero_lt_two, orderBound := 1, orderBound_pos := Nat.le_refl 1
    defType_order_le := exp1DefType_order_le
    argTys_order_lt := fun ty hty => by
      rcases List.mem_cons.mp hty with rfl | h2; exact Nat.le_refl 1
      rcases List.mem_cons.mp h2 with rfl | hn; exact Nat.le_refl 1; exact False.elim (List.not_mem_nil hn)
    seedSym := fun i => if i.1 = 0 then .seed1 else .seed2, zeroSym := .zero
    predSym := fun i => if i.1 = 0 then .pred1 else .pred2
    seedSym_type := fun | Fin.mk 0 _ => rfl | Fin.mk 1 _ => rfl | Fin.mk (_ + 2) hk => idx_ge_absurd hk
    zeroSym_type := rfl
    predSym_type := fun | Fin.mk 0 _ => rfl | Fin.mk 1 _ => rfl | Fin.mk (_ + 2) hk => idx_ge_absurd hk
    Rep := RepExp1, rep_len := fun h => h.1
    rep_lt := fun h => by
      match h with | Exists.intro _ (Exists.intro b (And.intro _ hm)) => rw [hm]; exact bitSum_lt_two_pow _ b
    rep_typed := fun h i hi => match h with
      | Exists.intro _ (Exists.intro _ (And.intro hnd _)) => by
        match i, hi with | 0, _ => exact hnd.1 | 1, _ => exact hnd.2.1 | _ + 2, hi => exact idx_ge_absurd hi
    rep_appEquiv := fun hrep hlen ha ht => by
      match hrep with
      | Exists.intro _ (Exists.intro b (And.intro hnd hm)) =>
        exact Exists.intro hlen (Exists.intro b (And.intro (And.intro (ht 0 (Nat.zero_lt_succ 1))
          (And.intro (ht 1 (Nat.succ_lt_succ Nat.zero_lt_one)) (And.intro
            (fun u hu => by rw [appEquiv_iff_nil (ha 0 (Nat.zero_lt_succ 1)) hu, hnd.2.2.1 u hu])
            (fun u hu => by rw [appEquiv_iff_nil (ha 1 (Nat.succ_lt_succ Nat.zero_lt_one)) hu, hnd.2.2.2 u hu])))) hm))
    rep_seed := fun emb RBig hExt cs => by
      change RepExp1 emb RBig hExt cs
        [.app (.sym (emb.mapSym (BaseSym.defn .seed1))) (emb.mapTerm (encodeBitsBase cs)),
         .app (.sym (emb.mapSym (BaseSym.defn .seed2))) (emb.mapTerm (encodeBitsBase cs))] _
      exact hrep_seed emb RBig hExt cs
    rep_zero := fun {sigBig emb RBig hExt cs vec m} hrep => hrep_zero emb RBig hExt hrep
    rep_pred := fun {sigBig emb RBig hExt cs vec m} hrep => by
      change RepExp1 emb RBig hExt cs
        [Term.mkApps (.sym (emb.mapSym (BaseSym.defn .pred1))) (emb.mapTerm (encodeBitsBase cs) :: vec),
         Term.mkApps (.sym (emb.mapSym (BaseSym.defn .pred2))) (emb.mapTerm (encodeBitsBase cs) :: vec)] _
      exact hrep_pred emb RBig hExt hrep
  }

/-! ## Section 3: Arbitrary-Height Counting Module Tower (`towerCountingModule`, Theorem 4.8) -/

/-- Iterated product of `a + 1` copies of `M` (`P(n) = (M.P n)^(a + 1)`), preserving `M.orderBound`. -/
def prodPowPreModule (M : PreCountingModule) : Nat -> PreCountingModule
  | 0 => M
  | a + 1 => prodCountingModule M (prodPowPreModule M a)

/-- Order bound of `prodPowPreModule M a` equals `M.orderBound`. -/
theorem prodPowPreModule_orderBound (M : PreCountingModule) :
    forall a : Nat, (prodPowPreModule M a).orderBound = M.orderBound
  | 0 => rfl
  | a + 1 => by
    unfold prodPowPreModule prodCountingModule; dsimp only; rw [prodPowPreModule_orderBound M a]; exact Nat.max_self _

/-- Capacity of `prodPowPreModule M a` equals `(M.P n)^(a + 1)`. -/
theorem prodPowPreModule_P (M : PreCountingModule) : forall (a n : Nat), (prodPowPreModule M a).P n = (M.P n) ^ (a + 1)
  | 0, n => (Nat.pow_one (M.P n)).symm
  | a + 1, n => by
    unfold prodPowPreModule prodCountingModule; dsimp only; rw [prodPowPreModule_P M a n, Nat.mul_comm, <- Nat.pow_succ]

/-- Iterated `k`-fold power-set lifting above `M`, giving capacity `exp2Tower k (M.P n)` at order `M.orderBound + k`. -/
def iterPowModule : Nat -> PreCountingModule -> PreCountingModule
  | 0, M => M
  | k + 1, M => powCountingModule (addEqualAndSucc (iterPowModule k M))

/-- Order bound of `iterPowModule k M` equals `M.orderBound + k`. -/
theorem iterPowModule_orderBound (M : PreCountingModule) :
    forall k : Nat, (iterPowModule k M).orderBound = M.orderBound + k
  | 0 => (Nat.add_zero M.orderBound).symm
  | k + 1 => by
    unfold iterPowModule powCountingModule addEqualAndSucc; dsimp only; rw [iterPowModule_orderBound M k, Nat.add_assoc]

/-- Capacity of `iterPowModule k M` equals `exp2Tower k (M.P n)`. -/
theorem iterPowModule_P (M : PreCountingModule) : forall (k n : Nat), (iterPowModule k M).P n = exp2Tower k (M.P n)
  | 0, _ => rfl
  | k + 1, n => by
    unfold iterPowModule powCountingModule addEqualAndSucc exp2Tower; dsimp only; rw [iterPowModule_P M k n]

/-- Helper tower bound: `exp2Tower (k + 1) (a * (n + 1)) + 1 <= exp2Tower k ((2 ^ (n + 1)) ^ (a + 1))`. -/
theorem exp2Tower_add_one_le_iter : forall (k a n : Nat),
    exp2Tower (k + 1) (a * (n + 1)) + 1 <= exp2Tower k ((2 ^ (n + 1)) ^ (a + 1))
  | 0, a, n => by
    unfold exp2Tower; have h1 : 2 ^ (a * (n + 1)) + 1 <= 2 ^ (a * (n + 1) + 1) := by
      rw [Nat.pow_succ, Nat.mul_two]; exact Nat.add_le_add_left (Nat.pow_pos Nat.zero_lt_two) _
    have h2 : a * (n + 1) + 1 <= (n + 1) * (a + 1) := by
      rw [Nat.mul_comm (n + 1) (a + 1), Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le n)) _
    have h3 := Nat.pow_le_pow_right Nat.zero_lt_two h2; rw [Nat.pow_mul] at h3; exact Nat.le_trans h1 h3
  | k + 1, a, n => by
    have ih := exp2Tower_add_one_le_iter k a n; unfold exp2Tower
    have h1 : 2 ^ exp2Tower (k + 1) (a * (n + 1)) + 1 <= 2 ^ (exp2Tower (k + 1) (a * (n + 1)) + 1) := by
      rw [Nat.pow_succ, Nat.mul_two]; exact Nat.add_le_add_left (Nat.pow_pos Nat.zero_lt_two) _
    exact Nat.le_trans h1 (Nat.pow_le_pow_right Nat.zero_lt_two ih)

/-- **Theorem 4.8 Counting Tower (`towerCountingModule`):** For any `K >= 1` and constant `a`,
constructs a full `CountingModule` of order `<= K` with capacity `P(n) >= exp2Tower K (a * (n + 1)) + 1`. -/
def towerCountingModule (K a : Nat) (_hK : 1 <= K) : CountingModule :=
  addEqualAndSucc (iterPowModule (K - 1) (prodPowPreModule exp1CountingModule a))

/-- `towerCountingModule K a hK` has order bound `<= K`. -/
theorem towerCountingModule_order_le (K a : Nat) (hK : 1 <= K) : (towerCountingModule K a hK).orderBound <= K := by
  unfold towerCountingModule addEqualAndSucc; dsimp only; rw [iterPowModule_orderBound, prodPowPreModule_orderBound]
  have h1 : exp1CountingModule.orderBound = 1 := rfl; rw [h1, Nat.add_comm, Nat.sub_add_cancel hK]; exact Nat.le_refl K

/-- `towerCountingModule K a hK` satisfies `P(n) >= exp2Tower K (a * (n + 1)) + 1`. -/
theorem towerCountingModule_cap_ge (K a : Nat) (hK : 1 <= K) (n : Nat) :
    exp2Tower K (a * (n + 1)) + 1 <= (towerCountingModule K a hK).P n := by
  unfold towerCountingModule addEqualAndSucc; dsimp only; rw [iterPowModule_P, prodPowPreModule_P]
  have hp : exp1CountingModule.P n = 2 ^ (n + 1) := rfl; rw [hp]
  have hb := exp2Tower_add_one_le_iter (K - 1) a n; rw [Nat.sub_add_cancel hK] at hb; exact hb

/-- Convenience bound for `InEKTime`: `c * exp2Tower K (a * n) + 1 <= (towerCountingModule K (a + c + 1) hK).P n`. -/
theorem towerCountingModule_ek_cap (K a c : Nat) (hK : 1 <= K) (n : Nat) :
    c * exp2Tower K (a * n) + 1 <= (towerCountingModule K (a + c + 1) hK).P n := by
  have hmul := mul_exp2Tower_add_one_le (K - 1) c a n; rw [Nat.sub_add_cancel hK] at hmul
  exact Nat.le_trans hmul (Nat.le_trans (Nat.le_succ _) (towerCountingModule_cap_ge K (a + c + 1) hK n))

end PNP.KopS17
