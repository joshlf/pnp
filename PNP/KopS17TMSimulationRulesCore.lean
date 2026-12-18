/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KopS17HigherCountingModulesCore

/-!
# Turing Machine Simulation Signature and Repaired Figure 2 Rules (Kop & Simonsen 2017, Sec. 4)

Self-contained Lean 4 formalization of the signature, lifted counting-module constructors,
algebraic transition/state representations, and repaired Figure 2 cons-free ATRS rules for
deterministic single-tape Turing machine simulation, from:
- Cynthia Kop and Jakob Grue Simonsen,
  *"Complexity Hierarchies and Higher-order Cons-free Term Rewriting"*,
  *Logical Methods in Computer Science* (LMCS), Vol. 13(3:8), 2017,
  `doi:10.23638/lmcs-13(3:8)2017`, `arXiv:1611.10334`.

## Contents

1. **Simulation Signature and Constructors (`TMSort`, `TMCtor`, `TMOwnDef`, `tmSig`, `tmLift`):**
   - Disjoint embedding of any `CountingModule` alongside tape, state, direction, and transition
     sorts and first-order constructors.
2. **Repaired Figure 2 Rules and Cons-Free Validity (`tmOwnRules`, `tmAllRules`, `tmAllRules_validCF`):**
   - Includes the 9th `statey NA NA NA -> fail` rule, `zero cs p` underflow guard in `statex`,
     `seed cs` at capacity `P(n) >= c * exp2Tower K (a * n) + 1`, and fixed `findanswer` rules,
     together with full `ValidConsFreeATRS` and head-symbol disjointness proofs.
-/

set_option autoImplicit false

namespace PNP.KopS17

open PNP.Huet80AbstractRewritingCore

/-! ## Section 1: Simulation Signature, Constructors, and Counting-Module Lifting -/

/-- Sorts of the Figure 2 TM simulation signature: embedded base sorts plus `state`, `dir`, `trans`. -/
inductive TMSort : Type where
  | base (s : BaseSort) : TMSort
  | state : TMSort
  | dir : TMSort
  | trans : TMSort
  deriving DecidableEq, Repr

/-- Complete finite list of all sorts in `TMSort`. -/
def TMSort.allSorts : List TMSort :=
  [.base .list, .base .symb, .base .bool, .state, .dir, .trans]

/-- Completeness of `TMSort.allSorts`. -/
theorem TMSort.allSorts_complete (s : TMSort) : Membership.mem TMSort.allSorts s := by
  cases s with
  | base b => cases b <;> simp [TMSort.allSorts]
  | state | dir | trans => simp [TMSort.allSorts]

/-- TM-specific first-order constructors (blank, extra tape symbols, states, fail, directions, transitions). -/
inductive TMCtor (M : KopTM) : Type where
  | blank : TMCtor M
  | extraSym (k : Fin (M.numSyms - 3)) : TMCtor M
  | state (q : Fin M.numStates) : TMCtor M
  | fail : TMCtor M
  | dirL : TMCtor M
  | dirR : TMCtor M
  | action : TMCtor M
  | endTr : TMCtor M
  | na : TMCtor M
  deriving DecidableEq

/-- Complete finite enumeration of `TMCtor M`. -/
def TMCtor.allCtors (M : KopTM) : List (TMCtor M) :=
  [.blank, .fail, .dirL, .dirR, .action, .endTr, .na] ++
    (List.finRange (M.numSyms - 3)).map .extraSym ++
    (List.finRange M.numStates).map .state

/-- Completeness of `TMCtor.allCtors`. -/
theorem TMCtor.allCtors_complete (M : KopTM) (c : TMCtor M) :
    Membership.mem (TMCtor.allCtors M) c := by
  unfold TMCtor.allCtors
  cases c with
  | blank | fail | dirL | dirR | action | endTr | na => repeat (apply List.mem_append_left); simp
  | extraSym k =>
    apply List.mem_append_left; apply List.mem_append_right
    exact List.mem_map.mpr (Exists.intro k (And.intro (List.mem_finRange k) rfl))
  | state q =>
    apply List.mem_append_right
    exact List.mem_map.mpr (Exists.intro q (And.intro (List.mem_finRange q) rfl))

/-- Simple types of TM-specific constructors. -/
def tmCtorType (M : KopTM) : TMCtor M -> SType TMSort
  | .blank | .extraSym _ => .base (.base .symb)
  | .state _ | .fail => .base .state
  | .dirL | .dirR => .base .dir
  | .action => .arr (.base (.base .symb)) (.arr (.base .dir) (.arr (.base .state) (.base .trans)))
  | .endTr => .arr (.base .state) (.base .trans)
  | .na => .base .trans

/-- Defined symbols introduced by Figure 2 (`decide`, `findanswer`, `transition`, `state`, `tape`, etc.). -/
inductive TMOwnDef : Type where
  | decide
  | findanswer
  | transition
  | transitionhelp
  | state
  | state0
  | statex
  | statey
  | tape
  | tapex
  | tapey
  | inputtape
  | get
  | ifteState
  | ifteSymb
  | ifteTrans
  deriving DecidableEq, Repr

/-- Complete finite list of `TMOwnDef`. -/
def TMOwnDef.allDefs : List TMOwnDef :=
  [ .decide, .findanswer, .transition, .transitionhelp, .state, .state0, .statex, .statey,
    .tape, .tapex, .tapey, .inputtape, .get, .ifteState, .ifteSymb, .ifteTrans ]

/-- Completeness of `TMOwnDef.allDefs`. -/
theorem TMOwnDef.allDefs_complete (d : TMOwnDef) : Membership.mem TMOwnDef.allDefs d := by
  cases d <;> simp [TMOwnDef.allDefs]

/-- Combined symbol carrier for the TM simulation ATRS over counting module `CM`. -/
inductive TMSym (M : KopTM) (CM : CountingModule) : Type where
  | base (s : BaseSym CM.Def) : TMSym M CM
  | ctor (c : TMCtor M) : TMSym M CM
  | defn (d : TMOwnDef) : TMSym M CM
  deriving DecidableEq

/-- Counting tuple types lifted into `TMSort`. -/
def tmVecTys (CM : CountingModule) : List (SType TMSort) :=
  CM.argTys.map (SType.map TMSort.base)

/-- Type assignment for Figure 2 defined symbols parameterized by `CM.argTys`. -/
def tmDefType (CM : CountingModule) : TMOwnDef -> SType TMSort
  | .decide => .arr (.base (.base .list)) (.base (.base .bool))
  | .findanswer =>
    (.base (.base .list) :: .base .state :: (tmVecTys CM ++ tmVecTys CM)).foldr
      SType.arr (.base (.base .bool))
  | .transition =>
    (.base (.base .list) :: (tmVecTys CM ++ tmVecTys CM)).foldr SType.arr (.base .trans)
  | .transitionhelp => .arr (.base .state) (.arr (.base (.base .symb)) (.base .trans))
  | .state =>
    (.base (.base .list) :: (tmVecTys CM ++ tmVecTys CM)).foldr SType.arr (.base .state)
  | .state0 => (.base (.base .list) :: tmVecTys CM).foldr SType.arr (.base .state)
  | .statex =>
    (.base (.base .list) :: (tmVecTys CM ++ tmVecTys CM)).foldr SType.arr (.base .state)
  | .statey => .arr (.base .trans) (.arr (.base .trans) (.arr (.base .trans) (.base .state)))
  | .tape =>
    (.base (.base .list) :: (tmVecTys CM ++ tmVecTys CM)).foldr SType.arr (.base (.base .symb))
  | .tapex =>
    (.base (.base .list) :: (tmVecTys CM ++ tmVecTys CM)).foldr SType.arr (.base (.base .symb))
  | .tapey =>
    (.base (.base .list) :: (tmVecTys CM ++ tmVecTys CM ++ [.base .trans])).foldr
      SType.arr (.base (.base .symb))
  | .inputtape => (.base (.base .list) :: tmVecTys CM).foldr SType.arr (.base (.base .symb))
  | .get =>
    (.base (.base .list) :: .base (.base .list) :: tmVecTys CM).foldr
      SType.arr (.base (.base .symb))
  | .ifteState => .arr (.base (.base .bool)) (.arr (.base .state) (.arr (.base .state) (.base .state)))
  | .ifteSymb =>
    .arr (.base (.base .bool))
      (.arr (.base (.base .symb)) (.arr (.base (.base .symb)) (.base (.base .symb))))
  | .ifteTrans => .arr (.base (.base .bool)) (.arr (.base .trans) (.arr (.base .trans) (.base .trans)))

/-- Signature of the Figure 2 TM simulation ATRS over `M` and `CM`. -/
abbrev tmSig (M : KopTM) (CM : CountingModule) : Sig where
  SortId := TMSort
  decSort := inferInstance
  Sym := TMSym M CM
  decSym := inferInstance
  symType := fun
    | .base (.ctor c) => SType.map TMSort.base (baseCtorType c)
    | .base (.defn d) => SType.map TMSort.base (CM.defType d)
    | .ctor c => tmCtorType M c
    | .defn d => tmDefType CM d
  isCtor := fun
    | .base (.ctor _) | .ctor _ => true
    | .base (.defn _) | .defn _ => false

/-- Complete finite symbol enumeration for `tmSig M CM`. -/
def tmAllSyms (M : KopTM) (CM : CountingModule) : List (TMSym M CM) :=
  allBaseCtors.map (fun c => TMSym.base (.ctor c)) ++
    CM.allDefs.map (fun d => TMSym.base (.defn d)) ++
    (TMCtor.allCtors M).map .ctor ++
    TMOwnDef.allDefs.map .defn

/-- Completeness of `tmAllSyms M CM`. -/
theorem tmAllSyms_complete (M : KopTM) (CM : CountingModule) (s : TMSym M CM) :
    Membership.mem (tmAllSyms M CM) s := by
  unfold tmAllSyms
  cases s with
  | base b =>
    cases b with
    | ctor c =>
      repeat (apply List.mem_append_left)
      exact List.mem_map.mpr (Exists.intro c (And.intro (allBaseCtors_complete c) rfl))
    | defn d =>
      apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
      exact List.mem_map.mpr (Exists.intro d (And.intro (CM.allDefs_complete d) rfl))
  | ctor c =>
    apply List.mem_append_left; apply List.mem_append_right
    exact List.mem_map.mpr (Exists.intro c (And.intro (TMCtor.allCtors_complete M c) rfl))
  | defn d =>
    apply List.mem_append_right
    exact List.mem_map.mpr (Exists.intro d (And.intro (TMOwnDef.allDefs_complete d) rfl))

/-- Every constructor in `tmSig M CM` has type order `<= 1`. -/
theorem firstOrderCtors_tmSig (M : KopTM) (CM : CountingModule) : FirstOrderCtors (tmSig M CM) := by
  intro s hs
  cases s with
  | base b =>
    cases b with
    | defn _ => cases hs
    | ctor c =>
      change (SType.map TMSort.base (baseCtorType c)).order <= 1
      rw [SType.order_map]; cases c <;> (simp only [baseCtorType, SType.order]; decide)
  | ctor c => change (tmCtorType M c).order <= 1; cases c <;> (simp only [tmCtorType, SType.order]; decide)
  | defn _ => cases hs

/-- Every element of `tmVecTys CM` has `order + 1 <= CM.orderBound`. -/
private theorem tmVecTys_order_lt (CM : CountingModule) {ty : SType TMSort}
    (hty : Membership.mem (tmVecTys CM) ty) : ty.order + 1 <= CM.orderBound := by
  match List.mem_map.mp hty with
  | Exists.intro a (And.intro ha heq) =>
    rw [<- heq, SType.order_map]; exact CM.argTys_order_lt a ha

/-- Every symbol of `tmSig M CM` has type order `<= CM.orderBound`. -/
theorem tmSig_symType_order_le (M : KopTM) (CM : CountingModule) (s : TMSym M CM) :
    ((tmSig M CM).symType s).order <= CM.orderBound := by
  have h1 : 1 <= CM.orderBound := CM.orderBound_pos
  have hvec : forall ty, Membership.mem (tmVecTys CM) ty -> ty.order + 1 <= CM.orderBound :=
    fun _ h => tmVecTys_order_lt CM h
  cases s with
  | base b =>
    cases b with
    | ctor c =>
      change (SType.map TMSort.base (baseCtorType c)).order <= CM.orderBound
      rw [SType.order_map]
      exact Nat.le_trans (by cases c <;> (simp only [baseCtorType, SType.order]; decide)) h1
    | defn d =>
      change (SType.map TMSort.base (CM.defType d)).order <= CM.orderBound
      rw [SType.order_map]; exact CM.defType_order_le d
  | ctor c =>
    change (tmCtorType M c).order <= CM.orderBound
    exact Nat.le_trans (by cases c <;> (simp only [tmCtorType, SType.order]; decide)) h1
  | defn d =>
    change (tmDefType CM d).order <= CM.orderBound
    have har : forall {tys : List (SType TMSort)} {ret : SType TMSort},
        (forall ty, Membership.mem tys ty -> ty.order + 1 <= CM.orderBound) ->
        ret.order <= CM.orderBound -> (tys.foldr SType.arr ret).order <= CM.orderBound :=
      fun ht hr => SType.order_foldr_arr_le_iff.mpr (And.intro hr ht)
    cases d <;> simp only [tmDefType]
    case decide | transitionhelp | statey | ifteState | ifteSymb | ifteTrans => exact h1
    case transition | state | statex | tape | tapex =>
      exact har (fun ty h => by
        rcases List.mem_cons.mp h with rfl | h; exact h1
        rcases List.mem_append.mp h with h | h <;> exact hvec ty h) (Nat.zero_le _)
    case state0 | inputtape =>
      exact har (fun ty h => by rcases List.mem_cons.mp h with rfl | h; exact h1; exact hvec ty h) (Nat.zero_le _)
    case findanswer =>
      exact har (fun ty h => by
        rcases List.mem_cons.mp h with rfl | h; exact h1
        rcases List.mem_cons.mp h with rfl | h; exact h1
        rcases List.mem_append.mp h with h | h <;> exact hvec ty h) (Nat.zero_le _)
    case tapey =>
      exact har (fun ty h => by
        rcases List.mem_cons.mp h with rfl | h; exact h1
        rcases List.mem_append.mp h with h | h
        . rcases List.mem_append.mp h with h | h <;> exact hvec ty h
        . rcases List.mem_cons.mp h with rfl | hn; exact h1; exact False.elim (List.not_mem_nil hn)) (Nat.zero_le _)
    case get =>
      exact har (fun ty h => by
        rcases List.mem_cons.mp h with rfl | h; exact h1
        rcases List.mem_cons.mp h with rfl | h; exact h1; exact hvec ty h) (Nat.zero_le _)

/-- Overall type order of `tmAllSyms M CM` is at most `CM.orderBound`. -/
theorem tmSig_order_le (M : KopTM) (CM : CountingModule) :
    Sig.orderOfSyms (sig := tmSig M CM) (tmAllSyms M CM) <= CM.orderBound := by
  have hgen : forall (syms : List (TMSym M CM)) (acc : Nat), acc <= CM.orderBound ->
      syms.foldl (fun a g => Nat.max a ((tmSig M CM).symType g).order) acc <= CM.orderBound := by
    intro syms; induction syms with
    | nil => intro acc ha; exact ha
    | cons g _ ih => intro acc ha; exact ih _ (Nat.max_le.mpr (And.intro ha (tmSig_symType_order_le M CM g)))
  exact hgen (tmAllSyms M CM) 0 (Nat.zero_le _)

/-- Signature embedding from `CM`'s base signature `mkBaseSig CM.Def CM.defType` into `tmSig M CM`. -/
def tmLift (M : KopTM) (CM : CountingModule) :
    SigLift (mkBaseSig CM.Def CM.defType) (tmSig M CM) where
  mapSort := TMSort.base
  mapSym := TMSym.base
  mapSort_inj := fun _ _ h => by cases h; rfl
  mapSym_inj := fun _ _ h => by cases h; rfl
  symType_map := fun s => by cases s <;> rfl
  isCtor_map := fun s => by cases s <;> rfl

/-! ## Section 2: Tape/State/Transition Value Encoding & Repaired Figure 2 Rules -/

/-- Maps a TM tape symbol `r : Fin M.numSyms` to its constructor in `tmSig M CM`. -/
def tmSymCtor (M : KopTM) (CM : CountingModule) (r : Fin M.numSyms) : TMSym M CM :=
  match r.1, r.2 with
  | 0, _ => .ctor .blank
  | 1, _ => .base (.ctor .cBit0)
  | 2, _ => .base (.ctor .cBit1)
  | k + 3, hk => .ctor (.extraSym (Fin.mk k (Nat.lt_sub_of_add_lt hk)))

/-- `tmSymCtor` is always a constructor. -/
theorem tmSymCtor_isCtor (M : KopTM) (CM : CountingModule) (r : Fin M.numSyms) :
    (tmSig M CM).isCtor (tmSymCtor M CM r) = true := by
  unfold tmSymCtor; match r with | Fin.mk 0 _ | Fin.mk 1 _ | Fin.mk 2 _ | Fin.mk (_ + 3) _ => rfl

/-- `tmSymCtor M CM r` always has base sort `.base (.base .symb)`. -/
theorem tmSymCtor_type (M : KopTM) (CM : CountingModule) (r : Fin M.numSyms) :
    (tmSig M CM).symType (tmSymCtor M CM r) = .base (.base .symb) := by
  unfold tmSymCtor; match r with | Fin.mk 0 _ | Fin.mk 1 _ | Fin.mk 2 _ | Fin.mk (_ + 3) _ => rfl

/-- Injectivity of `tmSymCtor M CM` on `Fin M.numSyms`. -/
theorem tmSymCtor_inj (M : KopTM) (CM : CountingModule) {r1 r2 : Fin M.numSyms}
    (h : tmSymCtor M CM r1 = tmSymCtor M CM r2) : r1 = r2 := by
  unfold tmSymCtor at h
  cases r1 with | mk v1 hv1 => cases r2 with | mk v2 hv2 =>
  match v1, v2 with
  | 0, 0 | 1, 1 | 2, 2 => rfl
  | k1 + 3, k2 + 3 =>
    dsimp only at h; injection h with hc; injection hc with hk
    have hk' := congrArg Fin.val hk; dsimp only at hk'; subst hk'; rfl
  | 0, 1 | 0, 2 | 0, _ + 3 | 1, 0 | 1, 2 | 1, _ + 3
  | 2, 0 | 2, 1 | 2, _ + 3 | _ + 3, 0 | _ + 3, 1 | _ + 3, 2 => cases h

/-- `tmSymCtor` on `M.blankSym` equals `.ctor .blank`. -/
theorem tmSymCtor_blank (M : KopTM) (CM : CountingModule) :
    tmSymCtor M CM M.blankSym = .ctor .blank := rfl

/-- `tmSymCtor` on `M.bitSym b` equals `.base (.ctor (if b then .cBit1 else .cBit0))`. -/
theorem tmSymCtor_bitSym (M : KopTM) (CM : CountingModule) (b : Bool) :
    tmSymCtor M CM (M.bitSym b) = .base (.ctor (if b then .cBit1 else .cBit0)) := by
  cases b <;> rfl

/-- Term wrapper for `tmSymCtor`. -/
def tmSymTerm (M : KopTM) (CM : CountingModule) (r : Fin M.numSyms) : Term (tmSig M CM) :=
  .sym (tmSymCtor M CM r)

/-- `tmSymTerm M CM r` is a data term of sort `.base .symb`. -/
theorem tmSymTerm_isData (M : KopTM) (CM : CountingModule) (r : Fin M.numSyms) :
    IsData (tmSymTerm M CM r) :=
  And.intro (IsPattern.ctor (sig := tmSig M CM) (tmSymCtor M CM r) [] (.base .symb)
    (tmSymCtor_isCtor M CM r)
    (by unfold HasType Term.mkApps Term.typeOf?; exact congrArg some (tmSymCtor_type M CM r))
    (fun _ h => False.elim (List.not_mem_nil h))) rfl

/-- Term constructor for direction `L` or `R`. -/
def tmDirTerm (M : KopTM) (CM : CountingModule) : TMDirection -> Term (tmSig M CM)
  | .L => .sym (.ctor .dirL)
  | .R => .sym (.ctor .dirR)

/-- `tmDirTerm` is a data term. -/
theorem tmDirTerm_isData (M : KopTM) (CM : CountingModule) (d : TMDirection) :
    IsData (tmDirTerm M CM d) := by
  cases d <;> exact And.intro (IsPattern.ctor (sig := tmSig M CM) _ [] .dir rfl rfl
    (fun _ h => False.elim (List.not_mem_nil h))) rfl

/-- Abstract `state`-sorted values (`fail` or `state q`). -/
inductive TMStateVal (M : KopTM) : Type where
  | fail : TMStateVal M
  | st (q : Fin M.numStates) : TMStateVal M
  deriving DecidableEq

/-- Converts `TMStateVal M` to its data term in `tmSig M CM`. -/
def TMStateVal.toTerm {M : KopTM} (CM : CountingModule) : TMStateVal M -> Term (tmSig M CM)
  | .fail => .sym (.ctor .fail)
  | .st q => .sym (.ctor (.state q))

/-- `TMStateVal.toTerm` is always a data term of sort `.state`. -/
theorem TMStateVal.toTerm_isData {M : KopTM} (CM : CountingModule) (v : TMStateVal M) :
    IsData (v.toTerm CM) := by
  cases v <;> exact And.intro (IsPattern.ctor (sig := tmSig M CM) _ [] .state rfl rfl
    (fun _ h => False.elim (List.not_mem_nil h))) rfl

/-- `TMStateVal.toTerm` always has type `.base .state`. -/
theorem TMStateVal.toTerm_hasType {M : KopTM} (CM : CountingModule) (v : TMStateVal M) :
    HasType (v.toTerm CM) (.base .state) := by
  cases v <;> rfl

/-- Injectivity of `TMStateVal.toTerm`. -/
theorem TMStateVal.toTerm_inj {M : KopTM} (CM : CountingModule) {v1 v2 : TMStateVal M}
    (h : v1.toTerm CM = v2.toTerm CM) : v1 = v2 := by
  match v1, v2 with
  | .fail, .fail => rfl
  | .st q1, .st q2 => injection h with hc; injection hc with hq; injection hq with hqq; rw [hqq]
  | .fail, .st _ | .st _, .fail => cases h

/-- Abstract `trans`-sorted values (`NA`, `end q`, `action w d q`). -/
inductive TMTransVal (M : KopTM) : Type where
  | na : TMTransVal M
  | endTr (q : Fin M.numStates) : TMTransVal M
  | act (w : Fin M.numSyms) (d : TMDirection) (q : Fin M.numStates) : TMTransVal M
  deriving DecidableEq

/-- Converts `TMTransVal M` to its data term in `tmSig M CM`. -/
def TMTransVal.toTerm {M : KopTM} (CM : CountingModule) : TMTransVal M -> Term (tmSig M CM)
  | .na => .sym (.ctor .na)
  | .endTr q => Term.mkApps (.sym (.ctor .endTr)) [.sym (.ctor (.state q))]
  | .act w d q => Term.mkApps (.sym (.ctor .action)) [tmSymTerm M CM w, tmDirTerm M CM d, .sym (.ctor (.state q))]

/-- `TMTransVal.toTerm` always has type `.base .trans`. -/
theorem TMTransVal.toTerm_hasType {M : KopTM} (CM : CountingModule) (v : TMTransVal M) :
    HasType (v.toTerm CM) (.base .trans) := by
  cases v with
  | na | endTr _ => rfl
  | act w d q =>
    unfold TMTransVal.toTerm Term.mkApps
    have hw : HasType (tmSymTerm M CM w) (.base (.base .symb)) := by
      unfold tmSymTerm HasType Term.typeOf?; exact congrArg some (tmSymCtor_type M CM w)
    have hd : HasType (tmDirTerm M CM d) (.base .dir) := by cases d <;> rfl
    exact HasType.app (HasType.app (HasType.app rfl hw) hd) rfl

/-- `TMTransVal.toTerm` is always a data term. -/
theorem TMTransVal.toTerm_isData {M : KopTM} (CM : CountingModule) (v : TMTransVal M) :
    IsData (v.toTerm CM) := by
  cases v with
  | na =>
    exact And.intro (IsPattern.ctor (sig := tmSig M CM) (.ctor .na) [] .trans rfl rfl
      (fun _ h => False.elim (List.not_mem_nil h))) rfl
  | endTr q =>
    refine And.intro (IsPattern.ctor (sig := tmSig M CM) (.ctor .endTr) [.sym (.ctor (.state q))]
      .trans rfl rfl (fun p hp => ?_)) rfl
    cases List.mem_cons.mp hp with
    | inl e => subst e; exact (TMStateVal.toTerm_isData CM (.st q)).1
    | inr hn => exact False.elim (List.not_mem_nil hn)
  | act w d q =>
    refine And.intro (IsPattern.ctor (sig := tmSig M CM) (.ctor .action)
      [tmSymTerm M CM w, tmDirTerm M CM d, .sym (.ctor (.state q))] .trans rfl
      (TMTransVal.toTerm_hasType CM (.act w d q)) (fun p hp => ?_)) ?_
    . rcases List.mem_cons.mp hp with rfl | h2; exact (tmSymTerm_isData M CM w).1
      rcases List.mem_cons.mp h2 with rfl | h3; exact (tmDirTerm_isData M CM d).1
      rcases List.mem_cons.mp h3 with rfl | hn; exact (TMStateVal.toTerm_isData CM (.st q)).1
      exact False.elim (List.not_mem_nil hn)
    . unfold TMTransVal.toTerm Term.mkApps Term.vars tmSymTerm; cases d <;> rfl

/-- Injectivity of `TMTransVal.toTerm`. -/
theorem TMTransVal.toTerm_inj {M : KopTM} (CM : CountingModule) {v1 v2 : TMTransVal M}
    (h : v1.toTerm CM = v2.toTerm CM) : v1 = v2 := by
  cases v1 <;> cases v2 <;> unfold TMTransVal.toTerm Term.mkApps at h
  case na.na => rfl
  case endTr.endTr q1 q2 =>
    injection h with _ hs; injection hs with hc; injection hc with hq; injection hq with hqq
    rw [hqq]
  case act.act w1 d1 q1 w2 d2 q2 =>
    injection h with h12 hq; injection h12 with h1 hd; injection h1 with _ hw; injection hw with hwc
    have heqw := tmSymCtor_inj M CM hwc
    have heqd : d1 = d2 := by cases d1 <;> cases d2 <;> first | rfl | cases hd
    injection hq with hqc; injection hqc with hqq; injection hqq with hqf; subst heqw; subst heqd; subst hqf; rfl
  all_goals (try cases h; try (injection h with h1 _; try cases h1; injection h1 with h2 _; cases h2))

/-- Algebraic transition lookup matching `transitionhelp`. -/
def evalTransitionHelp (M : KopTM) (st : TMStateVal M) (sy : Fin M.numSyms) : TMTransVal M :=
  match st with
  | .fail => .na
  | .st q =>
    if decide (q = M.acceptState \/ q = M.rejectState) then .endTr q
    else
      let tr := M.delta q sy
      .act tr.1 tr.2.1 tr.2.2

/-- Algebraic `statey` evaluation matching all 9 Figure 2 rules (including `NA NA NA -> fail`). -/
def evalStatey (M : KopTM) : TMTransVal M -> TMTransVal M -> TMTransVal M -> TMStateVal M
  | .act _ .R q, _, _ => .st q
  | .act _ .L _, _, _ | .endTr _, _, _ => .fail
  | .na, .act _ _ _, _ => .fail
  | .na, .endTr q, _ => .st q
  | .na, .na, .act _ .L q => .st q
  | .na, .na, .act _ .R _ | .na, .na, .endTr _ | .na, .na, .na => .fail

/-- Builds `ifte` rules for a sort `s` in `tmSig M CM`. -/
def tmIfteRules (M : KopTM) (CM : CountingModule) (d : TMOwnDef) (s : TMSort) :
    List (Rule (tmSig M CM)) :=
  let S := tmSig M CM
  let symD : Term S := .sym (.defn d)
  let v0 : Term S := .var (0, .base s)
  let v1 : Term S := .var (1, .base s)
  [ Rule.mk (Term.mkApps symD [.sym (.base (.ctor .cTrue)), v0, v1]) v0,
    Rule.mk (Term.mkApps symD [.sym (.base (.ctor .cFalse)), v0, v1]) v1 ]

/-- Builds `transitionhelp` rules for `M` and `CM`: `fail`, `accept`/`reject`, and all non-halting `(s, r)`. -/
def tmTransitionHelpRules (M : KopTM) (CM : CountingModule) : List (Rule (tmSig M CM)) :=
  let S := tmSig M CM
  let symTH : Term S := .sym (.defn .transitionhelp)
  let v0 : Term S := .var (0, .base (.base .symb))
  let rFail := Rule.mk (Term.mkApps symTH [.sym (.ctor .fail), v0]) (.sym (.ctor .na))
  let rAcc := Rule.mk (Term.mkApps symTH [.sym (.ctor (.state M.acceptState)), v0])
    (TMTransVal.endTr M.acceptState |>.toTerm CM)
  let rRej := Rule.mk (Term.mkApps symTH [.sym (.ctor (.state M.rejectState)), v0])
    (TMTransVal.endTr M.rejectState |>.toTerm CM)
  let nonHalting := (List.finRange M.numStates).filter
    (fun s => !decide (s = M.acceptState) && !decide (s = M.rejectState))
  let rSteps := nonHalting.flatMap fun s =>
    (List.finRange M.numSyms).map fun r =>
      let tr := M.delta s r
      Rule.mk (Term.mkApps symTH [.sym (.ctor (.state s)), tmSymTerm M CM r])
        ((TMTransVal.act tr.1 tr.2.1 tr.2.2).toTerm CM)
  [rFail, rAcc, rRej] ++ rSteps

/-- Builds the 9 `statey` rules of Figure 2, including rule 9 `statey NA NA NA -> fail`. -/
def tmStateyRules (M : KopTM) (CM : CountingModule) : List (Rule (tmSig M CM)) :=
  let S := tmSig M CM
  let symSY : Term S := .sym (.defn .statey)
  let sSymb : SType TMSort := .base (.base .symb)
  let sDir : SType TMSort := .base .dir
  let sState : SType TMSort := .base .state
  let sTrans : SType TMSort := .base .trans
  let act : Term S -> Term S -> Term S -> Term S := fun x d q =>
    Term.mkApps (.sym (.ctor .action)) [x, d, q]
  let endT : Term S -> Term S := fun q => Term.mkApps (.sym (.ctor .endTr)) [q]
  let naT : Term S := .sym (.ctor .na)
  let failT : Term S := .sym (.ctor .fail)
  let dirLT : Term S := .sym (.ctor .dirL)
  let dirRT : Term S := .sym (.ctor .dirR)
  [ Rule.mk (Term.mkApps symSY [act (.var (0, sSymb)) dirRT (.var (1, sState)),
      .var (2, sTrans), .var (3, sTrans)]) (.var (1, sState)),
    Rule.mk (Term.mkApps symSY [act (.var (0, sSymb)) dirLT (.var (1, sState)),
      .var (2, sTrans), .var (3, sTrans)]) failT,
    Rule.mk (Term.mkApps symSY [endT (.var (0, sState)), .var (1, sTrans), .var (2, sTrans)]) failT,
    Rule.mk (Term.mkApps symSY [naT, act (.var (0, sSymb)) (.var (1, sDir)) (.var (2, sState)),
      .var (3, sTrans)]) failT,
    Rule.mk (Term.mkApps symSY [naT, endT (.var (0, sState)), .var (1, sTrans)]) (.var (0, sState)),
    Rule.mk (Term.mkApps symSY [naT, naT, act (.var (0, sSymb)) dirLT (.var (1, sState))])
      (.var (1, sState)),
    Rule.mk (Term.mkApps symSY [naT, naT, act (.var (0, sSymb)) dirRT (.var (1, sState))]) failT,
    Rule.mk (Term.mkApps symSY [naT, naT, endT (.var (0, sState))]) failT,
    Rule.mk (Term.mkApps symSY [naT, naT, naT]) failT ]

/-- The 16 head rules of the repaired Figure 2 TM simulation ATRS. -/
private def tmCoreRules (M : KopTM) (CM : CountingModule) : List (Rule (tmSig M CM)) :=
  let S := tmSig M CM
  let vt := tmVecTys CM
  let a := vt.length
  let sList : SType TMSort := .base (.base .list)
  let sSymb : SType TMSort := .base (.base .symb)
  let sState : SType TMSort := .base .state
  let symD : TMOwnDef -> Term S := fun d => .sym (.defn d)
  let cmD : CM.Def -> Term S := fun d => .sym (.base (.defn d))
  let vCs : Term S := .var (0, sList)
  let nTs : List (Term S) := (mkVars 1 vt).map Term.var
  let pTs : List (Term S) := (mkVars (1 + a) vt).map Term.var
  let getITs : List (Term S) := (mkVars 3 vt).map Term.var
  let zeroCall : List (Term S) -> Term S := fun vec => Term.mkApps (cmD CM.zeroSym) (vCs :: vec)
  let seeds : List (Term S) := List.ofFn fun i : Fin CM.argTys.length =>
    Term.app (cmD (CM.seedSym i)) vCs
  let preds : List (Term S) -> List (Term S) := fun vec =>
    List.ofFn fun i : Fin CM.argTys.length => Term.mkApps (cmD (CM.predSym i)) (vCs :: vec)
  let succs : List (Term S) -> List (Term S) := fun vec =>
    List.ofFn fun i : Fin CM.argTys.length => Term.mkApps (cmD (CM.succSym i)) (vCs :: vec)
  let transCall : List (Term S) -> List (Term S) -> Term S := fun nv pv =>
    Term.mkApps (symD .transition) (vCs :: (nv ++ pv))
  let stateCall : List (Term S) -> List (Term S) -> Term S := fun nv pv =>
    Term.mkApps (symD .state) (vCs :: (nv ++ pv))
  let tapeCall : List (Term S) -> List (Term S) -> Term S := fun nv pv =>
    Term.mkApps (symD .tape) (vCs :: (nv ++ pv))
  let ifteSt : Term S -> Term S -> Term S -> Term S := fun b y z => Term.mkApps (symD .ifteState) [b, y, z]
  let ifteSy : Term S -> Term S -> Term S -> Term S := fun b y z => Term.mkApps (symD .ifteSymb) [b, y, z]
  let ifteTr : Term S -> Term S -> Term S -> Term S := fun b y z => Term.mkApps (symD .ifteTrans) [b, y, z]
  let trActionPat : Term S :=
    Term.mkApps (.sym (.ctor .action)) ((mkVars (1 + 2 * a) [sSymb, .base .dir, sState]).map Term.var)
  let trEndPat : Term S :=
    Term.mkApps (.sym (.ctor .endTr)) ((mkVars (1 + 2 * a) [sState]).map Term.var)
  [ Rule.mk (Term.mkApps (symD .transition) (vCs :: (nTs ++ pTs)))
      (Term.mkApps (symD .transitionhelp) [stateCall nTs pTs, tapeCall nTs pTs]),
    Rule.mk (Term.mkApps (symD .state) (vCs :: (nTs ++ pTs)))
      (ifteSt (zeroCall nTs)
        (Term.mkApps (symD .state0) (vCs :: pTs))
        (Term.mkApps (symD .statex) (vCs :: (preds nTs ++ pTs)))),
    Rule.mk (Term.mkApps (symD .state0) (vCs :: nTs))
      (ifteSt (zeroCall nTs) (.sym (.ctor (.state M.startState))) (.sym (.ctor .fail))),
    Rule.mk (Term.mkApps (symD .statex) (vCs :: (nTs ++ pTs)))
      (Term.mkApps (symD .statey)
        [ ifteTr (zeroCall pTs) (.sym (.ctor .na)) (transCall nTs (preds pTs)),
          transCall nTs pTs,
          transCall nTs (succs pTs) ]),
    Rule.mk (Term.mkApps (symD .tape) (vCs :: (nTs ++ pTs)))
      (ifteSy (zeroCall nTs)
        (Term.mkApps (symD .inputtape) (vCs :: pTs))
        (Term.mkApps (symD .tapex) (vCs :: (preds nTs ++ pTs)))),
    Rule.mk (Term.mkApps (symD .tapex) (vCs :: (nTs ++ pTs)))
      (Term.mkApps (symD .tapey) (vCs :: (nTs ++ pTs ++ [transCall nTs pTs]))),
    Rule.mk (Term.mkApps (symD .tapey) (vCs :: (nTs ++ pTs ++ [trActionPat])))
      (.var (1 + 2 * a, sSymb)),
    Rule.mk (Term.mkApps (symD .tapey) (vCs :: (nTs ++ pTs ++ [.sym (.ctor .na)]))) (tapeCall nTs pTs),
    Rule.mk (Term.mkApps (symD .tapey) (vCs :: (nTs ++ pTs ++ [trEndPat]))) (tapeCall nTs pTs),
    Rule.mk (Term.mkApps (symD .inputtape) (vCs :: nTs))
      (ifteSy (zeroCall nTs) (.sym (.ctor .blank))
        (Term.mkApps (symD .get) (vCs :: vCs :: preds nTs))),
    Rule.mk (Term.mkApps (symD .get) (vCs :: .sym (.base (.ctor .cNil)) :: getITs)) (.sym (.ctor .blank)),
    Rule.mk (Term.mkApps (symD .get)
        (vCs :: Term.mkApps (.sym (.base (.ctor .cCons))) [.var (1, sSymb), .var (2, sList)] :: getITs))
      (ifteSy (zeroCall getITs) (.var (1, sSymb))
        (Term.mkApps (symD .get) (vCs :: .var (2, sList) :: preds getITs))),
    Rule.mk (Term.mkApps (symD .decide) [vCs])
      (Term.mkApps (symD .findanswer) (vCs :: (.sym (.ctor .fail)) :: (seeds ++ seeds))),
    Rule.mk (Term.mkApps (symD .findanswer) (vCs :: (.sym (.ctor .fail)) :: (nTs ++ pTs)))
      (Term.mkApps (symD .findanswer) (vCs :: stateCall nTs pTs :: (nTs ++ preds pTs))),
    Rule.mk (Term.mkApps (symD .findanswer) (vCs :: .sym (.ctor (.state M.acceptState)) :: (nTs ++ pTs)))
      (.sym (.base (.ctor .cTrue))),
    Rule.mk (Term.mkApps (symD .findanswer) (vCs :: .sym (.ctor (.state M.rejectState)) :: (nTs ++ pTs)))
      (.sym (.base (.ctor .cFalse))) ]

/-- Full own-rule list for the repaired Figure 2 TM simulation ATRS. -/
def tmOwnRules (M : KopTM) (CM : CountingModule) : List (Rule (tmSig M CM)) :=
  tmCoreRules M CM ++
    tmIfteRules M CM .ifteState .state ++
    tmIfteRules M CM .ifteSymb (.base .symb) ++
    tmIfteRules M CM .ifteTrans .trans ++
    tmTransitionHelpRules M CM ++
    tmStateyRules M CM

/-- Indexing bound for the 16 core rules at the front of `tmOwnRules`. -/
theorem tmOwn_lt {M : KopTM} {CM : CountingModule} {i : Nat} (hi : i < 16 := by decide) :
    i < (tmOwnRules M CM).length := by
  have hcl : (tmCoreRules M CM).length = 16 := rfl
  unfold tmOwnRules
  simp only [List.length_append, hcl]
  exact Nat.lt_of_lt_of_le hi (Nat.le_trans (Nat.le_add_right ..)
    (Nat.le_trans (Nat.le_add_right ..)
      (Nat.le_trans (Nat.le_add_right ..) (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)))))

/-- Complete rule list of the TM simulation ATRS: `CM.rules` lifted + `tmOwnRules M CM`. -/
def tmAllRules (M : KopTM) (CM : CountingModule) : List (Rule (tmSig M CM)) :=
  CM.rules.map (tmLift M CM).mapRule ++ tmOwnRules M CM

/-! ### Section 2.1: Cons-Free Validity, Allowed Rules, and Disjointness -/

/-- `GoodTerm` for `TMOwnDef` defined symbols. -/
private theorem goodTerm_tmDef {M : KopTM} {CM : CountingModule}
    {vs : List (Var (tmSig M CM))} (d : TMOwnDef) :
    GoodTerm vs (.sym (.defn d) : Term (tmSig M CM)) (tmDefType CM d) :=
  GoodTerm.sym_defn (sig := tmSig M CM) rfl rfl

/-- `GoodTerm` for constructors of nullary sort. -/
private theorem goodTerm_tmNullCtor {M : KopTM} {CM : CountingModule}
    {vs : List (Var (tmSig M CM))} {c : TMSym M CM} {s : TMSort}
    (hc : (tmSig M CM).symType c = .base s) :
    GoodTerm vs (.sym c : Term (tmSig M CM)) (.base s) :=
  GoodTerm.sym_baseCtor (sig := tmSig M CM) hc

/-- General validity builder for pattern rules in `tmSig M CM` whose RHS satisfies `GoodTerm`. -/
private theorem validCF_tmPatternRule_base {M : KopTM} {CM : CountingModule}
    {d : TMOwnDef} {pats : List (Term (tmSig M CM))} {rhs : Term (tmSig M CM)}
    {ret : SType TMSort}
    (hpat : forall p, Membership.mem pats p -> IsPattern p)
    (hnd : NoDup (Term.mkApps (.sym (TMSym.defn d : TMSym M CM)) pats).vars)
    (htyL : HasType (Term.mkApps (.sym (TMSym.defn d : TMSym M CM)) pats) ret)
    (hgood : GoodTerm (Term.mkApps (.sym (TMSym.defn d : TMSym M CM)) pats).vars rhs ret) :
    let rl := Rule.mk (Term.mkApps (.sym (TMSym.defn d : TMSym M CM)) pats) rhs
    rl.Valid /\ rl.IsCtorRule /\ rl.IsLeftLinear /\ rl.IsConsFree :=
  And.intro (And.intro (Exists.intro ret (And.intro htyL hgood.1)) hgood.2.1)
    (And.intro (Exists.intro (.defn d) (Exists.intro pats (And.intro rfl (And.intro rfl hpat))))
      (And.intro hnd (isConsFree_of_onlyBaseCtors (Exists.intro ret hgood.1) hgood.2.2)))

/-- `GoodTerm` for `List.ofFn` of `seedSym i cs`. -/
private theorem goodTerm_seeds {M : KopTM} {CM : CountingModule}
    {vs : List (Var (tmSig M CM))} (hvcs : Membership.mem vs (0, .base (.base .list))) :
    forall i (hi : i < (tmVecTys CM).length),
      GoodTerm vs
        ((List.ofFn fun j : Fin CM.argTys.length =>
          Term.app (.sym (TMSym.base (BaseSym.defn (CM.seedSym j)) : TMSym M CM))
            (.var (0, SType.base (TMSort.base .list))))[i]'(by
            simp only [List.length_ofFn]; simp only [tmVecTys, List.length_map] at hi; exact hi))
        ((tmVecTys CM)[i]'hi) := by
  intro i hi
  have hia : i < CM.argTys.length := by simp only [tmVecTys, List.length_map] at hi; exact hi
  simp only [List.getElem_ofFn, tmVecTys, List.getElem_map]
  have hty : (tmSig M CM).symType (.base (.defn (CM.seedSym (Fin.mk i hia)))) =
      SType.arr (.base (.base .list)) (SType.map TMSort.base (CM.argTys[i]'hia)) := by
    change SType.map TMSort.base (CM.defType (CM.seedSym (Fin.mk i hia))) = _
    rw [CM.seedSym_type (Fin.mk i hia)]; rfl
  exact GoodTerm.app (GoodTerm.sym_defn (sig := tmSig M CM) rfl hty) (GoodTerm.var hvcs)

/-- `GoodTerm` for `preds` or `succs` applied to `vCs :: vec`. -/
private theorem goodTerm_vecOp {M : KopTM} {CM : CountingModule}
    {vs : List (Var (tmSig M CM))} (hvcs : Membership.mem vs (0, .base (.base .list)))
    {vec : List (Term (tmSig M CM))} (hlen : vec.length = (tmVecTys CM).length)
    (hvec : forall j (hj : j < (tmVecTys CM).length),
      GoodTerm vs (vec[j]'(by rw [hlen]; exact hj)) ((tmVecTys CM)[j]'hj))
    (op : Fin CM.argTys.length -> CM.Def)
    (hop : forall j : Fin CM.argTys.length,
      CM.defType (op j) = (.base .list :: CM.argTys).foldr SType.arr (CM.argTys[j.1]'j.2)) :
    forall i (hi : i < (tmVecTys CM).length),
      GoodTerm vs
        ((List.ofFn fun j : Fin CM.argTys.length =>
          Term.mkApps (.sym (TMSym.base (BaseSym.defn (op j)) : TMSym M CM))
            (.var (0, SType.base (TMSort.base .list)) :: vec))[i]'(by
            simp only [List.length_ofFn]; simp only [tmVecTys, List.length_map] at hi; exact hi))
        ((tmVecTys CM)[i]'hi) := by
  intro i hi
  have hia : i < CM.argTys.length := by simp only [tmVecTys, List.length_map] at hi; exact hi
  simp only [List.getElem_ofFn, tmVecTys, List.getElem_map]
  let tys : List (SType (tmSig M CM).SortId) := SType.base (TMSort.base .list) :: tmVecTys CM
  have hty : (tmSig M CM).symType (.base (.defn (op (Fin.mk i hia)))) =
      tys.foldr SType.arr (SType.map TMSort.base (CM.argTys[i]'hia)) := by
    change SType.map TMSort.base (CM.defType (op (Fin.mk i hia))) = _
    rw [hop (Fin.mk i hia), SType.map_foldr_arr]; rfl
  refine GoodTerm.mkApps (tys := tys)
    (GoodTerm.sym_defn (sig := tmSig M CM) rfl hty)
    (by simp only [tys, List.length_cons, hlen]) (fun k hk => ?_)
  cases k with
  | zero => exact GoodTerm.var hvcs
  | succ j =>
    have hj : j < (tmVecTys CM).length := by
      simp only [List.length_cons] at hk; rw [<- hlen]; exact Nat.lt_of_succ_lt_succ hk
    exact hvec j hj

/-- `GoodTerm` for `CM.zeroSym` applied to `vCs :: vec`. -/
private theorem goodTerm_zero {M : KopTM} {CM : CountingModule}
    {vs : List (Var (tmSig M CM))} (hvcs : Membership.mem vs (0, .base (.base .list)))
    {vec : List (Term (tmSig M CM))} (hlen : vec.length = (tmVecTys CM).length)
    (hvec : forall j (hj : j < (tmVecTys CM).length),
      GoodTerm vs (vec[j]'(by rw [hlen]; exact hj)) ((tmVecTys CM)[j]'hj)) :
    GoodTerm vs
      (Term.mkApps (.sym (.base (.defn CM.zeroSym))) (.var (0, .base (.base .list)) :: vec))
      (.base (.base .bool)) := by
  let tys : List (SType (tmSig M CM).SortId) := SType.base (TMSort.base .list) :: tmVecTys CM
  have hty : (tmSig M CM).symType (.base (.defn CM.zeroSym)) =
      tys.foldr SType.arr (.base (.base .bool)) := by
    change SType.map TMSort.base (CM.defType CM.zeroSym) = _
    rw [CM.zeroSym_type, <- SType.foldr_arr_base, SType.map_foldr_arr]; rfl
  refine GoodTerm.mkApps (tys := tys)
    (GoodTerm.sym_defn (sig := tmSig M CM) rfl hty)
    (by simp only [tys, List.length_cons, hlen]) (fun k hk => ?_)
  cases k with
  | zero => exact GoodTerm.var hvcs
  | succ j =>
    have hj : j < (tmVecTys CM).length := by
      simp only [List.length_cons] at hk; rw [<- hlen]; exact Nat.lt_of_succ_lt_succ hk
    exact hvec j hj

/-- Helper: flattening `vars` of `vs.map Term.var` yields `vs`. -/
theorem flatten_vars_map_var {sig : Sig} :
    forall vs : List (Var sig), (vs.map (fun v => (Term.var v).vars)).flatten = vs
  | [] => rfl
  | v :: vs => by
    simp only [List.map_cons, Term.vars, List.flatten_cons, List.cons_append, List.nil_append]
    exact congrArg (fun ys => v :: ys) (flatten_vars_map_var vs)

/-- Helper: flattening `Term.vars` over `vs.map Term.var` yields `vs`. -/
private theorem flatten_map_Term_vars {sig : Sig} (vs : List (Var sig)) :
    (List.map Term.vars (vs.map Term.var)).flatten = vs := by
  rw [List.map_map]; exact flatten_vars_map_var vs

/-- `GoodTerm` for each element of `(mkVars k tys).map Term.var` when `mkVars k tys` is a subset of `vs`. -/
private theorem goodTerm_mkVars_in {sig : Sig} {vs : List (Var sig)}
    {k : Nat} {tys : List (SType sig.SortId)}
    (hsub : forall v, Membership.mem (mkVars k tys) v -> Membership.mem vs v) :
    forall i (hi : i < tys.length),
      GoodTerm vs (((mkVars k tys).map Term.var)[i]'(by rw [List.length_map, mkVars_length]; exact hi))
        (tys[i]'hi) := by
  intro i hi; rw [List.getElem_map]
  have hik : i < (mkVars k tys).length := by rw [mkVars_length]; exact hi
  have hsnd : ((mkVars k tys)[i]'hik).2 = tys[i]'hi := congrArg Prod.snd (getElem_mkVars k tys i hik)
  rw [<- hsnd]; exact GoodTerm.var (hsub _ (List.getElem_mem hik))

/-- Helper: `IsConsFree` when `rl.rhs` is already a data term (`IsData rl.rhs`). -/
private theorem isConsFree_of_isData {sig : Sig} {rl : Rule sig} (hd : IsData rl.rhs) : rl.IsConsFree :=
  fun _ hs _ => Or.inl (hd.of_subterm hs)

/-- Validity of `tmIfteRules M CM d s`. -/
private theorem tmIfteRules_validCF (M : KopTM) (CM : CountingModule) {d : TMOwnDef} {s : TMSort}
    (hd : tmDefType CM d = .arr (.base (.base .bool)) (.arr (.base s) (.arr (.base s) (.base s)))) :
    forall rl, Membership.mem (tmIfteRules M CM d s) rl ->
      rl.Valid /\ rl.IsCtorRule /\ rl.IsLeftLinear /\ rl.IsConsFree := by
  intro rl hrl
  have hnd : NoDup ([(0, .base s), (1, .base s)] : List (Var (tmSig M CM))) :=
    noDup_mkVars 0 [.base s, .base s]
  rcases List.mem_cons.mp hrl with rfl | h2
  . exact validCF_ctorRule (sig := tmSig M CM) (f := .defn d) (c := .base (.ctor .cTrue))
      (sC := .base .bool) rfl rfl rfl (preVs := []) (postVs := [(0, .base s), (1, .base s)])
      (rhs := .var (0, .base s)) (ret := .base s) hd rfl
      (fun v hv => by
        cases List.mem_cons.mp hv with
        | inl e => subst e; exact List.mem_cons_self ..
        | inr hn => exact False.elim (List.not_mem_nil hn))
      hnd True.intro
  . rcases List.mem_cons.mp h2 with rfl | hn
    . exact validCF_ctorRule (sig := tmSig M CM) (f := .defn d) (c := .base (.ctor .cFalse))
        (sC := .base .bool) rfl rfl rfl (preVs := []) (postVs := [(0, .base s), (1, .base s)])
        (rhs := .var (1, .base s)) (ret := .base s) hd rfl
        (fun v hv => by
          cases List.mem_cons.mp hv with
          | inl e => subst e; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          | inr hn => exact False.elim (List.not_mem_nil hn))
        hnd True.intro
    . exact False.elim (List.not_mem_nil hn)

/-- Validity of all rules in `tmTransitionHelpRules M CM`. -/
private theorem tmTransitionHelpRules_validCF (M : KopTM) (CM : CountingModule) :
    forall rl, Membership.mem (tmTransitionHelpRules M CM) rl ->
      rl.Valid /\ rl.IsCtorRule /\ rl.IsLeftLinear /\ rl.IsConsFree := by
  intro rl hrl; unfold tmTransitionHelpRules at hrl
  let S := tmSig M CM; let sSymb : SType TMSort := .base (.base .symb); let v0 : Var S := (0, sSymb)
  have hnd1 : NoDup ([v0] : List (Var S)) := noDup_mkVars 0 [sSymb]
  have htyF : S.symType (.defn .transitionhelp) =
      (List.map Prod.snd ([] : List (Var S)) ++ SType.base .state :: [v0].map Prod.snd).foldr SType.arr
          (.base .trans) := rfl
  have mkHalt : forall q : Fin M.numStates,
      let rlH := Rule.mk (Term.mkApps (.sym (.defn .transitionhelp : TMSym M CM))
        [(.sym (.ctor (.state q)) : Term S), .var v0]) (TMTransVal.endTr q |>.toTerm CM)
      rlH.Valid /\ rlH.IsCtorRule /\ rlH.IsLeftLinear /\ rlH.IsConsFree := fun q => by
    refine And.intro (And.intro (Exists.intro (.base .trans) (And.intro ?_ (TMTransVal.toTerm_hasType CM (.endTr q))))
        (fun _ h => False.elim (nomatch h)))
      (And.intro (Exists.intro (.defn .transitionhelp : TMSym M CM) (Exists.intro [.sym (.ctor (.state q)), .var v0]
          (And.intro rfl (And.intro rfl ?_))))
        (And.intro (by unfold Rule.IsLeftLinear; exact hnd1)
          (isConsFree_of_isData (TMTransVal.toTerm_isData CM (.endTr q)))))
    . exact hasType_mkApps_of_foldr (sig := tmSig M CM) (tys := [SType.base (TMSort.state), sSymb]) rfl rfl
        (fun k hk => by
          cases k with
          | zero => rfl
          | succ j => cases j with
            | zero => rfl
            | succ _ =>
              exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk))))
    . intro p hp; rcases List.mem_cons.mp hp with rfl | h2
      . exact (TMStateVal.toTerm_isData CM (.st q)).1
      . rcases List.mem_cons.mp h2 with rfl | hn; exact IsPattern.var v0; exact False.elim (List.not_mem_nil hn)
  rcases List.mem_append.mp hrl with hhead | hsteps
  . rcases List.mem_cons.mp hhead with rfl | h2
    . exact validCF_ctorRule (sig := S) (f := .defn .transitionhelp) (c := .ctor .fail) (sC := .state)
        rfl rfl rfl (preVs := []) (postVs := [v0]) (rhs := .sym (.ctor .na)) (ret := .base .trans)
        htyF rfl (fun _ h => False.elim (List.not_mem_nil h)) hnd1 (goodTerm_tmNullCtor (vs := [v0]) rfl).2.2
    . rcases List.mem_cons.mp h2 with rfl | h3; exact mkHalt M.acceptState
      rcases List.mem_cons.mp h3 with rfl | hn; exact mkHalt M.rejectState
      exact False.elim (List.not_mem_nil hn)
  . match List.mem_flatMap.mp hsteps with
    | Exists.intro s (And.intro _ hs) => match List.mem_map.mp hs with
      | Exists.intro r (And.intro _ e) =>
        subst e; let tr := M.delta s r
        have hdr := TMTransVal.toTerm_isData CM (.act tr.1 tr.2.1 tr.2.2)
        refine And.intro (And.intro
            (Exists.intro (.base .trans) (And.intro ?_ (TMTransVal.toTerm_hasType CM (.act tr.1 tr.2.1 tr.2.2))))
            (fun _ h => by rw [hdr.2] at h; exact False.elim (List.not_mem_nil h)))
          (And.intro (Exists.intro (.defn .transitionhelp : TMSym M CM)
              (Exists.intro [.sym (.ctor (.state s)), tmSymTerm M CM r]
              (And.intro rfl (And.intro rfl ?_))))
            (And.intro (by unfold Rule.IsLeftLinear; simp only [Term.vars_mkApps, Term.vars,
                tmSymTerm]; exact NoDup.nil)
              (isConsFree_of_isData hdr)))
        . exact hasType_mkApps_of_foldr (sig := tmSig M CM)
            (tys := [SType.base (TMSort.state), sSymb]) rfl rfl (fun k hk => by cases k with
            | zero => rfl
            | succ j => cases j with
              | zero => unfold tmSymTerm HasType Term.typeOf?; exact congrArg some (tmSymCtor_type M CM r)
              | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk))))
        . intro p hp; rcases List.mem_cons.mp hp with rfl | hp2
          . exact (TMStateVal.toTerm_isData CM (.st s)).1
          . rcases List.mem_cons.mp hp2 with rfl | hn
            exact (tmSymTerm_isData M CM r).1
            exact False.elim (List.not_mem_nil hn)

/-- Validity of all 9 rules in `tmStateyRules M CM` (including rule 9 `statey NA NA NA -> fail`). -/
private theorem tmStateyRules_validCF (M : KopTM) (CM : CountingModule) :
    forall rl, Membership.mem (tmStateyRules M CM) rl ->
      rl.Valid /\ rl.IsCtorRule /\ rl.IsLeftLinear /\ rl.IsConsFree := by
  intro rl hrl; let S := tmSig M CM
  let sSymb : SType TMSort := .base (.base .symb); let sDir : SType TMSort := .base .dir
  let sState : SType TMSort := .base .state; let sTrans : SType TMSort := .base .trans
  have hact : forall (x d q : Term S), IsPattern x -> IsPattern d -> IsPattern q ->
      HasType x sSymb -> HasType d sDir -> HasType q sState ->
      IsPattern (Term.mkApps (.sym (.ctor .action : TMSym M CM)) [x, d, q]) /\
      HasType (Term.mkApps (.sym (.ctor .action : TMSym M CM)) [x, d, q]) sTrans := fun x d q px pd pq hx hd hq => by
    have ht : HasType (Term.mkApps (.sym (.ctor .action : TMSym M CM)) [x, d, q]) sTrans :=
      hasType_mkApps_of_foldr (sig := tmSig M CM) (tys := [sSymb, sDir, sState]) rfl rfl (fun k hk => by
        cases k with
        | zero => exact hx
        | succ j => cases j with
          | zero => exact hd
          | succ m => cases m with
            | zero => exact hq
            | succ _ => exact False.elim (Nat.not_lt_zero _
                (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)))))
    refine And.intro (IsPattern.ctor (sig := S) (.ctor .action) [x, d, q] .trans rfl ht (fun p hp => ?_)) ht
    rcases List.mem_cons.mp hp with rfl | h2; exact px
    rcases List.mem_cons.mp h2 with rfl | h3; exact pd
    rcases List.mem_cons.mp h3 with rfl | hn; exact pq; exact False.elim (List.not_mem_nil hn)
  have hend : forall (q : Term S), IsPattern q -> HasType q sState ->
      IsPattern (Term.mkApps (.sym (.ctor .endTr : TMSym M CM)) [q]) /\
      HasType (Term.mkApps (.sym (.ctor .endTr : TMSym M CM)) [q]) sTrans := fun q pq hq => by
    have ht : HasType (Term.mkApps (.sym (.ctor .endTr : TMSym M CM)) [q]) sTrans :=
      hasType_mkApps_of_foldr (sig := tmSig M CM) (tys := [sState]) rfl rfl (fun k hk => by
        cases k with
        | zero => exact hq
        | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hk)))
    refine And.intro (IsPattern.ctor (sig := S) (.ctor .endTr) [q] .trans rfl ht (fun p hp => ?_)) ht
    rcases List.mem_cons.mp hp with rfl | hn; exact pq; exact False.elim (List.not_mem_nil hn)
  have hnaP : IsPattern (.sym (.ctor .na) : Term S) :=
      IsPattern.ctor (sig := S) (.ctor .na) [] .trans rfl rfl (fun _ h => False.elim (List.not_mem_nil h))
  have hdirLP : IsPattern (.sym (.ctor .dirL) : Term S) :=
      IsPattern.ctor (sig := S) (.ctor .dirL) [] .dir rfl rfl (fun _ h => False.elim (List.not_mem_nil h))
  have hdirRP : IsPattern (.sym (.ctor .dirR) : Term S) :=
      IsPattern.ctor (sig := S) (.ctor .dirR) [] .dir rfl rfl (fun _ h => False.elim (List.not_mem_nil h))
  have hsyTy : forall p0 p1 p2 : Term S, HasType p0 sTrans -> HasType p1 sTrans -> HasType p2 sTrans ->
      HasType (Term.mkApps (.sym (.defn .statey : TMSym M CM)) [p0, p1, p2]) sState := fun p0 p1 p2 h0 h1 h2 =>
    hasType_mkApps_of_foldr (sig := tmSig M CM) (tys := [sTrans, sTrans, sTrans]) rfl rfl (fun k hk => by
      cases k with
      | zero => exact h0
      | succ j => cases j with
        | zero => exact h1
        | succ m => cases m with
          | zero => exact h2
          | succ _ => exact False.elim (Nat.not_lt_zero _
              (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)))))
  have hpat3 : forall {p0 p1 p2 : Term S}, IsPattern p0 -> IsPattern p1 -> IsPattern p2 ->
      forall p, Membership.mem [p0, p1, p2] p -> IsPattern p := fun h0 h1 h2 p hp => by
    rcases List.mem_cons.mp hp with rfl | h; exact h0
    rcases List.mem_cons.mp h with rfl | h'; exact h1
    rcases List.mem_cons.mp h' with rfl | hn; exact h2; exact False.elim (List.not_mem_nil hn)
  have hfail : forall vs : List (Var S), GoodTerm vs (.sym (.ctor .fail) : Term S) sState := fun _ =>
      goodTerm_tmNullCtor rfl
  unfold tmStateyRules at hrl
  rcases List.mem_cons.mp hrl with rfl | hrl
  . have pa :=
        hact (.var (0, sSymb)) (.sym (.ctor .dirR)) (.var (1, sState)) (IsPattern.var _) hdirRP
            (IsPattern.var _) rfl rfl rfl
    exact validCF_tmPatternRule_base (hpat3 pa.1 (IsPattern.var _) (IsPattern.var _))
        (noDup_mkVars 0 [sSymb, sState, sTrans, sTrans])
      (hsyTy _ _ _ pa.2 rfl rfl) (GoodTerm.var (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  rcases List.mem_cons.mp hrl with rfl | hrl
  . have pa :=
        hact (.var (0, sSymb)) (.sym (.ctor .dirL)) (.var (1, sState)) (IsPattern.var _) hdirLP
            (IsPattern.var _) rfl rfl rfl
    exact validCF_tmPatternRule_base (hpat3 pa.1 (IsPattern.var _) (IsPattern.var _))
        (noDup_mkVars 0 [sSymb, sState, sTrans, sTrans])
      (hsyTy _ _ _ pa.2 rfl rfl) (hfail _)
  rcases List.mem_cons.mp hrl with rfl | hrl
  . have pe := hend (.var (0, sState)) (IsPattern.var _) rfl
    exact validCF_tmPatternRule_base (hpat3 pe.1 (IsPattern.var _) (IsPattern.var _))
        (noDup_mkVars 0 [sState, sTrans, sTrans])
      (hsyTy _ _ _ pe.2 rfl rfl) (hfail _)
  rcases List.mem_cons.mp hrl with rfl | hrl
  . have pa :=
        hact (.var (0, sSymb)) (.var (1, sDir)) (.var (2, sState)) (IsPattern.var _) (IsPattern.var _)
            (IsPattern.var _) rfl rfl rfl
    exact validCF_tmPatternRule_base (hpat3 hnaP pa.1 (IsPattern.var _)) (noDup_mkVars 0 [sSymb, sDir, sState, sTrans])
      (hsyTy _ _ _ rfl pa.2 rfl) (hfail _)
  rcases List.mem_cons.mp hrl with rfl | hrl
  . have pe := hend (.var (0, sState)) (IsPattern.var _) rfl
    exact validCF_tmPatternRule_base (hpat3 hnaP pe.1 (IsPattern.var _)) (noDup_mkVars 0 [sState, sTrans])
      (hsyTy _ _ _ rfl pe.2 rfl) (GoodTerm.var (List.mem_cons_self ..))
  rcases List.mem_cons.mp hrl with rfl | hrl
  . have pa :=
        hact (.var (0, sSymb)) (.sym (.ctor .dirL)) (.var (1, sState)) (IsPattern.var _) hdirLP
            (IsPattern.var _) rfl rfl rfl
    exact validCF_tmPatternRule_base (hpat3 hnaP hnaP pa.1) (noDup_mkVars 0 [sSymb, sState])
      (hsyTy _ _ _ rfl rfl pa.2) (GoodTerm.var (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  rcases List.mem_cons.mp hrl with rfl | hrl
  . have pa :=
        hact (.var (0, sSymb)) (.sym (.ctor .dirR)) (.var (1, sState)) (IsPattern.var _) hdirRP
            (IsPattern.var _) rfl rfl rfl
    exact validCF_tmPatternRule_base (hpat3 hnaP hnaP pa.1) (noDup_mkVars 0 [sSymb, sState])
      (hsyTy _ _ _ rfl rfl pa.2) (hfail _)
  rcases List.mem_cons.mp hrl with rfl | hrl
  . have pe := hend (.var (0, sState)) (IsPattern.var _) rfl
    exact validCF_tmPatternRule_base (hpat3 hnaP hnaP pe.1) (noDup_mkVars 0 [sState]) (hsyTy _ _ _ rfl rfl pe.2)
        (hfail _)
  rcases List.mem_cons.mp hrl with rfl | hn
  . exact validCF_tmPatternRule_base (hpat3 hnaP hnaP hnaP) NoDup.nil (hsyTy _ _ _ rfl rfl rfl) (hfail _)
  exact False.elim (List.not_mem_nil hn)

/-- Validity of all rules in `tmOwnRules M CM`. -/
theorem tmOwnRules_validCF (M : KopTM) (CM : CountingModule) :
    forall rl, Membership.mem (tmOwnRules M CM) rl ->
      rl.Valid /\ rl.IsCtorRule /\ rl.IsLeftLinear /\ rl.IsConsFree := by
  intro rl hrl; let S := tmSig M CM; let vt := tmVecTys CM; let a := vt.length
  let sList : SType TMSort := .base (.base .list); let sSymb : SType TMSort := .base (.base .symb)
  let sState : SType TMSort := .base .state; let sTrans : SType TMSort := .base .trans
  let vCs : Var S := (0, sList); let nVs : List (Var S) := mkVars 1 vt
  let pVs : List (Var S) := mkVars (1 + a) vt; let getIVs : List (Var S) := mkVars 3 vt
  have hnps : nVs ++ pVs = mkVars 1 (vt ++ vt) := (mkVars_append 1 vt vt).symm
  have hvp : vCs :: (nVs ++ pVs) = mkVars 0 (sList :: (vt ++ vt)) := by rw [hnps]; rfl
  have hvs : vCs :: nVs = mkVars 0 (sList :: vt) := rfl
  have hndPair : NoDup (vCs :: (nVs ++ pVs)) := by rw [hvp]; exact noDup_mkVars 0 _
  have hndSingle : NoDup (vCs :: nVs) := by rw [hvs]; exact noDup_mkVars 0 _
  have hndGet : NoDup (vCs :: getIVs) :=
    NoDup.cons (fun hm => Nat.not_succ_le_zero 0 (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 2)) (mkVars_ge hm)))
        (noDup_mkVars 3 vt)
  have hndGetC : NoDup (vCs :: (1, sSymb) :: (2, sList) :: getIVs) := by
    change NoDup (mkVars 0 (sList :: sSymb :: sList :: vt)); exact noDup_mkVars 0 _
  have hg_n_pair :=
      goodTerm_mkVars_in (vs := vCs :: (nVs ++ pVs)) (fun _ hv => List.mem_cons_of_mem _ (List.mem_append_left _ hv))
  have hg_p_pair :=
      goodTerm_mkVars_in (vs := vCs :: (nVs ++ pVs)) (fun _ hv => List.mem_cons_of_mem _ (List.mem_append_right _ hv))
  have hg_n_single := goodTerm_mkVars_in (vs := vCs :: nVs) (fun _ hv => List.mem_cons_of_mem _ hv)
  have hg_get := goodTerm_mkVars_in (vs := vCs :: getIVs) (fun _ hv => List.mem_cons_of_mem _ hv)
  have hg_getC := goodTerm_mkVars_in (vs := vCs :: (1, sSymb) :: (2, sList) :: getIVs)
    (fun _ hv => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv)))
  have hlenNV : (nVs.map Term.var).length = a := by rw [List.length_map, mkVars_length]
  have hlenPV : (pVs.map Term.var).length = a := by rw [List.length_map, mkVars_length]
  have hlenGet : (getIVs.map Term.var).length = a := by rw [List.length_map, mkVars_length]
  have hlenPred : forall {vec : List (Term S)},
      (List.ofFn fun i : Fin CM.argTys.length =>
          Term.mkApps (.sym (.base (.defn (CM.predSym i)) : TMSym M CM)) (Term.var vCs :: vec)).length = a := by
    intro _; simp only [List.length_ofFn, a, vt, tmVecTys, List.length_map]
  have hlenSucc : forall {vec : List (Term S)},
      (List.ofFn fun i : Fin CM.argTys.length =>
          Term.mkApps (.sym (.base (.defn (CM.succSym i)) : TMSym M CM)) (Term.var vCs :: vec)).length = a := by
    intro _; simp only [List.length_ofFn, a, vt, tmVecTys, List.length_map]
  have hlenSeed : (List.ofFn fun i : Fin CM.argTys.length =>
      Term.app (.sym (.base (.defn (CM.seedSym i)) : TMSym M CM)) (Term.var vCs)).length = a := by
    simp only [List.length_ofFn, a, vt, tmVecTys, List.length_map]
  have hm_pair : Membership.mem (vCs :: (nVs ++ pVs)) vCs := List.mem_cons_self ..
  have hm_single : Membership.mem (vCs :: nVs) vCs := List.mem_cons_self ..
  have hm_getC : Membership.mem (vCs :: (1, sSymb) :: (2, sList) :: getIVs) vCs := List.mem_cons_self ..
  have hsplit : forall {vs : List (Var S)} {nv pv : List (Term S)} (hn : nv.length = a) (hp : pv.length = a)
      (hgn : forall i (hi : i < a), GoodTerm vs (nv[i]'(by rw [hn]; exact hi)) (vt[i]'hi))
      (hgp : forall i (hi : i < a), GoodTerm vs (pv[i]'(by rw [hp]; exact hi)) (vt[i]'hi)),
      forall j (hj : j < a + a), GoodTerm vs ((nv ++ pv)[j]'(by rw [List.length_append, hn, hp]; exact hj))
        ((vt ++ vt)[j]'(by rw [List.length_append]; exact hj)) :=
    fun hn hp hgn hgp j hj => by
      cases Nat.lt_or_ge j a with
      | inl hlt => rw [List.getElem_append_left (by rw [hn]; exact hlt), List.getElem_append_left hlt]; exact hgn j hlt
      | inr hge =>
        rw [List.getElem_append_right (by rw [hn]; exact hge), List.getElem_append_right hge]
        simp only [hn]; exact hgp (j - a) (Nat.sub_lt_left_of_lt_add hge hj)
  have hgt_np : forall {d : TMOwnDef} {ret : SType TMSort}
      (hd : tmDefType CM d = (sList :: (vt ++ vt)).foldr SType.arr ret)
      {vs : List (Var S)} {nv pv : List (Term S)} (hvcs : Membership.mem vs vCs) (hn : nv.length = a)
          (hp : pv.length = a)
      (hgn : forall i (hi : i < a), GoodTerm vs (nv[i]'(by rw [hn]; exact hi)) (vt[i]'hi))
      (hgp : forall i (hi : i < a), GoodTerm vs (pv[i]'(by rw [hp]; exact hi)) (vt[i]'hi)),
      GoodTerm vs (Term.mkApps (.sym (.defn d)) (Term.var vCs :: (nv ++ pv))) ret := by
    intro d ret hd vs nv pv hvcs hn hp hgn hgp
    refine GoodTerm.mkApps (sig := S) (tys := sList :: (vt ++ vt))
      (GoodTerm.sym_defn (sig := S) rfl (by change tmDefType CM d = _; exact hd))
      (by simp [hn, hp, a]) (fun k hk => by
        cases k with
        | zero => exact GoodTerm.var hvcs
        | succ j =>
          exact hsplit hn hp hgn hgp j
            (by simp only [List.length_cons, List.length_append, hn, hp] at hk; exact Nat.lt_of_succ_lt_succ hk))
  have hgt_single : forall {d : TMOwnDef} {ret : SType TMSort}
      (hd : tmDefType CM d = (sList :: vt).foldr SType.arr ret)
      {vs : List (Var S)} {nv : List (Term S)} (hvcs : Membership.mem vs vCs) (hn : nv.length = a)
      (hgn : forall i (hi : i < a), GoodTerm vs (nv[i]'(by rw [hn]; exact hi)) (vt[i]'hi)),
      GoodTerm vs (Term.mkApps (.sym (.defn d)) (Term.var vCs :: nv)) ret := by
    intro d ret hd vs nv hvcs hn hgn
    refine GoodTerm.mkApps (sig := S) (tys := sList :: vt)
      (GoodTerm.sym_defn (sig := S) rfl (by change tmDefType CM d = _; exact hd))
      (by simp [hn, a]) (fun k hk => by
        cases k with
        | zero => exact GoodTerm.var hvcs
        | succ j => exact hgn j (by simp [hn] at hk; exact hk))
  have hgt_get : forall {vs : List (Var S)} {xsT : Term S} {iv : List (Term S)}
      (hvcs : Membership.mem vs vCs) (hxs : GoodTerm vs xsT sList) (hi : iv.length = a)
      (hgi : forall i (hj : i < a), GoodTerm vs (iv[i]'(by rw [hi]; exact hj)) (vt[i]'hj)),
      GoodTerm vs (Term.mkApps (.sym (.defn .get)) (Term.var vCs :: xsT :: iv)) sSymb := fun hvcs hxs hi hgi =>
    GoodTerm.mkApps (sig := S) (tys := sList :: sList :: vt) (goodTerm_tmDef .get) (by simp [hi, a]) (fun k hk => by
      cases k with
      | zero => exact GoodTerm.var hvcs
      | succ j => cases j with
        | zero => exact hxs
        | succ m =>
          exact hgi m
            (by simp only [List.length_cons, hi] at hk; exact Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)))
  have hgt_fa : forall {vs : List (Var S)} {stT : Term S} {nv pv : List (Term S)}
      (hvcs : Membership.mem vs vCs) (hst : GoodTerm vs stT sState) (hn : nv.length = a) (hp : pv.length = a)
      (hgn : forall i (hi : i < a), GoodTerm vs (nv[i]'(by rw [hn]; exact hi)) (vt[i]'hi))
      (hgp : forall i (hi : i < a), GoodTerm vs (pv[i]'(by rw [hp]; exact hi)) (vt[i]'hi)),
      GoodTerm vs (Term.mkApps (.sym (.defn .findanswer)) (Term.var vCs :: stT :: (nv ++ pv))) (.base (.base .bool)) :=
    fun hvcs hst hn hp hgn hgp => GoodTerm.mkApps (sig := S) (tys := sList :: sState :: (vt ++ vt))
      (goodTerm_tmDef .findanswer) (by simp [hn, hp, a]) (fun k hk => by
        cases k with
        | zero => exact GoodTerm.var hvcs
        | succ j => cases j with
          | zero => exact hst
          | succ m =>
            exact hsplit hn hp hgn hgp m (by
              simp only [List.length_cons, List.length_append, hn, hp] at hk
              exact Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)))
  have hmapPair : (vCs :: (nVs ++ pVs)).map Prod.snd = sList :: (vt ++ vt) := by
    simp only [vCs, List.map_cons, List.map_append, nVs, pVs, map_snd_mkVars]
  have hmapSingle : (vCs :: nVs).map Prod.snd = sList :: vt := by
    simp only [vCs, List.map_cons, nVs, map_snd_mkVars]
  unfold tmOwnRules at hrl
  cases List.mem_append.mp hrl with
  | inr hsy => exact tmStateyRules_validCF M CM rl hsy
  | inl h1 => cases List.mem_append.mp h1 with
    | inr hth => exact tmTransitionHelpRules_validCF M CM rl hth
    | inl h2 => cases List.mem_append.mp h2 with
      | inr hitr => exact tmIfteRules_validCF M CM rfl rl hitr
      | inl h3 => cases List.mem_append.mp h3 with
        | inr hisy => exact tmIfteRules_validCF M CM rfl rl hisy
        | inl h4 => cases List.mem_append.mp h4 with
          | inr hist => exact tmIfteRules_validCF M CM rfl rl hist
          | inl hcore =>
  have hvr_pair : forall {d : TMOwnDef} {rhs : Term S} {ret : SType TMSort},
      tmDefType CM d = (sList :: (vt ++ vt)).foldr SType.arr ret ->
      GoodTerm (vCs :: (nVs ++ pVs)) rhs ret ->
      let rlP :=
          Rule.mk (Term.mkApps (.sym (.defn d : TMSym M CM))
              (Term.var vCs :: (nVs.map Term.var ++ pVs.map Term.var))) rhs
      rlP.Valid /\ rlP.IsCtorRule /\ rlP.IsLeftLinear /\ rlP.IsConsFree := fun {d rhs ret} hd hgt => by
    have hv := GoodTerm.toValidCF_varRule (sig := S) (f := .defn d) (vs := vCs :: (nVs ++ pVs)) (ret := ret)
      rfl (by change tmDefType CM d = _; rw [hmapPair]; exact hd) hndPair hgt
    simpa only [List.map_cons, List.map_append] using hv
  unfold tmCoreRules at hcore
  rcases List.mem_cons.mp hcore with rfl | hcore
  . exact hvr_pair (d := .transition) rfl
      (GoodTerm.app (GoodTerm.app (goodTerm_tmDef .transitionhelp)
          (hgt_np (d := .state) rfl hm_pair hlenNV hlenPV hg_n_pair hg_p_pair))
        (hgt_np (d := .tape) rfl hm_pair hlenNV hlenPV hg_n_pair hg_p_pair))
  rcases List.mem_cons.mp hcore with rfl | hcore
  . exact hvr_pair (d := .state) rfl
      (GoodTerm.app (GoodTerm.app (GoodTerm.app (goodTerm_tmDef .ifteState) (goodTerm_zero hm_pair hlenNV hg_n_pair))
        (hgt_single (d := .state0) rfl hm_pair hlenPV hg_p_pair))
        (hgt_np (d := .statex) rfl hm_pair hlenPred hlenPV
            (goodTerm_vecOp hm_pair hlenNV hg_n_pair CM.predSym CM.predSym_type) hg_p_pair))
  rcases List.mem_cons.mp hcore with rfl | hcore
  . exact GoodTerm.toValidCF_varRule (sig := S) (f := .defn .state0) (vs := vCs :: nVs) (ret := sState)
      rfl (by change tmDefType CM .state0 = _; rw [hmapSingle]; rfl) hndSingle
      (GoodTerm.app (GoodTerm.app
          (GoodTerm.app (goodTerm_tmDef .ifteState) (goodTerm_zero hm_single hlenNV hg_n_single))
        (goodTerm_tmNullCtor (vs := vCs :: nVs) (c := .ctor .fail) rfl))
            (goodTerm_tmNullCtor (vs := vCs :: nVs) (c := .ctor .fail) rfl))
  rcases List.mem_cons.mp hcore with rfl | hcore
  . exact hvr_pair (d := .statex) rfl
      (GoodTerm.app (GoodTerm.app (GoodTerm.app (goodTerm_tmDef .statey)
        (GoodTerm.app (GoodTerm.app (GoodTerm.app (goodTerm_tmDef .ifteTrans) (goodTerm_zero hm_pair hlenPV hg_p_pair))
          (goodTerm_tmNullCtor (vs := vCs :: (nVs ++ pVs)) (c := .ctor .na) rfl))
          (hgt_np (d := .transition) rfl hm_pair hlenNV hlenPred hg_n_pair
              (goodTerm_vecOp hm_pair hlenPV hg_p_pair CM.predSym CM.predSym_type))))
        (hgt_np (d := .transition) rfl hm_pair hlenNV hlenPV hg_n_pair hg_p_pair))
        (hgt_np (d := .transition) rfl hm_pair hlenNV hlenSucc hg_n_pair
            (goodTerm_vecOp hm_pair hlenPV hg_p_pair CM.succSym CM.succSym_type)))
  rcases List.mem_cons.mp hcore with rfl | hcore
  . exact hvr_pair (d := .tape) rfl
      (GoodTerm.app (GoodTerm.app (GoodTerm.app (goodTerm_tmDef .ifteSymb) (goodTerm_zero hm_pair hlenNV hg_n_pair))
        (hgt_single (d := .inputtape) rfl hm_pair hlenPV hg_p_pair))
        (hgt_np (d := .tapex) rfl hm_pair hlenPred hlenPV
            (goodTerm_vecOp hm_pair hlenNV hg_n_pair CM.predSym CM.predSym_type) hg_p_pair))
  rcases List.mem_cons.mp hcore with rfl | hcore
  . refine hvr_pair (d := .tapex) rfl ?_
    refine GoodTerm.mkApps (sig := S) (tys := sList :: (vt ++ vt ++ [sTrans])) (goodTerm_tmDef .tapey)
      (by dsimp only [vt]; simp only [List.length_cons, List.length_append, List.length_map, mkVars_length,
          List.length_nil, Nat.zero_add])
      (fun k hk => by
      cases k with
      | zero => exact GoodTerm.var hm_pair
      | succ j =>
        simp only [List.getElem_cons_succ]
        have hj : j < a + a + 1 := by
          dsimp only [a, vt]
          simp only [List.length_cons, List.length_append, List.length_map, mkVars_length, List.length_nil,
              Nat.zero_add] at hk
          exact Nat.lt_of_succ_lt_succ hk
        cases Nat.lt_or_ge j (a + a) with
        | inl hlt =>
          have hlt' : j < (((mkVars 1 vt).map Term.var : List (Term S)) ++
              ((mkVars (1 + a) vt).map Term.var : List (Term S))).length := by
            simp only [List.length_append, List.length_map, mkVars_length, a]; exact hlt
          have hlt_vt : j < (vt ++ vt).length := by simp only [List.length_append]; exact hlt
          rw [List.getElem_append_left hlt', List.getElem_append_left hlt_vt]
          exact hsplit hlenNV hlenPV hg_n_pair hg_p_pair j hlt
        | inr hge =>
          have hge' : (((mkVars 1 vt).map Term.var : List (Term S)) ++
              ((mkVars (1 + a) vt).map Term.var : List (Term S))).length <= j := by
            simp only [List.length_append, List.length_map, mkVars_length, a]; exact hge
          have hge_vt : (vt ++ vt).length <= j := by simp only [List.length_append]; exact hge
          have heq : j - (a + a) = 0 :=
              Nat.le_antisymm (Nat.le_of_lt_succ (Nat.sub_lt_left_of_lt_add hge hj)) (Nat.zero_le _)
          rw [List.getElem_append_right hge', List.getElem_append_right hge_vt]
          simp only [List.length_append, List.length_map, mkVars_length, a, heq, List.getElem_cons_zero]
          exact hgt_np (d := .transition) rfl hm_pair hlenNV hlenPV hg_n_pair hg_p_pair)
  have hactTy : HasType (Term.mkApps (.sym (.ctor .action : TMSym M CM))
      ((mkVars (1 + 2 * a) [sSymb, .base TMSort.dir, sState] : List (Var S)).map Term.var)) sTrans :=
    hasType_mkApps_of_foldr (sig := S) (tys := [sSymb, .base TMSort.dir, sState]) rfl
      (by simp only [List.length_map, mkVars_length]) (fun k hk => by
        cases k with
        | zero => rfl
        | succ j => cases j with
          | zero => rfl
          | succ m => cases m with
            | zero => rfl
            | succ _ => exact False.elim (Nat.not_lt_zero _
                (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)))))
  have hactPat : IsPattern (Term.mkApps (.sym (.ctor .action : TMSym M CM))
      ((mkVars (1 + 2 * a) [sSymb, .base TMSort.dir, sState] : List (Var S)).map Term.var)) :=
    IsPattern.ctor (sig := S) (.ctor .action) _ .trans rfl hactTy
      (fun p hp =>
        match List.mem_map.mp hp with
        | Exists.intro w (And.intro _ e) => by rw [<- e]; exact IsPattern.var w)
  have hendTy : HasType (Term.mkApps (.sym (.ctor .endTr : TMSym M CM))
      ((mkVars (1 + 2 * a) [sState] : List (Var S)).map Term.var)) sTrans :=
    hasType_mkApps_of_foldr (sig := tmSig M CM) (tys := [sState]) rfl
      (by simp only [List.length_map, mkVars_length]) (fun k hk => by
        cases k with
        | zero => rfl
        | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hk)))
  have hendPat : IsPattern (Term.mkApps (.sym (.ctor .endTr : TMSym M CM))
      ((mkVars (1 + 2 * a) [sState] : List (Var S)).map Term.var)) :=
    IsPattern.ctor (sig := S) (.ctor .endTr) _ .trans rfl hendTy
      (fun p hp =>
        match List.mem_map.mp hp with
        | Exists.intro w (And.intro _ e) => by rw [<- e]; exact IsPattern.var w)
  have hnaPat : IsPattern (.sym (.ctor .na) : Term S) :=
    IsPattern.ctor (sig := S) (.ctor .na) [] .trans rfl rfl (fun _ h => False.elim (List.not_mem_nil h))
  have htapey_hty : forall trP : Term S, HasType trP sTrans ->
      HasType (Term.mkApps (.sym (.defn .tapey : TMSym M CM))
        (Term.var vCs :: (nVs.map Term.var ++ pVs.map Term.var ++ [trP]))) sSymb := fun trP htrP =>
    hasType_mkApps_of_foldr (sig := S) (tys := sList :: (vt ++ vt ++ [sTrans])) rfl
      (by simp only [List.length_cons, List.length_append, hlenNV, hlenPV]; rfl) (fun k hk => by
      cases k with
      | zero => rfl
      | succ j =>
        have hj : j < a + a + 1 := by
          simp only [List.length_cons, List.length_append, hlenNV, hlenPV] at hk
          exact Nat.lt_of_succ_lt_succ hk
        cases Nat.lt_or_ge j (a + a) with
        | inl hlt =>
          have hltVt : j < (vt ++ vt).length := by simp only [List.length_append]; exact hlt
          simp only [List.getElem_cons_succ]
          rw [List.getElem_append_left (by simp only [List.length_append, hlenNV, hlenPV]; exact hlt),
            List.getElem_append_left hltVt]
          exact (hsplit hlenNV hlenPV hg_n_pair hg_p_pair j hlt).1
        | inr hge =>
          have hgeVt : (vt ++ vt).length <= j := by simp only [List.length_append]; exact hge
          have heq : j - (a + a) = 0 :=
            Nat.le_antisymm (Nat.le_of_lt_succ (Nat.sub_lt_left_of_lt_add hge hj)) (Nat.zero_le _)
          simp only [List.getElem_cons_succ]
          rw [List.getElem_append_right (by simp only [List.length_append, hlenNV, hlenPV]; exact hge),
            List.getElem_append_right hgeVt]
          simp only [List.length_append, hlenNV, hlenPV, a, heq, List.getElem_cons_zero]
          exact htrP)
  have htapey_vars : forall trP : Term S,
      (Term.mkApps (.sym (.defn .tapey : TMSym M CM))
        (Term.var vCs :: (nVs.map Term.var ++ pVs.map Term.var ++ [trP]))).vars =
      vCs :: (nVs ++ pVs ++ trP.vars) := fun trP => by
    rw [Term.vars_mkApps]
    simp only [Term.vars, List.nil_append, List.map_cons, List.map_nil, List.map_append,
      List.flatten_cons, List.flatten_append, List.flatten_nil, List.append_nil]
    rw [flatten_map_Term_vars nVs, flatten_map_Term_vars pVs, <- List.append_assoc]; rfl
  have htapey_pat : forall {trP : Term S}, IsPattern trP -> forall p,
      Membership.mem (Term.var vCs :: (nVs.map Term.var ++ pVs.map Term.var ++ [trP])) p -> IsPattern p :=
          fun htr p hp => by
    rcases List.mem_cons.mp hp with rfl | h2; exact IsPattern.var _
    rcases List.mem_append.mp h2 with h3 | h4
    . cases List.mem_append.mp h3 with
      | inl hl => match List.mem_map.mp hl with | Exists.intro w (And.intro _ e) => rw [<- e]; exact IsPattern.var w
      | inr hr => match List.mem_map.mp hr with | Exists.intro w (And.intro _ e) => rw [<- e]; exact IsPattern.var w
    . rcases List.mem_cons.mp h4 with rfl | hn; exact htr; exact False.elim (List.not_mem_nil hn)
  have htapey_nd_mk : forall tys : List (SType TMSort),
      vCs :: (nVs ++ pVs ++ mkVars (1 + 2 * a) tys) = mkVars 0 (sList :: (vt ++ vt ++ tys)) := fun tys => by
    have heq2 : 1 + 2 * a = 1 + (vt ++ vt).length := by simp only [List.length_append, a, Nat.two_mul]
    rw [hnps, heq2, <- mkVars_append 1 (vt ++ vt) tys]; rfl
  rcases List.mem_cons.mp hcore with rfl | hcore
  . let trP : Term S := Term.mkApps (.sym (.ctor .action : TMSym M CM))
        ((mkVars (1 + 2 * a) [sSymb, .base TMSort.dir, sState] : List (Var S)).map Term.var)
    have htv : trP.vars = mkVars (1 + 2 * a) [sSymb, .base TMSort.dir, sState] := vars_mkApps_vars ..
    refine validCF_tmPatternRule_base (htapey_pat hactPat)
      (by rw [htapey_vars, htv, htapey_nd_mk]; exact noDup_mkVars 0 _)
      (htapey_hty trP hactTy) (GoodTerm.var ?_)
    rw [htapey_vars, htv]; exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..))
  rcases List.mem_cons.mp hcore with rfl | hcore
  . refine validCF_tmPatternRule_base (htapey_pat hnaPat)
      (by rw [htapey_vars]; simp only [Term.vars, List.append_nil]; exact hndPair)
      (htapey_hty _ rfl) (by
        rw [htapey_vars]; simp only [Term.vars, List.append_nil]
        exact hgt_np (d := .tape) rfl hm_pair hlenNV hlenPV hg_n_pair hg_p_pair)
  rcases List.mem_cons.mp hcore with rfl | hcore
  . let trP : Term S := Term.mkApps (.sym (.ctor .endTr : TMSym M CM))
        ((mkVars (1 + 2 * a) [sState] : List (Var S)).map Term.var)
    have htv : trP.vars = mkVars (1 + 2 * a) [sState] := vars_mkApps_vars ..
    have hsub : forall v, Membership.mem (vCs :: (nVs ++ pVs)) v ->
        Membership.mem (vCs :: (nVs ++ pVs ++ trP.vars)) v :=
      fun v hv => by
        rcases List.mem_cons.mp hv with rfl | h2; exact List.mem_cons_self ..
        exact List.mem_cons_of_mem _ (List.mem_append_left _ h2)
    have hgt := hgt_np (d := .tape) (vs := vCs :: (nVs ++ pVs ++ trP.vars)) rfl (List.mem_cons_self ..) hlenNV hlenPV
      (goodTerm_mkVars_in (fun v hv => hsub v (List.mem_cons_of_mem _ (List.mem_append_left _ hv))))
      (goodTerm_mkVars_in (fun v hv => hsub v (List.mem_cons_of_mem _ (List.mem_append_right _ hv))))
    refine validCF_tmPatternRule_base (htapey_pat hendPat)
      (by rw [htapey_vars, htv, htapey_nd_mk]; exact noDup_mkVars 0 _)
      (htapey_hty trP hendTy) (by rw [htapey_vars]; exact hgt)
  rcases List.mem_cons.mp hcore with rfl | hcore
  . exact GoodTerm.toValidCF_varRule (sig := S) (f := .defn .inputtape) (vs := vCs :: nVs) (ret := sSymb)
      rfl (by change tmDefType CM .inputtape = _; rw [hmapSingle]; rfl) hndSingle
      (GoodTerm.app (GoodTerm.app (GoodTerm.app (goodTerm_tmDef .ifteSymb) (goodTerm_zero hm_single hlenNV hg_n_single))
        (goodTerm_tmNullCtor (vs := vCs :: nVs) rfl))
        (hgt_get hm_single (GoodTerm.var hm_single) hlenPred
            (goodTerm_vecOp hm_single hlenNV hg_n_single CM.predSym CM.predSym_type)))
  rcases List.mem_cons.mp hcore with rfl | hcore
  . have hvarsEq : (Term.mkApps (.sym (.defn .get : TMSym M CM))
        (Term.var vCs :: .sym (.base (.ctor .cNil)) :: getIVs.map Term.var)).vars = vCs :: getIVs := by
      rw [Term.vars_mkApps]; simp only [Term.vars, List.nil_append, List.map_cons, List.flatten_cons]
      rw [flatten_map_Term_vars getIVs]; rfl
    have hnilP : IsPattern (.sym (.base (.ctor .cNil)) : Term S) :=
      IsPattern.ctor (sig := S) (.base (.ctor .cNil)) [] (.base .list) rfl rfl (fun _ h =>
          False.elim (List.not_mem_nil h))
    refine validCF_tmPatternRule_base (fun p hp => ?_) (by rw [hvarsEq]; exact hndGet)
      (hasType_mkApps_of_foldr (sig := S) (tys := sList :: sList :: vt) rfl
        (by simp only [List.length_cons, List.length_map, mkVars_length]; rfl) (fun k hk => by
        cases k with
        | zero => rfl
        | succ j => cases j with
          | zero => rfl
          | succ m => exact (hg_get m (by
              simp only [List.length_cons, List.length_map, mkVars_length] at hk
              exact Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk))).1))
      (by rw [hvarsEq]; exact goodTerm_tmNullCtor (vs := vCs :: getIVs) rfl)
    rcases List.mem_cons.mp hp with rfl | h2; exact IsPattern.var _
    rcases List.mem_cons.mp h2 with rfl | h3; exact hnilP
    match List.mem_map.mp h3 with | Exists.intro _ (And.intro _ e) => rw [<- e]; exact IsPattern.var _
  rcases List.mem_cons.mp hcore with rfl | hcore
  . let consP : Term S := Term.mkApps (.sym (.base (.ctor .cCons) : TMSym M CM)) [.var (1, sSymb), .var (2, sList)]
    have hconsTy : HasType consP sList :=
      hasType_mkApps_of_foldr (sig := S) (tys := [sSymb, sList]) rfl rfl (fun k hk => by
        cases k with
        | zero => rfl
        | succ j => cases j with
          | zero => rfl
          | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk))))
    have hconsP : IsPattern consP := IsPattern.ctor (sig := S) (.base (.ctor .cCons)) _ (.base .list) rfl hconsTy
      (fun p hp => by
        rcases List.mem_cons.mp hp with rfl | h2; exact IsPattern.var _
        rcases List.mem_cons.mp h2 with rfl | hn; exact IsPattern.var _; exact False.elim (List.not_mem_nil hn))
    have hvarsEq : (Term.mkApps (.sym (.defn .get : TMSym M CM)) (Term.var vCs :: consP :: getIVs.map Term.var)).vars =
        vCs :: (1, sSymb) :: (2, sList) :: getIVs := by
      rw [Term.vars_mkApps]; simp only [Term.vars, List.nil_append, List.map_cons, List.flatten_cons]
      rw [flatten_map_Term_vars getIVs]; rfl
    refine validCF_tmPatternRule_base (fun p hp => ?_) (by rw [hvarsEq]; exact hndGetC)
      (hasType_mkApps_of_foldr (sig := S) (tys := sList :: sList :: vt) rfl
        (by simp only [List.length_cons, List.length_map, mkVars_length]; rfl) (fun k hk => by
        cases k with
        | zero => rfl
        | succ j => cases j with
          | zero => exact hconsTy
          | succ m => exact (hg_get m (by
              simp only [List.length_cons, List.length_map, mkVars_length] at hk
              exact Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk))).1))
      (by rw [hvarsEq]; exact GoodTerm.app (GoodTerm.app (GoodTerm.app (goodTerm_tmDef .ifteSymb)
            (goodTerm_zero hm_getC hlenGet hg_getC))
            (GoodTerm.var (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
            (hgt_get hm_getC (GoodTerm.var (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
              hlenPred (goodTerm_vecOp hm_getC hlenGet hg_getC CM.predSym CM.predSym_type)))
    . rcases List.mem_cons.mp hp with rfl | h2; exact IsPattern.var _
      rcases List.mem_cons.mp h2 with rfl | h3; exact hconsP
      match List.mem_map.mp h3 with | Exists.intro _ (And.intro _ e) => rw [<- e]; exact IsPattern.var _
  rcases List.mem_cons.mp hcore with rfl | hcore
  . exact GoodTerm.toValidCF_varRule (sig := S) (f := .defn .decide) (vs := [vCs]) (ret := .base (.base .bool))
      rfl rfl (noDup_mkVars 0 [sList])
      (hgt_fa (List.mem_cons_self ..) (goodTerm_tmNullCtor rfl) hlenSeed hlenSeed
        (goodTerm_seeds (List.mem_cons_self ..)) (goodTerm_seeds (List.mem_cons_self ..)))
  have hfa_hty : forall stP : Term S, HasType stP sState ->
      HasType (Term.mkApps (.sym (.defn .findanswer : TMSym M CM))
        (Term.var vCs :: stP :: (nVs.map Term.var ++ pVs.map Term.var))) (.base (.base .bool)) :=
    fun stP hstP => hasType_mkApps_of_foldr (sig := S) (tys := sList :: sState :: (vt ++ vt)) rfl
      (by simp only [List.length_cons, List.length_append, hlenNV, hlenPV]; rfl) (fun k hk => by
      cases k with
      | zero => rfl
      | succ j => cases j with
        | zero => exact hstP
        | succ m => exact (hsplit hlenNV hlenPV hg_n_pair hg_p_pair m (by
            simp only [List.length_cons, List.length_append, hlenNV, hlenPV] at hk
            exact Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk))).1)
  have hfa_vars : forall {stP : Term S}, stP.vars = [] ->
      (Term.mkApps (.sym (.defn .findanswer : TMSym M CM))
        (Term.var vCs :: stP :: (nVs.map Term.var ++ pVs.map Term.var))).vars = vCs :: (nVs ++ pVs) := fun hstv => by
    rw [Term.vars_mkApps]
    simp only [Term.vars, List.nil_append, List.map_cons, List.map_append, List.flatten_cons, List.flatten_append, hstv]
    rw [flatten_map_Term_vars nVs, flatten_map_Term_vars pVs]; rfl
  have hfa_pat : forall {stP : Term S}, IsPattern stP -> forall p,
      Membership.mem (Term.var vCs :: stP :: (nVs.map Term.var ++ pVs.map Term.var)) p -> IsPattern p :=
          fun hst p hp => by
    rcases List.mem_cons.mp hp with rfl | h2; exact IsPattern.var _
    rcases List.mem_cons.mp h2 with rfl | h3; exact hst
    cases List.mem_append.mp h3 with
    | inl hl => match List.mem_map.mp hl with | Exists.intro w (And.intro _ e) => rw [<- e]; exact IsPattern.var w
    | inr hr => match List.mem_map.mp hr with | Exists.intro w (And.intro _ e) => rw [<- e]; exact IsPattern.var w
  rcases List.mem_cons.mp hcore with rfl | hcore
  . refine validCF_tmPatternRule_base (hfa_pat (TMStateVal.toTerm_isData CM .fail).1)
      (by rw [hfa_vars (stP := .sym (.ctor .fail)) rfl]; exact hndPair) (hfa_hty _ rfl) (by
        rw [hfa_vars (stP := .sym (.ctor .fail)) rfl]
        exact hgt_fa hm_pair (hgt_np
            (d := .state) rfl hm_pair hlenNV hlenPV hg_n_pair hg_p_pair) hlenNV hlenPred hg_n_pair
          (goodTerm_vecOp hm_pair hlenPV hg_p_pair CM.predSym CM.predSym_type))
  rcases List.mem_cons.mp hcore with rfl | hcore
  . exact validCF_tmPatternRule_base (hfa_pat (TMStateVal.toTerm_isData CM (.st M.acceptState)).1)
      (by rw [hfa_vars (stP := .sym (.ctor (.state M.acceptState))) rfl]; exact hndPair) (hfa_hty _ rfl)
      (by
        rw [hfa_vars (stP := .sym (.ctor (.state M.acceptState))) rfl]
        exact goodTerm_tmNullCtor (vs := vCs :: (nVs ++ pVs)) rfl)
  rcases List.mem_cons.mp hcore with rfl | hn
  . exact validCF_tmPatternRule_base (hfa_pat (TMStateVal.toTerm_isData CM (.st M.rejectState)).1)
      (by rw [hfa_vars (stP := .sym (.ctor (.state M.rejectState))) rfl]; exact hndPair) (hfa_hty _ rfl)
      (by
        rw [hfa_vars (stP := .sym (.ctor (.state M.rejectState))) rfl]
        exact goodTerm_tmNullCtor (vs := vCs :: (nVs ++ pVs)) rfl)
  exact False.elim (List.not_mem_nil hn)

/-- Every rule in `tmAllRules M CM` is valid left-linear constructor cons-free. -/
theorem tmAllRules_validCF (M : KopTM) (CM : CountingModule) :
    ValidConsFreeATRS (FinATRS.mk (tmAllRules M CM)).toRuleSet := by
  intro rl hrl; unfold FinATRS.toRuleSet tmAllRules at hrl
  cases List.mem_append.mp hrl with
  | inl h1 =>
    match List.mem_map.mp h1 with
    | Exists.intro r0 (And.intro hr0 heq) => rw [<- heq]; exact (tmLift M CM).validConsFree_mapRule (CM.validCF r0 hr0)
  | inr h2 => exact tmOwnRules_validCF M CM rl h2

/-- Every rule in `tmOwnRules M CM` has a `.defn` head symbol on its LHS. -/
private theorem tmOwnRules_head_defn {M : KopTM} {CM : CountingModule} {rl : Rule (tmSig M CM)}
    (hrl : Membership.mem (tmOwnRules M CM) rl) : Exists fun d : TMOwnDef => rl.lhs.head = .sym (.defn d) := by
  unfold tmOwnRules at hrl
  cases List.mem_append.mp hrl with
  | inr hsy =>
    unfold tmStateyRules at hsy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsy
    rcases hsy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Exists.intro .statey (by simp only [Term.head_mkApps, Term.head])
  | inl h1 => cases List.mem_append.mp h1 with
    | inr hth =>
      unfold tmTransitionHelpRules at hth
      cases List.mem_append.mp hth with
      | inl hh =>
        rcases List.mem_cons.mp hh with rfl | h2
        exact Exists.intro .transitionhelp (by simp only [Term.head_mkApps, Term.head])
        rcases List.mem_cons.mp h2 with rfl | h3
        exact Exists.intro .transitionhelp (by simp only [Term.head_mkApps, Term.head])
        rcases List.mem_cons.mp h3 with rfl | hn
        exact Exists.intro .transitionhelp (by simp only [Term.head_mkApps, Term.head])
        exact False.elim (List.not_mem_nil hn)
      | inr hs => match List.mem_flatMap.mp hs with
        | Exists.intro _ (And.intro _ hm) => match List.mem_map.mp hm with
          | Exists.intro _ (And.intro _ e) =>
            rw [<- e]; exact Exists.intro .transitionhelp (by simp only [Term.head_mkApps, Term.head])
    | inl h2 => cases List.mem_append.mp h2 with
      | inr hitr =>
        rcases List.mem_cons.mp hitr with rfl | hn
        exact Exists.intro .ifteTrans (by simp only [Term.head_mkApps, Term.head])
        rcases List.mem_cons.mp hn with rfl | hn2
        exact Exists.intro .ifteTrans (by simp only [Term.head_mkApps, Term.head])
        exact False.elim (List.not_mem_nil hn2)
      | inl h3 => cases List.mem_append.mp h3 with
        | inr hisy =>
          rcases List.mem_cons.mp hisy with rfl | hn
          exact Exists.intro .ifteSymb (by simp only [Term.head_mkApps, Term.head])
          rcases List.mem_cons.mp hn with rfl | hn2
          exact Exists.intro .ifteSymb (by simp only [Term.head_mkApps, Term.head])
          exact False.elim (List.not_mem_nil hn2)
        | inl h4 => cases List.mem_append.mp h4 with
          | inr hist =>
            rcases List.mem_cons.mp hist with rfl | hn
            exact Exists.intro .ifteState (by simp only [Term.head_mkApps, Term.head])
            rcases List.mem_cons.mp hn with rfl | hn2
            exact Exists.intro .ifteState (by simp only [Term.head_mkApps, Term.head])
            exact False.elim (List.not_mem_nil hn2)
          | inl hcore =>
            unfold tmCoreRules at hcore; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcore
            rcases hcore with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl <;>
              exact Exists.intro _ (by simp only [Term.head_mkApps, Term.head]; rfl)

/-- Disjointness of `tmLift M CM` inside `tmAllRules M CM`. -/
theorem tmLift_extendsDisjoint (M : KopTM) (CM : CountingModule) :
    ExtendsDisjoint (tmLift M CM) (FinATRS.mk CM.rules).toRuleSet (FinATRS.mk (tmAllRules M CM)).toRuleSet := by
  refine extendsDisjoint_append_left (tmLift M CM) CM.rules (tmOwnRules M CM)
    (fun rl hrl => (tmAllRules_validCF M CM rl hrl).2.1) (fun rl hrl _ _ heq => ?_)
  match tmOwnRules_head_defn hrl with | Exists.intro _ hd => rw [hd] at heq; cases heq

/-- Exact allowed rule(s) in `tmOwnRules M CM` for each `TMOwnDef` head symbol. -/
def TMAllowed (M : KopTM) (CM : CountingModule) (rl : Rule (tmSig M CM)) : TMOwnDef -> Prop
  | .transition => rl = (tmOwnRules M CM)[0]'tmOwn_lt
  | .state => rl = (tmOwnRules M CM)[1]'tmOwn_lt
  | .state0 => rl = (tmOwnRules M CM)[2]'tmOwn_lt
  | .statex => rl = (tmOwnRules M CM)[3]'tmOwn_lt
  | .tape => rl = (tmOwnRules M CM)[4]'tmOwn_lt
  | .tapex => rl = (tmOwnRules M CM)[5]'tmOwn_lt
  | .tapey => rl = (tmOwnRules M CM)[6]'tmOwn_lt \/ rl = (tmOwnRules M CM)[7]'tmOwn_lt \/
      rl = (tmOwnRules M CM)[8]'tmOwn_lt
  | .inputtape => rl = (tmOwnRules M CM)[9]'tmOwn_lt
  | .get => rl = (tmOwnRules M CM)[10]'tmOwn_lt \/ rl = (tmOwnRules M CM)[11]'tmOwn_lt
  | .decide => rl = (tmOwnRules M CM)[12]'tmOwn_lt
  | .findanswer => rl = (tmOwnRules M CM)[13]'tmOwn_lt \/ rl = (tmOwnRules M CM)[14]'tmOwn_lt \/
      rl = (tmOwnRules M CM)[15]'tmOwn_lt
  | .ifteState => Membership.mem (tmIfteRules M CM .ifteState .state) rl
  | .ifteSymb => Membership.mem (tmIfteRules M CM .ifteSymb (.base .symb)) rl
  | .ifteTrans => Membership.mem (tmIfteRules M CM .ifteTrans .trans) rl
  | .transitionhelp => Membership.mem (tmTransitionHelpRules M CM) rl
  | .statey => Membership.mem (tmStateyRules M CM) rl

/-- Classifies any `tmAllRules M CM` rule matching `.defn d` via `TMAllowed`. -/
theorem tmOwn_allowed_of_mem {M : KopTM} {CM : CountingModule} {d : TMOwnDef}
    {pats : List (Term (tmSig M CM))} {rhs : Term (tmSig M CM)}
    (hm : (FinATRS.mk (tmAllRules M CM)).toRuleSet (Rule.mk (Term.mkApps (.sym (.defn d : TMSym M CM)) pats) rhs)) :
    TMAllowed M CM (Rule.mk (Term.mkApps (.sym (.defn d : TMSym M CM)) pats) rhs) d := by
  have hown : Membership.mem (tmOwnRules M CM) (Rule.mk (Term.mkApps (.sym (.defn d : TMSym M CM)) pats) rhs) := by
    unfold FinATRS.toRuleSet tmAllRules at hm
    cases List.mem_append.mp hm with
    | inr h2 => exact h2
    | inl h1 =>
      match List.mem_map.mp h1 with
      | Exists.intro r0 (And.intro hr0 heq) =>
        match (CM.validCF r0 hr0).2.1 with
        | Exists.intro _ (Exists.intro _ (And.intro _ (And.intro hl0 _))) =>
          have hl := congrArg Rule.lhs heq; unfold SigLift.mapRule at hl
          rw [hl0, (tmLift M CM).mapTerm_mkApps] at hl
          have hh := (Term.mkApps_sym_inj hl).1; cases hh
  have hhd_eq : forall {d0 : TMOwnDef} {ps0 : List (Term (tmSig M CM))} {r0 : Term (tmSig M CM)},
      Rule.mk (Term.mkApps (.sym (.defn d : TMSym M CM)) pats) rhs =
        Rule.mk (Term.mkApps (.sym (.defn d0 : TMSym M CM)) ps0) r0 ->
      d = d0 := fun e => by injection e with hl _; have hh := (Term.mkApps_sym_inj hl).1; injection hh
  unfold tmOwnRules at hown
  cases List.mem_append.mp hown with
  | inr hsy =>
    have hcp := hsy; unfold tmStateyRules at hsy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsy
    rcases hsy with e | e | e | e | e | e | e | e | e <;> (have hd := hhd_eq e; subst hd; exact hcp)
  | inl h1 => cases List.mem_append.mp h1 with
    | inr hth =>
      have hcp := hth; unfold tmTransitionHelpRules at hth
      rcases List.mem_append.mp hth with hh | hs
      . rcases List.mem_cons.mp hh with e | hh2; have hd := hhd_eq e; subst hd; exact hcp
        rcases List.mem_cons.mp hh2 with e | hh3; have hd := hhd_eq e; subst hd; exact hcp
        rcases List.mem_cons.mp hh3 with e | hn
        have hd := hhd_eq e; subst hd; exact hcp
        exact False.elim (List.not_mem_nil hn)
      . match List.mem_flatMap.mp hs with
        | Exists.intro _ (And.intro _ hm0) => match List.mem_map.mp hm0 with
          | Exists.intro _ (And.intro _ e) => have hd := hhd_eq e.symm; subst hd; exact hcp
    | inl h2 => cases List.mem_append.mp h2 with
      | inr hitr =>
        have hcp := hitr; rcases List.mem_cons.mp hitr with e | h2'
        . have hd := hhd_eq e; subst hd; exact hcp
        . rcases List.mem_cons.mp h2' with e | hn
          have hd := hhd_eq e; subst hd; exact hcp
          exact False.elim (List.not_mem_nil hn)
      | inl h3 => cases List.mem_append.mp h3 with
        | inr hisy =>
          have hcp := hisy; rcases List.mem_cons.mp hisy with e | h2'
          . have hd := hhd_eq e; subst hd; exact hcp
          . rcases List.mem_cons.mp h2' with e | hn
            have hd := hhd_eq e; subst hd; exact hcp
            exact False.elim (List.not_mem_nil hn)
        | inl h4 => cases List.mem_append.mp h4 with
          | inr hist =>
            have hcp := hist; rcases List.mem_cons.mp hist with e | h2'
            . have hd := hhd_eq e; subst hd; exact hcp
            . rcases List.mem_cons.mp h2' with e | hn
              have hd := hhd_eq e; subst hd; exact hcp
              exact False.elim (List.not_mem_nil hn)
          | inl hcore =>
            unfold tmCoreRules at hcore
            rcases List.mem_cons.mp hcore with e | hcore; have hd := hhd_eq e; subst hd; exact e
            rcases List.mem_cons.mp hcore with e | hcore; have hd := hhd_eq e; subst hd; exact e
            rcases List.mem_cons.mp hcore with e | hcore; have hd := hhd_eq e; subst hd; exact e
            rcases List.mem_cons.mp hcore with e | hcore; have hd := hhd_eq e; subst hd; exact e
            rcases List.mem_cons.mp hcore with e | hcore; have hd := hhd_eq e; subst hd; exact e
            rcases List.mem_cons.mp hcore with e | hcore; have hd := hhd_eq e; subst hd; exact e
            rcases List.mem_cons.mp hcore with e | hcore; have hd := hhd_eq e; subst hd; exact Or.inl e
            rcases List.mem_cons.mp hcore with e | hcore; have hd := hhd_eq e; subst hd; exact Or.inr (Or.inl e)
            rcases List.mem_cons.mp hcore with e | hcore; have hd := hhd_eq e; subst hd; exact Or.inr (Or.inr e)
            rcases List.mem_cons.mp hcore with e | hcore; have hd := hhd_eq e; subst hd; exact e
            rcases List.mem_cons.mp hcore with e | hcore; have hd := hhd_eq e; subst hd; exact Or.inl e
            rcases List.mem_cons.mp hcore with e | hcore; have hd := hhd_eq e; subst hd; exact Or.inr e
            rcases List.mem_cons.mp hcore with e | hcore; have hd := hhd_eq e; subst hd; exact e
            rcases List.mem_cons.mp hcore with e | hcore; have hd := hhd_eq e; subst hd; exact Or.inl e
            rcases List.mem_cons.mp hcore with e | hcore; have hd := hhd_eq e; subst hd; exact Or.inr (Or.inl e)
            rcases List.mem_cons.mp hcore with e | hn; have hd := hhd_eq e; subst hd; exact Or.inr (Or.inr e)
            exact False.elim (List.not_mem_nil hn)


end PNP.KopS17
