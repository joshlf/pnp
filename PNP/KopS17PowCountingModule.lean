/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KopS17ProdCountingModule

/-!
# Power Counting Module (Kop & Simonsen 2017, Lemma 4.5)

Self-contained core Lean 4 formalization of the higher-order exponential counting module
combinator from:
- Cynthia Kop and Jakob Grue Simonsen,
  *"Complexity Hierarchies and Higher-order Cons-free Term Rewriting"*,
  *Logical Methods in Computer Science* (LMCS), Vol. 13(3:8), 2017,
  `doi:10.23638/lmcs-13(3:8)2017`, `arXiv:1611.10334`.

## Contents

1. **Big-Endian Bitvector Semantics (`bitSum`, `flipAt`):**
   - Arithmetic lemmas connecting `bitSum N b` and `flipAt` for decrementing binary counters.
2. **Power Counting Module (`powCountingModule`, Lemma 4.5):**
   - Higher-order `(fun n => 2 ^ M.P n)`-counting module of order `M.orderBound + 1` using
     characteristic boolean functions `F : vec_M -> bool`, enforcing the 3-argument
     `predtest cs (zero cs F) F` dispatch matching its two branch rules.
-/

set_option autoImplicit false

namespace PNP.KopS17

open PNP.Huet80AbstractRewritingCore

/-! ## Section 2: Power Counting Module `powCountingModule` (Lemma 4.5) -/

/-- Value of a length-`N` big-endian bitvector `b : Nat -> Bool` (`b 0` is MSB `2^(N-1)`). -/
def bitSum : Nat -> (Nat -> Bool) -> Nat
  | 0, _ => 0
  | n + 1, b => bitSum n b * 2 + (if b n then 1 else 0)

/-- Flips bit `k` of a boolean sequence `b : Nat -> Bool`. -/
def flipAt (k : Nat) (b : Nat -> Bool) : Nat -> Bool := fun i => if i = k then !b i else b i

/-- Upper bound `bitSum N b < 2 ^ N`. -/
theorem bitSum_lt_two_pow : forall (N : Nat) (b : Nat -> Bool), bitSum N b < 2 ^ N
  | 0, _ => Nat.zero_lt_one
  | n + 1, b => by
    have ih := bitSum_lt_two_pow n b
    unfold bitSum; rw [Nat.pow_succ]
    have hb : (if b n then 1 else 0) < 2 := by cases b n <;> simp
    calc bitSum n b * 2 + (if b n then 1 else 0)
      _ < bitSum n b * 2 + 2 := Nat.add_lt_add_left hb _
      _ = (bitSum n b + 1) * 2 := by rw [Nat.add_mul, Nat.one_mul]
      _ <= 2 ^ n * 2 := Nat.mul_le_mul_right 2 ih

/-- Extensionality of `bitSum N` on indices `< N`. -/
theorem bitSum_congr : forall (N : Nat) {b1 b2 : Nat -> Bool},
    (forall i, i < N -> b1 i = b2 i) -> bitSum N b1 = bitSum N b2
  | 0, _, _, _ => rfl
  | n + 1, b1, b2, h => by
    unfold bitSum
    rw [bitSum_congr n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

/-- All-`true` bitvector has `bitSum N = 2 ^ N - 1`. -/
theorem bitSum_all_true : forall N : Nat, bitSum N (fun _ => true) = 2 ^ N - 1
  | 0 => rfl
  | n + 1 => by
    unfold bitSum; rw [bitSum_all_true n, Nat.pow_succ]
    have hpow : 1 <= 2 ^ n := Nat.pow_pos Nat.zero_lt_two
    cases hp : 2 ^ n with
    | zero => rw [hp] at hpow; cases hpow
    | succ m =>
      change m * 2 + 1 = (m + 1) * 2 - 1
      rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_assoc (Nat.zero_lt_succ 1)]

/-- `bitSum N b = 0` iff `b i = false` for all `i < N`. -/
theorem bitSum_eq_zero_iff : forall (N : Nat) (b : Nat -> Bool),
    bitSum N b = 0 <-> (forall i, i < N -> b i = false)
  | 0, _ => Iff.intro (fun _ _ hi => False.elim (Nat.not_lt_zero _ hi)) (fun _ => rfl)
  | n + 1, b => by
    have ih := bitSum_eq_zero_iff n b
    constructor
    . intro hz i hi
      unfold bitSum at hz
      have h1 : bitSum n b * 2 = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hz))
      have h2 : (if b n then 1 else 0) = 0 := by rw [h1, Nat.zero_add] at hz; exact hz
      have hb0 : bitSum n b = 0 := by
        cases Nat.mul_eq_zero.mp h1 with | inl e => exact e | inr e => cases e
      have hbn : b n = false := by cases hbv : b n with | false => rfl | true => rw [hbv] at h2; cases h2
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
      | inl e => rw [e]; exact hbn
      | inr hlt => exact ih.mp hb0 i hlt
    . intro hall
      unfold bitSum; rw [ih.mpr (fun i hi => hall i (Nat.lt_succ_of_lt hi)), hall n (Nat.lt_succ_self n)]
      rfl

/-- Constructive witness: `0 < bitSum N b` yields an index `i < N` with `b i = true`. -/
theorem exists_true_of_bitSum_pos : forall (N : Nat) (b : Nat -> Bool),
    0 < bitSum N b -> Exists fun i => i < N /\ b i = true
  | 0, _, h => False.elim (Nat.not_lt_zero _ h)
  | n + 1, b, h => by
    cases hbn : b n with
    | true => exact Exists.intro n (And.intro (Nat.lt_succ_self n) hbn)
    | false =>
      have hpos : 0 < bitSum n b := by
        unfold bitSum at h; rw [hbn] at h; rw [ite_of_false (by decide), Nat.add_zero] at h
        cases hs : bitSum n b with
        | zero => rw [hs] at h; cases h
        | succ m => exact Nat.zero_lt_succ m
      match exists_true_of_bitSum_pos n b hpos with
      | Exists.intro i (And.intro hi hbi) => exact Exists.intro i (And.intro (Nat.lt_succ_of_lt hi) hbi)

/-- Flipping a `false` bit at `k < N` adds `2 ^ (N - 1 - k)` to `bitSum N`. -/
theorem bitSum_flipAt_false : forall (N k : Nat) (b : Nat -> Bool),
    k < N -> b k = false -> bitSum N (flipAt k b) = bitSum N b + 2 ^ (N - 1 - k)
  | 0, _, _, hk, _ => False.elim (Nat.not_lt_zero _ hk)
  | n + 1, k, b, hk, hbf => by
    unfold bitSum
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with
    | inl e =>
      subst k; simp only [Nat.succ_sub_one, Nat.sub_self, Nat.pow_zero]
      have hcon : bitSum n (flipAt n b) = bitSum n b := bitSum_congr n (fun i hi => by
        unfold flipAt; exact ite_of_false (Nat.ne_of_lt hi))
      have hfn : flipAt n b n = true := by unfold flipAt; rw [ite_of_true rfl, hbf]; rfl
      rw [hcon, hfn, hbf]; rfl
    | inr hlt =>
      have ih := bitSum_flipAt_false n k b hlt hbf
      have hfn : flipAt k b n = b n := by unfold flipAt; exact ite_of_false (Nat.ne_of_gt hlt)
      have hpow : (n + 1) - 1 - k = (n - 1 - k) + 1 := by
        simp only [Nat.succ_sub_one]
        cases hn : n - k with
        | zero => exact False.elim (Nat.not_lt_zero _ (Nat.sub_pos_of_lt hlt |> fun p => by rw [hn] at p; exact p))
        | succ d =>
          have hn' : n - 1 - k = d := by rw [Nat.sub_right_comm, hn]; rfl
          rw [hn']
      rw [ih, hfn, hpow, Nat.pow_succ, Nat.add_mul, Nat.add_right_comm (bitSum n b * 2)]

/-- Flipping a `true` bit at `k < N` subtracts `2 ^ (N - 1 - k)` from `bitSum N`. -/
theorem bitSum_flipAt_true (N k : Nat) (b : Nat -> Bool) (hk : k < N) (hbt : b k = true) :
    bitSum N (flipAt k b) + 2 ^ (N - 1 - k) = bitSum N b := by
  have h1 := bitSum_flipAt_false N k (flipAt k b) hk (by unfold flipAt; rw [ite_of_true rfl, hbt]; rfl)
  have h2 : bitSum N (flipAt k (flipAt k b)) = bitSum N b := bitSum_congr N (fun i _ => by
    unfold flipAt
    by_cases he : i = k
    . subst he; simp
    . simp [he])
  rw [h2] at h1; exact h1.symm

/-- Computable check that `b i = false` for all `i <= k`. -/
def allFalseUpTo : Nat -> (Nat -> Bool) -> Bool
  | 0, b => !b 0
  | k + 1, b => allFalseUpTo k b && !b (k + 1)

/-- `allFalseUpTo k b = true` iff `b i = false` for all `i <= k`. -/
theorem allFalseUpTo_eq_true_iff : forall (k : Nat) (b : Nat -> Bool),
    allFalseUpTo k b = true <-> (forall i, i <= k -> b i = false)
  | 0, b => Iff.intro
      (fun h i hi => by
        have hi0 := Nat.eq_zero_of_le_zero hi; subst hi0
        cases hb : b 0 with
        | false => rfl
        | true => simp [allFalseUpTo, hb] at h)
      (fun h => by simp [allFalseUpTo, h 0 (Nat.le_refl 0)])
  | k + 1, b =>
    let ih := allFalseUpTo_eq_true_iff k b
    Iff.intro
      (fun h i hi => by
        simp only [allFalseUpTo] at h
        cases h1 : allFalseUpTo k b with
        | false => rw [h1] at h; simp at h
        | true =>
          cases h2 : b (k + 1) with
          | true => rw [h1, h2] at h; simp at h
          | false =>
            cases Nat.eq_or_lt_of_le hi with
            | inl e => subst e; exact h2
            | inr hlt => exact ih.mp h1 i (Nat.le_of_lt_succ hlt))
      (fun h => by
        have h1 := ih.mpr (fun i hi => h i (Nat.le_succ_of_le hi))
        have h2 := h (k + 1) (Nat.le_refl _)
        simp [allFalseUpTo, h1, h2])

/-- Defined symbols of `powCountingModule M`. -/
inductive PowDef (D : Type) : Type where
  | inner (d : D) : PowDef D
  | ifteBool : PowDef D
  | notSym : PowDef D
  | seed : PowDef D
  | zero : PowDef D
  | zero' : PowDef D
  | pred : PowDef D
  | predtest : PowDef D
  | predhelp : PowDef D
  | checkbit : PowDef D
  | flip : PowDef D
  deriving DecidableEq

/-- Complete finite enumeration of `PowDef D`. -/
def PowDef.allDefs {D : Type} (l : List D) : List (PowDef D) :=
  l.map .inner ++ [.ifteBool, .notSym, .seed, .zero, .zero', .pred, .predtest, .predhelp, .checkbit, .flip]

/-- Completeness of `PowDef.allDefs`. -/
theorem PowDef.allDefs_complete {D : Type} {l : List D} (hl : forall d, Membership.mem l d)
    (d : PowDef D) : Membership.mem (PowDef.allDefs l) d := by
  unfold PowDef.allDefs
  cases d with
  | inner x => exact List.mem_append_left _ (List.mem_map.mpr (Exists.intro x (And.intro (hl x) rfl)))
  | ifteBool => apply List.mem_append_right; simp
  | notSym => apply List.mem_append_right; simp
  | seed => apply List.mem_append_right; simp
  | zero => apply List.mem_append_right; simp
  | zero' => apply List.mem_append_right; simp
  | pred => apply List.mem_append_right; simp
  | predtest => apply List.mem_append_right; simp
  | predhelp => apply List.mem_append_right; simp
  | checkbit => apply List.mem_append_right; simp
  | flip => apply List.mem_append_right; simp

/-- Characteristic predicate type `ty_1 -> ... -> ty_a -> bool` for `powCountingModule M`. -/
def powFnType (M : CountingModule) : SType BaseSort := M.argTys.foldr SType.arr (.base .bool)

/-- Type assignment for `powCountingModule M`. -/
def powDefType (M : CountingModule) : PowDef M.Def -> SType BaseSort
  | .inner d => M.defType d
  | .ifteBool => .arr (.base .bool) (.arr (.base .bool) (.arr (.base .bool) (.base .bool)))
  | .notSym => .arr (.base .bool) (.base .bool)
  | .seed => .arr (.base .list) (powFnType M)
  | .zero => .arr (.base .list) (.arr (powFnType M) (.base .bool))
  | .zero' => (.base .list :: (M.argTys ++ [powFnType M])).foldr SType.arr (.base .bool)
  | .pred => .arr (.base .list) (.arr (powFnType M) (powFnType M))
  | .predtest => .arr (.base .list) (.arr (.base .bool) (.arr (powFnType M) (powFnType M)))
  | .predhelp => (.base .list :: powFnType M :: M.argTys).foldr SType.arr (powFnType M)
  | .checkbit => (.base .list :: .base .bool :: powFnType M :: M.argTys).foldr SType.arr (powFnType M)
  | .flip => (.base .list :: powFnType M :: (M.argTys ++ M.argTys)).foldr SType.arr (.base .bool)

/-- `powFnType M` has order `<= M.orderBound`. -/
theorem powFnType_order_le (M : CountingModule) : (powFnType M).order <= M.orderBound :=
  SType.order_foldr_arr_le_iff.mpr (And.intro (Nat.zero_le _) M.argTys_order_lt)

/-- Every defined symbol of `powCountingModule M` has order `<= M.orderBound + 1`. -/
theorem powDefType_order_le (M : CountingModule) (d : PowDef M.Def) :
    (powDefType M d).order <= M.orderBound + 1 := by
  have h1 : 1 <= M.orderBound + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hlist : (SType.base BaseSort.list).order + 1 <= M.orderBound + 1 := h1
  have hbool : (SType.base BaseSort.bool).order + 1 <= M.orderBound + 1 := h1
  have hfn_le : (powFnType M).order <= M.orderBound + 1 := Nat.le_trans (powFnType_order_le M) (Nat.le_succ _)
  have hfn_lt : (powFnType M).order + 1 <= M.orderBound + 1 := Nat.succ_le_succ (powFnType_order_le M)
  have harg : forall ty, Membership.mem M.argTys ty -> ty.order + 1 <= M.orderBound + 1 :=
    fun ty hty => Nat.le_trans (M.argTys_order_lt ty hty) (Nat.le_succ _)
  cases d with
  | inner x => exact Nat.le_trans (M.defType_order_le x) (Nat.le_succ _)
  | ifteBool => exact h1
  | notSym => exact h1
  | seed => simp only [powDefType, SType.order, Nat.max_le]; exact And.intro h1 hfn_le
  | zero => simp only [powDefType, SType.order, Nat.max_le]; exact And.intro h1 (And.intro hfn_lt (Nat.zero_le _))
  | zero' =>
    apply SType.order_foldr_arr_le_iff.mpr; refine And.intro (Nat.zero_le _) (fun a ha => ?_)
    cases List.mem_cons.mp ha with
    | inl e => subst e; exact hlist
    | inr h2 => cases List.mem_append.mp h2 with
      | inl hm => exact harg a hm
      | inr h3 =>
        cases List.mem_cons.mp h3 with
        | inl e => subst e; exact hfn_lt
        | inr hn => exact False.elim (List.not_mem_nil hn)
  | pred => simp only [powDefType, SType.order, Nat.max_le]; exact And.intro h1 (And.intro hfn_lt hfn_le)
  | predtest =>
    simp only [powDefType, SType.order, Nat.max_le]; exact And.intro h1 (And.intro h1 (And.intro hfn_lt hfn_le))
  | predhelp =>
    apply SType.order_foldr_arr_le_iff.mpr; refine And.intro hfn_le (fun a ha => ?_)
    cases List.mem_cons.mp ha with
    | inl e => subst e; exact hlist
    | inr h2 => cases List.mem_cons.mp h2 with | inl e => subst e; exact hfn_lt | inr hm => exact harg a hm
  | checkbit =>
    apply SType.order_foldr_arr_le_iff.mpr; refine And.intro hfn_le (fun a ha => ?_)
    cases List.mem_cons.mp ha with
    | inl e => subst e; exact hlist
    | inr h2 => cases List.mem_cons.mp h2 with
      | inl e => subst e; exact hbool
      | inr h3 => cases List.mem_cons.mp h3 with | inl e => subst e; exact hfn_lt | inr hm => exact harg a hm
  | flip =>
    apply SType.order_foldr_arr_le_iff.mpr; refine And.intro (Nat.zero_le _) (fun a ha => ?_)
    cases List.mem_cons.mp ha with
    | inl e => subst e; exact hlist
    | inr h2 => cases List.mem_cons.mp h2 with
      | inl e => subst e; exact hfn_lt
      | inr h3 => cases List.mem_append.mp h3 with | inl hm => exact harg a hm | inr hm => exact harg a hm

/-- Signature embedding from `M` into `powCountingModule M`. -/
def powLift (M : CountingModule) :
    SigLift (mkBaseSig M.Def M.defType) (mkBaseSig (PowDef M.Def) (powDefType M)) :=
  SigLift.ofDefMap .inner (fun _ _ h => by cases h; rfl) (fun _ => rfl)

/-- Own rules of `powCountingModule M` (Lemma 4.5 with 3-argument `predtest`). -/
def powOwnRules (M : CountingModule) : List (Rule (mkBaseSig (PowDef M.Def) (powDefType M))) :=
  let S := mkBaseSig (PowDef M.Def) (powDefType M)
  let a := M.argTys.length
  let sym : PowDef M.Def -> Term S := fun d => .sym (BaseSym.defn d)
  let fnTy := powFnType M
  let vCs : Var S := (0, .base .list)
  let vF1 : Var S := (1, fnTy)
  let kVs1 := mkVars 1 M.argTys
  let kVs2 := mkVars 2 M.argTys
  let nVs := mkVars (2 + a) M.argTys
  let kTs1 := kVs1.map Term.var
  let kTs2 := kVs2.map Term.var
  let nTs := nVs.map Term.var
  let vFN : Var S := (1 + a, fnTy)
  let seeds : List (Term S) := List.ofFn fun i : Fin a => .app (sym (.inner (M.seedSym i))) (.var vCs)
  let preds1 : List (Term S) := List.ofFn fun i : Fin a =>
    Term.mkApps (sym (.inner (M.predSym i))) (.var vCs :: kTs1)
  let preds2 : List (Term S) := List.ofFn fun i : Fin a =>
    Term.mkApps (sym (.inner (M.predSym i))) (.var vCs :: kTs2)
  let rNotT : Rule S := Rule.mk (Term.mkApps (sym .notSym) [boolTermBase true]) (boolTermBase false)
  let rNotF : Rule S := Rule.mk (Term.mkApps (sym .notSym) [boolTermBase false]) (boolTermBase true)
  let rSeed : Rule S := Rule.mk (Term.mkApps (sym .seed) (.var vCs :: kTs1)) (boolTermBase true)
  let rZero : Rule S := Rule.mk (Term.mkApps (sym .zero) [.var vCs, .var vF1])
    (Term.mkApps (sym .zero') (.var vCs :: (seeds ++ [.var vF1])))
  let rZero' : Rule S := Rule.mk (Term.mkApps (sym .zero') (.var vCs :: (kTs1 ++ [.var vFN])))
    (Term.mkApps (sym .ifteBool)
      [ Term.mkApps (.var vFN) kTs1,
        boolTermBase false,
        Term.mkApps (sym .ifteBool)
          [ Term.mkApps (sym (.inner M.zeroSym)) (.var vCs :: kTs1),
            boolTermBase true,
            Term.mkApps (sym .zero') (.var vCs :: (preds1 ++ [.var vFN])) ] ])
  let rPred : Rule S := Rule.mk (Term.mkApps (sym .pred) [.var vCs, .var vF1])
    (Term.mkApps (sym .predtest) [.var vCs, Term.mkApps (sym .zero) [.var vCs, .var vF1], .var vF1])
  let rPredT : Rule S := Rule.mk
    (Term.mkApps (sym .predtest) [.var vCs, boolTermBase true, .var vF1]) (.var vF1)
  let rPredF : Rule S := Rule.mk
    (Term.mkApps (sym .predtest) [.var vCs, boolTermBase false, .var vF1])
    (Term.mkApps (sym .predhelp) (.var vCs :: .var vF1 :: seeds))
  let rPredHelp : Rule S := Rule.mk
    (Term.mkApps (sym .predhelp) (.var vCs :: .var vF1 :: kTs2))
    (Term.mkApps (sym .checkbit)
      (.var vCs ::
        Term.mkApps (.var vF1) kTs2 ::
        Term.mkApps (sym .flip) (.var vCs :: .var vF1 :: kTs2) :: kTs2))
  let rCheckT : Rule S := Rule.mk
    (Term.mkApps (sym .checkbit) (.var vCs :: boolTermBase true :: .var vF1 :: kTs2)) (.var vF1)
  let rCheckF : Rule S := Rule.mk
    (Term.mkApps (sym .checkbit) (.var vCs :: boolTermBase false :: .var vF1 :: kTs2))
    (Term.mkApps (sym .predhelp) (.var vCs :: .var vF1 :: preds2))
  let rFlip : Rule S := Rule.mk
    (Term.mkApps (sym .flip) (.var vCs :: .var vF1 :: (kTs2 ++ nTs)))
    (Term.mkApps (sym .ifteBool)
      [ Term.mkApps (sym (.inner M.equalSym)) (.var vCs :: (kTs2 ++ nTs)),
        .app (sym .notSym) (Term.mkApps (.var vF1) nTs),
        Term.mkApps (.var vF1) nTs ])
  mkIfteRules (dType := powDefType M) .ifteBool (.base .bool) ++
    [rNotT, rNotF, rSeed, rZero, rZero', rPred, rPredT, rPredF, rPredHelp, rCheckT, rCheckF, rFlip]

/-- Complete rule list of `powCountingModule M`. -/
def powAllRules (M : CountingModule) : List (Rule (mkBaseSig (PowDef M.Def) (powDefType M))) :=
  M.rules.map (powLift M).mapRule ++ powOwnRules M

/-- Disjointness of `powLift M` inside `powAllRules M`. -/
theorem powLift_extendsDisjoint (M : CountingModule)
    (hcf : ValidConsFreeATRS (FinATRS.mk (powAllRules M)).toRuleSet) :
    ExtendsDisjoint (powLift M) (FinATRS.mk M.rules).toRuleSet
      (FinATRS.mk (powAllRules M)).toRuleSet := by
  refine extendsDisjoint_append_left (powLift M) M.rules (powOwnRules M)
    (fun rl hrl => (hcf rl hrl).2.1) (fun rl hrl f hf heq => ?_)
  cases f with
  | ctor _ => cases hf
  | defn d =>
    have hne : forall s : PowDef M.Def, rl.lhs.head = .sym (BaseSym.defn s) -> Not (s = .inner d) -> False :=
      fun s hs h => by rw [hs] at heq; injection heq with h1; injection h1 with h2; exact h h2
    unfold powOwnRules at hrl
    rcases List.mem_append.mp hrl with hib | hrest
    . rcases List.mem_cons.mp hib with rfl | h2
      . exact hne .ifteBool rfl (fun h => nomatch h)
      . rcases List.mem_cons.mp h2 with rfl | hn
        . exact hne .ifteBool rfl (fun h => nomatch h)
        . exact List.not_mem_nil hn
    . rcases List.mem_cons.mp hrest with rfl | hrest
      . exact hne .notSym (by simp [Term.head]) (fun h => nomatch h)
      . rcases List.mem_cons.mp hrest with rfl | hrest
        . exact hne .notSym (by simp [Term.head]) (fun h => nomatch h)
        . rcases List.mem_cons.mp hrest with rfl | hrest
          . exact hne .seed (by simp [Term.head_mkApps, Term.head]) (fun h => nomatch h)
          . rcases List.mem_cons.mp hrest with rfl | hrest
            . exact hne .zero (by simp [Term.head]) (fun h => nomatch h)
            . rcases List.mem_cons.mp hrest with rfl | hrest
              . exact hne .zero' (by simp [Term.head_mkApps, Term.head]) (fun h => nomatch h)
              . rcases List.mem_cons.mp hrest with rfl | hrest
                . exact hne .pred (by simp [Term.head]) (fun h => nomatch h)
                . rcases List.mem_cons.mp hrest with rfl | hrest
                  . exact hne .predtest (by simp [Term.head]) (fun h => nomatch h)
                  . rcases List.mem_cons.mp hrest with rfl | hrest
                    . exact hne .predtest (by simp [Term.head]) (fun h => nomatch h)
                    . rcases List.mem_cons.mp hrest with rfl | hrest
                      . exact hne .predhelp (by simp [Term.head_mkApps, Term.head]) (fun h => nomatch h)
                      . rcases List.mem_cons.mp hrest with rfl | hrest
                        . exact hne .checkbit (by simp [Term.head_mkApps, Term.head]) (fun h => nomatch h)
                        . rcases List.mem_cons.mp hrest with rfl | hrest
                          . exact hne .checkbit (by simp [Term.head_mkApps, Term.head]) (fun h => nomatch h)
                          . rcases List.mem_cons.mp hrest with rfl | hn
                            . exact hne .flip (by simp [Term.head_mkApps, Term.head]) (fun h => nomatch h)
                            . exact List.not_mem_nil hn

/-- Cons-free validity of `powAllRules M`. -/
theorem powAllRules_validCF (M : CountingModule) :
    ValidConsFreeATRS (FinATRS.mk (powAllRules M)).toRuleSet := by
  let S := mkBaseSig (PowDef M.Def) (powDefType M)
  let a := M.argTys.length; let fnTy := powFnType M
  let sym : PowDef M.Def -> Term S := fun d => .sym (BaseSym.defn d)
  have hgt_var : forall (vs : List (Var S)) (k : Nat),
      (forall v, Membership.mem (mkVars k M.argTys) v -> Membership.mem vs v) ->
      forall j (hj : j < a),
        GoodTerm (sig := S) vs (((mkVars k M.argTys).map Term.var)[j]'(by simp [mkVars_length]; exact hj))
          (M.argTys[j]'hj) := by
    intro vs k hsub j hj; simp only [List.getElem_map]
    have hm : Membership.mem vs ((mkVars k M.argTys)[j]'(by rw [mkVars_length]; exact hj)) :=
      hsub _ (List.getElem_mem _)
    have hsnd : ((mkVars k M.argTys)[j]'(by rw [mkVars_length]; exact hj)).2 = M.argTys[j]'hj :=
      congrArg Prod.snd (getElem_mkVars k M.argTys j (by rw [mkVars_length]; exact hj))
    exact Eq.mp (congrArg (GoodTerm (sig := S) vs _) hsnd) (GoodTerm.var (sig := S) hm)
  have hgt_seed : forall (vs : List (Var S)) (i : Fin a), Membership.mem vs (0, .base .list) ->
      GoodTerm (sig := S) vs (.app (sym (.inner (M.seedSym i))) (.var (0, .base .list))) (M.argTys[i.1]'i.2) :=
    fun vs i hcs => GoodTerm.app
      (GoodTerm.sym_defn (sig := S) rfl (by simp only [S, mkBaseSig, powDefType, M.seedSym_type])) (GoodTerm.var hcs)
  have hgt_pred : forall (vs : List (Var S)) (k : Nat) (i : Fin a),
      Membership.mem vs (0, .base .list) ->
      (forall v, Membership.mem (mkVars k M.argTys) v -> Membership.mem vs v) ->
      GoodTerm (sig := S) vs
        (Term.mkApps (sym (.inner (M.predSym i))) (.var (0, .base .list) :: (mkVars k M.argTys).map Term.var))
        (M.argTys[i.1]'i.2) := fun vs k i hcs hsub =>
    GoodTerm.mkApps (sig := S) (tys := .base .list :: M.argTys) (ret := M.argTys[i.1]'i.2)
      (GoodTerm.sym_defn (sig := S) rfl (by simp only [S, mkBaseSig, powDefType, M.predSym_type]))
      (by simp [mkVars_length]) (fun j hj => match j, hj with
        | 0, _ => GoodTerm.var hcs
        | r + 1, hj => hgt_var vs k hsub r (by simp [mkVars_length] at hj; exact hj))
  have hgt_appF : forall (vs : List (Var S)) (vF : Var S),
      vF.2 = fnTy -> Membership.mem vs vF ->
      forall (args : List (Term S)) (hlen : args.length = a),
      (forall j (hj : j < a), GoodTerm (sig := S) vs (args[j]'(by rw [hlen]; exact hj)) (M.argTys[j]'hj)) ->
      GoodTerm (sig := S) vs (Term.mkApps (.var vF) args) (.base .bool) := fun vs vF hvF hmF args hlen ha =>
    GoodTerm.mkApps (sig := S) (tys := M.argTys) (ret := .base .bool)
      (Eq.mp (congrArg (GoodTerm (sig := S) vs (.var vF)) hvF) (GoodTerm.var hmF))
      hlen.symm (fun j hj => ha j (by rw [<- hlen]; exact hj))
  have hgt_list : forall (vs : List (Var S)) (d : PowDef M.Def) (pre : List (SType BaseSort)) (ret : SType BaseSort),
      powDefType M d = (pre ++ M.argTys).foldr SType.arr ret ->
      forall (pArgs kArgs : List (Term S)) (hp : pArgs.length = pre.length) (hk : kArgs.length = a),
      (forall j (hj : j < pre.length),
        GoodTerm (sig := S) vs (pArgs[j]'(by rw [hp]; exact hj)) (pre[j]'hj)) ->
      (forall j (hj : j < a), GoodTerm (sig := S) vs (kArgs[j]'(by rw [hk]; exact hj)) (M.argTys[j]'hj)) ->
      GoodTerm (sig := S) vs (Term.mkApps (sym d) (pArgs ++ kArgs)) ret := by
    intro vs d pre ret hd pArgs kArgs hp hk hpa hka
    refine GoodTerm.mkApps (sig := S) (tys := pre ++ M.argTys) (ret := ret)
      (GoodTerm.sym_defn (sig := S) rfl hd) (by simp [hp, hk, a]) (fun j hj => ?_)
    by_cases hlt : j < pre.length
    . rw [List.getElem_append_left (by rw [hp]; exact hlt), List.getElem_append_left hlt]; exact hpa j hlt
    . have hge := Nat.le_of_not_lt hlt
      have jr : j - pre.length < a := by
        dsimp only [a]; rw [List.length_append, hp, hk] at hj; exact Nat.sub_lt_left_of_lt_add hge hj
      have h1 : (pArgs ++ kArgs)[j]'hj = kArgs[j - pre.length]'(by rw [hk]; exact jr) := by
        rw [List.getElem_append_right (by rw [hp]; exact hge)]; simp only [hp]
      rw [h1, List.getElem_append_right hge]
      exact hka (j - pre.length) jr
  intro rl hrl
  cases List.mem_append.mp hrl with
  | inl hm =>
    match List.mem_map.mp hm with
    | Exists.intro r0 (And.intro hr0 e) => rw [<- e]; exact (powLift M).validConsFree_mapRule (M.validCF r0 hr0)
  | inr hown =>
    unfold powOwnRules at hown
    rcases List.mem_append.mp hown with hib | hrest
    . exact validCF_mkIfteRules (dType := powDefType M) (f := .ifteBool) (ty := .base .bool) rfl rl hib
    . rcases List.mem_cons.mp hrest with rfl | hrest
      . exact GoodTerm.toValidCF_ctorRule (sig := S) (f := BaseSym.defn .notSym)
          (c := BaseSym.ctor .cTrue) (sC := .bool) rfl rfl rfl (preVs := []) (postVs := [])
          (ret := .base .bool) rfl NoDup.nil (GoodTerm.sym_baseCtor (sig := S) (s := .bool) rfl)
      . rcases List.mem_cons.mp hrest with rfl | hrest
        . exact GoodTerm.toValidCF_ctorRule (sig := S) (f := BaseSym.defn .notSym)
            (c := BaseSym.ctor .cFalse) (sC := .bool) rfl rfl rfl (preVs := []) (postVs := [])
            (ret := .base .bool) rfl NoDup.nil (GoodTerm.sym_baseCtor (sig := S) (s := .bool) rfl)
        . rcases List.mem_cons.mp hrest with rfl | hrest
          . let vsS := mkVars 0 (.base .list :: M.argTys)
            have hlS : Term.mkApps (sym .seed) (.var (0, .base .list) :: (mkVars 1 M.argTys).map Term.var) =
                Term.mkApps (sym .seed) (vsS.map Term.var) := rfl
            rw [hlS]
            exact GoodTerm.toValidCF_varRule (sig := S) (f := BaseSym.defn .seed) rfl (vs := vsS)
              (ret := .base .bool) (by simp only [S, mkBaseSig, powDefType, powFnType, vsS, map_snd_mkVars]; rfl)
              (noDup_mkVars 0 _) (GoodTerm.sym_baseCtor (sig := S) (s := .bool) rfl)
          . rcases List.mem_cons.mp hrest with rfl | hrest
            . let vsZ := mkVars 0 [.base .list, fnTy]
              have hlZ : Term.mkApps (sym .zero) [.var (0, .base .list), .var (1, fnTy)] =
                  Term.mkApps (sym .zero) (vsZ.map Term.var) := rfl
              rw [hlZ]
              refine GoodTerm.toValidCF_varRule (sig := S) (f := BaseSym.defn .zero) rfl (vs := vsZ)
                (ret := .base .bool) rfl (noDup_mkVars 0 _) ?_
              refine GoodTerm.mkApps (sig := S) (tys := .base .list :: (M.argTys ++ [fnTy])) (ret := .base .bool)
                (GoodTerm.sym_defn (sig := S) rfl (by simp only [S, mkBaseSig, powDefType, fnTy]))
                (by simp) (fun j hj => match j, hj with
                  | 0, _ => GoodTerm.var (List.mem_cons_self ..)
                  | r + 1, hj => by
                    simp only [List.getElem_cons_succ]
                    by_cases hr : r < a
                    . rw [List.getElem_append_left (by simp only [List.length_ofFn]; exact hr),
                        List.getElem_append_left hr]
                      simp only [List.getElem_ofFn]
                      exact hgt_seed vsZ (Fin.mk r hr) (List.mem_cons_self ..)
                    . have hge := Nat.le_of_not_lt hr
                      have hra : r = a := Nat.le_antisymm (Nat.le_of_lt_succ (by
                        simp only [List.length_cons, List.length_append, List.length_ofFn] at hj
                        exact Nat.lt_of_succ_lt_succ hj)) hge
                      subst hra
                      rw [List.getElem_append_right (by simp only [List.length_ofFn]; exact Nat.le_refl _),
                        List.getElem_append_right (Nat.le_refl _)]
                      simp only [a, List.length_ofFn, Nat.sub_self, List.getElem_cons_zero]
                      exact GoodTerm.var (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
            . rcases List.mem_cons.mp hrest with rfl | hrest
              . let tysZ' := .base .list :: (M.argTys ++ [fnTy])
                let vsZ' := mkVars 0 tysZ'
                have hvsZ' : vsZ' = (0, .base .list) :: (mkVars 1 M.argTys ++ [(1 + a, fnTy)]) := by
                  change (0, .base .list) :: mkVars 1 (M.argTys ++ [fnTy]) = _; rw [mkVars_append]; rfl
                have hcs : Membership.mem vsZ' (0, .base .list) := List.mem_cons_self ..
                have hfn : Membership.mem vsZ' (1 + a, fnTy) := by
                  rw [hvsZ']; exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..))
                have hsubK : forall v, Membership.mem (mkVars 1 M.argTys) v -> Membership.mem vsZ' v := fun v hv => by
                  rw [hvsZ']; exact List.mem_cons_of_mem _ (List.mem_append_left _ hv)
                have hlZ' : Term.mkApps (sym .zero') (.var (0, .base .list) ::
                    ((mkVars 1 M.argTys).map Term.var ++ [.var (1 + a, fnTy)])) =
                    Term.mkApps (sym .zero') (vsZ'.map Term.var) := by
                  rw [hvsZ']; simp [List.map_cons, List.map_append]
                rw [hlZ']
                refine GoodTerm.toValidCF_varRule (sig := S) (f := BaseSym.defn .zero') rfl (vs := vsZ')
                  (ret := .base .bool)
                  (by simp only [S, mkBaseSig, powDefType, vsZ', map_snd_mkVars]; rfl) (noDup_mkVars 0 _) ?_
                have hF := hgt_appF vsZ' (1 + a, fnTy) rfl hfn ((mkVars 1 M.argTys).map Term.var)
                  (by rw [List.length_map, mkVars_length]) (hgt_var vsZ' 1 hsubK)
                have hzM := hgt_list vsZ' (.inner M.zeroSym) [.base .list] (.base .bool)
                  (by simp only [powDefType, M.zeroSym_type, SType.foldr_arr_base]; rfl)
                  [.var (0, .base .list)] ((mkVars 1 M.argTys).map Term.var)
                  rfl (by rw [List.length_map, mkVars_length])
                  (fun j hj => match j, hj with
                    | 0, _ => GoodTerm.var hcs
                    | _ + 1, hj => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hj)))
                  (hgt_var vsZ' 1 hsubK)
                have hrec := GoodTerm.mkApps (sig := S) (tys := .base .list :: (M.argTys ++ [fnTy]))
                  (ret := .base .bool)
                  (args := .var (0, .base .list) ::
                    ((List.ofFn fun i : Fin a =>
                      Term.mkApps (sym (.inner (M.predSym i)))
                        (.var (0, .base .list) :: (mkVars 1 M.argTys).map Term.var)) ++
                      [.var (1 + a, fnTy)]))
                  (GoodTerm.sym_defn (sig := S) (f := BaseSym.defn .zero') rfl
                    (by simp only [S, mkBaseSig, powDefType]; rfl))
                  (by simp only [List.length_cons, List.length_append, List.length_ofFn, a]; rfl)
                  (fun j hj => match j, hj with
                    | 0, _ => GoodTerm.var hcs
                    | r + 1, hj => by
                      simp only [List.getElem_cons_succ]
                      by_cases hr : r < a
                      . rw [List.getElem_append_left (by simp only [List.length_ofFn]; exact hr),
                          List.getElem_append_left hr]
                        simp only [List.getElem_ofFn]
                        exact hgt_pred vsZ' 1 (Fin.mk r hr) hcs hsubK
                      . have hge := Nat.le_of_not_lt hr
                        have hra : r = a := Nat.le_antisymm (Nat.le_of_lt_succ (by
                          simp only [List.length_cons, List.length_append, List.length_ofFn] at hj
                          exact Nat.lt_of_succ_lt_succ hj)) hge
                        subst hra
                        rw [List.getElem_append_right (by simp only [List.length_ofFn]; exact Nat.le_refl _),
                          List.getElem_append_right (Nat.le_refl _)]
                        simp only [a, List.length_ofFn, Nat.sub_self, List.getElem_cons_zero]
                        exact GoodTerm.var hfn)
                have hif : GoodTerm (sig := S) vsZ' (sym .ifteBool)
                    (.arr (.base .bool) (.arr (.base .bool) (.arr (.base .bool) (.base .bool)))) :=
                  GoodTerm.sym_defn (sig := S) rfl rfl
                exact ((hif.app hF).app (GoodTerm.sym_baseCtor (sig := S) (s := .bool) rfl)).app
                  (((hif.app hzM).app (GoodTerm.sym_baseCtor (sig := S) (s := .bool) rfl)).app hrec)
              . rcases List.mem_cons.mp hrest with rfl | hrest
                . let vsP := mkVars 0 [.base .list, fnTy]
                  have hlP : Term.mkApps (sym .pred) [.var (0, .base .list), .var (1, fnTy)] =
                      Term.mkApps (sym .pred) (vsP.map Term.var) := rfl
                  rw [hlP]
                  refine GoodTerm.toValidCF_varRule (sig := S) (f := BaseSym.defn .pred) rfl (vs := vsP)
                    (ret := fnTy) rfl (noDup_mkVars 0 _) ?_
                  have hcs : Membership.mem vsP (0, .base .list) := List.mem_cons_self ..
                  have hF : Membership.mem vsP (1, fnTy) := List.mem_cons_of_mem _ (List.mem_cons_self ..)
                  have hz : GoodTerm (sig := S) vsP
                      (Term.mkApps (sym .zero) [.var (0, .base .list), .var (1, fnTy)]) (.base .bool) :=
                    GoodTerm.mkApps (sig := S) (tys := [.base .list, fnTy]) (ret := .base .bool)
                      (GoodTerm.sym_defn (sig := S) rfl rfl) rfl (fun j hj => match j, hj with
                        | 0, _ => GoodTerm.var hcs | 1, _ => GoodTerm.var hF
                        | _ + 2, hj =>
                          False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj))))
                  exact GoodTerm.mkApps (sig := S) (tys := [.base .list, .base .bool, fnTy]) (ret := fnTy)
                    (GoodTerm.sym_defn (sig := S) rfl rfl) rfl (fun j hj => match j, hj with
                      | 0, _ => GoodTerm.var hcs | 1, _ => hz | 2, _ => GoodTerm.var hF
                      | _ + 3, hj => False.elim (Nat.not_lt_zero _
                        (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)))))
                . rcases List.mem_cons.mp hrest with rfl | hrest
                  . exact GoodTerm.toValidCF_ctorRule (sig := S) (f := BaseSym.defn .predtest)
                      (c := BaseSym.ctor .cTrue) (sC := .bool) rfl rfl rfl (preVs := [(0, .base .list)])
                      (postVs := [(1, fnTy)]) (ret := fnTy) rfl
                      (noDup_mkVars 0 ([.base BaseSort.list, fnTy] : List (SType BaseSort)))
                      (GoodTerm.var (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
                  . rcases List.mem_cons.mp hrest with rfl | hrest
                    . refine GoodTerm.toValidCF_ctorRule (sig := S) (f := BaseSym.defn .predtest)
                        (c := BaseSym.ctor .cFalse) (sC := .bool) rfl rfl rfl (preVs := [(0, .base .list)])
                        (postVs := [(1, fnTy)]) (ret := fnTy) rfl
                        (noDup_mkVars 0 ([.base BaseSort.list, fnTy] : List (SType BaseSort))) ?_
                      have hcs : Membership.mem ([(0, .base .list), (1, fnTy)] : List (Var S)) (0, .base .list) :=
                        List.mem_cons_self ..
                      have hF : Membership.mem ([(0, .base .list), (1, fnTy)] : List (Var S)) (1, fnTy) :=
                        List.mem_cons_of_mem _ (List.mem_cons_self ..)
                      exact hgt_list _ .predhelp [.base .list, fnTy] fnTy rfl
                        [.var (0, .base .list), .var (1, fnTy)]
                        (List.ofFn fun i : Fin a =>
                          .app (sym (.inner (M.seedSym i))) (.var (0, .base .list)))
                        rfl (by simp only [a]; exact List.length_ofFn)
                        (fun j hj => match j, hj with
                          | 0, _ => GoodTerm.var hcs | 1, _ => GoodTerm.var hF
                          | _ + 2, hj =>
                            False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj))))
                        (fun j hj => by
                          rw [List.getElem_ofFn]
                          exact hgt_seed _ (Fin.mk j hj) hcs)
                    . rcases List.mem_cons.mp hrest with rfl | hrest
                      . let vsPH := mkVars 0 (.base .list :: fnTy :: M.argTys)
                        have hcs : Membership.mem vsPH (0, .base .list) := List.mem_cons_self ..
                        have hF : Membership.mem vsPH (1, fnTy) := List.mem_cons_of_mem _ (List.mem_cons_self ..)
                        have hsubK : forall v, Membership.mem (mkVars 2 M.argTys) v ->
                            Membership.mem vsPH v := fun v hv =>
                          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv)
                        have hlPH : Term.mkApps (sym .predhelp)
                            (.var (0, .base .list) :: .var (1, fnTy) :: (mkVars 2 M.argTys).map Term.var) =
                            Term.mkApps (sym .predhelp) (vsPH.map Term.var) := rfl
                        rw [hlPH]
                        refine GoodTerm.toValidCF_varRule (sig := S) (f := BaseSym.defn .predhelp) rfl (vs := vsPH)
                          (ret := fnTy) (by simp only [vsPH, fnTy, map_snd_mkVars]; rfl) (noDup_mkVars 0 _) ?_
                        have hFk := hgt_appF vsPH (1, fnTy) rfl hF ((mkVars 2 M.argTys).map Term.var)
                          (by rw [List.length_map, mkVars_length]) (hgt_var vsPH 2 hsubK)
                        have hfl : GoodTerm (sig := S) vsPH
                            (Term.mkApps (sym .flip)
                              (.var (0, .base .list) :: .var (1, fnTy) :: (mkVars 2 M.argTys).map Term.var))
                            fnTy :=
                          hgt_list vsPH .flip [.base .list, fnTy] fnTy
                            (by
                              unfold powDefType
                              dsimp only [fnTy, powFnType]
                              rw [List.cons_append, List.cons_append, List.nil_append,
                                List.foldr_cons, List.foldr_cons, List.foldr_cons, List.foldr_cons,
                                List.foldr_append])
                            [.var (0, .base .list), .var (1, fnTy)] ((mkVars 2 M.argTys).map Term.var)
                            rfl (by rw [List.length_map, mkVars_length])
                            (fun j hj => match j, hj with
                              | 0, _ => GoodTerm.var hcs | 1, _ => GoodTerm.var hF
                              | _ + 2, hj => False.elim (Nat.not_lt_zero _
                                (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj))))
                            (hgt_var vsPH 2 hsubK)
                        exact hgt_list vsPH .checkbit [.base .list, .base .bool, fnTy] fnTy rfl
                          [.var (0, .base .list), Term.mkApps (.var (1, fnTy)) ((mkVars 2 M.argTys).map Term.var),
                            Term.mkApps (sym .flip)
                              (.var (0, .base .list) :: .var (1, fnTy) :: (mkVars 2 M.argTys).map Term.var)]
                          ((mkVars 2 M.argTys).map Term.var) rfl (by rw [List.length_map, mkVars_length])
                          (fun j hj => match j, hj with
                            | 0, _ => GoodTerm.var hcs | 1, _ => hFk | 2, _ => hfl
                            | _ + 3, hj => False.elim (Nat.not_lt_zero _
                              (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)))))
                          (hgt_var vsPH 2 hsubK)
                      . rcases List.mem_cons.mp hrest with rfl | hrest
                        . let preVs : List (Var S) := [(0, .base BaseSort.list)]
                          let postVs := (1, fnTy) :: mkVars 2 M.argTys
                          have hnd : NoDup (preVs ++ postVs) :=
                            noDup_mkVars 0 ([.base BaseSort.list, fnTy] ++ M.argTys)
                          exact GoodTerm.toValidCF_ctorRule (sig := S) (f := BaseSym.defn .checkbit)
                            (c := BaseSym.ctor .cTrue) (sC := .bool) rfl rfl rfl (preVs := preVs)
                            (postVs := postVs) (ret := fnTy)
                            (by simp only [S, mkBaseSig, powDefType, preVs, postVs, List.map_cons,
                              List.map_nil, map_snd_mkVars]; rfl) hnd
                            (GoodTerm.var (List.mem_append_right _ (List.mem_cons_self ..)))
                        . rcases List.mem_cons.mp hrest with rfl | hrest
                          . let preVs : List (Var S) := [(0, .base BaseSort.list)]
                            let postVs := (1, fnTy) :: mkVars 2 M.argTys
                            let vsCB := preVs ++ postVs
                            have hnd : NoDup vsCB :=
                              noDup_mkVars 0 ([.base BaseSort.list, fnTy] ++ M.argTys)
                            have hcs : Membership.mem vsCB (0, .base .list) :=
                              List.mem_append_left _ (List.mem_cons_self ..)
                            have hF1 : Membership.mem vsCB (1, fnTy) :=
                              List.mem_append_right _ (List.mem_cons_self ..)
                            have hsubK : forall v, Membership.mem (mkVars 2 M.argTys) v ->
                                Membership.mem vsCB v := fun v hv =>
                              List.mem_append_right _ (List.mem_cons_of_mem _ hv)
                            refine GoodTerm.toValidCF_ctorRule (sig := S) (f := BaseSym.defn .checkbit)
                              (c := BaseSym.ctor .cFalse) (sC := .bool) rfl rfl rfl (preVs := preVs)
                              (postVs := postVs) (ret := fnTy)
                              (by simp only [S, mkBaseSig, powDefType, preVs, postVs, List.map_cons,
                                List.map_nil, map_snd_mkVars]; rfl) hnd ?_
                            exact hgt_list vsCB .predhelp [.base .list, fnTy] fnTy rfl
                              [.var (0, .base .list), .var (1, fnTy)]
                              (List.ofFn fun i : Fin a =>
                                Term.mkApps (sym (.inner (M.predSym i)))
                                  (.var (0, .base .list) :: (mkVars 2 M.argTys).map Term.var))
                              rfl (by simp only [a]; exact List.length_ofFn)
                              (fun j hj => match j, hj with
                                | 0, _ => GoodTerm.var hcs | 1, _ => GoodTerm.var hF1
                                | _ + 2, hj => False.elim (Nat.not_lt_zero _
                                  (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj))))
                              (fun j hj => by
                                rw [List.getElem_ofFn]
                                exact hgt_pred vsCB 2 (Fin.mk j hj) hcs hsubK)
                          . rcases List.mem_cons.mp hrest with rfl | hn
                            . let tysFl := .base .list :: fnTy :: (M.argTys ++ M.argTys)
                              let vsFl := mkVars 0 tysFl
                              have hvsFl : vsFl = (0, .base .list) :: (1, fnTy) ::
                                  (mkVars 2 M.argTys ++ mkVars (2 + a) M.argTys) := by
                                change (0, .base .list) :: (1, fnTy) :: mkVars 2 (M.argTys ++ M.argTys) = _
                                rw [mkVars_append]
                              have hcs : Membership.mem vsFl (0, .base .list) := List.mem_cons_self ..
                              have hF1 : Membership.mem vsFl (1, fnTy) :=
                                List.mem_cons_of_mem _ (List.mem_cons_self ..)
                              have hsubK : forall v, Membership.mem (mkVars 2 M.argTys) v ->
                                  Membership.mem vsFl v := fun v hv => by
                                rw [hvsFl]
                                exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hv))
                              have hsubN : forall v, Membership.mem (mkVars (2 + a) M.argTys) v ->
                                  Membership.mem vsFl v := fun v hv => by
                                rw [hvsFl]
                                exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hv))
                              have hlFl : Term.mkApps (sym .flip) (.var (0, .base .list) :: .var (1, fnTy) ::
                                  ((mkVars 2 M.argTys).map Term.var ++ (mkVars (2 + a) M.argTys).map Term.var)) =
                                  Term.mkApps (sym .flip) (vsFl.map Term.var) := by
                                rw [hvsFl]; simp [List.map_cons, List.map_append]
                              rw [hlFl]
                              refine GoodTerm.toValidCF_varRule (sig := S) (f := BaseSym.defn .flip) rfl (vs := vsFl)
                                (ret := .base .bool)
                                (by simp only [S, mkBaseSig, powDefType, vsFl, map_snd_mkVars]; rfl)
                                (noDup_mkVars 0 _) ?_
                              have heqM : GoodTerm (sig := S) vsFl
                                  (Term.mkApps (sym (.inner M.equalSym)) (.var (0, .base .list) ::
                                    ((mkVars 2 M.argTys).map Term.var ++ (mkVars (2 + a) M.argTys).map Term.var)))
                                  (.base .bool) :=
                                GoodTerm.mkApps (sig := S)
                                  (tys := .base .list :: (M.argTys ++ M.argTys)) (ret := .base .bool)
                                  (GoodTerm.sym_defn (sig := S) rfl
                                    (by simp only [S, mkBaseSig, powDefType, M.equalSym_type, SType.foldr_arr_base]))
                                  (by simp [mkVars_length]) (fun j hj => match j, hj with
                                    | 0, _ => GoodTerm.var hcs
                                    | r + 1, hj => by
                                      simp only [List.getElem_cons_succ]
                                      by_cases hr : r < a
                                      . rw [List.getElem_append_left
                                            (by simp [List.length_map, mkVars_length, a, hr]),
                                          List.getElem_append_left hr]
                                        exact hgt_var vsFl 2 hsubK r hr
                                      . have hge := Nat.le_of_not_lt hr
                                        have jr : r - a < a := by
                                          simp only [List.length_cons, List.length_append, List.length_map,
                                            mkVars_length] at hj
                                          exact Nat.sub_lt_left_of_lt_add hge (Nat.lt_of_succ_lt_succ hj)
                                        rw [List.getElem_append_right
                                            (by simp [List.length_map, mkVars_length, a, hge]),
                                          List.getElem_append_right hge]
                                        simp only [List.length_map, mkVars_length]
                                        exact hgt_var vsFl (2 + a) hsubN (r - a) jr)
                              have hFn := hgt_appF vsFl (1, fnTy) rfl hF1 ((mkVars (2 + a) M.argTys).map Term.var)
                                (by rw [List.length_map, mkVars_length]) (hgt_var vsFl (2 + a) hsubN)
                              have hnot : GoodTerm (sig := S) vsFl (sym .notSym) (.arr (.base .bool) (.base .bool)) :=
                                GoodTerm.sym_defn (sig := S) rfl rfl
                              have hif : GoodTerm (sig := S) vsFl (sym .ifteBool)
                                  (.arr (.base .bool) (.arr (.base .bool) (.arr (.base .bool) (.base .bool)))) :=
                                GoodTerm.sym_defn (sig := S) rfl rfl
                              exact ((hif.app heqM).app (hnot.app hFn)).app hFn
                            . exact False.elim (List.not_mem_nil hn)

/-- Exact allowed own rules of `powCountingModule M` keyed by defined head symbol. -/
def PowAllowed (M : CountingModule) (rl : Rule (mkBaseSig (PowDef M.Def) (powDefType M))) : PowDef M.Def -> Prop
  | .inner _ => False
  | .ifteBool => Membership.mem (mkIfteRules (dType := powDefType M) .ifteBool (.base .bool)) rl
  | .notSym => rl = (powOwnRules M)[2]'(by unfold powOwnRules mkIfteRules; simp) \/
      rl = (powOwnRules M)[3]'(by unfold powOwnRules mkIfteRules; simp)
  | .seed => rl = (powOwnRules M)[4]'(by unfold powOwnRules mkIfteRules; simp)
  | .zero => rl = (powOwnRules M)[5]'(by unfold powOwnRules mkIfteRules; simp)
  | .zero' => rl = (powOwnRules M)[6]'(by unfold powOwnRules mkIfteRules; simp)
  | .pred => rl = (powOwnRules M)[7]'(by unfold powOwnRules mkIfteRules; simp)
  | .predtest => rl = (powOwnRules M)[8]'(by unfold powOwnRules mkIfteRules; simp) \/
      rl = (powOwnRules M)[9]'(by unfold powOwnRules mkIfteRules; simp)
  | .predhelp => rl = (powOwnRules M)[10]'(by unfold powOwnRules mkIfteRules; simp)
  | .checkbit => rl = (powOwnRules M)[11]'(by unfold powOwnRules mkIfteRules; simp) \/
      rl = (powOwnRules M)[12]'(by unfold powOwnRules mkIfteRules; simp)
  | .flip => rl = (powOwnRules M)[13]'(by unfold powOwnRules mkIfteRules; simp)

/-- Classifies any ambient `RBig` rule matching a non-`.inner` `PowDef` head symbol. -/
theorem powOwn_allowed_of_mem (M : CountingModule) {sigBig : Sig}
    {emb : SigLift (mkBaseSig (PowDef M.Def) (powDefType M)) sigBig} {RBig : RuleSet sigBig}
    (hExt : ExtendsDisjoint emb (FinATRS.mk (powAllRules M)).toRuleSet RBig)
    {d : PowDef M.Def} (hNotInner : forall x, Not (d = .inner x))
    {pats : List (Term sigBig)} {rhs : Term sigBig}
    (hmem : RBig (Rule.mk (Term.mkApps (.sym (emb.mapSym (BaseSym.defn d))) pats) rhs)) :
    Exists fun rl => PowAllowed M rl d /\
      Term.mkApps (.sym (emb.mapSym (BaseSym.defn d))) pats = emb.mapTerm rl.lhs /\
      rhs = emb.mapTerm rl.rhs := by
  match hExt.head_inv_fin (f := BaseSym.defn d) rfl hmem with
  | Exists.intro rl (And.intro hrl (And.intro hl hr)) =>
    have hhd : forall s : PowDef M.Def, rl.lhs.head = .sym (BaseSym.defn s) -> d = s := fun s hs => by
      have h0 := congrArg Term.head hl
      rw [Term.head_mkApps, emb.head_mapTerm, hs] at h0
      simp only [Term.head, SigLift.mapTerm] at h0
      injection h0 with hm; have hm2 := emb.mapSym_inj _ _ hm; injection hm2
    have hown : Membership.mem (powOwnRules M) rl := by
      cases List.mem_append.mp hrl with
      | inr hown => exact hown
      | inl hm =>
        match List.mem_map.mp hm with
        | Exists.intro r0 (And.intro hr0 e) =>
          match (M.validCF r0 hr0).2.1 with
          | Exists.intro f0 (Exists.intro _ (And.intro hf0 (And.intro hl0 _))) =>
            cases f0 with
            | ctor _ => cases hf0
            | defn x =>
              have hx := hhd (.inner x) (by
                rw [<- e]; unfold SigLift.mapRule
                simp only [hl0, SigLift.mapTerm_mkApps, Term.head_mkApps, SigLift.mapTerm,
                  powLift, SigLift.ofDefMap]
                rfl)
              exact False.elim (hNotInner x hx)
    unfold powOwnRules at hown
    rcases List.mem_append.mp hown with hib | hrest
    . have hds : d = .ifteBool := by
        rcases List.mem_cons.mp hib with rfl | h2
        . exact hhd .ifteBool rfl
        . rcases List.mem_cons.mp h2 with rfl | hn
          . exact hhd .ifteBool rfl
          . exact False.elim (List.not_mem_nil hn)
      subst hds; exact Exists.intro rl (And.intro hib (And.intro hl hr))
    . rcases List.mem_cons.mp hrest with rfl | hrest
      . have hds := hhd .notSym (by simp [Term.head]); subst hds
        exact Exists.intro _ (And.intro (Or.inl rfl) (And.intro hl hr))
      . rcases List.mem_cons.mp hrest with rfl | hrest
        . have hds := hhd .notSym (by simp [Term.head]); subst hds
          exact Exists.intro _ (And.intro (Or.inr rfl) (And.intro hl hr))
        . rcases List.mem_cons.mp hrest with rfl | hrest
          . have hds := hhd .seed (by simp [Term.head_mkApps, Term.head]); subst hds
            exact Exists.intro _ (And.intro rfl (And.intro hl hr))
          . rcases List.mem_cons.mp hrest with rfl | hrest
            . have hds := hhd .zero (by simp [Term.head]); subst hds
              exact Exists.intro _ (And.intro rfl (And.intro hl hr))
            . rcases List.mem_cons.mp hrest with rfl | hrest
              . have hds := hhd .zero' (by simp [Term.head_mkApps, Term.head]); subst hds
                exact Exists.intro _ (And.intro rfl (And.intro hl hr))
              . rcases List.mem_cons.mp hrest with rfl | hrest
                . have hds := hhd .pred (by simp [Term.head]); subst hds
                  exact Exists.intro _ (And.intro rfl (And.intro hl hr))
                . rcases List.mem_cons.mp hrest with rfl | hrest
                  . have hds := hhd .predtest (by simp [Term.head]); subst hds
                    exact Exists.intro _ (And.intro (Or.inl rfl) (And.intro hl hr))
                  . rcases List.mem_cons.mp hrest with rfl | hrest
                    . have hds := hhd .predtest (by simp [Term.head]); subst hds
                      exact Exists.intro _ (And.intro (Or.inr rfl) (And.intro hl hr))
                    . rcases List.mem_cons.mp hrest with rfl | hrest
                      . have hds := hhd .predhelp (by simp [Term.head_mkApps, Term.head]); subst hds
                        exact Exists.intro _ (And.intro rfl (And.intro hl hr))
                      . rcases List.mem_cons.mp hrest with rfl | hrest
                        . have hds := hhd .checkbit (by simp [Term.head_mkApps, Term.head]); subst hds
                          exact Exists.intro _ (And.intro (Or.inl rfl) (And.intro hl hr))
                        . rcases List.mem_cons.mp hrest with rfl | hrest
                          . have hds := hhd .checkbit (by simp [Term.head_mkApps, Term.head]); subst hds
                            exact Exists.intro _ (And.intro (Or.inr rfl) (And.intro hl hr))
                          . rcases List.mem_cons.mp hrest with rfl | hn
                            . have hds := hhd .flip (by simp [Term.head_mkApps, Term.head]); subst hds
                              exact Exists.intro _ (And.intro rfl (And.intro hl hr))
                            . exact False.elim (List.not_mem_nil hn)

/-- **Lemma 4.5 (`powCountingModule`, Kop & Simonsen 2017):** Order-`(M.orderBound + 1)`
`(fun n => 2 ^ M.P n)`-counting module built over any `CountingModule` `M`, enforcing the
3-argument `predtest` dispatch matching its two branch rules. -/
def powCountingModule (M : CountingModule) : PreCountingModule := by
  let S := mkBaseSig (PowDef M.Def) (powDefType M)
  let a := M.argTys.length; let fnTy := powFnType M
  have hcf : ValidConsFreeATRS (FinATRS.mk (powAllRules M)).toRuleSet := powAllRules_validCF M
  have hExtInner : ExtendsDisjoint (powLift M) (FinATRS.mk M.rules).toRuleSet
      (FinATRS.mk (powAllRules M)).toRuleSet := powLift_extendsDisjoint M hcf
  have hmem_own : forall rl, Membership.mem (powOwnRules M) rl -> Membership.mem (powAllRules M) rl :=
    fun rl h => List.mem_append_right _ h
  have hcsLift : forall {sigBig : Sig} (emb : SigLift S sigBig) (cs : List Bool),
      (emb.comp (powLift M)).mapTerm (encodeBitsBase (dType := M.defType) cs) =
        emb.mapTerm (encodeBitsBase (dType := powDefType M) cs) := fun emb cs => by
    rw [<- SigLift.mapTerm_comp]; unfold powLift; exact congrArg emb.mapTerm
      (mapTerm_encodeBitsBase (t1 := M.defType) (t2 := powDefType M)
        PowDef.inner (fun _ _ h => by cases h; rfl) (fun _ => rfl) cs)
  have hboolLift : forall {sigBig : Sig} (emb : SigLift S sigBig) (bv : Bool),
      (emb.comp (powLift M)).mapTerm (boolTermBase (dType := M.defType) bv) =
        emb.mapTerm (boolTermBase (dType := powDefType M) bv) := fun _ _ => rfl
  let RepBitVec : forall {sigBig : Sig} (emb : SigLift S sigBig) (RBig : RuleSet sigBig),
      ExtendsDisjoint emb (FinATRS.mk (powAllRules M)).toRuleSet RBig ->
      List Bool -> Term sigBig -> (Nat -> Bool) -> Prop :=
    fun {sigBig} emb RBig hExt cs F b =>
      HasType F (emb.mapType fnTy) /\
      forall i, i < M.P cs.length -> forall u : List (Term sigBig),
        M.Rep (emb.comp (powLift M)) RBig (hExt.comp hExtInner) cs u i ->
        EvalOnly RBig (Term.mkApps F u) (emb.mapTerm (boolTermBase (dType := powDefType M) (b i)))
  let RepPow : forall {sigBig : Sig} (emb : SigLift S sigBig) (RBig : RuleSet sigBig),
      ExtendsDisjoint emb (FinATRS.mk (powAllRules M)).toRuleSet RBig ->
      List Bool -> List (Term sigBig) -> Nat -> Prop :=
    fun {sigBig} emb RBig hExt cs vec m =>
      Exists fun hlen : vec.length = 1 =>
        Exists fun b : Nat -> Bool =>
          RepBitVec emb RBig hExt cs (vec[0]'(by rw [hlen]; exact Nat.zero_lt_one)) b /\
          m = bitSum (M.P cs.length) b
  have hvec1 : forall {alpha : Type} {vec : List alpha} (hlen : vec.length = 1),
      vec = [vec[0]'(by rw [hlen]; exact Nat.zero_lt_one)] := fun hlen =>
    List.ext_getElem (by simp [hlen]) (fun i hi _ => match i, hi with
      | 0, _ => rfl
      | _ + 1, hi => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (by rw [hlen] at hi; exact hi))))
  have hrepBitVec_appEquiv : forall {sigBig : Sig} {emb : SigLift S sigBig} {RBig : RuleSet sigBig}
      {hExt : ExtendsDisjoint emb (FinATRS.mk (powAllRules M)).toRuleSet RBig}
      {cs : List Bool} {F F' : Term sigBig} {b : Nat -> Bool},
      RepBitVec emb RBig hExt cs F b -> HasType F' (emb.mapType fnTy) -> AppEquiv RBig F' F ->
      RepBitVec emb RBig hExt cs F' b := fun hF hFTy ha =>
    And.intro hFTy (fun i hi u hu => ((ha.mkApps_left u).evalOnly (hF.2 i hi u hu)))
  have hty_appF : forall {sigBig : Sig} (emb : SigLift S sigBig) (RBig : RuleSet sigBig)
      (hExt : ExtendsDisjoint emb (FinATRS.mk (powAllRules M)).toRuleSet RBig)
      {cs : List Bool} {F : Term sigBig} {u : List (Term sigBig)} {i : Nat},
      HasType F (emb.mapType fnTy) ->
      M.Rep (emb.comp (powLift M)) RBig (hExt.comp hExtInner) cs u i ->
      HasType (Term.mkApps F u) (.base (emb.mapSort .bool)) := fun {_} emb RBig hExt {cs F u i} hF hu =>
    hasType_mkApps_of_foldr (tys := M.argTys.map emb.mapType) (ret := .base (emb.mapSort .bool))
      (by
        dsimp only [fnTy, powFnType, SigLift.mapType] at hF
        rw [SType.map_foldr_arr] at hF
        exact hF) (by rw [List.length_map, M.rep_len hu])
      (fun j hj => by rw [List.getElem_map]; exact M.rep_typed hu j (by rw [M.rep_len hu] at hj; exact hj))
  have hifte_bool : forall {sigBig : Sig} (emb : SigLift S sigBig) (RBig : RuleSet sigBig)
      (hExt : ExtendsDisjoint emb (FinATRS.mk (powAllRules M)).toRuleSet RBig)
      {cond y z : Term sigBig} {bv : Bool},
      HasType y (.base (emb.mapSort .bool)) -> HasType z (.base (emb.mapSort .bool)) ->
      EvalOnly RBig cond (emb.mapTerm (boolTermBase (dType := powDefType M) bv)) ->
      AppEquiv RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .ifteBool))) [cond, y, z])
        (if bv then y else z) := fun {_} emb RBig hExt {_ _ _ _} hy hz hb =>
    appEquiv_ifte (dType := powDefType M) (emb := emb) (RBig := RBig) (f := .ifteBool) (ty := .base .bool)
      (hExt.mem_map _ (hmem_own _ (by unfold powOwnRules mkIfteRules; simp)))
      (hExt.mem_map _ (hmem_own _ (by unfold powOwnRules mkIfteRules; simp)))
      (fun pats' rhs' hmem' => by
        match powOwn_allowed_of_mem M hExt (d := .ifteBool) (fun _ h => nomatch h) hmem' with
        | Exists.intro rl (And.intro hrl (And.intro hl hr)) =>
          unfold PowAllowed mkIfteRules at hrl
          rcases List.mem_cons.mp hrl with rfl | h2
          . exact Or.inl (And.intro (Term.mkApps_sym_inj hl).2 hr)
          . rcases List.mem_cons.mp h2 with rfl | hn
            . exact Or.inr (And.intro (Term.mkApps_sym_inj hl).2 hr)
            . exact False.elim (List.not_mem_nil hn))
      hy hz hb
  have hnot_eval : forall {sigBig : Sig} (emb : SigLift S sigBig) (RBig : RuleSet sigBig)
      (hExt : ExtendsDisjoint emb (FinATRS.mk (powAllRules M)).toRuleSet RBig)
      {bTerm : Term sigBig} {bv : Bool},
      EvalOnly RBig bTerm (emb.mapTerm (boolTermBase (dType := powDefType M) bv)) ->
      EvalOnly RBig (.app (.sym (emb.mapSym (BaseSym.defn .notSym))) bTerm)
        (emb.mapTerm (boolTermBase (dType := powDefType M) (!bv))) := by
    intro sigBig emb RBig hExt bTerm bv hb
    let rlT := (powOwnRules M)[2]'(by unfold powOwnRules mkIfteRules; simp)
    let rlF := (powOwnRules M)[3]'(by unfold powOwnRules mkIfteRules; simp)
    have huniqN : forall pats' rhs',
        RBig (Rule.mk (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .notSym))) pats') rhs') ->
        (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .notSym))) pats' = emb.mapTerm rlT.lhs /\
          rhs' = emb.mapTerm rlT.rhs) \/
        (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .notSym))) pats' = emb.mapTerm rlF.lhs /\
          rhs' = emb.mapTerm rlF.rhs) :=
      fun pats' rhs' hm' => by
        match powOwn_allowed_of_mem M hExt (d := .notSym) (fun _ h => nomatch h) hm' with
        | Exists.intro rl (And.intro hrl (And.intro hl hr)) =>
          unfold PowAllowed at hrl
          cases hrl with
          | inl e => subst e; exact Or.inl (And.intro hl hr)
          | inr e => subst e; exact Or.inr (And.intro hl hr)
    cases bv with
    | true =>
      have hst := appEquiv_of_ext_bool_rule emb (RBig := RBig) (f := .notSym)
        (preTys := []) (postTys := []) true (rlM := rlT) (rlO := rlF) rfl rfl
        (hExt.mem_map _ (hmem_own _ (List.getElem_mem _)))
        (hcf rlT (hmem_own _ (List.getElem_mem _))).1.2 huniqN
        (preArgs := []) (postArgs := []) rfl rfl (fun _ h => False.elim (Nat.not_lt_zero _ h))
        (fun _ h => False.elim (Nat.not_lt_zero _ h)) hb
      exact hst.evalOnly (evalOnly_of_data hExt.no_ctor_rules (emb.isData_mapTerm (boolTermBase_isData false)))
    | false =>
      have hst := appEquiv_of_ext_bool_rule emb (RBig := RBig) (f := .notSym)
        (preTys := []) (postTys := []) false (rlM := rlF) (rlO := rlT) rfl rfl
        (hExt.mem_map _ (hmem_own _ (List.getElem_mem _)))
        (hcf rlF (hmem_own _ (List.getElem_mem _))).1.2
        (fun p r hr => match huniqN p r hr with | Or.inl a => Or.inr a | Or.inr b => Or.inl b)
        (preArgs := []) (postArgs := []) rfl rfl (fun _ h => False.elim (Nat.not_lt_zero _ h))
        (fun _ h => False.elim (Nat.not_lt_zero _ h)) hb
      exact hst.evalOnly (evalOnly_of_data hExt.no_ctor_rules (emb.isData_mapTerm (boolTermBase_isData true)))
  have hrep_seed : forall {sigBig : Sig} (emb : SigLift S sigBig) (RBig : RuleSet sigBig)
      (hExt : ExtendsDisjoint emb (FinATRS.mk (powAllRules M)).toRuleSet RBig) (cs : List Bool),
      RepPow emb RBig hExt cs [.app (.sym (emb.mapSym (BaseSym.defn .seed))) (emb.mapTerm (encodeBitsBase cs))]
        (2 ^ M.P cs.length - 1) := by
    intro sigBig emb RBig hExt cs
    let csT := emb.mapTerm (encodeBitsBase (dType := powDefType M) cs)
    have hcsTy : HasType csT (.base (emb.mapSort .list)) := emb.hasType_mapTerm (encodeBitsBase_hasType cs)
    have hFty : HasType (.app (.sym (emb.mapSym (BaseSym.defn .seed))) csT) (emb.mapType fnTy) :=
      HasType.app (emb.hasType_mapTerm (t := .sym (BaseSym.defn .seed)) (ty := .arr (.base .list) fnTy) rfl) hcsTy
    refine Exists.intro rfl (Exists.intro (fun _ => true)
      (And.intro (And.intro hFty (fun i _ u hu => ?_)) (bitSum_all_true _).symm))
    let tysS := .base .list :: M.argTys
    let rlS := (powOwnRules M)[4]'(by unfold powOwnRules mkIfteRules; simp)
    have hst := appEquiv_of_ext_mkVars_rule emb (RBig := RBig) (f := BaseSym.defn .seed) rfl
      (tys := tysS) (rl := rlS) rfl
      (hExt.mem_map _ (hmem_own _ (List.getElem_mem _)))
      (hcf rlS (hmem_own _ (List.getElem_mem _))).1.2
      (fun pats' rhs' hm' => by
        match powOwn_allowed_of_mem M hExt (d := .seed) (fun _ h => nomatch h) hm' with
        | Exists.intro rl (And.intro hrl (And.intro hl hr)) =>
          unfold PowAllowed at hrl; subst hrl; exact And.intro hl hr)
      (args := csT :: u) (by simp [tysS, M.rep_len hu]) (fun j hj => match j, hj with
        | 0, _ => hcsTy | k + 1, hj => M.rep_typed hu k (Nat.lt_of_succ_lt_succ hj))
    rw [Term.mkApps_cons] at hst
    exact hst.evalOnly (evalOnly_of_data hExt.no_ctor_rules (emb.isData_mapTerm (boolTermBase_isData true)))
  have hrep_zero : forall {sigBig : Sig} {emb : SigLift S sigBig} {RBig : RuleSet sigBig}
      {hExt : ExtendsDisjoint emb (FinATRS.mk (powAllRules M)).toRuleSet RBig}
      {cs : List Bool} {vec : List (Term sigBig)} {m : Nat},
      RepPow emb RBig hExt cs vec m ->
      EvalOnly RBig
        (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .zero))) (emb.mapTerm (encodeBitsBase cs) :: vec))
        (emb.mapTerm (boolTermBase (decide (m = 0)))) := by
    intro sigBig emb RBig hExt cs vec m hrep
    match hrep with
    | Exists.intro hlen (Exists.intro b (And.intro hbv hm)) =>
      let F := vec[0]'(by rw [hlen]; exact Nat.zero_lt_one)
      let csT := emb.mapTerm (encodeBitsBase (dType := powDefType M) cs)
      have hcsTy : HasType csT (.base (emb.mapSort .list)) := emb.hasType_mapTerm (encodeBitsBase_hasType cs)
      have hFTy : HasType F (emb.mapType fnTy) := hbv.1
      let embM := emb.comp (powLift M); let hExtM := hExt.comp hExtInner
      have hzero'_ty : forall {u : List (Term sigBig)} {k : Nat}, M.Rep embM RBig hExtM cs u k ->
          HasType (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .zero'))) (csT :: (u ++ [F])))
            (.base (emb.mapSort .bool)) := fun {u k} hu =>
        hasType_emb_mkApps emb (d := .zero') (tys := .base .list :: (M.argTys ++ [fnTy])) (ret := .base .bool)
          (by simp only [powDefType, fnTy]) (by simp [M.rep_len hu]) (fun j hj => match j, hj with
            | 0, _ => hcsTy
            | r + 1, hj => by
              simp only [List.getElem_cons_succ]
              by_cases hlt : r < a
              . rw [List.getElem_append_left (by rw [M.rep_len hu]; exact hlt), List.getElem_append_left hlt]
                exact M.rep_typed hu r hlt
              . have hge := Nat.le_of_not_lt hlt
                rw [List.length_cons, List.length_append, List.length_singleton] at hj
                have hra : r = a := Nat.le_antisymm (Nat.le_of_lt_succ
                  (Nat.lt_of_succ_lt_succ hj)) hge
                subst hra
                rw [List.getElem_append_right (by rw [M.rep_len hu]; exact Nat.le_refl _),
                  List.getElem_append_right (Nat.le_refl _)]
                simp only [a, M.rep_len hu, Nat.sub_self, List.getElem_cons_zero]; exact hFTy)
      have hzero'_step : forall {k : Nat} (hk : k < M.P cs.length) {u : List (Term sigBig)}
          (hu : M.Rep embM RBig hExtM cs u k),
          AppEquiv RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .zero'))) (csT :: (u ++ [F])))
            (if b k then emb.mapTerm (boolTermBase (dType := powDefType M) false)
             else if decide (k = 0) then emb.mapTerm (boolTermBase (dType := powDefType M) true)
             else Term.mkApps (.sym (emb.mapSym (BaseSym.defn .zero')))
               (csT :: (List.ofFn (fun i : Fin a =>
                 Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.inner (M.predSym i))))) (csT :: u)) ++ [F]))) := by
        intro k hk u hu
        let tysZ' := .base .list :: (M.argTys ++ [fnTy])
        let rlZ' := (powOwnRules M)[6]'(by unfold powOwnRules mkIfteRules; simp)
        have hvsZ' : mkVars 0 tysZ' = (0, .base .list) :: (mkVars 1 M.argTys ++ [(1 + a, fnTy)]) := by
          change (0, .base .list) :: mkVars 1 (M.argTys ++ [fnTy]) = _; rw [mkVars_append]; rfl
        have hlZ' : rlZ'.lhs = Term.mkApps (.sym (BaseSym.defn .zero')) ((mkVars 0 tysZ').map Term.var) := by
          simp only [rlZ', powOwnRules]; rw [hvsZ']; simp [List.map_cons, List.map_append]; rfl
        have hstZ' := appEquiv_of_ext_mkVars_rule emb (RBig := RBig) (f := BaseSym.defn .zero') rfl
          (tys := tysZ') (rl := rlZ') hlZ'
          (hExt.mem_map _ (hmem_own _ (List.getElem_mem _)))
          (hcf rlZ' (hmem_own _ (List.getElem_mem _))).1.2
          (fun pats' rhs' hm' => by
            match powOwn_allowed_of_mem M hExt (d := .zero') (fun _ h => nomatch h) hm' with
            | Exists.intro rl (And.intro hrl (And.intro hl hr)) =>
              unfold PowAllowed at hrl; subst hrl; exact And.intro hl hr)
          (args := csT :: (u ++ [F])) (by simp [tysZ', M.rep_len hu]) (fun j hj => match j, hj with
            | 0, _ => hcsTy
            | r + 1, hj => by
              dsimp only [tysZ']
              simp only [List.getElem_cons_succ]
              by_cases hlt : r < a
              . rw [List.getElem_append_left (by rw [M.rep_len hu]; exact hlt), List.getElem_append_left hlt]
                exact M.rep_typed hu r hlt
              . have hge := Nat.le_of_not_lt hlt
                rw [List.length_cons, List.length_append, List.length_singleton] at hj
                have hra : r = a := Nat.le_antisymm (Nat.le_of_lt_succ
                  (Nat.lt_of_succ_lt_succ hj)) hge
                subst hra
                rw [List.getElem_append_right (by rw [M.rep_len hu]; exact Nat.le_refl _),
                  List.getElem_append_right (Nat.le_refl _)]
                simp only [a, M.rep_len hu, Nat.sub_self, List.getElem_cons_zero]; exact hFTy)
        let g := substOfPairs (((mkVars 0 tysZ').map emb.mapVar).zip (csT :: (u ++ [F])))
        have hmapG : (mkVars 0 tysZ').map (fun w => g (emb.mapVar w)) = csT :: (u ++ [F]) :=
          map_substOfPairs_zip_emb emb (noDup_mkVars 0 tysZ') (by simp [tysZ', mkVars_length, M.rep_len hu])
        rw [hvsZ', List.map_cons, List.map_append] at hmapG
        injection hmapG with hg0 hrest
        have hpair := List.append_inj hrest (by simp [mkVars_length, M.rep_len hu])
        have hgF : g (emb.mapVar (1 + a, fnTy)) = F := by
          have hq := congrArg (fun l => l[0]?) hpair.2; exact Option.some.inj hq
        have hrhsEqZ' : (emb.mapTerm rlZ'.rhs).subst g =
            Term.mkApps (.sym (emb.mapSym (BaseSym.defn .ifteBool)))
              [ Term.mkApps F u,
                emb.mapTerm (boolTermBase (dType := powDefType M) false),
                Term.mkApps (.sym (emb.mapSym (BaseSym.defn .ifteBool)))
                  [ Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.inner M.zeroSym)))) (csT :: u),
                    emb.mapTerm (boolTermBase (dType := powDefType M) true),
                    Term.mkApps (.sym (emb.mapSym (BaseSym.defn .zero')))
                      (csT :: (List.ofFn (fun i : Fin a =>
                        Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.inner (M.predSym i)))))
                          (csT :: u)) ++ [F])) ] ] := by
          have hrhs : rlZ'.rhs = Term.mkApps (.sym (BaseSym.defn .ifteBool))
              [ Term.mkApps (.var (1 + a, fnTy)) ((mkVars 1 M.argTys).map Term.var),
                boolTermBase false,
                Term.mkApps (.sym (BaseSym.defn .ifteBool))
                  [ Term.mkApps (.sym (BaseSym.defn (.inner M.zeroSym)))
                      (.var (0, .base BaseSort.list) :: (mkVars 1 M.argTys).map Term.var),
                    boolTermBase true,
                    Term.mkApps (.sym (BaseSym.defn .zero'))
                      (.var (0, .base BaseSort.list) ::
                        ((List.ofFn fun i : Fin a =>
                          Term.mkApps (.sym (BaseSym.defn (.inner (M.predSym i))))
                            (.var (0, .base BaseSort.list) :: (mkVars 1 M.argTys).map Term.var)) ++
                          [.var (1 + a, fnTy)])) ] ] := rfl
          rw [hrhs]
          simp only [subst_mapTerm_mkApps, boolTermBase, List.map_cons, List.map_nil,
            List.map_append, List.map_ofFn, SigLift.mapTerm, Term.subst, List.map_map,
            Function.comp_def, hg0, hgF]
          rw [hpair.1]
        have hstep := Eq.mp (congrArg (AppEquiv RBig _) hrhsEqZ') hstZ'
        have hzM : EvalOnly RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.inner M.zeroSym)))) (csT :: u))
            (emb.mapTerm (boolTermBase (dType := powDefType M) (decide (k = 0)))) := by
          have h0 := M.rep_zero hu; rw [hcsLift emb, hboolLift emb] at h0; exact h0
        have hpM := M.rep_pred hu; rw [hcsLift emb] at hpM
        have htyF : HasType (emb.mapTerm (boolTermBase (dType := powDefType M) false)) (.base (emb.mapSort .bool)) :=
          emb.hasType_mapTerm (t := boolTermBase false) (ty := .base .bool) rfl
        have htyT : HasType (emb.mapTerm (boolTermBase (dType := powDefType M) true)) (.base (emb.mapSort .bool)) :=
          emb.hasType_mapTerm (t := boolTermBase true) (ty := .base .bool) rfl
        have hty_in := HasType.app (HasType.app (HasType.app
          (emb.hasType_mapTerm (t := .sym (BaseSym.defn .ifteBool))
            (ty := .arr (.base .bool) (.arr (.base .bool) (.arr (.base .bool) (.base .bool)))) rfl)
          (hasType_emb_mkApps embM (d := M.zeroSym) (tys := .base .list :: M.argTys) (ret := .base .bool)
            (args := csT :: u) (by rw [M.zeroSym_type, SType.foldr_arr_base]) (congrArg Nat.succ (M.rep_len hu))
            (fun j hj => match j, hj with | 0, _ => hcsTy | r + 1, hj => M.rep_typed hu r (Nat.lt_of_succ_lt_succ hj))))
          htyT) (hzero'_ty hpM)
        have hif1 := hifte_bool emb RBig hExt (bv := b k) htyF hty_in (hbv.2 k hk u hu)
        have hif2 := hifte_bool emb RBig hExt (bv := decide (k = 0)) htyT (hzero'_ty hpM) hzM
        by_cases hbk : b k = true
        . rw [ite_of_true hbk] at hif1 |-; exact hstep.trans hif1
        . rw [ite_of_false hbk] at hif1 |-; exact hstep.trans (hif1.trans hif2)
      have hzero'_eval : forall k (hk : k < M.P cs.length) (u : List (Term sigBig)),
          M.Rep embM RBig hExtM cs u k ->
          EvalOnly RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .zero'))) (csT :: (u ++ [F])))
            (emb.mapTerm (boolTermBase (dType := powDefType M) (allFalseUpTo k b))) := by
        intro k; induction k with
        | zero =>
          intro hk u hu
          have hs := hzero'_step hk hu
          cases hb0 : b 0 with
          | true =>
            rw [ite_of_true hb0] at hs
            have haf : allFalseUpTo 0 b = false := by simp [allFalseUpTo, hb0]
            rw [haf]
            exact hs.evalOnly (evalOnly_of_data hExt.no_ctor_rules (emb.isData_mapTerm (boolTermBase_isData false)))
          | false =>
            rw [ite_of_false (by rw [hb0]; decide)] at hs
            simp only [decide_true, ite_true] at hs
            have haf : allFalseUpTo 0 b = true := by simp [allFalseUpTo, hb0]
            rw [haf]
            exact hs.evalOnly (evalOnly_of_data hExt.no_ctor_rules (emb.isData_mapTerm (boolTermBase_isData true)))
        | succ k' ih =>
          intro hk u hu
          have hs := hzero'_step hk hu
          have hne0 : decide (k' + 1 = 0) = false := by simp
          have hpM := M.rep_pred hu; rw [hcsLift emb] at hpM; simp only [Nat.add_sub_cancel] at hpM
          cases hbk : b (k' + 1) with
          | true =>
            have haf : allFalseUpTo (k' + 1) b = false := by simp [allFalseUpTo, hbk]
            rw [haf]; rw [ite_of_true hbk] at hs
            exact hs.evalOnly (evalOnly_of_data hExt.no_ctor_rules (emb.isData_mapTerm (boolTermBase_isData false)))
          | false =>
            have haf : allFalseUpTo (k' + 1) b = allFalseUpTo k' b := by simp [allFalseUpTo, hbk]
            rw [haf]; rw [ite_of_false (by rw [hbk]; decide), hne0, ite_of_false (by decide)] at hs
            exact hs.evalOnly (ih (Nat.lt_of_succ_lt hk) _ hpM)
      let rlZ := (powOwnRules M)[5]'(by unfold powOwnRules mkIfteRules; simp)
      have hstZ := appEquiv_of_ext_mkVars_rule emb (RBig := RBig) (f := BaseSym.defn .zero) rfl
        (tys := [.base .list, fnTy]) (rl := rlZ) rfl
        (hExt.mem_map _ (hmem_own _ (List.getElem_mem _)))
        (hcf rlZ (hmem_own _ (List.getElem_mem _))).1.2
        (fun pats' rhs' hm' => by
          match powOwn_allowed_of_mem M hExt (d := .zero) (fun _ h => nomatch h) hm' with
          | Exists.intro rl (And.intro hrl (And.intro hl hr)) =>
            unfold PowAllowed at hrl; subst hrl; exact And.intro hl hr)
        (args := [csT, F]) rfl (fun j hj => match j, hj with
          | 0, _ => hcsTy | 1, _ => hFTy
          | _ + 2, hj => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj))))
      let gZ := substOfPairs (((mkVars 0 [.base .list, fnTy]).map emb.mapVar).zip [csT, F])
      have hmapGZ : (mkVars 0 ([.base BaseSort.list, fnTy] : List (SType BaseSort))).map
          (fun w => gZ (emb.mapVar w)) = [csT, F] :=
        map_substOfPairs_zip_emb emb (noDup_mkVars 0 ([.base BaseSort.list, fnTy] : List (SType BaseSort))) rfl
      injection hmapGZ with hg0 hmapGZ2; injection hmapGZ2 with hgF _
      have hrhsEqZ : (emb.mapTerm rlZ.rhs).subst gZ =
          Term.mkApps (.sym (emb.mapSym (BaseSym.defn .zero')))
            (csT ::
              ((List.ofFn fun i : Fin a =>
                .app (.sym (emb.mapSym (BaseSym.defn (.inner (M.seedSym i))))) csT) ++
                [F])) := by
        have hrhsZ : rlZ.rhs = Term.mkApps (.sym (BaseSym.defn .zero'))
            (.var (0, .base BaseSort.list) ::
              ((List.ofFn fun i : Fin a =>
                .app (.sym (BaseSym.defn (.inner (M.seedSym i)))) (.var (0, .base BaseSort.list))) ++
                [.var (1, fnTy)])) := rfl
        rw [hrhsZ]
        simp only [subst_mapTerm_mkApps, List.map_cons, List.map_nil, List.map_append,
          List.map_ofFn, SigLift.mapTerm, Term.subst, Function.comp_def, hg0, hgF]
      have hstepZ := Eq.mp (congrArg (AppEquiv RBig _) hrhsEqZ) hstZ
      have hseeds := M.rep_seed embM RBig hExtM cs; rw [hcsLift emb] at hseeds
      have hp_pos := M.P_pos cs.length
      have hkm : M.P cs.length - 1 < M.P cs.length := Nat.sub_lt hp_pos Nat.zero_lt_one
      have hz_ev := hzero'_eval (M.P cs.length - 1) hkm _ hseeds
      dsimp only [embM, powLift, SigLift.comp, SigLift.ofDefMap] at hz_ev
      have hm_iff : m = 0 <-> (forall i, i <= M.P cs.length - 1 -> b i = false) := by
        rw [hm, bitSum_eq_zero_iff]
        exact Iff.intro (fun h i hi => h i (Nat.lt_of_le_of_lt hi hkm))
          (fun h i hi => h i (Nat.le_sub_one_of_lt hi))
      have hdec : decide (m = 0) = allFalseUpTo (M.P cs.length - 1) b := by
        by_cases hq : m = 0
        . rw [decide_eq_true hq, ((allFalseUpTo_eq_true_iff _ b).mpr (hm_iff.mp hq)).symm]
        . rw [decide_eq_false hq]
          cases haf : allFalseUpTo (M.P cs.length - 1) b with
          | false => rfl
          | true => exact False.elim (hq (hm_iff.mpr ((allFalseUpTo_eq_true_iff _ b).mp haf)))
      rw [hvec1 hlen, hdec]
      exact hstepZ.evalOnly hz_ev
  have hrep_pred : forall {sigBig : Sig} {emb : SigLift S sigBig} {RBig : RuleSet sigBig}
      {hExt : ExtendsDisjoint emb (FinATRS.mk (powAllRules M)).toRuleSet RBig}
      {cs : List Bool} {vec : List (Term sigBig)} {m : Nat},
      RepPow emb RBig hExt cs vec m ->
      RepPow emb RBig hExt cs
        [Term.mkApps (.sym (emb.mapSym (BaseSym.defn .pred))) (emb.mapTerm (encodeBitsBase cs) :: vec)]
        (m - 1) := by
    intro sigBig emb RBig hExt cs vec m hrep
    have hz_all := hrep_zero (hExt := hExt) hrep
    match hrep with
    | Exists.intro hlen (Exists.intro b (And.intro hbv hm)) =>
      let F := vec[0]'(by rw [hlen]; exact Nat.zero_lt_one)
      let csT := emb.mapTerm (encodeBitsBase (dType := powDefType M) cs)
      have hcsTy : HasType csT (.base (emb.mapSort .list)) := emb.hasType_mapTerm (encodeBitsBase_hasType cs)
      have hFTy : HasType F (emb.mapType fnTy) := hbv.1
      let embM := emb.comp (powLift M); let hExtM := hExt.comp hExtInner
      have hty_pred : HasType
          (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .pred))) (csT :: vec)) (emb.mapType fnTy) := by
        rw [hvec1 hlen]
        exact hasType_emb_mkApps emb (d := .pred) (tys := [.base .list, fnTy]) (ret := fnTy) rfl rfl
          (fun j hj => match j, hj with
            | 0, _ => hcsTy | 1, _ => hFTy
            | _ + 2, hj => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj))))
      have hflip : forall {Fc : Term sigBig} {bc : Nat -> Bool} {k : Nat} (hk : k < M.P cs.length)
          {u : List (Term sigBig)},
          RepBitVec emb RBig hExt cs Fc bc -> M.Rep embM RBig hExtM cs u k ->
          RepBitVec emb RBig hExt cs (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .flip))) (csT :: Fc :: u))
            (flipAt k bc) := by
        intro Fc bc k hk u hFc hu
        have hFcTy := hFc.1
        have hflTy1 : HasType (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .flip))) [csT, Fc])
            (emb.mapType (M.argTys.foldr SType.arr fnTy)) :=
          hasType_emb_mkApps emb (d := .flip) (tys := [.base .list, fnTy])
            (ret := M.argTys.foldr SType.arr fnTy) (args := [csT, Fc])
            (by
              unfold powDefType; dsimp only [fnTy, powFnType]
              rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, List.foldr_cons,
                List.foldr_nil, List.foldr_append])
            rfl (fun j hj => match j, hj with
              | 0, _ => hcsTy | 1, _ => hFcTy
              | _ + 2, hj => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj))))
        have hflTy : HasType (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .flip))) (csT :: Fc :: u))
            (emb.mapType fnTy) := by
          have hflTy2 : HasType
              (Term.mkApps (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .flip))) [csT, Fc]) u)
              (emb.mapType fnTy) :=
            hasType_mkApps_of_foldr (tys := M.argTys.map emb.mapType) (ret := emb.mapType fnTy)
              (by
                dsimp only [SigLift.mapType] at hflTy1 |-
                rw [SType.map_foldr_arr] at hflTy1
                exact hflTy1)
              (by rw [List.length_map, M.rep_len hu])
              (fun j hj => by
                rw [List.getElem_map]
                exact M.rep_typed hu j (by rw [M.rep_len hu] at hj; exact hj))
          rw [<- Term.mkApps_append, List.cons_append, List.cons_append, List.nil_append] at hflTy2
          exact hflTy2
        refine And.intro hflTy (fun j hj nVec hnVec => ?_)
        let tysFl := .base .list :: fnTy :: (M.argTys ++ M.argTys)
        let rlFl := (powOwnRules M)[13]'(by unfold powOwnRules mkIfteRules; simp)
        have hvsFl : mkVars 0 tysFl =
            (0, .base .list) :: (1, fnTy) :: (mkVars 2 M.argTys ++ mkVars (2 + a) M.argTys) := by
          change (0, .base .list) :: (1, fnTy) :: mkVars 2 (M.argTys ++ M.argTys) = _; rw [mkVars_append]
        have hlFl : rlFl.lhs = Term.mkApps (.sym (BaseSym.defn .flip)) ((mkVars 0 tysFl).map Term.var) := by
          simp only [rlFl, powOwnRules]; rw [hvsFl]; simp [List.map_cons, List.map_append]; rfl
        have hstFl := appEquiv_of_ext_mkVars_rule emb (RBig := RBig) (f := BaseSym.defn .flip) rfl
          (tys := tysFl) (rl := rlFl) hlFl
          (hExt.mem_map _ (hmem_own _ (List.getElem_mem _)))
          (hcf rlFl (hmem_own _ (List.getElem_mem _))).1.2
          (fun pats' rhs' hm' => by
            match powOwn_allowed_of_mem M hExt (d := .flip) (fun _ h => nomatch h) hm' with
            | Exists.intro rl (And.intro hrl (And.intro hl hr)) =>
              unfold PowAllowed at hrl; subst hrl; exact And.intro hl hr)
          (args := csT :: Fc :: (u ++ nVec)) (by simp [tysFl, M.rep_len hu, M.rep_len hnVec])
          (fun r hr => match r, hr with
            | 0, _ => hcsTy | 1, _ => hFcTy
            | q + 2, hr => by
              simp only [tysFl, List.getElem_cons_succ]
              by_cases hlt : q < a
              . rw [List.getElem_append_left (by rw [M.rep_len hu]; exact hlt),
                  List.getElem_append_left hlt]
                exact M.rep_typed hu q hlt
              . have hge := Nat.le_of_not_lt hlt
                have jq : q - a < a := by
                  simp only [tysFl, List.length_cons, List.length_append] at hr
                  exact Nat.sub_lt_left_of_lt_add hge (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hr))
                have hqT : q < (M.argTys ++ M.argTys).length :=
                  Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hr)
                have hqU : q < (u ++ nVec).length := by
                  rw [List.length_append, M.rep_len hu, M.rep_len hnVec, <- List.length_append]; exact hqT
                have hArg : (u ++ nVec)[q]'hqU = nVec[q - a]'(by rw [M.rep_len hnVec]; exact jq) := by
                  rw [List.getElem_append_right (by rw [M.rep_len hu]; exact hge)]
                  simp only [M.rep_len hu, a]
                have hTy : (M.argTys ++ M.argTys)[q]'hqT = M.argTys[q - a]'jq := by
                  rw [List.getElem_append_right (by exact hge)]
                change HasType ((u ++ nVec)[q]'hqU) (emb.mapType ((M.argTys ++ M.argTys)[q]'hqT))
                rw [hArg, hTy]
                exact M.rep_typed hnVec (q - a) jq)
        let g := substOfPairs (((mkVars 0 tysFl).map emb.mapVar).zip (csT :: Fc :: (u ++ nVec)))
        have hmapG : (mkVars 0 tysFl).map (fun w => g (emb.mapVar w)) = csT :: Fc :: (u ++ nVec) :=
          map_substOfPairs_zip_emb emb (noDup_mkVars 0 tysFl)
            (by simp [tysFl, mkVars_length, M.rep_len hu, M.rep_len hnVec])
        rw [hvsFl, List.map_cons, List.map_cons, List.map_append] at hmapG
        injection hmapG with hg0 hrest; injection hrest with hgF hrest2
        have hpair := List.append_inj hrest2 (by simp [mkVars_length, M.rep_len hu])
        have hrhsEqFl : (emb.mapTerm rlFl.rhs).subst g =
            Term.mkApps (.sym (emb.mapSym (BaseSym.defn .ifteBool)))
              [ Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.inner M.equalSym)))) (csT :: (u ++ nVec)),
                .app (.sym (emb.mapSym (BaseSym.defn .notSym))) (Term.mkApps Fc nVec),
                Term.mkApps Fc nVec ] := by
          have hrhsFl : rlFl.rhs = Term.mkApps (.sym (BaseSym.defn .ifteBool))
              [ Term.mkApps (.sym (BaseSym.defn (.inner M.equalSym)))
                  (.var (0, .base BaseSort.list) ::
                    ((mkVars 2 M.argTys).map Term.var ++ (mkVars (2 + a) M.argTys).map Term.var)),
                .app (.sym (BaseSym.defn .notSym))
                  (Term.mkApps (.var (1, fnTy)) ((mkVars (2 + a) M.argTys).map Term.var)),
                Term.mkApps (.var (1, fnTy)) ((mkVars (2 + a) M.argTys).map Term.var) ] := rfl
          rw [hrhsFl]
          simp only [subst_mapTerm_mkApps, List.map_cons, List.map_nil, List.map_append,
            SigLift.mapTerm, Term.subst, List.map_map, Function.comp_def, hg0, hgF]
          rw [hpair.1, hpair.2]
        have hstepFl := Eq.mp (congrArg (AppEquiv RBig _) hrhsEqFl) hstFl
        have heq_kj : EvalOnly RBig
            (Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.inner M.equalSym)))) (csT :: (u ++ nVec)))
            (emb.mapTerm (boolTermBase (dType := powDefType M) (decide (k = j)))) := by
          have h0 := M.rep_equal hu hnVec; rw [hcsLift emb, hboolLift emb] at h0; exact h0
        have hFnVec := hty_appF emb RBig hExt hFcTy hnVec
        have hnotTy : HasType (.app (.sym (emb.mapSym (BaseSym.defn .notSym))) (Term.mkApps Fc nVec))
            (.base (emb.mapSort .bool)) :=
          HasType.app (emb.hasType_mapTerm (t := .sym (BaseSym.defn .notSym))
            (ty := .arr (.base .bool) (.base .bool)) rfl) hFnVec
        have hif := hifte_bool emb RBig hExt (bv := decide (k = j)) hnotTy hFnVec heq_kj
        rw [<- Term.mkApps_append, List.cons_append, List.cons_append]
        unfold flipAt
        by_cases hjk : j = k
        . subst hjk; rw [decide_eq_true rfl, ite_of_true rfl] at hif; rw [ite_of_true rfl]
          exact (hstepFl.trans hif).evalOnly (hnot_eval emb RBig hExt (hFc.2 j hj nVec hnVec))
        . have hkj : Not (k = j) := fun e => hjk e.symm
          rw [decide_eq_false hkj, ite_of_false Bool.false_ne_true] at hif; rw [ite_of_false hjk]
          exact (hstepFl.trans hif).evalOnly (hFc.2 j hj nVec hnVec)
      have hpredhelp_step : forall {Fc : Term sigBig} {u : List (Term sigBig)} {k : Nat},
          HasType Fc (emb.mapType fnTy) -> M.Rep embM RBig hExtM cs u k ->
          AppEquiv RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .predhelp))) (csT :: Fc :: u))
            (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .checkbit)))
              (csT :: Term.mkApps Fc u ::
                Term.mkApps (.sym (emb.mapSym (BaseSym.defn .flip))) (csT :: Fc :: u) :: u)) := by
        intro Fc u k hFc hu
        let tysPH := .base .list :: fnTy :: M.argTys
        let rlPH := (powOwnRules M)[10]'(by unfold powOwnRules mkIfteRules; simp)
        have hvsPH : mkVars 0 tysPH = (0, .base .list) :: (1, fnTy) :: mkVars 2 M.argTys := rfl
        have hstPH := appEquiv_of_ext_mkVars_rule emb (RBig := RBig) (f := BaseSym.defn .predhelp) rfl
          (tys := tysPH) (rl := rlPH) rfl
          (hExt.mem_map _ (hmem_own _ (List.getElem_mem _)))
          (hcf rlPH (hmem_own _ (List.getElem_mem _))).1.2
          (fun pats' rhs' hm' => by
            match powOwn_allowed_of_mem M hExt (d := .predhelp) (fun _ h => nomatch h) hm' with
            | Exists.intro rl (And.intro hrl (And.intro hl hr)) =>
              unfold PowAllowed at hrl; subst hrl; exact And.intro hl hr)
          (args := csT :: Fc :: u) (by simp [tysPH, M.rep_len hu])
          (fun j hj => match j, hj with
            | 0, _ => hcsTy | 1, _ => hFc
            | r + 2, hj =>
              M.rep_typed hu r (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)))
        let gPH := substOfPairs (((mkVars 0 tysPH).map emb.mapVar).zip (csT :: Fc :: u))
        have hmapPH : (mkVars 0 tysPH).map (fun w => gPH (emb.mapVar w)) = csT :: Fc :: u :=
          map_substOfPairs_zip_emb emb (noDup_mkVars 0 tysPH) (by simp [tysPH, mkVars_length, M.rep_len hu])
        rw [hvsPH, List.map_cons, List.map_cons] at hmapPH
        injection hmapPH with hg0 hrest; injection hrest with hgF hgu
        refine Eq.mp (congrArg (AppEquiv RBig _) ?_) hstPH
        change (emb.mapTerm rlPH.rhs).subst gPH = _
        have hrhsPH : rlPH.rhs = Term.mkApps (.sym (BaseSym.defn .checkbit))
            (.var (0, .base BaseSort.list) ::
              Term.mkApps (.var (1, fnTy)) ((mkVars 2 M.argTys).map Term.var) ::
              Term.mkApps (.sym (BaseSym.defn .flip))
                (.var (0, .base BaseSort.list) :: .var (1, fnTy) :: (mkVars 2 M.argTys).map Term.var) ::
              (mkVars 2 M.argTys).map Term.var) := rfl
        rw [hrhsPH]
        simp only [subst_mapTerm_mkApps, List.map_cons, SigLift.mapTerm, Term.subst,
          List.map_map, Function.comp_def, hg0, hgF]
        rw [hgu]
      have hcheckbit_step : forall {bTerm F' : Term sigBig} {u : List (Term sigBig)} {k : Nat} (bv : Bool),
          HasType F' (emb.mapType fnTy) -> M.Rep embM RBig hExtM cs u k ->
          EvalOnly RBig bTerm (emb.mapTerm (boolTermBase (dType := powDefType M) bv)) ->
          AppEquiv RBig (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .checkbit))) (csT :: bTerm :: F' :: u))
            (if bv then F' else Term.mkApps (.sym (emb.mapSym (BaseSym.defn .predhelp)))
              (csT :: F' :: List.ofFn fun i : Fin a =>
                Term.mkApps (.sym (emb.mapSym (BaseSym.defn (.inner (M.predSym i))))) (csT :: u))) := by
        intro bTerm F' u k bv hF' hu hbTerm
        let rlCT := (powOwnRules M)[11]'(by unfold powOwnRules mkIfteRules; simp)
        let rlCF := (powOwnRules M)[12]'(by unfold powOwnRules mkIfteRules; simp)
        have huniqCB : forall pats' rhs',
            RBig (Rule.mk (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .checkbit))) pats') rhs') ->
            (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .checkbit))) pats' = emb.mapTerm rlCT.lhs /\
              rhs' = emb.mapTerm rlCT.rhs) \/
            (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .checkbit))) pats' = emb.mapTerm rlCF.lhs /\
              rhs' = emb.mapTerm rlCF.rhs) := fun pats' rhs' hm' => by
          match powOwn_allowed_of_mem M hExt (d := .checkbit) (fun _ h => nomatch h) hm' with
          | Exists.intro rl (And.intro hrl (And.intro hl hr)) =>
            unfold PowAllowed at hrl
            cases hrl with
            | inl e => subst e; exact Or.inl (And.intro hl hr)
            | inr e => subst e; exact Or.inr (And.intro hl hr)
        have hlCT : rlCT.lhs = Term.mkApps (.sym (BaseSym.defn .checkbit))
            ((mkVars 0 ([.base BaseSort.list] : List (SType BaseSort))).map Term.var ++
              .sym (BaseSym.ctor BaseCtor.cTrue) :: (mkVars 1 (fnTy :: M.argTys)).map Term.var) := rfl
        have hlCF : rlCF.lhs = Term.mkApps (.sym (BaseSym.defn .checkbit))
            ((mkVars 0 ([.base BaseSort.list] : List (SType BaseSort))).map Term.var ++
              .sym (BaseSym.ctor BaseCtor.cFalse) :: (mkVars 1 (fnTy :: M.argTys)).map Term.var) := rfl
        let gCB := substOfPairs (((mkVars 0 ([.base .list] ++ (fnTy :: M.argTys))).map emb.mapVar).zip (csT :: F' :: u))
        have hmapCB : (mkVars 0 ([.base .list] ++ (fnTy :: M.argTys))).map
            (fun w => gCB (emb.mapVar w)) = csT :: F' :: u :=
          map_substOfPairs_zip_emb emb (noDup_mkVars 0 _) (by simp [mkVars_length, M.rep_len hu])
        change (gCB (emb.mapVar (0, .base .list)) :: gCB (emb.mapVar (1, fnTy)) ::
          (mkVars 2 M.argTys).map (fun w => gCB (emb.mapVar w))) = csT :: F' :: u at hmapCB
        injection hmapCB with hg0 hrestCB; injection hrestCB with hgF' hgu
        cases bv with
        | true =>
          have hst := appEquiv_of_ext_bool_rule emb (RBig := RBig) (f := .checkbit)
            (preTys := [.base .list]) (postTys := fnTy :: M.argTys) true
            (rlM := rlCT) (rlO := rlCF) hlCT hlCF
            (hExt.mem_map _ (hmem_own _ (List.getElem_mem _)))
            (hcf rlCT (hmem_own _ (List.getElem_mem _))).1.2 huniqCB
            (preArgs := [csT]) (postArgs := F' :: u) rfl (by simp [M.rep_len hu])
            (fun j hj => match j, hj with
              | 0, _ => hcsTy
              | _ + 1, hj => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hj)))
            (fun j hj => match j, hj with | 0, _ => hF' | r + 1, hj => M.rep_typed hu r (Nat.lt_of_succ_lt_succ hj))
            hbTerm
          refine Eq.mp (congrArg (AppEquiv RBig _) ?_) hst
          change (emb.mapTerm rlCT.rhs).subst gCB = _
          have hrhsCT : rlCT.rhs = .var (1, fnTy) := rfl
          rw [hrhsCT]
          simp only [SigLift.mapTerm, Term.subst, hgF']; rw [ite_of_true True.intro]
        | false =>
          have hst := appEquiv_of_ext_bool_rule emb (RBig := RBig) (f := .checkbit)
            (preTys := [.base .list]) (postTys := fnTy :: M.argTys) false
            (rlM := rlCF) (rlO := rlCT) hlCF hlCT
            (hExt.mem_map _ (hmem_own _ (List.getElem_mem _)))
            (hcf rlCF (hmem_own _ (List.getElem_mem _))).1.2
            (fun p r hm => match huniqCB p r hm with | Or.inl a => Or.inr a | Or.inr b => Or.inl b)
            (preArgs := [csT]) (postArgs := F' :: u) rfl (by simp [M.rep_len hu])
            (fun j hj => match j, hj with
              | 0, _ => hcsTy
              | _ + 1, hj => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hj)))
            (fun j hj => match j, hj with | 0, _ => hF' | r + 1, hj => M.rep_typed hu r (Nat.lt_of_succ_lt_succ hj))
            hbTerm
          refine Eq.mp (congrArg (AppEquiv RBig _) ?_) hst
          change (emb.mapTerm rlCF.rhs).subst gCB = _
          have hrhsCF : rlCF.rhs = Term.mkApps (.sym (BaseSym.defn .predhelp))
              (.var (0, .base BaseSort.list) :: .var (1, fnTy) ::
                List.ofFn fun i : Fin a =>
                  Term.mkApps (.sym (BaseSym.defn (.inner (M.predSym i))))
                    (.var (0, .base BaseSort.list) :: (mkVars 2 M.argTys).map Term.var)) := rfl
          rw [hrhsCF]
          simp only [subst_mapTerm_mkApps, List.map_cons, List.map_ofFn,
            SigLift.mapTerm, Term.subst, List.map_map, Function.comp_def, hg0, hgF']
          rw [hgu, ite_of_false (by decide)]
      have hpredhelp_hit : forall {k : Nat} (hk : k < M.P cs.length) {Fc : Term sigBig} {bc : Nat -> Bool}
          {u : List (Term sigBig)},
          RepBitVec emb RBig hExt cs Fc bc -> M.Rep embM RBig hExtM cs u k -> bc k = true ->
          RepBitVec emb RBig hExt cs (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .predhelp))) (csT :: Fc :: u))
            (flipAt k bc) /\
          bitSum (M.P cs.length) (flipAt k bc) + 2 ^ (M.P cs.length - 1 - k) = bitSum (M.P cs.length) bc := by
        intro k hk Fc bc u hFc hu hbk
        have hfl := hflip hk hFc hu
        have hFu := hFc.2 k hk u hu; rw [hbk] at hFu
        have hae := (hpredhelp_step hFc.1 hu).trans (hcheckbit_step true hfl.1 hu hFu)
        simp only [ite_true] at hae
        have hphTy : HasType (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .predhelp))) (csT :: Fc :: u))
            (emb.mapType fnTy) :=
          hasType_emb_mkApps emb (d := .predhelp) (tys := .base .list :: fnTy :: M.argTys) (ret := fnTy) rfl
            (by simp [M.rep_len hu]) (fun j hj => match j, hj with
              | 0, _ => hcsTy | 1, _ => hFc.1
              | r + 2, hj =>
                M.rep_typed hu r (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)))
        exact And.intro (hrepBitVec_appEquiv (hExt := hExt) hfl hphTy hae) (bitSum_flipAt_true _ k bc hk hbk)
      have hpredhelp_ok : forall (k : Nat) (hk : k < M.P cs.length) (Fc : Term sigBig) (bc : Nat -> Bool)
          (u : List (Term sigBig)),
          RepBitVec emb RBig hExt cs Fc bc -> M.Rep embM RBig hExtM cs u k ->
          (Exists fun i => i <= k /\ bc i = true) ->
          Exists fun b' : Nat -> Bool =>
            RepBitVec emb RBig hExt cs (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .predhelp))) (csT :: Fc :: u)) b' /\
            bitSum (M.P cs.length) b' + 2 ^ (M.P cs.length - 1 - k) = bitSum (M.P cs.length) bc := by
        intro k; induction k with
        | zero =>
          intro hk Fc bc u hFc hu hex
          have hb0 : bc 0 = true := by
            match hex with
            | Exists.intro i (And.intro hi hbi) =>
              have hi0 := Nat.eq_zero_of_le_zero hi; subst hi0; exact hbi
          exact Exists.intro (flipAt 0 bc) (hpredhelp_hit hk hFc hu hb0)
        | succ k' ih =>
          intro hk Fc bc u hFc hu hex
          cases hbk : bc (k' + 1) with
          | true => exact Exists.intro (flipAt (k' + 1) bc) (hpredhelp_hit hk hFc hu hbk)
          | false =>
            have hex' : Exists fun i => i <= k' /\ flipAt (k' + 1) bc i = true := by
              match hex with
              | Exists.intro i (And.intro hi hbi) =>
                cases Nat.eq_or_lt_of_le hi with
                | inl e => rw [e, hbk] at hbi; cases hbi
                | inr hlt =>
                  have hik : i <= k' := Nat.le_of_lt_succ hlt
                  exact Exists.intro i
                    (And.intro hik (by unfold flipAt; rw [ite_of_false (Nat.ne_of_lt hlt)]; exact hbi))
            have hfl := hflip hk hFc hu
            have hpM := M.rep_pred hu; rw [hcsLift emb] at hpM; simp only [Nat.add_sub_cancel] at hpM
            match ih (Nat.lt_of_succ_lt hk) _ (flipAt (k' + 1) bc) _ hfl hpM hex' with
            | Exists.intro b' (And.intro hb' hsum') =>
              have hFu := hFc.2 (k' + 1) hk u hu; rw [hbk] at hFu
              have hae := (hpredhelp_step hFc.1 hu).trans (hcheckbit_step false hfl.1 hu hFu)
              rw [ite_of_false Bool.false_ne_true] at hae
              have hphTy : HasType (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .predhelp))) (csT :: Fc :: u))
                  (emb.mapType fnTy) :=
                hasType_emb_mkApps emb (d := .predhelp) (tys := .base .list :: fnTy :: M.argTys) (ret := fnTy) rfl
                  (by simp [M.rep_len hu]) (fun j hj => match j, hj with
                    | 0, _ => hcsTy | 1, _ => hFc.1
                    | r + 2, hj => M.rep_typed hu r (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)))
              refine Exists.intro b' (And.intro (hrepBitVec_appEquiv (hExt := hExt) hb' hphTy hae) ?_)
              have hfl_sum := bitSum_flipAt_false (M.P cs.length) (k' + 1) bc hk hbk
              have hpow : M.P cs.length - 1 - k' = (M.P cs.length - 1 - (k' + 1)) + 1 := by
                rw [<- Nat.sub_sub]
                exact (Nat.sub_add_cancel
                  (Nat.sub_pos_of_lt (Nat.lt_of_succ_le (Nat.le_sub_one_of_lt hk)))).symm
              rw [hfl_sum, hpow, Nat.pow_succ, Nat.mul_two, <- Nat.add_assoc] at hsum'
              exact Nat.add_right_cancel hsum'
      let rlP := (powOwnRules M)[7]'(by unfold powOwnRules mkIfteRules; simp)
      have hstP := appEquiv_of_ext_mkVars_rule emb (RBig := RBig) (f := BaseSym.defn .pred) rfl
        (tys := [.base .list, fnTy]) (rl := rlP) rfl
        (hExt.mem_map _ (hmem_own _ (List.getElem_mem _)))
        (hcf rlP (hmem_own _ (List.getElem_mem _))).1.2
        (fun pats' rhs' hm' => by
          match powOwn_allowed_of_mem M hExt (d := .pred) (fun _ h => nomatch h) hm' with
          | Exists.intro rl (And.intro hrl (And.intro hl hr)) =>
            unfold PowAllowed at hrl; subst hrl; exact And.intro hl hr)
        (args := [csT, F]) rfl (fun j hj => match j, hj with
          | 0, _ => hcsTy | 1, _ => hFTy
          | _ + 2, hj => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj))))
      let gP := substOfPairs (((mkVars 0 [.base .list, fnTy]).map emb.mapVar).zip [csT, F])
      have hmapGP : (mkVars 0 ([.base BaseSort.list, fnTy] : List (SType BaseSort))).map
          (fun w => gP (emb.mapVar w)) = [csT, F] :=
        map_substOfPairs_zip_emb emb (noDup_mkVars 0 ([.base BaseSort.list, fnTy] : List (SType BaseSort))) rfl
      injection hmapGP with hg0P hmapGP2; injection hmapGP2 with hgFP _
      have hrhsEqP : (emb.mapTerm rlP.rhs).subst gP =
          Term.mkApps (.sym (emb.mapSym (BaseSym.defn .predtest)))
            [ csT,
              Term.mkApps (.sym (emb.mapSym (BaseSym.defn .zero))) [csT, F],
              F ] := by
        have hrhsP : rlP.rhs = Term.mkApps (.sym (BaseSym.defn .predtest))
            [ .var (0, .base BaseSort.list),
              Term.mkApps (.sym (BaseSym.defn .zero)) [.var (0, .base BaseSort.list), .var (1, fnTy)],
              .var (1, fnTy) ] := rfl
        rw [hrhsP]
        simp only [subst_mapTerm_mkApps, List.map_cons, List.map_nil,
          SigLift.mapTerm, Term.subst, hg0P, hgFP]
      have hstepP := Eq.mp (congrArg (AppEquiv RBig _) hrhsEqP) hstP
      let rlPT := (powOwnRules M)[8]'(by unfold powOwnRules mkIfteRules; simp)
      let rlPF := (powOwnRules M)[9]'(by unfold powOwnRules mkIfteRules; simp)
      have huniqPT : forall pats' rhs',
          RBig (Rule.mk (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .predtest))) pats') rhs') ->
          (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .predtest))) pats' = emb.mapTerm rlPT.lhs /\
            rhs' = emb.mapTerm rlPT.rhs) \/
          (Term.mkApps (.sym (emb.mapSym (BaseSym.defn .predtest))) pats' = emb.mapTerm rlPF.lhs /\
            rhs' = emb.mapTerm rlPF.rhs) := fun pats' rhs' hm' => by
        match powOwn_allowed_of_mem M hExt (d := .predtest) (fun _ h => nomatch h) hm' with
        | Exists.intro rl (And.intro hrl (And.intro hl hr)) =>
          unfold PowAllowed at hrl
          cases hrl with
          | inl e => subst e; exact Or.inl (And.intro hl hr)
          | inr e => subst e; exact Or.inr (And.intro hl hr)
      let zTerm := Term.mkApps (.sym (emb.mapSym (BaseSym.defn .zero))) [csT, F]
      have hz_all' : EvalOnly RBig zTerm (emb.mapTerm (boolTermBase (dType := powDefType M) (decide (m = 0)))) := by
        rw [hvec1 hlen] at hz_all; exact hz_all
      subst hm
      cases hmv : bitSum (M.P cs.length) b with
      | zero =>
        rw [hmv] at hz_all'; simp only [decide_true] at hz_all'
        have hstPT := appEquiv_of_ext_bool_rule emb (RBig := RBig) (f := .predtest)
          (preTys := [.base .list]) (postTys := [fnTy]) true (rlM := rlPT) (rlO := rlPF) rfl rfl
          (hExt.mem_map _ (hmem_own _ (List.getElem_mem _)))
          (hcf rlPT (hmem_own _ (List.getElem_mem _))).1.2 huniqPT
          (preArgs := [csT]) (postArgs := [F]) rfl rfl
          (fun j hj => match j, hj with
            | 0, _ => hcsTy
            | _ + 1, hj => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hj)))
          (fun j hj => match j, hj with
            | 0, _ => hFTy
            | _ + 1, hj => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hj)))
          hz_all'
        have hmapGPT : (mkVars 0 ([.base BaseSort.list, fnTy] : List (SType BaseSort))).map
            (fun w => substOfPairs (((mkVars 0 ([.base BaseSort.list, fnTy] :
              List (SType BaseSort))).map emb.mapVar).zip [csT, F]) (emb.mapVar w)) =
            [csT, F] :=
          map_substOfPairs_zip_emb emb
            (noDup_mkVars 0 ([.base BaseSort.list, fnTy] : List (SType BaseSort))) rfl
        injection hmapGPT with _ hrestPT; injection hrestPT with hgFPT _
        have hrhsEqPT : (emb.mapTerm rlPT.rhs).subst
            (substOfPairs (((mkVars 0 ([.base BaseSort.list, fnTy] :
              List (SType BaseSort))).map emb.mapVar).zip [csT, F])) = F := by
          have hrhsPT : rlPT.rhs = .var (1, fnTy) := rfl
          rw [hrhsPT]
          simp only [SigLift.mapTerm, Term.subst, hgFPT]
        have hstepPT := Eq.mp (congrArg (AppEquiv RBig _) hrhsEqPT) hstPT
        have hae := hstepP.trans hstepPT
        rw [hvec1 hlen] at hty_pred |-
        exact Exists.intro rfl (Exists.intro b (And.intro (hrepBitVec_appEquiv (hExt := hExt) hbv hty_pred hae)
          (by rw [hmv])))
      | succ m' =>
        have hdecF : decide (m' + 1 = 0) = false := by simp
        rw [hmv, hdecF] at hz_all'
        have hstPF := appEquiv_of_ext_bool_rule emb (RBig := RBig) (f := .predtest)
          (preTys := [.base .list]) (postTys := [fnTy]) false (rlM := rlPF) (rlO := rlPT) rfl rfl
          (hExt.mem_map _ (hmem_own _ (List.getElem_mem _)))
          (hcf rlPF (hmem_own _ (List.getElem_mem _))).1.2
          (fun p r hm => match huniqPT p r hm with | Or.inl a => Or.inr a | Or.inr b => Or.inl b)
          (preArgs := [csT]) (postArgs := [F]) rfl rfl
          (fun j hj => match j, hj with
            | 0, _ => hcsTy
            | _ + 1, hj => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hj)))
          (fun j hj => match j, hj with
            | 0, _ => hFTy
            | _ + 1, hj => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hj)))
          hz_all'
        have hmapGPF : (mkVars 0 ([.base BaseSort.list, fnTy] : List (SType BaseSort))).map
            (fun w => substOfPairs (((mkVars 0 ([.base BaseSort.list, fnTy] :
              List (SType BaseSort))).map emb.mapVar).zip [csT, F]) (emb.mapVar w)) =
            [csT, F] :=
          map_substOfPairs_zip_emb emb
            (noDup_mkVars 0 ([.base BaseSort.list, fnTy] : List (SType BaseSort))) rfl
        injection hmapGPF with hg0PF hrestPF; injection hrestPF with hgFPF _
        have hrhsEqPF : (emb.mapTerm rlPF.rhs).subst
            (substOfPairs (((mkVars 0 ([.base BaseSort.list, fnTy] :
              List (SType BaseSort))).map emb.mapVar).zip [csT, F])) =
            Term.mkApps (.sym (emb.mapSym (BaseSym.defn PowDef.predhelp)))
              (csT :: F :: List.ofFn fun i : Fin a =>
                .app (.sym (emb.mapSym (BaseSym.defn (.inner (M.seedSym i))))) csT) := by
          have hrhsPF : rlPF.rhs = Term.mkApps (.sym (BaseSym.defn .predhelp))
              (.var (0, .base BaseSort.list) :: .var (1, fnTy) ::
                List.ofFn fun i : Fin a =>
                  .app (.sym (BaseSym.defn (.inner (M.seedSym i))))
                    (.var (0, .base BaseSort.list))) := rfl
          rw [hrhsPF]
          simp only [subst_mapTerm_mkApps, List.map_cons, List.map_ofFn,
            SigLift.mapTerm, Term.subst, Function.comp_def, hg0PF, hgFPF]
        have hstepPF := Eq.mp (congrArg (AppEquiv RBig _) hrhsEqPF) hstPF
        have hseeds := M.rep_seed embM RBig hExtM cs; rw [hcsLift emb] at hseeds
        have hp_pos := M.P_pos cs.length
        have hkm : M.P cs.length - 1 < M.P cs.length := Nat.sub_lt hp_pos Nat.zero_lt_one
        have hex : Exists fun i => i <= M.P cs.length - 1 /\ b i = true := by
          match exists_true_of_bitSum_pos (M.P cs.length) b (by rw [hmv]; exact Nat.zero_lt_succ m') with
          | Exists.intro i (And.intro hi hbi) => exact Exists.intro i (And.intro (Nat.le_sub_one_of_lt hi) hbi)
        match hpredhelp_ok (M.P cs.length - 1) hkm F b _ hbv hseeds hex with
        | Exists.intro b' (And.intro hb' hsum') =>
          rw [Nat.sub_self, Nat.pow_zero, hmv] at hsum'
          have hsum_eq : bitSum (M.P cs.length) b' = m' := Nat.succ.inj hsum'
          have hae := hstepP.trans hstepPF
          rw [hvec1 hlen] at hty_pred |-
          exact Exists.intro rfl (Exists.intro b' (And.intro (hrepBitVec_appEquiv (hExt := hExt) hb' hty_pred hae)
            (Nat.succ_sub_one m' |>.trans hsum_eq.symm)))
  exact {
    Def := PowDef M.Def
    decDef := inferInstance
    allDefs := PowDef.allDefs M.allDefs
    allDefs_complete := PowDef.allDefs_complete M.allDefs_complete
    defType := powDefType M
    rules := powAllRules M
    validCF := hcf
    argTys := [fnTy]
    P := fun n => 2 ^ M.P n
    P_pos := fun n => Nat.pow_pos Nat.zero_lt_two
    orderBound := M.orderBound + 1
    orderBound_pos := Nat.succ_le_succ (Nat.zero_le _)
    defType_order_le := powDefType_order_le M
    argTys_order_lt := fun ty hty => by
      cases List.mem_cons.mp hty with
      | inl e => subst e; exact Nat.succ_le_succ (powFnType_order_le M)
      | inr hn => exact False.elim (List.not_mem_nil hn)
    seedSym := fun _ => .seed
    zeroSym := .zero
    predSym := fun _ => .pred
    seedSym_type := fun i => match i with
      | Fin.mk 0 _ => rfl | Fin.mk (_ + 1) hk => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hk))
    zeroSym_type := rfl
    predSym_type := fun i => match i with
      | Fin.mk 0 _ => rfl | Fin.mk (_ + 1) hk => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hk))
    Rep := RepPow
    rep_len := fun h => by match h with | Exists.intro hlen _ => exact hlen
    rep_lt := fun h => by
      match h with
      | Exists.intro _ (Exists.intro b (And.intro _ hm)) =>
        rw [hm]; exact bitSum_lt_two_pow _ b
    rep_typed := fun h i hi => match i, hi with
      | 0, _ => by match h with | Exists.intro _ (Exists.intro _ (And.intro hbv _)) => exact hbv.1
      | _ + 1, hi => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hi))
    rep_appEquiv := fun {sigBig emb RBig hExt cs v1 v2 m} hrep hlen ha ht => by
      match hrep with
      | Exists.intro hlen0 (Exists.intro b (And.intro hbv hm)) =>
        exact Exists.intro hlen (Exists.intro b
          (And.intro (hrepBitVec_appEquiv (hExt := hExt) hbv (ht 0 Nat.zero_lt_one) (ha 0 Nat.zero_lt_one)) hm))
    rep_seed := fun emb RBig hExt cs => by
      simpa only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.isValue] using hrep_seed emb RBig hExt cs
    rep_zero := fun {sigBig emb RBig hExt cs vec m} h => hrep_zero (hExt := hExt) h
    rep_pred := fun {sigBig emb RBig hExt cs vec m} hrep => by
      simpa only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.isValue] using hrep_pred (hExt := hExt) hrep
  }

end PNP.KopS17
