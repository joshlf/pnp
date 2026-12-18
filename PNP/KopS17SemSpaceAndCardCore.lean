/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KopS17CountingModulesCore

/-!
# Finite Higher-Order Term Representation Space and Tower Bounds (Kop & Simonsen 2017, Sec. 5)

Self-contained Lean 4 formalization of the finite higher-order term representation space
`[[sigma]]_B`, computable currying/application and extensionality laws, and the exponential-tower
cardinality and statement-count upper bounds (Lemma 5.4), from:
- Cynthia Kop and Jakob Grue Simonsen,
  *"Complexity Hierarchies and Higher-order Cons-free Term Rewriting"*,
  *Logical Methods in Computer Science* (LMCS), Vol. 13(3:8), 2017,
  `doi:10.23638/lmcs-13(3:8)2017`, `arXiv:1611.10334`.

## Contents

1. **List Helpers, Base-Sort Buckets, and Computable Term Representations (`SemVal`):**
   - `memBool`, `dedupList`, `idxOf?`, `baseBucket`, `packDigits` / `getDigit`, `semCard`,
     `semMem` / `semSingleton`, `semApp` / `semLam`, `applyList` / `packCurry`, and extensionality.
2. **Tower Cardinality Bounds (Lemma 5.4):**
   - `semCard_le_exp2Tower` (`semCard B ty <= exp2Tower (K + 1) (d ^ K * B.length)`),
     `symStmtCount_le_exp2Tower`, and `totalStmtCount_le_exp2Tower`.
-/

set_option autoImplicit false

namespace PNP.KopS17

open PNP.Huet80AbstractRewritingCore

/-! ## Section 1: List Utilities, Base Buckets, and Computable Term Representations -/

/-- Decidable list membership returning `Bool`. -/
def memBool {alpha : Type} [DecidableEq alpha] (x : alpha) : List alpha -> Bool
  | [] => false
  | y :: ys => decide (x = y) || memBool x ys

/-- `memBool x xs = true` iff `Membership.mem xs x`. -/
theorem memBool_eq_true_iff {alpha : Type} [DecidableEq alpha] (x : alpha) :
    forall xs : List alpha, memBool x xs = true <-> Membership.mem xs x
  | [] => by simp [memBool]
  | y :: ys => by
    simp only [memBool, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
    rw [memBool_eq_true_iff x ys]

/-- Duplicate-free list filter preserving last occurrences. -/
def dedupList {alpha : Type} [DecidableEq alpha] : List alpha -> List alpha
  | [] => []
  | x :: xs =>
    let r := dedupList xs
    if memBool x r then r else x :: r

/-- Membership in `dedupList xs` coincides with membership in `xs`. -/
theorem mem_dedupList_iff {alpha : Type} [DecidableEq alpha] (x : alpha) :
    forall xs : List alpha, Membership.mem (dedupList xs) x <-> Membership.mem xs x
  | [] => Iff.intro id id
  | y :: ys => by
    dsimp only [dedupList]
    cases h : memBool y (dedupList ys) with
    | true =>
      simp only [ite_true, List.mem_cons]
      have hy : Membership.mem ys y := (mem_dedupList_iff y ys).mp ((memBool_eq_true_iff y _).mp h)
      rw [mem_dedupList_iff x ys]
      exact Iff.intro (fun hx => Or.inr hx)
        (fun h1 => match h1 with | Or.inl e => by subst e; exact hy | Or.inr hx => hx)
    | false =>
      simp only [Bool.false_eq_true, ite_false, List.mem_cons]
      rw [mem_dedupList_iff x ys]

/-- `dedupList xs` satisfies `NoDup`. -/
theorem noDup_dedupList {alpha : Type} [DecidableEq alpha] :
    forall xs : List alpha, NoDup (dedupList xs)
  | [] => NoDup.nil
  | y :: ys => by
    dsimp only [dedupList]
    cases h : memBool y (dedupList ys) with
    | true => simp only [ite_true]; exact noDup_dedupList ys
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine NoDup.cons (fun hm => ?_) (noDup_dedupList ys)
      have ht := (memBool_eq_true_iff y (dedupList ys)).mpr hm
      rw [h] at ht; cases ht

/-- Length of `dedupList xs` is at most `xs.length`. -/
theorem dedupList_length_le {alpha : Type} [DecidableEq alpha] :
    forall xs : List alpha, (dedupList xs).length <= xs.length
  | [] => Nat.le_refl 0
  | y :: ys => by
    dsimp only [dedupList]
    cases h : memBool y (dedupList ys) with
    | true => simp only [ite_true]; exact Nat.le_trans (dedupList_length_le ys) (Nat.le_succ _)
    | false =>
      simp only [Bool.false_eq_true, ite_false, List.length_cons]
      exact Nat.succ_le_succ (dedupList_length_le ys)

/-- First 0-based index of `x` in `xs`, if present. -/
def idxOf? {alpha : Type} [DecidableEq alpha] (x : alpha) : List alpha -> Option Nat
  | [] => none
  | y :: ys => if x = y then some 0 else match idxOf? x ys with | some j => some (j + 1) | none => none

/-- Inversion for `idxOf? x xs = some j`. -/
theorem idxOf?_some_inv {alpha : Type} [DecidableEq alpha] {x : alpha} :
    forall {xs : List alpha} {j : Nat},
      idxOf? x xs = some j -> Exists fun hj : j < xs.length => xs[j]'hj = x
  | [], _, h => False.elim (nomatch h)
  | y :: ys, j, h => by
    unfold idxOf? at h
    cases hd : decide (x = y) with
    | true =>
      have heq := of_decide_eq_true hd
      rw [ite_of_true heq] at h; cases Option.some.inj h
      exact Exists.intro (Nat.zero_lt_succ _) heq.symm
    | false =>
      have hne := of_decide_eq_false hd
      rw [ite_of_false hne] at h
      cases hsub : idxOf? x ys with
      | none => rw [hsub] at h; cases h
      | some k =>
        rw [hsub] at h; cases Option.some.inj h
        match idxOf?_some_inv hsub with
        | Exists.intro hk ek => exact Exists.intro (Nat.succ_lt_succ hk) ek

/-- Completeness of `idxOf?`: if `xs` has `NoDup` and `xs[j] = x`, then `idxOf? x xs = some j`. -/
theorem idxOf?_getElem {alpha : Type} [DecidableEq alpha] :
    forall {xs : List alpha}, NoDup xs -> forall (j : Nat) (hj : j < xs.length),
      idxOf? (xs[j]'hj) xs = some j
  | [], _, j, hj => False.elim (Nat.not_lt_zero j hj)
  | y :: ys, _, 0, _ => by
    unfold idxOf?; exact ite_of_true rfl
  | y :: ys, .cons hnot hnd, k + 1, hk => by
    have hlt := Nat.lt_of_succ_lt_succ hk
    have hne : Not (ys[k]'hlt = y) := fun e => hnot (by rw [<- e]; exact List.getElem_mem hlt)
    simp only [List.getElem_cons_succ]
    unfold idxOf?; rw [ite_of_false hne, idxOf?_getElem hnd k hlt]

/-- If `Membership.mem xs x`, then `idxOf? x xs` returns `some j` with `j < xs.length`. -/
theorem idxOf?_of_mem {alpha : Type} [DecidableEq alpha] {x : alpha} :
    forall {xs : List alpha}, Membership.mem xs x ->
      Exists fun j => Exists fun hj : j < xs.length => idxOf? x xs = some j /\ xs[j]'hj = x
  | xs, hm => by
    induction xs with
    | nil => exact False.elim (List.not_mem_nil hm)
    | cons y ys ih =>
      cases hd : decide (x = y) with
      | true =>
        have heq := of_decide_eq_true hd
        exact Exists.intro 0 (Exists.intro (Nat.zero_lt_succ _)
          (And.intro (by unfold idxOf?; exact ite_of_true heq) heq.symm))
      | false =>
        have hne := of_decide_eq_false hd
        cases List.mem_cons.mp hm with
        | inl e => exact False.elim (hne e)
        | inr hmy =>
          match ih hmy with
          | Exists.intro k (Exists.intro hk (And.intro hi ek)) =>
            exact Exists.intro (k + 1) (Exists.intro (Nat.succ_lt_succ hk)
              (And.intro (by unfold idxOf?; rw [ite_of_false hne, hi]) ek))

/-- Deduplicated list of terms in `B` having base sort `iota`. -/
def baseBucket {sig : Sig} (B : List (Term sig)) (iota : sig.SortId) : List (Term sig) :=
  dedupList (B.filter (fun u => decide (u.typeOf? = some (.base iota))))

/-- Membership characterization for `baseBucket B iota`. -/
theorem mem_baseBucket_iff {sig : Sig} {B : List (Term sig)} {iota : sig.SortId} {u : Term sig} :
    Membership.mem (baseBucket B iota) u <-> Membership.mem B u /\ HasType u (.base iota) := by
  unfold baseBucket HasType
  rw [mem_dedupList_iff, List.mem_filter, decide_eq_true_eq]

/-- `baseBucket B iota` is duplicate-free. -/
theorem noDup_baseBucket {sig : Sig} (B : List (Term sig)) (iota : sig.SortId) :
    NoDup (baseBucket B iota) := noDup_dedupList _

/-- Length of `baseBucket B iota` is bounded by `B.length`. -/
theorem baseBucket_length_le {sig : Sig} (B : List (Term sig)) (iota : sig.SortId) :
    (baseBucket B iota).length <= B.length :=
  Nat.le_trans (dedupList_length_le _) (List.length_filter_le _ B)

/-- Little-endian base-`b` digit packing of `f 0, ..., f (m - 1)`. -/
def packDigits (b : Nat) (f : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | m + 1 => f 0 % b + b * packDigits b (fun k => f (k + 1)) m

/-- `packDigits b f m < b ^ m` whenever `1 <= b`. -/
theorem packDigits_lt (b : Nat) (hb : 1 <= b) :
    forall (f : Nat -> Nat) (m : Nat), packDigits b f m < b ^ m
  | _, 0 => Nat.zero_lt_one
  | f, m + 1 => by
    unfold packDigits
    have ih := packDigits_lt b hb (fun k => f (k + 1)) m
    have hmod : f 0 % b < b := Nat.mod_lt (f 0) hb
    have hmul : b * packDigits b (fun k => f (k + 1)) m + b <= b * b ^ m := by
      rw [<- Nat.mul_succ]; exact Nat.mul_le_mul_left b ih
    rw [Nat.pow_succ, Nat.mul_comm (b ^ m) b]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hmod _) (by rw [Nat.add_comm]; exact hmul)

/-- Extracts the `j`-th base-`b` digit of `code`. -/
def getDigit (b code j : Nat) : Nat := (code / b ^ j) % b

/-- `getDigit b code j < b` whenever `1 <= b`. -/
theorem getDigit_lt (b code j : Nat) (hb : 1 <= b) : getDigit b code j < b :=
  Nat.mod_lt _ hb

/-- Extracting the `j`-th digit of `packDigits b f m` recovers `f j` when `j < m` and `f j < b`. -/
theorem getDigit_packDigits (b : Nat) (hb : 1 <= b) :
    forall (m : Nat) (f : Nat -> Nat) (j : Nat),
      j < m -> f j < b -> getDigit b (packDigits b f m) j = f j
  | 0, _, j, hj, _ => False.elim (Nat.not_lt_zero j hj)
  | m + 1, f, 0, _, hlt => by
    unfold getDigit packDigits; simp only [Nat.pow_zero, Nat.div_one]
    have h1 : f 0 % b = f 0 := Nat.mod_eq_of_lt hlt
    rw [h1, Nat.add_comm, Nat.mul_add_mod_self_left, h1]
  | m + 1, f, j + 1, hj, hlt => by
    unfold getDigit packDigits
    rw [Nat.pow_succ, Nat.mul_comm (b ^ j) b, <- Nat.div_div_eq_div_mul]
    have h1 : (f 0 % b + b * packDigits b (fun k => f (k + 1)) m) / b =
        packDigits b (fun k => f (k + 1)) m := by
      rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (Nat.mod_lt _ hb), Nat.zero_add]
    rw [h1]
    exact getDigit_packDigits b hb m (fun k => f (k + 1)) j (Nat.lt_of_succ_lt_succ hj) hlt

/-- Extensionality for bounded base-`b` digit codes. -/
theorem digits_ext (b : Nat) (hb : 1 <= b) :
    forall (m c1 c2 : Nat), c1 < b ^ m -> c2 < b ^ m ->
      (forall j, j < m -> getDigit b c1 j = getDigit b c2 j) -> c1 = c2
  | 0, c1, c2, h1, h2, _ => by
    rw [Nat.pow_zero] at h1 h2
    exact (Nat.lt_one_iff.mp h1).trans (Nat.lt_one_iff.mp h2).symm
  | m + 1, c1, c2, h1, h2, hext => by
    have h0 : c1 % b = c2 % b := by
      have hg := hext 0 (Nat.zero_lt_succ m)
      unfold getDigit at hg; simp only [Nat.pow_zero, Nat.div_one] at hg; exact hg
    have hd1 : c1 / b < b ^ m := Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ, Nat.mul_comm] at h1; exact h1)
    have hd2 : c2 / b < b ^ m := Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ, Nat.mul_comm] at h2; exact h2)
    have hdiv : c1 / b = c2 / b := digits_ext b hb m (c1 / b) (c2 / b) hd1 hd2 (fun j hj => by
      have hg := hext (j + 1) (Nat.succ_lt_succ hj)
      unfold getDigit at hg
      simp only [Nat.pow_succ, Nat.mul_comm (b ^ j) b, <- Nat.div_div_eq_div_mul] at hg
      exact hg)
    rw [<- Nat.div_add_mod c1 b, <- Nat.div_add_mod c2 b, h0, hdiv]

/-- Finite cardinality of the term representation space `[[ty]]_B`. -/
def semCard {sig : Sig} (B : List (Term sig)) : SType sig.SortId -> Nat
  | .base iota => 2 ^ (baseBucket B iota).length
  | .arr a b => (semCard B b) ^ (semCard B a)

/-- `semCard B ty` is always at least `1`. -/
theorem semCard_pos {sig : Sig} (B : List (Term sig)) : forall ty : SType sig.SortId, 1 <= semCard B ty
  | .base _ => Nat.pow_pos Nat.zero_lt_two
  | .arr _ b => Nat.pow_pos (semCard_pos B b)

/-- Product formula for `semCard` on curried arrow types. -/
def prodSemCard {sig : Sig} (B : List (Term sig)) : List (SType sig.SortId) -> Nat
  | [] => 1
  | a :: as => semCard B a * prodSemCard B as

/-- `prodSemCard B tys` is always at least `1`. -/
theorem prodSemCard_pos {sig : Sig} (B : List (Term sig)) :
    forall tys : List (SType sig.SortId), 1 <= prodSemCard B tys
  | [] => Nat.le_refl 1
  | a :: as => Nat.mul_pos (semCard_pos B a) (prodSemCard_pos B as)

/-- `semCard B (as.foldr SType.arr ret) = (semCard B ret) ^ (prodSemCard B as)`. -/
theorem semCard_foldr_arr {sig : Sig} (B : List (Term sig)) :
    forall (as : List (SType sig.SortId)) (ret : SType sig.SortId),
      semCard B (as.foldr SType.arr ret) = (semCard B ret) ^ (prodSemCard B as)
  | [], _ => (Nat.pow_one _).symm
  | a :: as, ret => by
    simp only [List.foldr_cons, semCard, prodSemCard]
    rw [semCard_foldr_arr B as ret, <- Nat.pow_mul, Nat.mul_comm (prodSemCard B as) (semCard B a)]

/-- Computable membership test `u in A` for a base-sort representation `A < 2^k`. -/
def semMemBool {sig : Sig} (B : List (Term sig)) (iota : sig.SortId) (code : Nat) (u : Term sig) : Bool :=
  match idxOf? u (baseBucket B iota) with
  | some j => decide (getDigit 2 code j = 1)
  | none => false

/-- Propositional membership `u in A` for base-sort representation `A`. -/
def semMem {sig : Sig} (B : List (Term sig)) (iota : sig.SortId) (code : Nat) (u : Term sig) : Prop :=
  semMemBool B iota code u = true

/-- Encodes any `Bool` predicate on `Term sig` as a base-sort representation `< semCard B (.base iota)`. -/
def semOfPred {sig : Sig} (B : List (Term sig)) (iota : sig.SortId) (p : Term sig -> Bool) : Nat :=
  let bucket := baseBucket B iota
  packDigits 2 (fun j => match bucket[j]? with | some u => if p u then 1 else 0 | none => 0) bucket.length

/-- `semOfPred B iota p < semCard B (.base iota)`. -/
theorem semOfPred_lt {sig : Sig} (B : List (Term sig)) (iota : sig.SortId) (p : Term sig -> Bool) :
    semOfPred B iota p < semCard B (.base iota) :=
  packDigits_lt 2 (Nat.le_succ 1) _ _

/-- Membership in `semOfPred B iota p` coincides with `p u = true` for `u` in `baseBucket B iota`. -/
theorem semMemBool_semOfPred {sig : Sig} (B : List (Term sig)) (iota : sig.SortId)
    (p : Term sig -> Bool) {u : Term sig} (hu : Membership.mem (baseBucket B iota) u) :
    semMemBool B iota (semOfPred B iota p) u = p u := by
  unfold semMemBool semOfPred
  dsimp only
  match idxOf?_of_mem hu with
  | Exists.intro j (Exists.intro hj (And.intro hidx helem)) =>
    rw [hidx]; dsimp only
    let g := fun k : Nat =>
      match (baseBucket B iota)[k]? with | some v => if p v then 1 else 0 | none => 0
    have hgelem : g j = if p u then 1 else 0 := by
      dsimp only [g]; rw [List.getElem?_eq_getElem hj, helem]
    have hlt : g j < 2 := by rw [hgelem]; cases p u <;> simp
    have hget := getDigit_packDigits 2 (Nat.le_succ 1) (baseBucket B iota).length g j hj hlt
    change decide (getDigit 2 (packDigits 2 g (baseBucket B iota).length) j = 1) = p u
    rw [hget, hgelem]; cases p u <;> rfl

/-- Singleton term representation `{u}` in `[[iota]]_B`. -/
def semSingleton {sig : Sig} (B : List (Term sig)) (iota : sig.SortId) (u : Term sig) : Nat :=
  semOfPred B iota (fun v => decide (v = u))

/-- `semSingleton B iota u < semCard B (.base iota)`. -/
theorem semSingleton_lt {sig : Sig} (B : List (Term sig)) (iota : sig.SortId) (u : Term sig) :
    semSingleton B iota u < semCard B (.base iota) :=
  semOfPred_lt B iota _

/-- Membership in `semSingleton B iota u`. -/
theorem semMem_semSingleton_iff {sig : Sig} {B : List (Term sig)} {iota : sig.SortId} {u v : Term sig}
    (hu : Membership.mem (baseBucket B iota) u) :
    semMem B iota (semSingleton B iota u) v <-> v = u := by
  unfold semMem semSingleton
  constructor
  . intro hm
    unfold semMemBool at hm
    cases hi : idxOf? v (baseBucket B iota) with
    | none => rw [hi] at hm; cases hm
    | some j =>
      match idxOf?_some_inv hi with
      | Exists.intro hj hvj =>
        have hvb : Membership.mem (baseBucket B iota) v := by rw [<- hvj]; exact List.getElem_mem hj
        have hb := semMemBool_semOfPred B iota (fun w => decide (w = u)) hvb
        change semMemBool B iota (semOfPred B iota (fun w => decide (w = u))) v = true at hm
        rw [hb, decide_eq_true_eq] at hm; exact hm
  . intro e; subst e; rw [semMemBool_semOfPred B iota _ hu]; exact decide_eq_true rfl

/-- Membership in `semMem B iota code u` implies `Membership.mem B u` and `HasType u (.base iota)`. -/
theorem mem_B_of_semMem {sig : Sig} {B : List (Term sig)} {iota : sig.SortId} {code : Nat} {u : Term sig}
    (h : semMem B iota code u) : Membership.mem B u /\ HasType u (.base iota) := by
  unfold semMem semMemBool at h
  cases hi : idxOf? u (baseBucket B iota) with
  | none => rw [hi] at h; cases h
  | some j =>
    match idxOf?_some_inv hi with
    | Exists.intro hj he => exact mem_baseBucket_iff.mp (by rw [<- he]; exact List.getElem_mem hj)

/-- Extensionality for base-sort representations. -/
theorem semVal_base_ext {sig : Sig} (B : List (Term sig)) (iota : sig.SortId) {c1 c2 : Nat}
    (h1 : c1 < semCard B (.base iota)) (h2 : c2 < semCard B (.base iota))
    (hext : forall u, semMem B iota c1 u <-> semMem B iota c2 u) : c1 = c2 := by
  refine digits_ext 2 (Nat.le_succ 1) (baseBucket B iota).length c1 c2 h1 h2 (fun j hj => ?_)
  have hmem := hext ((baseBucket B iota)[j]'hj)
  have hidx := idxOf?_getElem (noDup_baseBucket B iota) j hj
  unfold semMem semMemBool at hmem
  rw [hidx] at hmem; dsimp only at hmem
  have hd1 := getDigit_lt 2 c1 j (Nat.le_succ 1)
  have hd2 := getDigit_lt 2 c2 j (Nat.le_succ 1)
  cases g1 : getDigit 2 c1 j with
  | zero =>
    cases g2 : getDigit 2 c2 j with
    | zero => rfl
    | succ k =>
      cases k with
      | zero =>
        rw [g1, g2] at hmem
        have hc : decide (0 = 1) = true := hmem.mpr (decide_eq_true rfl)
        cases hc
      | succ m =>
        rw [g2] at hd2
        exact False.elim (Nat.not_lt_zero m (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hd2)))
  | succ k =>
    cases k with
    | zero =>
      cases g2 : getDigit 2 c2 j with
      | zero =>
        rw [g1, g2] at hmem
        have hc : decide (0 = 1) = true := hmem.mp (decide_eq_true rfl)
        cases hc
      | succ m =>
        cases m with
        | zero => rfl
        | succ m' =>
          rw [g2] at hd2
          exact False.elim (Nat.not_lt_zero m' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hd2)))
    | succ m =>
      rw [g1] at hd1
      exact False.elim (Nat.not_lt_zero m (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hd1)))

/-- Function application `f(x)` on coded term representations. -/
def semApp {sig : Sig} (B : List (Term sig)) (_a b : SType sig.SortId) (f x : Nat) : Nat :=
  getDigit (semCard B b) f x

/-- `semApp B a b f x < semCard B b`. -/
theorem semApp_lt {sig : Sig} (B : List (Term sig)) (a b : SType sig.SortId) (f x : Nat) :
    semApp B a b f x < semCard B b :=
  getDigit_lt _ f x (semCard_pos B b)

/-- Function abstraction packing `fn : Nat -> Nat` into `[[a => b]]_B`. -/
def semLam {sig : Sig} (B : List (Term sig)) (a b : SType sig.SortId) (fn : Nat -> Nat) : Nat :=
  packDigits (semCard B b) fn (semCard B a)

/-- `semLam B a b fn < semCard B (.arr a b)`. -/
theorem semLam_lt {sig : Sig} (B : List (Term sig)) (a b : SType sig.SortId) (fn : Nat -> Nat) :
    semLam B a b fn < semCard B (.arr a b) :=
  packDigits_lt _ (semCard_pos B b) fn (semCard B a)

/-- Beta-law: `semApp (semLam fn) x = fn x` for `x < semCard B a` and `fn x < semCard B b`. -/
theorem semApp_semLam {sig : Sig} (B : List (Term sig)) (a b : SType sig.SortId)
    {fn : Nat -> Nat} {x : Nat} (hx : x < semCard B a) (hfn : fn x < semCard B b) :
    semApp B a b (semLam B a b fn) x = fn x :=
  getDigit_packDigits (semCard B b) (semCard_pos B b) (semCard B a) fn x hx hfn

/-- Extensionality for arrow-type term representations. -/
theorem semVal_arr_ext {sig : Sig} (B : List (Term sig)) (a b : SType sig.SortId) {f1 f2 : Nat}
    (h1 : f1 < semCard B (.arr a b)) (h2 : f2 < semCard B (.arr a b))
    (hext : forall x, x < semCard B a -> semApp B a b f1 x = semApp B a b f2 x) : f1 = f2 :=
  digits_ext (semCard B b) (semCard_pos B b) (semCard B a) f1 f2 h1 h2 hext

/-- Iterated application of a coded functional value `f : ty` to a list of argument codes. -/
def applyList {sig : Sig} (B : List (Term sig)) : SType sig.SortId -> Nat -> List Nat -> Nat
  | _, f, [] => f
  | .arr a b, f, x :: xs => applyList B b (semApp B a b f x) xs
  | .base _, f, _ :: _ => f

/-- `applyList B (tys.foldr SType.arr ret) f xs < semCard B ret` when `xs.length = tys.length`. -/
theorem applyList_lt {sig : Sig} (B : List (Term sig)) :
    forall (tys : List (SType sig.SortId)) (ret : SType sig.SortId) (f : Nat) (xs : List Nat),
      xs.length = tys.length -> f < semCard B (tys.foldr SType.arr ret) ->
      applyList B (tys.foldr SType.arr ret) f xs < semCard B ret
  | [], ret, f, [], _, hf => by simp only [List.foldr_nil] at hf |-; unfold applyList; exact hf
  | [], _, _, _ :: _, hl, _ => False.elim (nomatch hl)
  | _ :: _, _, _, [], hl, _ => False.elim (nomatch hl)
  | a :: as, ret, f, x :: xs, hl, _ =>
    applyList_lt B as ret (semApp B a (as.foldr SType.arr ret) f x) xs (Nat.succ.inj hl) (semApp_lt B a _ f x)

/-- `applyList` distributes over `xs ++ ys` matching `tys1 ++ tys2`. -/
theorem applyList_append {sig : Sig} (B : List (Term sig)) :
    forall (tys1 tys2 : List (SType sig.SortId)) (ret : SType sig.SortId) (f : Nat) (xs ys : List Nat),
      xs.length = tys1.length ->
      applyList B ((tys1 ++ tys2).foldr SType.arr ret) f (xs ++ ys) =
        applyList B (tys2.foldr SType.arr ret)
          (applyList B (tys1.foldr SType.arr (tys2.foldr SType.arr ret)) f xs) ys
  | [], tys2, ret, f, [], ys, _ => by simp only [List.nil_append, List.foldr_nil, applyList]
  | [], _, _, _, _ :: _, _, hl => False.elim (nomatch hl)
  | _ :: _, _, _, _, [], _, hl => False.elim (nomatch hl)
  | a :: as, tys2, ret, f, x :: xs, ys, hl => by
    simp only [List.cons_append, List.foldr_cons, applyList]
    have h1 := applyList_append B as tys2 ret (semApp B a ((as ++ tys2).foldr SType.arr ret) f x) xs ys
      (Nat.succ.inj hl)
    simp only [List.foldr_append] at h1
    rw [List.foldr_append]; exact h1

/-- Multi-argument currying into `[[tys.foldr arr ret]]_B`. -/
def packCurry {sig : Sig} (B : List (Term sig)) :
    List (SType sig.SortId) -> SType sig.SortId -> (List Nat -> Nat) -> Nat
  | [], _, fn => fn []
  | a :: as, ret, fn =>
    semLam B a (as.foldr SType.arr ret) (fun x => packCurry B as ret (fun xs => fn (x :: xs)))

/-- `packCurry B tys ret fn < semCard B (tys.foldr SType.arr ret)` whenever `fn` lands `< semCard B ret`. -/
theorem packCurry_lt {sig : Sig} (B : List (Term sig)) :
    forall (tys : List (SType sig.SortId)) (ret : SType sig.SortId) (fn : List Nat -> Nat),
      (forall xs (hlen : xs.length = tys.length),
        (forall i (hi : i < tys.length), xs[i]'(by rw [hlen]; exact hi) < semCard B (tys[i]'hi)) ->
        fn xs < semCard B ret) ->
      packCurry B tys ret fn < semCard B (tys.foldr SType.arr ret)
  | [], _, _fn, hfn => hfn [] rfl (fun i hi => False.elim (Nat.not_lt_zero i hi))
  | a :: as, ret, _fn, _ => semLam_lt B a (as.foldr SType.arr ret) _

/-- Multi-argument beta law: `applyList (packCurry fn) args = fn args`. -/
theorem applyList_packCurry {sig : Sig} (B : List (Term sig)) :
    forall (tys : List (SType sig.SortId)) (ret : SType sig.SortId) (fn : List Nat -> Nat) (args : List Nat)
      (hlen : args.length = tys.length),
      (forall i (hi : i < tys.length), args[i]'(by rw [hlen]; exact hi) < semCard B (tys[i]'hi)) ->
      (forall xs (hxs : xs.length = tys.length),
        (forall i (hi : i < tys.length), xs[i]'(by rw [hxs]; exact hi) < semCard B (tys[i]'hi)) ->
        fn xs < semCard B ret) ->
      applyList B (tys.foldr SType.arr ret) (packCurry B tys ret fn) args = fn args
  | [], _, fn, [], _, _, _ => by simp only [List.foldr_nil, packCurry, applyList]
  | [], _, _, _ :: _, hlen, _, _ => False.elim (nomatch hlen)
  | _ :: _, _, _, [], hlen, _, _ => False.elim (nomatch hlen)
  | a :: as, ret, fn, x :: xs, hlen, hargs, hfn => by
    simp only [List.foldr_cons, packCurry, applyList]
    have hx : x < semCard B a := hargs 0 (Nat.zero_lt_succ _)
    have hxs_ok : forall i (hi : i < as.length),
        xs[i]'(by rw [Nat.succ.inj hlen]; exact hi) < semCard B (as[i]'hi) :=
      fun i hi => hargs (i + 1) (Nat.succ_lt_succ hi)
    have hpack_lt : packCurry B as ret (fun ys => fn (x :: ys)) < semCard B (as.foldr SType.arr ret) := by
      cases as with
      | nil => exact hfn [x] rfl (fun i hi => by
          cases i with | zero => exact hx | succ k => exact False.elim (Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ hi)))
      | cons b bs => exact semLam_lt B b (bs.foldr SType.arr ret) _
    rw [semApp_semLam B a (as.foldr SType.arr ret) hx hpack_lt]
    exact applyList_packCurry B as ret (fun ys => fn (x :: ys)) xs (Nat.succ.inj hlen) hxs_ok
      (fun ys hys hok => hfn (x :: ys) (congrArg Nat.succ hys) (fun i hi => by
        cases i with | zero => exact hx | succ k => exact hok k (Nat.lt_of_succ_lt_succ hi)))

/-! ## Section 2: Tower Cardinality Bounds (Lemma 5.4) -/

/-- `exp2Tower` is monotone in its tower height index `k`. -/
theorem exp2Tower_mono_height : forall {k1 k2 : Nat} (x : Nat), k1 <= k2 -> exp2Tower k1 x <= exp2Tower k2 x
  | k1, k2, x, h => by
    have hstep : forall k, exp2Tower k x <= exp2Tower (k + 1) x := fun k => by
      change exp2Tower k x <= 2 ^ exp2Tower k x
      exact Nat.le_of_lt (nat_lt_two_pow (exp2Tower k x))
    have hd : k1 + (k2 - k1) = k2 := Nat.add_sub_cancel' h
    rw [<- hd]
    induction (k2 - k1) with
    | zero => exact Nat.le_refl _
    | succ d ih => rw [<- Nat.add_assoc]; exact Nat.le_trans ih (hstep (k1 + d))

/-- Helper: `n * 2 ^ y <= 2 ^ (n * y)` for `1 <= n` and `1 <= y`. -/
theorem mul_two_pow_le_two_pow_mul {n y : Nat} (hn : 1 <= n) (hy : 1 <= y) :
    n * 2 ^ y <= 2 ^ (n * y) := by
  have h1 : n - 1 <= (n - 1) * y := by
    have h := Nat.mul_le_mul_left (n - 1) hy; rw [Nat.mul_one] at h; exact h
  have h2 : n * 2 ^ y <= 2 ^ ((n - 1) * y) * 2 ^ y :=
    Nat.mul_le_mul_right _ (Nat.le_trans (nat_le_two_pow_pred n hn) (Nat.pow_le_pow_right Nat.zero_lt_two h1))
  rw [<- Nat.pow_add] at h2
  have hsum : (n - 1) * y + y = n * y := by
    cases n with | zero => exact False.elim (Nat.not_succ_le_zero 0 hn) | succ n' => simp [Nat.add_mul, Nat.one_mul]
  rw [hsum] at h2; exact h2

/-- Helper for Lemma 5.4: `N + n * exp2Tower k x <= exp2Tower k (n * x + N)` for `1 <= n`, `1 <= x`. -/
theorem add_mul_exp2Tower_le :
    forall (k n x N : Nat), 1 <= n -> 1 <= x -> N + n * exp2Tower k x <= exp2Tower k (n * x + N)
  | 0, n, x, N, _, _ => by unfold exp2Tower; rw [Nat.add_comm]; exact Nat.le_refl _
  | k + 1, n, x, N, hn, hx => by
    unfold exp2Tower
    have hy : 1 <= exp2Tower k x := Nat.le_trans hx (le_exp2Tower k x)
    have hm := mul_two_pow_le_two_pow_mul hn hy
    have ha : N + 2 ^ (n * exp2Tower k x) <= 2 ^ (n * exp2Tower k x + N) := by
      rw [Nat.add_comm N, Nat.pow_add]
      exact add_le_mul_two_pow (Nat.pow_pos Nat.zero_lt_two) N
    have ih := add_mul_exp2Tower_le k n x N hn hx
    have hrec : n * exp2Tower k x + N <= exp2Tower k (n * x + N) := by
      rw [Nat.add_comm]; exact ih
    exact Nat.le_trans (Nat.add_le_add_left hm N)
      (Nat.le_trans ha (Nat.pow_le_pow_right Nat.zero_lt_two hrec))

/-- Product of `semCard` over argument types bounded by `ub ^ as.length`. -/
theorem prodSemCard_le_pow {sig : Sig} (B : List (Term sig)) {ub : Nat} :
    forall {as : List (SType sig.SortId)},
      (forall a, Membership.mem as a -> semCard B a <= ub) ->
      prodSemCard B as <= ub ^ as.length
  | [], _ => Nat.le_refl 1
  | a :: as, hall => by
    simp only [prodSemCard, List.length_cons, Nat.pow_succ, Nat.mul_comm (ub ^ as.length) ub]
    exact Nat.mul_le_mul (hall a (List.mem_cons_self ..))
      (prodSemCard_le_pow B (fun x hx => hall x (List.mem_cons_of_mem a hx)))

/-- **Lemma 5.4 (Cardinality Claim):**
If `ty.order <= K` and `ty.maxSeqLen <= d`, then `semCard B ty <= exp2Tower (K + 1) (d ^ K * B.length)`. -/
theorem semCard_le_exp2Tower {sig : Sig} (B : List (Term sig)) :
    forall (K d : Nat) (ty : SType sig.SortId),
      ty.order <= K -> ty.maxSeqLen <= d -> semCard B ty <= exp2Tower (K + 1) (d ^ K * B.length)
  | K, d, ty, hord, hseq => by
    induction K generalizing ty with
    | zero =>
      have hz := Nat.eq_zero_of_le_zero hord
      match SType.order_eq_zero_iff.mp hz with
      | Exists.intro iota heq =>
        subst heq
        simp only [semCard, Nat.zero_add, Nat.pow_zero, Nat.one_mul]
        exact Nat.pow_le_pow_right Nat.zero_lt_two (baseBucket_length_le B iota)
    | succ K' ih =>
      have hd_pos : 1 <= d := Nat.le_trans ty.one_le_maxSeqLen hseq
      cases hty0 : ty.order with
      | zero =>
        match SType.order_eq_zero_iff.mp hty0 with
        | Exists.intro iota heq =>
          subst heq
          have h1 : 1 <= d ^ (K' + 1) := Nat.pow_pos hd_pos
          have hb : semCard B (.base iota) <= exp2Tower 1 (1 * B.length) := by
            simp only [semCard, exp2Tower, Nat.one_mul]
            exact Nat.pow_le_pow_right Nat.zero_lt_two (baseBucket_length_le B iota)
          exact Nat.le_trans hb (Nat.le_trans (exp2Tower_mono 1 (Nat.mul_le_mul_right _ h1))
            (exp2Tower_mono_height _ (Nat.succ_le_succ (Nat.zero_le _))))
      | succ o' =>
        let as := ty.argTypes
        let s := ty.targetSort
        have hty_eq : ty = as.foldr SType.arr (.base s) := by
          rw [SType.foldr_arr_base]; exact (SType.mkArr_argTypes_targetSort ty).symm
        have hn_pos : 1 <= as.length := by
          cases has : as with
          | nil => rw [has] at hty_eq; rw [hty_eq] at hty0; cases hty0
          | cons _ _ => exact Nat.zero_lt_succ _
        have hn_lt : as.length + 1 <= d := Nat.le_trans (SType.argTypes_length_succ_le_maxSeqLen ty) hseq
        have hcard_eq : semCard B ty = (2 ^ (baseBucket B s).length) ^ (prodSemCard B as) := by
          conv => lhs; rw [hty_eq]
          rw [semCard_foldr_arr]; rfl
        have hprod_le : prodSemCard B as <= (exp2Tower (K' + 1) (d ^ K' * B.length)) ^ as.length := by
          refine prodSemCard_le_pow B (fun a ha => ?_)
          have hao : a.order <= K' := Nat.le_of_succ_le_succ (Nat.le_trans (SType.order_arg_lt ha) hord)
          have hasq : a.maxSeqLen <= d := Nat.le_trans (SType.maxSeqLen_arg_le ha) hseq
          exact ih a hao hasq
        have hbase_le : 2 ^ (baseBucket B s).length <= 2 ^ B.length :=
          Nat.pow_le_pow_right Nat.zero_lt_two (baseBucket_length_le B s)
        have hstep1 : semCard B ty <= (2 ^ B.length) ^ ((exp2Tower (K' + 1) (d ^ K' * B.length)) ^ as.length) := by
          rw [hcard_eq]
          exact Nat.le_trans (Nat.pow_le_pow_left hbase_le _)
            (Nat.pow_le_pow_right (Nat.pow_pos Nat.zero_lt_two) hprod_le)
        rw [<- Nat.pow_mul] at hstep1
        cases Nat.eq_zero_or_pos B.length with
        | inl hN =>
          rw [hN, Nat.zero_mul] at hstep1
          rw [hN, Nat.mul_zero]
          exact Nat.le_trans hstep1 (exp2Tower_pos _ 0)
        | inr hN_pos =>
          have hx_pos : 1 <= d ^ K' * B.length := Nat.mul_pos (Nat.pow_pos hd_pos) hN_pos
          have hmul_le : B.length * (exp2Tower (K' + 1) (d ^ K' * B.length)) ^ as.length <=
              exp2Tower (K' + 1) (as.length * (d ^ K' * B.length) + B.length) := by
            unfold exp2Tower
            rw [<- Nat.pow_mul, Nat.mul_comm (exp2Tower K' _) as.length]
            have hle_b : B.length <= 2 ^ B.length := Nat.le_of_lt (nat_lt_two_pow B.length)
            have hm1 : B.length * 2 ^ (as.length * exp2Tower K' (d ^ K' * B.length)) <=
                2 ^ (B.length + as.length * exp2Tower K' (d ^ K' * B.length)) := by
              rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ hle_b
            have hm2 := add_mul_exp2Tower_le K' as.length (d ^ K' * B.length) B.length hn_pos hx_pos
            exact Nat.le_trans hm1 (Nat.pow_le_pow_right Nat.zero_lt_two hm2)
          have harg_le : as.length * (d ^ K' * B.length) + B.length <= d ^ (K' + 1) * B.length := by
            have hdK : B.length <= d ^ K' * B.length := by
              have h1 := Nat.mul_le_mul_right B.length (Nat.pow_pos hd_pos (n := K'))
              rw [Nat.one_mul] at h1; exact h1
            have hs1 : as.length * (d ^ K' * B.length) + B.length <=
                as.length * (d ^ K' * B.length) + d ^ K' * B.length := Nat.add_le_add_left hdK _
            have hs2 : as.length * (d ^ K' * B.length) + d ^ K' * B.length =
                (as.length + 1) * (d ^ K' * B.length) := by rw [Nat.add_mul, Nat.one_mul]
            have hs3 : (as.length + 1) * (d ^ K' * B.length) <= d * (d ^ K' * B.length) :=
              Nat.mul_le_mul_right _ hn_lt
            have hs4 : d * (d ^ K' * B.length) = d ^ (K' + 1) * B.length := by
              rw [<- Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm (d ^ K') d]
            exact Nat.le_trans hs1 (by rw [hs2, <- hs4]; exact hs3)
          change semCard B ty <= 2 ^ exp2Tower (K' + 1) (d ^ (K' + 1) * B.length)
          exact Nat.le_trans hstep1 (Nat.pow_le_pow_right Nat.zero_lt_two
            (Nat.le_trans hmul_le (exp2Tower_mono (K' + 1) harg_le)))

/-- Maximum arrow-chain length across all symbols in `syms` (at least `1`). -/
def maxSeqLenOfSyms {sig : Sig} (syms : List sig.Sym) : Nat :=
  syms.foldl (fun acc f => Nat.max acc (sig.symType f).maxSeqLen) 1

/-- Every symbol in `syms` has `maxSeqLen <= maxSeqLenOfSyms syms`. -/
theorem maxSeqLen_le_maxSeqLenOfSyms {sig : Sig} :
    forall {syms : List sig.Sym} {f : sig.Sym},
      Membership.mem syms f -> (sig.symType f).maxSeqLen <= maxSeqLenOfSyms syms := by
  have hgen : forall (syms : List sig.Sym) (acc : Nat),
      acc <= syms.foldl (fun a g => Nat.max a (sig.symType g).maxSeqLen) acc /\
      forall f, Membership.mem syms f ->
        (sig.symType f).maxSeqLen <= syms.foldl (fun a g => Nat.max a (sig.symType g).maxSeqLen) acc := by
    intro syms
    induction syms with
    | nil => intro acc; exact And.intro (Nat.le_refl _) (fun _ h => False.elim (List.not_mem_nil h))
    | cons g gs ih =>
      intro acc
      have hrec := ih (Nat.max acc (sig.symType g).maxSeqLen)
      refine And.intro (Nat.le_trans (Nat.le_max_left _ _) hrec.1) (fun f hf => ?_)
      cases List.mem_cons.mp hf with
      | inl e => subst e; exact Nat.le_trans (Nat.le_max_right _ _) hrec.1
      | inr hm => exact hrec.2 f hm
  intro syms f hf; exact (hgen syms 1).2 f hf

/-- `1 <= maxSeqLenOfSyms syms`. -/
theorem one_le_maxSeqLenOfSyms {sig : Sig} (syms : List sig.Sym) : 1 <= maxSeqLenOfSyms syms := by
  have hgen : forall (l : List sig.Sym) (acc : Nat),
      acc <= l.foldl (fun a g => Nat.max a (sig.symType g).maxSeqLen) acc := by
    intro l; induction l with
    | nil => intro acc; exact Nat.le_refl _
    | cons _ _ ih => intro acc; exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
  exact hgen syms 1

/-- Maximum argument arity across all symbols in `syms`. -/
def maxArityOfSyms {sig : Sig} (syms : List sig.Sym) : Nat :=
  syms.foldl (fun acc f => Nat.max acc (sig.symType f).argTypes.length) 0

/-- Every symbol in `syms` has `argTypes.length <= maxArityOfSyms syms`. -/
theorem argTypes_length_le_maxArity {sig : Sig} :
    forall {syms : List sig.Sym} {f : sig.Sym},
      Membership.mem syms f -> (sig.symType f).argTypes.length <= maxArityOfSyms syms := by
  have hgen : forall (syms : List sig.Sym) (acc : Nat),
      acc <= syms.foldl (fun a g => Nat.max a (sig.symType g).argTypes.length) acc /\
      forall f, Membership.mem syms f ->
        (sig.symType f).argTypes.length <= syms.foldl (fun a g => Nat.max a (sig.symType g).argTypes.length) acc := by
    intro syms
    induction syms with
    | nil => intro acc; exact And.intro (Nat.le_refl _) (fun _ h => False.elim (List.not_mem_nil h))
    | cons g gs ih =>
      intro acc
      have hrec := ih (Nat.max acc (sig.symType g).argTypes.length)
      refine And.intro (Nat.le_trans (Nat.le_max_left _ _) hrec.1) (fun f hf => ?_)
      cases List.mem_cons.mp hf with
      | inl e => subst e; exact Nat.le_trans (Nat.le_max_right _ _) hrec.1
      | inr hm => exact hrec.2 f hm
  intro syms f hf; exact (hgen syms 0).2 f hf

/-- Number of statements `f A_1 ... A_m ~> t` for a defined symbol `f`. -/
def symStmtCount {sig : Sig} (B : List (Term sig)) (f : sig.Sym) : Nat :=
  prodSemCard B (sig.symType f).argTypes * (baseBucket B (sig.symType f).targetSort).length

/-- Total number of statements across all defined symbols in `syms`. -/
def totalStmtCount {sig : Sig} (B : List (Term sig)) (syms : List sig.Sym) : Nat :=
  syms.foldl (fun acc f => if sig.isCtor f then acc else acc + symStmtCount B f) 0

/-- Per-symbol statement count bound for `K >= 1`. -/
theorem symStmtCount_le_exp2Tower {sig : Sig} (B : List (Term sig)) (K d a : Nat)
    (hK : 1 <= K) (hd : 1 <= d) (hN : 1 <= B.length) {f : sig.Sym}
    (hord : (sig.symType f).order <= K) (hseq : (sig.symType f).maxSeqLen <= d)
    (har : (sig.symType f).argTypes.length <= a) :
    symStmtCount B f <= exp2Tower K ((d ^ (K - 1) * a + 1) * B.length) := by
  cases hK_eq : K with
  | zero => rw [hK_eq] at hK; exact False.elim (Nat.not_succ_le_zero 0 hK)
  | succ K' =>
    have hprod : prodSemCard B (sig.symType f).argTypes <=
        (exp2Tower (K' + 1) (d ^ K' * B.length)) ^ (sig.symType f).argTypes.length := by
      refine prodSemCard_le_pow B (fun arg harg => ?_)
      have ho : arg.order <= K' :=
        Nat.le_of_succ_le_succ (Nat.le_trans (SType.order_arg_lt harg) (by rw [hK_eq] at hord; exact hord))
      have hs : arg.maxSeqLen <= d := Nat.le_trans (SType.maxSeqLen_arg_le harg) hseq
      exact semCard_le_exp2Tower B K' d arg ho hs
    have hpow : (exp2Tower (K' + 1) (d ^ K' * B.length)) ^ (sig.symType f).argTypes.length <=
        (exp2Tower (K' + 1) (d ^ K' * B.length)) ^ a :=
      Nat.pow_le_pow_right (exp2Tower_pos K' _) har
    have htar : (baseBucket B (sig.symType f).targetSort).length <= B.length := baseBucket_length_le B _
    have hmul : symStmtCount B f <= (exp2Tower (K' + 1) (d ^ K' * B.length)) ^ a * B.length :=
      Nat.mul_le_mul (Nat.le_trans hprod hpow) htar
    have hsum : (d ^ K' * a + 1) * B.length = a * (d ^ K' * B.length) + B.length := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (d ^ K') a, Nat.mul_assoc]
    show symStmtCount B f <= exp2Tower (K' + 1) ((d ^ K' * a + 1) * B.length)
    rw [hsum]
    cases a with
    | zero =>
      simp only [Nat.pow_zero, Nat.one_mul, Nat.zero_mul, Nat.zero_add] at hmul |-
      exact Nat.le_trans hmul (le_exp2Tower (K' + 1) B.length)
    | succ a' =>
      have ha_pos : 1 <= a' + 1 := Nat.zero_lt_succ a'
      have hx_pos : 1 <= d ^ K' * B.length := Nat.mul_pos (Nat.pow_pos hd) hN
      have hcomb : (exp2Tower (K' + 1) (d ^ K' * B.length)) ^ (a' + 1) * B.length <=
          exp2Tower (K' + 1) ((a' + 1) * (d ^ K' * B.length) + B.length) := by
        unfold exp2Tower
        rw [<- Nat.pow_mul, Nat.mul_comm (exp2Tower K' _) (a' + 1)]
        have hm1 : 2 ^ ((a' + 1) * exp2Tower K' (d ^ K' * B.length)) * B.length <=
            2 ^ ((a' + 1) * exp2Tower K' (d ^ K' * B.length) + B.length) := by
          rw [Nat.pow_add]; exact Nat.mul_le_mul_left _ (Nat.le_of_lt (nat_lt_two_pow B.length))
        have hm2 := add_mul_exp2Tower_le K' (a' + 1) (d ^ K' * B.length) B.length ha_pos hx_pos
        rw [Nat.add_comm B.length] at hm2
        exact Nat.le_trans hm1 (Nat.pow_le_pow_right Nat.zero_lt_two hm2)
      exact Nat.le_trans hmul hcomb

/-- Total statement count bound (Lemma 5.4). -/
theorem totalStmtCount_le_exp2Tower {sig : Sig} (B : List (Term sig)) (syms : List sig.Sym)
    (K : Nat) (hK : 1 <= K) (hN : 1 <= B.length) (hord : Sig.orderOfSyms syms <= K) :
    totalStmtCount B syms <=
      syms.length * exp2Tower K (((maxSeqLenOfSyms syms) ^ (K - 1) * maxArityOfSyms syms + 1) * B.length) := by
  let d := maxSeqLenOfSyms syms
  let a := maxArityOfSyms syms
  let X := exp2Tower K ((d ^ (K - 1) * a + 1) * B.length)
  have hgen : forall (l : List sig.Sym) (acc : Nat),
      (forall f, Membership.mem l f -> Membership.mem syms f) ->
      l.foldl (fun x f => if sig.isCtor f then x else x + symStmtCount B f) acc <= acc + l.length * X := by
    intro l
    induction l with
    | nil => intro acc _; simp
    | cons f fs ih =>
      intro acc hsub
      simp only [List.foldl_cons, List.length_cons]
      have hf_in := hsub f (List.mem_cons_self ..)
      have hf_bound : symStmtCount B f <= X :=
        symStmtCount_le_exp2Tower B K d a hK (one_le_maxSeqLenOfSyms syms) hN
          (Nat.le_trans (Sig.order_le_orderOfSyms hf_in) hord)
          (maxSeqLen_le_maxSeqLenOfSyms hf_in)
          (argTypes_length_le_maxArity hf_in)
      have hfs_sub : forall g, Membership.mem fs g -> Membership.mem syms g :=
        fun g hg => hsub g (List.mem_cons_of_mem f hg)
      cases hc : sig.isCtor f with
      | true =>
        simp only [ite_true]
        refine Nat.le_trans (ih acc hfs_sub) (Nat.add_le_add_left ?_ acc)
        rw [Nat.succ_mul]; exact Nat.le_add_right _ _
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        refine Nat.le_trans (ih (acc + symStmtCount B f) hfs_sub) ?_
        rw [Nat.add_assoc, Nat.succ_mul, Nat.add_comm (fs.length * X) X]
        exact Nat.add_le_add_left (Nat.add_le_add_right hf_bound _) acc
  have h0 := hgen syms 0 (fun _ h => h)
  rw [Nat.zero_add] at h0
  exact h0

end PNP.KopS17
