/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DaviaudPT25MaxPlusAutomataCore

/-!
# Constructive Kufleitner (2008) Factorization Forest Theorem (`H <= 3|S| - 1`)

This module develops a self-contained, zero-Mathlib constructive proof of Simon's factorization
forest theorem with Kufleitner's sharp height bound `H <= 3|S| - 1`:
- Manfred Kufleitner, *"The Height of Factorization Forests"*, *MFCS 2008*, LNCS Vol. 5162,
  pp. 443-454 (`doi:10.1007/978-3-540-85238-4_36`).

## Main Components

1. **Finite Semigroups, Option Actions, and Idempotent Powers (Section 1):**
   - `FinSemigroup S`, dual semigroup `revSG`, nonempty list product `prodNE`, monoid actions
     `actL`/`actR`/`mulOpt1`, and pigeonhole idempotent power `powSG_idem`.
2. **Green's Relations, Stability, and Cardinality Bounds (Section 2):**
   - `Rle`, `Lle`, `Jle` preorders and `Requiv`, `Lequiv`, `Jequiv` equivalences with decidability.
   - `stability_R` and `stability_L`, left-zero subsemigroup `InE F z`, `card_E_mul_R_le_J`
     (`|E(x)| * |R(x)| <= |J(x)|`), and `two_mul_R_le_J_of_ne` (`2|R(x)| <= |J(x)|` when `R != J`).
3. **Upper Cones and Class Maxima:**
   - `maxEInR` (`R`-class maximum of `|E(r)|`), `uList`, and `uStrictList` partitioning
     `U(x)` into `U_<(x)` and `J(x)`.
-/

set_option autoImplicit false

namespace PNP.DaviaudPT25

/-! ## Section 1: Finite Semigroups, Monoid Actions, and Idempotent Powers -/

/-- Finite semigroup with decidable equality and duplicate-free exhaustive enumeration. -/
structure FinSemigroup (S : Type) where
  -- Decidable equality on `S`.
  decEq : DecidableEq S
  -- Associative binary multiplication.
  mul : S -> S -> S
  -- Associativity law.
  mul_assoc : forall a b c, mul (mul a b) c = mul a (mul b c)
  -- Duplicate-free list containing all elements of `S`.
  elems : List S
  -- Proof that `elems` contains no duplicates.
  noDup : NoDup elems
  -- Exhaustiveness of `elems`.
  complete : forall x : S, MemL x elems

/-- Dual (opposite) finite semigroup reversing multiplication order. -/
def revSG {S : Type} (F : FinSemigroup S) : FinSemigroup S where
  decEq := F.decEq
  mul a b := F.mul b a
  mul_assoc a b c := (F.mul_assoc c b a).symm
  elems := F.elems
  noDup := F.noDup
  complete := F.complete

/-- Nonempty list product starting from accumulator `a`. -/
def prodNE {S : Type} (F : FinSemigroup S) (a : S) (xs : List S) : S :=
  xs.foldl F.mul a

/-- Fold shift property for `prodNE`. -/
theorem prodNE_cons_fold {S : Type} (F : FinSemigroup S) (a b : S) (xs : List S) :
    prodNE F (F.mul a b) xs = F.mul a (prodNE F b xs) := by
  induction xs generalizing a b with
  | nil => rfl
  | cons c xs ih =>
    change prodNE F (F.mul (F.mul a b) c) xs = F.mul a (prodNE F (F.mul b c) xs)
    rw [F.mul_assoc, ih a (F.mul b c)]

/-- Associativity of `prodNE` over list concatenation. -/
theorem prodNE_append {S : Type} (F : FinSemigroup S) (a : S) (xs : List S) (b : S) (ys : List S) :
    prodNE F a (xs ++ b :: ys) = F.mul (prodNE F a xs) (prodNE F b ys) := by
  simp only [prodNE, List.foldl_append, List.foldl_cons]
  exact prodNE_cons_fold F (xs.foldl F.mul a) b ys

/-- Left action of `S^1 = Option S` on `S`. -/
def actL {S : Type} (F : FinSemigroup S) : Option S -> S -> S
  | none, x => x
  | some a, x => F.mul a x

/-- Right action of `S^1 = Option S` on `S`. -/
def actR {S : Type} (F : FinSemigroup S) : S -> Option S -> S
  | x, none => x
  | x, some b => F.mul x b

/-- Multiplication in `S^1 = Option S`. -/
def mulOpt1 {S : Type} (F : FinSemigroup S) : Option S -> Option S -> Option S
  | none, b => b
  | a, none => a
  | some a, some b => some (F.mul a b)

/-- `actL` and `actR` commute. -/
theorem actL_actR {S : Type} (F : FinSemigroup S) (a : Option S) (x : S) (b : Option S) :
    actR F (actL F a x) b = actL F a (actR F x b) := by
  cases a <;> cases b <;> simp only [actL, actR]
  exact F.mul_assoc _ _ _

/-- `actL` respects `mulOpt1`. -/
theorem actL_mulOpt1 {S : Type} (F : FinSemigroup S) (a b : Option S) (x : S) :
    actL F (mulOpt1 F a b) x = actL F a (actL F b x) := by
  cases a <;> cases b <;> simp only [actL, mulOpt1]
  exact F.mul_assoc _ _ _

/-- `actR` respects `mulOpt1`. -/
theorem actR_mulOpt1 {S : Type} (F : FinSemigroup S) (x : S) (a b : Option S) :
    actR F (actR F x a) b = actR F x (mulOpt1 F a b) := by
  cases a <;> cases b <;> simp only [actR, mulOpt1]
  exact F.mul_assoc _ _ _

/-- `actL` commutes with right multiplication in `S`. -/
theorem actL_mul {S : Type} (F : FinSemigroup S) (a : Option S) (x y : S) :
    F.mul (actL F a x) y = actL F a (F.mul x y) := by
  cases a <;> simp only [actL]
  exact F.mul_assoc _ _ _

/-- `actR` commutes with left multiplication in `S`. -/
theorem actR_mul {S : Type} (F : FinSemigroup S) (x y : S) (b : Option S) :
    F.mul x (actR F y b) = actR F (F.mul x y) b := by
  cases b <;> simp only [actR]
  exact (F.mul_assoc _ _ _).symm

/-- `mulOpt1` associates on `Option S`. -/
theorem mulOpt1_assoc {S : Type} (F : FinSemigroup S) (a b c : Option S) :
    mulOpt1 F (mulOpt1 F a b) c = mulOpt1 F a (mulOpt1 F b c) := by
  cases a <;> cases b <;> cases c <;> simp only [mulOpt1]
  exact congrArg some (F.mul_assoc _ _ _)

/-- Positive semigroup power `x^{k + 1}`. -/
def powSG {S : Type} (F : FinSemigroup S) : Nat -> S -> S
  | 0, x => x
  | k + 1, x => F.mul x (powSG F k x)

/-- Right-unfolding of `powSG`. -/
theorem powSG_succ_right {S : Type} (F : FinSemigroup S) (k : Nat) (x : S) :
    powSG F (k + 1) x = F.mul (powSG F k x) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change F.mul x (powSG F (k + 1) x) = F.mul (F.mul x (powSG F k x)) x
    rw [ih, F.mul_assoc]

/-- Addition law for positive powers: `x^{a+1} * x^{b+1} = x^{a + b + 2}`. -/
theorem powSG_add {S : Type} (F : FinSemigroup S) (a b : Nat) (x : S) :
    F.mul (powSG F a x) (powSG F b x) = powSG F (a + b + 1) x := by
  induction a with
  | zero =>
    have hz : 0 + b + 1 = b + 1 := by omega
    rw [hz]; rfl
  | succ a ih =>
    have hs : a + 1 + b + 1 = (a + b + 1) + 1 := by omega
    rw [hs]
    change F.mul (F.mul x (powSG F a x)) (powSG F b x) = F.mul x (powSG F (a + b + 1) x)
    rw [F.mul_assoc, ih]

/-- Power in `S^1 = Option S`. -/
def powOpt {S : Type} (F : FinSemigroup S) : Nat -> Option S -> Option S
  | _, none => none
  | k, some a => some (powSG F k a)

private theorem noDup_map_inj {A B : Type} (g : A -> B) (xs : List A) (hnd : NoDup xs)
    (hinj : forall x y, MemL x xs -> MemL y xs -> g x = g y -> x = y) : NoDup (xs.map g) := by
  induction hnd with
  | nil => exact NoDup.nil
  | @cons x xs hx hrest ih =>
    refine NoDup.cons ?_ (ih (fun a b ha hb => hinj a b (List.mem_cons_of_mem x ha) (List.mem_cons_of_mem x hb)))
    intro hmem; cases List.mem_map.mp hmem with | intro y hy =>
    have heq := hinj y x (List.mem_cons_of_mem x hy.1) List.mem_cons_self hy.2; subst heq; exact hx hy.1

/-- Every element `u` of a finite semigroup has a positive idempotent power `u^{m+1}`. -/
theorem powSG_idem {S : Type} (F : FinSemigroup S) (u : S) :
    exists m : Nat, F.mul (powSG F m u) (powSG F m u) = powSG F m u := by
  letI := F.decEq
  let g : Fin (F.elems.length + 1) -> S := fun i => powSG F i.val u
  have hdup : exists i j : Fin (F.elems.length + 1), i.val < j.val /\ g i = g j :=
    Classical.byContradiction fun hnodup => by
      have hinj : forall i j : Fin (F.elems.length + 1), g i = g j -> i = j := by
        intro i j hij; rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
        . exact False.elim (hnodup (Exists.intro i (Exists.intro j (And.intro hlt hij))))
        . exact Fin.ext heq
        . exact False.elim (hnodup (Exists.intro j (Exists.intro i (And.intro hgt hij.symm))))
      have hnd : NoDup ((allFin (F.elems.length + 1)).map g) :=
        noDup_map_inj g _ (noDup_allFin _) (fun i j _ _ => hinj i j)
      have hle := noDup_length_le ((allFin (F.elems.length + 1)).map g) F.elems hnd
        (fun x _ => F.complete x)
      rw [List.length_map, length_allFin] at hle; omega
  cases hdup with | intro i hi => cases hi with | intro j hij =>
  let p := j.val - i.val
  have hjlt := j.isLt
  have hilt := hij.1
  have hp : 0 < p := by omega
  have hstep : forall s : Nat, powSG F (s + p) u = F.mul (powSG F s u) (powSG F (p - 1) u) := by
    intro s; rw [powSG_add, show s + (p - 1) + 1 = s + p from by omega]
  have hfix1 : F.mul (powSG F i.val u) (powSG F (p - 1) u) = powSG F i.val u := by
    have heq : i.val + p = j.val := by omega
    rw [<- hstep i.val, heq]; exact hij.2.symm
  have hfixk : forall k : Nat, powSG F (i.val + k * p) u = powSG F i.val u := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hk : i.val + (k + 1) * p = (i.val + k * p) + p := by rw [Nat.succ_mul]; omega
      rw [hk, hstep, ih, hfix1]
  let m := (i.val + 1) * p - 1
  have hmp : i.val + 1 <= (i.val + 1) * p := Nat.le_mul_of_pos_right _ hp
  refine Exists.intro m ?_
  have hsum : m + m + 1 = (i.val + (i.val + 1) * p) + (m - i.val) := by omega
  rw [powSG_add, hsum]
  cases hdiff : m - i.val with
  | zero =>
    have hmi : m = i.val := by omega
    rw [hmi, Nat.add_zero]
    exact hfixk (i.val + 1)
  | succ d =>
    have he1 : (i.val + (i.val + 1) * p) + (d + 1) = (i.val + (i.val + 1) * p) + d + 1 := by omega
    rw [he1, <- powSG_add, hfixk (i.val + 1), powSG_add]
    have he2 : i.val + d + 1 = m := by omega
    rw [he2]

/-! ## Section 2: Green's Relations, Stability, and Cardinality Bounds -/

/-- Green's `R`-preorder: `x <=_R y` iff `x in y S^1`. -/
def Rle {S : Type} (F : FinSemigroup S) (x y : S) : Prop :=
  exists b : Option S, actR F y b = x

/-- Green's `L`-preorder: `x <=_L y` iff `x in S^1 y`. -/
def Lle {S : Type} (F : FinSemigroup S) (x y : S) : Prop :=
  exists a : Option S, actL F a y = x

/-- Green's `J`-preorder: `x <=_J y` iff `x in S^1 y S^1`. -/
def Jle {S : Type} (F : FinSemigroup S) (x y : S) : Prop :=
  exists a b : Option S, actL F a (actR F y b) = x

/-- Green's `R`-equivalence. -/
def Requiv {S : Type} (F : FinSemigroup S) (x y : S) : Prop := Rle F x y /\ Rle F y x

/-- Green's `L`-equivalence. -/
def Lequiv {S : Type} (F : FinSemigroup S) (x y : S) : Prop := Lle F x y /\ Lle F y x

/-- Green's `J`-equivalence. -/
def Jequiv {S : Type} (F : FinSemigroup S) (x y : S) : Prop := Jle F x y /\ Jle F y x

/-- Reflexivity of `Rle`. -/
theorem rle_refl {S : Type} (F : FinSemigroup S) (x : S) : Rle F x x :=
  Exists.intro none rfl

/-- Transitivity of `Rle`. -/
theorem rle_trans {S : Type} (F : FinSemigroup S) {x y z : S} (h1 : Rle F x y) (h2 : Rle F y z) :
    Rle F x z := by
  cases h1 with | intro b1 hb1 => cases h2 with | intro b2 hb2 =>
  refine Exists.intro (mulOpt1 F b2 b1) ?_
  rw [<- actR_mulOpt1, hb2, hb1]

/-- Reflexivity of `Lle`. -/
theorem lle_refl {S : Type} (F : FinSemigroup S) (x : S) : Lle F x x :=
  Exists.intro none rfl

/-- Transitivity of `Lle`. -/
theorem lle_trans {S : Type} (F : FinSemigroup S) {x y z : S} (h1 : Lle F x y) (h2 : Lle F y z) :
    Lle F x z := by
  cases h1 with | intro a1 ha1 => cases h2 with | intro a2 ha2 =>
  refine Exists.intro (mulOpt1 F a1 a2) ?_
  rw [actL_mulOpt1, ha2, ha1]

/-- Reflexivity of `Jle`. -/
theorem jle_refl {S : Type} (F : FinSemigroup S) (x : S) : Jle F x x :=
  Exists.intro none (Exists.intro none rfl)

/-- Transitivity of `Jle`. -/
theorem jle_trans {S : Type} (F : FinSemigroup S) {x y z : S} (h1 : Jle F x y) (h2 : Jle F y z) :
    Jle F x z := by
  cases h1 with | intro a1 h1' => cases h1' with | intro b1 h1'' =>
  cases h2 with | intro a2 h2' => cases h2' with | intro b2 h2'' =>
  refine Exists.intro (mulOpt1 F a1 a2) (Exists.intro (mulOpt1 F b2 b1) ?_)
  rw [<- actR_mulOpt1, <- actL_actR, actL_mulOpt1, actL_actR, h2'', h1'']

/-- `Rle` implies `Jle`. -/
theorem rle_imp_jle {S : Type} (F : FinSemigroup S) {x y : S} (h : Rle F x y) : Jle F x y :=
  match h with | Exists.intro b hb => Exists.intro none (Exists.intro b hb)

/-- `Lle` implies `Jle`. -/
theorem lle_imp_jle {S : Type} (F : FinSemigroup S) {x y : S} (h : Lle F x y) : Jle F x y :=
  match h with | Exists.intro a ha => Exists.intro a (Exists.intro none ha)

/-- `prodNE` lies `J`-below its head and tail elements. -/
theorem jle_prodNE_mem {S : Type} (F : FinSemigroup S) (a : S) (xs : List S) (z : S)
    (hz : z = a \/ MemL z xs) : Jle F (prodNE F a xs) z := by
  induction xs generalizing a z with
  | nil =>
    cases hz with
    | inl h => subst h; exact jle_refl F z
    | inr h => cases h
  | cons b xs ih =>
    cases hz with
    | inl ha =>
      subst ha; simp only [prodNE, List.foldl_cons]
      have h1 := ih (F.mul z b) (F.mul z b) (Or.inl rfl)
      have h2 : Jle F (F.mul z b) z := rle_imp_jle F (Exists.intro (some b) rfl)
      exact jle_trans F h1 h2
    | inr hmem =>
      cases List.mem_cons.mp hmem with
      | inl hzb =>
        subst hzb; simp only [prodNE, List.foldl_cons]
        have h1 := ih (F.mul a z) (F.mul a z) (Or.inl rfl)
        have h2 : Jle F (F.mul a z) z := lle_imp_jle F (Exists.intro (some a) rfl)
        exact jle_trans F h1 h2
      | inr hzxs =>
        simp only [prodNE, List.foldl_cons]
        exact ih (F.mul a b) z (Or.inr hzxs)

/-- `prodNE F a xs` is `R`-below `a`. -/
theorem rle_prodNE_head {S : Type} (F : FinSemigroup S) (a : S) (xs : List S) :
    Rle F (prodNE F a xs) a := by
  cases xs with
  | nil => exact rle_refl F a
  | cons b xs =>
    change Rle F (prodNE F (F.mul a b) xs) a
    rw [prodNE_cons_fold]
    exact Exists.intro (some (prodNE F b xs)) rfl

/-- Symmetry of `Requiv`. -/
theorem requiv_symm {S : Type} (F : FinSemigroup S) {x y : S} (h : Requiv F x y) : Requiv F y x :=
  And.intro h.2 h.1

/-- Transitivity of `Requiv`. -/
theorem requiv_trans {S : Type} (F : FinSemigroup S) {x y z : S} (h1 : Requiv F x y)
    (h2 : Requiv F y z) : Requiv F x z :=
  And.intro (rle_trans F h1.1 h2.1) (rle_trans F h2.2 h1.2)

/-- Symmetry of `Jequiv`. -/
theorem jequiv_symm {S : Type} (F : FinSemigroup S) {x y : S} (h : Jequiv F x y) : Jequiv F y x :=
  And.intro h.2 h.1

/-- Transitivity of `Jequiv`. -/
theorem jequiv_trans {S : Type} (F : FinSemigroup S) {x y z : S} (h1 : Jequiv F x y)
    (h2 : Jequiv F y z) : Jequiv F x z :=
  And.intro (jle_trans F h1.1 h2.1) (jle_trans F h2.2 h1.2)

private def decExistsOpt {S : Type} (F : FinSemigroup S) (P : Option S -> Prop)
    [hP : forall o, Decidable (P o)] : Decidable (exists o : Option S, P o) :=
  letI := F.decEq
  if h0 : P none then isTrue (Exists.intro none h0)
  else if h1 : F.elems.any (fun a => decide (P (some a))) then
    isTrue (by
      cases List.any_eq_true.mp h1 with | intro a ha =>
      exact Exists.intro (some a) (of_decide_eq_true ha.2))
  else
    isFalse (fun hex => by
      cases hex with | intro o ho => cases o with
      | none => exact h0 ho
      | some a =>
        have ha : F.elems.any (fun s => decide (P (some s))) = true :=
          List.any_eq_true.mpr (Exists.intro a (And.intro (F.complete a) (decide_eq_true ho)))
        exact h1 ha)

/-- Decidable membership in `Rle`. -/
instance instDecidableRle {S : Type} (F : FinSemigroup S) (x y : S) : Decidable (Rle F x y) :=
  letI := F.decEq
  decExistsOpt F (fun b => actR F y b = x)

/-- Decidable membership in `Lle`. -/
instance instDecidableLle {S : Type} (F : FinSemigroup S) (x y : S) : Decidable (Lle F x y) :=
  letI := F.decEq
  decExistsOpt F (fun a => actL F a y = x)

/-- Decidable membership in `Jle`. -/
instance instDecidableJle {S : Type} (F : FinSemigroup S) (x y : S) : Decidable (Jle F x y) :=
  letI := F.decEq
  letI : forall a : Option S, Decidable (exists b : Option S, actL F a (actR F y b) = x) :=
    fun a => decExistsOpt F (fun b => actL F a (actR F y b) = x)
  decExistsOpt F (fun a => exists b : Option S, actL F a (actR F y b) = x)

/-- Decidable Green's `R`-equivalence. -/
instance instDecidableRequiv {S : Type} (F : FinSemigroup S) (x y : S) : Decidable (Requiv F x y) :=
  letI := instDecidableRle F x y
  letI := instDecidableRle F y x
  inferInstanceAs (Decidable (Rle F x y /\ Rle F y x))

/-- Decidable Green's `J`-equivalence. -/
instance instDecidableJequiv {S : Type} (F : FinSemigroup S) (x y : S) : Decidable (Jequiv F x y) :=
  letI := instDecidableJle F x y
  letI := instDecidableJle F y x
  inferInstanceAs (Decidable (Jle F x y /\ Jle F y x))

/-- Finite-semigroup `R`-stability: `x <=_R y` and `x ~_J y` imply `y <=_R x`. -/
theorem stability_R {S : Type} (F : FinSemigroup S) {x y : S}
    (hr : Rle F x y) (hj : Jle F y x) : Rle F y x := by
  cases hr with | intro b hb =>
  cases hj with | intro a ha' => cases ha' with | intro c hcab =>
  cases b with
  | none => rw [<- hb]; exact rle_refl F y
  | some b0 =>
    have hxy : x = F.mul y b0 := hb.symm
    let t := mulOpt1 F (some b0) c
    have ht_some : exists t0 : S, t = some t0 /\ t0 = actR F b0 c := by
      cases c with
      | none => exact Exists.intro b0 (And.intro rfl rfl)
      | some c0 => exact Exists.intro (F.mul b0 c0) (And.intro rfl rfl)
    cases ht_some with | intro t0 ht0 =>
    have hy1 : y = actL F a (F.mul y t0) := by
      have h1 : actR F x c = actR F (F.mul y b0) c := by rw [hxy]
      have h2 : actR F (F.mul y b0) c = actR F y t := by
        change actR F (actR F y (some b0)) c = _
        exact actR_mulOpt1 F y (some b0) c
      have h3 : actR F y t = F.mul y t0 := by rw [ht0.1]; rfl
      rw [h1, h2, h3] at hcab; exact hcab.symm
    have hyk : forall k : Nat, y = actL F (powOpt F k a) (F.mul y (powSG F k t0)) := by
      intro k; induction k with
      | zero => cases a <;> exact hy1
      | succ k ih =>
        have heq1 : y = actL F (powOpt F k a) (F.mul (actL F a (F.mul y t0)) (powSG F k t0)) := by
          have htmp : F.mul y (powSG F k t0) = F.mul (actL F a (F.mul y t0)) (powSG F k t0) := by
            rw [<- hy1]
          rw [<- htmp]; exact ih
        rw [actL_mul, F.mul_assoc] at heq1
        have hstep : actL F (powOpt F k a) (actL F a (F.mul y (F.mul t0 (powSG F k t0)))) =
            actL F (powOpt F (k + 1) a) (F.mul y (powSG F (k + 1) t0)) := by
          rw [<- actL_mulOpt1]
          cases a with
          | none => rfl
          | some a0 =>
            have hp : mulOpt1 F (powOpt F k (some a0)) (some a0) = powOpt F (k + 1) (some a0) := by
              simp only [powOpt, mulOpt1]; rw [powSG_succ_right]
            rw [hp]; rfl
        rw [<- hstep]; exact heq1
    cases powSG_idem F t0 with | intro m hm =>
    let e := powSG F m t0
    have hye : F.mul y e = y := by
      have hkm := hyk m
      have h1 : F.mul y e = F.mul (actL F (powOpt F m a) (F.mul y e)) e := by
        have htmp : y = actL F (powOpt F m a) (F.mul y e) := hkm
        rw [<- htmp]
      rw [h1, actL_mul, F.mul_assoc, hm]; exact hkm.symm
    have hyt0 : F.mul y t0 = actR F x c := by
      rw [ht0.2, actR_mul, <- hxy]
    cases m with
    | zero =>
      change F.mul y t0 = y at hye
      rw [hyt0] at hye; exact Exists.intro c hye
    | succ m' =>
      have he_def : e = F.mul t0 (powSG F m' t0) := rfl
      rw [he_def, <- F.mul_assoc, hyt0] at hye
      refine Exists.intro (mulOpt1 F c (some (powSG F m' t0))) ?_
      rw [<- actR_mulOpt1]; exact hye

/-- Finite-semigroup `L`-stability: `x <=_L y` and `x ~_J y` imply `y <=_L x`. -/
theorem stability_L {S : Type} (F : FinSemigroup S) {x y : S}
    (hl : Lle F x y) (hj : Jle F y x) : Lle F y x := by
  have hr : Rle (revSG F) x y := by
    cases hl with | intro a ha => exact Exists.intro a (by cases a <;> exact ha)
  have hj' : Jle (revSG F) y x := by
    cases hj with | intro a ha => cases ha with | intro b hab =>
    refine Exists.intro b (Exists.intro a ?_)
    cases a with
    | none => cases b <;> exact hab
    | some a0 => cases b with
      | none => exact hab
      | some b0 =>
        change F.mul (F.mul a0 x) b0 = y
        rw [F.mul_assoc]
        exact hab
  have hrev := stability_R (revSG F) hr hj'
  cases hrev with | intro a ha => exact Exists.intro a (by cases a <;> exact ha)

/-- Left-zero witness set `E(v) = { u | u ~_J v /\ v * u = v }`. -/
def InE {S : Type} (F : FinSemigroup S) (v u : S) : Prop :=
  Jequiv F u v /\ F.mul v u = v

instance instDecidableInE {S : Type} (F : FinSemigroup S) (v u : S) : Decidable (InE F v u) :=
  letI := F.decEq
  letI := instDecidableJequiv F u v
  inferInstanceAs (Decidable (Jequiv F u v /\ F.mul v u = v))

/-- Elements of `E(v)` form a left-zero subsemigroup (`a * b = a`). -/
theorem left_zero_E {S : Type} (F : FinSemigroup S) {v a b : S}
    (ha : InE F v a) (hb : InE F v b) : F.mul a b = a := by
  have hl : Lle F v a := Exists.intro (some v) ha.2
  have hl' : Lle F a v := stability_L F hl ha.1.1
  cases hl' with | intro s hs =>
  calc
    F.mul a b = F.mul (actL F s v) b := by rw [hs]
    _ = actL F s (F.mul v b) := actL_mul F s v b
    _ = actL F s v := by rw [hb.2]
    _ = a := hs

/-- Any two elements of `E(v)` satisfy `v * (a * b) = v` and `(a * b) ~_J v`. -/
theorem inE_mul {S : Type} (F : FinSemigroup S) {v a b : S}
    (ha : InE F v a) (hb : InE F v b) : InE F v (F.mul a b) := by
  rw [left_zero_E F ha hb]; exact ha

/-- Canonical duplicate-free enumeration of `E(v)`. -/
def eList {S : Type} (F : FinSemigroup S) (v : S) : List S :=
  letI := F.decEq
  F.elems.filter (fun u => decide (InE F v u))

/-- Canonical duplicate-free enumeration of the `R`-class `R(v)`. -/
def rList {S : Type} (F : FinSemigroup S) (v : S) : List S :=
  letI := F.decEq
  F.elems.filter (fun r => decide (Requiv F r v))

/-- Canonical duplicate-free enumeration of the `J`-class `J(v)`. -/
def jList {S : Type} (F : FinSemigroup S) (v : S) : List S :=
  letI := F.decEq
  F.elems.filter (fun z => decide (Jequiv F z v))

/-- Filtering preserves duplicate-freedom of a list. -/
theorem noDup_filter {A : Type} (p : A -> Bool) (xs : List A) (hnd : NoDup xs) :
    NoDup (xs.filter p) := by
  induction hnd with
  | nil => exact NoDup.nil
  | @cons x xs hx hrest ih =>
    simp only [List.filter_cons]
    cases hp : p x with
    | false => exact ih
    | true =>
      refine NoDup.cons ?_ ih
      intro hmem
      exact hx (List.mem_filter.mp hmem).1

/-- `eList F v` is duplicate-free. -/
theorem noDup_eList {S : Type} (F : FinSemigroup S) (v : S) : NoDup (eList F v) :=
  noDup_filter _ F.elems F.noDup

/-- `rList F v` is duplicate-free. -/
theorem noDup_rList {S : Type} (F : FinSemigroup S) (v : S) : NoDup (rList F v) :=
  noDup_filter _ F.elems F.noDup

/-- `jList F v` is duplicate-free. -/
theorem noDup_jList {S : Type} (F : FinSemigroup S) (v : S) : NoDup (jList F v) :=
  noDup_filter _ F.elems F.noDup

/-- Membership in `eList F v` characterizes `InE F v`. -/
theorem mem_eList_iff {S : Type} (F : FinSemigroup S) (v u : S) :
    MemL u (eList F v) <-> InE F v u := by
  letI := F.decEq
  simp only [eList, List.mem_filter, decide_eq_true_eq]
  exact Iff.intro (fun h => h.2) (fun h => And.intro (F.complete u) h)

/-- Membership in `rList F v` characterizes `Requiv F _ v`. -/
theorem mem_rList_iff {S : Type} (F : FinSemigroup S) (v r : S) :
    MemL r (rList F v) <-> Requiv F r v := by
  letI := F.decEq
  simp only [rList, List.mem_filter, decide_eq_true_eq]
  exact Iff.intro (fun h => h.2) (fun h => And.intro (F.complete r) h)

/-- Membership in `jList F v` characterizes `Jequiv F _ v`. -/
theorem mem_jList_iff {S : Type} (F : FinSemigroup S) (v z : S) :
    MemL z (jList F v) <-> Jequiv F z v := by
  letI := F.decEq
  simp only [jList, List.mem_filter, decide_eq_true_eq]
  exact Iff.intro (fun h => h.2) (fun h => And.intro (F.complete z) h)

/-- `E(v)` has positive cardinality when inhabited. -/
theorem eList_pos_of_mem {S : Type} (F : FinSemigroup S) {v u : S} (hu : InE F v u) :
    1 <= (eList F v).length := by
  have hm : MemL u (eList F v) := (mem_eList_iff F v u).mpr hu
  cases h : eList F v with
  | nil => rw [h] at hm; cases hm
  | cons _ _ => simp

/-- Every `R`-class has positive cardinality (`1 <= |R(v)|`). -/
theorem rList_pos {S : Type} (F : FinSemigroup S) (v : S) : 1 <= (rList F v).length := by
  have hm : MemL v (rList F v) := (mem_rList_iff F v v).mpr (And.intro (rle_refl F v) (rle_refl F v))
  cases h : rList F v with
  | nil => rw [h] at hm; cases hm
  | cons _ _ => simp

/-- `|R(x)|` is invariant across `Requiv`. -/
theorem rList_length_congr {S : Type} (F : FinSemigroup S) {x y : S} (h : Requiv F x y) :
    (rList F x).length = (rList F y).length := by
  letI := F.decEq
  apply Nat.le_antisymm
  . exact noDup_length_le (rList F x) (rList F y) (noDup_rList F x)
      (fun r hr => (mem_rList_iff F y r).mpr (requiv_trans F ((mem_rList_iff F x r).mp hr) h))
  . exact noDup_length_le (rList F y) (rList F x) (noDup_rList F y)
      (fun r hr => (mem_rList_iff F x r).mpr (requiv_trans F ((mem_rList_iff F y r).mp hr) (requiv_symm F h)))

/-- `|J(x)|` is invariant across `Jequiv`. -/
theorem jList_length_congr {S : Type} (F : FinSemigroup S) {x y : S} (h : Jequiv F x y) :
    (jList F x).length = (jList F y).length := by
  letI := F.decEq
  apply Nat.le_antisymm
  . exact noDup_length_le (jList F x) (jList F y) (noDup_jList F x)
      (fun z hz => (mem_jList_iff F y z).mpr (jequiv_trans F ((mem_jList_iff F x z).mp hz) h))
  . exact noDup_length_le (jList F y) (jList F x) (noDup_jList F y)
      (fun z hz => (mem_jList_iff F x z).mpr (jequiv_trans F ((mem_jList_iff F y z).mp hz) (jequiv_symm F h)))

private theorem noDup_append_of_disjoint {A : Type} (xs ys : List A)
    (hx : NoDup xs) (hy : NoDup ys) (hdisj : forall z, MemL z xs -> Not (MemL z ys)) :
    NoDup (xs ++ ys) := by
  induction hx with
  | nil => exact hy
  | @cons x xs hnx hrest ih =>
    refine NoDup.cons ?_ (ih (fun z hz => hdisj z (List.mem_cons_of_mem x hz)))
    intro hmem
    cases List.mem_append.mp hmem with
    | inl h => exact hnx h
    | inr h => exact hdisj x List.mem_cons_self h

private theorem noDup_product_pairs {A B C : Type} (f : A -> B -> C)
    (xs : List A) (ys : List B)
    (hndx : NoDup xs) (hndy : NoDup ys)
    (hinj : forall x1 x2 y1 y2,
      MemL x1 xs -> MemL x2 xs -> MemL y1 ys -> MemL y2 ys ->
      f x1 y1 = f x2 y2 -> x1 = x2 /\ y1 = y2) :
    NoDup (xs.flatMap (fun x => ys.map (fun y => f x y))) /\
    (xs.flatMap (fun x => ys.map (fun y => f x y))).length = xs.length * ys.length := by
  induction hndx with
  | nil => exact And.intro NoDup.nil (by simp)
  | @cons x xs hx hrest ih =>
    have hsub := ih (fun x1 x2 y1 y2 h1 h2 hy1 hy2 heq =>
      hinj x1 x2 y1 y2 (List.mem_cons_of_mem x h1) (List.mem_cons_of_mem x h2) hy1 hy2 heq)
    have hrow : NoDup (ys.map (fun y => f x y)) :=
      noDup_map_inj (fun y => f x y) ys hndy
        (fun y1 y2 hy1 hy2 heq =>
          (hinj x x y1 y2 List.mem_cons_self List.mem_cons_self hy1 hy2 heq).2)
    have hdisj : forall z, MemL z (ys.map (fun y => f x y)) ->
        Not (MemL z (xs.flatMap (fun x' => ys.map (fun y => f x' y)))) := by
      intro z hz1 hz2
      cases List.mem_map.mp hz1 with | intro y1 hy1 =>
      cases List.mem_flatMap.mp hz2 with | intro x' hx' =>
      cases List.mem_map.mp hx'.2 with | intro y2 hy2 =>
      have heq : f x y1 = f x' y2 := hy1.2.trans hy2.2.symm
      have hxx' := (hinj x x' y1 y2 List.mem_cons_self (List.mem_cons_of_mem x hx'.1) hy1.1 hy2.1 heq).1
      subst hxx'; exact hx hx'.1
    have hnd_app := noDup_append_of_disjoint (ys.map (fun y => f x y))
      (xs.flatMap (fun x' => ys.map (fun y => f x' y))) hrow hsub.1 hdisj
    refine And.intro ?_ ?_
    . simpa [List.flatMap_cons] using hnd_app
    . simp only [List.flatMap_cons, List.length_append, List.length_map, hsub.2,
        List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem list_find?_of_mem {A : Type} (p : A -> Bool) (xs : List A) (a : A)
    (hm : MemL a xs) (hp : p a = true) :
    exists a0 : A, xs.find? p = some a0 /\ p a0 = true := by
  induction xs with
  | nil => cases hm
  | cons x xs ih =>
    simp only [List.find?]
    cases hpx : p x with
    | true => exact Exists.intro x (And.intro rfl hpx)
    | false =>
      cases List.mem_cons.mp hm with
      | inl hax => rw [hax, hpx] at hp; cases hp
      | inr hmxs => exact ih hmxs

/-- Computable selector returning `s in Option S` with `actL F s v = e` when `e <=_L v`. -/
private def findLeftOpt {S : Type} (F : FinSemigroup S) (e v : S) : Option (Option S) :=
  letI := F.decEq
  if v = e then some none
  else match F.elems.find? (fun a => decide (F.mul a v = e)) with
    | some a => some (some a)
    | none => none

private theorem findLeftOpt_spec {S : Type} (F : FinSemigroup S) (e v : S) (hl : Lle F e v) :
    exists s : Option S, findLeftOpt F e v = some s /\ actL F s v = e := by
  letI := F.decEq
  simp only [findLeftOpt]
  by_cases hve : v = e
  . simp only [hve, ite_true]; exact Exists.intro none (And.intro rfl rfl)
  . simp only [hve, ite_false]
    have ha : exists a : S, F.mul a v = e := by
      cases hl with | intro o ho => cases o with
      | none => exact False.elim (hve ho)
      | some a => exact Exists.intro a ho
    cases ha with | intro a ha =>
    have hf := list_find?_of_mem (fun x => decide (F.mul x v = e)) F.elems a
      (F.complete a) (decide_eq_true ha)
    cases hf with | intro a0 ha0 =>
    rw [ha0.1]
    exact Exists.intro (some a0) (And.intro rfl (of_decide_eq_true ha0.2))

/-- Constructive cardinality bound `|E(v)| * |R(v)| <= |J(v)|`. -/
theorem card_E_mul_R_le_J {S : Type} (F : FinSemigroup S) (v : S) :
    (eList F v).length * (rList F v).length <= (jList F v).length := by
  letI := F.decEq
  let f : S -> S -> S := fun e r =>
    match findLeftOpt F e v with
    | some s => actL F s r
    | none => v
  have hf_spec : forall e r, InE F v e -> Requiv F r v ->
      Jequiv F (f e r) v /\ F.mul v (f e r) = r /\
      (forall t' : Option S, actR F r t' = v -> actR F (f e r) t' = e) := by
    intro e r he hr
    have hl : Lle F e v := stability_L F (Exists.intro (some v) he.2) he.1.1
    cases findLeftOpt_spec F e v hl with | intro s hs =>
    have hfer : f e r = actL F s r := by simp only [f, hs.1]
    cases hr.1 with | intro t ht =>
    have hrt : actL F s r = actR F e t := by
      calc
        actL F s r = actL F s (actR F v t) := by rw [ht]
        _ = actR F (actL F s v) t := (actL_actR F s v t).symm
        _ = actR F e t := by rw [hs.2]
    refine And.intro (And.intro ?_ ?_) (And.intro ?_ ?_)
    . rw [hfer]
      exact jle_trans F (Exists.intro s (Exists.intro none rfl)) (rle_imp_jle F hr.1)
    . cases hr.2 with | intro t' ht' =>
      have hez : actR F (f e r) t' = e := by
        rw [hfer]
        calc
          actR F (actL F s r) t' = actL F s (actR F r t') := actL_actR F s r t'
          _ = actL F s v := by rw [ht']
          _ = e := hs.2
      exact jle_trans F he.1.2 (Exists.intro none (Exists.intro t' hez))
    . calc
        F.mul v (f e r) = F.mul v (actR F e t) := by rw [hfer, hrt]
        _ = actR F (F.mul v e) t := actR_mul F v e t
        _ = actR F v t := by rw [he.2]
        _ = r := ht
    . intro t' ht'
      rw [hfer]
      calc
        actR F (actL F s r) t' = actL F s (actR F r t') := actL_actR F s r t'
        _ = actL F s v := by rw [ht']
        _ = e := hs.2
  have hinj : forall e1 e2 r1 r2,
      MemL e1 (eList F v) -> MemL e2 (eList F v) ->
      MemL r1 (rList F v) -> MemL r2 (rList F v) ->
      f e1 r1 = f e2 r2 -> e1 = e2 /\ r1 = r2 := by
    intro e1 e2 r1 r2 he1 he2 hr1 hr2 heq
    have hsp1 := hf_spec e1 r1 ((mem_eList_iff F v e1).mp he1) ((mem_rList_iff F v r1).mp hr1)
    have hsp2 := hf_spec e2 r2 ((mem_eList_iff F v e2).mp he2) ((mem_rList_iff F v r2).mp hr2)
    have hr12 : r1 = r2 := by
      calc
        r1 = F.mul v (f e1 r1) := hsp1.2.1.symm
        _ = F.mul v (f e2 r2) := by rw [heq]
        _ = r2 := hsp2.2.1
    refine And.intro ?_ hr12
    cases ((mem_rList_iff F v r1).mp hr1).2 with | intro t' ht' =>
    have ht'' : actR F r2 t' = v := by rw [<- hr12]; exact ht'
    calc
      e1 = actR F (f e1 r1) t' := (hsp1.2.2 t' ht').symm
      _ = actR F (f e2 r2) t' := by rw [heq]
      _ = e2 := hsp2.2.2 t' ht''
  have hprod := noDup_product_pairs f (eList F v) (rList F v) (noDup_eList F v) (noDup_rList F v) hinj
  have hsub : forall z, MemL z ((eList F v).flatMap (fun e => (rList F v).map (fun r => f e r))) ->
      MemL z (jList F v) := by
    intro z hz
    cases List.mem_flatMap.mp hz with | intro e he =>
    cases List.mem_map.mp he.2 with | intro r hr =>
    have hsp := hf_spec e r ((mem_eList_iff F v e).mp he.1) ((mem_rList_iff F v r).mp hr.1)
    rw [<- hr.2]
    exact (mem_jList_iff F v (f e r)).mpr hsp.1
  rw [<- hprod.2]
  exact noDup_length_le _ (jList F v) hprod.1 hsub

/-- When `R != J` inside a `J`-class, `J` contains at least two disjoint `R`-classes of equal size. -/
theorem two_mul_R_le_J_of_ne {S : Type} (F : FinSemigroup S) (x : S)
    (hdiff : exists y : S, Jequiv F y x /\ Not (Requiv F y x)) :
    2 * (rList F x).length <= (jList F x).length := by
  letI := F.decEq
  cases hdiff with | intro y hy =>
  cases hy.1.1 with | intro a ha' => cases ha' with | intro b hab =>
  let x0 := actR F x b
  have hrx0x : Rle F x0 x := Exists.intro b rfl
  have hlyx0 : Lle F y x0 := Exists.intro a hab
  have hjx0x : Jequiv F x0 x :=
    And.intro (rle_imp_jle F hrx0x) (jle_trans F hy.1.2 (lle_imp_jle F hlyx0))
  have hr_eq : Requiv F x0 x := And.intro hrx0x (stability_R F hrx0x hjx0x.2)
  have hjyx0 : Jequiv F y x0 := jequiv_trans F hy.1 (jequiv_symm F hjx0x)
  have hl_eq : Lle F x0 y := stability_L F hlyx0 hjyx0.2
  cases hl_eq with | intro u0 hu0 =>
  have h_le_ry : (rList F x).length <= (rList F y).length := by
    let g : S -> S := fun r => actL F a r
    have hg_inj : forall r1 r2, MemL r1 (rList F x) -> MemL r2 (rList F x) -> g r1 = g r2 -> r1 = r2 := by
      intro r1 r2 hr1 hr2 hgeq
      have hrr1 := requiv_trans F ((mem_rList_iff F x r1).mp hr1) (requiv_symm F hr_eq)
      have hrr2 := requiv_trans F ((mem_rList_iff F x r2).mp hr2) (requiv_symm F hr_eq)
      cases hrr1.1 with | intro v1 hv1 =>
      cases hrr2.1 with | intro v2 hv2 =>
      calc
        r1 = actR F x0 v1 := hv1.symm
        _ = actR F (actL F u0 y) v1 := by rw [hu0]
        _ = actL F u0 (actR F y v1) := actL_actR F u0 y v1
        _ = actL F u0 (actR F (actL F a x0) v1) := by rw [hab]
        _ = actL F u0 (actL F a (actR F x0 v1)) := by rw [actL_actR]
        _ = actL F u0 (actL F a r1) := by rw [hv1]
        _ = actL F u0 (actL F a r2) := congrArg (actL F u0) hgeq
        _ = actL F u0 (actL F a (actR F x0 v2)) := by rw [hv2]
        _ = actL F u0 (actR F (actL F a x0) v2) := by rw [actL_actR]
        _ = actL F u0 (actR F y v2) := by rw [hab]
        _ = actR F (actL F u0 y) v2 := (actL_actR F u0 y v2).symm
        _ = actR F x0 v2 := by rw [hu0]
        _ = r2 := hv2
    have hnd_map := noDup_map_inj g (rList F x) (noDup_rList F x) hg_inj
    have hsub_ry : forall z, MemL z ((rList F x).map g) -> MemL z (rList F y) := by
      intro z hz
      cases List.mem_map.mp hz with | intro r hr =>
      have hrr := requiv_trans F ((mem_rList_iff F x r).mp hr.1) (requiv_symm F hr_eq)
      cases hrr.1 with | intro v hv =>
      cases hrr.2 with | intro v' hv' =>
      rw [<- hr.2]
      refine (mem_rList_iff F y (g r)).mpr (And.intro ?_ ?_)
      . refine Exists.intro v ?_
        change actR F y v = actL F a r
        calc
          actR F y v = actR F (actL F a x0) v := by rw [hab]
          _ = actL F a (actR F x0 v) := actL_actR F a x0 v
          _ = actL F a r := by rw [hv]
      . refine Exists.intro v' ?_
        change actR F (actL F a r) v' = y
        rw [actL_actR, hv', hab]
    have hlen := noDup_length_le ((rList F x).map g) (rList F y) hnd_map hsub_ry
    rw [List.length_map] at hlen
    exact hlen
  have hdisj : forall z, MemL z (rList F x) -> Not (MemL z (rList F y)) := by
    intro z hzx hzy
    exact hy.2 (requiv_trans F (requiv_symm F ((mem_rList_iff F y z).mp hzy))
      ((mem_rList_iff F x z).mp hzx))
  have hnd_both := noDup_append_of_disjoint (rList F x) (rList F y) (noDup_rList F x) (noDup_rList F y) hdisj
  have hsub_j : forall z, MemL z (rList F x ++ rList F y) -> MemL z (jList F x) := by
    intro z hz
    cases List.mem_append.mp hz with
    | inl hzx =>
      have hrx := (mem_rList_iff F x z).mp hzx
      exact (mem_jList_iff F x z).mpr (And.intro (rle_imp_jle F hrx.1) (rle_imp_jle F hrx.2))
    | inr hzy =>
      have hry := (mem_rList_iff F y z).mp hzy
      exact (mem_jList_iff F x z).mpr
        (jequiv_trans F (And.intro (rle_imp_jle F hry.1) (rle_imp_jle F hry.2)) hy.1)
  have hle_j := noDup_length_le (rList F x ++ rList F y) (jList F x) hnd_both hsub_j
  rw [List.length_append] at hle_j
  omega

/-- Maximum value of a nonempty or empty list of naturals. -/
def listMax : List Nat -> Nat
  | [] => 0
  | n :: ns => Nat.max n (listMax ns)

/-- Every element of `xs` is bounded by `listMax xs`. -/
theorem le_listMax (x : Nat) (xs : List Nat) (hx : MemL x xs) : x <= listMax xs := by
  induction xs with
  | nil => cases hx
  | cons y xs ih =>
    cases List.mem_cons.mp hx with
    | inl hxy => subst hxy; exact Nat.le_max_left x (listMax xs)
    | inr hm => exact Nat.le_trans (ih hm) (Nat.le_max_right y (listMax xs))

/-- Any nonempty list of naturals attains its `listMax`. -/
theorem exists_eq_listMax (xs : List Nat) (hne : xs != []) :
    exists x : Nat, MemL x xs /\ listMax xs = x := by
  induction xs with
  | nil => simp at hne
  | cons y xs ih =>
    cases xs with
    | nil => exact Exists.intro y (And.intro List.mem_cons_self (Nat.max_zero y))
    | cons z zs =>
      cases ih (by simp) with | intro m hm =>
      by_cases h : y <= m
      . refine Exists.intro m (And.intro (List.mem_cons_of_mem y hm.1) ?_)
        change Nat.max y (listMax (z :: zs)) = m
        rw [hm.2]; exact Nat.max_eq_right h
      . refine Exists.intro y (And.intro List.mem_cons_self ?_)
        change Nat.max y (listMax (z :: zs)) = y
        rw [hm.2]; exact Nat.max_eq_left (Nat.le_of_not_ge h)

/-- Maximum `|E(r)|` across an entire `R`-class `R(v)`. -/
def maxEInR {S : Type} (F : FinSemigroup S) (v : S) : Nat :=
  listMax ((rList F v).map (fun r => (eList F r).length))

/-- Every element in `R(v)` has `|E(r)| <= maxEInR F v`. -/
theorem eList_length_le_maxEInR {S : Type} (F : FinSemigroup S) {v r : S} (hr : Requiv F r v) :
    (eList F r).length <= maxEInR F v := by
  apply le_listMax
  exact List.mem_map.mpr (Exists.intro r (And.intro ((mem_rList_iff F v r).mpr hr) rfl))

/-- `maxEInR` is invariant across an `R`-class. -/
theorem maxEInR_congr {S : Type} (F : FinSemigroup S) {x y : S} (h : Requiv F x y) :
    maxEInR F x = maxEInR F y := by
  have hle1 : maxEInR F x <= maxEInR F y := by
    have hpos := rList_pos F x
    have hne : (rList F x).map (fun r => (eList F r).length) != [] := by
      cases hrx : rList F x with
      | nil => rw [hrx] at hpos; simp at hpos
      | cons _ _ => simp
    cases exists_eq_listMax _ hne with | intro m hm =>
    cases List.mem_map.mp hm.1 with | intro r hr =>
    rw [maxEInR, hm.2, <- hr.2]
    exact eList_length_le_maxEInR F (requiv_trans F ((mem_rList_iff F x r).mp hr.1) h)
  have hle2 : maxEInR F y <= maxEInR F x := by
    have hpos := rList_pos F y
    have hne : (rList F y).map (fun r => (eList F r).length) != [] := by
      cases hry : rList F y with
      | nil => rw [hry] at hpos; simp at hpos
      | cons _ _ => simp
    cases exists_eq_listMax _ hne with | intro m hm =>
    cases List.mem_map.mp hm.1 with | intro r hr =>
    rw [maxEInR, hm.2, <- hr.2]
    exact eList_length_le_maxEInR F (requiv_trans F ((mem_rList_iff F y r).mp hr.1) (requiv_symm F h))
  exact Nat.le_antisymm hle1 hle2

/-- `maxEInR F v * |R(v)| <= |J(v)|`. -/
theorem maxEInR_mul_R_le_J {S : Type} (F : FinSemigroup S) (v : S) :
    maxEInR F v * (rList F v).length <= (jList F v).length := by
  have hpos := rList_pos F v
  have hne : (rList F v).map (fun r => (eList F r).length) != [] := by
    cases hrv : rList F v with
    | nil => rw [hrv] at hpos; simp at hpos
    | cons _ _ => simp
  cases exists_eq_listMax _ hne with | intro m hm =>
  cases List.mem_map.mp hm.1 with | intro r hr =>
  have hrv : Requiv F r v := (mem_rList_iff F v r).mp hr.1
  have hjrv : Jequiv F r v := And.intro (rle_imp_jle F hrv.1) (rle_imp_jle F hrv.2)
  rw [maxEInR, hm.2, <- hr.2, <- rList_length_congr F hrv, <- jList_length_congr F hjrv]
  exact card_E_mul_R_le_J F r

/-- Upper cone `U(x) = { u | x <=_J u }`. -/
def uList {S : Type} (F : FinSemigroup S) (x : S) : List S :=
  letI := F.decEq
  F.elems.filter (fun u => decide (Jle F x u))

/-- Strict upper cone `U_<(x) = { u | x <=_J u /\ ~ (u <=_J x) }`. -/
def uStrictList {S : Type} (F : FinSemigroup S) (x : S) : List S :=
  letI := F.decEq
  F.elems.filter (fun u => decide (Jle F x u /\ Not (Jle F u x)))

/-- `uList F x` is duplicate-free. -/
theorem noDup_uList {S : Type} (F : FinSemigroup S) (x : S) : NoDup (uList F x) :=
  noDup_filter _ F.elems F.noDup

/-- `uStrictList F x` is duplicate-free. -/
theorem noDup_uStrictList {S : Type} (F : FinSemigroup S) (x : S) : NoDup (uStrictList F x) :=
  noDup_filter _ F.elems F.noDup

/-- Membership in `uList F x` characterizes `Jle F x`. -/
theorem mem_uList_iff {S : Type} (F : FinSemigroup S) (x u : S) :
    MemL u (uList F x) <-> Jle F x u := by
  letI := F.decEq
  simp only [uList, List.mem_filter, decide_eq_true_eq]
  exact Iff.intro (fun h => h.2) (fun h => And.intro (F.complete u) h)

/-- Membership in `uStrictList F x` characterizes strict `J`-dominance over `x`. -/
theorem mem_uStrictList_iff {S : Type} (F : FinSemigroup S) (x u : S) :
    MemL u (uStrictList F x) <-> Jle F x u /\ Not (Jle F u x) := by
  letI := F.decEq
  simp only [uStrictList, List.mem_filter, decide_eq_true_eq]
  exact Iff.intro (fun h => h.2) (fun h => And.intro (F.complete u) h)

/-- Disjoint decomposition `|U_<(x)| + |J(x)| = |U(x)|`. -/
theorem uStrictList_add_jList_eq_uList {S : Type} (F : FinSemigroup S) (x : S) :
    (uStrictList F x).length + (jList F x).length = (uList F x).length := by
  letI := F.decEq
  have hdisj : forall z, MemL z (uStrictList F x) -> Not (MemL z (jList F x)) := by
    intro z hzs hzj
    have h1 := (mem_uStrictList_iff F x z).mp hzs
    have h2 := (mem_jList_iff F x z).mp hzj
    exact h1.2 h2.1
  have hnd := noDup_append_of_disjoint (uStrictList F x) (jList F x)
    (noDup_uStrictList F x) (noDup_jList F x) hdisj
  have hle1 : (uStrictList F x ++ jList F x).length <= (uList F x).length := by
    apply noDup_length_le _ _ hnd
    intro z hz
    cases List.mem_append.mp hz with
    | inl hzs => exact (mem_uList_iff F x z).mpr ((mem_uStrictList_iff F x z).mp hzs).1
    | inr hzj => exact (mem_uList_iff F x z).mpr ((mem_jList_iff F x z).mp hzj).2
  have hle2 : (uList F x).length <= (uStrictList F x ++ jList F x).length := by
    apply noDup_length_le _ _ (noDup_uList F x)
    intro z hzu
    have hjxz := (mem_uList_iff F x z).mp hzu
    by_cases hzx : Jle F z x
    . exact List.mem_append.mpr (Or.inr ((mem_jList_iff F x z).mpr (And.intro hzx hjxz)))
    . exact List.mem_append.mpr (Or.inl ((mem_uStrictList_iff F x z).mpr (And.intro hjxz hzx)))
  rw [List.length_append] at hle1 hle2
  exact Nat.le_antisymm hle1 hle2

/-- `|U(x)| <= |S|`. -/
theorem uList_length_le_elems {S : Type} (F : FinSemigroup S) (x : S) :
    (uList F x).length <= F.elems.length := by
  letI := F.decEq
  exact noDup_length_le (uList F x) F.elems (noDup_uList F x) (fun _ _ => F.complete _)

/-- Strict `J`-above elements satisfy `|U(y)| <= |U_<(x)|`. -/
theorem uList_length_le_uStrict_of_strict {S : Type} (F : FinSemigroup S) {x y : S}
    (hxy : Jle F x y) (hnot : Not (Jle F y x)) :
    (uList F y).length <= (uStrictList F x).length := by
  letI := F.decEq
  apply noDup_length_le (uList F y) (uStrictList F x) (noDup_uList F y)
  intro z hz
  have hyz := (mem_uList_iff F y z).mp hz
  refine (mem_uStrictList_iff F x z).mpr (And.intro (jle_trans F hxy hyz) ?_)
  intro hzx
  exact hnot (jle_trans F hyz hzx)

end PNP.DaviaudPT25
