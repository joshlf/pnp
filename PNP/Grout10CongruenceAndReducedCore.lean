/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DingK06FiniteFieldRankCore

/-!
# Symmetric Matrix Factorization, Congruence, and Determinant Core (Grout 2010)

Pure Core Lean 4 formalization of the linear-algebraic foundations of Jason Grout, *"The minimum
rank problem over finite fields"* (*Electronic Journal of Linear Algebra*, Vol. 20, pp. 691-716,
Nov 2010, `doi:10.13001/1081-3810.1402`), anchored on `PNP.DingK06FiniteFieldRankCore`.

## Main Components

1. **Field Powers, Signs, Finite Sums, and Products (`Section 1`):**
   - `fieldPow`, `signPow`, `prodFin`, reindexing `sumFin_bij`, block splitting `sumFin_add_split`,
     index extraction `sumFin_succAbove`, and skew-symmetric cancellation `sumFin_skew_eq_zero`.
2. **Matrix Algebra, Invertibility, Congruence, and Inline Lemma 2.3 / Corollary 2.4 (`Section 2`):**
   - `matMul`, `matId`, `matScale`, `matDiag`, `matBlockDiag`, `matVecMul`, `quadForm`,
     `IsInvertible`, `IsCongruent`, Definition 3.10 (`IsProjCongruent`), full-rank invertibility
     `isInvertible_of_matRank_eq`, inline Lemma 2.3 (`lemma2_3_sym_factor`: `A = U^t B U` with
     invertible principal submatrix `B`), and Corollary 2.4 (`corollary2_4_rank_le_iff`).
3. **Inline Determinant Engine over Arbitrary Fields (`Section 3`):**
   - Computable Laplace-expansion determinant `matDet`, alternating row- and column-multilinear
     characterizations, uniqueness `altRowMultilin_eq_det_mul_id`, multiplicativity `matDet_mul`,
     invertibility criterion `isInvertible_iff_matDet_ne_zero`, transpose invariance
     `matDet_transpose`, and the congruence law `matDet_congruent` (`det(C^t B C) = (det C)^2 det B`).
-/

set_option autoImplicit false

namespace PNP.Grout10

open PNP.DingK06
open PNP.Hughes06

/-! ## Section 1: Field, Power, Sum, and Product Helpers -/

/-- Natural-number power `a^n` in a field `K`. -/
def fieldPow {F : Type} (K : FieldOps F) (a : F) : Nat -> F
  | 0 => K.one
  | n + 1 => K.mul a (fieldPow K a n)

/-- `fieldPow K a (m + n) = fieldPow K a m * fieldPow K a n`. -/
theorem fieldPow_add {F : Type} (K : FieldOps F) (a : F) (m n : Nat) :
    fieldPow K a (m + n) = K.mul (fieldPow K a m) (fieldPow K a n) := by
  induction m with
  | zero => simp only [Nat.zero_add, fieldPow, K.one_mul]
  | succ m ih => rw [Nat.succ_add, fieldPow, fieldPow, ih, K.mul_assoc]

/-- `fieldPow K (a * b) n = fieldPow K a n * fieldPow K b n`. -/
theorem fieldPow_mul {F : Type} (K : FieldOps F) (a b : F) (n : Nat) :
    fieldPow K (K.mul a b) n = K.mul (fieldPow K a n) (fieldPow K b n) := by
  induction n with
  | zero => simp only [fieldPow, K.one_mul]
  | succ n ih =>
      dsimp only [fieldPow]
      rw [ih, K.mul_assoc, K.mul_assoc, <- K.mul_assoc b, K.mul_comm b (fieldPow K a n),
        K.mul_assoc (fieldPow K a n) b, <- K.mul_assoc]

/-- Alternating sign `(-1)^n` in a field `K`. -/
def signPow {F : Type} (K : FieldOps F) (n : Nat) : F :=
  if n % 2 = 0 then K.one else K.neg K.one

/-- `signPow K (n + 1) = -(signPow K n)`. -/
theorem signPow_succ {F : Type} (K : FieldOps F) (n : Nat) :
    signPow K (n + 1) = K.neg (signPow K n) := by
  dsimp only [signPow]
  by_cases h : n % 2 = 0
  . have h1 : Ne ((n + 1) % 2) 0 := by omega
    simp only [h, h1, ite_true, ite_false]
  . have h1 : (n + 1) % 2 = 0 := by omega
    simp only [h, h1, ite_true, ite_false, K.neg_neg]

/-- `signPow K (a + b) = signPow K a * signPow K b`. -/
theorem signPow_add {F : Type} (K : FieldOps F) (a b : Nat) :
    signPow K (a + b) = K.mul (signPow K a) (signPow K b) := by
  dsimp only [signPow]
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  . have hab : (a + b) % 2 = 0 := by omega
    simp only [ha, hb, hab, ite_true, K.one_mul]
  . have hab : Ne ((a + b) % 2) 0 := by omega
    simp only [ha, hb, hab, ite_true, ite_false, K.one_mul]
  . have hab : Ne ((a + b) % 2) 0 := by omega
    simp only [ha, hb, hab, ite_true, ite_false, K.mul_one]
  . have hab : (a + b) % 2 = 0 := by omega
    simp only [ha, hb, hab, ite_true, ite_false, K.neg_mul, K.mul_neg, K.one_mul, K.neg_neg]

/-- Right cancellation for field addition. -/
theorem field_add_right_cancel {F : Type} (K : FieldOps F) {a b c : F}
    (h : K.add a c = K.add b c) : a = b := by
  rw [K.add_comm a c, K.add_comm b c] at h
  exact K.add_left_cancel h

/-- Left cancellation for field multiplication by a nonzero element. -/
theorem field_mul_left_cancel {F : Type} (K : FieldOps F) {a b c : F}
    (ha : Ne a K.zero) (h : K.mul a b = K.mul a c) : b = c := by
  have h1 := congrArg (K.mul (K.inv a)) h
  rw [<- K.mul_assoc, <- K.mul_assoc, K.inv_mul ha, K.one_mul, K.one_mul] at h1
  exact h1

/-- Inverse of a nonzero element is nonzero. -/
theorem field_inv_ne_zero {F : Type} (K : FieldOps F) {a : F} (ha : Ne a K.zero) :
    Ne (K.inv a) K.zero := by
  intro h
  have h1 := K.mul_inv a ha
  rw [h, K.mul_zero] at h1
  exact K.zero_ne_one h1

/-- `(-a) * (-b) = a * b`. -/
theorem field_neg_mul_neg {F : Type} (K : FieldOps F) (a b : F) :
    K.mul (K.neg a) (K.neg b) = K.mul a b := by
  rw [K.neg_mul, K.mul_neg, K.neg_neg]

/-- Injectivity of `List.get` on a duplicate-free list. -/
theorem nodup_get_inj {alpha_T : Type} :
    forall {L : List alpha_T}, L.Nodup ->
      forall {i j : Fin L.length}, L.get i = L.get j -> i = j
  | [], _, i, _, _ => Fin.elim0 i
  | x :: xs, hnd, Fin.mk 0 _, Fin.mk 0 _, _ => rfl
  | x :: xs, hnd, Fin.mk 0 _, Fin.mk (j + 1) hj, heq => by
      exfalso
      rw [List.nodup_cons] at hnd
      have hmem : Membership.mem xs (xs.get (Fin.mk j (Nat.lt_of_succ_lt_succ hj))) :=
        List.get_mem xs _
      dsimp only [List.get] at heq
      rw [heq] at hnd
      exact hnd.1 hmem
  | x :: xs, hnd, Fin.mk (i + 1) hi, Fin.mk 0 _, heq => by
      exfalso
      rw [List.nodup_cons] at hnd
      have hmem : Membership.mem xs (xs.get (Fin.mk i (Nat.lt_of_succ_lt_succ hi))) :=
        List.get_mem xs _
      dsimp only [List.get] at heq
      rw [<- heq] at hnd
      exact hnd.1 hmem
  | x :: xs, hnd, Fin.mk (i + 1) hi, Fin.mk (j + 1) hj, heq => by
      rw [List.nodup_cons] at hnd
      have ih := nodup_get_inj hnd.2
        (i := Fin.mk i (Nat.lt_of_succ_lt_succ hi))
        (j := Fin.mk j (Nat.lt_of_succ_lt_succ hj)) heq
      exact Fin.ext (congrArg (fun t : Fin xs.length => t.val + 1) ih)

/-- `sumList` respects pointwise equality on list members. -/
theorem sumList_congr {F : Type} (K : FieldOps F) {alpha_T : Type} {l : List alpha_T}
    {f g : alpha_T -> F} (h : forall x, Membership.mem l x -> f x = g x) :
    sumList K l f = sumList K l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [sumList_cons, h x List.mem_cons_self]
      rw [ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- `sumList` distributes over pointwise addition. -/
theorem sumList_add {F : Type} (K : FieldOps F) {alpha_T : Type} (l : List alpha_T)
    (f g : alpha_T -> F) :
    sumList K l (fun x => K.add (f x) (g x)) = K.add (sumList K l f) (sumList K l g) := by
  induction l with
  | nil => simp only [sumList_nil, K.zero_add]
  | cons x xs ih =>
      simp only [sumList_cons, ih]
      rw [K.add_assoc, <- K.add_assoc (g x), K.add_comm (g x) (sumList K xs f),
        K.add_assoc (sumList K xs f), <- K.add_assoc]

/-- Right scaling distributes over `sumList`. -/
theorem sumList_mul_right {F : Type} (K : FieldOps F) {alpha_T : Type} (l : List alpha_T)
    (f : alpha_T -> F) (c : F) :
    K.mul (sumList K l f) c = sumList K l (fun x => K.mul (f x) c) := by
  rw [K.mul_comm, sumList_mul_left]
  exact sumList_congr K (fun x _ => K.mul_comm c (f x))

/-- Negation distributes over `sumList`. -/
theorem sumList_neg {F : Type} (K : FieldOps F) {alpha_T : Type} (l : List alpha_T)
    (f : alpha_T -> F) :
    K.neg (sumList K l f) = sumList K l (fun x => K.neg (f x)) := by
  have h1 : K.neg (sumList K l f) = K.mul (K.neg K.one) (sumList K l f) := by
    rw [K.neg_mul, K.one_mul]
  rw [h1, sumList_mul_left]
  exact sumList_congr K (fun x _ => by rw [K.neg_mul, K.one_mul])

/-- `sumList` over `l.map g` equals `sumList` of `f o g` over `l`. -/
theorem sumList_map {F : Type} (K : FieldOps F) {alpha_T beta_T : Type} (l : List alpha_T)
    (g : alpha_T -> beta_T) (f : beta_T -> F) :
    sumList K (l.map g) f = sumList K l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, sumList_cons, ih]

/-- Order of summation commutes for double `sumList`. -/
theorem sumList_swap {F : Type} (K : FieldOps F) {alpha_T beta_T : Type}
    (l1 : List alpha_T) (l2 : List beta_T) (f : alpha_T -> beta_T -> F) :
    sumList K l1 (fun x => sumList K l2 (fun y => f x y)) =
      sumList K l2 (fun y => sumList K l1 (fun x => f x y)) := by
  induction l1 with
  | nil =>
      simp only [sumList_nil]
      exact (sumList_eq_zero K l2 (fun _ => K.zero) (fun _ _ => rfl)).symm
  | cons x xs ih => simp only [sumList_cons, ih, sumList_add]

/-- Pulling an element out of `sumList` via `List.erase`. -/
theorem sumList_erase {F : Type} (K : FieldOps F) {alpha_T : Type} [DecidableEq alpha_T]
    {a : alpha_T} :
    forall {l : List alpha_T} (f : alpha_T -> F),
      Membership.mem l a ->
      sumList K l f = K.add (f a) (sumList K (l.erase a) f)
  | [], _, h => False.elim (List.not_mem_nil h)
  | x :: xs, f, h => by
      by_cases hxa : x = a
      . subst hxa; simp only [List.erase, beq_self_eq_true, sumList_cons]
      . have hbeq : (x == a) = false := beq_false_of_ne hxa
        have her : (x :: xs).erase a = x :: xs.erase a := by
          dsimp only [List.erase]; simp only [hbeq]
        have ha_xs : Membership.mem xs a := by
          rcases List.mem_cons.mp h with rfl | h'
          . exact False.elim (hxa rfl)
          . exact h'
        rw [her, sumList_cons, sumList_cons, sumList_erase K f ha_xs,
          <- K.add_assoc, K.add_comm (f x) (f a), K.add_assoc]

/-- Two duplicate-free lists with identical membership have the same `sumList`. -/
theorem sumList_eq_of_nodup_equiv {F : Type} (K : FieldOps F) {alpha_T : Type} [DecidableEq alpha_T] :
    forall {l1 l2 : List alpha_T} (f : alpha_T -> F),
      l1.Nodup -> l2.Nodup ->
      (forall x, Membership.mem l1 x <-> Membership.mem l2 x) ->
      sumList K l1 f = sumList K l2 f
  | [], l2, _, _, _, heq => by
      cases l2 with
      | nil => rfl
      | cons y _ => exact False.elim (List.not_mem_nil ((heq y).mpr List.mem_cons_self))
  | x :: xs, l2, f, hnd1, hnd2, heq => by
      rw [List.nodup_cons] at hnd1
      have hx2 : Membership.mem l2 x := (heq x).mp List.mem_cons_self
      rw [sumList_cons, sumList_erase K f hx2]
      apply congrArg (K.add (f x))
      apply sumList_eq_of_nodup_equiv K f hnd1.2 (nodup_erase hnd2)
      intro y
      constructor
      . intro hy
        have hyx : Ne y x := fun h => by rw [h] at hy; exact hnd1.1 hy
        exact (List.mem_erase_of_ne hyx).mpr ((heq y).mp (List.mem_cons_of_mem _ hy))
      . intro hy
        have hyx : Ne y x := fun h => by rw [h] at hy; exact not_mem_erase_self hnd2 hy
        have hy2 := List.mem_of_mem_erase hy
        rcases List.mem_cons.mp ((heq y).mpr hy2) with rfl | hy'
        . exact False.elim (hyx rfl)
        . exact hy'

/-- `sumFin` agrees on pointwise-equal functions. -/
theorem sumFin_congr {F : Type} (K : FieldOps F) {n : Nat} {f g : Fin n -> F}
    (h : forall i, f i = g i) : sumFin K n f = sumFin K n g :=
  sumList_congr K (fun i _ => h i)

/-- `sumFin` over `Fin 0` is `0`. -/
@[simp] theorem sumFin_zero {F : Type} (K : FieldOps F) (f : Fin 0 -> F) :
    sumFin K 0 f = K.zero := rfl

/-- `sumFin` over `Fin (n + 1)` peels off index `0`. -/
theorem sumFin_succ {F : Type} (K : FieldOps F) (n : Nat) (f : Fin (n + 1) -> F) :
    sumFin K (n + 1) f = K.add (f (Fin.mk 0 (Nat.succ_pos n))) (sumFin K n (fun i => f i.succ)) := by
  dsimp only [sumFin]
  rw [List.finRange_succ, sumList_cons, sumList_map]
  rfl

/-- `sumFin` distributes over addition. -/
theorem sumFin_add {F : Type} (K : FieldOps F) (n : Nat) (f g : Fin n -> F) :
    sumFin K n (fun i => K.add (f i) (g i)) = K.add (sumFin K n f) (sumFin K n g) :=
  sumList_add K (List.finRange n) f g

/-- Left scaling distributes over `sumFin`. -/
theorem sumFin_mul_left {F : Type} (K : FieldOps F) (n : Nat) (c : F) (f : Fin n -> F) :
    K.mul c (sumFin K n f) = sumFin K n (fun i => K.mul c (f i)) :=
  sumList_mul_left K c (List.finRange n) f

/-- Right scaling distributes over `sumFin`. -/
theorem sumFin_mul_right {F : Type} (K : FieldOps F) (n : Nat) (f : Fin n -> F) (c : F) :
    K.mul (sumFin K n f) c = sumFin K n (fun i => K.mul (f i) c) :=
  sumList_mul_right K (List.finRange n) f c

/-- Double `sumFin` commutes. -/
theorem sumFin_swap {F : Type} (K : FieldOps F) (m n : Nat) (f : Fin m -> Fin n -> F) :
    sumFin K m (fun i => sumFin K n (fun j => f i j)) =
      sumFin K n (fun j => sumFin K m (fun i => f i j)) :=
  sumList_swap K (List.finRange m) (List.finRange n) f

/-- `sumFin` vanishes when every summand is `0`. -/
theorem sumFin_eq_zero {F : Type} (K : FieldOps F) (n : Nat) (f : Fin n -> F)
    (hf : forall i, f i = K.zero) : sumFin K n f = K.zero :=
  sumList_eq_zero K (List.finRange n) f (fun i _ => hf i)

/-- `sumFin` of a single nonzero term at `i0` equals `f i0`. -/
theorem sumFin_single {F : Type} (K : FieldOps F) {n : Nat} (i0 : Fin n) (f : Fin n -> F)
    (hf : forall j, Ne j i0 -> f j = K.zero) : sumFin K n f = f i0 := by
  dsimp only [sumFin]
  rw [sumList_erase K f (List.mem_finRange i0)]
  have hz : sumList K ((List.finRange n).erase i0) f = K.zero := by
    apply sumList_eq_zero K
    intro j hj
    have hne : Ne j i0 := fun h => by rw [h] at hj; exact not_mem_erase_self (List.nodup_finRange n) hj
    exact hf j hne
  rw [hz, K.add_zero]

/-- Reindexing `sumFin` along a bijection `e : Fin m -> Fin n` with inverse `einv`. -/
theorem sumFin_bij {F : Type} (K : FieldOps F) {m n : Nat}
    (e : Fin m -> Fin n) (einv : Fin n -> Fin m)
    (hleft : forall i, einv (e i) = i) (hright : forall j, e (einv j) = j)
    (f : Fin n -> F) : sumFin K m (fun i => f (e i)) = sumFin K n f := by
  dsimp only [sumFin]
  rw [<- sumList_map K (List.finRange m) e f]
  apply sumList_eq_of_nodup_equiv K f
  . exact nodup_map_of_inj
      (fun a b h => by have h1 := congrArg einv h; rw [hleft, hleft] at h1; exact h1)
      (List.nodup_finRange m)
  . exact List.nodup_finRange n
  . intro y
    constructor
    . intro _; exact List.mem_finRange y
    . intro _; exact List.mem_map.mpr (Exists.intro (einv y) (And.intro (List.mem_finRange _) (hright y)))

/-- Splitting `sumFin K (m + n)` into its first `m` and last `n` summands. -/
theorem sumFin_add_split {F : Type} (K : FieldOps F) (m n : Nat) (f : Fin (m + n) -> F) :
    sumFin K (m + n) f =
      K.add (sumFin K m (fun r => f (Fin.mk r.val (by omega))))
            (sumFin K n (fun r => f (Fin.mk (m + r.val) (by omega)))) := by
  dsimp only [sumFin]
  let L1 : List (Fin (m + n)) := (List.finRange m).map (fun r : Fin m => Fin.mk r.val (by omega))
  let L2 : List (Fin (m + n)) := (List.finRange n).map (fun r : Fin n => Fin.mk (m + r.val) (by omega))
  have hnd1 : L1.Nodup :=
    nodup_map_of_inj (f := fun r : Fin m => (Fin.mk r.val (by omega) : Fin (m + n)))
      (fun a b h => Fin.ext (congrArg (fun x : Fin (m + n) => x.val) h)) (List.nodup_finRange m)
  have hnd2 : L2.Nodup :=
    nodup_map_of_inj (f := fun r : Fin n => (Fin.mk (m + r.val) (by omega) : Fin (m + n)))
      (fun a b h => Fin.ext (by have hv := congrArg (fun x : Fin (m + n) => x.val) h; dsimp only at hv; omega))
      (List.nodup_finRange n)
  have hnd12 : (L1 ++ L2).Nodup := by
    apply List.nodup_append.mpr
    refine And.intro hnd1 (And.intro hnd2 ?_)
    intro x hx y hy heq
    let (Exists.intro a (And.intro _ ha)) := List.mem_map.mp hx
    let (Exists.intro b (And.intro _ hb)) := List.mem_map.mp hy
    subst ha; subst hb
    have hv := congrArg Fin.val heq; dsimp only at hv; omega
  have hEq : sumList K (List.finRange (m + n)) f = sumList K (L1 ++ L2) f := by
    apply sumList_eq_of_nodup_equiv K f (List.nodup_finRange (m + n)) hnd12
    intro x
    constructor
    . intro _
      apply List.mem_append.mpr
      by_cases hx : x.val < m
      . exact Or.inl (List.mem_map.mpr
          (Exists.intro (Fin.mk x.val hx) (And.intro (List.mem_finRange _) (Fin.ext rfl))))
      . exact Or.inr (List.mem_map.mpr
          (Exists.intro (Fin.mk (x.val - m) (by omega))
            (And.intro (List.mem_finRange _) (Fin.ext (by dsimp only; omega)))))
    . intro _; exact List.mem_finRange x
  rw [hEq, sumList_append, sumList_map, sumList_map]

/-- Pulling index `v` out of `sumFin` over `Fin (n + 1)` using `finSuccAbove v`. -/
theorem sumFin_succAbove {F : Type} (K : FieldOps F) {n : Nat} (v : Fin (n + 1))
    (f : Fin (n + 1) -> F) :
    sumFin K (n + 1) f = K.add (f v) (sumFin K n (fun i => f (finSuccAbove v i))) := by
  dsimp only [sumFin]
  rw [sumList_erase K f (List.mem_finRange v)]
  apply congrArg (K.add (f v))
  rw [<- sumList_map K (List.finRange n) (finSuccAbove v) f]
  apply sumList_eq_of_nodup_equiv K f (nodup_erase (List.nodup_finRange (n + 1)))
    (nodup_map_of_inj (fun _ _ h => finSuccAbove_inj v h) (List.nodup_finRange n))
  intro y
  constructor
  . intro hy
    have hne : Ne y v := fun h => by rw [h] at hy; exact not_mem_erase_self (List.nodup_finRange (n + 1)) hy
    by_cases hlt : y.val < v.val
    . refine List.mem_map.mpr (Exists.intro (Fin.mk y.val (by omega)) (And.intro (List.mem_finRange _) ?_))
      apply Fin.ext; dsimp only [finSuccAbove]; simp only [hlt, dite_true]
    . have hgt : v.val < y.val := by
        have hnv : Ne y.val v.val := fun h => hne (Fin.ext h)
        omega
      refine List.mem_map.mpr (Exists.intro (Fin.mk (y.val - 1) (by omega)) (And.intro (List.mem_finRange _) ?_))
      apply Fin.ext; dsimp only [finSuccAbove]
      have hnot : Not (y.val - 1 < v.val) := by omega
      simp only [hnot, dite_false]; omega
  . intro hy
    let (Exists.intro i (And.intro _ hi)) := List.mem_map.mp hy
    subst hi
    exact (List.mem_erase_of_ne (finSuccAbove_ne v i)).mpr (List.mem_finRange _)

/-- Double sum of a skew-symmetric matrix with zero diagonal vanishes in every characteristic. -/
theorem sumFin_skew_eq_zero {F : Type} (K : FieldOps F) :
    forall (m : Nat) (f : Fin m -> Fin m -> F),
      (forall i, f i i = K.zero) ->
      (forall i j, f i j = K.neg (f j i)) ->
      sumFin K m (fun i => sumFin K m (fun j => f i j)) = K.zero
  | 0, _, _, _ => rfl
  | m + 1, f, hdiag, hskew => by
      let z0 : Fin (m + 1) := Fin.mk 0 (Nat.succ_pos m)
      rw [sumFin_succ, sumFin_succ]
      have hbody : sumFin K m (fun i => sumFin K (m + 1) (fun j => f i.succ j)) =
          K.add (sumFin K m (fun i => f i.succ z0))
            (sumFin K m (fun i => sumFin K m (fun j => f i.succ j.succ))) := by
        rw [<- sumFin_add]
        exact sumFin_congr K (fun i => sumFin_succ K m (fun j => f i.succ j))
      rw [hbody, hdiag z0, K.zero_add]
      have hih := sumFin_skew_eq_zero K m (fun i j => f i.succ j.succ)
        (fun i => hdiag i.succ) (fun i j => hskew i.succ j.succ)
      rw [hih, K.add_zero, <- sumFin_add]
      exact sumFin_eq_zero K m _ (fun i => by rw [hskew z0 i.succ, K.neg_add])

/-- Product over `Fin k` in field `K`. -/
def prodFin {F : Type} (K : FieldOps F) (k : Nat) (f : Fin k -> F) : F :=
  (List.finRange k).foldr (fun i acc => K.mul (f i) acc) K.one

/-- `prodFin` over `Fin 0` is `1`. -/
@[simp] theorem prodFin_zero {F : Type} (K : FieldOps F) (f : Fin 0 -> F) :
    prodFin K 0 f = K.one := rfl

/-- `prodFin` over `Fin (k + 1)` peels off index `0`. -/
theorem prodFin_succ {F : Type} (K : FieldOps F) (k : Nat) (f : Fin (k + 1) -> F) :
    prodFin K (k + 1) f =
      K.mul (f (Fin.mk 0 (Nat.succ_pos k))) (prodFin K k (fun i => f i.succ)) := by
  dsimp only [prodFin]
  rw [List.finRange_succ, List.foldr_cons, List.foldr_map]
  rfl

/-! ## Section 2: Matrix Algebra, Invertibility, Congruence, and Inline Lemma 2.3 -/

/-- Matrix multiplication `A * B`. -/
def matMul {F : Type} (K : FieldOps F) {m n p : Nat} (A : Mat F m n) (B : Mat F n p) :
    Mat F m p :=
  fun i l => sumFin K n (fun j => K.mul (A i j) (B j l))

/-- Identity matrix `I_n`. -/
def matId {F : Type} (K : FieldOps F) (n : Nat) : Mat F n n :=
  fun i j => if i = j then K.one else K.zero

/-- Zero matrix `0_{m x n}`. -/
def matZero {F : Type} (K : FieldOps F) (m n : Nat) : Mat F m n :=
  fun _ _ => K.zero

/-- Scalar multiple `c * A`. -/
def matScale {F : Type} (K : FieldOps F) {m n : Nat} (c : F) (A : Mat F m n) : Mat F m n :=
  fun i j => K.mul c (A i j)

/-- Diagonal matrix `diag(d)`. -/
def matDiag {F : Type} (K : FieldOps F) {n : Nat} (d : Fin n -> F) : Mat F n n :=
  fun i j => if i = j then d i else K.zero

/-- Block diagonal matrix `diag(A, B)` of size `(m + n) x (m + n)`. -/
def matBlockDiag {F : Type} (K : FieldOps F) {m n : Nat} (A : Mat F m m) (B : Mat F n n) :
    Mat F (m + n) (m + n) :=
  fun i j =>
    if hi : i.val < m then
      if hj : j.val < m then A (Fin.mk i.val hi) (Fin.mk j.val hj) else K.zero
    else
      if hj : j.val < m then K.zero
      else B (Fin.mk (i.val - m) (by omega)) (Fin.mk (j.val - m) (by omega))

/-- Matrix-vector product `A * v`. -/
def matVecMul {F : Type} (K : FieldOps F) {m n : Nat} (A : Mat F m n) (v : Fin n -> F) :
    Fin m -> F :=
  fun i => sumFin K n (fun j => K.mul (A i j) (v j))

/-- Bilinear form `u^t B v`. -/
def quadForm {F : Type} (K : FieldOps F) {k : Nat} (B : Mat F k k) (u v : Fin k -> F) : F :=
  sumFin K k (fun i => sumFin K k (fun j => K.mul (u i) (K.mul (B i j) (v j))))

/-- Standard basis vector `e_j : Fin k -> F`. -/
def stdBasisVec {F : Type} (K : FieldOps F) (k : Nat) (j : Fin k) : Fin k -> F :=
  fun i => if i = j then K.one else K.zero

/-- Associativity of matrix multiplication. -/
theorem matMul_assoc {F : Type} (K : FieldOps F) {m n p q : Nat}
    (A : Mat F m n) (B : Mat F n p) (C : Mat F p q) :
    matMul K (matMul K A B) C = matMul K A (matMul K B C) := by
  funext i l
  dsimp only [matMul]
  have h1 : sumFin K p (fun s => K.mul (sumFin K n (fun r => K.mul (A i r) (B r s))) (C s l)) =
      sumFin K p (fun s => sumFin K n (fun r => K.mul (A i r) (K.mul (B r s) (C s l)))) := by
    apply sumFin_congr K; intro s; rw [sumFin_mul_right]
    exact sumFin_congr K (fun r => K.mul_assoc (A i r) (B r s) (C s l))
  rw [h1, sumFin_swap]
  exact sumFin_congr K (fun r => (sumFin_mul_left K p (A i r) (fun s => K.mul (B r s) (C s l))).symm)

/-- Left identity for matrix multiplication. -/
theorem matId_mul {F : Type} (K : FieldOps F) {m n : Nat} (A : Mat F m n) :
    matMul K (matId K m) A = A := by
  funext i j; dsimp only [matMul, matId]
  rw [sumFin_single K i]
  . simp only [ite_true, K.one_mul]
  . intro r hr; have hne : Ne i r := Ne.symm hr; simp only [hne, ite_false, K.zero_mul]

/-- Right identity for matrix multiplication. -/
theorem matMul_id {F : Type} (K : FieldOps F) {m n : Nat} (A : Mat F m n) :
    matMul K A (matId K n) = A := by
  funext i j; dsimp only [matMul, matId]
  rw [sumFin_single K j]
  . simp only [ite_true, K.mul_one]
  . intro r hr; simp only [hr, ite_false, K.mul_zero]

/-- Double transpose is the identity. -/
theorem matTranspose_transpose {F : Type} {m n : Nat} (A : Mat F m n) :
    matTranspose (matTranspose A) = A := rfl

/-- Transpose of a matrix product reverses order: `(A * B)^t = B^t * A^t`. -/
theorem matTranspose_mul {F : Type} (K : FieldOps F) {m n p : Nat}
    (A : Mat F m n) (B : Mat F n p) :
    matTranspose (matMul K A B) = matMul K (matTranspose B) (matTranspose A) := by
  funext i j; dsimp only [matTranspose, matMul]
  exact sumFin_congr K (fun r => K.mul_comm (A j r) (B r i))

/-- Transpose of the identity matrix is itself. -/
theorem matTranspose_id {F : Type} (K : FieldOps F) (n : Nat) :
    matTranspose (matId K n) = matId K n := by
  funext i j; dsimp only [matTranspose, matId]
  by_cases h : i = j
  . subst h; simp only [ite_true]
  . have h' : Ne j i := Ne.symm h; simp only [h, h', ite_false]

/-- Transpose commutes with scalar multiplication. -/
theorem matTranspose_scale {F : Type} (K : FieldOps F) {m n : Nat} (c : F) (A : Mat F m n) :
    matTranspose (matScale K c A) = matScale K c (matTranspose A) := rfl

/-- Left scalar pull-out for matrix multiplication. -/
theorem matMul_scale_left {F : Type} (K : FieldOps F) {m n p : Nat}
    (c : F) (A : Mat F m n) (B : Mat F n p) :
    matMul K (matScale K c A) B = matScale K c (matMul K A B) := by
  funext i l; dsimp only [matMul, matScale]
  rw [sumFin_mul_left]
  exact sumFin_congr K (fun r => K.mul_assoc c (A i r) (B r l))

/-- Right scalar pull-out for matrix multiplication. -/
theorem matMul_scale_right {F : Type} (K : FieldOps F) {m n p : Nat}
    (c : F) (A : Mat F m n) (B : Mat F n p) :
    matMul K A (matScale K c B) = matScale K c (matMul K A B) := by
  funext i l; dsimp only [matMul, matScale]
  rw [sumFin_mul_left]
  exact sumFin_congr K (fun r => by rw [<- K.mul_assoc, K.mul_comm (A i r) c, K.mul_assoc])

/-- `(U^t * B * U) r s = quadForm K B (colVec U r) (colVec U s)`. -/
theorem congr_entry_eq_quadForm {F : Type} (K : FieldOps F) {k n : Nat}
    (B : Mat F k k) (U : Mat F k n) (r s : Fin n) :
    matMul K (matTranspose U) (matMul K B U) r s = quadForm K B (colVec U r) (colVec U s) := by
  dsimp only [matMul, matTranspose, quadForm, colVec]
  exact sumFin_congr K (fun i => sumFin_mul_left K k (U i r) (fun j => K.mul (B i j) (U j s)))

/-- `U^t * B * U` is symmetric whenever `B` is symmetric. -/
theorem isSymmetric_congr {F : Type} (K : FieldOps F) {k n : Nat}
    {B : Mat F k k} (hsym : IsSymmetric B) (U : Mat F k n) :
    IsSymmetric (matMul K (matTranspose U) (matMul K B U)) := by
  intro r s
  have hsymB : matTranspose B = B := by funext i j; exact hsym j i
  have ht := matTranspose_mul K (matTranspose U) (matMul K B U)
  rw [matTranspose_mul K B U, hsymB, matTranspose_transpose, matMul_assoc] at ht
  exact congrFun (congrFun ht s) r

/-- Identity matrix is symmetric. -/
theorem isSymmetric_id {F : Type} (K : FieldOps F) (n : Nat) : IsSymmetric (matId K n) := by
  intro i j; exact congrFun (congrFun (matTranspose_id K n) j) i

/-- Diagonal matrix is symmetric. -/
theorem isSymmetric_diag {F : Type} (K : FieldOps F) {n : Nat} (d : Fin n -> F) :
    IsSymmetric (matDiag K d) := by
  intro i j; dsimp only [matDiag]
  by_cases h : i = j
  . subst h; simp only [ite_true]
  . have h' : Ne j i := Ne.symm h; simp only [h, h', ite_false]

/-- Scalar multiple of a symmetric matrix is symmetric. -/
theorem isSymmetric_scale {F : Type} (K : FieldOps F) {n : Nat} (c : F) {A : Mat F n n}
    (hsym : IsSymmetric A) : IsSymmetric (matScale K c A) := by
  intro i j; dsimp only [matScale]; rw [hsym i j]

/-- Block diagonal of symmetric matrices is symmetric. -/
theorem isSymmetric_blockDiag {F : Type} (K : FieldOps F) {m n : Nat}
    {A : Mat F m m} {B : Mat F n n} (hA : IsSymmetric A) (hB : IsSymmetric B) :
    IsSymmetric (matBlockDiag K A B) := by
  intro i j; dsimp only [matBlockDiag]
  by_cases hi : i.val < m <;> by_cases hj : j.val < m <;> simp only [hi, hj, dite_true, dite_false]
  . exact hA _ _
  . exact hB _ _

/-- Product of block-diagonal matrices is block-diagonal. -/
theorem matMul_blockDiag {F : Type} (K : FieldOps F) {m n : Nat}
    (X1 Y1 : Mat F m m) (X2 Y2 : Mat F n n) :
    matMul K (matBlockDiag K X1 X2) (matBlockDiag K Y1 Y2) =
      matBlockDiag K (matMul K X1 Y1) (matMul K X2 Y2) := by
  funext i l; dsimp only [matMul, matBlockDiag]
  rw [sumFin_add_split]
  by_cases hi : i.val < m <;> by_cases hl : l.val < m <;> simp only [hi, hl, dite_true, dite_false]
  . have hz : sumFin K n (fun r => K.mul
        (if h : m + r.val < m then X1 (Fin.mk i.val hi) (Fin.mk (m + r.val) h) else K.zero)
        (if h : m + r.val < m then Y1 (Fin.mk (m + r.val) h) (Fin.mk l.val hl) else K.zero)) = K.zero :=
      sumFin_eq_zero K n _ (fun r => by
        have h : Not (m + r.val < m) := by omega
        simp only [h, dite_false, K.zero_mul])
    rw [hz, K.add_zero]
    exact sumFin_congr K (fun r => by simp only [r.isLt, dite_true])
  . have hz1 : sumFin K m (fun r => K.mul
        (if h : r.val < m then X1 (Fin.mk i.val hi) (Fin.mk r.val h) else K.zero)
        (if _ : r.val < m then K.zero
          else Y2 (Fin.mk (r.val - m) (by omega)) (Fin.mk (l.val - m) (by omega)))) = K.zero :=
      sumFin_eq_zero K m _ (fun r => by simp only [r.isLt, dite_true, K.mul_zero])
    have hz2 : sumFin K n (fun r => K.mul
        (if h : m + r.val < m then X1 (Fin.mk i.val hi) (Fin.mk (m + r.val) h) else K.zero)
        (if _ : m + r.val < m then K.zero
          else Y2 (Fin.mk (m + r.val - m) (by omega)) (Fin.mk (l.val - m) (by omega)))) = K.zero :=
      sumFin_eq_zero K n _ (fun r => by
        have h : Not (m + r.val < m) := by omega
        simp only [h, dite_false, K.zero_mul])
    rw [hz1, hz2, K.zero_add]
  . have hz1 : sumFin K m (fun r => K.mul
        (if _ : r.val < m then K.zero
          else X2 (Fin.mk (i.val - m) (by omega)) (Fin.mk (r.val - m) (by omega)))
        (if h : r.val < m then Y1 (Fin.mk r.val h) (Fin.mk l.val hl) else K.zero)) = K.zero :=
      sumFin_eq_zero K m _ (fun r => by simp only [r.isLt, dite_true, K.zero_mul])
    have hz2 : sumFin K n (fun r => K.mul
        (if _ : m + r.val < m then K.zero
          else X2 (Fin.mk (i.val - m) (by omega)) (Fin.mk (m + r.val - m) (by omega)))
        (if h : m + r.val < m then Y1 (Fin.mk (m + r.val) h) (Fin.mk l.val hl) else K.zero)) = K.zero :=
      sumFin_eq_zero K n _ (fun r => by
        have h : Not (m + r.val < m) := by omega
        simp only [h, dite_false, K.mul_zero])
    rw [hz1, hz2, K.zero_add]
  . have hz : sumFin K m (fun r => K.mul
        (if _ : r.val < m then K.zero
          else X2 (Fin.mk (i.val - m) (by omega)) (Fin.mk (r.val - m) (by omega)))
        (if _ : r.val < m then K.zero
          else Y2 (Fin.mk (r.val - m) (by omega)) (Fin.mk (l.val - m) (by omega)))) = K.zero :=
      sumFin_eq_zero K m _ (fun r => by simp only [r.isLt, dite_true, K.zero_mul])
    rw [hz, K.zero_add]
    apply sumFin_congr K; intro r
    have hnot : Not (m + r.val < m) := by omega
    simp only [hnot, dite_false]
    have hfin : (Fin.mk (m + r.val - m) (by omega) : Fin n) = r := Fin.ext (by dsimp only; omega)
    rw [hfin]

/-- Block diagonal of identity matrices is the identity matrix. -/
theorem matBlockDiag_id {F : Type} (K : FieldOps F) (m n : Nat) :
    matBlockDiag K (matId K m) (matId K n) = matId K (m + n) := by
  funext i j; dsimp only [matBlockDiag, matId]
  by_cases hi : i.val < m <;> by_cases hj : j.val < m <;> simp only [hi, hj, dite_true, dite_false]
  . by_cases heq : i = j
    . subst heq; simp only [ite_true]
    . have hne : Ne (Fin.mk i.val hi : Fin m) (Fin.mk j.val hj) :=
        fun h => heq (Fin.ext (congrArg (fun x : Fin m => x.val) h))
      simp only [heq, hne, ite_false]
  . have hne : Ne i j := fun h => hj (by rw [<- h]; exact hi)
    simp only [hne, ite_false]
  . have hne : Ne i j := fun h => hi (by rw [h]; exact hj)
    simp only [hne, ite_false]
  . by_cases heq : i = j
    . subst heq; simp only [ite_true]
    . have hne : Ne (Fin.mk (i.val - m) (by omega) : Fin n) (Fin.mk (j.val - m) (by omega)) :=
        fun h => heq (Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega))
      simp only [heq, hne, ite_false]

/-- Invertibility of a square matrix over `K`. -/
def IsInvertible {F : Type} (K : FieldOps F) {n : Nat} (A : Mat F n n) : Prop :=
  exists Ainv : Mat F n n, matMul K A Ainv = matId K n /\ matMul K Ainv A = matId K n

/-- Identity matrix is invertible. -/
theorem isInvertible_id {F : Type} (K : FieldOps F) (n : Nat) : IsInvertible K (matId K n) :=
  Exists.intro (matId K n) (And.intro (matId_mul K (matId K n)) (matId_mul K (matId K n)))

/-- Product of invertible matrices is invertible. -/
theorem isInvertible_mul {F : Type} (K : FieldOps F) {n : Nat} {A B : Mat F n n}
    (hA : IsInvertible K A) (hB : IsInvertible K B) : IsInvertible K (matMul K A B) := by
  let (Exists.intro Ainv (And.intro hAAinv hAinvA)) := hA
  let (Exists.intro Binv (And.intro hBBinv hBinvB)) := hB
  refine Exists.intro (matMul K Binv Ainv) (And.intro ?_ ?_)
  . rw [matMul_assoc, <- matMul_assoc K B Binv Ainv, hBBinv, matId_mul, hAAinv]
  . rw [matMul_assoc, <- matMul_assoc K Ainv A B, hAinvA, matId_mul, hBinvB]

/-- Transpose of an invertible matrix is invertible. -/
theorem isInvertible_transpose {F : Type} (K : FieldOps F) {n : Nat} {A : Mat F n n}
    (hA : IsInvertible K A) : IsInvertible K (matTranspose A) := by
  let (Exists.intro Ainv (And.intro h1 h2)) := hA
  refine Exists.intro (matTranspose Ainv) (And.intro ?_ ?_)
  . rw [<- matTranspose_mul, h2, matTranspose_id]
  . rw [<- matTranspose_mul, h1, matTranspose_id]

/-- Block diagonal of invertible matrices is invertible. -/
theorem isInvertible_blockDiag {F : Type} (K : FieldOps F) {m n : Nat}
    {A : Mat F m m} {B : Mat F n n} (hA : IsInvertible K A) (hB : IsInvertible K B) :
    IsInvertible K (matBlockDiag K A B) := by
  let (Exists.intro Ainv (And.intro hA1 hA2)) := hA
  let (Exists.intro Binv (And.intro hB1 hB2)) := hB
  refine Exists.intro (matBlockDiag K Ainv Binv) (And.intro ?_ ?_)
  . rw [matMul_blockDiag, hA1, hB1, matBlockDiag_id]
  . rw [matMul_blockDiag, hA2, hB2, matBlockDiag_id]

/-- Diagonal matrix with all nonzero diagonal entries is invertible. -/
theorem isInvertible_diag {F : Type} (K : FieldOps F) {n : Nat} {d : Fin n -> F}
    (hd : forall i, Ne (d i) K.zero) : IsInvertible K (matDiag K d) := by
  refine Exists.intro (matDiag K (fun i => K.inv (d i))) (And.intro ?_ ?_)
  . funext i j; dsimp only [matMul, matDiag, matId]
    rw [sumFin_single K i]
    . by_cases hij : i = j
      . subst hij; simp only [ite_true, K.mul_inv (d i) (hd i)]
      . simp only [ite_true, hij, ite_false, K.mul_zero]
    . intro r hr; have hne : Ne i r := Ne.symm hr; simp only [hne, ite_false, K.zero_mul]
  . funext i j; dsimp only [matMul, matDiag, matId]
    rw [sumFin_single K i]
    . by_cases hij : i = j
      . subst hij; simp only [ite_true, K.inv_mul (hd i)]
      . simp only [ite_true, hij, ite_false, K.mul_zero]
    . intro r hr; have hne : Ne i r := Ne.symm hr; simp only [hne, ite_false, K.zero_mul]

/-- Matrix-vector multiplication respects matrix products: `(A * B) v = A (B v)`. -/
theorem matVecMul_mul {F : Type} (K : FieldOps F) {m n p : Nat}
    (A : Mat F m n) (B : Mat F n p) (v : Fin p -> F) :
    matVecMul K (matMul K A B) v = matVecMul K A (matVecMul K B v) := by
  funext i; dsimp only [matVecMul, matMul]
  have h1 : sumFin K p (fun s => K.mul (sumFin K n (fun r => K.mul (A i r) (B r s))) (v s)) =
      sumFin K p (fun s => sumFin K n (fun r => K.mul (A i r) (K.mul (B r s) (v s)))) := by
    apply sumFin_congr K; intro s; rw [sumFin_mul_right]
    exact sumFin_congr K (fun r => K.mul_assoc (A i r) (B r s) (v s))
  rw [h1, sumFin_swap]
  exact sumFin_congr K (fun r => (sumFin_mul_left K p (A i r) (fun s => K.mul (B r s) (v s))).symm)

/-- `matVecMul K (matId K n) v = v`. -/
theorem matVecMul_id {F : Type} (K : FieldOps F) {n : Nat} (v : Fin n -> F) :
    matVecMul K (matId K n) v = v := by
  funext i; dsimp only [matVecMul, matId]
  rw [sumFin_single K i]
  . simp only [ite_true, K.one_mul]
  . intro r hr; have hne : Ne i r := Ne.symm hr; simp only [hne, ite_false, K.zero_mul]

/-- `matVecMul` is linear in vector scaling. -/
theorem matVecMul_scale {F : Type} (K : FieldOps F) {m n : Nat}
    (A : Mat F m n) (c : F) (v : Fin n -> F) :
    matVecMul K A (vecScale K c v) = vecScale K c (matVecMul K A v) := by
  funext i; dsimp only [matVecMul, vecScale]
  rw [sumFin_mul_left]
  exact sumFin_congr K (fun j => by rw [<- K.mul_assoc, K.mul_comm (A i j) c, K.mul_assoc])

/-- `matVecMul` is linear in vector addition. -/
theorem matVecMul_add {F : Type} (K : FieldOps F) {m n : Nat}
    (A : Mat F m n) (u v : Fin n -> F) :
    matVecMul K A (vecAdd K u v) = vecAdd K (matVecMul K A u) (matVecMul K A v) := by
  funext i; dsimp only [matVecMul, vecAdd]
  rw [<- sumFin_add]
  exact sumFin_congr K (fun j => K.left_distrib (A i j) (u j) (v j))

/-- `matVecMul` sends the zero vector to zero. -/
theorem matVecMul_zero {F : Type} (K : FieldOps F) {m n : Nat} (A : Mat F m n) :
    matVecMul K A (vecZero K n) = vecZero K m := by
  funext i; dsimp only [matVecMul, vecZero]
  exact sumFin_eq_zero K n _ (fun j => K.mul_zero (A i j))

/-- Invertible matrices act injectively on vectors. -/
theorem matVecMul_inj_of_isInvertible {F : Type} (K : FieldOps F) {n : Nat}
    {A : Mat F n n} (hA : IsInvertible K A) {u v : Fin n -> F}
    (h : matVecMul K A u = matVecMul K A v) : u = v := by
  let (Exists.intro Ainv (And.intro _ hAinvA)) := hA
  have h1 := congrArg (matVecMul K Ainv) h
  rw [<- matVecMul_mul, <- matVecMul_mul, hAinvA, matVecMul_id, matVecMul_id] at h1
  exact h1

/-- Invertible matrices map nonzero vectors to nonzero vectors. -/
theorem matVecMul_ne_zero_of_isInvertible {F : Type} (K : FieldOps F) {n : Nat}
    {A : Mat F n n} (hA : IsInvertible K A) {v : Fin n -> F} (hv : Ne v (vecZero K n)) :
    Ne (matVecMul K A v) (vecZero K n) := by
  intro hz; rw [<- matVecMul_zero K A] at hz
  exact hv (matVecMul_inj_of_isInvertible K hA hz)

/-- Matrix congruence: `B = C^t * A * C` for invertible `C`. -/
def IsCongruent {F : Type} (K : FieldOps F) {n : Nat} (A B : Mat F n n) : Prop :=
  exists C : Mat F n n, IsInvertible K C /\ B = matMul K (matTranspose C) (matMul K A C)

/-- Congruence is reflexive. -/
theorem isCongruent_refl {F : Type} (K : FieldOps F) {n : Nat} (A : Mat F n n) :
    IsCongruent K A A :=
  Exists.intro (matId K n) (And.intro (isInvertible_id K n) (by
    rw [matTranspose_id, matId_mul, matMul_id]))

/-- Congruence is symmetric. -/
theorem isCongruent_symm {F : Type} (K : FieldOps F) {n : Nat} {A B : Mat F n n}
    (h : IsCongruent K A B) : IsCongruent K B A := by
  let (Exists.intro C (And.intro hC hEq)) := h
  let (Exists.intro Cinv (And.intro hCCinv hCinvC)) := hC
  refine Exists.intro Cinv (And.intro (Exists.intro C (And.intro hCinvC hCCinv)) ?_)
  rw [hEq, matMul_assoc K (matTranspose C), <- matMul_assoc K (matTranspose Cinv) (matTranspose C),
    <- matTranspose_mul, hCCinv, matTranspose_id, matId_mul, matMul_assoc, hCCinv, matMul_id]

/-- Congruence is transitive. -/
theorem isCongruent_trans {F : Type} (K : FieldOps F) {n : Nat} {A B D : Mat F n n}
    (h1 : IsCongruent K A B) (h2 : IsCongruent K B D) : IsCongruent K A D := by
  let (Exists.intro C1 (And.intro hC1 hEq1)) := h1
  let (Exists.intro C2 (And.intro hC2 hEq2)) := h2
  refine Exists.intro (matMul K C1 C2) (And.intro (isInvertible_mul K hC1 hC2) ?_)
  rw [hEq2, hEq1, matTranspose_mul, matMul_assoc, matMul_assoc, matMul_assoc]

/-- Congruence preserves invertibility. -/
theorem isCongruent_isInvertible {F : Type} (K : FieldOps F) {n : Nat} {A B : Mat F n n}
    (h : IsCongruent K A B) (hA : IsInvertible K A) : IsInvertible K B := by
  let (Exists.intro C (And.intro hC hEq)) := h
  rw [hEq]; exact isInvertible_mul K (isInvertible_transpose K hC) (isInvertible_mul K hA hC)

/-- Congruence preserves symmetry. -/
theorem isCongruent_isSymmetric {F : Type} (K : FieldOps F) {n : Nat} {A B : Mat F n n}
    (h : IsCongruent K A B) (hA : IsSymmetric A) : IsSymmetric B := by
  let (Exists.intro C (And.intro _ hEq)) := h
  rw [hEq]; exact isSymmetric_congr K hA C

/-- Definition 3.10: Projective congruence `B = d * C^t * A * C` with `d /= 0` and invertible `C`. -/
def IsProjCongruent {F : Type} (K : FieldOps F) {n : Nat} (A B : Mat F n n) : Prop :=
  exists (d : F) (C : Mat F n n), Ne d K.zero /\ IsInvertible K C /\
    B = matScale K d (matMul K (matTranspose C) (matMul K A C))

/-- Congruence implies projective congruence. -/
theorem isProjCongruent_of_congruent {F : Type} (K : FieldOps F) {n : Nat} {A B : Mat F n n}
    (h : IsCongruent K A B) : IsProjCongruent K A B := by
  let (Exists.intro C (And.intro hC hEq)) := h
  refine Exists.intro K.one (Exists.intro C (And.intro (Ne.symm K.zero_ne_one) (And.intro hC ?_)))
  rw [hEq]; funext i j; dsimp only [matScale]; rw [K.one_mul]

/-- Projective congruence is transitive. -/
theorem isProjCongruent_trans {F : Type} (K : FieldOps F) {n : Nat} {A B D : Mat F n n}
    (h1 : IsProjCongruent K A B) (h2 : IsProjCongruent K B D) : IsProjCongruent K A D := by
  let (Exists.intro d1 (Exists.intro C1 (And.intro hd1 (And.intro hC1 hEq1)))) := h1
  let (Exists.intro d2 (Exists.intro C2 (And.intro hd2 (And.intro hC2 hEq2)))) := h2
  refine Exists.intro (K.mul d2 d1) (Exists.intro (matMul K C1 C2)
    (And.intro (K.mul_ne_zero hd2 hd1) (And.intro (isInvertible_mul K hC1 hC2) ?_)))
  rw [hEq2, hEq1, matMul_scale_left, matMul_scale_right, matTranspose_mul,
    matMul_assoc, matMul_assoc, matMul_assoc]
  funext i j; dsimp only [matScale]; rw [K.mul_assoc]

/-- Projective congruence is symmetric. -/
theorem isProjCongruent_symm {F : Type} (K : FieldOps F) {n : Nat} {A B : Mat F n n}
    (h : IsProjCongruent K A B) : IsProjCongruent K B A := by
  let (Exists.intro d (Exists.intro C (And.intro hd (And.intro hC hEq)))) := h
  let (Exists.intro Cinv (And.intro hCCinv hCinvC)) := hC
  refine Exists.intro (K.inv d) (Exists.intro Cinv
    (And.intro (field_inv_ne_zero K hd) (And.intro (Exists.intro C (And.intro hCinvC hCCinv)) ?_)))
  rw [hEq, matMul_scale_left, matMul_scale_right, matMul_assoc K (matTranspose C),
    <- matMul_assoc K (matTranspose Cinv) (matTranspose C), <- matTranspose_mul,
    hCCinv, matTranspose_id, matId_mul, matMul_assoc, hCCinv, matMul_id]
  funext i j; dsimp only [matScale]; rw [<- K.mul_assoc, K.inv_mul hd, K.one_mul]

/-- Extract explicit coordinate coefficients for membership in `InSpan`. -/
theorem inSpan_exists_coeffs {F : Type} (K : FieldOps F) {m : Nat} :
    forall (L : List (Fin m -> F)) (w : Fin m -> F),
      InSpan K L w ->
      exists c : Fin L.length -> F,
        forall i : Fin m, w i = sumFin K L.length (fun t => K.mul (c t) (L.get t i))
  | [], _, .nil => Exists.intro (fun t => Fin.elim0 t) (fun _ => rfl)
  | v :: vs, _, .cons _ _ a r hr => by
      let (Exists.intro c hc) := inSpan_exists_coeffs K vs r hr
      let c' : Fin (vs.length + 1) -> F := fun t =>
        match t with
        | Fin.mk 0 _ => a
        | Fin.mk (k + 1) hk => c (Fin.mk k (Nat.lt_of_succ_lt_succ hk))
      refine Exists.intro c' (fun i => ?_)
      dsimp only [vecAdd, vecScale]
      rw [hc i]
      exact (sumFin_succ K vs.length (fun t => K.mul (c' t) ((v :: vs).get t i))).symm

/-- Every vector in `Fin k -> F` lies in the span of the standard basis vectors. -/
theorem inSpan_stdBasis {F : Type} (K : FieldOps F) (k : Nat) (v : Fin k -> F) :
    InSpan K ((List.finRange k).map (stdBasisVec K k)) v := by
  have haux : forall (L : List (Fin k)), L.Nodup ->
      InSpan K (L.map (stdBasisVec K k)) (fun i => if Membership.mem L i then v i else K.zero) := by
    intro L
    induction L with
    | nil =>
        intro _
        have h : (fun i : Fin k => if Membership.mem ([] : List (Fin k)) i then v i else K.zero) =
            vecZero K k := by funext i; simp only [List.not_mem_nil, ite_false, vecZero]
        rw [h]; exact InSpan.nil
    | cons x xs ih =>
        intro hnd; rw [List.nodup_cons] at hnd
        have heq : (fun i => if Membership.mem (x :: xs) i then v i else K.zero) =
            vecAdd K (vecScale K (v x) (stdBasisVec K k x))
              (fun i => if Membership.mem xs i then v i else K.zero) := by
          funext i; dsimp only [vecAdd, vecScale, stdBasisVec]
          by_cases hix : i = x
          . subst hix; simp only [List.mem_cons_self, ite_true, hnd.1, ite_false, K.mul_one, K.add_zero]
          . simp only [List.mem_cons, hix, false_or, ite_false, K.mul_zero, K.zero_add]
        rw [List.map_cons, heq]
        exact InSpan.cons _ _ (v x) _ (ih hnd.2)
  have hall : (fun i => if Membership.mem (List.finRange k) i then v i else K.zero) = v := by
    funext i; simp only [List.mem_finRange, ite_true]
  rw [<- hall]
  exact haux (List.finRange k) (List.nodup_finRange k)

/-- Linear combination of vectors from `L` lies in `InSpan K L`. -/
theorem sumFin_inSpan {F : Type} (K : FieldOps F) {m : Nat} :
    forall (L : List (Fin m -> F)) (c : Fin L.length -> F),
      InSpan K L (fun i => sumFin K L.length (fun t => K.mul (c t) (L.get t i)))
  | [], _ => InSpan.nil
  | v :: vs, c => by
      have heq : (fun i => sumFin K (v :: vs).length (fun t => K.mul (c t) ((v :: vs).get t i))) =
          vecAdd K (vecScale K (c (Fin.mk 0 (Nat.succ_pos _))) v)
            (fun i => sumFin K vs.length (fun t => K.mul (c t.succ) (vs.get t i))) := by
        funext i; dsimp only [vecAdd, vecScale]
        exact sumFin_succ K vs.length (fun t => K.mul (c t) ((v :: vs).get t i))
      rw [heq]
      exact InSpan.cons v vs _ _ (sumFin_inSpan K vs (fun t => c t.succ))

/-- Linear independence forces all coefficients of a vanishing linear combination to be zero. -/
theorem linIndep_coeffs_zero {F : Type} (K : FieldOps F) {m : Nat} :
    forall (L : List (Fin m -> F)),
      LinIndep K L ->
      forall (c : Fin L.length -> F),
        (forall i : Fin m, sumFin K L.length (fun t => K.mul (c t) (L.get t i)) = K.zero) ->
        forall t : Fin L.length, c t = K.zero
  | [], _, _, _, t => Fin.elim0 t
  | v :: vs, .cons _ _ hnot hli, c, hsum, t => by
      let c0 := c (Fin.mk 0 (Nat.succ_pos _))
      have hc0 : c0 = K.zero := by
        by_cases h0 : c0 = K.zero
        . exact h0
        . exfalso; apply hnot
          have hv : v = fun i => sumFin K vs.length
              (fun t => K.mul (K.mul (K.neg (K.inv c0)) (c t.succ)) (vs.get t i)) := by
            funext i
            have hstep := sumFin_succ K vs.length (fun t => K.mul (c t) ((v :: vs).get t i))
            have hi' : K.add (K.mul (c (Fin.mk 0 (Nat.succ_pos _))) ((v :: vs).get (Fin.mk 0 (Nat.succ_pos _)) i))
                (sumFin K vs.length (fun t => K.mul (c t.succ) (vs.get t i))) = K.zero :=
              hstep.symm.trans (hsum i)
            dsimp only [List.get] at hi'
            have hneg : K.mul c0 (v i) =
                K.neg (sumFin K vs.length (fun t => K.mul (c t.succ) (vs.get t i))) := by
              apply field_add_right_cancel K
                (c := sumFin K vs.length (fun t => K.mul (c t.succ) (vs.get t i)))
              rw [K.neg_add]; exact hi'
            have hmul := congrArg (K.mul (K.inv c0)) hneg
            rw [<- K.mul_assoc, K.inv_mul h0, K.one_mul, K.mul_neg, <- K.neg_mul,
              sumFin_mul_left] at hmul
            rw [hmul]
            exact sumFin_congr K (fun t => (K.mul_assoc _ _ _).symm)
          rw [hv]; exact sumFin_inSpan K vs _
      have hrest : forall i : Fin m, sumFin K vs.length (fun t => K.mul (c t.succ) (vs.get t i)) = K.zero := by
        intro i
        have hstep := sumFin_succ K vs.length (fun t => K.mul (c t) ((v :: vs).get t i))
        have hi' : K.add (K.mul c0 (v i))
            (sumFin K vs.length (fun t => K.mul (c t.succ) (vs.get t i))) = K.zero :=
          hstep.symm.trans (hsum i)
        rw [hc0, K.zero_mul, K.zero_add] at hi'; exact hi'
      have ih := linIndep_coeffs_zero K vs hli (fun t => c t.succ) hrest
      cases t with
      | mk tv htv =>
          cases tv with
          | zero => exact hc0
          | succ k => exact ih (Fin.mk k (Nat.lt_of_succ_lt_succ htv))

/-- A `Nodup` list of `Fin k` of length `k` contains every element of `Fin k`. -/
theorem mem_of_nodup_length_eq {k : Nat} {L : List (Fin k)} (hnd : L.Nodup) (hlen : L.length = k)
    (j : Fin k) : Membership.mem L j := by
  by_cases hmem : Membership.mem L j
  . exact hmem
  . exfalso
    have hnd2 : (j :: L).Nodup := List.nodup_cons.mpr (And.intro hmem hnd)
    have hle := length_le_of_nodup_subset hnd2 (fun x _ => List.mem_finRange x)
    rw [List.length_cons, List.length_finRange, hlen] at hle; omega

/-- Helper: reindexing `sumFin` along a list `map` length equality. -/
theorem sumFin_map_len {F : Type} (K : FieldOps F) {alpha_T beta_T : Type}
    (L : List alpha_T) (g : alpha_T -> beta_T) (f : Fin L.length -> beta_T -> F) :
    sumFin K (L.map g).length (fun t => f (Fin.mk t.val (by simpa using t.isLt)) ((L.map g).get t)) =
      sumFin K L.length (fun t => f t (g (L.get t))) := by
  have hml : (L.map g).length = L.length := by simp only [List.length_map]
  have hbij := sumFin_bij K
    (fun t : Fin (L.map g).length => Fin.mk t.val (Nat.lt_of_lt_of_eq t.isLt hml))
    (fun t : Fin L.length => Fin.mk t.val (Nat.lt_of_lt_of_eq t.isLt hml.symm))
    (fun _ => Fin.ext rfl) (fun _ => Fin.ext rfl)
    (fun t : Fin L.length => f t (g (L.get t)))
  rw [<- hbij]
  exact sumFin_congr K (fun t => by simp only [List.get_eq_getElem, List.getElem_map])

/-- Any square matrix of full column rank `matRank K B = k` is invertible. -/
theorem isInvertible_of_matRank_eq {F : Type} (K : FieldOps F) {k : Nat} {B : Mat F k k}
    (hrk : matRank K B = k) : IsInvertible K B := by
  let cb := colBasis K B
  have hspec := colBasis_spec K B
  have hlen : cb.length = k := hrk
  have hmem_all : forall j : Fin k, Membership.mem cb j :=
    mem_of_nodup_length_eq hspec.1 hlen
  have hidx_exists : forall j : Fin k, exists t : Fin cb.length, cb.get t = j := by
    intro j
    let (Exists.intro idx (Exists.intro hlt hget)) := List.mem_iff_getElem.mp (hmem_all j)
    exact Exists.intro (Fin.mk idx hlt) hget
  let einv : Fin k -> Fin cb.length := fun j => Classical.choose (hidx_exists j)
  have heinv_spec : forall j : Fin k, cb.get (einv j) = j := fun j => Classical.choose_spec (hidx_exists j)
  have hleft : forall t : Fin cb.length, einv (cb.get t) = t :=
    fun t => nodup_get_inj hspec.1 (heinv_spec (cb.get t))
  have hker : forall v : Fin k -> F, matVecMul K B v = vecZero K k -> v = vecZero K k := by
    intro v hv
    have hlin := linIndep_coeffs_zero K (cb.map (colVec B)) hspec.2.1
      (fun t => v (cb.get (Fin.mk t.val (by simpa using t.isLt))))
      (fun i => by
        rw [sumFin_map_len K cb (colVec B) (fun t u => K.mul (v (cb.get t)) (u i))]
        have hi := congrFun hv i
        dsimp only [matVecMul, vecZero] at hi
        rw [<- hi]
        have hre := sumFin_bij K (fun t => cb.get t) einv hleft heinv_spec (fun j => K.mul (B i j) (v j))
        rw [<- hre]
        exact sumFin_congr K (fun t => K.mul_comm _ _))
    funext j
    have h0 := hlin (Fin.mk (einv j).val (by simp))
    dsimp only at h0
    have heq : (Fin.mk (einv j).val (by simp) : Fin cb.length) = einv j := Fin.ext rfl
    rw [heq, heinv_spec j] at h0; exact h0
  have hspan_all : forall w : Fin k -> F, InSpan K (cb.map (colVec B)) w := by
    intro w
    by_cases hw : InSpan K (cb.map (colVec B)) w
    . exact hw
    . exfalso
      have hli : LinIndep K (w :: cb.map (colVec B)) := LinIndep.cons w _ hw hspec.2.1
      have hle := steinitz_le K (w :: cb.map (colVec B)) ((List.finRange k).map (stdBasisVec K k))
        hli (fun u _ => inSpan_stdBasis K k u)
      simp only [List.length_cons, List.length_map, hlen, List.length_finRange] at hle; omega
  have hcol_inv : forall j : Fin k, exists col_j : Fin k -> F, matVecMul K B col_j = stdBasisVec K k j := by
    intro j
    let (Exists.intro c hc) := inSpan_exists_coeffs K (cb.map (colVec B)) (stdBasisVec K k j)
      (hspan_all (stdBasisVec K k j))
    refine Exists.intro (fun r => c (Fin.mk (einv r).val (by simp))) ?_
    funext i; rw [hc i]; dsimp only [matVecMul]
    have hbij1 := sumFin_map_len K cb (colVec B)
      (fun t u => K.mul (c (Fin.mk t.val (by simp))) (u i))
    have hmatch : sumFin K (cb.map (colVec B)).length
        (fun t => K.mul (c t) ((cb.map (colVec B)).get t i)) =
        sumFin K cb.length (fun t => K.mul (c (Fin.mk t.val (by simp))) (colVec B (cb.get t) i)) :=
      hbij1
    rw [hmatch]
    have hbij2 := sumFin_bij K (fun t => cb.get t) einv hleft heinv_spec
      (fun r => K.mul (B i r) (c (Fin.mk (einv r).val (by simp))))
    rw [<- hbij2]
    exact sumFin_congr K (fun t => by simp only [colVec, hleft t, K.mul_comm])
  let Binv : Mat F k k := fun i j => Classical.choose (hcol_inv j) i
  have hBBinv : matMul K B Binv = matId K k := by
    funext i j; exact congrFun (Classical.choose_spec (hcol_inv j)) i
  have hBinvB : matMul K Binv B = matId K k := by
    funext i j
    have hcol : matVecMul K B (vecSub K (colVec (matMul K Binv B) j) (stdBasisVec K k j)) = vecZero K k := by
      funext r
      have h1 : matVecMul K B (colVec (matMul K Binv B) j) r = B r j := by
        have hmul := congrFun (congrFun (matMul_assoc K B Binv B) r) j
        rw [hBBinv, matId_mul] at hmul; exact hmul.symm
      have h2 : matVecMul K B (stdBasisVec K k j) r = B r j := by
        dsimp only [matVecMul, stdBasisVec]
        rw [sumFin_single K j]
        . simp only [ite_true, K.mul_one]
        . intro s hs; simp only [hs, ite_false, K.mul_zero]
      have hsub : matVecMul K B (vecSub K (colVec (matMul K Binv B) j) (stdBasisVec K k j)) r =
          K.sub (matVecMul K B (colVec (matMul K Binv B) j) r) (matVecMul K B (stdBasisVec K k j) r) := by
        dsimp only [matVecMul, vecSub, FieldOps.sub, sumFin]
        rw [sumList_neg, <- sumList_add]
        exact sumList_congr K (fun s _ => by rw [K.left_distrib, K.mul_neg])
      rw [hsub, h1, h2, K.sub_self]; rfl
    have hzero := congrFun (hker _ hcol) i
    dsimp only [vecSub, vecZero, colVec, stdBasisVec, matId] at hzero
    exact (K.sub_eq_zero_iff _ _).mp hzero
  exact Exists.intro Binv (And.intro hBBinv hBinvB)

/-- Every column of `A * B` lies in the span of the columns of `A`. -/
theorem colVec_matMul_inSpan {F : Type} (K : FieldOps F) {m n p : Nat}
    (A : Mat F m n) (B : Mat F n p) (j : Fin p) :
    InSpan K ((colBasis K A).map (colVec A)) (colVec (matMul K A B) j) := by
  have hcol : colVec (matMul K A B) j =
      fun i => sumFin K ((List.finRange n).map (colVec A)).length
        (fun t => K.mul (B (Fin.mk t.val (by simpa using t.isLt)) j)
          (((List.finRange n).map (colVec A)).get t i)) := by
    funext i; dsimp only [colVec, matMul]
    rw [sumFin_map_len K (List.finRange n) (colVec A)
      (fun t u => K.mul (B (Fin.mk t.val (by simpa using t.isLt)) j) (u i))]
    have hlen : (List.finRange n).length = n := List.length_finRange
    have hbij := sumFin_bij K
      (fun t : Fin (List.finRange n).length => Fin.mk t.val (Nat.lt_of_lt_of_eq t.isLt hlen))
      (fun r : Fin n => Fin.mk r.val (Nat.lt_of_lt_of_eq r.isLt hlen.symm))
      (fun _ => Fin.ext rfl) (fun _ => Fin.ext rfl)
      (fun r : Fin n => K.mul (A i r) (B r j))
    rw [<- hbij]
    exact sumFin_congr K (fun t => by
      have hg : (List.finRange n).get t = Fin.mk t.val (Nat.lt_of_lt_of_eq t.isLt hlen) := by
        apply Fin.ext; simp only [List.get_eq_getElem, List.getElem_finRange, Fin.val_cast]
      rw [hg]; dsimp only [colVec]; rw [K.mul_comm])
  have hin : InSpan K ((List.finRange n).map (colVec A)) (colVec (matMul K A B) j) := by
    rw [hcol]; exact sumFin_inSpan K _ _
  exact inSpan_trans K (fun v hv => by
    let (Exists.intro r (And.intro _ hr)) := List.mem_map.mp hv; subst hr
    exact (colBasis_spec K A).2.2 r) hin

/-- `matRank K (matMul K A B) <= matRank K A`. -/
theorem matRank_mul_le_left {F : Type} (K : FieldOps F) {m n p : Nat}
    (A : Mat F m n) (B : Mat F n p) : matRank K (matMul K A B) <= matRank K A := by
  have h := matRank_le_spanning_length K (matMul K A B) ((colBasis K A).map (colVec A))
    (fun j => colVec_matMul_inSpan K A B j)
  rw [List.length_map] at h; exact h

/-- Column rank never exceeds the number of columns `n`. -/
theorem matRank_le_cols {F : Type} (K : FieldOps F) {m n : Nat} (A : Mat F m n) :
    matRank K A <= n := by
  have h := length_le_of_nodup_subset (colBasis_spec K A).1 (fun j _ => List.mem_finRange j)
  rw [List.length_finRange] at h; exact h

/-- Rank bound for `U^t * B * U`: `matRank K (U^t * B * U) <= matRank K B`. -/
theorem matRank_congr_le {F : Type} (K : FieldOps F) {k n : Nat}
    (B : Mat F k k) (U : Mat F k n) :
    matRank K (matMul K (matTranspose U) (matMul K B U)) <= matRank K B := by
  let L := ((colBasis K B).map (colVec B)).map (matVecMul K (matTranspose U))
  have hmap : forall (vs : List (Fin k -> F)) (w : Fin k -> F),
      InSpan K vs w -> InSpan K (vs.map (matVecMul K (matTranspose U))) (matVecMul K (matTranspose U) w) := by
    intro vs w h
    induction h with
    | nil => rw [matVecMul_zero]; exact InSpan.nil
    | cons v vs a r _ ih =>
        rw [List.map_cons, matVecMul_add, matVecMul_scale]
        exact InSpan.cons _ _ a _ ih
  have h := matRank_le_spanning_length K _ L (fun j => hmap _ _ (colVec_matMul_inSpan K B U j))
  simp only [L, List.length_map] at h; exact h

/-- Inline Lemma 2.3 (Grout 2010 / Godsil-Royle Thm 8.9.1): every symmetric `n x n` matrix `A`
of rank `r` factors as `A = U^t * B * U` where `B = A[I, I]` is an invertible principal `r x r`
submatrix of `A`. -/
theorem lemma2_3_sym_factor {F : Type} (K : FieldOps F) {n : Nat}
    (A : Mat F n n) (hsym : IsSymmetric A) :
    exists (rm : Fin (matRank K A) -> Fin n) (U : Mat F (matRank K A) n),
      (forall a b, rm a = rm b -> a = b) /\
      IsSymmetric (submatrix A rm rm) /\
      IsInvertible K (submatrix A rm rm) /\
      A = matMul K (matTranspose U) (matMul K (submatrix A rm rm) U) := by
  let cb := colBasis K A
  have hspec := colBasis_spec K A
  let rm : Fin (matRank K A) -> Fin n := fun t => cb.get t
  have hrm_inj : forall a b, rm a = rm b -> a = b := fun a b h => nodup_get_inj hspec.1 h
  have hcol_coords : forall j : Fin n,
      exists c : Fin (matRank K A) -> F,
        forall i : Fin n, A i j = sumFin K (matRank K A) (fun t => K.mul (A i (rm t)) (c t)) := by
    intro j
    let (Exists.intro c hc) := inSpan_exists_coeffs K (cb.map (colVec A)) (colVec A j) (hspec.2.2 j)
    refine Exists.intro (fun t => c (Fin.mk t.val (by
      simp only [cb, matRank, List.length_map]; exact t.isLt))) (fun i => ?_)
    have hi := hc i; dsimp only [colVec] at hi; rw [hi]
    have hml := sumFin_map_len K cb (colVec A)
      (fun t u => K.mul (c (Fin.mk t.val (by simp only [List.length_map]; exact t.isLt))) (u i))
    rw [hml]
    exact sumFin_congr K (fun t => K.mul_comm _ _)
  let U : Mat F (matRank K A) n := fun t j => Classical.choose (hcol_coords j) t
  have hU_spec : forall i j : Fin n,
      A i j = sumFin K (matRank K A) (fun t => K.mul (A i (rm t)) (U t j)) :=
    fun i j => Classical.choose_spec (hcol_coords j) i
  let B : Mat F (matRank K A) (matRank K A) := submatrix A rm rm
  have hB_sym : IsSymmetric B := fun a b => hsym (rm a) (rm b)
  have hA_eq : A = matMul K (matTranspose U) (matMul K B U) := by
    funext i j; rw [hU_spec i j]; dsimp only [matMul, matTranspose, B, submatrix]
    have hstep : sumFin K (matRank K A) (fun t => K.mul (A i (rm t)) (U t j)) =
        sumFin K (matRank K A) (fun t => sumFin K (matRank K A)
          (fun s => K.mul (U s i) (K.mul (A (rm s) (rm t)) (U t j)))) := by
      apply sumFin_congr K; intro t
      rw [hsym i (rm t), hU_spec (rm t) i, sumFin_mul_right]
      apply sumFin_congr K; intro s
      rw [hsym (rm t) (rm s), K.mul_comm (A (rm s) (rm t)) (U s i), K.mul_assoc]
    rw [hstep, sumFin_swap]
    exact sumFin_congr K (fun s => (sumFin_mul_left K _ (U s i) _).symm)
  have hB_rk : matRank K B = matRank K A := by
    have h1 : matRank K A <= matRank K B := by
      have htmp := matRank_congr_le K B U; rw [<- hA_eq] at htmp; exact htmp
    have h2 : matRank K B <= matRank K A := matRank_le_cols K B
    omega
  exact Exists.intro rm (Exists.intro U (And.intro hrm_inj
    (And.intro hB_sym (And.intro (isInvertible_of_matRank_eq K hB_rk) hA_eq))))

/-- Helper: transport a symmetric invertible factorization across a dimension equality `m = k`. -/
private theorem factor_cast {F : Type} (K : FieldOps F) {n m k : Nat} (h : m = k)
    {A : Mat F n n} {B : Mat F m m} {U : Mat F m n}
    (hsym : IsSymmetric B) (hinv : IsInvertible K B)
    (hA : A = matMul K (matTranspose U) (matMul K B U)) :
    exists (B' : Mat F k k) (U' : Mat F k n),
      IsSymmetric B' /\ IsInvertible K B' /\ A = matMul K (matTranspose U') (matMul K B' U') := by
  subst h
  exact Exists.intro B (Exists.intro U (And.intro hsym (And.intro hinv hA)))

/-- Corollary 2.4 (Grout 2010): for all `k >= 0` (including `k = 0`), a symmetric matrix `A` has
`matRank K A <= k` iff `A = U^t * B * U` for some invertible symmetric `k x k` matrix `B` and
`k x n` matrix `U`. -/
theorem corollary2_4_rank_le_iff {F : Type} (K : FieldOps F) {n : Nat}
    (A : Mat F n n) (hsym : IsSymmetric A) (k : Nat) :
    matRank K A <= k <->
      exists (B : Mat F k k) (U : Mat F k n),
        IsSymmetric B /\ IsInvertible K B /\ A = matMul K (matTranspose U) (matMul K B U) := by
  constructor
  . intro hrk
    let (Exists.intro rm (Exists.intro U1 (And.intro _ (And.intro hB1sym (And.intro hB1inv hA1))))) :=
      lemma2_3_sym_factor K A hsym
    let r := matRank K A
    let d := k - r
    let Bpad : Mat F (r + d) (r + d) := matBlockDiag K (submatrix A rm rm) (matId K d)
    let Upad : Mat F (r + d) n := fun i j =>
      if hi : i.val < r then U1 (Fin.mk i.val hi) j else K.zero
    have hApad : A = matMul K (matTranspose Upad) (matMul K Bpad Upad) := by
      rw [hA1]; funext i j
      rw [congr_entry_eq_quadForm, congr_entry_eq_quadForm]
      dsimp only [quadForm, colVec]
      rw [sumFin_add_split]
      have hz1 : sumFin K d (fun a => sumFin K (r + d) (fun b =>
          K.mul (Upad (Fin.mk (r + a.val) (by omega)) i)
            (K.mul (Bpad (Fin.mk (r + a.val) (by omega)) b) (Upad b j)))) = K.zero :=
        sumFin_eq_zero K d _ (fun a => sumFin_eq_zero K (r + d) _ (fun _ => by
          dsimp only [Upad]
          have h : Not (r + a.val < r) := by omega
          simp only [h, dite_false, K.zero_mul]))
      rw [hz1, K.add_zero]
      apply sumFin_congr K; intro a
      rw [sumFin_add_split]
      have hz2 : sumFin K d (fun b => K.mul (Upad (Fin.mk a.val (by omega)) i)
          (K.mul (Bpad (Fin.mk a.val (by omega)) (Fin.mk (r + b.val) (by omega)))
            (Upad (Fin.mk (r + b.val) (by omega)) j))) = K.zero :=
        sumFin_eq_zero K d _ (fun b => by
          dsimp only [Upad]
          have h : Not (r + b.val < r) := by omega
          simp only [h, dite_false, K.mul_zero])
      rw [hz2, K.add_zero]
      exact sumFin_congr K (fun b => by
        dsimp only [Upad, Bpad, matBlockDiag]
        have ha : a.val < r := a.isLt
        have hb : b.val < r := b.isLt
        simp only [ha, hb, dite_true]; rfl)
    exact factor_cast K (by omega : r + d = k)
      (isSymmetric_blockDiag K hB1sym (isSymmetric_id K d))
      (isInvertible_blockDiag K hB1inv (isInvertible_id K d)) hApad
  . intro (Exists.intro B (Exists.intro U (And.intro _ (And.intro _ hA))))
    rw [hA]
    exact Nat.le_trans (matRank_congr_le K B U) (matRank_le_cols K B)

/-! ## Section 3: Inline Determinant Engine over Arbitrary Fields -/

/-- `(r, c)` minor of a `(k + 1) x (k + 1)` matrix obtained by deleting row `r` and column `c`. -/
def matMinor {F : Type} {k : Nat} (A : Mat F (k + 1) (k + 1))
    (r c : Fin (k + 1)) : Mat F k k :=
  submatrix A (finSuccAbove r) (finSuccAbove c)

/-- Computable determinant via Laplace expansion along column `0`. -/
def matDet {F : Type} (K : FieldOps F) : {k : Nat} -> Mat F k k -> F
  | 0, _ => K.one
  | k + 1, A =>
      sumFin K (k + 1) (fun i =>
        K.mul (signPow K i.val)
          (K.mul (A i (Fin.mk 0 (Nat.succ_pos k)))
            (matDet K (matMinor A i (Fin.mk 0 (Nat.succ_pos k))))))

/-- Matrix obtained from `A` by replacing row `r` with vector `v`. -/
def replaceRow {F : Type} {m n : Nat} (A : Mat F m n) (r : Fin m) (v : Fin n -> F) : Mat F m n :=
  fun i j => if i = r then v j else A i j

/-- Matrix obtained from `A` by swapping rows `r` and `s`. -/
def swapRows {F : Type} {m n : Nat} (A : Mat F m n) (r s : Fin m) : Mat F m n :=
  fun i j => if i = r then A s j else if i = s then A r j else A i j

/-- Alternating row-multilinear functional on `k x k` matrices. -/
structure IsAltRowMultilin {F : Type} (K : FieldOps F) {k : Nat} (f : Mat F k k -> F) : Prop where
  row_add : forall (A : Mat F k k) (r : Fin k) (u v : Fin k -> F),
    f (replaceRow A r (vecAdd K u v)) = K.add (f (replaceRow A r u)) (f (replaceRow A r v))
  row_scale : forall (A : Mat F k k) (r : Fin k) (c : F) (u : Fin k -> F),
    f (replaceRow A r (vecScale K c u)) = K.mul c (f (replaceRow A r u))
  row_alt : forall (A : Mat F k k) (r s : Fin k), Ne r s -> rowVec A r = rowVec A s -> f A = K.zero

/-- Replacing row `r` with its current value leaves `A` unchanged. -/
theorem replaceRow_self {F : Type} {m n : Nat} (A : Mat F m n) (r : Fin m) :
    replaceRow A r (rowVec A r) = A := by
  funext i j; dsimp only [replaceRow, rowVec]
  by_cases h : i = r
  . subst h; simp only [ite_true]
  . simp only [h, ite_false]

/-- `replaceRow (replaceRow A r u) r v = replaceRow A r v`. -/
theorem replaceRow_replaceRow_same {F : Type} {m n : Nat} (A : Mat F m n) (r : Fin m)
    (u v : Fin n -> F) : replaceRow (replaceRow A r u) r v = replaceRow A r v := by
  funext i j; dsimp only [replaceRow]
  by_cases h : i = r <;> simp only [h, ite_true, ite_false]

/-- `replaceRow` commutes on distinct rows. -/
theorem replaceRow_comm {F : Type} {m n : Nat} (A : Mat F m n) {r s : Fin m} (hne : Ne r s)
    (u v : Fin n -> F) :
    replaceRow (replaceRow A r u) s v = replaceRow (replaceRow A s v) r u := by
  funext i j; dsimp only [replaceRow]
  by_cases hir : i = r
  . subst hir; simp only [ite_true, hne, ite_false]
  . simp only [hir, ite_false]

/-- An alternating row-multilinear functional vanishes if some row is zero. -/
theorem altRow_zero {F : Type} (K : FieldOps F) {k : Nat} {f : Mat F k k -> F}
    (hf : IsAltRowMultilin K f) (A : Mat F k k) (r : Fin k) (hz : rowVec A r = vecZero K k) :
    f A = K.zero := by
  have h1 : A = replaceRow A r (vecScale K K.zero (vecZero K k)) := by
    have hsc : vecScale K K.zero (vecZero K k) = rowVec A r := by
      rw [hz]; funext j; dsimp only [vecScale, vecZero]; exact K.zero_mul K.zero
    rw [hsc, replaceRow_self]
  rw [h1, hf.row_scale, K.zero_mul]

/-- Swapping two distinct rows negates an alternating row-multilinear functional. -/
theorem altRow_swap {F : Type} (K : FieldOps F) {k : Nat} {f : Mat F k k -> F}
    (hf : IsAltRowMultilin K f) (A : Mat F k k) {r s : Fin k} (hne : Ne r s) :
    f (swapRows A r s) = K.neg (f A) := by
  let u := rowVec A r
  let v := rowVec A s
  let B := replaceRow (replaceRow A r (vecAdd K u v)) s (vecAdd K u v)
  have hB0 : f B = K.zero := by
    apply hf.row_alt B r s hne
    funext j; dsimp only [B, rowVec, replaceRow]; simp only [hne, ite_false, ite_true]
  have hBexp : f B = K.add (K.add (f (replaceRow (replaceRow A r u) s u))
      (f (replaceRow (replaceRow A r v) s u)))
      (K.add (f (replaceRow (replaceRow A r u) s v))
        (f (replaceRow (replaceRow A r v) s v))) := by
    dsimp only [B]
    rw [hf.row_add, replaceRow_comm A hne, replaceRow_comm A hne,
      hf.row_add, hf.row_add, replaceRow_comm A (Ne.symm hne), replaceRow_comm A (Ne.symm hne),
      replaceRow_comm A (Ne.symm hne), replaceRow_comm A (Ne.symm hne)]
  have huu : f (replaceRow (replaceRow A r u) s u) = K.zero := by
    apply hf.row_alt _ r s hne
    funext j; dsimp only [rowVec, replaceRow]; simp only [hne, ite_false, ite_true]
  have hvv : f (replaceRow (replaceRow A r v) s v) = K.zero := by
    apply hf.row_alt _ r s hne
    funext j; dsimp only [rowVec, replaceRow]; simp only [hne, ite_false, ite_true]
  have huv : replaceRow (replaceRow A r u) s v = A := by
    rw [replaceRow_self A r, replaceRow_self A s]
  have hvu : replaceRow (replaceRow A r v) s u = swapRows A r s := by
    funext i j; dsimp only [replaceRow, swapRows, u, v, rowVec]
    by_cases his : i = s
    . subst his; simp only [ite_true, Ne.symm hne, ite_false]
    . simp only [his, ite_false]
  rw [hBexp, huu, hvv, huv, hvu, K.zero_add, K.add_zero] at hB0
  apply field_add_right_cancel K (c := f A)
  rw [K.neg_add, hB0]

/-- Adding a scalar multiple of row `s` to distinct row `r` preserves an alternating functional. -/
theorem altRow_add_mul {F : Type} (K : FieldOps F) {k : Nat} {f : Mat F k k -> F}
    (hf : IsAltRowMultilin K f) (A : Mat F k k) {r s : Fin k} (hne : Ne r s) (c : F) :
    f (replaceRow A r (vecAdd K (rowVec A r) (vecScale K c (rowVec A s)))) = f A := by
  rw [hf.row_add, replaceRow_self, hf.row_scale]
  have hz : f (replaceRow A r (rowVec A s)) = K.zero := by
    apply hf.row_alt _ r s hne
    funext j; dsimp only [rowVec, replaceRow]; simp only [Ne.symm hne, ite_false, ite_true]
  rw [hz, K.mul_zero, K.add_zero]

/-- Adding a linear combination of rows other than `r` to row `r` preserves `f`. -/
theorem altRow_add_inSpan {F : Type} (K : FieldOps F) {k : Nat} {f : Mat F k k -> F}
    (hf : IsAltRowMultilin K f) (A : Mat F k k) (r : Fin k) :
    forall (L : List (Fin k)), Not (Membership.mem L r) ->
      forall w : Fin k -> F, InSpan K (L.map (rowVec A)) w ->
      f (replaceRow A r (vecAdd K (rowVec A r) w)) = f A
  | [], _, _, .nil => by
      have h : vecAdd K (rowVec A r) (vecZero K k) = rowVec A r := by
        funext j; dsimp only [vecAdd, vecZero]; exact K.add_zero _
      rw [h, replaceRow_self]
  | s :: ss, hnot, _, .cons _ _ a u hu => by
      have hne : Ne r s := fun h => by rw [h] at hnot; exact hnot List.mem_cons_self
      have hnot_ss : Not (Membership.mem ss r) := fun h => hnot (List.mem_cons_of_mem _ h)
      have heq : vecAdd K (rowVec A r) (vecAdd K (vecScale K a (rowVec A s)) u) =
          vecAdd K (vecAdd K (rowVec A r) u) (vecScale K a (rowVec A s)) := by
        funext j; dsimp only [vecAdd, vecScale]
        rw [K.add_comm (K.mul a (rowVec A s j)) (u j), K.add_assoc]
      rw [heq]
      let A' := replaceRow A r (vecAdd K (rowVec A r) u)
      have hA'r : rowVec A' r = vecAdd K (rowVec A r) u := by
        funext j; dsimp only [A', rowVec, replaceRow]; simp only [ite_true]
      have hA's : rowVec A' s = rowVec A s := by
        funext j; dsimp only [A', rowVec, replaceRow]; simp only [Ne.symm hne, ite_false]
      have hrep : replaceRow A r (vecAdd K (vecAdd K (rowVec A r) u) (vecScale K a (rowVec A s))) =
          replaceRow A' r (vecAdd K (rowVec A' r) (vecScale K a (rowVec A' s))) := by
        rw [hA'r, hA's, replaceRow_replaceRow_same]
      rw [hrep, altRow_add_mul K hf A' hne a]
      exact altRow_add_inSpan K hf A r ss hnot_ss u hu

/-- If a row of `A` lies in the span of the other rows, any alternating row-multilinear `f A = 0`. -/
theorem altRow_eq_zero_of_row_dep {F : Type} (K : FieldOps F) {k : Nat} {f : Mat F k k -> F}
    (hf : IsAltRowMultilin K f) (A : Mat F k k) (r : Fin k)
    (hdep : InSpan K (((List.finRange k).erase r).map (rowVec A)) (rowVec A r)) :
    f A = K.zero := by
  have hneg : InSpan K (((List.finRange k).erase r).map (rowVec A)) (vecScale K (K.neg K.one) (rowVec A r)) :=
    inSpan_scale K (K.neg K.one) hdep
  have h1 := altRow_add_inSpan K hf A r ((List.finRange k).erase r)
    (not_mem_erase_self (List.nodup_finRange k)) _ hneg
  rw [<- h1]
  apply altRow_zero K hf _ r
  funext j; dsimp only [rowVec, replaceRow, vecAdd, vecScale, vecZero]
  simp only [ite_true, K.neg_mul, K.one_mul, K.add_neg]

private theorem finSuccAbove_lt {k : Nat} {v : Fin (k + 1)} {i : Fin k} (h : i.val < v.val) :
    finSuccAbove v i = Fin.mk i.val (by omega) := by
  dsimp only [finSuccAbove]; simp only [h, dite_true]

private theorem finSuccAbove_ge {k : Nat} {v : Fin (k + 1)} {i : Fin k} (h : Not (i.val < v.val)) :
    finSuccAbove v i = Fin.mk (i.val + 1) (by omega) := by
  dsimp only [finSuccAbove]; simp only [h, dite_false]

private theorem finSuccAbove_preimage {k : Nat} (i t : Fin (k + 1)) (hne : Ne t i) :
    exists t' : Fin k, finSuccAbove i t' = t := by
  by_cases hlt : t.val < i.val
  . refine Exists.intro (Fin.mk t.val (by omega)) (Fin.ext ?_)
    rw [finSuccAbove_lt hlt]
  . have hgt : i.val < t.val := by
      have hnv : Ne t.val i.val := fun h => hne (Fin.ext h)
      omega
    refine Exists.intro (Fin.mk (t.val - 1) (by omega)) (Fin.ext ?_)
    rw [finSuccAbove_ge (by dsimp only; omega)]; dsimp only; omega

private theorem matMinor_replaceRow_ne {F : Type} {k : Nat} (A : Mat F (k + 1) (k + 1))
    {i r : Fin (k + 1)} {r' : Fin k} (hr' : finSuccAbove i r' = r) (w : Fin (k + 1) -> F) :
    matMinor (replaceRow A r w) i (Fin.mk 0 (Nat.succ_pos k)) =
      replaceRow (matMinor A i (Fin.mk 0 (Nat.succ_pos k))) r'
        (fun b => w (finSuccAbove (Fin.mk 0 (Nat.succ_pos k)) b)) := by
  funext a b; dsimp only [matMinor, submatrix, replaceRow]
  by_cases ha : a = r'
  . subst ha; simp only [ite_true, hr']
  . have hne : Ne (finSuccAbove i a) r := fun h => ha (finSuccAbove_inj i (h.trans hr'.symm))
    simp only [ha, hne, ite_false]

private theorem matMinor_replaceRow_eq {F : Type} {k : Nat} (A : Mat F (k + 1) (k + 1))
    (i : Fin (k + 1)) (w : Fin (k + 1) -> F) :
    matMinor (replaceRow A i w) i (Fin.mk 0 (Nat.succ_pos k)) =
      matMinor A i (Fin.mk 0 (Nat.succ_pos k)) := by
  funext a b; dsimp only [matMinor, submatrix, replaceRow]
  simp only [finSuccAbove_ne i a, ite_false]

private theorem exists_dep_row_of_not_linIndep {F : Type} (K : FieldOps F) {k : Nat}
    (A : Mat F k k) :
    forall (L : List (Fin k)), L.Nodup -> Not (LinIndep K (L.map (rowVec A))) ->
      exists r : Fin k, Membership.mem L r /\ InSpan K ((L.erase r).map (rowVec A)) (rowVec A r)
  | [], _, h => False.elim (h LinIndep.nil)
  | x :: xs, hnd, hnot => by
      rw [List.nodup_cons] at hnd
      by_cases hx : InSpan K (xs.map (rowVec A)) (rowVec A x)
      . refine Exists.intro x (And.intro List.mem_cons_self ?_)
        have her : (x :: xs).erase x = xs := by simp only [List.erase, beq_self_eq_true]
        rw [her]; exact hx
      . have hxs_not : Not (LinIndep K (xs.map (rowVec A))) :=
          fun hli => hnot (LinIndep.cons (rowVec A x) _ hx hli)
        let (Exists.intro r (And.intro hr hsp)) := exists_dep_row_of_not_linIndep K A xs hnd.2 hxs_not
        refine Exists.intro r (And.intro (List.mem_cons_of_mem _ hr) ?_)
        have hxr : Ne x r := fun h => by rw [h] at hnd; exact hnd.1 hr
        have her : (x :: xs).erase r = x :: xs.erase r := by
          dsimp only [List.erase]; simp only [beq_false_of_ne hxr]
        rw [her, List.map_cons]
        exact inSpan_mono K (fun y hy => List.mem_cons_of_mem _ hy) hsp

/-- `matDet` is an alternating row-multilinear functional for every matrix size `k`. -/
theorem matDet_isAltRowMultilin {F : Type} (K : FieldOps F) :
    forall k : Nat, IsAltRowMultilin K (matDet K (k := k))
  | 0 => {
      row_add := fun _ r _ _ => Fin.elim0 r
      row_scale := fun _ r _ _ => Fin.elim0 r
      row_alt := fun _ r _ _ _ => Fin.elim0 r
    }
  | k + 1 => by
      have ih := matDet_isAltRowMultilin K k
      refine { row_add := ?_, row_scale := ?_, row_alt := ?_ }
      . intro A r u v; dsimp only [matDet]; rw [<- sumFin_add]
        apply sumFin_congr K; intro i
        by_cases hir : i = r
        . subst hir
          rw [matMinor_replaceRow_eq, matMinor_replaceRow_eq, matMinor_replaceRow_eq]
          dsimp only [replaceRow, vecAdd]
          simp only [ite_true, K.right_distrib, K.left_distrib]
        . let (Exists.intro r' hr') := finSuccAbove_preimage i r (Ne.symm hir)
          rw [matMinor_replaceRow_ne A hr', matMinor_replaceRow_ne A hr', matMinor_replaceRow_ne A hr']
          dsimp only [replaceRow]; simp only [hir, ite_false]
          have hadd : (fun b => vecAdd K u v (finSuccAbove (Fin.mk 0 (Nat.succ_pos k)) b)) =
              vecAdd K (fun b => u (finSuccAbove (Fin.mk 0 (Nat.succ_pos k)) b))
                (fun b => v (finSuccAbove (Fin.mk 0 (Nat.succ_pos k)) b)) := rfl
          rw [hadd, ih.row_add, K.left_distrib, K.left_distrib]
      . intro A r c u; dsimp only [matDet]; rw [sumFin_mul_left]
        apply sumFin_congr K; intro i
        by_cases hir : i = r
        . subst hir
          rw [matMinor_replaceRow_eq, matMinor_replaceRow_eq]
          dsimp only [replaceRow, vecScale]; simp only [ite_true]
          rw [<- K.mul_assoc, <- K.mul_assoc, K.mul_comm (signPow K i.val) c, K.mul_assoc, K.mul_assoc]
        . let (Exists.intro r' hr') := finSuccAbove_preimage i r (Ne.symm hir)
          rw [matMinor_replaceRow_ne A hr', matMinor_replaceRow_ne A hr']
          dsimp only [replaceRow]; simp only [hir, ite_false]
          have hsc : (fun b => vecScale K c u (finSuccAbove (Fin.mk 0 (Nat.succ_pos k)) b)) =
              vecScale K c (fun b => u (finSuccAbove (Fin.mk 0 (Nat.succ_pos k)) b)) := rfl
          rw [hsc, ih.row_scale]
          rw [<- K.mul_assoc (A i (Fin.mk 0 (Nat.succ_pos k))),
            K.mul_comm (A i (Fin.mk 0 (Nat.succ_pos k))) c,
            K.mul_assoc c, <- K.mul_assoc (signPow K i.val),
            K.mul_comm (signPow K i.val) c, K.mul_assoc]
      . intro A r s hne hrow
        have haux : forall (r s : Fin (k + 1)), r.val < s.val -> rowVec A r = rowVec A s ->
            matDet K A = K.zero := by
          intro r s hlt hreq; dsimp only [matDet]
          let c0 : Fin (k + 1) := Fin.mk 0 (Nat.succ_pos k)
          have hrest : forall i : Fin (k + 1), Ne i r -> Ne i s -> matDet K (matMinor A i c0) = K.zero := by
            intro i hir his
            let (Exists.intro r' hr') := finSuccAbove_preimage i r (Ne.symm hir)
            let (Exists.intro s' hs') := finSuccAbove_preimage i s (Ne.symm his)
            have hne' : Ne r' s' := fun h => by
              have h1 := hr'.symm.trans ((congrArg (finSuccAbove i) h).trans hs')
              have hv := congrArg Fin.val h1; omega
            apply ih.row_alt _ r' s' hne'
            funext b; dsimp only [rowVec, matMinor, submatrix]; rw [hr', hs']
            exact congrFun hreq (finSuccAbove c0 b)
          rw [sumFin_succAbove K r]
          let s0 : Fin k := Fin.mk (s.val - 1) (by omega)
          have hs0 : finSuccAbove r s0 = s := by
            apply Fin.ext; rw [finSuccAbove_ge (by dsimp only [s0]; omega)]; dsimp only [s0]; omega
          rw [sumFin_single K s0]
          . rw [hs0]
            have hA0 : A r c0 = A s c0 := congrFun hreq c0
            have hcycle : forall (d : Nat) (hbd : r.val + d + 1 <= s.val) (M : Mat F k k),
                (forall t : Fin k,
                  rowVec M t =
                    if t.val < r.val then rowVec (matMinor A s c0) t
                    else if t.val < r.val + d then rowVec (matMinor A r c0) t
                    else if t.val = r.val + d then rowVec (matMinor A s c0) (Fin.mk r.val (by omega))
                    else rowVec (matMinor A s c0) t) ->
                matDet K M = K.mul (signPow K d) (matDet K (matMinor A s c0)) := by
              intro d
              induction d with
              | zero =>
                  intro hbd M hM
                  have heq : M = matMinor A s c0 := by
                    funext t b; have ht := congrFun (hM t) b
                    by_cases h1 : t.val < r.val
                    . simp only [h1, ite_true] at ht; exact ht
                    . by_cases h2 : t.val = r.val
                      . have h2' : Not (t.val < r.val + 0) := by omega
                        simp only [h1, h2', ite_false] at ht
                        have h3 : t.val = r.val + 0 := by omega
                        simp only [h3, ite_true] at ht
                        have htf : t = Fin.mk r.val (by omega) := Fin.ext h2
                        rw [<- htf] at ht; exact ht
                      . have h2' : Not (t.val < r.val + 0) := by omega
                        have h3 : Ne t.val (r.val + 0) := by omega
                        simp only [h1, h2', h3, ite_false] at ht; exact ht
                  rw [heq]; dsimp only [signPow]; simp only [Nat.zero_mod, ite_true, K.one_mul]
              | succ d' ihd =>
                  intro hbd M hM
                  let p1 : Fin k := Fin.mk (r.val + d') (by omega)
                  let p2 : Fin k := Fin.mk (r.val + d' + 1) (by omega)
                  have hpne : Ne p1 p2 := fun h => by
                    have hv := congrArg Fin.val h; dsimp only [p1, p2] at hv; omega
                  have hsw := altRow_swap K ih M hpne
                  have hM' : matDet K (swapRows M p1 p2) = K.mul (signPow K d') (matDet K (matMinor A s c0)) := by
                    apply ihd (by omega) (swapRows M p1 p2)
                    intro t; funext b; dsimp only [rowVec, swapRows]
                    by_cases ht1 : t = p1
                    . subst ht1
                      have hc1 : Not (p1.val < r.val) := by dsimp only [p1]; omega
                      have hc2 : Not (p1.val < r.val + d') := by dsimp only [p1]; omega
                      have hc3 : p1.val = r.val + d' := rfl
                      simp only [ite_true, hc1, hc2, ite_false]
                      simp only [hc3, ite_true]
                      have hp2 := congrFun (hM p2) b
                      have hd1 : Not (p2.val < r.val) := by dsimp only [p2]; omega
                      have hd2 : Not (p2.val < r.val + (d' + 1)) := by dsimp only [p2]; omega
                      have hd3 : p2.val = r.val + (d' + 1) := by dsimp only [p2]; omega
                      simp only [hd1, hd2, ite_false] at hp2
                      simp only [hd3, ite_true] at hp2
                      exact hp2
                    . by_cases ht2 : t = p2
                      . subst ht2
                        have hc1 : Not (p2.val < r.val) := by dsimp only [p2]; omega
                        have hc2 : Not (p2.val < r.val + d') := by dsimp only [p2]; omega
                        have hc3 : Ne p2.val (r.val + d') := by dsimp only [p2]; omega
                        simp only [ht1, ite_true, ite_false, hc1, hc2, hc3]
                        have hp1 := congrFun (hM p1) b
                        have hd1 : Not (p1.val < r.val) := by dsimp only [p1]; omega
                        have hd2 : p1.val < r.val + (d' + 1) := by dsimp only [p1]; omega
                        simp only [hd1, hd2, ite_true, ite_false] at hp1
                        dsimp only [rowVec] at hp1
                        rw [hp1]; dsimp only [matMinor, submatrix]
                        have hf1 : finSuccAbove r p1 = Fin.mk (r.val + d' + 1) (by omega) :=
                          finSuccAbove_ge (by dsimp only [p1]; omega)
                        have hf2 : finSuccAbove s p2 = Fin.mk (r.val + d' + 1) (by omega) :=
                          finSuccAbove_lt (by dsimp only [p2]; omega)
                        rw [hf1, hf2]
                      . simp only [ht1, ht2, ite_false]
                        have ht := congrFun (hM t) b
                        have hv1 : Ne t.val (r.val + d') := fun h => ht1 (Fin.ext h)
                        have hv2 : Ne t.val (r.val + (d' + 1)) := fun h => ht2 (Fin.ext (by dsimp only [p2]; omega))
                        by_cases h1 : t.val < r.val
                        . simp only [h1, ite_true] at ht |-; exact ht
                        . by_cases h2 : t.val < r.val + d'
                          . have h2' : t.val < r.val + (d' + 1) := by omega
                            simp only [h1, h2, h2', ite_false, ite_true] at ht |-; exact ht
                          . have h2' : Not (t.val < r.val + (d' + 1)) := by omega
                            simp only [h1, h2, h2', hv1, hv2, ite_false] at ht |-; exact ht
                  rw [hM'] at hsw
                  have hdetM : matDet K M = K.neg (K.mul (signPow K d') (matDet K (matMinor A s c0))) := by
                    have h := congrArg K.neg hsw; rw [K.neg_neg] at h; exact h.symm
                  rw [hdetM, signPow_succ, K.neg_mul]
            have hmin_rel : matDet K (matMinor A r c0) =
                K.mul (signPow K (s.val - r.val - 1)) (matDet K (matMinor A s c0)) := by
              apply hcycle (s.val - r.val - 1) (by omega) (matMinor A r c0)
              intro t; funext b; dsimp only [rowVec]
              by_cases h1 : t.val < r.val
              . have h1s : t.val < s.val := by omega
                simp only [h1, ite_true]; dsimp only [matMinor, submatrix]
                rw [finSuccAbove_lt h1, finSuccAbove_lt h1s]
              . by_cases h2 : t.val < r.val + (s.val - r.val - 1)
                . simp only [h1, h2, ite_false, ite_true]
                . by_cases h3 : t.val = r.val + (s.val - r.val - 1)
                  . simp only [h1, h2, ite_false]
                    simp only [h3, ite_true]; dsimp only [matMinor, submatrix]
                    have hfr : finSuccAbove r t = s := by
                      rw [finSuccAbove_ge h1]; apply Fin.ext; dsimp only; omega
                    have hfs : finSuccAbove s (Fin.mk r.val (by omega)) = r := by
                      rw [finSuccAbove_lt (by dsimp only; omega)]
                    rw [hfr, hfs]; exact (congrFun hreq (finSuccAbove c0 b)).symm
                  . simp only [h1, h2, h3, ite_false]; dsimp only [matMinor, submatrix]
                    have hges : Not (t.val < s.val) := by omega
                    rw [finSuccAbove_ge h1, finSuccAbove_ge hges]
            rw [hA0, hmin_rel]
            have hsign : K.mul (signPow K r.val) (signPow K (s.val - r.val - 1)) = K.neg (signPow K s.val) := by
              rw [<- signPow_add]
              have hsum : r.val + (s.val - r.val - 1) + 1 = s.val := by omega
              have h1 := signPow_succ K (r.val + (s.val - r.val - 1))
              rw [hsum] at h1
              have h2 := congrArg K.neg h1
              rw [K.neg_neg] at h2
              exact h2.symm
            have hterm : K.mul (signPow K r.val) (K.mul (A s c0)
                (K.mul (signPow K (s.val - r.val - 1)) (matDet K (matMinor A s c0)))) =
                K.neg (K.mul (signPow K s.val) (K.mul (A s c0) (matDet K (matMinor A s c0)))) := by
              rw [<- K.mul_assoc (A s c0), K.mul_comm (A s c0) (signPow K (s.val - r.val - 1)),
                K.mul_assoc (signPow K (s.val - r.val - 1)), <- K.mul_assoc (signPow K r.val),
                hsign, K.neg_mul]
            rw [hterm, K.neg_add]
          . intro j hj
            have hne_s : Ne (finSuccAbove r j) s := fun h => hj (finSuccAbove_inj r (h.trans hs0.symm))
            rw [hrest _ (finSuccAbove_ne r j) hne_s, K.mul_zero, K.mul_zero]
        by_cases hlt : r.val < s.val
        . exact haux r s hlt hrow
        . have hgt : s.val < r.val := by
            have hnv : Ne r.val s.val := fun h => hne (Fin.ext h)
            omega
          exact haux s r hgt hrow.symm

/-- Determinant of the identity matrix is `1`. -/
theorem matDet_id {F : Type} (K : FieldOps F) : forall k : Nat, matDet K (matId K k) = K.one
  | 0 => rfl
  | k + 1 => by
      dsimp only [matDet]
      rw [sumFin_single K (Fin.mk 0 (Nat.succ_pos k))]
      . have hmin : matMinor (matId K (k + 1)) (Fin.mk 0 (Nat.succ_pos k)) (Fin.mk 0 (Nat.succ_pos k)) =
            matId K k := by
          funext a b; dsimp only [matMinor, submatrix, matId]
          rw [finSuccAbove_ge (v := Fin.mk 0 (Nat.succ_pos k)) (by dsimp only; omega),
            finSuccAbove_ge (v := Fin.mk 0 (Nat.succ_pos k)) (by dsimp only; omega)]
          by_cases hab : a = b
          . subst hab; simp only [ite_true]
          . have hne : Ne (Fin.mk (a.val + 1) (by omega) : Fin (k + 1)) (Fin.mk (b.val + 1) (by omega)) :=
              fun h => hab (Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega))
            simp only [hab, hne, ite_false]
        rw [hmin, matDet_id K k]; dsimp only [signPow, matId]
        simp only [Nat.zero_mod, ite_true, K.one_mul]
      . intro j hj; dsimp only [matId]; simp only [hj, ite_false, K.zero_mul, K.mul_zero]

/-- Determinant of a diagonal matrix is the product of its diagonal entries. -/
theorem matDet_diag {F : Type} (K : FieldOps F) :
    forall (k : Nat) (d : Fin k -> F), matDet K (matDiag K d) = prodFin K k d
  | 0, _ => rfl
  | k + 1, d => by
      dsimp only [matDet]
      rw [sumFin_single K (Fin.mk 0 (Nat.succ_pos k))]
      . have hmin : matMinor (matDiag K d) (Fin.mk 0 (Nat.succ_pos k)) (Fin.mk 0 (Nat.succ_pos k)) =
            matDiag K (fun i => d i.succ) := by
          funext a b; dsimp only [matMinor, submatrix, matDiag]
          rw [finSuccAbove_ge (v := Fin.mk 0 (Nat.succ_pos k)) (by dsimp only; omega),
            finSuccAbove_ge (v := Fin.mk 0 (Nat.succ_pos k)) (by dsimp only; omega)]
          by_cases hab : a = b
          . subst hab; simp only [ite_true, Fin.succ]
          . have hne : Ne (Fin.mk (a.val + 1) (by omega) : Fin (k + 1)) (Fin.mk (b.val + 1) (by omega)) :=
              fun h => hab (Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega))
            simp only [hab, hne, ite_false]
        rw [hmin, matDet_diag K k, prodFin_succ]
        dsimp only [signPow, matDiag]; simp only [Nat.zero_mod, ite_true, K.one_mul]
      . intro j hj; dsimp only [matDiag]; simp only [hj, ite_false, K.zero_mul, K.mul_zero]

/-- Determinant of a scalar multiple `c * A` is `c^k * det A`. -/
theorem matDet_scale {F : Type} (K : FieldOps F) :
    forall (k : Nat) (c : F) (A : Mat F k k),
      matDet K (matScale K c A) = K.mul (fieldPow K c k) (matDet K A)
  | 0, _, _ => by simp only [matDet, fieldPow, K.one_mul]
  | k + 1, c, A => by
      dsimp only [matDet, fieldPow]; rw [sumFin_mul_left]
      apply sumFin_congr K; intro i
      have hmin : matMinor (matScale K c A) i (Fin.mk 0 (Nat.succ_pos k)) =
          matScale K c (matMinor A i (Fin.mk 0 (Nat.succ_pos k))) := rfl
      rw [hmin, matDet_scale K k c]; dsimp only [matScale]
      rw [<- K.mul_assoc (K.mul c (fieldPow K c k)),
        K.mul_comm (K.mul c (fieldPow K c k)) (signPow K i.val),
        K.mul_assoc (signPow K i.val)]
      apply congrArg (K.mul (signPow K i.val))
      rw [K.mul_assoc c (A i _), K.mul_assoc c (fieldPow K c k)]
      apply congrArg (K.mul c)
      rw [<- K.mul_assoc, K.mul_comm (A i _) (fieldPow K c k), K.mul_assoc]

/-- Border a `k x k` matrix `M` with top row `topRow` and zero column `0` below row `0`. -/
private def borderMat {F : Type} (K : FieldOps F) {k : Nat} (topRow : Fin (k + 1) -> F) (M : Mat F k k) :
    Mat F (k + 1) (k + 1) :=
  fun i j =>
    match i with
    | Fin.mk 0 _ => topRow j
    | Fin.mk (i' + 1) hi =>
        match j with
        | Fin.mk 0 _ => K.zero
        | Fin.mk (j' + 1) hj => M (Fin.mk i' (Nat.lt_of_succ_lt_succ hi)) (Fin.mk j' (Nat.lt_of_succ_lt_succ hj))

private def padZeroVec {F : Type} (K : FieldOps F) {k : Nat} (w : Fin k -> F) : Fin (k + 1) -> F :=
  fun j => match j with
    | Fin.mk 0 _ => K.zero
    | Fin.mk (j' + 1) hj => w (Fin.mk j' (Nat.lt_of_succ_lt_succ hj))

private theorem borderMat_replaceRow {F : Type} (K : FieldOps F) {k : Nat}
    (topRow : Fin (k + 1) -> F) (M : Mat F k k) (p : Fin k) (w : Fin k -> F) :
    borderMat K topRow (replaceRow M p w) =
      replaceRow (borderMat K topRow M) p.succ (padZeroVec K w) := by
  funext i j
  cases i with
  | mk iv hiv =>
      cases iv with
      | zero =>
          have hne : Ne (Fin.mk 0 hiv : Fin (k + 1)) p.succ :=
            fun h => by have hv := congrArg Fin.val h; dsimp only [Fin.succ] at hv; omega
          dsimp only [borderMat, replaceRow]; simp only [hne, ite_false]
      | succ i' =>
          cases j with
          | mk jv hjv =>
              cases jv with
              | zero =>
                  dsimp only [borderMat, replaceRow, padZeroVec]
                  by_cases hp : (Fin.mk (i' + 1) hiv : Fin (k + 1)) = p.succ <;>
                    simp only [hp, ite_true, ite_false]
              | succ j' =>
                  dsimp only [borderMat, replaceRow, padZeroVec]
                  by_cases hp : (Fin.mk i' (Nat.lt_of_succ_lt_succ hiv) : Fin k) = p
                  . have hps : (Fin.mk (i' + 1) hiv : Fin (k + 1)) = p.succ := by
                      apply Fin.ext; dsimp only [Fin.succ]; exact congrArg (fun x : Fin k => x.val + 1) hp
                    simp only [hp, hps, ite_true]
                  . have hps : Ne (Fin.mk (i' + 1) hiv : Fin (k + 1)) p.succ := fun h =>
                      hp (Fin.ext (by
                        have hv := congrArg Fin.val h
                        dsimp only [Fin.succ] at hv
                        dsimp only; omega))
                    simp only [hp, hps, ite_false]

private def clearCol0 {F : Type} (K : FieldOps F) {k : Nat} (A : Mat F (k + 1) (k + 1)) :
    Nat -> Mat F (k + 1) (k + 1)
  | 0 => A
  | m + 1 =>
      let prev := clearCol0 K A m
      if hm : m + 1 < k + 1 then
        let r : Fin (k + 1) := Fin.mk (m + 1) hm
        replaceRow prev r (vecAdd K (rowVec prev r)
          (vecScale K (K.neg (prev r (Fin.mk 0 (Nat.succ_pos k))))
            (rowVec prev (Fin.mk 0 (Nat.succ_pos k)))))
      else prev

private theorem clearCol0_alt {F : Type} (K : FieldOps F) {k : Nat}
    {f : Mat F (k + 1) (k + 1) -> F} (hf : IsAltRowMultilin K f)
    (A : Mat F (k + 1) (k + 1)) : forall m : Nat, f (clearCol0 K A m) = f A
  | 0 => rfl
  | m + 1 => by
      dsimp only [clearCol0]
      by_cases hm : m + 1 < k + 1
      . simp only [hm, dite_true]
        have hne : Ne (Fin.mk (m + 1) hm : Fin (k + 1)) (Fin.mk 0 (Nat.succ_pos k)) :=
          fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega
        rw [altRow_add_mul K hf _ hne, clearCol0_alt K hf A m]
      . simp only [hm, dite_false]; exact clearCol0_alt K hf A m

private theorem clearCol0_spec {F : Type} (K : FieldOps F) {k : Nat}
    (A : Mat F (k + 1) (k + 1)) (h00 : A (Fin.mk 0 (Nat.succ_pos k)) (Fin.mk 0 (Nat.succ_pos k)) = K.one) :
    forall m : Nat,
      rowVec (clearCol0 K A m) (Fin.mk 0 (Nat.succ_pos k)) = rowVec A (Fin.mk 0 (Nat.succ_pos k)) /\
      forall i : Fin (k + 1), 0 < i.val -> i.val <= m -> clearCol0 K A m i (Fin.mk 0 (Nat.succ_pos k)) = K.zero
  | 0 => And.intro rfl (fun _ h1 h2 => by omega)
  | m + 1 => by
      have ih := clearCol0_spec K A h00 m
      dsimp only [clearCol0]
      by_cases hm : m + 1 < k + 1
      . simp only [hm, dite_true]
        have hne0 : Ne (Fin.mk 0 (Nat.succ_pos k) : Fin (k + 1)) (Fin.mk (m + 1) hm) :=
          fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega
        refine And.intro ?_ ?_
        . funext j; dsimp only [rowVec, replaceRow]; simp only [hne0, ite_false]
          exact congrFun ih.1 j
        . intro i hi1 hi2
          by_cases him : i.val = m + 1
          . have hif : i = Fin.mk (m + 1) hm := Fin.ext him
            rw [hif]; dsimp only [replaceRow, vecAdd, vecScale, rowVec]
            have h0 : clearCol0 K A m (Fin.mk 0 (Nat.succ_pos k)) (Fin.mk 0 (Nat.succ_pos k)) = K.one :=
              (congrFun ih.1 (Fin.mk 0 (Nat.succ_pos k))).trans h00
            simp only [ite_true, h0, K.mul_one, K.add_neg]
          . have hne : Ne i (Fin.mk (m + 1) hm) := fun h => him (congrArg Fin.val h)
            dsimp only [replaceRow]; simp only [hne, ite_false]
            exact ih.2 i hi1 (by omega)
      . simp only [hm, dite_false]
        exact And.intro ih.1 (fun i hi1 hi2 => ih.2 i hi1 (by omega))

private theorem borderMat_id_eq {F : Type} (K : FieldOps F) {k : Nat}
    {f : Mat F (k + 1) (k + 1) -> F} (hf : IsAltRowMultilin K f)
    (topRow : Fin (k + 1) -> F) (h0 : topRow (Fin.mk 0 (Nat.succ_pos k)) = K.one) :
    f (borderMat K topRow (matId K k)) = f (matId K (k + 1)) := by
  let M := borderMat K topRow (matId K k)
  let r0 : Fin (k + 1) := Fin.mk 0 (Nat.succ_pos k)
  let tailRows : List (Fin (k + 1)) := (List.finRange k).map Fin.succ
  have hnot0 : Not (Membership.mem tailRows r0) := by
    intro h
    let (Exists.intro j (And.intro _ hj)) := List.mem_map.mp h
    have hv := congrArg Fin.val hj; dsimp only [r0, Fin.succ] at hv; omega
  let w : Fin (k + 1) -> F := padZeroVec K (fun j => K.neg (topRow j.succ))
  have hw_span : InSpan K (tailRows.map (rowVec M)) w := by
    have hlen : (tailRows.map (rowVec M)).length = k := by simp only [tailRows, List.length_map, List.length_finRange]
    have hcoeff : w = fun j => sumFin K (tailRows.map (rowVec M)).length
        (fun t => K.mul (K.neg (topRow (Fin.mk (t.val + 1) (by omega))))
          ((tailRows.map (rowVec M)).get t j)) := by
      funext j
      rw [sumFin_map_len K tailRows (rowVec M)
        (fun t u => K.mul (K.neg (topRow (Fin.mk (t.val + 1) (by
          have ht := t.isLt; simp only [tailRows, List.length_map, List.length_finRange] at ht; omega)))) (u j))]
      rw [sumFin_map_len K (List.finRange k) Fin.succ
        (fun t r => K.mul (K.neg (topRow (Fin.mk (t.val + 1) (by
          have ht := Nat.lt_of_lt_of_eq t.isLt List.length_finRange; omega)))) (rowVec M r j))]
      have hlen2 : (List.finRange k).length = k := List.length_finRange
      have hbij := sumFin_bij K
        (fun t : Fin (List.finRange k).length => Fin.mk t.val (Nat.lt_of_lt_of_eq t.isLt hlen2))
        (fun t : Fin k => Fin.mk t.val (Nat.lt_of_lt_of_eq t.isLt hlen2.symm))
        (fun _ => Fin.ext rfl) (fun _ => Fin.ext rfl)
        (fun t : Fin k => K.mul (K.neg (topRow t.succ)) (M t.succ j))
      have hrew : sumFin K (List.finRange k).length
          (fun t => K.mul (K.neg (topRow (Fin.mk (t.val + 1) (by
            have ht := Nat.lt_of_lt_of_eq t.isLt List.length_finRange; omega))))
            (rowVec M ((List.finRange k).get t).succ j)) =
          sumFin K k (fun t : Fin k => K.mul (K.neg (topRow t.succ)) (M t.succ j)) := by
        rw [<- hbij]
        exact sumFin_congr K (fun t => by
          have hg : (List.finRange k).get t = Fin.mk t.val (Nat.lt_of_lt_of_eq t.isLt hlen2) := by
            apply Fin.ext; simp only [List.get_eq_getElem, List.getElem_finRange, Fin.val_cast]
          rw [hg]; rfl)
      rw [hrew]
      cases j with
        | mk jv hjv =>
            cases jv with
            | zero =>
                dsimp only [w, padZeroVec]
                exact (sumFin_eq_zero K k _ (fun t => by dsimp only [M, borderMat, Fin.succ]; exact K.mul_zero _)).symm
            | succ j' =>
                dsimp only [w, padZeroVec]
                rw [sumFin_single K (Fin.mk j' (Nat.lt_of_succ_lt_succ hjv))]
                . dsimp only [M, borderMat, matId, Fin.succ]; simp only [ite_true, K.mul_one]
                . intro t ht
                  dsimp only [M, borderMat, matId, Fin.succ]; simp only [ht, ite_false, K.mul_zero]
    rw [hcoeff]; exact sumFin_inSpan K _ _
  have h1 := altRow_add_inSpan K hf M r0 tailRows hnot0 w hw_span
  rw [<- h1]
  have heq : replaceRow M r0 (vecAdd K (rowVec M r0) w) = matId K (k + 1) := by
    funext i j
    cases i with
    | mk iv hiv =>
        cases iv with
        | zero =>
            dsimp only [replaceRow, r0, vecAdd, rowVec, M, borderMat, w, padZeroVec, matId]
            simp only [ite_true]
            cases j with
            | mk jv hjv =>
                cases jv with
                | zero => simp only [ite_true, h0, K.add_zero]
                | succ j' =>
                    have hne : Ne (Fin.mk 0 hiv : Fin (k + 1)) (Fin.mk (j' + 1) hjv) :=
                      fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega
                    simp only [hne, ite_false, Fin.succ, K.add_neg]
        | succ i' =>
            have hne : Ne (Fin.mk (i' + 1) hiv : Fin (k + 1)) r0 :=
              fun h => by have hv := congrArg Fin.val h; dsimp only [r0] at hv; omega
            dsimp only [replaceRow, M, borderMat, matId]; simp only [hne, ite_false]
            cases j with
            | mk jv hjv =>
                cases jv with
                | zero =>
                    have hne2 : Ne (Fin.mk (i' + 1) hiv : Fin (k + 1)) (Fin.mk 0 hjv) :=
                      fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega
                    simp only [hne2, ite_false]
                | succ j' =>
                    by_cases hij : i' = j'
                    . subst hij; simp only [ite_true]
                    . have hne1 : Ne (Fin.mk i' (Nat.lt_of_succ_lt_succ hiv) : Fin k)
                          (Fin.mk j' (Nat.lt_of_succ_lt_succ hjv)) :=
                        fun h => hij (congrArg Fin.val h)
                      have hne2 : Ne (Fin.mk (i' + 1) hiv : Fin (k + 1)) (Fin.mk (j' + 1) hjv) :=
                        fun h => hij (by have hv := congrArg Fin.val h; dsimp only at hv; omega)
                      simp only [hne1, hne2, ite_false]
  rw [heq]

/-- Uniqueness of alternating row-multilinear forms: `f A = det A * f I`. -/
theorem altRowMultilin_eq_det_mul_id {F : Type} (K : FieldOps F) :
    forall (k : Nat) (f : Mat F k k -> F) (A : Mat F k k),
      IsAltRowMultilin K f -> f A = K.mul (matDet K A) (f (matId K k))
  | 0, f, A, _ => by
      have h : A = matId K 0 := funext fun i => Fin.elim0 i
      rw [h, matDet_id, K.one_mul]
  | k + 1, f, A, hf => by
      letI := K.decEq
      let r0 : Fin (k + 1) := Fin.mk 0 (Nat.succ_pos k)
      by_cases hcol0 : forall i : Fin (k + 1), A i r0 = K.zero
      . have hdet0 : matDet K A = K.zero := by
          dsimp only [matDet]
          exact sumFin_eq_zero K (k + 1) _ (fun i => by rw [hcol0 i, K.zero_mul, K.mul_zero])
        rw [hdet0, K.zero_mul]
        let tailStd : List (Fin (k + 1) -> F) :=
          (List.finRange k).map (fun j => stdBasisVec K (k + 1) j.succ)
        have hrow_in : forall i : Fin (k + 1), InSpan K tailStd (rowVec A i) := by
          intro i
          have hlen : tailStd.length = k := by simp only [tailStd, List.length_map, List.length_finRange]
          have hv : rowVec A i = fun j => sumFin K tailStd.length
              (fun t => K.mul (A i (Fin.mk (t.val + 1) (by omega))) (tailStd.get t j)) := by
            funext j
            rw [sumFin_map_len K (List.finRange k) (fun j => stdBasisVec K (k + 1) j.succ)
              (fun t u => K.mul (A i (Fin.mk (t.val + 1) (by
                have ht := Nat.lt_of_lt_of_eq t.isLt List.length_finRange; omega))) (u j))]
            have hlen2 : (List.finRange k).length = k := List.length_finRange
            have hbij := sumFin_bij K
              (fun t : Fin (List.finRange k).length => Fin.mk t.val (Nat.lt_of_lt_of_eq t.isLt hlen2))
              (fun t : Fin k => Fin.mk t.val (Nat.lt_of_lt_of_eq t.isLt hlen2.symm))
              (fun _ => Fin.ext rfl) (fun _ => Fin.ext rfl)
              (fun t : Fin k => K.mul (A i t.succ) (stdBasisVec K (k + 1) t.succ j))
            have hrew : sumFin K (List.finRange k).length
                (fun t => K.mul (A i (Fin.mk (t.val + 1) (by
                  have ht := Nat.lt_of_lt_of_eq t.isLt List.length_finRange; omega)))
                  (stdBasisVec K (k + 1) ((List.finRange k).get t).succ j)) =
                sumFin K k (fun t : Fin k => K.mul (A i t.succ) (stdBasisVec K (k + 1) t.succ j)) := by
              rw [<- hbij]
              exact sumFin_congr K (fun t => by
                have hg : (List.finRange k).get t = Fin.mk t.val (Nat.lt_of_lt_of_eq t.isLt hlen2) := by
                  apply Fin.ext; simp only [List.get_eq_getElem, List.getElem_finRange, Fin.val_cast]
                rw [hg]; rfl)
            rw [hrew]
            cases j with
            | mk jv hjv =>
                cases jv with
                | zero =>
                    dsimp only [rowVec]; rw [hcol0 i]
                    exact (sumFin_eq_zero K k _ (fun t => by
                      dsimp only [stdBasisVec, Fin.succ]
                      have hne : Ne (Fin.mk 0 hjv : Fin (k + 1)) (Fin.mk (t.val + 1) (by omega)) :=
                        fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega
                      simp only [hne, ite_false, K.mul_zero])).symm
                | succ j' =>
                    dsimp only [rowVec]
                    rw [sumFin_single K (Fin.mk j' (Nat.lt_of_succ_lt_succ hjv))]
                    . dsimp only [stdBasisVec, Fin.succ]; simp only [ite_true, K.mul_one]
                    . intro t ht
                      dsimp only [stdBasisVec, Fin.succ]
                      have hne : Ne (Fin.mk (j' + 1) hjv : Fin (k + 1)) (Fin.mk (t.val + 1) (by omega)) :=
                        fun h => ht (Fin.ext (by
                          have hv := congrArg Fin.val h; dsimp only at hv; dsimp only; omega))
                      simp only [hne, ite_false, K.mul_zero]
          rw [hv]; exact sumFin_inSpan K tailStd _
        have hnot_li : Not (LinIndep K ((List.finRange (k + 1)).map (rowVec A))) := by
          intro hli
          have hle := steinitz_le K _ tailStd hli (fun v hv => by
            let (Exists.intro i (And.intro _ hi)) := List.mem_map.mp hv; subst hi
            exact hrow_in i)
          simp only [tailStd, List.length_map, List.length_finRange] at hle; omega
        let (Exists.intro r (And.intro _ hdep)) :=
          exists_dep_row_of_not_linIndep K A (List.finRange (k + 1)) (List.nodup_finRange _) hnot_li
        exact altRow_eq_zero_of_row_dep K hf A r hdep
      . have hex : exists r : Fin (k + 1), Ne (A r r0) K.zero := by
          cases hfnd : (List.finRange (k + 1)).find? (fun i => !(A i r0 == K.zero)) with
          | some r =>
              have hsat := List.find?_some hfnd
              simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at hsat
              exact Exists.intro r hsat
          | none =>
              exfalso; apply hcol0; intro i
              have hfa := List.find?_eq_none.mp hfnd i (List.mem_finRange i)
              simp only [Bool.not_eq_true', beq_eq_false_iff_ne, Classical.not_not] at hfa
              exact hfa
        let (Exists.intro r hr) := hex
        let A1 : Mat F (k + 1) (k + 1) := if r = r0 then A else swapRows A r0 r
        have hA1_00 : Ne (A1 r0 r0) K.zero := by
          dsimp only [A1]
          by_cases hrr0 : r = r0
          . subst hrr0; simp only [ite_true]; exact hr
          . simp only [hrr0, ite_false, swapRows, ite_true]; exact hr
        have hA1_f : forall (g : Mat F (k + 1) (k + 1) -> F), IsAltRowMultilin K g ->
            g A = if r = r0 then g A1 else K.neg (g A1) := by
          intro g hg; dsimp only [A1]
          by_cases hrr0 : r = r0
          . simp only [hrr0, ite_true]
          . simp only [hrr0, ite_false]; rw [altRow_swap K hg A (Ne.symm hrr0), K.neg_neg]
        let c := A1 r0 r0
        let A2 := replaceRow A1 r0 (vecScale K (K.inv c) (rowVec A1 r0))
        have hA2_00 : A2 r0 r0 = K.one := by
          dsimp only [A2, replaceRow, vecScale, rowVec, c]; simp only [ite_true, K.inv_mul hA1_00]
        have hA2_f : forall (g : Mat F (k + 1) (k + 1) -> F), IsAltRowMultilin K g ->
            g A1 = K.mul c (g A2) := by
          intro g hg; dsimp only [A2]
          rw [hg.row_scale, replaceRow_self, <- K.mul_assoc, K.mul_inv c hA1_00, K.one_mul]
        let A3 := clearCol0 K A2 k
        have hA3_spec := clearCol0_spec K A2 hA2_00 k
        have hA3_00 : A3 r0 r0 = K.one := (congrFun hA3_spec.1 r0).trans hA2_00
        have hA3_border : A3 = borderMat K (rowVec A3 r0) (matMinor A3 r0 r0) := by
          funext i j
          cases i with
          | mk iv hiv =>
              cases iv with
              | zero => rfl
              | succ i' =>
                  cases j with
                  | mk jv hjv =>
                      cases jv with
                      | zero => exact hA3_spec.2 (Fin.mk (i' + 1) hiv) (Nat.succ_pos i') (by omega)
                      | succ j' =>
                          dsimp only [borderMat, matMinor, submatrix]
                          rw [finSuccAbove_ge (by dsimp only [r0]; omega),
                            finSuccAbove_ge (by dsimp only [r0]; omega)]
        let g : Mat F k k -> F := fun M => f (borderMat K (rowVec A3 r0) M)
        have hg_alt : IsAltRowMultilin K g := by
          refine { row_add := ?_, row_scale := ?_, row_alt := ?_ }
          . intro M p u v; dsimp only [g]
            rw [borderMat_replaceRow, borderMat_replaceRow, borderMat_replaceRow]
            have hadd : padZeroVec K (vecAdd K u v) = vecAdd K (padZeroVec K u) (padZeroVec K v) := by
              funext j; cases j with
              | mk jv hjv =>
                  cases jv with
                  | zero => dsimp only [padZeroVec, vecAdd]; rw [K.zero_add]
                  | succ j' => rfl
            rw [hadd, hf.row_add]
          . intro M p sc u; dsimp only [g]
            rw [borderMat_replaceRow, borderMat_replaceRow]
            have hsc : padZeroVec K (vecScale K sc u) = vecScale K sc (padZeroVec K u) := by
              funext j; cases j with
              | mk jv hjv =>
                  cases jv with
                  | zero => dsimp only [padZeroVec, vecScale]; rw [K.mul_zero]
                  | succ j' => rfl
            rw [hsc, hf.row_scale]
          . intro M p q hne hrow
            apply hf.row_alt _ p.succ q.succ
              (fun h => hne (Fin.ext (by have hv := congrArg Fin.val h; dsimp only [Fin.succ] at hv; omega)))
            funext j; cases j with
            | mk jv hjv =>
                cases jv with
                | zero => rfl
                | succ j' => exact congrFun hrow (Fin.mk j' (Nat.lt_of_succ_lt_succ hjv))
        have hfA3 : f A3 = K.mul (matDet K (matMinor A3 r0 r0)) (f (matId K (k + 1))) := by
          have h1 := altRowMultilin_eq_det_mul_id K k g (matMinor A3 r0 r0) hg_alt
          dsimp only [g] at h1
          rw [<- hA3_border, borderMat_id_eq K hf (rowVec A3 r0) hA3_00] at h1; exact h1
        have hdetA3 : matDet K A3 = matDet K (matMinor A3 r0 r0) := by
          dsimp only [matDet]
          rw [sumFin_single K r0]
          . change K.mul (signPow K 0) (K.mul (A3 r0 r0) (matDet K (matMinor A3 r0 r0))) = _
            rw [hA3_00]; dsimp only [signPow]; simp only [Nat.zero_mod, ite_true, K.one_mul]
          . intro i hi
            have hipos : 0 < i.val := by
              cases hi' : i.val with
              | zero => exact False.elim (hi (Fin.ext hi'))
              | succ _ => exact Nat.succ_pos _
            have hz : A3 i (Fin.mk 0 (Nat.succ_pos k)) = K.zero := hA3_spec.2 i hipos (by omega)
            rw [hz, K.zero_mul, K.mul_zero]
        have hdet_alt := matDet_isAltRowMultilin K (k + 1)
        rw [hA1_f f hf, hA1_f (matDet K) hdet_alt, hA2_f f hf, hA2_f (matDet K) hdet_alt,
          <- clearCol0_alt K hf A2 k, <- clearCol0_alt K hdet_alt A2 k]
        change (if r = r0 then K.mul c (f A3) else K.neg (K.mul c (f A3))) =
          K.mul (if r = r0 then K.mul c (matDet K A3) else K.neg (K.mul c (matDet K A3))) (f (matId K (k + 1)))
        rw [hfA3, hdetA3]
        by_cases hrr0 : r = r0
        . simp only [hrr0, ite_true, K.mul_assoc]
        . simp only [hrr0, ite_false, K.neg_mul, K.mul_assoc]

/-- Determinant is multiplicative: `det (A * B) = det A * det B`. -/
theorem matDet_mul {F : Type} (K : FieldOps F) {k : Nat} (A B : Mat F k k) :
    matDet K (matMul K A B) = K.mul (matDet K A) (matDet K B) := by
  let f : Mat F k k -> F := fun M => matDet K (matMul K M B)
  have hf : IsAltRowMultilin K f := by
    have hdet := matDet_isAltRowMultilin K k
    have hmul : forall (M : Mat F k k) (r : Fin k) (w : Fin k -> F),
        matMul K (replaceRow M r w) B =
          replaceRow (matMul K M B) r (fun j => sumFin K k (fun s => K.mul (w s) (B s j))) := by
      intro M r w; funext i j; dsimp only [matMul, replaceRow]
      by_cases hir : i = r <;> simp only [hir, ite_true, ite_false]
    refine { row_add := ?_, row_scale := ?_, row_alt := ?_ }
    . intro M r u v; dsimp only [f]; rw [hmul, hmul, hmul]
      have hadd : (fun j => sumFin K k (fun s => K.mul (vecAdd K u v s) (B s j))) =
          vecAdd K (fun j => sumFin K k (fun s => K.mul (u s) (B s j)))
            (fun j => sumFin K k (fun s => K.mul (v s) (B s j))) := by
        funext j; dsimp only [vecAdd]; rw [<- sumFin_add]
        exact sumFin_congr K (fun s => K.right_distrib (u s) (v s) (B s j))
      rw [hadd, hdet.row_add]
    . intro M r c u; dsimp only [f]; rw [hmul, hmul]
      have hsc : (fun j => sumFin K k (fun s => K.mul (vecScale K c u s) (B s j))) =
          vecScale K c (fun j => sumFin K k (fun s => K.mul (u s) (B s j))) := by
        funext j; dsimp only [vecScale]; rw [sumFin_mul_left]
        exact sumFin_congr K (fun s => K.mul_assoc c (u s) (B s j))
      rw [hsc, hdet.row_scale]
    . intro M r s hne hrow
      apply hdet.row_alt _ r s hne
      funext j; dsimp only [rowVec, matMul]
      exact sumFin_congr K (fun t => by
        have h := congrFun hrow t; dsimp only [rowVec] at h; rw [h])
  have h := altRowMultilin_eq_det_mul_id K k f A hf
  dsimp only [f] at h; rw [matId_mul] at h; exact h

/-- `IsInvertible K A <-> matDet K A /= 0`. -/
theorem isInvertible_iff_matDet_ne_zero {F : Type} (K : FieldOps F) {k : Nat} (A : Mat F k k) :
    IsInvertible K A <-> Ne (matDet K A) K.zero := by
  constructor
  . intro (Exists.intro Ainv (And.intro hAAinv _)) hz
    have h1 := congrArg (matDet K) hAAinv
    rw [matDet_mul, hz, K.zero_mul, matDet_id] at h1
    exact K.zero_ne_one h1
  . intro hnz
    apply isInvertible_of_matRank_eq K
    have hle := matRank_le_cols K A
    by_cases heq : matRank K A = k
    . exact heq
    . exfalso
      have hrow_not_li : Not (LinIndep K ((List.finRange k).map (rowVec A))) := by
        intro hli
        have htrk : matRank K (matTranspose A) = k := by
          have h1 := linIndep_cols_length_le_matRank K (matTranspose A) (List.finRange k) hli
          have h2 := matRank_le_cols K (matTranspose A)
          rw [List.length_finRange] at h1; omega
        have hinv : IsInvertible K A := by
          have h := isInvertible_transpose K (isInvertible_of_matRank_eq K htrk)
          rw [matTranspose_transpose] at h; exact h
        let (Exists.intro Ainv (And.intro hAAinv _)) := hinv
        have h1 := matRank_mul_le_left K A Ainv
        rw [hAAinv] at h1
        have hid_rk : matRank K (matId K k) = k := by
          have haux : forall (L : List (Fin k)), L.Nodup -> LinIndep K (L.map (colVec (matId K k))) := by
            intro L
            induction L with
            | nil => intro _; exact LinIndep.nil
            | cons x xs ih =>
                intro hnd; rw [List.nodup_cons] at hnd
                refine LinIndep.cons _ _ ?_ (ih hnd.2)
                intro hsp
                let (Exists.intro c hc) := inSpan_exists_coeffs K (xs.map (colVec (matId K k))) _ hsp
                have hx := hc x; dsimp only [colVec, matId] at hx; simp only [ite_true] at hx
                have hz : sumFin K (xs.map (colVec (matId K k))).length
                    (fun t => K.mul (c t) ((xs.map (colVec (matId K k))).get t x)) = K.zero := by
                  rw [sumFin_map_len K xs (colVec (matId K k))
                    (fun t u => K.mul (c (Fin.mk t.val (by simp))) (u x))]
                  apply sumFin_eq_zero K; intro t
                  have hne : Ne x (xs.get t) := fun h => by rw [h] at hnd; exact hnd.1 (List.get_mem xs t)
                  dsimp only [colVec, matId]; simp only [hne, ite_false, K.mul_zero]
                rw [hz] at hx; exact K.zero_ne_one hx.symm
          have hle1 := linIndep_cols_length_le_matRank K (matId K k) (List.finRange k)
            (haux (List.finRange k) (List.nodup_finRange k))
          have hle2 := matRank_le_cols K (matId K k)
          rw [List.length_finRange] at hle1; omega
        rw [hid_rk] at h1; omega
      let (Exists.intro r (And.intro _ hdep)) :=
        exists_dep_row_of_not_linIndep K A (List.finRange k) (List.nodup_finRange k) hrow_not_li
      exact hnz (altRow_eq_zero_of_row_dep K (matDet_isAltRowMultilin K k) A r hdep)

/-- Symmetry of iterated deletion `finSuccAbove` for `i < j`. -/
private theorem finSuccAbove_comm_lt {k : Nat} {i j : Fin (k + 2)} (hlt : i.val < j.val)
    (t : Fin k) :
    finSuccAbove i (finSuccAbove (Fin.mk (j.val - 1) (by omega)) t) =
      finSuccAbove j (finSuccAbove (Fin.mk i.val (by omega)) t) := by
  apply Fin.ext
  by_cases h1 : t.val < i.val
  . have h2 : t.val < j.val - 1 := by omega
    have ha : finSuccAbove (Fin.mk (j.val - 1) (by omega)) t = Fin.mk t.val (by omega) :=
      finSuccAbove_lt (v := Fin.mk (j.val - 1) (by omega)) h2
    have hb : finSuccAbove (Fin.mk i.val (by omega)) t = Fin.mk t.val (by omega) :=
      finSuccAbove_lt (v := Fin.mk i.val (by omega)) h1
    rw [ha, hb, finSuccAbove_lt (by dsimp only; omega), finSuccAbove_lt (by dsimp only; omega)]
  . by_cases h2 : t.val < j.val - 1
    . have ha : finSuccAbove (Fin.mk (j.val - 1) (by omega)) t = Fin.mk t.val (by omega) :=
        finSuccAbove_lt (v := Fin.mk (j.val - 1) (by omega)) h2
      have hb : finSuccAbove (Fin.mk i.val (by omega)) t = Fin.mk (t.val + 1) (by omega) :=
        finSuccAbove_ge (v := Fin.mk i.val (by omega)) h1
      rw [ha, hb, finSuccAbove_ge (by dsimp only; omega), finSuccAbove_lt (by dsimp only; omega)]
    . have ha : finSuccAbove (Fin.mk (j.val - 1) (by omega)) t = Fin.mk (t.val + 1) (by omega) :=
        finSuccAbove_ge (v := Fin.mk (j.val - 1) (by omega)) h2
      have hb : finSuccAbove (Fin.mk i.val (by omega)) t = Fin.mk (t.val + 1) (by omega) :=
        finSuccAbove_ge (v := Fin.mk i.val (by omega)) h1
      rw [ha, hb, finSuccAbove_ge (by dsimp only; omega), finSuccAbove_ge (by dsimp only; omega)]

/-- `fun M => matDet K (matTranspose M)` is alternating and row-multilinear (`matDet` is column-alt-multilin). -/
private theorem matDet_transpose_isAltRowMultilin {F : Type} (K : FieldOps F) :
    forall k : Nat, IsAltRowMultilin K (fun M : Mat F k k => matDet K (matTranspose M))
  | 0 => {
      row_add := fun _ r _ _ => Fin.elim0 r
      row_scale := fun _ r _ _ => Fin.elim0 r
      row_alt := fun _ r _ _ _ => Fin.elim0 r
    }
  | k + 1 => by
      have ih := matDet_transpose_isAltRowMultilin K k
      let c0 : Fin (k + 1) := Fin.mk 0 (Nat.succ_pos k)
      have hmin_rep0 : forall (A : Mat F (k + 1) (k + 1)) (i : Fin (k + 1)) (w : Fin (k + 1) -> F),
          matMinor (matTranspose (replaceRow A c0 w)) i c0 = matMinor (matTranspose A) i c0 := by
        intro A i w; funext a b; dsimp only [matMinor, submatrix, matTranspose, replaceRow]
        simp only [finSuccAbove_ne c0 b, ite_false]
      have hmin_repS : forall (A : Mat F (k + 1) (k + 1)) (i : Fin (k + 1)) (r' : Fin k) (w : Fin (k + 1) -> F),
          matTranspose (matMinor (matTranspose (replaceRow A r'.succ w)) i c0) =
            replaceRow (matTranspose (matMinor (matTranspose A) i c0)) r' (fun a => w (finSuccAbove i a)) := by
        intro A i r' w; funext b a; dsimp only [matTranspose, matMinor, submatrix, replaceRow]
        have hf : finSuccAbove c0 b = b.succ := by
          apply Fin.ext; rw [finSuccAbove_ge (by dsimp only [c0]; omega)]; rfl
        rw [hf]
        by_cases hb : b = r'
        . subst hb; simp only [ite_true]
        . have hne : Ne b.succ r'.succ :=
            fun h => hb (Fin.ext (by have hv := congrArg Fin.val h; dsimp only [Fin.succ] at hv; omega))
          simp only [hb, hne, ite_false]
      refine { row_add := ?_, row_scale := ?_, row_alt := ?_ }
      . intro A r u v; dsimp only [matDet]; rw [<- sumFin_add]
        cases r with
        | mk rv hrv =>
            cases rv with
            | zero =>
                apply sumFin_congr K; intro i
                have hr0 : (Fin.mk 0 hrv : Fin (k + 1)) = c0 := rfl
                rw [hr0, hmin_rep0, hmin_rep0, hmin_rep0]
                dsimp only [matTranspose, replaceRow, vecAdd]
                simp only [ite_true, K.right_distrib, K.left_distrib]
            | succ r' =>
                let rf : Fin k := Fin.mk r' (Nat.lt_of_succ_lt_succ hrv)
                have hrf : (Fin.mk (r' + 1) hrv : Fin (k + 1)) = rf.succ := rfl
                have hne : Ne c0 rf.succ :=
                  fun h => by have hv := congrArg Fin.val h; dsimp only [c0, Fin.succ] at hv; omega
                apply sumFin_congr K; intro i
                rw [hrf]
                have h1 := hmin_repS A i rf (vecAdd K u v)
                have h2 := hmin_repS A i rf u
                have h3 := hmin_repS A i rf v
                have hm1 : matMinor (matTranspose (replaceRow A rf.succ (vecAdd K u v))) i c0 =
                    matTranspose (replaceRow (matTranspose (matMinor (matTranspose A) i c0)) rf
                      (vecAdd K (fun a => u (finSuccAbove i a)) (fun a => v (finSuccAbove i a)))) := by
                  rw [<- matTranspose_transpose
                    (matMinor (matTranspose (replaceRow A rf.succ (vecAdd K u v))) i c0), h1]
                  rfl
                have hm2 : matMinor (matTranspose (replaceRow A rf.succ u)) i c0 =
                    matTranspose (replaceRow (matTranspose (matMinor (matTranspose A) i c0)) rf
                      (fun a => u (finSuccAbove i a))) := by
                  rw [<- matTranspose_transpose (matMinor (matTranspose (replaceRow A rf.succ u)) i c0), h2]
                have hm3 : matMinor (matTranspose (replaceRow A rf.succ v)) i c0 =
                    matTranspose (replaceRow (matTranspose (matMinor (matTranspose A) i c0)) rf
                      (fun a => v (finSuccAbove i a))) := by
                  rw [<- matTranspose_transpose (matMinor (matTranspose (replaceRow A rf.succ v)) i c0), h3]
                rw [hm1, hm2, hm3, ih.row_add]
                have hent : forall w : Fin (k + 1) -> F,
                    matTranspose (replaceRow A rf.succ w) i (Fin.mk 0 (Nat.succ_pos k)) = A c0 i := by
                  intro w; change (if c0 = rf.succ then w i else A c0 i) = A c0 i
                  simp only [hne, ite_false]
                rw [hent, hent, hent, K.left_distrib, K.left_distrib]
      . intro A r c u; dsimp only [matDet]; rw [sumFin_mul_left]
        cases r with
        | mk rv hrv =>
            cases rv with
            | zero =>
                apply sumFin_congr K; intro i
                have hr0 : (Fin.mk 0 hrv : Fin (k + 1)) = c0 := rfl
                rw [hr0, hmin_rep0, hmin_rep0]
                dsimp only [matTranspose, replaceRow, vecScale]; simp only [ite_true]
                rw [<- K.mul_assoc, <- K.mul_assoc, K.mul_comm (signPow K i.val) c, K.mul_assoc, K.mul_assoc]
            | succ r' =>
                let rf : Fin k := Fin.mk r' (Nat.lt_of_succ_lt_succ hrv)
                have hrf : (Fin.mk (r' + 1) hrv : Fin (k + 1)) = rf.succ := rfl
                have hne : Ne c0 rf.succ :=
                  fun h => by have hv := congrArg Fin.val h; dsimp only [c0, Fin.succ] at hv; omega
                apply sumFin_congr K; intro i
                rw [hrf]
                have h1 := hmin_repS A i rf (vecScale K c u)
                have h2 := hmin_repS A i rf u
                have hm1 : matMinor (matTranspose (replaceRow A rf.succ (vecScale K c u))) i c0 =
                    matTranspose (replaceRow (matTranspose (matMinor (matTranspose A) i c0)) rf
                      (vecScale K c (fun a => u (finSuccAbove i a)))) := by
                  rw [<- matTranspose_transpose
                    (matMinor (matTranspose (replaceRow A rf.succ (vecScale K c u))) i c0), h1]
                  rfl
                have hm2 : matMinor (matTranspose (replaceRow A rf.succ u)) i c0 =
                    matTranspose (replaceRow (matTranspose (matMinor (matTranspose A) i c0)) rf
                      (fun a => u (finSuccAbove i a))) := by
                  rw [<- matTranspose_transpose (matMinor (matTranspose (replaceRow A rf.succ u)) i c0), h2]
                rw [hm1, hm2, ih.row_scale]
                have hent : forall w : Fin (k + 1) -> F,
                    matTranspose (replaceRow A rf.succ w) i (Fin.mk 0 (Nat.succ_pos k)) = A c0 i := by
                  intro w; change (if c0 = rf.succ then w i else A c0 i) = A c0 i
                  simp only [hne, ite_false]
                rw [hent, hent, <- K.mul_assoc (A c0 i), K.mul_comm (A c0 i) c,
                  K.mul_assoc c, <- K.mul_assoc (signPow K i.val),
                  K.mul_comm (signPow K i.val) c, K.mul_assoc]
      . intro A r s hne hrow
        have haux : forall (r s : Fin (k + 1)), r.val < s.val -> rowVec A r = rowVec A s ->
            matDet K (matTranspose A) = K.zero := by
          intro r s hlt hreq
          cases r with
          | mk rv hrv =>
              cases rv with
              | succ r' =>
                  cases s with
                  | mk sv hsv =>
                      cases sv with
                      | zero => dsimp only at hlt; omega
                      | succ s' =>
                          dsimp only [matDet]
                          apply sumFin_eq_zero K; intro i
                          have hz : matDet K (matMinor (matTranspose A) i c0) = K.zero := by
                            have htr : matMinor (matTranspose A) i c0 =
                                matTranspose (matTranspose (matMinor (matTranspose A) i c0)) := rfl
                            rw [htr]
                            apply ih.row_alt _ (Fin.mk r' (Nat.lt_of_succ_lt_succ hrv))
                              (Fin.mk s' (Nat.lt_of_succ_lt_succ hsv))
                              (fun h => by
                                have hv := congrArg Fin.val h; dsimp only at hv hlt; omega)
                            funext a; dsimp only [rowVec, matTranspose, matMinor, submatrix]
                            rw [finSuccAbove_ge (v := c0) (by dsimp only [c0]; omega),
                              finSuccAbove_ge (v := c0) (by dsimp only [c0]; omega)]
                            have h := congrFun hreq (finSuccAbove i a)
                            dsimp only [rowVec] at h; exact h
                          rw [hz, K.mul_zero, K.mul_zero]
              | zero =>
                  -- `r = 0 < s`, so `k >= 1`; write `k = k' + 1`.
                  cases k with
                  | zero => omega
                  | succ k' =>
                      have hbase : forall (M : Mat F (k' + 2) (k' + 2)),
                          rowVec M (Fin.mk 0 (Nat.succ_pos _)) = rowVec M (Fin.mk 1 (by omega)) ->
                          matDet K (matTranspose M) = K.zero := by
                        intro M hM01
                        let c0' : Fin (k' + 2) := Fin.mk 0 (Nat.succ_pos _)
                        let c1' : Fin (k' + 2) := Fin.mk 1 (by omega)
                        let d0 : Fin (k' + 1) := Fin.mk 0 (Nat.succ_pos k')
                        let term : Fin (k' + 2) -> Fin (k' + 2) -> F := fun i j =>
                          if hij : i = j then K.zero
                          else
                            let j' : Fin (k' + 1) :=
                              if hlt_ij : j.val < i.val then Fin.mk j.val (by omega)
                              else Fin.mk (j.val - 1) (by omega)
                            K.mul (signPow K (i.val + j'.val))
                              (K.mul (M c0' i)
                                (K.mul (M c0' j)
                                  (matDet K (matMinor (matMinor (matTranspose M) i c0') j' d0))))
                        have hexp : matDet K (matTranspose M) =
                            sumFin K (k' + 2) (fun i => sumFin K (k' + 2) (fun j => term i j)) := by
                          dsimp only [matDet]
                          apply sumFin_congr K; intro i
                          rw [sumFin_succAbove K i]
                          have hdiag0 : term i i = K.zero := by dsimp only [term]; simp only [dite_true]
                          rw [hdiag0, K.zero_add, sumFin_mul_left, sumFin_mul_left]
                          apply sumFin_congr K; intro j'
                          have hne_ij : Ne i (finSuccAbove i j') := Ne.symm (finSuccAbove_ne i j')
                          dsimp only [term]; simp only [hne_ij, dite_false]
                          have hj'_eq : (if hlt_ij : (finSuccAbove i j').val < i.val then
                              Fin.mk (finSuccAbove i j').val (by omega)
                              else Fin.mk ((finSuccAbove i j').val - 1) (by omega)) = j' := by
                            by_cases h : j'.val < i.val
                            . have hval : (finSuccAbove i j').val = j'.val := congrArg Fin.val (finSuccAbove_lt h)
                              have hlt2 : (finSuccAbove i j').val < i.val := by rw [hval]; exact h
                              simp only [hlt2, dite_true]
                              exact Fin.ext hval
                            . have hval : (finSuccAbove i j').val = j'.val + 1 := congrArg Fin.val (finSuccAbove_ge h)
                              have hn : Not ((finSuccAbove i j').val < i.val) := by rw [hval]; omega
                              simp only [hn, dite_false]
                              exact Fin.ext (by dsimp only; omega)
                          rw [hj'_eq]
                          have hm1 : matMinor (matTranspose M) i c0' j' d0 = M c0' (finSuccAbove i j') := by
                            dsimp only [matMinor, submatrix, matTranspose]
                            have hfc : finSuccAbove c0' d0 = c1' := by
                              apply Fin.ext; rw [finSuccAbove_ge (by dsimp only [c0', d0]; omega)]
                            rw [hfc]; exact (congrFun hM01 (finSuccAbove i j')).symm
                          rw [hm1, signPow_add]
                          dsimp only [matTranspose]
                          rw [<- K.mul_assoc (M c0' i), K.mul_comm (M c0' i) (signPow K j'.val),
                            K.mul_assoc (signPow K j'.val), <- K.mul_assoc (signPow K i.val)]
                        rw [hexp]
                        apply sumFin_skew_eq_zero K (k' + 2) term
                        . intro i; dsimp only [term]; simp only [dite_true]
                        . intro i j
                          by_cases hij : i = j
                          . subst hij; dsimp only [term]; simp only [dite_true, K.neg_zero]
                          . have hji : Ne j i := Ne.symm hij
                            dsimp only [term]; simp only [hij, hji, dite_false]
                            have hskew_lt : forall (a b : Fin (k' + 2)) (hab : a.val < b.val),
                                K.mul (signPow K (a.val + (b.val - 1)))
                                  (K.mul (M c0' a) (K.mul (M c0' b)
                                    (matDet K (matMinor (matMinor (matTranspose M) a c0')
                                      (Fin.mk (b.val - 1) (by omega)) d0)))) =
                                K.neg (K.mul (signPow K (b.val + a.val))
                                  (K.mul (M c0' b) (K.mul (M c0' a)
                                    (matDet K (matMinor (matMinor (matTranspose M) b c0')
                                      (Fin.mk a.val (by have hb := b.isLt; omega)) d0))))) := by
                              intro a b hab
                              have hmin_eq :
                                  matMinor (matMinor (matTranspose M) a c0')
                                    (Fin.mk (b.val - 1) (by omega)) d0 =
                                  matMinor (matMinor (matTranspose M) b c0')
                                    (Fin.mk a.val (by omega)) d0 := by
                                funext u v; dsimp only [matMinor, submatrix]
                                rw [finSuccAbove_comm_lt hab u]
                              rw [hmin_eq]
                              let D := matDet K (matMinor (matMinor (matTranspose M) b c0')
                                (Fin.mk a.val (by have hb := b.isLt; have hlt' := hab; omega)) d0)
                              have hmul_ab : K.mul (M c0' a) (K.mul (M c0' b) D) =
                                  K.mul (M c0' b) (K.mul (M c0' a) D) := by
                                rw [<- K.mul_assoc, K.mul_comm (M c0' a) (M c0' b), K.mul_assoc]
                              change K.mul (signPow K (a.val + (b.val - 1))) (K.mul (M c0' a) (K.mul (M c0' b) D)) =
                                K.neg (K.mul (signPow K (b.val + a.val)) (K.mul (M c0' b) (K.mul (M c0' a) D)))
                              rw [hmul_ab]
                              have hsg : signPow K (a.val + (b.val - 1)) = K.neg (signPow K (b.val + a.val)) := by
                                have hs : a.val + (b.val - 1) + 1 = b.val + a.val := by omega
                                rw [<- hs, signPow_succ, K.neg_neg]
                              rw [hsg, K.neg_mul]
                            by_cases hab : i.val < j.val
                            . have hnot : Not (j.val < i.val) := by omega
                              simp only [hab, hnot, dite_true, dite_false]
                              exact hskew_lt i j hab
                            . have hba : j.val < i.val := by
                                have hnv : Ne i.val j.val := fun h => hij (Fin.ext h)
                                omega
                              simp only [hab, hba, dite_true, dite_false]
                              have h1 := congrArg K.neg (hskew_lt j i hba)
                              rw [K.neg_neg] at h1; exact h1.symm
                      by_cases hs1 : s.val = 1
                      . have hs_eq : s = Fin.mk 1 (by omega) := Fin.ext hs1
                        rw [hs_eq] at hreq
                        exact hbase A hreq
                      . -- Swap rows `1` and `s` of `A` (= columns `1` and `s` of `A^t`) to reduce to `s = 1`.
                        let s1 : Fin (k' + 2) := Fin.mk 1 (by omega)
                        let s' : Fin (k' + 1) := Fin.mk (s.val - 1) (by omega)
                        let d0 : Fin (k' + 1) := Fin.mk 0 (Nat.succ_pos k')
                        have hne_s : Ne d0 s' := fun h => by
                          have hv := congrArg Fin.val h; dsimp only [d0, s'] at hv; omega
                        let A' := swapRows A s1 s
                        have hA'01 : rowVec A' (Fin.mk 0 (Nat.succ_pos _)) = rowVec A' s1 := by
                          funext j; dsimp only [rowVec, A', swapRows]
                          have h0s1 : Ne (Fin.mk 0 (Nat.succ_pos _) : Fin (k' + 2)) s1 :=
                            fun h => by have hv := congrArg Fin.val h; dsimp only [s1] at hv; omega
                          have h0s : Ne (Fin.mk 0 (Nat.succ_pos _) : Fin (k' + 2)) s :=
                            fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega
                          simp only [h0s1, h0s, ite_false, ite_true]
                          exact congrFun hreq j
                        have hA'det : matDet K (matTranspose A') = K.zero := hbase A' hA'01
                        have hrel : matDet K (matTranspose A') = K.neg (matDet K (matTranspose A)) := by
                          change sumList K (List.finRange (k' + 2))
                              (fun i => K.mul (signPow K i.val)
                                (K.mul (matTranspose A' i c0) (matDet K (matMinor (matTranspose A') i c0)))) =
                            K.neg (sumList K (List.finRange (k' + 2))
                              (fun i => K.mul (signPow K i.val)
                                (K.mul (matTranspose A i c0) (matDet K (matMinor (matTranspose A) i c0)))))
                          rw [sumList_neg]
                          apply sumList_congr K; intro i _
                          have h0eq : matTranspose A' i c0 = matTranspose A i c0 := by
                            dsimp only [matTranspose, A', swapRows]
                            have h0s1 : Ne c0 s1 :=
                              fun h => by have hv := congrArg Fin.val h; dsimp only [c0, s1] at hv; omega
                            have h0s : Ne c0 s :=
                              fun h => by have hv := congrArg Fin.val h; dsimp only [c0] at hv; omega
                            simp only [h0s1, h0s, ite_false]
                          have hmin_sw : matTranspose (matMinor (matTranspose A') i c0) =
                              swapRows (matTranspose (matMinor (matTranspose A) i c0)) d0 s' := by
                            funext b a; dsimp only [matTranspose, matMinor, submatrix, A', swapRows]
                            have hfb : finSuccAbove c0 b = b.succ := by
                              apply Fin.ext; rw [finSuccAbove_ge (by dsimp only [c0]; omega)]; rfl
                            have hfd0 : finSuccAbove c0 d0 = s1 := by
                              apply Fin.ext; rw [finSuccAbove_ge (by dsimp only [c0, d0]; omega)]
                            have hfs' : finSuccAbove c0 s' = s := by
                              apply Fin.ext; rw [finSuccAbove_ge (by dsimp only [c0, s']; omega)]
                              dsimp only [s']; omega
                            rw [hfb, hfd0, hfs']
                            by_cases hb0 : b = d0
                            . subst hb0; simp only [ite_true]
                              have hs1eq : d0.succ = s1 := rfl
                              rw [hs1eq]; simp only [ite_true]
                            . by_cases hbs : b = s'
                              . subst hbs
                                have hseq : s'.succ = s := Fin.ext (by dsimp only [Fin.succ, s']; omega)
                                have hss1 : Ne s s1 := fun h => hs1 (congrArg Fin.val h)
                                simp only [hb0, hseq, hss1, ite_false, ite_true]
                              . have h1 : Ne b.succ s1 := fun h =>
                                  hb0 (Fin.ext (by
                                    have hv := congrArg Fin.val h
                                    dsimp only [Fin.succ, s1, d0] at hv |-; omega))
                                have h2 : Ne b.succ s := fun h =>
                                  hbs (Fin.ext (by
                                    have hv := congrArg Fin.val h
                                    dsimp only [Fin.succ, s'] at hv |-; omega))
                                simp only [hb0, hbs, h1, h2, ite_false]
                          have hdet_sw : matDet K (matMinor (matTranspose A') i c0) =
                              K.neg (matDet K (matMinor (matTranspose A) i c0)) := by
                            have h := altRow_swap K ih (matTranspose (matMinor (matTranspose A) i c0)) hne_s
                            rw [<- hmin_sw] at h; exact h
                          rw [h0eq, hdet_sw, K.mul_neg, K.mul_neg]
                        rw [hA'det] at hrel
                        have h := congrArg K.neg hrel
                        rw [K.neg_zero, K.neg_neg] at h; exact h.symm
        by_cases hlt : r.val < s.val
        . exact haux r s hlt hrow
        . have hgt : s.val < r.val := by
            have hnv : Ne r.val s.val := fun h => hne (Fin.ext h)
            omega
          exact haux s r hgt hrow.symm

/-- Determinant of a transposed matrix equals the determinant of the matrix. -/
theorem matDet_transpose {F : Type} (K : FieldOps F) {k : Nat} (A : Mat F k k) :
    matDet K (matTranspose A) = matDet K A := by
  have h := altRowMultilin_eq_det_mul_id K k (fun M => matDet K (matTranspose M)) A
    (matDet_transpose_isAltRowMultilin K k)
  rw [matTranspose_id, matDet_id, K.mul_one] at h
  exact h

/-- Congruence determinant formula: `det (C^t * B * C) = (det C)^2 * det B`. -/
theorem matDet_congruent {F : Type} (K : FieldOps F) {k : Nat} (B C : Mat F k k) :
    matDet K (matMul K (matTranspose C) (matMul K B C)) =
      K.mul (K.mul (matDet K C) (matDet K C)) (matDet K B) := by
  rw [matDet_mul, matDet_mul, matDet_transpose, K.mul_comm (matDet K B) (matDet K C), <- K.mul_assoc]

end PNP.Grout10
