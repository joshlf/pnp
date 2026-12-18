/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.RationalPolyhedronBitSizeCore
import PNP.FMP18TwoLevelConfigAndSimplicialCore

/-!
# Chvatal Closure, Critical Vector Length, and Pure-Rational Rank Induction

This module formalizes the foundational polyhedral, Gomory-Chvatal, and critical-vector
machinery of Thomas Rothvoss and Laura Sanita, *"0/1 Polytopes with Quadratic Chvatal Rank"*
(*IPCO 2013*, `doi:10.1007/978-3-642-36694-9_30`; *Operations Research* 2017,
`doi:10.1287/opre.2016.1549`; `arXiv:1204.4753v1`, Sections 1-4), entirely over `Rat`, `Int`,
and `Nat` without `Real`, `sup`, or external black-box axioms, anchored on
`PNP.RationalPolyhedronBitSizeCore` and `PNP.FMP18TwoLevelConfigAndSimplicialCore`.

## Main Components

1. **Pure-Rational Norms and `0/1` Vector Primitives (`Section 1`):**
   - `natVecToRat`, `scaleVec`, `l1NormNat`, `l1NormInt`, `l1NormRat`, `linfNormNat`,
     positive/negative parts `posPartNat` / `negPartNat` / `posPartInt`, `zeroOneVec`,
     `allOnesVec`, `halfOnesVec`, and parameterized fractional targets `xStar eps`.
2. **Gomory-Chvatal Closure and Rank (`Section 2`):**
   - Supremum-free cutting-plane closure `gcCut`, `gcClosure`, iterated closure
     `gcClosureIter`, and `chvatalRank`, together with monotonicity, convexity preservation,
     integer-hull inclusion (`integerHull_subset_gcClosureIter`), agreement with the standard
     cut intersection on rational polyhedra (`gcClosure_eq_iInter_of_isRationalPolyhedron`), and
     a general rank lower-bound criterion (`chvatalRank_ge_of_witness`).
3. **Knapsack Polytope `P(c, eps)`, Rationality, and Finite Rank (`Section 3`):**
   - `knapsackIntSet`, `knapsackIntHull`, and `knapsackPolytope c eps`.
   - `knapsackPolytope_isRationalPolyhedron` via `schrijver_vrep_to_hrep_bitSize_bound`.
   - `knapsackPolytope_inter_integerPoints` (`P(c, eps) cap Z^n = K_I`) for `-1/2 < eps < 1/2`.
   - Constructive finite-rank termination `knapsackPolytope_finite_chvatalRank` via a 2-round
     coordinate-perturbation drop lemma (`a_j plus or minus e_0`) without Schrijver closure.
4. **Critical Vectors `L_c(eps)`, Repairs, Lemma 3, and Ratio Threshold (`Section 4`):**
   - `IsCritical` (explicitly excluding `ctilde = 0`), `criticalSet`, and `minCriticalL1`.
   - Non-negativity reduction `lem2_posPart_critical` handling all-nonpositive vectors.
   - Explicit negative witnesses for the published page-5 monotonicity claim
     (`p5_nonmonotone_witness`) and page-6 display equation (`p6_mixed_sign_slope_witness`),
     paired with the repaired slope lower bound `critical_slope_lower_bound` (`>= (2/3) ||c^+||_1`).
   - Supremum-free pure-rational Lemma 3 induction (`lem3_step_pure_rat`,
     `lem3_lowerBound_iter`) via Bernoulli halving (`bernoulli_ineq`).
   - Positive-support weight bound `critical_pos_weight_gt_half` (`c({i | ctilde_i > 0}) > ||c||_1/2`)
     and cross-multiplied ratio sorting (`ratioSortList`, `lem5_threshold_pos_entry`) producing
     a strictly positive threshold entry `ctilde_q > 0` and exact rational `lam = c_q / ctilde_q`.
-/

set_option autoImplicit false

namespace PNP.RothvossS12

open PNP.RationalPolyhedronBitSizeCore
open PNP.FMP18TwoLevelConfigAndSimplicialCore
open scoped Pointwise

/-! ## Section 1: Pure-Rational Norms and `0/1` Vector Primitives -/

section VectorNorms

/-- Embed a nonnegative integer vector `c : Fin n -> Nat` into `Fin n -> Rat`. -/
def natVecToRat {n : Nat} (c : Fin n -> Nat) : Fin n -> Rat :=
  fun i => (c i : Rat)

/-- Scalar multiple of a rational vector (pure-ASCII wrapper for `HSMul.hSMul`). -/
def scaleVec {n : Nat} (t : Rat) (x : Fin n -> Rat) : Fin n -> Rat :=
  fun i => t * x i

/-- Equivalence between `scaleVec t x` and `HSMul.hSMul t x`. -/
theorem scaleVec_eq_smul {n : Nat} (t : Rat) (x : Fin n -> Rat) :
    scaleVec t x = HSMul.hSMul t x := rfl

/-- Exact `Nat` `l1` norm of a nonnegative vector `c : Fin n -> Nat`. -/
def l1NormNat {n : Nat} (c : Fin n -> Nat) : Nat :=
  Finset.sum Finset.univ c

/-- Exact `Nat` `l1` norm of an integer vector `c : Fin n -> Int`. -/
def l1NormInt {n : Nat} (c : Fin n -> Int) : Nat :=
  Finset.sum Finset.univ (fun i => (c i).natAbs)

/-- Exact `Rat` `l1` norm of a rational vector `v : Fin n -> Rat`. -/
def l1NormRat {n : Nat} (v : Fin n -> Rat) : Rat :=
  Finset.sum Finset.univ (fun i => |v i|)

/-- Exact `Nat` `l_infty` norm of a nonnegative vector `c : Fin n -> Nat`. -/
def linfNormNat {n : Nat} (c : Fin n -> Nat) : Nat :=
  Finset.sup Finset.univ c

/-- Positive part `max (c i) 0` as a natural number vector. -/
def posPartNat {n : Nat} (c : Fin n -> Int) : Fin n -> Nat :=
  fun i => (c i).toNat

/-- Negative part `max (-c i) 0` as a natural number vector. -/
def negPartNat {n : Nat} (c : Fin n -> Int) : Fin n -> Nat :=
  fun i => (-c i).toNat

/-- Positive part `max (c i) 0` as an integer vector. -/
def posPartInt {n : Nat} (c : Fin n -> Int) : Fin n -> Int :=
  fun i => ((posPartNat c i : Nat) : Int)

/-- Every coordinate satisfies `posPartNat c i - negPartNat c i = c i` in `Int`. -/
theorem posPart_sub_negPart_int {n : Nat} (c : Fin n -> Int) (i : Fin n) :
    ((posPartNat c i : Nat) : Int) - ((negPartNat c i : Nat) : Int) = c i := by
  unfold posPartNat negPartNat
  omega

/-- Every coordinate satisfies `posPartNat c i - negPartNat c i = c i` in `Rat`. -/
theorem posPart_sub_negPart_rat {n : Nat} (c : Fin n -> Int) (i : Fin n) :
    ((posPartNat c i : Nat) : Rat) - ((negPartNat c i : Nat) : Rat) = (c i : Rat) := by
  have h : (((posPartNat c i : Nat) : Int) - ((negPartNat c i : Nat) : Int) : Int) = c i :=
    posPart_sub_negPart_int c i
  have hq : ((((posPartNat c i : Nat) : Int) - ((negPartNat c i : Nat) : Int) : Int) : Rat) =
      (c i : Rat) := by rw [h]
  push_cast at hq
  exact hq

/-- Every coordinate satisfies `posPartNat c i + negPartNat c i = (c i).natAbs`. -/
theorem posPart_add_negPart {n : Nat} (c : Fin n -> Int) (i : Fin n) :
    posPartNat c i + negPartNat c i = (c i).natAbs := by
  unfold posPartNat negPartNat
  omega

/-- The `l1` norm of an integer vector splits into positive and negative parts. -/
theorem l1NormInt_eq_pos_add_neg {n : Nat} (c : Fin n -> Int) :
    l1NormInt c = l1NormNat (posPartNat c) + l1NormNat (negPartNat c) := by
  unfold l1NormInt l1NormNat
  rw [<- Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => (posPart_add_negPart c i).symm

/-- The positive part has `l1` norm at most the original integer vector's `l1` norm. -/
theorem l1NormNat_posPart_le {n : Nat} (c : Fin n -> Int) :
    l1NormNat (posPartNat c) <= l1NormInt c := by
  rw [l1NormInt_eq_pos_add_neg]
  exact Nat.le_add_right _ _

/-- The `l1` norm of `posPartInt c` equals `l1NormNat (posPartNat c)`. -/
theorem l1NormInt_posPartInt {n : Nat} (c : Fin n -> Int) :
    l1NormInt (posPartInt c) = l1NormNat (posPartNat c) := by
  unfold l1NormInt l1NormNat posPartInt
  refine Finset.sum_congr rfl fun i _ => Int.natAbs_natCast (posPartNat c i)

/-- Every coordinate of `natVecToRat c` has `l1NormRat` equal to `(l1NormNat c : Rat)`. -/
theorem l1NormRat_natVec {n : Nat} (c : Fin n -> Nat) :
    l1NormRat (natVecToRat c) = (l1NormNat c : Rat) := by
  unfold l1NormRat l1NormNat natVecToRat
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => abs_of_nonneg (Nat.cast_nonneg (c i))

/-- For integer vectors, `l1NormRat (intVecToRat c) = (l1NormInt c : Rat)`. -/
theorem l1NormRat_intVec {n : Nat} (c : Fin n -> Int) :
    l1NormRat (intVecToRat c) = (l1NormInt c : Rat) := by
  unfold l1NormRat l1NormInt intVecToRat
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : |(c i : Rat)| = ((c i).natAbs : Rat) := by
    rw [<- Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  exact h

/-- `l1NormRat` is always nonnegative. -/
theorem l1NormRat_nonneg {n : Nat} (v : Fin n -> Rat) : 0 <= l1NormRat v :=
  Finset.sum_nonneg fun i _ => abs_nonneg (v i)

/-- Scaling homogeneity of `l1NormRat` for nonnegative scalars. -/
theorem l1NormRat_smul_nonneg {n : Nat} {a : Rat} (ha : 0 <= a) (v : Fin n -> Rat) :
    l1NormRat (scaleVec a v) = a * l1NormRat v := by
  unfold l1NormRat scaleVec
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by simp only [abs_mul, abs_of_nonneg ha]

/-- Triangle inequality for `l1NormRat`. -/
theorem l1NormRat_add_le {n : Nat} (u v : Fin n -> Rat) :
    l1NormRat (u + v) <= l1NormRat u + l1NormRat v := by
  unfold l1NormRat
  rw [<- Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => abs_add_le (u i) (v i)

/-- Reverse triangle inequality `l1NormRat u - l1NormRat v <= l1NormRat (u - v)`. -/
theorem l1NormRat_sub_le {n : Nat} (u v : Fin n -> Rat) :
    l1NormRat u - l1NormRat v <= l1NormRat (u - v) := by
  have h := l1NormRat_add_le (u - v) v
  rw [sub_add_cancel u v] at h
  linarith

/-- Every entry of `c` is at most `linfNormNat c`. -/
theorem le_linfNormNat {n : Nat} (c : Fin n -> Nat) (i : Fin n) : c i <= linfNormNat c :=
  Finset.le_sup (f := c) (Finset.mem_univ i)

/-- Indicator vector `1_S` in `{0, 1}^n` for a finite coordinate subset `S`. -/
def zeroOneVec {n : Nat} (S : Finset (Fin n)) : Fin n -> Rat :=
  fun i => if Membership.mem S i then 1 else 0

/-- Every entry of `zeroOneVec S` is `0` or `1`. -/
theorem zeroOneVec_isZeroOne {n : Nat} (S : Finset (Fin n)) (i : Fin n) :
    IsZeroOne (zeroOneVec S i) := by
  unfold zeroOneVec IsZeroOne
  by_cases h : Membership.mem S i
  . simp [h]
  . simp [h]

/-- `zeroOneVec S` belongs to `zeroOneVectors (Fin n)`. -/
theorem zeroOneVec_mem_zeroOneVectors {n : Nat} (S : Finset (Fin n)) :
    Membership.mem (zeroOneVectors (Fin n)) (zeroOneVec S) :=
  fun i => zeroOneVec_isZeroOne S i

/-- `zeroOneVec S` is an integer point in `integerPoints n`. -/
theorem zeroOneVec_mem_integerPoints {n : Nat} (S : Finset (Fin n)) :
    Membership.mem (integerPoints n) (zeroOneVec S) := by
  rw [<- intVectors_fin n]
  exact zeroOneVectors_subset_intVectors (Fin n) (zeroOneVec_mem_zeroOneVectors S)

/-- Inner product of `natVecToRat c` with `zeroOneVec S` is `((Finset.sum S c : Nat) : Rat)`. -/
theorem dotProduct_natVec_zeroOneVec {n : Nat} (c : Fin n -> Nat) (S : Finset (Fin n)) :
    dotProduct (natVecToRat c) (zeroOneVec S) = ((Finset.sum S c : Nat) : Rat) := by
  unfold dotProduct natVecToRat zeroOneVec
  rw [Nat.cast_sum]
  calc Finset.sum Finset.univ (fun i => (c i : Rat) * (if Membership.mem S i then (1 : Rat) else 0))
      = Finset.sum Finset.univ (fun i => if Membership.mem S i then (c i : Rat) else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h : Membership.mem S i
          . simp [h]
          . simp [h]
    _ = Finset.sum S (fun i => (c i : Rat)) := by
          have hf : Finset.univ.filter (fun i => Membership.mem S i) = S := by ext i; simp
          rw [<- Finset.sum_filter, hf]

/-- Inner product of `intVecToRat c` with `zeroOneVec S` is the subset sum over `S`. -/
theorem dotProduct_intVec_zeroOneVec {n : Nat} (c : Fin n -> Int) (S : Finset (Fin n)) :
    dotProduct (intVecToRat c) (zeroOneVec S) = ((Finset.sum S c : Int) : Rat) := by
  unfold dotProduct intVecToRat zeroOneVec
  rw [Int.cast_sum]
  calc Finset.sum Finset.univ (fun i => (c i : Rat) * (if Membership.mem S i then (1 : Rat) else 0))
      = Finset.sum Finset.univ (fun i => if Membership.mem S i then (c i : Rat) else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h : Membership.mem S i
          . simp [h]
          . simp [h]
    _ = Finset.sum S (fun i => (c i : Rat)) := by
          have hf : Finset.univ.filter (fun i => Membership.mem S i) = S := by ext i; simp
          rw [<- Finset.sum_filter, hf]

/-- The inner product of an integer vector `c` with any integer point is an integer. -/
theorem dotProduct_intVec_integerPoints {n : Nat} (c : Fin n -> Int) {x : Fin n -> Rat}
    (hx : Membership.mem (integerPoints n) x) :
    exists z : Int, dotProduct (intVecToRat c) x = (z : Rat) := by
  cases hx with | intro zvec hz =>
  subst hz
  refine Exists.intro (Finset.sum Finset.univ (fun i => c i * zvec i)) ?_
  unfold dotProduct intVecToRat
  push_cast
  rfl

/-- All-ones vector in `Rat^n`. -/
def allOnesVec (n : Nat) : Fin n -> Rat := fun _ => 1

/-- All-half vector `(1/2, ..., 1/2)` in `Rat^n`. -/
def halfOnesVec (n : Nat) : Fin n -> Rat := fun _ => (1 : Rat) / 2

/-- Target fractional vertex `x*(eps) = (1/2 + eps, ..., 1/2 + eps)` in `Rat^n`. -/
def xStar {n : Nat} (eps : Rat) : Fin n -> Rat := fun _ => (1 : Rat) / 2 + eps

/-- `dotProduct (intVecToRat c) (allOnesVec n)` equals `sum(posPartNat c) - sum(negPartNat c)`. -/
theorem dotProduct_intVec_allOnes {n : Nat} (c : Fin n -> Int) :
    dotProduct (intVecToRat c) (allOnesVec n) =
      (l1NormNat (posPartNat c) : Rat) - (l1NormNat (negPartNat c) : Rat) := by
  unfold dotProduct intVecToRat allOnesVec l1NormNat
  rw [Nat.cast_sum, Nat.cast_sum, <- Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by rw [mul_one, posPart_sub_negPart_rat]

/-- `dotProduct (intVecToRat c) (xStar eps)` equals `(1/2 + eps) * dotProduct c 1`. -/
theorem dotProduct_intVec_xStar {n : Nat} (c : Fin n -> Int) (eps : Rat) :
    dotProduct (intVecToRat c) (xStar eps) =
      ((1 : Rat) / 2 + eps) * dotProduct (intVecToRat c) (allOnesVec n) := by
  unfold dotProduct intVecToRat xStar allOnesVec
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- `dotProduct (natVecToRat c) (xStar eps)` equals `(1/2 + eps) * ||c||_1`. -/
theorem dotProduct_natVec_xStar {n : Nat} (c : Fin n -> Nat) (eps : Rat) :
    dotProduct (natVecToRat c) (xStar eps) = ((1 : Rat) / 2 + eps) * (l1NormNat c : Rat) := by
  unfold dotProduct natVecToRat xStar l1NormNat
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- `xStar (e * t)` is the convex combination `(1 - t) * halfOnesVec n + t * xStar e`. -/
theorem xStar_mul_eq_combo {n : Nat} (e t : Rat) :
    xStar (n := n) (e * t) = scaleVec (1 - t) (halfOnesVec n) + scaleVec t (xStar (n := n) e) := by
  ext i
  simp only [xStar, halfOnesVec, scaleVec, Pi.add_apply]
  ring

end VectorNorms

/-! ## Section 2: Gomory-Chvatal Closure and Rank -/

section ChvatalClosure

/-- The Gomory-Chvatal cut `GC_P(c)` induced by an integer vector `c : Fin n -> Int`,
defined supremum-free via universal rational upper bounds `beta` valid on `P`. -/
def gcCut {n : Nat} (P : Set (Fin n -> Rat)) (c : Fin n -> Int) : Set (Fin n -> Rat) :=
  {x | forall beta : Rat,
    (forall y, Membership.mem P y -> dotProduct (intVecToRat c) y <= beta) ->
    dotProduct (intVecToRat c) x <= (Int.floor beta : Rat)}

/-- Single Gomory-Chvatal closure `P'` of `P <= Rat^n`. -/
def gcClosure {n : Nat} (P : Set (Fin n -> Rat)) : Set (Fin n -> Rat) :=
  {x | Membership.mem P x /\ forall c : Fin n -> Int, Membership.mem (gcCut P c) x}

/-- Iterated Gomory-Chvatal closure `P^(k)`. -/
def gcClosureIter {n : Nat} (P : Set (Fin n -> Rat)) : Nat -> Set (Fin n -> Rat)
  | 0 => P
  | k + 1 => gcClosure (gcClosureIter P k)

/-- Chvatal rank of `P`, defined as the least `k : Nat` with `P^(k) = integerHull P`. -/
noncomputable def chvatalRank {n : Nat} (P : Set (Fin n -> Rat)) : Nat :=
  sInf {k : Nat | gcClosureIter P k = integerHull P}

/-- `gcClosure P` is always a subset of `P`. -/
theorem gcClosure_subset {n : Nat} (P : Set (Fin n -> Rat)) : gcClosure P <= P :=
  fun _ hx => hx.1

/-- Monotonicity of `gcClosure` under set inclusion. -/
theorem gcClosure_mono {n : Nat} {P Q : Set (Fin n -> Rat)} (hPQ : P <= Q) :
    gcClosure P <= gcClosure Q := by
  intro x hx
  refine And.intro (hPQ hx.1) fun c beta hbeta => ?_
  exact hx.2 c beta fun y hy => hbeta y (hPQ hy)

/-- Monotonicity of `gcClosureIter` under set inclusion. -/
theorem gcClosureIter_mono {n : Nat} {P Q : Set (Fin n -> Rat)} (hPQ : P <= Q) (k : Nat) :
    gcClosureIter P k <= gcClosureIter Q k := by
  induction k with
  | zero => exact hPQ
  | succ k ih => exact gcClosure_mono ih

/-- Iterated closures are nested: `i <= j -> P^(j) <= P^(i)`. -/
theorem gcClosureIter_antitone {n : Nat} (P : Set (Fin n -> Rat)) {i j : Nat} (hij : i <= j) :
    gcClosureIter P j <= gcClosureIter P i := by
  induction hij with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact Set.Subset.trans (gcClosure_subset _) ih

/-- `gcClosure` preserves convexity over `Rat`. -/
theorem gcClosure_convex {n : Nat} {P : Set (Fin n -> Rat)} (hP : Convex Rat P) :
    Convex Rat (gcClosure P) := by
  intro x hx y hy a b ha hb hab
  refine And.intro (hP hx.1 hy.1 ha hb hab) fun c beta hbeta => ?_
  have hx1 := hx.2 c beta hbeta
  have hy1 := hy.2 c beta hbeta
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  calc a * dotProduct (intVecToRat c) x + b * dotProduct (intVecToRat c) y
      <= a * (Int.floor beta : Rat) + b * (Int.floor beta : Rat) :=
          add_le_add (mul_le_mul_of_nonneg_left hx1 ha) (mul_le_mul_of_nonneg_left hy1 hb)
    _ = (a + b) * (Int.floor beta : Rat) := by ring
    _ = (Int.floor beta : Rat) := by rw [hab, one_mul]

/-- `gcClosureIter P k` is convex whenever `P` is convex. -/
theorem gcClosureIter_convex {n : Nat} {P : Set (Fin n -> Rat)} (hP : Convex Rat P) (k : Nat) :
    Convex Rat (gcClosureIter P k) := by
  induction k with
  | zero => exact hP
  | succ k ih => exact gcClosure_convex ih

/-- Every integer point in `P` survives in `gcClosure P`. -/
theorem inter_integerPoints_subset_gcClosure {n : Nat} (P : Set (Fin n -> Rat)) :
    Set.inter P (integerPoints n) <= gcClosure P := by
  intro x hx
  refine And.intro hx.1 fun c beta hbeta => ?_
  cases dotProduct_intVec_integerPoints c hx.2 with | intro z hz =>
  have hle : (z : Rat) <= beta := by rw [<- hz]; exact hbeta x hx.1
  rw [hz]
  exact Int.cast_le.mpr (Int.le_floor.mpr hle)

/-- For convex `P`, `integerHull P` is contained in `gcClosure P`. -/
theorem integerHull_subset_gcClosure {n : Nat} {P : Set (Fin n -> Rat)} (hP : Convex Rat P) :
    integerHull P <= gcClosure P :=
  convexHull_min (inter_integerPoints_subset_gcClosure P) (gcClosure_convex hP)

/-- For convex `P`, `integerHull P` is contained in every iterate `gcClosureIter P k`. -/
theorem integerHull_subset_gcClosureIter {n : Nat} {P : Set (Fin n -> Rat)} (hP : Convex Rat P)
    (k : Nat) : integerHull P <= gcClosureIter P k := by
  induction k with
  | zero => exact convexHull_min Set.inter_subset_left hP
  | succ k ih =>
    have h1 := integerHull_subset_gcClosure (gcClosureIter_convex hP k)
    have hsub_pts : Set.inter P (integerPoints n) <= Set.inter (gcClosureIter P k) (integerPoints n) := by
      intro x hx
      exact And.intro (ih (subset_convexHull Rat _ hx)) hx.2
    have hsub : integerHull P <= integerHull (gcClosureIter P k) := convexHull_mono hsub_pts
    exact Set.Subset.trans hsub h1

/-- On any rational polyhedron `P`, `gcClosure P` equals the intersection of `gcCut P c`
over all `c : Fin n -> Int`. -/
theorem gcClosure_eq_iInter_of_isRationalPolyhedron {n : Nat} {P : Set (Fin n -> Rat)}
    (hP : IsRationalPolyhedron P) :
    gcClosure P = {x | forall c : Fin n -> Int, Membership.mem (gcCut P c) x} := by
  ext x
  constructor
  . intro hx; exact hx.2
  . intro hx
    refine And.intro ?_ hx
    cases hP with | intro m hrest =>
    cases hrest with | intro A hrest =>
    cases hrest with | intro b hPeq =>
    subst hPeq
    intro r
    have hcl := clear_den_l1_bound (A r)
    let D : Nat := Finset.prod Finset.univ (fun j => (A r j).den)
    have hDpos : (0 : Rat) < (D : Rat) := Nat.cast_pos.mpr hcl.1
    let cInt : Fin n -> Int := fun j => Classical.choose (hcl.2.1 j)
    have hcSpec : forall j : Fin n, (D : Rat) * A r j = (cInt j : Rat) := fun j =>
      (Classical.choose_spec (hcl.2.1 j)).1
    have hdot_eq : forall v : Fin n -> Rat,
        dotProduct (intVecToRat cInt) v = (D : Rat) * dotProduct (A r) v := by
      intro v
      unfold dotProduct intVecToRat
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [<- hcSpec j]; ring
    have hvalid : forall y : Fin n -> Rat,
        Membership.mem {z : Fin n -> Rat | Matrix.mulVec A z <= b} y ->
        dotProduct (intVecToRat cInt) y <= (D : Rat) * b r := by
      intro y hy
      rw [hdot_eq y]
      exact mul_le_mul_of_nonneg_left (hy r) (le_of_lt hDpos)
    have hcut := hx cInt ((D : Rat) * b r) hvalid
    have hfl : (Int.floor ((D : Rat) * b r) : Rat) <= (D : Rat) * b r := Int.floor_le _
    have hle : (D : Rat) * dotProduct (A r) x <= (D : Rat) * b r := by
      rw [<- hdot_eq x]
      exact le_trans hcut hfl
    exact le_of_mul_le_mul_left hle hDpos

/-- Rank lower-bound criterion: if `P` has finite Chvatal rank and `gcClosureIter P (K - 1)`
contains a point outside `integerHull P` (when `0 < K`), then `K <= chvatalRank P`. -/
theorem chvatalRank_ge_of_witness {n : Nat} {P : Set (Fin n -> Rat)} {K : Nat}
    (_hP : Convex Rat P)
    (hfin : exists k : Nat, gcClosureIter P k = integerHull P)
    (hstrict : K = 0 \/ exists x : Fin n -> Rat,
      Membership.mem (gcClosureIter P (K - 1)) x /\ Not (Membership.mem (integerHull P) x)) :
    K <= chvatalRank P := by
  rcases hstrict with rfl | hstrictEx
  . exact Nat.zero_le _
  . cases hstrictEx with | intro x hxPair =>
    refine le_csInf hfin ?_
    intro k hk
    by_cases hklt : k < K
    . have hsub := gcClosureIter_antitone P (Nat.le_pred_of_lt hklt)
      have hxk : Membership.mem (integerHull P) x := by rw [<- hk]; exact hsub hxPair.1
      exact False.elim (hxPair.2 hxk)
    . exact Nat.le_of_not_lt hklt

end ChvatalClosure

/-! ## Section 3: Knapsack Polytope `P(c, eps)`, Rationality, and Finite Rank -/

section KnapsackPolytope

/-- Integral feasible points `K_I(c) = {x in {0, 1}^n | c . x <= ||c||_1 / 2}`. -/
def knapsackIntSet {n : Nat} (c : Fin n -> Nat) : Set (Fin n -> Rat) :=
  {x | (forall i, IsZeroOne (x i)) /\
    dotProduct (natVecToRat c) x <= (l1NormNat c : Rat) / 2}

/-- Integer knapsack polytope `conv(K_I(c))`. -/
def knapsackIntHull {n : Nat} (c : Fin n -> Nat) : Set (Fin n -> Rat) :=
  convexHull Rat (knapsackIntSet c)

/-- The Rothvoss-Sanita polytope `P(c, eps) = conv(K_I(c) union {x*(eps)})`. -/
def knapsackPolytope {n : Nat} (c : Fin n -> Nat) (eps : Rat) : Set (Fin n -> Rat) :=
  convexHull Rat (insert (xStar eps) (knapsackIntSet c))

/-- The zero vector belongs to `knapsackIntSet c`. -/
theorem zero_mem_knapsackIntSet {n : Nat} (c : Fin n -> Nat) :
    Membership.mem (knapsackIntSet c) (0 : Fin n -> Rat) := by
  refine And.intro (fun _ => isZeroOne_zero) ?_
  rw [dotProduct_zero]
  exact div_nonneg (Nat.cast_nonneg _) (by norm_num)

/-- Every point of `knapsackIntSet c` lies in `[0, 1]^n`. -/
theorem knapsackIntSet_subset_unitCube {n : Nat} (c : Fin n -> Nat) {x : Fin n -> Rat}
    (hx : Membership.mem (knapsackIntSet c) x) (i : Fin n) : 0 <= x i /\ x i <= 1 :=
  And.intro (hx.1 i).nonneg (hx.1 i).le_one

/-- Every point of `knapsackIntHull c` lies in `[0, 1]^n`. -/
theorem knapsackIntHull_subset_unitCube {n : Nat} (c : Fin n -> Nat) {x : Fin n -> Rat}
    (hx : Membership.mem (knapsackIntHull c) x) (i : Fin n) : 0 <= x i /\ x i <= 1 := by
  have hconv : Convex Rat {y : Fin n -> Rat | 0 <= y i /\ y i <= 1} := by
    intro u hu v hv a b ha hb hab
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact And.intro (by nlinarith [hu.1, hv.1]) (by nlinarith [hu.2, hv.2])
  exact convexHull_min (fun y hy => knapsackIntSet_subset_unitCube c hy i) hconv hx

/-- Downward closure of `knapsackIntSet c` on `0/1` vectors. -/
theorem knapsackIntSet_downward_closed {n : Nat} (c : Fin n -> Nat) {x y : Fin n -> Rat}
    (hx : Membership.mem (knapsackIntSet c) x) (hy01 : forall i, IsZeroOne (y i))
    (hle : forall i, y i <= x i) : Membership.mem (knapsackIntSet c) y := by
  refine And.intro hy01 (le_trans ?_ hx.2)
  unfold dotProduct natVecToRat
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle i) (Nat.cast_nonneg _)

/-- Every point of `knapsackIntHull c` satisfies `c . x <= ||c||_1 / 2`. -/
theorem dotProduct_le_half_of_mem_knapsackIntHull {n : Nat} (c : Fin n -> Nat) {x : Fin n -> Rat}
    (hx : Membership.mem (knapsackIntHull c) x) :
    dotProduct (natVecToRat c) x <= (l1NormNat c : Rat) / 2 :=
  dot_le_of_mem_convexHull (fun _ hy => hy.2) hx

/-- For `-1/2 <= eps <= 1/2`, every point of `knapsackPolytope c eps` lies in `[0, 1]^n`. -/
theorem knapsackPolytope_subset_unitCube {n : Nat} (c : Fin n -> Nat) {eps : Rat}
    (hlo : -(1 : Rat) / 2 <= eps) (hhi : eps <= (1 : Rat) / 2) {x : Fin n -> Rat}
    (hx : Membership.mem (knapsackPolytope c eps) x) (i : Fin n) : 0 <= x i /\ x i <= 1 := by
  have hconv : Convex Rat {y : Fin n -> Rat | 0 <= y i /\ y i <= 1} := by
    intro u hu v hv a b ha hb hab
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact And.intro (by nlinarith [hu.1, hv.1]) (by nlinarith [hu.2, hv.2])
  refine convexHull_min ?_ hconv hx
  intro y hy
  rcases hy with rfl | hyI
  . simp only [Set.mem_ofPred_eq, xStar]
    exact And.intro (by linarith) (by linarith)
  . exact knapsackIntSet_subset_unitCube c hyI i

/-- Every element of `knapsackIntSet c` is `zeroOneVec S` for a finite subset `S`. -/
theorem mem_knapsackIntSet_iff_zeroOneVec {n : Nat} (c : Fin n -> Nat) (x : Fin n -> Rat) :
    Membership.mem (knapsackIntSet c) x <->
      exists S : Finset (Fin n), 2 * Finset.sum S c <= l1NormNat c /\ x = zeroOneVec S := by
  constructor
  . intro hx
    let S : Finset (Fin n) := Finset.univ.filter (fun i => x i = 1)
    have hxeq : x = zeroOneVec S := by
      ext i; unfold zeroOneVec S
      by_cases h1 : x i = 1
      . simp [h1]
      . have h0 : x i = 0 := (hx.1 i).resolve_right h1
        simp [h0]
    have hdot : ((Finset.sum S c : Nat) : Rat) <= (l1NormNat c : Rat) / 2 := by
      have h := hx.2
      rw [hxeq, dotProduct_natVec_zeroOneVec] at h
      exact h
    have hq : ((2 * Finset.sum S c : Nat) : Rat) <= (l1NormNat c : Rat) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      linarith
    exact Exists.intro S (And.intro (Nat.cast_le.mp hq) hxeq)
  . intro hEx
    cases hEx with | intro S hS =>
    have hsum : 2 * Finset.sum S c <= l1NormNat c := hS.1
    rw [hS.2]
    refine And.intro (zeroOneVec_isZeroOne S) ?_
    rw [dotProduct_natVec_zeroOneVec]
    have hq : ((2 * Finset.sum S c : Nat) : Rat) <= (l1NormNat c : Rat) := Nat.cast_le.mpr hsum
    rw [Nat.cast_mul, Nat.cast_ofNat] at hq
    linarith

/-- Finite Finset enumerating all feasible `0/1` subsets of `{0..n-1}` for knapsack weights `c`. -/
def knapsackIntFinset {n : Nat} (c : Fin n -> Nat) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun S => 2 * Finset.sum S c <= l1NormNat c)

/-- `knapsackIntFinset c` is always nonempty (`emptyset` is feasible). -/
theorem knapsackIntFinset_nonempty {n : Nat} (c : Fin n -> Nat) :
    (knapsackIntFinset c).Nonempty := by
  have h0 : Finset.sum (Finset.empty : Finset (Fin n)) c = 0 :=
    Finset.sum_eq_zero fun x hx => False.elim (Finset.notMem_empty x hx)
  exact Exists.intro Finset.empty
    (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (by rw [h0]; exact Nat.zero_le _)))

/-- Finite generator family for `knapsackIntHull c`. -/
noncomputable def knapsackIntVerts {n : Nat} (c : Fin n -> Nat) :
    Fin (knapsackIntFinset c).card -> Fin n -> Rat :=
  fun i => zeroOneVec ((knapsackIntFinset c).equivFin.symm i).1

/-- Finite generator family for `knapsackPolytope c eps` (prepends `xStar eps` at index `0`). -/
noncomputable def knapsackPolyVerts {n : Nat} (c : Fin n -> Nat) (eps : Rat) :
    Fin ((knapsackIntFinset c).card + 1) -> Fin n -> Rat :=
  Fin.cons (xStar eps) (knapsackIntVerts c)

/-- `Set.range (knapsackIntVerts c) = knapsackIntSet c`. -/
theorem range_knapsackIntVerts {n : Nat} (c : Fin n -> Nat) :
    Set.range (knapsackIntVerts c) = knapsackIntSet c := by
  ext x
  rw [Set.mem_range, mem_knapsackIntSet_iff_zeroOneVec]
  constructor
  . intro hEx
    cases hEx with | intro i hi =>
    rw [<- hi]
    let S := (knapsackIntFinset c).equivFin.symm i
    exact Exists.intro S.1 (And.intro (Finset.mem_filter.mp S.2).2 rfl)
  . intro hEx
    cases hEx with | intro S hS =>
    rw [hS.2]
    have hSmem : Membership.mem (knapsackIntFinset c) S :=
      Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) hS.1)
    refine Exists.intro ((knapsackIntFinset c).equivFin (Subtype.mk S hSmem)) ?_
    simp [knapsackIntVerts]

/-- `Set.range (knapsackPolyVerts c eps) = insert (xStar eps) (knapsackIntSet c)`. -/
theorem range_knapsackPolyVerts {n : Nat} (c : Fin n -> Nat) (eps : Rat) :
    Set.range (knapsackPolyVerts c eps) = insert (xStar eps) (knapsackIntSet c) := by
  ext x
  constructor
  . intro hEx
    cases hEx with | intro i hi =>
    rw [<- hi]
    refine Fin.cases (Or.inl rfl) ?_ i
    intro j
    refine Or.inr ?_
    rw [<- range_knapsackIntVerts c]
    exact Exists.intro j rfl
  . rintro (rfl | hx)
    . exact Exists.intro 0 (by simp [knapsackPolyVerts])
    . rw [<- range_knapsackIntVerts c] at hx
      cases hx with | intro j hj =>
      exact Exists.intro j.succ (by simp [knapsackPolyVerts, hj])

private theorem pointedCone_hull_elim0 {n : Nat} :
    (PointedCone.hull Rat (Set.range (Fin.elim0 : Fin 0 -> Fin n -> Rat)) :
      Set (Fin n -> Rat)) = {0} := by
  ext z
  rw [SetLike.mem_coe, PointedCone.mem_hull_set]
  constructor
  . intro hEx
    cases hEx with | intro fc hfc =>
    have hsupp := hfc.1
    have hfc_zero : fc = 0 := by
      ext u
      by_cases hu : fc u = 0
      . exact hu
      . exfalso
        have hmem : Membership.mem (fc.support : Set (Fin n -> Rat)) u :=
          Finsupp.mem_support_iff.mpr hu
        cases hsupp hmem with | intro i _ => exact i.elim0
    rw [<- hfc.2.2, hfc_zero]; simp
  . rintro rfl
    exact Exists.intro 0 (And.intro (by simp) (And.intro (fun _ => le_refl 0) (by simp)))

private theorem zeroOneVec_vecBitSize_le {n : Nat} (S : Finset (Fin n)) :
    vecBitSize (zeroOneVec S) <= 3 * n := by
  unfold vecBitSize
  have hterm : forall j : Fin n, ratBitSize (zeroOneVec S j) <= 2 := by
    intro j; unfold zeroOneVec
    by_cases h : Membership.mem S j
    . have h1 : (1 : Rat) = ((1 : Int) : Rat) := rfl
      simp only [h, ite_true, h1, ratBitSize_intCast, intBitSize]; decide
    . have h0 : (0 : Rat) = ((0 : Int) : Rat) := rfl
      simp only [h, ite_false, h0, ratBitSize_intCast, intBitSize]; decide
  have hsum : Finset.sum Finset.univ (fun j => ratBitSize (zeroOneVec S j)) <= 2 * n := by
    calc Finset.sum Finset.univ (fun j => ratBitSize (zeroOneVec S j))
        <= Finset.sum Finset.univ (fun _ : Fin n => 2) := Finset.sum_le_sum fun j _ => hterm j
      _ = 2 * n := by simp [Nat.mul_comm]
  omega

/-- `knapsackIntHull c` is a rational polyhedron via `schrijver_vrep_to_hrep_bitSize_bound`. -/
theorem knapsackIntHull_isRationalPolyhedron {n : Nat} (c : Fin n -> Nat) :
    IsRationalPolyhedron (knapsackIntHull c) := by
  let x := knapsackIntVerts c
  let y : Fin 0 -> Fin n -> Rat := Fin.elim0
  have hx : forall i, vecBitSize (x i) <= 3 * n := fun i =>
    zeroOneVec_vecBitSize_le ((knapsackIntFinset c).equivFin.symm i).1
  have hy : forall j : Fin 0, vecBitSize (y j) <= 3 * n := fun j => j.elim0
  have hsch := (schrijver_vrep_to_hrep_bitSize_bound x y (3 * n) (by omega) hx hy).1
  have hpeq : convexHull Rat (Set.range x) +
      (PointedCone.hull Rat (Set.range y) : Set (Fin n -> Rat)) = knapsackIntHull c := by
    have hid : (fun v : Fin n -> Rat => v + 0) = id := funext fun v => add_zero v
    rw [show y = Fin.elim0 from rfl, pointedCone_hull_elim0, Set.add_singleton,
      hid, Set.image_id, show x = knapsackIntVerts c from rfl, range_knapsackIntVerts]
    rfl
  rwa [hpeq] at hsch

/-- `knapsackPolytope c eps` is a rational polyhedron for any `eps : Rat`. -/
theorem knapsackPolytope_isRationalPolyhedron {n : Nat} (c : Fin n -> Nat) (eps : Rat) :
    IsRationalPolyhedron (knapsackPolytope c eps) := by
  let x := knapsackPolyVerts c eps
  let y : Fin 0 -> Fin n -> Rat := Fin.elim0
  let psi : Nat := 3 * n + n * (ratBitSize ((1 : Rat) / 2 + eps))
  have hx : forall i, vecBitSize (x i) <= psi := by
    intro i; refine Fin.cases ?_ ?_ i
    . unfold vecBitSize x knapsackPolyVerts xStar
      simp only [Fin.cons_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    . intro k
      have hk := zeroOneVec_vecBitSize_le ((knapsackIntFinset c).equivFin.symm k).1
      change vecBitSize (knapsackIntVerts c k) <= psi
      unfold knapsackIntVerts; omega
  have hy : forall j : Fin 0, vecBitSize (y j) <= psi := fun j => j.elim0
  have hsch := (schrijver_vrep_to_hrep_bitSize_bound x y psi (by omega) hx hy).1
  have hpeq : convexHull Rat (Set.range x) +
      (PointedCone.hull Rat (Set.range y) : Set (Fin n -> Rat)) = knapsackPolytope c eps := by
    have hid : (fun v : Fin n -> Rat => v + 0) = id := funext fun v => add_zero v
    rw [show y = Fin.elim0 from rfl, pointedCone_hull_elim0, Set.add_singleton,
      hid, Set.image_id, show x = knapsackPolyVerts c eps from rfl, range_knapsackPolyVerts]
    rfl
  rwa [hpeq] at hsch

/-- Every point in `knapsackPolytope c eps` splits as `scaleVec (1 - t) z + scaleVec t (xStar eps)`
with `z in knapsackIntHull c` and `0 <= t <= 1`. -/
theorem mem_knapsackPolytope_iff_combo {n : Nat} (c : Fin n -> Nat) (eps : Rat)
    (y : Fin n -> Rat) :
    Membership.mem (knapsackPolytope c eps) y <->
      exists (t : Rat) (z : Fin n -> Rat),
        0 <= t /\ t <= 1 /\ Membership.mem (knapsackIntHull c) z /\
        y = scaleVec (1 - t) z + scaleVec t (xStar eps) := by
  let J : Set (Fin n -> Rat) :=
    {v | exists (t : Rat) (z : Fin n -> Rat),
      0 <= t /\ t <= 1 /\ Membership.mem (knapsackIntHull c) z /\
      v = scaleVec (1 - t) z + scaleVec t (xStar eps)}
  have hJ_conv : Convex Rat J := by
    intro y1 hy1 y2 hy2 p q hp hq hpq
    cases hy1 with | intro t1 hy1' =>
    cases hy1' with | intro z1 hz1' =>
    have ht10 := hz1'.1
    have ht11 := hz1'.2.1
    have hz1 := hz1'.2.2.1
    have hy1_eq := hz1'.2.2.2
    cases hy2 with | intro t2 hy2' =>
    cases hy2' with | intro z2 hz2' =>
    have ht20 := hz2'.1
    have ht21 := hz2'.2.1
    have hz2 := hz2'.2.2.1
    have hy2_eq := hz2'.2.2.2
    let t : Rat := p * t1 + q * t2
    have ht0 : 0 <= t := add_nonneg (mul_nonneg hp ht10) (mul_nonneg hq ht20)
    have ht1 : t <= 1 := by
      have h1 : p * t1 <= p * 1 := mul_le_mul_of_nonneg_left ht11 hp
      have h2 : q * t2 <= q * 1 := mul_le_mul_of_nonneg_left ht21 hq
      unfold t; linarith
    by_cases hteq : t = 1
    . have h1mt : 1 - t = 0 := by linarith
      have hp_nn : 0 <= p * (1 - t1) := mul_nonneg hp (by linarith)
      have hq_nn : 0 <= q * (1 - t2) := mul_nonneg hq (by linarith)
      have hsum0 : p * (1 - t1) + q * (1 - t2) = 0 := by unfold t at hteq; linarith
      have hp0 : p * (1 - t1) = 0 := by linarith
      have hq0 : q * (1 - t2) = 0 := by linarith
      refine Exists.intro t (Exists.intro 0 (And.intro ht0 (And.intro ht1
        (And.intro (subset_convexHull Rat _ (zero_mem_knapsackIntSet c)) ?_))))
      ext coord
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, scaleVec, Pi.zero_apply]
      rw [hy1_eq, hy2_eq]
      simp only [Pi.add_apply, scaleVec]
      calc p * ((1 - t1) * z1 coord + t1 * xStar eps coord) +
            q * ((1 - t2) * z2 coord + t2 * xStar eps coord)
          = (p * (1 - t1)) * z1 coord + (q * (1 - t2)) * z2 coord +
            (p * t1 + q * t2) * xStar eps coord := by ring
        _ = (1 - t) * 0 + t * xStar eps coord := by
            rw [hp0, hq0, h1mt]; simp only [zero_mul, add_zero, zero_add]; ring
    . have hden : 0 < 1 - t := lt_of_le_of_ne (by linarith) (fun h => hteq (by linarith))
      let u : Rat := (p * (1 - t1)) / (1 - t)
      let v : Rat := (q * (1 - t2)) / (1 - t)
      have hu0 : 0 <= u := div_nonneg (mul_nonneg hp (by linarith)) (le_of_lt hden)
      have hv0 : 0 <= v := div_nonneg (mul_nonneg hq (by linarith)) (le_of_lt hden)
      have huv : u + v = 1 := by
        have hne : Ne (1 - t) 0 := ne_of_gt hden
        unfold u v; field_simp [hne]; unfold t; linarith
      let z : Fin n -> Rat := scaleVec u z1 + scaleVec v z2
      have hz_mem : Membership.mem (knapsackIntHull c) z := by
        change Membership.mem (convexHull Rat (knapsackIntSet c)) z
        rw [show z = HSMul.hSMul u z1 + HSMul.hSMul v z2 from by
          rw [<- scaleVec_eq_smul, <- scaleVec_eq_smul]]
        exact convex_convexHull Rat _ hz1 hz2 hu0 hv0 huv
      refine Exists.intro t (Exists.intro z (And.intro ht0 (And.intro ht1 (And.intro hz_mem ?_))))
      ext coord
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, scaleVec, z, u, v]
      rw [hy1_eq, hy2_eq]
      simp only [Pi.add_apply, scaleVec]
      have hne : Ne (1 - t) 0 := ne_of_gt hden
      change p * ((1 - t1) * z1 coord + t1 * xStar eps coord) +
          q * ((1 - t2) * z2 coord + t2 * xStar eps coord) =
          (1 - t) * (p * (1 - t1) / (1 - t) * z1 coord +
            q * (1 - t2) / (1 - t) * z2 coord) + t * xStar eps coord
      field_simp [hne]; unfold t; ring
  constructor
  . intro hy
    refine convexHull_min ?_ hJ_conv hy
    intro v hv
    rcases hv with rfl | hvI
    . refine Exists.intro 1 (Exists.intro 0 (And.intro (by norm_num) (And.intro (by norm_num)
        (And.intro (subset_convexHull Rat _ (zero_mem_knapsackIntSet c)) ?_))))
      ext coord; simp [scaleVec]
    . refine Exists.intro 0 (Exists.intro v (And.intro (by norm_num) (And.intro (by norm_num)
        (And.intro (subset_convexHull Rat _ hvI) ?_))))
      ext coord; simp [scaleVec]
  . intro hEx
    cases hEx with | intro t h1 =>
    cases h1 with | intro z h2 =>
    have ht0 := h2.1
    have ht1 := h2.2.1
    have hz := h2.2.2.1
    rw [h2.2.2.2]
    have hzP : Membership.mem (knapsackPolytope c eps) z := convexHull_mono (Set.subset_insert _ _) hz
    have hxP : Membership.mem (knapsackPolytope c eps) (xStar eps) :=
      subset_convexHull Rat _ (Set.mem_insert _ _)
    rw [scaleVec_eq_smul, scaleVec_eq_smul]
    exact convex_convexHull Rat _ hzP hxP (by linarith) ht0 (by linarith)

/-- Monotonicity of `knapsackPolytope c eps` in `eps` when `halfOnesVec n in knapsackIntHull c`. -/
theorem knapsackPolytope_mono_eps {n : Nat} {c : Fin n -> Nat}
    (hhalf : Membership.mem (knapsackIntHull c) (halfOnesVec n)) {e1 e2 : Rat}
    (he1 : 0 <= e1) (he12 : e1 <= e2) :
    knapsackPolytope c e1 <= knapsackPolytope c e2 := by
  refine convexHull_min ?_ (convex_convexHull Rat _)
  intro y hy
  rcases hy with rfl | hyI
  . by_cases he2 : e2 = 0
    . have he1z : e1 = 0 := le_antisymm (by linarith) he1
      have hx0 : xStar (n := n) e1 = halfOnesVec n := by ext i; simp [xStar, halfOnesVec, he1z]
      rw [hx0]; exact convexHull_mono (Set.subset_insert _ _) hhalf
    . have he2pos : 0 < e2 := lt_of_le_of_ne (le_trans he1 he12) (Ne.symm he2)
      let t : Rat := e1 / e2
      have ht0 : 0 <= t := div_nonneg he1 (le_of_lt he2pos)
      have ht1 : t <= 1 := (div_le_one he2pos).mpr he12
      have het : e1 = e2 * t := by unfold t; field_simp [ne_of_gt he2pos]
      rw [het, xStar_mul_eq_combo, scaleVec_eq_smul, scaleVec_eq_smul]
      exact convex_convexHull Rat _ (convexHull_mono (Set.subset_insert _ _) hhalf)
        (subset_convexHull Rat _ (Set.mem_insert _ _)) (by linarith) ht0 (by linarith)
  . exact subset_convexHull Rat _ (Set.mem_insert_of_mem _ hyI)

/-- For `0 < n` and `-1/2 < eps < 1/2`, the integer points of `knapsackPolytope c eps`
are exactly `knapsackIntSet c`. -/
theorem knapsackPolytope_inter_integerPoints {n : Nat} (hn : 0 < n) (c : Fin n -> Nat)
    {eps : Rat} (hlo : -(1 : Rat) / 2 < eps) (hhi : eps < (1 : Rat) / 2) :
    Set.inter (knapsackPolytope c eps) (integerPoints n) = knapsackIntSet c := by
  ext y
  constructor
  . intro hEx
    have hyP := hEx.1
    have hyInt := hEx.2
    have hcombo := (mem_knapsackPolytope_iff_combo c eps y).mp hyP
    cases hcombo with | intro t h1 =>
    cases h1 with | intro z h2 =>
    have ht0 := h2.1
    have ht1 := h2.2.1
    have hz := h2.2.2.1
    have hy_eq := h2.2.2.2
    by_cases htzero : t = 0
    . have hyz : y = z := by
        rw [hy_eq]; ext i; simp [scaleVec, htzero]
      rw [hyz] at hyInt
      have hcube := knapsackIntHull_subset_unitCube c hz
      have h01 : forall i : Fin n, IsZeroOne (z i) := by
        intro i
        cases hyInt with | intro zv hzv =>
        have hzi : z i = (zv i : Rat) := (congrFun hzv i).symm
        have hlo_i := (hcube i).1
        have hhi_i := (hcube i).2
        rw [hzi] at hlo_i hhi_i
        have hle0 : (0 : Int) <= zv i := by exact_mod_cast hlo_i
        have hle1 : zv i <= (1 : Int) := Int.cast_le.mp hhi_i
        have hcases : zv i = 0 \/ zv i = 1 := by omega
        rcases hcases with h0 | h1
        . left; rw [hzi, h0]; simp
        . right; rw [hzi, h1]; simp
      rw [hyz]
      exact And.intro h01 (dotProduct_le_half_of_mem_knapsackIntHull c hz)
    . have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htzero)
      let i0 : Fin n := Fin.mk 0 hn
      have hcube := knapsackIntHull_subset_unitCube c hz i0
      have hy0_gt : 0 < y i0 := by
        rw [hy_eq]
        simp only [Pi.add_apply, scaleVec, xStar]
        have h1 : 0 <= (1 - t) * z i0 := mul_nonneg (by linarith) hcube.1
        have h2 : 0 < t * ((1 : Rat) / 2 + eps) := mul_pos htpos (by linarith)
        linarith
      have hy0_lt : y i0 < 1 := by
        rw [hy_eq]
        simp only [Pi.add_apply, scaleVec, xStar]
        have h1 : (1 - t) * z i0 <= (1 - t) * 1 := mul_le_mul_of_nonneg_left hcube.2 (by linarith)
        have h2 : t * ((1 : Rat) / 2 + eps) < t * 1 := mul_lt_mul_of_pos_left (by linarith) htpos
        linarith
      cases hyInt with | intro zv hzv =>
      have hy0_eq : y i0 = (zv i0 : Rat) := (congrFun hzv i0).symm
      rw [hy0_eq] at hy0_gt hy0_lt
      have hgt0 : (0 : Int) < zv i0 := Int.cast_pos.mp hy0_gt
      have hlt1 : zv i0 < (1 : Int) := Int.cast_lt.mp hy0_lt
      omega
  . intro hy
    exact And.intro (subset_convexHull Rat _ (Set.mem_insert_of_mem _ hy))
      (zeroOneVectors_subset_intVectors (Fin n) hy.1)

/-- `integerHull (knapsackPolytope c eps) = knapsackIntHull c` for `n > 0` and `-1/2 < eps < 1/2`. -/
theorem integerHull_knapsackPolytope {n : Nat} (hn : 0 < n) (c : Fin n -> Nat)
    {eps : Rat} (hlo : -(1 : Rat) / 2 < eps) (hhi : eps < (1 : Rat) / 2) :
    integerHull (knapsackPolytope c eps) = knapsackIntHull c := by
  have h := knapsackPolytope_inter_integerPoints hn c hlo hhi
  unfold integerHull knapsackIntHull
  exact congrArg (convexHull Rat) h

private theorem knapsackIntHull_int_hrep {n : Nat} (c : Fin n -> Nat) :
    exists (m : Nat) (a : Fin m -> Fin n -> Int) (d : Fin m -> Int),
      knapsackIntHull c = {x | forall j : Fin m, dotProduct (intVecToRat (a j)) x <= (d j : Rat)} := by
  have hI_raw := knapsackIntHull_isRationalPolyhedron c
  cases hI_raw with | intro m h1 =>
  cases h1 with | intro A h2 =>
  cases h2 with | intro b hPeq =>
  have hcl : forall r : Fin m,
      exists (D : Nat) (ar : Fin n -> Int), 0 < D /\
        (forall j : Fin n, (D : Rat) * A r j = (ar j : Rat)) := by
    intro r; have h := clear_den_l1_bound (A r)
    exact Exists.intro (Finset.prod Finset.univ (fun j => (A r j).den))
      (Exists.intro (fun j => Classical.choose (h.2.1 j))
        (And.intro h.1 fun j => (Classical.choose_spec (h.2.1 j)).1))
  let D : Fin m -> Nat := fun r => Classical.choose (hcl r)
  let a : Fin m -> Fin n -> Int := fun r => Classical.choose (Classical.choose_spec (hcl r))
  have hDa : forall r : Fin m, 0 < D r /\
      forall j : Fin n, (D r : Rat) * A r j = (a r j : Rat) := fun r =>
    Classical.choose_spec (Classical.choose_spec (hcl r))
  let d : Fin m -> Int := fun r => Int.floor ((D r : Rat) * b r)
  refine Exists.intro m (Exists.intro a (Exists.intro d ?_))
  ext x
  have hdot : forall r (v : Fin n -> Rat),
      dotProduct (intVecToRat (a r)) v = (D r : Rat) * dotProduct (A r) v := by
    intro r v; unfold dotProduct intVecToRat; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [<- (hDa r).2 j]; ring
  constructor
  . intro hx r
    have hconv : Convex Rat {y : Fin n -> Rat | dotProduct (intVecToRat (a r)) y <= (d r : Rat)} :=
      convex_halfSpace_le (IsLinearMap.mk (dotProduct_add _) (fun t v => dotProduct_smul t _ v)) _
    refine convexHull_min ?_ hconv hx
    intro v hv
    have hvP : Membership.mem (knapsackIntHull c) v := subset_convexHull Rat _ hv
    rw [hPeq] at hvP
    have hDpos : (0 : Rat) < (D r : Rat) := Nat.cast_pos.mpr (hDa r).1
    cases dotProduct_intVec_integerPoints (a r) (zeroOneVectors_subset_intVectors (Fin n) hv.1)
      with | intro z hz =>
    have hzle : (z : Rat) <= (D r : Rat) * b r := by
      rw [<- hz, hdot r v]; exact mul_le_mul_of_nonneg_left (hvP r) (le_of_lt hDpos)
    change dotProduct (intVecToRat (a r)) v <= (d r : Rat)
    rw [hz]; exact Int.cast_le.mpr (Int.le_floor.mpr hzle)
  . intro hx
    rw [hPeq]; intro r
    have hDpos : (0 : Rat) < (D r : Rat) := Nat.cast_pos.mpr (hDa r).1
    have hfl : (d r : Rat) <= (D r : Rat) * b r := Int.floor_le _
    have hle : (D r : Rat) * dotProduct (A r) x <= (D r : Rat) * b r := by
      rw [<- hdot r x]; exact le_trans (hx r) hfl
    exact le_of_mul_le_mul_left hle hDpos

private theorem dotProduct_shift_coord {n : Nat} (a : Fin n -> Int) (i0 : Fin n) (s : Int)
    (v : Fin n -> Rat) :
    dotProduct (intVecToRat (fun j => a j + s * (if j = i0 then 1 else 0))) v =
      dotProduct (intVecToRat a) v + (s : Rat) * v i0 := by
  unfold dotProduct intVecToRat
  have h1 : Finset.sum Finset.univ (fun j =>
      ((a j + s * (if j = i0 then (1 : Int) else 0) : Int) : Rat) * v j) =
      Finset.sum Finset.univ (fun j => (a j : Rat) * v j) +
      Finset.sum Finset.univ (fun j => (s : Rat) * (if j = i0 then v j else 0)) := by
    rw [<- Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = i0 <;> simp [hj]; ring
  rw [h1]
  have hsingle : Finset.sum Finset.univ (fun j => (s : Rat) * (if j = i0 then v j else 0)) =
      (s : Rat) * v i0 := by
    rw [Finset.sum_eq_single i0]
    . simp
    . intro j _ hj; simp [hj]
    . intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hsingle]

private theorem facet_two_round_drop {n : Nat} (hn : 0 < n) (c : Fin n -> Nat)
    {eps : Rat} (hlo : -(1 : Rat) / 2 < eps) (hhi : eps < (1 : Rat) / 2)
    (a : Fin n -> Int) (d : Int)
    (hK : forall z, Membership.mem (knapsackIntHull c) z -> dotProduct (intVecToRat a) z <= (d : Rat))
    {M : Int} (hM : dotProduct (intVecToRat a) (xStar eps) <= (M : Rat)) (hdM : d <= M)
    {r : Nat} {B : Int} (hdB : d < B)
    (hB : forall y, Membership.mem (gcClosureIter (knapsackPolytope c eps) r) y ->
      dotProduct (intVecToRat a) y <= (B : Rat)) :
    forall y, Membership.mem (gcClosureIter (knapsackPolytope c eps) (r + 2)) y ->
      dotProduct (intVecToRat a) y <= ((B - 1 : Int) : Rat) := by
  let P := knapsackPolytope c eps
  let i0 : Fin n := Fin.mk 0 hn
  let e0 : Fin n -> Int := fun j => if j = i0 then 1 else 0
  let aPlus : Fin n -> Int := fun j => a j + 1 * e0 j
  let aMinus : Fin n -> Int := fun j => a j + (-1) * e0 j
  let gap : Rat := ((M - d : Int) : Rat) + 1
  have hgap_pos : 0 < gap := by
    have h0 : (0 : Rat) <= ((M - d : Int) : Rat) := by exact_mod_cast (by omega : (0 : Int) <= M - d)
    unfold gap; linarith
  have hg_eq : gap = (M : Rat) - (d : Rat) + 1 := by unfold gap; push_cast; ring
  let tCut : Rat := 1 / (2 * gap)
  have htCut_pos : 0 < tCut := div_pos (by norm_num) (by linarith)
  let slack1 : Rat := min ((1 : Rat) / 2) (tCut * ((1 : Rat) / 2 - eps))
  let betaPlus : Rat := (B : Rat) + 1 - slack1
  let slack2 : Rat := min ((1 : Rat) / 2) (tCut * ((1 : Rat) / 2 + eps))
  let betaMinus : Rat := (B : Rat) - slack2
  have hPlus_valid : forall y, Membership.mem (gcClosureIter P r) y ->
      dotProduct (intVecToRat aPlus) y <= betaPlus := by
    intro y hy
    have hcombo := (mem_knapsackPolytope_iff_combo c eps y).mp
      (gcClosureIter_antitone P (Nat.zero_le r) hy)
    cases hcombo with | intro t h1 =>
    cases h1 with | intro z h2 =>
    have ht0 := h2.1
    have hz := h2.2.2.1
    rw [h2.2.2.2]
    have hcube := knapsackIntHull_subset_unitCube c hz i0
    rw [dotProduct_shift_coord a i0 1]
    have hyB : dotProduct (intVecToRat a) (scaleVec (1 - t) z + scaleVec t (xStar eps)) <= (B : Rat) := by
      rw [<- h2.2.2.2]; exact hB _ hy
    have hcoord : (scaleVec (1 - t) z + scaleVec t (xStar eps) : Fin n -> Rat) i0 =
        (1 - t) * z i0 + t * ((1 : Rat) / 2 + eps) := by
      simp only [Pi.add_apply, scaleVec, xStar]
    rw [hcoord]
    by_cases ht_small : t <= tCut
    . have hcomb : dotProduct (intVecToRat a) (scaleVec (1 - t) z + scaleVec t (xStar eps)) <=
          (1 - t) * (d : Rat) + t * (M : Rat) := by
        rw [scaleVec_eq_smul, scaleVec_eq_smul, dotProduct_add, dotProduct_smul, dotProduct_smul,
          smul_eq_mul, smul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hK z hz) (by linarith))
          (mul_le_mul_of_nonneg_left hM ht0)
      have hB1 : (d : Rat) + 1 <= (B : Rat) := by exact_mod_cast (by omega : d + 1 <= B)
      have h1 : (1 - t) * z i0 <= (1 - t) * 1 := mul_le_mul_of_nonneg_left hcube.2 (by linarith)
      have h2 : t * ((1 : Rat) / 2 + eps) <= t * 1 := mul_le_mul_of_nonneg_left (by linarith) ht0
      have h3 : (1 - t) * (d : Rat) + (1 - t) * 1 <= (1 - t) * (B : Rat) := by nlinarith
      have h4 : t * (M : Rat) + t * 1 <= t * (B : Rat) + t * gap := by
        have : (M : Rat) + 1 <= (B : Rat) + gap := by rw [hg_eq]; linarith
        nlinarith
      have htg : t * gap <= (1 : Rat) / 2 := by
        calc t * gap <= tCut * gap := mul_le_mul_of_nonneg_right ht_small (le_of_lt hgap_pos)
          _ = (1 : Rat) / 2 := by unfold tCut; field_simp [ne_of_gt hgap_pos]
      have hsl : slack1 <= (1 : Rat) / 2 := min_le_left _ _
      unfold betaPlus; linarith
    . have ht_gt : tCut <= t := le_of_not_ge ht_small
      have h1 : (1 - t) * z i0 <= (1 - t) * 1 := mul_le_mul_of_nonneg_left hcube.2 (by linarith)
      have htsl : slack1 <= t * ((1 : Rat) / 2 - eps) :=
        le_trans (min_le_right _ _) (mul_le_mul_of_nonneg_right ht_gt (by linarith))
      unfold betaPlus; linarith
  have hMinus_valid : forall y, Membership.mem (gcClosureIter P r) y ->
      dotProduct (intVecToRat aMinus) y <= betaMinus := by
    intro y hy
    have hcombo := (mem_knapsackPolytope_iff_combo c eps y).mp
      (gcClosureIter_antitone P (Nat.zero_le r) hy)
    cases hcombo with | intro t h1 =>
    cases h1 with | intro z h2 =>
    have ht0 := h2.1
    have hz := h2.2.2.1
    rw [h2.2.2.2]
    have hcube := knapsackIntHull_subset_unitCube c hz i0
    rw [dotProduct_shift_coord a i0 (-1)]
    have hyB : dotProduct (intVecToRat a) (scaleVec (1 - t) z + scaleVec t (xStar eps)) <= (B : Rat) := by
      rw [<- h2.2.2.2]; exact hB _ hy
    have hcoord : (scaleVec (1 - t) z + scaleVec t (xStar eps) : Fin n -> Rat) i0 =
        (1 - t) * z i0 + t * ((1 : Rat) / 2 + eps) := by
      simp only [Pi.add_apply, scaleVec, xStar]
    rw [hcoord]
    by_cases ht_small : t <= tCut
    . have hcomb : dotProduct (intVecToRat a) (scaleVec (1 - t) z + scaleVec t (xStar eps)) <=
          (1 - t) * (d : Rat) + t * (M : Rat) := by
        rw [scaleVec_eq_smul, scaleVec_eq_smul, dotProduct_add, dotProduct_smul, dotProduct_smul,
          smul_eq_mul, smul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hK z hz) (by linarith))
          (mul_le_mul_of_nonneg_left hM ht0)
      have hB1 : (d : Rat) <= (B : Rat) - 1 := by exact_mod_cast (by omega : d <= B - 1)
      have h1 : 0 <= (1 - t) * z i0 := mul_nonneg (by linarith) hcube.1
      have h2 : 0 <= t * ((1 : Rat) / 2 + eps) := mul_nonneg ht0 (by linarith)
      have h3 : (1 - t) * (d : Rat) <= (1 - t) * ((B : Rat) - 1) := by nlinarith
      have h4 : t * (M : Rat) <= t * ((B : Rat) - 1) + t * gap := by
        have : (M : Rat) <= (B : Rat) - 1 + gap := by rw [hg_eq]; linarith
        nlinarith
      have htg : t * gap <= (1 : Rat) / 2 := by
        calc t * gap <= tCut * gap := mul_le_mul_of_nonneg_right ht_small (le_of_lt hgap_pos)
          _ = (1 : Rat) / 2 := by unfold tCut; field_simp [ne_of_gt hgap_pos]
      have hsl : slack2 <= (1 : Rat) / 2 := min_le_left _ _
      unfold betaMinus; linarith
    . have ht_gt : tCut <= t := le_of_not_ge ht_small
      have h1 : 0 <= (1 - t) * z i0 := mul_nonneg (by linarith) hcube.1
      have htsl : slack2 <= t * ((1 : Rat) / 2 + eps) :=
        le_trans (min_le_right _ _) (mul_le_mul_of_nonneg_right ht_gt (by linarith))
      unfold betaMinus; linarith
  have hslack1_pos : 0 < slack1 := lt_min (by norm_num) (mul_pos htCut_pos (by linarith))
  have hslack2_pos : 0 < slack2 := lt_min (by norm_num) (mul_pos htCut_pos (by linarith))
  have hflPlus : Int.floor betaPlus <= B := by
    refine Int.lt_add_one_iff.mp (Int.cast_lt.mp (lt_of_le_of_lt (Int.floor_le betaPlus) ?_))
    unfold betaPlus; push_cast; linarith
  have hflMinus : Int.floor betaMinus <= B - 1 := by
    have hlt : Int.floor betaMinus < B :=
      Int.cast_lt.mp (lt_of_le_of_lt (Int.floor_le betaMinus) (by unfold betaMinus; linarith))
    omega
  have hr1 : forall y, Membership.mem (gcClosureIter P (r + 1)) y ->
      dotProduct (intVecToRat a) y <= (B : Rat) - (1 : Rat) / 2 := by
    intro y hy
    have hp := le_trans (hy.2 aPlus betaPlus hPlus_valid) (Int.cast_le.mpr hflPlus)
    have hm := le_trans (hy.2 aMinus betaMinus hMinus_valid) (Int.cast_le.mpr hflMinus)
    have hsum : dotProduct (intVecToRat aPlus) y + dotProduct (intVecToRat aMinus) y =
        2 * dotProduct (intVecToRat a) y := by
      unfold aPlus aMinus e0
      rw [dotProduct_shift_coord a i0 1, dotProduct_shift_coord a i0 (-1)]
      push_cast; ring
    push_cast at hm; linarith
  intro y hy
  have hcut := hy.2 a ((B : Rat) - (1 : Rat) / 2) hr1
  have hlt : Int.floor ((B : Rat) - (1 : Rat) / 2) < B :=
    Int.cast_lt.mp (lt_of_le_of_lt (Int.floor_le _) (by linarith))
  exact le_trans hcut (Int.cast_le.mpr (by omega))

/-- For `n > 0` and `-1/2 < eps < 1/2`, `knapsackPolytope c eps` always has finite Chvatal rank. -/
theorem knapsackPolytope_finite_chvatalRank {n : Nat} (hn : 0 < n) (c : Fin n -> Nat)
    {eps : Rat} (hlo : -(1 : Rat) / 2 < eps) (hhi : eps < (1 : Rat) / 2) :
    exists k : Nat, gcClosureIter (knapsackPolytope c eps) k = integerHull (knapsackPolytope c eps) := by
  let P := knapsackPolytope c eps
  have hI_raw := knapsackIntHull_int_hrep c
  cases hI_raw with | intro m h1 =>
  cases h1 with | intro a h2 =>
  cases h2 with | intro d hIeq =>
  have hK : forall j : Fin m, forall z, Membership.mem (knapsackIntHull c) z ->
      dotProduct (intVecToRat (a j)) z <= (d j : Rat) := by
    intro j z hz; rw [hIeq] at hz; exact hz j
  let M : Fin m -> Int := fun j => max (d j) (Int.ceil (dotProduct (intVecToRat (a j)) (xStar eps)))
  have hM : forall j : Fin m,
      dotProduct (intVecToRat (a j)) (xStar eps) <= (M j : Rat) /\ d j <= M j := fun j =>
    And.intro (le_trans (Int.le_ceil _) (Int.cast_le.mpr (le_max_right _ _))) (le_max_left _ _)
  have hstart : forall j : Fin m, forall y, Membership.mem P y ->
      dotProduct (intVecToRat (a j)) y <= (M j : Rat) := by
    intro j y hy
    have hconv : Convex Rat {z : Fin n -> Rat | dotProduct (intVecToRat (a j)) z <= (M j : Rat)} :=
      convex_halfSpace_le (IsLinearMap.mk (dotProduct_add _) (fun t v => dotProduct_smul t _ v)) _
    refine convexHull_min ?_ hconv hy
    intro v hv
    rcases hv with rfl | hvI
    . exact (hM j).1
    . exact le_trans (hK j _ (subset_convexHull Rat _ hvI)) (Int.cast_le.mpr (hM j).2)
  have hdrop : forall j : Fin m, forall t : Nat, t <= (M j - d j).toNat ->
      forall y, Membership.mem (gcClosureIter P (2 * t)) y ->
        dotProduct (intVecToRat (a j)) y <= ((M j - (t : Int) : Int) : Rat) := by
    intro j t; induction t with
    | zero => intro _ y hy; simpa using hstart j y hy
    | succ t ih =>
      intro ht y hy
      have hprev := ih (Nat.le_of_succ_le ht)
      have hdB : d j < M j - (t : Int) := by omega
      have hstep := facet_two_round_drop hn c hlo hhi (a j) (d j) (hK j)
        (hM j).1 (hM j).2 hdB hprev
      have hcast : M j - ((t + 1 : Nat) : Int) = (M j - (t : Int)) - 1 := by omega
      rw [hcast]; exact hstep y hy
  let K : Nat := 2 * Finset.sup Finset.univ (fun j : Fin m => (M j - d j).toNat)
  refine Exists.intro K ?_
  apply Set.Subset.antisymm
  . rw [integerHull_knapsackPolytope hn c hlo hhi, hIeq]
    intro y hy j
    let tj : Nat := (M j - d j).toNat
    have h2tj : 2 * tj <= K :=
      Nat.mul_le_mul_left 2 (Finset.le_sup (f := fun j : Fin m => (M j - d j).toNat) (Finset.mem_univ j))
    have hle := hdrop j tj (le_refl tj) y (gcClosureIter_antitone P h2tj hy)
    have hEq : M j - (tj : Int) = d j := by have hdm := (hM j).2; unfold tj; omega
    rwa [hEq] at hle
  . exact integerHull_subset_gcClosureIter (convex_convexHull Rat _) K

end KnapsackPolytope

/-! ## Section 4: Critical Vectors, `L_c(eps)`, Repairs, Lemma 3, and Ratio Threshold -/

section CriticalVectors

/-- A vector `ctilde : Fin n -> Int` is `x*(eps)`-critical for weights `c` when `Ne ctilde 0`
and `ctilde . x <= ctilde . x*(eps)` for all `x in K_I(c)`. -/
def IsCritical {n : Nat} (c : Fin n -> Nat) (eps : Rat) (ctilde : Fin n -> Int) : Prop :=
  Ne ctilde 0 /\
    forall x, Membership.mem (knapsackIntSet c) x ->
      dotProduct (intVecToRat ctilde) x <= dotProduct (intVecToRat ctilde) (xStar eps)

/-- Set of `l1` norms realized by nonnegative `x*(eps)`-critical integer vectors (`Ne ctilde 0`). -/
def criticalSet {n : Nat} (c : Fin n -> Nat) (eps : Rat) : Set Nat :=
  {L : Nat | exists ctilde : Fin n -> Int,
    (forall i, 0 <= ctilde i) /\ IsCritical c eps ctilde /\ l1NormInt ctilde = L}

/-- Minimum `l1` norm `L_c(eps)` of a nonnegative `x*(eps)`-critical vector. -/
noncomputable def minCriticalL1 {n : Nat} (c : Fin n -> Nat) (eps : Rat) : Nat :=
  sInf (criticalSet c eps)

/-- If `Ne c 0` and `0 <= eps`, `c` itself is critical so `criticalSet c eps` is nonempty. -/
theorem criticalSet_nonempty {n : Nat} {c : Fin n -> Nat} (hc : Ne c 0)
    {eps : Rat} (heps : 0 <= eps) : (criticalSet c eps).Nonempty := by
  let cInt : Fin n -> Int := fun i => (c i : Int)
  refine Exists.intro (l1NormInt cInt) (Exists.intro cInt
    (And.intro (fun i => Int.natCast_nonneg (c i)) (And.intro (And.intro ?_ ?_) rfl)))
  . intro h0; apply hc; ext i; exact Int.ofNat.inj (congrFun h0 i)
  . intro x hx
    have hcEq : intVecToRat cInt = natVecToRat c := by
      ext i; simp [intVecToRat, natVecToRat, cInt]
    rw [hcEq, dotProduct_natVec_xStar]
    refine le_trans hx.2 ?_
    have hhalf : (l1NormNat c : Rat) / 2 = ((1 : Rat) / 2) * (l1NormNat c : Rat) := by ring
    rw [hhalf]
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-- `L_c(eps)` is attained by some nonnegative `x*(eps)`-critical vector when `Ne c 0` and `eps >= 0`. -/
theorem exists_minCritical_witness {n : Nat} {c : Fin n -> Nat} (hc : Ne c 0)
    {eps : Rat} (heps : 0 <= eps) :
    exists ctilde : Fin n -> Int,
      (forall i, 0 <= ctilde i) /\ IsCritical c eps ctilde /\ l1NormInt ctilde = minCriticalL1 c eps :=
  Nat.sInf_mem (criticalSet_nonempty hc heps)

/-- If `c = 0` and `eps < 1/2`, then `criticalSet c eps` is empty so `minCriticalL1 c eps = 0`. -/
theorem minCriticalL1_zero_of_c_zero {n : Nat} {c : Fin n -> Nat} (hc0 : l1NormNat c = 0)
    {eps : Rat} (heps : eps < (1 : Rat) / 2) : minCriticalL1 c eps = 0 := by
  have hc_coord : forall i : Fin n, c i = 0 := fun i => by
    unfold l1NormNat at hc0; exact Finset.sum_eq_zero_iff.mp hc0 i (Finset.mem_univ i)
  have hnotmem : forall L : Nat, Not (Membership.mem (criticalSet c eps) L) := by
    intro L hEx
    cases hEx with | intro ct hct =>
    have hct_nn := hct.1
    have hct_crit := hct.2.1
    have hct_pos : exists i0 : Fin n, 0 < ct i0 := by
      by_cases hall : forall i, ct i = 0
      . exact False.elim (hct_crit.1 (funext hall))
      . cases Classical.not_forall.mp hall with | intro i0 hi0 =>
        exact Exists.intro i0 (lt_of_le_of_ne (hct_nn i0) (Ne.symm hi0))
    let S : Finset (Fin n) := Finset.univ.filter (fun i => 0 < ct i)
    have hS_mem : Membership.mem (knapsackIntSet c) (zeroOneVec S) := by
      refine And.intro (zeroOneVec_isZeroOne S) ?_
      rw [dotProduct_natVec_zeroOneVec]
      have hs0 : Finset.sum S c = 0 := Finset.sum_eq_zero fun i _ => hc_coord i
      rw [hs0, hc0]; norm_num
    have hdot_S := hct_crit.2 _ hS_mem
    rw [dotProduct_intVec_zeroOneVec, dotProduct_intVec_xStar] at hdot_S
    have hsum_pos : (0 : Rat) < ((Finset.sum S ct : Int) : Rat) := by
      cases hct_pos with | intro i0 hi0 =>
      have hi0S : Membership.mem S i0 := Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) hi0)
      exact Int.cast_pos.mpr (lt_of_lt_of_le hi0 (Finset.single_le_sum (fun i _ => hct_nn i) hi0S))
    have hall_eq : dotProduct (intVecToRat ct) (allOnesVec n) = ((Finset.sum S ct : Int) : Rat) := by
      unfold dotProduct intVecToRat allOnesVec
      rw [Int.cast_sum]
      have hf : Finset.sum S ct = Finset.sum Finset.univ (fun i => if 0 < ct i then ct i else 0) := by
        unfold S; rw [Finset.sum_filter]
      rw [<- Int.cast_sum, hf, Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : 0 < ct i
      . simp [hi]
      . have h0 : ct i = 0 := le_antisymm (le_of_not_gt hi) (hct_nn i); simp [h0]
    rw [hall_eq] at hdot_S
    nlinarith
  have hempty : criticalSet c eps = EmptyCollection.emptyCollection :=
    Set.eq_empty_iff_forall_notMem.mpr hnotmem
  unfold minCriticalL1; rw [hempty]; simp

/-- **Lemma 2 (`lem2_posPart_critical`).** If `0 < 1/2 + eps` and `ctilde` is `x*(eps)`-critical,
then its positive part `posPartInt ctilde` is also `x*(eps)`-critical (in particular nonzero!) and
has `l1NormInt (posPartInt ctilde) <= l1NormInt ctilde`. -/
theorem lem2_posPart_critical {n : Nat} {c : Fin n -> Nat} {eps : Rat}
    (heps : 0 < (1 : Rat) / 2 + eps) {ctilde : Fin n -> Int}
    (hcrit : IsCritical c eps ctilde) :
    IsCritical c eps (posPartInt ctilde) /\ l1NormInt (posPartInt ctilde) <= l1NormInt ctilde := by
  have hpos_ne : Ne (posPartInt ctilde) 0 := by
    intro hzero
    have hall_le : forall i : Fin n, ctilde i <= 0 := fun i => by
      have hi : posPartInt ctilde i = 0 := congrFun hzero i
      unfold posPartInt posPartNat at hi; omega
    have hex_neg : exists i0 : Fin n, ctilde i0 < 0 := by
      by_cases h : forall i : Fin n, ctilde i = 0
      . exact False.elim (hcrit.1 (funext h))
      . cases Classical.not_forall.mp h with | intro i0 hi0 =>
        exact Exists.intro i0 (lt_of_le_of_ne (hall_le i0) hi0)
    cases hex_neg with | intro i0 hi0 =>
    have hsum_neg : dotProduct (intVecToRat ctilde) (allOnesVec n) < 0 := by
      unfold dotProduct intVecToRat allOnesVec
      have hterm_le : forall i : Fin n, (ctilde i : Rat) * 1 <= 0 := fun i => by
        rw [mul_one]; exact Int.cast_nonpos.mpr (hall_le i)
      have hi0_lt : (ctilde i0 : Rat) * 1 < 0 := by rw [mul_one]; exact Int.cast_lt.mpr hi0
      calc Finset.sum Finset.univ (fun i => (ctilde i : Rat) * 1)
          = (ctilde i0 : Rat) * 1 +
              Finset.sum (Finset.univ.erase i0) (fun i => (ctilde i : Rat) * 1) := by
            rw [<- Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        _ < 0 + 0 := add_lt_add_of_lt_of_le hi0_lt (Finset.sum_nonpos fun i _ => hterm_le i)
        _ = 0 := add_zero 0
    have hstar_neg : dotProduct (intVecToRat ctilde) (xStar eps) < 0 := by
      rw [dotProduct_intVec_xStar]; exact mul_neg_of_pos_of_neg heps hsum_neg
    have h0 := hcrit.2 0 (zero_mem_knapsackIntSet c)
    rw [dotProduct_zero] at h0; linarith
  refine And.intro (And.intro hpos_ne fun x hx => ?_) ?_
  . let y : Fin n -> Rat := fun i => if 0 <= ctilde i then x i else 0
    have hy01 : forall i : Fin n, IsZeroOne (y i) := fun i => by
      unfold y; by_cases hi : 0 <= ctilde i <;> simp [hi, hx.1 i, isZeroOne_zero]
    have hyle : forall i : Fin n, y i <= x i := fun i => by
      unfold y; by_cases hi : 0 <= ctilde i <;> simp [hi, (hx.1 i).nonneg]
    have hyK := knapsackIntSet_downward_closed c hx hy01 hyle
    have hdot_y : dotProduct (intVecToRat (posPartInt ctilde)) x =
        dotProduct (intVecToRat ctilde) y := by
      unfold dotProduct intVecToRat posPartInt posPartNat y
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : 0 <= ctilde i
      . simp only [hi, ite_true]; congr 1; exact Int.cast_inj.mpr (Int.toNat_of_nonneg hi)
      . have ht0 : (ctilde i).toNat = 0 := Int.toNat_eq_zero.mpr (le_of_not_ge hi); simp [hi, ht0]
    have hdot_xstar : dotProduct (intVecToRat ctilde) (xStar eps) <=
        dotProduct (intVecToRat (posPartInt ctilde)) (xStar eps) := by
      unfold dotProduct intVecToRat posPartInt posPartNat xStar
      refine Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (Int.cast_le.mpr (Int.self_le_toNat _)) (le_of_lt heps)
    calc dotProduct (intVecToRat (posPartInt ctilde)) x
        = dotProduct (intVecToRat ctilde) y := hdot_y
      _ <= dotProduct (intVecToRat ctilde) (xStar eps) := hcrit.2 y hyK
      _ <= dotProduct (intVecToRat (posPartInt ctilde)) (xStar eps) := hdot_xstar
  . rw [l1NormInt_posPartInt]; exact l1NormNat_posPart_le ctilde

/-- Any critical vector `ctilde` has `l1NormInt ctilde >= minCriticalL1 c eps` when `0 < 1/2 + eps`. -/
theorem minCriticalL1_le_of_isCritical {n : Nat} {c : Fin n -> Nat} {eps : Rat}
    (heps : 0 < (1 : Rat) / 2 + eps) {ctilde : Fin n -> Int}
    (hcrit : IsCritical c eps ctilde) :
    minCriticalL1 c eps <= l1NormInt ctilde := by
  have hpos := lem2_posPart_critical heps hcrit
  have hmem : Membership.mem (criticalSet c eps) (l1NormInt (posPartInt ctilde)) :=
    Exists.intro (posPartInt ctilde) (And.intro (fun _ => Int.natCast_nonneg _)
      (And.intro hpos.1 rfl))
  exact le_trans (Nat.sInf_le hmem) hpos.2

/-- **Page-5 Non-Monotonicity Witness (`[RS12-E1]`).** At `n = 3, c = (1, 1, 1), eps = 1/4`,
`x*(1/4) = (3/4, 3/4, 3/4)` lies in `P(c, eps)` and `(0, 0, 0) <= (3/4, 3/4, 0) <= x*(1/4)`,
yet `(3/4, 3/4, 0)` does NOT belong to `P(c, eps)`, refuting the published p. 5 claim that
`P(c, eps)` is downward closed. -/
theorem p5_nonmonotone_witness :
    let c : Fin 3 -> Nat := fun _ => 1
    let eps : Rat := (1 : Rat) / 4
    let y : Fin 3 -> Rat := ![((3 : Rat) / 4), ((3 : Rat) / 4), 0]
    Membership.mem (knapsackPolytope c eps) (xStar eps) /\
    (forall i : Fin 3, 0 <= y i /\ y i <= xStar eps i) /\
    Not (Membership.mem (knapsackPolytope c eps) y) := by
  intro c eps y
  refine And.intro (subset_convexHull Rat _ (Set.mem_insert _ _)) (And.intro (fun i => ?_) ?_)
  . fin_cases i <;> simp [y, xStar, eps] <;> norm_num
  . intro hy
    let a : Fin 3 -> Rat := ![1, 1, -1]
    have hK : forall z, Membership.mem (knapsackIntSet c) z -> dotProduct a z <= 1 := by
      intro z hz
      have hsum : z 0 + z 1 + z 2 <= (3 : Rat) / 2 := by
        have hdot := hz.2
        have hl1 : l1NormNat c = 3 := by decide
        rw [hl1] at hdot
        unfold dotProduct natVecToRat c at hdot
        simp only [Fin.sum_univ_three, Nat.cast_one, one_mul] at hdot; linarith
      have hsum_int : z 0 + z 1 + z 2 <= 1 := by
        rcases hz.1 0 with h0 | h0 <;> rcases hz.1 1 with h1 | h1 <;>
          rcases hz.1 2 with h2 | h2 <;> linarith
      have hz2 : 0 <= z 2 := (hz.1 2).nonneg
      unfold dotProduct a
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, one_mul, neg_mul]
      linarith
    have hx : dotProduct a (xStar eps) <= 1 := by
      unfold dotProduct a xStar eps
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    have hconv : Convex Rat {z : Fin 3 -> Rat | dotProduct a z <= 1} :=
      convex_halfSpace_le (IsLinearMap.mk (dotProduct_add _) (fun t v => dotProduct_smul t _ v)) 1
    have hle := convexHull_min (fun z hz => by
      rcases hz with rfl | hzI
      . exact hx
      . exact hK z hzI) hconv hy
    change dotProduct a y <= 1 at hle
    unfold dotProduct a y at hle
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hle
    norm_num at hle

/-- **Page-6 Mixed-Sign Critical Vector Witness (`[RS12-E1, P2-3]`).** At `n = 4, c = (1,1,1,1),
eps = 1/4`, `ctilde = (5, 5, 5, -1)` is `x*(1/4)`-critical with `ctilde . 1 = 14` whereas
`||ctilde||_1 = 16`, refuting the published p. 6 equality `ctilde . 1 = ||ctilde||_1`, while
satisfying the repaired bound `14 >= (2/3) * 15 = 10`. -/
theorem p6_mixed_sign_slope_witness :
    let c : Fin 4 -> Nat := fun _ => 1
    let eps : Rat := (1 : Rat) / 4
    let ctilde : Fin 4 -> Int := ![5, 5, 5, -1]
    IsCritical c eps ctilde /\
    Ne (dotProduct (intVecToRat ctilde) (allOnesVec 4)) (l1NormInt ctilde : Rat) /\
    ((2 : Rat) / 3) * (l1NormNat (posPartNat ctilde) : Rat) <=
      dotProduct (intVecToRat ctilde) (allOnesVec 4) := by
  intro c eps ctilde
  refine And.intro (And.intro ?_ ?_) (And.intro ?_ ?_)
  . intro h0; have h := congrFun h0 0; simp [ctilde] at h
  . intro x hx
    have hsum : x 0 + x 1 + x 2 + x 3 <= 2 := by
      have hd := hx.2; have hl1 : l1NormNat c = 4 := by decide
      rw [hl1] at hd; unfold dotProduct natVecToRat c at hd
      simp only [Fin.sum_univ_four, Nat.cast_one, one_mul] at hd; linarith
    have h0 : 0 <= x 0 := (hx.1 0).nonneg
    have h1 : 0 <= x 1 := (hx.1 1).nonneg
    have h2 : 0 <= x 2 := (hx.1 2).nonneg
    have h3 : 0 <= x 3 := (hx.1 3).nonneg
    unfold dotProduct intVecToRat ctilde xStar eps
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num; linarith
  . intro heq
    unfold dotProduct intVecToRat allOnesVec l1NormInt ctilde at heq
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq
    norm_num at heq
  . unfold dotProduct intVecToRat allOnesVec l1NormNat posPartNat ctilde
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num

/-- **Repaired Negative-Entry Slope Bound (`[RS12-E1, P2-3]`).** Whenever `(1/2) 1 in P_I`
(witnessed by `2 * c(J) = ||c||_1`), `0 <= eps <= 1/4`, and `ctilde : Fin n -> Int` is
`x*(eps)`-critical, downward-closure of `P_I` forces `||ctilde^+||_1 <= (1 + 2*eps)*(ctilde . 1)`
and hence `ctilde . 1 >= (2/3) * ||ctilde^+||_1 >= (2/3) * L_c(eps)`. -/
theorem critical_slope_lower_bound {n : Nat} {c : Fin n -> Nat}
    (hhalf : exists J : Finset (Fin n), 2 * Finset.sum J c = l1NormNat c)
    {eps : Rat} (_heps0 : 0 <= eps) (heps4 : eps <= (1 : Rat) / 4)
    {ctilde : Fin n -> Int} (hcrit : IsCritical c eps ctilde) :
    (l1NormNat (posPartNat ctilde) : Rat) <=
      (1 + 2 * eps) * dotProduct (intVecToRat ctilde) (allOnesVec n) /\
    ((2 : Rat) / 3) * (l1NormNat (posPartNat ctilde) : Rat) <=
      dotProduct (intVecToRat ctilde) (allOnesVec n) := by
  cases hhalf with | intro J hJ =>
  let Jc : Finset (Fin n) := Finset.univ \ J
  have hJc : 2 * Finset.sum Jc c = l1NormNat c := by
    have hsplit : Finset.sum J c + Finset.sum Jc c = l1NormNat c :=
      Finset.sum_add_sum_compl J c
    omega
  let Jpos := J.filter (fun i => 0 < ctilde i)
  let Jcpos := Jc.filter (fun i => 0 < ctilde i)
  have hJpos_mem : Membership.mem (knapsackIntSet c) (zeroOneVec Jpos) := by
    refine And.intro (zeroOneVec_isZeroOne Jpos) ?_
    rw [dotProduct_natVec_zeroOneVec]
    have hsub : Finset.sum Jpos c <= Finset.sum J c :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hq : (2 : Rat) * ((Finset.sum Jpos c : Nat) : Rat) <= (l1NormNat c : Rat) := by
      exact_mod_cast (by omega : 2 * Finset.sum Jpos c <= l1NormNat c)
    linarith
  have hJcpos_mem : Membership.mem (knapsackIntSet c) (zeroOneVec Jcpos) := by
    refine And.intro (zeroOneVec_isZeroOne Jcpos) ?_
    rw [dotProduct_natVec_zeroOneVec]
    have hsub : Finset.sum Jcpos c <= Finset.sum Jc c :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hq : (2 : Rat) * ((Finset.sum Jcpos c : Nat) : Rat) <= (l1NormNat c : Rat) := by
      exact_mod_cast (by omega : 2 * Finset.sum Jcpos c <= l1NormNat c)
    linarith
  have h1 := hcrit.2 _ hJpos_mem
  have h2 := hcrit.2 _ hJcpos_mem
  have hsum_pos : dotProduct (intVecToRat ctilde) (zeroOneVec Jpos) +
      dotProduct (intVecToRat ctilde) (zeroOneVec Jcpos) =
      (l1NormNat (posPartNat ctilde) : Rat) := by
    rw [dotProduct_intVec_zeroOneVec, dotProduct_intVec_zeroOneVec]
    norm_cast
    have hpart : Finset.sum Jpos ctilde + Finset.sum Jcpos ctilde =
        Finset.sum (Finset.univ.filter (fun i => 0 < ctilde i)) ctilde := by
      have hdisj : Disjoint Jpos Jcpos :=
        Finset.disjoint_left.mpr fun i hi1 hi2 =>
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi2).1).2 (Finset.mem_filter.mp hi1).1
      rw [<- Finset.sum_union hdisj]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Jpos, Jcpos, Jc,
        Finset.mem_sdiff]
      tauto
    rw [hpart]; unfold l1NormNat posPartNat
    rw [Nat.cast_sum, Finset.sum_filter (fun i => 0 < ctilde i) ctilde]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : 0 < ctilde i
    . simp only [hi, ite_true]; exact (Int.toNat_of_nonneg (le_of_lt hi)).symm
    . have ht : (ctilde i).toNat = 0 := Int.toNat_eq_zero.mpr (le_of_not_gt hi); simp [hi, ht]
  have havg : (l1NormNat (posPartNat ctilde) : Rat) <=
      2 * dotProduct (intVecToRat ctilde) (xStar eps) := by linarith
  rw [dotProduct_intVec_xStar] at havg
  have hMain : (l1NormNat (posPartNat ctilde) : Rat) <=
      (1 + 2 * eps) * dotProduct (intVecToRat ctilde) (allOnesVec n) := by
    have heq : 2 * (((1 : Rat) / 2 + eps) * dotProduct (intVecToRat ctilde) (allOnesVec n)) =
        (1 + 2 * eps) * dotProduct (intVecToRat ctilde) (allOnesVec n) := by ring
    linarith
  refine And.intro hMain ?_
  have hdot_nonneg : 0 <= dotProduct (intVecToRat ctilde) (allOnesVec n) := by
    have hpos : (0 : Rat) < 1 + 2 * eps := by linarith
    have hnn : (0 : Rat) <= (l1NormNat (posPartNat ctilde) : Rat) := Nat.cast_nonneg _
    nlinarith
  have hbound : (1 + 2 * eps) * dotProduct (intVecToRat ctilde) (allOnesVec n) <=
      ((3 : Rat) / 2) * dotProduct (intVecToRat ctilde) (allOnesVec n) :=
    mul_le_mul_of_nonneg_right (by linarith) hdot_nonneg
  linarith

/-- **Supremum-Free Pure-`Rat` Lemma 3 Step (`[RS12-E1, P2-3]`).** If `(1/2) 1 in P_I`,
`0 < eps_i <= 1/4`, `3 <= gamma`, `gamma / eps_i <= L_c(eps_i)`, and `x*(eps_i) in P^(i)`,
then `x*(eps_i * (1 - 3 / (2 * gamma))) in P^(i + 1)`. -/
theorem lem3_step_pure_rat {n : Nat} {c : Fin n -> Nat}
    (hhalf : exists J : Finset (Fin n), 2 * Finset.sum J c = l1NormNat c)
    {P0 : Set (Fin n -> Rat)} (hP0_conv : Convex Rat P0)
    (hI_sub : knapsackIntHull c <= P0)
    {eps_i gamma : Rat} (heps_pos : 0 < eps_i) (heps4 : eps_i <= (1 : Rat) / 4)
    (hgamma : 3 <= gamma)
    (hL : gamma / eps_i <= (minCriticalL1 c eps_i : Rat))
    {i : Nat} (hx_in : Membership.mem (gcClosureIter P0 i) (xStar eps_i)) :
    Membership.mem (gcClosureIter P0 (i + 1)) (xStar (eps_i * (1 - 3 / (2 * gamma)))) := by
  let t : Rat := 1 - 3 / (2 * gamma)
  have ht0 : 0 <= t := by
    unfold t
    have hdiv : 3 / (2 * gamma) <= (1 : Rat) / 2 := by
      have : (0 : Rat) < 2 * gamma := by linarith
      have : 3 = (3 / (2 * gamma)) * (2 * gamma) := by field_simp [(by linarith : Ne gamma 0)]
      nlinarith
    linarith
  have ht1 : t <= 1 := by
    unfold t; have hdiv : 0 <= 3 / (2 * gamma) := div_nonneg (by norm_num) (by linarith); linarith
  cases hhalf with | intro J hJ =>
  have hJc : 2 * Finset.sum (Finset.univ \ J) c = l1NormNat c := by
    have hsplit : Finset.sum J c + Finset.sum (Finset.univ \ J) c = l1NormNat c :=
      Finset.sum_add_sum_compl J c
    omega
  have hJ_mem : Membership.mem (knapsackIntSet c) (zeroOneVec J) := by
    refine And.intro (zeroOneVec_isZeroOne J) ?_
    rw [dotProduct_natVec_zeroOneVec]
    have hq : (2 : Rat) * ((Finset.sum J c : Nat) : Rat) <= (l1NormNat c : Rat) := by
      exact_mod_cast (le_of_eq hJ)
    linarith
  have hJc_mem : Membership.mem (knapsackIntSet c) (zeroOneVec (Finset.univ \ J)) := by
    refine And.intro (zeroOneVec_isZeroOne _) ?_
    rw [dotProduct_natVec_zeroOneVec]
    have hq : (2 : Rat) * ((Finset.sum (Finset.univ \ J) c : Nat) : Rat) <= (l1NormNat c : Rat) := by
      exact_mod_cast (le_of_eq hJc)
    linarith
  have hhalf_eq : halfOnesVec n =
      scaleVec ((1 : Rat) / 2) (zeroOneVec J) +
      scaleVec ((1 : Rat) / 2) (zeroOneVec (Finset.univ \ J)) := by
    ext k; simp only [halfOnesVec, zeroOneVec, scaleVec, Pi.add_apply]
    by_cases hk : Membership.mem J k
    . have hk2 : Not (Membership.mem (Finset.univ \ J) k) := fun h => (Finset.mem_sdiff.mp h).2 hk
      simp [hk, hk2]
    . have hk2 : Membership.mem (Finset.univ \ J) k :=
        Finset.mem_sdiff.mpr (And.intro (Finset.mem_univ _) hk)
      simp [hk, hk2]
  have hJ_Pi : Membership.mem (gcClosureIter P0 i) (zeroOneVec J) :=
    integerHull_subset_gcClosureIter hP0_conv i
      (subset_convexHull Rat _ (And.intro (hI_sub (subset_convexHull Rat _ hJ_mem))
        (zeroOneVec_mem_integerPoints J)))
  have hJc_Pi : Membership.mem (gcClosureIter P0 i) (zeroOneVec (Finset.univ \ J)) :=
    integerHull_subset_gcClosureIter hP0_conv i
      (subset_convexHull Rat _ (And.intro (hI_sub (subset_convexHull Rat _ hJc_mem))
        (zeroOneVec_mem_integerPoints (Finset.univ \ J))))
  have hhalf_Pi : Membership.mem (gcClosureIter P0 i) (halfOnesVec n) := by
    rw [hhalf_eq, scaleVec_eq_smul, scaleVec_eq_smul]
    exact gcClosureIter_convex hP0_conv i hJ_Pi hJc_Pi (by norm_num) (by norm_num) (by norm_num)
  have hnew_Pi : Membership.mem (gcClosureIter P0 i) (xStar (eps_i * t)) := by
    rw [xStar_mul_eq_combo, scaleVec_eq_smul, scaleVec_eq_smul]
    exact gcClosureIter_convex hP0_conv i hhalf_Pi hx_in (by linarith) ht0 (by linarith)
  refine And.intro hnew_Pi fun ctilde beta hbeta => ?_
  have hhalf_fl : dotProduct (intVecToRat ctilde) (halfOnesVec n) <= (Int.floor beta : Rat) := by
    cases dotProduct_intVec_integerPoints ctilde (zeroOneVec_mem_integerPoints J) with | intro z1 hz1 =>
    cases dotProduct_intVec_integerPoints ctilde (zeroOneVec_mem_integerPoints (Finset.univ \ J))
      with | intro z2 hz2 =>
    have hz1_fl : (z1 : Rat) <= (Int.floor beta : Rat) := by
      refine Int.cast_le.mpr (Int.le_floor.mpr ?_); rw [<- hz1]; exact hbeta _ hJ_Pi
    have hz2_fl : (z2 : Rat) <= (Int.floor beta : Rat) := by
      refine Int.cast_le.mpr (Int.le_floor.mpr ?_); rw [<- hz2]; exact hbeta _ hJc_Pi
    rw [hhalf_eq, scaleVec_eq_smul, scaleVec_eq_smul, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, hz1, hz2]
    linarith
  by_cases hcase : dotProduct (intVecToRat ctilde) (xStar eps_i) <= (Int.floor beta : Rat)
  . rw [xStar_mul_eq_combo, scaleVec_eq_smul, scaleVec_eq_smul, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
    calc (1 - t) * dotProduct (intVecToRat ctilde) (halfOnesVec n) +
          t * dotProduct (intVecToRat ctilde) (xStar eps_i)
        <= (1 - t) * (Int.floor beta : Rat) + t * (Int.floor beta : Rat) :=
          add_le_add (mul_le_mul_of_nonneg_left hhalf_fl (by linarith))
            (mul_le_mul_of_nonneg_left hcase ht0)
      _ = (Int.floor beta : Rat) := by ring
  . have hgt : (Int.floor beta : Rat) < dotProduct (intVecToRat ctilde) (xStar eps_i) :=
      lt_of_not_ge hcase
    have hcrit : IsCritical c eps_i ctilde := by
      constructor
      . intro h0
        have hdot0 : dotProduct (intVecToRat ctilde) (xStar eps_i) = 0 := by
          simp [dotProduct, intVecToRat, h0]
        have hdot0_half : dotProduct (intVecToRat ctilde) (halfOnesVec n) = 0 := by
          simp [dotProduct, intVecToRat, h0]
        linarith
      . intro x hx
        have hxPi : Membership.mem (gcClosureIter P0 i) x :=
          integerHull_subset_gcClosureIter hP0_conv i
            (subset_convexHull Rat _ (And.intro (hI_sub (subset_convexHull Rat _ hx))
              (zeroOneVectors_subset_intVectors (Fin n) hx.1)))
        cases dotProduct_intVec_integerPoints ctilde (zeroOneVectors_subset_intVectors (Fin n) hx.1)
          with | intro zx hzx =>
        have hle_fl : dotProduct (intVecToRat ctilde) x <= (Int.floor beta : Rat) := by
          rw [hzx]; refine Int.cast_le.mpr (Int.le_floor.mpr ?_); rw [<- hzx]; exact hbeta x hxPi
        exact le_trans hle_fl (le_of_lt hgt)
    have hslope := (critical_slope_lower_bound (Exists.intro J hJ) (le_of_lt heps_pos) heps4 hcrit).2
    have hpos_part_le : (minCriticalL1 c eps_i : Rat) <= (l1NormNat (posPartNat ctilde) : Rat) := by
      have hp := (lem2_posPart_critical (by linarith) hcrit).1
      have hmem : Membership.mem (criticalSet c eps_i) (l1NormInt (posPartInt ctilde)) :=
        Exists.intro (posPartInt ctilde) (And.intro (fun _ => Int.natCast_nonneg _)
          (And.intro hp rfl))
      have hle_nat : minCriticalL1 c eps_i <= l1NormNat (posPartNat ctilde) := by
        rw [<- l1NormInt_posPartInt ctilde]; exact Nat.sInf_le hmem
      exact Nat.cast_le.mpr hle_nat
    have hdot_slope : ((2 : Rat) / 3) * (gamma / eps_i) <=
        dotProduct (intVecToRat ctilde) (allOnesVec n) := by
      have h1 : gamma / eps_i <= (l1NormNat (posPartNat ctilde) : Rat) := le_trans hL hpos_part_le
      linarith
    have hstep_drop : 1 <= dotProduct (intVecToRat ctilde) (allOnesVec n) *
        (eps_i * (3 / (2 * gamma))) := by
      have heq1 : ((2 : Rat) / 3) * (gamma / eps_i) * (eps_i * (3 / (2 * gamma))) = 1 := by
        field_simp [ne_of_gt heps_pos, (by linarith : Ne gamma 0)]
      have hnonneg : 0 <= eps_i * (3 / (2 * gamma)) :=
        mul_nonneg (le_of_lt heps_pos) (div_nonneg (by norm_num) (by linarith))
      calc (1 : Rat) = ((2 : Rat) / 3) * (gamma / eps_i) * (eps_i * (3 / (2 * gamma))) := heq1.symm
        _ <= dotProduct (intVecToRat ctilde) (allOnesVec n) * (eps_i * (3 / (2 * gamma))) :=
            mul_le_mul_of_nonneg_right hdot_slope hnonneg
    have hdiff_eq : dotProduct (intVecToRat ctilde) (xStar (eps_i * t)) =
        dotProduct (intVecToRat ctilde) (xStar eps_i) -
        dotProduct (intVecToRat ctilde) (allOnesVec n) * (eps_i * (3 / (2 * gamma))) := by
      rw [dotProduct_intVec_xStar, dotProduct_intVec_xStar]; unfold t; ring
    have hxi_beta : dotProduct (intVecToRat ctilde) (xStar eps_i) <= beta := hbeta _ hx_in
    have hbeta_lt : beta - 1 < (Int.floor beta : Rat) := by have := Int.lt_floor_add_one beta; linarith
    linarith

/-- Bernoulli inequality over `Rat`: `(1 - u)^t >= 1 - t * u` for `0 <= u <= 1`. -/
theorem bernoulli_ineq {u : Rat} (_hu0 : 0 <= u) (hu1 : u <= 1) (t : Nat) :
    1 - (t : Rat) * u <= (1 - u) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hmul : (1 - (t : Rat) * u) * (1 - u) <= (1 - u) ^ t * (1 - u) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hid : (1 - (t : Rat) * u) * (1 - u) = 1 - ((t : Rat) + 1) * u + (t : Rat) * u ^ 2 := by
      ring
    have hsq : 0 <= (t : Rat) * u ^ 2 := mul_nonneg (Nat.cast_nonneg t) (sq_nonneg u)
    have hcast : ((t + 1 : Nat) : Rat) = (t : Rat) + 1 := by push_cast; ring
    rw [pow_succ, hcast]; linarith

private theorem pow_le_one_of_nonneg {a : Rat} (ha0 : 0 <= a) (ha1 : a <= 1) (k : Nat) :
    a ^ k <= 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    calc a ^ k * a <= 1 * a := mul_le_mul_of_nonneg_right ih ha0
      _ <= 1 := by linarith

private theorem pow_le_pow_of_nonneg {a b : Rat} (ha0 : 0 <= a) (hab : a <= b) (k : Nat) :
    a ^ k <= b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact mul_le_mul ih hab ha0 (pow_nonneg (le_trans ha0 hab) k)

/-- **Iterated Pure-`Rat` Lemma 3 Lower Bound (`[RS12-E1, P2-3]`).** Under the `L_c(eps) >= gamma / eps`
hypothesis across `[delta_1, delta_0]` with `delta_0 <= 1/4`, `3 <= gamma`, `3 * g <= gamma`, and
`delta_1 <= delta_0 * (1/2)^h`, the `(h * g)`-th Chvatal closure of `knapsackPolytope c delta_0`
still contains `xStar (delta_0 * (1 - 3/(2*gamma))^(h*g))` and differs from `integerHull`. -/
theorem lem3_lowerBound_iter {n : Nat} (hn : 0 < n) {c : Fin n -> Nat}
    (hhalf : exists J : Finset (Fin n), 2 * Finset.sum J c = l1NormNat c)
    {delta_1 delta_0 gamma : Rat} (hd1_pos : 0 < delta_1) (hd10 : delta_1 <= delta_0)
    (hd04 : delta_0 <= (1 : Rat) / 4) (hgamma : 3 <= gamma)
    (hL : forall eps : Rat, delta_1 <= eps -> eps <= delta_0 ->
      gamma / eps <= (minCriticalL1 c eps : Rat))
    {g h : Nat} (hg : 3 * (g : Rat) <= gamma)
    (hh : delta_1 <= delta_0 * ((1 : Rat) / 2) ^ h) :
    let step : Rat := 1 - 3 / (2 * gamma)
    Membership.mem (gcClosureIter (knapsackPolytope c delta_0) (h * g))
      (xStar (delta_0 * step ^ (h * g))) /\
    Ne (gcClosureIter (knapsackPolytope c delta_0) (h * g))
      (integerHull (knapsackPolytope c delta_0)) := by
  intro step
  have hstep_pos : 0 < step := by
    unfold step
    have hdiv : 3 / (2 * gamma) <= (1 : Rat) / 2 := by
      have : 3 = (3 / (2 * gamma)) * (2 * gamma) := by field_simp [(by linarith : Ne gamma 0)]
      nlinarith
    linarith
  have hstep_le1 : step <= 1 := by
    unfold step; have hdiv : 0 <= 3 / (2 * gamma) := div_nonneg (by norm_num) (by linarith); linarith
  have hbern_g : ((1 : Rat) / 2) <= step ^ g := by
    have hu0 : 0 <= 3 / (2 * gamma) := div_nonneg (by norm_num) (by linarith)
    have hu1 : 3 / (2 * gamma) <= 1 := by rw [div_le_one (by linarith)]; linarith
    have hb := bernoulli_ineq hu0 hu1 g
    have hgu : (g : Rat) * (3 / (2 * gamma)) <= (1 : Rat) / 2 := by
      calc (g : Rat) * (3 / (2 * gamma)) = (3 * (g : Rat)) / (2 * gamma) := by ring
        _ <= gamma / (2 * gamma) := div_le_div_of_nonneg_right hg (by linarith)
        _ = (1 : Rat) / 2 := by field_simp [(by linarith : Ne gamma 0)]
    change 1 - (g : Rat) * (3 / (2 * gamma)) <= step ^ g at hb; linarith
  have hhalf_pow : ((1 : Rat) / 2) ^ h <= step ^ (h * g) := by
    rw [mul_comm h g, pow_mul]; exact pow_le_pow_of_nonneg (by norm_num) hbern_g h
  have hhd_step : delta_1 <= delta_0 * step ^ (h * g) :=
    le_trans hh (mul_le_mul_of_nonneg_left hhalf_pow (by linarith))
  have hmain : forall k : Nat, delta_1 <= delta_0 * step ^ k ->
      Membership.mem (gcClosureIter (knapsackPolytope c delta_0) k) (xStar (delta_0 * step ^ k)) := by
    intro k; induction k with
    | zero => intro _; simp only [pow_zero, mul_one]; exact subset_convexHull Rat _ (Set.mem_insert _ _)
    | succ k ih =>
      intro hk
      have hpow_le : step ^ (k + 1) <= step ^ k := by
        rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg (le_of_lt hstep_pos) k) hstep_le1
      have hk_prev : delta_1 <= delta_0 * step ^ k :=
        le_trans hk (mul_le_mul_of_nonneg_left hpow_le (by linarith))
      have hk_le_d0 : delta_0 * step ^ k <= delta_0 :=
        mul_le_of_le_one_right (by linarith) (pow_le_one_of_nonneg (le_of_lt hstep_pos) hstep_le1 k)
      have hstep_call := lem3_step_pure_rat hhalf (convex_convexHull Rat _)
        (convexHull_mono (Set.subset_insert _ _)) (lt_of_lt_of_le hd1_pos hk_prev)
        (le_trans hk_le_d0 hd04) hgamma (hL (delta_0 * step ^ k) hk_prev hk_le_d0) (ih hk_prev)
      have heq_eps : (delta_0 * step ^ k) * (1 - 3 / (2 * gamma)) = delta_0 * step ^ (k + 1) := by
        change (delta_0 * step ^ k) * step = delta_0 * step ^ (k + 1)
        rw [pow_succ]; ring
      rw [heq_eps] at hstep_call
      exact hstep_call
  have hpoint_in := hmain (h * g) hhd_step
  refine And.intro hpoint_in ?_
  intro heq
  have hI_eq := integerHull_knapsackPolytope hn c (by linarith) (by linarith : delta_0 < (1 : Rat) / 2)
  have hx_I : Membership.mem (knapsackIntHull c) (xStar (delta_0 * step ^ (h * g))) := by
    rw [<- hI_eq, <- heq]; exact hpoint_in
  have hc_pos : 0 < l1NormNat c := by
    by_cases hcz : l1NormNat c = 0
    . have hmin0 := minCriticalL1_zero_of_c_zero hcz (by linarith : delta_1 < (1 : Rat) / 2)
      have hL0 := hL delta_1 (le_refl _) hd10
      rw [hmin0] at hL0
      have : 0 < gamma / delta_1 := div_pos (by linarith) hd1_pos
      linarith
    . exact Nat.pos_of_ne_zero hcz
  have hc_dot := dotProduct_le_half_of_mem_knapsackIntHull c hx_I
  rw [dotProduct_natVec_xStar] at hc_dot
  have hc_q : (0 : Rat) < (l1NormNat c : Rat) := Nat.cast_pos.mpr hc_pos
  have heps_gt0 : 0 < delta_0 * step ^ (h * g) := lt_of_lt_of_le hd1_pos hhd_step
  nlinarith

/-- **Positive-Support Weight Bound (`[RS12-P2-3]`).** For any nonnegative `x*(eps)`-critical
vector `ctilde` (`Ne ctilde 0`) with `eps < 1/2`, the total `c`-weight of indices with `ctilde i > 0`
strictly exceeds `||c||_1 / 2`. -/
theorem critical_pos_weight_gt_half {n : Nat} {c ctilde : Fin n -> Nat} {eps : Rat}
    (heps : eps < (1 : Rat) / 2)
    (hcrit : IsCritical c eps (fun i => (ctilde i : Int))) :
    l1NormNat c < 2 * Finset.sum (Finset.univ.filter (fun i => 0 < ctilde i)) c := by
  let S := Finset.univ.filter (fun i : Fin n => 0 < ctilde i)
  by_cases hle : 2 * Finset.sum S c <= l1NormNat c
  . have hx_mem : Membership.mem (knapsackIntSet c) (zeroOneVec S) := by
      refine And.intro (zeroOneVec_isZeroOne S) ?_
      rw [dotProduct_natVec_zeroOneVec]
      have hq : (2 : Rat) * ((Finset.sum S c : Nat) : Rat) <= (l1NormNat c : Rat) := by
        exact_mod_cast hle
      linarith
    have hdot := hcrit.2 _ hx_mem
    have hS_eq : dotProduct (intVecToRat (fun i => (ctilde i : Int))) (zeroOneVec S) =
        (l1NormNat ctilde : Rat) := by
      rw [dotProduct_intVec_zeroOneVec]
      have hpart : Finset.sum S ctilde = Finset.sum Finset.univ ctilde := by
        rw [Finset.sum_filter (fun i => 0 < ctilde i) ctilde]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : 0 < ctilde i
        . simp [hi]
        . have h0 : ctilde i = 0 := Nat.eq_zero_of_not_pos hi; simp [h0]
      have hcast : Finset.sum S (fun i => (ctilde i : Int)) = ((Finset.sum S ctilde : Nat) : Int) := by
        rw [Nat.cast_sum]
      rw [hcast, Int.cast_natCast, hpart]; rfl
    have hall_eq : dotProduct (intVecToRat (fun i => (ctilde i : Int))) (allOnesVec n) =
        (l1NormNat ctilde : Rat) := by
      unfold dotProduct intVecToRat allOnesVec l1NormNat
      rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun i _ => by simp
    rw [dotProduct_intVec_xStar, hS_eq, hall_eq] at hdot
    have hpos : (0 : Rat) < (l1NormNat ctilde : Rat) := by
      by_cases hct0 : l1NormNat ctilde = 0
      . have hall0 : forall i : Fin n, (ctilde i : Int) = 0 := fun i => by
          unfold l1NormNat at hct0
          have hi : ctilde i = 0 := Finset.sum_eq_zero_iff.mp hct0 i (Finset.mem_univ i)
          simp [hi]
        exact False.elim (hcrit.1 (funext hall0))
      . exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hct0)
    nlinarith
  . exact Nat.lt_of_not_ge hle

/-- Cross-multiplied decreasing profit-to-cost order `ctilde_i / c_i >= ctilde_j / c_j`
with deterministic index tie-breaking. -/
def ratioLe {n : Nat} (c ctilde : Fin n -> Nat) (i j : Fin n) : Prop :=
  ctilde j * c i < ctilde i * c j \/ (ctilde j * c i = ctilde i * c j /\ i.val <= j.val)

-- DecidableRel instance for `ratioLe`.
instance instDecidableRatioLe {n : Nat} (c ctilde : Fin n -> Nat) :
    DecidableRel (ratioLe c ctilde) := fun i j =>
  inferInstanceAs (Decidable (ctilde j * c i < ctilde i * c j \/
    (ctilde j * c i = ctilde i * c j /\ i.val <= j.val)))

/-- Transitivity of `ratioLe` when all weights `c i` are positive. -/
theorem ratioLe_trans {n : Nat} {c : Fin n -> Nat} (hc : forall i, 0 < c i)
    (ctilde : Fin n -> Nat) : IsTrans (Fin n) (ratioLe c ctilde) where
  trans i j k hij hjk := by
    have h1 : ctilde j * c i <= ctilde i * c j := by
      rcases hij with hlt | hEq
      . exact le_of_lt hlt
      . exact le_of_eq hEq.1
    have h2 : ctilde k * c j <= ctilde j * c k := by
      rcases hjk with hlt | hEq
      . exact le_of_lt hlt
      . exact le_of_eq hEq.1
    have hmul : (ctilde k * c i) * c j <= (ctilde i * c k) * c j := by
      calc (ctilde k * c i) * c j = (ctilde k * c j) * c i := by ring
        _ <= (ctilde j * c k) * c i := Nat.mul_le_mul_right _ h2
        _ = (ctilde j * c i) * c k := by ring
        _ <= (ctilde i * c j) * c k := Nat.mul_le_mul_right _ h1
        _ = (ctilde i * c k) * c j := by ring
    have hle : ctilde k * c i <= ctilde i * c k := Nat.le_of_mul_le_mul_right hmul (hc j)
    rcases lt_or_eq_of_le hle with hlt | heq
    . exact Or.inl hlt
    . refine Or.inr (And.intro heq ?_)
      have hci := hc i; have hcj := hc j; have hck := hc k
      rcases hij with hlt1 | hEq1
      . have hlt_mul : (ctilde k * c i) * c j < (ctilde i * c k) * c j := by nlinarith
        rw [heq] at hlt_mul; exact False.elim (Nat.lt_irrefl _ hlt_mul)
      . rcases hjk with hlt2 | hEq2
        . have hlt_mul : (ctilde k * c i) * c j < (ctilde i * c k) * c j := by nlinarith
          rw [heq] at hlt_mul; exact False.elim (Nat.lt_irrefl _ hlt_mul)
        . exact le_trans hEq1.2 hEq2.2

/-- Antisymmetry of `ratioLe`. -/
theorem ratioLe_antisymm {n : Nat} (c ctilde : Fin n -> Nat) :
    Std.Antisymm (ratioLe c ctilde) where
  antisymm i j hij hji := by
    rcases hij with hlt1 | hEq1
    . rcases hji with hlt2 | hEq2
      . omega
      . omega
    . rcases hji with hlt2 | hEq2
      . omega
      . exact Fin.ext (le_antisymm hEq1.2 hEq2.2)

/-- Totality of `ratioLe`. -/
theorem ratioLe_total {n : Nat} (c ctilde : Fin n -> Nat) :
    Std.Total (ratioLe c ctilde) where
  total i j := by
    unfold ratioLe
    by_cases h1 : ctilde j * c i < ctilde i * c j
    . exact Or.inl (Or.inl h1)
    . by_cases h2 : ctilde i * c j < ctilde j * c i
      . exact Or.inr (Or.inl h2)
      . have heq : ctilde j * c i = ctilde i * c j := by omega
        rcases le_total i.val j.val with hij | hji
        . exact Or.inl (Or.inr (And.intro heq hij))
        . exact Or.inr (Or.inr (And.intro heq.symm hji))

/-- Canonical ratio-sorted permutation of `Fin n` in non-increasing order of `ctilde_i / c_i`. -/
def ratioSortList {n : Nat} (c ctilde : Fin n -> Nat) (_hc : forall i, 0 < c i) :
    List (Fin n) :=
  let _instT := ratioLe_trans _hc ctilde
  let _instA := ratioLe_antisymm c ctilde
  let _instTot := ratioLe_total c ctilde
  (Finset.univ : Finset (Fin n)).sort (ratioLe c ctilde)

/-- Total `c`-weight of a list of coordinates. -/
def listWeightSum {n : Nat} (c : Fin n -> Nat) (L : List (Fin n)) : Nat :=
  (L.map c).sum

private theorem listWeightSum_eq_sum_toFinset {n : Nat} (c : Fin n -> Nat) :
    forall L : List (Fin n), L.Nodup -> listWeightSum c L = Finset.sum L.toFinset c
  | [], _ => by simp [listWeightSum]
  | x :: xs, hd => by
    simp only [List.nodup_cons] at hd
    unfold listWeightSum
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
    have hx_not : Not (Membership.mem xs.toFinset x) := by
      intro hmem
      exact hd.1 (List.mem_toFinset.mp hmem)
    rw [Finset.sum_insert hx_not]
    have ih := listWeightSum_eq_sum_toFinset c xs hd.2
    unfold listWeightSum at ih
    rw [ih]

/-- `listWeightSum c (ratioSortList c ctilde hc) = l1NormNat c`. -/
theorem listWeightSum_ratioSortList {n : Nat} (c ctilde : Fin n -> Nat)
    (hc : forall i, 0 < c i) :
    listWeightSum c (ratioSortList c ctilde hc) = l1NormNat c := by
  let _instT := ratioLe_trans hc ctilde
  let _instA := ratioLe_antisymm c ctilde
  let _instTot := ratioLe_total c ctilde
  let L := ratioSortList c ctilde hc
  have hnodup : L.Nodup := Finset.sort_nodup Finset.univ (ratioLe c ctilde)
  have hto : L.toFinset = Finset.univ := by
    ext i
    exact Iff.intro (fun _ => Finset.mem_univ i)
      (fun _ => List.mem_toFinset.mpr ((Finset.mem_sort (ratioLe c ctilde)).mpr (Finset.mem_univ i)))
  have hsum : listWeightSum c L = Finset.sum L.toFinset c :=
    listWeightSum_eq_sum_toFinset c L hnodup
  rw [hsum, hto]; rfl

private theorem exists_threshold_prefix_aux {n : Nat} (c : Fin n -> Nat) :
    forall (L : List (Fin n)) (base target : Nat),
      base < target -> target <= base + 2 * listWeightSum c L ->
      exists q : Nat, Exists (fun _hq : q < L.length =>
        base + 2 * listWeightSum c (L.take q) < target /\
        target <= base + 2 * listWeightSum c (L.take (q + 1))) := by
  intro L; induction L with
  | nil => intro base target hbase hend; unfold listWeightSum at hend; simp at hend; omega
  | cons x xs ih =>
    intro base target hbase hend
    by_cases hnow : target <= base + 2 * c x
    . refine Exists.intro 0 (Exists.intro (by simp) (And.intro ?_ ?_))
      . simpa [listWeightSum] using hbase
      . simpa [listWeightSum] using hnow
    . have hend' : target <= (base + 2 * c x) + 2 * listWeightSum c xs := by
        have hm : listWeightSum c (x :: xs) = c x + listWeightSum c xs := by
          simp [listWeightSum]
        omega
      have hrec := ih (base + 2 * c x) target (lt_of_not_ge hnow) hend'
      cases hrec with | intro q hqEx =>
      cases hqEx with | intro hq hbounds =>
      refine Exists.intro (q + 1) (Exists.intro (by simp [hq]) (And.intro ?_ ?_))
      . have htake : listWeightSum c (List.take (q + 1) (x :: xs)) = c x + listWeightSum c (List.take q xs) := by
          simp [listWeightSum, List.take_succ_cons]
        omega
      . have htake : listWeightSum c (List.take (q + 1 + 1) (x :: xs)) =
            c x + listWeightSum c (List.take (q + 1) xs) := by
          simp [listWeightSum, List.take_succ_cons]
        omega

/-- **Perturbation-Free Ratio Threshold Lemma (`[RS12-E3, P2-3]`).** For any nonnegative
`x*(eps)`-critical vector `ctilde` (`Ne ctilde 0`, `eps < 1/2`) and positive `c`, the unique
threshold item `L[q]` in `ratioSortList c ctilde hc` satisfies `0 < ctilde (L[q])`, yielding
an exact positive rational `lam = c (L[q]) / ctilde (L[q])` splitting items into `>= 1/lam`
at `idx <= q` and `<= 1/lam` at `q <= idx`. -/
theorem lem5_threshold_pos_entry {n : Nat} {c ctilde : Fin n -> Nat}
    (hc : forall i, 0 < c i) {eps : Rat} (_heps0 : 0 <= eps) (heps_lt : eps < (1 : Rat) / 2)
    (hcrit : IsCritical c eps (fun i => (ctilde i : Int))) :
    let L := ratioSortList c ctilde hc
    exists q : Nat, exists hq : q < L.length,
      2 * listWeightSum c (L.take q) < l1NormNat c /\
      l1NormNat c <= 2 * listWeightSum c (L.take (q + 1)) /\
      0 < ctilde (L[q]'hq) /\
      (forall (idx : Nat) (hidx : idx < L.length),
        (idx <= q -> (1 : Rat) <= ((ctilde (L[idx]'hidx) : Rat) / (c (L[idx]'hidx) : Rat)) *
          ((c (L[q]'hq) : Rat) / (ctilde (L[q]'hq) : Rat))) /\
        (q <= idx -> ((ctilde (L[idx]'hidx) : Rat) / (c (L[idx]'hidx) : Rat)) *
          ((c (L[q]'hq) : Rat) / (ctilde (L[q]'hq) : Rat)) <= 1)) := by
  intro L
  let Spos : Finset (Fin n) := Finset.univ.filter (fun i => 0 < ctilde i)
  have hpos_wt : l1NormNat c < 2 * Finset.sum Spos c := critical_pos_weight_gt_half heps_lt hcrit
  have hne : Nonempty (Fin n) := by
    by_cases hn : 0 < n
    . exact Nonempty.intro (Fin.mk 0 hn)
    . exfalso; apply hcrit.1; ext i; exact False.elim (hn (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))
  have hnorm_pos : 0 < l1NormNat c := by
    cases hne with | intro i0 =>
    have hi0_le : c i0 <= l1NormNat c := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
    exact lt_of_lt_of_le (hc i0) hi0_le
  have hsum_L : listWeightSum c L = l1NormNat c := listWeightSum_ratioSortList c ctilde hc
  have hpre := exists_threshold_prefix_aux c L 0 (l1NormNat c) hnorm_pos (by omega)
  cases hpre with | intro q hqEx =>
  cases hqEx with | intro hq hbounds =>
  have hlo : 2 * listWeightSum c (L.take q) < l1NormNat c := by simpa only [Nat.zero_add] using hbounds.1
  have hhi : l1NormNat c <= 2 * listWeightSum c (L.take (q + 1)) := by simpa only [Nat.zero_add] using hbounds.2
  let _instT := ratioLe_trans hc ctilde
  let _instA := ratioLe_antisymm c ctilde
  let _instTot := ratioLe_total c ctilde
  have hpair : List.Pairwise (ratioLe c ctilde) L :=
    Finset.pairwise_sort Finset.univ (ratioLe c ctilde)
  have hct_q_pos : 0 < ctilde (L[q]'hq) := by
    by_cases hq0 : ctilde (L[q]'hq) = 0
    . have hall_before_pos : forall i : Fin n, 0 < ctilde i -> Membership.mem (L.take q) i := by
        intro i hi
        have himem : Membership.mem L i := (Finset.mem_sort (ratioLe c ctilde)).mpr (Finset.mem_univ i)
        have hget := List.mem_iff_getElem.mp himem
        cases hget with | intro idx hidxEx =>
        cases hidxEx with | intro hidx heq_i =>
        have hlt_q : idx < q := by
          by_cases hge : q <= idx
          . have hle_ratio : ratioLe c ctilde (L[q]'hq) (L[idx]'hidx) := by
              rcases lt_or_eq_of_le hge with hlt | hqeq
              . exact List.pairwise_iff_getElem.mp hpair q idx hq hidx hlt
              . subst hqeq; exact Or.inr (And.intro rfl (le_refl _))
            have hcross : ctilde (L[idx]'hidx) * c (L[q]'hq) <= ctilde (L[q]'hq) * c (L[idx]'hidx) := by
              rcases hle_ratio with hlt | hEq
              . exact le_of_lt hlt
              . exact le_of_eq hEq.1
            rw [hq0, Nat.zero_mul] at hcross
            have hcq := hc (L[q]'hq)
            have hi_pos : 0 < ctilde (L[idx]'hidx) := by rw [heq_i]; exact hi
            nlinarith
          . exact Nat.lt_of_not_ge hge
        have hmem_take : Membership.mem (L.take q) (L[idx]'hidx) :=
          List.mem_take_iff_getElem.mpr (Exists.intro idx
            (Exists.intro (Nat.lt_min.mpr (And.intro hlt_q hidx)) rfl))
        rw [<- heq_i]; exact hmem_take
      have hS_sub : Spos <= (L.take q).toFinset :=
        fun i hi => List.mem_toFinset.mpr (hall_before_pos i (Finset.mem_filter.mp hi).2)
      have hnodup_take : (L.take q).Nodup :=
        (Finset.sort_nodup Finset.univ (ratioLe c ctilde)).take
      have htake_sum : Finset.sum (L.take q).toFinset c = listWeightSum c (L.take q) :=
        (listWeightSum_eq_sum_toFinset c (L.take q) hnodup_take).symm
      have hS_le : Finset.sum Spos c <= listWeightSum c (L.take q) := by
        rw [<- htake_sum]; exact Finset.sum_le_sum_of_subset hS_sub
      omega
    . exact Nat.pos_of_ne_zero hq0
  refine Exists.intro q (Exists.intro hq (And.intro hlo (And.intro hhi (And.intro hct_q_pos
    fun idx hidx => And.intro (fun hle => ?_) (fun hge => ?_)))))
  . have hratio : ratioLe c ctilde (L[idx]'hidx) (L[q]'hq) := by
      rcases lt_or_eq_of_le hle with hlt | h_eq
      . exact List.pairwise_iff_getElem.mp hpair idx q hidx hq hlt
      . subst h_eq; exact Or.inr (And.intro rfl (le_refl _))
    have hcross : ctilde (L[q]'hq) * c (L[idx]'hidx) <= ctilde (L[idx]'hidx) * c (L[q]'hq) := by
      rcases hratio with hlt | hEq
      . exact le_of_lt hlt
      . exact le_of_eq hEq.1
    have hcross_q : (ctilde (L[q]'hq) : Rat) * (c (L[idx]'hidx) : Rat) <=
        (ctilde (L[idx]'hidx) : Rat) * (c (L[q]'hq) : Rat) := by exact_mod_cast hcross
    have hci : (0 : Rat) < (c (L[idx]'hidx) : Rat) := Nat.cast_pos.mpr (hc _)
    have hctq : (0 : Rat) < (ctilde (L[q]'hq) : Rat) := Nat.cast_pos.mpr hct_q_pos
    calc (1 : Rat) = ((ctilde (L[q]'hq) : Rat) * (c (L[idx]'hidx) : Rat)) /
            ((c (L[idx]'hidx) : Rat) * (ctilde (L[q]'hq) : Rat)) := by
          field_simp [ne_of_gt hci, ne_of_gt hctq]
      _ <= ((ctilde (L[idx]'hidx) : Rat) * (c (L[q]'hq) : Rat)) /
            ((c (L[idx]'hidx) : Rat) * (ctilde (L[q]'hq) : Rat)) :=
          div_le_div_of_nonneg_right hcross_q (le_of_lt (mul_pos hci hctq))
      _ = ((ctilde (L[idx]'hidx) : Rat) / (c (L[idx]'hidx) : Rat)) *
            ((c (L[q]'hq) : Rat) / (ctilde (L[q]'hq) : Rat)) := by ring
  . have hratio : ratioLe c ctilde (L[q]'hq) (L[idx]'hidx) := by
      rcases lt_or_eq_of_le hge with hlt | h_eq
      . exact List.pairwise_iff_getElem.mp hpair q idx hq hidx hlt
      . subst h_eq; exact Or.inr (And.intro rfl (le_refl _))
    have hcross : ctilde (L[idx]'hidx) * c (L[q]'hq) <= ctilde (L[q]'hq) * c (L[idx]'hidx) := by
      rcases hratio with hlt | hEq
      . exact le_of_lt hlt
      . exact le_of_eq hEq.1
    have hcross_q : (ctilde (L[idx]'hidx) : Rat) * (c (L[q]'hq) : Rat) <=
        (ctilde (L[q]'hq) : Rat) * (c (L[idx]'hidx) : Rat) := by exact_mod_cast hcross
    have hci : (0 : Rat) < (c (L[idx]'hidx) : Rat) := Nat.cast_pos.mpr (hc _)
    have hctq : (0 : Rat) < (ctilde (L[q]'hq) : Rat) := Nat.cast_pos.mpr hct_q_pos
    calc ((ctilde (L[idx]'hidx) : Rat) / (c (L[idx]'hidx) : Rat)) *
          ((c (L[q]'hq) : Rat) / (ctilde (L[q]'hq) : Rat))
        = ((ctilde (L[idx]'hidx) : Rat) * (c (L[q]'hq) : Rat)) /
            ((c (L[idx]'hidx) : Rat) * (ctilde (L[q]'hq) : Rat)) := by ring
      _ <= ((ctilde (L[q]'hq) : Rat) * (c (L[idx]'hidx) : Rat)) /
            ((c (L[idx]'hidx) : Rat) * (ctilde (L[q]'hq) : Rat)) :=
          div_le_div_of_nonneg_right hcross_q (le_of_lt (mul_pos hci hctq))
      _ = 1 := by field_simp [ne_of_gt hci, ne_of_gt hctq]

end CriticalVectors

end PNP.RothvossS12
