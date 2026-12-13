/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Hyperplane Covers of Disjointness: Core Combinatorics, MGF, and Partition Coupling (DY22)

This module formalizes the combinatorial, algebraic, and pure-rational probabilistic foundations of
Benjamin E. Diamond and Amir Yehudayoff, *"Explicit Exponential Lower Bounds for Exact Hyperplane
Covers"*, ECCC TR21-148 (`https://eccc.weizmann.ac.il/report/2021/148/`), *Discrete Mathematics*
345(11):113114, 2022 (`https://doi.org/10.1016/j.disc.2022.113114`).

## Main Components

1. **Hypercube, Disjointness Set `D_{2h}`, and Exact Hyperplane Covers (Section 1):**
   - `AffineHyperplane R n` over any commutative ring `R` (specializing to arbitrary fields `F`,
     `Z`, `Q`, and `R`), `IsExactHyperplaneCover`, and basic exact-cover bounds:
     `exactCover_fullCube_le_two`, `exactCover_symmetric_le_succ`, `exactCover_disjointSet_ge_one`
     (the finite-`n` clamp), `disjointSet_two_exact_cover_eq_two` (`|D_2| = 3`, `ec(D_2) = 2`),
     `disjointSet_conjecture_sharpness_witness` (`|H cap {0,1}^{2h}| = 2^h`), and the monotone
     depth-2 DNF representation `disjointnessOrDNF`.
2. **Equation (1) Arbitrary-Ring Finite Slice Decomposition (Section 2):**
   - `DisjointRectFamily h iota` capturing pairwise-disjoint 1-monochromatic rectangle families.
   - `AffineHyperplane.toDisjointRectFamily`: for any hyperplane `H` over any `[CommRing R]`
     contained in `D_{2h}`, decomposes `H cap D_{2h}` into at most `2^h` pairwise-disjoint
     1-monochromatic rectangles `(A_k x B_k)` with `|K_att| <= 2^h`.
3. **Pure-Rational MGF Concentration for Claim 2.1 (Section 3):**
   - Exact rational generating-function identity `sum_{(x,y) in D_{2h}} r^{|x|} = (2 + r)^h`.
   - Zero-exponential Chernoff bounds with `r = 34/33` and `r = 32/33` yielding
     `dy22_claim2_1_weight_concentration`: bad-weight mass at most `4 * (1/2)^(h / 15000)`, plus
     the empty `n = 2` good-weight witness and threshold checks (`n >= 6271`).
4. **Even `n = 4m + 4` Three-Fiber Reduction (Section 4):**
   - `dy22_three_fiber_density_reduction`: reduces any hyperplane in `D_{2(h+1)}` to three affine
     fibers in `D_{2h}` preserving exact density bounds with zero constant loss.
5. **Balanced `(m, m, 1)`-Partition Coupling and Claims 2.2, 2.3, 2.7 (Section 5):**
   - `BalancedPart m` with swap involution `BalancedPart.swap`, `partEquivZy`, and pure-`Q`
     conditional probabilities `probX`, `probX0`, `probX1`, `probY`, `probY0`, `probY1`.
   - Complete proofs of `dy22_claim2_2`, `dy22_claim2_3`, conditional coupling
     `avg_probX0_given_zy`, joint marginal identity `avg_probX0_mul_probY0_eq_sliceDensity`,
     pivot-collision vanishing `probX1_mul_probY1_eq_zero`, and `dy22_claim2_7`.
-/

set_option autoImplicit false

namespace PNP.DY22ExactHyperplaneCoverCore

open scoped BigOperators
open Finset

/-! ## Section 1: Hypercube, Disjointness Set `D_{2h}`, and Exact Hyperplane Covers -/

/-- Hamming weight `|{i : Fin n | x i = true}|` of a Boolean vector `x`. -/
def hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i = true).card

/-- Support finset `{i : Fin n | x i = true}` of a Boolean vector `x`. -/
def suppSet {n : ℕ} (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => x i = true

/-- Characteristic Boolean vector of a finset `s : Finset (Fin n)`. -/
def ofSuppSet {n : ℕ} (s : Finset (Fin n)) : Fin n → Bool :=
  fun i => decide (i ∈ s)

/-- Equivalence between Boolean vectors `Fin n -> Bool` and subsets `Finset (Fin n)`. -/
def suppEquiv (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun := suppSet
  invFun := ofSuppSet
  left_inv x := by
    funext i
    simp [suppSet, ofSuppSet]
  right_inv s := by
    ext i
    simp [suppSet, ofSuppSet]

/-- Cardinality of `suppSet x` equals `hammingWeight x`. -/
@[simp] theorem card_suppSet {n : ℕ} (x : Fin n → Bool) :
    (suppSet x).card = hammingWeight x := rfl

/-- Hamming weight of `ofSuppSet s` equals `s.card`. -/
@[simp] theorem hammingWeight_ofSuppSet {n : ℕ} (s : Finset (Fin n)) :
    hammingWeight (ofSuppSet s) = s.card := by
  have h : suppSet (ofSuppSet s) = s := (suppEquiv n).right_inv s
  rw [← card_suppSet, h]

/-- `hammingWeight x <= n` for every `x : Fin n -> Bool`. -/
theorem hammingWeight_le {n : ℕ} (x : Fin n → Bool) : hammingWeight x ≤ n := by
  simpa [hammingWeight] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => x i = true)

/-- Split a vector `z : Fin (2 * h) -> Bool` into its left and right halves `(x, y)`. -/
def splitPair {h : ℕ} (z : Fin (2 * h) → Bool) : (Fin h → Bool) × (Fin h → Bool) :=
  (fun i => z ⟨i.1, by omega⟩, fun i => z ⟨h + i.1, by omega⟩)

/-- Join a pair `(x, y)` of length-`h` Boolean vectors into `Fin (2 * h) -> Bool`. -/
def joinPair {h : ℕ} (x y : Fin h → Bool) : Fin (2 * h) → Bool :=
  fun j => if hj : j.1 < h then x ⟨j.1, hj⟩ else y ⟨j.1 - h, by omega⟩

/-- Equivalence `(Fin (2 * h) -> Bool) ~= (Fin h -> Bool) x (Fin h -> Bool)`. -/
def splitJoinEquiv (h : ℕ) : (Fin (2 * h) → Bool) ≃ (Fin h → Bool) × (Fin h → Bool) where
  toFun := splitPair
  invFun p := joinPair p.1 p.2
  left_inv z := by
    funext j
    dsimp only [splitPair, joinPair]
    split_ifs with hj
    · rfl
    · congr 1; ext; dsimp only; omega
  right_inv p := by
    rcases p with ⟨x, y⟩
    ext i
    · simp [splitPair, joinPair]
    · simp [splitPair, joinPair]

/-- Disjointness predicate on pairs `(x, y)` of Boolean vectors: bitwise AND is zero. -/
def DisjointPair {h : ℕ} (x y : Fin h → Bool) : Prop :=
  ∀ i : Fin h, ¬ (x i = true ∧ y i = true)

instance {h : ℕ} (x y : Fin h → Bool) : Decidable (DisjointPair x y) := by
  unfold DisjointPair; infer_instance

/-- `DisjointPair x y` holds iff the support finsets `suppSet x` and `suppSet y` are disjoint. -/
theorem disjointPair_iff_disjoint_suppSet {h : ℕ} (x y : Fin h → Bool) :
    DisjointPair x y ↔ Disjoint (suppSet x) (suppSet y) := by
  rw [Finset.disjoint_left]
  simp [DisjointPair, suppSet]

/-- `DisjointPair (ofSuppSet x) (ofSuppSet y)` holds iff `Disjoint x y`. -/
theorem disjointPair_ofSuppSet_iff {h : ℕ} (x y : Finset (Fin h)) :
    DisjointPair (ofSuppSet x) (ofSuppSet y) ↔ Disjoint x y := by
  have hx : suppSet (ofSuppSet x) = x := (suppEquiv h).right_inv x
  have hy : suppSet (ofSuppSet y) = y := (suppEquiv h).right_inv y
  rw [disjointPair_iff_disjoint_suppSet, hx, hy]

/-- The disjointness set `D_{2h}` in pair coordinates `(Fin h -> Bool) x (Fin h -> Bool)`. -/
def disjointPairs (h : ℕ) : Finset ((Fin h → Bool) × (Fin h → Bool)) :=
  Finset.univ.filter fun p => DisjointPair p.1 p.2

/-- The disjointness set `D_{2h}` as a subset of the hypercube `Fin (2 * h) -> Bool`. -/
def disjointSet (h : ℕ) : Finset (Fin (2 * h) → Bool) :=
  Finset.univ.filter fun z => DisjointPair (splitPair z).1 (splitPair z).2

/-- Membership characterization for `disjointPairs h`. -/
@[simp] theorem mem_disjointPairs {h : ℕ} {p : (Fin h → Bool) × (Fin h → Bool)} :
    p ∈ disjointPairs h ↔ DisjointPair p.1 p.2 := by
  simp [disjointPairs]

/-- Membership characterization for `disjointSet h`. -/
@[simp] theorem mem_disjointSet {h : ℕ} {z : Fin (2 * h) → Bool} :
    z ∈ disjointSet h ↔ DisjointPair (splitPair z).1 (splitPair z).2 := by
  simp [disjointSet]

/-- `joinPair x y` lies in `disjointSet h` iff `DisjointPair x y`. -/
@[simp] theorem joinPair_mem_disjointSet {h : ℕ} (x y : Fin h → Bool) :
    joinPair x y ∈ disjointSet h ↔ DisjointPair x y := by
  rw [mem_disjointSet]
  change DisjointPair ((splitJoinEquiv h) ((splitJoinEquiv h).symm (x, y))).1
    ((splitJoinEquiv h) ((splitJoinEquiv h).symm (x, y))).2 ↔ DisjointPair x y
  rw [(splitJoinEquiv h).apply_symm_apply]

/-- The all-false pair lies in `disjointPairs h`, so `disjointPairs h` is nonempty. -/
theorem disjointPairs_nonempty (h : ℕ) : (disjointPairs h).Nonempty :=
  ⟨(fun _ => false, fun _ => false), by simp [DisjointPair]⟩

/-- The all-false vector lies in `disjointSet h`, so `disjointSet h` is nonempty. -/
theorem disjointSet_nonempty (h : ℕ) : (disjointSet h).Nonempty :=
  ⟨fun _ => false, by simp [DisjointPair, splitPair]⟩

/-- Bijection between `disjointPairs h` and `Fin h -> Fin 3` encoding `(0,0), (0,1), (1,0)`. -/
def disjointPairCodeEquiv (h : ℕ) :
    {p : (Fin h → Bool) × (Fin h → Bool) // p ∈ disjointPairs h} ≃ (Fin h → Fin 3) where
  toFun p i :=
    if p.1.1 i = true then (2 : Fin 3)
    else if p.1.2 i = true then (1 : Fin 3)
    else (0 : Fin 3)
  invFun f :=
    ⟨(fun i => decide (f i = (2 : Fin 3)), fun i => decide (f i = (1 : Fin 3))), by
      rw [mem_disjointPairs]
      intro i ⟨h1, h2⟩
      have hv1 : f i = (2 : Fin 3) := of_decide_eq_true h1
      have hv2 : f i = (1 : Fin 3) := of_decide_eq_true h2
      rw [hv1] at hv2
      exact absurd hv2 (by decide)⟩
  left_inv p := by
    rcases p with ⟨⟨x, y⟩, hp⟩
    rw [mem_disjointPairs] at hp
    apply Subtype.ext
    ext i
    · cases hx : x i <;> cases hy : y i <;> simp [hx, hy]
    · cases hx : x i <;> cases hy : y i
      · simp [hx, hy]
      · simp [hx, hy]
      · simp [hx, hy]
      · exact False.elim (hp i ⟨hx, hy⟩)
  right_inv f := by
    funext i
    rcases hfi : f i with ⟨v, hv⟩
    match v, hv with
    | 0, _ => simp [hfi]
    | 1, _ => simp [hfi]
    | 2, _ => simp [hfi]

/-- Exact cardinality `|D_{2h}| = 3^h` in pair coordinates. -/
theorem card_disjointPairs (h : ℕ) : (disjointPairs h).card = 3 ^ h := by
  rw [← Fintype.card_coe, Fintype.card_congr (disjointPairCodeEquiv h)]
  simp

/-- Exact cardinality `|D_{2h}| = 3^h` in cube coordinates `Fin (2 * h) -> Bool`. -/
theorem card_disjointSet (h : ℕ) : (disjointSet h).card = 3 ^ h := by
  have heq : (disjointSet h).card = (disjointPairs h).card := by
    refine Finset.card_bij (fun z _ => splitPair z) ?_ ?_ ?_
    · intro z hz; simpa using hz
    · intro z₁ _ z₂ _ hEq; exact (splitJoinEquiv h).injective hEq
    · intro p hp
      refine ⟨joinPair p.1 p.2, ?_, (splitJoinEquiv h).apply_symm_apply p⟩
      rw [joinPair_mem_disjointSet]
      exact (mem_disjointPairs.mp hp)
  rw [heq, card_disjointPairs]

/-- An affine hyperplane `H = {x in R^n | sum_i normal_i * x_i = offset}` over a commutative ring `R`. -/
@[ext]
structure AffineHyperplane (R : Type*) [CommRing R] (n : ℕ) where
  -- Normal vector `(a_1, ..., a_n) in R^n`.
  normal : Fin n → R
  -- Scalar offset `w in R`.
  offset : R

namespace AffineHyperplane

/-- Evaluates the linear part `sum_{i} normal_i * x_i` on a Boolean vector `x : Fin n -> Bool`. -/
def evalBool {R : Type*} [CommRing R] {n : ℕ} (H : AffineHyperplane R n) (x : Fin n → Bool) : R :=
  ∑ i : Fin n, if x i = true then H.normal i else 0

/-- Membership predicate `x in H cap {0, 1}^n`. -/
def containsBool {R : Type*} [CommRing R] {n : ℕ} (H : AffineHyperplane R n) (x : Fin n → Bool) : Prop :=
  H.evalBool x = H.offset

instance {R : Type*} [CommRing R] [DecidableEq R] {n : ℕ} (H : AffineHyperplane R n)
    (x : Fin n → Bool) : Decidable (H.containsBool x) := by
  unfold containsBool; infer_instance

/-- Finite set `H cap {0, 1}^n` of cube points lying on the hyperplane `H`. -/
def cubePoints {R : Type*} [CommRing R] [DecidableEq R] {n : ℕ}
    (H : AffineHyperplane R n) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x => H.containsBool x

/-- Membership characterization for `H.cubePoints`. -/
@[simp] theorem mem_cubePoints {R : Type*} [CommRing R] [DecidableEq R] {n : ℕ}
    (H : AffineHyperplane R n) {x : Fin n → Bool} :
    x ∈ H.cubePoints ↔ H.containsBool x := by
  simp [cubePoints]

/-- `H` is contained in `S subseteq {0, 1}^n` iff `H cap {0, 1}^n subseteq S`. -/
def ContainedIn {R : Type*} [CommRing R] {n : ℕ}
    (H : AffineHyperplane R n) (S : Finset (Fin n → Bool)) : Prop :=
  ∀ x : Fin n → Bool, H.containsBool x → x ∈ S

/-- If `H` is contained in `S`, then `H.cubePoints subseteq S`. -/
theorem cubePoints_subset_of_containedIn {R : Type*} [CommRing R] [DecidableEq R] {n : ℕ}
    {H : AffineHyperplane R n} {S : Finset (Fin n → Bool)} (hH : H.ContainedIn S) :
    H.cubePoints ⊆ S := fun x hx => hH x ((mem_cubePoints H).mp hx)

/-- Left half of the normal vector of a hyperplane on `Fin (2 * h)`. -/
def leftNormal {R : Type*} [CommRing R] {h : ℕ} (H : AffineHyperplane R (2 * h)) : Fin h → R :=
  fun i => H.normal ⟨i.1, by omega⟩

/-- Right half of the normal vector of a hyperplane on `Fin (2 * h)`. -/
def rightNormal {R : Type*} [CommRing R] {h : ℕ} (H : AffineHyperplane R (2 * h)) : Fin h → R :=
  fun i => H.normal ⟨h + i.1, by omega⟩

/-- Evaluates the left half `sum_{i=0}^{h-1} a_i x_i` on `x : Fin h -> Bool`. -/
def evalLeft {R : Type*} [CommRing R] {h : ℕ} (H : AffineHyperplane R (2 * h))
    (x : Fin h → Bool) : R :=
  ∑ i : Fin h, if x i = true then H.leftNormal i else 0

/-- Evaluates the right half `sum_{i=0}^{h-1} b_i y_i` on `y : Fin h -> Bool`. -/
def evalRight {R : Type*} [CommRing R] {h : ℕ} (H : AffineHyperplane R (2 * h))
    (y : Fin h → Bool) : R :=
  ∑ i : Fin h, if y i = true then H.rightNormal i else 0

/-- Left/right splitting identity for `H.evalBool (joinPair x y)`. -/
theorem evalBool_joinPair {R : Type*} [CommRing R] {h : ℕ} (H : AffineHyperplane R (2 * h))
    (x y : Fin h → Bool) :
    H.evalBool (joinPair x y) = H.evalLeft x + H.evalRight y := by
  unfold evalBool evalLeft evalRight leftNormal rightNormal
  have heq : (Finset.univ : Finset (Fin (2 * h))) =
      (Finset.univ.image fun i : Fin h => (⟨i.1, by omega⟩ : Fin (2 * h))) ∪
      (Finset.univ.image fun i : Fin h => (⟨h + i.1, by omega⟩ : Fin (2 * h))) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
    by_cases hj : j.1 < h
    · left; exact ⟨⟨j.1, hj⟩, by ext; rfl⟩
    · right; exact ⟨⟨j.1 - h, by omega⟩, by ext; dsimp only; omega⟩
  have hdisj : Disjoint
      (Finset.univ.image fun i : Fin h => (⟨i.1, by omega⟩ : Fin (2 * h)))
      (Finset.univ.image fun i : Fin h => (⟨h + i.1, by omega⟩ : Fin (2 * h))) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rcases Finset.mem_image.mp hj1 with ⟨i1, _, rfl⟩
    rcases Finset.mem_image.mp hj2 with ⟨i2, _, hEq⟩
    have hv := congrArg Fin.val hEq
    dsimp only at hv
    omega
  rw [heq, Finset.sum_union hdisj]
  congr 1
  · rw [Finset.sum_image (fun a _ b _ hab => by
      have hv := congrArg Fin.val hab; ext; exact hv)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [joinPair, i.2]
  · rw [Finset.sum_image (fun a _ b _ hab => by
      have hv := congrArg Fin.val hab; dsimp only at hv; ext; omega)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hnot : ¬ (h + i.1 < h) := by omega
    simp [joinPair, hnot]

end AffineHyperplane

/-- A finite list `C` of hyperplanes over `R` **exactly covers** `S subseteq {0, 1}^n` if
`S = (union_{H in C} H) cap {0, 1}^n`. -/
def IsExactHyperplaneCover {R : Type*} [CommRing R] {n : ℕ}
    (C : List (AffineHyperplane R n)) (S : Finset (Fin n → Bool)) : Prop :=
  ∀ x : Fin n → Bool, x ∈ S ↔ ∃ H ∈ C, H.containsBool x

/-- Every hyperplane in an exact cover of `S` is contained in `S`. -/
theorem containedIn_of_mem_exactCover {R : Type*} [CommRing R] {n : ℕ}
    {C : List (AffineHyperplane R n)} {S : Finset (Fin n → Bool)}
    (hC : IsExactHyperplaneCover C S) {H : AffineHyperplane R n} (hH : H ∈ C) :
    H.ContainedIn S := fun x hx => (hC x).mpr ⟨H, hH, hx⟩

/-- **Finite-`n` Clamp (`[DY22-P1-1]`):** Every exact hyperplane cover of a nonempty set `S`
contains at least `1` hyperplane. -/
theorem exactCover_length_ge_one_of_nonempty {R : Type*} [CommRing R] {n : ℕ}
    {C : List (AffineHyperplane R n)} {S : Finset (Fin n → Bool)}
    (hS : S.Nonempty) (hC : IsExactHyperplaneCover C S) : 1 ≤ C.length := by
  rcases hS with ⟨x, hx⟩
  rcases (hC x).mp hx with ⟨H, hH, _⟩
  exact List.length_pos_of_mem hH

/-- Every exact hyperplane cover of `D_{2h}` over any commutative ring has length at least `1`. -/
theorem exactCover_disjointSet_ge_one {R : Type*} [CommRing R] {h : ℕ}
    {C : List (AffineHyperplane R (2 * h))} (hC : IsExactHyperplaneCover C (disjointSet h)) :
    1 ≤ C.length :=
  exactCover_length_ge_one_of_nonempty (disjointSet_nonempty h) hC

/-- **Covering-to-Intersection Bound:** If every hyperplane contained in `S` hits at most `B`
points (or `H.cubePoints.card * den <= num`), then `S.card * den <= C.length * num`. -/
theorem exactCover_card_mul_le {R : Type*} [CommRing R] [DecidableEq R] {n : ℕ}
    {C : List (AffineHyperplane R n)} {S : Finset (Fin n → Bool)}
    (hC : IsExactHyperplaneCover C S) {den num : ℕ}
    (hbound : ∀ H : AffineHyperplane R n, H.ContainedIn S → H.cubePoints.card * den ≤ num) :
    S.card * den ≤ C.length * num := by
  classical
  have hsub : S ⊆ C.toFinset.biUnion AffineHyperplane.cubePoints := by
    intro x hx
    rcases (hC x).mp hx with ⟨H, hH, hxH⟩
    exact Finset.mem_biUnion.mpr ⟨H, List.mem_toFinset.mpr hH, (AffineHyperplane.mem_cubePoints H).mpr hxH⟩
  have hcard1 : S.card ≤ ∑ H ∈ C.toFinset, H.cubePoints.card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hcard2 : S.card * den ≤ ∑ H ∈ C.toFinset, H.cubePoints.card * den := by
    rw [← Finset.sum_mul]
    exact Nat.mul_le_mul_right den hcard1
  have hcard3 : ∑ H ∈ C.toFinset, H.cubePoints.card * den ≤ ∑ _H ∈ C.toFinset, num :=
    Finset.sum_le_sum fun H hH => hbound H (containedIn_of_mem_exactCover hC (List.mem_toFinset.mp hH))
  have hcard4 : (∑ _H ∈ C.toFinset, num) = C.toFinset.card * num := by
    simp [Finset.sum_const]
  exact hcard2.trans (hcard3.trans (hcard4.le.trans (Nat.mul_le_mul_right num (List.toFinset_card_le C))))

/-- **Full Hypercube Exact Cover (`ec({0,1}^n) <= 2`, p. 1):** For `n >= 1`, the two coordinate
hyperplanes `x_0 = 0` and `x_0 = 1` exactly cover `{0, 1}^n` over any commutative ring. -/
theorem exactCover_fullCube_le_two (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : List (AffineHyperplane R n), C.length = 2 ∧
      IsExactHyperplaneCover C Finset.univ := by
  let i0 : Fin n := ⟨0, by omega⟩
  let H0 : AffineHyperplane R n := ⟨fun i => if i = i0 then 1 else 0, 0⟩
  let H1 : AffineHyperplane R n := ⟨fun i => if i = i0 then 1 else 0, 1⟩
  refine ⟨[H0, H1], rfl, fun x => ?_⟩
  simp only [Finset.mem_univ, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, true_iff]
  have hev : ∀ (w : R), (⟨fun i => if i = i0 then 1 else 0, w⟩ : AffineHyperplane R n).evalBool x =
      if x i0 = true then 1 else 0 := fun w => by
    unfold AffineHyperplane.evalBool
    have hpt : ∀ i : Fin n, (if x i = true then (if i = i0 then (1 : R) else 0) else 0) =
        if i = i0 then (if x i0 = true then 1 else 0) else 0 := fun i => by
      by_cases hi : i = i0
      · subst hi; simp
      · simp [hi]
    simp_rw [hpt]
    simp
  cases hx0 : x i0
  · left; unfold AffineHyperplane.containsBool; dsimp only [H0]; rw [hev 0, hx0]; simp
  · right; unfold AffineHyperplane.containsBool; dsimp only [H1]; rw [hev 1, hx0]; simp

/-- **Exact Cover Complexity of Symmetric Functions (`ec(f) <= n + 1`, p. 2):**
Over `Z` (and `Q`, `R`), any set `S subseteq {0, 1}^n` depending only on Hamming weight is
exactly covered by at most `n + 1` slice hyperplanes `sum x_i = k`. -/
theorem exactCover_symmetric_le_succ {R : Type*} [CommRing R] [CharZero R] {n : ℕ}
    (S : Finset (Fin n → Bool))
    (hsym : ∀ x y : Fin n → Bool, hammingWeight x = hammingWeight y → (x ∈ S ↔ y ∈ S)) :
    ∃ C : List (AffineHyperplane R n), C.length ≤ n + 1 ∧ IsExactHyperplaneCover C S := by
  classical
  let sliceWts : List ℕ :=
    (List.range (n + 1)).filter fun k => decide (∃ x : Fin n → Bool, hammingWeight x = k ∧ x ∈ S)
  let Hslice : ℕ → AffineHyperplane R n := fun k => ⟨fun _ => 1, (k : R)⟩
  refine ⟨sliceWts.map Hslice, ?_, fun x => ?_⟩
  · rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  · have hev : ∀ k, (Hslice k).evalBool x = (hammingWeight x : R) := fun k => by
      unfold AffineHyperplane.evalBool Hslice hammingWeight
      simp
    constructor
    · intro hx
      refine ⟨Hslice (hammingWeight x), List.mem_map.mpr ⟨hammingWeight x, ?_, rfl⟩, ?_⟩
      · simp only [sliceWts, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨Nat.lt_succ_of_le (hammingWeight_le x), ⟨x, rfl, hx⟩⟩
      · unfold AffineHyperplane.containsBool; rw [hev]
    · rintro ⟨H, hH, hxH⟩
      rcases List.mem_map.mp hH with ⟨k, hk, rfl⟩
      simp only [sliceWts, List.mem_filter, List.mem_range, decide_eq_true_eq] at hk
      rcases hk.2 with ⟨y, hyw, hyS⟩
      unfold AffineHyperplane.containsBool at hxH
      rw [hev] at hxH
      have hwx : hammingWeight x = k := Nat.cast_injective hxH
      exact (hsym x y (hwx.trans hyw.symm)).mpr hyS

/-- **Exact `n = 2` (`h = 1`) Computation (`|D_2| = 3`, `ec(D_2) = 2`):**
Over any nontrivial commutative ring `R`, `D_2` admits a 2-hyperplane exact cover and every
hyperplane contained in `D_2` hits at most `2` points, so no 1-hyperplane cover exists. -/
theorem disjointSet_two_exact_cover_eq_two (R : Type*) [CommRing R] [Nontrivial R] [DecidableEq R] :
    (disjointSet 1).card = 3 ∧
    (∃ C : List (AffineHyperplane R 2), C.length = 2 ∧ IsExactHyperplaneCover C (disjointSet 1)) ∧
    (∀ H : AffineHyperplane R 2, H.ContainedIn (disjointSet 1) → H.cubePoints.card ≤ 2) ∧
    (∀ C : List (AffineHyperplane R 2), IsExactHyperplaneCover C (disjointSet 1) → 2 ≤ C.length) := by
  have hcard3 : (disjointSet 1).card = 3 := by simpa using card_disjointSet 1
  let Hx : AffineHyperplane R 2 := ⟨fun i => if i = (0 : Fin 2) then 1 else 0, 0⟩
  let Hy : AffineHyperplane R 2 := ⟨fun i => if i = (1 : Fin 2) then 1 else 0, 0⟩
  have hcov : IsExactHyperplaneCover [Hx, Hy] (disjointSet 1) := by
    intro z
    have hmem : z ∈ disjointSet 1 ↔ ¬ (z 0 = true ∧ z 1 = true) := by
      rw [mem_disjointSet]
      constructor
      · intro h; exact h 0
      · intro h i; have hi : i = 0 := Subsingleton.elim _ _; subst hi; exact h
    have hevX : Hx.evalBool z = if z 0 = true then 1 else 0 := by
      unfold AffineHyperplane.evalBool Hx
      rw [Fin.sum_univ_two]; simp
    have hevY : Hy.evalBool z = if z 1 = true then 1 else 0 := by
      unfold AffineHyperplane.evalBool Hy
      rw [Fin.sum_univ_two]; simp
    rw [hmem]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      AffineHyperplane.containsBool, hevX, hevY]
    cases h0 : z 0 <;> cases h1 : z 1 <;> simp [Hx, Hy]
  have hle2 : ∀ H : AffineHyperplane R 2, H.ContainedIn (disjointSet 1) → H.cubePoints.card ≤ 2 := by
    intro H hH
    have hsub : H.cubePoints ⊆ disjointSet 1 := H.cubePoints_subset_of_containedIn hH
    by_contra hgt
    have hge3 : 3 ≤ H.cubePoints.card := by omega
    have heq : H.cubePoints = disjointSet 1 :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    let z00 : Fin 2 → Bool := fun _ => false
    let z10 : Fin 2 → Bool := fun i => decide (i = (0 : Fin 2))
    let z01 : Fin 2 → Bool := fun i => decide (i = (1 : Fin 2))
    let z11 : Fin 2 → Bool := fun _ => true
    have h00 : H.containsBool z00 := by
      rw [← AffineHyperplane.mem_cubePoints, heq, mem_disjointSet]
      intro i; simp [z00, splitPair]
    have h10 : H.containsBool z10 := by
      rw [← AffineHyperplane.mem_cubePoints, heq, mem_disjointSet]
      intro i; have hi : i = 0 := Subsingleton.elim _ _; subst hi
      simp [z10, splitPair]
    have h01 : H.containsBool z01 := by
      rw [← AffineHyperplane.mem_cubePoints, heq, mem_disjointSet]
      intro i; have hi : i = 0 := Subsingleton.elim _ _; subst hi
      simp [z01, splitPair]
    unfold AffineHyperplane.containsBool AffineHyperplane.evalBool at h00 h10 h01
    rw [Fin.sum_univ_two] at h00 h10 h01
    simp only [z00, z10, z01, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte, add_zero] at h00 h10 h01
    have h01' : H.normal 1 = H.offset := by simpa using h01
    have h10' : H.normal 0 = H.offset := by simpa using h10
    have h11 : H.containsBool z11 := by
      unfold AffineHyperplane.containsBool AffineHyperplane.evalBool
      rw [Fin.sum_univ_two]
      simp only [z11, ↓reduceIte]
      rw [h10', h01', ← h00, add_zero]
    have h11_mem : z11 ∈ disjointSet 1 := hH z11 h11
    rw [mem_disjointSet] at h11_mem
    exact h11_mem 0 ⟨rfl, rfl⟩
  refine ⟨hcard3, ⟨[Hx, Hy], rfl, hcov⟩, hle2, fun C hC => ?_⟩
  have hm := exactCover_card_mul_le hC (den := 1) (num := 2) (fun H hH => by simpa using hle2 H hH)
  rw [hcard3] at hm
  omega

/-- **Conjecture Sharpness Witness (p. 3 Remark):** Over any characteristic-zero commutative ring
(with positive naturals, e.g., `Z`, `Q`, `R`), the hyperplane `sum_{i} y_i = 0` is contained in
`D_{2h}` and satisfies `|H cap {0, 1}^{2h}| = 2^h`. -/
theorem disjointSet_conjecture_sharpness_witness (R : Type*) [CommRing R] [CharZero R] [DecidableEq R]
    (h : ℕ) :
    ∃ H : AffineHyperplane R (2 * h),
      H.ContainedIn (disjointSet h) ∧ H.cubePoints.card = 2 ^ h := by
  let H : AffineHyperplane R (2 * h) :=
    ⟨fun j => if j.1 < h then 0 else 1, 0⟩
  have hev : ∀ x y : Fin h → Bool, H.evalBool (joinPair x y) = (hammingWeight y : R) := fun x y => by
    rw [H.evalBool_joinPair]
    have hL : H.evalLeft x = 0 := by
      unfold AffineHyperplane.evalLeft AffineHyperplane.leftNormal H
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [i.2]
    have hR : H.evalRight y = (hammingWeight y : R) := by
      unfold AffineHyperplane.evalRight AffineHyperplane.rightNormal H hammingWeight
      have hpt : ∀ i : Fin h, (if y i = true then (if h + i.1 < h then (0 : R) else 1) else 0) =
          if y i = true then 1 else 0 := fun i => by
        have hnot : ¬ (h + i.1 < h) := by omega
        simp [hnot]
      simp_rw [hpt]
      simp
    rw [hL, hR, zero_add]
  have hiff : ∀ z : Fin (2 * h) → Bool, H.containsBool z ↔ (splitPair z).2 = fun _ => false := fun z => by
    have hz : z = joinPair (splitPair z).1 (splitPair z).2 :=
      ((splitJoinEquiv h).left_inv z).symm
    conv_lhs => rw [hz]
    unfold AffineHyperplane.containsBool
    rw [hev]
    dsimp only [H]
    constructor
    · intro hw
      have hw0 : hammingWeight (splitPair z).2 = 0 := by
        exact_mod_cast hw
      funext i
      by_contra hne
      have ht : (splitPair z).2 i = true := by
        cases h' : (splitPair z).2 i
        · exact absurd h' hne
        · rfl
      have hpos : 0 < hammingWeight (splitPair z).2 :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ht⟩⟩
      omega
    · intro hy
      have hw0 : hammingWeight (splitPair z).2 = 0 := by simp [hammingWeight, hy]
      simp [hw0]
  refine ⟨H, fun z hz => ?_, ?_⟩
  · rw [mem_disjointSet]
    have hy0 := (hiff z).mp hz
    intro i ⟨_, h2⟩
    rw [hy0] at h2
    exact Bool.false_ne_true h2
  · have hbij : H.cubePoints.card = (Finset.univ : Finset (Fin h → Bool)).card := by
      refine Finset.card_bij (fun z _ => (splitPair z).1) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro z₁ hz₁ z₂ hz₂ heq
        have hy₁ := (hiff z₁).mp ((AffineHyperplane.mem_cubePoints H).mp hz₁)
        have hy₂ := (hiff z₂).mp ((AffineHyperplane.mem_cubePoints H).mp hz₂)
        exact (splitJoinEquiv h).injective (Prod.ext heq (hy₁.trans hy₂.symm))
      · intro x _
        refine ⟨joinPair x (fun _ => false), ?_, ?_⟩
        · rw [AffineHyperplane.mem_cubePoints, hiff]
          change ((splitJoinEquiv h) ((splitJoinEquiv h).symm (x, fun _ => false))).2 = _
          rw [(splitJoinEquiv h).apply_symm_apply]
        · change ((splitJoinEquiv h) ((splitJoinEquiv h).symm (x, fun _ => false))).1 = x
          rw [(splitJoinEquiv h).apply_symm_apply]
    simpa [Fintype.card_pi] using hbij

/-- Monotone depth-2 DNF `(x, y) |-> OR_{i=1}^h (x_i AND y_i)` of size `h` whose `false`-preimage
equals `disjointSet h` (p. 2 separation between exact cover complexity and monotone depth-2 circuits). -/
def disjointnessOrDNF (h : ℕ) (z : Fin (2 * h) → Bool) : Bool :=
  decide (∃ i : Fin h, (splitPair z).1 i = true ∧ (splitPair z).2 i = true)

/-- The `false`-preimage of `disjointnessOrDNF h` is precisely `disjointSet h`. -/
theorem disjointnessOrDNF_eq_false_iff {h : ℕ} (z : Fin (2 * h) → Bool) :
    disjointnessOrDNF h z = false ↔ z ∈ disjointSet h := by
  simp [disjointnessOrDNF, mem_disjointSet, DisjointPair]

/-! ## Section 2: Equation (1) Arbitrary-Ring Finite Slice Decomposition -/

/-- A finite family of pairwise-disjoint 1-monochromatic rectangles `(A_k x B_k) subseteq D_{2h}`
represented in subset coordinates `Finset (Fin h)` (matching the Remark on p. 3). -/
structure DisjointRectFamily (h : ℕ) (ι : Type*) where
  -- Finite index set `K_att`.
  K : Finset ι
  -- Left rectangle factor `A_k subseteq 2^[h]`.
  A : ι → Finset (Finset (Fin h))
  -- Right rectangle factor `B_k subseteq 2^[h]`.
  B : ι → Finset (Finset (Fin h))
  -- Pairwise disjointness of `{A_k}_{k in K}`.
  disjA : Set.Pairwise (K : Set ι) fun k₁ k₂ => Disjoint (A k₁) (A k₂)
  -- Pairwise disjointness of `{B_k}_{k in K}`.
  disjB : Set.Pairwise (K : Set ι) fun k₁ k₂ => Disjoint (B k₁) (B k₂)
  -- 1-monochromaticity: every pair `(x, y) in A_k x B_k` is disjoint.
  mono : ∀ k ∈ K, ∀ x ∈ A k, ∀ y ∈ B k, Disjoint x y

namespace AffineHyperplane

/-- Finite set `K_att` of attained left-half values `sum_{i=1}^h a_i x_i` over `x in {0, 1}^h`. -/
def sliceKeys {R : Type*} [CommRing R] [DecidableEq R] {h : ℕ}
    (H : AffineHyperplane R (2 * h)) : Finset R :=
  Finset.univ.image H.evalLeft

/-- **Attained Key Cardinality Bound:** `|K_att| <= 2^h`. -/
theorem card_sliceKeys_le {R : Type*} [CommRing R] [DecidableEq R] {h : ℕ}
    (H : AffineHyperplane R (2 * h)) : H.sliceKeys.card ≤ 2 ^ h := by
  calc H.sliceKeys.card ≤ (Finset.univ : Finset (Fin h → Bool)).card := Finset.card_image_le
    _ = 2 ^ h := by simp [Fintype.card_pi]

/-- Left slice `A_k = {x subseteq [h] | sum_{i in x} a_i = k}` for `k in R`. -/
def leftSlice {R : Type*} [CommRing R] [DecidableEq R] {h : ℕ}
    (H : AffineHyperplane R (2 * h)) (k : R) : Finset (Finset (Fin h)) :=
  Finset.univ.filter fun s => H.evalLeft (ofSuppSet s) = k

/-- Right slice `B_k = {y subseteq [h] | sum_{i in y} b_i = w - k}` for `k in R`. -/
def rightSlice {R : Type*} [CommRing R] [DecidableEq R] {h : ℕ}
    (H : AffineHyperplane R (2 * h)) (k : R) : Finset (Finset (Fin h)) :=
  Finset.univ.filter fun s => H.evalRight (ofSuppSet s) = H.offset - k

/-- **Equation (1) Slice Decomposition:** For any hyperplane `H` over any `[CommRing R]`
contained in `D_{2h}`, `(sliceKeys, leftSlice, rightSlice)` forms a `DisjointRectFamily h R`. -/
def toDisjointRectFamily {R : Type*} [CommRing R] [DecidableEq R] {h : ℕ}
    (H : AffineHyperplane R (2 * h)) (hH : H.ContainedIn (disjointSet h)) :
    DisjointRectFamily h R where
  K := H.sliceKeys
  A := H.leftSlice
  B := H.rightSlice
  disjA k₁ _ k₂ _ hne := by
    dsimp only
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [leftSlice, Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2
    exact hne (hs1.symm.trans hs2)
  disjB k₁ _ k₂ _ hne := by
    dsimp only
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [rightSlice, Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2
    have hsub : H.offset - k₁ = H.offset - k₂ := hs1.symm.trans hs2
    have hk : k₁ = k₂ := by
      have := congrArg (fun r => H.offset - r) hsub
      simpa using this
    exact hne hk
  mono k _ x hx y hy := by
    simp only [leftSlice, rightSlice, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have hcont : H.containsBool (joinPair (ofSuppSet x) (ofSuppSet y)) := by
      unfold containsBool
      rw [H.evalBool_joinPair, hx, hy, add_sub_cancel]
    have hmem := hH _ hcont
    rw [joinPair_mem_disjointSet, disjointPair_ofSuppSet_iff] at hmem
    exact hmem

/-- **Equation (1) Pointwise Equivalence:** `(x, y) in H` iff `(x, y) in A_k x B_k` for some
attained `k in H.sliceKeys`. -/
theorem eq1_hyperplane_slice_iff {R : Type*} [CommRing R] [DecidableEq R] {h : ℕ}
    (H : AffineHyperplane R (2 * h)) (x y : Finset (Fin h)) :
    H.containsBool (joinPair (ofSuppSet x) (ofSuppSet y)) ↔
      ∃ k ∈ H.sliceKeys, x ∈ H.leftSlice k ∧ y ∈ H.rightSlice k := by
  unfold containsBool
  rw [H.evalBool_joinPair]
  constructor
  · intro heq
    refine ⟨H.evalLeft (ofSuppSet x), Finset.mem_image.mpr ⟨ofSuppSet x, Finset.mem_univ _, rfl⟩,
      by simp [leftSlice], ?_⟩
    simp only [rightSlice, Finset.mem_filter, Finset.mem_univ, true_and]
    exact eq_sub_of_add_eq' heq
  · rintro ⟨k, _, hx, hy⟩
    simp only [leftSlice, rightSlice, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    rw [hx, hy, add_sub_cancel]

end AffineHyperplane

/-! ## Section 3: Pure-Rational MGF Concentration (`Claim 2.1`) -/

/-- Exact rational generating function over `D_{2h}`:
`sum_{(x, y) in D_{2h}} r^{|x|} = (2 + r)^h`. -/
theorem disjointPairs_mgf_fst (h : ℕ) (r : ℚ) :
    (∑ p ∈ disjointPairs h, r ^ hammingWeight p.1) = (2 + r) ^ h := by
  have hcode : (∑ p ∈ disjointPairs h, r ^ hammingWeight p.1) =
      ∑ f : Fin h → Fin 3, ∏ i : Fin h, if f i = (2 : Fin 3) then r else 1 := by
    rw [← Finset.sum_attach (disjointPairs h)]
    refine Fintype.sum_equiv (disjointPairCodeEquiv h) _ _ fun p => ?_
    rcases p with ⟨⟨x, y⟩, hp⟩
    have hprod : (∏ i : Fin h, if (disjointPairCodeEquiv h ⟨(x, y), hp⟩) i = (2 : Fin 3)
        then r else 1) = ∏ i : Fin h, if x i = true then r else 1 := by
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [disjointPairCodeEquiv]
      cases hx : x i <;> cases hy : y i <;> simp [hx, hy]
    rw [hprod, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rfl
  rw [hcode, ← Fintype.prod_sum (fun (_ : Fin h) (c : Fin 3) => if c = (2 : Fin 3) then r else 1)]
  have hfactor : (∑ c : Fin 3, if c = (2 : Fin 3) then r else 1) = 2 + r := by
    rw [Fin.sum_univ_three]
    norm_num
  simp_rw [hfactor]
  simp

/-- Symmetric exact rational generating function for `|y|`:
`sum_{(x, y) in D_{2h}} r^{|y|} = (2 + r)^h`. -/
theorem disjointPairs_mgf_snd (h : ℕ) (r : ℚ) :
    (∑ p ∈ disjointPairs h, r ^ hammingWeight p.2) = (2 + r) ^ h := by
  have hswap : (∑ p ∈ disjointPairs h, r ^ hammingWeight p.2) =
      ∑ p ∈ disjointPairs h, r ^ hammingWeight p.1 := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [mem_disjointPairs] at hp ⊢
      intro i ⟨h1, h2⟩; exact hp i ⟨h2, h1⟩
    · intro p₁ _ p₂ _ hEq
      exact Prod.ext (congrArg Prod.snd hEq) (congrArg Prod.fst hEq)
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      rw [mem_disjointPairs] at hp ⊢
      intro i ⟨h1, h2⟩; exact hp i ⟨h2, h1⟩
    · intro p _; rfl
  rw [hswap, disjointPairs_mgf_fst]

/-- Elementary Bernoulli power bound in `Q`: for `k >= 2`, `((k - 1) / k)^k <= 1 / 2`. -/
theorem one_sub_inv_pow_le_half_rat {k : ℕ} (hk : 2 ≤ k) :
    (((k - 1 : ℕ) : ℚ) / (k : ℚ)) ^ k ≤ 1 / 2 := by
  have hbern : ∀ m : ℕ, ∀ t : ℚ, 0 ≤ t → 1 + (m : ℚ) * t ≤ (1 + t) ^ m := by
    intro m t ht
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      have hnn : 0 ≤ (m : ℚ) * t ^ 2 := by positivity
      have h1 : 1 + ((m + 1 : ℕ) : ℚ) * t ≤ (1 + (m : ℚ) * t) * (1 + t) := by
        push_cast; nlinarith only [hnn]
      exact h1.trans (mul_le_mul_of_nonneg_right ih (by linarith))
  have hk1_pos : (0 : ℚ) < ((k - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < k - 1)
  have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
  have ht_nn : (0 : ℚ) ≤ 1 / ((k - 1 : ℕ) : ℚ) := by positivity
  have hge2 : (2 : ℚ) ≤ ((k : ℚ) / ((k - 1 : ℕ) : ℚ)) ^ k := by
    have hstep := hbern k (1 / ((k - 1 : ℕ) : ℚ)) ht_nn
    have hbase : 1 + 1 / ((k - 1 : ℕ) : ℚ) = (k : ℚ) / ((k - 1 : ℕ) : ℚ) := by
      have hksub : ((k - 1 : ℕ) : ℚ) + 1 = (k : ℚ) := by exact_mod_cast (by omega : k - 1 + 1 = k)
      field_simp [ne_of_gt hk1_pos]; linarith
    have hge1 : (1 : ℚ) ≤ (k : ℚ) * (1 / ((k - 1 : ℕ) : ℚ)) := by
      rw [mul_one_div, one_le_div hk1_pos]; exact_mod_cast (by omega : k - 1 ≤ k)
    rw [hbase] at hstep
    linarith
  have hinv : (((k - 1 : ℕ) : ℚ) / (k : ℚ)) ^ k = (((k : ℚ) / ((k - 1 : ℕ) : ℚ)) ^ k)⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [hinv, one_div]
  exact inv_anti₀ (by norm_num) hge2

/-- Positive-exponent pure-rational power-Markov lemma: if `1 <= d` and `B <= (a z)^d` for all
`z in S` with `0 <= a z`, then `(S.card : Q)^d * B <= (sum_{z in S} a z)^d`. -/
theorem card_pow_mul_le_sum_pow_of_pos {α : Type*} (S : Finset α) (a : α → ℚ) (B : ℚ) {d : ℕ}
    (hd : 1 ≤ d) (ha : ∀ z ∈ S, 0 ≤ a z) (hbound : ∀ z ∈ S, B ≤ (a z) ^ d) :
    (S.card : ℚ) ^ d * B ≤ (∑ z ∈ S, a z) ^ d := by
  by_cases hS : S.Nonempty
  · obtain ⟨z0, hz0, hmin⟩ := S.exists_min_image a hS
    have hmul : (S.card : ℚ) * a z0 ≤ ∑ z ∈ S, a z := by
      calc (S.card : ℚ) * a z0 = ∑ _z ∈ S, a z0 := by simp [Finset.sum_const]
        _ ≤ ∑ z ∈ S, a z := Finset.sum_le_sum hmin
    have hpow : ((S.card : ℚ) * a z0) ^ d ≤ (∑ z ∈ S, a z) ^ d :=
      pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (ha z0 hz0)) hmul d
    rw [mul_pow] at hpow
    exact (mul_le_mul_of_nonneg_left (hbound z0 hz0) (pow_nonneg (Nat.cast_nonneg _) d)).trans hpow
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    have hne : d ≠ 0 := by omega
    simp [zero_pow hne]

/-- Exact integer certification for the upper-tail MGF (`r = 34 / 33`):
`(100^50 * 33^17) / (99^50 * 34^17) <= 249 / 250`. -/
theorem mgf_upper_ratio_cert :
    (100 : ℚ) ^ 50 * 33 ^ 17 / (99 ^ 50 * 34 ^ 17) ≤ 249 / 250 := by
  norm_num

/-- Exact integer certification for the lower-tail MGF (`r = 32 / 33`):
`(98^150 * 33^49) / (99^150 * 32^49) <= 99 / 100`. -/
theorem mgf_lower_ratio_cert :
    (98 : ℚ) ^ 150 * 33 ^ 49 / (99 ^ 150 * 32 ^ 49) ≤ 99 / 100 := by
  norm_num

/-- Extract a floor-exponent bound `x <= (1 / 2)^(h / K)` from `x^K <= (1 / 2)^h` in `Q`. -/
theorem rat_le_half_pow_div_of_pow_le {x : ℚ} {h K : ℕ} (_hx : 0 ≤ x) (hK : 1 ≤ K)
    (hpow : x ^ K ≤ (1 / 2 : ℚ) ^ h) :
    x ≤ (1 / 2 : ℚ) ^ (h / K) := by
  have h1 : (1 / 2 : ℚ) ^ h ≤ ((1 / 2 : ℚ) ^ (h / K)) ^ K := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by rw [mul_comm]; exact Nat.mul_div_le h K)
  have hle : x ^ K ≤ ((1 / 2 : ℚ) ^ (h / K)) ^ K := hpow.trans h1
  by_contra hgt
  push Not at hgt
  have hstrict : ((1 / 2 : ℚ) ^ (h / K)) ^ K < x ^ K :=
    pow_lt_pow_left₀ hgt (by positivity) (by omega)
  linarith

/-- **Claim 2.1 Upper Tail (`r = 34/33`):** The fraction of pairs `(x, y) in D_{2h}` with
`50 * |x| >= 17 * h` (i.e. `|x| >= (1/6 + 1/300) * 2h`) is at most `(1 / 2)^(h / 15000)`. -/
theorem claim2_1_upper_tail_fst (h : ℕ) :
    (((disjointPairs h).filter fun p => 17 * h ≤ 50 * hammingWeight p.1).card : ℚ) / (3 ^ h : ℚ) ≤
      (1 / 2 : ℚ) ^ (h / 15000) := by
  set S := (disjointPairs h).filter fun p => 17 * h ≤ 50 * hammingWeight p.1
  set r : ℚ := 34 / 33
  have hr1 : (1 : ℚ) ≤ r := by dsimp [r]; norm_num
  have hmarkov : (S.card : ℚ) ^ 50 * r ^ (17 * h) ≤ ((2 + r) ^ h) ^ 50 := by
    have h1 := card_pow_mul_le_sum_pow_of_pos S (fun p => r ^ hammingWeight p.1) (r ^ (17 * h))
      (by norm_num : 1 ≤ 50) (fun _ _ => by positivity) (fun p hp => by
        rw [← pow_mul]
        have hmem := (Finset.mem_filter.mp hp).2
        exact pow_le_pow_right₀ hr1 (by omega))
    have h2 : ∑ p ∈ S, r ^ hammingWeight p.1 ≤ ∑ p ∈ disjointPairs h, r ^ hammingWeight p.1 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    rw [disjointPairs_mgf_fst h r] at h2
    exact h1.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) h2 50)
  have h50 : ((S.card : ℚ) / (3 ^ h : ℚ)) ^ 50 ≤ (249 / 250 : ℚ) ^ h := by
    rw [div_pow]
    have hden_pos : (0 : ℚ) < ((3 ^ h : ℚ) ^ 50) * r ^ (17 * h) := by positivity
    have halg : ((2 + r) ^ h) ^ 50 / (((3 ^ h : ℚ) ^ 50) * r ^ (17 * h)) =
        ((100 : ℚ) ^ 50 * 33 ^ 17 / (99 ^ 50 * 34 ^ 17)) ^ h := by
      dsimp [r]
      rw [show ((2 + (34 : ℚ) / 33) ^ h) ^ 50 = ((100 / 33 : ℚ) ^ 50) ^ h by
        rw [show (2 : ℚ) + 34 / 33 = 100 / 33 by norm_num, ← pow_mul, ← pow_mul, mul_comm]]
      rw [show ((3 ^ h : ℚ) ^ 50) = ((3 : ℚ) ^ 50) ^ h by rw [← pow_mul, ← pow_mul, mul_comm]]
      rw [show (34 / 33 : ℚ) ^ (17 * h) = ((34 / 33 : ℚ) ^ 17) ^ h by rw [← pow_mul]]
      rw [← mul_pow, ← div_pow]
      congr 1; norm_num
    have hdiv : (S.card : ℚ) ^ 50 / (3 ^ h : ℚ) ^ 50 ≤
        ((2 + r) ^ h) ^ 50 / (((3 ^ h : ℚ) ^ 50) * r ^ (17 * h)) := by
      rw [div_le_div_iff₀ (by positivity) hden_pos]
      have := mul_le_mul_of_nonneg_left hmarkov (by positivity : (0 : ℚ) ≤ (3 ^ h : ℚ) ^ 50)
      linarith
    exact hdiv.trans (by
      rw [halg]
      exact pow_le_pow_left₀ (by positivity) mgf_upper_ratio_cert h)
  have h12500 : ((S.card : ℚ) / (3 ^ h : ℚ)) ^ 12500 ≤ (1 / 2 : ℚ) ^ h := by
    calc ((S.card : ℚ) / (3 ^ h : ℚ)) ^ 12500
        = (((S.card : ℚ) / (3 ^ h : ℚ)) ^ 50) ^ 250 := by rw [← pow_mul]
      _ ≤ ((249 / 250 : ℚ) ^ h) ^ 250 := pow_le_pow_left₀ (by positivity) h50 250
      _ = ((249 / 250 : ℚ) ^ 250) ^ h := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (1 / 2 : ℚ) ^ h :=
          pow_le_pow_left₀ (by positivity) (by simpa using one_sub_inv_pow_le_half_rat (k := 250) (by norm_num)) h
  have hle1 : (S.card : ℚ) / (3 ^ h : ℚ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have := Finset.card_filter_le (disjointPairs h) (fun p => 17 * h ≤ 50 * hammingWeight p.1)
    rw [card_disjointPairs] at this
    exact_mod_cast this
  have h15000 : ((S.card : ℚ) / (3 ^ h : ℚ)) ^ 15000 ≤ (1 / 2 : ℚ) ^ h :=
    (pow_le_pow_of_le_one (by positivity) hle1 (by norm_num : 12500 ≤ 15000)).trans h12500
  exact rat_le_half_pow_div_of_pow_le (by positivity) (by norm_num) h15000

/-- **Claim 2.1 Lower Tail (`r = 32/33`):** The fraction of pairs `(x, y) in D_{2h}` with
`150 * |x| <= 49 * h` (i.e. `|x| <= (1/6 - 1/300) * 2h`) is at most `(1 / 2)^(h / 15000)`. -/
theorem claim2_1_lower_tail_fst (h : ℕ) :
    (((disjointPairs h).filter fun p => 150 * hammingWeight p.1 ≤ 49 * h).card : ℚ) / (3 ^ h : ℚ) ≤
      (1 / 2 : ℚ) ^ (h / 15000) := by
  set S := (disjointPairs h).filter fun p => 150 * hammingWeight p.1 ≤ 49 * h
  set r : ℚ := 32 / 33
  have hr0 : (0 : ℚ) ≤ r := by dsimp [r]; norm_num
  have hr1 : r ≤ 1 := by dsimp [r]; norm_num
  have hmarkov : (S.card : ℚ) ^ 150 * r ^ (49 * h) ≤ ((2 + r) ^ h) ^ 150 := by
    have h1 := card_pow_mul_le_sum_pow_of_pos S (fun p => r ^ hammingWeight p.1) (r ^ (49 * h))
      (by norm_num : 1 ≤ 150) (fun _ _ => by positivity) (fun p hp => by
        rw [← pow_mul]
        exact pow_le_pow_of_le_one hr0 hr1 (by rw [mul_comm]; exact (Finset.mem_filter.mp hp).2))
    have h2 : ∑ p ∈ S, r ^ hammingWeight p.1 ≤ ∑ p ∈ disjointPairs h, r ^ hammingWeight p.1 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    rw [disjointPairs_mgf_fst h r] at h2
    exact h1.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) h2 150)
  have h150 : ((S.card : ℚ) / (3 ^ h : ℚ)) ^ 150 ≤ (99 / 100 : ℚ) ^ h := by
    rw [div_pow]
    have hden_pos : (0 : ℚ) < ((3 ^ h : ℚ) ^ 150) * r ^ (49 * h) := by positivity
    have halg : ((2 + r) ^ h) ^ 150 / (((3 ^ h : ℚ) ^ 150) * r ^ (49 * h)) =
        ((98 : ℚ) ^ 150 * 33 ^ 49 / (99 ^ 150 * 32 ^ 49)) ^ h := by
      dsimp [r]
      rw [show ((2 + (32 : ℚ) / 33) ^ h) ^ 150 = ((98 / 33 : ℚ) ^ 150) ^ h by
        rw [show (2 : ℚ) + 32 / 33 = 98 / 33 by norm_num, ← pow_mul, ← pow_mul, mul_comm]]
      rw [show ((3 ^ h : ℚ) ^ 150) = ((3 : ℚ) ^ 150) ^ h by rw [← pow_mul, ← pow_mul, mul_comm]]
      rw [show (32 / 33 : ℚ) ^ (49 * h) = ((32 / 33 : ℚ) ^ 49) ^ h by rw [← pow_mul]]
      rw [← mul_pow, ← div_pow]
      congr 1; norm_num
    have hdiv : (S.card : ℚ) ^ 150 / (3 ^ h : ℚ) ^ 150 ≤
        ((2 + r) ^ h) ^ 150 / (((3 ^ h : ℚ) ^ 150) * r ^ (49 * h)) := by
      rw [div_le_div_iff₀ (by positivity) hden_pos]
      have := mul_le_mul_of_nonneg_left hmarkov (by positivity : (0 : ℚ) ≤ (3 ^ h : ℚ) ^ 150)
      linarith
    exact hdiv.trans (by
      rw [halg]
      exact pow_le_pow_left₀ (by positivity) mgf_lower_ratio_cert h)
  have h15000 : ((S.card : ℚ) / (3 ^ h : ℚ)) ^ 15000 ≤ (1 / 2 : ℚ) ^ h := by
    calc ((S.card : ℚ) / (3 ^ h : ℚ)) ^ 15000
        = (((S.card : ℚ) / (3 ^ h : ℚ)) ^ 150) ^ 100 := by rw [← pow_mul]
      _ ≤ ((99 / 100 : ℚ) ^ h) ^ 100 := pow_le_pow_left₀ (by positivity) h150 100
      _ = ((99 / 100 : ℚ) ^ 100) ^ h := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (1 / 2 : ℚ) ^ h :=
          pow_le_pow_left₀ (by positivity) (by simpa using one_sub_inv_pow_le_half_rat (k := 100) (by norm_num)) h
  exact rat_le_half_pow_div_of_pow_le (by positivity) (by norm_num) h15000

/-- Good Hamming-weight window `49 * h <= 150 * ell <= 51 * h` (`delta = 1 / 300`, `n = 2h`). -/
def GoodWeight (h ℓ : ℕ) : Prop :=
  49 * h ≤ 150 * ℓ ∧ 150 * ℓ ≤ 51 * h

instance (h ℓ : ℕ) : Decidable (GoodWeight h ℓ) := by
  unfold GoodWeight; infer_instance

/-- Bad-weight subset of `disjointPairs h` where `|x|` or `|y|` lies outside `GoodWeight h`. -/
def badWeightPairs (h : ℕ) : Finset ((Fin h → Bool) × (Fin h → Bool)) :=
  (disjointPairs h).filter fun p => ¬ (GoodWeight h (hammingWeight p.1) ∧ GoodWeight h (hammingWeight p.2))

/-- **Claim 2.1 (`dy22_claim2_1_weight_concentration`, Pure-`Q`):**
Under uniform `mu` on `D_{2h}`, the fraction of pairs `(x, y)` outside `[49n/300, 51n/300]^2`
is at most `4 * (1 / 2)^(h / 15000)`. -/
theorem dy22_claim2_1_weight_concentration (h : ℕ) :
    ((badWeightPairs h).card : ℚ) ≤ 4 * (1 / 2 : ℚ) ^ (h / 15000) * (3 ^ h : ℚ) := by
  let SxHi := (disjointPairs h).filter fun p => 17 * h ≤ 50 * hammingWeight p.1
  let SxLo := (disjointPairs h).filter fun p => 150 * hammingWeight p.1 ≤ 49 * h
  let SyHi := (disjointPairs h).filter fun p => 17 * h ≤ 50 * hammingWeight p.2
  let SyLo := (disjointPairs h).filter fun p => 150 * hammingWeight p.2 ≤ 49 * h
  have hsub : badWeightPairs h ⊆ SxHi ∪ SxLo ∪ SyHi ∪ SyLo := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpD, hbad⟩
    simp only [GoodWeight] at hbad
    simp only [Finset.mem_union, SxHi, SxLo, SyHi, SyLo, Finset.mem_filter]
    by_cases h1 : 17 * h ≤ 50 * hammingWeight p.1
    · left; left; left; exact ⟨hpD, h1⟩
    · by_cases h2 : 150 * hammingWeight p.1 ≤ 49 * h
      · left; left; right; exact ⟨hpD, h2⟩
      · by_cases h3 : 17 * h ≤ 50 * hammingWeight p.2
        · left; right; exact ⟨hpD, h3⟩
        · right; exact ⟨hpD, by omega⟩
  have hcard : (badWeightPairs h).card ≤ SxHi.card + SxLo.card + SyHi.card + SyLo.card := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (SxHi ∪ SxLo ∪ SyHi) SyLo
    have h3 := Finset.card_union_le (SxHi ∪ SxLo) SyHi
    have h4 := Finset.card_union_le SxHi SxLo
    omega
  have hswapHi : SyHi.card = SxHi.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [SyHi, SxHi, Finset.mem_filter, mem_disjointPairs] at hp ⊢
      exact ⟨fun i ⟨a, b⟩ => hp.1 i ⟨b, a⟩, hp.2⟩
    · intro p₁ _ p₂ _ hEq; exact Prod.ext (congrArg Prod.snd hEq) (congrArg Prod.fst hEq)
    · intro p hp
      simp only [SyHi, SxHi, Finset.mem_filter, mem_disjointPairs] at hp ⊢
      exact ⟨(p.2, p.1), ⟨fun i ⟨a, b⟩ => hp.1 i ⟨b, a⟩, hp.2⟩, rfl⟩
  have hswapLo : SyLo.card = SxLo.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [SyLo, SxLo, Finset.mem_filter, mem_disjointPairs] at hp ⊢
      exact ⟨fun i ⟨a, b⟩ => hp.1 i ⟨b, a⟩, hp.2⟩
    · intro p₁ _ p₂ _ hEq; exact Prod.ext (congrArg Prod.snd hEq) (congrArg Prod.fst hEq)
    · intro p hp
      simp only [SyLo, SxLo, Finset.mem_filter, mem_disjointPairs] at hp ⊢
      exact ⟨(p.2, p.1), ⟨fun i ⟨a, b⟩ => hp.1 i ⟨b, a⟩, hp.2⟩, rfl⟩
  have hhi := (div_le_iff₀ (by positivity : (0 : ℚ) < 3 ^ h)).mp (claim2_1_upper_tail_fst h)
  have hlo := (div_le_iff₀ (by positivity : (0 : ℚ) < 3 ^ h)).mp (claim2_1_lower_tail_fst h)
  have hcardQ : ((badWeightPairs h).card : ℚ) ≤
      (SxHi.card : ℚ) + (SxLo.card : ℚ) + (SyHi.card : ℚ) + (SyLo.card : ℚ) := by
    exact_mod_cast hcard
  rw [hswapHi, hswapLo] at hcardQ
  linarith

/-- Small-`n` edge-case witnesses: `n = 2` (`h = 1`) has empty `GoodWeight 1` window, and
`1400 * (1 / 2)^(n / 600) < 1` at `n = 6600` (with exact threshold `1400^600 < 2^6271`
and `2^6270 < 1400^600` in real exponents). -/
theorem dy22_small_n_and_threshold_witnesses :
    (∀ ℓ : ℕ, ¬ GoodWeight 1 ℓ) ∧
    (1400 : ℚ) * (1 / 2 : ℚ) ^ (6600 / 600) < 1 ∧
    (1400 : ℚ) ^ 10 < (2 : ℚ) ^ 105 := by
  refine ⟨fun ℓ h => by unfold GoodWeight at h; omega, by norm_num, by norm_num⟩

/-! ## Section 4: Even `n = 4m + 4` Three-Fiber Reduction to `D_{n-2}` -/

/-- Append a final Boolean coordinate `b` to a length-`h` vector `x : Fin h -> Bool`. -/
def snocBool {h : ℕ} (x : Fin h → Bool) (b : Bool) : Fin (h + 1) → Bool :=
  Fin.snoc x b

/-- Drop the final Boolean coordinate of `x : Fin (h + 1) -> Bool`. -/
def initBool {h : ℕ} (x : Fin (h + 1) → Bool) : Fin h → Bool :=
  Fin.init x

/-- Restrict a hyperplane `H` on `Fin (2 * (h + 1))` by fixing the last coordinate pair
`(x_h, y_h) = (u, v)`. -/
def AffineHyperplane.restrictLast {R : Type*} [CommRing R] {h : ℕ}
    (H : AffineHyperplane R (2 * (h + 1))) (u v : Bool) : AffineHyperplane R (2 * h) where
  normal j :=
    if hj : j.1 < h then H.normal ⟨j.1, by omega⟩
    else H.normal ⟨(h + 1) + (j.1 - h), by omega⟩
  offset :=
    H.offset - (if u = true then H.leftNormal (Fin.last h) else 0)
             - (if v = true then H.rightNormal (Fin.last h) else 0)

/-- Evaluation identity for `H.restrictLast u v` on `joinPair x y`. -/
theorem AffineHyperplane.evalBool_restrictLast {R : Type*} [CommRing R] {h : ℕ}
    (H : AffineHyperplane R (2 * (h + 1))) (u v : Bool) (x y : Fin h → Bool) :
    (H.restrictLast u v).containsBool (joinPair x y) ↔
      H.containsBool (joinPair (snocBool x u) (snocBool y v)) := by
  unfold containsBool
  rw [(H.restrictLast u v).evalBool_joinPair, H.evalBool_joinPair]
  have hL : H.evalLeft (snocBool x u) =
      (H.restrictLast u v).evalLeft x + (if u = true then H.leftNormal (Fin.last h) else 0) := by
    unfold evalLeft leftNormal restrictLast snocBool
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [Fin.snoc_castSucc, i.2]
    · simp [Fin.snoc_last]
  have hR : H.evalRight (snocBool y v) =
      (H.restrictLast u v).evalRight y + (if v = true then H.rightNormal (Fin.last h) else 0) := by
    unfold evalRight rightNormal restrictLast snocBool
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hnot : ¬ (h + i.1 < h) := by omega
      have hsub : h + i.1 - h = i.1 := by omega
      simp only [Fin.snoc_castSucc, hnot, ↓reduceDIte, hsub]
      rfl
    · simp [Fin.snoc_last]
  rw [hL, hR]
  dsimp only [restrictLast]
  constructor
  · intro hEq
    have := congrArg (fun r => r + (if u = true then H.leftNormal (Fin.last h) else 0) +
      (if v = true then H.rightNormal (Fin.last h) else 0)) hEq
    ring_nf at this ⊢
    exact this
  · intro hEq
    have := congrArg (fun r => r - (if u = true then H.leftNormal (Fin.last h) else 0) -
      (if v = true then H.rightNormal (Fin.last h) else 0)) hEq
    ring_nf at this ⊢
    exact this

/-- If `H` is contained in `D_{2(h+1)}`, then each of the three disjoint fibers `(u, v) in
{(0,0), (0,1), (1,0)}` restricts to a hyperplane contained in `D_{2h}`. -/
theorem AffineHyperplane.restrictLast_containedIn {R : Type*} [CommRing R] {h : ℕ}
    {H : AffineHyperplane R (2 * (h + 1))} (hH : H.ContainedIn (disjointSet (h + 1)))
    {u v : Bool} :
    (H.restrictLast u v).ContainedIn (disjointSet h) := by
  intro z hz
  have hz_eq : z = joinPair (splitPair z).1 (splitPair z).2 :=
    ((splitJoinEquiv h).left_inv z).symm
  rw [hz_eq] at hz ⊢
  rw [H.evalBool_restrictLast] at hz
  have hmem := hH _ hz
  rw [joinPair_mem_disjointSet] at hmem ⊢
  intro i ⟨hx, hy⟩
  have hlast := hmem i.castSucc
  simp only [snocBool, Fin.snoc_castSucc] at hlast
  exact hlast ⟨hx, hy⟩

/-- Exact 3-fiber cardinality decomposition of `H.cubePoints` for `H subseteq D_{2(h+1)}`. -/
theorem AffineHyperplane.card_cubePoints_three_fibers {R : Type*} [CommRing R] [DecidableEq R]
    {h : ℕ} {H : AffineHyperplane R (2 * (h + 1))} (hH : H.ContainedIn (disjointSet (h + 1))) :
    H.cubePoints.card =
      (H.restrictLast false false).cubePoints.card +
      (H.restrictLast false true).cubePoints.card +
      (H.restrictLast true false).cubePoints.card := by
  let fiber : Bool → Bool → Finset (Fin (2 * (h + 1)) → Bool) := fun u v =>
    H.cubePoints.filter fun z => (splitPair z).1 (Fin.last h) = u ∧ (splitPair z).2 (Fin.last h) = v
  have hcard_fiber : ∀ u v : Bool, (fiber u v).card = (H.restrictLast u v).cubePoints.card := by
    intro u v
    refine Finset.card_bij
      (fun z _ => joinPair (initBool (splitPair z).1) (initBool (splitPair z).2)) ?_ ?_ ?_
    · intro z hz
      simp only [fiber, Finset.mem_filter, AffineHyperplane.mem_cubePoints] at hz
      rcases hz with ⟨hzH, hu, hv⟩
      rw [AffineHyperplane.mem_cubePoints, H.evalBool_restrictLast]
      have hsnoc1 : snocBool (initBool (splitPair z).1) u = (splitPair z).1 := by
        rw [← hu]; exact Fin.snoc_init_self (splitPair z).1
      have hsnoc2 : snocBool (initBool (splitPair z).2) v = (splitPair z).2 := by
        rw [← hv]; exact Fin.snoc_init_self (splitPair z).2
      rw [hsnoc1, hsnoc2]
      rwa [show joinPair (splitPair z).1 (splitPair z).2 = z from (splitJoinEquiv (h + 1)).left_inv z]
    · intro z₁ hz₁ z₂ hz₂ hEq
      simp only [fiber, Finset.mem_filter] at hz₁ hz₂
      have hp : (initBool (splitPair z₁).1, initBool (splitPair z₁).2) =
          (initBool (splitPair z₂).1, initBool (splitPair z₂).2) :=
        (splitJoinEquiv h).symm.injective hEq
      dsimp only [initBool] at hp
      rcases Prod.mk.inj hp with ⟨hp1, hp2⟩
      have h1 : (splitPair z₁).1 = (splitPair z₂).1 := by
        rw [← Fin.snoc_init_self (splitPair z₁).1, ← Fin.snoc_init_self (splitPair z₂).1,
          hz₁.2.1, hz₂.2.1, hp1]
      have h2 : (splitPair z₁).2 = (splitPair z₂).2 := by
        rw [← Fin.snoc_init_self (splitPair z₁).2, ← Fin.snoc_init_self (splitPair z₂).2,
          hz₁.2.2, hz₂.2.2, hp2]
      exact (splitJoinEquiv (h + 1)).injective (Prod.ext h1 h2)
    · intro z' hz'
      rw [AffineHyperplane.mem_cubePoints] at hz'
      have hz'_eq : z' = joinPair (splitPair z').1 (splitPair z').2 :=
        ((splitJoinEquiv h).left_inv z').symm
      let z := joinPair (snocBool (splitPair z').1 u) (snocBool (splitPair z').2 v)
      have hsp : splitPair z = (snocBool (splitPair z').1 u, snocBool (splitPair z').2 v) :=
        (splitJoinEquiv (h + 1)).apply_symm_apply
          (snocBool (splitPair z').1 u, snocBool (splitPair z').2 v)
      refine ⟨z, ?_, ?_⟩
      · simp only [fiber, Finset.mem_filter, AffineHyperplane.mem_cubePoints]
        refine ⟨?_, ?_, ?_⟩
        · rw [hz'_eq, H.evalBool_restrictLast] at hz'; exact hz'
        · simp [hsp, snocBool]
        · simp [hsp, snocBool]
      · rw [hsp]
        dsimp only [initBool, snocBool]
        rw [Fin.init_snoc, Fin.init_snoc]
        exact hz'_eq.symm
  have hunion : H.cubePoints = fiber false false ∪ fiber false true ∪ fiber true false := by
    ext z
    simp only [Finset.mem_union, fiber, Finset.mem_filter]
    constructor
    · intro hz
      have hD : z ∈ disjointSet (h + 1) := hH z ((AffineHyperplane.mem_cubePoints H).mp hz)
      rw [mem_disjointSet] at hD
      cases h1 : (splitPair z).1 (Fin.last h) <;> cases h2 : (splitPair z).2 (Fin.last h)
      · left; left; exact ⟨hz, rfl, rfl⟩
      · left; right; exact ⟨hz, rfl, rfl⟩
      · right; exact ⟨hz, rfl, rfl⟩
      · exact False.elim (hD (Fin.last h) ⟨h1, h2⟩)
    · rintro ((⟨hz, _⟩ | ⟨hz, _⟩) | ⟨hz, _⟩) <;> exact hz
  have hd1 : Disjoint (fiber false false) (fiber false true) := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    simp only [fiber, Finset.mem_filter] at h1 h2
    have := h1.2.2.symm.trans h2.2.2; exact Bool.false_ne_true this
  have hd2 : Disjoint (fiber false false ∪ fiber false true) (fiber true false) := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    simp only [Finset.mem_union, fiber, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨_, ha, _⟩ | ⟨_, ha, _⟩ <;> exact Bool.false_ne_true (ha.symm.trans h2.2.1)
  rw [hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    hcard_fiber, hcard_fiber, hcard_fiber]

/-- **Even `n = 4m + 4` Density-Preserving Reduction (`dy22_three_fiber_density_reduction`):**
Any density upper bound `|H' cap {0,1}^{2h}| * den <= num * 3^h` for hyperplanes in `D_{2h}`
transfers with identical constants to all hyperplanes in `D_{2(h+1)}`. -/
theorem dy22_three_fiber_density_reduction {R : Type*} [CommRing R] [DecidableEq R] {h den num : ℕ}
    (hstep : ∀ H' : AffineHyperplane R (2 * h),
      H'.ContainedIn (disjointSet h) → H'.cubePoints.card * den ≤ num * 3 ^ h)
    (H : AffineHyperplane R (2 * (h + 1))) (hH : H.ContainedIn (disjointSet (h + 1))) :
    H.cubePoints.card * den ≤ num * 3 ^ (h + 1) := by
  rw [H.card_cubePoints_three_fibers hH]
  have h00 := hstep (H.restrictLast false false) (H.restrictLast_containedIn hH)
  have h01 := hstep (H.restrictLast false true) (H.restrictLast_containedIn hH)
  have h10 := hstep (H.restrictLast true false) (H.restrictLast_containedIn hH)
  rw [pow_succ']
  linarith

/-! ## Section 5: Balanced `(m, m, 1)`-Partition Coupling and Claims 2.2, 2.3, 2.7 -/

/-- A balanced `(m, m, 1)`-partition `t = (zx, zy, {pivot})` of `Fin (2 * m + 1)`. -/
@[ext]
structure BalancedPart (m : ℕ) where
  -- Left block `z_x` of size `m`.
  zx : Finset (Fin (2 * m + 1))
  -- Right block `z_y` of size `m`.
  zy : Finset (Fin (2 * m + 1))
  -- Singleton pivot coordinate `i`.
  pivot : Fin (2 * m + 1)
  -- `|z_x| = m`.
  card_zx : zx.card = m
  -- `|z_y| = m`.
  card_zy : zy.card = m
  -- `z_x` and `z_y` are disjoint.
  disj : Disjoint zx zy
  -- `pivot notin z_x`.
  pivot_not_zx : pivot ∉ zx
  -- `pivot notin z_y`.
  pivot_not_zy : pivot ∉ zy

namespace BalancedPart

/-- Swap involution `(zx, zy, pivot) |-> (zy, zx, pivot)` on `BalancedPart m`. -/
def swap {m : ℕ} (t : BalancedPart m) : BalancedPart m where
  zx := t.zy
  zy := t.zx
  pivot := t.pivot
  card_zx := t.card_zy
  card_zy := t.card_zx
  disj := t.disj.symm
  pivot_not_zx := t.pivot_not_zy
  pivot_not_zy := t.pivot_not_zx

/-- `swap` is an involution. -/
@[simp] theorem swap_swap {m : ℕ} (t : BalancedPart m) : t.swap.swap = t := rfl

/-- `swap` as an equivalence `BalancedPart m ~= BalancedPart m`. -/
def swapEquiv (m : ℕ) : BalancedPart m ≃ BalancedPart m where
  toFun := swap
  invFun := swap
  left_inv := swap_swap
  right_inv := swap_swap

/-- Cardinality of the complement `zy^c` is `m + 1`. -/
theorem card_compl_zy {m : ℕ} (t : BalancedPart m) : t.zyᶜ.card = m + 1 := by
  rw [Finset.card_compl, Fintype.card_fin, t.card_zy]; omega

/-- `t.zx = t.zy^c.erase t.pivot`. -/
theorem zx_eq_compl_zy_erase {m : ℕ} (t : BalancedPart m) : t.zx = t.zyᶜ.erase t.pivot := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    rw [Finset.mem_erase, Finset.mem_compl]
    exact ⟨fun hEq => t.pivot_not_zx (hEq ▸ hx), Finset.disjoint_left.mp t.disj hx⟩
  · have hp : t.pivot ∈ t.zyᶜ := Finset.mem_compl.mpr t.pivot_not_zy
    rw [Finset.card_erase_of_mem hp, t.card_compl_zy, t.card_zx]
    omega

/-- `insert t.pivot t.zx = t.zy^c`. -/
theorem insert_pivot_zx_eq_compl_zy {m : ℕ} (t : BalancedPart m) :
    insert t.pivot t.zx = t.zyᶜ := by
  rw [t.zx_eq_compl_zy_erase, Finset.insert_erase (Finset.mem_compl.mpr t.pivot_not_zy)]

/-- `t.zx subseteq t.zy^c`. -/
theorem zx_subset_compl_zy {m : ℕ} (t : BalancedPart m) : t.zx ⊆ t.zyᶜ := by
  rw [t.zx_eq_compl_zy_erase]; exact Finset.erase_subset _ _

/-- Construct a `BalancedPart m` from an `m`-element set `zy` and a pivot `i notin zy`. -/
def mkOfZy {m : ℕ} (zy : Finset (Fin (2 * m + 1))) (hzy : zy.card = m)
    (i : Fin (2 * m + 1)) (hi : i ∉ zy) : BalancedPart m where
  zx := zyᶜ.erase i
  zy := zy
  pivot := i
  card_zx := by
    have hcomp : zyᶜ.card = m + 1 := by rw [Finset.card_compl, Fintype.card_fin, hzy]; omega
    rw [Finset.card_erase_of_mem (Finset.mem_compl.mpr hi), hcomp]; omega
  card_zy := hzy
  disj := by
    rw [Finset.disjoint_left]
    intro x hx
    exact Finset.mem_compl.mp (Finset.mem_of_mem_erase hx)
  pivot_not_zx := Finset.notMem_erase i _
  pivot_not_zy := hi

/-- Equivalence parameterizing `BalancedPart m` by `(zy, pivot in zy^c)`. -/
def partEquivZy (m : ℕ) :
    BalancedPart m ≃
      Σ zy : {s : Finset (Fin (2 * m + 1)) // s.card = m}, {i : Fin (2 * m + 1) // i ∉ zy.1} where
  toFun t := ⟨⟨t.zy, t.card_zy⟩, ⟨t.pivot, t.pivot_not_zy⟩⟩
  invFun p := mkOfZy p.1.1 p.1.2 p.2.1 p.2.2
  left_inv t := by
    ext x
    · simp [mkOfZy, t.zx_eq_compl_zy_erase]
    · rfl
    · rfl
  right_inv p := by
    rcases p with ⟨⟨zy, hzy⟩, ⟨i, hi⟩⟩
    rfl

noncomputable instance instDecidableEq (m : ℕ) : DecidableEq (BalancedPart m) := by
  classical infer_instance

noncomputable instance instFintype (m : ℕ) : Fintype (BalancedPart m) :=
  Fintype.ofEquiv _ (partEquivZy m).symm

/-- Exact cardinality `|BalancedPart m| = C(2m + 1, m) * (m + 1)`. -/
theorem card_balancedPart (m : ℕ) :
    Fintype.card (BalancedPart m) = Nat.choose (2 * m + 1) m * (m + 1) := by
  rw [Fintype.card_congr (partEquivZy m), Fintype.card_sigma]
  have hfiber : ∀ zy : {s : Finset (Fin (2 * m + 1)) // s.card = m},
      Fintype.card {i : Fin (2 * m + 1) // i ∉ zy.1} = m + 1 := fun zy => by
    have heq : Fintype.card {i : Fin (2 * m + 1) // i ∉ zy.1} = zy.1ᶜ.card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun x => ⟨x.1, Finset.mem_compl.mpr x.2⟩
          invFun := fun x => ⟨x.1, Finset.mem_compl.mp x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [heq, Finset.card_compl, Fintype.card_fin, zy.2]; omega
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  congr 1
  have hbase : Fintype.card {s : Finset (Fin (2 * m + 1)) // s.card = m} =
      ((Finset.univ : Finset (Fin (2 * m + 1))).powersetCard m).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun s => ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
        invFun := fun s => ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hbase, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- `BalancedPart m` has strictly positive cardinality. -/
theorem card_balancedPart_pos (m : ℕ) : 0 < Fintype.card (BalancedPart m) := by
  rw [card_balancedPart]
  exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.succ_pos m)

/-- Summation over `BalancedPart m` split into outer `zy` and inner `pivot in zy^c`. -/
theorem sum_balancedPart_zy {m : ℕ} {α : Type*} [AddCommMonoid α] (f : BalancedPart m → α) :
    (∑ t : BalancedPart m, f t) =
      ∑ zy : {s : Finset (Fin (2 * m + 1)) // s.card = m},
        ∑ i : {i : Fin (2 * m + 1) // i ∉ zy.1}, f (mkOfZy zy.1 zy.2 i.1 i.2) := by
  let g : (Σ zy : {s : Finset (Fin (2 * m + 1)) // s.card = m},
      {i : Fin (2 * m + 1) // i ∉ zy.1}) → α := fun p => f (mkOfZy p.1.1 p.1.2 p.2.1 p.2.2)
  rw [Fintype.sum_equiv (partEquivZy m) f g fun t => congrArg f ((partEquivZy m).left_inv t).symm]
  exact Fintype.sum_sigma g

end BalancedPart

/-- Pure-`Q` binomial absorption identity `(m + 1 - ell) * C(m + 1, ell) = (m + 1) * C(m, ell)`
for `ell <= m`. -/
theorem mul_choose_succ_eq {m ℓ : ℕ} (hℓ : ℓ ≤ m) :
    (m + 1 - ℓ) * Nat.choose (m + 1) ℓ = (m + 1) * Nat.choose m ℓ := by
  have h1 := Nat.add_one_mul_choose_eq m (m - ℓ)
  have hs1 : Nat.choose m (m - ℓ) = Nat.choose m ℓ := Nat.choose_symm hℓ
  have hs2 : Nat.choose (m + 1) (m - ℓ + 1) = Nat.choose (m + 1) ℓ := by
    rw [show m - ℓ + 1 = m + 1 - ℓ by omega]
    exact Nat.choose_symm (by omega)
  rw [hs1, hs2, show m - ℓ + 1 = m + 1 - ℓ by omega] at h1
  rw [Nat.mul_comm]
  exact h1.symm

/-- Pure-`Q` binomial identity `ell * C(m + 1, ell) = (m + 1) * C(m, ell - 1)` for `1 <= ell`. -/
theorem ell_mul_choose_succ_eq {m ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ℓ * Nat.choose (m + 1) ℓ = (m + 1) * Nat.choose m (ℓ - 1) := by
  have h1 := Nat.add_one_mul_choose_eq m (ℓ - 1)
  rw [show ℓ - 1 + 1 = ℓ by omega] at h1
  rw [Nat.mul_comm]
  exact h1.symm

/-- `GoodWeight (2 * m + 1) ell` implies `1 <= ell <= m` and `25 * ell < 17 * (m + 1)`
(hence `8 * (m + 1) < 25 * (m + 1 - ell)`). -/
theorem goodWeight_odd_bounds {m ℓ : ℕ} (hg : GoodWeight (2 * m + 1) ℓ) :
    1 ≤ ℓ ∧ ℓ ≤ m ∧ 25 * ℓ < 17 * (m + 1) ∧ 8 * (m + 1) < 25 * (m + 1 - ℓ) := by
  rcases hg with ⟨hlo, hhi⟩
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- `Pr[X in A | Z_y = zy]` as a function of `zy` alone. -/
def probXOfZy {m : ℕ} (A : Finset (Finset (Fin (2 * m + 1)))) (ℓ : ℕ)
    (zy : Finset (Fin (2 * m + 1))) : ℚ :=
  (((zyᶜ.powersetCard ℓ).filter (· ∈ A)).card : ℚ) / (Nat.choose (m + 1) ℓ : ℚ)

/-- `Pr[X in A | T = t]` (uniform `ell`-subset of `t.zx union {t.pivot} = t.zy^c`). -/
def probX {m : ℕ} (A : Finset (Finset (Fin (2 * m + 1)))) (ℓ : ℕ) (t : BalancedPart m) : ℚ :=
  probXOfZy A ℓ t.zy

/-- `Pr[X_0 in A | T = t]` (uniform `ell`-subset of `t.zx`). -/
def probX0 {m : ℕ} (A : Finset (Finset (Fin (2 * m + 1)))) (ℓ : ℕ) (t : BalancedPart m) : ℚ :=
  (((t.zx.powersetCard ℓ).filter (· ∈ A)).card : ℚ) / (Nat.choose m ℓ : ℚ)

/-- `Pr[X_1 in A | T = t]` (uniform `ell`-subset of `t.zy^c` containing `t.pivot`). -/
def probX1 {m : ℕ} (A : Finset (Finset (Fin (2 * m + 1)))) (ℓ : ℕ) (t : BalancedPart m) : ℚ :=
  (((t.zyᶜ.powersetCard ℓ).filter fun s => t.pivot ∈ s ∧ s ∈ A).card : ℚ) /
    (Nat.choose m (ℓ - 1) : ℚ)

/-- `Pr[Y in B | T = t] = probX B ell t.swap`. -/
def probY {m : ℕ} (B : Finset (Finset (Fin (2 * m + 1)))) (ℓ : ℕ) (t : BalancedPart m) : ℚ :=
  probX B ℓ t.swap

/-- `Pr[Y_0 in B | T = t] = probX0 B ell t.swap`. -/
def probY0 {m : ℕ} (B : Finset (Finset (Fin (2 * m + 1)))) (ℓ : ℕ) (t : BalancedPart m) : ℚ :=
  probX0 B ℓ t.swap

/-- `Pr[Y_1 in B | T = t] = probX1 B ell t.swap`. -/
def probY1 {m : ℕ} (B : Finset (Finset (Fin (2 * m + 1)))) (ℓ : ℕ) (t : BalancedPart m) : ℚ :=
  probX1 B ℓ t.swap

/-- Nonnegativity of `probX`, `probX0`, `probX1`, `probY`, `probY0`, `probY1`. -/
theorem probs_nonneg {m : ℕ} (A : Finset (Finset (Fin (2 * m + 1)))) (ℓ : ℕ) (t : BalancedPart m) :
    0 ≤ probX A ℓ t ∧ 0 ≤ probX0 A ℓ t ∧ 0 ≤ probX1 A ℓ t ∧
    0 ≤ probY A ℓ t ∧ 0 ≤ probY0 A ℓ t ∧ 0 ≤ probY1 A ℓ t := by
  refine ⟨by unfold probX probXOfZy; positivity, by unfold probX0; positivity,
    by unfold probX1; positivity, by unfold probY probX probXOfZy; positivity,
    by unfold probY0 probX0; positivity, by unfold probY1 probX1; positivity⟩

/-- **Claim 2.2 (`dy22_claim2_2_dependence`):** `probX` and `probY0` depend only on `t.zy`;
`probY` and `probX0` depend only on `t.zx`. -/
theorem dy22_claim2_2_dependence {m : ℕ} (A B : Finset (Finset (Fin (2 * m + 1)))) (ℓx ℓy : ℕ)
    (t₁ t₂ : BalancedPart m) :
    (t₁.zy = t₂.zy → probX A ℓx t₁ = probX A ℓx t₂ ∧ probY0 B ℓy t₁ = probY0 B ℓy t₂) ∧
    (t₁.zx = t₂.zx → probY B ℓy t₁ = probY B ℓy t₂ ∧ probX0 A ℓx t₁ = probX0 A ℓx t₂) := by
  refine ⟨fun hzy => ⟨?_, ?_⟩, fun hzx => ⟨?_, ?_⟩⟩
  · simp [probX, hzy]
  · simp [probY0, probX0, BalancedPart.swap, hzy]
  · simp [probY, probX, BalancedPart.swap, hzx]
  · simp [probX0, hzx]

/-- **Claim 2.3 (`dy22_claim2_3_ratio`):** For `GoodWeight (2 * m + 1) ell`,
`probX0 A ell t <= (25 / 8) * probX A ell t` and `probY0 B ell t <= (25 / 8) * probY B ell t`. -/
theorem dy22_claim2_3_ratio {m ℓ : ℕ} (hg : GoodWeight (2 * m + 1) ℓ)
    (A : Finset (Finset (Fin (2 * m + 1)))) (t : BalancedPart m) :
    probX0 A ℓ t ≤ (25 / 8 : ℚ) * probX A ℓ t ∧
    probY0 A ℓ t ≤ (25 / 8 : ℚ) * probY A ℓ t := by
  have hsingle : ∀ u : BalancedPart m, probX0 A ℓ u ≤ (25 / 8 : ℚ) * probX A ℓ u := fun u => by
    rcases goodWeight_odd_bounds hg with ⟨_, hℓm, _, h8⟩
    unfold probX0 probX probXOfZy
    have hsub : (u.zx.powersetCard ℓ).filter (· ∈ A) ⊆ (u.zyᶜ.powersetCard ℓ).filter (· ∈ A) :=
      Finset.filter_subset_filter _ (Finset.powersetCard_mono u.zx_subset_compl_zy)
    have hnum : (((u.zx.powersetCard ℓ).filter (· ∈ A)).card : ℚ) ≤
        (((u.zyᶜ.powersetCard ℓ).filter (· ∈ A)).card : ℚ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hcm_pos : (0 : ℚ) < (Nat.choose m ℓ : ℚ) := by exact_mod_cast Nat.choose_pos hℓm
    have hcm1_pos : (0 : ℚ) < (Nat.choose (m + 1) ℓ : ℚ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hratio : (Nat.choose (m + 1) ℓ : ℚ) / (Nat.choose m ℓ : ℚ) ≤ 25 / 8 := by
      have habs : ((m + 1 - ℓ : ℕ) : ℚ) * (Nat.choose (m + 1) ℓ : ℚ) =
          ((m + 1 : ℕ) : ℚ) * (Nat.choose m ℓ : ℚ) := by exact_mod_cast mul_choose_succ_eq hℓm
      have hsub_pos : (0 : ℚ) < ((m + 1 - ℓ : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < m + 1 - ℓ)
      have h8Q : 8 * ((m + 1 : ℕ) : ℚ) ≤ 25 * ((m + 1 - ℓ : ℕ) : ℚ) := by exact_mod_cast h8.le
      rw [div_le_iff₀ hcm_pos]
      nlinarith only [habs, hsub_pos, h8Q]
    calc (((u.zx.powersetCard ℓ).filter (· ∈ A)).card : ℚ) / (Nat.choose m ℓ : ℚ)
        ≤ (((u.zyᶜ.powersetCard ℓ).filter (· ∈ A)).card : ℚ) / (Nat.choose m ℓ : ℚ) :=
          div_le_div_of_nonneg_right hnum hcm_pos.le
      _ = (((u.zyᶜ.powersetCard ℓ).filter (· ∈ A)).card : ℚ) / (Nat.choose (m + 1) ℓ : ℚ) *
            ((Nat.choose (m + 1) ℓ : ℚ) / (Nat.choose m ℓ : ℚ)) := by
          field_simp [ne_of_gt hcm_pos, ne_of_gt hcm1_pos]
      _ ≤ (((u.zyᶜ.powersetCard ℓ).filter (· ∈ A)).card : ℚ) / (Nat.choose (m + 1) ℓ : ℚ) * (25 / 8) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (25 / 8 : ℚ) * ((((u.zyᶜ.powersetCard ℓ).filter (· ∈ A)).card : ℚ) / (Nat.choose (m + 1) ℓ : ℚ)) := by
          ring
  exact ⟨hsingle t, hsingle t.swap⟩

/-- **Pivot-Ratio Identity for Claim 2.5:**
`|{s in zy^c.powersetCard ell | pivot in s and s in A}| / C(m + 1, ell) = probX1 * (ell / (m + 1))`. -/
theorem pivot_count_div_eq_probX1_mul_ratio {m ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓm : ℓ ≤ m)
    (A : Finset (Finset (Fin (2 * m + 1)))) (t : BalancedPart m) :
    ((((t.zyᶜ.powersetCard ℓ).filter fun s => t.pivot ∈ s ∧ s ∈ A).card : ℚ) /
        (Nat.choose (m + 1) ℓ : ℚ)) =
      probX1 A ℓ t * ((ℓ : ℚ) / ((m + 1 : ℕ) : ℚ)) := by
  unfold probX1
  have habs : (ℓ : ℚ) * (Nat.choose (m + 1) ℓ : ℚ) =
      ((m + 1 : ℕ) : ℚ) * (Nat.choose m (ℓ - 1) : ℚ) := by
    exact_mod_cast ell_mul_choose_succ_eq hℓ1
  have hc1 : (Nat.choose (m + 1) ℓ : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hc0 : (Nat.choose m (ℓ - 1) : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp [hc1, hc0, hm1]
  rw [mul_assoc, mul_comm (Nat.choose m (ℓ - 1) : ℚ) ((m + 1 : ℕ) : ℚ), ← habs]; ring

/-- **Conditional Coupling Identity (`X | Z_y = z_y` equals `X_0 | Z_y = z_y`):**
Averaging `probX0 A ell t` over `t.pivot in zy^c` equals `probXOfZy A ell zy`. -/
theorem avg_probX0_given_zy {m ℓ : ℕ} (hℓm : ℓ ≤ m) (A : Finset (Finset (Fin (2 * m + 1))))
    (zy : Finset (Fin (2 * m + 1))) (hzy : zy.card = m) :
    (∑ i : {i : Fin (2 * m + 1) // i ∉ zy}, probX0 A ℓ (BalancedPart.mkOfZy zy hzy i.1 i.2)) /
        ((m + 1 : ℕ) : ℚ) =
      probXOfZy A ℓ zy := by
  let S := (zyᶜ.powersetCard ℓ).filter (· ∈ A)
  have hcomp_card : zyᶜ.card = m + 1 := by rw [Finset.card_compl, Fintype.card_fin, hzy]; omega
  have hdc : (∑ i : {i : Fin (2 * m + 1) // i ∉ zy},
        (((zyᶜ.erase i.1).powersetCard ℓ).filter (· ∈ A)).card) =
      (m + 1 - ℓ) * S.card := by
    have hstep1 : ∀ i : {i : Fin (2 * m + 1) // i ∉ zy},
        (((zyᶜ.erase i.1).powersetCard ℓ).filter (· ∈ A)).card =
          ∑ s ∈ S, if i.1 ∉ s then 1 else 0 := fun i => by
      rw [← Finset.card_filter]
      congr 1
      ext s
      simp only [S, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase]
      tauto
    simp_rw [hstep1]
    rw [Finset.sum_comm]
    have hstep2 : ∀ s ∈ S, (∑ i : {i : Fin (2 * m + 1) // i ∉ zy}, if i.1 ∉ s then 1 else 0) =
        m + 1 - ℓ := fun s hs => by
      simp only [S, Finset.mem_filter, Finset.mem_powersetCard] at hs
      rcases hs with ⟨⟨hs_sub, hs_card⟩, _⟩
      rw [← Finset.card_filter]
      have hbij : (Finset.univ.filter fun i : {i : Fin (2 * m + 1) // i ∉ zy} => i.1 ∉ s).card =
          (zyᶜ \ s).card := by
        refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_sdiff, Finset.mem_compl]
          exact ⟨i.2, (Finset.mem_filter.mp hi).2⟩
        · intro i₁ _ i₂ _ hEq; exact Subtype.ext hEq
        · intro x hx
          rw [Finset.mem_sdiff, Finset.mem_compl] at hx
          exact ⟨⟨x, hx.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩, rfl⟩
      rw [hbij, Finset.card_sdiff_of_subset hs_sub, hcomp_card, hs_card]
    rw [Finset.sum_congr rfl hstep2, Finset.sum_const, smul_eq_mul, mul_comm]
  unfold probX0 probXOfZy BalancedPart.mkOfZy
  dsimp only
  rw [← Finset.sum_div, div_div, ← Nat.cast_sum, hdc, Nat.cast_mul]
  have habs : ((m + 1 - ℓ : ℕ) : ℚ) * (Nat.choose (m + 1) ℓ : ℚ) =
      ((m + 1 : ℕ) : ℚ) * (Nat.choose m ℓ : ℚ) := by exact_mod_cast mul_choose_succ_eq hℓm
  have hc0 : (Nat.choose m ℓ : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hℓm).ne'
  have hc1 : (Nat.choose (m + 1) ℓ : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp [hc0, hc1, hm1]
  have hrew : ((m + 1 - ℓ : ℕ) : ℚ) * (S.card : ℚ) * (Nat.choose (m + 1) ℓ : ℚ) =
      (S.card : ℚ) * (((m + 1 - ℓ : ℕ) : ℚ) * (Nat.choose (m + 1) ℓ : ℚ)) := by ring
  rw [hrew, habs]; dsimp only [S]; ring

/-- Weight-slice disjoint pairs `D_{ell_x, ell_y}` in subset coordinates `Finset (Fin h)^2`. -/
def slicePairs (h ℓx ℓy : ℕ) : Finset (Finset (Fin h) × Finset (Fin h)) :=
  (Finset.univ.powersetCard ℓx ×ˢ Finset.univ.powersetCard ℓy).filter fun p => Disjoint p.1 p.2

/-- Membership characterization for `slicePairs h ell_x ell_y`. -/
@[simp] theorem mem_slicePairs {h ℓx ℓy : ℕ} {p : Finset (Fin h) × Finset (Fin h)} :
    p ∈ slicePairs h ℓx ℓy ↔ p.1.card = ℓx ∧ p.2.card = ℓy ∧ Disjoint p.1 p.2 := by
  simp [slicePairs, Finset.mem_powersetCard, and_assoc]

/-- For every fixed `(x, y) in slicePairs (2m+1) ell_x ell_y`, the number of balanced partitions
`t : BalancedPart m` with `x subseteq t.zx` and `y subseteq t.zy` is independent of `(x, y)`
and equals `C(2m + 1 - ell_x - ell_y, m - ell_x) * (m + 1 - ell_y)`. -/
theorem card_parts_containing_pair {m ℓx ℓy : ℕ} (hℓx : ℓx ≤ m) (hℓy : ℓy ≤ m)
    {x y : Finset (Fin (2 * m + 1))} (hx : x.card = ℓx) (hy : y.card = ℓy) (hxy : Disjoint x y) :
    (Finset.univ.filter fun t : BalancedPart m => x ⊆ t.zx ∧ y ⊆ t.zy).card =
      Nat.choose (2 * m + 1 - ℓx - ℓy) (m - ℓx) * (m + 1 - ℓy) := by
  let R : Finset (Fin (2 * m + 1)) := (x ∪ y)ᶜ
  have hR_card : R.card = 2 * m + 1 - ℓx - ℓy := by
    rw [Finset.card_compl, Finset.card_union_of_disjoint hxy, Fintype.card_fin, hx, hy]; omega
  let Tset := Finset.univ.filter fun t : BalancedPart m => x ⊆ t.zx ∧ y ⊆ t.zy
  let Pset := (R.powersetCard (m - ℓx)).sigma fun A => R \ A
  have hbij : Tset.card = Pset.card := by
    refine Finset.card_bij (fun t _ => ⟨t.zx \ x, t.pivot⟩) ?_ ?_ ?_
    · intro t ht
      rcases (Finset.mem_filter.mp ht).2 with ⟨hxt, hyt⟩
      rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · intro a ha
        rw [Finset.mem_sdiff] at ha
        rw [Finset.mem_compl, Finset.mem_union]
        rintro (hax | hay)
        · exact ha.2 hax
        · exact Finset.disjoint_left.mp t.disj ha.1 (hyt hay)
      · rw [Finset.card_sdiff_of_subset hxt, t.card_zx, hx]
      · rw [Finset.mem_compl, Finset.mem_union]
        rintro (hpx | hpy)
        · exact t.pivot_not_zx (hxt hpx)
        · exact t.pivot_not_zy (hyt hpy)
      · intro hp; exact t.pivot_not_zx (Finset.mem_sdiff.mp hp).1
    · intro t₁ ht₁ t₂ ht₂ hEq
      rcases (Finset.mem_filter.mp ht₁).2 with ⟨hx1, _⟩
      rcases (Finset.mem_filter.mp ht₂).2 with ⟨hx2, _⟩
      have hA : t₁.zx \ x = t₂.zx \ x := congrArg Sigma.fst hEq
      have hp : t₁.pivot = t₂.pivot := by simpa using congrArg Sigma.snd hEq
      have hzx : t₁.zx = t₂.zx := by
        rw [← Finset.union_sdiff_of_subset hx1, ← Finset.union_sdiff_of_subset hx2, hA]
      have hzy : t₁.zy = t₂.zy := by
        have h1 := t₁.swap.zx_eq_compl_zy_erase
        have h2 := t₂.swap.zx_eq_compl_zy_erase
        dsimp only [BalancedPart.swap] at h1 h2
        rw [h1, h2, hzx, hp]
      exact BalancedPart.ext hzx hzy hp
    · intro p hp
      rcases p with ⟨A, i⟩
      rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hp
      rcases hp with ⟨⟨hAR, hAcard⟩, hiR, hiA⟩
      have hdisj_xA : Disjoint x A := by
        rw [Finset.disjoint_left]
        intro a hax haA
        have := hAR haA
        simp only [R, Finset.mem_compl, Finset.mem_union] at this
        exact this (Or.inl hax)
      have hdisj_yA : Disjoint y A := by
        rw [Finset.disjoint_left]
        intro a hay haA
        have := hAR haA
        simp only [R, Finset.mem_compl, Finset.mem_union] at this
        exact this (Or.inr hay)
      have hix : i ∉ x := fun h => (Finset.mem_compl.mp hiR) (Finset.mem_union_left y h)
      have hiy : i ∉ y := fun h => (Finset.mem_compl.mp hiR) (Finset.mem_union_right x h)
      let zx' := x ∪ A
      let zy' := zx'ᶜ.erase i
      have hzx_card : zx'.card = m := by
        rw [Finset.card_union_of_disjoint hdisj_xA, hx, hAcard]; omega
      have hizx : i ∉ zx' := by simp [zx', hix, hiA]
      let t : BalancedPart m := (BalancedPart.mkOfZy zx' hzx_card i hizx).swap
      refine ⟨t, ?_, ?_⟩
      · simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨Finset.subset_union_left, ?_⟩
        intro a hay
        dsimp only [t, BalancedPart.swap, BalancedPart.mkOfZy]
        rw [Finset.mem_erase, Finset.mem_compl]
        refine ⟨fun hEq => hiy (hEq ▸ hay), ?_⟩
        simp only [zx', Finset.mem_union, not_or]
        exact ⟨Finset.disjoint_right.mp hxy hay, Finset.disjoint_left.mp hdisj_yA hay⟩
      · refine Sigma.ext ?_ (heq_of_eq rfl)
        dsimp only [t, BalancedPart.swap, BalancedPart.mkOfZy, zx']
        ext a; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hax | haA, hnax⟩
          · exact False.elim (hnax hax)
          · exact haA
        · intro haA; exact ⟨Or.inr haA, Finset.disjoint_right.mp hdisj_xA haA⟩
  rw [hbij, Finset.card_sigma]
  have hinner : ∀ A ∈ R.powersetCard (m - ℓx), (R \ A).card = m + 1 - ℓy := fun A hA => by
    rcases Finset.mem_powersetCard.mp hA with ⟨hAR, hAc⟩
    rw [Finset.card_sdiff_of_subset hAR, hR_card, hAc]; omega
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard, hR_card, smul_eq_mul]

/-- **Joint `(X_0, Y_0)` Marginal Identity (Section 2.2):**
Averaging `probX0 A ell_x t * probY0 B ell_y t` over all balanced partitions `t : BalancedPart m`
equals the uniform slice probability `mu_{ell_x, ell_y}(A x B)`. -/
theorem avg_probX0_mul_probY0_eq_sliceDensity {m ℓx ℓy : ℕ} (hℓx : ℓx ≤ m) (hℓy : ℓy ≤ m)
    (A B : Finset (Finset (Fin (2 * m + 1)))) :
    (∑ t : BalancedPart m, probX0 A ℓx t * probY0 B ℓy t) / (Fintype.card (BalancedPart m) : ℚ) =
      (((slicePairs (2 * m + 1) ℓx ℓy).filter fun p => p.1 ∈ A ∧ p.2 ∈ B).card : ℚ) /
        ((slicePairs (2 * m + 1) ℓx ℓy).card : ℚ) := by
  let S := slicePairs (2 * m + 1) ℓx ℓy
  let N := Nat.choose (2 * m + 1 - ℓx - ℓy) (m - ℓx) * (m + 1 - ℓy)
  have hcount : ∀ P : Finset (Fin (2 * m + 1)) × Finset (Fin (2 * m + 1)) → Prop,
      [DecidablePred P] →
      (∑ t : BalancedPart m,
        (((t.zx.powersetCard ℓx ×ˢ t.zy.powersetCard ℓy).filter P).card : ℕ)) =
      N * (S.filter P).card := by
    intro P _
    have hstep1 : ∀ t : BalancedPart m,
        ((t.zx.powersetCard ℓx ×ˢ t.zy.powersetCard ℓy).filter P).card =
          ∑ p ∈ S.filter P, if p.1 ⊆ t.zx ∧ p.2 ⊆ t.zy then 1 else 0 := fun t => by
      rw [← Finset.card_filter]
      congr 1
      ext p
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard, mem_slicePairs]
      constructor
      · rintro ⟨⟨⟨h1, hc1⟩, ⟨h2, hc2⟩⟩, hP⟩
        exact ⟨⟨⟨hc1, hc2, t.disj.mono h1 h2⟩, hP⟩, h1, h2⟩
      · rintro ⟨⟨⟨hc1, hc2, _⟩, hP⟩, h1, h2⟩
        exact ⟨⟨⟨h1, hc1⟩, ⟨h2, hc2⟩⟩, hP⟩
    simp_rw [hstep1]
    rw [Finset.sum_comm]
    have hstep2 : ∀ p ∈ S.filter P,
        (∑ t : BalancedPart m, if p.1 ⊆ t.zx ∧ p.2 ⊆ t.zy then 1 else 0) = N := fun p hp => by
      have hpS := mem_slicePairs.mp (Finset.mem_filter.mp hp).1
      rw [← Finset.card_filter]
      exact card_parts_containing_pair hℓx hℓy hpS.1 hpS.2.1 hpS.2.2
    rw [Finset.sum_congr rfl hstep2, Finset.sum_const, smul_eq_mul, mul_comm]
  have htot := hcount (fun _ => True)
  have htot' : Fintype.card (BalancedPart m) * (Nat.choose m ℓx * Nat.choose m ℓy) = N * S.card := by
    have hlhs : (∑ t : BalancedPart m,
        ((t.zx.powersetCard ℓx ×ˢ t.zy.powersetCard ℓy).filter fun _ => True).card) =
        Fintype.card (BalancedPart m) * (Nat.choose m ℓx * Nat.choose m ℓy) := by
      have hterm : ∀ t : BalancedPart m,
          ((t.zx.powersetCard ℓx ×ˢ t.zy.powersetCard ℓy).filter fun _ => True).card =
            Nat.choose m ℓx * Nat.choose m ℓy := fun t => by
        simp [Finset.card_product, Finset.card_powersetCard, t.card_zx, t.card_zy]
      rw [Finset.sum_congr rfl fun t _ => hterm t]
      simp
    have hrhs : (S.filter fun _ => True).card = S.card := by simp
    rw [hlhs, hrhs] at htot
    exact htot
  have hAB := hcount (fun p => p.1 ∈ A ∧ p.2 ∈ B)
  have hnum : (∑ t : BalancedPart m,
      ((t.zx.powersetCard ℓx).filter (· ∈ A)).card * ((t.zy.powersetCard ℓy).filter (· ∈ B)).card) =
      N * (S.filter fun p => p.1 ∈ A ∧ p.2 ∈ B).card := by
    have hprod : ∀ t : BalancedPart m,
        ((t.zx.powersetCard ℓx).filter (· ∈ A)).card * ((t.zy.powersetCard ℓy).filter (· ∈ B)).card =
          ((t.zx.powersetCard ℓx ×ˢ t.zy.powersetCard ℓy).filter fun p => p.1 ∈ A ∧ p.2 ∈ B).card := by
      intro t
      rw [← Finset.card_product]
      congr 1; ext p; simp; tauto
    simp_rw [hprod]
    exact hAB
  have hN_pos : (0 : ℚ) < (N : ℚ) := by
    exact_mod_cast Nat.mul_pos (Nat.choose_pos (by omega)) (by omega : 0 < m + 1 - ℓy)
  have hP_pos : (0 : ℚ) < (Fintype.card (BalancedPart m) : ℚ) := by
    exact_mod_cast BalancedPart.card_balancedPart_pos m
  have hcx_pos : (0 : ℚ) < (Nat.choose m ℓx : ℚ) := by exact_mod_cast Nat.choose_pos hℓx
  have hcy_pos : (0 : ℚ) < (Nat.choose m ℓy : ℚ) := by exact_mod_cast Nat.choose_pos hℓy
  have hS_pos : (0 : ℚ) < (S.card : ℚ) := by
    have htotQ : (Fintype.card (BalancedPart m) : ℚ) * ((Nat.choose m ℓx : ℚ) * (Nat.choose m ℓy : ℚ)) =
        (N : ℚ) * (S.card : ℚ) := by exact_mod_cast htot'
    nlinarith [mul_pos hP_pos (mul_pos hcx_pos hcy_pos)]
  have hsum_eq : (∑ t : BalancedPart m, probX0 A ℓx t * probY0 B ℓy t) =
      ((N : ℚ) * ((S.filter fun p => p.1 ∈ A ∧ p.2 ∈ B).card : ℚ)) /
        ((Nat.choose m ℓx : ℚ) * (Nat.choose m ℓy : ℚ)) := by
    unfold probY0 probX0 BalancedPart.swap
    dsimp only
    simp_rw [div_mul_div_comm, ← Finset.sum_div, ← Nat.cast_mul, ← Nat.cast_sum, hnum]
  rw [hsum_eq, div_div]
  have htotQ : (Fintype.card (BalancedPart m) : ℚ) * ((Nat.choose m ℓx : ℚ) * (Nat.choose m ℓy : ℚ)) =
      (N : ℚ) * (S.card : ℚ) := by exact_mod_cast htot'
  change ((N : ℚ) * ((S.filter fun p => p.1 ∈ A ∧ p.2 ∈ B).card : ℚ)) /
      (((Nat.choose m ℓx : ℚ) * (Nat.choose m ℓy : ℚ)) * (Fintype.card (BalancedPart m) : ℚ)) =
      ((S.filter fun p => p.1 ∈ A ∧ p.2 ∈ B).card : ℚ) / (S.card : ℚ)
  rw [mul_comm ((Nat.choose m ℓx : ℚ) * (Nat.choose m ℓy : ℚ)), htotQ]
  field_simp [ne_of_gt hN_pos, ne_of_gt hS_pos]

/-- **Claim 2.7 (`dy22_claim2_7_pointwise_and_avg`):** For any `DisjointRectFamily (2m+1) iota`,
the sums `sum_{k in K} probX0 (A k) ell_x t <= 1` and `sum_{k in K} probY0 (B k) ell_y t <= 1`
hold pointwise for every partition `t`, and hence also in expectation over `T`. -/
theorem dy22_claim2_7_pointwise_and_avg {m ℓx ℓy : ℕ} {ι : Type*} [DecidableEq ι]
    (hℓx : ℓx ≤ m) (hℓy : ℓy ≤ m) (F : DisjointRectFamily (2 * m + 1) ι) :
    (∀ t : BalancedPart m, ∑ k ∈ F.K, probX0 (F.A k) ℓx t ≤ 1) ∧
    (∀ t : BalancedPart m, ∑ k ∈ F.K, probY0 (F.B k) ℓy t ≤ 1) ∧
    ((∑ k ∈ F.K, (∑ t : BalancedPart m, probX0 (F.A k) ℓx t) / (Fintype.card (BalancedPart m) : ℚ)) ≤ 1) ∧
    ((∑ k ∈ F.K, (∑ t : BalancedPart m, probY0 (F.B k) ℓy t) / (Fintype.card (BalancedPart m) : ℚ)) ≤ 1) := by
  have hpt : ∀ (C : ι → Finset (Finset (Fin (2 * m + 1))))
      (hdisj : Set.Pairwise (F.K : Set ι) fun k₁ k₂ => Disjoint (C k₁) (C k₂))
      (ℓ : ℕ) (hℓ : ℓ ≤ m) (u : BalancedPart m),
      ∑ k ∈ F.K, probX0 (C k) ℓ u ≤ 1 := by
    intro C hdisj ℓ hℓ u
    unfold probX0
    rw [← Finset.sum_div, div_le_one (by exact_mod_cast Nat.choose_pos hℓ)]
    rw [← Nat.cast_sum]
    have hdisj' : Set.Pairwise (F.K : Set ι) fun k₁ k₂ =>
        Disjoint ((u.zx.powersetCard ℓ).filter (· ∈ C k₁)) ((u.zx.powersetCard ℓ).filter (· ∈ C k₂)) := by
      intro k₁ hk₁ k₂ hk₂ hne
      exact (hdisj hk₁ hk₂ hne).mono (fun s hs => (Finset.mem_filter.mp hs).2)
        (fun s hs => (Finset.mem_filter.mp hs).2)
    have hcard : (∑ k ∈ F.K, ((u.zx.powersetCard ℓ).filter (· ∈ C k)).card) ≤ Nat.choose m ℓ := by
      rw [← Finset.card_biUnion hdisj']
      have hsub : F.K.biUnion (fun k => (u.zx.powersetCard ℓ).filter (· ∈ C k)) ⊆ u.zx.powersetCard ℓ :=
        Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_powersetCard, u.card_zx])
    exact_mod_cast hcard
  have hxpt : ∀ t : BalancedPart m, ∑ k ∈ F.K, probX0 (F.A k) ℓx t ≤ 1 :=
    hpt F.A F.disjA ℓx hℓx
  have hypt : ∀ t : BalancedPart m, ∑ k ∈ F.K, probY0 (F.B k) ℓy t ≤ 1 := fun t =>
    hpt F.B F.disjB ℓy hℓy t.swap
  have hP_pos : (0 : ℚ) < (Fintype.card (BalancedPart m) : ℚ) := by
    exact_mod_cast BalancedPart.card_balancedPart_pos m
  have hxavg : (∑ k ∈ F.K, (∑ t : BalancedPart m, probX0 (F.A k) ℓx t) / (Fintype.card (BalancedPart m) : ℚ)) ≤ 1 := by
    rw [← Finset.sum_div, Finset.sum_comm, div_le_one hP_pos]
    calc (∑ t : BalancedPart m, ∑ k ∈ F.K, probX0 (F.A k) ℓx t)
        ≤ ∑ _t : BalancedPart m, (1 : ℚ) := Finset.sum_le_sum fun t _ => hxpt t
      _ = (Fintype.card (BalancedPart m) : ℚ) := by simp
  have hyavg : (∑ k ∈ F.K, (∑ t : BalancedPart m, probY0 (F.B k) ℓy t) / (Fintype.card (BalancedPart m) : ℚ)) ≤ 1 := by
    rw [← Finset.sum_div, Finset.sum_comm, div_le_one hP_pos]
    calc (∑ t : BalancedPart m, ∑ k ∈ F.K, probY0 (F.B k) ℓy t)
        ≤ ∑ _t : BalancedPart m, (1 : ℚ) := Finset.sum_le_sum fun t _ => hypt t
      _ = (Fintype.card (BalancedPart m) : ℚ) := by simp
  exact ⟨hxpt, hypt, hxavg, hyavg⟩

/-- **Pivot-Collision Vanishing (`Pr[(X_1, Y_1) in A_k x B_k | T = t] = 0`):**
Because `X_1` and `Y_1` both contain `t.pivot` while `A_k x B_k` is 1-monochromatic in `D_{2h}`,
their product probability vanishes identically for every `k in K` and every `t`. -/
theorem probX1_mul_probY1_eq_zero {m ℓx ℓy : ℕ} {ι : Type*}
    (F : DisjointRectFamily (2 * m + 1) ι) {k : ι} (hk : k ∈ F.K) (t : BalancedPart m) :
    probX1 (F.A k) ℓx t * probY1 (F.B k) ℓy t = 0 := by
  by_contra hne
  have h1 : probX1 (F.A k) ℓx t ≠ 0 := left_ne_zero_of_mul hne
  have h2 : probY1 (F.B k) ℓy t ≠ 0 := right_ne_zero_of_mul hne
  have hneX : ((t.zyᶜ.powersetCard ℓx).filter fun s => t.pivot ∈ s ∧ s ∈ F.A k).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact h1 (by simp [probX1, hemp])
  have hneY : ((t.zxᶜ.powersetCard ℓy).filter fun s => t.pivot ∈ s ∧ s ∈ F.B k).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact h2 (by unfold probY1 probX1 BalancedPart.swap; dsimp only; rw [hemp]; simp)
  rcases hneX with ⟨x, hx⟩
  rcases hneY with ⟨y, hy⟩
  have hxp : t.pivot ∈ x ∧ x ∈ F.A k := (Finset.mem_filter.mp hx).2
  have hyp : t.pivot ∈ y ∧ y ∈ F.B k := (Finset.mem_filter.mp hy).2
  exact Finset.disjoint_left.mp (F.mono k hk x hxp.2 y hyp.2) hxp.1 hyp.1

end PNP.DY22ExactHyperplaneCoverCore
