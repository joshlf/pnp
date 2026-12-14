/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.DY22ExactHyperplaneCoverCore
import PNP.BHMS18AlonFurediAndLittlewoodOffordCore

/-!
# Exact Hyperplane Covers Missing Up To Four Points of the Hypercube (AGG21, Sections 1–2)

This module formalizes Sections 1–2 (and the subcube remark of Section 4) of James Aaronson,
Carla Groenland, Andrzej Grzesik, Tom Johnston, and Bartłomiej Kielak, *"Exact hyperplane covers
for subsets of the hypercube"*, *Discrete Mathematics* 344(9):112490, 2021
(`https://doi.org/10.1016/j.disc.2021.112490`), `arXiv:2010.00315v4`
(`https://arxiv.org/abs/2010.00315`, `https://doi.org/10.48550/arXiv.2010.00315`).

An *exact cover* of `B ⊆ {0, 1}^n` is a set of hyperplanes of `ℝ^n` whose union meets the cube
exactly in `B`; `ec(B)` is the least size of an exact cover.  Hyperplanes are
`AffineHyperplane ℝ n` from `PNP.DY22ExactHyperplaneCoverCore`, and a hyperplane is required to
have a nonzero normal vector (`IsProperCover`).

## Main Components

1. **Exact cover numbers (Section 1):** `IsProperCover`, `ExactCoverable`, `ec`, `ecK` (`ec(n, k)`),
   `ecN` (`ec(n)`), the pruning lemma `exactCoverable_of_exactCover` (zero-normal members of a
   cover of `B ≠ {0, 1}^n` are empty and can be dropped), `ec_univ` (`ec({0, 1}^n) = 2`), and
   `ec_compl_singleton` (`ec({0, 1}^n \ {s}) = n`, Alon–Füredi).
2. **Theorem 4 (Alon–Füredi, Corollary 1 of their paper):** `alonFuredi_uncovered_card` derives
   `2 ^ n ≤ 2 ^ m * (number of uncovered vertices)` for any `m` hyperplanes (zero normals
   allowed) from `bhms18_lem2_5_alon_furedi` in `PNP.BHMS18AlonFurediAndLittlewoodOffordCore`.
3. **Coordinate reduction (proofs of Lemmas 5, 6, and 8):** `RedAt` and `RedAt.exactCoverable`
   merge a coordinate that is constant on `S`, or equal or complementary to another coordinate
   on `S`, at the cost of one hyperplane; `exists_redAt_of_two_pow_le` is the pigeonhole step.
4. **Irreducible base cases (`[AGG21-E2]`):** the kernel-checked seven-slot `table` of explicit
   integer covers for all `127` column masks of matrix `(1)` (`table_ok`), transported to an
   arbitrary irreducible configuration by `frame_base`.  This replaces the computer search of
   the paper for `n ≤ 7` and also yields Lemma 5 without a separate construction.
5. **Lemma 5, Lemma 6, and Theorem 1:** `agg21_lemma5`, `agg21_lemma6`, `agg21_theorem1`, the
   equivalence `hasThreeSection_iff_card_filter` with the paper's condition `|Q ∩ S| = 3`, and
   the Section 4 characterization `ec_eq_sub_two_iff_isTwoSubcube` /
   `hasThreeSection_iff_not_isTwoSubcube` of the two-dimensional subcubes.
-/

set_option autoImplicit false

namespace PNP.AGG21ExactHyperplaneSmallMissCore

open scoped BigOperators
open Finset
open PNP.DY22ExactHyperplaneCoverCore

/-! ## Section 1: Cube Points, Proper Exact Covers, and `ec(B)` -/

/-- Real `{0, 1}` value of a Boolean coordinate. -/
def bit (b : Bool) : ℝ := if b = true then 1 else 0

/-- `bit true = 1`. -/
@[simp] theorem bit_true : bit true = 1 := by simp [bit]

/-- `bit false = 0`. -/
@[simp] theorem bit_false : bit false = 0 := by simp [bit]

/-- Negating a Boolean reflects its real value: `bit (!b) = 1 - bit b`. -/
theorem bit_not (b : Bool) : bit (!b) = 1 - bit b := by cases b <;> simp

/-- `bit` is injective. -/
theorem bit_eq_iff {a b : Bool} : bit a = bit b ↔ a = b := by cases a <;> cases b <;> simp

/-- The linear part of a hyperplane on a cube point is `∑ i, normal i * bit (x i)`. -/
theorem evalBool_eq_sum_bit {n : ℕ} (H : AffineHyperplane ℝ n) (x : Fin n → Bool) :
    H.evalBool x = ∑ i, H.normal i * bit (x i) := by
  unfold AffineHyperplane.evalBool
  refine Finset.sum_congr rfl fun i _ => ?_
  cases x i <;> simp

/-- A **proper exact cover**: every hyperplane has a nonzero normal vector and the union of the
hyperplanes meets `{0, 1}^n` exactly in `B`. -/
def IsProperCover {n : ℕ} (C : List (AffineHyperplane ℝ n)) (B : Finset (Fin n → Bool)) : Prop :=
  (∀ H ∈ C, H.normal ≠ 0) ∧ IsExactHyperplaneCover C B

/-- `B` admits a proper exact cover by at most `m` hyperplanes. -/
def ExactCoverable {n : ℕ} (B : Finset (Fin n → Bool)) (m : ℕ) : Prop :=
  ∃ C : List (AffineHyperplane ℝ n), C.length ≤ m ∧ IsProperCover C B

/-- Exact coverability is monotone in the number of allowed hyperplanes. -/
theorem ExactCoverable.mono {n : ℕ} {B : Finset (Fin n → Bool)} {m m' : ℕ}
    (h : ExactCoverable B m) (hm : m ≤ m') : ExactCoverable B m' := by
  obtain ⟨C, hC, hP⟩ := h
  exact ⟨C, hC.trans hm, hP⟩

/-- The **exact cover number** `ec(B)`. -/
noncomputable def ec {n : ℕ} (B : Finset (Fin n → Bool)) : ℕ := sInf {m | ExactCoverable B m}

/-- Any proper exact cover bounds `ec(B)` from above. -/
theorem ec_le {n : ℕ} {B : Finset (Fin n → Bool)} {m : ℕ} (h : ExactCoverable B m) : ec B ≤ m :=
  Nat.sInf_le h

/-- If `B` has some proper exact cover, then it has one with `ec(B)` hyperplanes. -/
theorem exactCoverable_ec {n : ℕ} {B : Finset (Fin n → Bool)} (h : ∃ m, ExactCoverable B m) :
    ExactCoverable B (ec B) :=
  Nat.sInf_mem h

/-- Lower bounds on every proper exact cover transfer to `ec(B)`. -/
theorem le_ec {n : ℕ} {B : Finset (Fin n → Bool)} {m : ℕ} (hex : ∃ m, ExactCoverable B m)
    (hlb : ∀ C : List (AffineHyperplane ℝ n), IsProperCover C B → m ≤ C.length) : m ≤ ec B := by
  obtain ⟨C, hC, hP⟩ := exactCoverable_ec hex
  exact (hlb C hP).trans hC

/-- **Pruning zero normals (`[AGG21-P2-1]`).** In an exact cover of `B ≠ {0, 1}^n`, a member with
zero normal vector contains no cube point (otherwise it would contain every cube point), so it
can be dropped.  Hence any exact cover in the sense of `IsExactHyperplaneCover` yields a proper
exact cover of no greater length. -/
theorem exactCoverable_of_exactCover {n : ℕ} {B : Finset (Fin n → Bool)} (hB : B ≠ Finset.univ)
    {C : List (AffineHyperplane ℝ n)} (hC : IsExactHyperplaneCover C B) :
    ExactCoverable B C.length := by
  classical
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ ∉ B := by
    by_contra hcon
    push Not at hcon
    exact hB (Finset.eq_univ_iff_forall.mpr hcon)
  have hdeg : ∀ H ∈ C, H.normal = 0 → ∀ x, ¬ H.containsBool x := by
    intro H hH h0 x hx
    refine hx₀ ((hC x₀).mpr ⟨H, hH, ?_⟩)
    unfold AffineHyperplane.containsBool at hx ⊢
    rw [evalBool_eq_sum_bit] at hx ⊢
    simpa [h0] using hx
  refine ⟨C.filter fun H => decide (H.normal ≠ 0), List.length_filter_le _ _, ?_, fun x => ?_⟩
  · intro H hH
    simpa using (List.mem_filter.mp hH).2
  · rw [hC x]
    constructor
    · rintro ⟨H, hH, hx⟩
      refine ⟨H, List.mem_filter.mpr ⟨hH, ?_⟩, hx⟩
      simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
      exact fun h0 => hdeg H hH h0 x hx
    · rintro ⟨H, hH, hx⟩
      exact ⟨H, (List.mem_filter.mp hH).1, hx⟩

/-! ## Section 2: Mismatch, Point, and Coordinate Hyperplanes -/

/-- The **weighted mismatch hyperplane** with centre `c`, weights `w`, and level `β`: it contains
a cube point `x` iff `∑_{i : x_i ≠ c_i} w_i = β` (`mismatchHyp_containsBool`).  It is the reflection
at `c` of the hyperplane `∑ w_i x_i = β`. -/
def mismatchHyp {n : ℕ} (c : Fin n → Bool) (w : Fin n → ℝ) (β : ℝ) : AffineHyperplane ℝ n :=
  ⟨fun i => if c i = true then -w i else w i, β - ∑ i, if c i = true then w i else 0⟩

/-- Membership in a weighted mismatch hyperplane. -/
theorem mismatchHyp_containsBool {n : ℕ} (c : Fin n → Bool) (w : Fin n → ℝ) (β : ℝ)
    (x : Fin n → Bool) :
    (mismatchHyp c w β).containsBool x ↔ (∑ i, if x i ≠ c i then w i else 0) = β := by
  unfold AffineHyperplane.containsBool
  rw [evalBool_eq_sum_bit]
  have h : ∀ i, (mismatchHyp c w β).normal i * bit (x i) =
      (if x i ≠ c i then w i else 0) - (if c i = true then w i else 0) := by
    intro i
    change (if c i = true then -w i else w i) * bit (x i) = _
    cases c i <;> cases x i <;> simp
  simp only [h, Finset.sum_sub_distrib]
  change _ = β - _ ↔ _
  constructor <;> intro h' <;> linarith

/-- A weighted mismatch hyperplane with a nonzero weight has a nonzero normal vector. -/
theorem mismatchHyp_normal_ne_zero {n : ℕ} (c : Fin n → Bool) (w : Fin n → ℝ) (β : ℝ)
    {i : Fin n} (hi : w i ≠ 0) : (mismatchHyp c w β).normal ≠ 0 := by
  intro h0
  have h1 : (if c i = true then -w i else w i) = 0 := congrFun h0 i
  cases hc : c i <;> simp [hc] at h1 <;> exact hi h1

/-- The hyperplane meeting the cube exactly in `{p}`. -/
def pointHyp {n : ℕ} (p : Fin n → Bool) : AffineHyperplane ℝ n := mismatchHyp p (fun _ => 1) 0

/-- `pointHyp p` contains exactly the cube point `p`. -/
theorem pointHyp_containsBool {n : ℕ} (p x : Fin n → Bool) : (pointHyp p).containsBool x ↔ x = p := by
  unfold pointHyp
  rw [mismatchHyp_containsBool, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by split_ifs <;> norm_num)]
  constructor
  · intro h
    funext i
    by_contra hne
    have := h i (Finset.mem_univ i)
    simp [hne] at this
  · rintro rfl i _
    simp

/-- The coordinate hyperplane `x_i = 1 - s_i`, i.e. the cube points with `x_i ≠ s_i`. -/
def coordNeHyp {n : ℕ} (s : Fin n → Bool) (i : Fin n) : AffineHyperplane ℝ n :=
  mismatchHyp s (Pi.single i 1) 1

/-- `coordNeHyp s i` contains exactly the cube points differing from `s` at coordinate `i`. -/
theorem coordNeHyp_containsBool {n : ℕ} (s : Fin n → Bool) (i : Fin n) (x : Fin n → Bool) :
    (coordNeHyp s i).containsBool x ↔ x i ≠ s i := by
  unfold coordNeHyp
  rw [mismatchHyp_containsBool, Finset.sum_eq_single i]
  · by_cases h : x i = s i <;> simp [h]
  · intro j _ hj
    simp [hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- `coordNeHyp s i` has a nonzero normal vector. -/
theorem coordNeHyp_normal_ne_zero {n : ℕ} (s : Fin n → Bool) (i : Fin n) :
    (coordNeHyp s i).normal ≠ 0 :=
  mismatchHyp_normal_ne_zero s _ 1 (i := i) (by simp)

/-- For `n ≥ 1`, every `B ⊆ {0, 1}^n` has a proper exact cover by `|B|` single-point
hyperplanes; in particular `ec(B)` is attained. -/
theorem exactCoverable_card {n : ℕ} (hn : 0 < n) (B : Finset (Fin n → Bool)) :
    ExactCoverable B B.card := by
  refine ⟨B.toList.map pointHyp, by simp, ?_, fun x => ?_⟩
  · intro H hH
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hH
    exact mismatchHyp_normal_ne_zero p _ 0 (i := ⟨0, hn⟩) one_ne_zero
  · simp only [List.mem_map, Finset.mem_toList, exists_exists_and_eq_and, pointHyp_containsBool]
    constructor
    · intro hx; exact ⟨x, hx, rfl⟩
    · rintro ⟨p, hp, rfl⟩; exact hp

/-! ## Section 3: Theorem 4 (Alon–Füredi) from the Non-Zero Lemma -/

/-- **Theorem 4 (Alon–Füredi, Corollary 1).** If the hyperplanes of a list `C` (zero normals
allowed) leave some cube point uncovered, then the set `S` of uncovered cube points satisfies
`2 ^ n ≤ 2 ^ |C| * |S|`; for `|C| ≤ n` this is the paper's bound `|S| ≥ 2 ^ (n - |C|)`.  The proof
applies `bhms18_lem2_5_alon_furedi` to the product of the affine forms of `C`. -/
theorem alonFuredi_uncovered_card {n : ℕ} (C : List (AffineHyperplane ℝ n))
    (S : Finset (Fin n → Bool)) (hS : ∀ x, x ∈ S ↔ ∀ H ∈ C, ¬ H.containsBool x)
    (hne : S.Nonempty) : 2 ^ n ≤ 2 ^ C.length * S.card := by
  classical
  let fac : AffineHyperplane ℝ n → MvPolynomial (Fin n) ℝ := fun H =>
    (∑ i, MvPolynomial.C (H.normal i) * MvPolynomial.X i) - MvPolynomial.C H.offset
  let Q : MvPolynomial (Fin n) ℝ := (C.map fac).prod
  have hfac : ∀ H, (fac H).totalDegree ≤ 1 := by
    intro H
    refine (MvPolynomial.totalDegree_sub_C_le _ _).trans ?_
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  have hdeg : Q.totalDegree ≤ C.length := by
    refine (MvPolynomial.totalDegree_list_prod _).trans ?_
    rw [List.map_map]
    calc ((C.map (MvPolynomial.totalDegree ∘ fac)).sum) ≤ (C.map fun _ => 1).sum :=
          List.sum_le_sum fun H _ => hfac H
      _ = C.length := by simp
  have heval : ∀ x : Fin n → Bool, MvPolynomial.eval (PNP.PaturiSymApprox.boolVec x) Q =
      (C.map fun H => H.evalBool x - H.offset).prod := by
    intro x
    simp only [Q, map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun H _ => ?_
    simp only [Function.comp_apply, fac, map_sub, map_sum, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, evalBool_eq_sum_bit]
    rfl
  have hnz : ∀ x : Fin n → Bool, MvPolynomial.eval (PNP.PaturiSymApprox.boolVec x) Q ≠ 0 ↔ x ∈ S := by
    intro x
    rw [heval, hS, Ne, List.prod_eq_zero_iff]
    simp only [List.mem_map, not_exists, not_and]
    constructor
    · intro h H hH hx
      exact h H hH (by rw [hx]; ring)
    · intro h H hH hx
      exact h H hH (by unfold AffineHyperplane.containsBool; linarith)
  obtain ⟨x₀, hx₀⟩ := hne
  have hAF := PNP.BHMS18AlonFurediAndLittlewoodOffordCore.bhms18_lem2_5_alon_furedi Q hdeg
    ⟨x₀, (hnz x₀).mpr hx₀⟩
  rw [PNP.MZ13RegularPTFAndInvarianceCore.probEventR_eq_expectR,
    PNP.MZ13RegularPTFAndInvarianceCore.expectR_unifDist] at hAF
  have hsum : (∑ x : Fin n → Bool,
      if (decide (MvPolynomial.eval (PNP.PaturiSymApprox.boolVec x) Q ≠ 0)) = true then (1 : ℝ) else 0) =
      (S.card : ℝ) := by
    rw [Finset.sum_boole]
    congr 2
    ext x
    simp [hnz x]
  rw [hsum] at hAF
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = 2 ^ n := by simp
  rw [hcard, div_le_div_iff₀ (by positivity) (by positivity)] at hAF
  have hAF' : (2 : ℝ) ^ n ≤ 2 ^ C.length * (S.card : ℝ) := by linarith
  exact_mod_cast hAF'


/-- Theorem 4 for exact covers: an exact cover `C` of `{0, 1}^n \ S` with `S ≠ ∅` satisfies
`2 ^ n ≤ 2 ^ |C| * |S|`. -/
theorem two_pow_le_of_exactCover {n : ℕ} {S : Finset (Fin n → Bool)} (hS : S.Nonempty)
    {C : List (AffineHyperplane ℝ n)} (hC : IsExactHyperplaneCover C Sᶜ) :
    2 ^ n ≤ 2 ^ C.length * S.card := by
  refine alonFuredi_uncovered_card C S (fun x => ?_) hS
  have := hC x
  rw [Finset.mem_compl] at this
  constructor
  · intro hx H hH hxH
    exact (this.mpr ⟨H, hH, hxH⟩) hx
  · intro h
    by_contra hx
    obtain ⟨H, hH, hxH⟩ := this.mp hx
    exact h H hH hxH

/-! ## Section 4: Coordinate Deletion and the One-Coordinate Reduction -/

/-- Deleting coordinate `i` from a cube point of `{0, 1}^(n + 1)`. -/
def delCoord {n : ℕ} (i : Fin (n + 1)) (x : Fin (n + 1) → Bool) : Fin n → Bool :=
  fun k => x (i.succAbove k)

/-- Two cube points agreeing at `i` and after deleting `i` are equal. -/
theorem delCoord_inj {n : ℕ} {i : Fin (n + 1)} {x y : Fin (n + 1) → Bool} (hi : x i = y i)
    (h : delCoord i x = delCoord i y) : x = y := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
  · exact hi
  · exact congrFun h k

/-- Pullback of a hyperplane of `ℝ^n` along the deletion of coordinate `i`: the normal vector
gets a zero entry at `i`. -/
def liftHyp {n : ℕ} (i : Fin (n + 1)) (P : AffineHyperplane ℝ n) : AffineHyperplane ℝ (n + 1) :=
  ⟨Fin.insertNth i (0 : ℝ) P.normal, P.offset⟩

/-- `liftHyp i P` contains `x` iff `P` contains `x` with coordinate `i` deleted. -/
theorem liftHyp_containsBool {n : ℕ} (i : Fin (n + 1)) (P : AffineHyperplane ℝ n)
    (x : Fin (n + 1) → Bool) : (liftHyp i P).containsBool x ↔ P.containsBool (delCoord i x) := by
  unfold AffineHyperplane.containsBool
  rw [evalBool_eq_sum_bit, evalBool_eq_sum_bit, Fin.sum_univ_succAbove _ i]
  simp [liftHyp, delCoord]

/-- Lifting preserves nondegeneracy. -/
theorem liftHyp_normal_ne_zero {n : ℕ} (i : Fin (n + 1)) {P : AffineHyperplane ℝ n}
    (h : P.normal ≠ 0) : (liftHyp i P).normal ≠ 0 := by
  intro h0
  apply h
  funext k
  have := congrFun h0 (i.succAbove k)
  simpa [liftHyp] using this

/-- **One-coordinate reduction (core of Lemmas 5, 6, and 8).** Suppose coordinate `i` is a
function `g` of the remaining coordinates on `S`, and the cube points violating `x_i = g(…)` are
exactly the cube points of one hyperplane `G`.  Then an exact cover of the complement of the
projection of `S` lifts, together with `G`, to an exact cover of the complement of `S`. -/
theorem exactCoverable_of_graph {n : ℕ} (S : Finset (Fin (n + 1) → Bool)) (i : Fin (n + 1))
    (g : (Fin n → Bool) → Bool) (G : AffineHyperplane ℝ (n + 1)) (hG0 : G.normal ≠ 0)
    (hG : ∀ x, G.containsBool x ↔ x i ≠ g (delCoord i x))
    (hS : ∀ s ∈ S, s i = g (delCoord i s)) {m : ℕ}
    (h : ExactCoverable (S.image (delCoord i))ᶜ m) : ExactCoverable Sᶜ (m + 1) := by
  obtain ⟨C, hlen, hnd, hcov⟩ := h
  refine ⟨G :: C.map (liftHyp i), by simpa using hlen, ?_, fun x => ?_⟩
  · intro H hH
    rcases List.mem_cons.mp hH with rfl | hH
    · exact hG0
    · obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hH
      exact liftHyp_normal_ne_zero i (hnd P hP)
  · have hc := hcov (delCoord i x)
    rw [Finset.mem_compl, Finset.mem_image] at hc
    simp only [Finset.mem_compl, List.mem_cons, List.mem_map, exists_eq_or_imp,
      exists_exists_and_eq_and, liftHyp_containsBool, hG, ← hc]
    by_cases hx : x i = g (delCoord i x)
    · simp only [hx, ne_eq, not_true_eq_false, false_or]
      constructor
      · rintro hxS ⟨s, hs, hsx⟩
        have : s = x := delCoord_inj (by rw [hS s hs, hsx, hx]) hsx
        exact hxS (this ▸ hs)
      · intro h' hxS
        exact h' ⟨x, hxS, rfl⟩
    · simp only [ne_eq, hx, not_false_eq_true, true_or, iff_true]
      intro hxS
      exact hx (hS x hxS)

/-- Coordinate `i` is **reducible** on `S`: it is constant on `S`, or it agrees on `S` with
another coordinate `j`, or it is the complement on `S` of another coordinate `j`.  These are the
repeated columns of matrix `(1)` and the all-zero columns in the proofs of Lemmas 5, 6, and 8. -/
def RedAt {n : ℕ} (S : Finset (Fin (n + 1) → Bool)) (i : Fin (n + 1)) : Prop :=
  (∃ c, ∀ s ∈ S, s i = c) ∨ ∃ j, j ≠ i ∧ ((∀ s ∈ S, s i = s j) ∨ (∀ s ∈ S, s i = !s j))

/-- Evaluation of a hyperplane whose normal vector is supported on two coordinates. -/
theorem evalBool_pair {n : ℕ} (i j : Fin n) (a b β : ℝ) (x : Fin n → Bool) :
    (⟨Pi.single i a + Pi.single j b, β⟩ : AffineHyperplane ℝ n).evalBool x =
      a * bit (x i) + b * bit (x j) := by
  rw [evalBool_eq_sum_bit]
  simp [add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul]

/-- A reducible coordinate satisfies the hypotheses of `exactCoverable_of_graph`: the merging
hyperplane is `x_i = 1 - c`, `x_i + x_j = 1`, or `x_i - x_j = 0` respectively. -/
theorem RedAt.exists_graph {n : ℕ} {S : Finset (Fin (n + 1) → Bool)} {i : Fin (n + 1)}
    (h : RedAt S i) : ∃ (g : (Fin n → Bool) → Bool) (G : AffineHyperplane ℝ (n + 1)),
      G.normal ≠ 0 ∧ (∀ x, G.containsBool x ↔ x i ≠ g (delCoord i x)) ∧
      ∀ s ∈ S, s i = g (delCoord i s) := by
  rcases h with ⟨c, hc⟩ | ⟨j, hj, hjS | hjS⟩
  · exact ⟨fun _ => c, coordNeHyp (fun _ => c) i, coordNeHyp_normal_ne_zero _ i,
      fun x => coordNeHyp_containsBool _ i x, hc⟩
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    refine ⟨fun y => y k, ⟨Pi.single i 1 + Pi.single (i.succAbove k) 1, 1⟩, ?_, fun x => ?_, hjS⟩
    · intro h0
      have := congrFun h0 i
      simp [hj.symm] at this
    · unfold AffineHyperplane.containsBool
      rw [evalBool_pair]
      change _ ↔ x i ≠ x (i.succAbove k)
      cases x i <;> cases x (i.succAbove k) <;> norm_num
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    refine ⟨fun y => !y k, ⟨Pi.single i 1 + Pi.single (i.succAbove k) (-1), 0⟩, ?_, fun x => ?_,
      hjS⟩
    · intro h0
      have := congrFun h0 i
      simp [hj.symm] at this
    · unfold AffineHyperplane.containsBool
      rw [evalBool_pair]
      change _ ↔ x i ≠ !x (i.succAbove k)
      cases x i <;> cases x (i.succAbove k) <;> norm_num

/-- Deleting a reducible coordinate is injective on `S`. -/
theorem RedAt.injOn {n : ℕ} {S : Finset (Fin (n + 1) → Bool)} {i : Fin (n + 1)} (h : RedAt S i) :
    Set.InjOn (delCoord i) (S : Set (Fin (n + 1) → Bool)) := by
  obtain ⟨g, G, _, _, hS⟩ := h.exists_graph
  intro s hs t ht hst
  exact delCoord_inj (by rw [hS s hs, hS t ht, hst]) hst

/-- Deleting a reducible coordinate preserves the number of points. -/
theorem RedAt.card_image {n : ℕ} {S : Finset (Fin (n + 1) → Bool)} {i : Fin (n + 1)}
    (h : RedAt S i) : (S.image (delCoord i)).card = S.card :=
  Finset.card_image_of_injOn h.injOn

/-- **Reduction step (inequality `(3)` of the paper).** If coordinate `i` is reducible on `S`,
then `ec({0, 1}^(n+1) \ S) ≤ 1 + ec({0, 1}^n \ S_{-i})`. -/
theorem RedAt.exactCoverable {n : ℕ} {S : Finset (Fin (n + 1) → Bool)} {i : Fin (n + 1)}
    (h : RedAt S i) {m : ℕ} (hc : ExactCoverable (S.image (delCoord i))ᶜ m) :
    ExactCoverable Sᶜ (m + 1) := by
  obtain ⟨g, G, hG0, hG, hS⟩ := h.exists_graph
  exact exactCoverable_of_graph S i g G hG0 hG hS hc

/-! ## Section 5: The Pigeonhole Step -/

/-- **Pigeonhole step of Lemma 8.** If `n + 1 ≥ 2 ^ (|S| - 1)`, some coordinate is reducible on
`S`: relative to a point `s₀ ∈ S`, the columns are subsets of `S \ {s₀}`, an empty column is a
constant coordinate, and two equal columns are equal or complementary coordinates. -/
theorem exists_redAt_of_two_pow_le {n : ℕ} {S : Finset (Fin (n + 1) → Bool)} (hS : S.Nonempty)
    (h : 2 ^ (S.card - 1) ≤ n + 1) : ∃ i, RedAt S i := by
  classical
  obtain ⟨s₀, hs₀⟩ := hS
  by_contra hcon
  push Not at hcon
  let col : Fin (n + 1) → Finset (Fin (n + 1) → Bool) := fun i => S.filter fun s => s i ≠ s₀ i
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), col i ∈ ((S.erase s₀).powerset.erase ∅) := by
    intro i _
    rw [Finset.mem_erase, Finset.mem_powerset]
    refine ⟨fun h0 => hcon i (Or.inl ⟨s₀ i, fun s hs => ?_⟩), fun s hs => ?_⟩
    · by_contra hne
      have : s ∈ col i := Finset.mem_filter.mpr ⟨hs, hne⟩
      rw [h0] at this
      exact absurd this (Finset.notMem_empty s)
    · rw [Finset.mem_filter] at hs
      exact Finset.mem_erase.mpr ⟨fun h => hs.2 (by rw [h]), hs.1⟩
  have hinj : Set.InjOn col ((Finset.univ : Finset (Fin (n + 1))) : Set (Fin (n + 1))) := by
    intro i _ j _ hij
    by_contra hne
    have hiff : ∀ s ∈ S, (s i ≠ s₀ i ↔ s j ≠ s₀ j) := by
      intro s hs
      have h1 : s ∈ col i ↔ s ∈ col j := by rw [hij]
      simpa [col, hs] using h1
    refine hcon i (Or.inr ⟨j, fun h => hne h.symm, ?_⟩)
    by_cases h0 : s₀ i = s₀ j
    · left
      intro s hs
      have := hiff s hs
      revert this h0
      cases s i <;> cases s j <;> cases s₀ i <;> cases s₀ j <;> simp
    · right
      intro s hs
      have := hiff s hs
      revert this h0
      cases s i <;> cases s j <;> cases s₀ i <;> cases s₀ j <;> simp
  have hcard := Finset.card_le_card_of_injOn col hmaps hinj
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_erase_of_mem (Finset.mem_powerset.mpr
    (Finset.empty_subset _)), Finset.card_powerset, Finset.card_erase_of_mem hs₀] at hcard
  have hpos : 0 < 2 ^ (S.card - 1) := by positivity
  omega


/-! ## Section 6: The Seven-Slot Table for Irreducible Configurations (`[AGG21-E2]`)

After reflecting by one point `s₀` of `S`, every coordinate of an irreducible configuration
`S = {s₀, s₁, s₂, s₃}` has a distinct nonzero type `(s₁ ⊕ s₀, s₂ ⊕ s₀, s₃ ⊕ s₀) ∈ {0, 1}^3`.
The seven possible types are the *slots* `0, …, 6` (slot `t` has type given by the binary digits
of `t + 1`), which are the seven columns of matrix `(1)` of the paper.  The set of occupied slots
is a *mask*; for each of the `127` nonempty masks the table below stores an explicit exact cover
of the masked cube minus the four canonical rows by `|mask| - 1` integer hyperplanes, together
with a hyperplane through exactly three of the four rows whenever such a hyperplane exists.  The
whole table is verified by kernel evaluation, replacing the computer search of the paper. -/

/-- Seven Boolean slot values: a point of the seven-slot cube, or a mask of occupied slots. -/
structure B7 where
  -- Slot `0` (type `(1, 0, 0)`).
  b0 : Bool
  -- Slot `1` (type `(0, 1, 0)`).
  b1 : Bool
  -- Slot `2` (type `(1, 1, 0)`).
  b2 : Bool
  -- Slot `3` (type `(0, 0, 1)`).
  b3 : Bool
  -- Slot `4` (type `(1, 0, 1)`).
  b4 : Bool
  -- Slot `5` (type `(0, 1, 1)`).
  b5 : Bool
  -- Slot `6` (type `(1, 1, 1)`).
  b6 : Bool
  deriving DecidableEq

namespace B7

/-- Slotwise conjunction (masking a point by a mask). -/
def and (y a : B7) : B7 :=
  ⟨y.b0 && a.b0, y.b1 && a.b1, y.b2 && a.b2, y.b3 && a.b3, y.b4 && a.b4, y.b5 && a.b5, y.b6 && a.b6⟩

/-- The all-zero slot vector (the image of the reflection point `s₀`). -/
def zero : B7 := ⟨false, false, false, false, false, false, false⟩

/-- Canonical row `U`: the first type bit of every slot (the image of `s₁`). -/
def rowU : B7 := ⟨true, false, true, false, true, false, true⟩

/-- Canonical row `V`: the second type bit of every slot (the image of `s₂`). -/
def rowV : B7 := ⟨false, true, true, false, false, true, true⟩

/-- Canonical row `W`: the third type bit of every slot (the image of `s₃`). -/
def rowW : B7 := ⟨false, false, false, true, true, true, true⟩

/-- Binary code `∑ 2^t` of a mask, used to index the table. -/
def code (a : B7) : ℕ :=
  cond a.b0 1 0 + cond a.b1 2 0 + cond a.b2 4 0 + cond a.b3 8 0 + cond a.b4 16 0 + cond a.b5 32 0 +
    cond a.b6 64 0

/-- Number of occupied slots of a mask. -/
def count (a : B7) : ℕ :=
  cond a.b0 1 0 + cond a.b1 1 0 + cond a.b2 1 0 + cond a.b3 1 0 + cond a.b4 1 0 + cond a.b5 1 0 +
    cond a.b6 1 0

/-- Boolean universal quantifier over one Boolean. -/
def allB (f : Bool → Bool) : Bool := f false && f true

/-- Boolean universal quantifier over all `128` slot vectors. -/
def all (f : B7 → Bool) : Bool :=
  allB fun b0 => allB fun b1 => allB fun b2 => allB fun b3 => allB fun b4 => allB fun b5 =>
    allB fun b6 => f ⟨b0, b1, b2, b3, b4, b5, b6⟩

/-- `allB` decides a universally quantified Boolean statement. -/
theorem allB_iff (f : Bool → Bool) : allB f = true ↔ ∀ b, f b = true := by
  unfold allB
  rw [Bool.and_eq_true]
  exact ⟨fun h b => by cases b; exact h.1; exact h.2, fun h => ⟨h false, h true⟩⟩

/-- `all` decides a statement quantified over all slot vectors. -/
theorem all_iff (f : B7 → Bool) : all f = true ↔ ∀ y, f y = true := by
  unfold all
  simp only [allB_iff]
  exact ⟨fun h y => h y.b0 y.b1 y.b2 y.b3 y.b4 y.b5 y.b6, fun h b0 b1 b2 b3 b4 b5 b6 => h _⟩

end B7

/-- An integer hyperplane `∑ c_t z_t = off` on the seven slots. -/
structure SlotHyp where
  -- Coefficient of slot `0`.
  c0 : ℤ
  -- Coefficient of slot `1`.
  c1 : ℤ
  -- Coefficient of slot `2`.
  c2 : ℤ
  -- Coefficient of slot `3`.
  c3 : ℤ
  -- Coefficient of slot `4`.
  c4 : ℤ
  -- Coefficient of slot `5`.
  c5 : ℤ
  -- Coefficient of slot `6`.
  c6 : ℤ
  -- Right-hand side of the hyperplane equation.
  off : ℤ

/-- Integer value `∑ c_t y_t` of the linear part of a slot hyperplane at a slot vector. -/
def SlotHyp.eval (h : SlotHyp) (y : B7) : ℤ :=
  cond y.b0 h.c0 0 + cond y.b1 h.c1 0 + cond y.b2 h.c2 0 + cond y.b3 h.c3 0 + cond y.b4 h.c4 0 +
    cond y.b5 h.c5 0 + cond y.b6 h.c6 0

/-- Boolean test: the slot vector `y` lies on the slot hyperplane `h`. -/
def SlotHyp.holds (h : SlotHyp) (y : B7) : Bool := decide (h.eval y = h.off)

/-- Boolean test: `h` has a nonzero coefficient on an occupied slot of the mask `a`. -/
def SlotHyp.live (h : SlotHyp) (a : B7) : Bool :=
  (a.b0 && decide (h.c0 ≠ 0)) || (a.b1 && decide (h.c1 ≠ 0)) || (a.b2 && decide (h.c2 ≠ 0)) ||
    (a.b3 && decide (h.c3 ≠ 0)) || (a.b4 && decide (h.c4 ≠ 0)) || (a.b5 && decide (h.c5 ≠ 0)) ||
    (a.b6 && decide (h.c6 ≠ 0))

/-- A table entry: an exact cover for one mask and a candidate three-row section `q`. -/
structure Entry where
  -- Slot hyperplanes exactly covering the masked cube minus the canonical rows.
  cover : List SlotHyp
  -- A slot hyperplane through the rows `U`, `V`, `W` that avoids the zero row (if one exists).
  q : SlotHyp

/-- **The slot table (`[AGG21-E2]`).** Entry number `code a` handles the mask `a`.  All
coefficients lie in `{-1, 0, 1}` and all right-hand sides in `{-2, -1, 1, 2}`.  The `96` masks
with four distinct rows are the configurations of Lemma 6 in which every column of matrix `(1)`
appears at most once (the cases settled by computer search in the paper); the remaining `31`
nonempty masks have two or three distinct rows and give the base cases of Lemma 5. -/
def table : List Entry :=
  [⟨[], ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩, ⟨[], ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩, ⟨[], ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
   ⟨[⟨1, 1, 0, 0, 0, 0, 0, 2⟩], ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩, ⟨[], ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
   ⟨[⟨1, 0, -1, 0, 0, 0, 0, 1⟩], ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩, ⟨[⟨0, 1, -1, 0, 0, 0, 0, 1⟩],
   ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩, ⟨[⟨1, -1, 1, 0, 0, 0, 0, 1⟩, ⟨0, 1, -1, 0, 0, 0, 0, 1⟩],
   ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩, ⟨[], ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩, ⟨[⟨1, 0, 0, 1, 0, 0, 0, 2⟩],
   ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩, ⟨[⟨0, 1, 0, 1, 0, 0, 0, 2⟩], ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
   ⟨[⟨1, 1, 0, 1, 0, 0, 0, 2⟩, ⟨0, 1, 0, 1, 0, 0, 0, 2⟩], ⟨-1, -1, 0, -1, 0, 0, 0, -1⟩⟩,
   ⟨[⟨0, 0, 1, 1, 0, 0, 0, 2⟩], ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩, ⟨[⟨1, 0, -1, 0, 0, 0, 0, 1⟩,
   ⟨0, 0, 1, 1, 0, 0, 0, 2⟩], ⟨0, 0, -1, -1, 0, 0, 0, -1⟩⟩, ⟨[⟨0, 1, -1, 0, 0, 0, 0, 1⟩,
   ⟨0, 0, 1, 1, 0, 0, 0, 2⟩], ⟨0, 0, -1, -1, 0, 0, 0, -1⟩⟩, ⟨[⟨1, -1, 1, 0, 0, 0, 0, 1⟩,
   ⟨1, 1, 1, -1, 0, 0, 0, 1⟩, ⟨1, 1, 0, 1, 0, 0, 0, 2⟩], ⟨0, 0, -1, -1, 0, 0, 0, -1⟩⟩,
   ⟨[], ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩, ⟨[⟨1, 0, 0, 0, -1, 0, 0, 1⟩], ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
   ⟨[⟨0, 1, 0, 0, 1, 0, 0, 2⟩], ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩, ⟨[⟨1, 0, 0, 0, -1, 0, 0, 1⟩,
   ⟨0, 1, 0, 0, 1, 0, 0, 2⟩], ⟨0, -1, 0, 0, -1, 0, 0, -1⟩⟩, ⟨[⟨0, 0, 1, 0, 0, 0, 0, 2⟩],
   ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩, ⟨[⟨1, 0, -1, 0, 0, 0, 0, 1⟩, ⟨1, 0, 1, 0, 1, 0, 0, 2⟩],
   ⟨-1, 0, 1, 0, 1, 0, 0, 1⟩⟩, ⟨[⟨0, 1, 1, 0, -1, 0, 0, 1⟩, ⟨0, 1, -1, 0, 0, 0, 0, 1⟩],
   ⟨0, -1, 0, 0, -1, 0, 0, -1⟩⟩, ⟨[⟨1, -1, 1, 0, 0, 0, 0, 1⟩, ⟨0, 1, 1, 0, -1, 0, 0, 1⟩,
   ⟨0, 1, -1, 0, 0, 0, 0, 1⟩], ⟨0, -1, 0, 0, -1, 0, 0, -1⟩⟩, ⟨[⟨0, 0, 0, 1, -1, 0, 0, 1⟩],
   ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩, ⟨[⟨1, 0, 0, -1, 1, 0, 0, 1⟩, ⟨0, 0, 0, 1, -1, 0, 0, 1⟩],
   ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩, ⟨[⟨0, 0, 0, 1, -1, 0, 0, 1⟩, ⟨0, 1, 0, 0, 1, 0, 0, 2⟩],
   ⟨0, -1, 0, 0, -1, 0, 0, -1⟩⟩, ⟨[⟨1, -1, 0, 1, 1, 0, 0, 1⟩, ⟨1, 0, 0, -1, 1, 0, 0, 1⟩,
   ⟨1, 1, 0, 1, 0, 0, 0, 2⟩], ⟨0, -1, 0, 0, -1, 0, 0, -1⟩⟩, ⟨[⟨0, 0, 1, -1, -1, 0, 0, -1⟩,
   ⟨0, 0, 0, 1, -1, 0, 0, 1⟩], ⟨0, 0, -1, -1, 0, 0, 0, -1⟩⟩, ⟨[⟨1, 0, 0, -1, 1, 0, 0, 1⟩,
   ⟨0, 0, 1, -1, -1, 0, 0, -1⟩, ⟨0, 0, 0, 1, -1, 0, 0, 1⟩], ⟨0, 0, -1, -1, 0, 0, 0, -1⟩⟩,
   ⟨[⟨0, 1, -1, 1, 1, 0, 0, 1⟩, ⟨0, 1, 1, 0, -1, 0, 0, 1⟩, ⟨0, 1, -1, 0, 0, 0, 0, 1⟩],
   ⟨0, -1, 0, 0, -1, 0, 0, -1⟩⟩, ⟨[⟨1, -1, 0, 1, 1, 0, 0, 1⟩, ⟨0, 1, -1, 1, 1, 0, 0, 1⟩,
   ⟨1, -1, -1, 0, 0, 0, 0, -1⟩, ⟨1, 0, 1, 0, 1, 0, 0, 2⟩], ⟨0, -1, 0, 0, -1, 0, 0, -1⟩⟩,
   ⟨[], ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩, ⟨[⟨1, 0, 0, 0, 0, 1, 0, 2⟩], ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
   ⟨[⟨0, 1, 0, 0, 0, -1, 0, 1⟩], ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩, ⟨[⟨0, 1, 0, 0, 0, -1, 0, 1⟩,
   ⟨1, 0, 0, 0, 0, 1, 0, 2⟩], ⟨-1, 0, 0, 0, 0, -1, 0, -1⟩⟩, ⟨[⟨0, 0, 1, 0, 0, 0, 0, 2⟩],
   ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩, ⟨[⟨1, 0, 1, 0, 0, -1, 0, 1⟩, ⟨1, 0, -1, 0, 0, 0, 0, 1⟩],
   ⟨-1, 0, 0, 0, 0, -1, 0, -1⟩⟩, ⟨[⟨0, 1, -1, 0, 0, 0, 0, 1⟩, ⟨0, 1, 1, 0, 0, 1, 0, 2⟩],
   ⟨0, -1, 1, 0, 0, 1, 0, 1⟩⟩, ⟨[⟨1, -1, 1, 0, 0, 0, 0, 1⟩, ⟨0, 1, -1, 0, 0, 0, 0, 1⟩,
   ⟨0, 1, 1, 0, 0, 1, 0, 2⟩], ⟨-1, 0, 0, 0, 0, -1, 0, -1⟩⟩, ⟨[⟨0, 0, 0, 1, 0, -1, 0, 1⟩],
   ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩, ⟨[⟨0, 0, 0, 1, 0, -1, 0, 1⟩, ⟨1, 0, 0, 0, 0, 1, 0, 2⟩],
   ⟨-1, 0, 0, 0, 0, -1, 0, -1⟩⟩, ⟨[⟨0, 1, 0, -1, 0, 1, 0, 1⟩, ⟨0, 0, 0, 1, 0, -1, 0, 1⟩],
   ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩, ⟨[⟨0, 1, 0, -1, 0, 1, 0, 1⟩, ⟨1, -1, 0, -1, 0, -1, 0, -1⟩,
   ⟨1, 1, 0, 1, 0, 0, 0, 2⟩], ⟨-1, 0, 0, 0, 0, -1, 0, -1⟩⟩, ⟨[⟨0, 0, 1, -1, 0, -1, 0, -1⟩,
   ⟨0, 0, 0, 1, 0, -1, 0, 1⟩], ⟨0, 0, -1, -1, 0, 0, 0, -1⟩⟩, ⟨[⟨1, 0, -1, 1, 0, 1, 0, 1⟩,
   ⟨1, 0, 1, 0, 0, -1, 0, 1⟩, ⟨1, 0, -1, 0, 0, 0, 0, 1⟩], ⟨-1, 0, 0, 0, 0, -1, 0, -1⟩⟩,
   ⟨[⟨0, 1, 0, -1, 0, 1, 0, 1⟩, ⟨0, 0, 1, -1, 0, -1, 0, -1⟩, ⟨0, 0, 0, 1, 0, -1, 0, 1⟩],
   ⟨0, 0, -1, -1, 0, 0, 0, -1⟩⟩, ⟨[⟨1, -1, 1, 0, 0, 0, 0, 1⟩, ⟨0, 1, 0, -1, 0, 1, 0, 1⟩,
   ⟨0, 0, 1, -1, 0, -1, 0, -1⟩, ⟨1, 1, 0, 1, 0, 0, 0, 2⟩], ⟨-1, 0, 0, 0, 0, -1, 0, -1⟩⟩,
   ⟨[⟨0, 0, 0, 0, 1, 0, 0, 2⟩], ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩, ⟨[⟨1, 0, 0, 0, 1, -1, 0, 1⟩,
   ⟨1, 0, 0, 0, -1, 0, 0, 1⟩], ⟨-1, 0, 0, 0, 0, -1, 0, -1⟩⟩, ⟨[⟨0, 1, 0, 0, -1, 1, 0, 1⟩,
   ⟨0, 1, 0, 0, 0, -1, 0, 1⟩], ⟨0, -1, 0, 0, -1, 0, 0, -1⟩⟩, ⟨[⟨1, -1, 0, 0, 1, 1, 0, 1⟩,
   ⟨0, 1, 0, 0, -1, 1, 0, 1⟩, ⟨1, 0, 0, 0, 1, -1, 0, 1⟩], ⟨-1, 0, 0, 0, 0, -1, 0, -1⟩⟩,
   ⟨[⟨0, 0, 1, 0, -1, 1, 0, 1⟩, ⟨0, 0, 1, 0, -1, -1, 0, -1⟩], ⟨0, 0, -1, 0, -1, -1, 0, -2⟩⟩,
   ⟨[⟨1, 0, 0, 0, 1, -1, 0, 1⟩, ⟨0, 0, 1, 0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 0, 0, -1, 0, 1⟩],
   ⟨-1, 0, 0, 0, 0, -1, 0, -1⟩⟩, ⟨[⟨0, 1, 0, 0, -1, 1, 0, 1⟩, ⟨0, 0, 1, 0, 1, -1, 0, 1⟩,
   ⟨0, 1, 1, 0, -1, 0, 0, 1⟩], ⟨0, -1, 0, 0, -1, 0, 0, -1⟩⟩, ⟨[⟨1, -1, 0, 0, 1, 1, 0, 1⟩,
   ⟨0, 1, 0, 0, -1, 1, 0, 1⟩, ⟨1, 1, 1, 0, 0, 0, 0, 1⟩, ⟨0, 1, 1, 0, -1, 1, 0, 1⟩],
   ⟨-1, 0, 0, 0, 0, -1, 0, -1⟩⟩, ⟨[⟨0, 0, 0, 1, -1, 0, 0, 1⟩, ⟨0, 0, 0, 1, 1, 1, 0, 2⟩],
   ⟨0, 0, 0, -1, 1, 1, 0, 1⟩⟩, ⟨[⟨1, 0, 0, -1, 1, 0, 0, 1⟩, ⟨0, 0, 0, 1, -1, 0, 0, 1⟩,
   ⟨0, 0, 0, 1, 1, 1, 0, 2⟩], ⟨-1, 0, 0, 0, 0, -1, 0, -1⟩⟩, ⟨[⟨0, 1, 0, -1, 0, 1, 0, 1⟩,
   ⟨0, 0, 0, 1, 0, -1, 0, 1⟩, ⟨0, 0, 0, 1, 1, 1, 0, 2⟩], ⟨0, -1, 0, 0, -1, 0, 0, -1⟩⟩,
   ⟨[⟨1, -1, 0, 0, 1, 1, 0, 1⟩, ⟨0, 1, 0, -1, 0, 1, 0, 1⟩, ⟨1, -1, 0, -1, 0, -1, 0, -1⟩,
   ⟨1, 1, 0, 1, 0, 0, 0, 2⟩], ⟨-1, 0, 0, 0, 0, -1, 0, -1⟩⟩, ⟨[⟨0, 0, 1, 0, -1, 1, 0, 1⟩,
   ⟨0, 0, 1, -1, -1, -1, 0, -1⟩, ⟨0, 0, 0, 1, 1, 1, 0, 2⟩], ⟨0, 0, -1, -1, 0, 0, 0, -1⟩⟩,
   ⟨[⟨1, 0, -1, 1, 0, 1, 0, 1⟩, ⟨0, 0, 1, 0, -1, 1, 0, 1⟩, ⟨1, 0, 0, 0, 1, -1, 0, 1⟩,
   ⟨0, 0, 0, 1, 1, 1, 0, 2⟩], ⟨-1, 0, 0, 0, 0, -1, 0, -1⟩⟩, ⟨[⟨0, 1, -1, 1, 1, 0, 0, 1⟩,
   ⟨0, 0, 1, 0, 1, -1, 0, 1⟩, ⟨0, 1, 0, 0, -1, 1, 0, 1⟩, ⟨0, 0, 0, 1, 1, 1, 0, 2⟩],
   ⟨0, -1, 0, 0, -1, 0, 0, -1⟩⟩, ⟨[⟨1, -1, 0, 0, 1, 1, 0, 1⟩, ⟨0, 1, -1, 1, 1, 0, 0, 1⟩,
   ⟨1, 0, 1, 0, 1, -1, 0, 1⟩, ⟨1, 0, 0, 1, -1, 0, 0, 1⟩, ⟨0, 0, 0, 1, 1, 1, 0, 2⟩],
   ⟨-1, 0, 0, 0, 0, -1, 0, -1⟩⟩, ⟨[], ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩, ⟨[⟨1, 0, 0, 0, 0, 0, -1, 1⟩],
   ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩, ⟨[⟨0, 1, 0, 0, 0, 0, -1, 1⟩], ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
   ⟨[⟨1, 1, 0, 0, 0, 0, -1, 1⟩, ⟨0, 1, 0, 0, 0, 0, -1, 1⟩], ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩,
   ⟨[⟨0, 0, 1, 0, 0, 0, -1, 1⟩], ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩, ⟨[⟨1, 0, -1, 0, 0, 0, 0, 1⟩,
   ⟨0, 0, 1, 0, 0, 0, -1, 1⟩], ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩, ⟨[⟨0, 1, -1, 0, 0, 0, 0, 1⟩,
   ⟨0, 0, 1, 0, 0, 0, -1, 1⟩], ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩, ⟨[⟨1, -1, 1, 0, 0, 0, 0, 1⟩,
   ⟨1, 1, 0, 0, 0, 0, -1, 1⟩, ⟨1, 1, 1, 0, 0, 0, 1, 2⟩], ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩,
   ⟨[⟨0, 0, 0, 1, 0, 0, -1, 1⟩], ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩, ⟨[⟨1, 0, 0, 1, 0, 0, -1, 1⟩,
   ⟨0, 0, 0, 1, 0, 0, -1, 1⟩], ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩, ⟨[⟨0, 1, 0, 1, 0, 0, -1, 1⟩,
   ⟨0, 0, 0, 1, 0, 0, -1, 1⟩], ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩, ⟨[⟨1, -1, 0, 1, 0, 0, 1, 1⟩,
   ⟨0, 1, 0, 1, 0, 0, -1, 1⟩, ⟨1, 0, 0, 1, 0, 0, -1, 1⟩], ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩,
   ⟨[⟨0, 0, 1, -1, 0, 0, 1, 1⟩, ⟨0, 0, 0, 1, 0, 0, -1, 1⟩], ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
   ⟨[⟨1, 0, 0, 1, 0, 0, -1, 1⟩, ⟨0, 0, 1, -1, 0, 0, 1, 1⟩, ⟨0, 0, 0, 1, 0, 0, -1, 1⟩],
   ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩, ⟨[⟨0, 1, 0, 1, 0, 0, -1, 1⟩, ⟨0, 0, 1, -1, 0, 0, 1, 1⟩,
   ⟨0, 0, 0, 1, 0, 0, -1, 1⟩], ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩, ⟨[⟨1, -1, 0, 1, 0, 0, 1, 1⟩,
   ⟨0, 1, 0, 1, 0, 0, -1, 1⟩, ⟨1, 1, 1, 0, 0, 0, 0, 1⟩, ⟨0, 1, 1, -1, 0, 0, 1, 1⟩],
   ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩, ⟨[⟨0, 0, 0, 0, 1, 0, -1, 1⟩], ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
   ⟨[⟨1, 0, 0, 0, -1, 0, 0, 1⟩, ⟨0, 0, 0, 0, 1, 0, -1, 1⟩], ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩,
   ⟨[⟨0, 1, 0, 0, -1, 0, 1, 1⟩, ⟨0, 0, 0, 0, 1, 0, -1, 1⟩], ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
   ⟨[⟨1, -1, 0, 0, 1, 0, 1, 1⟩, ⟨0, 1, 0, 0, -1, 0, 1, 1⟩, ⟨1, 1, 0, 0, 0, 0, -1, 1⟩],
   ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩, ⟨[⟨0, 0, 1, 0, 1, 0, 1, 1⟩, ⟨0, 0, 0, 0, 1, 0, -1, 1⟩],
   ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩, ⟨[⟨1, 0, -1, 0, 1, 0, 1, 1⟩, ⟨0, 0, 1, 0, 1, 0, 1, 1⟩,
   ⟨1, 0, 1, 0, 1, 0, 0, 2⟩], ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩, ⟨[⟨0, 1, 0, 0, -1, 0, 1, 1⟩,
   ⟨0, 0, 1, 0, 1, 0, 1, 1⟩, ⟨0, 0, 0, 0, 1, 0, -1, 1⟩], ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩,
   ⟨[⟨1, -1, 0, 0, 1, 0, 1, 1⟩, ⟨0, 1, 0, 0, -1, 0, 1, 1⟩, ⟨1, 1, 1, 0, 0, 0, 0, 1⟩,
   ⟨1, 1, 0, 0, 0, 0, -1, 1⟩], ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩, ⟨[⟨0, 0, 0, 1, -1, 0, 0, 1⟩,
   ⟨0, 0, 0, 0, 1, 0, -1, 1⟩], ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩, ⟨[⟨1, 0, 0, -1, 1, 0, 0, 1⟩,
   ⟨1, 0, 0, 1, 0, 0, -1, 1⟩, ⟨1, 0, 0, 1, 1, 0, 1, 2⟩], ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩,
   ⟨[⟨0, 1, 0, 0, -1, 0, 1, 1⟩, ⟨0, 1, 0, -1, -1, 0, -1, -1⟩, ⟨0, 1, 0, 1, 0, 0, -1, 1⟩],
   ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩, ⟨[⟨1, -1, 0, 0, 1, 0, 1, 1⟩, ⟨0, 1, 0, 0, -1, 0, 1, 1⟩,
   ⟨1, 0, 0, -1, -1, 0, 0, -1⟩, ⟨0, 1, 0, -1, -1, 0, -1, -1⟩], ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩,
   ⟨[⟨0, 0, 1, -1, 0, 0, 1, 1⟩, ⟨0, 0, 1, -1, -1, 0, 0, -1⟩, ⟨0, 0, 1, 0, 1, 0, 1, 1⟩],
   ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩, ⟨[⟨1, 0, -1, 0, 1, 0, 1, 1⟩, ⟨0, 0, 1, -1, 0, 0, 1, 1⟩,
   ⟨1, 0, 0, 1, 0, 0, -1, 1⟩, ⟨0, 0, 1, 0, 1, 0, 1, 1⟩], ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩,
   ⟨[⟨0, 1, -1, 1, 1, 0, 0, 1⟩, ⟨0, 0, 1, 0, 1, 0, 1, 1⟩, ⟨0, 1, 0, 0, -1, 0, 1, 1⟩,
   ⟨0, 1, 0, -1, -1, 0, -1, -1⟩], ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩, ⟨[⟨1, -1, 0, 0, 1, 0, 1, 1⟩,
   ⟨0, 1, -1, 1, 1, 0, 0, 1⟩, ⟨1, 0, -1, 0, -1, 0, -1, -1⟩, ⟨0, 0, 1, 1, 0, 0, -1, 1⟩,
   ⟨1, -1, 0, 1, 1, 0, 0, 1⟩], ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩, ⟨[⟨0, 0, 0, 0, 0, 1, -1, 1⟩],
   ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩, ⟨[⟨1, 0, 0, 0, 0, -1, 1, 1⟩, ⟨0, 0, 0, 0, 0, 1, -1, 1⟩],
   ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩, ⟨[⟨0, 1, 0, 0, 0, -1, 0, 1⟩, ⟨0, 0, 0, 0, 0, 1, -1, 1⟩],
   ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩, ⟨[⟨1, 0, 0, 0, 0, -1, 1, 1⟩, ⟨1, -1, 0, 0, 0, -1, -1, -1⟩,
   ⟨1, 1, 0, 0, 0, 0, -1, 1⟩], ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩, ⟨[⟨0, 0, 1, 0, 0, 1, 1, 1⟩,
   ⟨0, 0, 0, 0, 0, 1, -1, 1⟩], ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩, ⟨[⟨1, 0, 0, 0, 0, -1, 1, 1⟩,
   ⟨0, 0, 1, 0, 0, 1, 1, 1⟩, ⟨0, 0, 0, 0, 0, 1, -1, 1⟩], ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩,
   ⟨[⟨0, 1, -1, 0, 0, 1, 1, 1⟩, ⟨0, 0, 1, 0, 0, 1, 1, 1⟩, ⟨0, 1, 1, 0, 0, 1, 0, 2⟩],
   ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩, ⟨[⟨1, -1, 1, 0, 0, 0, 0, 1⟩, ⟨0, 1, 1, 0, 0, -1, 1, 1⟩,
   ⟨0, 0, 1, 0, 0, 1, 1, 1⟩, ⟨0, 1, 1, 0, 0, 1, 0, 2⟩], ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩,
   ⟨[⟨0, 0, 0, 1, 0, -1, 0, 1⟩, ⟨0, 0, 0, 0, 0, 1, -1, 1⟩], ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩,
   ⟨[⟨1, 0, 0, 0, 0, -1, 1, 1⟩, ⟨1, 0, 0, -1, 0, -1, -1, -1⟩, ⟨1, 0, 0, 1, 0, 0, -1, 1⟩],
   ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩, ⟨[⟨0, 1, 0, -1, 0, 1, 0, 1⟩, ⟨0, 1, 0, 1, 0, 0, -1, 1⟩,
   ⟨0, 1, 0, 1, 0, 1, 1, 2⟩], ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩, ⟨[⟨1, -1, 0, 1, 0, 0, 1, 1⟩,
   ⟨0, 1, 0, 1, 0, -1, 0, 1⟩, ⟨1, -1, 0, 0, 0, -1, -1, -1⟩, ⟨0, 1, 0, 1, 0, 0, -1, 1⟩],
   ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩, ⟨[⟨0, 0, 1, -1, 0, 0, 1, 1⟩, ⟨0, 0, 1, -1, 0, -1, 0, -1⟩,
   ⟨0, 0, 1, 0, 0, 1, 1, 1⟩], ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩, ⟨[⟨1, 0, -1, 1, 0, 1, 0, 1⟩,
   ⟨0, 0, 1, 0, 0, 1, 1, 1⟩, ⟨1, 0, 0, 0, 0, -1, 1, 1⟩, ⟨1, 0, 0, -1, 0, -1, -1, -1⟩],
   ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩, ⟨[⟨0, 1, -1, 0, 0, 1, 1, 1⟩, ⟨0, 0, 1, -1, 0, 0, 1, 1⟩,
   ⟨0, 1, 0, 1, 0, 0, -1, 1⟩, ⟨0, 0, 1, 0, 0, 1, 1, 1⟩], ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩,
   ⟨[⟨1, -1, 0, 1, 0, 0, 1, 1⟩, ⟨0, 1, -1, 0, 0, 1, 1, 1⟩, ⟨1, 0, 1, -1, 0, 0, 1, 1⟩,
   ⟨1, 0, 0, 0, 0, 1, -1, 1⟩, ⟨0, 1, 0, 1, 0, 1, 1, 2⟩], ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩,
   ⟨[⟨0, 0, 0, 0, 1, 1, 1, 1⟩, ⟨0, 0, 0, 0, 0, 1, -1, 1⟩], ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩,
   ⟨[⟨1, 0, 0, 0, 0, -1, 1, 1⟩, ⟨0, 0, 0, 0, 1, 1, 1, 1⟩, ⟨0, 0, 0, 0, 0, 1, -1, 1⟩],
   ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩, ⟨[⟨0, 1, 0, 0, -1, 0, 1, 1⟩, ⟨0, 0, 0, 0, 1, 1, 1, 1⟩,
   ⟨0, 0, 0, 0, 0, 1, -1, 1⟩], ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩, ⟨[⟨1, -1, 0, 0, 1, 0, 1, 1⟩,
   ⟨0, 1, 0, 0, -1, 0, 1, 1⟩, ⟨1, 0, 0, 0, 0, 1, 1, 1⟩, ⟨1, 0, 0, 0, 1, -1, 0, 1⟩],
   ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩, ⟨[⟨0, 0, 1, 0, -1, 1, 0, 1⟩, ⟨0, 0, 0, 0, 1, 1, 1, 1⟩,
   ⟨0, 0, 1, 0, 0, 1, 1, 1⟩], ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩, ⟨[⟨1, 0, -1, 0, 1, 0, 1, 1⟩,
   ⟨0, 0, 1, 0, 0, 1, 1, 1⟩, ⟨1, 0, 0, 0, 0, 1, -1, 1⟩, ⟨0, 0, 0, 0, 1, 1, 1, 1⟩],
   ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩, ⟨[⟨0, 1, -1, 0, 0, 1, 1, 1⟩, ⟨0, 0, 1, 0, -1, 1, 0, 1⟩,
   ⟨0, 0, 0, 0, 1, 1, 1, 1⟩, ⟨0, 1, -1, 0, 0, 0, 0, 1⟩], ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩,
   ⟨[⟨1, -1, 0, 0, 1, 0, 1, 1⟩, ⟨0, 1, -1, 0, 0, 1, 1, 1⟩, ⟨1, 0, -1, 0, -1, 0, -1, -1⟩,
   ⟨0, 0, 1, 0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 0, 0, -1, 0, 1⟩], ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩,
   ⟨[⟨0, 0, 0, 1, -1, 1, 1, 1⟩, ⟨0, 0, 0, 0, 1, 1, 1, 1⟩, ⟨0, 0, 0, 1, 1, 1, 0, 2⟩],
   ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩, ⟨[⟨1, 0, 0, -1, 1, 0, 0, 1⟩, ⟨0, 0, 0, 1, 1, -1, 1, 1⟩,
   ⟨0, 0, 0, 0, 1, 1, 1, 1⟩, ⟨0, 0, 0, 1, 1, 1, 0, 2⟩], ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩,
   ⟨[⟨0, 1, 0, -1, 0, 1, 0, 1⟩, ⟨0, 0, 0, 1, -1, 1, 1, 1⟩, ⟨0, 0, 0, 0, 1, 1, 1, 1⟩,
   ⟨0, 0, 0, 1, 1, 1, 0, 2⟩], ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩, ⟨[⟨1, -1, 0, 0, 1, 0, 1, 1⟩,
   ⟨0, 1, 0, 0, -1, 0, 1, 1⟩, ⟨1, 0, 0, -1, -1, 0, 0, -1⟩, ⟨0, 0, 0, 1, -1, -1, -1, -1⟩,
   ⟨0, 0, 0, 1, 1, 1, 0, 2⟩], ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩, ⟨[⟨0, 0, 1, -1, 0, 0, 1, 1⟩,
   ⟨0, 0, 0, 1, -1, 1, 1, 1⟩, ⟨0, 0, 0, 0, 1, 1, 1, 1⟩, ⟨0, 0, 0, 1, 1, 1, 0, 2⟩],
   ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩, ⟨[⟨1, 0, -1, 0, 1, 0, 1, 1⟩, ⟨0, 0, 1, -1, 0, 0, 1, 1⟩,
   ⟨1, 0, 0, 1, 0, 0, -1, 1⟩, ⟨0, 0, 0, 1, -1, 1, 1, 1⟩, ⟨0, 0, 0, 0, 1, 1, 1, 1⟩],
   ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩, ⟨[⟨0, 1, -1, 0, 0, 1, 1, 1⟩, ⟨0, 0, 1, -1, 0, 0, 1, 1⟩,
   ⟨0, 1, 0, 1, 0, 0, -1, 1⟩, ⟨0, 0, 0, 1, 1, -1, 1, 1⟩, ⟨0, 0, 0, 0, 1, 1, 1, 1⟩],
   ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩, ⟨[⟨1, -1, 0, 0, 1, 0, 1, 1⟩, ⟨0, 1, -1, 0, 0, 1, 1, 1⟩,
   ⟨1, 0, -1, 0, -1, 0, -1, -1⟩, ⟨0, 0, 1, 0, -1, 1, 0, 1⟩, ⟨0, 0, 0, 1, 1, 1, -1, 1⟩,
   ⟨1, 0, 1, 0, 0, -1, 0, 1⟩], ⟨0, 0, 0, 0, 0, 0, -1, -1⟩⟩]

/-- The table entry of a mask. -/
def entryOf (a : B7) : Entry := table.getD a.code ⟨[], ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩

/-- Boolean test: `y` is one of the four canonical rows `0`, `U`, `V`, `W` masked by `a`. -/
def isCanon (a y : B7) : Bool :=
  decide (y = B7.zero ∨ y = B7.rowU.and a ∨ y = B7.rowV.and a ∨ y = B7.rowW.and a)

/-- Boolean test: the four masked canonical rows are pairwise distinct. -/
def rowsDistinct (a : B7) : Bool :=
  decide (B7.rowU.and a ≠ B7.zero ∧ B7.rowV.and a ≠ B7.zero ∧ B7.rowW.and a ≠ B7.zero ∧
    B7.rowU.and a ≠ B7.rowV.and a ∧ B7.rowU.and a ≠ B7.rowW.and a ∧ B7.rowV.and a ≠ B7.rowW.and a)

/-- Boolean test: the entry of `a` has `|a| - 1` live hyperplanes whose union meets the masked
cube exactly in the complement of the canonical rows. -/
def coverOK (a : B7) : Bool :=
  decide ((entryOf a).cover.length + 1 = a.count) && (entryOf a).cover.all (fun h => h.live a) &&
    B7.all fun z => ((entryOf a).cover.any fun h => h.holds (z.and a)) == !(isCanon a (z.and a))

/-- Boolean test: the hyperplane `q` of the entry contains the rows `U`, `V`, `W` but not `0`. -/
def sectionOK (a : B7) : Bool :=
  (entryOf a).q.holds (B7.rowU.and a) && (entryOf a).q.holds (B7.rowV.and a) &&
    (entryOf a).q.holds (B7.rowW.and a) && !((entryOf a).q.holds B7.zero)

/-- Boolean test: every occupied slot has type `(1, 1, 0)` or `(1, 0, 1)`, i.e. `U = V + W`. -/
def certU (a : B7) : Bool := !a.b0 && !a.b1 && !a.b3 && !a.b5 && !a.b6

/-- Boolean test: every occupied slot has type `(1, 1, 0)` or `(0, 1, 1)`, i.e. `V = U + W`. -/
def certV (a : B7) : Bool := !a.b0 && !a.b1 && !a.b3 && !a.b4 && !a.b6

/-- Boolean test: every occupied slot has type `(1, 0, 1)` or `(0, 1, 1)`, i.e. `W = U + V`. -/
def certW (a : B7) : Bool := !a.b0 && !a.b1 && !a.b2 && !a.b3 && !a.b6

/-- Boolean test: the four masked rows form a parallelogram and exhaust the masked cube. -/
def subcubeOK (a : B7) : Bool :=
  (certU a || certV a || certW a) && B7.all fun z => isCanon a (z.and a)

/-- Boolean test for one mask: the cover is correct and, if the four rows are distinct, either
`q` is a three-row section or the rows form a two-dimensional subcube filling the masked cube. -/
def maskOK (a : B7) : Bool :=
  decide (a = B7.zero) || (coverOK a && (!rowsDistinct a || sectionOK a || subcubeOK a))

/-- **Kernel-checked table (`[AGG21-E2]`).** Every one of the `127` nonempty masks passes
`maskOK`.  This single evaluation replaces the exhaustive computer search of Lemma 6. -/
theorem table_ok : B7.all maskOK = true := by decide +kernel

/-! ## Section 7: Transporting the Table Along a Frame -/

namespace B7

/-- Slot accessor. -/
def get (y : B7) : Fin 7 → Bool := ![y.b0, y.b1, y.b2, y.b3, y.b4, y.b5, y.b6]

/-- Packs a function on the seven slots. -/
def ofFun (z : Fin 7 → Bool) : B7 := ⟨z 0, z 1, z 2, z 3, z 4, z 5, z 6⟩

/-- `get` after `ofFun`. -/
theorem get_ofFun (z : Fin 7 → Bool) : (ofFun z).get = z := by
  funext t
  fin_cases t <;> rfl

/-- `ofFun` after `get`. -/
theorem ofFun_get (y : B7) : ofFun y.get = y := rfl

/-- `ofFun` is injective. -/
theorem ofFun_injective {z z' : Fin 7 → Bool} (h : ofFun z = ofFun z') : z = z' := by
  rw [← get_ofFun z, h, get_ofFun]

/-- `ofFun` commutes with slotwise conjunction. -/
theorem ofFun_and (z a : Fin 7 → Bool) : ofFun (fun t => z t && a t) = (ofFun z).and (ofFun a) := rfl

/-- The number of set slots. -/
theorem count_ofFun (z : Fin 7 → Bool) :
    (ofFun z).count = (Finset.univ.filter fun t => z t = true).card := by
  rw [Finset.card_filter, Fin.sum_univ_seven]
  simp [count, ofFun, Bool.cond_eq_ite]

end B7

/-- Cast of a conditional integer coefficient. -/
theorem cast_cond_eq (b : Bool) (c : ℤ) : ((cond b c 0 : ℤ) : ℝ) = (c : ℝ) * bit b := by
  cases b <;> simp

/-- The real hyperplane on seven slots described by an integer slot hyperplane. -/
def SlotHyp.toHyp (h : SlotHyp) : AffineHyperplane ℝ 7 :=
  ⟨![(h.c0 : ℝ), (h.c1 : ℝ), (h.c2 : ℝ), (h.c3 : ℝ), (h.c4 : ℝ), (h.c5 : ℝ), (h.c6 : ℝ)], (h.off : ℝ)⟩

/-- The Boolean test `holds` decides membership in `toHyp`. -/
theorem SlotHyp.toHyp_containsBool (h : SlotHyp) (z : Fin 7 → Bool) :
    h.toHyp.containsBool z ↔ h.holds (B7.ofFun z) = true := by
  unfold AffineHyperplane.containsBool SlotHyp.holds SlotHyp.eval
  rw [evalBool_eq_sum_bit, Fin.sum_univ_seven, decide_eq_true_eq, ← Int.cast_inj (α := ℝ)]
  push_cast [cast_cond_eq]
  simp [SlotHyp.toHyp, B7.ofFun]

/-- A live slot hyperplane has a nonzero coefficient on a set slot. -/
theorem SlotHyp.exists_of_live (h : SlotHyp) (a : Fin 7 → Bool) (hl : h.live (B7.ofFun a) = true) :
    ∃ t, a t = true ∧ h.toHyp.normal t ≠ 0 := by
  simp only [SlotHyp.live, B7.ofFun, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hl
  rcases hl with ((((((hl | hl) | hl) | hl) | hl) | hl) | hl)
  · exact ⟨0, hl.1, by simpa [SlotHyp.toHyp] using hl.2⟩
  · exact ⟨1, hl.1, by simpa [SlotHyp.toHyp] using hl.2⟩
  · exact ⟨2, hl.1, by simpa [SlotHyp.toHyp] using hl.2⟩
  · exact ⟨3, hl.1, by simpa [SlotHyp.toHyp] using hl.2⟩
  · exact ⟨4, hl.1, by simpa [SlotHyp.toHyp] using hl.2⟩
  · exact ⟨5, hl.1, by simpa [SlotHyp.toHyp] using hl.2⟩
  · exact ⟨6, hl.1, by simpa [SlotHyp.toHyp] using hl.2⟩

/-- The **frame map** of a slot assignment `τ`: reflect at `s₀` and move coordinate `i` to slot
`τ i`; unoccupied slots are set to `false`. -/
noncomputable def frameMap {n m : ℕ} (s₀ : Fin n → Bool) (τ : Fin n → Fin m) (x : Fin n → Bool) : Fin m → Bool :=
  Function.extend τ (fun i => xor (x i) (s₀ i)) (fun _ => false)

/-- The frame map on an occupied slot. -/
theorem frameMap_apply {n m : ℕ} {s₀ : Fin n → Bool} {τ : Fin n → Fin m}
    (hτ : Function.Injective τ) (x : Fin n → Bool) (i : Fin n) :
    frameMap s₀ τ x (τ i) = xor (x i) (s₀ i) :=
  hτ.extend_apply _ _ i

/-- The frame map on an empty slot. -/
theorem frameMap_of_not_range {n m : ℕ} {s₀ : Fin n → Bool} {τ : Fin n → Fin m}
    (x : Fin n → Bool) {t : Fin m} (ht : ¬ ∃ i, τ i = t) : frameMap s₀ τ x t = false :=
  Function.extend_apply' _ _ t ht

/-- The frame map is injective. -/
theorem frameMap_injective {n m : ℕ} {s₀ : Fin n → Bool} {τ : Fin n → Fin m}
    (hτ : Function.Injective τ) : Function.Injective (frameMap s₀ τ) := by
  intro x y h
  funext i
  have := congrFun h (τ i)
  rw [frameMap_apply hτ, frameMap_apply hτ] at this
  revert this
  cases x i <;> cases y i <;> cases s₀ i <;> simp

/-- A point whose reflected columns follow the slot row `r` maps to the masked row. -/
theorem frameMap_eq_row {n m : ℕ} {s₀ : Fin n → Bool} {τ : Fin n → Fin m}
    (hτ : Function.Injective τ) (r : Fin m → Bool) (s : Fin n → Bool)
    (h : ∀ i, r (τ i) = xor (s i) (s₀ i)) :
    frameMap s₀ τ s = fun t => r t && decide (∃ i, τ i = t) := by
  funext t
  by_cases ht : ∃ i, τ i = t
  · obtain ⟨i, rfl⟩ := ht
    rw [frameMap_apply hτ, ← h i]
    simp
  · rw [frameMap_of_not_range s ht]
    simp [ht]

/-- Frame images are supported on occupied slots. -/
theorem frameMap_and_mask {n m : ℕ} {s₀ : Fin n → Bool} {τ : Fin n → Fin m}
    (x : Fin n → Bool) :
    (fun t => frameMap s₀ τ x t && decide (∃ i, τ i = t)) = frameMap s₀ τ x := by
  funext t
  by_cases ht : ∃ i, τ i = t
  · simp [ht]
  · rw [frameMap_of_not_range x ht]
    simp

/-- Pullback of a slot hyperplane along the frame map. -/
def frameHyp {n m : ℕ} (s₀ : Fin n → Bool) (τ : Fin n → Fin m) (H : AffineHyperplane ℝ m) :
    AffineHyperplane ℝ n :=
  mismatchHyp s₀ (fun i => H.normal (τ i)) H.offset

/-- `frameHyp` contains `x` iff `H` contains the frame image of `x`. -/
theorem frameHyp_containsBool {n m : ℕ} {s₀ : Fin n → Bool} {τ : Fin n → Fin m}
    (hτ : Function.Injective τ) (H : AffineHyperplane ℝ m) (x : Fin n → Bool) :
    (frameHyp s₀ τ H).containsBool x ↔ H.containsBool (frameMap s₀ τ x) := by
  unfold frameHyp
  rw [mismatchHyp_containsBool]
  unfold AffineHyperplane.containsBool
  rw [evalBool_eq_sum_bit]
  have hsum : ∑ t, H.normal t * bit (frameMap s₀ τ x t) =
      ∑ i, if x i ≠ s₀ i then H.normal (τ i) else 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image τ))]
    · rw [Finset.sum_image (fun i _ j _ h => hτ h)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [frameMap_apply hτ]
      cases x i <;> cases s₀ i <;> simp
    · intro t _ ht
      rw [frameMap_of_not_range x (by simpa using ht)]
      simp
  rw [hsum]

/-- Every nonzero bit triple is a slot. -/
theorem slot_exists : ∀ a b c : Bool, (a || b || c) = true →
    ∃ t : Fin 7, B7.rowU.get t = a ∧ B7.rowV.get t = b ∧ B7.rowW.get t = c := by
  decide

/-- Slots allowed by `certU` satisfy `U = V + W`. -/
theorem certU_spec (a : Fin 7 → Bool) (h : certU (B7.ofFun a) = true) (t : Fin 7)
    (ht : a t = true) :
    (B7.rowU.get t = true ∧ B7.rowV.get t = true ∧ B7.rowW.get t = false) ∨
      (B7.rowU.get t = true ∧ B7.rowV.get t = false ∧ B7.rowW.get t = true) := by
  simp only [certU, B7.ofFun, Bool.and_eq_true, Bool.not_eq_true'] at h
  fin_cases t <;> simp_all [B7.get, B7.rowU, B7.rowV, B7.rowW]

/-- Slots allowed by `certV` satisfy `V = U + W`. -/
theorem certV_spec (a : Fin 7 → Bool) (h : certV (B7.ofFun a) = true) (t : Fin 7)
    (ht : a t = true) :
    (B7.rowV.get t = true ∧ B7.rowU.get t = true ∧ B7.rowW.get t = false) ∨
      (B7.rowV.get t = true ∧ B7.rowU.get t = false ∧ B7.rowW.get t = true) := by
  simp only [certV, B7.ofFun, Bool.and_eq_true, Bool.not_eq_true'] at h
  fin_cases t <;> simp_all [B7.get, B7.rowU, B7.rowV, B7.rowW]

/-- Slots allowed by `certW` satisfy `W = U + V`. -/
theorem certW_spec (a : Fin 7 → Bool) (h : certW (B7.ofFun a) = true) (t : Fin 7)
    (ht : a t = true) :
    (B7.rowW.get t = true ∧ B7.rowU.get t = true ∧ B7.rowV.get t = false) ∨
      (B7.rowW.get t = true ∧ B7.rowU.get t = false ∧ B7.rowV.get t = true) := by
  simp only [certW, B7.ofFun, Bool.and_eq_true, Bool.not_eq_true'] at h
  fin_cases t <;> simp_all [B7.get, B7.rowU, B7.rowV, B7.rowW]

/-- Parallelogram relation from reflected bit patterns. -/
theorem parallelogram_of_bits (s0 s1 s2 s3 : Bool)
    (h : (xor s1 s0 = true ∧ xor s2 s0 = true ∧ xor s3 s0 = false) ∨
      (xor s1 s0 = true ∧ xor s2 s0 = false ∧ xor s3 s0 = true)) :
    bit s0 + bit s1 = bit s2 + bit s3 := by
  revert h
  cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;> simp

/-- **Irreducible base case (`[AGG21-E2]`).** Let `s₀, s₁, s₂, s₃` be cube points (repetitions
allowed) whose reflected columns occupy pairwise distinct slots via `τ`.  Then the complement of
`{s₀, s₁, s₂, s₃}` has a proper exact cover by `n - 1` hyperplanes; and if the four points are
pairwise distinct, then either some hyperplane contains `s₁, s₂, s₃` but not `s₀`, or the four
points are the whole cube and form a parallelogram. -/
theorem frame_base {n : ℕ} (hn : 0 < n) (s₀ s₁ s₂ s₃ : Fin n → Bool) (τ : Fin n → Fin 7)
    (hτ : Function.Injective τ) (hU : ∀ i, B7.rowU.get (τ i) = xor (s₁ i) (s₀ i))
    (hV : ∀ i, B7.rowV.get (τ i) = xor (s₂ i) (s₀ i))
    (hW : ∀ i, B7.rowW.get (τ i) = xor (s₃ i) (s₀ i)) :
    ExactCoverable ({s₀, s₁, s₂, s₃} : Finset (Fin n → Bool))ᶜ (n - 1) ∧
    ((s₀ ≠ s₁ ∧ s₀ ≠ s₂ ∧ s₀ ≠ s₃ ∧ s₁ ≠ s₂ ∧ s₁ ≠ s₃ ∧ s₂ ≠ s₃) →
      (∃ Q : AffineHyperplane ℝ n, ¬ Q.containsBool s₀ ∧ Q.containsBool s₁ ∧ Q.containsBool s₂ ∧
        Q.containsBool s₃) ∨
      ((∀ x : Fin n → Bool, x = s₀ ∨ x = s₁ ∨ x = s₂ ∨ x = s₃) ∧
        ((∀ i, bit (s₀ i) + bit (s₁ i) = bit (s₂ i) + bit (s₃ i)) ∨
          (∀ i, bit (s₀ i) + bit (s₂ i) = bit (s₁ i) + bit (s₃ i)) ∨
          (∀ i, bit (s₀ i) + bit (s₃ i) = bit (s₁ i) + bit (s₂ i))))) := by
  classical
  let A : Fin 7 → Bool := fun t => decide (∃ i, τ i = t)
  let a : B7 := B7.ofFun A
  let Z : (Fin n → Bool) → B7 := fun x => B7.ofFun (frameMap s₀ τ x)
  have hZinj : ∀ x y, Z x = Z y → x = y := fun x y h =>
    frameMap_injective hτ (B7.ofFun_injective h)
  have hZand : ∀ x, (Z x).and a = Z x := by
    intro x
    change (B7.ofFun (frameMap s₀ τ x)).and (B7.ofFun A) = _
    rw [← B7.ofFun_and, frameMap_and_mask]
  have hZ0 : Z s₀ = B7.zero := by
    change B7.ofFun (frameMap s₀ τ s₀) = _
    rw [frameMap_eq_row hτ (fun _ => false) s₀ (by simp)]
    rfl
  have hZ1 : Z s₁ = B7.rowU.and a := by
    change B7.ofFun (frameMap s₀ τ s₁) = _
    rw [frameMap_eq_row hτ B7.rowU.get s₁ hU, B7.ofFun_and, B7.ofFun_get]
  have hZ2 : Z s₂ = B7.rowV.and a := by
    change B7.ofFun (frameMap s₀ τ s₂) = _
    rw [frameMap_eq_row hτ B7.rowV.get s₂ hV, B7.ofFun_and, B7.ofFun_get]
  have hZ3 : Z s₃ = B7.rowW.and a := by
    change B7.ofFun (frameMap s₀ τ s₃) = _
    rw [frameMap_eq_row hτ B7.rowW.get s₃ hW, B7.ofFun_and, B7.ofFun_get]
  have hcount : a.count = n := by
    change (B7.ofFun A).count = n
    rw [B7.count_ofFun]
    have : (Finset.univ.filter fun t => A t = true) = Finset.univ.image τ := by
      ext t
      simp [A]
    rw [this, Finset.card_image_of_injective _ hτ, Finset.card_univ, Fintype.card_fin]
  have ha0 : a ≠ B7.zero := by
    intro h0
    have : a.count = 0 := by rw [h0]; rfl
    omega
  have hok := (B7.all_iff maskOK).mp table_ok a
  simp only [maskOK, Bool.or_eq_true, decide_eq_true_eq, ha0, false_or, Bool.and_eq_true] at hok
  obtain ⟨hcov, hrest⟩ := hok
  simp only [coverOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, B7.all_iff,
    beq_iff_eq] at hcov
  obtain ⟨⟨hlen, hlive⟩, hpts⟩ := hcov
  have hcanon : ∀ x, isCanon a (Z x) = true ↔ (x = s₀ ∨ x = s₁ ∨ x = s₂ ∨ x = s₃) := by
    intro x
    simp only [isCanon, decide_eq_true_eq, ← hZ0, ← hZ1, ← hZ2, ← hZ3]
    constructor
    · rintro (h | h | h | h)
      · exact Or.inl (hZinj _ _ h)
      · exact Or.inr (Or.inl (hZinj _ _ h))
      · exact Or.inr (Or.inr (Or.inl (hZinj _ _ h)))
      · exact Or.inr (Or.inr (Or.inr (hZinj _ _ h)))
    · rintro (rfl | rfl | rfl | rfl) <;> simp
  refine ⟨⟨(entryOf a).cover.map fun h => frameHyp s₀ τ h.toHyp, by simp; omega, ?_, fun x => ?_⟩,
    fun hdist => ?_⟩
  · intro H hH
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hH
    obtain ⟨t, ht, hne⟩ := h.exists_of_live A (hlive h hh)
    obtain ⟨i, rfl⟩ : ∃ i, τ i = t := by simpa [A] using ht
    exact mismatchHyp_normal_ne_zero s₀ _ _ (i := i) hne
  · have hx := hpts (Z x)
    rw [hZand] at hx
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, List.mem_map,
      exists_exists_and_eq_and, frameHyp_containsBool hτ, SlotHyp.toHyp_containsBool]
    rw [← hcanon x]
    have hany : ((entryOf a).cover.any fun h => h.holds (Z x)) = true ↔
        ∃ h ∈ (entryOf a).cover, h.holds (B7.ofFun (frameMap s₀ τ x)) = true := by
      rw [List.any_eq_true]
    rw [← hany, hx]
    simp
  · have hrd : rowsDistinct a = true := by
      simp only [rowsDistinct, decide_eq_true_eq, ← hZ0, ← hZ1, ← hZ2, ← hZ3]
      obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hdist
      exact ⟨fun h => h01 (hZinj _ _ h).symm, fun h => h02 (hZinj _ _ h).symm,
        fun h => h03 (hZinj _ _ h).symm, fun h => h12 (hZinj _ _ h), fun h => h13 (hZinj _ _ h),
        fun h => h23 (hZinj _ _ h)⟩
    rcases hrest with (hnd | hsec) | hsub
    · rw [hrd] at hnd
      cases hnd
    · left
      simp only [sectionOK, Bool.and_eq_true, Bool.not_eq_true', ← hZ0, ← hZ1, ← hZ2, ← hZ3] at hsec
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h0⟩ := hsec
      refine ⟨frameHyp s₀ τ (entryOf a).q.toHyp, ?_, ?_, ?_, ?_⟩
      · rw [frameHyp_containsBool hτ, SlotHyp.toHyp_containsBool]
        exact fun h => by rw [h] at h0; cases h0
      · rw [frameHyp_containsBool hτ, SlotHyp.toHyp_containsBool]; exact h1
      · rw [frameHyp_containsBool hτ, SlotHyp.toHyp_containsBool]; exact h2
      · rw [frameHyp_containsBool hτ, SlotHyp.toHyp_containsBool]; exact h3
    · right
      simp only [subcubeOK, Bool.and_eq_true, Bool.or_eq_true, B7.all_iff] at hsub
      obtain ⟨hcert, hall⟩ := hsub
      refine ⟨fun x => ?_, ?_⟩
      · have hx := hall (Z x)
        rw [hZand] at hx
        exact (hcanon x).mp hx
      · rcases hcert with (hc | hc) | hc
        · left
          intro i
          have h := certU_spec A hc (τ i) (by simp [A])
          rw [hU, hV, hW] at h
          exact parallelogram_of_bits _ _ _ _ h
        · right; left
          intro i
          have h := certV_spec A hc (τ i) (by simp [A])
          rw [hU, hV, hW] at h
          exact parallelogram_of_bits (s₀ i) (s₂ i) (s₁ i) (s₃ i) h
        · right; right
          intro i
          have h := certW_spec A hc (τ i) (by simp [A])
          rw [hU, hV, hW] at h
          exact parallelogram_of_bits (s₀ i) (s₃ i) (s₁ i) (s₂ i) h

/-! ## Section 8: The Reduction Induction for Two to Four Missing Points -/

/-- Boolean column comparison (equal reference bits). -/
theorem xor_col_eq : ∀ a a' b b' : Bool, xor a b = xor a' b' → b = b' → a = a' := by decide

/-- Boolean column comparison (different reference bits). -/
theorem xor_col_ne : ∀ a a' b b' : Bool, xor a b = xor a' b' → b ≠ b' → a = !a' := by decide

/-- An irreducible configuration of at most four points embeds into the seven slots. -/
theorem exists_frame_of_irreducible {n : ℕ} (s₀ s₁ s₂ s₃ : Fin (n + 1) → Bool)
    (hirr : ∀ i, ¬ RedAt ({s₀, s₁, s₂, s₃} : Finset (Fin (n + 1) → Bool)) i) :
    ∃ τ : Fin (n + 1) → Fin 7, Function.Injective τ ∧
      (∀ i, B7.rowU.get (τ i) = xor (s₁ i) (s₀ i)) ∧
      (∀ i, B7.rowV.get (τ i) = xor (s₂ i) (s₀ i)) ∧
      (∀ i, B7.rowW.get (τ i) = xor (s₃ i) (s₀ i)) := by
  have hnz : ∀ i, (xor (s₁ i) (s₀ i) || xor (s₂ i) (s₀ i) || xor (s₃ i) (s₀ i)) = true := by
    intro i
    by_contra hcon
    refine hirr i (Or.inl ⟨s₀ i, fun s hs => ?_⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with h | h | h | h <;> rw [h] <;> revert hcon <;>
      cases s₀ i <;> cases s₁ i <;> cases s₂ i <;> cases s₃ i <;> simp
  choose τ hτU hτV hτW using fun i => slot_exists _ _ _ (hnz i)
  refine ⟨τ, fun i j hij => ?_, hτU, hτV, hτW⟩
  by_contra hne
  have hu : xor (s₁ i) (s₀ i) = xor (s₁ j) (s₀ j) := by rw [← hτU i, ← hτU j, hij]
  have hv : xor (s₂ i) (s₀ i) = xor (s₂ j) (s₀ j) := by rw [← hτV i, ← hτV j, hij]
  have hw : xor (s₃ i) (s₀ i) = xor (s₃ j) (s₀ j) := by rw [← hτW i, ← hτW j, hij]
  refine hirr i (Or.inr ⟨j, fun h => hne h.symm, ?_⟩)
  by_cases h0 : s₀ i = s₀ j
  · left
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with h | h | h | h <;> rw [h]
    · exact h0
    · exact xor_col_eq _ _ _ _ hu h0
    · exact xor_col_eq _ _ _ _ hv h0
    · exact xor_col_eq _ _ _ _ hw h0
  · right
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with h | h | h | h <;> rw [h]
    · revert h0; cases s₀ i <;> cases s₀ j <;> simp
    · exact xor_col_ne _ _ _ _ hu h0
    · exact xor_col_ne _ _ _ _ hv h0
    · exact xor_col_ne _ _ _ _ hw h0

/-- The empty set is exactly covered by the empty list. -/
theorem exactCoverable_empty {n : ℕ} : ExactCoverable (∅ : Finset (Fin n → Bool)) 0 :=
  ⟨[], le_refl 0, by simp, fun x => by simp⟩

/-- The cube `{0, 1}^n` has `2 ^ n` points. -/
theorem card_cube (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by simp

/-- A set with two to four elements can be listed as a 4-tuple with repetitions. -/
theorem exists_enum_four {α : Type*} [DecidableEq α] (S : Finset α) (h2 : 2 ≤ S.card)
    (h4 : S.card ≤ 4) : ∃ a b c d, S = {a, b, c, d} := by
  have hc : S.card = 2 ∨ S.card = 3 ∨ S.card = 4 := by omega
  rcases hc with h | h | h
  · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp h
    exact ⟨a, b, a, a, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
  · obtain ⟨a, b, c, _, _, _, rfl⟩ := Finset.card_eq_three.mp h
    exact ⟨a, b, c, a, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
  · obtain ⟨a, t, _, rfl, ht⟩ := Finset.card_eq_succ.mp h
    obtain ⟨b, c, d, _, _, _, rfl⟩ := Finset.card_eq_three.mp ht
    exact ⟨a, b, c, d, rfl⟩

/-- **Upper bound of Lemmas 5 and 6.** If `2 ≤ |S| ≤ 4`, then `{0, 1}^n \ S` has a proper exact
cover by `n - 1` hyperplanes.  The proof reduces along reducible coordinates and finishes with
the kernel-checked slot table. -/
theorem small_miss_upper {n : ℕ} (S : Finset (Fin n → Bool)) (h2 : 2 ≤ S.card) (h4 : S.card ≤ 4) :
    ExactCoverable Sᶜ (n - 1) := by
  induction n with
  | zero =>
    have hle := Finset.card_le_univ S
    rw [card_cube] at hle
    omega
  | succ n ih =>
    by_cases hred : ∃ i, RedAt S i
    · obtain ⟨i, hi⟩ := hred
      have hcard := hi.card_image
      have hle := Finset.card_le_univ (S.image (delCoord i))
      rw [card_cube, hcard] at hle
      have hn : 1 ≤ n := by
        by_contra hn0
        have h0 : n = 0 := by omega
        have h1 : 2 ^ n = 1 := by rw [h0]; rfl
        omega
      exact (hi.exactCoverable (ih (S.image (delCoord i)) (by omega) (by omega))).mono (by omega)
    · push Not at hred
      obtain ⟨a, b, c, d, rfl⟩ := exists_enum_four S h2 h4
      obtain ⟨τ, hτ, hU, hV, hW⟩ := exists_frame_of_irreducible a b c d hred
      exact (frame_base (Nat.succ_pos n) a b c d τ hτ hU hV hW).1

/-- Some hyperplane `Q` contains all points of `S` except exactly one.  For `|S| = 4` this is the
paper's condition "there is a hyperplane `Q` with `|Q ∩ S| = 3`"
(`hasThreeSection_iff_card_filter`). -/
def HasThreeSection {n : ℕ} (S : Finset (Fin n → Bool)) : Prop :=
  ∃ (Q : AffineHyperplane ℝ n) (s : Fin n → Bool), s ∈ S ∧ ¬ Q.containsBool s ∧
    ∀ t ∈ S, t ≠ s → Q.containsBool t

/-- `S` is a **two-dimensional subcube** in the sense of Section 4 of the paper:
`S = {u, u + w₁, u + w₂, u + w₁ + w₂}` for real vectors `u, w₁, w₂`, i.e. `S = {p, q, r, t}` with
`p + t = q + r` as real vectors. -/
def IsTwoSubcube {n : ℕ} (S : Finset (Fin n → Bool)) : Prop :=
  ∃ p q r t : Fin n → Bool, S = {p, q, r, t} ∧
    ∀ i, bit (p i) + bit (t i) = bit (q i) + bit (r i)

/-- Three-point sections lift along a reducible coordinate. -/
theorem HasThreeSection.of_image {n : ℕ} {S : Finset (Fin (n + 1) → Bool)} {i : Fin (n + 1)}
    (hi : RedAt S i) (h : HasThreeSection (S.image (delCoord i))) : HasThreeSection S := by
  obtain ⟨Q, s', hs', hQs', hQ⟩ := h
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hs'
  refine ⟨liftHyp i Q, s, hs, by rwa [liftHyp_containsBool], fun t ht hne => ?_⟩
  rw [liftHyp_containsBool]
  exact hQ _ (Finset.mem_image_of_mem _ ht) fun h => hne (hi.injOn ht hs h)

/-- Two-dimensional subcubes lift along a reducible coordinate. -/
theorem IsTwoSubcube.of_image {n : ℕ} {S : Finset (Fin (n + 1) → Bool)} {i : Fin (n + 1)}
    (hi : RedAt S i) (h : IsTwoSubcube (S.image (delCoord i))) : IsTwoSubcube S := by
  obtain ⟨p', q', r', t', hS', hrel⟩ := h
  have hmem : ∀ z, z ∈ ({p', q', r', t'} : Finset (Fin n → Bool)) → ∃ s ∈ S, delCoord i s = z := by
    intro z hz
    rw [← hS'] at hz
    exact Finset.mem_image.mp hz
  obtain ⟨p, hp, rfl⟩ := hmem p' (by simp)
  obtain ⟨q, hq, rfl⟩ := hmem q' (by simp)
  obtain ⟨r, hr, rfl⟩ := hmem r' (by simp)
  obtain ⟨t, ht, rfl⟩ := hmem t' (by simp)
  refine ⟨p, q, r, t, ?_, fun k => ?_⟩
  · ext s
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hs
      have hs' : delCoord i s ∈ S.image (delCoord i) := Finset.mem_image_of_mem _ hs
      rw [hS'] at hs'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
      rcases hs' with h | h | h | h
      · exact Or.inl (hi.injOn hs hp h)
      · exact Or.inr (Or.inl (hi.injOn hs hq h))
      · exact Or.inr (Or.inr (Or.inl (hi.injOn hs hr h)))
      · exact Or.inr (Or.inr (Or.inr (hi.injOn hs ht h)))
    · rintro (h | h | h | h) <;> rw [h] <;> assumption
  · rcases Fin.eq_self_or_eq_succAbove i k with hk | ⟨k', hk⟩
    · rw [hk]
      rcases hi with ⟨c, hc⟩ | ⟨j, hj, hjS | hjS⟩
      · rw [hc p hp, hc q hq, hc r hr, hc t ht]
      · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
        rw [hjS p hp, hjS q hq, hjS r hr, hjS t ht]
        exact hrel j'
      · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
        rw [hjS p hp, hjS q hq, hjS r hr, hjS t ht, bit_not, bit_not, bit_not, bit_not]
        have h := hrel j'
        unfold delCoord at h
        linarith
    · rw [hk]
      exact hrel k'

/-- **Dichotomy of Lemma 6.** A four-point set `S` either has a three-point section, or it is a
two-dimensional subcube whose complement has a proper exact cover by `n - 2` hyperplanes. -/
theorem four_miss_dichotomy {n : ℕ} (S : Finset (Fin n → Bool)) (hS : S.card = 4) :
    HasThreeSection S ∨ (IsTwoSubcube S ∧ ExactCoverable Sᶜ (n - 2)) := by
  induction n with
  | zero =>
    have hle := Finset.card_le_univ S
    rw [card_cube] at hle
    omega
  | succ n ih =>
    by_cases hred : ∃ i, RedAt S i
    · obtain ⟨i, hi⟩ := hred
      have hcard := hi.card_image
      have hle := Finset.card_le_univ (S.image (delCoord i))
      rw [card_cube, hcard, hS] at hle
      have hn : 2 ≤ n := by
        by_contra hn0
        have h1 : 2 ^ n ≤ 2 := by
          have h0 : n = 0 ∨ n = 1 := by omega
          rcases h0 with h0 | h0 <;> rw [h0] <;> norm_num
        omega
      rcases ih (S.image (delCoord i)) (by omega) with h3 | ⟨hsub, hcov⟩
      · exact Or.inl (HasThreeSection.of_image hi h3)
      · exact Or.inr ⟨IsTwoSubcube.of_image hi hsub, (hi.exactCoverable hcov).mono (by omega)⟩
    · push Not at hred
      obtain ⟨a, t, hat, rfl, ht⟩ := Finset.card_eq_succ.mp hS
      obtain ⟨b, c, d, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_three.mp ht
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hat
      obtain ⟨hab, hac, had⟩ := hat
      obtain ⟨τ, hτ, hU, hV, hW⟩ := exists_frame_of_irreducible a b c d hred
      rcases (frame_base (Nat.succ_pos n) a b c d τ hτ hU hV hW).2 ⟨hab, hac, had, hbc, hbd, hcd⟩
        with ⟨Q, h0, h1, h2, h3⟩ | ⟨hall, hrel⟩
      · left
        refine ⟨Q, a, by simp, h0, fun t ht hne => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with h | h | h | h
        · exact absurd h hne
        · rw [h]; exact h1
        · rw [h]; exact h2
        · rw [h]; exact h3
      · right
        have hcompl : ({a, b, c, d} : Finset (Fin (n + 1) → Bool))ᶜ = ∅ := by
          ext x
          simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
            iff_false, not_not]
          exact hall x
        refine ⟨?_, by rw [hcompl]; exact exactCoverable_empty.mono (Nat.zero_le _)⟩
        rcases hrel with h | h | h
        · refine ⟨a, c, d, b, ?_, h⟩
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> rintro (h' | h' | h' | h') <;> simp [h']
        · refine ⟨a, b, d, c, ?_, h⟩
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> rintro (h' | h' | h' | h') <;> simp [h']
        · exact ⟨a, b, c, d, rfl, h⟩

/-! ## Section 9: Lower Bounds, Lemma 5, Lemma 6, and Theorem 1 -/

/-- An exact cover of `Sᶜ` by `m` hyperplanes forces `2 ^ (n - m) ≤ |S|`. -/
theorem two_pow_sub_le_card {n : ℕ} {S : Finset (Fin n → Bool)} (hS : S.Nonempty)
    {C : List (AffineHyperplane ℝ n)} (hC : IsExactHyperplaneCover C Sᶜ) :
    2 ^ (n - C.length) ≤ S.card := by
  have h := two_pow_le_of_exactCover hS hC
  by_cases hle : C.length ≤ n
  · have h2 : 2 ^ n = 2 ^ C.length * 2 ^ (n - C.length) := by
      rw [← pow_add]
      congr 1
      omega
    rw [h2] at h
    exact Nat.le_of_mul_le_mul_left h (by positivity)
  · have h0 : n - C.length = 0 := by omega
    rw [h0]
    exact hS.card_pos

/-- Missing a single point requires at least `n` hyperplanes (Alon–Füredi). -/
theorem le_length_of_card_eq_one {n : ℕ} {S : Finset (Fin n → Bool)} (h1 : S.card = 1)
    {C : List (AffineHyperplane ℝ n)} (hC : IsExactHyperplaneCover C Sᶜ) : n ≤ C.length := by
  have h := two_pow_sub_le_card (Finset.card_pos.mp (by omega)) hC
  by_contra hcon
  have h2 : 2 ^ 1 ≤ 2 ^ (n - C.length) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- Missing at most three points requires at least `n - 1` hyperplanes. -/
theorem sub_one_le_length_of_card_le_three {n : ℕ} {S : Finset (Fin n → Bool)} (hS : S.Nonempty)
    (h3 : S.card ≤ 3) {C : List (AffineHyperplane ℝ n)} (hC : IsExactHyperplaneCover C Sᶜ) :
    n - 1 ≤ C.length := by
  have h := two_pow_sub_le_card hS hC
  by_contra hcon
  have h2 : 2 ^ 2 ≤ 2 ^ (n - C.length) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- Missing four points requires at least `n - 2` hyperplanes. -/
theorem sub_two_le_length_of_card_eq_four {n : ℕ} {S : Finset (Fin n → Bool)} (h4 : S.card = 4)
    {C : List (AffineHyperplane ℝ n)} (hC : IsExactHyperplaneCover C Sᶜ) : n - 2 ≤ C.length := by
  have h := two_pow_sub_le_card (Finset.card_pos.mp (by omega)) hC
  by_contra hcon
  have h2 : 2 ^ 3 ≤ 2 ^ (n - C.length) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- A three-point section forces at least `n - 1` hyperplanes. -/
theorem sub_one_le_length_of_hasThreeSection {n : ℕ} {S : Finset (Fin n → Bool)}
    (h3 : HasThreeSection S) {C : List (AffineHyperplane ℝ n)}
    (hC : IsExactHyperplaneCover C Sᶜ) : n - 1 ≤ C.length := by
  obtain ⟨Q, s, hs, hQs, hQ⟩ := h3
  have key : ∀ x, x ∈ ({s} : Finset (Fin n → Bool)) ↔ ∀ H ∈ Q :: C, ¬ H.containsBool x := by
    intro x
    rw [Finset.mem_singleton]
    constructor
    · intro hxs H hH
      rw [hxs]
      rcases List.mem_cons.mp hH with hHQ | hH
      · rw [hHQ]
        exact hQs
      · intro hx
        exact (Finset.mem_compl.mp ((hC s).mpr ⟨H, hH, hx⟩)) hs
    · intro hx
      by_contra hne
      have hxS : x ∈ S := by
        by_contra hxS
        obtain ⟨H, hH, hxH⟩ := (hC x).mp (Finset.mem_compl.mpr hxS)
        exact hx H (List.mem_cons_of_mem _ hH) hxH
      exact hx Q List.mem_cons_self (hQ x hxS hne)
  have h := alonFuredi_uncovered_card (Q :: C) {s} key (Finset.singleton_nonempty s)
  rw [Finset.card_singleton, mul_one, List.length_cons] at h
  have h2 : n ≤ C.length + 1 := (Nat.pow_le_pow_iff_right (by norm_num)).mp h
  omega

/-- **Alon–Füredi:** `ec({0, 1}^n \ {s}) = n`. -/
theorem ec_compl_singleton {n : ℕ} (s : Fin n → Bool) : ec ({s} : Finset (Fin n → Bool))ᶜ = n := by
  have hup : ExactCoverable ({s} : Finset (Fin n → Bool))ᶜ n := by
    refine ⟨List.ofFn fun i => coordNeHyp s i, by simp, ?_, fun x => ?_⟩
    · intro H hH
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hH
      exact coordNeHyp_normal_ne_zero s i
    · simp only [Finset.mem_compl, Finset.mem_singleton, List.mem_ofFn', Set.mem_range,
        exists_exists_eq_and, coordNeHyp_containsBool]
      rw [← not_forall, not_iff_not]
      exact funext_iff
  exact le_antisymm (ec_le hup) (le_ec ⟨_, hup⟩ fun C hC => le_length_of_card_eq_one (by simp) hC.2)

/-- **Lemma 5.** If `|S| ∈ {2, 3}`, then `ec({0, 1}^n \ S) = n - 1`.  (The paper assumes
`n ≥ 2`; the statement also holds in the remaining case `n = 1`, `|S| = 2`.) -/
theorem agg21_lemma5 {n : ℕ} (S : Finset (Fin n → Bool)) (hS : S.card = 2 ∨ S.card = 3) :
    ec Sᶜ = n - 1 := by
  have hup := small_miss_upper S (by omega) (by omega)
  refine le_antisymm (ec_le hup) (le_ec ⟨_, hup⟩ fun C hC => ?_)
  exact sub_one_le_length_of_card_le_three (Finset.card_pos.mp (by omega)) (by omega) hC.2

/-- **Lemma 6.** If `|S| = 4`, then `ec({0, 1}^n \ S) = n - 1` if some hyperplane contains
exactly three points of `S`, and `ec({0, 1}^n \ S) = n - 2` otherwise. -/
theorem agg21_lemma6 {n : ℕ} (S : Finset (Fin n → Bool)) (hS : S.card = 4) :
    (HasThreeSection S → ec Sᶜ = n - 1) ∧ (¬ HasThreeSection S → ec Sᶜ = n - 2) := by
  have hup := small_miss_upper S (by omega) (by omega)
  refine ⟨fun h3 => ?_, fun h3 => ?_⟩
  · exact le_antisymm (ec_le hup)
      (le_ec ⟨_, hup⟩ fun C hC => sub_one_le_length_of_hasThreeSection h3 hC.2)
  · rcases four_miss_dichotomy S hS with h | ⟨_, hcov⟩
    · exact absurd h h3
    · exact le_antisymm (ec_le hcov)
        (le_ec ⟨_, hcov⟩ fun C hC => sub_two_le_length_of_card_eq_four hS hC.2)

/-- Four listed elements of a `4`-element set are pairwise distinct. -/
theorem four_distinct {α : Type*} [DecidableEq α] {p q r t : α}
    (h : ({p, q, r, t} : Finset α).card = 4) :
    p ≠ q ∧ p ≠ r ∧ p ≠ t ∧ q ≠ r ∧ q ≠ t ∧ r ≠ t := by
  have key : ∀ a b c : α, ({p, q, r, t} : Finset α) ⊆ {a, b, c} → False := by
    intro a b c hsub
    have := (Finset.card_le_card hsub).trans Finset.card_le_three
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq
  · exact key q r t (by intro x; simp only [Finset.mem_insert, Finset.mem_singleton, heq]; tauto)
  · exact key q r t (by intro x; simp only [Finset.mem_insert, Finset.mem_singleton, heq]; tauto)
  · exact key q r t (by intro x; simp only [Finset.mem_insert, Finset.mem_singleton, heq]; tauto)
  · exact key p r t (by intro x; simp only [Finset.mem_insert, Finset.mem_singleton, heq]; tauto)
  · exact key p r t (by intro x; simp only [Finset.mem_insert, Finset.mem_singleton, heq]; tauto)
  · exact key p q t (by intro x; simp only [Finset.mem_insert, Finset.mem_singleton, heq]; tauto)

/-- A hyperplane containing three points of a parallelogram contains the fourth. -/
theorem IsTwoSubcube.not_hasThreeSection {n : ℕ} {S : Finset (Fin n → Bool)} (hS : S.card = 4)
    (h : IsTwoSubcube S) : ¬ HasThreeSection S := by
  rintro ⟨Q, s, hs, hQs, hQ⟩
  obtain ⟨p, q, r, t, rfl, hrel⟩ := h
  obtain ⟨hpq, hpr, hpt, hqr, hqt, hrt⟩ := four_distinct hS
  have hlin : Q.evalBool p + Q.evalBool t = Q.evalBool q + Q.evalBool r := by
    simp only [evalBool_eq_sum_bit, ← Finset.sum_add_distrib, ← mul_add, hrel]
  have hmem : ∀ x, x ∈ ({p, q, r, t} : Finset (Fin n → Bool)) → x ≠ s → Q.evalBool x = Q.offset :=
    fun x hx hne => hQ x hx hne
  unfold AffineHyperplane.containsBool at hQs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · have h1 := hmem q (by simp) (Ne.symm hpq)
    have h2 := hmem r (by simp) (Ne.symm hpr)
    have h3 := hmem t (by simp) (Ne.symm hpt)
    exact hQs (by linarith)
  · have h1 := hmem p (by simp) hpq
    have h2 := hmem r (by simp) (Ne.symm hqr)
    have h3 := hmem t (by simp) (Ne.symm hqt)
    exact hQs (by linarith)
  · have h1 := hmem p (by simp) hpr
    have h2 := hmem q (by simp) hqr
    have h3 := hmem t (by simp) (Ne.symm hrt)
    exact hQs (by linarith)
  · have h1 := hmem p (by simp) hpt
    have h2 := hmem q (by simp) hqt
    have h3 := hmem r (by simp) hrt
    exact hQs (by linarith)

/-- For four points: a three-point section exists iff the points do not form a subcube. -/
theorem hasThreeSection_iff_not_isTwoSubcube {n : ℕ} {S : Finset (Fin n → Bool)}
    (hS : S.card = 4) : HasThreeSection S ↔ ¬ IsTwoSubcube S := by
  constructor
  · exact fun h3 hsub => hsub.not_hasThreeSection hS h3
  · intro hsub
    rcases four_miss_dichotomy S hS with h | ⟨h, _⟩
    · exact h
    · exact absurd h hsub

/-- Four cube points need `n ≥ 2`. -/
theorem two_le_of_card_eq_four {n : ℕ} {S : Finset (Fin n → Bool)} (hS : S.card = 4) : 2 ≤ n := by
  have hle := Finset.card_le_univ S
  rw [card_cube, hS] at hle
  by_contra hn0
  have h1 : 2 ^ n ≤ 2 := by
    have h0 : n = 0 ∨ n = 1 := by omega
    rcases h0 with h0 | h0 <;> rw [h0] <;> norm_num
  omega

/-- **Section 4 remark:** the `4`-sets with `ec = n - 2` are exactly the `2`-dimensional subcubes. -/
theorem ec_eq_sub_two_iff_isTwoSubcube {n : ℕ} {S : Finset (Fin n → Bool)} (hS : S.card = 4) :
    ec Sᶜ = n - 2 ↔ IsTwoSubcube S := by
  have hn := two_le_of_card_eq_four hS
  have h6 := agg21_lemma6 S hS
  constructor
  · intro hec
    by_contra hsub
    have h3 := (hasThreeSection_iff_not_isTwoSubcube hS).mpr hsub
    have := h6.1 h3
    omega
  · intro hsub
    exact h6.2 (hsub.not_hasThreeSection hS)

/-- The three-point-section condition is the paper's `|Q ∩ S| = 3`. -/
theorem hasThreeSection_iff_card_filter {n : ℕ} {S : Finset (Fin n → Bool)} (hS : S.card = 4) :
    HasThreeSection S ↔
      ∃ Q : AffineHyperplane ℝ n, (S.filter fun s => Q.containsBool s).card = 3 := by
  constructor
  · rintro ⟨Q, s, hs, hQs, hQ⟩
    refine ⟨Q, ?_⟩
    have : (S.filter fun s => Q.containsBool s) = S.erase s := by
      ext x
      rw [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hx, hQx⟩
        exact ⟨fun h => hQs (h ▸ hQx), hx⟩
      · rintro ⟨hne, hx⟩
        exact ⟨hx, hQ x hx hne⟩
    rw [this, Finset.card_erase_of_mem hs, hS]
  · rintro ⟨Q, hQ⟩
    have hsum := Finset.card_filter_add_card_filter_not (s := S) (fun s => Q.containsBool s)
    have h1 : (S.filter fun s => ¬ Q.containsBool s).card = 1 := by omega
    obtain ⟨s, hs⟩ := Finset.card_eq_one.mp h1
    have hs' : s ∈ S.filter fun s => ¬ Q.containsBool s := by rw [hs]; exact Finset.mem_singleton_self s
    rw [Finset.mem_filter] at hs'
    refine ⟨Q, s, hs'.1, hs'.2, fun t ht hne => ?_⟩
    by_contra hQt
    have : t ∈ S.filter fun s => ¬ Q.containsBool s := Finset.mem_filter.mpr ⟨ht, hQt⟩
    rw [hs, Finset.mem_singleton] at this
    exact hne this

/-- **Theorem 1.** For `S ⊆ {0, 1}^n`: if `|S| ∈ {2, 3}` then `ec({0, 1}^n \ S) = n - 1`; if
`|S| = 4` then `ec({0, 1}^n \ S) = n - 1` when some hyperplane contains exactly three points of
`S`, and `ec({0, 1}^n \ S) = n - 2` otherwise. -/
theorem agg21_theorem1 {n : ℕ} (S : Finset (Fin n → Bool)) :
    ((S.card = 2 ∨ S.card = 3) → ec Sᶜ = n - 1) ∧
    (S.card = 4 → (HasThreeSection S → ec Sᶜ = n - 1) ∧ (¬ HasThreeSection S → ec Sᶜ = n - 2)) :=
  ⟨agg21_lemma5 S, agg21_lemma6 S⟩

/-! ## Section 10: `ec(n, k)`, `ec(n)`, and the Whole Cube -/

/-- `ec(n, k)`: the largest exact cover number of a complement of a `k`-point set. -/
noncomputable def ecK (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun S : Finset (Fin n → Bool) => S.card = k).sup fun S => ec Sᶜ

/-- `ec(n)`: the largest exact cover number of a subset of the cube. -/
noncomputable def ecN (n : ℕ) : ℕ := (Finset.univ : Finset (Finset (Fin n → Bool))).sup ec

/-- Each `ec(Sᶜ)` is at most `ec(n, |S|)`. -/
theorem ec_compl_le_ecK {n : ℕ} (S : Finset (Fin n → Bool)) : ec Sᶜ ≤ ecK n S.card :=
  Finset.le_sup (f := fun S : Finset (Fin n → Bool) => ec Sᶜ) (by simp)

/-- Each `ec(B)` is at most `ec(n)`. -/
theorem ec_le_ecN {n : ℕ} (B : Finset (Fin n → Bool)) : ec B ≤ ecN n :=
  Finset.le_sup (f := ec) (Finset.mem_univ B)

/-- `ec(n, k) ≤ ec(n)`. -/
theorem ecK_le_ecN (n k : ℕ) : ecK n k ≤ ecN n :=
  Finset.sup_le fun _ _ => ec_le_ecN _

/-- Upper bounds on every `k`-point complement bound `ec(n, k)`. -/
theorem ecK_le {n k m : ℕ} (h : ∀ S : Finset (Fin n → Bool), S.card = k → ec Sᶜ ≤ m) :
    ecK n k ≤ m :=
  Finset.sup_le fun S hS => h S (by simpa using hS)

/-- A `k`-point subset of the cube exists whenever `k ≤ 2 ^ n`. -/
theorem exists_card_eq {n k : ℕ} (hk : k ≤ 2 ^ n) : ∃ S : Finset (Fin n → Bool), S.card = k := by
  have h : k ≤ (Finset.univ : Finset (Fin n → Bool)).card := by
    rw [Finset.card_univ, card_cube]
    exact hk
  obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq h
  exact ⟨S, hS⟩

/-- The complement of a nonempty set always has a proper exact cover. -/
theorem exists_exactCoverable_compl {n : ℕ} {S : Finset (Fin n → Bool)} (hS : S.Nonempty) :
    ∃ m, ExactCoverable Sᶜ m := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    obtain ⟨s, hs⟩ := hS
    have : Sᶜ = ∅ := by
      ext x
      simp only [Finset.mem_compl, Finset.notMem_empty, iff_false, not_not]
      rwa [Subsingleton.elim x s]
    exact ⟨0, this ▸ exactCoverable_empty⟩
  · exact ⟨_, exactCoverable_card hpos _⟩

/-- For `n ≥ 1`, `ec(B)` hyperplanes suffice for every `B`. -/
theorem exactCoverable_ec_of_pos {n : ℕ} (hn : 0 < n) (B : Finset (Fin n → Bool)) :
    ExactCoverable B (ec B) :=
  exactCoverable_ec ⟨_, exactCoverable_card hn B⟩

/-- **Introduction:** two hyperplanes are needed and suffice for the whole cube. -/
theorem ec_univ {n : ℕ} (hn : 0 < n) : ec (Finset.univ : Finset (Fin n → Bool)) = 2 := by
  have hup : ExactCoverable (Finset.univ : Finset (Fin n → Bool)) 2 := by
    refine ⟨[coordNeHyp (fun _ => false) ⟨0, hn⟩, coordNeHyp (fun _ => true) ⟨0, hn⟩], le_refl _,
      ?_, fun x => ?_⟩
    · intro H hH
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
      rcases hH with rfl | rfl <;> exact coordNeHyp_normal_ne_zero _ _
    · simp only [Finset.mem_univ, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, coordNeHyp_containsBool, true_iff]
      cases x ⟨0, hn⟩ <;> simp
  refine le_antisymm (ec_le hup) (le_ec ⟨_, hup⟩ fun C hC => ?_)
  by_contra hcon
  have hlen : C.length = 0 ∨ C.length = 1 := by omega
  rcases hlen with h0 | h1
  · have hnil : C = [] := List.length_eq_zero_iff.mp h0
    have := (hC.2 (fun _ => false)).mp (Finset.mem_univ _)
    rw [hnil] at this
    simp at this
  · obtain ⟨H, rfl⟩ := List.length_eq_one_iff.mp h1
    have hall : ∀ x, H.containsBool x := by
      intro x
      have := (hC.2 x).mp (Finset.mem_univ _)
      simpa using this
    have h0 : H.offset = 0 := by
      have := hall (fun _ => false)
      unfold AffineHyperplane.containsBool at this
      rw [evalBool_eq_sum_bit] at this
      simpa using this.symm
    apply hC.1 H List.mem_cons_self
    funext i
    have := hall (fun j => decide (j = i))
    unfold AffineHyperplane.containsBool at this
    rw [evalBool_eq_sum_bit, h0, Finset.sum_eq_single i] at this
    · simpa using this
    · intro j _ hj
      simp [hj]
    · intro h
      exact absurd (Finset.mem_univ i) h

end PNP.AGG21ExactHyperplaneSmallMissCore
