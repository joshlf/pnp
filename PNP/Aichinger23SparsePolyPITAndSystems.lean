/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Powerset
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.FieldTheory.Finite.Basic
import PNP.Aichinger23AbsorbingSparsityCore

/-!
# Aichinger-Gruenbacher-Hametner (2023): Sparse Polynomial PIT and Polynomial Systems

This module formalizes Sections 3, 4, 7.1, and 7.2 of Erhard Aichinger, Simon Gruenbacher, and
Paul Hametner, *Zero Testing and Equation Solving for Sparse Polynomials on Rectangular Domains*
(`arXiv:2305.19669v1`, Finite Fields and Their Applications 95 (2024), 102379),
using strictly `0`-Real integer arithmetic and building directly on
`PNP.Aichinger23AbsorbingSparsityCore`:

1. **Discrete Ratio Logarithm (`floorLogRatio`):**
   Computes the exact integer floor `floor(log_{r/(r-1)}(M))` in pure `Nat` using a verified
   Bernoulli fuel bound `M * (r - 1)`, proving the universal equivalence
   `r ^ d <= (r - 1) ^ d * M <-> d <= floorLogRatio r M`.
2. **Hamming Balls, Exact Volume, and Elementary Upper Bound:**
   Defines `hammingDist`, `hammingVol`, and `hammingBall`, proves `(hammingBall S b k).card =
   hammingVol S.card N k`, and establishes `hammingVol s N k <= (N * s) ^ k` via the binomial
   expansion of `(N * (s - 1) + N) ^ k` (omitting real coding-theory entropy).
3. **Nonzero Density Theorems (Theorem 3.1, Corollary 3.2, Theorem 3.3):**
   Proves Theorem 3.1 over torsion units `Tor(K)` of an integral domain `K` (and in general
   exponent-bounded form), Corollary 3.2 covering density `s ^ N <= |W| * Vol_s(N, k)` and
   `s ^ N <= |W| * (N * s) ^ k`, and Theorem 3.3 binary hypercube density
   `2 ^ N <= |W| * 2 ^ (floorLogRatio r (M(p)))`.
4. **Black-Box Deterministic Sparse PIT (Corollary 4.1):**
   Constructs `sparseHittingSet` and `blackBoxZeroTest` over any finite field `F` with `q > 2`
   and any nonempty nonzero carrier `S` (`S.Nonempty`, `0 not in S`), certifying exact zero-testing
   correctness and evaluation bound `<= max 1 (N.choose k) * |S| ^ k`.
5. **Sparse Polynomial Systems (Theorem 7.1, Corollary 7.2, and Schauz-Brink Contrast):**
   Proves the `0`-Real integer power inequality
   `(q - 1) ^ k <= (q - 2) ^ k * 2 ^ (r + (q - 1) * sum m_i)` for systems `f_1 = ... = f_r = 0`
   over finite fields (`q > 2`), deduces Corollary 7.2 (non-uniqueness of solutions in rectangular
   boxes with `|A_i| > 1`), and instantiates the `F_3` high-degree binomial contrast beating
   Schauz-Brink whenever `N > 3 * r`.
-/

set_option autoImplicit false

namespace PNP.Aichinger23SparsePolyPITAndSystems

open PNP.Aichinger23AbsorbingSparsityCore

/-! ## Section 1: Discrete Ratio Logarithm `floorLogRatio` -/

-- Downward search helper for `floorLogRatio r M`.
private def floorLogRatioAux (r M : Nat) : Nat -> Nat
  | 0 => 0
  | k + 1 =>
      if r ^ (k + 1) <= (r - 1) ^ (k + 1) * M then k + 1 else floorLogRatioAux r M k

/-- Exact computable integer floor `floor(log_{r/(r-1)}(M))` for `r >= 2` and `M >= 1`,
searching downward from the Bernoulli fuel bound `M * (r - 1)`. -/
def floorLogRatio (r M : Nat) : Nat :=
  floorLogRatioAux r M (M * (r - 1))

-- Pure `Nat` Bernoulli inequality: `(r - 1)^k * (k + (r - 1)) <= r^k * (r - 1)` for `r >= 2`.
private lemma bernoulli_nat_ratio {r : Nat} (hr : 2 <= r) (k : Nat) :
    (r - 1) ^ k * (k + (r - 1)) <= r ^ k * (r - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hpow_le : (r - 1) ^ k <= r ^ k := Nat.pow_le_pow_left (by omega) k
      have hr_eq : (r - 1) + 1 = r := by omega
      calc
        (r - 1) ^ (k + 1) * (k + 1 + (r - 1))
          = (r - 1) * ((r - 1) ^ k * (k + (r - 1))) + (r - 1) ^ k * (r - 1) := by rw [pow_succ]; ring
        _ <= (r - 1) * (r ^ k * (r - 1)) + r ^ k * (r - 1) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.mul_le_mul_right _ hpow_le)
        _ = (r ^ k * ((r - 1) + 1)) * (r - 1) := by ring
        _ = r ^ (k + 1) * (r - 1) := by rw [hr_eq, pow_succ]

-- At the Bernoulli fuel bound `k = M * (r - 1)`, `(r - 1)^k * M < r^k` strictly.
private lemma pow_ratio_gt_of_fuel {r M : Nat} (hr : 2 <= r) :
    (r - 1) ^ (M * (r - 1)) * M < r ^ (M * (r - 1)) := by
  have hpow_pos : 0 < (r - 1) ^ (M * (r - 1)) := Nat.pow_pos (by omega)
  have hlt1 : (r - 1) ^ (M * (r - 1)) * (M * (r - 1)) <
      (r - 1) ^ (M * (r - 1)) * (M * (r - 1) + (r - 1)) :=
    Nat.mul_lt_mul_of_pos_left (by omega) hpow_pos
  have hlt2 : ((r - 1) ^ (M * (r - 1)) * M) * (r - 1) < r ^ (M * (r - 1)) * (r - 1) := by
    calc
      ((r - 1) ^ (M * (r - 1)) * M) * (r - 1)
        = (r - 1) ^ (M * (r - 1)) * (M * (r - 1)) := by ring
      _ < (r - 1) ^ (M * (r - 1)) * (M * (r - 1) + (r - 1)) := hlt1
      _ <= r ^ (M * (r - 1)) * (r - 1) := bernoulli_nat_ratio hr (M * (r - 1))
  exact Nat.lt_of_mul_lt_mul_right hlt2

-- Ratio monotonicity: if `d1 <= d2` and `r^d2 <= (r - 1)^d2 * M`, then `r^d1 <= (r - 1)^d1 * M`.
private lemma ratio_pow_downward {r M d1 d2 : Nat} (hr : 2 <= r)
    (hle : d1 <= d2) (h2 : r ^ d2 <= (r - 1) ^ d2 * M) :
    r ^ d1 <= (r - 1) ^ d1 * M := by
  have hsub : d1 + (d2 - d1) = d2 := Nat.add_sub_of_le hle
  have hpow_le : (r - 1) ^ (d2 - d1) <= r ^ (d2 - d1) := Nat.pow_le_pow_left (by omega) _
  have hpos : 0 < (r - 1) ^ (d2 - d1) := Nat.pow_pos (by omega)
  have hpow_d2 : (r - 1) ^ d2 = (r - 1) ^ d1 * (r - 1) ^ (d2 - d1) := by
    symm
    rw [<- pow_add, hsub]
  have hmul : r ^ d1 * (r - 1) ^ (d2 - d1) <= ((r - 1) ^ d1 * M) * (r - 1) ^ (d2 - d1) := by
    calc
      r ^ d1 * (r - 1) ^ (d2 - d1)
        <= r ^ d1 * r ^ (d2 - d1) := Nat.mul_le_mul_left _ hpow_le
      _ = r ^ d2 := by rw [<- pow_add, hsub]
      _ <= (r - 1) ^ d2 * M := h2
      _ = (r - 1) ^ d1 * (r - 1) ^ (d2 - d1) * M := by rw [hpow_d2]
      _ = ((r - 1) ^ d1 * M) * (r - 1) ^ (d2 - d1) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hpos

private lemma floorLogRatioAux_spec_le {r M : Nat} (hM : 1 <= M) (n : Nat) :
    r ^ floorLogRatioAux r M n <= (r - 1) ^ floorLogRatioAux r M n * M := by
  induction n with
  | zero =>
      simp [floorLogRatioAux, hM]
  | succ n ih =>
      unfold floorLogRatioAux
      by_cases hcond : r ^ (n + 1) <= (r - 1) ^ (n + 1) * M
      . simp [hcond]
      . simp [hcond, ih]

private lemma floorLogRatioAux_ge_of_le {r M : Nat} (n d : Nat)
    (hdn : d <= n) (hcond : r ^ d <= (r - 1) ^ d * M) :
    d <= floorLogRatioAux r M n := by
  induction n with
  | zero =>
      have hd0 : d = 0 := by omega
      simp [hd0, floorLogRatioAux]
  | succ n ih =>
      unfold floorLogRatioAux
      by_cases htop : r ^ (n + 1) <= (r - 1) ^ (n + 1) * M
      . simp [htop, hdn]
      . simp only [htop, ite_false]
        have hd_ne : Ne d (n + 1) := by
          intro hEq
          rw [hEq] at hcond
          exact htop hcond
        have hd_le_n : d <= n := by omega
        exact ih hd_le_n

/-- Lower tightness of `floorLogRatio`: `r ^ floorLogRatio r M <= (r - 1) ^ floorLogRatio r M * M`
whenever `1 <= M`. -/
theorem floorLogRatio_le_spec {r M : Nat} (hM : 1 <= M) :
    r ^ floorLogRatio r M <= (r - 1) ^ floorLogRatio r M * M :=
  floorLogRatioAux_spec_le hM (M * (r - 1))

/-- Universal `0`-Real characterization of `floorLogRatio`: for `2 <= r` and `1 <= M`,
`r ^ d <= (r - 1) ^ d * M` holds if and only if `d <= floorLogRatio r M`. -/
theorem le_floorLogRatio_iff {r M d : Nat} (hr : 2 <= r) (hM : 1 <= M) :
    r ^ d <= (r - 1) ^ d * M <-> d <= floorLogRatio r M := by
  constructor
  . intro hcond
    have hlt_fuel : d < M * (r - 1) := by
      by_contra hge
      have hle : M * (r - 1) <= d := Nat.le_of_not_lt hge
      have hfuel_le := ratio_pow_downward hr hle hcond
      have hfuel_gt := pow_ratio_gt_of_fuel (M := M) hr
      omega
    exact floorLogRatioAux_ge_of_le (M * (r - 1)) d (Nat.le_of_lt hlt_fuel) hcond
  . intro hd
    exact ratio_pow_downward hr hd (floorLogRatio_le_spec hM)

/-- Upper tightness of `floorLogRatio`: `(r - 1) ^ (k + 1) * M < r ^ (k + 1)` at
`k = floorLogRatio r M`. -/
theorem floorLogRatio_succ_gt {r M : Nat} (hr : 2 <= r) (hM : 1 <= M) :
    (r - 1) ^ (floorLogRatio r M + 1) * M < r ^ (floorLogRatio r M + 1) := by
  by_contra hge
  have hle : r ^ (floorLogRatio r M + 1) <= (r - 1) ^ (floorLogRatio r M + 1) * M :=
    Nat.le_of_not_lt hge
  have hbad := (le_floorLogRatio_iff hr hM).mp hle
  omega

/-- Monotonicity of `floorLogRatio` in the sparsity bound `M`. -/
theorem floorLogRatio_mono {r M1 M2 : Nat} (hr : 2 <= r) (hM1 : 1 <= M1) (hle : M1 <= M2) :
    floorLogRatio r M1 <= floorLogRatio r M2 := by
  have hM2 : 1 <= M2 := le_trans hM1 hle
  apply (le_floorLogRatio_iff hr hM2).mp
  exact le_trans (floorLogRatio_le_spec hM1) (Nat.mul_le_mul_left _ hle)

/-- For `M = 1` and `r >= 2`, `floorLogRatio r 1 = 0`. -/
theorem floorLogRatio_one {r : Nat} (hr : 2 <= r) : floorLogRatio r 1 = 0 := by
  have hlt : (r - 1) ^ 1 * 1 < r ^ 1 := by
    simp
    omega
  have hle : floorLogRatio r 1 <= 0 := by
    by_contra hpos
    have h1 : 1 <= floorLogRatio r 1 := by omega
    have hcond := (le_floorLogRatio_iff hr (le_refl 1)).mpr h1
    omega
  omega

/-! ## Section 2: Hamming Distance, Hamming Balls, and Volume Bounds -/

/-- Hamming distance `d_H(a, b) = #{i : Fin N | a i != b i}` between two `N`-tuples. -/
def hammingDist {Elem : Type*} [DecidableEq Elem] {N : Nat} (a b : Fin N -> Elem) : Nat :=
  (Finset.univ.filter (fun i : Fin N => Ne (a i) (b i))).card

/-- Hamming distance from a tuple to itself is `0`. -/
theorem hammingDist_self {Elem : Type*} [DecidableEq Elem] {N : Nat} (a : Fin N -> Elem) :
    hammingDist a a = 0 := by
  simp [hammingDist]

/-- Hamming distance is symmetric. -/
theorem hammingDist_comm {Elem : Type*} [DecidableEq Elem] {N : Nat} (a b : Fin N -> Elem) :
    hammingDist a b = hammingDist b a := by
  unfold hammingDist
  congr 1
  ext i
  simp [ne_comm]

/-- Hamming distance is `0` if and only if the two tuples are equal. -/
theorem hammingDist_eq_zero_iff {Elem : Type*} [DecidableEq Elem] {N : Nat}
    (a b : Fin N -> Elem) : hammingDist a b = 0 <-> a = b := by
  unfold hammingDist
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  . intro h
    funext i
    by_contra hne
    exact h (Finset.mem_univ i) hne
  . intro h i _
    rw [h]
    exact fun hne => hne rfl

/-- Hamming distance in `Fin N` never exceeds `N`. -/
theorem hammingDist_le {Elem : Type*} [DecidableEq Elem] {N : Nat} (a b : Fin N -> Elem) :
    hammingDist a b <= N := by
  unfold hammingDist
  have hle := Finset.card_filter_le Finset.univ (fun i : Fin N => Ne (a i) (b i))
  simpa using hle

/-- Coding-theory Hamming ball volume `Vol_s(N, k) = sum_{i=0}^k C(N, i) * (s - 1)^i`. -/
def hammingVol (s N k : Nat) : Nat :=
  Finset.sum (Finset.range (k + 1)) (fun i => N.choose i * (s - 1) ^ i)

/-- The discrete Hamming ball `B(b, k) = {a in S^N | d_H(a, b) <= k}` inside `S^N`. -/
def hammingBall {Elem : Type*} [DecidableEq Elem] {N : Nat}
    (S : Finset Elem) (b : Fin N -> Elem) (k : Nat) : Finset (Fin N -> Elem) :=
  (Fintype.piFinset (fun _ : Fin N => S)).filter (fun a => hammingDist a b <= k)

-- Fiber cardinality of tuples in `S^N` whose disagreement positions with `b` equal `T`.
private lemma card_fiber_diffSet {Elem : Type*} [DecidableEq Elem] {N : Nat}
    (S : Finset Elem) (b : Fin N -> Elem) (hb : InRectBox (fun _ => S) b)
    (T : Finset (Fin N)) :
    ((Fintype.piFinset (fun _ : Fin N => S)).filter
      (fun a => Finset.univ.filter (fun j : Fin N => Ne (a j) (b j)) = T)).card =
      (S.card - 1) ^ T.card := by
  let boxT : Fin N -> Finset Elem :=
    fun j => if Membership.mem T j then S.erase (b j) else ({b j} : Finset Elem)
  have heq :
      (Fintype.piFinset (fun _ : Fin N => S)).filter
        (fun a => Finset.univ.filter (fun j : Fin N => Ne (a j) (b j)) = T) =
      Fintype.piFinset boxT := by
    ext a; simp only [Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    . intro hPair j; dsimp [boxT]
      by_cases hj : Membership.mem T j
      . simp only [hj, ite_true]
        apply Finset.mem_erase.mpr; refine And.intro ?_ (hPair.1 j)
        have hm : Membership.mem (Finset.univ.filter (fun i : Fin N => Ne (a i) (b i))) j := by
          rw [hPair.2]; exact hj
        exact (Finset.mem_filter.mp hm).2
      . simp only [hj, ite_false]; apply Finset.mem_singleton.mpr; by_contra hne
        have hm : Membership.mem (Finset.univ.filter (fun i : Fin N => Ne (a i) (b i))) j :=
          Finset.mem_filter.mpr (And.intro (Finset.mem_univ j) hne)
        rw [hPair.2] at hm; exact hj hm
    . intro hbox
      refine And.intro (fun j => ?_) ?_
      . have hj := hbox j; dsimp [boxT] at hj
        by_cases hTj : Membership.mem T j
        . simp only [hTj, ite_true] at hj; exact Finset.erase_subset (b j) S hj
        . simp only [hTj, ite_false] at hj; rw [Finset.mem_singleton.mp hj]; exact hb j
      . ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hj := hbox j; dsimp [boxT] at hj
        constructor
        . intro hne; by_contra hnotT; simp only [hnotT, ite_false] at hj
          exact hne (Finset.mem_singleton.mp hj)
        . intro hTj; simp only [hTj, ite_true] at hj; exact (Finset.mem_erase.mp hj).1
  rw [heq, Fintype.card_piFinset]
  have hprod : Finset.prod Finset.univ (fun j : Fin N => (boxT j).card) =
      Finset.prod Finset.univ (fun j : Fin N => if Membership.mem T j then S.card - 1 else 1) := by
    apply Finset.prod_congr rfl; intro j _; dsimp [boxT]
    by_cases hTj : Membership.mem T j
    . simp only [hTj, ite_true]; exact Finset.card_erase_of_mem (hb j)
    . simp only [hTj, ite_false]; exact Finset.card_singleton (b j)
  rw [hprod, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hfilt : Finset.univ.filter (fun j : Fin N => Membership.mem T j) = T := by ext j; simp
  rw [hfilt]

-- Exact cardinality of the Hamming sphere `{a in S^N | d_H(a, b) = i}`.
private lemma card_hammingSphere {Elem : Type*} [DecidableEq Elem] {N : Nat}
    (S : Finset Elem) (b : Fin N -> Elem) (hb : InRectBox (fun _ => S) b) (i : Nat) :
    ((Fintype.piFinset (fun _ : Fin N => S)).filter (fun a => hammingDist a b = i)).card =
      N.choose i * (S.card - 1) ^ i := by
  let f : (Fin N -> Elem) -> Finset (Fin N) :=
    fun a => Finset.univ.filter (fun j : Fin N => Ne (a j) (b j))
  have hmaps : forall a : Fin N -> Elem,
      Membership.mem ((Fintype.piFinset (fun _ : Fin N => S)).filter
        (fun a => hammingDist a b = i)) a ->
      Membership.mem (Finset.powersetCard i (Finset.univ : Finset (Fin N))) (f a) := by
    intro a ha
    exact Finset.mem_powersetCard.mpr (And.intro (Finset.subset_univ _) (Finset.mem_filter.mp ha).2)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hsum :
      Finset.sum (Finset.powersetCard i (Finset.univ : Finset (Fin N)))
        (fun T => (((Fintype.piFinset (fun _ : Fin N => S)).filter
          (fun a => hammingDist a b = i)).filter (fun a => f a = T)).card) =
      Finset.sum (Finset.powersetCard i (Finset.univ : Finset (Fin N)))
        (fun _ => (S.card - 1) ^ i) := by
    apply Finset.sum_congr rfl; intro T hT
    have hTcard : T.card = i := (Finset.mem_powersetCard.mp hT).2
    have hfilt :
        ((Fintype.piFinset (fun _ : Fin N => S)).filter
          (fun a => hammingDist a b = i)).filter (fun a => f a = T) =
        (Fintype.piFinset (fun _ : Fin N => S)).filter (fun a => f a = T) := by
      ext a; simp only [Finset.mem_filter]
      exact Iff.intro (fun h => And.intro h.1.1 h.2)
        (fun h => And.intro (And.intro h.1 (by unfold hammingDist; change (f a).card = i; rw [h.2, hTcard])) h.2)
    rw [hfilt, card_fiber_diffSet S b hb T, hTcard]
  rw [hsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

/-- Exact Hamming ball cardinality: for any `b in S^N`, `(hammingBall S b k).card =
hammingVol S.card N k`. -/
theorem hammingBall_card {Elem : Type*} [DecidableEq Elem] {N : Nat}
    (S : Finset Elem) (b : Fin N -> Elem) (hb : InRectBox (fun _ => S) b) (k : Nat) :
    (hammingBall S b k).card = hammingVol S.card N k := by
  unfold hammingBall hammingVol
  have hmaps : forall a : Fin N -> Elem,
      Membership.mem ((Fintype.piFinset (fun _ : Fin N => S)).filter
        (fun a => hammingDist a b <= k)) a ->
      Membership.mem (Finset.range (k + 1)) (hammingDist a b) := by
    intro a ha; apply Finset.mem_range.mpr; have := (Finset.mem_filter.mp ha).2; omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl; intro i hi
  have hle : i <= k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hfilt :
      ((Fintype.piFinset (fun _ : Fin N => S)).filter
        (fun a => hammingDist a b <= k)).filter (fun a => hammingDist a b = i) =
      (Fintype.piFinset (fun _ : Fin N => S)).filter (fun a => hammingDist a b = i) := by
    ext a; simp only [Finset.mem_filter]
    exact Iff.intro (fun h => And.intro h.1.1 h.2)
      (fun h => And.intro (And.intro h.1 (by rw [h.2]; exact hle)) h.2)
  rw [hfilt, card_hammingSphere S b hb i]

-- Monotonicity of `Finset.prod` on `Nat`.
private lemma nat_prod_le_prod {Idx : Type*} (s : Finset Idx) (f g : Idx -> Nat)
    (h : forall i : Idx, Membership.mem s i -> f i <= g i) :
    Finset.prod s f <= Finset.prod s g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact Nat.mul_le_mul (h a (Finset.mem_insert_self a s))
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

-- Elementary binomial upper bound `C(N, i) <= N ^ i`.
private lemma choose_le_pow_nat (N i : Nat) : N.choose i <= N ^ i := by
  induction N generalizing i with
  | zero =>
      cases i with
      | zero => simp
      | succ i => simp
  | succ N ih =>
      cases i with
      | zero => simp
      | succ i =>
          rw [Nat.choose_succ_succ]
          calc
            N.choose i + N.choose (i + 1)
              <= N ^ i + N ^ (i + 1) := Nat.add_le_add (ih i) (ih (i + 1))
            _ = (N + 1) * N ^ i := by rw [pow_succ]; ring
            _ <= (N + 1) * (N + 1) ^ i :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ N) i)
            _ = (N + 1) ^ (i + 1) := by rw [pow_succ, mul_comm]

/-- Elementary upper bound on Hamming ball volume (Proof of Corollary 3.2):
`hammingVol s N k <= (N * s) ^ k` for all `N >= 1`, `s >= 1`, `k : Nat`. -/
theorem hammingVol_le_mul_pow {s N k : Nat} (hN : 1 <= N) (hs : 1 <= s) :
    hammingVol s N k <= (N * s) ^ k := by
  unfold hammingVol
  have hns : N * s = N * (s - 1) + N := by
    calc
      N * s = N * ((s - 1) + 1) := by congr 1; omega
      _ = N * (s - 1) + N := by ring
  rw [hns, add_pow]
  apply Finset.sum_le_sum
  intro i hi
  have hik : i <= k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hch_pos : 1 <= k.choose i := Nat.choose_pos hik
  have hN_pow_pos : 1 <= N ^ (k - i) := Nat.one_le_pow (k - i) N hN
  calc
    N.choose i * (s - 1) ^ i
      <= N ^ i * (s - 1) ^ i := Nat.mul_le_mul_right _ (choose_le_pow_nat N i)
    _ = (N * (s - 1)) ^ i := (mul_pow N (s - 1) i).symm
    _ <= (N * (s - 1)) ^ i * N ^ (k - i) := Nat.le_mul_of_pos_right _ hN_pow_pos
    _ <= (N * (s - 1)) ^ i * N ^ (k - i) * k.choose i := Nat.le_mul_of_pos_right _ hch_pos

/-! ## Section 3: Theorem 3.1, Corollary 3.2, and Theorem 3.3 -/

-- Monotonicity of `r_m / (r_m - 1) >= r / (r - 1)` in pure `Nat`:
-- `r * (d - 1) <= d * (r - 1)` whenever `2 <= d <= r`.
private lemma ratio_factor_mono {d r : Nat} (hd : 2 <= d) (hdr : d <= r) :
    r * (d - 1) <= d * (r - 1) := by
  have h1 : r * (d - 1) + r = r * d := by
    calc
      r * (d - 1) + r = r * ((d - 1) + 1) := by ring
      _ = r * d := by congr 1; omega
  have h2 : d * (r - 1) + d = r * d := by
    calc
      d * (r - 1) + d = d * ((r - 1) + 1) := by ring
      _ = d * r := by congr 1; omega
      _ = r * d := mul_comm d r
  omega

/-- **Theorem 3.1 (General Exponent-Bounded Form, `0`-Real integer inequality):** Let `K` be an
integral domain, `Q = A_1 x ... x A_N` a rectangular box of nonzero elements such that every
distinct pair `u, v in Q i` satisfies `u ^ d = v ^ d` for some `2 <= d <= r` (with `2 <= r`).
If `p in K[X_1, ..., X_N]` has a nonzero `c in Q`, then for every `a in Q`, there exists `b in Q`
with `p(b) != 0`, `r ^ d_H(a, b) <= (r - 1) ^ d_H(a, b) * M(p)`, and
`d_H(a, b) <= floorLogRatio r (M(p))`. -/
theorem thm31_proximal_nonzero_general {K : Type*} [CommRing K] [IsDomain K] [DecidableEq K]
    {N r : Nat} (hr : 2 <= r) (Q : RectBox K N)
    (hQ_nz : forall (i : Fin N) (x : K), Membership.mem (Q i) x -> Ne x 0)
    (hQ_ord : forall (i : Fin N) (u v : K),
      Membership.mem (Q i) u -> Membership.mem (Q i) v -> Ne u v ->
      exists d : Nat, 2 <= d /\ d <= r /\ u ^ d = v ^ d)
    {p : MvPolynomial (Fin N) K}
    {c : Fin N -> K} (hcQ : InRectBox Q c) (hpc : Ne (MvPolynomial.eval c p) 0)
    (a : Fin N -> K) (haQ : InRectBox Q a) :
    exists b : Fin N -> K,
      InRectBox Q b /\
      Ne (MvPolynomial.eval b p) 0 /\
      r ^ hammingDist a b <= (r - 1) ^ hammingDist a b * polyMonomCount p /\
      hammingDist a b <= floorLogRatio r (polyMonomCount p) := by
  classical
  have hp_ne : Ne p 0 := by
    intro hp0
    rw [hp0, map_zero] at hpc
    exact hpc rfl
  have hMp_pos : 1 <= polyMonomCount p := polyMonomCount_pos_of_ne_zero hp_ne
  let W : Finset (Fin N -> K) :=
    (Fintype.piFinset Q).filter (fun z => Ne (MvPolynomial.eval z p) 0)
  have hW_ne : W.Nonempty := by
    refine Exists.intro c ?_
    exact Finset.mem_filter.mpr (And.intro ((inRectBox_iff_mem_piFinset Q c).mp hcQ) hpc)
  cases Finset.exists_min_image W (fun z => hammingDist a z) hW_ne with
  | intro b hbPair =>
      have hbW : Membership.mem W b := hbPair.1
      have hb_min : forall z : Fin N -> K, Membership.mem W z ->
          hammingDist a b <= hammingDist a z := hbPair.2
      have hb_filt := Finset.mem_filter.mp hbW
      have hbQ : InRectBox Q b := (inRectBox_iff_mem_piFinset Q b).mpr hb_filt.1
      have hpb : Ne (MvPolynomial.eval b p) 0 := hb_filt.2
      let D : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => Ne (a i) (b i))
      let k : Nat := D.card
      have hk_eq : k = hammingDist a b := rfl
      have hpow_ineq : r ^ k <= (r - 1) ^ k * polyMonomCount p := by
        let e : Equiv (Fin k) (Subtype (fun i : Fin N => Membership.mem D i)) :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe D)).symm
        let sel : Fin N -> Option (Fin k) := fun i =>
          if h : Membership.mem D i then some (e.symm (Subtype.mk i h)) else none
        let f : MvPolynomial (Fin k) K := partialSubst a sel p
        let aSub : Fin k -> K := fun m => a (e m).1
        let bSub : Fin k -> K := fun m => b (e m).1
        have hsel_of_mem : forall (i : Fin N) (hi : Membership.mem D i),
            sel i = some (e.symm (Subtype.mk i hi)) := by
          intro i hi
          simp [sel, hi]
        have hsel_some : forall m : Fin k, sel (e m).1 = some m := by
          intro m
          rw [hsel_of_mem (e m).1 (e m).2]
          simp
        have hsel_none : forall i : Fin N, Not (Membership.mem D i) -> sel i = none := by
          intro i hi
          simp [sel, hi]
        have hlift_b : liftTuple a sel bSub = b := by
          funext i
          unfold liftTuple
          by_cases hi : Membership.mem D i
          . rw [hsel_of_mem i hi]
            dsimp [bSub]
            exact congrArg (fun x => b x.1) (Equiv.apply_symm_apply e (Subtype.mk i hi))
          . rw [hsel_none i hi]
            by_contra hne
            exact hi (Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) hne))
        have hfb : Ne (MvPolynomial.eval bSub f) 0 := by
          dsimp [f]
          rw [eval_partialSubst, hlift_b]
          exact hpb
        have hf_abs : IsAbsorbingAt f aSub (twoPointBox aSub bSub) := by
          intro x hx hex
          dsimp [f]
          rw [eval_partialSubst]
          let y : Fin N -> K := liftTuple a sel x
          have hyQ : InRectBox Q y := by
            intro i
            dsimp [y, liftTuple]
            by_cases hi : Membership.mem D i
            . rw [hsel_of_mem i hi]
              simp only []
              let m := e.symm (Subtype.mk i hi)
              have hEm : (e m).1 = i :=
                congrArg Subtype.val (Equiv.apply_symm_apply e (Subtype.mk i hi))
              cases (inRectBox_twoPointBox_iff aSub bSub x).mp hx m with
              | inl hEq =>
                  change Membership.mem (Q i) (x m)
                  rw [hEq]
                  change Membership.mem (Q i) (a (e m).1)
                  rw [hEm]
                  exact haQ i
              | inr hEq =>
                  change Membership.mem (Q i) (x m)
                  rw [hEq]
                  change Membership.mem (Q i) (b (e m).1)
                  rw [hEm]
                  exact hbQ i
            . rw [hsel_none i hi]
              exact haQ i
          have hy_lt : hammingDist a y < hammingDist a b := by
            let Dy : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => Ne (a i) (y i))
            have hDy_sub : Dy <= D := by
              intro i hi
              have hne : Ne (a i) (y i) := (Finset.mem_filter.mp hi).2
              by_contra hnotD
              have hyi : y i = a i := by
                dsimp [y, liftTuple]
                rw [hsel_none i hnotD]
              exact hne hyi.symm
            cases hex with
            | intro m0 hm0 =>
                have hm0_in_D : Membership.mem D (e m0).1 := (e m0).2
                have hm0_not_Dy : Not (Membership.mem Dy (e m0).1) := by
                  intro hmem
                  have hne : Ne (a (e m0).1) (y (e m0).1) := (Finset.mem_filter.mp hmem).2
                  have hyi : y (e m0).1 = a (e m0).1 := by
                    dsimp [y, liftTuple]
                    rw [hsel_some m0]
                    exact hm0
                  exact hne hyi.symm
                exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                  (And.intro hDy_sub (fun hEq => hm0_not_Dy
                    (Eq.mp (congrArg (fun s => Membership.mem s (e m0).1) hEq.symm) hm0_in_D))))
          by_contra hy_nz
          have hyW : Membership.mem W y :=
            Finset.mem_filter.mpr (And.intro ((inRectBox_iff_mem_piFinset Q y).mp hyQ) hy_nz)
          have hge := hb_min y hyW
          omega
        have hord_ex : forall m : Fin k, exists d : Nat,
            2 <= d /\ d <= r /\ aSub m ^ d = bSub m ^ d := by
          intro m
          have hmD : Membership.mem D (e m).1 := (e m).2
          have hne : Ne (aSub m) (bSub m) := (Finset.mem_filter.mp hmD).2
          exact hQ_ord (e m).1 (aSub m) (bSub m) (haQ (e m).1) (hbQ (e m).1) hne
        let dm : Fin k -> Nat := fun m => Classical.choose (hord_ex m)
        have hdm_ge2 : forall m : Fin k, 2 <= dm m :=
          fun m => (Classical.choose_spec (hord_ex m)).1
        have hdm_ler : forall m : Fin k, dm m <= r :=
          fun m => (Classical.choose_spec (hord_ex m)).2.1
        have hdm_pow : forall m : Fin k, aSub m ^ dm m = bSub m ^ dm m :=
          fun m => (Classical.choose_spec (hord_ex m)).2.2
        have hprod_b_nz : Ne (Finset.prod Finset.univ bSub) 0 := by
          rw [Finset.prod_ne_zero_iff]
          intro m _
          exact hQ_nz (e m).1 (bSub m) (hbQ (e m).1)
        have hbnz : Ne ((Finset.prod Finset.univ bSub) * MvPolynomial.eval bSub f) 0 :=
          mul_ne_zero hprod_b_nz hfb
        have hthm22 := thm22_absorbing_sparsity_reduced hdm_ge2 hdm_pow hf_abs hbnz
        have hMf_le : polyMonomCount f <= polyMonomCount p :=
          polyMonomCount_partialSubst_le a sel p
        have hprod_mono :
            r ^ k * Finset.prod Finset.univ (fun m : Fin k => dm m - 1) <=
            Finset.prod Finset.univ dm * (r - 1) ^ k := by
          have h1 :
              Finset.prod Finset.univ (fun m : Fin k => r * (dm m - 1)) <=
              Finset.prod Finset.univ (fun m : Fin k => dm m * (r - 1)) := by
            apply nat_prod_le_prod
            intro m _
            exact ratio_factor_mono (hdm_ge2 m) (hdm_ler m)
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
            Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
          exact h1
        have hdenom_pos : 0 < Finset.prod Finset.univ (fun m : Fin k => dm m - 1) := by
          apply Finset.prod_pos
          intro m _
          have := hdm_ge2 m
          omega
        have hmul_ineq :
            r ^ k * Finset.prod Finset.univ (fun m : Fin k => dm m - 1) <=
            ((r - 1) ^ k * polyMonomCount p) *
              Finset.prod Finset.univ (fun m : Fin k => dm m - 1) := by
          calc
            r ^ k * Finset.prod Finset.univ (fun m : Fin k => dm m - 1)
              <= Finset.prod Finset.univ dm * (r - 1) ^ k := hprod_mono
            _ <= (polyMonomCount f * Finset.prod Finset.univ (fun m : Fin k => dm m - 1)) *
                  (r - 1) ^ k := Nat.mul_le_mul_right _ hthm22
            _ <= (polyMonomCount p * Finset.prod Finset.univ (fun m : Fin k => dm m - 1)) *
                  (r - 1) ^ k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hMf_le)
            _ = ((r - 1) ^ k * polyMonomCount p) *
                  Finset.prod Finset.univ (fun m : Fin k => dm m - 1) := by ring
        exact Nat.le_of_mul_le_mul_right hmul_ineq hdenom_pos
      have hfloor : hammingDist a b <= floorLogRatio r (polyMonomCount p) :=
        (le_floorLogRatio_iff hr hMp_pos).mp hpow_ineq
      exact Exists.intro b (And.intro hbQ (And.intro hpb (And.intro hpow_ineq hfloor)))

/-- An element `x` of a commutative ring `K` belongs to the multiplicative torsion group `Tor(K)`
if `x ^ n = 1` for some positive integer `n >= 1`. -/
def IsTorsionElem {K : Type*} [CommRing K] (x : K) : Prop :=
  exists n : Nat, 1 <= n /\ x ^ n = 1

-- Torsion elements in a nontrivial commutative ring are nonzero.
private lemma torsion_ne_zero {K : Type*} [CommRing K] [Nontrivial K] {x : K}
    (hx : IsTorsionElem x) : Ne x 0 := by
  intro h0
  cases hx with
  | intro n hn =>
      rw [h0, zero_pow (by omega)] at hn
      exact zero_ne_one hn.2

-- Quotients of torsion elements in an integral domain have finite multiplicative order `>= 2` when
-- distinct, witnessing `u ^ d = v ^ d` at `d = orderOf (u * v^(-1))`.
private lemma torsion_pair_order_spec {K : Type*} [CommRing K] [IsDomain K]
    {u v : K} (hu : IsTorsionElem u) (hv : IsTorsionElem v) (huv : Ne u v) :
    exists (w : K), w * v = u /\ 2 <= orderOf w /\ u ^ orderOf w = v ^ orderOf w := by
  cases hu with
  | intro n1 hn1 =>
      cases hv with
      | intro n2 hn2 =>
          let invV : K := v ^ (n2 - 1)
          have hinvV : invV * v = 1 := by
            dsimp [invV]; rw [<- pow_succ, Nat.sub_add_cancel hn2.1]; exact hn2.2
          let w : K := u * invV
          have hwv : w * v = u := by dsimp [w]; rw [mul_assoc, hinvV, mul_one]
          have hw_pow : w ^ (n1 * n2) = 1 := by
            dsimp [w]; rw [mul_pow]
            have h1 : u ^ (n1 * n2) = 1 := by rw [pow_mul, hn1.2, one_pow]
            have h2 : invV ^ (n1 * n2) = 1 := by
              dsimp [invV]; rw [<- pow_mul]
              have hcomm : (n2 - 1) * (n1 * n2) = n2 * ((n2 - 1) * n1) := by ring
              rw [hcomm, pow_mul, hn2.2, one_pow]
            rw [h1, h2, one_mul]
          have hord_pos : 0 < orderOf w := orderOf_pos_iff.mpr
            (isOfFinOrder_iff_pow_eq_one.mpr (Exists.intro (n1 * n2)
              (And.intro (Nat.mul_pos hn1.1 hn2.1) hw_pow)))
          have hord_ne1 : Ne (orderOf w) 1 := by
            intro h1
            have hw1 : w = 1 := by have hp := pow_orderOf_eq_one w; rw [h1, pow_one] at hp; exact hp
            rw [hw1, one_mul] at hwv; exact huv hwv.symm
          have huv_pow : u ^ orderOf w = v ^ orderOf w := by
            rw [<- hwv, mul_pow, pow_orderOf_eq_one w, one_mul]
          exact Exists.intro w (And.intro hwv (And.intro (by omega) huv_pow))

/-- **Theorem 3.1 (Aichinger-Gruenbacher-Hametner 2023, `Tor(K)` form):** Let `K` be an integral
domain, `Q = A_1 x ... x A_N` a rectangular box of torsion elements `Tor(K)`, and `r >= 2` an
upper bound on `orderOf w` for all coordinate ratios `w` (`w * v = u`) with `u, v in A_i`.
If `p(c) != 0` for some `c in Q`, then for every `a in Q`, there exists `b in Q` with `p(b) != 0`
and `r ^ d_H(a, b) <= (r - 1) ^ d_H(a, b) * M(p)` (equivalently
`d_H(a, b) <= floorLogRatio r (M(p))`). -/
theorem thm31_proximal_nonzero {K : Type*} [CommRing K] [IsDomain K] [DecidableEq K]
    {N r : Nat} (hr : 2 <= r) (Q : RectBox K N)
    (hQ_tor : forall (i : Fin N) (x : K), Membership.mem (Q i) x -> IsTorsionElem x)
    (hQ_bound : forall (i : Fin N) (u v w : K),
      Membership.mem (Q i) u -> Membership.mem (Q i) v -> w * v = u -> orderOf w <= r)
    {p : MvPolynomial (Fin N) K}
    {c : Fin N -> K} (hcQ : InRectBox Q c) (hpc : Ne (MvPolynomial.eval c p) 0)
    (a : Fin N -> K) (haQ : InRectBox Q a) :
    exists b : Fin N -> K,
      InRectBox Q b /\
      Ne (MvPolynomial.eval b p) 0 /\
      r ^ hammingDist a b <= (r - 1) ^ hammingDist a b * polyMonomCount p /\
      hammingDist a b <= floorLogRatio r (polyMonomCount p) := by
  apply thm31_proximal_nonzero_general hr Q
  . intro i x hx
    exact torsion_ne_zero (hQ_tor i x hx)
  . intro i u v hu hv huv
    cases torsion_pair_order_spec (hQ_tor i u hu) (hQ_tor i v hv) huv with
    | intro w hw =>
        exact Exists.intro (orderOf w)
          (And.intro hw.2.1 (And.intro (hQ_bound i u v w hu hv hw.1) hw.2.2))
  . exact hcQ
  . exact hpc
  . exact haQ

/-- **Corollary 3.2 (Aichinger-Gruenbacher-Hametner 2023, `0`-Real covering density):** Under the
hypotheses of Theorem 3.1 on a uniform cube `Q = S^N` (`N >= 1`, `|S| >= 2`), letting
`W = {b in S^N | p(b) != 0}` be nonempty and `k = floorLogRatio r (M(p))`, we have
`|S|^N <= |W| * Vol_{|S|}(N, k)` and `|S|^N <= |W| * (N * |S|)^k`. -/
theorem cor32_covering_card {K : Type*} [CommRing K] [IsDomain K] [DecidableEq K]
    {N r : Nat} (hN : 1 <= N) (hr : 2 <= r) (S : Finset K) (hS2 : 2 <= S.card)
    (hS_tor : forall x : K, Membership.mem S x -> IsTorsionElem x)
    (hS_bound : forall u v w : K,
      Membership.mem S u -> Membership.mem S v -> w * v = u -> orderOf w <= r)
    (p : MvPolynomial (Fin N) K)
    (hW : ((Fintype.piFinset (fun _ : Fin N => S)).filter
      (fun b => Ne (MvPolynomial.eval b p) 0)).Nonempty) :
    let W := (Fintype.piFinset (fun _ : Fin N => S)).filter
      (fun b => Ne (MvPolynomial.eval b p) 0)
    let k := floorLogRatio r (polyMonomCount p)
    S.card ^ N <= W.card * hammingVol S.card N k /\
    S.card ^ N <= W.card * (N * S.card) ^ k := by
  dsimp only
  let W := (Fintype.piFinset (fun _ : Fin N => S)).filter
    (fun b => Ne (MvPolynomial.eval b p) 0)
  let k := floorLogRatio r (polyMonomCount p)
  cases hW with
  | intro c hcW =>
      have hc_filt := Finset.mem_filter.mp hcW
      have hcQ : InRectBox (fun _ : Fin N => S) c :=
        (inRectBox_iff_mem_piFinset (fun _ : Fin N => S) c).mpr hc_filt.1
      have hpc : Ne (MvPolynomial.eval c p) 0 := hc_filt.2
      have hcover : Fintype.piFinset (fun _ : Fin N => S) <=
          W.biUnion (fun b => hammingBall S b k) := by
        intro a ha
        have haQ : InRectBox (fun _ : Fin N => S) a :=
          (inRectBox_iff_mem_piFinset (fun _ : Fin N => S) a).mpr ha
        cases thm31_proximal_nonzero hr (fun _ : Fin N => S) (fun _ => hS_tor)
            (fun _ => hS_bound) hcQ hpc a haQ with
        | intro b hb =>
            apply Finset.mem_biUnion.mpr
            refine Exists.intro b (And.intro ?_ ?_)
            . exact Finset.mem_filter.mpr
                (And.intro ((inRectBox_iff_mem_piFinset (fun _ : Fin N => S) b).mp hb.1) hb.2.1)
            . exact Finset.mem_filter.mpr (And.intro ha hb.2.2.2)
      have hvol_bound : S.card ^ N <= W.card * hammingVol S.card N k := by
        calc
          S.card ^ N = (Fintype.piFinset (fun _ : Fin N => S)).card := by
            rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ <= (W.biUnion (fun b => hammingBall S b k)).card := Finset.card_le_card hcover
          _ <= Finset.sum W (fun b => (hammingBall S b k).card) := Finset.card_biUnion_le
          _ = Finset.sum W (fun _ => hammingVol S.card N k) := Finset.sum_congr rfl (fun b hb =>
            hammingBall_card S b ((inRectBox_iff_mem_piFinset _ _).mpr (Finset.mem_filter.mp hb).1) k)
          _ = W.card * hammingVol S.card N k := by rw [Finset.sum_const, smul_eq_mul]
      exact And.intro hvol_bound
        (le_trans hvol_bound (Nat.mul_le_mul_left W.card (hammingVol_le_mul_pow hN (by omega))))

-- Coordinate insertion via `Fin.insertNth`.
private def insertCoord {Elem : Type*} {N : Nat}
    (i : Fin (N + 1)) (v : Elem) (x : Fin N -> Elem) : Fin (N + 1) -> Elem :=
  Fin.insertNth i v x

-- Coordinate projection erasing coordinate `i : Fin (N + 1)`.
private def removeCoord {Elem : Type*} {N : Nat}
    (i : Fin (N + 1)) (x : Fin (N + 1) -> Elem) : Fin N -> Elem :=
  fun m => x (i.succAbove m)

-- Exact selection map paired with `insertCoord` and `removeCoord`.
private noncomputable def dropCoordSel {N : Nat} (i : Fin (N + 1)) :
    Fin (N + 1) -> Option (Fin N) :=
  fun j => if h : exists m : Fin N, i.succAbove m = j then some (Classical.choose h) else none

private lemma dropCoordSel_self {N : Nat} (i : Fin (N + 1)) : dropCoordSel i i = none := by
  have hno : Not (exists m : Fin N, i.succAbove m = i) := by
    intro h
    cases h with
    | intro m hm => exact Fin.succAbove_ne i m hm
  simp only [dropCoordSel, hno, dite_false]

private lemma dropCoordSel_succAbove {N : Nat} (i : Fin (N + 1)) (m : Fin N) :
    dropCoordSel i (i.succAbove m) = some m := by
  have hex : exists m' : Fin N, i.succAbove m' = i.succAbove m := Exists.intro m rfl
  simp only [dropCoordSel, hex, dite_true]
  congr 1
  exact Fin.succAbove_right_injective (Classical.choose_spec hex)

private lemma liftTuple_dropCoordSel {Elem : Type*} {N : Nat}
    (i : Fin (N + 1)) (v : Elem) (x : Fin N -> Elem) :
    liftTuple (fun _ => v) (dropCoordSel i) x = insertCoord i v x := by
  funext j
  unfold liftTuple insertCoord
  by_cases hji : j = i
  . subst hji
    rw [dropCoordSel_self, Fin.insertNth_apply_same]
  . cases Fin.exists_succAbove_eq hji with
    | intro m hm =>
        rw [<- hm, dropCoordSel_succAbove, Fin.insertNth_apply_succAbove]

-- Slice cardinality bijection for Theorem 3.3.
private lemma card_slice_eq_card_subst {K : Type*} [CommRing K] [DecidableEq K] {N : Nat}
    (a b : Fin (N + 1) -> K) (p : MvPolynomial (Fin (N + 1)) K)
    (i : Fin (N + 1)) (val : K) (hval : val = a i \/ val = b i) :
    ((Fintype.piFinset (twoPointBox (removeCoord i a) (removeCoord i b))).filter
      (fun c' => Ne (MvPolynomial.eval c' (partialSubst (fun _ => val) (dropCoordSel i) p)) 0)).card =
    (((Fintype.piFinset (twoPointBox a b)).filter
      (fun c => Ne (MvPolynomial.eval c p) 0)).filter (fun c => c i = val)).card := by
  apply Finset.card_bij (fun c' _ => insertCoord i val c')
  . intro c' hc'
    have hf := Finset.mem_filter.mp hc'
    have hcQ := (inRectBox_iff_mem_piFinset _ _).mpr hf.1
    have hinsQ : InRectBox (twoPointBox a b) (insertCoord i val c') := by
      rw [inRectBox_twoPointBox_iff]; intro j
      by_cases hji : j = i
      . subst hji; unfold insertCoord; rw [Fin.insertNth_apply_same]; exact hval
      . cases Fin.exists_succAbove_eq hji with
        | intro m hm =>
            rw [<- hm]; unfold insertCoord; rw [Fin.insertNth_apply_succAbove]
            exact (inRectBox_twoPointBox_iff (removeCoord i a) (removeCoord i b) c').mp hcQ m
    have hins_nz : Ne (MvPolynomial.eval (insertCoord i val c') p) 0 := by
      have hev := eval_partialSubst (fun _ => val) (dropCoordSel i) p c'
      rw [liftTuple_dropCoordSel] at hev; rw [<- hev]; exact hf.2
    refine Finset.mem_filter.mpr (And.intro (Finset.mem_filter.mpr
      (And.intro ((inRectBox_iff_mem_piFinset _ _).mp hinsQ) hins_nz)) ?_)
    simp [insertCoord]
  . intro c1 _ c2 _ hEq
    funext m
    have hm := congrFun hEq (i.succAbove m)
    simpa [insertCoord] using hm
  . intro c hc
    have hcf := Finset.mem_filter.mp hc
    have hcW := Finset.mem_filter.mp hcf.1
    have hcQ := (inRectBox_iff_mem_piFinset _ _).mpr hcW.1
    have hins_eq : insertCoord i val (removeCoord i c) = c := by
      funext j
      by_cases hji : j = i
      . subst hji; unfold insertCoord; rw [Fin.insertNth_apply_same, hcf.2]
      . cases Fin.exists_succAbove_eq hji with
        | intro m hm => rw [<- hm]; unfold insertCoord removeCoord; rw [Fin.insertNth_apply_succAbove]
    refine Exists.intro (removeCoord i c) (Exists.intro ?_ hins_eq)
    refine Finset.mem_filter.mpr (And.intro ?_ ?_)
    . rw [<- inRectBox_iff_mem_piFinset, inRectBox_twoPointBox_iff]
      intro m; exact (inRectBox_twoPointBox_iff a b c).mp hcQ (i.succAbove m)
    . have hev := eval_partialSubst (fun _ => val) (dropCoordSel i) p (removeCoord i c)
      rw [liftTuple_dropCoordSel, hins_eq] at hev; rw [hev]; exact hcW.2

/-- **Theorem 3.3 (Aichinger-Gruenbacher-Hametner 2023, `0`-Real binary hypercube density):**
Let `K` be an integral domain, `a_i, b_i in K \ {0}` with `a_i != b_i` and `a_i ^ r = b_i ^ r`
(`r >= 2`), `Q = prod {a_i, b_i}`, and `W = {c in Q | p(c) != 0}` nonempty. Then
`2 ^ N <= |W| * 2 ^ (floorLogRatio r (M(p)))`. -/
theorem thm33_binary_density {K : Type*} [CommRing K] [IsDomain K] [DecidableEq K]
    {N r : Nat} (hr : 2 <= r) :
    forall (a b : Fin N -> K),
      (forall i : Fin N, Ne (a i) 0) ->
      (forall i : Fin N, Ne (b i) 0) ->
      (forall i : Fin N, Ne (a i) (b i)) ->
      (forall i : Fin N, a i ^ r = b i ^ r) ->
      forall (p : MvPolynomial (Fin N) K),
      ((Fintype.piFinset (twoPointBox a b)).filter
        (fun c => Ne (MvPolynomial.eval c p) 0)).Nonempty ->
      2 ^ N <=
        ((Fintype.piFinset (twoPointBox a b)).filter
          (fun c => Ne (MvPolynomial.eval c p) 0)).card *
        2 ^ (floorLogRatio r (polyMonomCount p)) := by
  induction N with
  | zero =>
      intro a b _ _ _ _ p hW
      have hcard : 1 <= ((Fintype.piFinset (twoPointBox a b)).filter
          (fun c => Ne (MvPolynomial.eval c p) 0)).card := Finset.card_pos.mpr hW
      have hpow : 1 <= 2 ^ (floorLogRatio r (polyMonomCount p)) :=
        Nat.one_le_pow _ 2 (by omega)
      calc
        2 ^ 0 = 1 := rfl
        _ = 1 * 1 := rfl
        _ <= ((Fintype.piFinset (twoPointBox a b)).filter
              (fun c => Ne (MvPolynomial.eval c p) 0)).card *
            2 ^ (floorLogRatio r (polyMonomCount p)) := Nat.mul_le_mul hcard hpow
  | succ N ih =>
      intro a b ha_nz hb_nz hab hpow p hW
      classical
      let W := (Fintype.piFinset (twoPointBox a b)).filter
        (fun c => Ne (MvPolynomial.eval c p) 0)
      have hW_pos : 1 <= W.card := Finset.card_pos.mpr hW
      by_cases hW1 : W.card = 1
      . cases Finset.card_eq_one.mp hW1 with
        | intro u hu =>
            have huW : Membership.mem W u := by rw [hu]; exact Finset.mem_singleton_self u
            have hu_filt := Finset.mem_filter.mp huW
            have huQ : InRectBox (twoPointBox a b) u :=
              (inRectBox_iff_mem_piFinset (twoPointBox a b) u).mpr hu_filt.1
            have hpu : Ne (MvPolynomial.eval u p) 0 := hu_filt.2
            let v : Fin (N + 1) -> K := fun i => if u i = a i then b i else a i
            have huv : forall i : Fin (N + 1), Ne (v i) (u i) := by
              intro i
              dsimp [v]
              by_cases hui : u i = a i
              . simp only [hui, ite_true]
                exact (hab i).symm
              . simp only [hui, ite_false]
                exact fun hEq => hui hEq.symm
            have hbox_eq : twoPointBox v u = twoPointBox a b := by
              funext i; ext x; dsimp [twoPointBox, v]
              cases (inRectBox_twoPointBox_iff a b u).mp huQ i with
              | inl hua =>
                  rw [hua]; simp only [ite_true, Finset.mem_insert, Finset.mem_singleton]; tauto
              | inr hub =>
                  have hba : Ne (b i) (a i) := (hab i).symm
                  rw [hub]; simp only [hba, ite_false]
            have hp_abs : IsAbsorbingAt p v (twoPointBox v u) := by
              intro x hx hex
              have hxQ : InRectBox (twoPointBox a b) x := by rw [<- hbox_eq]; exact hx
              have hne_xu : Ne x u := (inRectBox_twoPointBox_ne_iff_exists_eq huv hx).mpr hex
              by_contra hpx
              have hxW : Membership.mem W x := Finset.mem_filter.mpr
                (And.intro ((inRectBox_iff_mem_piFinset (twoPointBox a b) x).mp hxQ) hpx)
              rw [hu] at hxW; exact hne_xu (Finset.mem_singleton.mp hxW)
            have hv_pow : forall i : Fin (N + 1), v i ^ r = u i ^ r := by
              intro i; dsimp [v]
              cases (inRectBox_twoPointBox_iff a b u).mp huQ i with
              | inl hua => rw [hua]; simp only [ite_true]; exact (hpow i).symm
              | inr hub =>
                  have hba : Ne (b i) (a i) := (hab i).symm
                  rw [hub]; simp only [hba, ite_false]; exact hpow i
            have hu_prod_nz : Ne (Finset.prod Finset.univ u) 0 := by
              rw [Finset.prod_ne_zero_iff]
              intro i _
              cases (inRectBox_twoPointBox_iff a b u).mp huQ i with
              | inl hua => rw [hua]; exact ha_nz i
              | inr hub => rw [hub]; exact hb_nz i
            have hunz : Ne ((Finset.prod Finset.univ u) * MvPolynomial.eval u p) 0 :=
              mul_ne_zero hu_prod_nz hpu
            have hthm22 := thm22_absorbing_sparsity_reduced
              (r := fun _ : Fin (N + 1) => r) (fun _ => hr) hv_pow hp_abs hunz
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hthm22
            have hp_ne : Ne p 0 := by
              intro hp0
              rw [hp0, map_zero] at hpu
              exact hpu rfl
            have hN_le : N + 1 <= floorLogRatio r (polyMonomCount p) := by
              apply (le_floorLogRatio_iff hr (polyMonomCount_pos_of_ne_zero hp_ne)).mp
              rw [mul_comm]
              exact hthm22
            calc
              2 ^ (N + 1) <= 2 ^ (floorLogRatio r (polyMonomCount p)) :=
                Nat.pow_le_pow_right (by omega) hN_le
              _ = 1 * 2 ^ (floorLogRatio r (polyMonomCount p)) := (one_mul _).symm
              _ = W.card * 2 ^ (floorLogRatio r (polyMonomCount p)) := by rw [hW1]
      . have hW_ge2 : 2 <= W.card := by omega
        have hpair : exists u : Fin (N + 1) -> K, exists v : Fin (N + 1) -> K,
            Membership.mem W u /\ Membership.mem W v /\ Ne u v := by
          cases Finset.one_lt_card.mp (by omega : 1 < W.card) with
          | intro u hu =>
              cases hu with
              | intro huW hv =>
                  cases hv with
                  | intro v hvPair =>
                      exact Exists.intro u (Exists.intro v
                        (And.intro huW (And.intro hvPair.1 hvPair.2)))
        cases hpair with
        | intro u hu =>
            cases hu with
            | intro v hv =>
                have huW := hv.1
                have hvW := hv.2.1
                have huv := hv.2.2
                have hex_i : exists i : Fin (N + 1), Ne (u i) (v i) := by
                  by_contra hall
                  apply huv
                  funext i
                  by_contra hne
                  exact hall (Exists.intro i hne)
                cases hex_i with
                | intro i hi_ne =>
                    let Wa := W.filter (fun c => c i = a i)
                    let Wb := W.filter (fun c => c i = b i)
                    have hWa_sub : Wa <= W := Finset.filter_subset _ W
                    have hWb_eq : Wb = W \ Wa := by
                      ext c
                      simp only [Wa, Wb, Finset.mem_sdiff, Finset.mem_filter]
                      constructor
                      . intro h; refine And.intro h.1 (fun hca => hab i (hca.2.symm.trans h.2))
                      . intro h
                        refine And.intro h.1 ?_
                        have hcQ := (inRectBox_iff_mem_piFinset _ _).mpr (Finset.mem_filter.mp h.1).1
                        cases (inRectBox_twoPointBox_iff a b c).mp hcQ i with
                        | inl hca => exact False.elim (h.2 (And.intro h.1 hca))
                        | inr hcb => exact hcb
                    have hcard_split : W.card = Wa.card + Wb.card := by
                      rw [hWb_eq, Finset.card_sdiff_of_subset hWa_sub]
                      have hle := Finset.card_le_card hWa_sub
                      omega
                    have huQ := (inRectBox_iff_mem_piFinset _ _).mpr (Finset.mem_filter.mp huW).1
                    have hvQ := (inRectBox_iff_mem_piFinset _ _).mpr (Finset.mem_filter.mp hvW).1
                    have hWa_ne : Wa.Nonempty := by
                      cases (inRectBox_twoPointBox_iff a b u).mp huQ i with
                      | inl hua => exact Exists.intro u (Finset.mem_filter.mpr (And.intro huW hua))
                      | inr hub =>
                          cases (inRectBox_twoPointBox_iff a b v).mp hvQ i with
                          | inl hva =>
                              exact Exists.intro v (Finset.mem_filter.mpr (And.intro hvW hva))
                          | inr hvb =>
                              exact False.elim (hi_ne (hub.trans hvb.symm))
                    have hWb_ne : Wb.Nonempty := by
                      cases (inRectBox_twoPointBox_iff a b u).mp huQ i with
                      | inr hub => exact Exists.intro u (Finset.mem_filter.mpr (And.intro huW hub))
                      | inl hua =>
                          cases (inRectBox_twoPointBox_iff a b v).mp hvQ i with
                          | inr hvb =>
                              exact Exists.intro v (Finset.mem_filter.mpr (And.intro hvW hvb))
                          | inl hva =>
                              exact False.elim (hi_ne (hua.trans hva.symm))
                    let a' := removeCoord i a
                    let b' := removeCoord i b
                    have hslice_bound : forall (val : K) (hval : val = a i \/ val = b i),
                        (W.filter (fun c => c i = val)).Nonempty ->
                        2 ^ N <= (W.filter (fun c => c i = val)).card *
                          2 ^ floorLogRatio r (polyMonomCount p) := by
                      intro val hval hne_sl
                      let pv := partialSubst (fun _ => val) (dropCoordSel i) p
                      let Wv := (Fintype.piFinset (twoPointBox a' b')).filter
                        (fun c' => Ne (MvPolynomial.eval c' pv) 0)
                      have hcardv : Wv.card = (W.filter (fun c => c i = val)).card :=
                        card_slice_eq_card_subst a b p i val hval
                      have hWv_ne : Wv.Nonempty := Finset.card_pos.mp
                        (by rw [hcardv]; exact Finset.card_pos.mpr hne_sl)
                      have hihv := ih a' b' (fun m => ha_nz (i.succAbove m))
                        (fun m => hb_nz (i.succAbove m)) (fun m => hab (i.succAbove m))
                        (fun m => hpow (i.succAbove m)) pv hWv_ne
                      have hpv_nz : Ne pv 0 := by
                        cases hWv_ne with
                        | intro cv hcv =>
                            intro hp0; exact (Finset.mem_filter.mp hcv).2 (by rw [hp0, map_zero])
                      have hlogv := floorLogRatio_mono hr (polyMonomCount_pos_of_ne_zero hpv_nz)
                        (polyMonomCount_partialSubst_le (fun _ => val) (dropCoordSel i) p)
                      rw [<- hcardv]
                      exact le_trans hihv
                        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hlogv))
                    have hbound1 := hslice_bound (a i) (Or.inl rfl) hWa_ne
                    have hbound2 := hslice_bound (b i) (Or.inr rfl) hWb_ne
                    calc
                      2 ^ (N + 1) = 2 ^ N + 2 ^ N := by rw [pow_succ]; ring
                      _ <= Wa.card * 2 ^ floorLogRatio r (polyMonomCount p) +
                           Wb.card * 2 ^ floorLogRatio r (polyMonomCount p) :=
                          Nat.add_le_add hbound1 hbound2
                      _ = (Wa.card + Wb.card) * 2 ^ floorLogRatio r (polyMonomCount p) := by ring
                      _ = W.card * 2 ^ floorLogRatio r (polyMonomCount p) := by rw [hcard_split]

/-! ## Section 4: Black-Box Sparse Polynomial Identity Testing (Corollary 4.1) -/

/-- Explicit deterministic black-box hitting carrier for `M`-sparse polynomials on `S^N`:
the Hamming ball of radius `k` centered at the constant tuple `(s0, ..., s0)`. -/
def sparseHittingSet {F : Type*} [DecidableEq F]
    (S : Finset F) (s0 : F) (N k : Nat) : Finset (Fin N -> F) :=
  hammingBall S (fun _ : Fin N => s0) k

/-- Black-box zero-testing algorithm evaluating an oracle on every point of
`sparseHittingSet S s0 N k` and returning `true` iff every evaluation equals `0`. -/
def blackBoxZeroTest {F : Type*} [DecidableEq F] [Zero F]
    (S : Finset F) (s0 : F) (N k : Nat) (oracle : (Fin N -> F) -> F) : Bool :=
  decide (forall x : Fin N -> F, Membership.mem (sparseHittingSet S s0 N k) x -> oracle x = 0)

/-- Characterization of `blackBoxZeroTest` returning `true`. -/
theorem blackBoxZeroTest_eq_true_iff {F : Type*} [DecidableEq F] [Zero F]
    (S : Finset F) (s0 : F) (N k : Nat) (oracle : (Fin N -> F) -> F) :
    blackBoxZeroTest S s0 N k oracle = true <->
      forall x : Fin N -> F, Membership.mem (sparseHittingSet S s0 N k) x -> oracle x = 0 := by
  unfold blackBoxZeroTest
  exact decide_eq_true_iff

/-- Exact cardinality bound from Corollary 4.1: for any nonempty `S` with `s0 in S`,
`|sparseHittingSet S s0 N k| <= max 1 (N.choose k) * |S| ^ k`. -/
theorem sparseHittingSet_card_le {F : Type*} [DecidableEq F]
    (S : Finset F) (s0 : F) (hs0 : Membership.mem S s0) (N k : Nat) :
    (sparseHittingSet S s0 N k).card <= max 1 (N.choose k) * S.card ^ k := by
  classical
  have hS_pos : 1 <= S.card := Finset.card_pos.mpr (Exists.intro s0 hs0)
  by_cases hkN : k <= N
  . let slice : Finset (Fin N) -> Finset (Fin N -> F) :=
      fun T => Fintype.piFinset (fun i : Fin N => if Membership.mem T i then S else ({s0} : Finset F))
    have hcov : sparseHittingSet S s0 N k <=
        (Finset.powersetCard k (Finset.univ : Finset (Fin N))).biUnion slice := by
      intro u hu
      have huf := Finset.mem_filter.mp hu
      have huS := Fintype.mem_piFinset.mp huf.1
      let D : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => Ne (u i) s0)
      have hk_univ : k <= Fintype.card (Fin N) := by simpa using hkN
      cases Finset.exists_superset_card_eq (n := k) huf.2 hk_univ with
      | intro T hT =>
          apply Finset.mem_biUnion.mpr
          refine Exists.intro T (And.intro
            (Finset.mem_powersetCard.mpr (And.intro (Finset.subset_univ T) hT.2)) ?_)
          dsimp [slice]; rw [Fintype.mem_piFinset]; intro i
          by_cases hi : Membership.mem T i
          . simp only [hi, ite_true]; exact huS i
          . simp only [hi, ite_false, Finset.mem_singleton]; by_contra hne
            exact hi (hT.1 (Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) hne)))
    have hslice_card : forall T : Finset (Fin N),
        Membership.mem (Finset.powersetCard k (Finset.univ : Finset (Fin N))) T ->
        (slice T).card = S.card ^ k := by
      intro T hT
      have hTk : T.card = k := (Finset.mem_powersetCard.mp hT).2
      dsimp [slice]; rw [Fintype.card_piFinset]
      have hprod : Finset.prod Finset.univ
            (fun i : Fin N => (if Membership.mem T i then S else ({s0} : Finset F)).card) =
          Finset.prod Finset.univ (fun i : Fin N => if Membership.mem T i then S.card else 1) := by
        apply Finset.prod_congr rfl; intro i _; by_cases hi : Membership.mem T i <;> simp [hi]
      rw [hprod, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      have hfilt : Finset.univ.filter (fun i : Fin N => Membership.mem T i) = T := by ext i; simp
      rw [hfilt, hTk]
    calc
      (sparseHittingSet S s0 N k).card
        <= ((Finset.powersetCard k (Finset.univ : Finset (Fin N))).biUnion slice).card :=
          Finset.card_le_card hcov
      _ <= Finset.sum (Finset.powersetCard k (Finset.univ : Finset (Fin N)))
            (fun T => (slice T).card) := Finset.card_biUnion_le
      _ = Finset.sum (Finset.powersetCard k (Finset.univ : Finset (Fin N)))
            (fun _ => S.card ^ k) := Finset.sum_congr rfl (fun T hT => hslice_card T hT)
      _ = N.choose k * S.card ^ k := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
      _ <= max 1 (N.choose k) * S.card ^ k :=
          Nat.mul_le_mul_right _ (le_max_right 1 (N.choose k))
  . have hNk : N <= k := by omega
    calc
      (sparseHittingSet S s0 N k).card
        <= (Fintype.piFinset (fun _ : Fin N => S)).card := Finset.card_filter_le _ _
      _ = S.card ^ N := by
          rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ <= S.card ^ k := Nat.pow_le_pow_right hS_pos hNk
      _ = 1 * S.card ^ k := (one_mul _).symm
      _ <= max 1 (N.choose k) * S.card ^ k :=
          Nat.mul_le_mul_right _ (le_max_left 1 (N.choose k))

/-- **Corollary 4.1 (Aichinger-Gruenbacher-Hametner 2023, explicit guards `q > 2`, `S.Nonempty`,
`0 not in S`):** Over any finite field `F` with `q = |F| > 2` and any nonempty carrier
`S subset F \ {0}` with witness `s0 in S`, testing a polynomial `p` of at most `M >= 1` monomials
on `sparseHittingSet S s0 N (floorLogRatio (q - 1) M)` decides whether `p` vanishes identically on
`S^N`, using at most `max 1 (N.choose k) * |S| ^ k` evaluations. -/
theorem cor41_blackbox_sparse_pit {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : 2 < Fintype.card F)
    (S : Finset F) (_hS_ne : S.Nonempty) (hS_nz : Not (Membership.mem S (0 : F)))
    (s0 : F) (hs0 : Membership.mem S s0)
    (N M : Nat) (_hM : 1 <= M) :
    let k := floorLogRatio (Fintype.card F - 1) M
    (sparseHittingSet S s0 N k).card <= max 1 (N.choose k) * S.card ^ k /\
    forall p : MvPolynomial (Fin N) F, polyMonomCount p <= M ->
      (blackBoxZeroTest S s0 N k (fun x => MvPolynomial.eval x p) = true <->
        forall x : Fin N -> F, InRectBox (fun _ => S) x -> MvPolynomial.eval x p = 0) := by
  dsimp only
  let q := Fintype.card F
  let k := floorLogRatio (q - 1) M
  refine And.intro (sparseHittingSet_card_le S s0 hs0 N k) ?_
  intro p hMp
  rw [blackBoxZeroTest_eq_true_iff]
  constructor
  . intro hzero x hx
    by_contra hpx
    have hr : 2 <= q - 1 := by omega
    have hS_ne0' : forall (_ : Fin N) (u : F), Membership.mem S u -> Ne u 0 := by
      intro _ u hu h0; rw [h0] at hu; exact hS_nz hu
    have hS_ord' : forall (_ : Fin N) (u v : F),
        Membership.mem S u -> Membership.mem S v -> Ne u v ->
        exists d : Nat, 2 <= d /\ d <= q - 1 /\ u ^ d = v ^ d := by
      intro _ u v hu hv _
      have hu0 : Ne u 0 := fun h0 => hS_nz (by rw [<- h0]; exact hu)
      have hv0 : Ne v 0 := fun h0 => hS_nz (by rw [<- h0]; exact hv)
      refine Exists.intro (q - 1) (And.intro hr (And.intro (le_refl _) ?_))
      rw [FiniteField.pow_card_sub_one_eq_one u hu0, FiniteField.pow_card_sub_one_eq_one v hv0]
    cases thm31_proximal_nonzero_general hr (fun _ : Fin N => S) hS_ne0' hS_ord'
        hx hpx (fun _ => s0) (fun _ => hs0) with
    | intro b hb =>
        have hp_ne : Ne p 0 := fun hp0 => hpx (by rw [hp0, map_zero])
        have hd_le : hammingDist (fun _ => s0) b <= k :=
          le_trans hb.2.2.2 (floorLogRatio_mono hr (polyMonomCount_pos_of_ne_zero hp_ne) hMp)
        have hb_mem : Membership.mem (sparseHittingSet S s0 N k) b :=
          Finset.mem_filter.mpr (And.intro
            ((inRectBox_iff_mem_piFinset (fun _ : Fin N => S) b).mp hb.1)
            (by rw [hammingDist_comm]; exact hd_le))
        exact hb.2.1 (hzero b hb_mem)
  . intro hall x hx
    exact hall x ((inRectBox_iff_mem_piFinset (fun _ : Fin N => S) x).mpr (Finset.mem_filter.mp hx).1)

/-! ## Section 5: Sparse Polynomial Systems (Theorem 7.1 and Corollary 7.2) -/

/-- The finite common-zero locus `V = {x in Q | f_1(x) = ... = f_r(x) = 0}` inside a rectangular
box `Q`. -/
def systemSolutions {F : Type*} [CommRing F] [DecidableEq F] {N r : Nat}
    (Q : RectBox F N) (f : Fin r -> MvPolynomial (Fin N) F) : Finset (Fin N -> F) :=
  (Fintype.piFinset Q).filter (fun x => forall i : Fin r, MvPolynomial.eval x (f i) = 0)

/-- The finite-field indicator polynomial `g = prod_{i=1}^r (1 - f_i^{q - 1})` whose nonzeros on
`F^N` coincide with the common zeros of `f_1, ..., f_r`. -/
noncomputable def systemIndicator {F : Type*} [Field F] [Fintype F] {N r : Nat}
    (f : Fin r -> MvPolynomial (Fin N) F) : MvPolynomial (Fin N) F :=
  Finset.prod Finset.univ (fun i : Fin r =>
    (1 : MvPolynomial (Fin N) F) - (f i) ^ (Fintype.card F - 1))

/-- Over any finite field `F`, `g(x) != 0` iff `f_i(x) = 0` for all `i : Fin r`. -/
theorem eval_systemIndicator_ne_zero_iff {F : Type*} [Field F] [Fintype F] {N r : Nat}
    (f : Fin r -> MvPolynomial (Fin N) F) (x : Fin N -> F) :
    Ne (MvPolynomial.eval x (systemIndicator f)) 0 <->
      forall i : Fin r, MvPolynomial.eval x (f i) = 0 := by
  have hq_gt1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hq1_pos : Ne (Fintype.card F - 1) 0 := by omega
  unfold systemIndicator
  rw [map_prod, Finset.prod_ne_zero_iff]
  constructor
  . intro h i
    have hi := h i (Finset.mem_univ i)
    rw [map_sub, map_one, map_pow] at hi
    by_contra hfi
    have hpow1 := FiniteField.pow_card_sub_one_eq_one (MvPolynomial.eval x (f i)) hfi
    rw [hpow1, sub_self] at hi
    exact hi rfl
  . intro hall i _
    rw [map_sub, map_one, map_pow, hall i, zero_pow hq1_pos, sub_zero]
    exact one_ne_zero

/-- Exact monomial-count upper bounds for `systemIndicator f`:
`M(g) <= prod (1 + M(f_i)^{q - 1}) <= 2^r * (prod M(f_i))^{q - 1}` when every `f_i != 0`. -/
theorem polyMonomCount_systemIndicator_le {F : Type*} [Field F] [Fintype F] {N r : Nat}
    (f : Fin r -> MvPolynomial (Fin N) F)
    (hf_nz : forall i : Fin r, Ne (f i) 0) :
    polyMonomCount (systemIndicator f) <=
      Finset.prod Finset.univ (fun i : Fin r => 1 + polyMonomCount (f i) ^ (Fintype.card F - 1)) /\
    Finset.prod Finset.univ (fun i : Fin r => 1 + polyMonomCount (f i) ^ (Fintype.card F - 1)) <=
      2 ^ r * (Finset.prod Finset.univ (fun i : Fin r => polyMonomCount (f i))) ^
        (Fintype.card F - 1) := by
  have h1 :
      polyMonomCount (systemIndicator f) <=
      Finset.prod Finset.univ
        (fun i : Fin r => 1 + polyMonomCount (f i) ^ (Fintype.card F - 1)) := by
    unfold systemIndicator
    calc
      polyMonomCount (Finset.prod Finset.univ (fun i : Fin r =>
          (1 : MvPolynomial (Fin N) F) - (f i) ^ (Fintype.card F - 1)))
        <= Finset.prod Finset.univ (fun i : Fin r =>
          polyMonomCount ((1 : MvPolynomial (Fin N) F) - (f i) ^ (Fintype.card F - 1))) :=
        polyMonomCount_prod_le _ _
      _ <= Finset.prod Finset.univ (fun i : Fin r =>
          1 + polyMonomCount (f i) ^ (Fintype.card F - 1)) := by
        apply nat_prod_le_prod
        intro i _
        calc
          polyMonomCount ((1 : MvPolynomial (Fin N) F) - (f i) ^ (Fintype.card F - 1))
            <= polyMonomCount (1 : MvPolynomial (Fin N) F) +
               polyMonomCount ((f i) ^ (Fintype.card F - 1)) := polyMonomCount_sub_le _ _
          _ <= 1 + polyMonomCount (f i) ^ (Fintype.card F - 1) :=
            Nat.add_le_add polyMonomCount_one_le (polyMonomCount_pow_le _ _)
  have h2 :
      Finset.prod Finset.univ
        (fun i : Fin r => 1 + polyMonomCount (f i) ^ (Fintype.card F - 1)) <=
      2 ^ r * (Finset.prod Finset.univ (fun i : Fin r => polyMonomCount (f i))) ^
        (Fintype.card F - 1) := by
    calc
      Finset.prod Finset.univ
          (fun i : Fin r => 1 + polyMonomCount (f i) ^ (Fintype.card F - 1))
        <= Finset.prod Finset.univ
            (fun i : Fin r => 2 * polyMonomCount (f i) ^ (Fintype.card F - 1)) := by
          apply nat_prod_le_prod
          intro i _
          have hpos : 1 <= polyMonomCount (f i) := polyMonomCount_pos_of_ne_zero (hf_nz i)
          have hpow_pos : 1 <= polyMonomCount (f i) ^ (Fintype.card F - 1) :=
            Nat.one_le_pow _ _ hpos
          omega
      _ = Finset.prod Finset.univ (fun _ : Fin r => 2) *
          Finset.prod Finset.univ (fun i : Fin r => polyMonomCount (f i) ^ (Fintype.card F - 1)) :=
        Finset.prod_mul_distrib
      _ = 2 ^ r * (Finset.prod Finset.univ (fun i : Fin r => polyMonomCount (f i))) ^
            (Fintype.card F - 1) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow]
  exact And.intro h1 h2

-- Product-of-powers helper `prod (2 ^ m i) = 2 ^ (sum m i)` for dyadic bounds.
private lemma prod_two_pow_eq {r : Nat} (m : Fin r -> Nat) :
    Finset.prod Finset.univ (fun i : Fin r => 2 ^ m i) = 2 ^ Finset.sum Finset.univ m := by
  have hgen : forall s : Finset (Fin r),
      Finset.prod s (fun i => 2 ^ m i) = 2 ^ Finset.sum s m := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, pow_add]
  exact hgen Finset.univ

-- Dyadic upper bound helper shared by `polyMonomCount_systemIndicator_le_dyadic` and `thm71`.
private lemma dyadic_prod_bound {F : Type*} [Field F] [Fintype F] {N r : Nat}
    (f : Fin r -> MvPolynomial (Fin N) F)
    (m : Fin r -> Nat) (hm : forall i : Fin r, polyMonomCount (f i) <= 2 ^ m i) :
    2 ^ r * (Finset.prod Finset.univ (fun i : Fin r => polyMonomCount (f i))) ^
        (Fintype.card F - 1) <=
      2 ^ (r + (Fintype.card F - 1) * Finset.sum Finset.univ m) := by
  have hprod_le :
      Finset.prod Finset.univ (fun i : Fin r => polyMonomCount (f i)) <=
      2 ^ Finset.sum Finset.univ m := by
    rw [<- prod_two_pow_eq m]
    exact nat_prod_le_prod Finset.univ _ _ (fun i _ => hm i)
  calc
    2 ^ r * (Finset.prod Finset.univ (fun i : Fin r => polyMonomCount (f i))) ^
        (Fintype.card F - 1)
      <= 2 ^ r * (2 ^ Finset.sum Finset.univ m) ^ (Fintype.card F - 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hprod_le _)
    _ = 2 ^ r * 2 ^ ((Fintype.card F - 1) * Finset.sum Finset.univ m) := by
        rw [<- pow_mul, mul_comm (Finset.sum Finset.univ m) (Fintype.card F - 1)]
    _ = 2 ^ (r + (Fintype.card F - 1) * Finset.sum Finset.univ m) := (pow_add _ _ _).symm

/-- Dyadic monomial-count upper bound for `systemIndicator f`: if `M(f_i) <= 2 ^ (m i)` for all
`i`, then `M(g) <= 2 ^ (r + (q - 1) * sum m_i)`. -/
theorem polyMonomCount_systemIndicator_le_dyadic {F : Type*} [Field F] [Fintype F] {N r : Nat}
    (f : Fin r -> MvPolynomial (Fin N) F)
    (hf_nz : forall i : Fin r, Ne (f i) 0)
    (m : Fin r -> Nat) (hm : forall i : Fin r, polyMonomCount (f i) <= 2 ^ (m i)) :
    polyMonomCount (systemIndicator f) <=
      2 ^ (r + (Fintype.card F - 1) * Finset.sum Finset.univ m) := by
  have hbase := polyMonomCount_systemIndicator_le f hf_nz
  exact le_trans (le_trans hbase.1 hbase.2) (dyadic_prod_bound f m hm)

/-- **Theorem 7.1 (Exact Product Form, `0`-Real integer inequality):** Over a finite field `F`
with `q = |F| > 2`, for nonzero polynomials `f_1, ..., f_r` and a rectangular box `Q` inside
`(F \ {0})^N` with nonempty solution locus `V`, every `a in Q` has a solution `b in V` satisfying
`(q - 1)^k <= (q - 2)^k * prod (1 + M(f_i)^{q - 1})` and
`(q - 1)^k <= (q - 2)^k * 2^r * (prod M(f_i))^{q - 1}` where `k = d_H(a, b)`. -/
theorem thm71_system_proximal_exact {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : 2 < Fintype.card F) {N r : Nat}
    (Q : RectBox F N)
    (hQ_nz : forall (i : Fin N) (x : F), Membership.mem (Q i) x -> Ne x 0)
    (f : Fin r -> MvPolynomial (Fin N) F)
    (hf_nz : forall i : Fin r, Ne (f i) 0)
    (hV : (systemSolutions Q f).Nonempty)
    (a : Fin N -> F) (haQ : InRectBox Q a) :
    exists b : Fin N -> F,
      Membership.mem (systemSolutions Q f) b /\
      (Fintype.card F - 1) ^ hammingDist a b <=
        (Fintype.card F - 2) ^ hammingDist a b *
          Finset.prod Finset.univ (fun i : Fin r => 1 + polyMonomCount (f i) ^ (Fintype.card F - 1)) /\
      (Fintype.card F - 1) ^ hammingDist a b <=
        (Fintype.card F - 2) ^ hammingDist a b *
          (2 ^ r * (Finset.prod Finset.univ (fun i : Fin r => polyMonomCount (f i))) ^
            (Fintype.card F - 1)) := by
  let q := Fintype.card F
  have hr : 2 <= q - 1 := by omega
  have hQ_ord : forall (i : Fin N) (u v : F),
      Membership.mem (Q i) u -> Membership.mem (Q i) v -> Ne u v ->
      exists d : Nat, 2 <= d /\ d <= q - 1 /\ u ^ d = v ^ d := by
    intro i u v hu hv _
    refine Exists.intro (q - 1) (And.intro hr (And.intro (le_refl _) ?_))
    rw [FiniteField.pow_card_sub_one_eq_one u (hQ_nz i u hu),
      FiniteField.pow_card_sub_one_eq_one v (hQ_nz i v hv)]
  cases hV with
  | intro c hcV =>
      have hcf := Finset.mem_filter.mp hcV
      have hcQ : InRectBox Q c := (inRectBox_iff_mem_piFinset Q c).mpr hcf.1
      have hgc : Ne (MvPolynomial.eval c (systemIndicator f)) 0 :=
        (eval_systemIndicator_ne_zero_iff f c).mpr hcf.2
      cases thm31_proximal_nonzero_general hr Q hQ_nz hQ_ord hcQ hgc a haQ with
      | intro b hb =>
          have hb_sol : forall i : Fin r, MvPolynomial.eval b (f i) = 0 :=
            (eval_systemIndicator_ne_zero_iff f b).mp hb.2.1
          have hbV : Membership.mem (systemSolutions Q f) b :=
            Finset.mem_filter.mpr (And.intro ((inRectBox_iff_mem_piFinset Q b).mp hb.1) hb_sol)
          have hsub : q - 1 - 1 = q - 2 := by omega
          have hbase := polyMonomCount_systemIndicator_le f hf_nz
          have hbound1 :
              (q - 1) ^ hammingDist a b <=
              (q - 2) ^ hammingDist a b *
                Finset.prod Finset.univ
                  (fun i : Fin r => 1 + polyMonomCount (f i) ^ (q - 1)) := by
            have hraw := hb.2.2.1
            rw [hsub] at hraw
            exact le_trans hraw (Nat.mul_le_mul_left _ hbase.1)
          have hbound2 :
              (q - 1) ^ hammingDist a b <=
              (q - 2) ^ hammingDist a b *
                (2 ^ r * (Finset.prod Finset.univ (fun i : Fin r => polyMonomCount (f i))) ^
                  (q - 1)) :=
            le_trans hbound1 (Nat.mul_le_mul_left _ hbase.2)
          exact Exists.intro b (And.intro hbV (And.intro hbound1 hbound2))

/-- **Theorem 7.1 (Aichinger-Gruenbacher-Hametner 2023, `0`-Real dyadic integer power inequality):**
With `q = |F| > 2`, `M(f_i) <= 2 ^ (m i)`, and nonempty solution locus `V` in a nonzero
rectangular box `Q`, every `a in Q` has a solution `b in V` satisfying
`(q - 1) ^ d_H(a, b) <= (q - 2) ^ d_H(a, b) * 2 ^ (r + (q - 1) * sum m_i)`. -/
theorem thm71_system_proximal {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : 2 < Fintype.card F) {N r : Nat}
    (Q : RectBox F N)
    (hQ_nz : forall (i : Fin N) (x : F), Membership.mem (Q i) x -> Ne x 0)
    (f : Fin r -> MvPolynomial (Fin N) F)
    (hf_nz : forall i : Fin r, Ne (f i) 0)
    (m : Fin r -> Nat) (hm : forall i : Fin r, polyMonomCount (f i) <= 2 ^ (m i))
    (hV : (systemSolutions Q f).Nonempty)
    (a : Fin N -> F) (haQ : InRectBox Q a) :
    exists b : Fin N -> F,
      Membership.mem (systemSolutions Q f) b /\
      (Fintype.card F - 1) ^ hammingDist a b <=
        (Fintype.card F - 2) ^ hammingDist a b *
          2 ^ (r + (Fintype.card F - 1) * Finset.sum Finset.univ m) := by
  cases thm71_system_proximal_exact hq Q hQ_nz f hf_nz hV a haQ with
  | intro b hb =>
      exact Exists.intro b
        (And.intro hb.1 (le_trans hb.2.2 (Nat.mul_le_mul_left _ (dyadic_prod_bound f m hm))))

/-- **Corollary 7.2 (Aichinger-Gruenbacher-Hametner 2023, Chevalley-type non-uniqueness):**
Over a finite field `F` with `q = |F| > 2`, if `Q = prod A_i` inside `(F \ {0})^N` has
`|A_i| > 1` for all `i`, `M(f_i) <= 2 ^ (m i)`, and
`(q - 2) ^ N * 2 ^ (r + (q - 1) * sum m_i) < (q - 1) ^ N`, then the common-zero locus `V` is not
a singleton (every solution `c in V` admits a distinct solution `b in V`, and `|V| != 1`). -/
theorem cor72_system_non_unique {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : 2 < Fintype.card F) {N r : Nat}
    (Q : RectBox F N)
    (hQ_nz : forall (i : Fin N) (x : F), Membership.mem (Q i) x -> Ne x 0)
    (hQ_gt1 : forall i : Fin N, 1 < (Q i).card)
    (f : Fin r -> MvPolynomial (Fin N) F)
    (hf_nz : forall i : Fin r, Ne (f i) 0)
    (m : Fin r -> Nat) (hm : forall i : Fin r, polyMonomCount (f i) <= 2 ^ (m i))
    (hN_gt :
      (Fintype.card F - 2) ^ N * 2 ^ (r + (Fintype.card F - 1) * Finset.sum Finset.univ m) <
      (Fintype.card F - 1) ^ N) :
    (forall c : Fin N -> F, Membership.mem (systemSolutions Q f) c ->
      exists b : Fin N -> F, Membership.mem (systemSolutions Q f) b /\ Ne b c) /\
    Ne (systemSolutions Q f).card 1 := by
  have hnot_sing : forall c : Fin N -> F, Membership.mem (systemSolutions Q f) c ->
      exists b : Fin N -> F, Membership.mem (systemSolutions Q f) b /\ Ne b c := by
    intro c hcV
    have hcQ : InRectBox Q c :=
      (inRectBox_iff_mem_piFinset Q c).mpr (Finset.mem_filter.mp hcV).1
    have hdiff_ex : forall i : Fin N, exists y : F, Membership.mem (Q i) y /\ Ne y (c i) := by
      intro i
      have hcard_er : 0 < ((Q i).erase (c i)).card := by
        rw [Finset.card_erase_of_mem (hcQ i)]
        have := hQ_gt1 i
        omega
      cases Finset.card_pos.mp hcard_er with
      | intro y hy =>
          have hyP := Finset.mem_erase.mp hy
          exact Exists.intro y (And.intro hyP.2 hyP.1)
    let a : Fin N -> F := fun i => Classical.choose (hdiff_ex i)
    have haQ : InRectBox Q a := fun i => (Classical.choose_spec (hdiff_ex i)).1
    have hac_ne : forall i : Fin N, Ne (a i) (c i) :=
      fun i => (Classical.choose_spec (hdiff_ex i)).2
    have hdist_ac : hammingDist a c = N := by
      unfold hammingDist
      have hfilt : Finset.univ.filter (fun i : Fin N => Ne (a i) (c i)) = Finset.univ := by
        ext i
        simp [hac_ne i]
      rw [hfilt, Finset.card_univ, Fintype.card_fin]
    cases thm71_system_proximal hq Q hQ_nz f hf_nz m hm (Exists.intro c hcV) a haQ with
    | intro b hb =>
        refine Exists.intro b (And.intro hb.1 ?_)
        intro hbc
        have hdist_ab : hammingDist a b = N := by rw [hbc, hdist_ac]
        have hle := hb.2
        rw [hdist_ab] at hle
        omega
  refine And.intro hnot_sing ?_
  intro hcard1
  cases Finset.card_eq_one.mp hcard1 with
  | intro c hc =>
      have hcV : Membership.mem (systemSolutions Q f) c := by
        rw [hc]
        exact Finset.mem_singleton_self c
      cases hnot_sing c hcV with
      | intro b hb =>
          have hb_mem := hb.1
          rw [hc] at hb_mem
          exact hb.2 (Finset.mem_singleton.mp hb_mem)

/-- **Schauz-Brink Contrast Corollary (Paper p. 15):** Over `F_3 = ZMod 3`, on the nonzero box
`Q = (F_3 \ {0})^N`, any system of `r` nonzero binomials (`M(f_i) <= 2`) in `N > 3 * r` variables
never has a unique solution in `Q`, regardless of how high the polynomial degrees `deg(f_i)` are. -/
theorem cor72_f3_binomials_non_unique {N r : Nat}
    (f : Fin r -> MvPolynomial (Fin N) (ZMod 3))
    (hf_nz : forall i : Fin r, Ne (f i) 0)
    (hf_binom : forall i : Fin r, polyMonomCount (f i) <= 2)
    (hN : 3 * r < N) :
    let Q : RectBox (ZMod 3) N := fun _ => ({(1 : ZMod 3), (2 : ZMod 3)} : Finset (ZMod 3))
    (forall c : Fin N -> ZMod 3, Membership.mem (systemSolutions Q f) c ->
      exists b : Fin N -> ZMod 3, Membership.mem (systemSolutions Q f) b /\ Ne b c) /\
    Ne (systemSolutions Q f).card 1 := by
  dsimp only
  let Q : RectBox (ZMod 3) N := fun _ => ({(1 : ZMod 3), (2 : ZMod 3)} : Finset (ZMod 3))
  have hcard3 : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  have hq : 2 < Fintype.card (ZMod 3) := by rw [hcard3]; omega
  have hQ_nz : forall (i : Fin N) (x : ZMod 3), Membership.mem (Q i) x -> Ne x 0 := by
    intro _ x hx
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx
    cases hx with
    | inl h1 => rw [h1]; decide
    | inr h2 => rw [h2]; decide
  have hQ_gt1 : forall i : Fin N, 1 < (Q i).card := by
    intro _
    dsimp [Q]
    decide
  have hN_gt :
      (Fintype.card (ZMod 3) - 2) ^ N *
        2 ^ (r + (Fintype.card (ZMod 3) - 1) * Finset.sum Finset.univ (fun _ : Fin r => 1)) <
      (Fintype.card (ZMod 3) - 1) ^ N := by
    rw [hcard3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have hexp : r + 2 * r = 3 * r := by ring
    simp only [Nat.reduceSub, one_pow, one_mul, hexp]
    exact Nat.pow_lt_pow_right (by omega) hN
  exact cor72_system_non_unique hq Q hQ_nz hQ_gt1 f hf_nz (fun _ => 1)
    (fun i => by simpa using hf_binom i) hN_gt

end PNP.Aichinger23SparsePolyPITAndSystems
