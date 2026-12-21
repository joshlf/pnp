/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Ternary Square-Free Words, k-Thue Sequences, and Disjoint Interleaving (Kranjc et al. 2015)

This module provides the self-contained, zero-Mathlib foundational core for the formalization of:
- Jaka Kranjc, Borut Luzar, Martina Mockovciakova, and Roman Sotak,
  *"On a generalization of Thue sequences"*,
  *The Electronic Journal of Combinatorics*, Vol. 22(2) (2015), Paper P2.33,
  `doi:10.37236/4817`.

## Main Components

1. **Infinite and Finite `k`-Thue Sequence Definitions (Section 1):**
   - `HasRepetitionInf`, `IsThueInf`, `subseqInf`, `IsKThueInf` for infinite sequences
     `Nat -> alpha`.
   - `HasRepetitionFin`, `IsThueFin`, `HasJRepetitionFin`, `IsKThueFin`, `reverseFin`, and
     computable checkers `isJThueBool`, `isKThueFinBool`.
   - Section 1 examples (`a b d c b c` is `1`-Thue but not `2`-Thue; `a b c a d b` is `2`-Thue
     but not `3`-Thue).
2. **General `(k + 1)`-Symbol Length Bound and `k = 2` Uniqueness (Section 2):**
   - `kThue_kPlusOne_sym_len_le`: every finite `k`-Thue sequence on `k + 1` symbols has length at
     most `2 * k + 1` (Section 1 lower bound requiring at least `k + 2` symbols for arbitrarily
     long `k`-Thue sequences).
   - `twoThue_threeSym_len_le_five` and `twoThue_threeSym_len_five_unique`: every `3`-symbol
     `2`-Thue sequence has length at most `5`, and any length-`5` word has the unique pattern
     `(x, y, z, x, y)` with `x, y, z` pairwise distinct (inline foundation for Lemma 7 and
     Corollary 15).
3. **Inline Infinite Ternary Square-Free Word (Section 3):**
   - Binary Thue-Morse sequence `thueMorse : Nat -> Bool` with an elementary proof of
     overlap-freeness (`thueMorse_overlap_free`).
   - Exact zero-position enumeration `tmZeroPos q = 2 * q + (if thueMorse q then 1 else 0)` and
     gap word `triWord : Nat -> Tri` with full proof `triWord_isThueInf` (`triWord 0 = Tri.alpha`).
4. **Inline Zero-Black-Box Lemma 8, `tau_1`, and Repaired Lemma 9 (Section 4):**
   - General disjoint-alphabet interleaving theorem (`lemma8_interleave_thue`, Havet et al. 2010)
     proved inline via left-projection factorization.
   - Infinite 4-symbol sequence `tau1Of w : Nat -> Quad` formed by inserting `delta` between
     adjacent `alpha` and `gamma` symbols, its nonrepetitiveness (`tau1Of_isThueInf`), strict
     `{alpha, gamma} <-> {beta, delta}` alternation (`tau1Of_strict_alternation`), and the repaired
     **Lemma 9** (`lemma9_odd_equal_endpoints`) using the full index range `{i + 1 .. i + 2k - 2}`.
-/

set_option autoImplicit false

namespace PNP.KranjcLMS15TernarySquareFreeCore

/-! ## Section 1: Core Definitions of Infinite and Finite k-Thue Sequences -/

/-- Convert a list `xs` into a finite sequence `Fin xs.length -> alpha`. -/
def listToFin {alpha : Type} (xs : List alpha) : Fin xs.length -> alpha :=
  fun i => xs[i.val]'i.isLt

/-- An infinite sequence `S : Nat -> alpha` contains a contiguous repetition (square) `u u` of
positive block length `t`. -/
def HasRepetitionInf {alpha : Type} (S : Nat -> alpha) : Prop :=
  Exists fun i => Exists fun t =>
    0 < t /\ forall m, m < t -> S (i + m) = S (i + t + m)

/-- An infinite sequence `S : Nat -> alpha` is Thue (nonrepetitive / square-free). -/
def IsThueInf {alpha : Type} (S : Nat -> alpha) : Prop :=
  Not (HasRepetitionInf S)

/-- The `j`-subsequence of an infinite sequence `S` starting at index `i`. -/
def subseqInf {alpha : Type} (S : Nat -> alpha) (i j : Nat) : Nat -> alpha :=
  fun m => S (i + m * j)

/-- An infinite sequence `S` is `k`-Thue if every `j`-subsequence (`1 <= j <= k`) is Thue. -/
def IsKThueInf {alpha : Type} (k : Nat) (S : Nat -> alpha) : Prop :=
  forall j, 1 <= j -> j <= k -> forall i, IsThueInf (subseqInf S i j)

/-- Equivalent direct formulation of `IsKThueInf` without intermediate `subseqInf` closures. -/
theorem isKThueInf_iff {alpha : Type} (k : Nat) (S : Nat -> alpha) :
    IsKThueInf k S <->
      forall j, 1 <= j -> j <= k ->
        forall i t, 0 < t ->
          Not (forall m, m < t -> S (i + m * j) = S (i + (t + m) * j)) := by
  constructor
  . intro h j hj1 hjk i t ht hrep
    apply h j hj1 hjk i
    refine Exists.intro 0 (Exists.intro t (And.intro ht ?_))
    intro m hm
    simpa [subseqInf, Nat.zero_add] using hrep m hm
  . intro h j hj1 hjk i hrep
    cases hrep with
    | intro s hs =>
      cases hs with
      | intro t ht =>
        apply h j hj1 hjk (i + s * j) t ht.1
        intro m hm
        have h1 := ht.2 m hm
        simp only [subseqInf] at h1
        have heq1 : i + (s + m) * j = i + s * j + m * j := by
          rw [Nat.add_mul, Nat.add_assoc]
        have heq2 : i + (s + t + m) * j = i + s * j + (t + m) * j := by
          rw [Nat.add_assoc s t m, Nat.add_mul, Nat.add_assoc]
        rw [<- heq1, <- heq2]
        exact h1

/-- An infinite sequence is `1`-Thue if and only if it is Thue. -/
theorem isKThueInf_one_iff {alpha : Type} (S : Nat -> alpha) :
    IsKThueInf 1 S <-> IsThueInf S := by
  rw [isKThueInf_iff]
  constructor
  . intro h hrep
    cases hrep with
    | intro i hi =>
      cases hi with
      | intro t ht =>
        apply h 1 (Nat.le_refl 1) (Nat.le_refl 1) i t ht.1
        intro m hm
        simpa [Nat.mul_one, Nat.add_assoc] using ht.2 m hm
  . intro h j hj1 hjk i t ht hrep
    have hj : j = 1 := by omega
    subst hj
    apply h
    refine Exists.intro i (Exists.intro t (And.intro ht ?_))
    intro m hm
    simpa [Nat.mul_one, Nat.add_assoc] using hrep m hm

/-- Applying an injective symbol map preserves infinite `k`-Thue-ness. -/
theorem isKThueInf_comp_inj {alpha beta : Type} {k : Nat} {S : Nat -> alpha}
    {f : alpha -> beta} (hinj : forall x y, f x = f y -> x = y)
    (hS : IsKThueInf k S) : IsKThueInf k (fun n => f (S n)) := by
  rw [isKThueInf_iff] at hS |-
  intro j hj1 hjk i t ht hrep
  apply hS j hj1 hjk i t ht
  intro m hm
  exact hinj _ _ (hrep m hm)

/-- Shifting an infinite `k`-Thue sequence left by any offset preserves `k`-Thue-ness. -/
theorem isKThueInf_shift {alpha : Type} {k : Nat} {S : Nat -> alpha}
    (d : Nat) (hS : IsKThueInf k S) : IsKThueInf k (fun n => S (d + n)) := by
  rw [isKThueInf_iff] at hS |-
  intro j hj1 hjk i t ht hrep
  apply hS j hj1 hjk (d + i) t ht
  intro m hm
  simpa [Nat.add_assoc] using hrep m hm

/-- A finite sequence `w : Fin n -> alpha` contains a contiguous repetition (square) `u u` of
positive block length `t`. -/
def HasRepetitionFin {alpha : Type} {n : Nat} (w : Fin n -> alpha) : Prop :=
  Exists fun i => Exists fun t =>
    0 < t /\ i + 2 * t <= n /\
      forall m, m < t -> forall (h1 : i + m < n) (h2 : i + t + m < n),
        w (Fin.mk (i + m) h1) = w (Fin.mk (i + t + m) h2)

/-- A finite sequence `w : Fin n -> alpha` is Thue (nonrepetitive / square-free). -/
def IsThueFin {alpha : Type} {n : Nat} (w : Fin n -> alpha) : Prop :=
  Not (HasRepetitionFin w)

/-- A finite sequence `w : Fin n -> alpha` contains a repetition in some `j`-subsequence. -/
def HasJRepetitionFin {alpha : Type} {n : Nat} (j : Nat) (w : Fin n -> alpha) : Prop :=
  Exists fun i => Exists fun t =>
    0 < t /\ i + (2 * t - 1) * j < n /\
      forall m, m < t ->
        forall (h1 : i + m * j < n) (h2 : i + (t + m) * j < n),
          w (Fin.mk (i + m * j) h1) = w (Fin.mk (i + (t + m) * j) h2)

/-- A finite sequence `w : Fin n -> alpha` is `k`-Thue if every `j`-subsequence (`1 <= j <= k`)
is Thue. -/
def IsKThueFin {alpha : Type} {n : Nat} (k : Nat) (w : Fin n -> alpha) : Prop :=
  forall j, 1 <= j -> j <= k -> Not (HasJRepetitionFin j w)

/-- Every finite prefix of an infinite `k`-Thue sequence is finite `k`-Thue. -/
theorem isKThueFin_prefix_of_inf {alpha : Type} {k : Nat} {S : Nat -> alpha}
    (hS : IsKThueInf k S) (L : Nat) :
    IsKThueFin k (fun i : Fin L => S i.val) := by
  rw [isKThueInf_iff] at hS
  intro j hj1 hjk hrep
  cases hrep with
  | intro i hi =>
    cases hi with
    | intro t ht =>
      apply hS j hj1 hjk i t ht.1
      intro m hm
      have h1 : m * j <= (2 * t - 1) * j := Nat.mul_le_mul_right j (by omega)
      have h2 : (t + m) * j <= (2 * t - 1) * j := Nat.mul_le_mul_right j (by omega)
      exact ht.2.2 m hm (by omega) (by omega)

/-- A finite sequence is `1`-Thue if and only if it is Thue. -/
theorem isKThueFin_one_iff {alpha : Type} {n : Nat} (w : Fin n -> alpha) :
    IsKThueFin 1 w <-> IsThueFin w := by
  constructor
  . intro h hrep
    apply h 1 (Nat.le_refl 1) (Nat.le_refl 1)
    cases hrep with
    | intro i hi =>
      cases hi with
      | intro t ht =>
        refine Exists.intro i (Exists.intro t (And.intro ht.1 (And.intro (by omega) ?_)))
        intro m hm h1 h2
        have hEq := ht.2.2 m hm (by omega) (by omega)
        have hf1 : Fin.mk (i + m * 1) h1 = Fin.mk (i + m) (by omega) := by
          apply Fin.ext; simp
        have hf2 : Fin.mk (i + (t + m) * 1) h2 = Fin.mk (i + t + m) (by omega) := by
          apply Fin.ext; simp [Nat.add_assoc]
        rw [hf1, hf2]
        exact hEq
  . intro h j hj1 hjk hrep
    have hj : j = 1 := by omega
    subst hj
    apply h
    cases hrep with
    | intro i hi =>
      cases hi with
      | intro t ht =>
        refine Exists.intro i (Exists.intro t (And.intro ht.1 (And.intro (by omega) ?_)))
        intro m hm h1 h2
        have hEq := ht.2.2 m hm (by omega) (by omega)
        have hf1 : Fin.mk (i + m * 1) (by omega) = Fin.mk (i + m) h1 := by
          apply Fin.ext; simp
        have hf2 : Fin.mk (i + (t + m) * 1) (by omega) = Fin.mk (i + t + m) h2 := by
          apply Fin.ext; simp [Nat.add_assoc]
        rw [<- hf1, <- hf2]
        exact hEq

/-- Applying an injective symbol map preserves finite `k`-Thue-ness. -/
theorem isKThueFin_comp_inj {alpha beta : Type} {n k : Nat} {w : Fin n -> alpha}
    {f : alpha -> beta} (hinj : forall x y, f x = f y -> x = y)
    (hw : IsKThueFin k w) : IsKThueFin k (fun i => f (w i)) := by
  intro j hj1 hjk hrep
  apply hw j hj1 hjk
  cases hrep with
  | intro i hi =>
    cases hi with
    | intro t ht =>
      refine Exists.intro i (Exists.intro t (And.intro ht.1 (And.intro ht.2.1 ?_)))
      intro m hm h1 h2
      exact hinj _ _ (ht.2.2 m hm h1 h2)

/-- Reverse of a finite sequence `w : Fin n -> alpha`. -/
def reverseFin {alpha : Type} {n : Nat} (w : Fin n -> alpha) : Fin n -> alpha :=
  fun i => w (Fin.mk (n - 1 - i.val) (by omega))

/-- Reversing a finite sequence preserves `k`-Thue-ness. -/
theorem isKThueFin_reverse {alpha : Type} {n k : Nat} {w : Fin n -> alpha}
    (hw : IsKThueFin k w) : IsKThueFin k (reverseFin w) := by
  intro j hj1 hjk hrep
  apply hw j hj1 hjk
  cases hrep with
  | intro i hi =>
    cases hi with
    | intro t ht =>
      let i' := n - 1 - (i + (2 * t - 1) * j)
      refine Exists.intro i' (Exists.intro t (And.intro ht.1 (And.intro (by omega) ?_)))
      intro m hm h1 h2
      have hmul1 : (t - 1 - m) * j <= (2 * t - 1) * j := Nat.mul_le_mul_right j (by omega)
      have hmul2 : (t + (t - 1 - m)) * j <= (2 * t - 1) * j := Nat.mul_le_mul_right j (by omega)
      have hrev := ht.2.2 (t - 1 - m) (by omega) (by omega) (by omega)
      simp only [reverseFin] at hrev
      have hidx1 : n - 1 - (i + (t - 1 - m) * j) = i' + (t + m) * j := by
        have hsum : (t - 1 - m) * j + (t + m) * j = (2 * t - 1) * j := by
          rw [<- Nat.add_mul]; congr 1; omega
        omega
      have hidx2 : n - 1 - (i + (t + (t - 1 - m)) * j) = i' + m * j := by
        have hsum : (t + (t - 1 - m)) * j + m * j = (2 * t - 1) * j := by
          rw [<- Nat.add_mul]; congr 1; omega
        omega
      have hf1 : Fin.mk (i' + m * j) h1 =
          Fin.mk (n - 1 - (i + (t + (t - 1 - m)) * j)) (by omega) := by
        apply Fin.ext; exact hidx2.symm
      have hf2 : Fin.mk (i' + (t + m) * j) h2 =
          Fin.mk (n - 1 - (i + (t - 1 - m) * j)) (by omega) := by
        apply Fin.ext; exact hidx1.symm
      rw [hf1, hf2]
      exact hrev.symm

/-- Reversing a finite sequence preserves Thue-ness. -/
theorem isThueFin_reverse {alpha : Type} {n : Nat} {w : Fin n -> alpha}
    (hw : IsThueFin w) : IsThueFin (reverseFin w) := by
  rw [<- isKThueFin_one_iff] at hw |-
  exact isKThueFin_reverse hw

/-- Computable Boolean checker for finite `j`-subsequence repetition freedom. -/
def isJThueBool {alpha : Type} [DecidableEq alpha] {n : Nat} (j : Nat)
    (w : Fin n -> alpha) : Bool :=
  (List.range n).all fun i =>
    (List.range n).all fun t =>
      if ht : 0 < t then
        if hbd : i + (2 * t - 1) * j < n then
          !(List.range t).all (fun m =>
            if hm : m < t then
              have h1 : m * j <= (2 * t - 1) * j := Nat.mul_le_mul_right j (by omega)
              have h2 : (t + m) * j <= (2 * t - 1) * j := Nat.mul_le_mul_right j (by omega)
              decide (w (Fin.mk (i + m * j) (by omega)) = w (Fin.mk (i + (t + m) * j) (by omega)))
            else true)
        else true
      else true

/-- Soundness and completeness of `isJThueBool` for `j >= 1`. -/
theorem isJThueBool_eq_true_iff {alpha : Type} [DecidableEq alpha] {n : Nat}
    {j : Nat} (hj : 1 <= j) (w : Fin n -> alpha) :
    isJThueBool j w = true <-> Not (HasJRepetitionFin j w) := by
  constructor
  . intro h hrep
    cases hrep with
    | intro i hi =>
      cases hi with
      | intro t ht =>
        have hi_lt : i < n := by
          have h1 : 1 <= (2 * t - 1) * j := Nat.mul_pos (by omega) (by omega)
          omega
        have ht_lt : t < n := by
          have h1 : 2 * t - 1 <= (2 * t - 1) * j := Nat.le_mul_of_pos_right _ (by omega)
          omega
        have hstep1 := (List.all_eq_true.mp h) i (List.mem_range.mpr hi_lt)
        have hstep2 := (List.all_eq_true.mp hstep1) t (List.mem_range.mpr ht_lt)
        have ht_pos : 0 < t := ht.1
        have hbd : i + (2 * t - 1) * j < n := ht.2.1
        simp only [ht_pos, hbd, dite_true, Bool.not_eq_true'] at hstep2
        have hall : (List.range t).all (fun m =>
            if hm : m < t then
              have h1 : m * j <= (2 * t - 1) * j := Nat.mul_le_mul_right j (by omega)
              have h2 : (t + m) * j <= (2 * t - 1) * j := Nat.mul_le_mul_right j (by omega)
              decide (w (Fin.mk (i + m * j) (by omega)) = w (Fin.mk (i + (t + m) * j) (by omega)))
            else true) = true := by
          rw [List.all_eq_true]
          intro m hm
          have hmlt : m < t := List.mem_range.mp hm
          simp only [hmlt, dite_true, decide_eq_true_eq]
          exact ht.2.2 m hmlt _ _
        rw [hall] at hstep2
        cases hstep2
  . intro h
    rw [isJThueBool, List.all_eq_true]
    intro i _
    rw [List.all_eq_true]
    intro t _
    by_cases ht : 0 < t
    . by_cases hbd : i + (2 * t - 1) * j < n
      . simp only [ht, hbd, dite_true, Bool.not_eq_true']
        cases hall : (List.range t).all (fun m =>
            if hm : m < t then
              have h1 : m * j <= (2 * t - 1) * j := Nat.mul_le_mul_right j (by omega)
              have h2 : (t + m) * j <= (2 * t - 1) * j := Nat.mul_le_mul_right j (by omega)
              decide (w (Fin.mk (i + m * j) (by omega)) = w (Fin.mk (i + (t + m) * j) (by omega)))
            else true) with
        | false => rfl
        | true =>
          exfalso
          apply h
          refine Exists.intro i (Exists.intro t (And.intro ht (And.intro hbd ?_)))
          intro m hm h1 h2
          have hmem := (List.all_eq_true.mp hall) m (List.mem_range.mpr hm)
          simp only [hm, dite_true, decide_eq_true_eq] at hmem
          exact hmem
      . simp only [ht, hbd, dite_true, dite_false]
    . simp only [ht, dite_false]

/-- Computable Boolean checker for finite `k`-Thue-ness. -/
def isKThueFinBool {alpha : Type} [DecidableEq alpha] {n : Nat} (k : Nat)
    (w : Fin n -> alpha) : Bool :=
  (List.range k).all fun r => isJThueBool (r + 1) w

/-- Soundness and completeness of `isKThueFinBool`. -/
theorem isKThueFinBool_eq_true_iff {alpha : Type} [DecidableEq alpha] {n : Nat}
    (k : Nat) (w : Fin n -> alpha) :
    isKThueFinBool k w = true <-> IsKThueFin k w := by
  constructor
  . intro h j hj1 hjk
    have hr := (List.all_eq_true.mp h) (j - 1) (List.mem_range.mpr (by omega))
    have heq : j - 1 + 1 = j := by omega
    rw [heq] at hr
    exact (isJThueBool_eq_true_iff hj1 w).mp hr
  . intro h
    rw [isKThueFinBool, List.all_eq_true]
    intro r hr
    have hrlt : r < k := List.mem_range.mp hr
    exact (isJThueBool_eq_true_iff (by omega) w).mpr (h (r + 1) (by omega) (by omega))

/-- Section 1 example 1 (`a b d c b c`): Thue (`1`-Thue), but not `2`-Thue (`b c c`). -/
theorem section1_example_abdc_bc :
    let w : Fin 6 -> Fin 4 := listToFin [0, 1, 3, 2, 1, 2]
    IsThueFin w /\ Not (IsKThueFin 2 w) := by
  intro w
  constructor
  . rw [<- isKThueFin_one_iff, <- isKThueFinBool_eq_true_iff]
    decide
  . intro h2
    have hbool : isKThueFinBool 2 w = true := (isKThueFinBool_eq_true_iff 2 w).mpr h2
    have hfalse : isKThueFinBool 2 w = false := by decide
    rw [hfalse] at hbool
    cases hbool

/-- Section 1 example 2 (`a b c a d b`): `2`-Thue, but not `3`-Thue (`a a` at indices 0, 3). -/
theorem section1_example_abcadb :
    let w : Fin 6 -> Fin 4 := listToFin [0, 1, 2, 0, 3, 1]
    IsKThueFin 2 w /\ Not (IsKThueFin 3 w) := by
  intro w
  constructor
  . rw [<- isKThueFinBool_eq_true_iff]
    decide
  . intro h3
    have hbool : isKThueFinBool 3 w = true := (isKThueFinBool_eq_true_iff 3 w).mpr h3
    have hfalse : isKThueFinBool 3 w = false := by decide
    rw [hfalse] at hbool
    cases hbool

/-! ## Section 2: General (k + 1)-Symbol Length Bound and 3-Symbol 2-Thue Uniqueness -/

/-- In any finite `k`-Thue sequence, two indices at distance `1 <= q - p <= k` carry distinct
symbols. -/
theorem kThue_distinct_within_k {alpha : Type} {n k : Nat} {w : Fin n -> alpha}
    (hw : IsKThueFin k w) {p q : Fin n} (hpq : p.val < q.val) (hdist : q.val - p.val <= k) :
    Not (w p = w q) := by
  intro heq
  apply hw (q.val - p.val) (by omega) hdist
  refine Exists.intro p.val (Exists.intro 1 (And.intro (by omega) (And.intro (by omega) ?_)))
  intro m hm h1 h2
  have hm0 : m = 0 := by omega
  subst hm0
  have hf1 : Fin.mk (p.val + 0 * (q.val - p.val)) h1 = p := by apply Fin.ext; simp
  have hf2 : Fin.mk (p.val + (1 + 0) * (q.val - p.val)) h2 = q := by apply Fin.ext; simp; omega
  rw [hf1, hf2]
  exact heq

/-- Transposition on `Fin m` swapping `u` and `v`. -/
private def finSwap {m : Nat} (u v z : Fin m) : Fin m :=
  if z = u then v else if z = v then u else z

/-- `finSwap u v` is an involution. -/
private theorem finSwap_invol {m : Nat} (u v z : Fin m) : finSwap u v (finSwap u v z) = z := by
  simp only [finSwap]
  by_cases h1 : z = u
  . subst h1
    by_cases h2 : v = z
    . subst h2; simp
    . simp [h2]
  . by_cases h2 : z = v
    . subst h2; simp [h1]
    . simp [h1, h2]

/-- `finSwap u v` is injective. -/
private theorem finSwap_inj {m : Nat} (u v a b : Fin m) (h : finSwap u v a = finSwap u v b) :
    a = b := by
  have h2 := congrArg (finSwap u v) h
  rw [finSwap_invol, finSwap_invol] at h2
  exact h2

/-- Pigeonhole surjectivity on `Fin m`: every injective map `Fin m -> Fin m` is surjective. -/
theorem fin_inj_surj :
    forall {m : Nat} (f : Fin m -> Fin m),
      (forall a b, f a = f b -> a = b) ->
      forall y : Fin m, Exists fun x => f x = y := by
  intro m
  induction m with
  | zero => intro _ _ y; exact Fin.elim0 y
  | succ m ih =>
    intro f hinj y
    let last : Fin (m + 1) := Fin.mk m (Nat.lt_succ_self m)
    by_cases hy : f last = y
    . exact Exists.intro last hy
    . let sw := finSwap (f last) last
      have hsw_last : sw (f last) = last := by
        simp only [sw, finSwap, ite_true]
      have hsw_lt : forall z : Fin (m + 1), Not (z = f last) -> (sw z).val < m := by
        intro z hz
        have hne : Not (sw z = last) := by
          intro hEq
          rw [<- hsw_last] at hEq
          exact hz (finSwap_inj _ _ _ _ hEq)
        have hlt := (sw z).isLt
        have hval_ne : Not ((sw z).val = m) := fun h => hne (Fin.ext h)
        omega
      let g : Fin m -> Fin m := fun x =>
        Fin.mk (sw (f (Fin.mk x.val (Nat.lt_succ_of_lt x.isLt)))).val
          (hsw_lt _ (fun hEq => by
            have h1 := congrArg Fin.val (hinj _ _ hEq)
            exact Nat.ne_of_lt x.isLt h1))
      have hg_inj : forall a b, g a = g b -> a = b := by
        intro a b hab
        have hv_val := Fin.val_eq_of_eq hab
        have hv : sw (f (Fin.mk a.val (Nat.lt_succ_of_lt a.isLt))) =
            sw (f (Fin.mk b.val (Nat.lt_succ_of_lt b.isLt))) := Fin.ext hv_val
        have hf_eq : f (Fin.mk a.val (Nat.lt_succ_of_lt a.isLt)) =
            f (Fin.mk b.val (Nat.lt_succ_of_lt b.isLt)) := finSwap_inj _ _ _ _ hv
        have hab_val := Fin.val_eq_of_eq (hinj _ _ hf_eq)
        exact Fin.ext hab_val
      have hy_ne : Not (y = f last) := fun h => hy h.symm
      cases ih g hg_inj (Fin.mk (sw y).val (hsw_lt y hy_ne)) with
      | intro x hx =>
        refine Exists.intro (Fin.mk x.val (Nat.lt_succ_of_lt x.isLt)) ?_
        have hx_val := Fin.val_eq_of_eq hx
        exact finSwap_inj _ _ _ _ (Fin.ext hx_val)

/-- Pigeonhole on `Fin`: there is no injective map `Fin n -> Fin m` when `m < n`. -/
theorem fin_no_inj_of_lt {n m : Nat} (hmn : m < n) (f : Fin n -> Fin m) :
    Not (forall a b, f a = f b -> a = b) := by
  intro hinj
  let g : Fin m -> Fin m := fun x => f (Fin.mk x.val (by omega))
  have hg_inj : forall a b, g a = g b -> a = b := by
    intro a b hab
    have hfin := hinj (Fin.mk a.val (by omega)) (Fin.mk b.val (by omega)) hab
    have hval := Fin.val_eq_of_eq hfin
    exact Fin.ext hval
  cases fin_inj_surj g hg_inj (f (Fin.mk m hmn)) with
  | intro x hx =>
    have hval : x.val = m := Fin.val_eq_of_eq (hinj (Fin.mk x.val (by omega)) (Fin.mk m hmn) hx)
    have hxlt : x.val < m := x.isLt
    omega

/-- In any finite `k`-Thue sequence on `k + 1` symbols, symbols must repeat with period `k + 1`:
`w (i + k + 1) = w i` whenever `i + k + 1 < n`. -/
theorem kThue_kPlusOne_sym_periodic {n k : Nat} {w : Fin n -> Fin (k + 1)}
    (hw : IsKThueFin k w) (i : Nat) (hi : i + k + 1 < n) :
    w (Fin.mk (i + k + 1) hi) = w (Fin.mk i (by omega)) := by
  let block : Fin (k + 1) -> Fin (k + 1) := fun r => w (Fin.mk (i + r.val) (by omega))
  have hblock_inj : forall a b, block a = block b -> a = b := by
    intro a b hab
    have ha_lt : a.val < k + 1 := a.isLt
    have hb_lt : b.val < k + 1 := b.isLt
    cases Nat.lt_trichotomy a.val b.val with
    | inl hlt =>
      exfalso
      exact kThue_distinct_within_k hw
        (p := Fin.mk (i + a.val) (by omega)) (q := Fin.mk (i + b.val) (by omega))
        (by simp; omega) (by simp; omega) hab
    | inr hge =>
      cases hge with
      | inl heq => exact Fin.ext heq
      | inr hgt =>
        exfalso
        exact kThue_distinct_within_k hw
          (p := Fin.mk (i + b.val) (by omega)) (q := Fin.mk (i + a.val) (by omega))
          (by simp; omega) (by simp; omega) hab.symm
  cases fin_inj_surj block hblock_inj (w (Fin.mk (i + k + 1) hi)) with
  | intro r hr =>
    have hr_lt : r.val < k + 1 := r.isLt
    cases hr0 : r.val with
    | zero =>
      rw [<- hr]
      simp only [block]
      congr 1
      apply Fin.ext
      simp [hr0]
    | succ r' =>
      exfalso
      exact kThue_distinct_within_k hw
        (p := Fin.mk (i + r.val) (by omega)) (q := Fin.mk (i + k + 1) hi)
        (by dsimp; omega) (by dsimp; omega) hr

/-- General `(k + 1)`-symbol lower bound (Section 1): every finite `k`-Thue sequence (`k >= 1`)
on `k + 1` symbols has length at most `2 * k + 1`. Hence arbitrarily long `k`-Thue sequences
require at least `k + 2` symbols. -/
theorem kThue_kPlusOne_sym_len_le {n k : Nat} (hk : 1 <= k)
    (w : Fin n -> Fin (k + 1)) (hw : IsKThueFin k w) : n <= 2 * k + 1 := by
  cases Nat.lt_or_ge (2 * k + 1) n with
  | inr hle => exact hle
  | inl hgt =>
    exfalso
    apply hw 1 (Nat.le_refl 1) hk
    refine Exists.intro 0 (Exists.intro (k + 1) (And.intro (by omega) (And.intro (by omega) ?_)))
    intro m hm h1 h2
    have hper := kThue_kPlusOne_sym_periodic hw m (by omega)
    have hf1 : Fin.mk (0 + m * 1) h1 = Fin.mk m (by omega) := by apply Fin.ext; simp
    have hf2 : Fin.mk (0 + (k + 1 + m) * 1) h2 = Fin.mk (m + k + 1) (by omega) := by
      apply Fin.ext; simp; omega
    rw [hf1, hf2]
    exact hper.symm

/-- Specialized `k = 2` bound: every `3`-symbol `2`-Thue sequence has length at most `5`
(inline zero-black-box foundation for Lemma 7 and Corollary 15). -/
theorem twoThue_threeSym_len_le_five {n : Nat}
    (w : Fin n -> Fin 3) (hw : IsKThueFin 2 w) : n <= 5 :=
  kThue_kPlusOne_sym_len_le (k := 2) (by omega) w hw

/-- Every `3`-symbol `2`-Thue sequence of length `5` has pairwise distinct first three symbols
and satisfies `w 3 = w 0` and `w 4 = w 1` (unique up to symbol bijection). -/
theorem twoThue_threeSym_len_five_unique (w : Fin 5 -> Fin 3) (hw : IsKThueFin 2 w) :
    Not (w (Fin.mk 0 (by omega)) = w (Fin.mk 1 (by omega))) /\
    Not (w (Fin.mk 0 (by omega)) = w (Fin.mk 2 (by omega))) /\
    Not (w (Fin.mk 1 (by omega)) = w (Fin.mk 2 (by omega))) /\
    w (Fin.mk 3 (by omega)) = w (Fin.mk 0 (by omega)) /\
    w (Fin.mk 4 (by omega)) = w (Fin.mk 1 (by omega)) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
  . exact kThue_distinct_within_k hw
      (p := Fin.mk 0 (by omega)) (q := Fin.mk 1 (by omega)) (by decide) (by decide)
  . exact kThue_distinct_within_k hw
      (p := Fin.mk 0 (by omega)) (q := Fin.mk 2 (by omega)) (by decide) (by decide)
  . exact kThue_distinct_within_k hw
      (p := Fin.mk 1 (by omega)) (q := Fin.mk 2 (by omega)) (by decide) (by decide)
  . exact kThue_kPlusOne_sym_periodic hw 0 (by omega)
  . exact kThue_kPlusOne_sym_periodic hw 1 (by omega)

/-! ## Section 3: Inline Infinite Ternary Square-Free Word (Thue 1906) -/

/-- The infinite binary Thue-Morse sequence `thueMorse : Nat -> Bool` (`thueMorse 0 = false`,
`thueMorse (2 * n) = thueMorse n`, `thueMorse (2 * n + 1) = !(thueMorse n)`). -/
def thueMorse (n : Nat) : Bool :=
  if h : n = 0 then false
  else
    let prev := thueMorse (n / 2)
    if n % 2 = 0 then prev else !prev
termination_by n
decreasing_by omega

/-- Even-index recurrence for `thueMorse`. -/
theorem thueMorse_two_mul (n : Nat) : thueMorse (2 * n) = thueMorse n := by
  cases n with
  | zero => rfl
  | succ m =>
    rw [thueMorse]
    have hne : Not (2 * (m + 1) = 0) := by omega
    have hmod : (2 * (m + 1)) % 2 = 0 := by omega
    have hdiv : (2 * (m + 1)) / 2 = m + 1 := by omega
    simp only [hne, hmod, hdiv, dite_false, ite_true]

/-- Odd-index recurrence for `thueMorse`. -/
theorem thueMorse_two_mul_add_one (n : Nat) : thueMorse (2 * n + 1) = !(thueMorse n) := by
  rw [thueMorse]
  have hne : Not (2 * n + 1 = 0) := by omega
  have hmod : Not ((2 * n + 1) % 2 = 0) := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp only [hne, hmod, hdiv, dite_false, ite_false]

/-- Adjacent even/odd pairs in `thueMorse` always carry opposite Booleans. -/
theorem thueMorse_even_ne_succ (q : Nat) : Not (thueMorse (2 * q) = thueMorse (2 * q + 1)) := by
  rw [thueMorse_two_mul, thueMorse_two_mul_add_one]
  cases thueMorse q <;> decide

/-- Strictly alternating Boolean sequences satisfy `f (i + m) = (if m % 2 = 0 then f i else !f i)`. -/
private theorem alt_bool_formula {f : Nat -> Bool} {i t : Nat}
    (halt : forall m, m < t -> Not (f (i + m) = f (i + m + 1))) :
    forall m, m <= t -> f (i + m) = (if m % 2 = 0 then f i else !(f i)) := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have hprev := ih (by omega)
    have hne := halt m (by omega)
    have hsucc : f (i + (m + 1)) = !(f (i + m)) := by
      have heq : i + (m + 1) = i + m + 1 := by omega
      rw [heq]
      cases h1 : f (i + m) <;> cases h2 : f (i + m + 1)
      . exfalso; exact hne (h1.trans h2.symm)
      . rfl
      . rfl
      . exfalso; exact hne (h1.trans h2.symm)
    rw [hsucc, hprev]
    by_cases hpar : m % 2 = 0
    . have hpar' : Not ((m + 1) % 2 = 0) := by omega
      simp only [hpar, hpar', ite_true, ite_false]
    . have hpar' : (m + 1) % 2 = 0 := by omega
      simp only [hpar, hpar', ite_true, ite_false, Bool.not_not]

/-- The infinite binary Thue-Morse sequence is overlap-free: no `i` and `t > 0` satisfy
`thueMorse (i + m) = thueMorse (i + t + m)` for all `m <= t`. -/
theorem thueMorse_overlap_free :
    forall t i, 0 < t -> Not (forall m, m <= t -> thueMorse (i + m) = thueMorse (i + t + m)) := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro i ht hrep
    by_cases heven : t % 2 = 0
    . let s := t / 2
      have hs_pos : 0 < s := by omega
      have hs_lt : s < t := by omega
      by_cases hi : i % 2 = 0
      . apply ih s hs_lt (i / 2) hs_pos
        intro r hr
        have h1 := hrep (2 * r) (by omega)
        have heq1 : i + 2 * r = 2 * (i / 2 + r) := by omega
        have heq2 : i + t + 2 * r = 2 * (i / 2 + s + r) := by omega
        rw [heq1, heq2, thueMorse_two_mul, thueMorse_two_mul] at h1
        exact h1
      . apply ih s hs_lt (i / 2) hs_pos
        intro r hr
        have h1 := hrep (2 * r) (by omega)
        have heq1 : i + 2 * r = 2 * (i / 2 + r) + 1 := by omega
        have heq2 : i + t + 2 * r = 2 * (i / 2 + s + r) + 1 := by omega
        rw [heq1, heq2, thueMorse_two_mul_add_one, thueMorse_two_mul_add_one] at h1
        exact Bool.not_inj h1
    . have halt : forall m, m < t -> Not (thueMorse (i + m) = thueMorse (i + m + 1)) := by
        intro m hm heq
        have him_odd : (i + m) % 2 = 1 := by
          cases Nat.mod_two_eq_zero_or_one (i + m) with
          | inl h0 =>
            exfalso
            have h1 : i + m = 2 * ((i + m) / 2) := by omega
            rw [h1] at heq
            exact thueMorse_even_ne_succ ((i + m) / 2) heq
          | inr h1 => exact h1
        have heq_shift : thueMorse (i + t + m) = thueMorse (i + t + m + 1) := by
          have ha := hrep m (by omega)
          have hb := hrep (m + 1) (by omega)
          have hc1 : i + (m + 1) = i + m + 1 := by omega
          have hc2 : i + t + (m + 1) = i + t + m + 1 := by omega
          rw [hc1, hc2] at hb
          rw [<- ha, heq, hb]
        have heven_shift : (i + t + m) % 2 = 0 := by omega
        have h1 : i + t + m = 2 * ((i + t + m) / 2) := by omega
        rw [h1] at heq_shift
        exact thueMorse_even_ne_succ ((i + t + m) / 2) heq_shift
      have hform := alt_bool_formula halt t (Nat.le_refl t)
      simp only [heven, ite_false] at hform
      have h0 := hrep 0 (Nat.zero_le t)
      simp only [Nat.add_zero] at h0
      rw [<- h0] at hform
      cases hval : thueMorse i <;> simp [hval] at hform

/-- Ternary alphabet `{alpha, beta, gamma}` used throughout Kranjc et al. (2015). -/
inductive Tri where
  -- Symbol `alpha`.
  | alpha
  -- Symbol `beta`.
  | beta
  -- Symbol `gamma`.
  | gamma
  deriving DecidableEq, Repr

/-- Closed-form index of the `q`-th `false` entry in `thueMorse`:
since every block `{2*q, 2*q + 1}` contains exactly one `false`, `tmZeroPos q` enumerates
every `false` index of `thueMorse` in strictly increasing order. -/
def tmZeroPos (q : Nat) : Nat :=
  2 * q + (if thueMorse q then 1 else 0)

/-- Every `tmZeroPos q` is indeed a `false` position of `thueMorse`. -/
theorem thueMorse_tmZeroPos (q : Nat) : thueMorse (tmZeroPos q) = false := by
  simp only [tmZeroPos]
  cases hq : thueMorse q with
  | false =>
    simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
    rw [thueMorse_two_mul, hq]
  | true =>
    simp only [ite_true]
    rw [thueMorse_two_mul_add_one, hq]
    rfl

/-- Characterization of all `false` positions in `thueMorse`. -/
theorem thueMorse_eq_false_iff (x : Nat) :
    thueMorse x = false <-> x = tmZeroPos (x / 2) := by
  constructor
  . intro hx
    cases Nat.mod_two_eq_zero_or_one x with
    | inl h0 =>
      have hx2 : x = 2 * (x / 2) := by omega
      have hq : thueMorse (x / 2) = false := by
        rw [<- thueMorse_two_mul, <- hx2]; exact hx
      simp only [tmZeroPos, hq, Bool.false_eq_true, ite_false, Nat.add_zero]
      exact hx2
    | inr h1 =>
      have hx2 : x = 2 * (x / 2) + 1 := by omega
      have hq : thueMorse (x / 2) = true := by
        have hneg : (!thueMorse (x / 2)) = false := by
          rw [<- thueMorse_two_mul_add_one (x / 2), <- hx2]; exact hx
        cases hv : thueMorse (x / 2) <;> simp [hv] at hneg
        rfl
      simp only [tmZeroPos, hq, ite_true]
      exact hx2
  . intro hx
    rw [hx]
    exact thueMorse_tmZeroPos (x / 2)

/-- `tmZeroPos` is strictly increasing with consecutive gaps in `{1, 2, 3}`. -/
theorem tmZeroPos_gap_bounds (q : Nat) :
    tmZeroPos q < tmZeroPos (q + 1) /\ tmZeroPos (q + 1) <= tmZeroPos q + 3 := by
  simp only [tmZeroPos]
  cases thueMorse q <;> cases thueMorse (q + 1) <;> simp <;> omega

/-- Strict monotonicity of `tmZeroPos`. -/
theorem tmZeroPos_strictMono {a b : Nat} (hab : a < b) : tmZeroPos a < tmZeroPos b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hstep := (tmZeroPos_gap_bounds b).1
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hab) with
    | inl hlt => exact Nat.lt_trans (ih hlt) hstep
    | inr heq => subst heq; exact hstep

/-- Every integer `y` in `[tmZeroPos k, tmZeroPos (k + t))` falls in a unique gap
`[tmZeroPos (k + r), tmZeroPos (k + r + 1))` with `r < t`. -/
private theorem exists_tmZeroPos_interval {k t y : Nat}
    (hlo : tmZeroPos k <= y) (hhi : y < tmZeroPos (k + t)) :
    Exists fun r => r < t /\ tmZeroPos (k + r) <= y /\ y < tmZeroPos (k + r + 1) := by
  induction t with
  | zero =>
    simp only [Nat.add_zero] at hhi
    omega
  | succ t ih =>
    by_cases hmid : y < tmZeroPos (k + t)
    . cases ih hmid with
      | intro r hr =>
        exact Exists.intro r (And.intro (by omega) hr.2)
    . refine Exists.intro t (And.intro (Nat.lt_succ_self t) (And.intro (by omega) ?_))
      have heq : k + t + 1 = k + (t + 1) := by omega
      rw [heq]
      exact hhi

/-- Infinite ternary square-free sequence `triWord : Nat -> Tri` derived from gaps between
consecutive `false` positions in `thueMorse` (`3 -> alpha`, `2 -> beta`, `1 -> gamma`),
so `triWord 0 = Tri.alpha`. -/
def triWord (q : Nat) : Tri :=
  match tmZeroPos (q + 1) - tmZeroPos q with
  | 3 => Tri.alpha
  | 2 => Tri.beta
  | _ => Tri.gamma

/-- The initial symbol of `triWord` is `Tri.alpha`. -/
theorem triWord_zero : triWord 0 = Tri.alpha := by
  have htm0 : thueMorse 0 = false := by
    rw [thueMorse]; simp
  have htm1 : thueMorse 1 = true := by
    have h1 := thueMorse_two_mul_add_one 0
    simpa [htm0] using h1
  simp only [triWord, tmZeroPos, htm0, htm1, Bool.false_eq_true, ite_false, ite_true]

/-- Equality of `triWord` values implies equality of `tmZeroPos` gaps. -/
theorem triWord_eq_imp_gap_eq {a b : Nat} (h : triWord a = triWord b) :
    tmZeroPos (a + 1) - tmZeroPos a = tmZeroPos (b + 1) - tmZeroPos b := by
  have ha := tmZeroPos_gap_bounds a
  have hb := tmZeroPos_gap_bounds b
  simp only [triWord] at h
  have ha1 : tmZeroPos (a + 1) - tmZeroPos a = 1 \/
      tmZeroPos (a + 1) - tmZeroPos a = 2 \/
      tmZeroPos (a + 1) - tmZeroPos a = 3 := by omega
  have hb1 : tmZeroPos (b + 1) - tmZeroPos b = 1 \/
      tmZeroPos (b + 1) - tmZeroPos b = 2 \/
      tmZeroPos (b + 1) - tmZeroPos b = 3 := by omega
  rcases ha1 with hga | hga | hga <;> rcases hb1 with hgb | hgb | hgb <;>
    simp [hga, hgb] at h |-

/-- Any `y` strictly between `tmZeroPos q` and `tmZeroPos (q + 1)` has `thueMorse y = true`. -/
private theorem thueMorse_eq_true_between {q y : Nat}
    (hlo : tmZeroPos q < y) (hhi : y < tmZeroPos (q + 1)) : thueMorse y = true := by
  cases hy : thueMorse y with
  | true => rfl
  | false =>
    exfalso
    have hpos := (thueMorse_eq_false_iff y).mp hy
    rw [hpos] at hlo hhi
    cases Nat.lt_trichotomy q (y / 2) with
    | inl hlt =>
      have hle : q + 1 <= y / 2 := Nat.succ_le_of_lt hlt
      cases Nat.lt_or_eq_of_le hle with
      | inl hlt2 => have hmono := tmZeroPos_strictMono hlt2; omega
      | inr heq => rw [<- heq] at hhi; omega
    | inr hge =>
      cases hge with
      | inl heq => rw [heq] at hlo; omega
      | inr hgt => have hmono := tmZeroPos_strictMono hgt; omega

/-- Thue (1906) inline zero-black-box theorem: `triWord : Nat -> Tri` is an infinite ternary
square-free (Thue) sequence. -/
theorem triWord_isThueInf : IsThueInf triWord := by
  intro hrep
  cases hrep with
  | intro k hk =>
    cases hk with
    | intro t ht =>
      let P := tmZeroPos k
      let Q := tmZeroPos (k + t)
      let d := Q - P
      have hPQ : P < Q := tmZeroPos_strictMono (by omega)
      have hd_pos : 0 < d := by omega
      have hshift : forall r, r <= t -> tmZeroPos (k + t + r) = tmZeroPos (k + r) + d := by
        intro r
        induction r with
        | zero => intro _; simp only [Nat.add_zero]; omega
        | succ r ih =>
          intro hr
          have hprev := ih (by omega)
          have hgap := triWord_eq_imp_gap_eq (ht.2 r (by omega))
          have hlo1 := (tmZeroPos_gap_bounds (k + r)).1
          have hlo2 := (tmZeroPos_gap_bounds (k + t + r)).1
          have heq1 : k + (r + 1) = k + r + 1 := by omega
          have heq2 : k + t + (r + 1) = k + t + r + 1 := by omega
          rw [heq1, heq2]
          omega
      apply thueMorse_overlap_free d P hd_pos
      intro x hx
      cases Nat.lt_or_eq_of_le hx with
      | inr heq =>
        subst heq
        have h1 : P + d = tmZeroPos (k + t) := by omega
        have h2 : P + d + d = tmZeroPos (k + t + t) := by
          have hs := hshift t (Nat.le_refl t); omega
        rw [h2, h1, thueMorse_tmZeroPos, thueMorse_tmZeroPos]
      | inl hlt =>
        cases exists_tmZeroPos_interval (k := k) (t := t) (y := P + x) (by omega) (by omega) with
        | intro r hr =>
          have hsr := hshift r (by omega)
          have hsr1 := hshift (r + 1) (by omega)
          have heq1 : k + (r + 1) = k + r + 1 := by omega
          have heq2 : k + t + (r + 1) = k + t + r + 1 := by omega
          rw [heq1, heq2] at hsr1
          cases Nat.lt_or_eq_of_le hr.2.1 with
          | inr heqr =>
            have h1 : P + x = tmZeroPos (k + r) := heqr.symm
            have h2 : P + d + x = tmZeroPos (k + t + r) := by omega
            rw [h1, h2, thueMorse_tmZeroPos, thueMorse_tmZeroPos]
          | inl hltr =>
            have h1 : thueMorse (P + x) = true := thueMorse_eq_true_between hltr hr.2.2
            have h2 : thueMorse (P + d + x) = true :=
              thueMorse_eq_true_between (q := k + t + r) (by omega) (by omega)
            rw [h1, h2]

/-! ## Section 4: Inline Zero-Black-Box Lemma 8, Sequence `tau_1`, and Repaired Lemma 9 -/

/-- A list `L : List alpha` contains a contiguous repetition `u ++ u` (`Not (u = [])`). -/
def HasRepetitionList {alpha : Type} (L : List alpha) : Prop :=
  Exists fun pre => Exists fun u => Exists fun suf =>
    Not (u = []) /\ L = pre ++ u ++ u ++ suf

/-- A list `L : List alpha` is Thue (nonrepetitive / square-free). -/
def IsThueList {alpha : Type} (L : List alpha) : Prop :=
  Not (HasRepetitionList L)

/-- Equivalence between `IsThueFin` on `listToFin L` and `IsThueList L`. -/
theorem isThueList_iff_fin {alpha : Type} (L : List alpha) :
    IsThueList L <-> IsThueFin (listToFin L) := by
  constructor
  . intro hL hrep
    apply hL
    cases hrep with
    | intro i hi =>
      cases hi with
      | intro t ht =>
        let pre := L.take i
        let u := (L.drop i).take t
        let suf := L.drop (i + 2 * t)
        have hu_len : u.length = t := by
          simp only [u, List.length_take, List.length_drop]
          omega
        have hu_ne : Not (u = []) := by
          intro hnil
          rw [hnil] at hu_len
          simp only [List.length_nil] at hu_len
          omega
        have hu_eq : (L.drop (i + t)).take t = u := by
          apply List.ext_getElem
          . simp only [List.length_take, List.length_drop, hu_len]; omega
          . intro m hm1 hm2
            simp only [u, List.getElem_take, List.getElem_drop]
            have hmlt : m < t := by rw [hu_len] at hm2; exact hm2
            exact (ht.2.2 m hmlt (by omega) (by omega)).symm
        have hdecomp : L = pre ++ u ++ u ++ suf := by
          have h1 : L = L.take i ++ L.drop i := (List.take_append_drop i L).symm
          have h2 : L.drop i = u ++ (L.drop i).drop t := (List.take_append_drop t (L.drop i)).symm
          have h3 : (L.drop i).drop t = L.drop (i + t) := by
            rw [List.drop_drop, Nat.add_comm]
          have h4 : L.drop (i + t) = (L.drop (i + t)).take t ++ (L.drop (i + t)).drop t :=
            (List.take_append_drop t (L.drop (i + t))).symm
          have h5 : (L.drop (i + t)).drop t = suf := by
            simp only [suf, List.drop_drop]; congr 1; omega
          rw [h1, h2, h3, h4, hu_eq, h5]
          simp [pre, List.append_assoc]
        exact Exists.intro pre (Exists.intro u (Exists.intro suf (And.intro hu_ne hdecomp)))
  . intro hfin hrep
    apply hfin
    cases hrep with
    | intro pre hpre =>
      cases hpre with
      | intro u hu =>
        cases hu with
        | intro suf hsuf =>
          have ht_pos : 0 < u.length := by
            cases u with
            | nil => exfalso; exact hsuf.1 rfl
            | cons _ _ => exact Nat.zero_lt_succ _
          have hlen : L.length = pre.length + u.length + u.length + suf.length := by
            rw [hsuf.2]; simp only [List.length_append]
          refine Exists.intro pre.length (Exists.intro u.length
            (And.intro ht_pos (And.intro (by omega) ?_)))
          intro m hm h1 h2
          simp only [listToFin]
          have hget1 : L[pre.length + m]'h1 = u[m]'hm := by
            have hconv : L = pre ++ (u ++ (u ++ suf)) := by
              rw [hsuf.2]; simp [List.append_assoc]
            simp only [hconv]
            rw [List.getElem_append_right (by omega)]
            have hsub : pre.length + m - pre.length = m := by omega
            simp only [hsub]
            rw [List.getElem_append_left hm]
          have hget2 : L[pre.length + u.length + m]'h2 = u[m]'hm := by
            have hconv : L = (pre ++ u) ++ (u ++ suf) := by
              rw [hsuf.2]; simp [List.append_assoc]
            simp only [hconv]
            have hlen_pu : (pre ++ u).length = pre.length + u.length := List.length_append
            rw [List.getElem_append_right (by omega)]
            have hsub : pre.length + u.length + m - (pre ++ u).length = m := by omega
            simp only [hsub]
            rw [List.getElem_append_left hm]
          rw [hget1, hget2]

/-- Project a list over a tagged alphabet `Sum alpha beta` onto its `alpha`-elements. -/
def projLeft {alpha beta : Type} : List (Sum alpha beta) -> List alpha
  | [] => []
  | Sum.inl a :: rest => a :: projLeft rest
  | Sum.inr _ :: rest => projLeft rest

/-- `projLeft` distributes over list concatenation. -/
theorem projLeft_append {alpha beta : Type} (xs ys : List (Sum alpha beta)) :
    projLeft (xs ++ ys) = projLeft xs ++ projLeft ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases x with
    | inl a => simp [projLeft, ih]
    | inr b => simp [projLeft, ih]

/-- If `projLeft xs = []`, every element of `xs` is a `Sum.inr` element. -/
theorem projLeft_nil_iff {alpha beta : Type} (xs : List (Sum alpha beta)) :
    projLeft xs = [] <-> forall x, Membership.mem xs x -> Exists fun b => x = Sum.inr b := by
  induction xs with
  | nil =>
    constructor
    . intro _ x hx; cases hx
    . intro _; rfl
  | cons hd tl ih =>
    cases hd with
    | inl a =>
      constructor
      . intro h; simp [projLeft] at h
      . intro h
        cases h (Sum.inl a) List.mem_cons_self with
        | intro b hb => cases hb
    | inr b =>
      simp only [projLeft]
      rw [ih]
      constructor
      . intro h x hx
        cases hx with
        | head => exact Exists.intro b rfl
        | tail _ hm => exact h x hm
      . intro h x hm
        exact h x (List.mem_cons_of_mem _ hm)

/-- Interleave `A`-blocks `as` and `B`-blocks `bs` over disjoint alphabets `Sum alpha beta`:
`B_0 A_1 B_1 ... A_r B_r`. -/
def interleaveBlocks {alpha beta : Type} :
    List (List alpha) -> List (List beta) -> List (Sum alpha beta)
  | [], [] => []
  | [], b :: _ => b.map Sum.inr
  | a :: as, [] => a.map Sum.inl ++ interleaveBlocks as []
  | a :: as, b :: bs => b.map Sum.inr ++ a.map Sum.inl ++ interleaveBlocks as bs

/-- `projLeft` recovers the concatenated `A`-segments from `interleaveBlocks`. -/
theorem projLeft_interleaveBlocks {alpha beta : Type} :
    forall (as : List (List alpha)) (bs : List (List beta)),
      projLeft (interleaveBlocks as bs) = as.flatten := by
  intro as
  induction as with
  | nil =>
    intro bs
    cases bs with
    | nil => rfl
    | cons b _ =>
      simp only [interleaveBlocks, List.flatten_nil]
      induction b with
      | nil => rfl
      | cons _ _ ihb => simp [projLeft, ihb]
  | cons a as ih =>
    intro bs
    cases bs with
    | nil =>
      simp only [interleaveBlocks, projLeft_append, List.flatten_cons]
      rw [ih []]
      congr 1
      induction a with
      | nil => rfl
      | cons _ _ iha => simp [projLeft, iha]
    | cons b bs' =>
      simp only [interleaveBlocks, projLeft_append, List.flatten_cons]
      rw [ih bs']
      have hb : projLeft (b.map (Sum.inr : beta -> Sum alpha beta)) = [] := by
        induction b with
        | nil => rfl
        | cons _ _ ihb => simp [projLeft, ihb]
      have ha : projLeft (a.map (Sum.inl : alpha -> Sum alpha beta)) = a := by
        induction a with
        | nil => rfl
        | cons _ _ iha => simp [projLeft, iha]
      rw [hb, ha, List.nil_append]

/-- Helper: an all-`Sum.inr` factor `w` occurring in `L1 ++ (Sum.inl a :: L2)` must lie
entirely inside `L1` or entirely inside `L2`. -/
private theorem all_inr_factor_split {alpha beta : Type}
    {L1 L2 pre w suf : List (Sum alpha beta)} {a : alpha}
    (hall : projLeft w = [])
    (heq : L1 ++ (Sum.inl a :: L2) = pre ++ w ++ suf) :
    (Exists fun p1 => Exists fun s1 => L1 = p1 ++ w ++ s1) \/
    (Exists fun p2 => Exists fun s2 => L2 = p2 ++ w ++ s2) := by
  cases Nat.lt_or_ge L1.length (pre.length + w.length) with
  | inr hle =>
    left
    have h1 := congrArg (List.take L1.length) heq
    rw [List.take_left] at h1
    have hlen_pw : (pre ++ w).length = pre.length + w.length := List.length_append
    have htake : (pre ++ w ++ suf).take L1.length =
        pre ++ w ++ suf.take (L1.length - (pre.length + w.length)) := by
      rw [List.take_append]
      have htake_pw : (pre ++ w).take L1.length = pre ++ w :=
        List.take_of_length_le (by omega)
      rw [htake_pw, hlen_pw]
    exact Exists.intro pre
      (Exists.intro (suf.take (L1.length - (pre.length + w.length))) (h1.trans htake))
  | inl hgt =>
    cases Nat.lt_or_ge L1.length pre.length with
    | inl hlt_pre =>
      right
      have h1 := congrArg (List.drop (L1.length + 1)) heq
      have hlhs : (L1 ++ (Sum.inl a :: L2)).drop (L1.length + 1) = L2 := by
        have hassoc : L1 ++ (Sum.inl a :: L2) = (L1 ++ [Sum.inl a]) ++ L2 := by simp
        rw [hassoc]
        have hlen1 : (L1 ++ [Sum.inl a]).length = L1.length + 1 := by simp
        rw [<- hlen1, List.drop_left]
      have hrhs : (pre ++ w ++ suf).drop (L1.length + 1) =
          pre.drop (L1.length + 1) ++ w ++ suf := by
        have hassoc : pre ++ w ++ suf = pre ++ (w ++ suf) := List.append_assoc _ _ _
        rw [hassoc, List.drop_append_of_le_length (by omega), List.append_assoc]
      rw [hlhs, hrhs] at h1
      exact Exists.intro (pre.drop (L1.length + 1)) (Exists.intro suf h1)
    | inr hle_pre =>
      exfalso
      have hlt_w : L1.length - pre.length < w.length := by omega
      have hget := congrArg (fun xs => xs[L1.length]?) heq
      have hlhs : (L1 ++ (Sum.inl a :: L2))[L1.length]? = some (Sum.inl a) := by
        rw [List.getElem?_append_right (Nat.le_refl _)]
        simp
      have hrhs : (pre ++ w ++ suf)[L1.length]? = some (w[L1.length - pre.length]'hlt_w) := by
        have hassoc : pre ++ w ++ suf = pre ++ (w ++ suf) := List.append_assoc _ _ _
        rw [hassoc, List.getElem?_append_right hle_pre, List.getElem?_append_left hlt_w,
            List.getElem?_eq_getElem hlt_w]
      rw [hlhs, hrhs] at hget
      have hmem : Membership.mem w (Sum.inl a) := by
        injection hget with hsym
        rw [hsym]
        exact List.getElem_mem hlt_w
      cases (projLeft_nil_iff w).mp hall (Sum.inl a) hmem with
      | intro b hb => cases hb

/-- Helper: peel a prefix of `Sum.inl` elements from a non-empty all-`Sum.inr` factor. -/
private theorem all_inr_factor_peel_inl {alpha beta : Type}
    {a : List alpha} {rest pre w suf : List (Sum alpha beta)}
    (hw_ne : Not (w = [])) (hall : projLeft w = [])
    (heq : a.map Sum.inl ++ rest = pre ++ w ++ suf) :
    Exists fun p => Exists fun s => rest = p ++ w ++ s := by
  induction a generalizing pre suf with
  | nil =>
    simp only [List.map_nil, List.nil_append] at heq
    exact Exists.intro pre (Exists.intro suf heq)
  | cons x xs ih =>
    have hcons : [] ++ (Sum.inl x :: (xs.map Sum.inl ++ rest)) = pre ++ w ++ suf := by
      simpa using heq
    cases all_inr_factor_split hall hcons with
    | inl hnil =>
      exfalso
      cases hnil with
      | intro p1 hp1 =>
        cases hp1 with
        | intro s1 hs1 =>
          have hlen := congrArg List.length hs1
          simp only [List.length_nil, List.length_append] at hlen
          cases w with
          | nil => exact hw_ne rfl
          | cons _ _ => simp only [List.length_cons] at hlen; omega
    | inr htail =>
      cases htail with
      | intro p2 hp2 =>
        cases hp2 with
        | intro s2 hs2 => exact ih hs2

/-- Every non-empty all-`Sum.inr` factor of `interleaveBlocks as bs` (when every `a` in `as` is
non-empty) lies inside a single `B`-block `b.map Sum.inr` for some `b` in `bs`. -/
private theorem all_inr_factor_of_interleave {alpha beta : Type}
    {as : List (List alpha)} {bs : List (List beta)} {pre w suf : List (Sum alpha beta)}
    (has_ne : forall a, Membership.mem as a -> Not (a = []))
    (hw_ne : Not (w = [])) (hall : projLeft w = [])
    (heq : interleaveBlocks as bs = pre ++ w ++ suf) :
    Exists fun b => Membership.mem bs b /\
      Exists fun p => Exists fun s => b.map Sum.inr = p ++ w ++ s := by
  induction as generalizing bs pre suf with
  | nil =>
    cases bs with
    | nil =>
      exfalso
      simp only [interleaveBlocks] at heq
      have hlen := congrArg List.length heq
      simp only [List.length_nil, List.length_append] at hlen
      cases w with
      | nil => exact hw_ne rfl
      | cons _ _ => simp only [List.length_cons] at hlen; omega
    | cons b _ =>
      simp only [interleaveBlocks] at heq
      exact Exists.intro b (And.intro List.mem_cons_self
        (Exists.intro pre (Exists.intro suf heq)))
  | cons a as' ih =>
    have ha_ne : Not (a = []) := has_ne a List.mem_cons_self
    have has'_ne : forall x, Membership.mem as' x -> Not (x = []) := fun x hx =>
      has_ne x (List.mem_cons_of_mem a hx)
    cases a with
    | nil => exfalso; exact ha_ne rfl
    | cons a0 a_rest =>
      cases bs with
      | nil =>
        simp only [interleaveBlocks] at heq
        have hsplit :
            [] ++ (Sum.inl a0 :: (a_rest.map Sum.inl ++ interleaveBlocks as' [])) =
              pre ++ w ++ suf := by
          simpa [List.append_assoc] using heq
        cases all_inr_factor_split hall hsplit with
        | inl hnil =>
          exfalso
          cases hnil with
          | intro p1 hp1 =>
            cases hp1 with
            | intro s1 hs1 =>
              have hlen := congrArg List.length hs1
              simp only [List.length_nil, List.length_append] at hlen
              cases w with
              | nil => exact hw_ne rfl
              | cons _ _ => simp only [List.length_cons] at hlen; omega
        | inr htail =>
          cases htail with
          | intro p2 hp2 =>
            cases hp2 with
            | intro s2 hs2 =>
              cases all_inr_factor_peel_inl hw_ne hall hs2 with
              | intro p3 hp3 =>
                cases hp3 with
                | intro s3 hs3 => exact ih has'_ne hs3
      | cons b bs' =>
        simp only [interleaveBlocks] at heq
        have hsplit :
            b.map Sum.inr ++ (Sum.inl a0 :: (a_rest.map Sum.inl ++ interleaveBlocks as' bs')) =
              pre ++ w ++ suf := by
          simpa [List.append_assoc] using heq
        cases all_inr_factor_split hall hsplit with
        | inl hin_b =>
          exact Exists.intro b (And.intro List.mem_cons_self hin_b)
        | inr htail =>
          cases htail with
          | intro p2 hp2 =>
            cases hp2 with
            | intro s2 hs2 =>
              cases all_inr_factor_peel_inl hw_ne hall hs2 with
              | intro p3 hp3 =>
                cases hp3 with
                | intro s3 hs3 =>
                  cases ih has'_ne hs3 with
                  | intro b' hb' =>
                    exact Exists.intro b' (And.intro (List.mem_cons_of_mem b hb'.1) hb'.2)

/-- Mapping an injective function preserves `IsThueList`. -/
theorem isThueList_map_inj {alpha beta : Type} {f : alpha -> beta}
    (hinj : forall x y, f x = f y -> x = y) {L : List alpha} (hL : IsThueList L) :
    IsThueList (L.map f) := by
  rw [isThueList_iff_fin] at hL |-
  intro hrep
  apply hL
  cases hrep with
  | intro i hi =>
    cases hi with
    | intro t ht =>
      have hlen : (L.map f).length = L.length := List.length_map f
      refine Exists.intro i (Exists.intro t (And.intro ht.1 (And.intro (by omega) ?_)))
      intro m hm h1 h2
      have hEq := ht.2.2 m hm (by omega) (by omega)
      simp only [listToFin, List.getElem_map] at hEq |-
      exact hinj _ _ hEq

/-- Inline zero-black-box **Lemma 8** (Havet, Jendrol, Sotak, and Skrabulakova 2010):
interleaving a nonrepetitive sequence `A` (split into non-empty segments `as`) with nonrepetitive
sequences `bs` over a disjoint alphabet yields a nonrepetitive sequence. -/
theorem lemma8_interleave_thue {alpha beta : Type}
    {as : List (List alpha)} {bs : List (List beta)}
    (hA : IsThueList as.flatten)
    (has_ne : forall a, Membership.mem as a -> Not (a = []))
    (hB : forall b, Membership.mem bs b -> IsThueList b) :
    IsThueList (interleaveBlocks as bs) := by
  intro hrep
  cases hrep with
  | intro pre hpre =>
    cases hpre with
    | intro u hu =>
      cases hu with
      | intro suf hsuf =>
        cases hpu : projLeft u with
        | nil =>
          have hall : projLeft (u ++ u) = [] := by
            rw [projLeft_append, hpu]; rfl
          have huu_ne : Not (u ++ u = []) := by
            cases u with
            | nil => exfalso; exact hsuf.1 rfl
            | cons _ _ => intro h; cases h
          have heq' : interleaveBlocks as bs = pre ++ (u ++ u) ++ suf := by
            rw [hsuf.2]; simp [List.append_assoc]
          cases all_inr_factor_of_interleave has_ne huu_ne hall heq' with
          | intro b hb =>
            cases hb.2 with
            | intro p hp =>
              cases hp with
              | intro s hs =>
                have hmap_thue : IsThueList (b.map (Sum.inr : beta -> Sum alpha beta)) :=
                  isThueList_map_inj (f := (Sum.inr : beta -> Sum alpha beta))
                    (fun _ _ h => by cases h; rfl) (hB b hb.1)
                apply hmap_thue
                refine Exists.intro p (Exists.intro u (Exists.intro s (And.intro hsuf.1 ?_)))
                simpa [List.append_assoc] using hs
        | cons a rest =>
          apply hA
          have hproj := congrArg projLeft hsuf.2
          rw [projLeft_interleaveBlocks, projLeft_append, projLeft_append, projLeft_append] at hproj
          refine Exists.intro (projLeft pre) (Exists.intro (projLeft u)
            (Exists.intro (projLeft suf) (And.intro ?_ hproj)))
          rw [hpu]
          intro h; cases h

/-- Four-symbol alphabet `{alpha, beta, gamma, delta}` for `tau_1`. -/
inductive Quad where
  -- Symbol `alpha` (maps to `abcd` in `tau_2`).
  | alpha
  -- Symbol `beta` (maps to `abdc` in `tau_2`).
  | beta
  -- Symbol `gamma` (maps to `bacd` in `tau_2`).
  | gamma
  -- Symbol `delta` (maps to `badc` in `tau_2`).
  | delta
  deriving DecidableEq, Repr

/-- Lift `Tri` into `Quad`. -/
def liftTri : Tri -> Quad
  | Tri.alpha => Quad.alpha
  | Tri.beta => Quad.beta
  | Tri.gamma => Quad.gamma

/-- Predicate checking whether a `Quad` symbol lies in `{alpha, gamma}` (vs. `{beta, delta}`). -/
def isAG : Quad -> Bool
  | Quad.alpha => true
  | Quad.gamma => true
  | Quad.beta => false
  | Quad.delta => false

/-- Involution swapping the two symbols within each alternation class (`alpha <-> gamma`,
`beta <-> delta`). -/
def flipClass : Quad -> Quad
  | Quad.alpha => Quad.gamma
  | Quad.gamma => Quad.alpha
  | Quad.beta => Quad.delta
  | Quad.delta => Quad.beta

/-- `flipClass` is an involution. -/
theorem flipClass_flipClass (x : Quad) : flipClass (flipClass x) = x := by
  cases x <;> rfl

/-- Distinct symbols in the same `{alpha, gamma}`/`{beta, delta}` class are `flipClass` partners. -/
theorem eq_flipClass_of_same_class_ne {x y : Quad}
    (hcls : isAG x = isAG y) (hne : Not (x = y)) : y = flipClass x := by
  cases x <;> cases y <;> simp [isAG, flipClass] at hcls hne |-

/-- Whether a `delta` separator is inserted between adjacent `Tri` symbols `x` and `y`
(exactly when `{x, y} = {alpha, gamma}`). -/
def needsDelta (x y : Tri) : Bool :=
  (x == Tri.alpha && y == Tri.gamma) || (x == Tri.gamma && y == Tri.alpha)

/-- Starting position of the `n`-th original ternary symbol in `tau1Of w`. -/
def tau1Pos (w : Nat -> Tri) : Nat -> Nat
  | 0 => 0
  | n + 1 => tau1Pos w n + (if needsDelta (w n) (w (n + 1)) then 2 else 1)

/-- Single emission block (length `1` or `2`) for symbol `w n` in `tau1Of w`. -/
def tau1Step (w : Nat -> Tri) (n : Nat) : List Quad :=
  if needsDelta (w n) (w (n + 1)) then [liftTri (w n), Quad.delta] else [liftTri (w n)]

/-- Finite prefix of `tau1Of w` emitted by the first `N` ternary symbols `w 0 .. w (N - 1)`. -/
def tau1PrefixList (w : Nat -> Tri) : Nat -> List Quad
  | 0 => []
  | n + 1 => tau1PrefixList w n ++ tau1Step w n

/-- Length of `tau1PrefixList w N` equals `tau1Pos w N`. -/
theorem tau1PrefixList_length (w : Nat -> Tri) (N : Nat) :
    (tau1PrefixList w N).length = tau1Pos w N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [tau1PrefixList, tau1Pos, tau1Step, List.length_append, ih]
    cases needsDelta (w n) (w (n + 1)) <;> simp

/-- `tau1Pos w N >= N` for all `N`. -/
theorem tau1Pos_ge (w : Nat -> Tri) (N : Nat) : N <= tau1Pos w N := by
  induction N with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [tau1Pos]
    cases needsDelta (w n) (w (n + 1)) <;> simp <;> omega

/-- `tau1Pos w` is strictly increasing with steps of `1` or `2`. -/
theorem tau1Pos_step_bounds (w : Nat -> Tri) (n : Nat) :
    tau1Pos w n + 1 <= tau1Pos w (n + 1) /\ tau1Pos w (n + 1) <= tau1Pos w n + 2 := by
  simp only [tau1Pos]
  cases needsDelta (w n) (w (n + 1)) <;> simp <;> omega

/-- Prefix stability of `tau1PrefixList`: for `N <= M`, `tau1PrefixList w N` is a prefix of
`tau1PrefixList w M`. -/
theorem tau1PrefixList_prefix (w : Nat -> Tri) {N M : Nat} (hNM : N <= M) :
    Exists fun rest => tau1PrefixList w M = tau1PrefixList w N ++ rest := by
  induction M with
  | zero =>
    have hN : N = 0 := by omega
    subst hN
    exact Exists.intro [] rfl
  | succ m ih =>
    cases Nat.lt_or_eq_of_le hNM with
    | inl hlt =>
      cases ih (by omega) with
      | intro rest hrest =>
        refine Exists.intro (rest ++ tau1Step w m) ?_
        simp only [tau1PrefixList, hrest, List.append_assoc]
    | inr heq =>
      subst heq
      exact Exists.intro [] (by simp)

/-- Infinite 4-symbol sequence `tau1Of w : Nat -> Quad` obtained from `w : Nat -> Tri` by
inserting `delta` between every pair of adjacent `alpha` and `gamma` symbols. -/
def tau1Of (w : Nat -> Tri) (i : Nat) : Quad :=
  (tau1PrefixList w (i + 1))[i]'(by
    rw [tau1PrefixList_length]
    have hge := tau1Pos_ge w (i + 1)
    omega)

/-- Indexing into any sufficiently long `tau1PrefixList w N` agrees with `tau1Of w`. -/
theorem tau1PrefixList_getElem (w : Nat -> Tri) {N i : Nat}
    (hi : i < (tau1PrefixList w N).length) :
    (tau1PrefixList w N)[i]'hi = tau1Of w i := by
  simp only [tau1Of]
  cases Nat.lt_or_ge N (i + 1) with
  | inr hle =>
    cases tau1PrefixList_prefix w hle with
    | intro rest hrest =>
      have hi1 : i < (tau1PrefixList w (i + 1)).length := by
        rw [tau1PrefixList_length]; have := tau1Pos_ge w (i + 1); omega
      simp only [hrest]
      rw [List.getElem_append_left hi1]
  | inl hgt =>
    cases tau1PrefixList_prefix w (Nat.le_of_lt hgt) with
    | intro rest hrest =>
      simp only [hrest]
      rw [List.getElem_append_left hi]

/-- Helper: head element of `tau1Step w n` is always `liftTri (w n)`. -/
private theorem tau1Step_getElem_zero (w : Nat -> Tri) (n : Nat)
    (h0 : 0 < (tau1Step w n).length) : (tau1Step w n)[0]'h0 = liftTri (w n) := by
  cases hd : needsDelta (w n) (w (n + 1)) with
  | true =>
    have hstep : tau1Step w n = [liftTri (w n), Quad.delta] := by
      simp [tau1Step, hd]
    simp [hstep]
  | false =>
    have hstep : tau1Step w n = [liftTri (w n)] := by
      simp [tau1Step, hd]
    simp [hstep]

/-- Exact value of `tau1Of w` at `tau1Pos w n`. -/
theorem tau1Of_at_pos (w : Nat -> Tri) (n : Nat) :
    tau1Of w (tau1Pos w n) = liftTri (w n) := by
  have hlen : tau1Pos w n < (tau1PrefixList w (n + 1)).length := by
    rw [tau1PrefixList_length]
    have hb := tau1Pos_step_bounds w n
    omega
  rw [<- tau1PrefixList_getElem w hlen]
  simp only [tau1PrefixList]
  have hlen0 : (tau1PrefixList w n).length = tau1Pos w n := tau1PrefixList_length w n
  rw [List.getElem_append_right (by omega)]
  have hsub : tau1Pos w n - (tau1PrefixList w n).length = 0 := by omega
  simp only [hsub]
  exact tau1Step_getElem_zero w n _

/-- Exact value of `tau1Of w` at `tau1Pos w n + 1` whenever `needsDelta (w n) (w (n + 1)) = true`. -/
theorem tau1Of_at_pos_add_one (w : Nat -> Tri) (n : Nat)
    (hd : needsDelta (w n) (w (n + 1)) = true) :
    tau1Of w (tau1Pos w n + 1) = Quad.delta := by
  have hlen : tau1Pos w n + 1 < (tau1PrefixList w (n + 1)).length := by
    rw [tau1PrefixList_length, tau1Pos, hd]
    simp
  rw [<- tau1PrefixList_getElem w hlen]
  simp only [tau1PrefixList]
  have hlen0 : (tau1PrefixList w n).length = tau1Pos w n := tau1PrefixList_length w n
  rw [List.getElem_append_right (by omega)]
  have hsub : tau1Pos w n + 1 - (tau1PrefixList w n).length = 1 := by omega
  have hstep : tau1Step w n = [liftTri (w n), Quad.delta] := by
    simp [tau1Step, hd]
  simp only [hsub, hstep]
  rfl

/-- Decode `Sum Tri Unit` into `Quad` (`inl t -> liftTri t`, `inr () -> delta`). -/
private def sumToQuad : Sum Tri Unit -> Quad
  | Sum.inl t => liftTri t
  | Sum.inr () => Quad.delta

/-- `sumToQuad` is injective. -/
private theorem sumToQuad_inj : forall x y, sumToQuad x = sumToQuad y -> x = y := by
  intro x y h
  cases x with
  | inl tx =>
    cases y with
    | inl ty => cases tx <;> cases ty <;> simp [sumToQuad, liftTri] at h |-
    | inr u => cases tx <;> simp [sumToQuad, liftTri] at h
  | inr ux =>
    cases y with
    | inl ty => cases ty <;> simp [sumToQuad, liftTri] at h
    | inr uy => cases ux; cases uy; rfl

/-- Helper: singleton `A`-segments `[w n]` for Lemma 8 instantiation. -/
private def tau1ASegs (w : Nat -> Tri) (N : Nat) : List (List Tri) :=
  (List.range N).map (fun n => [w n])

/-- Helper: `B`-blocks inserted between (and after) `tau1ASegs w N`. -/
private def tau1BSegs (w : Nat -> Tri) (N : Nat) : List (List Unit) :=
  [] :: (List.range N).map (fun n => if needsDelta (w n) (w (n + 1)) then [()] else [])

/-- Helper: unfolding `interleaveBlocks` on snoc lists. -/
private theorem interleaveBlocks_snoc {alpha beta : Type} :
    forall (as : List (List alpha)) (bs : List (List beta)) (a : List alpha) (b0 b1 : List beta),
      bs.length = as.length ->
      interleaveBlocks (as ++ [a]) (b0 :: bs ++ [b1]) =
        interleaveBlocks as (b0 :: bs) ++ a.map Sum.inl ++ b1.map Sum.inr := by
  intro as
  induction as with
  | nil =>
    intro bs a b0 b1 hlen
    cases bs with
    | nil => simp [interleaveBlocks, List.append_assoc]
    | cons _ _ => simp at hlen
  | cons a0 as' ih =>
    intro bs a b0 b1 hlen
    cases bs with
    | nil => simp at hlen
    | cons b bs' =>
      simp only [List.length_cons] at hlen
      have hlen' : bs'.length = as'.length := by omega
      simp only [List.cons_append, interleaveBlocks]
      have hrec := ih bs' a b b1 hlen'
      simp only [List.cons_append] at hrec
      rw [hrec]
      simp [List.append_assoc]

/-- `tau1PrefixList w N` is the `sumToQuad` image of `interleaveBlocks`. -/
private theorem tau1PrefixList_eq_interleave (w : Nat -> Tri) (N : Nat) :
    tau1PrefixList w N =
      (interleaveBlocks (tau1ASegs w N) (tau1BSegs w N)).map sumToQuad := by
  induction N with
  | zero =>
    simp [tau1PrefixList, tau1ASegs, tau1BSegs, interleaveBlocks]
  | succ n ih =>
    simp only [tau1PrefixList, ih, tau1ASegs, tau1BSegs, List.range_succ, List.map_append,
      List.map_cons, List.map_nil]
    have hsnoc := interleaveBlocks_snoc
      (as := (List.range n).map (fun m => [w m]))
      (bs := (List.range n).map (fun m => if needsDelta (w m) (w (m + 1)) then [()] else []))
      (a := [w n]) (b0 := [])
      (b1 := if needsDelta (w n) (w (n + 1)) then [()] else [])
      (by simp)
    simp only [List.cons_append] at hsnoc
    rw [hsnoc, List.map_append, List.map_append]
    simp only [tau1Step, List.append_assoc]
    congr 1
    cases needsDelta (w n) (w (n + 1)) <;> simp [sumToQuad]

/-- Helper: flattening `tau1ASegs w N` yields `(List.range N).map w`. -/
private theorem tau1ASegs_flatten (w : Nat -> Tri) (N : Nat) :
    (tau1ASegs w N).flatten = (List.range N).map w := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [tau1ASegs, List.range_succ, List.map_append, List.flatten_append] at ih |-
    rw [ih]
    simp

/-- Helper: every finite prefix `(List.range N).map w` of an infinite Thue sequence `w` is Thue. -/
private theorem range_map_isThueList {alpha : Type} {w : Nat -> alpha}
    (hw : IsThueInf w) (N : Nat) : IsThueList ((List.range N).map w) := by
  rw [isThueList_iff_fin]
  intro hrep
  apply hw
  cases hrep with
  | intro i hi =>
    cases hi with
    | intro t ht =>
      refine Exists.intro i (Exists.intro t (And.intro ht.1 ?_))
      intro m hm
      have h1 := ht.2.2 m hm (by omega) (by omega)
      simp only [listToFin, List.getElem_map, List.getElem_range] at h1
      exact h1

/-- Helper: any list of length at most `1` is Thue. -/
private theorem isThueList_of_length_le_one {alpha : Type} {L : List alpha}
    (hlen : L.length <= 1) : IsThueList L := by
  intro hrep
  cases hrep with
  | intro pre hpre =>
    cases hpre with
    | intro u hu =>
      cases hu with
      | intro suf hsuf =>
        have hl := congrArg List.length hsuf.2
        simp only [List.length_append] at hl
        cases u with
        | nil => exact hsuf.1 rfl
        | cons _ _ => simp only [List.length_cons] at hl; omega

/-- Every `tau1PrefixList w N` is nonrepetitive when `w` is infinite Thue (via Lemma 8). -/
theorem tau1PrefixList_isThueList {w : Nat -> Tri} (hw : IsThueInf w) (N : Nat) :
    IsThueList (tau1PrefixList w N) := by
  rw [tau1PrefixList_eq_interleave]
  apply isThueList_map_inj sumToQuad_inj
  apply lemma8_interleave_thue
  . rw [tau1ASegs_flatten]
    exact range_map_isThueList hw N
  . intro a ha
    simp only [tau1ASegs, List.mem_map] at ha
    cases ha with
    | intro n hn =>
      rw [<- hn.2]
      intro h; cases h
  . intro b hb
    simp only [tau1BSegs, List.mem_cons] at hb
    cases hb with
    | inl h0 =>
      rw [h0]
      exact isThueList_of_length_le_one (by simp)
    | inr hmem =>
      simp only [List.mem_map] at hmem
      cases hmem with
      | intro n hn =>
        apply isThueList_of_length_le_one
        rw [<- hn.2]
        cases needsDelta (w n) (w (n + 1)) <;> simp

/-- The infinite sequence `tau1Of w : Nat -> Quad` is Thue whenever `w : Nat -> Tri` is Thue. -/
theorem tau1Of_isThueInf {w : Nat -> Tri} (hw : IsThueInf w) : IsThueInf (tau1Of w) := by
  intro hrep
  cases hrep with
  | intro i hi =>
    cases hi with
    | intro t ht =>
      let N := i + 2 * t
      have hlen : i + 2 * t <= (tau1PrefixList w N).length := by
        rw [tau1PrefixList_length]
        exact tau1Pos_ge w N
      have hthue := (isThueList_iff_fin (tau1PrefixList w N)).mp (tau1PrefixList_isThueList hw N)
      apply hthue
      refine Exists.intro i (Exists.intro t (And.intro ht.1 (And.intro hlen ?_)))
      intro m hm h1 h2
      simp only [listToFin]
      rw [tau1PrefixList_getElem w h1, tau1PrefixList_getElem w h2]
      exact ht.2 m hm

/-- Every `i : Nat` falls inside a unique block `[tau1Pos w n, tau1Pos w (n + 1))`. -/
private theorem exists_tau1Pos_interval (w : Nat -> Tri) (i : Nat) :
    Exists fun n => tau1Pos w n <= i /\ i < tau1Pos w (n + 1) := by
  have hhi : i < tau1Pos w (i + 1) := by
    have := tau1Pos_ge w (i + 1); omega
  suffices h : forall K, i < tau1Pos w K ->
      Exists fun n => tau1Pos w n <= i /\ i < tau1Pos w (n + 1) by
    exact h (i + 1) hhi
  intro K
  induction K with
  | zero => intro h0; simp [tau1Pos] at h0
  | succ k ih =>
    intro hk
    by_cases hlt : i < tau1Pos w k
    . exact ih hlt
    . exact Exists.intro k (And.intro (by omega) hk)

/-- Strict alternation invariant of `tau1Of w`: whenever `w` is Thue, `tau1Of w` strictly
alternates between `{alpha, gamma}` and `{beta, delta}` at every step. -/
theorem tau1Of_strict_alternation {w : Nat -> Tri} (hw : IsThueInf w) (i : Nat) :
    isAG (tau1Of w (i + 1)) = !(isAG (tau1Of w i)) := by
  cases exists_tau1Pos_interval w i with
  | intro n hn =>
    have hstep := tau1Pos_step_bounds w n
    have hwn_ne : Not (w n = w (n + 1)) := by
      intro heq
      apply hw
      refine Exists.intro n (Exists.intro 1 (And.intro (by omega) ?_))
      intro m hm
      have hm0 : m = 0 := by omega
      subst hm0
      simpa using heq
    cases Nat.lt_or_eq_of_le hn.1 with
    | inr heq =>
      rw [<- heq]
      cases hd : needsDelta (w n) (w (n + 1)) with
      | true =>
        rw [tau1Of_at_pos w n, tau1Of_at_pos_add_one w n hd]
        cases h1 : w n <;> cases h2 : w (n + 1) <;>
          simp [needsDelta, h1, h2, liftTri, isAG] at hd |-
      | false =>
        have hpos1 : tau1Pos w n + 1 = tau1Pos w (n + 1) := by
          simp only [tau1Pos, hd, Bool.false_eq_true, ite_false]
        rw [tau1Of_at_pos w n, hpos1, tau1Of_at_pos w (n + 1)]
        cases h1 : w n <;> cases h2 : w (n + 1) <;>
          simp [needsDelta, h1, h2, liftTri, isAG] at hd hwn_ne |-
    | inl hlt =>
      have hd : needsDelta (w n) (w (n + 1)) = true := by
        cases hnd : needsDelta (w n) (w (n + 1)) with
        | true => rfl
        | false =>
          have hpos1 : tau1Pos w (n + 1) = tau1Pos w n + 1 := by
            simp only [tau1Pos, hnd, Bool.false_eq_true, ite_false]
          omega
      have hi_eq : i = tau1Pos w n + 1 := by omega
      have hi1_eq : i + 1 = tau1Pos w (n + 1) := by
        simp only [tau1Pos, hd, ite_true]; omega
      rw [hi1_eq, hi_eq, tau1Of_at_pos w (n + 1), tau1Of_at_pos_add_one w n hd]
      cases h1 : w n <;> cases h2 : w (n + 1) <;>
        simp [needsDelta, h1, h2, liftTri, isAG] at hd |-

/-- Parity-based alternation formula for any strictly alternating `u : Nat -> Quad`. -/
theorem quad_alt_class {u : Nat -> Quad}
    (halt : forall i, isAG (u (i + 1)) = !(isAG (u i))) (i d : Nat) :
    isAG (u (i + d)) = (if d % 2 = 0 then isAG (u i) else !(isAG (u i))) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have heq : i + (d + 1) = (i + d) + 1 := by omega
    rw [heq, halt, ih]
    by_cases hpar : d % 2 = 0
    . have hpar' : Not ((d + 1) % 2 = 0) := by omega
      simp only [hpar, hpar', ite_true, ite_false]
    . have hpar' : (d + 1) % 2 = 0 := by omega
      simp only [hpar, hpar', ite_true, ite_false, Bool.not_not]

/-- Canonical infinite 4-symbol sequence `tau1 := tau1Of triWord`, starting with `Quad.alpha`. -/
def tau1 : Nat -> Quad :=
  tau1Of triWord

/-- `tau1 0 = Quad.alpha` (satisfies the `tau_1[0] in {alpha, gamma}` guard of Property 2). -/
theorem tau1_zero : tau1 0 = Quad.alpha := by
  have hpos : tau1Pos triWord 0 = 0 := rfl
  have h := tau1Of_at_pos triWord 0
  rw [hpos, triWord_zero] at h
  exact h

/-- `tau1` is an infinite Thue sequence. -/
theorem tau1_isThueInf : IsThueInf tau1 :=
  tau1Of_isThueInf triWord_isThueInf

/-- `tau1` strictly alternates between `{alpha, gamma}` and `{beta, delta}`. -/
theorem tau1_strict_alternation (i : Nat) : isAG (tau1 (i + 1)) = !(isAG (tau1 i)) :=
  tau1Of_strict_alternation triWord_isThueInf i

/-- **Lemma 9** (repaired with full index range `{i + 1 .. i + 2k - 2}`): for every odd
`k >= 1` and any strictly alternating Thue sequence `u : Nat -> Quad`, there exists a block of
length `k` in `u` starting and ending with the same symbol (`u i = u (i + (k - 1))`). -/
theorem lemma9_odd_equal_endpoints {u : Nat -> Quad}
    (hu : IsThueInf u) (halt : forall i, isAG (u (i + 1)) = !(isAG (u i)))
    {k : Nat} (hk_odd : k % 2 = 1) :
    Exists fun i => u i = u (i + (k - 1)) := by
  cases Nat.lt_or_ge k 3 with
  | inl hlt =>
    have hk1 : k = 1 := by omega
    subst hk1
    exact Exists.intro 0 rfl
  | inr hge3 =>
    by_cases hex : Exists fun i => u i = u (i + (k - 1))
    . exact hex
    . exfalso
      have hne_all : forall j, Not (u j = u (j + (k - 1))) := by
        intro j heq
        exact hex (Exists.intro j heq)
      let p := k - 1
      have hp_pos : 0 < p := by omega
      have hp_even : p % 2 = 0 := by omega
      have hflip : forall j, u (j + p) = flipClass (u j) := by
        intro j
        have hcls : isAG (u j) = isAG (u (j + p)) := by
          rw [quad_alt_class halt j p]
          simp only [hp_even, ite_true]
        exact eq_flipClass_of_same_class_ne hcls (hne_all j)
      apply hu
      refine Exists.intro 0 (Exists.intro (2 * p) (And.intro (by omega) ?_))
      intro m _
      have heq1 : 0 + m = m := Nat.zero_add m
      have heq2 : 0 + 2 * p + m = (m + p) + p := by omega
      rw [heq1, heq2, hflip (m + p), hflip m, flipClass_flipClass]

end PNP.KranjcLMS15TernarySquareFreeCore
