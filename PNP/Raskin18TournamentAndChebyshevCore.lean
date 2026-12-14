/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Rat.Lemmas
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Raskin (2018) Core I: Tournaments, Rational Binomial Bounds, and Elementary Chebyshev Primes

Combinatorial and elementary number-theoretic foundations for Mikhail Raskin,
*"A Superpolynomial Lower Bound for the Size of Non-Deterministic Complement of an Unambiguous
Automaton"* (*ICALP 2018*, LIPIcs Vol. 107, Art. 138, pp. 138:1-138:11,
`https://doi.org/10.4230/LIPIcs.ICALP.2018.138`; `https://arxiv.org/abs/1711.03993`),
built strictly over finite natural-number and rational arithmetic with zero `MeasureTheory`,
zero `Real.exp`, and zero Prime Number Theorem black boxes:

1. **Pure-`Nat` Bernoulli & Tournament Counting (`Section 1`):**
   - Elementary natural-number Bernoulli bound `2 * a ^ (a + 1) < (a + 1) ^ (a + 1)` (`1 <= a`).
   - Exact tournament inequality `2 * 3 ^ k * k ^ (2 * k) < 2 ^ (2 * k ^ 2)` (`3 <= k`) and
     union-bound counting inequality `n ^ h * (2 ^ h - 1) ^ (n - h) < (2 ^ h) ^ (n - h)` for
     `n = 3 * h ^ 2 * 2 ^ h` (`3 <= h`).
2. **Pure-`Nat` and Pure-`Rat` Three-Term Binomial `2/5` Bound (`Section 2`):**
   - `five_mul_pred_pow_lt_two_mul_pow`: `5 * (r - 1) ^ r < 2 * r ^ r` for all `2 <= r`.
   - `one_sub_inv_sq_pow_lt_two_fifths`: `(1 - 1 / (b : Rat) ^ 2) ^ (b ^ 2) < 2 / 5` for `2 <= b`,
     replacing `(1 - 1/b^2)^(b^2) < exp(-1) < 2/5` without real exponentials.
3. **Tournaments, Inbound-Covering Sets, and Greedy Disjoint Matchings (`Section 3`):**
   - Finite-counting existence of `n = 3 * h ^ 2 * 2 ^ h` tournaments with no inbound-covering
     set of size `<= h` (`ICALP Lemma 9` / `arXiv Lemma 6`), plus transitive-tournament control.
   - Greedy vertex-disjoint matching extraction (`ICALP Lemma 7`): any total directed subgraph of
     a tournament with no inbound-covering set of size `<= 2 * r` contains `r` vertex-disjoint edges.
4. **Elementary `[M, 8M]` Chebyshev Prime Supply (`Section 4`):**
   - Replaces PNT (`ICALP Lemma 10` / `arXiv Lemma 7`) via Erdos's primorial bound
     `primorial x <= 4 ^ x` and Kummer's prime-power bound `p ^ v_p(choose (8*M) (4*M)) <= 8 * M`.
   - Proves that for every `N >= 1` and `M = max (2 ^ 16) (N ^ 2)`, the interval `[M, 8 * M]`
     contains strictly more than `N` primes.
-/

set_option autoImplicit false

namespace PNP.Raskin18TournamentAndChebyshevCore

/-! ## Section 1: Pure-Nat Bernoulli and Tournament Counting Inequalities -/

/-- Elementary natural-number Bernoulli lower bound: `(a + m + 1) * a ^ m <= (a + 1) ^ (m + 1)`. -/
theorem bernoulli_nat_mul_pow_le (a : ℕ) :
    ∀ m : ℕ, (a + m + 1) * a ^ m ≤ (a + 1) ^ (m + 1)
  | 0 => by simp
  | m + 1 => by
      have ih := bernoulli_nat_mul_pow_le a m
      calc
        (a + (m + 1) + 1) * a ^ (m + 1)
            = (a + m + 1) * a ^ (m + 1) + a * a ^ m := by ring
        _ ≤ (a + m + 1) * a ^ (m + 1) + (a + m + 1) * a ^ m := by
            gcongr
            omega
        _ = (a + m + 1) * a ^ m * (a + 1) := by ring
        _ ≤ (a + 1) ^ (m + 1) * (a + 1) := Nat.mul_le_mul_right (a + 1) ih
        _ = (a + 1) ^ (m + 2) := by rw [← pow_succ]

/-- Strict natural-number Bernoulli bound: `2 * a ^ (a + 1) < (a + 1) ^ (a + 1)` for `1 <= a`. -/
theorem two_mul_pow_lt_succ_pow {a : ℕ} (ha : 1 ≤ a) :
    2 * a ^ (a + 1) < (a + 1) ^ (a + 1) := by
  have h1 : (a + a + 1) * a ^ a ≤ (a + 1) ^ (a + 1) := bernoulli_nat_mul_pow_le a a
  have hpos : 0 < a ^ a := pow_pos (by omega) a
  have h2 : 2 * a ^ (a + 1) < (a + a + 1) * a ^ a := by
    have hmul : 2 * a ^ (a + 1) = (a + a) * a ^ a := by ring
    rw [hmul]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hpos
  exact lt_of_lt_of_le h2 h1

/-- Auxiliary exponential dominance: `k <= 2 ^ (k - 2)` for all `k >= 4`. -/
theorem self_le_two_pow_sub_two (k : ℕ) (hk : 4 ≤ k) : k ≤ 2 ^ (k - 2) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hsub : k + 1 - 2 = (k - 2) + 1 := by omega
      rw [hsub, pow_succ]
      omega

/-- Auxiliary base comparison: `2 * 3 ^ k < 2 ^ (2 * k)` for all `k >= 3`. -/
theorem two_mul_three_pow_lt_two_pow_two_mul (k : ℕ) (hk : 3 ≤ k) : 2 * 3 ^ k < 2 ^ (2 * k) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hpow : 2 ^ (2 * (k + 1)) = 2 ^ (2 * k) * 4 := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
        norm_num
      rw [hpow, pow_succ]
      omega

/-- Pure-`Nat` tournament Bernoulli inequality: `2 * 3 ^ k * k ^ (2 * k) < 2 ^ (2 * k ^ 2)`
for all `k >= 3`. -/
theorem tournament_bernoulli_ineq {k : ℕ} (hk : 3 ≤ k) :
    2 * 3 ^ k * k ^ (2 * k) < 2 ^ (2 * k ^ 2) := by
  by_cases hk3 : k = 3
  · subst hk3; decide
  · have hk4 : 4 ≤ k := by omega
    have h1 : 2 * 3 ^ k < 2 ^ (2 * k) := two_mul_three_pow_lt_two_pow_two_mul k hk
    have h2 : k ^ (2 * k) ≤ (2 ^ (k - 2)) ^ (2 * k) :=
      Nat.pow_le_pow_left (self_le_two_pow_sub_two k hk4) (2 * k)
    have hpos : 0 < k ^ (2 * k) := pow_pos (by omega) (2 * k)
    have hexp : 2 * k + (k - 2) * (2 * k) ≤ 2 * k ^ 2 := by
      have hmul : (k - 2) * (2 * k) + 4 * k = 2 * k ^ 2 := by
        zify [show 2 ≤ k by omega]
        ring
      omega
    calc
      2 * 3 ^ k * k ^ (2 * k)
          < 2 ^ (2 * k) * k ^ (2 * k) := Nat.mul_lt_mul_of_pos_right h1 hpos
      _ ≤ 2 ^ (2 * k) * (2 ^ (k - 2)) ^ (2 * k) := Nat.mul_le_mul_left _ h2
      _ = 2 ^ (2 * k + (k - 2) * (2 * k)) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ (2 * k ^ 2) := Nat.pow_le_pow_right (by omega) hexp

/-- Pure-`Nat` counting inequality proving that for `h >= 3` and `n = 3 * h ^ 2 * 2 ^ h`,
the union bound over all `h`-element subsets is strictly less than the total count of
tournaments: `n ^ h * (2 ^ h - 1) ^ (n - h) < (2 ^ h) ^ (n - h)`. -/
theorem tournament_counting_ineq {h : ℕ} (hh : 3 ≤ h) :
    let n := 3 * h ^ 2 * 2 ^ h
    n ^ h * (2 ^ h - 1) ^ (n - h) < (2 ^ h) ^ (n - h) := by
  intro n
  set q := 3 * h ^ 2 - 1 with hq_def
  have h2h_ge : 8 ≤ 2 ^ h := by
    have : 2 ^ 3 ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hh
    omega
  have h_lt_2h : h < 2 ^ h := Nat.lt_two_pow_self
  have hq_pos : 1 ≤ q := by
    have : 2 ≤ 3 * h ^ 2 := by nlinarith
    omega
  have hqn : q * 2 ^ h ≤ n - h := by
    have h1 : q * 2 ^ h + 2 ^ h = n := by
      have h3 : q + 1 = 3 * h ^ 2 := by
        have : 1 ≤ 3 * h ^ 2 := by nlinarith
        omega
      calc
        q * 2 ^ h + 2 ^ h = (q + 1) * 2 ^ h := by ring
        _ = 3 * h ^ 2 * 2 ^ h := by rw [h3]
    omega
  have ha_pos : 1 ≤ 2 ^ h - 1 := by omega
  have hbern : 2 * (2 ^ h - 1) ^ (2 ^ h) < (2 ^ h) ^ (2 ^ h) := by
    have h0 := two_mul_pow_lt_succ_pow ha_pos
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ h)] at h0
  have hpow : (2 * (2 ^ h - 1) ^ (2 ^ h)) ^ q < ((2 ^ h) ^ (2 ^ h)) ^ q :=
    Nat.pow_lt_pow_left hbern (by omega)
  rw [mul_pow, ← pow_mul, ← pow_mul] at hpow
  have hpow' : 2 ^ q * (2 ^ h - 1) ^ (q * 2 ^ h) < (2 ^ h) ^ (q * 2 ^ h) := by
    simpa [Nat.mul_comm] using hpow
  set rem := (n - h) - q * 2 ^ h
  have hsplit : q * 2 ^ h + rem = n - h := Nat.add_sub_of_le hqn
  have hrem_pos : 0 < (2 ^ h - 1) ^ rem := pow_pos (by omega) rem
  have hrem_le : (2 ^ h - 1) ^ rem ≤ (2 ^ h) ^ rem :=
    Nat.pow_le_pow_left (Nat.sub_le _ _) rem
  have h2q : 2 ^ q * (2 ^ h - 1) ^ (n - h) < (2 ^ h) ^ (n - h) := by
    rw [← hsplit, pow_add, pow_add, ← mul_assoc]
    calc
      2 ^ q * (2 ^ h - 1) ^ (q * 2 ^ h) * (2 ^ h - 1) ^ rem
          < (2 ^ h) ^ (q * 2 ^ h) * (2 ^ h - 1) ^ rem :=
            Nat.mul_lt_mul_of_pos_right hpow' hrem_pos
      _ ≤ (2 ^ h) ^ (q * 2 ^ h) * (2 ^ h) ^ rem :=
            Nat.mul_le_mul_left _ hrem_le
  have hnh_le : n ^ h ≤ 2 ^ q := by
    have hbi := tournament_bernoulli_ineq hh
    have hmul : 2 * n ^ h = (2 * 3 ^ h * h ^ (2 * h)) * 2 ^ (h ^ 2) := by
      have : n ^ h = 3 ^ h * h ^ (2 * h) * 2 ^ (h ^ 2) := by
        dsimp [n]
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, sq]
      rw [this]; ring
    have h2q1 : 2 * 2 ^ q = 2 ^ (2 * h ^ 2) * 2 ^ (h ^ 2) := by
      have hq1 : q + 1 = 3 * h ^ 2 := by
        have : 1 ≤ 3 * h ^ 2 := by nlinarith
        omega
      calc
        2 * 2 ^ q = 2 ^ (q + 1) := by rw [pow_succ']
        _ = 2 ^ (3 * h ^ 2) := by rw [hq1]
        _ = 2 ^ (2 * h ^ 2 + h ^ 2) := by ring_nf
        _ = 2 ^ (2 * h ^ 2) * 2 ^ (h ^ 2) := by rw [pow_add]
    have hlt : 2 * n ^ h < 2 * 2 ^ q := by
      rw [hmul, h2q1]
      exact Nat.mul_lt_mul_of_pos_right hbi (pow_pos (by omega) _)
    omega
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hnh_le) h2q

/-! ## Section 2: Pure-Nat and Pure-Rat Three-Term Binomial `2/5` Bound -/

/-- Three-term binomial lower bound in `Nat`: for every `a >= 1`,
`5 * a ^ (a + 1) < 2 * (a + 1) ^ (a + 1)`. -/
theorem five_mul_pow_lt_two_mul_succ_pow {a : ℕ} (ha : 1 ≤ a) :
    5 * a ^ (a + 1) < 2 * (a + 1) ^ (a + 1) := by
  have hsum : (a + 1) ^ (a + 1) =
      ∑ j ∈ Finset.range (a + 2), a ^ (a + 1 - j) * 1 ^ j * (a + 1).choose j := by
    have h1 : (a + 1) ^ (a + 1) = (1 + a) ^ (a + 1) := by rw [Nat.add_comm]
    rw [h1, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [one_pow, one_mul, mul_one, Nat.cast_id]
  have hsub : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range (a + 2) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_range]
    omega
  have hle :
      (∑ j ∈ ({0, 1, 2} : Finset ℕ), a ^ (a + 1 - j) * 1 ^ j * (a + 1).choose j) ≤
        (a + 1) ^ (a + 1) := by
    rw [hsum]
    exact Finset.sum_le_sum_of_subset hsub
  have h3 :
      (∑ j ∈ ({0, 1, 2} : Finset ℕ), a ^ (a + 1 - j) * 1 ^ j * (a + 1).choose j) =
        a ^ (a + 1) + a ^ a * (a + 1) + a ^ (a - 1) * (a + 1).choose 2 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Nat.sub_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.add_sub_cancel]
    have hsub2 : a + 1 - 2 = a - 1 := by omega
    rw [hsub2]
    ring
  have hchoose2 : 2 * (a + 1).choose 2 = (a + 1) * a := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    have heven : 2 ∣ (a + 1) * a := by
      rcases Nat.even_or_odd a with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨(2 * m + 1) * m, by ring⟩
      · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
    exact Nat.mul_div_cancel' heven
  have hpow_a : a ^ (a - 1) * a = a ^ a := by
    rw [← pow_succ, Nat.sub_add_cancel ha]
  have hpow_a1 : a ^ a * a = a ^ (a + 1) := by rw [pow_succ]
  have hdouble :
      2 * (a ^ (a + 1) + a ^ a * (a + 1) + a ^ (a - 1) * (a + 1).choose 2) =
        5 * a ^ (a + 1) + 3 * a ^ a := by
    calc
      2 * (a ^ (a + 1) + a ^ a * (a + 1) + a ^ (a - 1) * (a + 1).choose 2)
          = 2 * a ^ (a + 1) + 2 * a ^ a * a + 2 * a ^ a + a ^ (a - 1) * (2 * (a + 1).choose 2) := by
              ring
      _ = 2 * a ^ (a + 1) + 2 * (a ^ a * a) + 2 * a ^ a + a ^ (a - 1) * ((a + 1) * a) := by
              rw [hchoose2]; ring
      _ = 2 * a ^ (a + 1) + 2 * a ^ (a + 1) + 2 * a ^ a + (a + 1) * (a ^ (a - 1) * a) := by
              rw [hpow_a1]; ring
      _ = 4 * a ^ (a + 1) + 2 * a ^ a + (a + 1) * a ^ a := by rw [hpow_a]; ring
      _ = 4 * a ^ (a + 1) + (a ^ a * a) + 3 * a ^ a := by ring
      _ = 5 * a ^ (a + 1) + 3 * a ^ a := by rw [hpow_a1]; ring
  have hpos : 0 < 3 * a ^ a := Nat.mul_pos (by omega) (pow_pos (by omega) a)
  have h2le : 5 * a ^ (a + 1) + 3 * a ^ a ≤ 2 * (a + 1) ^ (a + 1) := by
    rw [← hdouble, ← h3]
    exact Nat.mul_le_mul_left 2 hle
  omega

/-- Pure-`Nat` `2/5` binomial inequality: `5 * (r - 1) ^ r < 2 * r ^ r` for every `2 <= r`. -/
theorem five_mul_pred_pow_lt_two_mul_pow {r : ℕ} (hr : 2 ≤ r) :
    5 * (r - 1) ^ r < 2 * r ^ r := by
  have ha : 1 ≤ r - 1 := by omega
  have h := five_mul_pow_lt_two_mul_succ_pow ha
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ r)] at h

/-- Pure-`Rat` `2/5` binomial inequality replacing `exp(-1) < 2/5`:
`(1 - 1 / (b : Rat) ^ 2) ^ (b ^ 2) < 2 / 5` for every `b >= 2`. -/
theorem one_sub_inv_sq_pow_lt_two_fifths {b : ℕ} (hb : 2 ≤ b) :
    (1 - 1 / ((b : ℚ) ^ 2)) ^ (b ^ 2) < (2 : ℚ) / 5 := by
  set r := b ^ 2 with hr_def
  have hr2 : 2 ≤ r := by nlinarith
  have hr_pos_nat : 0 < r := by omega
  have hnat : 5 * (r - 1) ^ r < 2 * r ^ r := five_mul_pred_pow_lt_two_mul_pow hr2
  have hrat : (5 : ℚ) * ((r - 1 : ℕ) : ℚ) ^ r < 2 * (r : ℚ) ^ r := by
    exact_mod_cast hnat
  have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr hr_pos_nat
  have hr_ne : (r : ℚ) ≠ 0 := hr_pos.ne'
  have hpow_pos : (0 : ℚ) < (r : ℚ) ^ r := pow_pos hr_pos r
  have hbase : (1 : ℚ) - 1 / ((b : ℚ) ^ 2) = ((r - 1 : ℕ) : ℚ) / (r : ℚ) := by
    have hcast : ((r - 1 : ℕ) : ℚ) = (r : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    have hrb : (r : ℚ) = (b : ℚ) ^ 2 := by
      rw [hr_def]
      push_cast
      rfl
    rw [hcast, ← hrb, sub_div, div_self hr_ne]
  rw [hbase, div_pow, div_lt_div_iff₀ hpow_pos (by norm_num : (0 : ℚ) < 5)]
  linarith

/-- Boundary control for `b = 1`: `b ^ 2 - 1 = 0`, showing why `b >= 2` is necessary to keep
the denominator `b ^ 2 - 1` and base-`b` digit alphabet non-degenerate. -/
theorem base_one_degenerate_control : (1 : ℕ) ^ 2 - 1 = 0 ∧ (1 : ℕ) ^ 5 = 1 := by
  decide

/-! ## Section 3: Tournaments, Inbound-Covering Sets, and Greedy Disjoint Matchings -/

/-- A finite tournament on `Fin n`: a complete loopless asymmetric directed graph. -/
@[ext]
structure Tournament (n : ℕ) where
  -- Directed adjacency predicate: `edge u v = true` means edge `{u, v}` is oriented `u -> v`.
  edge : Fin n → Fin n → Bool
  -- No self-loops.
  irrefl : ∀ i : Fin n, edge i i = false
  -- Complete antisymmetry: between any two distinct vertices, exactly one orientation holds.
  antisymm : ∀ i j : Fin n, i ≠ j → edge i j = !(edge j i)

namespace Tournament

/-- Strictly ordered vertex pairs `{ (u, v) | u < v }` on `Fin n`. -/
abbrev UpperEdge (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

/-- Decidable equality on `Tournament n`. -/
instance decidableEq (n : ℕ) : DecidableEq (Tournament n) := fun T₁ T₂ =>
  if h : T₁.edge = T₂.edge then isTrue (Tournament.ext h)
  else isFalse (fun heq => h (congrArg Tournament.edge heq))

/-- Constructs a `Tournament n` from an orientation `f` of all strictly increasing pairs. -/
def ofUpper {n : ℕ} (f : UpperEdge n → Bool) : Tournament n where
  edge i j :=
    if h : i < j then f ⟨(i, j), h⟩
    else if h' : j < i then !(f ⟨(j, i), h'⟩)
    else false
  irrefl i := by simp
  antisymm i j hij := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hnot : ¬ j < i := not_lt.mpr (le_of_lt hlt)
      simp [hlt, hnot]
    · have hnot : ¬ i < j := not_lt.mpr (le_of_lt hgt)
      simp [hgt, hnot]

/-- Evaluation of `ofUpper f` when `i < j`. -/
@[simp] theorem ofUpper_edge_lt {n : ℕ} (f : UpperEdge n → Bool) {i j : Fin n} (h : i < j) :
    (ofUpper f).edge i j = f ⟨(i, j), h⟩ := by
  simp [ofUpper, h]

/-- Evaluation of `ofUpper f` when `j < i`. -/
@[simp] theorem ofUpper_edge_gt {n : ℕ} (f : UpperEdge n → Bool) {i j : Fin n} (h : j < i) :
    (ofUpper f).edge i j = !(f ⟨(j, i), h⟩) := by
  have hnot : ¬ i < j := not_lt.mpr (le_of_lt h)
  simp [ofUpper, hnot, h]

/-- In a tournament, `edge i j = false` for distinct `i, j` iff `edge j i = true`. -/
theorem edge_eq_false_iff_rev {n : ℕ} (T : Tournament n) {i j : Fin n} (hij : i ≠ j) :
    T.edge i j = false ↔ T.edge j i = true := by
  have h := T.antisymm i j hij
  cases hji : T.edge j i <;> simp [h, hji]

/-- A vertex subset `S` is inbound-covering in `T` (`ICALP Definition 8` / `arXiv Definition 5`)
iff every vertex outside `S` has an outgoing edge into `S`. -/
def IsInboundCovering {n : ℕ} (T : Tournament n) (S : Finset (Fin n)) : Prop :=
  ∀ v : Fin n, v ∉ S → ∃ s ∈ S, T.edge v s = true

instance decidableIsInboundCovering {n : ℕ} (T : Tournament n) (S : Finset (Fin n)) :
    Decidable (T.IsInboundCovering S) :=
  inferInstanceAs (Decidable (∀ v : Fin n, v ∉ S → ∃ s ∈ S, T.edge v s = true))

/-- Any superset of an inbound-covering set is again inbound-covering. -/
theorem isInboundCovering_mono {n : ℕ} (T : Tournament n) {S S' : Finset (Fin n)}
    (hsub : S ⊆ S') (hcov : T.IsInboundCovering S) : T.IsInboundCovering S' := by
  intro v hv
  obtain ⟨s, hs, hedge⟩ := hcov v (fun hmem => hv (hsub hmem))
  exact ⟨s, hsub hs, hedge⟩

/-- Predicate asserting that `T` has no inbound-covering set of cardinality at most `h`. -/
def NoSmallInboundCovering {n : ℕ} (T : Tournament n) (h : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ h → ¬ T.IsInboundCovering S

/-- If `T` has no inbound-covering set of size at most `h >= 1`, then every vertex has at least
one outgoing edge (otherwise `{i}` would be inbound-covering of size `1`). -/
theorem out_edge_exists_of_noSmallInboundCovering {n h : ℕ} (T : Tournament n)
    (hh : 1 ≤ h) (hno : T.NoSmallInboundCovering h) (i : Fin n) :
    ∃ j : Fin n, T.edge i j = true := by
  have hnot : ¬ T.IsInboundCovering ({i} : Finset (Fin n)) :=
    hno {i} (by simpa using hh)
  unfold IsInboundCovering at hnot
  push Not at hnot
  obtain ⟨j, hj_not, hj_no⟩ := hnot
  have hij : i ≠ j := by
    intro heq
    subst heq
    exact hj_not (Finset.mem_singleton_self i)
  have hji_false : T.edge j i = false := by
    have h1 := hj_no i (Finset.mem_singleton_self i)
    cases h : T.edge j i
    · rfl
    · exact absurd h h1
  exact ⟨j, (T.edge_eq_false_iff_rev hij.symm).mp hji_false⟩

/-- Upper edges crossing between `S` and its complement. -/
private def isCrossEdge {n : ℕ} (S : Finset (Fin n)) (e : UpperEdge n) : Bool :=
  decide ((e.1.1 ∈ S ∧ e.1.2 ∉ S) ∨ (e.1.1 ∉ S ∧ e.1.2 ∈ S))

/-- Ordered upper edge formed by a vertex outside `S` and a vertex in `S`. -/
private def pairToCrossEdge {n : ℕ} (S : Finset (Fin n))
    (p : { v : Fin n // v ∉ S } × { s : Fin n // s ∈ S }) :
    { e : UpperEdge n // isCrossEdge S e = true } :=
  if h : p.1.1 < p.2.1 then
    ⟨⟨(p.1.1, p.2.1), h⟩, by simp [isCrossEdge, p.1.2, p.2.2]⟩
  else
    have hlt : p.2.1 < p.1.1 := by
      have hne : p.1.1 ≠ p.2.1 := fun heq => p.1.2 (heq ▸ p.2.2)
      exact lt_of_le_of_ne (not_lt.mp h) hne.symm
    ⟨⟨(p.2.1, p.1.1), hlt⟩, by simp [isCrossEdge, p.1.2, p.2.2]⟩

/-- Inverse projection from a crossing upper edge to `(v not in S, s in S)`. -/
private def crossEdgeToPair {n : ℕ} (S : Finset (Fin n))
    (e : { e : UpperEdge n // isCrossEdge S e = true }) :
    { v : Fin n // v ∉ S } × { s : Fin n // s ∈ S } :=
  if h : e.1.1.1 ∈ S then
    have h2 : e.1.1.2 ∉ S := by
      have hc := e.2
      simp only [isCrossEdge, decide_eq_true_eq] at hc
      rcases hc with ⟨_, hnot⟩ | ⟨hnot, _⟩
      · exact hnot
      · exact absurd h hnot
    (⟨e.1.1.2, h2⟩, ⟨e.1.1.1, h⟩)
  else
    have h2 : e.1.1.2 ∈ S := by
      have hc := e.2
      simp only [isCrossEdge, decide_eq_true_eq] at hc
      rcases hc with ⟨hmem, _⟩ | ⟨_, hmem⟩
      · exact absurd hmem h
      · exact hmem
    (⟨e.1.1.1, h⟩, ⟨e.1.1.2, h2⟩)

/-- Explicit bijection between `S^c x S` and crossing upper edges of `S`. -/
private def crossEdgeEquiv {n : ℕ} (S : Finset (Fin n)) :
    ({ v : Fin n // v ∉ S } × { s : Fin n // s ∈ S }) ≃
      { e : UpperEdge n // isCrossEdge S e = true } where
  toFun := pairToCrossEdge S
  invFun := crossEdgeToPair S
  left_inv p := by
    unfold pairToCrossEdge crossEdgeToPair
    split_ifs with h1 h2 h3
    · exact absurd h2 p.1.2
    · rfl
    · rfl
    · exact absurd p.2.2 h3
  right_inv e := by
    unfold pairToCrossEdge crossEdgeToPair
    split_ifs with h1 h2 h3
    · exfalso
      exact not_lt_of_gt e.1.2 h2
    · rfl
    · rfl
    · exfalso
      exact h3 e.1.2

/-- Exact orientation characterization along a crossing pair `(v not in S, s in S)`:
`(ofUpper f).edge v s = false` iff `f (pairToCrossEdge S (v, s)) = decide (s < v)`. -/
private theorem ofUpper_cross_edge_eq_false {n : ℕ} (S : Finset (Fin n))
    (f : UpperEdge n → Bool) (v : { v : Fin n // v ∉ S }) (s : { s : Fin n // s ∈ S }) :
    (ofUpper f).edge v.1 s.1 = false ↔ f (pairToCrossEdge S (v, s)).1 = decide (s.1 < v.1) := by
  unfold pairToCrossEdge
  by_cases h : v.1 < s.1
  · have hnot : ¬ s.1 < v.1 := not_lt.mpr (le_of_lt h)
    simp [h, hnot]
  · have hne : v.1 ≠ s.1 := fun heq => v.2 (heq ▸ s.2)
    have hlt : s.1 < v.1 := lt_of_le_of_ne (not_lt.mp h) hne.symm
    simp only [h, ↓reduceDIte, ofUpper_edge_gt f hlt, decide_eq_true hlt]
    cases f ⟨(s.1, v.1), hlt⟩ <;> simp

/-- For a fixed `v not in S`, the unique tuple of crossing-edge bits that denies `v` any outgoing
edge into `S`. -/
private def badCrossTuple {n : ℕ} (S : Finset (Fin n)) (v : { v : Fin n // v ∉ S }) :
    { s : Fin n // s ∈ S } → Bool :=
  fun s => decide (s.1 < v.1)

/-- Cardinality of `{ g : { s // s in S } -> Bool // g != badCrossTuple S v }` is
`2 ^ S.card - 1`. -/
private theorem card_ne_badCrossTuple {n : ℕ} (S : Finset (Fin n)) (v : { v : Fin n // v ∉ S }) :
    Fintype.card { g : { s : Fin n // s ∈ S } → Bool // g ≠ badCrossTuple S v } =
      2 ^ S.card - 1 := by
  classical
  have hcompl := Fintype.card_subtype_compl (fun g : { s : Fin n // s ∈ S } → Bool => g = badCrossTuple S v)
  have heq1 : Fintype.card { g : { s : Fin n // s ∈ S } → Bool // g = badCrossTuple S v } = 1 :=
    Fintype.card_unique
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, heq1] at hcompl
  exact hcompl

/-- Exact count of tournaments on `Fin n` (encoded as `UpperEdge n -> Bool`) for which a fixed
subset `S` is inbound-covering:
`2 ^ |NonCrossEdge S| * (2 ^ |S| - 1) ^ (n - |S|)`. -/
theorem card_upper_inboundCovering {n : ℕ} (S : Finset (Fin n)) :
    (Finset.univ.filter (fun f : UpperEdge n → Bool =>
      (ofUpper f).IsInboundCovering S)).card =
      2 ^ Fintype.card { e : UpperEdge n // isCrossEdge S e = false } *
        (2 ^ S.card - 1) ^ (n - S.card) := by
  classical
  let NonCross := { e : UpperEdge n // isCrossEdge S e = false }
  let VOut := { v : Fin n // v ∉ S }
  let VIn := { s : Fin n // s ∈ S }
  let GoodCross := (v : VOut) → { g : VIn → Bool // g ≠ badCrossTuple S v }
  -- Equivalence splitting an `UpperEdge n -> Bool` with `IsInboundCovering S` into non-crossing
  -- bits and valid crossing tuples per vertex outside `S`.
  let equiv :
      { f : UpperEdge n → Bool // (ofUpper f).IsInboundCovering S } ≃
        (NonCross → Bool) × GoodCross :=
    { toFun := fun f =>
        (fun e => f.1 e.1,
         fun v => ⟨fun s => f.1 (pairToCrossEdge S (v, s)).1, by
           intro hEq
           obtain ⟨s, hs, hedge⟩ := f.2 v.1 v.2
           have hfalse : (ofUpper f.1).edge v.1 s = false := by
             rw [ofUpper_cross_edge_eq_false S f.1 v ⟨s, hs⟩]
             exact congrFun hEq ⟨s, hs⟩
           rw [hfalse] at hedge
           cases hedge⟩)
      invFun := fun p =>
        let f : UpperEdge n → Bool := fun e =>
          if hc : isCrossEdge S e = true then
            let pr := crossEdgeToPair S ⟨e, hc⟩
            (p.2 pr.1).1 pr.2
          else
            p.1 ⟨e, Bool.eq_false_iff.mpr hc⟩
        ⟨f, by
          intro v hv
          have hne := (p.2 ⟨v, hv⟩).2
          have hex : ∃ s : VIn, (p.2 ⟨v, hv⟩).1 s ≠ badCrossTuple S ⟨v, hv⟩ s := by
            by_contra hall
            push Not at hall
            exact hne (funext hall)
          obtain ⟨s, hsne⟩ := hex
          refine ⟨s.1, s.2, ?_⟩
          by_contra hnottrue
          have hfalse : (ofUpper f).edge v s.1 = false := by
            cases h : (ofUpper f).edge v s.1
            · rfl
            · exact absurd h hnottrue
          rw [ofUpper_cross_edge_eq_false S f ⟨v, hv⟩ s] at hfalse
          have hce := (pairToCrossEdge S (⟨v, hv⟩, s)).2
          have hinv : crossEdgeToPair S ⟨(pairToCrossEdge S (⟨v, hv⟩, s)).1, hce⟩ = (⟨v, hv⟩, s) :=
            (crossEdgeEquiv S).left_inv (⟨v, hv⟩, s)
          simp only [f, hce, ↓reduceDIte] at hfalse
          rw [hinv] at hfalse
          exact hsne hfalse⟩
      left_inv := fun f => by
        ext e
        dsimp
        split_ifs with hc
        · have hinv : pairToCrossEdge S (crossEdgeToPair S ⟨e, hc⟩) = ⟨e, hc⟩ :=
            (crossEdgeEquiv S).right_inv ⟨e, hc⟩
          rw [hinv]
        · rfl
      right_inv := fun p => by
        refine Prod.ext (funext fun e => ?_) (funext fun v => Subtype.ext (funext fun s => ?_))
        · dsimp
          have hnc : ¬ isCrossEdge S e.1 = true := by simp [e.2]
          simp [hnc]
        · dsimp
          have hce := (pairToCrossEdge S (v, s)).2
          have hinv : crossEdgeToPair S ⟨(pairToCrossEdge S (v, s)).1, hce⟩ = (v, s) :=
            (crossEdgeEquiv S).left_inv (v, s)
          simp only [hce, ↓reduceDIte]
          rw [hinv] }
  rw [← Fintype.card_subtype, Fintype.card_congr equiv, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_pi]
  congr 1
  calc
    ∏ v : VOut, Fintype.card { g : VIn → Bool // g ≠ badCrossTuple S v }
        = ∏ _v : VOut, (2 ^ S.card - 1) :=
          Finset.prod_congr rfl fun v _ => card_ne_badCrossTuple S v
    _ = (2 ^ S.card - 1) ^ Fintype.card VOut := by
          rw [Finset.prod_const, Finset.card_univ]
    _ = (2 ^ S.card - 1) ^ (n - S.card) := by
          congr 1
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

/-- Splitting the total cardinality of `UpperEdge n` into non-crossing and crossing edges
for any subset `S : Finset (Fin n)`:
`|UpperEdge n| = |NonCrossEdge S| + (n - |S|) * |S|`. -/
theorem card_upperEdge_split {n : ℕ} (S : Finset (Fin n)) :
    Fintype.card (UpperEdge n) =
      Fintype.card { e : UpperEdge n // isCrossEdge S e = false } +
        (n - S.card) * S.card := by
  classical
  have hpart :
      Fintype.card (UpperEdge n) =
        Fintype.card { e : UpperEdge n // isCrossEdge S e = false } +
          Fintype.card { e : UpperEdge n // isCrossEdge S e = true } := by
    have heq :
        UpperEdge n ≃
          { e : UpperEdge n // isCrossEdge S e = false } ⊕
            { e : UpperEdge n // isCrossEdge S e = true } :=
      { toFun := fun e =>
          if h : isCrossEdge S e = false then Sum.inl ⟨e, h⟩
          else Sum.inr ⟨e, Bool.eq_true_of_not_eq_false h⟩
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun e => by dsimp; split_ifs <;> rfl
        right_inv := fun x => by
          rcases x with ⟨e, he⟩ | ⟨e, he⟩
          · simp [he]
          · simp [he] }
    rw [Fintype.card_congr heq, Fintype.card_sum]
  rw [hpart, ← Fintype.card_congr (crossEdgeEquiv S), Fintype.card_prod,
    Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

/-- **ICALP Lemma 9 / arXiv Lemma 6 (Exact Size):** For every `h >= 3`, letting
`n = 3 * h ^ 2 * 2 ^ h`, there exists a tournament `T : Tournament n` with no inbound-covering
set of size at most `h`. -/
theorem exists_tournament_noSmallInboundCovering_exact {h : ℕ} (hh : 3 ≤ h) :
    ∃ T : Tournament (3 * h ^ 2 * 2 ^ h), T.NoSmallInboundCovering h := by
  classical
  set n := 3 * h ^ 2 * 2 ^ h with hn_def
  have hhn : h ≤ n := by
    have h2 : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by omega)
    nlinarith
  let setsH : Finset (Finset (Fin n)) := Finset.univ.filter (fun S : Finset (Fin n) => S.card = h)
  let bad (S : Finset (Fin n)) : Finset (UpperEdge n → Bool) :=
    Finset.univ.filter (fun f => (ofUpper f).IsInboundCovering S)
  let allBad : Finset (UpperEdge n → Bool) := setsH.biUnion bad
  have hall_lt : allBad.card < Fintype.card (UpperEdge n → Bool) := by
    have hle1 : allBad.card ≤ ∑ S ∈ setsH, (bad S).card := Finset.card_biUnion_le
    have htotal : Fintype.card (UpperEdge n → Bool) = 2 ^ Fintype.card (UpperEdge n) := by
      rw [Fintype.card_fun, Fintype.card_bool]
    have hterm : ∀ S ∈ setsH,
        n ^ h * (bad S).card < Fintype.card (UpperEdge n → Bool) := by
      intro S hS
      have hScard : S.card = h := (Finset.mem_filter.mp hS).2
      rw [htotal, card_upperEdge_split S, hScard, pow_add, mul_comm (n - h) h, pow_mul]
      dsimp [bad]
      rw [card_upper_inboundCovering S, hScard]
      have hci := tournament_counting_ineq hh
      dsimp only at hci
      rw [← hn_def] at hci
      have hpos : 0 < 2 ^ Fintype.card { e : UpperEdge n // isCrossEdge S e = false } :=
        pow_pos (by omega) _
      calc
        n ^ h * (2 ^ Fintype.card { e : UpperEdge n // isCrossEdge S e = false } *
            (2 ^ h - 1) ^ (n - h))
            = 2 ^ Fintype.card { e : UpperEdge n // isCrossEdge S e = false } *
                (n ^ h * (2 ^ h - 1) ^ (n - h)) := by ring
        _ < 2 ^ Fintype.card { e : UpperEdge n // isCrossEdge S e = false } *
              (2 ^ h) ^ (n - h) := Nat.mul_lt_mul_of_pos_left hci hpos
        _ = 2 ^ Fintype.card { e : UpperEdge n // isCrossEdge S e = false } *
              (2 ^ h) ^ (n - h) := rfl
    have hsets_card : setsH.card = n.choose h := by
      have : setsH = Finset.powersetCard h (Finset.univ : Finset (Fin n)) := by
        ext S
        simp [setsH, Finset.mem_powersetCard]
      rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hchoose_le : setsH.card ≤ n ^ h := by
      rw [hsets_card, Nat.choose_eq_descFactorial_div_factorial]
      exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow n h)
    have hsets_nonempty : setsH.Nonempty := by
      have hpos : 0 < setsH.card := by
        rw [hsets_card]
        exact Nat.choose_pos hhn
      exact Finset.card_pos.mp hpos
    have hsum_lt :
        n ^ h * (∑ S ∈ setsH, (bad S).card) <
          setsH.card * Fintype.card (UpperEdge n → Bool) := by
      rw [Finset.mul_sum]
      calc
        ∑ S ∈ setsH, n ^ h * (bad S).card
            < ∑ _S ∈ setsH, Fintype.card (UpperEdge n → Bool) :=
              Finset.sum_lt_sum_of_nonempty hsets_nonempty hterm
        _ = setsH.card * Fintype.card (UpperEdge n → Bool) := by
              rw [Finset.sum_const, smul_eq_mul]
    have hnh_pos : 0 < n ^ h := pow_pos (by omega) h
    have hmul_lt : n ^ h * allBad.card < n ^ h * Fintype.card (UpperEdge n → Bool) := by
      calc
        n ^ h * allBad.card ≤ n ^ h * ∑ S ∈ setsH, (bad S).card := Nat.mul_le_mul_left _ hle1
        _ < setsH.card * Fintype.card (UpperEdge n → Bool) := hsum_lt
        _ ≤ n ^ h * Fintype.card (UpperEdge n → Bool) := Nat.mul_le_mul_right _ hchoose_le
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  have hex : ∃ f : UpperEdge n → Bool, f ∉ allBad := by
    by_contra hall
    push Not at hall
    have heq : allBad = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [heq, Finset.card_univ] at hall_lt
    exact lt_irrefl _ hall_lt
  obtain ⟨f, hf⟩ := hex
  refine ⟨ofUpper f, ?_⟩
  intro S hScard hcov
  obtain ⟨S', hSS', hS'card⟩ :=
    Finset.exists_superset_card_eq (s := S) hScard (by simpa [Fintype.card_fin] using hhn)
  have hcov' : (ofUpper f).IsInboundCovering S' := isInboundCovering_mono _ hSS' hcov
  have hmem : f ∈ allBad := Finset.mem_biUnion.mpr
    ⟨S', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'card⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcov'⟩⟩
  exact hf hmem

/-- **ICALP Lemma 9 / arXiv Lemma 6 (All `h >= 1`):** For every `h >= 1`, there exists `n >= 1`
and a tournament on `Fin n` with no inbound-covering set of size at most `h`. -/
theorem exists_tournament_noSmallInboundCovering {h : ℕ} (_hh : 1 ≤ h) :
    ∃ (n : ℕ), 1 ≤ n ∧ ∃ T : Tournament n, T.NoSmallInboundCovering h := by
  let h' := max h 3
  have hh' : 3 ≤ h' := le_max_right h 3
  obtain ⟨T, hT⟩ := exists_tournament_noSmallInboundCovering_exact hh'
  refine ⟨3 * h' ^ 2 * 2 ^ h', by have := Nat.one_le_pow h' 2 (by omega); nlinarith, T, ?_⟩
  intro S hS
  exact hT S (hS.trans (le_max_left h 3))

/-- **Greedy Vertex-Disjoint Matching Extraction (`ICALP Lemma 7`):**
If `T : Tournament n` has no inbound-covering set of size at most `h`, `2 * r <= h + 1`, and
`E` is a total directed subgraph of `T`, then `E` contains `r` pairwise vertex-disjoint edges. -/
theorem greedy_vertex_disjoint_matching {n h : ℕ} (T : Tournament n)
    (hno : T.NoSmallInboundCovering h) (E : Fin n → Fin n → Prop)
    (hsub : ∀ x y, E x y → T.edge x y = true) (htot : ∀ x, ∃ y, E x y) :
    ∀ r : ℕ, 2 * r ≤ h + 1 →
      ∃ (u v : Fin r → Fin n),
        Function.Injective (Sum.elim u v) ∧ ∀ t : Fin r, E (u t) (v t)
  | 0, _ =>
      ⟨Fin.elim0, Fin.elim0,
        fun a => by cases a with | inl i => exact Fin.elim0 i | inr i => exact Fin.elim0 i,
        fun i => Fin.elim0 i⟩
  | r + 1, hr => by
      classical
      obtain ⟨u, v, hinj, hE⟩ := greedy_vertex_disjoint_matching T hno E hsub htot r (by omega)
      let S : Finset (Fin n) := Finset.univ.image u ∪ Finset.univ.image v
      have hScard : S.card ≤ h := by
        have h1 := Finset.card_union_le (Finset.univ.image u) (Finset.univ.image v)
        have h2 : (Finset.univ.image u).card ≤ r := by
          simpa using Finset.card_image_le (f := u) (s := Finset.univ)
        have h3 : (Finset.univ.image v).card ≤ r := by
          simpa using Finset.card_image_le (f := v) (s := Finset.univ)
        dsimp [S]
        omega
      have hnot : ¬ T.IsInboundCovering S := hno S hScard
      unfold IsInboundCovering at hnot
      push Not at hnot
      obtain ⟨x, hx_not, hx_no⟩ := hnot
      obtain ⟨y, hExy⟩ := htot x
      have hTxy : T.edge x y = true := hsub x y hExy
      have hy_not : y ∉ S := fun hy => hx_no y hy hTxy
      have hxy : x ≠ y := fun heq => by subst heq; rw [T.irrefl] at hTxy; cases hTxy
      let u' : Fin (r + 1) → Fin n := Fin.snoc u x
      let v' : Fin (r + 1) → Fin n := Fin.snoc v y
      have hmem_u : ∀ i : Fin r, u i ∈ S := fun i =>
        Finset.mem_union_left _ (Finset.mem_image_of_mem u (Finset.mem_univ i))
      have hmem_v : ∀ i : Fin r, v i ∈ S := fun i =>
        Finset.mem_union_right _ (Finset.mem_image_of_mem v (Finset.mem_univ i))
      -- Helper reducing `Sum.elim u' v'` equality to prior injectivity or `x, y not in S`.
      have hsnoc_ne_x : ∀ a : Fin r ⊕ Fin r, Sum.elim u v a ≠ x := fun a hEq => by
        cases a with
        | inl i => exact hx_not (hEq ▸ hmem_u i)
        | inr i => exact hx_not (hEq ▸ hmem_v i)
      have hsnoc_ne_y : ∀ a : Fin r ⊕ Fin r, Sum.elim u v a ≠ y := fun a hEq => by
        cases a with
        | inl i => exact hy_not (hEq ▸ hmem_u i)
        | inr i => exact hy_not (hEq ▸ hmem_v i)
      let liftOld : Fin r ⊕ Fin r → Fin (r + 1) ⊕ Fin (r + 1) :=
        Sum.map Fin.castSucc Fin.castSucc
      have hinj' : Function.Injective (Sum.elim u' v') := by
        intro a b hab
        have classify : ∀ c : Fin (r + 1) ⊕ Fin (r + 1),
            (c = Sum.inl (Fin.last r)) ∨ (c = Sum.inr (Fin.last r)) ∨
              ∃ c₀ : Fin r ⊕ Fin r, c = liftOld c₀ := by
          intro c
          cases c with
          | inl i =>
              refine Fin.lastCases (Or.inl rfl) (fun i' => Or.inr (Or.inr ⟨Sum.inl i', rfl⟩)) i
          | inr i =>
              refine Fin.lastCases (Or.inr (Or.inl rfl))
                (fun i' => Or.inr (Or.inr ⟨Sum.inr i', rfl⟩)) i
        have eval_lift : ∀ c₀ : Fin r ⊕ Fin r,
            Sum.elim u' v' (liftOld c₀) = Sum.elim u v c₀ := fun c₀ => by
          cases c₀ <;> simp [liftOld, u', v']
        rcases classify a with rfl | rfl | ⟨a₀, rfl⟩ <;>
          rcases classify b with rfl | rfl | ⟨b₀, rfl⟩
        · rfl
        · simp [u', v'] at hab; exact absurd hab hxy
        · rw [eval_lift] at hab; simp [u'] at hab; exact absurd hab.symm (hsnoc_ne_x b₀)
        · simp [u', v'] at hab; exact absurd hab.symm hxy
        · rfl
        · rw [eval_lift] at hab; simp [v'] at hab; exact absurd hab.symm (hsnoc_ne_y b₀)
        · rw [eval_lift] at hab; simp [u'] at hab; exact absurd hab (hsnoc_ne_x a₀)
        · rw [eval_lift] at hab; simp [v'] at hab; exact absurd hab (hsnoc_ne_y a₀)
        · rw [eval_lift, eval_lift] at hab
          exact congrArg liftOld (hinj hab)
      refine ⟨u', v', hinj', fun t => ?_⟩
      refine Fin.lastCases ?_ (fun i => ?_) t
      · simp [u', v', hExy]
      · simp [u', v', hE i]

/-- **ICALP Lemma 7 (Full Statement for `k >= 2`):** There exists a tournament `T` on
`n = 12 * k ^ 2 * 2 ^ (2 * k)` vertices such that every total directed subgraph `E` of `T`
contains `k` pairwise vertex-disjoint directed edges. -/
theorem exists_tournament_with_matching_property {k : ℕ} (hk : 2 ≤ k) :
    ∃ T : Tournament (12 * k ^ 2 * 2 ^ (2 * k)),
      T.NoSmallInboundCovering (2 * k) ∧
      ∀ E : Fin (12 * k ^ 2 * 2 ^ (2 * k)) → Fin (12 * k ^ 2 * 2 ^ (2 * k)) → Prop,
        (∀ x y, E x y → T.edge x y = true) →
        (∀ x, ∃ y, E x y) →
        ∃ (u v : Fin k → Fin (12 * k ^ 2 * 2 ^ (2 * k))),
          Function.Injective (Sum.elim u v) ∧ ∀ t : Fin k, E (u t) (v t) := by
  have h2k : 3 ≤ 2 * k := by omega
  have hn_eq : 3 * (2 * k) ^ 2 * 2 ^ (2 * k) = 12 * k ^ 2 * 2 ^ (2 * k) := by ring
  rw [← hn_eq]
  obtain ⟨T0, hT0⟩ := exists_tournament_noSmallInboundCovering_exact h2k
  exact ⟨T0, hT0, fun E hsub htot => greedy_vertex_disjoint_matching T0 hT0 E hsub htot k (by omega)⟩

/-- Transitive tournament on `Fin n` where `i -> j` iff `i < j`. -/
def transitiveTournament (n : ℕ) : Tournament n where
  edge i j := decide (i < j)
  irrefl i := by simp
  antisymm i j hij := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hnot : ¬ j < i := not_lt.mpr (le_of_lt hlt)
      simp [hlt, hnot]
    · have hnot : ¬ i < j := not_lt.mpr (le_of_lt hgt)
      simp [hgt, hnot]

/-- Negative control: in the transitive tournament on `Fin n` (`n >= 1`), the singleton
`{n - 1}` is an inbound-covering set of size `1`, so it violates `NoSmallInboundCovering 1`. -/
theorem transitive_tournament_inboundCovering_one {n : ℕ} (hn : 1 ≤ n) :
    (transitiveTournament n).IsInboundCovering ({⟨n - 1, by omega⟩} : Finset (Fin n)) ∧
      ¬ (transitiveTournament n).NoSmallInboundCovering 1 := by
  have hcov : (transitiveTournament n).IsInboundCovering ({⟨n - 1, by omega⟩} : Finset (Fin n)) := by
    intro v hv
    refine ⟨⟨n - 1, by omega⟩, Finset.mem_singleton_self _, ?_⟩
    have hne : v.val ≠ n - 1 := by
      intro heq
      apply hv
      rw [Finset.mem_singleton]
      exact Fin.ext heq
    have hlt : v.val < n - 1 := by have := v.isLt; omega
    simp only [transitiveTournament, decide_eq_true_eq, Fin.lt_def]
    exact hlt
  exact ⟨hcov, fun hno => hno {⟨n - 1, by omega⟩} (by simp) hcov⟩

end Tournament

/-! ## Section 4: Elementary `[M, 8M]` Chebyshev Prime Lower Bound (Zero PNT) -/

/-- The finite set of primes in the closed interval `[a, b]`. -/
def primesInInterval (a b : ℕ) : Finset ℕ :=
  (Finset.Icc a b).filter Nat.Prime

/-- Erdos's elementary primorial upper bound: the product of all primes `<= x` is at most `4 ^ x`. -/
theorem erdos_primorial_le_four_pow (x : ℕ) :
    (∏ p ∈ (Finset.range (x + 1)).filter Nat.Prime, p) ≤ 4 ^ x :=
  primorial_le_four_pow x

/-- Kummer's prime-power upper bound on binomial coefficients: for `0 < n`, every prime power
dividing `n.choose k` is at most `n`. -/
theorem kummer_prime_pow_choose_le {n k p : ℕ} (hn : 0 < n) :
    p ^ (n.choose k).factorization p ≤ n :=
  Nat.pow_factorization_choose_le hn

/-- Elementary Chebyshev prime-counting inequality on `[M, 8 * M]` (`M >= 1`):
`2 ^ (6 * M) <= (8 * M + 1) * (8 * M) ^ (Nat.sqrt (8 * M) + |primesInInterval M (8 * M)|)`. -/
theorem centralBinom_chebyshev_bound {M : ℕ} (hM : 1 ≤ M) :
    2 ^ (6 * M) ≤
      (8 * M + 1) * (8 * M) ^ (Nat.sqrt (8 * M) + (primesInInterval M (8 * M)).card) := by
  have hcb_lb : 2 ^ (8 * M) ≤ (8 * M + 1) * Nat.centralBinom (4 * M) := by
    have h := Nat.four_pow_le_two_mul_add_one_mul_centralBinom (4 * M)
    have h4 : 4 ^ (4 * M) = 2 ^ (8 * M) := by
      calc
        4 ^ (4 * M) = (2 ^ 2) ^ (4 * M) := by norm_num
        _ = 2 ^ (2 * (4 * M)) := by rw [← pow_mul]
        _ = 2 ^ (8 * M) := by ring_nf
    have h8 : 2 * (4 * M) + 1 = 8 * M + 1 := by omega
    rwa [h4, h8] at h
  let f : ℕ → ℕ := fun p => p ^ (Nat.centralBinom (4 * M)).factorization p
  let S : Finset ℕ := (Finset.range (8 * M + 1)).filter Nat.Prime
  have hprod_eq : Nat.centralBinom (4 * M) = ∏ p ∈ S, f p := by
    have h1 := Nat.prod_pow_factorization_centralBinom (4 * M)
    have h8 : 2 * (4 * M) + 1 = 8 * M + 1 := by omega
    rw [h8] at h1
    rw [← h1]
    symm
    refine Finset.prod_filter_of_ne fun p _ hne => ?_
    contrapose hne
    dsimp [f]
    rw [Nat.factorization_eq_zero_of_not_prime _ hne, pow_zero]
  let S_hi : Finset ℕ := S.filter (fun p => M ≤ p)
  let S_lo : Finset ℕ := S.filter (fun p => ¬ (M ≤ p))
  let S_sq : Finset ℕ := S_lo.filter (fun p => p ≤ Nat.sqrt (8 * M))
  let S_mid : Finset ℕ := S_lo.filter (fun p => ¬ (p ≤ Nat.sqrt (8 * M)))
  have hsplit1 : (∏ p ∈ S, f p) = (∏ p ∈ S_hi, f p) * (∏ p ∈ S_lo, f p) :=
    (Finset.prod_filter_mul_prod_filter_not S (fun p => M ≤ p) f).symm
  have hsplit2 : (∏ p ∈ S_lo, f p) = (∏ p ∈ S_sq, f p) * (∏ p ∈ S_mid, f p) :=
    (Finset.prod_filter_mul_prod_filter_not S_lo (fun p => p ≤ Nat.sqrt (8 * M)) f).symm
  have hhi_eq : S_hi = primesInInterval M (8 * M) := by
    ext p
    simp only [S_hi, S, primesInInterval, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    exact ⟨fun ⟨⟨hlt, hp⟩, hge⟩ => ⟨⟨hge, by omega⟩, hp⟩,
      fun ⟨⟨hge, hle⟩, hp⟩ => ⟨⟨by omega, hp⟩, hge⟩⟩
  have h8M_pos : 0 < 8 * M := by omega
  have hf_le : ∀ p, f p ≤ 8 * M := fun p => by
    dsimp [f]
    have hcb : Nat.centralBinom (4 * M) = (8 * M).choose (4 * M) := by
      rw [Nat.centralBinom_eq_two_mul_choose]; congr 1; omega
    rw [hcb]
    exact Nat.pow_factorization_choose_le h8M_pos
  have hhi_le : (∏ p ∈ S_hi, f p) ≤ (8 * M) ^ (primesInInterval M (8 * M)).card := by
    rw [← hhi_eq]
    exact (Finset.prod_le_prod fun p _ => hf_le p).trans (by rw [Finset.prod_const])
  have hsq_le : (∏ p ∈ S_sq, f p) ≤ (8 * M) ^ Nat.sqrt (8 * M) := by
    have hcard : S_sq.card ≤ Nat.sqrt (8 * M) := by
      have hsub : S_sq ⊆ Finset.Icc 1 (Nat.sqrt (8 * M)) := by
        intro p hp
        simp only [S_sq, S_lo, S, Finset.mem_filter] at hp
        exact Finset.mem_Icc.mpr ⟨hp.1.1.2.one_lt.le, hp.2⟩
      exact (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])
    exact ((Finset.prod_le_prod fun p _ => hf_le p).trans (by rw [Finset.prod_const])).trans
      (Nat.pow_le_pow_right h8M_pos hcard)
  have hmid_le : (∏ p ∈ S_mid, f p) ≤ 2 ^ (2 * M) := by
    have hsub : S_mid ⊆ (Finset.range (M + 1)).filter Nat.Prime := by
      intro p hp
      simp only [S_mid, S_lo, S, Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact ⟨by omega, hp.1.1.2⟩
    have hterm : ∀ p ∈ S_mid, f p ≤ p := by
      intro p hp
      simp only [S_mid, S_lo, S, Finset.mem_filter] at hp
      dsimp [f]
      have hcb : Nat.centralBinom (4 * M) = (8 * M).choose (4 * M) := by
        rw [Nat.centralBinom_eq_two_mul_choose]; congr 1; omega
      rw [hcb]
      have hsq : 8 * M < p ^ 2 := by
        simpa [sq] using Nat.sqrt_lt'.mp (not_le.mp hp.2)
      exact (Nat.pow_le_pow_right hp.1.1.2.pos (Nat.factorization_choose_le_one hsq)).trans
        (pow_one p).le
    calc
      (∏ p ∈ S_mid, f p) ≤ ∏ p ∈ S_mid, p := Finset.prod_le_prod hterm
      _ ≤ ∏ p ∈ (Finset.range (M + 1)).filter Nat.Prime, p :=
            Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ =>
              (Finset.mem_filter.mp hp).2.one_lt.le
      _ ≤ 4 ^ M := erdos_primorial_le_four_pow M
      _ = 2 ^ (2 * M) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  have hcb_ub :
      Nat.centralBinom (4 * M) ≤
        2 ^ (2 * M) * (8 * M) ^ (Nat.sqrt (8 * M) + (primesInInterval M (8 * M)).card) := by
    rw [hprod_eq, hsplit1, hsplit2]
    calc
      (∏ p ∈ S_hi, f p) * ((∏ p ∈ S_sq, f p) * (∏ p ∈ S_mid, f p))
          ≤ (8 * M) ^ (primesInInterval M (8 * M)).card *
              ((8 * M) ^ Nat.sqrt (8 * M) * 2 ^ (2 * M)) :=
            Nat.mul_le_mul hhi_le (Nat.mul_le_mul hsq_le hmid_le)
      _ = 2 ^ (2 * M) * ((8 * M) ^ Nat.sqrt (8 * M) * (8 * M) ^ (primesInInterval M (8 * M)).card) := by
            ring
      _ = 2 ^ (2 * M) * (8 * M) ^ (Nat.sqrt (8 * M) + (primesInInterval M (8 * M)).card) := by
            rw [← pow_add]
  have hcombined :
      2 ^ (2 * M) * 2 ^ (6 * M) ≤
        2 ^ (2 * M) *
          ((8 * M + 1) * (8 * M) ^ (Nat.sqrt (8 * M) + (primesInInterval M (8 * M)).card)) := by
    calc
      2 ^ (2 * M) * 2 ^ (6 * M) = 2 ^ (8 * M) := by rw [← pow_add]; ring_nf
      _ ≤ (8 * M + 1) * Nat.centralBinom (4 * M) := hcb_lb
      _ ≤ (8 * M + 1) *
            (2 ^ (2 * M) * (8 * M) ^ (Nat.sqrt (8 * M) + (primesInInterval M (8 * M)).card)) :=
          Nat.mul_le_mul_left _ hcb_ub
      _ = 2 ^ (2 * M) *
            ((8 * M + 1) * (8 * M) ^ (Nat.sqrt (8 * M) + (primesInInterval M (8 * M)).card)) := by
          ring
  exact Nat.le_of_mul_le_mul_left hcombined (pow_pos (by omega) _)

/-- Auxiliary quadratic-vs-exponential bound: `(4 * k) ^ 2 < 2 ^ k` for all `k >= 16`. -/
theorem four_mul_sq_lt_two_pow (k : ℕ) (hk : 16 ≤ k) : (4 * k) ^ 2 < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hstep : (4 * (k + 1)) ^ 2 ≤ 2 * (4 * k) ^ 2 := by nlinarith
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      omega

/-- Pure-`Nat` dominance inequality for the elementary `[M, 8M]` Chebyshev proof:
for every `N >= 1` and `M = max (2 ^ 16) (N ^ 2)`,
`(8 * M + 1) * (8 * M) ^ (Nat.sqrt (8 * M) + N) < 2 ^ (6 * M)`. -/
theorem chebyshev_rhs_lt_two_pow {N : ℕ} (_hN : 1 ≤ N) :
    let M := max (2 ^ 16) (N ^ 2)
    (8 * M + 1) * (8 * M) ^ (Nat.sqrt (8 * M) + N) < 2 ^ (6 * M) := by
  intro M
  have hM16 : 2 ^ 16 ≤ M := le_max_left _ _
  have hMN2 : N ^ 2 ≤ M := le_max_right _ _
  have hM1 : 1 ≤ M := le_trans (by decide) hM16
  set k := Nat.sqrt M with hk_def
  have hk256 : 256 ≤ k := by
    have : 256 ^ 2 ≤ M := by
      have h256 : 256 ^ 2 = 2 ^ 16 := by decide
      rwa [h256]
    exact Nat.le_sqrt.mpr (by simpa [sq] using this)
  have hk16 : 16 ≤ k := by omega
  have hk_sq_le : k ^ 2 ≤ M := by
    have := Nat.sqrt_le M
    simpa [sq] using this
  have hM_lt : M < (k + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt M
    simpa [sq] using this
  have hsqrt8M : Nat.sqrt (8 * M) ≤ 3 * k := by
    have hlt : 8 * M < (3 * k) ^ 2 := by nlinarith
    exact (Nat.sqrt_lt'.mpr (by simpa [sq] using hlt)).le
  have hN_le_k : N ≤ k := Nat.le_sqrt.mpr (by simpa [sq] using hMN2)
  have hexp_le : Nat.sqrt (8 * M) + N + 2 ≤ 5 * k := by omega
  have h8M_le : 8 * M ≤ (4 * k) ^ 2 := by nlinarith
  have h8M1_le : 8 * M + 1 ≤ (8 * M) ^ 2 := by nlinarith
  have hbase_lt : (4 * k) ^ 2 < 2 ^ k := four_mul_sq_lt_two_pow k hk16
  have hpow5_lt : ((4 * k) ^ 2) ^ 5 < (2 ^ k) ^ 5 :=
    Nat.pow_lt_pow_left hbase_lt (by omega)
  have hpow5k_lt : (((4 * k) ^ 2) ^ 5) ^ k < ((2 ^ k) ^ 5) ^ k :=
    Nat.pow_lt_pow_left hpow5_lt (by omega)
  calc
    (8 * M + 1) * (8 * M) ^ (Nat.sqrt (8 * M) + N)
        ≤ (8 * M) ^ 2 * (8 * M) ^ (Nat.sqrt (8 * M) + N) := Nat.mul_le_mul_right _ h8M1_le
    _ = (8 * M) ^ (Nat.sqrt (8 * M) + N + 2) := by rw [← pow_add]; ring_nf
    _ ≤ (8 * M) ^ (5 * k) := Nat.pow_le_pow_right (by omega) hexp_le
    _ ≤ ((4 * k) ^ 2) ^ (5 * k) := Nat.pow_le_pow_left h8M_le (5 * k)
    _ = (((4 * k) ^ 2) ^ 5) ^ k := by rw [pow_mul]
    _ < ((2 ^ k) ^ 5) ^ k := hpow5k_lt
    _ = 2 ^ (5 * k ^ 2) := by rw [← pow_mul, ← pow_mul]; ring_nf
    _ ≤ 2 ^ (6 * k ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
    _ ≤ 2 ^ (6 * M) := Nat.pow_le_pow_right (by omega) (by omega)

/-- **Elementary `[M, 8M]` Chebyshev Prime Supply (`0`-PNT replacement for `ICALP Lemma 10`):**
For every `N >= 1`, letting `M = max (2 ^ 16) (N ^ 2)`, the interval `[M, 8 * M]` contains
strictly more than `N` primes. -/
theorem chebyshev_primes_in_interval_gt {N : ℕ} (hN : 1 ≤ N) :
    let M := max (2 ^ 16) (N ^ 2)
    N < (primesInInterval M (8 * M)).card := by
  intro M
  by_contra hle
  push Not at hle
  have hM1 : 1 ≤ M := le_trans (by decide) (le_max_left (2 ^ 16) (N ^ 2))
  have h1 := centralBinom_chebyshev_bound hM1
  have h2 :
      (8 * M + 1) * (8 * M) ^ (Nat.sqrt (8 * M) + (primesInInterval M (8 * M)).card) ≤
        (8 * M + 1) * (8 * M) ^ (Nat.sqrt (8 * M) + N) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_left hle _))
  have h3 := chebyshev_rhs_lt_two_pow hN
  exact not_lt_of_ge (le_trans h1 h2) h3

/-- Extracts an injective family `P : Fin N -> Nat` of `N` distinct primes in `[M, 8 * M]`
where `M = max (2 ^ 16) (N ^ 2)` (`1 <= N`). -/
theorem exists_chebyshev_primes {N : ℕ} (hN : 1 ≤ N) :
    let M := max (2 ^ 16) (N ^ 2)
    ∃ P : Fin N → ℕ,
      Function.Injective P ∧ ∀ i : Fin N, (P i).Prime ∧ M ≤ P i ∧ P i ≤ 8 * M := by
  intro M
  have hgt : N < (primesInInterval M (8 * M)).card := chebyshev_primes_in_interval_gt hN
  have hle : N ≤ (primesInInterval M (8 * M)).card := le_of_lt hgt
  let e := (primesInInterval M (8 * M)).equivFin
  refine ⟨fun i => (e.symm ⟨i.val, lt_of_lt_of_le i.isLt hle⟩).1, ?_, ?_⟩
  · intro i j hij
    have hsub :
        e.symm ⟨i.val, lt_of_lt_of_le i.isLt hle⟩ = e.symm ⟨j.val, lt_of_lt_of_le j.isLt hle⟩ :=
      Subtype.ext hij
    have hfin : (⟨i.val, lt_of_lt_of_le i.isLt hle⟩ : Fin (primesInInterval M (8 * M)).card) =
        ⟨j.val, lt_of_lt_of_le j.isLt hle⟩ := e.symm.injective hsub
    exact Fin.ext (congrArg (fun x : Fin (primesInInterval M (8 * M)).card => x.val) hfin)
  · intro i
    have hmem := (e.symm ⟨i.val, lt_of_lt_of_le i.isLt hle⟩).2
    simp only [primesInInterval, Finset.mem_filter, Finset.mem_Icc] at hmem
    exact ⟨hmem.2, hmem.1.1, hmem.1.2⟩

end PNP.Raskin18TournamentAndChebyshevCore
