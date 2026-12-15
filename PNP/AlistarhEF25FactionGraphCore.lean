/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Faction Graphs and Pure-`ℕ` Independent Set Lower Bound (Alistarh–Ellen–Fedorov, DISC 2025)

Formalizes Section 3 (`Definition 4`, `Theorem 5`, and `Theorem 3`) of:
- Dan Alistarh, Faith Ellen, and Alexander Fedorov,
  *An Almost-Logarithmic Lower Bound for Leader Election with Bounded Value Contention*,
  39th International Symposium on Distributed Computing (*DISC 2025*), LIPIcs Vol. 356,
  pp. 3:1–3:16, `https://doi.org/10.4230/LIPIcs.DISC.2025.3`.

## Pure-`ℕ` Proof Architecture (`0`-`ℝ`, `0`-`ℚ`, `0`-`MeasureTheory`)

Rather than formalizing the continuous probabilistic-method argument (`p = 1 / (1 + |E⋆|/|V|)`,
Jensen's inequality on `(1 - p)^x`, and `exp(-1) ≤ (α / (1 + α))^α`), this module carries out
a self-contained integer-weighted double-counting and AM–GM Turán argument entirely in `ℕ`:

1. **Elementary `ℕ` Inequalities (`Section 1`):**
   - `succ_pow_lt_three_mul_pow`: `(m + 1) ^ m < 3 * m ^ m` for every `m : ℕ`.
   - `add_pow_le_three_pow_mul_pow`: `(a + b) ^ a ≤ 3 ^ b * a ^ a` for all `a b : ℕ` (with exact
     equality at `b = 0`).
   - `finset_am_gm_nat`: `(s.card) ^ (s.card) * (∏ x ∈ s, f x) ≤ (∑ x ∈ s, f x) ^ (s.card)` for
     every `s : Finset ι` and `f : ι → ℕ`, proved cleanly via binomial term domination.
2. **Faction Graphs (`Section 2`, `Definition 4`):**
   - `FactionGraph V F` models `G⋆ = (V, F, E⋆)` via a vertex-to-faction map `factionOf : V → F`
     and super-edges `superEdges : Finset (V × F)` satisfying `e.2 ≠ factionOf e.1`, inducing an
     undirected simple graph `G*.adj` with decidable independence predicate `G*.IsIndepSet`.
   - `sampleIndep F'` selects every vertex whose faction lies in `F'` and whose outgoing
     super-neighborhood avoids `F'`, proving `sampleIndep_isIndepSet` and the exact integer-weight
     counting formula over `(Finset.univ : Finset F).powerset`.
3. **Pure-`ℕ` Theorem 5 and Turán's Theorem 3 (`Section 3`):**
   - `turan_faction_graph_indep_set`: every faction graph `G⋆ = (V, F, E⋆)` represents a graph
     having an independent set `I` with `(|V|) ^ 2 ≤ 3 * (|V| + |E⋆|) * I.card` (and hence also
     `(|V|) ^ 2 ≤ 4 * (|V| + |E⋆|) * I.card`).
   - `turan_graph_indep_set`: pure-`ℕ` proof of exact Turán's Theorem (`Theorem 3`), showing every
     simple finite graph `G = (V, E)` has an independent set `I` with
     `(|V|) ^ 2 ≤ (|V| + 2 * E.card) * I.card` by minimum-degree neighborhood removal.
-/

set_option autoImplicit false

namespace PNP.AlistarhEF25FactionGraphCore

open scoped BigOperators

/-! ## Section 1: Pure-`ℕ` Exponential and AM–GM Inequalities -/

/-- For every `j ≥ 1`, `2 ^ (j - 1) ≤ j!`. -/
theorem factorial_ge_two_pow_pred {j : ℕ} (hj : 1 ≤ j) : 2 ^ (j - 1) ≤ Nat.factorial j := by
  induction j with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero => decide
      | succ m =>
          have ihm : 2 ^ m ≤ Nat.factorial (m + 1) := ih (by omega)
          have h2 : 2 ≤ m + 2 := by omega
          calc
            2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
            _ ≤ (m + 2) * Nat.factorial (m + 1) := Nat.mul_le_mul h2 ihm
            _ = Nat.factorial (m + 2) := (Nat.factorial_succ (m + 1)).symm

/-- For `1 ≤ j ≤ m`, `2 ^ (j - 1) * Nat.choose m j ≤ m ^ j`. -/
theorem choose_mul_two_pow_pred_le {m j : ℕ} (hj : 1 ≤ j) :
    2 ^ (j - 1) * Nat.choose m j ≤ m ^ j := by
  calc
    2 ^ (j - 1) * Nat.choose m j
      ≤ Nat.factorial j * Nat.choose m j :=
        Nat.mul_le_mul_right (Nat.choose m j) (factorial_ge_two_pow_pred hj)
    _ = Nat.descFactorial m j := (Nat.descFactorial_eq_factorial_mul_choose m j).symm
    _ ≤ m ^ j := Nat.descFactorial_le_pow m j

/-- Closed-form geometric sum in `ℕ`: `∑ j ∈ Finset.Ico 1 (m + 1), 2 ^ (m - j) + 1 = 2 ^ m`. -/
theorem sum_ico_two_pow_sub_add_one (m : ℕ) :
    (∑ j ∈ Finset.Ico 1 (m + 1), 2 ^ (m - j)) + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_Ico_succ_top (by omega)]
      simp only [Nat.sub_self, pow_zero]
      have hshift :
          ∑ j ∈ Finset.Ico 1 (m + 1), 2 ^ (m + 1 - j) =
            ∑ j ∈ Finset.Ico 1 (m + 1), 2 * 2 ^ (m - j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        have hsub : m + 1 - j = (m - j) + 1 := by omega
        rw [hsub, pow_succ']
      rw [hshift, ← Finset.mul_sum]
      have htwo : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
      omega

/-- Core base-3 bound in pure `ℕ`: `(m + 1) ^ m < 3 * m ^ m` for every `m : ℕ`. -/
theorem succ_pow_lt_three_mul_pow (m : ℕ) : (m + 1) ^ m < 3 * m ^ m := by
  cases m with
  | zero => decide
  | succ k =>
      let m := k + 1
      have hm_pos : 1 ≤ m := by omega
      have hpow_pos : 0 < m ^ m := Nat.pow_pos hm_pos
      have h2_pos : 0 < 2 ^ (m - 1) := Nat.pow_pos (by omega)
      have hexp :
          (m + 1) ^ m = m ^ m + ∑ j ∈ Finset.Ico 1 (m + 1), m.choose j * m ^ (m - j) := by
        conv_lhs => rw [add_comm m 1, add_pow 1 m m]
        have hsplit : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
          ext j
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          omega
        rw [hsplit, Finset.sum_insert (by simp)]
        simp only [Nat.choose_zero_right, pow_zero, one_pow, one_mul, Nat.sub_zero,
          Nat.cast_id, mul_one]
        apply congrArg (m ^ m + ·)
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      have hmul :
          2 ^ (m - 1) * (m + 1) ^ m =
            2 ^ (m - 1) * m ^ m +
              ∑ j ∈ Finset.Ico 1 (m + 1), 2 ^ (m - 1) * (m.choose j * m ^ (m - j)) := by
        rw [hexp, Nat.mul_add, Finset.mul_sum]
      have hsum_le :
          ∑ j ∈ Finset.Ico 1 (m + 1), 2 ^ (m - 1) * (m.choose j * m ^ (m - j)) ≤
            (∑ j ∈ Finset.Ico 1 (m + 1), 2 ^ (m - j)) * m ^ m := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        have hex : m - 1 = (m - j) + (j - 1) := by omega
        have hjm : j + (m - j) = m := by omega
        calc
          2 ^ (m - 1) * (m.choose j * m ^ (m - j))
            = 2 ^ (m - j) * ((2 ^ (j - 1) * m.choose j) * m ^ (m - j)) := by
                rw [hex, pow_add]; ring
          _ ≤ 2 ^ (m - j) * (m ^ j * m ^ (m - j)) := by
                refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_)
                exact choose_mul_two_pow_pred_le hj.1
          _ = 2 ^ (m - j) * m ^ m := by
                rw [← pow_add, hjm]
      have hgeom : (∑ j ∈ Finset.Ico 1 (m + 1), 2 ^ (m - j)) + 1 = 2 ^ m :=
        sum_ico_two_pow_sub_add_one m
      have hstrict :
          (∑ j ∈ Finset.Ico 1 (m + 1), 2 ^ (m - j)) * m ^ m + m ^ m = 2 ^ m * m ^ m := by
        calc
          (∑ j ∈ Finset.Ico 1 (m + 1), 2 ^ (m - j)) * m ^ m + m ^ m
            = ((∑ j ∈ Finset.Ico 1 (m + 1), 2 ^ (m - j)) + 1) * m ^ m := by ring
          _ = 2 ^ m * m ^ m := by rw [hgeom]
      have hbound : 2 ^ (m - 1) * (m + 1) ^ m < 2 ^ (m - 1) * (3 * m ^ m) := by
        have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
          have h1 : m = (m - 1) + 1 := by omega
          conv_lhs => rw [h1, pow_succ']
        have hle1 :
            2 ^ (m - 1) * (m + 1) ^ m + m ^ m ≤
              2 ^ (m - 1) * m ^ m + 2 ^ m * m ^ m := by
          linarith
        have hlt1 : 2 ^ (m - 1) * (m + 1) ^ m < 2 ^ (m - 1) * m ^ m + 2 ^ m * m ^ m := by
          linarith
        have h3 : 2 ^ (m - 1) * m ^ m + 2 ^ m * m ^ m = 2 ^ (m - 1) * (3 * m ^ m) := by
          rw [h2m]; ring
        linarith
      exact Nat.lt_of_mul_lt_mul_left hbound

/-- Non-strict version of `succ_pow_lt_three_mul_pow`: `(m + 1) ^ m ≤ 3 * m ^ m`. -/
theorem succ_pow_le_three_mul_pow (m : ℕ) : (m + 1) ^ m ≤ 3 * m ^ m :=
  Nat.le_of_lt (succ_pow_lt_three_mul_pow m)

/-- Pure-`ℕ` key exponential bound `(a + b) ^ a ≤ 3 ^ b * a ^ a` (equality at `b = 0`). -/
theorem add_pow_le_three_pow_mul_pow (a b : ℕ) : (a + b) ^ a ≤ 3 ^ b * a ^ a := by
  induction b with
  | zero => simp
  | succ b ih =>
      have hstep : (a + b + 1) ^ a ≤ 3 * (a + b) ^ a := by
        by_cases h0 : a + b = 0
        · have ha : a = 0 := by omega
          subst ha
          simp
        · have hm_pos : 0 < (a + b) ^ b := Nat.pow_pos (Nat.pos_of_ne_zero h0)
          have hmul : (a + b + 1) ^ a * (a + b) ^ b ≤ (3 * (a + b) ^ a) * (a + b) ^ b := by
            calc
              (a + b + 1) ^ a * (a + b) ^ b
                ≤ (a + b + 1) ^ a * (a + b + 1) ^ b :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) b)
              _ = (a + b + 1) ^ (a + b) := (pow_add (a + b + 1) a b).symm
              _ ≤ 3 * (a + b) ^ (a + b) := succ_pow_le_three_mul_pow (a + b)
              _ = (3 * (a + b) ^ a) * (a + b) ^ b := by
                  rw [pow_add]; ring
          exact Nat.le_of_mul_le_mul_right hmul hm_pos
      calc
        (a + (b + 1)) ^ a = (a + b + 1) ^ a := by ring_nf
        _ ≤ 3 * (a + b) ^ a := hstep
        _ ≤ 3 * (3 ^ b * a ^ a) := Nat.mul_le_mul_left 3 ih
        _ = 3 ^ (b + 1) * a ^ a := by rw [pow_succ']; ring

/-- Auxiliary binomial power inequality: for `1 ≤ k ≤ n`,
`(n + 1 - k) * (n + 1) ^ (k - 1) ≤ n ^ k`. -/
private theorem nat_pow_coeff_ineq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (n + 1 - k) * (n + 1) ^ (k - 1) ≤ n ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero => simp
      | succ m =>
          have ihm : (n + 1 - (m + 1)) * (n + 1) ^ m ≤ n ^ (m + 1) :=
            ih (by omega) (by omega)
          have hlin : (n + 1 - (m + 2)) * (n + 1) ≤ n * (n + 1 - (m + 1)) := by
            have h1 : n + 1 - (m + 2) = n - (m + 1) := by omega
            have h2 : n + 1 - (m + 1) = n - m := by omega
            rw [h1, h2]
            zify [show m + 1 ≤ n by omega, show m ≤ n by omega]
            nlinarith
          calc
            (n + 1 - (m + 2)) * (n + 1) ^ (m + 1)
              = ((n + 1 - (m + 2)) * (n + 1)) * (n + 1) ^ m := by
                  rw [pow_succ']; ring
            _ ≤ (n * (n + 1 - (m + 1))) * (n + 1) ^ m :=
                  Nat.mul_le_mul_right _ hlin
            _ = n * ((n + 1 - (m + 1)) * (n + 1) ^ m) := by ring
            _ ≤ n * n ^ (m + 1) := Nat.mul_le_mul_left n ihm
            _ = n ^ (m + 2) := (pow_succ' n (m + 1)).symm

/-- Binomial ratio domination in `ℕ`: for `k ≤ n`,
`n.choose k * (n + 1) ^ k ≤ (n + 1).choose k * n ^ k`. -/
theorem choose_mul_pow_le {n k : ℕ} (hkn : k ≤ n) :
    Nat.choose n k * (n + 1) ^ k ≤ Nat.choose (n + 1) k * n ^ k := by
  cases k with
  | zero => simp
  | succ m =>
      have hk1 : 1 ≤ m + 1 := by omega
      have hineq := nat_pow_coeff_ineq hk1 hkn
      have hch : (n + 1 - (m + 1)) * Nat.choose (n + 1) (m + 1) =
          (n + 1) * Nat.choose n (m + 1) := by
        have hA : Nat.choose (n + 1) (m + 1) * (m + 1) = Nat.choose n m * (n + 1) := by
          have h := Nat.add_one_mul_choose_eq n m
          linarith
        have hB : Nat.choose n (m + 1) * (m + 1) = Nat.choose n m * (n - m) := by
          simpa [Nat.mul_comm] using Nat.choose_succ_right_eq n m
        have hsub : n + 1 - (m + 1) = n - m := by omega
        have hmul :
            (n + 1 - (m + 1)) * Nat.choose (n + 1) (m + 1) * (m + 1) =
              (n + 1) * Nat.choose n (m + 1) * (m + 1) := by
          rw [hsub]
          calc
            (n - m) * Nat.choose (n + 1) (m + 1) * (m + 1)
              = (n - m) * (Nat.choose (n + 1) (m + 1) * (m + 1)) := by ring
            _ = (n - m) * (Nat.choose n m * (n + 1)) := by rw [hA]
            _ = (n + 1) * (Nat.choose n m * (n - m)) := by ring
            _ = (n + 1) * (Nat.choose n (m + 1) * (m + 1)) := by rw [hB]
            _ = (n + 1) * Nat.choose n (m + 1) * (m + 1) := by ring
        exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
      calc
        Nat.choose n (m + 1) * (n + 1) ^ (m + 1)
          = ((n + 1) * Nat.choose n (m + 1)) * (n + 1) ^ m := by
              rw [pow_succ']; ring
        _ = (n + 1 - (m + 1)) * Nat.choose (n + 1) (m + 1) * (n + 1) ^ m := by
              rw [hch]
        _ = Nat.choose (n + 1) (m + 1) * ((n + 1 - (m + 1)) * (n + 1) ^ m) := by ring
        _ ≤ Nat.choose (n + 1) (m + 1) * n ^ (m + 1) :=
              Nat.mul_le_mul_left _ hineq

/-- Two-term weighted AM–GM inequality in pure `ℕ`:
`(n + 1) ^ (n + 1) * a * b ^ n ≤ (a + n * b) ^ (n + 1)`. -/
theorem weighted_am_gm_two_nat (a b n : ℕ) :
    (n + 1) ^ (n + 1) * a * b ^ n ≤ (a + n * b) ^ (n + 1) := by
  by_cases hba : b ≤ a
  · set d := a - b
    have ha : a = b + d := by omega
    rw [ha]
    have hsum : b + d + n * b = (n + 1) * b + d := by ring
    have hge :
        ((n + 1) * b) ^ (n + 1) + (n + 1) * ((n + 1) * b) ^ n * d ≤
          ∑ k ∈ Finset.range (n + 2), ((n + 1) * b) ^ k * d ^ (n + 1 - k) *
            Nat.choose (n + 1) k := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self]
      have hsub1 : n + 1 - n = 1 := by omega
      have hch1 : Nat.choose (n + 1) n = n + 1 := by
        rw [← Nat.choose_symm (by omega : n ≤ n + 1), hsub1, Nat.choose_one_right]
      rw [hsub1, pow_one, hch1]
      have hterm_nonneg :
          0 ≤ ∑ x ∈ Finset.range n, ((n + 1) * b) ^ x * d ^ (n + 1 - x) *
            Nat.choose (n + 1) x := Nat.zero_le _
      have hcomm :
          ((n + 1) * b) ^ n * d * (n + 1) = (n + 1) * ((n + 1) * b) ^ n * d := by ring
      omega
    rw [hsum]
    calc
      (n + 1) ^ (n + 1) * (b + d) * b ^ n
        = ((n + 1) * b) ^ (n + 1) + (n + 1) * ((n + 1) * b) ^ n * d := by
            have hp1 : ((n + 1) * b) ^ (n + 1) = (n + 1) * b * ((n + 1) * b) ^ n :=
              pow_succ' ((n + 1) * b) n
            have hp2 : ((n + 1) * b) ^ n = (n + 1) ^ n * b ^ n := mul_pow (n + 1) b n
            rw [hp1, hp2, pow_succ' (n + 1) n]
            ring
      _ ≤ ∑ k ∈ Finset.range (n + 2), ((n + 1) * b) ^ k * d ^ (n + 1 - k) *
            Nat.choose (n + 1) k := hge
      _ = ((n + 1) * b + d) ^ (n + 1) := (add_pow ((n + 1) * b) d (n + 1)).symm
  · have hab : a < b := Nat.lt_of_not_ge hba
    set d := b - a
    have hb : b = a + d := by omega
    set M := (n + 1) * a
    have hleft :
        (n + 1) ^ (n + 1) * a * b ^ n = M * (M + (n + 1) * d) ^ n := by
      have hnb : (n + 1) * b = M + (n + 1) * d := by rw [hb]; ring
      calc
        (n + 1) ^ (n + 1) * a * b ^ n
          = ((n + 1) * a) * ((n + 1) * b) ^ n := by rw [pow_succ', mul_pow]; ring
        _ = M * (M + (n + 1) * d) ^ n := by rw [hnb]
    have hright : a + n * b = M + n * d := by rw [hb]; ring
    rw [hleft, hright]
    rw [add_pow M ((n + 1) * d) n, add_pow M (n * d) (n + 1), Finset.mul_sum]
    have hsub :
        ∑ k ∈ Finset.range (n + 1),
            M * (M ^ k * ((n + 1) * d) ^ (n - k) * Nat.choose n k) ≤
          ∑ k ∈ Finset.range (n + 1),
            M ^ (k + 1) * (n * d) ^ (n + 1 - (k + 1)) * Nat.choose (n + 1) (k + 1) := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hkn : k ≤ n := by omega
      have hnk_le : n - k ≤ n := Nat.sub_le n k
      have hch := choose_mul_pow_le hnk_le
      have hsym1 : Nat.choose n k = Nat.choose n (n - k) := (Nat.choose_symm hkn).symm
      have hsym2 :
          Nat.choose (n + 1) (k + 1) = Nat.choose (n + 1) (n - k) := by
        have h1 : k + 1 ≤ n + 1 := by omega
        have h2 : n + 1 - (k + 1) = n - k := by omega
        rw [← h2]
        exact (Nat.choose_symm h1).symm
      have heqsub : n + 1 - (k + 1) = n - k := by omega
      rw [heqsub, hsym2]
      have hmpow : ((n + 1) * d) ^ (n - k) = (n + 1) ^ (n - k) * d ^ (n - k) :=
        mul_pow (n + 1) d (n - k)
      calc
        M * (M ^ k * ((n + 1) * d) ^ (n - k) * Nat.choose n k)
          = M ^ (k + 1) * d ^ (n - k) * (Nat.choose n (n - k) * (n + 1) ^ (n - k)) := by
              rw [← hsym1, pow_succ' M k, hmpow]; ring
        _ ≤ M ^ (k + 1) * d ^ (n - k) * (Nat.choose (n + 1) (n - k) * n ^ (n - k)) :=
              Nat.mul_le_mul_left _ hch
        _ = M ^ (k + 1) * (n * d) ^ (n - k) * Nat.choose (n + 1) (n - k) := by
              rw [mul_pow]; ring
    have hshift :
        ∑ k ∈ Finset.range (n + 1),
            M ^ (k + 1) * (n * d) ^ (n + 1 - (k + 1)) * Nat.choose (n + 1) (k + 1) ≤
          ∑ k ∈ Finset.range (n + 2),
            M ^ k * (n * d) ^ (n + 1 - k) * Nat.choose (n + 1) k := by
      have hsplit := Finset.sum_range_succ'
        (fun k => M ^ k * (n * d) ^ (n + 1 - k) * Nat.choose (n + 1) k) (n + 1)
      rw [hsplit]
      exact Nat.le_add_right _ _
    exact le_trans hsub hshift

/-- Pure-`ℕ` AM–GM inequality over any `Finset`:
`s.card ^ s.card * ∏ x ∈ s, f x ≤ (∑ x ∈ s, f x) ^ s.card`. -/
theorem finset_am_gm_nat {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) :
    s.card ^ s.card * (∏ x ∈ s, f x) ≤ (∑ x ∈ s, f x) ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.card_insert_of_notMem hx, Finset.prod_insert hx, Finset.sum_insert hx]
      set n := s.card
      set S := ∑ y ∈ s, f y
      set P := ∏ y ∈ s, f y
      cases hn : s.card with
      | zero =>
          have hs0 : s = ∅ := Finset.card_eq_zero.mp hn
          subst hs0
          simp [n, S, P]
      | succ m =>
          have hih' : (m + 1) ^ (m + 1) * P ≤ S ^ (m + 1) := by
            simpa [n, hn] using ih
          have hnp1 : n + 1 = m + 2 := by omega
          rw [hnp1]
          have hn_pos : 0 < m + 1 := by omega
          have hpow_pos : 0 < (m + 1) ^ (m + 1) := Nat.pow_pos hn_pos
          have htwo := weighted_am_gm_two_nat ((m + 1) * f x) S (m + 1)
          have hleft_eq :
              (m + 2) ^ (m + 2) * ((m + 1) * f x) * S ^ (m + 1) =
                (m + 1) * ((m + 2) ^ (m + 2) * f x * S ^ (m + 1)) := by ring
          have hright_eq :
              ((m + 1) * f x + (m + 1) * S) ^ (m + 2) =
                (m + 1) ^ (m + 2) * (f x + S) ^ (m + 2) := by
            have hfac : (m + 1) * f x + (m + 1) * S = (m + 1) * (f x + S) := by ring
            rw [hfac, mul_pow]
          have hcomb :
              (m + 1) ^ (m + 2) * ((m + 2) ^ (m + 2) * (f x * P)) ≤
                (m + 1) ^ (m + 2) * (f x + S) ^ (m + 2) := by
            calc
              (m + 1) ^ (m + 2) * ((m + 2) ^ (m + 2) * (f x * P))
                = (m + 1) * ((m + 2) ^ (m + 2) * f x * ((m + 1) ^ (m + 1) * P)) := by
                    rw [pow_succ' (m + 1) (m + 1)]; ring
              _ ≤ (m + 1) * ((m + 2) ^ (m + 2) * f x * S ^ (m + 1)) :=
                    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hih')
              _ = (m + 2) ^ (m + 2) * ((m + 1) * f x) * S ^ (m + 1) := hleft_eq.symm
              _ ≤ ((m + 1) * f x + (m + 1) * S) ^ (m + 2) := htwo
              _ = (m + 1) ^ (m + 2) * (f x + S) ^ (m + 2) := hright_eq
          have hpow_pos2 : 0 < (m + 1) ^ (m + 2) := Nat.pow_pos hn_pos
          exact Nat.le_of_mul_le_mul_left hcomb hpow_pos2

/-- Binomial powerset identity on any finite set `s`:
`∑ K ∈ s.powerset, x ^ K.card * y ^ (s.card - K.card) = (x + y) ^ s.card`. -/
theorem sum_powerset_mul_pow {α : Type*} [DecidableEq α] (s : Finset α) (x y : ℕ) :
    ∑ K ∈ s.powerset, x ^ K.card * y ^ (s.card - K.card) = (x + y) ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.powerset_insert, Finset.card_insert_of_notMem ha]
      have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
        rw [Finset.disjoint_left]
        intro K hK1 hK2
        rw [Finset.mem_powerset] at hK1
        rw [Finset.mem_image] at hK2
        obtain ⟨K₀, _, rfl⟩ := hK2
        exact ha (hK1 (Finset.mem_insert_self a K₀))
      rw [Finset.sum_union hdisj]
      have hinj :
          ∀ K₁ ∈ s.powerset, ∀ K₂ ∈ s.powerset, insert a K₁ = insert a K₂ → K₁ = K₂ := by
        intro K₁ hK₁ K₂ hK₂ heq
        rw [Finset.mem_powerset] at hK₁ hK₂
        have ha1 : a ∉ K₁ := fun h => ha (hK₁ h)
        have ha2 : a ∉ K₂ := fun h => ha (hK₂ h)
        ext z
        by_cases hza : z = a
        · subst hza; simp [ha1, ha2]
        · have hz := congrArg (z ∈ ·) heq
          simpa [Finset.mem_insert, hza] using hz
      have h1 :
          ∑ K ∈ s.powerset, x ^ K.card * y ^ (s.card + 1 - K.card) =
            y * ∑ K ∈ s.powerset, x ^ K.card * y ^ (s.card - K.card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun K hK => ?_
        rw [Finset.mem_powerset] at hK
        have hcard : K.card ≤ s.card := Finset.card_le_card hK
        have hsub : s.card + 1 - K.card = (s.card - K.card) + 1 := by omega
        rw [hsub, pow_succ']
        ring
      have h2 :
          ∑ K ∈ s.powerset.image (insert a), x ^ K.card * y ^ (s.card + 1 - K.card) =
            x * ∑ K ∈ s.powerset, x ^ K.card * y ^ (s.card - K.card) := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun K hK => ?_
        rw [Finset.mem_powerset] at hK
        have haK : a ∉ K := fun h => ha (hK h)
        rw [Finset.card_insert_of_notMem haK]
        have hsub : s.card + 1 - (K.card + 1) = s.card - K.card := by omega
        rw [hsub, pow_succ']
        ring
      rw [h1, h2, ih, pow_succ']
      ring

/-! ## Section 2: Faction Graphs (`Definition 4`) and Independent Set Sampling -/

/-- A faction graph `G⋆ = (V, F, E⋆)` (`Definition 4`): `factionOf` partitions `V` into
factions indexed by `F`, and every super-edge `(v, A) ∈ superEdges` satisfies `v ∉ A`
(`A ≠ factionOf v`). -/
structure FactionGraph (V F : Type*) [Fintype V] [Fintype F]
    [DecidableEq V] [DecidableEq F] where
  -- Partition assignment mapping each vertex `v : V` to its containing faction `F(v)`.
  factionOf : V → F
  -- Directed super-edges `(v, A) ∈ E⋆ ⊆ V × F`.
  superEdges : Finset (V × F)
  -- No vertex has a super-edge to the faction containing it (`v ∉ A`).
  no_self_faction : ∀ e ∈ superEdges, e.2 ≠ factionOf e.1

namespace FactionGraph

variable {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]

/-- The symmetric adjacency relation of the undirected graph `G = (V, E)` represented by `G⋆`:
`u` and `v` are adjacent iff some super-edge connects one to the faction of the other. -/
def adj (G : FactionGraph V F) (u v : V) : Prop :=
  ((u, G.factionOf v) ∈ G.superEdges) ∨ ((v, G.factionOf u) ∈ G.superEdges)

/-- Decidability of `G.adj`. -/
instance instDecidableRelAdj (G : FactionGraph V F) : DecidableRel G.adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- The represented graph `G` has no self-loops (`adj u u` is impossible). -/
theorem adj_irrefl (G : FactionGraph V F) (u : V) : ¬ G.adj u u := by
  intro h
  rcases h with hu | hu
  · exact G.no_self_faction (u, G.factionOf u) hu rfl
  · exact G.no_self_faction (u, G.factionOf u) hu rfl

/-- Symmetry of `G.adj`. -/
theorem adj_symm (G : FactionGraph V F) {u v : V} (h : G.adj u v) : G.adj v u :=
  h.symm

/-- Predicate stating that `I : Finset V` is an independent set of the represented graph `G`. -/
def IsIndepSet (G : FactionGraph V F) (I : Finset V) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, ¬ G.adj u v

/-- Decidability of `G.IsIndepSet`. -/
instance instDecidablePredIsIndepSet (G : FactionGraph V F) : DecidablePred G.IsIndepSet :=
  fun _ => inferInstanceAs (Decidable (∀ _ ∈ _, ∀ _ ∈ _, ¬ _))

/-- Every singleton `{v}` is an independent set in `G`. -/
theorem isIndepSet_singleton (G : FactionGraph V F) (v : V) : G.IsIndepSet {v} := by
  intro u hu w hw
  rw [Finset.mem_singleton] at hu hw
  rw [hu, hw]
  exact G.adj_irrefl v

/-- Outgoing super-neighborhood `OutNhd⋆(v) = { C ∈ F | (v, C) ∈ E⋆ }`. -/
def outNhd (G : FactionGraph V F) (v : V) : Finset F :=
  Finset.univ.filter (fun C => (v, C) ∈ G.superEdges)

/-- Membership in `G.outNhd v`. -/
theorem mem_outNhd (G : FactionGraph V F) {v : V} {C : F} :
    C ∈ G.outNhd v ↔ (v, C) ∈ G.superEdges := by
  simp [outNhd]

/-- `F(v) ∉ OutNhd⋆(v)` (`no_self_faction`). -/
theorem factionOf_notMem_outNhd (G : FactionGraph V F) (v : V) :
    G.factionOf v ∉ G.outNhd v := by
  rw [mem_outNhd]
  exact fun h => G.no_self_faction (v, G.factionOf v) h rfl

/-- For every vertex `v`, `(G.outNhd v).card + 1 ≤ Fintype.card F`. -/
theorem outNhd_card_add_one_le (G : FactionGraph V F) (v : V) :
    (G.outNhd v).card + 1 ≤ Fintype.card F := by
  have hsub : G.outNhd v ⊆ Finset.univ.erase (G.factionOf v) := by
    intro C hC
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ C⟩
    intro heq
    subst heq
    exact G.factionOf_notMem_outNhd v hC
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ (G.factionOf v)), Finset.card_univ] at hle
  have hpos : 0 < Fintype.card F := Fintype.card_pos_iff.mpr ⟨G.factionOf v⟩
  omega

/-- Double counting of super-edges: `∑ v : V, (G.outNhd v).card = G.superEdges.card`. -/
theorem sum_outNhd_card (G : FactionGraph V F) :
    (∑ v : V, (G.outNhd v).card) = G.superEdges.card := by
  let f : V → Finset (V × F) := fun v =>
    (G.outNhd v).map ⟨fun C => (v, C), fun a b h => (Prod.mk.injEq ..).mp h |>.2⟩
  have heq : G.superEdges = (Finset.univ : Finset V).biUnion f := by
    ext ⟨v, C⟩
    simp only [f, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map, mem_outNhd]
    constructor
    · intro h
      exact ⟨v, C, h, rfl⟩
    · rintro ⟨v', C', h', he⟩
      have h1 : v' = v := (Prod.mk.injEq ..).mp he |>.1
      have h2 : C' = C := (Prod.mk.injEq ..).mp he |>.2
      subst h1 h2
      exact h'
  rw [heq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun v _ => (Finset.card_map _).symm
  · intro u _ v _ huv
    rw [Function.onFun, Finset.disjoint_left]
    intro ⟨w, C⟩ h1 h2
    simp only [f, Finset.mem_map] at h1 h2
    obtain ⟨_, _, he1⟩ := h1
    obtain ⟨_, _, he2⟩ := h2
    have hwu : u = w := (Prod.mk.injEq ..).mp he1 |>.1
    have hwv : v = w := (Prod.mk.injEq ..).mp he2 |>.1
    exact huv (hwu.trans hwv.symm)

/-- Independent set `S(F')` induced by a subset of factions `F' : Finset F`:
every vertex whose faction is in `F'` and whose `OutNhd⋆` is disjoint from `F'`. -/
def sampleIndep (G : FactionGraph V F) (F' : Finset F) : Finset V :=
  Finset.univ.filter (fun v => G.factionOf v ∈ F' ∧ ∀ C ∈ G.outNhd v, C ∉ F')

/-- Every sampled set `G.sampleIndep F'` is an independent set in the represented graph `G`. -/
theorem sampleIndep_isIndepSet (G : FactionGraph V F) (F' : Finset F) :
    G.IsIndepSet (G.sampleIndep F') := by
  intro u hu v hv hadj
  simp only [sampleIndep, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  rcases hadj with huv | hvu
  · exact hu.2 (G.factionOf v) ((G.mem_outNhd).2 huv) hv.1
  · exact hv.2 (G.factionOf u) ((G.mem_outNhd).2 hvu) hu.1

/-- Integer-weight sum over all faction subsets `F'` containing `v ∈ G.sampleIndep F'`:
`∑ F' with v ∈ S(F'), x ^ |F'| * y ^ (|F| - |F'|) = x * y ^ d_v * (x + y) ^ (|F| - 1 - d_v)`. -/
theorem sum_powerset_mem_sampleIndep (G : FactionGraph V F) (v : V) (x y : ℕ) :
    (∑ F' ∈ (Finset.univ : Finset F).powerset with v ∈ G.sampleIndep F',
      x ^ F'.card * y ^ (Fintype.card F - F'.card)) =
      x * y ^ (G.outNhd v).card *
        (x + y) ^ (Fintype.card F - 1 - (G.outNhd v).card) := by
  let u := G.factionOf v
  let B := G.outNhd v
  let R := (Finset.univ.erase u) \ B
  have huB : u ∉ B := G.factionOf_notMem_outNhd v
  have hcardF : Fintype.card F = 1 + B.card + R.card := by
    have h1 : (Finset.univ.erase u).card + 1 = Fintype.card F := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
      have hpos : 0 < Fintype.card F := Fintype.card_pos_iff.mpr ⟨u⟩
      omega
    have hBsub : B ⊆ Finset.univ.erase u := by
      intro C hC
      rw [Finset.mem_erase]
      exact ⟨fun heq => huB (heq ▸ hC), Finset.mem_univ C⟩
    have h2 : R.card + B.card = (Finset.univ.erase u).card :=
      Finset.card_sdiff_add_card_eq_card hBsub
    omega
  have hR_eq : R.card = Fintype.card F - 1 - B.card := by omega
  have hbij :
      (∑ F' ∈ (Finset.univ : Finset F).powerset with v ∈ G.sampleIndep F',
        x ^ F'.card * y ^ (Fintype.card F - F'.card)) =
      ∑ K ∈ R.powerset,
        x ^ (insert u K).card * y ^ (Fintype.card F - (insert u K).card) := by
    refine Finset.sum_bij (fun F' _ => F'.erase u) ?_ ?_ ?_ ?_
    · intro F' hF'
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        sampleIndep, Finset.mem_univ] at hF'
      rw [Finset.mem_powerset]
      intro C hC
      rw [Finset.mem_erase] at hC
      rw [Finset.mem_sdiff, Finset.mem_erase]
      exact ⟨⟨hC.1, Finset.mem_univ C⟩, fun hCB => hF'.2 C hCB hC.2⟩
    · intro F₁ hF₁ F₂ hF₂ heq
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        sampleIndep, Finset.mem_univ] at hF₁ hF₂
      have h1 : insert u (F₁.erase u) = F₁ := Finset.insert_erase hF₁.1
      have h2 : insert u (F₂.erase u) = F₂ := Finset.insert_erase hF₂.1
      rw [← h1, ← h2, heq]
    · intro K hK
      rw [Finset.mem_powerset] at hK
      refine ⟨insert u K, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
          sampleIndep, Finset.mem_univ]
        refine ⟨Finset.mem_insert_self u K, fun C hCB hCK => ?_⟩
        rw [Finset.mem_insert] at hCK
        rcases hCK with rfl | hCK
        · exact huB hCB
        · exact (Finset.mem_sdiff.mp (hK hCK)).2 hCB
      · refine Finset.erase_insert fun huK => ?_
        have hmem := Finset.mem_sdiff.mp (hK huK)
        exact (Finset.mem_erase.mp hmem.1).1 rfl
    · intro F' hF'
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        sampleIndep, Finset.mem_univ] at hF'
      rw [Finset.insert_erase hF'.1]
  rw [hbij]
  have hrew :
      (∑ K ∈ R.powerset, x ^ (insert u K).card * y ^ (Fintype.card F - (insert u K).card)) =
        x * y ^ B.card * ∑ K ∈ R.powerset, x ^ K.card * y ^ (R.card - K.card) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun K hK => ?_
    rw [Finset.mem_powerset] at hK
    have huK : u ∉ K := fun hu => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hK hu)).1).1 rfl
    have hKc : K.card ≤ R.card := Finset.card_le_card hK
    rw [Finset.card_insert_of_notMem huK]
    have hsub : Fintype.card F - (K.card + 1) = B.card + (R.card - K.card) := by omega
    rw [hsub, pow_succ', pow_add]
    ring
  rw [hrew, sum_powerset_mul_pow R x y, hR_eq]

/-! ## Section 3: Pure-`ℕ` Theorem 5 and Turán's Theorem (`Theorem 3`) -/

/-- **Theorem 5 (Pure-`ℕ` Faction-Graph Independent Set Lower Bound):**
For every faction graph `G⋆ = (V, F, E⋆)`, the represented graph `G = (V, E)` contains an
independent set `I : Finset V` satisfying `(|V|) ^ 2 ≤ 3 * (|V| + |E⋆|) * I.card`
(improving the continuous `e` constant to `3` entirely within `ℕ`). -/
theorem turan_faction_graph_indep_set (G : FactionGraph V F) :
    ∃ I : Finset V, G.IsIndepSet I ∧
      (Fintype.card V) ^ 2 ≤ 3 * (Fintype.card V + G.superEdges.card) * I.card := by
  set N := Fintype.card V
  set M := G.superEdges.card
  by_cases hN : N = 0
  · refine ⟨∅, fun u hu _ _ => False.elim (Finset.notMem_empty u hu), ?_⟩
    simp [hN]
  by_cases hM : M = 0
  · have hE : G.superEdges = ∅ := Finset.card_eq_zero.mp hM
    refine ⟨Finset.univ, ?_, ?_⟩
    · intro u _ v _ hadj
      rcases hadj with h | h <;> simp [hE] at h
    · rw [Finset.card_univ]
      change N ^ 2 ≤ 3 * (N + M) * N
      nlinarith
  have hN_pos : 1 ≤ N := Nat.pos_of_ne_zero hN
  have hM_pos : 1 ≤ M := Nat.pos_of_ne_zero hM
  have hNM_pos : 1 ≤ N + M := by omega
  let W : Finset F → ℕ := fun F' => N ^ F'.card * M ^ (Fintype.card F - F'.card)
  have hP_ne : ((Finset.univ : Finset F).powerset).Nonempty :=
    ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  obtain ⟨Fbest, _, hbest⟩ :=
    Finset.exists_max_image ((Finset.univ : Finset F).powerset)
      (fun F' => (G.sampleIndep F').card) hP_ne
  refine ⟨G.sampleIndep Fbest, G.sampleIndep_isIndepSet Fbest, ?_⟩
  set alpha := (G.sampleIndep Fbest).card
  have hW_sum :
      (∑ F' ∈ (Finset.univ : Finset F).powerset, W F') = (N + M) ^ Fintype.card F :=
    sum_powerset_mul_pow (Finset.univ : Finset F) N M
  have hupper :
      (∑ F' ∈ (Finset.univ : Finset F).powerset, (G.sampleIndep F').card * W F') ≤
        alpha * (N + M) ^ Fintype.card F := by
    rw [← hW_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun F' hF' => ?_
    exact Nat.mul_le_mul_right (W F') (hbest F' hF')
  let c : V → ℕ := fun v =>
    M ^ (G.outNhd v).card * (N + M) ^ (Fintype.card F - 1 - (G.outNhd v).card)
  have hlower_eq :
      (∑ F' ∈ (Finset.univ : Finset F).powerset, (G.sampleIndep F').card * W F') =
        N * ∑ v : V, c v := by
    have hcard_sum :
        (∑ F' ∈ (Finset.univ : Finset F).powerset, (G.sampleIndep F').card * W F') =
          ∑ F' ∈ (Finset.univ : Finset F).powerset,
            ∑ v : V, if v ∈ G.sampleIndep F' then W F' else 0 := by
      refine Finset.sum_congr rfl fun F' _ => ?_
      have hsub : G.sampleIndep F' ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_filter (p := fun v => v ∈ G.sampleIndep F')]
      have hf : Finset.univ.filter (fun v => v ∈ G.sampleIndep F') = G.sampleIndep F' := by
        ext v; simp
      rw [hf, Finset.sum_const, smul_eq_mul]
    rw [hcard_sum, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_filter]
    dsimp only [W, c]
    rw [← mul_assoc]
    exact G.sum_powerset_mem_sampleIndep v N M
  have hcombined : N * (∑ v : V, c v) ≤ alpha * (N + M) ^ Fintype.card F := by
    rw [← hlower_eq]
    exact hupper
  have hamgm : N ^ N * (∏ v : V, c v) ≤ (∑ v : V, c v) ^ N := by
    simpa [N] using finset_am_gm_nat (Finset.univ : Finset V) c
  have hsum_d : (∑ v : V, (G.outNhd v).card) = M := G.sum_outNhd_card
  have hF_pos : 1 ≤ Fintype.card F := by
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp hN_pos
    exact le_trans (by omega) (G.outNhd_card_add_one_le v)
  have hsum_rem_le : M ≤ N * (Fintype.card F - 1) := by
    calc
      M = ∑ v : V, (G.outNhd v).card := hsum_d.symm
      _ ≤ ∑ _v : V, (Fintype.card F - 1) := by
            refine Finset.sum_le_sum fun v _ => ?_
            have := G.outNhd_card_add_one_le v
            omega
      _ = N * (Fintype.card F - 1) := by simp [N]
  have hsum_rem :
      (∑ v : V, (Fintype.card F - 1 - (G.outNhd v).card)) =
        N * (Fintype.card F - 1) - M := by
    have hadd :
        (∑ v : V, (Fintype.card F - 1 - (G.outNhd v).card)) + (∑ v : V, (G.outNhd v).card) =
          N * (Fintype.card F - 1) := by
      rw [← Finset.sum_add_distrib]
      have hcon :
          (∑ v : V, ((Fintype.card F - 1 - (G.outNhd v).card) + (G.outNhd v).card)) =
            ∑ _v : V, (Fintype.card F - 1) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        have := G.outNhd_card_add_one_le v
        omega
      rw [hcon]
      simp [N]
    omega
  have hprod_c :
      (∏ v : V, c v) = M ^ M * (N + M) ^ (N * (Fintype.card F - 1) - M) := by
    simp only [c, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [hsum_d, hsum_rem]
  have hpow_comb :
      N ^ N * (∑ v : V, c v) ^ N ≤ alpha ^ N * (N + M) ^ (N * Fintype.card F) := by
    calc
      N ^ N * (∑ v : V, c v) ^ N = (N * ∑ v : V, c v) ^ N := (mul_pow N _ N).symm
      _ ≤ (alpha * (N + M) ^ Fintype.card F) ^ N := Nat.pow_le_pow_left hcombined N
      _ = alpha ^ N * (N + M) ^ (N * Fintype.card F) := by
            rw [mul_pow, ← pow_mul, mul_comm (Fintype.card F) N]
  have hpow_exp :
      N * Fintype.card F = (N + M) + (N * (Fintype.card F - 1) - M) := by
    have hF : Fintype.card F = (Fintype.card F - 1) + 1 := by omega
    have hmul : N * Fintype.card F = N * (Fintype.card F - 1) + N := by
      conv_lhs => rw [hF]
      ring
    have _ := hsum_rem_le
    omega
  have hcancel1 :
      N ^ (2 * N) * M ^ M ≤ alpha ^ N * (N + M) ^ (N + M) := by
    set R := N * (Fintype.card F - 1) - M
    have hR_pos : 0 < (N + M) ^ R := Nat.pow_pos hNM_pos
    have hineqR :
        (N ^ (2 * N) * M ^ M) * (N + M) ^ R ≤
          (alpha ^ N * (N + M) ^ (N + M)) * (N + M) ^ R := by
      calc
        (N ^ (2 * N) * M ^ M) * (N + M) ^ R
          = N ^ N * (N ^ N * (∏ v : V, c v)) := by
              rw [hprod_c, show 2 * N = N + N by ring, pow_add]; ring
        _ ≤ N ^ N * (∑ v : V, c v) ^ N := Nat.mul_le_mul_left _ hamgm
        _ ≤ alpha ^ N * (N + M) ^ (N * Fintype.card F) := hpow_comb
        _ = (alpha ^ N * (N + M) ^ (N + M)) * (N + M) ^ R := by
              rw [hpow_exp, pow_add]; ring
    exact Nat.le_of_mul_le_mul_right hineqR hR_pos
  have hthree := add_pow_le_three_pow_mul_pow M N
  have hM_pow_pos : 0 < (N + M) ^ M := Nat.pow_pos hNM_pos
  have hpowN : (N ^ 2) ^ N ≤ (3 * (N + M) * alpha) ^ N := by
    have hineqM :
        (N ^ 2) ^ N * (N + M) ^ M ≤ (3 * (N + M) * alpha) ^ N * (N + M) ^ M := by
      calc
        (N ^ 2) ^ N * (N + M) ^ M
          = N ^ (2 * N) * (M + N) ^ M := by
              rw [← pow_mul, add_comm N M]
        _ ≤ N ^ (2 * N) * (3 ^ N * M ^ M) := Nat.mul_le_mul_left _ hthree
        _ = 3 ^ N * (N ^ (2 * N) * M ^ M) := by ring
        _ ≤ 3 ^ N * (alpha ^ N * (N + M) ^ (N + M)) := Nat.mul_le_mul_left _ hcancel1
        _ = (3 * (N + M) * alpha) ^ N * (N + M) ^ M := by
              rw [pow_add (N + M) N M, mul_pow, mul_pow]; ring
    exact Nat.le_of_mul_le_mul_right hineqM hM_pow_pos
  exact (Nat.pow_le_pow_iff_left (by omega : N ≠ 0)).mp hpowN

/-- `4`-factor form of Theorem 5: `(|V|) ^ 2 ≤ 4 * (|V| + |E⋆|) * I.card`. -/
theorem turan_faction_graph_indep_set_four (G : FactionGraph V F) :
    ∃ I : Finset V, G.IsIndepSet I ∧
      (Fintype.card V) ^ 2 ≤ 4 * (Fintype.card V + G.superEdges.card) * I.card := by
  obtain ⟨I, hI, h3⟩ := turan_faction_graph_indep_set G
  refine ⟨I, hI, ?_⟩
  nlinarith

/-- Whenever `V` is nonempty (`1 ≤ Fintype.card V`), every faction graph represents a graph with
a nonempty independent set `I`. -/
theorem turan_faction_graph_nonempty_indep (G : FactionGraph V F) (hN : 1 ≤ Fintype.card V) :
    ∃ I : Finset V, G.IsIndepSet I ∧ I.Nonempty ∧
      (Fintype.card V) ^ 2 ≤ 3 * (Fintype.card V + G.superEdges.card) * I.card := by
  obtain ⟨I, hI, hbound⟩ := turan_faction_graph_indep_set G
  have hI_pos : 0 < I.card := by
    by_contra h0
    have hc : I.card = 0 := by omega
    rw [hc, mul_zero] at hbound
    have : 1 ≤ (Fintype.card V) ^ 2 := Nat.one_le_pow 2 _ hN
    omega
  exact ⟨I, hI, Finset.card_pos.mp hI_pos, hbound⟩

end FactionGraph

/-- Simple undirected graph representation on vertex subset `S : Finset V` for exact Turán's
Theorem (`Theorem 3`), given by a symmetric irreflexive adjacency relation `rel`. -/
private def degOn {V : Type*} [DecidableEq V] (rel : V → V → Prop) [DecidableRel rel]
    (S : Finset V) (v : V) : ℕ :=
  (S.filter (fun u => rel v u)).card

/-- Number of ordered adjacent pairs in `S` (equals `2 * |E(S)|`). -/
private def orderedEdges {V : Type*} [DecidableEq V] (rel : V → V → Prop) [DecidableRel rel]
    (S : Finset V) : ℕ :=
  ∑ v ∈ S, degOn rel S v

/-- Deleting a closed neighborhood `del = insert v (S.filter (rel v))` from `S` reduces
`S.card + orderedEdges rel S` by at least `del.card ^ 2` when `v` has minimum degree in `S`. -/
private theorem delete_closed_nhd_bound {V : Type*} [DecidableEq V]
    (rel : V → V → Prop) [DecidableRel rel]
    (hirr : ∀ u, ¬ rel u u) (hsym : ∀ u w, rel u w → rel w u)
    {S : Finset V} {v : V} (hv : v ∈ S)
    (hmin : ∀ u ∈ S, degOn rel S v ≤ degOn rel S u) :
    let del := insert v (S.filter (rel v))
    let S' := S \ del
    del.card = degOn rel S v + 1 ∧
      del ⊆ S ∧
      S'.card = S.card - del.card ∧
      orderedEdges rel S' + del.card * degOn rel S v ≤ orderedEdges rel S := by
  intro del S'
  have hv_not : v ∉ S.filter (rel v) := by
    simp [hirr v]
  have hdel_card : del.card = degOn rel S v + 1 := by
    simp [del, degOn, Finset.card_insert_of_notMem hv_not]
  have hdel_sub : del ⊆ S := by
    intro u hu
    rw [Finset.mem_insert] at hu
    rcases hu with rfl | hu
    · exact hv
    · exact (Finset.mem_filter.mp hu).1
  have hS'_card : S'.card = S.card - del.card :=
    Finset.card_sdiff_of_subset hdel_sub
  have hdel_le : del.card ≤ S.card := Finset.card_le_card hdel_sub
  have hsub_deg : ∀ u ∈ S', degOn rel S' u ≤ degOn rel S u := by
    intro u _
    refine Finset.card_le_card ?_
    intro w hw
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨Finset.sdiff_subset hw.1, hw.2⟩
  have hsplit : S = del ∪ S' := (Finset.union_sdiff_of_subset hdel_sub).symm
  have hdisj : Disjoint del S' :=
    Finset.disjoint_left.mpr fun _ ha hb => (Finset.mem_sdiff.mp hb).2 ha
  have hord :
      orderedEdges rel S =
        (∑ u ∈ del, degOn rel S u) + (∑ u ∈ S', degOn rel S u) := by
    change ∑ u ∈ S, degOn rel S u = _
    have h1 := Finset.sum_union hdisj (f := fun u => degOn rel S u)
    rw [← hsplit] at h1
    exact h1
  have hsum_del : del.card * degOn rel S v ≤ ∑ u ∈ del, degOn rel S u := by
    calc
      del.card * degOn rel S v = ∑ _u ∈ del, degOn rel S v := by simp
      _ ≤ ∑ u ∈ del, degOn rel S u :=
            Finset.sum_le_sum fun u hu => hmin u (hdel_sub hu)
  have hsum_S' : orderedEdges rel S' ≤ ∑ u ∈ S', degOn rel S u :=
    Finset.sum_le_sum fun u hu => hsub_deg u hu
  have _ := hsym
  refine ⟨hdel_card, hdel_sub, hS'_card, ?_⟩
  omega

/-- Inductive helper for Turán's Theorem (`Theorem 3`) on vertex subsets `S : Finset V`. -/
private theorem turan_subset_aux {V : Type*} [DecidableEq V]
    (rel : V → V → Prop) [DecidableRel rel]
    (hirr : ∀ u, ¬ rel u u) (hsym : ∀ u w, rel u w → rel w u) :
    ∀ n : ℕ, ∀ S : Finset V, S.card ≤ n →
      ∃ I : Finset V, I ⊆ S ∧ (∀ u ∈ I, ∀ w ∈ I, ¬ rel u w) ∧
        S.card ^ 2 ≤ (S.card + orderedEdges rel S) * I.card := by
  intro n
  induction n with
  | zero =>
      intro S hS
      have h0 : S.card = 0 := by omega
      rw [Finset.card_eq_zero] at h0
      subst h0
      exact ⟨∅, Finset.Subset.refl _, fun u hu _ _ => False.elim (Finset.notMem_empty u hu),
        by simp⟩
  | succ n ih =>
      intro S hS
      by_cases hSne : S.Nonempty
      · obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image S (degOn rel S) hSne
        set del := insert v (S.filter (rel v))
        set S' := S \ del
        have hdel := delete_closed_nhd_bound rel hirr hsym hv hmin
        rcases hdel with ⟨hdel_card, hdel_sub, hS'_card, hord_le⟩
        have hdel_le_S : del.card ≤ S.card := Finset.card_le_card hdel_sub
        have hS'_eq0 : S'.card = S.card - del.card := hS'_card
        have hS'_lt : S'.card ≤ n := by
          have h1 : 1 ≤ del.card := by rw [hdel_card]; omega
          omega
        obtain ⟨I', hI'sub, hI'ind, hI'bound⟩ := ih S' hS'_lt
        refine ⟨insert v I', ?_, ?_, ?_⟩
        · intro u hu
          rw [Finset.mem_insert] at hu
          rcases hu with rfl | hu
          · exact hv
          · exact Finset.sdiff_subset (hI'sub hu)
        · intro u hu w hw huv
          rw [Finset.mem_insert] at hu hw
          rcases hu with huv_eq | hu <;> rcases hw with hwv_eq | hw
          · rw [huv_eq, hwv_eq] at huv
            exact hirr v huv
          · rw [huv_eq] at huv
            have hw' := Finset.mem_sdiff.mp (hI'sub hw)
            exact hw'.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hw'.1, huv⟩))
          · rw [hwv_eq] at huv
            have hu' := Finset.mem_sdiff.mp (hI'sub hu)
            exact hu'.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hu'.1, hsym u v huv⟩))
          · exact hI'ind u hu w hw huv
        · have hv_not_I' : v ∉ I' := fun h =>
            (Finset.mem_sdiff.mp (hI'sub h)).2 (Finset.mem_insert_self v _)
          rw [Finset.card_insert_of_notMem hv_not_I']
          set k := del.card
          set N := S.card
          set M := N + orderedEdges rel S
          set M' := S'.card + orderedEdges rel S'
          have hk_le_N : k ≤ N := hdel_le_S
          have hS'_eq : S'.card = N - k := hS'_card
          have hS'_plus_k : S'.card + k = N := by omega
          have hM_ge_Nk : N * k ≤ M := by
            have hsum_deg : N * degOn rel S v ≤ orderedEdges rel S := by
              calc
                N * degOn rel S v = ∑ _u ∈ S, degOn rel S v := by simp [N]
                _ ≤ ∑ u ∈ S, degOn rel S u := Finset.sum_le_sum fun u hu => hmin u hu
            have hk_eq : k = degOn rel S v + 1 := hdel_card
            dsimp [M]
            nlinarith
          have hM'_bound : M' + k ^ 2 ≤ M := by
            dsimp [M', M, k]
            have hk_eq : del.card = degOn rel S v + 1 := hdel_card
            have h1 : S'.card + del.card = N := by omega
            nlinarith
          by_cases hM'_zero : M' = 0
          · have hS'0 : S'.card = 0 := by omega
            have hNk : N = k := by omega
            have hM_ge_N2 : N ^ 2 ≤ M := by
              calc
                N ^ 2 = N * k := by rw [hNk]; ring
                _ ≤ M := hM_ge_Nk
            have h1_le : 1 ≤ I'.card + 1 := by omega
            calc
              N ^ 2 ≤ M := hM_ge_N2
              _ ≤ M * (I'.card + 1) := Nat.le_mul_of_pos_right M h1_le
          · have hM'_pos : 0 < M' := Nat.pos_of_ne_zero hM'_zero
            have hmul_step :
                N ^ 2 * M' ≤ M * (M' + (N - k) ^ 2) := by
              by_cases hMN2 : N ^ 2 ≤ M
              · have h1 : N ^ 2 * M' ≤ M * M' := Nat.mul_le_mul_right M' hMN2
                have h2 : M * M' ≤ M * (M' + (N - k) ^ 2) :=
                  Nat.mul_le_mul_left M (Nat.le_add_right _ _)
                exact le_trans h1 h2
              · have hMN2' : (M : ℤ) ≤ (N : ℤ) ^ 2 := by
                  exact_mod_cast Nat.le_of_not_ge hMN2
                have hsq : ((M : ℤ) - (N : ℤ) * (k : ℤ)) ^ 2 ≥ 0 := sq_nonneg _
                have h1 : (N : ℤ) * (k : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM_ge_Nk
                have h2 : (M' : ℤ) + (k : ℤ) ^ 2 ≤ (M : ℤ) := by exact_mod_cast hM'_bound
                zify [hk_le_N]
                nlinarith
            have hM'_I' : M' + (N - k) ^ 2 ≤ M' * (I'.card + 1) := by
              rw [← hS'_eq]
              nlinarith
            have hfinal : N ^ 2 * M' ≤ (M * (I'.card + 1)) * M' := by
              calc
                N ^ 2 * M' ≤ M * (M' + (N - k) ^ 2) := hmul_step
                _ ≤ M * (M' * (I'.card + 1)) := Nat.mul_le_mul_left M hM'_I'
                _ = (M * (I'.card + 1)) * M' := by ring
            exact Nat.le_of_mul_le_mul_right hfinal hM'_pos
      · rw [Finset.not_nonempty_iff_eq_empty] at hSne
        subst hSne
        exact ⟨∅, Finset.Subset.refl _, fun u hu _ _ => False.elim (Finset.notMem_empty u hu),
          by simp⟩

/-- **Theorem 3 (Pure-`ℕ` Exact Turán's Theorem):**
Every finite simple graph `G = (V, rel)` with `E = {(u, v) | rel u v}` (so `2 * |E| = orderedEdges`)
contains an independent set `I : Finset V` satisfying
`(|V|) ^ 2 ≤ (|V| + orderedEdges) * I.card`. -/
theorem turan_graph_indep_set {V : Type*} [Fintype V] [DecidableEq V]
    (rel : V → V → Prop) [DecidableRel rel]
    (hirr : ∀ u, ¬ rel u u) (hsym : ∀ u w, rel u w → rel w u) :
    ∃ I : Finset V, (∀ u ∈ I, ∀ w ∈ I, ¬ rel u w) ∧
      (Fintype.card V) ^ 2 ≤
        (Fintype.card V + ∑ v : V, ((Finset.univ : Finset V).filter (rel v)).card) * I.card := by
  obtain ⟨I, _, hIind, hbound⟩ :=
    turan_subset_aux rel hirr hsym (Fintype.card V) Finset.univ (by simp)
  refine ⟨I, hIind, ?_⟩
  simpa [orderedEdges, degOn, Finset.card_univ] using hbound

end PNP.AlistarhEF25FactionGraphCore
