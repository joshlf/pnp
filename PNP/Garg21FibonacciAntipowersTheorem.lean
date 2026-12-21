/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Garg21ZPhiAndFibonacciBeattyCore

/-!
# Linear Antipowers in the Infinite Fibonacci Word (Garg 2021, Section 3)

This module proves the main Fibonacci-word antipower results of Section 3 of:
- Swapnil Garg, *"Antipowers in Uniform Morphic Words and the Fibonacci Word"*,
  *Discrete Mathematics & Theoretical Computer Science* (DMTCS), Vol. 23:3 (2021), Paper 14,
  `doi:10.46298/dmtcs.7134`.

All proofs are self-contained over Lean 4 `Init`, using the exact ordered quadratic field `QPhi`
from `PNP.Garg21ZPhiAndFibonacciBeattyCore` with zero `Mathlib` and zero real-analysis axioms.

## Main Results

1. **Proposition 16 (`proposition16_fib_block_distinct`):**
   For every `n >= 1`, `l >= 1`, and index `x`, if
   `phi^(-n + 1) <= min({l * 2 * F_n * phi}, 1 - {l * 2 * F_n * phi})`, then the length-`2 * F_n`
   factors of `fibWord` starting at `x` and `x + l * 2 * F_n` are distinct. Cases `n in {1, 2}`
   hold vacuously (`phi^(-n + 1) > 1/2`); cases `n >= 3` use a direct extremum (`s_min` / `s_max`)
   contradiction on `{ {i * phi} | x + 1 <= i <= x + 2 * F_n + 1 }` in `QPhi`.
2. **Proposition 17 (`proposition17_fib_antipower`):**
   At every index `x` and every `n >= 1`, `fibWord` begins a `floor(F_n * sqrt(5) / 2)`-antipower
   of block length `2 * F_n`. Cases `n in {1, 2}` yield `1`-antipowers directly; cases `n >= 3`
   prove the exact floor identity `floor(phi^n / 2) = floor(F_n * sqrt(5) / 2)` via Lucas numbers
   and dispatch pairwise block distinctness to Proposition 16.
3. **Theorem 6 (`theorem6_fib_linear_antipowers` and `theorem6_fib_linear_antipowers_rat`):**
   For every `k >= 1` and index `a`, `fibWord` begins a `k`-antipower of block length
   `d < k * (4 * phi / sqrt(5))` (and `1000 * d < 2895 * k`), proved in exact `QPhi` across
   `k = 1`, even minimal `n >= 4`, and odd minimal `n >= 3`.
4. **Minimal Antipower Function `gammaFib`, Asymptotic Bounds, and Conjecture 18:**
   - Computable bounded-search `gammaFib i k` with specification, minimality, lower bound
     `k - 1 <= gammaFib i k`, uniform upper bound `gammaFib i k < k * (4 * phi / sqrt(5))`, and
     infinitely many `liminf` witnesses approaching `4 / sqrt(5)`.
   - Formal statement `Conjecture18` and proof `conjecture18_implies_liminf_sqrt5_div2` that
     Conjecture 18 implies `liminf_{k -> infty} gamma_0(k) / k <= sqrt(5) / 2`.
-/

set_option autoImplicit false

namespace PNP.Garg21FibonacciAntipowersTheorem

open PNP.Garg21UniformMorphicWordsCore
open PNP.Garg21ZPhiAndFibonacciBeattyCore

/-! ## Section 1: Exact QPhi Algebra Helpers and Repaired Proposition 16 -/

-- Helper: `qphiFrac y = r` whenever `y = r + z` for an integer `z` and `0 <= r < 1`.
private theorem qphiFrac_of_eqv_add_ofInt {y r : QPhi} {z : Int}
    (heq : QPhi.eqv y (QPhi.add r (QPhi.ofInt z)))
    (h0 : QPhi.le (QPhi.ofInt 0) r) (h1 : QPhi.lt r (QPhi.ofInt 1)) :
    QPhi.eqv (QPhi.qphiFrac y) r :=
  QPhi.eqv_trans (QPhi.qphiFrac_congr heq)
    (QPhi.eqv_trans (QPhi.qphiFrac_add_ofInt r z) (QPhi.qphiFrac_eq_self h0 h1))

-- Helper: cancellation of a positive right factor in strict `QPhi` inequalities.
private theorem lt_of_mul_lt_mul_right {c x y : QPhi} (hc : QPhi.lt (QPhi.ofInt 0) c)
    (h : QPhi.lt (QPhi.mul x c) (QPhi.mul y c)) : QPhi.lt x y := by
  rcases QPhi.lt_trichotomy x y with hlt | heq | hgt
  . exact hlt
  . exact absurd (QPhi.mul_congr heq (QPhi.eqv_refl c)) (QPhi.not_eqv_of_lt h)
  . exact absurd h (fun h1 => QPhi.lt_asymm h1 (QPhi.mul_lt_mul_of_pos_right hc hgt))

-- Helper: `phi^(-(n - 1)) > 1 / 2` for `n in {1, 2}`.
private theorem phiInvPow_pred_gt_half_of_le_two {n : Nat} (hn1 : 1 <= n) (hn2 : n <= 2) :
    QPhi.lt (QPhi.ofRat 1 2 (by omega)) (QPhi.phiInvPow (n - 1)) := by
  have hcases : n = 1 \/ n = 2 := by omega
  cases hcases with
  | inl h1 => subst h1; decide
  | inr h2 => subst h2; decide

/-- For every `alpha : QPhi`, `min(alpha, 1 - alpha) <= 1 / 2`. -/
theorem min_compl_le_half (alpha : QPhi) :
    QPhi.le (QPhi.min alpha (QPhi.sub (QPhi.ofInt 1) alpha)) (QPhi.ofRat 1 2 (by omega)) := by
  cases QPhi.le_total alpha (QPhi.ofRat 1 2 (by omega)) with
  | inl hle =>
    exact QPhi.le_trans (QPhi.min_le_left _ _) hle
  | inr hge =>
    have h1 : QPhi.le (QPhi.sub (QPhi.ofInt 1) alpha) (QPhi.ofRat 1 2 (by omega)) := by
      have hneg := QPhi.neg_le_neg_iff.mpr hge
      have hadd := QPhi.add_le_add_left hneg (QPhi.ofInt 1)
      have hr : QPhi.eqv (QPhi.add (QPhi.ofInt 1) (QPhi.neg (QPhi.ofRat 1 2 (by omega))))
          (QPhi.ofRat 1 2 (by omega)) := by decide
      exact (QPhi.le_congr (QPhi.eqv_refl _) hr).mp hadd
    exact QPhi.le_trans (QPhi.min_le_right _ _) h1

/-- Vacuity of Proposition 16's hypothesis for `n in {1, 2}`:
no `alpha : QPhi` satisfies `phi^(-n + 1) <= min(alpha, 1 - alpha)`. -/
theorem prop16_hyp_false_of_le_two {n : Nat} (hn1 : 1 <= n) (hn2 : n <= 2) (alpha : QPhi)
    (hmin : QPhi.le (QPhi.phiInvPow (n - 1)) (QPhi.min alpha (QPhi.sub (QPhi.ofInt 1) alpha))) :
    False := by
  have hgt := phiInvPow_pred_gt_half_of_le_two hn1 hn2
  have hle := QPhi.le_trans hmin (min_compl_le_half alpha)
  exact QPhi.lt_irrefl _ (QPhi.lt_of_lt_of_le hgt hle)

-- Helper: `phi^(-m) < 1 / 2` for every `m >= 2`.
private theorem phiInvPow_lt_half {m : Nat} (hm : 2 <= m) :
    QPhi.lt (QPhi.phiInvPow m) (QPhi.ofRat 1 2 Nat.zero_lt_two) := by
  have h2 : QPhi.lt (QPhi.phiInvPow 2) (QPhi.ofRat 1 2 Nat.zero_lt_two) := by decide
  cases Nat.eq_or_lt_of_le hm with
  | inl heq => rw [<- heq]; exact h2
  | inr hlt => exact QPhi.lt_trans (QPhi.phiInvPow_strictAnti hlt) h2

-- Helper: `phi^(-k) <= phi^(-(n - 1))` whenever `n - 1 <= k`.
private theorem phiInvPow_le_of_ge {a b : Nat} (h : a <= b) :
    QPhi.le (QPhi.phiInvPow b) (QPhi.phiInvPow a) := by
  cases Nat.eq_or_lt_of_le h with
  | inl heq => rw [heq]; exact QPhi.le_refl _
  | inr hlt => exact QPhi.le_of_lt (QPhi.phiInvPow_strictAnti hlt)

-- Helper: `{i * phi}` is strictly positive for `1 <= i`.
private theorem frac_scaleNat_phi_pos {i : Nat} (hi : 1 <= i) :
    QPhi.lt (QPhi.ofInt 0) (QPhi.qphiFrac (QPhi.scaleNat i QPhi.phi)) :=
  QPhi.qphiFrac_pos_of_irrational _ (by simp [QPhi.scaleNat, QPhi.scaleInt, QPhi.phi]; omega)

-- Helper: `{i * phi} != 1 - {shift * phi}` whenever `1 <= i + shift`.
private theorem frac_ne_one_sub_frac {i shift : Nat} (hpos : 1 <= i + shift) :
    Not (QPhi.eqv (QPhi.qphiFrac (QPhi.scaleNat i QPhi.phi))
      (QPhi.sub (QPhi.ofInt 1) (QPhi.qphiFrac (QPhi.scaleNat shift QPhi.phi)))) := by
  intro heq
  have hint : QPhi.eqv (QPhi.scaleNat (i + shift) QPhi.phi)
      (QPhi.ofInt (1 + QPhi.qphiFloor (QPhi.scaleNat i QPhi.phi) +
        QPhi.qphiFloor (QPhi.scaleNat shift QPhi.phi))) := by
    simp only [QPhi.qphiFrac, QPhi.eqv, QPhi.sub, QPhi.add, QPhi.neg,
      QPhi.scaleNat, QPhi.scaleInt, QPhi.phi, QPhi.ofInt, Int.natCast_mul] at heq |-
    exact And.intro (by grind) (by grind)
  have hv : Ne (QPhi.scaleNat (i + shift) QPhi.phi).v 0 := by
    simp [QPhi.scaleNat, QPhi.scaleInt, QPhi.phi]; omega
  exact QPhi.irrational_ne_ofInt _ hv _ hint

-- Helper: `{a * phi} < 1 - {b * phi}` iff `{a * phi} + {b * phi} < 1`.
private theorem lt_one_sub_iff_add_lt_one (x y : QPhi) :
    QPhi.lt x (QPhi.sub (QPhi.ofInt 1) y) <-> QPhi.lt (QPhi.add x y) (QPhi.ofInt 1) := by
  constructor
  . intro h
    have h1 := QPhi.add_lt_add_right h y
    have hr : QPhi.eqv (QPhi.add (QPhi.sub (QPhi.ofInt 1) y) y) (QPhi.ofInt 1) := by
      simp only [QPhi.eqv, QPhi.sub, QPhi.add, QPhi.neg, QPhi.ofInt, Int.natCast_mul]
      exact And.intro (by grind) (by grind)
    exact (QPhi.lt_congr (QPhi.eqv_refl _) hr).mp h1
  . intro h
    have h1 := QPhi.add_lt_add_right h (QPhi.neg y)
    have hl : QPhi.eqv (QPhi.add (QPhi.add x y) (QPhi.neg y)) x := by
      simp only [QPhi.eqv, QPhi.add, QPhi.neg, Int.natCast_mul]
      exact And.intro (by grind) (by grind)
    exact (QPhi.lt_congr hl (QPhi.eqv_refl _)).mp h1

-- Helper: `1 - y < x` implies `1 <= x + y`.
private theorem one_le_add_of_one_sub_lt {x y : QPhi}
    (h : QPhi.lt (QPhi.sub (QPhi.ofInt 1) y) x) : QPhi.le (QPhi.ofInt 1) (QPhi.add x y) := by
  have h1 := QPhi.add_lt_add_right h y
  have hl : QPhi.eqv (QPhi.add (QPhi.sub (QPhi.ofInt 1) y) y) (QPhi.ofInt 1) := by
    simp only [QPhi.eqv, QPhi.sub, QPhi.add, QPhi.neg, QPhi.ofInt, Int.natCast_mul]
    exact And.intro (by grind) (by grind)
  exact QPhi.le_of_lt ((QPhi.lt_congr hl (QPhi.eqv_refl _)).mp h1)

-- Helper: shifting `(i + shift) * phi` decomposes into `i * phi + shift * phi`.
private theorem scaleNat_add_phi_eqv (i shift : Nat) :
    QPhi.eqv (QPhi.scaleNat (i + shift) QPhi.phi)
      (QPhi.add (QPhi.scaleNat i QPhi.phi) (QPhi.scaleNat shift QPhi.phi)) := by
  simp only [QPhi.eqv, QPhi.add, QPhi.scaleNat, QPhi.scaleInt, QPhi.phi, Int.natCast_mul]
  exact And.intro (by grind) (by grind)

-- Helper: no-wrap formula for `{(i + shift) * phi}` when `{i * phi} < 1 - {shift * phi}`.
private theorem frac_shift_no_wrap {i shift : Nat}
    (hlt : QPhi.lt (QPhi.qphiFrac (QPhi.scaleNat i QPhi.phi))
      (QPhi.sub (QPhi.ofInt 1) (QPhi.qphiFrac (QPhi.scaleNat shift QPhi.phi)))) :
    QPhi.eqv (QPhi.qphiFrac (QPhi.scaleNat (i + shift) QPhi.phi))
      (QPhi.add (QPhi.qphiFrac (QPhi.scaleNat i QPhi.phi))
        (QPhi.qphiFrac (QPhi.scaleNat shift QPhi.phi))) :=
  QPhi.eqv_trans (QPhi.qphiFrac_congr (scaleNat_add_phi_eqv i shift))
    (QPhi.qphiFrac_add_no_wrap ((lt_one_sub_iff_add_lt_one _ _).mp hlt)).2

-- Helper: wrap-around formula for `{(i + shift) * phi}` when `1 - {shift * phi} < {i * phi}`.
private theorem frac_shift_wrap {i shift : Nat}
    (hgt : QPhi.lt (QPhi.sub (QPhi.ofInt 1) (QPhi.qphiFrac (QPhi.scaleNat shift QPhi.phi)))
      (QPhi.qphiFrac (QPhi.scaleNat i QPhi.phi))) :
    QPhi.eqv (QPhi.qphiFrac (QPhi.scaleNat (i + shift) QPhi.phi))
      (QPhi.sub (QPhi.add (QPhi.qphiFrac (QPhi.scaleNat i QPhi.phi))
        (QPhi.qphiFrac (QPhi.scaleNat shift QPhi.phi))) (QPhi.ofInt 1)) :=
  QPhi.eqv_trans (QPhi.qphiFrac_congr (scaleNat_add_phi_eqv i shift))
    (QPhi.qphiFrac_add_wrap (one_le_add_of_one_sub_lt hgt)).2

-- Helper: equal Fibonacci digits at `i` and `i + shift` force `{ (i+1)*phi }` and `{ (i+2)*phi }`
-- to lie on the same side of the wrap threshold `1 - {shift * phi}`.
private theorem same_wrap_side_of_fibWord_eq {i shift : Nat} (hshift : 1 <= shift)
    (heq : fibWord i = fibWord (i + shift)) :
    let thr := QPhi.sub (QPhi.ofInt 1) (QPhi.qphiFrac (QPhi.scaleNat shift QPhi.phi))
    QPhi.lt (QPhi.qphiFrac (QPhi.scaleNat (i + 1) QPhi.phi)) thr <->
      QPhi.lt (QPhi.qphiFrac (QPhi.scaleNat (i + 2) QPhi.phi)) thr := by
  intro thr
  let delta := QPhi.qphiFrac (QPhi.scaleNat shift QPhi.phi)
  let a := QPhi.qphiFrac (QPhi.scaleNat (i + 1) QPhi.phi)
  let b := QPhi.qphiFrac (QPhi.scaleNat (i + 2) QPhi.phi)
  have ha_pos : QPhi.lt (QPhi.ofInt 0) a := frac_scaleNat_phi_pos (by omega)
  have hb_pos : QPhi.lt (QPhi.ofInt 0) b := frac_scaleNat_phi_pos (by omega)
  have ha_lt1 : QPhi.lt a (QPhi.ofInt 1) := QPhi.qphiFrac_lt_one _
  have hb_lt1 : QPhi.lt b (QPhi.ofInt 1) := QPhi.qphiFrac_lt_one _
  have hne_a : Not (QPhi.eqv a thr) := frac_ne_one_sub_frac (by omega)
  have hne_b : Not (QPhi.eqv b thr) := frac_ne_one_sub_frac (by omega)
  have hidx1 : i + shift + 1 = i + 1 + shift := by omega
  have hidx2 : i + shift + 2 = i + 2 + shift := by omega
  constructor
  . intro ha_lt
    rcases QPhi.lt_trichotomy b thr with hb_lt | hb_eq | hb_gt
    . exact hb_lt
    . exact absurd hb_eq hne_b
    . exfalso
      have hab : QPhi.lt a b := QPhi.lt_trans ha_lt hb_gt
      have hfi_true : fibWord i = true := (fibWord_eq_true_iff_frac_lt i).mpr hab
      have hfa := frac_shift_no_wrap ha_lt
      have hfb := frac_shift_wrap hb_gt
      have hd_lt_a : QPhi.lt delta (QPhi.add a delta) :=
        (QPhi.lt_congr (QPhi.zero_add delta) (QPhi.eqv_refl _)).mp (QPhi.add_lt_add_right ha_pos delta)
      have hb_lt_d : QPhi.lt (QPhi.sub (QPhi.add b delta) (QPhi.ofInt 1)) delta := by
        have h1 := QPhi.add_lt_add_right (QPhi.add_lt_add_right hb_lt1 delta) (QPhi.neg (QPhi.ofInt 1))
        have hr : QPhi.eqv (QPhi.add (QPhi.add (QPhi.ofInt 1) delta) (QPhi.neg (QPhi.ofInt 1))) delta := by
          simp only [QPhi.eqv, QPhi.add, QPhi.neg, QPhi.ofInt, Int.natCast_mul]
          exact And.intro (by grind) (by grind)
        exact (QPhi.lt_congr (QPhi.eqv_refl _) hr).mp h1
      have hsh_lt : QPhi.lt (QPhi.qphiFrac (QPhi.scaleNat (i + shift + 2) QPhi.phi))
          (QPhi.qphiFrac (QPhi.scaleNat (i + shift + 1) QPhi.phi)) := by
        rw [hidx1, hidx2]
        exact (QPhi.lt_congr (QPhi.eqv_symm hfb) (QPhi.eqv_symm hfa)).mp (QPhi.lt_trans hb_lt_d hd_lt_a)
      have hfs_false : fibWord (i + shift) = false := (fibWord_eq_false_iff_frac_lt (i + shift)).mpr hsh_lt
      rw [hfi_true, hfs_false] at heq
      cases heq
  . intro hb_lt
    rcases QPhi.lt_trichotomy a thr with ha_lt | ha_eq | ha_gt
    . exact ha_lt
    . exact absurd ha_eq hne_a
    . exfalso
      have hba : QPhi.lt b a := QPhi.lt_trans hb_lt ha_gt
      have hfi_false : fibWord i = false := (fibWord_eq_false_iff_frac_lt i).mpr hba
      have hfa := frac_shift_wrap ha_gt
      have hfb := frac_shift_no_wrap hb_lt
      have ha_lt_d : QPhi.lt (QPhi.sub (QPhi.add a delta) (QPhi.ofInt 1)) delta := by
        have h1 := QPhi.add_lt_add_right (QPhi.add_lt_add_right ha_lt1 delta) (QPhi.neg (QPhi.ofInt 1))
        have hr : QPhi.eqv (QPhi.add (QPhi.add (QPhi.ofInt 1) delta) (QPhi.neg (QPhi.ofInt 1))) delta := by
          simp only [QPhi.eqv, QPhi.add, QPhi.neg, QPhi.ofInt, Int.natCast_mul]
          exact And.intro (by grind) (by grind)
        exact (QPhi.lt_congr (QPhi.eqv_refl _) hr).mp h1
      have hd_lt_b : QPhi.lt delta (QPhi.add b delta) :=
        (QPhi.lt_congr (QPhi.zero_add delta) (QPhi.eqv_refl _)).mp (QPhi.add_lt_add_right hb_pos delta)
      have hsh_lt : QPhi.lt (QPhi.qphiFrac (QPhi.scaleNat (i + shift + 1) QPhi.phi))
          (QPhi.qphiFrac (QPhi.scaleNat (i + shift + 2) QPhi.phi)) := by
        rw [hidx1, hidx2]
        exact (QPhi.lt_congr (QPhi.eqv_symm hfa) (QPhi.eqv_symm hfb)).mp (QPhi.lt_trans ha_lt_d hd_lt_b)
      have hfs_true : fibWord (i + shift) = true := (fibWord_eq_true_iff_frac_lt (i + shift)).mpr hsh_lt
      rw [hfi_false, hfs_true] at heq
      cases heq

-- Helper: finite minimum of a `QPhi`-valued sequence on `{0, ..., N}`.
private theorem exists_min_qphi (f : Nat -> QPhi) :
    forall N : Nat, Exists fun t0 => t0 <= N /\ forall t, t <= N -> QPhi.le (f t0) (f t)
  | 0 => Exists.intro 0 (And.intro (Nat.le_refl 0) (fun t ht => by
      have ht0 : t = 0 := by omega
      subst ht0; exact QPhi.le_refl _))
  | N + 1 => by
    cases exists_min_qphi f N with
    | intro t0 ht0 =>
      cases QPhi.le_total (f t0) (f (N + 1)) with
      | inl hle =>
        refine Exists.intro t0 (And.intro (by omega) ?_)
        intro t ht
        cases Nat.eq_or_lt_of_le ht with
        | inl heq => rw [heq]; exact hle
        | inr hlt => exact ht0.2 t (by omega)
      | inr hge =>
        refine Exists.intro (N + 1) (And.intro (Nat.le_refl _) ?_)
        intro t ht
        cases Nat.eq_or_lt_of_le ht with
        | inl heq => rw [heq]; exact QPhi.le_refl _
        | inr hlt => exact QPhi.le_trans hge (ht0.2 t (by omega))

-- Helper: finite maximum of a `QPhi`-valued sequence on `{0, ..., N}`.
private theorem exists_max_qphi (f : Nat -> QPhi) :
    forall N : Nat, Exists fun t0 => t0 <= N /\ forall t, t <= N -> QPhi.le (f t) (f t0)
  | 0 => Exists.intro 0 (And.intro (Nat.le_refl 0) (fun t ht => by
      have ht0 : t = 0 := by omega
      subst ht0; exact QPhi.le_refl _))
  | N + 1 => by
    cases exists_max_qphi f N with
    | intro t0 ht0 =>
      cases QPhi.le_total (f (N + 1)) (f t0) with
      | inl hle =>
        refine Exists.intro t0 (And.intro (by omega) ?_)
        intro t ht
        cases Nat.eq_or_lt_of_le ht with
        | inl heq => rw [heq]; exact hle
        | inr hlt => exact ht0.2 t (by omega)
      | inr hge =>
        refine Exists.intro (N + 1) (And.intro (Nat.le_refl _) ?_)
        intro t ht
        cases Nat.eq_or_lt_of_le ht with
        | inl heq => rw [heq]; exact QPhi.le_refl _
        | inr hlt => exact QPhi.le_trans (ht0.2 t (by omega)) hge

-- Helper: shifting `i` by `+ F_{2q}` decreases `{i * phi}` by `phi^(-2q)` when `phi^(-2q) <= {i * phi}`.
private theorem frac_add_fib_even_lt (i q : Nat)
    (hge : QPhi.le (QPhi.phiInvPow (2 * q)) (QPhi.qphiFrac (QPhi.scaleNat i QPhi.phi))) :
    QPhi.lt (QPhi.qphiFrac (QPhi.scaleNat (i + fib (2 * q)) QPhi.phi))
      (QPhi.qphiFrac (QPhi.scaleNat i QPhi.phi)) := by
  let s := QPhi.qphiFrac (QPhi.scaleNat i QPhi.phi)
  let eps := QPhi.phiInvPow (2 * q)
  have heps_pos : QPhi.lt (QPhi.ofInt 0) eps := QPhi.phiInvPow_pos (2 * q)
  have hs_lt1 : QPhi.lt s (QPhi.ofInt 1) := QPhi.qphiFrac_lt_one _
  have hsub_lt : QPhi.lt (QPhi.sub s eps) s := by
    have h1 := QPhi.add_lt_add_left (QPhi.neg_lt_neg_iff.mpr heps_pos) s
    have hr : QPhi.eqv (QPhi.add s (QPhi.neg (QPhi.ofInt 0))) s := by
      simp only [QPhi.eqv, QPhi.add, QPhi.neg, QPhi.ofInt, Int.natCast_mul]
      exact And.intro (by grind) (by grind)
    exact (QPhi.lt_congr (QPhi.eqv_refl _) hr).mp h1
  have h0 : QPhi.le (QPhi.ofInt 0) (QPhi.sub s eps) := by
    have h1 := QPhi.add_le_add_right hge (QPhi.neg eps)
    exact (QPhi.le_congr (QPhi.add_neg_self eps) (QPhi.eqv_refl _)).mp h1
  have h1 : QPhi.lt (QPhi.sub s eps) (QPhi.ofInt 1) := QPhi.lt_trans hsub_lt hs_lt1
  have hfib : QPhi.eqv (QPhi.scaleNat (fib (2 * q)) QPhi.phi)
      (QPhi.sub (QPhi.ofNat (fib (2 * q + 1))) eps) :=
    QPhi.eqv_trans (QPhi.scaleNat_eqv_mul _ _)
      (QPhi.eqv_trans (fib_mul_phi_eq (2 * q))
        (QPhi.sub_congr (QPhi.eqv_refl _) (QPhi.negPhiInvPow_even q)))
  have hdecomp : QPhi.eqv (QPhi.scaleNat (i + fib (2 * q)) QPhi.phi)
      (QPhi.add (QPhi.sub s eps)
        (QPhi.ofInt (QPhi.qphiFloor (QPhi.scaleNat i QPhi.phi) + ((fib (2 * q + 1) : Nat) : Int)))) := by
    have ha := QPhi.eqv_trans (scaleNat_add_phi_eqv i (fib (2 * q)))
      (QPhi.add_congr (QPhi.eqv_refl _) hfib)
    have hb : QPhi.eqv
        (QPhi.add (QPhi.scaleNat i QPhi.phi) (QPhi.sub (QPhi.ofNat (fib (2 * q + 1))) eps))
        (QPhi.add (QPhi.sub s eps)
          (QPhi.ofInt (QPhi.qphiFloor (QPhi.scaleNat i QPhi.phi) + ((fib (2 * q + 1) : Nat) : Int)))) := by
      simp only [s, QPhi.qphiFrac, QPhi.eqv, QPhi.sub, QPhi.add, QPhi.neg, QPhi.ofNat, QPhi.ofInt, Int.natCast_mul]
      exact And.intro (by grind) (by grind)
    exact QPhi.eqv_trans ha hb
  have hfr := qphiFrac_of_eqv_add_ofInt hdecomp h0 h1
  exact (QPhi.lt_congr (QPhi.eqv_symm hfr) (QPhi.eqv_refl s)).mp hsub_lt

-- Helper: shifting `i` by `- F_{2q+1}` decreases `{i * phi}` by `phi^(-(2q+1))` when `phi^(-(2q+1)) <= {i * phi}`.
private theorem frac_sub_fib_odd_lt (i q : Nat) (hle : fib (2 * q + 1) <= i)
    (hge : QPhi.le (QPhi.phiInvPow (2 * q + 1)) (QPhi.qphiFrac (QPhi.scaleNat i QPhi.phi))) :
    QPhi.lt (QPhi.qphiFrac (QPhi.scaleNat (i - fib (2 * q + 1)) QPhi.phi))
      (QPhi.qphiFrac (QPhi.scaleNat i QPhi.phi)) := by
  let s := QPhi.qphiFrac (QPhi.scaleNat i QPhi.phi)
  let eps := QPhi.phiInvPow (2 * q + 1)
  have heps_pos : QPhi.lt (QPhi.ofInt 0) eps := QPhi.phiInvPow_pos (2 * q + 1)
  have hs_lt1 : QPhi.lt s (QPhi.ofInt 1) := QPhi.qphiFrac_lt_one _
  have hsub_lt : QPhi.lt (QPhi.sub s eps) s := by
    have h1 := QPhi.add_lt_add_left (QPhi.neg_lt_neg_iff.mpr heps_pos) s
    have hr : QPhi.eqv (QPhi.add s (QPhi.neg (QPhi.ofInt 0))) s := by
      simp only [QPhi.eqv, QPhi.add, QPhi.neg, QPhi.ofInt, Int.natCast_mul]
      exact And.intro (by grind) (by grind)
    exact (QPhi.lt_congr (QPhi.eqv_refl _) hr).mp h1
  have h0 : QPhi.le (QPhi.ofInt 0) (QPhi.sub s eps) := by
    have h1 := QPhi.add_le_add_right hge (QPhi.neg eps)
    exact (QPhi.le_congr (QPhi.add_neg_self eps) (QPhi.eqv_refl _)).mp h1
  have h1 : QPhi.lt (QPhi.sub s eps) (QPhi.ofInt 1) := QPhi.lt_trans hsub_lt hs_lt1
  have hfib : QPhi.eqv (QPhi.scaleNat (fib (2 * q + 1)) QPhi.phi)
      (QPhi.add (QPhi.ofNat (fib (2 * q + 2))) eps) := by
    have h0' := QPhi.eqv_trans (QPhi.scaleNat_eqv_mul _ _)
      (QPhi.eqv_trans (fib_mul_phi_eq (2 * q + 1))
        (QPhi.sub_congr (QPhi.eqv_refl _) (QPhi.negPhiInvPow_odd q)))
    exact QPhi.eqv_trans h0' (QPhi.add_congr (QPhi.eqv_refl _) (QPhi.neg_neg eps))
  have hsub_scale : QPhi.eqv (QPhi.scaleNat (i - fib (2 * q + 1)) QPhi.phi)
      (QPhi.sub (QPhi.scaleNat i QPhi.phi) (QPhi.scaleNat (fib (2 * q + 1)) QPhi.phi)) := by
    have hcast : (((i - fib (2 * q + 1) : Nat) : Int)) = (i : Int) - ((fib (2 * q + 1) : Nat) : Int) := by omega
    simp only [QPhi.eqv, QPhi.sub, QPhi.add, QPhi.neg, QPhi.scaleNat, QPhi.scaleInt, QPhi.phi, hcast, Int.natCast_mul]
    exact And.intro (by grind) (by grind)
  have hdecomp : QPhi.eqv (QPhi.scaleNat (i - fib (2 * q + 1)) QPhi.phi)
      (QPhi.add (QPhi.sub s eps)
        (QPhi.ofInt (QPhi.qphiFloor (QPhi.scaleNat i QPhi.phi) - ((fib (2 * q + 2) : Nat) : Int)))) := by
    have ha := QPhi.eqv_trans hsub_scale (QPhi.sub_congr (QPhi.eqv_refl _) hfib)
    have hb : QPhi.eqv
        (QPhi.sub (QPhi.scaleNat i QPhi.phi) (QPhi.add (QPhi.ofNat (fib (2 * q + 2))) eps))
        (QPhi.add (QPhi.sub s eps)
          (QPhi.ofInt (QPhi.qphiFloor (QPhi.scaleNat i QPhi.phi) - ((fib (2 * q + 2) : Nat) : Int)))) := by
      simp only [s, QPhi.qphiFrac, QPhi.eqv, QPhi.sub, QPhi.add, QPhi.neg, QPhi.ofNat, QPhi.ofInt, Int.natCast_mul]
      exact And.intro (by grind) (by grind)
    exact QPhi.eqv_trans ha hb
  have hfr := qphiFrac_of_eqv_add_ofInt hdecomp h0 h1
  exact (QPhi.lt_congr (QPhi.eqv_symm hfr) (QPhi.eqv_refl s)).mp hsub_lt

-- Helper: shifting `i` by `+ F_{2q+1}` increases `{i * phi}` by `phi^(-(2q+1))` when `{i * phi} + phi^(-(2q+1)) < 1`.
private theorem frac_add_fib_odd_gt (i q : Nat)
    (hlt : QPhi.lt (QPhi.add (QPhi.qphiFrac (QPhi.scaleNat i QPhi.phi)) (QPhi.phiInvPow (2 * q + 1))) (QPhi.ofInt 1)) :
    QPhi.lt (QPhi.qphiFrac (QPhi.scaleNat i QPhi.phi))
      (QPhi.qphiFrac (QPhi.scaleNat (i + fib (2 * q + 1)) QPhi.phi)) := by
  let s := QPhi.qphiFrac (QPhi.scaleNat i QPhi.phi)
  let eps := QPhi.phiInvPow (2 * q + 1)
  have heps_pos : QPhi.lt (QPhi.ofInt 0) eps := QPhi.phiInvPow_pos (2 * q + 1)
  have hgt : QPhi.lt s (QPhi.add s eps) :=
    (QPhi.lt_congr (QPhi.add_zero s) (QPhi.eqv_refl _)).mp (QPhi.add_lt_add_left heps_pos s)
  have h0 : QPhi.le (QPhi.ofInt 0) (QPhi.add s eps) :=
    QPhi.le_trans (QPhi.qphiFrac_nonneg _) (QPhi.le_of_lt hgt)
  have hfib : QPhi.eqv (QPhi.scaleNat (fib (2 * q + 1)) QPhi.phi)
      (QPhi.add (QPhi.ofNat (fib (2 * q + 2))) eps) := by
    have h0' := QPhi.eqv_trans (QPhi.scaleNat_eqv_mul _ _)
      (QPhi.eqv_trans (fib_mul_phi_eq (2 * q + 1))
        (QPhi.sub_congr (QPhi.eqv_refl _) (QPhi.negPhiInvPow_odd q)))
    exact QPhi.eqv_trans h0' (QPhi.add_congr (QPhi.eqv_refl _) (QPhi.neg_neg eps))
  have hdecomp : QPhi.eqv (QPhi.scaleNat (i + fib (2 * q + 1)) QPhi.phi)
      (QPhi.add (QPhi.add s eps)
        (QPhi.ofInt (QPhi.qphiFloor (QPhi.scaleNat i QPhi.phi) + ((fib (2 * q + 2) : Nat) : Int)))) := by
    have ha := QPhi.eqv_trans (scaleNat_add_phi_eqv i (fib (2 * q + 1)))
      (QPhi.add_congr (QPhi.eqv_refl _) hfib)
    have hb : QPhi.eqv
        (QPhi.add (QPhi.scaleNat i QPhi.phi) (QPhi.add (QPhi.ofNat (fib (2 * q + 2))) eps))
        (QPhi.add (QPhi.add s eps)
          (QPhi.ofInt (QPhi.qphiFloor (QPhi.scaleNat i QPhi.phi) + ((fib (2 * q + 2) : Nat) : Int)))) := by
      simp only [s, QPhi.qphiFrac, QPhi.eqv, QPhi.sub, QPhi.add, QPhi.neg, QPhi.ofNat, QPhi.ofInt, Int.natCast_mul]
      exact And.intro (by grind) (by grind)
    exact QPhi.eqv_trans ha hb
  have hfr := qphiFrac_of_eqv_add_ofInt hdecomp h0 hlt
  exact (QPhi.lt_congr (QPhi.eqv_refl s) (QPhi.eqv_symm hfr)).mp hgt

-- Helper: shifting `i` by `- F_{2q}` increases `{i * phi}` by `phi^(-2q)` when `{i * phi} + phi^(-2q) < 1`.
private theorem frac_sub_fib_even_gt (i q : Nat) (hle : fib (2 * q) <= i)
    (hlt : QPhi.lt (QPhi.add (QPhi.qphiFrac (QPhi.scaleNat i QPhi.phi)) (QPhi.phiInvPow (2 * q))) (QPhi.ofInt 1)) :
    QPhi.lt (QPhi.qphiFrac (QPhi.scaleNat i QPhi.phi))
      (QPhi.qphiFrac (QPhi.scaleNat (i - fib (2 * q)) QPhi.phi)) := by
  let s := QPhi.qphiFrac (QPhi.scaleNat i QPhi.phi)
  let eps := QPhi.phiInvPow (2 * q)
  have heps_pos : QPhi.lt (QPhi.ofInt 0) eps := QPhi.phiInvPow_pos (2 * q)
  have hgt : QPhi.lt s (QPhi.add s eps) :=
    (QPhi.lt_congr (QPhi.add_zero s) (QPhi.eqv_refl _)).mp (QPhi.add_lt_add_left heps_pos s)
  have h0 : QPhi.le (QPhi.ofInt 0) (QPhi.add s eps) :=
    QPhi.le_trans (QPhi.qphiFrac_nonneg _) (QPhi.le_of_lt hgt)
  have hfib : QPhi.eqv (QPhi.scaleNat (fib (2 * q)) QPhi.phi)
      (QPhi.sub (QPhi.ofNat (fib (2 * q + 1))) eps) :=
    QPhi.eqv_trans (QPhi.scaleNat_eqv_mul _ _)
      (QPhi.eqv_trans (fib_mul_phi_eq (2 * q))
        (QPhi.sub_congr (QPhi.eqv_refl _) (QPhi.negPhiInvPow_even q)))
  have hsub_scale : QPhi.eqv (QPhi.scaleNat (i - fib (2 * q)) QPhi.phi)
      (QPhi.sub (QPhi.scaleNat i QPhi.phi) (QPhi.scaleNat (fib (2 * q)) QPhi.phi)) := by
    have hcast : (((i - fib (2 * q) : Nat) : Int)) = (i : Int) - ((fib (2 * q) : Nat) : Int) := by omega
    simp only [QPhi.eqv, QPhi.sub, QPhi.add, QPhi.neg, QPhi.scaleNat, QPhi.scaleInt, QPhi.phi, hcast, Int.natCast_mul]
    exact And.intro (by grind) (by grind)
  have hdecomp : QPhi.eqv (QPhi.scaleNat (i - fib (2 * q)) QPhi.phi)
      (QPhi.add (QPhi.add s eps)
        (QPhi.ofInt (QPhi.qphiFloor (QPhi.scaleNat i QPhi.phi) - ((fib (2 * q + 1) : Nat) : Int)))) := by
    have ha := QPhi.eqv_trans hsub_scale (QPhi.sub_congr (QPhi.eqv_refl _) hfib)
    have hb : QPhi.eqv
        (QPhi.sub (QPhi.scaleNat i QPhi.phi) (QPhi.sub (QPhi.ofNat (fib (2 * q + 1))) eps))
        (QPhi.add (QPhi.add s eps)
          (QPhi.ofInt (QPhi.qphiFloor (QPhi.scaleNat i QPhi.phi) - ((fib (2 * q + 1) : Nat) : Int)))) := by
      simp only [s, QPhi.qphiFrac, QPhi.eqv, QPhi.sub, QPhi.add, QPhi.neg, QPhi.ofNat, QPhi.ofInt, Int.natCast_mul]
      exact And.intro (by grind) (by grind)
    exact QPhi.eqv_trans ha hb
  have hfr := qphiFrac_of_eqv_add_ofInt hdecomp h0 hlt
  exact (QPhi.lt_congr (QPhi.eqv_refl s) (QPhi.eqv_symm hfr)).mp hgt

/-- **Proposition 16 (Garg 2021, repaired for all `n >= 1`):**
For every `n >= 1`, `l >= 1`, and index `x`, if
`phi^(-n + 1) <= min({l * 2 * F_n * phi}, 1 - {l * 2 * F_n * phi})`, then the length-`2 * F_n`
blocks of `fibWord` starting at `x` and `x + l * 2 * F_n` are distinct. -/
theorem proposition16_fib_block_distinct (n l x : Nat) (hn : 1 <= n) (hl : 1 <= l)
    (hmin : QPhi.le (QPhi.phiInvPow (n - 1))
      (QPhi.min (QPhi.qphiFrac (QPhi.scaleNat (l * (2 * fib n)) QPhi.phi))
        (QPhi.sub (QPhi.ofInt 1) (QPhi.qphiFrac (QPhi.scaleNat (l * (2 * fib n)) QPhi.phi))))) :
    Ne (factor fibWord x (2 * fib n)) (factor fibWord (x + l * (2 * fib n)) (2 * fib n)) := by
  by_cases hn2 : n <= 2
  . exact False.elim (prop16_hyp_false_of_le_two hn hn2 _ hmin)
  . have hn3 : 3 <= n := by omega
    intro hfac
    let shift := l * (2 * fib n)
    have hfn_pos : 0 < fib n := fib_pos n hn
    have hshift_pos : 1 <= shift := by
      have : 1 <= 2 * fib n := by omega
      exact Nat.mul_le_mul hl this
    let delta := QPhi.qphiFrac (QPhi.scaleNat shift QPhi.phi)
    let thr := QPhi.sub (QPhi.ofInt 1) delta
    have hle_delta : QPhi.le (QPhi.phiInvPow (n - 1)) delta :=
      QPhi.le_trans hmin (QPhi.min_le_left _ _)
    have hle_thr : QPhi.le (QPhi.phiInvPow (n - 1)) thr :=
      QPhi.le_trans hmin (QPhi.min_le_right _ _)
    have hpw : forall t, t < 2 * fib n -> fibWord (x + t) = fibWord (x + t + shift) := by
      intro t ht
      have h1 := (factor_eq_iff fibWord x (x + shift) (2 * fib n)).mp hfac t ht
      have hidx : x + shift + t = x + t + shift := by omega
      rw [hidx] at h1
      exact h1
    let f : Nat -> QPhi := fun t => QPhi.qphiFrac (QPhi.scaleNat (x + 1 + t) QPhi.phi)
    have hsame : forall t, t <= 2 * fib n -> (QPhi.lt (f t) thr <-> QPhi.lt (f 0) thr) := by
      intro t
      induction t with
      | zero => intro _; exact Iff.rfl
      | succ t ih =>
        intro ht
        have hstep := same_wrap_side_of_fibWord_eq (i := x + t) (shift := shift) hshift_pos (hpw t (by omega))
        have hi1 : x + 1 + (t + 1) = x + t + 2 := by omega
        have hi0 : x + 1 + t = x + t + 1 := by omega
        have hiff : QPhi.lt (f (t + 1)) thr <-> QPhi.lt (f t) thr := by
          simp only [f, hi1, hi0]
          exact hstep.symm
        exact Iff.trans hiff (ih (by omega))
    have hfm_le : fib (n - 1) <= fib n := fib_mono (by omega)
    rcases QPhi.lt_trichotomy (f 0) thr with h0_lt | h0_eq | h0_gt
    . -- No-wrap case: every `t <= 2 * F_n` satisfies `f t < 1 - delta`.
      cases exists_max_qphi f (2 * fib n) with
      | intro t0 ht0 =>
        have ht0_lt : QPhi.lt (f t0) thr := (hsame t0 ht0.1).mpr h0_lt
        have hadd_lt1 : forall k, n - 1 <= k -> QPhi.lt (QPhi.add (f t0) (QPhi.phiInvPow k)) (QPhi.ofInt 1) := by
          intro k hk
          have h1 : QPhi.lt (QPhi.add (f t0) (QPhi.phiInvPow k)) (QPhi.add thr delta) :=
            QPhi.lt_of_lt_of_le (QPhi.add_lt_add_right ht0_lt (QPhi.phiInvPow k))
              (QPhi.add_le_add_left (QPhi.le_trans (phiInvPow_le_of_ge hk) hle_delta) thr)
          have hr : QPhi.eqv (QPhi.add thr delta) (QPhi.ofInt 1) := by
            simp only [thr, QPhi.eqv, QPhi.sub, QPhi.add, QPhi.neg, QPhi.ofInt, Int.natCast_mul]
            exact And.intro (by grind) (by grind)
          exact (QPhi.lt_congr (QPhi.eqv_refl _) hr).mp h1
        by_cases hhalf : t0 <= fib n
        . -- Shift right by `+ F_k` with `k in {n, n - 1}` odd.
          by_cases hpar : n % 2 = 1
          . let q := n / 2
            have hnq : n = 2 * q + 1 := by omega
            have hstep : QPhi.lt (f t0) (f (t0 + fib n)) := by
              have hidx : x + 1 + (t0 + fib n) = (x + 1 + t0) + fib (2 * q + 1) := by rw [<- hnq]; omega
              simp only [f, hidx]
              have hlt1 := hadd_lt1 (2 * q + 1) (by omega)
              exact frac_add_fib_odd_gt (x + 1 + t0) q hlt1
            exact QPhi.lt_irrefl _ (QPhi.lt_of_lt_of_le hstep (ht0.2 (t0 + fib n) (by omega)))
          . let q := (n - 1) / 2
            have hnq : n - 1 = 2 * q + 1 := by omega
            have hstep : QPhi.lt (f t0) (f (t0 + fib (n - 1))) := by
              have hidx : x + 1 + (t0 + fib (n - 1)) = (x + 1 + t0) + fib (2 * q + 1) := by rw [<- hnq]; omega
              simp only [f, hidx]
              have hlt1 := hadd_lt1 (2 * q + 1) (by omega)
              exact frac_add_fib_odd_gt (x + 1 + t0) q hlt1
            exact QPhi.lt_irrefl _ (QPhi.lt_of_lt_of_le hstep (ht0.2 (t0 + fib (n - 1)) (by omega)))
        . -- Shift left by `- F_k` with `k in {n, n - 1}` even.
          by_cases hpar : n % 2 = 0
          . let q := n / 2
            have hnq : n = 2 * q := by omega
            have hstep : QPhi.lt (f t0) (f (t0 - fib n)) := by
              have hidx : x + 1 + (t0 - fib n) = (x + 1 + t0) - fib (2 * q) := by rw [<- hnq]; omega
              simp only [f, hidx]
              have hlt1 := hadd_lt1 (2 * q) (by omega)
              exact frac_sub_fib_even_gt (x + 1 + t0) q (by rw [<- hnq]; omega) hlt1
            exact QPhi.lt_irrefl _ (QPhi.lt_of_lt_of_le hstep (ht0.2 (t0 - fib n) (by omega)))
          . let q := (n - 1) / 2
            have hnq : n - 1 = 2 * q := by omega
            have hstep : QPhi.lt (f t0) (f (t0 - fib (n - 1))) := by
              have hidx : x + 1 + (t0 - fib (n - 1)) = (x + 1 + t0) - fib (2 * q) := by rw [<- hnq]; omega
              simp only [f, hidx]
              have hlt1 := hadd_lt1 (2 * q) (by omega)
              exact frac_sub_fib_even_gt (x + 1 + t0) q (by rw [<- hnq]; omega) hlt1
            exact QPhi.lt_irrefl _ (QPhi.lt_of_lt_of_le hstep (ht0.2 (t0 - fib (n - 1)) (by omega)))
    . exact frac_ne_one_sub_frac (i := x + 1 + 0) (shift := shift) (by omega) h0_eq
    . -- All-wrap case: every `t <= 2 * F_n` satisfies `1 - delta < f t`.
      cases exists_min_qphi f (2 * fib n) with
      | intro t0 ht0 =>
        have ht0_gt : QPhi.lt thr (f t0) := by
          have hnot_lt : Not (QPhi.lt (f t0) thr) := fun h => QPhi.lt_asymm h0_gt ((hsame t0 ht0.1).mp h)
          have hge := (QPhi.not_lt_iff_le _ _).mp hnot_lt
          cases hge with
          | inl hlt => exact hlt
          | inr heq => exact absurd (QPhi.eqv_symm heq) (frac_ne_one_sub_frac (by omega))
        have hge_eps : forall k, n - 1 <= k -> QPhi.le (QPhi.phiInvPow k) (f t0) := fun k hk =>
          QPhi.le_of_lt (QPhi.lt_of_le_of_lt (QPhi.le_trans (phiInvPow_le_of_ge hk) hle_thr) ht0_gt)
        by_cases hhalf : t0 <= fib n
        . -- Shift right by `+ F_k` with `k in {n, n - 1}` even.
          by_cases hpar : n % 2 = 0
          . let q := n / 2
            have hnq : n = 2 * q := by omega
            have hstep : QPhi.lt (f (t0 + fib n)) (f t0) := by
              have hidx : x + 1 + (t0 + fib n) = (x + 1 + t0) + fib (2 * q) := by rw [<- hnq]; omega
              simp only [f, hidx]
              exact frac_add_fib_even_lt (x + 1 + t0) q (hge_eps (2 * q) (by omega))
            exact QPhi.lt_irrefl _ (QPhi.lt_of_le_of_lt (ht0.2 (t0 + fib n) (by omega)) hstep)
          . let q := (n - 1) / 2
            have hnq : n - 1 = 2 * q := by omega
            have hstep : QPhi.lt (f (t0 + fib (n - 1))) (f t0) := by
              have hidx : x + 1 + (t0 + fib (n - 1)) = (x + 1 + t0) + fib (2 * q) := by rw [<- hnq]; omega
              simp only [f, hidx]
              exact frac_add_fib_even_lt (x + 1 + t0) q (hge_eps (2 * q) (by omega))
            exact QPhi.lt_irrefl _ (QPhi.lt_of_le_of_lt (ht0.2 (t0 + fib (n - 1)) (by omega)) hstep)
        . -- Shift left by `- F_k` with `k in {n, n - 1}` odd.
          by_cases hpar : n % 2 = 1
          . let q := n / 2
            have hnq : n = 2 * q + 1 := by omega
            have hstep : QPhi.lt (f (t0 - fib n)) (f t0) := by
              have hidx : x + 1 + (t0 - fib n) = (x + 1 + t0) - fib (2 * q + 1) := by rw [<- hnq]; omega
              simp only [f, hidx]
              exact frac_sub_fib_odd_lt (x + 1 + t0) q (by rw [<- hnq]; omega) (hge_eps (2 * q + 1) (by omega))
            exact QPhi.lt_irrefl _ (QPhi.lt_of_le_of_lt (ht0.2 (t0 - fib n) (by omega)) hstep)
          . let q := (n - 1) / 2
            have hnq : n - 1 = 2 * q + 1 := by omega
            have hstep : QPhi.lt (f (t0 - fib (n - 1))) (f t0) := by
              have hidx : x + 1 + (t0 - fib (n - 1)) = (x + 1 + t0) - fib (2 * q + 1) := by rw [<- hnq]; omega
              simp only [f, hidx]
              exact frac_sub_fib_odd_lt (x + 1 + t0) q (by rw [<- hnq]; omega) (hge_eps (2 * q + 1) (by omega))
            exact QPhi.lt_irrefl _ (QPhi.lt_of_le_of_lt (ht0.2 (t0 - fib (n - 1)) (by omega)) hstep)

/-! ## Section 2: Exact Lucas Floor Formulas and Repaired Proposition 17 -/

/-- Exact antipower count `k_n = floor(F_n * sqrt(5) / 2)` from Proposition 17. -/
def fibAntipowerCount (n : Nat) : Nat :=
  (QPhi.qphiFloor (QPhi.div2 (QPhi.mul (QPhi.ofNat (fib n)) QPhi.sqrt5))).toNat

-- Helper: `qphiFloor (L_n / 2 - eps)` and `qphiFloor (L_n / 2 - eps / 2)` agree whenever `|eps| < 1/2`.
-- Specifically, compute exact floors of `F_n * sqrt(5) / 2` and `phi^n / 2` in terms of `L_n / 2`.
private theorem qphiFloor_fib_and_phiPow_div2 {n : Nat} (hn : 2 <= n) :
    let X := QPhi.div2 (QPhi.mul (QPhi.ofNat (fib n)) QPhi.sqrt5)
    let P := QPhi.div2 (QPhi.phiPow n)
    QPhi.qphiFloor P = QPhi.qphiFloor X /\
    (n % 2 = 0 ->
      (lucas n % 2 = 0 -> QPhi.qphiFloor X = ((lucas n / 2 : Nat) : Int) - 1) /\
      (lucas n % 2 = 1 -> QPhi.qphiFloor X = ((lucas n / 2 : Nat) : Int))) := by
  intro X P
  have hX_luc : QPhi.eqv X (QPhi.sub (QPhi.div2 (QPhi.ofNat (lucas n))) (QPhi.negPhiInvPow n)) :=
    fib_mul_sqrt5_div2_eq_lucas n
  have hP_luc : QPhi.eqv P (QPhi.sub (QPhi.div2 (QPhi.ofNat (lucas n))) (QPhi.div2 (QPhi.negPhiInvPow n))) := by
    have h1 := phiPow_div2_eq_fib_mul_sqrt5_div2 n
    have h2 := QPhi.add_congr hX_luc (QPhi.eqv_refl (QPhi.div2 (QPhi.negPhiInvPow n)))
    have h3 : QPhi.eqv
        (QPhi.add (QPhi.sub (QPhi.div2 (QPhi.ofNat (lucas n))) (QPhi.negPhiInvPow n))
          (QPhi.div2 (QPhi.negPhiInvPow n)))
        (QPhi.sub (QPhi.div2 (QPhi.ofNat (lucas n))) (QPhi.div2 (QPhi.negPhiInvPow n))) := by
      simp only [QPhi.eqv, QPhi.div2, QPhi.sub, QPhi.add, QPhi.neg, Int.natCast_mul]
      exact And.intro (by grind) (by grind)
    exact QPhi.eqv_trans h1 (QPhi.eqv_trans h2 h3)
  let eps := QPhi.phiInvPow n
  have heps_pos : QPhi.lt (QPhi.ofInt 0) eps := QPhi.phiInvPow_pos n
  have heps_lt_half : QPhi.lt eps (QPhi.ofRat 1 2 Nat.zero_lt_two) := phiInvPow_lt_half hn
  have hhalf_pos : QPhi.lt (QPhi.ofInt 0) (QPhi.div2 eps) := by
    have h := QPhi.mul_pos heps_pos (by decide : QPhi.lt (QPhi.ofInt 0) (QPhi.ofRat 1 2 Nat.zero_lt_two))
    exact (QPhi.lt_congr (QPhi.eqv_refl _) (QPhi.eqv_symm (QPhi.div2_eqv_mul_half eps))).mp h
  have hhalf_lt_eps : QPhi.lt (QPhi.div2 eps) eps := by
    have h1 := QPhi.mul_lt_mul_of_pos_left heps_pos
      (by decide : QPhi.lt (QPhi.ofRat 1 2 Nat.zero_lt_two) (QPhi.ofInt 1))
    exact (QPhi.lt_congr (QPhi.eqv_symm (QPhi.div2_eqv_mul_half eps)) (QPhi.mul_one eps)).mp h1
  have hhalf_lt_half : QPhi.lt (QPhi.div2 eps) (QPhi.ofRat 1 2 Nat.zero_lt_two) :=
    QPhi.lt_trans hhalf_lt_eps heps_lt_half
  have hhalf_lt1 : QPhi.lt (QPhi.ofRat 1 2 Nat.zero_lt_two) (QPhi.ofInt 1) := by decide
  have heps_lt1 : QPhi.lt eps (QPhi.ofInt 1) := QPhi.lt_trans heps_lt_half hhalf_lt1
  have hhalf_lt1' : QPhi.lt (QPhi.div2 eps) (QPhi.ofInt 1) := QPhi.lt_trans hhalf_lt_half hhalf_lt1
  let q : Nat := lucas n / 2
  by_cases hL : lucas n % 2 = 0
  . have hL_eq : QPhi.eqv (QPhi.div2 (QPhi.ofNat (lucas n))) (QPhi.ofInt (q : Int)) := by
      have h2q : lucas n = 2 * q := by omega
      simp only [QPhi.eqv, QPhi.div2, QPhi.ofNat, QPhi.ofInt, h2q, Int.natCast_mul]
      exact And.intro (by grind) (by grind)
    by_cases hpar : n % 2 = 0
    . let r := n / 2
      have hnr : n = 2 * r := by omega
      have hneg : QPhi.eqv (QPhi.negPhiInvPow n) eps := by
        change QPhi.eqv (QPhi.negPhiInvPow n) (QPhi.phiInvPow n)
        rw [hnr]; exact QPhi.negPhiInvPow_even r
      have hX_eq : QPhi.eqv X (QPhi.sub (QPhi.ofInt (q : Int)) eps) :=
        QPhi.eqv_trans hX_luc (QPhi.sub_congr hL_eq hneg)
      have hP_eq : QPhi.eqv P (QPhi.sub (QPhi.ofInt (q : Int)) (QPhi.div2 eps)) :=
        QPhi.eqv_trans hP_luc (QPhi.sub_congr hL_eq (QPhi.div2_congr hneg))
      have hfl_sub : forall d : QPhi, QPhi.lt (QPhi.ofInt 0) d -> QPhi.lt d (QPhi.ofInt 1) ->
          QPhi.qphiFloor (QPhi.sub (QPhi.ofInt (q : Int)) d) = (q : Int) - 1 := by
        intro d hd0 hd1
        apply QPhi.qphiFloor_eq_of_bounds
        . have h1 := QPhi.add_lt_add_left (QPhi.neg_lt_neg_iff.mpr hd1) (QPhi.ofInt (q : Int))
          have hl : QPhi.eqv (QPhi.add (QPhi.ofInt (q : Int)) (QPhi.neg (QPhi.ofInt 1)))
              (QPhi.ofInt ((q : Int) - 1)) := by
            simp only [QPhi.eqv, QPhi.add, QPhi.neg, QPhi.ofInt]; exact And.intro (by grind) (by grind)
          exact QPhi.le_of_lt ((QPhi.lt_congr hl (QPhi.eqv_refl _)).mp h1)
        . have h1 := QPhi.add_lt_add_left (QPhi.neg_lt_neg_iff.mpr hd0) (QPhi.ofInt (q : Int))
          have hr : QPhi.eqv (QPhi.add (QPhi.ofInt (q : Int)) (QPhi.neg (QPhi.ofInt 0)))
              (QPhi.ofInt ((q : Int) - 1 + 1)) := by
            simp only [QPhi.eqv, QPhi.add, QPhi.neg, QPhi.ofInt]; exact And.intro (by grind) (by grind)
          exact (QPhi.lt_congr (QPhi.eqv_refl _) hr).mp h1
      have hflX : QPhi.qphiFloor X = (q : Int) - 1 := by
        rw [QPhi.qphiFloor_congr hX_eq]; exact hfl_sub eps heps_pos heps_lt1
      have hflP : QPhi.qphiFloor P = (q : Int) - 1 := by
        rw [QPhi.qphiFloor_congr hP_eq]; exact hfl_sub (QPhi.div2 eps) hhalf_pos hhalf_lt1'
      refine And.intro (by rw [hflP, hflX]) ?_
      intro _
      exact And.intro (fun _ => hflX) (fun h1 => by omega)
    . let r := n / 2
      have hnr : n = 2 * r + 1 := by omega
      have hneg : QPhi.eqv (QPhi.negPhiInvPow n) (QPhi.neg eps) := by
        change QPhi.eqv (QPhi.negPhiInvPow n) (QPhi.neg (QPhi.phiInvPow n))
        rw [hnr]; exact QPhi.negPhiInvPow_odd r
      have hX_eq : QPhi.eqv X (QPhi.add (QPhi.ofInt (q : Int)) eps) :=
        QPhi.eqv_trans hX_luc (QPhi.eqv_trans (QPhi.sub_congr hL_eq hneg)
          (QPhi.add_congr (QPhi.eqv_refl _) (QPhi.neg_neg eps)))
      have hP_eq : QPhi.eqv P (QPhi.add (QPhi.ofInt (q : Int)) (QPhi.div2 eps)) := by
        have h1 : QPhi.eqv (QPhi.neg (QPhi.div2 (QPhi.neg eps))) (QPhi.div2 eps) := by
          simp only [QPhi.eqv, QPhi.div2, QPhi.neg]; exact And.intro (by grind) (by grind)
        exact QPhi.eqv_trans hP_luc (QPhi.eqv_trans (QPhi.sub_congr hL_eq (QPhi.div2_congr hneg))
          (QPhi.add_congr (QPhi.eqv_refl _) h1))
      have hfl_add : forall d : QPhi, QPhi.lt (QPhi.ofInt 0) d -> QPhi.lt d (QPhi.ofInt 1) ->
          QPhi.qphiFloor (QPhi.add (QPhi.ofInt (q : Int)) d) = (q : Int) := by
        intro d hd0 hd1
        apply QPhi.qphiFloor_eq_of_bounds
        . exact QPhi.le_of_lt ((QPhi.lt_congr (QPhi.add_zero _) (QPhi.eqv_refl _)).mp
            (QPhi.add_lt_add_left hd0 (QPhi.ofInt (q : Int))))
        . exact (QPhi.lt_congr (QPhi.eqv_refl _) (QPhi.eqv_symm (QPhi.ofInt_add (q : Int) 1))).mp
            (QPhi.add_lt_add_left hd1 (QPhi.ofInt (q : Int)))
      have hflX : QPhi.qphiFloor X = (q : Int) := by
        rw [QPhi.qphiFloor_congr hX_eq]; exact hfl_add eps heps_pos heps_lt1
      have hflP : QPhi.qphiFloor P = (q : Int) := by
        rw [QPhi.qphiFloor_congr hP_eq]; exact hfl_add (QPhi.div2 eps) hhalf_pos hhalf_lt1'
      refine And.intro (by rw [hflP, hflX]) ?_
      intro hev; omega
  . have hL_odd : lucas n % 2 = 1 := by omega
    have hL_eq : QPhi.eqv (QPhi.div2 (QPhi.ofNat (lucas n)))
        (QPhi.add (QPhi.ofInt (q : Int)) (QPhi.ofRat 1 2 (by omega))) := by
      have h2q : lucas n = 2 * q + 1 := by omega
      simp only [QPhi.eqv, QPhi.div2, QPhi.add, QPhi.ofNat, QPhi.ofInt, QPhi.ofRat, h2q, Int.natCast_mul]
      exact And.intro (by grind) (by grind)
    have hfl_half_sub : forall d : QPhi, QPhi.lt (QPhi.ofInt 0) d ->
        QPhi.lt d (QPhi.ofRat 1 2 (by omega)) ->
        QPhi.qphiFloor (QPhi.sub (QPhi.add (QPhi.ofInt (q : Int)) (QPhi.ofRat 1 2 (by omega))) d) = (q : Int) := by
      intro d hd0 hdh
      apply QPhi.qphiFloor_eq_of_bounds
      . have h1 := QPhi.add_lt_add_left (QPhi.neg_lt_neg_iff.mpr hdh)
            (QPhi.add (QPhi.ofInt (q : Int)) (QPhi.ofRat 1 2 (by omega)))
        have hl : QPhi.eqv (QPhi.add (QPhi.add (QPhi.ofInt (q : Int)) (QPhi.ofRat 1 2 (by omega)))
            (QPhi.neg (QPhi.ofRat 1 2 (by omega)))) (QPhi.ofInt (q : Int)) := by
          simp only [QPhi.eqv, QPhi.add, QPhi.neg, QPhi.ofInt, QPhi.ofRat]; exact And.intro (by grind) (by grind)
        exact QPhi.le_of_lt ((QPhi.lt_congr hl (QPhi.eqv_refl _)).mp h1)
      . have h1 := QPhi.add_lt_add_left (QPhi.neg_lt_neg_iff.mpr hd0)
            (QPhi.add (QPhi.ofInt (q : Int)) (QPhi.ofRat 1 2 (by omega)))
        have h2 : QPhi.lt (QPhi.add (QPhi.add (QPhi.ofInt (q : Int)) (QPhi.ofRat 1 2 (by omega)))
            (QPhi.neg (QPhi.ofInt 0))) (QPhi.ofInt ((q : Int) + 1)) := by
          have ha := QPhi.add_lt_add_left hhalf_lt1 (QPhi.ofInt (q : Int))
          have hl : QPhi.eqv (QPhi.add (QPhi.add (QPhi.ofInt (q : Int)) (QPhi.ofRat 1 2 (by omega)))
              (QPhi.neg (QPhi.ofInt 0))) (QPhi.add (QPhi.ofInt (q : Int)) (QPhi.ofRat 1 2 (by omega))) := by
            simp only [QPhi.eqv, QPhi.add, QPhi.neg, QPhi.ofInt, QPhi.ofRat]; exact And.intro (by grind) (by grind)
          exact (QPhi.lt_congr (QPhi.eqv_symm hl) (QPhi.eqv_symm (QPhi.ofInt_add (q : Int) 1))).mp ha
        exact QPhi.lt_trans h1 h2
    have hfl_half_add : forall d : QPhi, QPhi.lt (QPhi.ofInt 0) d ->
        QPhi.lt d (QPhi.ofRat 1 2 Nat.zero_lt_two) ->
        QPhi.qphiFloor (QPhi.add (QPhi.add (QPhi.ofInt (q : Int)) (QPhi.ofRat 1 2 Nat.zero_lt_two)) d) = (q : Int) := by
      intro d hd0 hdh
      apply QPhi.qphiFloor_eq_of_bounds
      . have h0_lt : QPhi.lt (QPhi.ofInt 0) (QPhi.add (QPhi.ofRat 1 2 Nat.zero_lt_two) d) :=
          QPhi.lt_trans (by decide : QPhi.lt (QPhi.ofInt 0) (QPhi.ofRat 1 2 Nat.zero_lt_two))
            ((QPhi.lt_congr (QPhi.add_zero _) (QPhi.eqv_refl _)).mp (QPhi.add_lt_add_left hd0 _))
        have h1 := QPhi.add_lt_add_left h0_lt (QPhi.ofInt (q : Int))
        exact QPhi.le_of_lt ((QPhi.lt_congr (QPhi.add_zero _) (QPhi.eqv_symm (QPhi.add_assoc _ _ _))).mp h1)
      . have h1 := QPhi.add_lt_add_left hdh (QPhi.add (QPhi.ofInt (q : Int)) (QPhi.ofRat 1 2 Nat.zero_lt_two))
        have hr : QPhi.eqv (QPhi.add (QPhi.add (QPhi.ofInt (q : Int)) (QPhi.ofRat 1 2 Nat.zero_lt_two))
            (QPhi.ofRat 1 2 Nat.zero_lt_two)) (QPhi.ofInt ((q : Int) + 1)) := by
          simp only [QPhi.eqv, QPhi.add, QPhi.ofInt, QPhi.ofRat]; exact And.intro (by grind) (by grind)
        exact (QPhi.lt_congr (QPhi.eqv_refl _) hr).mp h1
    by_cases hpar : n % 2 = 0
    . let r := n / 2
      have hnr : n = 2 * r := by omega
      have hneg : QPhi.eqv (QPhi.negPhiInvPow n) eps := by
        change QPhi.eqv (QPhi.negPhiInvPow n) (QPhi.phiInvPow n)
        rw [hnr]; exact QPhi.negPhiInvPow_even r
      have hX_eq := QPhi.eqv_trans hX_luc (QPhi.sub_congr hL_eq hneg)
      have hP_eq := QPhi.eqv_trans hP_luc (QPhi.sub_congr hL_eq (QPhi.div2_congr hneg))
      have hflX : QPhi.qphiFloor X = (q : Int) := by
        rw [QPhi.qphiFloor_congr hX_eq]; exact hfl_half_sub eps heps_pos heps_lt_half
      have hflP : QPhi.qphiFloor P = (q : Int) := by
        rw [QPhi.qphiFloor_congr hP_eq]; exact hfl_half_sub (QPhi.div2 eps) hhalf_pos hhalf_lt_half
      refine And.intro (by rw [hflP, hflX]) ?_
      intro _
      exact And.intro (fun h0 => by omega) (fun _ => hflX)
    . let r := n / 2
      have hnr : n = 2 * r + 1 := by omega
      have hneg : QPhi.eqv (QPhi.negPhiInvPow n) (QPhi.neg eps) := by
        change QPhi.eqv (QPhi.negPhiInvPow n) (QPhi.neg (QPhi.phiInvPow n))
        rw [hnr]; exact QPhi.negPhiInvPow_odd r
      have hX_eq := QPhi.eqv_trans hX_luc (QPhi.eqv_trans (QPhi.sub_congr hL_eq hneg)
        (QPhi.add_congr (QPhi.eqv_refl _) (QPhi.neg_neg eps)))
      have hP_eq : QPhi.eqv P (QPhi.add (QPhi.add (QPhi.ofInt (q : Int)) (QPhi.ofRat 1 2 (by omega)))
          (QPhi.div2 eps)) := by
        have h1 : QPhi.eqv (QPhi.neg (QPhi.div2 (QPhi.neg eps))) (QPhi.div2 eps) := by
          simp only [QPhi.eqv, QPhi.div2, QPhi.neg]; exact And.intro (by grind) (by grind)
        exact QPhi.eqv_trans hP_luc (QPhi.eqv_trans (QPhi.sub_congr hL_eq (QPhi.div2_congr hneg))
          (QPhi.add_congr (QPhi.eqv_refl _) h1))
      have hflX : QPhi.qphiFloor X = (q : Int) := by
        rw [QPhi.qphiFloor_congr hX_eq]; exact hfl_half_add eps heps_pos heps_lt_half
      have hflP : QPhi.qphiFloor P = (q : Int) := by
        rw [QPhi.qphiFloor_congr hP_eq]; exact hfl_half_add (QPhi.div2 eps) hhalf_pos hhalf_lt_half
      refine And.intro (by rw [hflP, hflX]) ?_
      intro hev; omega

/-- Exact floor equality `floor(phi^n / 2) = floor(F_n * sqrt(5) / 2)` for every `n >= 2`. -/
theorem qphiFloor_phiPow_div2_eq {n : Nat} (hn : 2 <= n) :
    QPhi.qphiFloor (QPhi.div2 (QPhi.phiPow n)) =
      QPhi.qphiFloor (QPhi.div2 (QPhi.mul (QPhi.ofNat (fib n)) QPhi.sqrt5)) :=
  (qphiFloor_fib_and_phiPow_div2 hn).1

/-- `F_n * sqrt(5) / 2` has nonnegative floor for every `n : Nat`. -/
theorem qphiFloor_fib_sqrt5_div2_nonneg (n : Nat) :
    0 <= QPhi.qphiFloor (QPhi.div2 (QPhi.mul (QPhi.ofNat (fib n)) QPhi.sqrt5)) := by
  rw [<- QPhi.ofInt_le_iff_le_qphiFloor]
  have hfn : QPhi.le (QPhi.ofInt 0) (QPhi.ofNat (fib n)) := (QPhi.ofInt_le_iff 0 _).mpr (by omega)
  have h1 := QPhi.mul_le_mul_of_nonneg_right (QPhi.le_of_lt QPhi.sqrt5_pos) hfn
  have h0 : QPhi.eqv (QPhi.mul (QPhi.ofInt 0) QPhi.sqrt5) (QPhi.ofInt 0) :=
    QPhi.eqv_trans (QPhi.mul_comm _ _) (QPhi.mul_zero _)
  have hmul : QPhi.le (QPhi.ofInt 0) (QPhi.mul (QPhi.ofNat (fib n)) QPhi.sqrt5) :=
    (QPhi.le_congr h0 (QPhi.eqv_refl _)).mp h1
  have hhalf : QPhi.le (QPhi.ofInt 0) (QPhi.ofRat 1 2 (by omega)) := by decide
  have h2 := QPhi.mul_le_mul_of_nonneg_right hhalf hmul
  have h0' : QPhi.eqv (QPhi.mul (QPhi.ofInt 0) (QPhi.ofRat 1 2 (by omega))) (QPhi.ofInt 0) :=
    QPhi.eqv_trans (QPhi.mul_comm _ _) (QPhi.mul_zero _)
  exact (QPhi.le_congr h0' (QPhi.eqv_symm (QPhi.div2_eqv_mul_half _))).mp h2

/-- Exact growth lower bound `F_n <= fibAntipowerCount n` for all `n : Nat`. -/
theorem fib_le_fibAntipowerCount (n : Nat) : fib n <= fibAntipowerCount n := by
  have hnn := qphiFloor_fib_sqrt5_div2_nonneg n
  have hge : QPhi.le (QPhi.ofInt ((fib n : Nat) : Int))
      (QPhi.div2 (QPhi.mul (QPhi.ofNat (fib n)) QPhi.sqrt5)) := by
    have h1 : QPhi.le (QPhi.ofInt 1) (QPhi.div2 QPhi.sqrt5) := by decide
    have hfn : QPhi.le (QPhi.ofInt 0) (QPhi.ofNat (fib n)) := (QPhi.ofInt_le_iff 0 _).mpr (by omega)
    have hmul := QPhi.mul_le_mul_of_nonneg_left hfn h1
    have hr : QPhi.eqv (QPhi.mul (QPhi.ofNat (fib n)) (QPhi.div2 QPhi.sqrt5))
        (QPhi.div2 (QPhi.mul (QPhi.ofNat (fib n)) QPhi.sqrt5)) := by
      simp only [QPhi.eqv, QPhi.div2, QPhi.mul, Int.natCast_mul]
      exact And.intro (by grind) (by grind)
    exact (QPhi.le_congr (QPhi.mul_one _) hr).mp hmul
  have hfl := (QPhi.ofInt_le_iff_le_qphiFloor _ _).mp hge
  simp only [fibAntipowerCount]
  omega

-- Concrete small values of `fibAntipowerCount`.
private theorem fibAntipowerCount_zero : fibAntipowerCount 0 = 0 := by
  have h : QPhi.qphiFloor (QPhi.div2 (QPhi.mul (QPhi.ofNat (fib 0)) QPhi.sqrt5)) = 0 :=
    QPhi.qphiFloor_eq_of_bounds (by decide) (by decide)
  simp [fibAntipowerCount, h]

private theorem fibAntipowerCount_one : fibAntipowerCount 1 = 1 := by
  have h : QPhi.qphiFloor (QPhi.div2 (QPhi.mul (QPhi.ofNat (fib 1)) QPhi.sqrt5)) = 1 :=
    QPhi.qphiFloor_eq_of_bounds (by decide) (by decide)
  simp [fibAntipowerCount, h]

private theorem fibAntipowerCount_two : fibAntipowerCount 2 = 1 := by
  have h : QPhi.qphiFloor (QPhi.div2 (QPhi.mul (QPhi.ofNat (fib 2)) QPhi.sqrt5)) = 1 :=
    QPhi.qphiFloor_eq_of_bounds (by decide) (by decide)
  simp [fibAntipowerCount, h]

-- Helper: `phi^(-(n - 1)) < 2 * phi^(-n)` for every `n >= 1`.
private theorem phiInvPow_pred_lt_two_mul {n : Nat} (hn : 1 <= n) :
    QPhi.lt (QPhi.phiInvPow (n - 1)) (QPhi.mul (QPhi.ofInt 2) (QPhi.phiInvPow n)) := by
  have hmul : QPhi.eqv (QPhi.mul (QPhi.phiInvPow n) QPhi.phi) (QPhi.phiInvPow (n - 1)) := by
    have hrew : n - 1 + 1 = n := by omega
    have h := QPhi.phiInvPow_succ_mul_phi (n - 1)
    rw [hrew] at h
    exact h
  have hlt := QPhi.mul_lt_mul_of_pos_left (QPhi.phiInvPow_pos n) QPhi.phi_lt_two
  exact (QPhi.lt_congr hmul (QPhi.mul_comm _ _)).mp hlt

/-- **Proposition 17 (Garg 2021, repaired for all `n >= 1`):**
For every `n >= 1` and index `x : Nat`, the Fibonacci word starts at `x` with an
`floor(F_n * sqrt(5) / 2)`-antipower of block length `2 * F_n`. -/
theorem proposition17_fib_antipower (n x : Nat) (hn : 1 <= n) :
    IsKAntipowerAt fibWord x
      (QPhi.qphiFloor (QPhi.div2 (QPhi.mul (QPhi.ofNat (fib n)) QPhi.sqrt5))).toNat
      (2 * fib n) := by
  change IsKAntipowerAt fibWord x (fibAntipowerCount n) (2 * fib n)
  have hfn_pos : 0 < fib n := fib_pos n hn
  by_cases hn2 : n <= 2
  . have hcnt : fibAntipowerCount n = 1 := by
      have hcases : n = 1 \/ n = 2 := by omega
      cases hcases with
      | inl h1 => subst h1; exact fibAntipowerCount_one
      | inr h2 => subst h2; exact fibAntipowerCount_two
    rw [hcnt]
    exact isKAntipowerAt_one fibWord x (2 * fib n) (by omega)
  . have hn3 : 3 <= n := by omega
    refine And.intro (by omega) ?_
    -- Reduce distinctness of blocks `a != b` to `1 <= l < fibAntipowerCount n` via Proposition 16.
    have hdiff : forall (x' l : Nat), 1 <= l -> l < fibAntipowerCount n ->
        Ne (factor fibWord x' (2 * fib n)) (factor fibWord (x' + l * (2 * fib n)) (2 * fib n)) := by
      intro x' l hl1 hlt
      apply proposition16_fib_block_distinct n l x' hn hl1
      have hnn := qphiFloor_fib_sqrt5_div2_nonneg n
      have hfl_eq := qphiFloor_phiPow_div2_eq (n := n) (by omega)
      have hl1_le_fl : ((l + 1 : Nat) : Int) <= QPhi.qphiFloor (QPhi.div2 (QPhi.phiPow n)) := by
        simp only [fibAntipowerCount] at hlt
        omega
      have hl1_le_P : QPhi.le (QPhi.ofNat (l + 1)) (QPhi.div2 (QPhi.phiPow n)) :=
        QPhi.le_trans ((QPhi.ofInt_le_iff _ _).mpr hl1_le_fl) (QPhi.qphiFloor_spec _).1
      let step := QPhi.mul (QPhi.ofInt 2) (QPhi.phiInvPow n)
      have hstep_pos : QPhi.lt (QPhi.ofInt 0) step :=
        QPhi.mul_pos (by decide : QPhi.lt (QPhi.ofInt 0) (QPhi.ofInt 2)) (QPhi.phiInvPow_pos n)
      let alpha := QPhi.mul (QPhi.ofNat l) step
      have hprod1 : QPhi.eqv (QPhi.mul (QPhi.div2 (QPhi.phiPow n)) step) (QPhi.ofInt 1) := by
        have h1 : QPhi.eqv (QPhi.mul (QPhi.div2 (QPhi.phiPow n)) (QPhi.mul (QPhi.ofInt 2) (QPhi.phiInvPow n)))
            (QPhi.mul (QPhi.phiPow n) (QPhi.phiInvPow n)) := by
          simp only [QPhi.eqv, QPhi.div2, QPhi.mul, QPhi.ofInt, Int.natCast_mul]
          exact And.intro (by grind) (by grind)
        exact QPhi.eqv_trans h1 (QPhi.phiPow_mul_phiInvPow n)
      have hl1_mul_le1 : QPhi.le (QPhi.add alpha step) (QPhi.ofInt 1) := by
        have hm := QPhi.mul_le_mul_of_nonneg_right (QPhi.le_of_lt hstep_pos) hl1_le_P
        have hl : QPhi.eqv (QPhi.mul (QPhi.ofNat (l + 1)) step) (QPhi.add alpha step) := by
          simp only [alpha, QPhi.eqv, QPhi.add, QPhi.mul, QPhi.ofNat, QPhi.ofInt, Int.natCast_mul]
          exact And.intro (by grind) (by grind)
        exact (QPhi.le_congr hl hprod1).mp hm
      have hstep_le_alpha : QPhi.le step alpha := by
        have hm := QPhi.mul_le_mul_of_nonneg_right (QPhi.le_of_lt hstep_pos)
          ((QPhi.ofInt_le_iff 1 (l : Int)).mpr (by omega))
        exact (QPhi.le_congr (QPhi.one_mul step) (QPhi.eqv_refl alpha)).mp hm
      have hstep_le_compl : QPhi.le step (QPhi.sub (QPhi.ofInt 1) alpha) := by
        have h1 := QPhi.add_le_add_right hl1_mul_le1 (QPhi.neg alpha)
        have hl : QPhi.eqv (QPhi.add (QPhi.add alpha step) (QPhi.neg alpha)) step := by
          simp only [QPhi.eqv, QPhi.add, QPhi.neg, Int.natCast_mul]
          exact And.intro (by grind) (by grind)
        exact (QPhi.le_congr hl (QPhi.eqv_refl _)).mp h1
      have halpha_pos : QPhi.lt (QPhi.ofInt 0) alpha := QPhi.lt_of_lt_of_le hstep_pos hstep_le_alpha
      have hcompl_pos : QPhi.lt (QPhi.ofInt 0) (QPhi.sub (QPhi.ofInt 1) alpha) :=
        QPhi.lt_of_lt_of_le hstep_pos hstep_le_compl
      have halpha_lt1 : QPhi.lt alpha (QPhi.ofInt 1) := (QPhi.lt_iff_sub_pos alpha (QPhi.ofInt 1)).mpr hcompl_pos
      have hcompl_lt1 : QPhi.lt (QPhi.sub (QPhi.ofInt 1) alpha) (QPhi.ofInt 1) := by
        have h1 := QPhi.add_lt_add_left (QPhi.neg_lt_neg_iff.mpr halpha_pos) (QPhi.ofInt 1)
        have hr : QPhi.eqv (QPhi.add (QPhi.ofInt 1) (QPhi.neg (QPhi.ofInt 0))) (QPhi.ofInt 1) := by decide
        exact (QPhi.lt_congr (QPhi.eqv_refl _) hr).mp h1
      have hphi_lt_step := phiInvPow_pred_lt_two_mul hn
      have hphi_le_alpha : QPhi.le (QPhi.phiInvPow (n - 1)) alpha :=
        QPhi.le_of_lt (QPhi.lt_of_lt_of_le hphi_lt_step hstep_le_alpha)
      have hphi_le_compl : QPhi.le (QPhi.phiInvPow (n - 1)) (QPhi.sub (QPhi.ofInt 1) alpha) :=
        QPhi.le_of_lt (QPhi.lt_of_lt_of_le hphi_lt_step hstep_le_compl)
      -- Compute `{l * 2 * F_n * phi}` via Lemma 15 (`fib_mul_phi_eq n`).
      have hscale : QPhi.eqv (QPhi.scaleNat (l * (2 * fib n)) QPhi.phi)
          (QPhi.sub (QPhi.ofInt (((2 * l * fib (n + 1) : Nat) : Int)))
            (QPhi.mul (QPhi.ofNat (2 * l)) (QPhi.negPhiInvPow n))) := by
        have h1 : QPhi.eqv (QPhi.scaleNat (l * (2 * fib n)) QPhi.phi)
            (QPhi.mul (QPhi.ofNat (2 * l)) (QPhi.mul (QPhi.ofNat (fib n)) QPhi.phi)) := by
          simp only [QPhi.eqv, QPhi.scaleNat, QPhi.scaleInt, QPhi.mul, QPhi.ofNat, QPhi.ofInt, Int.natCast_mul]
          exact And.intro (by grind) (by grind)
        have h2 := QPhi.mul_congr (QPhi.eqv_refl (QPhi.ofNat (2 * l))) (fib_mul_phi_eq n)
        have h3 := QPhi.mul_sub (QPhi.ofNat (2 * l)) (QPhi.ofNat (fib (n + 1))) (QPhi.negPhiInvPow n)
        have h4 : QPhi.eqv (QPhi.mul (QPhi.ofNat (2 * l)) (QPhi.ofNat (fib (n + 1))))
            (QPhi.ofInt (((2 * l * fib (n + 1) : Nat) : Int))) := by
          simp only [QPhi.eqv, QPhi.mul, QPhi.ofNat, QPhi.ofInt, Int.natCast_mul]
          exact And.intro (by grind) (by grind)
        exact QPhi.eqv_trans h1 (QPhi.eqv_trans h2 (QPhi.eqv_trans h3 (QPhi.sub_congr h4 (QPhi.eqv_refl _))))
      have halpha_eq : QPhi.eqv (QPhi.mul (QPhi.ofNat (2 * l)) (QPhi.phiInvPow n)) alpha := by
        simp only [alpha, step, QPhi.eqv, QPhi.mul, QPhi.ofNat, QPhi.ofInt, Int.natCast_mul]
        exact And.intro (by grind) (by grind)
      rw [QPhi.le_min_iff]
      by_cases hpar : n % 2 = 0
      . let r := n / 2
        have hnr : n = 2 * r := by omega
        have hneg : QPhi.eqv (QPhi.negPhiInvPow n) (QPhi.phiInvPow n) := by
          rw [hnr]; exact QPhi.negPhiInvPow_even r
        have hdecomp : QPhi.eqv (QPhi.scaleNat (l * (2 * fib n)) QPhi.phi)
            (QPhi.add (QPhi.sub (QPhi.ofInt 1) alpha)
              (QPhi.ofInt (((2 * l * fib (n + 1) : Nat) : Int) - 1))) := by
          have ha := QPhi.eqv_trans hscale
            (QPhi.sub_congr (QPhi.eqv_refl _) (QPhi.eqv_trans (QPhi.mul_congr (QPhi.eqv_refl _) hneg) halpha_eq))
          have hb : QPhi.eqv (QPhi.sub (QPhi.ofInt (((2 * l * fib (n + 1) : Nat) : Int))) alpha)
              (QPhi.add (QPhi.sub (QPhi.ofInt 1) alpha)
                (QPhi.ofInt (((2 * l * fib (n + 1) : Nat) : Int) - 1))) := by
            simp only [QPhi.eqv, QPhi.sub, QPhi.add, QPhi.neg, QPhi.ofInt, Int.natCast_mul]
            exact And.intro (by grind) (by grind)
          exact QPhi.eqv_trans ha hb
        have hfr := qphiFrac_of_eqv_add_ofInt hdecomp (QPhi.le_of_lt hcompl_pos) hcompl_lt1
        have hfr_compl : QPhi.eqv (QPhi.sub (QPhi.ofInt 1) (QPhi.qphiFrac (QPhi.scaleNat (l * (2 * fib n)) QPhi.phi)))
            alpha := by
          have h1 := QPhi.sub_congr (QPhi.eqv_refl (QPhi.ofInt 1)) hfr
          have h2 : QPhi.eqv (QPhi.sub (QPhi.ofInt 1) (QPhi.sub (QPhi.ofInt 1) alpha)) alpha := by
            simp only [QPhi.eqv, QPhi.sub, QPhi.add, QPhi.neg, QPhi.ofInt, Int.natCast_mul]
            exact And.intro (by grind) (by grind)
          exact QPhi.eqv_trans h1 h2
        exact And.intro
          ((QPhi.le_congr (QPhi.eqv_refl _) (QPhi.eqv_symm hfr)).mp hphi_le_compl)
          ((QPhi.le_congr (QPhi.eqv_refl _) (QPhi.eqv_symm hfr_compl)).mp hphi_le_alpha)
      . let r := n / 2
        have hnr : n = 2 * r + 1 := by omega
        have hneg : QPhi.eqv (QPhi.negPhiInvPow n) (QPhi.neg (QPhi.phiInvPow n)) := by
          rw [hnr]; exact QPhi.negPhiInvPow_odd r
        have hdecomp : QPhi.eqv (QPhi.scaleNat (l * (2 * fib n)) QPhi.phi)
            (QPhi.add alpha (QPhi.ofInt (((2 * l * fib (n + 1) : Nat) : Int)))) := by
          have ha := QPhi.eqv_trans hscale
            (QPhi.sub_congr (QPhi.eqv_refl _)
              (QPhi.eqv_trans (QPhi.mul_congr (QPhi.eqv_refl _) hneg)
                (QPhi.eqv_trans (QPhi.mul_neg _ _) (QPhi.neg_congr halpha_eq))))
          have hb : QPhi.eqv (QPhi.sub (QPhi.ofInt (((2 * l * fib (n + 1) : Nat) : Int))) (QPhi.neg alpha))
              (QPhi.add alpha (QPhi.ofInt (((2 * l * fib (n + 1) : Nat) : Int)))) := by
            simp only [QPhi.eqv, QPhi.sub, QPhi.add, QPhi.neg, QPhi.ofInt, Int.natCast_mul]
            exact And.intro (by grind) (by grind)
          exact QPhi.eqv_trans ha hb
        have hfr := qphiFrac_of_eqv_add_ofInt hdecomp (QPhi.le_of_lt halpha_pos) halpha_lt1
        have hfr_compl := QPhi.sub_congr (QPhi.eqv_refl (QPhi.ofInt 1)) hfr
        exact And.intro
          ((QPhi.le_congr (QPhi.eqv_refl _) (QPhi.eqv_symm hfr)).mp hphi_le_alpha)
          ((QPhi.le_congr (QPhi.eqv_refl _) (QPhi.eqv_symm hfr_compl)).mp hphi_le_compl)
    intro a b ha hb hne
    by_cases hab : a < b
    . have hidx : x + b * (2 * fib n) = (x + a * (2 * fib n)) + (b - a) * (2 * fib n) := by
        have h1 : (a + (b - a)) * (2 * fib n) = a * (2 * fib n) + (b - a) * (2 * fib n) :=
          Nat.add_mul a (b - a) (2 * fib n)
        have h2 : a + (b - a) = b := by omega
        rw [h2] at h1
        omega
      rw [hidx]
      exact hdiff (x + a * (2 * fib n)) (b - a) (by omega) (by omega)
    . have hba : b < a := by omega
      have hidx : x + a * (2 * fib n) = (x + b * (2 * fib n)) + (a - b) * (2 * fib n) := by
        have h1 : (b + (a - b)) * (2 * fib n) = b * (2 * fib n) + (a - b) * (2 * fib n) :=
          Nat.add_mul b (a - b) (2 * fib n)
        have h2 : b + (a - b) = a := by omega
        rw [h2] at h1
        omega
      rw [hidx]
      intro heq
      exact hdiff (x + b * (2 * fib n)) (a - b) (by omega) (by omega) heq.symm

/-! ## Section 3: Repaired Theorem 6 (Exact QPhi and Rational Linear Bounds) -/

/-- Exact Garg upper-bound constant `4 * phi / sqrt(5) = (10 + 2 * sqrt(5)) / 5`. -/
def gargConst : QPhi := QPhi.mk 10 2 5 (by omega)

/-- Exact Garg `liminf` upper-bound constant `4 / sqrt(5) = (4 * sqrt(5)) / 5`. -/
def liminfConst : QPhi := QPhi.mk 0 4 5 (by omega)

/-- Exact algebraic characterization `gargConst * sqrt(5) = 4 * phi`. -/
theorem gargConst_mul_sqrt5 :
    QPhi.eqv (QPhi.mul gargConst QPhi.sqrt5) (QPhi.mul (QPhi.ofInt 4) QPhi.phi) := by
  decide

/-- Exact algebraic characterization `liminfConst * sqrt(5) = 4`. -/
theorem liminfConst_mul_sqrt5 :
    QPhi.eqv (QPhi.mul liminfConst QPhi.sqrt5) (QPhi.ofInt 4) := by
  decide

/-- Exact relation `gargConst = liminfConst * phi`. -/
theorem gargConst_eqv_liminfConst_mul_phi :
    QPhi.eqv gargConst (QPhi.mul liminfConst QPhi.phi) := by
  decide

/-- Strict rational bound `4 * phi / sqrt(5) < 2895 / 1000`. -/
theorem gargConst_lt_rat :
    QPhi.lt gargConst (QPhi.ofRat 2895 1000 (by omega)) := by
  decide

-- Helper: `phi^(m + 1) = phi^m * phi`.
private theorem phiPow_succ_eqv (m : Nat) :
    QPhi.eqv (QPhi.phiPow (m + 1)) (QPhi.mul (QPhi.phiPow m) QPhi.phi) := by
  have h := QPhi.pow_add QPhi.phi m 1
  have h1 : QPhi.eqv (QPhi.pow QPhi.phi 1) QPhi.phi := by decide
  exact QPhi.eqv_trans h (QPhi.mul_congr (QPhi.eqv_refl _) h1)

/-- **Theorem 6 (Garg 2021, repaired exact `QPhi` form):**
For every `k >= 1` and index `a : Nat`, `fibWord` starts at `a` with a `k`-antipower of block
length `d` satisfying `d < k * (4 * phi / sqrt(5))`. -/
theorem theorem6_fib_linear_antipowers (a k : Nat) (hk : 1 <= k) :
    Exists fun d : Nat =>
      IsKAntipowerAt fibWord a k d /\
      QPhi.lt (QPhi.ofNat d) (QPhi.mul (QPhi.ofNat k) gargConst) := by
  by_cases hk1 : k = 1
  . subst hk1
    refine Exists.intro 2 (And.intro (isKAntipowerAt_one fibWord a 2 (by omega)) ?_)
    decide
  . have hk2 : 2 <= k := by omega
    have hex : Exists fun n => k <= fibAntipowerCount n :=
      Exists.intro (k + 2) (Nat.le_trans (Nat.le_of_lt (lt_fib_add_two k)) (fib_le_fibAntipowerCount (k + 2)))
    cases exists_min_nat (fun n => k <= fibAntipowerCount n) hex with
    | intro n hn =>
      have hk_le : k <= fibAntipowerCount n := hn.1
      have hmin : forall m, m < n -> Not (k <= fibAntipowerCount m) := hn.2
      have hn3 : 3 <= n := by
        apply Classical.byContradiction
        intro hlt
        have hcases : n = 0 \/ n = 1 \/ n = 2 := by omega
        rcases hcases with rfl | rfl | rfl
        . rw [fibAntipowerCount_zero] at hk_le; omega
        . rw [fibAntipowerCount_one] at hk_le; omega
        . rw [fibAntipowerCount_two] at hk_le; omega
      have hanti : IsKAntipowerAt fibWord a k (2 * fib n) :=
        isKAntipowerAt_mono hk_le (proposition17_fib_antipower n a (by omega))
      refine Exists.intro (2 * fib n) (And.intro hanti ?_)
      apply lt_of_mul_lt_mul_right QPhi.sqrt5_pos
      have hrhs_eq : QPhi.eqv (QPhi.mul (QPhi.mul (QPhi.ofNat k) gargConst) QPhi.sqrt5)
          (QPhi.mul (QPhi.ofNat (4 * k)) QPhi.phi) := by
        have h1 := QPhi.mul_assoc (QPhi.ofNat k) gargConst QPhi.sqrt5
        have h2 := QPhi.mul_congr (QPhi.eqv_refl (QPhi.ofNat k)) gargConst_mul_sqrt5
        have h3 : QPhi.eqv (QPhi.mul (QPhi.ofNat k) (QPhi.mul (QPhi.ofInt 4) QPhi.phi))
            (QPhi.mul (QPhi.ofNat (4 * k)) QPhi.phi) := by
          simp only [QPhi.eqv, QPhi.mul, QPhi.ofNat, QPhi.ofInt, Int.natCast_mul]
          exact And.intro (by grind) (by grind)
        exact QPhi.eqv_trans h1 (QPhi.eqv_trans h2 h3)
      have hlhs_eq : QPhi.eqv (QPhi.mul (QPhi.ofNat (2 * fib n)) QPhi.sqrt5)
          (QPhi.mul (QPhi.ofInt 2) (QPhi.sub (QPhi.phiPow n) (QPhi.negPhiInvPow n))) := by
        have h1 : QPhi.eqv (QPhi.mul (QPhi.ofNat (2 * fib n)) QPhi.sqrt5)
            (QPhi.mul (QPhi.ofInt 2) (QPhi.mul (QPhi.ofNat (fib n)) QPhi.sqrt5)) := by
          simp only [QPhi.eqv, QPhi.mul, QPhi.ofNat, QPhi.ofInt, Int.natCast_mul]
          exact And.intro (by grind) (by grind)
        exact QPhi.eqv_trans h1 (QPhi.mul_congr (QPhi.eqv_refl _) (fib_mul_sqrt5_eq n))
      rw [QPhi.lt_congr hlhs_eq hrhs_eq]
      let m := n - 1
      have hm2 : 2 <= m := by omega
      have hmn : m + 1 = n := by omega
      have hprev_lt : fibAntipowerCount m < k := by
        have hnot := hmin m (by omega)
        omega
      have hnn_m := qphiFloor_fib_sqrt5_div2_nonneg m
      have hfl_m_lt_k : QPhi.qphiFloor (QPhi.div2 (QPhi.mul (QPhi.ofNat (fib m)) QPhi.sqrt5)) + 1 <= (k : Int) := by
        simp only [fibAntipowerCount] at hprev_lt
        omega
      by_cases hpar : n % 2 = 0
      . -- Even `n >= 4` (`m = n - 1` odd).
        let r := n / 2
        have hnr : n = 2 * r := by omega
        let rm := m / 2
        have hmr : m = 2 * rm + 1 := by omega
        have hlhs_lt : QPhi.lt (QPhi.mul (QPhi.ofInt 2) (QPhi.sub (QPhi.phiPow n) (QPhi.negPhiInvPow n)))
            (QPhi.mul (QPhi.ofInt 2) (QPhi.phiPow n)) := by
          have hpos : QPhi.lt (QPhi.ofInt 0) (QPhi.negPhiInvPow n) := by
            rw [hnr]
            exact (QPhi.lt_congr (QPhi.eqv_refl _) (QPhi.eqv_symm (QPhi.negPhiInvPow_even r))).mp
              (QPhi.phiInvPow_pos (2 * r))
          have hsub : QPhi.lt (QPhi.sub (QPhi.phiPow n) (QPhi.negPhiInvPow n)) (QPhi.phiPow n) := by
            have h1 := QPhi.add_lt_add_left (QPhi.neg_lt_neg_iff.mpr hpos) (QPhi.phiPow n)
            have hr : QPhi.eqv (QPhi.add (QPhi.phiPow n) (QPhi.neg (QPhi.ofInt 0))) (QPhi.phiPow n) := by
              simp only [QPhi.eqv, QPhi.add, QPhi.neg, QPhi.ofInt]; exact And.intro (by grind) (by grind)
            exact (QPhi.lt_congr (QPhi.eqv_refl _) hr).mp h1
          exact QPhi.mul_lt_mul_of_pos_left (by decide : QPhi.lt (QPhi.ofInt 0) (QPhi.ofInt 2)) hsub
        have hXm_lt_k : QPhi.lt (QPhi.div2 (QPhi.mul (QPhi.ofNat (fib m)) QPhi.sqrt5)) (QPhi.ofNat k) :=
          QPhi.lt_of_lt_of_le (QPhi.qphiFloor_spec _).2 ((QPhi.ofInt_le_iff _ _).mpr hfl_m_lt_k)
        have hPm_lt_Xm : QPhi.lt (QPhi.div2 (QPhi.phiPow m))
            (QPhi.div2 (QPhi.mul (QPhi.ofNat (fib m)) QPhi.sqrt5)) := by
          have hneg : QPhi.eqv (QPhi.negPhiInvPow m) (QPhi.neg (QPhi.phiInvPow m)) := by
            rw [hmr]; exact QPhi.negPhiInvPow_odd rm
          have hpos : QPhi.lt (QPhi.ofInt 0) (QPhi.phiInvPow m) := QPhi.phiInvPow_pos m
          have hsub : QPhi.lt (QPhi.phiPow m) (QPhi.sub (QPhi.phiPow m) (QPhi.neg (QPhi.phiInvPow m))) := by
            have h1 := QPhi.add_lt_add_left hpos (QPhi.phiPow m)
            have hr : QPhi.eqv (QPhi.add (QPhi.phiPow m) (QPhi.phiInvPow m))
                (QPhi.sub (QPhi.phiPow m) (QPhi.neg (QPhi.phiInvPow m))) :=
              QPhi.add_congr (QPhi.eqv_refl _) (QPhi.eqv_symm (QPhi.neg_neg _))
            exact (QPhi.lt_congr (QPhi.add_zero _) hr).mp h1
          have hlt_mul := (QPhi.lt_congr (QPhi.eqv_refl _)
            (QPhi.eqv_symm (QPhi.eqv_trans (fib_mul_sqrt5_eq m) (QPhi.sub_congr (QPhi.eqv_refl _) hneg)))).mp hsub
          have hhalf := QPhi.mul_lt_mul_of_pos_right
            (by decide : QPhi.lt (QPhi.ofInt 0) (QPhi.ofRat 1 2 Nat.zero_lt_two)) hlt_mul
          exact (QPhi.lt_congr (QPhi.eqv_symm (QPhi.div2_eqv_mul_half _))
            (QPhi.eqv_symm (QPhi.div2_eqv_mul_half _))).mp hhalf
        have hPm_lt_k := QPhi.lt_trans hPm_lt_Xm hXm_lt_k
        have h4phi_pos : QPhi.lt (QPhi.ofInt 0) (QPhi.mul (QPhi.ofInt 4) QPhi.phi) :=
          QPhi.mul_pos (by decide : QPhi.lt (QPhi.ofInt 0) (QPhi.ofInt 4)) QPhi.phi_pos
        have hmul_lt := QPhi.mul_lt_mul_of_pos_right h4phi_pos hPm_lt_k
        have hl_eq : QPhi.eqv (QPhi.mul (QPhi.div2 (QPhi.phiPow m)) (QPhi.mul (QPhi.ofInt 4) QPhi.phi))
            (QPhi.mul (QPhi.ofInt 2) (QPhi.phiPow n)) := by
          have h1 : QPhi.eqv (QPhi.mul (QPhi.div2 (QPhi.phiPow m)) (QPhi.mul (QPhi.ofInt 4) QPhi.phi))
              (QPhi.mul (QPhi.ofInt 2) (QPhi.mul (QPhi.phiPow m) QPhi.phi)) := by
            simp only [QPhi.eqv, QPhi.div2, QPhi.mul, QPhi.ofInt, Int.natCast_mul]
            exact And.intro (by grind) (by grind)
          have h2 : QPhi.eqv (QPhi.mul (QPhi.phiPow m) QPhi.phi) (QPhi.phiPow n) := by
            rw [<- hmn]; exact QPhi.eqv_symm (phiPow_succ_eqv m)
          exact QPhi.eqv_trans h1 (QPhi.mul_congr (QPhi.eqv_refl _) h2)
        have hr_eq : QPhi.eqv (QPhi.mul (QPhi.ofNat k) (QPhi.mul (QPhi.ofInt 4) QPhi.phi))
            (QPhi.mul (QPhi.ofNat (4 * k)) QPhi.phi) := by
          simp only [QPhi.eqv, QPhi.mul, QPhi.ofNat, QPhi.ofInt, Int.natCast_mul]
          exact And.intro (by grind) (by grind)
        exact QPhi.lt_trans hlhs_lt ((QPhi.lt_congr hl_eq hr_eq).mp hmul_lt)
      . -- Odd `n >= 3` (`m = n - 1 >= 2` even).
        let r := n / 2
        have hnr : n = 2 * r + 1 := by omega
        let rm := m / 2
        have hmr : m = 2 * rm := by omega
        have hLm_le_k : QPhi.le (QPhi.div2 (QPhi.ofNat (lucas m))) (QPhi.ofNat k) := by
          have hfl_m := (qphiFloor_fib_and_phiPow_div2 hm2).2 (by omega)
          by_cases hL : lucas m % 2 = 0
          . have hfl := hfl_m.1 hL
            let qm := lucas m / 2
            have h2q : lucas m = 2 * qm := by omega
            have hle_int : (qm : Int) <= (k : Int) := by omega
            have hdiv : QPhi.eqv (QPhi.div2 (QPhi.ofNat (lucas m))) (QPhi.ofInt (qm : Int)) := by
              rw [h2q]
              simp only [QPhi.eqv, QPhi.div2, QPhi.ofNat, QPhi.ofInt, Int.natCast_mul]
              exact And.intro (by grind) (by grind)
            exact (QPhi.le_congr (QPhi.eqv_symm hdiv) (QPhi.eqv_refl _)).mp ((QPhi.ofInt_le_iff _ _).mpr hle_int)
          . have hL1 : lucas m % 2 = 1 := by omega
            have hfl := hfl_m.2 hL1
            let qm := lucas m / 2
            have h2q : lucas m = 2 * qm + 1 := by omega
            have hle_int : (qm : Int) + 1 <= (k : Int) := by omega
            have hdiv : QPhi.eqv (QPhi.div2 (QPhi.ofNat (lucas m)))
                (QPhi.add (QPhi.ofInt (qm : Int)) (QPhi.ofRat 1 2 Nat.zero_lt_two)) := by
              rw [h2q]
              simp only [QPhi.eqv, QPhi.div2, QPhi.add, QPhi.ofNat, QPhi.ofInt, QPhi.ofRat, Int.natCast_mul]
              exact And.intro (by grind) (by grind)
            have hlt1 : QPhi.lt (QPhi.add (QPhi.ofInt (qm : Int)) (QPhi.ofRat 1 2 Nat.zero_lt_two))
                (QPhi.ofInt ((qm : Int) + 1)) :=
              (QPhi.lt_congr (QPhi.eqv_refl _) (QPhi.eqv_symm (QPhi.ofInt_add _ 1))).mp
                (QPhi.add_lt_add_left (by decide : QPhi.lt (QPhi.ofRat 1 2 Nat.zero_lt_two) (QPhi.ofInt 1)) _)
            exact QPhi.le_trans (QPhi.le_of_lt ((QPhi.lt_congr (QPhi.eqv_symm hdiv) (QPhi.eqv_refl _)).mp hlt1))
              ((QPhi.ofInt_le_iff _ _).mpr hle_int)
        have h4phi_pos : QPhi.lt (QPhi.ofInt 0) (QPhi.mul (QPhi.ofInt 4) QPhi.phi) :=
          QPhi.mul_pos (by decide : QPhi.lt (QPhi.ofInt 0) (QPhi.ofInt 4)) QPhi.phi_pos
        have hmul_le := QPhi.mul_le_mul_of_nonneg_right (QPhi.le_of_lt h4phi_pos) hLm_le_k
        have hl_eq : QPhi.eqv (QPhi.mul (QPhi.div2 (QPhi.ofNat (lucas m))) (QPhi.mul (QPhi.ofInt 4) QPhi.phi))
            (QPhi.mul (QPhi.ofInt 2) (QPhi.add (QPhi.phiPow n) (QPhi.mul (QPhi.phiInvPow m) QPhi.phi))) := by
          have hL_binet : QPhi.eqv (QPhi.ofNat (lucas m)) (QPhi.add (QPhi.phiPow m) (QPhi.phiInvPow m)) :=
            QPhi.eqv_trans (lucas_eq m)
              (QPhi.add_congr (QPhi.eqv_refl _) (by rw [hmr]; exact QPhi.negPhiInvPow_even rm))
          have h1 : QPhi.eqv (QPhi.mul (QPhi.div2 (QPhi.ofNat (lucas m))) (QPhi.mul (QPhi.ofInt 4) QPhi.phi))
              (QPhi.mul (QPhi.ofInt 2) (QPhi.mul (QPhi.ofNat (lucas m)) QPhi.phi)) := by
            simp only [QPhi.eqv, QPhi.div2, QPhi.mul, QPhi.ofInt, Int.natCast_mul]
            exact And.intro (by grind) (by grind)
          have hphi_succ : QPhi.eqv (QPhi.mul (QPhi.phiPow m) QPhi.phi) (QPhi.phiPow n) := by
            rw [<- hmn]; exact QPhi.eqv_symm (phiPow_succ_eqv m)
          have h2 := QPhi.mul_congr (QPhi.eqv_refl (QPhi.ofInt 2))
            (QPhi.eqv_trans (QPhi.mul_congr hL_binet (QPhi.eqv_refl QPhi.phi))
              (QPhi.eqv_trans (QPhi.right_distrib _ _ _)
                (QPhi.add_congr hphi_succ (QPhi.eqv_refl _))))
          exact QPhi.eqv_trans h1 h2
        have hr_eq : QPhi.eqv (QPhi.mul (QPhi.ofNat k) (QPhi.mul (QPhi.ofInt 4) QPhi.phi))
            (QPhi.mul (QPhi.ofNat (4 * k)) QPhi.phi) := by
          simp only [QPhi.eqv, QPhi.mul, QPhi.ofNat, QPhi.ofInt, Int.natCast_mul]
          exact And.intro (by grind) (by grind)
        have hstep_le : QPhi.le
            (QPhi.mul (QPhi.ofInt 2) (QPhi.add (QPhi.phiPow n) (QPhi.mul (QPhi.phiInvPow m) QPhi.phi)))
            (QPhi.mul (QPhi.ofNat (4 * k)) QPhi.phi) :=
          (QPhi.le_congr hl_eq hr_eq).mp hmul_le
        have hinv_lt : QPhi.lt (QPhi.phiInvPow n) (QPhi.mul (QPhi.phiInvPow m) QPhi.phi) := by
          have h1 : QPhi.lt (QPhi.phiInvPow n) (QPhi.phiInvPow m) := by
            rw [<- hmn]; exact QPhi.phiInvPow_succ_lt m
          have h2 : QPhi.lt (QPhi.phiInvPow m) (QPhi.mul (QPhi.phiInvPow m) QPhi.phi) :=
            (QPhi.lt_congr (QPhi.mul_one _) (QPhi.eqv_refl _)).mp
              (QPhi.mul_lt_mul_of_pos_left (QPhi.phiInvPow_pos m) QPhi.phi_gt_one)
          exact QPhi.lt_trans h1 h2
        have hlhs_rew : QPhi.eqv (QPhi.mul (QPhi.ofInt 2) (QPhi.sub (QPhi.phiPow n) (QPhi.negPhiInvPow n)))
            (QPhi.mul (QPhi.ofInt 2) (QPhi.add (QPhi.phiPow n) (QPhi.phiInvPow n))) := by
          have hneg : QPhi.eqv (QPhi.negPhiInvPow n) (QPhi.neg (QPhi.phiInvPow n)) := by
            rw [hnr]; exact QPhi.negPhiInvPow_odd r
          exact QPhi.mul_congr (QPhi.eqv_refl _)
            (QPhi.eqv_trans (QPhi.sub_congr (QPhi.eqv_refl _) hneg)
              (QPhi.add_congr (QPhi.eqv_refl _) (QPhi.neg_neg _)))
        have hlhs_lt : QPhi.lt (QPhi.mul (QPhi.ofInt 2) (QPhi.sub (QPhi.phiPow n) (QPhi.negPhiInvPow n)))
            (QPhi.mul (QPhi.ofInt 2) (QPhi.add (QPhi.phiPow n) (QPhi.mul (QPhi.phiInvPow m) QPhi.phi))) :=
          (QPhi.lt_congr (QPhi.eqv_symm hlhs_rew) (QPhi.eqv_refl _)).mp
            (QPhi.mul_lt_mul_of_pos_left (by decide : QPhi.lt (QPhi.ofInt 0) (QPhi.ofInt 2))
              (QPhi.add_lt_add_left hinv_lt (QPhi.phiPow n)))
        exact QPhi.lt_of_lt_of_le hlhs_lt hstep_le

/-- **Theorem 6 (explicit rational specialization):**
For every `k >= 1` and index `a`, `fibWord` starts at `a` with a `k`-antipower of block length
`d` satisfying `1000 * d < 2895 * k`. -/
theorem theorem6_fib_linear_antipowers_rat (a k : Nat) (hk : 1 <= k) :
    Exists fun d : Nat => IsKAntipowerAt fibWord a k d /\ 1000 * d < 2895 * k := by
  cases theorem6_fib_linear_antipowers a k hk with
  | intro d hd =>
    refine Exists.intro d (And.intro hd.1 ?_)
    have hk_pos : QPhi.lt (QPhi.ofInt 0) (QPhi.ofNat k) := (QPhi.ofInt_lt_iff 0 (k : Int)).mpr (by omega)
    have hlt1 := QPhi.lt_trans hd.2 (QPhi.mul_lt_mul_of_pos_left hk_pos gargConst_lt_rat)
    have h1000 := QPhi.mul_lt_mul_of_pos_left (by decide : QPhi.lt (QPhi.ofInt 0) (QPhi.ofInt 1000)) hlt1
    have hl : QPhi.eqv (QPhi.mul (QPhi.ofInt 1000) (QPhi.ofNat d)) (QPhi.ofInt (((1000 * d : Nat) : Int))) := by
      simp only [QPhi.eqv, QPhi.mul, QPhi.ofNat, QPhi.ofInt, Int.natCast_mul]
      exact And.intro (by grind) (by grind)
    have hr : QPhi.eqv (QPhi.mul (QPhi.ofInt 1000) (QPhi.mul (QPhi.ofNat k) (QPhi.ofRat 2895 1000 (by omega))))
        (QPhi.ofInt (((2895 * k : Nat) : Int))) := by
      simp only [QPhi.eqv, QPhi.mul, QPhi.ofNat, QPhi.ofInt, QPhi.ofRat, Int.natCast_mul]
      exact And.intro (by grind) (by grind)
    have hint := (QPhi.ofInt_lt_iff _ _).mp ((QPhi.lt_congr hl hr).mp h1000)
    omega

/-! ## Section 4: Minimal Block Length gammaFib, Asymptotic Bounds, and Conjecture 18 -/

/-- Computable boolean decision procedure for `IsKAntipowerAt w start k d`. -/
def isKAntipowerAtBool {alpha : Type} [DecidableEq alpha]
    (w : Nat -> alpha) (start k d : Nat) : Bool :=
  decide (0 < d) &&
    (List.range k).all (fun a =>
      (List.range k).all (fun b =>
        decide (a = b) || decide (Ne (factor w (start + a * d) d) (factor w (start + b * d) d))))

/-- Soundness and completeness of `isKAntipowerAtBool`. -/
theorem isKAntipowerAtBool_eq_true_iff {alpha : Type} [DecidableEq alpha]
    (w : Nat -> alpha) (start k d : Nat) :
    isKAntipowerAtBool w start k d = true <-> IsKAntipowerAt w start k d := by
  simp only [isKAntipowerAtBool, IsKAntipowerAt, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  . intro h
    refine And.intro h.1 ?_
    intro a b ha hb hne
    cases h.2 a ha b hb with
    | inl heq => exact absurd heq hne
    | inr hdist => exact hdist
  . intro h
    refine And.intro h.1 ?_
    intro a ha b hb
    by_cases hab : a = b
    . exact Or.inl hab
    . exact Or.inr (h.2 a b ha hb hab)

/-- Bounded linear search returning the smallest `m` in `[cur, cur + fuel)` with `p m = true`,
or `cur + fuel` if none exists. -/
def findFirst (p : Nat -> Bool) : Nat -> Nat -> Nat
  | cur, 0 => cur
  | cur, fuel + 1 => if p cur then cur else findFirst p (cur + 1) fuel

-- Helper: `findFirst` returns the smallest witness inside `[cur, cur + fuel)`.
private theorem findFirst_spec (p : Nat -> Bool) :
    forall fuel cur,
      (Exists fun d => cur <= d /\ d < cur + fuel /\ p d = true) ->
      cur <= findFirst p cur fuel /\
      findFirst p cur fuel < cur + fuel /\
      p (findFirst p cur fuel) = true /\
      forall m, cur <= m -> m < findFirst p cur fuel -> p m = false
  | 0, cur, hex => by
    cases hex with
    | intro d hd => omega
  | fuel + 1, cur, hex => by
    unfold findFirst
    cases hpc : p cur with
    | true =>
      simp only [ite_true]
      refine And.intro (Nat.le_refl cur) (And.intro (by omega) (And.intro hpc ?_))
      intro m hm1 hm2; omega
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have hex' : Exists fun d => cur + 1 <= d /\ d < cur + 1 + fuel /\ p d = true := by
        cases hex with
        | intro d hd =>
          have hne : Ne d cur := fun h => by subst h; rw [hd.2.2] at hpc; cases hpc
          exact Exists.intro d (And.intro (by omega) (And.intro (by omega) hd.2.2))
      have ih := findFirst_spec p fuel (cur + 1) hex'
      refine And.intro (by omega) (And.intro (by omega) (And.intro ih.2.2.1 ?_))
      intro m hm1 hm2
      by_cases hmc : m = cur
      . subst hmc; exact hpc
      . exact ih.2.2.2 m (by omega) hm2

/-- Minimal block length `gamma_i(k)` of a `k`-antipower starting at index `i` of `fibWord`,
defined computably by bounded search up to `3 * k`. -/
def gammaFib (i k : Nat) : Nat :=
  findFirst (fun d => isKAntipowerAtBool fibWord i k d) 0 (3 * k)

/-- `gammaFib i k` starts a valid `k`-antipower at index `i` of `fibWord` for every `k >= 1`. -/
theorem gammaFib_spec (i k : Nat) (hk : 1 <= k) :
    IsKAntipowerAt fibWord i k (gammaFib i k) := by
  cases theorem6_fib_linear_antipowers_rat i k hk with
  | intro d hd =>
    have hex : Exists fun d' => 0 <= d' /\ d' < 0 + 3 * k /\ isKAntipowerAtBool fibWord i k d' = true :=
      Exists.intro d (And.intro (Nat.zero_le d) (And.intro (by omega)
        ((isKAntipowerAtBool_eq_true_iff fibWord i k d).mpr hd.1)))
    have hsp := findFirst_spec (fun d' => isKAntipowerAtBool fibWord i k d') (3 * k) 0 hex
    exact (isKAntipowerAtBool_eq_true_iff fibWord i k (gammaFib i k)).mp hsp.2.2.1

/-- Minimality of `gammaFib i k`: every `k`-antipower at index `i` has block length `>= gammaFib i k`. -/
theorem gammaFib_minimal {i k d : Nat} (hk : 1 <= k) (h : IsKAntipowerAt fibWord i k d) :
    gammaFib i k <= d := by
  cases theorem6_fib_linear_antipowers_rat i k hk with
  | intro d0 hd0 =>
    have hex : Exists fun d' => 0 <= d' /\ d' < 0 + 3 * k /\ isKAntipowerAtBool fibWord i k d' = true :=
      Exists.intro d0 (And.intro (Nat.zero_le d0) (And.intro (by omega)
        ((isKAntipowerAtBool_eq_true_iff fibWord i k d0).mpr hd0.1)))
    have hsp := findFirst_spec (fun d' => isKAntipowerAtBool fibWord i k d') (3 * k) 0 hex
    by_cases hlt : d < gammaFib i k
    . have hf := hsp.2.2.2 d (Nat.zero_le d) hlt
      have ht := (isKAntipowerAtBool_eq_true_iff fibWord i k d).mpr h
      rw [ht] at hf
      cases hf
    . omega

/-- Universal Sturmian lower bound `k - 1 <= gammaFib i k` for every `i` and `k >= 1`. -/
theorem gammaFib_lower_bound (i k : Nat) (hk : 1 <= k) : k - 1 <= gammaFib i k :=
  fibWord_antipower_lower_bound (gammaFib_spec i k hk)

/-- Universal Theorem 6 upper bound `gammaFib i k < k * (4 * phi / sqrt(5))` (implies
`limsup_{k -> infty} gamma_i(k) / k <= 4 * phi / sqrt(5)`). -/
theorem gammaFib_upper_bound (i k : Nat) (hk : 1 <= k) :
    QPhi.lt (QPhi.ofNat (gammaFib i k)) (QPhi.mul (QPhi.ofNat k) gargConst) := by
  cases theorem6_fib_linear_antipowers i k hk with
  | intro d hd =>
    have hle : gammaFib i k <= d := gammaFib_minimal hk hd.1
    exact QPhi.lt_of_le_of_lt ((QPhi.ofInt_le_iff _ _).mpr (by omega)) hd.2

/-- Universal rational upper bound `1000 * gammaFib i k < 2895 * k` for every `i` and `k >= 1`. -/
theorem gammaFib_upper_bound_rat (i k : Nat) (hk : 1 <= k) :
    1000 * gammaFib i k < 2895 * k := by
  cases theorem6_fib_linear_antipowers_rat i k hk with
  | intro d hd =>
    have hle : gammaFib i k <= d := gammaFib_minimal hk hd.1
    omega

/-- Infinitely many `liminf` witnesses establishing `liminf_{k -> infty} gamma_i(k) / k <= 4 / sqrt(5)`:
for every index `i`, threshold `K`, and tolerance `eps > 0` in `QPhi`, there exists `n >= 3` with
`k_n = fibAntipowerCount n >= max K 1`, `gammaFib i k_n <= 2 * F_n`, and
`2 * F_n < k_n * (4 / sqrt(5) + eps)`. -/
theorem gammaFib_liminf_witnesses (i K : Nat) (eps : QPhi) (heps : QPhi.lt (QPhi.ofInt 0) eps) :
    Exists fun n : Nat =>
      3 <= n /\
      K <= fibAntipowerCount n /\
      1 <= fibAntipowerCount n /\
      gammaFib i (fibAntipowerCount n) <= 2 * fib n /\
      QPhi.lt (QPhi.ofNat (2 * fib n))
        (QPhi.mul (QPhi.ofNat (fibAntipowerCount n)) (QPhi.add liminfConst eps)) := by
  cases QPhi.archimedean eps heps 2 with
  | intro q hq =>
    let M := Nat.max K (Nat.max q 1)
    have hKM : K <= M := Nat.le_max_left _ _
    have hqM : q <= M := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have h1M : 1 <= M := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    let n := M + 2
    have hn3 : 3 <= n := by omega
    have hM_lt_fn : M < fib n := lt_fib_add_two M
    have hfn_le_kn : fib n <= fibAntipowerCount n := fib_le_fibAntipowerCount n
    let kn := fibAntipowerCount n
    have hK_le : K <= kn := by omega
    have h1_le : 1 <= kn := by omega
    have hq_le : q <= kn := by omega
    have hgam_le : gammaFib i kn <= 2 * fib n :=
      gammaFib_minimal h1_le (proposition17_fib_antipower n i (by omega))
    refine Exists.intro n (And.intro hn3 (And.intro hK_le (And.intro h1_le (And.intro hgam_le ?_))))
    have hlim_pos : QPhi.lt (QPhi.ofInt 0) liminfConst := by decide
    have hlim_lt2 : QPhi.lt liminfConst (QPhi.ofInt 2) := by decide
    have h2_lt_q : QPhi.lt (QPhi.ofInt 2) (QPhi.mul (QPhi.ofNat q) eps) :=
      (QPhi.lt_congr (QPhi.eqv_refl _) (QPhi.scaleNat_eqv_mul q eps)).mp hq
    have hq_le_kn : QPhi.le (QPhi.mul (QPhi.ofNat q) eps) (QPhi.mul (QPhi.ofNat kn) eps) :=
      QPhi.mul_le_mul_of_nonneg_right (QPhi.le_of_lt heps) ((QPhi.ofInt_le_iff _ _).mpr (by omega))
    have hlim_lt_keps : QPhi.lt liminfConst (QPhi.mul (QPhi.ofNat kn) eps) :=
      QPhi.lt_of_lt_of_le (QPhi.lt_trans hlim_lt2 h2_lt_q) hq_le_kn
    have hnn := qphiFloor_fib_sqrt5_div2_nonneg n
    have hX_lt_kn1 : QPhi.lt (QPhi.div2 (QPhi.mul (QPhi.ofNat (fib n)) QPhi.sqrt5))
        (QPhi.add (QPhi.ofNat kn) (QPhi.ofInt 1)) := by
      have hsp := (QPhi.qphiFloor_spec (QPhi.div2 (QPhi.mul (QPhi.ofNat (fib n)) QPhi.sqrt5))).2
      have hfl_eq : QPhi.qphiFloor (QPhi.div2 (QPhi.mul (QPhi.ofNat (fib n)) QPhi.sqrt5)) = (kn : Int) := by
        simp only [kn, fibAntipowerCount]; omega
      rw [hfl_eq] at hsp
      exact (QPhi.lt_congr (QPhi.eqv_refl _) (QPhi.ofInt_add (kn : Int) 1)).mp hsp
    have hmul := QPhi.mul_lt_mul_of_pos_right hlim_pos hX_lt_kn1
    have hl_eq : QPhi.eqv (QPhi.mul (QPhi.div2 (QPhi.mul (QPhi.ofNat (fib n)) QPhi.sqrt5)) liminfConst)
        (QPhi.ofNat (2 * fib n)) := by
      simp only [liminfConst, QPhi.eqv, QPhi.div2, QPhi.mul, QPhi.ofNat, QPhi.ofInt, QPhi.sqrt5, Int.natCast_mul]
      exact And.intro (by grind) (by grind)
    have hr1 : QPhi.eqv (QPhi.mul (QPhi.add (QPhi.ofNat kn) (QPhi.ofInt 1)) liminfConst)
        (QPhi.add (QPhi.mul (QPhi.ofNat kn) liminfConst) liminfConst) :=
      QPhi.eqv_trans (QPhi.right_distrib _ _ _) (QPhi.add_congr (QPhi.eqv_refl _) (QPhi.one_mul _))
    have hstep1 : QPhi.lt (QPhi.ofNat (2 * fib n))
        (QPhi.add (QPhi.mul (QPhi.ofNat kn) liminfConst) liminfConst) :=
      (QPhi.lt_congr hl_eq hr1).mp hmul
    have hstep2 : QPhi.lt (QPhi.add (QPhi.mul (QPhi.ofNat kn) liminfConst) liminfConst)
        (QPhi.add (QPhi.mul (QPhi.ofNat kn) liminfConst) (QPhi.mul (QPhi.ofNat kn) eps)) :=
      QPhi.add_lt_add_left hlim_lt_keps _
    exact (QPhi.lt_congr (QPhi.eqv_refl _) (QPhi.eqv_symm (QPhi.left_distrib _ _ _))).mp
      (QPhi.lt_trans hstep1 hstep2)

-- Helper: exact Lucas-Fibonacci identity `L_{n + 1} = F_{n + 1} + 2 * F_n`.
private theorem lucas_succ_eq_fib_add_two_mul : forall n : Nat,
    lucas (n + 1) = fib (n + 1) + 2 * fib n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    have h1 := lucas_succ_eq_fib_add_two_mul (n + 1)
    have h0 := lucas_succ_eq_fib_add_two_mul n
    change lucas (n + 2) = fib (n + 2) + 2 * fib (n + 1) at h1
    show lucas (n + 2) + lucas (n + 1) = (fib (n + 2) + fib (n + 1)) + 2 * (fib (n + 1) + fib n)
    omega

/-- **Conjecture 18 (Garg 2021):**
For every positive integer `n >= 1` such that `F_n` is even, the Fibonacci word starts at index `0`
with an `(F_n - 1)`-antipower of block length `F_n / 2 + F_{n - 1}`. -/
def Conjecture18 : Prop :=
  forall n : Nat, 1 <= n -> fib n % 2 = 0 ->
    IsKAntipowerAt fibWord 0 (fib n - 1) (fib n / 2 + fib (n - 1))

/-- Conditional asymptotic consequence of Conjecture 18:
if `Conjecture18` holds, then `liminf_{k -> infty} gamma_0(k) / k <= sqrt(5) / 2`, i.e., for every
threshold `K` and tolerance `eps > 0` in `QPhi`, there exists `k >= max K 1` such that
`gammaFib 0 k < k * (sqrt(5) / 2 + eps)`. -/
theorem conjecture18_implies_liminf_sqrt5_div2 (hconj : Conjecture18)
    (K : Nat) (eps : QPhi) (heps : QPhi.lt (QPhi.ofInt 0) eps) :
    Exists fun k : Nat =>
      K <= k /\ 1 <= k /\
      QPhi.lt (QPhi.ofNat (gammaFib 0 k))
        (QPhi.mul (QPhi.ofNat k) (QPhi.add (QPhi.div2 QPhi.sqrt5) eps)) := by
  cases QPhi.archimedean eps heps 3 with
  | intro q hq =>
    let M := Nat.max K (Nat.max q 1)
    have hKM : K <= M := Nat.le_max_left _ _
    have hqM : q <= M := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have h1M : 1 <= M := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    let t := M + 1
    let n := 3 * t
    have hn3 : 3 <= n := by omega
    have hmod3 : n % 3 = 0 := by omega
    have heven : fib n % 2 = 0 := (fib_even_iff_mod_three n).mpr hmod3
    have hM1_lt_fn : M + 1 < fib n := by
      have h1 : M + 1 < fib ((M + 1) + 2) := lt_fib_add_two (M + 1)
      have h2 : fib ((M + 1) + 2) <= fib n := fib_mono (by omega)
      omega
    let k := fib n - 1
    have hK_le : K <= k := by omega
    have h1_le : 1 <= k := by omega
    have hq_le : q <= k := by omega
    let d := fib n / 2 + fib (n - 1)
    have hanti : IsKAntipowerAt fibWord 0 k d := hconj n (by omega) heven
    have hgam_le : gammaFib 0 k <= d := gammaFib_minimal h1_le hanti
    refine Exists.intro k (And.intro hK_le (And.intro h1_le ?_))
    -- Show `d = L_n / 2 = F_n * sqrt(5) / 2 + (-phi)^(-n) = k * sqrt(5) / 2 + sqrt(5) / 2 + (-phi)^(-n)`.
    have h2d_eq_L : 2 * d = lucas n := by
      have hL := lucas_succ_eq_fib_add_two_mul (n - 1)
      have hrew : n - 1 + 1 = n := by omega
      rw [hrew] at hL
      omega
    have hd_eqv_L2 : QPhi.eqv (QPhi.ofNat d) (QPhi.div2 (QPhi.ofNat (lucas n))) := by
      simp only [QPhi.eqv, QPhi.div2, QPhi.ofNat, QPhi.ofInt, <- h2d_eq_L, Int.natCast_mul]
      exact And.intro (by grind) (by grind)
    have hd_decomp : QPhi.eqv (QPhi.ofNat d)
        (QPhi.add (QPhi.mul (QPhi.ofNat k) (QPhi.div2 QPhi.sqrt5))
          (QPhi.add (QPhi.div2 QPhi.sqrt5) (QPhi.negPhiInvPow n))) := by
      have hluc := fib_mul_sqrt5_div2_eq_lucas n
      have hL2 : QPhi.eqv (QPhi.div2 (QPhi.ofNat (lucas n)))
          (QPhi.add (QPhi.div2 (QPhi.mul (QPhi.ofNat (fib n)) QPhi.sqrt5)) (QPhi.negPhiInvPow n)) := by
        have h1 := QPhi.add_congr hluc (QPhi.eqv_refl (QPhi.negPhiInvPow n))
        have h2 : QPhi.eqv (QPhi.add (QPhi.sub (QPhi.div2 (QPhi.ofNat (lucas n))) (QPhi.negPhiInvPow n))
            (QPhi.negPhiInvPow n)) (QPhi.div2 (QPhi.ofNat (lucas n))) := by
          simp only [QPhi.eqv, QPhi.sub, QPhi.add, QPhi.neg, Int.natCast_mul]
          exact And.intro (by grind) (by grind)
        exact QPhi.eqv_symm (QPhi.eqv_trans h1 h2)
      have hfn_eq : fib n = k + 1 := by omega
      have hsplit : QPhi.eqv
          (QPhi.add (QPhi.div2 (QPhi.mul (QPhi.ofNat (fib n)) QPhi.sqrt5)) (QPhi.negPhiInvPow n))
          (QPhi.add (QPhi.mul (QPhi.ofNat k) (QPhi.div2 QPhi.sqrt5))
            (QPhi.add (QPhi.div2 QPhi.sqrt5) (QPhi.negPhiInvPow n))) := by
        simp only [hfn_eq, QPhi.eqv, QPhi.div2, QPhi.add, QPhi.mul, QPhi.ofNat, QPhi.ofInt, Int.natCast_mul]
        exact And.intro (by grind) (by grind)
      exact QPhi.eqv_trans hd_eqv_L2 (QPhi.eqv_trans hL2 hsplit)
    have hneg_lt1 : QPhi.lt (QPhi.negPhiInvPow n) (QPhi.ofInt 1) := by
      by_cases hpar : n % 2 = 0
      . let r := n / 2
        have hnr : n = 2 * r := by omega
        rw [hnr]
        exact (QPhi.lt_congr (QPhi.eqv_symm (QPhi.negPhiInvPow_even r)) (QPhi.eqv_refl _)).mp
          (QPhi.phiInvPow_lt_one (by omega))
      . let r := n / 2
        have hnr : n = 2 * r + 1 := by omega
        rw [hnr]
        have hlt0 : QPhi.lt (QPhi.neg (QPhi.phiInvPow (2 * r + 1))) (QPhi.ofInt 0) :=
          (QPhi.lt_congr (QPhi.eqv_refl _) (by decide : QPhi.eqv (QPhi.neg (QPhi.ofInt 0)) (QPhi.ofInt 0))).mp
            (QPhi.neg_lt_neg_iff.mpr (QPhi.phiInvPow_pos (2 * r + 1)))
        exact QPhi.lt_trans
          ((QPhi.lt_congr (QPhi.eqv_symm (QPhi.negPhiInvPow_odd r)) (QPhi.eqv_refl _)).mp hlt0)
          (by decide : QPhi.lt (QPhi.ofInt 0) (QPhi.ofInt 1))
    have herr_lt3 : QPhi.lt (QPhi.add (QPhi.div2 QPhi.sqrt5) (QPhi.negPhiInvPow n)) (QPhi.ofInt 3) := by
      have h1 := QPhi.add_lt_add (by decide : QPhi.lt (QPhi.div2 QPhi.sqrt5) (QPhi.ofInt 2)) hneg_lt1
      exact (QPhi.lt_congr (QPhi.eqv_refl _) (by decide : QPhi.eqv (QPhi.add (QPhi.ofInt 2) (QPhi.ofInt 1))
        (QPhi.ofInt 3))).mp h1
    have h3_lt_keps : QPhi.lt (QPhi.ofInt 3) (QPhi.mul (QPhi.ofNat k) eps) := by
      have h1 : QPhi.lt (QPhi.ofInt 3) (QPhi.mul (QPhi.ofNat q) eps) :=
        (QPhi.lt_congr (QPhi.eqv_refl _) (QPhi.scaleNat_eqv_mul q eps)).mp hq
      have h2 : QPhi.le (QPhi.mul (QPhi.ofNat q) eps) (QPhi.mul (QPhi.ofNat k) eps) :=
        QPhi.mul_le_mul_of_nonneg_right (QPhi.le_of_lt heps) ((QPhi.ofInt_le_iff _ _).mpr (by omega))
      exact QPhi.lt_of_lt_of_le h1 h2
    have herr_lt_keps := QPhi.lt_trans herr_lt3 h3_lt_keps
    have hd_lt : QPhi.lt (QPhi.ofNat d)
        (QPhi.mul (QPhi.ofNat k) (QPhi.add (QPhi.div2 QPhi.sqrt5) eps)) := by
      have h1 := QPhi.add_lt_add_left herr_lt_keps (QPhi.mul (QPhi.ofNat k) (QPhi.div2 QPhi.sqrt5))
      exact (QPhi.lt_congr (QPhi.eqv_symm hd_decomp) (QPhi.eqv_symm (QPhi.left_distrib _ _ _))).mp h1
    exact QPhi.lt_of_le_of_lt ((QPhi.ofInt_le_iff _ _).mpr (by omega)) hd_lt

end PNP.Garg21FibonacciAntipowersTheorem
