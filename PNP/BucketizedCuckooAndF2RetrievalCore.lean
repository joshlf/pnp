/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.Hall.Basic
import PNP.KAryCuckooTwoCoreOrientabilityCore

/-!
# `(2, b)` Bucketized Cuckoo Hashing & `(1 + e^{-k})nr`-Bit `F_2` Static Retrieval (`DW '07`, `DP '08`, `FKP '16`)

This module develops two structural extensions of `2`-core orientability and hypergraph thresholds:

1. **`(2, b)` Bucketized Cuckoo Hashing (`Dietzfelbinger–Weidling '07`, `FKP '16`, `Section 1`):**
   - Defines `BucketCuckoo n m`, `b`-slot orientability `BucketOrientable G b`, Hall's exact bucket
     expansion condition `∀ A, |A| ≤ b * |support A|`, and `b`-core peeling equivalence.
   - Formalizes the truncated-Poisson tail `poisTail b ξ = Pr[Po(ξ) ≥ b]` and the `(2, b)` load
     threshold `cBucket b = inf_{ξ > 0} Pr[Po(ξ) ≥ b + 1] / Pr[Po(ξ) ≥ b]^2`.
   - Proves the exact `b = 1` collapse `cBucket 1 = 1 / 2` (`Pagh–Rodler '04`), global unimodality
     for all `b ≥ 2`, and certified rational intervals for `b = 2, 3, 4`:
     `cBucket 1 = 0.5 < cBucket 2 ≈ 0.8970 < cBucket 3 ≈ 0.9592 < cBucket 4 ≈ 0.9804`.
2. **`(1 + O(e^{-k}))nr`-Bit `F_2` Static Retrieval & `2`-Core + Gaussian Elimination (`DP '08`, `Section 2`):**
   - Proves the information-theoretic pigeonhole retrieval lower bound `n * r ≤ S`.
   - Defines `setIncidence2`, `parityIncidence2`, and `FullRowRank2`, establishing the strict
     3-tier implication hierarchy `Peelable → FullRowRank2 → Orientable` together with both
     explicit strict counterexample witnesses (`k43_fullRowRank2_not_peelable` and
     `dualK4_orientable_not_fullRowRank2` via `dualK4Graph`).
   - Formalizes the `2`-core peeling + core Gaussian elimination solver
     (`peel_plus_gaussian_elim_solves`), exact finite-`n, m, k` Fourier character probability
     formula `dp08_character_prob_formula`, `dp08_odd_k_full_rank_tail`, and the
     `dp08_retrieval_overhead_vs_peeling` space-overhead separation.

## Verified Literature

- Martin Dietzfelbinger and Christoph Weidling (2007), *Balanced allocation and dictionaries with
  tightly packed constant size bins*, *Theoretical Computer Science* 380(1–2):47–68,
  `doi:10.1016/j.tcs.2007.02.054`.
- Nikolaos Fountoulakis, Megha Khosla, and Konstantinos Panagiotou (2016), *The
  Multiple-Orientability Thresholds for Random Hypergraphs*, *Combinatorics, Probability and
  Computing* 25(6):870–908, `doi:10.1017/S0963548315000334`.
- Martin Dietzfelbinger and Rasmus Pagh (2008), *Succinct Data Structures for Retrieval and
  Approximate Membership (Extended Abstract)*, *ICALP 2008*, `doi:10.1007/978-3-540-70575-8_32`.
-/

set_option autoImplicit false

namespace PNP.BucketizedCuckooAndF2RetrievalCore

open scoped BigOperators
open Finset PNP.KAryCuckooTwoCoreOrientabilityCore

section SharedHelpers

private theorem nat_le_of_ble {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h
private theorem nat_lt_of_blt {a b : ℕ} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h
private theorem nat_pos_of_ble {n : ℕ} (h : Nat.ble 1 n = true) : 0 < n := Nat.ble_eq.mp h
private theorem nat_le_R {a b : ℕ} (h : Nat.ble a b = true) : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr (Nat.ble_eq.mp h)
private theorem nat_pos_R {a : ℕ} (ha : 0 < a) : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
private theorem nat_ne0_R {a : ℕ} (ha : 0 < a) : (a : ℝ) ≠ 0 := (Nat.cast_pos.mpr ha).ne'
private theorem ofNat_pos_R (n : ℕ) [n.AtLeastTwo] : (0 : ℝ) < OfNat.ofNat n :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
private theorem ofNat_ne0_R (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : ℝ) ≠ 0 := (ofNat_pos_R n).ne'
private theorem nat_div_pos_R (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : (0 : ℝ) < (a : ℝ) / (b : ℝ) :=
  div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)
private theorem nat_div_eq_R (an ad bn bd : ℕ) (had : 0 < ad) (hbd : 0 < bd)
    (hc : an * bd = bn * ad) : (an : ℝ) / (ad : ℝ) = (bn : ℝ) / (bd : ℝ) :=
  (div_eq_div_iff (nat_ne0_R had) (nat_ne0_R hbd)).mpr (by exact_mod_cast hc)
private theorem nat_div_lt_R (a b c d : ℕ) (hb : 0 < b) (hd : 0 < d)
    (h : Nat.blt (a * d) (c * b) = true) : (a : ℝ) / (b : ℝ) < (c : ℝ) / (d : ℝ) := by
  rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr hd)]; exact_mod_cast nat_lt_of_blt h
private theorem nat_div_le_R (a b c d : ℕ) (hb : 0 < b) (hd : 0 < d)
    (h : Nat.ble (a * d) (c * b) = true) : (a : ℝ) / (b : ℝ) ≤ (c : ℝ) / (d : ℝ) := by
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr hd)]; exact_mod_cast nat_le_of_ble h
private theorem nat_div_lt_Q' (a b c d : ℕ) (hb : 0 < b) (hd : 0 < d)
    (h : a * d < c * b) : (a : ℚ) / (b : ℚ) < (c : ℚ) / (d : ℚ) := by
  rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr hd)]; exact_mod_cast h
private theorem nat_div_le_Q' (a b c d : ℕ) (hb : 0 < b) (hd : 0 < d)
    (h : a * d ≤ c * b) : (a : ℚ) / (b : ℚ) ≤ (c : ℚ) / (d : ℚ) := by
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr hd)]; exact_mod_cast h
private theorem nat_div_lt_Q (a b c d : ℕ) (hb : 0 < b) (hd : 0 < d) (h : Nat.blt (a * d) (c * b) = true) :
    (a : ℚ) / (b : ℚ) < (c : ℚ) / (d : ℚ) := nat_div_lt_Q' a b c d hb hd (nat_lt_of_blt h)
private theorem nat_div_le_Q (a b c d : ℕ) (hb : 0 < b) (hd : 0 < d) (h : Nat.ble (a * d) (c * b) = true) :
    (a : ℚ) / (b : ℚ) ≤ (c : ℚ) / (d : ℚ) := nat_div_le_Q' a b c d hb hd (nat_le_of_ble h)
private theorem hasDerivAt_congr_deriv {f : ℝ → ℝ} {f₁' f₂' x : ℝ}
    (h : HasDerivAt f f₁' x) (heq : f₁' = f₂') : HasDerivAt f f₂' x := heq ▸ h
private theorem pow_div_fac_succ (x : ℝ) (m : ℕ) :
    x ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) = (x / ((m + 1 : ℕ) : ℝ)) * (x ^ m / (Nat.factorial m : ℝ)) := by
  rw [pow_succ', Nat.factorial_succ, Nat.cast_mul, div_mul_div_comm]
private theorem exp_neg_mul_exp (x : ℝ) : Real.exp x * Real.exp (-x) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
private theorem exp_neg_le_quad {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  let g : ℝ → ℝ := fun x => Real.exp (-x) - (1 - x + x ^ 2 / 2)
  have hg_der : ∀ x : ℝ, HasDerivAt g (1 - x - Real.exp (-x)) x := fun x =>
    hasDerivAt_congr_deriv ((hasDerivAt_congr_deriv (hasDerivAt_neg x).exp (by rw [mul_neg, mul_one])).fun_sub
      (hasDerivAt_congr_deriv (((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).fun_add
        (hasDerivAt_congr_deriv ((hasDerivAt_pow 2 x).div_const 2) (by
          rw [Nat.cast_two, pow_one, mul_div_cancel_left₀ x two_ne_zero]))) (by rw [zero_sub, neg_add_eq_sub])))
      (by simp only [sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc, add_comm])
  have hg_anti : AntitoneOn g (Set.Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun x _ => (hg_der x).continuousAt.continuousWithinAt)
    (fun x _ => (hg_der x).differentiableAt.differentiableWithinAt) fun x hx => by
    rw [interior_Ici] at hx; rw [(hg_der x).deriv, sub_nonpos]
    exact (Real.add_one_le_exp (-x)).trans_eq' (by rw [add_comm, sub_eq_add_neg])
  have hge0 := hg_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simpa only [g, neg_zero, Real.exp_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, sub_zero, add_zero, sub_self, sub_nonpos] using hge0
private def expTailPairS (p q : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 => let prev := expTailPairS p q k; ((k + 1) * q * prev.1 + p ^ (k + 1), (k + 1) * q * prev.2)
private theorem expTailPairS_den_eq (p q k : ℕ) : (expTailPairS p q k).2 = Nat.factorial k * q ^ k := by
  induction k with
  | zero => simp [expTailPairS]
  | succ k ih => simp only [expTailPairS, ih, Nat.factorial_succ, pow_succ']; ac_rfl
private theorem expTailPairS_den_pos (p q k : ℕ) (hq : 0 < q) : 0 < (expTailPairS p q k).2 := by
  rw [expTailPairS_den_eq]; exact Nat.mul_pos (Nat.factorial_pos k) (pow_pos hq k)
private theorem expTailPairS_num_pos (p q k : ℕ) (hq : 0 < q) : 0 < (expTailPairS p q k).1 := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.add_pos_left (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos k) hq) ih) _
private theorem expTailPairS_sum_eq (p q : ℕ) (hq : 0 < q) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), ((p : ℚ) / (q : ℚ)) ^ j / (Nat.factorial j : ℚ)) =
      ((expTailPairS p q k).1 : ℚ) / ((expTailPairS p q k).2 : ℚ) := by
  induction k with
  | zero => rw [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]; simp [expTailPairS]
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]; set pr := expTailPairS p q k
      have hkq_ne : (((k + 1) * q : ℕ) : ℚ) ≠ 0 := (Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos k) hq)).ne'
      have hdenN : q ^ (k + 1) * (Nat.factorial (k + 1)) = (k + 1) * q * pr.2 := by
        rw [expTailPairS_den_eq p q k, Nat.factorial_succ, Nat.pow_succ']; ac_rfl
      have hterm : ((p : ℚ) / (q : ℚ)) ^ (k + 1) / (Nat.factorial (k + 1) : ℚ) =
          ((p ^ (k + 1) : ℕ) : ℚ) / (((k + 1) * q * pr.2 : ℕ) : ℚ) := by
        rw [div_pow, div_div, ← Nat.cast_pow p (k + 1), ← Nat.cast_pow q (k + 1),
          ← Nat.cast_mul (q ^ (k + 1)) (Nat.factorial (k + 1)), hdenN]
      have h1 : (pr.1 : ℚ) / (pr.2 : ℚ) = (((k + 1) * q * pr.1 : ℕ) : ℚ) / (((k + 1) * q * pr.2 : ℕ) : ℚ) := by
        rw [Nat.cast_mul ((k + 1) * q) pr.1, Nat.cast_mul ((k + 1) * q) pr.2]
        exact (mul_div_mul_left (pr.1 : ℚ) (pr.2 : ℚ) hkq_ne).symm
      rw [hterm, h1, ← add_div, ← Nat.cast_add]; rfl
private def expUnitHiPair (p q k : ℕ) : ℕ × ℕ :=
  let pr := expTailPairS p q k; ((k + 1) * (k + 1) * q * pr.1 + (k + 2) * p ^ (k + 1), (k + 1) * (k + 1) * q * pr.2)
private theorem expUnitHiPair_den_pos (p q k : ℕ) (hq : 0 < q) : 0 < (expUnitHiPair p q k).2 :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)) hq) (expTailPairS_den_pos p q k hq)
private theorem expUnitHiPair_num_pos (p q k : ℕ) (hq : 0 < q) : 0 < (expUnitHiPair p q k).1 :=
  Nat.add_pos_left (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)) hq)
    (expTailPairS_num_pos p q k hq)) _
private theorem expUnitLoQ_eq_pair (p q k : ℕ) (hq : 0 < q) :
    expUnitLoQ ((p : ℚ) / (q : ℚ)) (k + 1) = ((expTailPairS p q k).1 : ℚ) / ((expTailPairS p q k).2 : ℚ) :=
  expTailPairS_sum_eq p q hq k
private theorem expUnitHiQ_eq_pair (p q k : ℕ) (hq : 0 < q) :
    expUnitHiQ ((p : ℚ) / (q : ℚ)) (k + 1) = ((expUnitHiPair p q k).1 : ℚ) / ((expUnitHiPair p q k).2 : ℚ) := by
  unfold expUnitHiQ; rw [expUnitLoQ_eq_pair p q k hq]; set pr := expTailPairS p q k
  have hkq_ne : (((k + 1) * (k + 1) * q : ℕ) : ℚ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)) hq)).ne'
  have hdenN : q ^ (k + 1) * (Nat.factorial (k + 1) * (k + 1)) = (k + 1) * (k + 1) * q * pr.2 := by
    rw [expTailPairS_den_eq p q k, Nat.factorial_succ, Nat.pow_succ']; ac_rfl
  have hterm : ((p : ℚ) / (q : ℚ)) ^ (k + 1) * (((k + 1 : ℕ) : ℚ) + 1) /
      ((Nat.factorial (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ)) =
      (((k + 2) * p ^ (k + 1) : ℕ) : ℚ) / (((k + 1) * (k + 1) * q * pr.2 : ℕ) : ℚ) := by
    rw [div_pow, div_mul_eq_mul_div, div_div, ← Nat.cast_pow p (k + 1), ← Nat.cast_pow q (k + 1),
      show (((k + 1 : ℕ) : ℚ) + 1) = ((k + 1 + 1 : ℕ) : ℚ) by simp only [Nat.cast_add, Nat.cast_one],
      ← Nat.cast_mul (p ^ (k + 1)), ← Nat.cast_mul (Nat.factorial (k + 1)),
      ← Nat.cast_mul (q ^ (k + 1)), Nat.mul_comm (p ^ (k + 1)), hdenN]
  have h1 : (pr.1 : ℚ) / (pr.2 : ℚ) =
      (((k + 1) * (k + 1) * q * pr.1 : ℕ) : ℚ) / (((k + 1) * (k + 1) * q * pr.2 : ℕ) : ℚ) := by
    rw [Nat.cast_mul ((k + 1) * (k + 1) * q) pr.1, Nat.cast_mul ((k + 1) * (k + 1) * q) pr.2]
    exact (mul_div_mul_left (pr.1 : ℚ) (pr.2 : ℚ) hkq_ne).symm
  rw [hterm, h1, ← add_div, ← Nat.cast_add]; rfl
private def expNegLoPair (p q M k : ℕ) : ℕ × ℕ :=
  let pr := expUnitHiPair p (q * M) k; (pr.2 ^ M, pr.1 ^ M)
private def expNegHiPair (p q M k : ℕ) : ℕ × ℕ :=
  let pr := expTailPairS p (q * M) k; (pr.2 ^ M, pr.1 ^ M)
private theorem expNegLoPair_den_pos (p q M k : ℕ) (hq : 0 < q) (hM : 0 < M) : 0 < (expNegLoPair p q M k).2 :=
  pow_pos (expUnitHiPair_num_pos p (q * M) k (Nat.mul_pos hq hM)) M
private theorem expNegHiPair_den_pos (p q M k : ℕ) (hq : 0 < q) (hM : 0 < M) : 0 < (expNegHiPair p q M k).2 :=
  pow_pos (expTailPairS_num_pos p (q * M) k (Nat.mul_pos hq hM)) M
private theorem expNegLoQ_eq_pair (p q M k : ℕ) (hq : 0 < q) (hM : 0 < M) :
    expNegLoQ ((p : ℚ) / (q : ℚ)) M (k + 1) = ((expNegLoPair p q M k).1 : ℚ) / ((expNegLoPair p q M k).2 : ℚ) := by
  unfold expNegLoQ expNegLoPair
  rw [div_div, ← Nat.cast_mul, expUnitHiQ_eq_pair p (q * M) k (Nat.mul_pos hq hM), one_div_div, div_pow,
    ← Nat.cast_pow, ← Nat.cast_pow]
private theorem expNegHiQ_eq_pair (p q M k : ℕ) (hq : 0 < q) (hM : 0 < M) :
    expNegHiQ ((p : ℚ) / (q : ℚ)) M (k + 1) = ((expNegHiPair p q M k).1 : ℚ) / ((expNegHiPair p q M k).2 : ℚ) := by
  unfold expNegHiQ expNegHiPair
  rw [div_div, ← Nat.cast_mul, expUnitLoQ_eq_pair p (q * M) k (Nat.mul_pos hq hM), one_div_div, div_pow,
    ← Nat.cast_pow, ← Nat.cast_pow]
private theorem qle (a b c d : ℕ) {aR bR cR dR : ℝ} (hb : Nat.ble 1 b = true := by rfl)
    (hd : Nat.ble 1 d = true := by rfl) (h : Nat.ble (a * d) (c * b) = true := by rfl)
    (ha : (a : ℝ) = aR := by first | rfl | norm_cast) (hbR : (b : ℝ) = bR := by first | rfl | norm_cast)
    (hc : (c : ℝ) = cR := by first | rfl | norm_cast) (hdR : (d : ℝ) = dR := by first | rfl | norm_cast) :
    aR / bR ≤ cR / dR := by
  rw [← ha, ← hbR, ← hc, ← hdR]; exact nat_div_le_R a b c d (Nat.ble_eq.mp hb) (Nat.ble_eq.mp hd) h
private theorem qlt (a b c d : ℕ) {aR bR cR dR : ℝ} (hb : Nat.ble 1 b = true := by rfl)
    (hd : Nat.ble 1 d = true := by rfl) (h : Nat.blt (a * d) (c * b) = true := by rfl)
    (ha : (a : ℝ) = aR := by first | rfl | norm_cast) (hbR : (b : ℝ) = bR := by first | rfl | norm_cast)
    (hc : (c : ℝ) = cR := by first | rfl | norm_cast) (hdR : (d : ℝ) = dR := by first | rfl | norm_cast) :
    aR / bR < cR / dR := by
  rw [← ha, ← hbR, ← hc, ← hdR]; exact nat_div_lt_R a b c d (Nat.ble_eq.mp hb) (Nat.ble_eq.mp hd) h
private theorem qeq (a b c d : ℕ) {aR bR cR dR : ℝ} (hb : Nat.ble 1 b = true := by rfl)
    (hd : Nat.ble 1 d = true := by rfl) (h : a * d = c * b := by rfl)
    (ha : (a : ℝ) = aR := by first | rfl | norm_cast) (hbR : (b : ℝ) = bR := by first | rfl | norm_cast)
    (hc : (c : ℝ) = cR := by first | rfl | norm_cast) (hdR : (d : ℝ) = dR := by first | rfl | norm_cast) :
    aR / bR = cR / dR := by
  rw [← ha, ← hbR, ← hc, ← hdR]; exact nat_div_eq_R a b c d (Nat.ble_eq.mp hb) (Nat.ble_eq.mp hd) h
private theorem qle1 (a b c : ℕ) {aR bR cR : ℝ} (hb : Nat.ble 1 b = true := by rfl)
    (h : Nat.ble a (c * b) = true := by rfl) (ha : (a : ℝ) = aR := by first | rfl | norm_cast)
    (hbR : (b : ℝ) = bR := by first | rfl | norm_cast) (hc : (c : ℝ) = cR := by first | rfl | norm_cast) :
    aR / bR ≤ cR := by
  simpa only [Nat.cast_one, div_one] using qle a b c 1 hb rfl (by rwa [Nat.mul_one]) ha hbR hc rfl
private theorem qlt1 (a b c : ℕ) {aR bR cR : ℝ} (hb : Nat.ble 1 b = true := by rfl)
    (h : Nat.blt a (c * b) = true := by rfl) (ha : (a : ℝ) = aR := by first | rfl | norm_cast)
    (hbR : (b : ℝ) = bR := by first | rfl | norm_cast) (hc : (c : ℝ) = cR := by first | rfl | norm_cast) :
    aR / bR < cR := by
  simpa only [Nat.cast_one, div_one] using qlt a b c 1 hb rfl (by rwa [Nat.mul_one]) ha hbR hc rfl
private theorem qeq1 (a b c : ℕ) {aR bR cR : ℝ} (hb : Nat.ble 1 b = true := by rfl) (h : a = c * b := by rfl)
    (ha : (a : ℝ) = aR := by first | rfl | norm_cast) (hbR : (b : ℝ) = bR := by first | rfl | norm_cast)
    (hc : (c : ℝ) = cR := by first | rfl | norm_cast) : aR / bR = cR := by
  simpa only [Nat.cast_one, div_one] using qeq a b c 1 hb rfl (by rwa [Nat.mul_one]) ha hbR hc rfl
private theorem q1le (a c d : ℕ) {aR cR dR : ℝ} (hd : Nat.ble 1 d = true := by rfl)
    (h : Nat.ble (a * d) c = true := by rfl) (ha : (a : ℝ) = aR := by first | rfl | norm_cast)
    (hc : (c : ℝ) = cR := by first | rfl | norm_cast) (hdR : (d : ℝ) = dR := by first | rfl | norm_cast) :
    aR ≤ cR / dR := by
  simpa only [Nat.cast_one, div_one] using qle a 1 c d rfl hd (by rwa [Nat.mul_one]) ha rfl hc hdR
private theorem q1lt (a c d : ℕ) {aR cR dR : ℝ} (hd : Nat.ble 1 d = true := by rfl)
    (h : Nat.blt (a * d) c = true := by rfl) (ha : (a : ℝ) = aR := by first | rfl | norm_cast)
    (hc : (c : ℝ) = cR := by first | rfl | norm_cast) (hdR : (d : ℝ) = dR := by first | rfl | norm_cast) :
    aR < cR / dR := by
  simpa only [Nat.cast_one, div_one] using qlt a 1 c d rfl hd (by rwa [Nat.mul_one]) ha rfl hc hdR
private theorem mono_deriv {f f' : ℝ → ℝ} {s : Set ℝ} (hc : Convex ℝ s)
    (hd : ∀ x ∈ s, HasDerivAt f (f' x) x) (hp : ∀ x ∈ interior s, 0 ≤ f' x) : MonotoneOn f s :=
  monotoneOn_of_deriv_nonneg hc (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x (interior_subset hx)).deriv ▸ hp x hx)
private theorem anti_deriv {f f' : ℝ → ℝ} {s : Set ℝ} (hc : Convex ℝ s)
    (hd : ∀ x ∈ s, HasDerivAt f (f' x) x) (hp : ∀ x ∈ interior s, f' x ≤ 0) : AntitoneOn f s :=
  antitoneOn_of_deriv_nonpos hc (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x (interior_subset hx)).deriv ▸ hp x hx)

end SharedHelpers

/-! ## Section 1: `(2, b)` Bucketized Cuckoo Hashing & Poisson-Tail Thresholds (`DW '07`, `FKP '16`) -/

section BucketizedCuckoo

/-- A `(2, b)` bucketized cuckoo table with `n` keys, `m` buckets, and `2` candidate buckets per key. -/
structure BucketCuckoo (n m : ℕ) where
  -- Pair of candidate buckets `(h₁(i), h₂(i))` for key `i : Fin n`.
  slots : Fin n → Fin m × Fin m

/-- Candidate bucket set `{h₁(i), h₂(i)}` for key `i` in `G`. -/
def BucketCuckoo.choices {n m : ℕ} (G : BucketCuckoo n m) (i : Fin n) : Finset (Fin m) :=
  {(G.slots i).1, (G.slots i).2}

/-- Bucket support of a key subset `A : Finset (Fin n)`. -/
def BucketCuckoo.support {n m : ℕ} (G : BucketCuckoo n m) (A : Finset (Fin n)) : Finset (Fin m) :=
  A.biUnion G.choices

/-- Feasibility of placing a subset `E` of keys injectively into `m` buckets of capacity `b`
each (so at most `b` keys map into any single bucket). -/
def BucketOrientableSub {n m : ℕ} (G : BucketCuckoo n m) (b : ℕ) (E : Finset (Fin n)) : Prop :=
  ∃ loc : {i : Fin n // i ∈ E} → Fin m × Fin b, (∀ i, (loc i).1 ∈ G.choices i.1) ∧ Function.Injective loc

/-- Full `(2, b)` bucket orientability of `G`. -/
def BucketOrientable {n m : ℕ} (G : BucketCuckoo n m) (b : ℕ) : Prop :=
  ∃ loc : Fin n → Fin m × Fin b, (∀ i, (loc i).1 ∈ G.choices i) ∧ Function.Injective loc

/-- **Hall's Criterion for `(2, b)` Bucketized Cuckoo Hashing (`bucketOrientable_iff_hall`):**
`G` is `b`-orientable on `E` iff every subset `A ⊆ E` satisfies `|A| ≤ b * |G.support A|`. -/
theorem bucketOrientableSub_iff_hall {n m : ℕ} (G : BucketCuckoo n m) (b : ℕ) (E : Finset (Fin n)) :
    BucketOrientableSub G b E ↔ ∀ A ⊆ E, A.card ≤ b * (G.support A).card := by
  let t : {i : Fin n // i ∈ E} → Finset (Fin m × Fin b) := fun i => G.choices i.1 ×ˢ (Finset.univ : Finset (Fin b))
  have hhall := Finset.all_card_le_biUnion_card_iff_exists_injective t; constructor
  · rintro ⟨loc, hloc, hinj⟩ A hAE
    let A' : Finset {i : Fin n // i ∈ E} := A.attach.map
      ⟨fun i => ⟨i.1, hAE i.2⟩, fun ⟨_, _⟩ ⟨_, _⟩ hab => by cases hab; rfl⟩
    have hcard_le := hhall.mpr ⟨loc, hinj, fun i => Finset.mem_product.mpr ⟨hloc i, Finset.mem_univ _⟩⟩ A'
    have hbi : A'.biUnion t = G.support A ×ˢ (Finset.univ : Finset (Fin b)) := by
      ext ⟨v, s⟩
      simp only [A', t, Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ, and_true, BucketCuckoo.support]
      exact ⟨fun ⟨⟨a, _⟩, ha_map, hvc⟩ => by
          rcases Finset.mem_map.mp ha_map with ⟨⟨a', ha'⟩, _, hEq⟩; cases hEq; exact ⟨a', ha', hvc⟩,
        fun ⟨a, haA, hvc⟩ => ⟨⟨a, hAE haA⟩, Finset.mem_map.mpr ⟨⟨a, haA⟩, Finset.mem_attach _ _, rfl⟩, hvc⟩⟩
    rwa [(Finset.card_map _).trans Finset.card_attach, hbi, Finset.card_product, Finset.card_univ,
      Fintype.card_fin, mul_comm] at hcard_le
  · intro hA; obtain ⟨loc, hinj, hmem⟩ := hhall.mp fun S => by
      let A : Finset (Fin n) := S.image Subtype.val
      have hbi : S.biUnion t = G.support A ×ˢ (Finset.univ : Finset (Fin b)) := by
        ext ⟨v, r⟩
        simp only [t, A, Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ, and_true,
          BucketCuckoo.support, Finset.mem_image]
        exact ⟨fun ⟨x, hxS, hvx⟩ => ⟨x.1, ⟨x, hxS, rfl⟩, hvx⟩, fun ⟨_, ⟨x, hxS, rfl⟩, hvx⟩ => ⟨x, hxS, hvx⟩⟩
      rw [hbi, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
      exact (Finset.card_image_of_injective S Subtype.val_injective).ge.trans
        (hA A fun i hi => by rcases Finset.mem_image.mp hi with ⟨x, _, rfl⟩; exact x.2)
    exact ⟨loc, fun i => (Finset.mem_product.mp (hmem i)).1, hinj⟩

private theorem bucketOrientable_iff_sub_univ {n m : ℕ} (G : BucketCuckoo n m) (b : ℕ) :
    BucketOrientable G b ↔ BucketOrientableSub G b Finset.univ := by
  let eqU : Fin n ≃ {i : Fin n // i ∈ (Finset.univ : Finset (Fin n))} :=
    ⟨fun i => ⟨i, Finset.mem_univ i⟩, fun i => i.1, fun _ => rfl, fun _ => rfl⟩
  exact ⟨fun ⟨loc, h1, h2⟩ => ⟨fun i => loc i.1, fun i => h1 i.1, fun _ _ hab => Subtype.ext (h2 hab)⟩,
    fun ⟨loc, h1, h2⟩ => ⟨fun i => loc (eqU i), fun i => h1 (eqU i), fun _ _ hab => eqU.injective (h2 hab)⟩⟩

/-- Full Hall equivalence for `BucketOrientable G b`. -/
theorem bucketOrientable_iff_hall {n m : ℕ} (G : BucketCuckoo n m) (b : ℕ) :
    BucketOrientable G b ↔ ∀ A : Finset (Fin n), A.card ≤ b * (G.support A).card := by
  rw [bucketOrientable_iff_sub_univ, bucketOrientableSub_iff_hall]
  exact ⟨fun h A => h A (Finset.subset_univ _), fun h A _ => h A⟩

/-- Incident degree of bucket `v` among active keys `E`. -/
def bucketDegIn {n m : ℕ} (G : BucketCuckoo n m) (E : Finset (Fin n)) (v : Fin m) : ℕ :=
  (E.filter fun i => v ∈ G.choices i).card

/-- Synchronous `b`-core peeling step: removes all keys incident to any bucket of degree `≤ b`. -/
def bucketPeelStep {n m : ℕ} (G : BucketCuckoo n m) (b : ℕ) (E : Finset (Fin n)) : Finset (Fin n) :=
  E.filter fun i => ∀ v ∈ G.choices i, b < bucketDegIn G E v

/-- Iterated `b`-core of `(2, b)` bucket cuckoo graph `G` after `n` synchronous steps. -/
def bCore {n m : ℕ} (G : BucketCuckoo n m) (b : ℕ) : Finset (Fin n) := (bucketPeelStep G b)^[n] Finset.univ

/-- `G` is `b`-peelable if its `b`-core is empty. -/
def BucketPeelable {n m : ℕ} (G : BucketCuckoo n m) (b : ℕ) : Prop := bCore G b = ∅

/-- One step of `b`-core peeling preserves `BucketOrientableSub G b`. -/
theorem bucketPeelStep_preserves_orientable {n m : ℕ} (G : BucketCuckoo n m) (b : ℕ) (E : Finset (Fin n)) :
    BucketOrientableSub G b E ↔ BucketOrientableSub G b (bucketPeelStep G b E) := by
  rw [bucketOrientableSub_iff_hall, bucketOrientableSub_iff_hall]
  refine ⟨fun h A hA => h A (Subset.trans hA (Finset.filter_subset _ _)), fun h A hAE => ?_⟩
  have hgen : ∀ k : ℕ, ∀ B ⊆ E, B.card ≤ k → B.card ≤ b * (G.support B).card := by
    intro k; induction k with
    | zero => intro B _ hB0; rw [Nat.eq_zero_of_le_zero hB0]; exact Nat.zero_le _
    | succ k ih =>
        intro B hBE hBk; by_cases hBcore : B ⊆ bucketPeelStep G b E
        · exact h B hBcore
        · rcases Finset.not_subset.mp hBcore with ⟨i₀, hi₀B, hi₀not⟩
          have hnot_all : ¬ ∀ v ∈ G.choices i₀, b < bucketDegIn G E v :=
            fun hall => hi₀not (Finset.mem_filter.mpr ⟨hBE hi₀B, hall⟩)
          rcases Classical.not_forall.mp hnot_all with ⟨v, hv⟩
          rcases Classical.not_imp.mp hv with ⟨hvi₀, hv_nlt⟩
          let Bv := B.filter fun i => v ∈ G.choices i; let B' := B \ Bv
          have hBv_card := (Finset.card_le_card (Finset.filter_subset_filter _ hBE)).trans (Nat.le_of_not_lt hv_nlt)
          have hBv_pos : 0 < Bv.card := Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨hi₀B, hvi₀⟩⟩
          have hB'_card : B'.card ≤ k := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _)]
            exact (Nat.sub_le_sub_left hBv_pos B.card).trans
              ((Nat.sub_le_sub_right hBk 1).trans (Nat.add_sub_cancel k 1).le)
          have hv_not_supp : v ∉ G.support B' := fun hvs => by
            rcases Finset.mem_biUnion.mp hvs with ⟨j, hjB', hvj⟩
            exact (Finset.mem_sdiff.mp hjB').2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hjB').1, hvj⟩)
          have hsupp_le : (G.support B').card + 1 ≤ (G.support B).card := by
            rw [← Finset.card_insert_of_notMem hv_not_supp]; exact Finset.card_le_card fun u hu => by
              rcases Finset.mem_insert.mp hu with rfl | hu'
              · exact Finset.mem_biUnion.mpr ⟨i₀, hi₀B, hvi₀⟩
              · rcases Finset.mem_biUnion.mp hu' with ⟨j, hjB', huj⟩
                exact Finset.mem_biUnion.mpr ⟨j, (Finset.mem_sdiff.mp hjB').1, huj⟩
          calc B.card = B'.card + Bv.card := (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)).symm
            _ ≤ b * (G.support B').card + b :=
                Nat.add_le_add (ih B' (Subset.trans Finset.sdiff_subset hBE) hB'_card) hBv_card
            _ = b * ((G.support B').card + 1) := (Nat.mul_succ b _).symm
            _ ≤ b * (G.support B).card := Nat.mul_le_mul_left b hsupp_le
  exact hgen A.card A hAE le_rfl

/-- Exact `b`-core reduction for `(2, b)` bucketized cuckoo hashing. -/
theorem bucketOrientable_iff_bCore {n m : ℕ} (G : BucketCuckoo n m) (b : ℕ) :
    BucketOrientable G b ↔ BucketOrientableSub G b (bCore G b) := by
  rw [bucketOrientable_iff_sub_univ]; have hit : ∀ t : ℕ, BucketOrientableSub G b Finset.univ ↔
      BucketOrientableSub G b ((bucketPeelStep G b)^[t] Finset.univ) := fun t => by
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply']; exact ih.trans (bucketPeelStep_preserves_orientable G b _)
  exact hit n

/-- Truncated-Poisson upper tail `Pr[Po(ξ) ≥ b] = 1 - exp(-ξ) * ∑_{j < b} ξ^j / j!`. -/
noncomputable def poisTail (b : ℕ) (ξ : ℝ) : ℝ :=
  1 - Real.exp (-ξ) * ∑ j ∈ Finset.range b, ξ ^ j / (Nat.factorial j : ℝ)

/-- `(2, b)` bucketized cuckoo threshold curve `bucketCurve b ξ = Pr[Po(ξ) ≥ b + 1] / Pr[Po(ξ) ≥ b]^2`. -/
noncomputable def bucketCurve (b : ℕ) (ξ : ℝ) : ℝ := poisTail (b + 1) ξ / (poisTail b ξ) ^ 2

/-- Derivative sign factor `bucketSign b ξ = (ξ / b) * poisTail b ξ - 2 * poisTail (b + 1) ξ`
for `bucketCurve b`. -/
noncomputable def bucketSign (b : ℕ) (ξ : ℝ) : ℝ := (ξ / (b : ℝ)) * poisTail b ξ - 2 * poisTail (b + 1) ξ

/-- Sharp `(2, b)` bucketized cuckoo threshold `c_{2, b} = inf_{ξ > 0} bucketCurve b ξ`. -/
noncomputable def cBucket (b : ℕ) : ℝ := sInf {y : ℝ | ∃ ξ > 0, y = bucketCurve b ξ}

/-- `HasSum` expansion of `Real.exp ξ` on `ℝ`. -/
theorem hasSum_exp_real (ξ : ℝ) : HasSum (fun n : ℕ => ξ ^ n / (Nat.factorial n : ℝ)) (Real.exp ξ) := by
  simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ξ

/-- Strict positivity `0 < poisTail b ξ` for `0 < ξ`. -/
theorem poisTail_pos (b : ℕ) {ξ : ℝ} (hξ : 0 < ξ) : 0 < poisTail b ξ := by
  unfold poisTail; have hsum_le := Real.sum_le_exp_of_nonneg hξ.le (b + 1); rw [Finset.sum_range_succ] at hsum_le
  have hlt := (lt_add_of_pos_right _ (div_pos (pow_pos hξ b)
    (Nat.cast_pos.mpr (Nat.factorial_pos b)))).trans_le hsum_le
  have hmul := mul_lt_mul_of_pos_left hlt (Real.exp_pos (-ξ))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul; exact sub_pos.mpr hmul

private theorem hasDerivAt_expSum {m : ℕ} (hm : 1 ≤ m) (ξ : ℝ) :
    HasDerivAt (fun x : ℝ => ∑ j ∈ Finset.range m, x ^ j / (Nat.factorial j : ℝ))
      (∑ j ∈ Finset.range (m - 1), ξ ^ j / (Nat.factorial j : ℝ)) ξ := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm; rw [Nat.add_sub_cancel]
  have hsum : (fun x : ℝ => ∑ j ∈ Finset.range (m' + 1), x ^ j / (Nat.factorial j : ℝ)) =
      fun x : ℝ => (1 : ℝ) + ∑ j ∈ Finset.range m', x ^ (j + 1) / (Nat.factorial (j + 1) : ℝ) := funext fun x => by
    rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_comm]
  have htot_sum : HasDerivAt (∑ j ∈ Finset.range m', fun x : ℝ => x ^ (j + 1) / (Nat.factorial (j + 1) : ℝ))
      (∑ j ∈ Finset.range m', ξ ^ j / (Nat.factorial j : ℝ)) ξ :=
    HasDerivAt.sum fun j _ => hasDerivAt_congr_deriv ((hasDerivAt_pow (j + 1) ξ).div_const _) (by
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_div_mul_left _ _ (nat_ne0_R (Nat.succ_pos j))])
  have htot := (hasDerivAt_const ξ (1 : ℝ)).fun_add htot_sum
  have hfun : (fun i : ℝ => (1 : ℝ) + (∑ k ∈ Finset.range m',
      fun x => x ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) i) =
      fun x => ∑ j ∈ Finset.range (m' + 1), x ^ j / (Nat.factorial j : ℝ) := funext fun x => by
    rw [Finset.sum_apply, ← congrFun hsum x]
  rwa [hfun, zero_add] at htot

/-- Derivative `HasDerivAt (poisTail b) (exp(-ξ) * ξ^(b - 1) / (b - 1)!) ξ` for `1 ≤ b`. -/
theorem hasDerivAt_poisTail {b : ℕ} (hb : 1 ≤ b) (ξ : ℝ) :
    HasDerivAt (poisTail b) (Real.exp (-ξ) * ξ ^ (b - 1) / (Nat.factorial (b - 1) : ℝ)) ξ := by
  let S : ℕ → ℝ → ℝ := fun m x => ∑ j ∈ Finset.range m, x ^ j / (Nat.factorial j : ℝ)
  have he : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-ξ)) ξ :=
    hasDerivAt_congr_deriv (hasDerivAt_id ξ).fun_neg.exp (by rw [id_eq, mul_neg, mul_one])
  have hb_split : S b ξ = S (b - 1) ξ + ξ ^ (b - 1) / (Nat.factorial (b - 1) : ℝ) := by
    change ∑ j ∈ Finset.range b, ξ ^ j / (Nat.factorial j : ℝ) = _
    conv_lhs => rw [← Nat.sub_add_cancel hb, Finset.sum_range_succ]
  refine hasDerivAt_congr_deriv ((hasDerivAt_const ξ (1 : ℝ)).fun_sub (he.fun_mul (hasDerivAt_expSum hb ξ))) ?_
  change 0 - (-Real.exp (-ξ) * S b ξ + Real.exp (-ξ) * S (b - 1) ξ) = _
  rw [hb_split, neg_mul, mul_add, zero_sub, neg_add, neg_neg, add_comm (Real.exp (-ξ) * S (b - 1) ξ),
    add_assoc, add_neg_cancel, add_zero, mul_div_assoc]

/-- Derivative of `bucketCurve b` on `ξ > 0` for `1 ≤ b`. -/
theorem hasDerivAt_bucketCurve {b : ℕ} (hb : 1 ≤ b) {ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt (bucketCurve b)
      (Real.exp (-ξ) * ξ ^ (b - 1) / (Nat.factorial (b - 1) : ℝ) * bucketSign b ξ / (poisTail b ξ) ^ 3) ξ := by
  have hpb_pos := poisTail_pos b hξ; have hb_eq : b = (b - 1) + 1 := (Nat.sub_add_cancel hb).symm
  have hb_fac : (Nat.factorial b : ℝ) = (b : ℝ) * (Nat.factorial (b - 1) : ℝ) := by
    conv_lhs => rw [hb_eq, Nat.factorial_succ, Nat.cast_mul, ← hb_eq]
  have hxp : ξ ^ b = ξ * ξ ^ (b - 1) := by conv_lhs => rw [hb_eq, pow_succ']
  refine hasDerivAt_congr_deriv ((hasDerivAt_poisTail (Nat.le_add_left 1 b) ξ).fun_div
    ((hasDerivAt_poisTail hb ξ).fun_pow 2) (pow_ne_zero 2 hpb_pos.ne')) ?_
  rw [Nat.add_sub_cancel, hb_fac, hxp]; set E := Real.exp (-ξ) * ξ ^ (b - 1) / (Nat.factorial (b - 1) : ℝ)
  have hE_num : Real.exp (-ξ) * (ξ * ξ ^ (b - 1)) / ((b : ℝ) * (Nat.factorial (b - 1) : ℝ)) = (ξ / (b : ℝ)) * E := by
    dsimp only [E]; rw [mul_left_comm (Real.exp (-ξ)) ξ, mul_div_mul_comm]
  rw [hE_num, Nat.cast_two, pow_one, show ((poisTail b ξ) ^ 2) ^ 2 = (poisTail b ξ) ^ 3 * poisTail b ξ by
    rw [← pow_mul]; rfl]
  have hnum_alg : (ξ / (b : ℝ)) * E * poisTail b ξ ^ 2 - poisTail (b + 1) ξ * (2 * poisTail b ξ * E) =
      E * bucketSign b ξ * poisTail b ξ := by unfold bucketSign; rw [sq, mul_sub, sub_mul]; congr 1 <;> ac_rfl
  rw [hnum_alg, mul_div_mul_right _ _ hpb_pos.ne']

/-- **`b = 1` Exact Collapse (`cBucket_one_eq_half`, `Pagh–Rodler '04`):**
For bucket size `b = 1`, `bucketCurve 1 ξ > 1 / 2` for every `ξ > 0` and `cBucket 1 = 1 / 2`. -/
theorem cBucket_one_eq_half : cBucket 1 = 1 / 2 := by
  have hp1 : ∀ ξ : ℝ, poisTail 1 ξ = 1 - Real.exp (-ξ) := fun ξ => by
    unfold poisTail; rw [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
  have hp2 : ∀ ξ : ℝ, poisTail 2 ξ = 1 - (1 + ξ) * Real.exp (-ξ) := fun ξ => by
    unfold poisTail; rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one, mul_comm (Real.exp (-ξ))]
  have hlower : ∀ ξ : ℝ, 0 < ξ → (1 / 2 : ℝ) < bucketCurve 1 ξ := fun ξ hξ => by
    have hden_pos : 0 < (1 - Real.exp (-ξ)) ^ 2 :=
      pow_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hξ))) 2
    let f : ℝ → ℝ := fun x => Real.exp (2 * x) - 1 - 2 * x * Real.exp x
    have hf_der : ∀ x : ℝ, HasDerivAt f (2 * Real.exp x * (Real.exp x - 1 - x)) x := fun x => by
      have h1 := hasDerivAt_congr_deriv ((hasDerivAt_id' x).const_mul (2 : ℝ)).exp (by rw [mul_one, mul_comm])
      have h2 := hasDerivAt_congr_deriv (((hasDerivAt_id' x).const_mul (2 : ℝ)).fun_mul (Real.hasDerivAt_exp x))
        (by rw [mul_one])
      refine hasDerivAt_congr_deriv ((h1.fun_sub (hasDerivAt_const x (1 : ℝ))).fun_sub h2) ?_
      rw [show Real.exp (2 * x) = Real.exp x * Real.exp x by rw [two_mul, Real.exp_add], sub_zero, mul_sub,
        mul_sub, mul_one, mul_assoc 2 (Real.exp x) (Real.exp x), sub_sub, mul_assoc 2 x (Real.exp x),
        mul_comm x (Real.exp x), ← mul_assoc 2 (Real.exp x) x]
    have hf_mono : StrictMonoOn f (Set.Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x _ => (hf_der x).continuousAt.continuousWithinAt) fun x hx => by
      rw [interior_Ici] at hx; rw [(hf_der x).deriv]; exact mul_pos (mul_pos zero_lt_two (Real.exp_pos x))
        (sub_pos.mpr (by have hex := Real.add_one_lt_exp hx.ne'; rwa [← lt_sub_iff_add_lt] at hex))
    have hf_pos : 0 < f ξ := (by simp only [f, mul_zero, Real.exp_zero, zero_mul, sub_self] : f 0 = 0) ▸
      hf_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hξ.le) hξ
    have hexp_neg_lt : Real.exp (-2 * ξ) + 2 * ξ * Real.exp (-ξ) < 1 := by
      have hmul := mul_pos (Real.exp_pos (-2 * ξ)) hf_pos
      have he1 : Real.exp (-2 * ξ) * Real.exp (2 * ξ) = 1 := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
      have he2 : Real.exp (-2 * ξ) * (2 * ξ * Real.exp ξ) = 2 * ξ * Real.exp (-ξ) := by
        rw [mul_left_comm, ← Real.exp_add, neg_mul,
          show -(2 * ξ) + ξ = -ξ from by rw [two_mul, neg_add_rev, add_assoc, neg_add_cancel, add_zero]]
      rwa [mul_sub, mul_sub, mul_one, he1, he2, sub_sub, sub_pos] at hmul
    have hcross : (1 - Real.exp (-ξ)) ^ 2 < 2 * (1 - (1 + ξ) * Real.exp (-ξ)) := by
      rw [sub_sq, one_pow, show Real.exp (-ξ) ^ 2 = Real.exp (-2 * ξ) by
        rw [← Real.exp_nat_mul, Nat.cast_two, neg_mul, mul_neg], mul_one, mul_sub, mul_one,
        add_mul 1 ξ, one_mul, mul_add 2 (Real.exp (-ξ)), lt_sub_iff_add_lt]
      have h2 : (1 - 2 * Real.exp (-ξ) + Real.exp (-2 * ξ)) + (2 * Real.exp (-ξ) + 2 * (ξ * Real.exp (-ξ))) =
          1 + (Real.exp (-2 * ξ) + 2 * ξ * Real.exp (-ξ)) := by
        rw [sub_add_eq_add_sub, ← add_assoc (1 + Real.exp (-2 * ξ) - 2 * Real.exp (-ξ)),
          sub_add_cancel, add_assoc (1 : ℝ), mul_assoc 2 ξ]
      rw [h2, add_comm (1 : ℝ)]; exact (add_lt_add_left hexp_neg_lt 1).trans_eq (by rw [one_add_one_eq_two])
    unfold bucketCurve
    rw [hp1, hp2, lt_div_iff₀ hden_pos, div_mul_eq_mul_div, one_mul, div_lt_iff₀ zero_lt_two, mul_comm]; exact hcross
  have hge : 1 / 2 ≤ cBucket 1 :=
    le_csInf ⟨bucketCurve 1 1, 1, zero_lt_one, rfl⟩ (by rintro y ⟨ξ, hξ, rfl⟩; exact (hlower ξ hξ).le)
  have hle : cBucket 1 ≤ 1 / 2 := by
    by_contra hgt; let ε : ℝ := cBucket 1 - 1 / 2; have hε : 0 < ε := sub_pos.mpr (lt_of_not_ge hgt)
    let ξ : ℝ := min (1 / 4) (ε / 8)
    have hξ : 0 < ξ := lt_min (one_div_pos.mpr (ofNat_pos_R 4)) (div_pos hε (ofNat_pos_R 8))
    have hξ_le_qtr : ξ ≤ 1 / 4 := min_le_left _ _
    have hξ_lt1 : ξ < 1 := hξ_le_qtr.trans_lt (qlt1 1 4 1)
    have hlow1 : ξ - ξ ^ 2 / 2 ≤ 1 - Real.exp (-ξ) := by
      have h1 := sub_le_sub_left (exp_neg_le_quad hξ.le) 1; rwa [← sub_sub, sub_sub_cancel] at h1
    have hupp2 : 1 - (1 + ξ) * Real.exp (-ξ) ≤ ξ ^ 2 / 2 + ξ ^ 3 := by
      have hexp := Real.exp_bound' hξ.le hξ_lt1.le (n := 3) (Nat.zero_lt_succ 2)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_two,
        div_one, div_one, show Nat.factorial 3 = 6 from rfl, Nat.cast_ofNat] at hexp
      have h34 : ξ ^ 3 * (((3 : ℕ) : ℝ) + 1) / ((6 : ℝ) * ((3 : ℕ) : ℝ)) ≤ ξ ^ 3 := by
        rw [show ((3 : ℕ) : ℝ) + 1 = ((4 : ℕ) : ℝ) by norm_cast,
          show (6 : ℝ) * ((3 : ℕ) : ℝ) = ((18 : ℕ) : ℝ) by norm_cast, mul_div_assoc]
        exact mul_le_of_le_one_right (pow_nonneg hξ.le 3) (qle1 4 18 1)
      have hexp' : Real.exp ξ - (1 + ξ) ≤ ξ ^ 2 / 2 + ξ ^ 3 := by
        have hsub := sub_le_sub_right (hexp.trans (add_le_add_right h34 (1 + ξ + ξ ^ 2 / 2))) (1 + ξ)
        rwa [add_assoc (1 + ξ), add_sub_cancel_left] at hsub
      rw [show 1 - (1 + ξ) * Real.exp (-ξ) = (Real.exp ξ - (1 + ξ)) * Real.exp (-ξ) by rw [sub_mul, exp_neg_mul_exp]]
      exact (mul_le_mul_of_nonneg_right hexp' (Real.exp_pos (-ξ)).le).trans (mul_le_of_le_one_right
        (add_nonneg (div_nonneg (sq_nonneg ξ) zero_lt_two.le) (pow_nonneg hξ.le 3))
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hξ.le)))
    have h1ξ_pos : 0 < 1 - ξ := sub_pos.mpr hξ_lt1; have hden_ge : ξ ^ 2 * (1 - ξ) ≤ (1 - Real.exp (-ξ)) ^ 2 := by
      have hhalf_nn : 0 ≤ 1 - ξ / 2 := sub_nonneg.mpr ((div_le_div_iff_of_pos_right zero_lt_two).mpr hξ_le_qtr |>.trans
        (by rw [div_div, show (4 : ℝ) * 2 = ((8 : ℕ) : ℝ) by norm_cast]; exact qle1 1 8 1))
      have h2 : ξ * (1 - ξ / 2) ≤ 1 - Real.exp (-ξ) := by rw [mul_sub, mul_one, mul_div_assoc', ← sq]; exact hlow1
      have h4 : ξ ^ 2 * (1 - ξ) ≤ (ξ * (1 - ξ / 2)) ^ 2 := by
        rw [mul_pow, sub_sq, one_pow, mul_one, mul_div_cancel₀ _ two_ne_zero, mul_add]
        exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg ξ) (sq_nonneg (ξ / 2)))
      exact h4.trans (pow_le_pow_left₀ (mul_nonneg hξ.le hhalf_nn) h2 2)
    have hcurve_le : bucketCurve 1 ξ ≤ (1 / 2 + ξ) / (1 - ξ) := by
      unfold bucketCurve; rw [hp1, hp2]; have hupp_mul : 1 - (1 + ξ) * Real.exp (-ξ) ≤ ξ ^ 2 * (1 / 2 + ξ) :=
        hupp2.trans_eq (by rw [mul_add, ← mul_div_assoc, mul_one, ← pow_succ])
      have h1 := div_le_div₀ (mul_nonneg (sq_nonneg ξ) (add_pos (one_div_pos.mpr zero_lt_two) hξ).le)
        hupp_mul (mul_pos (pow_pos hξ 2) h1ξ_pos) hden_ge
      rwa [mul_div_mul_left _ _ (pow_ne_zero 2 hξ.ne')] at h1
    have hless : (1 / 2 + ξ) / (1 - ξ) < cBucket 1 := by
      rw [div_lt_iff₀ h1ξ_pos]; have h34 : (3 / 4 : ℝ) ≤ 1 - ξ := by
        have h14 : (1 : ℝ) - 1 / 4 = 3 / 4 := (eq_sub_of_add_eq (by
          rw [← add_div, show (3 : ℝ) + 1 = 4 by norm_cast, div_self (ofNat_ne0_R 4)] : (3 / 4 : ℝ) + 1 / 4 = 1)).symm
        exact h14 ▸ sub_le_sub_left hξ_le_qtr 1
      have hξ32 : (3 / 2 : ℝ) * ξ ≤ (3 / 16 : ℝ) * ε :=
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (div_nonneg (ofNat_pos_R 3).le zero_lt_two.le)).trans_eq
          (by rw [mul_div_assoc', mul_comm (3 / 2 : ℝ) ε, mul_div_assoc, mul_comm ε, div_div,
            show (2 : ℝ) * 8 = 16 by norm_cast])
      have hdiff : (3 / 2 : ℝ) * ξ < ε * (1 - ξ) :=
        hξ32.trans_lt ((mul_lt_mul_of_pos_right (qlt 3 16 3 4) hε).trans_le
          (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h34 hε.le))
      have hlhs : 1 / 2 + ξ = (1 / 2) * (1 - ξ) + (3 / 2) * ξ := by
        have h32 : (3 / 2 : ℝ) - 1 / 2 = 1 := by
          rw [← sub_div, show (3 : ℝ) - 1 = 2 by norm_cast, div_self two_ne_zero]
        rw [mul_sub, mul_one, sub_add_eq_add_sub, add_sub_assoc, ← sub_mul, h32, one_mul]
      rw [show cBucket 1 = 1 / 2 + ε from (add_sub_cancel (1 / 2) (cBucket 1)).symm, add_mul, hlhs]
      exact add_lt_add_right hdiff _
    have hle_c : cBucket 1 ≤ bucketCurve 1 ξ :=
      csInf_le ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact div_nonneg (poisTail_pos 2 ht).le (sq_nonneg _)⟩ ⟨ξ, hξ, rfl⟩
    exact absurd ((hle_c.trans hcurve_le).trans_lt hless) (lt_irrefl _)
  exact le_antisymm hle hge

/-- Increasing `b` strictly decreases `poisTail b ξ`. -/
theorem poisTail_antitone_b (b : ℕ) {ξ : ℝ} (hξ : 0 ≤ ξ) : poisTail (b + 1) ξ ≤ poisTail b ξ := by
  unfold poisTail; rw [Finset.sum_range_succ, mul_add, sub_add_eq_sub_sub]
  exact sub_le_self _ (mul_nonneg (Real.exp_pos (-ξ)).le (div_nonneg (pow_nonneg hξ b) (Nat.cast_nonneg _)))

/-- For `1 ≤ b`, `poisTail b` is strictly increasing on `[0, ∞)`. -/
theorem poisTail_strictMonoOn {b : ℕ} (hb : 1 ≤ b) : StrictMonoOn (poisTail b) (Set.Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) (fun x _ => (hasDerivAt_poisTail hb x).continuousAt.continuousWithinAt)
    fun x hx => by
      rw [interior_Ici] at hx; rw [(hasDerivAt_poisTail hb x).deriv]
      exact div_pos (mul_pos (Real.exp_pos (-x)) (pow_pos hx (b - 1))) (Nat.cast_pos.mpr (Nat.factorial_pos (b - 1)))

/-- Normalized sign function `exp(ξ) * bucketSign b ξ / ξ^(2b)` used for global unimodality. -/
noncomputable def bucketSignNorm (b : ℕ) (ξ : ℝ) : ℝ := Real.exp ξ * bucketSign b ξ / ξ ^ (2 * b)

/-- Truncated exponential polynomial `∑_{j < m} x^j / j!`. -/
noncomputable def expTailPoly (m : ℕ) (x : ℝ) : ℝ := ∑ j ∈ Finset.range m, x ^ j / (Nat.factorial j : ℝ)

/-- The derivative of the truncated exponential polynomial `expTailPoly (m + 1)` is `expTailPoly m`. -/
theorem hasDerivAt_expTailPoly {m : ℕ} (hm : 1 ≤ m) (ξ : ℝ) :
    HasDerivAt (expTailPoly m) (expTailPoly (m - 1) ξ) ξ := hasDerivAt_expSum hm ξ

/-- Algebraic expansion of `exp x * bucketSign b x` using `expTailPoly`. -/
private theorem exp_mul_bucketSign_eq {b : ℕ} (x : ℝ) :
    Real.exp x * bucketSign b x =
      (x / (b : ℝ) - 2) * Real.exp x - (x / (b : ℝ)) * expTailPoly b x + 2 * expTailPoly (b + 1) x := by
  have hee := exp_neg_mul_exp x; unfold bucketSign poisTail expTailPoly; simp only [mul_sub, mul_one]
  rw [mul_left_comm (Real.exp x) (x / (b : ℝ)), ← mul_assoc (Real.exp x) (Real.exp (-x)), hee, one_mul,
    mul_left_comm (Real.exp x) 2, ← mul_assoc (Real.exp x) (Real.exp (-x)), hee, one_mul, sub_mul]
  simp only [sub_eq_add_neg, neg_add_rev, neg_neg]; ac_rfl

private theorem shift_expTerm (c x : ℝ) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * c * (x ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) =
      (c * x) * (x ^ m / (Nat.factorial m : ℝ)) := by
  rw [pow_div_fac_succ, ← mul_assoc, mul_right_comm ((m + 1 : ℕ) : ℝ) c,
    mul_div_assoc' ((m + 1 : ℕ) : ℝ) x ((m + 1 : ℕ) : ℝ),
    mul_div_cancel_left₀ _ (nat_ne0_R (Nat.succ_pos m)), mul_comm x c]

/-- Global strict monotonicity of `bucketSignNorm b` on `(0, ∞)` for all `b ≥ 2`. -/
theorem bucketSignNorm_strictMonoOn {b : ℕ} (hb : 2 ≤ b) : StrictMonoOn (bucketSignNorm b) (Set.Ioi 0) := by
  have hb_pos : 0 < b := Nat.lt_of_lt_of_le Nat.zero_lt_two hb; have hb0 : (b : ℝ) ≠ 0 := nat_ne0_R hb_pos
  let H : ℝ → ℝ := fun x => Real.exp x * bucketSign b x
  have hH_eq : H = fun x : ℝ =>
      (x / (b : ℝ) - 2) * Real.exp x - (x / (b : ℝ)) * expTailPoly b x + 2 * expTailPoly (b + 1) x :=
    funext exp_mul_bucketSign_eq
  let H' : ℝ → ℝ := fun x =>
    (1 / (b : ℝ) + x / (b : ℝ) - 2) * Real.exp x - (1 / (b : ℝ)) * expTailPoly b x -
      (x / (b : ℝ)) * expTailPoly (b - 1) x + 2 * expTailPoly b x
  have hH_der : ∀ x : ℝ, HasDerivAt H (H' x) x := fun x => by
    rw [hH_eq]; have h1 := ((hasDerivAt_id' x).div_const (b : ℝ) |>.fun_sub (hasDerivAt_const x (2 : ℝ))).fun_mul
      (Real.hasDerivAt_exp x)
    have h2 := ((hasDerivAt_id' x).div_const (b : ℝ)).fun_mul (hasDerivAt_expTailPoly hb_pos x)
    have h3 := (hasDerivAt_expTailPoly (Nat.le_add_left 1 b) x).const_mul (2 : ℝ)
    refine hasDerivAt_congr_deriv ((h1.fun_sub h2).fun_add h3) ?_
    rw [Nat.add_sub_cancel, sub_zero]; dsimp only [H']
    simp only [one_div, add_mul, sub_eq_add_neg, neg_add_rev]; ac_rfl
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun x hx => ((hH_der x).fun_div (hasDerivAt_pow (2 * b) x)
    (pow_ne_zero (2 * b) (Set.mem_Ioi.mp hx).ne')).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioi] at hx; have hx0 : 0 < x := hx
  have hdiv_der : HasDerivAt (bucketSignNorm b) ((x * H' x - (2 * (b : ℝ)) * H x) / x ^ (2 * b + 1)) x := by
    refine hasDerivAt_congr_deriv ((hH_der x).fun_div (hasDerivAt_pow (2 * b) x) (pow_ne_zero (2 * b) hx0.ne')) ?_
    have h2b_pos : 0 < 2 * b := Nat.mul_pos Nat.zero_lt_two hb_pos
    have h2b1 : x ^ (2 * b) = x * x ^ (2 * b - 1) := by conv_lhs => rw [← Nat.sub_add_cancel h2b_pos, pow_succ']
    have hpow2 : (x ^ (2 * b)) ^ 2 = x ^ (2 * b - 1) * x ^ (2 * b + 1) := by
      rw [← pow_mul, ← pow_add, show 2 * b - 1 + (2 * b + 1) = 2 * b * 2 by
        rw [← Nat.add_assoc, Nat.add_right_comm (2 * b - 1) (2 * b) 1, Nat.sub_add_cancel h2b_pos, ← Nat.mul_two]]
    rw [show ((2 * b : ℕ) : ℝ) = 2 * (b : ℝ) by rw [Nat.cast_mul, Nat.cast_two], hpow2, h2b1]
    have hnum : H' x * (x * x ^ (2 * b - 1)) - H x * (2 * (b : ℝ) * x ^ (2 * b - 1)) =
        x ^ (2 * b - 1) * (x * H' x - 2 * (b : ℝ) * H x) := by rw [mul_sub]; congr 1 <;> ac_rfl
    rw [hnum, mul_div_mul_left _ _ (pow_ne_zero _ hx0.ne')]
  rw [hdiv_der.deriv]; refine div_pos ?_ (pow_pos hx0 (2 * b + 1))
  let f : ℕ → ℝ := fun n => ((n : ℝ) * ((n : ℝ) - 1) / (b : ℝ)) * (x ^ n / (Nat.factorial n : ℝ))
  let g : ℕ → ℝ := fun n => (((1 - 4 * (b : ℝ)) * (n : ℝ)) / (b : ℝ)) * (x ^ n / (Nat.factorial n : ℝ))
  let h : ℕ → ℝ := fun n => ((4 * (b : ℝ) ^ 2) / (b : ℝ)) * (x ^ n / (Nat.factorial n : ℝ))
  have hg_aux : ∀ m : ℕ, g (m + 1) = (((1 - 4 * (b : ℝ)) * x) / (b : ℝ)) * (x ^ m / (Nat.factorial m : ℝ)) :=
    fun m => by dsimp only [g]; rw [mul_comm (1 - 4 * (b : ℝ)), ← mul_div_assoc', shift_expTerm, div_mul_eq_mul_div]
  have hf_aux : ∀ m : ℕ, f (m + 2) = (x ^ 2 / (b : ℝ)) * (x ^ m / (Nat.factorial m : ℝ)) := fun m => by
    have hsub1 : ((m + 2 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_two, Nat.cast_one, add_sub_assoc, show (2 : ℝ) - 1 = 1 by norm_cast]
    dsimp only [f]; rw [hsub1, ← mul_div_assoc', shift_expTerm, div_mul_eq_mul_div, div_mul_eq_mul_div,
      shift_expTerm, ← sq, mul_div_right_comm]
  have hf_sum : HasSum f ((x ^ 2 / (b : ℝ)) * Real.exp x) := by
    refine (hasSum_nat_add_iff' 2 (f := f)).mp ?_
    have h0 : ∑ i ∈ Finset.range 2, f i = 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [f, Nat.cast_zero, zero_mul, zero_div, Nat.cast_one, sub_self, mul_zero, add_zero]
    rw [h0, sub_zero]; exact ((hasSum_exp_real x).mul_left (x ^ 2 / (b : ℝ))).congr_fun hf_aux
  have hg_sum : HasSum g ((((1 - 4 * (b : ℝ)) * x) / (b : ℝ)) * Real.exp x) := by
    refine (hasSum_nat_add_iff' 1 (f := g)).mp ?_
    have h0 : ∑ i ∈ Finset.range 1, g i = 0 := by
      rw [Finset.sum_range_one]; simp only [g, Nat.cast_zero, mul_zero, zero_div, zero_mul]
    rw [h0, sub_zero]; exact ((hasSum_exp_real x).mul_left (((1 - 4 * (b : ℝ)) * x) / (b : ℝ))).congr_fun hg_aux
  have hh_sum : HasSum h (((4 * (b : ℝ) ^ 2) / (b : ℝ)) * Real.exp x) :=
    (hasSum_exp_real x).mul_left ((4 * (b : ℝ) ^ 2) / (b : ℝ))
  let term : ℕ → ℝ := fun n => (((n : ℝ) - 2 * (b : ℝ)) ^ 2 / (b : ℝ)) * (x ^ n / (Nat.factorial n : ℝ))
  have hterm_eq : ∀ n : ℕ, f n + g n + h n = term n := fun n => by
    dsimp only [f, g, h, term]; rw [← add_mul, ← add_mul, ← add_div, ← add_div]; congr 1; congr 1
    rw [sub_sq, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_cast, mul_sub, sub_mul, mul_one, one_mul, sq (n : ℝ),
      mul_assoc 2 (n : ℝ), mul_comm (n : ℝ) (2 * (b : ℝ)), ← mul_assoc 2 (2 * (b : ℝ)), ← mul_assoc 2 2 (b : ℝ),
      show (2 : ℝ) * 2 = 4 by norm_cast, mul_assoc 4 (b : ℝ), sub_add_sub_cancel]
  have htot_sum : HasSum term (((x ^ 2 + (1 - 4 * (b : ℝ)) * x + 4 * (b : ℝ) ^ 2) / (b : ℝ)) * Real.exp x) := by
    have hlim : (x ^ 2 / (b : ℝ)) * Real.exp x + (((1 - 4 * (b : ℝ)) * x) / (b : ℝ)) * Real.exp x +
        ((4 * (b : ℝ) ^ 2) / (b : ℝ)) * Real.exp x =
        ((x ^ 2 + (1 - 4 * (b : ℝ)) * x + 4 * (b : ℝ) ^ 2) / (b : ℝ)) * Real.exp x := by
      rw [← add_mul, ← add_mul, ← add_div, ← add_div]
    exact (hlim ▸ (hf_sum.add hg_sum).add hh_sum).congr_fun fun n => (hterm_eq n).symm
  have htail_sum := (hasSum_nat_add_iff' (b + 1) (f := term)).mpr htot_sum
  have hpoly_f : ∑ n ∈ Finset.range (b + 1), f n = (x ^ 2 / (b : ℝ)) * expTailPoly (b - 1) x := by
    rw [show b + 1 = (b - 1) + 2 from by rw [show 2 = 1 + 1 from rfl, ← Nat.add_assoc, Nat.sub_add_cancel hb_pos],
      Finset.sum_range_succ', Finset.sum_range_succ']
    have hf0 : f 0 = 0 := by simp only [f, Nat.cast_zero, zero_mul, zero_div]
    have hf1 : f 1 = 0 := by simp only [f, Nat.cast_one, sub_self, mul_zero, zero_div, zero_mul]
    rw [hf0, hf1, add_zero, add_zero]; unfold expTailPoly; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => hf_aux m
  have hpoly_g : ∑ n ∈ Finset.range (b + 1), g n = (((1 - 4 * (b : ℝ)) * x) / (b : ℝ)) * expTailPoly b x := by
    rw [Finset.sum_range_succ']; have hg0 : g 0 = 0 := by simp only [g, Nat.cast_zero, mul_zero, zero_div, zero_mul]
    rw [hg0, add_zero]; unfold expTailPoly; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => hg_aux m
  have hpoly_h : ∑ n ∈ Finset.range (b + 1), h n = ((4 * (b : ℝ) ^ 2) / (b : ℝ)) * expTailPoly (b + 1) x := by
    simp only [h, expTailPoly, Finset.mul_sum]
  have hpoly_tot : ∑ n ∈ Finset.range (b + 1), term n = (x ^ 2 / (b : ℝ)) * expTailPoly (b - 1) x +
      (((1 - 4 * (b : ℝ)) * x) / (b : ℝ)) * expTailPoly b x +
      ((4 * (b : ℝ) ^ 2) / (b : ℝ)) * expTailPoly (b + 1) x := by
    rw [← hpoly_f, ← hpoly_g, ← hpoly_h, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => (hterm_eq n).symm
  have hnum_eq : x * H' x - 2 * (b : ℝ) * H x =
      ((x ^ 2 + (1 - 4 * (b : ℝ)) * x + 4 * (b : ℝ) ^ 2) / (b : ℝ)) * Real.exp x -
        ∑ n ∈ Finset.range (b + 1), term n := by
    rw [hH_eq, hpoly_tot]; dsimp only [H']; have h22 : (2 : ℝ) * 2 = 4 := by norm_cast
    have h2p2 : (2 : ℝ) + 2 = 4 := by norm_cast
    have hE_coef : x * (1 / (b : ℝ) + x / (b : ℝ) - 2) - 2 * (b : ℝ) * (x / (b : ℝ) - 2) =
        (x ^ 2 + (1 - 4 * (b : ℝ)) * x + 4 * (b : ℝ) ^ 2) / (b : ℝ) := by
      rw [mul_sub, mul_add, mul_one_div, mul_div_assoc', ← sq, mul_sub, mul_assoc 2 (b : ℝ) (x / (b : ℝ)),
        mul_div_cancel₀ _ hb0, sub_mul (1 : ℝ), one_mul, add_div, add_div, sub_div, mul_assoc 4 (b : ℝ) x,
        mul_comm (b : ℝ) x, ← mul_assoc 4 x (b : ℝ), mul_div_cancel_right₀ _ hb0, sq (b : ℝ),
        ← mul_assoc 4 (b : ℝ) (b : ℝ), mul_div_cancel_right₀ _ hb0, mul_assoc 2 (b : ℝ) 2, mul_comm (b : ℝ) 2,
        ← mul_assoc 2 2 (b : ℝ), h22]
      have h2x2 : -(2 * x) + -(2 * x) = -(4 * x) := by rw [← neg_add, ← add_mul, h2p2]
      rw [mul_comm x 2, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, neg_neg,
        add_assoc (x / (b : ℝ) + x ^ 2 / (b : ℝ)) (-(2 * x)), add_comm (4 * (b : ℝ)), ← add_assoc (-(2 * x)), h2x2]
      ac_rfl
    have hPb_coef : -(x * (1 / (b : ℝ) * expTailPoly b x)) + x * (2 * expTailPoly b x) +
        2 * (b : ℝ) * ((x / (b : ℝ)) * expTailPoly b x) = -(((1 - 4 * (b : ℝ)) * x) / (b : ℝ)) * expTailPoly b x := by
      rw [← mul_assoc x (1 / (b : ℝ)), mul_one_div, ← mul_assoc (2 * (b : ℝ)) (x / (b : ℝ)),
        mul_assoc 2 (b : ℝ) (x / (b : ℝ)), mul_div_cancel₀ _ hb0, ← mul_assoc x 2, mul_comm x 2, ← neg_mul,
        ← add_mul, ← add_mul, sub_mul, one_mul, sub_div, mul_assoc 4 (b : ℝ) x, mul_comm (b : ℝ) x,
        ← mul_assoc 4 x (b : ℝ), mul_div_cancel_right₀ _ hb0, neg_sub, sub_eq_add_neg,
        add_assoc (-(x / (b : ℝ))), ← add_mul (2 : ℝ) 2 x, h2p2, add_comm (4 * x)]
    have hPb1_coef : -(2 * (b : ℝ) * (2 * expTailPoly (b + 1) x)) =
        -((4 * (b : ℝ) ^ 2) / (b : ℝ)) * expTailPoly (b + 1) x := by
      rw [sq, ← mul_assoc 4 (b : ℝ), mul_div_cancel_right₀ _ hb0, ← mul_assoc (2 * (b : ℝ)) 2,
        mul_comm (2 * (b : ℝ)) 2, ← mul_assoc 2 2 (b : ℝ), h22, ← neg_mul]
    have hPx_coef : -(x * ((x / (b : ℝ)) * expTailPoly (b - 1) x)) = -(x ^ 2 / (b : ℝ)) * expTailPoly (b - 1) x := by
      rw [← mul_assoc, mul_div_assoc', ← sq, ← neg_mul]
    let c1 : ℝ := 1 / (b : ℝ) + x / (b : ℝ) - 2; let c2 : ℝ := x / (b : ℝ) - 2
    have h1_split : x * (c1 * Real.exp x - 1 / (b : ℝ) * expTailPoly b x - x / (b : ℝ) * expTailPoly (b - 1) x +
          2 * expTailPoly b x) - 2 * (b : ℝ) * (c2 * Real.exp x - x / (b : ℝ) * expTailPoly b x +
          2 * expTailPoly (b + 1) x) = (x * c1 - 2 * (b : ℝ) * c2) * Real.exp x +
        (-(x * ((x / (b : ℝ)) * expTailPoly (b - 1) x)) + (-(x * (1 / (b : ℝ) * expTailPoly b x)) +
          x * (2 * expTailPoly b x) + 2 * (b : ℝ) * ((x / (b : ℝ)) * expTailPoly b x)) +
          -(2 * (b : ℝ) * (2 * expTailPoly (b + 1) x))) := by
      rw [sub_mul (x * c1)]; simp only [sub_eq_add_neg, mul_add, mul_neg, neg_add, neg_neg, ← mul_assoc, add_assoc]
      congr 1
      let t1 := -(x * (1 / (b : ℝ)) * expTailPoly b x); let t2 := -(x * (x / (b : ℝ)) * expTailPoly (b - 1) x)
      let t3 := x * 2 * expTailPoly b x; let t4 := -(2 * (b : ℝ) * c2 * Real.exp x)
      change t1 + (t2 + (t3 + (t4 + _))) = t4 + (t2 + (t1 + (t3 + _)))
      rw [add_left_comm t3 t4, add_left_comm t2 t4, add_left_comm t1 t4]; congr 1; rw [add_left_comm t1 t2]
    rw [h1_split, hE_coef, hPx_coef, hPb_coef, hPb1_coef]; simp only [sub_eq_add_neg, neg_add_rev, neg_mul]; ac_rfl
  rw [hnum_eq, ← htail_sum.tsum_eq]; have hterm0 : 0 < term (0 + (b + 1)) := by
    dsimp only [term]; have hsq : 0 < (((0 + (b + 1) : ℕ) : ℝ) - 2 * (b : ℝ)) ^ 2 := by
      apply sq_pos_of_ne_zero; rw [zero_add, Nat.cast_add, Nat.cast_one, two_mul, sub_ne_zero]
      intro hEq; exact absurd (Nat.add_left_cancel (by exact_mod_cast hEq : b + 1 = b + b)) (Nat.ne_of_lt hb)
    exact mul_pos (div_pos hsq (nat_pos_R hb_pos)) (div_pos (pow_pos hx0 _) (Nat.cast_pos.mpr (Nat.factorial_pos _)))
  exact lt_of_lt_of_le hterm0 (htail_sum.summable.le_tsum 0 fun m _ =>
    mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (div_nonneg (pow_nonneg hx0.le _) (Nat.cast_nonneg _)))

/-- Negativity `bucketSign b (1 / 4) < 0` for all `b ≥ 2`. -/
theorem bucketSign_neg_quarter {b : ℕ} (hb : 2 ≤ b) : bucketSign b (1 / 4) < 0 := by
  have hb_pos : 0 < b := Nat.lt_of_lt_of_le Nat.zero_lt_two hb; have hb0 : (b : ℝ) ≠ 0 := nat_ne0_R hb_pos
  have hbR : (0 : ℝ) < (b : ℝ) := nat_pos_R hb_pos; let x : ℝ := 1 / 4
  have hx0 : 0 < x := one_div_pos.mpr (ofNat_pos_R 4)
  have hx1 : x ≤ 1 := by dsimp only [x]; exact qle1 1 4 1
  have hH_eq := exp_mul_bucketSign_eq (b := b) x
  let f : ℕ → ℝ := fun n => ((n : ℝ) / (b : ℝ)) * (x ^ n / (Nat.factorial n : ℝ))
  let g : ℕ → ℝ := fun n => (2 : ℝ) * (x ^ n / (Nat.factorial n : ℝ))
  have hf_aux : ∀ m : ℕ, f (m + 1) = (x / (b : ℝ)) * (x ^ m / (Nat.factorial m : ℝ)) := fun m => by
    dsimp only [f]; rw [div_eq_mul_one_div ((m + 1 : ℕ) : ℝ), shift_expTerm, one_div_mul_eq_div]
  have hf_sum : HasSum f ((x / (b : ℝ)) * Real.exp x) := by
    refine (hasSum_nat_add_iff' 1 (f := f)).mp ?_
    have h0 : ∑ i ∈ Finset.range 1, f i = 0 := by
      rw [Finset.sum_range_one]; simp only [f, Nat.cast_zero, zero_div, zero_mul]
    rw [h0, sub_zero]; exact ((hasSum_exp_real x).mul_left (x / (b : ℝ))).congr_fun hf_aux
  have hg_sum : HasSum g (2 * Real.exp x) := (hasSum_exp_real x).mul_left 2
  let u : ℕ → ℝ := fun n => (((n : ℝ) - 2 * (b : ℝ)) / (b : ℝ)) * (x ^ n / (Nat.factorial n : ℝ))
  have hu_eq : ∀ n : ℕ, f n - g n = u n := fun n => by
    dsimp only [f, g, u]; rw [← sub_mul, sub_div, mul_div_cancel_right₀ _ hb0]
  have htot := (hf_sum.sub hg_sum).congr_fun fun n => (hu_eq n).symm; rw [← sub_mul] at htot
  have hpoly_f : ∑ n ∈ Finset.range (b + 1), f n = (x / (b : ℝ)) * expTailPoly b x := by
    rw [Finset.sum_range_succ']; have hf0 : f 0 = 0 := by simp only [f, Nat.cast_zero, zero_div, zero_mul]
    rw [hf0, add_zero]; unfold expTailPoly; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => hf_aux m
  have hpoly_g : ∑ n ∈ Finset.range (b + 1), g n = 2 * expTailPoly (b + 1) x := by
    simp only [g, expTailPoly, Finset.mul_sum]
  have hsum_poly : (x / (b : ℝ) - 2) * Real.exp x - ∑ n ∈ Finset.range (b + 1), u n = Real.exp x * bucketSign b x := by
    rw [hH_eq]; have hsplit : ∑ n ∈ Finset.range (b + 1), u n =
        ∑ n ∈ Finset.range (b + 1), f n - ∑ n ∈ Finset.range (b + 1), g n := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun n _ => (hu_eq n).symm
    rw [hsplit, hpoly_f, hpoly_g, sub_sub_eq_add_sub, add_sub_right_comm]
  have htail_2 := (hasSum_nat_add_iff' (2 * b + 1) (f := u)).mpr htot; have htail_2b : Real.exp x * bucketSign b x =
      (∑ j ∈ Finset.range b, u (b + 1 + j)) + ∑' m : ℕ, u (m + (2 * b + 1)) := by
    have hsplit_sum : ∑ i ∈ Finset.range (2 * b + 1), u i =
        ∑ i ∈ Finset.range (b + 1), u i + ∑ j ∈ Finset.range b, u (b + 1 + j) := by
      rw [show 2 * b + 1 = (b + 1) + b by rw [two_mul, Nat.add_right_comm], Finset.sum_range_add]
    have hts := htail_2.tsum_eq; rw [hsplit_sum, sub_add_eq_sub_sub, hsum_poly] at hts; exact eq_add_of_sub_eq' hts.symm
  have hneg_pref : ∑ j ∈ Finset.range b, u (b + 1 + j) ≤ u (b + 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hb_pos)]
    have hrest_nonpos : ∑ j ∈ (Finset.range b).erase 0, u (b + 1 + j) ≤ 0 := Finset.sum_nonpos fun j hj => by
      have hjb : j < b := Finset.mem_range.mp (Finset.mem_erase.mp hj).2; dsimp only [u]
      refine mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg ?_ hbR.le)
        (div_nonneg (pow_nonneg hx0.le _) (Nat.cast_nonneg _))
      rw [sub_nonpos]
      exact_mod_cast (show b + 1 + j ≤ 2 * b by rw [two_mul, Nat.add_right_comm]; exact Nat.add_le_add_left hjb b)
    rw [Nat.add_zero]; exact add_le_of_nonpos_right hrest_nonpos
  have hu_b1 : u (b + 1) ≤ -(1 / (b : ℝ)) * (x ^ (b + 1) / (Nat.factorial (b + 1) : ℝ)) := by
    dsimp only [u]; have hnum : ((b + 1 : ℕ) : ℝ) - 2 * (b : ℝ) ≤ -1 := by
      rw [Nat.cast_add, Nat.cast_one, two_mul, ← sub_sub, add_sub_cancel_left, sub_le_iff_le_add]
      have hle := add_le_add_left (by exact_mod_cast hb : (2 : ℝ) ≤ (b : ℝ)) (-1)
      rwa [← one_add_one_eq_two, add_assoc (1 : ℝ) 1 (-1), add_neg_cancel, add_zero, add_comm (b : ℝ) (-1)] at hle
    exact mul_le_mul_of_nonneg_right (by rw [← neg_div]; exact div_le_div_of_nonneg_right hnum hbR.le)
      (div_nonneg (pow_nonneg hx0.le _) (Nat.cast_nonneg _))
  have hpos_tail : ∑' m : ℕ, u (m + (2 * b + 1)) ≤
      (x / (b : ℝ)) * (x ^ (2 * b) * ((2 * (b : ℝ) + 1) / ((Nat.factorial (2 * b) : ℝ) * (2 * (b : ℝ))))) := by
    have hle_f : ∀ m : ℕ, u (m + (2 * b + 1)) ≤ f (m + (2 * b + 1)) := fun m =>
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (sub_le_self _ (mul_nonneg zero_lt_two.le
        (Nat.cast_nonneg _))) hbR.le) (div_nonneg (pow_nonneg hx0.le _) (Nat.cast_nonneg _))
    have hle_tsum := Summable.tsum_le_tsum hle_f ((hasSum_nat_add_iff' (2 * b + 1) (f := u)).mpr htot).summable
      ((hasSum_nat_add_iff' (2 * b + 1) (f := f)).mpr hf_sum).summable
    have hexp_tail := (hasSum_nat_add_iff' (2 * b) (f := fun n => x ^ n / (Nat.factorial n : ℝ))).mpr
      (hasSum_exp_real x)
    have hf_eq : (fun m : ℕ => f (m + (2 * b + 1))) =
        fun m : ℕ => (x / (b : ℝ)) * (x ^ (m + 2 * b) / (Nat.factorial (m + 2 * b) : ℝ)) := funext fun m => by
      dsimp only [f]; rw [← Nat.add_assoc, div_eq_mul_one_div ((m + 2 * b + 1 : ℕ) : ℝ),
        shift_expTerm, one_div_mul_eq_div]
    have hf_tsum_eq : ∑' m : ℕ, f (m + (2 * b + 1)) = (x / (b : ℝ)) * (Real.exp x - expTailPoly (2 * b) x) := by
      unfold expTailPoly; rw [hf_eq, tsum_mul_left, hexp_tail.tsum_eq]
    have hdiff_le : Real.exp x - expTailPoly (2 * b) x ≤
        x ^ (2 * b) * ((2 * (b : ℝ) + 1) / ((Nat.factorial (2 * b) : ℝ) * (2 * (b : ℝ)))) := by
      unfold expTailPoly; rw [sub_le_iff_le_add', ← mul_div_assoc]
      simpa only [Nat.cast_mul, Nat.cast_two] using Real.exp_bound' hx0.le hx1 (Nat.mul_pos Nat.zero_lt_two hb_pos)
    exact le_trans hle_tsum (hf_tsum_eq ▸ mul_le_mul_of_nonneg_left hdiff_le (div_nonneg hx0.le hbR.le))
  have hlt_0 : -(1 / (b : ℝ)) * (x ^ (b + 1) / (Nat.factorial (b + 1) : ℝ)) +
      (x / (b : ℝ)) * (x ^ (2 * b) * ((2 * (b : ℝ) + 1) / ((Nat.factorial (2 * b) : ℝ) * (2 * (b : ℝ))))) < 0 := by
    have h2b_facR : (Nat.factorial (b + 1) : ℝ) * ((b : ℝ) + 2) ≤ (Nat.factorial (2 * b) : ℝ) := by
      exact_mod_cast (show Nat.factorial (b + 1) * (b + 2) ≤ Nat.factorial (2 * b) from
        (by rw [Nat.mul_comm, ← Nat.factorial_succ] : Nat.factorial (b + 1) * (b + 2) = Nat.factorial (b + 1 + 1)) ▸
          Nat.factorial_le (by rw [two_mul, Nat.add_assoc]; exact Nat.add_le_add_left hb b))
    have h2b1_ratio : (2 * (b : ℝ) + 1) / (2 * (b : ℝ)) ≤ 3 / 2 := by
      rw [div_le_div_iff₀ (mul_pos zero_lt_two hbR) zero_lt_two]; have hb2R : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      calc (2 * (b : ℝ) + 1) * 2 = 2 * (b : ℝ) * 2 + 2 := by rw [add_mul, one_mul]
        _ ≤ 2 * (b : ℝ) * 2 + 2 * (b : ℝ) := add_le_add_right (hb2R.trans (le_mul_of_one_le_left hbR.le one_le_two)) _
        _ = 3 * (2 * (b : ℝ)) := by rw [← show (2 : ℝ) + 1 = 3 by norm_cast, add_mul, one_mul, mul_comm (2 * (b : ℝ)) 2]
    have hbound1 : (x / (b : ℝ)) * (x ^ (2 * b) * ((2 * (b : ℝ) + 1) / ((Nat.factorial (2 * b) : ℝ) * (2 * (b : ℝ))))) ≤
        (x / (b : ℝ)) * ((x ^ (b + 1) * x) * ((3 / 2) / ((Nat.factorial (b + 1) : ℝ) * 4))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul (by
        rw [← pow_succ]; exact pow_le_pow_of_le_one hx0.le hx1 (by rw [two_mul]; exact Nat.add_le_add_left hb b))
        (by rw [div_mul_eq_div_div, div_right_comm]
            exact div_le_div₀ (div_nonneg (ofNat_pos_R 3).le zero_lt_two.le) h2b1_ratio
              (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (ofNat_pos_R 4))
              (le_trans (mul_le_mul_of_nonneg_left (by
                rw [show (4 : ℝ) = 2 + 2 by norm_cast, add_comm (b : ℝ) 2]
                exact add_le_add_right (by exact_mod_cast hb : (2 : ℝ) ≤ (b : ℝ)) 2) (Nat.cast_nonneg _)) h2b_facR))
        (div_nonneg (add_pos (mul_pos zero_lt_two hbR) one_pos).le
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg zero_lt_two.le hbR.le)))
        (mul_nonneg (pow_nonneg hx0.le _) hx0.le)) (div_nonneg hx0.le hbR.le)
    have hcoef : (x ^ 2 * (3 / 2 / 4)) < 1 := by
      dsimp only [x]
      rw [div_pow, one_pow, div_div, div_mul_div_comm, one_mul, show (4 : ℝ) ^ 2 * (2 * 4) = 128 by norm_cast]
      exact qlt1 3 128 1
    have hpos_factor : 0 < (1 / (b : ℝ)) * (x ^ (b + 1) / (Nat.factorial (b + 1) : ℝ)) :=
      mul_pos (one_div_pos.mpr hbR) (div_pos (pow_pos hx0 _) (Nat.cast_pos.mpr (Nat.factorial_pos _)))
    have hbound2 : (x / (b : ℝ)) * ((x ^ (b + 1) * x) * ((3 / 2) / ((Nat.factorial (b + 1) : ℝ) * 4))) =
        (x ^ 2 * (3 / 2 / 4)) * ((1 / (b : ℝ)) * (x ^ (b + 1) / (Nat.factorial (b + 1) : ℝ))) := by
      simp only [div_eq_mul_inv, mul_inv, sq, one_mul, mul_assoc]
      rw [mul_left_comm (x ^ (b + 1)) x, mul_left_comm (b : ℝ)⁻¹ x, mul_comm (Nat.factorial (b + 1) : ℝ)⁻¹ (4 : ℝ)⁻¹,
        mul_left_comm (x ^ (b + 1)) 3, mul_left_comm (x ^ (b + 1)) (2 : ℝ)⁻¹, mul_left_comm (x ^ (b + 1)) (4 : ℝ)⁻¹,
        mul_left_comm (b : ℝ)⁻¹ 3, mul_left_comm (b : ℝ)⁻¹ (2 : ℝ)⁻¹, mul_left_comm (b : ℝ)⁻¹ (4 : ℝ)⁻¹]
    have hlt2 := mul_lt_mul_of_pos_right hcoef hpos_factor; rw [one_mul, ← hbound2] at hlt2
    have hneg_lt : -(1 / (b : ℝ) * (x ^ (b + 1) / (Nat.factorial (b + 1) : ℝ))) +
        (x / (b : ℝ)) * (x ^ (2 * b) * ((2 * (b : ℝ) + 1) / ((Nat.factorial (2 * b) : ℝ) * (2 * (b : ℝ))))) < 0 :=
      neg_add_lt_iff_lt_add.mpr (lt_of_le_of_lt hbound1 (by rw [add_zero]; exact hlt2))
    rwa [← neg_mul] at hneg_lt
  have hH_neg : Real.exp x * bucketSign b x < 0 :=
    htail_2b ▸ lt_of_le_of_lt (add_le_add (le_trans hneg_pref hu_b1) hpos_tail) hlt_0
  exact ((mul_neg_iff.mp hH_neg).resolve_right fun ⟨h1, _⟩ => lt_asymm (Real.exp_pos x) h1).2

/-- Positivity `0 < bucketSign b (2 * b)` via `bucketSign b (2 * b) = 2 * exp(-2b) * (2b)^b / b!`. -/
theorem bucketSign_pos_two_b {b : ℕ} (hb : 1 ≤ b) : 0 < bucketSign b (2 * (b : ℝ)) := by
  have hb0 : (b : ℝ) ≠ 0 := nat_ne0_R hb; have heq : bucketSign b (2 * (b : ℝ)) =
      2 * (Real.exp (-(2 * (b : ℝ))) * ((2 * (b : ℝ)) ^ b / (Nat.factorial b : ℝ))) := by
    unfold bucketSign poisTail; rw [mul_div_cancel_right₀ _ hb0, Finset.sum_range_succ]
    simp only [mul_add, mul_sub, mul_one, sub_sub_sub_cancel_left, add_sub_cancel_left]
  rw [heq]; exact mul_pos zero_lt_two (mul_pos (Real.exp_pos _)
    (div_pos (pow_pos (mul_pos zero_lt_two (nat_pos_R hb)) b) (Nat.cast_pos.mpr (Nat.factorial_pos b))))

/-- Uniform upper bound `cBucket b < 1` for all bucket sizes `b ≥ 1`. -/
theorem cBucket_lt_one {b : ℕ} (hb : 1 ≤ b) : cBucket b < 1 := by
  rcases eq_or_lt_of_le hb with rfl | hb2
  · rw [cBucket_one_eq_half]; exact qlt1 1 2 1
  · have hb_pos : 0 < b := Nat.lt_of_lt_of_le Nat.zero_lt_two hb2
    let ξ : ℝ := 2 * (b : ℝ); have hpos : 0 < ξ := mul_pos zero_lt_two (nat_pos_R hb_pos)
    have hle : cBucket b ≤ bucketCurve b ξ :=
      csInf_le ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact div_nonneg (poisTail_pos (b + 1) ht).le (sq_nonneg _)⟩ ⟨ξ, hpos, rfl⟩
    have hstep_m : ∀ m : ℕ, m < b →
        ξ ^ m / (Nat.factorial m : ℝ) ≤ (1 / 2 : ℝ) * (ξ ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) := fun m hm => by
      rw [pow_div_fac_succ ξ m, ← mul_assoc, one_div_mul_eq_div]; have hdiv : (((m + 1 : ℕ) : ℝ) / ξ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hpos zero_lt_two, one_mul]; dsimp only [ξ]; rw [mul_comm (2 : ℝ) (b : ℝ)]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) zero_lt_two.le
      have hcancel : ξ ^ m / (Nat.factorial m : ℝ) =
          (((m + 1 : ℕ) : ℝ) / ξ) * (ξ / ((m + 1 : ℕ) : ℝ) * (ξ ^ m / (Nat.factorial m : ℝ))) := by
        rw [← mul_assoc, div_mul_div_cancel₀ hpos.ne', div_self (nat_ne0_R (Nat.succ_pos m)), one_mul]
      rw [show (ξ / ((m + 1 : ℕ) : ℝ) / 2) * (ξ ^ m / (Nat.factorial m : ℝ)) =
          (1 / 2 : ℝ) * (ξ / ((m + 1 : ℕ) : ℝ) * (ξ ^ m / (Nat.factorial m : ℝ))) by
        rw [div_eq_mul_inv (ξ / _), one_div, mul_comm _ (2 : ℝ)⁻¹, mul_assoc]]
      conv_lhs => rw [hcancel]
      exact mul_le_mul_of_nonneg_right hdiv (mul_nonneg (div_nonneg hpos.le (Nat.cast_nonneg _))
        (div_nonneg (pow_nonneg hpos.le m) (Nat.cast_nonneg _)))
    have hterm_k : ∀ k : ℕ, k ≤ b → ∀ j : ℕ, j + k = b →
        ξ ^ j / (Nat.factorial j : ℝ) ≤ (1 / 2 : ℝ) ^ k * (ξ ^ b / (Nat.factorial b : ℝ)) := fun k => by
      induction k with
      | zero => intro _ j hj; rw [Nat.add_zero] at hj; rw [hj, pow_zero, one_mul]
      | succ k ih =>
          intro hkb j hjk
          exact (hstep_m j (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos k)) hjk.le)).trans
            ((mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hkb) (j + 1) (by rw [Nat.add_right_comm]; exact hjk))
              (one_div_nonneg.mpr zero_lt_two.le)).trans_eq (by rw [← mul_assoc, ← pow_succ']))
    have hhalf_sum : ∀ m : ℕ, ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2 : ℝ) ^ m := fun m => by
      induction m with
      | zero => simp only [Finset.range_zero, Finset.sum_empty, pow_zero, sub_self]
      | succ m ih =>
          rw [Finset.sum_range_succ, ih, pow_succ']
          conv_lhs => arg 1; arg 2; rw [show (1 / 2 : ℝ) ^ m = 1 / 2 * (1 / 2) ^ m + 1 / 2 * (1 / 2) ^ m by
            rw [← add_mul, add_halves, one_mul]]
          rw [sub_add, add_sub_cancel_right]
    have hpoly_le : expTailPoly b ξ ≤ (1 - (1 / 2 : ℝ) ^ b) * (ξ ^ b / (Nat.factorial b : ℝ)) := calc
      expTailPoly b ξ = ∑ j ∈ Finset.range b, ξ ^ j / (Nat.factorial j : ℝ) := rfl
      _ ≤ ∑ j ∈ Finset.range b, (1 / 2 : ℝ) ^ (b - j) * (ξ ^ b / (Nat.factorial b : ℝ)) :=
          Finset.sum_le_sum fun j hj =>
            hterm_k (b - j) (Nat.sub_le _ _) j (Nat.add_sub_of_le (Finset.mem_range.mp hj).le)
      _ = (∑ i ∈ Finset.range b, (1 / 2 : ℝ) ^ (i + 1)) * (ξ ^ b / (Nat.factorial b : ℝ)) := by
          rw [← Finset.sum_mul]; congr 1; rw [← Finset.sum_range_reflect (fun i => (1 / 2 : ℝ) ^ (i + 1)) b]
          exact Finset.sum_congr rfl fun j hj => by
            rw [Nat.sub_right_comm, Nat.sub_add_cancel (Nat.sub_pos_of_lt (Finset.mem_range.mp hj))]
      _ = (1 - (1 / 2 : ℝ) ^ b) * (ξ ^ b / (Nat.factorial b : ℝ)) := by rw [hhalf_sum]
    have hpoly_lt : expTailPoly b ξ < ξ ^ b / (Nat.factorial b : ℝ) := hpoly_le.trans_lt (by
      simpa only [one_mul] using mul_lt_mul_of_pos_right
        (sub_lt_self 1 (pow_pos (one_div_pos.mpr zero_lt_two) b))
        (div_pos (pow_pos hpos b) (Nat.cast_pos.mpr (Nat.factorial_pos b))))
    let u := Real.exp (-ξ) * expTailPoly b ξ; let d := Real.exp (-ξ) * (ξ ^ b / (Nat.factorial b : ℝ))
    have hnum_lt_den : 1 - u - d < (1 - u) ^ 2 :=
      ((sub_lt_sub_left (mul_lt_mul_of_pos_left hpoly_lt (Real.exp_pos (-ξ))) (1 - u)).trans_eq' rfl).trans_le
        (by rw [sub_sq, one_pow, mul_one, two_mul u, ← sub_sub]; exact le_add_of_nonneg_right (sq_nonneg u))
    have hcurve_lt1 : bucketCurve b ξ < 1 := by
      unfold bucketCurve; rw [div_lt_one (pow_pos (poisTail_pos b hpos) 2)]
      exact hnum_lt_den.trans_eq' (by unfold poisTail; rw [Finset.sum_range_succ, mul_add, sub_add_eq_sub_sub]; rfl)
    exact hle.trans_lt hcurve_lt1

/-- Existence and global minimality of the unique `bucketSign b` root `ξ_* ∈ (1/4, 2b)` for
every `b ≥ 2`, giving `cBucket b = bucketCurve b ξ_*`. -/
theorem cBucket_attained_by_sign_root {b : ℕ} (hb : 2 ≤ b) :
    ∃ ξstar ∈ Set.Ioo ((1 / 4 : ℝ)) (2 * (b : ℝ)), bucketSign b ξstar = 0 ∧ cBucket b = bucketCurve b ξstar ∧
      (∀ ξ : ℝ, 0 < ξ → bucketCurve b ξstar ≤ bucketCurve b ξ) := by
  have hb1 : 1 ≤ b := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 1)) hb
  have hneg := bucketSign_neg_quarter hb; have hpos := bucketSign_pos_two_b hb1
  have hab : (1 / 4 : ℝ) ≤ 2 * (b : ℝ) := (qle1 1 4 2).trans
    ((by exact_mod_cast hb : (2 : ℝ) ≤ (b : ℝ)).trans (le_mul_of_one_le_left (Nat.cast_nonneg b) one_le_two))
  have hcont : ContinuousOn (bucketSign b) (Set.Icc (1 / 4 : ℝ) (2 * (b : ℝ))) := fun x _ => by
    unfold bucketSign; exact (((hasDerivAt_id x).div_const (b : ℝ)).fun_mul (hasDerivAt_poisTail hb1 x)).fun_sub
      ((hasDerivAt_poisTail (Nat.le_add_left 1 b) x).const_mul (2 : ℝ)) |>.continuousAt.continuousWithinAt
  obtain ⟨ξstar, hmem, hroot⟩ := intermediate_value_Icc hab hcont ⟨hneg.le, hpos.le⟩
  have hξ_gt : (1 / 4 : ℝ) < ξstar := lt_of_le_of_ne hmem.1 fun heq => lt_irrefl 0 (hroot ▸ (heq ▸ hneg))
  have hξ_lt : ξstar < 2 * (b : ℝ) := lt_of_le_of_ne hmem.2 fun heq => lt_irrefl 0 (hroot ▸ (heq ▸ hpos))
  have hξ_pos : 0 < ξstar := lt_trans (one_div_pos.mpr (ofNat_pos_R 4)) hξ_gt
  have hmono := bucketSignNorm_strictMonoOn hb
  have hnorm0 : bucketSignNorm b ξstar = 0 := by unfold bucketSignNorm; rw [hroot, mul_zero, zero_div]
  have hsign_neg : ∀ ξ ∈ Set.Ioo (0 : ℝ) ξstar, bucketSign b ξ < 0 := fun ξ hξ => by
    have hlt := hmono hξ.1 hξ_pos hξ.2; rw [hnorm0] at hlt; exact lt_of_not_ge fun hge =>
      absurd (div_nonneg (mul_nonneg (Real.exp_pos ξ).le hge) (pow_nonneg hξ.1.le _)) (not_le.mpr hlt)
  have hsign_pos : ∀ ξ ∈ Set.Ioi ξstar, 0 < bucketSign b ξ := fun ξ hξ => by
    have hlt := hmono hξ_pos (lt_trans hξ_pos hξ) hξ; rw [hnorm0] at hlt
    exact lt_of_not_ge fun hle => absurd (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos ξ).le hle) (pow_nonneg (lt_trans hξ_pos hξ).le _)) (not_le.mpr hlt)
  have hanti_left : AntitoneOn (bucketCurve b) (Set.Ioc 0 ξstar) := anti_deriv (convex_Ioc 0 ξstar)
    (fun x hx => hasDerivAt_bucketCurve hb1 hx.1) fun x hx => by
      rw [interior_Ioc] at hx
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (div_nonneg
        (mul_nonneg (Real.exp_pos _).le (pow_nonneg hx.1.le _)) (Nat.cast_nonneg _)) (hsign_neg x hx).le)
        (pow_pos (poisTail_pos b hx.1) 3).le
  have hmono_right : MonotoneOn (bucketCurve b) (Set.Ici ξstar) := mono_deriv (convex_Ici ξstar)
    (fun x hx => hasDerivAt_bucketCurve hb1 (lt_of_lt_of_le hξ_pos hx)) fun x hx => by
      rw [interior_Ici] at hx; have hx0 := lt_trans hξ_pos hx
      exact div_nonneg (mul_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hx0.le _))
        (Nat.cast_nonneg _)) (hsign_pos x hx).le) (pow_pos (poisTail_pos b hx0) 3).le
  have hmin_all : ∀ ξ : ℝ, 0 < ξ → bucketCurve b ξstar ≤ bucketCurve b ξ := fun ξ hξ => by
    rcases le_or_gt ξ ξstar with hle | hgt
    · exact hanti_left ⟨hξ, hle⟩ ⟨hξ_pos, le_rfl⟩ hle
    · exact hmono_right (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hgt.le) hgt.le
  have hc_eq : cBucket b = bucketCurve b ξstar := le_antisymm
    (csInf_le ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact div_nonneg (poisTail_pos (b + 1) ht).le (sq_nonneg _)⟩
      ⟨ξstar, hξ_pos, rfl⟩)
    (le_csInf ⟨bucketCurve b ξstar, ⟨ξstar, hξ_pos, rfl⟩⟩ fun _ ⟨ξ, hξ, hy⟩ => hy ▸ hmin_all ξ hξ)
  exact ⟨ξstar, ⟨hξ_gt, hξ_lt⟩, hroot, hc_eq, hmin_all⟩

/-- Bracket certificate polynomial for `expTailPoly`. -/
def expTailPolyQ (m : ℕ) (x : ℚ) : ℚ := ∑ j ∈ Finset.range m, x ^ j / (Nat.factorial j : ℚ)

/-- Rational bracket check proving `lo < cBucket b < hi` when `b ≥ 2`. -/
def checkCBucketInterval (b M N : ℕ) (x_lo x_hi lo hi : ℚ) : Prop :=
  let elo1 := expNegLoQ x_lo M N; let ehi1 := expNegHiQ x_lo M N
  let elo2 := expNegLoQ x_hi M N; let ehi2 := expNegHiQ x_hi M N
  let p_b_lo1 := 1 - ehi1 * expTailPolyQ b x_lo; let p_b_hi1 := 1 - elo1 * expTailPolyQ b x_lo
  let p_b_lo2 := 1 - ehi2 * expTailPolyQ b x_hi; let p_b_hi2 := 1 - elo2 * expTailPolyQ b x_hi
  let p_b1_lo1 := 1 - ehi1 * expTailPolyQ (b + 1) x_lo; let p_b1_hi1 := 1 - elo1 * expTailPolyQ (b + 1) x_lo
  let p_b1_hi2 := 1 - elo2 * expTailPolyQ (b + 1) x_hi
  (0 < x_lo) ∧ (x_lo ≤ x_hi) ∧ (x_hi ≤ M) ∧ (0 < p_b_lo1) ∧ (0 < p_b1_lo1) ∧
  ((x_lo / (b : ℚ)) * p_b_hi1 - 2 * p_b1_lo1 ≤ 0) ∧ (0 ≤ (x_hi / (b : ℚ)) * p_b_lo2 - 2 * p_b1_hi2) ∧
  (lo < p_b1_lo1 / p_b_hi2 ^ 2) ∧ (p_b1_hi1 / p_b_lo1 ^ 2 < hi)

/-- Helper bounding `poisTail m x` from rational bounds `[lo, hi]` on `exp(-x)`. -/
private theorem poisTail_bounds_of_expNeg {lo hi x : ℝ} (hx : 0 ≤ x)
    (hlo : lo ≤ Real.exp (-x)) (hhi : Real.exp (-x) ≤ hi) (m : ℕ) :
    1 - hi * expTailPoly m x ≤ poisTail m x ∧ poisTail m x ≤ 1 - lo * expTailPoly m x := by
  have hp_nn : 0 ≤ expTailPoly m x :=
    Finset.sum_nonneg fun _ _ => div_nonneg (pow_nonneg hx _) (Nat.cast_nonneg _)
  exact ⟨sub_le_sub_left (mul_le_mul_of_nonneg_right hhi hp_nn) 1,
    sub_le_sub_left (mul_le_mul_of_nonneg_right hlo hp_nn) 1⟩

/-- Soundness of `checkCBucketInterval` for any `b ≥ 2`, `M > 0`, `N > 0`. -/
theorem cBucket_interval_of_check {b M N : ℕ} (hb : 2 ≤ b) (hM : 0 < M) (hN : 0 < N)
    {x_lo x_hi lo hi : ℚ} (hcheck : checkCBucketInterval b M N x_lo x_hi lo hi) :
    (lo : ℝ) < cBucket b ∧ cBucket b < (hi : ℝ) := by
  rcases hcheck with ⟨hxlo_pos, hxlohi, hxhiM, hpblo_pos, hpb1lo_pos, hs1, hs2, hlo, hhi⟩
  have hb1 : 1 ≤ b := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 1)) hb
  have hb_posR : (0 : ℝ) < (b : ℝ) := nat_pos_R (Nat.lt_of_lt_of_le Nat.zero_lt_two hb)
  have h1 := expNeg_bounds hxlo_pos.le hM (le_trans hxlohi hxhiM) hN
  have h2 := expNeg_bounds (le_trans hxlo_pos.le hxlohi) hM hxhiM hN
  have hxlo_posR : (0 : ℝ) < (x_lo : ℝ) := by exact_mod_cast hxlo_pos
  have hxlo_nn : (0 : ℝ) ≤ (x_lo : ℝ) := hxlo_posR.le
  have hxhi_posR : (0 : ℝ) < (x_hi : ℝ) := lt_of_lt_of_le hxlo_posR (by exact_mod_cast hxlohi)
  have hxhi_nn : (0 : ℝ) ≤ (x_hi : ℝ) := hxhi_posR.le
  have hcastPoly : ∀ (m : ℕ) (x : ℚ), (expTailPolyQ m x : ℝ) = expTailPoly m (x : ℝ) :=
    fun m x => by unfold expTailPolyQ expTailPoly; push_cast; rfl
  have hb1_1 := poisTail_bounds_of_expNeg hxlo_nn h1.1 h1.2 b
  have hbb1_1 := poisTail_bounds_of_expNeg hxlo_nn h1.1 h1.2 (b + 1)
  have hb1_2 := poisTail_bounds_of_expNeg hxhi_nn h2.1 h2.2 b
  have hbb1_2 := poisTail_bounds_of_expNeg hxhi_nn h2.1 h2.2 (b + 1); have hs1R : bucketSign b (x_lo : ℝ) ≤ 0 := by
    have hq : ((x_lo : ℝ) / (b : ℝ)) * (1 - (expNegLoQ x_lo M N : ℝ) * expTailPoly b (x_lo : ℝ)) -
        2 * (1 - (expNegHiQ x_lo M N : ℝ) * expTailPoly (b + 1) (x_lo : ℝ)) ≤ 0 := by
      rw [← hcastPoly b x_lo, ← hcastPoly (b + 1) x_lo]; exact_mod_cast hs1
    unfold bucketSign; exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_left hb1_1.2 (div_nonneg hxlo_nn hb_posR.le))
      (mul_le_mul_of_nonneg_left hbb1_1.1 zero_lt_two.le)) hq
  have hs2R : 0 ≤ bucketSign b (x_hi : ℝ) := by
    have hq : 0 ≤ ((x_hi : ℝ) / (b : ℝ)) * (1 - (expNegHiQ x_hi M N : ℝ) * expTailPoly b (x_hi : ℝ)) -
        2 * (1 - (expNegLoQ x_hi M N : ℝ) * expTailPoly (b + 1) (x_hi : ℝ)) := by
      rw [← hcastPoly b x_hi, ← hcastPoly (b + 1) x_hi]; exact_mod_cast hs2
    unfold bucketSign
    exact le_trans hq (sub_le_sub (mul_le_mul_of_nonneg_left hb1_2.1 (div_nonneg hxhi_nn hb_posR.le))
      (mul_le_mul_of_nonneg_left hbb1_2.2 zero_lt_two.le))
  obtain ⟨ξstar, hξmem, hroot, hc_eq, hmin⟩ := cBucket_attained_by_sign_root hb
  have h14_pos : (0 : ℝ) < 1 / 4 := one_div_pos.mpr (ofNat_pos_R 4)
  have hξ_pos : 0 < ξstar := lt_trans h14_pos hξmem.1; have hmono := bucketSignNorm_strictMonoOn hb
  have hnorm0 : bucketSignNorm b ξstar = 0 := by unfold bucketSignNorm; rw [hroot, mul_zero, zero_div]
  have hxlo_le_ξ : (x_lo : ℝ) ≤ ξstar := le_of_not_gt fun hlt => by
    have hsm := hmono hξ_pos hxlo_posR hlt; rw [hnorm0] at hsm; have hnp : bucketSignNorm b (x_lo : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hs1R) (pow_nonneg hxlo_nn _)
    exact absurd (lt_of_lt_of_le hsm hnp) (lt_irrefl 0)
  have hξ_le_xhi : ξstar ≤ (x_hi : ℝ) := le_of_not_gt fun hlt => by
    have hsm := hmono hxhi_posR hξ_pos hlt; rw [hnorm0] at hsm; have hnn : 0 ≤ bucketSignNorm b (x_hi : ℝ) :=
      div_nonneg (mul_nonneg (Real.exp_pos _).le hs2R) (pow_nonneg hxhi_nn _)
    exact absurd (lt_of_le_of_lt hnn hsm) (lt_irrefl 0)
  have hup_c : cBucket b ≤ bucketCurve b (x_lo : ℝ) := hc_eq ▸ hmin (x_lo : ℝ) hxlo_posR
  have hpblo_posR : 0 < 1 - (expNegHiQ x_lo M N : ℝ) * expTailPoly b (x_lo : ℝ) := by
    rw [← hcastPoly b x_lo]; exact_mod_cast hpblo_pos
  have hloR : (lo : ℝ) < (1 - (expNegHiQ x_lo M N : ℝ) * expTailPoly (b + 1) (x_lo : ℝ)) /
      (1 - (expNegLoQ x_hi M N : ℝ) * expTailPoly b (x_hi : ℝ)) ^ 2 := by
    rw [← hcastPoly (b + 1) x_lo, ← hcastPoly b x_hi]; exact_mod_cast hlo
  have hhiR : (1 - (expNegLoQ x_lo M N : ℝ) * expTailPoly (b + 1) (x_lo : ℝ)) /
      (1 - (expNegHiQ x_lo M N : ℝ) * expTailPoly b (x_lo : ℝ)) ^ 2 < (hi : ℝ) := by
    rw [← hcastPoly (b + 1) x_lo, ← hcastPoly b x_lo]; exact_mod_cast hhi
  have hp_star_pos : 0 < poisTail b ξstar := poisTail_pos b hξ_pos
  have hmono_b1 : poisTail (b + 1) (x_lo : ℝ) ≤ poisTail (b + 1) ξstar :=
    (poisTail_strictMonoOn (Nat.le_add_left 1 b)).monotoneOn hxlo_nn hξ_pos.le hxlo_le_ξ
  have hmono_b : poisTail b ξstar ≤ poisTail b (x_hi : ℝ) :=
    (poisTail_strictMonoOn hb1).monotoneOn hξ_pos.le hxhi_nn hξ_le_xhi
  have hlo_bound : (1 - (expNegHiQ x_lo M N : ℝ) * expTailPoly (b + 1) (x_lo : ℝ)) /
      (1 - (expNegLoQ x_hi M N : ℝ) * expTailPoly b (x_hi : ℝ)) ^ 2 ≤ cBucket b := by
    rw [hc_eq, bucketCurve]; exact div_le_div₀ (poisTail_pos (b + 1) hξ_pos).le (le_trans hbb1_1.1 hmono_b1)
      (pow_pos hp_star_pos 2) (pow_le_pow_left₀ hp_star_pos.le (le_trans hmono_b hb1_2.2) 2)
  have hhi_bound : cBucket b ≤ (1 - (expNegLoQ x_lo M N : ℝ) * expTailPoly (b + 1) (x_lo : ℝ)) /
      (1 - (expNegHiQ x_lo M N : ℝ) * expTailPoly b (x_lo : ℝ)) ^ 2 := by
    refine le_trans hup_c ?_; unfold bucketCurve
    exact div_le_div₀ (le_trans (poisTail_pos (b + 1) hxlo_posR).le hbb1_1.2) hbb1_1.2
      (pow_pos hpblo_posR 2) (pow_le_pow_left₀ hpblo_posR.le hb1_1.1 2)
  exact ⟨lt_of_lt_of_le hloR hlo_bound, lt_of_le_of_lt hhi_bound hhiR⟩

private def subOneMulPair (e t : ℕ × ℕ) : ℕ × ℕ := (e.2 * t.2 - e.1 * t.1, e.2 * t.2)

private theorem subOneMulPair_eq (e t : ℕ × ℕ) (he : 0 < e.2) (ht : 0 < t.2) (hle : e.1 * t.1 ≤ e.2 * t.2) :
    1 - ((e.1 : ℚ) / (e.2 : ℚ)) * ((t.1 : ℚ) / (t.2 : ℚ)) =
      ((subOneMulPair e t).1 : ℚ) / ((subOneMulPair e t).2 : ℚ) := by
  unfold subOneMulPair; have he_ne : (e.2 : ℚ) ≠ 0 := (Nat.cast_pos.mpr he).ne'
  have ht_ne : (t.2 : ℚ) ≠ 0 := (Nat.cast_pos.mpr ht).ne'
  rw [div_mul_div_comm, ← Nat.cast_mul e.1 t.1, ← Nat.cast_mul e.2 t.2,
    one_sub_div (by rw [Nat.cast_mul]; exact mul_ne_zero he_ne ht_ne), Nat.cast_sub hle]

private def checkCBucketBoolLeaf (b0 xlo_n xlo_d xhi_n xhi_d lo_n lo_d hi_n hi_d : ℕ)
    (elo1 ehi1 elo2 ehi2 tb1 tb2 tb1s tb2s pb_lo1 pb_hi1 pb_lo2 pb_hi2 pb1_lo1 pb1_hi1 pb1_hi2 : ℕ × ℕ) : Bool :=
  Nat.blt 0 xlo_n && Nat.ble (xlo_n * xhi_d) (xhi_n * xlo_d) && Nat.ble xhi_n (16 * xhi_d) &&
  Nat.blt (ehi1.1 * tb1.1) (ehi1.2 * tb1.2) && Nat.blt (ehi1.1 * tb1s.1) (ehi1.2 * tb1s.2) &&
  Nat.ble (elo1.1 * tb1.1) (elo1.2 * tb1.2) && Nat.ble (ehi2.1 * tb2.1) (ehi2.2 * tb2.2) &&
  Nat.blt (elo2.1 * tb2.1) (elo2.2 * tb2.2) && Nat.ble (elo1.1 * tb1s.1) (elo1.2 * tb1s.2) &&
  Nat.ble (elo2.1 * tb2s.1) (elo2.2 * tb2s.2) &&
  Nat.ble (xlo_n * pb_hi1.1 * pb1_lo1.2) (2 * pb1_lo1.1 * (xlo_d * (b0 + 1) * pb_hi1.2)) &&
  Nat.ble (2 * pb1_hi2.1 * (xhi_d * (b0 + 1) * pb_lo2.2)) (xhi_n * pb_lo2.1 * pb1_hi2.2) &&
  Nat.blt (lo_n * (pb1_lo1.2 * pb_hi2.1 ^ 2)) (pb1_lo1.1 * pb_hi2.2 ^ 2 * lo_d) &&
  Nat.blt (pb1_hi1.1 * pb_lo1.2 ^ 2 * hi_d) (hi_n * (pb1_hi1.2 * pb_lo1.1 ^ 2))

private def checkCBucketBool (b0 k xlo_n xlo_d xhi_n xhi_d lo_n lo_d hi_n hi_d : ℕ) : Bool :=
  let elo1 := expNegLoPair xlo_n xlo_d 16 k; let ehi1 := expNegHiPair xlo_n xlo_d 16 k
  let elo2 := expNegLoPair xhi_n xhi_d 16 k; let ehi2 := expNegHiPair xhi_n xhi_d 16 k
  let tb1 := expTailPairS xlo_n xlo_d b0; let tb2 := expTailPairS xhi_n xhi_d b0
  let tb1s := expTailPairS xlo_n xlo_d (b0 + 1); let tb2s := expTailPairS xhi_n xhi_d (b0 + 1)
  checkCBucketBoolLeaf b0 xlo_n xlo_d xhi_n xhi_d lo_n lo_d hi_n hi_d elo1 ehi1 elo2 ehi2 tb1 tb2 tb1s tb2s
    (subOneMulPair ehi1 tb1) (subOneMulPair elo1 tb1) (subOneMulPair ehi2 tb2) (subOneMulPair elo2 tb2)
    (subOneMulPair ehi1 tb1s) (subOneMulPair elo1 tb1s) (subOneMulPair elo2 tb2s)

private theorem checkCBucketInterval_leaf (b0 k xlo_n xlo_d xhi_n xhi_d lo_n lo_d hi_n hi_d : ℕ)
    (elo1 ehi1 elo2 ehi2 tb1 tb2 tb1s tb2s pb_lo1 pb_hi1 pb_lo2 pb_hi2 pb1_lo1 pb1_hi1 pb1_hi2 : ℕ × ℕ)
    (hxlo : 0 < xlo_d) (hxhi : 0 < xhi_d) (hlo : 0 < lo_d) (hhi : 0 < hi_d)
    (qe1l : expNegLoQ ((xlo_n : ℚ) / (xlo_d : ℚ)) 16 (k + 1) = (elo1.1 : ℚ) / (elo1.2 : ℚ))
    (qe1h : expNegHiQ ((xlo_n : ℚ) / (xlo_d : ℚ)) 16 (k + 1) = (ehi1.1 : ℚ) / (ehi1.2 : ℚ))
    (qe2l : expNegLoQ ((xhi_n : ℚ) / (xhi_d : ℚ)) 16 (k + 1) = (elo2.1 : ℚ) / (elo2.2 : ℚ))
    (qe2h : expNegHiQ ((xhi_n : ℚ) / (xhi_d : ℚ)) 16 (k + 1) = (ehi2.1 : ℚ) / (ehi2.2 : ℚ))
    (qtb1 : expTailPolyQ (b0 + 1) ((xlo_n : ℚ) / (xlo_d : ℚ)) = (tb1.1 : ℚ) / (tb1.2 : ℚ))
    (qtb2 : expTailPolyQ (b0 + 1) ((xhi_n : ℚ) / (xhi_d : ℚ)) = (tb2.1 : ℚ) / (tb2.2 : ℚ))
    (qtb1s : expTailPolyQ (b0 + 1 + 1) ((xlo_n : ℚ) / (xlo_d : ℚ)) = (tb1s.1 : ℚ) / (tb1s.2 : ℚ))
    (qtb2s : expTailPolyQ (b0 + 1 + 1) ((xhi_n : ℚ) / (xhi_d : ℚ)) = (tb2s.1 : ℚ) / (tb2s.2 : ℚ))
    (ep1 : pb_lo1 = subOneMulPair ehi1 tb1) (ep2 : pb_hi1 = subOneMulPair elo1 tb1)
    (ep3 : pb_lo2 = subOneMulPair ehi2 tb2) (ep4 : pb_hi2 = subOneMulPair elo2 tb2)
    (ep5 : pb1_lo1 = subOneMulPair ehi1 tb1s) (ep6 : pb1_hi1 = subOneMulPair elo1 tb1s)
    (ep7 : pb1_hi2 = subOneMulPair elo2 tb2s)
    (he1l : 0 < elo1.2) (he1h : 0 < ehi1.2) (he2l : 0 < elo2.2) (he2h : 0 < ehi2.2)
    (htb1 : 0 < tb1.2) (htb2 : 0 < tb2.2) (htb1s : 0 < tb1s.2) (htb2s : 0 < tb2s.2)
    (hb : checkCBucketBoolLeaf b0 xlo_n xlo_d xhi_n xhi_d lo_n lo_d hi_n hi_d
      elo1 ehi1 elo2 ehi2 tb1 tb2 tb1s tb2s pb_lo1 pb_hi1 pb_lo2 pb_hi2 pb1_lo1 pb1_hi1 pb1_hi2 = true) :
    checkCBucketInterval (b0 + 1) 16 (k + 1) ((xlo_n : ℚ) / (xlo_d : ℚ)) ((xhi_n : ℚ) / (xhi_d : ℚ))
      ((lo_n : ℚ) / (lo_d : ℚ)) ((hi_n : ℚ) / (hi_d : ℚ)) := by
  unfold checkCBucketBoolLeaf at hb; simp only [Bool.and_eq_true] at hb
  rcases hb with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩, c12⟩, c13⟩, c14⟩
  unfold checkCBucketInterval; dsimp only; rw [qe1l, qe1h, qe2l, qe2h, qtb1, qtb2, qtb1s, qtb2s,
    subOneMulPair_eq ehi1 tb1 he1h htb1 (nat_lt_of_blt c4).le, ← ep1,
    subOneMulPair_eq elo1 tb1 he1l htb1 (nat_le_of_ble c6), ← ep2,
    subOneMulPair_eq ehi2 tb2 he2h htb2 (nat_le_of_ble c7), ← ep3,
    subOneMulPair_eq elo2 tb2 he2l htb2 (nat_lt_of_blt c8).le, ← ep4,
    subOneMulPair_eq ehi1 tb1s he1h htb1s (nat_lt_of_blt c5).le, ← ep5,
    subOneMulPair_eq elo1 tb1s he1l htb1s (nat_le_of_ble c9), ← ep6,
    subOneMulPair_eq elo2 tb2s he2l htb2s (nat_le_of_ble c10), ← ep7]
  have hpb_lo1_posN : 0 < pb_lo1.1 := ep1 ▸ Nat.sub_pos_of_lt (nat_lt_of_blt c4)
  have hpb_hi2_posN : 0 < pb_hi2.1 := ep4 ▸ Nat.sub_pos_of_lt (nat_lt_of_blt c8)
  have hpb_lo1_d : 0 < pb_lo1.2 := ep1 ▸ Nat.mul_pos he1h htb1
  have hpb_hi1_d : 0 < pb_hi1.2 := ep2 ▸ Nat.mul_pos he1l htb1
  have hpb_lo2_d : 0 < pb_lo2.2 := ep3 ▸ Nat.mul_pos he2h htb2
  have hpb1_lo1_d : 0 < pb1_lo1.2 := ep5 ▸ Nat.mul_pos he1h htb1s
  have hpb1_hi1_d : 0 < pb1_hi1.2 := ep6 ▸ Nat.mul_pos he1l htb1s
  have hpb1_hi2_d : 0 < pb1_hi2.2 := ep7 ▸ Nat.mul_pos he2l htb2s
  refine ⟨div_pos (Nat.cast_pos.mpr (nat_lt_of_blt c1)) (Nat.cast_pos.mpr hxlo),
    nat_div_le_Q xlo_n xlo_d xhi_n xhi_d hxlo hxhi c2,
    (nat_div_le_Q xhi_n xhi_d 16 1 hxhi Nat.zero_lt_one (by rwa [Nat.mul_one])).trans_eq
      (by rw [Nat.cast_one, div_one]),
    div_pos (Nat.cast_pos.mpr hpb_lo1_posN) (Nat.cast_pos.mpr hpb_lo1_d),
    div_pos (Nat.cast_pos.mpr (ep5 ▸ Nat.sub_pos_of_lt (nat_lt_of_blt c5))) (Nat.cast_pos.mpr hpb1_lo1_d),
    sub_nonpos.mpr ?_, sub_nonneg.mpr ?_, ?_, ?_⟩
  · rw [div_div, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul,
      show (2 : ℚ) * ((pb1_lo1.1 : ℚ) / (pb1_lo1.2 : ℚ)) =
        (((2 * pb1_lo1.1 : ℕ) : ℚ) / (pb1_lo1.2 : ℚ)) by rw [Nat.cast_mul, Nat.cast_two, mul_div_assoc]]
    exact nat_div_le_Q _ _ _ _ (Nat.mul_pos (Nat.mul_pos hxlo (Nat.succ_pos b0)) hpb_hi1_d) hpb1_lo1_d c11
  · rw [div_div, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul,
      show (2 : ℚ) * ((pb1_hi2.1 : ℚ) / (pb1_hi2.2 : ℚ)) =
        (((2 * pb1_hi2.1 : ℕ) : ℚ) / (pb1_hi2.2 : ℚ)) by rw [Nat.cast_mul, Nat.cast_two, mul_div_assoc]]
    exact nat_div_le_Q _ _ _ _ hpb1_hi2_d (Nat.mul_pos (Nat.mul_pos hxhi (Nat.succ_pos b0)) hpb_lo2_d) c12
  · rw [div_pow, div_div_eq_mul_div, div_mul_eq_mul_div, div_div, ← Nat.cast_pow pb_hi2.2 2,
      ← Nat.cast_pow pb_hi2.1 2, ← Nat.cast_mul pb1_lo1.1, ← Nat.cast_mul pb1_lo1.2]
    exact nat_div_lt_Q _ _ _ _ hlo (Nat.mul_pos hpb1_lo1_d (pow_pos hpb_hi2_posN 2)) c13
  · rw [div_pow, div_div_eq_mul_div, div_mul_eq_mul_div, div_div, ← Nat.cast_pow pb_lo1.2 2,
      ← Nat.cast_pow pb_lo1.1 2, ← Nat.cast_mul pb1_hi1.1, ← Nat.cast_mul pb1_hi1.2]
    exact nat_div_lt_Q _ _ _ _ (Nat.mul_pos hpb1_hi1_d (pow_pos hpb_lo1_posN 2)) hhi c14

private theorem checkCBucketInterval_of_bool (b0 k xlo_n xlo_d xhi_n xhi_d lo_n lo_d hi_n hi_d : ℕ)
    (hxlo : 0 < xlo_d) (hxhi : 0 < xhi_d) (hlo : 0 < lo_d) (hhi : 0 < hi_d)
    (hb : checkCBucketBool b0 k xlo_n xlo_d xhi_n xhi_d lo_n lo_d hi_n hi_d = true) :
    checkCBucketInterval (b0 + 1) 16 (k + 1) ((xlo_n : ℚ) / (xlo_d : ℚ)) ((xhi_n : ℚ) / (xhi_d : ℚ))
      ((lo_n : ℚ) / (lo_d : ℚ)) ((hi_n : ℚ) / (hi_d : ℚ)) := by
  have h16 : 0 < 16 := nat_pos_of_ble rfl
  exact checkCBucketInterval_leaf b0 k xlo_n xlo_d xhi_n xhi_d lo_n lo_d hi_n hi_d
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hxlo hxhi hlo hhi
    (expNegLoQ_eq_pair xlo_n xlo_d 16 k hxlo h16) (expNegHiQ_eq_pair xlo_n xlo_d 16 k hxlo h16)
    (expNegLoQ_eq_pair xhi_n xhi_d 16 k hxhi h16) (expNegHiQ_eq_pair xhi_n xhi_d 16 k hxhi h16)
    (by unfold expTailPolyQ; exact expTailPairS_sum_eq xlo_n xlo_d hxlo b0)
    (by unfold expTailPolyQ; exact expTailPairS_sum_eq xhi_n xhi_d hxhi b0)
    (by unfold expTailPolyQ; exact expTailPairS_sum_eq xlo_n xlo_d hxlo (b0 + 1))
    (by unfold expTailPolyQ; exact expTailPairS_sum_eq xhi_n xhi_d hxhi (b0 + 1))
    rfl rfl rfl rfl rfl rfl rfl
    (expNegLoPair_den_pos xlo_n xlo_d 16 k hxlo h16) (expNegHiPair_den_pos xlo_n xlo_d 16 k hxlo h16)
    (expNegLoPair_den_pos xhi_n xhi_d 16 k hxhi h16) (expNegHiPair_den_pos xhi_n xhi_d 16 k hxhi h16)
    (expTailPairS_den_pos xlo_n xlo_d b0 hxlo) (expTailPairS_den_pos xhi_n xhi_d b0 hxhi)
    (expTailPairS_den_pos xlo_n xlo_d (b0 + 1) hxlo) (expTailPairS_den_pos xhi_n xhi_d (b0 + 1) hxhi) hb

/-- **`DW '07` / `FKP '16` Certified `(2, b)` Threshold Intervals (`cBucket_b2_to_b4_intervals`):**
`cBucket 2 ∈ (0.8969, 0.8971)`, `cBucket 3 ∈ (0.9591, 0.9593)`, `cBucket 4 ∈ (0.9803, 0.9805)`. -/
theorem cBucket_b2_to_b4_intervals :
    ((8969 / 10000 : ℝ) < cBucket 2 ∧ cBucket 2 < 8971 / 10000) ∧
    ((9591 / 10000 : ℝ) < cBucket 3 ∧ cBucket 3 < 9593 / 10000) ∧
    ((9803 / 10000 : ℝ) < cBucket 4 ∧ cBucket 4 < 9805 / 10000) := by
  have h10k : 0 < 10000 := nat_pos_of_ble rfl; have h16 : 0 < 16 := nat_pos_of_ble rfl
  have h2 := cBucket_interval_of_check (Nat.le_refl 2) h16 (nat_pos_of_ble rfl)
    (checkCBucketInterval_of_bool 1 7 26879 10000 26881 10000 8969 10000 8971 10000 h10k h10k h10k h10k rfl)
  have h3 := cBucket_interval_of_check (Nat.le_succ 2) h16 (nat_pos_of_ble rfl)
    (checkCBucketInterval_of_bool 2 7 50714 10000 50716 10000 9591 10000 9593 10000 h10k h10k h10k h10k rfl)
  have h4 := cBucket_interval_of_check (Nat.le_trans (Nat.le_succ 2) (Nat.le_succ 3)) h16 (nat_pos_of_ble rfl)
    (checkCBucketInterval_of_bool 3 7 73216 10000 73218 10000 9803 10000 9805 10000 h10k h10k h10k h10k rfl)
  push_cast at h2 h3 h4; exact ⟨h2, h3, h4⟩

/-- **`(2, b)` Threshold Strict Ladder for `b = 1..4` (`cBucket_strictMono_four`):**
`1 / 2 = cBucket 1 < cBucket 2 < cBucket 3 < cBucket 4 < 1`. -/
theorem cBucket_strictMono_four :
    (1 / 2 : ℝ) = cBucket 1 ∧ cBucket 1 < cBucket 2 ∧
      cBucket 2 < cBucket 3 ∧ cBucket 3 < cBucket 4 ∧ cBucket 4 < 1 := by
  have h1 := cBucket_one_eq_half; obtain ⟨⟨h2l, h2u⟩, ⟨h3l, h3u⟩, ⟨h4l, h4u⟩⟩ := cBucket_b2_to_b4_intervals
  have h41 : (9805 / 10000 : ℝ) < 1 := qlt1 9805 10000 1
  exact ⟨h1.symm, lt_trans (h1.symm ▸ qlt 1 2 8969 10000) h2l, lt_trans h2u (lt_trans (qlt 8971 10000 9591 10000) h3l),
    lt_trans h3u (lt_trans (qlt 9593 10000 9803 10000) h4l), lt_trans h4u h41⟩

end BucketizedCuckoo

/-! ## Section 2: `(1 + e^{-k})nr`-Bit `F_2` Static Retrieval (`Dietzfelbinger–Pagh '08`) -/

section F2StaticRetrievalDP08

open PNP.KAryCuckooTwoCoreOrientabilityCore Matrix

/-- Information-theoretic pigeonhole lower bound: any `S`-bit static retrieval data structure
representing all maps `Fin n → (Fin r → ZMod 2)` requires `n * r ≤ S`. -/
theorem retrieval_space_pigeonhole_lb {n r S : ℕ} (decode : (Fin S → ZMod 2) → (Fin n → Fin r → ZMod 2))
    (hcov : ∀ f : Fin n → Fin r → ZMod 2, ∃ mem : Fin S → ZMod 2, decode mem = f) : n * r ≤ S := by
  choose enc henc using hcov
  have hinj : Function.Injective enc := fun f g hfg => by have := congrArg decode hfg; simpa only [henc] using this
  have hcard := Fintype.card_le_of_injective enc hinj
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hcard
  rw [← pow_mul, mul_comm r n] at hcard; exact (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp hcard

/-- Support `F_2` incidence matrix of `H : KHypergraph n m k`: entry `(i, v)` is `1` iff
`v ∈ H.choices i`. -/
def setIncidence2 {n m k : ℕ} (H : KHypergraph n m k) : Matrix (Fin n) (Fin m) (ZMod 2) :=
  fun i v => if v ∈ H.choices i then 1 else 0

/-- Parity `F_2` incidence matrix of `H : KHypergraph n m k`: entry `(i, v)` counts the parity of
multiplicity of `v` among `H.endpoints i`. -/
def parityIncidence2 {n m k : ℕ} (H : KHypergraph n m k) : Matrix (Fin n) (Fin m) (ZMod 2) :=
  fun i v => ∑ j : Fin k, if H.endpoints i j = v then 1 else 0

/-- Full row rank over `F_2`: the rows of `M : Matrix (Fin n) (Fin m) (ZMod 2)` are linearly
independent over `ZMod 2`. -/
def FullRowRank2 {n m : ℕ} (M : Matrix (Fin n) (Fin m) (ZMod 2)) : Prop :=
  LinearIndependent (ZMod 2) M.row

/-- Equivalence `FullRowRank2 M ↔ M.rank = n`. -/
theorem fullRowRank2_iff_rank_eq {n m : ℕ} (M : Matrix (Fin n) (Fin m) (ZMod 2)) : FullRowRank2 M ↔ M.rank = n := by
  unfold FullRowRank2; refine ⟨fun h => h.rank_matrix.trans (Fintype.card_fin n), fun hr => ?_⟩
  rw [Matrix.rank_eq_finrank_span_row] at hr
  exact linearIndependent_iff_card_eq_finrank_span.mpr ((Fintype.card_fin n).trans hr.symm)

private theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
private theorem zmod2_one_ne_zero : (1 : ZMod 2) ≠ 0 := fun h => absurd (congrArg ZMod.val h) (Nat.succ_ne_zero 0)
private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by rcases zmod2_cases x with rfl | rfl <;> rfl
private theorem sum_zmod2_eq {α : Type*} [AddCommMonoid α] (f : ZMod 2 → α) : ∑ b : ZMod 2, f b = f 0 + f 1 :=
  Fin.sum_univ_two f

/-- Combinatorial characterization of `F_2` full row rank: `FullRowRank2 M` holds iff no nonempty
subset of rows sums to the zero vector mod 2. -/
theorem fullRowRank2_iff_no_nonempty_zero_sum {n m : ℕ} (M : Matrix (Fin n) (Fin m) (ZMod 2)) :
    FullRowRank2 M ↔ ∀ A : Finset (Fin n), A.Nonempty → ∃ v : Fin m, ∑ i ∈ A, M i v ≠ 0 := by
  unfold FullRowRank2; rw [linearIndependent_iff']; constructor
  · intro h A ⟨i₀, hi₀⟩; by_contra hall
    have hall' : ∀ v : Fin m, ∑ i ∈ A, M i v = 0 := fun v => not_not.mp (not_exists.mp hall v)
    have hzero : ∑ i ∈ A, (1 : ZMod 2) • M.row i = 0 := by
      ext v; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul, Pi.zero_apply]; exact hall' v
    exact one_ne_zero (h A (fun _ => 1) hzero i₀ hi₀)
  · intro hno s g hsum i hi; by_contra hgi; let A : Finset (Fin n) := s.filter fun j => g j ≠ 0
    obtain ⟨v, hv⟩ := hno A ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩; apply hv
    have hrow := congrFun hsum v; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hrow
    have hsplit : ∑ j ∈ s, g j * M.row j v = ∑ j ∈ A, M j v := by
      rw [← Finset.sum_filter_add_sum_filter_not s (fun j => g j ≠ 0)]
      have hz : ∑ j ∈ s.filter (fun j => ¬ g j ≠ 0), g j * M.row j v = 0 := Finset.sum_eq_zero fun j hj => by
        rw [not_not.mp (Finset.mem_filter.mp hj).2, zero_mul]
      have h1 : ∑ j ∈ A, g j * M.row j v = ∑ j ∈ A, M j v := Finset.sum_congr rfl fun j hj => by
        rw [(zmod2_cases (g j)).resolve_left (Finset.mem_filter.mp hj).2, one_mul]; rfl
      rw [hz, add_zero]; exact h1
    exact hsplit ▸ hrow

/-- Row vector-combination form: `FullRowRank2 M` iff `c ᵥ* M = 0 → c = 0`. -/
theorem fullRowRank2_iff_vecMul_eq_zero {n m : ℕ} (M : Matrix (Fin n) (Fin m) (ZMod 2)) :
    FullRowRank2 M ↔ ∀ c : Fin n → ZMod 2, c ᵥ* M = 0 → c = 0 := by
  unfold FullRowRank2; rw [Fintype.linearIndependent_iff]
  have heq : ∀ c : Fin n → ZMod 2, (∑ j : Fin n, c j • M.row j = 0) ↔ c ᵥ* M = 0 := fun c => by
    simp only [funext_iff, vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.row_apply, Pi.zero_apply]
  exact ⟨fun h c hc => funext (h c ((heq c).mpr hc)), fun h c hc i => congrFun (h c ((heq c).mp hc)) i⟩

private theorem fullRowRank2_imp_orientable_of_support {n m k : ℕ} (H : KHypergraph n m k)
    (M : Matrix (Fin n) (Fin m) (ZMod 2)) (hsupp : ∀ i v, M i v ≠ 0 → v ∈ H.choices i)
    (hfr : FullRowRank2 M) : Orientable H := by
  rw [orientable_iff_orientableSub_univ, orientableSub_iff_hall]; intro A _
  let MA : Matrix {i : Fin n // i ∈ A} {v : Fin m // v ∈ H.support A} (ZMod 2) := fun i v => M i.1 v.1
  have hliA : LinearIndependent (ZMod 2) MA.row := by
    rw [linearIndependent_iff']; intro s g hsum i hi; have hzero : ∑ j ∈ s, g j • M.row j.1 = 0 := by
      ext v; by_cases hv : v ∈ H.support A
      · simpa only [MA, Matrix.row, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
          congrFun hsum ⟨v, hv⟩
      · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; refine Finset.sum_eq_zero fun j _ => ?_
        have hM0 : M j.1 v = 0 := by by_contra hne; exact hv (Finset.mem_biUnion.mpr ⟨j.1, j.2, hsupp j.1 v hne⟩)
        change g j * M j.1 v = 0; rw [hM0, mul_zero]
    exact (linearIndependent_iff'.mp (hfr.comp Subtype.val Subtype.val_injective)) s g hzero i hi
  have hle := Matrix.rank_le_card_width MA; rwa [hliA.rank_matrix, Fintype.card_coe, Fintype.card_coe] at hle

private theorem zero_row_sum_subset_twoCore {n m k : ℕ} (H : KHypergraph n m k)
    {A : Finset (Fin n)} (hzero : ∀ v : Fin m, ∑ j ∈ A, setIncidence2 H j v = 0) : A ⊆ twoCore H := by
  have hsub_step : A ⊆ peelStep H A := fun i hiA => Finset.mem_filter.mpr ⟨hiA, fun v hv => by
    have hvsum := hzero v; have hcnt : (((A.filter fun j => v ∈ H.choices j).card : ℕ) : ZMod 2) = 0 := by
      unfold setIncidence2 at hvsum
      rwa [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one] at hvsum
    obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff _ 2).mp hcnt
    have hpos : 0 < (A.filter fun j => v ∈ H.choices j).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hiA, hv⟩⟩
    rcases q with _ | q
    · rw [hq, mul_zero] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
    · unfold degIn; rw [hq, Nat.mul_succ]; exact Nat.le_add_left 2 (2 * q)⟩
  have hmono : ∀ {E₁ E₂ : Finset (Fin n)}, E₁ ⊆ E₂ → peelStep H E₁ ⊆ peelStep H E₂ := fun h12 i hi =>
    Finset.mem_filter.mpr ⟨h12 (Finset.mem_filter.mp hi).1, fun v hv =>
      le_trans ((Finset.mem_filter.mp hi).2 v hv) (Finset.card_le_card (Finset.filter_subset_filter _ h12))⟩
  have hsub_iter : ∀ t : ℕ, A ⊆ twoCoreIter H t := fun t => by
    induction t with
    | zero => exact Finset.subset_univ A
    | succ t ih => rw [twoCoreIter, Function.iterate_succ_apply']; exact Finset.Subset.trans hsub_step (hmono ih)
  exact hsub_iter n

/-- Every greedy-peelable hypergraph (`twoCore H = ∅`) has full `F_2` row rank (`setIncidence2 H`). -/
theorem peelable_imp_fullRowRank2 {n m k : ℕ} (H : KHypergraph n m k) (hp : Peelable H) :
    FullRowRank2 (setIncidence2 H) := by
  rw [fullRowRank2_iff_no_nonempty_zero_sum]; intro A hAne; by_contra hzero
  have hsub_core := zero_row_sum_subset_twoCore H fun v => not_not.mp (not_exists.mp hzero v)
  rw [hp] at hsub_core; exact hAne.ne_empty (Finset.subset_empty.mp hsub_core)

/-- Full `F_2` row rank (for either `setIncidence2 H` or `parityIncidence2 H`) implies `Orientable H`. -/
theorem fullRowRank2_imp_orientable {n m k : ℕ} (H : KHypergraph n m k) :
    (FullRowRank2 (setIncidence2 H) → Orientable H) ∧ (FullRowRank2 (parityIncidence2 H) → Orientable H) :=
  ⟨fullRowRank2_imp_orientable_of_support H (setIncidence2 H) fun i v hv => by
    by_contra hnv; exact hv (by simp only [setIncidence2, hnv, ite_false]),
   fullRowRank2_imp_orientable_of_support H (parityIncidence2 H) fun i v hv => by
    by_contra hnv; apply hv; unfold parityIncidence2; refine Finset.sum_eq_zero fun j _ => ?_
    have hne : H.endpoints i j ≠ v := fun he => hnv (he ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
    simp only [hne, ite_false]⟩

private theorem k43_inc (i v : Fin 4) : setIncidence2 k43Hypergraph i v = if i = v then 0 else 1 :=
  match i, v with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ => rfl
  | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩ | ⟨1, _⟩, ⟨0, _⟩
  | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩ | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩
  | ⟨2, _⟩, ⟨3, _⟩ | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ => rfl

/-- Strict gap `Peelable ⊂ FullRowRank2`: `k43Hypergraph` (`K_4^{(3)}`) has full `F_2` row rank
despite stalling greedy `2`-core peeling (`twoCore = univ`). -/
theorem k43_fullRowRank2_not_peelable :
    FullRowRank2 (setIncidence2 k43Hypergraph) ∧ ¬ Peelable k43Hypergraph := by
  refine ⟨?_, k43_twoCore_stalled_yet_orientable.2.1⟩
  rw [fullRowRank2_iff_vecMul_eq_zero]; intro c hc
  have hrow : ∀ v : Fin 4, (∑ i : Fin 4, c i) + c v = 0 := fun v => by
    have hv0 := congrFun hc v
    simp only [vecMul, dotProduct, k43_inc, mul_ite, mul_zero, mul_one, Pi.zero_apply] at hv0
    have hadd : (∑ i : Fin 4, if i = v then (0 : ZMod 2) else c i) + c v = ∑ i : Fin 4, c i := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]; simp only [eq_self, ite_true, zero_add]
      rw [show (∑ x ∈ Finset.univ.erase v, if x = v then (0 : ZMod 2) else c x) = ∑ x ∈ Finset.univ.erase v, c x from
        Finset.sum_congr rfl fun i hi => by simp only [(Finset.mem_erase.mp hi).1, ite_false],
        add_comm, Finset.add_sum_erase Finset.univ c (Finset.mem_univ v)]
    have := congrArg (· + c v) hadd; rw [hv0, zero_add, zmod2_add_self] at this; exact this.symm
  have hsum0 : ∑ i : Fin 4, c i = 0 := by
    let S := ∑ i : Fin 4, c i
    have htot := congrArg₂ (· + ·) (congrArg₂ (· + ·) (hrow 0) (hrow 1)) (congrArg₂ (· + ·) (hrow 2) (hrow 3))
    simp only [add_zero] at htot; change S + c 0 + (S + c 1) + (S + c 2 + (S + c 3)) = 0 at htot
    have hS_four : S = c 0 + c 1 + c 2 + c 3 := by
      dsimp only [S]; rw [Fin.sum_univ_four, add_assoc (c 0), add_assoc (c 0), add_assoc (c 1)]
    have hlhs : (S + c 0 + (S + c 1)) + (S + c 2 + (S + c 3)) = S := by
      have hre : (S + c 0 + (S + c 1)) + (S + c 2 + (S + c 3)) =
          ((S + S) + (S + S)) + (c 0 + c 1 + c 2 + c 3) := by ac_rfl
      rw [hre]; simp only [zmod2_add_self, zero_add, hS_four]
    exact hlhs.symm.trans htot
  ext v; have hv := hrow v; rwa [hsum0, zero_add] at hv

/-- `4`-cycle `C_4 ⊂ K_4` (`k = 2`) witnessing `FullRowRank2 ⊂ Orientable`: orientable (`i ↦ i`)
yet all 4 rows sum to `0` over `F_2`. -/
def dualK4Graph : KHypergraph 4 4 2 where
  endpoints := fun i j => match i.1, j.1 with
    | 0, 0 => 0 | 0, _ => 1 | 1, 0 => 1 | 1, _ => 2 | 2, 0 => 2 | 2, _ => 3 | _, 0 => 3 | _, _ => 0

/-- `dualK4Graph` is `Orientable` (`i ↦ i`) yet does not have `FullRowRank2`. -/
theorem dualK4_orientable_not_fullRowRank2 :
    Orientable dualK4Graph ∧ ¬ FullRowRank2 (setIncidence2 dualK4Graph) := by
  constructor
  · refine ⟨fun i => i, fun _ _ h => h, fun i => ?_⟩
    exact match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  · rw [fullRowRank2_iff_no_nonempty_zero_sum]; intro h
    obtain ⟨v, hv⟩ := h Finset.univ Finset.univ_nonempty; apply hv; rw [Fin.sum_univ_four]
    have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := match v with
      | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr (Or.inl rfl)
      | ⟨2, _⟩ => Or.inr (Or.inr (Or.inl rfl)) | ⟨3, _⟩ => Or.inr (Or.inr (Or.inr rfl))
    rcases hv' with rfl | rfl | rfl | rfl <;>
      (simp only [dualK4Graph, setIncidence2, KHypergraph.choices, Finset.mem_image,
        Finset.mem_univ, true_and, Fin.exists_fin_two]; rfl)

/-- Hybrid peeling + Gaussian elimination reduction: if the `twoCore H` rows of `setIncidence2 H` are
linearly independent over `F_2`, then the full `n × m` system has `FullRowRank2` (`rank = n`) and
every `rhs : Fin n → ZMod 2` admits an exact solution `x : Fin m → ZMod 2` (`(setIncidence2 H) *ᵥ x = rhs`). -/
theorem peel_plus_gaussian_elim_solves {n m k : ℕ} (H : KHypergraph n m k)
    (hcore : LinearIndependent (ZMod 2) fun i : {i : Fin n // i ∈ twoCore H} => (setIncidence2 H).row i.1) :
    FullRowRank2 (setIncidence2 H) ∧
      ∀ rhs : Fin n → ZMod 2, ∃ x : Fin m → ZMod 2, (setIncidence2 H) *ᵥ x = rhs := by
  have hfr : FullRowRank2 (setIncidence2 H) := by
    rw [fullRowRank2_iff_no_nonempty_zero_sum]; intro A ⟨i₀, hi₀⟩; by_contra hzero
    have hzero' : ∀ v : Fin m, ∑ j ∈ A, setIncidence2 H j v = 0 := fun v => not_not.mp (not_exists.mp hzero v)
    have hsub_core := zero_row_sum_subset_twoCore H hzero'
    let f : {i : Fin n // i ∈ A} → {i : Fin n // i ∈ twoCore H} := fun i => ⟨i.1, hsub_core i.2⟩
    let s : Finset {i : Fin n // i ∈ twoCore H} := A.attach.map ⟨f, fun _ _ hab => Subtype.ext (Subtype.mk.inj hab)⟩
    have hs_sum : ∑ j ∈ s, (1 : ZMod 2) • (setIncidence2 H).row j.1 = 0 := by
      ext v; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul, Pi.zero_apply, s, Finset.sum_map]
      exact (by simpa only [Matrix.row_apply, Function.Embedding.coeFn_mk] using
        Finset.sum_attach A (fun x => setIncidence2 H x v) :
        ∑ x ∈ A.attach, (setIncidence2 H).row (f x).1 v = ∑ x ∈ A, setIncidence2 H x v).trans (hzero' v)
    exact one_ne_zero ((linearIndependent_iff'.mp hcore) s (fun _ => 1) hs_sum
      ⟨i₀, hsub_core hi₀⟩ (Finset.mem_map.mpr ⟨⟨i₀, hi₀⟩, Finset.mem_attach _ _, rfl⟩))
  refine ⟨hfr, fun rhs => ?_⟩
  have hrank : (setIncidence2 H).rank = n := (fullRowRank2_iff_rank_eq _).mp hfr; rw [Matrix.rank] at hrank
  have htop := Submodule.eq_top_of_finrank_eq
    (hrank.trans ((Fintype.card_fin n).symm.trans (Module.finrank_pi (ZMod 2)).symm))
  exact LinearMap.mem_range.mp (htop.symm ▸ Submodule.mem_top)

open Classical in
/-- Uniform probability over a finite type `Ω` (internal to Section 2). -/
noncomputable def dp08UnifProb {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : ℝ :=
  ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ)

private theorem dp08UnifProb_eq_card_div {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    dp08UnifProb P = ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold dp08UnifProb; rw [Finset.filter_congr_decidable]

open Classical in
/-- Uniform expectation over a finite type `Ω` (internal to Section 2). -/
noncomputable def dp08UnifExpect {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ ω : Ω, f ω) / (Fintype.card Ω : ℝ)

/-- Additive character `chi2 : ZMod 2 → ℝ` (`0 ↦ 1`, `1 ↦ -1`). -/
def chi2 (z : ZMod 2) : ℝ := if z = 0 then 1 else -1

/-- Value of the `GF(2)` character `chi2` at `0`. -/
@[simp] theorem chi2_zero : chi2 0 = 1 := by simp only [chi2, ite_true]
/-- Value of the `GF(2)` character `chi2` at `1`. -/
@[simp] theorem chi2_one : chi2 1 = -1 := by simp only [chi2, zmod2_one_ne_zero, ite_false]

/-- Multiplicativity of the additive `GF(2)` character `chi2`. -/
theorem chi2_add (a b : ZMod 2) : chi2 (a + b) = chi2 a * chi2 b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp only [zero_add, add_zero, show (1 + 1 : ZMod 2) = 0 from rfl, chi2_zero, chi2_one, mul_one, mul_neg, neg_neg]

/-- Character identity `chi2 (∑ i ∈ s, f i) = ∏ i ∈ s, chi2 (f i)`. -/
theorem chi2_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ZMod 2) :
    chi2 (∑ i ∈ s, f i) = ∏ i ∈ s, chi2 (f i) := by
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty, chi2_zero, Finset.prod_empty]
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, chi2_add, ih]

/-- Walsh–Hadamard orthogonality on `(Fin m → ZMod 2)`: `∑ y, chi2 (u ⬝ᵥ y) = 2^m` iff `u = 0`. -/
theorem sum_chi2_dotProduct {m : ℕ} (u : Fin m → ZMod 2) :
    ∑ y : Fin m → ZMod 2, chi2 (u ⬝ᵥ y) = if u = 0 then (2 : ℝ) ^ m else 0 := by
  have heq : ∑ y : Fin m → ZMod 2, chi2 (u ⬝ᵥ y) = ∑ y : Fin m → ZMod 2, ∏ v : Fin m, chi2 (u v * y v) :=
    Finset.sum_congr rfl fun y _ => chi2_sum Finset.univ (fun v => u v * y v)
  rw [heq, ← Fintype.prod_sum (fun v (b : ZMod 2) => chi2 (u v * b))]
  by_cases hu : u = 0
  · subst hu; simp only [ite_true]
    calc ∏ v : Fin m, ∑ b : ZMod 2, chi2 ((0 : Fin m → ZMod 2) v * b)
        = ∏ _v : Fin m, (2 : ℝ) := Finset.prod_congr rfl fun _ _ => by
          rw [sum_zmod2_eq, Pi.zero_apply, zero_mul, zero_mul, chi2_zero, one_add_one_eq_two]
      _ = (2 : ℝ) ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · simp only [hu, ite_false]
    have hne : ∃ v₀ : Fin m, u v₀ ≠ 0 := by by_contra hall; exact hu (funext fun v => not_not.mp (not_exists.mp hall v))
    rcases hne with ⟨v₀, hv₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
    rw [(zmod2_cases (u v₀)).resolve_left hv₀, sum_zmod2_eq, one_mul, one_mul, chi2_zero, chi2_one, add_neg_cancel]

private theorem sum_chi2_eq_sub_two_wt {m : ℕ} (y : Fin m → ZMod 2) :
    ∑ v : Fin m, chi2 (y v) = (m : ℝ) - 2 * ((Finset.univ.filter fun v : Fin m => y v = 1).card : ℝ) := by
  let W : Finset (Fin m) := Finset.univ.filter fun v : Fin m => y v = 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : Fin m => y v = 1)]
  have hneg : ∑ v ∈ W, chi2 (y v) = -(W.card : ℝ) := (Finset.sum_congr rfl fun v hv => by
    rw [(Finset.mem_filter.mp hv).2, chi2_one]).trans (by rw [Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one])
  have hf : Finset.univ.filter (fun v : Fin m => ¬ y v = 1) = Finset.univ \ W := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, W]
  have hpos : ∑ v ∈ Finset.univ \ W, chi2 (y v) = ((m - W.card : ℕ) : ℝ) := (Finset.sum_congr rfl fun v hv => by
    rw [(zmod2_cases (y v)).resolve_right fun h1 =>
      (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩), chi2_zero]).trans (by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin])
  have hWm : W.card ≤ m := (Finset.card_le_univ W).trans_eq (Fintype.card_fin m)
  change ∑ v ∈ W, chi2 (y v) + ∑ v ∈ Finset.univ.filter (fun v : Fin m => ¬ y v = 1), chi2 (y v) = _
  rw [hf, hneg, hpos, Nat.cast_sub hWm, two_mul]; dsimp only [W]; simp only [sub_eq_add_neg, neg_add_rev]; ac_rfl

private theorem sum_zmod2_choose {m : ℕ} (F : ℕ → ℝ) :
    ∑ y : Fin m → ZMod 2, F (Finset.univ.filter fun v : Fin m => y v = 1).card =
      ∑ w ∈ Finset.range (m + 1), (Nat.choose m w : ℝ) * F w := by
  let eqM : (Fin m → ZMod 2) ≃ Finset (Fin m) :=
    { toFun := fun y => Finset.univ.filter fun v => y v = 1, invFun := fun W v => if v ∈ W then 1 else 0
      left_inv := fun y => funext fun v => by rcases zmod2_cases (y v) with h | h <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, h, zero_ne_one, ite_false, ite_true]
      right_inv := fun W => by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ite_eq_left_iff, zero_ne_one, imp_false, not_not] }
  have hs := Fintype.sum_equiv eqM (fun y => F (Finset.univ.filter fun v => y v = 1).card)
    (fun W => F W.card) fun _ => rfl
  rw [hs, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (m + 1)) (g := Finset.card)
    fun W _ => Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.card_le_univ W).trans_eq (Fintype.card_fin m)))]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hfib : (Finset.univ.filter fun W : Finset (Fin m) => W.card = w) = Finset.powersetCard w Finset.univ := by
    ext W; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard, Finset.subset_univ]
  rw [Finset.sum_congr rfl fun W hW => by rw [(Finset.mem_filter.mp hW).2], Finset.sum_const, hfib,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Expectation of `chi2 ((c ᵥ* parityIncidence2 ⟨h⟩) ⬝ᵥ y)` for fixed `c` and `y`. -/
theorem expect_chi2_parityIncidence2 {n m k : ℕ} (hm : 0 < m) (c : Fin n → ZMod 2) (y : Fin m → ZMod 2) :
    dp08UnifExpect (fun h : Fin n → Fin k → Fin m => chi2 ((c ᵥ* parityIncidence2 ⟨h⟩) ⬝ᵥ y)) =
      (1 - 2 * ((Finset.univ.filter fun v : Fin m => y v = 1).card : ℝ) / (m : ℝ)) ^
        (k * (Finset.univ.filter fun i : Fin n => c i = 1).card) := by
  let S : Finset (Fin n) := Finset.univ.filter fun i => c i = 1
  let W : Finset (Fin m) := Finset.univ.filter fun v => y v = 1
  have h1y : ∑ v : Fin m, chi2 (y v) = (m : ℝ) - 2 * (W.card : ℝ) := sum_chi2_eq_sub_two_wt y
  have hdot : ∀ h : Fin n → Fin k → Fin m, (c ᵥ* parityIncidence2 ⟨h⟩) ⬝ᵥ y = ∑ i ∈ S, ∑ j : Fin k, y (h i j) := by
    intro h; unfold dotProduct vecMul parityIncidence2; have h1 : ∀ i : Fin n,
        ∑ v : Fin m, c i * (∑ j : Fin k, if h i j = v then (1 : ZMod 2) else 0) * y v =
          c i * ∑ j : Fin k, y (h i j) := fun i => by
      have hm1 : ∀ v : Fin m, c i * (∑ j : Fin k, if h i j = v then (1 : ZMod 2) else 0) * y v =
          c i * ∑ j : Fin k, (if h i j = v then y v else 0) := fun v => by
        rw [mul_assoc, Finset.sum_mul]
        exact congrArg (c i * ·) (Finset.sum_congr rfl fun j _ => by split_ifs <;> simp only [one_mul, zero_mul])
      simp_rw [hm1, ← Finset.mul_sum]; rw [Finset.sum_comm]
      exact congrArg (c i * ·)
        (Finset.sum_congr rfl fun j _ => by simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true])
    have hs1 : ∑ v : Fin m, (∑ i : Fin n, c i * (∑ j : Fin k, if h i j = v then 1 else 0)) * y v =
        ∑ i : Fin n, c i * ∑ j : Fin k, y (h i j) := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => h1 i
    change ∑ v : Fin m, (∑ i : Fin n, c i * (∑ j : Fin k, if h i j = v then 1 else 0)) * y v = _
    rw [hs1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => c i = 1)]
    have hz : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ c i = 1), c i * ∑ j : Fin k, y (h i j) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [(zmod2_cases (c i)).resolve_right (Finset.mem_filter.mp hi).2, zero_mul]
    have hones : ∑ i ∈ S, c i * ∑ j : Fin k, y (h i j) = ∑ i ∈ S, ∑ j : Fin k, y (h i j) :=
      Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2, one_mul]
    exact (congrArg₂ (· + ·) hones hz).trans (add_zero _)
  let eqH : (Fin n → Fin k → Fin m) ≃ (Fin n × Fin k → Fin m) :=
    { toFun := fun h p => h p.1 p.2, invFun := fun g i j => g (i, j)
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let term : Fin n × Fin k → Fin m → ℝ := fun e v => if e.1 ∈ S then chi2 (y v) else 1
  have hfltS : Finset.univ.filter (fun i : Fin n => i ∈ S) = S := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hsum_h : ∑ h : Fin n → Fin k → Fin m, chi2 ((c ᵥ* parityIncidence2 ⟨h⟩) ⬝ᵥ y) =
      ((m : ℝ) - 2 * (W.card : ℝ)) ^ (k * S.card) * (m : ℝ) ^ (k * (n - S.card)) := by
    have hch : ∑ h : Fin n → Fin k → Fin m, chi2 ((c ᵥ* parityIncidence2 ⟨h⟩) ⬝ᵥ y) =
        ∑ p : Fin n × Fin k → Fin m, ∏ e : Fin n × Fin k, term e (p e) := by
      refine Fintype.sum_equiv eqH _ _ fun h => ?_
      rw [hdot h, chi2_sum, Fintype.prod_prod_type,
        ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i ∈ S), hfltS]
      have h1 : ∏ i ∈ S, (∏ j : Fin k, term (i, j) (eqH h (i, j))) = ∏ i ∈ S, chi2 (∑ j : Fin k, y (h i j)) :=
        Finset.prod_congr rfl fun i hi => by
          rw [chi2_sum]; exact Finset.prod_congr rfl fun j _ => by simp only [term, hi, ite_true, eqH, Equiv.coe_fn_mk]
      have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i ∈ S),
          (∏ j : Fin k, term (i, j) (eqH h (i, j))) = 1 := Finset.prod_eq_one fun i hi =>
        Finset.prod_eq_one fun j _ => by simp only [term, (Finset.mem_filter.mp hi).2, ite_false]
      rw [h1, h2, mul_one]
    rw [hch, ← Fintype.prod_sum term, Fintype.prod_prod_type]
    have hprod_i : ∀ i : Fin n, (∏ j : Fin k, ∑ v : Fin m, term (i, j) v) =
        if i ∈ S then ((m : ℝ) - 2 * (W.card : ℝ)) ^ k else (m : ℝ) ^ k := fun i => by
      by_cases hi : i ∈ S
      · simp only [term, hi, ite_true, h1y, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      · simp only [term, hi, ite_false, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.prod_const]
    simp_rw [hprod_i]; rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i ∈ S), hfltS]
    have hp1 : ∏ i ∈ S, (if i ∈ S then ((m : ℝ) - 2 * (W.card : ℝ)) ^ k else (m : ℝ) ^ k) =
        ((m : ℝ) - 2 * (W.card : ℝ)) ^ (k * S.card) := by
      rw [Finset.prod_congr rfl (g := fun _ => ((m : ℝ) - 2 * (W.card : ℝ)) ^ k)
        (fun i hi => if h : i ∈ S then by simp only [h, ite_true] else absurd hi h),
        Finset.prod_const, ← pow_mul, mul_comm]
    have hp2 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ S),
        (if i ∈ S then ((m : ℝ) - 2 * (W.card : ℝ)) ^ k else (m : ℝ) ^ k) = (m : ℝ) ^ (k * (n - S.card)) := by
      have hf : Finset.univ.filter (fun i : Fin n => i ∉ S) = Finset.univ \ S := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      rw [hf, Finset.prod_congr rfl (g := fun _ => (m : ℝ) ^ k)
        (fun i hi => if h : i ∈ S then absurd h (Finset.mem_sdiff.mp hi).2 else by simp only [h, ite_false]),
        Finset.prod_const, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
    rw [hp1, hp2]
  unfold dp08UnifExpect; simp only [hsum_h, Fintype.card_fun, Fintype.card_fin, ← pow_mul]
  have hSn : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  have hm_pos : (0 : ℝ) < m := nat_pos_R hm
  rw [Nat.cast_pow m (k * n), show (m : ℝ) ^ (k * n) = (m : ℝ) ^ (k * S.card) * (m : ℝ) ^ (k * (n - S.card)) by
    rw [← pow_add, ← mul_add, Nat.add_sub_of_le hSn], mul_div_mul_right _ _ (pow_ne_zero _ hm_pos.ne'), ← div_pow]
  congr 1; dsimp only [W]; rw [sub_div, div_self hm_pos.ne', mul_div_assoc]

private theorem dp08UnifProb_exists_le_sum {Ω ι : Type*} [Fintype Ω] (I : Finset ι) (P : ι → Ω → Prop) :
    dp08UnifProb (fun ω => ∃ i ∈ I, P i ω) ≤ ∑ i ∈ I, dp08UnifProb (P i) := by
  classical
  have hcard : (Finset.univ.filter fun ω => ∃ i ∈ I, P i ω).card ≤ ∑ i ∈ I, (Finset.univ.filter fun ω => P i ω).card :=
    (Finset.card_le_card (t := I.biUnion fun i => Finset.univ.filter (P i)) fun ω hω => by
      rcases (Finset.mem_filter.mp hω).2 with ⟨i, hi, hP⟩
      exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩⟩).trans Finset.card_biUnion_le
  rw [dp08UnifProb_eq_card_div]; simp_rw [dp08UnifProb_eq_card_div, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)

private theorem dp08_sum_weight_ge_two (n : ℕ) (x : ℝ) :
    ∑ c ∈ Finset.univ.filter (fun c : Fin n → ZMod 2 => 2 ≤ (Finset.univ.filter fun i : Fin n => c i = 1).card),
      x ^ (Finset.univ.filter fun i : Fin n => c i = 1).card = (1 + x) ^ n - 1 - (n : ℝ) * x := by
  classical
  let wtN : (Fin n → ZMod 2) → ℕ := fun c => (Finset.univ.filter fun i : Fin n => c i = 1).card
  have htot_c : ∑ c : Fin n → ZMod 2, x ^ wtN c = (1 + x) ^ n := by
    rw [sum_zmod2_choose (fun w => x ^ w)]
    have hgr : ∑ t ∈ Finset.range (n + 1), (Nat.choose n t : ℝ) * x ^ t =
        ∑ t ∈ Finset.range (n + 1), x ^ t * (1 : ℝ) ^ (n - t) * (Nat.choose n t : ℝ) :=
      Finset.sum_congr rfl fun t _ => by rw [one_pow, mul_one, mul_comm]
    rw [hgr, ← add_pow x 1 n, add_comm]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin n → ZMod 2 => 2 ≤ wtN c)] at htot_c
  let unitVec : Fin n ↪ (Fin n → ZMod 2) :=
    { toFun := fun i j => if j = i then 1 else 0
      inj' := fun i₁ i₂ h => by
        have h1 : (if i₁ = i₁ then (1 : ZMod 2) else 0) = if i₁ = i₂ then (1 : ZMod 2) else 0 := congrFun h i₁
        by_contra hne; simp only [ite_true, hne, ite_false] at h1; exact absurd h1 zmod2_one_ne_zero }
  have unitVec_apply : ∀ i j : Fin n, unitVec i j = if j = i then 1 else 0 := fun _ _ => rfl
  have hs0 : wtN 0 = 0 := (Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun j hj =>
    zmod2_one_ne_zero (Finset.mem_filter.mp hj).2.symm))
  have hw1 : ∀ i : Fin n, wtN (unitVec i) = 1 := fun i => Finset.card_eq_one.mpr ⟨i, by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, unitVec_apply, ite_eq_left_iff,
      zero_ne_one, imp_false, not_not, Finset.mem_singleton]⟩
  have hlt2 : ∑ c ∈ Finset.univ.filter (fun c : Fin n → ZMod 2 => ¬ 2 ≤ wtN c), x ^ wtN c = 1 + (n : ℝ) * x := by
    have h01 : Finset.univ.filter (fun c : Fin n → ZMod 2 => ¬ 2 ≤ wtN c) = {0} ∪ Finset.univ.map unitVec := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_singleton, Finset.mem_map]
      constructor
      · intro hlt
        have hcases : wtN c = 0 ∨ wtN c = 1 := by
          rcases h : wtN c with _ | _ | k
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd (h ▸ Nat.add_le_add_right (Nat.zero_le k) 2) hlt
        rcases hcases with hw0 | hw1'
        · left; ext i; by_contra hci
          have hpos : 0 < wtN c := Finset.card_pos.mpr
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (zmod2_cases (c i)).resolve_left hci⟩⟩
          rw [hw0] at hpos; exact Nat.lt_irrefl 0 hpos
        · right; rw [Finset.card_eq_one] at hw1'; rcases hw1' with ⟨i, hi⟩; refine ⟨i, ?_⟩; ext j
          have hj := Finset.ext_iff.mp hi j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hj
          rw [unitVec_apply]; by_cases hji : j = i
          · subst hji; simp only [ite_true]; exact (hj.mpr rfl).symm
          · simp only [hji, ite_false]; exact ((zmod2_cases (c j)).resolve_right fun h1 => hji (hj.mp h1)).symm
      · rintro (rfl | ⟨i, _, rfl⟩)
        · exact (by rw [hs0]; exact Nat.not_succ_le_zero 1 : ¬ 2 ≤ wtN 0)
        · exact (by rw [hw1 i]; exact Nat.not_succ_le_self 1 : ¬ 2 ≤ wtN (unitVec i))
    rw [h01, Finset.sum_union]
    · rw [Finset.sum_singleton, hs0, pow_zero, Finset.sum_map]
      simp_rw [hw1, pow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · rw [Finset.disjoint_singleton_left, Finset.mem_map]; rintro ⟨i, _, hi⟩
      exact absurd (by simpa only [unitVec_apply, ite_true, Pi.zero_apply] using congrFun hi i) zmod2_one_ne_zero
  rw [hlt2] at htot_c; exact eq_sub_of_add_eq htot_c |>.trans (sub_add_eq_sub_sub _ 1 ((n : ℝ) * x))

/-- **`Dietzfelbinger–Pagh '08` Swapped `F_2` Character Bound (`dp08_character_prob_formula`):**
For any `0 < m`, `Odd k`, and uniform random `h : Fin n → Fin k → Fin m`,
`Pr[¬ FullRowRank2 (parityIncidence2 ⟨h⟩)]` is at most
`2^{-m} ∑_{w=0}^m (m choose w) ((1 + (1 - 2w/m)^k)^n - 1 - n (1 - 2w/m)^k)`. -/
theorem dp08_character_prob_formula {n m k : ℕ} (hm : 0 < m) (hk : Odd k) :
    dp08UnifProb (fun h : Fin n → Fin k → Fin m => ¬ FullRowRank2 (parityIncidence2 ⟨h⟩)) ≤
      (1 / (2 : ℝ) ^ m) * ∑ w ∈ Finset.range (m + 1), (Nat.choose m w : ℝ) *
        ((1 + (1 - 2 * (w : ℝ) / (m : ℝ)) ^ k) ^ n - 1 - (n : ℝ) * (1 - 2 * (w : ℝ) / (m : ℝ)) ^ k) := by
  classical
  let wtN : (Fin n → ZMod 2) → ℕ := fun c => (Finset.univ.filter fun i : Fin n => c i = 1).card
  let ge2C : Finset (Fin n → ZMod 2) := Finset.univ.filter fun c => 2 ≤ wtN c
  have hsub : dp08UnifProb (fun h : Fin n → Fin k → Fin m => ¬ FullRowRank2 (parityIncidence2 ⟨h⟩)) ≤
      dp08UnifProb (fun h : Fin n → Fin k → Fin m => ∃ c ∈ ge2C, c ᵥ* parityIncidence2 ⟨h⟩ = 0) := by
    have hcard : (Finset.univ.filter fun h : Fin n → Fin k → Fin m => ¬ FullRowRank2 (parityIncidence2 ⟨h⟩)).card ≤
        (Finset.univ.filter fun h : Fin n → Fin k → Fin m => ∃ c ∈ ge2C, c ᵥ* parityIncidence2 ⟨h⟩ = 0).card := by
      refine Finset.card_le_card fun h hh => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hnot := (Finset.mem_filter.mp hh).2; rw [fullRowRank2_iff_vecMul_eq_zero] at hnot
      have hex : ∃ c : Fin n → ZMod 2, c ᵥ* parityIncidence2 ⟨h⟩ = 0 ∧ c ≠ 0 := by
        by_contra hall; exact hnot fun c hc => by_contra fun hne => hall ⟨c, hc, hne⟩
      rcases hex with ⟨c, hc0, hcne⟩
      have hwt_pos : 1 ≤ wtN c := by
        by_contra hlt; apply hcne; ext i; by_contra hci
        exact hlt (Finset.card_pos.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (zmod2_cases (c i)).resolve_left hci⟩⟩)
      have hwt_ne1 : wtN c ≠ 1 := by
        intro hw1; rw [Finset.card_eq_one] at hw1; rcases hw1 with ⟨i₀, hi₀⟩
        have hc_filt : ∀ i : Fin n, c i = if i = i₀ then (1 : ZMod 2) else 0 := fun i => by
          have hmem : i ∈ Finset.univ.filter (fun j : Fin n => c j = 1) ↔ i = i₀ := by rw [hi₀, Finset.mem_singleton]
          by_cases hii : i = i₀
          · subst hii; simp only [ite_true]; exact (Finset.mem_filter.mp (hmem.mpr rfl)).2
          · simp only [hii, ite_false]
            exact (zmod2_cases (c i)).resolve_right fun h1 =>
              hii (hmem.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
        have hsum_v : ∑ v : Fin m, (c ᵥ* parityIncidence2 ⟨h⟩) v = (k : ZMod 2) := by
          have hs1 : ∑ v : Fin m, (c ᵥ* parityIncidence2 ⟨h⟩) v =
              ∑ v : Fin m, ∑ j : Fin k, (if h i₀ j = v then (1 : ZMod 2) else 0) :=
            Finset.sum_congr rfl fun v _ => by
              change ∑ i : Fin n, c i * ∑ j : Fin k, (if h i j = v then (1 : ZMod 2) else 0) = _
              rw [Finset.sum_eq_single i₀]
              · simp only [hc_filt i₀, ite_true, one_mul]
              · intro i _ hne; simp only [hc_filt i, hne, ite_false, zero_mul]
              · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
          rw [hs1, Finset.sum_comm, Finset.sum_congr rfl (g := fun _ => (1 : ZMod 2)) (fun j _ =>
            (Finset.sum_ite_eq Finset.univ (h i₀ j) (fun _ => (1 : ZMod 2))).trans
              (by simp only [Finset.mem_univ, ite_true])),
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        rw [hc0] at hsum_v; simp only [Pi.zero_apply, Finset.sum_const_zero] at hsum_v
        rcases hk with ⟨q, hq⟩; rcases (ZMod.natCast_eq_zero_iff k 2).mp hsum_v.symm with ⟨t, ht⟩
        have hmod := congrArg (· % 2) (hq.symm.trans ht)
        rw [Nat.mul_add_mod, Nat.mul_mod_right] at hmod; exact Nat.one_ne_zero hmod
      have h2wt : 2 ≤ wtN c := by
        rcases hw : wtN c with _ | _ | r
        · rw [hw] at hwt_pos; exact absurd hwt_pos (Nat.not_succ_le_zero 0)
        · exact absurd hw hwt_ne1
        · exact Nat.add_le_add_right (Nat.zero_le r) 2
      exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2wt⟩, hc0⟩
    rw [dp08UnifProb_eq_card_div, dp08UnifProb_eq_card_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)
  have hunion := le_trans hsub (dp08UnifProb_exists_le_sum ge2C
    (fun c (h : Fin n → Fin k → Fin m) => c ᵥ* parityIncidence2 ⟨h⟩ = 0))
  have hprob_c : ∀ c : Fin n → ZMod 2,
      dp08UnifProb (fun h : Fin n → Fin k → Fin m => c ᵥ* parityIncidence2 ⟨h⟩ = 0) =
      (1 / (2 : ℝ) ^ m) * ∑ w ∈ Finset.range (m + 1),
        (Nat.choose m w : ℝ) * ((1 - 2 * (w : ℝ) / (m : ℝ)) ^ k) ^ (wtN c) := fun c => by
    have hortho : dp08UnifProb (fun h : Fin n → Fin k → Fin m => c ᵥ* parityIncidence2 ⟨h⟩ = 0) =
        (1 / (2 : ℝ) ^ m) * ∑ y : Fin m → ZMod 2,
          dp08UnifExpect (fun h : Fin n → Fin k → Fin m => chi2 ((c ᵥ* parityIncidence2 ⟨h⟩) ⬝ᵥ y)) := by
      rw [dp08UnifProb_eq_card_div (P := fun h => c ᵥ* parityIncidence2 ⟨h⟩ = 0)]
      unfold dp08UnifExpect; rw [← Finset.sum_div, Finset.sum_comm]; have hcard_eq : (2 : ℝ) ^ m *
          ((Finset.univ.filter fun h : Fin n → Fin k → Fin m => c ᵥ* parityIncidence2 ⟨h⟩ = 0).card : ℝ) =
          ∑ h : Fin n → Fin k → Fin m, ∑ y : Fin m → ZMod 2, chi2 ((c ᵥ* parityIncidence2 ⟨h⟩) ⬝ᵥ y) := by
        simp_rw [sum_chi2_dotProduct]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [← hcard_eq, mul_div_assoc', ← mul_assoc, one_div_mul_cancel (pow_ne_zero m two_ne_zero), one_mul]
    rw [hortho]; congr 1; simp_rw [expect_chi2_parityIncidence2 hm, pow_mul]
    exact sum_zmod2_choose (fun w => ((1 - 2 * (w : ℝ) / (m : ℝ)) ^ k) ^ wtN c)
  refine le_trans hunion (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun c _ => hprob_c c, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => by rw [← Finset.mul_sum, dp08_sum_weight_ge_two n _]

/-- Binary entropy function `H2 p = -(p log p + (1 - p) log (1 - p))` on `(0, 1)`. -/
noncomputable def binaryEntropy (p : ℝ) : ℝ := -(p * Real.log p + (1 - p) * Real.log (1 - p))

/-- Binomial entropy bound `(m choose w : ℝ) ≤ exp (m * H2 (w / m))` for `0 < w < m`. -/
private theorem choose_le_exp_entropy {m w : ℕ} (hw0 : 0 < w) (hwm : w < m) :
    (Nat.choose m w : ℝ) ≤ Real.exp ((m : ℝ) * binaryEntropy ((w : ℝ) / (m : ℝ))) := by
  let p : ℝ := (w : ℝ) / (m : ℝ)
  have hm_pos : (0 : ℝ) < m := nat_pos_R (lt_trans hw0 hwm); have hp0 : 0 < p := div_pos (nat_pos_R hw0) hm_pos
  have hp1 : p < 1 := (div_lt_one hm_pos).mpr (by exact_mod_cast hwm); have h1p0 : 0 < 1 - p := sub_pos.mpr hp1
  have hterm : (Nat.choose m w : ℝ) * p ^ w * (1 - p) ^ (m - w) ≤ 1 := by
    have hbin : ∑ j ∈ Finset.range (m + 1), p ^ j * (1 - p) ^ (m - j) * (Nat.choose m j : ℝ) = 1 := by
      rw [← add_pow p (1 - p) m, add_sub_cancel, one_pow]
    have hle := Finset.single_le_sum (f := fun j => p ^ j * (1 - p) ^ (m - j) * (Nat.choose m j : ℝ))
      (fun j _ => mul_nonneg (mul_nonneg (pow_nonneg hp0.le j) (pow_nonneg h1p0.le (m - j))) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_of_lt hwm))
    rw [hbin] at hle; exact hle.trans_eq' (by ac_rfl)
  have hdiv : (Nat.choose m w : ℝ) ≤ (p ^ w * (1 - p) ^ (m - w))⁻¹ := by
    rw [← one_div, le_div_iff₀ (mul_pos (pow_pos hp0 w) (pow_pos h1p0 (m - w)))]
    exact hterm.trans_eq' (mul_assoc _ _ _)
  refine hdiv.trans_eq ?_
  rw [show p ^ w = Real.exp ((w : ℝ) * Real.log p) from by rw [← Real.exp_log (pow_pos hp0 w), Real.log_pow],
    show (1 - p) ^ (m - w) = Real.exp (((m - w : ℕ) : ℝ) * Real.log (1 - p)) from by
      rw [← Real.exp_log (pow_pos h1p0 (m - w)), Real.log_pow],
    ← Real.exp_add, ← Real.exp_neg]
  congr 1; unfold binaryEntropy; rw [Nat.cast_sub hwm.le]; dsimp only [p]
  rw [show 1 - (w : ℝ) / (m : ℝ) = ((m : ℝ) - (w : ℝ)) / (m : ℝ) from by rw [sub_div, div_self hm_pos.ne'], mul_neg]
  congr 1; rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hm_pos.ne', ← mul_assoc, mul_div_cancel₀ _ hm_pos.ne']

private theorem half_exp_add_neg_le_exp_sq_half (x : ℝ) :
    (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
  suffices h : ∀ t : ℝ, 0 ≤ t → (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (t ^ 2 / 2) by
    rcases le_total 0 x with hx | hx
    · exact h x hx
    · simpa only [neg_neg, neg_sq, add_comm] using h (-x) (neg_nonneg.mpr hx)
  intro t ht; let g : ℝ → ℝ := fun a => Real.exp (-(a ^ 2 / 2)) * ((Real.exp a + Real.exp (-a)) / 2)
  have hg_der : ∀ a : ℝ, HasDerivAt g
      (Real.exp (-(a ^ 2 / 2)) * (((1 - a) * Real.exp a - (1 + a) * Real.exp (-a)) / 2)) a := fun a => by
    have h1 := hasDerivAt_congr_deriv ((hasDerivAt_pow 2 a).div_const 2).fun_neg.exp (by
      rw [Nat.cast_two, pow_one, mul_div_cancel_left₀ a two_ne_zero])
    have he := hasDerivAt_congr_deriv (hasDerivAt_neg a).exp (mul_neg_one _)
    have h2 := hasDerivAt_congr_deriv (((Real.hasDerivAt_exp a).fun_add he).div_const 2) (by rw [← sub_eq_add_neg])
    refine hasDerivAt_congr_deriv (h1.fun_mul h2) ?_
    rw [mul_assoc (Real.exp (-(a ^ 2 / 2))), ← mul_add, ← mul_div_assoc, ← add_div]; congr 1; congr 1
    simp only [neg_mul, mul_add, neg_add_rev, add_mul, one_mul, sub_eq_add_neg, add_assoc]
    rw [add_comm (Real.exp a) (-Real.exp (-a)), ← add_assoc (-(a * Real.exp (-a))),
      add_comm (-(a * Real.exp (-a)) + -Real.exp (-a)) (Real.exp a),
      add_left_comm (-(a * Real.exp a)) (Real.exp a), add_comm (-(a * Real.exp (-a))) (-Real.exp (-a))]
  have hk_nonpos : ∀ a : ℝ, 0 ≤ a → (1 - a) * Real.exp a - (1 + a) * Real.exp (-a) ≤ 0 := by
    let k : ℝ → ℝ := fun a => (1 - a) * Real.exp a - (1 + a) * Real.exp (-a)
    have hk_der : ∀ a : ℝ, HasDerivAt k (-a * (Real.exp a - Real.exp (-a))) a := fun a => by
      have h1 := ((hasDerivAt_const a (1 : ℝ)).fun_sub (hasDerivAt_id' a)).fun_mul (Real.hasDerivAt_exp a)
      have he := hasDerivAt_congr_deriv (hasDerivAt_neg a).exp (mul_neg_one _)
      refine hasDerivAt_congr_deriv
        (h1.fun_sub (((hasDerivAt_const a (1 : ℝ)).fun_add (hasDerivAt_id' a)).fun_mul he)) ?_
      rw [zero_sub, zero_add, neg_one_mul, one_mul, sub_mul, add_mul, one_mul, one_mul, mul_neg,
        ← add_sub_assoc, neg_add_cancel, zero_sub, ← add_assoc, add_neg_cancel, zero_add, mul_sub, neg_mul, neg_mul]
    have hk_anti : AntitoneOn k (Set.Ici 0) := anti_deriv (convex_Ici 0) (fun a _ => hk_der a) fun a ha => by
      rw [interior_Ici] at ha
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le)
        (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_self ha.le)))
    intro a ha; have h0 := hk_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ha) ha
    rwa [show k 0 = 0 by simp only [k, sub_zero, add_zero, neg_zero, Real.exp_zero, one_mul, sub_self]] at h0
  have hg_anti : AntitoneOn g (Set.Ici 0) := anti_deriv (convex_Ici 0) (fun a _ => hg_der a) fun a ha => by
    rw [interior_Ici] at ha
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (div_nonpos_of_nonpos_of_nonneg (hk_nonpos a ha.le) zero_lt_two.le)
  have hg_le1 := hg_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  rw [show g 0 = 1 by simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    Real.exp_zero, one_mul, one_add_one_eq_two, div_self (two_ne_zero : (2 : ℝ) ≠ 0)]] at hg_le1
  have hmul := mul_le_mul_of_nonneg_left hg_le1 (Real.exp_pos (t ^ 2 / 2)).le; dsimp only [g] at hmul
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hmul

private theorem binom_sixth_moment_le {m : ℕ} (hm : 1 ≤ m) :
    (1 / (2 : ℝ) ^ m) * ∑ w ∈ Finset.range (m + 1), (Nat.choose m w : ℝ) * (1 - 2 * (w : ℝ) / (m : ℝ)) ^ 6 ≤
      (1440 * Real.exp (1 / 2)) / (m : ℝ) ^ 3 := by
  let S : (Fin m → ZMod 2) → ℝ := fun y => ∑ v : Fin m, chi2 (y v)
  have hm_pos : (0 : ℝ) < m := nat_pos_R hm
  have hsum_y : ∑ w ∈ Finset.range (m + 1), (Nat.choose m w : ℝ) * (1 - 2 * (w : ℝ) / (m : ℝ)) ^ 6 =
      ∑ y : Fin m → ZMod 2, (S y / (m : ℝ)) ^ 6 := by
    rw [← sum_zmod2_choose (fun w => (1 - 2 * (w : ℝ) / (m : ℝ)) ^ 6)]
    exact Finset.sum_congr rfl fun y _ => (congrArg (· ^ 6) (by
      dsimp only [S]; rw [sum_chi2_eq_sub_two_wt y, sub_div, div_self hm_pos.ne', mul_div_assoc])).symm
  let θ : ℝ := 1 / Real.sqrt (m : ℝ)
  have hfac6 : (Nat.factorial 6 : ℝ) = 720 := by rw [show Nat.factorial 6 = 720 from rfl, Nat.cast_ofNat]
  have hexp_pt : ∀ y : Fin m → ZMod 2, (θ * S y) ^ 6 / 720 ≤ Real.exp (θ * S y) + Real.exp (-(θ * S y)) := fun y => by
    have h6 := le_trans (Finset.single_le_sum (f := fun j => (|θ * S y|) ^ j / (Nat.factorial j : ℝ))
      (fun j _ => div_nonneg (pow_nonneg (abs_nonneg _) j) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self 6))) (Real.sum_le_exp_of_nonneg (abs_nonneg (θ * S y)) 7)
    rw [hfac6, show (|θ * S y|) ^ 6 = (θ * S y) ^ 6 from by
      rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, pow_mul, sq_abs]] at h6
    rcases le_total 0 (θ * S y) with hs | hs
    · rw [abs_of_nonneg hs] at h6; exact le_trans h6 (le_add_of_nonneg_right (Real.exp_pos _).le)
    · rw [abs_of_nonpos hs] at h6; exact le_trans h6 (le_add_of_nonneg_left (Real.exp_pos _).le)
  have hexp_avg : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      (1 / (2 : ℝ) ^ m) * ∑ y : Fin m → ZMod 2, Real.exp (σ * θ * S y) ≤ Real.exp (1 / 2) := fun σ hσ => by
    have hprod : ∑ y : Fin m → ZMod 2, Real.exp (σ * θ * S y) = (Real.exp (σ * θ) + Real.exp (-(σ * θ))) ^ m := by
      have hch : ∑ y : Fin m → ZMod 2, Real.exp (σ * θ * S y) =
          ∑ y : Fin m → ZMod 2, ∏ v : Fin m, Real.exp (σ * θ * chi2 (y v)) :=
        Finset.sum_congr rfl fun y _ => by dsimp only [S]; rw [Finset.mul_sum, Real.exp_sum]
      rw [hch, ← Fintype.prod_sum (fun (_ : Fin m) (b : ZMod 2) => Real.exp (σ * θ * chi2 b)),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1; rw [sum_zmod2_eq, chi2_zero, chi2_one, mul_one, mul_neg, mul_one]
    rw [hprod, one_div, ← inv_pow, ← mul_pow]
    have hle1 : (2 : ℝ)⁻¹ * (Real.exp (σ * θ) + Real.exp (-(σ * θ))) ≤ Real.exp ((σ * θ) ^ 2 / 2) := by
      simpa only [div_eq_mul_inv, mul_comm] using half_exp_add_neg_le_exp_sq_half (σ * θ)
    have hpow := pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr zero_lt_two.le)
      (add_pos (Real.exp_pos _) (Real.exp_pos _)).le) hle1 m
    rw [← Real.exp_nat_mul] at hpow
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> simp only [one_pow, neg_sq]
    have hθ2 : θ ^ 2 = 1 / (m : ℝ) := by dsimp only [θ]; rw [div_pow, one_pow, Real.sq_sqrt hm_pos.le]
    exact hpow.trans_eq (by rw [mul_pow, hσ2, one_mul, hθ2, div_div, mul_one_div, ← div_div, div_self hm_pos.ne'])
  have h1 := hexp_avg 1 (Or.inl rfl); have h2 := hexp_avg (-1) (Or.inr rfl); simp only [one_mul, neg_mul] at h1 h2
  have hsum_pt : (1 / (2 : ℝ) ^ m) * ∑ y : Fin m → ZMod 2, (θ * S y) ^ 6 / 720 ≤ 2 * Real.exp (1 / 2) := by
    have hle := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hexp_pt y; rw [Finset.sum_add_distrib] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (one_div_nonneg.mpr (pow_nonneg zero_lt_two.le m))
    rw [mul_add] at hmul; exact le_trans hmul ((add_le_add h1 h2).trans_eq (two_mul _).symm)
  have hpow6 : (1 / (2 : ℝ) ^ m) * ∑ y : Fin m → ZMod 2, (S y / (m : ℝ)) ^ 6 =
      (720 / (m : ℝ) ^ 3) * ((1 / (2 : ℝ) ^ m) * ∑ y : Fin m → ZMod 2, (θ * S y) ^ 6 / 720) := by
    have h720_ne : (720 : ℝ) ≠ 0 := by norm_cast
    have hterm : ∀ y : Fin m → ZMod 2, (S y / (m : ℝ)) ^ 6 = (720 / (m : ℝ) ^ 3) * ((θ * S y) ^ 6 / 720) := fun y => by
      have hθ6 : θ ^ 6 = 1 / (m : ℝ) ^ 3 := by
        dsimp only [θ]; rw [div_pow, one_pow, show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Real.sq_sqrt hm_pos.le]
      rw [mul_pow, hθ6, div_pow, div_mul_div_comm, mul_comm ((m : ℝ) ^ 3) 720,
        mul_div_mul_left _ _ h720_ne, one_div_mul_eq_div, div_div, ← pow_add, show (3 : ℕ) + 3 = 6 from rfl]
    simp_rw [hterm, ← Finset.mul_sum]; rw [mul_left_comm]
  rw [hsum_y, hpow6]
  exact (mul_le_mul_of_nonneg_left hsum_pt (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hm_pos.le 3))).trans_eq
    (by rw [div_mul_eq_mul_div, ← mul_assoc, show ((720 : ℕ) : ℝ) * 2 = 1440 by norm_cast])

private theorem one_sub_mul_neg_log_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    -(1 - p) * Real.log (1 - p) ≤ p - p ^ 2 / 2 := by
  let h : ℝ → ℝ := fun x => x - x ^ 2 / 2 + (1 - x) * Real.log (1 - x)
  have hh_der : ∀ x : ℝ, x < 1 → HasDerivAt h (-x - Real.log (1 - x)) x := fun x hx1 => by
    have h1 := hasDerivAt_congr_deriv ((hasDerivAt_id' x).fun_sub ((hasDerivAt_pow 2 x).div_const 2)) (by
      rw [Nat.cast_two, pow_one, mul_div_cancel_left₀ x two_ne_zero])
    have hlin := (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x); have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx1).ne'
    have h2 := hasDerivAt_congr_deriv (hlin.fun_mul ((Real.hasDerivAt_log h1x).comp x hlin)) (by
      rw [zero_sub, mul_neg_one, neg_one_mul, mul_neg, mul_inv_cancel₀ h1x, ← sub_eq_add_neg])
    refine hasDerivAt_congr_deriv (h1.fun_add h2) ?_
    have halg (u v : ℝ) : 1 - u + (-v - 1) = -u - v := by
      rw [sub_eq_add_neg 1 u, sub_eq_add_neg (-v) 1, add_comm (-v) (-1), add_comm 1 (-u),
        add_assoc (-u) 1, ← add_assoc 1 (-1), add_neg_cancel, zero_add, ← sub_eq_add_neg]
    exact halg x (Real.log (1 - x))
  have hh_mono : MonotoneOn h (Set.Ico 0 1) := mono_deriv (convex_Ico 0 1) (fun x hx => hh_der x hx.2) fun x hx => by
    rw [interior_Ico] at hx; rw [sub_nonneg]; have hlog := Real.log_le_sub_one_of_pos (sub_pos.mpr hx.2)
    rwa [show 1 - x - 1 = -x by rw [sub_eq_add_neg, sub_eq_add_neg, add_comm 1 (-x), add_assoc,
      add_neg_cancel, add_zero]] at hlog
  have hge0 := hh_mono ⟨le_rfl, zero_lt_one⟩ ⟨hp0, hp1⟩ hp0
  simp only [h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
    Real.log_one, mul_zero, add_zero] at hge0
  have h1 := sub_le_sub_right hge0 ((1 - p) * Real.log (1 - p))
  rw [zero_sub, add_sub_cancel_right] at h1; rwa [neg_mul]

private theorem kl_half_lb5 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    u ^ 2 / 2 + u ^ 4 / 12 + u ^ 6 / 30 + u ^ 8 / 56 + u ^ 10 / 90 ≤ Real.log 2 - binaryEntropy ((1 - u) / 2) := by
  let f : ℝ → ℝ := fun t => (Real.log 2 - ((1 + t) / 2 * (-Real.log ((1 + t) / 2)) +
      (1 - t) / 2 * (-Real.log ((1 - t) / 2)))) - (t ^ 2 / 2 + t ^ 4 / 12 + t ^ 6 / 30 + t ^ 8 / 56 + t ^ 10 / 90)
  let f' : ℝ → ℝ := fun t =>
    (Real.log (1 + t) - Real.log (1 - t)) / 2 - (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9)
  have h1m_half : ∀ t : ℝ, 1 - (1 - t) / 2 = (1 + t) / 2 := fun t => by
    nth_rw 1 [← div_self (two_ne_zero : (2 : ℝ) ≠ 0)]
    rw [← sub_div, ← one_add_one_eq_two, sub_sub_eq_add_sub, add_comm (1 + 1) t,
      ← add_assoc, add_sub_cancel_right, add_comm]
  have hf_eq : ∀ t : ℝ, t ∈ Set.Ico 0 1 → Real.log 2 - binaryEntropy ((1 - t) / 2) -
      (t ^ 2 / 2 + t ^ 4 / 12 + t ^ 6 / 30 + t ^ 8 / 56 + t ^ 10 / 90) = f t := fun t _ => by
    unfold binaryEntropy; dsimp only [f]
    rw [h1m_half t, add_comm ((1 - t) / 2 * Real.log ((1 - t) / 2))]; simp only [mul_neg, ← neg_add, sub_neg_eq_add]
  have hf_der : ∀ t : ℝ, t ∈ Set.Ioo (-1 : ℝ) 1 → HasDerivAt f (f' t) t := fun t ht => by
    have h1p : 0 < 1 + t := neg_lt_iff_pos_add'.mp ht.1; have h1m : 0 < 1 - t := sub_pos.mpr ht.2
    have h1t : 0 < (1 + t) / 2 := half_pos h1p; have h2t : 0 < (1 - t) / 2 := half_pos h1m
    have ha1 := hasDerivAt_congr_deriv (((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)).div_const 2)
      (by rw [zero_add])
    have ha2 := hasDerivAt_congr_deriv (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).div_const 2)
      (by rw [zero_sub])
    have hlog1 := hasDerivAt_congr_deriv (ha1.fun_mul (ha1.log h1t.ne'))
      (by rw [mul_div_cancel₀ _ h1t.ne', one_div_mul_eq_div])
    have hlog2 := hasDerivAt_congr_deriv (ha2.fun_mul (ha2.log h2t.ne')) (by
      rw [mul_div_cancel₀ _ h2t.ne', neg_div, neg_mul, one_div_mul_eq_div, ← sub_eq_add_neg, ← neg_div])
    have hpowd : ∀ (n m : ℕ) (c : ℝ), m = n - 1 → ((n : ℝ) ≠ 0) → c ≠ 0 →
        HasDerivAt (fun s : ℝ => s ^ n / ((n : ℝ) * c)) (t ^ m / c) t := fun n m c hm hn _ =>
      hasDerivAt_congr_deriv ((hasDerivAt_pow n t).div_const ((n : ℝ) * c))
        (by rw [hm, ← div_div, mul_div_cancel_left₀ _ hn])
    have hd2' := hasDerivAt_congr_deriv ((hasDerivAt_pow 2 t).div_const 2)
      (by rw [Nat.cast_two, pow_one, mul_div_cancel_left₀ t two_ne_zero])
    have hd4 := hpowd 4 3 3 rfl (by norm_cast) (by norm_cast); rw [show ((4 : ℕ) : ℝ) * 3 = 12 by norm_cast] at hd4
    have hd6 := hpowd 6 5 5 rfl (by norm_cast) (by norm_cast); rw [show ((6 : ℕ) : ℝ) * 5 = 30 by norm_cast] at hd6
    have hd8 := hpowd 8 7 7 rfl (by norm_cast) (by norm_cast); rw [show ((8 : ℕ) : ℝ) * 7 = 56 by norm_cast] at hd8
    have hd10 := hpowd 10 9 9 rfl (by norm_cast) (by norm_cast); rw [show ((10 : ℕ) : ℝ) * 9 = 90 by norm_cast] at hd10
    have hpart1 := hasDerivAt_congr_deriv (((hasDerivAt_const t (Real.log 2)).fun_add hlog1).fun_add hlog2) (by
      rw [zero_add, sub_eq_add_neg, add_add_add_comm, add_neg_cancel, add_zero, neg_div, ← sub_eq_add_neg, ← sub_div])
    have hf_alt : (fun s => Real.log 2 + (1 + s) / 2 * Real.log ((1 + s) / 2) + (1 - s) / 2 * Real.log ((1 - s) / 2) -
        (s ^ 2 / 2 + s ^ 4 / 12 + s ^ 6 / 30 + s ^ 8 / 56 + s ^ 10 / 90)) = f := by
      ext s; dsimp only [f]; rw [mul_neg, mul_neg, ← neg_add, sub_neg_eq_add, add_assoc]
    have htot := hpart1.fun_sub ((((hd2'.fun_add hd4).fun_add hd6).fun_add hd8).fun_add hd10); rw [hf_alt] at htot
    refine hasDerivAt_congr_deriv htot ?_; dsimp only [f']
    rw [Real.log_div h1p.ne' two_ne_zero, Real.log_div h1m.ne' two_ne_zero, sub_sub_sub_cancel_right]
  have hf'_der : ∀ t : ℝ, t ∈ Set.Ico 0 1 → HasDerivAt f' (1 / (1 - t ^ 2) - (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8)) t :=
    fun t ht => by
      have h1p : (1 + t) ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one ht.1).ne'
      have h1m : (1 - t) ≠ 0 := (sub_pos.mpr ht.2).ne'
      have hlog1 := hasDerivAt_congr_deriv (((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)).log h1p)
        (by rw [zero_add, one_div])
      have hlog2 := hasDerivAt_congr_deriv (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).log h1m)
        (by rw [zero_sub, neg_div, one_div])
      have hpowo : ∀ (n m : ℕ), m = n - 1 → ((n : ℝ) ≠ 0) → HasDerivAt (fun s : ℝ => s ^ n / (n : ℝ)) (t ^ m) t :=
        fun n m hm hn => hasDerivAt_congr_deriv ((hasDerivAt_pow n t).div_const (n : ℝ))
          (by rw [hm, mul_div_cancel_left₀ _ hn])
      have hd3 := hpowo 3 2 rfl (by norm_cast); have hd5 := hpowo 5 4 rfl (by norm_cast)
      have hd7 := hpowo 7 6 rfl (by norm_cast); have hd9 := hpowo 9 8 rfl (by norm_cast)
      rw [Nat.cast_ofNat] at hd3 hd5 hd7 hd9
      refine hasDerivAt_congr_deriv (((hlog1.fun_sub hlog2).div_const 2).fun_sub
        (((((hasDerivAt_id' t).fun_add hd3).fun_add hd5).fun_add hd7).fun_add hd9)) ?_
      congr 1; rw [sub_neg_eq_add, ← one_div, ← one_div, div_add_div _ _ h1p h1m, one_mul, mul_one,
        add_comm (1 - t) (1 + t), add_assoc 1 t (1 - t), add_sub_cancel, one_add_one_eq_two,
        ← sq_sub_sq, one_pow, div_div, mul_comm (1 - t ^ 2) 2]
      nth_rw 1 [← mul_one (2 : ℝ)]; exact mul_div_mul_left 1 (1 - t ^ 2) two_ne_zero
  have hf'_mono : MonotoneOn f' (Set.Ico 0 1) := mono_deriv (convex_Ico 0 1) hf'_der fun t ht => by
    rw [interior_Ico] at ht
    have ht2_lt1 : t ^ 2 < 1 :=
      (sq_lt_one_iff_abs_lt_one t).mpr (abs_lt.mpr ⟨lt_trans (neg_lt_zero.mpr zero_lt_one) ht.1, ht.2⟩)
    rw [sub_nonneg, le_div_iff₀ (sub_pos.mpr ht2_lt1)]
    have h10 : (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8) * (1 - t ^ 2) = 1 - t ^ 10 := by
      rw [mul_sub, mul_one, add_mul, add_mul, add_mul, add_mul, one_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
        add_assoc (1 : ℝ), add_assoc (1 : ℝ), add_assoc (1 : ℝ), sub_add_eq_sub_sub, add_sub_cancel_right]
    rw [h10]; exact sub_le_self 1 (pow_nonneg ht.1.le 10)
  have hf_mono : MonotoneOn f (Set.Ico 0 1) := mono_deriv (convex_Ico 0 1)
    (fun t ht => hf_der t ⟨lt_of_lt_of_le (neg_lt_zero.mpr zero_lt_one) ht.1, ht.2⟩) fun t ht => by
      rw [interior_Ico] at ht; have h0 := hf'_mono ⟨le_rfl, zero_lt_one⟩ ⟨ht.1.le, ht.2⟩ ht.1.le
      rwa [show f' 0 = 0 by simp only [f', add_zero, sub_zero, Real.log_one, sub_self, zero_div, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]] at h0
  have hge0 := hf_mono ⟨le_rfl, zero_lt_one⟩ ⟨hu0, hu1⟩ hu0; have hf0 : f 0 = 0 := by
    dsimp only [f]; simp only [add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      show Real.log ((1 : ℝ) / 2) = -Real.log 2 by rw [one_div, Real.log_inv], neg_neg, ← two_mul, mul_zero,
      ← mul_assoc, mul_one_div, div_self (two_ne_zero : (2 : ℝ) ≠ 0), one_mul, sub_self]
  rw [hf0, ← hf_eq u ⟨hu0, hu1⟩] at hge0; exact sub_nonneg.mp hge0
private theorem expNeg_hi_nat (x_n x_d hi_n hi_d : ℕ) (hxd : 0 < x_d) (hhd : 0 < hi_d)
    (hx8 : Nat.ble x_n (8 * x_d) = true)
    (hc : Nat.ble ((expNegHiPair x_n x_d 8 5).1 * hi_d) (hi_n * (expNegHiPair x_n x_d 8 5).2) = true) :
    Real.exp (-((x_n : ℝ) / (x_d : ℝ))) ≤ (hi_n : ℝ) / (hi_d : ℝ) := by
  have hx8q : (x_n : ℚ) / (x_d : ℚ) ≤ ((8 : ℕ) : ℚ) := (nat_div_le_Q x_n x_d 8 1 hxd Nat.zero_lt_one
    (by rwa [Nat.mul_one])).trans_eq (by rw [Nat.cast_one, div_one])
  have h8 : 0 < 8 := nat_pos_of_ble rfl
  have hb := (expNeg_bounds (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h8
    (by simpa only [Nat.cast_ofNat] using hx8q) (nat_pos_of_ble (n := 6) rfl)).2
  rw [expNegHiQ_eq_pair x_n x_d 8 5 hxd h8] at hb; push_cast at hb
  exact hb.trans (nat_div_le_R _ _ hi_n hi_d (expNegHiPair_den_pos x_n x_d 8 5 hxd h8) hhd hc)

private theorem expNeg_lo_nat (x_n x_d lo_n lo_d : ℕ) (hxd : 0 < x_d) (hld : 0 < lo_d)
    (hx8 : Nat.ble x_n (8 * x_d) = true)
    (hc : Nat.ble (lo_n * (expNegLoPair x_n x_d 8 5).2) ((expNegLoPair x_n x_d 8 5).1 * lo_d) = true) :
    (lo_n : ℝ) / (lo_d : ℝ) ≤ Real.exp (-((x_n : ℝ) / (x_d : ℝ))) := by
  have hx8q : (x_n : ℚ) / (x_d : ℚ) ≤ ((8 : ℕ) : ℚ) := (nat_div_le_Q x_n x_d 8 1 hxd Nat.zero_lt_one
    (by rwa [Nat.mul_one])).trans_eq (by rw [Nat.cast_one, div_one])
  have h8 : 0 < 8 := nat_pos_of_ble rfl
  have hb := (expNeg_bounds (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h8
    (by simpa only [Nat.cast_ofNat] using hx8q) (nat_pos_of_ble (n := 6) rfl)).1
  rw [expNegLoQ_eq_pair x_n x_d 8 5 hxd h8] at hb; push_cast at hb
  exact (nat_div_le_R lo_n lo_d _ _ hld (expNegLoPair_den_pos x_n x_d 8 5 hxd h8) hc).trans hb

private theorem expUnit_hi_nat (y_n y_d hi_n hi_d : ℕ) (hyd : 0 < y_d) (hhd : 0 < hi_d)
    (hy1 : Nat.ble y_n y_d = true)
    (hc : Nat.ble ((expUnitHiPair y_n y_d 5).1 * hi_d) (hi_n * (expUnitHiPair y_n y_d 5).2) = true) :
    Real.exp ((y_n : ℝ) / (y_d : ℝ)) ≤ (hi_n : ℝ) / (hi_d : ℝ) := by
  have hy1q : (y_n : ℚ) / (y_d : ℚ) ≤ 1 := (nat_div_le_Q y_n y_d 1 1 hyd Nat.zero_lt_one
    (by rwa [Nat.mul_one, Nat.one_mul])).trans_eq (by rw [Nat.cast_one, div_one])
  have hb := (expUnit_bounds (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hy1q (nat_pos_of_ble (n := 6) rfl)).2
  rw [expUnitHiQ_eq_pair y_n y_d 5 hyd] at hb; push_cast at hb
  exact hb.trans (nat_div_le_R _ _ hi_n hi_d (expUnitHiPair_den_pos y_n y_d 5 hyd) hhd hc)

private def expTailPair (cn cd : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 => let p := expTailPair cn cd n; let td := cd ^ n * Nat.factorial n; (p.1 * td + cn ^ n * p.2, p.2 * td)

private theorem expTailPair_den_pos (cn cd : ℕ) (hcd : 0 < cd) : ∀ n, 0 < (expTailPair cn cd n).2
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (expTailPair_den_pos cn cd hcd n) (Nat.mul_pos (pow_pos hcd n) (Nat.factorial_pos n))

private theorem sum_range_div_eq_expTailPair (cn cd : ℕ) (hcd : 0 < cd) (N : ℕ) :
    ∑ j ∈ Finset.range N, ((cn : ℝ) / (cd : ℝ)) ^ j / (Nat.factorial j : ℝ) =
      ((expTailPair cn cd N).1 : ℝ) / ((expTailPair cn cd N).2 : ℝ) := by
  induction N with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, expTailPair, Nat.cast_zero, zero_div]
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]; dsimp only [expTailPair]; have hp2 := nat_ne0_R (expTailPair_den_pos cn cd hcd N)
      have htd0 := nat_ne0_R (Nat.mul_pos (pow_pos hcd N) (Nat.factorial_pos N))
      simp only [div_pow, div_div, ← Nat.cast_pow, ← Nat.cast_mul]; rw [div_add_div _ _ hp2 htd0]
      push_cast; rw [mul_comm ((expTailPair cn cd N).2 : ℝ) ((cn : ℝ) ^ N)]

private def dp08_k5_seg_bool (xn xd qn qd : ℕ) : Bool :=
  let eq := expNegHiPair qn qd 8 5; let e10x := expNegHiPair (10 * xn) xd 8 5
  Nat.blt 0 qn && Nat.ble qn (8 * qd) && Nat.ble (10 * xn) (8 * xd) && Nat.ble e10x.1 e10x.2 &&
  Nat.ble ((eq.1 * (xd * qd * 500) + (xn * qn * 500 + xd * qd) * eq.2) * (14900 * 10000 * e10x.2))
    ((207 * 10000 * e10x.2 + 4898 * 14900 * (e10x.2 - e10x.1)) * (eq.2 * xd * qd * 500))

private theorem dp08_k5_seg_of_bool (xn xd qn qd : ℕ) (hxd : 0 < xd) (hqd : 0 < qd)
    (hb : dp08_k5_seg_bool xn xd qn qd = true) :
    Real.exp (-((qn : ℝ) / (qd : ℝ))) + ((xn : ℝ) / (xd : ℝ)) * ((qn : ℝ) / (qd : ℝ)) -
      3 * (1 / 149 : ℝ) * (69 / 100 : ℝ) -
      ((9796 / 10000 : ℝ) / 2) * (1 - Real.exp (-10 * ((xn : ℝ) / (xd : ℝ)))) ≤ -(1 / 500 : ℝ) := by
  unfold dp08_k5_seg_bool at hb; simp only [Bool.and_eq_true] at hb; rcases hb with ⟨⟨⟨⟨_, c2⟩, c3⟩, c4⟩, c5⟩
  set eq := expNegHiPair qn qd 8 5; set e10x := expNegHiPair (10 * xn) xd 8 5
  have heq_d := expNegHiPair_den_pos qn qd 8 5 hqd (nat_pos_of_ble rfl)
  have he10_d := expNegHiPair_den_pos (10 * xn) xd 8 5 hxd (nat_pos_of_ble rfl)
  have hq_exp := expNeg_hi_nat qn qd eq.1 eq.2 hqd heq_d c2 (Nat.ble_eq.mpr le_rfl)
  have he10_exp : Real.exp (-10 * ((xn : ℝ) / (xd : ℝ))) ≤ (e10x.1 : ℝ) / (e10x.2 : ℝ) :=
    (show -(((10 * xn : ℕ) : ℝ) / (xd : ℝ)) = -10 * ((xn : ℝ) / (xd : ℝ)) by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, neg_mul]) ▸
      expNeg_hi_nat (10 * xn) xd e10x.1 e10x.2 hxd he10_d c3 (Nat.ble_eq.mpr le_rfl)
  have hrat := nat_div_le_R
    (eq.1 * (xd * qd * 500) + (xn * qn * 500 + xd * qd) * eq.2) (eq.2 * xd * qd * 500)
    (207 * 10000 * e10x.2 + 4898 * 14900 * (e10x.2 - e10x.1)) (14900 * 10000 * e10x.2)
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos heq_d hxd) hqd) (nat_pos_of_ble rfl))
    (Nat.mul_pos (Nat.mul_pos (nat_pos_of_ble rfl) (nat_pos_of_ble rfl)) he10_d) c5
  have hlhs_eq : (eq.1 : ℝ) / (eq.2 : ℝ) + ((xn : ℝ) / (xd : ℝ)) * ((qn : ℝ) / (qd : ℝ)) + (1 / 500 : ℝ) =
      ((eq.1 * (xd * qd * 500) + (xn * qn * 500 + xd * qd) * eq.2 : ℕ) : ℝ) /
        ((eq.2 * xd * qd * 500 : ℕ) : ℝ) := by
    rw [add_assoc, div_mul_div_comm, div_add_div _ _ (mul_ne_zero (nat_ne0_R hxd) (nat_ne0_R hqd))
      (ofNat_ne0_R 500), mul_one,
      div_add_div _ _ (nat_ne0_R heq_d) (mul_ne_zero (mul_ne_zero (nat_ne0_R hxd) (nat_ne0_R hqd)) (ofNat_ne0_R 500))]
    push_cast; simp only [mul_assoc]; rw [mul_comm (eq.2 : ℝ)]
  have hrhs_eq : 3 * (1 / 149 : ℝ) * (69 / 100 : ℝ) + ((9796 / 10000 : ℝ) / 2) * (1 - (e10x.1 : ℝ) / (e10x.2 : ℝ)) =
      ((207 * 10000 * e10x.2 + 4898 * 14900 * (e10x.2 - e10x.1) : ℕ) : ℝ) / ((14900 * 10000 * e10x.2 : ℕ) : ℝ) := by
    rw [one_sub_div (nat_ne0_R he10_d), mul_one_div, div_mul_div_comm, show (3 : ℝ) * 69 = 207 by norm_cast,
      show (149 : ℝ) * 100 = 14900 by norm_cast, div_div, show (10000 : ℝ) * 2 = ((2 * 10000 : ℕ) : ℝ) by norm_cast,
      show (9796 : ℝ) = ((2 * 4898 : ℕ) : ℝ) by norm_cast, Nat.cast_mul, Nat.cast_mul]
    simp only [Nat.cast_ofNat]; rw [mul_div_mul_left _ _ two_ne_zero, div_mul_div_comm,
      div_add_div _ _ (ofNat_ne0_R 14900) (mul_ne_zero (ofNat_ne0_R 10000) (nat_ne0_R he10_d))]
    push_cast [Nat.cast_sub (nat_le_of_ble c4)]
    rw [← mul_assoc (207 : ℝ), show (207 : ℝ) * 10000 = 2070000 by norm_cast, mul_left_comm (14900 : ℝ) 4898,
      ← mul_assoc (4898 : ℝ), show (4898 : ℝ) * 14900 = 72980200 by norm_cast,
      ← mul_assoc (14900 : ℝ) 10000, show (14900 : ℝ) * 10000 = 149000000 by norm_cast]
  have hfin := ((add_le_add (add_le_add hq_exp le_rfl) le_rfl).trans (hlhs_eq ▸ hrhs_eq ▸ hrat)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_left he10_exp 1)
      (div_nonneg (div_nonneg (Nat.cast_nonneg _) (ofNat_pos_R 10000).le) zero_lt_two.le)))
  rwa [sub_sub, sub_le_iff_le_add, neg_add_eq_sub, le_sub_iff_add_le]

private theorem dp08_e5_bounds : (1 / 149 : ℝ) ≤ Real.exp (-5) ∧ Real.exp (-5) ≤ (68 / 10000 : ℝ) := by
  have h1 := expNeg_lo_nat 5 1 1 149 Nat.zero_lt_one (nat_pos_of_ble rfl) rfl rfl
  have h2 := expNeg_hi_nat 5 1 68 10000 Nat.zero_lt_one (nat_pos_of_ble rfl) rfl rfl
  push_cast at h1 h2; rw [div_one] at h1 h2; exact ⟨h1, h2⟩

private theorem dp08_e6_bounds : (247 / 100000 : ℝ) ≤ Real.exp (-6) ∧ Real.exp (-6) ≤ (250 / 100000 : ℝ) := by
  have h1 := expNeg_lo_nat 6 1 247 100000 Nat.zero_lt_one (nat_pos_of_ble rfl) rfl rfl
  have h2 := expNeg_hi_nat 6 1 250 100000 Nat.zero_lt_one (nat_pos_of_ble rfl) rfl rfl
  push_cast at h1 h2; rw [div_one] at h1 h2; exact ⟨h1, h2⟩

private theorem dp08_k6_aux_exps :
    Real.exp (-(111 / 20 : ℝ)) ≤ (39 / 10000 : ℝ) ∧ Real.exp (-12 * (1 / 100 : ℝ)) ≤ (887 / 1000 : ℝ) ∧
    Real.exp (-(41 / 10 : ℝ)) ≤ (166 / 10000 : ℝ) ∧ Real.exp (-12 * (1 / 40 : ℝ)) ≤ (741 / 1000 : ℝ) ∧
    Real.exp (-(33 / 10 : ℝ)) ≤ (370 / 10000 : ℝ) := by
  have h1 := expNeg_hi_nat 111 20 39 10000 (nat_pos_of_ble rfl) (nat_pos_of_ble rfl) rfl rfl
  have h2 := expNeg_hi_nat 12 100 887 1000 (nat_pos_of_ble rfl) (nat_pos_of_ble rfl) rfl rfl
  have h3 := expNeg_hi_nat 41 10 166 10000 (nat_pos_of_ble rfl) (nat_pos_of_ble rfl) rfl rfl
  have h4 := expNeg_hi_nat 3 10 741 1000 (nat_pos_of_ble rfl) (nat_pos_of_ble rfl) rfl rfl
  have h5 := expNeg_hi_nat 33 10 370 10000 (nat_pos_of_ble rfl) (nat_pos_of_ble rfl) rfl rfl
  push_cast at h1 h2 h3 h4 h5; have he4 : (-12 : ℝ) * (1 / 40) = -(3 / 10) := by
    rw [neg_mul, mul_one_div]; congr 1; exact qeq 12 40 3 10
  exact ⟨h1, (by rw [neg_mul, mul_one_div] : (-12 : ℝ) * (1 / 100) = -(12 / 100)).symm ▸ h2, h3, he4.symm ▸ h4, h5⟩

private theorem dp08_e3_lt_20 : Real.exp (-3 : ℝ) < (1 / 20 : ℝ) := by
  have h1 := expNeg_hi_nat 3 1 499 10000 Nat.zero_lt_one (nat_pos_of_ble rfl) rfl rfl
  push_cast at h1; rw [div_one] at h1; exact h1.trans_lt (qlt 499 10000 1 20)

private theorem dp08_sub_binom_quad {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (N : ℕ) :
    (1 - y) ^ N - 1 + (N : ℝ) * y ≤ ((N : ℝ) ^ 2 / 2) * y ^ 2 := by
  induction N with
  | zero => simp only [pow_zero, zero_pow two_ne_zero, sub_self, Nat.cast_zero, zero_mul, add_zero, zero_div, le_rfl]
  | succ N ih =>
      have hbg : 0 ≤ (1 - y) ^ N - 1 + (N : ℝ) * y := by
        have hpow := one_add_mul_le_pow (neg_le_neg (hy1.trans one_le_two)) N; rw [← sub_eq_add_neg, mul_neg] at hpow
        exact (sub_nonneg.mpr (sub_le_iff_le_add.mp hpow)).trans_eq (sub_add_eq_add_sub _ _ _).symm
      have hid : (1 - y) ^ (N + 1) - 1 + ((N + 1 : ℕ) : ℝ) * y =
          (1 - y) * ((1 - y) ^ N - 1 + (N : ℝ) * y) + (N : ℝ) * y ^ 2 := by
        rw [pow_succ', mul_add ((1 : ℝ) - y), mul_sub ((1 : ℝ) - y), mul_one, Nat.cast_add, Nat.cast_one,
          add_mul, one_mul, mul_left_comm ((1 : ℝ) - y) (N : ℝ) y, sub_mul (1 : ℝ) y y, one_mul,
          mul_sub (N : ℝ) y (y * y), ← sq]
        simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
        rw [neg_add_cancel, add_zero, add_comm ((N : ℝ) * y) y]
      have hquad : (N : ℝ) ^ 2 / 2 + (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 2 / 2 := by
        refine (le_div_iff₀ zero_lt_two).mpr ?_
        rw [add_mul, div_mul_cancel₀ _ two_ne_zero, Nat.cast_add, Nat.cast_one, add_sq, one_pow, mul_one,
          mul_comm (N : ℝ) 2]
        exact le_add_of_nonneg_right zero_le_one
      have hq2 := mul_le_mul_of_nonneg_right hquad (sq_nonneg y); rw [add_mul] at hq2
      rw [hid]; exact (add_le_add ((mul_le_of_le_one_left hbg (sub_le_self 1 hy0)).trans ih) le_rfl).trans hq2

private theorem dp08_k3_to_k6_exp_lo : (49 / 1000 : ℝ) ≤ Real.exp (-3 : ℝ) ∧ (18 / 1000 : ℝ) ≤ Real.exp (-4 : ℝ) ∧
    (67 / 10000 : ℝ) ≤ Real.exp (-5 : ℝ) ∧ (247 / 100000 : ℝ) ≤ Real.exp (-6 : ℝ) := by
  have h3 := expNeg_lo_nat 3 1 49 1000 Nat.zero_lt_one (nat_pos_of_ble rfl) rfl rfl
  have h4 := expNeg_lo_nat 4 1 18 1000 Nat.zero_lt_one (nat_pos_of_ble rfl) rfl rfl
  have h5 := expNeg_lo_nat 5 1 67 10000 Nat.zero_lt_one (nat_pos_of_ble rfl) rfl rfl
  push_cast at h3 h4 h5; rw [div_one] at h3 h4 h5; exact ⟨h3, h4, h5, dp08_e6_bounds.1⟩

private theorem dp08_sinh_ineq {t : ℝ} (ht : 0 ≤ t) : t * Real.exp (-t / 2) ≤ 1 - Real.exp (-t) := by
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    (fun s _ => (((hasDerivAt_id' s).div_const 2).exp.fun_sub ((hasDerivAt_neg s).div_const 2).exp).fun_sub
      (hasDerivAt_id' s) |>.continuousAt.continuousWithinAt)
    (fun s _ => (((hasDerivAt_id' s).div_const 2).exp.fun_sub ((hasDerivAt_neg s).div_const 2).exp).fun_sub
      (hasDerivAt_id' s) |>.differentiableAt.differentiableWithinAt)
    (fun s _ => by
      have h1 := hasDerivAt_congr_deriv ((hasDerivAt_id' s).div_const 2).exp (by rw [mul_one_div])
      have h2 := hasDerivAt_congr_deriv ((hasDerivAt_neg s).div_const 2).exp (by rw [← mul_div_assoc, mul_neg_one])
      rw [((h1.fun_sub h2).fun_sub (hasDerivAt_id' s)).deriv, sub_nonneg]
      have hge := add_le_add (Real.add_one_le_exp (s / 2)) (Real.add_one_le_exp (-s / 2))
      rw [add_add_add_comm, ← add_div, add_neg_cancel, zero_div, zero_add, one_add_one_eq_two] at hge
      rwa [div_sub_div_same, sub_neg_eq_add, le_div_iff₀ zero_lt_two, one_mul])
  have hge0 := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [zero_div, Real.exp_zero, neg_zero, sub_self] at hge0
  have hmul := mul_le_mul_of_nonneg_right hge0 (Real.exp_pos (-t / 2)).le; rw [zero_mul] at hmul
  rw [show (Real.exp (t / 2) - Real.exp (-t / 2) - t) * Real.exp (-t / 2) = 1 - Real.exp (-t) - t * Real.exp (-t / 2) by
    rw [sub_mul, sub_mul, ← Real.exp_add, ← Real.exp_add, ← add_div t (-t) 2, add_neg_cancel, zero_div, Real.exp_zero,
      ← add_div (-t) (-t) 2, ← neg_add t t, ← two_mul t, neg_div, mul_div_cancel_left₀ _ two_ne_zero],
    sub_nonneg] at hmul
  exact hmul

private theorem add_pow_ge_quad {s c : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c) (j : ℕ) :
    c ^ j + (j : ℝ) * c ^ (j - 1) * s + ((j * (j - 1) : ℕ) : ℝ) / 2 * c ^ (j - 2) * s ^ 2 ≤ (s + c) ^ j := by
  induction j with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_div, zero_mul, add_zero, le_rfl]
  | succ j ih =>
      have hmul := mul_le_mul_of_nonneg_left ih (add_nonneg hs hc); rw [← pow_succ'] at hmul; refine le_trans ?_ hmul
      rw [mul_add (s + c), mul_add (s + c), add_mul s c, add_mul s c, add_mul s c]
      have hterm1 : c ^ j * s + c * ((j : ℝ) * c ^ (j - 1) * s) = ((j + 1 : ℕ) : ℝ) * c ^ j * s := by
        rcases j with _ | j
        · simp only [pow_zero, Nat.cast_zero, zero_mul, mul_zero, add_zero, zero_add, Nat.cast_one, one_mul]
        · rw [Nat.add_sub_cancel, mul_assoc ((j + 1 : ℕ) : ℝ) (c ^ j) s, mul_left_comm c ((j + 1 : ℕ) : ℝ) (c ^ j * s),
            ← mul_assoc c (c ^ j) s, ← pow_succ' c j, ← mul_assoc ((j + 1 : ℕ) : ℝ) (c ^ (j + 1)) s]
          nth_rw 1 [← one_mul (c ^ (j + 1) * s)]
          rw [mul_assoc ((j + 1 : ℕ) : ℝ) (c ^ (j + 1)) s, mul_assoc ((j + 1 + 1 : ℕ) : ℝ) (c ^ (j + 1)) s,
            ← add_mul, add_comm 1, ← Nat.cast_succ]
      have hterm2 : (j : ℝ) * c ^ (j - 1) * s * s + c * (((j * (j - 1) : ℕ) : ℝ) / 2 * c ^ (j - 2) * s ^ 2) =
          (((j + 1) * j : ℕ) : ℝ) / 2 * c ^ (j - 1) * s ^ 2 := by
        rcases j with _ | _ | j
        · simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, zero_div]
        · simp only [Nat.zero_add, Nat.cast_one, Nat.sub_self, pow_zero, Nat.cast_zero, zero_div, zero_mul,
            mul_zero, add_zero, one_mul]
          rw [mul_assoc, ← sq, show ((1 + 1) * 1 : ℕ) = 2 from rfl, Nat.cast_two, div_self two_ne_zero,
            one_mul, one_mul]
        · rw [Nat.add_sub_cancel, Nat.add_assoc j 1 1, show 1 + 1 = 2 from rfl, Nat.add_sub_cancel,
            mul_assoc (((j + 2 : ℕ) : ℝ) * c ^ (j + 1)) s s, ← sq, mul_assoc ((j + 2 : ℕ) : ℝ) (c ^ (j + 1)) (s ^ 2),
            mul_assoc ((((j + 2) * (j + 1) : ℕ) : ℝ) / 2) (c ^ j) (s ^ 2),
            mul_left_comm c ((((j + 2) * (j + 1) : ℕ) : ℝ) / 2) (c ^ j * s ^ 2),
            ← mul_assoc c (c ^ j) (s ^ 2), ← pow_succ' c j,
            mul_assoc ((((j + 2 + 1) * (j + 2) : ℕ) : ℝ) / 2) (c ^ (j + 1)) (s ^ 2), ← add_mul]
          congr 1; nth_rw 1 [← mul_div_cancel_right₀ ((j + 2 : ℕ) : ℝ) two_ne_zero]; rw [← add_div]; congr 1; norm_cast
          rw [← Nat.mul_add, Nat.add_comm 2 (j + 1), Nat.add_right_comm j 1 2, Nat.mul_comm]
      have hre : c ^ (j + 1) + ((j + 1 : ℕ) : ℝ) * c ^ j * s + (((j + 1) * j : ℕ) : ℝ) / 2 * c ^ (j - 1) * s ^ 2 +
            s * (((j * (j - 1) : ℕ) : ℝ) / 2 * c ^ (j - 2) * s ^ 2) =
          s * c ^ j + c * c ^ j + (s * ((j : ℝ) * c ^ (j - 1) * s) + c * ((j : ℝ) * c ^ (j - 1) * s)) +
            (s * (((j * (j - 1) : ℕ) : ℝ) / 2 * c ^ (j - 2) * s ^ 2) +
              c * (((j * (j - 1) : ℕ) : ℝ) / 2 * c ^ (j - 2) * s ^ 2)) := by
        rw [pow_succ' c j, ← hterm1, ← hterm2, mul_comm s (c ^ j), mul_comm s ((j : ℝ) * c ^ (j - 1) * s)]
        simp only [← mul_assoc, add_assoc]; rw [add_left_comm (c ^ j * s) (c * c ^ j),
          add_left_comm ((j : ℝ) * c ^ (j - 1) * s * s) (c * (j : ℝ) * c ^ (j - 1) * s),
          add_comm (s * (((j * (j - 1) : ℕ) : ℝ) / 2) * c ^ (j - 2) * s ^ 2)]
      exact (le_add_of_nonneg_right (mul_nonneg hs (mul_nonneg
        (mul_nonneg (div_nonneg (Nat.cast_nonneg _) zero_lt_two.le) (pow_nonneg hc _)) (sq_nonneg s)))).trans_eq hre

private theorem sum_range_add_pow_ge_quad {s c : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c) (N : ℕ) :
    (∑ j ∈ Finset.range N, c ^ j / (Nat.factorial j : ℝ)) +
      (∑ j ∈ Finset.range (N - 1), c ^ j / (Nat.factorial j : ℝ)) * s +
      ((1 / 2 : ℝ) * ∑ j ∈ Finset.range (N - 2), c ^ j / (Nat.factorial j : ℝ)) * s ^ 2 ≤
    ∑ j ∈ Finset.range N, (s + c) ^ j / (Nat.factorial j : ℝ) := by
  induction N with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_sub, zero_mul, mul_zero, add_zero, le_rfl]
  | succ N ih =>
      rw [Finset.sum_range_succ (fun j => (s + c) ^ j / (Nat.factorial j : ℝ)) N,
        Finset.sum_range_succ (fun j => c ^ j / (Nat.factorial j : ℝ)) N, Nat.add_sub_cancel]
      have hj := div_le_div_of_nonneg_right (add_pow_ge_quad hs hc N) (Nat.cast_nonneg (Nat.factorial N))
      rw [add_div, add_div] at hj; refine le_trans (le_of_eq ?_) (add_le_add ih hj); rcases N with _ | _ | N
      · rw [show 0 + 1 - 2 = 0 from rfl]; simp only [Finset.range_zero, Finset.sum_empty, zero_mul, mul_zero,
          add_zero, pow_zero, Nat.cast_zero, zero_div]
      · rw [show 0 + 1 - 2 = 0 from rfl, Nat.zero_add]
        simp only [Finset.range_zero, Finset.sum_empty, Finset.range_one, Finset.sum_singleton, pow_zero,
          Nat.factorial_zero, Nat.cast_one, div_one, one_mul, mul_zero, zero_mul, Nat.cast_zero, zero_div,
          add_zero, pow_one, Nat.factorial_one, mul_one]; rw [add_assoc]
      · rw [Finset.sum_range_succ (n := N + 1), Nat.add_sub_cancel,
          show N + 1 + 1 - 2 = N from by rw [Nat.add_assoc, Nat.add_sub_cancel], Finset.sum_range_succ (n := N)]
        have h1 : ((N + 1 + 1 : ℕ) : ℝ) * c ^ (N + 1) * s / (Nat.factorial (N + 1 + 1) : ℝ) =
            (c ^ (N + 1) / (Nat.factorial (N + 1) : ℝ)) * s := by
          rw [Nat.factorial_succ (N + 1), Nat.cast_mul, mul_assoc ((N + 1 + 1 : ℕ) : ℝ) (c ^ (N + 1)) s,
            ← div_mul_eq_mul_div, ← div_div, div_self (nat_ne0_R (Nat.zero_lt_succ (N + 1))), one_div,
            inv_mul_eq_div, mul_comm (c ^ (N + 1)) s, ← mul_div_assoc', mul_comm s]
        have h2 : (((N + 1 + 1) * (N + 1) : ℕ) : ℝ) / 2 * c ^ N * s ^ 2 / (Nat.factorial (N + 1 + 1) : ℝ) =
            ((1 / 2 : ℝ) * (c ^ N / (Nat.factorial N : ℝ))) * s ^ 2 := by
          rw [Nat.factorial_succ (N + 1), Nat.factorial_succ N, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
            div_mul_eq_mul_div, div_mul_eq_mul_div, div_div,
            mul_assoc (((N + 1 + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ)) (c ^ N) (s ^ 2),
            mul_comm (((N + 1 + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ)) (c ^ N * s ^ 2),
            ← mul_assoc ((N + 1 + 1 : ℕ) : ℝ), mul_left_comm (2 : ℝ) _ (Nat.factorial N : ℝ),
            mul_comm (((N + 1 + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ)) (2 * (Nat.factorial N : ℝ)),
            mul_div_mul_right _ _ (mul_ne_zero (nat_ne0_R (Nat.zero_lt_succ (N + 1))) (nat_ne0_R (Nat.zero_lt_succ N))),
            one_div_mul_eq_div, div_div, mul_comm (Nat.factorial N : ℝ) 2, div_mul_eq_mul_div]
        rw [Nat.add_sub_cancel, show N + 1 + 1 + 1 - 2 = N + 1 from rfl, Finset.sum_range_succ (n := N),
          show N + 1 + 1 - 2 = N from by rw [Nat.add_assoc, Nat.add_sub_cancel]] at *
        rw [h1, h2, add_mul, mul_add (1 / 2 : ℝ), add_mul, add_mul]; simp only [add_assoc]
        rw [add_left_comm (c ^ (N + (1 + 1)) / (Nat.factorial (N + (1 + 1)) : ℝ))
            ((∑ x ∈ Finset.range N, c ^ x / (Nat.factorial x : ℝ)) * s),
          add_left_comm (c ^ (N + (1 + 1)) / (Nat.factorial (N + (1 + 1)) : ℝ))
            (c ^ N / (Nat.factorial N : ℝ) * s),
          add_left_comm (c ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) * s)
            ((1 / 2 * ∑ x ∈ Finset.range N, c ^ x / (Nat.factorial x : ℝ)) * s ^ 2),
          add_left_comm (c ^ (N + (1 + 1)) / (Nat.factorial (N + (1 + 1)) : ℝ))
            ((1 / 2 * ∑ x ∈ Finset.range N, c ^ x / (Nat.factorial x : ℝ)) * s ^ 2)]

private def dp08_exp_quad_bool (cn cd N an ad a0 b0 c0 : ℕ) : Bool :=
  let pN := expTailPair cn cd N; let pN1 := expTailPair cn cd (N - 1); let pN2 := expTailPair cn cd (N - 2)
  Nat.ble (a0 * ad * pN.2) (an * pN.1) && Nat.ble (b0 * ad * pN1.2) (an * pN1.1) &&
  Nat.ble (c0 * 2 * ad * pN2.2) (an * pN2.1)

private theorem dp08_exp_quad_of_bool (cn cd N an ad a0 b0 c0 : ℕ) (hcd : 0 < cd) (had : 0 < ad)
    {s : ℝ} (hs : 0 ≤ s) (hb : dp08_exp_quad_bool cn cd N an ad a0 b0 c0 = true) :
    (a0 : ℝ) + (b0 : ℝ) * s + (c0 : ℝ) * s ^ 2 ≤
      ((an : ℝ) / (ad : ℝ)) * ∑ j ∈ Finset.range N, (s + (cn : ℝ) / (cd : ℝ)) ^ j / (Nat.factorial j : ℝ) := by
  unfold dp08_exp_quad_bool at hb; simp only [Bool.and_eq_true] at hb; rcases hb with ⟨⟨h0, h1⟩, h2⟩
  let pN := expTailPair cn cd N; let pN1 := expTailPair cn cd (N - 1); let pN2 := expTailPair cn cd (N - 2)
  have hsum := sum_range_add_pow_ge_quad hs (div_nonneg (Nat.cast_nonneg cn) (Nat.cast_nonneg cd)) N
  rw [sum_range_div_eq_expTailPair cn cd hcd N, sum_range_div_eq_expTailPair cn cd hcd (N - 1),
    sum_range_div_eq_expTailPair cn cd hcd (N - 2)] at hsum
  have hr0 : (a0 : ℝ) ≤ ((an : ℝ) / (ad : ℝ)) * ((pN.1 : ℝ) / (pN.2 : ℝ)) := by
    simpa only [Nat.cast_one, div_one, Nat.cast_mul, div_mul_div_comm, mul_one] using
      nat_div_le_R a0 1 (an * pN.1) (ad * pN.2) Nat.zero_lt_one (Nat.mul_pos had (expTailPair_den_pos cn cd hcd N))
        (Nat.ble_eq.mpr (by rw [← Nat.mul_assoc, Nat.mul_one]; exact Nat.ble_eq.mp h0))
  have hr1 : (b0 : ℝ) ≤ ((an : ℝ) / (ad : ℝ)) * ((pN1.1 : ℝ) / (pN1.2 : ℝ)) := by
    simpa only [Nat.cast_one, div_one, Nat.cast_mul, div_mul_div_comm, mul_one] using
      nat_div_le_R b0 1 (an * pN1.1) (ad * pN1.2) Nat.zero_lt_one
        (Nat.mul_pos had (expTailPair_den_pos cn cd hcd (N - 1)))
        (Nat.ble_eq.mpr (by rw [← Nat.mul_assoc, Nat.mul_one]; exact Nat.ble_eq.mp h1))
  have hr2 : (c0 : ℝ) ≤ ((an : ℝ) / (ad : ℝ)) * ((1 / 2 : ℝ) * ((pN2.1 : ℝ) / (pN2.2 : ℝ))) := by
    simpa only [Nat.cast_one, div_one, one_mul, mul_one, Nat.cast_mul, Nat.cast_ofNat, div_mul_div_comm,
      mul_assoc (2 : ℝ) (ad : ℝ), mul_left_comm (2 : ℝ) (ad : ℝ)] using
      nat_div_le_R c0 1 (an * pN2.1) (2 * ad * pN2.2) Nat.zero_lt_one
        (Nat.mul_pos (Nat.mul_pos Nat.zero_lt_two had) (expTailPair_den_pos cn cd hcd (N - 2)))
        (Nat.ble_eq.mpr (by rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_one]; exact Nat.ble_eq.mp h2))
  have hm := mul_le_mul_of_nonneg_left hsum (div_nonneg (Nat.cast_nonneg an) (Nat.cast_nonneg ad))
  rw [mul_add, mul_add, ← mul_assoc ((an : ℝ) / ad), ← mul_assoc ((an : ℝ) / ad)] at hm
  exact (add_le_add (add_le_add hr0 (mul_le_mul_of_nonneg_right hr1 hs))
    (mul_le_mul_of_nonneg_right hr2 (sq_nonneg s))).trans hm

private theorem expPos_lo_nat (cn cd N lo_n lo_d : ℕ) (hcd : 0 < cd) (hld : 0 < lo_d)
    (hc : Nat.ble (lo_n * (expTailPair cn cd N).2) ((expTailPair cn cd N).1 * lo_d) = true) :
    (lo_n : ℝ) / (lo_d : ℝ) ≤ Real.exp ((cn : ℝ) / (cd : ℝ)) :=
  (nat_div_le_R lo_n lo_d _ _ hld (expTailPair_den_pos cn cd hcd N) hc).trans
    ((sum_range_div_eq_expTailPair cn cd hcd N).symm.trans_le
      (Real.sum_le_exp_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) N))

private theorem nat_div_sub_le_neg (an ad bn bd cn cd : ℕ) (had : 0 < ad) (hbd : 0 < bd) (hcd : 0 < cd)
    (hc : Nat.ble ((an * cd + cn * ad) * bd) (bn * (ad * cd)) = true) :
    (an : ℝ) / (ad : ℝ) - (bn : ℝ) / (bd : ℝ) ≤ -((cn : ℝ) / (cd : ℝ)) := by
  rw [sub_le_iff_le_add, neg_add_eq_sub, le_sub_iff_add_le, div_add_div _ _ (nat_ne0_R had) (nat_ne0_R hcd),
    mul_comm (ad : ℝ) (cn : ℝ), ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_mul]
  exact nat_div_le_R (an * cd + cn * ad) (ad * cd) bn bd (Nat.mul_pos had hcd) hbd hc
private theorem dp08_small_p_k7 {k : ℕ} (hk7 : 7 ≤ k) {p : ℝ} (hp0 : 0 < p) (hp20 : p ≤ 1 / 20)
    (htan : ∀ {a : ℝ}, 0 < a → p * (1 - Real.log p) ≤ a - p * Real.log a)
    (hlog2_ge : (69 / 100 : ℝ) ≤ Real.log 2)
    (hhexp_quad : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ 1 - t + t ^ 2 / 2) :
    p * (1 - Real.log p) - 3 * Real.exp (-(k : ℝ)) * Real.log 2 -
      ((1 - 3 * Real.exp (-(k : ℝ))) / 2) * (1 - Real.exp (-2 * (k : ℝ) * p)) ≤ -Real.exp (-(k : ℝ)) / 20 := by
  let c : ℝ := 1 - 3 * Real.exp (-(k : ℝ))
  have hkR : (7 : ℝ) ≤ (k : ℝ) := (Nat.cast_le.mpr hk7).trans_eq' (by rw [Nat.cast_ofNat])
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (ofNat_pos_R 7) hkR
  let s7 : ℝ := (k : ℝ) - 7; have hs0 : 0 ≤ s7 := sub_nonneg.mpr hkR
  have hk_eq : (k : ℝ) = s7 + 7 := (sub_add_cancel (k : ℝ) 7).symm
  have hpoly_k : (3 * (k : ℝ) + 4 * (k : ℝ) ^ 2) * Real.exp (-(k : ℝ)) ≤ 38 / 100 := by
    have hq := dp08_exp_quad_of_bool 7 1 8 38 100 217 59 4 Nat.zero_lt_one (nat_pos_of_ble rfl) hs0 rfl
    simp only [Nat.cast_ofNat, Nat.cast_one, div_one] at hq
    have hp_eq : 3 * (s7 + 7) + 4 * (s7 + 7) ^ 2 = (217 : ℝ) + 59 * s7 + 4 * s7 ^ 2 := by
      rw [mul_add, add_sq, mul_add, mul_add, mul_right_comm 2 s7 7, ← mul_assoc (4 : ℝ) (2 * 7) s7,
        show (3 : ℝ) * 7 = 21 by norm_cast, show (4 : ℝ) * (2 * 7) = 56 by norm_cast,
        show (4 : ℝ) * 7 ^ 2 = 196 by norm_cast]
      have hre : 3 * s7 + 21 + (4 * s7 ^ 2 + 56 * s7 + 196) = (21 + 196) + (3 + 56) * s7 + 4 * s7 ^ 2 := by
        rw [add_mul]; ac_rfl
      rwa [show (21 : ℝ) + 196 = 217 by norm_cast, show (3 : ℝ) + 56 = 59 by norm_cast] at hre
    have hp := (hk_eq ▸ hq).trans (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hk_pos.le 8)
      (div_nonneg (ofNat_pos_R 38).le (ofNat_pos_R 100).le))
    rw [← hp_eq, ← hk_eq] at hp; rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have he_k1 : Real.exp (-(k : ℝ)) ≤ 1 / 1000 := by
    have he1 := expPos_lo_nat 1 1 5 27 10 Nat.zero_lt_one (nat_pos_of_ble rfl) rfl
    push_cast at he1; rw [div_one] at he1
    have h7p := pow_le_pow_left₀ (div_nonneg (ofNat_pos_R 27).le (ofNat_pos_R 10).le) he1 7
    rw [← Real.exp_nat_mul, mul_one] at h7p
    have h1000 : (1000 : ℝ) ≤ (27 / 10 : ℝ) ^ 7 := by rw [div_pow]; exact q1le 1000 (27 ^ 7) (10 ^ 7)
    have hk_e : (1000 : ℝ) ≤ Real.exp (k : ℝ) := (h1000.trans h7p).trans (Real.exp_le_exp.mpr hkR)
    rwa [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (ofNat_pos_R 1000), one_mul, one_mul]
  have hc_lo7 : (997 / 1000 : ℝ) ≤ c :=
    (eq_sub_of_add_eq (by rw [mul_one_div, ← add_div, show (997 : ℝ) + 3 = 1000 by norm_cast,
      div_self (ofNat_ne0_R 1000)] : (997 / 1000 : ℝ) + 3 * (1 / 1000) = 1)) ▸
      sub_le_sub_left (mul_le_mul_of_nonneg_left he_k1 (ofNat_pos_R 3).le) 1
  have hc_pos : 0 < c := lt_of_lt_of_le (div_pos (ofNat_pos_R 997) (ofNat_pos_R 1000)) hc_lo7
  have hc_le1 : c ≤ 1 := sub_le_self 1 (mul_nonneg (ofNat_pos_R 3).le (Real.exp_pos _).le)
  change p * (1 - Real.log p) - 3 * Real.exp (-(k : ℝ)) * Real.log 2 -
    (c / 2) * (1 - Real.exp (-2 * (k : ℝ) * p)) ≤ -Real.exp (-(k : ℝ)) / 20
  rcases le_or_gt p (4 * Real.exp (-(k : ℝ))) with hp_sm | hp_lg
  · have htan_a := htan (a := 2 * Real.exp (-(k : ℝ))) (mul_pos zero_lt_two (Real.exp_pos _))
    rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp, mul_add, mul_neg, sub_add_eq_sub_sub,
      sub_neg_eq_add, mul_comm p (k : ℝ)] at htan_a
    have hquad := hhexp_quad (2 * (k : ℝ) * p) (mul_nonneg (mul_nonneg zero_lt_two.le hk_pos.le) hp0.le)
    rw [← neg_mul, ← neg_mul, show (2 * (k : ℝ) * p) ^ 2 / 2 = 2 * (k : ℝ) ^ 2 * p ^ 2 by
      rw [mul_pow, mul_pow, show (2 : ℝ) ^ 2 = 2 * 2 by norm_cast, mul_assoc (2 * 2), mul_assoc 2 2,
        mul_div_cancel_left₀ _ two_ne_zero, mul_assoc 2]] at hquad
    have h1e : 2 * (k : ℝ) * p - 2 * (k : ℝ) ^ 2 * p ^ 2 ≤ 1 - Real.exp (-2 * (k : ℝ) * p) := by
      have hs := sub_le_sub_left hquad 1; rwa [sub_add_eq_sub_sub, sub_sub_cancel] at hs
    have hcm := mul_le_mul_of_nonneg_left h1e (div_nonneg hc_pos.le zero_lt_two.le)
    rw [show (c / 2) * (2 * (k : ℝ) * p - 2 * (k : ℝ) ^ 2 * p ^ 2) = c * (k : ℝ) * p - c * (k : ℝ) ^ 2 * p ^ 2 by
      rw [mul_sub, mul_assoc 2 (k : ℝ) p, ← mul_assoc (c / 2) 2, div_mul_cancel₀ _ two_ne_zero,
        mul_assoc 2 ((k : ℝ) ^ 2) (p ^ 2), ← mul_assoc (c / 2) 2, div_mul_cancel₀ _ two_ne_zero,
        ← mul_assoc c (k : ℝ) p, ← mul_assoc c ((k : ℝ) ^ 2) (p ^ 2)]] at hcm
    have hckp : c * (k : ℝ) ^ 2 * p ≤ 4 * (k : ℝ) ^ 2 * Real.exp (-(k : ℝ)) :=
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg (k : ℝ)) hc_le1) hp0.le).trans
        ((mul_le_mul_of_nonneg_left hp_sm (sq_nonneg (k : ℝ))).trans_eq (by rw [← mul_assoc, mul_comm ((k : ℝ) ^ 2) 4]))
    have hkp_le : (k : ℝ) - Real.log 2 - c * (k : ℝ) + c * (k : ℝ) ^ 2 * p ≤ 0 := by
      have hck : (k : ℝ) - c * (k : ℝ) = 3 * (k : ℝ) * Real.exp (-(k : ℝ)) := by
        dsimp only [c]; rw [sub_mul, one_mul, sub_sub_cancel, mul_right_comm 3]
      have hle : 3 * (k : ℝ) * Real.exp (-(k : ℝ)) + c * (k : ℝ) ^ 2 * p ≤ 38 / 100 :=
        (add_le_add le_rfl hckp).trans (by rw [← add_mul]; exact hpoly_k)
      rw [sub_right_comm (k : ℝ) (Real.log 2) (c * (k : ℝ)), hck, sub_add_eq_add_sub]
      exact (sub_le_sub hle hlog2_ge).trans (sub_nonpos.mpr (qle 38 100 69 100))
    have hmul_p := mul_nonpos_of_nonneg_of_nonpos hp0.le hkp_le; simp only [mul_add, mul_sub, ← mul_assoc] at hmul_p
    rw [mul_comm p (k : ℝ), mul_comm p c, mul_assoc c p (k : ℝ), mul_comm p (k : ℝ), ← mul_assoc c (k : ℝ) p,
      mul_assoc c p ((k : ℝ) ^ 2), mul_comm p ((k : ℝ) ^ 2), ← mul_assoc c ((k : ℝ) ^ 2) p,
      mul_assoc (c * (k : ℝ) ^ 2) p p, ← sq] at hmul_p
    have hhead : 2 * Real.exp (-(k : ℝ)) - 3 * Real.exp (-(k : ℝ)) * Real.log 2 ≤ -Real.exp (-(k : ℝ)) / 20 := by
      have hm2 : (2 : ℝ) - 3 * (69 / 100 : ℝ) ≤ -(1 / 20 : ℝ) := by
        simpa only [Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, div_one, mul_div_assoc'] using
          nat_div_sub_le_neg 2 1 (3 * 69) 100 1 20 Nat.zero_lt_one (nat_pos_of_ble rfl) (nat_pos_of_ble rfl) rfl
      have hsc := mul_le_mul_of_nonneg_right
        ((sub_le_sub_left (mul_le_mul_of_nonneg_left hlog2_ge (ofNat_pos_R 3).le) 2).trans hm2)
        (Real.exp_pos (-(k : ℝ))).le
      rwa [sub_mul, mul_right_comm 3, neg_mul, one_div_mul_eq_div, ← neg_div] at hsc
    have heq (a b d e f g : ℝ) : a - b + d - e - (f - g) = (d - b - f + g) + (a - e) := by
      simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
      rw [add_left_comm a (-b), add_left_comm a d, add_left_comm (-b) d,
        ← add_assoc a (-e), add_comm (a + -e) (-f + g), add_assoc (-f) g]
    exact ((sub_le_sub (sub_le_sub_right htan_a (3 * Real.exp (-(k : ℝ)) * Real.log 2)) hcm).trans_eq
      (heq _ _ _ _ _ _)).trans ((add_le_add hmul_p hhead).trans (zero_add _).le)
  · rcases le_or_gt 1 (2 * (k : ℝ) * p) with ht1 | ht1
    · have hexp_le1 : Real.exp (-2 * (k : ℝ) * p) ≤ Real.exp (-1) := Real.exp_le_exp.mpr
        (by rw [neg_mul, neg_mul, neg_le_neg_iff]; exact ht1)
      have he1_ub := expNeg_hi_nat 1 1 37 100 Nat.zero_lt_one (nat_pos_of_ble rfl) rfl rfl
      push_cast at he1_ub; rw [div_one] at he1_ub; have h20_pos : (0 : ℝ) < 1 / 20 := one_div_pos.mpr (ofNat_pos_R 20)
      have hlog20 : -Real.log (1 / 20 : ℝ) < 3 := by
        rw [neg_lt, ← Real.exp_lt_exp, Real.exp_log h20_pos]; exact dp08_e3_lt_20
      have hp_log : p * (1 - Real.log p) ≤ (1 / 5 : ℝ) := by
        have hht := htan (a := 1 / 20) h20_pos; rw [sub_eq_add_neg (1 / 20 : ℝ), ← mul_neg] at hht
        have hln := Real.log_nonpos h20_pos.le
          ((div_le_one (ofNat_pos_R 20)).mpr (Nat.one_le_cast.mpr (nat_pos_of_ble (n := 20) rfl)))
        have h15 : (1 / 20 : ℝ) + (1 / 20 : ℝ) * 3 = 1 / 5 := by
          rw [← mul_one_add (1 / 20 : ℝ) 3, show (1 : ℝ) + 3 = 4 by norm_cast, one_div_mul_eq_div]; exact qeq 4 20 1 5
        exact hht.trans (h15 ▸ add_le_add le_rfl (mul_le_mul hp20 hlog20.le (neg_nonneg.mpr hln) h20_pos.le))
      have h1e_lb : (63 / 100 : ℝ) ≤ 1 - Real.exp (-2 * (k : ℝ) * p) :=
        (eq_sub_of_add_eq (by rw [← add_div, show (63 : ℝ) + 37 = 100 by norm_cast, div_self (ofNat_ne0_R 100)] :
          (63 / 100 : ℝ) + 37 / 100 = 1)) ▸ sub_le_sub_left (hexp_le1.trans he1_ub) 1
      have hc_lo7_half : (997 / 2000 : ℝ) ≤ c / 2 := (div_le_div_iff_of_pos_right zero_lt_two).mpr hc_lo7 |>.trans_eq'
        (by rw [div_div, show (1000 : ℝ) * 2 = 2000 by norm_cast])
      have hce := mul_le_mul hc_lo7_half h1e_lb
        (div_nonneg (ofNat_pos_R 63).le (ofNat_pos_R 100).le) (div_nonneg hc_pos.le zero_lt_two.le)
      have h3e : (0 : ℝ) ≤ 3 * Real.exp (-(k : ℝ)) * Real.log 2 :=
        mul_nonneg (mul_nonneg (ofNat_pos_R 3).le (Real.exp_pos _).le) (Real.log_nonneg one_le_two)
      have hneg_k : -(1 / 20000 : ℝ) ≤ -Real.exp (-(k : ℝ)) / 20 := by
        rw [neg_div, neg_le_neg_iff,
          show (1 / 20000 : ℝ) = (1 / 1000 : ℝ) / 20 by rw [div_div]; congr 1; norm_cast]
        exact (div_le_div_iff_of_pos_right (ofNat_pos_R 20)).mpr he_k1
      have hnum : (1 / 5 : ℝ) - (997 / 2000 : ℝ) * (63 / 100 : ℝ) ≤ -(1 / 20000 : ℝ) := by
        simpa only [Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, div_mul_div_comm] using
          nat_div_sub_le_neg 1 5 (997 * 63) (2000 * 100) 1 20000 (Nat.zero_lt_succ 4)
            (nat_pos_of_ble rfl) (nat_pos_of_ble rfl) rfl
      exact (sub_le_sub (sub_le_sub hp_log h3e) hce).trans (by rw [sub_zero]; exact hnum.trans hneg_k)
    · let t : ℝ := 2 * (k : ℝ) * p; let t₁ : ℝ := 8 * (k : ℝ) * Real.exp (-(k : ℝ)); let t₂ : ℝ := min 1 ((k : ℝ) / 10)
      have ht_pos : 0 < t := mul_pos (mul_pos zero_lt_two hk_pos) hp0; have ht₁_pos : 0 < t₁ :=
        mul_pos (mul_pos (ofNat_pos_R 8) hk_pos) (Real.exp_pos _)
      have ht₁_le_t : t₁ ≤ t := (mul_le_mul_of_nonneg_left hp_lg.le (mul_nonneg zero_lt_two.le hk_pos.le)).trans_eq'
        (by dsimp only [t₁]; rw [← mul_assoc, mul_assoc 2 (k : ℝ) 4, mul_comm (k : ℝ) 4,
          ← mul_assoc 2 4 (k : ℝ), show (2 : ℝ) * 4 = 8 by norm_cast])
      have ht_le_t₂ : t ≤ t₂ := le_min ht1.le (by
        have h1 := mul_le_mul_of_nonneg_left hp20 (mul_nonneg zero_lt_two.le hk_pos.le)
        exact h1.trans_eq (by rw [mul_assoc 2 (k : ℝ), mul_comm (k : ℝ) (1 / 20),
          ← mul_assoc 2 (1 / 20) (k : ℝ), mul_one_div,
          show (2 : ℝ) / 20 = 1 / 10 from qeq 2 20 1 10, one_div_mul_eq_div]))
      let f : ℝ → ℝ := fun s => (1 + Real.log (2 * (k : ℝ)) - Real.log s) / (k : ℝ) - c * Real.exp (-s / 2)
      have hf_der : ∀ s : ℝ, 0 < s → HasDerivAt f (((c / 2) * s * Real.exp (-s / 2) - 1 / (k : ℝ)) / s) s :=
        fun s hs => by
          refine hasDerivAt_congr_deriv ((((hasDerivAt_const s (1 + Real.log (2 * (k : ℝ)))).fun_sub
            (Real.hasDerivAt_log hs.ne')).div_const (k : ℝ)).fun_sub
            ((((hasDerivAt_neg s).div_const 2).exp).const_mul c)) ?_
          rw [zero_sub, ← one_div, neg_div, ← mul_div_assoc (Real.exp (-s / 2)) (-1) 2, mul_neg_one,
            neg_div, mul_neg, sub_neg_eq_add, neg_add_eq_sub, div_div, mul_comm s (k : ℝ), ← div_div,
            sub_div, mul_right_comm (c / 2) s, mul_div_cancel_right₀ _ hs.ne', div_mul_eq_mul_div, mul_div_assoc]
      let g : ℝ → ℝ := fun s => (c / 2) * s * Real.exp (-s / 2) - 1 / (k : ℝ)
      have hg_der : ∀ s : ℝ, HasDerivAt g ((c / 2) * (1 - s / 2) * Real.exp (-s / 2)) s := fun s => by
        refine hasDerivAt_congr_deriv (((((hasDerivAt_id' s).const_mul (c / 2)).fun_mul
          ((hasDerivAt_neg s).div_const 2).exp)).fun_sub (hasDerivAt_const s (1 / (k : ℝ)))) ?_
        rw [mul_one, sub_zero, ← mul_div_assoc (Real.exp (-s / 2)) (-1) 2, mul_neg_one, neg_div,
          neg_div, mul_neg, ← sub_eq_add_neg, mul_div_assoc', mul_div_right_comm (c / 2 * s) _ 2,
          mul_div_assoc (c / 2) s 2, mul_assoc (c / 2) (s / 2), ← mul_sub (c / 2),
          ← one_sub_mul (s / 2), ← mul_assoc (c / 2)]
      have hstep_strictMono : StrictMonoOn g (Set.Icc 0 1) := strictMonoOn_of_deriv_pos (convex_Icc 0 1)
        (fun s _ => (hg_der s).continuousAt.continuousWithinAt) fun s hs => by
          rw [interior_Icc] at hs; rw [(hg_der s).deriv]; exact mul_pos (mul_pos (div_pos hc_pos zero_lt_two)
            (sub_pos.mpr ((div_lt_one zero_lt_two).mpr (lt_trans hs.2 one_lt_two)))) (Real.exp_pos _)
      have hanti_on : ∀ a b, t₁ ≤ a → a ≤ b → (∀ s ∈ Set.Ioo a b, g s ≤ 0) → AntitoneOn f (Set.Icc a b) :=
        fun a b ha _ hle => anti_deriv (convex_Icc a b)
          (fun s hs => hf_der s (lt_of_lt_of_le (lt_of_lt_of_le ht₁_pos ha) hs.1)) fun s hs => by
            rw [interior_Icc] at hs; exact div_nonpos_of_nonpos_of_nonneg (hle s hs)
              (lt_trans (lt_of_lt_of_le ht₁_pos ha) hs.1).le
      have hmono_on : ∀ a b, t₁ ≤ a → a ≤ b → (∀ s ∈ Set.Ioo a b, 0 ≤ g s) → MonotoneOn f (Set.Icc a b) :=
        fun a b ha _ hge => mono_deriv (convex_Icc a b)
          (fun s hs => hf_der s (lt_of_lt_of_le (lt_of_lt_of_le ht₁_pos ha) hs.1)) fun s hs => by
            rw [interior_Icc] at hs; exact div_nonneg (hge s hs) (lt_trans (lt_of_lt_of_le ht₁_pos ha) hs.1).le
      have hf_max : f t ≤ max (f t₁) (f t₂) := by
        have ht2_1 : t₂ ≤ 1 := min_le_left _ _; by_cases hsign : ∃ s₀ ∈ Set.Icc t₁ t₂, g s₀ = 0
        · rcases hsign with ⟨s₀, hs₀, hg0⟩; rcases le_or_gt t s₀ with hts | hts
          · refine (hanti_on t₁ s₀ le_rfl hs₀.1 (fun s hs => hg0 ▸ (hstep_strictMono
              ⟨ht₁_pos.le.trans hs.1.le, hs.2.le.trans (hs₀.2.trans ht2_1)⟩
              ⟨ht₁_pos.le.trans hs₀.1, hs₀.2.trans ht2_1⟩ hs.2).le)
              (Set.left_mem_Icc.mpr hs₀.1) ⟨ht₁_le_t, hts⟩ ht₁_le_t).trans (le_max_left _ _)
          · refine (hmono_on s₀ t₂ hs₀.1 hs₀.2 (fun s hs => hg0 ▸ (hstep_strictMono
              ⟨ht₁_pos.le.trans hs₀.1, hs₀.2.trans ht2_1⟩
              ⟨ht₁_pos.le.trans (hs₀.1.trans hs.1.le), hs.2.le.trans ht2_1⟩ hs.1).le)
              ⟨hts.le, ht_le_t₂⟩ (Set.right_mem_Icc.mpr hs₀.2) ht_le_t₂).trans (le_max_right _ _)
        · have hsign' : ∀ s₀ ∈ Set.Icc t₁ t₂, g s₀ ≠ 0 := fun s₀ hs₀ hg0 => hsign ⟨s₀, hs₀, hg0⟩
          have ht1_le_t2 : t₁ ≤ t₂ := ht₁_le_t.trans ht_le_t₂
          rcases lt_or_gt_of_ne (hsign' t₁ (Set.left_mem_Icc.mpr ht1_le_t2)) with hneg1 | hpos1
          · refine (hanti_on t₁ t₂ le_rfl ht1_le_t2 (fun s hs => by
              by_contra hgt0; rw [not_le] at hgt0
              obtain ⟨s₀, hs₀, hg0⟩ := intermediate_value_Icc hs.1.le
                (fun x _ => (hg_der x).continuousAt.continuousWithinAt) ⟨hneg1.le, hgt0.le⟩
              exact hsign' s₀ ⟨hs₀.1, hs₀.2.trans hs.2.le⟩ hg0)
              (Set.left_mem_Icc.mpr ht1_le_t2) ⟨ht₁_le_t, ht_le_t₂⟩ ht₁_le_t).trans (le_max_left _ _)
          · refine (hmono_on t₁ t₂ le_rfl ht1_le_t2 (fun s hs =>
              hpos1.le.trans (hstep_strictMono.monotoneOn ⟨ht₁_pos.le, ht1_le_t2.trans ht2_1⟩
                ⟨ht₁_pos.le.trans hs.1.le, hs.2.le.trans ht2_1⟩ hs.1.le))
              ⟨ht₁_le_t, ht_le_t₂⟩ (Set.right_mem_Icc.mpr ht1_le_t2) ht_le_t₂).trans (le_max_right _ _)
      have hft1 : f t₁ ≤ 0 := by
        have hlog_t1 : Real.log (2 * (k : ℝ)) - Real.log t₁ = (k : ℝ) - Real.log 4 := by
          have heq : 2 * (k : ℝ) / t₁ = Real.exp (k : ℝ) / 4 := by
            dsimp only [t₁]; rw [Real.exp_neg, show (8 : ℝ) = 2 * 4 by norm_cast, mul_assoc 2 4 (k : ℝ),
              mul_assoc (2 : ℝ) (4 * (k : ℝ)) (Real.exp (k : ℝ))⁻¹, mul_div_mul_left _ _ two_ne_zero,
              div_mul_eq_div_div_swap, div_inv_eq_mul, mul_comm (k : ℝ) (Real.exp (k : ℝ)),
              mul_div_mul_right _ _ hk_pos.ne']
          rw [← Real.log_div (mul_pos zero_lt_two hk_pos).ne' ht₁_pos.ne', heq,
            Real.log_div (Real.exp_pos _).ne' (ofNat_ne0_R 4), Real.log_exp]
        have hlog4 : (138 / 100 : ℝ) ≤ Real.log 4 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_cast, Real.log_pow, Nat.cast_ofNat]
          exact (mul_le_mul_of_nonneg_left hlog2_ge zero_lt_two.le).trans_eq'
            (by rw [mul_div_assoc', show (2 : ℝ) * 69 = 138 by norm_cast])
        have ht1_half : t₁ / 2 = 4 * (k : ℝ) * Real.exp (-(k : ℝ)) := by
          dsimp only [t₁]
          rw [show (8 : ℝ) = 2 * 4 by norm_cast, mul_assoc 2 4, mul_assoc 2, mul_div_cancel_left₀ _ two_ne_zero]
        have h4k : 4 * (k : ℝ) * Real.exp (-(k : ℝ)) ≤ (3 * (k : ℝ) + 4 * (k : ℝ) ^ 2) * Real.exp (-(k : ℝ)) := by
          have h1k := mul_le_mul_of_nonneg_left (le_trans one_le_two ((nat_le_R (a := 2) (b := 7) rfl).trans hkR))
            (mul_nonneg (ofNat_pos_R 4).le hk_pos.le)
          rw [mul_one, mul_assoc 4 (k : ℝ) (k : ℝ), ← sq] at h1k
          exact mul_le_mul_of_nonneg_right (h1k.trans (le_add_of_nonneg_left
            (mul_nonneg (ofNat_pos_R 3).le hk_pos.le))) (Real.exp_pos _).le
        have ht1_le1 : t₁ / 2 ≤ 1 := by
          rw [ht1_half]; exact (h4k.trans hpoly_k).trans ((div_le_one (ofNat_pos_R 100)).mpr (nat_le_R (a := 38) rfl))
        have hce : 1 - (3 + 4 * (k : ℝ)) * Real.exp (-(k : ℝ)) ≤ c * Real.exp (-t₁ / 2) := by
          have he2 : 1 - t₁ / 2 ≤ Real.exp (-t₁ / 2) :=
            (Real.add_one_le_exp (-t₁ / 2)).trans_eq' (by rw [add_comm, neg_div, ← sub_eq_add_neg])
          have hm := mul_le_mul le_rfl he2 (sub_nonneg.mpr ht1_le1) hc_pos.le
          dsimp only [c] at hm; rw [ht1_half, mul_one_sub, one_sub_mul, sub_sub] at hm
          have hnn := mul_nonneg (mul_nonneg (ofNat_pos_R 3).le (Real.exp_pos (-(k : ℝ))).le)
            (mul_nonneg (mul_nonneg (ofNat_pos_R 4).le hk_pos.le) (Real.exp_pos (-(k : ℝ))).le)
          exact (sub_le_sub_left (by rw [add_mul]; exact add_le_add le_rfl (sub_le_self _ hnn)) 1).trans hm
        have hck : 1 + (k : ℝ) - Real.log 4 ≤ c * Real.exp (-t₁ / 2) * (k : ℝ) := by
          have hcek := mul_le_mul_of_nonneg_right hce hk_pos.le
          rw [sub_mul, one_mul, mul_right_comm (3 + 4 * (k : ℝ)), add_mul 3 (4 * (k : ℝ)),
            mul_assoc 4 (k : ℝ) (k : ℝ), ← sq] at hcek
          have h38 := (sub_le_sub_left hpoly_k (k : ℝ)).trans hcek; have hs := sub_le_sub_left hlog4 (1 + (k : ℝ))
          have h138_eq : (138 / 100 : ℝ) = 1 + 38 / 100 := by
            rw [← div_self (ofNat_ne0_R 100), ← add_div, show (100 : ℝ) + 38 = 138 by norm_cast]
          rw [h138_eq, add_comm 1 (k : ℝ), sub_add_eq_sub_sub, add_sub_cancel_right] at hs
          rw [add_comm (k : ℝ) 1] at hs; exact hs.trans h38
        dsimp only [f]; rwa [sub_nonpos, div_le_iff₀ hk_pos, add_sub_assoc 1 (Real.log (2 * (k : ℝ))) (Real.log t₁),
          hlog_t1, ← add_sub_assoc]
      have hft2 : f t₂ ≤ 0 := by
        have hlog20 : Real.log 20 ≤ 3 := by
          have h := dp08_e3_lt_20; rw [Real.exp_neg, inv_eq_one_div,
            one_div_lt_one_div (Real.exp_pos 3) (ofNat_pos_R 20)] at h
          exact le_of_lt ((Real.log_lt_iff_lt_exp (ofNat_pos_R 20)).mpr h)
        have he_half := expNeg_lo_nat 1 2 60 100 zero_lt_two (nat_pos_of_ble rfl) rfl rfl; push_cast at he_half
        rcases le_or_gt ((k : ℝ) / 10) 1 with hk10 | hk10
        · have ht2_eq : t₂ = (k : ℝ) / 10 := min_eq_right hk10
          have hexp_half' : (60 / 100 : ℝ) ≤ Real.exp (-t₂ / 2) := he_half.trans (Real.exp_le_exp.mpr (by
            rw [ht2_eq, neg_div, neg_le_neg_iff]; exact (div_le_div_iff_of_pos_right zero_lt_two).mpr hk10))
          have ht2_pos : 0 < t₂ := ht2_eq ▸ div_pos hk_pos (ofNat_pos_R 10)
          have hlog_t2 : Real.log (2 * (k : ℝ)) - Real.log t₂ = Real.log 20 := by
            rw [← Real.log_div (mul_pos zero_lt_two hk_pos).ne' ht2_pos.ne', ht2_eq, div_div_eq_mul_div,
              mul_comm (2 * (k : ℝ)) 10, ← mul_assoc 10 2 (k : ℝ), mul_div_cancel_right₀ _ hk_pos.ne',
              show (10 : ℝ) * 2 = 20 by norm_cast]
          dsimp only [f]
          rw [add_sub_assoc 1 (Real.log (2 * (k : ℝ))) (Real.log t₂), hlog_t2, sub_nonpos, div_le_iff₀ hk_pos]
          have h14 := (add_le_add_right hlog20 1).trans_eq (show (1 : ℝ) + 3 = 4 by norm_cast)
          have h1' : (4 : ℝ) ≤ (997 / 1000 : ℝ) * (60 / 100 : ℝ) * 7 := by
            rw [div_mul_div_comm, div_mul_eq_mul_div]; exact q1le 4 (997 * 60 * 7) (1000 * 100)
          exact h14.trans ((h1'.trans (mul_le_mul_of_nonneg_left hkR (mul_nonneg
            (div_nonneg (ofNat_pos_R 997).le (ofNat_pos_R 1000).le)
            (div_nonneg (ofNat_pos_R 60).le (ofNat_pos_R 100).le)))).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul hc_lo7 hexp_half' (div_nonneg (ofNat_pos_R 60).le (ofNat_pos_R 100).le) hc_pos.le) hk_pos.le))
        · have ht2_eq : t₂ = 1 := min_eq_left hk10.le
          have hk_ge10 : (10 : ℝ) ≤ (k : ℝ) := (one_lt_div (ofNat_pos_R 10)).mp hk10 |>.le
          have hexp_half : (60 / 100 : ℝ) ≤ Real.exp (-1 / 2) := by
            simpa only [Nat.cast_one, Nat.cast_ofNat, ← neg_div] using he_half
          have hlog_k : Real.log (2 * (k : ℝ)) ≤ (3 / 10 : ℝ) * (k : ℝ) := by
            have hm := mono_deriv (convex_Ici 10) (fun x hx =>
              hasDerivAt_congr_deriv (((hasDerivAt_id' x).const_mul (3 / 10 : ℝ)).fun_sub
                (((hasDerivAt_id' x).const_mul 2).log
                  (mul_pos zero_lt_two (lt_of_lt_of_le (ofNat_pos_R 10) (Set.mem_Ici.mp hx))).ne'))
                (by rw [mul_one, mul_one, div_mul_eq_div_div, div_self two_ne_zero]))
              fun x hx => by
                rw [interior_Ici] at hx; rw [sub_nonneg, div_le_iff₀ (lt_trans (ofNat_pos_R 10) hx)]
                have h3 : (1 : ℝ) ≤ (3 / 10 : ℝ) * 10 := by
                  rw [div_mul_cancel₀ _ (ofNat_ne0_R 10)]; norm_cast
                exact h3.trans (mul_le_mul_of_nonneg_left hx.le (div_nonneg (ofNat_pos_R 3).le (ofNat_pos_R 10).le))
            have hge := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hk_ge10) hk_ge10
            have h20eq : (3 / 10 : ℝ) * 10 - Real.log (2 * 10) = 3 - Real.log 20 := by
              rw [div_mul_cancel₀ _ (ofNat_ne0_R 10), show (2 : ℝ) * 10 = 20 by norm_cast]
            dsimp only at hge; rw [h20eq] at hge; exact sub_nonneg.mp ((sub_nonneg.mpr hlog20).trans hge)
          dsimp only [f]; rw [ht2_eq, Real.log_one, sub_zero, sub_nonpos, div_le_iff₀ hk_pos]
          have h1lk : 1 + Real.log (2 * (k : ℝ)) ≤ (4 / 10 : ℝ) * (k : ℝ) := by
            have hk1 : (1 : ℝ) ≤ (1 / 10 : ℝ) * (k : ℝ) := by
              rwa [one_div_mul_eq_div, le_div_iff₀ (ofNat_pos_R 10), one_mul]
            have ha := add_le_add hk1 hlog_k; rwa [← add_mul, ← add_div, show (1 : ℝ) + 3 = 4 by norm_cast] at ha
          have h1' : (4 / 10 : ℝ) ≤ (997 / 1000 : ℝ) * (60 / 100 : ℝ) := by
            rw [div_mul_div_comm]; exact qle 4 10 (997 * 60) (1000 * 100)
          exact h1lk.trans ((mul_le_mul_of_nonneg_right h1' hk_pos.le).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul hc_lo7 hexp_half
              (div_nonneg (ofNat_pos_R 60).le (ofNat_pos_R 100).le) hc_pos.le) hk_pos.le))
      have hpart : p * (1 - Real.log p) - (c / 2) * (1 - Real.exp (-2 * (k : ℝ) * p)) ≤ (t / 2) * f t := by
        have hp_eq : p = t / (2 * (k : ℝ)) := by
          dsimp only [t]; rw [mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hk_pos.ne')]
        have hlog_p : 1 - Real.log p = 1 + Real.log (2 * (k : ℝ)) - Real.log t := by
          rw [hp_eq, Real.log_div ht_pos.ne' (mul_pos zero_lt_two hk_pos).ne', sub_sub_eq_add_sub]
        have hs := mul_le_mul_of_nonneg_left (dp08_sinh_ineq ht_pos.le) (div_nonneg hc_pos.le zero_lt_two.le)
        have htexp : Real.exp (-t) = Real.exp (-2 * (k : ℝ) * p) := by dsimp only [t]; rw [← neg_mul, ← neg_mul]
        rw [htexp] at hs; refine (sub_le_sub_left hs (p * (1 - Real.log p))).trans_eq ?_
        rw [hlog_p, hp_eq]; dsimp only [f]
        rw [mul_sub (t / 2), div_mul_eq_mul_div t (2 * (k : ℝ)), ← div_mul_div_comm t 2 _ (k : ℝ),
          div_mul_eq_mul_div c 2, ← mul_assoc c t, mul_comm c t, mul_assoc t c, ← div_mul_eq_mul_div t 2]
      have htf := mul_nonpos_of_nonneg_of_nonpos (div_nonneg ht_pos.le zero_lt_two.le) (hf_max.trans (max_le hft1 hft2))
      have he_log : -3 * Real.exp (-(k : ℝ)) * Real.log 2 ≤ -Real.exp (-(k : ℝ)) / 20 := by
        have h20 : (1 / 20 : ℝ) ≤ 3 * (69 / 100 : ℝ) := by rw [mul_div_assoc']; exact qle 1 20 (3 * 69) 100
        have hsc := mul_le_mul_of_nonneg_right
          (neg_le_neg (h20.trans (mul_le_mul_of_nonneg_left hlog2_ge (by norm_cast : (0 : ℝ) < 3).le)))
          (Real.exp_pos (-(k : ℝ))).le
        rwa [neg_mul, mul_right_comm 3 (Real.log 2), ← neg_mul (3 * Real.exp _), ← neg_mul 3,
          neg_mul (1 / 20 : ℝ), one_div_mul_eq_div, ← neg_div] at hsc
      have htot := add_le_add (hpart.trans htf) he_log
      rwa [zero_add, neg_mul, neg_mul, neg_mul 3, neg_mul (3 * Real.exp _),
        ← neg_mul (2 * (k : ℝ)) p, ← neg_mul 2 (k : ℝ), ← sub_eq_add_neg, sub_right_comm] at htot

/-- Uniform exponent bound on `p ∈ (0, 0.05]` for `k ≥ 5` and `c = 1 - 3 * exp(-k)`:
`binaryEntropy p - log 2 + c * log (1 + (1 - 2*p)^k) ≤ -δ_small` for an explicit `δ_small > 0`. -/
private theorem dp08_small_p_exponent_le {k : ℕ} (hk : 5 ≤ k) : ∃ δ : ℝ, 0 < δ ∧ ∀ p : ℝ, 0 < p → p ≤ 1 / 20 →
    binaryEntropy p - Real.log 2 + (1 - 3 * Real.exp (-(k : ℝ))) * Real.log (1 + (1 - 2 * p) ^ k) ≤ -δ := by
  let c : ℝ := 1 - 3 * Real.exp (-(k : ℝ))
  have hk5 : (5 : ℝ) ≤ (k : ℝ) := (Nat.cast_le.mpr hk).trans_eq' (by rw [Nat.cast_ofNat])
  have he_le5 : Real.exp (-(k : ℝ)) ≤ Real.exp (-5) := Real.exp_le_exp.mpr (neg_le_neg hk5); have hc_pos : 0 < c := by
    have hlt : 3 * (68 / 10000 : ℝ) < 1 := by rw [mul_div_assoc']; exact qlt1 (3 * 68) 10000 1
    exact sub_pos.mpr ((mul_le_mul_of_nonneg_left (he_le5.trans dp08_e5_bounds.2) (ofNat_pos_R 3).le).trans_lt hlt)
  have hreduce : ∀ p : ℝ, 0 < p → p ≤ 1 / 20 →
      binaryEntropy p - Real.log 2 + c * Real.log (1 + (1 - 2 * p) ^ k) ≤
        p * (1 - Real.log p) - 3 * Real.exp (-(k : ℝ)) * Real.log 2 -
          (c / 2) * (1 - Real.exp (-2 * (k : ℝ) * p)) := by
    intro p hp0 hp20; have hp1 : p < 1 := hp20.trans_lt (qlt1 1 20 1)
    have hH2 : binaryEntropy p ≤ p * (1 - Real.log p) := by
      unfold binaryEntropy
      have h1 : -((1 - p) * Real.log (1 - p)) ≤ p - p ^ 2 / 2 := neg_mul (1 - p) _ ▸ one_sub_mul_neg_log_le hp0.le hp1
      have h2 := neg_add (p * Real.log p) ((1 - p) * Real.log (1 - p)) ▸ add_le_add le_rfl h1
      have hr : -(p * Real.log p) + (p - p ^ 2 / 2) = p * (1 - Real.log p) - p ^ 2 / 2 := by
        rw [mul_one_sub, sub_eq_add_neg p (p * Real.log p), add_comm p, add_sub_assoc]
      exact (h2.trans hr.le).trans (sub_le_self _ (div_nonneg (sq_nonneg p) zero_lt_two.le))
    have h12p : 0 ≤ 1 - 2 * p :=
      sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hp20 zero_lt_two.le).trans (by rw [mul_one_div]; exact qle1 2 20 1))
    have hu_exp : (1 - 2 * p) ^ k ≤ Real.exp (-2 * (k : ℝ) * p) := by
      have hle := Real.add_one_le_exp (-2 * p); rw [neg_mul, add_comm, ← sub_eq_add_neg] at hle
      have hp := pow_le_pow_left₀ h12p hle k; rw [← Real.exp_nat_mul] at hp; exact hp.trans_eq (congrArg Real.exp (by
        rw [mul_neg, mul_comm (k : ℝ) (2 * p), mul_assoc 2 p (k : ℝ), mul_comm p (k : ℝ),
          ← mul_assoc 2 (k : ℝ) p, ← neg_mul, ← neg_mul]))
    have hlog_bd : Real.log ((1 + (1 - 2 * p) ^ k) / 2) ≤ -(1 - Real.exp (-2 * (k : ℝ) * p)) / 2 := by
      have hl := Real.log_le_sub_one_of_pos
        (div_pos (add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg h12p k)) zero_lt_two)
      have hle : (1 + (1 - 2 * p) ^ k) / 2 - 1 ≤ -(1 - Real.exp (-2 * (k : ℝ) * p)) / 2 := by
        rw [div_sub_one two_ne_zero, add_comm 1 ((1 - 2 * p) ^ k), add_sub_assoc,
          show (1 : ℝ) - 2 = -1 by rw [← one_add_one_eq_two, sub_add_eq_sub_sub, sub_self, zero_sub], ← sub_eq_add_neg]
        exact (div_le_div_iff_of_pos_right zero_lt_two).mpr ((sub_le_sub_right hu_exp 1).trans_eq (neg_sub 1 _).symm)
      exact hl.trans hle
    have hlog_eq : Real.log (1 + (1 - 2 * p) ^ k) = Real.log ((1 + (1 - 2 * p) ^ k) / 2) + Real.log 2 := by
      rw [Real.log_div (add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg h12p k)).ne' two_ne_zero, sub_add_cancel]
    have hcm := mul_le_mul_of_nonneg_left hlog_bd hc_pos.le
    rw [mul_div_assoc', mul_neg, neg_div, mul_div_right_comm] at hcm
    have hcm2 : c * Real.log (1 + (1 - 2 * p) ^ k) ≤ c * Real.log 2 - (c / 2) * (1 - Real.exp (-2 * (k : ℝ) * p)) := by
      rw [hlog_eq, mul_add, add_comm (c * Real.log _), sub_eq_add_neg]; exact add_le_add_right hcm _
    have hc2 : -Real.log 2 + c * Real.log 2 = -(3 * Real.exp (-(k : ℝ)) * Real.log 2) := by
      dsimp only [c]; rw [sub_mul, one_mul, neg_add_eq_sub, sub_sub_cancel_left]
    refine (add_le_add (sub_le_sub_right hH2 (Real.log 2)) hcm2).trans_eq ?_
    rw [sub_eq_add_neg (p * (1 - Real.log p)), sub_eq_add_neg (c * Real.log 2),
      add_assoc (p * (1 - Real.log p)), ← add_assoc (-Real.log 2) (c * Real.log 2), hc2,
      ← add_assoc (p * (1 - Real.log p)), ← sub_eq_add_neg (p * (1 - Real.log p)), ← sub_eq_add_neg]
  have htan : ∀ {a p : ℝ}, 0 < a → 0 < p → p * (1 - Real.log p) ≤ a - p * Real.log a := fun {a p} ha hp => by
    have h2 := mul_le_mul_of_nonneg_left
      ((Real.log_div ha.ne' hp.ne') ▸ Real.log_le_sub_one_of_pos (div_pos ha hp)) hp.le
    rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ hp.ne'] at h2; have h3 := add_le_add_right h2 p
    rw [← add_sub_assoc p a p, add_sub_cancel_left, ← add_sub_assoc, add_comm p (p * Real.log a),
      add_sub_assoc, add_comm (p * Real.log a), ← mul_one_sub] at h3
    exact le_sub_iff_add_le.mpr h3
  have hlog2_ge : (69 / 100 : ℝ) ≤ Real.log 2 := by
    have hb := expUnit_hi_nat 69 100 1995 1000 (nat_pos_of_ble rfl) (nat_pos_of_ble rfl) rfl rfl; push_cast at hb
    exact le_of_lt ((Real.lt_log_iff_exp_lt zero_lt_two).mpr (hb.trans_lt (qlt1 1995 1000 2)))
  rcases Nat.lt_trichotomy k 6 with hk5_lt | rfl | hk6_lt
  · have hk5_eq : k = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp hk5_lt) hk
    subst hk5_eq; obtain ⟨he5_lo, he5_hi⟩ := dp08_e5_bounds; have hc_lo5 : (9796 / 10000 : ℝ) ≤ c :=
      (eq_sub_of_add_eq (by rw [mul_div_assoc', ← add_div, show (9796 : ℝ) + 3 * 68 = 10000 by norm_cast,
        div_self (ofNat_ne0_R 10000)] : (9796 / 10000 : ℝ) + 3 * (68 / 10000) = 1)) ▸
        sub_le_sub_left (mul_le_mul_of_nonneg_left he5_hi (ofNat_pos_R 3).le) 1
    have hseg : ∀ (lo_n lo_d hi_n hi_d q_n q_d : ℕ), 0 < lo_d → 0 < hi_d → 0 < q_d →
        lo_n * hi_d < hi_n * lo_d → dp08_k5_seg_bool lo_n lo_d q_n q_d = true →
        dp08_k5_seg_bool hi_n hi_d q_n q_d = true →
        ∀ p : ℝ, (lo_n : ℝ) / (lo_d : ℝ) ≤ p → p ≤ (hi_n : ℝ) / (hi_d : ℝ) → 0 < p →
          p * (1 - Real.log p) - 3 * Real.exp (-5 : ℝ) * Real.log 2 -
            (c / 2) * (1 - Real.exp (-2 * (5 : ℝ) * p)) ≤ -(1 / 500 : ℝ) := by
      intro lo_n lo_d hi_n hi_d q_n q_d hld hhd hqd hlohi hb_lo hb_hi p hplo hphi hp0
      have hseg_pt : ∀ (xn xd : ℕ), 0 < xd → dp08_k5_seg_bool xn xd q_n q_d = true →
          Real.exp (-((q_n : ℝ) / (q_d : ℝ))) + ((xn : ℝ) / (xd : ℝ)) * ((q_n : ℝ) / (q_d : ℝ)) -
            3 * Real.exp (-5 : ℝ) * Real.log 2 -
            (c / 2) * (1 - Real.exp (-10 * ((xn : ℝ) / (xd : ℝ)))) ≤ -(1 / 500 : ℝ) := fun xn xd hxd hb =>
          (sub_le_sub (sub_le_sub_left (mul_le_mul (mul_le_mul_of_nonneg_left he5_lo (ofNat_pos_R 3).le) hlog2_ge
            (div_nonneg (ofNat_pos_R 69).le (ofNat_pos_R 100).le)
            (mul_nonneg (ofNat_pos_R 3).le (Real.exp_pos _).le)) _)
            (mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right zero_lt_two).mpr hc_lo5)
              (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
                (neg_nonpos.mpr (ofNat_pos_R 10).le) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))))).trans
            (dp08_k5_seg_of_bool xn xd q_n q_d hxd hqd hb)
      have hlo_pt := hseg_pt lo_n lo_d hld hb_lo; have hhi_pt := hseg_pt hi_n hi_d hhd hb_hi
      have htan_q := htan (Real.exp_pos (-((q_n : ℝ) / (q_d : ℝ)))) hp0
      rw [Real.log_exp, mul_neg, sub_neg_eq_add] at htan_q
      have htop : p * (1 - Real.log p) - 3 * Real.exp (-5 : ℝ) * Real.log 2 -
          (c / 2) * (1 - Real.exp (-2 * (5 : ℝ) * p)) ≤
          Real.exp (-((q_n : ℝ) / (q_d : ℝ))) + p * ((q_n : ℝ) / (q_d : ℝ)) -
            3 * Real.exp (-5 : ℝ) * Real.log 2 - (c / 2) * (1 - Real.exp (-10 * p)) := by
        rw [show (-2 : ℝ) * 5 * p = -10 * p by rw [neg_mul, show (2 : ℝ) * 5 = 10 by norm_cast, neg_mul]]
        exact sub_le_sub_right (sub_le_sub_right htan_q _) _
      let lo : ℝ := (lo_n : ℝ) / (lo_d : ℝ); let hi : ℝ := (hi_n : ℝ) / (hi_d : ℝ); let q : ℝ := (q_n : ℝ) / (q_d : ℝ)
      have hden : 0 < hi - lo :=
        sub_pos.mpr ((div_lt_div_iff₀ (nat_pos_R hld) (nat_pos_R hhd)).mpr (by exact_mod_cast hlohi))
      let α := (hi - p) / (hi - lo); let β := (p - lo) / (hi - lo)
      have hα := div_nonneg (sub_nonneg.mpr hphi) hden.le; have hβ := div_nonneg (sub_nonneg.mpr hplo) hden.le
      have hsum1 : α + β = 1 := by dsimp only [α, β]; rw [← add_div, sub_add_sub_cancel, div_self hden.ne']
      have hp_comb : α * lo + β * hi = p := by
        dsimp only [α, β]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, sub_mul, sub_mul, mul_comm lo hi,
          add_comm (hi * lo - p * lo), sub_add_sub_cancel, ← mul_sub p hi lo, mul_div_cancel_right₀ _ hden.ne']
      have hconv : Real.exp (-10 * p) ≤ α * Real.exp (-10 * lo) + β * Real.exp (-10 * hi) := by
        have hlin : α * (-10 * lo) + β * (-10 * hi) = -10 * p := by
          rw [mul_left_comm α (-10), mul_left_comm β (-10), ← mul_add, hp_comb]
        have hc := convexOn_exp.2 (Set.mem_univ (-10 * lo)) (Set.mem_univ (-10 * hi)) hα hβ hsum1
        rwa [smul_eq_mul, smul_eq_mul, hlin] at hc
      have h2 := add_le_add (mul_le_mul_of_nonneg_left hlo_pt hα) (mul_le_mul_of_nonneg_left hhi_pt hβ)
      have h3 : α * (-(1 / 500 : ℝ)) + β * (-(1 / 500 : ℝ)) = -(1 / 500 : ℝ) := by rw [← add_mul, hsum1, one_mul]
      let K : ℝ := Real.exp (-q) - 3 * Real.exp (-5 : ℝ) * Real.log 2 - c / 2
      have hrew : ∀ x : ℝ, Real.exp (-q) + x * q - 3 * Real.exp (-5 : ℝ) * Real.log 2 -
          (c / 2) * (1 - Real.exp (-10 * x)) = K + x * q + (c / 2) * Real.exp (-10 * x) := fun x => by
        dsimp only [K]; rw [mul_one_sub (c / 2)]; simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
      rw [hrew lo, hrew hi, mul_add α, mul_add α, mul_add β, mul_add β] at h2
      have hlin_comb : α * K + α * (lo * q) + α * (c / 2 * Real.exp (-10 * lo)) +
          (β * K + β * (hi * q) + β * (c / 2 * Real.exp (-10 * hi))) =
          K + p * q + (c / 2) * (α * Real.exp (-10 * lo) + β * Real.exp (-10 * hi)) := by
        have hre (a b c d e f : ℝ) : a + b + d + (c + e + f) = (a + c) + (b + e) + (d + f) := by ac_rfl
        rw [hre, ← add_mul α β K, hsum1, one_mul, ← mul_assoc α lo q, ← mul_assoc β hi q,
          ← add_mul (α * lo) (β * hi) q, hp_comb, mul_left_comm α (c / 2), mul_left_comm β (c / 2), ← mul_add (c / 2)]
      have hm := mul_le_mul_of_nonneg_left hconv (div_nonneg hc_pos.le zero_lt_two.le)
      refine htop.trans ?_; rw [hrew p]; exact (add_le_add le_rfl hm).trans ((hlin_comb ▸ h2).trans_eq h3)
    refine ⟨1 / 500, one_div_pos.mpr (ofNat_pos_R 500), fun p hp0 hp20 => (hreduce p hp0 hp20).trans ?_⟩
    rcases le_or_gt p (3 / 200 : ℝ) with hp1 | hp1
    · exact hseg 0 1 3 200 47 10 Nat.zero_lt_one (nat_pos_of_ble rfl) (Nat.zero_lt_succ 9) (Nat.zero_lt_succ 2)
        rfl rfl p (by rw [Nat.cast_zero, zero_div]; exact hp0.le) (by push_cast; exact hp1) hp0
    · rcases le_or_gt p (3 / 100 : ℝ) with hp2 | hp2
      · exact hseg 3 200 3 100 77 20 (nat_pos_of_ble rfl) (nat_pos_of_ble rfl) (nat_pos_of_ble rfl)
          (Nat.ble_eq.mp rfl) rfl rfl p (by push_cast; exact hp1.le) (by push_cast; exact hp2) hp0
      · exact hseg 3 100 1 20 13 4 (nat_pos_of_ble rfl) (nat_pos_of_ble rfl) (Nat.zero_lt_succ 3)
          (Nat.ble_eq.mp rfl) rfl rfl p (by push_cast; exact hp2.le) (by push_cast; exact hp20) hp0
  · obtain ⟨he6_lo, he6_hi⟩ := dp08_e6_bounds; have hc_lo6 : (992 / 1000 : ℝ) ≤ c := by
      have heq : (99250 / 100000 : ℝ) = 1 - 3 * (250 / 100000 : ℝ) := eq_sub_of_add_eq (by
        rw [mul_div_assoc', ← add_div, show (99250 : ℝ) + 3 * 250 = 100000 by norm_cast, div_self (ofNat_ne0_R 100000)])
      exact (qle 992 1000 99250 100000).trans
        (heq ▸ sub_le_sub_left (mul_le_mul_of_nonneg_left he6_hi (ofNat_pos_R 3).le) 1)
    have hc_lo6_half : (992 / 2000 : ℝ) ≤ c / 2 := (div_le_div_iff_of_pos_right zero_lt_two).mpr hc_lo6 |>.trans_eq'
      (by rw [div_div]; exact congrArg _ (by norm_cast))
    have hm6 : 3 * (247 / 100000 : ℝ) * (69 / 100) ≤ 3 * Real.exp (-6 : ℝ) * Real.log 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left he6_lo (ofNat_pos_R 3).le) hlog2_ge
        (div_nonneg (ofNat_pos_R 69).le (ofNat_pos_R 100).le) (mul_nonneg (ofNat_pos_R 3).le (Real.exp_pos _).le)
    obtain ⟨hq111, he12, hq41, he30, hq33⟩ := dp08_k6_aux_exps
    refine ⟨1 / 2000, one_div_pos.mpr (ofNat_pos_R 2000), fun p hp0 hp20 => (hreduce p hp0 hp20).trans ?_⟩
    rw [Nat.cast_ofNat, show (-2 : ℝ) * 6 * p = -12 * p by rw [neg_mul, show (2 : ℝ) * 6 = 12 by norm_cast, neg_mul]]
    rcases le_or_gt p (1 / 100 : ℝ) with hp1 | hp1
    · have htan_q := htan (Real.exp_pos (-(111 / 20 : ℝ))) hp0; rw [Real.log_exp, mul_neg, sub_neg_eq_add] at htan_q
      have h12 := exp_neg_le_quad (mul_nonneg (ofNat_pos_R 12).le hp0.le); rw [← neg_mul] at h12
      rw [show (12 * p) ^ 2 / 2 = 72 * p ^ 2 by
        rw [mul_pow, show (12 : ℝ) ^ 2 = 144 by norm_cast, mul_div_right_comm,
          show (144 : ℝ) / 2 = 72 from (div_eq_iff two_ne_zero).mpr (by norm_cast)]] at h12
      have h1e_lb : ((12 : ℝ) - 72 / 100) * p ≤ 1 - Real.exp (-12 * p) := by
        have hs := sub_le_sub_left h12 1; rw [sub_add_eq_sub_sub, sub_sub_cancel] at hs
        have h72 : 72 * p ^ 2 ≤ (72 / 100 : ℝ) * p :=
          (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hp1 hp0.le).trans_eq' (sq p).symm)
            (ofNat_pos_R 72).le).trans_eq (by rw [← mul_assoc, mul_one_div])
        exact (by rw [sub_mul]; exact sub_le_sub_left h72 (12 * p) : ((12 : ℝ) - 72 / 100) * p ≤ _).trans hs
      have h1e := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (ofNat_pos_R 12).le) hp0.le))
      have hconst : (39 / 10000 : ℝ) - 3 * (247 / 100000 : ℝ) * (69 / 100) ≤ -(1 / 2000 : ℝ) := by
        rw [mul_div_assoc' (3 : ℝ), div_mul_div_comm]; simpa only [Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] using
          nat_div_sub_le_neg 39 10000 (3 * 247 * 69) (100000 * 100) 1 2000
            (nat_pos_of_ble rfl) (nat_pos_of_ble rfl) (nat_pos_of_ble rfl) rfl
      have hslope : (111 / 20 : ℝ) ≤ (992 / 2000 : ℝ) * ((12 : ℝ) - 72 / 100) := by
        have hadd12 : (1128 / 100 : ℝ) + 72 / 100 = 12 := by
          rw [← add_div, show (1128 : ℝ) + 72 = 1200 by norm_cast]; exact qeq1 1200 100 12
        rw [(eq_sub_of_add_eq hadd12).symm, div_mul_div_comm]; exact qle 111 20 (992 * 1128) (2000 * 100)
      have hm2 := (mul_le_mul_of_nonneg_left h1e_lb (div_nonneg (ofNat_pos_R 992).le (ofNat_pos_R 2000).le)).trans
        (mul_le_mul_of_nonneg_right hc_lo6_half h1e)
      have hlin_p : p * (111 / 20 : ℝ) - (992 / 2000 : ℝ) * (((12 : ℝ) - 72 / 100) * p) ≤ 0 := by
        rw [mul_comm p (111 / 20 : ℝ), ← mul_assoc (992 / 2000 : ℝ) _ p, ← sub_mul]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hslope) hp0.le
      refine (sub_le_sub (sub_le_sub (htan_q.trans (add_le_add hq111 le_rfl)) hm6) hm2).trans ?_
      rw [add_sub_right_comm (39 / 10000 : ℝ) (p * (111 / 20 : ℝ)), add_sub_assoc]
      exact (add_le_add hconst hlin_p).trans_eq (add_zero _)
    · have hk6_seg : ∀ (lo_n lo_d hi_n hi_d q_n q_d elo_n elo_d eq_n eq_d dnum dden : ℕ),
          0 < lo_d → 0 < hi_d → 0 < q_d → 0 < elo_d → 0 < eq_d → 0 < dden →
          elo_n ≤ elo_d → lo_n * hi_d ≤ hi_n * lo_d →
          (lo_n : ℝ) / (lo_d : ℝ) ≤ p → p ≤ (hi_n : ℝ) / (hi_d : ℝ) →
          Real.exp (-12 * ((lo_n : ℝ) / (lo_d : ℝ))) ≤ (elo_n : ℝ) / (elo_d : ℝ) →
          Real.exp (-((q_n : ℝ) / (q_d : ℝ))) ≤ (eq_n : ℝ) / (eq_d : ℝ) →
          72 * (hi_n * lo_d - lo_n * hi_d) * dden + dnum * (hi_d * lo_d) = 12 * (hi_d * lo_d) * dden →
          Nat.ble (q_n * (2000 * elo_d * dden)) (992 * elo_n * dnum * q_d) = true →
          Nat.ble (((eq_n * (lo_d * q_d) + lo_n * q_n * eq_d) * 2000 + 1 * (eq_d * lo_d * q_d)) *
              (10000000 * 2000 * elo_d))
            ((3 * 247 * 69 * (2000 * elo_d) + 992 * (elo_d - elo_n) * 10000000) * (eq_d * lo_d * q_d * 2000)) = true →
          p * (1 - Real.log p) - 3 * Real.exp (-6 : ℝ) * Real.log 2 -
            (c / 2) * (1 - Real.exp (-12 * p)) ≤ -(1 / 2000 : ℝ) := by
        intro lo_n lo_d hi_n hi_d q_n q_d elo_n elo_d eq_n eq_d dnum dden
          hld hhd hqd held heqd hdd helo_le hlohi hplo hphi helo heq hd_nat hbsl hbc
        let lo : ℝ := (lo_n : ℝ) / (lo_d : ℝ); let hi : ℝ := (hi_n : ℝ) / (hi_d : ℝ)
        let q : ℝ := (q_n : ℝ) / (q_d : ℝ); let elo : ℝ := (elo_n : ℝ) / (elo_d : ℝ)
        let eqv : ℝ := (eq_n : ℝ) / (eq_d : ℝ); have hd_eq : 12 - 72 * (hi - lo) = (dnum : ℝ) / (dden : ℝ) := by
          dsimp only [hi, lo]; rw [div_sub_div _ _ (nat_ne0_R hhd) (nat_ne0_R hld), mul_div_assoc',
            ← mul_div_cancel_right₀ (12 : ℝ) (mul_ne_zero (nat_ne0_R hhd) (nat_ne0_R hld)), div_sub_div_same]
          refine (div_eq_div_iff (mul_ne_zero (nat_ne0_R hhd) (nat_ne0_R hld)) (nat_ne0_R hdd)).mpr ?_
          have hR := congrArg (Nat.cast : ℕ → ℝ) hd_nat
          push_cast [Nat.cast_sub hlohi] at hR; rw [mul_comm (lo_n : ℝ) (hi_d : ℝ), add_comm] at hR
          rw [sub_mul]; exact (eq_sub_of_add_eq hR).symm
        have hq_diff := exp_neg_le_quad (mul_nonneg (ofNat_pos_R 12).le (sub_nonneg.mpr hplo))
        rw [← neg_mul] at hq_diff
        have hmul_e : Real.exp (-12 * p) = Real.exp (-12 * lo) * Real.exp (-12 * (p - lo)) := by
          rw [← Real.exp_add]; congr 1; rw [mul_sub (-12 : ℝ), add_sub_cancel]
        have h72 : (12 * (p - lo)) ^ 2 / 2 ≤ 72 * (hi - lo) * (p - lo) := by
          rw [mul_pow, show (12 : ℝ) ^ 2 = 144 by norm_cast, mul_div_right_comm, show (144 : ℝ) / 2 = 72 from
            (div_eq_iff two_ne_zero).mpr (by norm_cast), sq (p - lo), ← mul_assoc 72]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hphi lo)
            (ofNat_pos_R 72).le) (sub_nonneg.mpr hplo)
        have hbd_e : Real.exp (-12 * p) ≤ elo * (1 - (dnum : ℝ) / (dden : ℝ) * (p - lo)) := by
          have hs_e : Real.exp (-12 * (p - lo)) ≤ 1 - (dnum : ℝ) / (dden : ℝ) * (p - lo) :=
            (hq_diff.trans (add_le_add_right h72 _)).trans_eq (by
              have hlin : 1 - 12 * (p - lo) + 72 * (hi - lo) * (p - lo) = 1 - (12 - 72 * (hi - lo)) * (p - lo) := by
                rw [sub_mul, mul_assoc 72]; simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
              exact hlin.trans (by rw [hd_eq]))
          rw [hmul_e]
          exact mul_le_mul helo hs_e (Real.exp_pos _).le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        have hm2 := (mul_le_mul_of_nonneg_left (sub_le_sub_left hbd_e 1)
          (div_nonneg (ofNat_pos_R 992).le (ofNat_pos_R 2000).le)).trans (mul_le_mul_of_nonneg_right hc_lo6_half
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (ofNat_pos_R 12).le) hp0.le))))
        have htan_q := htan (Real.exp_pos (-q)) hp0; rw [Real.log_exp, mul_neg, sub_neg_eq_add] at htan_q
        have htop := sub_le_sub (sub_le_sub (htan_q.trans (add_le_add heq le_rfl)) hm6) hm2
        have hpl : p * q = lo * q + q * (p - lo) := by rw [mul_sub q p lo, mul_comm q p, mul_comm q lo, add_sub_cancel]
        have hme : (992 / 2000 : ℝ) * (1 - elo * (1 - (dnum : ℝ) / (dden : ℝ) * (p - lo))) =
            (992 / 2000 : ℝ) * (1 - elo) + (992 / 2000 : ℝ) * elo * ((dnum : ℝ) / (dden : ℝ)) * (p - lo) := by
          rw [mul_one_sub elo, sub_sub_eq_add_sub, add_sub_right_comm 1 _ elo,
            mul_add (992 / 2000 : ℝ) (1 - elo), ← mul_assoc (elo : ℝ), ← mul_assoc (992 / 2000 : ℝ), ← mul_assoc]
        have hbc' : eqv + lo * q - 3 * (247 / 100000 : ℝ) * (69 / 100) - (992 / 2000 : ℝ) * (1 - elo) ≤
            -(1 / 2000 : ℝ) := by
          have hl1 : eqv + lo * q =
              ((eq_n * (lo_d * q_d) + lo_n * q_n * eq_d : ℕ) : ℝ) / ((eq_d * lo_d * q_d : ℕ) : ℝ) := by
            dsimp only [eqv, lo, q]
            rw [div_mul_div_comm, div_add_div _ _ (nat_ne0_R heqd) (mul_ne_zero (nat_ne0_R hld) (nat_ne0_R hqd)),
              mul_comm (eq_d : ℝ) ((lo_n : ℝ) * q_n), ← mul_assoc (eq_d : ℝ) (lo_d : ℝ) (q_d : ℝ)]; push_cast; rfl
          have hr1 : 3 * (247 / 100000 : ℝ) * (69 / 100) + (992 / 2000 : ℝ) * (1 - elo) =
              ((3 * 247 * 69 * (2000 * elo_d) + 992 * (elo_d - elo_n) * 10000000 : ℕ) : ℝ) /
                ((10000000 * 2000 * elo_d : ℕ) : ℝ) := by
            dsimp only [elo]; rw [one_sub_div (nat_ne0_R held), mul_div_assoc' (3 : ℝ), div_mul_div_comm,
              div_mul_div_comm, div_add_div _ _ (mul_ne_zero (ofNat_ne0_R 100000) (ofNat_ne0_R 100))
                (mul_ne_zero (ofNat_ne0_R 2000) (nat_ne0_R held)),
              show (100000 : ℝ) * 100 = 10000000 by norm_cast, mul_comm (10000000 : ℝ) (992 * _),
              ← mul_assoc (10000000 : ℝ) 2000 (elo_d : ℝ)]
            push_cast [Nat.cast_sub helo_le]
            rw [show (3 : ℝ) * 247 * 69 = 51129 by norm_cast, show (10000000 : ℝ) * 2000 = 20000000000 by norm_cast]
          rw [sub_sub, hl1, hr1]; exact (nat_div_sub_le_neg _ _ _ _ 1 2000 (Nat.mul_pos (Nat.mul_pos heqd hld) hqd)
            (Nat.mul_pos (nat_pos_of_ble rfl) held) (nat_pos_of_ble rfl) hbc).trans_eq (by norm_cast)
        have hslp : (q - (992 / 2000 : ℝ) * elo * ((dnum : ℝ) / (dden : ℝ))) * (p - lo) ≤ 0 := by
          have hs := nat_div_le_R q_n q_d (992 * elo_n * dnum) (2000 * elo_d * dden) hqd
            (Nat.mul_pos (Nat.mul_pos (nat_pos_of_ble rfl) held) hdd) hbsl
          push_cast at hs; exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hs.trans_eq (by
            dsimp only [elo]; rw [div_mul_div_comm, div_mul_div_comm]))) (sub_nonneg.mpr hplo)
        have heq_f : eqv + (lo * q + q * (p - lo)) - 3 * (247 / 100000 : ℝ) * (69 / 100) -
            ((992 / 2000 : ℝ) * (1 - elo) + (992 / 2000 : ℝ) * elo * ((dnum : ℝ) / (dden : ℝ)) * (p - lo)) =
            (eqv + lo * q - 3 * (247 / 100000 : ℝ) * (69 / 100) - (992 / 2000 : ℝ) * (1 - elo)) +
              (q - (992 / 2000 : ℝ) * elo * ((dnum : ℝ) / (dden : ℝ))) * (p - lo) := by
          rw [← add_assoc eqv (lo * q), ← sub_sub (eqv + lo * q + q * (p - lo) - _),
            add_sub_right_comm (eqv + lo * q) (q * (p - lo)), add_sub_right_comm (eqv + lo * q - _) (q * (p - lo)),
            add_sub_assoc, ← sub_mul]
        rw [hpl, hme] at htop; exact htop.trans (heq_f.le.trans ((add_le_add hbc' hslp).trans_eq (add_zero _)))
      rcases le_or_gt p (1 / 40 : ℝ) with hp2 | hp2
      · exact hk6_seg 1 100 1 40 41 10 887 1000 166 10000 2184 200 (nat_pos_of_ble rfl) (nat_pos_of_ble rfl)
          (Nat.zero_lt_succ 9) (nat_pos_of_ble rfl) (nat_pos_of_ble rfl) (nat_pos_of_ble rfl) (Nat.ble_eq.mp rfl)
          (Nat.ble_eq.mp rfl) (by push_cast; exact hp1.le) (by push_cast; exact hp2)
          (by exact_mod_cast he12) (by exact_mod_cast hq41) rfl rfl rfl
      · exact hk6_seg 1 40 1 20 33 10 741 1000 370 10000 102 10 (nat_pos_of_ble rfl) (nat_pos_of_ble rfl)
          (Nat.zero_lt_succ 9) (nat_pos_of_ble rfl) (nat_pos_of_ble rfl) (Nat.zero_lt_succ 9) (Nat.ble_eq.mp rfl)
          (Nat.ble_eq.mp rfl) (by push_cast; exact hp2.le) (by push_cast; exact hp20)
          (by exact_mod_cast he30) (by exact_mod_cast hq33) rfl rfl rfl
  · refine ⟨Real.exp (-(k : ℝ)) / 20, div_pos (Real.exp_pos _) (ofNat_pos_R 20), fun p hp0 hp20 =>
      (hreduce p hp0 hp20).trans ((dp08_small_p_k7 hk6_lt hp0 hp20 (fun {a} ha => htan ha hp0) hlog2_ge
        fun _ => exp_neg_le_quad).trans_eq (neg_div _ _))⟩
/-- Uniform exponent bound on `p ∈ [1 / 20, 1 / 2]` for `k ≥ 5`:
`binaryEntropy p - log 2 + log (1 + (1 - 2*p)^k) ≤ -(1 - 2*p)^2 / 200`. -/
private theorem dp08_mid_p_exponent_le {k : ℕ} (hk : 5 ≤ k) {p : ℝ}
    (hp_lo : 1 / 20 ≤ p) (hp_hi : p ≤ 1 / 2) :
    binaryEntropy p - Real.log 2 + Real.log (1 + (1 - 2 * p) ^ k) ≤ -(1 - 2 * p) ^ 2 / 200 := by
  let u : ℝ := 1 - 2 * p; have hu0 : 0 ≤ u := sub_nonneg.mpr (by
    have h1 := mul_le_mul_of_nonneg_left hp_hi zero_lt_two.le; rwa [mul_one_div_cancel two_ne_zero] at h1)
  have hu9 : u ≤ 9 / 10 := by
    have h1 := sub_le_sub_left (mul_le_mul_of_nonneg_left hp_lo zero_lt_two.le) 1
    rw [mul_one_div, one_sub_div (ofNat_ne0_R 20),
      show (20 : ℝ) - 2 = 18 by rw [← show (18 : ℝ) + 2 = 20 by norm_cast, add_sub_cancel_right]] at h1
    exact h1.trans (le_of_eq (qeq 18 20 9 10))
  have hu1 : u < 1 := hu9.trans_lt (qlt1 9 10 1)
  have hp_eq : p = (1 - u) / 2 := by dsimp only [u]; rw [sub_sub_cancel, mul_div_cancel_left₀ _ two_ne_zero]
  have hpoly_der : ∀ y : ℝ, HasDerivAt (fun s : ℝ => s - s ^ 2 / 2 + s ^ 3 / 3) (1 - y + y ^ 2) y := fun y =>
    hasDerivAt_congr_deriv (((hasDerivAt_id' y).fun_sub ((hasDerivAt_pow 2 y).div_const 2)).fun_add
      ((hasDerivAt_pow 3 y).div_const 3)) (by
      rw [Nat.cast_ofNat, pow_one, mul_div_cancel_left₀ _ two_ne_zero, Nat.cast_ofNat,
        mul_div_cancel_left₀ _ (ofNat_ne0_R 3)])
  have hlog_cubic : ∀ y : ℝ, 0 ≤ y → Real.log (1 + y) ≤ y - y ^ 2 / 2 + y ^ 3 / 3 := by
    intro y hy; let g : ℝ → ℝ := fun s => s - s ^ 2 / 2 + s ^ 3 / 3 - Real.log (1 + s)
    have hg_der : ∀ s : ℝ, 0 ≤ s → HasDerivAt g (s ^ 3 / (1 + s)) s := fun s hs => by
      have h1s := (add_pos_of_pos_of_nonneg zero_lt_one hs).ne'
      have h2 := hasDerivAt_congr_deriv (((hasDerivAt_const s (1 : ℝ)).fun_add (hasDerivAt_id' s)).log h1s)
        (by rw [zero_add, one_div])
      refine hasDerivAt_congr_deriv ((hpoly_der s).fun_sub h2) ?_
      rw [← mul_div_cancel_right₀ (1 - s + s ^ 2) h1s, ← one_div, div_sub_div_same]; congr 1
      rw [mul_add, mul_one, add_mul, sub_mul, one_mul, ← sq s, ← pow_succ s 2]; simp only [sub_eq_add_neg]
      rw [show 1 + -s + s ^ 2 + (s + -s ^ 2 + s ^ 3) + -1 =
          (1 + -1) + (s + -s) + (s ^ 2 + -s ^ 2) + s ^ 3 by ac_rfl,
        add_neg_cancel, add_neg_cancel, add_neg_cancel, zero_add, zero_add, zero_add]
    have hm := mono_deriv (convex_Ici 0) hg_der fun s hs => by
      rw [interior_Ici] at hs
      exact div_nonneg (pow_nonneg hs.le 3) (add_pos_of_pos_of_nonneg zero_lt_one hs.le).le
    have hge := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
    simpa only [g, zero_pow two_ne_zero, zero_pow (Nat.succ_ne_zero 2), zero_div, sub_self,
      add_zero, Real.log_one, sub_nonneg] using hge
  have hcubic_mono : MonotoneOn (fun y : ℝ => y - y ^ 2 / 2 + y ^ 3 / 3) (Set.Icc 0 1) :=
    mono_deriv (convex_Icc 0 1) (fun y _ => hpoly_der y) fun y hy => by
      rw [interior_Icc] at hy; exact add_nonneg (sub_nonneg.mpr hy.2.le) (sq_nonneg y)
  have hlog_u := (hlog_cubic (u ^ k) (pow_nonneg hu0 k)).trans
    (hcubic_mono ⟨pow_nonneg hu0 k, pow_le_one₀ hu0 hu1.le⟩ ⟨pow_nonneg hu0 5, pow_le_one₀ hu0 hu1.le⟩
      (pow_le_pow_of_le_one hu0 hu1.le hk))
  have hpoly_neg : -(u ^ 2 / 2 + u ^ 4 / 12 + u ^ 6 / 30 + u ^ 8 / 56 + u ^ 10 / 90) +
      (u ^ 5 - (u ^ 5) ^ 2 / 2 + (u ^ 5) ^ 3 / 3) ≤ -u ^ 2 / 200 := by
    let Q : ℝ → ℝ := fun t => -99 / 200 - t ^ 2 / 12 - t ^ 4 / 30 - t ^ 6 / 56 - t ^ 8 / 90 +
      t ^ 3 - t ^ 8 / 2 + t ^ 13 / 3
    have hfac : -(u ^ 2 / 2 + u ^ 4 / 12 + u ^ 6 / 30 + u ^ 8 / 56 + u ^ 10 / 90) +
        (u ^ 5 - (u ^ 5) ^ 2 / 2 + (u ^ 5) ^ 3 / 3) - (-u ^ 2 / 200) = u ^ 2 * Q u := by
      have h99 : (1 / 200 : ℝ) - 1 / 2 = -99 / 200 := by
        have h1 : (99 / 200 : ℝ) + 1 / 200 = 1 / 2 := by
          rw [← add_div, show (99 : ℝ) + 1 = 100 by norm_cast]; exact qeq 100 200 1 2
        rw [← h1, sub_add_cancel_right, neg_div]
      have hu99 : u ^ 2 * (-99 : ℝ) / 200 = -(u ^ 2 / 2) + u ^ 2 / 200 := by
        rw [mul_div_assoc, ← h99, mul_sub, mul_one_div, mul_one_div, sub_eq_add_neg, add_comm]
      dsimp only [Q]; simp only [mul_add, mul_sub, ← mul_div_assoc (u ^ 2), ← pow_mul, ← pow_add]
      rw [hu99, show 2 + 2 = 4 from rfl, show 2 + 4 = 6 from rfl, show 2 + 6 = 8 from rfl,
        show 2 + 8 = 10 from rfl, show 2 + 3 = 5 from rfl, show 2 + 13 = 15 from rfl,
        show 5 * 2 = 10 from rfl, show 5 * 3 = 15 from rfl, neg_div]
      have hac (a b c d e f g h i : ℝ) :
          -(a + b + c + d + e) + (f - g + h) - -i = -a + i - b - c - d - e + f - g + h := by
        simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
      exact hac _ _ _ _ _ _ _ _ _
    have hQ : Q u ≤ 0 := by
      rcases le_or_gt u (3 / 4 : ℝ) with hu34 | hu34
      · have hu3 : u ^ 3 ≤ 27 / 64 := (pow_le_pow_left₀ hu0 hu34 3).trans_eq (by rw [div_pow]; congr 1 <;> norm_cast)
        have htail : u ^ 13 / 3 ≤ u ^ 8 / 2 := by
          have h13 : u ^ 13 ≤ u ^ 8 := (show u ^ 13 = u ^ 8 * u ^ 5 by rw [← pow_add]).symm ▸
            mul_le_of_le_one_right (pow_nonneg hu0 8) (pow_le_one₀ hu0 hu1.le)
          rw [div_eq_mul_one_div (u ^ 13), div_eq_mul_one_div (u ^ 8)]
          exact mul_le_mul h13 (qle 1 3 1 2) (one_div_nonneg.mpr (ofNat_pos_R 3).le) (pow_nonneg hu0 8)
        have hc0 : (-99 : ℝ) / 200 + u ^ 3 ≤ 0 :=
          (add_le_add le_rfl hu3).trans (by rw [neg_div, ← sub_eq_neg_add, sub_nonpos]; exact qle 27 64 99 200)
        have hsum1 : -99 / 200 - u ^ 2 / 12 - u ^ 4 / 30 - u ^ 6 / 56 - u ^ 8 / 90 ≤ -99 / 200 :=
          (sub_le_self _ (div_nonneg (pow_nonneg hu0 8) (ofNat_pos_R 90).le)).trans
            (sub_le_self _ (div_nonneg (pow_nonneg hu0 6) (ofNat_pos_R 56).le)) |>.trans
            (sub_le_self _ (div_nonneg (pow_nonneg hu0 4) (ofNat_pos_R 30).le)) |>.trans
            (sub_le_self _ (div_nonneg (pow_nonneg hu0 2) (ofNat_pos_R 12).le))
        have hQeq : Q u = (-99 / 200 - u ^ 2 / 12 - u ^ 4 / 30 - u ^ 6 / 56 - u ^ 8 / 90) +
            u ^ 3 + (u ^ 13 / 3 - u ^ 8 / 2) := by dsimp only [Q]; simp only [sub_eq_add_neg]; ac_rfl
        rw [hQeq]
        exact (add_le_add (add_le_add hsum1 le_rfl) (sub_nonpos.mpr htail)).trans (by rw [add_zero]; exact hc0)
      · have hQ_der : ∀ t : ℝ, HasDerivAt Q ((9 * t ^ 2 + 13 * t ^ 12) / 3 -
            (210 * t + 168 * t ^ 3 + 135 * t ^ 5 + 5152 * t ^ 7) / 1260) t := fun t => by
          have hd := (((((((hasDerivAt_const t (-99 / 200 : ℝ)).fun_sub
            ((hasDerivAt_pow 2 t).div_const 12)).fun_sub ((hasDerivAt_pow 4 t).div_const 30)).fun_sub
            ((hasDerivAt_pow 6 t).div_const 56)).fun_sub ((hasDerivAt_pow 8 t).div_const 90)).fun_add
            (hasDerivAt_pow 3 t)).fun_sub ((hasDerivAt_pow 8 t).div_const 2)).fun_add
            ((hasDerivAt_pow 13 t).div_const 3)
          refine hasDerivAt_congr_deriv hd ?_; simp only [zero_sub, Nat.cast_ofNat]
          rw [show 2 - 1 = 1 from rfl, show 4 - 1 = 3 from rfl, show 6 - 1 = 5 from rfl,
            show 8 - 1 = 7 from rfl, show 3 - 1 = 2 from rfl, show 13 - 1 = 12 from rfl, pow_one]
          have hs1260 : ∀ (a b c : ℕ) (x aR bR : ℝ), 0 < b → a * 1260 = c * b →
              (a : ℝ) = aR → (b : ℝ) = bR → aR * x / bR = (c : ℝ) * x / 1260 := fun a b c x aR bR hb he ha hbR => by
            rw [← ha, ← hbR, mul_div_right_comm, mul_div_right_comm (c : ℝ)]; exact congrArg (· * x)
              (by simpa only [Nat.cast_ofNat] using nat_div_eq_R a b c 1260 hb (nat_pos_of_ble rfl) he)
          have h5152 : (8 : ℝ) * t ^ 7 / 90 + (8 : ℝ) * t ^ 7 / 2 = 5152 * t ^ 7 / 1260 := by
            rw [hs1260 8 90 112 (t ^ 7) 8 90 (nat_pos_of_ble rfl) rfl Nat.cast_ofNat Nat.cast_ofNat,
              hs1260 8 2 5040 (t ^ 7) 8 2 zero_lt_two rfl Nat.cast_ofNat Nat.cast_ofNat,
              ← add_div, ← add_mul, Nat.cast_ofNat, Nat.cast_ofNat, show (112 : ℝ) + 5040 = 5152 by norm_cast]
          rw [hs1260 2 12 210 t 2 12 (nat_pos_of_ble rfl) rfl Nat.cast_ofNat Nat.cast_ofNat,
            hs1260 4 30 168 (t ^ 3) 4 30 (nat_pos_of_ble rfl) rfl Nat.cast_ofNat Nat.cast_ofNat,
            hs1260 6 56 135 (t ^ 5) 6 56 (nat_pos_of_ble rfl) rfl Nat.cast_ofNat Nat.cast_ofNat,
            show (3 : ℝ) * t ^ 2 = 9 * t ^ 2 / 3 by
              rw [mul_div_right_comm (9 : ℝ)]; exact congrArg (· * t ^ 2) (qeq1 9 3 3).symm,
            add_div (9 * t ^ 2) (13 * t ^ 12) 3, add_div _ (5152 * t ^ 7) 1260,
            add_div _ (135 * t ^ 5) 1260, add_div _ (168 * t ^ 3) 1260,
            add_sub_right_comm _ (9 * t ^ 2 / 3) (8 * t ^ 7 / 2), sub_sub _ (8 * t ^ 7 / 90) (8 * t ^ 7 / 2), h5152]
          have hre (a b c d e f : ℝ) : -a - b - c - d + e + f = (e + f) - (a + b + c + d) := by
            simp only [sub_eq_add_neg, neg_add]; ac_rfl
          simp only [Nat.cast_ofNat]; exact hre _ _ _ _ _ _
        have hQp_box : ∀ (an ad bn bd : ℕ), 0 < ad → 0 < bd →
            Nat.ble ((210 * bn * bd ^ 6 + 168 * bn ^ 3 * bd ^ 4 + 135 * bn ^ 5 * bd ^ 2 + 5152 * bn ^ 7) *
                (3 * ad ^ 12)) ((9 * an ^ 2 * ad ^ 10 + 13 * an ^ 12) * (1260 * bd ^ 7)) = true →
            MonotoneOn Q (Set.Icc ((an : ℝ) / (ad : ℝ)) ((bn : ℝ) / (bd : ℝ))) := fun an ad bn bd had hbd hc =>
          mono_deriv (convex_Icc _ _) (fun t _ => hQ_der t) fun t ht => by
            rw [interior_Icc] at ht; rw [sub_nonneg]
            have ha0 : (0 : ℝ) ≤ (an : ℝ) / (ad : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            have ht0 := ha0.trans ht.1.le; have hlo := (div_le_div_iff_of_pos_right (ofNat_pos_R 3)).mpr (add_le_add
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0 ht.1.le 2) (ofNat_pos_R 9).le)
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0 ht.1.le 12) (ofNat_pos_R 13).le))
            have hhi := (div_le_div_iff_of_pos_right (ofNat_pos_R 1260)).mpr (add_le_add (add_le_add (add_le_add
              (mul_le_mul_of_nonneg_left ht.2.le (ofNat_pos_R 210).le)
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 ht.2.le 3) (ofNat_pos_R 168).le))
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 ht.2.le 5) (ofNat_pos_R 135).le))
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 ht.2.le 7) (ofNat_pos_R 5152).le))
            have had0 := nat_ne0_R had; have hbd0 := nat_ne0_R hbd
            have hlo_eq : ((9 * an ^ 2 * ad ^ 10 + 13 * an ^ 12 : ℕ) : ℝ) / ((3 * ad ^ 12 : ℕ) : ℝ) =
                (9 * ((an : ℝ) / (ad : ℝ)) ^ 2 + 13 * ((an : ℝ) / (ad : ℝ)) ^ 12) / 3 := by
              push_cast; rw [div_pow, div_pow, mul_div_assoc' (9 : ℝ), mul_div_assoc' (13 : ℝ),
                ← mul_div_mul_right ((9 : ℝ) * (an : ℝ) ^ 2) ((ad : ℝ) ^ 2) (pow_ne_zero 10 had0),
                ← pow_add (ad : ℝ) 2 10, ← add_div, div_div, mul_comm ((ad : ℝ) ^ 12) 3]
            have hhi_eq : ((210 * bn * bd ^ 6 + 168 * bn ^ 3 * bd ^ 4 + 135 * bn ^ 5 * bd ^ 2 +
                  5152 * bn ^ 7 : ℕ) : ℝ) / ((1260 * bd ^ 7 : ℕ) : ℝ) =
                (210 * ((bn : ℝ) / (bd : ℝ)) + 168 * ((bn : ℝ) / (bd : ℝ)) ^ 3 +
                  135 * ((bn : ℝ) / (bd : ℝ)) ^ 5 + 5152 * ((bn : ℝ) / (bd : ℝ)) ^ 7) / 1260 := by
              push_cast; rw [div_pow, div_pow, div_pow, mul_div_assoc' (210 : ℝ), mul_div_assoc' (168 : ℝ),
                mul_div_assoc' (135 : ℝ), mul_div_assoc' (5152 : ℝ),
                ← mul_div_mul_right ((210 : ℝ) * (bn : ℝ)) (bd : ℝ) (pow_ne_zero 6 hbd0),
                ← mul_div_mul_right ((168 : ℝ) * (bn : ℝ) ^ 3) ((bd : ℝ) ^ 3) (pow_ne_zero 4 hbd0),
                ← mul_div_mul_right ((135 : ℝ) * (bn : ℝ) ^ 5) ((bd : ℝ) ^ 5) (pow_ne_zero 2 hbd0),
                ← pow_succ' (bd : ℝ) 6, ← pow_add (bd : ℝ) 3 4, ← pow_add (bd : ℝ) 5 2,
                ← add_div, ← add_div, ← add_div, div_div, mul_comm ((bd : ℝ) ^ 7) 1260]
            have hrat := nat_div_le_R _ _ _ _ (Nat.mul_pos (nat_pos_of_ble rfl) (Nat.pow_pos hbd))
              (Nat.mul_pos (Nat.zero_lt_succ 2) (Nat.pow_pos had)) hc
            rw [hlo_eq, hhi_eq] at hrat; exact hhi.trans (hrat.trans hlo)
        have hm1 : MonotoneOn Q (Set.Icc (3 / 4 : ℝ) (83 / 100)) := by
          simpa only [Nat.cast_ofNat] using hQp_box 3 4 83 100 (Nat.zero_lt_succ 3) (nat_pos_of_ble rfl) rfl
        have hm2 : MonotoneOn Q (Set.Icc (83 / 100 : ℝ) (9 / 10)) := by
          simpa only [Nat.cast_ofNat] using hQp_box 83 100 9 10 (nat_pos_of_ble rfl) (Nat.zero_lt_succ 9) rfl
        have h34_83 : (3 / 4 : ℝ) ≤ 83 / 100 := qle 3 4 83 100; have h83_9 : (83 / 100 : ℝ) ≤ 9 / 10 := qle 83 100 9 10
        have hQ9 : Q u ≤ Q (9 / 10) := by
          rcases le_or_gt u (83 / 100 : ℝ) with hu83 | hu83
          · exact (hm1 ⟨hu34.le, hu83⟩ ⟨h34_83, le_rfl⟩ hu83).trans (hm2 ⟨le_rfl, h83_9⟩ ⟨h83_9, le_rfl⟩ h83_9)
          · exact hm2 ⟨hu83.le, hu9⟩ ⟨h83_9, le_rfl⟩ hu9
        have hQ910 : Q (9 / 10) ≤ 0 := by
          have h92 : (9 / 10 : ℝ) ^ 2 = 81 / 100 := by rw [div_pow]; congr 1 <;> norm_cast
          have h93 : (9 / 10 : ℝ) ^ 3 = 729000 / 1000000 := by
            rw [pow_succ, h92, div_mul_div_comm]; exact qeq (81 * 9) (100 * 10) 729000 1000000
          have h94 : (9 / 10 : ℝ) ^ 4 = 6561 / 10000 := by
            rw [show (9 / 10 : ℝ) ^ 4 = ((9 / 10 : ℝ) ^ 2) ^ 2 by rw [← pow_mul], h92, div_pow]; congr 1 <;> norm_cast
          have h95 : (9 / 10 : ℝ) ^ 5 = 59049 / 100000 := by
            rw [show (9 / 10 : ℝ) ^ 5 = (9 / 10 : ℝ) ^ 3 * (9 / 10 : ℝ) ^ 2 by rw [← pow_add], h93, h92,
              div_mul_div_comm]; exact qeq (729000 * 81) (1000000 * 100) 59049 100000
          have h96 : (9 / 10 : ℝ) ^ 6 = 531441 / 1000000 := by
            rw [show (9 / 10 : ℝ) ^ 6 = (9 / 10 : ℝ) ^ 4 * (9 / 10 : ℝ) ^ 2 by rw [← pow_add], h94, h92,
              div_mul_div_comm]; congr 1 <;> norm_cast
          have h98 : (9 / 10 : ℝ) ^ 8 = 43046721 / 100000000 := by
            rw [show (9 / 10 : ℝ) ^ 8 = ((9 / 10 : ℝ) ^ 4) ^ 2 by rw [← pow_mul], h94, div_pow]; congr 1 <;> norm_cast
          have h_c1 : (495000 / 1000000 : ℝ) ≤ 99 / 200 := qle 495000 1000000 99 200
          have h_c2 : (67500 / 1000000 : ℝ) ≤ (9 / 10 : ℝ) ^ 2 / 12 := by
            rw [h92, div_div, show (100 : ℝ) * 12 = 1200 by norm_cast]; exact qle 67500 1000000 81 1200
          have h_c4 : (21870 / 1000000 : ℝ) ≤ (9 / 10 : ℝ) ^ 4 / 30 := by
            rw [h94, div_div, show (10000 : ℝ) * 30 = 300000 by norm_cast]; exact qle 21870 1000000 6561 300000
          have h_c6 : (9490 / 1000000 : ℝ) ≤ (9 / 10 : ℝ) ^ 6 / 56 := by
            rw [h96, div_div, show (1000000 : ℝ) * 56 = 56000000 by norm_cast]; exact qle 9490 1000000 531441 56000000
          have h_c8 : (4782 / 1000000 : ℝ) ≤ (9 / 10 : ℝ) ^ 8 / 90 := by
            rw [h98, div_div, show (100000000 : ℝ) * 90 = 9000000000 by norm_cast]
            exact qle 4782 1000000 43046721 9000000000
          have h_rem : (130504 / 1000000 : ℝ) ≤ (9 / 10 : ℝ) ^ 8 * (1 / 2 - (9 / 10 : ℝ) ^ 5 / 3) := by
            have ha : (430467 / 1000000 : ℝ) ≤ (9 / 10 : ℝ) ^ 8 := h98 ▸ qle 430467 1000000 43046721 100000000
            have hb : (30317 / 100000 : ℝ) ≤ 1 / 2 - (9 / 10 : ℝ) ^ 5 / 3 := by
              rw [h95, div_div, show (100000 : ℝ) * 3 = 300000 by norm_cast,
                show (1 / 2 : ℝ) = 150000 / 300000 from qeq 1 2 150000 300000, ← sub_div,
                show (150000 : ℝ) - 59049 = 90951 by
                  rw [← show (90951 : ℝ) + 59049 = 150000 by norm_cast, add_sub_cancel_right]]
              exact qle 30317 100000 90951 300000
            have hc : (130504 / 1000000 : ℝ) ≤ (430467 / 1000000 : ℝ) * (30317 / 100000 : ℝ) := by
              rw [div_mul_div_comm]; exact qle 130504 1000000 (430467 * 30317) (1000000 * 100000)
            exact hc.trans (mul_le_mul ha hb (div_nonneg (ofNat_pos_R 30317).le (ofNat_pos_R 100000).le)
              (pow_nonneg (div_nonneg (ofNat_pos_R 9).le (ofNat_pos_R 10).le) 8))
          have hsum_neg := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h_c1 h_c2) h_c4) h_c6) h_c8) h_rem
          rw [← add_div, ← add_div, ← add_div, ← add_div, ← add_div,
            show (495000 : ℝ) + 67500 + 21870 + 9490 + 4782 + 130504 = 729146 by norm_cast] at hsum_neg
          have hQ9_eq : Q (9 / 10) = (9 / 10 : ℝ) ^ 3 - (99 / 200 + (9 / 10 : ℝ) ^ 2 / 12 + (9 / 10 : ℝ) ^ 4 / 30 +
              (9 / 10 : ℝ) ^ 6 / 56 + (9 / 10 : ℝ) ^ 8 / 90 + (9 / 10 : ℝ) ^ 8 * (1 / 2 - (9 / 10 : ℝ) ^ 5 / 3)) := by
            dsimp only [Q]
            rw [neg_div, mul_sub, mul_one_div, mul_div_assoc', ← pow_add, show (8 : ℕ) + 5 = 13 from rfl]
            simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
          exact hQ9_eq ▸ sub_nonpos.mpr ((h93.le.trans (qle 729000 1000000 729146 1000000)).trans hsum_neg)
        exact hQ9.trans hQ910
    rw [← sub_nonpos, hfac]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u) hQ
  have htot := add_le_add (neg_le_neg (kl_half_lb5 hu0 hu1)) hlog_u
  rw [neg_sub, ← hp_eq] at htot; exact htot.trans hpoly_neg

/-- **`Dietzfelbinger–Pagh '08` Odd-`k` Full-Rank Tail (`dp08_odd_k_full_rank_tail`):**
For any odd `k ≥ 5`, whenever `n ≤ (1 - 3 * exp(-k)) * m`, the failure probability
`Pr[¬ FullRowRank2 (parityIncidence2 ⟨h⟩)]` satisfies an explicit `(m + 1) * exp(-δ * m) + C / m`
bound (vanishing as `m → ∞` for any sequence `n m` satisfying `n m ≤ (1 - 3 * exp(-k)) * m`). -/
theorem dp08_odd_k_full_rank_tail {k : ℕ} (hk : 5 ≤ k) (hk_odd : Odd k) : ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
    (∀ {n m : ℕ}, 1 ≤ m → 1 ≤ n → (n : ℝ) ≤ (1 - 3 * Real.exp (-(k : ℝ))) * (m : ℝ) →
      dp08UnifProb (fun h : Fin n → Fin k → Fin m => ¬ FullRowRank2 (parityIncidence2 ⟨h⟩)) ≤
        ((m + 1 : ℕ) : ℝ) * Real.exp (-δ * (m : ℝ)) + C / (m : ℝ)) ∧
    (∀ (n : ℕ → ℕ), (∀ m, 1 ≤ m → 1 ≤ n m ∧ (n m : ℝ) ≤ (1 - 3 * Real.exp (-(k : ℝ))) * (m : ℝ)) →
      Filter.Tendsto (fun m : ℕ => dp08UnifProb (fun h : Fin (n m) → Fin k → Fin m =>
        ¬ FullRowRank2 (parityIncidence2 ⟨h⟩))) Filter.atTop (nhds 0)) := by
  obtain ⟨δ_sm, hδ_sm0, hsm⟩ := dp08_small_p_exponent_le hk
  let c : ℝ := 1 - 3 * Real.exp (-(k : ℝ)); have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let δ : ℝ := min δ_sm (3 * Real.exp (-(k : ℝ)) * Real.log 2)
  have hδ0 : 0 < δ := lt_min hδ_sm0 (mul_pos (mul_pos (ofNat_pos_R 3) (Real.exp_pos _)) hlog2_pos)
  let C : ℝ := 1440 * Real.exp (1 / 2) + 240 * (200 : ℝ) ^ 5
  have hC0 : 0 ≤ C := add_nonneg (mul_nonneg (ofNat_pos_R 1440).le (Real.exp_pos _).le)
    (mul_nonneg (ofNat_pos_R 240).le (pow_nonneg (ofNat_pos_R 200).le 5))
  have hmain : ∀ {n m : ℕ}, 1 ≤ m → 1 ≤ n → (n : ℝ) ≤ c * (m : ℝ) →
      dp08UnifProb (fun h : Fin n → Fin k → Fin m => ¬ FullRowRank2 (parityIncidence2 ⟨h⟩)) ≤
        ((m + 1 : ℕ) : ℝ) * Real.exp (-δ * (m : ℝ)) + C / (m : ℝ) := by
    intro n m hm hn hload; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hc_le1 : c ≤ 1 := sub_le_self 1 (mul_nonneg (ofNat_pos_R 3).le (Real.exp_pos _).le)
    have hnm : n ≤ m := Nat.cast_le.mp (hload.trans (mul_le_of_le_one_left hm_pos.le hc_le1))
    let x : ℕ → ℝ := fun w => 1 - 2 * (w : ℝ) / (m : ℝ)
    let T : ℕ → ℝ := fun w => (1 / (2 : ℝ) ^ m) * (Nat.choose m w : ℝ) * ((1 + (x w) ^ k) ^ n - 1 - (n : ℝ) * (x w) ^ k)
    have hchar' : dp08UnifProb (fun h : Fin n → Fin k → Fin m => ¬ FullRowRank2 (parityIncidence2 ⟨h⟩)) ≤
        ∑ w ∈ Finset.range (m + 1), T w := (dp08_character_prob_formula (n := n) hm hk_odd).trans_eq (by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by dsimp only [T, x]; rw [mul_assoc])
    let goodHalf : Finset ℕ :=
      (Finset.range (m + 1)).filter fun w => 2 * w ≤ m ∧ (w = 0 ∨ 20 * w ≤ m ∨ 1 < (n : ℝ) * (x w) ^ k)
    have hsplit : ∑ w ∈ Finset.range (m + 1), T w = ∑ w ∈ goodHalf, T w + ∑ w ∈ Finset.range (m + 1) \ goodHalf, T w :=
      (Finset.sum_sdiff (Finset.filter_subset _ (Finset.range (m + 1)))).symm.trans (add_comm _ _)
    have h2m : (1 / (2 : ℝ) ^ m) = Real.exp (-((m : ℝ) * Real.log 2)) := by
      rw [one_div, show (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) by
        conv_lhs => rw [← Real.exp_log zero_lt_two]; rw [← Real.exp_nat_mul], Real.exp_neg]
    have hgood : ∀ w ∈ goodHalf, T w ≤ Real.exp (-δ * (m : ℝ)) + (120 * (200 : ℝ) ^ 5) / (m : ℝ) ^ 3 := by
      intro w hw; rcases (Finset.mem_filter.mp hw).2 with ⟨hw2, hw_case⟩
      have hxw0 : 0 ≤ x w := by dsimp only [x]; rw [sub_nonneg, div_le_one hm_pos]; exact_mod_cast hw2
      have hxw1 : x w ≤ 1 := sub_le_self 1 (div_nonneg (mul_nonneg zero_lt_two.le (Nat.cast_nonneg w)) hm_pos.le)
      have h2m_nn : (0 : ℝ) ≤ (1 / (2 : ℝ) ^ m) * (Nat.choose m w : ℝ) :=
        mul_nonneg (one_div_nonneg.mpr (pow_nonneg zero_lt_two.le m)) (Nat.cast_nonneg _)
      have hT_le_pow : T w ≤ (1 / (2 : ℝ) ^ m) * (Nat.choose m w : ℝ) * (1 + (x w) ^ k) ^ n :=
        mul_le_mul_of_nonneg_left ((sub_le_self _ (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hxw0 k))).trans
          (sub_le_self _ zero_le_one)) h2m_nn
      have hC_nn := div_nonneg (mul_nonneg (ofNat_pos_R 120).le (pow_nonneg (ofNat_pos_R 200).le 5))
        (pow_nonneg hm_pos.le 3)
      by_cases hwz : w = 0
      · subst hwz; have hT0 : T 0 ≤ (1 / 2 : ℝ) ^ (m - n) := hT_le_pow.trans_eq (by
          rw [Nat.choose_zero_right, Nat.cast_one, mul_one,
            show x 0 = 1 by dsimp only [x]; rw [Nat.cast_zero, mul_zero, zero_div, sub_zero],
            one_pow, one_add_one_eq_two, one_div_mul_eq_div]
          conv_lhs => rhs; rw [show m = (m - n) + n from (Nat.sub_add_cancel hnm).symm, pow_add]
          rw [div_mul_eq_div_div_swap, div_self (pow_ne_zero n two_ne_zero), one_div, ← inv_pow, ← one_div])
        have hmn_exp : (1 / 2 : ℝ) ^ (m - n) ≤ Real.exp (-δ * (m : ℝ)) := by
          have hmnR : 3 * Real.exp (-(k : ℝ)) * (m : ℝ) ≤ ((m - n : ℕ) : ℝ) := by
            rw [Nat.cast_sub hnm]; dsimp only [c] at hload; rw [sub_mul, one_mul] at hload
            exact (sub_le_sub_left hload (m : ℝ)).trans_eq' (sub_sub_cancel (m : ℝ) _)
          have h12 : (1 / 2 : ℝ) ^ (m - n) = Real.exp (-(((m - n : ℕ) : ℝ) * Real.log 2)) := by
            rw [← Real.exp_log (one_div_pos.mpr zero_lt_two), ← Real.exp_nat_mul,
              one_div, Real.log_inv, mul_neg, mul_comm ((m - n : ℕ) : ℝ)]
          rw [h12, Real.exp_le_exp, neg_mul, neg_le_neg_iff]
          have h1 := mul_le_mul_of_nonneg_right hmnR hlog2_pos.le; rw [mul_right_comm _ (m : ℝ) (Real.log 2)] at h1
          exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hm_pos.le).trans h1
        exact (hT0.trans hmn_exp).trans (le_add_of_nonneg_right hC_nn)
      · have hw0 := Nat.pos_of_ne_zero hwz
        have hchoose := choose_le_exp_entropy hw0 (lt_of_lt_of_le ((lt_mul_iff_one_lt_left hw0).mpr Nat.one_lt_two) hw2)
        let p : ℝ := (w : ℝ) / (m : ℝ); have hx_eq : x w = 1 - 2 * p := by dsimp only [x, p]; rw [mul_div_assoc']
        have hp12 : 0 ≤ 1 - 2 * p := hx_eq ▸ hxw0
        have hpos12 := add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg hp12 k)
        have hcomb_fn : ∀ {α : ℝ}, (1 + (x w) ^ k) ^ n ≤ Real.exp (α * (m : ℝ) * Real.log (1 + (1 - 2 * p) ^ k)) →
            (1 / (2 : ℝ) ^ m) * (Nat.choose m w : ℝ) * (1 + (x w) ^ k) ^ n ≤
              Real.exp ((m : ℝ) * (binaryEntropy p - Real.log 2 + α * Real.log (1 + (1 - 2 * p) ^ k))) :=
          fun {α} hpow => by
            rw [mul_assoc]
            refine (mul_le_mul_of_nonneg_left (mul_le_mul hchoose hpow (pow_nonneg (hx_eq ▸ hpos12.le) n)
              (Real.exp_pos _).le) (one_div_nonneg.mpr (pow_nonneg zero_lt_two.le m))).trans ?_
            rw [h2m, ← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr (le_of_eq ?_)
            dsimp only [p]; simp only [mul_add, sub_eq_add_neg, mul_neg]
            rw [mul_assoc α (m : ℝ), mul_left_comm α (m : ℝ), add_comm (-((m : ℝ) * Real.log 2)), add_right_comm]
        have hlog_nn := Real.log_nonneg (le_add_of_nonneg_right (pow_nonneg hp12 k)); by_cases hsm20 : 20 * w ≤ m
        · have hp0 : 0 < p := div_pos (Nat.cast_pos.mpr hw0) hm_pos
          have hp20 : p ≤ 1 / 20 := (div_le_div_iff₀ hm_pos (ofNat_pos_R 20)).mpr (by
            rw [one_mul, mul_comm]; simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hsm20)
          have hpow_le : (1 + (x w) ^ k) ^ n ≤ Real.exp (c * (m : ℝ) * Real.log (1 + (1 - 2 * p) ^ k)) := by
            rw [hx_eq, ← Real.exp_log (pow_pos hpos12 n), Real.log_pow, Real.exp_le_exp]
            exact mul_le_mul_of_nonneg_right hload hlog_nn
          have hδm : Real.exp ((m : ℝ) * (binaryEntropy p - Real.log 2 + c * Real.log (1 + (1 - 2 * p) ^ k))) ≤
              Real.exp (-δ * (m : ℝ)) := Real.exp_le_exp.mpr (by
            have h1 := mul_le_mul_of_nonneg_left (hsm p hp0 hp20) hm_pos.le
            rw [mul_neg, mul_comm (m : ℝ) δ_sm, ← neg_mul] at h1
            exact h1.trans (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hm_pos.le))
          exact (hT_le_pow.trans ((hcomb_fn hpow_le).trans hδm)).trans (le_add_of_nonneg_right hC_nn)
        · have hmid : 1 < (n : ℝ) * (x w) ^ k := (hw_case.resolve_left hwz).resolve_left hsm20
          have hp_lo : 1 / 20 ≤ p := (div_le_div_iff₀ (ofNat_pos_R 20) hm_pos).mpr (by
            rw [one_mul, mul_comm]
            simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr (Nat.lt_of_not_le hsm20).le)
          have hp_hi : p ≤ 1 / 2 :=
            (div_le_div_iff₀ hm_pos zero_lt_two).mpr (by rw [one_mul, mul_comm]; exact_mod_cast hw2)
          have hpow_le : (1 + (x w) ^ k) ^ n ≤ Real.exp (1 * (m : ℝ) * Real.log (1 + (1 - 2 * p) ^ k)) := by
            rw [one_mul, hx_eq, ← Real.exp_log (pow_pos hpos12 n), Real.log_pow, Real.exp_le_exp]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnm) hlog_nn
          have hcomb := hcomb_fn hpow_le; rw [one_mul] at hcomb
          have hexp_u2 : Real.exp ((m : ℝ) * (binaryEntropy p - Real.log 2 + Real.log (1 + (1 - 2 * p) ^ k))) ≤
              Real.exp (-((m : ℝ) * (x w) ^ 2 / 200)) := Real.exp_le_exp.mpr (by
            have h1 := mul_le_mul_of_nonneg_left (dp08_mid_p_exponent_le hk hp_lo hp_hi) hm_pos.le
            rw [← hx_eq, mul_div_assoc', mul_neg, neg_div] at h1; rwa [← hx_eq])
          have hmu5 : 1 < (m : ℝ) * (x w) ^ 5 := hmid.trans_le ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnm)
            (pow_nonneg hxw0 k)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hxw0 hxw1 hk) hm_pos.le))
          let a : ℝ := (m : ℝ) * (x w) ^ 2 / 200
          have ha_nn : 0 ≤ a := div_nonneg (mul_nonneg hm_pos.le (sq_nonneg (x w))) (ofNat_pos_R 200).le
          have ha5_gt : (m : ℝ) ^ 3 / (200 : ℝ) ^ 5 < a ^ 5 := by
            rw [show a ^ 5 = ((m : ℝ) ^ 3 * ((m : ℝ) * (x w) ^ 5) ^ 2) / (200 : ℝ) ^ 5 by
              dsimp only [a]; rw [div_pow, mul_pow, mul_pow, ← pow_mul (x w) 2 5, ← pow_mul (x w) 5 2,
                mul_comm 2 5, show (m : ℝ) ^ 5 = (m : ℝ) ^ 3 * (m : ℝ) ^ 2 by rw [← pow_add], mul_assoc ((m : ℝ) ^ 3)]]
            exact div_lt_div_of_pos_right (by
              simpa using mul_lt_mul_of_pos_left (one_lt_pow₀ hmu5 two_ne_zero) (pow_pos hm_pos 3))
              (pow_pos (ofNat_pos_R 200) 5)
          have ha5_exp : a ^ 5 / 120 ≤ Real.exp a := by
            simpa [Nat.factorial] using (Finset.single_le_sum (f := fun j => a ^ j / (Nat.factorial j : ℝ))
              (fun j _ => div_nonneg (pow_nonneg ha_nn j) (Nat.cast_nonneg _))
              (Finset.mem_range.mpr (Nat.lt_succ_self 5))).trans (Real.sum_le_exp_of_nonneg ha_nn 6)
          have hexp_a : Real.exp (-a) ≤ (120 * (200 : ℝ) ^ 5) / (m : ℝ) ^ 3 := by
            rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hm_pos 3), one_mul]
            rw [div_lt_iff₀ (pow_pos (ofNat_pos_R 200) 5)] at ha5_gt
            have h120 := mul_le_mul_of_nonneg_right ha5_exp (ofNat_pos_R 120).le
            rw [div_mul_cancel₀ _ (ofNat_ne0_R 120), mul_comm (Real.exp a) 120] at h120
            have h3 := ha5_gt.le.trans (mul_le_mul_of_nonneg_right h120 (pow_nonneg (ofNat_pos_R 200).le 5))
            rwa [mul_assoc (120 : ℝ) (Real.exp a), mul_comm (Real.exp a) ((200 : ℝ) ^ 5),
              ← mul_assoc (120 : ℝ) ((200 : ℝ) ^ 5)] at h3
          exact (hT_le_pow.trans (hcomb.trans (hexp_u2.trans hexp_a))).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
    have hgood_sum : ∑ w ∈ goodHalf, T w ≤
        ((m + 1 : ℕ) : ℝ) * Real.exp (-δ * (m : ℝ)) + (240 * (200 : ℝ) ^ 5) / (m : ℝ) := by
      have h1 := Finset.sum_le_sum hgood; rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hcard : (goodHalf.card : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range (m + 1)).le
      have h2 := mul_le_mul_of_nonneg_right hcard (add_nonneg (Real.exp_pos (-δ * (m : ℝ))).le
        (div_nonneg (mul_nonneg (ofNat_pos_R 120).le (pow_nonneg (ofNat_pos_R 200).le 5)) (pow_nonneg hm_pos.le 3)))
      have h3 : ((m + 1 : ℕ) : ℝ) * ((120 * (200 : ℝ) ^ 5) / (m : ℝ) ^ 3) ≤ (240 * (200 : ℝ) ^ 5) / (m : ℝ) := by
        rw [← mul_div_assoc, div_le_div_iff₀ (pow_pos hm_pos 3) hm_pos]
        have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) by
            exact_mod_cast Nat.add_le_add_left hm m |>.trans_eq (Nat.two_mul m).symm)
          (mul_nonneg (ofNat_pos_R 120).le (pow_nonneg (ofNat_pos_R 200).le 5))) hm_pos.le
        have hb := mul_le_mul_of_nonneg_left (Nat.one_le_cast.mpr hm)
          (mul_nonneg (mul_nonneg (ofNat_pos_R 240).le (pow_nonneg (ofNat_pos_R 200).le 5)) (sq_nonneg (m : ℝ)))
        have heq1 : 2 * (m : ℝ) * (120 * (200 : ℝ) ^ 5) * (m : ℝ) = (240 * (200 : ℝ) ^ 5) * (m : ℝ) ^ 2 * 1 := by
          rw [mul_one, mul_right_comm 2 (m : ℝ), ← mul_assoc 2 120,
            show (2 : ℝ) * 120 = 240 by norm_cast, mul_assoc (240 * (200 : ℝ) ^ 5), sq]
        have heq2 : (240 * (200 : ℝ) ^ 5) * (m : ℝ) ^ 3 = (240 * (200 : ℝ) ^ 5) * (m : ℝ) ^ 2 * (m : ℝ) := by
          rw [pow_succ (m : ℝ) 2, ← mul_assoc]
        exact ha.trans (heq1 ▸ heq2 ▸ hb)
      exact (h1.trans h2).trans (by rw [mul_add]; exact add_le_add le_rfl h3)
    have hbad_pt : ∀ w ∈ Finset.range (m + 1) \ goodHalf,
        T w ≤ (1 / (2 : ℝ) ^ m) * (Nat.choose m w : ℝ) * ((m : ℝ) ^ 2 * (x w) ^ 6) := by
      intro w hw; have hwm_range := Finset.mem_range.mp (Finset.mem_sdiff.mp hw).1
      have hnot := (Finset.mem_sdiff.mp hw).2
      simp only [goodHalf, Finset.mem_filter, Finset.mem_range, not_and, not_or, not_lt] at hnot
      refine mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (one_div_nonneg.mpr (pow_nonneg zero_lt_two.le m)) (Nat.cast_nonneg _))
      have hnm2 : (n : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) (Nat.cast_le.mpr hnm) 2
      by_cases hw2 : 2 * w ≤ m
      · have hnx := (hnot hwm_range hw2).2.2
        have hxw0 : 0 ≤ x w := by dsimp only [x]; rw [sub_nonneg, div_le_one hm_pos]; exact_mod_cast hw2
        have hxw1 : x w ≤ 1 := sub_le_self 1 (div_nonneg (mul_nonneg zero_lt_two.le (Nat.cast_nonneg w)) hm_pos.le)
        have hpow_exp : (1 + (x w) ^ k) ^ n ≤ Real.exp ((n : ℝ) * (x w) ^ k) := by
          have h1 := Real.add_one_le_exp ((x w) ^ k); rw [add_comm] at h1
          simpa [Real.exp_nat_mul] using pow_le_pow_left₀ (add_nonneg zero_le_one (pow_nonneg hxw0 k)) h1 n
        have hexp2 : Real.exp ((n : ℝ) * (x w) ^ k) ≤ 1 + (n : ℝ) * (x w) ^ k + ((n : ℝ) * (x w) ^ k) ^ 2 := by
          have hb := Real.exp_bound'
            (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hxw0 k)) hnx (n := 2) (Nat.zero_lt_succ 1)
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, Nat.factorial_zero,
            Nat.factorial_one, Nat.cast_one, div_one, pow_one, Nat.factorial_two, Nat.cast_ofNat] at hb
          exact hb.trans (add_le_add le_rfl (by
            rw [mul_div_assoc]; exact mul_le_of_le_one_right (sq_nonneg _)
              ((div_le_one (mul_pos zero_lt_two zero_lt_two)).mpr
                (by exact_mod_cast (Nat.ble_eq.mp (rfl : Nat.ble (2 + 1) (2 * 2) = true))))))
        have hstep1 : (1 + (x w) ^ k) ^ n - 1 - (n : ℝ) * (x w) ^ k ≤ ((n : ℝ) * (x w) ^ k) ^ 2 := by
          have hsub := sub_le_sub_right (sub_le_sub_right (hpow_exp.trans hexp2) 1) ((n : ℝ) * (x w) ^ k)
          simp only [sub_eq_add_neg] at hsub ⊢
          rwa [show 1 + (n : ℝ) * (x w) ^ k + ((n : ℝ) * (x w) ^ k) ^ 2 + -(1 : ℝ) + -((n : ℝ) * (x w) ^ k) =
              ((1 : ℝ) + -1) + ((n : ℝ) * (x w) ^ k + -((n : ℝ) * (x w) ^ k)) + ((n : ℝ) * (x w) ^ k) ^ 2 by ac_rfl,
            add_neg_cancel, add_neg_cancel, zero_add, zero_add] at hsub
        have h2k := pow_le_pow_of_le_one hxw0 hxw1
          (Nat.le_trans (Nat.ble_eq.mp (rfl : Nat.ble 6 10 = true)) (Nat.mul_le_mul_left 2 hk))
        exact hstep1.trans ((by rw [mul_pow, ← pow_mul, mul_comm k 2] : ((n : ℝ) * (x w) ^ k) ^ 2 = _) ▸
          mul_le_mul hnm2 h2k (pow_nonneg hxw0 _) (sq_nonneg (m : ℝ)))
      · have hxw_neg : x w < 0 := by
          dsimp only [x]; rw [sub_lt_zero, one_lt_div hm_pos]; exact_mod_cast Nat.lt_of_not_le hw2
        have hxw_ge : -1 ≤ x w := by
          dsimp only [x]; have h2w : 2 * (w : ℝ) / (m : ℝ) ≤ 2 := (div_le_iff₀ hm_pos).mpr
            (by exact_mod_cast Nat.mul_le_mul_left 2 (Nat.lt_succ_iff.mp hwm_range))
          exact (show (1 : ℝ) - 2 = -1 by rw [← one_add_one_eq_two, sub_add_cancel_left]) ▸ sub_le_sub_left h2w 1
        have habs_le : |x w| ≤ 1 := abs_le.mpr ⟨hxw_ge, hxw_neg.le.trans zero_le_one⟩
        have hy_nn : 0 ≤ -((x w) ^ k) := by
          rw [neg_nonneg]; rcases hk_odd with ⟨q, rfl⟩; rw [pow_succ, pow_mul]
          exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (sq_nonneg (x w)) q) hxw_neg.le
        have hy_le1 : -((x w) ^ k) ≤ 1 := by
          rw [neg_le]; have ha := pow_le_one₀ (abs_nonneg (x w)) habs_le (n := k)
          rw [← abs_pow] at ha; exact (abs_le.mp ha).1
        let y : ℝ := -((x w) ^ k)
        have hy2 : y ^ 2 = (x w) ^ (2 * k) := by dsimp only [y]; rw [neg_sq, ← pow_mul, mul_comm k 2]
        have h2k : (x w) ^ (2 * k) ≤ (x w) ^ 6 := by
          have h6 := pow_le_pow_of_le_one (abs_nonneg (x w)) habs_le
            (Nat.le_trans (Nat.ble_eq.mp (rfl : Nat.ble 6 10 = true)) (Nat.mul_le_mul_left 2 hk))
          rw [show (6 : ℕ) = 2 * 3 from rfl] at h6 ⊢; simpa only [pow_mul, sq_abs] using h6
        have h2k_nn : 0 ≤ (x w) ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg (x w)) k
        have hmul_y : ((n : ℝ) ^ 2 / 2) * y ^ 2 ≤ (m : ℝ) ^ 2 * (x w) ^ 6 := by
          have hny : ((n : ℝ) ^ 2 / 2) * (x w) ^ (2 * k) ≤ (n : ℝ) ^ 2 * (x w) ^ (2 * k) := by
            rw [div_mul_eq_mul_div]; exact div_le_self (mul_nonneg (sq_nonneg _) h2k_nn) one_le_two
          rw [hy2]; exact hny.trans (mul_le_mul hnm2 h2k h2k_nn (sq_nonneg (m : ℝ)))
        exact (show (1 + (x w) ^ k) ^ n - 1 - (n : ℝ) * (x w) ^ k = (1 - y) ^ n - 1 + (n : ℝ) * y by
          dsimp only [y]; rw [sub_neg_eq_add, mul_neg, sub_eq_add_neg _ ((n : ℝ) * _)]) ▸
          (dp08_sub_binom_quad hy_nn hy_le1 n).trans hmul_y
    have hbad_sum : ∑ w ∈ Finset.range (m + 1) \ goodHalf, T w ≤ (1440 * Real.exp (1 / 2)) / (m : ℝ) := by
      have h2 := (Finset.sum_le_sum hbad_pt).trans
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun w _ _ =>
          mul_nonneg (mul_nonneg (one_div_nonneg.mpr (pow_nonneg zero_lt_two.le m)) (Nat.cast_nonneg _))
            (mul_nonneg (sq_nonneg (m : ℝ))
              (by rw [show 6 = 2 * 3 from rfl, pow_mul]; exact pow_nonneg (sq_nonneg _) 3)))
      have heq_sum : ∑ w ∈ Finset.range (m + 1), (1 / (2 : ℝ) ^ m) * (Nat.choose m w : ℝ) * ((m : ℝ) ^ 2 * (x w) ^ 6) =
          (m : ℝ) ^ 2 * ((1 / (2 : ℝ) ^ m) * ∑ w ∈ Finset.range (m + 1), (Nat.choose m w : ℝ) * (x w) ^ 6) := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ac_rfl
      have h4 : (m : ℝ) ^ 2 * ((1440 * Real.exp (1 / 2)) / (m : ℝ) ^ 3) = (1440 * Real.exp (1 / 2)) / (m : ℝ) := by
        rw [mul_div_assoc', show (m : ℝ) ^ 3 = (m : ℝ) ^ 2 * (m : ℝ) by rw [← pow_succ], ← div_div,
          mul_comm ((m : ℝ) ^ 2), mul_div_cancel_right₀ _ (pow_ne_zero 2 hm_pos.ne')]
      exact h2.trans (heq_sum ▸ h4 ▸ mul_le_mul_of_nonneg_left (binom_sixth_moment_le hm) (sq_nonneg (m : ℝ)))
    have hCeq : (240 * (200 : ℝ) ^ 5) / (m : ℝ) + (1440 * Real.exp (1 / 2)) / (m : ℝ) = C / (m : ℝ) := by
      dsimp only [C]; rw [← add_div, add_comm (1440 * Real.exp (1 / 2))]
    have htot := add_le_add hgood_sum hbad_sum; rw [add_assoc, hCeq] at htot; exact hchar'.trans (hsplit ▸ htot)
  refine ⟨δ, C, hδ0, hC0, @hmain, fun n hn => ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt ((4 / δ ^ 2 + C) / ε)
  refine ⟨max N 1, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := (le_max_right N 1).trans hm; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have h1 : (4 / δ ^ 2 + C) / (m : ℝ) < ε := (div_lt_iff₀ hm_pos).mpr (((div_lt_iff₀ hε).mp hN).trans_le
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((le_max_left N 1).trans hm)) hε.le).trans_eq (mul_comm (m : ℝ) ε)))
  have hexp_bound : ((m + 1 : ℕ) : ℝ) * Real.exp (-δ * (m : ℝ)) ≤ (4 / δ ^ 2) / (m : ℝ) := by
    have hsq : (δ * (m : ℝ)) ^ 2 / 2 ≤ Real.exp (δ * (m : ℝ)) := by
      simpa [Nat.factorial] using (Finset.single_le_sum (f := fun j => (δ * (m : ℝ)) ^ j / (Nat.factorial j : ℝ))
        (fun j _ => div_nonneg (pow_nonneg (mul_nonneg hδ0.le hm_pos.le) j) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self 2))).trans (Real.sum_le_exp_of_nonneg (mul_nonneg hδ0.le hm_pos.le) 3)
    have hrec : Real.exp (-δ * (m : ℝ)) ≤ 2 / (δ ^ 2 * (m : ℝ) ^ 2) := by
      rw [neg_mul, Real.exp_neg, inv_eq_one_div,
        div_le_div_iff₀ (Real.exp_pos _) (mul_pos (sq_pos_of_pos hδ0) (sq_pos_of_pos hm_pos)), one_mul]
      have h2' := mul_le_mul_of_nonneg_left hsq zero_lt_two.le; rwa [mul_div_cancel₀ _ two_ne_zero, mul_pow] at h2'
    have hrhs : (2 * (m : ℝ)) * (2 / (δ ^ 2 * (m : ℝ) ^ 2)) = (4 / δ ^ 2) / (m : ℝ) := by
      rw [mul_div_assoc']
      refine (div_eq_div_iff (mul_ne_zero (sq_pos_of_pos hδ0).ne' (sq_pos_of_pos hm_pos).ne') hm_pos.ne').mpr ?_
      rw [← mul_assoc (4 / δ ^ 2), div_mul_cancel₀ _ (sq_pos_of_pos hδ0).ne', sq (m : ℝ),
        mul_right_comm 2 (m : ℝ) 2, show (2 : ℝ) * 2 = 4 by norm_cast]; ac_rfl
    exact (mul_le_mul (show ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) by
        exact_mod_cast (Nat.add_le_add_left hm1 m).trans_eq (Nat.two_mul m).symm)
      hrec (Real.exp_pos _).le (mul_nonneg zero_lt_two.le hm_pos.le)).trans hrhs.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (by unfold dp08UnifProb; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  exact (((hmain hm1 (hn m hm1).1 (hn m hm1).2).trans (add_le_add hexp_bound le_rfl)).trans_eq
    (add_div _ _ _).symm).trans_lt h1

/-- **`DP '08` Overhead vs `2`-Core Peeling (`dp08_retrieval_overhead_vs_peeling`):**
For every `k ≥ 3`:
1. `1 - 2 * exp(-k) ≤ cOrient k` (exponentially decaying `(1 + O(e^{-k}))` space overhead);
2. `1 - cOrient k < 1 - cPeel k` (`2`-core + Gaussian elimination achieves strictly smaller storage
   redundancy than greedy `2`-core peeling);
3. Any `m`-row `r`-bit retrieval table at load `c ≤ n / m` stays within `(1 / c) * (n * r)` bits. -/
theorem dp08_retrieval_overhead_vs_peeling {k : ℕ} (hk : 3 ≤ k) : (1 - 2 * Real.exp (-(k : ℝ)) ≤ cOrient k) ∧
    (1 - cOrient k < 1 - cPeel k) ∧ (∀ {n m r : ℕ} {c : ℝ}, 0 < c → c * (m : ℝ) ≤ (n : ℝ) →
      (m : ℝ) * (r : ℝ) ≤ (1 / c) * ((n : ℝ) * (r : ℝ))) := by
  have hsep : 1 - cOrient k < 1 - cPeel k := sub_lt_sub_left (cPeel_lt_cOrient hk) 1
  have hspace : ∀ {n m r : ℕ} {c : ℝ}, 0 < c → c * (m : ℝ) ≤ (n : ℝ) →
      (m : ℝ) * (r : ℝ) ≤ (1 / c) * ((n : ℝ) * (r : ℝ)) := fun {n m r c} hc hcm => by
    have hle : (m : ℝ) ≤ (1 / c) * (n : ℝ) := by rw [one_div_mul_eq_div, le_div_iff₀ hc]; rwa [mul_comm (m : ℝ) c]
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg r)
  · refine ⟨?_, hsep, hspace⟩
    have hk_small : ∀ (an ad bn bd : ℕ), 0 < ad → 0 < bd → (an : ℝ) / ad ≤ Real.exp (-(k : ℝ)) →
        (bn : ℝ) / bd ≤ cOrient k → Nat.ble ((ad - 2 * an) * bd) (bn * ad) = true → 2 * an ≤ ad →
        1 - 2 * Real.exp (-(k : ℝ)) ≤ cOrient k := fun an ad bn bd had hbd hexp hc hle h2a => by
      have h2 : (1 : ℝ) - 2 * ((an : ℝ) / ad) = ((ad - 2 * an : ℕ) : ℝ) / ad := by
        rw [Nat.cast_sub h2a, Nat.cast_mul, Nat.cast_ofNat, sub_div, div_self (nat_ne0_R had), mul_div_assoc']
      exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hexp zero_lt_two.le) 1).trans
        (h2.symm ▸ (nat_div_le_R (ad - 2 * an) ad bn bd had hbd hle).trans hc)
    by_cases hk3 : k = 3
    · subst hk3; rw [Nat.cast_ofNat]; exact hk_small 49 1000 9178 10000 (nat_pos_of_ble rfl) (nat_pos_of_ble rfl)
        dp08_k3_to_k6_exp_lo.1 cOrient_k3_to_k6_intervals.1.1.le rfl (Nat.ble_eq.mp rfl)
    · by_cases hk4 : k = 4
      · subst hk4; rw [Nat.cast_ofNat]; exact hk_small 18 1000 9767 10000 (nat_pos_of_ble rfl) (nat_pos_of_ble rfl)
          dp08_k3_to_k6_exp_lo.2.1 cOrient_k3_to_k6_intervals.2.1.1.le rfl (Nat.ble_eq.mp rfl)
      · by_cases hk5 : k = 5
        · subst hk5; rw [Nat.cast_ofNat]; exact hk_small 67 10000 9923 10000 (nat_pos_of_ble rfl) (nat_pos_of_ble rfl)
            dp08_k3_to_k6_exp_lo.2.2.1 cOrient_k3_to_k6_intervals.2.2.1.1.le rfl (Nat.ble_eq.mp rfl)
        · by_cases hk6 : k = 6
          · subst hk6; rw [Nat.cast_ofNat]
            exact hk_small 247 100000 9973 10000 (nat_pos_of_ble rfl) (nat_pos_of_ble rfl)
              dp08_k3_to_k6_exp_lo.2.2.2 cOrient_k3_to_k6_intervals.2.2.2.1.le rfl (Nat.ble_eq.mp rfl)
          · have hk7 : 7 ≤ k := Nat.lt_of_le_of_ne (Nat.lt_of_le_of_ne (Nat.lt_of_le_of_ne
              (Nat.lt_of_le_of_ne hk (Ne.symm hk3)) (Ne.symm hk4)) (Ne.symm hk5)) (Ne.symm hk6)
            obtain ⟨tstar, ht_pos, hsign0, _, _, hsign_pos, hmin⟩ := cOrient_attained_by_sign_root hk
            have hkR : (7 : ℝ) ≤ (k : ℝ) := (Nat.cast_le.mpr hk7).trans_eq' (by rw [Nat.cast_ofNat])
            have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (ofNat_pos_R 7) hkR; let t_lo : ℝ := (k : ℝ) - 1 / 2
            have htlo_pos : 0 < t_lo := sub_pos.mpr (lt_of_lt_of_le (qlt1 1 2 7) hkR)
            let s : ℝ := (k : ℝ) - 7; have hs0 : 0 ≤ s := sub_nonneg.mpr hkR
            have hk_eq : (k : ℝ) = s + 7 := (sub_add_cancel (k : ℝ) 7).symm; have htlo_eq : t_lo = 13 / 2 + s := by
              dsimp only [t_lo, s]; have h7 : (7 : ℝ) - 1 / 2 = 13 / 2 := (eq_sub_of_add_eq (by
                rw [← add_div, show (13 : ℝ) + 1 = 14 by norm_cast]; exact qeq1 14 2 7)).symm
              rw [← h7, add_comm ((7 : ℝ) - 1 / 2), sub_eq_add_neg (7 : ℝ), sub_eq_add_neg (k : ℝ) 7,
                add_assoc, ← add_assoc (-7 : ℝ), neg_add_cancel, zero_add, ← sub_eq_add_neg]
            have hsign_lo : orientSign k t_lo < 0 := by
              have hq := dp08_exp_quad_of_bool 13 2 5 1 1 93 27 2 zero_lt_two Nat.zero_lt_one hs0 rfl
              simp only [Nat.cast_one, div_one, one_mul, Nat.cast_ofNat] at hq
              have hlhs : 2 * ((k : ℝ) + ((k : ℝ) - 1) * t_lo) = 92 + 27 * s + 2 * s ^ 2 := by
                have h6 : (s + 7 : ℝ) - 1 = s + 6 := by
                  rw [← show (6 : ℝ) + 1 = 7 by norm_cast, add_sub_assoc, add_sub_cancel_right]
                have h613 : (6 : ℝ) * (13 / 2 : ℝ) = 39 := by
                  rw [mul_div_assoc', show (6 : ℝ) * 13 = 78 by norm_cast]; exact qeq1 78 2 39
                rw [hk_eq, htlo_eq, h6, add_mul s 6, mul_add s, mul_add 6, ← sq s, mul_comm s (13 / 2 : ℝ), h613]
                simp only [mul_add]; rw [← mul_assoc 2 (13 / 2) s, mul_div_cancel₀ _ two_ne_zero, ← mul_assoc 2 6 s,
                  show (2 : ℝ) * 6 = 12 by norm_cast, show (2 : ℝ) * 7 = 14 by norm_cast,
                  show (2 : ℝ) * 39 = 78 by norm_cast,
                  show 2 * s + 14 + (13 * s + 2 * s ^ 2 + (78 + 12 * s)) =
                    (14 + 78) + (2 * s + (13 * s + 12 * s)) + 2 * s ^ 2 by ac_rfl,
                  show (14 : ℝ) + 78 = 92 by norm_cast,
                  show (2 : ℝ) * s + (13 * s + 12 * s) = 27 * s by rw [← add_mul, ← add_mul]; norm_cast]
              have hlt93 : (92 : ℝ) + 27 * s + 2 * s ^ 2 < 93 + 27 * s + 2 * s ^ 2 := add_lt_add_of_lt_of_le
                (add_lt_add_of_lt_of_le (by exact_mod_cast (Nat.lt_succ_self 92 : 92 < 93)) le_rfl) le_rfl
              rw [add_comm s (13 / 2), ← htlo_eq] at hq; have hpoly_lo : (k : ℝ) + ((k : ℝ) - 1) * t_lo <
                  (1 / 2 : ℝ) * ∑ j ∈ Finset.range 5, t_lo ^ j / (Nat.factorial j : ℝ) :=
                (mul_lt_mul_of_pos_left ((hlhs ▸ hlt93).trans_le hq) (one_div_pos.mpr zero_lt_two)).trans_eq'
                  (by rw [← mul_assoc, one_div_mul_cancel two_ne_zero, one_mul])
              have hmul := mul_lt_mul_of_pos_right (hpoly_lo.trans_le (mul_le_mul_of_nonneg_left
                (Real.sum_le_exp_of_nonneg htlo_pos.le 5) (one_div_nonneg.mpr zero_lt_two.le)))
                (Real.exp_pos (-t_lo))
              rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
              unfold orientSign; rw [show t_lo - (k : ℝ) = -(1 / 2) by dsimp only [t_lo]; rw [sub_sub_cancel_left]]
              exact (add_lt_add_of_le_of_lt le_rfl hmul).trans_eq (neg_add_cancel _)
            have ht_gt : t_lo < tstar := by
              by_contra hle; rw [not_lt] at hle; rcases eq_or_lt_of_le hle with heq | hlt
              · rw [← heq] at hsign_lo; exact hsign_lo.ne hsign0
              · exact lt_asymm (hsign_pos t_lo hlt) hsign_lo
            have hkm1 : (0 : ℝ) ≤ (k : ℝ) - 1 := sub_nonneg.mpr (le_trans one_le_two
              ((by exact_mod_cast (Nat.ble_eq.mp (rfl : Nat.ble 2 7 = true)) : (2 : ℝ) ≤ 7).trans hkR))
            have ht_lt_k : tstar < (k : ℝ) := by
              by_contra hle; rw [not_lt] at hle; unfold orientSign at hsign0
              exact (add_pos_of_nonneg_of_pos (sub_nonneg.mpr hle) (mul_pos (add_pos_of_pos_of_nonneg hk_pos
                (mul_nonneg hkm1 ht_pos.le)) (Real.exp_pos (-tstar)))).ne' hsign0
            let u : ℝ := Real.exp (-tstar); have hu_pos : 0 < u := Real.exp_pos _
            have h1u_pos : 0 < 1 - u := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht_pos))
            have hco_eq : cOrient k = (tstar / (k : ℝ)) / (1 - u) ^ (k - 1) := by
              rw [(hmin tstar ht_pos).1]; unfold orientCurveT
              have hnum : 1 - (1 + tstar) * u = (tstar / (k : ℝ)) * (1 - u) := by
                have heq1 : (k : ℝ) * (1 - (1 + tstar) * u) = tstar * (1 - u) := by
                  rw [mul_one_sub (k : ℝ), add_mul 1 tstar, one_mul, mul_add (k : ℝ) _ (tstar * u),
                    ← mul_assoc (k : ℝ) tstar u, mul_comm (k : ℝ) tstar, mul_one_sub tstar u]
                  have h2 : (tstar - tstar * u) - ((k : ℝ) - ((k : ℝ) * u + tstar * (k : ℝ) * u)) =
                      tstar - (k : ℝ) + ((k : ℝ) + ((k : ℝ) - 1) * tstar) * u := by
                    let m1 : ℝ := -1; have hm1 (x : ℝ) : -x = m1 * x := (neg_one_mul x).symm
                    simp only [add_mul, sub_eq_add_neg, neg_add, neg_neg]; simp only [hm1]; ac_rfl
                  exact (sub_eq_zero.mp (h2.trans hsign0)).symm
                rw [div_mul_eq_mul_div, ← heq1, mul_div_cancel_left₀ _ hk_pos.ne']
              have hpow_split : (1 - u) ^ k = (1 - u) ^ (k - 1) * (1 - u) := by
                rw [← pow_succ, Nat.sub_add_cancel (le_trans (Nat.zero_lt_succ 2) hk)]
              dsimp only [u] at h1u_pos hnum hpow_split ⊢
              rw [hnum, hpow_split, div_mul_eq_div_div_swap, mul_div_cancel_right₀ _ h1u_pos.ne']
            have hinv_ge : 1 + ((k : ℝ) - 1) * u ≤ 1 / (1 - u) ^ (k - 1) := by
              have h1 : 1 + u ≤ 1 / (1 - u) := by
                rw [le_div_iff₀ h1u_pos, one_add_mul, mul_one_sub, ← sq, sub_add_sub_cancel]
                exact sub_le_self 1 (sq_nonneg u)
              have h2 := pow_le_pow_left₀ (add_nonneg zero_le_one hu_pos.le) h1 (k - 1)
              have hbern := one_add_mul_le_pow (le_trans (neg_nonpos.mpr zero_lt_two.le) hu_pos.le) (k - 1)
              rw [Nat.cast_sub (le_trans (Nat.zero_lt_succ 2) hk), Nat.cast_one] at hbern
              rw [one_div, inv_pow, ← one_div] at h2; exact hbern.trans h2
            have hts_k : tstar / (k : ℝ) = 1 - (1 + (((k : ℝ) - 1) / (k : ℝ)) * tstar) * u := by
              have hmul_eq : tstar = (k : ℝ) - ((k : ℝ) + ((k : ℝ) - 1) * tstar) * u := sub_eq_zero.mp
                ((show tstar - ((k : ℝ) - ((k : ℝ) + ((k : ℝ) - 1) * tstar) * u) =
                    tstar - (k : ℝ) + ((k : ℝ) + ((k : ℝ) - 1) * tstar) * u by
                  simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl).trans hsign0)
              conv_lhs => rw [hmul_eq]
              rw [sub_div, div_self hk_pos.ne', mul_div_right_comm, add_div, div_self hk_pos.ne', div_mul_eq_mul_div]
            have hprod_ge : 1 - (1 + (k : ℝ) ^ 2 * u) * u ≤ cOrient k := by
              have hhmul := mul_le_mul_of_nonneg_left hinv_ge (div_pos ht_pos hk_pos).le
              rw [hco_eq, div_eq_mul_one_div]; rw [hts_k] at hhmul ⊢; refine le_trans ?_ hhmul
              let A : ℝ := 1 + (((k : ℝ) - 1) / (k : ℝ)) * tstar; let B : ℝ := (k : ℝ) - 1
              have hAk : A ≤ (k : ℝ) := by
                have hkm : (((k : ℝ) - 1) / (k : ℝ)) * tstar ≤ (k : ℝ) - 1 := by
                  rw [div_mul_eq_mul_div, mul_div_assoc]
                  exact mul_le_of_le_one_right hkm1 ((div_le_one hk_pos).mpr ht_lt_k.le)
                dsimp only [A]; exact (add_le_add le_rfl hkm).trans_eq (add_sub_cancel 1 (k : ℝ))
              have h1AB : 0 ≤ 1 - (A - B) := sub_nonneg.mpr
                (sub_le_iff_le_add.mpr (hAk.trans_eq (add_sub_cancel 1 (k : ℝ)).symm))
              have hk2_AB : 0 ≤ (k : ℝ) ^ 2 - A * B := by
                dsimp only [B]; refine sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hAk hkm1).trans
                  (by rw [sq]; exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hk_pos.le))
              have hdiff : (1 - A * u) * (1 + B * u) - (1 - (1 + (k : ℝ) ^ 2 * u) * u) =
                  (1 - (A - B)) * u + ((k : ℝ) ^ 2 - A * B) * u ^ 2 := by
                simp only [sq, mul_add, add_mul, one_mul, mul_one, sub_eq_add_neg, neg_add, neg_neg, neg_mul]
                have hcan (a b c d e : ℝ) : (1 + a + (b + c)) + (-1 + (d + e)) = (1 + -1) + (a + b + c + d + e) := by
                  ac_rfl
                have hre (a b c d e : ℝ) : a + b + c + d + e = d + (a + b) + (e + c) := by ac_rfl
                rw [hcan, add_neg_cancel, zero_add, show -(A * u * (B * u)) = -(A * B * (u * u)) from
                  congrArg Neg.neg (by ac_rfl), mul_assoc ((k : ℝ) * (k : ℝ)) u u]; exact hre _ _ _ _ _
              dsimp only [A, B] at hdiff
              exact sub_nonneg.mp (hdiff ▸ add_nonneg (mul_nonneg h1AB hu_pos.le) (mul_nonneg hk2_AB (sq_nonneg u)))
            have hu_exp : u ≤ Real.exp (1 / 2) * Real.exp (-(k : ℝ)) := by
              have h1 : -tstar ≤ 1 / 2 - (k : ℝ) := (neg_lt_neg ht_gt).le.trans_eq (neg_sub (k : ℝ) (1 / 2))
              have h2 := Real.exp_le_exp.mpr h1; rwa [sub_eq_add_neg (1 / 2 : ℝ), Real.exp_add] at h2
            have hehalf : Real.exp (1 / 2 : ℝ) ≤ 165 / 100 := by
              simpa only [Nat.cast_one, Nat.cast_ofNat] using
                expUnit_hi_nat 1 2 165 100 zero_lt_two (nat_pos_of_ble rfl) rfl rfl
            have hk2_exp : (k : ℝ) ^ 2 * Real.exp (-(k : ℝ)) ≤ 1 / 10 := by
              have hq := dp08_exp_quad_of_bool 7 1 7 1 1 490 140 10 Nat.zero_lt_one Nat.zero_lt_one hs0 rfl
              simp only [Nat.cast_one, div_one, one_mul, Nat.cast_ofNat] at hq
              have hp_eq : 10 * (s + 7) ^ 2 = (490 : ℝ) + 140 * s + 10 * s ^ 2 := by
                rw [add_sq, mul_add, mul_add, mul_right_comm 2 s 7, ← mul_assoc (10 : ℝ) (2 * 7) s,
                  show (10 : ℝ) * (2 * 7) = 140 by norm_cast, show (10 : ℝ) * 7 ^ 2 = 490 by norm_cast,
                  add_comm (10 * s ^ 2 + 140 * s) 490, add_comm (10 * s ^ 2) (140 * s), ← add_assoc]
              have hp : 10 * (k : ℝ) ^ 2 ≤ Real.exp (k : ℝ) := by
                rw [hk_eq, hp_eq]; exact hq.trans (hk_eq ▸ Real.sum_le_exp_of_nonneg hk_pos.le 7)
              rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_div_mul_eq_div,
                le_div_iff₀ (ofNat_pos_R 10), mul_comm ((k : ℝ) ^ 2) 10]
            have hk2u : (k : ℝ) ^ 2 * u ≤ (165 / 1000 : ℝ) :=
              (mul_le_mul_of_nonneg_left hu_exp (sq_nonneg (k : ℝ))).trans (by
                rw [mul_left_comm ((k : ℝ) ^ 2) (Real.exp (1 / 2))]
                exact (mul_le_mul hehalf hk2_exp (mul_nonneg (sq_nonneg (k : ℝ)) (Real.exp_pos _).le)
                  (div_nonneg (ofNat_pos_R 165).le (ofNat_pos_R 100).le)).trans_eq
                  (by rw [div_mul_div_comm, mul_one, show (100 : ℝ) * 10 = 1000 by norm_cast]))
            have hfinal_u : (1 + (k : ℝ) ^ 2 * u) * u ≤ 2 * Real.exp (-(k : ℝ)) := by
              have h1 := mul_le_mul (add_le_add le_rfl hk2u)
                (hu_exp.trans (mul_le_mul_of_nonneg_right hehalf (Real.exp_pos _).le))
                hu_pos.le (add_nonneg zero_le_one (div_nonneg (ofNat_pos_R 165).le (ofNat_pos_R 1000).le))
              have hnum : (1 + 165 / 1000 : ℝ) * (165 / 100 : ℝ) ≤ 2 := by
                rw [show (1 : ℝ) + 165 / 1000 = 1165 / 1000 by rw [← div_self (ofNat_ne0_R 1000), ← add_div,
                  show (1000 : ℝ) + 165 = 1165 by norm_cast], div_mul_div_comm]; exact qle1 (1165 * 165) (1000 * 100) 2
              exact h1.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hnum (Real.exp_pos _).le)
            exact (sub_le_sub_left hfinal_u 1).trans hprod_ge

end F2StaticRetrievalDP08

end PNP.BucketizedCuckooAndF2RetrievalCore
