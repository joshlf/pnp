/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.DS07Depth3RankBoundCore
import PNP.DS07LinearTwoQueryLDCCore

/-!
# Dvir–Shpilka (2007): Deterministic Depth-3 PIT, Hadamard Tightness, & Sharpness Witnesses

This module builds on `PNP.DS07LinearTwoQueryLDCCore` and `PNP.DS07Depth3RankBoundCore` to
establish the flagship theorems, deterministic quasipolynomial-time Polynomial Identity Testing
(PIT) reduction, asymptotic rank-bound envelope, sharpness constructions, and kernel-checked
concrete witnesses for Zeev Dvir and Amir Shpilka,
*Locally Decodable Codes with Two Queries and Polynomial Identity Testing for Depth 3 Circuits*,
*SIAM Journal on Computing* **36**(5):1404–1434 (January 2007), `doi:10.1137/05063605x`
(preliminary version in *STOC '05*, pp. 592–601, `doi:10.1145/1060590.1060678`).

## Mathematical Architecture

1. **Flagship Theorems & Polylogarithmic Rank Envelope (Section 1):**
   - `ds07_two_query_ldc_exp_lower_bound`: unconditional `2`-query linear LDC exponential length
     lower bound `2 ^ ((p * n + q - 1) / q - 1) ≤ m` over any field `𝔽`.
   - `ds07_sps3_rank_log_bound` & `ds07_sps_k_rank_bound_theorem`: unconditional `O(log d)` rank
     bound for `ΣΠΣ(3, d)` and inductive `ds07RankBound k d` bound for `ΣΠΣ(k, d)` (`k ≥ 2`).
   - `ds07RankBound_polylog_envelope`: explicit polylogarithmic upper bound proving
     `ds07RankBound k d ≤ ds07PolylogConst k * (Nat.log 2 d + 1) ^ (k - 2)` for all `k ≥ 2`.

2. **Deterministic Quasipolynomial-Time Depth-3 PIT (Section 2):**
   - `ds07_depth3_pit_high_rank_nonzero`: any simple, minimal `ΣΠΣ(k, d)` circuit (`k ≥ 2`) with
     `ds07RankBound k d < C.rank` is guaranteed nonzero (`¬ C.IsZero`).
   - `sps_project_to_rank_vars`: any `ΣΠΣ(k, d)` circuit `C` in `n` variables of rank `r` projects
     faithfully to an `r`-variable circuit `C_proj` (`C_proj.IsZero ↔ C.IsZero`) via a coordinate
     splitting of `C.spanSubspace`, with explicit evaluation pullback `C_proj.eval y = C.eval (lift y)`.
   - `mvPoly_ne_zero_exists_grid_eval_ne_zero`: multivariate grid hitting-set lemma over any field
     `𝔽` and subset `S : Finset 𝔽` with `P.totalDegree < S.card`.
   - `ds07_depth3_pit_via_rank_bound`: combines the high-rank non-zero certificate with low-rank
     dimension reduction + deterministic grid hitting set of size `≤ S.card ^ (ds07RankBound k d)`.

3. **Sharpness Constructions (Section 3):**
   - **Hadamard `2`-LDC Tightness (`hadamardTwoLDC`, `hadamardTwoLDC_density_one_third`):**
     Over `ZMod 2`, constructs the explicit `n`-bit Hadamard `2`-LDC of length `m = 2 ^ n - 1`
     with exact matching size `2 ^ (n - 1) - 1` per coordinate (`δ ≥ 1/3` for all `n ≥ 2`),
     proving our `2^{Ω(δ n)}` lower bound is tight up to the exponent constant.
   - **Simplicity Necessity (`nonSimpleZeroSPS3`, `nonSimpleZeroSPS3_exceeds_rank_bound`):**
     For every `n ≥ 1`, constructs a minimal, identically-zero, non-simple `ΣΠΣ(3, n)` circuit
     over `ℚ` of exact rank `n`, strictly exceeding `ds07RankBound 3 n` at `n = 64`.
   - **Minimality Necessity (`nonMinimalZeroSPS4`, `nonMinimalZeroSPS4_exceeds_rank_bound`):**
     For every `n ≥ 1`, constructs a simple, identically-zero, non-minimal `ΣΠΣ(4, n)` circuit
     over `ℚ` of exact rank `2 * n`, showing minimality is also strictly necessary.

4. **Kernel-Checked Concrete Witnesses (Section 4):**
   Concrete `decide` and `ring` witnesses verifying the `n = 2` (`m = 3`) and `n = 3` (`m = 7`)
   Hadamard `2`-LDC matching bounds, concrete `ds07RankBound` values, and the canonical simple
   minimal zero `ΣΠΣ(3, 2)` identity `(x + y)(x - y) - x^2 + y^2 = 0` over `ℚ`.
-/

set_option autoImplicit false

namespace PNP.DS07Depth3PITAndSharpnessTheorem

open Finset Submodule MvPolynomial
open PNP.DS07LinearTwoQueryLDCCore
open PNP.DS07Depth3RankBoundCore

/-! ## Section 1: Flagship Theorem Packaging & Polylogarithmic Envelope -/

/-- **Flagship Theorem 1 (`ds07_two_query_ldc_exp_lower_bound`):**
For any field `𝔽`, message dimension `n`, codeword length `m > 0`, and `2`-query linear locally
decodable code `C : LinearTwoLDC 𝔽 n m` of rational matching density at least `p / q`
(`0 < q`, `p * m ≤ q * |C.matching i|`), both the logarithmic dimension bound
`p * n ≤ q * (Nat.log 2 m + 1)` and the exponential length bound
`2 ^ ((p * n + q - 1) / q - 1) ≤ m` hold unconditionally. -/
theorem ds07_two_query_ldc_exp_lower_bound {𝔽 : Type*} [Field 𝔽] {n m p q : ℕ}
    (C : LinearTwoLDC 𝔽 n m) (hm : 0 < m) (hd : C.HasDensity p q) :
    p * n ≤ q * (Nat.log 2 m + 1) ∧ 2 ^ ((p * n + q - 1) / q - 1) ≤ m :=
  ⟨ds07_two_query_ldc_log_bound C hm hd, ds07_two_query_ldc_exp_lb C hm hd⟩

/-- **Flagship Theorem 2a (`ds07_sps3_rank_log_bound`):**
Over any field `𝔽`, every simple, minimal, identically-zero `ΣΠΣ(3, d)` circuit satisfies
`C.rank ≤ 3 * (Nat.log 2 (3 * d) + 1)`. -/
theorem ds07_sps3_rank_log_bound {𝔽 : Type*} [Field 𝔽] {n d : ℕ}
    (C : SPSCircuit 𝔽 n 3 d) (hzero : C.IsZero) (hsimp : C.IsSimple) (hmin : C.IsMinimal) :
    C.rank ≤ 3 * (Nat.log 2 (3 * d) + 1) := by
  have h := ds07_sps3_rank_bound C hzero hsimp hmin
  split_ifs at h with hd
  · omega
  · exact h

/-- **Flagship Theorem 2b (`ds07_sps_k_rank_bound_theorem`):**
Over any field `𝔽` and every `k ≥ 2`, every simple, minimal, identically-zero `ΣΠΣ(k, d)` circuit
satisfies `C.rank ≤ ds07RankBound k d`. -/
theorem ds07_sps_k_rank_bound_theorem {𝔽 : Type*} [Field 𝔽] {n k d : ℕ}
    (hk : 2 ≤ k) (C : SPSCircuit 𝔽 n k d)
    (hzero : C.IsZero) (hsimp : C.IsSimple) (hmin : C.IsMinimal) :
    C.rank ≤ ds07RankBound k d :=
  ds07_sps_k_rank_bound hk C hzero hsimp hmin

/-- Explicit `k`-dependent leading constant `ds07PolylogConst k` witnessing that
`ds07RankBound k d ≤ ds07PolylogConst k * (Nat.log 2 d + 1) ^ (k - 2)` for all `k ≥ 2`. -/
def ds07PolylogConst : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | 3 => 24
  | k + 4 => (k + 4) * 2 ^ (k + 3) * (5 * ds07PolylogConst (k + 3))

/-- `ds07PolylogConst k ≥ 2 * k * (k + 1)` for all `k ≥ 3`. -/
theorem ds07PolylogConst_ge_quad : ∀ k : ℕ, 3 ≤ k → 2 * k * (k + 1) ≤ ds07PolylogConst k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    match k with
    | 0 => omega
    | 1 => omega
    | 2 => decide
    | k' + 3 =>
      have hprev := ih (by omega)
      simp only [ds07PolylogConst]
      have hpow : 8 ≤ 2 ^ (k' + 3) := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (k' + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h5 : 10 * (k' + 3) * (k' + 4) ≤ 5 * ds07PolylogConst (k' + 3) := by
        calc 10 * (k' + 3) * (k' + 4)
            = 5 * (2 * (k' + 3) * (k' + 3 + 1)) := by ring
          _ ≤ 5 * ds07PolylogConst (k' + 3) := Nat.mul_le_mul_left 5 hprev
      have hmul : 8 * (10 * (k' + 3) * (k' + 4)) ≤
          2 ^ (k' + 3) * (5 * ds07PolylogConst (k' + 3)) := Nat.mul_le_mul hpow h5
      have hk4 : 1 ≤ k' + 4 := by omega
      calc 2 * (k' + 3 + 1) * (k' + 3 + 1 + 1)
          = (k' + 4) * (2 * (k' + 5)) := by ring
        _ ≤ (k' + 4) * (80 * (k' + 3)) := Nat.mul_le_mul_left _ (by omega)
        _ = (k' + 4) * (8 * (10 * (k' + 3) * 1)) := by ring
        _ ≤ (k' + 4) * (8 * (10 * (k' + 3) * (k' + 4))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hk4))
        _ ≤ (k' + 4) * (2 ^ (k' + 3) * (5 * ds07PolylogConst (k' + 3))) :=
            Nat.mul_le_mul_left _ hmul
        _ = (k' + 4) * 2 ^ (k' + 3) * (5 * ds07PolylogConst (k' + 3)) := by ring

/-- Auxiliary `Nat.log 2 (a * d)` bound: `Nat.log 2 (a * d) + 1 ≤ (a + 1) * (Nat.log 2 d + 1)`. -/
theorem log2_mul_add_one_le (a d : ℕ) :
    Nat.log 2 (a * d) + 1 ≤ (a + 1) * (Nat.log 2 d + 1) := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hd : d = 0
    · subst hd; simp
    · have hpow_a : a < 2 ^ a := Nat.lt_two_pow_self
      have hpow_d : d < 2 ^ (Nat.log 2 d + 1) := Nat.lt_pow_succ_log_self (by norm_num) d
      have hmul : a * d < 2 ^ (a + (Nat.log 2 d + 1)) := by
        rw [pow_add]
        exact Nat.mul_lt_mul_of_lt_of_lt hpow_a hpow_d
      have hlog : Nat.log 2 (a * d) < a + (Nat.log 2 d + 1) :=
        Nat.log_lt_of_lt_pow (Nat.mul_ne_zero ha hd) hmul
      have hlin : a + (Nat.log 2 d + 1) ≤ (a + 1) * (Nat.log 2 d + 1) := by
        nlinarith [Nat.zero_le (Nat.log 2 d)]
      omega

/-- Coupled polylogarithmic upper-bound envelope for `ds07RankBound k d` and `ds07DivisorBound k d`. -/
theorem ds07Bounds_polylog_envelope :
    ∀ k : ℕ, 2 ≤ k → ∀ d : ℕ,
      ds07RankBound k d ≤ ds07PolylogConst k * (Nat.log 2 d + 1) ^ (k - 2) ∧
      ds07DivisorBound k d ≤ 5 * ds07PolylogConst k * (Nat.log 2 d + 1) ^ (k - 1) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    match k with
    | 0 => omega
    | 1 =>
      intro d
      refine ⟨by simp [ds07RankBound, ds07Bounds], ?_⟩
      simp only [ds07DivisorBound, ds07Bounds, ds07PolylogConst, show 1 + 1 - 1 = 1 by rfl, pow_one]
      split_ifs with hd
      · exact Nat.zero_le _
      · have hlog2 := log2_mul_add_one_le 2 d
        omega
    | 2 =>
      intro d
      set L := Nat.log 2 d + 1
      have hLpos : 1 ≤ L := Nat.succ_pos _
      have hR3 : ds07RankBound 3 d ≤ ds07PolylogConst 3 * L ^ 1 := by
        simp only [ds07RankBound, ds07Bounds, ds07PolylogConst, pow_one]
        split_ifs with hd
        · exact Nat.zero_le _
        · have hlog3 := log2_mul_add_one_le 3 d
          omega
      refine ⟨hR3, ?_⟩
      by_cases hd : d = 0
      · subst hd
        rw [ds07DivisorBound_zero]
        exact Nat.zero_le _
      · rw [ds07DivisorBound_eq_of_ge_three (by omega) (Nat.pos_of_ne_zero hd)]
        have hLleL2 : L ≤ L ^ 2 := by
          calc L = L * 1 := (mul_one L).symm
            _ ≤ L * L := Nat.mul_le_mul_left L hLpos
            _ = L ^ 2 := by ring
        have hlog2 : Nat.log 2 (2 * d) + 1 ≤ 3 * L := log2_mul_add_one_le 2 d
        have hlog3 : Nat.log 2 (3 * d) + 1 ≤ 4 * L := log2_mul_add_one_le 3 d
        have hf2 : ds07DivisorBound 2 d ≤ 6 * L := by
          simp only [ds07DivisorBound, ds07Bounds, hd, ↓reduceIte]
          omega
        have hr3_12 : ds07RankBound 3 d ≤ 12 * L := by
          simp only [ds07RankBound, ds07Bounds, hd, ↓reduceIte]
          omega
        have hterm1 : L * (ds07RankBound 3 d + 1) ≤ 13 * L ^ 2 := by nlinarith
        have hterm2 : 2 ^ 3 * ds07DivisorBound 2 d ≤ 48 * L ^ 2 := by nlinarith
        have hterm3 : 2 * 3 * (Nat.log 2 (3 * d) + 1) ≤ 24 * L ^ 2 := by nlinarith
        have h5c : 5 * ds07PolylogConst 3 = 120 := by decide
        have h21 : (2 + 1 : ℕ) = 3 := rfl
        simp only [h21, show (3 - 1 : ℕ) = 2 by rfl, h5c]
        have hLdef : Nat.log 2 d + 1 = L := rfl
        rw [hLdef]
        omega
    | k' + 3 =>
      intro d
      have hprev := ih (by omega) d
      set L := Nat.log 2 d + 1
      have hLpos : 1 ≤ L := Nat.succ_pos _
      have hRk : ds07RankBound (k' + 4) d ≤ ds07PolylogConst (k' + 4) * L ^ (k' + 2) := by
        rw [ds07RankBound_eq_of_ge_four (by omega)]
        have hFprev := hprev.2
        simp only [show k' + 3 - 1 = k' + 2 by omega] at hFprev ⊢
        calc (k' + 4) * 2 ^ (k' + 3) * ds07DivisorBound (k' + 3) d
            ≤ (k' + 4) * 2 ^ (k' + 3) * (5 * ds07PolylogConst (k' + 3) * L ^ (k' + 2)) :=
              Nat.mul_le_mul_left _ hFprev
          _ = ds07PolylogConst (k' + 4) * L ^ (k' + 2) := by
              simp only [ds07PolylogConst]
              ring
      refine ⟨hRk, ?_⟩
      by_cases hd : d = 0
      · subst hd
        rw [ds07DivisorBound_zero]
        exact Nat.zero_le _
      · rw [ds07DivisorBound_eq_of_ge_three (by omega) (Nat.pos_of_ne_zero hd)]
        have hLpow : 1 ≤ L ^ (k' + 2) := Nat.one_le_pow _ _ hLpos
        have hquad := ds07PolylogConst_ge_quad (k' + 4) (by omega)
        have hCpos : 1 ≤ ds07PolylogConst (k' + 4) := by nlinarith
        have hterm1 : L * (ds07RankBound (k' + 4) d + 1) ≤
            2 * ds07PolylogConst (k' + 4) * L ^ (k' + 3) := by
          have h1 : ds07RankBound (k' + 4) d + 1 ≤
              2 * ds07PolylogConst (k' + 4) * L ^ (k' + 2) := by
            have hCL : 1 ≤ ds07PolylogConst (k' + 4) * L ^ (k' + 2) := Nat.mul_pos hCpos hLpow
            have h2 : 2 * ds07PolylogConst (k' + 4) * L ^ (k' + 2) =
                ds07PolylogConst (k' + 4) * L ^ (k' + 2) +
                ds07PolylogConst (k' + 4) * L ^ (k' + 2) := by ring
            omega
          calc L * (ds07RankBound (k' + 4) d + 1)
              ≤ L * (2 * ds07PolylogConst (k' + 4) * L ^ (k' + 2)) := Nat.mul_le_mul_left L h1
            _ = 2 * ds07PolylogConst (k' + 4) * L ^ (k' + 3) := by ring
        have hterm2 : 2 ^ (k' + 4) * ds07DivisorBound (k' + 3) d ≤
            2 * ds07PolylogConst (k' + 4) * L ^ (k' + 3) := by
          have hle_R : 2 ^ (k' + 4) * ds07DivisorBound (k' + 3) d ≤
              2 * ds07RankBound (k' + 4) d := by
            rw [ds07RankBound_eq_of_ge_four (by omega)]
            have hpow : 2 ^ (k' + 4) = 2 * 2 ^ (k' + 3) := by rw [pow_succ']
            rw [hpow, show k' + 4 - 1 = k' + 3 by omega]
            have hk1 : 1 ≤ k' + 4 := by omega
            calc 2 * 2 ^ (k' + 3) * ds07DivisorBound (k' + 3) d
                = 2 * (1 * 2 ^ (k' + 3) * ds07DivisorBound (k' + 3) d) := by ring
              _ ≤ 2 * ((k' + 4) * 2 ^ (k' + 3) * ds07DivisorBound (k' + 3) d) :=
                  Nat.mul_le_mul_left 2
                    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk1))
          have hLpow_le : L ^ (k' + 2) ≤ L ^ (k' + 3) :=
            Nat.pow_le_pow_right hLpos (by omega)
          calc 2 ^ (k' + 4) * ds07DivisorBound (k' + 3) d
              ≤ 2 * ds07RankBound (k' + 4) d := hle_R
            _ ≤ 2 * (ds07PolylogConst (k' + 4) * L ^ (k' + 2)) := Nat.mul_le_mul_left 2 hRk
            _ ≤ 2 * (ds07PolylogConst (k' + 4) * L ^ (k' + 3)) :=
                Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hLpow_le)
            _ = 2 * ds07PolylogConst (k' + 4) * L ^ (k' + 3) := by ring
        have hterm3 : 2 * (k' + 4) * (Nat.log 2 ((k' + 4) * d) + 1) ≤
            ds07PolylogConst (k' + 4) * L ^ (k' + 3) := by
          have hlogk := log2_mul_add_one_le (k' + 4) d
          have hL_le : L ≤ L ^ (k' + 3) := by
            calc L = L ^ 1 := (pow_one L).symm
              _ ≤ L ^ (k' + 3) := Nat.pow_le_pow_right hLpos (by omega)
          calc 2 * (k' + 4) * (Nat.log 2 ((k' + 4) * d) + 1)
              ≤ 2 * (k' + 4) * ((k' + 4 + 1) * L) := Nat.mul_le_mul_left _ hlogk
            _ = 2 * (k' + 4) * (k' + 4 + 1) * L := by ring
            _ ≤ ds07PolylogConst (k' + 4) * L ^ (k' + 3) := Nat.mul_le_mul hquad hL_le
        have hsplit : 5 * ds07PolylogConst (k' + 4) * L ^ (k' + 3) =
            2 * ds07PolylogConst (k' + 4) * L ^ (k' + 3) +
            2 * ds07PolylogConst (k' + 4) * L ^ (k' + 3) +
            ds07PolylogConst (k' + 4) * L ^ (k' + 3) := by ring
        have hk4_eq : k' + 3 + 1 = k' + 4 := rfl
        have hksub : k' + 4 - 1 = k' + 3 := by omega
        have hLdef : Nat.log 2 d + 1 = L := rfl
        rw [hk4_eq, hksub, hLdef, hsplit]
        omega

/-- **Polylogarithmic Rank Envelope (`ds07RankBound_polylog_envelope`):**
For every `k ≥ 2` and every degree `d`,
`ds07RankBound k d ≤ ds07PolylogConst k * (Nat.log 2 d + 1) ^ (k - 2)`. -/
theorem ds07RankBound_polylog_envelope {k : ℕ} (hk : 2 ≤ k) (d : ℕ) :
    ds07RankBound k d ≤ ds07PolylogConst k * (Nat.log 2 d + 1) ^ (k - 2) :=
  (ds07Bounds_polylog_envelope k hk d).1

/-! ## Section 2: Deterministic Quasipolynomial-Time Depth-3 PIT -/

/-- **High-Rank Non-Zero Certificate (`ds07_depth3_pit_high_rank_nonzero`):**
Any simple, minimal `ΣΠΣ(k, d)` circuit (`k ≥ 2`) whose rank strictly exceeds `ds07RankBound k d`
is unconditionally nonzero (`¬ C.IsZero`). -/
theorem ds07_depth3_pit_high_rank_nonzero {𝔽 : Type*} [Field 𝔽] {n k d : ℕ}
    (hk : 2 ≤ k) (C : SPSCircuit 𝔽 n k d) (hsimp : C.IsSimple) (hmin : C.IsMinimal)
    (hrank : ds07RankBound k d < C.rank) :
    ¬ C.IsZero := by
  intro hzero
  have hle := ds07_sps_k_rank_bound hk C hzero hsimp hmin
  omega

/-- **Multivariate Grid Hitting-Set Lemma (`mvPoly_ne_zero_exists_grid_eval_ne_zero`):**
Over any field `𝔽`, if `P : MvPolynomial (Fin r) 𝔽` is nonzero and `S : Finset 𝔽` satisfies
`P.totalDegree < S.card`, then there exists a grid point `x : Fin r → 𝔽` with `∀ i, x i ∈ S` such
that `MvPolynomial.eval x P ≠ 0`. -/
theorem mvPoly_ne_zero_exists_grid_eval_ne_zero {𝔽 : Type*} [Field 𝔽] :
    ∀ {r : ℕ} (P : MvPolynomial (Fin r) 𝔽), P ≠ 0 →
      ∀ (S : Finset 𝔽), P.totalDegree < S.card →
      ∃ x : Fin r → 𝔽, (∀ i : Fin r, x i ∈ S) ∧ MvPolynomial.eval x P ≠ 0 := by
  intro r
  induction r with
  | zero =>
    intro P hP S _
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    intro h0
    apply hP
    have hconst := MvPolynomial.eq_C_of_isEmpty P
    rw [hconst] at h0 ⊢
    simp only [MvPolynomial.eval_C] at h0
    rw [h0, map_zero]
  | succ r ih =>
    intro P hP S hdeg
    let Q : Polynomial (MvPolynomial (Fin r) 𝔽) := MvPolynomial.finSuccEquiv 𝔽 r P
    have hQnz : Q ≠ 0 :=
      fun h0 => hP ((MvPolynomial.finSuccEquiv 𝔽 r).injective (by simpa [Q] using h0))
    have hLCnz : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hQnz
    have hLCdeg : Q.leadingCoeff.totalDegree + Q.natDegree ≤ P.totalDegree := by
      have hdeg_le : Q.leadingCoeff.totalDegree ≤ P.totalDegree - Q.natDegree := by
        rw [MvPolynomial.totalDegree]
        apply Finset.sup_le
        intro s hs
        have hne_s : Q.leadingCoeff.coeff s ≠ 0 := MvPolynomial.mem_support_iff.1 hs
        let s' : Fin (r + 1) →₀ ℕ := Finsupp.cons Q.natDegree s
        have hcoeff_s' : P.coeff s' = Q.leadingCoeff.coeff s := by
          rw [Polynomial.leadingCoeff]
          exact (MvPolynomial.finSuccEquiv_coeff_coeff s P Q.natDegree).symm
        have hs'mem : s' ∈ P.support := MvPolynomial.mem_support_iff.2 (by rwa [hcoeff_s'])
        have hsum_s' : s'.sum (fun _ e => e) = Q.natDegree + s.sum (fun _ e => e) := by
          simp [s', Finsupp.sum_cons]
        have hle_sup : s'.sum (fun _ e => e) ≤ P.totalDegree :=
          Finset.le_sup (f := fun m : Fin (r + 1) →₀ ℕ => m.sum (fun _ e => e)) hs'mem
        rw [hsum_s'] at hle_sup
        omega
      have hQdeg_le : Q.natDegree ≤ P.totalDegree := by
        have hs_ne : Q.leadingCoeff.support.Nonempty := MvPolynomial.support_nonempty.2 hLCnz
        rcases hs_ne with ⟨s, hs⟩
        have hne_s : Q.leadingCoeff.coeff s ≠ 0 := MvPolynomial.mem_support_iff.1 hs
        let s' : Fin (r + 1) →₀ ℕ := Finsupp.cons Q.natDegree s
        have hcoeff_s' : P.coeff s' = Q.leadingCoeff.coeff s := by
          rw [Polynomial.leadingCoeff]
          exact (MvPolynomial.finSuccEquiv_coeff_coeff s P Q.natDegree).symm
        have hs'mem : s' ∈ P.support := MvPolynomial.mem_support_iff.2 (by rwa [hcoeff_s'])
        have hsum_s' : s'.sum (fun _ e => e) = Q.natDegree + s.sum (fun _ e => e) := by
          simp [s', Finsupp.sum_cons]
        have hle_sup : s'.sum (fun _ e => e) ≤ P.totalDegree :=
          Finset.le_sup (f := fun m : Fin (r + 1) →₀ ℕ => m.sum (fun _ e => e)) hs'mem
        rw [hsum_s'] at hle_sup
        omega
      omega
    have hLC_lt : Q.leadingCoeff.totalDegree < S.card := by omega
    obtain ⟨y, hyS, hyNz⟩ := ih Q.leadingCoeff hLCnz S hLC_lt
    let q : Polynomial 𝔽 := Q.map (MvPolynomial.eval y)
    have hq_coeff : q.coeff Q.natDegree ≠ 0 := by
      rw [Polynomial.coeff_map, ← Polynomial.leadingCoeff]
      exact hyNz
    have hq_nz : q ≠ 0 := fun h0 => hq_coeff (by rw [h0, Polynomial.coeff_zero])
    have hq_deg : q.natDegree ≤ Q.natDegree := Polynomial.natDegree_map_le
    have hq_deg_lt : q.natDegree < S.card := by omega
    have hex_a : ∃ a ∈ S, q.eval a ≠ 0 := by
      classical
      by_contra hall
      push Not at hall
      have hsub : S ⊆ q.roots.toFinset := by
        intro a ha
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_nz]
        exact hall a ha
      have hcard_le : S.card ≤ q.natDegree :=
        le_trans (Finset.card_le_card hsub)
          (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' q))
      omega
    rcases hex_a with ⟨a, haS, haNz⟩
    refine ⟨Fin.cons a y, fun i => Fin.cases haS hyS i, ?_⟩
    have heval : MvPolynomial.eval (Fin.cons a y) P = q.eval a :=
      MvPolynomial.eval_eq_eval_mv_eval' y a P
    rw [heval]
    exact haNz

/-- The total degree of `linPoly L` is at most `1`. -/
theorem totalDegree_linPoly_le_one {𝔽 : Type*} [Field 𝔽] {n : ℕ} (L : Fin n → 𝔽) :
    (linPoly L).totalDegree ≤ 1 := by
  rw [linPoly]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  apply Finset.sup_le
  intro i _
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X]

/-- The total degree of any `ΣΠΣ(k, d)` circuit polynomial is at most `d`. -/
theorem sps_totalDegree_toMvPoly_le {𝔽 : Type*} [Field 𝔽] {n k d : ℕ}
    (C : SPSCircuit 𝔽 n k d) : C.toMvPoly.totalDegree ≤ d := by
  rw [SPSCircuit.toMvPoly]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  apply Finset.sup_le
  intro i _
  rw [SPSCircuit.gatePoly]
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
  calc ∑ j : Fin d, (linPoly (C.forms i j)).totalDegree
      ≤ ∑ _j : Fin d, 1 := Finset.sum_le_sum (fun j _ => totalDegree_linPoly_le_one (C.forms i j))
    _ = d := by simp

/-- Auxiliary coordinate projection for any explicit splitting
`B : (Fin n → 𝔽) ≃ₗ[𝔽] (Fin r → 𝔽) × (Fin m → 𝔽)` whose first `r` coordinates contain all linear
forms of `C`. -/
theorem sps_project_to_splitting_vars {𝔽 : Type*} [Field 𝔽] {n r m k d : ℕ}
    (C : SPSCircuit 𝔽 n k d)
    (B : (Fin n → 𝔽) ≃ₗ[𝔽] (Fin r → 𝔽) × (Fin m → 𝔽))
    (hforms : ∀ (i : Fin k) (j : Fin d), (B (C.forms i j)).2 = 0) :
    ∃ (C_proj : SPSCircuit 𝔽 r k d) (liftPoint : (Fin r → 𝔽) → (Fin n → 𝔽)),
      (C_proj.IsZero ↔ C.IsZero) ∧
      (∀ y : Fin r → 𝔽, C_proj.eval y = C.eval (liftPoint y)) := by
  let C_proj : SPSCircuit 𝔽 r k d :=
    { coeff := C.coeff
      forms := fun i j => (B (C.forms i j)).1 }
  let liftPoint : (Fin r → 𝔽) → (Fin n → 𝔽) :=
    fun y idx => ∑ t : Fin r, (B (Pi.single idx 1)).1 t * y t
  have hB_single_sum : ∀ (v : Fin n → 𝔽) (t : Fin r),
      ∑ idx : Fin n, v idx * (B (Pi.single idx 1)).1 t = (B v).1 t := by
    intro v t
    have hv : v = ∑ idx : Fin n, v idx • Pi.single idx (1 : 𝔽) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv, map_sum]
    simp only [map_smul, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have heval_eq : ∀ y : Fin r → 𝔽, C_proj.eval y = C.eval (liftPoint y) := by
    intro y
    simp only [SPSCircuit.eval, C_proj]
    refine Finset.sum_congr rfl ?_
    intro i _
    congr 1
    refine Finset.prod_congr rfl ?_
    intro j _
    calc ∑ t : Fin r, (B (C.forms i j)).1 t * y t
        = ∑ t : Fin r,
            (∑ idx : Fin n, C.forms i j idx * (B (Pi.single idx 1)).1 t) * y t := by
          refine Finset.sum_congr rfl ?_
          intro t _
          rw [hB_single_sum]
      _ = ∑ t : Fin r,
            ∑ idx : Fin n, C.forms i j idx * ((B (Pi.single idx 1)).1 t * y t) := by
          refine Finset.sum_congr rfl ?_
          intro t _
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro idx _
          ring
      _ = ∑ idx : Fin n,
            ∑ t : Fin r, C.forms i j idx * ((B (Pi.single idx 1)).1 t * y t) :=
          Finset.sum_comm
      _ = ∑ idx : Fin n, C.forms i j idx * liftPoint y idx := by
          refine Finset.sum_congr rfl ?_
          intro idx _
          rw [← Finset.mul_sum]
  let liftAlg : MvPolynomial (Fin r) 𝔽 →+* MvPolynomial (Fin n) 𝔽 :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun t => linPoly (B.symm (Pi.single t 1, 0)))
  let retractAlg : MvPolynomial (Fin n) 𝔽 →+* MvPolynomial (Fin r) 𝔽 :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun idx => linPoly (B (Pi.single idx 1)).1)
  have hretract_lin : ∀ v : Fin n → 𝔽, retractAlg (linPoly v) = linPoly (B v).1 := by
    intro v
    rw [linPoly, map_sum]
    simp only [map_mul, retractAlg, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', linPoly,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro t _
    rw [← hB_single_sum v t, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro idx _
    rw [map_mul, mul_assoc]
  have hlift_inj : Function.Injective liftAlg := by
    refine Function.LeftInverse.injective (g := retractAlg) ?_
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp [liftAlg, retractAlg]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p t hp =>
      simp only [map_mul, hp]
      congr 1
      simp only [liftAlg, MvPolynomial.eval₂Hom_X', hretract_lin, LinearEquiv.apply_symm_apply]
      rw [linPoly, Finset.sum_eq_single t]
      · simp
      · intro j _ hjt
        simp [Pi.single_eq_of_ne hjt]
      · intro ht
        exact absurd (Finset.mem_univ t) ht
  have hlift_lin : ∀ v : Fin n → 𝔽, (B v).2 = 0 → liftAlg (linPoly (B v).1) = linPoly v := by
    intro v h2
    have hv_eq : v = ∑ t : Fin r, (B v).1 t • B.symm (Pi.single t 1, 0) := by
      apply B.injective
      rw [map_sum]
      simp only [map_smul, LinearEquiv.apply_symm_apply]
      apply Prod.ext
      · funext t
        simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single t]
        · simp
        · intro x _ hxt
          simp [Pi.single_eq_of_ne hxt.symm]
        · intro ht
          exact absurd (Finset.mem_univ t) ht
      · funext q
        simp [Prod.snd_sum, Finset.sum_apply, h2]
    have hlin_sum : ∀ s : Finset (Fin r),
        linPoly (∑ t ∈ s, (B v).1 t • B.symm (Pi.single t 1, 0)) =
          ∑ t ∈ s, MvPolynomial.C ((B v).1 t) * linPoly (B.symm (Pi.single t 1, 0)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, linPoly_add, linPoly_smul, ih]
    conv_rhs => rw [hv_eq, hlin_sum Finset.univ]
    simp [linPoly, liftAlg, map_sum, map_mul]
  have hlift_toMvPoly : liftAlg C_proj.toMvPoly = C.toMvPoly := by
    rw [SPSCircuit.toMvPoly, SPSCircuit.toMvPoly, map_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [SPSCircuit.gatePoly, SPSCircuit.gatePoly, map_mul, map_prod]
    congr 1
    · simp [liftAlg, C_proj]
    · refine Finset.prod_congr rfl ?_
      intro j _
      exact hlift_lin (C.forms i j) (hforms i j)
  refine ⟨C_proj, liftPoint, ?_, heval_eq⟩
  constructor
  · intro h0
    rw [SPSCircuit.IsZero, ← hlift_toMvPoly, h0, map_zero]
  · intro h0
    apply hlift_inj
    rw [hlift_toMvPoly, map_zero]
    exact h0

/-- **Rank-Dimension Coordinate Reduction (`sps_project_to_rank_vars`):**
Every `ΣΠΣ(k, d)` circuit `C` in `n` variables of rank `r := C.rank` projects faithfully to an
`r`-variable circuit `C_proj : SPSCircuit 𝔽 r k d` together with a linear point-lifting map
`liftPoint : (Fin r → 𝔽) → (Fin n → 𝔽)` such that:
1. `C_proj.IsZero ↔ C.IsZero`;
2. `∀ y : Fin r → 𝔽, C_proj.eval y = C.eval (liftPoint y)`. -/
theorem sps_project_to_rank_vars {𝔽 : Type*} [Field 𝔽] {n k d : ℕ}
    (C : SPSCircuit 𝔽 n k d) :
    ∃ (C_proj : SPSCircuit 𝔽 C.rank k d) (liftPoint : (Fin C.rank → 𝔽) → (Fin n → 𝔽)),
      (C_proj.IsZero ↔ C.IsZero) ∧
      (∀ y : Fin C.rank → 𝔽, C_proj.eval y = C.eval (liftPoint y)) := by
  obtain ⟨B, hmemW⟩ := exists_subspace_splitting C.spanSubspace
  exact sps_project_to_splitting_vars C B (fun i j => (hmemW _).1 (Submodule.subset_span ⟨i, j, rfl⟩))

/-- **Flagship Theorem 3 — Deterministic Quasipolynomial-Time Depth-3 PIT
(`ds07_depth3_pit_via_rank_bound`):**
Let `C : SPSCircuit 𝔽 n k d` (`2 ≤ k`) be a simple, minimal `ΣΠΣ(k, d)` circuit over a field `𝔽`,
and let `S : Finset 𝔽` be any subset with `d < S.card`. Then:
1. **High-Rank Case (`ds07RankBound k d < C.rank`):** `¬ C.IsZero` holds unconditionally without
   evaluating `C` at any point.
2. **Low-Rank Case (`C.rank ≤ ds07RankBound k d`):** There exists an explicit deterministic hitting
   set `H : Finset (Fin n → 𝔽)` of cardinality `H.card ≤ S.card ^ (ds07RankBound k d)` such that
   `¬ C.IsZero ↔ ∃ x ∈ H, C.eval x ≠ 0`. -/
theorem ds07_depth3_pit_via_rank_bound {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] {n k d : ℕ}
    (hk : 2 ≤ k) (C : SPSCircuit 𝔽 n k d) (hsimp : C.IsSimple) (hmin : C.IsMinimal)
    (S : Finset 𝔽) (hS : d < S.card) :
    (ds07RankBound k d < C.rank → ¬ C.IsZero) ∧
    (C.rank ≤ ds07RankBound k d →
      ∃ H : Finset (Fin n → 𝔽), H.card ≤ S.card ^ (ds07RankBound k d) ∧
        (¬ C.IsZero ↔ ∃ x ∈ H, C.eval x ≠ 0)) := by
  refine ⟨fun hgt => ds07_depth3_pit_high_rank_nonzero hk C hsimp hmin hgt, fun hle => ?_⟩
  obtain ⟨C_proj, liftPoint, hzero_iff, heval_eq⟩ := sps_project_to_rank_vars C
  let grid : Finset (Fin C.rank → 𝔽) := Fintype.piFinset (fun _ : Fin C.rank => S)
  let H : Finset (Fin n → 𝔽) := grid.image liftPoint
  have hgrid_card : grid.card = S.card ^ C.rank := by
    simp [grid, Fintype.card_piFinset]
  have hS_pos : 1 ≤ S.card := by omega
  have hH_card : H.card ≤ S.card ^ (ds07RankBound k d) := by
    calc H.card ≤ grid.card := Finset.card_image_le
      _ = S.card ^ C.rank := hgrid_card
      _ ≤ S.card ^ (ds07RankBound k d) := Nat.pow_le_pow_right hS_pos hle
  refine ⟨H, hH_card, ?_⟩
  constructor
  · intro hnz
    have hproj_nz : C_proj.toMvPoly ≠ 0 := fun h0 => hnz (hzero_iff.1 h0)
    have hdeg_lt : C_proj.toMvPoly.totalDegree < S.card :=
      lt_of_le_of_lt (sps_totalDegree_toMvPoly_le C_proj) hS
    obtain ⟨y, hyS, hyNz⟩ := mvPoly_ne_zero_exists_grid_eval_ne_zero C_proj.toMvPoly hproj_nz S hdeg_lt
    refine ⟨liftPoint y, Finset.mem_image.2 ⟨y, Fintype.mem_piFinset.2 hyS, rfl⟩, ?_⟩
    rw [← heval_eq y, C_proj.eval_eq_mvPoly_eval]
    exact hyNz
  · rintro ⟨x, _, hx⟩ hzero
    apply hx
    rw [C.eval_eq_mvPoly_eval, hzero, map_zero]

/-! ## Section 3: Sharpness Constructions (Hadamard 2-LDC, Simplicity, & Minimality) -/

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The `Finset` of all `2 ^ n - 1` nonzero vectors in `Fin n → ZMod 2`. -/
def hadamardNonzeroSet (n : ℕ) : Finset (Fin n → ZMod 2) :=
  Finset.univ.erase (0 : Fin n → ZMod 2)

/-- Exact cardinality of `hadamardNonzeroSet n`: `2 ^ n - 1`. -/
theorem card_hadamardNonzeroSet (n : ℕ) : (hadamardNonzeroSet n).card = 2 ^ n - 1 := by
  rw [hadamardNonzeroSet, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_pi]
  simp [ZMod.card]

/-- Equivalence between `Fin (2 ^ n - 1)` and `hadamardNonzeroSet n`. -/
noncomputable def hadamardIndexEquiv (n : ℕ) : Fin (2 ^ n - 1) ≃ hadamardNonzeroSet n :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, card_hadamardNonzeroSet])).symm

/-- For `i : Fin n`, the half-space of nonzero vectors in `𝔽₂^n` with `i`-th coordinate `0`. -/
def hadamardZeroHalf (n : ℕ) (i : Fin n) : Finset (Fin n → ZMod 2) :=
  (hadamardNonzeroSet n).filter (fun x => x i = 0)

/-- Exact cardinality of `hadamardZeroHalf n i`: `2 ^ (n - 1) - 1`. -/
theorem card_hadamardZeroHalf {n : ℕ} (i : Fin n) :
    (hadamardZeroHalf n i).card = 2 ^ (n - 1) - 1 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    simp only [Nat.add_sub_cancel]
    let fullZero : Finset (Fin (m + 1) → ZMod 2) := Finset.univ.filter (fun x => x i = 0)
    have hhalf_eq : hadamardZeroHalf (m + 1) i = fullZero.erase 0 := by
      ext x
      simp [hadamardZeroHalf, hadamardNonzeroSet, fullZero, and_comm]
    have h0mem : (0 : Fin (m + 1) → ZMod 2) ∈ fullZero := by simp [fullZero]
    let f : (Fin m → ZMod 2) → (Fin (m + 1) → ZMod 2) :=
      fun y k => if hk : k = i then 0 else y (Equiv.swap (0 : Fin (m + 1)) i k |>.pred (by
        intro h0
        apply hk
        have := congrArg (Equiv.swap (0 : Fin (m + 1)) i) h0
        simpa using this))
    have hf_inj : Function.Injective f := by
      intro y₁ y₂ hy
      funext j
      have hval := congrFun hy (otherIdx i j)
      have hne : otherIdx i j ≠ i := otherIdx_ne i j
      simp only [f, hne, ↓reduceDIte] at hval
      simpa [otherIdx] using hval
    have hfull_eq : fullZero = Finset.univ.image f := by
      ext x
      simp only [fullZero, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hxi
        refine ⟨fun j => x (otherIdx i j), ?_⟩
        funext k
        by_cases hk : k = i
        · subst hk; simp [f, hxi]
        · have hk' : Equiv.swap (0 : Fin (m + 1)) i k ≠ 0 := by
            intro h0
            apply hk
            have := congrArg (Equiv.swap (0 : Fin (m + 1)) i) h0
            simpa using this
          simp only [f, hk, ↓reduceDIte, otherIdx, Fin.succ_pred]
          simp
      · rintro ⟨y, rfl⟩
        simp [f]
    rw [hhalf_eq, Finset.card_erase_of_mem h0mem, hfull_eq,
      Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_pi]
    simp [ZMod.card]

/-- Pairing map sending each nonzero `x ∈ hadamardZeroHalf n i` (`x i = 0`) to the matched index
pair `(x, x + e_i)` in `Fin (2 ^ n - 1) × Fin (2 ^ n - 1)`. -/
noncomputable def hadamardPairOf (n : ℕ) (i : Fin n)
    (x : { v // v ∈ hadamardZeroHalf n i }) : Fin (2 ^ n - 1) × Fin (2 ^ n - 1) :=
  let e := hadamardIndexEquiv n
  have hxNZ : x.1 ∈ hadamardNonzeroSet n := (Finset.mem_filter.1 x.2).1
  have hyNZ : x.1 + (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) ∈ hadamardNonzeroSet n := by
    rw [hadamardNonzeroSet, Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    intro h0
    have hi0 : (x.1 + (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2)) i = 0 := by rw [h0]; rfl
    have hxi : x.1 i = 0 := (Finset.mem_filter.1 x.2).2
    simp only [Pi.add_apply, hxi, zero_add, Pi.single_eq_same] at hi0
    exact one_ne_zero hi0
  (e.symm ⟨x.1, hxNZ⟩, e.symm ⟨x.1 + (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2), hyNZ⟩)

/-- Explicit **Hadamard `2`-query linear LDC (`hadamardTwoLDC`)** over `ZMod 2` of dimension `n`
and length `m = 2 ^ n - 1`, matching each nonzero vector `x` with `x i = 0` to `x + e_i`. -/
noncomputable def hadamardTwoLDC (n : ℕ) : LinearTwoLDC (ZMod 2) n (2 ^ n - 1) := by
  let e := hadamardIndexEquiv n
  refine
    { vec := fun u => (e u).1
      matching := fun i => (hadamardZeroHalf n i).attach.image (hadamardPairOf n i)
      isMatching := fun i => ?_
      edge_spans := fun i edge hedge => ?_ }
  · refine ⟨?_, ?_⟩
    · intro edge hedge
      rcases Finset.mem_image.1 hedge with ⟨x, _, rfl⟩
      intro heq
      have hvec := congrArg (fun u => (e u).1 i) heq
      have hxi : x.1 i = 0 := (Finset.mem_filter.1 x.2).2
      simp only [hadamardPairOf, e, Equiv.apply_symm_apply, Pi.add_apply, hxi, zero_add,
        Pi.single_eq_same] at hvec
      exact zero_ne_one hvec
    · intro e₁ he₁ e₂ he₂ hne
      rcases Finset.mem_image.1 he₁ with ⟨x₁, _, rfl⟩
      rcases Finset.mem_image.1 he₂ with ⟨x₂, _, rfl⟩
      have hxne : x₁.1 ≠ x₂.1 := fun h => hne (by congr 1; exact Subtype.ext h)
      have hx1i : x₁.1 i = 0 := (Finset.mem_filter.1 x₁.2).2
      have hx2i : x₂.1 i = 0 := (Finset.mem_filter.1 x₂.2).2
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h
        have hvec := congrArg (fun u => (e u).1) h
        simp only [hadamardPairOf, e, Equiv.apply_symm_apply] at hvec
        exact hxne hvec
      · intro h
        have hvec := congrArg (fun u => (e u).1 i) h
        simp only [hadamardPairOf, e, Equiv.apply_symm_apply, Pi.add_apply, hx1i, hx2i, zero_add,
          Pi.single_eq_same] at hvec
        exact zero_ne_one hvec
      · intro h
        have hvec := congrArg (fun u => (e u).1 i) h
        simp only [hadamardPairOf, e, Equiv.apply_symm_apply, Pi.add_apply, hx1i, hx2i, zero_add,
          Pi.single_eq_same] at hvec
        exact one_ne_zero hvec
      · intro h
        have hvec := congrArg (fun u => (e u).1) h
        simp only [hadamardPairOf, e, Equiv.apply_symm_apply] at hvec
        exact hxne (add_right_cancel hvec)
  · rcases Finset.mem_image.1 hedge with ⟨x, _, rfl⟩
    refine ⟨1, 1, ?_⟩
    simp only [hadamardPairOf, e, one_smul, Equiv.apply_symm_apply]
    funext j
    simp only [Pi.add_apply]
    have h2 : x.1 j + x.1 j = 0 := by
      have hchar : (2 : ZMod 2) = 0 := rfl
      calc x.1 j + x.1 j = 2 * x.1 j := (two_mul _).symm
        _ = 0 := by rw [hchar, zero_mul]
    rw [← add_assoc, h2, zero_add]

/-- Every coordinate matching of `hadamardTwoLDC n` has exact size `2 ^ (n - 1) - 1`. -/
theorem hadamardTwoLDC_matching_card (n : ℕ) (i : Fin n) :
    ((hadamardTwoLDC n).matching i).card = 2 ^ (n - 1) - 1 := by
  have hinj : Function.Injective (hadamardPairOf n i) := by
    intro x₁ x₂ h
    have h1 := congrArg (fun p => (hadamardIndexEquiv n p.1).1) h
    simp only [hadamardPairOf, Equiv.apply_symm_apply] at h1
    exact Subtype.ext h1
  change ((hadamardZeroHalf n i).attach.image (hadamardPairOf n i)).card = 2 ^ (n - 1) - 1
  rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, card_hadamardZeroHalf]

/-- **Hadamard Tightness Theorem (`hadamardTwoLDC_density_one_third`):**
For every `n ≥ 2`, `hadamardTwoLDC n` has matching density at least `1 / 3`
(`(hadamardTwoLDC n).HasDensity 1 3`) with codeword length `m = 2 ^ n - 1`, matching Dvir–Shpilka's
exponential lower bound `2^{Ω(δ n)}` up to the exponent constant. -/
theorem hadamardTwoLDC_density_one_third {n : ℕ} (hn : 2 ≤ n) :
    (hadamardTwoLDC n).HasDensity 1 3 := by
  refine ⟨by norm_num, fun i => ?_⟩
  rw [hadamardTwoLDC_matching_card, one_mul]
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have h1 : n = (n - 1) + 1 := by omega
    calc 2 ^ n = 2 ^ ((n - 1) + 1) := by rw [← h1]
      _ = 2 * 2 ^ (n - 1) := pow_succ' 2 (n - 1)
  have hge2 : 2 ≤ 2 ^ (n - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- **Simplicity-Necessity Sharpness Circuit (`nonSimpleZeroSPS3`):**
For every `n : ℕ`, a minimal, identically-zero, non-simple `ΣΠΣ(3, n)` circuit over `ℚ` with
coefficients `![1, 1, -2]` and all three gates equal to `∏ i, x_i`. -/
def nonSimpleZeroSPS3 (n : ℕ) : SPSCircuit ℚ n 3 n where
  coeff := ![1, 1, -2]
  forms := fun _ j => Pi.single j (1 : ℚ)

/-- `nonSimpleZeroSPS3 n` is identically zero, minimal, has exact rank `n`, and is non-simple for
every `n ≥ 1`. -/
theorem nonSimpleZeroSPS3_properties {n : ℕ} (hn : 1 ≤ n) :
    (nonSimpleZeroSPS3 n).IsZero ∧
    (nonSimpleZeroSPS3 n).IsMinimal ∧
    ¬ (nonSimpleZeroSPS3 n).IsSimple ∧
    (nonSimpleZeroSPS3 n).rank = n := by
  let P : MvPolynomial (Fin n) ℚ := ∏ j : Fin n, linPoly (Pi.single j (1 : ℚ))
  have hPnz : P ≠ 0 := by
    apply Finset.prod_ne_zero_iff.2
    intro j _
    apply (linPoly_eq_zero_iff _).not.2
    intro h0
    have := congrFun h0 j
    simp at this
  have hgate : ∀ i : Fin 3, (nonSimpleZeroSPS3 n).gatePoly i =
      MvPolynomial.C ((nonSimpleZeroSPS3 n).coeff i) * P := fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [SPSCircuit.IsZero, SPSCircuit.toMvPoly, Fin.sum_univ_three]
    rw [hgate 0, hgate 1, hgate 2]
    have hsumC : MvPolynomial.C ((nonSimpleZeroSPS3 n).coeff 0) * P +
        MvPolynomial.C ((nonSimpleZeroSPS3 n).coeff 1) * P +
        MvPolynomial.C ((nonSimpleZeroSPS3 n).coeff 2) * P =
        MvPolynomial.C ((nonSimpleZeroSPS3 n).coeff 0 + (nonSimpleZeroSPS3 n).coeff 1 +
          (nonSimpleZeroSPS3 n).coeff 2) * P := by
      simp only [map_add]
      ring
    rw [hsumC]
    have hcoeff0 : (nonSimpleZeroSPS3 n).coeff 0 + (nonSimpleZeroSPS3 n).coeff 1 +
        (nonSimpleZeroSPS3 n).coeff 2 = 0 := by
      simp [nonSimpleZeroSPS3]
      norm_num
    rw [hcoeff0, map_zero, zero_mul]
  · intro S hSne hSprop hSsum
    have hfac : ∑ i ∈ S, (nonSimpleZeroSPS3 n).gatePoly i =
        MvPolynomial.C (∑ i ∈ S, (nonSimpleZeroSPS3 n).coeff i) * P := by
      rw [map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => hgate i)
    rw [hfac] at hSsum
    have hC0 : MvPolynomial.C (∑ i ∈ S, (nonSimpleZeroSPS3 n).coeff i) = 0 :=
      (mul_eq_zero.1 hSsum).resolve_right hPnz
    have hsum0 : ∑ i ∈ S, (nonSimpleZeroSPS3 n).coeff i = 0 :=
      MvPolynomial.C_injective _ _ (by simpa using hC0)
    have hcases : (0 : Fin 3) ∈ S ∨ (1 : Fin 3) ∈ S ∨ (2 : Fin 3) ∈ S := by
      rcases hSne with ⟨i, hi⟩
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr hi)
    by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;> by_cases h2 : (2 : Fin 3) ∈ S
    · apply hSprop
      ext i; simp only [Finset.mem_univ, iff_true]
      fin_cases i <;> assumption
    · have hS : S = {0, 1} := by ext i; fin_cases i <;> simp [h0, h1, h2]
      rw [hS] at hsum0; norm_num [nonSimpleZeroSPS3] at hsum0
    · have hS : S = {0, 2} := by ext i; fin_cases i <;> simp [h0, h1, h2]
      rw [hS] at hsum0; norm_num [nonSimpleZeroSPS3] at hsum0
    · have hS : S = {0} := by ext i; fin_cases i <;> simp [h0, h1, h2]
      rw [hS] at hsum0; norm_num [nonSimpleZeroSPS3] at hsum0
    · have hS : S = {1, 2} := by ext i; fin_cases i <;> simp [h0, h1, h2]
      rw [hS] at hsum0; norm_num [nonSimpleZeroSPS3] at hsum0
    · have hS : S = {1} := by ext i; fin_cases i <;> simp [h0, h1, h2]
      rw [hS] at hsum0; norm_num [nonSimpleZeroSPS3] at hsum0
    · have hS : S = {2} := by ext i; fin_cases i <;> simp [h0, h1, h2]
      rw [hS] at hsum0; norm_num [nonSimpleZeroSPS3] at hsum0
    · rcases hcases with h | h | h <;> contradiction
  · intro hsimp
    let j0 : Fin n := ⟨0, hn⟩
    have hj0nz : (Pi.single j0 (1 : ℚ) : Fin n → ℚ) ≠ 0 := by
      intro h0
      have := congrFun h0 j0
      simp at this
    apply hsimp (Pi.single j0 (1 : ℚ)) hj0nz
    intro i
    exact dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem (fun j : Fin n => linPoly (Pi.single j (1 : ℚ)))
        (Finset.mem_univ j0)) _
  · have htop : (nonSimpleZeroSPS3 n).spanSubspace = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℚ) := by
        funext k
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hv]
      refine Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ ?_)
      exact Submodule.subset_span ⟨0, j, rfl⟩
    rw [SPSCircuit.rank, htop, finrank_top, Module.finrank_fin_fun]

/-- Concrete witness that dropping simplicity violates `ds07RankBound 3 d`: at `n = 64`,
`nonSimpleZeroSPS3 64` has rank `64 > 24 = ds07RankBound 3 64`. -/
theorem nonSimpleZeroSPS3_exceeds_rank_bound :
    ds07RankBound 3 64 < (nonSimpleZeroSPS3 64).rank := by
  rw [(nonSimpleZeroSPS3_properties (by norm_num)).2.2.2]
  decide

/-- **Minimality-Necessity Sharpness Circuit (`nonMinimalZeroSPS4`):**
For every `n : ℕ`, a simple, identically-zero, non-minimal `ΣΠΣ(4, n)` circuit over `ℚ` in `2 * n`
variables (`∏ x_i - ∏ x_i + ∏ y_i - ∏ y_i = 0`) of exact rank `2 * n`. -/
def nonMinimalZeroSPS4 (n : ℕ) : SPSCircuit ℚ (n + n) 4 n where
  coeff := ![1, -1, 1, -1]
  forms := fun i j =>
    if i.1 < 2 then Pi.single (Fin.castAdd n j) (1 : ℚ)
    else Pi.single (Fin.natAdd n j) (1 : ℚ)

/-- `nonMinimalZeroSPS4 n` is identically zero, simple, non-minimal, and has exact rank `2 * n`. -/
theorem nonMinimalZeroSPS4_properties (n : ℕ) :
    (nonMinimalZeroSPS4 n).IsZero ∧
    (nonMinimalZeroSPS4 n).IsSimple ∧
    ¬ (nonMinimalZeroSPS4 n).IsMinimal ∧
    (nonMinimalZeroSPS4 n).rank = n + n := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [SPSCircuit.IsZero, SPSCircuit.toMvPoly, Fin.sum_univ_four]
    have h01 : (nonMinimalZeroSPS4 n).gatePoly 0 + (nonMinimalZeroSPS4 n).gatePoly 1 = 0 := by
      simp [SPSCircuit.gatePoly, nonMinimalZeroSPS4]
    have h23 : (nonMinimalZeroSPS4 n).gatePoly 2 + (nonMinimalZeroSPS4 n).gatePoly 3 = 0 := by
      simp [SPSCircuit.gatePoly, nonMinimalZeroSPS4]
    linear_combination h01 + h23
  · intro L hL hall
    have hd0 : linPoly L ∣ (nonMinimalZeroSPS4 n).gatePoly 0 := hall 0
    have hd2 : linPoly L ∣ (nonMinimalZeroSPS4 n).gatePoly 2 := hall 2
    rcases linPoly_dvd_prod_exists hL (by norm_num : (1 : ℚ) ≠ 0)
      ((nonMinimalZeroSPS4 n).forms 0) hd0 with ⟨j1, α1, hα1⟩
    rcases linPoly_dvd_prod_exists hL (by norm_num : (1 : ℚ) ≠ 0)
      ((nonMinimalZeroSPS4 n).forms 2) hd2 with ⟨j2, α2, hα2⟩
    have hα1_ne : α1 ≠ 0 := by
      intro h0
      have h := congrFun hα1 (Fin.castAdd n j1)
      simp [nonMinimalZeroSPS4, h0] at h
    have hα2_ne : α2 ≠ 0 := by
      intro h0
      have h := congrFun hα2 (Fin.natAdd n j2)
      simp [nonMinimalZeroSPS4, h0] at h
    have hL_nat : L (Fin.natAdd n j2) = 0 := by
      have h := congrFun hα1 (Fin.natAdd n j2)
      have hne : Fin.natAdd n j2 ≠ Fin.castAdd n j1 := by
        intro heq
        have hv := congrArg Fin.val heq
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
        omega
      simp only [nonMinimalZeroSPS4, show (0 : Fin 4).1 < 2 by decide, ↓reduceIte,
        Pi.single_eq_of_ne hne, Pi.smul_apply, smul_eq_mul] at h
      exact (mul_eq_zero.1 h.symm).resolve_left hα1_ne
    have h1 := congrFun hα2 (Fin.natAdd n j2)
    simp only [nonMinimalZeroSPS4, show ¬ (2 : Fin 4).1 < 2 by decide, ↓reduceIte,
      Pi.single_eq_same, Pi.smul_apply, smul_eq_mul, hL_nat, mul_zero] at h1
    norm_num at h1
  · intro hmin
    have hne : ({0, 1} : Finset (Fin 4)).Nonempty := ⟨0, by simp⟩
    have hprop : ({0, 1} : Finset (Fin 4)) ≠ Finset.univ := by decide
    apply hmin {0, 1} hne hprop
    rw [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)]
    simp [SPSCircuit.gatePoly, nonMinimalZeroSPS4]
  · have htop : (nonMinimalZeroSPS4 n).spanSubspace = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hv : v = ∑ k : Fin (n + n), v k • Pi.single k (1 : ℚ) := by
        funext j
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hv]
      refine Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ ?_)
      by_cases hk : k.1 < n
      · refine Submodule.subset_span ⟨0, ⟨k.1, hk⟩, ?_⟩
        simp only [nonMinimalZeroSPS4, show (0 : Fin 4).1 < 2 by decide, ↓reduceIte]
        rfl
      · refine Submodule.subset_span ⟨2, ⟨k.1 - n, by omega⟩, ?_⟩
        simp only [nonMinimalZeroSPS4, show ¬ (2 : Fin 4).1 < 2 by decide, ↓reduceIte]
        congr 1
        exact Fin.ext (by simp; omega)
    rw [SPSCircuit.rank, htop, finrank_top, Module.finrank_fin_fun]

/-! ## Section 4: Kernel-Checked Concrete Witnesses (`decide` / `ring`) -/

/-- Canonical simple, minimal, identically-zero `ΣΠΣ(3, 2)` circuit over `ℚ` in `2` variables
encoding `(x + y)(x - y) - x^2 + y^2 = 0` (`rank = 2 ≤ 9 = ds07RankBound 3 2`). -/
def diffSquaresSPS3 : SPSCircuit ℚ 2 3 2 where
  coeff := ![1, -1, 1]
  forms := fun i j =>
    match i.1, j.1 with
    | 0, 0 => ![1, 1]
    | 0, 1 => ![1, -1]
    | 1, _ => ![1, 0]
    | _, _ => ![0, 1]

/-- Kernel-checked verification that `diffSquaresSPS3` is identically zero, simple, minimal, and
satisfies `rank = 2 ≤ 9 = ds07RankBound 3 2`. -/
theorem diffSquaresSPS3_witness :
    diffSquaresSPS3.IsZero ∧
    diffSquaresSPS3.IsSimple ∧
    diffSquaresSPS3.IsMinimal ∧
    diffSquaresSPS3.rank = 2 ∧
    diffSquaresSPS3.rank ≤ ds07RankBound 3 2 := by
  have hg0 : diffSquaresSPS3.gatePoly 0 =
      (MvPolynomial.X 0 + MvPolynomial.X 1) * (MvPolynomial.X 0 - MvPolynomial.X 1) := by
    rw [SPSCircuit.gatePoly, Fin.prod_univ_two]
    simp only [diffSquaresSPS3, Matrix.cons_val_zero, map_one, one_mul, linPoly, Fin.sum_univ_two,
      Fin.val_zero, Fin.val_one, Matrix.cons_val_one, map_neg, neg_mul]
    ring
  have hg1 : diffSquaresSPS3.gatePoly 1 = -(MvPolynomial.X 0) ^ 2 := by
    simp [SPSCircuit.gatePoly, diffSquaresSPS3, linPoly, Fin.sum_univ_two]
  have hg2 : diffSquaresSPS3.gatePoly 2 = (MvPolynomial.X 1) ^ 2 := by
    simp [SPSCircuit.gatePoly, diffSquaresSPS3, linPoly, Fin.sum_univ_two]
  have hzero : diffSquaresSPS3.IsZero := by
    rw [SPSCircuit.IsZero, SPSCircuit.toMvPoly, Fin.sum_univ_three, hg0, hg1, hg2]
    ring
  have hsimp : diffSquaresSPS3.IsSimple := by
    intro L hL hall
    rcases linPoly_dvd_prod_exists hL (by norm_num : (-1 : ℚ) ≠ 0)
      (diffSquaresSPS3.forms 1) (hall 1) with ⟨j1, α1, hα1⟩
    rcases linPoly_dvd_prod_exists hL (by norm_num : (1 : ℚ) ≠ 0)
      (diffSquaresSPS3.forms 2) (hall 2) with ⟨j2, α2, hα2⟩
    have h1 : (diffSquaresSPS3.forms 1 j1) = ![1, 0] := by fin_cases j1 <;> rfl
    have h2 : (diffSquaresSPS3.forms 2 j2) = ![0, 1] := by fin_cases j2 <;> rfl
    rw [h1] at hα1
    rw [h2] at hα2
    have hα1_0 : α1 * L 0 = 1 := by simpa using (congrFun hα1 0).symm
    have hα1_1 : α1 * L 1 = 0 := by simpa using (congrFun hα1 1).symm
    have hα2_1 : α2 * L 1 = 1 := by simpa using (congrFun hα2 1).symm
    have hα1_ne : α1 ≠ 0 := fun h0 => by simp [h0] at hα1_0
    have hL1 : L 1 = 0 := (mul_eq_zero.1 hα1_1).resolve_left hα1_ne
    simp [hL1] at hα2_1
  have hmin : diffSquaresSPS3.IsMinimal := by
    intro S hSne hSprop hSsum
    have heval : ∀ x y : ℚ, MvPolynomial.eval ![x, y] (∑ i ∈ S, diffSquaresSPS3.gatePoly i) = 0 := by
      intro x y
      rw [hSsum, map_zero]
    have h10 := heval 1 0
    have h01 := heval 0 1
    have h11 := heval 1 1
    simp only [map_sum] at h10 h01 h11
    have hv : ∀ (x y : ℚ) (i : Fin 3),
        MvPolynomial.eval ![x, y] (diffSquaresSPS3.gatePoly i) =
          match i.1 with
          | 0 => (x + y) * (x - y)
          | 1 => -(x ^ 2)
          | _ => y ^ 2 := by
      intro x y i
      fin_cases i
      · change MvPolynomial.eval ![x, y] (diffSquaresSPS3.gatePoly 0) = (x + y) * (x - y)
        rw [hg0]; simp
      · change MvPolynomial.eval ![x, y] (diffSquaresSPS3.gatePoly 1) = -(x ^ 2)
        rw [hg1]; simp
      · change MvPolynomial.eval ![x, y] (diffSquaresSPS3.gatePoly 2) = y ^ 2
        rw [hg2]; simp
    simp only [hv] at h10 h01 h11
    have hcases : (0 : Fin 3) ∈ S ∨ (1 : Fin 3) ∈ S ∨ (2 : Fin 3) ∈ S := by
      rcases hSne with ⟨i, hi⟩
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr hi)
    -- Case-split on membership of `0, 1, 2 ∈ S` (8 cases, 6 proper nonempty!).
    by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;> by_cases h2 : (2 : Fin 3) ∈ S
    · apply hSprop
      ext i; simp only [Finset.mem_univ, iff_true]
      fin_cases i <;> assumption
    · have hS : S = {0, 1} := by
        ext i; fin_cases i <;> simp [h0, h1, h2]
      rw [hS] at h01; norm_num at h01
    · have hS : S = {0, 2} := by
        ext i; fin_cases i <;> simp [h0, h1, h2]
      rw [hS] at h10; norm_num at h10
    · have hS : S = {0} := by
        ext i; fin_cases i <;> simp [h0, h1, h2]
      rw [hS] at h10; norm_num at h10
    · have hS : S = {1, 2} := by
        ext i; fin_cases i <;> simp [h0, h1, h2]
      rw [hS] at h10; norm_num at h10
    · have hS : S = {1} := by
        ext i; fin_cases i <;> simp [h0, h1, h2]
      rw [hS] at h10; norm_num at h10
    · have hS : S = {2} := by
        ext i; fin_cases i <;> simp [h0, h1, h2]
      rw [hS] at h01; norm_num at h01
    · rcases hcases with h | h | h <;> contradiction
  have hrank : diffSquaresSPS3.rank = 2 := by
    have htop : diffSquaresSPS3.spanSubspace = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hv : v = v 0 • (![1, 0] : Fin 2 → ℚ) + v 1 • (![0, 1] : Fin 2 → ℚ) := by
        funext i
        fin_cases i <;> simp
      rw [hv]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, 0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, 0, rfl⟩))
    rw [SPSCircuit.rank, htop, finrank_top, Module.finrank_fin_fun]
  refine ⟨hzero, hsimp, hmin, hrank, ?_⟩
  rw [hrank]
  decide

/-- Concrete kernel-checked `decide` arithmetic witnesses for the `n = 2` (`m = 3`) and `n = 3`
(`m = 7`) Hadamard `2`-LDC matching bounds and `ds07RankBound 3 d` numerical evaluations. -/
theorem ds07_concrete_decide_witnesses :
    (2 * (2 ^ (2 - 1) - 1) ≤ (2 ^ 2 - 1) * (Nat.log 2 (2 ^ 2 - 1) + 1)) ∧
    (3 * (2 ^ (3 - 1) - 1) ≤ (2 ^ 3 - 1) * (Nat.log 2 (2 ^ 3 - 1) + 1)) ∧
    (ds07RankBound 2 100 = 0) ∧
    (ds07RankBound 3 0 = 0) ∧
    (ds07RankBound 3 2 = 9) ∧
    (ds07RankBound 3 64 = 24) ∧
    (2 ^ ((1 * 9 + 3 - 1) / 3 - 1) = 4) := by
  decide

end PNP.DS07Depth3PITAndSharpnessTheorem
