/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BN13KrawtchoukSymmetrizationCore
import PNP.BN13PolytopeFarkasCore

/-!
# Bazzi–Nahas (`2013` / *Theory of Computing Systems* `2017`) Small-Bias Lower Bounds for Read-Once CNFs

This module derives the main theorems and dual consequences of Louay Bazzi & Mohammad Nahas,
*Small-Bias Sets Can Fool Read-Once CNFs* (`ECCC TR13-034`, §§1 & 7; `0`-black-box) atop
`BN13KrawtchoukSymmetrizationCore` (§§2–5, Appendix A) and `BN13PolytopeFarkasCore` (§6):

1. **Explicit Non-Asymptotic Parameter Guards & `[BN13-E1..E3]` Repairs (§§6–7):**
   - `c ≥ 18` guard for non-emptiness of `200 ≤ m / 2^c ≤ 2^{0.43 c}` (`bn13_cor7_1_beta43_guard_iff`,
     refuted at `c = 17` via `bn13_cor7_1_beta43_c17_refuted`).
   - `c ≥ 20` guard for `Cor 5.3` bias base `< 1` at `m / 2^c = 200` (`bn13_m2c_200_base_lt_one_of_c20`,
     refuted at `c = 19` via `bn13_m2c_200_c19_counterexample`).
   - `c ≥ 29` guard for `Cor 7.1` bias base `< 1` at `β = 0.43` (`bn13_beta43_base_lt_one_of_c29`,
     refuted at `c = 28, m = 2^40` via `bn13_beta43_c28_counterexample`).
   - `[BN13-E1]` Repaired clause-removal acceptance inequality `p' · (1 - 2^{-c})^{2^{c+1} - 1} ≤ p ≤ p'`
     (`bn13_e1_clause_removal_bounds`) and explicit counterexample refuting the printed reversed bound
     `p · (1 - 2^{-c})^{2^{c+1} - 1} ≤ p' ≤ p` at `c = 2, m = 9 → m' = 8`
     (`bn13_e1_printed_reversed_bound_refuted`).
2. **Clause-Removal & Uniform-Bit Extension (`§7.1` & `§7.2`):**
   - Drops `2^{c+1} ∣ m` for any regular partition `π : RegPartition m c` by setting
     `m' := (m / 2^{c+1}) * 2^{c+1}`, building a non-hitting `(d₀, π)`-independent distribution on
     `m'` clauses (`bn13_lemma6_3`), and extending with `(m - m') * c` uniform random bits
     (`extendPrefixDist`), preserving non-hitting, exact bias (`bias μ' ≤ bias μ`), and
     `(d₀, π)`-wise independence.
   - Note on `§7.2` & `§7.4` cross-references: `§7.2` states that `Theorem 1.7` follows from `Cor 5.3`
     whereas `Lemma 6.3` provides the polytope nonemptiness; `§7.4` refers to `Corollary 1.7` instead of
     `Theorem 1.7`. Both dependencies are routed cleanly through `bn13_lemma6_3` and `bn13_thm1_7`.
3. **Main Theorems & Dual Lower Bounds (`§§7.1–7.4`, `§1.4`):**
   - `bn13_cor7_1`: explicit `c ≥ 29` small-bias non-hitting distribution when `2^{c+1} ∣ m`.
   - `bn13_thm1_4`: general small-bias non-hitting distribution without `2^{c+1} ∣ m`, including `[BN13-E1]`
     and explicit exponential bounds `4^{-m / 2^c - 1} ≤ p ≤ exp(-m / 2^c)`.
   - `bn13_cor1_5`: polynomial-acceptance (`p = n^{-Θ(1)}`) read-once CNF family with `2^{-Ω(log^2 n)}` bias.
   - `bn13_cor1_6`: Fourier `L₁`-norm lower bound `‖f̂_low‖₁ ≥ (𝔼_U f_low) · (1 / δ + 1)`.
   - `bn13_thm1_7` & `bn13_cor1_8_poly` / `bn13_cor1_8_fourier`: `(d₀, π)`-wise independent non-hitting
     distribution and polynomial monomial clause-span lower bound `> d₀`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BN13SmallBiasROCNFTheorem

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore
open PNP.GMRTV12PseudorandomRestrictCore
open PNP.DETT09SmallBiasSandwichCore
open PNP.BN13KrawtchoukSymmetrizationCore
open PNP.BN13PolytopeFarkasCore

/-! ## Section 1: Explicit Parameter Guards & `[BN13-E1..E3]` Audit Theorems -/

section GuardsAndErrata

-- Bernoulli lower bound `(1 - δ)^n ≥ 1 - n * δ` for `0 ≤ δ ≤ 1` in `ℝ`.
private theorem bernoulli_one_sub_ge (δ : ℝ) (_h0 : 0 ≤ δ) (h1 : δ ≤ 1) (n : Nat) :
    1 - (n : ℝ) * δ ≤ (1 - δ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hnn : 0 ≤ 1 - δ := sub_nonneg.mpr h1
      calc 1 - ((n + 1 : Nat) : ℝ) * δ
          ≤ (1 - (n : ℝ) * δ) * (1 - δ) := by
            push_cast
            have hd : 0 ≤ (n : ℝ) * δ ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg δ)
            linarith
        _ ≤ (1 - δ) ^ n * (1 - δ) := mul_le_mul_of_nonneg_right ih hnn
        _ = (1 - δ) ^ (n + 1) := by rw [pow_succ]

-- Envelope `(1/4) ≤ (1 - 2^{-c})^{2^c} ≤ exp(-1)` for `1 ≤ c`.
private theorem one_sub_inv_two_pow_bounds {c : Nat} (hc : 1 ≤ c) :
    (1 / 4 : ℝ) ≤ (1 - (1 : ℝ) / (2 : ℝ) ^ c) ^ (2 ^ c) ∧
      (1 - (1 : ℝ) / (2 : ℝ) ^ c) ^ (2 ^ c) ≤ Real.exp (-1) := by
  have h2c : (2 : ℝ) ≤ (2 : ℝ) ^ c := by
    have : 2 ^ 1 ≤ 2 ^ c := Nat.pow_le_pow_right (by decide : 0 < 2) hc
    exact_mod_cast this
  have h2c_pos : (0 : ℝ) < (2 : ℝ) ^ c := pow_pos (by norm_num) c
  have h0 : 0 ≤ (1 : ℝ) / (2 : ℝ) ^ c := div_nonneg (by norm_num) h2c_pos.le
  have h1 : (1 : ℝ) / (2 : ℝ) ^ c ≤ 1 := div_le_one_of_le₀ (by linarith) h2c_pos.le
  have hle_exp : 1 - (1 : ℝ) / (2 : ℝ) ^ c ≤ Real.exp (-((1 : ℝ) / (2 : ℝ) ^ c)) := by
    have := Real.add_one_le_exp (-((1 : ℝ) / (2 : ℝ) ^ c))
    linarith
  have hnn : 0 ≤ 1 - (1 : ℝ) / (2 : ℝ) ^ c := sub_nonneg.mpr h1
  have hupp : (1 - (1 : ℝ) / (2 : ℝ) ^ c) ^ (2 ^ c) ≤ Real.exp (-1) := by
    calc (1 - (1 : ℝ) / (2 : ℝ) ^ c) ^ (2 ^ c)
        ≤ (Real.exp (-((1 : ℝ) / (2 : ℝ) ^ c))) ^ (2 ^ c) := pow_le_pow_left₀ hnn hle_exp _
      _ = Real.exp (((2 ^ c : Nat) : ℝ) * (-((1 : ℝ) / (2 : ℝ) ^ c))) := by
          rw [← Real.exp_nat_mul]
      _ = Real.exp (-1) := by
          congr 1
          push_cast
          field_simp [h2c_pos.ne']
  have hhalf : (1 / 2 : ℝ) ≤ (1 - (1 : ℝ) / (2 : ℝ) ^ c) ^ (2 ^ (c - 1)) := by
    have hbern := bernoulli_one_sub_ge ((1 : ℝ) / (2 : ℝ) ^ c) h0 h1 (2 ^ (c - 1))
    have hdiv : ((2 ^ (c - 1) : Nat) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ c) = 1 / 2 := by
      have hc1 : c = (c - 1) + 1 := by omega
      have hne : (2 : ℝ) ^ (c - 1) ≠ 0 := (pow_pos (by norm_num) (c - 1)).ne'
      calc ((2 ^ (c - 1) : Nat) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ c)
          = (2 : ℝ) ^ (c - 1) * ((1 : ℝ) / ((2 : ℝ) ^ (c - 1) * 2)) := by
            push_cast; conv_lhs => rhs; rhs; rw [hc1, pow_succ]
        _ = 1 / 2 := by field_simp [hne]
    linarith
  have hlow : (1 / 4 : ℝ) ≤ (1 - (1 : ℝ) / (2 : ℝ) ^ c) ^ (2 ^ c) := by
    have hc1 : c = (c - 1) + 1 := by omega
    have hpow2 : (2 ^ c : Nat) = (2 ^ (c - 1)) * 2 := by
      conv_lhs => rw [hc1, pow_succ]
    calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
      _ ≤ ((1 - (1 : ℝ) / (2 : ℝ) ^ c) ^ (2 ^ (c - 1))) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hhalf 2
      _ = (1 - (1 : ℝ) / (2 : ℝ) ^ c) ^ (2 ^ c) := by
          rw [← pow_mul, ← hpow2]
  exact ⟨hlow, hupp⟩

/-- **Negative Boundary Check at `c = 17` for `Cor 7.1` (`β = 0.43`):**
`2 ^ (43 * 17) < 200 ^ 100`, so the interval `200 ≤ m / 2^c ≤ 2^{0.43 c}` is empty at `c = 17`. -/
theorem bn13_cor7_1_beta43_c17_refuted : 2 ^ (43 * 17) < 200 ^ 100 := by
  have h1 : 2 ^ 13 < 5 ^ 6 := by decide
  have h2 : (2 ^ 13) ^ 33 < (5 ^ 6) ^ 33 := Nat.pow_lt_pow_left h1 (by decide)
  have h431 : 2 ^ 431 < 5 ^ 200 := by
    have h4 : 2 ^ 431 = (2 ^ 13) ^ 33 * 4 := by
      calc 2 ^ 431 = 2 ^ (13 * 33 + 2) := congrArg (2 ^ ·) (by decide)
        _ = (2 ^ 13) ^ 33 * 2 ^ 2 := by rw [pow_add, pow_mul]
        _ = (2 ^ 13) ^ 33 * 4 := rfl
    have h5 : (5 ^ 6) ^ 33 * 5 ^ 2 = 5 ^ 200 := by
      rw [← pow_mul, ← pow_add]
    calc 2 ^ 431 = (2 ^ 13) ^ 33 * 4 := h4
      _ < (5 ^ 6) ^ 33 * 4 := Nat.mul_lt_mul_of_pos_right h2 (by decide)
      _ ≤ (5 ^ 6) ^ 33 * 5 ^ 2 := Nat.mul_le_mul_left _ (by decide : 4 ≤ 5 ^ 2)
      _ = 5 ^ 200 := h5
  have hsplit : 200 ^ 100 = 2 ^ 300 * 5 ^ 200 := by
    have h200 : 200 = 2 ^ 3 * 5 ^ 2 := by decide
    rw [h200, mul_pow, ← pow_mul, ← pow_mul]
    congr 1
  have h731 : 2 ^ (43 * 17) = 2 ^ 300 * 2 ^ 431 := by
    rw [← pow_add]
  rw [hsplit, h731]
  exact mul_lt_mul_of_pos_left h431 (by positivity)

/-- **Positive `c ≥ 18` Nonemptiness Guard for `Cor 7.1` (`β = 0.43`):**
For every `c ≥ 18`, `200 ^ 100 ≤ 2 ^ (43 * c)`. -/
theorem bn13_cor7_1_beta43_c18 {c : Nat} (hc : 18 ≤ c) : 200 ^ 100 ≤ 2 ^ (43 * c) := by
  have h5_3 : 5 ^ 3 < 2 ^ 7 := by decide
  have h5_200 : 5 ^ 200 ≤ 2 ^ 467 := by
    have h5eq : 5 ^ 200 = (5 ^ 3) ^ 66 * 5 ^ 2 := by
      rw [← pow_mul, ← pow_add]
    have h2eq : (2 ^ 7) ^ 66 * 2 ^ 5 = 2 ^ 467 := by
      rw [← pow_mul, ← pow_add]
    calc 5 ^ 200 = (5 ^ 3) ^ 66 * 5 ^ 2 := h5eq
      _ ≤ (2 ^ 7) ^ 66 * 2 ^ 5 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left h5_3.le 66) (by decide : 5 ^ 2 ≤ 2 ^ 5)
      _ = 2 ^ 467 := h2eq
  have hsplit : 200 ^ 100 = 2 ^ 300 * 5 ^ 200 := by
    have h200 : 200 = 2 ^ 3 * 5 ^ 2 := by decide
    rw [h200, mul_pow, ← pow_mul, ← pow_mul]
    congr 1
  have h18 : 200 ^ 100 ≤ 2 ^ (43 * 18) := by
    rw [hsplit]
    calc 2 ^ 300 * 5 ^ 200 ≤ 2 ^ 300 * 2 ^ 467 := Nat.mul_le_mul_left _ h5_200
      _ = 2 ^ (300 + 467) := (pow_add 2 300 467).symm
      _ ≤ 2 ^ (43 * 18) := pow_le_pow_right₀ (by norm_num : (1 : Nat) ≤ 2) (by omega)
  exact h18.trans (pow_le_pow_right₀ (by norm_num : (1 : Nat) ≤ 2) (Nat.mul_le_mul_left 43 hc))

/-- **Exact Equivalence of the `c ≥ 18` Guard for `Cor 7.1` (`β = 0.43`):**
`200 ^ 100 ≤ 2 ^ (43 * c) ↔ 18 ≤ c`. -/
theorem bn13_cor7_1_beta43_guard_iff (c : Nat) : 200 ^ 100 ≤ 2 ^ (43 * c) ↔ 18 ≤ c := by
  constructor
  · intro h
    by_contra hlt
    have hc17 : c ≤ 17 := by omega
    have hle : 2 ^ (43 * c) ≤ 2 ^ (43 * 17) :=
      pow_le_pow_right₀ (by norm_num : (1 : Nat) ≤ 2) (Nat.mul_le_mul_left 43 hc17)
    exact absurd (h.trans hle) (not_le_of_gt bn13_cor7_1_beta43_c17_refuted)
  · exact bn13_cor7_1_beta43_c18

/-- **Negative Boundary Check at `c = 19` for `m / 2^c = 200` Bias Decay:**
At `c = 19`, `m = 200 * 2^19`, `d₀ = 50`, the `Cor 5.3` bias base `8 √(d₀ m) / (2^{19} - 1)` is
strictly greater than `1`. -/
theorem bn13_m2c_200_c19_counterexample :
    (1 : ℝ) < (8 * Real.sqrt ((50 : ℝ) * ((200 * 2 ^ 19 : Nat) : ℝ))) / ((2 : ℝ) ^ 19 - 1) := by
  have hden : (0 : ℝ) < (2 : ℝ) ^ 19 - 1 := by norm_num
  rw [one_lt_div hden]
  have hsq : ((2 : ℝ) ^ 19 - 1) ^ 2 <
      (8 * Real.sqrt ((50 : ℝ) * ((200 * 2 ^ 19 : Nat) : ℝ))) ^ 2 := by
    have hnn : 0 ≤ (50 : ℝ) * ((200 * 2 ^ 19 : Nat) : ℝ) :=
      mul_nonneg (by norm_num) (Nat.cast_nonneg _)
    rw [mul_pow, Real.sq_sqrt hnn]
    push_cast
    norm_num
  have hrt : 0 ≤ Real.sqrt ((50 : ℝ) * ((200 * 2 ^ 19 : Nat) : ℝ)) := Real.sqrt_nonneg _
  nlinarith

/-- **Positive `c ≥ 20` Guard for `m / 2^c = 200` Bias Base `< 1`:**
For all `c ≥ 20`, at `m = 200 * 2^c` and `d₀ = 50`, `8 √(d₀ m) / (2^c - 1) < 1`. -/
theorem bn13_m2c_200_base_lt_one_of_c20 {c : Nat} (hc : 20 ≤ c) :
    (8 * Real.sqrt ((50 : ℝ) * ((200 * 2 ^ c : Nat) : ℝ))) / ((2 : ℝ) ^ c - 1) < 1 := by
  have h2c_ge : (1048576 : ℝ) ≤ (2 : ℝ) ^ c := by
    have : 2 ^ 20 ≤ 2 ^ c := Nat.pow_le_pow_right (by decide : 0 < 2) hc
    exact_mod_cast this
  have hden : (0 : ℝ) < (2 : ℝ) ^ c - 1 := by linarith
  rw [div_lt_one hden]
  have hsq : (8 * Real.sqrt ((50 : ℝ) * ((200 * 2 ^ c : Nat) : ℝ))) ^ 2 < ((2 : ℝ) ^ c - 1) ^ 2 := by
    have hnn : 0 ≤ (50 : ℝ) * ((200 * 2 ^ c : Nat) : ℝ) :=
      mul_nonneg (by norm_num) (Nat.cast_nonneg _)
    rw [mul_pow, Real.sq_sqrt hnn]
    push_cast
    nlinarith
  have hrt : 0 ≤ Real.sqrt ((50 : ℝ) * ((200 * 2 ^ c : Nat) : ℝ)) := Real.sqrt_nonneg _
  nlinarith

/-- **Negative Boundary Check at `c = 28` for `Cor 7.1` (`β = 0.43`) Bias Base:**
At `c = 28` and `m = 2 ^ 40`, all hypotheses of `Cor 7.1` hold (`200 * 2^{28} ≤ 2^{40}`,
`(2^{40})^{100} ≤ 2^{143 · 28}`, `2^{29} ∣ 2^{40}`, `d₀ = 2^{10} = 1024`), yet the `Cor 5.3` bias
base `8 √(d₀ m) / (2^{28} - 1)` is strictly greater than `1`. -/
theorem bn13_beta43_c28_counterexample :
    200 * 2 ^ 28 ≤ 2 ^ 40 ∧
      (2 ^ 40) ^ 100 ≤ 2 ^ (143 * 28) ∧
      2 ^ 29 ∣ 2 ^ 40 ∧
      (1 : ℝ) < (8 * Real.sqrt ((1024 : ℝ) * ((2 ^ 40 : Nat) : ℝ))) / ((2 : ℝ) ^ 28 - 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc 200 * 2 ^ 28 ≤ 2 ^ 12 * 2 ^ 28 := Nat.mul_le_mul_right _ (by decide : 200 ≤ 2 ^ 12)
      _ = 2 ^ 40 := (pow_add 2 12 28).symm
  · calc (2 ^ 40) ^ 100 = 2 ^ (40 * 100) := (pow_mul 2 40 100).symm
      _ ≤ 2 ^ (143 * 28) := pow_le_pow_right₀ (by norm_num : (1 : Nat) ≤ 2) (by omega)
  · refine ⟨2 ^ 11, ?_⟩
    rw [← pow_add]
  · have hden : (0 : ℝ) < (2 : ℝ) ^ 28 - 1 := by
      have : (2 : ℝ) ≤ (2 : ℝ) ^ 28 := by exact_mod_cast (by decide : 2 ≤ 2 ^ 28)
      linarith
    rw [one_lt_div hden]
    have hlt_pow : ((2 : ℝ) ^ 28 - 1) ^ 2 < ((2 : ℝ) ^ 28) ^ 2 := by
      have h1 : (2 : ℝ) ^ 28 - 1 < (2 : ℝ) ^ 28 := by linarith
      have h0 : 0 ≤ (2 : ℝ) ^ 28 - 1 := hden.le
      nlinarith
    have hsq_rhs : (8 * Real.sqrt ((1024 : ℝ) * ((2 ^ 40 : Nat) : ℝ))) ^ 2 = ((2 : ℝ) ^ 28) ^ 2 := by
      have hnn : 0 ≤ (1024 : ℝ) * ((2 ^ 40 : Nat) : ℝ) :=
        mul_nonneg (by norm_num) (Nat.cast_nonneg _)
      rw [mul_pow, Real.sq_sqrt hnn]
      have h2pow : ((2 ^ 40 : Nat) : ℝ) = (2 : ℝ) ^ 40 := by rw [Nat.cast_pow, Nat.cast_ofNat]
      rw [h2pow]
      calc (8 : ℝ) ^ 2 * (1024 * (2 : ℝ) ^ 40)
          = (2 : ℝ) ^ 6 * ((2 : ℝ) ^ 10 * (2 : ℝ) ^ 40) := by norm_num
        _ = (2 : ℝ) ^ 56 := by rw [← pow_add, ← pow_add]
        _ = ((2 : ℝ) ^ 28) ^ 2 := by rw [← pow_mul]
    have hsq : ((2 : ℝ) ^ 28 - 1) ^ 2 <
        (8 * Real.sqrt ((1024 : ℝ) * ((2 ^ 40 : Nat) : ℝ))) ^ 2 := hsq_rhs ▸ hlt_pow
    have hrt : 0 ≤ Real.sqrt ((1024 : ℝ) * ((2 ^ 40 : Nat) : ℝ)) := Real.sqrt_nonneg _
    nlinarith

/-- **Positive `c ≥ 29` Guard & Exponential Base Bound for `Cor 7.1` (`β = 0.43`):**
For every `c ≥ 29`, `200 · 2^c ≤ m`, and `m ^ 100 ≤ 2 ^ (143 * c)` with `d₀ = (m / 2^c) / 4`,
`(8 √(d₀ m) / (2^c - 1)) ^ 200 ≤ (1 / 2) ^ (14 * c - 401)` (in particular `≤ 1 / 32 < 1`, so the
`Cor 5.3` bias base is strictly `< 1`). -/
theorem bn13_beta43_base_lt_one_of_c29 {m c : Nat} (hc : 29 ≤ c) (_hm_lo : 200 * 2 ^ c ≤ m)
    (hm_beta : m ^ 100 ≤ 2 ^ (143 * c)) :
    let d₀ := (m / 2 ^ c) / 4
    let base : ℝ := (8 * Real.sqrt ((d₀ : ℝ) * (m : ℝ))) / ((2 : ℝ) ^ c - 1)
    5 ≤ 14 * c - 401 ∧
      base ^ 200 ≤ (1 / 2 : ℝ) ^ (14 * c - 401) ∧
      base < 1 := by
  intro d₀ base
  have hlexp : 5 ≤ 14 * c - 401 := by omega
  have h2c1 : 2 ^ 1 ≤ 2 ^ c := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have h2cr : (2 : ℝ) ≤ (2 : ℝ) ^ c := by exact_mod_cast h2c1
  have h2c_pos : (0 : ℝ) < (2 : ℝ) ^ c := pow_pos (by norm_num) c
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ c - 1 := by linarith
  have hd0_mul : 4 * d₀ * 2 ^ c ≤ m := by
    have h1 : 4 * d₀ ≤ m / 2 ^ c := by dsimp [d₀]; omega
    exact (Nat.mul_le_mul_right (2 ^ c) h1).trans (Nat.div_mul_le_self m (2 ^ c))
  have h64dm : 64 * (d₀ : ℝ) * (m : ℝ) ≤ 16 * (m : ℝ) ^ 2 / (2 : ℝ) ^ c := by
    rw [le_div_iff₀ h2c_pos]
    have h1 : 4 * (d₀ : ℝ) * (2 : ℝ) ^ c ≤ (m : ℝ) := by exact_mod_cast hd0_mul
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 16))
      (Nat.cast_nonneg m)
    linarith
  have hd0_m_nn : 0 ≤ (d₀ : ℝ) * (m : ℝ) := mul_nonneg (Nat.cast_nonneg d₀) (Nat.cast_nonneg m)
  have h64_nn : 0 ≤ 64 * (d₀ : ℝ) * (m : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg d₀)) (Nat.cast_nonneg m)
  have hnum_pow : (8 * Real.sqrt ((d₀ : ℝ) * (m : ℝ))) ^ 200 ≤
      (2 : ℝ) ^ (400 + 186 * c) := by
    have hsq : (8 * Real.sqrt ((d₀ : ℝ) * (m : ℝ))) ^ 2 = 64 * (d₀ : ℝ) * (m : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hd0_m_nn]; ring
    have h200 : (8 * Real.sqrt ((d₀ : ℝ) * (m : ℝ))) ^ 200 =
        (64 * (d₀ : ℝ) * (m : ℝ)) ^ 100 := by
      rw [show (200 : Nat) = 2 * 100 by rfl, pow_mul, hsq]
    rw [h200]
    have hm_r : ((m : ℝ) ^ 100) ≤ (2 : ℝ) ^ (143 * c) := by exact_mod_cast hm_beta
    have hm_pow_nn : 0 ≤ (m : ℝ) ^ 100 := pow_nonneg (Nat.cast_nonneg m) 100
    have h2_100c_pos : (0 : ℝ) < (2 : ℝ) ^ (100 * c) := pow_pos (by norm_num) (100 * c)
    calc (64 * (d₀ : ℝ) * (m : ℝ)) ^ 100
        ≤ (16 * (m : ℝ) ^ 2 / (2 : ℝ) ^ c) ^ 100 := pow_le_pow_left₀ h64_nn h64dm 100
      _ = (2 : ℝ) ^ 400 * ((m : ℝ) ^ 100) ^ 2 / (2 : ℝ) ^ (100 * c) := by
          rw [div_pow, mul_pow, show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_mul, ← pow_mul,
            ← pow_mul]
          rw [mul_comm 2 100, pow_mul ((m : ℝ)) 100 2, mul_comm c 100]
      _ ≤ (2 : ℝ) ^ 400 * ((2 : ℝ) ^ (143 * c)) ^ 2 / (2 : ℝ) ^ (100 * c) := by
          refine div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm_pow_nn hm_r 2)
              (pow_nonneg (by norm_num) 400))
            h2_100c_pos.le
      _ = (2 : ℝ) ^ (400 + 186 * c) := by
          rw [← pow_mul]
          have hadd : 400 + 286 * c = (400 + 186 * c) + 100 * c := by ring
          have h286 : 143 * c * 2 = 286 * c := by ring
          rw [h286, ← pow_add, hadd, pow_add]
          field_simp [h2_100c_pos.ne']
  have hden_pow : (2 : ℝ) ^ (200 * c) / 2 ≤ ((2 : ℝ) ^ c - 1) ^ 200 := by
    have h29 : (2 : ℝ) ^ 29 ≤ (2 : ℝ) ^ c := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hc
    have hinv_nn : 0 ≤ (1 : ℝ) / (2 : ℝ) ^ c := div_nonneg (by norm_num) h2c_pos.le
    have hinv_le : (1 : ℝ) / (2 : ℝ) ^ c ≤ 1 := div_le_one_of_le₀ (by linarith) h2c_pos.le
    have hbern := bernoulli_one_sub_ge ((1 : ℝ) / (2 : ℝ) ^ c) hinv_nn hinv_le 200
    have hhalf : (1 / 2 : ℝ) ≤ (1 - (1 : ℝ) / (2 : ℝ) ^ c) ^ 200 := by
      have hsub : (200 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ c) ≤ 1 / 2 := by
        have h400 : (400 : ℝ) ≤ (2 : ℝ) ^ 29 := by
          exact_mod_cast (by decide : 400 ≤ 2 ^ 29)
        rw [mul_one_div, div_le_div_iff₀ h2c_pos (by norm_num)]
        linarith
      linarith
    have hsplit : (2 : ℝ) ^ c - 1 = (2 : ℝ) ^ c * (1 - (1 : ℝ) / (2 : ℝ) ^ c) := by
      field_simp [h2c_pos.ne']
    rw [hsplit, mul_pow, ← pow_mul, mul_comm c 200]
    calc (2 : ℝ) ^ (200 * c) / 2 = (2 : ℝ) ^ (200 * c) * (1 / 2) := by ring
      _ ≤ (2 : ℝ) ^ (200 * c) * (1 - (1 : ℝ) / (2 : ℝ) ^ c) ^ 200 :=
          mul_le_mul_of_nonneg_left hhalf (pow_nonneg (by norm_num) (200 * c))
  have hpow200 : base ^ 200 ≤ (1 / 2 : ℝ) ^ (14 * c - 401) := by
    dsimp [base]
    rw [div_pow]
    have h2_200c_pos : (0 : ℝ) < (2 : ℝ) ^ (200 * c) / 2 :=
      div_pos (pow_pos (by norm_num) (200 * c)) (by norm_num)
    calc (8 * Real.sqrt ((d₀ : ℝ) * (m : ℝ))) ^ 200 / ((2 : ℝ) ^ c - 1) ^ 200
        ≤ (2 : ℝ) ^ (400 + 186 * c) / ((2 : ℝ) ^ (200 * c) / 2) :=
          div_le_div₀ (pow_nonneg (by norm_num) _) hnum_pow h2_200c_pos hden_pow
      _ = (1 / 2 : ℝ) ^ (14 * c - 401) := by
          have hexp : 200 * c = (400 + 186 * c) + 1 + (14 * c - 401) := by omega
          conv_lhs => rhs; lhs; rw [hexp, pow_add, pow_add]
          rw [pow_one, one_div, inv_pow]
          have hne1 : (2 : ℝ) ^ (400 + 186 * c) ≠ 0 := (pow_pos (by norm_num) _).ne'
          have hne2 : (2 : ℝ) ^ (14 * c - 401) ≠ 0 := (pow_pos (by norm_num) _).ne'
          field_simp [hne1, hne2]
  have hlt1 : base < 1 := by
    have h32 : base ^ 200 ≤ (1 / 2 : ℝ) ^ 5 :=
      hpow200.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hlexp)
    have hlt : base ^ 200 < 1 := by linarith
    rw [← one_pow 200] at hlt
    by_contra hge
    push Not at hge
    exact absurd (one_le_pow₀ hge (n := 200)) (not_le_of_gt (by simpa using hlt))
  exact ⟨hlexp, hpow200, hlt1⟩

/-- **`[BN13-E1]` Repaired Clause-Removal Acceptance Bounds (`§7.1–§7.2`):**
When `m - m' ≤ 2 ^ (c + 1) - 1` clauses are removed from a uniform read-once `c`-CNF
(`p = (1 - 2^{-c})^m`, `p' = (1 - 2^{-c})^{m'}`), removing clauses *increases* acceptance
probability: `p' * (1 - 2^{-c}) ^ (2 ^ (c + 1) - 1) ≤ p ≤ p'`. -/
theorem bn13_e1_clause_removal_bounds {m m' c : Nat} (hc : 1 ≤ c) (hm' : m' ≤ m)
    (hdiff : m - m' ≤ 2 ^ (c + 1) - 1) :
    let q : ℚ := 1 - (1 : ℚ) / (2 : ℚ) ^ c
    let p : ℚ := q ^ m
    let p' : ℚ := q ^ m'
    p' * q ^ (2 ^ (c + 1) - 1) ≤ p ∧ p ≤ p' := by
  intro q p p'
  have h2c : (2 : ℚ) ≤ (2 : ℚ) ^ c := by
    have : 2 ^ 1 ≤ 2 ^ c := Nat.pow_le_pow_right (by decide : 0 < 2) hc
    exact_mod_cast this
  have hq0 : 0 ≤ q := by
    dsimp [q]
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith
  have hq1 : q ≤ 1 := by
    dsimp [q]; rw [sub_le_self_iff]; positivity
  refine ⟨?_, pow_le_pow_of_le_one hq0 hq1 hm'⟩
  calc p' * q ^ (2 ^ (c + 1) - 1) = q ^ (m' + (2 ^ (c + 1) - 1)) := (pow_add q _ _).symm
    _ ≤ q ^ m := pow_le_pow_of_le_one hq0 hq1 (by omega)

/-- **`[BN13-E1]` Printed Reversed Bound Refutation (`c = 2, m = 9 → m' = 8`):**
At `c = 2`, removing `1` clause from `m = 9` clauses to obtain `m' = 8` (`2^3 ∣ 8`) gives
`p = (3/4)^9 = 19683 / 262144 < 6561 / 65536 = (3/4)^8 = p'`, refuting the printed
inequality `p · (1 - 2^{-c})^{2^{c+1} - 1} ≤ p' ≤ p` while verifying the repaired
inequality `p' · (1 - 2^{-c})^{2^{c+1} - 1} ≤ p ≤ p'`. -/
theorem bn13_e1_printed_reversed_bound_refuted :
    let p : ℚ := probEvent (unifDist (Fin (9 * 2) → Bool)) (canonPartition 9 2).toROCNF.eval
    let p' : ℚ := probEvent (unifDist (Fin (8 * 2) → Bool)) (canonPartition 8 2).toROCNF.eval
    p = 19683 / 262144 ∧
      p' = 6561 / 65536 ∧
      p < p' ∧
      ¬ (p * (1 - (1 : ℚ) / (2 : ℚ) ^ 2) ^ (2 ^ (2 + 1) - 1) ≤ p' ∧ p' ≤ p) ∧
      (p' * (1 - (1 : ℚ) / (2 : ℚ) ^ 2) ^ (2 ^ (2 + 1) - 1) ≤ p ∧ p ≤ p') := by
  intro p p'
  have hp : p = (1 - (1 : ℚ) / (2 : ℚ) ^ 2) ^ 9 := (canonPartition 9 2).toROCNF_expect_unif
  have hp' : p' = (1 - (1 : ℚ) / (2 : ℚ) ^ 2) ^ 8 := (canonPartition 8 2).toROCNF_expect_unif
  rw [hp, hp']
  norm_num

end GuardsAndErrata

/-! ## Section 2: Uniform-Bit Clause Extension (`§7.1` & `§7.2`) -/

section UniformExtension

-- Coordinate bijection `Fin (m' * c) ⊕ Fin ((m - m') * c) ≃ Fin (m * c)` preserving prefix clauses.
private noncomputable def prefixIdxEquiv {m m' c : Nat} (π : RegPartition m c) (hm' : m' ≤ m) :
    Fin (m' * c) ⊕ Fin ((m - m') * c) ≃ Fin (m * c) where
  toFun
    | .inl a =>
        let p := (canonPartition m' c).blockEquiv.symm a
        π.blockEquiv (⟨p.1.1, lt_of_lt_of_le p.1.isLt hm'⟩, p.2)
    | .inr b =>
        let p := (canonPartition (m - m') c).blockEquiv.symm b
        π.blockEquiv (⟨m' + p.1.1, by have := p.1.isLt; omega⟩, p.2)
  invFun i :=
    let p := π.blockEquiv.symm i
    if h : p.1.1 < m' then
      .inl ((canonPartition m' c).blockEquiv (⟨p.1.1, h⟩, p.2))
    else
      .inr ((canonPartition (m - m') c).blockEquiv (⟨p.1.1 - m', by have := p.1.isLt; omega⟩, p.2))
  left_inv x := by
    rcases x with a | b
    · simp only
      have hq : π.blockEquiv.symm
          (π.blockEquiv (⟨((canonPartition m' c).blockEquiv.symm a).1.1,
            lt_of_lt_of_le ((canonPartition m' c).blockEquiv.symm a).1.isLt hm'⟩,
            ((canonPartition m' c).blockEquiv.symm a).2)) =
          (⟨((canonPartition m' c).blockEquiv.symm a).1.1,
            lt_of_lt_of_le ((canonPartition m' c).blockEquiv.symm a).1.isLt hm'⟩,
            ((canonPartition m' c).blockEquiv.symm a).2) := π.blockEquiv.left_inv _
      have hp1 : (π.blockEquiv.symm
          (π.blockEquiv (⟨((canonPartition m' c).blockEquiv.symm a).1.1,
            lt_of_lt_of_le ((canonPartition m' c).blockEquiv.symm a).1.isLt hm'⟩,
            ((canonPartition m' c).blockEquiv.symm a).2))).1.1 =
          ((canonPartition m' c).blockEquiv.symm a).1.1 :=
        congrArg (fun z => z.1.1) hq
      have hsnd : (π.blockEquiv.symm
          (π.blockEquiv (⟨((canonPartition m' c).blockEquiv.symm a).1.1,
            lt_of_lt_of_le ((canonPartition m' c).blockEquiv.symm a).1.isLt hm'⟩,
            ((canonPartition m' c).blockEquiv.symm a).2))).2 =
          ((canonPartition m' c).blockEquiv.symm a).2 := congrArg Prod.snd hq
      split_ifs with hlt
      · congr 1
        conv_rhs => rw [← (canonPartition m' c).blockEquiv.apply_symm_apply a]
        congr 1
        exact Prod.ext (Fin.ext hp1) hsnd
      · exfalso
        rw [hp1] at hlt
        exact hlt ((canonPartition m' c).blockEquiv.symm a).1.isLt
    · simp only
      have hq : π.blockEquiv.symm
          (π.blockEquiv (⟨m' + ((canonPartition (m - m') c).blockEquiv.symm b).1.1,
            by have := ((canonPartition (m - m') c).blockEquiv.symm b).1.isLt; omega⟩,
            ((canonPartition (m - m') c).blockEquiv.symm b).2)) =
          (⟨m' + ((canonPartition (m - m') c).blockEquiv.symm b).1.1,
            by have := ((canonPartition (m - m') c).blockEquiv.symm b).1.isLt; omega⟩,
            ((canonPartition (m - m') c).blockEquiv.symm b).2) := π.blockEquiv.left_inv _
      have hp1 : (π.blockEquiv.symm
          (π.blockEquiv (⟨m' + ((canonPartition (m - m') c).blockEquiv.symm b).1.1,
            by have := ((canonPartition (m - m') c).blockEquiv.symm b).1.isLt; omega⟩,
            ((canonPartition (m - m') c).blockEquiv.symm b).2))).1.1 =
          m' + ((canonPartition (m - m') c).blockEquiv.symm b).1.1 :=
        congrArg (fun z => z.1.1) hq
      have hsnd : (π.blockEquiv.symm
          (π.blockEquiv (⟨m' + ((canonPartition (m - m') c).blockEquiv.symm b).1.1,
            by have := ((canonPartition (m - m') c).blockEquiv.symm b).1.isLt; omega⟩,
            ((canonPartition (m - m') c).blockEquiv.symm b).2))).2 =
          ((canonPartition (m - m') c).blockEquiv.symm b).2 := congrArg Prod.snd hq
      split_ifs with hlt
      · exfalso
        omega
      · congr 1
        conv_rhs => rw [← (canonPartition (m - m') c).blockEquiv.apply_symm_apply b]
        congr 1
        refine Prod.ext (Fin.ext ?_) hsnd
        dsimp only
        omega
  right_inv i := by
    simp only
    by_cases h : (π.blockEquiv.symm i).1.1 < m'
    · simp [h]
    · simp only [h, ↓reduceDIte]
      have hl := (canonPartition (m - m') c).blockEquiv.left_inv
        (⟨(π.blockEquiv.symm i).1.1 - m', by have := (π.blockEquiv.symm i).1.isLt; omega⟩,
          (π.blockEquiv.symm i).2)
      have heq1 : ((canonPartition (m - m') c).blockEquiv.symm
          ((canonPartition (m - m') c).blockEquiv
            (⟨(π.blockEquiv.symm i).1.1 - m', by have := (π.blockEquiv.symm i).1.isLt; omega⟩,
              (π.blockEquiv.symm i).2))).1.1 = (π.blockEquiv.symm i).1.1 - m' :=
        congrArg (fun z => z.1.1) hl
      have heq2 : ((canonPartition (m - m') c).blockEquiv.symm
          ((canonPartition (m - m') c).blockEquiv
            (⟨(π.blockEquiv.symm i).1.1 - m', by have := (π.blockEquiv.symm i).1.isLt; omega⟩,
              (π.blockEquiv.symm i).2))).2 = (π.blockEquiv.symm i).2 :=
        congrArg Prod.snd hl
      have hlt_b : m' + ((canonPartition (m - m') c).blockEquiv.symm
          ((canonPartition (m - m') c).blockEquiv
            (⟨(π.blockEquiv.symm i).1.1 - m', by have := (π.blockEquiv.symm i).1.isLt; omega⟩,
              (π.blockEquiv.symm i).2))).1.1 < m := by
        rw [heq1]
        have := (π.blockEquiv.symm i).1.isLt
        omega
      have hprod : (⟨m' + ((canonPartition (m - m') c).blockEquiv.symm
          ((canonPartition (m - m') c).blockEquiv
            (⟨(π.blockEquiv.symm i).1.1 - m', by have := (π.blockEquiv.symm i).1.isLt; omega⟩,
              (π.blockEquiv.symm i).2))).1.1,
          hlt_b⟩,
          ((canonPartition (m - m') c).blockEquiv.symm
          ((canonPartition (m - m') c).blockEquiv
            (⟨(π.blockEquiv.symm i).1.1 - m', by have := (π.blockEquiv.symm i).1.isLt; omega⟩,
              (π.blockEquiv.symm i).2))).2) = π.blockEquiv.symm i :=
        Prod.ext (Fin.ext (by dsimp only; omega)) heq2
      rw [hprod, π.blockEquiv.apply_symm_apply]

-- Combine `u : Fin (m' * c) → Bool` and `v : Fin ((m - m') * c) → Bool` into `Fin (m * c) → Bool`.
private noncomputable def prefixVecEquiv {m m' c : Nat} (π : RegPartition m c) (hm' : m' ≤ m) :
    (Fin (m' * c) → Bool) × (Fin ((m - m') * c) → Bool) ≃ (Fin (m * c) → Bool) where
  toFun p i :=
    match (prefixIdxEquiv π hm').symm i with
    | .inl a => p.1 a
    | .inr b => p.2 b
  invFun x :=
    (fun a => x (prefixIdxEquiv π hm' (.inl a)),
      fun b => x (prefixIdxEquiv π hm' (.inr b)))
  left_inv p := by
    ext a
    · simp [(prefixIdxEquiv π hm').symm_apply_apply (.inl a)]
    · simp [(prefixIdxEquiv π hm').symm_apply_apply (.inr a)]
  right_inv x := by
    ext i
    rcases h : (prefixIdxEquiv π hm').symm i with a | b
    · have hi : i = prefixIdxEquiv π hm' (.inl a) := by
        rw [← h, (prefixIdxEquiv π hm').apply_symm_apply]
      rw [hi]; simp
    · have hi : i = prefixIdxEquiv π hm' (.inr b) := by
        rw [← h, (prefixIdxEquiv π hm').apply_symm_apply]
      rw [hi]; simp

-- Prefix clause weight of `prefixVecEquiv π hm' (u, v)` splits over `u` and `v`.
private theorem piWeight_prefixVecEquiv {m m' c : Nat} (π : RegPartition m c) (hm' : m' ≤ m)
    (u : Fin (m' * c) → Bool) (v : Fin ((m - m') * c) → Bool) :
    piWeight π (prefixVecEquiv π hm' (u, v)) =
      piWeight (canonPartition m' c) u + piWeight (canonPartition (m - m') c) v := by
  rw [piWeight_bitsEquiv π, piWeight_bitsEquiv (canonPartition m' c),
    piWeight_bitsEquiv (canonPartition (m - m') c)]
  have hbit_l : ∀ j₁ : Fin m',
      π.bitsEquiv (prefixVecEquiv π hm' (u, v)) ⟨j₁.1, lt_of_lt_of_le j₁.isLt hm'⟩ =
        (canonPartition m' c).bitsEquiv u j₁ := by
    intro j₁; funext k
    simp only [RegPartition.bitsEquiv, Equiv.coe_fn_mk, prefixVecEquiv]
    have hidx : prefixIdxEquiv π hm' (.inl ((canonPartition m' c).blockEquiv (j₁, k))) =
        π.blockEquiv (⟨j₁.1, lt_of_lt_of_le j₁.isLt hm'⟩, k) := by
      simp [prefixIdxEquiv]
    rw [← hidx, (prefixIdxEquiv π hm').symm_apply_apply]
  have hbit_r : ∀ j₂ : Fin (m - m'),
      π.bitsEquiv (prefixVecEquiv π hm' (u, v)) ⟨m' + j₂.1, by have := j₂.isLt; omega⟩ =
        (canonPartition (m - m') c).bitsEquiv v j₂ := by
    intro j₂; funext k
    simp only [RegPartition.bitsEquiv, Equiv.coe_fn_mk, prefixVecEquiv]
    have hidx : prefixIdxEquiv π hm' (.inr ((canonPartition (m - m') c).blockEquiv (j₂, k))) =
        π.blockEquiv (⟨m' + j₂.1, by have := j₂.isLt; omega⟩, k) := by
      simp [prefixIdxEquiv]
    rw [← hidx, (prefixIdxEquiv π hm').symm_apply_apply]
  have huniv : (Finset.univ : Finset (Fin m)) =
      (Finset.univ.image (fun j₁ : Fin m' => (⟨j₁.1, lt_of_lt_of_le j₁.isLt hm'⟩ : Fin m))) ∪
        (Finset.univ.image (fun j₂ : Fin (m - m') =>
          (⟨m' + j₂.1, by have := j₂.isLt; omega⟩ : Fin m))) := by
    ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
    by_cases h : j.1 < m'
    · left; exact ⟨⟨j.1, h⟩, Fin.ext rfl⟩
    · right; exact ⟨⟨j.1 - m', by have := j.isLt; omega⟩, Fin.ext (by dsimp only; omega)⟩
  have hdisj : Disjoint
      ((Finset.univ.image (fun j₁ : Fin m' => (⟨j₁.1, lt_of_lt_of_le j₁.isLt hm'⟩ : Fin m))).filter
        (fun j => π.bitsEquiv (prefixVecEquiv π hm' (u, v)) j ≠ fun _ => false))
      ((Finset.univ.image (fun j₂ : Fin (m - m') =>
        (⟨m' + j₂.1, by have := j₂.isLt; omega⟩ : Fin m))).filter
        (fun j => π.bitsEquiv (prefixVecEquiv π hm' (u, v)) j ≠ fun _ => false)) := by
    rw [Finset.disjoint_left]
    rintro j hj₁ hj₂
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj₁).1
    obtain ⟨j₂, _, hEq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj₂).1
    have hv := congrArg Fin.val hEq
    dsimp only at hv
    omega
  rw [huniv, Finset.filter_union, Finset.card_union_of_disjoint hdisj]
  congr 1
  · refine Finset.card_bij (fun j hj =>
        ⟨j.1, by
          obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).1
          exact j₁.isLt⟩) ?_ ?_ ?_
    · intro j hj
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).1
      have hne := (Finset.mem_filter.mp hj).2
      rw [hbit_l j₁] at hne
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    · intro a₁ _ a₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin m' → Nat) h)
    · intro j₁ hj₁
      refine ⟨⟨j₁.1, lt_of_lt_of_le j₁.isLt hm'⟩, Finset.mem_filter.mpr ⟨?_, ?_⟩, Fin.ext rfl⟩
      · exact Finset.mem_image.mpr ⟨j₁, Finset.mem_univ _, rfl⟩
      · rw [hbit_l j₁]; exact (Finset.mem_filter.mp hj₁).2
  · refine Finset.card_bij (fun j hj =>
        ⟨j.1 - m', by
          obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).1
          dsimp only; have := j₂.isLt; omega⟩) ?_ ?_ ?_
    · intro j hj
      obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).1
      have hne := (Finset.mem_filter.mp hj).2
      rw [hbit_r j₂] at hne
      have heq : (⟨(⟨m' + j₂.1, by have := j₂.isLt; omega⟩ : Fin m).1 - m',
          by dsimp only; have := j₂.isLt; omega⟩ : Fin (m - m')) = j₂ :=
        Fin.ext (by dsimp only; omega)
      rw [heq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    · intro a₁ ha₁ a₂ ha₂ h
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ha₁).1
      obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ha₂).1
      have hv := congrArg (Fin.val : Fin (m - m') → Nat) h
      dsimp only at hv
      exact Fin.ext (by dsimp only; omega)
    · intro j₂ hj₂
      refine ⟨⟨m' + j₂.1, by have := j₂.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j₂, Finset.mem_univ _, rfl⟩, ?_⟩,
        Fin.ext (by dsimp only; omega)⟩
      rw [hbit_r j₂]
      exact (Finset.mem_filter.mp hj₂).2

/-- Extend a distribution `μ` on the `m'`-clause prefix (`canonPartition m' c`) to a full
`m`-clause partition `π : RegPartition m c` by sampling the remaining `(m - m') * c` bits
independently and uniformly (`§7.1` & `§7.2`). -/
noncomputable def extendPrefixDist {m m' c : Nat} (π : RegPartition m c) (hm' : m' ≤ m)
    (μ : QDist (Fin (m' * c) → Bool)) : QDist (Fin (m * c) → Bool) :=
  mapDist (prefixVecEquiv π hm')
    (prodDist μ (unifDist (Fin ((m - m') * c) → Bool)))

-- Helper: `probEvent D E = 0` and `E x = true` implies `D.p x = 0`.
private theorem probEvent_zero_apply {α : Type} [Fintype α] {D : QDist α} {E : α → Bool}
    (h0 : probEvent D E = 0) {x : α} (hx : E x = true) : D.p x = 0 := by
  unfold probEvent at h0
  have hnonneg : ∀ a ∈ (Finset.univ : Finset α),
      (0 : ℚ) ≤ if E a = true then D.p a else 0 := fun a _ => by
    split_ifs
    · exact D.nonneg a
    · exact le_rfl
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h0 x (Finset.mem_univ x)
  simpa [hx] using hterm

/-- **Non-Hitting Preservation under Uniform Extension (`§7.1` & `§7.2`):**
If `probEvent μ (canonPartition m' c).toROCNF.eval = 0`, then `extendPrefixDist π hm' μ` also
has zero probability of satisfying `π.toROCNF`. -/
theorem extendPrefixDist_nonHitting {m m' c : Nat} (π : RegPartition m c) (hm' : m' ≤ m)
    {μ : QDist (Fin (m' * c) → Bool)}
    (h0 : probEvent μ (canonPartition m' c).toROCNF.eval = 0) :
    probEvent (extendPrefixDist π hm' μ) π.toROCNF.eval = 0 := by
  unfold extendPrefixDist
  rw [probEvent_mapDist]
  unfold probEvent prodDist
  refine Finset.sum_eq_zero fun p _ => ?_
  dsimp only [Function.comp_apply]
  by_cases hp : π.toROCNF.eval (prefixVecEquiv π hm' p) = true
  · have hw : piWeight π (prefixVecEquiv π hm' p) = m :=
      (π.toROCNF_eval_iff_piWeight _).mp hp
    have hw_split := piWeight_prefixVecEquiv π hm' p.1 p.2
    have hp_eq : prefixVecEquiv π hm' (p.1, p.2) = prefixVecEquiv π hm' p := rfl
    rw [hp_eq] at hw_split
    have hw1_le : piWeight (canonPartition m' c) p.1 ≤ m' := piWeight_le _ _
    have hw2_le : piWeight (canonPartition (m - m') c) p.2 ≤ m - m' := piWeight_le _ _
    have hw1_eq : piWeight (canonPartition m' c) p.1 = m' := by omega
    have hu : (canonPartition m' c).toROCNF.eval p.1 = true :=
      ((canonPartition m' c).toROCNF_eval_iff_piWeight _).mpr hw1_eq
    have hμ0 : μ.p p.1 = 0 := probEvent_zero_apply h0 hu
    simp [hp, hμ0]
  · simp [hp]

-- Product expectation factorization for Fourier characters under `extendPrefixDist`.
private theorem expect_prefixVec_chi_split {m m' c : Nat} (π : RegPartition m c) (hm' : m' ≤ m)
    (μ : QDist (Fin (m' * c) → Bool)) (z : Fin (m * c) → Bool) :
    let z₁ : Fin (m' * c) → Bool := fun a => z (prefixIdxEquiv π hm' (.inl a))
    let z₂ : Fin ((m - m') * c) → Bool := fun b => z (prefixIdxEquiv π hm' (.inr b))
    biasAt (extendPrefixDist π hm' μ) z =
      biasAt μ z₁ * expect (unifDist (Fin ((m - m') * c) → Bool)) (chi (vecSupp z₂)) := by
  intro z₁ z₂
  unfold biasAt extendPrefixDist
  rw [expect_mapDist]
  have hchi : ∀ p : (Fin (m' * c) → Bool) × (Fin ((m - m') * c) → Bool),
      chi (vecSupp z) (prefixVecEquiv π hm' p) =
        chi (vecSupp z₁) p.1 * chi (vecSupp z₂) p.2 := by
    intro p
    unfold chi
    have hfilt : vecSupp z =
        (Finset.image (fun a => prefixIdxEquiv π hm' (.inl a)) (vecSupp z₁)) ∪
          (Finset.image (fun b => prefixIdxEquiv π hm' (.inr b)) (vecSupp z₂)) := by
      ext i
      simp only [vecSupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image, z₁, z₂]
      constructor
      · intro hi
        rcases h : (prefixIdxEquiv π hm').symm i with a | b
        · have hieq : i = prefixIdxEquiv π hm' (.inl a) := by
            rw [← h, (prefixIdxEquiv π hm').apply_symm_apply]
          left; exact ⟨a, by rw [← hieq]; exact hi, hieq.symm⟩
        · have hieq : i = prefixIdxEquiv π hm' (.inr b) := by
            rw [← h, (prefixIdxEquiv π hm').apply_symm_apply]
          right; exact ⟨b, by rw [← hieq]; exact hi, hieq.symm⟩
      · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) <;> assumption
    have hdisj : Disjoint
        (Finset.image (fun a => prefixIdxEquiv π hm' (.inl a)) (vecSupp z₁))
        (Finset.image (fun b => prefixIdxEquiv π hm' (.inr b)) (vecSupp z₂)) := by
      rw [Finset.disjoint_left]
      rintro i h₁ h₂
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨b, _, hEq⟩ := Finset.mem_image.mp h₂
      cases (prefixIdxEquiv π hm').injective hEq
    rw [hfilt, Finset.prod_union hdisj]
    congr 1
    · rw [Finset.prod_image]
      · refine Finset.prod_congr rfl fun a _ => ?_
        simp [prefixVecEquiv, (prefixIdxEquiv π hm').symm_apply_apply (.inl a)]
      · intro a₁ _ a₂ _ h
        exact Sum.inl.inj ((prefixIdxEquiv π hm').injective h)
    · rw [Finset.prod_image]
      · refine Finset.prod_congr rfl fun b _ => ?_
        simp [prefixVecEquiv, (prefixIdxEquiv π hm').symm_apply_apply (.inr b)]
      · intro b₁ _ b₂ _ h
        exact Sum.inr.inj ((prefixIdxEquiv π hm').injective h)
  unfold expect prodDist
  simp only [Function.comp_apply, hchi]
  rw [Fintype.sum_prod_type]
  calc ∑ a : Fin (m' * c) → Bool,
          ∑ b : Fin ((m - m') * c) → Bool,
            μ.p a * (unifDist (Fin ((m - m') * c) → Bool)).p b *
              (chi (vecSupp z₁) a * chi (vecSupp z₂) b)
      = ∑ a : Fin (m' * c) → Bool,
          (μ.p a * chi (vecSupp z₁) a) *
            ∑ b : Fin ((m - m') * c) → Bool,
              (unifDist (Fin ((m - m') * c) → Bool)).p b * chi (vecSupp z₂) b := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
    _ = (∑ a, μ.p a * chi (vecSupp z₁) a) *
          ∑ b, (unifDist (Fin ((m - m') * c) → Bool)).p b * chi (vecSupp z₂) b := by
          rw [← Finset.sum_mul]

-- Shared helper: `(vecSuppEquiv n).symm S` is nonzero when `S ≠ ∅`, with `vecSupp` equal to `S`.
private theorem vecSupp_symm_spec {n : Nat} {S : Finset (Fin n)} (hS : S ≠ ∅) :
    (vecSuppEquiv n).symm S ≠ (fun _ => false) ∧ vecSupp ((vecSuppEquiv n).symm S) = S := by
  have hsupp : vecSupp ((vecSuppEquiv n).symm S) = S := by
    change (vecSuppEquiv n) ((vecSuppEquiv n).symm S) = S
    exact (vecSuppEquiv n).apply_symm_apply S
  refine ⟨?_, hsupp⟩
  intro hz
  apply hS
  have hz' := congrArg vecSupp hz
  have h0 : vecSupp (fun _ : Fin n => false) = ∅ := (vecSupp_eq_empty_iff _).mpr rfl
  rw [hsupp, h0] at hz'
  exact hz'

/-- **Bias Preservation under Uniform Extension (`§7.1`):**
`bias (extendPrefixDist π hm' μ) ≤ bias μ`. -/
theorem extendPrefixDist_bias_le {m m' c : Nat} (π : RegPartition m c) (hm' : m' ≤ m)
    (μ : QDist (Fin (m' * c) → Bool)) :
    bias (extendPrefixDist π hm' μ) ≤ bias μ := by
  rw [bias_le_iff_isEpsBiased _ (bias_nonneg μ)]
  intro S hS
  let z : Fin (m * c) → Bool := (vecSuppEquiv (m * c)).symm S
  have hz : z ≠ fun _ => false := (vecSupp_symm_spec hS).1
  have hsupp : vecSupp z = S := (vecSupp_symm_spec hS).2
  have hsplit := expect_prefixVec_chi_split π hm' μ z
  let z₁ : Fin (m' * c) → Bool := fun a => z (prefixIdxEquiv π hm' (.inl a))
  let z₂ : Fin ((m - m') * c) → Bool := fun b => z (prefixIdxEquiv π hm' (.inr b))
  have hbias_eq : expect (extendPrefixDist π hm' μ) (chi S) =
      biasAt μ z₁ * expect (unifDist (Fin ((m - m') * c) → Bool)) (chi (vecSupp z₂)) := by
    rw [← hsupp]
    exact hsplit
  rw [hbias_eq]
  by_cases hz2 : z₂ = fun _ => false
  · have hz2_supp : vecSupp z₂ = ∅ := (vecSupp_eq_empty_iff z₂).mpr hz2
    have hz1_ne : z₁ ≠ fun _ => false := by
      intro h1
      apply hz
      funext i
      rcases h : (prefixIdxEquiv π hm').symm i with a | b
      · have hi : i = prefixIdxEquiv π hm' (.inl a) := by
          rw [← h, (prefixIdxEquiv π hm').apply_symm_apply]
        rw [hi]; exact congrFun h1 a
      · have hi : i = prefixIdxEquiv π hm' (.inr b) := by
          rw [← h, (prefixIdxEquiv π hm').apply_symm_apply]
        rw [hi]; exact congrFun hz2 b
    have hz1_supp : vecSupp z₁ ≠ ∅ := by
      intro hem
      exact hz1_ne ((vecSupp_eq_empty_iff z₁).mp hem)
    rw [hz2_supp, expect_unif_chi]
    simp only [↓reduceIte, mul_one]
    exact isEpsBiased_bias μ (vecSupp z₁) hz1_supp
  · have hsupp_ne : vecSupp z₂ ≠ ∅ := by
      intro hem
      exact hz2 ((vecSupp_eq_empty_iff z₂).mp hem)
    rw [expect_unif_chi]
    simp only [hsupp_ne, ↓reduceIte, mul_zero, abs_zero]
    exact bias_nonneg μ

/-- **Limited Independence Preservation under Uniform Extension (`§7.2`):**
`IsDPiWiseIndep (canonPartition m' c) μ d → IsDPiWiseIndep π (extendPrefixDist π hm' μ) d`. -/
theorem extendPrefixDist_isDPiWiseIndep {m m' c d : Nat} (π : RegPartition m c) (hm' : m' ≤ m)
    {μ : QDist (Fin (m' * c) → Bool)}
    (hInd : IsDPiWiseIndep (canonPartition m' c) μ d) :
    IsDPiWiseIndep π (extendPrefixDist π hm' μ) d := by
  rw [isDPiWiseIndep_iff_biasAt_eq_zero] at hInd ⊢
  intro z hz hw
  have hsplit := expect_prefixVec_chi_split π hm' μ z
  let z₁ : Fin (m' * c) → Bool := fun a => z (prefixIdxEquiv π hm' (.inl a))
  let z₂ : Fin ((m - m') * c) → Bool := fun b => z (prefixIdxEquiv π hm' (.inr b))
  change biasAt (extendPrefixDist π hm' μ) z =
      biasAt μ z₁ * expect (unifDist (Fin ((m - m') * c) → Bool)) (chi (vecSupp z₂)) at hsplit
  rw [hsplit]
  by_cases hz2 : z₂ = fun _ => false
  · have hz1_ne : z₁ ≠ fun _ => false := by
      intro h1
      apply hz
      funext i
      rcases h : (prefixIdxEquiv π hm').symm i with a | b
      · have hi : i = prefixIdxEquiv π hm' (.inl a) := by
          rw [← h, (prefixIdxEquiv π hm').apply_symm_apply]
        rw [hi]; exact congrFun h1 a
      · have hi : i = prefixIdxEquiv π hm' (.inr b) := by
          rw [← h, (prefixIdxEquiv π hm').apply_symm_apply]
        rw [hi]; exact congrFun hz2 b
    have hzeq : prefixVecEquiv π hm' (z₁, z₂) = z := by
      ext i
      rcases h : (prefixIdxEquiv π hm').symm i with a | b
      · have hi : i = prefixIdxEquiv π hm' (.inl a) := by
          rw [← h, (prefixIdxEquiv π hm').apply_symm_apply]
        simp [prefixVecEquiv, h, hi, z₁]
      · have hi : i = prefixIdxEquiv π hm' (.inr b) := by
          rw [← h, (prefixIdxEquiv π hm').apply_symm_apply]
        simp [prefixVecEquiv, h, hi, z₂]
    have hw1 : piWeight (canonPartition m' c) z₁ ≤ d := by
      have hw_split := piWeight_prefixVecEquiv π hm' z₁ z₂
      rw [hzeq] at hw_split
      omega
    rw [hInd z₁ hz1_ne hw1, zero_mul]
  · have hsupp_ne : vecSupp z₂ ≠ ∅ := by
      intro hem
      exact hz2 ((vecSupp_eq_empty_iff z₂).mp hem)
    rw [expect_unif_chi]
    simp only [hsupp_ne, ↓reduceIte, mul_zero]

-- Shared arithmetic package for rounding `m` down to `m' := (m / 2^{c+1}) * 2^{c+1}`.
private theorem clause_rounding_specs {m c : Nat} (_hc : 1 ≤ c) (hm_lo : 200 * 2 ^ c ≤ m) :
    let m' := (m / 2 ^ (c + 1)) * 2 ^ (c + 1)
    m' ≤ m ∧ m - m' ≤ 2 ^ (c + 1) - 1 ∧ m - (2 ^ (c + 1) - 1) ≤ m' ∧
      200 * 2 ^ c ≤ m' ∧ 2 ^ (c + 1) ∣ m' ∧ m ≤ 2 * m' := by
  intro m'
  have hm'_le : m' ≤ m := Nat.div_mul_le_self m (2 ^ (c + 1))
  have hm_lt : m < m' + 2 ^ (c + 1) := by
    have h := Nat.lt_mul_div_succ m (Nat.pow_pos (by decide : 0 < 2) (n := c + 1))
    dsimp [m']
    linarith [Nat.mul_comm (2 ^ (c + 1)) (m / 2 ^ (c + 1))]
  have hdiff : m - m' ≤ 2 ^ (c + 1) - 1 := by omega
  have hm'_ge_sub : m - (2 ^ (c + 1) - 1) ≤ m' := by omega
  have hm'_lo : 200 * 2 ^ c ≤ m' := by
    have hq_200 : 100 ≤ m / 2 ^ (c + 1) := by
      rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))]
      calc 100 * 2 ^ (c + 1) = 100 * (2 * 2 ^ c) := by rw [pow_succ']
        _ = 200 * 2 ^ c := by ring
        _ ≤ m := hm_lo
    dsimp [m']
    calc 200 * 2 ^ c = 100 * 2 ^ (c + 1) := by rw [pow_succ']; ring
      _ ≤ (m / 2 ^ (c + 1)) * 2 ^ (c + 1) := Nat.mul_le_mul_right _ hq_200
  have hdiv : 2 ^ (c + 1) ∣ m' := dvd_mul_left (2 ^ (c + 1)) (m / 2 ^ (c + 1))
  have hm_2m' : m ≤ 2 * m' := by
    have h1 : 2 ^ (c + 1) ≤ 200 * 2 ^ c := by rw [pow_succ']; omega
    have h2 : 2 ^ (c + 1) ≤ m' := h1.trans hm'_lo
    omega
  exact ⟨hm'_le, hdiff, hm'_ge_sub, hm'_lo, hdiv, hm_2m'⟩

end UniformExtension

/-! ## Section 3: Small-Bias Non-Hitting Theorems & Duals (`Cor 7.1`, `Thm 1.4`, `Cor 1.5`, `Cor 1.6`) -/

section SmallBiasMainTheorems

/-- **`BN13` Corollary 7.1 (`§7.1`, with explicit `29 ≤ c` guard):**
Assume `29 ≤ c`, `200 * 2 ^ c ≤ m`, `m ^ 100 ≤ 2 ^ (143 * c)` (the `β = 0.43` bound
`m / 2^c ≤ 2^{0.43 c}`), and `2 ^ (c + 1) ∣ m`. Let `d₀ := (m / 2 ^ c) / 4`.
Then for any `c`-regular `m`-partition `π`, there exists a `π`-symmetric `(d₀, π)`-wise
independent distribution `μ` on `{0, 1}^{m c}` such that `μ(F_π = 1) = 0`, `50 ≤ d₀`,
`(bias μ)^200 ≤ 2^200 · (1/2)^{(14 c - 401) d₀}`, and in logarithmic form
`(bias μ)^200 ≤ 2^200 · exp(-(5 log 2 / 4147) · (log m / log 2) · (m / 2^c))`. -/
theorem bn13_cor7_1 {m c : Nat} (hc : 29 ≤ c) (hm_lo : 200 * 2 ^ c ≤ m)
    (hm_beta : m ^ 100 ≤ 2 ^ (143 * c)) (hdiv : 2 ^ (c + 1) ∣ m) (π : RegPartition m c) :
    let d₀ := (m / 2 ^ c) / 4
    ∃ μ : QDist (Fin (m * c) → Bool),
      IsPiSymmetric π μ ∧ IsDPiWiseIndep π μ d₀ ∧ probEvent μ π.toROCNF.eval = 0 ∧
      50 ≤ d₀ ∧
      (bias μ : ℝ) ≤ 2 * ((8 * Real.sqrt ((d₀ : ℝ) * (m : ℝ))) / ((2 : ℝ) ^ c - 1)) ^ d₀ ∧
      (bias μ : ℝ) ^ 200 ≤ (2 : ℝ) ^ 200 * ((1 / 2 : ℝ) ^ (14 * c - 401)) ^ d₀ ∧
      (bias μ : ℝ) ^ 200 ≤
        (2 : ℝ) ^ 200 * Real.exp (-(100 * Real.log 2 / 4147) *
          (Real.log (m : ℝ) / Real.log 2) * ((m : ℝ) / (2 : ℝ) ^ c)) := by
  intro d₀
  have hm_hi : m ≤ 2 ^ (2 * c) := by
    have hpow : m ^ 100 ≤ (2 ^ (2 * c)) ^ 100 := by
      rw [← pow_mul]
      exact hm_beta.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    exact (Nat.pow_le_pow_iff_left (by decide : 100 ≠ 0)).mp hpow
  obtain ⟨hd50, ⟨μ, hSym, hInd, h0⟩⟩ :=
    bn13_lemma6_3 (by omega : 8 ≤ c) hm_lo hm_hi hdiv π
  have hm2c : 2 ^ c ≤ m := le_trans (Nat.le_mul_of_pos_left (2 ^ c) (by decide)) hm_lo
  have hbias_cor53 :=
    bn13_cor5_3 (by omega : 1 ≤ c) hm2c (by omega : 1 ≤ d₀) π hSym hInd
  obtain ⟨_, hbase200, _⟩ := bn13_beta43_base_lt_one_of_c29 hc hm_lo hm_beta
  let base : ℝ := (8 * Real.sqrt ((d₀ : ℝ) * (m : ℝ))) / ((2 : ℝ) ^ c - 1)
  have hbias_nn : 0 ≤ (bias μ : ℝ) := by exact_mod_cast bias_nonneg μ
  have h2c_pos : (0 : ℝ) < (2 : ℝ) ^ c := pow_pos (by norm_num) c
  have hbase_nn : 0 ≤ base := by
    have hden : (0 : ℝ) < (2 : ℝ) ^ c - 1 := by
      have : (2 : ℝ) ≤ (2 : ℝ) ^ c := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ c)
      linarith
    exact div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hden.le
  have hbias_pow200 : (bias μ : ℝ) ^ 200 ≤ (2 : ℝ) ^ 200 * ((1 / 2 : ℝ) ^ (14 * c - 401)) ^ d₀ := by
    have h1 : (bias μ : ℝ) ^ 200 ≤ (2 * base ^ d₀) ^ 200 :=
      pow_le_pow_left₀ hbias_nn hbias_cor53 200
    have h2 : (2 * base ^ d₀) ^ 200 = (2 : ℝ) ^ 200 * (base ^ 200) ^ d₀ := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm d₀ 200]
    have h3 : (base ^ 200) ^ d₀ ≤ ((1 / 2 : ℝ) ^ (14 * c - 401)) ^ d₀ :=
      pow_le_pow_left₀ (pow_nonneg hbase_nn 200) hbase200 d₀
    calc (bias μ : ℝ) ^ 200 ≤ (2 : ℝ) ^ 200 * (base ^ 200) ^ d₀ := h2 ▸ h1
      _ ≤ (2 : ℝ) ^ 200 * ((1 / 2 : ℝ) ^ (14 * c - 401)) ^ d₀ :=
          mul_le_mul_of_nonneg_left h3 (pow_nonneg (by norm_num) 200)
  have hlog_bound :
      ((1 / 2 : ℝ) ^ (14 * c - 401)) ^ d₀ ≤
        Real.exp (-(100 * Real.log 2 / 4147) *
          (Real.log (m : ℝ) / Real.log 2) * ((m : ℝ) / (2 : ℝ) ^ c)) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      have : 0 < m := lt_of_lt_of_le (Nat.pow_pos (by decide)) hm2c
      exact_mod_cast this
    have hc_log : (100 / 143 : ℝ) * (Real.log (m : ℝ) / Real.log 2) ≤ (c : ℝ) := by
      have hm_r : (m : ℝ) ^ 100 ≤ (2 : ℝ) ^ (143 * c) := by exact_mod_cast hm_beta
      have hlog_le : Real.log ((m : ℝ) ^ 100) ≤ Real.log ((2 : ℝ) ^ (143 * c)) :=
        Real.log_le_log (pow_pos hm_pos 100) hm_r
      rw [Real.log_pow, Real.log_pow] at hlog_le
      push_cast at hlog_le
      rw [mul_div_assoc', div_le_iff₀ hlog2]
      linarith
    have h14_ge : (5 / 29 : ℝ) * (c : ℝ) ≤ ((14 * c - 401 : Nat) : ℝ) := by
      have hc29 : 401 * 29 ≤ 401 * c := Nat.mul_le_mul_left 401 hc
      have hnat : 5 * c ≤ 29 * (14 * c - 401) := by omega
      have hreal : (5 : ℝ) * (c : ℝ) ≤ 29 * ((14 * c - 401 : Nat) : ℝ) := by exact_mod_cast hnat
      linarith
    have hd0_ge : (1 / 5 : ℝ) * ((m : ℝ) / (2 : ℝ) ^ c) ≤ (d₀ : ℝ) := by
      have hm2c_200 : 200 ≤ m / 2 ^ c := by
        rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))]
        exact hm_lo
      have hnat : 4 * (m / 2 ^ c) ≤ 20 * d₀ := by dsimp [d₀]; omega
      have h5d' : (m : ℝ) / (2 : ℝ) ^ c ≤ 5 * (d₀ : ℝ) := by
        have : (m : ℝ) ≤ 5 * (d₀ : ℝ) * (2 : ℝ) ^ c := by
          have hnat2 : m ≤ 5 * d₀ * 2 ^ c := by
            have hrem : m % 2 ^ c < 2 ^ c := Nat.mod_lt _ (Nat.pow_pos (by decide))
            have hdiv_eq : m = (m / 2 ^ c) * 2 ^ c + m % 2 ^ c := by
              rw [Nat.mul_comm]
              exact (Nat.div_add_mod m (2 ^ c)).symm
            have h1 : m / 2 ^ c + 1 ≤ 5 * d₀ := by omega
            calc m = (m / 2 ^ c) * 2 ^ c + m % 2 ^ c := hdiv_eq
              _ ≤ (m / 2 ^ c) * 2 ^ c + 2 ^ c := by omega
              _ = (m / 2 ^ c + 1) * 2 ^ c := by ring
              _ ≤ 5 * d₀ * 2 ^ c := Nat.mul_le_mul_right _ h1
          exact_mod_cast hnat2
        rw [div_le_iff₀ h2c_pos]
        exact this
      linarith
    have hlog_m_nn : 0 ≤ Real.log (m : ℝ) / Real.log 2 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      exact div_nonneg (Real.log_nonneg hm1) hlog2.le
    have h1 : (500 / 4147 : ℝ) * (Real.log (m : ℝ) / Real.log 2) ≤
        ((14 * c - 401 : Nat) : ℝ) := by
      have hstep1 : (5 / 29 : ℝ) * ((100 / 143 : ℝ) * (Real.log (m : ℝ) / Real.log 2)) ≤
          (5 / 29 : ℝ) * (c : ℝ) := mul_le_mul_of_nonneg_left hc_log (by norm_num)
      have hstep2 := hstep1.trans h14_ge
      linarith
    have h1_nn : 0 ≤ (500 / 4147 : ℝ) * (Real.log (m : ℝ) / Real.log 2) :=
      mul_nonneg (by norm_num) hlog_m_nn
    have hm_div_nn : 0 ≤ (1 / 5 : ℝ) * ((m : ℝ) / (2 : ℝ) ^ c) :=
      mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg m) h2c_pos.le)
    have hprod_ge : (100 / 4147 : ℝ) * (Real.log (m : ℝ) / Real.log 2) * ((m : ℝ) / (2 : ℝ) ^ c) ≤
        ((14 * c - 401 : Nat) : ℝ) * (d₀ : ℝ) := by
      have hmul := mul_le_mul h1 hd0_ge hm_div_nn (h1_nn.trans h1)
      have heq1 : (100 / 4147 : ℝ) * (Real.log (m : ℝ) / Real.log 2) * ((m : ℝ) / (2 : ℝ) ^ c) =
          (500 / 4147 : ℝ) * (Real.log (m : ℝ) / Real.log 2) *
            ((1 / 5 : ℝ) * ((m : ℝ) / (2 : ℝ) ^ c)) := by ring
      rw [heq1]
      exact hmul
    have hhalf_eq : ((1 / 2 : ℝ) ^ (14 * c - 401)) ^ d₀ =
        Real.exp (-((14 * c - 401 : Nat) : ℝ) * (d₀ : ℝ) * Real.log 2) := by
      rw [← pow_mul]
      have hpos_half : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num
      rw [← Real.exp_log hpos_half, ← Real.exp_nat_mul]
      congr 1
      have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      rw [hlog_half]
      push_cast
      ring
    rw [hhalf_eq]
    apply Real.exp_le_exp.mpr
    have hmul_log2 := mul_le_mul_of_nonneg_right hprod_ge hlog2.le
    linarith
  exact ⟨μ, hSym, hInd, h0, hd50, hbias_cor53, hbias_pow200,
    hbias_pow200.trans (mul_le_mul_of_nonneg_left hlog_bound (pow_nonneg (by norm_num) 200))⟩

/-- **`BN13` Theorem 1.4 (`§7.1`, General Small-Bias Non-Hitting Distribution):**
For any `c ≥ 29`, `200 · 2^c ≤ m`, `m^{100} ≤ 2^{143 c}` (matching `p ≥ 2^{-m^{0.3006}}` with
uniform acceptance `p = (1 - 2^{-c})^m`), and arbitrary `c`-regular `m`-partition `π`,
there exists a non-hitting distribution `μ` on `{0, 1}^{m c}` whose bias decays as
`2^{-Ω(log(m') · (m' / 2^c))}` where `m' = (m / 2^{c+1}) · 2^{c+1}` (`m - (2^{c+1} - 1) ≤ m' ≤ m`),
with repaired `[BN13-E1]` uniform probability comparison `p' · (1 - 2^{-c})^{2^{c+1} - 1} ≤ p ≤ p'`
and explicit exponential acceptance envelope `4^{-(m / 2^c + 1)} ≤ p ≤ exp(-m / 2^c)`. -/
theorem bn13_thm1_4 {m c : Nat} (hc : 29 ≤ c) (hm_lo : 200 * 2 ^ c ≤ m)
    (hm_beta : m ^ 100 ≤ 2 ^ (143 * c)) (π : RegPartition m c) :
    let m' := (m / 2 ^ (c + 1)) * 2 ^ (c + 1)
    let d₀ := (m' / 2 ^ c) / 4
    let p : ℚ := probEvent (unifDist (Fin (m * c) → Bool)) π.toROCNF.eval
    let p' : ℚ := probEvent (unifDist (Fin (m' * c) → Bool)) (canonPartition m' c).toROCNF.eval
    ∃ μ : QDist (Fin (m * c) → Bool),
      probEvent μ π.toROCNF.eval = 0 ∧
      50 ≤ d₀ ∧
      m - (2 ^ (c + 1) - 1) ≤ m' ∧ m' ≤ m ∧ m ≤ 2 * m' ∧
      p' * (1 - (1 : ℚ) / (2 : ℚ) ^ c) ^ (2 ^ (c + 1) - 1) ≤ p ∧ p ≤ p' ∧
      ((1 / 4 : ℝ) ^ (m / 2 ^ c + 1) ≤ (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (-((m / 2 ^ c : Nat) : ℝ))) ∧
      (bias μ : ℝ) ^ 200 ≤ (2 : ℝ) ^ 200 * ((1 / 2 : ℝ) ^ (14 * c - 401)) ^ d₀ ∧
      (bias μ : ℝ) ^ 200 ≤
        (2 : ℝ) ^ 200 * Real.exp (-(100 * Real.log 2 / 4147) *
          (Real.log (m' : ℝ) / Real.log 2) * ((m' : ℝ) / (2 : ℝ) ^ c)) := by
  intro m' d₀ p p'
  obtain ⟨hm'_le, hdiff, hm'_ge_sub, hm'_lo, hdiv, hm_2m'⟩ :=
    clause_rounding_specs (by omega : 1 ≤ c) hm_lo
  have hm'_beta : m' ^ 100 ≤ 2 ^ (143 * c) :=
    (Nat.pow_le_pow_left hm'_le 100).trans hm_beta
  obtain ⟨μ₀, _, _, h0₀, hd50, _, hpow200, hlog0⟩ :=
    bn13_cor7_1 hc hm'_lo hm'_beta hdiv (canonPartition m' c)
  refine ⟨extendPrefixDist π hm'_le μ₀, extendPrefixDist_nonHitting π hm'_le h0₀,
    hd50, hm'_ge_sub, hm'_le, hm_2m', ?_, ?_, ?_⟩
  · have hp : p = (1 - (1 : ℚ) / (2 : ℚ) ^ c) ^ m := π.toROCNF_expect_unif
    have hp' : p' = (1 - (1 : ℚ) / (2 : ℚ) ^ c) ^ m' := (canonPartition m' c).toROCNF_expect_unif
    rw [hp, hp']
    exact (bn13_e1_clause_removal_bounds (by omega : 1 ≤ c) hm'_le hdiff).1
  · have hp : p = (1 - (1 : ℚ) / (2 : ℚ) ^ c) ^ m := π.toROCNF_expect_unif
    have hp' : p' = (1 - (1 : ℚ) / (2 : ℚ) ^ c) ^ m' := (canonPartition m' c).toROCNF_expect_unif
    rw [hp, hp']
    exact (bn13_e1_clause_removal_bounds (by omega : 1 ≤ c) hm'_le hdiff).2
  · have hp_r : (p : ℝ) = (1 - (1 : ℝ) / (2 : ℝ) ^ c) ^ m := by
      have hp : p = (1 - (1 : ℚ) / (2 : ℚ) ^ c) ^ m := π.toROCNF_expect_unif
      have hR := congrArg (Rat.cast : ℚ → ℝ) hp
      push_cast at hR
      exact hR
    obtain ⟨h4_low, hexp_upp⟩ := one_sub_inv_two_pow_bounds (by omega : 1 ≤ c)
    have h2c_pos : 0 < 2 ^ c := Nat.pow_pos (by decide)
    have hnn_q : 0 ≤ 1 - (1 : ℝ) / (2 : ℝ) ^ c := by
      have h21 : (2 : ℝ) ≤ (2 : ℝ) ^ c := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ c)
      rw [sub_nonneg, div_le_one (by positivity)]; linarith
    have hq_le1 : 1 - (1 : ℝ) / (2 : ℝ) ^ c ≤ 1 := by
      rw [sub_le_self_iff]; positivity
    have hp_env : (1 / 4 : ℝ) ^ (m / 2 ^ c + 1) ≤ (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (-((m / 2 ^ c : Nat) : ℝ)) := by
      rw [hp_r]
      constructor
      · have hm_ub : m ≤ 2 ^ c * (m / 2 ^ c + 1) := (Nat.lt_mul_div_succ m h2c_pos).le
        calc (1 / 4 : ℝ) ^ (m / 2 ^ c + 1)
            ≤ ((1 - (1 : ℝ) / (2 : ℝ) ^ c) ^ (2 ^ c)) ^ (m / 2 ^ c + 1) :=
              pow_le_pow_left₀ (by norm_num) h4_low _
          _ = (1 - (1 : ℝ) / (2 : ℝ) ^ c) ^ (2 ^ c * (m / 2 ^ c + 1)) := (pow_mul _ _ _).symm
          _ ≤ (1 - (1 : ℝ) / (2 : ℝ) ^ c) ^ m := pow_le_pow_of_le_one hnn_q hq_le1 hm_ub
      · have hm_lb : 2 ^ c * (m / 2 ^ c) ≤ m := by
          rw [Nat.mul_comm]
          exact Nat.div_mul_le_self m (2 ^ c)
        calc (1 - (1 : ℝ) / (2 : ℝ) ^ c) ^ m
            ≤ (1 - (1 : ℝ) / (2 : ℝ) ^ c) ^ (2 ^ c * (m / 2 ^ c)) :=
              pow_le_pow_of_le_one hnn_q hq_le1 hm_lb
          _ = ((1 - (1 : ℝ) / (2 : ℝ) ^ c) ^ (2 ^ c)) ^ (m / 2 ^ c) := pow_mul _ _ _
          _ ≤ (Real.exp (-1)) ^ (m / 2 ^ c) := pow_le_pow_left₀ (by positivity) hexp_upp _
          _ = Real.exp (-((m / 2 ^ c : Nat) : ℝ)) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
    have hbias_le : (bias (extendPrefixDist π hm'_le μ₀) : ℝ) ≤ (bias μ₀ : ℝ) := by
      exact_mod_cast extendPrefixDist_bias_le π hm'_le μ₀
    have hbias_pow : (bias (extendPrefixDist π hm'_le μ₀) : ℝ) ^ 200 ≤ (bias μ₀ : ℝ) ^ 200 :=
      pow_le_pow_left₀ (by exact_mod_cast bias_nonneg _) hbias_le 200
    exact ⟨hp_env, hbias_pow.trans hpow200, hbias_pow.trans hlog0⟩

/-- **`BN13` Corollary 1.5 (`p = n^{-Θ(1)}` Explicit Family):**
For every `t ≥ 100`, setting `c = 2 * t` and `m = t * 2 ^ (c + 1)` gives a read-once
`c`-CNF `F_π` on `n = m * c` variables satisfying `2^c ≤ n ≤ 2^{2c}`, acceptance probability
`(1 / 4)^c ≤ p ≤ exp(-c)` (hence `p = n^{-Θ(1)}`), and a non-hitting distribution `μ` with
`bias(μ)^{200} ≤ 2^{200} · (1 / 2)^{(14 c - 401) · (t / 2)}` (i.e. `2^{-Ω(log^2 n)}`). -/
theorem bn13_cor1_5 {t : Nat} (ht : 100 ≤ t) :
    let c := 2 * t
    let m := t * 2 ^ (c + 1)
    let π := canonPartition m c
    let p : ℚ := probEvent (unifDist (Fin (m * c) → Bool)) π.toROCNF.eval
    2 ^ c ≤ m * c ∧ m * c ≤ 2 ^ (2 * c) ∧
      (1 / 4 : ℝ) ^ c ≤ (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (-(c : ℝ)) ∧
      ∃ μ : QDist (Fin (m * c) → Bool),
        probEvent μ π.toROCNF.eval = 0 ∧
        (bias μ : ℝ) ^ 200 ≤ (2 : ℝ) ^ 200 * ((1 / 2 : ℝ) ^ (14 * c - 401)) ^ (t / 2) := by
  intro c m π p
  have hc29 : 29 ≤ c := by dsimp [c]; omega
  have hm_lo : 200 * 2 ^ c ≤ m := by
    dsimp [m]
    calc 200 * 2 ^ c = 100 * (2 * 2 ^ c) := by ring
      _ = 100 * 2 ^ (c + 1) := by rw [pow_succ']
      _ ≤ t * 2 ^ (c + 1) := Nat.mul_le_mul_right _ ht
  have ht_pow : (2 * t) ^ 100 ≤ 2 ^ (86 * t) := by
    have hpow_step : ∀ k : Nat, 8 ≤ k → (2 * k) ^ 2 ≤ 2 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => decide
      | succ k hk ih =>
          have h4k : (2 * (k + 1)) ^ 2 ≤ 2 * (2 * k) ^ 2 := by
            have hk3 : 2 * k + 1 ≤ k ^ 2 := by nlinarith
            calc (2 * (k + 1)) ^ 2 = 4 * (k ^ 2 + (2 * k + 1)) := by ring
              _ ≤ 4 * (k ^ 2 + k ^ 2) := by omega
              _ = 2 * (2 * k) ^ 2 := by ring
          calc (2 * (k + 1)) ^ 2 ≤ 2 * (2 * k) ^ 2 := h4k
            _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
            _ = 2 ^ (k + 1) := (pow_succ' 2 k).symm
    have h50 : (2 * t) ^ 100 ≤ 2 ^ (50 * t) := by
      calc (2 * t) ^ 100 = ((2 * t) ^ 2) ^ 50 := by rw [← pow_mul]
        _ ≤ (2 ^ t) ^ 50 := Nat.pow_le_pow_left (hpow_step t (by omega)) 50
        _ = 2 ^ (50 * t) := by rw [← pow_mul, mul_comm t 50]
    exact h50.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have hm_beta : m ^ 100 ≤ 2 ^ (143 * c) := by
    have hm_eq : m = c * 2 ^ c := by
      dsimp [m, c]; rw [pow_succ']; ring
    rw [hm_eq, mul_pow, ← pow_mul, mul_comm c 100]
    have hc_eq : 143 * c = 43 * c + 100 * c := by ring
    have h43 : 43 * c = 86 * t := by dsimp [c]; ring
    rw [hc_eq, pow_add, h43]
    exact Nat.mul_le_mul_right (2 ^ (100 * c)) ht_pow
  have hm_ge : 2 ^ c ≤ m * c := by
    have hpos : 1 ≤ t * 2 * c := by dsimp [c]; nlinarith
    calc 2 ^ c ≤ (t * 2 * c) * 2 ^ c := Nat.le_mul_of_pos_left _ hpos
      _ = m * c := by dsimp [m, c]; rw [pow_succ']; ring
  have hm_le : m * c ≤ 2 ^ (2 * c) := by
    have hc2_pow : (2 * t) ^ 2 ≤ 2 ^ (2 * t) := by
      have hsub : ∀ k : Nat, 4 ≤ k → k ^ 2 ≤ 2 ^ k := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => decide
        | succ k hk ih =>
            have hk4 : 2 * k + 1 ≤ k ^ 2 := by nlinarith
            calc (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
              _ ≤ k ^ 2 + k ^ 2 := Nat.add_le_add_left hk4 _
              _ = 2 * k ^ 2 := by ring
              _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
              _ = 2 ^ (k + 1) := (pow_succ' 2 k).symm
      exact hsub (2 * t) (by omega)
    calc m * c = (2 * t) ^ 2 * 2 ^ c := by dsimp [m, c]; rw [pow_succ']; ring
      _ ≤ 2 ^ c * 2 ^ c := Nat.mul_le_mul_right _ hc2_pow
      _ = 2 ^ (2 * c) := by rw [← pow_add, two_mul]
  have hp_r : (p : ℝ) = ((1 - (1 : ℝ) / (2 : ℝ) ^ c) ^ (2 ^ c)) ^ c := by
    have hp : p = (1 - (1 : ℚ) / (2 : ℚ) ^ c) ^ m := π.toROCNF_expect_unif
    have hm_eq : m = 2 ^ c * c := by dsimp [m, c]; rw [pow_succ']; ring
    rw [hm_eq, pow_mul] at hp
    have hR := congrArg (Rat.cast : ℚ → ℝ) hp
    push_cast at hR
    exact hR
  obtain ⟨h4_low, hexp_upp⟩ := one_sub_inv_two_pow_bounds (by omega : 1 ≤ c)
  have hdiv : 2 ^ (c + 1) ∣ m := dvd_mul_left (2 ^ (c + 1)) t
  obtain ⟨μ, _, _, h0, _, _, hpow200, _⟩ := bn13_cor7_1 hc29 hm_lo hm_beta hdiv π
  have hd0_eq : (m / 2 ^ c) / 4 = t / 2 := by
    have h1 : m = (2 * t) * 2 ^ c := by dsimp [m]; rw [pow_succ']; ring
    rw [h1, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
    omega
  rw [hd0_eq] at hpow200
  refine ⟨hm_ge, hm_le, ?_, ?_, μ, h0, hpow200⟩
  · rw [hp_r]; exact pow_le_pow_left₀ (by norm_num) h4_low c
  · rw [hp_r]
    calc ((1 - (1 : ℝ) / (2 : ℝ) ^ c) ^ (2 ^ c)) ^ c
        ≤ (Real.exp (-1)) ^ c := pow_le_pow_left₀ (by positivity) hexp_upp c
      _ = Real.exp (-(c : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring

-- Shared helper for Corollaries 1.6 & 1.8: non-hitting `μ` yields `𝔼_μ f ≤ 0` when `f ≤ 0` on falsifiers.
private theorem expect_le_zero_of_nonHitting {m c : Nat} (π : RegPartition m c)
    (f : (Fin (m * c) → Bool) → ℚ)
    (hneg : ∀ x : Fin (m * c) → Bool, π.toROCNF.eval x = false → f x ≤ 0)
    {μ : QDist (Fin (m * c) → Bool)} (h0 : probEvent μ π.toROCNF.eval = 0) :
    expect μ f ≤ 0 := by
  unfold expect
  refine Finset.sum_nonpos fun x _ => ?_
  by_cases hx : π.toROCNF.eval x = true
  · rw [probEvent_zero_apply h0 hx, zero_mul]
  · exact mul_nonpos_of_nonneg_of_nonpos (μ.nonneg x) (hneg x (Bool.eq_false_iff.mpr hx))

-- Shared Fourier expectation split over `Finset.univ.erase ∅`.
private theorem expect_eq_unif_add_fourier {n : Nat} (μ : QDist (Fin n → Bool))
    (f : (Fin n → Bool) → ℚ) :
    expect μ f = expect (unifDist (Fin n → Bool)) f +
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, fourierCoeff f S * expect μ (chi S) := by
  have hfun : f = fun x => expect (unifDist (Fin n → Bool)) f +
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, fourierCoeff f S * chi S x := by
    funext x
    rw [fourier_inversion f x]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
    simp [fourierCoeff_empty, chi]
  conv_lhs => rw [hfun]
  unfold expect
  simp_rw [mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_mul, μ.sum_one, one_mul]
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    refine Finset.sum_congr rfl fun x _ => by ring

/-- **`BN13` Corollary 1.6 (`§7.3`, Fourier `L₁`-Norm Lower Bound):**
Let `f_low : (Fin (m * c) → Bool) → ℚ` satisfy `0 < expect (unifDist _) f_low` and
`f_low x ≤ 0` on all `x` falsifying `π.toROCNF`. For ANY distribution `μ` with `probEvent μ π.toROCNF.eval = 0`
and `0 < δ` such that `bias μ ≤ δ`, we have
`expect (unifDist _) f_low / δ ≤ fourierL1NonEmpty f_low` and
`expect (unifDist _) f_low * (1 / δ + 1) ≤ fourierL1 f_low`.
Combined with `bn13_thm1_4`, any Fourier separator must have exponentially large `L₁`-norm. -/
theorem bn13_cor1_6 {m c : Nat} (π : RegPartition m c) (f_low : (Fin (m * c) → Bool) → ℚ)
    (hU : 0 < expect (unifDist (Fin (m * c) → Bool)) f_low)
    (hneg : ∀ x : Fin (m * c) → Bool, π.toROCNF.eval x = false → f_low x ≤ 0)
    {μ : QDist (Fin (m * c) → Bool)} (h0 : probEvent μ π.toROCNF.eval = 0)
    {δ : ℚ} (hδ_pos : 0 < δ) (hbias : bias μ ≤ δ) :
    expect (unifDist (Fin (m * c) → Bool)) f_low / δ ≤ fourierL1NonEmpty f_low ∧
      expect (unifDist (Fin (m * c) → Bool)) f_low * (1 / δ + 1) ≤ fourierL1 f_low := by
  have hμ_le0 : expect μ f_low ≤ 0 := expect_le_zero_of_nonHitting π f_low hneg h0
  have hexp_fourier := expect_eq_unif_add_fourier μ f_low
  have hS_bound : -(δ * fourierL1NonEmpty f_low) ≤
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin (m * c)))).erase ∅,
        fourierCoeff f_low S * expect μ (chi S) := by
    have hsum_abs :
        |∑ S ∈ (Finset.univ : Finset (Finset (Fin (m * c)))).erase ∅,
          fourierCoeff f_low S * expect μ (chi S)| ≤ δ * fourierL1NonEmpty f_low := by
      calc |∑ S ∈ (Finset.univ : Finset (Finset (Fin (m * c)))).erase ∅,
              fourierCoeff f_low S * expect μ (chi S)|
          ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin (m * c)))).erase ∅,
              |fourierCoeff f_low S * expect μ (chi S)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin (m * c)))).erase ∅,
              δ * |fourierCoeff f_low S| := by
            refine Finset.sum_le_sum fun S hS => ?_
            have hSne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
            have hchi_le : |expect μ (chi S)| ≤ δ :=
              (bias_le_iff_isEpsBiased μ (by linarith)).mp hbias S hSne
            rw [abs_mul, mul_comm |fourierCoeff f_low S|]
            exact mul_le_mul_of_nonneg_right hchi_le (abs_nonneg _)
        _ = δ * fourierL1NonEmpty f_low := by
            unfold fourierL1NonEmpty
            rw [← Finset.mul_sum]
    exact neg_le_of_abs_le hsum_abs
  have h1 : expect (unifDist (Fin (m * c) → Bool)) f_low ≤ δ * fourierL1NonEmpty f_low := by
    linarith
  have hL1ne : expect (unifDist (Fin (m * c) → Bool)) f_low / δ ≤ fourierL1NonEmpty f_low := by
    rw [div_le_iff₀ hδ_pos]
    linarith
  have hL1 : expect (unifDist (Fin (m * c) → Bool)) f_low * (1 / δ + 1) ≤ fourierL1 f_low := by
    have hsplit : fourierL1 f_low = |fourierCoeff f_low ∅| + fourierL1NonEmpty f_low := by
      unfold fourierL1 fourierL1NonEmpty
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin (m * c))))]
    have h0_eq : |fourierCoeff f_low ∅| = expect (unifDist (Fin (m * c) → Bool)) f_low := by
      rw [fourierCoeff_empty, abs_of_pos hU]
    rw [hsplit, h0_eq]
    calc expect (unifDist (Fin (m * c) → Bool)) f_low * (1 / δ + 1)
        = expect (unifDist (Fin (m * c) → Bool)) f_low +
            expect (unifDist (Fin (m * c) → Bool)) f_low / δ := by ring
      _ ≤ expect (unifDist (Fin (m * c) → Bool)) f_low + fourierL1NonEmpty f_low := by
          linarith [hL1ne]
  exact ⟨hL1ne, hL1⟩

end SmallBiasMainTheorems

/-! ## Section 4: `(d₀, π)`-Wise Independence & Polynomial Monomial Lower Bounds (`Thm 1.7`, `Cor 1.8`) -/

section LimitedIndepAndPolynomialDual

/-- **`BN13` Theorem 1.7 (`§7.2`, Non-Hitting `(d₀, π)`-Wise Independent Distribution):**
Assume `8 ≤ c`, `200 · 2^c ≤ m ≤ 2^{2c}` (without requiring `2^{c+1} ∣ m`). Let
`m' := (m / 2^{c+1}) · 2^{c+1}` and `d₀ := (m' / 2^c) / 4`. Then for any `c`-regular `m`-partition
`π`, there exists `μ` on `{0, 1}^{m c}` that is `(d₀, π)`-wise independent with
`probEvent μ π.toROCNF.eval = 0`, `50 ≤ d₀`, `m - (2^{c+1} - 1) ≤ m' ≤ m ≤ 2 m'`, and `[BN13-E1]`
uniform probability bounds `p' · (1 - 2^{-c})^{2^{c+1} - 1} ≤ p ≤ p'`.
*(Documentation note: `§7.2` of TR13-034 cites `Corollary 5.3` where `Lemma 6.3` is required.)* -/
theorem bn13_thm1_7 {m c : Nat} (hc : 8 ≤ c) (hm_lo : 200 * 2 ^ c ≤ m)
    (hm_hi : m ≤ 2 ^ (2 * c)) (π : RegPartition m c) :
    let m' := (m / 2 ^ (c + 1)) * 2 ^ (c + 1)
    let d₀ := (m' / 2 ^ c) / 4
    let p : ℚ := probEvent (unifDist (Fin (m * c) → Bool)) π.toROCNF.eval
    let p' : ℚ := probEvent (unifDist (Fin (m' * c) → Bool)) (canonPartition m' c).toROCNF.eval
    ∃ μ : QDist (Fin (m * c) → Bool),
      IsDPiWiseIndep π μ d₀ ∧
      probEvent μ π.toROCNF.eval = 0 ∧
      50 ≤ d₀ ∧
      (m / 2 ^ c) / 4 - 1 ≤ d₀ ∧ d₀ ≤ (m / 2 ^ c) / 4 ∧
      m - (2 ^ (c + 1) - 1) ≤ m' ∧ m' ≤ m ∧ m ≤ 2 * m' ∧
      p' * (1 - (1 : ℚ) / (2 : ℚ) ^ c) ^ (2 ^ (c + 1) - 1) ≤ p ∧ p ≤ p' := by
  intro m' d₀ p p'
  obtain ⟨hm'_le, hdiff, hm'_ge_sub, hm'_lo, hdiv, hm_2m'⟩ :=
    clause_rounding_specs (by omega : 1 ≤ c) hm_lo
  have hm'_hi : m' ≤ 2 ^ (2 * c) := hm'_le.trans hm_hi
  have hm_lt : m < m' + 2 ^ (c + 1) := by
    have h := Nat.lt_mul_div_succ m (Nat.pow_pos (by decide : 0 < 2) (n := c + 1))
    dsimp [m']
    linarith [Nat.mul_comm (2 ^ (c + 1)) (m / 2 ^ (c + 1))]
  have hd0_close : (m / 2 ^ c) / 4 - 1 ≤ d₀ ∧ d₀ ≤ (m / 2 ^ c) / 4 := by
    have h1 : m' / 2 ^ c ≤ m / 2 ^ c := Nat.div_le_div_right hm'_le
    have hdivc : 2 ^ c ∣ m' := by
      rcases hdiv with ⟨k, hk⟩
      refine ⟨2 * k, ?_⟩
      dsimp [m']
      rw [hk, pow_succ']
      ring
    have hm'_eq : m' = (m' / 2 ^ c) * 2 ^ c := (Nat.div_mul_cancel hdivc).symm
    have hpos : 0 < 2 ^ c := Nat.pow_pos (by decide)
    have hm_le2 : m < (m' / 2 ^ c + 2) * 2 ^ c := by
      have h2c : 2 ^ (c + 1) = 2 * 2 ^ c := pow_succ' 2 c
      calc m < m' + 2 ^ (c + 1) := hm_lt
        _ = (m' / 2 ^ c) * 2 ^ c + 2 * 2 ^ c := by rw [← hm'_eq, h2c]
        _ = (m' / 2 ^ c + 2) * 2 ^ c := by ring
    have hdiv_lt : m / 2 ^ c < m' / 2 ^ c + 2 := (Nat.div_lt_iff_lt_mul hpos).mpr hm_le2
    have hle1 : m / 2 ^ c ≤ m' / 2 ^ c + 1 := by omega
    have h4 : m / 2 ^ c ≤ m' / 2 ^ c + 4 := by omega
    have hd_le : (m / 2 ^ c) / 4 ≤ (m' / 2 ^ c + 4) / 4 := Nat.div_le_div_right h4
    have h44 : (m' / 2 ^ c + 4) / 4 = d₀ + 1 := by dsimp [d₀]; omega
    have hd_le1 : (m / 2 ^ c) / 4 ≤ d₀ + 1 := hd_le.trans_eq h44
    have hd_le2 : d₀ ≤ (m / 2 ^ c) / 4 := Nat.div_le_div_right h1
    exact ⟨Nat.sub_le_iff_le_add.mpr hd_le1, hd_le2⟩
  obtain ⟨hd50, ⟨μ₀, _, hInd₀, h0₀⟩⟩ :=
    bn13_lemma6_3 hc hm'_lo hm'_hi hdiv (canonPartition m' c)
  refine ⟨extendPrefixDist π hm'_le μ₀,
    extendPrefixDist_isDPiWiseIndep π hm'_le hInd₀,
    extendPrefixDist_nonHitting π hm'_le h0₀,
    hd50, hd0_close.1, hd0_close.2, hm'_ge_sub, hm'_le, hm_2m', ?_, ?_⟩
  · have hp : p = (1 - (1 : ℚ) / (2 : ℚ) ^ c) ^ m := π.toROCNF_expect_unif
    have hp' : p' = (1 - (1 : ℚ) / (2 : ℚ) ^ c) ^ m' := (canonPartition m' c).toROCNF_expect_unif
    rw [hp, hp']
    exact (bn13_e1_clause_removal_bounds (by omega : 1 ≤ c) hm'_le hdiff).1
  · have hp : p = (1 - (1 : ℚ) / (2 : ℚ) ^ c) ^ m := π.toROCNF_expect_unif
    have hp' : p' = (1 - (1 : ℚ) / (2 : ℚ) ^ c) ^ m' := (canonPartition m' c).toROCNF_expect_unif
    rw [hp, hp']
    exact (bn13_e1_clause_removal_bounds (by omega : 1 ≤ c) hm'_le hdiff).2

/-- A single monomial `c · ∏ i, x_i^{e_i}` in `ℝ[x₁, ..., xₙ]` with explicit variable-support set. -/
structure BoolMonomial (n : Nat) where
  -- Scalar coefficient in `ℝ`.
  coeff : ℝ
  -- Variable exponent vector (`e_i = 0` means `x_i` is absent from the monomial).
  degVec : Fin n → Nat

/-- Active variable set of a `BoolMonomial`. -/
def BoolMonomial.vars {n : Nat} (t : BoolMonomial n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => 0 < t.degVec i)

/-- Evaluate a `BoolMonomial` on `x : Fin n → Bool` (with `true ↦ 1`, `false ↦ 0`). -/
def BoolMonomial.eval {n : Nat} (t : BoolMonomial n) (x : Fin n → Bool) : ℝ :=
  t.coeff * ∏ i ∈ t.vars, (if x i then (1 : ℝ) else 0) ^ t.degVec i

/-- Multivariate real polynomial `p(x₁, ..., xₙ) ∈ ℝ[x₁, ..., xₙ]` represented as a finite sum
of monomials (`List (BoolMonomial n)`). -/
structure BoolPoly (n : Nat) where
  -- Finite list of monomial terms summed to form `p`.
  terms : List (BoolMonomial n)

/-- Evaluate `p : BoolPoly n` on `x : Fin n → Bool`. -/
def BoolPoly.eval {n : Nat} (p : BoolPoly n) (x : Fin n → Bool) : ℝ :=
  (p.terms.map (fun t => t.eval x)).sum

-- Uniform marginal helper for `(Fin n → Bool)` onto `S`.
private theorem mapDist_proj_unif_local {n : Nat} (S : Finset (Fin n)) :
    mapDist (fun x : Fin n → Bool => fun i : S => x i.1) (unifDist (Fin n → Bool)) =
      unifDist (S → Bool) := by
  let proj : (Fin n → Bool) → (S → Bool) := fun x i => x i.1
  let e : (Fin n → Bool) ≃ (S → Bool) × ({j : Fin n // j ∉ S} → Bool) :=
    { toFun := fun x => (fun i => x i.1, fun j => x j.1)
      invFun := fun p i => if h : i ∈ S then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
      left_inv := fun x => funext fun i => by by_cases h : i ∈ S <;> simp [h]
      right_inv := fun p => Prod.ext (funext fun i => by simp [i.2]) (funext fun j => by simp [j.2]) }
  refine mapDist_unif_of_regular proj (Fintype.card ({j : Fin n // j ∉ S} → Bool)) fun u => ?_
  refine Finset.card_bij (fun x _ => (e x).2) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro x₁ hx₁ x₂ hx₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    apply e.injective; ext1
    · change proj x₁ = proj x₂; rw [hx₁, hx₂]
    · exact h
  · intro v _
    refine ⟨e.symm (u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · funext i; dsimp [proj, e]; simp [i.2]
    · funext j; dsimp [e]; simp [j.2]

-- Expectation under `D` of a `BoolMonomial` supported on `S` depends only on the marginal on `S`.
private theorem expect_monomial_eq_unif_of_marginal {n : Nat} {D : QDist (Fin n → Bool)}
    {t : BoolMonomial n} (hmarg : mapDist (fun x (i : t.vars) => x i.1) D = unifDist (t.vars → Bool)) :
    (∑ x : Fin n → Bool, (D.p x : ℝ) * t.eval x) =
      ∑ x : Fin n → Bool, ((unifDist (Fin n → Bool)).p x : ℝ) * t.eval x := by
  let g : (t.vars → Bool) → ℚ := fun u =>
    Finset.univ.prod (fun i : t.vars => if u i then (1 : ℚ) else 0)
  have hval : ∀ ν : QDist (Fin n → Bool),
      (∑ x : Fin n → Bool, (ν.p x : ℝ) * t.eval x) =
        t.coeff * ((expect (mapDist (fun x (i : t.vars) => x i.1) ν) g : ℚ) : ℝ) := by
    intro ν
    have hprod_eq : ∀ x : Fin n → Bool,
        t.eval x = t.coeff * ((g (fun i : t.vars => x i.1) : ℚ) : ℝ) := by
      intro x
      unfold BoolMonomial.eval
      dsimp only [g]
      congr 1
      have hpow_eq :
          (∏ i ∈ t.vars, (if x i then (1 : ℝ) else 0) ^ t.degVec i) =
            ∏ i ∈ t.vars, (if x i then (1 : ℝ) else 0) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hpos : 0 < t.degVec i := (Finset.mem_filter.mp hi).2
        by_cases hx : x i = true <;> simp [hx, hpos.ne']
      rw [hpow_eq, ← Finset.prod_coe_sort t.vars (fun i => if x i then (1 : ℝ) else (0 : ℝ)),
        Rat.cast_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hx : x i.1 = true <;> simp [hx]
    simp_rw [hprod_eq]
    calc ∑ x : Fin n → Bool, (ν.p x : ℝ) * (t.coeff * ((g (fun i : t.vars => x i.1) : ℚ) : ℝ))
        = t.coeff * ∑ x : Fin n → Bool, (ν.p x : ℝ) * ((g (fun i : t.vars => x i.1) : ℚ) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
      _ = t.coeff * ((expect (mapDist (fun x (i : t.vars) => x i.1) ν) g : ℚ) : ℝ) := by
          congr 1
          rw [expect_mapDist]
          unfold expect
          push_cast
          rfl
  rw [hval D, hval (unifDist (Fin n → Bool)), hmarg, mapDist_proj_unif_local]

/-- **`BN13` Corollary 1.8 (`§7.4`, Real Polynomial Monomial Clause-Span Lower Bound):**
Let `p_low : BoolPoly (m * c)` be any multivariate polynomial in `ℝ[x₁, ..., xₙ]` such that
`𝔼_U[p_low] > 0` and `p_low(x) ≤ 0` for all `x` falsifying `π.toROCNF`. For any `(d, π)`-wise
independent distribution `μ` with `probEvent μ π.toROCNF.eval = 0`, `p_low` must contain a nonzero
monomial whose active variables span strictly more than `d` clauses of `π`.
*(Documentation note: `§7.4` of TR13-034 refers to `Corollary 1.7` instead of `Theorem 1.7`;
instantiating this theorem with `bn13_thm1_7` yields `d = d₀ ≥ ⌊(m'/2^c)/4⌋ = Θ(log(1/p))`.)* -/
theorem bn13_cor1_8_poly {m c d : Nat} (π : RegPartition m c) (p_low : BoolPoly (m * c))
    (hU : 0 < ∑ x : Fin (m * c) → Bool, ((unifDist (Fin (m * c) → Bool)).p x : ℝ) * p_low.eval x)
    (hneg : ∀ x : Fin (m * c) → Bool, π.toROCNF.eval x = false → p_low.eval x ≤ 0)
    {μ : QDist (Fin (m * c) → Bool)} (hInd : IsDPiWiseIndep π μ d)
    (h0 : probEvent μ π.toROCNF.eval = 0) :
    ∃ t ∈ p_low.terms, t.coeff ≠ 0 ∧ d < clauseSpan π t.vars := by
  by_contra hnone
  push Not at hnone
  have hlin : ∀ ν : QDist (Fin (m * c) → Bool),
      (∑ x : Fin (m * c) → Bool, (ν.p x : ℝ) * p_low.eval x) =
        (p_low.terms.map (fun t => ∑ x : Fin (m * c) → Bool, (ν.p x : ℝ) * t.eval x)).sum := by
    intro ν
    unfold BoolPoly.eval
    induction p_low.terms with
    | nil => simp
    | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
        rw [ih]
  have heq_exp : (∑ x : Fin (m * c) → Bool, (μ.p x : ℝ) * p_low.eval x) =
      ∑ x : Fin (m * c) → Bool, ((unifDist (Fin (m * c) → Bool)).p x : ℝ) * p_low.eval x := by
    rw [hlin μ, hlin (unifDist (Fin (m * c) → Bool))]
    congr 1
    refine List.map_congr_left fun t ht => ?_
    by_cases hcoeff : t.coeff = 0
    · simp [BoolMonomial.eval, hcoeff]
    · exact expect_monomial_eq_unif_of_marginal (hInd t.vars (hnone t ht hcoeff))
  have hμ_le0 : (∑ x : Fin (m * c) → Bool, (μ.p x : ℝ) * p_low.eval x) ≤ 0 := by
    refine Finset.sum_nonpos fun x _ => ?_
    by_cases hx : π.toROCNF.eval x = true
    · rw [probEvent_zero_apply h0 hx, Rat.cast_zero, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos
        (by exact_mod_cast μ.nonneg x) (hneg x (Bool.eq_false_iff.mpr hx))
  linarith

/-- **`BN13` Corollary 1.8 (`ℚ`-Fourier Dual Form):**
Under the same hypotheses for `f : (Fin (m * c) → Bool) → ℚ`, any separator must possess a
nonzero Fourier coefficient on a character intersecting strictly more than `d` clauses of `π`. -/
theorem bn13_cor1_8_fourier {m c d : Nat} (π : RegPartition m c) (f : (Fin (m * c) → Bool) → ℚ)
    (hU : 0 < expect (unifDist (Fin (m * c) → Bool)) f)
    (hneg : ∀ x : Fin (m * c) → Bool, π.toROCNF.eval x = false → f x ≤ 0)
    {μ : QDist (Fin (m * c) → Bool)} (hInd : IsDPiWiseIndep π μ d)
    (h0 : probEvent μ π.toROCNF.eval = 0) :
    ∃ S : Finset (Fin (m * c)), fourierCoeff f S ≠ 0 ∧ d < clauseSpan π S := by
  by_contra hnone
  push Not at hnone
  have hμ_le0 : expect μ f ≤ 0 := expect_le_zero_of_nonHitting π f hneg h0
  have hexp_fourier := expect_eq_unif_add_fourier μ f
  have hsum0 :
      (∑ S ∈ (Finset.univ : Finset (Finset (Fin (m * c)))).erase ∅,
        fourierCoeff f S * expect μ (chi S)) = 0 := by
    refine Finset.sum_eq_zero fun S hS => ?_
    by_cases hf : fourierCoeff f S = 0
    · rw [hf, zero_mul]
    · have hspan : clauseSpan π S ≤ d := hnone S hf
      have hSne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
      obtain ⟨hz_ne, hsupp⟩ := vecSupp_symm_spec hSne
      have hInd_z := (isDPiWiseIndep_iff_biasAt_eq_zero π μ d).mp hInd
      have hpw : piWeight π ((vecSuppEquiv (m * c)).symm S) ≤ d := by
        rw [← clauseSpan_vecSupp, hsupp]
        exact hspan
      have hchi0 : expect μ (chi S) = 0 := by
        simpa [biasAt, hsupp] using hInd_z ((vecSuppEquiv (m * c)).symm S) hz_ne hpw
      rw [hchi0, mul_zero]
  rw [hsum0, add_zero] at hexp_fourier
  linarith

end LimitedIndepAndPolynomialDual

end PNP.BN13SmallBiasROCNFTheorem
