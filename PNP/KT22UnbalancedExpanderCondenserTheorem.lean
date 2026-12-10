/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.GUV09CondenserAndExtractorTheorem
import PNP.GUV09ParvareshVardyCodeCore
import PNP.GUV09UnbalancedExpanderCore
import PNP.KT22MultiplicityDecondensingCore
import PNP.KT22RittDifferentialAlgebraCore
import PNP.NisanZuckermanExtractorCore

/-!
# Explicit Multiplicity-Code Unbalanced Expanders, Lossless Condensers, & Extractors (`KT22` M3)

This module proves the headline unbalanced-expander, lossless-condenser, and randomness-extractor
theorems (`Theorem 3`, `Theorem 20`, and `Theorem 2`) of Itay Kalev and Amnon Ta-Shma,
*"Unbalanced Expanders from Multiplicity Codes"*, *APPROX/RANDOM 2022*, LIPIcs Vol. 245, Article 12,
pp. 12:1–12:14, `doi:10.4230/LIPIcs.APPROX/RANDOM.2022.12`, incorporating all verified boundary,
threshold, and parameter repairs (`[KT22-E1]`, `[KT22-E2]`, and `[KT22-E3]`):

1. **Tight Stirling Factorial Threshold `k ≥ 15` & `k = 14` Negative Control (`[KT22-E2]`,
   `Section 1`):**
   - Proves `kt22_e2_stirling_negctrl_fourteen` (`12 ^ 14 < 2 ^ 14 * 14!`, refuting `k = 14` via
     `decide`) and `kt22_stirling_threshold_ge_fifteen` (`2 ^ k * k! ≤ (k - 2) ^ k` for all
     `k ≥ 15`) by elementary `ℕ` three-term binomial induction with zero analytic Stirling bounds.
2. **Repaired `Theorem 3` (`[KT22-E1]` + `[KT22-E2]`, `Section 2`):**
   - Proves `kt22_theorem3_general_field_real` under the `[KT22-E1]` characteristic guard
     `(n(s+2)/2)(qK)^{1/(s+2)} ≤ ringChar F` (handling `S = ∅` and `A ≤ 0` / `D ≥ q` explicitly).
   - Proves `kt22_theorem3_zmod_real`, `kt22_theorem3_zmod_isVertexExpander`, and the pure-`ℚ`
     root-free theorem `kt22_theorem3_zmod_isVertexExpander_of_pow` over prime fields `ZMod p` for
     ALL `15 ≤ s + 2 ≤ n ≤ p` and ALL `K`, constructing an explicit `IsVertexExpander` without any
     irreducible polynomial `E` or extension-field lifting.
3. **Bertrand-Prime Repaired `Theorem 20` & Missing `0 < ε ≤ 1 / 2` Witness (`[KT22-E3]`,
   `Section 3`):**
   - Exhibits `kt22_e3_missing_eps_half_guard_witness` (`N = 2, Kmax = 2, ε = 99 / 100, α = 1`),
     proving that `(100 / 99) ^ 16 < 2` satisfies the unguarded `16 log₂(n / ε) ≤ α √k` threshold
     yet forces `h = 3` and `⌈k / log₂ h⌉ = 1 < 15` (`s = -1 ∉ ℕ`).
   - Proves `kt22_theorem20_repaired` (and squared-log corollary `kt22_theorem20_repaired_sq`)
     under `0 < ε ≤ 1 / 2` and `16 log₂(n / ε) ≤ α √(log₂ Kmax)` using Mathlib Bertrand's Postulate
     (`Nat.exists_prime_lt_and_le_two_mul`).
4. **Repaired `Theorem 2` Lossless Condensers & Multiplicity-Code Extractor (`[KT22-E3]`,
   `Section 4`):**
   - Proves `kt22_theorem2_prime_seed_lossless_condenser` over native prime seed `Fin q` and
     `kt22_theorem2_binary_seed_lossless_condenser` over binary bitstrings `{0, 1}^d` achieving
     `m ≤ d + 2 + (1 + α) k_max` via `GUV09UnbalancedExpanderCore.expander_to_lossless_condenser`.
   - Composes the binary multiplicity-code lossless condenser with Toeplitz LHL via
     `GUV09CondenserAndExtractorTheorem.condenser_comp_extractor` to obtain the full explicit
     multiplicity-code randomness extractor `kt22_multiplicity_code_extractor`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KT22UnbalancedExpanderCondenserTheorem

open scoped BigOperators
open PNP.GUV09ParvareshVardyCodeCore
open PNP.GUV09UnbalancedExpanderCore
open PNP.GUV09CondenserAndExtractorTheorem
open PNP.KT22RittDifferentialAlgebraCore
open PNP.KT22MultiplicityDecondensingCore
open PNP.NisanZuckermanExtractorCore hiding Dist

/-! ## Section 1: Tight Stirling Threshold `k ≥ 15` & `k = 14` Negative Control (`[KT22-E2]`) -/

section StirlingThreshold

/-- **`[KT22-E2]` Negative Control at `k = 14` (`kt22_e2_stirling_negctrl_fourteen`):**
`2 ^ 14 * 14! = 1,428,329,123,020,800 > 1,283,918,464,548,864 = (14 - 2) ^ 14`, confirming that
`k = 15` (`s + 2 ≥ 15`) is the exact tight threshold for `(k!)^{1/k} + 1 ≤ k / 2`. -/
theorem kt22_e2_stirling_negctrl_fourteen :
    (14 - 2) ^ 14 < 2 ^ 14 * Nat.factorial 14 ∧
    ¬(2 ^ 14 * Nat.factorial 14 ≤ (14 - 2) ^ 14) := by
  decide

/-- Exact base case `k = 15`: `2 ^ 15 * 15! ≤ 13 ^ 15`. -/
theorem kt22_stirling_base_fifteen :
    2 ^ 15 * Nat.factorial 15 ≤ (15 - 2) ^ 15 := by
  decide

/-- Three-term binomial lower bound in `ℕ` (multiplied by `2` to stay division-free):
`2 * m ^ (d + 2) + 2 * (d + 2) * m ^ (d + 1) + (d + 2) * (d + 1) * m ^ d ≤ 2 * (m + 1) ^ (d + 2)`. -/
theorem two_mul_add_one_pow_ge_three_terms (m d : Nat) :
    2 * m ^ (d + 2) + 2 * (d + 2) * m ^ (d + 1) + (d + 2) * (d + 1) * m ^ d ≤
      2 * (m + 1) ^ (d + 2) := by
  induction d with
  | zero =>
    simp only [zero_add, pow_zero, pow_one]
    linarith [ sq_nonneg (m : Int) ]
  | succ d ih =>
    have hmul :
        (m + 1) *
            (2 * m ^ (d + 2) + 2 * (d + 2) * m ^ (d + 1) + (d + 2) * (d + 1) * m ^ d) ≤
          (m + 1) * (2 * (m + 1) ^ (d + 2)) :=
      Nat.mul_le_mul_left (m + 1) ih
    have hlhs :
        2 * m ^ (d + 3) + 2 * (d + 3) * m ^ (d + 2) + (d + 3) * (d + 2) * m ^ (d + 1) ≤
          (m + 1) *
            (2 * m ^ (d + 2) + 2 * (d + 2) * m ^ (d + 1) + (d + 2) * (d + 1) * m ^ d) := by
      have hexpand :
          (m + 1) *
              (2 * m ^ (d + 2) + 2 * (d + 2) * m ^ (d + 1) + (d + 2) * (d + 1) * m ^ d) =
            (2 * m ^ (d + 3) + 2 * (d + 3) * m ^ (d + 2) + (d + 3) * (d + 2) * m ^ (d + 1)) +
              (d + 2) * (d + 1) * m ^ d := by
        simp only [pow_succ']
        ring
      rw [hexpand]
      exact Nat.le_add_right _ _
    have hrhs : (m + 1) * (2 * (m + 1) ^ (d + 2)) = 2 * (m + 1) ^ (d + 3) := by
      rw [show d + 3 = (d + 2) + 1 by omega, pow_succ']
      ring
    rw [← hrhs]
    exact le_trans hlhs hmul

/-- Ratio step `2 * (m + 3) * m ^ (m + 2) ≤ (m + 1) ^ (m + 3)` for every `m ≥ 1`. -/
theorem stirling_ratio_step {m : Nat} (_hm : 1 ≤ m) :
    2 * (m + 3) * m ^ (m + 2) ≤ (m + 1) ^ (m + 3) := by
  have h3 := two_mul_add_one_pow_ge_three_terms m (m + 1)
  have hpoly : 4 * m ^ 2 + 12 * m ≤ 5 * m ^ 2 + 11 * m + 6 := by
    have hmm : m ≤ m * m := Nat.le_mul_self m
    nlinarith
  have hmul :
      (4 * m ^ 2 + 12 * m) * m ^ (m + 1) ≤
        (5 * m ^ 2 + 11 * m + 6) * m ^ (m + 1) :=
    Nat.mul_le_mul_right _ hpoly
  have hlhs_eq :
      2 * (2 * (m + 3) * m ^ (m + 2)) = (4 * m ^ 2 + 12 * m) * m ^ (m + 1) := by
    rw [show m + 2 = (m + 1) + 1 by omega, pow_succ']
    ring
  have hmid_eq :
      2 * m ^ (m + 1 + 2) + 2 * (m + 1 + 2) * m ^ (m + 1 + 1) +
          (m + 1 + 2) * (m + 1 + 1) * m ^ (m + 1) =
        (5 * m ^ 2 + 11 * m + 6) * m ^ (m + 1) := by
    rw [show m + 1 + 2 = (m + 1) + 2 by omega, show m + 1 + 1 = (m + 1) + 1 by omega]
    simp only [pow_succ']
    ring
  have h2le : 2 * (2 * (m + 3) * m ^ (m + 2)) ≤ 2 * (m + 1) ^ (m + 3) := by
    calc
      2 * (2 * (m + 3) * m ^ (m + 2)) = (4 * m ^ 2 + 12 * m) * m ^ (m + 1) := hlhs_eq
      _ ≤ (5 * m ^ 2 + 11 * m + 6) * m ^ (m + 1) := hmul
      _ = 2 * m ^ (m + 1 + 2) + 2 * (m + 1 + 2) * m ^ (m + 1 + 1) +
            (m + 1 + 2) * (m + 1 + 1) * m ^ (m + 1) := hmid_eq.symm
      _ ≤ 2 * (m + 1) ^ (m + 1 + 2) := h3
      _ = 2 * (m + 1) ^ (m + 3) := by rw [show m + 1 + 2 = m + 3 by omega]
  exact (Nat.mul_le_mul_left_iff (by decide : 0 < 2)).mp h2le

/-- **`[KT22-E2]` Tight Stirling Threshold (`kt22_stirling_threshold_ge_fifteen`):**
For every `k ≥ 15`, `2 ^ k * k.factorial ≤ (k - 2) ^ k`. -/
theorem kt22_stirling_threshold_ge_fifteen {k : Nat} (hk : 15 ≤ k) :
    2 ^ k * k.factorial ≤ (k - 2) ^ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => exact kt22_stirling_base_fifteen
  | succ d ih =>
    let k₀ := 15 + d
    have hk₀ : 15 ≤ k₀ := by omega
    have hih : 2 ^ k₀ * k₀.factorial ≤ (k₀ - 2) ^ k₀ := ih hk₀
    have hstep := stirling_ratio_step (m := k₀ - 2) (by omega)
    have hm1 : k₀ - 2 + 3 = k₀ + 1 := by omega
    have hm2 : k₀ - 2 + 2 = k₀ := by omega
    have hm3 : k₀ - 2 + 1 = (k₀ + 1) - 2 := by omega
    rw [hm1, hm2, hm3] at hstep
    have hsucc : 15 + (d + 1) = k₀ + 1 := by omega
    rw [hsucc]
    calc
      2 ^ (k₀ + 1) * (k₀ + 1).factorial
          = 2 * (k₀ + 1) * (2 ^ k₀ * k₀.factorial) := by
            rw [pow_succ', Nat.factorial_succ]
            ring
      _ ≤ 2 * (k₀ + 1) * (k₀ - 2) ^ k₀ := Nat.mul_le_mul_left _ hih
      _ ≤ ((k₀ + 1) - 2) ^ (k₀ + 1) := hstep

/-- Weight-product upper bound `∏ j : Fin (s + 1), (n - j.1) ≤ n ^ (s + 1)`. -/
theorem prod_ktWeight_le_pow (n s : Nat) :
    ∏ j : Fin (s + 1), (n - j.1) ≤ n ^ (s + 1) := by
  calc
    ∏ j : Fin (s + 1), (n - j.1)
        ≤ ∏ _j : Fin (s + 1), n := Finset.prod_le_prod fun _ _ => Nat.sub_le _ _
    _ = n ^ (s + 1) := by simp

end StirlingThreshold

/-! ## Section 2: Repaired `KT22 Theorem 3` (`D < ringChar F` & Prime `ZMod p` without Irreducible `E`) -/

section RepairedTheorem3

/-- Minimal interpolation degree Lemma: for `15 ≤ s + 2 ≤ n`, `1 ≤ q`, `1 ≤ K`, and `1 ≤ wCard ≤ q * K`,
there exists `D : Nat` (`1 ≤ D`) such that:
1. `wCard * (s + 2).factorial * (∏ j : Fin (s + 1), (n - j.1)) ≤ D ^ (s + 2)`, and
2. `(2 * (D - 1)) ^ (s + 2) < (q * K) * (n * s) ^ (s + 2)`. -/
theorem exists_minimal_interp_degree {n s q K wCard : Nat}
    (hs15 : 15 ≤ s + 2) (hsn : s + 2 ≤ n) (_hq : 1 ≤ q) (_hK : 1 ≤ K)
    (hw1 : 1 ≤ wCard) (hw_le : wCard ≤ q * K) :
    ∃ D : Nat,
      1 ≤ D ∧
      wCard * (s + 2).factorial * (∏ j : Fin (s + 1), (n - j.1)) ≤ D ^ (s + 2) ∧
      (2 * (D - 1)) ^ (s + 2) < (q * K) * (n * s) ^ (s + 2) := by
  classical
  let k := s + 2
  let B := wCard * k.factorial * ∏ j : Fin (s + 1), (n - j.1)
  have hB_pos : 1 ≤ B := by
    have hf : 1 ≤ k.factorial := Nat.factorial_pos k
    have hp : 1 ≤ ∏ j : Fin (s + 1), (n - j.1) := by
      have hpos : 0 < ∏ j : Fin (s + 1), (n - j.1) :=
        Finset.prod_pos fun (j : Fin (s + 1)) _ => by have := j.isLt; omega
      omega
    exact Nat.mul_pos (Nat.mul_pos hw1 hf) hp
  have hex : ∃ d : Nat, B ≤ d ^ k := by
    refine ⟨B, ?_⟩
    calc
      B = B ^ 1 := (pow_one B).symm
      _ ≤ B ^ k := Nat.pow_le_pow_right hB_pos (by omega)
  let D := Nat.find hex
  have hBD : B ≤ D ^ k := Nat.find_spec hex
  have hD1 : 1 ≤ D := by
    by_contra h0
    have hDz : D = 0 := by omega
    rw [hDz, zero_pow (by omega : k ≠ 0)] at hBD
    omega
  have hlt_B : (D - 1) ^ k < B :=
    Nat.lt_of_not_le (Nat.find_min hex (by omega : D - 1 < D))
  have hstirl : 2 ^ k * k.factorial ≤ s ^ k := by
    have h := kt22_stirling_threshold_ge_fifteen hs15
    simpa [k] using h
  have hprod_le : ∏ j : Fin (s + 1), (n - j.1) ≤ n ^ k := by
    calc
      ∏ j : Fin (s + 1), (n - j.1) ≤ n ^ (s + 1) := prod_ktWeight_le_pow n s
      _ ≤ n ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_lt : (2 * (D - 1)) ^ k < (q * K) * (n * s) ^ k := by
    calc
      (2 * (D - 1)) ^ k = 2 ^ k * (D - 1) ^ k := Nat.mul_pow 2 (D - 1) k
      _ < 2 ^ k * B := Nat.mul_lt_mul_of_pos_left hlt_B (by positivity)
      _ = wCard * (2 ^ k * k.factorial) * (∏ j : Fin (s + 1), (n - j.1)) := by
            dsimp only [B]
            ring
      _ ≤ (q * K) * s ^ k * n ^ k :=
            Nat.mul_le_mul (Nat.mul_le_mul hw_le hstirl) hprod_le
      _ = (q * K) * (n * s) ^ k := by
            rw [Nat.mul_pow n s k]
            ring
  exact ⟨D, hD1, hBD, hpow_lt⟩

/-- Real-root degree bound from `(2 * (D - 1)) ^ (s + 2) < (q * K) * (n * s) ^ (s + 2)`:
`(D : ℝ) < ((n * (s + 2) : ℝ) / 2) * ((q * K : Nat) : ℝ) ^ (1 / (s + 2 : ℝ))`. -/
theorem interp_degree_lt_real_rpow {n s q K D : Nat}
    (hs15 : 15 ≤ s + 2) (hsn : s + 2 ≤ n) (hq : 1 ≤ q) (hK : 1 ≤ K) (hD1 : 1 ≤ D)
    (hpow : (2 * (D - 1)) ^ (s + 2) < (q * K) * (n * s) ^ (s + 2)) :
    (D : ℝ) <
      (((n * (s + 2) : Nat) : ℝ) / 2) *
        ((q * K : Nat) : ℝ) ^ ((1 : ℝ) / ((s + 2 : Nat) : ℝ)) := by
  let k := s + 2
  have hk_pos : 0 < k := by omega
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqK_pos : 1 ≤ q * K := Nat.mul_pos hq hK
  let r : ℝ := ((q * K : Nat) : ℝ) ^ ((1 : ℝ) / (k : ℝ))
  have hr_ge_one : (1 : ℝ) ≤ r := by
    dsimp only [r]
    exact Real.one_le_rpow (by exact_mod_cast hqK_pos) (by positivity)
  have hr_pow : r ^ k = ((q * K : Nat) : ℝ) := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    field_simp [hk_ne]
    simp
  have hr_pow' : r ^ k = (q : ℝ) * (K : ℝ) := by
    simpa using hr_pow
  have hcast_lt : (((2 * (D - 1)) ^ k : Nat) : ℝ) < (((q * K) * (n * s) ^ k : Nat) : ℝ) :=
    Nat.cast_lt.mpr hpow
  push_cast at hcast_lt
  rw [← hr_pow', ← mul_pow] at hcast_lt
  have hbase_lt : (2 : ℝ) * ((D - 1 : Nat) : ℝ) < r * ((n : ℝ) * (s : ℝ)) := by
    by_contra hge
    push Not at hge
    have hpow_ge : (r * ((n : ℝ) * (s : ℝ))) ^ k ≤ ((2 : ℝ) * ((D - 1 : Nat) : ℝ)) ^ k :=
      pow_le_pow_left₀ (by positivity) hge k
    linarith
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hnr_ge_one : (1 : ℝ) ≤ (n : ℝ) * r := one_le_mul_of_one_le_of_one_le hn_ge_one hr_ge_one
  have hD_sub : ((D - 1 : Nat) : ℝ) = (D : ℝ) - 1 := by
    rw [Nat.cast_sub hD1, Nat.cast_one]
  rw [hD_sub] at hbase_lt
  have hk_cast : ((n * (s + 2) : Nat) : ℝ) = (n : ℝ) * ((s : ℝ) + 2) := by
    push_cast; ring
  rw [hk_cast]
  change (D : ℝ) < ((n : ℝ) * ((s : ℝ) + 2) / 2) * r
  nlinarith

/-- Rational root-free degree bound from `(2 * (D - 1)) ^ (s + 2) < (q * K) * (n * s) ^ (s + 2)`:
for any `r : ℚ` with `0 < r` and `((q * K : Nat) : ℚ) ≤ r ^ (s + 2)`,
`(D : ℚ) < ((n * (s + 2) : ℚ) / 2) * r`. -/
theorem interp_degree_lt_rat_of_pow {n s q K D : Nat} {r : ℚ}
    (_hs15 : 15 ≤ s + 2) (hsn : s + 2 ≤ n) (hq : 1 ≤ q) (hK : 1 ≤ K) (hD1 : 1 ≤ D)
    (hr_pos : 0 < r) (hr_pow : ((q * K : Nat) : ℚ) ≤ r ^ (s + 2))
    (hpow : (2 * (D - 1)) ^ (s + 2) < (q * K) * (n * s) ^ (s + 2)) :
    (D : ℚ) < (((n * (s + 2) : Nat) : ℚ) / 2) * r := by
  let k := s + 2
  have hqK_pos : 1 ≤ q * K := Nat.mul_pos hq hK
  have hr_ge_one : (1 : ℚ) ≤ r := by
    by_contra hlt
    push Not at hlt
    have hpow_lt : r ^ k < 1 ^ k := pow_lt_pow_left₀ hlt (le_of_lt hr_pos) (by omega : k ≠ 0)
    have h1 : (1 : ℚ) ≤ ((q * K : Nat) : ℚ) := by exact_mod_cast hqK_pos
    have hone : (1 : ℚ) ^ k = 1 := one_pow k
    linarith
  have hcast_lt : (((2 * (D - 1)) ^ k : Nat) : ℚ) < (((q * K) * (n * s) ^ k : Nat) : ℚ) :=
    Nat.cast_lt.mpr hpow
  push_cast at hcast_lt
  have hr_pow' : (q : ℚ) * (K : ℚ) ≤ r ^ k := by
    simpa [k] using hr_pow
  have hr_mul : ((q : ℚ) * (K : ℚ)) * ((n : ℚ) * (s : ℚ)) ^ k ≤
      r ^ k * ((n : ℚ) * (s : ℚ)) ^ k :=
    mul_le_mul_of_nonneg_right hr_pow' (by positivity)
  have hlt2 : ((2 : ℚ) * ((D - 1 : Nat) : ℚ)) ^ k < (r * ((n : ℚ) * (s : ℚ))) ^ k := by
    rw [mul_pow r ((n : ℚ) * (s : ℚ)) k]
    exact lt_of_lt_of_le hcast_lt hr_mul
  have hbase_lt : (2 : ℚ) * ((D - 1 : Nat) : ℚ) < r * ((n : ℚ) * (s : ℚ)) := by
    by_contra hge
    push Not at hge
    have hpow_ge : (r * ((n : ℚ) * (s : ℚ))) ^ k ≤ ((2 : ℚ) * ((D - 1 : Nat) : ℚ)) ^ k :=
      pow_le_pow_left₀ (by positivity) hge k
    linarith
  have hn_ge_one : (1 : ℚ) ≤ (n : ℚ) := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hD_sub : ((D - 1 : Nat) : ℚ) = (D : ℚ) - 1 := by
    rw [Nat.cast_sub hD1, Nat.cast_one]
  rw [hD_sub] at hbase_lt
  have hk_cast : ((n * (s + 2) : Nat) : ℚ) = (n : ℚ) * ((s : ℚ) + 2) := by
    push_cast; ring
  rw [hk_cast]
  nlinarith

/-- **Repaired `KT22 Theorem 3` over Arbitrary Finite Fields (`[KT22-E1]` + `[KT22-E2]`):**
Over any finite field `F` (`q = Fintype.card F`) with `15 ≤ s + 2 ≤ n ≤ ringChar F`, for any `K : Nat`
satisfying the `[KT22-E1]` characteristic bound
`((n * (s + 2) : ℝ) / 2) * ((q * K : Nat) : ℝ) ^ (1 / (s + 2 : ℝ)) ≤ (ringChar F : ℝ)`,
every left subset `S : Finset (MsgPoly F n)` with `S.card ≤ K` has
`((q : ℝ) - ((n * (s + 2) : ℝ) / 2) * ((q * K : Nat) : ℝ) ^ (1 / (s + 2 : ℝ))) * (S.card : ℝ) ≤
  ((neighborSet (multNeighbor s) S).card : ℝ)`. -/
theorem kt22_theorem3_general_field_real {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n s : Nat} (hs15 : 15 ≤ s + 2) (hsn : s + 2 ≤ n) (hn_char : n ≤ ringChar F)
    (K : Nat)
    (hchar_D :
      (((n * (s + 2) : Nat) : ℝ) / 2) *
        ((Fintype.card F * K : Nat) : ℝ) ^ ((1 : ℝ) / ((s + 2 : Nat) : ℝ)) ≤
      (ringChar F : ℝ))
    (S : Finset (MsgPoly F n)) (hSK : S.card ≤ K) :
    ((Fintype.card F : ℝ) -
      (((n * (s + 2) : Nat) : ℝ) / 2) *
        ((Fintype.card F * K : Nat) : ℝ) ^ ((1 : ℝ) / ((s + 2 : Nat) : ℝ))) *
      (S.card : ℝ) ≤
    ((neighborSet (multNeighbor s) S).card : ℝ) := by
  let q := Fintype.card F
  have hq1 : 1 ≤ q := Fintype.card_pos
  let loss : ℝ :=
    (((n * (s + 2) : Nat) : ℝ) / 2) * ((q * K : Nat) : ℝ) ^ ((1 : ℝ) / ((s + 2 : Nat) : ℝ))
  let A : ℝ := (q : ℝ) - loss
  change A * (S.card : ℝ) ≤ ((neighborSet (multNeighbor s) S).card : ℝ)
  by_cases hS0 : S.card = 0
  · simp [hS0]
  · by_cases hA_le : A ≤ 0
    · have hnonpos : A * (S.card : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hA_le (Nat.cast_nonneg _)
      exact le_trans hnonpos (Nat.cast_nonneg _)
    · push Not at hA_le
      let k' := S.card
      have hk'1 : 1 ≤ k' := Nat.pos_of_ne_zero hS0
      have hK1 : 1 ≤ K := le_trans hk'1 hSK
      let W := neighborSet (multNeighbor s) S
      have hW_ne : W.Nonempty := by
        rcases Finset.card_pos.mp hk'1 with ⟨f₀, hf₀⟩
        exact ⟨multNeighbor s f₀ 0, mem_neighborSet_of_mem (multNeighbor s) hf₀ 0⟩
      have hW1 : 1 ≤ W.card := Finset.card_pos.mpr hW_ne
      by_contra hlt
      push Not at hlt
      have hloss_pos : 0 ≤ loss := by positivity
      have hA_le_q : A ≤ (q : ℝ) := by dsimp only [A]; linarith
      have hW_lt_qK' : W.card < q * k' := by
        have h1 : (W.card : ℝ) < (q : ℝ) * (k' : ℝ) := by
          calc
            (W.card : ℝ) < A * (k' : ℝ) := hlt
            _ ≤ (q : ℝ) * (k' : ℝ) :=
                  mul_le_mul_of_nonneg_right hA_le_q (by positivity)
        exact_mod_cast h1
      obtain ⟨D, hD1, hBD, hpow⟩ :=
        exists_minimal_interp_degree hs15 hsn hq1 hk'1 hW1 (le_of_lt hW_lt_qK')
      have hD_lt_k' := interp_degree_lt_real_rpow hs15 hsn hq1 hk'1 hD1 hpow
      have hrpow_mono :
          ((q * k' : Nat) : ℝ) ^ ((1 : ℝ) / ((s + 2 : Nat) : ℝ)) ≤
            ((q * K : Nat) : ℝ) ^ ((1 : ℝ) / ((s + 2 : Nat) : ℝ)) := by
        refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
        exact_mod_cast Nat.mul_le_mul_left q hSK
      have hD_lt_loss : (D : ℝ) < loss := by
        calc
          (D : ℝ) < (((n * (s + 2) : Nat) : ℝ) / 2) *
              ((q * k' : Nat) : ℝ) ^ ((1 : ℝ) / ((s + 2 : Nat) : ℝ)) := hD_lt_k'
          _ ≤ loss := mul_le_mul_of_nonneg_left hrpow_mono (by positivity)
      have hD_lt_char : D < ringChar F := by
        have hlt_r : (D : ℝ) < (ringChar F : ℝ) := lt_of_lt_of_le hD_lt_loss hchar_D
        exact_mod_cast hlt_r
      have hDq : D < q := lt_of_lt_of_le hD_lt_char (ringChar_le_card_of_finite_field F)
      have halg2 := kt22_alg2_listRecover_card_mul_le
        (F := F) (n := n) (s := s) (D := D) (by omega) (Or.inr hn_char) hD_lt_char W hBD
      have hS_sub : S ⊆ listRecover (multNeighbor s) W :=
        subset_listRecover_neighborSet (multNeighbor s) S
      have hmul_nat : k' * (q - D) ≤ W.card :=
        le_trans (Nat.mul_le_mul_right (q - D) (Finset.card_le_card hS_sub)) halg2.2
      have hmul_real : ((k' * (q - D) : Nat) : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hmul_nat
      push_cast at hmul_real
      rw [Nat.cast_sub (le_of_lt hDq)] at hmul_real
      have hA_lt_qD : A < (q : ℝ) - (D : ℝ) := by dsimp only [A]; linarith
      have hk'_pos : (0 : ℝ) < (k' : ℝ) := by exact_mod_cast hk'1
      nlinarith

/-- **Repaired `KT22 Theorem 3` over Prime Fields `ZMod p` (Real Exact Form, Zero Extra Guards):**
For every prime `p` (`[Fact p.Prime]`), `15 ≤ s + 2 ≤ n ≤ p`, and **every** `K : Nat`, the
multiplicity-code graph `multNeighbor s : MsgPoly (ZMod p) n → ZMod p → MultRight (ZMod p) s`
satisfies `|Γ(S)| ≥ (p - (n(s+2)/2) (pK)^{1/(s+2)}) |S|` for every `S` with `|S| ≤ K`, requiring
zero irreducible polynomials `E` and zero extension fields. -/
theorem kt22_theorem3_zmod_real (p : Nat) [Fact p.Prime]
    {n s : Nat} (hs15 : 15 ≤ s + 2) (hsn : s + 2 ≤ n) (hnp : n ≤ p)
    (K : Nat) (S : Finset (MsgPoly (ZMod p) n)) (hSK : S.card ≤ K) :
    ((p : ℝ) -
      (((n * (s + 2) : Nat) : ℝ) / 2) *
        ((p * K : Nat) : ℝ) ^ ((1 : ℝ) / ((s + 2 : Nat) : ℝ))) *
      (S.card : ℝ) ≤
    ((neighborSet (multNeighbor s) S).card : ℝ) := by
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hchar : ringChar (ZMod p) = p := ZMod.ringChar_zmod_n p
  let loss : ℝ :=
    (((n * (s + 2) : Nat) : ℝ) / 2) * ((p * K : Nat) : ℝ) ^ ((1 : ℝ) / ((s + 2 : Nat) : ℝ))
  by_cases hle : loss ≤ (p : ℝ)
  · have hgen := kt22_theorem3_general_field_real (F := ZMod p) hs15 hsn
      (by rw [hchar]; exact hnp) K
      (by rw [hcard, hchar]; exact hle) S hSK
    rw [hcard] at hgen
    exact hgen
  · push Not at hle
    have hnonpos : ((p : ℝ) - loss) * (S.card : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
    exact le_trans hnonpos (Nat.cast_nonneg _)

/-- **Repaired `KT22 Theorem 3` (`IsVertexExpander` Bridge over `ZMod p`):**
For every prime `p`, `15 ≤ s + 2 ≤ n ≤ p`, `K : Nat`, and rational `A : ℚ` satisfying
`(A : ℝ) ≤ p - (n(s+2)/2) (pK)^{1/(s+2)}`,
`IsVertexExpander (multNeighbor (F := ZMod p) (n := n) s) K A`. -/
theorem kt22_theorem3_zmod_isVertexExpander (p : Nat) [Fact p.Prime]
    {n s : Nat} (hs15 : 15 ≤ s + 2) (hsn : s + 2 ≤ n) (hnp : n ≤ p)
    (K : Nat) {A : ℚ}
    (hA : (A : ℝ) ≤
      (p : ℝ) -
        (((n * (s + 2) : Nat) : ℝ) / 2) *
          ((p * K : Nat) : ℝ) ^ ((1 : ℝ) / ((s + 2 : Nat) : ℝ))) :
    IsVertexExpander (multNeighbor (F := ZMod p) (n := n) s) K A := by
  intro S hSK
  have hreal := kt22_theorem3_zmod_real p hs15 hsn hnp K S hSK
  have hle_real : (A : ℝ) * (S.card : ℝ) ≤ ((neighborSet (multNeighbor s) S).card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _)) hreal
  exact_mod_cast hle_real

/-- **Pure-`ℚ` Root-Free `KT22 Theorem 3` (`kt22_theorem3_zmod_isVertexExpander_of_pow`):**
For every prime `p`, `15 ≤ s + 2 ≤ n ≤ p`, `K : Nat`, and `r : ℚ` with `0 < r` and
`((p * K : Nat) : ℚ) ≤ r ^ (s + 2)`,
`IsVertexExpander (multNeighbor (F := ZMod p) (n := n) s) K ((p : ℚ) - ((n * (s + 2) : ℚ) / 2) * r)`. -/
theorem kt22_theorem3_zmod_isVertexExpander_of_pow (p : Nat) [Fact p.Prime]
    {n s : Nat} (hs15 : 15 ≤ s + 2) (hsn : s + 2 ≤ n) (hnp : n ≤ p)
    (K : Nat) {r : ℚ} (hr_pos : 0 < r) (hr_pow : ((p * K : Nat) : ℚ) ≤ r ^ (s + 2)) :
    IsVertexExpander (multNeighbor (F := ZMod p) (n := n) s) K
      ((p : ℚ) - (((n * (s + 2) : Nat) : ℚ) / 2) * r) := by
  refine kt22_theorem3_zmod_isVertexExpander p hs15 hsn hnp K ?_
  have hr_pow_real : ((p * K : Nat) : ℝ) ≤ (r : ℝ) ^ (s + 2) := by exact_mod_cast hr_pow
  have hr_real_pos : (0 : ℝ) ≤ (r : ℝ) := le_of_lt (by exact_mod_cast hr_pos)
  have hrpow_le :
      ((p * K : Nat) : ℝ) ^ ((1 : ℝ) / ((s + 2 : Nat) : ℝ)) ≤ (r : ℝ) := by
    calc
      ((p * K : Nat) : ℝ) ^ ((1 : ℝ) / ((s + 2 : Nat) : ℝ))
          ≤ ((r : ℝ) ^ (s + 2)) ^ ((1 : ℝ) / ((s + 2 : Nat) : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hr_pow_real (by positivity)
      _ = (r : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hr_real_pos]
            have hk_ne : ((s + 2 : Nat) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [hk_ne]
            simp
  have hmul :
      (((n * (s + 2) : Nat) : ℝ) / 2) *
          ((p * K : Nat) : ℝ) ^ ((1 : ℝ) / ((s + 2 : Nat) : ℝ)) ≤
        (((n * (s + 2) : Nat) : ℝ) / 2) * (r : ℝ) :=
    mul_le_mul_of_nonneg_left hrpow_le (by positivity)
  have hlhs :
      (((p : ℚ) - (((n * (s + 2) : Nat) : ℚ) / 2) * r : ℚ) : ℝ) =
        (p : ℝ) - (((n * (s + 2) : Nat) : ℝ) / 2) * (r : ℝ) := by
    push_cast
    ring
  rw [hlhs]
  linarith

end RepairedTheorem3

/-! ## Section 3: Repaired `Theorem 20` via Bertrand's Postulate (`0 < ε ≤ 1 / 2`, `[KT22-E3]`) -/

section RepairedTheorem20

/-- **`[KT22-E3](c)` Missing `0 < ε ≤ 1 / 2` Guard Witness (`N = 2, Kmax = 2, ε = 99 / 100, α = 1`):**
At `N = 2, Kmax = 2` (`n = log₂ N = 1`, `k = log₂ Kmax = 1`), `ε = 99 / 100 > 1 / 2`, and `α = 1`:
1. `(100 : Nat) ^ 16 < 2 * (99 : Nat) ^ 16`, so `16 * log₂(n / ε) < 1 = α * √k` (satisfying the
   unguarded threshold of published `Theorem 20`!),
2. yet `h₀ = 2 * n * k / ε = 200 / 99 ∈ (2, 3]`, giving `h = ⌈h₀⌉ = 3`, and
3. `⌈k / log₂ h⌉ = ⌈1 / log₂ 3⌉ = 1 < 15`, which would force `s + 2 = 1` (`s = -1 ∉ ℕ`), violating
   `Theorem 3`'s mandatory `15 ≤ s + 2` hypothesis! -/
theorem kt22_e3_missing_eps_half_guard_witness :
    let n : ℝ := 1
    let k : ℝ := 1
    let ε : ℚ := 99 / 100
    let α : ℝ := 1
    let h0 : ℝ := 2 * n * k / (ε : ℝ)
    let h : Nat := Nat.ceil h0
    (100 : Nat) ^ 16 < 2 * (99 : Nat) ^ 16 ∧
    16 * Real.logb 2 (n / (ε : ℝ)) < α * Real.sqrt k ∧
    h = 3 ∧
    Nat.ceil (k / Real.logb 2 (h : ℝ)) = 1 ∧
    Nat.ceil (k / Real.logb 2 (h : ℝ)) < 15 := by
  intro n k ε α h0 h
  have hpow_nat : (100 : Nat) ^ 16 < 2 * (99 : Nat) ^ 16 := by decide
  have hpow_real : ((100 : ℝ) / 99) ^ 16 < (2 : ℝ) := by
    rw [div_pow, div_lt_iff₀ (by positivity : (0 : ℝ) < (99 : ℝ) ^ 16)]
    exact_mod_cast hpow_nat
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hthresh : 16 * Real.logb 2 (n / (ε : ℝ)) < α * Real.sqrt k := by
    have hne : n / (ε : ℝ) = (100 : ℝ) / 99 := by
      dsimp only [n, ε]
      norm_num
    rw [hne]
    dsimp only [α, k]
    rw [Real.sqrt_one, mul_one, Real.logb, mul_div_assoc', div_lt_one hlog2_pos]
    have hlog_pow : (16 : ℝ) * Real.log ((100 : ℝ) / 99) = Real.log (((100 : ℝ) / 99) ^ 16) := by
      rw [Real.log_pow]; norm_num
    rw [hlog_pow]
    exact Real.log_lt_log (by positivity) hpow_real
  have hh0_eq : h0 = (200 : ℝ) / 99 := by
    dsimp only [h0, n, k, ε]
    norm_num
  have hh_eq : h = 3 := by
    dsimp only [h]
    rw [hh0_eq]
    apply le_antisymm
    · exact Nat.ceil_le.mpr (by norm_num)
    · have hgt : (2 : ℝ) < (200 : ℝ) / 99 := by norm_num
      have hlt_ceil : (2 : Nat) < Nat.ceil ((200 : ℝ) / 99) := Nat.lt_ceil.mpr (by exact_mod_cast hgt)
      omega
  have hceil1 : Nat.ceil (k / Real.logb 2 (h : ℝ)) = 1 := by
    rw [hh_eq]
    dsimp only [k]
    have hlog3_gt : (1 : ℝ) < Real.logb 2 (3 : ℝ) := by
      rw [Real.logb, one_lt_div hlog2_pos]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    have hpos_div : (0 : ℝ) < (1 : ℝ) / Real.logb 2 (3 : ℝ) := by positivity
    have hle_one : (1 : ℝ) / Real.logb 2 (3 : ℝ) ≤ (1 : ℝ) :=
      div_le_one_of_le₀ (le_of_lt hlog3_gt) (by positivity)
    apply le_antisymm
    · exact Nat.ceil_le.mpr (by exact_mod_cast hle_one)
    · exact Nat.pos_of_ne_zero (Nat.ceil_pos.mpr hpos_div).ne'
  exact ⟨hpow_nat, hthresh, hh_eq, hceil1, by omega⟩

-- Helper monotonicity of `Real.logb 2` on `(0, ∞)`.
private theorem logb_two_le_logb_two {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.logb 2 x ≤ Real.logb 2 y := by
  rw [Real.logb, Real.logb]
  exact div_le_div_of_nonneg_right (Real.log_le_log hx hxy)
    (le_of_lt (Real.log_pos (by norm_num)))

-- Helper strict monotonicity of `Real.logb 2` on `(0, ∞)`.
private theorem logb_two_lt_logb_two {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    Real.logb 2 x < Real.logb 2 y := by
  rw [Real.logb, Real.logb]
  exact div_lt_div_of_pos_right (Real.log_lt_log hx hxy) (Real.log_pos (by norm_num))

-- Helper order reflection for `Real.logb 2` on `(0, ∞)`.
private theorem le_of_logb_two_le {x y : ℝ} (_hx : 0 < x) (hy : 0 < y)
    (h : Real.logb 2 x ≤ Real.logb 2 y) : x ≤ y := by
  by_contra hgt
  push Not at hgt
  exact not_lt_of_ge h (logb_two_lt_logb_two hy hgt)

-- Base-2 logarithm of a natural power `x ^ m`.
private theorem logb_two_pow {x : ℝ} (m : Nat) :
    Real.logb 2 (x ^ m) = (m : ℝ) * Real.logb 2 x := by
  unfold Real.logb
  rw [Real.log_pow]
  ring

-- Base-2 logarithm of a real power `x ^ y` (`x > 0`).
private theorem logb_two_rpow {x : ℝ} (hx : 0 < x) (y : ℝ) :
    Real.logb 2 (x ^ y) = y * Real.logb 2 x := by
  unfold Real.logb
  rw [Real.log_rpow hx]
  ring

-- Base-2 logarithm of `2 * x` (`x > 0`).
private theorem logb_two_two_mul {x : ℝ} (hx : 0 < x) :
    Real.logb 2 (2 * x) = 1 + Real.logb 2 x := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  unfold Real.logb
  rw [Real.log_mul (by norm_num) hx.ne', add_div, div_self hlog2]

/-- Transport of `IsVertexExpander` along an injective left-vertex restriction `emb : L' ↪ L`,
a bijective seed equivalence `eD : D' ≃ D`, and an injective right-vertex embedding `embR : R ↪ R'`. -/
theorem isVertexExpander_embed {L L' D D' R R' : Type}
    [Fintype D] [Fintype D'] [DecidableEq L] [DecidableEq L'] [DecidableEq R] [DecidableEq R']
    {Γ : L → D → R} {K : Nat} {A : ℚ} (hexp : IsVertexExpander Γ K A)
    (embL : L' ↪ L) (eD : D' ≃ D) (embR : R ↪ R') :
    IsVertexExpander (fun x d => embR (Γ (embL x) (eD d))) K A := by
  intro S hSK
  let SL : Finset L := S.map embL
  have hSL_card : SL.card = S.card := Finset.card_map embL
  have hN_eq :
      neighborSet (fun x d => embR (Γ (embL x) (eD d))) S =
        (neighborSet Γ SL).map embR := by
    ext r'
    simp only [mem_neighborSet_iff, Finset.mem_map, SL]
    constructor
    · rintro ⟨x, hx, d', rfl⟩
      exact ⟨Γ (embL x) (eD d'), ⟨embL x, ⟨x, hx, rfl⟩, eD d', rfl⟩, rfl⟩
    · rintro ⟨r, ⟨xL, ⟨x, hx, rfl⟩, d, rfl⟩, rfl⟩
      exact ⟨x, hx, eD.symm d, by simp⟩
  rw [hN_eq, Finset.card_map]
  have hbound := hexp SL (by rw [hSL_card]; exact hSK)
  rwa [hSL_card] at hbound

/-- **Repaired `KT22 Theorem 20` (`[KT22-E3]` — Explicit Multiplicity-Code Unbalanced Expander via
Bertrand's Postulate):**
For all integers `2 ≤ Kmax ≤ N` (`n := Nat.clog 2 N`), rational `0 < ε ≤ 1 / 2`, and real
`0 < α ≤ 1` satisfying the repaired threshold
`16 * Real.logb 2 ((n : ℝ) / (ε : ℝ)) ≤ α * Real.sqrt (Real.logb 2 (Kmax : ℝ))`,
there exist a prime `q : Nat` (`[Fact q.Prime]`), derivative order `s : Nat`, and an explicit
bipartite graph `Γ : Fin N → Fin q → Fin (q ^ (s + 2))` (built directly from `multNeighbor s` over
`ZMod q` with zero irreducible polynomial `E`) such that:
1. `q.Prime`, `15 ≤ s + 2`, `s + 2 ≤ n`, and `n ≤ q`,
2. `(q : ℝ) ≤ (4 * (n : ℝ) * Real.logb 2 (Kmax : ℝ) / (ε : ℝ)) ^ (1 + 1 / α)`,
3. `((q ^ (s + 2) : Nat) : ℝ) ≤ (q : ℝ) * (Kmax : ℝ) ^ (1 + α)` and `Kmax * q ≤ q ^ (s + 2)`,
4. `IsVertexExpander Γ Kmax ((1 - ε) * (q : ℚ))` (and
   `IsVertexExpander (multNeighbor (F := ZMod q) (n := n) s) Kmax ((1 - ε) * (q : ℚ))`). -/
theorem kt22_theorem20_repaired {N Kmax : Nat} (hK2 : 2 ≤ Kmax) (hKN : Kmax ≤ N)
    {ε : ℚ} (hε_pos : 0 < ε) (hε_half : ε ≤ (1 : ℚ) / 2)
    {α : ℝ} (hα_pos : 0 < α) (hα_one : α ≤ 1)
    (hthresh :
      16 * Real.logb 2 ((Nat.clog 2 N : ℝ) / (ε : ℝ)) ≤
        α * Real.sqrt (Real.logb 2 (Kmax : ℝ))) :
    let n := Nat.clog 2 N
    ∃ (q s : Nat) (_hq : Fact q.Prime)
      (Γ : Fin N → Fin q → Fin (q ^ (s + 2))),
      15 ≤ s + 2 ∧ s + 2 ≤ n ∧ n ≤ q ∧
      (q : ℝ) ≤ (4 * (n : ℝ) * Real.logb 2 (Kmax : ℝ) / (ε : ℝ)) ^ (1 + 1 / α) ∧
      ((q ^ (s + 2) : Nat) : ℝ) ≤ (q : ℝ) * (Kmax : ℝ) ^ (1 + α) ∧
      Kmax * q ≤ q ^ (s + 2) ∧
      IsVertexExpander (multNeighbor (F := ZMod q) (n := n) s) Kmax ((1 - ε) * (q : ℚ)) ∧
      IsVertexExpander Γ Kmax ((1 - ε) * (q : ℚ)) := by
  classical
  intro n
  have hN2 : 2 ≤ N := le_trans hK2 hKN
  have hn1 : 1 ≤ n := by
    dsimp only [n]
    exact Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < N)
  have hN_le_pow : N ≤ 2 ^ n := Nat.le_pow_clog (by decide : 1 < 2) N
  let kReal : ℝ := Real.logb 2 (Kmax : ℝ)
  have hK_real_pos : (0 : ℝ) < (Kmax : ℝ) := by exact_mod_cast (by omega : 0 < Kmax)
  have hk_ge_one : (1 : ℝ) ≤ kReal := by
    have h1 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
    rw [← h1]
    exact logb_two_le_logb_two (by norm_num) (by exact_mod_cast hK2)
  have hk_le_n : kReal ≤ (n : ℝ) := by
    have hpow_log : Real.logb 2 ((2 : ℝ) ^ n) = (n : ℝ) := by
      rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
    rw [← hpow_log]
    refine logb_two_le_logb_two hK_real_pos ?_
    have : Kmax ≤ 2 ^ n := le_trans hKN hN_le_pow
    exact_mod_cast this
  have hε_real_pos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε_pos
  have hε_real_half : (ε : ℝ) ≤ (1 : ℝ) / 2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hε_half
    norm_num at h ⊢
    exact h
  have hne_ge_two : (2 : ℝ) ≤ (n : ℝ) / (ε : ℝ) := by
    rw [le_div_iff₀ hε_real_pos]
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    linarith
  have hlog_ne_ge_one : (1 : ℝ) ≤ Real.logb 2 ((n : ℝ) / (ε : ℝ)) := by
    have h1 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
    rw [← h1]
    exact logb_two_le_logb_two (by norm_num) hne_ge_two
  have hsqrt_k_ge : 16 / α ≤ Real.sqrt kReal := by
    rw [div_le_iff₀ hα_pos]
    have : (16 : ℝ) ≤ 16 * Real.logb 2 ((n : ℝ) / (ε : ℝ)) := by linarith
    linarith
  have hsqrt_k_ge_16 : (16 : ℝ) ≤ Real.sqrt kReal := by
    have : (16 : ℝ) ≤ 16 / α := by
      rw [le_div_iff₀ hα_pos]
      linarith
    linarith
  have hk_ge_256 : (256 : ℝ) ≤ kReal := by
    have hsq := mul_self_le_mul_self (by norm_num) hsqrt_k_ge_16
    rwa [Real.mul_self_sqrt (by positivity), show (16 : ℝ) * 16 = 256 by norm_num] at hsq
  have hn_ge_256 : 256 ≤ n := by
    have : (256 : ℝ) ≤ (n : ℝ) := le_trans hk_ge_256 hk_le_n
    exact_mod_cast this
  let base0 : ℝ := 2 * (n : ℝ) * kReal / (ε : ℝ)
  have hbase0_ge : (262144 : ℝ) ≤ base0 := by
    dsimp only [base0]
    rw [le_div_iff₀ hε_real_pos]
    have hn_256 : (256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_256
    have h1 : (262144 : ℝ) * (ε : ℝ) ≤ (131072 : ℝ) := by linarith
    have h2 : (131072 : ℝ) ≤ 2 * (n : ℝ) * kReal := by
      calc
        (131072 : ℝ) = (2 * 256) * 256 := by norm_num
        _ ≤ (2 * (n : ℝ)) * kReal :=
              mul_le_mul (by linarith) hk_ge_256 (by norm_num) (by positivity)
    linarith
  let h0 : ℝ := base0 ^ ((1 : ℝ) / α)
  have h1_le_inv_α : (1 : ℝ) ≤ (1 : ℝ) / α := (one_le_div hα_pos).mpr hα_one
  have hh0_ge_base0 : base0 ≤ h0 := by
    calc
      base0 = base0 ^ (1 : ℝ) := (Real.rpow_one base0).symm
      _ ≤ base0 ^ ((1 : ℝ) / α) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) h1_le_inv_α
  have hh0_ge : (262144 : ℝ) ≤ h0 := le_trans hbase0_ge hh0_ge_base0
  have hh0_pow_α : h0 ^ α = base0 := by
    dsimp only [h0]
    rw [← Real.rpow_mul (by linarith)]
    field_simp [hα_pos.ne']
    exact Real.rpow_one base0
  let h : Nat := Nat.ceil h0
  have hh0_le_h : h0 ≤ (h : ℝ) := Nat.le_ceil h0
  have hh_lt_add : (h : ℝ) < h0 + 1 := Nat.ceil_lt_add_one (by linarith)
  have hh_le_sq : (h : ℝ) ≤ h0 ^ 2 := by
    calc
      (h : ℝ) ≤ 2 * h0 := by linarith
      _ ≤ h0 * h0 := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = h0 ^ 2 := (sq h0).symm
  have hh_ge_real : (262144 : ℝ) ≤ (h : ℝ) := le_trans hh0_ge hh0_le_h
  have hh_real_pos : (0 : ℝ) < (h : ℝ) := by linarith
  have hlog_h_ge_18 : (18 : ℝ) ≤ Real.logb 2 (h : ℝ) := by
    have hpow18 : Real.logb 2 ((2 : ℝ) ^ (18 : Nat)) = 18 := by
      rw [logb_two_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      norm_num
    rw [← hpow18]
    exact logb_two_le_logb_two (by positivity) (by norm_num at hh_ge_real ⊢; linarith)
  have hlog_h_pos : (0 : ℝ) < Real.logb 2 (h : ℝ) := by linarith
  have hbase0_le_ne_sq : base0 ≤ ((n : ℝ) / (ε : ℝ)) ^ 2 := by
    have h2k_le : 2 * kReal ≤ (n : ℝ) / (ε : ℝ) := by
      rw [le_div_iff₀ hε_real_pos]
      calc
        2 * kReal * (ε : ℝ) ≤ 2 * kReal * ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hε_real_half (by positivity)
        _ = kReal := by ring
        _ ≤ (n : ℝ) := hk_le_n
    have hne_pos : 0 ≤ (n : ℝ) / (ε : ℝ) := by positivity
    calc
      base0 = (2 * kReal) * ((n : ℝ) / (ε : ℝ)) := by dsimp only [base0]; ring
      _ ≤ ((n : ℝ) / (ε : ℝ)) * ((n : ℝ) / (ε : ℝ)) :=
            mul_le_mul_of_nonneg_right h2k_le hne_pos
      _ = ((n : ℝ) / (ε : ℝ)) ^ 2 := (sq _).symm
  have hlog_base0_le : Real.logb 2 base0 ≤ 2 * Real.logb 2 ((n : ℝ) / (ε : ℝ)) := by
    calc
      Real.logb 2 base0 ≤ Real.logb 2 (((n : ℝ) / (ε : ℝ)) ^ (2 : Nat)) :=
            logb_two_le_logb_two (by linarith) hbase0_le_ne_sq
      _ = 2 * Real.logb 2 ((n : ℝ) / (ε : ℝ)) := by rw [logb_two_pow]; norm_num
  have hlog_base0_ge_18 : (18 : ℝ) ≤ Real.logb 2 base0 := by
    have hpow18 : Real.logb 2 ((2 : ℝ) ^ (18 : Nat)) = 18 := by
      rw [logb_two_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      norm_num
    rw [← hpow18]
    exact logb_two_le_logb_two (by positivity) (by norm_num at hbase0_ge ⊢; linarith)
  have hlog_h0_eq : Real.logb 2 h0 = ((1 : ℝ) / α) * Real.logb 2 base0 :=
    logb_two_rpow (by linarith) ((1 : ℝ) / α)
  have hlog_h_le_2h0 : Real.logb 2 (h : ℝ) ≤ 2 * Real.logb 2 h0 := by
    calc
      Real.logb 2 (h : ℝ) ≤ Real.logb 2 (h0 ^ (2 : Nat)) :=
            logb_two_le_logb_two hh_real_pos hh_le_sq
      _ = 2 * Real.logb 2 h0 := by rw [logb_two_pow]; norm_num
  have hlog_h_le_sqrt : Real.logb 2 (h : ℝ) ≤ Real.sqrt kReal / 4 := by
    have h1 : α * Real.logb 2 (h : ℝ) ≤ 4 * Real.logb 2 ((n : ℝ) / (ε : ℝ)) := by
      have h2 : α * (2 * Real.logb 2 h0) = 2 * Real.logb 2 base0 := by
        rw [hlog_h0_eq]
        field_simp [hα_pos.ne']
      calc
        α * Real.logb 2 (h : ℝ) ≤ α * (2 * Real.logb 2 h0) :=
              mul_le_mul_of_nonneg_left hlog_h_le_2h0 (le_of_lt hα_pos)
        _ = 2 * Real.logb 2 base0 := h2
        _ ≤ 4 * Real.logb 2 ((n : ℝ) / (ε : ℝ)) := by linarith
    have h3 : 4 * (α * Real.logb 2 (h : ℝ)) ≤ α * Real.sqrt kReal := by linarith
    have h4 : α * (4 * Real.logb 2 (h : ℝ)) ≤ α * Real.sqrt kReal := by linarith
    have h5 : 4 * Real.logb 2 (h : ℝ) ≤ Real.sqrt kReal :=
      le_of_mul_le_mul_left h4 hα_pos
    linarith
  let mStep : Nat := Nat.ceil (kReal / Real.logb 2 (h : ℝ))
  have hmStep_ge_div : kReal / Real.logb 2 (h : ℝ) ≤ (mStep : ℝ) := Nat.le_ceil _
  have hmStep_lt_add : (mStep : ℝ) < kReal / Real.logb 2 (h : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hmStep_ge_4sqrt : 4 * Real.sqrt kReal ≤ (mStep : ℝ) := by
    have hmul : (4 * Real.sqrt kReal) * Real.logb 2 (h : ℝ) ≤ kReal := by
      calc
        (4 * Real.sqrt kReal) * Real.logb 2 (h : ℝ)
            ≤ (4 * Real.sqrt kReal) * (Real.sqrt kReal / 4) :=
              mul_le_mul_of_nonneg_left hlog_h_le_sqrt (by positivity)
        _ = Real.sqrt kReal * Real.sqrt kReal := by ring
        _ = kReal := Real.mul_self_sqrt (by positivity)
    exact le_trans ((le_div_iff₀ hlog_h_pos).mpr hmul) hmStep_ge_div
  have hmStep_ge_4log : 4 * Real.logb 2 (h : ℝ) ≤ (mStep : ℝ) := by
    have : 4 * Real.logb 2 (h : ℝ) ≤ 4 * Real.sqrt kReal := by linarith
    exact le_trans this hmStep_ge_4sqrt
  have hmStep_ge_64 : 64 ≤ mStep := by
    have : (64 : ℝ) ≤ (mStep : ℝ) := by linarith
    exact_mod_cast this
  let s : Nat := mStep - 2
  have hs2_eq : s + 2 = mStep := by omega
  have hs15 : 15 ≤ s + 2 := by omega
  have hmStep_le_k : (s + 2 : ℝ) ≤ kReal := by
    have hs2_r : (s : ℝ) + 2 = (mStep : ℝ) := by exact_mod_cast hs2_eq
    change (s : ℝ) + 2 ≤ kReal
    rw [hs2_r]
    have hdiv18 : kReal / Real.logb 2 (h : ℝ) ≤ kReal / 18 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hlog_h_ge_18
    linarith
  have hsn : s + 2 ≤ n := by
    have : ((s + 2 : Nat) : ℝ) ≤ (n : ℝ) := by
      push_cast
      exact le_trans hmStep_le_k hk_le_n
    exact_mod_cast this
  have hK_le_hs2 : Kmax ≤ h ^ (s + 2) := by
    have hr : (Kmax : ℝ) ≤ ((h ^ (s + 2) : Nat) : ℝ) := by
      refine le_of_logb_two_le hK_real_pos (by positivity) ?_
      rw [Nat.cast_pow, logb_two_pow]
      have h1 : kReal ≤ (mStep : ℝ) * Real.logb 2 (h : ℝ) :=
        (div_le_iff₀ hlog_h_pos).mp hmStep_ge_div
      have hm_eq : (mStep : ℝ) = ((s + 2 : Nat) : ℝ) := by exact_mod_cast hs2_eq.symm
      rw [hm_eq] at h1
      exact h1
    exact_mod_cast hr
  have hhs1_le_K : ((h ^ (s + 1) : Nat) : ℝ) ≤ (Kmax : ℝ) := by
    refine le_of_logb_two_le (by positivity) hK_real_pos ?_
    rw [Nat.cast_pow, logb_two_pow]
    have hm_eq : ((s + 1 : Nat) : ℝ) = (mStep : ℝ) - 1 := by
      have : (mStep : ℝ) = (s : ℝ) + 2 := by exact_mod_cast hs2_eq.symm
      push_cast
      linarith
    rw [hm_eq]
    have hlt : ((mStep : ℝ) - 1) * Real.logb 2 (h : ℝ) < kReal := by
      have h1 : (mStep : ℝ) - 1 < kReal / Real.logb 2 (h : ℝ) := by linarith
      exact (lt_div_iff₀ hlog_h_pos).mp h1
    exact le_of_lt hlt
  let X : ℝ := (h : ℝ) ^ (1 + α)
  have hX_ge_h : (h : ℝ) ≤ X := by
    calc
      (h : ℝ) = (h : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (h : ℝ) ^ (1 + α) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  let mB : Nat := Nat.floor (X / 2)
  have hX2_nonneg : 0 ≤ X / 2 := by linarith
  have hmB_ne_zero : mB ≠ 0 := by
    have hle : ((131072 : Nat) : ℝ) ≤ X / 2 := by norm_num; linarith
    have h1 : 131072 ≤ mB := Nat.le_floor hle
    omega
  obtain ⟨q, hq_prime, hmB_lt_q, hq_le_2mB⟩ :=
    Nat.exists_prime_lt_and_le_two_mul mB hmB_ne_zero
  let hq_fact : Fact q.Prime := ⟨hq_prime⟩
  have hq_real_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_prime.pos
  have hq_le_X : (q : ℝ) ≤ X := by
    have h1 : (q : ℝ) ≤ 2 * (mB : ℝ) := by exact_mod_cast hq_le_2mB
    have h2 : (mB : ℝ) ≤ X / 2 := Nat.floor_le hX2_nonneg
    linarith
  have hX2_lt_q : X / 2 < (q : ℝ) := by
    have h1 : X / 2 < (mB : ℝ) + 1 := Nat.lt_floor_add_one (X / 2)
    have h2 : (mB : ℝ) + 1 ≤ (q : ℝ) := by
      have : mB + 1 ≤ q := hmB_lt_q
      exact_mod_cast this
    linarith
  have hnq : n ≤ q := by
    have h4n_le_base0 : 4 * (n : ℝ) ≤ base0 := by
      dsimp only [base0]
      rw [le_div_iff₀ hε_real_pos]
      calc
        4 * (n : ℝ) * (ε : ℝ) ≤ 4 * (n : ℝ) * ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hε_real_half (by positivity)
        _ = 2 * (n : ℝ) * 1 := by ring
        _ ≤ 2 * (n : ℝ) * kReal :=
          mul_le_mul_of_nonneg_left hk_ge_one (by positivity)
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hq_gt_n : (n : ℝ) < (q : ℝ) := by linarith
    exact le_of_lt (by exact_mod_cast hq_gt_n)
  have hq_deg_bound :
      (q : ℝ) ≤ (4 * (n : ℝ) * kReal / (ε : ℝ)) ^ (1 + 1 / α) := by
    have h2_pow : (2 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / α) := by
      calc
        (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ ((1 : ℝ) / α) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) h1_le_inv_α
    have hh_le_2base : (h : ℝ) ≤ (2 * base0) ^ ((1 : ℝ) / α) := by
      calc
        (h : ℝ) ≤ 2 * h0 := by linarith
        _ ≤ (2 : ℝ) ^ ((1 : ℝ) / α) * h0 :=
              mul_le_mul_of_nonneg_right h2_pow (by linarith)
        _ = (2 * base0) ^ ((1 : ℝ) / α) := by
              dsimp only [h0]
              rw [← Real.mul_rpow (by norm_num) (by linarith)]
    have hexp_eq : ((1 : ℝ) / α) * (1 + α) = 1 + 1 / α := by
      field_simp [hα_pos.ne']
      ring
    have h2base_eq : 2 * base0 = 4 * (n : ℝ) * kReal / (ε : ℝ) := by
      dsimp only [base0]
      ring
    calc
      (q : ℝ) ≤ (h : ℝ) ^ (1 + α) := hq_le_X
      _ ≤ ((2 * base0) ^ ((1 : ℝ) / α)) ^ (1 + α) :=
            Real.rpow_le_rpow (by positivity) hh_le_2base (by linarith)
      _ = (2 * base0) ^ (((1 : ℝ) / α) * (1 + α)) := by
            rw [← Real.rpow_mul (by linarith)]
      _ = (4 * (n : ℝ) * kReal / (ε : ℝ)) ^ (1 + 1 / α) := by
            rw [hexp_eq, h2base_eq]
  have hM_bound :
      ((q ^ (s + 2) : Nat) : ℝ) ≤ (q : ℝ) * (Kmax : ℝ) ^ (1 + α) := by
    have hqs1 :
        ((q : ℝ) ^ (s + 1)) ≤ (((h ^ (s + 1) : Nat) : ℝ)) ^ (1 + α) := by
      calc
        ((q : ℝ) ^ (s + 1)) ≤ (((h : ℝ) ^ (1 + α)) ^ (s + 1)) :=
              pow_le_pow_left₀ (by positivity) hq_le_X (s + 1)
        _ = (h : ℝ) ^ ((1 + α) * ((s + 1 : Nat) : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        _ = ((h : ℝ) ^ ((s + 1 : Nat) : ℝ)) ^ (1 + α) := by
              rw [mul_comm (1 + α), Real.rpow_mul (by positivity)]
        _ = (((h ^ (s + 1) : Nat) : ℝ)) ^ (1 + α) := by
              rw [Real.rpow_natCast]
              push_cast
              rfl
    have hhK : (((h ^ (s + 1) : Nat) : ℝ)) ^ (1 + α) ≤ (Kmax : ℝ) ^ (1 + α) :=
      Real.rpow_le_rpow (by positivity) hhs1_le_K (by linarith)
    calc
      ((q ^ (s + 2) : Nat) : ℝ)
          = (q : ℝ) * ((q : ℝ) ^ (s + 1)) := by
              rw [show s + 2 = (s + 1) + 1 by omega, pow_succ']
              push_cast
              ring
      _ ≤ (q : ℝ) * (Kmax : ℝ) ^ (1 + α) :=
            mul_le_mul_of_nonneg_left (le_trans hqs1 hhK) (by positivity)
  have hcap_K : Kmax * q ≤ q ^ (s + 2) := by
    have hlog_q_ge :
        (1 + α) * Real.logb 2 (h : ℝ) - 1 ≤ Real.logb 2 (q : ℝ) := by
      have hX_le_2q : X ≤ 2 * (q : ℝ) := by linarith
      have h1 : Real.logb 2 X ≤ Real.logb 2 (2 * (q : ℝ)) :=
        logb_two_le_logb_two (by linarith) hX_le_2q
      rw [logb_two_two_mul hq_real_pos] at h1
      have h2 : Real.logb 2 X = (1 + α) * Real.logb 2 (h : ℝ) :=
        logb_two_rpow hh_real_pos (1 + α)
      linarith
    have hα_log_h_ge : (18 : ℝ) ≤ α * Real.logb 2 (h : ℝ) := by
      have hle : Real.logb 2 h0 ≤ Real.logb 2 (h : ℝ) :=
        logb_two_le_logb_two (by linarith) hh0_le_h
      have hmul : α * Real.logb 2 h0 ≤ α * Real.logb 2 (h : ℝ) :=
        mul_le_mul_of_nonneg_left hle (le_of_lt hα_pos)
      have heq : α * Real.logb 2 h0 = Real.logb 2 base0 := by
        rw [hlog_h0_eq]
        field_simp [hα_pos.ne']
      linarith
    have hdiff_ge : (1 / 2 : ℝ) * (α * Real.logb 2 (h : ℝ)) ≤
        Real.logb 2 (q : ℝ) - Real.logb 2 (h : ℝ) := by
      linarith
    have hα_s1_ge : (2 : ℝ) ≤ α * ((s + 1 : Nat) : ℝ) := by
      have h16 : (16 : ℝ) ≤ α * Real.sqrt kReal := by
        have := (div_le_iff₀ hα_pos).mp hsqrt_k_ge
        linarith
      have h64 : (64 : ℝ) ≤ α * (mStep : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hmStep_ge_4sqrt (le_of_lt hα_pos)
        linarith
      have hm_eq : (mStep : ℝ) = ((s + 1 : Nat) : ℝ) + 1 := by
        have : mStep = (s + 1) + 1 := by omega
        exact_mod_cast this
      rw [hm_eq] at h64
      linarith
    have hs2_le_s1 :
        ((s + 2 : Nat) : ℝ) * Real.logb 2 (h : ℝ) ≤
          ((s + 1 : Nat) : ℝ) * Real.logb 2 (q : ℝ) := by
      have hs1_nonneg : (0 : ℝ) ≤ ((s + 1 : Nat) : ℝ) := by positivity
      have hprod :
          Real.logb 2 (h : ℝ) ≤
            ((s + 1 : Nat) : ℝ) * (Real.logb 2 (q : ℝ) - Real.logb 2 (h : ℝ)) := by
        calc
          Real.logb 2 (h : ℝ)
              = ((1 / 2 : ℝ) * 2) * Real.logb 2 (h : ℝ) := by ring
          _ ≤ ((1 / 2 : ℝ) * (α * ((s + 1 : Nat) : ℝ))) * Real.logb 2 (h : ℝ) :=
                mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hlog_h_pos)
          _ = ((s + 1 : Nat) : ℝ) * ((1 / 2 : ℝ) * (α * Real.logb 2 (h : ℝ))) := by ring
          _ ≤ ((s + 1 : Nat) : ℝ) * (Real.logb 2 (q : ℝ) - Real.logb 2 (h : ℝ)) :=
                mul_le_mul_of_nonneg_left hdiff_ge hs1_nonneg
      have hs2_cast : ((s + 2 : Nat) : ℝ) = ((s + 1 : Nat) : ℝ) + 1 := by
        push_cast; ring
      rw [hs2_cast]
      linarith
    have hK_le_qs1 : Kmax ≤ q ^ (s + 1) := by
      have hr : (Kmax : ℝ) ≤ ((q ^ (s + 1) : Nat) : ℝ) := by
        have hqs1_pos : (0 : ℝ) < ((q ^ (s + 1) : Nat) : ℝ) := by
          rw [Nat.cast_pow]
          exact pow_pos hq_real_pos _
        refine le_of_logb_two_le hK_real_pos hqs1_pos ?_
        rw [Nat.cast_pow, logb_two_pow]
        have hk_le : kReal ≤ ((s + 2 : Nat) : ℝ) * Real.logb 2 (h : ℝ) := by
          have h1 : kReal ≤ (mStep : ℝ) * Real.logb 2 (h : ℝ) :=
            (div_le_iff₀ hlog_h_pos).mp hmStep_ge_div
          have hm_eq : (mStep : ℝ) = ((s + 2 : Nat) : ℝ) := by exact_mod_cast hs2_eq.symm
          rwa [hm_eq] at h1
        exact le_trans hk_le hs2_le_s1
      exact_mod_cast hr
    calc
      Kmax * q ≤ q ^ (s + 1) * q := Nat.mul_le_mul_right q hK_le_qs1
      _ = q ^ ((s + 1) + 1) := (pow_succ q (s + 1)).symm
      _ = q ^ (s + 2) := by rw [show (s + 1) + 1 = s + 2 by omega]
  have hq_le_pow2 : q ≤ 2 ^ (s + 2) := by
    have hq_le_h2 : (q : ℝ) ≤ (h : ℝ) ^ (2 : Nat) := by
      calc
        (q : ℝ) ≤ (h : ℝ) ^ (1 + α) := hq_le_X
        _ ≤ (h : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = (h : ℝ) ^ (2 : Nat) := by norm_num
    have hr : (q : ℝ) ≤ ((2 ^ (s + 2) : Nat) : ℝ) := by
      refine le_of_logb_two_le hq_real_pos (by positivity) ?_
      have h1 : Real.logb 2 (q : ℝ) ≤ 2 * Real.logb 2 (h : ℝ) := by
        calc
          Real.logb 2 (q : ℝ) ≤ Real.logb 2 ((h : ℝ) ^ (2 : Nat)) :=
                logb_two_le_logb_two hq_real_pos hq_le_h2
          _ = 2 * Real.logb 2 (h : ℝ) := by rw [logb_two_pow]; norm_num
      have h2 : ((s + 2 : Nat) : ℝ) = Real.logb 2 ((2 ^ (s + 2) : Nat) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, logb_two_pow, Real.logb_self_eq_one (by norm_num),
          mul_one]
      have hm_eq : (mStep : ℝ) = ((s + 2 : Nat) : ℝ) := by exact_mod_cast hs2_eq.symm
      rw [← h2, ← hm_eq]
      linarith
    exact_mod_cast hr
  have hqK_pow : ((q * Kmax : Nat) : ℚ) ≤ (2 * (h : ℚ)) ^ (s + 2) := by
    have hnat : q * Kmax ≤ (2 * h) ^ (s + 2) := by
      rw [Nat.mul_pow]
      exact Nat.mul_le_mul hq_le_pow2 hK_le_hs2
    have hcast : ((q * Kmax : Nat) : ℚ) ≤ (((2 * h) ^ (s + 2) : Nat) : ℚ) := by
      exact_mod_cast hnat
    simpa using hcast
  have : Fact q.Prime := hq_fact
  have hh_pos_rat : (0 : ℚ) < 2 * (h : ℚ) := by
    have : (0 : ℝ) < (h : ℝ) := hh_real_pos
    have hpos_nat : 0 < h := by exact_mod_cast this
    positivity
  have hexp_raw :=
    kt22_theorem3_zmod_isVertexExpander_of_pow q hs15 hsn hnq Kmax hh_pos_rat hqK_pow
  have hloss_le_eps_q :
      (((n * (s + 2) : Nat) : ℚ) / 2) * (2 * (h : ℚ)) ≤ ε * (q : ℚ) := by
    have hh_pow_α_ge : base0 ≤ (h : ℝ) ^ α := by
      rw [← hh0_pow_α]
      exact Real.rpow_le_rpow (by linarith) hh0_le_h (le_of_lt hα_pos)
    have hX_split : X = (h : ℝ) * (h : ℝ) ^ α := by
      dsimp only [X]
      rw [Real.rpow_add hh_real_pos, Real.rpow_one]
    have hreal : ((n : ℝ) * ((s + 2 : Nat) : ℝ) * (h : ℝ)) ≤ (ε : ℝ) * (q : ℝ) := by
      have hs2_le_k : ((s + 2 : Nat) : ℝ) ≤ kReal := by
        push_cast
        exact hmStep_le_k
      have h1 : (n : ℝ) * ((s + 2 : Nat) : ℝ) * (h : ℝ) ≤ (n : ℝ) * kReal * (h : ℝ) := by
        calc
          (n : ℝ) * ((s + 2 : Nat) : ℝ) * (h : ℝ)
              = ((n : ℝ) * (h : ℝ)) * ((s + 2 : Nat) : ℝ) := by ring
          _ ≤ ((n : ℝ) * (h : ℝ)) * kReal :=
                mul_le_mul_of_nonneg_left hs2_le_k (by positivity)
          _ = (n : ℝ) * kReal * (h : ℝ) := by ring
      have h2 : (n : ℝ) * kReal * (h : ℝ) = (ε : ℝ) * ((h : ℝ) * (base0 / 2)) := by
        dsimp only [base0]
        field_simp [hε_real_pos.ne']
      have h3 : (h : ℝ) * (base0 / 2) ≤ X / 2 := by
        rw [hX_split]
        calc
          (h : ℝ) * (base0 / 2) = ((1 / 2 : ℝ) * (h : ℝ)) * base0 := by ring
          _ ≤ ((1 / 2 : ℝ) * (h : ℝ)) * (h : ℝ) ^ α :=
                mul_le_mul_of_nonneg_left hh_pow_α_ge (by positivity)
          _ = ((h : ℝ) * (h : ℝ) ^ α) / 2 := by ring
      have h4 : (ε : ℝ) * ((h : ℝ) * (base0 / 2)) ≤ (ε : ℝ) * (q : ℝ) :=
        mul_le_mul_of_nonneg_left (le_trans h3 (le_of_lt hX2_lt_q)) (le_of_lt hε_real_pos)
      linarith
    have hrat_prod : ((n : ℚ) * ((s + 2 : Nat) : ℚ) * (h : ℚ)) ≤ ε * (q : ℚ) := by
      exact_mod_cast hreal
    have hlhs_eq :
        (((n * (s + 2) : Nat) : ℚ) / 2) * (2 * (h : ℚ)) =
          (n : ℚ) * ((s + 2 : Nat) : ℚ) * (h : ℚ) := by
      push_cast
      ring
    rwa [hlhs_eq]
  have hexp_mult :
      IsVertexExpander (multNeighbor (F := ZMod q) (n := n) s) Kmax ((1 - ε) * (q : ℚ)) := by
    refine hexp_raw.mono_factor ?_
    have hexp_eq : (1 - ε) * (q : ℚ) = (q : ℚ) - ε * (q : ℚ) := by ring
    rw [hexp_eq]
    linarith
  have hcard_L : N ≤ Fintype.card (MsgPoly (ZMod q) n) := by
    have h1 : 2 ^ n ≤ q ^ n := Nat.pow_le_pow_left hq_prime.two_le n
    have h2 : Fintype.card (MsgPoly (ZMod q) n) = q ^ n := by
      simp [MsgPoly, ZMod.card q]
    rw [h2]
    exact le_trans hN_le_pow h1
  let embL : Fin N ↪ MsgPoly (ZMod q) n :=
    (Fin.castLEEmb hcard_L).trans (Fintype.equivFin (MsgPoly (ZMod q) n)).symm.toEmbedding
  let eD : Fin q ≃ ZMod q :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, ZMod.card q])
  let eR : MultRight (ZMod q) s ≃ Fin (q ^ (s + 2)) :=
    Fintype.equivOfCardEq (by rw [card_multRight, ZMod.card q, Fintype.card_fin])
  let Γ : Fin N → Fin q → Fin (q ^ (s + 2)) :=
    fun x d => eR (multNeighbor s (embL x) (eD d))
  have hexp_Γ : IsVertexExpander Γ Kmax ((1 - ε) * (q : ℚ)) :=
    isVertexExpander_embed hexp_mult embL eD eR.toEmbedding
  exact ⟨q, s, hq_fact, Γ, hs15, hsn, hnq, hq_deg_bound, hM_bound, hcap_K, hexp_mult, hexp_Γ⟩

/-- **Squared-Log Corollary of Repaired `KT22 Theorem 20` (`[KT22-E3](b)`):**
Equivalent statement under the squared-logarithm threshold
`256 * (Real.logb 2 ((Nat.clog 2 N : ℝ) / (ε : ℝ))) ^ 2 ≤ α ^ 2 * Real.logb 2 (Kmax : ℝ)`
(repairing the missing square on `log(n / ε)` in published `Theorem 20`). -/
theorem kt22_theorem20_repaired_sq {N Kmax : Nat} (hK2 : 2 ≤ Kmax) (hKN : Kmax ≤ N)
    {ε : ℚ} (hε_pos : 0 < ε) (hε_half : ε ≤ (1 : ℚ) / 2)
    {α : ℝ} (hα_pos : 0 < α) (hα_one : α ≤ 1)
    (hthresh_sq :
      256 * (Real.logb 2 ((Nat.clog 2 N : ℝ) / (ε : ℝ))) ^ 2 ≤
        α ^ 2 * Real.logb 2 (Kmax : ℝ)) :
    let n := Nat.clog 2 N
    ∃ (q s : Nat) (_hq : Fact q.Prime)
      (Γ : Fin N → Fin q → Fin (q ^ (s + 2))),
      15 ≤ s + 2 ∧ s + 2 ≤ n ∧ n ≤ q ∧
      (q : ℝ) ≤ (4 * (n : ℝ) * Real.logb 2 (Kmax : ℝ) / (ε : ℝ)) ^ (1 + 1 / α) ∧
      ((q ^ (s + 2) : Nat) : ℝ) ≤ (q : ℝ) * (Kmax : ℝ) ^ (1 + α) ∧
      Kmax * q ≤ q ^ (s + 2) ∧
      IsVertexExpander (multNeighbor (F := ZMod q) (n := n) s) Kmax ((1 - ε) * (q : ℚ)) ∧
      IsVertexExpander Γ Kmax ((1 - ε) * (q : ℚ)) := by
  refine kt22_theorem20_repaired hK2 hKN hε_pos hε_half hα_pos hα_one ?_
  have hk_nonneg : (0 : ℝ) ≤ Real.logb 2 (Kmax : ℝ) := by
    have h0 : Real.logb 2 (1 : ℝ) = 0 := Real.logb_one
    rw [← h0]
    exact logb_two_le_logb_two (by norm_num) (by exact_mod_cast (by omega : 1 ≤ Kmax))
  have hsq :
      (16 * Real.logb 2 ((Nat.clog 2 N : ℝ) / (ε : ℝ))) ^ 2 ≤
        (α * Real.sqrt (Real.logb 2 (Kmax : ℝ))) ^ 2 := by
    calc
      (16 * Real.logb 2 ((Nat.clog 2 N : ℝ) / (ε : ℝ))) ^ 2
          = 256 * (Real.logb 2 ((Nat.clog 2 N : ℝ) / (ε : ℝ))) ^ 2 := by ring
      _ ≤ α ^ 2 * Real.logb 2 (Kmax : ℝ) := hthresh_sq
      _ = (α * Real.sqrt (Real.logb 2 (Kmax : ℝ))) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hk_nonneg]
  by_contra hgt
  push Not at hgt
  have hrhs_nonneg : 0 ≤ α * Real.sqrt (Real.logb 2 (Kmax : ℝ)) := by positivity
  have hsq_lt :
      (α * Real.sqrt (Real.logb 2 (Kmax : ℝ))) ^ 2 <
        (16 * Real.logb 2 ((Nat.clog 2 N : ℝ) / (ε : ℝ))) ^ 2 :=
    pow_lt_pow_left₀ hgt hrhs_nonneg (by decide : 2 ≠ 0)
  linarith

end RepairedTheorem20

/-! ## Section 4: Repaired `Theorem 2` Lossless Condensers & Multiplicity-Code Extractor -/

section RepairedTheorem2AndExtractor

/-- **Repaired `KT22 Theorem 2` (Prime-Seed Exact Lossless Condenser, `[KT22-E3](a,d)`):**
For all `1 ≤ kmax ≤ n`, `0 < ε ≤ 1 / 2`, and `0 < α ≤ 1` satisfying
`16 * Real.logb 2 ((n : ℝ) / (ε : ℝ)) ≤ α * Real.sqrt (kmax : ℝ)`,
there exist a prime `q : Nat` (`[Fact q.Prime]`), derivative order `s : Nat`, and an explicit
prime-seed condenser `C_prime : (Fin n → Bool) → Fin q → Fin (q ^ (s + 2))` such that:
1. `(q : ℝ) ≤ (4 * (n : ℝ) * (kmax : ℝ) / (ε : ℝ)) ^ (1 + 1 / α)`,
2. `Real.logb 2 ((q ^ (s + 2) : Nat) : ℝ) ≤ Real.logb 2 (q : ℝ) + (1 + α) * (kmax : ℝ)`
   (achieving `log₂ M ≤ log₂ q + (1 + α) k_max` with zero additive slack over `Fin q`),
3. `IsVertexExpander C_prime (2 ^ kmax) ((1 - ε) * (q : ℚ))`, and
4. for every `k ≤ kmax` and every `X : Dist (Fin n → Bool)` with `HasMinEntropy X k`, there exists
   `Z : Dist (Fin (q ^ (s + 2)))` with `HasMaxProb Z ((1 : ℚ) / (((2 ^ k : Nat) : ℚ) * (q : ℚ)))`
   and `tvDist (condenseOutput C_prime X) Z ≤ ε`. -/
theorem kt22_theorem2_prime_seed_lossless_condenser {n kmax : Nat}
    (hk1 : 1 ≤ kmax) (hkn : kmax ≤ n)
    {ε : ℚ} (hε_pos : 0 < ε) (hε_half : ε ≤ (1 : ℚ) / 2)
    {α : ℝ} (hα_pos : 0 < α) (hα_one : α ≤ 1)
    (hthresh :
      16 * Real.logb 2 ((n : ℝ) / (ε : ℝ)) ≤ α * Real.sqrt (kmax : ℝ)) :
    ∃ (q s : Nat) (_hq : Fact q.Prime)
      (C_prime : (Fin n → Bool) → Fin q → Fin (q ^ (s + 2))),
      15 ≤ s + 2 ∧ s + 2 ≤ n ∧ n ≤ q ∧
      (q : ℝ) ≤ (4 * (n : ℝ) * (kmax : ℝ) / (ε : ℝ)) ^ (1 + 1 / α) ∧
      Real.logb 2 ((q ^ (s + 2) : Nat) : ℝ) ≤ Real.logb 2 (q : ℝ) + (1 + α) * (kmax : ℝ) ∧
      IsVertexExpander C_prime (2 ^ kmax) ((1 - ε) * (q : ℚ)) ∧
      ∀ (k : Nat), k ≤ kmax →
        ∀ (X : NisanZuckermanExtractorCore.Dist (Fin n → Bool)), HasMinEntropy X k →
          ∃ Z : NisanZuckermanExtractorCore.Dist (Fin (q ^ (s + 2))),
            HasMaxProb Z ((1 : ℚ) / (((2 ^ k : Nat) : ℚ) * (q : ℚ))) ∧
            tvDist (condenseOutput C_prime X) Z ≤ ε := by
  classical
  have hK2 : 2 ≤ 2 ^ kmax := by
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ kmax := Nat.pow_le_pow_right (by decide) hk1
  have hKN : 2 ^ kmax ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hkn
  have hclog : Nat.clog 2 (2 ^ n) = n := Nat.clog_pow 2 n (by decide : 1 < 2)
  have hlogK : Real.logb 2 ((2 ^ kmax : Nat) : ℝ) = (kmax : ℝ) := by
    push_cast
    rw [logb_two_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hthresh' :
      16 * Real.logb 2 ((Nat.clog 2 (2 ^ n) : ℝ) / (ε : ℝ)) ≤
        α * Real.sqrt (Real.logb 2 ((2 ^ kmax : Nat) : ℝ)) := by
    rwa [hclog, hlogK]
  obtain ⟨q, s, hq_fact, Γ, hs15, hsn, hnq, hq_deg, hM_bound, hcap_K, _, hexp_Γ⟩ :=
    kt22_theorem20_repaired hK2 hKN hε_pos hε_half hα_pos hα_one hthresh'
  rw [hclog] at hsn hnq hq_deg
  rw [hlogK] at hq_deg
  have hq_prime : q.Prime := hq_fact.out
  have hq_pos : 0 < q := hq_prime.pos
  have : Nonempty (Fin q) := ⟨⟨0, hq_pos⟩⟩
  let eL : (Fin n → Bool) ≃ Fin (2 ^ n) :=
    Fintype.equivOfCardEq (by simp)
  let C_prime : (Fin n → Bool) → Fin q → Fin (q ^ (s + 2)) :=
    fun x d => Γ (eL x) d
  have hexp_C : IsVertexExpander C_prime (2 ^ kmax) ((1 - ε) * (q : ℚ)) :=
    isVertexExpander_embed hexp_Γ eL.toEmbedding (Equiv.refl _) (Equiv.refl _).toEmbedding
  have hlog_M :
      Real.logb 2 ((q ^ (s + 2) : Nat) : ℝ) ≤ Real.logb 2 (q : ℝ) + (1 + α) * (kmax : ℝ) := by
    have hq_real_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
    have hK_real_pos : (0 : ℝ) < ((2 ^ kmax : Nat) : ℝ) := by positivity
    calc
      Real.logb 2 ((q ^ (s + 2) : Nat) : ℝ)
          ≤ Real.logb 2 ((q : ℝ) * ((2 ^ kmax : Nat) : ℝ) ^ (1 + α)) :=
            logb_two_le_logb_two (by positivity) hM_bound
      _ = Real.logb 2 (q : ℝ) + Real.logb 2 (((2 ^ kmax : Nat) : ℝ) ^ (1 + α)) := by
            unfold Real.logb
            rw [Real.log_mul hq_real_pos.ne' (by positivity), add_div]
      _ = Real.logb 2 (q : ℝ) + (1 + α) * (kmax : ℝ) := by
            rw [logb_two_rpow hK_real_pos (1 + α), hlogK]
  refine ⟨q, s, hq_fact, C_prime, hs15, hsn, hnq, hq_deg, hlog_M, hexp_C, ?_⟩
  intro k hk X hX
  have hpow_le : 2 ^ k ≤ 2 ^ kmax := Nat.pow_le_pow_right (by decide) hk
  have hexp_k : IsVertexExpander C_prime (2 ^ k) ((1 - ε) * (Fintype.card (Fin q) : ℚ)) := by
    rw [Fintype.card_fin]
    exact hexp_C.mono_K hpow_le
  have hcap_k : 2 ^ k * Fintype.card (Fin q) ≤ Fintype.card (Fin (q ^ (s + 2))) := by
    rw [Fintype.card_fin, Fintype.card_fin]
    exact le_trans (Nat.mul_le_mul_right q hpow_le) hcap_K
  have hK_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hX_max : HasMaxProb X ((1 : ℚ) / ((2 ^ k : Nat) : ℚ)) := by
    simpa [HasMinEntropy] using hX
  obtain ⟨Z, hZmax, hZtv⟩ := expander_to_lossless_condenser hK_pos hcap_k hexp_k X hX_max
  rw [Fintype.card_fin] at hZmax
  exact ⟨Z, hZmax, hZtv⟩

/-- Power-of-2 seed restriction for bipartite vertex expanders (`[KT22-E3](d)`):
if `Γ : L → Fin q → R` is a `(K, (1 - ε / 2) * q)`-vertex expander and `2 ^ d ≤ q ≤ 2 * 2 ^ d`
with `0 ≤ ε`, then restricting the seed to `Fin (2 ^ d)` yields a `(K, (1 - ε) * 2 ^ d)`-vertex
expander. -/
theorem isVertexExpander_restrict_seed_pow2 {L R : Type} [DecidableEq L] [DecidableEq R]
    {q d K : Nat} {ε : ℚ} (h2d : 2 ^ d ≤ q) (hq2 : q ≤ 2 * 2 ^ d) (hε_nn : 0 ≤ ε)
    {Γ : L → Fin q → R}
    (hexp : IsVertexExpander Γ K ((1 - ε / 2) * (q : ℚ))) :
    IsVertexExpander (fun x (i : Fin (2 ^ d)) => Γ x (Fin.castLE h2d i)) K
      ((1 - ε) * ((2 ^ d : Nat) : ℚ)) := by
  intro S hSK
  let Γ' : L → Fin (2 ^ d) → R := fun x i => Γ x (Fin.castLE h2d i)
  let tailSeeds : Finset (Fin q) := Finset.univ.filter fun y : Fin q => 2 ^ d ≤ y.1
  let headSeeds : Finset (Fin q) := Finset.univ.filter fun y : Fin q => y.1 < 2 ^ d
  have hpart : headSeeds ∪ tailSeeds = Finset.univ := by
    ext y
    simp only [headSeeds, tailSeeds, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    omega
  have hdisj : Disjoint headSeeds tailSeeds := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb hab
    simp only [headSeeds, tailSeeds, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    subst hab
    omega
  have hhead_card : headSeeds.card = 2 ^ d := by
    have hmap : (Finset.univ : Finset (Fin (2 ^ d))).map (Fin.castLEEmb h2d) = headSeeds := by
      ext y
      simp only [Finset.mem_map, Finset.mem_univ, true_and, headSeeds, Finset.mem_filter]
      constructor
      · rintro ⟨i, rfl⟩
        exact i.isLt
      · intro hy
        exact ⟨⟨y.1, hy⟩, by ext; rfl⟩
    rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have htail_card : tailSeeds.card = q - 2 ^ d := by
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hpart, Finset.card_univ, Fintype.card_fin, hhead_card] at hsum
    omega
  have hsub :
      neighborSet Γ S ⊆
        neighborSet Γ' S ∪ S.biUnion (fun x => tailSeeds.image (Γ x)) := by
    intro r hr
    rw [mem_neighborSet_iff] at hr
    rcases hr with ⟨x, hx, y, rfl⟩
    rw [Finset.mem_union]
    by_cases hy : y.1 < 2 ^ d
    · left
      rw [mem_neighborSet_iff]
      refine ⟨x, hx, ⟨y.1, hy⟩, ?_⟩
      dsimp only [Γ']
      congr 1
    · right
      rw [Finset.mem_biUnion]
      refine ⟨x, hx, Finset.mem_image.mpr ⟨y, ?_, rfl⟩⟩
      simp only [tailSeeds, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  have hrem_card :
      (S.biUnion fun x => tailSeeds.image (Γ x)).card ≤ S.card * (q - 2 ^ d) := by
    calc
      (S.biUnion fun x => tailSeeds.image (Γ x)).card
          ≤ ∑ x ∈ S, (tailSeeds.image (Γ x)).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ S, (q - 2 ^ d) := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [← htail_card]
            exact Finset.card_image_le
      _ = S.card * (q - 2 ^ d) := by simp
  have hnat_bound :
      (neighborSet Γ S).card ≤ (neighborSet Γ' S).card + S.card * (q - 2 ^ d) := by
    calc
      (neighborSet Γ S).card
          ≤ (neighborSet Γ' S ∪ S.biUnion (fun x => tailSeeds.image (Γ x))).card :=
            Finset.card_le_card hsub
      _ ≤ (neighborSet Γ' S).card + (S.biUnion (fun x => tailSeeds.image (Γ x))).card :=
            Finset.card_union_le _ _
      _ ≤ (neighborSet Γ' S).card + S.card * (q - 2 ^ d) :=
            Nat.add_le_add_left hrem_card _
  have hrat_nat :
      ((neighborSet Γ S).card : ℚ) ≤
        ((neighborSet Γ' S).card : ℚ) + (S.card : ℚ) * ((q : ℚ) - ((2 ^ d : Nat) : ℚ)) := by
    have hcast :
        ((neighborSet Γ S).card : ℚ) ≤
          (((neighborSet Γ' S).card + S.card * (q - 2 ^ d) : Nat) : ℚ) := by
      exact_mod_cast hnat_bound
    push_cast at hcast
    rwa [Nat.cast_sub h2d] at hcast
  have hmain := hexp S hSK
  have hq2_rat : (q : ℚ) ≤ 2 * ((2 ^ d : Nat) : ℚ) := by exact_mod_cast hq2
  have hS_nn : (0 : ℚ) ≤ (S.card : ℚ) := Nat.cast_nonneg _
  have heps_mul :
      (ε / 2) * (q : ℚ) * (S.card : ℚ) ≤ ε * ((2 ^ d : Nat) : ℚ) * (S.card : ℚ) := by
    have h1 : (ε / 2) * (q : ℚ) ≤ ε * ((2 ^ d : Nat) : ℚ) := by nlinarith
    exact mul_le_mul_of_nonneg_right h1 hS_nn
  change (1 - ε) * ((2 ^ d : Nat) : ℚ) * (S.card : ℚ) ≤ ((neighborSet Γ' S).card : ℚ)
  linarith

/-- **Repaired `KT22 Theorem 2` (Binary-Seed Lossless Condenser, `[KT22-E3](a,d)`):**
For all `1 ≤ kmax ≤ n`, `0 < ε ≤ 1`, and `0 < α ≤ 1` satisfying
`16 * Real.logb 2 (2 * (n : ℝ) / (ε : ℝ)) ≤ α * Real.sqrt (kmax : ℝ)`,
there exist seed length `d : Nat`, output length `m : Nat`, and an explicit binary-seed
multiplicity-code lossless condenser `C_bin : (Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)`
such that:
1. `1 ≤ d` and `kmax + d ≤ m`,
2. `((2 ^ d : Nat) : ℝ) ≤ (8 * (n : ℝ) * (kmax : ℝ) / (ε : ℝ)) ^ (1 + 1 / α)`,
3. `(m : ℝ) ≤ (d : ℝ) + 2 + (1 + α) * (kmax : ℝ)` (`[KT22-E3](d)` binary-seed length bound), and
4. for every `k ≤ kmax`, `IsCondenser C_bin k (k + d) ε`. -/
theorem kt22_theorem2_binary_seed_lossless_condenser {n kmax : Nat}
    (hk1 : 1 ≤ kmax) (hkn : kmax ≤ n)
    {ε : ℚ} (hε_pos : 0 < ε) (hε_one : ε ≤ 1)
    {α : ℝ} (hα_pos : 0 < α) (hα_one : α ≤ 1)
    (hthresh :
      16 * Real.logb 2 (2 * (n : ℝ) / (ε : ℝ)) ≤ α * Real.sqrt (kmax : ℝ)) :
    ∃ (d m : Nat)
      (C_bin : (Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)),
      1 ≤ d ∧ kmax + d ≤ m ∧
      ((2 ^ d : Nat) : ℝ) ≤ (8 * (n : ℝ) * (kmax : ℝ) / (ε : ℝ)) ^ (1 + 1 / α) ∧
      (m : ℝ) ≤ (d : ℝ) + 2 + (1 + α) * (kmax : ℝ) ∧
      ∀ k : Nat, k ≤ kmax → IsCondenser C_bin k (k + d) ε := by
  classical
  let ε' : ℚ := ε / 2
  have hε'_pos : 0 < ε' := by dsimp only [ε']; linarith
  have hε'_half : ε' ≤ (1 : ℚ) / 2 := by dsimp only [ε']; linarith
  have hdiv_eq : (n : ℝ) / (ε' : ℝ) = 2 * (n : ℝ) / (ε : ℝ) := by
    dsimp only [ε']
    push_cast
    have hε_ne : (ε : ℝ) ≠ 0 := by exact_mod_cast hε_pos.ne'
    field_simp [hε_ne]
  have hthresh' :
      16 * Real.logb 2 ((n : ℝ) / (ε' : ℝ)) ≤ α * Real.sqrt (kmax : ℝ) := by
    rwa [hdiv_eq]
  have hK2 : 2 ≤ 2 ^ kmax := by
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ kmax := Nat.pow_le_pow_right (by decide) hk1
  have hKN : 2 ^ kmax ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hkn
  have hclog_n : Nat.clog 2 (2 ^ n) = n := Nat.clog_pow 2 n (by decide : 1 < 2)
  have hlogK : Real.logb 2 ((2 ^ kmax : Nat) : ℝ) = (kmax : ℝ) := by
    push_cast
    rw [logb_two_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  obtain ⟨q, s, hq_fact, Γ, _, _, _, hq_deg, hM_bound, hcap_K, _, hexp_Γ⟩ :=
    kt22_theorem20_repaired hK2 hKN hε'_pos hε'_half hα_pos hα_one
      (by rwa [hclog_n, hlogK])
  rw [hclog_n, hlogK] at hq_deg
  have hq_prime : q.Prime := hq_fact.out
  let d : Nat := Nat.log 2 q
  have hd1 : 1 ≤ d := Nat.log_pos (by decide : 1 < 2) hq_prime.two_le
  have h2d_le_q : 2 ^ d ≤ q := Nat.pow_log_le_self 2 hq_prime.ne_zero
  have hq_lt_2d1 : q < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) q
  have hq_le_2_2d : q ≤ 2 * 2 ^ d := by
    have : 2 ^ (d + 1) = 2 * 2 ^ d := pow_succ' 2 d
    omega
  let M : Nat := q ^ (s + 2)
  let m : Nat := Nat.clog 2 M
  have hM_le_2m : M ≤ 2 ^ m := Nat.le_pow_clog (by decide : 1 < 2) M
  have hcap_bin : 2 ^ (kmax + d) ≤ 2 ^ m := by
    rw [pow_add]
    exact le_trans (Nat.mul_le_mul_left (2 ^ kmax) h2d_le_q) (le_trans hcap_K hM_le_2m)
  have hkmax_d_le_m : kmax + d ≤ m :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcap_bin
  have h2d_deg :
      ((2 ^ d : Nat) : ℝ) ≤ (8 * (n : ℝ) * (kmax : ℝ) / (ε : ℝ)) ^ (1 + 1 / α) := by
    have h2d_r : ((2 ^ d : Nat) : ℝ) ≤ (q : ℝ) := by exact_mod_cast h2d_le_q
    have h4_eq :
        4 * (n : ℝ) * (kmax : ℝ) / (ε' : ℝ) = 8 * (n : ℝ) * (kmax : ℝ) / (ε : ℝ) := by
      dsimp only [ε']
      push_cast
      have hε_ne : (ε : ℝ) ≠ 0 := by exact_mod_cast hε_pos.ne'
      field_simp [hε_ne]
      ring
    rw [← h4_eq]
    exact le_trans h2d_r hq_deg
  have hm_bound : (m : ℝ) ≤ (d : ℝ) + 2 + (1 + α) * (kmax : ℝ) := by
    by_cases hm0 : m = 0
    · rw [hm0]
      push_cast
      positivity
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hpow_lt_M : 2 ^ (m - 1) < M := by
        by_contra hge
        push Not at hge
        have hcle : m ≤ m - 1 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hge
        omega
      have hM_real_le :
          (M : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) + 1 + (1 + α) * (kmax : ℝ)) := by
        have hq_le_r : (q : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) + 1) := by
          have h1 : (q : ℝ) ≤ ((2 ^ (d + 1) : Nat) : ℝ) := by
            exact_mod_cast (le_of_lt hq_lt_2d1)
          have h2 : ((2 ^ (d + 1) : Nat) : ℝ) = (2 : ℝ) ^ ((d : ℝ) + 1) := by
            push_cast
            rw [← Real.rpow_natCast]
            push_cast
            rfl
          rwa [h2] at h1
        have hK_r : (((2 ^ kmax : Nat) : ℝ)) ^ (1 + α) = (2 : ℝ) ^ ((1 + α) * (kmax : ℝ)) := by
          have hbase : ((2 ^ kmax : Nat) : ℝ) = (2 : ℝ) ^ (kmax : ℝ) := by
            push_cast
            rw [← Real.rpow_natCast]
          rw [hbase, ← Real.rpow_mul (by norm_num), mul_comm]
        calc
          (M : ℝ) ≤ (q : ℝ) * (((2 ^ kmax : Nat) : ℝ)) ^ (1 + α) := hM_bound
          _ ≤ (2 : ℝ) ^ ((d : ℝ) + 1) * (2 : ℝ) ^ ((1 + α) * (kmax : ℝ)) := by
                rw [hK_r]
                exact mul_le_mul_of_nonneg_right hq_le_r (by positivity)
          _ = (2 : ℝ) ^ ((d : ℝ) + 1 + (1 + α) * (kmax : ℝ)) := by
                rw [← Real.rpow_add (by norm_num)]
      have h2m1_le :
          ((2 ^ (m - 1) : Nat) : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) + 1 + (1 + α) * (kmax : ℝ)) :=
        le_trans (by exact_mod_cast (le_of_lt hpow_lt_M)) hM_real_le
      have hlog_le := logb_two_le_logb_two (by positivity) h2m1_le
      have hlhs : Real.logb 2 ((2 ^ (m - 1) : Nat) : ℝ) = (m : ℝ) - 1 := by
        push_cast
        rw [logb_two_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_sub hm1,
          Nat.cast_one]
      have hrhs :
          Real.logb 2 ((2 : ℝ) ^ ((d : ℝ) + 1 + (1 + α) * (kmax : ℝ))) =
            (d : ℝ) + 1 + (1 + α) * (kmax : ℝ) := by
        rw [logb_two_rpow (by norm_num), Real.logb_self_eq_one (by norm_num), mul_one]
      rw [hlhs, hrhs] at hlog_le
      linarith
  have hexp_sub :
      IsVertexExpander (fun x (i : Fin (2 ^ d)) => Γ x (Fin.castLE h2d_le_q i)) (2 ^ kmax)
        ((1 - ε) * ((2 ^ d : Nat) : ℚ)) :=
    isVertexExpander_restrict_seed_pow2 h2d_le_q hq_le_2_2d (le_of_lt hε_pos) hexp_Γ
  let eL : (Fin n → Bool) ≃ Fin (2 ^ n) := Fintype.equivOfCardEq (by simp)
  let eD : (Fin d → Bool) ≃ Fin (2 ^ d) := Fintype.equivOfCardEq (by simp)
  let embR : Fin M ↪ (Fin m → Bool) :=
    (Fin.castLEEmb (by simpa using hM_le_2m : M ≤ Fintype.card (Fin m → Bool))).trans
      (Fintype.equivFin (Fin m → Bool)).symm.toEmbedding
  let C_bin : (Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool) :=
    fun x s => embR (Γ (eL x) (Fin.castLE h2d_le_q (eD s)))
  have hexp_bin :
      IsVertexExpander C_bin (2 ^ kmax) ((1 - ε) * (Fintype.card (Fin d → Bool) : ℚ)) := by
    have hcard_d : (Fintype.card (Fin d → Bool) : ℚ) = ((2 ^ d : Nat) : ℚ) := by simp
    rw [hcard_d]
    exact isVertexExpander_embed hexp_sub eL.toEmbedding eD embR
  refine ⟨d, m, C_bin, hd1, hkmax_d_le_m, h2d_deg, hm_bound, ?_⟩
  intro k hk X hX
  have hpow_le : 2 ^ k ≤ 2 ^ kmax := Nat.pow_le_pow_right (by decide) hk
  have hexp_k : IsVertexExpander C_bin (2 ^ k) ((1 - ε) * (Fintype.card (Fin d → Bool) : ℚ)) :=
    hexp_bin.mono_K hpow_le
  have hcap_k : 2 ^ k * Fintype.card (Fin d → Bool) ≤ Fintype.card (Fin m → Bool) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (le_trans (Nat.add_le_add_right hk d) hkmax_d_le_m)
  have hK_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hX_max : HasMaxProb X ((1 : ℚ) / ((2 ^ k : Nat) : ℚ)) := by
    simpa [HasMinEntropy] using hX
  obtain ⟨Z, hZmax, hZtv⟩ := expander_to_lossless_condenser hK_pos hcap_k hexp_k X hX_max
  refine ⟨Z, ?_, hZtv⟩
  unfold HasMinEntropy
  have hdenom : (((2 ^ k : Nat) : ℚ) * (Fintype.card (Fin d → Bool) : ℚ)) = (2 : ℚ) ^ (k + d) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rw [pow_add]
  rwa [hdenom] at hZmax

/-- **Explicit Multiplicity-Code Randomness Extractor (`kt22_multiplicity_code_extractor`):**
Composing the binary-seed multiplicity-code lossless condenser of `Theorem 2`
(`kt22_theorem2_binary_seed_lossless_condenser`) with the Toeplitz Leftover Hash Lemma
(`GUV09CondenserAndExtractorTheorem.toeplitzLHL_isStrongExtractor`) via
`GUV09CondenserAndExtractorTheorem.condenser_comp_extractor` yields an explicit single-step
multiplicity-code randomness extractor
`Ext_KT : (Fin n → Bool) → (Fin (d + (m + 2 * outLen)) → Bool) → (Fin outLen → Bool)`
requiring zero irreducible polynomial `E` and shrinking the condensed bit-length to
`m ≤ d + 2 + (1 + α) k_max` (improving GUV's `2 d + (1 + α) k_max`). -/
theorem kt22_multiplicity_code_extractor {n kmax outLen t : Nat}
    (hk1 : 1 ≤ kmax) (hkn : kmax ≤ n)
    {ε : ℚ} (hε_pos : 0 < ε) (hε_one : ε ≤ 1)
    {α : ℝ} (hα_pos : 0 < α) (hα_one : α ≤ 1)
    (hthresh :
      16 * Real.logb 2 (2 * (n : ℝ) / (ε : ℝ)) ≤ α * Real.sqrt (kmax : ℝ)) :
    ∃ (d m : Nat)
      (C_bin : (Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool))
      (Ext_KT : (Fin n → Bool) → (Fin (d + (m + 2 * outLen)) → Bool) → (Fin outLen → Bool)),
      1 ≤ d ∧ kmax + d ≤ m ∧
      ((2 ^ d : Nat) : ℝ) ≤ (8 * (n : ℝ) * (kmax : ℝ) / (ε : ℝ)) ^ (1 + 1 / α) ∧
      (m : ℝ) ≤ (d : ℝ) + 2 + (1 + α) * (kmax : ℝ) ∧
      (∀ k : Nat, k ≤ kmax → IsCondenser C_bin k (k + d) ε) ∧
      (∀ k : Nat, k ≤ kmax → outLen + 2 * t ≤ k + d →
        IsExtractor Ext_KT k (ε + (1 : ℚ) / (2 : ℚ) ^ (t + 1))) := by
  classical
  obtain ⟨d, m, C_bin, hd1, hkdm, h2d_deg, hm_bound, hC⟩ :=
    kt22_theorem2_binary_seed_lossless_condenser hk1 hkn hε_pos hε_one hα_pos hα_one hthresh
  let eSeed : (Fin (d + (m + 2 * outLen)) → Bool) ≃
      ((Fin d → Bool) × ((Fin (outLen + m) → Bool) × (Fin outLen → Bool))) :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [← pow_add, ← pow_add]
      congr 1
      omega)
  let Ext_KT : (Fin n → Bool) → (Fin (d + (m + 2 * outLen)) → Bool) → (Fin outLen → Bool) :=
    fun x s => compExt C_bin (fun z s₂ => toeplitzHash (m := outLen) (n := m) s₂ z) x (eSeed s)
  refine ⟨d, m, C_bin, Ext_KT, hd1, hkdm, h2d_deg, hm_bound, hC, ?_⟩
  intro k hk hout
  have hCk : IsCondenser C_bin k (k + d) ε := hC k hk
  have hLHL : IsExtractor
      (fun (z : Fin m → Bool)
           (s₂ : (Fin (outLen + m) → Bool) × (Fin outLen → Bool)) =>
        toeplitzHash (m := outLen) (n := m) s₂ z)
      (k + d) ((1 : ℚ) / (2 : ℚ) ^ (t + 1)) :=
    (toeplitzLHL_isStrongExtractor (inLen := m) (outLen := outLen) hout).toExtractor
  have hComp := condenser_comp_extractor hCk hLHL
  exact hComp.transport (Equiv.refl _) eSeed (Equiv.refl _)

end RepairedTheorem2AndExtractor

end PNP.KT22UnbalancedExpanderCondenserTheorem
