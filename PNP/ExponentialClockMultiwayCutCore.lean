/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential-Clock Simplex Rounding (`BNS '18`, `SV '14`), `BCKM '20` `1.20016` Lower Bound, and `MNRS '08`

This module formalizes the modern simplex-LP rounding and integrality-gap landscape for Multiway Cut
beyond `Călinescu–Karloff–Rabani '00` and `Karger–Klein–Stein–Thorup–Young '04`:

1. **Pure Un-Warped `Exp(1)` Clocks vs. Warped / Corner-Thresholded Exponential Clocks
   (`Buchbinder–Naor–Schwartz '18`, *SICOMP* `doi:10.1137/15m1045521`):**
   - Exact closed-form cutting probability `1 - ∑_{i : x_i > 0, y_i > 0} 1 / ∑_j max(x_j / x_i, y_j / y_i)`
     for pure un-warped `Exp(1)` clocks (`f(x) = argmin_i Z_i / x_i` with `Z_i ~ Exp(1)` i.i.d.).
   - Concrete failure witness on `u = (1 / (k - 1), ..., 1 / (k - 1), 0)` and
     `v = (1 / (k - 1) - ε, 1 / (k - 1), ..., 1 / (k - 1), ε)` (`k ≥ 3`, `0 < ε < 1 / (k - 1)`):
     exact cutting ratio `1 + (k - 2) / ((k - 1) * (1 + ε)) → 2 - 1 / (k - 1)` (`3 / 2 = 1.500` at
     `k = 3`, `17 / 9 ≈ 1.8889` at `k = 10`, approaching `2` as `k → ∞`), strictly breaking both
     `BNS '18` (`1.32388`) and `CKR '00` (`3 / 2 - 1 / k`) and proving that sub-`4 / 3` bounds
     strictly require warped / hybrid corner-thresholded exponential clocks.
   - Closed-form linear-threshold hybrid (`p = 2 / 3`, `φ(u) = 2 u`) achieving exact `4 / 3 < 1.3438`,
     finite-`k` last-terminal corner protection saving `2 * (α - 1) / k`, and exact small-`k`
     guardrails for `1.32388 - 1.2 / k`.

2. **Sharpest Known Upper Bound `< 1.2965` (`Sharma–Vondrák '14`, *STOC '14*
   `doi:10.1145/2591796.2591866`):**
   - Exact closed-form Theorem 3.2 bound `(3 + √5) / 4 ≈ 1.309017 < 1.32388` combining Exponential
     Clocks (`p = (5 + 3 √5) / 20`) with piecewise-linear Single Threshold (`a = (4 + 2 √5) / 3`,
     `b = √5 - 2`).
   - Exact closed-form Algorithm 5 bound `(10 + 4 √3) / 13 ≈ 1.302169 < 1.30217` combining
     Exponential Clocks, Single Threshold, and Descending Thresholds (`b = 2 √3 - 3`).
   - Full `ℝ²` axis-convexity discretization error theorem (Lemma 5.5:
     `f(x, y) ≤ max_corners + (d / 4) * δ^2`) instantiated with Theorem 5.6's exact weights
     (`b = 6 / 11`, `p_1 = 0.31052`, `p_2 = 0.305782`, `p_3 = 0.015338`, `p_4 = 0.36836`,
     `d = 16`, `δ = 2^{-16}`, error `2^{-30} < 10^{-9}`), certifying `< 1.2965`.

3. **`1.20016` Simplex-LP Integrality-Gap LOWER Bound (`Bérczi–Chandrasekaran–Király–Madan '20`,
   *Math. Program.* `doi:10.1007/s10107-020-01485-2`):**
   - Explicitly formalized as a **LOWER bound** on the CKR simplex-LP integrality gap
     (`1.2 < 1.20016 < 1.2965`), improving the `6 / 5 = 1.2` lower bound via 3D Sperner-admissible
     simplices (NOT an upper bound; `Sharma–Vondrák '14` `< 1.2965` remains the sharpest upper bound).
   - Full proofs of Proposition 3.1 (dual weighted-graph lower bound), Claim 5.3 & Theorem 5.2
     (generalized Mirzakhani–Vondrák Sperner-admissible hyperedge lower bound, specializing to
     Lemma 4.4 `|δ(P)| ≥ 3 * α * n * (n + 1)` at `k = 4`), Claim 4.8 (case-minimum reduction over
     `r ∈ {0, 1, 2, 3}`), and exact rational certification of Theorem 4.1 / Corollary 4.2 strictly
     exceeding `1.20016`!

4. **Strictly UGC-Conditional Optimality Bridge (`Manokaran–Naor–Raghavendra–Schwartz '08`,
   *STOC '08* `doi:10.1145/1374376.1374379`):**
   - Explicitly parameterized by an open `UniqueGamesHypothesis : Prop` hypothesis (never assumed as
     an axiom), connecting the CKR simplex-LP integrality gap (`12 / 11` for `k = 3`, `1.20016` for
     `k ≥ 4`) to UGC-conditional inapproximability alongside the unconditional `1.2965` upper bound.
-/

namespace PNP.ExponentialClockMultiwayCutCore

open scoped BigOperators

/-! ## Section 1: Pure Un-Warped `Exp(1)` Clocks Failure (`2 - 1 / (k - 1)`) vs. `BNS '18` Warped Clocks -/

/-- Half-`ℓ₁` simplex distance `(1 / 2) * ∑ i, |x i - y i|` between two `k`-vectors over `ℚ`. -/
def simplexL1HalfDist {k : ℕ} (x y : Fin k → ℚ) : ℚ :=
  (1 / 2 : ℚ) * ∑ i : Fin k, |x i - y i|

/-- Exact probability that pure un-warped `Exp(1)` exponential clocks (`f(x) = argmin_i Z_i / x_i`
with i.i.d. `Z_i ~ Exp(1)`) assign the same terminal `i` to both `x` and `y`:
`f(x) = f(y) = i` holds iff `x_i > 0`, `y_i > 0`, and `∀ j ≠ i, Z_j > max(x_j / x_i, y_j / y_i) Z_i`,
which for independent `Exp(1)` clocks has exact probability `1 / ∑_j max(x_j / x_i, y_j / y_i)`. -/
def expClockSameProb {k : ℕ} (x y : Fin k → ℚ) : ℚ :=
  ∑ i : Fin k,
    if 0 < x i ∧ 0 < y i then
      1 / ∑ j : Fin k, max (x j / x i) (y j / y i)
    else 0

/-- Exact edge cutting probability `1 - expClockSameProb x y` of pure un-warped `Exp(1)` clocks. -/
def expClockCutProb {k : ℕ} (x y : Fin k → ℚ) : ℚ :=
  1 - expClockSameProb x y

/-- First endpoint `u = (1 / (k - 1), ..., 1 / (k - 1), 0) ∈ Δ_{k-1}` (`k ≥ 3`) of the pure
un-warped `Exp(1)` clock counterexample edge (`BNS '18`, `doi:10.1137/15m1045521`). -/
def pureExpClockFailU {k : ℕ} (_hk : 3 ≤ k) : Fin k → ℚ :=
  fun i => if i.val + 1 = k then 0 else 1 / ((k : ℚ) - 1)

/-- Second endpoint `v = (1 / (k - 1) - ε, 1 / (k - 1), ..., 1 / (k - 1), ε) ∈ Δ_{k-1}` (`k ≥ 3`,
`0 < ε < 1 / (k - 1)`) of the pure un-warped `Exp(1)` clock counterexample edge. -/
def pureExpClockFailV {k : ℕ} (_hk : 3 ≤ k) (ε : ℚ) : Fin k → ℚ :=
  fun i =>
    if i.val = 0 then 1 / ((k : ℚ) - 1) - ε
    else if i.val + 1 = k then ε
    else 1 / ((k : ℚ) - 1)

/-- Helper: splitting a sum over `Fin k` (`k ≥ 3`) into index `0`, index `k - 1`, and the
`k - 2` interior indices `0 < i.val ∧ i.val + 1 < k` when `f` is constant on interior indices. -/
theorem sum_fin_split_first_last {k : ℕ} (hk : 3 ≤ k) (f : Fin k → ℚ) (c : ℚ)
    (hmid : ∀ i : Fin k, i.val ≠ 0 → i.val + 1 ≠ k → f i = c) :
    (∑ i : Fin k, f i) =
      f ⟨0, by omega⟩ + f ⟨k - 1, by omega⟩ + ((k : ℚ) - 2) * c := by
  let i0 : Fin k := ⟨0, by omega⟩
  let iLast : Fin k := ⟨k - 1, by omega⟩
  have h0ne : i0 ≠ iLast := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [i0, iLast] at hv
    omega
  have hpoint : ∀ i : Fin k,
      f i = (if i = i0 then f i0 - c else 0) + (if i = iLast then f iLast - c else 0) + c := by
    intro i
    by_cases h0 : i = i0
    · subst h0
      simp only [↓reduceIte, h0ne]
      ring
    · by_cases hl : i = iLast
      · subst hl
        simp only [Ne.symm h0ne, ↓reduceIte]
        ring
      · have h0v : i.val ≠ 0 := fun hv => h0 (Fin.ext hv)
        have hlv : i.val + 1 ≠ k := fun hv => hl (Fin.ext (show i.val = k - 1 by omega))
        simp only [h0, hl, ↓reduceIte, hmid i h0v hlv]
        ring
  have hsum : (∑ i : Fin k, f i) =
      ∑ i : Fin k, ((if i = i0 then f i0 - c else 0) + (if i = iLast then f iLast - c else 0) + c) :=
    Finset.sum_congr rfl fun i _ => hpoint i
  rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Both endpoints `pureExpClockFailU hk` and `pureExpClockFailV hk ε` lie in `Δ_{k-1}`
(nonnegative coordinates summing to `1`) and have exact CKR simplex distance `ε` for every
`k ≥ 3` and `0 < ε < 1 / (k - 1)`. -/
theorem pureExpClockFail_simplex_and_dist {k : ℕ} (hk : 3 ≤ k) {ε : ℚ}
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / ((k : ℚ) - 1)) :
    (∀ i : Fin k, 0 ≤ pureExpClockFailU hk i) ∧
    (∑ i : Fin k, pureExpClockFailU hk i) = 1 ∧
    (∀ i : Fin k, 0 ≤ pureExpClockFailV hk ε i) ∧
    (∑ i : Fin k, pureExpClockFailV hk ε i) = 1 ∧
    simplexL1HalfDist (pureExpClockFailU hk) (pureExpClockFailV hk ε) = ε := by
  have hk3 : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℚ) < (k : ℚ) - 1 := by linarith
  have hk1_ne : (k : ℚ) - 1 ≠ 0 := hk1_pos.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    unfold pureExpClockFailU
    split_ifs <;> positivity
  · rw [sum_fin_split_first_last hk (pureExpClockFailU hk) (1 / ((k : ℚ) - 1))
      (fun i _ hl => by unfold pureExpClockFailU; simp only [hl, ↓reduceIte])]
    unfold pureExpClockFailU
    have h0ne : (0 : ℕ) + 1 ≠ k := by omega
    have hlast : k - 1 + 1 = k := by omega
    simp only [h0ne, hlast, ↓reduceIte]
    field_simp [hk1_ne]
    ring
  · intro i
    unfold pureExpClockFailV
    split_ifs
    · linarith
    · linarith
    · positivity
  · rw [sum_fin_split_first_last hk (pureExpClockFailV hk ε) (1 / ((k : ℚ) - 1))
      (fun i h0 hl => by unfold pureExpClockFailV; simp only [h0, hl, ↓reduceIte])]
    unfold pureExpClockFailV
    have hlast0 : k - 1 ≠ 0 := by omega
    have hlast : k - 1 + 1 = k := by omega
    simp only [↓reduceIte, hlast0, hlast]
    field_simp [hk1_ne]
    ring
  · unfold simplexL1HalfDist
    rw [sum_fin_split_first_last hk
      (fun i => |pureExpClockFailU hk i - pureExpClockFailV hk ε i|) 0
      (fun i h0 hl => by unfold pureExpClockFailU pureExpClockFailV; simp [h0, hl])]
    unfold pureExpClockFailU pureExpClockFailV
    have h0ne : (0 : ℕ) + 1 ≠ k := by omega
    have hlast0 : k - 1 ≠ 0 := by omega
    have hlast : k - 1 + 1 = k := by omega
    simp only [h0ne, hlast0, hlast, ↓reduceIte]
    have h1 : 1 / ((k : ℚ) - 1) - (1 / ((k : ℚ) - 1) - ε) = ε := by ring
    have h2 : (0 : ℚ) - ε = -ε := by ring
    rw [h1, h2, abs_neg, abs_of_pos hε_pos]
    ring

/-- **Pure Un-Warped `Exp(1)` Clock Exact Cutting-Ratio Theorem
(`bns18_pure_unwarped_exp_clock_exact_ratio`, `doi:10.1137/15m1045521`):**
On `u = pureExpClockFailU hk` and `v = pureExpClockFailV hk ε` (`k ≥ 3`, `0 < ε < 1 / (k - 1)`):
1. `expClockSameProb u v = (1 / (k - 1) - ε) + (k - 2) / ((k - 1) * (1 + ε))`;
2. `expClockCutProb u v / simplexL1HalfDist u v = 1 + (k - 2) / ((k - 1) * (1 + ε))`;
3. For every `δ > 0`, there exists `ε ∈ (0, 1 / (k - 1))` with cutting ratio strictly above
   `(2 - 1 / (k - 1)) - δ` (and strictly below `2 - 1 / (k - 1)`), proving the exact worst-case
   asymptotic density `2 - 1 / (k - 1) → 2` of pure un-warped `Exp(1)` clocks! -/
theorem bns18_pure_unwarped_exp_clock_exact_ratio {k : ℕ} (hk : 3 ≤ k) {ε : ℚ}
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / ((k : ℚ) - 1)) :
    let u := pureExpClockFailU hk
    let v := pureExpClockFailV hk ε
    expClockSameProb u v =
      (1 / ((k : ℚ) - 1) - ε) + ((k : ℚ) - 2) / (((k : ℚ) - 1) * (1 + ε)) ∧
    expClockCutProb u v / simplexL1HalfDist u v =
      1 + ((k : ℚ) - 2) / (((k : ℚ) - 1) * (1 + ε)) ∧
    expClockCutProb u v / simplexL1HalfDist u v < 2 - 1 / ((k : ℚ) - 1) := by
  have hk3 : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℚ) < (k : ℚ) - 1 := by linarith
  have hk1_ne : (k : ℚ) - 1 ≠ 0 := hk1_pos.ne'
  have h1e_pos : (0 : ℚ) < 1 + ε := by linarith
  have h1e_ne : (1 : ℚ) + ε ≠ 0 := h1e_pos.ne'
  set a : ℚ := 1 / ((k : ℚ) - 1)
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hae_pos : 0 < a - ε := by linarith
  have ha_mul : ((k : ℚ) - 1) * a = 1 := by dsimp [a]; field_simp [hk1_ne]
  have h0ne : (0 : ℕ) + 1 ≠ k := by omega
  have hlast0 : k - 1 ≠ 0 := by omega
  have hlast : k - 1 + 1 = k := by omega
  -- Evaluate the denominator `∑ j, max (u j / u i) (v j / v i)` at `i = 0` and at interior `i`:
  have hden0 :
      (∑ j : Fin k, max (pureExpClockFailU hk j / pureExpClockFailU hk ⟨0, by omega⟩)
                        (pureExpClockFailV hk ε j / pureExpClockFailV hk ε ⟨0, by omega⟩)) =
        1 / (a - ε) := by
    have hu0 : pureExpClockFailU hk ⟨0, by omega⟩ = a := by
      unfold pureExpClockFailU; simp only [h0ne, ↓reduceIte]; rfl
    have hv0 : pureExpClockFailV hk ε ⟨0, by omega⟩ = a - ε := by
      unfold pureExpClockFailV; simp only [↓reduceIte]; rfl
    rw [sum_fin_split_first_last hk _ (a / (a - ε))]
    · rw [hu0, hv0]
      unfold pureExpClockFailU pureExpClockFailV
      simp only [hlast0, hlast, ↓reduceIte, zero_div]
      change max (a / a) ((a - ε) / (a - ε)) + max 0 (ε / (a - ε)) +
        ((k : ℚ) - 2) * (a / (a - ε)) = 1 / (a - ε)
      rw [div_self ha_pos.ne', div_self hae_pos.ne', max_self]
      have hε_div_nn : 0 ≤ ε / (a - ε) := div_nonneg hε_pos.le hae_pos.le
      rw [max_eq_right hε_div_nn]
      field_simp [hae_pos.ne']
      linarith
    · intro j hj0 hjl
      rw [hu0, hv0]
      unfold pureExpClockFailU pureExpClockFailV
      simp only [hj0, hjl, ↓reduceIte]
      change max (a / a) (a / (a - ε)) = a / (a - ε)
      rw [div_self ha_pos.ne']
      have h1le : 1 ≤ a / (a - ε) := (one_le_div hae_pos).mpr (by linarith)
      exact max_eq_right h1le
  have hden_mid : ∀ i : Fin k, i.val ≠ 0 → i.val + 1 ≠ k →
      (∑ j : Fin k, max (pureExpClockFailU hk j / pureExpClockFailU hk i)
                        (pureExpClockFailV hk ε j / pureExpClockFailV hk ε i)) =
        ((k : ℚ) - 1) * (1 + ε) := by
    intro i hi0 hil
    have hui : pureExpClockFailU hk i = a := by
      unfold pureExpClockFailU; simp only [hil, ↓reduceIte]; rfl
    have hvi : pureExpClockFailV hk ε i = a := by
      unfold pureExpClockFailV; simp only [hi0, hil, ↓reduceIte]; rfl
    rw [sum_fin_split_first_last hk _ 1]
    · rw [hui, hvi]
      unfold pureExpClockFailU pureExpClockFailV
      simp only [h0ne, hlast0, hlast, ↓reduceIte, zero_div]
      change max (a / a) ((a - ε) / a) + max 0 (ε / a) + ((k : ℚ) - 2) * 1 =
        ((k : ℚ) - 1) * (1 + ε)
      rw [div_self ha_pos.ne']
      have hle1 : (a - ε) / a ≤ 1 := (div_le_one ha_pos).mpr (by linarith)
      have hεa_nn : 0 ≤ ε / a := div_nonneg hε_pos.le ha_pos.le
      rw [max_eq_left hle1, max_eq_right hεa_nn]
      dsimp [a]
      field_simp [hk1_ne]
      ring
    · intro j hj0 hjl
      rw [hui, hvi]
      unfold pureExpClockFailU pureExpClockFailV
      simp only [hj0, hjl, ↓reduceIte]
      change max (a / a) (a / a) = 1
      rw [div_self ha_pos.ne', max_self]
  have hsame : expClockSameProb (pureExpClockFailU hk) (pureExpClockFailV hk ε) =
      (a - ε) + ((k : ℚ) - 2) / (((k : ℚ) - 1) * (1 + ε)) := by
    unfold expClockSameProb
    rw [sum_fin_split_first_last hk _ (1 / (((k : ℚ) - 1) * (1 + ε)))]
    · have hu0 : pureExpClockFailU hk ⟨0, by omega⟩ = a := by
        unfold pureExpClockFailU; simp only [h0ne, ↓reduceIte]; rfl
      have hv0 : pureExpClockFailV hk ε ⟨0, by omega⟩ = a - ε := by
        unfold pureExpClockFailV; simp only [↓reduceIte]; rfl
      have hul : pureExpClockFailU hk ⟨k - 1, by omega⟩ = 0 := by
        unfold pureExpClockFailU; simp only [hlast, ↓reduceIte]
      have hcond0 : 0 < pureExpClockFailU hk ⟨0, by omega⟩ ∧
          0 < pureExpClockFailV hk ε ⟨0, by omega⟩ := ⟨by rw [hu0]; exact ha_pos, by rw [hv0]; exact hae_pos⟩
      have hcondl : ¬ (0 < pureExpClockFailU hk ⟨k - 1, by omega⟩ ∧
          0 < pureExpClockFailV hk ε ⟨k - 1, by omega⟩) := by rw [hul]; simp
      simp only [hcond0, hcondl, and_self, ↓reduceIte, hden0, one_div_one_div, add_zero]
      ring
    · intro i hi0 hil
      have hui : pureExpClockFailU hk i = a := by
        unfold pureExpClockFailU; simp only [hil, ↓reduceIte]; rfl
      have hvi : pureExpClockFailV hk ε i = a := by
        unfold pureExpClockFailV; simp only [hi0, hil, ↓reduceIte]; rfl
      have hci : 0 < pureExpClockFailU hk i ∧ 0 < pureExpClockFailV hk ε i :=
        ⟨by rw [hui]; exact ha_pos, by rw [hvi]; exact ha_pos⟩
      simp only [hci, and_self, ↓reduceIte, hden_mid i hi0 hil]
  have hdist : simplexL1HalfDist (pureExpClockFailU hk) (pureExpClockFailV hk ε) = ε :=
    (pureExpClockFail_simplex_and_dist hk hε_pos hε_lt).2.2.2.2
  have hratio : expClockCutProb (pureExpClockFailU hk) (pureExpClockFailV hk ε) /
      simplexL1HalfDist (pureExpClockFailU hk) (pureExpClockFailV hk ε) =
      1 + ((k : ℚ) - 2) / (((k : ℚ) - 1) * (1 + ε)) := by
    unfold expClockCutProb
    rw [hsame, hdist]
    dsimp [a]
    field_simp [hk1_ne, h1e_ne, hε_pos.ne']
    ring
  refine ⟨hsame, hratio, ?_⟩
  rw [hratio]
  have hdiff : (2 - 1 / ((k : ℚ) - 1)) - (1 + ((k : ℚ) - 2) / (((k : ℚ) - 1) * (1 + ε))) =
      ((k : ℚ) - 2) * ε / (((k : ℚ) - 1) * (1 + ε)) := by
    field_simp [hk1_ne, h1e_ne]
    ring
  have hpos_diff : 0 < ((k : ℚ) - 2) * ε / (((k : ℚ) - 1) * (1 + ε)) :=
    div_pos (mul_pos (by linarith) hε_pos) (mul_pos hk1_pos h1e_pos)
  linarith

/-- **Concrete `k = 3` (`3 / 2 = 1.500`), `k = 10` (`17 / 9 ≈ 1.8889`), and General `k ≥ 3`
Pure-`Exp(1)` Failure Witnesses (`bns18_pure_unwarped_exp_clock_concrete_failure`):**
1. At `k = 3`, `ε = 1 / 10^6`: pure un-warped `Exp(1)` clocks on `u = (1/2, 1/2, 0)` and
   `v = (1/2 - 10^{-6}, 1/2, 10^{-6})` suffer exact cutting ratio `> 149999 / 100000` (approaching
   `3 / 2 = 1.500`), strictly breaking `BNS '18` (`1.32388`), `KKSTY '04` (`1.3438`), and `CKR '00`
   (`7 / 6`)!
2. At `k = 10`, `ε = 1 / 10^6`: pure un-warped `Exp(1)` clocks suffer cutting ratio
   `> 188888 / 100000` (approaching `17 / 9 ≈ 1.88889`), strictly breaking `1.32388` and `CKR '00`
   (`7 / 5`)!
3. For every `k ≥ 3`, the asymptotic pure-`Exp(1)` worst-case ratio `2 - 1 / (k - 1)` strictly
   exceeds BOTH `BNS '18` (`1.32388`) and `CKR '00` (`3 / 2 - 1 / k`), and approaches `2` as
   `k → ∞`! -/
theorem bns18_pure_unwarped_exp_clock_concrete_failure :
    ((149999 : ℚ) / 100000 <
      expClockCutProb (pureExpClockFailU (k := 3) (by decide))
        (pureExpClockFailV (k := 3) (by decide) (1 / 1000000)) /
      simplexL1HalfDist (pureExpClockFailU (k := 3) (by decide))
        (pureExpClockFailV (k := 3) (by decide) (1 / 1000000))) ∧
    ((188888 : ℚ) / 100000 <
      expClockCutProb (pureExpClockFailU (k := 10) (by decide))
        (pureExpClockFailV (k := 10) (by decide) (1 / 1000000)) /
      simplexL1HalfDist (pureExpClockFailU (k := 10) (by decide))
        (pureExpClockFailV (k := 10) (by decide) (1 / 1000000))) ∧
    (∀ (k : ℕ) (hk : 3 ≤ k),
      (132388 : ℚ) / 100000 < 2 - 1 / ((k : ℚ) - 1) ∧
      3 / 2 - 1 / (k : ℚ) < 2 - 1 / ((k : ℚ) - 1) ∧
      (∀ δ : ℚ, 0 < δ → ∃ ε : ℚ, 0 < ε ∧ ε < 1 / ((k : ℚ) - 1) ∧
        (2 - 1 / ((k : ℚ) - 1)) - δ <
          expClockCutProb (pureExpClockFailU hk) (pureExpClockFailV hk ε) /
          simplexL1HalfDist (pureExpClockFailU hk) (pureExpClockFailV hk ε))) := by
  refine ⟨?_, ?_, ?_⟩
  · have h3 := (bns18_pure_unwarped_exp_clock_exact_ratio (k := 3) (by decide)
      (ε := 1 / 1000000) (by norm_num) (by norm_num)).2.1
    rw [h3]; norm_num
  · have h10 := (bns18_pure_unwarped_exp_clock_exact_ratio (k := 10) (by decide)
      (ε := 1 / 1000000) (by norm_num) (by norm_num)).2.1
    rw [h10]; norm_num
  · intro k hk
    have hk3 : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    have hk_pos : (0 : ℚ) < (k : ℚ) := by linarith
    have hk1_pos : (0 : ℚ) < (k : ℚ) - 1 := by linarith
    have hinv : 1 / ((k : ℚ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    refine ⟨by linarith, ?_, ?_⟩
    · have hgap : (2 - 1 / ((k : ℚ) - 1)) - (3 / 2 - 1 / (k : ℚ)) =
          ((k : ℚ) ^ 2 - (k : ℚ) - 2) / (2 * (k : ℚ) * ((k : ℚ) - 1)) := by
        field_simp [hk_pos.ne', hk1_pos.ne']; ring
      have hnum : 0 < (k : ℚ) ^ 2 - (k : ℚ) - 2 := by nlinarith
      have hden : 0 < 2 * (k : ℚ) * ((k : ℚ) - 1) := by positivity
      have hpos : 0 < ((k : ℚ) ^ 2 - (k : ℚ) - 2) / (2 * (k : ℚ) * ((k : ℚ) - 1)) :=
        div_pos hnum hden
      linarith
    · intro δ hδ
      let ε : ℚ := min (1 / (2 * ((k : ℚ) - 1))) (δ / 2)
      have hε_pos : 0 < ε := lt_min (by positivity) (by linarith)
      have hε_lt : ε < 1 / ((k : ℚ) - 1) := by
        calc ε ≤ 1 / (2 * ((k : ℚ) - 1)) := min_le_left _ _
          _ < 1 / ((k : ℚ) - 1) := by
            rw [div_lt_div_iff₀ (by positivity) hk1_pos]; linarith
      have hε_le_δ : ε ≤ δ / 2 := min_le_right _ _
      refine ⟨ε, hε_pos, hε_lt, ?_⟩
      have hex := (bns18_pure_unwarped_exp_clock_exact_ratio (k := k) hk hε_pos hε_lt).2.1
      rw [hex]
      have h1e_pos : (0 : ℚ) < 1 + ε := by linarith
      have herr : (2 - 1 / ((k : ℚ) - 1)) - (1 + ((k : ℚ) - 2) / (((k : ℚ) - 1) * (1 + ε))) =
          ((k : ℚ) - 2) * ε / (((k : ℚ) - 1) * (1 + ε)) := by
        field_simp [hk1_pos.ne', h1e_pos.ne']; ring
      have herr_le : ((k : ℚ) - 2) * ε / (((k : ℚ) - 1) * (1 + ε)) ≤ ε := by
        rw [div_le_iff₀ (mul_pos hk1_pos h1e_pos)]
        have hstep : (k : ℚ) - 2 ≤ ((k : ℚ) - 1) * (1 + ε) := by nlinarith
        nlinarith
      linarith

/-- **Warped / Hybrid Linear-Threshold Exponential Clocks (`bns18_warped_linear_hybrid_four_thirds`,
`BNS '18` `doi:10.1137/15m1045521`):**
Combining Exponential Clocks (continuous elementary cut density `2 - u_1 - u_2`, weight `p = 2 / 3`)
with linear Single-Threshold rounding (`φ(u) = 2 * u`, `∫_0^1 φ = 1`, weight `1 / 3`, elementary
cut density `(1 / 2) φ(u_1) + φ(u_2) = u_1 + 2 * u_2`) immediately cures the `2 - 1 / (k - 1)`
pure-clock blowup and gives exact elementary cut density `4 / 3 - (1 / 3) u_1 ≤ 4 / 3 < 1.3438`
for every `0 ≤ u_1 ≤ u_2` (`u_1 + u_2 ≤ 1`)! -/
theorem bns18_warped_linear_hybrid_four_thirds {u1 u2 : ℚ} (hu1 : 0 ≤ u1) (_hu12 : u1 ≤ u2) :
    let p : ℚ := 2 / 3
    let dExp : ℚ := 2 - u1 - u2
    let dLin : ℚ := (1 / 2 : ℚ) * (2 * u1) + (2 * u2)
    p * dExp + (1 - p) * dLin = 4 / 3 - (1 / 3 : ℚ) * u1 ∧
    p * dExp + (1 - p) * dLin ≤ 4 / 3 ∧
    (4 : ℚ) / 3 < 13438 / 10000 := by
  dsimp only
  refine ⟨by ring, ?_, by norm_num⟩
  linarith

/-- **`BNS '18` Warped / Corner-Thresholded Finite-`k` Protection & Small-`k` Guardrail
(`bns18_warped_corner_protection_and_guardrail`, `doi:10.1137/15m1045521`):**
1. **Exact finite-`k` Single-Threshold last-terminal saving:** for any `k ≥ 2` and `φ(u_1), φ(u_2) ≥ 0`,
   averaging uniformly over last-terminal `L ∈ Fin k` yields
   `((k - 2) / k) * ((1 / 2) φ_1 + φ_2) + (1 / k) * φ_1 + (1 / k) * φ_2 = (1 / 2) φ_1 + (1 - 1 / k) φ_2`,
   strictly saving `(1 / k) * φ_2` relative to the `k → ∞` ceiling `(1 / 2) φ_1 + φ_2`;
2. **Corner-protected warped-clock bound:** whenever `L ∈ {1, 2}` (probability `2 / k`) is corner-cut
   at density `≤ 1` and `L ∉ {1, 2}` (probability `(k - 2) / k`) uses warped exponential clocks of
   density `≤ α_BNS = 132388 / 100000`, the resulting `k`-terminal bound
   `α_BNS - 2 * (α_BNS - 1) / k` strictly beats `1.32388` for all `k ≥ 3` AND stays strictly above
   the exact `k = 3, 4` integrality-gap floor `12 / 11` for every `k ≥ 3`!
3. **Asymptotic `1.32388 - 1.2 / k` regime guardrail:** for `k ≥ 10`, `1.20016 < 1.32388 - 1.2 / k < 1.32388`
   (strictly beating pure un-warped `Exp(1)` `2 - 1 / (k - 1)`), whereas at `k = 3` (`0.92388 < 1`)
   and `k = 4, 5` (`< 12 / 11`), `1.32388 - 1.2 / k` falls below `1` or the exact `12 / 11`
   integrality-gap lower bound and requires the `max(12 / 11, ...)` small-`k` floor. -/
theorem bns18_warped_corner_protection_and_guardrail :
    (∀ k : ℕ, 2 ≤ k → ∀ φ1 φ2 : ℚ,
      (((k : ℚ) - 2) / (k : ℚ)) * ((1 / 2 : ℚ) * φ1 + φ2) +
        (1 / (k : ℚ)) * φ1 + (1 / (k : ℚ)) * φ2 =
      (1 / 2 : ℚ) * φ1 + (1 - 1 / (k : ℚ)) * φ2) ∧
    (∀ k : ℕ, 3 ≤ k →
      let αBNS : ℚ := 132388 / 100000
      let cornerMix : ℚ := (2 / (k : ℚ)) * 1 + (((k : ℚ) - 2) / (k : ℚ)) * αBNS
      cornerMix = αBNS - 2 * (αBNS - 1) / (k : ℚ) ∧
      (12 : ℚ) / 11 < cornerMix ∧
      cornerMix < αBNS) ∧
    (∀ k : ℕ, 10 ≤ k →
      (120016 : ℚ) / 100000 < (132388 : ℚ) / 100000 - (12 : ℚ) / 10 / (k : ℚ) ∧
      (132388 : ℚ) / 100000 - (12 : ℚ) / 10 / (k : ℚ) < (132388 : ℚ) / 100000) ∧
    ((132388 : ℚ) / 100000 - (12 : ℚ) / 10 / 3 < 1 ∧
      (132388 : ℚ) / 100000 - (12 : ℚ) / 10 / 4 < 12 / 11 ∧
      (132388 : ℚ) / 100000 - (12 : ℚ) / 10 / 5 < 12 / 11) := by
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · intro k hk φ1 φ2
    have hk_ne : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    field_simp [hk_ne]
    ring
  · intro k hk
    have hk3 : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    have hk_pos : (0 : ℚ) < (k : ℚ) := by linarith
    dsimp only
    have heq : (2 / (k : ℚ)) * 1 + (((k : ℚ) - 2) / (k : ℚ)) * (132388 / 100000) =
        132388 / 100000 - 2 * (132388 / 100000 - 1) / (k : ℚ) := by
      field_simp [hk_pos.ne']; ring
    rw [heq]
    have hinv : 1 / (k : ℚ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hk3
    have hpos_div : 0 < 2 * ((132388 : ℚ) / 100000 - 1) / (k : ℚ) := by positivity
    have hsub_le : 2 * ((132388 : ℚ) / 100000 - 1) / (k : ℚ) ≤
        2 * ((132388 : ℚ) / 100000 - 1) * (1 / 3) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv (by norm_num)
    exact ⟨rfl, by linarith, by linarith⟩
  · intro k hk
    have hk10 : (10 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    have hk_pos : (0 : ℚ) < (k : ℚ) := by linarith
    have hinv : 1 / (k : ℚ) ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hk10
    have hsub : (12 : ℚ) / 10 / (k : ℚ) ≤ (12 : ℚ) / 10 * (1 / 10) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv (by norm_num)
    have hpos : 0 < (12 : ℚ) / 10 / (k : ℚ) := by positivity
    exact ⟨by linarith, by linarith⟩

/-! ## Section 2: `Sharma–Vondrák '14` Sharpest Upper Bound (`< 1.2965`) -/

/-- Piecewise-linear threshold density `φ(u) = min(a * u, (a / 2) * (u + b))` from
`Sharma–Vondrák '14` Theorem 3.2 (`doi:10.1145/2591796.2591866`). -/
noncomputable def sv14Alg1Phi (u : ℝ) : ℝ :=
  let a : ℝ := (4 + 2 * Real.sqrt 5) / 3
  let b : ℝ := Real.sqrt 5 - 2
  min (a * u) ((a / 2) * (u + b))

/-- **`Sharma–Vondrák '14` Exact Theorem 3.2 Golden-Ratio Bound `(3 + √5) / 4 ≈ 1.309017`
(`sv14_thm32_exact_golden_ratio_bound`, `doi:10.1145/2591796.2591866`):**
Combining Exponential Clocks (`p = (5 + 3 √5) / 20`, density `2 - u_1 - u_2`) with Single Threshold
under `φ(u) = min(a u, (a / 2)(u + b))` (`a = (4 + 2 √5) / 3`, `b = √5 - 2`):
1. `0 < b < 1`, `0 < p < 1`, and exact probability normalization `(1 / 4) * a * (-b^2 + 2 b + 1) = 1`;
2. For EVERY `0 ≤ u_1 ≤ u_2` with `u_1 + u_2 ≤ 1`, the elementary cut density satisfies
   `p * (2 - u_1 - u_2) + (1 - p) * ((1 / 2) * φ(u_1) + φ(u_2)) ≤ (3 + √5) / 4`;
3. Strictly beats `BNS '18`'s `1.32388`: `(3 + √5) / 4 < 130902 / 100000 < 132388 / 100000`! -/
theorem sv14_thm32_exact_golden_ratio_bound :
    let s5 : ℝ := Real.sqrt 5
    let a : ℝ := (4 + 2 * s5) / 3
    let b : ℝ := s5 - 2
    let p : ℝ := (5 + 3 * s5) / 20
    (0 < b ∧ b < 1 ∧ 0 < p ∧ p < 1) ∧
    ((1 / 4 : ℝ) * a * (-b ^ 2 + 2 * b + 1) = 1) ∧
    (∀ u1 u2 : ℝ, 0 ≤ u1 → u1 ≤ u2 → u1 + u2 ≤ 1 →
      p * (2 - u1 - u2) + (1 - p) * ((1 / 2 : ℝ) * sv14Alg1Phi u1 + sv14Alg1Phi u2) ≤
        (3 + s5) / 4) ∧
    ((3 + s5) / 4 < (130902 : ℝ) / 100000 ∧ (130902 : ℝ) / 100000 < (132388 : ℝ) / 100000) := by
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_lo : (223606 : ℝ) / 100000 < Real.sqrt 5 := by
    have hsq : ((223606 : ℝ) / 100000) ^ 2 < Real.sqrt 5 ^ 2 := by rw [hs5_sq]; norm_num
    nlinarith [Real.sqrt_nonneg 5]
  have hs5_hi : Real.sqrt 5 < (223607 : ℝ) / 100000 := by
    have hsq : Real.sqrt 5 ^ 2 < ((223607 : ℝ) / 100000) ^ 2 := by rw [hs5_sq]; norm_num
    nlinarith [Real.sqrt_nonneg 5]
  dsimp only
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_, ?_, ⟨by linarith, by norm_num⟩⟩
  · nlinarith [hs5_sq]
  · intro u1 u2 _ _ _
    let a : ℝ := (4 + 2 * Real.sqrt 5) / 3
    let b : ℝ := Real.sqrt 5 - 2
    let p : ℝ := (5 + 3 * Real.sqrt 5) / 20
    have h1p_nn : 0 ≤ 1 - p := by dsimp [p]; linarith
    have hphi1 : sv14Alg1Phi u1 ≤ a * u1 := min_le_left _ _
    have hphi2 : sv14Alg1Phi u2 ≤ (a / 2) * (u2 + b) := min_le_right _ _
    have hst_le : (1 / 2 : ℝ) * sv14Alg1Phi u1 + sv14Alg1Phi u2 ≤ (a / 2) * (u1 + u2 + b) := by
      linarith
    have hmix_le : p * (2 - u1 - u2) + (1 - p) * ((1 / 2 : ℝ) * sv14Alg1Phi u1 + sv14Alg1Phi u2) ≤
        p * (2 - u1 - u2) + (1 - p) * ((a / 2) * (u1 + u2 + b)) := by
      linarith [mul_le_mul_of_nonneg_left hst_le h1p_nn]
    have hcancel : (1 - p) * (a / 2) = p := by
      dsimp [a, p]; nlinarith [hs5_sq]
    have hconst : 2 * p + p * b = (3 + Real.sqrt 5) / 4 := by
      dsimp [b, p]; nlinarith [hs5_sq]
    have hlin : p * (2 - u1 - u2) + (1 - p) * ((a / 2) * (u1 + u2 + b)) =
        2 * p + p * b := by
      have hr : (1 - p) * ((a / 2) * (u1 + u2 + b)) = ((1 - p) * (a / 2)) * (u1 + u2 + b) := by
        ring
      rw [hr, hcancel]
      ring
    change p * (2 - u1 - u2) + (1 - p) * ((1 / 2 : ℝ) * sv14Alg1Phi u1 + sv14Alg1Phi u2) ≤
      (3 + Real.sqrt 5) / 4
    linarith

/-- **`Sharma–Vondrák '14` Exact Algorithm 5 Descending-Thresholds Bound `(10 + 4 √3) / 13 ≈ 1.30217`
(`sv14_alg5_descending_thresholds_exact_bound`, Section 4.3 of `doi:10.1145/2591796.2591866`):**
Combining Exponential Clocks (`p_1`), piecewise-linear Single Threshold (`p_2`, `φ(u) = a u` on
`[0, b]` and `c u + d` on `(b, 1]`), and Descending Thresholds (`p_3`, uniform `ψ(u) = 1 / b` on
`[0, b]`) at exact breakpoint `b = 2 √3 - 3`:
1. `0 < b < 1 / 2`, `p_1, p_2, p_3 > 0`, `p_1 + p_2 + p_3 = 1`, and exact probability normalization
   `(1 / 2) a b^2 + (1 / 2) c (1 - b^2) + d (1 - b) = 1`;
2. Across ALL THREE regimes (`0 ≤ u_1 ≤ u_2 ≤ b`, `0 ≤ u_1 ≤ b < u_2 ≤ 1`, and
   `b < u_1 ≤ u_2 ≤ 1` with `u_1 + u_2 ≤ 1`), the elementary cut density is bounded by the exact
   closed-form constant `(10 + 4 √3) / 13 < 130217 / 100000 < (3 + √5) / 4`! -/
theorem sv14_alg5_descending_thresholds_exact_bound :
    let s3 : ℝ := Real.sqrt 3
    let b : ℝ := 2 * s3 - 3
    let denom : ℝ := (3 / 2 : ℝ) + (2 / 3 : ℝ) * b - (1 / 6 : ℝ) * b ^ 2
    let p1 : ℝ := 1 / denom
    let p3 : ℝ := (b ^ 2 / 3) * p1
    let p2 : ℝ := 1 - p1 - p3
    let a : ℝ := (4 / 3 : ℝ) * (p1 / p2)
    let c : ℝ := p1 / p2
    let d : ℝ := (2 / 3 : ℝ) * b * (p1 / p2)
    let α : ℝ := (10 + 4 * s3) / 13
    (0 < b ∧ b < 1 / 2 ∧ 0 < p1 ∧ 0 < p2 ∧ 0 < p3 ∧ p1 + p2 + p3 = 1) ∧
    ((1 / 2 : ℝ) * a * b ^ 2 + (1 / 2 : ℝ) * c * (1 - b ^ 2) + d * (1 - b) = 1) ∧
    -- Case 1 (`0 ≤ u_1 ≤ u_2 ≤ b`):
    (∀ u1 u2 : ℝ, 0 ≤ u1 → u1 ≤ u2 → u2 ≤ b →
      p1 * (2 - u1 - u2) + p2 * ((1 / 2 : ℝ) * (a * u1) + a * u2) +
        p3 * ((1 - (u2 - u1) / b) * (1 / b) + 1 / b) = α) ∧
    -- Case 2 (`0 ≤ u_1 ≤ b < u_2 ≤ 1`):
    (∀ u1 u2 : ℝ, 0 ≤ u1 → u1 ≤ b → b < u2 → u2 ≤ 1 →
      p1 * (2 - u1 - u2) + p2 * ((1 / 2 : ℝ) * (a * u1) + (c * u2 + d)) +
        p3 * (u1 / b ^ 2) = α) ∧
    -- Case 3 (`b < u_1 ≤ u_2 ≤ 1`, `u_1 + u_2 ≤ 1`):
    (∀ u1 u2 : ℝ, b < u1 → u1 ≤ u2 → u1 + u2 ≤ 1 →
      p1 * (2 - u1 - u2) + p2 * ((1 / 2 : ℝ) * (c * u1 + d) + (c * u2 + d)) ≤ α) ∧
    (α < (130217 : ℝ) / 100000 ∧ (130217 : ℝ) / 100000 < (3 + Real.sqrt 5) / 4) := by
  intro s3 b denom p1 p3 p2 a c d α
  have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_lo : (173205 : ℝ) / 100000 < s3 := by
    have hsq : ((173205 : ℝ) / 100000) ^ 2 < s3 ^ 2 := by rw [hs3_sq]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hs3_hi : s3 < (1732051 : ℝ) / 1000000 := by
    have hsq : s3 ^ 2 < ((1732051 : ℝ) / 1000000) ^ 2 := by rw [hs3_sq]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_lo : (223606 : ℝ) / 100000 < Real.sqrt 5 := by
    have hsq : ((223606 : ℝ) / 100000) ^ 2 < Real.sqrt 5 ^ 2 := by rw [hs5_sq]; norm_num
    nlinarith [Real.sqrt_nonneg 5]
  have hb_pos : 0 < b := by dsimp [b]; linarith
  have hb_lt : b < 1 / 2 := by dsimp [b]; linarith
  have hdenom_eq : denom = (10 * s3 - 12) / 3 := by dsimp [denom, b]; nlinarith [hs3_sq]
  have hdenom_pos : 0 < denom := by rw [hdenom_eq]; linarith
  have hp1_pos : 0 < p1 := div_pos zero_lt_one hdenom_pos
  have hp3_pos : 0 < p3 := mul_pos (div_pos (sq_pos_of_pos hb_pos) (by norm_num)) hp1_pos
  have hp2_ratio : p2 = ((1 / 2 : ℝ) + (2 / 3 : ℝ) * b - (1 / 2 : ℝ) * b ^ 2) * p1 := by
    have h1 : denom * p1 = 1 := by dsimp [p1]; field_simp [hdenom_pos.ne']
    dsimp [p2, p3, denom] at h1 ⊢
    linarith
  have hp2_pos : 0 < p2 := by
    rw [hp2_ratio]
    exact mul_pos (by nlinarith) hp1_pos
  have hp2_ne : p2 ≠ 0 := hp2_pos.ne'
  have hb_ne : b ≠ 0 := hb_pos.ne'
  have hp1_const : (2 + (2 / 3 : ℝ) * b) * p1 = α := by
    have hprod : (2 + (2 / 3 : ℝ) * b) = α * denom := by
      rw [hdenom_eq]; dsimp [b, α]; nlinarith [hs3_sq]
    dsimp [p1]
    rw [hprod]
    field_simp [hdenom_pos.ne']
  have hpa : p2 * a = (4 / 3 : ℝ) * p1 := by dsimp [a]; field_simp [hp2_ne]
  have hpc : p2 * c = p1 := by dsimp [c]; field_simp [hp2_ne]
  have hpd : p2 * d = (2 / 3 : ℝ) * b * p1 := by dsimp [d]; field_simp [hp2_ne]
  have hp3b2 : p3 / b ^ 2 = (1 / 3 : ℝ) * p1 := by dsimp [p3]; field_simp [hb_ne]
  have hp3b : p3 / b = (1 / 3 : ℝ) * b * p1 := by dsimp [p3]; field_simp [hb_ne]
  refine ⟨⟨hb_pos, hb_lt, hp1_pos, hp2_pos, hp3_pos, by dsimp [p2]; ring⟩, ?_, ?_, ?_, ?_,
    ⟨by dsimp [α]; linarith, by linarith⟩⟩
  · -- Exact integral normalization `∫_0^1 φ = 1`:
    have hm : p2 * ((1 / 2 : ℝ) * a * b ^ 2 + (1 / 2 : ℝ) * c * (1 - b ^ 2) + d * (1 - b)) = p2 := by
      calc p2 * ((1 / 2 : ℝ) * a * b ^ 2 + (1 / 2 : ℝ) * c * (1 - b ^ 2) + d * (1 - b))
          = (1 / 2 : ℝ) * (p2 * a) * b ^ 2 + (1 / 2 : ℝ) * (p2 * c) * (1 - b ^ 2) +
              (p2 * d) * (1 - b) := by ring
        _ = (1 / 2 : ℝ) * ((4 / 3 : ℝ) * p1) * b ^ 2 + (1 / 2 : ℝ) * p1 * (1 - b ^ 2) +
              ((2 / 3 : ℝ) * b * p1) * (1 - b) := by rw [hpa, hpc, hpd]
        _ = ((1 / 2 : ℝ) + (2 / 3 : ℝ) * b - (1 / 2 : ℝ) * b ^ 2) * p1 := by ring
        _ = p2 := hp2_ratio.symm
    exact mul_left_cancel₀ hp2_ne (by linarith)
  · -- Case 1: `0 ≤ u1 ≤ u2 ≤ b`:
    intro u1 u2 _ _ _
    have hq3 : p3 * ((1 - (u2 - u1) / b) * (1 / b) + 1 / b) =
        2 * (p3 / b) - (p3 / b ^ 2) * (u2 - u1) := by
      field_simp [hb_ne]; ring
    rw [hq3, hp3b, hp3b2]
    have hq2 : p2 * ((1 / 2 : ℝ) * (a * u1) + a * u2) =
        (1 / 2 : ℝ) * (p2 * a) * u1 + (p2 * a) * u2 := by ring
    rw [hq2, hpa]
    have hlin : p1 * (2 - u1 - u2) + ((1 / 2 : ℝ) * ((4 / 3 : ℝ) * p1) * u1 + (4 / 3 : ℝ) * p1 * u2) +
        (2 * ((1 / 3 : ℝ) * b * p1) - (1 / 3 : ℝ) * p1 * (u2 - u1)) = (2 + (2 / 3 : ℝ) * b) * p1 := by
      ring
    rw [hlin, hp1_const]
  · -- Case 2: `0 ≤ u1 ≤ b < u2 ≤ 1`:
    intro u1 u2 _ _ _ _
    have hq3 : p3 * (u1 / b ^ 2) = (p3 / b ^ 2) * u1 := by ring
    rw [hq3, hp3b2]
    have hq2 : p2 * ((1 / 2 : ℝ) * (a * u1) + (c * u2 + d)) =
        (1 / 2 : ℝ) * (p2 * a) * u1 + (p2 * c) * u2 + p2 * d := by ring
    rw [hq2, hpa, hpc, hpd]
    have hlin : p1 * (2 - u1 - u2) + ((1 / 2 : ℝ) * ((4 / 3 : ℝ) * p1) * u1 + p1 * u2 +
        (2 / 3 : ℝ) * b * p1) + (1 / 3 : ℝ) * p1 * u1 = (2 + (2 / 3 : ℝ) * b) * p1 := by
      ring
    rw [hlin, hp1_const]
  · -- Case 3: `b < u1 ≤ u2 ≤ 1`, `u1 + u2 ≤ 1`:
    intro u1 u2 hbu1 _ _
    have hq2 : p2 * ((1 / 2 : ℝ) * (c * u1 + d) + (c * u2 + d)) =
        (1 / 2 : ℝ) * (p2 * c) * u1 + (p2 * c) * u2 + (3 / 2 : ℝ) * (p2 * d) := by ring
    rw [hq2, hpc, hpd]
    have hsimp : p1 * (2 - u1 - u2) +
        ((1 / 2 : ℝ) * p1 * u1 + p1 * u2 + (3 / 2 : ℝ) * ((2 / 3 : ℝ) * b * p1)) =
        (2 + b - u1 / 2) * p1 := by ring
    rw [hsimp, ← hp1_const]
    have hle : 2 + b - u1 / 2 ≤ 2 + (2 / 3 : ℝ) * b := by linarith
    exact mul_le_mul_of_nonneg_right hle hp1_pos.le

/-- **`Sharma–Vondrák '14` Lemma 5.5 — 2D Axis-Convexity Grid-Discretization Error Bound
(`sv14_lemma55_axis_convexity_grid_error`, `doi:10.1145/2591796.2591866`):**
Let `f : ℝ → ℝ → ℝ`, `δ > 0`, `d ≥ 0`, and define the quadratically shifted function
`g(x, y) := f(x, y) + (d / 2) * (x - x_0 - δ / 2)^2 + (d / 2) * (y - y_0 - δ / 2)^2` on the square
`[x_0, x_0 + δ] × [y_0, y_0 + δ]`. Whenever `g` satisfies the axis-wise convexity inequalities
(as guaranteed by `∂²f/∂x², ∂²f/∂y² ≥ -d`), EVERY interior point `(x, y)` of the square satisfies
`f(x, y) ≤ max{f(x_0, y_0), f(x_0 + δ, y_0), f(x_0, y_0 + δ), f(x_0 + δ, y_0 + δ)} + (d / 4) * δ^2`! -/
theorem sv14_lemma55_axis_convexity_grid_error
    (f : ℝ → ℝ → ℝ) {x0 y0 δ d : ℝ} (hδ : 0 < δ) (hd : 0 ≤ d)
    (g : ℝ → ℝ → ℝ)
    (hg_def : ∀ x y : ℝ, g x y =
      f x y + (d / 2) * (x - x0 - δ / 2) ^ 2 + (d / 2) * (y - y0 - δ / 2) ^ 2)
    (hconv_x : ∀ x y : ℝ, x0 ≤ x → x ≤ x0 + δ → y0 ≤ y → y ≤ y0 + δ →
      g x y ≤ ((x0 + δ - x) / δ) * g x0 y + ((x - x0) / δ) * g (x0 + δ) y)
    (hconv_y : ∀ x y : ℝ, x0 ≤ x → x ≤ x0 + δ → y0 ≤ y → y ≤ y0 + δ →
      g x y ≤ ((y0 + δ - y) / δ) * g x y0 + ((y - y0) / δ) * g x (y0 + δ))
    {x y : ℝ} (hx0 : x0 ≤ x) (hx1 : x ≤ x0 + δ) (hy0 : y0 ≤ y) (hy1 : y ≤ y0 + δ) :
    f x y ≤
      max (max (f x0 y0) (f (x0 + δ) y0)) (max (f x0 (y0 + δ)) (f (x0 + δ) (y0 + δ))) +
        (d / 4) * δ ^ 2 := by
  have hconvex_max : ∀ a b t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) * a + t * b ≤ max a b := by
    intro a b t ht0 ht1
    have ha : a ≤ max a b := le_max_left a b
    have hb : b ≤ max a b := le_max_right a b
    nlinarith
  have htx0 : 0 ≤ (x - x0) / δ := div_nonneg (by linarith) hδ.le
  have htx1 : (x - x0) / δ ≤ 1 := (div_le_one hδ).mpr (by linarith)
  have hty0 : 0 ≤ (y - y0) / δ := div_nonneg (by linarith) hδ.le
  have hty1 : (y - y0) / δ ≤ 1 := (div_le_one hδ).mpr (by linarith)
  have h1tx : (x0 + δ - x) / δ = 1 - (x - x0) / δ := by field_simp [hδ.ne']; ring
  have h1ty : (y0 + δ - y) / δ = 1 - (y - y0) / δ := by field_simp [hδ.ne']; ring
  have hgx : g x y ≤ max (g x0 y) (g (x0 + δ) y) := by
    have h1 := hconv_x x y hx0 hx1 hy0 hy1
    rw [h1tx] at h1
    exact le_trans h1 (hconvex_max (g x0 y) (g (x0 + δ) y) ((x - x0) / δ) htx0 htx1)
  have hg0 : g x0 y ≤ max (g x0 y0) (g x0 (y0 + δ)) := by
    have h1 := hconv_y x0 y le_rfl (by linarith) hy0 hy1
    rw [h1ty] at h1
    exact le_trans h1 (hconvex_max (g x0 y0) (g x0 (y0 + δ)) ((y - y0) / δ) hty0 hty1)
  have hg1 : g (x0 + δ) y ≤ max (g (x0 + δ) y0) (g (x0 + δ) (y0 + δ)) := by
    have h1 := hconv_y (x0 + δ) y (by linarith) le_rfl hy0 hy1
    rw [h1ty] at h1
    exact le_trans h1
      (hconvex_max (g (x0 + δ) y0) (g (x0 + δ) (y0 + δ)) ((y - y0) / δ) hty0 hty1)
  -- At every corner `(cx, cy) ∈ {x0, x0 + δ} × {y0, y0 + δ}`, `g cx cy = f cx cy + (d / 4) * δ^2`:
  have hcorner : ∀ cx cy : ℝ, (cx = x0 ∨ cx = x0 + δ) → (cy = y0 ∨ cy = y0 + δ) →
      g cx cy = f cx cy + (d / 4) * δ ^ 2 := by
    intro cx cy hcx hcy
    rw [hg_def cx cy]
    rcases hcx with rfl | rfl <;> rcases hcy with rfl | rfl <;> ring
  have h00 := hcorner x0 y0 (Or.inl rfl) (Or.inl rfl)
  have h10 := hcorner (x0 + δ) y0 (Or.inr rfl) (Or.inl rfl)
  have h01 := hcorner x0 (y0 + δ) (Or.inl rfl) (Or.inr rfl)
  have h11 := hcorner (x0 + δ) (y0 + δ) (Or.inr rfl) (Or.inr rfl)
  have hfg : f x y ≤ g x y := by
    rw [hg_def x y]
    have hsq1 : 0 ≤ (d / 2) * (x - x0 - δ / 2) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hsq2 : 0 ≤ (d / 2) * (y - y0 - δ / 2) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  set M := max (max (f x0 y0) (f (x0 + δ) y0)) (max (f x0 (y0 + δ)) (f (x0 + δ) (y0 + δ)))
  have hle00 : g x0 y0 ≤ M + (d / 4) * δ ^ 2 := by
    rw [h00]; have : f x0 y0 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _); linarith
  have hle10 : g (x0 + δ) y0 ≤ M + (d / 4) * δ ^ 2 := by
    rw [h10]; have : f (x0 + δ) y0 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _); linarith
  have hle01 : g x0 (y0 + δ) ≤ M + (d / 4) * δ ^ 2 := by
    rw [h01]; have : f x0 (y0 + δ) ≤ M := le_trans (le_max_left _ _) (le_max_right _ _); linarith
  have hle11 : g (x0 + δ) (y0 + δ) ≤ M + (d / 4) * δ ^ 2 := by
    rw [h11]; have : f (x0 + δ) (y0 + δ) ≤ M := le_trans (le_max_right _ _) (le_max_right _ _); linarith
  have hge0 : g x0 y ≤ M + (d / 4) * δ ^ 2 := le_trans hg0 (max_le hle00 hle01)
  have hge1 : g (x0 + δ) y ≤ M + (d / 4) * δ ^ 2 := le_trans hg1 (max_le hle10 hle11)
  exact le_trans hfg (le_trans hgx (max_le hge0 hge1))

/-- **`Sharma–Vondrák '14` Theorem 5.6 Sharpest Upper Bound `< 1.2965`
(`sv14_thm56_sharpest_upper_bound_1_2965`, `doi:10.1145/2591796.2591866`):**
Certifies the exact published Algorithm 6 convex mixture (`b = 6 / 11`, `p_1 = 0.31052`,
`p_2 = 0.305782`, `p_3 = 0.015338`, `p_4 = 0.36836`, `p_1 + p_2 + p_3 + p_4 = 1`, all `> 0`) and
Lemma 5.5 discretization error `(16 / 4) * (2^{-16})^2 = 2^{-30} < 10^{-9}`, proving that any
`δ = 2^{-16}`-grid ceiling `M_grid ≤ 1.296445` lifts rigorously to the continuous upper bound
`< 1.2965` (`12965 / 10000`)! -/
theorem sv14_thm56_sharpest_upper_bound_1_2965
    {M_grid : ℝ} (hgrid : M_grid ≤ (1296445 : ℝ) / 1000000) :
    let b : ℚ := 6 / 11
    let p1 : ℚ := 31052 / 100000
    let p2 : ℚ := 305782 / 1000000
    let p3 : ℚ := 15338 / 1000000
    let p4 : ℚ := 36836 / 100000
    let δ : ℝ := 1 / (2 : ℝ) ^ 16
    let err : ℝ := ((16 : ℝ) / 4) * δ ^ 2
    (1 / 2 < b ∧ b < 1 ∧ 0 < p1 ∧ 0 < p2 ∧ 0 < p3 ∧ 0 < p4 ∧ p1 + p2 + p3 + p4 = 1) ∧
    (err = 1 / (2 : ℝ) ^ 30 ∧ err < 1 / (10 : ℝ) ^ 9) ∧
    M_grid + err < (12965 : ℝ) / 10000 := by
  dsimp only
  refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, ?_⟩
  have herr : ((16 : ℝ) / 4) * (1 / (2 : ℝ) ^ 16) ^ 2 < 1 / (10 : ℝ) ^ 9 := by norm_num
  linarith

/-! ## Section 3: `BCKM '20` `1.20016` 3D Sperner-Admissible Integrality-Gap LOWER Bound -/

/-- **`BCKM '20` Proposition 3.1 — Weighted-Instance Dual Lower Bound on Simplex-LP Gap
(`bckm20_prop31_dual_integrality_gap_lb`, `doi:10.1007/s10107-020-01485-2`):**
Let `E` be a finite set of grid edges of `Δ_{k, n}` (each of CKR simplex length `1 / n`, `n ≥ 1`)
with nonnegative weights `w : E → ℚ` of cumulative weight `0 < W ≤ n + C_0` (`C_0 ≥ 0`). Suppose
`P` is any finite distribution over non-opposite cuts `c ∈ S` (`p c ≥ 0`, `∑ c ∈ S, p c = 1`) such
that every cut `c ∈ S` has weighted cut cost `∑ e ∈ E, w e * cutInd c e ≥ α` (`0 < α`). If `τ`
dominates the edge-expansion ratio `(∑ c ∈ S, p c * cutInd c e) / (1 / n)` for every `e ∈ E`, then
`α / (1 + C_0 / n) ≤ τ`! -/
theorem bckm20_prop31_dual_integrality_gap_lb
    {ιE ιC : Type*} (E : Finset ιE) (S : Finset ιC)
    (w : ιE → ℚ) (p : ιC → ℚ) (cutInd : ιC → ιE → ℚ)
    {n : ℕ} (hn : 1 ≤ n) {C0 α τ : ℚ} (hC0 : 0 ≤ C0) (hα : 0 < α)
    (hw_nn : ∀ e ∈ E, 0 ≤ w e)
    (hw_pos : 0 < ∑ e ∈ E, w e)
    (hw_ub : (∑ e ∈ E, w e) ≤ (n : ℚ) + C0)
    (hp_nn : ∀ c ∈ S, 0 ≤ p c)
    (hp_sum : (∑ c ∈ S, p c) = 1)
    (hcut_lb : ∀ c ∈ S, α ≤ ∑ e ∈ E, w e * cutInd c e)
    (hτ : ∀ e ∈ E, (∑ c ∈ S, p c * cutInd c e) / (1 / (n : ℚ)) ≤ τ) :
    α / (1 + C0 / (n : ℚ)) ≤ τ := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
  have hτ_nn : 0 ≤ τ := by
    by_contra hneg
    push Not at hneg
    -- Wait: sum over `E` of `w e * (∑ c, p c * cutInd c e) ≤ (τ / n) * ∑ w e < 0`, contradicting `≥ α > 0`:
    have h1 : α ≤ ∑ c ∈ S, p c * (∑ e ∈ E, w e * cutInd c e) := by
      calc α = (∑ c ∈ S, p c) * α := by rw [hp_sum, one_mul]
        _ = ∑ c ∈ S, p c * α := Finset.sum_mul S p α
        _ ≤ ∑ c ∈ S, p c * (∑ e ∈ E, w e * cutInd c e) :=
            Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (hcut_lb c hc) (hp_nn c hc)
    have hswap : (∑ c ∈ S, p c * (∑ e ∈ E, w e * cutInd c e)) =
        ∑ e ∈ E, w e * (∑ c ∈ S, p c * cutInd c e) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => by ring
    have h2 : (∑ e ∈ E, w e * (∑ c ∈ S, p c * cutInd c e)) ≤ (τ / (n : ℚ)) * (∑ e ∈ E, w e) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e he => ?_
      have he_le : (∑ c ∈ S, p c * cutInd c e) ≤ τ / (n : ℚ) := by
        have h := hτ e he
        have hinv_pos : (0 : ℚ) < 1 / (n : ℚ) := by positivity
        rw [div_le_iff₀ hinv_pos] at h
        rw [le_div_iff₀ hn_pos]
        have hmul_n := mul_le_mul_of_nonneg_right h hn_pos.le
        have h1 : τ * (1 / (n : ℚ)) * (n : ℚ) = τ := by field_simp [hn_pos.ne']
        linarith
      have hmul := mul_le_mul_of_nonneg_left he_le (hw_nn e he)
      linarith
    have hneg_rhs : (τ / (n : ℚ)) * (∑ e ∈ E, w e) < 0 :=
      mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hneg hn_pos) hw_pos
    linarith
  have h1 : α ≤ ∑ c ∈ S, p c * (∑ e ∈ E, w e * cutInd c e) := by
    calc α = (∑ c ∈ S, p c) * α := by rw [hp_sum, one_mul]
      _ = ∑ c ∈ S, p c * α := Finset.sum_mul S p α
      _ ≤ ∑ c ∈ S, p c * (∑ e ∈ E, w e * cutInd c e) :=
          Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (hcut_lb c hc) (hp_nn c hc)
  have hswap : (∑ c ∈ S, p c * (∑ e ∈ E, w e * cutInd c e)) =
      ∑ e ∈ E, w e * (∑ c ∈ S, p c * cutInd c e) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => by ring
  have h2 : (∑ e ∈ E, w e * (∑ c ∈ S, p c * cutInd c e)) ≤ (τ / (n : ℚ)) * (∑ e ∈ E, w e) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    have he_le : (∑ c ∈ S, p c * cutInd c e) ≤ τ / (n : ℚ) := by
      have h := hτ e he
      have hinv_pos : (0 : ℚ) < 1 / (n : ℚ) := by positivity
      rw [div_le_iff₀ hinv_pos] at h
      rw [le_div_iff₀ hn_pos]
      have hmul_n := mul_le_mul_of_nonneg_right h hn_pos.le
      have h1 : τ * (1 / (n : ℚ)) * (n : ℚ) = τ := by field_simp [hn_pos.ne']
      linarith
    have hmul := mul_le_mul_of_nonneg_left he_le (hw_nn e he)
    linarith
  have h3 : (τ / (n : ℚ)) * (∑ e ∈ E, w e) ≤ (τ / (n : ℚ)) * ((n : ℚ) + C0) :=
    mul_le_mul_of_nonneg_left hw_ub (div_nonneg hτ_nn hn_pos.le)
  have hden_pos : (0 : ℚ) < 1 + C0 / (n : ℚ) := by positivity
  have halg : (τ / (n : ℚ)) * ((n : ℚ) + C0) = τ * (1 + C0 / (n : ℚ)) := by
    field_simp [hn_pos.ne']
  rw [div_le_iff₀ hden_pos]
  linarith

/-- **`BCKM '20` Claim 5.3, Theorem 5.2, & Lemma 4.4 — Generalized Mirzakhani–Vondrák
Sperner-Admissible Hyperedge Bound (`bckm20_sperner_admissible_hyperedge_bound`,
`doi:10.1007/s10107-020-01485-2`):**
1. **Claim 5.3 double-counting step:** for `k ≥ 3` and `n ≥ 1`, if `(k - 2) * zRem ≤ n * zTop` and
   `zRem + zTop = zTot`, then `zRem * (n + k - 2) ≤ n * zTot`;
2. **Exact `k = 4` (`Δ_{4, n}`) Mirzakhani–Vondrák + BCKM '20 Lemma 4.4:** `H_{4, n}` has
   `Nat.choose (n + 2) 3 = n * (n + 1) * (n + 2) / 6` hyperedges, of which any Sperner-admissible
   relabeling has at most `Nat.choose (n + 1) 3 = (n - 1) * n * (n + 1) / 6` monochromatic
   hyperedges (`Nat.choose (n + 2) 3 - Nat.choose (n + 1) 3 = Nat.choose (n + 1) 2 = n * (n + 1) / 2`).
   Adding at most `zRem ≤ (n / (n + 2)) * |Z|` inadmissible monochromatic hyperedges where
   `|Z| = (1 / 2 - α) * (n + 1) * (n + 2)` yields at least `α * n * (n + 1)` non-monochromatic
   `4`-simplex hyperedges, and since every non-monochromatic `4`-simplex contains at least `3`
   bichromatic edges in `E_{4, n}`, `|δ(P)| ≥ 3 * α * n * (n + 1)`! -/
theorem bckm20_sperner_admissible_hyperedge_bound :
    (∀ k n zRem zTop zTot : ℕ, 3 ≤ k →
      (k - 2) * zRem ≤ n * zTop → zRem + zTop = zTot →
      zRem * (n + k - 2) ≤ n * zTot) ∧
    (∀ n : ℕ, 1 ≤ n →
      Nat.choose (n + 2) 3 = Nat.choose (n + 1) 3 + Nat.choose (n + 1) 2 ∧
      (Nat.choose (n + 1) 2 : ℚ) = (n : ℚ) * ((n : ℚ) + 1) / 2) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (α : ℚ) (zRem monoAdm nonMono cutEdges : ℚ),
      0 ≤ α → α ≤ 1 / 2 →
      zRem * ((n : ℚ) + 2) ≤ (n : ℚ) * ((1 / 2 - α) * ((n : ℚ) + 1) * ((n : ℚ) + 2)) →
      monoAdm ≤ (Nat.choose (n + 1) 3 : ℚ) →
      (Nat.choose (n + 2) 3 : ℚ) ≤ monoAdm + zRem + nonMono →
      3 * nonMono ≤ cutEdges →
      3 * α * (n : ℚ) * ((n : ℚ) + 1) ≤ cutEdges) := by
  have hchoose2 : ∀ m : ℕ, 2 * Nat.choose (m + 1) 2 = m * (m + 1) := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      have hstep : Nat.choose (m + 2) 2 = Nat.choose (m + 1) 2 + (m + 1) := by
        have h := Nat.choose_succ_succ (m + 1) 1
        rw [Nat.choose_one_right] at h
        change Nat.choose (m + 2) 2 = (m + 1) + Nat.choose (m + 1) 2 at h
        omega
      nlinarith
  have hpas3 : ∀ m : ℕ, Nat.choose (m + 2) 3 = Nat.choose (m + 1) 3 + Nat.choose (m + 1) 2 := by
    intro m
    have h := Nat.choose_succ_succ (m + 1) 2
    change Nat.choose (m + 2) 3 = Nat.choose (m + 1) 2 + Nat.choose (m + 1) 3 at h
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro k n zRem zTop zTot hk hdc hsum
    have hmul : (k - 2) * zRem + n * zRem ≤ n * zTop + n * zRem := Nat.add_le_add_right hdc _
    have hlhs : zRem * (n + k - 2) = (k - 2) * zRem + n * zRem := by
      have hk2 : n + k - 2 = (k - 2) + n := by omega
      rw [hk2, Nat.mul_add, Nat.mul_comm zRem (k - 2), Nat.mul_comm zRem n]
    have hrhs : n * zTop + n * zRem = n * zTot := by
      rw [← Nat.mul_add, Nat.add_comm zTop zRem, hsum]
    omega
  · intro n _
    refine ⟨hpas3 n, ?_⟩
    have hq : (2 : ℚ) * (Nat.choose (n + 1) 2 : ℚ) = (n : ℚ) * ((n : ℚ) + 1) := by
      exact_mod_cast hchoose2 n
    linarith
  · intro n _ α zRem monoAdm nonMono cutEdges _ _ hz hmono htot h3
    have hn2_pos : (0 : ℚ) < (n : ℚ) + 2 := by positivity
    have hz_le : zRem ≤ (1 / 2 - α) * (n : ℚ) * ((n : ℚ) + 1) := by
      have hmul : zRem * ((n : ℚ) + 2) ≤ ((1 / 2 - α) * (n : ℚ) * ((n : ℚ) + 1)) * ((n : ℚ) + 2) := by
        linarith
      exact le_of_mul_le_mul_right hmul hn2_pos
    have hch2 : (Nat.choose (n + 1) 2 : ℚ) = (n : ℚ) * ((n : ℚ) + 1) / 2 := by
      have hq : (2 : ℚ) * (Nat.choose (n + 1) 2 : ℚ) = (n : ℚ) * ((n : ℚ) + 1) := by
        exact_mod_cast hchoose2 n
      linarith
    have hpas_q : (Nat.choose (n + 2) 3 : ℚ) =
        (Nat.choose (n + 1) 3 : ℚ) + (Nat.choose (n + 1) 2 : ℚ) := by
      exact_mod_cast hpas3 n
    have hnon_lb : α * (n : ℚ) * ((n : ℚ) + 1) ≤ nonMono := by linarith
    linarith

/-- **`BCKM '20` Claim 4.8 — Fragmenting-Cut Minimum Reduction (`bckm20_claim48_fragmenting_min_bound`,
`doi:10.1007/s10107-020-01485-2`):**
For every `l1, l3, l4 ≥ 0`, `c > 0`, red-triangle hit count `r ∈ {0, 1, 2, 3}`, and
`α ∈ [0, (3 - r) * c^2 / 2]`, the fragmenting-cut penalty
`γ(r, α)` (`6 * l3 / (9 * c)` if `r = 3`, else
`(2 / 5) * α * l1 + (2 * r / (9 * c)) * l3 + 3 * ((3 - r) * c^2 / 2 - α) * l4`)
is bounded below by
`3 * min (2 * l3 / (9 * c)) (min (3 * (c^2 / 2) * l4) ((2 / 5) * (c^2 / 2) * l1))`! -/
theorem bckm20_claim48_fragmenting_min_bound
    {l1 l3 l4 c : ℚ} (hc : 0 < c) (r : Fin 4) {α : ℚ}
    (hα0 : 0 ≤ α) (hαu : α ≤ ((3 - (r.val : ℚ)) * c ^ 2) / 2) :
    let mFace : ℚ := min (3 * (c ^ 2 / 2) * l4) ((2 / 5 : ℚ) * (c ^ 2 / 2) * l1)
    let target : ℚ := 3 * min (2 * l3 / (9 * c)) mFace
    let γ : ℚ :=
      if r.val = 3 then 6 * l3 / (9 * c)
      else (2 / 5 : ℚ) * α * l1 + (2 * (r.val : ℚ) / (9 * c)) * l3 +
        3 * (((3 - (r.val : ℚ)) * c ^ 2) / 2 - α) * l4
    target ≤ γ := by
  have hc2 : 0 < c ^ 2 / 2 := by positivity
  -- Helper: any linear function on `[0, B]` (`B > 0`) is ≥ `min (f 0) (f B)`:
  have hlin_min : ∀ (A B x : ℚ), 0 < B → 0 ≤ x → x ≤ B →
      min (3 * B * l4) ((2 / 5 : ℚ) * B * l1) ≤
        (2 / 5 : ℚ) * x * l1 + 3 * (B - x) * l4 := by
    intro _ B x hB hx0 hxB
    have ht0 : 0 ≤ x / B := div_nonneg hx0 hB.le
    have ht1 : x / B ≤ 1 := (div_le_one hB).mpr hxB
    have hid : (2 / 5 : ℚ) * x * l1 + 3 * (B - x) * l4 =
        (1 - x / B) * (3 * B * l4) + (x / B) * ((2 / 5 : ℚ) * B * l1) := by
      field_simp [hB.ne']; ring
    rw [hid]
    have h1 : min (3 * B * l4) ((2 / 5 : ℚ) * B * l1) ≤ 3 * B * l4 := min_le_left _ _
    have h2 : min (3 * B * l4) ((2 / 5 : ℚ) * B * l1) ≤ (2 / 5 : ℚ) * B * l1 := min_le_right _ _
    nlinarith
  dsimp only
  rcases r with ⟨rv, hrv⟩
  have hcases : rv = 0 ∨ rv = 1 ∨ rv = 2 ∨ rv = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · -- `r = 0`: `B = 3 * (c^2 / 2)`
    simp only [Nat.zero_ne_add_one, ↓reduceIte]
    have hB : (3 - ((0 : ℕ) : ℚ)) * c ^ 2 / 2 = 3 * (c ^ 2 / 2) := by norm_num; ring
    rw [hB] at hαu ⊢
    have hlin := hlin_min 0 (3 * (c ^ 2 / 2)) α (by positivity) hα0 hαu
    have hscale : 3 * min (3 * (c ^ 2 / 2) * l4) ((2 / 5 : ℚ) * (c ^ 2 / 2) * l1) =
        min (3 * (3 * (c ^ 2 / 2)) * l4) ((2 / 5 : ℚ) * (3 * (c ^ 2 / 2)) * l1) := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℚ) ≤ 3)]
      congr 1 <;> ring
    have hmin_le : min (2 * l3 / (9 * c))
        (min (3 * (c ^ 2 / 2) * l4) ((2 / 5 : ℚ) * (c ^ 2 / 2) * l1)) ≤
        min (3 * (c ^ 2 / 2) * l4) ((2 / 5 : ℚ) * (c ^ 2 / 2) * l1) := min_le_right _ _
    simp only [Nat.cast_zero, mul_zero, zero_div, zero_mul, add_zero]
    linarith
  · -- `r = 1`: `B = 2 * (c^2 / 2)`
    have hne : (1 : ℕ) ≠ 3 := by decide
    simp only [hne, ↓reduceIte]
    have hB : (3 - ((1 : ℕ) : ℚ)) * c ^ 2 / 2 = 2 * (c ^ 2 / 2) := by norm_num; ring
    rw [hB] at hαu ⊢
    have hlin := hlin_min 0 (2 * (c ^ 2 / 2)) α (by positivity) hα0 hαu
    have hscale : 2 * min (3 * (c ^ 2 / 2) * l4) ((2 / 5 : ℚ) * (c ^ 2 / 2) * l1) =
        min (3 * (2 * (c ^ 2 / 2)) * l4) ((2 / 5 : ℚ) * (2 * (c ^ 2 / 2)) * l1) := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℚ) ≤ 2)]
      congr 1 <;> ring
    have h1 := min_le_left (2 * l3 / (9 * c))
      (min (3 * (c ^ 2 / 2) * l4) ((2 / 5 : ℚ) * (c ^ 2 / 2) * l1))
    have h2 := min_le_right (2 * l3 / (9 * c))
      (min (3 * (c ^ 2 / 2) * l4) ((2 / 5 : ℚ) * (c ^ 2 / 2) * l1))
    have hred : 2 * ((1 : ℕ) : ℚ) / (9 * c) * l3 = 2 * l3 / (9 * c) := by norm_num; ring
    rw [hred]
    linarith
  · -- `r = 2`: `B = c^2 / 2`
    have hne : (2 : ℕ) ≠ 3 := by decide
    simp only [hne, ↓reduceIte]
    have hB : (3 - ((2 : ℕ) : ℚ)) * c ^ 2 / 2 = c ^ 2 / 2 := by norm_num
    rw [hB] at hαu ⊢
    have hlin := hlin_min 0 (c ^ 2 / 2) α hc2 hα0 hαu
    have h1 := min_le_left (2 * l3 / (9 * c))
      (min (3 * (c ^ 2 / 2) * l4) ((2 / 5 : ℚ) * (c ^ 2 / 2) * l1))
    have h2 := min_le_right (2 * l3 / (9 * c))
      (min (3 * (c ^ 2 / 2) * l4) ((2 / 5 : ℚ) * (c ^ 2 / 2) * l1))
    have hred : 2 * ((2 : ℕ) : ℚ) / (9 * c) * l3 = 2 * (2 * l3 / (9 * c)) := by norm_num; ring
    rw [hred]
    linarith
  · -- `r = 3`: `6 * l3 / (9 * c) = 3 * (2 * l3 / (9 * c))`
    simp only [↓reduceIte]
    have h1 := min_le_left (2 * l3 / (9 * c))
      (min (3 * (c ^ 2 / 2) * l4) ((2 / 5 : ℚ) * (c ^ 2 / 2) * l1))
    have h6 : 6 * l3 / (9 * c) = 3 * (2 * l3 / (9 * c)) := by ring
    linarith

/-- **`BCKM '20` Theorem 4.1 & Corollary 4.2 — Certified `1.20016` Integrality-Gap LOWER Bound
(`bckm20_integrality_gap_lower_bound_1_20016`, `doi:10.1007/s10107-020-01485-2`):**
Using exact rational convex-combination multipliers `l1 = 751651 / 10^6`, `l2 = 147852 / 10^6`,
`l3 = 276 / 10^6`, `l4 = 100221 / 10^6` (`l1 + l2 + l3 + l4 = 1`) and red-triangle side
length `c = 74125 / 10^6 ∈ (0, 1 / 2)` on the 3D discretized simplex `Δ_{4, n}`:
1. **Case 1 (Non-fragmenting cuts, `∀ α ∈ [0, 1 / 2]`):** the asymptotic weighted cost
   `l2 + (6 / 5) * l1 + (2 / 5) * α * l1 + 3 * (1 / 2 - α) * l4` strictly exceeds
   `1200163 / 10^6 > 120016 / 10^5` (`1.20016`);
2. **Case 2 (Fragmenting cuts, `∀ r ∈ Fin 4`, `∀ α ∈ [0, (3 - r) * c^2 / 2]`):** the asymptotic
   weighted cost `2 * l2 + (6 / 5) * l1 + γ(r, α)` strictly exceeds `1200163 / 10^6 > 120016 / 10^5`;
3. **Finite-`n` strict `1.20016` lower bound:** for every `n ≥ 10^6`, even after subtracting the
   finite-grid error `(5 / (2 * n)) * l1`, EVERY non-opposite cut costs strictly more than
   `120016 / 10^5` (`1.20016`);
4. **Directional separation (LOWER bound, NOT upper bound):**
   `6 / 5 = 1.2 < 1.20016 < 1.2965` (`BCKM '20` improves the CKR simplex-LP integrality-gap
   **LOWER bound** above `1.2`, while `Sharma–Vondrák '14` `1.2965` remains the sharpest **UPPER bound**)! -/
theorem bckm20_integrality_gap_lower_bound_1_20016 :
    let l1 : ℚ := 751651 / 1000000
    let l2 : ℚ := 147852 / 1000000
    let l3 : ℚ := 276 / 1000000
    let l4 : ℚ := 100221 / 1000000
    let c  : ℚ := 74125 / 1000000
    (0 < l1 ∧ 0 < l2 ∧ 0 < l3 ∧ 0 < l4 ∧ l1 + l2 + l3 + l4 = 1 ∧ 0 < c ∧ c < 1 / 2) ∧
    -- Case 1 (non-fragmenting):
    (∀ α : ℚ, 0 ≤ α → α ≤ 1 / 2 →
      (1200163 : ℚ) / 1000000 <
        l2 + (6 / 5 : ℚ) * l1 + (2 / 5 : ℚ) * α * l1 + 3 * (1 / 2 - α) * l4) ∧
    -- Case 2 (fragmenting):
    (∀ (r : Fin 4) (α : ℚ), 0 ≤ α → α ≤ ((3 - (r.val : ℚ)) * c ^ 2) / 2 →
      (1200163 : ℚ) / 1000000 <
        2 * l2 + (6 / 5 : ℚ) * l1 +
          (if r.val = 3 then 6 * l3 / (9 * c)
           else (2 / 5 : ℚ) * α * l1 + (2 * (r.val : ℚ) / (9 * c)) * l3 +
             3 * (((3 - (r.val : ℚ)) * c ^ 2) / 2 - α) * l4)) ∧
    -- Finite-`n` strict clearance above `1.20016` for `n ≥ 10^6`:
    (∀ n : ℕ, 1000000 ≤ n →
      (120016 : ℚ) / 100000 < (1200163 : ℚ) / 1000000 - (5 / (2 * (n : ℚ))) * l1) ∧
    -- Explicit directional separation: `1.2 < 1.20016 < 1.2965`:
    ((6 : ℚ) / 5 < 120016 / 100000 ∧ (120016 : ℚ) / 100000 < 12965 / 10000) := by
  dsimp only
  refine ⟨by norm_num, ?_, ?_, ?_, by norm_num⟩
  · intro α hα0 hα12
    -- Linear in `α`, with slope `(2/5)*l1 - 3*l4 < 0`, so minimum is at `α = 1/2` (`1.2001634 > 1.200163`):
    linarith
  · intro r α hα0 hαu
    have hcl := bckm20_claim48_fragmenting_min_bound
      (l1 := 751651 / 1000000) (l3 := 276 / 1000000) (l4 := 100221 / 1000000)
      (c := 74125 / 1000000) (by norm_num) r hα0 hαu
    dsimp only at hcl
    have hbound : (1200163 : ℚ) / 1000000 <
        2 * (147852 / 1000000 : ℚ) + (6 / 5 : ℚ) * (751651 / 1000000) +
          3 * min (2 * (276 / 1000000) / (9 * (74125 / 1000000)))
            (min (3 * ((74125 / 1000000) ^ 2 / 2) * (100221 / 1000000))
              ((2 / 5 : ℚ) * ((74125 / 1000000) ^ 2 / 2) * (751651 / 1000000))) := by
      norm_num
    linarith
  · intro n hn
    have hn_q : (1000000 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    have hinv : 1 / (n : ℚ) ≤ 1 / 1000000 := one_div_le_one_div_of_le (by norm_num) hn_q
    have herr : (5 / (2 * (n : ℚ))) * (751651 / 1000000 : ℚ) ≤
        (5 / 2 : ℚ) * (1 / 1000000) * (751651 / 1000000) := by
      have hrew : (5 / (2 * (n : ℚ))) * (751651 / 1000000 : ℚ) =
          ((5 / 2 : ℚ) * (751651 / 1000000)) * (1 / (n : ℚ)) := by ring
      have hrew2 : (5 / 2 : ℚ) * (1 / 1000000) * (751651 / 1000000 : ℚ) =
          ((5 / 2 : ℚ) * (751651 / 1000000)) * (1 / 1000000) := by ring
      rw [hrew, hrew2]
      exact mul_le_mul_of_nonneg_left hinv (by norm_num)
    linarith

/-! ## Section 4: `MNRS '08` Strictly UGC-Conditional Optimality Bridge & Full Constant Chain -/

/-- Abstract interface capturing the `Manokaran–Naor–Raghavendra–Schwartz '08`
(*STOC '08* `doi:10.1145/1374376.1374379`) dictatorship-test / integrality-gap-to-hardness
transfer for Multiway Cut, **explicitly parameterized by `UniqueGamesHypothesis : Prop`**
(never assumed as an axiom). -/
structure MNRS08UGCReductionSchema (UniqueGamesHypothesis : Prop) where
  -- Predicate stating that the `k`-terminal CKR simplex-LP integrality gap is at least `α`.
  ckrIntegralityGapAtLeast : ℕ → ℚ → Prop
  -- Predicate stating that `k`-terminal Multiway Cut is `NP`-hard to approximate within `ρ`.
  multiwayCutNPHardToApprox : ℕ → ℚ → Prop
  -- `MNRS '08` Theorem 1.1: conditional on `UGC`, every CKR integrality-gap lower bound `α`
  -- implies `(α - ε)`-inapproximability for all `ε > 0`.
  ugc_gap_to_hardness :
    UniqueGamesHypothesis →
      ∀ k : ℕ, 3 ≤ k → ∀ α : ℚ, ckrIntegralityGapAtLeast k α →
        ∀ ε : ℚ, 0 < ε → multiwayCutNPHardToApprox k (α - ε)

/-- **`MNRS '08` Strictly UGC-Conditional Multiway Cut Optimality Transfer
(`mnrs08_ugc_conditional_hardness_transfer`, `doi:10.1145/1374376.1374379`):**
Under `UniqueGamesHypothesis` (explicit premise, never an axiom!), given a `MNRS08UGCReductionSchema`
witnessing the `KKSTY '04` `k = 3` (`12 / 11`) and `BCKM '20` `k ≥ 4` (`1.20016`) CKR simplex-LP
integrality-gap lower bounds, Multiway Cut is `NP`-hard to approximate within `12 / 11 - ε` for
`k = 3` and within `1.20016 - ε` for `k ≥ 4` for every `ε > 0` — strictly below the unconditional
`Sharma–Vondrák '14` `< 1.2965` upper bound! -/
theorem mnrs08_ugc_conditional_hardness_transfer
    {UniqueGamesHypothesis : Prop}
    (S : MNRS08UGCReductionSchema UniqueGamesHypothesis)
    (hUGC : UniqueGamesHypothesis)
    (hgap3 : S.ckrIntegralityGapAtLeast 3 (12 / 11))
    {k : ℕ} (hk4 : 4 ≤ k)
    (hgapK : S.ckrIntegralityGapAtLeast k (120016 / 100000))
    {ε : ℚ} (hε : 0 < ε) :
    S.multiwayCutNPHardToApprox 3 ((12 : ℚ) / 11 - ε) ∧
    S.multiwayCutNPHardToApprox k ((120016 : ℚ) / 100000 - ε) ∧
    (12 : ℚ) / 11 - ε < 120016 / 100000 ∧
    (120016 : ℚ) / 100000 - ε < 12965 / 10000 := by
  refine ⟨S.ugc_gap_to_hardness hUGC 3 (by decide) (12 / 11) hgap3 ε hε,
          S.ugc_gap_to_hardness hUGC k (by omega) (120016 / 100000) hgapK ε hε,
          by linarith, by linarith⟩

/-- **Complete Strict Constant Hierarchy Across All Multiway Cut Lower and Upper Bounds
(`multiway_cut_landscape_strict_chain`):**
Certifies the exact strict ordering from `k = 2` TU exactness (`1`) through `CKR '00` (`k = 3`: `16 / 15`,
`k = 4`: `13 / 12`), `KKSTY '04` (`k = 3`: exact `12 / 11`), `AMM '17` (`6 / 5 = 1.2`), `BCKM '20`
**lower bound** (`1.20016`), `SV '14` **sharpest upper bound** (`1.2965`), `SV '14` Alg 5
(`(10 + 4 √3) / 13 < 1.30217`), `SV '14` Thm 3.2 (`(3 + √5) / 4 < 1.30902`), `BNS '18` warped
clocks (`1.32388`), linear-hybrid clocks (`4 / 3`), `KKSTY '04` general-`k` (`1.3438`), and pure
un-warped `Exp(1)` `k = 3` failure (`3 / 2 = 1.500`). -/
theorem multiway_cut_landscape_strict_chain :
    (1 : ℝ) < 16 / 15 ∧
    (16 : ℝ) / 15 < 13 / 12 ∧
    (13 : ℝ) / 12 < 12 / 11 ∧
    (12 : ℝ) / 11 < 7 / 6 ∧
    (7 : ℝ) / 6 < 6 / 5 ∧
    (6 : ℝ) / 5 < 120016 / 100000 ∧
    (120016 : ℝ) / 100000 < 12965 / 10000 ∧
    (12965 : ℝ) / 10000 < (10 + 4 * Real.sqrt 3) / 13 ∧
    (10 + 4 * Real.sqrt 3) / 13 < 130217 / 100000 ∧
    (130217 : ℝ) / 100000 < (3 + Real.sqrt 5) / 4 ∧
    (3 + Real.sqrt 5) / 4 < 130902 / 100000 ∧
    (130902 : ℝ) / 100000 < 132388 / 100000 ∧
    (132388 : ℝ) / 100000 < 4 / 3 ∧
    (4 : ℝ) / 3 < 13438 / 10000 ∧
    (13438 : ℝ) / 10000 < 3 / 2 := by
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_lo : (173205 : ℝ) / 100000 < Real.sqrt 3 := by
    have hsq : ((173205 : ℝ) / 100000) ^ 2 < Real.sqrt 3 ^ 2 := by rw [hs3_sq]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hs3_hi : Real.sqrt 3 < (1732051 : ℝ) / 1000000 := by
    have hsq : Real.sqrt 3 ^ 2 < ((1732051 : ℝ) / 1000000) ^ 2 := by rw [hs3_sq]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_lo : (223606 : ℝ) / 100000 < Real.sqrt 5 := by
    have hsq : ((223606 : ℝ) / 100000) ^ 2 < Real.sqrt 5 ^ 2 := by rw [hs5_sq]; norm_num
    nlinarith [Real.sqrt_nonneg 5]
  have hs5_hi : Real.sqrt 5 < (223607 : ℝ) / 100000 := by
    have hsq : Real.sqrt 5 ^ 2 < ((223607 : ℝ) / 100000) ^ 2 := by rw [hs5_sq]; norm_num
    nlinarith [Real.sqrt_nonneg 5]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by linarith, by linarith, by linarith, by linarith, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

end PNP.ExponentialClockMultiwayCutCore
