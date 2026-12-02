/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ALWZSpreadDistributionCore
import PNP.MonotoneKWAndRazborovBarrier
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The ALWZ / Rao Spread Lemma and Improved Robust & Classical Sunflower Theorems

This module iterates the single-round Rao / Alweiss–Lovett–Wu–Zhang coding-Markov step from
`PNP.ALWZSpreadDistributionCore` across a geometric width-halving schedule with logarithmic retry
amplification to establish:

1. **Multi-Round Coupling and `alwz_rao_spread_lemma` (Section 1):**
   For every nonempty `κ`-spread family `F : Finset (Finset ι)` of sets of size at most `w`, every
   `p ∈ (0, 1]`, and every `ε ∈ (0, 1]`, if `κ ≥ 262144 * (Real.log ((w + 1) / ε) + 1) / p`,
   then `IsRobustSunflower F p ε` (equivalently `Pr_{W ~ Bern(p)}[∃ S ∈ F, S ⊆ W] ≥ 1 - ε`).
   We also export the discrete log variant `alwz_rao_spread_lemma_nat` for direct use in
   combinatorial lifting arguments.

2. **Improved Robust Sunflower Theorem `alwz_robust_sunflower_bound` (Section 2):**
   Combining `spread_reduction_core_width` with `alwz_rao_spread_lemma`, every family `F` of
   `≤ w`-sets exceeding `(max 1 (262144 * (Real.log ((w + 1) / ε) + 1) / p)) ^ w` in size admits
   a core `T` (`T.card < w`) whose link family `F_T` is a `(p, ε)`-robust sunflower.

3. **Improved Classical Sunflower Lemma `alwz_improved_sunflower_lemma` (Section 3):**
   Applying `alwz_robust_sunflower_bound` with `p = 1 / (2 r)` and `ε = 1 / 2` over a uniform
   random `2 r`-coloring (Bell–Chueluecha–Warnke expectation argument), any family of `≤ w`-sets
   exceeding `(2097152 * r * (Real.log (w + 1) + 1)) ^ w` contains an `r`-sunflower, beating the
   classical Erdős–Rado threshold `w! * (r - 1) ^ w` asymptotically (`alwz_beats_erdos_rado`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RobustSunflowerEncodingLemma

open scoped BigOperators
open PNP.RossmanThresholdGraphPatternCore
open PNP.ALWZSpreadDistributionCore
open PNP.MonotoneKWAndRazborovBarrier

/-! ## Section 1: Multi-Round Width-Halving Schedule and the ALWZ / Rao Spread Lemma -/

/-- Number of width-halving rounds `w ↦ w / 2` down to `0`. -/
def halvingDepth (w : Nat) : Nat :=
  if w = 0 then 0 else halvingDepth (w / 2) + 1
termination_by w
decreasing_by omega

/-- Unfolding identity for `halvingDepth` on positive inputs. -/
theorem halvingDepth_pos_eq {w : Nat} (hw : 1 ≤ w) :
    halvingDepth w = halvingDepth (w / 2) + 1 := by
  conv_lhs => rw [halvingDepth]
  simp [show w ≠ 0 by omega]

/-- Lower bound `2 ^ (halvingDepth w - 1) ≤ w` for every `w ≥ 1`. -/
theorem two_pow_halvingDepth_sub_one_le :
    ∀ w : Nat, 1 ≤ w → 2 ^ (halvingDepth w - 1) ≤ w := by
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
      intro hw
      rcases eq_or_lt_of_le hw with rfl | hgt
      · simp [halvingDepth]
      · have hhalf_pos : 1 ≤ w / 2 := by omega
        have hhalf_lt : w / 2 < w := Nat.div_lt_self (by omega) (by norm_num)
        have hih := ih (w / 2) hhalf_lt hhalf_pos
        rw [halvingDepth_pos_eq hw]
        have hhd_pos : 1 ≤ halvingDepth (w / 2) := by
          rw [halvingDepth_pos_eq hhalf_pos]
          omega
        have hexp : halvingDepth (w / 2) + 1 - 1 = (halvingDepth (w / 2) - 1) + 1 := by omega
        rw [hexp, pow_succ]
        omega

/-- Logarithmic upper bound `halvingDepth w ≤ Nat.log 2 (w + 1) + 1`. -/
theorem halvingDepth_le_log (w : Nat) : halvingDepth w ≤ Nat.log 2 (w + 1) + 1 := by
  by_cases hw : 1 ≤ w
  · have hpow : 2 ^ (halvingDepth w - 1) ≤ w := two_pow_halvingDepth_sub_one_le w hw
    have hlog : halvingDepth w - 1 ≤ Nat.log 2 (w + 1) :=
      Nat.le_log_of_pow_le (by norm_num) (by omega)
    omega
  · have hw0 : w = 0 := by omega
    subst hw0
    simp [halvingDepth]

/-- Cumulative spread-parameter loss series `dropMass w = ∑ 8 ^ (-s_k)` along halvings. -/
noncomputable def dropMass (w : Nat) : ℝ :=
  if w = 0 then 0 else (1 / 8 : ℝ) ^ ((w + 1) / 2) + dropMass (w / 2)
termination_by w
decreasing_by omega

/-- Unfolding identity for `dropMass` on positive inputs. -/
theorem dropMass_pos_eq {w : Nat} (hw : 1 ≤ w) :
    dropMass w = (1 / 8 : ℝ) ^ ((w + 1) / 2) + dropMass (w / 2) := by
  conv_lhs => rw [dropMass]
  simp [show w ≠ 0 by omega]

/-- Nonnegativity of `dropMass w`. -/
theorem dropMass_nonneg : ∀ w : Nat, 0 ≤ dropMass w := by
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
      by_cases hw : 1 ≤ w
      · rw [dropMass_pos_eq hw]
        exact add_nonneg (by positivity) (ih (w / 2) (Nat.div_lt_self hw (by norm_num)))
      · have hw0 : w = 0 := by omega
        subst hw0
        simp [dropMass]

private theorem dropMass_strong :
    ∀ w : Nat, 3 ≤ w → dropMass w ≤ 2 / 7 - (1 / 7 : ℝ) * (1 / 8 : ℝ) ^ ((w + 1) / 2) := by
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
      intro hw3
      by_cases hw6 : 6 ≤ w
      · have hhalf3 : 3 ≤ w / 2 := by omega
        have hih := ih (w / 2) (Nat.div_lt_self (by omega) (by norm_num)) hhalf3
        have hs_step : (w / 2 + 1) / 2 + 1 ≤ (w + 1) / 2 := by omega
        have hpow_le : (1 / 8 : ℝ) ^ ((w + 1) / 2) ≤
            (1 / 8 : ℝ) ^ ((w / 2 + 1) / 2 + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hs_step
        rw [dropMass_pos_eq (by omega)]
        rw [pow_succ] at hpow_le
        linarith
      · have hlt : w < 6 := by omega
        interval_cases w
        · rw [dropMass_pos_eq (by omega), dropMass_pos_eq (by omega)]
          simp [dropMass]; norm_num
        · rw [dropMass_pos_eq (by omega), dropMass_pos_eq (by omega), dropMass_pos_eq (by omega)]
          simp [dropMass]; norm_num
        · rw [dropMass_pos_eq (by omega), dropMass_pos_eq (by omega), dropMass_pos_eq (by omega)]
          simp [dropMass]; norm_num

/-- Uniform cap `dropMass w ≤ 2 / 7` for every natural width `w`. -/
theorem dropMass_le_two_sevenths (w : Nat) : dropMass w ≤ 2 / 7 := by
  by_cases hw3 : 3 ≤ w
  · have hs := dropMass_strong w hw3
    have hnn : 0 ≤ (1 / 7 : ℝ) * (1 / 8 : ℝ) ^ ((w + 1) / 2) := by positivity
    linarith
  · have hlt : w < 3 := by omega
    interval_cases w
    · rw [dropMass]; simp; norm_num
    · rw [dropMass_pos_eq (by omega)]; rw [dropMass]; simp; norm_num
    · rw [dropMass_pos_eq (by omega), dropMass_pos_eq (by omega)]; rw [dropMass]; simp; norm_num

/-- Single-step spread invariant preservation: `(1/2 + dropMass w) * κ ≤ κ_cur` implies
`(1/2 + dropMass (w / 2)) * κ ≤ (1 - 8 ^ (-s)) * κ_cur` for `w ≥ 1` and `s = (w + 1) / 2`. -/
theorem kappa_drop_step {κ κ_cur : ℝ} {w : Nat} (hκ : 0 ≤ κ) (hw : 1 ≤ w)
    (hcur : (1 / 2 + dropMass w) * κ ≤ κ_cur) :
    (1 / 2 + dropMass (w / 2)) * κ ≤ (1 - (1 / 8 : ℝ) ^ ((w + 1) / 2)) * κ_cur := by
  let x : ℝ := (1 / 8 : ℝ) ^ ((w + 1) / 2)
  let y : ℝ := dropMass (w / 2)
  have hx0 : 0 ≤ x := by positivity
  have hxy : x + y = dropMass w := (dropMass_pos_eq hw).symm
  have hdrop : x + y ≤ 2 / 7 := hxy ▸ dropMass_le_two_sevenths w
  have hstep : (1 / 2 + y) ≤ (1 - x) * (1 / 2 + x + y) := by
    have hdiff : (1 - x) * (1 / 2 + x + y) - (1 / 2 + y) = x * (1 / 2 - (x + y)) := by ring
    have hpos : 0 ≤ x * (1 / 2 - (x + y)) := mul_nonneg hx0 (by linarith)
    linarith
  have h1x : 0 ≤ 1 - x := by linarith [dropMass_nonneg (w / 2)]
  calc
    (1 / 2 + dropMass (w / 2)) * κ = (1 / 2 + y) * κ := rfl
    _ ≤ ((1 - x) * (1 / 2 + x + y)) * κ := mul_le_mul_of_nonneg_right hstep hκ
    _ = (1 - x) * ((1 / 2 + dropMass w) * κ) := by rw [← hxy]; ring
    _ ≤ (1 - x) * κ_cur := mul_le_mul_of_nonneg_left hcur h1x

/-- Number of independent `U_q` tries budgeted at level `w` for log-precision parameter `B`. -/
def retriesAt (w B : Nat) : Nat :=
  if w = 0 then 0
  else
    let s := (w + 1) / 2
    (B + halvingDepth w + 1 + (s - 1)) / s

/-- Total number of independent `U_q` tries across all halvings from `w` down to `0`. -/
def triesReq (w B : Nat) : Nat :=
  if w = 0 then 0 else retriesAt w B + triesReq (w / 2) B
termination_by w
decreasing_by omega

/-- Unfolding identity for `triesReq` on positive inputs. -/
theorem triesReq_pos_eq {w : Nat} (hw : 1 ≤ w) (B : Nat) :
    triesReq w B = retriesAt w B + triesReq (w / 2) B := by
  conv_lhs => rw [triesReq]
  simp [show w ≠ 0 by omega]

/-- `triesReq w B ≥ 1` whenever `1 ≤ w`. -/
theorem one_le_triesReq {w : Nat} (hw : 1 ≤ w) (B : Nat) : 1 ≤ triesReq w B := by
  rw [triesReq_pos_eq hw B]
  unfold retriesAt
  have hne : w ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  let s := (w + 1) / 2
  have hs1 : 1 ≤ s := by dsimp [s]; omega
  have hnum : s ≤ B + halvingDepth w + 1 + (s - 1) := by omega
  have h1 : 1 ≤ (B + halvingDepth w + 1 + (s - 1)) / s :=
    (Nat.le_div_iff_mul_le hs1).mpr (by simpa)
  exact Nat.le_add_right_of_le h1

/-- Each level's retries amplify the Markov error `(1/2)^s` below `(1/2)^(B + halvingDepth w + 1)`. -/
theorem half_pow_retriesAt_le {w : Nat} (hw : 1 ≤ w) (B : Nat) :
    ((1 / 2 : ℝ) ^ ((w + 1) / 2)) ^ (retriesAt w B) ≤
      (1 / 2 : ℝ) ^ (B + halvingDepth w + 1) := by
  let s := (w + 1) / 2
  have hs1 : 1 ≤ s := by dsimp [s]; omega
  have hne : w ≠ 0 := by omega
  have hret : retriesAt w B = (B + halvingDepth w + 1 + (s - 1)) / s := by
    simp [retriesAt, hne, s]
  have hmul : B + halvingDepth w + 1 ≤ s * retriesAt w B := by
    rw [hret]
    have hrem : (B + halvingDepth w + 1 + (s - 1)) % s < s := Nat.mod_lt _ hs1
    have hdiv := Nat.div_add_mod (B + halvingDepth w + 1 + (s - 1)) s
    omega
  rw [← pow_mul]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hmul

private noncomputable def geomRetrySum (B : Nat) : Nat → ℝ
  | 0 => 0
  | d + 1 => geomRetrySum B d + ((B + (d + 1) + 1 : Nat) : ℝ) / (2 : ℝ) ^ d

private theorem geomRetrySum_le (B D : Nat) :
    geomRetrySum B D ≤ (2 * (B : ℝ) + 6) - (2 * (B : ℝ) + 2 * (D : ℝ) + 6) / (2 : ℝ) ^ D := by
  induction D with
  | zero => simp [geomRetrySum]
  | succ d ih =>
      rw [geomRetrySum]
      have hpow_d : (2 : ℝ) ^ (d + 1) = 2 * (2 : ℝ) ^ d := by rw [pow_succ']
      have hdiff : ((2 * (B : ℝ) + 6) - (2 * (B : ℝ) + 2 * (d : ℝ) + 6) / (2 : ℝ) ^ d) +
            ((B + (d + 1) + 1 : Nat) : ℝ) / (2 : ℝ) ^ d =
          (2 * (B : ℝ) + 6) - (2 * (B : ℝ) + 2 * ((d + 1 : Nat) : ℝ) + 6) / (2 : ℝ) ^ (d + 1) := by
        rw [hpow_d]
        push_cast
        have h2d : (2 : ℝ) ^ d ≠ 0 := by positivity
        field_simp [h2d]
        ring
      linarith

private theorem triesReq_le_geom (w B : Nat) :
    (triesReq w B : ℝ) ≤ (halvingDepth w : ℝ) + 2 * geomRetrySum B (halvingDepth w) := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
      by_cases hw : 1 ≤ w
      · have hih := ih (w / 2) (Nat.div_lt_self hw (by norm_num))
        rw [triesReq_pos_eq hw B, halvingDepth_pos_eq hw]
        let s : Nat := (w + 1) / 2
        have hs1 : 1 ≤ s := by dsimp [s]; omega
        have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
        have hne : w ≠ 0 := by omega
        have hret_mul : s * retriesAt w B ≤ s + (B + halvingDepth (w / 2) + 2) := by
          have hdef : retriesAt w B = (B + halvingDepth w + 1 + (s - 1)) / s := by
            simp [retriesAt, hne, s]
          rw [hdef, halvingDepth_pos_eq hw]
          have hle := Nat.mul_div_le (B + (halvingDepth (w / 2) + 1) + 1 + (s - 1)) s
          omega
        have hret_le : (retriesAt w B : ℝ) ≤
            1 + ((B + (halvingDepth (w / 2) + 1) + 1 : Nat) : ℝ) / (s : ℝ) := by
          rw [← mul_le_mul_iff_right₀ hspos]
          have hcast : (s : ℝ) * (retriesAt w B : ℝ) ≤
              (s : ℝ) + ((B + halvingDepth (w / 2) + 2 : Nat) : ℝ) := by
            exact_mod_cast hret_mul
          have hrhs : (1 + ((B + (halvingDepth (w / 2) + 1) + 1 : Nat) : ℝ) / (s : ℝ)) * (s : ℝ) =
              (s : ℝ) + ((B + halvingDepth (w / 2) + 2 : Nat) : ℝ) := by
            push_cast
            field_simp [ne_of_gt hspos]
            ring
          rw [← hrhs, mul_comm _ (s : ℝ)] at hcast
          exact hcast
        have hpow_w : (2 : ℝ) ^ (halvingDepth (w / 2)) ≤ 2 * (s : ℝ) := by
          have hhd : halvingDepth w - 1 = halvingDepth (w / 2) := by
            rw [halvingDepth_pos_eq hw]; omega
          have hnat : 2 ^ (halvingDepth (w / 2)) ≤ 2 * s := by
            have := two_pow_halvingDepth_sub_one_le w hw
            rw [hhd] at this
            dsimp [s]
            omega
          exact_mod_cast hnat
        have hdiv_s : ((B + (halvingDepth (w / 2) + 1) + 1 : Nat) : ℝ) / (s : ℝ) ≤
            2 * (((B + (halvingDepth (w / 2) + 1) + 1 : Nat) : ℝ) /
              (2 : ℝ) ^ (halvingDepth (w / 2))) := by
          have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ (halvingDepth (w / 2)) := by positivity
          have h1s : 1 / (s : ℝ) ≤ 2 / (2 : ℝ) ^ (halvingDepth (w / 2)) := by
            rw [div_le_div_iff₀ hspos h2d_pos]
            linarith
          have hnum : (0 : ℝ) ≤ ((B + (halvingDepth (w / 2) + 1) + 1 : Nat) : ℝ) :=
            Nat.cast_nonneg _
          calc
            ((B + (halvingDepth (w / 2) + 1) + 1 : Nat) : ℝ) / (s : ℝ)
                = ((B + (halvingDepth (w / 2) + 1) + 1 : Nat) : ℝ) * (1 / (s : ℝ)) := by ring
            _ ≤ ((B + (halvingDepth (w / 2) + 1) + 1 : Nat) : ℝ) *
                  (2 / (2 : ℝ) ^ (halvingDepth (w / 2))) :=
                  mul_le_mul_of_nonneg_left h1s hnum
            _ = 2 * (((B + (halvingDepth (w / 2) + 1) + 1 : Nat) : ℝ) /
                  (2 : ℝ) ^ (halvingDepth (w / 2))) := by ring
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, geomRetrySum]
        linarith
      · have hw0 : w = 0 := by omega
        subst hw0
        simp [triesReq, halvingDepth, geomRetrySum]

/-- Explicit upper bound `triesReq w B ≤ Nat.log 2 (w + 1) + 4 * B + 13`. -/
theorem triesReq_le (w B : Nat) :
    (triesReq w B : ℝ) ≤ ((Nat.log 2 (w + 1) + 4 * B + 13 : Nat) : ℝ) := by
  have hgeom := triesReq_le_geom w B
  have hsum := geomRetrySum_le B (halvingDepth w)
  have hhd := halvingDepth_le_log w
  have hnn : 0 ≤ (2 * (B : ℝ) + 2 * (halvingDepth w : ℝ) + 6) / (2 : ℝ) ^ (halvingDepth w) := by
    positivity
  have hhd_real : (halvingDepth w : ℝ) ≤ (Nat.log 2 (w + 1) : ℝ) + 1 := by
    exact_mod_cast hhd
  push_cast
  linarith

/-- Cumulative union-of-levels error budget `tailErr w B`. -/
noncomputable def tailErr (w B : Nat) : ℝ :=
  if w = 0 then 0 else (1 / 2 : ℝ) ^ (B + halvingDepth w + 1) + tailErr (w / 2) B
termination_by w
decreasing_by omega

/-- Unfolding identity for `tailErr` on positive widths. -/
theorem tailErr_pos_eq {w : Nat} (hw : 1 ≤ w) (B : Nat) :
    tailErr w B = (1 / 2 : ℝ) ^ (B + halvingDepth w + 1) + tailErr (w / 2) B := by
  conv_lhs => rw [tailErr]
  simp [show w ≠ 0 by omega]

private theorem tailErr_nonneg (w B : Nat) : 0 ≤ tailErr w B := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
      by_cases hw : 1 ≤ w
      · rw [tailErr_pos_eq hw B]
        exact add_nonneg (by positivity) (ih (w / 2) (Nat.div_lt_self hw (by norm_num)))
      · have hw0 : w = 0 := by omega
        subst hw0; simp [tailErr]

/-- Geometric tail bound `tailErr w B ≤ (1 / 2 : ℝ) ^ B - (1 / 2 : ℝ) ^ (B + halvingDepth w)`. -/
theorem tailErr_le_diff :
    ∀ w B : Nat, tailErr w B ≤ (1 / 2 : ℝ) ^ B - (1 / 2 : ℝ) ^ (B + halvingDepth w) := by
  intro w B
  induction w using Nat.strong_induction_on with
  | h w ih =>
      by_cases hw : 1 ≤ w
      · have hih := ih (w / 2) (Nat.div_lt_self hw (by norm_num))
        rw [tailErr_pos_eq hw B, halvingDepth_pos_eq hw]
        let x : ℝ := (1 / 2 : ℝ) ^ (B + halvingDepth (w / 2))
        have hpow1 : (1 / 2 : ℝ) ^ (B + (halvingDepth (w / 2) + 1)) = (1 / 2 : ℝ) * x := by
          have : B + (halvingDepth (w / 2) + 1) = (B + halvingDepth (w / 2)) + 1 := by omega
          rw [this, pow_succ]
          dsimp [x]; ring
        have hpow2 : (1 / 2 : ℝ) ^ (B + (halvingDepth (w / 2) + 1) + 1) = (1 / 4 : ℝ) * x := by
          have : B + (halvingDepth (w / 2) + 1) + 1 = (B + halvingDepth (w / 2)) + 2 := by omega
          rw [this, pow_add]
          dsimp [x]; norm_num; ring
        have hx0 : 0 ≤ x := by positivity
        rw [hpow1, hpow2]
        linarith
      · have hw0 : w = 0 := by omega
        subst hw0
        simp [tailErr, halvingDepth]

/-- Overall error bound `tailErr w B ≤ (1 / 2 : ℝ) ^ B`. -/
theorem tailErr_le (w B : Nat) : tailErr w B ≤ (1 / 2 : ℝ) ^ B := by
  have h := tailErr_le_diff w B
  have hnn : 0 ≤ (1 / 2 : ℝ) ^ (B + halvingDepth w) := by positivity
  linarith

/-- Union bias of `n` independent Bernoulli(`q`) trials: `1 - (1 - q)^n`. -/
def unionBias (q : ℝ) (n : Nat) : ℝ :=
  1 - (1 - q) ^ n

/-- Range `0 ≤ unionBias q n ≤ 1` when `0 ≤ q ≤ 1`. -/
theorem unionBias_bounds {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : Nat) :
    0 ≤ unionBias q n ∧ unionBias q n ≤ 1 := by
  unfold unionBias
  have h1q0 : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have h1q1 : 1 - q ≤ 1 := by linarith
  have hp0 : 0 ≤ (1 - q) ^ n := pow_nonneg h1q0 n
  have hp1 : (1 - q) ^ n ≤ 1 := pow_le_one₀ h1q0 h1q1
  exact ⟨by linarith, by linarith⟩

/-- Recurrence `unionBias q (n + 1) = q + unionBias q n - q * unionBias q n`. -/
theorem unionBias_succ (q : ℝ) (n : Nat) :
    unionBias q (n + 1) = q + unionBias q n - q * unionBias q n := by
  unfold unionBias
  rw [pow_succ']
  ring

/-- Union bound `unionBias q n ≤ n * q` when `0 ≤ q ≤ 1`. -/
theorem unionBias_le_mul {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∀ n : Nat, unionBias q n ≤ (n : ℝ) * q := by
  intro n
  induction n with
  | zero => simp [unionBias]
  | succ n ih =>
      rw [unionBias_succ]
      have hbounds := unionBias_bounds hq0 hq1 n
      have hqn : 0 ≤ q * unionBias q n := mul_nonneg hq0 hbounds.1
      push_cast
      linarith

/-- Monotonicity of `unionBias` in the round count `n`. -/
theorem unionBias_mono {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {n₁ n₂ : Nat} (hn : n₁ ≤ n₂) :
    unionBias q n₁ ≤ unionBias q n₂ := by
  unfold unionBias
  have hpow : (1 - q) ^ n₂ ≤ (1 - q) ^ n₁ :=
    pow_le_pow_of_le_one (sub_nonneg.mpr hq1) (by linarith) hn
  linarith

/-- Finite union-of-tries failure probability: probability that `n` independent `Bern(q)` sets
jointly avoid all `R i` (`i ∈ I`). -/
noncomputable def avoidProb {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset β) (R : β → Finset ι) (q : ℝ) (n : Nat) : ℝ :=
  bernoulliProb (unionBias q n) (fun W => ∀ i ∈ I, ¬ (R i ⊆ boolSupp W))

/-- `avoidProb` is nonincreasing in `n` (`n₁ ≤ n₂ → avoidProb ... n₂ ≤ avoidProb ... n₁`). -/
theorem avoidProb_antimono_n {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset β) (R : β → Finset ι) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {n₁ n₂ : Nat} (hn : n₁ ≤ n₂) :
    avoidProb I R q n₂ ≤ avoidProb I R q n₁ := by
  unfold avoidProb
  refine bernoulliProb_antimono_p (unionBias_bounds hq0 hq1 n₁).1
    (unionBias_mono hq0 hq1 hn) (unionBias_bounds hq0 hq1 n₂).2 (isDecreasing_avoid I R)

/-- Multi-round inductive error bound over `r` retries at width `w` plus `triesReq (w / 2) B`
remaining tries for smaller widths. -/
private theorem avoidProb_multi_round_aux :
    ∀ (w : Nat) {ι β : Type*} [Fintype ι] [DecidableEq ι]
      (I : Finset β) (R : β → Finset ι) (κ κ_cur q : ℝ) (B : Nat),
      I.Nonempty → 0 < κ → (1 / 2 + dropMass w) * κ ≤ κ_cur →
      0 < q → q ≤ 1 → 4096 ≤ q * (κ / 2) →
      (∀ i ∈ I, (R i).card ≤ w) → IsSpreadFn I R κ_cur →
      avoidProb I R q (triesReq w B) ≤ tailErr w B := by
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
      intro ι β _ _ I R κ κ_cur q B hI hκ hκ_cur hq0 hq1 hqκ hwidth hsp
      by_cases hw0 : w = 0
      · subst hw0
        obtain ⟨i0, hi0⟩ := hI
        have hRi0 : R i0 = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hwidth i0 hi0))
        have hfalse : (fun W : ι → Bool => ∀ i ∈ I, ¬ (R i ⊆ boolSupp W)) = fun _ => False := by
          funext W
          refine propext ⟨fun h => h i0 hi0 (by simp [hRi0]), fun h => False.elim h⟩
        rw [avoidProb, hfalse, bernoulliProb_false]
        exact tailErr_nonneg 0 B
      · have hw1 : 1 ≤ w := by omega
        let s : Nat := (w + 1) / 2
        let n₂ : Nat := triesReq (w / 2) B
        let BadW (W₁ : ι → Bool) : Prop :=
          ((I.filter (fun i => ¬ BadStep I R s W₁ i)).card : ℝ) <
            (1 - (1 / 8 : ℝ) ^ s) * (I.card : ℝ)
        have hhalf_lt : w / 2 < w := Nat.div_lt_self hw1 (by norm_num)
        have hκ_half_le : κ / 2 ≤ κ_cur := by
          have hdn := dropMass_nonneg w
          nlinarith
        have hqκ_cur : 4096 ≤ q * κ_cur := by
          nlinarith
        have hκ_cur_pos : 0 < κ_cur := by linarith
        have hBadW_prob : bernoulliProb q BadW ≤ (1 / 2 : ℝ) ^ s :=
          rao_single_round_goodW_prob I R κ_cur q w hI hw1 hq0 hq1 hκ_cur_pos hqκ_cur hwidth hsp
        have hBadW_nn : 0 ≤ bernoulliProb q BadW :=
          bernoulliProb_nonneg (le_of_lt hq0) hq1 BadW
        have hinner_bound : ∀ (r : Nat),
            avoidProb I R q (r + n₂) ≤ ((1 / 2 : ℝ) ^ s) ^ r + tailErr (w / 2) B := by
          intro r
          induction r with
          | zero =>
              have hle1 : avoidProb I R q (0 + n₂) ≤ 1 := by
                unfold avoidProb
                exact bernoulliProb_le_one (unionBias_bounds (le_of_lt hq0) hq1 _).1
                  (unionBias_bounds (le_of_lt hq0) hq1 _).2 _
              have htail_nn : 0 ≤ tailErr (w / 2) B := tailErr_nonneg (w / 2) B
              simpa using add_le_add hle1 htail_nn
          | succ r ihr =>
              rw [show r + 1 + n₂ = (r + n₂) + 1 by omega]
              unfold avoidProb
              rw [unionBias_succ]
              rw [← bernoulliProb_union_indep q (unionBias q (r + n₂))
                (fun W => ∀ i ∈ I, ¬ (R i ⊆ boolSupp W))]
              have hstep_W : ∀ W₁ : ι → Bool,
                  bernoulliProb (unionBias q (r + n₂))
                    (fun W₂ => ∀ i ∈ I, ¬ (R i ⊆ boolSupp (fun x => W₁ x || W₂ x))) ≤
                  if BadW W₁ then ((1 / 2 : ℝ) ^ s) ^ r + tailErr (w / 2) B
                  else tailErr (w / 2) B := by
                intro W₁
                by_cases hBW : BadW W₁
                · simp only [hBW, ↓reduceIte]
                  have himp : ∀ W₂,
                      (∀ i ∈ I, ¬ (R i ⊆ boolSupp (fun x => W₁ x || W₂ x))) →
                      (∀ i ∈ I, ¬ (R i ⊆ boolSupp W₂)) := by
                    intro W₂ h i hi hsub
                    apply h i hi
                    intro u hu
                    have hmem : u ∈ boolSupp W₂ := hsub hu
                    rw [mem_boolSupp] at hmem ⊢
                    simp [hmem]
                  have hm := bernoulliProb_mono
                    (unionBias_bounds (le_of_lt hq0) hq1 (r + n₂)).1
                    (unionBias_bounds (le_of_lt hq0) hq1 (r + n₂)).2 himp
                  exact le_trans hm ihr
                · simp only [hBW, ↓reduceIte]
                  have hgood : (1 - (1 / 8 : ℝ) ^ s) * (I.card : ℝ) ≤
                      ((I.filter (fun i => ¬ BadStep I R s W₁ i)).card : ℝ) := by
                    simpa [BadW] using le_of_not_gt hBW
                  obtain ⟨R', hI'ne, _, hR'w, hR'cov, hR'sp⟩ :=
                    rao_single_round_goodW_witness I R κ_cur w W₁ hI hw1
                      (le_of_lt hκ_cur_pos) hsp hgood
                  let I' := I.filter (fun i => ¬ BadStep I R s W₁ i)
                  have himp : ∀ W₂,
                      (∀ i ∈ I, ¬ (R i ⊆ boolSupp (fun x => W₁ x || W₂ x))) →
                      (∀ i ∈ I', ¬ (R' i ⊆ boolSupp W₂)) := by
                    intro W₂ h i hi hR'W₂
                    obtain ⟨j, hjI, hj_sub⟩ := hR'cov i hi
                    apply h j hjI
                    intro u hu
                    rcases Finset.mem_union.mp (hj_sub hu) with hR'u | hW₁u
                    · have hm := (mem_boolSupp W₂ u).mp (hR'W₂ hR'u)
                      rw [mem_boolSupp]; simp [hm]
                    · have hm := (mem_boolSupp W₁ u).mp hW₁u
                      rw [mem_boolSupp]; simp [hm]
                  have hm := bernoulliProb_mono
                    (unionBias_bounds (le_of_lt hq0) hq1 (r + n₂)).1
                    (unionBias_bounds (le_of_lt hq0) hq1 (r + n₂)).2 himp
                  have hanti : bernoulliProb (unionBias q (r + n₂))
                        (fun W₂ => ∀ i ∈ I', ¬ (R' i ⊆ boolSupp W₂)) ≤
                      avoidProb I' R' q n₂ :=
                    avoidProb_antimono_n I' R' (le_of_lt hq0) hq1 (Nat.le_add_left n₂ r)
                  have hih_step := ih (w / 2) hhalf_lt I' R' κ
                    ((1 - (1 / 8 : ℝ) ^ s) * κ_cur) q B hI'ne hκ
                    (kappa_drop_step (le_of_lt hκ) hw1 hκ_cur) hq0 hq1 hqκ hR'w hR'sp
                  exact le_trans hm (le_trans hanti hih_step)
              calc
                ∑ W₁ : ι → Bool, bernoulliWeight q W₁ *
                    bernoulliProb (unionBias q (r + n₂))
                      (fun W₂ => ∀ i ∈ I, ¬ (R i ⊆ boolSupp (fun x => W₁ x || W₂ x)))
                    ≤ ∑ W₁ : ι → Bool, bernoulliWeight q W₁ *
                        (if BadW W₁ then ((1 / 2 : ℝ) ^ s) ^ r + tailErr (w / 2) B
                         else tailErr (w / 2) B) := by
                      refine Finset.sum_le_sum fun W₁ _ => ?_
                      exact mul_le_mul_of_nonneg_left (hstep_W W₁)
                        (bernoulliWeight_nonneg (le_of_lt hq0) hq1 W₁)
                _ = ∑ W₁ : ι → Bool,
                      ((if BadW W₁ then bernoulliWeight q W₁ else 0) * ((1 / 2 : ℝ) ^ s) ^ r +
                        bernoulliWeight q W₁ * tailErr (w / 2) B) := by
                      refine Finset.sum_congr rfl fun W₁ _ => ?_
                      by_cases hBW : BadW W₁
                      · simp [hBW]; ring
                      · simp [hBW]
                _ = bernoulliProb q BadW * ((1 / 2 : ℝ) ^ s) ^ r + tailErr (w / 2) B := by
                      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
                        sum_bernoulliWeight, one_mul]
                      congr 1
                _ ≤ (1 / 2 : ℝ) ^ s * ((1 / 2 : ℝ) ^ s) ^ r + tailErr (w / 2) B := by
                      have hp_nn : 0 ≤ ((1 / 2 : ℝ) ^ s) ^ r := by positivity
                      linarith [mul_le_mul_of_nonneg_right hBadW_prob hp_nn]
                _ = ((1 / 2 : ℝ) ^ s) ^ (r + 1) + tailErr (w / 2) B := by
                      rw [pow_succ']
        rw [triesReq_pos_eq hw1 B, tailErr_pos_eq hw1 B]
        have hstep_ret : ((1 / 2 : ℝ) ^ s) ^ retriesAt w B ≤ (1 / 2 : ℝ) ^ (B + halvingDepth w + 1) :=
          half_pow_retriesAt_le hw1 B
        linarith [hinner_bound (retriesAt w B), hstep_ret]

/-- **Discrete-Log ALWZ / Rao Spread Lemma (`alwz_rao_spread_lemma_nat`):**
For every nonempty `κ`-spread family `F : Finset (Finset ι)` of sets of size `≤ w` (`w ≥ 1`),
`p ∈ (0, 1]`, and `B : Nat`, if `8192 * (triesReq w B : ℝ) ≤ p * κ`, then
`IsRobustSunflower F p ((1 / 2 : ℝ) ^ B)`. -/
theorem alwz_rao_spread_lemma_nat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Finset (Finset ι)) (κ p : ℝ) (w B : Nat)
    (hF : F.Nonempty) (hw : 1 ≤ w) (hp0 : 0 < p) (hp1 : p ≤ 1) (hκ : 0 < κ)
    (hcard : ∀ S ∈ F, S.card ≤ w) (hsp : IsSpread F κ)
    (hspread_req : 8192 * (triesReq w B : ℝ) ≤ p * κ) :
    IsRobustSunflower F p ((1 / 2 : ℝ) ^ B) := by
  let N : Nat := triesReq w B
  have hN1 : 1 ≤ N := one_le_triesReq hw B
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1
  let q : ℝ := p / (N : ℝ)
  have hq0 : 0 < q := div_pos hp0 hNpos
  have hq1 : q ≤ 1 := (div_le_one hNpos).mpr (by
    have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    linarith)
  have hqκ : 4096 ≤ q * (κ / 2) := by
    have hmul : 8192 * (N : ℝ) ≤ p * κ := hspread_req
    rw [show q * (κ / 2) = (p * κ) / (2 * (N : ℝ)) by dsimp [q]; ring]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hdrop : (1 / 2 + dropMass w) * κ ≤ κ := by
    have hdm := dropMass_le_two_sevenths w
    nlinarith
  have havoid : avoidProb F id q N ≤ (1 / 2 : ℝ) ^ B :=
    le_trans (avoidProb_multi_round_aux w F id κ κ q B hF hκ hdrop hq0 hq1 hqκ hcard
      ((isSpread_iff_isSpreadFn F κ).mp hsp)) (tailErr_le w B)
  have hub_le_p : unionBias q N ≤ p := by
    calc
      unionBias q N ≤ (N : ℝ) * q := unionBias_le_mul (le_of_lt hq0) hq1 N
      _ = p := by dsimp [q]; field_simp [ne_of_gt hNpos]
  have hanti : bernoulliProb p (fun W => ∀ S ∈ F, ¬ (S ⊆ boolSupp W)) ≤
      avoidProb F id q N :=
    bernoulliProb_antimono_p (unionBias_bounds (le_of_lt hq0) hq1 N).1 hub_le_p hp1
      (isDecreasing_avoid F id)
  exact (isRobustSunflower_iff_complement F p ((1 / 2 : ℝ) ^ B)).mpr (le_trans hanti havoid)

private theorem real_log_two_ge_five_eighths : (5 / 8 : ℝ) ≤ Real.log 2 := by
  have hpow : (8 / 7 : ℝ) ^ 5 ≤ 2 := by norm_num
  have hinv : Real.log (7 / 8 : ℝ) ≤ 7 / 8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have hlog87 : (1 / 8 : ℝ) ≤ Real.log (8 / 7 : ℝ) := by
    have hinv_eq : (7 / 8 : ℝ) = (8 / 7 : ℝ)⁻¹ := by norm_num
    rw [hinv_eq, Real.log_inv] at hinv
    linarith
  have hpow_log : Real.log ((8 / 7 : ℝ) ^ 5) ≤ Real.log 2 :=
    Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hpow_log
  linarith

/-- **The ALWZ / Rao Spread Lemma (`alwz_rao_spread_lemma`):**
For every nonempty `κ`-spread family `F : Finset (Finset ι)` of sets of size at most `w`,
every `p ∈ (0, 1]`, and every `ε ∈ (0, 1]`, if
`262144 * (Real.log ((w + 1 : ℝ) / ε) + 1) ≤ p * κ`,
then `IsRobustSunflower F p ε`, i.e., `1 - ε ≤ bernoulliProb p (fun W => ∃ S ∈ F, S ⊆ boolSupp W)`. -/
theorem alwz_rao_spread_lemma {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Finset (Finset ι)) (κ p ε : ℝ) (w : Nat)
    (hF : F.Nonempty) (hp0 : 0 < p) (hp1 : p ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hκ : 0 < κ) (hcard : ∀ S ∈ F, S.card ≤ w) (hsp : IsSpread F κ)
    (hspread_req : 262144 * (Real.log (((w + 1 : Nat) : ℝ) / ε) + 1) ≤ p * κ) :
    IsRobustSunflower F p ε := by
  by_cases hw0 : w = 0
  · subst hw0
    obtain ⟨S0, hS0⟩ := hF
    have hS0e : S0 = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hcard S0 hS0))
    have hhit : (fun W : ι → Bool => ∃ S ∈ F, S ⊆ boolSupp W) = fun _ => True := by
      funext W
      exact propext ⟨fun _ => trivial, fun _ => ⟨S0, hS0, by simp [hS0e]⟩⟩
    unfold IsRobustSunflower
    rw [hhit, bernoulliProb_true]
    linarith
  · have hw1 : 1 ≤ w := by omega
    let B : Nat := Nat.clog 2 (Nat.ceil (2 / ε))
    have h2ε_gt2 : (2 : ℝ) ≤ 2 / ε := by
      have : 2 * ε ≤ 2 := by linarith
      exact (le_div_iff₀ hε0).mpr (by linarith)
    have hceil_ge2 : 2 ≤ Nat.ceil (2 / ε) :=
      Nat.cast_le.mp (le_trans (by norm_num; exact h2ε_gt2) (Nat.le_ceil _))
    have hB_ge1 : 1 ≤ B := by
      dsimp [B]
      exact Nat.clog_pos (by norm_num) (by omega)
    have hB_pow : 2 / ε ≤ (2 : ℝ) ^ B := by
      have h1 : Nat.ceil (2 / ε) ≤ 2 ^ B := Nat.le_pow_clog (by norm_num) _
      have h2 : 2 / ε ≤ (Nat.ceil (2 / ε) : ℝ) := Nat.le_ceil _
      exact le_trans h2 (by exact_mod_cast h1)
    have hhalfB_le : (1 / 2 : ℝ) ^ B ≤ ε / 2 := by
      have hpos2B : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
      rw [one_div_pow, div_le_div_iff₀ hpos2B (by positivity), one_mul]
      have : 2 ≤ (2 : ℝ) ^ B * ε := (div_le_iff₀ hε0).mp hB_pow
      linarith
    have hBm1_lt : (2 : ℝ) ^ (B - 1) < 3 / ε := by
      have hnat : 2 ^ (B - 1) < Nat.ceil (2 / ε) :=
        Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
      have hreal1 : ((2 ^ (B - 1) : Nat) : ℝ) < (Nat.ceil (2 / ε) : ℝ) := by
        exact_mod_cast hnat
      have hreal2 : (Nat.ceil (2 / ε) : ℝ) < 2 / ε + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h1le : 1 ≤ 1 / ε := (one_le_div hε0).mpr hε1
      have h23 : 2 / ε + 1 ≤ 3 / ε := by
        have : 2 / ε + 1 = (2 + ε) / ε := by field_simp [ne_of_gt hε0]
        linarith [show (2 + ε) / ε ≤ 3 / ε from div_le_div_of_nonneg_right (by linarith) (le_of_lt hε0)]
      push_cast at hreal1
      linarith
    have hlog2 : (5 / 8 : ℝ) ≤ Real.log 2 := real_log_two_ge_five_eighths
    have hlog_pos : 0 < Real.log 2 := by linarith
    have hB_real : (B : ℝ) ≤ (8 / 5 : ℝ) * Real.log (3 / ε) + 1 := by
      have hlog_cmp : ((B - 1 : Nat) : ℝ) * Real.log 2 < Real.log (3 / ε) := by
        have hpos1 : 0 < (2 : ℝ) ^ (B - 1) := by positivity
        have hlt := Real.log_lt_log hpos1 hBm1_lt
        rwa [Real.log_pow] at hlt
      have hBm1_cast : ((B - 1 : Nat) : ℝ) = (B : ℝ) - 1 := by
        rw [Nat.cast_sub hB_ge1]; norm_num
      rw [hBm1_cast] at hlog_cmp
      have hstep : (B : ℝ) - 1 ≤ (8 / 5 : ℝ) * Real.log (3 / ε) := by
        have hnn : 0 ≤ Real.log (3 / ε) := by
          apply Real.log_nonneg
          have : 1 ≤ 3 / ε := (one_le_div hε0).mpr (by linarith)
          exact this
        nlinarith
      linarith
    have hlog_w : (Nat.log 2 (w + 1) : ℝ) ≤ (8 / 5 : ℝ) * Real.log ((w + 1 : Nat) : ℝ) := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 (w + 1)) ≤ ((w + 1 : Nat) : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : w + 1 ≠ 0)
      have hlog_le : (Nat.log 2 (w + 1) : ℝ) * Real.log 2 ≤ Real.log ((w + 1 : Nat) : ℝ) := by
        have hpos : 0 < (2 : ℝ) ^ (Nat.log 2 (w + 1)) := by positivity
        have := Real.log_le_log hpos hpow
        rwa [Real.log_pow] at this
      have hnn : 0 ≤ Real.log ((w + 1 : Nat) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ w + 1))
      nlinarith
    let L : ℝ := Real.log (((w + 1 : Nat) : ℝ) / ε)
    have hL_nn : 0 ≤ L := by
      apply Real.log_nonneg
      exact (one_le_div hε0).mpr (by
        have h1 : (1 : ℝ) ≤ ((w + 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 1 ≤ w + 1)
        linarith)
    have hlog_w_le : Real.log ((w + 1 : Nat) : ℝ) ≤ L := by
      apply Real.log_le_log (by positivity)
      exact le_div_iff₀ hε0 |>.mpr (mul_le_of_le_one_right (by positivity) hε1)
    have hlog_3ε : Real.log (3 / ε) ≤ 2 + L := by
      have hlog3 : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
        linarith
      have hlog_1ε : Real.log (1 / ε) ≤ L := by
        apply Real.log_le_log (by positivity)
        exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ w + 1)) (le_of_lt hε0)
      have hsplit : Real.log (3 / ε) = Real.log 3 + Real.log (1 / ε) := by
        rw [show (3 / ε : ℝ) = 3 * (1 / ε) by ring, Real.log_mul (by norm_num) (by positivity)]
      linarith
    have htries : (triesReq w B : ℝ) ≤ 30 * (L + 1) := by
      have htr := triesReq_le w B
      push_cast at htr
      linarith
    have h8192 : 8192 * (triesReq w B : ℝ) ≤ p * κ := by
      calc
        8192 * (triesReq w B : ℝ) ≤ 8192 * (30 * (L + 1)) := by linarith
        _ ≤ 262144 * (L + 1) := by linarith
        _ ≤ p * κ := hspread_req
    have hrob := alwz_rao_spread_lemma_nat F κ p w B hF hw1 hp0 hp1 hκ hcard hsp h8192
    unfold IsRobustSunflower at hrob ⊢
    linarith

/-! ## Section 2: Improved Robust Sunflower Theorem -/

/-- **ALWZ / Rao Improved Robust Sunflower Theorem (`alwz_robust_sunflower_bound`):**
Every family `F : Finset (Finset ι)` of sets of size at most `w` with
`max 1 (262144 * (Real.log ((w + 1) / ε) + 1) / p) ^ w < F.card`
contains a core `T` (`T.card < w`) whose restricted link family `F_T` is a `(p, ε)`-robust
sunflower with `κ ^ (w - T.card) < F_T.card`. -/
theorem alwz_robust_sunflower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Finset (Finset ι)) (p ε : ℝ) (w : Nat)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hcard : ∀ S ∈ F, S.card ≤ w)
    (hbig : (max 1 (262144 * (Real.log (((w + 1 : Nat) : ℝ) / ε) + 1) / p)) ^ w < (F.card : ℝ)) :
    ∃ T : Finset ι,
      T.card < w ∧
      (F.filter (T ⊆ ·)).Nonempty ∧
      IsRobustSunflower ((F.filter (T ⊆ ·)).image (· \ T)) p ε := by
  let κ : ℝ := max 1 (262144 * (Real.log (((w + 1 : Nat) : ℝ) / ε) + 1) / p)
  have hκ1 : 1 ≤ κ := le_max_left _ _
  have hκ0 : 0 < κ := lt_of_lt_of_le zero_lt_one hκ1
  obtain ⟨T, hTw, hTne, hF_T_big, hF_T_card, hF_T_sp⟩ :=
    spread_reduction_core_width F κ w hκ1 hcard hbig
  let F_T := (F.filter (T ⊆ ·)).image (· \ T)
  have hF_T_ne : F_T.Nonempty := by
    obtain ⟨S, hS⟩ := hTne
    exact ⟨S \ T, Finset.mem_image.mpr ⟨S, hS, rfl⟩⟩
  have hκ_req : 262144 * (Real.log (((w - T.card + 1 : Nat) : ℝ) / ε) + 1) ≤ p * κ := by
    have hlog_le : Real.log (((w - T.card + 1 : Nat) : ℝ) / ε) ≤
        Real.log (((w + 1 : Nat) : ℝ) / ε) := by
      apply Real.log_le_log (by positivity)
      apply div_le_div_of_nonneg_right _ (le_of_lt hε0)
      exact_mod_cast (by omega : w - T.card + 1 ≤ w + 1)
    have hκ_ge : 262144 * (Real.log (((w + 1 : Nat) : ℝ) / ε) + 1) / p ≤ κ := le_max_right _ _
    have hmul := (div_le_iff₀ hp0).mp hκ_ge
    linarith
  exact ⟨T, hTw, hTne, alwz_rao_spread_lemma F_T κ p ε (w - T.card)
    hF_T_ne hp0 hp1 hε0 hε1 hκ0 hF_T_card hF_T_sp hκ_req⟩

/-! ## Section 3: Improved Classical Sunflower Lemma and Asymptotic Erdős–Rado Separation -/

private theorem bernoulliProb_uniform_coloring {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : Nat) (hm : 1 ≤ m) (k : Fin m) (E : (ι → Bool) → Prop) [DecidablePred E] :
    ((Finset.univ.filter (fun c : ι → Fin m => E (fun u => decide (c u = k)))).card : ℝ) /
      (m : ℝ) ^ Fintype.card ι = bernoulliProb (1 / (m : ℝ)) E := by
  classical
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_pow_ne : (m : ℝ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (ne_of_gt hmpos)
  let proj (c : ι → Fin m) : ι → Bool := fun u => decide (c u = k)
  have hsum_fibers :
      ((Finset.univ.filter (fun c : ι → Fin m => E (proj c))).card : ℝ) =
        ∑ W : ι → Bool, if E W then
          ((Finset.univ.filter (fun c : ι → Fin m => proj c = W)).card : ℝ) else 0 := by
    have hmap : Finset.univ.filter (fun c : ι → Fin m => E (proj c)) =
        (Finset.univ.filter E).biUnion
          (fun W => Finset.univ.filter (fun c : ι → Fin m => proj c = W)) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro hc
        exact ⟨proj c, hc, rfl⟩
      · rintro ⟨W, hEW, rfl⟩
        exact hEW
    rw [hmap, Finset.card_biUnion]
    · push_cast
      rw [← Finset.sum_filter]
    · intro W₁ _ W₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      have h1 := (Finset.mem_filter.mp hc₁).2
      have h2 := (Finset.mem_filter.mp hc₂).2
      exact hne (h1.symm.trans h2)
  have hfiber_card : ∀ W : ι → Bool,
      ((Finset.univ.filter (fun c : ι → Fin m => proj c = W)).card : ℝ) /
        (m : ℝ) ^ Fintype.card ι = bernoulliWeight (1 / (m : ℝ)) W := by
    intro W
    have heq_type :
        (Finset.univ.filter (fun c : ι → Fin m => proj c = W)).card =
          Fintype.card (∀ u : ι, {b : Fin m // decide (b = k) = W u}) := by
      let φ : {c : ι → Fin m // c ∈ Finset.univ.filter (fun c => proj c = W)} ≃
          (∀ u : ι, {b : Fin m // decide (b = k) = W u}) :=
        { toFun := fun ⟨c, hc⟩ u =>
            ⟨c u, congrFun (Finset.mem_filter.mp hc).2 u⟩
          invFun := fun f =>
            ⟨fun u => (f u).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              funext fun u => (f u).2⟩⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
      rw [← Fintype.card_coe (Finset.univ.filter (fun c : ι → Fin m => proj c = W))]
      exact Fintype.card_congr φ
    rw [heq_type, Fintype.card_pi]
    push_cast
    have hpow_prod : (m : ℝ) ^ Fintype.card ι = ∏ _u : ι, (m : ℝ) := by
      simp
    rw [hpow_prod, ← Finset.prod_div_distrib]
    unfold bernoulliWeight
    refine Finset.prod_congr rfl fun u _ => ?_
    have hsub_card :
        (Fintype.card {b : Fin m // decide (b = k) = W u} : ℝ) =
          if W u then 1 else (m : ℝ) - 1 := by
      have hfc : Fintype.card {b : Fin m // decide (b = k) = W u} =
          (Finset.univ.filter (fun b : Fin m => decide (b = k) = W u)).card :=
        Fintype.card_subtype _
      rw [hfc]
      cases hWu : W u
      · have hfilt : Finset.univ.filter (fun b : Fin m => decide (b = k) = false) =
            Finset.univ.erase k := by
          ext b; simp [Finset.mem_erase]
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
        rw [Nat.cast_sub hm, Nat.cast_one]
        simp
      · have hfilt : Finset.univ.filter (fun b : Fin m => decide (b = k) = true) = {k} := by
          ext b; simp
        rw [hfilt, Finset.card_singleton]
        simp
    rw [hsub_card]
    cases W u
    · simp only [Bool.false_eq_true, ↓reduceIte]
      field_simp [ne_of_gt hmpos]
    · simp only [↓reduceIte]
  rw [hsum_fibers, Finset.sum_div]
  unfold bernoulliProb
  refine Finset.sum_congr rfl fun W _ => ?_
  by_cases hEW : E W
  · simp only [hEW, ↓reduceIte]
    exact hfiber_card W
  · simp [hEW]

private theorem subset_lifting_from_finset_univ {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (U : Finset α) (hFU : ∀ S ∈ F, S ⊆ U) :
    ∃ (F' : Finset (Finset {x : α // x ∈ U})),
      F'.card = F.card ∧
      (∀ A ∈ F', ∃ S ∈ F, A.image Subtype.val = S ∧ A.card = S.card) ∧
      (∀ S ∈ F, ∃ A ∈ F', A.image Subtype.val = S) := by
  classical
  let liftSet (S : Finset α) : Finset {x : α // x ∈ U} :=
    Finset.univ.filter fun u => u.val ∈ S
  have hlift_img : ∀ S ∈ F, (liftSet S).image Subtype.val = S := by
    intro S hS
    ext x
    simp only [liftSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
    constructor
    · rintro ⟨a, _, haS, rfl⟩; exact haS
    · intro hxS; exact ⟨x, hFU S hS hxS, hxS, rfl⟩
  have hinj : Set.InjOn liftSet (F : Set (Finset α)) := by
    intro S₁ hS₁ S₂ hS₂ heq
    have h1 := hlift_img S₁ (Finset.mem_coe.mp hS₁)
    have h2 := hlift_img S₂ (Finset.mem_coe.mp hS₂)
    rw [← h1, ← h2, heq]
  refine ⟨F.image liftSet, Finset.card_image_of_injOn hinj, ?_, ?_⟩
  · intro A hA
    obtain ⟨S, hSF, rfl⟩ := Finset.mem_image.mp hA
    refine ⟨S, hSF, hlift_img S hSF, ?_⟩
    have hcard_eq : ((liftSet S).image Subtype.val).card = (liftSet S).card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    rw [← hcard_eq, hlift_img S hSF]
  · intro S hSF
    exact ⟨liftSet S, Finset.mem_image.mpr ⟨S, hSF, rfl⟩, hlift_img S hSF⟩

/-- **Improved Classical Sunflower Lemma (`alwz_improved_sunflower_lemma`):**
Any finite family `F : Finset (Finset α)` of sets of cardinality at most `w` satisfying
`((2097152 : ℝ) * r * (Real.log (w + 1) + 1)) ^ w < F.card` (with `1 ≤ r`) contains an
`r`-petal sunflower (`∃ S ⊆ F, ∃ core, S.card = r ∧ IsSunflower S core`). -/
theorem alwz_improved_sunflower_lemma {α : Type*} [DecidableEq α]
    (r w : Nat) (hr : 1 ≤ r) (F : Finset (Finset α))
    (hcard : ∀ S ∈ F, S.card ≤ w)
    (hbig : ((2097152 : ℝ) * (r : ℝ) * (Real.log ((w + 1 : Nat) : ℝ) + 1)) ^ w < (F.card : ℝ)) :
    ∃ S ⊆ F, ∃ core : Finset α, S.card = r ∧ IsSunflower S core := by
  classical
  by_cases hw0 : w = 0
  · subst hw0
    simp only [pow_zero] at hbig
    have hF_le1 : F.card ≤ 1 := by
      have hsub : F ⊆ {∅} := by
        intro S hS
        exact Finset.mem_singleton.mpr (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hcard S hS)))
      exact (Finset.card_le_card hsub).trans (by simp)
    have hlt1 : (1 : ℝ) < (1 : ℝ) := lt_of_lt_of_le hbig (by exact_mod_cast hF_le1)
    exact False.elim (lt_irrefl (1 : ℝ) hlt1)
  have hw1 : 1 ≤ w := by omega
  rcases eq_or_lt_of_le hr with rfl | hr2
  · have hpos : 0 < (F.card : ℝ) := by
      have h0 : 0 ≤ ((2097152 : ℝ) * ((1 : Nat) : ℝ) *
          (Real.log ((w + 1 : Nat) : ℝ) + 1)) ^ w := by positivity
      linarith
    obtain ⟨A, hAF⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
    refine ⟨{A}, Finset.singleton_subset_iff.mpr hAF, A, Finset.card_singleton A, ?_⟩
    intro X hX Y hY hne
    rw [Finset.mem_singleton.mp hX, Finset.mem_singleton.mp hY] at hne
    exact False.elim (hne rfl)
  -- Main case: `2 ≤ r` and `1 ≤ w`.
  let U : Finset α := F.biUnion id
  have hFU : ∀ S ∈ F, S ⊆ U := fun S hS x hx => Finset.mem_biUnion.mpr ⟨S, hS, hx⟩
  obtain ⟨F_U, hF_U_card, hF_U_img, hF_U_back⟩ := subset_lifting_from_finset_univ F U hFU
  let ι := {x : α // x ∈ U}
  have hcard_U : ∀ A ∈ F_U, A.card ≤ w := by
    intro A hA
    obtain ⟨S, hSF, _, heq⟩ := hF_U_img A hA
    rw [heq]
    exact hcard S hSF
  let κ₀ : ℝ := 262144 * (2 * (r : ℝ)) * (Real.log (2 * ((w + 1 : Nat) : ℝ)) + 1)
  let κ : ℝ := 2 * κ₀
  have hlog2w_le : Real.log (2 * ((w + 1 : Nat) : ℝ)) + 1 ≤
      2 * (Real.log ((w + 1 : Nat) : ℝ) + 1) := by
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hlog_w_nn : 0 ≤ Real.log ((w + 1 : Nat) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ w + 1))
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hκ_le : κ ≤ (2097152 : ℝ) * (r : ℝ) * (Real.log ((w + 1 : Nat) : ℝ) + 1) := by
    dsimp [κ, κ₀]
    nlinarith
  have hκ0_ge : 4 ≤ κ₀ := by
    have hlog_pos : 0 ≤ Real.log (2 * ((w + 1 : Nat) : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * (w + 1)))
    have hr_real : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    dsimp [κ₀]
    nlinarith
  have hκ1 : 1 ≤ κ := by dsimp [κ]; linarith
  have hκ_pos : 0 < κ := by linarith
  have hbig_U : κ ^ w < (F_U.card : ℝ) := by
    have hpow_le : κ ^ w ≤
        ((2097152 : ℝ) * (r : ℝ) * (Real.log ((w + 1 : Nat) : ℝ) + 1)) ^ w :=
      pow_le_pow_left₀ (le_of_lt hκ_pos) hκ_le w
    rw [hF_U_card]
    exact lt_of_le_of_lt hpow_le hbig
  obtain ⟨T_U, hTw, hTne, hFT_big, hFT_card, hFT_sp⟩ :=
    spread_reduction_core_width F_U κ w hκ1 hcard_U hbig_U
  let FT := (F_U.filter (T_U ⊆ ·)).image (· \ T_U)
  let FT' := FT.erase ∅
  have hFT_ge3 : 3 ≤ FT.card := by
    have h8_lt : (8 : ℝ) ≤ κ ^ (w - T_U.card) := by
      have hwT : 1 ≤ w - T_U.card := by omega
      have hκ8 : (8 : ℝ) ≤ κ := by dsimp [κ]; linarith
      calc
        (8 : ℝ) = (8 : ℝ) ^ 1 := (pow_one 8).symm
        _ ≤ κ ^ 1 := by simpa using hκ8
        _ ≤ κ ^ (w - T_U.card) := pow_le_pow_right₀ hκ1 hwT
    have hgt8 : (8 : ℝ) < (FT.card : ℝ) := lt_of_le_of_lt h8_lt hFT_big
    exact_mod_cast (by linarith : (3 : ℝ) ≤ (FT.card : ℝ))
  have hFT'_card : FT.card ≤ 2 * FT'.card := by
    have hle : FT.card - 1 ≤ FT'.card := Finset.pred_card_le_card_erase
    omega
  have hFT'_ne : FT'.Nonempty := by
    rw [← Finset.card_pos]
    omega
  have hFT'_nonempty_mem : ∀ A ∈ FT', A.Nonempty := by
    intro A hA
    exact Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hA).1
  have hFT'_width : ∀ A ∈ FT', A.card ≤ w - T_U.card :=
    fun A hA => hFT_card A (Finset.mem_of_mem_erase hA)
  have hFT'_sp : IsSpread FT' κ₀ := by
    rw [isSpread_iff_nonempty]
    intro R hR
    have hRpos : 1 ≤ R.card := Finset.card_pos.mpr hR
    have hfilt : (FT'.filter (R ⊆ ·)).card ≤ (FT.filter (R ⊆ ·)).card := by
      refine Finset.card_le_card fun A hA => ?_
      have hA' := Finset.mem_filter.mp hA
      exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hA'.1, hA'.2⟩
    have hκ0_nn : 0 ≤ κ₀ := by linarith
    have hpow_le : 2 * κ₀ ^ R.card ≤ κ ^ R.card := by
      have hmul2 : κ ^ R.card = (2 : ℝ) ^ R.card * κ₀ ^ R.card := by
        dsimp [κ]; rw [mul_pow]
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ R.card := by
        calc
          (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ R.card := pow_le_pow_right₀ (by norm_num) hRpos
      rw [hmul2]
      exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hκ0_nn R.card)
    have hspFT := hFT_sp R
    calc
      ((FT'.filter (R ⊆ ·)).card : ℝ) * κ₀ ^ R.card
          ≤ ((FT.filter (R ⊆ ·)).card : ℝ) * κ₀ ^ R.card :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hfilt) (pow_nonneg hκ0_nn R.card)
      _ = (1 / 2 : ℝ) * (((FT.filter (R ⊆ ·)).card : ℝ) * (2 * κ₀ ^ R.card)) := by ring
      _ ≤ (1 / 2 : ℝ) * (((FT.filter (R ⊆ ·)).card : ℝ) * κ ^ R.card) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (FT.card : ℝ) := mul_le_mul_of_nonneg_left hspFT (by norm_num)
      _ ≤ (FT'.card : ℝ) := by
          have : (FT.card : ℝ) ≤ 2 * (FT'.card : ℝ) := by exact_mod_cast hFT'_card
          linarith
  -- Apply the spread lemma at `p = 1 / (2 * r)` and `ε = 1 / 2`.
  let m : Nat := 2 * r
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  let p : ℝ := 1 / (m : ℝ)
  have hp0 : 0 < p := by dsimp [p, m]; positivity
  have hp1 : p ≤ 1 := by
    dsimp [p, m]
    exact div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ 2 * r)) (by positivity)
  have hreq : 262144 * (Real.log (((w - T_U.card + 1 : Nat) : ℝ) / (1 / 2)) + 1) ≤ p * κ₀ := by
    have hlog_le : Real.log (((w - T_U.card + 1 : Nat) : ℝ) / (1 / 2)) ≤
        Real.log (2 * ((w + 1 : Nat) : ℝ)) := by
      have hdiv_pos : 0 < ((w - T_U.card + 1 : Nat) : ℝ) / (1 / 2 : ℝ) := by positivity
      apply Real.log_le_log hdiv_pos
      rw [div_eq_mul_inv, show ((1 / 2 : ℝ)⁻¹) = 2 by norm_num, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : w - T_U.card + 1 ≤ w + 1))
        (by norm_num)
    have hpκ : p * κ₀ = 262144 * (Real.log (2 * ((w + 1 : Nat) : ℝ)) + 1) := by
      have hmne : (m : ℝ) ≠ 0 := by positivity
      dsimp [p, m, κ₀]
      push_cast
      field_simp
    rw [hpκ]
    linarith
  have hrob : IsRobustSunflower FT' p (1 / 2) :=
    alwz_rao_spread_lemma FT' κ₀ p (1 / 2) (w - T_U.card) hFT'_ne hp0 hp1 (by norm_num)
      (by norm_num) (by linarith) hFT'_width hFT'_sp hreq
  have hhalf_prob : (1 / 2 : ℝ) ≤ bernoulliProb p (fun W => ∃ A ∈ FT', A ⊆ boolSupp W) := by
    unfold IsRobustSunflower at hrob
    linarith
  -- Expected number of good color classes over uniform `c : ι → Fin m` is at least `r`.
  let proj (c : ι → Fin m) (k : Fin m) : ι → Bool := fun u => decide (c u = k)
  let goodK (c : ι → Fin m) : Finset (Fin m) :=
    Finset.univ.filter fun k => ∃ A ∈ FT', A ⊆ boolSupp (proj c k)
  have hsum_colorings :
      (r : ℝ) * (m : ℝ) ^ Fintype.card ι ≤
        ∑ c : ι → Fin m, ((goodK c).card : ℝ) := by
    have hswap :
        ∑ c : ι → Fin m, ((goodK c).card : ℝ) =
          ∑ k : Fin m,
            ((Finset.univ.filter (fun c : ι → Fin m =>
              ∃ A ∈ FT', A ⊆ boolSupp (proj c k))).card : ℝ) := by
      simp_rw [goodK, Finset.card_filter, Nat.cast_sum]
      rw [Finset.sum_comm]
    have hterm_ge : ∀ k : Fin m,
        (1 / 2 : ℝ) * (m : ℝ) ^ Fintype.card ι ≤
          ((Finset.univ.filter (fun c : ι → Fin m =>
            ∃ A ∈ FT', A ⊆ boolSupp (proj c k))).card : ℝ) := by
      intro k
      have heq := bernoulliProb_uniform_coloring (ι := ι) m hm1 k
        (fun W => ∃ A ∈ FT', A ⊆ boolSupp W)
      have hpow_pos : (0 : ℝ) < (m : ℝ) ^ Fintype.card ι := by positivity
      have h12 : (1 / 2 : ℝ) ≤
          ((Finset.univ.filter (fun c : ι → Fin m =>
            ∃ A ∈ FT', A ⊆ boolSupp (proj c k))).card : ℝ) / (m : ℝ) ^ Fintype.card ι := by
        rw [heq]; exact hhalf_prob
      exact (le_div_iff₀ hpow_pos).mp h12
    rw [hswap]
    calc
      (r : ℝ) * (m : ℝ) ^ Fintype.card ι
          = (m : ℝ) * ((1 / 2 : ℝ) * (m : ℝ) ^ Fintype.card ι) := by
            dsimp [m]; push_cast; ring
      _ = ∑ _k : Fin m, (1 / 2 : ℝ) * (m : ℝ) ^ Fintype.card ι := by simp
      _ ≤ ∑ k : Fin m,
            ((Finset.univ.filter (fun c : ι → Fin m =>
              ∃ A ∈ FT', A ⊆ boolSupp (proj c k))).card : ℝ) :=
            Finset.sum_le_sum fun k _ => hterm_ge k
  have hex_c : ∃ c : ι → Fin m, r ≤ (goodK c).card := by
    by_contra hno
    push Not at hno
    have hlt : ∑ c : ι → Fin m, ((goodK c).card : ℝ) <
        (r : ℝ) * (m : ℝ) ^ Fintype.card ι := by
      have hterm_lt : ∀ c : ι → Fin m, ((goodK c).card : ℝ) < (r : ℝ) :=
        fun c => by exact_mod_cast hno c
      have hne : (Finset.univ : Finset (ι → Fin m)).Nonempty :=
        ⟨fun _ => ⟨0, by omega⟩, Finset.mem_univ _⟩
      have hsum_lt := Finset.sum_lt_sum_of_nonempty hne (fun c _ => hterm_lt c)
      simpa [Fintype.card_fun, Fintype.card_fin, mul_comm] using hsum_lt
    linarith
  obtain ⟨c, hc⟩ := hex_c
  obtain ⟨K, hKsub, hKcard⟩ := Finset.exists_subset_card_eq hc
  have hpick : ∀ k : Fin m, k ∈ K → ∃ A ∈ FT', A ⊆ boolSupp (proj c k) :=
    fun k hk => (Finset.mem_filter.mp (hKsub hk)).2
  let petalU (k : Fin m) : Finset ι :=
    if hk : k ∈ K then Classical.choose (hpick k hk) else ∅
  have hpetalU_mem : ∀ k ∈ K, petalU k ∈ FT' := by
    intro k hk
    simpa [petalU, hk] using (Classical.choose_spec (hpick k hk)).1
  have hpetalU_col : ∀ k ∈ K, ∀ u ∈ petalU k, c u = k := by
    intro k hk u hu
    have hsub := (Classical.choose_spec (hpick k hk)).2
    have hu' : u ∈ boolSupp (proj c k) := hsub (by simpa [petalU, hk] using hu)
    simpa [proj] using (mem_boolSupp (proj c k) u).mp hu'
  have hpetalU_disj : ∀ k₁ ∈ K, ∀ k₂ ∈ K, k₁ ≠ k₂ → Disjoint (petalU k₁) (petalU k₂) := by
    intro k₁ hk₁ k₂ hk₂ hne
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    exact hne ((hpetalU_col k₁ hk₁ u hu₁).symm.trans (hpetalU_col k₂ hk₂ u hu₂))
  let setU (k : Fin m) : Finset ι := petalU k ∪ T_U
  have hsetU_mem : ∀ k ∈ K, setU k ∈ F_U := by
    intro k hk
    have hFTm := Finset.mem_of_mem_erase (hpetalU_mem k hk)
    obtain ⟨B, hBF, hBeq⟩ := Finset.mem_image.mp hFTm
    have hBF' := Finset.mem_filter.mp hBF
    have hunion : (B \ T_U) ∪ T_U = B := Finset.sdiff_union_of_subset hBF'.2
    have hsub : petalU k = B \ T_U := hBeq.symm
    simpa [setU, hsub, hunion] using hBF'.1
  have hpetal_disj_T : ∀ k ∈ K, Disjoint (petalU k) T_U := by
    intro k hk
    have hFTm := Finset.mem_of_mem_erase (hpetalU_mem k hk)
    obtain ⟨B, _, hBeq⟩ := Finset.mem_image.mp hFTm
    rw [← hBeq]
    exact Finset.sdiff_disjoint
  have hsetU_inter : ∀ k₁ ∈ K, ∀ k₂ ∈ K, k₁ ≠ k₂ → setU k₁ ∩ setU k₂ = T_U := by
    intro k₁ hk₁ k₂ hk₂ hne
    ext u
    simp only [setU, Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hu₁ | huT, hu₂ | huT'⟩
      · exact False.elim (Finset.disjoint_left.mp (hpetalU_disj k₁ hk₁ k₂ hk₂ hne) hu₁ hu₂)
      · exact huT'
      · exact huT
      · exact huT
    · intro huT
      exact ⟨Or.inr huT, Or.inr huT⟩
  have hsetU_inj : Set.InjOn setU (K : Set (Fin m)) := by
    intro k₁ hk₁ k₂ hk₂ heq
    by_contra hne
    have h1 := hpetalU_mem k₁ (Finset.mem_coe.mp hk₁)
    obtain ⟨u₀, hu₀⟩ := hFT'_nonempty_mem _ h1
    have hu₀_in : u₀ ∈ setU k₁ := Finset.mem_union_left T_U hu₀
    have hu₀_in2 : u₀ ∈ setU k₂ := heq ▸ hu₀_in
    have hu₀_inter : u₀ ∈ setU k₁ ∩ setU k₂ := Finset.mem_inter.mpr ⟨hu₀_in, hu₀_in2⟩
    rw [hsetU_inter k₁ (Finset.mem_coe.mp hk₁) k₂ (Finset.mem_coe.mp hk₂) hne] at hu₀_inter
    exact Finset.disjoint_left.mp (hpetal_disj_T k₁ (Finset.mem_coe.mp hk₁)) hu₀ hu₀_inter
  let liftBack (A : Finset ι) : Finset α := A.image Subtype.val
  have hliftBack_inj : Set.InjOn liftBack (K.image setU : Set (Finset ι)) := by
    intro A₁ _ A₂ _ heq
    ext u
    have hmem : u.val ∈ liftBack A₁ ↔ u.val ∈ liftBack A₂ := by rw [heq]
    simpa [liftBack] using hmem
  let S : Finset (Finset α) := (K.image setU).image liftBack
  let core : Finset α := liftBack T_U
  have hS_sub : S ⊆ F := by
    intro X hX
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨X0, hX0F, hX0eq, _⟩ := hF_U_img (setU k) (hsetU_mem k hk)
    simpa [liftBack, hX0eq] using hX0F
  have hS_card : S.card = r := by
    rw [Finset.card_image_of_injOn hliftBack_inj, Finset.card_image_of_injOn hsetU_inj, hKcard]
  have hS_sun : IsSunflower S core := by
    intro X hX Y hY hneXY
    obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp hY
    obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hA₁
    obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.mp hA₂
    have hnek : k₁ ≠ k₂ := by
      intro heq
      subst heq
      exact hneXY rfl
    have himg_inter : liftBack (setU k₁) ∩ liftBack (setU k₂) = liftBack (setU k₁ ∩ setU k₂) := by
      ext x
      simp only [liftBack, Finset.mem_inter, Finset.mem_image]
      constructor
      · rintro ⟨⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, hu_eq⟩⟩
        have heq_u : u₁ = u₂ := Subtype.ext hu_eq.symm
        subst heq_u
        exact ⟨u₁, ⟨hu₁, hu₂⟩, rfl⟩
      · rintro ⟨u, ⟨hu₁, hu₂⟩, rfl⟩
        exact ⟨⟨u, hu₁, rfl⟩, ⟨u, hu₂, rfl⟩⟩
    rw [himg_inter, hsetU_inter k₁ hk₁ k₂ hk₂ hnek]
  exact ⟨S, hS_sub, core, hS_card, hS_sun⟩

/-- ALWZ `log(r * (w + 1))` corollary of `alwz_improved_sunflower_lemma`. -/
theorem alwz_improved_sunflower_lemma_log_rw {α : Type*} [DecidableEq α]
    (r w : Nat) (hr : 1 ≤ r) (F : Finset (Finset α))
    (hcard : ∀ S ∈ F, S.card ≤ w)
    (hbig : ((2097152 : ℝ) * (r : ℝ) * (Real.log ((r * (w + 1) : Nat) : ℝ) + 1)) ^ w <
      (F.card : ℝ)) :
    ∃ S ⊆ F, ∃ core : Finset α, S.card = r ∧ IsSunflower S core := by
  have hlog : Real.log ((w + 1 : Nat) : ℝ) ≤ Real.log ((r * (w + 1) : Nat) : ℝ) := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.le_mul_of_pos_left (w + 1) hr
  have hpow :
      ((2097152 : ℝ) * (r : ℝ) * (Real.log ((w + 1 : Nat) : ℝ) + 1)) ^ w ≤
        ((2097152 : ℝ) * (r : ℝ) * (Real.log ((r * (w + 1) : Nat) : ℝ) + 1)) ^ w := by
    refine pow_le_pow_left₀ ?_ ?_ w
    · have hnn : 0 ≤ Real.log ((w + 1 : Nat) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ w + 1))
      positivity
    · have hrnn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      nlinarith
  exact alwz_improved_sunflower_lemma r w hr F hcard (lt_of_le_of_lt hpow hbig)

private theorem nat_prod_ge_pow_const (s : Finset Nat) (f : Nat → Nat) (c : Nat)
    (hge : ∀ i ∈ s, c ≤ f i) : c ^ s.card ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, pow_succ']
      exact Nat.mul_le_mul (hge a (Finset.mem_insert_self a s))
        (ih fun i hi => hge i (Finset.mem_insert_of_mem hi))

private theorem nat_factorial_ge_half_pow :
    ∀ w : Nat, (w / 2) ^ ((w + 1) / 2) ≤ w.factorial := by
  intro w
  have hfact : w.factorial = ∏ i ∈ Finset.range w, (i + 1) := by
    induction w with
    | zero => simp
    | succ k ih => rw [Nat.factorial_succ, Finset.prod_range_succ, ih, mul_comm]
  rw [hfact]
  have hsub : Finset.Ico (w / 2) w ⊆ Finset.range w := by
    intro i hi
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  have hle_prod : ∏ i ∈ Finset.Ico (w / 2) w, (i + 1) ≤ ∏ i ∈ Finset.range w, (i + 1) :=
    Finset.prod_le_prod_of_subset_of_one_le hsub (fun _ _ _ => Nat.succ_pos _)
  have hge_term : ∀ i ∈ Finset.Ico (w / 2) w, w / 2 ≤ i + 1 := by
    intro i hi
    have := (Finset.mem_Ico.mp hi).1
    omega
  have hlow : (w / 2) ^ (Finset.Ico (w / 2) w).card ≤ ∏ i ∈ Finset.Ico (w / 2) w, (i + 1) :=
    nat_prod_ge_pow_const _ _ _ hge_term
  have hcard : (Finset.Ico (w / 2) w).card = (w + 1) / 2 := by
    rw [Nat.card_Ico]; omega
  rw [hcard] at hlow
  exact le_trans hlow hle_prod

private theorem real_log_add_one_le_four_fourth_root {u : ℝ} (hu : 1 ≤ u) :
    Real.log u + 1 ≤ 4 * Real.sqrt (Real.sqrt u) := by
  let z : ℝ := Real.sqrt (Real.sqrt u)
  have hz1 : 1 ≤ z := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hu)
  have hzpos : 0 < z := lt_of_lt_of_le zero_lt_one hz1
  have hz4 : z ^ 4 = u := by
    have hsq1 : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt (by linarith)
    have hsq2 : z ^ 2 = Real.sqrt u := Real.sq_sqrt (Real.sqrt_nonneg u)
    calc
      z ^ 4 = (z ^ 2) ^ 2 := by ring
      _ = (Real.sqrt u) ^ 2 := by rw [hsq2]
      _ = u := hsq1
  have hlog : Real.log u = 4 * Real.log z := by
    rw [← hz4, Real.log_pow]
    norm_num
  have hle : Real.log z ≤ z - 1 := Real.log_le_sub_one_of_pos hzpos
  linarith

private theorem nat_pow_lt_two_pow_large (K : Nat) :
    ∃ W₀ : Nat, ∀ w : Nat, W₀ ≤ w → (K : ℝ) ≤ (2 : ℝ) ^ w := by
  refine ⟨K, fun w hw => ?_⟩
  have h1 : K ≤ 2 ^ w := le_trans hw (Nat.le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_right
    (by norm_num) (le_refl w)))
  exact_mod_cast h1

/-- **Asymptotic Erdős–Rado Separation (`alwz_beats_erdos_rado`):**
For every polynomial/constant factor `C_mult` and petal count `r ≥ 2`, for all sufficiently large
uniform set widths `w ≥ W₀`, the improved ALWZ/BCW threshold
`(2097152 * r * (Real.log (w + 1) + 1)) ^ w` is strictly beaten by Erdős–Rado's
`w! * (r - 1) ^ w`, even after scaling by `C_mult`. -/
theorem alwz_beats_erdos_rado (C_mult r : Nat) (hr : 2 ≤ r) :
    ∃ W₀ : Nat, ∀ w : Nat, W₀ ≤ w →
      (C_mult : ℝ) * ((2097152 : ℝ) * (r : ℝ) * (Real.log ((w + 1 : Nat) : ℝ) + 1)) ^ w <
        (w.factorial : ℝ) * (((r - 1 : Nat) : ℝ) ^ w) := by
  let B₀ : Nat := 8388608 * r
  let A : Nat := B₀ ^ 4
  obtain ⟨Wc, hWc⟩ := nat_pow_lt_two_pow_large (C_mult ^ 4 + 1)
  refine ⟨max Wc (64 * A + 64), fun w hw => ?_⟩
  have hw_Wc : Wc ≤ w := le_trans (le_max_left _ _) hw
  have hw_big : 64 * A + 64 ≤ w := le_trans (le_max_right _ _) hw
  have hr1 : 1 ≤ ((r - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r - 1)
  have hLHS_nn : 0 ≤ (C_mult : ℝ) *
      ((2097152 : ℝ) * (r : ℝ) * (Real.log ((w + 1 : Nat) : ℝ) + 1)) ^ w := by
    have hlog_nn : 0 ≤ Real.log ((w + 1 : Nat) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ w + 1))
    positivity
  have hRHS_pos : 0 < (w.factorial : ℝ) * (((r - 1 : Nat) : ℝ) ^ w) := by positivity
  -- Prove `LHS ^ 4 < RHS ^ 4` and take 4th roots via `pow_lt_pow_iff_left₀`.
  have hpow4_lt :
      ((C_mult : ℝ) * ((2097152 : ℝ) * (r : ℝ) * (Real.log ((w + 1 : Nat) : ℝ) + 1)) ^ w) ^ 4 <
        ((w.factorial : ℝ) * (((r - 1 : Nat) : ℝ) ^ w)) ^ 4 := by
    have hlog_rt : Real.log ((w + 1 : Nat) : ℝ) + 1 ≤
        4 * Real.sqrt (Real.sqrt ((w + 1 : Nat) : ℝ)) :=
      real_log_add_one_le_four_fourth_root (by exact_mod_cast (by omega : 1 ≤ w + 1))
    have hbase_le : (2097152 : ℝ) * (r : ℝ) * (Real.log ((w + 1 : Nat) : ℝ) + 1) ≤
        (B₀ : ℝ) * Real.sqrt (Real.sqrt ((w + 1 : Nat) : ℝ)) := by
      have hrnn : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
      have hB0 : (B₀ : ℝ) = (8388608 : ℝ) * (r : ℝ) := by dsimp [B₀]; push_cast; ring
      rw [hB0]
      nlinarith
    have hlog_nn : 0 ≤ Real.log ((w + 1 : Nat) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ w + 1))
    have hbase_nn : 0 ≤ (2097152 : ℝ) * (r : ℝ) * (Real.log ((w + 1 : Nat) : ℝ) + 1) := by
      positivity
    have hpow_rt4 : (Real.sqrt (Real.sqrt ((w + 1 : Nat) : ℝ))) ^ 4 = ((w + 1 : Nat) : ℝ) := by
      have hw1 : (0 : ℝ) ≤ ((w + 1 : Nat) : ℝ) := by positivity
      calc
        (Real.sqrt (Real.sqrt ((w + 1 : Nat) : ℝ))) ^ 4
            = ((Real.sqrt (Real.sqrt ((w + 1 : Nat) : ℝ))) ^ 2) ^ 2 := by ring
        _ = (Real.sqrt ((w + 1 : Nat) : ℝ)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
        _ = ((w + 1 : Nat) : ℝ) := Real.sq_sqrt hw1
    have hLHS4_le :
        ((C_mult : ℝ) * ((2097152 : ℝ) * (r : ℝ) * (Real.log ((w + 1 : Nat) : ℝ) + 1)) ^ w) ^ 4 ≤
          (C_mult : ℝ) ^ 4 * ((A : ℝ) * ((w + 1 : Nat) : ℝ)) ^ w := by
      calc
        ((C_mult : ℝ) * ((2097152 : ℝ) * (r : ℝ) * (Real.log ((w + 1 : Nat) : ℝ) + 1)) ^ w) ^ 4
            = (C_mult : ℝ) ^ 4 *
                (((2097152 : ℝ) * (r : ℝ) * (Real.log ((w + 1 : Nat) : ℝ) + 1)) ^ 4) ^ w := by
              rw [mul_pow, ← pow_mul, mul_comm w 4, pow_mul]
        _ ≤ (C_mult : ℝ) ^ 4 *
              (((B₀ : ℝ) * Real.sqrt (Real.sqrt ((w + 1 : Nat) : ℝ))) ^ 4) ^ w := by
              gcongr
        _ = (C_mult : ℝ) ^ 4 * ((A : ℝ) * ((w + 1 : Nat) : ℝ)) ^ w := by
              rw [mul_pow, hpow_rt4]
              have hA : (A : ℝ) = (B₀ : ℝ) ^ 4 := by dsimp [A]; push_cast; rfl
              rw [hA]
    have hfact_lb : ((w / 2 : Nat) : ℝ) ^ (2 * w) ≤ (w.factorial : ℝ) ^ 4 := by
      have hnat : (w / 2) ^ (2 * w) ≤ w.factorial ^ 4 := by
        calc
          (w / 2) ^ (2 * w) ≤ (w / 2) ^ (4 * ((w + 1) / 2)) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          _ = ((w / 2) ^ ((w + 1) / 2)) ^ 4 := by rw [← pow_mul, mul_comm 4 _]
          _ ≤ w.factorial ^ 4 := Nat.pow_le_pow_left (nat_factorial_ge_half_pow w) 4
      exact_mod_cast hnat
    have hRHS4_ge : ((w / 2 : Nat) : ℝ) ^ (2 * w) ≤
        ((w.factorial : ℝ) * (((r - 1 : Nat) : ℝ) ^ w)) ^ 4 := by
      have h1 : 1 ≤ ((((r - 1 : Nat) : ℝ) ^ w) ^ 4) := one_le_pow₀ (one_le_pow₀ hr1)
      rw [mul_pow]
      nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) (w / 2)) (2 * w)]
    have hC4 : (C_mult : ℝ) ^ 4 < (2 : ℝ) ^ w := by
      have h2 := hWc w hw_Wc
      have hcast : (C_mult : ℝ) ^ 4 < ((C_mult ^ 4 + 1 : Nat) : ℝ) := by push_cast; linarith
      linarith
    have hstep_base : 4 * ((A : ℝ) * ((w + 1 : Nat) : ℝ)) ≤ ((w / 2 : Nat) : ℝ) ^ 2 := by
      have hnat : 4 * (A * (w + 1)) ≤ (w / 2) ^ 2 := by
        have hw2 : w ≤ 2 * (w / 2) + 1 := by omega
        have hsq : (w - 1) ^ 2 ≤ 4 * (w / 2) ^ 2 := by
          have : w - 1 ≤ 2 * (w / 2) := by omega
          calc
            (w - 1) ^ 2 ≤ (2 * (w / 2)) ^ 2 := Nat.pow_le_pow_left this 2
            _ = 4 * (w / 2) ^ 2 := by rw [Nat.mul_pow]
        have hlin : 16 * A * (w + 1) ≤ (w - 1) ^ 2 := by
          have hw10 : 64 ≤ w := by omega
          have h1 : 16 * A * (w + 1) ≤ 32 * A * (w - 1) := by
            have : w + 1 ≤ 2 * (w - 1) := by omega
            calc
              16 * A * (w + 1) ≤ 16 * A * (2 * (w - 1)) := Nat.mul_le_mul_left _ this
              _ = 32 * A * (w - 1) := by ring
          have h2 : 32 * A ≤ w - 1 := by omega
          have h3 : 32 * A * (w - 1) ≤ (w - 1) * (w - 1) := Nat.mul_le_mul_right _ h2
          rw [← Nat.pow_two] at h3
          exact le_trans h1 h3
        have h4 : 4 * (4 * (A * (w + 1))) ≤ 4 * (w / 2) ^ 2 := by
          have hmul : 4 * (4 * (A * (w + 1))) = 16 * A * (w + 1) := by ring
          rw [hmul]
          exact le_trans hlin hsq
        exact Nat.le_of_mul_le_mul_left h4 (by norm_num)
      exact_mod_cast hnat
    have hpow_step : (2 : ℝ) ^ w * ((A : ℝ) * ((w + 1 : Nat) : ℝ)) ^ w ≤
        ((w / 2 : Nat) : ℝ) ^ (2 * w) := by
      calc
        (2 : ℝ) ^ w * ((A : ℝ) * ((w + 1 : Nat) : ℝ)) ^ w
            = (2 * ((A : ℝ) * ((w + 1 : Nat) : ℝ))) ^ w := by rw [← mul_pow]
        _ ≤ (((w / 2 : Nat) : ℝ) ^ 2) ^ w := by
            refine pow_le_pow_left₀ (by positivity) ?_ w
            linarith [show 0 ≤ (A : ℝ) * ((w + 1 : Nat) : ℝ) by positivity]
        _ = ((w / 2 : Nat) : ℝ) ^ (2 * w) := by rw [← pow_mul]
    have hAw_pos : 0 < ((A : ℝ) * ((w + 1 : Nat) : ℝ)) ^ w := by
      have hA_pos : 0 < (A : ℝ) := by dsimp [A, B₀]; positivity
      positivity
    have hlt1 : (C_mult : ℝ) ^ 4 * ((A : ℝ) * ((w + 1 : Nat) : ℝ)) ^ w <
        (2 : ℝ) ^ w * ((A : ℝ) * ((w + 1 : Nat) : ℝ)) ^ w :=
      mul_lt_mul_of_pos_right hC4 hAw_pos
    exact lt_of_le_of_lt hLHS4_le (lt_of_lt_of_le hlt1 (le_trans hpow_step hRHS4_ge))
  exact (pow_lt_pow_iff_left₀ hLHS_nn (le_of_lt hRHS_pos) (by norm_num)).mp hpow4_lt

end PNP.RobustSunflowerEncodingLemma
