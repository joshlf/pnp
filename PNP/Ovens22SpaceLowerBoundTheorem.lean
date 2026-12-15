/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PNP.Ovens22ScannableSpaceCore

/-!
# Scannable Object Space Lower Bounds and Errata Repairs (Ovens 2022)

Formalizes Section 5 (`Theorem 7`, `Corollary 8(a)–(b)`) and the repaired Appendix A logarithmic
AM-GM inequality for bounded-component scannable objects from:
- Sean Ovens, *"The Space Complexity of Scannable Objects with Bounded Components"*, 36th
  International Symposium on Distributed Computing (*DISC 2022*), LIPIcs Vol. 246, Art. 30,
  pp. 30:1–30:18 (`https://doi.org/10.4230/LIPIcs.DISC.2022.30`).

## Contents and Errata Repairs

1. **Base-`b` Logarithm Helpers & Repaired Appendix A Inequality (`[Ovens22-E4, E5]`):**
   - Defines `logBase b x := Real.log x / Real.log b` using strictly
     `Mathlib.Analysis.SpecialFunctions.Log.Basic`.
   - Proves the repaired Appendix A tangent bound `ovens22_appA_log_tangent`:
     for `2 ≤ b'` and `1 - (b' : ℝ) ≤ x ≤ 0`,
     `logBase b' (b' + x) ≤ 1 + x / (b' * Real.log b')`, fixing two errors in the paper:
     (i) **`[Ovens22-E4]`** allowing `x = 0` (`h = 0`, where Ovens' `1 - b' ≤ x < 0` fails), and
     (ii) **`[Ovens22-E5]`** replacing the printed denominator `ln(b)` typo with `ln(b')`
     (explicitly refuted when `b < b'` via `appA_ln_b_typo_refutation`).
2. **Guarded Theorem 7 (`2 ≤ n`, `1 ≤ k`, `2 ≤ c_y`, `2 ≤ b'`):**
   - Upgrades the pure-`ℕ` covering-AM-GM bound from `PNP.Ovens22ScannableSpaceCore` into both:
     the sharp non-halved pair `∑ log_{b'} c_y - log_{b'}(h + 1) ≤ |B|` and `h / (b' - 1) ≤ |B|`,
     and Ovens' Theorem 7 (`theorem7_ovens22_space_lb`):
     `(1 / 2) * (∑ log_{b'} c_y + h / b' - log_{b'}(h + 1)) ≤ |B|`.
3. **Guarded Corollary 8(a)–(b) (`[Ovens22-E5]` consistency):**
   - `corollary8_a` (`n ≤ b'^k - b' * k + k`):
     `(1 / 2) * (k + (n - 1) / b' - log_{b'} n) ≤ |B|`.
   - `corollary8_b` (`b'^k - b' * k + k < n`): proves the exact Section-5 vs Appendix-A algebraic
     identity `(b'^k - b' * k + k - 1) / b' = b'^(k - 1) - ((b' - 1) * k + 1) / b'` and deduces
     `(1 / 2) * (b'^(k - 1) - ((b' - 1) * k + 1) / b') ≤ |B|`.
4. **`[Ovens22-E1]` Refutation at `n = 1`:**
   - Constructs a `0`-shared-object persistent-local-state single-process implementation (`n = 1`)
     for `(k = 10, b' = 2)`, proving `cor8aFormula 1 10 2 = 5 > 0 = |B|`, while also proving
     that stateless-between-operations `SharedMemImpl` still forces `1 ≤ |B|` when `n = 1`.
-/

set_option autoImplicit false

namespace PNP.Ovens22SpaceLowerBoundTheorem

open scoped BigOperators
open PNP.Ovens22ScannableSpaceCore

/-! ## Section 1: Base-`b` Logarithm Helpers and Repaired Appendix A Bound -/

section LogHelpers

/-- Real base-`b` logarithm `log_b x := Real.log x / Real.log b`. -/
noncomputable def logBase (b x : ℝ) : ℝ :=
  Real.log x / Real.log b

/-- `logBase b 1 = 0`. -/
@[simp]
theorem logBase_one (b : ℝ) : logBase b 1 = 0 := by
  simp [logBase]

/-- `logBase b b = 1` whenever `1 < b`. -/
theorem logBase_self {b : ℝ} (hb : 1 < b) : logBase b b = 1 := by
  have hlog : Real.log b ≠ 0 := ne_of_gt (Real.log_pos hb)
  simp [logBase, hlog]

/-- `logBase b` turns positive products into sums. -/
theorem logBase_mul {b x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logBase b (x * y) = logBase b x + logBase b y := by
  simp [logBase, Real.log_mul hx hy, add_div]

/-- `logBase b` turns natural powers into scalar multiples. -/
theorem logBase_pow (b x : ℝ) (n : ℕ) :
    logBase b (x ^ n) = (n : ℝ) * logBase b x := by
  simp [logBase, Real.log_pow, mul_div_assoc]

/-- Monotonicity of `logBase b` on positive reals when `1 < b`. -/
theorem logBase_le_logBase {b x y : ℝ} (hb : 1 < b) (hx : 0 < x) (hxy : x ≤ y) :
    logBase b x ≤ logBase b y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (le_of_lt (Real.log_pos hb))

/-- Nonnegativity of `logBase b x` for `1 ≤ x` and `1 < b`. -/
theorem logBase_nonneg {b x : ℝ} (hb : 1 < b) (hx : 1 ≤ x) : 0 ≤ logBase b x :=
  div_nonneg (Real.log_nonneg hx) (le_of_lt (Real.log_pos hb))

/-- `logBase b` decomposes a finite product over `Fin k` of positive reals into a finite sum. -/
theorem logBase_fin_prod {k : ℕ} (b : ℝ) (f : Fin k → ℝ) (hf : ∀ y : Fin k, f y ≠ 0) :
    logBase b (∏ y : Fin k, f y) = ∑ y : Fin k, logBase b (f y) := by
  have hgen : ∀ s : Finset (Fin k),
      logBase b (∏ y ∈ s, f y) = ∑ y ∈ s, logBase b (f y) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        have hprod_ne : (∏ y ∈ s, f y) ≠ 0 :=
          Finset.prod_ne_zero_iff.2 fun y _ => hf y
        rw [Finset.prod_insert ha, Finset.sum_insert ha, logBase_mul (hf a) hprod_ne, ih]
  exact hgen Finset.univ

/-- **Repaired Appendix A Logarithmic Inequality (`[Ovens22-E4, E5]`):**
For `2 ≤ b'` and `1 - (b' : ℝ) ≤ x ≤ 0` (including `x = 0` when `h = 0`),
`logBase b' (b' + x) ≤ 1 + x / (b' * Real.log b')`. -/
theorem ovens22_appA_log_tangent {b' : ℕ} (hb' : 2 ≤ b') {x : ℝ}
    (hx_lo : 1 - (b' : ℝ) ≤ x) :
    logBase (b' : ℝ) ((b' : ℝ) + x) ≤
      1 + x / ((b' : ℝ) * Real.log (b' : ℝ)) := by
  have hb1 : (1 : ℝ) < (b' : ℝ) := by exact_mod_cast (show 1 < b' by omega)
  have hb0 : (0 : ℝ) < (b' : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (b' : ℝ) := Real.log_pos hb1
  have hbx_pos : 0 < (b' : ℝ) + x := by linarith
  have hdiv_pos : 0 < ((b' : ℝ) + x) / (b' : ℝ) := div_pos hbx_pos hb0
  have htan := Real.log_le_sub_one_of_pos hdiv_pos
  rw [Real.log_div (ne_of_gt hbx_pos) (ne_of_gt hb0)] at htan
  have hrhs : ((b' : ℝ) + x) / (b' : ℝ) - 1 = x / (b' : ℝ) := by
    field_simp
    ring
  rw [hrhs] at htan
  have hlog_le : Real.log ((b' : ℝ) + x) ≤ Real.log (b' : ℝ) + x / (b' : ℝ) := by
    linarith
  have hdiv := div_le_div_of_nonneg_right hlog_le (le_of_lt hlog_pos)
  have hsimp : (Real.log (b' : ℝ) + x / (b' : ℝ)) / Real.log (b' : ℝ) =
      1 + x / ((b' : ℝ) * Real.log (b' : ℝ)) := by
    have hln : Real.log (b' : ℝ) ≠ 0 := ne_of_gt hlog_pos
    field_simp
  rwa [← hsimp]

/-- Weak linear form of the repaired Appendix A bound (`[Ovens22-E4]`):
for `2 ≤ b'` and `1 - (b' : ℝ) ≤ x ≤ 0`, `logBase b' (b' + x) ≤ 1 + x / (b' * ln b') ≤ 2 + x / b'`. -/
theorem ovens22_appA_log_linear {b' : ℕ} (hb' : 2 ≤ b') {x : ℝ}
    (hx_lo : 1 - (b' : ℝ) ≤ x) (hx_hi : x ≤ 0) :
    1 + x / ((b' : ℝ) * Real.log (b' : ℝ)) ≤ 2 + x / (b' : ℝ) := by
  have hb1 : (1 : ℝ) < (b' : ℝ) := by exact_mod_cast (show 1 < b' by omega)
  have hb0 : (0 : ℝ) < (b' : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (b' : ℝ) := Real.log_pos hb1
  have h1 : x / ((b' : ℝ) * Real.log (b' : ℝ)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hx_hi (mul_nonneg (le_of_lt hb0) (le_of_lt hlog_pos))
  have h2 : (1 - (b' : ℝ)) / (b' : ℝ) ≤ x / (b' : ℝ) :=
    div_le_div_of_nonneg_right hx_lo (le_of_lt hb0)
  have h3 : (1 : ℝ) / (b' : ℝ) + (1 - (b' : ℝ)) / (b' : ℝ) = (1 - (b' : ℝ) + 1) / (b' : ℝ) := by
    ring
  have hpos_inv : (0 : ℝ) < 1 / (b' : ℝ) := div_pos one_pos hb0
  have h4 : (-1 : ℝ) < (1 - (b' : ℝ)) / (b' : ℝ) := by
    have heq : (1 - (b' : ℝ)) / (b' : ℝ) = 1 / (b' : ℝ) - 1 := by field_simp
    linarith
  linarith

/-- **`[Ovens22-E4]` Boundary Witness (`h = 0`, `x = 0`):**
Ovens' Appendix A domain `1 - b' ≤ x < 0` excludes `x = 0` (reached whenever `h = 0`, e.g. `n = 1`
or `k = 1`), whereas the repaired `1 - b' ≤ x ≤ 0` holds tightly at `x = 0`. -/
theorem appA_zero_endpoint_witness (b' : ℕ) (hb' : 2 ≤ b') :
    ¬ ((0 : ℝ) < 0) ∧
    (1 - (b' : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0) ∧
    logBase (b' : ℝ) ((b' : ℝ) + 0) = 1 ∧
    (1 : ℝ) + 0 / ((b' : ℝ) * Real.log (b' : ℝ)) = 1 := by
  have hb1 : (1 : ℝ) < (b' : ℝ) := by exact_mod_cast (show 1 < b' by omega)
  have hlb : (b' : ℝ) ≤ (b' : ℝ) := le_rfl
  refine ⟨lt_irrefl 0, ⟨by linarith, le_rfl⟩, ?_, by ring⟩
  simpa using logBase_self hb1

/-- **`[Ovens22-E5]` `ln(b)` Typo Witness:**
Ovens' Appendix A (p. 18) printed `ln(b)` instead of `ln(b')`. When `b = 2 < 7 = b'` and `x = -6`,
the printed formula `1 + x / (b' * ln b)` drops strictly below `log_{b'}(b' + x) = 0`. -/
theorem appA_ln_b_typo_refutation :
    1 - (7 : ℝ) ≤ (-6 : ℝ) ∧ (-6 : ℝ) ≤ 0 ∧
    1 + (-6 : ℝ) / ((7 : ℝ) * Real.log (2 : ℝ)) < logBase (7 : ℝ) ((7 : ℝ) + (-6 : ℝ)) := by
  have h2_eq : (2 : ℝ) = (3 / 2 : ℝ) * (4 / 3 : ℝ) := by norm_num
  have hlog2_le : Real.log (2 : ℝ) ≤ 5 / 6 := by
    rw [h2_eq, Real.log_mul (by norm_num) (by norm_num)]
    have h1 := Real.log_le_sub_one_of_pos (x := (3 / 2 : ℝ)) (by norm_num)
    have h2 := Real.log_le_sub_one_of_pos (x := (4 / 3 : ℝ)) (by norm_num)
    linarith
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hden_pos : 0 < (7 : ℝ) * Real.log (2 : ℝ) := by linarith
  have hden_lt : (7 : ℝ) * Real.log (2 : ℝ) < 6 := by linarith
  have hdiv_gt : 1 < 6 / ((7 : ℝ) * Real.log (2 : ℝ)) :=
    (one_lt_div hden_pos).2 hden_lt
  have hneg : 1 + (-6 : ℝ) / ((7 : ℝ) * Real.log (2 : ℝ)) < 0 := by
    rw [show (1 : ℝ) + (-6 : ℝ) / ((7 : ℝ) * Real.log (2 : ℝ)) =
      1 - 6 / ((7 : ℝ) * Real.log (2 : ℝ)) by ring]
    linarith
  have hlog7 : logBase (7 : ℝ) ((7 : ℝ) + (-6 : ℝ)) = 0 := by
    norm_num [logBase]
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [hlog7]
  exact hneg

end LogHelpers

/-! ## Section 2: Guarded Space Lower Bound (`Theorem 7`) and `Corollary 8(a)–(b)` -/

section SpaceLowerBounds

/-- Auxiliary combinatorial lower bound: for any `1 ≤ k`, `∀ y, 2 ≤ c y`, and `1 ≤ n`,
the cardinality of `VSet k c` is strictly less than `∏ y, c y`, and indeed
`2 ≤ ∏ y, c y - min (n - 1) (VSet k c).card`. -/
theorem two_le_prod_sub_h (n : ℕ) {k : ℕ} {c : Fin k → ℕ}
    (hk : 1 ≤ k) (hc : ∀ y : Fin k, 2 ≤ c y) :
    2 ≤ ∏ y : Fin k, c y - min (n - 1) (VSet k c).card := by
  have hcard := VSet_card hk hc
  have hsum_ge : 2 * k ≤ ∑ y : Fin k, c y := by
    have hle : ∑ _y : Fin k, 2 ≤ ∑ y : Fin k, c y :=
      Finset.sum_le_sum fun y _ => hc y
    simpa [Finset.sum_const, Finset.card_fin, Nat.mul_comm] using hle
  have hsum_le_prod : ∑ y : Fin k, c y ≤ ∏ y : Fin k, c y :=
    sum_le_prod_of_two_le k hk c hc
  have hmin_le : min (n - 1) (VSet k c).card ≤ (VSet k c).card := min_le_right _ _
  omega

/-- Pure discrete form of **Ovens (2022) Theorem 7** in `ℕ`:
even for `1 ≤ n` (in the stateless-between-operations `SharedMemImpl` model), `1 ≤ I.numBase`,
`∏ y, c y ≤ (h + 1) * b' ^ I.numBase`, and `h ≤ I.numBase * (b' - 1)` where
`h = min (n - 1) (VSet k c).card`. -/
theorem theorem7_nat_core {n k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) (hfr : O.FullyReusable)
    {I : SharedMemImpl n O} {initC : Config I} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hc : ∀ y : Fin k, 2 ≤ c y) {b' : ℕ} (hb' : 2 ≤ b')
    (hb_le : ∀ x : Fin I.numBase, Fintype.card (I.base x).Dom ≤ b')
    (hsu : SingleUpdater I) (hof : ObstructionFree I initC)
    (hlin : LinearizableFrom I initC (zeroVec O.c_pos))
    (happ : SupportsAllApply I ⟨0, hn⟩) (hsall : SupportsAllScan I)
    (hinit_idle : ∀ i : Fin n, initC.procState i = none) :
    let h := min (n - 1) (VSet k c).card
    1 ≤ I.numBase ∧
    ∏ y : Fin k, c y ≤ (h + 1) * b' ^ I.numBase ∧
    h ≤ I.numBase * (b' - 1) := by
  intro h
  let : ∀ x : Fin I.numBase, Fintype (I.base x).Dom := fun x => (I.base x).fintypeDom
  have h2_le : 2 ≤ ∏ y : Fin k, c y - h := two_le_prod_sub_h n hk hc
  have hh_lt : h + 1 ≤ ∏ y : Fin k, c y := by omega
  obtain ⟨X, hsumX, hprodX⟩ := lemma6_state_count O hfr hn hk hc hsu hof hlin happ hsall hinit_idle
  have hpos_prodX : 1 ≤ ∏ x : Fin I.numBase, (Fintype.card (I.base x).Dom - (X x).card) := by
    omega
  have hx_ge1 : ∀ x : Fin I.numBase, 1 ≤ Fintype.card (I.base x).Dom - (X x).card := by
    intro x
    by_contra h0
    have hzero : Fintype.card (I.base x).Dom - (X x).card = 0 := by omega
    have hp0 : (∏ z : Fin I.numBase, (Fintype.card (I.base z).Dom - (X z).card)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ x) hzero
    omega
  have hB_pos : 1 ≤ I.numBase := by
    by_contra hB0
    have hB_eq : I.numBase = 0 := by omega
    have hamgm := ovens22_covering_amgm_nat O hfr hn hk hc hsu hof hlin happ hsall hinit_idle
    dsimp only at hamgm
    have hpow0 : ∀ a : ℕ, a ^ I.numBase = 1 := fun a => by rw [hB_eq, pow_zero]
    rw [hpow0 I.numBase, hpow0 _, one_mul] at hamgm
    omega
  have hS_le : ∑ x : Fin I.numBase, Fintype.card (I.base x).Dom ≤ I.numBase * b' := by
    have hsum_c : ∑ x : Fin I.numBase, Fintype.card (I.base x).Dom ≤ ∑ _x : Fin I.numBase, b' :=
      Finset.sum_le_sum fun x _ => hb_le x
    simpa [Finset.sum_const, Finset.card_fin] using hsum_c
  have hsub_sum : I.numBase ≤ ∑ x : Fin I.numBase, Fintype.card (I.base x).Dom - h := by
    have hsum1 : ∑ _x : Fin I.numBase, 1 ≤
        ∑ x : Fin I.numBase, (Fintype.card (I.base x).Dom - (X x).card) :=
      Finset.sum_le_sum fun x _ => hx_ge1 x
    have hadd : ∑ x : Fin I.numBase, ((Fintype.card (I.base x).Dom - (X x).card) + (X x).card) =
        ∑ x : Fin I.numBase, Fintype.card (I.base x).Dom :=
      Finset.sum_congr rfl fun x _ => Nat.sub_add_cancel (Finset.card_le_univ (X x))
    rw [Finset.sum_add_distrib, hsumX] at hadd
    simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one] at hsum1
    omega
  have hh_le : h ≤ I.numBase * (b' - 1) := by
    have hmul : I.numBase * (b' - 1) + I.numBase = I.numBase * b' := by
      have hb1 : b' - 1 + 1 = b' := by omega
      calc I.numBase * (b' - 1) + I.numBase
          = I.numBase * ((b' - 1) + 1) := by ring
        _ = I.numBase * b' := by rw [hb1]
    omega
  have hamgm := ovens22_covering_amgm_nat O hfr hn hk hc hsu hof hlin happ hsall hinit_idle
  dsimp only at hamgm
  have hpow_le : (∑ x : Fin I.numBase, Fintype.card (I.base x).Dom - h) ^ I.numBase ≤
      (I.numBase * b') ^ I.numBase :=
    Nat.pow_le_pow_left (by omega) I.numBase
  have hmul_c := nat_prod_sub_mul_succ_ge hh_lt
  have hstep1 : I.numBase ^ I.numBase * ∏ y : Fin k, c y ≤
      I.numBase ^ I.numBase * ((h + 1) * (∏ y : Fin k, c y - h)) :=
    Nat.mul_le_mul_left _ hmul_c
  have hstep2 : I.numBase ^ I.numBase * ((h + 1) * (∏ y : Fin k, c y - h)) =
      (h + 1) * (I.numBase ^ I.numBase * (∏ y : Fin k, c y - h)) := by ring
  have hstep3 : (h + 1) * (I.numBase ^ I.numBase * (∏ y : Fin k, c y - h)) ≤
      (h + 1) * (I.numBase * b') ^ I.numBase :=
    Nat.mul_le_mul_left _ (le_trans hamgm hpow_le)
  have hstep4 : (h + 1) * (I.numBase * b') ^ I.numBase =
      I.numBase ^ I.numBase * ((h + 1) * b' ^ I.numBase) := by
    rw [mul_pow]; ring
  have hBB_pos : 0 < I.numBase ^ I.numBase := Nat.pow_pos hB_pos
  have hfinal := le_trans hstep1 (le_trans (le_of_eq hstep2) (le_trans hstep3 (le_of_eq hstep4)))
  exact ⟨hB_pos, Nat.le_of_mul_le_mul_left hfinal hBB_pos, hh_le⟩

/-- Sharp non-halved logarithmic component bound from **Theorem 7**:
`∑ y, log_{b'} c_y - log_{b'}(h + 1) ≤ |B|`. -/
theorem theorem7_components_bound {n k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (hfr : O.FullyReusable) {I : SharedMemImpl n O} {initC : Config I}
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hc : ∀ y : Fin k, 2 ≤ c y)
    {b' : ℕ} (hb' : 2 ≤ b') (hb_le : ∀ x : Fin I.numBase, Fintype.card (I.base x).Dom ≤ b')
    (hsu : SingleUpdater I) (hof : ObstructionFree I initC)
    (hlin : LinearizableFrom I initC (zeroVec O.c_pos))
    (happ : SupportsAllApply I ⟨0, by omega⟩) (hsall : SupportsAllScan I)
    (hinit_idle : ∀ i : Fin n, initC.procState i = none) :
    let h := min (n - 1) (VSet k c).card
    ∑ y : Fin k, logBase (b' : ℝ) (c y : ℝ) - logBase (b' : ℝ) ((h : ℝ) + 1) ≤
      (I.numBase : ℝ) := by
  intro h
  have hn1 : 1 ≤ n := by omega
  obtain ⟨_, hprod_le, _⟩ := theorem7_nat_core O hfr hn1 hk hc hb' hb_le hsu hof hlin happ hsall hinit_idle
  have hb1 : (1 : ℝ) < (b' : ℝ) := by exact_mod_cast (show 1 < b' by omega)
  have hprod_real : (∏ y : Fin k, (c y : ℝ)) ≤ ((h : ℝ) + 1) * (b' : ℝ) ^ I.numBase := by
    exact_mod_cast hprod_le
  have hc_pos : ∀ y : Fin k, (0 : ℝ) < (c y : ℝ) := fun y => by
    exact_mod_cast (show 0 < c y from lt_of_lt_of_le (by omega) (hc y))
  have hc_ne : ∀ y : Fin k, (c y : ℝ) ≠ 0 := fun y => ne_of_gt (hc_pos y)
  have hP_pos : (0 : ℝ) < ∏ y : Fin k, (c y : ℝ) := Finset.prod_pos fun y _ => hc_pos y
  have hb_ne : (b' : ℝ) ≠ 0 := by linarith
  have hh_ne : ((h : ℝ) + 1) ≠ 0 := by positivity
  have hpow_ne : (b' : ℝ) ^ I.numBase ≠ 0 := pow_ne_zero _ hb_ne
  have hlog := logBase_le_logBase hb1 hP_pos hprod_real
  rw [logBase_fin_prod (b' : ℝ) (fun y => (c y : ℝ)) hc_ne, logBase_mul hh_ne hpow_ne,
    logBase_pow, logBase_self hb1, mul_one] at hlog
  linarith

/-- Sharp covering lower bound from **Theorem 7**: `h / (b' - 1) ≤ |B|` (hence `h / b' ≤ |B|`). -/
theorem theorem7_covering_bound {n k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (hfr : O.FullyReusable) {I : SharedMemImpl n O} {initC : Config I}
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hc : ∀ y : Fin k, 2 ≤ c y)
    {b' : ℕ} (hb' : 2 ≤ b') (hb_le : ∀ x : Fin I.numBase, Fintype.card (I.base x).Dom ≤ b')
    (hsu : SingleUpdater I) (hof : ObstructionFree I initC)
    (hlin : LinearizableFrom I initC (zeroVec O.c_pos))
    (happ : SupportsAllApply I ⟨0, by omega⟩) (hsall : SupportsAllScan I)
    (hinit_idle : ∀ i : Fin n, initC.procState i = none) :
    let h := min (n - 1) (VSet k c).card
    (h : ℝ) / ((b' : ℝ) - 1) ≤ (I.numBase : ℝ) ∧
    (h : ℝ) / (b' : ℝ) ≤ (I.numBase : ℝ) := by
  intro h
  have hn1 : 1 ≤ n := by omega
  obtain ⟨_, _, hh_le⟩ := theorem7_nat_core O hfr hn1 hk hc hb' hb_le hsu hof hlin happ hsall hinit_idle
  have hh_real : (h : ℝ) ≤ (I.numBase : ℝ) * ((b' : ℝ) - 1) := by
    have hb_cast : ((b' - 1 : ℕ) : ℝ) = (b' : ℝ) - 1 := by
      have : 1 ≤ b' := by omega
      exact_mod_cast rfl
    have hr : (h : ℝ) ≤ ((I.numBase * (b' - 1) : ℕ) : ℝ) := by exact_mod_cast hh_le
    push_cast at hr
    rwa [hb_cast] at hr
  have hb_sub_pos : (0 : ℝ) < (b' : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (b' : ℝ) := by exact_mod_cast hb'
    linarith
  have hb_pos : (0 : ℝ) < (b' : ℝ) := by linarith
  have h1 : (h : ℝ) / ((b' : ℝ) - 1) ≤ (I.numBase : ℝ) := (div_le_iff₀ hb_sub_pos).2 hh_real
  have h2 : (h : ℝ) / (b' : ℝ) ≤ (h : ℝ) / ((b' : ℝ) - 1) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg h) hb_sub_pos (by linarith)
  exact ⟨h1, le_trans h2 h1⟩

/-- **Ovens (2022) Theorem 7** (guarded `2 ≤ n`, `1 ≤ k`, `2 ≤ c_y`, `2 ≤ b'`):
every obstruction-free linearizable single-updater implementation of `O` using base objects of size
at most `b'` requires
`|B| ≥ (1 / 2) * (∑ y, log_{b'} c_y + h / b' - log_{b'}(h + 1))`
where `h = min (n - 1) (VSet k c).card`. -/
theorem theorem7_ovens22_space_lb {n k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (hfr : O.FullyReusable) {I : SharedMemImpl n O} {initC : Config I}
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hc : ∀ y : Fin k, 2 ≤ c y)
    {b' : ℕ} (hb' : 2 ≤ b') (hb_le : ∀ x : Fin I.numBase, Fintype.card (I.base x).Dom ≤ b')
    (hsu : SingleUpdater I) (hof : ObstructionFree I initC)
    (hlin : LinearizableFrom I initC (zeroVec O.c_pos))
    (happ : SupportsAllApply I ⟨0, by omega⟩) (hsall : SupportsAllScan I)
    (hinit_idle : ∀ i : Fin n, initC.procState i = none) :
    let h := min (n - 1) (VSet k c).card
    (1 / 2 : ℝ) * (∑ y : Fin k, logBase (b' : ℝ) (c y : ℝ) +
      (h : ℝ) / (b' : ℝ) - logBase (b' : ℝ) ((h : ℝ) + 1)) ≤ (I.numBase : ℝ) := by
  have h1 := theorem7_components_bound O hfr hn hk hc hb' hb_le hsu hof hlin happ hsall hinit_idle
  have h2 := (theorem7_covering_bound O hfr hn hk hc hb' hb_le hsu hof hlin happ hsall hinit_idle).2
  linarith

/-- Formula appearing in **Corollary 8(a)** (`n ≤ b'^k - b' * k + k`):
`(1 / 2) * (k + (n - 1) / b' - log_{b'} n)`. -/
noncomputable def cor8aFormula (n k b' : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ((k : ℝ) + ((n : ℝ) - 1) / (b' : ℝ) - logBase (b' : ℝ) (n : ℝ))

/-- Exact `|VSet k (fun _ => b')| = b' ^ k - b' * k + k - 1` when `1 ≤ k` and `2 ≤ b'`. -/
theorem VSet_card_const {k b' : ℕ} (hk : 1 ≤ k) (hb' : 2 ≤ b') :
    (VSet k (fun _ : Fin k => b')).card = b' ^ k - b' * k + k - 1 := by
  rw [VSet_card hk (fun _ => hb')]
  have hprod : (∏ _y : Fin k, b') = b' ^ k := by
    simp [Finset.prod_const]
  have hsum : (∑ _y : Fin k, b') = b' * k := by
    simp [Finset.sum_const, Nat.mul_comm]
  rw [hprod, hsum]

/-- **Ovens (2022) Corollary 8(a)** (`2 ≤ n`, `1 ≤ k`, `2 ≤ b'`, uniform `c_y = b'`,
`n ≤ b'^k - b' * k + k`):
`|B| ≥ (1 / 2) * (k + (n - 1) / b' - log_{b'} n)`. -/
theorem corollary8_a {n k b' : ℕ} (O : ScannableSpec k (fun _ : Fin k => b'))
    (hfr : O.FullyReusable) {I : SharedMemImpl n O} {initC : Config I}
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hb' : 2 ≤ b') (hn_le : n ≤ b' ^ k - b' * k + k)
    (hb_le : ∀ x : Fin I.numBase, Fintype.card (I.base x).Dom ≤ b')
    (hsu : SingleUpdater I) (hof : ObstructionFree I initC)
    (hlin : LinearizableFrom I initC (zeroVec O.c_pos))
    (happ : SupportsAllApply I ⟨0, by omega⟩) (hsall : SupportsAllScan I)
    (hinit_idle : ∀ i : Fin n, initC.procState i = none) :
    cor8aFormula n k b' ≤ (I.numBase : ℝ) := by
  have hthm := theorem7_ovens22_space_lb O hfr hn hk (fun _ => hb') hb' hb_le hsu hof hlin happ hsall
    hinit_idle
  have hv := VSet_card_const hk hb'
  have hmin : min (n - 1) (VSet k (fun _ : Fin k => b')).card = n - 1 := by
    rw [hv]; exact min_eq_left (by omega)
  have hb1 : (1 : ℝ) < (b' : ℝ) := by exact_mod_cast (show 1 < b' by omega)
  have hn1 : 1 ≤ n := by omega
  have hh_cast : ((min (n - 1) (VSet k (fun _ : Fin k => b')).card : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [hmin]; exact_mod_cast rfl
  have hsum_log : ∑ _y : Fin k, logBase (b' : ℝ) (b' : ℝ) = (k : ℝ) := by
    simp [logBase_self hb1]
  dsimp only at hthm
  rw [hh_cast, hsum_log] at hthm
  have hsub : (n : ℝ) - 1 + 1 = (n : ℝ) := by ring
  rw [hsub] at hthm
  exact hthm

/-- Algebraic consistency identity for **Corollary 8(b)** (`[Ovens22-E5]`):
when `1 ≤ k` and `2 ≤ b'`, `(b'^k - b' * k + k - 1 : ℝ) / b' = b'^(k - 1) - ((b' - 1) * k + 1) / b'`. -/
theorem cor8b_algebra_identity {k b' : ℕ} (hk : 1 ≤ k) (hb' : 2 ≤ b') :
    (((b' ^ k - b' * k + k - 1 : ℕ) : ℝ) / (b' : ℝ)) =
      (b' : ℝ) ^ (k - 1) - (((b' : ℝ) - 1) * (k : ℝ) + 1) / (b' : ℝ) := by
  have hb0 : (b' : ℝ) ≠ 0 := by exact_mod_cast (show b' ≠ 0 by omega)
  have hprod : ∑ _y : Fin k, b' ≤ ∏ _y : Fin k, b' :=
    sum_le_prod_of_two_le k hk (fun _ => b') (fun _ => hb')
  simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul, Finset.prod_const] at hprod
  rw [Nat.mul_comm k b'] at hprod
  have hk_le : k ≤ b' * k := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_right k (show 1 ≤ b' by omega)
  have hbk_ge : b' * k - k + 1 ≤ b' ^ k := by
    have hk2 : 2 * k ≤ b' * k := Nat.mul_le_mul_right k hb'
    omega
  have hnat_eq : (b' ^ k - b' * k + k - 1 : ℕ) + (b' * k - k + 1) = b' ^ k := by
    omega
  have hr_eq : ((b' ^ k - b' * k + k - 1 : ℕ) : ℝ) + ((b' : ℝ) - 1) * (k : ℝ) + 1 =
      (b' : ℝ) ^ k := by
    have hk_le : k ≤ b' * k := by
      simpa using Nat.mul_le_mul_right k (show 1 ≤ b' by omega)
    have hsub1 : ((b' * k - k + 1 : ℕ) : ℝ) = ((b' : ℝ) - 1) * (k : ℝ) + 1 := by
      have h1 : (b' * k - k : ℕ) + k = b' * k := Nat.sub_add_cancel hk_le
      have hr1 : ((b' * k - k : ℕ) : ℝ) + (k : ℝ) = (b' : ℝ) * (k : ℝ) := by exact_mod_cast h1
      push_cast
      linarith
    have hr_nat : ((b' ^ k - b' * k + k - 1 : ℕ) : ℝ) + ((b' * k - k + 1 : ℕ) : ℝ) =
        (b' : ℝ) ^ k := by exact_mod_cast hnat_eq
    linarith
  have hk_pow : (b' : ℝ) ^ k = (b' : ℝ) ^ (k - 1) * (b' : ℝ) := by
    have hk1 : k - 1 + 1 = k := by omega
    conv_lhs => rw [← hk1, pow_succ]
  have hval : ((b' ^ k - b' * k + k - 1 : ℕ) : ℝ) =
      (b' : ℝ) ^ (k - 1) * (b' : ℝ) - (((b' : ℝ) - 1) * (k : ℝ) + 1) := by linarith
  rw [hval]
  field_simp

/-- **Ovens (2022) Corollary 8(b)** (`2 ≤ n`, `1 ≤ k`, `2 ≤ b'`, uniform `c_y = b'`,
`b'^k - b' * k + k < n`):
`|B| ≥ (1 / 2) * (b'^(k - 1) - ((b' - 1) * k + 1) / b')`. -/
theorem corollary8_b {n k b' : ℕ} (O : ScannableSpec k (fun _ : Fin k => b'))
    (hfr : O.FullyReusable) {I : SharedMemImpl n O} {initC : Config I}
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hb' : 2 ≤ b') (hn_gt : b' ^ k - b' * k + k < n)
    (hb_le : ∀ x : Fin I.numBase, Fintype.card (I.base x).Dom ≤ b')
    (hsu : SingleUpdater I) (hof : ObstructionFree I initC)
    (hlin : LinearizableFrom I initC (zeroVec O.c_pos))
    (happ : SupportsAllApply I ⟨0, by omega⟩) (hsall : SupportsAllScan I)
    (hinit_idle : ∀ i : Fin n, initC.procState i = none) :
    (1 / 2 : ℝ) * ((b' : ℝ) ^ (k - 1) - (((b' : ℝ) - 1) * (k : ℝ) + 1) / (b' : ℝ)) ≤
      (I.numBase : ℝ) := by
  have hthm := theorem7_ovens22_space_lb O hfr hn hk (fun _ => hb') hb' hb_le hsu hof hlin happ hsall
    hinit_idle
  have hv := VSet_card_const hk hb'
  have hmin : min (n - 1) (VSet k (fun _ : Fin k => b')).card = b' ^ k - b' * k + k - 1 := by
    rw [hv]; exact min_eq_right (by omega)
  have hb1 : (1 : ℝ) < (b' : ℝ) := by exact_mod_cast (show 1 < b' by omega)
  have hsum_log : ∑ _y : Fin k, logBase (b' : ℝ) (b' : ℝ) = (k : ℝ) := by
    simp [logBase_self hb1]
  have h2 := two_le_prod_sub_h n hk (fun _ => hb')
  have hprod_c : (∏ _y : Fin k, b') = b' ^ k := by simp [Finset.prod_const]
  rw [hprod_c] at h2
  have hh_lt : min (n - 1) (VSet k (fun _ : Fin k => b')).card + 1 ≤ b' ^ k := by omega
  have hh_pos : (0 : ℝ) < ((min (n - 1) (VSet k (fun _ : Fin k => b')).card : ℕ) : ℝ) + 1 := by
    positivity
  have hlog_le : logBase (b' : ℝ)
      (((min (n - 1) (VSet k (fun _ : Fin k => b')).card : ℕ) : ℝ) + 1) ≤ (k : ℝ) := by
    have hle_r : ((min (n - 1) (VSet k (fun _ : Fin k => b')).card : ℕ) : ℝ) + 1 ≤
        (b' : ℝ) ^ k := by exact_mod_cast hh_lt
    have hl := logBase_le_logBase hb1 hh_pos hle_r
    rwa [logBase_pow, logBase_self hb1, mul_one] at hl
  dsimp only at hthm
  rw [hsum_log, hmin, cor8b_algebra_identity hk hb'] at hthm
  rw [hmin] at hlog_le
  linarith

end SpaceLowerBounds

/-! ## Section 3: `[Ovens22-E1]` Refutation at `n = 1` -/

section RefutationE1

/-- Persistent-local-state single-process (`n = 1`) scannable implementation using `0` shared base
objects: process `0` keeps the entire `k`-component state `Vec c` in its persistent private local
memory across sequential invocations (`SharedMemImpl` resets per-operation `procState` on
completion, whereas Ovens' informal `n = 1` setting permits persistent private memory). -/
structure PersistentLocalImpl {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) where
  -- Number of shared base objects used (here `0`).
  numSharedBase : ℕ
  -- Sequential step updating persistent local state and emitting the operation response.
  localStep : Vec c → (op : ScannableOp O) → Vec c × ScannableResp O op
  -- Exact agreement with `O.seqStep`.
  correct : ∀ v op, localStep v op = O.seqStep v op

/-- Constructive `0`-shared-object persistent-local implementation for any `O : ScannableSpec k c`. -/
def zeroSharedPersistentImpl {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) :
    PersistentLocalImpl O where
  numSharedBase := 0
  localStep := O.seqStep
  correct _ _ := rfl

/-- **`[Ovens22-E1]` Refutation Witness (`n = 1`, `k = 10`, `b' = 2`):**
1. Evaluating the unguarded `Corollary 8(a)` formula at `(n = 1, k = 10, b' = 2)` yields
   `cor8aFormula 1 10 2 = 5 > 0`, whereas a persistent-local single-process implementation uses
   `0` shared base objects (`|B| = 0 < 5`).
2. Simultaneously, in the stateless-between-operations `SharedMemImpl 1 O` model (`n = 1`),
   `theorem7_nat_core` forces `1 ≤ I.numBase`, confirming that the guard `2 ≤ n` in `Theorem 7`
   and `Corollary 8` is required because Ovens' proof relies on a second scanner process `p₁ ≠ p₀`. -/
theorem n_eq_one_refutation :
    cor8aFormula 1 10 2 = 5 ∧
    (∃ impl : PersistentLocalImpl (c := fun _ : Fin 10 => 2)
        ⟨fun _ => by omega, fun _ => Unit, fun _ => Fin 2,
          fun _ v _ => (v, v), fun _ => (), fun _ r => r,
          fun _ _ => rfl, fun _ _ => rfl⟩,
      (impl.numSharedBase : ℝ) < cor8aFormula 1 10 2) ∧
    (∀ (k b' : ℕ) (O : ScannableSpec k (fun _ => b')), O.FullyReusable →
        ∀ (I : SharedMemImpl 1 O) (initC : Config I),
      1 ≤ k → 2 ≤ b' → (∀ x, Fintype.card (I.base x).Dom ≤ b') →
      SingleUpdater I → ObstructionFree I initC →
      LinearizableFrom I initC (zeroVec O.c_pos) →
      SupportsAllApply I ⟨0, Nat.zero_lt_one⟩ → SupportsAllScan I →
      (∀ i : Fin 1, initC.procState i = none) → 1 ≤ I.numBase) := by
  have h5 : cor8aFormula 1 10 2 = 5 := by
    simp [cor8aFormula, logBase]
    ring
  let O10 : ScannableSpec 10 (fun _ : Fin 10 => 2) :=
    ⟨fun _ => by omega, fun _ => Unit, fun _ => Fin 2,
      fun _ v _ => (v, v), fun _ => (), fun _ r => r,
      fun _ _ => rfl, fun _ _ => rfl⟩
  refine ⟨h5, ⟨zeroSharedPersistentImpl O10, ?_⟩, ?_⟩
  · change ((0 : ℕ) : ℝ) < cor8aFormula 1 10 2
    rw [h5]
    norm_num
  · intro k b' O hfr I initC hk hb' hble hsu hof hlin happ hsall hidle
    exact (theorem7_nat_core O hfr (le_refl 1) hk (fun _ => hb') hb' hble
      hsu hof hlin happ hsall hidle).1

end RefutationE1

end PNP.Ovens22SpaceLowerBoundTheorem
