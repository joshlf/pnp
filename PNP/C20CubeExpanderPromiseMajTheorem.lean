/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.C20PromiseMajorityDivideAndExpanderUBCore
import PNP.HeytingFPBinaryBridge
import PNP.RS17MonotoneApproxMajCircuitCore
import PNP.ABO84ProbAC0CircuitCore
import PNP.NearMaxCircuitAndLinearBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional `cubeExpander` Promise Majority Theorems (`Cook '20`, `Theorem 7`,
  `Corollary 8`, `BMPolyTimeFn` Uniformity) & Cross-Model Circuit Compilers

This module completes the unconditional (`0`-BB) explicit-expander upper bounds and
cross-model circuit compilers of Joshua Cook, *Size Bounds on Low Depth Circuits for Promise
Majority*, **FSTTCS 2020**, LIPIcs Vol. 182, pp. 19:1–19:14
(`https://doi.org/10.4230/LIPIcs.FSTTCS.2020.19`):

1. **Unconditional `cubeExpander` & Recursive `Theorem 7` / Depth-`6` `Corollary 8` (`Section 1`):**
   - Instantiates `AKS87ExpanderWalkHittingCore.cubeExpander` directly with `wrapV` wrap-padding
     for unconditional depth-`3` `O(n^{7 + o(1)})` (`Theorem 24`), parametric & unconditional
     depth-`(2 + 2k)` `Theorem 7`, depth-`6` `Corollary 8` (`n^{9/5 + o(1)}`), unconditional
     depth-`12` subquadratic `n^{16807/9031 + o(1)}`, and `BMPolyTimeFn` uniformity.
2. **Exact Cross-Model Compilers (`Section 2`):**
   - Compiles `LayeredMono` into `RS17MonotoneApproxMajCircuitCore.MonoAC0Circuit` / pure
     `AC0ParityLowerBound.AC0Circuit`, `ABO84ProbAC0CircuitCore.AC0Circ`, and unate (`IsU2`)
     `NearMaxCircuitAndLinearBounds.B2Circuit` (`low_depth_promise_maj_cross_model_bridge`).
-/

set_option autoImplicit false

namespace PNP.C20CubeExpanderPromiseMajTheorem

open scoped BigOperators
open PNP.C20SmallClauseAndGreedyElimCore
open PNP.C20PromiseMajorityLowDepthUBCore
open PNP.C20PromiseMajorityDivideAndExpanderUBCore

/-! ## Section 1: Unconditional `cubeExpander` Upper Bounds, `Theorem 7`, `Corollary 8`, & Uniformity -/

section CubeExpanderAndUniformity

open PNP.AKS87ExpanderWalkHittingCore
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice
  (Word fstWord sndWord pairWord pairWord_length fstWord_pairWord sndWord_pairWord
    fstWord_length_le sndWord_length_le)

/-- Cayley-graph step bijectivity for `cubeExpander m ℓ`: every neighbor shift `u ↦ u + g`
on `Cube m` is its own inverse by `cube_add_self` (`u + g + g = u`). -/
theorem cubeExpander_nbr_bijective (m ℓ : ℕ) (e : GF2 ℓ × GF2 ℓ) :
    Function.Bijective (fun u : Cube m => (cubeExpander m ℓ).nbr u e) := by
  let g := aghpVec (gfFunctional ℓ) m e
  have hinv : ∀ u : Cube m, (cubeExpander m ℓ).nbr ((cubeExpander m ℓ).nbr u e) e = u := by
    intro u
    change (u + g) + g = u
    rw [add_assoc, cube_add_self, add_zero]
  exact Function.bijective_iff_has_inverse.mpr
    ⟨fun u => (cubeExpander m ℓ).nbr u e, hinv, hinv⟩

/-- Ceiling `log₂ n` bounds: for `n ≥ 2`, `m := Nat.clog 2 n` satisfies `1 ≤ m`, `n ≤ 2 ^ m < 2 * n`,
and `m ≤ Nat.log 2 n + 1`. -/
theorem nat_clog2_bounds {n : ℕ} (hn : 2 ≤ n) :
    let m := Nat.clog 2 n
    1 ≤ m ∧ n ≤ 2 ^ m ∧ 2 ^ m < 2 * n := by
  intro m
  have hm_pos : 0 < m := Nat.clog_pos (by norm_num) (by omega)
  have hn_le : n ≤ 2 ^ m := Nat.le_pow_clog (by norm_num) n
  have hprev_lt : 2 ^ (m - 1) < n := by
    have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm_pos).symm
    have hlt := (Nat.lt_clog_iff_pow_lt (b := 2) (by norm_num)).mp
      (Nat.sub_lt hm_pos Nat.zero_lt_one)
    exact hlt
  have h2_lt : 2 ^ m < 2 * n := by
    calc 2 ^ m = 2 ^ ((m - 1) + 1) := by congr 1; omega
      _ = 2 * 2 ^ (m - 1) := by rw [pow_succ']
      _ < 2 * n := by omega
  exact ⟨hm_pos, hn_le, h2_lt⟩

/-- **Unconditional `0`-BB Depth-3 `Theorem 24` via `cubeExpander` (`n ^ (5 + δ)` ≤ `n ^ (7 + δ)`):**
Using `AKS87ExpanderWalkHittingCore.cubeExpander` directly with zero external graph axioms,
for every `δ > 0` and sufficiently large `n`, `walkConjCircuit` yields a monotone depth-`3`
circuit solving `1 / ln n`-promise majority in size `≤ n ^ (5 + δ)` (and hence `≤ n ^ (7 + δ)`). -/
theorem theorem_24_cubeExpander_unconditional {delta : ℝ} (hdelta : 0 < delta) :
    ∃ N₀ : ℕ, 150 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n →
        ∃ C : LayeredMono n 3 true,
          ComputesPromiseMaj n (1 / Real.log (n : ℝ)) C.eval ∧
          (C.gateCount : ℝ) ≤ (n : ℝ) ^ (5 + delta) ∧
          (C.gateCount : ℝ) ≤ (n : ℝ) ^ (7 + delta) := by
  let delta' : ℝ := min delta 1
  have hdelta' : 0 < delta' := lt_min hdelta one_pos
  have hdelta'_le : delta' ≤ delta := min_le_left _ _
  have hdelta'_le1 : delta' ≤ 1 := min_le_right _ _
  let u_min : ℝ := max 16 (72 / delta')
  let N₀ : ℕ := max 150 (Nat.ceil (Real.exp (Real.exp u_min)))
  refine ⟨N₀, le_max_left _ _, fun n hn => ?_⟩
  have hn150 : 150 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : 0 < n := by omega
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hexp_exp : Real.exp (Real.exp u_min) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hexp_u : Real.exp u_min ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hexp_exp; rwa [Real.log_exp] at h
  let L_n : ℝ := Real.log (n : ℝ)
  let u : ℝ := Real.log L_n
  have hu_ge : u_min ≤ u := by
    have h := Real.log_le_log (Real.exp_pos _) hexp_u; rwa [Real.log_exp] at h
  have hu16 : 16 ≤ u := (le_max_left _ _).trans hu_ge
  have hu_72d : 72 / delta' ≤ u := (le_max_right _ _).trans hu_ge
  have hu_pos : 0 < u := by linarith only [hu16]
  have hL_gt16 : 16 < L_n := by
    have he2 : (16 : ℝ) < Real.exp 16 := by
      have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 16) 2
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one] at h1
      linarith only [h1]
    have hexp_le : Real.exp 16 ≤ Real.exp u_min := Real.exp_le_exp.mpr (le_max_left _ _)
    exact lt_of_lt_of_le (lt_of_lt_of_le he2 hexp_le) hexp_u
  have hL_pos : 0 < L_n := by linarith only [hL_gt16]
  have hsq_sq_u : u ^ 2 / 2 ≤ L_n := c20_log_exp_sq_le hu_pos hL_pos rfl
  obtain ⟨hm_ge1, hn_2m, h2m_2n⟩ := nat_clog2_bounds (by omega : 2 ≤ n)
  let m : ℕ := Nat.clog 2 n
  let s : ℕ := Nat.clog 2 (Nat.ceil (4 * L_n))
  let ℓ : ℕ := labelBits m s
  have hV_card : Fintype.card (Cube m) = 2 ^ m := by simp [Cube]
  have hNV : n ≤ Fintype.card (Cube m) := by simpa [hV_card] using hn_2m
  have hV2n : Fintype.card (Cube m) < 2 * n := by simpa [hV_card] using h2m_2n
  obtain ⟨hG_spec, hL_card⟩ := cubeExpander_small_lambda m s
  have hs_ge : 4 * L_n ≤ (2 : ℝ) ^ s := by
    have hc : Nat.ceil (4 * L_n) ≤ 2 ^ s := Nat.le_pow_clog (by norm_num) _
    exact (Nat.le_ceil _).trans (by exact_mod_cast hc)
  have hs_lt : (2 : ℝ) ^ s < 10 * L_n := by
    have hs_pos : 0 < s := Nat.clog_pos (by norm_num) (by
      exact Nat.one_lt_cast.mp (by
        have : (1 : ℝ) < (Nat.ceil (4 * L_n) : ℝ) := lt_of_lt_of_le (by linarith only [hL_gt16])
          (Nat.le_ceil _)
        exact_mod_cast this))
    have hprev : 2 ^ (s - 1) < Nat.ceil (4 * L_n) :=
      (Nat.lt_clog_iff_pow_lt (b := 2) (by norm_num)).mp (Nat.sub_lt hs_pos Nat.zero_lt_one)
    have h2 : 2 ^ s < 2 * Nat.ceil (4 * L_n) := by
      calc 2 ^ s = 2 ^ ((s - 1) + 1) := by congr 1; omega
        _ = 2 * 2 ^ (s - 1) := by rw [pow_succ']
        _ < 2 * Nat.ceil (4 * L_n) := by omega
    have h2r : (2 : ℝ) ^ s < 2 * (Nat.ceil (4 * L_n) : ℝ) := by exact_mod_cast h2
    have hclt : (Nat.ceil (4 * L_n) : ℝ) < 4 * L_n + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [h2r, hclt, hL_gt16]
  have hlam_ub : (1 : ℝ) / 2 ^ s ≤ 1 / (4 * L_n) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hs_ge
  obtain ⟨hlog2_lt1, hlog2_ge, hlog3_lt2, _, hlog3600_lt9⟩ := c20_log_consts
  have hlog2n : Real.log (2 * (n : ℝ)) = Real.log 2 + L_n :=
    Real.log_mul (by norm_num) hn_pos_r.ne'
  have hm_lt : (m : ℝ) ≤ 3 * L_n := by
    have h2m_r : (2 : ℝ) ^ m < 2 * (n : ℝ) := by exact_mod_cast h2m_2n
    have hlog_pow : (m : ℝ) * Real.log 2 < Real.log (2 * (n : ℝ)) := by
      have h := Real.log_lt_log (by positivity) h2m_r
      rwa [Real.log_pow] at h
    have hm1 : (m : ℝ) * (1 / 2) < L_n + 1 := by
      have : (m : ℝ) * (1 / 2) ≤ (m : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2_ge.le (Nat.cast_nonneg _)
      linarith only [this, hlog_pow, hlog2n, hlog2_lt1]
    linarith only [hm1, hL_gt16]
  have hL_ub : (Fintype.card (GF2 ℓ × GF2 ℓ) : ℝ) ≤ 3600 * L_n ^ 4 := by
    rw [hL_card, Nat.cast_pow, Nat.cast_ofNat]
    have h2l : (2 : ℝ) ^ ℓ ≤ 60 * L_n ^ 2 := by
      have hlogm_le : (2 : ℝ) ^ (Nat.log 2 m) ≤ (m : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : m ≠ 0)
      have h2ℓ_eq : (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ (Nat.log 2 m) * (2 : ℝ) ^ s := by
        dsimp [ℓ, labelBits]
        rw [pow_add, pow_add, pow_one]; ring
      rw [h2ℓ_eq]
      have hm2 : 2 * (2 : ℝ) ^ (Nat.log 2 m) ≤ 6 * L_n := by linarith only [hlogm_le, hm_lt]
      have hmul := mul_le_mul hm2 hs_lt.le (by positivity) (by positivity)
      linarith only [hmul, show (6 * L_n) * (10 * L_n) = 60 * L_n ^ 2 by ring]
    have hsq := pow_le_pow_left₀ (by positivity) h2l 2
    have h2eq : (2 : ℝ) ^ (2 * ℓ) = ((2 : ℝ) ^ ℓ) ^ 2 := by rw [mul_comm 2 ℓ, pow_mul]
    have h60 : (60 * L_n ^ 2) ^ 2 = 3600 * L_n ^ 4 := by ring
    linarith only [hsq, h2eq, h60]
  let u_eff : ℝ := u - Real.log 3
  have hueff_gt : u / 2 < u_eff := by dsimp [u_eff]; linarith only [hu16, hlog3_lt2]
  have hueff_pos : 0 < u_eff := by linarith only [hu_pos, hueff_gt]
  let t : ℕ := Nat.ceil (Real.log (2 * (n : ℝ)) / u_eff)
  have ht_ge : Real.log (2 * (n : ℝ)) / u_eff ≤ (t : ℝ) := Nat.le_ceil _
  have ht_lt : (t : ℝ) < Real.log (2 * (n : ℝ)) / u_eff + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by linarith only [hn_ge1])) hueff_pos.le)
  have hρ_ub : 2 * (1 / L_n) + 1 / (2 : ℝ) ^ s ≤ 3 / L_n := by
    have h1 : (1 : ℝ) / (2 : ℝ) ^ s ≤ 1 / L_n := by
      have : (1 : ℝ) / (4 * L_n) ≤ 1 / L_n :=
        div_le_div_of_nonneg_left (by norm_num) hL_pos (by linarith only [hL_pos])
      exact hlam_ub.trans this
    have h2eq : 2 * (1 / L_n) = 2 / L_n := by ring
    have h3eq : 2 / L_n + 1 / L_n = 3 / L_n := by ring
    rw [h2eq]
    linarith only [h1, h3eq]
  have hρ_lt : (Fintype.card (Cube m) : ℝ) * (3 / L_n) ^ (t + 1) < 1 := by
    have ht1_gt : Real.log (2 * (n : ℝ)) / u_eff < ((t + 1 : ℕ) : ℝ) := by
      push_cast; linarith only [ht_ge]
    have hmul : Real.log (2 * (n : ℝ)) < ((t + 1 : ℕ) : ℝ) * u_eff := by
      have h1 := mul_lt_mul_of_pos_right ht1_gt hueff_pos
      rwa [div_mul_cancel₀ _ hueff_pos.ne'] at h1
    have hexp_lt : 2 * (n : ℝ) < Real.exp (((t + 1 : ℕ) : ℝ) * u_eff) := by
      have h := Real.exp_lt_exp.mpr hmul; rwa [Real.exp_log (by positivity)] at h
    have hrhs_eq : Real.exp (((t + 1 : ℕ) : ℝ) * u_eff) = (L_n / 3) ^ (t + 1) := by
      have hdiv_pos : 0 < L_n / 3 := by positivity
      calc Real.exp (((t + 1 : ℕ) : ℝ) * u_eff)
          = Real.exp (((t + 1 : ℕ) : ℝ) * Real.log (L_n / 3)) := by
              congr 2; rw [Real.log_div hL_pos.ne' (by norm_num)]
        _ = (Real.exp (Real.log (L_n / 3))) ^ (t + 1) := Real.exp_nat_mul _ _
        _ = (L_n / 3) ^ (t + 1) := by rw [Real.exp_log hdiv_pos]
    have hV_lt : (Fintype.card (Cube m) : ℝ) < (L_n / 3) ^ (t + 1) := by
      have hV2 : (Fintype.card (Cube m) : ℝ) < 2 * (n : ℝ) := by exact_mod_cast hV2n
      linarith only [hV2, hexp_lt, hrhs_eq]
    have hpow_pos : 0 < (L_n / 3) ^ (t + 1) := pow_pos (by positivity) (t + 1)
    have hinv_pow : (3 / L_n) ^ (t + 1) = ((L_n / 3) ^ (t + 1))⁻¹ := by
      rw [← inv_pow, inv_div]
    rw [hinv_pow, ← div_eq_mul_inv, div_lt_one hpow_pos]
    exact hV_lt
  have herr_lt : ((t + 1 : ℕ) : ℝ) * (2 * (1 / L_n)) < 1 := by
    have ht1_le : ((t + 1 : ℕ) : ℝ) ≤ 4 * L_n / u + 2 := by
      have h2n_le : Real.log (2 * (n : ℝ)) ≤ 2 * L_n := by linarith only [hlog2n, hlog2_lt1, hL_gt16]
      have h1 : Real.log (2 * (n : ℝ)) / u_eff ≤ (2 * L_n) / (u / 2) :=
        div_le_div₀ (by positivity) h2n_le (by positivity) hueff_gt.le
      have h2 : (2 * L_n) / (u / 2) = 4 * L_n / u := by ring
      push_cast; linarith only [ht_lt, h1, h2]
    have h2eq : 2 * (1 / L_n) = 2 / L_n := by ring
    have h1 : ((t + 1 : ℕ) : ℝ) * (2 / L_n) ≤ (4 * L_n / u + 2) * (2 / L_n) :=
      mul_le_mul_of_nonneg_right ht1_le (by positivity)
    have hid : (4 * L_n / u + 2) * (2 / L_n) = 8 / u + 4 / L_n := by
      field_simp [hu_pos.ne', hL_pos.ne']; ring
    have h8 : 8 / u ≤ 1 / 2 := by rw [div_le_iff₀ hu_pos]; linarith only [hu16]
    have h4 : 4 / L_n ≤ 1 / 4 := by rw [div_le_iff₀ hL_pos]; linarith only [hL_gt16]
    rw [h2eq]
    linarith only [h1, hid, h8, h4]
  have hcomp := walkConjCircuit_computesPromiseMaj_of_params hn_pos hNV hV2n hG_spec
    (one_div_two_pow_le_one s) (cubeExpander_nbr_bijective m ℓ) t hρ_ub hρ_lt herr_lt
  let C := walkConjCircuit (cubeExpander m ℓ) t (wrapV hn_pos)
  have hgc_eq : (C.gateCount : ℝ) =
      ((Fintype.card (Cube m) : ℝ) + 1) * (Fintype.card (GF2 ℓ × GF2 ℓ) : ℝ) ^ t + 1 := by
    exact_mod_cast walkConjCircuit_gateCount (cubeExpander m ℓ) t (wrapV hn_pos)
  have hL_ge1 : (1 : ℝ) ≤ (Fintype.card (GF2 ℓ × GF2 ℓ) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := GF2 ℓ × GF2 ℓ)
  have hLt_ge1 : (1 : ℝ) ≤ (Fintype.card (GF2 ℓ × GF2 ℓ) : ℝ) ^ t := one_le_pow₀ hL_ge1
  have hgc_le : (C.gateCount : ℝ) ≤ 3 * (n : ℝ) * (3600 * L_n ^ 4) ^ t := by
    have hV1 : (Fintype.card (Cube m) : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have : Fintype.card (Cube m) + 1 ≤ 2 * n := hV2n
      exact_mod_cast this
    have h1_le : (1 : ℝ) ≤ (n : ℝ) * (Fintype.card (GF2 ℓ × GF2 ℓ) : ℝ) ^ t :=
      one_le_mul_of_one_le_of_one_le hn_ge1 hLt_ge1
    have hpowL : (Fintype.card (GF2 ℓ × GF2 ℓ) : ℝ) ^ t ≤ (3600 * L_n ^ 4) ^ t :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hL_ub t
    have h2n_lt : ((Fintype.card (Cube m) : ℝ) + 1) * (Fintype.card (GF2 ℓ × GF2 ℓ) : ℝ) ^ t + 1 ≤
        3 * (n : ℝ) * (Fintype.card (GF2 ℓ × GF2 ℓ) : ℝ) ^ t := by
      have hmul := mul_le_mul_of_nonneg_right hV1
        (by positivity : 0 ≤ (Fintype.card (GF2 ℓ × GF2 ℓ) : ℝ) ^ t)
      linarith only [hmul, h1_le]
    have h3n_le := mul_le_mul_of_nonneg_left hpowL (by positivity : 0 ≤ 3 * (n : ℝ))
    linarith only [hgc_eq, h2n_lt, h3n_le]
  have hlog_gc : Real.log (3 * (n : ℝ) * (3600 * L_n ^ 4) ^ t) ≤ (5 + delta') * L_n := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hn_pos_r.ne',
      Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have hlog_n_eq : Real.log (n : ℝ) = L_n := rfl
    rw [hlog_n_eq]
    have hcoeff_ub : (4 * u + Real.log 3600) / u_eff ≤ 4 + delta' / 2 := by
      have h72d : 72 ≤ delta' * u := by
        have h1 := (div_le_iff₀ hdelta').mp hu_72d
        linarith only [h1, show u * delta' = delta' * u by ring]
      have hdu_eff : 36 ≤ delta' * u_eff := by
        have h2 : delta' * (u / 2) ≤ delta' * u_eff :=
          mul_le_mul_of_nonneg_left hueff_gt.le hdelta'.le
        linarith only [h72d, h2]
      have hu_sub : 4 * (Real.log 3) ≤ (delta' / 4) * u_eff := by
        linarith only [hdu_eff, hlog3_lt2]
      have h9_sub : Real.log 3600 ≤ (delta' / 4) * u_eff := by
        linarith only [hdu_eff, hlog3600_lt9]
      have hnum : 4 * u + Real.log 3600 ≤ (4 + delta' / 2) * u_eff := by
        have hid : 4 * u = 4 * u_eff + 4 * Real.log 3 := by dsimp [u_eff]; ring
        linarith only [hid, hu_sub, h9_sub]
      exact (div_le_iff₀ hueff_pos).mpr hnum
    have ht_prod : (t : ℝ) * (Real.log 3600 + 4 * u) ≤
        (L_n + Real.log 2) * ((4 * u + Real.log 3600) / u_eff) + (Real.log 3600 + 4 * u) := by
      have hlog3600_nn : 0 ≤ Real.log 3600 := Real.log_nonneg (by norm_num)
      have ht_le : (t : ℝ) ≤ (L_n + Real.log 2) / u_eff + 1 := by
        have ht_lt' := ht_lt
        rw [hlog2n, add_comm (Real.log 2) L_n] at ht_lt'
        exact ht_lt'.le
      have hmul := mul_le_mul_of_nonneg_right ht_le (by positivity : 0 ≤ Real.log 3600 + 4 * u)
      have hid : ((L_n + Real.log 2) / u_eff + 1) * (Real.log 3600 + 4 * u) =
          (L_n + Real.log 2) * ((4 * u + Real.log 3600) / u_eff) + (Real.log 3600 + 4 * u) := by
        field_simp [hueff_pos.ne']; ring
      linarith only [hmul, hid]
    have hconst_err : Real.log 3 + Real.log 2 * ((4 * u + Real.log 3600) / u_eff) +
        (Real.log 3600 + 4 * u) ≤ 6 * u := by
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hrat_le5 : (4 * u + Real.log 3600) / u_eff ≤ 5 := by
        linarith only [hcoeff_ub, hdelta'_le1]
      have hmul2 : Real.log 2 * ((4 * u + Real.log 3600) / u_eff) ≤ 5 := by
        have := mul_le_mul_of_nonneg_left hrat_le5 hlog2_nn
        linarith only [this, hlog2_lt1]
      linarith only [hlog3_lt2, hmul2, hlog3600_lt9, hu16]
    have h6u_le : 6 * u ≤ (delta' / 2) * L_n := by
      have h72d : 72 ≤ delta' * u := by
        have h1 := (div_le_iff₀ hdelta').mp hu_72d
        linarith only [h1, show u * delta' = delta' * u by ring]
      have hmul := mul_le_mul_of_nonneg_right h72d hu_pos.le
      have h6u : 6 * u ≤ (delta' / 2) * (u ^ 2 / 2) := by nlinarith only [hmul, hu_pos]
      exact h6u.trans (mul_le_mul_of_nonneg_left hsq_sq_u (by linarith only [hdelta']))
    have hL_term : L_n * ((4 * u + Real.log 3600) / u_eff) ≤ (4 + delta' / 2) * L_n := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hcoeff_ub hL_pos.le
    push_cast
    linarith only [ht_prod, hconst_err, h6u_le, hL_term]
  have hrpow : 3 * (n : ℝ) * (3600 * L_n ^ 4) ^ t ≤ (n : ℝ) ^ (5 + delta') := by
    rw [← Real.exp_log (by positivity : 0 < 3 * (n : ℝ) * (3600 * L_n ^ 4) ^ t),
      Real.rpow_def_of_pos hn_pos_r]
    have hexp_eq : Real.log (n : ℝ) * (5 + delta') = (5 + delta') * L_n := by
      dsimp [L_n]; ring
    exact Real.exp_le_exp.mpr (by linarith only [hlog_gc, hexp_eq])
  have hrpow_d : (n : ℝ) ^ (5 + delta') ≤ (n : ℝ) ^ (5 + delta) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith only [hdelta'_le])
  have hrpow_7 : (n : ℝ) ^ (5 + delta) ≤ (n : ℝ) ^ (7 + delta) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith only [hdelta])
  exact ⟨C, hcomp, hgc_le.trans (hrpow.trans hrpow_d),
    hgc_le.trans (hrpow.trans (hrpow_d.trans hrpow_7))⟩

/-- Finite-difference perturbation bound for `monoRecExp α k` near `α₀ = 3`: for `k ≥ 1`,
`0 < δ`, and `η := min 3 (δ / (4 * k))`, `monoRecExp (3 + η) k ≤ monoRecExp 3 k + δ / 2`. -/
theorem monoRecExp_three_perturb (k : ℕ) (hk : 1 ≤ k) {delta : ℝ} (hdelta : 0 < delta) :
    let eta := min 3 (delta / (4 * (k : ℝ)))
    0 < eta ∧ monoRecExp (3 + eta) k ≤ monoRecExp 3 k + delta / 2 := by
  intro eta
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have heta_pos : 0 < eta := lt_min (by norm_num) (by positivity)
  have heta_le3 : eta ≤ 3 := min_le_left _ _
  have heta_led : eta ≤ delta / (4 * (k : ℝ)) := min_le_right _ _
  refine ⟨heta_pos, ?_⟩
  let r₀ : ℝ := 2 / 3
  let r₁ : ℝ := (2 + eta) / (3 + eta)
  have hr0_pos : 0 < r₀ := by norm_num
  have hr0_le : r₀ ≤ r₁ := by
    dsimp [r₀, r₁]; rw [div_le_div_iff₀ (by norm_num) (by linarith only [heta_pos])]; nlinarith only [heta_pos]
  have hr1_le : r₁ ≤ 5 / 6 := by
    dsimp [r₁]; rw [div_le_div_iff₀ (by linarith only [heta_pos]) (by norm_num)]; linarith only [heta_le3]
  have hr1_lt1 : r₁ < 1 := by linarith only [hr1_le]
  have hr_diff : r₁ - r₀ ≤ eta / 9 := by
    dsimp [r₀, r₁]
    have hid : (2 + eta) / (3 + eta) - 2 / 3 = eta / (3 * (3 + eta)) := by
      field_simp [(by linarith only [heta_pos] : 3 + eta ≠ 0)]; ring
    rw [hid]
    exact div_le_div_of_nonneg_left heta_pos.le (by norm_num) (by linarith only [heta_pos])
  have hpow_diff : ∀ m : ℕ, r₁ ^ m - r₀ ^ m ≤ (m : ℝ) * (r₁ - r₀) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hr0_pow_le1 : r₀ ^ m ≤ 1 := pow_le_one₀ hr0_pos.le (by norm_num)
      have hr1_nn : 0 ≤ r₁ := hr0_pos.le.trans hr0_le
      have hstep : r₁ ^ (m + 1) - r₀ ^ (m + 1) =
          r₁ * (r₁ ^ m - r₀ ^ m) + (r₁ - r₀) * r₀ ^ m := by
        rw [pow_succ', pow_succ']; ring
      have h1 : r₁ * (r₁ ^ m - r₀ ^ m) ≤ 1 * ((m : ℝ) * (r₁ - r₀)) :=
        mul_le_mul hr1_lt1.le ih (sub_nonneg.mpr (pow_le_pow_left₀ hr0_pos.le hr0_le m)) zero_le_one
      have h2 : (r₁ - r₀) * r₀ ^ m ≤ (r₁ - r₀) * 1 :=
        mul_le_mul_of_nonneg_left hr0_pow_le1 (sub_nonneg.mpr hr0_le)
      push_cast
      linarith only [hstep, h1, h2]
  have hden0 : 1 / 3 ≤ 1 - r₀ ^ k := by
    have hrk : r₀ ^ k ≤ 2 / 3 := by
      have h := pow_le_pow_of_le_one hr0_pos.le (by norm_num : r₀ ≤ 1) hk
      simpa only [pow_one] using h
    linarith only [hrk]
  have hden1 : 1 / 6 ≤ 1 - r₁ ^ k := by
    have hr1_nn : 0 ≤ r₁ := hr0_pos.le.trans hr0_le
    have hrk : r₁ ^ k ≤ 5 / 6 := by
      have h := pow_le_pow_of_le_one hr1_nn hr1_lt1.le hk
      simpa only [pow_one] using h.trans (by linarith only [hr1_le])
    linarith only [hrk]
  have hden_prod : 1 / 18 ≤ (1 - r₁ ^ k) * (1 - r₀ ^ k) := by nlinarith only [hden0, hden1]
  have hexp_eq0 : monoRecExp 3 k = 1 / (1 - r₀ ^ k) := by dsimp [monoRecExp, r₀]; norm_num
  have hexp_eq1 : monoRecExp (3 + eta) k = 1 / (1 - r₁ ^ k) := by
    dsimp [monoRecExp, r₁]; congr 3; ring
  rw [hexp_eq1, hexp_eq0]
  have hdiff_eq : 1 / (1 - r₁ ^ k) - 1 / (1 - r₀ ^ k) =
      (r₁ ^ k - r₀ ^ k) / ((1 - r₁ ^ k) * (1 - r₀ ^ k)) := by
    field_simp [(by linarith only [hden0] : 1 - r₀ ^ k ≠ 0),
      (by linarith only [hden1] : 1 - r₁ ^ k ≠ 0)]
    ring
  have hnum_le : r₁ ^ k - r₀ ^ k ≤ delta / 36 := by
    have h1 := (hpow_diff k).trans (mul_le_mul_of_nonneg_left hr_diff hk_pos.le)
    have h2 : (k : ℝ) * (eta / 9) ≤ (k : ℝ) * ((delta / (4 * (k : ℝ))) / 9) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right heta_led (by norm_num)) hk_pos.le
    have h3 : (k : ℝ) * ((delta / (4 * (k : ℝ))) / 9) = delta / 36 := by
      field_simp [hk_pos.ne']; ring
    linarith only [h1, h2, h3]
  have hquo : (r₁ ^ k - r₀ ^ k) / ((1 - r₁ ^ k) * (1 - r₀ ^ k)) ≤ delta / 2 := by
    have h1 := div_le_div₀ (by positivity) hnum_le (by norm_num : (0 : ℝ) < 1 / 18) hden_prod
    linarith only [h1, show (delta / 36) / (1 / 18 : ℝ) = delta / 2 by ring]
  linarith only [hdiff_eq, hquo]

/-- Explicit family graph bundle for parametric `Theorem 7` and `Corollary 8`: a `d`-regular
`λ`-spectral expander on `V` (`n ≤ |V| < 2n`) with `16 ln n ≤ |L| ≤ 32 ln n`, `λ ≤ 2 / √|L|`, and
bijective label step maps. -/
structure ExpanderFamilyGraph (n : ℕ) where
  -- Vertex type.
  V : Type
  -- Label type.
  L : Type
  -- Finiteness of vertices.
  instFV : Fintype V
  -- Finiteness of labels.
  instFL : Fintype L
  -- Nonemptiness of vertices.
  instNV : Nonempty V
  -- Nonemptiness of labels.
  instNL : Nonempty L
  -- Decidable equality on vertices.
  instDV : DecidableEq V
  -- Labelled transition graph.
  G : LabelledGraph V L
  -- Spectral bound `lam`.
  lam : ℝ
  -- Vertex lower bound `n ≤ |V|`.
  card_V_ge : n ≤ @Fintype.card V instFV
  -- Vertex upper bound `|V| < 2 * n`.
  card_V_lt : @Fintype.card V instFV < 2 * n
  -- Degree lower bound `16 ln n ≤ |L|`.
  deg_ge : 16 * Real.log (n : ℝ) ≤ (@Fintype.card L instFL : ℝ)
  -- Degree upper bound `|L| ≤ 32 ln n`.
  deg_le : (@Fintype.card L instFL : ℝ) ≤ 32 * Real.log (n : ℝ)
  -- Spectral expansion property.
  isSpec : @IsSpectral V L instFV instFL G lam
  -- Ramanujan spectral bound `lam ≤ 2 / √|L|`.
  lam_le : lam ≤ 2 / Real.sqrt (@Fintype.card L instFL : ℝ)
  -- Bijectivity of every label transition map `v ↦ G.nbr v e`.
  step_bij : ∀ e : L, Function.Bijective (fun v : V => G.nbr v e)

/-- **Parametric `Theorem 7` (`Cook '20`, Repaired `[Cook20-E7]` `d = 16 ln n`, depth `2 + 2k`):**
Given any parametric family `G_fam` of `ExpanderFamilyGraph n` (`n ≥ 150`), `Theorem 24` plus
`Lemma 23` and `Lemma 22` yields monotone circuits of exact depth `2 + 2 * k` solving `ε`-promise
majority with size `≤ n ^ (1 / (1 - (2 / 3) ^ k) + δ)`. -/
theorem theorem_7_parametric {eps : ℝ} (heps0 : 0 < eps) (heps_half : eps < 1 / 2)
    (k : ℕ) (hk : 1 ≤ k) (delta : ℝ) (hdelta : 0 < delta)
    (G_fam : ∀ n : ℕ, 150 ≤ n → ExpanderFamilyGraph n) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n →
        ∃ C : LayeredMono n (2 + 2 * k) true,
          ComputesPromiseMaj n eps C.eval ∧
          (C.gateCount : ℝ) ≤ (n : ℝ) ^ (1 / (1 - (2 / 3 : ℝ) ^ k) + delta) := by
  let eta := min 3 (delta / (4 * (k : ℝ)))
  obtain ⟨heta_pos, hpert⟩ := monoRecExp_three_perturb k hk hdelta
  obtain ⟨N_base, hNb150, h24⟩ := theorem_24_parametric heta_pos
  have h_base : ∀ b : ℕ, N_base ≤ b →
      ∃ C : LayeredMono b 3 true,
        ComputesPromiseMaj b (1 / Real.log (b : ℝ)) C.eval ∧
        (C.gateCount : ℝ) ≤ 1 * (b : ℝ) ^ (3 + eta) := by
    intro b hb
    let inst := G_fam b (le_trans hNb150 hb)
    let _ := inst.instFV; let _ := inst.instFL
    let _ := inst.instNV; let _ := inst.instNL; let _ := inst.instDV
    obtain ⟨C, hcomp, hgc⟩ := h24 b inst.G inst.lam hb inst.card_V_ge inst.card_V_lt
      inst.deg_ge inst.deg_le inst.isSpec inst.lam_le inst.step_bij
    exact ⟨C, hcomp, by simpa only [one_mul] using hgc⟩
  obtain ⟨N₀, _K_q, _D_q, hN016, _hKq, _hDq, hmain⟩ :=
    compose_amp_with_lemma23 heps0 heps_half k hk (by linarith only [heta_pos] : 1 < 3 + eta)
      le_rfl N_base h_base (delta / 2) (by positivity)
  have hexp3 : monoRecExp 3 k = 1 / (1 - (2 / 3 : ℝ) ^ k) := by
    dsimp [monoRecExp]; norm_num
  refine ⟨N₀, hN016, fun n hn => ?_⟩
  obtain ⟨C, hcomp, _, hgc⟩ := hmain n hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 16) (hN016.trans hn)
  have hle_exp : monoRecExp (3 + eta) k + delta / 2 ≤ 1 / (1 - (2 / 3 : ℝ) ^ k) + delta := by
    linarith only [hpert, hexp3]
  exact ⟨C, hcomp, hgc.trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 hle_exp)⟩

/-- **`Corollary 8` (`Cook '20`, Depth-6 `n ^ (9/5 + δ)` Promise Majority):**
Instantiating `theorem_7_parametric` at `k = 2` gives `2 + 2 * 2 = 6` monotone layers and
strictly subquadratic size `n ^ (9 / 5 + δ)` (`1 / (1 - (2/3)^2) = 9/5`). -/
theorem corollary_8_depth_6 {eps : ℝ} (heps0 : 0 < eps) (heps_half : eps < 1 / 2)
    (delta : ℝ) (hdelta : 0 < delta)
    (G_fam : ∀ n : ℕ, 150 ≤ n → ExpanderFamilyGraph n) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n →
        ∃ C : LayeredMono n 6 true,
          ComputesPromiseMaj n eps C.eval ∧
          (C.gateCount : ℝ) ≤ (n : ℝ) ^ ((9 / 5 : ℝ) + delta) := by
  obtain ⟨N₀, hN16, hmain⟩ := theorem_7_parametric heps0 heps_half 2 (by decide) delta hdelta G_fam
  have h95 : (1 / (1 - (2 / 3 : ℝ) ^ (2 : ℕ)) : ℝ) = 9 / 5 := by norm_num
  rw [h95] at hmain
  exact ⟨N₀, hN16, hmain⟩

/-- **Unconditional `0`-BB `Theorem 7` via `cubeExpander` (depth `2 + 2 * k`, exponent `1/(1-(6/7)^k)`):**
Applying `compose_amp_with_lemma23` at `α = 7` to `theorem_24_cubeExpander_unconditional` gives
completely unconditional (`0`-BB) monotone circuits of exact depth `2 + 2 * k` solving `ε`-promise
majority in size `≤ n ^ (1 / (1 - (6 / 7) ^ k) + δ)`. -/
theorem theorem_7_cubeExpander_unconditional {eps : ℝ} (heps0 : 0 < eps) (heps_half : eps < 1 / 2)
    (k : ℕ) (hk : 1 ≤ k) (delta : ℝ) (hdelta : 0 < delta) :
    ∃ (N₀ : ℕ) (K_q D_q : ℝ), 16 ≤ N₀ ∧ 0 < K_q ∧ 0 ≤ D_q ∧
      ∀ n : ℕ, N₀ ≤ n →
        ∃ C : LayeredMono n (2 + 2 * k) true,
          ComputesPromiseMaj n eps C.eval ∧
          (C.gateCount : ℝ) ≤
            K_q * (n : ℝ) ^ (1 / (1 - (6 / 7 : ℝ) ^ k)) *
              (Real.log (n : ℝ)) ^ (D_q * Real.log (Real.log (n : ℝ))) ∧
          (C.gateCount : ℝ) ≤ (n : ℝ) ^ (1 / (1 - (6 / 7 : ℝ) ^ k) + delta) := by
  obtain ⟨N_base, _h150, h24⟩ := theorem_24_cubeExpander_unconditional (delta := 1) one_pos
  have h_base : ∀ b : ℕ, N_base ≤ b →
      ∃ C : LayeredMono b 3 true,
        ComputesPromiseMaj b (1 / Real.log (b : ℝ)) C.eval ∧
        (C.gateCount : ℝ) ≤ 1 * (b : ℝ) ^ (7 : ℝ) := by
    intro b hb
    obtain ⟨C, hcomp, h5, _h7⟩ := h24 b hb
    have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by
      exact_mod_cast le_trans (by decide : 1 ≤ 150) (le_trans _h150 hb)
    have h67 : (b : ℝ) ^ (5 + (1 : ℝ)) ≤ (b : ℝ) ^ (7 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hb_ge1 (by norm_num)
    exact ⟨C, hcomp, by simpa only [one_mul] using h5.trans h67⟩
  obtain ⟨N₀, K_q, D_q, hN16, hKq, hDq, hmain⟩ :=
    compose_amp_with_lemma23 heps0 heps_half k hk (by norm_num : (1 : ℝ) < 7) le_rfl
      N_base h_base delta hdelta
  have hexp7 : monoRecExp 7 k = 1 / (1 - (6 / 7 : ℝ) ^ k) := by
    dsimp [monoRecExp]; norm_num
  rw [hexp7] at hmain
  exact ⟨N₀, K_q, D_q, hN16, hKq, hDq, hmain⟩

/-- **Unconditional `0`-BB Depth-12 Subquadratic `cubeExpander` Corollary (`16807 / 9031 < 1.87 < 2`):**
At `k = 5` (`2 + 2 * 5 = 12` monotone layers), `1 / (1 - (6/7)^5) = 16807 / 9031 < 2`, giving
unconditional `0`-BB subquadratic `AC⁰` promise-majority circuits of size `≤ n ^ (16807 / 9031 + δ)`. -/
theorem corollary_cubeExpander_depth_12_subquadratic {eps : ℝ} (heps0 : 0 < eps)
    (heps_half : eps < 1 / 2) (delta : ℝ) (hdelta : 0 < delta) :
    ((16807 / 9031 : ℝ) < 2) ∧
    ∃ (N₀ : ℕ) (K_q D_q : ℝ), 16 ≤ N₀ ∧ 0 < K_q ∧ 0 ≤ D_q ∧
      ∀ n : ℕ, N₀ ≤ n →
        ∃ C : LayeredMono n 12 true,
          ComputesPromiseMaj n eps C.eval ∧
          (C.gateCount : ℝ) ≤ (n : ℝ) ^ ((16807 / 9031 : ℝ) + delta) := by
  have hsubq : (16807 / 9031 : ℝ) < 2 := by norm_num
  obtain ⟨N₀, K_q, D_q, hN16, hKq, hDq, hmain⟩ :=
    theorem_7_cubeExpander_unconditional heps0 heps_half 5 (by decide) delta hdelta
  have h16807 : (1 / (1 - (6 / 7 : ℝ) ^ (5 : ℕ)) : ℝ) = 16807 / 9031 := by norm_num
  refine ⟨hsubq, N₀, K_q, D_q, hN16, hKq, hDq, fun n hn => ?_⟩
  obtain ⟨C, hcomp, _, hgc⟩ := hmain n hn
  rw [h16807] at hgc
  exact ⟨C, hcomp, hgc⟩

/-- **Physical Clocked `BinaryMachine` Walk-Clause & Walk-Descriptor Compiler (`BMPolyTimeFn`):**
Given any `BMPolyTimeFn` length-bounded expander transition oracle `nbrFn` (`|(nbrFn z)| ≤ |fstWord z|`),
the `t`-step walk-trace clause assembler `walkTrace` iterating `nbrFn` across a label sequence runs in
`CorePolyTimeFn` and `BMPolyTimeFn` (physical clocked `BinaryMachine` polynomial time). Similarly,
the explicit unary-parameterized circuit size-budget encoder `c20CubeWalkDescGen` lies in `BMPolyTimeFn`. -/
theorem walkTraceClauseGen_in_bmPolyTimeFn {nbrFn : Word → Word}
    (hnbr : BMPolyTimeFn nbrFn) (hfix : ∀ z : Word, (nbrFn z).length ≤ (fstWord z).length) :
    let step : Bool → Word → Word → Word := fun _ acc _ =>
      let budget := fstWord acc
      let rest := sndWord acc
      let curV := fstWord rest
      let remEs := fstWord (sndWord rest)
      let clauseW := sndWord (sndWord rest)
      if budget.isEmpty then acc
      else if remEs.isEmpty then pairWord budget.tail (pairWord curV (pairWord remEs clauseW))
      else
        let lbl := fstWord remEs
        let rem' := sndWord remEs
        let nextV := nbrFn (pairWord curV lbl)
        pairWord budget.tail (pairWord nextV (pairWord rem' (pairWord curV clauseW)))
    let runWalk : Word → Word := fun u =>
      let v0 := fstWord (fstWord u)
      let esW := sndWord (fstWord u)
      let bud := sndWord u
      (bud.foldl (fun a b => step b a u) (pairWord bud (pairWord v0 (pairWord esW []))))
    BMPolyTimeFn runWalk ∧
    BMPolyTimeFn (fun x : Word =>
      pairWord x (List.replicate (1 * (x.length + 1) ^ 7 + 1) true)) := by
  intro step runWalk
  have hnbr_core : CorePolyTimeFn nbrFn := (corePolyTimeFn_iff_bmPolyTimeFn nbrFn).mpr hnbr
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hbud := core_fst_of hacc
  have hrest := core_snd_of hacc
  have hcurV := core_fst_of hrest
  have hsrest := core_snd_of hrest
  have hremEs := core_fst_of hsrest
  have hclauseW := core_snd_of hsrest
  have hnextV : CorePolyTimeFn (fun p =>
      nbrFn (pairWord (fstWord (sndWord (fstWord (sndWord p))))
        (fstWord (fstWord (sndWord (sndWord (fstWord (sndWord p)))))))) :=
    core_comp hnbr_core (core_pair hcurV (core_fst_of hremEs))
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hbud) hacc
      (core_ite (core_isNil_of hremEs)
        (core_pair (core_tailW_of hbud) (core_pair hcurV (core_pair hremEs hclauseW)))
        (core_pair (core_tailW_of hbud)
          (core_pair hnextV (core_pair (core_snd_of hremEs) (core_pair hcurV hclauseW)))))).of_eq
      fun p => by
        dsimp only [step]
        cases (fstWord (fstWord (sndWord p))).isEmpty <;>
          cases (fstWord (sndWord (sndWord (fstWord (sndWord p))))).isEmpty <;> rfl
  let Inv : Word → Word → Prop := fun u acc =>
    ∃ remB curV remEs clauseW,
      acc = pairWord remB (pairWord curV (pairWord remEs clauseW)) ∧
      remB.length ≤ (sndWord u).length ∧
      curV.length ≤ (fstWord (fstWord u)).length ∧
      remEs.length ≤ (sndWord (fstWord u)).length ∧
      clauseW.length ≤ ((sndWord u).length - remB.length) * (2 * u.length + 1)
  have hinit : CorePolyTimeFn (fun u : Word =>
      pairWord (sndWord u) (pairWord (fstWord (fstWord u)) (pairWord (sndWord (fstWord u)) []))) :=
    core_pair core_snd (core_pair (core_fst_of core_fst) (core_pair (core_snd_of core_fst) (core_const [])))
  have hloop := core_loopBits_bounded core_snd hinit hstep Inv 16 2
    (fun u => ⟨sndWord u, fstWord (fstWord u), sndWord (fstWord u), [], rfl,
      le_rfl, le_rfl, le_rfl, Nat.zero_le _⟩)
    (fun u _ acc ⟨remB, curV, remEs, clauseW, hacc_eq, hrb, hcv, hre, hcw⟩ => by
      subst hacc_eq
      have hu1 : (fstWord (fstWord u)).length ≤ u.length :=
        (fstWord_length_le _).trans (fstWord_length_le _)
      have hu2 : (sndWord (fstWord u)).length ≤ u.length :=
        (sndWord_length_le _).trans (fstWord_length_le _)
      have hu3 : (sndWord u).length ≤ u.length := sndWord_length_le _
      have hsub_le : (sndWord u).length - remB.length ≤ u.length := (Nat.sub_le _ _).trans hu3
      have hcw_bd : clauseW.length ≤ u.length * (2 * u.length + 1) :=
        hcw.trans (Nat.mul_le_mul_right _ hsub_le)
      have hlen_acc : (pairWord remB (pairWord curV (pairWord remEs clauseW))).length ≤
          16 * (u.length + 1) ^ 2 := by
        rw [pairWord_length, pairWord_length, pairWord_length]
        nlinarith only [hrb, hcv, hre, hcw_bd, hu1, hu2, hu3]
      refine ⟨hlen_acc, ?_⟩
      cases hremB : remB with
      | nil =>
        refine ⟨[], curV, remEs, clauseW, ?_, by simp only [List.length_nil]; exact Nat.zero_le _,
          hcv, hre, ?_⟩
        · simp only [step, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte]
        · simpa [hremB] using hcw
      | cons b bs =>
        cases hremEs : remEs with
        | nil =>
          refine ⟨bs, curV, [], clauseW, ?_, ?_, hcv, ?_, ?_⟩
          · simp only [step, fstWord_pairWord, sndWord_pairWord,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, List.tail_cons]
          · have hrb' : (b :: bs).length ≤ (sndWord u).length := hremB ▸ hrb
            simp only [List.length_cons] at hrb'; omega
          · exact hremEs ▸ hre
          · have hrb' : (b :: bs).length ≤ (sndWord u).length := hremB ▸ hrb
            have hstep_sub : (sndWord u).length - (b :: bs).length ≤ (sndWord u).length - bs.length := by
              simp only [List.length_cons]; omega
            exact (hremB ▸ hcw).trans (Nat.mul_le_mul_right _ hstep_sub)
        | cons e es =>
          have hcv_next : (nbrFn (pairWord curV (fstWord (e :: es)))).length ≤
              (fstWord (fstWord u)).length := by
            have h1 := hfix (pairWord curV (fstWord (e :: es)))
            rw [fstWord_pairWord] at h1
            exact h1.trans hcv
          have hre_next : (sndWord (e :: es)).length ≤ (sndWord (fstWord u)).length :=
            (sndWord_length_le _).trans (hremEs ▸ hre)
          have hrb' : (b :: bs).length ≤ (sndWord u).length := hremB ▸ hrb
          have hcw_next : (pairWord curV clauseW).length ≤
              ((sndWord u).length - bs.length) * (2 * u.length + 1) := by
            rw [pairWord_length]
            have hcw' : clauseW.length ≤ ((sndWord u).length - (bs.length + 1)) * (2 * u.length + 1) := by
              simpa [hremB, List.length_cons] using hcw
            have hinc : (sndWord u).length - bs.length =
                ((sndWord u).length - (bs.length + 1)) + 1 := by
              simp only [List.length_cons] at hrb'; omega
            rw [hinc, Nat.add_mul, Nat.one_mul]
            omega
          refine ⟨bs, nbrFn (pairWord curV (fstWord (e :: es))), sndWord (e :: es),
            pairWord curV clauseW, ?_, ?_, hcv_next, hre_next, hcw_next⟩
          · simp only [step, fstWord_pairWord, sndWord_pairWord,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
          · simp only [List.length_cons] at hrb'; omega)
  have hdesc : CorePolyTimeFn (fun x : Word =>
      pairWord x (List.replicate (1 * (x.length + 1) ^ 7 + 1) true)) :=
    core_pair core_id ((core_consBit_of (core_polyBudget 1 7) true).of_eq
      (fun _ => (List.replicate_succ).symm))
  exact ⟨(corePolyTimeFn_iff_bmPolyTimeFn _).mp hloop,
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp hdesc⟩


end CubeExpanderAndUniformity

/-! ## Section 2: Exact Cross-Model Compilers (`RS17`, `ABO84`, `NearMax`) -/

section CrossModelCompilers

/-- Helper removing duplicate wire indices while preserving list membership. -/
private def nodupKeep {w : ℕ} (seen : List (Fin w)) : List (Fin w) → List (Fin w)
  | [] => []
  | a :: rest => if a ∈ seen then nodupKeep seen rest else a :: nodupKeep (a :: seen) rest

private theorem mem_nodupKeep_iff {w : ℕ} (seen xs : List (Fin w)) (a : Fin w) :
    a ∈ nodupKeep seen xs ↔ a ∈ xs ∧ a ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [nodupKeep]
  | cons x rest ih =>
    dsimp only [nodupKeep]
    by_cases hx : x ∈ seen
    · simp only [hx, ↓reduceIte, ih, List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact False.elim (h2 hx)
        · exact ⟨h1, h2⟩
    · simp only [hx, ↓reduceIte, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, hx⟩
        · exact ⟨Or.inr h1, fun h => h2 (Or.inr h)⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · by_cases hax : a = x
          · exact Or.inl hax
          · exact Or.inr ⟨h1, by simp [hax, h2]⟩

private theorem nodupKeep_nodup {w : ℕ} (seen xs : List (Fin w)) :
    (nodupKeep seen xs).Nodup := by
  induction xs generalizing seen with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
    dsimp only [nodupKeep]
    by_cases hx : x ∈ seen
    · simp only [hx, ↓reduceIte]; exact ih seen
    · simp only [hx, ↓reduceIte, List.nodup_cons]
      refine ⟨fun hmem => ?_, ih (x :: seen)⟩
      exact ((mem_nodupKeep_iff (x :: seen) rest x).mp hmem).2 (List.mem_cons_self)

private theorem nodupKeep_length_le {w : ℕ} (xs : List (Fin w)) :
    (nodupKeep [] xs).length ≤ w := by
  have hcard : (nodupKeep [] xs).toFinset.card ≤ (Finset.univ : Finset (Fin w)).card :=
    Finset.card_le_univ _
  rw [List.toFinset_card_of_nodup (nodupKeep_nodup [] xs), Finset.card_fin] at hcard
  exact hcard

private theorem evalMonoGateList_nodupKeep {w : ℕ} (isAnd : Bool) (vals : Fin w → Bool)
    (xs : List (Fin w)) :
    evalMonoGateList isAnd vals (nodupKeep [] xs) = evalMonoGateList isAnd vals xs := by
  cases isAnd
  · simp only [evalMonoGateList, Bool.false_eq_true, ↓reduceIte]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, mem_nodupKeep_iff, List.not_mem_nil, not_false_eq_true, and_true]
  · simp only [evalMonoGateList, ↓reduceIte]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, mem_nodupKeep_iff, List.not_mem_nil, not_false_eq_true, and_true]

/-- A single flat monotone unbounded-fan-in gate (`AND` if `isAnd`, `OR` otherwise) reading wires
in `0 ..< n + gateIdx`. -/
structure FlatMonoGate where
  -- Polarity (`true` for `AND`, `false` for `OR`).
  isAnd : Bool
  -- Input wire indices strictly preceding the gate's own flat index.
  inputs : List ℕ

/-- Flatten a `LayeredMonoChain n d pol w` into topologically ordered `FlatMonoGate`s paired
with the global wire-index map for its `w` output wires. -/
def chainToFlat : {n d : ℕ} → {pol : Bool} → {w : ℕ} →
    LayeredMonoChain n d pol w → List FlatMonoGate × (Fin w → ℕ)
  | _, 0, _, _, .base _ _ => ([], fun i => i.val)
  | n, _ + 1, pol, _, .step sub layer =>
      let res := chainToFlat sub
      let baseIdx := n + res.1.length
      let added := layer.map fun ins =>
        { isAnd := pol, inputs := (nodupKeep [] ins).map res.2 }
      (res.1 ++ added, fun j => baseIdx + j.val)

/-- Wire-value lookup over `n` primary inputs `x` and prior flat gate outputs `vals`. -/
def flatWireVal {n : ℕ} (x : BoolVec n) (vals : List Bool) (w : ℕ) : Bool :=
  if h : w < n then x ⟨w, h⟩ else vals.getD (w - n) false

/-- Evaluate a `FlatMonoGate` over `x` and prior gate values `vals`. -/
def flatGateEval {n : ℕ} (x : BoolVec n) (vals : List Bool) (g : FlatMonoGate) : Bool :=
  if g.isAnd then g.inputs.all (flatWireVal x vals) else g.inputs.any (flatWireVal x vals)

/-- Sequentially evaluate `gs : List FlatMonoGate` onto `prev`. -/
def evalFlatGates {n : ℕ} (x : BoolVec n) (gs : List FlatMonoGate) (prev : List Bool) :
    List Bool :=
  gs.foldl (fun vals g => vals ++ [flatGateEval x vals g]) prev

/-- Depth of flat wire `w` given prior gate depths `ds` (`0` for inputs `< n`). -/
def flatWireDepth (n : ℕ) (ds : List ℕ) (w : ℕ) : ℕ :=
  if w < n then 0 else ds.getD (w - n) 0

/-- Depth of `FlatMonoGate` `g` given prior gate depths `ds`. -/
def flatGateDepth (n : ℕ) (ds : List ℕ) (g : FlatMonoGate) : ℕ :=
  1 + g.inputs.foldl (fun acc w => max acc (flatWireDepth n ds w)) 0

/-- Sequentially compute per-gate depths of `gs` onto `prev`. -/
def flatDepthsFrom (n : ℕ) (gs : List FlatMonoGate) (prev : List ℕ) : List ℕ :=
  gs.foldl (fun ds g => ds ++ [flatGateDepth n ds g]) prev

/-- Per-gate depths of `gs` starting from `[]`. -/
def flatDepths (n : ℕ) (gs : List FlatMonoGate) : List ℕ :=
  flatDepthsFrom n gs []

private theorem evalFlatGates_length {n : ℕ} (x : BoolVec n) (gs : List FlatMonoGate)
    (prev : List Bool) :
    (evalFlatGates x gs prev).length = prev.length + gs.length := by
  unfold evalFlatGates
  induction gs generalizing prev with
  | nil => simp
  | cons g rest ih =>
    simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
    omega

private theorem evalFlatGates_getD_lt {n : ℕ} (x : BoolVec n) (gs : List FlatMonoGate)
    (prev : List Bool) {i : ℕ} (hi : i < prev.length) :
    (evalFlatGates x gs prev).getD i false = prev.getD i false := by
  unfold evalFlatGates
  induction gs generalizing prev with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.foldl_cons]
    have hi' : i < (prev ++ [flatGateEval x prev g]).length := by simp; omega
    rw [ih _ hi', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hi]

private theorem flatWireVal_append_eq {n : ℕ} (x : BoolVec n) (gs : List FlatMonoGate)
    (prev : List Bool) {w : ℕ} (hw : w < n + prev.length) :
    flatWireVal x (evalFlatGates x gs prev) w = flatWireVal x prev w := by
  by_cases hlt : w < n
  · simp [flatWireVal, hlt]
  · simp only [flatWireVal, hlt, ↓reduceDIte]
    exact evalFlatGates_getD_lt x gs prev (by omega)

private theorem evalFlatGates_idx {n : ℕ} (x : BoolVec n) (gs : List FlatMonoGate)
    (prev : List Bool) {i : ℕ} (hi : i < gs.length) :
    (evalFlatGates x gs prev).getD (prev.length + i) false =
      flatGateEval x (evalFlatGates x (gs.take i) prev) gs[i] := by
  induction gs generalizing prev i with
  | nil => cases hi
  | cons g rest ih =>
    cases i with
    | zero =>
      simp only [evalFlatGates, List.foldl_cons, List.take_zero, List.foldl_nil, Nat.add_zero,
        List.getElem_cons_zero]
      have hi' : prev.length < (prev ++ [flatGateEval x prev g]).length := by simp
      rw [show (rest.foldl (fun vals g => vals ++ [flatGateEval x vals g])
          (prev ++ [flatGateEval x prev g])) =
          evalFlatGates x rest (prev ++ [flatGateEval x prev g]) from rfl]
      rw [evalFlatGates_getD_lt x rest _ hi', List.getD_eq_getElem?_getD,
        List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    | succ j =>
      simp only [List.length_cons] at hi
      have hlen : (prev ++ [flatGateEval x prev g]).length = prev.length + 1 := by simp
      have h1 := ih (prev ++ [flatGateEval x prev g]) (by omega : j < rest.length)
      rw [hlen] at h1
      simpa only [evalFlatGates, List.foldl_cons, List.take_succ_cons, List.getElem_cons_succ,
        Nat.add_assoc, Nat.add_comm 1 j] using h1

private theorem evalFlatGates_batch_eq {n : ℕ} (x : BoolVec n) (added : List FlatMonoGate)
    (prev : List Bool) (hlocal : ∀ g ∈ added, ∀ u ∈ g.inputs, u < n + prev.length)
    {j : ℕ} (hj : j < added.length) :
    (evalFlatGates x added prev).getD (prev.length + j) false =
      flatGateEval x prev added[j] := by
  rw [evalFlatGates_idx x added prev hj]
  have hmem := List.getElem_mem hj
  have hin : ∀ u ∈ added[j].inputs, u < n + prev.length := hlocal _ hmem
  cases hAnd : added[j].isAnd
  · simp only [flatGateEval, hAnd, Bool.false_eq_true, ↓reduceIte]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor <;> rintro ⟨u, hu, hvu⟩ <;> refine ⟨u, hu, ?_⟩
    · rwa [flatWireVal_append_eq x (added.take j) prev (hin u hu)] at hvu
    · rwa [flatWireVal_append_eq x (added.take j) prev (hin u hu)]
  · simp only [flatGateEval, hAnd, ↓reduceIte]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    constructor <;> intro h u hu
    · exact (flatWireVal_append_eq x (added.take j) prev (hin u hu)) ▸ h u hu
    · exact (flatWireVal_append_eq x (added.take j) prev (hin u hu)).symm ▸ h u hu

private theorem flatDepthsFrom_length (n : ℕ) (gs : List FlatMonoGate) (prev : List ℕ) :
    (flatDepthsFrom n gs prev).length = prev.length + gs.length := by
  unfold flatDepthsFrom
  induction gs generalizing prev with
  | nil => simp
  | cons g rest ih =>
    simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
    omega

private theorem flatDepthsFrom_getD_lt (n : ℕ) (gs : List FlatMonoGate) (prev : List ℕ)
    {i : ℕ} (hi : i < prev.length) :
    (flatDepthsFrom n gs prev).getD i 0 = prev.getD i 0 := by
  unfold flatDepthsFrom
  induction gs generalizing prev with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.foldl_cons]
    have hi' : i < (prev ++ [flatGateDepth n prev g]).length := by simp; omega
    rw [ih _ hi', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hi]

private theorem flatWireDepth_append_eq (n : ℕ) (gs : List FlatMonoGate) (prev : List ℕ)
    {w : ℕ} (hw : w < n + prev.length) :
    flatWireDepth n (flatDepthsFrom n gs prev) w = flatWireDepth n prev w := by
  by_cases hlt : w < n
  · simp [flatWireDepth, hlt]
  · simp only [flatWireDepth, hlt, ↓reduceIte]
    exact flatDepthsFrom_getD_lt n gs prev (by omega)

private theorem flatDepthsFrom_idx (n : ℕ) (gs : List FlatMonoGate) (prev : List ℕ)
    {i : ℕ} (hi : i < gs.length) :
    (flatDepthsFrom n gs prev).getD (prev.length + i) 0 =
      flatGateDepth n (flatDepthsFrom n (gs.take i) prev) gs[i] := by
  induction gs generalizing prev i with
  | nil => cases hi
  | cons g rest ih =>
    cases i with
    | zero =>
      simp only [flatDepthsFrom, List.foldl_cons, List.take_zero, List.foldl_nil, Nat.add_zero,
        List.getElem_cons_zero]
      have hi' : prev.length < (prev ++ [flatGateDepth n prev g]).length := by simp
      rw [show (rest.foldl (fun ds g => ds ++ [flatGateDepth n ds g])
          (prev ++ [flatGateDepth n prev g])) =
          flatDepthsFrom n rest (prev ++ [flatGateDepth n prev g]) from rfl]
      rw [flatDepthsFrom_getD_lt n rest _ hi', List.getD_eq_getElem?_getD,
        List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    | succ j =>
      simp only [List.length_cons] at hi
      have hlen : (prev ++ [flatGateDepth n prev g]).length = prev.length + 1 := by simp
      have h1 := ih (prev ++ [flatGateDepth n prev g]) (by omega : j < rest.length)
      rw [hlen] at h1
      simpa only [flatDepthsFrom, List.foldl_cons, List.take_succ_cons, List.getElem_cons_succ,
        Nat.add_assoc, Nat.add_comm 1 j] using h1

private theorem foldl_max_congr_mem {α : Type*} (l : List α) (f g : α → ℕ) (init : ℕ)
    (hfg : ∀ a ∈ l, f a = g a) :
    l.foldl (fun acc a => max acc (f a)) init = l.foldl (fun acc a => max acc (g a)) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldl_cons, hfg a List.mem_cons_self]
    exact ih _ (fun b hb => hfg b (List.mem_cons_of_mem a hb))

private theorem foldl_max_le_bound {α : Type*} (l : List α) (f : α → ℕ) (init bound : ℕ)
    (hinit : init ≤ bound) (hf : ∀ a ∈ l, f a ≤ bound) :
    l.foldl (fun acc a => max acc (f a)) init ≤ bound := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a rest ih =>
    simp only [List.foldl_cons]
    exact ih _ (max_le hinit (hf a List.mem_cons_self))
      (fun b hb => hf b (List.mem_cons_of_mem a hb))

private theorem flatDepthsFrom_batch_eq (n : ℕ) (added : List FlatMonoGate) (prev : List ℕ)
    (hlocal : ∀ g ∈ added, ∀ u ∈ g.inputs, u < n + prev.length)
    {j : ℕ} (hj : j < added.length) :
    (flatDepthsFrom n added prev).getD (prev.length + j) 0 =
      flatGateDepth n prev added[j] := by
  rw [flatDepthsFrom_idx n added prev hj]
  have hmem := List.getElem_mem hj
  dsimp only [flatGateDepth]
  congr 1
  exact foldl_max_congr_mem _ _ _ 0 fun u hu =>
    flatWireDepth_append_eq n (added.take j) prev (hlocal _ hmem u hu)

private theorem toFlat_spec :
    ∀ {n d : ℕ} {pol : Bool} {w : ℕ} (c : LayeredMonoChain n d pol w),
      let gs := (chainToFlat c).1
      let outMap := (chainToFlat c).2
      gs.length = c.gateCount ∧
      (∀ (i : ℕ) (hi : i < gs.length), ∀ u ∈ gs[i].inputs, u < n + i) ∧
      (∀ g ∈ gs, g.inputs.length ≤ max n c.gateCount) ∧
      (∀ j : Fin w, outMap j < n + gs.length) ∧
      (∀ (i : ℕ) (_hi : i < gs.length), (flatDepths n gs).getD i 0 ≤ d) ∧
      (∀ j : Fin w, flatWireDepth n (flatDepths n gs) (outMap j) ≤ d) ∧
      (∀ (x : BoolVec n) (j : Fin w),
        flatWireVal x (evalFlatGates x gs []) (outMap j) = c.eval x j)
  | _, 0, _, _, .base _ _ => by
    refine ⟨rfl, fun i hi => by simp [chainToFlat] at hi,
      fun g hg => by simp [chainToFlat] at hg, fun j => by simp [chainToFlat, j.isLt],
      fun i hi => by simp [chainToFlat] at hi, fun j => ?_, fun x j => ?_⟩
    · simp [chainToFlat, flatWireDepth, j.isLt]
    · simp [chainToFlat, flatWireVal, j.isLt, LayeredMonoChain.eval]
  | n, d_sub + 1, pol, _, .step (w := w_sub) sub layer => by
    obtain ⟨ih_len, ih_ac, ih_deg, ih_out, ih_dpts, ih_odep, ih_eval⟩ := toFlat_spec sub
    let gs_sub := (chainToFlat sub).1
    let map_sub := (chainToFlat sub).2
    let added : List FlatMonoGate := layer.map fun ins =>
      { isAnd := pol, inputs := (nodupKeep [] ins).map map_sub }
    let gs := gs_sub ++ added
    have hlen : gs.length = sub.gateCount + layer.length := by
      simp [gs, gs_sub, added, ih_len]
    have hloc : ∀ g ∈ added, ∀ u ∈ g.inputs, u < n + gs_sub.length := by
      intro g hg u hu
      simp only [added, List.mem_map] at hg
      rcases hg with ⟨ins, _, rfl⟩
      simp only [List.mem_map] at hu
      rcases hu with ⟨v, _, rfl⟩
      exact ih_out v
    have hw_sub_le : w_sub ≤ max n sub.gateCount := by
      match d_sub, sub with
      | 0, .base _ _ => exact le_max_left _ _
      | _ + 1, .step _ _ => exact (LayeredMonoChain.outWidth_le_gateCount _).trans (le_max_right _ _)
    change gs.length = sub.gateCount + layer.length ∧
      (∀ (i : ℕ) (hi : i < gs.length), ∀ u ∈ gs[i].inputs, u < n + i) ∧
      (∀ g ∈ gs, g.inputs.length ≤ max n (sub.gateCount + layer.length)) ∧
      (∀ j : Fin layer.length, (n + gs_sub.length) + j.val < n + gs.length) ∧
      (∀ (i : ℕ) (hi : i < gs.length), (flatDepths n gs).getD i 0 ≤ d_sub + 1) ∧
      (∀ j : Fin layer.length,
        flatWireDepth n (flatDepths n gs) ((n + gs_sub.length) + j.val) ≤ d_sub + 1) ∧
      (∀ (x : BoolVec n) (j : Fin layer.length),
        flatWireVal x (evalFlatGates x gs []) ((n + gs_sub.length) + j.val) =
          (LayeredMonoChain.step sub layer).eval x j)
    refine ⟨hlen, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi u hu
      by_cases his : i < gs_sub.length
      · rw [List.getElem_append_left his] at hu
        exact ih_ac i his u hu
      · have hij : i - gs_sub.length < added.length := by
          simp only [gs, List.length_append] at hi; omega
        rw [List.getElem_append_right (Nat.le_of_not_lt his)] at hu
        exact (hloc _ (List.getElem_mem hij) u hu).trans_le (by omega)
    · intro g hg
      have hsub_le : max n sub.gateCount ≤ max n (sub.gateCount + layer.length) :=
        max_le_max_left n (Nat.le_add_right _ _)
      rcases List.mem_append.mp hg with hg_sub | hg_add
      · exact (ih_deg g hg_sub).trans hsub_le
      · simp only [added, List.mem_map] at hg_add
        rcases hg_add with ⟨ins, _, rfl⟩
        simp only [List.length_map]
        exact (nodupKeep_length_le ins).trans (hw_sub_le.trans hsub_le)
    · intro j
      simp only [gs, added, List.length_append, List.length_map]
      have hj : j.val < layer.length := j.isLt
      omega
    · intro i hi
      have hds_app : flatDepths n gs = flatDepthsFrom n added (flatDepths n gs_sub) := by
        dsimp only [flatDepths, gs, flatDepthsFrom]
        exact List.foldl_append
      have hds_sub_len : (flatDepths n gs_sub).length = gs_sub.length := by
        dsimp only [flatDepths]; rw [flatDepthsFrom_length, List.length_nil, Nat.zero_add]
      rw [hds_app]
      by_cases his : i < gs_sub.length
      · rw [flatDepthsFrom_getD_lt n added _ (hds_sub_len.symm ▸ his)]
        exact (ih_dpts i his).trans (Nat.le_succ _)
      · have hj : i - gs_sub.length < added.length := by
          simp only [gs, List.length_append] at hi; omega
        have hi_eq : (flatDepths n gs_sub).length + (i - gs_sub.length) = i := by
          rw [hds_sub_len]; omega
        rw [← hi_eq, flatDepthsFrom_batch_eq n added (flatDepths n gs_sub)
          (hds_sub_len.symm ▸ hloc) hj]
        dsimp only [flatGateDepth]
        refine (Nat.add_le_add_left (foldl_max_le_bound _ _ 0 d_sub (Nat.zero_le _) fun u hu => ?_)
          1).trans_eq (Nat.add_comm 1 d_sub)
        have hmem := List.getElem_mem hj
        simp only [added, List.mem_map] at hmem
        rcases hmem with ⟨ins, _, heq_g⟩
        rw [← heq_g] at hu
        simp only [List.mem_map] at hu
        rcases hu with ⟨v, _, rfl⟩
        exact ih_odep v
    · intro j
      have hj : j.val < added.length := by simp [added]
      have hge : ¬ (n + gs_sub.length + j.val) < n := by omega
      simp only [flatWireDepth, hge, ↓reduceIte,
        show n + gs_sub.length + j.val - n = gs_sub.length + j.val by omega]
      have hds_app : flatDepths n gs = flatDepthsFrom n added (flatDepths n gs_sub) := by
        dsimp only [flatDepths, gs, flatDepthsFrom]; exact List.foldl_append
      have hds_sub_len : (flatDepths n gs_sub).length = gs_sub.length := by
        dsimp only [flatDepths]; rw [flatDepthsFrom_length, List.length_nil, Nat.zero_add]
      rw [hds_app, ← hds_sub_len, flatDepthsFrom_batch_eq n added (flatDepths n gs_sub)
          (hds_sub_len.symm ▸ hloc) hj]
      dsimp only [flatGateDepth]
      refine (Nat.add_le_add_left (foldl_max_le_bound _ _ 0 d_sub (Nat.zero_le _) fun u hu => ?_)
        1).trans_eq (Nat.add_comm 1 d_sub)
      simp only [added, List.getElem_map, List.mem_map] at hu
      rcases hu with ⟨v, _, rfl⟩
      exact ih_odep v
    · intro x j
      have hj : j.val < added.length := by simp [added]
      have hge : ¬ (n + gs_sub.length + j.val) < n := by omega
      simp only [flatWireVal, hge, ↓reduceDIte,
        show n + gs_sub.length + j.val - n = gs_sub.length + j.val by omega]
      have hev_app : evalFlatGates x gs [] = evalFlatGates x added (evalFlatGates x gs_sub []) := by
        dsimp only [evalFlatGates, gs]; exact List.foldl_append
      have hev_sub_len' : (evalFlatGates x gs_sub []).length = gs_sub.length := by
        rw [evalFlatGates_length, List.length_nil, Nat.zero_add]
      rw [hev_app, ← hev_sub_len', evalFlatGates_batch_eq x added (evalFlatGates x gs_sub [])
          (hev_sub_len'.symm ▸ hloc) hj]
      dsimp only [flatGateEval, added]
      rw [List.getElem_map,
        show (sub.step layer).eval x j =
          evalMonoGateList pol (sub.eval x) (layer[j.val]) from rfl,
        ← evalMonoGateList_nodupKeep pol (sub.eval x) (layer[j.val])]
      cases pol
      · simp only [Bool.false_eq_true, ↓reduceIte, evalMonoGateList, List.any_map, Function.comp_def]
        congr 1; funext v; exact ih_eval x v
      · simp only [↓reduceIte, evalMonoGateList, List.all_map, Function.comp_def]
        congr 1; funext v; exact ih_eval x v

/-- Truncate a `List ℕ` into `List (Fin m)` retaining elements `< m`. -/
private def capFins (m : ℕ) (xs : List ℕ) : List (Fin m) :=
  xs.filterMap fun u => if h : u < m then some ⟨u, h⟩ else none

private theorem capFins_any {m : ℕ} (xs : List ℕ) (f : Fin m → Bool)
    (hxs : ∀ u ∈ xs, u < m) :
    (capFins m xs).any f = xs.any (fun u => if h : u < m then f ⟨u, h⟩ else false) := by
  induction xs with
  | nil => rfl
  | cons u rest ih =>
    have hu := hxs u List.mem_cons_self
    simp only [capFins, List.filterMap_cons, hu, ↓reduceDIte, List.any_cons]
    congr 1
    exact ih (fun v hv => hxs v (List.mem_cons_of_mem u hv))

private theorem capFins_all {m : ℕ} (xs : List ℕ) (f : Fin m → Bool)
    (hxs : ∀ u ∈ xs, u < m) :
    (capFins m xs).all f = xs.all (fun u => if h : u < m then f ⟨u, h⟩ else true) := by
  induction xs with
  | nil => rfl
  | cons u rest ih =>
    have hu := hxs u List.mem_cons_self
    simp only [capFins, List.filterMap_cons, hu, ↓reduceDIte, List.all_cons]
    congr 1
    exact ih (fun v hv => hxs v (List.mem_cons_of_mem u hv))

private theorem capFins_foldl {m : ℕ} (xs : List ℕ) (f : Fin m → ℕ) (g : ℕ → ℕ)
    (hxs : ∀ u ∈ xs, u < m) (hfg : ∀ (u : ℕ) (hu : u < m), f ⟨u, hu⟩ = g u) (init : ℕ) :
    (capFins m xs).foldl (fun acc u => max acc (f u)) init =
      xs.foldl (fun acc u => max acc (g u)) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons u rest ih =>
    have hu := hxs u List.mem_cons_self
    simp only [capFins, List.filterMap_cons, hu, ↓reduceDIte, List.foldl_cons, hfg u hu]
    exact ih (fun v hv => hxs v (List.mem_cons_of_mem u hv)) (max init (g u))

/-- Compile `C : LayeredMono n d topIsAnd` to an exact-gate-count, exact-depth-bounded
`RS17MonotoneApproxMajCircuitCore.MonoAC0Circuit n`. -/
def layeredMonoToMonoAC0 {n d : ℕ} {topIsAnd : Bool} (C : LayeredMono n d topIsAnd) :
    PNP.RS17MonotoneApproxMajCircuitCore.MonoAC0Circuit n :=
  let res := chainToFlat C.chain
  { numGates := res.1.length
    gates := fun i =>
      let g := res.1[i.val]
      let ins := capFins (n + i.val) g.inputs
      if g.isAnd then .bigAnd ins else .bigOr ins
    output := ⟨res.2 C.outWire, (toFlat_spec C.chain).2.2.2.1 C.outWire⟩ }

/-- Specification of `layeredMonoToMonoAC0`: preserves gate count (`numGates = C.gateCount`),
satisfies `depth ≤ d`, preserves evaluation on all inputs, and compiles cleanly via
`MonoAC0Circuit.toAC0Circuit_spec` to a pure `mod3`-free `AC0ParityLowerBound.AC0Circuit`. -/
theorem layeredMonoToMonoAC0_spec {n d : ℕ} {topIsAnd : Bool}
    (C : LayeredMono n d topIsAnd) :
    (layeredMonoToMonoAC0 C).numGates = C.gateCount ∧
    (layeredMonoToMonoAC0 C).depth ≤ d ∧
    (∀ x : BoolVec n, (layeredMonoToMonoAC0 C).eval x = C.eval x) ∧
    ((layeredMonoToMonoAC0 C).toAC0Circuit.WellFormed ∧
      PNP.AC0DepthHierarchyHRST17Atlas.isPureAC0 (layeredMonoToMonoAC0 C).toAC0Circuit ∧
      (layeredMonoToMonoAC0 C).toAC0Circuit.varCount = n ∧
      (layeredMonoToMonoAC0 C).toAC0Circuit.gates.length = n + C.gateCount ∧
      (layeredMonoToMonoAC0 C).toAC0Circuit.depth ≤ d ∧
      ∀ x : BoolVec n,
        (layeredMonoToMonoAC0 C).toAC0Circuit.eval
          (PNP.AC0DepthHierarchyHRST17Atlas.wordOfFun x) = C.eval x) := by
  obtain ⟨hlen, hac, _, _, hdpts, _, heval⟩ := toFlat_spec C.chain
  let gs := (chainToFlat C.chain).1
  let mc := layeredMonoToMonoAC0 C
  have hwire : ∀ (x : BoolVec n) (m : ℕ) (w : Fin (n + mc.numGates)), w.val = m →
      mc.evalWire x w = flatWireVal x (evalFlatGates x gs []) w.val ∧
      mc.wireDepth w = flatWireDepth n (flatDepths n gs) w.val := by
    intro x m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro w hwm
      subst hwm
      by_cases hlt : w.val < n
      · refine ⟨?_, ?_⟩
        · unfold PNP.RS17MonotoneApproxMajCircuitCore.MonoAC0Circuit.evalWire
            PNP.RS17MonotoneApproxMajCircuitCore.evalMonoWire
          simp [hlt, flatWireVal]
        · unfold PNP.RS17MonotoneApproxMajCircuitCore.MonoAC0Circuit.wireDepth
            PNP.RS17MonotoneApproxMajCircuitCore.monoWireDepth
          simp [hlt, flatWireDepth]
      · have hi_lt : w.val - n < gs.length := by
          have hw := w.isLt
          dsimp only [mc, layeredMonoToMonoAC0, gs, LayeredMono.gateCount] at hw ⊢
          omega
        have hi_lt' : w.val - n < mc.numGates := hi_lt
        let g := gs[w.val - n]
        have hin : ∀ u ∈ g.inputs, u < n + (w.val - n) := hac (w.val - n) hi_lt
        have hev_len : (evalFlatGates x (gs.take (w.val - n)) []).length = w.val - n := by
          rw [evalFlatGates_length, List.length_nil, Nat.zero_add,
            List.length_take_of_le (le_of_lt hi_lt)]
        have hdp_len : (flatDepthsFrom n (gs.take (w.val - n)) []).length = w.val - n := by
          rw [flatDepthsFrom_length, List.length_nil, Nat.zero_add,
            List.length_take_of_le (le_of_lt hi_lt)]
        have hdrop : evalFlatGates x gs [] =
            evalFlatGates x (gs.drop (w.val - n)) (evalFlatGates x (gs.take (w.val - n)) []) := by
          unfold evalFlatGates; rw [← List.foldl_append, List.take_append_drop]
        have hdrop_dp : flatDepths n gs =
            flatDepthsFrom n (gs.drop (w.val - n))
              (flatDepthsFrom n (gs.take (w.val - n)) []) := by
          unfold flatDepths flatDepthsFrom; rw [← List.foldl_append, List.take_append_drop]
        constructor
        · unfold PNP.RS17MonotoneApproxMajCircuitCore.MonoAC0Circuit.evalWire
            PNP.RS17MonotoneApproxMajCircuitCore.evalMonoWire
          simp only [hlt, ↓reduceDIte]
          have hg_def : mc.gates ⟨w.val - n, hi_lt'⟩ =
              if g.isAnd then .bigAnd (capFins (n + (w.val - n)) g.inputs)
              else .bigOr (capFins (n + (w.val - n)) g.inputs) := rfl
          rw [hg_def]
          have hval_idx : flatWireVal x (evalFlatGates x gs []) w.val =
              flatGateEval x (evalFlatGates x (gs.take (w.val - n)) []) g := by
            simp only [flatWireVal, hlt, ↓reduceDIte]
            have hi1 := evalFlatGates_idx x gs [] hi_lt
            simp only [List.length_nil, Nat.zero_add] at hi1
            exact hi1
          rw [hval_idx]
          cases hAnd : g.isAnd
          · simp only [Bool.false_eq_true, ↓reduceIte, flatGateEval, hAnd]
            rw [capFins_any _ _ hin]
            apply Bool.eq_iff_iff.mpr
            simp only [List.any_eq_true]
            constructor <;> rintro ⟨u, hu, hvu⟩ <;> refine ⟨u, hu, ?_⟩
            · have hult : u < n + (w.val - n) := hin u hu
              simp only [hult, ↓reduceDIte] at hvu
              have ih1 := (ih u (by omega) ⟨u, by omega⟩ rfl).1
              change PNP.RS17MonotoneApproxMajCircuitCore.evalMonoWire n mc.numGates mc.gates
                x ⟨u, by omega⟩ = _ at ih1
              rw [ih1, hdrop, flatWireVal_append_eq x _ _ (by rw [hev_len]; exact hult)] at hvu
              exact hvu
            · have hult : u < n + (w.val - n) := hin u hu
              simp only [hult, ↓reduceDIte]
              have ih1 := (ih u (by omega) ⟨u, by omega⟩ rfl).1
              change PNP.RS17MonotoneApproxMajCircuitCore.evalMonoWire n mc.numGates mc.gates
                x ⟨u, by omega⟩ = _ at ih1
              rw [ih1, hdrop, flatWireVal_append_eq x _ _ (by rw [hev_len]; exact hult)]
              exact hvu
          · simp only [↓reduceIte, flatGateEval, hAnd]
            rw [capFins_all _ _ hin]
            apply Bool.eq_iff_iff.mpr
            simp only [List.all_eq_true]
            constructor <;> intro h u hu
            · have hult : u < n + (w.val - n) := hin u hu
              have h1 := h u hu
              simp only [hult, ↓reduceDIte] at h1
              have ih1 := (ih u (by omega) ⟨u, by omega⟩ rfl).1
              change PNP.RS17MonotoneApproxMajCircuitCore.evalMonoWire n mc.numGates mc.gates
                x ⟨u, by omega⟩ = _ at ih1
              rwa [ih1, hdrop, flatWireVal_append_eq x _ _ (by rw [hev_len]; exact hult)] at h1
            · have hult : u < n + (w.val - n) := hin u hu
              simp only [hult, ↓reduceDIte]
              have ih1 := (ih u (by omega) ⟨u, by omega⟩ rfl).1
              change PNP.RS17MonotoneApproxMajCircuitCore.evalMonoWire n mc.numGates mc.gates
                x ⟨u, by omega⟩ = _ at ih1
              rw [ih1, hdrop, flatWireVal_append_eq x _ _ (by rw [hev_len]; exact hult)]
              exact h u hu
        · unfold PNP.RS17MonotoneApproxMajCircuitCore.MonoAC0Circuit.wireDepth
            PNP.RS17MonotoneApproxMajCircuitCore.monoWireDepth
          simp only [hlt, ↓reduceDIte]
          have hg_def : mc.gates ⟨w.val - n, hi_lt'⟩ =
              if g.isAnd then .bigAnd (capFins (n + (w.val - n)) g.inputs)
              else .bigOr (capFins (n + (w.val - n)) g.inputs) := rfl
          rw [hg_def]
          have hdp_idx : flatWireDepth n (flatDepths n gs) w.val =
              flatGateDepth n (flatDepthsFrom n (gs.take (w.val - n)) []) g := by
            simp only [flatWireDepth, hlt, ↓reduceIte, flatDepths]
            have hi2 := flatDepthsFrom_idx n gs [] hi_lt
            simp only [List.length_nil, Nat.zero_add] at hi2
            exact hi2
          rw [hdp_idx]
          have hchild : ∀ (u : ℕ) (hu : u < n + (w.val - n)),
              PNP.RS17MonotoneApproxMajCircuitCore.monoWireDepth n mc.numGates mc.gates
                ⟨u, by omega⟩ =
              flatWireDepth n (flatDepthsFrom n (gs.take (w.val - n)) []) u := by
            intro u hu
            have ih2 := (ih u (by omega) ⟨u, by omega⟩ rfl).2
            change PNP.RS17MonotoneApproxMajCircuitCore.monoWireDepth n mc.numGates mc.gates
              ⟨u, by omega⟩ = _ at ih2
            rw [ih2, hdrop_dp, flatWireDepth_append_eq n _ _ (by rw [hdp_len]; exact hu)]
          cases hAnd : g.isAnd
          · simp only [Bool.false_eq_true, ↓reduceIte, flatGateDepth]
            congr 1
            exact capFins_foldl g.inputs _ _ hin hchild 0
          · simp only [↓reduceIte, flatGateDepth]
            congr 1
            exact capFins_foldl g.inputs _ _ hin hchild 0
  have hnum : mc.numGates = C.gateCount := hlen
  have hdep : mc.depth ≤ d := by
    unfold PNP.RS17MonotoneApproxMajCircuitCore.MonoAC0Circuit.depth
    refine Finset.sup_le fun w _ => ?_
    rw [(hwire (fun _ => false) w.val w rfl).2]
    by_cases hlt : w.val < n
    · simp [flatWireDepth, hlt]
    · simp only [flatWireDepth, hlt, ↓reduceIte]
      have hw : w.val - n < gs.length := by
        have hw0 := w.isLt
        dsimp only [mc, layeredMonoToMonoAC0, gs] at hw0 ⊢
        omega
      exact hdpts (w.val - n) hw
  have hev : ∀ x : BoolVec n, mc.eval x = C.eval x := by
    intro x
    change mc.evalWire x mc.output = C.eval x
    rw [(hwire x mc.output.val mc.output rfl).1]
    exact heval x C.outWire
  obtain ⟨hwf, hpure, hvc, hgl, hdepeq, hspec⟩ := mc.toAC0Circuit_spec
  refine ⟨hnum, hdep, hev, hwf, hpure, hvc, hnum ▸ hgl, hdepeq ▸ hdep, fun x => ?_⟩
  rw [hspec x, hev x]

/-- Translate a flat wire index `w` (`w < n` input or `n ≤ w` gate) into `ABO84.WireRef n`. -/
def flatWireToABO84 (n w : ℕ) : PNP.ABO84ProbAC0CircuitCore.WireRef n :=
  if h : w < n then .input ⟨w, h⟩ true else .gate (w - n) true

/-- Translate a `FlatMonoGate` into `ABO84.AC0Gate n`. -/
def flatGateToABO84 (n : ℕ) (g : FlatMonoGate) : PNP.ABO84ProbAC0CircuitCore.AC0Gate n :=
  let ins := g.inputs.map (flatWireToABO84 n)
  if g.isAnd then .andGate ins else .orGate ins

/-- Compile `C : LayeredMono n d topIsAnd` to `ABO84ProbAC0CircuitCore.AC0Circ n`. -/
def layeredMonoToABO84 {n d : ℕ} {topIsAnd : Bool} (C : LayeredMono n d topIsAnd) :
    PNP.ABO84ProbAC0CircuitCore.AC0Circ n :=
  let res := chainToFlat C.chain
  { gates := res.1.map (flatGateToABO84 n)
    output := flatWireToABO84 n (res.2 C.outWire) }

/-- Specification of `layeredMonoToABO84`: `WellFormed`, `size = C.gateCount`, `depth ≤ d`,
and identical evaluation on every `x : BoolVec n`. -/
theorem layeredMonoToABO84_spec {n d : ℕ} {topIsAnd : Bool}
    (C : LayeredMono n d topIsAnd) :
    (layeredMonoToABO84 C).WellFormed ∧
    (layeredMonoToABO84 C).size = C.gateCount ∧
    (layeredMonoToABO84 C).depth ≤ d ∧
    ∀ x : BoolVec n, (layeredMonoToABO84 C).eval x = C.eval x := by
  obtain ⟨hlen, hac, _, hout, hdpts, _, heval⟩ := toFlat_spec C.chain
  let gs := (chainToFlat C.chain).1
  let map := (chainToFlat C.chain).2
  have hw_ev : ∀ (x : BoolVec n) (prev : List Bool) (w : ℕ),
      (flatWireToABO84 n w).eval x prev = flatWireVal x prev w := by
    intro x prev w
    by_cases h : w < n <;> simp [flatWireToABO84, flatWireVal, h,
      PNP.ABO84ProbAC0CircuitCore.WireRef.eval]
  have hw_dp : ∀ (ds : List ℕ) (w : ℕ),
      (flatWireToABO84 n w).depthOf ds = flatWireDepth n ds w := by
    intro ds w
    by_cases h : w < n <;> simp [flatWireToABO84, flatWireDepth, h,
      PNP.ABO84ProbAC0CircuitCore.WireRef.depthOf]
  have hev_gs : ∀ (x : BoolVec n) (gs' : List FlatMonoGate) (prev : List Bool),
      PNP.ABO84ProbAC0CircuitCore.evalGates x (gs'.map (flatGateToABO84 n)) prev =
        evalFlatGates x gs' prev := by
    intro x gs' prev
    unfold PNP.ABO84ProbAC0CircuitCore.evalGates evalFlatGates
    induction gs' generalizing prev with
    | nil => rfl
    | cons g rest ih =>
      simp only [List.map_cons, List.foldl_cons]
      have hg : (flatGateToABO84 n g).eval x prev = flatGateEval x prev g := by
        cases hAnd : g.isAnd
        · simp [flatGateToABO84, flatGateEval, hAnd, PNP.ABO84ProbAC0CircuitCore.AC0Gate.eval,
            List.any_map, Function.comp_def, hw_ev]
        · simp [flatGateToABO84, flatGateEval, hAnd, PNP.ABO84ProbAC0CircuitCore.AC0Gate.eval,
            List.all_map, Function.comp_def, hw_ev]
      rw [hg, ih]
  have hdp_gs : ∀ (gs' : List FlatMonoGate) (prev : List ℕ),
      PNP.ABO84ProbAC0CircuitCore.gateDepthsFrom (gs'.map (flatGateToABO84 n)) prev =
        flatDepthsFrom n gs' prev := by
    intro gs' prev
    unfold PNP.ABO84ProbAC0CircuitCore.gateDepthsFrom flatDepthsFrom
    induction gs' generalizing prev with
    | nil => rfl
    | cons g rest ih =>
      simp only [List.map_cons, List.foldl_cons]
      have hg : (flatGateToABO84 n g).depthOf prev = flatGateDepth n prev g := by
        have hfold : (g.inputs.map (flatWireToABO84 n)).foldl
            (fun acc r => max acc (r.depthOf prev)) 0 =
            g.inputs.foldl (fun acc w => max acc (flatWireDepth n prev w)) 0 := by
          rw [List.foldl_map]; exact foldl_max_congr_mem _ _ _ 0 fun w _ => hw_dp prev w
        cases hAnd : g.isAnd <;> simp [flatGateToABO84, flatGateDepth, hAnd,
          PNP.ABO84ProbAC0CircuitCore.AC0Gate.depthOf, hfold]
      rw [hg, ih]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · simp only [layeredMonoToABO84, List.length_map]
    by_cases hlt : map C.outWire < n
    · dsimp only [map] at hlt
      simp [flatWireToABO84, hlt, PNP.ABO84ProbAC0CircuitCore.WireRef.valid]
    · have ho := hout C.outWire
      dsimp only [map, gs] at hlt ho ⊢
      simp [flatWireToABO84, hlt, PNP.ABO84ProbAC0CircuitCore.WireRef.valid]; omega
  · intro i
    simp only [layeredMonoToABO84, List.getElem_map]
    have hi_lt : i.val < gs.length := by simpa [layeredMonoToABO84] using i.isLt
    have hgate : ∀ u ∈ (gs[i.val]).inputs,
        (flatWireToABO84 n u).valid i.val = true := by
      intro u hu
      have hu_lt := hac i.val hi_lt u hu
      by_cases hult : u < n
      · simp [flatWireToABO84, hult, PNP.ABO84ProbAC0CircuitCore.WireRef.valid]
      · simp [flatWireToABO84, hult, PNP.ABO84ProbAC0CircuitCore.WireRef.valid]; omega
    cases hAnd : (gs[i.val]).isAnd
    · dsimp only [gs] at hAnd hgate
      simp only [flatGateToABO84, hAnd, Bool.false_eq_true, ↓reduceIte,
        PNP.ABO84ProbAC0CircuitCore.AC0Gate.valid, List.all_map, List.all_eq_true,
        Function.comp_def]
      exact hgate
    · dsimp only [gs] at hAnd hgate
      simp only [flatGateToABO84, hAnd, ↓reduceIte,
        PNP.ABO84ProbAC0CircuitCore.AC0Gate.valid, List.all_map, List.all_eq_true,
        Function.comp_def]
      exact hgate
  · simp only [layeredMonoToABO84, PNP.ABO84ProbAC0CircuitCore.AC0Circ.size, List.length_map]
    exact hlen
  · unfold PNP.ABO84ProbAC0CircuitCore.AC0Circ.depth PNP.ABO84ProbAC0CircuitCore.gateDepths
    dsimp only [layeredMonoToABO84]
    change ((PNP.ABO84ProbAC0CircuitCore.gateDepthsFrom (gs.map (flatGateToABO84 n)) []).foldl
      max 0 ≤ d)
    rw [hdp_gs gs []]
    refine PNP.ABO84ProbAC0CircuitCore.foldl_max_le_of_forall (Nat.zero_le _) fun x hx => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hlen_ds : (flatDepthsFrom n gs []).length = gs.length := by
      rw [flatDepthsFrom_length, List.length_nil, Nat.zero_add]
    have hid := hdpts i (hlen_ds ▸ hi)
    rwa [flatDepths, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      at hid
  · intro x
    unfold PNP.ABO84ProbAC0CircuitCore.AC0Circ.eval
    dsimp only [layeredMonoToABO84]
    change (flatWireToABO84 n (map C.outWire)).eval x
      (PNP.ABO84ProbAC0CircuitCore.evalGates x (gs.map (flatGateToABO84 n)) []) = C.eval x
    rw [hev_gs x gs [], hw_ev]
    exact heval x C.outWire

/-- Combine two binary wire/constant references in `U_2` (`AND` if `isAnd`, `OR` otherwise). -/
def b2CombineStep (isAnd : Bool) (n : ℕ) (acc : List PNP.NearMaxCircuitAndLinearBounds.B2Gate)
    (a b : Bool ⊕ ℕ) : List PNP.NearMaxCircuitAndLinearBounds.B2Gate × (Bool ⊕ ℕ) :=
  match a, b with
  | .inl c, y => if isAnd = c then (acc, y) else (acc, .inl c)
  | x, .inl c => if isAnd = c then (acc, x) else (acc, .inl c)
  | .inr i, .inr j =>
      (acc ++ [{ op := if isAnd then .andOp else .orOp, lhs := i, rhs := j }],
        .inr (n + acc.length))

/-- Fold a list of flat wire indices `us` into binary `U_2` gates over `wmap`. -/
def b2FoldInputs (isAnd : Bool) (n : ℕ) (wmap : List (Bool ⊕ ℕ))
    (acc : List PNP.NearMaxCircuitAndLinearBounds.B2Gate) (cur : Bool ⊕ ℕ) :
    List ℕ → List PNP.NearMaxCircuitAndLinearBounds.B2Gate × (Bool ⊕ ℕ)
  | [] => (acc, cur)
  | u :: us =>
      let res := b2CombineStep isAnd n acc cur (wmap.getD u (.inl false))
      b2FoldInputs isAnd n wmap res.1 res.2 us

/-- Fold a flat monotone gate list `gs` into `U_2` `B2Gate`s and wire-reference table `wmap`. -/
def b2CompileGates (n : ℕ) (gs : List FlatMonoGate)
    (acc : List PNP.NearMaxCircuitAndLinearBounds.B2Gate) (wmap : List (Bool ⊕ ℕ)) :
    List PNP.NearMaxCircuitAndLinearBounds.B2Gate × List (Bool ⊕ ℕ) :=
  match gs with
  | [] => (acc, wmap)
  | g :: rest =>
      let res := b2FoldInputs g.isAnd n wmap acc (.inl g.isAnd) g.inputs
      b2CompileGates n rest res.1 (wmap ++ [res.2])

/-- Convert a `Bool ⊕ ℕ` wire reference into `NearMaxCircuitAndLinearBounds.B2Out`. -/
def sumRefToB2Out : Bool ⊕ ℕ → PNP.NearMaxCircuitAndLinearBounds.B2Out
  | .inl b => .const b
  | .inr k => .wire k false

/-- Evaluate a `Bool ⊕ ℕ` wire reference over wire values `vals`. -/
def evalSumRef (vals : PNP.OracleCircuit.Word) : Bool ⊕ ℕ → Bool
  | .inl b => b
  | .inr k => PNP.OracleCircuit.lookup vals k

private theorem b2Op_and_or_isU2 (isAnd : Bool) :
    (if isAnd then PNP.NearMaxCircuitAndLinearBounds.B2Op.andOp
      else PNP.NearMaxCircuitAndLinearBounds.B2Op.orOp).isU2 = true := by
  cases isAnd <;> decide

private theorem b2CombineStep_suf (isAnd : Bool) (n : ℕ)
    (acc : List PNP.NearMaxCircuitAndLinearBounds.B2Gate) (a b : Bool ⊕ ℕ) :
    ∃ s, (b2CombineStep isAnd n acc a b).1 = acc ++ s ∧ s.length ≤ 1 := by
  cases a with
  | inl c => by_cases h : isAnd = c <;> simp [b2CombineStep, h]
  | inr i =>
    cases b with
    | inl c => by_cases h : isAnd = c <;> simp [b2CombineStep, h]
    | inr j => exact ⟨[_], rfl, le_rfl⟩

private theorem b2CombineStep_wf (isAnd : Bool) (n : ℕ)
    (acc : List PNP.NearMaxCircuitAndLinearBounds.B2Gate) (a b : Bool ⊕ ℕ)
    (hwf : ∀ i (hi : i < acc.length), acc[i].lhs < n + i ∧ acc[i].rhs < n + i)
    (ha : ∀ k, a = .inr k → k < n + acc.length)
    (hb : ∀ k, b = .inr k → k < n + acc.length) :
    ∀ idx (hidx : idx < (b2CombineStep isAnd n acc a b).1.length),
      (b2CombineStep isAnd n acc a b).1[idx].lhs < n + idx ∧
      (b2CombineStep isAnd n acc a b).1[idx].rhs < n + idx := by
  cases a with
  | inl c => dsimp only [b2CombineStep]; split_ifs <;> exact hwf
  | inr i =>
    cases b with
    | inl c => dsimp only [b2CombineStep]; split_ifs <;> exact hwf
    | inr j =>
      intro idx hidx
      dsimp only [b2CombineStep] at hidx ⊢
      by_cases hlt : idx < acc.length
      · rw [List.getElem_append_left hlt]; exact hwf idx hlt
      · have hidx_eq : idx = acc.length := by
          simp only [List.length_append, List.length_singleton] at hidx; omega
        subst hidx_eq
        rw [List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        exact ⟨ha i rfl, hb j rfl⟩

private theorem b2CombineStep_u2 (isAnd : Bool) (n : ℕ)
    (acc : List PNP.NearMaxCircuitAndLinearBounds.B2Gate) (a b : Bool ⊕ ℕ)
    (hu2 : ∀ g ∈ acc, g.op.isU2 = true) :
    ∀ g ∈ (b2CombineStep isAnd n acc a b).1, g.op.isU2 = true := by
  cases a with
  | inl c => dsimp only [b2CombineStep]; split_ifs <;> exact hu2
  | inr i =>
    cases b with
    | inl c => dsimp only [b2CombineStep]; split_ifs <;> exact hu2
    | inr j =>
      intro g hg
      dsimp only [b2CombineStep] at hg
      simp only [List.mem_append, List.mem_singleton] at hg
      rcases hg with hg0 | rfl
      · exact hu2 g hg0
      · exact b2Op_and_or_isU2 isAnd

private theorem b2CombineStep_cur (isAnd : Bool) (n : ℕ)
    (acc : List PNP.NearMaxCircuitAndLinearBounds.B2Gate) (a b : Bool ⊕ ℕ)
    (ha : ∀ k, a = .inr k → k < n + acc.length)
    (hb : ∀ k, b = .inr k → k < n + acc.length) :
    ∀ k, (b2CombineStep isAnd n acc a b).2 = .inr k →
      k < n + (b2CombineStep isAnd n acc a b).1.length := by
  intro k hk
  cases a with
  | inl c =>
    dsimp only [b2CombineStep] at hk ⊢
    split_ifs at hk ⊢
    exact hb k hk
  | inr i =>
    cases b with
    | inl c =>
      dsimp only [b2CombineStep] at hk ⊢
      split_ifs at hk ⊢
      exact ha k hk
    | inr j =>
      dsimp only [b2CombineStep] at hk ⊢
      cases hk
      simp only [List.length_append, List.length_singleton]
      omega

private theorem b2CombineStep_eval (isAnd : Bool) (n : ℕ)
    (acc : List PNP.NearMaxCircuitAndLinearBounds.B2Gate) (a b : Bool ⊕ ℕ)
    (z : PNP.OracleCircuit.Word) :
    evalSumRef (PNP.NearMaxCircuitAndLinearBounds.evalB2Gates
        (b2CombineStep isAnd n acc a b).1 (PNP.NearMaxCircuitAndLinearBounds.padInput n z))
        (b2CombineStep isAnd n acc a b).2 =
      if isAnd then
        evalSumRef (PNP.NearMaxCircuitAndLinearBounds.evalB2Gates acc
          (PNP.NearMaxCircuitAndLinearBounds.padInput n z)) a &&
        evalSumRef (PNP.NearMaxCircuitAndLinearBounds.evalB2Gates acc
          (PNP.NearMaxCircuitAndLinearBounds.padInput n z)) b
      else
        evalSumRef (PNP.NearMaxCircuitAndLinearBounds.evalB2Gates acc
          (PNP.NearMaxCircuitAndLinearBounds.padInput n z)) a ||
        evalSumRef (PNP.NearMaxCircuitAndLinearBounds.evalB2Gates acc
          (PNP.NearMaxCircuitAndLinearBounds.padInput n z)) b := by
  have hlen_pad : (PNP.NearMaxCircuitAndLinearBounds.evalB2Gates acc
      (PNP.NearMaxCircuitAndLinearBounds.padInput n z)).length = n + acc.length := by
    rw [PNP.NearMaxCircuitAndLinearBounds.evalB2Gates_length,
      PNP.NearMaxCircuitAndLinearBounds.padInput_length]
  cases a with
  | inl c =>
    cases isAnd <;> cases c <;> simp [b2CombineStep, evalSumRef]
  | inr i =>
    cases b with
    | inl c =>
      cases isAnd <;> cases c <;> simp [b2CombineStep, evalSumRef]
    | inr j =>
      dsimp only [b2CombineStep, evalSumRef]
      rw [PNP.NearMaxCircuitAndLinearBounds.evalB2Gates_append]
      simp only [PNP.NearMaxCircuitAndLinearBounds.evalB2Gates]
      rw [PNP.NearMaxCircuitAndLinearBounds.lookup_append_singleton_eq hlen_pad]
      cases isAnd <;>
        cases PNP.OracleCircuit.lookup (PNP.NearMaxCircuitAndLinearBounds.evalB2Gates acc
          (PNP.NearMaxCircuitAndLinearBounds.padInput n z)) i <;>
        cases PNP.OracleCircuit.lookup (PNP.NearMaxCircuitAndLinearBounds.evalB2Gates acc
          (PNP.NearMaxCircuitAndLinearBounds.padInput n z)) j <;> rfl

private theorem b2FoldInputs_spec (isAnd : Bool) (n : ℕ) (wmap : List (Bool ⊕ ℕ))
    (acc : List PNP.NearMaxCircuitAndLinearBounds.B2Gate) (cur : Bool ⊕ ℕ) (us : List ℕ)
    (hwf : ∀ i (hi : i < acc.length), acc[i].lhs < n + i ∧ acc[i].rhs < n + i)
    (hu2 : ∀ g ∈ acc, g.op.isU2 = true)
    (hcur : ∀ k, cur = .inr k → k < n + acc.length)
    (hwmap : ∀ u ∈ us, ∀ k, wmap.getD u (.inl false) = .inr k → k < n + acc.length) :
    let res := b2FoldInputs isAnd n wmap acc cur us
    (∃ suf, res.1 = acc ++ suf ∧ suf.length ≤ us.length) ∧
    (∀ i (hi : i < res.1.length), res.1[i].lhs < n + i ∧ res.1[i].rhs < n + i) ∧
    (∀ g ∈ res.1, g.op.isU2 = true) ∧
    (∀ k, res.2 = .inr k → k < n + res.1.length) ∧
    (∀ z : PNP.OracleCircuit.Word,
      let vals0 := PNP.NearMaxCircuitAndLinearBounds.evalB2Gates acc
        (PNP.NearMaxCircuitAndLinearBounds.padInput n z)
      let vals1 := PNP.NearMaxCircuitAndLinearBounds.evalB2Gates res.1
        (PNP.NearMaxCircuitAndLinearBounds.padInput n z)
      evalSumRef vals1 res.2 =
        if isAnd then
          evalSumRef vals0 cur && us.all (fun u => evalSumRef vals0 (wmap.getD u (.inl false)))
        else
          evalSumRef vals0 cur || us.any (fun u => evalSumRef vals0 (wmap.getD u (.inl false)))) := by
  induction us generalizing acc cur with
  | nil =>
    refine ⟨⟨[], by simp [b2FoldInputs]⟩, hwf, hu2, hcur, fun z => ?_⟩
    cases isAnd <;> simp [b2FoldInputs]
  | cons u rest ih =>
    obtain ⟨s1, hs1_eq, hs1_len⟩ :=
      b2CombineStep_suf isAnd n acc cur (wmap.getD u (.inl false))
    have hstep_wf := b2CombineStep_wf isAnd n acc cur (wmap.getD u (.inl false))
      hwf hcur (hwmap u List.mem_cons_self)
    have hstep_u2 := b2CombineStep_u2 isAnd n acc cur (wmap.getD u (.inl false)) hu2
    have hstep_cur := b2CombineStep_cur isAnd n acc cur (wmap.getD u (.inl false))
      hcur (hwmap u List.mem_cons_self)
    have hstep_wmap : ∀ v ∈ rest, ∀ k, wmap.getD v (.inl false) = .inr k →
        k < n + (b2CombineStep isAnd n acc cur (wmap.getD u (.inl false))).1.length := by
      intro v hv k hk
      have hk0 := hwmap v (List.mem_cons_of_mem u hv) k hk
      rw [hs1_eq, List.length_append]; omega
    obtain ⟨⟨s2, hs2_eq, hs2_len⟩, ih_wf, ih_u2, ih_cur, ih_ev⟩ :=
      ih _ _ hstep_wf hstep_u2 hstep_cur hstep_wmap
    refine ⟨⟨s1 ++ s2, by rw [b2FoldInputs, hs2_eq, hs1_eq, List.append_assoc],
      by rw [List.length_append, List.length_cons]; omega⟩, ih_wf, ih_u2, ih_cur, fun z => ?_⟩
    dsimp only [b2FoldInputs]
    rw [ih_ev z]
    have hlen_pad : (PNP.NearMaxCircuitAndLinearBounds.evalB2Gates acc
        (PNP.NearMaxCircuitAndLinearBounds.padInput n z)).length = n + acc.length := by
      rw [PNP.NearMaxCircuitAndLinearBounds.evalB2Gates_length,
        PNP.NearMaxCircuitAndLinearBounds.padInput_length]
    have hstab : ∀ r : Bool ⊕ ℕ, (∀ k, r = .inr k → k < n + acc.length) →
        evalSumRef (PNP.NearMaxCircuitAndLinearBounds.evalB2Gates
            (b2CombineStep isAnd n acc cur (wmap.getD u (.inl false))).1
            (PNP.NearMaxCircuitAndLinearBounds.padInput n z)) r =
        evalSumRef (PNP.NearMaxCircuitAndLinearBounds.evalB2Gates acc
          (PNP.NearMaxCircuitAndLinearBounds.padInput n z)) r := by
      intro r hr
      cases r with
      | inl _ => rfl
      | inr k =>
        rw [hs1_eq, PNP.NearMaxCircuitAndLinearBounds.evalB2Gates_append]
        exact PNP.NearMaxCircuitAndLinearBounds.evalB2Gates_prefix s1 _
          (by rw [hlen_pad]; exact hr k rfl)
    have hrest_eq :
        rest.all (fun v => evalSumRef (PNP.NearMaxCircuitAndLinearBounds.evalB2Gates
          (b2CombineStep isAnd n acc cur (wmap.getD u (.inl false))).1
          (PNP.NearMaxCircuitAndLinearBounds.padInput n z)) (wmap.getD v (.inl false))) =
        rest.all (fun v => evalSumRef (PNP.NearMaxCircuitAndLinearBounds.evalB2Gates acc
          (PNP.NearMaxCircuitAndLinearBounds.padInput n z)) (wmap.getD v (.inl false))) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      constructor <;> intro h v hv
      · exact (hstab _ (hwmap v (List.mem_cons_of_mem u hv))) ▸ h v hv
      · exact (hstab _ (hwmap v (List.mem_cons_of_mem u hv))).symm ▸ h v hv
    have hrest_any_eq :
        rest.any (fun v => evalSumRef (PNP.NearMaxCircuitAndLinearBounds.evalB2Gates
          (b2CombineStep isAnd n acc cur (wmap.getD u (.inl false))).1
          (PNP.NearMaxCircuitAndLinearBounds.padInput n z)) (wmap.getD v (.inl false))) =
        rest.any (fun v => evalSumRef (PNP.NearMaxCircuitAndLinearBounds.evalB2Gates acc
          (PNP.NearMaxCircuitAndLinearBounds.padInput n z)) (wmap.getD v (.inl false))) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      constructor <;> rintro ⟨v, hv, hvv⟩ <;> refine ⟨v, hv, ?_⟩
      · exact (hstab _ (hwmap v (List.mem_cons_of_mem u hv))) ▸ hvv
      · exact (hstab _ (hwmap v (List.mem_cons_of_mem u hv))).symm ▸ hvv
    have hstep_ev := b2CombineStep_eval isAnd n acc cur (wmap.getD u (.inl false)) z
    cases isAnd
    · simp only [Bool.false_eq_true, ↓reduceIte, List.any_cons]
      rw [hstep_ev, hrest_any_eq]
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_assoc]
    · simp only [↓reduceIte, List.all_cons]
      rw [hstep_ev, hrest_eq]
      simp only [↓reduceIte, Bool.and_assoc]

private theorem b2CompileGates_spec (n M : ℕ) (gs : List FlatMonoGate)
    (acc : List PNP.NearMaxCircuitAndLinearBounds.B2Gate) (wmap : List (Bool ⊕ ℕ))
    (hwf : ∀ i (hi : i < acc.length), acc[i].lhs < n + i ∧ acc[i].rhs < n + i)
    (hu2 : ∀ g ∈ acc, g.op.isU2 = true)
    (hwmap : ∀ r ∈ wmap, ∀ k, r = .inr k → k < n + acc.length)
    (hac : ∀ (j : ℕ) (hj : j < gs.length), ∀ u ∈ gs[j].inputs, u < wmap.length + j)
    (hdeg : ∀ g ∈ gs, g.inputs.length ≤ M) :
    let res := b2CompileGates n gs acc wmap
    res.1.length ≤ acc.length + gs.length * M ∧
    (∃ suf, res.1 = acc ++ suf) ∧
    (∀ i (hi : i < res.1.length), res.1[i].lhs < n + i ∧ res.1[i].rhs < n + i) ∧
    (∀ g ∈ res.1, g.op.isU2 = true) ∧
    res.2.length = wmap.length + gs.length ∧
    (∀ r ∈ res.2, ∀ k, r = .inr k → k < n + res.1.length) ∧
    (∀ (x : BoolVec n) (z : PNP.OracleCircuit.Word) (prevVals : List Bool),
      (∀ i : Fin n, PNP.OracleCircuit.lookup z i.val = x i) →
      wmap.length = n + prevVals.length →
      (∀ (w : ℕ), w < wmap.length →
        evalSumRef (PNP.NearMaxCircuitAndLinearBounds.evalB2Gates acc
          (PNP.NearMaxCircuitAndLinearBounds.padInput n z)) (wmap.getD w (.inl false)) =
        flatWireVal x prevVals w) →
      ∀ (w : ℕ), w < res.2.length →
        evalSumRef (PNP.NearMaxCircuitAndLinearBounds.evalB2Gates res.1
          (PNP.NearMaxCircuitAndLinearBounds.padInput n z)) (res.2.getD w (.inl false)) =
        flatWireVal x (evalFlatGates x gs prevVals) w) := by
  induction gs generalizing acc wmap with
  | nil =>
    refine ⟨by simp [b2CompileGates], ⟨[], by simp [b2CompileGates]⟩, hwf, hu2,
      by simp [b2CompileGates], hwmap, fun x z prevVals _ _ hsem w hw => ?_⟩
    simpa [b2CompileGates, evalFlatGates] using hsem w hw
  | cons g rest ih =>
    have hg_ac : ∀ u ∈ g.inputs, u < wmap.length := fun u hu => by
      simpa using hac 0 (by simp) u hu
    have hwmap_g : ∀ u ∈ g.inputs, ∀ k, wmap.getD u (.inl false) = .inr k → k < n + acc.length := by
      intro u hu k hk
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hg_ac u hu), Option.getD_some] at hk
      exact hwmap _ (hk ▸ List.getElem_mem (hg_ac u hu)) k rfl
    obtain ⟨⟨s1, hs1_eq, hs1_len⟩, hwf1, hu2_1, hout1, hev1⟩ :=
      b2FoldInputs_spec g.isAnd n wmap acc (.inl g.isAnd) g.inputs hwf hu2
        (fun k hk => by cases hk) hwmap_g
    let step := b2FoldInputs g.isAnd n wmap acc (.inl g.isAnd) g.inputs
    have hs1_len_le : s1.length ≤ M := hs1_len.trans (hdeg g List.mem_cons_self)
    have hwmap1 : ∀ r ∈ wmap ++ [step.2], ∀ k, r = .inr k → k < n + step.1.length := by
      intro r hr k hk
      rcases List.mem_append.mp hr with hr0 | hr1
      · have := hwmap r hr0 k hk; rw [hs1_eq, List.length_append]; omega
      · simp only [List.mem_singleton] at hr1; subst hr1; exact hout1 k hk
    have hac1 : ∀ (j : ℕ) (hj : j < rest.length), ∀ u ∈ rest[j].inputs,
        u < (wmap ++ [step.2]).length + j := by
      intro j hj u hu
      have h1 := hac (j + 1) (by simpa using hj) u hu
      simp only [List.length_append, List.length_singleton]; omega
    obtain ⟨ilen, ⟨s2, hs2_eq⟩, iwf, iu2, iwlen, iwmap, isem⟩ :=
      ih step.1 (wmap ++ [step.2]) hwf1 hu2_1 hwmap1 hac1
        (fun g' hg' => hdeg g' (List.mem_cons_of_mem g hg'))
    refine ⟨?_, ⟨s1 ++ s2, by rw [b2CompileGates, hs2_eq, hs1_eq, List.append_assoc]⟩, iwf, iu2,
      by simp only [b2CompileGates, List.length_cons]; rw [iwlen, List.length_append,
        List.length_singleton]; omega, iwmap, fun x z prevVals hzx hlen_w hsem w hw => ?_⟩
    · simp only [b2CompileGates, List.length_cons, Nat.add_mul, Nat.one_mul]
      dsimp only [step] at ilen hs1_eq
      have hlen1 : (b2FoldInputs g.isAnd n wmap acc (.inl g.isAnd) g.inputs).1.length =
          acc.length + s1.length := by rw [hs1_eq, List.length_append]
      linarith only [ilen, hlen1, hs1_len_le]
    · refine isem x z (prevVals ++ [flatGateEval x prevVals g]) hzx
        (by simp [hlen_w, Nat.add_assoc]) (fun u hu => ?_) w hw
      have hu_lt : u < wmap.length + 1 := by simpa using hu
      let pad := PNP.NearMaxCircuitAndLinearBounds.padInput n z
      have hlen_pad : (PNP.NearMaxCircuitAndLinearBounds.evalB2Gates acc pad).length = n + acc.length := by
        rw [PNP.NearMaxCircuitAndLinearBounds.evalB2Gates_length,
          PNP.NearMaxCircuitAndLinearBounds.padInput_length]
      by_cases hprev : u < wmap.length
      · have hw_eq : (wmap ++ [step.2]).getD u (.inl false) = wmap.getD u (.inl false) := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hprev]
        rw [hw_eq]
        have hstab : evalSumRef (PNP.NearMaxCircuitAndLinearBounds.evalB2Gates step.1 pad)
            (wmap.getD u (.inl false)) =
            evalSumRef (PNP.NearMaxCircuitAndLinearBounds.evalB2Gates acc pad)
            (wmap.getD u (.inl false)) := by
          cases hr : wmap.getD u (.inl false) with
          | inl _ => rfl
          | inr k =>
            have hk_lt : k < n + acc.length := hwmap _ (by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hprev, Option.getD_some] at hr
              exact hr ▸ List.getElem_mem hprev) k rfl
            rw [hs1_eq, PNP.NearMaxCircuitAndLinearBounds.evalB2Gates_append]
            exact PNP.NearMaxCircuitAndLinearBounds.evalB2Gates_prefix s1 _ (by rw [hlen_pad]; exact hk_lt)
        rw [hstab, hsem u hprev]
        by_cases hu_n : u < n
        · simp [flatWireVal, hu_n]
        · have hup : u - n < prevVals.length := by omega
          simp only [flatWireVal, hu_n, ↓reduceDIte, List.getD_eq_getElem?_getD,
            List.getElem?_append_left hup]
      · have hu_eq : u = wmap.length := by omega
        subst hu_eq
        have hw_eq : (wmap ++ [step.2]).getD wmap.length (.inl false) = step.2 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
        have hev_g : evalSumRef (PNP.NearMaxCircuitAndLinearBounds.evalB2Gates step.1 pad) step.2 =
            flatGateEval x prevVals g := by
          rw [hev1 z]
          have hargs : ∀ a ∈ g.inputs,
              evalSumRef (PNP.NearMaxCircuitAndLinearBounds.evalB2Gates acc
                (PNP.NearMaxCircuitAndLinearBounds.padInput n z))
                (wmap.getD a (.inl false)) = flatWireVal x prevVals a :=
            fun a ha => hsem a (hg_ac a ha)
          cases hAnd : g.isAnd
          · simp only [Bool.false_eq_true, ↓reduceIte, evalSumRef, Bool.false_or, flatGateEval, hAnd]
            apply Bool.eq_iff_iff.mpr
            simp only [List.any_eq_true]
            constructor <;> rintro ⟨a, ha, haa⟩ <;> refine ⟨a, ha, ?_⟩
            · exact (hargs a ha).symm.trans haa
            · exact (hargs a ha).trans haa
          · simp only [↓reduceIte, evalSumRef, Bool.true_and, flatGateEval, hAnd]
            apply Bool.eq_iff_iff.mpr
            simp only [List.all_eq_true]
            constructor <;> intro h a ha
            · exact (hargs a ha).symm.trans (h a ha)
            · exact (hargs a ha).trans (h a ha)
        have hlen_un : ¬ n + prevVals.length < n := by omega
        rw [hw_eq, hev_g]
        simp only [hlen_w, flatWireVal, hlen_un, ↓reduceDIte, Nat.add_sub_cancel_left,
          List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]

/-- Compile `C : LayeredMono n d topIsAnd` into a well-formed unate (`IsU2`) binary-basis
`NearMaxCircuitAndLinearBounds.B2Circuit`. -/
def layeredMonoToB2Circuit {n d : ℕ} {topIsAnd : Bool} (C : LayeredMono n d topIsAnd) :
    PNP.NearMaxCircuitAndLinearBounds.B2Circuit :=
  let res := chainToFlat C.chain
  let initWmap : List (Bool ⊕ ℕ) := (List.finRange n).map fun i => .inr i.val
  let compiled := b2CompileGates n res.1 [] initWmap
  { varCount := n
    gates := compiled.1
    out := sumRefToB2Out (compiled.2.getD (res.2 C.outWire) (.inl false)) }

/-- Exact specification of `layeredMonoToB2Circuit`: well-formed unate `U_2` circuit with
`varCount = n`, `size ≤ C.gateCount * max n C.gateCount`, and `ComputesB2Slice` / `HasB2Size`
for any slice `L : Word → Bool` matching `C.eval` on length-`n` words. -/
theorem layeredMonoToB2Circuit_spec {n d : ℕ} {topIsAnd : Bool}
    (C : LayeredMono n d topIsAnd) :
    (layeredMonoToB2Circuit C).WellFormed ∧
    (layeredMonoToB2Circuit C).IsU2 ∧
    (layeredMonoToB2Circuit C).varCount = n ∧
    (layeredMonoToB2Circuit C).size ≤ C.gateCount * max n C.gateCount ∧
    (∀ z : PNP.OracleCircuit.Word,
      (layeredMonoToB2Circuit C).eval z = C.eval (fun i => PNP.OracleCircuit.lookup z i.val)) ∧
    (∀ L : PNP.OracleCircuit.Word → Bool,
      (∀ z : PNP.OracleCircuit.Word, z.length = n →
        L z = C.eval (fun i => PNP.OracleCircuit.lookup z i.val)) →
      PNP.NearMaxCircuitAndLinearBounds.ComputesB2Slice (layeredMonoToB2Circuit C) L n ∧
      PNP.NearMaxCircuitAndLinearBounds.HasB2Size L n (C.gateCount * max n C.gateCount)) := by
  obtain ⟨hlen, hac, hdeg, hout, _, _, heval⟩ := toFlat_spec C.chain
  let gs := (chainToFlat C.chain).1
  let outMap := (chainToFlat C.chain).2
  let initWmap : List (Bool ⊕ ℕ) := (List.finRange n).map fun i => .inr i.val
  have hlen_init : initWmap.length = n := by simp [initWmap]
  have hwmap_init : ∀ r ∈ initWmap, ∀ k, r = .inr k → k < n + ([] : List
      PNP.NearMaxCircuitAndLinearBounds.B2Gate).length := by
    intro r hr k hk
    simp only [initWmap, List.mem_map, List.mem_finRange] at hr
    rcases hr with ⟨i, _, rfl⟩
    cases hk; exact i.isLt
  have hac_init : ∀ (j : ℕ) (hj : j < gs.length), ∀ u ∈ gs[j].inputs, u < initWmap.length + j := by
    intro j hj u hu; rw [hlen_init]; exact hac j hj u hu
  obtain ⟨isz, _, iwf, iu2, iwlen, iwmap, isem⟩ :=
    b2CompileGates_spec n (max n C.gateCount) gs [] initWmap
      (fun i hi => by simp at hi) (fun g hg => by simp at hg) hwmap_init hac_init
      (fun g hg => hdeg g hg)
  let compiled := b2CompileGates n gs [] initWmap
  have hwf_c : (layeredMonoToB2Circuit C).WellFormed := by
    refine PNP.NearMaxCircuitAndLinearBounds.B2Circuit.wellFormed_of_forall ?_ iwf
    have hout_lt : outMap C.outWire < compiled.2.length := by
      rw [iwlen, hlen_init]; exact hout C.outWire
    have hmem : compiled.2.getD (outMap C.outWire) (.inl false) ∈ compiled.2 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hout_lt, Option.getD_some]
      exact List.getElem_mem hout_lt
    dsimp only [layeredMonoToB2Circuit]
    change (sumRefToB2Out (compiled.2.getD (outMap C.outWire) (.inl false))).valid
      (n + compiled.1.length) = true
    cases href : compiled.2.getD (outMap C.outWire) (.inl false) with
    | inl b => rfl
    | inr k =>
      simp only [sumRefToB2Out, PNP.NearMaxCircuitAndLinearBounds.B2Out.valid, decide_eq_true_eq]
      exact iwmap _ hmem k href
  have hu2_c : (layeredMonoToB2Circuit C).IsU2 := iu2
  have hsz_c : (layeredMonoToB2Circuit C).size ≤ C.gateCount * max n C.gateCount := by
    have hsz0 : (layeredMonoToB2Circuit C).size ≤ gs.length * max n C.gateCount := by
      simpa only [layeredMonoToB2Circuit, PNP.NearMaxCircuitAndLinearBounds.B2Circuit.size,
        gs, initWmap, List.length_nil, Nat.zero_add] using isz
    exact hsz0.trans (Nat.mul_le_mul_right _ (by rw [hlen]; rfl))
  have hev_c : ∀ z : PNP.OracleCircuit.Word,
      (layeredMonoToB2Circuit C).eval z = C.eval (fun i => PNP.OracleCircuit.lookup z i.val) := by
    intro z
    have hbase : ∀ (w : ℕ), w < initWmap.length →
        evalSumRef (PNP.NearMaxCircuitAndLinearBounds.evalB2Gates []
          (PNP.NearMaxCircuitAndLinearBounds.padInput n z))
          (initWmap.getD w (.inl false)) =
        flatWireVal (n := n) (fun i : Fin n => PNP.OracleCircuit.lookup z i.val) [] w := by
      intro w hw
      rw [hlen_init] at hw
      have hmem_get : initWmap.getD w (.inl false) = .inr w := by
        dsimp only [initWmap]
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_map, List.length_finRange]; exact hw),
          List.getElem_map, List.getElem_finRange]
        rfl
      rw [hmem_get]
      simp only [evalSumRef, flatWireVal, PNP.NearMaxCircuitAndLinearBounds.evalB2Gates]
      split_ifs
      exact PNP.NearMaxCircuitAndLinearBounds.lookup_padInput z hw
    have hres := isem (fun i => PNP.OracleCircuit.lookup z i.val) z [] (fun _ => rfl)
      (by simp [hlen_init]) hbase (outMap C.outWire) (by rw [iwlen, hlen_init]; exact hout C.outWire)
    have h_eval_out : (layeredMonoToB2Circuit C).eval z =
        evalSumRef (PNP.NearMaxCircuitAndLinearBounds.evalB2Gates compiled.1
          (PNP.NearMaxCircuitAndLinearBounds.padInput n z))
          (compiled.2.getD (outMap C.outWire) (.inl false)) := by
      dsimp only [layeredMonoToB2Circuit, PNP.NearMaxCircuitAndLinearBounds.B2Circuit.eval,
        compiled, gs, outMap, initWmap]
      cases (b2CompileGates n (chainToFlat C.chain).1 []
          (List.map (fun i : Fin n => (.inr i.val : Bool ⊕ ℕ)) (List.finRange n))).2.getD
          ((chainToFlat C.chain).2 C.outWire) (.inl false) with
      | inl b => rfl
      | inr k => simp [sumRefToB2Out, PNP.NearMaxCircuitAndLinearBounds.B2Out.eval, evalSumRef]
    rw [h_eval_out, hres, heval _ C.outWire]
    rfl
  refine ⟨hwf_c, hu2_c, rfl, hsz_c, hev_c, fun L hL => ?_⟩
  have hslice : PNP.NearMaxCircuitAndLinearBounds.ComputesB2Slice (layeredMonoToB2Circuit C) L n :=
    ⟨hwf_c, rfl, fun z hz => (hev_c z).trans (hL z hz).symm⟩
  exact ⟨hslice, ⟨layeredMonoToB2Circuit C, hsz_c, hslice⟩⟩

/-- **Unified Cross-Model Bridge (`low_depth_promise_maj_cross_model_bridge`):**
Packages a single `C : LayeredMono n d topIsAnd` together with its compiled pure-`AC⁰` (`RS17`),
probabilistic-`AC⁰` (`ABO84`), and unate binary-gate `U_2` (`NearMax`) circuit realizations. -/
theorem low_depth_promise_maj_cross_model_bridge {n d : ℕ} {topIsAnd : Bool}
    (C : LayeredMono n d topIsAnd) :
    ((layeredMonoToMonoAC0 C).numGates = C.gateCount ∧ (layeredMonoToMonoAC0 C).depth ≤ d ∧
      ∀ x : BoolVec n, (layeredMonoToMonoAC0 C).eval x = C.eval x) ∧
    ((layeredMonoToMonoAC0 C).toAC0Circuit.WellFormed ∧
      PNP.AC0DepthHierarchyHRST17Atlas.isPureAC0 (layeredMonoToMonoAC0 C).toAC0Circuit ∧
      (layeredMonoToMonoAC0 C).toAC0Circuit.gates.length = n + C.gateCount ∧
      (layeredMonoToMonoAC0 C).toAC0Circuit.depth ≤ d ∧
      ∀ x : BoolVec n,
        (layeredMonoToMonoAC0 C).toAC0Circuit.eval
          (PNP.AC0DepthHierarchyHRST17Atlas.wordOfFun x) = C.eval x) ∧
    ((layeredMonoToABO84 C).WellFormed ∧ (layeredMonoToABO84 C).size = C.gateCount ∧
      (layeredMonoToABO84 C).depth ≤ d ∧
      ∀ x : BoolVec n, (layeredMonoToABO84 C).eval x = C.eval x) ∧
    ((layeredMonoToB2Circuit C).WellFormed ∧ (layeredMonoToB2Circuit C).IsU2 ∧
      (layeredMonoToB2Circuit C).size ≤ C.gateCount * max n C.gateCount ∧
      ∀ z : PNP.OracleCircuit.Word,
        (layeredMonoToB2Circuit C).eval z = C.eval (fun i => PNP.OracleCircuit.lookup z i.val)) := by
  obtain ⟨h1, h2, h3, hwf1, hpure, _, hlen1, hdep1, hev1⟩ := layeredMonoToMonoAC0_spec C
  obtain ⟨hwf2, hsz2, hdep2, hev2⟩ := layeredMonoToABO84_spec C
  obtain ⟨hwf3, hu2, _, hsz3, hev3, _⟩ := layeredMonoToB2Circuit_spec C
  exact ⟨⟨h1, h2, h3⟩, ⟨hwf1, hpure, hlen1, hdep1, hev1⟩, ⟨hwf2, hsz2, hdep2, hev2⟩,
    ⟨hwf3, hu2, hsz3, hev3⟩⟩

end CrossModelCompilers

end PNP.C20CubeExpanderPromiseMajTheorem
