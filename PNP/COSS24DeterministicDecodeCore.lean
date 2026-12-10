/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.COSS24ExpanderCodeEasyDeepFlipCore

/-!
# COSS '24 Deterministic `O(n)` Decoding (`δ d0 > 3`, `Theorem 3` / `Theorem 9`)

This module formalizes `Section 3` (`Algorithms 1, 3, 4`, `Lemmas 11–12, 18–20`, `Claim 22`, and
`Theorem 3` / `Theorem 9`) of Kuan Cheng, Minghui Ouyang, Chong Shangguan, and Yuanting Shen,
*When Can an Expander Code Correct `Ω(n)` Errors in `O(n)` Time?*, *APPROX/RANDOM 2024*, LIPIcs
Vol. 317, pp. 61:1–61:23 (`https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2024.61`; full version
`arXiv:2312.16087v2`, `https://doi.org/10.48550/arXiv.2312.16087`; *IEEE Trans. Inf. Theory*, Oct
2025, `https://doi.org/10.1109/tit.2025.3586842`):

1. Defines computable `minDecaySteps` (repairing negative `ℓ < 0` when `γ n ≤ ⌊(d0 - 1)/2⌋`),
   constant depth `cossS0`, outer round count `cossEll`, active-`U` differential `deepFlipActive`,
   `hardSearchActive`, `finalCleanupActive`, and `mainDecodeActive` with explicit forward+rollback
   differential operation counters.
2. Proves **`Lemmas 18, 19, 20`**, **`Claim 22`**, **`Lemmas 11 & 12`** (genuine `O(n)` total
   operations via finite geometric series over `|F^i|` and expansion-free `Claim 17` on every
   branch), and **`Theorem 3` / `Theorem 9`** (`coSS24_theorem3_deterministic_decode`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.COSS24DeterministicDecodeCore

open scoped BigOperators
open Finset
open PNP.COSS24ExpanderCodeEasyDeepFlipCore

/-! ## Section 1: Computable Decay Rounds & Active-`U` Deterministic `O(n)` Decoding (`Theorem 3/9`) -/

section DeterministicDecoding

/-- Elementary Bernoulli inequality on `ℚ`: for `a ≥ 0` and `k : Nat`, `1 + k * a ≤ (1 + a) ^ k`. -/
theorem bernoulli_ge_rat {a : ℚ} (ha : 0 ≤ a) :
    ∀ k : Nat, 1 + (k : ℚ) * a ≤ (1 + a) ^ k
  | 0 => by simp
  | k + 1 => by
      have ih := bernoulli_ge_rat ha k
      have h1 : 0 ≤ 1 + a := by linarith
      have hmul := mul_le_mul_of_nonneg_right ih h1
      rw [← pow_succ] at hmul
      have hsq : 0 ≤ (k : ℚ) * a * a := by positivity
      push_cast
      linarith

/-- Decay bound for `0 < r < 1` and `0 < τ`: taking `B = ⌈(1 / τ) / (1 - r)⌉ + 1` ensures
`r ^ B ≤ τ`. -/
theorem pow_decay_bound_le {r τ : ℚ} (hr_pos : 0 < r) (hr_lt : r < 1) (hτ_pos : 0 < τ) :
    r ^ (Nat.ceil ((1 / τ) / (1 - r)) + 1) ≤ τ := by
  set B := Nat.ceil ((1 / τ) / (1 - r)) + 1
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  have hB_ge : (1 / τ) / (1 - r) ≤ (B : ℚ) := by
    have hceil : (1 / τ) / (1 - r) ≤ (Nat.ceil ((1 / τ) / (1 - r)) : ℚ) := Nat.le_ceil _
    have h1 : (Nat.ceil ((1 / τ) / (1 - r)) : ℚ) ≤ (B : ℚ) := by
      unfold B; push_cast; linarith
    exact le_trans hceil h1
  have hB_mul : 1 / τ ≤ (B : ℚ) * (1 - r) := (div_le_iff₀ h1r_pos).mp hB_ge
  have ha_nn : 0 ≤ (1 - r) / r := div_nonneg (le_of_lt h1r_pos) (le_of_lt hr_pos)
  have hbern := bernoulli_ge_rat ha_nn B
  have hinv_eq : 1 + (1 - r) / r = 1 / r := by field_simp [ne_of_gt hr_pos]; ring
  rw [hinv_eq] at hbern
  have h1_le_inv : (1 - r) ≤ (1 - r) / r := by
    rw [le_div_iff₀ hr_pos]
    nlinarith
  have hB_nn : (0 : ℚ) ≤ (B : ℚ) := Nat.cast_nonneg B
  have hinv_ge : 1 / τ ≤ (1 / r) ^ B := by
    have hstep := mul_le_mul_of_nonneg_left h1_le_inv hB_nn
    linarith
  have hrB_pos : 0 < r ^ B := pow_pos hr_pos B
  have hpow_eq : (1 / r) ^ B = 1 / (r ^ B) := by rw [one_div, inv_pow, one_div]
  rw [hpow_eq, div_le_div_iff₀ hτ_pos hrB_pos] at hinv_ge
  linarith

/-- Computable exact minimal step count `max 0 ⌈log_r τ⌉` such that `r ^ k ≤ τ` (`0 < r < 1`,
`0 < τ`), avoiding `Real.log` and handling `τ ≥ 1` cleanly with `0` (`[COSS24-E2]`). -/
def minDecaySteps (r τ : ℚ) : Nat :=
  let bound := Nat.ceil ((1 / τ) / (1 - r)) + 1
  ((List.range (bound + 1)).find? (fun k => decide (r ^ k ≤ τ))).getD bound

/-- Exact correctness of `minDecaySteps`: for `0 < r < 1` and `0 < τ`,
`r ^ (minDecaySteps r τ) ≤ τ`. -/
theorem pow_minDecaySteps_le {r τ : ℚ} (hr_pos : 0 < r) (hr_lt : r < 1) (hτ_pos : 0 < τ) :
    r ^ (minDecaySteps r τ) ≤ τ := by
  unfold minDecaySteps
  dsimp only
  set bound := Nat.ceil ((1 / τ) / (1 - r)) + 1
  cases hf : (List.range (bound + 1)).find? (fun k => decide (r ^ k ≤ τ)) with
  | none =>
      simp only [Option.getD_none]
      exact pow_decay_bound_le hr_pos hr_lt hτ_pos
  | some k =>
      simp only [Option.getD_some]
      have hk := List.find?_some hf
      simpa using hk

/-- When `1 ≤ τ`, `minDecaySteps r τ = 0` (`[COSS24-E2]` non-negative round count repair). -/
theorem minDecaySteps_eq_zero_of_one_le {r τ : ℚ} (hτ : 1 ≤ τ) :
    minDecaySteps r τ = 0 := by
  unfold minDecaySteps
  dsimp only
  set bound := Nat.ceil ((1 / τ) / (1 - r)) + 1
  have hrange : List.range (bound + 1) = 0 :: (List.range bound).map (· + 1) :=
    List.range_succ_eq_map (n := bound)
  rw [hrange, List.find?_cons]
  have h0 : decide (r ^ 0 ≤ τ) = true := by simp [hτ]
  rw [h0]
  rfl

/-- Constant depth `s₀` for `DeepFlip` / `HardSearch` (`COSS '24` Section 3): independent of `n`. -/
def cossS0 (c d0 : Nat) (δ : ℚ) : Nat :=
  minDecaySteps (1 - cossEps3 c δ)
    (cossEps4 c d0 δ * (δ * (d0 : ℚ) - 1) / ((d0 - 1 : Nat) : ℚ))

/-- `s₀` satisfies `(1 - ε₃) ^ s₀ * ((d0 - 1) / (δ d0 - 1)) ≤ ε₄` for all `s ≥ s₀`. -/
theorem pow_one_sub_eps3_ge_cossS0_le {c d0 : Nat} {δ : ℚ}
    (hc : 0 < c) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) (hδd0 : 3 < δ * (d0 : ℚ))
    {s : Nat} (hs : cossS0 c d0 δ ≤ s) :
    (1 - cossEps3 c δ) ^ s * (((d0 - 1 : Nat) : ℚ) / (δ * (d0 : ℚ) - 1)) ≤ cossEps4 c d0 δ := by
  rcases cossT_lt_d0 hδ_pos hδ_le hδd0 with ⟨_, _, hd0_4, _⟩
  rcases coss_params_bounds hc hδ_pos hδ_le hδd0 with ⟨_, _, ⟨he3_pos, he3_lt⟩, ⟨he4_pos, _⟩⟩
  have hr_pos : 0 < 1 - cossEps3 c δ := sub_pos.mpr he3_lt
  have hr_lt : 1 - cossEps3 c δ < 1 := by linarith
  have hd01_pos : (0 : ℚ) < ((d0 - 1 : Nat) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hδd01_pos : (0 : ℚ) < δ * (d0 : ℚ) - 1 := by linarith
  have hτ_pos : 0 < cossEps4 c d0 δ * (δ * (d0 : ℚ) - 1) / ((d0 - 1 : Nat) : ℚ) :=
    div_pos (mul_pos he4_pos hδd01_pos) hd01_pos
  have hbase := pow_minDecaySteps_le hr_pos hr_lt hτ_pos
  have hmono : (1 - cossEps3 c δ) ^ s ≤ (1 - cossEps3 c δ) ^ (cossS0 c d0 δ) :=
    pow_le_pow_of_le_one (le_of_lt hr_pos) (le_of_lt hr_lt) hs
  have hle : (1 - cossEps3 c δ) ^ s ≤
      cossEps4 c d0 δ * (δ * (d0 : ℚ) - 1) / ((d0 - 1 : Nat) : ℚ) :=
    le_trans hmono hbase
  have hmul := mul_le_mul_of_nonneg_right hle (div_nonneg (le_of_lt hd01_pos) (le_of_lt hδd01_pos))
  have hrhs :
      cossEps4 c d0 δ * (δ * (d0 : ℚ) - 1) / ((d0 - 1 : Nat) : ℚ) *
          (((d0 - 1 : Nat) : ℚ) / (δ * (d0 : ℚ) - 1)) = cossEps4 c d0 δ := by
    field_simp [ne_of_gt hd01_pos, ne_of_gt hδd01_pos]
  rwa [hrhs] at hmul

/-- Non-negative outer round count `ℓ = max 0 ⌈log_{1 - ε₃}(⌊(d0 - 1)/2⌋ / (γ n))⌉`
(`COSS '24` Section 3, `[COSS24-E2]` repaired). -/
def cossEll (n c d0 : Nat) (α δ : ℚ) : Nat :=
  if n = 0 then 0
  else minDecaySteps (1 - cossEps3 c δ)
    ((((d0 - 1) / 2 : Nat) : ℚ) / (cossGamma c d0 α δ * (n : ℚ)))

/-- `[COSS24-E2]` witness: whenever `γ * n ≤ ⌊(d0 - 1) / 2⌋`, `cossEll = 0` (never negative). -/
theorem cossEll_eq_zero_of_le_half_d0 {n c d0 : Nat} {α δ : ℚ}
    (hγ_pos : 0 < cossGamma c d0 α δ)
    (hle : cossGamma c d0 α δ * (n : ℚ) ≤ (((d0 - 1) / 2 : Nat) : ℚ)) :
    cossEll n c d0 α δ = 0 := by
  unfold cossEll
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    have hden_pos : 0 < cossGamma c d0 α δ * (n : ℚ) :=
      mul_pos hγ_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
    exact minDecaySteps_eq_zero_of_one_le ((one_le_div hden_pos).mpr hle)

/-- After `ℓ = cossEll` contractions, `(1 - ε₃) ^ ℓ * (γ * n) ≤ ⌊(d0 - 1) / 2⌋`. -/
theorem pow_one_sub_eps3_cossEll_mul_le {n c d0 : Nat} {α δ : ℚ}
    (hc : 0 < c) (hα_pos : 0 < α) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hδd0 : 3 < δ * (d0 : ℚ)) :
    (1 - cossEps3 c δ) ^ (cossEll n c d0 α δ) * (cossGamma c d0 α δ * (n : ℚ)) ≤
      (((d0 - 1) / 2 : Nat) : ℚ) := by
  rcases cossT_lt_d0 hδ_pos hδ_le hδd0 with ⟨_, _, hd0_4, _⟩
  rcases coss_params_bounds hc hδ_pos hδ_le hδd0 with ⟨_, _, ⟨he3_pos, he3_lt⟩, _⟩
  rcases cossGamma_bounds hc hα_pos hδ_pos hδ_le hδd0 with ⟨hγ_pos, _, _, _⟩
  unfold cossEll
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hden_pos : 0 < cossGamma c d0 α δ * (n : ℚ) := mul_pos hγ_pos hn_pos
    have hnum_pos : (0 : ℚ) < (((d0 - 1) / 2 : Nat) : ℚ) := Nat.cast_pos.mpr (by omega)
    have hbase := pow_minDecaySteps_le (sub_pos.mpr he3_lt) (by linarith) (div_pos hnum_pos hden_pos)
    exact (le_div_iff₀ hden_pos).mp hbase

/-- Finite geometric series bound on `ℚ`: for `0 < ε < 1`, `∑_{i < k} (1 - ε)^i ≤ 1 / ε`. -/
theorem geom_sum_one_sub_le {ε : ℚ} (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    ∀ k : Nat, ∑ i ∈ Finset.range k, (1 - ε) ^ i ≤ 1 / ε := by
  intro k
  have hident : ε * ∑ i ∈ Finset.range k, (1 - ε) ^ i = 1 - (1 - ε) ^ k := by
    induction k with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
  have hpow_nn : 0 ≤ (1 - ε) ^ k := pow_nonneg (by linarith) k
  rw [le_div_iff₀ hε_pos, mul_comm]
  linarith

/-- Recursive active-`U` differential `DeepFlip` (`Algorithm 3`), starting at depth `k`, running
`easyFlipActive` along schedule `ms`, pruning if `|U^{k+1}| > (1 - ε₃)^{k+1} * c * γ * n`, and
charging `2 * easyFlipStepOps` (forward + rollback) at each executed step. -/
def deepFlipAux {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d) (C0 : LinearInnerCode d d0)
    (t : Nat) (eps3 gamma : ℚ) :
    Nat → DecodeState n m → List Nat → Option (DecodeState n m) × Nat
  | _, st, [] => (some st, 0)
  | k, st, mVal :: rest =>
      let st' := easyFlipActive G C0 t st mVal
      let ops1 := 2 * easyFlipStepOps G C0 t st mVal
      if (st'.2.card : ℚ) ≤ (1 - eps3) ^ (k + 1) * (c : ℚ) * gamma * (n : ℚ) then
        let r := deepFlipAux G C0 t eps3 gamma (k + 1) st' rest
        (r.1, ops1 + r.2)
      else
        (none, ops1)

/-- **`Algorithm 3` (`deepFlipActive`):** active-`U` differential `DeepFlip` from valid state `st`
along schedule `ms ∈ [1, c]^s`. -/
def deepFlipActive {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d) (C0 : LinearInnerCode d d0)
    (t : Nat) (eps3 gamma : ℚ) (st : DecodeState n m) (ms : List Nat) :
    Option (DecodeState n m) × Nat :=
  deepFlipAux G C0 t eps3 gamma 0 st ms

/-- Whenever `deepFlipAux` returns `some st'`, `st'` preserves `ValidState`. -/
theorem deepFlipAux_valid {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (t : Nat) (eps3 gamma : ℚ) :
    ∀ (ms : List Nat) (k : Nat) (st st' : DecodeState n m),
      ValidState G C0 st →
      (deepFlipAux G C0 t eps3 gamma k st ms).1 = some st' →
      ValidState G C0 st'
  | [], _, st, st', hst, hres => by
      simp only [deepFlipAux, Option.some.injEq] at hres
      exact hres ▸ hst
  | mVal :: rest, k, st, st', hst, hres => by
      unfold deepFlipAux at hres
      dsimp only at hres
      split_ifs at hres with hprune
      exact deepFlipAux_valid G C0 t eps3 gamma rest (k + 1)
        (easyFlipActive G C0 t st mVal) st' (easyFlipActive_valid G C0 t hst mVal) hres

/-- Expansion-free differential operation bound for `deepFlipAux` (`Lemma 19`):
even on **bad branches** where `|F^k|` exceeds `α n`, `Claim 17` bounds every step by
`2 * (3 + c) * c * (1 + c / (d0 - t))^j * |F^0|`, giving total ops
`≤ 2 * (3 + c) * c * ms.length * (1 + c / (d0 - t)) ^ ms.length * |F^0|`. -/
theorem deepFlipAux_ops_le {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) {t : Nat} (ht : 2 * t < d0) (eps3 gamma : ℚ)
    {y : BinVec n} (hy : TannerCode G C0 y) :
    ∀ (ms : List Nat) (k : Nat) (st : DecodeState n m),
      ValidState G C0 st →
      (∀ mVal ∈ ms, 1 ≤ mVal) →
      ((deepFlipAux G C0 t eps3 gamma k st ms).2 : ℚ) ≤
        ((2 * (3 + c) * c : Nat) : ℚ) * (ms.length : ℚ) *
          (1 + (c : ℚ) / ((d0 - t : Nat) : ℚ)) ^ ms.length * ((corruptSet st.1 y).card : ℚ)
  | [], _, st, _, _ => by simp [deepFlipAux]
  | mVal :: rest, k, st, hst, hms => by
      unfold deepFlipAux
      dsimp only
      set B : ℚ := 1 + (c : ℚ) / ((d0 - t : Nat) : ℚ)
      have hB_ge1 : (1 : ℚ) ≤ B := by
        unfold B
        have : (0 : ℚ) ≤ (c : ℚ) / ((d0 - t : Nat) : ℚ) := by positivity
        linarith
      have hB_pow_ge1 : (1 : ℚ) ≤ B ^ (rest.length + 1) := one_le_pow₀ hB_ge1
      have hstep1_nat :
          2 * easyFlipStepOps G C0 t st mVal ≤ 2 * (3 + c) * c * (corruptSet st.1 y).card := by
        have h14 := lemma14_easyFlip_ops G C0 t hst hy mVal
        have hle : easyFlipStepOps G C0 t st mVal ≤ (3 + c) * c * (corruptSet st.1 y).card :=
          le_trans h14.1 h14.2
        calc
          2 * easyFlipStepOps G C0 t st mVal ≤ 2 * ((3 + c) * c * (corruptSet st.1 y).card) :=
            Nat.mul_le_mul_left 2 hle
          _ = 2 * (3 + c) * c * (corruptSet st.1 y).card := by ring
      have hstep1 :
          ((2 * easyFlipStepOps G C0 t st mVal : Nat) : ℚ) ≤
            ((2 * (3 + c) * c : Nat) : ℚ) * ((corruptSet st.1 y).card : ℚ) := by
        exact_mod_cast hstep1_nat
      have hm1 : 1 ≤ mVal := hms mVal (List.mem_cons_self ..)
      have hrest_ms : ∀ m' ∈ rest, 1 ≤ m' := fun m' hm' => hms m' (List.mem_cons_of_mem _ hm')
      split_ifs with hprune
      · have ih := deepFlipAux_ops_le G C0 ht eps3 gamma hy rest (k + 1)
          (easyFlipActive G C0 t st mVal) (easyFlipActive_valid G C0 t hst mVal) hrest_ms
        have heq_full := easyFlipActive_fst_eq_full G C0 ht hst hm1
        have h17 :
            ((corruptSet (easyFlipActive G C0 t st mVal).1 y).card : ℚ) ≤
              B * ((corruptSet st.1 y).card : ℚ) := by
          rw [heq_full]
          exact claim17_bad_branch_bound G C0 (by omega) hy hm1
        have hih_coef_nn : (0 : ℚ) ≤ ((2 * (3 + c) * c : Nat) : ℚ) * (rest.length : ℚ) * B ^ rest.length := by
          have : (0 : ℚ) ≤ B := by linarith
          positivity
        have hih_scaled :
            ((deepFlipAux G C0 t eps3 gamma (k + 1) (easyFlipActive G C0 t st mVal) rest).2 : ℚ) ≤
              ((2 * (3 + c) * c : Nat) : ℚ) * (rest.length : ℚ) * B ^ (rest.length + 1) *
                ((corruptSet st.1 y).card : ℚ) := by
          have hmul := mul_le_mul_of_nonneg_left h17 hih_coef_nn
          have hpow :
              ((2 * (3 + c) * c : Nat) : ℚ) * (rest.length : ℚ) * B ^ rest.length *
                  (B * ((corruptSet st.1 y).card : ℚ)) =
                ((2 * (3 + c) * c : Nat) : ℚ) * (rest.length : ℚ) * B ^ (rest.length + 1) *
                  ((corruptSet st.1 y).card : ℚ) := by
            rw [pow_succ]; ring
          linarith
        have hstep1_scaled :
            ((2 * easyFlipStepOps G C0 t st mVal : Nat) : ℚ) ≤
              ((2 * (3 + c) * c : Nat) : ℚ) * B ^ (rest.length + 1) * ((corruptSet st.1 y).card : ℚ) := by
          have hnn : (0 : ℚ) ≤ ((2 * (3 + c) * c : Nat) : ℚ) * ((corruptSet st.1 y).card : ℚ) := by
            positivity
          have := mul_le_mul_of_nonneg_left hB_pow_ge1 hnn
          linarith
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith
      · have hnn : (0 : ℚ) ≤ ((2 * (3 + c) * c : Nat) : ℚ) * ((corruptSet st.1 y).card : ℚ) := by
          positivity
        have hlen_ge1 : (1 : ℚ) ≤ ((rest.length + 1 : Nat) : ℚ) := by
          exact_mod_cast (Nat.succ_pos rest.length)
        have hfac : (1 : ℚ) ≤ ((rest.length + 1 : Nat) : ℚ) * B ^ (rest.length + 1) := by
          nlinarith
        have := mul_le_mul_of_nonneg_left hfac hnn
        simp only [List.length_cons]
        linarith

/-- **`Lemma 19` (`lemma19_deepFlip_ops`, `COSS '24` Section 3.3):**
From any valid differential state `st` (with **zero** expansion bound on `|F|`), `deepFlipActive`
along any schedule `ms ∈ [1, c]^s` executes at most `O_{c, d0, δ, s}(|F|)` operations (and with
one-time `m`-check initialization `U₀`, `O_{c, d, d0, δ, s}(n + |F|)`). -/
theorem lemma19_deepFlip_ops {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) {t : Nat} (ht : 2 * t < d0) (eps3 gamma : ℚ)
    {y : BinVec n} (hy : TannerCode G C0 y) {st : DecodeState n m} (hst : ValidState G C0 st)
    {ms : List Nat} (hms : ∀ mVal ∈ ms, 1 ≤ mVal) :
    ((deepFlipActive G C0 t eps3 gamma st ms).2 : ℚ) ≤
      ((2 * (3 + c) * c : Nat) : ℚ) * (ms.length : ℚ) *
        (1 + (c : ℚ) / ((d0 - t : Nat) : ℚ)) ^ ms.length * ((corruptSet st.1 y).card : ℚ) :=
  deepFlipAux_ops_le G C0 ht eps3 gamma hy ms 0 st hst hms

/-- **`Lemma 20` (Idealized `DeepFlip`, `COSS '24` Section 3.3.1):**
If `δ d0 > 3` and `|F| ≤ γ n`, then for every `s : Nat` there exists a schedule `ms` of length `s`
in `[1, c]^s` such that `deepFlipAux` never prunes (returning `some st_s`) and satisfies:
(i) `|F^s| ≤ (1 - ε₃)^s |F|`,
(ii) `|U^s| ≤ (1 - ε₃)^s c |F|`, and
(iii) `|U^s| ≤ (1 - ε₃)^s * ((d0 - 1) / (δ d0 - 1)) * |U^0|`. -/
theorem lemma20_ideal_deepFlip {n m c d d0 : Nat} {α δ : ℚ}
    (G : RegBipartiteExpander n m c d α δ) (C0 : LinearInnerCode d d0)
    (hδd0 : 3 < δ * (d0 : ℚ)) {y : BinVec n} (hy : TannerCode G.toRegBipartiteGraph C0 y) :
    ∀ (s k : Nat) (st : DecodeState n m),
      ValidState G.toRegBipartiteGraph C0 st →
      ((corruptSet st.1 y).card : ℚ) ≤ (1 - cossEps3 c δ) ^ k * (cossGamma c d0 α δ * (n : ℚ)) →
      ∃ (ms : List Nat) (st' : DecodeState n m),
        ms.length = s ∧
        (∀ mVal ∈ ms, mVal ∈ Finset.Icc 1 c) ∧
        (deepFlipAux G.toRegBipartiteGraph C0 (cossT δ) (cossEps3 c δ) (cossGamma c d0 α δ) k st ms).1 =
          some st' ∧
        ((corruptSet st'.1 y).card : ℚ) ≤ (1 - cossEps3 c δ) ^ s * ((corruptSet st.1 y).card : ℚ) ∧
        (st'.2.card : ℚ) ≤ (1 - cossEps3 c δ) ^ s * (c : ℚ) * ((corruptSet st.1 y).card : ℚ) ∧
        (st'.2.card : ℚ) ≤ (1 - cossEps3 c δ) ^ s * (((d0 - 1 : Nat) : ℚ) / (δ * (d0 : ℚ) - 1)) *
          (st.2.card : ℚ) := by
  rcases cossT_lt_d0 G.hδ_pos G.hδ_le hδd0 with ⟨_, h2t, hd0_4, _⟩
  rcases coss_params_bounds G.hc G.hδ_pos G.hδ_le hδd0 with ⟨_, _, ⟨he3_pos, he3_lt⟩, _⟩
  rcases cossGamma_bounds G.hc G.hα_pos G.hδ_pos G.hδ_le hδd0 with ⟨hγ_pos, hγ_lt_α, _, _⟩
  have hr_nn : 0 ≤ 1 - cossEps3 c δ := by linarith
  have hr_le1 : 1 - cossEps3 c δ ≤ 1 := by linarith
  intro s
  induction s with
  | zero =>
      intro k st hst hFk
      have hF_le_α : ((corruptSet st.1 y).card : ℚ) ≤ α * (n : ℚ) := by
        have hpow : (1 - cossEps3 c δ) ^ k ≤ 1 := pow_le_one₀ hr_nn hr_le1
        have hγn_nn : 0 ≤ cossGamma c d0 α δ * (n : ℚ) := mul_nonneg (le_of_lt hγ_pos) (Nat.cast_nonneg n)
        have h1 : (1 - cossEps3 c δ) ^ k * (cossGamma c d0 α δ * (n : ℚ)) ≤ cossGamma c d0 α δ * (n : ℚ) := by
          nlinarith
        have h2 : cossGamma c d0 α δ * (n : ℚ) ≤ α * (n : ℚ) :=
          mul_le_mul_of_nonneg_right (le_of_lt hγ_lt_α) (Nat.cast_nonneg n)
        linarith
      refine ⟨[], st, rfl, by simp, rfl, by simp, ?_, ?_⟩
      · simp only [pow_zero, one_mul]
        rw [hst]
        exact_mod_cast card_unsatChecks_le G.toRegBipartiteGraph C0 hy
      · simp only [pow_zero, one_mul]
        have h1_le : (1 : ℚ) ≤ ((d0 - 1 : Nat) : ℚ) / (δ * (d0 : ℚ) - 1) := by
          rw [one_le_div (by linarith)]
          have hcast : ((d0 - 1 : Nat) : ℚ) = (d0 : ℚ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          rw [hcast]
          nlinarith [G.hδ_le]
        have hst_nn : (0 : ℚ) ≤ (st.2.card : ℚ) := Nat.cast_nonneg _
        nlinarith
  | succ s' ih =>
      intro k st hst hFk
      have hF_le_α : ((corruptSet st.1 y).card : ℚ) ≤ α * (n : ℚ) := by
        have hpow : (1 - cossEps3 c δ) ^ k ≤ 1 := pow_le_one₀ hr_nn hr_le1
        have hγn_nn : 0 ≤ cossGamma c d0 α δ * (n : ℚ) := mul_nonneg (le_of_lt hγ_pos) (Nat.cast_nonneg n)
        have h1 : (1 - cossEps3 c δ) ^ k * (cossGamma c d0 α δ * (n : ℚ)) ≤ cossGamma c d0 α δ * (n : ℚ) := by
          nlinarith
        have h2 : cossGamma c d0 α δ * (n : ℚ) ≤ α * (n : ℚ) :=
          mul_le_mul_of_nonneg_right (le_of_lt hγ_lt_α) (Nat.cast_nonneg n)
        linarith
      obtain ⟨m1, hm1, hcontract⟩ := lemma13_easyFlip_contraction G C0 hδd0 hy hF_le_α
      have hm1_ge1 : 1 ≤ m1 := (Finset.mem_Icc.mp hm1).1
      set st1 := easyFlipActive G.toRegBipartiteGraph C0 (cossT δ) st m1
      have hst1_valid : ValidState G.toRegBipartiteGraph C0 st1 :=
        easyFlipActive_valid G.toRegBipartiteGraph C0 (cossT δ) hst m1
      have hF1_le : ((corruptSet st1.1 y).card : ℚ) ≤
          (1 - cossEps3 c δ) * ((corruptSet st.1 y).card : ℚ) := by
        have heq := easyFlipActive_fst_eq_full G.toRegBipartiteGraph C0 h2t hst hm1_ge1
        rwa [heq]
      have hF1_k1 : ((corruptSet st1.1 y).card : ℚ) ≤
          (1 - cossEps3 c δ) ^ (k + 1) * (cossGamma c d0 α δ * (n : ℚ)) := by
        rw [pow_succ']
        have hmul := mul_le_mul_of_nonneg_left hFk hr_nn
        linarith
      have hU1_prune : (st1.2.card : ℚ) ≤
          (1 - cossEps3 c δ) ^ (k + 1) * (c : ℚ) * cossGamma c d0 α δ * (n : ℚ) := by
        have hU1_le : (st1.2.card : ℚ) ≤ (c : ℚ) * ((corruptSet st1.1 y).card : ℚ) := by
          rw [hst1_valid]
          exact_mod_cast card_unsatChecks_le G.toRegBipartiteGraph C0 hy
        have hmul := mul_le_mul_of_nonneg_left hF1_k1 (Nat.cast_nonneg (α := ℚ) c)
        linarith
      obtain ⟨ms', st', hlen', hms', hres', hF'_le, hU'_le, _⟩ := ih (k + 1) st1 hst1_valid hF1_k1
      have hF'_total : ((corruptSet st'.1 y).card : ℚ) ≤
          (1 - cossEps3 c δ) ^ (s' + 1) * ((corruptSet st.1 y).card : ℚ) := by
        rw [pow_succ']
        have hmul := mul_le_mul_of_nonneg_left hF1_le (pow_nonneg hr_nn s')
        nlinarith
      have hU'_total : (st'.2.card : ℚ) ≤
          (1 - cossEps3 c δ) ^ (s' + 1) * (c : ℚ) * ((corruptSet st.1 y).card : ℚ) := by
        have hst'_valid := deepFlipAux_valid G.toRegBipartiteGraph C0 (cossT δ) (cossEps3 c δ)
          (cossGamma c d0 α δ) ms' (k + 1) st1 st' hst1_valid hres'
        have hU'_cF : (st'.2.card : ℚ) ≤ (c : ℚ) * ((corruptSet st'.1 y).card : ℚ) := by
          rw [hst'_valid]
          exact_mod_cast card_unsatChecks_le G.toRegBipartiteGraph C0 hy
        have hmul := mul_le_mul_of_nonneg_left hF'_total (Nat.cast_nonneg (α := ℚ) c)
        linarith
      have hU0_lb :
          ((δ * (d0 : ℚ) - 1) / ((d0 - 1 : Nat) : ℚ)) * (c : ℚ) * ((corruptSet st.1 y).card : ℚ) ≤
            (st.2.card : ℚ) := by
        rw [hst]
        exact card_unsatChecks_ge G C0 (by omega) hy hF_le_α
      have hU'_ratio :
          (st'.2.card : ℚ) ≤
            (1 - cossEps3 c δ) ^ (s' + 1) * (((d0 - 1 : Nat) : ℚ) / (δ * (d0 : ℚ) - 1)) *
              (st.2.card : ℚ) := by
        have hd01_pos : (0 : ℚ) < ((d0 - 1 : Nat) : ℚ) := Nat.cast_pos.mpr (by omega)
        have hδd01_pos : (0 : ℚ) < δ * (d0 : ℚ) - 1 := by linarith
        have hfac_nn : 0 ≤ (1 - cossEps3 c δ) ^ (s' + 1) * (((d0 - 1 : Nat) : ℚ) / (δ * (d0 : ℚ) - 1)) :=
          mul_nonneg (pow_nonneg hr_nn _) (div_nonneg (le_of_lt hd01_pos) (le_of_lt hδd01_pos))
        have hmul := mul_le_mul_of_nonneg_left hU0_lb hfac_nn
        have hlhs :
            (1 - cossEps3 c δ) ^ (s' + 1) * (((d0 - 1 : Nat) : ℚ) / (δ * (d0 : ℚ) - 1)) *
                (((δ * (d0 : ℚ) - 1) / ((d0 - 1 : Nat) : ℚ)) * (c : ℚ) * ((corruptSet st.1 y).card : ℚ)) =
              (1 - cossEps3 c δ) ^ (s' + 1) * (c : ℚ) * ((corruptSet st.1 y).card : ℚ) := by
          field_simp [ne_of_gt hd01_pos, ne_of_gt hδd01_pos]
        linarith
      refine ⟨m1 :: ms', st', by simp [hlen'], ?_, ?_, hF'_total, hU'_total, hU'_ratio⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hm1
        · exact hms' x hx'
      · unfold deepFlipAux
        dsimp only
        split_ifs with h
        · exact hres'
        · exact absurd hU1_prune h

/-- **`Definition 21` (`AcceptableSchedule`, `COSS '24` Section 3.3.1):**
A schedule `ms ∈ [1, c]^s` is acceptable for `st` if `deepFlipActive` completes without pruning
to `some st'` and achieves `|U'| ≤ ε₄ * |U|`. -/
def AcceptableSchedule {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (α δ : ℚ) (s : Nat) (st : DecodeState n m) (ms : List Nat) : Prop :=
  ms.length = s ∧
  (∀ mVal ∈ ms, mVal ∈ Finset.Icc 1 c) ∧
  ∃ st' : DecodeState n m,
    (deepFlipActive G C0 (cossT δ) (cossEps3 c δ) (cossGamma c d0 α δ) st ms).1 = some st' ∧
    (st'.2.card : ℚ) ≤ cossEps4 c d0 δ * (st.2.card : ℚ)

/-- **`Claim 22` (`claim22_acceptable_nonempty`, `COSS '24` Section 3.3.1):**
If `δ d0 > 3`, `|F| ≤ γ n`, and `s ≥ s₀`, then there exists an acceptable schedule `ms ∈ [1, c]^s`. -/
theorem claim22_acceptable_nonempty {n m c d d0 : Nat} {α δ : ℚ}
    (G : RegBipartiteExpander n m c d α δ) (C0 : LinearInnerCode d d0)
    (hδd0 : 3 < δ * (d0 : ℚ)) {y : BinVec n} (hy : TannerCode G.toRegBipartiteGraph C0 y)
    {st : DecodeState n m} (hst : ValidState G.toRegBipartiteGraph C0 st)
    (hF : ((corruptSet st.1 y).card : ℚ) ≤ cossGamma c d0 α δ * (n : ℚ))
    {s : Nat} (hs : cossS0 c d0 δ ≤ s) :
    ∃ ms : List Nat, AcceptableSchedule G.toRegBipartiteGraph C0 α δ s st ms := by
  have hF0 : ((corruptSet st.1 y).card : ℚ) ≤
      (1 - cossEps3 c δ) ^ 0 * (cossGamma c d0 α δ * (n : ℚ)) := by
    simpa using hF
  obtain ⟨ms, st', hlen, hms, hres, _, _, hU_ratio⟩ :=
    lemma20_ideal_deepFlip G C0 hδd0 hy s 0 st hst hF0
  have hpow := pow_one_sub_eps3_ge_cossS0_le G.hc G.hδ_pos G.hδ_le hδd0 hs
  have hU_le : (st'.2.card : ℚ) ≤ cossEps4 c d0 δ * (st.2.card : ℚ) := by
    have hmul := mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg (α := ℚ) st.2.card)
    linarith
  exact ⟨ms, hlen, hms, st', hres, hU_le⟩

/-- Helper induction for `Lemma 18`: every non-pruned `deepFlipAux` trace keeps `|F^k|` safely
inside `α n / (1 + c / (d0 - t))`. -/
private theorem deepFlipAux_stays_below_alpha {n m c d d0 : Nat} {α δ : ℚ}
    (G : RegBipartiteExpander n m c d α δ) (C0 : LinearInnerCode d d0)
    (hδd0 : 3 < δ * (d0 : ℚ)) {y : BinVec n} (hy : TannerCode G.toRegBipartiteGraph C0 y) :
    ∀ (ms : List Nat) (k : Nat) (st st' : DecodeState n m),
      ValidState G.toRegBipartiteGraph C0 st →
      (∀ mVal ∈ ms, 1 ≤ mVal) →
      ((corruptSet st.1 y).card : ℚ) ≤
        α * (n : ℚ) / (1 + (c : ℚ) / ((d0 - cossT δ : Nat) : ℚ)) →
      (deepFlipAux G.toRegBipartiteGraph C0 (cossT δ) (cossEps3 c δ) (cossGamma c d0 α δ) k st ms).1 =
        some st' →
      ((corruptSet st'.1 y).card : ℚ) ≤
        α * (n : ℚ) / (1 + (c : ℚ) / ((d0 - cossT δ : Nat) : ℚ))
  | [], _, st, st', _, _, hF_bound, hres => by
      simp only [deepFlipAux, Option.some.injEq] at hres
      exact hres ▸ hF_bound
  | mVal :: rest, k, st, st', hst, hms, hF_bound, hres => by
      unfold deepFlipAux at hres
      dsimp only at hres
      split_ifs at hres with hprune
      · rcases cossT_lt_d0 G.hδ_pos G.hδ_le hδd0 with ⟨_, h2t, hd0_4, _⟩
        rcases coss_params_bounds G.hc G.hδ_pos G.hδ_le hδd0 with ⟨_, _, ⟨he3_pos, he3_lt⟩, _⟩
        rcases cossGamma_bounds G.hc G.hα_pos G.hδ_pos G.hδ_le hδd0 with ⟨hγ_pos, _, hrat_γ, _⟩
        have hm1 : 1 ≤ mVal := hms mVal (List.mem_cons_self ..)
        set st1 := easyFlipActive G.toRegBipartiteGraph C0 (cossT δ) st mVal
        have hst1_valid : ValidState G.toRegBipartiteGraph C0 st1 :=
          easyFlipActive_valid G.toRegBipartiteGraph C0 (cossT δ) hst mVal
        have hB_pos : (0 : ℚ) < 1 + (c : ℚ) / ((d0 - cossT δ : Nat) : ℚ) := by
          have : (0 : ℚ) < ((d0 - cossT δ : Nat) : ℚ) := Nat.cast_pos.mpr (by omega)
          positivity
        have hF1_le_α : ((corruptSet st1.1 y).card : ℚ) ≤ α * (n : ℚ) := by
          have h17 := claim17_bad_branch_bound G.toRegBipartiteGraph C0 (t := cossT δ) (by omega) hy hm1
            (x := st.1)
          have heq := easyFlipActive_fst_eq_full G.toRegBipartiteGraph C0 h2t hst hm1
          rw [← heq] at h17
          have hmul := mul_le_mul_of_nonneg_left hF_bound (le_of_lt hB_pos)
          have hcancel :
              (1 + (c : ℚ) / ((d0 - cossT δ : Nat) : ℚ)) *
                  (α * (n : ℚ) / (1 + (c : ℚ) / ((d0 - cossT δ : Nat) : ℚ))) = α * (n : ℚ) := by
            field_simp [ne_of_gt hB_pos]
          linarith
        have hU1_lb :
            ((δ * (d0 : ℚ) - 1) / ((d0 - 1 : Nat) : ℚ)) * (c : ℚ) * ((corruptSet st1.1 y).card : ℚ) ≤
              (st1.2.card : ℚ) := by
          rw [hst1_valid]
          exact card_unsatChecks_ge G C0 (by omega) hy hF1_le_α
        have hpow_le1 : (1 - cossEps3 c δ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        have hcγn_nn : (0 : ℚ) ≤ (c : ℚ) * cossGamma c d0 α δ * (n : ℚ) := by
          have : (0 : ℚ) ≤ (c : ℚ) := Nat.cast_nonneg _
          have : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg _
          positivity
        have hU1_le_cγn : (st1.2.card : ℚ) ≤ (c : ℚ) * cossGamma c d0 α δ * (n : ℚ) := by
          have : (1 - cossEps3 c δ) ^ (k + 1) * (c : ℚ) * cossGamma c d0 α δ * (n : ℚ) =
              (1 - cossEps3 c δ) ^ (k + 1) * ((c : ℚ) * cossGamma c d0 α δ * (n : ℚ)) := by ring
          nlinarith
        have hc_pos : (0 : ℚ) < (c : ℚ) := Nat.cast_pos.mpr G.hc
        have hd01_pos : (0 : ℚ) < ((d0 - 1 : Nat) : ℚ) := Nat.cast_pos.mpr (by omega)
        have hδd01_pos : (0 : ℚ) < δ * (d0 : ℚ) - 1 := by linarith
        have hF1_le_rat :
            ((corruptSet st1.1 y).card : ℚ) ≤
              (((d0 - 1 : Nat) : ℚ) / (δ * (d0 : ℚ) - 1)) * cossGamma c d0 α δ * (n : ℚ) := by
          have h1 : ((δ * (d0 : ℚ) - 1) / ((d0 - 1 : Nat) : ℚ)) * ((corruptSet st1.1 y).card : ℚ) ≤
              cossGamma c d0 α δ * (n : ℚ) := by
            have hcomb :
                (c : ℚ) * (((δ * (d0 : ℚ) - 1) / ((d0 - 1 : Nat) : ℚ)) *
                  ((corruptSet st1.1 y).card : ℚ)) ≤
                (c : ℚ) * (cossGamma c d0 α δ * (n : ℚ)) := by linarith
            exact le_of_mul_le_mul_left hcomb hc_pos
          have hmul := mul_le_mul_of_nonneg_left h1 (div_nonneg (le_of_lt hd01_pos) (le_of_lt hδd01_pos))
          have hcancel :
              (((d0 - 1 : Nat) : ℚ) / (δ * (d0 : ℚ) - 1)) *
                  (((δ * (d0 : ℚ) - 1) / ((d0 - 1 : Nat) : ℚ)) * ((corruptSet st1.1 y).card : ℚ)) =
                ((corruptSet st1.1 y).card : ℚ) := by
            field_simp [ne_of_gt hd01_pos, ne_of_gt hδd01_pos]
          linarith
        have hF1_safe :
            ((corruptSet st1.1 y).card : ℚ) ≤
              α * (n : ℚ) / (1 + (c : ℚ) / ((d0 - cossT δ : Nat) : ℚ)) := by
          have hmul := mul_le_mul_of_nonneg_right hrat_γ (Nat.cast_nonneg (α := ℚ) n)
          have hEq : α / (1 + (c : ℚ) / ((d0 - cossT δ : Nat) : ℚ)) * (n : ℚ) =
              α * (n : ℚ) / (1 + (c : ℚ) / ((d0 - cossT δ : Nat) : ℚ)) := by ring
          linarith
        exact deepFlipAux_stays_below_alpha G C0 hδd0 hy rest (k + 1) st1 st' hst1_valid
          (fun m' hm' => hms m' (List.mem_cons_of_mem _ hm')) hF1_safe hres

/-- **`Lemma 18` (`lemma18_deepFlip_contraction`, `COSS '24` Section 3.3):**
Whenever `δ d0 > 3` and `|F| ≤ γ n`, EVERY acceptable schedule `ms` (`deepFlipActive` returns
`some st'` with `|U'| ≤ ε₄ * |U|`) strictly contracts corruptions: `|F'| ≤ (1 - ε₃) * |F|`. -/
theorem lemma18_deepFlip_contraction {n m c d d0 : Nat} {α δ : ℚ}
    (G : RegBipartiteExpander n m c d α δ) (C0 : LinearInnerCode d d0)
    (hδd0 : 3 < δ * (d0 : ℚ)) {y : BinVec n} (hy : TannerCode G.toRegBipartiteGraph C0 y)
    {st st' : DecodeState n m} (hst : ValidState G.toRegBipartiteGraph C0 st)
    (hF : ((corruptSet st.1 y).card : ℚ) ≤ cossGamma c d0 α δ * (n : ℚ))
    {ms : List Nat} (hms : ∀ mVal ∈ ms, 1 ≤ mVal)
    (hres : (deepFlipActive G.toRegBipartiteGraph C0 (cossT δ) (cossEps3 c δ)
      (cossGamma c d0 α δ) st ms).1 = some st')
    (hU' : (st'.2.card : ℚ) ≤ cossEps4 c d0 δ * (st.2.card : ℚ)) :
    ((corruptSet st'.1 y).card : ℚ) ≤ (1 - cossEps3 c δ) * ((corruptSet st.1 y).card : ℚ) := by
  rcases cossT_lt_d0 G.hδ_pos G.hδ_le hδd0 with ⟨_, _, hd0_4, _⟩
  rcases cossGamma_bounds G.hc G.hα_pos G.hδ_pos G.hδ_le hδd0 with ⟨_, _, _, hγ_safe⟩
  have hF0_safe :
      ((corruptSet st.1 y).card : ℚ) ≤
        α * (n : ℚ) / (1 + (c : ℚ) / ((d0 - cossT δ : Nat) : ℚ)) := by
    have hmul := mul_le_mul_of_nonneg_right hγ_safe (Nat.cast_nonneg (α := ℚ) n)
    have hEq : α / (1 + (c : ℚ) / ((d0 - cossT δ : Nat) : ℚ)) * (n : ℚ) =
        α * (n : ℚ) / (1 + (c : ℚ) / ((d0 - cossT δ : Nat) : ℚ)) := by ring
    linarith
  have hF'_safe := deepFlipAux_stays_below_alpha G C0 hδd0 hy ms 0 st st' hst hms hF0_safe hres
  have hB_ge1 : (1 : ℚ) ≤ 1 + (c : ℚ) / ((d0 - cossT δ : Nat) : ℚ) := by
    have : (0 : ℚ) ≤ (c : ℚ) / ((d0 - cossT δ : Nat) : ℚ) := by positivity
    linarith
  have hF'_le_α : ((corruptSet st'.1 y).card : ℚ) ≤ α * (n : ℚ) := by
    have hαn_nn : (0 : ℚ) ≤ α * (n : ℚ) := mul_nonneg (le_of_lt G.hα_pos) (Nat.cast_nonneg n)
    have hdiv_le : α * (n : ℚ) / (1 + (c : ℚ) / ((d0 - cossT δ : Nat) : ℚ)) ≤ α * (n : ℚ) :=
      div_le_self hαn_nn hB_ge1
    exact le_trans hF'_safe hdiv_le
  have hst'_valid := deepFlipAux_valid G.toRegBipartiteGraph C0 (cossT δ) (cossEps3 c δ)
    (cossGamma c d0 α δ) ms 0 st st' hst hres
  have hU'_lb :
      ((δ * (d0 : ℚ) - 1) / ((d0 - 1 : Nat) : ℚ)) * (c : ℚ) * ((corruptSet st'.1 y).card : ℚ) ≤
        (st'.2.card : ℚ) := by
    rw [hst'_valid]
    exact card_unsatChecks_ge G C0 (by omega) hy hF'_le_α
  have hU0_ub : (st.2.card : ℚ) ≤ (c : ℚ) * ((corruptSet st.1 y).card : ℚ) := by
    rw [hst]
    exact_mod_cast card_unsatChecks_le G.toRegBipartiteGraph C0 hy
  rcases coss_params_bounds G.hc G.hδ_pos G.hδ_le hδd0 with ⟨_, _, _, ⟨he4_pos, _⟩⟩
  have hchain :
      ((δ * (d0 : ℚ) - 1) / ((d0 - 1 : Nat) : ℚ)) * (c : ℚ) * ((corruptSet st'.1 y).card : ℚ) ≤
        cossEps4 c d0 δ * ((c : ℚ) * ((corruptSet st.1 y).card : ℚ)) := by
    have hmul := mul_le_mul_of_nonneg_left hU0_ub (le_of_lt he4_pos)
    linarith
  unfold cossEps4 at hchain
  have hcoef_pos : (0 : ℚ) < ((δ * (d0 : ℚ) - 1) / ((d0 - 1 : Nat) : ℚ)) * (c : ℚ) := by
    have hd01_pos : (0 : ℚ) < ((d0 - 1 : Nat) : ℚ) := Nat.cast_pos.mpr (by omega)
    have hc_pos : (0 : ℚ) < (c : ℚ) := Nat.cast_pos.mpr G.hc
    exact mul_pos (div_pos (by linarith) hd01_pos) hc_pos
  have hrewrite :
      ((δ * (d0 : ℚ) - 1) / ((d0 - 1 : Nat) : ℚ)) * (1 - cossEps3 c δ) *
          ((c : ℚ) * ((corruptSet st.1 y).card : ℚ)) =
        (((δ * (d0 : ℚ) - 1) / ((d0 - 1 : Nat) : ℚ)) * (c : ℚ)) *
          ((1 - cossEps3 c δ) * ((corruptSet st.1 y).card : ℚ)) := by ring
  rw [hrewrite] at hchain
  exact le_of_mul_le_mul_left hchain hcoef_pos

/-- Complete computable enumeration of all `c ^ s` schedules in `{1, …, c}^s`. -/
def allSchedules (c : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | s + 1 =>
      (List.range c).flatMap fun i =>
        (allSchedules c s).map fun rest => (i + 1) :: rest

/-- `allSchedules c s` has exact length `c ^ s`. -/
theorem allSchedules_length (c : Nat) : ∀ s : Nat, (allSchedules c s).length = c ^ s
  | 0 => rfl
  | s + 1 => by
      simp only [allSchedules, List.length_flatMap, List.length_map, allSchedules_length c s]
      rw [List.map_const', List.sum_replicate, smul_eq_mul, List.length_range, pow_succ']

/-- Every schedule in `allSchedules c s` has length `s` and entries in `[1, c]`. -/
theorem allSchedules_mem_spec (c : Nat) :
    ∀ (s : Nat) {ms : List Nat}, ms ∈ allSchedules c s →
      ms.length = s ∧ ∀ mVal ∈ ms, mVal ∈ Finset.Icc 1 c
  | 0, ms, h => by
      simp only [allSchedules, List.mem_singleton] at h
      subst h
      exact ⟨rfl, by simp⟩
  | s + 1, ms, h => by
      simp only [allSchedules, List.mem_flatMap, List.mem_range, List.mem_map] at h
      rcases h with ⟨i, hi, rest, hrest, rfl⟩
      rcases allSchedules_mem_spec c s hrest with ⟨hlen, hmem⟩
      refine ⟨by simp [hlen], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Finset.mem_Icc.mpr ⟨Nat.succ_pos i, hi⟩
      · exact hmem x hx'

/-- Completeness of `allSchedules c s`: every schedule of length `s` with entries in `[1, c]`
appears in `allSchedules c s`. -/
theorem mem_allSchedules (c : Nat) :
    ∀ (s : Nat) {ms : List Nat}, ms.length = s → (∀ mVal ∈ ms, mVal ∈ Finset.Icc 1 c) →
      ms ∈ allSchedules c s
  | 0, [], _, _ => by simp [allSchedules]
  | 0, _ :: _, hlen, _ => by simp at hlen
  | s + 1, [], hlen, _ => by simp at hlen
  | s + 1, mVal :: rest, hlen, hmem => by
      simp only [allSchedules, List.mem_flatMap, List.mem_range, List.mem_map]
      have hm := Finset.mem_Icc.mp (hmem mVal (List.mem_cons_self ..))
      refine ⟨mVal - 1, by omega, rest,
        mem_allSchedules c s (by simp at hlen; exact hlen)
          (fun x hx => hmem x (List.mem_cons_of_mem _ hx)), ?_⟩
      have : mVal - 1 + 1 = mVal := by omega
      simp [this]

/-- Recursive loop over a candidate schedule list for `HardSearch` (`Algorithm 4`), terminating
early at the first acceptable branch while accumulating differential operations. -/
def hardSearchAux {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d) (C0 : LinearInnerCode d d0)
    (t : Nat) (eps3 eps4 gamma : ℚ) (st : DecodeState n m) :
    List (List Nat) → DecodeState n m × Nat
  | [] => (st, 0)
  | ms :: rest =>
      let r := deepFlipActive G C0 t eps3 gamma st ms
      match r.1 with
      | some st' =>
          if (st'.2.card : ℚ) ≤ eps4 * (st.2.card : ℚ) then
            (st', r.2)
          else
            let next := hardSearchAux G C0 t eps3 eps4 gamma st rest
            (next.1, r.2 + next.2)
      | none =>
          let next := hardSearchAux G C0 t eps3 eps4 gamma st rest
          (next.1, r.2 + next.2)

/-- **`Algorithm 4` (`hardSearchActive`):** active-`U` differential `HardSearch` over all
`c ^ s₀` schedules in `[1, c]^{s₀}`. -/
def hardSearchActive {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (α δ : ℚ) (st : DecodeState n m) : DecodeState n m × Nat :=
  hardSearchAux G C0 (cossT δ) (cossEps3 c δ) (cossEps4 c d0 δ) (cossGamma c d0 α δ)
    st (allSchedules c (cossS0 c d0 δ))

/-- Correctness invariant of `hardSearchAux`: whenever the list contains at least one acceptable
schedule, `hardSearchAux` finds a valid state `st'` produced by some schedule in the list with
`|U'| ≤ ε₄ * |U|`. -/
theorem hardSearchAux_finds_acceptable {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (t : Nat) (eps3 eps4 gamma : ℚ) (st : DecodeState n m) :
    ∀ (scheds : List (List Nat)),
      (∃ ms ∈ scheds, ∃ st' : DecodeState n m,
        (deepFlipActive G C0 t eps3 gamma st ms).1 = some st' ∧
        (st'.2.card : ℚ) ≤ eps4 * (st.2.card : ℚ)) →
      ∃ ms ∈ scheds,
        (deepFlipActive G C0 t eps3 gamma st ms).1 =
          some (hardSearchAux G C0 t eps3 eps4 gamma st scheds).1 ∧
        (((hardSearchAux G C0 t eps3 eps4 gamma st scheds).1).2.card : ℚ) ≤
          eps4 * (st.2.card : ℚ)
  | [], ⟨_, hmem, _⟩ => by cases hmem
  | ms :: rest, ⟨ms₀, hmem₀, st₀, hres₀, hU₀⟩ => by
      unfold hardSearchAux
      dsimp only
      cases hr : (deepFlipActive G C0 t eps3 gamma st ms).1 with
      | none =>
          have hne : ms₀ ≠ ms := by
            rintro rfl
            rw [hr] at hres₀
            cases hres₀
          have hmem_rest : ms₀ ∈ rest := by
            rcases List.mem_cons.mp hmem₀ with rfl | h'
            · exact absurd rfl hne
            · exact h'
          obtain ⟨ms', hms', hres', hU'⟩ :=
            hardSearchAux_finds_acceptable G C0 t eps3 eps4 gamma st rest ⟨ms₀, hmem_rest, st₀, hres₀, hU₀⟩
          exact ⟨ms', List.mem_cons_of_mem _ hms', hres', hU'⟩
      | some st' =>
          dsimp only
          by_cases hgood : (st'.2.card : ℚ) ≤ eps4 * (st.2.card : ℚ)
          · rw [ite_eq_left_iff.mpr (fun h => absurd hgood h)]
            exact ⟨ms, List.mem_cons_self .., hr, hgood⟩
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hgood)]
            have hne : ms₀ ≠ ms := by
              rintro rfl
              rw [hr, Option.some.injEq] at hres₀
              exact hgood (hres₀ ▸ hU₀)
            have hmem_rest : ms₀ ∈ rest := by
              rcases List.mem_cons.mp hmem₀ with rfl | h'
              · exact absurd rfl hne
              · exact h'
            obtain ⟨ms', hms', hres', hU'⟩ :=
              hardSearchAux_finds_acceptable G C0 t eps3 eps4 gamma st rest ⟨ms₀, hmem_rest, st₀, hres₀, hU₀⟩
            exact ⟨ms', List.mem_cons_of_mem _ hms', hres', hU'⟩

/-- **`Lemma 11(i)` (`lemma11_hardSearch_contraction`, `COSS '24` Section 3.1):**
Whenever `δ d0 > 3` and `|F| ≤ γ n`, `hardSearchActive` returns a valid state `st'` with
`|F'| ≤ (1 - ε₃) * |F|`. -/
theorem lemma11_hardSearch_contraction {n m c d d0 : Nat} {α δ : ℚ}
    (G : RegBipartiteExpander n m c d α δ) (C0 : LinearInnerCode d d0)
    (hδd0 : 3 < δ * (d0 : ℚ)) {y : BinVec n} (hy : TannerCode G.toRegBipartiteGraph C0 y)
    {st : DecodeState n m} (hst : ValidState G.toRegBipartiteGraph C0 st)
    (hF : ((corruptSet st.1 y).card : ℚ) ≤ cossGamma c d0 α δ * (n : ℚ)) :
    ValidState G.toRegBipartiteGraph C0 (hardSearchActive G.toRegBipartiteGraph C0 α δ st).1 ∧
    ((corruptSet (hardSearchActive G.toRegBipartiteGraph C0 α δ st).1.1 y).card : ℚ) ≤
      (1 - cossEps3 c δ) * ((corruptSet st.1 y).card : ℚ) := by
  obtain ⟨ms₀, hlen₀, hms₀, st₀, hres₀, hU₀⟩ :=
    claim22_acceptable_nonempty G C0 hδd0 hy hst hF le_rfl
  have hmem₀ := mem_allSchedules c (cossS0 c d0 δ) hlen₀ hms₀
  obtain ⟨ms, hms_in, hres, hU'⟩ :=
    hardSearchAux_finds_acceptable G.toRegBipartiteGraph C0 (cossT δ) (cossEps3 c δ)
      (cossEps4 c d0 δ) (cossGamma c d0 α δ) st (allSchedules c (cossS0 c d0 δ))
      ⟨ms₀, hmem₀, st₀, hres₀, hU₀⟩
  have hms_spec := allSchedules_mem_spec c (cossS0 c d0 δ) hms_in
  have hms_ge1 : ∀ mVal ∈ ms, 1 ≤ mVal := fun mVal hm => (Finset.mem_Icc.mp (hms_spec.2 mVal hm)).1
  have hvalid' := deepFlipAux_valid G.toRegBipartiteGraph C0 (cossT δ) (cossEps3 c δ)
    (cossGamma c d0 α δ) ms 0 st _ hst hres
  have hcon := lemma18_deepFlip_contraction G C0 hδd0 hy hst hF hms_ge1 hres hU'
  exact ⟨hvalid', hcon⟩

/-- Constant multiplier `C_hs` for `HardSearch` differential operations (independent of `n`). -/
def hardSearchOpsConst (c d0 : Nat) (δ : ℚ) : ℚ :=
  let s0 := cossS0 c d0 δ
  ((c ^ s0 * (2 * (3 + c) * c) : Nat) : ℚ) * (s0 : ℚ) *
    (1 + (c : ℚ) / ((d0 - cossT δ : Nat) : ℚ)) ^ s0

/-- `hardSearchOpsConst ≥ 0`. -/
theorem hardSearchOpsConst_nonneg (c d0 : Nat) (δ : ℚ) :
    0 ≤ hardSearchOpsConst c d0 δ := by
  unfold hardSearchOpsConst
  dsimp only
  positivity

/-- Helper bound for `hardSearchAux` total operations over any schedule list of length-`s0`
schedules in `[1, c]^{s0}`. -/
private theorem hardSearchAux_ops_le {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) {t : Nat} (ht : 2 * t < d0) (eps3 eps4 gamma : ℚ)
    {y : BinVec n} (hy : TannerCode G C0 y) {st : DecodeState n m} (hst : ValidState G C0 st)
    (s0 : Nat) :
    ∀ (scheds : List (List Nat)),
      (∀ ms ∈ scheds, ms.length = s0 ∧ ∀ mVal ∈ ms, 1 ≤ mVal) →
      ((hardSearchAux G C0 t eps3 eps4 gamma st scheds).2 : ℚ) ≤
        (scheds.length : ℚ) * (((2 * (3 + c) * c : Nat) : ℚ) * (s0 : ℚ) *
          (1 + (c : ℚ) / ((d0 - t : Nat) : ℚ)) ^ s0 * ((corruptSet st.1 y).card : ℚ))
  | [], _ => by simp [hardSearchAux]
  | ms :: rest, hscheds => by
      have hms := hscheds ms (List.mem_cons_self ..)
      have hrest := fun ms' h => hscheds ms' (List.mem_cons_of_mem _ h)
      have h1 := lemma19_deepFlip_ops G C0 ht eps3 gamma hy hst hms.2
      rw [hms.1] at h1
      have ih := hardSearchAux_ops_le G C0 ht eps3 eps4 gamma hy hst s0 rest hrest
      have hunit_nn :
          0 ≤ ((2 * (3 + c) * c : Nat) : ℚ) * (s0 : ℚ) *
            (1 + (c : ℚ) / ((d0 - t : Nat) : ℚ)) ^ s0 * ((corruptSet st.1 y).card : ℚ) := by
        positivity
      unfold hardSearchAux
      dsimp only
      cases hr : (deepFlipActive G C0 t eps3 gamma st ms).1 with
      | none =>
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith
      | some st' =>
          dsimp only
          split_ifs with hgood
          · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
            nlinarith [Nat.cast_nonneg (α := ℚ) rest.length]
          · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
            linarith

/-- **`Lemma 12(i)` (`lemma12_hardSearch_ops`, `COSS '24` Section 3.1):**
From any valid differential state `st` (no expansion needed!), `hardSearchActive` executes at most
`hardSearchOpsConst c d0 δ * |F|` differential operations (so with one-time `m`-check init,
`O_{c,d,d0,δ}(n + |F|)`). -/
theorem lemma12_hardSearch_ops {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) {δ : ℚ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hδd0 : 3 < δ * (d0 : ℚ)) (α : ℚ)
    {y : BinVec n} (hy : TannerCode G C0 y) {st : DecodeState n m} (hst : ValidState G C0 st) :
    ((hardSearchActive G C0 α δ st).2 : ℚ) ≤
      hardSearchOpsConst c d0 δ * ((corruptSet st.1 y).card : ℚ) := by
  rcases cossT_lt_d0 hδ_pos hδ_le hδd0 with ⟨_, h2t, _, _⟩
  unfold hardSearchActive
  have hspec : ∀ ms ∈ allSchedules c (cossS0 c d0 δ),
      ms.length = cossS0 c d0 δ ∧ ∀ mVal ∈ ms, 1 ≤ mVal := by
    intro ms hms
    have h := allSchedules_mem_spec c (cossS0 c d0 δ) hms
    exact ⟨h.1, fun mVal hm => (Finset.mem_Icc.mp (h.2 mVal hm)).1⟩
  have hle := hardSearchAux_ops_le G C0 h2t (cossEps3 c δ) (cossEps4 c d0 δ)
    (cossGamma c d0 α δ) hy hst (cossS0 c d0 δ) (allSchedules c (cossS0 c d0 δ)) hspec
  rw [allSchedules_length] at hle
  unfold hardSearchOpsConst
  dsimp only
  push_cast at hle ⊢
  linarith

/-- Single local check repair used in Steps 11–13 of `MainDecode`: if `innerDecode C0 ((d0 - 1)/2)`
succeeds on `u`, overwrites `x` at the `d` neighbors of `u` with the decoded codeword `w`. -/
def repairCheck {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d) (C0 : LinearInnerCode d d0)
    (x : BinVec n) (u : Fin m) : BinVec n :=
  match innerDecode C0 ((d0 - 1) / 2) (restrictCheck G x u) with
  | none => x
  | some w =>
      fun v =>
        match (List.finRange d).find? (fun j => decide (G.checkNbr u j = v)) with
        | none => x v
        | some j => w j

/-- Whenever `|corruptSet x y| ≤ (d0 - 1) / 2`, `repairCheck G C0 x u` fixes every neighbor of `u`
to `y` and never introduces any new corruption. -/
theorem repairCheck_spec {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) {x y : BinVec n} (hy : TannerCode G C0 y)
    (hF : (corruptSet x y).card ≤ (d0 - 1) / 2) (u : Fin m) :
    corruptSet (repairCheck G C0 x u) y ⊆ corruptSet x y ∧
      ∀ j : Fin d, repairCheck G C0 x u (G.checkNbr u j) = y (G.checkNbr u j) := by
  have hr : 2 * ((d0 - 1) / 2) < d0 := by
    have := C0.hd0_pos; omega
  have hdist : hammingDist (restrictCheck G y u) (restrictCheck G x u) ≤ (d0 - 1) / 2 := by
    rw [hammingDist_comm, hammingDist_restrictCheck_eq_degIn, G.degIn_eq_card_inter]
    exact le_trans (Finset.card_le_card Finset.inter_subset_right) hF
  have hdec := innerDecode_eq_some_of_dist_le C0 hr (hy u) hdist
  have hpt : ∀ v : Fin n,
      repairCheck G C0 x u v =
        if ∃ j : Fin d, G.checkNbr u j = v then y v else x v := by
    intro v
    unfold repairCheck
    rw [hdec]
    dsimp only
    cases hf : (List.finRange d).find? (fun j => decide (G.checkNbr u j = v)) with
    | none =>
        have hno : ¬∃ j : Fin d, G.checkNbr u j = v := by
          rintro ⟨j, hj⟩
          have hfalse := List.find?_eq_none.mp hf j (List.mem_finRange j)
          simp [hj] at hfalse
        simp [hno]
    | some j =>
        have hj : G.checkNbr u j = v := by
          have := List.find?_some hf; simpa using this
        have hex : ∃ j : Fin d, G.checkNbr u j = v := ⟨j, hj⟩
        simp [hex, restrictCheck, hj]
  constructor
  · intro v hv
    simp only [corruptSet, Finset.mem_filter, Finset.mem_univ, true_and, hpt] at hv ⊢
    split_ifs at hv with hex
    · exact absurd rfl hv
    · exact hv
  · intro j
    rw [hpt]
    simp only [exists_apply_eq_apply, ↓reduceIte]

/-- Active-`U` final cleanup fold (`Steps 11–13` of `Algorithm 1`) over a list of checks `us`. -/
def finalCleanupFold {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d) (C0 : LinearInnerCode d d0) :
    List (Fin m) → BinVec n → BinVec n
  | [], x => x
  | u :: rest, x => finalCleanupFold G C0 rest (repairCheck G C0 x u)

/-- Soundness of `finalCleanupFold`: preserves `corruptSet ⊆` and corrects all neighbors of every
check in `us`. -/
theorem finalCleanupFold_spec {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) {y : BinVec n} (hy : TannerCode G C0 y) :
    ∀ (us : List (Fin m)) (x : BinVec n),
      (corruptSet x y).card ≤ (d0 - 1) / 2 →
      corruptSet (finalCleanupFold G C0 us x) y ⊆ corruptSet x y ∧
        ∀ u ∈ us, ∀ j : Fin d, finalCleanupFold G C0 us x (G.checkNbr u j) = y (G.checkNbr u j)
  | [], x, _ => ⟨Finset.Subset.refl _, by simp [finalCleanupFold]⟩
  | u :: rest, x, hF => by
      rcases repairCheck_spec G C0 hy hF u with ⟨hsub1, hfix1⟩
      have hF1 : (corruptSet (repairCheck G C0 x u) y).card ≤ (d0 - 1) / 2 :=
        le_trans (Finset.card_le_card hsub1) hF
      rcases finalCleanupFold_spec G C0 hy rest (repairCheck G C0 x u) hF1 with ⟨hsub2, hfix2⟩
      refine ⟨Finset.Subset.trans hsub2 hsub1, fun u' hu' j => ?_⟩
      rcases List.mem_cons.mp hu' with hEq | hmem
      · subst hEq
        by_contra hne
        have hv : G.checkNbr u' j ∈ corruptSet (finalCleanupFold G C0 rest (repairCheck G C0 x u')) y :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        have hv1 := hsub2 hv
        exact (Finset.mem_filter.mp hv1).2 (hfix1 j)
      · exact hfix2 u' hmem j

/-- Computable list of checks in `U` (using `List.finRange m` filter — `0` `Classical.choice`!). -/
def unsatList {m : Nat} (U : Finset (Fin m)) : List (Fin m) :=
  (List.finRange m).filter (fun u => decide (u ∈ U))

/-- Length of `unsatList U` equals `U.card`. -/
theorem unsatList_length {m : Nat} (U : Finset (Fin m)) : (unsatList U).length = U.card := by
  unfold unsatList
  have hnd : ((List.finRange m).filter (fun u => decide (u ∈ U))).Nodup :=
    (List.nodup_finRange m).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext u
  simp [List.mem_finRange]

/-- Active-`U` final cleanup (`Steps 11–13` of `Algorithm 1`) returning `(x_final, ops)`. -/
def finalCleanupActive {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (st : DecodeState n m) : BinVec n × Nat :=
  (finalCleanupFold G C0 (unsatList st.2) st.1, (1 + d) * st.2.card)

/-- Correctness of `finalCleanupActive`: when `c > 0`, `ValidState`, and `|F| ≤ (d0 - 1) / 2`,
`finalCleanupActive` recovers `y` identically! -/
theorem finalCleanupActive_eq {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (hc : 0 < c) {y : BinVec n} (hy : TannerCode G C0 y)
    {st : DecodeState n m} (hst : ValidState G C0 st)
    (hF : (corruptSet st.1 y).card ≤ (d0 - 1) / 2) :
    (finalCleanupActive G C0 st).1 = y := by
  rcases finalCleanupFold_spec G C0 hy (unsatList st.2) st.1 hF with ⟨hsub, hfix⟩
  funext v
  by_contra hne
  have hv_final : v ∈ corruptSet (finalCleanupFold G C0 (unsatList st.2) st.1) y :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩
  have hv_init := hsub hv_final
  set u := G.varNbr v ⟨0, hc⟩
  obtain ⟨j, hj⟩ := (G.adj_iff v u).mpr ⟨⟨0, hc⟩, rfl⟩
  have hdeg_pos : 1 ≤ G.degIn (corruptSet st.1 y) u :=
    Nat.succ_le_iff.mpr ((G.mem_nbrs_iff_degIn_pos (corruptSet st.1 y) u).mp
      ((G.mem_nbrs_iff (corruptSet st.1 y) u).mpr ⟨j, hj ▸ hv_init⟩))
  have hdeg_le : G.degIn (corruptSet st.1 y) u ≤ d0 - 1 := by
    rw [G.degIn_eq_card_inter]
    have h1 := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.checkNbrs u) (s₂ := corruptSet st.1 y))
    omega
  have hu_unsat : u ∈ st.2 := by
    rw [hst]
    exact nbrsLe_subset_unsatChecks G C0 hy
      (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hdeg_pos, hdeg_le⟩)
  have hu_mem : u ∈ unsatList st.2 := by
    simp [unsatList, List.mem_finRange, hu_unsat]
  have hfixed := hfix u hu_mem j
  rw [hj] at hfixed
  exact hne hfixed

/-- Outer `HardSearch` loop of `MainDecode` (`Steps 2–10` of `Algorithm 1`), stopping early when
`U = ∅` and accumulating differential operations. -/
def mainDecodeLoop {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d) (C0 : LinearInnerCode d d0)
    (α δ : ℚ) : Nat → DecodeState n m → DecodeState n m × Nat
  | 0, st => (st, 0)
  | r + 1, st =>
      if st.2 = ∅ then (st, 0)
      else
        let res := hardSearchActive G C0 α δ st
        let rest := mainDecodeLoop G C0 α δ r res.1
        (rest.1, res.2 + rest.2)

/-- **`Algorithm 1` (`mainDecodeActive`):** full deterministic linear-time decoder returning
`(x_out, total_ops)` with one-time `m`-check initialization `U₀`, `ℓ = cossEll` active-`U`
`HardSearch` rounds, and active-`U` final cleanup. -/
def mainDecodeActive {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (α δ : ℚ) (x : BinVec n) : BinVec n × Nat :=
  let st0 := initDecodeState G C0 x
  let loopRes := mainDecodeLoop G C0 α δ (cossEll n c d0 α δ) st0
  let cleanRes := finalCleanupActive G C0 loopRes.1
  (cleanRes.1, m + loopRes.2 + cleanRes.2)

/-- Combined contraction and geometric-sum operation invariant for `mainDecodeLoop`
(`Lemma 11(ii)` + `Lemma 12(ii)`). -/
theorem mainDecodeLoop_spec {n m c d d0 : Nat} {α δ : ℚ}
    (G : RegBipartiteExpander n m c d α δ) (C0 : LinearInnerCode d d0)
    (hδd0 : 3 < δ * (d0 : ℚ)) {y : BinVec n} (hy : TannerCode G.toRegBipartiteGraph C0 y) :
    ∀ (r : Nat) (st : DecodeState n m),
      ValidState G.toRegBipartiteGraph C0 st →
      ((corruptSet st.1 y).card : ℚ) ≤ cossGamma c d0 α δ * (n : ℚ) →
      let res := mainDecodeLoop G.toRegBipartiteGraph C0 α δ r st
      ValidState G.toRegBipartiteGraph C0 res.1 ∧
      (res.1.2 = ∅ ∨ ((corruptSet res.1.1 y).card : ℚ) ≤
        (1 - cossEps3 c δ) ^ r * ((corruptSet st.1 y).card : ℚ)) ∧
      ((corruptSet res.1.1 y).card : ℚ) ≤ ((corruptSet st.1 y).card : ℚ) ∧
      (res.2 : ℚ) ≤
        hardSearchOpsConst c d0 δ * (∑ i ∈ Finset.range r, (1 - cossEps3 c δ) ^ i) *
          ((corruptSet st.1 y).card : ℚ)
  | 0, st, hst, _ => by
      simp [mainDecodeLoop, hst]
  | r + 1, st, hst, hF => by
      rcases coss_params_bounds G.hc G.hδ_pos G.hδ_le hδd0 with ⟨_, _, ⟨he3_pos, he3_lt⟩, _⟩
      have hr_nn : 0 ≤ 1 - cossEps3 c δ := by linarith
      have hr_le1 : 1 - cossEps3 c δ ≤ 1 := by linarith
      unfold mainDecodeLoop
      dsimp only
      by_cases hU0 : st.2 = ∅
      · rw [ite_eq_left_iff.mpr (fun h => absurd hU0 h)]
        refine ⟨hst, Or.inl hU0, le_rfl, ?_⟩
        simp only [Nat.cast_zero]
        have hC_nn := hardSearchOpsConst_nonneg c d0 δ
        have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (r + 1), (1 - cossEps3 c δ) ^ i :=
          Finset.sum_nonneg fun i _ => pow_nonneg hr_nn i
        have hF_nn : (0 : ℚ) ≤ ((corruptSet st.1 y).card : ℚ) := Nat.cast_nonneg _
        positivity
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hU0)]
        set hsRes := hardSearchActive G.toRegBipartiteGraph C0 α δ st
        rcases lemma11_hardSearch_contraction G C0 hδd0 hy hst hF with ⟨hst1, hF1_con⟩
        have hF1_le_F : ((corruptSet hsRes.1.1 y).card : ℚ) ≤ ((corruptSet st.1 y).card : ℚ) := by
          have hF_nn : (0 : ℚ) ≤ ((corruptSet st.1 y).card : ℚ) := Nat.cast_nonneg _
          nlinarith
        have hF1_γ : ((corruptSet hsRes.1.1 y).card : ℚ) ≤ cossGamma c d0 α δ * (n : ℚ) :=
          le_trans hF1_le_F hF
        have hops1 := lemma12_hardSearch_ops G.toRegBipartiteGraph C0 G.hδ_pos G.hδ_le hδd0 α hy hst
        have ih := mainDecodeLoop_spec G C0 hδd0 hy r hsRes.1 hst1 hF1_γ
        rcases ih with ⟨hvalid_end, hor_end, hmono_end, hops_rest⟩
        refine ⟨hvalid_end, ?_, le_trans hmono_end hF1_le_F, ?_⟩
        · rcases hor_end with hempty | hdec
          · exact Or.inl hempty
          · right
            rw [pow_succ']
            have hmul := mul_le_mul_of_nonneg_left hF1_con (pow_nonneg hr_nn r)
            nlinarith
        · have hC_nn := hardSearchOpsConst_nonneg c d0 δ
          have hsum_nn : 0 ≤ ∑ i ∈ Finset.range r, (1 - cossEps3 c δ) ^ i :=
            Finset.sum_nonneg fun i _ => pow_nonneg hr_nn i
          have hscale :
              hardSearchOpsConst c d0 δ * (∑ i ∈ Finset.range r, (1 - cossEps3 c δ) ^ i) *
                  ((corruptSet hsRes.1.1 y).card : ℚ) ≤
                hardSearchOpsConst c d0 δ * (∑ i ∈ Finset.range r, (1 - cossEps3 c δ) ^ i) *
                  ((1 - cossEps3 c δ) * ((corruptSet st.1 y).card : ℚ)) :=
            mul_le_mul_of_nonneg_left hF1_con (mul_nonneg hC_nn hsum_nn)
          have hsum_shift :
              ∑ i ∈ Finset.range (r + 1), (1 - cossEps3 c δ) ^ i =
                1 + (1 - cossEps3 c δ) * ∑ i ∈ Finset.range r, (1 - cossEps3 c δ) ^ i := by
            rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum, add_comm]
            congr 1
            refine Finset.sum_congr rfl fun i _ => pow_succ' _ i
          rw [hsum_shift]
          push_cast
          linarith

/-- Explicit constant `C_det` independent of `n` bounding `mainDecodeActive` operations by
`C_det * n`. -/
def mainDecodeOpsConst (c d d0 : Nat) (α δ : ℚ) : ℚ :=
  (c : ℚ) + hardSearchOpsConst c d0 δ * cossGamma c d0 α δ / cossEps3 c δ +
    ((1 + d : Nat) : ℚ) * (c : ℚ) * cossGamma c d0 α δ

/-- **`Theorem 3` / `Theorem 9` (`coSS24_theorem3_deterministic_decode`, `COSS '24` Sections 1 & 3):**
For every `(c, d, α, δ)`-bipartite expander `G` and binary `[d, k0, d0]`-linear inner code `C₀`
with **`δ * d0 > 3`**, whenever `y ∈ T(G, C₀)` and `d_H(x, y) ≤ γ n`
(`γ = 2 α / (d0 (1 + c δ / 2))`), `mainDecodeActive` deterministically recovers **`y` exactly**
in **`≤ mainDecodeOpsConst c d d0 α δ * n = O_{c,d,d0,α,δ}(n)`** differential operations. -/
theorem coSS24_theorem3_deterministic_decode {n m c d d0 : Nat} {α δ : ℚ}
    (G : RegBipartiteExpander n m c d α δ) (C0 : LinearInnerCode d d0)
    (hδd0 : 3 < δ * (d0 : ℚ)) {x y : BinVec n} (hy : TannerCode G.toRegBipartiteGraph C0 y)
    (hF : (hammingDist x y : ℚ) ≤ cossGamma c d0 α δ * (n : ℚ)) :
    (mainDecodeActive G.toRegBipartiteGraph C0 α δ x).1 = y ∧
    ((mainDecodeActive G.toRegBipartiteGraph C0 α δ x).2 : ℚ) ≤
      mainDecodeOpsConst c d d0 α δ * (n : ℚ) := by
  rcases coss_params_bounds G.hc G.hδ_pos G.hδ_le hδd0 with ⟨_, _, ⟨he3_pos, he3_lt⟩, _⟩
  rcases cossGamma_bounds G.hc G.hα_pos G.hδ_pos G.hδ_le hδd0 with ⟨hγ_pos, hγ_lt_α, _, _⟩
  set st0 := initDecodeState G.toRegBipartiteGraph C0 x
  set loopRes := mainDecodeLoop G.toRegBipartiteGraph C0 α δ (cossEll n c d0 α δ) st0
  have hloop := mainDecodeLoop_spec G C0 hδd0 hy (cossEll n c d0 α δ) st0
    (initDecodeState_valid G.toRegBipartiteGraph C0 x) hF
  rcases hloop with ⟨hvalid_end, hor_end, hmono_end, hops_loop⟩
  have hF_end_le_half : (corruptSet loopRes.1.1 y).card ≤ (d0 - 1) / 2 := by
    rcases hor_end with hempty | hdec
    · have hcw : TannerCode G.toRegBipartiteGraph C0 loopRes.1.1 :=
        (unsatChecks_eq_empty_iff _ _ _).mp (hvalid_end.symm.trans hempty)
      have hdist_α : (hammingDist loopRes.1.1 y : ℚ) ≤ α * (n : ℚ) := by
        have h1 : (hammingDist loopRes.1.1 y : ℚ) ≤ cossGamma c d0 α δ * (n : ℚ) :=
          le_trans hmono_end hF
        have h2 : cossGamma c d0 α δ * (n : ℚ) ≤ α * (n : ℚ) :=
          mul_le_mul_of_nonneg_right (le_of_lt hγ_lt_α) (Nat.cast_nonneg n)
        linarith
      have heq := tannerCode_eq_of_dist_le_alpha G C0 (by linarith) hcw hy hdist_α
      rw [heq]
      simp [corruptSet]
    · have hpow_le := pow_one_sub_eps3_cossEll_mul_le (n := n) G.hc G.hα_pos G.hδ_pos G.hδ_le hδd0
      have hmul := mul_le_mul_of_nonneg_left hF
        (pow_nonneg (by linarith : (0 : ℚ) ≤ 1 - cossEps3 c δ) (cossEll n c d0 α δ))
      have hq : ((corruptSet loopRes.1.1 y).card : ℚ) ≤ (((d0 - 1) / 2 : Nat) : ℚ) :=
        le_trans hdec (le_trans hmul hpow_le)
      exact_mod_cast hq
  constructor
  · exact finalCleanupActive_eq G.toRegBipartiteGraph C0 G.hc hy hvalid_end hF_end_le_half
  · unfold mainDecodeActive finalCleanupActive
    dsimp only
    -- Bound m ≤ c * n, loopRes.2 ≤ C_hs * (1/ε₃) * γ * n, and cleanup ≤ (1+d) * c * γ * n
    have hm_le_cn : (m : ℚ) ≤ (c : ℚ) * (n : ℚ) := by
      have hedge := G.toRegBipartiteGraph.reg_edge_count
      have hd1 : 1 ≤ d := G.hd
      have hm_nat : m ≤ c * n := by
        calc
          m = 1 * m := (Nat.one_mul m).symm
          _ ≤ d * m := Nat.mul_le_mul_right m hd1
          _ = c * n := hedge.symm
      exact_mod_cast hm_nat
    have hgeom := geom_sum_one_sub_le he3_pos he3_lt (cossEll n c d0 α δ)
    have hloop_bound : (loopRes.2 : ℚ) ≤
        hardSearchOpsConst c d0 δ * cossGamma c d0 α δ / cossEps3 c δ * (n : ℚ) := by
      have hC_nn := hardSearchOpsConst_nonneg c d0 δ
      have hsum_le :
          hardSearchOpsConst c d0 δ * (∑ i ∈ Finset.range (cossEll n c d0 α δ), (1 - cossEps3 c δ) ^ i) ≤
            hardSearchOpsConst c d0 δ * (1 / cossEps3 c δ) :=
        mul_le_mul_of_nonneg_left hgeom hC_nn
      have h1 :
          hardSearchOpsConst c d0 δ * (∑ i ∈ Finset.range (cossEll n c d0 α δ), (1 - cossEps3 c δ) ^ i) *
              ((corruptSet st0.1 y).card : ℚ) ≤
            hardSearchOpsConst c d0 δ * (1 / cossEps3 c δ) * (cossGamma c d0 α δ * (n : ℚ)) := by
        have h2 := mul_le_mul_of_nonneg_right hsum_le (Nat.cast_nonneg (α := ℚ) (corruptSet st0.1 y).card)
        have h3 := mul_le_mul_of_nonneg_left hF (mul_nonneg hC_nn (div_nonneg zero_le_one (le_of_lt he3_pos)))
        exact le_trans h2 h3
      have hEq :
          hardSearchOpsConst c d0 δ * (1 / cossEps3 c δ) * (cossGamma c d0 α δ * (n : ℚ)) =
            hardSearchOpsConst c d0 δ * cossGamma c d0 α δ / cossEps3 c δ * (n : ℚ) := by ring
      linarith
    have hclean_bound :
        (((1 + d) * loopRes.1.2.card : Nat) : ℚ) ≤
          ((1 + d : Nat) : ℚ) * (c : ℚ) * cossGamma c d0 α δ * (n : ℚ) := by
      have hU_le : (loopRes.1.2.card : ℚ) ≤ (c : ℚ) * ((corruptSet loopRes.1.1 y).card : ℚ) := by
        rw [hvalid_end]
        exact_mod_cast card_unsatChecks_le G.toRegBipartiteGraph C0 hy
      have hF_le : ((corruptSet loopRes.1.1 y).card : ℚ) ≤ cossGamma c d0 α δ * (n : ℚ) :=
        le_trans hmono_end hF
      have hU_γ : (loopRes.1.2.card : ℚ) ≤ (c : ℚ) * (cossGamma c d0 α δ * (n : ℚ)) :=
        le_trans hU_le (mul_le_mul_of_nonneg_left hF_le (Nat.cast_nonneg c))
      push_cast
      have hmul := mul_le_mul_of_nonneg_left hU_γ (Nat.cast_nonneg (α := ℚ) (1 + d))
      push_cast at hmul ⊢
      linarith
    unfold mainDecodeOpsConst
    push_cast at hclean_bound ⊢
    linarith

end DeterministicDecoding


end PNP.COSS24DeterministicDecodeCore
