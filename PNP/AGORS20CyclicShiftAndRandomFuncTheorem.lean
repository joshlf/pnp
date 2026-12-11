/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.AGORS20TiltedProductSomewhereExtCore
import PNP.AGORS20HammingBallStrongExtCore
import PNP.IK10MomentMethodChernoffCore
import PNP.Trev01ReconstructionLemmaCore

/-!
# Cyclic-Shift Upper Bound, Random-Function Lower Bounds, & Explicit-Beats-Random Separation

This module formalizes the matching somewhere-extractor upper bound (`Theorem 2`, `Corollary 1`),
uniformly random function lower bounds (`Theorems 3 & 6`, `Lemmas 8–9`), inlined `[DO03]`
probabilistic upper bound (`Theorem 7`), explicit-beats-random separation, and the second
headline disproof from Divesh Aggarwal, Siyao Guo, Maciej Obremski, João Ribeiro, and
Noah Stephens-Davidowitz (*"Extractor Lower Bounds, Revisited"*, **APPROX/RANDOM 2020**, LIPIcs
Vol. 176, Art. 1, `https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2020.1`, and full-proof
**ECCC TR19-173**, `https://eccc.weizmann.ac.il/report/2019/173/`):

1. **Explicit Cyclic-Shift Somewhere Extractor (`Theorem 2` & `Corollary 1`, `Section 1`):**
   - `cyclicShiftE n k ε = ⌈2 ^ n / (2 * 2 ^ k * ε)⌉` (`= ⌈2^{n - k - 1} / ε⌉` when `k < n`) and
     `cyclicShiftExt n k ε x i = decide (E ≤ (bitsToNat x + i) % (2 * E))` over `Fin (E + 1)`.
   - Proves `IsSomewhereExtractor (cyclicShiftExt n k ε) k ε` for every `k ≤ n` and
     `2^{-(k : ℤ) - 1} ≤ ε` (`agors20_theorem2_cyclic_shift_somewhere_ext`), repairing ECCC
     L1275 `bmod 2D -> bmod 2E`, strict `< ε -> ≤ ε`, and integer ceiling rounding (`[AGORS20-E4]`).
2. **Nuclear Disproof No. 2: Published `Theorem 2` Threshold (`[AGORS20-E4]`, `Section 1`):**
   - `refute_published_theorem2_threshold`: for **EVERY `n > k ≥ 1`** at the published
     threshold `ε = 1 / (2 * (1 + 2^k))`, `cyclicShiftExt n k ε` FAILS to be a
     `(k, ε)`-somewhere extractor (exhibiting a parity-split source with bias `≥ 2^{-k-1} > ε`),
     while succeeding at the sharp repaired threshold `ε' = 2^{-k-1}`.
3. **Random-Function Extraction Lower Bounds (`Theorems 3 & 6`, `[AGORS20-E6]`, `Section 2`):**
   - Re-uses `PNP.IK10MomentMethodChernoffCore` (`ProbDist`, `unifProbDist`,
     `ik10_chernoff_kl_lower`, `ik10_hoeffding_lower`) to prove `Lemmas 8 & 9` for
     `n ≥ 700, k ≤ n - 100`, `2^{-(6 * (n + k) / 25 : ℝ)} ≤ ε ≤ 1 / 100`:
     - `Lemma 8` (`randomFunc_badSource_size_prob`): multiplicative KL-Chernoff bound showing
       `|X_F| ≥ (1 / 2) √(K N) ≥ K` except with probability `≤ exp(-√(K N) / 8)`.
     - `Lemma 9` (`randomFunc_bad_coord_prob_given_set`): fixes ECCC L1576–L1591's missing-half
       gap via direct sharp-slack Hoeffding (`p₀ ≥ 1 / 2 + γ / 2 ≥ 1 / 2 + (13 / 10) ε`, slack
       `≥ (3 / 10) ε`) over conditioned ball fibers, bounding bad-seed probability by `D * exp(-...)`.
     - `agors20_theorem3_random_func_somewhere_lb` (`Theorem 3`) and repaired
       `agors20_theorem6_random_func_probable_lb` (`Theorem 6`: `⌈δ D⌉ ≤ (n - k)/(100 ε²)`
       implied by `D ≤ (n - k)/(200 ε² δ)`): failure probability `≥ 1 - 2^{-(2^(n / 100))}`.
4. **Inlined `[DO03]` Upper Bound (`Theorem 7`, `[AGORS20-E7]`) & Separation (`Sections 3–4`):**
   - `agors20_theorem7_random_func_probable_ub` (`[AGORS20-E7]`): inlined proof with explicit
     constants `(c₁ = 3, c₂ = 8)` via Hoeffding + flat-source convex combination, zero paywalled
     citations.
   - `agors20_explicit_beats_random_separation` & `agors20_explicit_beats_random_unbounded_gap`:
     explicit cyclic-shift achieves `(n - 100, 2^{-110})`-somewhere extraction with
     `2^{209} + 1` seeds while random functions require `> 2^{220}` seeds (`2047×` gap, growing
     unboundedly in `1 / ε`).
-/

set_option autoImplicit false

namespace PNP.AGORS20CyclicShiftAndRandomFuncTheorem

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore hiding Dist
open PNP.Trev01ReconstructionLemmaCore (flatDist flatDist_apply flatDist_hasMinEntropy)
open PNP.AGORS20TiltedProductSomewhereExtCore
open PNP.AGORS20HammingBallStrongExtCore

local notation "NZDist" => NisanZuckermanExtractorCore.Dist

/-! ## Section 1: Explicit Cyclic-Shift Somewhere Extractor (`Theorem 2`, `Cor 1`, `[AGORS20-E4]`) -/

section CyclicShiftSomewhereExt

/-- Seed step bound `E = ⌈2 ^ n / (2 * 2 ^ k * ε)⌉` for the cyclic-shift extractor. -/
def cyclicShiftE (n k : Nat) (ε : ℚ) : Nat :=
  Nat.ceil ((2 : ℚ) ^ n / (2 * (2 : ℚ) ^ k * ε))

/-- `cyclicShiftE n k ε` is strictly positive whenever `0 < ε`. -/
theorem cyclicShiftE_pos {n k : Nat} {ε : ℚ} (hε : 0 < ε) : 0 < cyclicShiftE n k ε := by
  unfold cyclicShiftE
  refine Nat.ceil_pos.mpr ?_
  positivity

/-- When `k < n`, `cyclicShiftE n k ε = ⌈2 ^ (n - k - 1) / ε⌉`. -/
theorem cyclicShiftE_eq_ceil_pow_sub {n k : Nat} (hk : k < n) (ε : ℚ) :
    cyclicShiftE n k ε = Nat.ceil ((2 : ℚ) ^ (n - k - 1) / ε) := by
  unfold cyclicShiftE
  have hsplit : n = k + 1 + (n - k - 1) := by omega
  have h2pow : (2 : ℚ) ^ n = (2 * (2 : ℚ) ^ k) * (2 : ℚ) ^ (n - k - 1) := by
    conv_lhs => rw [hsplit, pow_add, pow_add, pow_one]
    ring
  have hne : 2 * (2 : ℚ) ^ k ≠ 0 := by positivity
  rw [h2pow]
  by_cases hε0 : ε = 0
  · simp [hε0]
  · congr 1
    field_simp [hne, hε0]

/-- Explicit cyclic-shift somewhere extractor (`Theorem 2`):
`Ext(x, i) = decide (E ≤ (bitsToNat x + i) % (2 * E))` over `i : Fin (E + 1)`. -/
def cyclicShiftExt (n k : Nat) (ε : ℚ) (x : Fin n → Bool)
    (i : Fin (cyclicShiftE n k ε + 1)) : Bool :=
  let E := cyclicShiftE n k ε
  decide (E ≤ (Trev01WeakDesignAndECCCore.bitsToNat x + i.1) % (2 * E))

/-- Antipodal seed flip identity: `cyclicShiftExt n k ε x E = !cyclicShiftExt n k ε x 0`
(for `0 < ε`, correcting ECCC L1275 `bmod 2D -> bmod 2E`). -/
theorem cyclicShiftExt_last_eq_not_zero {n k : Nat} {ε : ℚ} (hε : 0 < ε)
    (x : Fin n → Bool) :
    cyclicShiftExt n k ε x ⟨cyclicShiftE n k ε, Nat.lt_succ_self _⟩ =
      !cyclicShiftExt n k ε x ⟨0, Nat.succ_pos _⟩ := by
  set E := cyclicShiftE n k ε
  have hE : 0 < E := cyclicShiftE_pos hε
  unfold cyclicShiftExt
  dsimp only
  set u := Trev01WeakDesignAndECCCore.bitsToNat x % (2 * E)
  have hu_lt : u < 2 * E := Nat.mod_lt _ (by omega)
  have hmodE : (Trev01WeakDesignAndECCCore.bitsToNat x + E) % (2 * E) = (u + E) % (2 * E) := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show E < 2 * E by omega)]
  have hmod0 : (Trev01WeakDesignAndECCCore.bitsToNat x + 0) % (2 * E) = u := by
    simp [u]
  rw [hmodE, hmod0]
  by_cases huE : u < E
  · have h1 : u + E < 2 * E := by omega
    rw [Nat.mod_eq_of_lt h1]
    have hge : E ≤ u + E := by omega
    have hnot : ¬ (E ≤ u) := by omega
    rw [decide_eq_true hge, decide_eq_false hnot]
    rfl
  · have hEu : E ≤ u := Nat.le_of_not_lt huE
    have hsum : u + E = (u - E) + 2 * E := by omega
    have h2 : (u + E) % (2 * E) = u - E := by
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h2]
    have hnot : ¬ (E ≤ u - E) := by omega
    rw [decide_eq_false hnot, decide_eq_true hEu]
    rfl

/-- For ANY `n, M, j, c` with `0 < M`, the number of `u < 2 ^ n` satisfying `(u + j) % M = c`
is at most `Nat.ceil ((2 : ℚ) ^ n / (M : ℚ))`. -/
private lemma card_shifted_mod_class_le (n M j c : Nat) (hM : 0 < M) :
    (Finset.univ.filter fun u : Fin (2 ^ n) => (u.1 + j) % M = c).card ≤
      Nat.ceil ((2 : ℚ) ^ n / (M : ℚ)) := by
  let S := Finset.univ.filter fun u : Fin (2 ^ n) => (u.1 + j) % M = c
  by_cases hSne : S.Nonempty
  · let u₀ : Fin (2 ^ n) := S.min' hSne
    have hu₀_mem : u₀ ∈ S := Finset.min'_mem S hSne
    have hu₀_mod : (u₀.1 + j) % M = c := (Finset.mem_filter.mp hu₀_mem).2
    refine (Finset.card_le_card_of_injOn (fun u : Fin (2 ^ n) => (u.1 - u₀.1) / M) ?_ ?_).trans
      (by rw [Finset.card_range])
    · intro u hu
      have hu_mem : u ∈ Finset.univ.filter fun u : Fin (2 ^ n) => (u.1 + j) % M = c := hu
      have hdiff_lt : u.1 - u₀.1 < 2 ^ n := Nat.lt_of_le_of_lt (Nat.sub_le _ _) u.isLt
      have hdiv_le : (u.1 - u₀.1) / M * M ≤ u.1 - u₀.1 := Nat.div_mul_le_self _ _
      have hmul_lt : (((u.1 - u₀.1) / M : Nat) : ℚ) * (M : ℚ) < (2 : ℚ) ^ n := by
        exact_mod_cast Nat.lt_of_le_of_lt hdiv_le hdiff_lt
      have hM_pos : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM
      have hq_lt : (((u.1 - u₀.1) / M : Nat) : ℚ) < (2 : ℚ) ^ n / (M : ℚ) :=
        (lt_div_iff₀ hM_pos).mpr hmul_lt
      have hq_lt_ceil : (((u.1 - u₀.1) / M : Nat) : ℚ) < (Nat.ceil ((2 : ℚ) ^ n / (M : ℚ)) : ℚ) :=
        lt_of_lt_of_le hq_lt (Nat.le_ceil _)
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by exact_mod_cast hq_lt_ceil))
    · intro u₁ hu₁ u₂ hu₂ heq
      have hmod : ∀ u ∈ S, (u.1 - u₀.1) % M = 0 := by
        intro u hu
        have hu_le : u₀.1 ≤ u.1 := Fin.le_def.mp (Finset.min'_le S u hu)
        have hu_mod : (u.1 + j) % M = c := (Finset.mem_filter.mp hu).2
        have hsum1 : u.1 + j = (u.1 + j) / M * M + c := by
          have hd := Nat.div_add_mod (u.1 + j) M
          linarith [Nat.mul_comm M ((u.1 + j) / M)]
        have hsum0 : u₀.1 + j = (u₀.1 + j) / M * M + c := by
          have hd := Nat.div_add_mod (u₀.1 + j) M
          linarith [Nat.mul_comm M ((u₀.1 + j) / M)]
        have hd_mul : u.1 - u₀.1 = ((u.1 + j) / M - (u₀.1 + j) / M) * M := by
          have h1 : u.1 - u₀.1 = (u.1 + j) / M * M - (u₀.1 + j) / M * M := by omega
          rwa [← Nat.sub_mul] at h1
        exact Nat.mod_eq_zero_of_dvd ⟨(u.1 + j) / M - (u₀.1 + j) / M, by rw [mul_comm]; exact hd_mul⟩
      have h1_le : u₀.1 ≤ u₁.1 := Fin.le_def.mp (Finset.min'_le S u₁ hu₁)
      have h2_le : u₀.1 ≤ u₂.1 := Fin.le_def.mp (Finset.min'_le S u₂ hu₂)
      have h1_mul : M * ((u₁.1 - u₀.1) / M) = u₁.1 - u₀.1 := by
        have hm1 := hmod u₁ hu₁
        have := Nat.div_add_mod (u₁.1 - u₀.1) M
        omega
      have h2_mul : M * ((u₂.1 - u₀.1) / M) = u₂.1 - u₀.1 := by
        have hm2 := hmod u₂ hu₂
        have := Nat.div_add_mod (u₂.1 - u₀.1) M
        omega
      have heq' : (u₁.1 - u₀.1) / M = (u₂.1 - u₀.1) / M := heq
      have hdiff_eq : u₁.1 - u₀.1 = u₂.1 - u₀.1 := by rw [← h1_mul, ← h2_mul, heq']
      apply Fin.ext
      omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    change S.card ≤ _
    rw [hSne, Finset.card_empty]
    exact Nat.zero_le _

/-- Elementary discrete intermediate value theorem: if `f : Fin (E + 1) → ℚ` satisfies
`f ⟨E, _⟩ = -f ⟨0, _⟩` and `∀ j < E, |f (j + 1) - f j| ≤ 4 * ε`, then `∃ i, |f i| ≤ 2 * ε`. -/
private lemma discrete_ivt_neg {E : Nat} (hE : 0 < E) {ε : ℚ} (f : Fin (E + 1) → ℚ)
    (hantip : f ⟨E, Nat.lt_succ_self E⟩ = -f ⟨0, Nat.succ_pos E⟩)
    (hstep : ∀ j : Nat, (hj : j < E) →
      |f ⟨j + 1, Nat.succ_lt_succ hj⟩ - f ⟨j, Nat.lt_trans hj (Nat.lt_succ_self E)⟩| ≤ 4 * ε) :
    ∃ i : Fin (E + 1), |f i| ≤ 2 * ε := by
  by_contra hall
  push Not at hall
  have hε0 : 0 ≤ ε := by
    have hst0 := hstep 0 hE
    have hnn := abs_nonneg (f ⟨0 + 1, Nat.succ_lt_succ hE⟩ - f ⟨0, Nat.lt_trans hE (Nat.lt_succ_self E)⟩)
    linarith
  have hsign_step : ∀ j : Nat, (hj : j < E) →
      (0 ≤ f ⟨0, Nat.succ_pos E⟩ → 0 ≤ f ⟨j, Nat.lt_trans hj (Nat.lt_succ_self E)⟩) ∧
      (f ⟨0, Nat.succ_pos E⟩ ≤ 0 → f ⟨j, Nat.lt_trans hj (Nat.lt_succ_self E)⟩ ≤ 0) := by
    intro j hj
    induction j with
    | zero => exact ⟨fun h => h, fun h => h⟩
    | succ m ih =>
        have hm : m < E := Nat.lt_of_succ_lt hj
        have ih' := ih hm
        have hst := hstep m hm
        have hlo := hall ⟨m, Nat.lt_trans hm (Nat.lt_succ_self E)⟩
        have hhi := hall ⟨m + 1, Nat.lt_trans hj (Nat.lt_succ_self E)⟩
        constructor
        · intro h0
          have hm_nn := ih'.1 h0
          have hm_ge : 2 * ε < f ⟨m, Nat.lt_trans hm (Nat.lt_succ_self E)⟩ := by
            rwa [abs_of_nonneg hm_nn] at hlo
          by_contra hneg
          push Not at hneg
          have hhi_lt : f ⟨m + 1, Nat.lt_trans hj (Nat.lt_succ_self E)⟩ < -(2 * ε) := by
            rw [abs_of_neg hneg] at hhi
            linarith
          have hdiff : 4 * ε <
              |f ⟨m + 1, Nat.succ_lt_succ hm⟩ - f ⟨m, Nat.lt_trans hm (Nat.lt_succ_self E)⟩| := by
            have hneg_d :
                f ⟨m + 1, Nat.succ_lt_succ hm⟩ - f ⟨m, Nat.lt_trans hm (Nat.lt_succ_self E)⟩ <
                  -(4 * ε) := by
              linarith
            have h1 : f ⟨m + 1, Nat.succ_lt_succ hm⟩ - f ⟨m, Nat.lt_trans hm (Nat.lt_succ_self E)⟩ <
                0 := by
              linarith
            rw [abs_of_neg h1]
            linarith
          linarith
        · intro h0
          have hm_np := ih'.2 h0
          have hm_le : f ⟨m, Nat.lt_trans hm (Nat.lt_succ_self E)⟩ < -(2 * ε) := by
            have hlt : f ⟨m, Nat.lt_trans hm (Nat.lt_succ_self E)⟩ < 0 := by
              by_contra hge
              have hz : f ⟨m, Nat.lt_trans hm (Nat.lt_succ_self E)⟩ = 0 := le_antisymm hm_np (not_lt.mp hge)
              rw [hz, abs_zero] at hlo
              have hε0' : 0 ≤ 2 * ε := by linarith
              linarith
            rw [abs_of_neg hlt] at hlo
            linarith
          by_contra hpos
          push Not at hpos
          have hhi_gt : 2 * ε < f ⟨m + 1, Nat.lt_trans hj (Nat.lt_succ_self E)⟩ := by
            rw [abs_of_pos hpos] at hhi
            linarith
          have hdiff : 4 * ε <
              |f ⟨m + 1, Nat.succ_lt_succ hm⟩ - f ⟨m, Nat.lt_trans hm (Nat.lt_succ_self E)⟩| := by
            have hpos_d : 0 <
                f ⟨m + 1, Nat.succ_lt_succ hm⟩ - f ⟨m, Nat.lt_trans hm (Nat.lt_succ_self E)⟩ := by
              linarith
            rw [abs_of_pos hpos_d]
            linarith
          linarith
  have hEm1 : E - 1 < E := Nat.sub_lt hE Nat.one_pos
  have hstepE := hstep (E - 1) hEm1
  have hlast_eq : (⟨(E - 1) + 1, Nat.succ_lt_succ hEm1⟩ : Fin (E + 1)) = ⟨E, Nat.lt_succ_self E⟩ :=
    Fin.ext (Nat.sub_add_cancel hE)
  rw [hlast_eq, hantip] at hstepE
  have hlo := hall ⟨0, Nat.succ_pos E⟩
  have hm := hall ⟨E - 1, Nat.lt_trans hEm1 (Nat.lt_succ_self E)⟩
  rcases le_total 0 (f ⟨0, Nat.succ_pos E⟩) with h0 | h0
  · have hm_nn := (hsign_step (E - 1) hEm1).1 h0
    have hf0 : 2 * ε < f ⟨0, Nat.succ_pos E⟩ := by rwa [abs_of_nonneg h0] at hlo
    have hfm : 2 * ε < f ⟨E - 1, Nat.lt_trans hEm1 (Nat.lt_succ_self E)⟩ := by
      rwa [abs_of_nonneg hm_nn] at hm
    have hneg_d : -f ⟨0, Nat.succ_pos E⟩ - f ⟨E - 1, Nat.lt_trans hEm1 (Nat.lt_succ_self E)⟩ < 0 := by
      linarith
    rw [abs_of_neg hneg_d] at hstepE
    linarith
  · have hm_np := (hsign_step (E - 1) hEm1).2 h0
    have h0' : f ⟨0, Nat.succ_pos E⟩ < 0 := by
      by_contra hge
      have hz : f ⟨0, Nat.succ_pos E⟩ = 0 := le_antisymm h0 (not_lt.mp hge)
      rw [hz, abs_zero] at hlo
      linarith
    have hm' : f ⟨E - 1, Nat.lt_trans hEm1 (Nat.lt_succ_self E)⟩ < 0 := by
      by_contra hge
      have hz : f ⟨E - 1, Nat.lt_trans hEm1 (Nat.lt_succ_self E)⟩ = 0 := le_antisymm hm_np (not_lt.mp hge)
      rw [hz, abs_zero] at hm
      linarith
    have hf0 : 2 * ε < -f ⟨0, Nat.succ_pos E⟩ := by rwa [abs_of_neg h0'] at hlo
    have hfm : 2 * ε < -f ⟨E - 1, Nat.lt_trans hEm1 (Nat.lt_succ_self E)⟩ := by
      rwa [abs_of_neg hm'] at hm
    have hpos_d : 0 < -f ⟨0, Nat.succ_pos E⟩ - f ⟨E - 1, Nat.lt_trans hEm1 (Nat.lt_succ_self E)⟩ := by
      linarith
    rw [abs_of_pos hpos_d] at hstepE
    linarith

/-- Single-coordinate step difference for `cyclicShiftExt`:
`sgnBool (Ext x (j + 1)) - sgnBool (Ext x j)` is `-2` at `(x + j) % (2 E) = E - 1`,
`+2` at `2 E - 1`, and `0` everywhere else. -/
private lemma cyclicShiftExt_step_diff {n k : Nat} {ε : ℚ} (hε : 0 < ε)
    (x : Fin n → Bool) {j : Nat} (hj : j < cyclicShiftE n k ε) :
    let E := cyclicShiftE n k ε
    sgnBool (cyclicShiftExt n k ε x ⟨j + 1, Nat.succ_lt_succ hj⟩) -
      sgnBool (cyclicShiftExt n k ε x ⟨j, Nat.lt_trans hj (Nat.lt_succ_self E)⟩) =
      if (Trev01WeakDesignAndECCCore.bitsToNat x + j) % (2 * E) = E - 1 then -2
      else if (Trev01WeakDesignAndECCCore.bitsToNat x + j) % (2 * E) = 2 * E - 1 then 2
      else 0 := by
  intro E
  have hE : 0 < E := cyclicShiftE_pos hε
  unfold cyclicShiftExt
  dsimp only
  set r := (Trev01WeakDesignAndECCCore.bitsToNat x + j) % (2 * E)
  have hr_lt : r < 2 * E := Nat.mod_lt _ (by omega)
  have hmod1 : (Trev01WeakDesignAndECCCore.bitsToNat x + (j + 1)) % (2 * E) = (r + 1) % (2 * E) := by
    have hsum : Trev01WeakDesignAndECCCore.bitsToNat x + (j + 1) =
        (Trev01WeakDesignAndECCCore.bitsToNat x + j) + 1 := by omega
    rw [hsum, Nat.add_mod]
    simp [r]
  rw [hmod1]
  have hE_eq : cyclicShiftE n k ε = E := rfl
  simp_rw [hE_eq]
  by_cases h1 : r = E - 1
  · have h2 : (r + 1) % (2 * E) = E := by
      rw [h1, show E - 1 + 1 = E by omega, Nat.mod_eq_of_lt (by omega)]
    have hnot1 : ¬ (E ≤ r) := by omega
    rw [h2, decide_eq_true (le_refl E), decide_eq_false hnot1]
    simp only [sgnBool, Bool.false_eq_true, ↓reduceIte, h1]
    norm_num
  · by_cases h2 : r = 2 * E - 1
    · have h3 : (r + 1) % (2 * E) = 0 := by
        rw [h2, show 2 * E - 1 + 1 = 2 * E by omega, Nat.mod_self]
      have hle1 : E ≤ r := by omega
      have hnot2 : ¬ (E ≤ 0) := by omega
      have hne : 2 * E - 1 ≠ E - 1 := by omega
      rw [h3, decide_eq_false hnot2, decide_eq_true hle1]
      simp only [sgnBool, Bool.false_eq_true, ↓reduceIte, h2, hne]
      norm_num
    · have hr1_lt : r + 1 < 2 * E := by omega
      rw [Nat.mod_eq_of_lt hr1_lt]
      by_cases hle : E ≤ r
      · have hle1 : E ≤ r + 1 := by omega
        rw [decide_eq_true hle, decide_eq_true hle1]
        simp only [sgnBool, ↓reduceIte, h1, h2]
        norm_num
      · have hnot1 : ¬ (E ≤ r + 1) := by omega
        rw [decide_eq_false hle, decide_eq_false hnot1]
        simp only [sgnBool, Bool.false_eq_true, ↓reduceIte, h1, h2]
        norm_num

/-- **`Theorem 2` (`agors20_theorem2_cyclic_shift_somewhere_ext`, `[AGORS20-E4]`):**
For ALL `k ≤ n` and ALL `ε ≥ 1 / (2 * 2 ^ k)` (`2^{-(k : ℤ) - 1} ≤ ε`), the explicit cyclic-shift
function `cyclicShiftExt n k ε : (Fin n → Bool) → Fin (E + 1) → Bool` (with
`E = ⌈2 ^ n / (2 * 2 ^ k * ε)⌉`) is an unconditional `(k, ε)`-somewhere extractor. -/
theorem agors20_theorem2_cyclic_shift_somewhere_ext {n k : Nat} {ε : ℚ}
    (hε_thresh : (1 : ℚ) / (2 * (2 : ℚ) ^ k) ≤ ε) :
    IsSomewhereExtractor (cyclicShiftExt n k ε) k ε := by
  have hε_pos : 0 < ε := lt_of_lt_of_le (by positivity) hε_thresh
  set E := cyclicShiftE n k ε
  have hE : 0 < E := cyclicShiftE_pos hε_pos
  have hE_ge : (2 : ℚ) ^ n / (2 * (2 : ℚ) ^ k * ε) ≤ (E : ℚ) := Nat.le_ceil _
  have hceil_le : (Nat.ceil ((2 : ℚ) ^ n / (2 * (E : ℚ))) : ℚ) ≤ 2 * ε * (2 : ℚ) ^ k := by
    have hEposR : (0 : ℚ) < (E : ℚ) := Nat.cast_pos.mpr hE
    have hdiv_le : (2 : ℚ) ^ n / (2 * (E : ℚ)) ≤ ε * (2 : ℚ) ^ k := by
      rw [div_le_iff₀ (by positivity)]
      have h1 := (div_le_iff₀ (by positivity : 0 < 2 * (2 : ℚ) ^ k * ε)).mp hE_ge
      linarith
    have hmono : Nat.ceil ((2 : ℚ) ^ n / (2 * (E : ℚ))) ≤ Nat.ceil (ε * (2 : ℚ) ^ k) :=
      Nat.ceil_mono hdiv_le
    have hmonoQ : (Nat.ceil ((2 : ℚ) ^ n / (2 * (E : ℚ))) : ℚ) ≤ (Nat.ceil (ε * (2 : ℚ) ^ k) : ℚ) := by
      exact_mod_cast hmono
    have hhalf_le : (1 : ℚ) / 2 ≤ ε * (2 : ℚ) ^ k := by
      have h1 := mul_le_mul_of_nonneg_right hε_thresh (by positivity : 0 ≤ (2 : ℚ) ^ k)
      have h2k : (2 : ℚ) ^ k ≠ 0 := by positivity
      have hlhs : (1 : ℚ) / (2 * (2 : ℚ) ^ k) * (2 : ℚ) ^ k = 1 / 2 := by field_simp [h2k]
      linarith
    have hceil_bound : (Nat.ceil (ε * (2 : ℚ) ^ k) : ℚ) ≤ 2 * ε * (2 : ℚ) ^ k := by
      by_cases hle1 : ε * (2 : ℚ) ^ k ≤ 1
      · have hc1 : Nat.ceil (ε * (2 : ℚ) ^ k) ≤ 1 := Nat.ceil_le.mpr (by simpa using hle1)
        have hcQ : (Nat.ceil (ε * (2 : ℚ) ^ k) : ℚ) ≤ 1 := by exact_mod_cast hc1
        linarith
      · have hgt1 : 1 < ε * (2 : ℚ) ^ k := lt_of_not_ge hle1
        have hlt := Nat.ceil_lt_add_one (le_of_lt (lt_trans (by norm_num) hgt1))
        linarith
    exact le_trans hmonoQ hceil_bound
  intro X hX
  let Δ : Fin (E + 1) → ℚ := fun i => expect (seedOutDist (cyclicShiftExt n k ε) X i) sgnBool
  have hantip : Δ ⟨E, Nat.lt_succ_self E⟩ = -Δ ⟨0, Nat.succ_pos E⟩ := by
    dsimp only [Δ]
    rw [expect_seedOutDist_sgn, expect_seedOutDist_sgn, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [cyclicShiftExt_last_eq_not_zero hε_pos x, sgnBool_not]
    ring
  have hclass_sum : ∀ j c : Nat,
      (∑ x : Fin n → Bool,
        if (Trev01WeakDesignAndECCCore.bitsToNat x + j) % (2 * E) = c then X.p x else 0) ≤
      2 * ε := by
    intro j c
    let F_c := Finset.univ.filter fun x : Fin n → Bool =>
      (Trev01WeakDesignAndECCCore.bitsToNat x + j) % (2 * E) = c
    have hbij : F_c.card =
        (Finset.univ.filter fun u : Fin (2 ^ n) => (u.1 + j) % (2 * E) = c).card := by
      refine Finset.card_bij (fun x _ => Trev01WeakDesignAndECCCore.bitsToFin x) ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      · intro x₁ _ x₂ _ heq
        exact (Trev01WeakDesignAndECCCore.bitsEquivFin n).injective heq
      · intro u hu
        refine ⟨(Trev01WeakDesignAndECCCore.bitsEquivFin n).symm u, ?_, ?_⟩
        · have hu_eq : Trev01WeakDesignAndECCCore.bitsToNat
              ((Trev01WeakDesignAndECCCore.bitsEquivFin n).symm u) = u.1 := by
            have h1 := Trev01WeakDesignAndECCCore.bitsToFin_finToBits u
            exact congrArg Fin.val h1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hu_eq]; exact (Finset.mem_filter.mp hu).2⟩
        · exact Trev01WeakDesignAndECCCore.bitsToFin_finToBits u
    have hcard_le : F_c.card ≤ Nat.ceil ((2 : ℚ) ^ n / (2 * (E : ℚ))) := by
      rw [hbij]
      simpa [Nat.cast_mul, Nat.cast_ofNat] using card_shifted_mod_class_le n (2 * E) j c (by omega)
    have hsum_le : ∑ x ∈ F_c, X.p x ≤ (F_c.card : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ k) := by
      calc
        ∑ x ∈ F_c, X.p x ≤ ∑ _x ∈ F_c, ((1 : ℚ) / (2 : ℚ) ^ k) :=
              Finset.sum_le_sum fun x _ => hX x
        _ = (F_c.card : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ k) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcardQ : (F_c.card : ℚ) ≤ 2 * ε * (2 : ℚ) ^ k :=
      le_trans (by exact_mod_cast hcard_le) hceil_le
    have hrew : (∑ x : Fin n → Bool,
        if (Trev01WeakDesignAndECCCore.bitsToNat x + j) % (2 * E) = c then X.p x else 0) =
        ∑ x ∈ F_c, X.p x := by
      rw [← Finset.sum_filter]
    rw [hrew]
    calc
      ∑ x ∈ F_c, X.p x ≤ (F_c.card : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ k) := hsum_le
      _ ≤ (2 * ε * (2 : ℚ) ^ k) * ((1 : ℚ) / (2 : ℚ) ^ k) :=
            mul_le_mul_of_nonneg_right hcardQ (by positivity)
      _ = 2 * ε := by
            have h2k : (2 : ℚ) ^ k ≠ 0 := by positivity
            field_simp [h2k]
  have hstep : ∀ j : Nat, (hj : j < E) →
      |Δ ⟨j + 1, Nat.succ_lt_succ hj⟩ - Δ ⟨j, Nat.lt_trans hj (Nat.lt_succ_self E)⟩| ≤ 4 * ε := by
    intro j hj
    dsimp only [Δ]
    rw [expect_seedOutDist_sgn, expect_seedOutDist_sgn, ← Finset.sum_sub_distrib]
    have hterm : ∀ x : Fin n → Bool,
        X.p x * sgnBool (cyclicShiftExt n k ε x ⟨j + 1, Nat.succ_lt_succ hj⟩) -
          X.p x * sgnBool (cyclicShiftExt n k ε x ⟨j, Nat.lt_trans hj (Nat.lt_succ_self E)⟩) =
        2 * (if (Trev01WeakDesignAndECCCore.bitsToNat x + j) % (2 * E) = 2 * E - 1 then X.p x else 0) -
          2 * (if (Trev01WeakDesignAndECCCore.bitsToNat x + j) % (2 * E) = E - 1 then X.p x else 0) := by
      intro x
      have hd := cyclicShiftExt_step_diff hε_pos x hj
      dsimp only at hd
      have hE_eq : cyclicShiftE n k ε = E := rfl
      simp_rw [hE_eq] at hd
      have hne : E - 1 ≠ 2 * E - 1 := by omega
      have hmul :
          X.p x * sgnBool (cyclicShiftExt n k ε x ⟨j + 1, Nat.succ_lt_succ hj⟩) -
            X.p x * sgnBool (cyclicShiftExt n k ε x ⟨j, Nat.lt_trans hj (Nat.lt_succ_self E)⟩) =
          X.p x * (sgnBool (cyclicShiftExt n k ε x ⟨j + 1, Nat.succ_lt_succ hj⟩) -
            sgnBool (cyclicShiftExt n k ε x ⟨j, Nat.lt_trans hj (Nat.lt_succ_self E)⟩)) := by ring
      rw [hmul, hd]
      by_cases h1 : (Trev01WeakDesignAndECCCore.bitsToNat x + j) % (2 * E) = E - 1
      · simp only [h1, ↓reduceIte, hne]
        ring
      · by_cases h2 : (Trev01WeakDesignAndECCCore.bitsToNat x + j) % (2 * E) = 2 * E - 1
        · simp only [h2, ↓reduceIte, hne.symm]
          ring
        · simp only [h1, h2, ↓reduceIte]
          ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    set P_hi := ∑ x : Fin n → Bool,
      if (Trev01WeakDesignAndECCCore.bitsToNat x + j) % (2 * E) = 2 * E - 1 then X.p x else 0
    set P_lo := ∑ x : Fin n → Bool,
      if (Trev01WeakDesignAndECCCore.bitsToNat x + j) % (2 * E) = E - 1 then X.p x else 0
    have hP_hi_nn : 0 ≤ P_hi := Finset.sum_nonneg fun x _ => by split_ifs <;> [exact X.nonneg x; exact le_rfl]
    have hP_lo_nn : 0 ≤ P_lo := Finset.sum_nonneg fun x _ => by split_ifs <;> [exact X.nonneg x; exact le_rfl]
    have hP_hi_le : P_hi ≤ 2 * ε := hclass_sum j (2 * E - 1)
    have hP_lo_le : P_lo ≤ 2 * ε := hclass_sum j (E - 1)
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨i, hi⟩ := discrete_ivt_neg hE Δ hantip hstep
  refine ⟨i, ?_⟩
  rw [tvDist_bool_unif_eq_abs_expect_sgn]
  change |Δ i| / 2 ≤ ε
  linarith

/-- **`Corollary 1` (`agors20_corollary1_cyclic_shift_sharp_gap`):**
Combining `Theorem 1` and `Theorem 2`, for `k < n` and `2^{-(k : ℤ) - 1} ≤ ε < 1 / 2`, the
cyclic-shift extractor achieves seed count `D = ⌈2^{n - k - 1} / ε⌉ + 1`, matching the
lower bound `(ln 2 / 2) * (n - k) / ε` up to a `2^{n - k}` factor (`Θ(1 / ε)` when `n - k = O(1)`). -/
theorem agors20_corollary1_cyclic_shift_sharp_gap {n k : Nat} {ε : ℚ}
    (hk : k < n) (hε_lo : (1 : ℚ) / (2 * (2 : ℚ) ^ k) ≤ ε) (hε_hi : ε < 1 / 2) :
    IsSomewhereExtractor (cyclicShiftExt n k ε) k ε ∧
      cyclicShiftE n k ε + 1 = Nat.ceil ((2 : ℚ) ^ (n - k - 1) / ε) + 1 ∧
      (Real.log 2 / 2) * ((n - k : ℕ) : ℝ) / (ε : ℝ) ≤ ((cyclicShiftE n k ε + 1 : ℕ) : ℝ) := by
  have hExt := agors20_theorem2_cyclic_shift_somewhere_ext (n := n) hε_lo
  exact ⟨hExt, by rw [cyclicShiftE_eq_ceil_pow_sub hk ε],
    agors20_theorem1_somewhere_extractor_lb (Nat.le_of_lt hk) hε_hi _ hExt⟩

/-! ### Nuclear Disproof No. 2: Refutation of Published `Theorem 2` Threshold (`[AGORS20-E4]`) -/

/-- Explicit `(n, k)`-source refuting the published `Theorem 2` threshold
`ε = 1 / (2 * (1 + 2^k))`: puts mass `1 / (2 * 2^k)` on `0` and `2^k`, and `1 / 2^k` on `1..2^k - 1`. -/
def cyclicShiftCounterexSource (n k : Nat) (hk : k < n) : NZDist (Fin n → Bool) where
  p x :=
    let u := Trev01WeakDesignAndECCCore.bitsToNat x
    if u = 0 then (1 : ℚ) / (2 * (2 : ℚ) ^ k)
    else if u < 2 ^ k then (1 : ℚ) / (2 : ℚ) ^ k
    else if u = 2 ^ k then (1 : ℚ) / (2 * (2 : ℚ) ^ k)
    else 0
  nonneg x := by dsimp only; split_ifs <;> positivity
  sum_one := by
    let e := Trev01WeakDesignAndECCCore.bitsEquivFin n
    have hpow : 2 ^ k < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) hk
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    let f : Fin (2 ^ n) → ℚ := fun u =>
      if u.1 = 0 then (1 : ℚ) / (2 * (2 : ℚ) ^ k)
      else if u.1 < 2 ^ k then (1 : ℚ) / (2 : ℚ) ^ k
      else if u.1 = 2 ^ k then (1 : ℚ) / (2 * (2 : ℚ) ^ k)
      else 0
    have hre : (∑ x : Fin n → Bool,
        (if Trev01WeakDesignAndECCCore.bitsToNat x = 0 then (1 : ℚ) / (2 * (2 : ℚ) ^ k)
         else if Trev01WeakDesignAndECCCore.bitsToNat x < 2 ^ k then (1 : ℚ) / (2 : ℚ) ^ k
         else if Trev01WeakDesignAndECCCore.bitsToNat x = 2 ^ k then (1 : ℚ) / (2 * (2 : ℚ) ^ k)
         else 0)) = ∑ u : Fin (2 ^ n), f u := by
      rw [← Equiv.sum_comp e f]
      rfl
    rw [hre]
    have hsplit : ∑ u : Fin (2 ^ n), f u =
        (∑ u ∈ Finset.univ.filter (fun u : Fin (2 ^ n) => u.1 = 0), f u) +
        (∑ u ∈ Finset.univ.filter (fun u : Fin (2 ^ n) => 0 < u.1 ∧ u.1 < 2 ^ k), f u) +
        (∑ u ∈ Finset.univ.filter (fun u : Fin (2 ^ n) => u.1 = 2 ^ k), f u) +
        (∑ u ∈ Finset.univ.filter (fun u : Fin (2 ^ n) => 2 ^ k < u.1), f u) := by
      have hterm : ∀ u : Fin (2 ^ n), f u =
          (if u.1 = 0 then f u else 0) +
          (if 0 < u.1 ∧ u.1 < 2 ^ k then f u else 0) +
          (if u.1 = 2 ^ k then f u else 0) +
          (if 2 ^ k < u.1 then f u else 0) := by
        intro u
        by_cases h0 : u.1 = 0
        · simp only [h0, lt_self_iff_false, false_and, ↓reduceIte, add_zero,
            (Nat.ne_of_gt h2k_pos).symm, Nat.not_lt_zero]
        · by_cases hlt : u.1 < 2 ^ k
          · have hgt : 0 < u.1 := Nat.pos_of_ne_zero h0
            have h2 : u.1 ≠ 2 ^ k := by omega
            have h3 : ¬ (2 ^ k < u.1) := by omega
            simp only [h0, hlt, hgt, h2, h3, and_self, ↓reduceIte, zero_add, add_zero]
          · by_cases heq : u.1 = 2 ^ k
            · simp only [heq, Nat.ne_of_gt h2k_pos, ↓reduceIte, lt_self_iff_false,
                and_false, zero_add, add_zero]
            · have hgt : 2 ^ k < u.1 := by omega
              have h1 : ¬ (0 < u.1 ∧ u.1 < 2 ^ k) := by omega
              simp only [h0, h1, heq, hgt, ↓reduceIte, zero_add]
      have hsum_add : ∑ u : Fin (2 ^ n), f u =
          ∑ u : Fin (2 ^ n), ((if u.1 = 0 then f u else 0) +
            (if 0 < u.1 ∧ u.1 < 2 ^ k then f u else 0) +
            (if u.1 = 2 ^ k then f u else 0) +
            (if 2 ^ k < u.1 then f u else 0)) :=
        Finset.sum_congr rfl fun u _ => hterm u
      rw [hsum_add, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter]
    rw [hsplit]
    let u0 : Fin (2 ^ n) := ⟨0, Nat.pos_of_ne_zero (by positivity)⟩
    let u2k : Fin (2 ^ n) := ⟨2 ^ k, hpow⟩
    have hf0 : Finset.univ.filter (fun u : Fin (2 ^ n) => u.1 = 0) = {u0} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, u0]
    have hf2k : Finset.univ.filter (fun u : Fin (2 ^ n) => u.1 = 2 ^ k) = {u2k} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, u2k]
    have hs1 : (∑ u ∈ Finset.univ.filter (fun u : Fin (2 ^ n) => u.1 = 0), f u) =
        1 / (2 * (2 : ℚ) ^ k) := by
      rw [hf0, Finset.sum_singleton]
      simp only [f, u0, ↓reduceIte]
    have hs3 : (∑ u ∈ Finset.univ.filter (fun u : Fin (2 ^ n) => u.1 = 2 ^ k), f u) =
        1 / (2 * (2 : ℚ) ^ k) := by
      rw [hf2k, Finset.sum_singleton]
      have hne0 : 2 ^ k ≠ 0 := Nat.ne_of_gt h2k_pos
      simp only [f, u2k, hne0, lt_self_iff_false, ↓reduceIte]
    have hs4 : (∑ u ∈ Finset.univ.filter (fun u : Fin (2 ^ n) => 2 ^ k < u.1), f u) = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      have hgt : 2 ^ k < u.1 := (Finset.mem_filter.mp hu).2
      have h0 : u.1 ≠ 0 := by omega
      have hlt : ¬ (u.1 < 2 ^ k) := by omega
      have heq : u.1 ≠ 2 ^ k := by omega
      simp only [f, h0, hlt, heq, ↓reduceIte]
    have hfmid : (Finset.univ.filter (fun u : Fin (2 ^ n) => 0 < u.1 ∧ u.1 < 2 ^ k)).card =
        2 ^ k - 1 := by
      refine (Finset.card_bij (fun (u : Fin (2 ^ n)) _ => u.1 - 1) ?_ ?_ ?_).trans
        (Finset.card_range (2 ^ k - 1))
      · intro u hu
        have h := (Finset.mem_filter.mp hu).2
        exact Finset.mem_range.mpr (by omega)
      · intro u₁ hu₁ u₂ hu₂ heq
        have h1 := (Finset.mem_filter.mp hu₁).2
        have h2 := (Finset.mem_filter.mp hu₂).2
        exact Fin.ext (by omega)
      · intro m hm
        have hm' := Finset.mem_range.mp hm
        have hm2k : m + 1 < 2 ^ k := by omega
        exact ⟨⟨m + 1, Nat.lt_trans hm2k hpow⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Nat.succ_pos m, hm2k⟩⟩, by dsimp only; omega⟩
    have hs2 : (∑ u ∈ Finset.univ.filter (fun u : Fin (2 ^ n) => 0 < u.1 ∧ u.1 < 2 ^ k), f u) =
        ((2 ^ k - 1 : ℕ) : ℚ) * (1 / (2 : ℚ) ^ k) := by
      calc
        _ = ∑ _u ∈ Finset.univ.filter (fun u : Fin (2 ^ n) => 0 < u.1 ∧ u.1 < 2 ^ k),
              ((1 : ℚ) / (2 : ℚ) ^ k) := by
            refine Finset.sum_congr rfl fun u hu => ?_
            have h := (Finset.mem_filter.mp hu).2
            have h0 : u.1 ≠ 0 := by omega
            simp only [f, h0, h.2, ↓reduceIte]
        _ = ((2 ^ k - 1 : ℕ) : ℚ) * (1 / (2 : ℚ) ^ k) := by
            rw [Finset.sum_const, nsmul_eq_mul, hfmid]
    rw [hs1, hs2, hs3, hs4]
    have hcast : ((2 ^ k - 1 : ℕ) : ℚ) = (2 : ℚ) ^ k - 1 := by
      rw [Nat.cast_sub h2k_pos]; simp
    rw [hcast]
    have h2ne : (2 : ℚ) ^ k ≠ 0 := by positivity
    field_simp [h2ne]
    ring

/-- `cyclicShiftCounterexSource n k hk` has min-entropy at least `k`. -/
theorem cyclicShiftCounterexSource_hasMinEntropy (n k : Nat) (hk : k < n) :
    HasMinEntropy (cyclicShiftCounterexSource n k hk) k := by
  intro x
  dsimp only [cyclicShiftCounterexSource]
  have h2pos : (0 : ℚ) ≤ (2 : ℚ) ^ k := by positivity
  split_ifs
  · rw [one_div, one_div]; exact inv_anti₀ (by positivity) (by linarith)
  · exact le_rfl
  · rw [one_div, one_div]; exact inv_anti₀ (by positivity) (by linarith)
  · positivity

/-- **Nuclear Disproof No. 2 (`refute_published_theorem2_threshold`, `[AGORS20-E4]`):**
For **EVERY `n > k ≥ 1`** at the published `Theorem 2` threshold `ε = 1 / (2 * (1 + 2^k))`,
`cyclicShiftExt n k ε` FAILS to be a `(k, ε)`-somewhere extractor (`tvDist ≥ 2^{-k-1} > ε` across
ALL `E + 1` seeds), whereas at the repaired threshold `ε' = 2^{-k-1}` it succeeds. -/
theorem refute_published_theorem2_threshold (n k : Nat) (hk1 : 1 ≤ k) (hkn : k < n) :
    let ε := (1 : ℚ) / (2 * (1 + (2 : ℚ) ^ k))
    let ε' := (1 : ℚ) / (2 * (2 : ℚ) ^ k)
    ¬ IsSomewhereExtractor (cyclicShiftExt n k ε) k ε ∧
      IsSomewhereExtractor (cyclicShiftExt n k ε') k ε' := by
  intro ε ε'
  refine ⟨?_, agors20_theorem2_cyclic_shift_somewhere_ext le_rfl⟩
  intro hsome
  let X := cyclicShiftCounterexSource n k hkn
  obtain ⟨i, hi⟩ := hsome X (cyclicShiftCounterexSource_hasMinEntropy n k hkn)
  let E : Nat := cyclicShiftE n k ε
  have hE_gt : 2 ^ n < E := by
    have hval : (2 : ℚ) ^ n / (2 * (2 : ℚ) ^ k * ε) =
        (2 : ℚ) ^ n + (2 : ℚ) ^ (n - k) := by
      have hsplit : n = k + (n - k) := by omega
      have hpow : (2 : ℚ) ^ n = (2 : ℚ) ^ k * (2 : ℚ) ^ (n - k) := by
        conv_lhs => rw [hsplit, pow_add]
      dsimp only [ε]
      have h2k : (2 : ℚ) ^ k ≠ 0 := by positivity
      have h12k : 1 + (2 : ℚ) ^ k ≠ 0 := by positivity
      rw [hpow]
      field_simp [h2k, h12k]
      ring
    have h2nk : (2 : ℚ) ≤ (2 : ℚ) ^ (n - k) := by
      have h1 : 1 ≤ n - k := by omega
      have : (2 : ℕ) ^ 1 ≤ 2 ^ (n - k) := Nat.pow_le_pow_right (by norm_num) h1
      exact_mod_cast this
    have hlt : ((2 ^ n : ℕ) : ℚ) < (E : ℚ) := by
      have hc : (2 : ℚ) ^ n / (2 * (2 : ℚ) ^ k * ε) ≤ (E : ℚ) := Nat.le_ceil _
      rw [hval] at hc
      push_cast
      linarith
    exact_mod_cast hlt
  have hnowrap : ∀ x : Fin n → Bool, Trev01WeakDesignAndECCCore.bitsToNat x ≤ 2 ^ k →
      (Trev01WeakDesignAndECCCore.bitsToNat x + i.1) % (2 * E) =
        Trev01WeakDesignAndECCCore.bitsToNat x + i.1 := by
    intro x hx
    apply Nat.mod_eq_of_lt
    have h2kn : 2 ^ k < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) hkn
    have hi_le : i.1 ≤ E := Nat.lt_succ_iff.mp i.isLt
    omega
  have htv_eq : tvDist (seedOutDist (cyclicShiftExt n k ε) X i) (unifDist Bool) =
      |2 * (∑ x : Fin n → Bool, if cyclicShiftExt n k ε x i = false then X.p x else 0) - 1| / 2 := by
    rw [tvDist_bool_unif_eq_abs_expect_sgn, expect_seedOutDist_sgn]
    have hsum : (∑ x : Fin n → Bool, X.p x * sgnBool (cyclicShiftExt n k ε x i)) =
        2 * (∑ x : Fin n → Bool, if cyclicShiftExt n k ε x i = false then X.p x else 0) - 1 := by
      have h1 : (∑ x : Fin n → Bool, X.p x) = 1 := X.sum_one
      have hterm : ∀ x : Fin n → Bool,
          X.p x * sgnBool (cyclicShiftExt n k ε x i) =
          2 * (if cyclicShiftExt n k ε x i = false then X.p x else 0) - X.p x := by
        intro x
        by_cases hc : cyclicShiftExt n k ε x i = false
        · simp [hc, sgnBool]; ring
        · simp [hc, sgnBool]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, h1]
    rw [hsum]
  let s : Nat := E - i.1
  have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  have hPfalse :
      (∑ x : Fin n → Bool, if cyclicShiftExt n k ε x i = false then X.p x else 0) =
      if s = 0 then 0
      else if 2 ^ k < s then 1
      else ((2 * (s : ℚ) - 1) / (2 * (2 : ℚ) ^ k)) := by
    let e := Trev01WeakDesignAndECCCore.bitsEquivFin n
    have hpow_kn : 2 ^ k < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) hkn
    have hre : (∑ x : Fin n → Bool, if cyclicShiftExt n k ε x i = false then X.p x else 0) =
        ∑ u : Fin (2 ^ n), if u.1 ≤ 2 ^ k ∧ u.1 < s then X.p (e.symm u) else 0 := by
      have hleft : (∑ x : Fin n → Bool, if cyclicShiftExt n k ε x i = false then X.p x else 0) =
          ∑ x : Fin n → Bool, if Trev01WeakDesignAndECCCore.bitsToNat x ≤ 2 ^ k ∧
              Trev01WeakDesignAndECCCore.bitsToNat x < s then X.p x else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : Trev01WeakDesignAndECCCore.bitsToNat x ≤ 2 ^ k
        · have hnw := hnowrap x hx
          have hiff : cyclicShiftExt n k ε x i = false ↔ Trev01WeakDesignAndECCCore.bitsToNat x < s := by
            unfold cyclicShiftExt
            dsimp only
            rw [hnw]
            simp only [decide_eq_false_iff_not, not_le]
            exact ⟨fun h => by omega, fun h => by omega⟩
          by_cases hc : cyclicShiftExt n k ε x i = false
          · simp [hx, hc, hiff.mp hc]
          · have hns : ¬ (Trev01WeakDesignAndECCCore.bitsToNat x < s) := fun h => hc (hiff.mpr h)
            simp [hx, hc, hns]
        · have hp0 : X.p x = 0 := by
            dsimp only [X, cyclicShiftCounterexSource]
            have h0 : Trev01WeakDesignAndECCCore.bitsToNat x ≠ 0 := by omega
            have hlt : ¬ (Trev01WeakDesignAndECCCore.bitsToNat x < 2 ^ k) := by omega
            have heq : Trev01WeakDesignAndECCCore.bitsToNat x ≠ 2 ^ k := by omega
            simp [h0, hlt, heq]
          simp [hx, hp0]
      rw [hleft, ← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hu_eq : Trev01WeakDesignAndECCCore.bitsToNat (e.symm u) = u.1 :=
        congrArg Fin.val (Trev01WeakDesignAndECCCore.bitsToFin_finToBits u)
      rw [hu_eq]
    rw [hre]
    by_cases hs0 : s = 0
    · simp [hs0]
    · by_cases hsk : 2 ^ k < s
      · simp only [hs0, ↓reduceIte, hsk]
        rw [← X.sum_one, ← Equiv.sum_comp e.symm]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hu_eq : Trev01WeakDesignAndECCCore.bitsToNat (e.symm u) = u.1 :=
          congrArg Fin.val (Trev01WeakDesignAndECCCore.bitsToFin_finToBits u)
        by_cases hle : u.1 ≤ 2 ^ k
        · have hlt : u.1 < s := lt_of_le_of_lt hle hsk
          simp [hle, hlt]
        · have hp0 : X.p (e.symm u) = 0 := by
            dsimp only [X, cyclicShiftCounterexSource]
            rw [hu_eq]
            have h0 : u.1 ≠ 0 := by omega
            have hlt : ¬ (u.1 < 2 ^ k) := by omega
            have heq : u.1 ≠ 2 ^ k := by omega
            simp [h0, hlt, heq]
          simp [hle, hp0]
      · simp only [hs0, ↓reduceIte, hsk]
        have hs_pos : 1 ≤ s := Nat.pos_of_ne_zero hs0
        have hs_le : s ≤ 2 ^ k := Nat.le_of_not_lt hsk
        have hpart :
            (∑ u : Fin (2 ^ n), if u.1 ≤ 2 ^ k ∧ u.1 < s then X.p (e.symm u) else 0) =
            (1 : ℚ) / (2 * (2 : ℚ) ^ k) +
              ((s - 1 : ℕ) : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ k) := by
          have hterm : ∀ u : Fin (2 ^ n),
              (if u.1 ≤ 2 ^ k ∧ u.1 < s then X.p (e.symm u) else 0) =
              (if u.1 = 0 then (1 : ℚ) / (2 * (2 : ℚ) ^ k) else 0) +
              (if 0 < u.1 ∧ u.1 < s then (1 : ℚ) / (2 : ℚ) ^ k else 0) := by
            intro u
            have hu_eq : Trev01WeakDesignAndECCCore.bitsToNat (e.symm u) = u.1 :=
              congrArg Fin.val (Trev01WeakDesignAndECCCore.bitsToFin_finToBits u)
            by_cases h0 : u.1 = 0
            · have hs0_pos : 0 < s := Nat.pos_of_ne_zero hs0
              simp only [h0, Nat.zero_le, hs0_pos, true_and, lt_self_iff_false, false_and, ↓reduceIte, add_zero]
              dsimp only [X, cyclicShiftCounterexSource]
              rw [hu_eq]
              simp only [h0, ↓reduceIte]
            · have hpos : 0 < u.1 := Nat.pos_of_ne_zero h0
              by_cases hlt : u.1 < s
              · have hle : u.1 ≤ 2 ^ k := by omega
                have hltk : u.1 < 2 ^ k := by omega
                simp only [hle, hlt, and_self, ↓reduceIte, h0, hpos, zero_add]
                dsimp only [X, cyclicShiftCounterexSource]
                rw [hu_eq]
                simp only [h0, hltk, ↓reduceIte]
              · have hnot : ¬ (0 < u.1 ∧ u.1 < s) := by omega
                have hnot1 : ¬ (u.1 ≤ 2 ^ k ∧ u.1 < s) := by omega
                simp only [hnot, hnot1, h0, ↓reduceIte, add_zero]
          have hsum_add :
              (∑ u : Fin (2 ^ n), if u.1 ≤ 2 ^ k ∧ u.1 < s then X.p (e.symm u) else 0) =
              ∑ u : Fin (2 ^ n),
                ((if u.1 = 0 then (1 : ℚ) / (2 * (2 : ℚ) ^ k) else 0) +
                 (if 0 < u.1 ∧ u.1 < s then (1 : ℚ) / (2 : ℚ) ^ k else 0)) :=
            Finset.sum_congr rfl fun u _ => hterm u
          rw [hsum_add, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
          have hf0 : Finset.univ.filter (fun u : Fin (2 ^ n) => u.1 = 0) =
              {⟨0, Nat.pos_of_ne_zero (by positivity)⟩} := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
          have hfmid :
              (Finset.univ.filter (fun u : Fin (2 ^ n) => 0 < u.1 ∧ u.1 < s)).card = s - 1 := by
            refine (Finset.card_bij (fun (u : Fin (2 ^ n)) _ => u.1 - 1) ?_ ?_ ?_).trans
              (Finset.card_range (s - 1))
            · intro u hu; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hu).2; omega)
            · intro u₁ hu₁ u₂ hu₂ heq
              have := (Finset.mem_filter.mp hu₁).2
              have := (Finset.mem_filter.mp hu₂).2
              exact Fin.ext (by omega)
            · intro m hm
              have hm' := Finset.mem_range.mp hm
              have hms : m + 1 < s := by omega
              exact ⟨⟨m + 1, Nat.lt_trans hms (Nat.lt_of_le_of_lt hs_le hpow_kn)⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Nat.succ_pos m, hms⟩⟩, by dsimp only; omega⟩
          rw [hf0, Finset.sum_singleton, Finset.sum_const, nsmul_eq_mul, hfmid]
        rw [hpart]
        have hcast : ((s - 1 : ℕ) : ℚ) = (s : ℚ) - 1 := by rw [Nat.cast_sub hs_pos]; simp
        rw [hcast]
        have h2ne : (2 : ℚ) ^ k ≠ 0 := by positivity
        field_simp [h2ne]
        ring
  have htv_ge : (1 : ℚ) / (2 * (2 : ℚ) ^ k) ≤
      tvDist (seedOutDist (cyclicShiftExt n k ε) X i) (unifDist Bool) := by
    rw [htv_eq, hPfalse]
    split_ifs with hs0 hsk
    · have h2k : (1 : ℚ) ≤ (2 : ℚ) ^ k := by exact_mod_cast h2k_pos
      have hdiv : (1 : ℚ) / (2 * (2 : ℚ) ^ k) ≤ 1 / 2 := by
        rw [one_div, one_div]; exact inv_anti₀ (by norm_num) (by linarith)
      exact le_trans hdiv (by norm_num : (1 : ℚ) / 2 ≤ |2 * (0 : ℚ) - 1| / 2)
    · have h2k : (1 : ℚ) ≤ (2 : ℚ) ^ k := by exact_mod_cast h2k_pos
      have hdiv : (1 : ℚ) / (2 * (2 : ℚ) ^ k) ≤ 1 / 2 := by
        rw [one_div, one_div]; exact inv_anti₀ (by norm_num) (by linarith)
      exact le_trans hdiv (by norm_num : (1 : ℚ) / 2 ≤ |2 * (1 : ℚ) - 1| / 2)
    · have h2ne : (2 : ℚ) ^ k ≠ 0 := by positivity
      have heq : 2 * ((2 * (s : ℚ) - 1) / (2 * (2 : ℚ) ^ k)) - 1 =
          ((2 * ((s : ℤ) : ℚ) - 1 - (((2 ^ k : ℕ) : ℤ) : ℚ)) : ℚ) / (2 : ℚ) ^ k := by
        push_cast
        field_simp [h2ne]
      rw [heq, abs_div, abs_of_pos (by positivity : 0 < (2 : ℚ) ^ k)]
      have hdiv : (1 : ℚ) ≤ |2 * ((s : ℤ) : ℚ) - 1 - (((2 ^ k : ℕ) : ℤ) : ℚ)| := by
        have h2dvd : 2 ∣ 2 ^ k := ⟨2 ^ (k - 1), by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]⟩
        rcases h2dvd with ⟨q, hq⟩
        have hm_ne : (2 * (s : ℤ) - 1 - ((2 ^ k : ℕ) : ℤ)) ≠ 0 := by
          rw [hq]; push_cast; omega
        have hm_abs : (1 : ℤ) ≤ |2 * (s : ℤ) - 1 - ((2 ^ k : ℕ) : ℤ)| := Int.one_le_abs hm_ne
        have hm_q := (Int.cast_le (R := ℚ)).mpr hm_abs
        rw [Int.cast_one, Int.cast_abs, Int.cast_sub, Int.cast_sub, Int.cast_mul,
          Int.cast_ofNat] at hm_q
        exact hm_q
      have hle := div_le_div_of_nonneg_right hdiv (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ k)
      have hpow2 : ((1 : ℚ) / (2 : ℚ) ^ k) / 2 = 1 / (2 * (2 : ℚ) ^ k) := by
        field_simp [h2ne]
      linarith
  have hstrict : ε < (1 : ℚ) / (2 * (2 : ℚ) ^ k) := by
    dsimp only [ε]
    rw [one_div, one_div]
    exact inv_strictAnti₀ (by positivity) (by linarith)
  linarith

end CyclicShiftSomewhereExt

/-! ## Section 2: Random-Function Lower Bounds (`Theorems 3 & 6`, `Lemmas 8–9`, `[AGORS20-E6]`) -/

section RandomFunctionLowerBounds

open Classical in
/-- Function space `(Fin n → Bool) → Fin D → Bool` representing candidates
`F : {0, 1}^n × Fin D → {0, 1}`. -/
abbrev FuncSpace (n D : Nat) : Type := (Fin n → Bool) → Fin D → Bool

/-- General independence / product-moment identity for uniform random functions `f : ι → β`:
if each coordinate `a : ι` accepts at most fraction `p` of `β`, then
`HasAllSubsetProdBound (unifProbDist (ι → β)) (fun j f => E (e j) (f (e j))) p`. -/
private theorem unifProbDist_pi_hasAllSubsetProdBound {m : Nat} {ι β : Type}
    [Fintype ι] [Fintype β] [DecidableEq ι] [Nonempty β]
    (e : Fin m ≃ ι) (E : ι → β → Bool) {p : ℝ} (_hp0 : 0 ≤ p)
    (hp_le : ∀ a : ι,
      ((Finset.univ.filter fun b : β => E a b = true).card : ℝ) / (Fintype.card β : ℝ) ≤ p) :
    IK10MomentMethodChernoffCore.HasAllSubsetProdBound
      (IK10MomentMethodChernoffCore.unifProbDist (ι → β))
      (fun j f => E (e j) (f (e j))) p := by
  intro S
  let S' : Finset ι := S.image e
  let g : ι → β → ℝ := fun a b =>
    if a ∈ S' then IK10MomentMethodChernoffCore.boolInd (E a b) else 1
  have hprod_eq : ∀ f : ι → β,
      IK10MomentMethodChernoffCore.subsetProd (fun j f' => E (e j) (f' (e j))) S f =
        ∏ a : ι, g a (f a) := by
    intro f
    unfold IK10MomentMethodChernoffCore.subsetProd
    have hsplit : (∏ a : ι, g a (f a)) = ∏ a ∈ S', g a (f a) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a => a ∈ S') (fun a => g a (f a))]
      have h1 : (Finset.univ.filter fun a => a ∈ S') = S' := by
        ext a; simp
      have h2 : ∏ a ∈ Finset.univ.filter (fun a => ¬ a ∈ S'), g a (f a) = 1 :=
        Finset.prod_eq_one fun a ha => by simp [g, (Finset.mem_filter.mp ha).2]
      rw [h1, h2, mul_one]
    rw [hsplit, Finset.prod_image (fun _ _ _ _ h => e.injective h)]
    refine Finset.prod_congr rfl fun j hj => ?_
    have him : e j ∈ S' := Finset.mem_image_of_mem e hj
    simp [g, him]
  unfold IK10MomentMethodChernoffCore.expect IK10MomentMethodChernoffCore.unifProbDist
  dsimp only
  simp_rw [hprod_eq, ← Finset.mul_sum]
  rw [← Fintype.prod_sum]
  have hcard : (Fintype.card (ι → β) : ℝ)⁻¹ =
      ∏ _a : ι, ((Fintype.card β : ℝ)⁻¹) := by
    rw [Fintype.card_fun, Nat.cast_pow, ← inv_pow, Finset.prod_const, Finset.card_univ]
  rw [hcard, ← Finset.prod_mul_distrib]
  have hfac : ∀ a : ι,
      (Fintype.card β : ℝ)⁻¹ * ∑ b : β, g a b ≤ if a ∈ S' then p else 1 := by
    intro a
    by_cases ha : a ∈ S'
    · simp only [ha, ↓reduceIte]
      have hsum_b : ∑ b : β, g a b =
          ((Finset.univ.filter fun b : β => E a b = true).card : ℝ) := by
        have hg : ∀ b : β, g a b = IK10MomentMethodChernoffCore.boolInd (E a b) := fun b => by
          simp [g, ha]
        simp_rw [hg]
        unfold IK10MomentMethodChernoffCore.boolInd
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum_b, mul_comm, ← div_eq_mul_inv]
      exact hp_le a
    · simp only [ha, ↓reduceIte]
      have hsum_b : ∑ b : β, g a b = (Fintype.card β : ℝ) := by
        simp [g, ha]
      have hB : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [hsum_b, inv_mul_cancel₀ hB]
  have hprod_le : (∏ a : ι, ((Fintype.card β : ℝ)⁻¹ * ∑ b : β, g a b)) ≤
      ∏ a : ι, (if a ∈ S' then p else 1) := by
    refine Finset.prod_le_prod₀ (fun a _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun b _ => ?_))
      fun a _ => hfac a
    dsimp only [g]; split_ifs <;> [exact IK10MomentMethodChernoffCore.boolInd_nonneg _; exact zero_le_one]
  have hrhs : ∏ a : ι, (if a ∈ S' then p else 1) = p ^ S.card := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a => a ∈ S')]
    have h1 : (Finset.univ.filter fun a => a ∈ S') = S' := by ext a; simp
    have h2 : ∏ a ∈ Finset.univ.filter (fun a => ¬ a ∈ S'), (if a ∈ S' then p else 1) = 1 :=
      Finset.prod_eq_one fun a ha => by simp [(Finset.mem_filter.mp ha).2]
    rw [h1, h2, mul_one]
    have h3 : ∏ a ∈ S', (if a ∈ S' then p else 1) = ∏ _a ∈ S', p :=
      Finset.prod_congr rfl fun a ha => by simp [ha]
    rw [h3, Finset.prod_const, Finset.card_image_of_injective S e.injective]
  exact le_trans hprod_le (le_of_eq hrhs)

/-- Elementary lower bound `δ / 8 ≤ klDiv (δ / 2) δ` for all `0 < δ < 1`
(AGORS '20 Footnote 5 multiplicative Chernoff lower-tail constant, via `8 / 3 ≤ exp 1`). -/
theorem one_eighth_mul_le_klDiv_half {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ / 8 ≤ IK10MomentMethodChernoffCore.klDiv (δ / 2) δ := by
  have hlog2_le : Real.log 2 ≤ 3 / 4 := by
    have he1 : (8 : ℝ) / 3 ≤ Real.exp 1 := by
      have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
      norm_num at hsum
      linarith
    have hpow : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 3 := by
      have h83 : (2 : ℝ) ^ 4 ≤ ((8 : ℝ) / 3) ^ 3 := by norm_num
      exact le_trans h83 (pow_le_pow_left₀ (by norm_num) he1 3)
    have hexp3 : (2 : ℝ) ^ 4 ≤ Real.exp 3 := by
      have he : (Real.exp 1) ^ 3 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      linarith
    have hlog4 : 4 * Real.log 2 ≤ 3 := by
      calc
        4 * Real.log 2 = Real.log ((2 : ℝ) ^ 4) := by rw [Real.log_pow]; norm_num
        _ ≤ Real.log (Real.exp 3) := Real.log_le_log (by positivity) hexp3
        _ = 3 := Real.log_exp 3
    linarith
  unfold IK10MomentMethodChernoffCore.klDiv
  have h1 : (δ / 2) * Real.log ((δ / 2) / δ) = -(δ / 2) * Real.log 2 := by
    have hδ_ne : δ ≠ 0 := ne_of_gt hδ0
    rw [show (δ / 2) / δ = (2 : ℝ)⁻¹ by field_simp [hδ_ne], Real.log_inv]
    ring
  have h2 : δ / 2 ≤ (1 - δ / 2) * Real.log ((1 - δ / 2) / (1 - δ)) := by
    have hpos : 0 < (1 - δ / 2) / (1 - δ) := div_pos (by linarith) (by linarith)
    have hlog := Real.one_sub_inv_le_log_of_pos hpos
    have h1d2_pos : 0 < 1 - δ / 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt h1d2_pos)
    have hinv : 1 - ((1 - δ / 2) / (1 - δ))⁻¹ = (δ / 2) / (1 - δ / 2) := by
      have h1d : 1 - δ ≠ 0 := by linarith
      have h2d : 2 - δ ≠ 0 := by linarith
      field_simp [h1d, h2d]
      ring
    rw [hinv] at hmul
    have hcancel : (1 - δ / 2) * ((δ / 2) / (1 - δ / 2)) = δ / 2 := by
      have h2d : 2 - δ ≠ 0 := by linarith
      field_simp [h2d]
    linarith
  rw [h1]
  have hmul2 : -(δ / 2) * (3 / 4 : ℝ) ≤ -(δ / 2) * Real.log 2 := by
    have : (δ / 2) * Real.log 2 ≤ (δ / 2) * (3 / 4) :=
      mul_le_mul_of_nonneg_left hlog2_le (by linarith)
    linarith
  linarith

/-- Candidate low-weight input subset `X_F = {x | hammingDistBool (F x) 0 ≤ t}` for `Lemmas 8 & 9`. -/
def randomFuncBadSet (n D t : Nat) (F : FuncSpace n D) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x : Fin n → Bool => hammingDistBool (F x) (fun _ => false) ≤ t

/-- **`Lemma 8` (`randomFunc_badSet_size_prob`):**
For `D > 0`, `0 < γ ≤ 1/2`, `6 ≤ γ² * D`, and `t = Nat.floor ((1 - γ) * D / 2)`, setting
`q₀ = hammingBallVol D t / 2 ^ D`, a uniformly random function `F` satisfies
`Pr[(randomFuncBadSet n D t F).card ≤ (q₀ / 2) * 2 ^ n] ≤ exp(-2 ^ n * q₀ / 8)`. -/
theorem randomFunc_badSet_size_prob (n D : Nat) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) (hDγ : 6 ≤ γ ^ 2 * (D : ℝ)) :
    let t := Nat.floor ((1 - γ) * (D : ℝ) / 2)
    let q₀ : ℝ := (hammingBallVol D t : ℝ) / (2 : ℝ) ^ D
    IK10MomentMethodChernoffCore.probEvent
        (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n D))
        (fun F => ((randomFuncBadSet n D t F).card : ℝ) ≤ (q₀ / 2) * (2 : ℝ) ^ n) ≤
      Real.exp (-((2 : ℝ) ^ n * q₀ / 8)) := by
  intro t q₀
  have hγsq_le : γ ^ 2 ≤ 1 / 4 := by nlinarith
  have hD_ge24R : (24 : ℝ) ≤ (D : ℝ) := by nlinarith
  have hD_pos : 0 < D := by
    have : 24 ≤ D := by exact_mod_cast hD_ge24R
    omega
  have ht_lt_D : t < D := by
    have h1 : (t : ℝ) ≤ (1 - γ) * (D : ℝ) / 2 :=
      Nat.floor_le (by nlinarith : 0 ≤ (1 - γ) * (D : ℝ) / 2)
    have hlt : (t : ℝ) < (D : ℝ) := by nlinarith
    exact_mod_cast hlt
  have hq₀_pos : 0 < q₀ := by
    have hv := hammingBallVol_pos D t
    positivity
  have hq₀_lt1 : q₀ < 1 := by
    have hmem : (fun _ : Fin D => true) ∉ hammingBall t (fun _ => false) := by
      rw [mem_hammingBall]
      have hd : hammingDistBool (fun _ : Fin D => true) (fun _ => false) = D := by
        unfold hammingDistBool; simp
      rw [hd]
      omega
    have hlt : (hammingBall t (fun _ => false)).card < (Finset.univ : Finset (Fin D → Bool)).card :=
      Finset.card_lt_card (Finset.ssubset_univ_iff.mpr (fun h => by
        have hm := Finset.mem_univ (fun _ : Fin D => true)
        rw [← h] at hm
        exact hmem hm))
    rw [hammingBall_card_eq_vol] at hlt
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hlt
    have hltR : (hammingBallVol D t : ℝ) < (2 : ℝ) ^ D := by exact_mod_cast hlt
    exact (div_lt_one (by positivity)).mpr hltR
  let e : Fin (2 ^ n) ≃ (Fin n → Bool) := (Trev01WeakDesignAndECCCore.bitsEquivFin n).symm
  let E : (Fin n → Bool) → (Fin D → Bool) → Bool :=
    fun _ a => !decide (a ∈ hammingBall t (fun _ => false))
  have hbound : IK10MomentMethodChernoffCore.HasAllSubsetProdBound
      (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n D))
      (fun j F => E (e j) (F (e j))) (1 - q₀) := by
    refine unifProbDist_pi_hasAllSubsetProdBound e E (by linarith) fun a => ?_
    have hcomp : (Finset.univ.filter fun b : Fin D → Bool => E a b = true).card =
        2 ^ D - hammingBallVol D t := by
      have h1 : (Finset.univ.filter fun b : Fin D → Bool => b ∉ hammingBall t (fun _ => false)) =
          Finset.univ \ hammingBall t (fun _ => false) := by
        ext b; simp
      have hfilt : (Finset.univ.filter fun b : Fin D → Bool => E a b = true) =
          Finset.univ.filter fun b : Fin D → Bool => b ∉ hammingBall t (fun _ => false) := by
        ext b; simp [E]
      rw [hfilt, h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hammingBall_card_eq_vol]
    have hvol_le : hammingBallVol D t ≤ 2 ^ D := hammingBallVol_le_two_pow D t
    rw [hcomp]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [Nat.cast_sub hvol_le]
    push_cast
    have h2ne : (2 : ℝ) ^ D ≠ 0 := by positivity
    dsimp only [q₀]
    field_simp [h2ne]
    exact le_rfl
  let X : Fin (2 ^ n) → FuncSpace n D → Bool :=
    fun j F => decide (F (e j) ∈ hammingBall t (fun _ => false))
  have hcomp_eq : (fun j F => !X j F) = (fun j F => E (e j) (F (e j))) := rfl
  rw [← hcomp_eq] at hbound
  have hkl := IK10MomentMethodChernoffCore.ik10_chernoff_kl_lower
    (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n D)) X
    (γ := q₀ / 2) (δ := q₀) (by positivity) (by linarith) hq₀_lt1 hbound
  have hhit : ∀ F : FuncSpace n D,
      IK10MomentMethodChernoffCore.hitCount X F = (randomFuncBadSet n D t F).card := by
    intro F
    unfold IK10MomentMethodChernoffCore.hitCount IK10MomentMethodChernoffCore.hitSet randomFuncBadSet
    refine Finset.card_bij (fun j _ => e j) ?_ ?_ ?_
    · intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      simp only [X, decide_eq_true_eq, mem_hammingBall] at hj'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩
    · intro j₁ _ j₂ _ heq; exact e.injective heq
    · intro x hx
      have hx' := (Finset.mem_filter.mp hx).2
      refine ⟨e.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply x⟩
      simp only [X, Equiv.apply_symm_apply, decide_eq_true_eq, mem_hammingBall]
      exact hx'
  have hev_eq :
      IK10MomentMethodChernoffCore.probEvent
        (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n D))
        (fun F => ((randomFuncBadSet n D t F).card : ℝ) ≤ (q₀ / 2) * (2 : ℝ) ^ n) =
      IK10MomentMethodChernoffCore.probEvent
        (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n D))
        (fun F => (IK10MomentMethodChernoffCore.hitCount X F : ℝ) ≤ (q₀ / 2) * ((2 ^ n : ℕ) : ℝ)) := by
    congr 1
    funext F
    rw [hhit F]
    push_cast
    rfl
  rw [hev_eq]
  refine le_trans hkl (Real.exp_le_exp.mpr ?_)
  have hdiv8 := one_eighth_mul_le_klDiv_half hq₀_pos hq₀_lt1
  have h2n_nn : (0 : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hdiv8 h2n_nn
  rw [Nat.cast_pow, Nat.cast_ofNat] at hmul ⊢
  linarith only [hmul]

/-- Symmetric coordinate fraction inside `hammingBall t 0`:
for every `D ≥ 1`, `t ≤ D`, and `i : Fin D`, at least `(D - t) / D` of points in `hammingBall t 0`
have coordinate `i` equal to `false`. -/
private theorem hammingBall_coord_false_count_ge {D t : Nat} (_hD : 1 ≤ D) (ht : t ≤ D) (i : Fin D) :
    (D - t) * hammingBallVol D t ≤
      D * (Finset.univ.filter fun a : ↑(hammingBall t (fun _ => false)) => a.1 i = false).card := by
  have hconst : ∀ j : Fin D,
      (Finset.univ.filter fun a : ↑(hammingBall t (fun _ => false)) => a.1 j = false).card =
      (Finset.univ.filter fun a : ↑(hammingBall t (fun _ => false)) => a.1 i = false).card := by
    intro j
    let swapVec : (Fin D → Bool) → (Fin D → Bool) := fun a r => a (Equiv.swap i j r)
    have hdist : ∀ a : Fin D → Bool,
        hammingDistBool (swapVec a) (fun _ => false) = hammingDistBool a (fun _ => false) := by
      intro a
      unfold hammingDistBool
      refine Finset.card_bij (fun r _ => Equiv.swap i j r) ?_ ?_ ?_
      · intro r hr
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
      · intro r₁ _ r₂ _ heq; exact (Equiv.swap i j).injective heq
      · intro r hr
        refine ⟨Equiv.swap i j r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Equiv.swap_apply_self i j r⟩
        dsimp only [swapVec]
        rw [Equiv.swap_apply_self]
        exact (Finset.mem_filter.mp hr).2
    refine Finset.card_bij
      (fun a _ => ⟨swapVec a.1, mem_hammingBall.mpr (by rw [hdist]; exact mem_hammingBall.mp a.2)⟩)
      ?_ ?_ ?_
    · intro a ha
      have ha' := (Finset.mem_filter.mp ha).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [swapVec]
      rw [Equiv.swap_apply_left]
      exact ha'
    · intro a₁ _ a₂ _ heq
      have hvec : swapVec a₁.1 = swapVec a₂.1 := congrArg Subtype.val heq
      apply Subtype.ext
      funext r
      have hr := congrFun hvec (Equiv.swap i j r)
      dsimp only [swapVec] at hr
      simpa [Equiv.swap_apply_self] using hr
    · intro b hb
      have hb' := (Finset.mem_filter.mp hb).2
      refine ⟨⟨swapVec b.1, mem_hammingBall.mpr (by rw [hdist]; exact mem_hammingBall.mp b.2)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · dsimp only [swapVec]
        rw [Equiv.swap_apply_right]
        exact hb'
      · apply Subtype.ext
        funext r
        dsimp only [swapVec]
        simp [Equiv.swap_apply_self]
  have hsum : ∑ j : Fin D,
      (Finset.univ.filter fun a : ↑(hammingBall t (fun _ : Fin D => false)) => a.1 j = false).card =
      ∑ a : ↑(hammingBall t (fun _ : Fin D => false)),
        (D - hammingDistBool a.1 (fun _ : Fin D => false)) := by
    have h1 : ∀ j : Fin D,
        (Finset.univ.filter fun a : ↑(hammingBall t (fun _ => false)) => a.1 j = false).card =
        ∑ a : ↑(hammingBall t (fun _ => false)), if a.1 j = false then 1 else 0 := by
      intro j
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hpart : (Finset.univ.filter fun j : Fin D => a.1 j = false).card +
        (Finset.univ.filter fun j : Fin D => a.1 j ≠ false).card = D := by
      have hdisj : Disjoint
          (Finset.univ.filter fun j : Fin D => a.1 j = false)
          (Finset.univ.filter fun j : Fin D => a.1 j ≠ false) := by
        rw [Finset.disjoint_filter]
        intro j _ h1 h2; exact h2 h1
      rw [← Finset.card_union_of_disjoint hdisj]
      have hu : Finset.univ.filter (fun j : Fin D => a.1 j = false) ∪
          Finset.univ.filter (fun j : Fin D => a.1 j ≠ false) = Finset.univ := by
        ext j; by_cases h : a.1 j = false <;> simp [h]
      rw [hu, Finset.card_univ, Fintype.card_fin]
    have hcard_f : (∑ j : Fin D, if a.1 j = false then 1 else 0) =
        (Finset.univ.filter fun j : Fin D => a.1 j = false).card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hcard_f]
    unfold hammingDistBool
    dsimp only
    omega
  have hlhs : ∑ j : Fin D,
      (Finset.univ.filter fun a : ↑(hammingBall t (fun _ => false)) => a.1 j = false).card =
      D * (Finset.univ.filter fun a : ↑(hammingBall t (fun _ => false)) => a.1 i = false).card := by
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hrhs : (D - t) * hammingBallVol D t ≤
      ∑ a : ↑(hammingBall t (fun _ : Fin D => false)),
        (D - hammingDistBool a.1 (fun _ : Fin D => false)) := by
    have hcard :
        (Finset.univ : Finset ↑(hammingBall t (fun _ : Fin D => false))).card =
          hammingBallVol D t := by
      rw [Finset.card_univ, Fintype.card_coe, hammingBall_card_eq_vol]
    calc
      (D - t) * hammingBallVol D t =
          ∑ _a : ↑(hammingBall t (fun _ : Fin D => false)), (D - t) := by
            rw [Finset.sum_const, smul_eq_mul, hcard, mul_comm]
      _ ≤ ∑ a : ↑(hammingBall t (fun _ : Fin D => false)),
          (D - hammingDistBool a.1 (fun _ : Fin D => false)) := by
            refine Finset.sum_le_sum fun a _ => ?_
            have hd := mem_hammingBall.mp a.2
            omega
  omega

-- Auxiliary equivalence `Fin K ≃ ↑S` without requiring a `LinearOrder` on the ambient type.
private noncomputable def finsetEquivFin {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset α) {K : Nat} (h : S.card = K) : Fin K ≃ ↑S :=
  ((Fintype.equivFin ↑S).trans (finCongr (by rw [Fintype.card_coe, h]))).symm

/-- **`Lemma 9` (Sharp-Slack Hoeffding over Conditioned Hamming-Ball Fibers, `[AGORS20-E6]`):**
For any fixed nonempty `S : Finset (Fin n → Bool)`, `t ≤ D / 2`, `D ≥ 1`, `0 ≤ ε`, and
`ε ≤ (D / 2 - t) / D`, the conditioned event `randomFuncBadSet n D t F = S ∧ tvDist (seed i) U₁ ≤ ε`
satisfies exact factorization and Hoeffding decay
`Pr[badSet = S ∧ tvDist ≤ ε] ≤ Pr[badSet = S] * exp(-2 * ((D/2 - t)/D - ε)² * |S|)`. -/
theorem randomFunc_bad_coord_prob_given_set {n D : Nat} (hD : 1 ≤ D) (t : Nat)
    (ht : 2 * t ≤ D) (S : Finset (Fin n → Bool)) (hSne : S.Nonempty) (i : Fin D)
    {ε : ℚ} (hε0 : 0 ≤ ε) (hε_slack : (ε : ℝ) ≤ ((D : ℝ) / 2 - (t : ℝ)) / (D : ℝ)) :
    let E_bad : FuncSpace n D → Prop := fun F =>
      randomFuncBadSet n D t F = S ∧
        tvDist (seedOutDist (fun x => F x) (flatDist S hSne) i) (unifDist Bool) ≤ ε
    IK10MomentMethodChernoffCore.probEvent
        (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n D)) E_bad ≤
      IK10MomentMethodChernoffCore.probEvent
        (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n D))
        (fun F => randomFuncBadSet n D t F = S) *
        Real.exp (-2 * (((D : ℝ) / 2 - (t : ℝ)) / (D : ℝ) - (ε : ℝ)) ^ 2 * (S.card : ℝ)) := by
  intro E_bad
  let B := hammingBall t (fun _ : Fin D => false)
  let Bout : Finset (Fin D → Bool) := Finset.univ \ B
  have hBne : Nonempty ↑B := ⟨⟨fun _ => false, center_mem_hammingBall t _⟩⟩
  let eSplit : FuncSpace n D ≃ (↑S → Fin D → Bool) × ({x : Fin n → Bool // x ∉ S} → Fin D → Bool) :=
    { toFun := fun F => (fun x => F x.1, fun x => F x.1)
      invFun := fun p x => if hx : x ∈ S then p.1 ⟨x, hx⟩ else p.2 ⟨x, hx⟩
      left_inv := fun F => by funext x; by_cases hx : x ∈ S <;> simp [hx]
      right_inv := fun p => by
        ext x
        · simp [x.2]
        · simp [x.2] }
  have hbad_eq : ∀ F : FuncSpace n D,
      (randomFuncBadSet n D t F = S) ↔
        (∀ x : ↑S, F x.1 ∈ B) ∧ (∀ x : {x : Fin n → Bool // x ∉ S}, F x.1 ∈ Bout) := by
    intro F
    constructor
    · intro hEq
      refine ⟨fun x => ?_, fun x => ?_⟩
      · have hx : x.1 ∈ randomFuncBadSet n D t F := hEq.symm ▸ x.2
        exact mem_hammingBall.mpr (Finset.mem_filter.mp hx).2
      · have hnx : x.1 ∉ randomFuncBadSet n D t F := by rw [hEq]; exact x.2
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => hnx ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_hammingBall.mp hmem⟩
    · intro ⟨h1, h2⟩
      ext x
      simp only [randomFuncBadSet, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hx : x ∈ S
      · simpa [hx] using mem_hammingBall.mp (h1 ⟨x, hx⟩)
      · have hnx := (Finset.mem_sdiff.mp (h2 ⟨x, hx⟩)).2
        have hnot : ¬ (hammingDistBool (F x) (fun _ => false) ≤ t) := fun h =>
          hnx (mem_hammingBall.mpr h)
        simp [hx, hnot]
  let GoodIn := Finset.univ.filter fun f : ↑S → Fin D → Bool => ∀ x, f x ∈ B
  let GoodOut := Finset.univ.filter fun g : {x : Fin n → Bool // x ∉ S} → Fin D → Bool => ∀ x, g x ∈ Bout
  let GoodInSub := Finset.univ.filter fun f : ↑S → ↑B =>
    tvDist (seedOutDist (fun x : Fin n → Bool => if hx : x ∈ S then (f ⟨x, hx⟩).1 else fun _ => false)
      (flatDist S hSne) i) (unifDist Bool) ≤ ε
  let BadIn := Finset.univ.filter fun f : ↑S → Fin D → Bool =>
    (∀ x, f x ∈ B) ∧
      tvDist (seedOutDist (fun x : Fin n → Bool => if hx : x ∈ S then f ⟨x, hx⟩ else fun _ => false)
        (flatDist S hSne) i) (unifDist Bool) ≤ ε
  have hS_tv_indep : ∀ (f : ↑S → Fin D → Bool) (g : {x // x ∉ S} → Fin D → Bool),
      seedOutDist (fun x => eSplit.symm (f, g) x) (flatDist S hSne) i =
        seedOutDist (fun x => if hx : x ∈ S then f ⟨x, hx⟩ else fun _ => false) (flatDist S hSne) i := by
    intro f g
    ext b
    unfold seedOutDist mapDist flatDist
    dsimp only
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ S
    · simp [eSplit, hx]
    · simp [hx]
  have hcount_eq :
      (Finset.univ.filter fun F : FuncSpace n D => randomFuncBadSet n D t F = S).card =
        GoodIn.card * GoodOut.card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun F _ => eSplit F) ?_ ?_ ?_
    · intro F hF
      have hbad := (hbad_eq F).mp (Finset.mem_filter.mp hF).2
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad.2⟩⟩
    · intro F₁ _ F₂ _ heq; exact eSplit.injective heq
    · intro ⟨f, g⟩ hfg
      rcases Finset.mem_product.mp hfg with ⟨hf, hg⟩
      refine ⟨eSplit.symm (f, g), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hbad_eq _).mpr ?_⟩,
        eSplit.apply_symm_apply _⟩
      exact ⟨fun x => by simpa [eSplit, x.2] using (Finset.mem_filter.mp hf).2 x,
             fun x => by simpa [eSplit, x.2] using (Finset.mem_filter.mp hg).2 x⟩
  have hcount_bad :
      (Finset.univ.filter fun F : FuncSpace n D => E_bad F).card =
        BadIn.card * GoodOut.card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun F _ => eSplit F) ?_ ?_ ?_
    · intro F hF
      rcases (Finset.mem_filter.mp hF).2 with ⟨hS, htv⟩
      have hbad := (hbad_eq F).mp hS
      have htv' : tvDist (seedOutDist (fun x => if hx : x ∈ S then F x else fun _ => false)
          (flatDist S hSne) i) (unifDist Bool) ≤ ε := by
        have hid := hS_tv_indep (eSplit F).1 (eSplit F).2
        rw [eSplit.symm_apply_apply] at hid
        simpa [eSplit, hid] using htv
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad.1, htv'⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad.2⟩⟩
    · intro F₁ _ F₂ _ heq; exact eSplit.injective heq
    · intro ⟨f, g⟩ hfg
      rcases Finset.mem_product.mp hfg with ⟨hf, hg⟩
      have h1 := (Finset.mem_filter.mp hf).2
      have h2 := (Finset.mem_filter.mp hg).2
      refine ⟨eSplit.symm (f, g), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
        eSplit.apply_symm_apply _⟩
      · exact (hbad_eq _).mpr ⟨fun x => by simpa [eSplit, x.2] using h1.1 x,
          fun x => by simpa [eSplit, x.2] using h2 x⟩
      · rw [hS_tv_indep]; exact h1.2
  have hBadIn_bij : BadIn.card = GoodInSub.card := by
    refine Finset.card_bij (fun f hf x => ⟨f x, (Finset.mem_filter.mp hf).2.1 x⟩) ?_ ?_ ?_
    · intro f hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2.2⟩
    · intro f₁ _ f₂ _ heq
      funext x
      exact congrArg Subtype.val (congrFun heq x)
    · intro f hf
      refine ⟨fun x => (f x).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => (f x).2, ?_⟩, rfl⟩
      exact (Finset.mem_filter.mp hf).2
  have hGoodIn_card : GoodIn.card = Fintype.card (↑S → ↑B) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun f hf x => ⟨f x, (Finset.mem_filter.mp hf).2 x⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro f₁ _ f₂ _ heq; funext x; exact congrArg Subtype.val (congrFun heq x)
    · intro f _
      exact ⟨fun x => (f x).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => (f x).2⟩, rfl⟩
  let eS : Fin S.card ≃ ↑S := finsetEquivFin S rfl
  let X_in : Fin S.card → (↑S → ↑B) → Bool := fun j f => decide ((f (eS j)).1 i = false)
  let E_in : ↑S → ↑B → Bool := fun _ b => !(decide (b.1 i = false))
  have hX_in_eq : (fun j f => !X_in j f) = (fun j f => E_in (eS j) (f (eS j))) := rfl
  have hcomp_bound : IK10MomentMethodChernoffCore.HasAllSubsetProdBound
      (IK10MomentMethodChernoffCore.unifProbDist (↑S → ↑B))
      (fun j f => !X_in j f) ((t : ℝ) / (D : ℝ)) := by
    rw [hX_in_eq]
    refine unifProbDist_pi_hasAllSubsetProdBound eS E_in (by positivity) fun _ => ?_
    have hcnt := hammingBall_coord_false_count_ge hD (by omega : t ≤ D) i
    have hB_card : Fintype.card ↑B = hammingBallVol D t := by
      rw [Fintype.card_coe]; exact hammingBall_card_eq_vol t _
    have hcomp_card : (Finset.univ.filter fun b : ↑B => (!(decide (b.1 i = false))) = true).card +
        (Finset.univ.filter fun b : ↑B => b.1 i = false).card = hammingBallVol D t := by
      have hdisj : Disjoint
          (Finset.univ.filter fun b : ↑B => (!(decide (b.1 i = false))) = true)
          (Finset.univ.filter fun b : ↑B => b.1 i = false) := by
        rw [Finset.disjoint_filter]
        intro b _ h1 h2; simp [h2] at h1
      rw [← Finset.card_union_of_disjoint hdisj]
      have hu : Finset.univ.filter (fun b : ↑B => (!(decide (b.1 i = false))) = true) ∪
          Finset.univ.filter (fun b : ↑B => b.1 i = false) = Finset.univ := by
        ext b; by_cases h : b.1 i = false <;> simp [h]
      rw [hu, Finset.card_univ, hB_card]
    have hle_nat : D * (Finset.univ.filter fun b : ↑B => (!(decide (b.1 i = false))) = true).card ≤
        t * hammingBallVol D t := by
      have h1 : t * hammingBallVol D t + (D - t) * hammingBallVol D t = D * hammingBallVol D t := by
        have : t + (D - t) = D := by omega
        nlinarith
      nlinarith
    have hleR : (D : ℝ) * ((Finset.univ.filter fun b : ↑B => (!(decide (b.1 i = false))) = true).card : ℝ) ≤
        (t : ℝ) * (hammingBallVol D t : ℝ) := by exact_mod_cast hle_nat
    rw [hB_card]
    have hvol_posR : (0 : ℝ) < (hammingBallVol D t : ℝ) := Nat.cast_pos.mpr (hammingBallVol_pos D t)
    have hD_posR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    rw [div_le_div_iff₀ hvol_posR hD_posR]
    linarith
  have hD_posR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hDne : (D : ℝ) ≠ 0 := ne_of_gt hD_posR
  have hdelta_eq : 1 - (1 / 2 + ((D : ℝ) / 2 - (t : ℝ)) / (D : ℝ)) = (t : ℝ) / (D : ℝ) := by
    field_simp [hDne]; ring
  rw [← hdelta_eq] at hcomp_bound
  have hmean_ge : (1 : ℝ) / 2 + (ε : ℝ) ≤ 1 / 2 + ((D : ℝ) / 2 - (t : ℝ)) / (D : ℝ) := by linarith
  have hmean_le1 : 1 / 2 + ((D : ℝ) / 2 - (t : ℝ)) / (D : ℝ) ≤ 1 := by
    rw [hdelta_eq.symm.symm] at *
    have : 1 / 2 + ((D : ℝ) / 2 - (t : ℝ)) / (D : ℝ) = 1 - (t : ℝ) / (D : ℝ) := by
      field_simp [hDne]; ring
    rw [this]
    linarith [show (0 : ℝ) ≤ (t : ℝ) / (D : ℝ) by positivity]
  have hhoeff := IK10MomentMethodChernoffCore.ik10_hoeffding_lower
    (IK10MomentMethodChernoffCore.unifProbDist (↑S → ↑B)) X_in
    (γ := 1 / 2 + (ε : ℝ)) (δ := 1 / 2 + ((D : ℝ) / 2 - (t : ℝ)) / (D : ℝ))
    (by simpa using Rat.cast_le (K := ℝ).mpr (by linarith only [hε0] : (0 : ℚ) ≤ 1 / 2 + ε))
    hmean_ge hmean_le1 hcomp_bound
  have hsub_ev :
      IK10MomentMethodChernoffCore.probEvent
        (IK10MomentMethodChernoffCore.unifProbDist (↑S → ↑B))
        (fun f => tvDist (seedOutDist (fun x : Fin n → Bool =>
            if hx : x ∈ S then (f ⟨x, hx⟩).1 else fun _ => false)
          (flatDist S hSne) i) (unifDist Bool) ≤ ε) ≤
      IK10MomentMethodChernoffCore.probEvent
        (IK10MomentMethodChernoffCore.unifProbDist (↑S → ↑B))
        (fun f => (IK10MomentMethodChernoffCore.hitCount X_in f : ℝ) ≤
          (1 / 2 + (ε : ℝ)) * (S.card : ℝ)) := by
    refine IK10MomentMethodChernoffCore.probEvent_mono _ fun f hf => ?_
    have hhit_eq : (IK10MomentMethodChernoffCore.hitCount X_in f : ℚ) =
        ∑ x ∈ S, if (if hx : x ∈ S then (f ⟨x, hx⟩).1 else fun _ => false) i = false then 1 else 0 := by
      unfold IK10MomentMethodChernoffCore.hitCount IK10MomentMethodChernoffCore.hitSet
      have hcard_eq : (Finset.univ.filter fun j : Fin S.card => X_in j f = true).card =
          (S.filter fun x => (if hx : x ∈ S then (f ⟨x, hx⟩).1 else fun _ => false) i = false).card := by
        refine Finset.card_bij (fun j _ => (eS j).1) ?_ ?_ ?_
        · intro j hj
          have hj' := (Finset.mem_filter.mp hj).2
          simp only [X_in, decide_eq_true_eq] at hj'
          refine Finset.mem_filter.mpr ⟨(eS j).2, ?_⟩
          simp [(eS j).2, hj']
        · intro j₁ _ j₂ _ heq
          exact eS.injective (Subtype.ext heq)
        · intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxS, hfx⟩
          refine ⟨eS.symm ⟨x, hxS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · simp only [X_in, Equiv.apply_symm_apply, decide_eq_true_eq]
            simpa [hxS] using hfx
          · exact congrArg Subtype.val (Equiv.apply_symm_apply eS ⟨x, hxS⟩)
      rw [hcard_eq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hexp :
        expect (seedOutDist (fun x : Fin n → Bool =>
            if hx : x ∈ S then (f ⟨x, hx⟩).1 else fun _ => false) (flatDist S hSne) i) sgnBool =
          2 * ((IK10MomentMethodChernoffCore.hitCount X_in f : ℚ) / (S.card : ℚ)) - 1 := by
      have hfun_app : ∀ x : Fin n → Bool,
          (if hx : x ∈ S then (f ⟨x, hx⟩).1 else fun _ => false) i =
            if hx : x ∈ S then (f ⟨x, hx⟩).1 i else false := fun x => by split_ifs <;> rfl
      rw [expect_seedOutDist_sgn]
      simp_rw [hfun_app]
      have hS_posQ : (0 : ℚ) < (S.card : ℚ) := Nat.cast_pos.mpr hSne.card_pos
      have hsum_s : (∑ x : Fin n → Bool, (flatDist S hSne).p x *
          sgnBool (if hx : x ∈ S then (f ⟨x, hx⟩).1 i else false)) =
          (∑ x ∈ S, sgnBool (if hx : x ∈ S then (f ⟨x, hx⟩).1 i else false)) / (S.card : ℚ) := by
        have hrew : ∀ x : Fin n → Bool,
            (flatDist S hSne).p x * sgnBool (if hx : x ∈ S then (f ⟨x, hx⟩).1 i else false) =
            if x ∈ S then sgnBool (if hx : x ∈ S then (f ⟨x, hx⟩).1 i else false) / (S.card : ℚ) else 0 := by
          intro x
          simp only [flatDist_apply]
          split_ifs with hx
          · rw [one_div, inv_mul_eq_div]
          · simp
        rw [Finset.sum_congr rfl fun x _ => hrew x, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_div]
      rw [hsum_s]
      have hsgn_split : (∑ x ∈ S, sgnBool (if hx : x ∈ S then (f ⟨x, hx⟩).1 i else false)) =
          2 * (IK10MomentMethodChernoffCore.hitCount X_in f : ℚ) - (S.card : ℚ) := by
        rw [hhit_eq]
        have hterm : ∀ x ∈ S,
            sgnBool (if hx : x ∈ S then (f ⟨x, hx⟩).1 i else false) =
              2 * (if (if hx : x ∈ S then (f ⟨x, hx⟩).1 else fun _ => false) i = false then (1 : ℚ) else 0) - 1 := by
          intro x hx
          simp only [hx, ↓reduceDIte]
          cases (f ⟨x, hx⟩).1 i <;> norm_num [sgnBool]
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsgn_split]
      field_simp [ne_of_gt hS_posQ]
    have htv_eq :
        tvDist (seedOutDist (fun x : Fin n → Bool =>
            if hx : x ∈ S then (f ⟨x, hx⟩).1 else fun _ => false) (flatDist S hSne) i) (unifDist Bool) =
          |2 * ((IK10MomentMethodChernoffCore.hitCount X_in f : ℚ) / (S.card : ℚ)) - 1| / 2 := by
      rw [tvDist_bool_unif_eq_abs_expect_sgn, hexp]
    have hle_abs : |2 * ((IK10MomentMethodChernoffCore.hitCount X_in f : ℚ) / (S.card : ℚ)) - 1| ≤
        2 * ε := by
      have h1 : tvDist (seedOutDist (fun x : Fin n → Bool =>
          if hx : x ∈ S then (f ⟨x, hx⟩).1 else fun _ => false) (flatDist S hSne) i) (unifDist Bool) ≤ ε := hf
      linarith [htv_eq]
    have hle_top := (abs_le.mp hle_abs).2
    have hS_posQ : (0 : ℚ) < (S.card : ℚ) := Nat.cast_pos.mpr hSne.card_pos
    have hq_le : (IK10MomentMethodChernoffCore.hitCount X_in f : ℚ) ≤ (1 / 2 + ε) * (S.card : ℚ) := by
      have hdiv : (IK10MomentMethodChernoffCore.hitCount X_in f : ℚ) / (S.card : ℚ) ≤ 1 / 2 + ε := by
        linarith
      exact (div_le_iff₀ hS_posQ).mp hdiv
    have hR : ((IK10MomentMethodChernoffCore.hitCount X_in f : ℚ) : ℝ) ≤
        (((1 / 2 + ε) * (S.card : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hq_le
    push_cast at hR
    exact hR
  have hsub_prob :
      IK10MomentMethodChernoffCore.probEvent
        (IK10MomentMethodChernoffCore.unifProbDist (↑S → ↑B))
        (fun f => tvDist (seedOutDist (fun x : Fin n → Bool =>
            if hx : x ∈ S then (f ⟨x, hx⟩).1 else fun _ => false)
          (flatDist S hSne) i) (unifDist Bool) ≤ ε) ≤
      Real.exp (-2 * (((D : ℝ) / 2 - (t : ℝ)) / (D : ℝ) - (ε : ℝ)) ^ 2 * (S.card : ℝ)) := by
    have hsq : ((1 / 2 + ((D : ℝ) / 2 - (t : ℝ)) / (D : ℝ)) - (1 / 2 + (ε : ℝ))) ^ 2 =
        (((D : ℝ) / 2 - (t : ℝ)) / (D : ℝ) - (ε : ℝ)) ^ 2 := by ring
    rw [hsq] at hhoeff
    exact le_trans hsub_ev hhoeff
  have hfactor :
      IK10MomentMethodChernoffCore.probEvent
        (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n D)) E_bad =
      IK10MomentMethodChernoffCore.probEvent
        (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n D))
        (fun F => randomFuncBadSet n D t F = S) *
      IK10MomentMethodChernoffCore.probEvent
        (IK10MomentMethodChernoffCore.unifProbDist (↑S → ↑B))
        (fun f => tvDist (seedOutDist (fun x : Fin n → Bool =>
            if hx : x ∈ S then (f ⟨x, hx⟩).1 else fun _ => false)
          (flatDist S hSne) i) (unifDist Bool) ≤ ε) := by
    unfold IK10MomentMethodChernoffCore.probEvent IK10MomentMethodChernoffCore.unifProbDist
    dsimp only
    have hs_bad : (∑ F : FuncSpace n D, if E_bad F then (Fintype.card (FuncSpace n D) : ℝ)⁻¹ else 0) =
        (BadIn.card : ℝ) * (GoodOut.card : ℝ) * (Fintype.card (FuncSpace n D) : ℝ)⁻¹ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcount_bad]
      push_cast; ring
    have hs_good : (∑ F : FuncSpace n D, if randomFuncBadSet n D t F = S then
          (Fintype.card (FuncSpace n D) : ℝ)⁻¹ else 0) =
        (GoodIn.card : ℝ) * (GoodOut.card : ℝ) * (Fintype.card (FuncSpace n D) : ℝ)⁻¹ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcount_eq]
      push_cast; ring
    have hs_sub : (∑ f : ↑S → ↑B,
        if tvDist (seedOutDist (fun x : Fin n → Bool =>
            if hx : x ∈ S then (f ⟨x, hx⟩).1 else fun _ => false)
          (flatDist S hSne) i) (unifDist Bool) ≤ ε
        then (Fintype.card (↑S → ↑B) : ℝ)⁻¹ else 0) =
        (BadIn.card : ℝ) * (GoodIn.card : ℝ)⁻¹ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← hBadIn_bij, ← hGoodIn_card]
    rw [hs_bad, hs_good, hs_sub]
    have hGoodIn_pos : (0 : ℝ) < (GoodIn.card : ℝ) := by
      rw [hGoodIn_card, Fintype.card_fun]
      have hBc : 0 < Fintype.card ↑B := Fintype.card_pos
      positivity
    field_simp [ne_of_gt hGoodIn_pos]
  rw [hfactor]
  exact mul_le_mul_of_nonneg_left hsub_prob (IK10MomentMethodChernoffCore.probEvent_nonneg _ _)

private lemma probEvent_exists_mem_le {Ω ι : Type} [Fintype Ω] [DecidableEq ι]
    (D : IK10MomentMethodChernoffCore.ProbDist Ω) (s : Finset ι) (E : ι → Ω → Prop)
    [dEach : ∀ a, DecidablePred (E a)] [dTot : DecidablePred (fun ω => ∃ a ∈ s, E a ω)] :
    IK10MomentMethodChernoffCore.probEvent D (fun ω => ∃ a ∈ s, E a ω) ≤
      ∑ a ∈ s, IK10MomentMethodChernoffCore.probEvent D (E a) := by
  have hgen : ∀ (s₀ : Finset ι) (d₀ : DecidablePred (fun ω => ∃ a ∈ s₀, E a ω)),
      @IK10MomentMethodChernoffCore.probEvent Ω _ D (fun ω => ∃ a ∈ s₀, E a ω) d₀ ≤
        ∑ a ∈ s₀, IK10MomentMethodChernoffCore.probEvent D (E a) := by
    intro s₀
    induction s₀ using Finset.induction_on with
    | empty =>
        intro d₀
        simp only [Finset.notMem_empty, false_and, exists_false, Finset.sum_empty]
        unfold IK10MomentMethodChernoffCore.probEvent
        simp
    | @insert x s' hnx ih =>
        intro d₀
        let dSub : DecidablePred (fun ω => ∃ a ∈ s', E a ω) := fun _ => Classical.propDecidable _
        let dOr : DecidablePred (fun ω => E x ω ∨ ∃ a ∈ s', E a ω) :=
          fun ω => @instDecidableOr _ _ (dEach x ω) (dSub ω)
        have h1 : @IK10MomentMethodChernoffCore.probEvent Ω _ D (fun ω => ∃ a ∈ insert x s', E a ω) d₀ ≤
            @IK10MomentMethodChernoffCore.probEvent Ω _ D (fun ω => E x ω ∨ ∃ a ∈ s', E a ω) dOr := by
          refine @IK10MomentMethodChernoffCore.probEvent_mono Ω _ D _ _ d₀ dOr fun ω hω => ?_
          rcases hω with ⟨a, ha, hEa⟩
          rcases Finset.mem_insert.mp ha with rfl | has'
          · exact Or.inl hEa
          · exact Or.inr ⟨a, has', hEa⟩
        have h2 := @IK10MomentMethodChernoffCore.probEvent_or_le Ω _ D (E x)
          (fun ω => ∃ a ∈ s', E a ω) (dEach x) dSub
        have ih' := ih dSub
        rw [Finset.sum_insert hnx]
        linarith only [h1, h2, ih']
  exact hgen s dTot

open Classical in
/-- Prefix seed restriction preserves uniform distribution over `FuncSpace n D_max → FuncSpace n D`
whenever `D ≤ D_max`. -/
private theorem probEvent_funcSpace_prefix_proj {n D D_max : Nat} (hDD : D ≤ D_max)
    (E : FuncSpace n D → Prop) :
    IK10MomentMethodChernoffCore.probEvent
        (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n D)) E =
      IK10MomentMethodChernoffCore.probEvent
        (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n D_max))
        (fun F => E (fun x i => F x ⟨i.1, lt_of_lt_of_le i.isLt hDD⟩)) := by
  let proj : FuncSpace n D_max → FuncSpace n D :=
    fun F x i => F x ⟨i.1, lt_of_lt_of_le i.isLt hDD⟩
  let tail : Type := (Fin n → Bool) → Fin (D_max - D) → Bool
  let eAll : FuncSpace n D_max ≃ FuncSpace n D × tail :=
    { toFun := fun F => (proj F, fun x r => F x ⟨D + r.1, by omega⟩)
      invFun := fun p x j => if hj : j.1 < D then p.1 x ⟨j.1, hj⟩ else p.2 x ⟨j.1 - D, by omega⟩
      left_inv := fun F => by
        funext x j
        by_cases hj : j.1 < D
        · simp [proj, hj]
        · have hval : (⟨D + (j.1 - D), by omega⟩ : Fin D_max) = j := Fin.ext (by dsimp only; omega)
          simp [hj, hval]
      right_inv := fun p => by
        ext x j
        · simp [proj]
        · simp [show ¬ (D + j.1 < D) by omega] }
  let good : Finset (FuncSpace n D) := Finset.univ.filter E
  let goodMax : Finset (FuncSpace n D_max) := Finset.univ.filter (fun F => E (proj F))
  have hcardMax : goodMax.card = good.card * Fintype.card tail := by
    rw [← Finset.card_univ (α := tail), ← Finset.card_product]
    refine Finset.card_bij (fun F _ => eAll F) ?_ ?_ ?_
    · intro F hF
      have hEF : E (proj F) := (Finset.mem_filter.mp hF).2
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEF⟩, Finset.mem_univ _⟩
    · intro F₁ _ F₂ _ heq; exact eAll.injective heq
    · intro ⟨f, g⟩ hfg
      have hf := (Finset.mem_filter.mp (Finset.mem_product.mp hfg).1).2
      refine ⟨eAll.symm (f, g), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eAll.apply_symm_apply _⟩
      have hp : proj (eAll.symm (f, g)) = f := congrArg Prod.fst (eAll.apply_symm_apply (f, g))
      rw [hp]
      exact hf
  have htot : Fintype.card (FuncSpace n D_max) = Fintype.card (FuncSpace n D) * Fintype.card tail :=
    Fintype.card_congr eAll |>.trans (Fintype.card_prod _ _)
  unfold IK10MomentMethodChernoffCore.probEvent IK10MomentMethodChernoffCore.unifProbDist
  dsimp only
  have h1 : (∑ F : FuncSpace n D, if E F then (Fintype.card (FuncSpace n D) : ℝ)⁻¹ else 0) =
      (good.card : ℝ) * (Fintype.card (FuncSpace n D) : ℝ)⁻¹ := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h2 : (∑ F : FuncSpace n D_max, if E (proj F) then (Fintype.card (FuncSpace n D_max) : ℝ)⁻¹ else 0) =
      (goodMax.card : ℝ) * (Fintype.card (FuncSpace n D_max) : ℝ)⁻¹ := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [h1, h2, hcardMax, htot]
  have hD_ne : (Fintype.card (FuncSpace n D) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hT_ne : (Fintype.card tail : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  push_cast
  field_simp [hD_ne, hT_ne]

/-- Elementary numeric helper for `n, k`: when `700 ≤ n + k`,
`(n + k : ℝ) + 1 + (2 : ℝ) ^ (((n + k : ℕ) : ℝ) / 100) ≤ (9 / 100 : ℝ) * (2 : ℝ) ^ (((n + k : ℕ) : ℝ) / 50)`. -/
private lemma rand_exp_margin_helper {M : Nat} (hM : 700 ≤ M) :
    (M : ℝ) + 1 + (2 : ℝ) ^ ((M : ℝ) / 100) ≤
      (9 / 100 : ℝ) * (2 : ℝ) ^ ((M : ℝ) / 50) := by
  let q : Nat := M / 100
  have hq7 : 7 ≤ q := by omega
  have hM_le : M ≤ 100 * (q + 1) := by omega
  have hq_nat : ∀ r : Nat, 7 ≤ r → 100 * (r + 1) ≤ 10 * 2 ^ r - 2 := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
        have h2m : 128 ≤ 2 ^ m := by
          have : 2 ^ 7 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
          linarith [show 2 ^ 7 = 128 by norm_num]
        rw [Nat.pow_succ]
        omega
  have h100_le : (M : ℝ) ≤ 10 * (2 : ℝ) ^ q - 2 := by
    have hnat : M ≤ 10 * 2 ^ q - 2 := le_trans hM_le (hq_nat q hq7)
    have h2pos : 2 ≤ 10 * 2 ^ q := by
      have : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by norm_num)
      omega
    have hR : (M : ℝ) ≤ ((10 * 2 ^ q - 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub h2pos] at hR
    push_cast at hR
    exact hR
  let x : ℝ := (2 : ℝ) ^ ((M : ℝ) / 100)
  have hx_ge_pow : (2 : ℝ) ^ q ≤ x := by
    have hq_le : (q : ℝ) ≤ (M : ℝ) / 100 := by
      have hmul : 100 * q ≤ M := Nat.mul_div_le _ _
      have hmulR : 100 * (q : ℝ) ≤ (M : ℝ) := by exact_mod_cast hmul
      linarith
    rw [← Real.rpow_natCast (2 : ℝ) q]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hq_le
  have hx_ge128 : (128 : ℝ) ≤ x := by
    have hpow7 : (128 : ℝ) ≤ (2 : ℝ) ^ q := by
      have : 2 ^ 7 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq7
      have hR : ((2 ^ 7 : ℕ) : ℝ) ≤ ((2 ^ q : ℕ) : ℝ) := by exact_mod_cast this
      norm_num at hR
      exact hR
    exact le_trans hpow7 hx_ge_pow
  have hx_sq : x ^ 2 = (2 : ℝ) ^ ((M : ℝ) / 50) := by
    dsimp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; norm_num; ring
  rw [← hx_sq]
  have hMx : (M : ℝ) ≤ 10 * x - 2 := by linarith
  have hquad : 11 * x ≤ (9 / 100 : ℝ) * x ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hx_ge128 (by linarith : 0 ≤ x)]
  linarith

open Classical in
/-- **`Theorem 3` (`agors20_theorem3_random_func_somewhere_lb`, `[AGORS20-E6]`):**
For `700 ≤ n`, `k ≤ n - 100`, `2 ^ (-(6 * (n + k) / 25 : ℝ)) ≤ ε ≤ 1 / 100`, and ANY
`D ≤ (n - k) / (100 * ε ^ 2)` (including small `D` via prefix projection), a uniformly random
`F : (Fin n → Bool) → Fin D → Bool` is a `(k, ε)`-somewhere extractor with probability at most
`(2 : ℝ) ^ (-((2 : ℕ) ^ (n / 100) : ℝ))` (double-exponentially close to `0`, i.e.,
fails with probability `≥ 1 - 2^{-2^{n / 100}}`). -/
theorem agors20_theorem3_random_func_somewhere_lb {n D k : Nat} {ε : ℚ}
    (hn : 700 ≤ n) (hk : k ≤ n - 100)
    (hε_lo : (2 : ℝ) ^ (-(6 * ((n + k : ℕ) : ℝ) / 25)) ≤ (ε : ℝ))
    (hε_hi : ε ≤ 1 / 100)
    (hD_le : (D : ℝ) ≤ ((n - k : ℕ) : ℝ) / (100 * (ε : ℝ) ^ 2)) :
    IK10MomentMethodChernoffCore.probEvent
        (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n D))
        (fun F => IsSomewhereExtractor F k ε) ≤
      (2 : ℝ) ^ (-(((2 ^ (n / 100) : ℕ) : ℝ))) := by
  let g := n - k
  have hg100 : 100 ≤ g := by omega
  have hg100R : (100 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg100
  have hε_posR : (0 : ℝ) < (ε : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hε_lo
  have hε_posQ : 0 < ε := by exact_mod_cast hε_posR
  have hε_hiR : (ε : ℝ) ≤ 1 / 100 := by simpa using Rat.cast_le (K := ℝ).mpr hε_hi
  let Dmax : Nat := Nat.floor ((g : ℝ) / (100 * (ε : ℝ) ^ 2))
  have hDDmax : D ≤ Dmax := by
    apply Nat.le_floor
    exact hD_le
  have hDmax_ge100g : (100 * (g : ℝ) - 1) < (Dmax : ℝ) := by
    have hge1 : 100 * (g : ℝ) ≤ (g : ℝ) / (100 * (ε : ℝ) ^ 2) := by
      have hsq : 100 * (ε : ℝ) ^ 2 ≤ 1 / 100 := by nlinarith
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hfl := Nat.lt_floor_add_one ((g : ℝ) / (100 * (ε : ℝ) ^ 2))
    dsimp only [Dmax]
    linarith
  have hDmax_ge9999 : 9999 ≤ Dmax := by
    have hlt : (9998 : ℝ) < (Dmax : ℝ) := by linarith
    have : 9998 < Dmax := by exact_mod_cast hlt
    omega
  have hDmax_pos : 1 ≤ Dmax := by omega
  have hDmax_posR : (0 : ℝ) < (Dmax : ℝ) := by positivity
  have hDmax_le : (Dmax : ℝ) ≤ (g : ℝ) / (100 * (ε : ℝ) ^ 2) :=
    Nat.floor_le (by positivity)
  have hproj_le :
      IK10MomentMethodChernoffCore.probEvent
        (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n D))
        (fun F => IsSomewhereExtractor F k ε) ≤
      IK10MomentMethodChernoffCore.probEvent
        (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n Dmax))
        (fun F => IsSomewhereExtractor F k ε) := by
    rw [probEvent_funcSpace_prefix_proj hDDmax]
    refine IK10MomentMethodChernoffCore.probEvent_mono _ fun F hF X hX => ?_
    obtain ⟨i, hi⟩ := hF X hX
    exact ⟨⟨i.1, lt_of_lt_of_le i.isLt hDDmax⟩, hi⟩
  -- Apply Lemmas 8 & 9 at `Dmax`.
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let γ : ℝ := Real.sqrt ((g : ℝ) * Real.log 2 / (9 * (Dmax : ℝ)))
  have hγ_sq : γ ^ 2 = (g : ℝ) * Real.log 2 / (9 * (Dmax : ℝ)) := Real.sq_sqrt (by positivity)
  have hγ_pos : 0 < γ := Real.sqrt_pos.mpr (by positivity)
  have hγ_le_half : γ ≤ 1 / 2 := by
    have hsq_le : γ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [hγ_sq]
      have h1 : (g : ℝ) * Real.log 2 ≤ (g : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (le_of_lt real_log_two_lt_one) (by positivity)
      have h2 : (g : ℝ) < (Dmax : ℝ) := by linarith
      rw [div_le_iff₀ (by positivity)]
      linarith
    nlinarith [sq_nonneg (1 / 2 - γ)]
  have hγD_ge6 : 6 ≤ γ ^ 2 * (Dmax : ℝ) := by
    rw [hγ_sq]
    have hsimp : (g : ℝ) * Real.log 2 / (9 * (Dmax : ℝ)) * (Dmax : ℝ) = (g : ℝ) * Real.log 2 / 9 := by
      field_simp [ne_of_gt hDmax_posR]
    rw [hsimp]
    have h913 := nine_div_thirteen_le_log_two
    nlinarith
  let t : Nat := Nat.floor ((1 - γ) * (Dmax : ℝ) / 2)
  have ht_le : 2 * t ≤ Dmax := by
    have h1 : (t : ℝ) ≤ (1 - γ) * (Dmax : ℝ) / 2 :=
      Nat.floor_le (by nlinarith : 0 ≤ (1 - γ) * (Dmax : ℝ) / 2)
    have h2 : 2 * (t : ℝ) ≤ (Dmax : ℝ) := by nlinarith
    exact_mod_cast h2
  have hchernoff := agors20_inverse_chernoff_lemma2 Dmax hγ_pos hγ_le_half hγD_ge6
  dsimp only at hchernoff
  let q₀ : ℝ := (hammingBallVol Dmax t : ℝ) / (2 : ℝ) ^ Dmax
  have hq₀_ge : (2 : ℝ) ^ (-((g : ℝ) / 2)) ≤ q₀ := by
    have hexp_eq : Real.exp (-(9 / 2 : ℝ) * γ ^ 2 * (Dmax : ℝ)) = (2 : ℝ) ^ (-((g : ℝ) / 2)) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      congr 1
      rw [hγ_sq]
      field_simp [ne_of_gt hDmax_posR]
    rw [← hexp_eq]
    exact hchernoff
  let M : Nat := n + k
  have hM700 : 700 ≤ M := by omega
  have h2n_q₀ : (2 : ℝ) ^ ((M : ℝ) / 2) ≤ (2 : ℝ) ^ n * q₀ := by
    have hsplit : (2 : ℝ) ^ ((M : ℝ) / 2) = (2 : ℝ) ^ n * (2 : ℝ) ^ (-((g : ℝ) / 2)) := by
      rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add (by norm_num)]
      congr 1
      have hnk : (g : ℝ) = (n : ℝ) - (k : ℝ) := by
        have hk_le : k ≤ n := by omega
        exact_mod_cast (rfl : g = n - k)
      have hM_eq : (M : ℝ) = (n : ℝ) + (k : ℝ) := by exact_mod_cast (rfl : M = n + k)
      have hkR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k ≤ n)
      have hgR : (g : ℝ) = (n : ℝ) - (k : ℝ) := by
        have hk_le : k ≤ n := by omega
        have := Nat.cast_sub hk_le (R := ℝ)
        simpa [g] using this
      linarith
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left hq₀_ge (by positivity)
  let K₁ : ℝ := (1 / 2) * (2 : ℝ) ^ ((M : ℝ) / 2)
  have hK₁_ge_2k : (2 : ℝ) ^ k ≤ K₁ := by
    have h2k_le : (k : ℝ) ≤ (M : ℝ) / 2 - 50 := by
      have : 2 * k ≤ M - 100 := by omega
      have hR : 2 * (k : ℝ) ≤ ((M - 100 : ℕ) : ℝ) := by exact_mod_cast this
      have hsub : ((M - 100 : ℕ) : ℝ) = (M : ℝ) - 100 := by rw [Nat.cast_sub (by omega)]; norm_num
      linarith
    have hrpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ ((M : ℝ) / 2 - 50) := by
      rw [← Real.rpow_natCast (2 : ℝ) k]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h2k_le
    have hsplit : (2 : ℝ) ^ ((M : ℝ) / 2 - 50) = (2 : ℝ) ^ (-50 : ℝ) * (2 : ℝ) ^ ((M : ℝ) / 2) := by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num), mul_comm]
    have h50 : (2 : ℝ) ^ (-50 : ℝ) ≤ 1 / 2 := by
      rw [Real.rpow_neg (by norm_num)]
      have h50' : (2 : ℝ) ≤ (2 : ℝ) ^ (50 : ℝ) := by
        nth_rw 1 [← Real.rpow_one (2 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [one_div]
      exact inv_anti₀ (by norm_num) h50'
    calc
      (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (-50 : ℝ) * (2 : ℝ) ^ ((M : ℝ) / 2) := hrpow.trans (le_of_eq hsplit)
      _ ≤ (1 / 2) * (2 : ℝ) ^ ((M : ℝ) / 2) := mul_le_mul_of_nonneg_right h50 (by positivity)
  have hlem8 := randomFunc_badSet_size_prob n Dmax hγ_pos hγ_le_half hγD_ge6
  dsimp only at hlem8
  have hlem8_ev :
      IK10MomentMethodChernoffCore.probEvent
        (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n Dmax))
        (fun F => ((randomFuncBadSet n Dmax t F).card : ℝ) < K₁) ≤
      Real.exp (-((2 : ℝ) ^ ((M : ℝ) / 2) / 8)) := by
    have hmono :
        IK10MomentMethodChernoffCore.probEvent
          (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n Dmax))
          (fun F => ((randomFuncBadSet n Dmax t F).card : ℝ) < K₁) ≤
        IK10MomentMethodChernoffCore.probEvent
          (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n Dmax))
          (fun F => ((randomFuncBadSet n Dmax t F).card : ℝ) ≤ (q₀ / 2) * (2 : ℝ) ^ n) := by
      refine IK10MomentMethodChernoffCore.probEvent_mono _ fun F hF => ?_
      have hK1_le : K₁ ≤ (q₀ / 2) * (2 : ℝ) ^ n := by dsimp only [K₁]; linarith
      linarith
    have hexp_le : Real.exp (-((2 : ℝ) ^ n * q₀ / 8)) ≤ Real.exp (-((2 : ℝ) ^ ((M : ℝ) / 2) / 8)) :=
      Real.exp_le_exp.mpr (by linarith)
    exact le_trans hmono (le_trans hlem8 hexp_le)
  -- Check Lemma 9 slack: `(Dmax / 2 - t) / Dmax - ε ≥ (3 / 10) * ε`.
  have hslack : (3 / 10 : ℝ) * (ε : ℝ) ≤ ((Dmax : ℝ) / 2 - (t : ℝ)) / (Dmax : ℝ) - (ε : ℝ) := by
    have ht_real : (t : ℝ) ≤ (1 - γ) * (Dmax : ℝ) / 2 :=
      Nat.floor_le (by nlinarith only [hγ_le_half, hDmax_posR] : 0 ≤ (1 - γ) * (Dmax : ℝ) / 2)
    have hdt : γ / 2 ≤ ((Dmax : ℝ) / 2 - (t : ℝ)) / (Dmax : ℝ) := by
      rw [le_div_iff₀ hDmax_posR]
      linarith only [ht_real]
    have hγ_sq_ge : ((13 / 10 : ℝ) * (ε : ℝ)) ^ 2 ≤ (γ / 2) ^ 2 := by
      have h1 : (γ / 2) ^ 2 = (g : ℝ) * Real.log 2 / (36 * (Dmax : ℝ)) := by
        rw [div_pow, hγ_sq]; ring
      rw [h1, le_div_iff₀ (by positivity)]
      have h913 := nine_div_thirteen_le_log_two
      have h36D : 36 * (Dmax : ℝ) * (ε : ℝ) ^ 2 ≤ (36 / 100 : ℝ) * (g : ℝ) := by
        have h100 := (le_div_iff₀ (by positivity : 0 < 100 * (ε : ℝ) ^ 2)).mp hDmax_le
        linarith only [h100]
      have hprod : ((13 / 10 : ℝ) * (ε : ℝ)) ^ 2 * (36 * (Dmax : ℝ)) =
          (169 / 100 : ℝ) * (36 * (Dmax : ℝ) * (ε : ℝ) ^ 2) := by ring
      rw [hprod]
      have hstep1 : (169 / 100 : ℝ) * (36 * (Dmax : ℝ) * (ε : ℝ) ^ 2) ≤ (6084 / 10000 : ℝ) * (g : ℝ) := by
        linarith only [h36D]
      have hstep2 : (6084 / 10000 : ℝ) * (g : ℝ) ≤ (g : ℝ) * (9 / 13 : ℝ) := by
        nlinarith only [hg100R]
      have hstep3 : (g : ℝ) * (9 / 13 : ℝ) ≤ (g : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left h913 (by positivity)
      exact le_trans hstep1 (le_trans hstep2 hstep3)
    have hγ_ge : (13 / 10 : ℝ) * (ε : ℝ) ≤ γ / 2 := by
      have hdiff_nn : 0 ≤ (γ / 2 - (13 / 10 : ℝ) * (ε : ℝ)) := by
        by_contra hlt
        have hneg : γ / 2 - (13 / 10 : ℝ) * (ε : ℝ) < 0 := lt_of_not_ge hlt
        have hpos : 0 < (γ / 2 + (13 / 10 : ℝ) * (ε : ℝ)) := by linarith only [hγ_pos, hε_posR]
        have hmul : (γ / 2 - (13 / 10 : ℝ) * (ε : ℝ)) * (γ / 2 + (13 / 10 : ℝ) * (ε : ℝ)) < 0 :=
          mul_neg_of_neg_of_pos hneg hpos
        nlinarith only [hmul, hγ_sq_ge]
      linarith only [hdiff_nn]
    linarith only [hdt, hγ_ge]
  have hε_slack : (ε : ℝ) ≤ ((Dmax : ℝ) / 2 - (t : ℝ)) / (Dmax : ℝ) := by linarith
  have hgoodSets := (Finset.univ : Finset (Finset (Fin n → Bool))).filter (fun S => K₁ ≤ (S.card : ℝ))
  have hlem9_sum :
      IK10MomentMethodChernoffCore.probEvent
        (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n Dmax))
        (fun F => K₁ ≤ ((randomFuncBadSet n Dmax t F).card : ℝ) ∧
          ∃ i : Fin Dmax,
            ∃ hSne : (randomFuncBadSet n Dmax t F).Nonempty,
              tvDist (seedOutDist (fun x => F x) (flatDist _ hSne) i) (unifDist Bool) ≤ ε) ≤
      (Dmax : ℝ) * Real.exp (-(9 / 100 : ℝ) * (ε : ℝ) ^ 2 * (2 : ℝ) ^ ((M : ℝ) / 2)) := by
    let BigSets := Finset.univ.filter fun S : Finset (Fin n → Bool) => K₁ ≤ (S.card : ℝ)
    have hBigSets_sum :
        (∑ S ∈ BigSets, IK10MomentMethodChernoffCore.probEvent
          (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n Dmax))
          (fun F => randomFuncBadSet n Dmax t F = S)) ≤ 1 := by
      have hdisj : ∀ F : FuncSpace n Dmax,
          (∑ S ∈ BigSets, if randomFuncBadSet n Dmax t F = S then
            (Fintype.card (FuncSpace n Dmax) : ℝ)⁻¹ else 0) ≤
            (Fintype.card (FuncSpace n Dmax) : ℝ)⁻¹ := by
        intro F
        by_cases hmem : randomFuncBadSet n Dmax t F ∈ BigSets
        · rw [Finset.sum_eq_single (randomFuncBadSet n Dmax t F)]
          · simp
          · intro S _ hne; simp [hne.symm]
          · intro hnm; exact absurd hmem hnm
        · have hzero : (∑ S ∈ BigSets, if randomFuncBadSet n Dmax t F = S then
              (Fintype.card (FuncSpace n Dmax) : ℝ)⁻¹ else 0) = 0 := by
            refine Finset.sum_eq_zero fun S hS => ?_
            have hne : randomFuncBadSet n Dmax t F ≠ S := fun h => hmem (h ▸ hS)
            simp [hne]
          rw [hzero]
          positivity
      unfold IK10MomentMethodChernoffCore.probEvent IK10MomentMethodChernoffCore.unifProbDist
      dsimp only
      rw [Finset.sum_comm]
      calc
        ∑ F : FuncSpace n Dmax, ∑ S ∈ BigSets,
            (if randomFuncBadSet n Dmax t F = S then (Fintype.card (FuncSpace n Dmax) : ℝ)⁻¹ else 0)
            ≤ ∑ _F : FuncSpace n Dmax, (Fintype.card (FuncSpace n Dmax) : ℝ)⁻¹ :=
              Finset.sum_le_sum fun F _ => hdisj F
        _ = 1 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    have hsplit_ev :
        IK10MomentMethodChernoffCore.probEvent
          (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n Dmax))
          (fun F => K₁ ≤ ((randomFuncBadSet n Dmax t F).card : ℝ) ∧
            ∃ i : Fin Dmax,
              ∃ hSne : (randomFuncBadSet n Dmax t F).Nonempty,
                tvDist (seedOutDist (fun x => F x) (flatDist _ hSne) i) (unifDist Bool) ≤ ε) ≤
        IK10MomentMethodChernoffCore.probEvent
          (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n Dmax))
          (fun F => ∃ p ∈ BigSets ×ˢ (Finset.univ : Finset (Fin Dmax)),
            randomFuncBadSet n Dmax t F = p.1 ∧
              ∃ hSne : p.1.Nonempty,
                tvDist (seedOutDist (fun x => F x) (flatDist p.1 hSne) p.2) (unifDist Bool) ≤ ε) := by
      refine IK10MomentMethodChernoffCore.probEvent_mono _ fun F ⟨hcard, i, hSne, htv⟩ => ?_
      refine ⟨(randomFuncBadSet n Dmax t F, i), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard⟩, Finset.mem_univ i⟩, rfl, hSne, htv⟩
    have hunion := probEvent_exists_mem_le
      (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n Dmax))
      (BigSets ×ˢ (Finset.univ : Finset (Fin Dmax)))
      (fun p F => randomFuncBadSet n Dmax t F = p.1 ∧
        ∃ hSne : p.1.Nonempty,
          tvDist (seedOutDist (fun x => F x) (flatDist p.1 hSne) p.2) (unifDist Bool) ≤ ε)
    have hper_pair : ∀ p ∈ BigSets ×ˢ (Finset.univ : Finset (Fin Dmax)),
        IK10MomentMethodChernoffCore.probEvent
          (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n Dmax))
          (fun F => randomFuncBadSet n Dmax t F = p.1 ∧
            ∃ hSne : p.1.Nonempty,
              tvDist (seedOutDist (fun x => F x) (flatDist p.1 hSne) p.2) (unifDist Bool) ≤ ε) ≤
        IK10MomentMethodChernoffCore.probEvent
          (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n Dmax))
          (fun F => randomFuncBadSet n Dmax t F = p.1) *
          Real.exp (-(9 / 100 : ℝ) * (ε : ℝ) ^ 2 * (2 : ℝ) ^ ((M : ℝ) / 2)) := by
      intro p hp
      have hp1 : p.1 ∈ BigSets := (Finset.mem_product.mp hp).1
      have hcard_ge : K₁ ≤ (p.1.card : ℝ) := (Finset.mem_filter.mp hp1).2
      have hSne : p.1.Nonempty := Finset.card_pos.mp (by
        have hpos : (0 : ℝ) < (p.1.card : ℝ) := lt_of_lt_of_le (by dsimp only [K₁]; positivity) hcard_ge
        exact_mod_cast hpos)
      have h9 := randomFunc_bad_coord_prob_given_set hDmax_pos t ht_le p.1 hSne p.2
        (le_of_lt hε_posQ) hε_slack
      have hev_eq :
          IK10MomentMethodChernoffCore.probEvent
            (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n Dmax))
            (fun F => randomFuncBadSet n Dmax t F = p.1 ∧
              ∃ hSne' : p.1.Nonempty,
                tvDist (seedOutDist (fun x => F x) (flatDist p.1 hSne') p.2) (unifDist Bool) ≤ ε) =
          IK10MomentMethodChernoffCore.probEvent
            (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n Dmax))
            (fun F => randomFuncBadSet n Dmax t F = p.1 ∧
              tvDist (seedOutDist (fun x => F x) (flatDist p.1 hSne) p.2) (unifDist Bool) ≤ ε) := by
        congr 1; funext F; exact propext ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hSne, h2⟩⟩
      rw [hev_eq]
      refine le_trans h9 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (IK10MomentMethodChernoffCore.probEvent_nonneg _ _))
      have hsq_ge : (9 / 100 : ℝ) * (ε : ℝ) ^ 2 ≤
          (((Dmax : ℝ) / 2 - (t : ℝ)) / (Dmax : ℝ) - (ε : ℝ)) ^ 2 := by
        have h1 : ((3 / 10 : ℝ) * (ε : ℝ)) ^ 2 ≤
            (((Dmax : ℝ) / 2 - (t : ℝ)) / (Dmax : ℝ) - (ε : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hslack 2
        linarith
      have hprod_ge : (9 / 100 : ℝ) * (ε : ℝ) ^ 2 * (2 : ℝ) ^ ((M : ℝ) / 2) ≤
          2 * (((Dmax : ℝ) / 2 - (t : ℝ)) / (Dmax : ℝ) - (ε : ℝ)) ^ 2 * (p.1.card : ℝ) := by
        calc
          (9 / 100 : ℝ) * (ε : ℝ) ^ 2 * (2 : ℝ) ^ ((M : ℝ) / 2)
              = 2 * ((9 / 100 : ℝ) * (ε : ℝ) ^ 2) * K₁ := by dsimp only [K₁]; ring
          _ ≤ 2 * (((Dmax : ℝ) / 2 - (t : ℝ)) / (Dmax : ℝ) - (ε : ℝ)) ^ 2 * (p.1.card : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsq_ge (by norm_num)) hcard_ge
                (by dsimp only [K₁]; positivity) (by positivity)
      linarith
    calc
      _ ≤ ∑ p ∈ BigSets ×ˢ (Finset.univ : Finset (Fin Dmax)),
            IK10MomentMethodChernoffCore.probEvent
              (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n Dmax))
              (fun F => randomFuncBadSet n Dmax t F = p.1 ∧
                ∃ hSne : p.1.Nonempty,
                  tvDist (seedOutDist (fun x => F x) (flatDist p.1 hSne) p.2) (unifDist Bool) ≤ ε) :=
            le_trans hsplit_ev hunion
      _ ≤ ∑ p ∈ BigSets ×ˢ (Finset.univ : Finset (Fin Dmax)),
            IK10MomentMethodChernoffCore.probEvent
              (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n Dmax))
              (fun F => randomFuncBadSet n Dmax t F = p.1) *
              Real.exp (-(9 / 100 : ℝ) * (ε : ℝ) ^ 2 * (2 : ℝ) ^ ((M : ℝ) / 2)) :=
            Finset.sum_le_sum hper_pair
      _ = (Dmax : ℝ) *
            (∑ S ∈ BigSets, IK10MomentMethodChernoffCore.probEvent
              (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n Dmax))
              (fun F => randomFuncBadSet n Dmax t F = S)) *
            Real.exp (-(9 / 100 : ℝ) * (ε : ℝ) ^ 2 * (2 : ℝ) ^ ((M : ℝ) / 2)) := by
            rw [Finset.sum_product]
            dsimp only
            have hsum_inner :
                ∑ x ∈ BigSets,
                  ∑ _x1 : Fin Dmax,
                    IK10MomentMethodChernoffCore.probEvent
                      (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n Dmax))
                      (fun F => randomFuncBadSet n Dmax t F = x) *
                      Real.exp (-(9 / 100 : ℝ) * (ε : ℝ) ^ 2 * (2 : ℝ) ^ ((M : ℝ) / 2)) =
                ∑ x ∈ BigSets, (Dmax : ℝ) *
                  (IK10MomentMethodChernoffCore.probEvent
                    (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n Dmax))
                    (fun F => randomFuncBadSet n Dmax t F = x) *
                    Real.exp (-(9 / 100 : ℝ) * (ε : ℝ) ^ 2 * (2 : ℝ) ^ ((M : ℝ) / 2))) :=
              Finset.sum_congr rfl fun _ _ => by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [hsum_inner, ← Finset.mul_sum]
            simp_rw [← Finset.sum_mul]
            ring
      _ ≤ (Dmax : ℝ) * 1 * Real.exp (-(9 / 100 : ℝ) * (ε : ℝ) ^ 2 * (2 : ℝ) ^ ((M : ℝ) / 2)) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBigSets_sum (by positivity))
              (le_of_lt (Real.exp_pos _))
      _ = (Dmax : ℝ) * Real.exp (-(9 / 100 : ℝ) * (ε : ℝ) ^ 2 * (2 : ℝ) ^ ((M : ℝ) / 2)) := by ring
  -- Combine Lemma 8 & Lemma 9 into the final double-exponential failure bound.
  have hExt_sub :
      IK10MomentMethodChernoffCore.probEvent
        (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n Dmax))
        (fun F => IsSomewhereExtractor F k ε) ≤
      IK10MomentMethodChernoffCore.probEvent
        (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n Dmax))
        (fun F => ((randomFuncBadSet n Dmax t F).card : ℝ) < K₁) +
      IK10MomentMethodChernoffCore.probEvent
        (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n Dmax))
        (fun F => K₁ ≤ ((randomFuncBadSet n Dmax t F).card : ℝ) ∧
          ∃ i : Fin Dmax,
            ∃ hSne : (randomFuncBadSet n Dmax t F).Nonempty,
              tvDist (seedOutDist (fun x => F x) (flatDist _ hSne) i) (unifDist Bool) ≤ ε) := by
    have h1 : IK10MomentMethodChernoffCore.probEvent
        (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n Dmax))
        (fun F => IsSomewhereExtractor F k ε) ≤
        IK10MomentMethodChernoffCore.probEvent
          (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n Dmax))
          (fun F => ((randomFuncBadSet n Dmax t F).card : ℝ) < K₁ ∨
            (K₁ ≤ ((randomFuncBadSet n Dmax t F).card : ℝ) ∧
              ∃ i : Fin Dmax,
                ∃ hSne : (randomFuncBadSet n Dmax t F).Nonempty,
                  tvDist (seedOutDist (fun x => F x) (flatDist _ hSne) i) (unifDist Bool) ≤ ε)) := by
      refine IK10MomentMethodChernoffCore.probEvent_mono _ fun F hF => ?_
      by_cases hcard : ((randomFuncBadSet n Dmax t F).card : ℝ) < K₁
      · exact Or.inl hcard
      · right
        have hge : K₁ ≤ ((randomFuncBadSet n Dmax t F).card : ℝ) := le_of_not_gt hcard
        have h2k : 2 ^ k ≤ (randomFuncBadSet n Dmax t F).card := by
          have : ((2 ^ k : ℕ) : ℝ) ≤ ((randomFuncBadSet n Dmax t F).card : ℝ) := by
            push_cast; exact le_trans hK₁_ge_2k hge
          exact_mod_cast this
        have hSne : (randomFuncBadSet n Dmax t F).Nonempty :=
          Finset.card_pos.mp (lt_of_lt_of_le (by positivity) h2k)
        have hX := flatDist_hasMinEntropy (randomFuncBadSet n Dmax t F) hSne h2k
        obtain ⟨i, hi⟩ := hF (flatDist _ hSne) hX
        exact ⟨hge, i, hSne, hi⟩
    exact le_trans h1 (IK10MomentMethodChernoffCore.probEvent_or_le _ _ _)
  -- Numeric comparison: both halves are ≤ `(1 / 2) * 2 ^ (-(2 ^ (n / 100)))`.
  let target : ℝ := (2 : ℝ) ^ (-(((2 ^ (n / 100) : ℕ) : ℝ)))
  have hn_le_M : n / 100 ≤ M / 100 := Nat.div_le_div_right (by omega)
  have hpow100_le : ((2 ^ (n / 100) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((M : ℝ) / 100) := by
    have h1 : (2 ^ (n / 100) : ℕ) ≤ 2 ^ (M / 100) := Nat.pow_le_pow_right (by norm_num) hn_le_M
    have h2 : ((2 ^ (n / 100) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (M / 100) := by exact_mod_cast h1
    have hq_le : ((M / 100 : ℕ) : ℝ) ≤ (M : ℝ) / 100 := by
      have hm : 100 * (M / 100) ≤ M := Nat.mul_div_le _ _
      have hmR : 100 * ((M / 100 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm
      linarith
    rw [← Real.rpow_natCast (2 : ℝ) (M / 100)] at h2
    exact le_trans h2 (Real.rpow_le_rpow_of_exponent_le (by norm_num) hq_le)
  have hmargin := rand_exp_margin_helper hM700
  have hhalf_target : (1 / 2 : ℝ) * target =
      Real.exp (-((1 + ((2 ^ (n / 100) : ℕ) : ℝ)) * Real.log 2)) := by
    dsimp only [target]
    rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add (by norm_num), Real.rpow_def_of_pos (by norm_num)]
    congr 1; ring
  have hlem8_half : Real.exp (-((2 : ℝ) ^ ((M : ℝ) / 2) / 8)) ≤ (1 / 2 : ℝ) * target := by
    rw [hhalf_target, Real.exp_le_exp]
    have h1 : (1 + ((2 ^ (n / 100) : ℕ) : ℝ)) * Real.log 2 ≤ 1 + (2 : ℝ) ^ ((M : ℝ) / 100) := by
      have hlog : Real.log 2 ≤ 1 := le_of_lt real_log_two_lt_one
      have hnn : 0 ≤ 1 + ((2 ^ (n / 100) : ℕ) : ℝ) := by positivity
      calc
        (1 + ((2 ^ (n / 100) : ℕ) : ℝ)) * Real.log 2
            ≤ (1 + ((2 ^ (n / 100) : ℕ) : ℝ)) * 1 := mul_le_mul_of_nonneg_left hlog hnn
        _ ≤ 1 + (2 : ℝ) ^ ((M : ℝ) / 100) := by linarith only [hpow100_le]
    have h2 : (2 : ℝ) ^ ((M : ℝ) / 50) ≤ (2 : ℝ) ^ ((M : ℝ) / 2) / 8 := by
      have h3 : (M : ℝ) / 50 + 3 ≤ (M : ℝ) / 2 := by
        have hMR : (700 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM700
        linarith only [hMR]
      have hr : (2 : ℝ) ^ ((M : ℝ) / 50 + 3) ≤ (2 : ℝ) ^ ((M : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h3
      rw [Real.rpow_add (by norm_num)] at hr
      norm_num at hr
      linarith only [hr]
    have h3 : 1 + (2 : ℝ) ^ ((M : ℝ) / 100) ≤ (9 / 100 : ℝ) * (2 : ℝ) ^ ((M : ℝ) / 50) := by
      linarith only [hmargin, Nat.cast_nonneg (α := ℝ) M]
    have h4 : (9 / 100 : ℝ) * (2 : ℝ) ^ ((M : ℝ) / 50) ≤ (2 : ℝ) ^ ((M : ℝ) / 2) / 8 := by
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ ((M : ℝ) / 50) := by positivity
      linarith only [h2, hpos]
    linarith only [h1, h3, h4]
  have hlem9_half : (Dmax : ℝ) * Real.exp (-(9 / 100 : ℝ) * (ε : ℝ) ^ 2 * (2 : ℝ) ^ ((M : ℝ) / 2)) ≤
      (1 / 2 : ℝ) * target := by
    have hε2_ge : (2 : ℝ) ^ (-12 * (M : ℝ) / 25) ≤ (ε : ℝ) ^ 2 := by
      have hsq : ((2 : ℝ) ^ (-(6 * (M : ℝ) / 25))) ^ 2 ≤ (ε : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hε_lo 2
      have heq : ((2 : ℝ) ^ (-(6 * (M : ℝ) / 25))) ^ 2 = (2 : ℝ) ^ (-12 * (M : ℝ) / 25) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      linarith only [hsq, heq]
    have hexp_ge : (2 : ℝ) ^ ((M : ℝ) / 50) ≤ (ε : ℝ) ^ 2 * (2 : ℝ) ^ ((M : ℝ) / 2) := by
      have hsplit : (2 : ℝ) ^ ((M : ℝ) / 50) = (2 : ℝ) ^ (-12 * (M : ℝ) / 25) * (2 : ℝ) ^ ((M : ℝ) / 2) := by
        rw [← Real.rpow_add (by norm_num)]
        congr 1; ring
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right hε2_ge (by positivity)
    have hDmax_bound : (Dmax : ℝ) ≤ (2 : ℝ) ^ (M : ℕ) := by
      have hg_le : (g : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show g ≤ M by omega)
      have hM_pow : (M : ℝ) ≤ (2 : ℝ) ^ ((M : ℝ) / 2) := by
        have hnat : M ≤ 2 ^ (M / 2) := by
          have hd : M / 2 ≥ 350 := by omega
          have hle : ∀ r : Nat, 10 ≤ r → 2 * r + 1 ≤ 2 ^ r := by
            intro r hr
            induction r, hr using Nat.le_induction with
            | base => norm_num
            | succ t ht ih => rw [Nat.pow_succ]; omega
          have := hle (M / 2) (by omega)
          omega
        have hR : (M : ℝ) ≤ (2 : ℝ) ^ (M / 2) := by exact_mod_cast hnat
        have hdiv : ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ) / 2 := by
          have : 2 * (M / 2) ≤ M := Nat.mul_div_le _ _
          have hR2 : 2 * ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast this
          linarith only [hR2]
        rw [← Real.rpow_natCast (2 : ℝ) (M / 2)] at hR
        exact le_trans hR (Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv)
      have hε_inv : ((ε : ℝ) ^ 2)⁻¹ ≤ (2 : ℝ) ^ (12 * (M : ℝ) / 25) := by
        have hpos : 0 < (2 : ℝ) ^ (-12 * (M : ℝ) / 25) := by positivity
        have hi := inv_anti₀ hpos hε2_ge
        have heq : ((2 : ℝ) ^ (-12 * (M : ℝ) / 25))⁻¹ = (2 : ℝ) ^ (12 * (M : ℝ) / 25) := by
          rw [← Real.rpow_neg (by norm_num)]
          congr 1; ring
        linarith only [hi, heq]
      calc
        (Dmax : ℝ) ≤ (g : ℝ) / (100 * (ε : ℝ) ^ 2) := hDmax_le
        _ ≤ (M : ℝ) * ((ε : ℝ) ^ 2)⁻¹ := by
              rw [div_eq_mul_inv, mul_inv]
              have h1 : (g : ℝ) / 100 ≤ (M : ℝ) := by linarith only [hg_le, hg100R]
              calc
                (g : ℝ) * ((100 : ℝ)⁻¹ * ((ε : ℝ) ^ 2)⁻¹)
                    = ((g : ℝ) / 100) * ((ε : ℝ) ^ 2)⁻¹ := by ring
                _ ≤ (M : ℝ) * ((ε : ℝ) ^ 2)⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ (2 : ℝ) ^ ((M : ℝ) / 2) * (2 : ℝ) ^ (12 * (M : ℝ) / 25) :=
              mul_le_mul hM_pow hε_inv (by positivity) (by positivity)
        _ ≤ (2 : ℝ) ^ (M : ℕ) := by
              rw [← Real.rpow_add (by norm_num), ← Real.rpow_natCast (2 : ℝ) M]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hg100R])
    rw [← Real.exp_log hDmax_posR, ← Real.exp_add, hhalf_target, Real.exp_le_exp]
    have hlogD : Real.log (Dmax : ℝ) ≤ (M : ℝ) := by
      calc
        Real.log (Dmax : ℝ) ≤ Real.log ((2 : ℝ) ^ (M : ℕ)) := Real.log_le_log hDmax_posR hDmax_bound
        _ = (M : ℝ) * Real.log 2 := by rw [Real.log_pow]
        _ ≤ (M : ℝ) * 1 := mul_le_mul_of_nonneg_left (le_of_lt real_log_two_lt_one) (Nat.cast_nonneg M)
        _ = (M : ℝ) := mul_one _
    have hlog2 : (1 + ((2 ^ (n / 100) : ℕ) : ℝ)) * Real.log 2 ≤ 1 + (2 : ℝ) ^ ((M : ℝ) / 100) := by
      calc
        (1 + ((2 ^ (n / 100) : ℕ) : ℝ)) * Real.log 2
            ≤ (1 + ((2 ^ (n / 100) : ℕ) : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left (le_of_lt real_log_two_lt_one) (by positivity)
        _ ≤ 1 + (2 : ℝ) ^ ((M : ℝ) / 100) := by linarith only [hpow100_le]
    have hexp9 : (9 / 100 : ℝ) * (2 : ℝ) ^ ((M : ℝ) / 50) ≤
        (9 / 100 : ℝ) * (ε : ℝ) ^ 2 * (2 : ℝ) ^ ((M : ℝ) / 2) := by
      linarith only [hexp_ge]
    linarith only [hlogD, hlog2, hmargin, hexp9]
  have htot :
      IK10MomentMethodChernoffCore.probEvent
        (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n Dmax))
        (fun F => IsSomewhereExtractor F k ε) ≤ target := by
    linarith only [hExt_sub, hlem8_ev, hlem9_sum, hlem8_half, hlem9_half]
  exact le_trans hproj_le htot

open Classical in
/-- **`Theorem 6` (Repaired, `agors20_theorem6_random_func_probable_lb`, `[AGORS20-E6]`):**
For `700 ≤ n`, `k ≤ n - 100`, `0 < δ ≤ 1`, `2 ^ (-(6 * (n + k) / 25 : ℝ)) ≤ ε ≤ 1 / 100`, and
`Nat.ceil (δ * D) ≤ (n - k) / (100 * ε ^ 2)` (implied in particular by
`D ≤ (n - k) / (200 * ε ^ 2 * δ)` whenever `1 ≤ δ * D`), a uniformly random function
`F : (Fin n → Bool) → Fin D → Bool` is a `(k, ε, δ)`-probable extractor with probability at most
`(2 : ℝ) ^ (-((2 : ℕ) ^ (n / 100) : ℝ))`. -/
theorem agors20_theorem6_random_func_probable_lb {n D k : Nat} {ε δ : ℚ}
    (hn : 700 ≤ n) (hk : k ≤ n - 100) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε_lo : (2 : ℝ) ^ (-(6 * ((n + k : ℕ) : ℝ) / 25)) ≤ (ε : ℝ))
    (hε_hi : ε ≤ 1 / 100)
    (hD_ceil : ((Nat.ceil (δ * (D : ℚ)) : ℕ) : ℝ) ≤ ((n - k : ℕ) : ℝ) / (100 * (ε : ℝ) ^ 2)) :
    IK10MomentMethodChernoffCore.probEvent
        (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n D))
        (fun F => IsProbableExtractor F k ε δ) ≤
      (2 : ℝ) ^ (-(((2 ^ (n / 100) : ℕ) : ℝ))) := by
  let D' := Nat.ceil (δ * (D : ℚ))
  have hDD' : D' ≤ D := Nat.ceil_le.mpr (by nlinarith [Nat.cast_nonneg (α := ℚ) D])
  have hproj_sub :
      IK10MomentMethodChernoffCore.probEvent
        (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n D))
        (fun F => IsProbableExtractor F k ε δ) ≤
      IK10MomentMethodChernoffCore.probEvent
        (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n D'))
        (fun F' => IsSomewhereExtractor F' k ε) := by
    rw [probEvent_funcSpace_prefix_proj hDD']
    refine IK10MomentMethodChernoffCore.probEvent_mono _ fun F hF => ?_
    exact IsProbableExtractor.restrict_isSomewhereExtractor hF hδ0 hδ1 hDD'
  exact le_trans hproj_sub (agors20_theorem3_random_func_somewhere_lb hn hk hε_lo hε_hi hD_ceil)

end RandomFunctionLowerBounds

/-! ## Section 3: Inlined `[DO03]` Upper Bound (`Theorem 7`, `[AGORS20-E7]`) -/

section RandomFunctionUpperBound

/-- Elementary zero-Stirling upper bound on binomial coefficients:
for all `N K : ℕ` with `1 ≤ K`, `(Nat.choose N K : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (K : ℝ)) ^ K`. -/
theorem choose_le_exp_mul_div_pow (N : Nat) {K : Nat} (hK : 1 ≤ K) :
    (Nat.choose N K : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (K : ℝ)) ^ K := by
  have hdesc : Nat.choose N K * K.factorial = N.descFactorial K := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm]
  have hle_pow : Nat.choose N K * K.factorial ≤ N ^ K := by
    rw [hdesc]; exact Nat.descFactorial_le_pow N K
  have hsum_exp : (K : ℝ) ^ K / (K.factorial : ℝ) ≤ Real.exp (K : ℝ) := by
    have hterm : (K : ℝ) ^ K / (K.factorial : ℝ) =
        ∑ j ∈ Finset.range (K + 1), if j = K then (K : ℝ) ^ j / (j.factorial : ℝ) else 0 := by
      simp [Finset.mem_range]
    have hle_sum : (K : ℝ) ^ K / (K.factorial : ℝ) ≤
        ∑ j ∈ Finset.range (K + 1), (K : ℝ) ^ j / (j.factorial : ℝ) := by
      rw [hterm]
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs
      · exact le_rfl
      · positivity
    exact le_trans hle_sum (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg K) (K + 1))
  have hK_posR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hfact_pos : (0 : ℝ) < (K.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos K)
  have h1 : (Nat.choose N K : ℝ) * (K.factorial : ℝ) ≤ (N : ℝ) ^ K := by exact_mod_cast hle_pow
  have hexpK : Real.exp (K : ℝ) = (Real.exp 1) ^ K := by
    rw [← Real.exp_nat_mul]; ring_nf
  have hmul : (Nat.choose N K : ℝ) * (K : ℝ) ^ K ≤ (Real.exp 1 * (N : ℝ)) ^ K := by
    calc
      (Nat.choose N K : ℝ) * (K : ℝ) ^ K
          = ((Nat.choose N K : ℝ) * (K.factorial : ℝ)) * ((K : ℝ) ^ K / (K.factorial : ℝ)) := by
            field_simp [ne_of_gt hfact_pos]
      _ ≤ (N : ℝ) ^ K * Real.exp (K : ℝ) :=
            mul_le_mul h1 hsum_exp (by positivity) (by positivity)
      _ = (Real.exp 1 * (N : ℝ)) ^ K := by rw [hexpK, mul_pow]; ring
  rw [div_pow, le_div_iff₀ (pow_pos hK_posR K)]
  exact hmul

/-- Linearization of `L₁` sum over `Fin K₂`: there exists `σ : Fin K₂ → Bool` matching
`∑ j : Fin K₂, |v j|`. -/
private lemma exists_sgn_matching_sum_abs {K₂ : Nat} (v : Fin K₂ → ℚ) :
    ∃ σ : Fin K₂ → Bool, ∑ j : Fin K₂, |v j| = ∑ j : Fin K₂, sgnBool (σ j) * v j := by
  refine ⟨fun j => decide (v j < 0), Finset.sum_congr rfl fun j _ => ?_⟩
  by_cases hneg : v j < 0
  · simp [hneg, abs_of_neg, sgnBool]
  · simp [hneg, abs_of_nonneg (not_lt.mp hneg), sgnBool]

private lemma theorem7_flat_lift {n D K₁ K₂ : Nat} (hK₁ : 1 ≤ K₁) {ε : ℚ}
    (F : (Fin n → Bool) → Fin D → Bool) (X : NZDist (Fin n → Bool))
    (S : Finset (Fin D)) (hScard : S.card = K₂)
    (hflat_avg : ∀ (Xf : Finset (Fin n → Bool)) (hXfc : Xf.card = K₁),
      ∑ j : Fin K₂, tvDist (seedOutDist F (flatDist Xf (Finset.card_pos.mp
        (by rw [hXfc]; exact hK₁))) ((S.orderIsoOfFin hScard).toEquiv j).1) (unifDist Bool) ≤
        ε * (K₂ : ℚ))
    (L : List (ℚ × Finset (Fin n → Bool)))
    (hL_inv : ∀ p ∈ L, 0 ≤ p.1 ∧ p.2.card = K₁)
    (hL_sum : (L.map Prod.fst).sum = 1)
    (hL_rep : ∀ x : Fin n → Bool,
      X.p x = (L.map fun p => p.1 * if x ∈ p.2 then 1 / (K₁ : ℚ) else 0).sum) :
    ∑ j : Fin K₂, tvDist (seedOutDist F X ((S.orderIsoOfFin hScard).toEquiv j).1)
      (unifDist Bool) ≤ ε * (K₂ : ℚ) := by
  let eS : Fin K₂ ≃ ↑S := (S.orderIsoOfFin hScard).toEquiv
  have hper_j : ∀ j : Fin K₂,
      tvDist (seedOutDist F X (eS j).1) (unifDist Bool) ≤
      (L.map fun p => p.1 * |∑ x ∈ p.2, sgnBool (F x (eS j).1) / (2 * (K₁ : ℚ))|).sum := by
    intro j
    rw [tvDist_bool_unif_eq_abs_expect_sgn, expect_seedOutDist_sgn]
    have hlin : (∑ x : Fin n → Bool, X.p x * sgnBool (F x (eS j).1)) =
        (L.map fun p => p.1 * ∑ x ∈ p.2, sgnBool (F x (eS j).1) / (K₁ : ℚ)).sum := by
      have hx : ∀ x : Fin n → Bool, X.p x * sgnBool (F x (eS j).1) =
          (L.map fun p => p.1 * (if x ∈ p.2 then sgnBool (F x (eS j).1) / (K₁ : ℚ) else 0)).sum := by
        intro x
        rw [hL_rep x]
        have hscale : ∀ (xs : List (ℚ × Finset (Fin n → Bool))) (c : ℚ),
            (xs.map fun p => p.1 * if x ∈ p.2 then 1 / (K₁ : ℚ) else 0).sum * c =
            (xs.map fun p => p.1 * (if x ∈ p.2 then c / (K₁ : ℚ) else 0)).sum := by
          intro xs c
          induction xs with
          | nil => simp
          | cons hd tl ih =>
              simp only [List.map_cons, List.sum_cons, add_mul, ih]
              congr 1
              split_ifs <;> ring
        exact hscale L (sgnBool (F x (eS j).1))
      rw [Finset.sum_congr rfl fun x _ => hx x]
      have hlin_gen : ∀ xs : List (ℚ × Finset (Fin n → Bool)),
          (∑ x : Fin n → Bool,
            (xs.map fun p => p.1 * (if x ∈ p.2 then sgnBool (F x (eS j).1) / (K₁ : ℚ) else 0)).sum) =
          (xs.map fun p => p.1 * ∑ x ∈ p.2, sgnBool (F x (eS j).1) / (K₁ : ℚ)).sum := by
        intro xs
        induction xs with
        | nil => simp
        | cons hd tl ih =>
            simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih, ← Finset.mul_sum,
              ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact hlin_gen L
    rw [hlin]
    have htri_gen : ∀ xs : List (ℚ × Finset (Fin n → Bool)),
        (∀ p ∈ xs, 0 ≤ p.1) →
        |(xs.map fun p => p.1 * ∑ x ∈ p.2, sgnBool (F x (eS j).1) / (K₁ : ℚ)).sum| / 2 ≤
          (xs.map fun p => p.1 * |∑ x ∈ p.2, sgnBool (F x (eS j).1) / (2 * (K₁ : ℚ))|).sum := by
      intro xs hL0
      induction xs with
      | nil => simp
      | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          have hhd0 : 0 ≤ hd.1 := hL0 hd (by simp)
          have ih' := ih (fun p hp => hL0 p (by simp [hp]))
          have h1 : |hd.1 * ∑ x ∈ hd.2, sgnBool (F x (eS j).1) / (K₁ : ℚ) +
                (tl.map fun p => p.1 * ∑ x ∈ p.2, sgnBool (F x (eS j).1) / (K₁ : ℚ)).sum| / 2 ≤
              |hd.1 * ∑ x ∈ hd.2, sgnBool (F x (eS j).1) / (K₁ : ℚ)| / 2 +
                |(tl.map fun p => p.1 * ∑ x ∈ p.2, sgnBool (F x (eS j).1) / (K₁ : ℚ)).sum| / 2 := by
            have := abs_add_le
              (hd.1 * ∑ x ∈ hd.2, sgnBool (F x (eS j).1) / (K₁ : ℚ))
              ((tl.map fun p => p.1 * ∑ x ∈ p.2, sgnBool (F x (eS j).1) / (K₁ : ℚ)).sum)
            linarith only [this]
          have h2 : |hd.1 * ∑ x ∈ hd.2, sgnBool (F x (eS j).1) / (K₁ : ℚ)| / 2 =
              hd.1 * |∑ x ∈ hd.2, sgnBool (F x (eS j).1) / (2 * (K₁ : ℚ))| := by
            rw [abs_mul, abs_of_nonneg hhd0]
            have hterm1 : ∑ x ∈ hd.2, sgnBool (F x (eS j).1) / (K₁ : ℚ) =
                (∑ x ∈ hd.2, sgnBool (F x (eS j).1)) / (K₁ : ℚ) := by
              rw [Finset.sum_div]
            have hterm2 : ∑ x ∈ hd.2, sgnBool (F x (eS j).1) / (2 * (K₁ : ℚ)) =
                (∑ x ∈ hd.2, sgnBool (F x (eS j).1)) / (2 * (K₁ : ℚ)) := by
              rw [Finset.sum_div]
            rw [hterm1, hterm2, abs_div, abs_div,
              abs_of_pos (by positivity : (0 : ℚ) < (K₁ : ℚ)),
              abs_of_pos (by positivity : (0 : ℚ) < 2 * (K₁ : ℚ))]
            have hK1ne : (K₁ : ℚ) ≠ 0 := by positivity
            field_simp [hK1ne]
          linarith only [h1, h2, ih']
    exact htri_gen L fun p hp => (hL_inv p hp).1
  have hswap : (∑ j : Fin K₂, (L.map fun p => p.1 * |∑ x ∈ p.2, sgnBool (F x (eS j).1) / (2 * (K₁ : ℚ))|).sum) =
      (L.map fun p => p.1 * ∑ j : Fin K₂, |∑ x ∈ p.2, sgnBool (F x (eS j).1) / (2 * (K₁ : ℚ))|).sum := by
    have hswap_gen : ∀ xs : List (ℚ × Finset (Fin n → Bool)),
        (∑ j : Fin K₂, (xs.map fun p => p.1 * |∑ x ∈ p.2, sgnBool (F x (eS j).1) / (2 * (K₁ : ℚ))|).sum) =
          (xs.map fun p => p.1 * ∑ j : Fin K₂, |∑ x ∈ p.2, sgnBool (F x (eS j).1) / (2 * (K₁ : ℚ))|).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih, ← Finset.mul_sum]
    exact hswap_gen L
  have hL_flat : ∀ p ∈ L,
      ∑ j : Fin K₂, |∑ x ∈ p.2, sgnBool (F x (eS j).1) / (2 * (K₁ : ℚ))| ≤ ε * (K₂ : ℚ) := by
    intro p hp
    have hpc := (hL_inv p hp).2
    have hfl := hflat_avg p.2 hpc
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) hfl
    have hpne : p.2.Nonempty := Finset.card_pos.mp (by rw [hpc]; exact hK₁)
    rw [tvDist_bool_unif_eq_abs_expect_sgn, expect_seedOutDist_sgn]
    have hrew : ∀ x : Fin n → Bool, (flatDist p.2 hpne).p x * sgnBool (F x (eS j).1) =
        if x ∈ p.2 then sgnBool (F x (eS j).1) / (K₁ : ℚ) else 0 := by
      intro x
      simp only [flatDist_apply]
      split_ifs with hx
      · rw [hpc, one_div, inv_mul_eq_div]
      · simp
    have heq : (∑ x : Fin n → Bool, (flatDist p.2 hpne).p x * sgnBool (F x (eS j).1)) / 2 =
        ∑ x ∈ p.2, sgnBool (F x (eS j).1) / (2 * (K₁ : ℚ)) := by
      rw [Finset.sum_congr rfl fun x _ => hrew x, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [div_div, mul_comm (K₁ : ℚ) 2]
    rw [← heq, abs_div, show |(2 : ℚ)| = 2 by norm_num]
  have hsum_L : (L.map fun p => p.1 * ∑ j : Fin K₂,
      |∑ x ∈ p.2, sgnBool (F x (eS j).1) / (2 * (K₁ : ℚ))|).sum ≤ ε * (K₂ : ℚ) := by
    have hgen : ∀ (xs : List (ℚ × Finset (Fin n → Bool))),
        (∀ p ∈ xs, 0 ≤ p.1) →
        (∀ p ∈ xs, ∑ j : Fin K₂,
          |∑ x ∈ p.2, sgnBool (F x (eS j).1) / (2 * (K₁ : ℚ))| ≤ ε * (K₂ : ℚ)) →
        (xs.map fun p => p.1 * ∑ j : Fin K₂,
          |∑ x ∈ p.2, sgnBool (F x (eS j).1) / (2 * (K₁ : ℚ))|).sum ≤
        (xs.map fun p => p.1 * (ε * (K₂ : ℚ))).sum := by
      intro xs h0 hfl
      induction xs with
      | nil => simp
      | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          exact add_le_add (mul_le_mul_of_nonneg_left (hfl hd (by simp)) (h0 hd (by simp)))
            (ih (fun p hp => h0 p (by simp [hp])) (fun p hp => hfl p (by simp [hp])))
    have h2_gen : ∀ xs : List (ℚ × Finset (Fin n → Bool)),
        (xs.map fun p => p.1 * (ε * (K₂ : ℚ))).sum = (xs.map Prod.fst).sum * (ε * (K₂ : ℚ)) := by
      intro xs
      induction xs with
      | nil => simp
      | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    have h1 := hgen L (fun p hp => (hL_inv p hp).1) hL_flat
    rw [h2_gen L, hL_sum, one_mul] at h1
    exact h1
  exact le_trans (Finset.sum_le_sum fun j _ => hper_j j) (by rw [hswap]; exact hsum_L)

open Classical in
private noncomputable def thm7BadTriple (n D K₁ K₂ : Nat) (ε : ℚ)
    (p : Finset (Fin n → Bool) × Finset (Fin D) × (Fin K₂ → Bool))
    (F : FuncSpace n D) : Prop :=
  ∃ hSc : p.2.1.card = K₂,
    let eS : Fin K₂ ≃ ↑p.2.1 := (p.2.1.orderIsoOfFin hSc).toEquiv
    2 * ε * (K₁ : ℚ) * (K₂ : ℚ) <
      ∑ j : Fin K₂, ∑ x ∈ p.1, sgnBool (p.2.2 j) * sgnBool (F x (eS j).1)

open Classical in
private lemma thm7BadTriple_hasAllSubsetProd {n D K₁ K₂ : Nat}
    (Xf : Finset (Fin n → Bool)) (S : Finset (Fin D)) (σ : Fin K₂ → Bool)
    (hXf_card : Xf.card = K₁) (hS_card : S.card = K₂) :
    let eXf : Fin K₁ ≃ ↑Xf := finsetEquivFin Xf hXf_card
    let eS : Fin K₂ ≃ ↑S := (S.orderIsoOfFin hS_card).toEquiv
    let eAll : Fin (K₁ * K₂) ≃ (↑Xf × ↑S) :=
      (finProdFinEquiv (m := K₁) (n := K₂)).symm.trans (Equiv.prodCongr eXf eS)
    let idxOf : Fin (K₁ * K₂) → (Fin n → Bool) × Fin D := fun t => ((eAll t).1.1, (eAll t).2.1)
    let σOf : ((Fin n → Bool) × Fin D) → Bool := fun xs =>
      if h : xs.2 ∈ S then σ (eS.symm ⟨xs.2, h⟩) else false
    let E : ((Fin n → Bool) × Fin D) → Bool → Bool := fun xs b => decide (b = σOf xs)
    IK10MomentMethodChernoffCore.HasAllSubsetProdBound
      (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n D))
      (fun t F => E (idxOf t) (F (idxOf t).1 (idxOf t).2)) (1 / 2) := by
  intro eXf eS eAll idxOf σOf E T
  have hidx_inj : Function.Injective idxOf := by
    intro t₁ t₂ heq
    have h1 : (eAll t₁).1.1 = (eAll t₂).1.1 := congrArg Prod.fst heq
    have h2 : (eAll t₁).2.1 = (eAll t₂).2.1 := congrArg Prod.snd heq
    exact eAll.injective (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
  let eDom : FuncSpace n D ≃ (((Fin n → Bool) × Fin D) → Bool) := Equiv.curry _ _ _ |>.symm
  let T' : Finset ((Fin n → Bool) × Fin D) := T.image idxOf
  let f_dom : ((Fin n → Bool) × Fin D) → Bool → ℝ := fun xs b =>
    if xs ∈ T' then IK10MomentMethodChernoffCore.boolInd (E xs b) else 1
  have hprod_eq : ∀ F : FuncSpace n D,
      IK10MomentMethodChernoffCore.subsetProd
        (fun t F' => E (idxOf t) (F' (idxOf t).1 (idxOf t).2)) T F =
      ∏ xs : (Fin n → Bool) × Fin D, f_dom xs (eDom F xs) := by
    intro F
    unfold IK10MomentMethodChernoffCore.subsetProd
    have hsplit : (∏ xs : (Fin n → Bool) × Fin D, f_dom xs (eDom F xs)) =
        ∏ xs ∈ T', f_dom xs (eDom F xs) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun xs => xs ∈ T')
        (fun xs => f_dom xs (eDom F xs))]
      have h1 : (Finset.univ.filter fun xs => xs ∈ T') = T' := by ext xs; simp
      have h2 : ∏ xs ∈ Finset.univ.filter (fun xs => ¬ xs ∈ T'), f_dom xs (eDom F xs) = 1 :=
        Finset.prod_eq_one fun xs hxs => by simp [f_dom, (Finset.mem_filter.mp hxs).2]
      rw [h1, h2, mul_one]
    rw [hsplit, Finset.prod_image (fun _ _ _ _ h => hidx_inj h)]
    refine Finset.prod_congr rfl fun t ht => ?_
    have him : idxOf t ∈ T' := Finset.mem_image_of_mem idxOf ht
    simp [f_dom, him, eDom]
    rfl
  unfold IK10MomentMethodChernoffCore.expect IK10MomentMethodChernoffCore.unifProbDist
  dsimp only
  have hsum_dom :
      (∑ F : FuncSpace n D, ∏ xs : (Fin n → Bool) × Fin D, f_dom xs (eDom F xs)) =
      ∑ g : ((Fin n → Bool) × Fin D) → Bool, ∏ xs : (Fin n → Bool) × Fin D, f_dom xs (g xs) :=
    Equiv.sum_comp eDom (fun g => ∏ xs : (Fin n → Bool) × Fin D, f_dom xs (g xs))
  simp_rw [hprod_eq, ← Finset.mul_sum]
  rw [hsum_dom, ← Fintype.prod_sum, Fintype.card_congr eDom]
  have hcard : (Fintype.card (((Fin n → Bool) × Fin D) → Bool) : ℝ)⁻¹ =
      ∏ _xs : (Fin n → Bool) × Fin D, ((Fintype.card Bool : ℝ)⁻¹) := by
    rw [Fintype.card_fun, Nat.cast_pow, ← inv_pow, Finset.prod_const, Finset.card_univ]
  rw [hcard, ← Finset.prod_mul_distrib]
  have hfac : ∀ xs : (Fin n → Bool) × Fin D,
      (Fintype.card Bool : ℝ)⁻¹ * ∑ b : Bool, f_dom xs b ≤ if xs ∈ T' then 1 / 2 else 1 := by
    intro xs
    by_cases hxs : xs ∈ T'
    · simp only [hxs, ↓reduceIte, f_dom, IK10MomentMethodChernoffCore.boolInd, E]
      rw [Fintype.sum_bool, Fintype.card_bool]
      by_cases hσ : σOf xs = true <;> simp [hσ]
    · simp only [hxs, ↓reduceIte, f_dom]
      simp [Fintype.card_bool]
  have hprod_le :
      (∏ xs : (Fin n → Bool) × Fin D, ((Fintype.card Bool : ℝ)⁻¹ * ∑ b : Bool, f_dom xs b)) ≤
      ∏ xs : (Fin n → Bool) × Fin D, (if xs ∈ T' then (1 / 2 : ℝ) else 1) := by
    refine Finset.prod_le_prod₀ (fun xs _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun b _ => by
        dsimp only [f_dom]; split_ifs <;>
          [exact IK10MomentMethodChernoffCore.boolInd_nonneg _; exact zero_le_one]))
      fun xs _ => hfac xs
  have hrhs : (∏ xs : (Fin n → Bool) × Fin D, (if xs ∈ T' then (1 / 2 : ℝ) else 1)) =
      (1 / 2 : ℝ) ^ T.card := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun xs => xs ∈ T')]
    have h1 : (Finset.univ.filter fun xs => xs ∈ T') = T' := by ext xs; simp
    have h2 : ∏ xs ∈ Finset.univ.filter (fun xs => ¬ xs ∈ T'),
        (if xs ∈ T' then (1 / 2 : ℝ) else 1) = 1 :=
      Finset.prod_eq_one fun xs hxs => by simp [(Finset.mem_filter.mp hxs).2]
    rw [h1, h2, mul_one]
    have h3 : ∏ xs ∈ T', (if xs ∈ T' then (1 / 2 : ℝ) else 1) = ∏ _xs ∈ T', (1 / 2 : ℝ) :=
      Finset.prod_congr rfl fun xs hxs => by simp [hxs]
    rw [h3, Finset.prod_const, Finset.card_image_of_injective T hidx_inj]
  exact le_trans hprod_le (le_of_eq hrhs)

open Classical in
private lemma thm7BadTriple_prob_le {n D K₁ K₂ : Nat} {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (p : Finset (Fin n → Bool) × Finset (Fin D) × (Fin K₂ → Bool))
    (hXf_card : p.1.card = K₁) (hS_card : p.2.1.card = K₂) :
    IK10MomentMethodChernoffCore.probEvent
      (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n D)) (thm7BadTriple n D K₁ K₂ ε p) ≤
    Real.exp (-2 * (ε : ℝ) ^ 2 * (K₁ : ℝ) * (K₂ : ℝ)) := by
  rcases p with ⟨Xf, S, σ⟩
  dsimp only at hXf_card hS_card
  let eXf : Fin K₁ ≃ ↑Xf := finsetEquivFin Xf hXf_card
  let eS : Fin K₂ ≃ ↑S := (S.orderIsoOfFin hS_card).toEquiv
  let eAll : Fin (K₁ * K₂) ≃ (↑Xf × ↑S) :=
    (finProdFinEquiv (m := K₁) (n := K₂)).symm.trans (Equiv.prodCongr eXf eS)
  let idxOf : Fin (K₁ * K₂) → (Fin n → Bool) × Fin D := fun t => ((eAll t).1.1, (eAll t).2.1)
  let σOf : ((Fin n → Bool) × Fin D) → Bool := fun xs =>
    if h : xs.2 ∈ S then σ (eS.symm ⟨xs.2, h⟩) else false
  let E : ((Fin n → Bool) × Fin D) → Bool → Bool := fun xs b => decide (b = σOf xs)
  have hAll_dom := thm7BadTriple_hasAllSubsetProd Xf S σ hXf_card hS_card
  let X_t : Fin (K₁ * K₂) → FuncSpace n D → Bool :=
    fun t F => E (idxOf t) (F (idxOf t).1 (idxOf t).2)
  have hhoeff := IK10MomentMethodChernoffCore.ik10_hoeffding_upper
    (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n D)) X_t
    (γ := 1 / 2 + (ε : ℝ)) (δ := 1 / 2) (by norm_num)
    (by linarith [Rat.cast_pos (K := ℝ).mpr hε0])
    (by linarith [Rat.cast_lt (K := ℝ).mpr hε1]) hAll_dom
  have hmono :
      IK10MomentMethodChernoffCore.probEvent
        (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n D))
        (thm7BadTriple n D K₁ K₂ ε (Xf, S, σ)) ≤
      IK10MomentMethodChernoffCore.probEvent
        (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n D))
        (fun F => (1 / 2 + (ε : ℝ)) * ((K₁ * K₂ : ℕ) : ℝ) ≤
          (IK10MomentMethodChernoffCore.hitCount X_t F : ℝ)) := by
    refine IK10MomentMethodChernoffCore.probEvent_mono _ fun F ⟨hSc, hgt⟩ => ?_
    have hev_sum :
        (∑ j : Fin K₂, ∑ x ∈ Xf, sgnBool (σ j) * sgnBool (F x ((S.orderIsoOfFin hSc).toEquiv j).1)) =
        2 * (IK10MomentMethodChernoffCore.hitCount X_t F : ℚ) - ((K₁ * K₂ : ℕ) : ℚ) := by
      have hhit : (IK10MomentMethodChernoffCore.hitCount X_t F : ℚ) =
          ∑ j : Fin K₂, ∑ x ∈ Xf,
            if F x ((S.orderIsoOfFin hSc).toEquiv j).1 = σ j then (1 : ℚ) else 0 := by
        unfold IK10MomentMethodChernoffCore.hitCount IK10MomentMethodChernoffCore.hitSet
        have hcard_sum : (Finset.univ.filter fun t : Fin (K₁ * K₂) => X_t t F = true).card =
            ∑ t : Fin (K₁ * K₂), if X_t t F = true then 1 else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        rw [hcard_sum]
        have h1 : (∑ t : Fin (K₁ * K₂), if X_t t F = true then (1 : ℚ) else 0) =
            ∑ p : ↑Xf × ↑S, if F p.1.1 p.2.1 = σ (eS.symm p.2) then (1 : ℚ) else 0 := by
          rw [← Equiv.sum_comp eAll.symm]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hinv : eAll (eAll.symm t) = t := Equiv.apply_symm_apply _ _
          have htrue : X_t (eAll.symm t) F = true ↔
              F (eAll (eAll.symm t)).1.1 (eAll (eAll.symm t)).2.1 = σ (eS.symm (eAll (eAll.symm t)).2) := by
            simp only [X_t, E, idxOf, σOf, decide_eq_true_eq, (eAll (eAll.symm t)).2.2, ↓reduceDIte]
          simp only [htrue, hinv]
        push_cast [h1]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        have hS_sum : (∑ s : ↑S, ∑ x : ↑Xf, if F x.1 s.1 = σ (eS.symm s) then (1 : ℚ) else 0) =
            ∑ j : Fin K₂, ∑ x : ↑Xf, if F x.1 (eS j).1 = σ j then (1 : ℚ) else 0 := by
          rw [← Equiv.sum_comp eS]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp
        rw [hS_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hord : (S.orderIsoOfFin hSc).toEquiv j = eS j := rfl
        rw [hord, ← Finset.sum_coe_sort Xf]
      have hterm : ∀ j : Fin K₂, ∀ x ∈ Xf,
          sgnBool (σ j) * sgnBool (F x ((S.orderIsoOfFin hSc).toEquiv j).1) =
          2 * (if F x ((S.orderIsoOfFin hSc).toEquiv j).1 = σ j then (1 : ℚ) else 0) - 1 := by
        intro j x _
        cases σ j <;> cases F x ((S.orderIsoOfFin hSc).toEquiv j).1 <;> norm_num [sgnBool]
      have hsum_sgn :
          (∑ j : Fin K₂, ∑ x ∈ Xf, sgnBool (σ j) * sgnBool (F x ((S.orderIsoOfFin hSc).toEquiv j).1)) =
          2 * (∑ j : Fin K₂, ∑ x ∈ Xf,
            if F x ((S.orderIsoOfFin hSc).toEquiv j).1 = σ j then (1 : ℚ) else 0) -
          ∑ _j : Fin K₂, ∑ _x ∈ Xf, (1 : ℚ) := by
        simp_rw [Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (hterm j)),
          Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hhit, hsum_sgn]
      simp [Finset.sum_const, hXf_card, Fintype.card_fin, Nat.cast_mul, mul_comm]
    dsimp only at hgt
    rw [hev_sum] at hgt
    push_cast at hgt
    have hq_le : (1 / 2 + ε) * ((K₁ * K₂ : ℕ) : ℚ) ≤
        (IK10MomentMethodChernoffCore.hitCount X_t F : ℚ) := by
      push_cast
      linarith only [hgt]
    have hR := (Rat.cast_le (K := ℝ)).mpr hq_le
    push_cast at hR
    rw [Nat.cast_mul]
    exact hR
  have hsq_eq : -2 * (1 / 2 + (ε : ℝ) - 1 / 2) ^ 2 * ((K₁ * K₂ : ℕ) : ℝ) =
      -2 * (ε : ℝ) ^ 2 * (K₁ : ℝ) * (K₂ : ℝ) := by
    push_cast; ring
  rw [hsq_eq] at hhoeff
  exact le_trans hmono hhoeff

open Classical in
private lemma thm7BadTriple_good_sub {n D k : Nat} {ε δ : ℚ}
    (hK₁_pos : 1 ≤ 2 ^ k) (hK₂_pos : 1 ≤ Nat.ceil (δ * (D : ℚ))) :
    let K₁ := 2 ^ k
    let K₂ := Nat.ceil (δ * (D : ℚ))
    let U : Finset (Finset (Fin n → Bool) × Finset (Fin D) × (Fin K₂ → Bool)) :=
      (Finset.univ.powersetCard K₁) ×ˢ ((Finset.univ.powersetCard K₂) ×ˢ Finset.univ)
    IK10MomentMethodChernoffCore.probEvent
      (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n D))
      (fun F => ¬ ∃ p ∈ U, thm7BadTriple n D K₁ K₂ ε p F) ≤
    IK10MomentMethodChernoffCore.probEvent
      (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n D))
      (fun F => IsProbableExtractor F k ε δ) := by
  intro K₁ K₂ U
  refine IK10MomentMethodChernoffCore.probEvent_mono _ fun F hF => ?_
  intro X hX
  by_contra hbad
  rw [not_lt] at hbad
  have hK₂_le_bad : K₂ ≤ (Finset.univ.filter fun i : Fin D =>
      ε < tvDist (seedOutDist F X i) (unifDist Bool)).card := by
    by_contra hlt
    have hlt' : (Finset.univ.filter fun i : Fin D =>
        ε < tvDist (seedOutDist F X i) (unifDist Bool)).card < K₂ := not_le.mp hlt
    have hltQ : ((Finset.univ.filter fun i : Fin D =>
        ε < tvDist (seedOutDist F X i) (unifDist Bool)).card : ℚ) < δ * (D : ℚ) :=
      Nat.lt_ceil.mp hlt'
    linarith only [hbad, hltQ]
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hK₂_le_bad
  let eS : Fin K₂ ≃ ↑S := (S.orderIsoOfFin hScard).toEquiv
  have hflat_avg : ∀ (Xf : Finset (Fin n → Bool)) (hXfc : Xf.card = K₁),
      ∑ j : Fin K₂, tvDist (seedOutDist F (flatDist Xf (Finset.card_pos.mp
        (by rw [hXfc]; exact hK₁_pos))) (eS j).1) (unifDist Bool) ≤ ε * (K₂ : ℚ) := by
    intro Xf hXfc
    have hXne : Xf.Nonempty := Finset.card_pos.mp (by rw [hXfc]; exact hK₁_pos)
    let v : Fin K₂ → ℚ := fun j => ∑ x ∈ Xf, sgnBool (F x (eS j).1)
    obtain ⟨σ, hσ⟩ := exists_sgn_matching_sum_abs v
    have hnot : ¬ thm7BadTriple n D K₁ K₂ ε (Xf, S, σ) F := fun hb =>
      hF ⟨(Xf, S, σ), Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hXfc⟩,
        Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩,
          Finset.mem_univ _⟩⟩, hb⟩
    have hle_sum : ∑ j : Fin K₂, ∑ x ∈ Xf, sgnBool (σ j) * sgnBool (F x (eS j).1) ≤
        2 * ε * (K₁ : ℚ) * (K₂ : ℚ) := by
      by_contra hgt
      exact hnot ⟨hScard, not_le.mp hgt⟩
    have hsum_abs_eq :
        ∑ j : Fin K₂, |v j| = ∑ j : Fin K₂, ∑ x ∈ Xf, sgnBool (σ j) * sgnBool (F x (eS j).1) := by
      rw [hσ]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [v]
      rw [Finset.mul_sum]
    have htv_sum :
        ∑ j : Fin K₂, tvDist (seedOutDist F (flatDist Xf hXne) (eS j).1) (unifDist Bool) =
        (∑ j : Fin K₂, |v j|) / (2 * (K₁ : ℚ)) := by
      have hper : ∀ j : Fin K₂,
          tvDist (seedOutDist F (flatDist Xf hXne) (eS j).1) (unifDist Bool) =
          |v j| / (2 * (K₁ : ℚ)) := by
        intro j
        rw [tvDist_bool_unif_eq_abs_expect_sgn, expect_seedOutDist_sgn]
        have hexp : (∑ x : Fin n → Bool, (flatDist Xf hXne).p x * sgnBool (F x (eS j).1)) =
            v j / (K₁ : ℚ) := by
          have hrew : ∀ x : Fin n → Bool, (flatDist Xf hXne).p x * sgnBool (F x (eS j).1) =
              if x ∈ Xf then sgnBool (F x (eS j).1) / (K₁ : ℚ) else 0 := by
            intro x
            unfold flatDist; dsimp only
            split_ifs with hx
            · rw [hXfc, one_div, inv_mul_eq_div]
            · simp
          simp_rw [hrew]
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_div]
        rw [hexp, abs_div, abs_of_pos (by positivity : (0 : ℚ) < (K₁ : ℚ))]
        ring
      simp_rw [hper, Finset.sum_div]
    rw [htv_sum, hsum_abs_eq, div_le_iff₀ (by positivity : (0 : ℚ) < 2 * (K₁ : ℚ))]
    linarith only [hle_sum]
  obtain ⟨L, hL_inv, hL_sum, hL_rep⟩ := Trev01ReconstructionLemmaCore.minEntropy_convex_combination_flat X hX
  have hX_avg : ∑ j : Fin K₂, tvDist (seedOutDist F X (eS j).1) (unifDist Bool) ≤ ε * (K₂ : ℚ) :=
    theorem7_flat_lift hK₁_pos F X S hScard hflat_avg L hL_inv hL_sum (by simpa [K₁] using hL_rep)
  have hgt_all : ∀ j : Fin K₂, ε < tvDist (seedOutDist F X (eS j).1) (unifDist Bool) := fun j =>
    (Finset.mem_filter.mp (hSsub (eS j).2)).2
  have hK₂_ne : (Finset.univ : Finset (Fin K₂)).Nonempty := ⟨⟨0, hK₂_pos⟩, Finset.mem_univ _⟩
  have hlt_sum : ε * (K₂ : ℚ) < ∑ j : Fin K₂, tvDist (seedOutDist F X (eS j).1) (unifDist Bool) := by
    have hsum_const : ∑ _j : Fin K₂, ε = ε * (K₂ : ℚ) := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [← hsum_const]
    exact Finset.sum_lt_sum_of_nonempty hK₂_ne fun j _ => hgt_all j
  linarith only [hX_avg, hlt_sum]

open Classical in
/-- **`Theorem 7` (`agors20_theorem7_random_func_probable_ub`, `[AGORS20-E7]`):**
Inlined proof (zero external citation) with explicit absolute constants `(c₁ = 3, c₂ = 8)`:
whenever `k < n`, `0 < δ ≤ 1`, `0 < ε < 1 / 2`,
`log₂(log₂(2 / δ)) + 2 log₂(1 / ε) + 3 ≤ k`, and `8 * (n - k) / (ε² * δ) ≤ D`,
a uniformly random function `F : (Fin n → Bool) → Fin D → Bool` is a `(k, ε, δ)`-probable
extractor with probability at least `99 / 100`. -/
theorem agors20_theorem7_random_func_probable_ub {n D k : Nat} {ε δ : ℚ}
    (hk : k < n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hk_cond : Real.logb 2 (Real.logb 2 (2 / (δ : ℝ))) + 2 * Real.logb 2 (1 / (ε : ℝ)) + 3 ≤ (k : ℝ))
    (hD_cond : (8 : ℝ) * ((n - k : ℕ) : ℝ) / ((ε : ℝ) ^ 2 * (δ : ℝ)) ≤ (D : ℝ)) :
    (99 / 100 : ℝ) ≤
      IK10MomentMethodChernoffCore.probEvent
        (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n D))
        (fun F => IsProbableExtractor F k ε δ) := by
  let K₁ : Nat := 2 ^ k
  let K₂ : Nat := Nat.ceil (δ * (D : ℚ))
  have hK₁_pos : 1 ≤ K₁ := Nat.one_le_pow k 2 (by norm_num)
  have hK₁_le_2n : K₁ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hg1 : 1 ≤ n - k := by omega
  have hgR : (1 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast hg1
  have hε_posR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε0
  have hδ_posR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ0
  have hδ_le1R : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ1
  have hε_lt_halfR : (ε : ℝ) < 1 / 2 := by simpa using Rat.cast_lt (K := ℝ).mpr hε1
  have hD_pos : 0 < D := by
    have h8 : 8 ≤ (D : ℝ) := by
      have : 8 ≤ 8 * ((n - k : ℕ) : ℝ) / ((ε : ℝ) ^ 2 * (δ : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [show (ε : ℝ) ^ 2 * (δ : ℝ) ≤ 1 / 4 by nlinarith]
      linarith
    have : (0 : ℝ) < (D : ℝ) := by linarith
    exact_mod_cast this
  have hK₂_ge_prod : (δ : ℝ) * (D : ℝ) ≤ (K₂ : ℝ) := by
    have hc : δ * (D : ℚ) ≤ (K₂ : ℚ) := Nat.le_ceil _
    have hq := Rat.cast_le (K := ℝ).mpr hc
    push_cast at hq
    exact hq
  have hK₂_pos : 1 ≤ K₂ := by
    have : 0 < δ * (D : ℚ) := mul_pos hδ0 (Nat.cast_pos.mpr hD_pos)
    exact Nat.ceil_pos.mpr this
  have hK₂_le_D : K₂ ≤ D := Nat.ceil_le.mpr (by nlinarith [Nat.cast_nonneg (α := ℚ) D])
  have hε2K₂ : (8 : ℝ) * ((n - k : ℕ) : ℝ) ≤ (ε : ℝ) ^ 2 * (K₂ : ℝ) := by
    have h1 := (div_le_iff₀ (by positivity : 0 < (ε : ℝ) ^ 2 * (δ : ℝ))).mp hD_cond
    have h2 : (ε : ℝ) ^ 2 * ((δ : ℝ) * (D : ℝ)) ≤ (ε : ℝ) ^ 2 * (K₂ : ℝ) :=
      mul_le_mul_of_nonneg_left hK₂_ge_prod (by positivity)
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2k_cond : (8 : ℝ) * (Real.log (2 / (δ : ℝ)) / Real.log 2) / (ε : ℝ) ^ 2 ≤ (K₁ : ℝ) := by
    have hlogb_eq : Real.log (Real.log (2 / (δ : ℝ)) / Real.log 2) +
        2 * Real.log (1 / (ε : ℝ)) + 3 * Real.log 2 ≤ (k : ℝ) * Real.log 2 := by
      unfold Real.logb at hk_cond
      have hmul := mul_le_mul_of_nonneg_right hk_cond (le_of_lt hlog2_pos)
      have hne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
      calc
        Real.log (Real.log (2 / (δ : ℝ)) / Real.log 2) + 2 * Real.log (1 / (ε : ℝ)) + 3 * Real.log 2
            = (Real.log (Real.log (2 / (δ : ℝ)) / Real.log 2) / Real.log 2 +
                2 * (Real.log (1 / (ε : ℝ)) / Real.log 2) + 3) * Real.log 2 := by
              field_simp [hne]
        _ ≤ (k : ℝ) * Real.log 2 := hmul
    have h2d_pos : 0 < Real.log (2 / (δ : ℝ)) / Real.log 2 := by
      have : 2 ≤ 2 / (δ : ℝ) := by rw [le_div_iff₀ hδ_posR]; linarith
      have : 0 < Real.log (2 / (δ : ℝ)) := Real.log_pos (by linarith)
      exact div_pos this hlog2_pos
    have hexp := Real.exp_le_exp.mpr hlogb_eq
    rw [Real.exp_add, Real.exp_add, Real.exp_log h2d_pos,
      show Real.exp (2 * Real.log (1 / (ε : ℝ))) = (1 / (ε : ℝ)) ^ 2 by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (by positivity)],
      show Real.exp (3 * Real.log 2) = 8 by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (by norm_num)]
        norm_num,
      show Real.exp ((k : ℝ) * Real.log 2) = (K₁ : ℝ) by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num), Nat.cast_pow, Nat.cast_ofNat]] at hexp
    have hre : (8 : ℝ) * (Real.log (2 / (δ : ℝ)) / Real.log 2) / (ε : ℝ) ^ 2 =
        (Real.log (2 / (δ : ℝ)) / Real.log 2) * (1 / (ε : ℝ)) ^ 2 * 8 := by ring
    rw [hre]
    exact hexp
  let U : Finset (Finset (Fin n → Bool) × Finset (Fin D) × (Fin K₂ → Bool)) :=
    (Finset.univ.powersetCard K₁) ×ˢ ((Finset.univ.powersetCard K₂) ×ˢ Finset.univ)
  have hper_triple : ∀ p ∈ U,
      IK10MomentMethodChernoffCore.probEvent
        (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n D))
        (thm7BadTriple n D K₁ K₂ ε p) ≤
      Real.exp (-2 * (ε : ℝ) ^ 2 * (K₁ : ℝ) * (K₂ : ℝ)) := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hXf, hp2⟩
    rcases Finset.mem_product.mp hp2 with ⟨hS, _⟩
    exact thm7BadTriple_prob_le hε0 hε1 p (Finset.mem_powersetCard.mp hXf).2
      (Finset.mem_powersetCard.mp hS).2
  have hunion := le_trans (probEvent_exists_mem_le
    (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n D)) U (thm7BadTriple n D K₁ K₂ ε))
    (Finset.sum_le_sum hper_triple)
  have hsum_le :
      (∑ _p ∈ U, Real.exp (-2 * (ε : ℝ) ^ 2 * (K₁ : ℝ) * (K₂ : ℝ))) ≤
      (Nat.choose (2 ^ n) K₁ : ℝ) * (Nat.choose D K₂ : ℝ) * (2 : ℝ) ^ K₂ *
        Real.exp (-2 * (ε : ℝ) ^ 2 * (K₁ : ℝ) * (K₂ : ℝ)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hUcard : (U.card : ℝ) = (Nat.choose (2 ^ n) K₁ : ℝ) * (Nat.choose D K₂ : ℝ) * (2 : ℝ) ^ K₂ := by
      dsimp only [U]
      simp only [Finset.card_product, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      push_cast; ring
    rw [hUcard]
  have hchoose1 : (Nat.choose (2 ^ n) K₁ : ℝ) ≤
      Real.exp ((K₁ : ℝ) * (1 + ((n - k : ℕ) : ℝ) * Real.log 2)) := by
    have hc := choose_le_exp_mul_div_pow (2 ^ n) hK₁_pos
    have heq : Real.exp 1 * ((2 ^ n : ℕ) : ℝ) / (K₁ : ℝ) =
        Real.exp (1 + ((n - k : ℕ) : ℝ) * Real.log 2) := by
      have hsplit : n = k + (n - k) := by omega
      have h2n : ((2 ^ n : ℕ) : ℝ) = (K₁ : ℝ) * (2 : ℝ) ^ (n - k) := by
        dsimp only [K₁]
        push_cast
        conv_lhs => rw [hsplit, pow_add]
      have hK₁_ne : (K₁ : ℝ) ≠ 0 := by positivity
      rw [h2n, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num)]
      field_simp [hK₁_ne]
    rw [heq, ← Real.exp_nat_mul] at hc
    exact hc
  have hchoose2 : (Nat.choose D K₂ : ℝ) * (2 : ℝ) ^ K₂ ≤
      Real.exp ((K₂ : ℝ) * (1 + Real.log 2 + Real.log ((D : ℝ) / (K₂ : ℝ)))) := by
    have hc := choose_le_exp_mul_div_pow D hK₂_pos
    have hD_posR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
    have hK₂_posR : (0 : ℝ) < (K₂ : ℝ) := Nat.cast_pos.mpr hK₂_pos
    have hpow : (Real.exp 1 * (D : ℝ) / (K₂ : ℝ)) ^ K₂ * (2 : ℝ) ^ K₂ =
        Real.exp ((K₂ : ℝ) * (1 + Real.log 2 + Real.log ((D : ℝ) / (K₂ : ℝ)))) := by
      rw [← mul_pow]
      have hbase : Real.exp 1 * (D : ℝ) / (K₂ : ℝ) * 2 =
          Real.exp (1 + Real.log 2 + Real.log ((D : ℝ) / (K₂ : ℝ))) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (div_pos hD_posR hK₂_posR)]
        ring
      rw [hbase, ← Real.exp_nat_mul]
    calc
      (Nat.choose D K₂ : ℝ) * (2 : ℝ) ^ K₂
          ≤ (Real.exp 1 * (D : ℝ) / (K₂ : ℝ)) ^ K₂ * (2 : ℝ) ^ K₂ :=
            mul_le_mul_of_nonneg_right hc (by positivity)
      _ = Real.exp ((K₂ : ℝ) * (1 + Real.log 2 + Real.log ((D : ℝ) / (K₂ : ℝ)))) := hpow
  have hexp_neg5 :
      (Nat.choose (2 ^ n) K₁ : ℝ) * (Nat.choose D K₂ : ℝ) * (2 : ℝ) ^ K₂ *
        Real.exp (-2 * (ε : ℝ) ^ 2 * (K₁ : ℝ) * (K₂ : ℝ)) ≤
      Real.exp (-5) := by
    have hprod_bound :
        (Nat.choose (2 ^ n) K₁ : ℝ) * ((Nat.choose D K₂ : ℝ) * (2 : ℝ) ^ K₂) *
          Real.exp (-2 * (ε : ℝ) ^ 2 * (K₁ : ℝ) * (K₂ : ℝ)) ≤
        Real.exp ((K₁ : ℝ) * (1 + ((n - k : ℕ) : ℝ) * Real.log 2) +
          (K₂ : ℝ) * (1 + Real.log 2 + Real.log ((D : ℝ) / (K₂ : ℝ))) -
          2 * (ε : ℝ) ^ 2 * (K₁ : ℝ) * (K₂ : ℝ)) := by
      have hm1 := mul_le_mul hchoose1 hchoose2 (by positivity) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_right hm1
        (le_of_lt (Real.exp_pos (-2 * (ε : ℝ) ^ 2 * (K₁ : ℝ) * (K₂ : ℝ))))
      rw [← Real.exp_add, ← Real.exp_add] at hm2
      simpa [sub_eq_add_neg, add_assoc] using hm2
    have hexp_le5 :
        (K₁ : ℝ) * (1 + ((n - k : ℕ) : ℝ) * Real.log 2) +
          (K₂ : ℝ) * (1 + Real.log 2 + Real.log ((D : ℝ) / (K₂ : ℝ))) -
          2 * (ε : ℝ) ^ 2 * (K₁ : ℝ) * (K₂ : ℝ) ≤ -5 := by
      have hterm1 : (K₁ : ℝ) * (1 + ((n - k : ℕ) : ℝ) * Real.log 2) ≤
          (1 / 4 : ℝ) * (ε : ℝ) ^ 2 * (K₁ : ℝ) * (K₂ : ℝ) := by
        have h1 : 1 + ((n - k : ℕ) : ℝ) * Real.log 2 ≤ 2 * ((n - k : ℕ) : ℝ) := by
          have hln2 := le_of_lt real_log_two_lt_one
          nlinarith
        have h2 : 2 * ((n - k : ℕ) : ℝ) ≤ (1 / 4 : ℝ) * (ε : ℝ) ^ 2 * (K₂ : ℝ) := by linarith
        calc
          (K₁ : ℝ) * (1 + ((n - k : ℕ) : ℝ) * Real.log 2)
              ≤ (K₁ : ℝ) * ((1 / 4 : ℝ) * (ε : ℝ) ^ 2 * (K₂ : ℝ)) :=
                mul_le_mul_of_nonneg_left (le_trans h1 h2) (by positivity)
          _ = (1 / 4 : ℝ) * (ε : ℝ) ^ 2 * (K₁ : ℝ) * (K₂ : ℝ) := by ring
      have hDK_le : (D : ℝ) / (K₂ : ℝ) ≤ 1 / (δ : ℝ) := by
        have hK₂_posR : (0 : ℝ) < (K₂ : ℝ) := Nat.cast_pos.mpr hK₂_pos
        rw [div_le_div_iff₀ hK₂_posR hδ_posR]
        linarith
      have hterm2 : (K₂ : ℝ) * (1 + Real.log 2 + Real.log ((D : ℝ) / (K₂ : ℝ))) ≤
          (1 / 2 : ℝ) * (ε : ℝ) ^ 2 * (K₁ : ℝ) * (K₂ : ℝ) := by
        have hlog_dk : Real.log ((D : ℝ) / (K₂ : ℝ)) ≤ Real.log (1 / (δ : ℝ)) :=
          Real.log_le_log (div_pos (Nat.cast_pos.mpr hD_pos) (Nat.cast_pos.mpr hK₂_pos)) hDK_le
        have hlog2_ge := nine_div_thirteen_le_log_two
        have h2k_expand : (1 / 2 : ℝ) * (ε : ℝ) ^ 2 * (K₁ : ℝ) ≥
            (4 : ℝ) * (Real.log 2 + Real.log (1 / (δ : ℝ))) / Real.log 2 := by
          have hlog_eq : Real.log (2 / (δ : ℝ)) = Real.log 2 + Real.log (1 / (δ : ℝ)) := by
            rw [show 2 / (δ : ℝ) = 2 * (1 / (δ : ℝ)) by ring, Real.log_mul (by norm_num) (by positivity)]
          have h1 := mul_le_mul_of_nonneg_left h2k_cond (sq_nonneg (ε : ℝ))
          have h2 : (ε : ℝ) ^ 2 * ((8 : ℝ) * (Real.log (2 / (δ : ℝ)) / Real.log 2) / (ε : ℝ) ^ 2) =
              8 * Real.log (2 / (δ : ℝ)) / Real.log 2 := by
            field_simp [ne_of_gt hε_posR]
          rw [h2, hlog_eq] at h1
          have h1' := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
          have h_eq1 : 1 / 2 * (8 * (Real.log 2 + Real.log (1 / (δ : ℝ))) / Real.log 2) =
              4 * (Real.log 2 + Real.log (1 / (δ : ℝ))) / Real.log 2 := by ring
          have h_eq2 : 1 / 2 * ((ε : ℝ) ^ 2 * (K₁ : ℝ)) = 1 / 2 * (ε : ℝ) ^ 2 * (K₁ : ℝ) := by ring
          rw [h_eq1, h_eq2] at h1'
          exact h1'
        have hcomp : 1 + Real.log 2 + Real.log ((D : ℝ) / (K₂ : ℝ)) ≤
            (4 : ℝ) * (Real.log 2 + Real.log (1 / (δ : ℝ))) / Real.log 2 := by
          have hln2_lt : Real.log 2 < 1 := real_log_two_lt_one
          have hlog1d_nn : 0 ≤ Real.log (1 / (δ : ℝ)) :=
            Real.log_nonneg (by rw [le_div_iff₀ hδ_posR]; linarith)
          have hrhs1 : (4 : ℝ) + 4 * Real.log (1 / (δ : ℝ)) ≤
              (4 : ℝ) * (Real.log 2 + Real.log (1 / (δ : ℝ))) / Real.log 2 := by
            rw [le_div_iff₀ hlog2_pos]
            nlinarith
          have hlhs1 : 1 + Real.log 2 + Real.log ((D : ℝ) / (K₂ : ℝ)) ≤
              2 + Real.log (1 / (δ : ℝ)) := by linarith [hln2_lt]
          linarith
        calc
          (K₂ : ℝ) * (1 + Real.log 2 + Real.log ((D : ℝ) / (K₂ : ℝ)))
              ≤ (K₂ : ℝ) * ((1 / 2 : ℝ) * (ε : ℝ) ^ 2 * (K₁ : ℝ)) :=
                mul_le_mul_of_nonneg_left (le_trans hcomp h2k_expand) (by positivity)
          _ = (1 / 2 : ℝ) * (ε : ℝ) ^ 2 * (K₁ : ℝ) * (K₂ : ℝ) := by ring
      have hleft_budget : 5 ≤ (5 / 4 : ℝ) * (ε : ℝ) ^ 2 * (K₁ : ℝ) * (K₂ : ℝ) := by
        have h1 : (ε : ℝ) ^ 2 * (K₂ : ℝ) ≥ 8 := by linarith
        have h2 : (K₁ : ℝ) ≥ 1 := by exact_mod_cast hK₁_pos
        nlinarith
      linarith
    calc
      (Nat.choose (2 ^ n) K₁ : ℝ) * (Nat.choose D K₂ : ℝ) * (2 : ℝ) ^ K₂ *
          Real.exp (-2 * (ε : ℝ) ^ 2 * (K₁ : ℝ) * (K₂ : ℝ))
          = (Nat.choose (2 ^ n) K₁ : ℝ) * ((Nat.choose D K₂ : ℝ) * (2 : ℝ) ^ K₂) *
              Real.exp (-2 * (ε : ℝ) ^ 2 * (K₁ : ℝ) * (K₂ : ℝ)) := by ring
      _ ≤ _ := hprod_bound
      _ ≤ Real.exp (-5) := Real.exp_le_exp.mpr hexp_le5
  have hexp5_lt : Real.exp (-5) ≤ (1 / 100 : ℝ) := by
    have he1 : (8 : ℝ) / 3 ≤ Real.exp 1 := by
      have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
      norm_num at hsum; linarith
    have he5 : (100 : ℝ) ≤ Real.exp 5 := by
      have hpow : ((8 : ℝ) / 3) ^ 5 ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) he1 5
      have h100 : (100 : ℝ) ≤ ((8 : ℝ) / 3) ^ 5 := by norm_num
      have he : (Real.exp 1) ^ 5 = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
      linarith
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) he5
  have hbad_lt :
      IK10MomentMethodChernoffCore.probEvent
        (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n D))
        (fun F => ∃ p ∈ U, thm7BadTriple n D K₁ K₂ ε p F) ≤ 1 / 100 :=
    le_trans hunion (le_trans hsum_le (le_trans hexp_neg5 hexp5_lt))
  have hgood_sub := thm7BadTriple_good_sub (n := n) (k := k) (ε := ε) hK₁_pos hK₂_pos
  have hcompl := IK10MomentMethodChernoffCore.probEvent_not
    (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n D))
    (fun F => ∃ p ∈ U, thm7BadTriple n D K₁ K₂ ε p F)
  linarith only [hbad_lt, hgood_sub, hcompl]

end RandomFunctionUpperBound

/-! ## Section 4: Explicit-Beats-Random Separation (`Θ(1/ε)` vs. `Ω(1/ε²)`) -/

section ExplicitBeatsRandomSeparation

open Classical in
/-- **Explicit-Beats-Random Concrete Separation (`agors20_explicit_beats_random_separation`):**
For EVERY `n ≥ 700` with `k = n - 100` (`g = 100`) and `ε = 1 / 2 ^ 110`:
1. The explicit cyclic-shift extractor `cyclicShiftExt n (n - 100) (1 / 2 ^ 110)` is an
   unconditional `(k, ε)`-somewhere extractor using `D_exp = 2 ^ 209 + 1` seeds (`O(1 / ε)`).
2. Yet for ANY `D_rand ≤ 2 ^ 220` (`= (n - k) / (100 * ε ^ 2)` — e.g. `D_rand = 2 ^ 220`,
   over `2047×` larger than `D_exp`!), a uniformly random `F : (Fin n → Bool) → Fin D_rand → Bool`
   is a `(k, ε)`-somewhere extractor with probability at most `(2 : ℝ) ^ (-((2 ^ (n / 100) : ℕ) : ℝ))`. -/
theorem agors20_explicit_beats_random_separation {n D_rand : Nat} (hn : 700 ≤ n)
    (hD_rand : D_rand ≤ 2 ^ 220) :
    let k := n - 100
    let ε : ℚ := 1 / 2 ^ 110
    let D_exp := cyclicShiftE n k ε + 1
    IsSomewhereExtractor (cyclicShiftExt n k ε) k ε ∧
      D_exp = 2 ^ 209 + 1 ∧
      IK10MomentMethodChernoffCore.probEvent
        (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n D_rand))
        (fun F => IsSomewhereExtractor F k ε) ≤
        (2 : ℝ) ^ (-(((2 ^ (n / 100) : ℕ) : ℝ))) := by
  intro k ε D_exp
  have hε_thresh : (1 : ℚ) / (2 * (2 : ℚ) ^ k) ≤ ε := by
    have hk_ge : 600 ≤ k := by omega
    have hpow : (2 : ℚ) ^ 110 ≤ 2 * (2 : ℚ) ^ k := by
      have : 2 ^ 110 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hq : ((2 ^ 110 : ℕ) : ℚ) ≤ ((2 ^ k : ℕ) : ℚ) := by exact_mod_cast this
      push_cast at hq
      linarith
    dsimp only [ε]
    rw [one_div, one_div]
    exact inv_anti₀ (by positivity) hpow
  have hD_exp_eq : D_exp = 2 ^ 209 + 1 := by
    have h1 : cyclicShiftE n k ε = 2 ^ 209 := by
      rw [cyclicShiftE_eq_ceil_pow_sub (by omega : k < n)]
      have hnk : n - k - 1 = 99 := by omega
      rw [hnk]
      have hdiv : (2 : ℚ) ^ 99 / (1 / (2 : ℚ) ^ 110) = ((2 ^ 209 : ℕ) : ℚ) := by
        push_cast
        rw [div_div_eq_mul_div, div_one, ← pow_add, show (99 : Nat) + 110 = 209 by norm_num]
        norm_cast
      rw [hdiv]
      exact Nat.ceil_natCast (2 ^ 209)
    dsimp only [D_exp]
    rw [h1]
  have hε_lo : (2 : ℝ) ^ (-(6 * ((n + k : ℕ) : ℝ) / 25)) ≤ (ε : ℝ) := by
    have hMk : 1300 ≤ n + k := by omega
    have hexp : -(6 * ((n + k : ℕ) : ℝ) / 25) ≤ -110 := by
      have hR : (1300 : ℝ) ≤ ((n + k : ℕ) : ℝ) := by exact_mod_cast hMk
      linarith
    have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    have he : (ε : ℝ) = (2 : ℝ) ^ (-110 : ℝ) := by
      dsimp only [ε]
      push_cast
      rw [show (-110 : ℝ) = -((110 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast, one_div]
    linarith
  have hε_hi : ε ≤ 1 / 100 := by
    have hpow : (100 : ℚ) ≤ (2 : ℚ) ^ 110 := by
      have : 100 ≤ 2 ^ 110 := le_trans (by norm_num : 100 ≤ 2 ^ 7)
        (Nat.pow_le_pow_right (by norm_num) (by norm_num))
      exact_mod_cast this
    dsimp only [ε]
    rw [one_div, one_div]
    exact inv_anti₀ (by norm_num) hpow
  have hD_le : (D_rand : ℝ) ≤ ((n - k : ℕ) : ℝ) / (100 * (ε : ℝ) ^ 2) := by
    have hnk : n - k = 100 := by omega
    rw [hnk]
    have hdiv : ((100 : ℕ) : ℝ) / (100 * ((ε : ℝ) ^ 2)) = (2 : ℝ) ^ 220 := by
      dsimp only [ε]
      push_cast
      rw [div_pow, one_pow, ← pow_mul, mul_comm 110 2, show 2 * 110 = 220 by norm_num]
      have h2ne : (2 : ℝ) ^ 220 ≠ 0 := by positivity
      rw [div_eq_iff (by positivity)]
      field_simp [h2ne]
    rw [hdiv]
    have hR : (D_rand : ℝ) ≤ ((2 ^ 220 : ℕ) : ℝ) := by exact_mod_cast hD_rand
    rw [Nat.cast_pow, Nat.cast_ofNat] at hR
    exact hR
  exact ⟨agors20_theorem2_cyclic_shift_somewhere_ext hε_thresh, hD_exp_eq,
    agors20_theorem3_random_func_somewhere_lb hn le_rfl hε_lo hε_hi hD_le⟩

private lemma two_pow_succ_add_99 (t : Nat) :
    2 ^ (t + 99) + 1 ≤ 2 ^ (t + 100) := by
  have hp : 1 ≤ 2 ^ (t + 99) := Nat.one_le_pow _ 2 (by norm_num)
  have heq : t + 100 = (t + 99) + 1 := by omega
  rw [heq, Nat.pow_succ 2 (t + 99)]
  omega

private lemma sub_101_add_100_le (t : Nat) (ht : 200 ≤ t) : (t - 101) + (t + 100) ≤ 2 * t := by
  omega

open Classical in
/-- **Unbounded Explicit-Beats-Random Quadratic Seed Gap (`agors20_explicit_beats_random_unbounded_gap`):**
For EVERY factor `C : ℕ`, there exist `n, k, ε, D_exp, D_rand` such that `C * D_exp ≤ D_rand`,
explicit `cyclicShiftExt` succeeds with `D_exp` seeds, while random `D_rand`-seed functions fail
with probability `≥ 1 - 2 ^ (-(2 ^ (n / 100)))`. -/
theorem agors20_explicit_beats_random_unbounded_gap (C : Nat) :
    ∃ (n k D_exp D_rand : Nat) (ε : ℚ),
      700 ≤ n ∧ k < n ∧ C * D_exp ≤ D_rand ∧
      (1 : ℚ) / (2 * (2 : ℚ) ^ k) ≤ ε ∧
      cyclicShiftE n k ε + 1 = D_exp ∧
      IsSomewhereExtractor (cyclicShiftExt n k ε) k ε ∧
      IK10MomentMethodChernoffCore.probEvent
        (IK10MomentMethodChernoffCore.unifProbDist (FuncSpace n D_rand))
        (fun F => IsSomewhereExtractor F k ε) ≤
        (2 : ℝ) ^ (-(((2 ^ (n / 100) : ℕ) : ℝ))) := by
  let t : Nat := C + 200
  let n : Nat := 10 * t
  let k : Nat := n - 100
  let ε : ℚ := 1 / (2 : ℚ) ^ t
  let D_exp := cyclicShiftE n k ε + 1
  let D_rand := 2 ^ (2 * t)
  have ht200 : 200 ≤ t := by omega
  have hn700 : 700 ≤ n := by omega
  have hkn : k < n := by omega
  have hε_thresh : (1 : ℚ) / (2 * (2 : ℚ) ^ k) ≤ ε := by
    have hk_ge : t ≤ k := by omega
    have hpow : (2 : ℚ) ^ t ≤ 2 * (2 : ℚ) ^ k := by
      have : 2 ^ t ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk_ge
      have hq : ((2 ^ t : ℕ) : ℚ) ≤ ((2 ^ k : ℕ) : ℚ) := by exact_mod_cast this
      push_cast at hq
      have h2k_nn : (0 : ℚ) ≤ (2 : ℚ) ^ k := by positivity
      linarith
    have h1 : (1 : ℚ) / (2 * (2 : ℚ) ^ k) ≤ 1 / (2 : ℚ) ^ t :=
      one_div_le_one_div_of_le (by positivity) hpow
    exact h1
  have hE_eq : cyclicShiftE n k ε = 2 ^ (t + 99) := by
    rw [cyclicShiftE_eq_ceil_pow_sub hkn]
    have hnk : n - k - 1 = 99 := by omega
    rw [hnk]
    have hdiv : (2 : ℚ) ^ 99 / (1 / (2 : ℚ) ^ t) = ((2 ^ (t + 99) : ℕ) : ℚ) := by
      push_cast
      rw [div_div_eq_mul_div, div_one, ← pow_add, add_comm]
    rw [hdiv]
    exact Nat.ceil_natCast (2 ^ (t + 99))
  have hCD : C * D_exp ≤ D_rand := by
    have hC_le : C ≤ 2 ^ (t - 101) := by
      have hpow_ge : ∀ m : Nat, m + 1 ≤ 2 ^ m := by
        intro m
        induction m with
        | zero => norm_num
        | succ r ih => rw [Nat.pow_succ]; omega
      have h1 := hpow_ge (t - 101)
      omega
    have hD_exp_le : D_exp ≤ 2 ^ (t + 100) := by
      have : cyclicShiftE n k ε + 1 = 2 ^ (t + 99) + 1 := by rw [hE_eq]
      have hle := two_pow_succ_add_99 t
      dsimp only [D_exp]; omega
    have hexp_le := sub_101_add_100_le t ht200
    calc
      C * D_exp ≤ 2 ^ (t - 101) * 2 ^ (t + 100) := Nat.mul_le_mul hC_le hD_exp_le
      _ = 2 ^ ((t - 101) + (t + 100)) := (Nat.pow_add _ _ _).symm
      _ ≤ 2 ^ (2 * t) := Nat.pow_le_pow_right (by norm_num) hexp_le
  have hε_lo : (2 : ℝ) ^ (-(6 * ((n + k : ℕ) : ℝ) / 25)) ≤ (ε : ℝ) := by
    have hexp : -(6 * ((n + k : ℕ) : ℝ) / 25) ≤ -(t : ℝ) := by
      have hMk : 20 * t ≤ n + k + 100 := by omega
      have hR : 20 * (t : ℝ) ≤ ((n + k : ℕ) : ℝ) + 100 := by exact_mod_cast hMk
      have htR : (200 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht200
      linarith
    have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    have he : (ε : ℝ) = (2 : ℝ) ^ (-(t : ℝ)) := by
      dsimp only [ε]
      push_cast
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
      ring
    linarith
  have hε_hi : ε ≤ 1 / 100 := by
    have hpow : (100 : ℚ) ≤ (2 : ℚ) ^ t := by
      have : 100 ≤ 2 ^ t := le_trans (by norm_num : 100 ≤ 2 ^ 7)
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact_mod_cast this
    dsimp only [ε]
    rw [one_div, one_div]
    exact inv_anti₀ (by norm_num) hpow
  have hD_le : (D_rand : ℝ) ≤ ((n - k : ℕ) : ℝ) / (100 * (ε : ℝ) ^ 2) := by
    have hnk : n - k = 100 := by omega
    rw [hnk]
    have hdiv : ((100 : ℕ) : ℝ) / (100 * ((ε : ℝ) ^ 2)) = ((2 ^ (2 * t) : ℕ) : ℝ) := by
      dsimp only [ε]
      push_cast
      rw [div_pow, one_pow, ← pow_mul, mul_comm t 2]
      field_simp
    rw [hdiv]
  exact ⟨n, k, D_exp, D_rand, ε, hn700, hkn, hCD, hε_thresh, rfl,
    agors20_theorem2_cyclic_shift_somewhere_ext hε_thresh,
    agors20_theorem3_random_func_somewhere_lb hn700 le_rfl hε_lo hε_hi hD_le⟩

end ExplicitBeatsRandomSeparation

end PNP.AGORS20CyclicShiftAndRandomFuncTheorem
