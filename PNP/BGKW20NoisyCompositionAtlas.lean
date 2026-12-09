/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BGKW20NoisyQueryCore
import PNP.BGKW20PostBPPXorGapMajSep
import PNP.BGKW20WAPPOrGapOrSep
import PNP.GPWRandomizedRectSimulationCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# BGKW '20 Noisy-Composition, GPW Communication Lifting, & Four-Barrier Atlas

This zero-Mathlib atlas synthesizes our formalization of Ben-David, Göös, Kothari, and Watson
(*"When Is Amplification Necessary for Composition in Randomized Query Complexity?"*,
*APPROX/RANDOM 2020*, LIPIcs Vol. 176, pp. 28:1–28:16,
`https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2020.28`):

1. **GPW Lifting with Explicit Majority Amplification (`[P2-BGKW20-WAPP-BPP-AMP]`):**
   - `gpw_randomized_rel_query_to_comm_lifting` (`D = 12`) yields `HasPromiseRandDTDepth f (5/12) d₀`;
     explicit `81`-fold majority (`k = 40`, `(35/36)^40 ≤ 1/3`) restores `BPP_{1/3}` (`≤ 8748 * c`),
     and `257`-fold majority (`k = 128`, `(35/36)^128 ≤ 1/36`) reaches `BPP_{1/36} ⊆ WAPP_{1/36}`
     (`≤ 27756 * c`), alongside protocol-side rational amplification checks (`3`-fold + `D = 18`
     and `79`-fold + `D = 72`).
2. **Lifted `Ind_{M^5}` Communication Separations (`Theorem 2`, `Theorem 3`, `Theorem 4`):**
   - `bgkw20_lifted_xor_gapMaj_bpp_cc_lb`: `R_{1/3}^{cc}((Xor_n ◦ GapMaj_m^n) ∘ Ind_{M^5}) = Ω(n log n log M)`.
   - `bgkw20_lifted_maj_gapOr_bpp_cc_lb`: `R_{1/3}^{cc}((Maj_n ◦ GapOr_m^n) ∘ Ind_{M^5}) = Ω(n log n log M)`.
   - `bgkw20_lifted_or_compose_cc_ub`:
     `R_{1/3}^{cc}((Or_n ◦ g^n) ∘ Ind_{m_ind}) ≤ 30 · n · BPP_{1/3}(g) · (log₂ m_ind + 2)`.
3. **Peano-Free Separation Package & Four-Barrier Compatibility:**
   - `bgkw20_separation_package` and `bgkw20_peano_free_atlas` unify all query, expected-cost,
     noisy-oracle, conical-junta, and lifted communication results with all four Peano-free
     complexity barriers (`AlgebrizationBarrier`, `NaturalProofsBarrier`,
     `PichVTC0AndVNC1Unprovability`, and `GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence`).
4. **Strictly Isolated Peano Capstone:**
   - `bgkw20_noisy_composition_and_barrier_atlas` is the sole declaration carrying
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing `bgkw20_peano_free_atlas`
     with `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.
-/

set_option autoImplicit false

namespace PNP.BGKW20NoisyCompositionAtlas

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

open PNP.FiniteSearch (Assignment)
open PNP.DeterministicQueryLiftingCore (liftedFn liftedRel)
open PNP.RandomizedQueryAndCommCore (HasRandRelCCCost randRelCC_lifting_upper_bound)
open PNP.GPWRandomizedRectSimulationCore (gpw_randomized_rel_query_to_comm_lifting
  gpw_randomized_query_to_comm_lifting gpw_bpp_lifting_third)
open PNP.BGKW20NoisyQueryCore

/-! ## Section 1: `[P2-BGKW20-WAPP-BPP-AMP]` GPW Lifting & Explicit Majority Amplification -/

private theorem log2_pow5_le_six_log2 {M : Nat} (hM : 256 ≤ M) :
    Nat.log 2 (M ^ 5) ≤ 6 * Nat.log 2 M := by
  have hlog8 : 8 ≤ Nat.log 2 M := by
    by_contra hlt
    have hle : Nat.log 2 M + 1 ≤ 8 := by omega
    have hpow := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) M).trans_le
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle)
    have h256 : 2 ^ 8 = 256 := by decide
    omega
  have hlt : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by decide) M
  have hlt5 : M ^ 5 < (2 ^ (Nat.log 2 M + 1)) ^ 5 := Nat.pow_lt_pow_left hlt (by decide)
  rw [← Nat.pow_mul] at hlt5
  have hlog5 : Nat.log 2 (M ^ 5) < (Nat.log 2 M + 1) * 5 := by
    by_contra hge
    have hle : (Nat.log 2 M + 1) * 5 ≤ Nat.log 2 (M ^ 5) := by omega
    have hm5pos : 0 < M ^ 5 := Nat.pow_pos (by omega)
    have hpow := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle).trans
      (Nat.pow_log_le_self 2 (by omega))
    omega
  omega

/-- Exact amplification error witnesses for `[P2-BGKW20-WAPP-BPP-AMP]`:
1. Protocol-side `3`-fold majority on `BPP_{1/3}` plus `D = 18` GPW slack (`7/27 + 1/18 < 1/3`);
2. Protocol-side `79`-fold majority on `BPP_{1/3}` plus `D = 72` GPW slack (`(8/9)^39 + 1/72 ≤ 1/36`);
3. Query-side `D = 12` GPW slack (`5/12`) + `81`-fold majority (`(35/36)^40 ≤ 1/3`);
4. Query-side `D = 12` GPW slack (`5/12`) + `257`-fold majority (`(35/36)^128 ≤ 1/36`). -/
theorem p2_bgkw20_amp_witnesses :
    ((7 / 27 : ℚ) + 1 / 18 < 1 / 3) ∧
    ((8 / 9 : ℚ) ^ 39 + 1 / 72 ≤ 1 / 36) ∧
    ((4 * (5 / 12 : ℝ) * (1 - 5 / 12)) ^ 40 ≤ 1 / 3) ∧
    ((4 * (5 / 12 : ℝ) * (1 - 5 / 12)) ^ 128 ≤ 1 / 36) := by
  have hbase_eq : (4 * (5 / 12 : ℝ) * (1 - 5 / 12)) = 35 / 36 := by norm_num
  have h40_nat : 35 ^ 40 * 3 ≤ 36 ^ 40 := by decide
  have h40 : (35 / 36 : ℝ) ^ 40 ≤ 1 / 3 := by
    have hr : ((35 ^ 40 * 3 : Nat) : ℝ) ≤ ((36 ^ 40 : Nat) : ℝ) := by exact_mod_cast h40_nat
    rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3), one_mul]
    push_cast at hr ⊢
    linarith
  have h16_nat : 35 ^ 16 * 1000 ≤ 638 * 36 ^ 16 := by decide
  have h8_nat : 638 ^ 8 * 36 ≤ 1000 ^ 8 := by decide
  have h16 : (35 / 36 : ℝ) ^ 16 ≤ 638 / 1000 := by
    have hr : ((35 ^ 16 * 1000 : Nat) : ℝ) ≤ ((638 * 36 ^ 16 : Nat) : ℝ) := by
      exact_mod_cast h16_nat
    rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 1000)]
    push_cast at hr ⊢
    linarith
  have h8 : (638 / 1000 : ℝ) ^ 8 ≤ 1 / 36 := by
    have hr : ((638 ^ 8 * 36 : Nat) : ℝ) ≤ ((1000 ^ 8 : Nat) : ℝ) := by exact_mod_cast h8_nat
    rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 36), one_mul]
    push_cast at hr ⊢
    linarith
  have h128 : (35 / 36 : ℝ) ^ 128 ≤ 1 / 36 := by
    have hpow8 : ((35 / 36 : ℝ) ^ 16) ^ 8 ≤ (638 / 1000 : ℝ) ^ 8 :=
      pow_le_pow_left₀ (by positivity) h16 8
    have hid : ((35 / 36 : ℝ) ^ 16) ^ 8 = (35 / 36 : ℝ) ^ 128 := by
      rw [← pow_mul]
    rw [hid] at hpow8
    exact le_trans hpow8 h8
  have h3_18 : (7 / 27 : ℚ) + 1 / 18 < 1 / 3 := by norm_num
  have h39_nat : 8 ^ 39 * 72 ≤ 9 ^ 39 := by decide
  have h79_72 : (8 / 9 : ℚ) ^ 39 + 1 / 72 ≤ 1 / 36 := by
    have hq : ((8 ^ 39 * 72 : Nat) : ℚ) ≤ ((9 ^ 39 : Nat) : ℚ) := by exact_mod_cast h39_nat
    have hdiv : (8 / 9 : ℚ) ^ 39 ≤ 1 / 72 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℚ) < 72), one_mul]
      push_cast at hq ⊢
      linarith
    linarith
  refine ⟨h3_18, h79_72, ?_, ?_⟩ <;> rwa [hbase_eq]

/-- **Promise-Relation Error-Preserving GPW Lifting (`gpw_promise_bpp_lifting_third`):**
Compiles any `c`-bit communication protocol for `f.promiseRel ∘ Ind_{M^5}^N` at error `≤ 1/3`
(with `1 ≤ N`, `2^24 * 144 * N^2 ≤ M`) via `D = 12` GPW lifting plus `81`-fold majority
amplification (`randDT_promise_majority_amplify`) to a `BPP_{1/3}` decision tree for `f` of depth
`d` satisfying `d * Nat.log 2 M ≤ 1458 * c` and `d * Nat.log 2 (M^5) ≤ 8748 * c`. -/
theorem gpw_promise_bpp_lifting_third {N M c : Nat} (hN : 1 ≤ N)
    (hM : 2 ^ 24 * 144 * N ^ 2 ≤ M) (f : PromiseBool N)
    (hcc : HasRandRelCCCost (liftedRel f.promiseRel (M ^ 5)) (1 / 3) c) :
    ∃ d : Nat, HasPromiseRandDTDepth f (1 / 3) d ∧
      d * Nat.log 2 M ≤ 1458 * c ∧
      d * Nat.log 2 (M ^ 5) ≤ 8748 * c := by
  have hM12 : 2 ^ 24 * N ^ 2 * 12 ^ 2 ≤ M := by
    have : 2 ^ 24 * N ^ 2 * 12 ^ 2 = 2 ^ 24 * 144 * N ^ 2 := by ring
    omega
  obtain ⟨d0, hdt0, h0, hdep0⟩ :=
    gpw_randomized_rel_query_to_comm_lifting (D := 12) hN (by decide) hM12 hcc
  have hdt512 : HasPromiseRandDTDepth f (5 / 12) d0 := by
    have heq : (1 / 3 : ℝ) + 1 / (12 : Nat) = 5 / 12 := by norm_num
    rwa [heq] at hdt0
  have hamp_raw := randDT_promise_majority_amplify f (by norm_num) (by norm_num) hdt512 40
  have hamp_bound := p2_bgkw20_amp_witnesses.2.2.1
  have hamp : HasPromiseRandDTDepth f (1 / 3) (81 * d0) := by
    obtain ⟨T, hTd, hTe⟩ := hamp_raw
    exact ⟨T, by simpa using hTd, fun z => le_trans (hTe z) hamp_bound⟩
  have hclog72 : Nat.clog 2 (6 * 12) = 7 := by decide
  rw [hclog72] at hdep0
  have hM256 : 256 ≤ M := by
    have : 1 ≤ N ^ 2 := Nat.pow_pos hN
    nlinarith
  have hlog5 := log2_pow5_le_six_log2 hM256
  by_cases hc0 : c = 0
  · have hd0 : d0 = 0 := h0 hc0
    refine ⟨0, by simpa [hd0] using hamp, by simp, by simp⟩
  · have hmulM : (81 * d0) * Nat.log 2 M ≤ 1458 * c := by
      have h1 : 4 * c + 2 * 7 ≤ 18 * c := by omega
      calc (81 * d0) * Nat.log 2 M = 81 * (d0 * Nat.log 2 M) := by ring
        _ ≤ 81 * (4 * c + 2 * 7) := Nat.mul_le_mul_left 81 hdep0
        _ ≤ 81 * (18 * c) := Nat.mul_le_mul_left 81 h1
        _ = 1458 * c := by ring
    have hmul5 : (81 * d0) * Nat.log 2 (M ^ 5) ≤ 8748 * c := by
      calc (81 * d0) * Nat.log 2 (M ^ 5)
          ≤ (81 * d0) * (6 * Nat.log 2 M) := Nat.mul_le_mul_left _ hlog5
        _ = 6 * ((81 * d0) * Nat.log 2 M) := by ring
        _ ≤ 6 * (1458 * c) := Nat.mul_le_mul_left 6 hmulM
        _ = 8748 * c := by ring
    exact ⟨81 * d0, hamp, hmulM, hmul5⟩

/-- **GPW Lifting to `WAPP_{1/36}` (`[P2-BGKW20-WAPP-BPP-AMP]`):**
Compiles any `c`-bit communication protocol for `f.promiseRel ∘ Ind_{M^5}^N` at error `≤ 1/3`
via `D = 12` GPW lifting plus `257`-fold majority amplification (`k = 128`,
`(35/36)^128 ≤ 1/36`) and `BPP_{1/36} ⊆ WAPP_{1/36}` (`hasPromiseRandDTDepth_implies_hasWAPPDepth`)
to a `WAPP_{1/36}` decision tree for `f` of depth `d` satisfying `d * Nat.log 2 M ≤ 4626 * c` and
`d * Nat.log 2 (M^5) ≤ 27756 * c`. -/
theorem gpw_promise_bpp_lifting_to_wapp_inv36 {N M c : Nat} (hN : 1 ≤ N)
    (hM : 2 ^ 24 * 144 * N ^ 2 ≤ M) (f : PromiseBool N)
    (hcc : HasRandRelCCCost (liftedRel f.promiseRel (M ^ 5)) (1 / 3) c) :
    ∃ d : Nat, HasWAPPDepth f (1 / 36) d ∧
      d * Nat.log 2 M ≤ 4626 * c ∧
      d * Nat.log 2 (M ^ 5) ≤ 27756 * c := by
  have hM12 : 2 ^ 24 * N ^ 2 * 12 ^ 2 ≤ M := by
    have : 2 ^ 24 * N ^ 2 * 12 ^ 2 = 2 ^ 24 * 144 * N ^ 2 := by ring
    omega
  obtain ⟨d0, hdt0, h0, hdep0⟩ :=
    gpw_randomized_rel_query_to_comm_lifting (D := 12) hN (by decide) hM12 hcc
  have hdt512 : HasPromiseRandDTDepth f (5 / 12) d0 := by
    have heq : (1 / 3 : ℝ) + 1 / (12 : Nat) = 5 / 12 := by norm_num
    rwa [heq] at hdt0
  have hamp_raw := randDT_promise_majority_amplify f (by norm_num) (by norm_num) hdt512 128
  have hamp_bound := p2_bgkw20_amp_witnesses.2.2.2
  have hamp_bpp : HasPromiseRandDTDepth f (1 / 36) (257 * d0) := by
    obtain ⟨T, hTd, hTe⟩ := hamp_raw
    exact ⟨T, by simpa using hTd, fun z => le_trans (hTe z) hamp_bound⟩
  have hwapp : HasWAPPDepth f (1 / 36) (257 * d0) :=
    hasPromiseRandDTDepth_implies_hasWAPPDepth (by norm_num) hamp_bpp
  have hclog72 : Nat.clog 2 (6 * 12) = 7 := by decide
  rw [hclog72] at hdep0
  have hM256 : 256 ≤ M := by
    have : 1 ≤ N ^ 2 := Nat.pow_pos hN
    nlinarith
  have hlog5 := log2_pow5_le_six_log2 hM256
  by_cases hc0 : c = 0
  · have hd0 : d0 = 0 := h0 hc0
    refine ⟨0, by simpa [hd0] using hwapp, by simp, by simp⟩
  · have hmulM : (257 * d0) * Nat.log 2 M ≤ 4626 * c := by
      have h1 : 4 * c + 2 * 7 ≤ 18 * c := by omega
      calc (257 * d0) * Nat.log 2 M = 257 * (d0 * Nat.log 2 M) := by ring
        _ ≤ 257 * (4 * c + 2 * 7) := Nat.mul_le_mul_left 257 hdep0
        _ ≤ 257 * (18 * c) := Nat.mul_le_mul_left 257 h1
        _ = 4626 * c := by ring
    have hmul5 : (257 * d0) * Nat.log 2 (M ^ 5) ≤ 27756 * c := by
      calc (257 * d0) * Nat.log 2 (M ^ 5)
          ≤ (257 * d0) * (6 * Nat.log 2 M) := Nat.mul_le_mul_left _ hlog5
        _ = 6 * ((257 * d0) * Nat.log 2 M) := by ring
        _ ≤ 6 * (4626 * c) := Nat.mul_le_mul_left 6 hmulM
        _ = 27756 * c := by ring
    exact ⟨257 * d0, hwapp, hmulM, hmul5⟩

/-! ## Section 2: Lifted `Ind_{M^5}` Communication Separations & Upper Bounds -/

/-- **Lifted `Theorem 3` (`R_{1/3}^{cc}((Xor_n ◦ GapMaj_m^n) ∘ Ind_{M^5}) = Ω(n log n log M)`):**
Combines `gpw_promise_bpp_lifting_third` (`D = 12`, `81`-fold majority), `BPP_{1/3} ⊆ PostBPP_{1/3}`
(`hasPromiseRandDTDepth_implies_hasPostBPPDepth`), and `theorem3_postBPP_xor_gapMaj_gt_natLog` /
`theorem3_postBPP_xor_gapMaj_gt_logb`. -/
theorem bgkw20_lifted_xor_gapMaj_bpp_cc_lb {n m M c : Nat} (hn : 2 ≤ n) (hm : 0 < m)
    (hdiv : 3 ∣ m) (hlogm : Nat.clog 2 n ≤ m) (hM : 2 ^ 24 * 144 * (n * m) ^ 2 ≤ M)
    (hcc : HasRandRelCCCost
      (liftedRel ((PromiseBool.ofTotal (xorFn n)).compose (gapMaj m)).promiseRel (M ^ 5))
      (1 / 3) c) :
    n * Nat.log 2 n * Nat.log 2 (M ^ 5) < 122472 * c ∧
    (n : ℝ) * Real.logb 2 (n : ℝ) * (Nat.log 2 (M ^ 5) : ℝ) < 122472 * (c : ℝ) := by
  have hN : 1 ≤ n * m := Nat.mul_pos (by omega) hm
  obtain ⟨d, hbpp, _, hmul5⟩ := gpw_promise_bpp_lifting_third hN hM
    ((PromiseBool.ofTotal (xorFn n)).compose (gapMaj m)) hcc
  have hpost : HasPostBPPDepth ((PromiseBool.ofTotal (xorFn n)).compose (gapMaj m)) (1 / 3) d :=
    hasPromiseRandDTDepth_implies_hasPostBPPDepth (by norm_num) hbpp
  have hlog_pos : 0 < Nat.log 2 (M ^ 5) := by
    have hM2 : 2 ≤ M := by
      have : 1 ≤ (n * m) ^ 2 := Nat.pow_pos hN
      nlinarith
    have hpow : 2 ≤ M ^ 5 := le_trans hM2 (Nat.le_self_pow (by decide) M)
    exact Nat.log_pos (by decide : 1 < 2) (by omega)
  have hnat := PNP.BGKW20PostBPPXorGapMajSep.theorem3_postBPP_xor_gapMaj_gt_natLog
    hn hm hdiv hlogm hpost
  have hreal := PNP.BGKW20PostBPPXorGapMajSep.theorem3_postBPP_xor_gapMaj_gt_logb
    hn hm hdiv hlogm hpost
  constructor
  · calc n * Nat.log 2 n * Nat.log 2 (M ^ 5)
        < (14 * d) * Nat.log 2 (M ^ 5) := Nat.mul_lt_mul_of_pos_right hnat hlog_pos
      _ = 14 * (d * Nat.log 2 (M ^ 5)) := by ring
      _ ≤ 14 * (8748 * c) := Nat.mul_le_mul_left 14 hmul5
      _ = 122472 * c := by ring
  · have hlog_pos_r : (0 : ℝ) < (Nat.log 2 (M ^ 5) : ℝ) := Nat.cast_pos.mpr hlog_pos
    have hmul5_r : (d : ℝ) * (Nat.log 2 (M ^ 5) : ℝ) ≤ 8748 * (c : ℝ) := by exact_mod_cast hmul5
    have hreal_mul : (n : ℝ) * Real.logb 2 (n : ℝ) < 14 * (d : ℝ) := by linarith
    calc (n : ℝ) * Real.logb 2 (n : ℝ) * (Nat.log 2 (M ^ 5) : ℝ)
        < (14 * (d : ℝ)) * (Nat.log 2 (M ^ 5) : ℝ) :=
          mul_lt_mul_of_pos_right hreal_mul hlog_pos_r
      _ = 14 * ((d : ℝ) * (Nat.log 2 (M ^ 5) : ℝ)) := by ring
      _ ≤ 14 * (8748 * (c : ℝ)) := mul_le_mul_of_nonneg_left hmul5_r (by norm_num)
      _ = 122472 * (c : ℝ) := by ring

/-- **Lifted `Theorem 4` (`R_{1/3}^{cc}((Maj_n ◦ GapOr_m^n) ∘ Ind_{M^5}) = Ω(n log n log M)`):**
Combines `gpw_promise_bpp_lifting_to_wapp_inv36` (`D = 12`, `257`-fold majority into `WAPP_{1/36}`)
with `theorem4_wapp_maj_gapOr_gt_natLog` / `theorem4_wapp_maj_gapOr_gt_logb`. -/
theorem bgkw20_lifted_maj_gapOr_bpp_cc_lb {n m M c : Nat} (hn_even : Even n) (hm_even : Even m)
    (hn1024 : 1024 ≤ n) (hlogm : Nat.clog 2 n ≤ m) (hM : 2 ^ 24 * 144 * (n * m) ^ 2 ≤ M)
    (hcc : HasRandRelCCCost
      (liftedRel ((PromiseBool.ofTotal (majFn n)).compose (gapOr m)).promiseRel (M ^ 5))
      (1 / 3) c) :
    n * Nat.log 2 n * Nat.log 2 (M ^ 5) < 444096 * c ∧
    (n : ℝ) * Real.logb 2 (n : ℝ) * (Nat.log 2 (M ^ 5) : ℝ) < 444096 * (c : ℝ) := by
  have hm_pos : 0 < m := by
    have := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < n); omega
  have hN : 1 ≤ n * m := Nat.mul_pos (by omega) hm_pos
  obtain ⟨d, hwapp, _, hmul5⟩ := gpw_promise_bpp_lifting_to_wapp_inv36 hN hM
    ((PromiseBool.ofTotal (majFn n)).compose (gapOr m)) hcc
  have hlog_pos : 0 < Nat.log 2 (M ^ 5) := by
    have hM2 : 2 ≤ M := by
      have : 1 ≤ (n * m) ^ 2 := Nat.pow_pos hN
      nlinarith
    have hpow : 2 ≤ M ^ 5 := le_trans hM2 (Nat.le_self_pow (by decide) M)
    exact Nat.log_pos (by decide : 1 < 2) (by omega)
  have hnat := PNP.BGKW20WAPPOrGapOrSep.theorem4_wapp_maj_gapOr_gt_natLog
    hn_even hm_even hn1024 hlogm hwapp
  have hreal := PNP.BGKW20WAPPOrGapOrSep.theorem4_wapp_maj_gapOr_gt_logb
    hn_even hm_even hn1024 hlogm hwapp
  constructor
  · calc n * Nat.log 2 n * Nat.log 2 (M ^ 5)
        < (16 * d) * Nat.log 2 (M ^ 5) := Nat.mul_lt_mul_of_pos_right hnat hlog_pos
      _ = 16 * (d * Nat.log 2 (M ^ 5)) := by ring
      _ ≤ 16 * (27756 * c) := Nat.mul_le_mul_left 16 hmul5
      _ = 444096 * c := by ring
  · have hlog_pos_r : (0 : ℝ) < (Nat.log 2 (M ^ 5) : ℝ) := Nat.cast_pos.mpr hlog_pos
    have hmul5_r : (d : ℝ) * (Nat.log 2 (M ^ 5) : ℝ) ≤ 27756 * (c : ℝ) := by exact_mod_cast hmul5
    calc (n : ℝ) * Real.logb 2 (n : ℝ) * (Nat.log 2 (M ^ 5) : ℝ)
        < (16 * (d : ℝ)) * (Nat.log 2 (M ^ 5) : ℝ) :=
          mul_lt_mul_of_pos_right hreal hlog_pos_r
      _ = 16 * ((d : ℝ) * (Nat.log 2 (M ^ 5) : ℝ)) := by ring
      _ ≤ 16 * (27756 * (c : ℝ)) := mul_le_mul_of_nonneg_left hmul5_r (by norm_num)
      _ = 444096 * (c : ℝ) := by ring

/-- **Lifted `Theorem 2` Upper Bound (`R_{1/3}^{cc}((Or_n ◦ g^n) ∘ Ind_{m_ind}) = O(n · BPP_{1/3}(g) · log m_ind)`):**
By `theorem2_or_compose_bpp_le` (`BPP*(Or_n) ≤ 30n`) and `randRelCC_lifting_upper_bound`,
`Or_n ◦ g^n` lifted by ANY `m_ind > 0` admits a `1/3`-error protocol of cost
`≤ 30 * n * d_g * (Nat.clog 2 m_ind + 1) ≤ 30 * n * d_g * (Nat.log 2 m_ind + 2)`. -/
theorem bgkw20_lifted_or_compose_cc_ub {n m d_g m_ind : Nat} (hm_ind : 0 < m_ind)
    (g : PromiseBool m) (hg : HasPromiseRandDTDepth g (1 / 3) d_g) :
    HasRandRelCCCost (liftedRel ((PromiseBool.ofTotal (orFn n)).compose g).promiseRel m_ind)
      (1 / 3) (30 * n * d_g * (Nat.clog 2 m_ind + 1)) ∧
    HasRandRelCCCost (liftedRel ((PromiseBool.ofTotal (orFn n)).compose g).promiseRel m_ind)
      (1 / 3) (30 * n * d_g * (Nat.log 2 m_ind + 2)) :=
  randRelCC_lifting_upper_bound hm_ind (theorem2_or_compose_bpp_le g hg)

/-! ## Section 3: BGKW '20 Separation Package & Peano-Free Four-Barrier Anchors -/

/-- Unified BGKW '20 noisy-composition separation package collecting all query, expected-cost,
noisy-oracle, conical-junta, and GPW lifted communication theorems across Modules 1–4. -/
def BGKW20SeparationPackage : Prop :=
  -- Module 1: Observation 1, Lemma 14, Theorem 2 (`[BGKW20-E5]`), & majority amplification
  (type_of% @obs1_bpp_compose_le_bppStar_mul_bpp) ∧
  (type_of% @obs1_bpp_compose_le_bppDagger_mul_rp) ∧
  (type_of% @obs1_postBPP_compose_le_postBPPStar_mul_bpp) ∧
  (type_of% @obs1_postBPP_compose_le_postBPPDagger_mul_rp) ∧
  (type_of% @obs1_wapp_compose_le_wappStar_mul_bpp) ∧
  (type_of% @obs1_wapp_compose_le_wappDagger_mul_rp) ∧
  (type_of% @randDT_rel_promise_majority_amplify) ∧
  (type_of% @maj3_fails_quarter_and_maj5_eq) ∧
  (type_of% @lemma14_part1_finite_horizon) ∧
  (type_of% @lemma14_part2_finite_horizon) ∧
  (type_of% @theorem2_bppStar_or_le_30n) ∧
  (type_of% @theorem2_or_compose_bpp_le) ∧
  -- Module 2: Which ◦ GapOr^2 contrast, Fact 5 (`[BGKW20-E1]`), Fact 6, `[BGKW20-E2]`, Theorem 3
  (type_of% @PNP.BGKW20PostBPPXorGapMajSep.bpp_whichGapOr_le_two) ∧
  (type_of% @PNP.BGKW20PostBPPXorGapMajSep.expRandDT_whichGapOr_zero_error_le_five) ∧
  (type_of% @PNP.BGKW20PostBPPXorGapMajSep.whichGapOr_compose_bpp_le) ∧
  (type_of% @PNP.BGKW20PostBPPXorGapMajSep.bpp_whichGapOr_inv_n_omega_log) ∧
  (type_of% @PNP.BGKW20PostBPPXorGapMajSep.fact5_e1_exact_minus_identity) ∧
  (type_of% @PNP.BGKW20PostBPPXorGapMajSep.fact5_e1_plus_typo_refuted) ∧
  (type_of% @PNP.BGKW20PostBPPXorGapMajSep.fact5_conjunction_extraction) ∧
  (type_of% @PNP.BGKW20PostBPPXorGapMajSep.fact6_gapMaj_conjunction_ratio) ∧
  (type_of% @PNP.BGKW20PostBPPXorGapMajSep.postBPP_gapMaj_omega_log) ∧
  (type_of% @PNP.BGKW20PostBPPXorGapMajSep.bgkw20_e2_piecewise_rat_decay) ∧
  (type_of% @PNP.BGKW20PostBPPXorGapMajSep.bgkw20_e2_inv_upper_fails_small_n) ∧
  (type_of% @PNP.BGKW20PostBPPXorGapMajSep.theorem3_postBPP_xor_gapMaj_gt_logb) ∧
  (type_of% @PNP.BGKW20PostBPPXorGapMajSep.theorem3_postBPPStar_xor_gt_logb) ∧
  -- Module 3: Fact 8 (`[BGKW20-E3]`), Fact 7, ConicalJunta, Fact 9, Claim 10/11, `[BGKW20-E4]`, Theorem 4
  (type_of% @PNP.BGKW20WAPPOrGapOrSep.fact8_e3_two_sqrt_ineq) ∧
  (type_of% @PNP.BGKW20WAPPOrGapOrSep.fact8_e3_eps_three_tenths_refuted) ∧
  (type_of% @PNP.BGKW20WAPPOrGapOrSep.fact8_e3_concrete_witness) ∧
  (type_of% @PNP.BGKW20WAPPOrGapOrSep.fact7_wapp_conjunction_extraction) ∧
  (type_of% @PNP.BGKW20WAPPOrGapOrSep.hasWAPPDepth_implies_hasApproxConicalDeg) ∧
  (type_of% @PNP.BGKW20WAPPOrGapOrSep.hasZeroOnZerosApproxConicalDeg_implies_approx) ∧
  (type_of% @PNP.BGKW20WAPPOrGapOrSep.fact9_gapOr_conjunction) ∧
  (type_of% @PNP.BGKW20WAPPOrGapOrSep.wapp_gapOr_zero_error_le_one) ∧
  (type_of% @PNP.BGKW20WAPPOrGapOrSep.rp_gapOr_third_le_two) ∧
  (type_of% @PNP.BGKW20WAPPOrGapOrSep.wapp_neg_gapOr_inv_n_omega_log) ∧
  (type_of% @PNP.BGKW20WAPPOrGapOrSep.bpp_gapOr_inv_n_omega_log) ∧
  (type_of% @PNP.BGKW20WAPPOrGapOrSep.claim11_cauchy_schwarz) ∧
  (type_of% @PNP.BGKW20WAPPOrGapOrSep.claim10_p_ratios) ∧
  (type_of% @PNP.BGKW20WAPPOrGapOrSep.claim10_q1_sq_le_n_q2_sq) ∧
  (type_of% @PNP.BGKW20WAPPOrGapOrSep.theorem4_wapp_maj_gapOr_gt_logb) ∧
  (type_of% @PNP.BGKW20WAPPOrGapOrSep.theorem4_wappDagger_half_maj_gt_logb) ∧
  (type_of% @PNP.BGKW20WAPPOrGapOrSep.theorem4_wappDagger_third_maj_gt_logb) ∧
  (type_of% @PNP.BGKW20WAPPOrGapOrSep.postBPP_maj_gapMaj_le_n) ∧
  -- Module 4: `[P2-BGKW20-WAPP-BPP-AMP]` & GPW Lifted Communication Separations
  (type_of% @p2_bgkw20_amp_witnesses) ∧
  (type_of% @gpw_promise_bpp_lifting_third) ∧
  (type_of% @gpw_promise_bpp_lifting_to_wapp_inv36) ∧
  (type_of% @bgkw20_lifted_xor_gapMaj_bpp_cc_lb) ∧
  (type_of% @bgkw20_lifted_maj_gapOr_bpp_cc_lb) ∧
  (type_of% @bgkw20_lifted_or_compose_cc_ub)

/-- Verified inhabitant of `BGKW20SeparationPackage` (Peano-free). -/
theorem bgkw20_separation_package : BGKW20SeparationPackage :=
  ⟨@obs1_bpp_compose_le_bppStar_mul_bpp,
   @obs1_bpp_compose_le_bppDagger_mul_rp,
   @obs1_postBPP_compose_le_postBPPStar_mul_bpp,
   @obs1_postBPP_compose_le_postBPPDagger_mul_rp,
   @obs1_wapp_compose_le_wappStar_mul_bpp,
   @obs1_wapp_compose_le_wappDagger_mul_rp,
   @randDT_rel_promise_majority_amplify,
   maj3_fails_quarter_and_maj5_eq,
   @lemma14_part1_finite_horizon,
   @lemma14_part2_finite_horizon,
   theorem2_bppStar_or_le_30n,
   @theorem2_or_compose_bpp_le,
   @PNP.BGKW20PostBPPXorGapMajSep.bpp_whichGapOr_le_two,
   @PNP.BGKW20PostBPPXorGapMajSep.expRandDT_whichGapOr_zero_error_le_five,
   @PNP.BGKW20PostBPPXorGapMajSep.whichGapOr_compose_bpp_le,
   @PNP.BGKW20PostBPPXorGapMajSep.bpp_whichGapOr_inv_n_omega_log,
   PNP.BGKW20PostBPPXorGapMajSep.fact5_e1_exact_minus_identity,
   PNP.BGKW20PostBPPXorGapMajSep.fact5_e1_plus_typo_refuted,
   @PNP.BGKW20PostBPPXorGapMajSep.fact5_conjunction_extraction,
   @PNP.BGKW20PostBPPXorGapMajSep.fact6_gapMaj_conjunction_ratio,
   @PNP.BGKW20PostBPPXorGapMajSep.postBPP_gapMaj_omega_log,
   @PNP.BGKW20PostBPPXorGapMajSep.bgkw20_e2_piecewise_rat_decay,
   PNP.BGKW20PostBPPXorGapMajSep.bgkw20_e2_inv_upper_fails_small_n,
   @PNP.BGKW20PostBPPXorGapMajSep.theorem3_postBPP_xor_gapMaj_gt_logb,
   @PNP.BGKW20PostBPPXorGapMajSep.theorem3_postBPPStar_xor_gt_logb,
   @PNP.BGKW20WAPPOrGapOrSep.fact8_e3_two_sqrt_ineq,
   PNP.BGKW20WAPPOrGapOrSep.fact8_e3_eps_three_tenths_refuted,
   PNP.BGKW20WAPPOrGapOrSep.fact8_e3_concrete_witness,
   @PNP.BGKW20WAPPOrGapOrSep.fact7_wapp_conjunction_extraction,
   @PNP.BGKW20WAPPOrGapOrSep.hasWAPPDepth_implies_hasApproxConicalDeg,
   @PNP.BGKW20WAPPOrGapOrSep.hasZeroOnZerosApproxConicalDeg_implies_approx,
   @PNP.BGKW20WAPPOrGapOrSep.fact9_gapOr_conjunction,
   @PNP.BGKW20WAPPOrGapOrSep.wapp_gapOr_zero_error_le_one,
   @PNP.BGKW20WAPPOrGapOrSep.rp_gapOr_third_le_two,
   @PNP.BGKW20WAPPOrGapOrSep.wapp_neg_gapOr_inv_n_omega_log,
   @PNP.BGKW20WAPPOrGapOrSep.bpp_gapOr_inv_n_omega_log,
   @PNP.BGKW20WAPPOrGapOrSep.claim11_cauchy_schwarz,
   @PNP.BGKW20WAPPOrGapOrSep.claim10_p_ratios,
   @PNP.BGKW20WAPPOrGapOrSep.claim10_q1_sq_le_n_q2_sq,
   @PNP.BGKW20WAPPOrGapOrSep.theorem4_wapp_maj_gapOr_gt_logb,
   @PNP.BGKW20WAPPOrGapOrSep.theorem4_wappDagger_half_maj_gt_logb,
   @PNP.BGKW20WAPPOrGapOrSep.theorem4_wappDagger_third_maj_gt_logb,
   @PNP.BGKW20WAPPOrGapOrSep.postBPP_maj_gapMaj_le_n,
   p2_bgkw20_amp_witnesses,
   @gpw_promise_bpp_lifting_third,
   @gpw_promise_bpp_lifting_to_wapp_inv36,
   @bgkw20_lifted_xor_gapMaj_bpp_cc_lb,
   @bgkw20_lifted_maj_gapOr_bpp_cc_lb,
   @bgkw20_lifted_or_compose_cc_ub⟩

/-- **Four Peano-Free Complexity Barrier Anchors (`bgkw20_four_peano_free_barriers`):**
Fences BGKW '20 against all four live complexity-theoretic barrier modules without assuming Peano
consistency (`AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`, and
`GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence`). -/
theorem bgkw20_four_peano_free_barriers :
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf) ∧
    (type_of%
      @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf) ∧
    (type_of%
      @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of%
      @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% @PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence) :=
  ⟨PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence⟩

/-- **Peano-Free BGKW '20 Noisy-Composition & Four-Barrier Atlas (`bgkw20_peano_free_atlas`):**
Bundles `bgkw20_separation_package` and `bgkw20_four_peano_free_barriers` strictly without any
Peano consistency hypothesis. -/
theorem bgkw20_peano_free_atlas :
    BGKW20SeparationPackage ∧ (type_of% @bgkw20_four_peano_free_barriers) :=
  ⟨bgkw20_separation_package, bgkw20_four_peano_free_barriers⟩

/-! ## Section 4: Strictly Isolated Peano Capstone -/

/-- **Strictly Isolated Peano Capstone (`bgkw20_noisy_composition_and_barrier_atlas`):**
The **sole** declaration across all four BGKW '20 modules carrying
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`: pairs `bgkw20_peano_free_atlas` with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` (relativization oracle wordwise
unprovability, Razborov–Rudich anti-largeness, indirect-diagonalization quartic tableau ceiling,
Williams `n + G` Tseitin frontier, and `NP`/`coNP` `Kt` polarity). -/
theorem bgkw20_noisy_composition_and_barrier_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    BGKW20SeparationPackage ∧
    (type_of% @bgkw20_four_peano_free_barriers) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨bgkw20_separation_package,
   bgkw20_four_peano_free_barriers,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.BGKW20NoisyCompositionAtlas
