/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.AR05FourierLatticeSmoothingCore
import PNP.GapSVPGapCVPInNPInterCoNPTheorem
import PNP.PolarizingRandomWalkCore
import PNP.SecondFourierLevelPRGTheorem
import PNP.AtseriasPolynomialRefutationThreshold
import PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore
import PNP.KRRNoSignalingPolytopeDelegationCore
import PNP.AvgNPToTFNPWitnessingCore
import PNP.PittValiantAndRandomKCNFDNFHardness
import PNP.XORProtocolsHHLAtlas
import PNP.IPZSERFReductionsAndETHSETH
import PNP.BHKK07CDLMNOPSW16SubsetSETHCore
import PNP.PaleyWeilThresholdAndKBicliqueCore
import PNP.Williams16MASETHBatchEvalAndUPITCore
import PNP.UnorderedROBPFourierGrowthCore
import PNP.OracleCircuitVerifier
import PNP.OracleCounterexample
import PNP.AlgebraicF2PolyWordCore

/-!
# Clean-Room Non-Streaming Hypothesis Refutations and Vacuity Witnesses

This module proves clean-room, constructive refutations and vacuity collapses on untouched
hypotheses and ungrounded model definitions across the non-streaming modules of the library:

1. **Sub-Dual Lattice Counterexamples & Unclocked Promise Classes (`Section 1`):**
   - Exhibits `subdualLatticePair n` (`primal z = z`, `dual m = (10 * n) • m`), refuting
     `AR05DualSamplingHypothesis`, `AR05DualWitnessBounded`, `PeikertLpWitnessBounded` (`2 < p`),
     and `PeikertLinfWitnessBounded` for every `n ≥ 1`, while proving vacuity at `n = 0`.
   - Proves `PromiseInNP Pr` and `PromiseInAM Pr` hold for every `PromiseProblem` because their
     verifiers are unclocked Lean functions.
2. **Fourier Growth & Fractional PRG (`Section 2`):**
   - Proves `AC0ParitySecondFourierConjecture d (fun m _ => max m 1)` unconditionally via
     Parseval's identity.
   - Proves `CHLTFractionalPRGSpec n bNat invEps` holds trivially via bit-sign projection whenever
     `n ≤ chltBlockSeedLen n bNat invEps` (covering all `n ≤ 80`, or arbitrary `n` at
     `bNat = max n 1`).
3. **Random `3`-SAT Threshold, `PGC`, `PIR`, `DistNP`, Learning, & Log-Rank (`Section 3`):**
   - Proves `Feige3SATHypothesis` is vacuous for `m ≤ 1` and refuted above the supercritical
     threshold `32 * n ^ 2 * (Nat.log2 n + 1) ≤ m n` via an explicit `SATCertificate.InP`
     `2`-SAT projection refuter.
   - Proves `ProjectionGamesConjecture`, `SubexpPIRHypothesis`, `KRR1RoundPIRProtocol`,
     `HNYDistNPHypothesis`, and degenerate `AlekhnovichNoisy3XORHypothesis` / `FeigeDSS` cases
     are vacuously or classically inhabited (and refutes empty-pool `Alekhnovich`, `K ≤ 2`
     `FeigeDSS`, and `C = 0` / `p = 0` `XORLogRank` / `XORLogRankPDT`).
4. **Ungrounded Time Models, Damped `ROBP` PRGs, & Oracle `𝚫ᴬ₁` Scope (`Section 4`):**
   - Constructs `empty*` and `oracleAll*` inhabitants for `TimeModel`, `CountTimeModel`,
     `RandomizedTimeModel`, and `NTimeModel`.
   - Refutes `FK18DampedPRGSpec W 0` (`W ≥ 2`) at `n = 6000 > 4913` via width-`2` parity ROBPs
     and Fourier inversion, while proving trivial projection at `n ≤ 125`.
   - Certifies that `OracleCircuitVerifier.OracleDelta1Hypothesis` is non-vacuous and refuted
     on inconsistent `(⊤, ⊤)` bounds.
-/

set_option autoImplicit false

namespace PNP.NonStreamingHypothesisRefutationsCore

open scoped BigOperators Classical
open PNP.AR05FourierLatticeSmoothingCore
open PNP.GapSVPGapCVPInNPInterCoNPTheorem
open PNP.PolarizingRandomWalkCore
open PNP.SecondFourierLevelPRGTheorem
open PNP.RazTalAC0FourierTailCore
open PNP.ForrelationQuantumQueryCore
open PNP.NisanZuckermanExtractorCore (unifDist)
open PNP.AtseriasPolynomialRefutationThreshold
open PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore
open PNP.KRRNoSignalingPolytopeDelegationCore
open PNP.AvgNPToTFNPWitnessingCore
open PNP.PittValiantAndRandomKCNFDNFHardness
open PNP.XORProtocolsHHLAtlas
open PNP.IPZSERFReductionsAndETHSETH
open PNP.BHKK07CDLMNOPSW16SubsetSETHCore
open PNP.PaleyWeilThresholdAndKBicliqueCore
open PNP.Williams16MASETHBatchEvalAndUPITCore
open PNP.UnorderedROBPFourierGrowthCore
open PNP.NisanZuckermanBlockSourcePRG (ROBP robpRunFrom robpEval)
open PNP.GMRTV12PseudorandomRestrictCore (PermROBP)
open PNP.OracleCircuitVerifier
open PNP.OracleCounterexample

/-! ## Section 1: Sub-Dual Lattice Counterexamples & Unclocked Promise Classes -/

section LatticeRefutations

/-- Sub-dual lattice pair on `ℤⁿ`: primal lattice `ℤⁿ` paired with an even multiple
`((10 * n : ℝ) • m)` of the standard dual lattice `ℤⁿ`. Every pairing product is an integer,
yet `dual` omits odd and non-multiple-of-`(10 * n)` dual vectors. -/
noncomputable def subdualLatticePair (n : Nat) : LatticePair n where
  primal z j := (z j : ℝ)
  dual m j := (10 * (n : ℝ)) * (m j : ℝ)
  primal_zero := by funext j; simp
  primal_neg z := by funext j; simp
  primal_add z₁ z₂ := by funext j; simp
  dual_zero := by funext j; simp
  dual_neg m := by funext j; simp [mul_neg]
  dual_add m₁ m₂ := by funext j; simp [mul_add]
  primal_injective := by
    intro z₁ z₂ h
    funext j
    exact Int.cast_injective (congrFun h j)
  dual_injective := by
    intro m₁ m₂ h
    funext j
    cases n with
    | zero => exact Fin.elim0 j
    | succ k =>
        have hpos : (10 * ((k + 1 : Nat) : ℝ)) ≠ 0 := by positivity
        exact Int.cast_injective (mul_left_cancel₀ hpos (congrFun h j))
  pairing_int z m := by
    refine ⟨∑ j : Fin n, 10 * (n : ℤ) * (z j * m j), ?_⟩
    simp only [dot, Int.cast_sum, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    refine Finset.sum_congr rfl fun j _ => by ring
  summable_primal x := by
    have h1 : ∀ _i : Fin n, 0 < (1 : ℝ) := fun _ => zero_lt_one
    simpa [scaledIntLattice] using (scaledIntLattice n (fun _ => (1 : ℝ)) h1).summable_primal x
  summable_dual := by
    cases n with
    | zero =>
        have h1 : ∀ _i : Fin 0, 0 < (1 : ℝ) := fun _ => zero_lt_one
        simpa [rho1, normSq, dot] using (scaledIntLattice 0 (fun _ => (1 : ℝ)) h1).summable_dual
    | succ k =>
        have hd : 0 < 10 * ((k + 1 : Nat) : ℝ) := by positivity
        have hprod := summable_and_tsum_pi_fin_int_real (n := k + 1)
          (fun _ m => Real.exp (-Real.pi * ((10 * ((k + 1 : Nat) : ℝ)) * (m : ℝ) - 0) ^ 2))
          (fun _ _ => le_of_lt (Real.exp_pos _))
          (fun _ => summable_exp_neg_pi_scaled_sq (10 * ((k + 1 : Nat) : ℝ)) 0 hd)
        have heq : (fun m : Fin (k + 1) → ℤ => rho1 (fun j => (10 * ((k + 1 : Nat) : ℝ)) * (m j : ℝ))) =
            fun m => ∏ i : Fin (k + 1),
              Real.exp (-Real.pi * ((10 * ((k + 1 : Nat) : ℝ)) * (m i : ℝ) - 0) ^ 2) := by
          funext m
          simp only [rho1, normSq, dot, Real.exp_sum, Finset.mul_sum, neg_mul]
          refine Finset.prod_congr rfl fun i _ => congrArg Real.exp ?_
          ring
        rw [heq]
        exact hprod.1

private theorem int_sub_half_abs_ge_half (z : ℤ) : (1 / 2 : ℝ) ≤ |(z : ℝ) - (1 / 2 : ℝ)| := by
  by_cases hz : z ≤ 0
  · have hle : (z : ℝ) ≤ 0 := by exact_mod_cast hz
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hge : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
    rw [abs_of_nonneg (by linarith)]
    linarith

private theorem subdual_target_dist_lower {n : Nat} (z : Fin n → ℤ) :
    (1 / 4 : ℝ) * (n : ℝ) ≤ normSq ((subdualLatticePair n).primal z - fun _ => (1 / 2 : ℝ)) := by
  unfold normSq dot subdualLatticePair
  have hterm : ∀ j : Fin n, (1 / 4 : ℝ) ≤ ((z j : ℝ) - (1 / 2 : ℝ)) * ((z j : ℝ) - (1 / 2 : ℝ)) := by
    intro j
    have ha := int_sub_half_abs_ge_half (z j)
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ ((z j : ℝ) - (1 / 2 : ℝ)) ^ 2 := by
      rw [← sq_abs ((z j : ℝ) - (1 / 2 : ℝ))]
      exact pow_le_pow_left₀ (by norm_num) ha 2
    linarith [show ((z j : ℝ) - (1 / 2 : ℝ)) * ((z j : ℝ) - (1 / 2 : ℝ)) =
      ((z j : ℝ) - (1 / 2 : ℝ)) ^ 2 by ring]
  calc (1 / 4 : ℝ) * (n : ℝ)
      = ∑ _j : Fin n, (1 / 4 : ℝ) := by simp [mul_comm]
    _ ≤ ∑ j : Fin n, ((z j : ℝ) - (1 / 2 : ℝ)) * ((z j : ℝ) - (1 / 2 : ℝ)) :=
        Finset.sum_le_sum fun j _ => hterm j

private theorem subdual_smoothing_eq_one {n N : Nat} (hN : 0 < N) (d : ℝ) (hd : d ≠ 0)
    (m : Fin N → Fin n → ℤ) :
    empiricalSmoothing (fun i => (6 * d) • (subdualLatticePair n).dual (m i))
      ((1 / (6 * d)) • fun _ : Fin n => (1 / 2 : ℝ)) = 1 := by
  unfold empiricalSmoothing
  have hcos : ∀ i : Fin N,
      Real.cos (2 * Real.pi * dot ((6 * d) • (subdualLatticePair n).dual (m i))
        ((1 / (6 * d)) • fun _ : Fin n => (1 / 2 : ℝ))) = 1 := by
    intro i
    let k : ℤ := ∑ j : Fin n, 5 * (n : ℤ) * m i j
    have hdot : dot ((6 * d) • (subdualLatticePair n).dual (m i))
        ((1 / (6 * d)) • fun _ : Fin n => (1 / 2 : ℝ)) = (k : ℝ) := by
      simp only [dot, Pi.smul_apply, smul_eq_mul, subdualLatticePair, k, Int.cast_sum,
        Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp [hd]
      ring
    rw [hdot, show 2 * Real.pi * (k : ℝ) = (k : ℤ) * (2 * Real.pi) by ring,
      Real.cos_int_mul_two_pi]
  simp_rw [hcos]
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  simp [div_self hNr]

private theorem subdual_ar05_no_instance (n : Nat) (hn : 1 ≤ n) :
    let inst : CVPInst n :=
      { lattice := subdualLatticePair n
        target := fun _ => (1 / 2 : ℝ)
        dist := 1 / (20 * ar05GapFactor n)
        dist_pos := by
          have hg := ar05GapFactor_ge_one n
          positivity }
    (GapCVP2 n ar05GapFactor (ar05GapFactor_ge_one n)).no inst := by
  intro inst z
  have hg : (1 : ℝ) ≤ ar05GapFactor n := ar05GapFactor_ge_one n
  have hg_ne : ar05GapFactor n ≠ 0 := by linarith
  have hgap : (ar05GapFactor n * inst.dist) ^ 2 = (1 / 400 : ℝ) := by
    dsimp only [inst]
    field_simp [hg_ne]
    norm_num
  have hsub := subdual_target_dist_lower z
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  change (ar05GapFactor n * inst.dist) ^ 2 <
    normSq ((subdualLatticePair n).primal z - fun _ => (1 / 2 : ℝ))
  linarith

/-- **Refutation of `AR05DualSamplingHypothesis` (`n ≥ 1`):**
Constructively refutes `AR05DualSamplingHypothesis n N B` for every `n ≥ 1` and arbitrary `N, B`
using `subdualLatticePair n`, whose `dual` is `(10 * n) • ℤⁿ`, forcing `empiricalSmoothing = 1`
on the half-integer `NO`-instance. -/
theorem not_ar05DualSamplingHypothesis (n : Nat) (hn : 1 ≤ n) (N B : CVPInst n → Nat) :
    ¬ AR05DualSamplingHypothesis n N B := by
  intro hHyp
  let inst : CVPInst n :=
    { lattice := subdualLatticePair n
      target := fun _ => (1 / 2 : ℝ)
      dist := 1 / (20 * ar05GapFactor n)
      dist_pos := by have := ar05GapFactor_ge_one n; positivity }
  obtain ⟨m, _, hN, _, hSmooth⟩ := hHyp inst (subdual_ar05_no_instance n hn)
  have h1 := subdual_smoothing_eq_one hN inst.dist (ne_of_gt inst.dist_pos) m
  change empiricalSmoothing (fun i => (6 * inst.dist) • (subdualLatticePair n).dual (m i))
    ((1 / (6 * inst.dist)) • fun _ : Fin n => (1 / 2 : ℝ)) ≤ 1 / 2 at hSmooth
  linarith

/-- **Refutation of `AR05DualWitnessBounded` (`n ≥ 1`):**
Refutes `AR05DualWitnessBounded n N B` for all `n ≥ 1` and arbitrary `N, B`. -/
theorem not_ar05DualWitnessBounded (n : Nat) (hn : 1 ≤ n) (N B : CVPInst n → Nat) :
    ¬ AR05DualWitnessBounded n N B := by
  intro hHyp
  let inst : CVPInst n :=
    { lattice := subdualLatticePair n
      target := fun _ => (1 / 2 : ℝ)
      dist := 1 / (20 * ar05GapFactor n)
      dist_pos := by have := ar05GapFactor_ge_one n; positivity }
  obtain ⟨m, _, hN, _, hSmooth⟩ := hHyp inst (subdual_ar05_no_instance n hn)
  have h1 := subdual_smoothing_eq_one hN inst.dist (ne_of_gt inst.dist_pos) m
  change empiricalSmoothing (fun i => (6 * inst.dist) • (subdualLatticePair n).dual (m i))
    ((1 / (6 * inst.dist)) • fun _ : Fin n => (1 / 2 : ℝ)) ≤ 1 / 2 at hSmooth
  linarith

/-- **Refutation of `PeikertLpWitnessBounded` (`n ≥ 1`, `2 < p`):**
Refutes `PeikertLpWitnessBounded n p γ hγ N B` for every `n ≥ 1`, `p > 2`, and `γ n ≥ 1`. -/
theorem not_peikertLpWitnessBounded (n : Nat) (hn : 1 ≤ n) {p : ℝ} (hp : 2 < p)
    (γ : Nat → ℝ) (hγ : 1 ≤ γ n) (N B : CVPInst n → Nat) :
    ¬ PeikertLpWitnessBounded n p γ hγ N B := by
  intro hHyp
  let inst : CVPInst n :=
    { lattice := subdualLatticePair n
      target := fun _ => (1 / 2 : ℝ)
      dist := 1 / (3 * γ n)
      dist_pos := by positivity }
  have hno : (GapCVPp n p γ hγ).no inst := by
    intro z
    have hγne : γ n ≠ 0 := by linarith
    have hgd : γ n * inst.dist = 1 / 3 := by dsimp only [inst]; field_simp [hγne]
    have hp_pos : 0 < p := by linarith
    have hj0 : (1 / 2 : ℝ) ^ p ≤ |(z ⟨0, hn⟩ : ℝ) - (1 / 2 : ℝ)| ^ p :=
      Real.rpow_le_rpow (by norm_num) (int_sub_half_abs_ge_half (z ⟨0, hn⟩)) hp_pos.le
    have hsum : (1 / 2 : ℝ) ^ p ≤ lpPowSum p (inst.lattice.primal z - inst.target) := by
      unfold lpPowSum
      calc (1 / 2 : ℝ) ^ p ≤ |(inst.lattice.primal z - inst.target) ⟨0, hn⟩| ^ p := hj0
        _ ≤ ∑ j : Fin n, |(inst.lattice.primal z - inst.target) j| ^ p :=
            Finset.single_le_sum (f := fun j => |(inst.lattice.primal z - inst.target) j| ^ p)
              (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ _)
    have hnorm : (1 / 2 : ℝ) ≤ lpNorm p (inst.lattice.primal z - inst.target) := by
      unfold lpNorm
      have hlhs : (1 / 2 : ℝ) = ((1 / 2 : ℝ) ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel (ne_of_gt hp_pos), Real.rpow_one]
      rw [hlhs]
      exact Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hsum (by positivity)
    change γ n * inst.dist < lpNorm p (inst.lattice.primal z - inst.target)
    linarith
  obtain ⟨m, _, hN, _, hSmooth⟩ := hHyp inst hno
  have h1 := subdual_smoothing_eq_one hN inst.dist (ne_of_gt inst.dist_pos) m
  change empiricalSmoothing (fun i => (6 * inst.dist) • (subdualLatticePair n).dual (m i))
    ((1 / (6 * inst.dist)) • fun _ : Fin n => (1 / 2 : ℝ)) ≤ 1 / 2 at hSmooth
  linarith

/-- **Refutation of `PeikertLinfWitnessBounded` (`n ≥ 1`):**
Refutes `PeikertLinfWitnessBounded n γ hγ N B` for every `n ≥ 1` and `γ n ≥ 1`. -/
theorem not_peikertLinfWitnessBounded (n : Nat) (hn : 1 ≤ n)
    (γ : Nat → ℝ) (hγ : 1 ≤ γ n) (N B : CVPInst n → Nat) :
    ¬ PeikertLinfWitnessBounded n γ hγ N B := by
  intro hHyp
  let inst : CVPInst n :=
    { lattice := subdualLatticePair n
      target := fun _ => (1 / 2 : ℝ)
      dist := 1 / (3 * γ n)
      dist_pos := by positivity }
  have hno : (GapCVPinf n γ hγ).no inst := by
    intro z
    have hγne : γ n ≠ 0 := by linarith
    have hgd : γ n * inst.dist = 1 / 3 := by dsimp only [inst]; field_simp [hγne]
    have ha := int_sub_half_abs_ge_half (z ⟨0, hn⟩)
    have hlinf : (1 / 2 : ℝ) ≤ linfNorm (inst.lattice.primal z - inst.target) :=
      le_trans ha (abs_le_linfNorm (inst.lattice.primal z - inst.target) ⟨0, hn⟩)
    change γ n * inst.dist < linfNorm (inst.lattice.primal z - inst.target)
    linarith
  obtain ⟨m, _, hN, _, hSmooth⟩ := hHyp inst hno
  have h1 := subdual_smoothing_eq_one hN inst.dist (ne_of_gt inst.dist_pos) m
  change empiricalSmoothing (fun i => (6 * inst.dist) • (subdualLatticePair n).dual (m i))
    ((1 / (6 * inst.dist)) • fun _ : Fin n => (1 / 2 : ℝ)) ≤ 1 / 2 at hSmooth
  linarith

/-- At dimension `n = 0`, `AR05DualSamplingHypothesis 0 N B` holds vacuously because no
`GapCVP2 0` `NO`-instance exists. -/
theorem ar05DualSamplingHypothesis_zero_vacuous (N B : CVPInst 0 → Nat) :
    AR05DualSamplingHypothesis 0 N B := by
  intro inst hno
  have h0 := hno 0
  have hnorm0 : normSq (inst.lattice.primal 0 - inst.target) = 0 := by
    simp [normSq, dot]
  rw [hnorm0] at h0
  have hpos : 0 < (ar05GapFactor 0 * inst.dist) ^ 2 := by
    have := ar05GapFactor_ge_one 0
    have := inst.dist_pos
    positivity
  linarith

/-- At dimension `n = 0`, `AR05DualWitnessBounded 0 N B` holds vacuously. -/
theorem ar05DualWitnessBounded_zero_vacuous (N B : CVPInst 0 → Nat) :
    AR05DualWitnessBounded 0 N B := by
  intro inst hno
  have h0 := hno 0
  have hnorm0 : normSq (inst.lattice.primal 0 - inst.target) = 0 := by
    simp [normSq, dot]
  rw [hnorm0] at h0
  have hpos : 0 < (ar05GapFactor 0 * inst.dist) ^ 2 := by
    have := ar05GapFactor_ge_one 0
    have := inst.dist_pos
    positivity
  linarith

/-- At dimension `n = 0`, `PeikertLpWitnessBounded 0 p γ hγ N B` holds vacuously. -/
theorem peikertLpWitnessBounded_zero_vacuous (p : ℝ) (hp : 0 < p) (γ : Nat → ℝ)
    (hγ : 1 ≤ γ 0) (N B : CVPInst 0 → Nat) :
    PeikertLpWitnessBounded 0 p γ hγ N B := by
  intro inst hno
  have h0 := hno 0
  have hzero : lpNorm p (inst.lattice.primal 0 - inst.target) = 0 := by
    unfold lpNorm lpPowSum
    simp only [Finset.univ_eq_empty, Finset.sum_empty, one_div]
    exact Real.zero_rpow (inv_ne_zero (ne_of_gt hp))
  rw [hzero] at h0
  have hpos : 0 < γ 0 * inst.dist := mul_pos (by linarith) inst.dist_pos
  linarith

/-- At dimension `n = 0`, `PeikertLinfWitnessBounded 0 γ hγ N B` holds vacuously. -/
theorem peikertLinfWitnessBounded_zero_vacuous (γ : Nat → ℝ) (hγ : 1 ≤ γ 0)
    (N B : CVPInst 0 → Nat) :
    PeikertLinfWitnessBounded 0 γ hγ N B := by
  intro inst hno
  have h0 := hno 0
  have hzero : linfNorm (inst.lattice.primal 0 - inst.target) = 0 := by
    simp [linfNorm]
  rw [hzero] at h0
  have hpos : 0 < γ 0 * inst.dist := mul_pos (by linarith) inst.dist_pos
  linarith

/-- **Unclocked `PromiseInNP` Trivialization:** Every `PromiseProblem α` (even undecidable) lies
in `PromiseInNP` because the verifier is an unclocked mathematical function `α → BWord 0 → Bool`. -/
theorem promiseInNP_universal_unclocked {α : Type} (Pr : PromiseProblem α) : PromiseInNP Pr := by
  refine ⟨fun _ => 0, fun x _ => decide (Pr.yes x), ?_, ?_⟩
  · intro x hx
    exact ⟨fun i => Fin.elim0 i, decide_eq_true hx⟩
  · intro x hno _
    exact decide_eq_false (fun hy => Pr.disjoint x ⟨hy, hno⟩)

/-- **Unclocked `PromiseInAM` Trivialization:** Every `PromiseProblem α` lies in `PromiseInAM`. -/
theorem promiseInAM_universal_unclocked {α : Type} (Pr : PromiseProblem α) : PromiseInAM Pr :=
  promiseInNP_subset_promiseInAM (promiseInNP_universal_unclocked Pr)

/-- **Unclocked `PromiseInNPInterCoNP` Trivialization:** Every `PromiseProblem α` lies in
`PromiseInNPInterCoNP`. -/
theorem promiseInNPInterCoNP_universal_unclocked {α : Type} (Pr : PromiseProblem α) :
    PromiseInNPInterCoNP Pr :=
  ⟨promiseInNP_universal_unclocked Pr, promiseInNP_universal_unclocked Pr.dual⟩

end LatticeRefutations

/-! ## Section 2: Unconditional `AC⁰[⊕]` Parseval Bound & Trivial `CHLT` Fractional PRG -/

section CHLTRebuttal

/-- **Unconditional Linear Second-Level Bound (`ac0ParitySecondFourierConjecture_uncond`):**
For EVERY depth `d`, Parseval's identity proves `AC0ParitySecondFourierConjecture d (fun m _ => max m 1)`. -/
theorem ac0ParitySecondFourierConjecture_uncond (d : Nat) :
    AC0ParitySecondFourierConjecture d (fun m _ => max m 1) := by
  intro m S F _ _
  refine ⟨le_max_right m 1, ?_⟩
  let g : (Fin m → Bool) → ℝ := fun x => boolToReal (F.eval x)
  have hg : ∀ x, |g x| ≤ 1 := fun x => abs_boolToReal_le_one (F.eval x)
  have hsq : fourierL1Level g 2 ≤ (Real.sqrt (Fintype.card (Fin m) : ℝ)) ^ 2 :=
    fourierL1Level_le_sqrt_pow hg 2
  rw [Fintype.card_fin, Real.sq_sqrt (Nat.cast_nonneg m)] at hsq
  exact le_trans hsq (by exact_mod_cast le_max_left m 1)

private theorem roundPMF_boolSign_self {n : Nat} (x z : Fin n → Bool) :
    roundPMF (fun i => boolSign (x i)) z = if z = x then 1 else 0 := by
  unfold roundPMF
  by_cases hzx : z = x
  · subst hzx
    simp only [↓reduceIte]
    exact Finset.prod_eq_one fun i _ => by cases z i <;> simp [boolSign]
  · simp only [hzx, ↓reduceIte]
    have hex : ∃ i : Fin n, z i ≠ x i := by
      by_contra hall
      push Not at hall
      exact hzx (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    cases hzi : z i₀ <;> cases hxi : x i₀ <;> simp [hzi, hxi, boolSign] at hi₀ ⊢

private theorem multilinearExt_boolSign {n : Nat} (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    multilinearExt g (fun i => boolSign (x i)) = g x := by
  unfold multilinearExt
  simp only [roundPMF_boolSign_self x, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

private theorem distExpectR_unif_proj {s n : Nat} (hn : n ≤ s) (h : (Fin n → Bool) → ℝ) :
    distExpectR (unifDist (Fin s → Bool)) (fun sd => h (fun i => sd ⟨i.1, lt_of_lt_of_le i.isLt hn⟩)) =
      uniformExpect h := by
  let splitEquiv : (Fin s → Bool) ≃ (Fin n → Bool) × (Fin (s - n) → Bool) :=
    { toFun := fun sd =>
        (fun i => sd ⟨i.1, lt_of_lt_of_le i.isLt hn⟩,
         fun j => sd ⟨n + j.1, by omega⟩)
      invFun := fun p k =>
        if hk : k.1 < n then p.1 ⟨k.1, hk⟩ else p.2 ⟨k.1 - n, by omega⟩
      left_inv := fun sd => by
        funext k
        by_cases hk : k.1 < n
        · simp [hk]
        · simp only [hk, ↓reduceDIte]
          congr 1; ext; dsimp; omega
      right_inv := fun p => by
        apply Prod.ext
        · funext i
          simp [i.isLt]
        · funext j
          have hnot : ¬ (n + j.1 < n) := by omega
          simp only [hnot, ↓reduceDIte]
          exact congrArg p.2 (Fin.ext (by dsimp; omega)) }
  unfold distExpectR uniformExpect unifDist
  simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  have hsum : (∑ sd : Fin s → Bool, ((2 : ℝ) ^ s)⁻¹ *
      h (fun i => sd ⟨i.1, lt_of_lt_of_le i.isLt hn⟩)) =
      ((2 : ℝ) ^ s)⁻¹ *
        ∑ p : (Fin n → Bool) × (Fin (s - n) → Bool), h p.1 := by
    rw [← Finset.mul_sum]
    congr 1
    rw [← Equiv.sum_comp splitEquiv.symm]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    funext i
    exact congrFun (congrArg Prod.fst (splitEquiv.apply_symm_apply p)) i
  rw [hsum, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Fintype.card_fin, nsmul_eq_mul]
  have hpow : (2 : ℝ) ^ s = (2 : ℝ) ^ (s - n) * (2 : ℝ) ^ n := by
    rw [← pow_add]
    congr 1; omega
  have hne1 : (2 : ℝ) ^ (s - n) ≠ 0 := by positivity
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  push_cast
  rw [hpow]
  field_simp [hne1]

/-- **Triviality of `CHLTFractionalPRGSpec` whenever `n ≤ chltBlockSeedLen n bNat invEps`:**
Pure bit-sign projection satisfies every requirement of `CHLTFractionalPRGSpec n bNat invEps`
with zero approximation error (`0 ≤ RHS`), even at `invEps = 0`. -/
theorem chltFractionalPRGSpec_trivial_of_le_blockSeed {n bNat invEps : Nat}
    (hle : n ≤ chltBlockSeedLen n bNat invEps) :
    CHLTFractionalPRGSpec n bNat invEps := by
  let s := chltBlockSeedLen n bNat invEps
  let G : (Fin s → Bool) → Fin n → ℝ :=
    fun sd i => boolSign (sd ⟨i.1, lt_of_lt_of_le i.isLt hle⟩)
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · intro sd i; simp [G, abs_boolSign]
  · intro i
    have hcoord : distExpectR (unifDist (Fin s → Bool))
        (fun sd => G sd i) = uniformExpect (fun x : Fin n → Bool => boolSign (x i)) :=
      distExpectR_unif_proj hle (fun x => boolSign (x i))
    rw [hcoord]
    have hi := fourierCoeff_eq_zero_of_indep (g := fun _ : Fin n → Bool => (1 : ℝ))
      (v := i) (fun _ => rfl) (Finset.mem_singleton_self i)
    simpa [RazTalAC0FourierTailCore.fourierCoeff, fourierChar, uniformExpect, one_mul] using hi
  · intro i
    have hsq1 : (fun sd => G sd i ^ 2) = fun _ => (1 : ℝ) := by
      funext sd; exact boolSign_sq _
    rw [hsq1]
    have hconst : distExpectR (unifDist (Fin s → Bool)) (fun _ : Fin s → Bool => (1 : ℝ)) = 1 := by
      unfold distExpectR unifDist
      simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
        Finset.prod_const, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      have hp : (2 : ℝ) ^ s ≠ 0 := by positivity
      exact mul_inv_cancel₀ hp
    rw [hconst]
    have hK4 : 4 ≤ chltLogParam n invEps := by unfold chltLogParam; omega
    have hKpos : (0 : ℝ) < 2 * (chltLogParam n invEps : ℝ) := by
      exact_mod_cast (by omega : 0 < 2 * chltLogParam n invEps)
    rw [div_le_one hKpos]
    exact_mod_cast (by omega : 1 ≤ 2 * chltLogParam n invEps)
  · intro g _ _
    have hproj : (fun sd => multilinearExt g (G sd)) =
        fun sd => g (fun i => sd ⟨i.1, lt_of_lt_of_le i.isLt hle⟩) := by
      funext sd
      exact multilinearExt_boolSign g _
    rw [hproj, distExpectR_unif_proj hle g, sub_self, abs_zero]
    positivity

/-- Lower bound `80 ≤ chltBlockSeedLen n bNat invEps` for all `n, bNat, invEps`. -/
theorem eighty_le_chltBlockSeedLen (n bNat invEps : Nat) :
    80 ≤ chltBlockSeedLen n bNat invEps := by
  have hlog : 1 ≤ Nat.clog 2 (4 * n * invEps + 2) :=
    Nat.clog_pos (by omega) (by omega)
  have hK : 5 ≤ chltLogParam n invEps := by unfold chltLogParam; omega
  have hb : 1 ≤ (max bNat 1) ^ 2 := Nat.one_le_pow 2 _ (le_max_right bNat 1)
  have he : 1 ≤ (max invEps 1) ^ 2 := Nat.one_le_pow 2 _ (le_max_right invEps 1)
  unfold chltBlockSeedLen
  calc 80 = 16 * 1 * 1 * 5 := by norm_num
    _ ≤ 16 * (max bNat 1) ^ 2 * (max invEps 1) ^ 2 * chltLogParam n invEps := by
        gcongr

/-- **Triviality of `CHLTFractionalPRGSpec` for `n ≤ 80`:** -/
theorem chltFractionalPRGSpec_le_80 {n bNat invEps : Nat} (hn : n ≤ 80) :
    CHLTFractionalPRGSpec n bNat invEps :=
  chltFractionalPRGSpec_trivial_of_le_blockSeed (le_trans hn (eighty_le_chltBlockSeedLen n bNat invEps))

/-- **Triviality of `CHLTFractionalPRGSpec` for arbitrary `n` at `bNat = max n 1`:**
Notice `ac0ParitySecondFourierConjecture_uncond` sets `b m _ = max m 1`, for which
`chltBlockSeedLen m (max m 1) invEps ≥ m` for EVERY `m`, making the conditional `CHLT` PRG
hypothesis trivially satisfied by bit-sign projection. -/
theorem chltFractionalPRGSpec_large_b (n invEps : Nat) :
    CHLTFractionalPRGSpec n (max n 1) invEps := by
  refine chltFractionalPRGSpec_trivial_of_le_blockSeed ?_
  have hlog : 1 ≤ Nat.clog 2 (4 * n * invEps + 2) := Nat.clog_pos (by omega) (by omega)
  have hK : 5 ≤ chltLogParam n invEps := by unfold chltLogParam; omega
  have he : 1 ≤ (max invEps 1) ^ 2 := Nat.one_le_pow 2 _ (le_max_right invEps 1)
  have hn_sq : n ≤ (max n 1) ^ 2 := by
    have h1 : n ≤ max n 1 := le_max_left n 1
    have h2 : max n 1 ≤ (max n 1) ^ 2 := Nat.le_self_pow (by decide) (max n 1)
    exact le_trans h1 h2
  unfold chltBlockSeedLen
  rw [Nat.max_eq_left (le_max_right n 1)]
  calc n ≤ (max n 1) ^ 2 := hn_sq
    _ ≤ 16 * (max n 1) ^ 2 * (max invEps 1) ^ 2 * chltLogParam n invEps := by
        calc (max n 1) ^ 2 = 1 * (max n 1) ^ 2 * 1 * 1 := by ring
          _ ≤ 16 * (max n 1) ^ 2 * (max invEps 1) ^ 2 * chltLogParam n invEps := by
              gcongr; omega; omega

end CHLTRebuttal

/-! ## Section 3: Random `3`-SAT Threshold, `PGC`, `KRR`, `HNY`, `Alekhnovich`, `Feige-DSS`, & `XORLogRank` -/

section Feige3SATAndConjectures

open PNP.BinarySATToCanonicalCNF
  (core_out_len_bound core_headBit_bool_of pairListStateFoldl pairListStateFoldl_encode
    core_pairListStateFoldl pairListReverseW pairListReverseW_encode pairListReverseW_length_le
    core_pairListReverseW_of pairListFlatMapW pairListFlatMapW_encode core_pairListFlatMapW_of
    natRangeW natRangeW_eq core_natRangeW_of)
open PNP.DAGResolutionWordCore (encodePairList encodeLitW encodeClauseW encodeCNFW)
open PNP.AlgebraicF2PolyWordCore (parseCanonCNFW core_parseCanonCNFW parseCanonCNFW_encode)
open PNP.HeytingFPBinaryBridge
  (CorePolyTimeFn core_id core_const core_consBit_of core_tailW_of core_isNil_of
    core_fst core_snd core_fst_of core_snd_of core_comp core_pair core_eq core_ite core_iteBool)
open PNP.HeytingRefutationLattice
  (fstWord sndWord pairWord pairWord_length fstWord_pairWord sndWord_pairWord)
open PNP.ProofAutomatabilityCore (corePolyTimeFn_bool_to_inP)
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.HrubesPudlakRandomCNFCPLB (KClause KCNF KClause.toClause KCNF.toCNF card_lit)
open PNP.BKPSSuperlinearResolutionLB
  (litNeg litNeg_litNeg TwoClause twoClauseToClause twoCNFToCNF TwoEdge TwoReach
    highDensityProj2CNF badHighDensityKCNFs isHighDensityProjectedClause
    twoCNF_unsat_exists_contradiction_var)
open PNP.AtseriasHighDensityRandom3SATCore
open PNP.AtseriasEvenCoverAnd3XORCore

private theorem kclause3_single_clause_sat {n m : Nat} (_hn : 1 ≤ n) (hm : m ≤ 1)
    (F : KCNF n 3 m) : ∃ a : PNP.FiniteSearch.Assignment n, F.toCNF.eval a = true := by
  cases m with
  | zero =>
      refine ⟨fun _ => false, ?_⟩
      simp [KCNF.toCNF, PigeonholeTreeResolution.CNF.eval]
  | succ k =>
      have hk0 : k = 0 := by omega
      subst hk0
      let l₀ := F ⟨0, by decide⟩ ⟨0, by decide⟩
      refine ⟨fun v => if v = l₀.var then l₀.sign else false, ?_⟩
      rw [PigeonholeTreeResolution.CNF.eval_eq_true_iff]
      intro c hc
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
      have hj : j = ⟨0, by decide⟩ := Fin.ext (by omega)
      subst hj
      rw [PigeonholeTreeResolution.Clause.eval_eq_true_iff]
      refine ⟨l₀, List.mem_map.mpr ⟨⟨0, by decide⟩, List.mem_finRange _, rfl⟩, ?_⟩
      simp [PigeonholeTreeResolution.Lit.eval, l₀]

/-- **Vacuity of `Feige3SATHypothesis` for constant-or-unit clause schedules `m n ≤ 1`:**
Whenever `∀ n, m n ≤ 1`, every `F : KCNF n 3 (m n)` (`n ≥ 1`) is satisfiable, so every
`SoundCNFRefuter` rejects `100%` of inputs and `Feige3SATHypothesis m` holds vacuously. -/
theorem feige3SATHypothesis_le_one_vacuous {m : Nat → Nat} (hm : ∀ n : Nat, m n ≤ 1) :
    Feige3SATHypothesis m := by
  intro R N₀
  let n := max N₀ 1
  have hn : 1 ≤ n := le_max_right N₀ 1
  refine ⟨n, le_max_left N₀ 1, ?_⟩
  have hfilt : ((Finset.univ : Finset (KCNF n 3 (m n))).filter fun F => R.refutes F.toCNF).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro F _
    cases hr : R.refutes F.toCNF with
    | false => simp
    | true =>
        exfalso
        obtain ⟨a, ha⟩ := kclause3_single_clause_sat hn (hm n) F
        have hfalse := R.sound F.toCNF hr a
        rw [ha] at hfalse
        cases hfalse
  rw [hfilt, Nat.mul_zero]
  have : Nonempty (KCNF n 3 (m n)) := ⟨fun _ _ => ⟨⟨0, hn⟩, true⟩⟩
  exact Fintype.card_pos

private def TwoPath {n : Nat} (G : List (TwoClause n)) : Lit n → List (Lit n) → Prop
  | _, [] => True
  | a, b :: rest => TwoEdge G a b ∧ TwoPath G b rest

private def pathEnd {n : Nat} : Lit n → List (Lit n) → Lit n
  | a, [] => a
  | _, b :: rest => pathEnd b rest

private theorem twoPath_suffix {n : Nat} {G : List (TwoClause n)} :
    ∀ {c a : Lit n} {pref suff : List (Lit n)},
      TwoPath G c (pref ++ a :: suff) →
      TwoPath G a suff ∧ pathEnd c (pref ++ a :: suff) = pathEnd a suff
  | _, _, [], _, hp => ⟨hp.2, rfl⟩
  | _, _, x :: _pref', _, hp => twoPath_suffix (c := x) hp.2

private theorem twoReach_exists_nodup_path {n : Nat} {G : List (TwoClause n)} {a b : Lit n}
    (h : TwoReach G a b) :
    ∃ rest : List (Lit n), (a :: rest).Nodup ∧ TwoPath G a rest ∧ pathEnd a rest = b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], List.nodup_singleton _, trivial, rfl⟩
  | @head a' c' hedge _ ih =>
      obtain ⟨rest, hnd, hpath, hend⟩ := ih
      by_cases hmem : a' ∈ c' :: rest
      · obtain ⟨pref, suff, hsplit⟩ := List.mem_iff_append.mp hmem
        cases pref with
        | nil =>
            simp only [List.nil_append, List.cons.injEq] at hsplit
            obtain ⟨rfl, rfl⟩ := hsplit
            exact ⟨rest, hnd, hpath, hend⟩
        | cons _ xs =>
            simp only [List.cons_append, List.cons.injEq] at hsplit
            obtain ⟨rfl, rfl⟩ := hsplit
            have ⟨hp_suff, hend_suff⟩ := twoPath_suffix hpath
            have hnd_suff : (a' :: suff).Nodup :=
              hnd.sublist (List.Sublist.cons c' (List.sublist_append_right xs (a' :: suff)))
            exact ⟨suff, hnd_suff, hp_suff, hend_suff.symm.trans hend⟩
      · exact ⟨c' :: rest, List.nodup_cons.mpr ⟨hmem, hnd⟩, ⟨hedge, hpath⟩, hend⟩

private theorem pair_len_le_self {z : List Bool} (hz : z ≠ []) :
    2 * (fstWord z).length + (sndWord z).length + 1 ≤ z.length := by
  rcases hu : PNP.HeytingRefutationLattice.unpairWord z with _ | ⟨a, b⟩
  · simp only [fstWord, sndWord, hu, Option.getD_none, List.length_nil]
    cases z with
    | nil => exact absurd rfl hz
    | cons _ _ => simp
  · have hu' := hu
    simp only [PNP.HeytingRefutationLattice.unpairWord] at hu'
    rcases hp : SATCertificate.parseUnary z with _ | ⟨n, rest⟩
    · rw [hp] at hu'; simp at hu'
    · rw [hp] at hu'; dsimp only at hu'
      split_ifs at hu' with hle
      simp only [Option.some.injEq, Prod.mk.injEq] at hu'
      rcases hu' with ⟨rfl, rfl⟩
      have hz' := SATCertificate.parseUnary_sound hp
      simp only [fstWord, sndWord, hu, Option.getD_some]
      rw [hz', List.length_append, SATCertificate.unary_length, List.length_take,
        List.length_drop, Nat.min_eq_left hle]
      omega

private theorem pairWord_isEmpty_false (x y : List Bool) : (pairWord x y).isEmpty = false := by
  have hpos : 0 < (pairWord x y).length := by rw [pairWord_length]; omega
  cases hp : pairWord x y with
  | nil => rw [hp] at hpos; cases hpos
  | cons _ _ => rfl

/-- **Vacuity of `Feige3SATHypothesis (fun _ => 0)`:** -/
theorem feige3SATHypothesis_zero_vacuous : Feige3SATHypothesis (fun _ => 0) :=
  feige3SATHypothesis_le_one_vacuous (fun _ => Nat.zero_le 1)

private theorem cnfToFormula_eq_toFormula {n : Nat} (F : CNF n) :
    cnfToFormula F = PigeonholeTreeResolution.CNF.toFormula F := by
  have hlit : ∀ l : Lit n, litToFormula l = PigeonholeTreeResolution.Lit.toFormula l := by
    intro l; cases hs : l.sign <;> simp [litToFormula, PigeonholeTreeResolution.Lit.toFormula, hs]
  have hcl : ∀ c : Clause n, clauseToFormula c = PigeonholeTreeResolution.Clause.toFormula c := by
    intro c; induction c with
    | nil => rfl
    | cons l ls ih =>
        simp [clauseToFormula, PigeonholeTreeResolution.Clause.toFormula,
          PigeonholeTreeResolution.orFormula, hlit l, ih]
  induction F with
  | nil => rfl
  | cons c cs ih =>
      simp [cnfToFormula, PigeonholeTreeResolution.CNF.toFormula, hcl c, ih]

private theorem core_notB {p : List Bool → Bool}
    (hp : CorePolyTimeFn fun x => [p x]) : CorePolyTimeFn fun x => [!p x] :=
  (core_iteBool hp (core_const [false]) (core_const [true])).of_eq fun x => by cases p x <;> rfl

private theorem core_andB {p q : List Bool → Bool}
    (hp : CorePolyTimeFn fun x => [p x]) (hq : CorePolyTimeFn fun x => [q x]) :
    CorePolyTimeFn fun x => [p x && q x] :=
  (core_iteBool hp hq (core_const [false])).of_eq fun x => by cases p x <;> rfl

private theorem core_orB {p q : List Bool → Bool}
    (hp : CorePolyTimeFn fun x => [p x]) (hq : CorePolyTimeFn fun x => [q x]) :
    CorePolyTimeFn fun x => [p x || q x] :=
  (core_iteBool hp (core_const [true]) hq).of_eq fun x => by cases p x <;> rfl

private theorem core_headIsTrue {f : List Bool → List Bool} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn fun x => [(f x).head? == some true] :=
  (core_ite hf (core_const [true]) (core_const [false])).of_eq fun x => by
    cases f x with
    | nil => rfl
    | cons b _ => cases b <;> rfl

private theorem head_eq_headD {w : List Bool} :
    ((w.head? == some true) = w.headD false) := by
  cases w with
  | nil => rfl
  | cons b _ => cases b <;> rfl

private theorem core_nonemptyB {f : List Bool → List Bool} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn fun x => [!(f x).isEmpty] :=
  core_notB ((core_isNil_of hf).of_eq fun _ => rfl)

private def pairMemBoolW (tgt xsW : List Bool) : List Bool :=
  pairListStateFoldl (fun item st u => if item == u then [true] else st) xsW [false] tgt

private theorem pairMemBoolW_encode (tgt : List Bool) (xs : List (List Bool)) :
    pairMemBoolW tgt (encodePairList xs) = [decide (tgt ∈ xs)] := by
  dsimp only [pairMemBoolW]
  rw [pairListStateFoldl_encode]
  have hgen : ∀ (ys : List (List Bool)) (b : Bool),
      ys.foldl (fun st item => if item == tgt then [true] else st) [b] =
        [b || decide (tgt ∈ ys)] := by
    intro ys
    induction ys with
    | nil => intro b; simp
    | cons y rest ih =>
        intro b
        simp only [List.foldl_cons, List.mem_cons]
        by_cases h : y = tgt
        · subst h
          simp only [beq_self_eq_true, ↓reduceIte, ih]
          cases b <;> simp
        · have hbeq : (y == tgt) = false := beq_false_of_ne h
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, ih]
          by_cases hc : tgt ∈ rest <;> cases b <;> simp [hc, Ne.symm h]
  simpa using hgen xs false

private theorem core_pairMemBoolW {ft fx : List Bool → List Bool}
    (hft : CorePolyTimeFn ft) (hfx : CorePolyTimeFn fx) :
    CorePolyTimeFn fun u => pairMemBoolW (ft u) (fx u) := by
  let step : List Bool → List Bool → List Bool → List Bool := fun item st u =>
    if item == sndWord u then [true] else st
  have hstep : CorePolyTimeFn
      fun p => step (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p)) :=
    (core_iteBool (core_eq core_fst (core_snd_of (core_snd_of core_snd))) (core_const [true])
      (core_fst_of core_snd)).of_eq fun _ => rfl
  have hbase := core_pairListStateFoldl core_fst (core_const [false]) hstep
    (fun _ st _ => st = [true] ∨ st = [false]) 1 0
    (fun _ => Or.inr rfl)
    (fun _ st _ _ hP => by rcases hP with rfl | rfl <;> simp)
    (fun _ _ _ _ _ _ _ hP => by
      dsimp only [step]; split_ifs; exact Or.inl rfl; exact hP)
  exact (core_comp hbase (core_pair hfx hft)).of_eq fun p => by
    dsimp only [pairMemBoolW]
    rw [fstWord_pairWord]
    exact PNP.BinarySATToCanonicalCNF.pairListStateFoldl_congr fun item st => by
      dsimp only [step]; rw [sndWord_pairWord]

private def flipLitW (lW : List Bool) : List Bool :=
  pairWord (if (fstWord lW).headD false then [false] else [true]) (sndWord lW)

private theorem core_flipLitW {f : List Bool → List Bool} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn fun u => flipLitW (f u) :=
  (core_pair (core_iteBool (core_headIsTrue (core_fst_of hf)) (core_const [false]) (core_const [true]))
    (core_snd_of hf)).of_eq fun u => by
    dsimp only [flipLitW]
    rw [head_eq_headD]

private theorem flipLitW_encode {n : Nat} (l : Lit n) :
    flipLitW (encodeLitW l) = encodeLitW (litNeg l) := by
  cases hs : l.sign <;>
    simp [flipLitW, encodeLitW, litNeg, hs, fstWord_pairWord, sndWord_pairWord]

private def isProjClauseHits (l0W tgtW reachW cW : List Bool) : Bool :=
  let r1 := sndWord cW
  let r2 := sndWord r1
  (fstWord cW == l0W) && !(r1.isEmpty) && !(r2.isEmpty) && (sndWord r2).isEmpty &&
    (((fstWord r2 == tgtW) && (pairMemBoolW (flipLitW (fstWord r1)) reachW == [true])) ||
     ((fstWord r1 == tgtW) && (pairMemBoolW (flipLitW (fstWord r2)) reachW == [true])))

private theorem core_isProjClauseHits {fl0 ftgt freach fc : List Bool → List Bool}
    (hl0 : CorePolyTimeFn fl0) (htgt : CorePolyTimeFn ftgt)
    (hreach : CorePolyTimeFn freach) (hc : CorePolyTimeFn fc) :
    CorePolyTimeFn fun u => [isProjClauseHits (fl0 u) (ftgt u) (freach u) (fc u)] := by
  have fr1 := core_snd_of hc
  have fr2 := core_snd_of fr1
  have hfa := core_eq (core_fst_of hc) hl0
  have hfb := core_nonemptyB fr1
  have hfc := core_nonemptyB fr2
  have hfd := (core_isNil_of (core_snd_of fr2)).of_eq fun _ => rfl
  have hm1 := core_andB (core_eq (core_fst_of fr2) htgt)
    (core_eq (core_pairMemBoolW (core_flipLitW (core_fst_of fr1)) hreach) (core_const [true]))
  have hm2 := core_andB (core_eq (core_fst_of fr1) htgt)
    (core_eq (core_pairMemBoolW (core_flipLitW (core_fst_of fr2)) hreach) (core_const [true]))
  exact (core_andB (core_andB (core_andB (core_andB hfa hfb) hfc) hfd) (core_orB hm1 hm2)).of_eq fun _ => rfl

private def hasProjEdgeStepW (l0W tgtW cnfW reachW : List Bool) : List Bool :=
  pairListStateFoldl
    (fun cW st u =>
      if isProjClauseHits (fstWord u) (fstWord (sndWord u)) (sndWord (sndWord u)) cW
      then [true] else st)
    cnfW [false] (pairWord l0W (pairWord tgtW reachW))

private theorem core_hasProjEdgeStepW {fl0 ftgt fcnf freach : List Bool → List Bool}
    (hl0 : CorePolyTimeFn fl0) (htgt : CorePolyTimeFn ftgt)
    (hcnf : CorePolyTimeFn fcnf) (hreach : CorePolyTimeFn freach) :
    CorePolyTimeFn fun u => hasProjEdgeStepW (fl0 u) (ftgt u) (fcnf u) (freach u) := by
  let step : List Bool → List Bool → List Bool → List Bool := fun cW st p =>
    let q := sndWord p
    if isProjClauseHits (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q)) cW
    then [true] else st
  have hstep : CorePolyTimeFn
      fun x => step (fstWord x) (fstWord (sndWord x)) (sndWord (sndWord x)) := by
    have hq : CorePolyTimeFn fun x => sndWord (sndWord (sndWord x)) := core_snd_of (core_snd_of core_snd)
    have hhits := core_isProjClauseHits (core_fst_of hq) (core_fst_of (core_snd_of hq))
      (core_snd_of (core_snd_of hq)) core_fst
    exact (core_iteBool hhits (core_const [true]) (core_fst_of core_snd)).of_eq fun _ => rfl
  have hbase := core_pairListStateFoldl core_fst (core_const [false]) hstep
    (fun _ st _ => st = [true] ∨ st = [false]) 1 0
    (fun _ => Or.inr rfl)
    (fun _ st _ _ hP => by rcases hP with rfl | rfl <;> simp)
    (fun _ _ _ _ _ _ _ hP => by
      dsimp only [step]; split_ifs; exact Or.inl rfl; exact hP)
  exact (core_comp hbase (core_pair hcnf (core_pair hl0 (core_pair htgt hreach)))).of_eq fun u => by
    dsimp only [hasProjEdgeStepW]
    rw [fstWord_pairWord]
    exact PNP.BinarySATToCanonicalCNF.pairListStateFoldl_congr fun cW st => by
      dsimp only [step]
      rw [sndWord_pairWord]

private def allLitsW (nW : List Bool) : List Bool :=
  pairListFlatMapW (fun vW _ => pairWord (pairWord [true] vW) (pairWord (pairWord [false] vW) []))
    (natRangeW nW) []

private theorem core_allLitsW {fn : List Bool → List Bool} (hn : CorePolyTimeFn fn) :
    CorePolyTimeFn fun u => allLitsW (fn u) := by
  let g : List Bool → List Bool → List Bool := fun vW _ =>
    pairWord (pairWord [true] vW) (pairWord (pairWord [false] vW) [])
  have hg : CorePolyTimeFn fun p => g (fstWord p) (sndWord p) :=
    (core_pair (core_pair (core_const [true]) core_fst)
      (core_pair (core_pair (core_const [false]) core_fst) (core_const []))).of_eq fun _ => rfl
  have hfm := core_pairListFlatMapW_of (core_natRangeW_of hn) hg 8 14 0 (fun u item => by
    dsimp only [g]
    simp only [pairWord_length, List.length_singleton, List.length_nil, Nat.pow_zero, Nat.mul_one]
    omega)
  exact hfm.of_eq fun _ => rfl

private theorem pairFilter_length_le_gen (step : List Bool → List Bool → List Bool → List Bool)
    (hstep : ∀ item st u, (step item st u).length ≤ st.length + 2 * item.length + 1)
    (xsW init u : List Bool) :
    (pairListStateFoldl step xsW init u).length ≤ init.length + xsW.length := by
  dsimp only [pairListStateFoldl]
  have hgen : ∀ (bits rem st : List Bool), st.length + rem.length ≤ init.length + xsW.length →
      (sndWord (bits.foldl (fun acc _ =>
        let r := fstWord acc
        let s := sndWord acc
        if r.isEmpty then acc else pairWord (sndWord r) (step (fstWord r) s u))
        (pairWord rem st))).length ≤ init.length + xsW.length := by
    intro bits
    induction bits with
    | nil => intro rem st hle; rw [List.foldl_nil, sndWord_pairWord]; omega
    | cons _ bs ih =>
        intro rem st hle
        rw [List.foldl_cons, fstWord_pairWord, sndWord_pairWord]
        cases rem with
        | nil =>
            simp only [List.isEmpty_nil, ↓reduceIte]
            exact ih [] st hle
        | cons b br =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            apply ih
            have hlt := pair_len_le_self (List.cons_ne_nil b br)
            have hst := hstep (fstWord (b :: br)) st u
            omega
  exact hgen xsW xsW init (by omega)

private def expandReachW (l0W cnfW nW reachW : List Bool) : List Bool :=
  pairListReverseW (pairListStateFoldl
    (fun litW acc u =>
      let l0 := fstWord u
      let cnf := fstWord (sndWord u)
      let rch := sndWord (sndWord u)
      if (pairMemBoolW litW rch == [true]) || (hasProjEdgeStepW l0 litW cnf rch == [true])
      then pairWord litW acc else acc)
    (allLitsW nW) [] (pairWord l0W (pairWord cnfW reachW)))

private theorem expandReachW_length_le (l0W cnfW nW reachW : List Bool) :
    (expandReachW l0W cnfW nW reachW).length ≤ (allLitsW nW).length := by
  dsimp only [expandReachW]
  refine le_trans (pairListReverseW_length_le _) ?_
  have hle := pairFilter_length_le_gen
    (fun litW acc u =>
      let l0 := fstWord u
      let cnf := fstWord (sndWord u)
      let rch := sndWord (sndWord u)
      if (pairMemBoolW litW rch == [true]) || (hasProjEdgeStepW l0 litW cnf rch == [true])
      then pairWord litW acc else acc)
    (fun item acc u => by
      dsimp only
      split_ifs
      · rw [pairWord_length]; omega
      · omega)
    (allLitsW nW) [] (pairWord l0W (pairWord cnfW reachW))
  simpa using hle

private theorem core_expandReachW {fl0 fcnf fn freach : List Bool → List Bool}
    (hl0 : CorePolyTimeFn fl0) (hcnf : CorePolyTimeFn fcnf)
    (hn : CorePolyTimeFn fn) (hreach : CorePolyTimeFn freach) :
    CorePolyTimeFn fun u => expandReachW (fl0 u) (fcnf u) (fn u) (freach u) := by
  let step : List Bool → List Bool → List Bool → List Bool := fun litW acc p =>
    let l0 := fstWord p
    let cnf := fstWord (sndWord p)
    let rch := sndWord (sndWord (sndWord p))
    if (pairMemBoolW litW rch == [true]) || (hasProjEdgeStepW l0 litW cnf rch == [true])
    then pairWord litW acc else acc
  have hstep : CorePolyTimeFn
      fun q => step (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q)) := by
    have hp : CorePolyTimeFn fun q => sndWord (sndWord q) := core_snd_of core_snd
    have pl0 := core_fst_of hp
    have pcnf := core_fst_of (core_snd_of hp)
    have prch := core_snd_of (core_snd_of (core_snd_of hp))
    have pmem := core_eq (core_pairMemBoolW core_fst prch) (core_const [true])
    have pedg := core_eq (core_hasProjEdgeStepW pl0 core_fst pcnf prch) (core_const [true])
    exact (core_iteBool (core_orB pmem pedg)
      (core_pair core_fst (core_fst_of core_snd)) (core_fst_of core_snd)).of_eq fun _ => rfl
  obtain ⟨Cx, Dx, hCx⟩ := core_out_len_bound (core_allLitsW core_id)
  have hfold := core_pairListStateFoldl (core_allLitsW (core_fst_of (core_snd_of core_snd)))
    (core_const []) hstep
    (fun p st remLen => st.length + remLen ≤
      (allLitsW (fstWord (sndWord (sndWord p)))).length)
    Cx Dx
    (fun _ => by simp)
    (fun p st remLen _ hP => by
      have hlen : st.length ≤ (allLitsW (fstWord (sndWord (sndWord p)))).length := by omega
      have hb := hCx (fstWord (sndWord (sndWord p)))
      have hfst : (fstWord (sndWord (sndWord p))).length + 1 ≤ p.length + 1 := by
        have h1 := PNP.HeytingRefutationLattice.sndWord_length_le p
        have h2 := PNP.HeytingRefutationLattice.sndWord_length_le (sndWord p)
        have h3 := PNP.HeytingRefutationLattice.fstWord_length_le (sndWord (sndWord p))
        omega
      have hp := Nat.pow_le_pow_left hfst Dx
      exact le_trans hlen (le_trans hb (Nat.mul_le_mul_left Cx hp)))
    (fun _ item st _ _ _ _ _ => by
      dsimp only [step]
      split_ifs
      · rw [pairWord_length]; omega
      · omega)
  exact (core_pairListReverseW_of (core_comp hfold
    (core_pair hl0 (core_pair hcnf (core_pair hn hreach))))).of_eq fun u => by
    dsimp only [expandReachW]
    refine congrArg pairListReverseW ?_
    simp only [fstWord_pairWord, sndWord_pairWord]
    exact PNP.BinarySATToCanonicalCNF.pairListStateFoldl_congr fun litW acc => by
      dsimp only [step]
      simp only [fstWord_pairWord, sndWord_pairWord]

private def bfsReachW (srcW l0W cnfW nW : List Bool) : List Bool :=
  pairListStateFoldl
    (fun _ acc u => expandReachW (fstWord u) (fstWord (sndWord u)) (sndWord (sndWord u)) acc)
    (allLitsW nW) (pairWord srcW []) (pairWord l0W (pairWord cnfW nW))

private theorem core_bfsReachW {fsrc fl0 fcnf fn : List Bool → List Bool}
    (hsrc : CorePolyTimeFn fsrc) (hl0 : CorePolyTimeFn fl0)
    (hcnf : CorePolyTimeFn fcnf) (hn : CorePolyTimeFn fn) :
    CorePolyTimeFn fun u => bfsReachW (fsrc u) (fl0 u) (fcnf u) (fn u) := by
  let step : List Bool → List Bool → List Bool → List Bool := fun _ acc p =>
    expandReachW (fstWord (sndWord p)) (fstWord (sndWord (sndWord p)))
      (sndWord (sndWord (sndWord p))) acc
  have hstep : CorePolyTimeFn
      fun q => step (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q)) := by
    have hp : CorePolyTimeFn fun q => sndWord (sndWord q) := core_snd_of core_snd
    exact (core_expandReachW (core_fst_of (core_snd_of hp))
      (core_fst_of (core_snd_of (core_snd_of hp)))
      (core_snd_of (core_snd_of (core_snd_of hp))) (core_fst_of core_snd)).of_eq fun _ => rfl
  obtain ⟨Cl, Dl, hCl⟩ := core_out_len_bound (core_allLitsW core_id)
  let cB := Cl + 2
  let kB := max Dl 1
  have hfold := core_pairListStateFoldl
    (core_allLitsW (core_snd_of (core_snd_of core_snd)))
    (core_pair core_fst (core_const [])) hstep
    (fun p st _ =>
      st.length ≤ (pairWord (fstWord p) []).length ∨
      st.length ≤ (allLitsW (sndWord (sndWord (sndWord p)))).length)
    cB kB
    (fun _ => Or.inl le_rfl)
    (fun p st _ _ hP => by
      have hl1 : (sndWord (sndWord (sndWord p))).length + 1 ≤ p.length + 1 := by
        have h1 := PNP.HeytingRefutationLattice.sndWord_length_le p
        have h2 := PNP.HeytingRefutationLattice.sndWord_length_le (sndWord p)
        have h3 := PNP.HeytingRefutationLattice.sndWord_length_le (sndWord (sndWord p))
        omega
      have hsrcB : (pairWord (fstWord p) []).length ≤ 2 * (p.length + 1) ^ kB := by
        rw [pairWord_length, List.length_nil]
        have h1 := PNP.HeytingRefutationLattice.fstWord_length_le p
        have hpow1 : p.length + 1 ≤ (p.length + 1) ^ kB :=
          le_trans (by simp) (Nat.pow_le_pow_right (by omega : 0 < p.length + 1) (le_max_right Dl 1))
        omega
      have hlitsB : (allLitsW (sndWord (sndWord (sndWord p)))).length ≤
          Cl * (p.length + 1) ^ kB := by
        have h1 := hCl (sndWord (sndWord (sndWord p)))
        have hp := Nat.pow_le_pow_left hl1 Dl
        have hk := Nat.pow_le_pow_right (by omega : 0 < p.length + 1) (le_max_left Dl 1)
        exact le_trans h1 (le_trans (Nat.mul_le_mul_left Cl hp) (Nat.mul_le_mul_left Cl hk))
      have hle_src : 2 * (p.length + 1) ^ kB ≤ cB * (p.length + 1) ^ kB :=
        Nat.mul_le_mul_right _ (by dsimp only [cB]; omega)
      have hle_lit : Cl * (p.length + 1) ^ kB ≤ cB * (p.length + 1) ^ kB :=
        Nat.mul_le_mul_right _ (by dsimp only [cB]; omega)
      rcases hP with h1 | h2
      · exact le_trans h1 (le_trans hsrcB hle_src)
      · exact le_trans h2 (le_trans hlitsB hle_lit))
    (fun _ _ _ _ _ _ _ _ => Or.inr (expandReachW_length_le _ _ _ _))
  exact (core_comp hfold (core_pair hsrc (core_pair hl0 (core_pair hcnf hn)))).of_eq fun u => by
    dsimp only [bfsReachW]
    simp only [fstWord_pairWord, sndWord_pairWord]
    exact PNP.BinarySATToCanonicalCNF.pairListStateFoldl_congr fun _ acc => by
      dsimp only [step]
      simp only [fstWord_pairWord, sndWord_pairWord]

private def checkVarContraW (l0W cnfW nW : List Bool) : List Bool :=
  pairListStateFoldl
    (fun vW st u =>
      let l0 := fstWord u
      let cnf := fstWord (sndWord u)
      let n := sndWord (sndWord u)
      if (pairMemBoolW (pairWord [false] vW) (bfsReachW (pairWord [true] vW) l0 cnf n) == [true]) &&
         (pairMemBoolW (pairWord [true] vW) (bfsReachW (pairWord [false] vW) l0 cnf n) == [true])
      then [true] else st)
    (natRangeW nW) [false] (pairWord l0W (pairWord cnfW nW))

private theorem core_checkVarContraW {fl0 fcnf fn : List Bool → List Bool}
    (hl0 : CorePolyTimeFn fl0) (hcnf : CorePolyTimeFn fcnf) (hn : CorePolyTimeFn fn) :
    CorePolyTimeFn fun u => checkVarContraW (fl0 u) (fcnf u) (fn u) := by
  let step : List Bool → List Bool → List Bool → List Bool := fun vW st u =>
    let l0 := fstWord u
    let cnf := fstWord (sndWord u)
    let n := sndWord (sndWord u)
    if (pairMemBoolW (pairWord [false] vW) (bfsReachW (pairWord [true] vW) l0 cnf n) == [true]) &&
       (pairMemBoolW (pairWord [true] vW) (bfsReachW (pairWord [false] vW) l0 cnf n) == [true])
    then [true] else st
  have hstep : CorePolyTimeFn
      fun q => step (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q)) := by
    have hu : CorePolyTimeFn fun q => sndWord (sndWord q) := core_snd_of core_snd
    have pl0 := core_fst_of hu
    have pcnf := core_fst_of (core_snd_of hu)
    have pn := core_snd_of (core_snd_of hu)
    have rT := core_bfsReachW (core_pair (core_const [true]) core_fst) pl0 pcnf pn
    have rF := core_bfsReachW (core_pair (core_const [false]) core_fst) pl0 pcnf pn
    have hc1 := core_eq (core_pairMemBoolW (core_pair (core_const [false]) core_fst) rT) (core_const [true])
    have hc2 := core_eq (core_pairMemBoolW (core_pair (core_const [true]) core_fst) rF) (core_const [true])
    exact (core_iteBool (core_andB hc1 hc2) (core_const [true]) (core_fst_of core_snd)).of_eq fun _ => rfl
  have hfold := core_pairListStateFoldl
    (core_natRangeW_of (core_snd_of core_snd))
    (core_const [false]) hstep
    (fun _ st _ => st = [true] ∨ st = [false]) 1 0
    (fun _ => Or.inr rfl)
    (fun _ st _ _ hP => by rcases hP with rfl | rfl <;> simp)
    (fun _ _ _ _ _ _ _ hP => by
      dsimp only [step]; split_ifs; exact Or.inl rfl; exact hP)
  exact (core_comp hfold (core_pair hl0 (core_pair hcnf hn))).of_eq fun u => by
    dsimp only [checkVarContraW]
    simp only [sndWord_pairWord]
    exact PNP.BinarySATToCanonicalCNF.pairListStateFoldl_congr fun _ _ => rfl

/-- Polynomial-time (`SATCertificate.InP`) binary decider checking whether a canonically encoded
CNF has `n ≥ 1` and both literal projections (`x₀ = false` and `x₀ = true`) produce an
unsatisfiable `2`-CNF implication graph. -/
def atseriasSuperWordDecider (x : List Bool) : Bool :=
  let nc := parseCanonCNFW x
  let nW := fstWord nc
  let cnfW := sndWord nc
  !(nW.tail.isEmpty) &&
    (checkVarContraW (pairWord [true] [false]) cnfW nW == [true]) &&
    (checkVarContraW (pairWord [false] [false]) cnfW nW == [true])

private theorem atseriasSuperWordDecider_inP : SATCertificate.InP atseriasSuperWordDecider := by
  refine corePolyTimeFn_bool_to_inP ?_
  have p_nc := core_parseCanonCNFW
  have p_nW := core_fst_of p_nc
  have p_cnfW := core_snd_of p_nc
  have p_pos := core_nonemptyB (core_tailW_of p_nW)
  have p_c1 := core_eq (core_checkVarContraW (core_const (pairWord [true] [false])) p_cnfW p_nW)
    (core_const [true])
  have p_c2 := core_eq (core_checkVarContraW (core_const (pairWord [false] [false])) p_cnfW p_nW)
    (core_const [true])
  exact (core_andB (core_andB p_pos p_c1) p_c2).of_eq fun _ => rfl

private theorem encodeLitW_inj {n : Nat} : Function.Injective (@encodeLitW n) := by
  intro l₁ l₂ h
  have hfst := congrArg fstWord h
  have hsnd := congrArg sndWord h
  simp only [encodeLitW, fstWord_pairWord, sndWord_pairWord] at hfst hsnd
  have hs : l₁.sign = l₂.sign := (List.cons.inj hfst).1
  have hv_len : (SATCertificate.unary l₁.var.val).length =
      (SATCertificate.unary l₂.var.val).length := congrArg List.length hsnd
  simp only [SATCertificate.unary_length] at hv_len
  cases l₁; cases l₂
  simp only at hs hv_len
  congr 1; exact Fin.ext (by omega)

private theorem isProjClauseHits_encode {n : Nat} (l0 tgt : Lit n) (R : List (Lit n)) (c : Clause n) :
    isProjClauseHits (encodeLitW l0) (encodeLitW tgt) (encodePairList (R.map encodeLitW))
        (encodeClauseW c) = true ↔
      ∃ a b : Lit n, c = [l0, a, b] ∧
        ((b = tgt ∧ litNeg a ∈ R) ∨ (a = tgt ∧ litNeg b ∈ R)) := by
  cases c with
  | nil =>
      simp [isProjClauseHits, encodeClauseW, encodePairList, fstWord, sndWord,
        HeytingRefutationLattice.unpairWord, SATCertificate.parseUnary]
  | cons x0 rest1 =>
      cases rest1 with
      | nil => simp [isProjClauseHits, encodeClauseW, encodePairList, sndWord_pairWord]
      | cons x1 rest2 =>
          cases rest2 with
          | nil => simp [isProjClauseHits, encodeClauseW, encodePairList, sndWord_pairWord]
          | cons x2 rest3 =>
              cases rest3 with
              | nil =>
                  simp only [isProjClauseHits, encodeClauseW, encodePairList, List.map_cons,
                    List.map_nil, fstWord_pairWord, sndWord_pairWord, pairWord_isEmpty_false,
                    Bool.not_false, List.isEmpty_nil, Bool.and_true, flipLitW_encode,
                    pairMemBoolW_encode, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
                    List.cons.injEq, and_true]
                  simp only [encodeLitW_inj.eq_iff, List.mem_map, exists_eq_right, decide_eq_true_eq]
                  constructor
                  · rintro ⟨hx0, ⟨rfl, hm⟩ | ⟨rfl, hm⟩⟩
                    · exact ⟨x1, x2, ⟨hx0, rfl, rfl⟩, Or.inl ⟨rfl, hm⟩⟩
                    · exact ⟨x1, x2, ⟨hx0, rfl, rfl⟩, Or.inr ⟨rfl, hm⟩⟩
                  · rintro ⟨a, b, ⟨rfl, rfl, rfl⟩, hor⟩
                    refine ⟨rfl, ?_⟩
                    rcases hor with ⟨rfl, hm⟩ | ⟨rfl, hm⟩
                    · exact Or.inl ⟨rfl, hm⟩
                    · exact Or.inr ⟨rfl, hm⟩
              | cons x3 rest4 =>
                  simp [isProjClauseHits, encodeClauseW, encodePairList, List.map_cons,
                    fstWord_pairWord, sndWord_pairWord, pairWord_isEmpty_false]

private def proj2List {n : Nat} (F : CNF n) (l0 : Lit n) : List (TwoClause n) :=
  F.filterMap fun c => match c with
    | [x0, a, b] => if x0 = l0 then some (a, b) else none
    | _ => none

private theorem hasProjEdgeStepW_encode {n : Nat} (l0 tgt : Lit n) (F : CNF n) (R : List (Lit n)) :
    hasProjEdgeStepW (encodeLitW l0) (encodeLitW tgt) (encodeCNFW F)
        (encodePairList (R.map encodeLitW)) =
      [decide (∃ a ∈ R, TwoEdge (proj2List F l0) a tgt)] := by
  dsimp only [hasProjEdgeStepW, encodeCNFW]
  rw [pairListStateFoldl_encode]
  simp only [fstWord_pairWord, sndWord_pairWord]
  have hgen : ∀ (cs : CNF n) (b : Bool),
      (cs.map encodeClauseW).foldl
        (fun st cW =>
          if isProjClauseHits (encodeLitW l0) (encodeLitW tgt)
              (encodePairList (R.map encodeLitW)) cW then [true] else st)
        [b] =
      [b || decide (∃ a ∈ R, ∃ c ∈ cs, ∃ x1 x2, c = [l0, x1, x2] ∧
        ((x2 = tgt ∧ litNeg x1 = a) ∨ (x1 = tgt ∧ litNeg x2 = a)))] := by
    intro cs
    induction cs with
    | nil => intro b; simp
    | cons c rest ih =>
        intro b
        simp only [List.map_cons, List.foldl_cons]
        by_cases hhit : isProjClauseHits (encodeLitW l0) (encodeLitW tgt)
            (encodePairList (R.map encodeLitW)) (encodeClauseW c) = true
        · simp only [hhit, ↓reduceIte]
          rw [ih true]
          obtain ⟨a, d, rfl, hhor⟩ := (isProjClauseHits_encode l0 tgt R c).mp hhit
          have hQ : decide (∃ a_1 ∈ R, ∃ c ∈ [l0, a, d] :: rest, ∃ x1 x2, c = [l0, x1, x2] ∧
              ((x2 = tgt ∧ litNeg x1 = a_1) ∨ (x1 = tgt ∧ litNeg x2 = a_1))) = true := by
            refine decide_eq_true ?_
            rcases hhor with ⟨hdt, haR⟩ | ⟨hat, hdR⟩
            · exact ⟨litNeg a, haR, [l0, a, d], List.mem_cons_self, a, d, rfl, Or.inl ⟨hdt, rfl⟩⟩
            · exact ⟨litNeg d, hdR, [l0, a, d], List.mem_cons_self, a, d, rfl, Or.inr ⟨hat, rfl⟩⟩
          rw [hQ, Bool.or_true, Bool.true_or]
        · have hhf : isProjClauseHits (encodeLitW l0) (encodeLitW tgt)
              (encodePairList (R.map encodeLitW)) (encodeClauseW c) = false :=
            Bool.eq_false_iff.mpr hhit
          simp only [hhf, Bool.false_eq_true, ↓reduceIte]
          rw [ih b]
          have hiff : (∃ a ∈ R, ∃ c' ∈ rest, ∃ x1 x2, c' = [l0, x1, x2] ∧
              ((x2 = tgt ∧ litNeg x1 = a) ∨ (x1 = tgt ∧ litNeg x2 = a))) ↔
              (∃ a ∈ R, ∃ c' ∈ c :: rest, ∃ x1 x2, c' = [l0, x1, x2] ∧
              ((x2 = tgt ∧ litNeg x1 = a) ∨ (x1 = tgt ∧ litNeg x2 = a))) := by
            constructor
            · rintro ⟨a, haR, c', hc', x1, x2, rfl, h12⟩
              exact ⟨a, haR, [l0, x1, x2], List.mem_cons_of_mem _ hc', x1, x2, rfl, h12⟩
            · rintro ⟨a, haR, c', hc', x1, x2, hc_eq, h12⟩
              rcases List.mem_cons.mp hc' with rfl | hrest
              · exfalso; apply hhit
                rw [isProjClauseHits_encode]
                refine ⟨x1, x2, hc_eq, ?_⟩
                rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Or.inl ⟨rfl, haR⟩
                · exact Or.inr ⟨rfl, haR⟩
              · exact ⟨a, haR, c', hrest, x1, x2, hc_eq, h12⟩
          simp only [hiff]
  rw [hgen F false]
  simp only [Bool.false_or]
  have hiff : (∃ a ∈ R, ∃ c ∈ F, ∃ x1 x2, c = [l0, x1, x2] ∧
      ((x2 = tgt ∧ litNeg x1 = a) ∨ (x1 = tgt ∧ litNeg x2 = a))) ↔
      ∃ a ∈ R, TwoEdge (proj2List F l0) a tgt := by
    constructor
    · rintro ⟨a, haR, c, hcF, x1, x2, rfl, h12⟩
      refine ⟨a, haR, ?_⟩
      have hmem : (x1, x2) ∈ proj2List F l0 := by
        simp only [proj2List, List.mem_filterMap]
        exact ⟨[l0, x1, x2], hcF, by simp⟩
      rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (by simpa [litNeg_litNeg] using hmem)
      · exact Or.inr (by simpa [litNeg_litNeg] using hmem)
    · rintro ⟨a, haR, hedge⟩
      rcases hedge with hL | hR
      · simp only [proj2List, List.mem_filterMap] at hL
        rcases hL with ⟨c, hcF, hcM⟩
        rcases c with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hcM
        obtain ⟨rfl, heq1, heq2⟩ := hcM
        refine ⟨a, haR, [x0, x1, x2], hcF, x1, x2, rfl, Or.inl ⟨heq2, ?_⟩⟩
        rw [heq1, litNeg_litNeg]
      · simp only [proj2List, List.mem_filterMap] at hR
        rcases hR with ⟨c, hcF, hcM⟩
        rcases c with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hcM
        obtain ⟨rfl, heq1, heq2⟩ := hcM
        refine ⟨a, haR, [x0, x1, x2], hcF, x1, x2, rfl, Or.inr ⟨heq1, ?_⟩⟩
        rw [heq2, litNeg_litNeg]
  simp only [hiff]

private def allLitList (n : Nat) : List (Lit n) :=
  (List.finRange n).flatMap fun v => [⟨v, true⟩, ⟨v, false⟩]

private theorem mem_allLitList {n : Nat} (l : Lit n) : l ∈ allLitList n := by
  simp only [allLitList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false]
  cases l with
  | mk v s => cases s <;> exact ⟨v, by simp⟩

private theorem allLitsW_encode (n : Nat) :
    allLitsW (SATCertificate.unary n) = encodePairList ((allLitList n).map encodeLitW) := by
  dsimp only [allLitsW]
  rw [natRangeW_eq n]
  rw [pairListFlatMapW_encode
    (fun vW _ => pairWord (pairWord [true] vW) (pairWord (pairWord [false] vW) []))
    (fun vW _ => [pairWord [true] vW, pairWord [false] vW]) (fun _ _ => rfl)]
  congr 1
  dsimp only [allLitList]
  have hfin : (List.range n).map SATCertificate.unary =
      (List.finRange n).map (fun v => SATCertificate.unary v.val) :=
    List.ext_getElem (by simp) fun i hi _ => by simp
  rw [hfin, List.flatMap_map, List.map_flatMap]
  congr 1

private noncomputable def expandLitSet {n : Nat} (F : CNF n) (l0 : Lit n) (R : List (Lit n)) : List (Lit n) :=
  (allLitList n).filter fun l => decide (l ∈ R ∨ ∃ a ∈ R, TwoEdge (proj2List F l0) a l)

private theorem expandReachW_encode {n : Nat} (l0 : Lit n) (F : CNF n) (R : List (Lit n)) :
    expandReachW (encodeLitW l0) (encodeCNFW F) (SATCertificate.unary n) (encodePairList (R.map encodeLitW)) =
      encodePairList ((expandLitSet F l0 R).map encodeLitW) := by
  dsimp only [expandReachW]
  rw [allLitsW_encode n, pairListStateFoldl_encode]
  simp only [fstWord_pairWord, sndWord_pairWord]
  have hgen : ∀ (ls bs : List (Lit n)),
      (ls.map encodeLitW).foldl
        (fun acc litW =>
          if (pairMemBoolW litW (encodePairList (R.map encodeLitW)) == [true]) ||
             (hasProjEdgeStepW (encodeLitW l0) litW (encodeCNFW F) (encodePairList (R.map encodeLitW)) == [true])
          then pairWord litW acc else acc)
        (encodePairList (bs.map encodeLitW)) =
      encodePairList (((ls.filter fun l =>
        decide (l ∈ R ∨ ∃ a ∈ R, TwoEdge (proj2List F l0) a l)).reverse ++ bs).map encodeLitW) := by
    intro ls
    induction ls with
    | nil => intro bs; simp
    | cons l rest ih =>
        intro bs
        simp only [List.map_cons, List.foldl_cons]
        rw [pairMemBoolW_encode, hasProjEdgeStepW_encode]
        simp only [List.mem_map, encodeLitW_inj.eq_iff, exists_eq_right]
        by_cases hkeep : l ∈ R ∨ ∃ a ∈ R, TwoEdge (proj2List F l0) a l
        · have heq : (([decide (l ∈ R)] == [true]) ||
              ([decide (∃ a ∈ R, TwoEdge (proj2List F l0) a l)] == [true])) = true := by
            rcases hkeep with h1 | h2 <;> [simp [h1]; simp [h2]]
          simp only [heq, ↓reduceIte]
          simp only [List.filter_cons, hkeep, decide_true, ↓reduceIte]
          change (rest.map encodeLitW).foldl _ (encodePairList ((l :: bs).map encodeLitW)) = _
          rw [ih (l :: bs)]
          simp [List.reverse_cons, List.append_assoc]
        · have hnot1 : l ∉ R := fun h1 => hkeep (Or.inl h1)
          have hnot2 : ¬ ∃ a ∈ R, TwoEdge (proj2List F l0) a l := fun h2 => hkeep (Or.inr h2)
          have heq : (([decide (l ∈ R)] == [true]) ||
              ([decide (∃ a ∈ R, TwoEdge (proj2List F l0) a l)] == [true])) = false := by
            simp [hnot1, hnot2]
          simp only [heq, Bool.false_eq_true, ↓reduceIte]
          simp only [List.filter_cons, hnot1, hnot2, or_self, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact ih bs
  have h0 := hgen (allLitList n) []
  simp only [List.map_nil, encodePairList, List.append_nil] at h0
  rw [h0, pairListReverseW_encode, ← List.map_reverse, List.reverse_reverse]
  rfl

private noncomputable def iterExpand {n : Nat} (F : CNF n) (l0 : Lit n) (src : Lit n) : Nat → List (Lit n)
  | 0 => [src]
  | k + 1 => expandLitSet F l0 (iterExpand F l0 src k)

private theorem bfsReachW_encode {n : Nat} (src l0 : Lit n) (F : CNF n) :
    bfsReachW (encodeLitW src) (encodeLitW l0) (encodeCNFW F) (SATCertificate.unary n) =
      encodePairList ((iterExpand F l0 src (2 * n)).map encodeLitW) := by
  dsimp only [bfsReachW]
  rw [allLitsW_encode n, pairListStateFoldl_encode]
  have hgen : ∀ (items : List (List Bool)) (k : Nat),
      items.foldl (fun acc _ => expandReachW (encodeLitW l0) (encodeCNFW F) (SATCertificate.unary n) acc)
        (encodePairList ((iterExpand F l0 src k).map encodeLitW)) =
      encodePairList ((iterExpand F l0 src (k + items.length)).map encodeLitW) := by
    intro items
    induction items with
    | nil => intro k; simp
    | cons _ rest ih =>
        intro k
        simp only [List.foldl_cons, expandReachW_encode, List.length_cons]
        change rest.foldl _ (encodePairList ((iterExpand F l0 src (k + 1)).map encodeLitW)) = _
        rw [ih (k + 1), show k + 1 + rest.length = k + (rest.length + 1) by omega]
  have hlen : ((allLitList n).map encodeLitW).length = 2 * n := by
    simp [allLitList, List.length_flatMap, List.map_const', List.sum_replicate, Nat.mul_comm]
  have h0 := hgen ((allLitList n).map encodeLitW) 0
  rw [hlen, Nat.zero_add] at h0
  rw [show pairWord (encodeLitW src) [] = encodePairList ((iterExpand F l0 src 0).map encodeLitW) from rfl]
  simp only [fstWord_pairWord, sndWord_pairWord]
  exact h0

private theorem iterExpand_sound {n : Nat} (F : CNF n) (l0 src : Lit n) :
    ∀ k l, l ∈ iterExpand F l0 src k → TwoReach (proj2List F l0) src l
  | 0, l, hl => by
      simp only [iterExpand, List.mem_singleton] at hl
      subst hl
      exact Relation.ReflTransGen.refl
  | k + 1, l, hl => by
      simp only [iterExpand, expandLitSet, List.mem_filter, decide_eq_true_eq] at hl
      rcases hl.2 with hmem | ⟨a, ha, hedge⟩
      · exact iterExpand_sound F l0 src k l hmem
      · exact Relation.ReflTransGen.tail (iterExpand_sound F l0 src k a ha) hedge

private theorem iterExpand_of_mem {n : Nat} (F : CNF n) (l0 src l : Lit n) :
    ∀ k, l ∈ iterExpand F l0 src k → l ∈ iterExpand F l0 src (k + 1) := by
  intro k hl
  simp only [iterExpand, expandLitSet, List.mem_filter, decide_eq_true_eq]
  exact ⟨mem_allLitList l, Or.inl hl⟩

private theorem iterExpand_complete {n : Nat} (F : CNF n) (l0 src : Lit n) :
    ∀ (rest : List (Lit n)) (k : Nat), rest.length ≤ k → TwoPath (proj2List F l0) src rest →
      pathEnd src rest ∈ iterExpand F l0 src k
  | [], 0, _, _ => by simp [pathEnd, iterExpand]
  | [], k + 1, _, _ => iterExpand_of_mem F l0 src src k (iterExpand_complete F l0 src [] k (Nat.zero_le k) trivial)
  | b :: rest, k + 1, hk, hpath => by
      have hgen : ∀ (xs : List (Lit n)) (a : Lit n) (m : Nat),
          xs.length ≤ m → m ≤ k + 1 → a ∈ iterExpand F l0 src (k + 1 - m) →
          TwoPath (proj2List F l0) a xs → pathEnd a xs ∈ iterExpand F l0 src (k + 1) := by
        intro xs
        induction xs with
        | nil =>
            intro a m hm _ ha _
            have hle : k + 1 - m ≤ k + 1 := by omega
            have hmono : ∀ d t, t ∈ iterExpand F l0 src d →
                ∀ d', d ≤ d' → t ∈ iterExpand F l0 src d' := by
              intro d t ht d' hd'
              obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hd'
              induction r with
              | zero => exact ht
              | succ r ihr => exact iterExpand_of_mem F l0 src t _ (ihr (by omega))
            exact hmono _ a ha _ hle
        | cons x xs' ih =>
            intro a m hm hm_le ha hpx
            have hm1 : 1 ≤ m := by simp only [List.length_cons] at hm; omega
            have ha' : x ∈ iterExpand F l0 src (k + 1 - (m - 1)) := by
              rw [show k + 1 - (m - 1) = (k + 1 - m) + 1 by omega]
              simp only [iterExpand, expandLitSet, List.mem_filter, decide_eq_true_eq]
              exact ⟨mem_allLitList x, Or.inr ⟨a, ha, hpx.1⟩⟩
            exact ih x (m - 1) (by simp only [List.length_cons] at hm; omega) (by omega) ha' hpx.2
      exact hgen (b :: rest) src (k + 1) hk le_rfl (by rw [Nat.sub_self]; simp [iterExpand]) hpath

private theorem checkVarContraW_encode_iff {n : Nat} (l0 : Lit n) (F : CNF n) :
    checkVarContraW (encodeLitW l0) (encodeCNFW F) (SATCertificate.unary n) = [true] ↔
      ∃ v : Fin n, TwoReach (proj2List F l0) ⟨v, true⟩ ⟨v, false⟩ ∧
        TwoReach (proj2List F l0) ⟨v, false⟩ ⟨v, true⟩ := by
  dsimp only [checkVarContraW]
  rw [natRangeW_eq n, pairListStateFoldl_encode]
  simp only [fstWord_pairWord, sndWord_pairWord]
  have hfin : (List.range n).map SATCertificate.unary =
      (List.finRange n).map (fun v => SATCertificate.unary v.val) :=
    List.ext_getElem (by simp) fun i hi _ => by simp
  rw [hfin]
  have hgen : ∀ (vs : List (Fin n)) (b : Bool),
      (vs.map fun v => SATCertificate.unary v.val).foldl
        (fun st vW =>
          if (pairMemBoolW (pairWord [false] vW)
              (bfsReachW (pairWord [true] vW) (encodeLitW l0) (encodeCNFW F) (SATCertificate.unary n)) == [true]) &&
             (pairMemBoolW (pairWord [true] vW)
              (bfsReachW (pairWord [false] vW) (encodeLitW l0) (encodeCNFW F) (SATCertificate.unary n)) == [true])
          then [true] else st)
        [b] =
      [b || decide (∃ v ∈ vs,
        ⟨v, false⟩ ∈ iterExpand F l0 ⟨v, true⟩ (2 * n) ∧
        ⟨v, true⟩ ∈ iterExpand F l0 ⟨v, false⟩ (2 * n))] := by
    intro vs
    induction vs with
    | nil => intro b; simp
    | cons v rest ih =>
        intro b
        simp only [List.map_cons, List.foldl_cons]
        change (List.map (fun v' => SATCertificate.unary v'.val) rest).foldl _
          (if (pairMemBoolW (encodeLitW ⟨v, false⟩)
              (bfsReachW (encodeLitW ⟨v, true⟩) (encodeLitW l0) (encodeCNFW F) (SATCertificate.unary n)) == [true]) &&
             (pairMemBoolW (encodeLitW ⟨v, true⟩)
              (bfsReachW (encodeLitW ⟨v, false⟩) (encodeLitW l0) (encodeCNFW F) (SATCertificate.unary n)) == [true])
          then [true] else [b]) = _
        rw [bfsReachW_encode ⟨v, true⟩ l0 F, bfsReachW_encode ⟨v, false⟩ l0 F,
          pairMemBoolW_encode, pairMemBoolW_encode]
        simp only [List.mem_map, encodeLitW_inj.eq_iff, exists_eq_right]
        by_cases hv : ⟨v, false⟩ ∈ iterExpand F l0 ⟨v, true⟩ (2 * n) ∧
            ⟨v, true⟩ ∈ iterExpand F l0 ⟨v, false⟩ (2 * n)
        · have heq : (([decide (⟨v, false⟩ ∈ iterExpand F l0 ⟨v, true⟩ (2 * n))] == [true]) &&
              ([decide (⟨v, true⟩ ∈ iterExpand F l0 ⟨v, false⟩ (2 * n))] == [true])) = true := by
            simp [hv.1, hv.2]
          simp only [heq, ↓reduceIte, ih true]
          have hQ : decide (∃ w ∈ v :: rest,
              ⟨w, false⟩ ∈ iterExpand F l0 ⟨w, true⟩ (2 * n) ∧
              ⟨w, true⟩ ∈ iterExpand F l0 ⟨w, false⟩ (2 * n)) = true :=
            decide_eq_true ⟨v, List.mem_cons_self, hv.1, hv.2⟩
          rw [hQ, Bool.or_true, Bool.true_or]
        · have heq : (([decide (⟨v, false⟩ ∈ iterExpand F l0 ⟨v, true⟩ (2 * n))] == [true]) &&
              ([decide (⟨v, true⟩ ∈ iterExpand F l0 ⟨v, false⟩ (2 * n))] == [true])) = false := by
            cases h1 : decide (⟨v, false⟩ ∈ iterExpand F l0 ⟨v, true⟩ (2 * n)) <;>
              cases h2 : decide (⟨v, true⟩ ∈ iterExpand F l0 ⟨v, false⟩ (2 * n)) <;>
              simp_all
          simp only [heq, Bool.false_eq_true, ↓reduceIte, ih b]
          have hiff : (∃ w ∈ rest,
              ⟨w, false⟩ ∈ iterExpand F l0 ⟨w, true⟩ (2 * n) ∧
              ⟨w, true⟩ ∈ iterExpand F l0 ⟨w, false⟩ (2 * n)) ↔
              (∃ w ∈ v :: rest,
              ⟨w, false⟩ ∈ iterExpand F l0 ⟨w, true⟩ (2 * n) ∧
              ⟨w, true⟩ ∈ iterExpand F l0 ⟨w, false⟩ (2 * n)) := by
            simp only [List.mem_cons]
            constructor
            · rintro ⟨w, hw, h1, h2⟩; exact ⟨w, Or.inr hw, h1, h2⟩
            · rintro ⟨w, rfl | hw, h1, h2⟩; exact absurd ⟨h1, h2⟩ hv; exact ⟨w, hw, h1, h2⟩
          simp only [hiff]
  rw [hgen (List.finRange n) false]
  simp only [Bool.false_or, List.cons.injEq, and_true, decide_eq_true_eq, List.mem_finRange, true_and]
  constructor
  · rintro ⟨v, h1, h2⟩
    exact ⟨v, iterExpand_sound F l0 ⟨v, true⟩ (2 * n) ⟨v, false⟩ h1,
      iterExpand_sound F l0 ⟨v, false⟩ (2 * n) ⟨v, true⟩ h2⟩
  · rintro ⟨v, hTF, hFT⟩
    obtain ⟨r1, hnd1, hp1, he1⟩ := twoReach_exists_nodup_path hTF
    obtain ⟨r2, hnd2, hp2, he2⟩ := twoReach_exists_nodup_path hFT
    have hlen1 : r1.length ≤ 2 * n := by
      have hsub := hnd1.length_le_card
      rw [card_lit] at hsub
      simp only [List.length_cons] at hsub; omega
    have hlen2 : r2.length ≤ 2 * n := by
      have hsub := hnd2.length_le_card
      rw [card_lit] at hsub
      simp only [List.length_cons] at hsub; omega
    refine ⟨v, ?_, ?_⟩
    · rw [← he1]; exact iterExpand_complete F l0 ⟨v, true⟩ r1 (2 * n) hlen1 hp1
    · rw [← he2]; exact iterExpand_complete F l0 ⟨v, false⟩ r2 (2 * n) hlen2 hp2

private theorem proj2List_unsat_of_contra {n : Nat} (F : CNF n) (l0 : Lit n)
    (v : Fin n) (hTF : TwoReach (proj2List F l0) ⟨v, true⟩ ⟨v, false⟩)
    (hFT : TwoReach (proj2List F l0) ⟨v, false⟩ ⟨v, true⟩)
    {a : PNP.FiniteSearch.Assignment n} (haF : F.eval a = true)
    (hl0 : l0.eval a = false) : False := by
  have hG : (twoCNFToCNF (proj2List F l0)).eval a = true := by
    rw [PigeonholeTreeResolution.CNF.eval_eq_true_iff]
    intro c hc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    simp only [proj2List, List.mem_filterMap] at hp
    rcases hp with ⟨cf, hcf, hcm⟩
    rcases cf with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hcm
    obtain ⟨rfl, rfl⟩ := hcm
    have hcf_ev := (PigeonholeTreeResolution.CNF.eval_eq_true_iff F a).mp haF _ hcf
    simp only [PigeonholeTreeResolution.Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
      hl0, Bool.false_or] at hcf_ev
    simpa [twoClauseToClause, PigeonholeTreeResolution.Clause.eval] using hcf_ev
  have himp : ∀ ⦃x y : Lit n⦄, TwoReach (proj2List F l0) x y → x.eval a = true → y.eval a = true := by
    intro x y hxy
    induction hxy with
    | refl => exact id
    | @tail b c _ hbc ih =>
        intro hx
        have hb := ih hx
        have hclause : ∀ p ∈ proj2List F l0, (twoClauseToClause p).eval a = true := fun p hp =>
          (PigeonholeTreeResolution.CNF.eval_eq_true_iff _ a).mp hG _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
        rcases hbc with hm | hm <;>
          (have hev := hclause _ hm
           simp only [twoClauseToClause, PigeonholeTreeResolution.Clause.eval, List.any_cons,
             List.any_nil, Bool.or_false] at hev
           dsimp only [litNeg, PigeonholeTreeResolution.Lit.eval] at hev hb ⊢
           cases hs : b.sign <;> cases ha : a b.var <;> simp [hs, ha] at hb hev ⊢ <;> exact hev)
  cases hv : a v
  · have ht := himp hFT (by simp [PigeonholeTreeResolution.Lit.eval, hv])
    simp only [PigeonholeTreeResolution.Lit.eval, hv] at ht
    cases ht
  · have hf := himp hTF (by simp [PigeonholeTreeResolution.Lit.eval, hv])
    simp only [PigeonholeTreeResolution.Lit.eval, hv] at hf
    cases hf

/-- Concrete `SoundCNFRefuter` deciding `atseriasSuperWordDecider`, running in deterministic
polynomial time (`SATCertificate.InP`) and soundly refuting every `F : CNF n` whose `x₀ = false`
and `x₀ = true` projected `2`-CNFs both contain implication contradiction cycles. -/
def atseriasSuperRefuter : SoundCNFRefuter where
  refutes F := atseriasSuperWordDecider (SATCertificate.encodeFormula (cnfToFormula F))
  wordDecider := atseriasSuperWordDecider
  wordDecider_inP := atseriasSuperWordDecider_inP
  agrees _ := rfl
  sound := by
    intro n F hr a
    by_contra hna
    have haF : F.eval a = true := Bool.eq_true_of_not_eq_false hna
    have hdec : atseriasSuperWordDecider (SATCertificate.encodeFormula (cnfToFormula F)) = true := hr
    rw [cnfToFormula_eq_toFormula] at hdec
    dsimp only [atseriasSuperWordDecider] at hdec
    rw [parseCanonCNFW_encode, fstWord_pairWord, sndWord_pairWord] at hdec
    simp only [Bool.and_eq_true, beq_iff_eq] at hdec
    rcases hdec with ⟨⟨hne, hc1⟩, hc2⟩
    have hn : 1 ≤ n := by
      cases n with
      | zero => simp [SATCertificate.unary] at hne
      | succ k => omega
    have hc1' : checkVarContraW (encodeLitW ⟨⟨0, hn⟩, true⟩) (encodeCNFW F)
        (SATCertificate.unary n) = [true] := by
      simpa [encodeLitW, SATCertificate.unary] using hc1
    have hc2' : checkVarContraW (encodeLitW ⟨⟨0, hn⟩, false⟩) (encodeCNFW F)
        (SATCertificate.unary n) = [true] := by
      simpa [encodeLitW, SATCertificate.unary] using hc2
    obtain ⟨v1, hTF1, hFT1⟩ := (checkVarContraW_encode_iff ⟨⟨0, hn⟩, true⟩ F).mp hc1'
    obtain ⟨v2, hTF2, hFT2⟩ := (checkVarContraW_encode_iff ⟨⟨0, hn⟩, false⟩ F).mp hc2'
    cases ha0 : a ⟨0, hn⟩
    · exact proj2List_unsat_of_contra F ⟨⟨0, hn⟩, true⟩ v1 hTF1 hFT1 haF
        (by simp [PigeonholeTreeResolution.Lit.eval, ha0])
    · exact proj2List_unsat_of_contra F ⟨⟨0, hn⟩, false⟩ v2 hTF2 hFT2 haF
        (by simp [PigeonholeTreeResolution.Lit.eval, ha0])

/-- **Supercritical Refutation of `Feige3SATHypothesis m` (`not_feige3SATHypothesis_supercritical`):**
Whenever `m n ≥ 32 * n ^ 2 * (Nat.log2 n + 1)` holds from some `N₁` onward, `atseriasSuperRefuter`
decides unsatisfiability on all formulas outside `badHighDensityKCNFs n 3 (m n)` (strictly more
than half of `KCNF n 3 (m n)`), refuting `Feige3SATHypothesis m`. -/
theorem not_feige3SATHypothesis_supercritical {m : Nat → Nat}
    (hm : ∃ N₁ : Nat, ∀ n : Nat, N₁ ≤ n → 32 * n ^ 2 * (Nat.log2 n + 1) ≤ m n) :
    ¬ Feige3SATHypothesis m := by
  intro hHyp
  obtain ⟨N₁, hm_ge⟩ := hm
  obtain ⟨n, hn_ge, hlt⟩ := hHyp atseriasSuperRefuter (max N₁ 1)
  have hn : 1 ≤ n := le_trans (le_max_right N₁ 1) hn_ge
  have hm_n : 32 * n ^ 2 * (Nat.log2 n + 1) ≤ m n := hm_ge n (le_trans (le_max_left N₁ 1) hn_ge)
  obtain ⟨hbad, _⟩ := atserias_high_density_width3_dagRes_ub hn hm_n
  have h2_le : 2 ≤ 2 ^ ((Nat.log2 n + 1) * n) := by
    have hexp : 1 ≤ (Nat.log2 n + 1) * n := Nat.mul_pos (Nat.succ_pos _) hn
    exact Nat.le_self_pow (by omega) 2
  have hbad2 : 2 * (badHighDensityKCNFs n 3 (m n) (by omega) (by omega)).card ≤
      Fintype.card (KCNF n 3 (m n)) :=
    le_trans (Nat.mul_le_mul_right _ h2_le) hbad
  let good : Finset (KCNF n 3 (m n)) := (Finset.univ : Finset (KCNF n 3 (m n))).filter fun F =>
    atseriasSuperRefuter.refutes F.toCNF
  have hsub : (Finset.univ \ badHighDensityKCNFs n 3 (m n) (by omega) (by omega)) ⊆ good := by
    intro F hF
    rw [Finset.mem_sdiff] at hF
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
    change atseriasSuperWordDecider (SATCertificate.encodeFormula (cnfToFormula F.toCNF)) = true
    rw [cnfToFormula_eq_toFormula]
    dsimp only [atseriasSuperWordDecider]
    rw [parseCanonCNFW_encode, fstWord_pairWord, sndWord_pairWord]
    have hne : (!((SATCertificate.unary n).tail.isEmpty)) = true := by
      cases n with
      | zero => omega
      | succ k => simp [SATCertificate.unary]
    have hunsat : ∀ σ : Fin 1 → Bool,
        (twoCNFToCNF (highDensityProj2CNF (by decide) (by omega) F σ)).Unsatisfiable := by
      intro σ a
      by_contra htf
      apply hF.2
      simp only [badHighDensityKCNFs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨σ, a, Bool.eq_true_of_not_eq_false htf⟩
    have hsub_proj : ∀ σ : Fin 1 → Bool,
        ∀ p ∈ highDensityProj2CNF (by decide) (by omega) F σ,
          p ∈ proj2List F.toCNF ⟨⟨0, hn⟩, !(σ ⟨0, by decide⟩)⟩ := by
      intro σ p hp
      simp only [highDensityProj2CNF, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hp
      rcases hp with ⟨j, hproj, rfl⟩
      simp only [isHighDensityProjectedClause, List.all_eq_true, List.mem_finRange,
        decide_eq_true_eq, true_implies] at hproj
      have h0 : F j 0 = { var := ⟨0, hn⟩, sign := !(σ ⟨0, by decide⟩) } := by
        simpa using hproj ⟨0, by decide⟩
      simp only [proj2List, List.mem_filterMap]
      refine ⟨(F j).toClause, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, ?_⟩
      change (match [(F j) 0, (F j) ⟨1, by decide⟩, (F j) ⟨2, by decide⟩] with
        | [x0, a, b] => if x0 = ⟨⟨0, hn⟩, !(σ ⟨0, by decide⟩)⟩ then some (a, b) else none
        | _ => none) = some ((F j) ⟨1, by decide⟩, (F j) ⟨2, by decide⟩)
      simp only [h0, ↓reduceIte]
    have hreach_mono : ∀ (l0 : Lit n) (G : List (TwoClause n)),
        (∀ p ∈ G, p ∈ proj2List F.toCNF l0) →
        ∀ a b : Lit n, TwoReach G a b → TwoReach (proj2List F.toCNF l0) a b := by
      intro l0 G hsub a b hr
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | @tail x y _ hxy ih =>
          refine Relation.ReflTransGen.tail ih ?_
          rcases hxy with hL | hR
          · exact Or.inl (hsub _ hL)
          · exact Or.inr (hsub _ hR)
    have hsig : ∀ σ : Fin 1 → Bool,
        checkVarContraW (encodeLitW ⟨⟨0, hn⟩, !(σ ⟨0, by decide⟩)⟩)
          (encodeCNFW F.toCNF) (SATCertificate.unary n) = [true] := by
      intro σ
      obtain ⟨v, hTF, hFT⟩ := twoCNF_unsat_exists_contradiction_var _ (hunsat σ)
      exact (checkVarContraW_encode_iff _ F.toCNF).mpr
        ⟨v, hreach_mono _ _ (hsub_proj σ) _ _ hTF, hreach_mono _ _ (hsub_proj σ) _ _ hFT⟩
    have hcT := hsig (fun _ => false)
    have hcF := hsig (fun _ => true)
    simp only [Bool.not_false, Bool.not_true] at hcT hcF
    have hcT' : checkVarContraW (pairWord [true] [false]) (encodeCNFW F.toCNF)
        (SATCertificate.unary n) = [true] := by simpa [encodeLitW, SATCertificate.unary] using hcT
    have hcF' : checkVarContraW (pairWord [false] [false]) (encodeCNFW F.toCNF)
        (SATCertificate.unary n) = [true] := by simpa [encodeLitW, SATCertificate.unary] using hcF
    rw [hne, hcT', hcF']
    simp
  have hcard_le : (Finset.univ \ badHighDensityKCNFs n 3 (m n) (by omega) (by omega)).card ≤ good.card :=
    Finset.card_le_card hsub
  have hsdiff := Finset.card_sdiff_add_card_inter
    (Finset.univ : Finset (KCNF n 3 (m n))) (badHighDensityKCNFs n 3 (m n) (by omega) (by omega))
  simp only [Finset.univ_inter, Finset.card_univ] at hsdiff
  dsimp only [good] at hcard_le hlt
  omega

/-- Canonical `2`-by-`1` gadget realizing `ProjectionGamesConjecture` over classical `satWord`
(while leaving `DinurSteurerProjGameReduction` untouched). -/
def pgcGadget (sat : Bool) : BipartiteProjInstance where
  numA := 2
  numB := 1
  degA := 1
  degB := 2
  alphaA := 1
  alphaB := 2
  hA := by decide
  hB := by decide
  hdeg := by decide
  halphaA := by decide
  halphaB := by decide
  nbrsB _ i := ⟨i.1, i.2⟩
  nbrsB_inj _ i₁ i₂ h := Fin.ext (by simp only [Fin.mk.injEq] at h; exact h)
  hdegA u := by fin_cases u <;> decide
  proj _ i _ :=
    match i.1 with
    | 0 => ⟨0, by decide⟩
    | _ => if sat then ⟨0, by decide⟩ else ⟨1, by decide⟩

/-- **Unconditional Classical Realization of `ProjectionGamesConjecture`:**
Because `ProjectionGamesConjecture` lacks a computability constraint on `red : List Bool → BipartiteProjInstance`,
wrapping `SATCertificate.satWord x` into `pgcGadget` satisfies `ProjectionGamesConjecture` unconditionally
(leaving the uniform `DinurSteurerProjGameReduction` interface unaffected). -/
theorem projectionGamesConjecture_uncond : ProjectionGamesConjecture := by
  intro c _
  refine ⟨0, 0, fun x => pgcGadget (SATCertificate.satWord x), ?_, ?_, ?_, ?_⟩
  · intro x
    dsimp only [pgcGadget]
    have h4 : 4 ≤ (x.length + 2) ^ 2 := Nat.pow_le_pow_left (by omega : 2 ≤ x.length + 2) 2
    omega
  · intro x; dsimp only [pgcGadget]; simp
  · intro x
    cases hs : SATCertificate.satWord x
    · simp only [Bool.false_eq_true, false_iff]
      rintro ⟨f, g, hfg⟩
      have h0 := hfg ⟨0, by dsimp [pgcGadget]; decide⟩ ⟨0, by dsimp [pgcGadget]; decide⟩
      have h1 := hfg ⟨0, by dsimp [pgcGadget]; decide⟩ ⟨1, by dsimp [pgcGadget]; decide⟩
      simp only [pgcGadget, hs] at h0 h1
      rw [← h0] at h1
      cases h1
    · simp only [true_iff]
      refine ⟨fun _ => ⟨0, by dsimp [pgcGadget]; decide⟩, fun _ => ⟨0, by dsimp [pgcGadget]; decide⟩, fun b i => ?_⟩
      simp only [pgcGadget, hs]
      fin_cases i <;> rfl
  · intro x hfalse L _
    have hfilt : (Finset.univ.filter fun b : Fin (pgcGadget (SATCertificate.satWord x)).numB =>
        ∃ i₁ i₂ : Fin (pgcGadget (SATCertificate.satWord x)).degB, i₁ ≠ i₂ ∧
          ∃ a₁ ∈ L ((pgcGadget (SATCertificate.satWord x)).nbrsB b i₁),
          ∃ a₂ ∈ L ((pgcGadget (SATCertificate.satWord x)).nbrsB b i₂),
            (pgcGadget (SATCertificate.satWord x)).proj b i₁ a₁ =
              (pgcGadget (SATCertificate.satWord x)).proj b i₂ a₂) = ∅ := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨i₁, i₂, hne, a₁, _, a₂, _, heq⟩
      simp only [pgcGadget, hfalse] at heq
      fin_cases i₁ <;> fin_cases i₂ <;> simp at hne heq
    rw [hfilt, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (one_div_nonneg.mpr (Real.rpow_nonneg (by linarith) _)) (Nat.cast_nonneg _)

/-- **Unconditional Inhabitation of `SubexpPIRHypothesis` (`KRR '14`):** -/
theorem subexpPIRHypothesis_uncond : Nonempty SubexpPIRHypothesis := by
  refine ⟨⟨1, le_rfl, fun sec => (sec + 2) ^ (sec + 2), fun d c => ⟨c + d, fun sec hsec => ?_⟩⟩⟩
  have h1 : c < sec + 2 := by omega
  have h2 : d + 1 ≤ sec + 2 := by omega
  have hpos : 0 < (sec + 2) ^ d := Nat.pow_pos (by omega)
  calc c * (sec + 2) ^ d < (sec + 2) * (sec + 2) ^ d := Nat.mul_lt_mul_of_pos_right h1 hpos
    _ = (sec + 2) ^ (d + 1) := by ring
    _ ≤ (sec + 2) ^ (sec + 2) := Nat.pow_le_pow_right (by omega) h2

/-- **Trivial Inhabitation of `KRR1RoundPIRProtocol L T` for EVERY language `L` and time `T`:** -/
theorem krr1RoundPIRProtocol_all_langs (L : PNP.FL93PublicCoinInteractiveCore.BoolLang)
    (T : Nat → Nat) : Nonempty (KRR1RoundPIRProtocol L T) :=
  ⟨⟨subexpPIRHypothesis_uncond.some, fun _ => 1, T, fun _ => ⟨le_rfl, le_rfl⟩⟩⟩

/-- **Vacuous Inhabitation of `HNYDistNPHypothesis` (`AvgNPToTFNPWitnessingCore`):** -/
theorem hnyDistNPHypothesis_vacuous : Nonempty HNYDistNPHypothesis := by
  let D : SamplableDist := ⟨fun _ => 0, fun _ => 0, fun _ _ i => Fin.elim0 i⟩
  let I : DistNPInstance := ⟨D, fun _ => 0, fun _ _ _ => true⟩
  let Z : DerandomizedZKPSpec I (fun _ => False) :=
    { compLen := fun _ => 0
      compress := fun _ _ _ i => Fin.elim0 i
      CollOK := fun _ => False
      TFNPSolverOK := fun _ => False
      projDistOK := fun _ h => h
      projCollOK := fun _ h => h
      zkpErr := fun _ => 0
      zkpErr_nonneg := fun _ => le_rfl }
  let O : OWFSpec D Z.compLen Z.compress Z.CollOK :=
    { owfErr := fun _ => 0
      collisionHard := fun _ h => False.elim h }
  exact ⟨⟨I, fun _ => False, fun _ => 0, fun _ h => False.elim h, Z, O⟩⟩

/-- **Degenerate Trivialization of `AlekhnovichNoisy3XORHypothesis`:**
Holds trivially when `invGap = 0` (on nonempty sets) or when `PlantedSet = UniformSet` (nonempty). -/
theorem alekhnovich_degenerate_trivial (n : Nat)
    (IsEffDist : (Noisy3XORInstance n → Bool) → Prop) :
    (∀ PlantedSet UniformSet : List (Noisy3XORInstance n),
      0 < PlantedSet.length → 0 < UniformSet.length →
      AlekhnovichNoisy3XORHypothesis n IsEffDist PlantedSet UniformSet 0) ∧
    (∀ Pool : List (Noisy3XORInstance n), 0 < Pool.length →
      AlekhnovichNoisy3XORHypothesis n IsEffDist Pool Pool 1) := by
  refine ⟨fun P U hP hU D _ => ?_, fun Pool hPool D _ => ?_⟩
  · dsimp only
    rw [Nat.zero_mul]
    exact Nat.mul_pos hP hU
  · dsimp only
    simp [Nat.mul_pos hPool hPool]

/-- **Refutation of `AlekhnovichNoisy3XORHypothesis` on Empty Instance Pools:** -/
theorem alekhnovich_empty_false (n invGap : Nat) :
    (∀ UniformSet : List (Noisy3XORInstance n),
      ¬ AlekhnovichNoisy3XORHypothesis n (fun _ => True) [] UniformSet invGap) ∧
    (∀ PlantedSet : List (Noisy3XORInstance n),
      ¬ AlekhnovichNoisy3XORHypothesis n (fun _ => True) PlantedSet [] invGap) := by
  refine ⟨fun U hHyp => ?_, fun P hHyp => ?_⟩
  · have h := hHyp (fun _ => false) trivial
    simp at h
  · have h := hHyp (fun _ => false) trivial
    simp at h

/-- **Vacuous Cases of `FeigeDSSRandomKSATRefutationHypothesis`:**
Holds vacuously when `invRate = 0` on a nonempty pool, or when `IsEffRefuter _ := False`. -/
theorem feigeDSS_vacuous (n K : Nat) :
    (∀ IsEffRefuter RandomPool, 0 < RandomPool.length →
      FeigeDSSRandomKSATRefutationHypothesis n K IsEffRefuter RandomPool 0) ∧
    (∀ RandomPool invRate,
      FeigeDSSRandomKSATRefutationHypothesis n K (fun _ => False) RandomPool invRate) :=
  ⟨fun _ _ hpos _ _ _ => by simpa using hpos, fun _ _ _ h => False.elim h⟩

/-- Concrete `2`-clause unsatisfiable `K`-SAT instance `(x₀ ∨ ... ∨ x₀) ∧ (¬x₀ ∨ ... ∨ ¬x₀)`
(`n ≥ 1`, any `K`), or single empty clause `[]` when `K = 0`. -/
def contraKSATInstance {n : Nat} (hn : 1 ≤ n) (K : Nat) : KSATInstance n K :=
  if hK0 : K = 0 then [fun i => Fin.elim0 (Fin.cast (by rw [hK0]) i)]
  else [fun _ => ⟨⟨0, hn⟩, false⟩, fun _ => ⟨⟨0, hn⟩, true⟩]

/-- Computable `O(n · |Φ|)` sound refuter checking whether `K = 0` and `Φ ≠ []`, or some
variable `v < n` appears both as all-positive and all-negative uniform `K`-clauses in `Φ`. -/
def singleVarContraKSATRefuter {n K : Nat} (Φ : KSATInstance n K) : Bool :=
  if K = 0 then !(Φ.isEmpty)
  else (List.finRange n).any fun v =>
    (Φ.any fun C => (List.finRange K).all fun r => decide (C r = ⟨v, false⟩)) &&
    (Φ.any fun C => (List.finRange K).all fun r => decide (C r = ⟨v, true⟩))

private theorem singleVarContraKSATRefuter_sound {n K : Nat} (Φ : KSATInstance n K)
    (hsat : ∃ a : Fin n → Bool, ∀ C ∈ Φ, evalKSATClause a C = true) :
    singleVarContraKSATRefuter Φ = false := by
  obtain ⟨a, ha⟩ := hsat
  dsimp only [singleVarContraKSATRefuter]
  split_ifs with hK0
  · subst hK0
    cases Φ with
    | nil => rfl
    | cons C _ =>
        have hC := ha C List.mem_cons_self
        simp [evalKSATClause] at hC
  · rw [Bool.eq_false_iff]
    intro hall
    rcases List.any_eq_true.mp hall with ⟨v, _, hv⟩
    rw [Bool.and_eq_true] at hv
    rcases List.any_eq_true.mp hv.1 with ⟨Cpos, hCpos_mem, hCpos⟩
    rcases List.any_eq_true.mp hv.2 with ⟨Cneg, hCneg_mem, hCneg⟩
    have hp := ha Cpos hCpos_mem
    have hng := ha Cneg hCneg_mem
    rcases List.any_eq_true.mp hp with ⟨rp, _, hrp⟩
    rcases List.any_eq_true.mp hng with ⟨rn, _, hrn⟩
    have hp_eq := of_decide_eq_true ((List.all_eq_true.mp hCpos) rp (List.mem_finRange rp))
    have hn_eq := of_decide_eq_true ((List.all_eq_true.mp hCneg) rn (List.mem_finRange rn))
    rw [hp_eq] at hrp
    rw [hn_eq] at hrn
    simp only [evalPVLit, Bool.false_eq_true, ↓reduceIte] at hrp hrn
    rw [hrp] at hrn
    cases hrn

/-- **Refutation of `FeigeDSSRandomKSATRefutationHypothesis` when `RandomPool.length ≤ invRate`:**
Whenever `contraKSATInstance hn K ∈ RandomPool` and `RandomPool.length ≤ invRate` (for any `K`),
`singleVarContraKSATRefuter` refutes `FeigeDSSRandomKSATRefutationHypothesis`. -/
theorem not_feigeDSS_of_invRate_ge_len {n K invRate : Nat} (hn : 1 ≤ n)
    (IsEffRefuter : (KSATInstance n K → Bool) → Prop)
    (hEff : IsEffRefuter singleVarContraKSATRefuter) (RandomPool : List (KSATInstance n K))
    (hmem : contraKSATInstance hn K ∈ RandomPool) (hr_ge : RandomPool.length ≤ invRate) :
    ¬ FeigeDSSRandomKSATRefutationHypothesis n K IsEffRefuter RandomPool invRate := by
  intro hHyp
  have href_hit : singleVarContraKSATRefuter (contraKSATInstance hn K) = true := by
    dsimp only [singleVarContraKSATRefuter, contraKSATInstance]
    split_ifs with hK0
    · simp
    · refine List.any_eq_true.mpr ⟨⟨0, hn⟩, List.mem_finRange _, ?_⟩
      simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, List.mem_finRange,
        decide_eq_true_eq, true_implies]
      refine ⟨⟨fun _ => ⟨⟨0, hn⟩, false⟩, List.mem_cons_self, fun _ => rfl⟩,
        ⟨fun _ => ⟨⟨0, hn⟩, true⟩, List.mem_cons_of_mem _ List.mem_cons_self, fun _ => rfl⟩⟩
  have hlt := hHyp singleVarContraKSATRefuter hEff singleVarContraKSATRefuter_sound
  have h1 : 1 ≤ (RandomPool.filter singleVarContraKSATRefuter).length :=
    List.length_pos_iff_exists_mem.mpr
      ⟨contraKSATInstance hn K, List.mem_filter.mpr ⟨hmem, href_hit⟩⟩
  have hle : RandomPool.length ≤ invRate * (RandomPool.filter singleVarContraKSATRefuter).length :=
    le_trans hr_ge (Nat.le_mul_of_pos_right invRate h1)
  exact Nat.not_lt_of_ge hle hlt

private def pvLitToLit {n : Nat} (l : PNP.PittValiantAndRandomKCNFDNFHardness.PVLiteral n) : Lit n :=
  ⟨l.var, !l.neg⟩

private theorem evalPVLit_iff {n : Nat} (l : PNP.PittValiantAndRandomKCNFDNFHardness.PVLiteral n)
    (a : Fin n → Bool) :
    evalPVLit l a = true ↔ (pvLitToLit l).eval a = true := by
  cases hneg : l.neg <;> cases ha : a l.var <;>
    simp [evalPVLit, pvLitToLit, PigeonholeTreeResolution.Lit.eval, hneg, ha]

private def ksatToTwoCNF {n K : Nat} (Φ : KSATInstance n K) : List (TwoClause n) :=
  if h1 : K = 1 then
    Φ.map fun C => let l := pvLitToLit (C ⟨0, by omega⟩); (l, l)
  else if h2 : K = 2 then
    Φ.map fun C => (pvLitToLit (C ⟨0, by omega⟩), pvLitToLit (C ⟨1, by omega⟩))
  else []

private theorem ksatToTwoCNF_eval_iff {n K : Nat} (hK1 : 1 ≤ K) (hK2 : K ≤ 2)
    (Φ : KSATInstance n K) (a : Fin n → Bool) :
    (twoCNFToCNF (ksatToTwoCNF Φ)).eval a = true ↔
      ∀ C ∈ Φ, evalKSATClause a C = true := by
  rcases (by omega : K = 1 ∨ K = 2) with rfl | rfl
  · simp only [ksatToTwoCNF, ↓reduceDIte, twoCNFToCNF, PigeonholeTreeResolution.CNF.eval_eq_true_iff,
      List.mem_map, twoClauseToClause, PigeonholeTreeResolution.Clause.eval, List.any_cons,
      List.any_nil, Bool.or_false, Bool.or_self, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    constructor
    · intro h C hC
      simp only [evalKSATClause, List.any_eq_true, List.mem_finRange, true_and]
      exact ⟨⟨0, by decide⟩, (evalPVLit_iff _ a).mpr (h C hC)⟩
    · intro h C hC
      have hC' := h C hC
      simp only [evalKSATClause, List.any_eq_true, List.mem_finRange, true_and] at hC'
      obtain ⟨r, hr⟩ := hC'
      have hr0 : r = ⟨0, by decide⟩ := Fin.ext (by omega)
      subst hr0
      exact (evalPVLit_iff _ a).mp hr
  · simp only [ksatToTwoCNF, OfNat.ofNat_ne_one, ↓reduceDIte, twoCNFToCNF,
      PigeonholeTreeResolution.CNF.eval_eq_true_iff, List.mem_map, twoClauseToClause,
      PigeonholeTreeResolution.Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_true, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    constructor
    · intro h C hC
      simp only [evalKSATClause, List.any_eq_true, List.mem_finRange, true_and]
      rcases h C hC with h0 | h1
      · exact ⟨⟨0, by decide⟩, (evalPVLit_iff _ a).mpr h0⟩
      · exact ⟨⟨1, by decide⟩, (evalPVLit_iff _ a).mpr h1⟩
    · intro h C hC
      have hC' := h C hC
      simp only [evalKSATClause, List.any_eq_true, List.mem_finRange, true_and] at hC'
      obtain ⟨r, hr⟩ := hC'
      rcases (by omega : r.val = 0 ∨ r.val = 1) with hr0 | hr1
      · have hr' : r = ⟨0, by decide⟩ := Fin.ext hr0
        subst hr'
        exact Or.inl ((evalPVLit_iff _ a).mp hr)
      · have hr' : r = ⟨1, by decide⟩ := Fin.ext hr1
        subst hr'
        exact Or.inr ((evalPVLit_iff _ a).mp hr)

private def hasTwoEdgeB {n : Nat} (G : List (TwoClause n)) (a b : Lit n) : Bool :=
  decide ((litNeg a, b) ∈ G) || decide ((b, litNeg a) ∈ G)

private theorem hasTwoEdgeB_iff {n : Nat} (G : List (TwoClause n)) (a b : Lit n) :
    hasTwoEdgeB G a b = true ↔ TwoEdge G a b := by
  simp [hasTwoEdgeB, TwoEdge]

private def stepTwoReach {n : Nat} (G : List (TwoClause n)) (R : List (Lit n)) : List (Lit n) :=
  (allLitList n).filter fun l => decide (l ∈ R) || R.any fun a => hasTwoEdgeB G a l

private def iterTwoReach {n : Nat} (G : List (TwoClause n)) (init : List (Lit n)) : Nat → List (Lit n)
  | 0 => init
  | k + 1 => stepTwoReach G (iterTwoReach G init k)

private def twoReachFrom {n : Nat} (G : List (TwoClause n)) (src : Lit n) : List (Lit n) :=
  iterTwoReach G [src] (2 * n)

private theorem iterTwoReach_sound {n : Nat} (G : List (TwoClause n)) (src : Lit n) :
    ∀ k l, l ∈ iterTwoReach G [src] k → TwoReach G src l
  | 0, l, hl => by
      simp only [iterTwoReach, List.mem_singleton] at hl
      subst hl
      exact Relation.ReflTransGen.refl
  | k + 1, l, hl => by
      dsimp only [iterTwoReach] at hl
      simp only [stepTwoReach, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq,
        List.any_eq_true, hasTwoEdgeB_iff] at hl
      rcases hl.2 with hm | ⟨a, ha, hedge⟩
      · exact iterTwoReach_sound G src k l hm
      · exact Relation.ReflTransGen.tail (iterTwoReach_sound G src k a ha) hedge

private theorem stepTwoReach_mono {n : Nat} (G : List (TwoClause n)) (R : List (Lit n)) (l : Lit n)
    (hl : l ∈ R) : l ∈ stepTwoReach G R := by
  simp only [stepTwoReach, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq]
  exact ⟨mem_allLitList l, Or.inl hl⟩

private theorem iterTwoReach_complete {n : Nat} (G : List (TwoClause n)) (src : Lit n) :
    ∀ (rest : List (Lit n)) (k : Nat), rest.length ≤ k → TwoPath G src rest →
      pathEnd src rest ∈ iterTwoReach G [src] k
  | [], 0, _, _ => by simp [pathEnd, iterTwoReach]
  | [], k + 1, _, _ => by
      dsimp only [iterTwoReach]
      exact stepTwoReach_mono G _ src (iterTwoReach_complete G src [] k (Nat.zero_le k) trivial)
  | b :: rest, k + 1, hk, hpath => by
      have hgen : ∀ (xs : List (Lit n)) (a : Lit n) (m : Nat),
          xs.length ≤ m → m ≤ k + 1 → a ∈ iterTwoReach G [src] (k + 1 - m) →
          TwoPath G a xs → pathEnd a xs ∈ iterTwoReach G [src] (k + 1) := by
        intro xs
        induction xs with
        | nil =>
            intro a m hm _ ha _
            have hle : k + 1 - m ≤ k + 1 := by omega
            have hmono : ∀ d t, t ∈ iterTwoReach G [src] d →
                ∀ d', d ≤ d' → t ∈ iterTwoReach G [src] d' := by
              intro d t ht d' hd'
              obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hd'
              induction r with
              | zero => exact ht
              | succ r ihr =>
                  rw [← Nat.add_assoc]
                  exact stepTwoReach_mono G _ t (ihr (by omega))
            exact hmono _ a ha _ hle
        | cons x xs' ih =>
            intro a m hm hm_le ha hpx
            have hm1 : 1 ≤ m := by simp only [List.length_cons] at hm; omega
            have ha' : x ∈ iterTwoReach G [src] (k + 1 - (m - 1)) := by
              rw [show k + 1 - (m - 1) = (k + 1 - m) + 1 by omega]
              dsimp only [iterTwoReach]
              simp only [stepTwoReach, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq,
                List.any_eq_true, hasTwoEdgeB_iff]
              exact ⟨mem_allLitList x, Or.inr ⟨a, ha, hpx.1⟩⟩
            exact ih x (m - 1) (by simp only [List.length_cons] at hm; omega) (by omega) ha' hpx.2
      exact hgen (b :: rest) src (k + 1) hk le_rfl (by rw [Nat.sub_self]; simp [iterTwoReach]) hpath

/-- Exact `O(n^2 + n · |Φ|)` computable `2`-SAT implication-graph refuter:
returns `!(Φ.isEmpty)` when `K = 0`, checks implication-graph contradiction cycles on
`ksatToTwoCNF Φ` when `1 ≤ K ≤ 2`, and conservatively returns `false` when `K ≥ 3`. -/
def twoSATGraphRefuter {n K : Nat} (Φ : KSATInstance n K) : Bool :=
  if K = 0 then !(Φ.isEmpty)
  else if K ≤ 2 then
    let G := ksatToTwoCNF Φ
    (List.finRange n).any fun v =>
      decide (⟨v, false⟩ ∈ twoReachFrom G ⟨v, true⟩) &&
      decide (⟨v, true⟩ ∈ twoReachFrom G ⟨v, false⟩)
  else false

/-- Soundness of `twoSATGraphRefuter` for ALL `n, K`: returns `false` on every satisfiable instance. -/
theorem twoSATGraphRefuter_sound {n K : Nat} (Φ : KSATInstance n K)
    (hsat : ∃ a : Fin n → Bool, ∀ C ∈ Φ, evalKSATClause a C = true) :
    twoSATGraphRefuter Φ = false := by
  obtain ⟨a, ha⟩ := hsat
  dsimp only [twoSATGraphRefuter]
  split_ifs with hK0 hK2
  · subst hK0
    cases Φ with
    | nil => rfl
    | cons C _ =>
        have hC := ha C List.mem_cons_self
        simp [evalKSATClause] at hC
  · rw [Bool.eq_false_iff]
    intro hall
    rcases List.any_eq_true.mp hall with ⟨v, _, hv⟩
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hv
    have hTF := iterTwoReach_sound (ksatToTwoCNF Φ) ⟨v, true⟩ (2 * n) ⟨v, false⟩ hv.1
    have hFT := iterTwoReach_sound (ksatToTwoCNF Φ) ⟨v, false⟩ (2 * n) ⟨v, true⟩ hv.2
    have hG : (twoCNFToCNF (ksatToTwoCNF Φ)).eval a = true :=
      (ksatToTwoCNF_eval_iff (by omega) hK2 Φ a).mpr ha
    have himp : ∀ ⦃x y : Lit n⦄,
        TwoReach (ksatToTwoCNF Φ) x y → x.eval a = true → y.eval a = true := by
      intro x y hxy
      induction hxy with
      | refl => exact id
      | @tail b c _ hbc ih =>
          intro hx
          have hb := ih hx
          have hclause : ∀ p ∈ ksatToTwoCNF Φ, (twoClauseToClause p).eval a = true := fun p hp =>
            (PigeonholeTreeResolution.CNF.eval_eq_true_iff _ a).mp hG _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
          rcases hbc with hm | hm <;>
            (have hev := hclause _ hm
             simp only [twoClauseToClause, PigeonholeTreeResolution.Clause.eval, List.any_cons,
               List.any_nil, Bool.or_false] at hev
             dsimp only [litNeg, PigeonholeTreeResolution.Lit.eval] at hev hb ⊢
             cases hs : b.sign <;> cases ha_v : a b.var <;>
               simp [hs, ha_v] at hb hev ⊢ <;> exact hev)
    cases hv_a : a v
    · have ht := himp hFT (by simp [PigeonholeTreeResolution.Lit.eval, hv_a])
      simp only [PigeonholeTreeResolution.Lit.eval, hv_a] at ht
      cases ht
    · have hf := himp hTF (by simp [PigeonholeTreeResolution.Lit.eval, hv_a])
      simp only [PigeonholeTreeResolution.Lit.eval, hv_a] at hf
      cases hf
  · rfl

/-- Completeness of `twoSATGraphRefuter` for `K ≤ 2`: accepts every unsatisfiable `≤ 2`-SAT instance. -/
theorem twoSATGraphRefuter_of_unsat_le_two {n K : Nat} (hK : K ≤ 2) (Φ : KSATInstance n K)
    (hunsat : ¬ ∃ a : Fin n → Bool, ∀ C ∈ Φ, evalKSATClause a C = true) :
    twoSATGraphRefuter Φ = true := by
  dsimp only [twoSATGraphRefuter]
  split_ifs with hK0
  · subst hK0
    cases Φ with
    | nil =>
        exfalso
        exact hunsat ⟨fun _ => false, fun C hC => nomatch hC⟩
    | cons _ _ => rfl
  · have hG_unsat : (twoCNFToCNF (ksatToTwoCNF Φ)).Unsatisfiable := by
      intro a
      rw [Bool.eq_false_iff]
      intro htrue
      exact hunsat ⟨a, (ksatToTwoCNF_eval_iff (by omega) hK Φ a).mp htrue⟩
    obtain ⟨v, hTF, hFT⟩ := twoCNF_unsat_exists_contradiction_var _ hG_unsat
    obtain ⟨r1, hnd1, hp1, he1⟩ := twoReach_exists_nodup_path hTF
    obtain ⟨r2, hnd2, hp2, he2⟩ := twoReach_exists_nodup_path hFT
    have hlen1 : r1.length ≤ 2 * n := by
      have hsub := hnd1.length_le_card
      rw [card_lit] at hsub
      simp only [List.length_cons] at hsub; omega
    have hlen2 : r2.length ≤ 2 * n := by
      have hsub := hnd2.length_le_card
      rw [card_lit] at hsub
      simp only [List.length_cons] at hsub; omega
    refine List.any_eq_true.mpr ⟨v, List.mem_finRange v, ?_⟩
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    exact ⟨he1 ▸ iterTwoReach_complete (ksatToTwoCNF Φ) ⟨v, true⟩ r1 (2 * n) hlen1 hp1,
      he2 ▸ iterTwoReach_complete (ksatToTwoCNF Φ) ⟨v, false⟩ r2 (2 * n) hlen2 hp2⟩

/-- **Refutation of `FeigeDSSRandomKSATRefutationHypothesis` for ALL `K ≤ 2` (`not_feigeDSS_of_K_le_two`):**
Any efficient-refuter predicate permitting `twoSATGraphRefuter` is refuted at EVERY `K ≤ 2`,
`invRate ≥ 1`, and unsatisfiable `RandomPool`. -/
theorem not_feigeDSS_of_K_le_two {n K invRate : Nat} (hK : K ≤ 2) (hr : 1 ≤ invRate)
    (IsEffRefuter : (KSATInstance n K → Bool) → Prop)
    (hEff : IsEffRefuter twoSATGraphRefuter) (RandomPool : List (KSATInstance n K))
    (hunsat : ∀ Φ ∈ RandomPool, ¬ ∃ a : Fin n → Bool, ∀ C ∈ Φ, evalKSATClause a C = true) :
    ¬ FeigeDSSRandomKSATRefutationHypothesis n K IsEffRefuter RandomPool invRate := by
  intro hHyp
  have hlt := hHyp twoSATGraphRefuter hEff twoSATGraphRefuter_sound
  have hfilt : RandomPool.filter twoSATGraphRefuter = RandomPool :=
    List.filter_eq_self.mpr fun Φ hΦ => twoSATGraphRefuter_of_unsat_le_two hK Φ (hunsat Φ hΦ)
  rw [hfilt] at hlt
  have hle : RandomPool.length ≤ invRate * RandomPool.length :=
    le_mul_of_one_le_left (Nat.zero_le _) hr
  exact Nat.not_lt_of_ge hle hlt

/-- **Refutation of `XORLogRankConjecture 0 p`:**
`andFn 1` requires communication cost `≥ 1`, contradicting `0 * (log₂ rank + 1)^p = 0`. -/
theorem not_xorLogRank_C_zero (p : Nat) : ¬ XORLogRankConjecture 0 p := by
  intro h
  have hcc := h (PNP.HHLXORProtocolToPDTReduction.andFn 1)
  rw [Nat.zero_mul] at hcc
  have h1 := xor_communication_structure_package.witness_and 1 |>.2.2.2.2.2 0 hcc
  omega

/-- **Refutation of `XORLogRankPDTConjecture 0 p`:** -/
theorem not_xorLogRankPDT_C_zero (p : Nat) : ¬ XORLogRankPDTConjecture 0 p := by
  intro h
  have hpdt := h (PNP.HHLXORProtocolToPDTReduction.andFn 1)
  rw [Nat.zero_mul] at hpdt
  have h1 := xor_communication_structure_package.witness_and 1 |>.2.2.2.2.1 0 hpdt
  omega

/-- **Refutation of `XORLogRankConjecture C 0`:**
At `p = 0`, the bound degenerates to constant `C`, refuted by `andFn (C + 1)`. -/
theorem not_xorLogRank_p_zero (C : Nat) : ¬ XORLogRankConjecture C 0 := by
  intro h
  have hcc := h (PNP.HHLXORProtocolToPDTReduction.andFn (C + 1))
  rw [Nat.pow_zero, Nat.mul_one] at hcc
  have hle := xor_communication_structure_package.witness_and (C + 1) |>.2.2.2.2.2 C hcc
  omega

/-- **Refutation of `XORLogRankPDTConjecture C 0`:** -/
theorem not_xorLogRankPDT_p_zero (C : Nat) : ¬ XORLogRankPDTConjecture C 0 := by
  intro h
  have hpdt := h (PNP.HHLXORProtocolToPDTReduction.andFn (C + 1))
  rw [Nat.pow_zero, Nat.mul_one] at hpdt
  have hle := xor_communication_structure_package.witness_and (C + 1) |>.2.2.2.2.1 C hpdt
  omega

end Feige3SATAndConjectures

/-! ## Section 4: Ungrounded Time Models, Damped `ROBP` PRGs, and Oracle `𝚫ᴬ₁` Scope -/

section TimeModelsAndFK18AndOracleDelta1

open PNP.IPZSERFReductionsAndETHSETH
open PNP.BHKK07CDLMNOPSW16SubsetSETHCore
open PNP.PaleyWeilThresholdAndKBicliqueCore
open PNP.Williams16MASETHBatchEvalAndUPITCore
open PNP.UnorderedROBPFourierGrowthCore
open PNP.NisanZuckermanExtractorCore (unifDist)
open PNP.NisanZuckermanBlockSourcePRG (ROBP robpRunFrom robpEval)
open PNP.GMRTV12PseudorandomRestrictCore (PermROBP PermROBP.eval)
open PNP.OracleCircuit PNP.OracleCircuitVerifier PNP.OracleCounterexample
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping

/-- Empty abstract `TimeModel` (`Decides` and `Computes` identically `False`). -/
def emptyTimeModel : TimeModel where
  Decides _ _ := False
  Computes _ _ := False
  decides_mono h _ := h
  computes_mono h _ := h
  oracle h _ _ := h
  computes_bind h _ := h

/-- Omniscient abstract `TimeModel` (`Decides` and `Computes` identically `True`). -/
def oracleAllTimeModel : TimeModel where
  Decides _ _ := True
  Computes _ _ := True
  decides_mono h _ := h
  computes_mono h _ := h
  oracle _ _ _ := trivial
  computes_bind _ _ := trivial

/-- `ETH` holds vacuously in `emptyTimeModel`. -/
theorem eth_emptyTimeModel : ETH emptyTimeModel := by
  intro hsub
  obtain ⟨_, _, hdec⟩ := hsub 1 le_rfl
  exact hdec

/-- `SETH` holds vacuously in `emptyTimeModel`. -/
theorem seth_emptyTimeModel : SETH emptyTimeModel :=
  fun _ _ => ⟨3, fun ⟨_, _, hdec⟩ => hdec⟩

/-- Every `ParamProblem` lies in `InP` and `SubExp` in `oracleAllTimeModel`, refuting `ETH` and `SETH`. -/
theorem oracleAllTimeModel_collapses :
    (∀ A : ParamProblem, InP oracleAllTimeModel A ∧ SubExp oracleAllTimeModel A) ∧
    ¬ ETH oracleAllTimeModel ∧ ¬ SETH oracleAllTimeModel := by
  have hall : ∀ A : ParamProblem, InP oracleAllTimeModel A ∧ SubExp oracleAllTimeModel A := by
    intro A
    have hp : InP oracleAllTimeModel A := ⟨fun _ => 0, 0, 0, fun _ => Nat.zero_le _, trivial⟩
    exact ⟨hp, subExp_of_inP hp⟩
  refine ⟨hall, fun heth => heth (hall (kSAT 3)).2, fun hseth => ?_⟩
  obtain ⟨k, hk⟩ := hseth 1 le_rfl
  exact hk ⟨fun _ => 0, ⟨0, 0, fun _ => by simp⟩, trivial⟩

/-- Empty abstract `CountTimeModel` (`ComputesCount` identically `False`). -/
def emptyCountTimeModel : CountTimeModel where
  base := emptyTimeModel
  ComputesCount _ _ := False
  toDecision_decides h := False.elim h
  toParity_decides h := False.elim h
  reduce_count h _ _ := False.elim h

/-- Omniscient abstract `CountTimeModel` (`ComputesCount` identically `True`). -/
def oracleAllCountTimeModel : CountTimeModel where
  base := oracleAllTimeModel
  ComputesCount _ _ := True
  toDecision_decides _ := trivial
  toParity_decides _ := trivial
  reduce_count _ _ _ := trivial

/-- `#SETH` holds in `emptyCountTimeModel` and fails in `oracleAllCountTimeModel`. -/
theorem countTimeModel_vacuous_split :
    SharpSETH emptyCountTimeModel ∧ ¬ SharpSETH oracleAllCountTimeModel := by
  refine ⟨fun _ _ => ⟨3, fun ⟨_, _, h⟩ => h⟩, fun h => ?_⟩
  obtain ⟨k, hk⟩ := h 1 le_rfl
  exact hk ⟨fun _ => 0, ⟨0, 0, fun _ => by simp⟩, trivial⟩

/-- Empty abstract `RandomizedTimeModel`. -/
def emptyRandTimeModel : RandomizedTimeModel where
  Det := emptyTimeModel
  DecidesRand _ _ := False
  ComputesRand _ _ := False
  det_implies_rand h := h
  decides_mono h _ := h
  computes_mono h _ := h
  oracle h _ _ := h
  computes_bind h _ := h

/-- Omniscient abstract `RandomizedTimeModel`. -/
def oracleAllRandTimeModel : RandomizedTimeModel where
  Det := oracleAllTimeModel
  DecidesRand _ _ := True
  ComputesRand _ _ := True
  det_implies_rand _ := trivial
  decides_mono _ _ := trivial
  computes_mono _ _ := trivial
  oracle _ _ _ := trivial
  computes_bind _ _ := trivial

/-- `rETH` holds in `emptyRandTimeModel` and fails in `oracleAllRandTimeModel`. -/
theorem randTimeModel_vacuous_split :
    rETH emptyRandTimeModel ∧ ¬ rETH oracleAllRandTimeModel := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨_, _, hd⟩ := h 1 le_rfl
    exact hd
  · exact h fun b hb => ⟨fun _ => 0, ⟨0, 0, fun _ => by rw [zero_pow (by omega)]; exact Nat.zero_le _⟩, trivial⟩

/-- Empty abstract `NTimeModel`. -/
def emptyNTimeModel : NTimeModel where
  InNTimeSAT _ _ _ := False
  UPITInSubQuad _ := False
  upit_to_kunsat_compression _ _ h := False.elim h
  ntime_mono _ _ _ _ _ _ _ _ h := h

/-- Omniscient abstract `NTimeModel`. -/
def oracleAllNTimeModel : NTimeModel where
  InNTimeSAT _ _ _ := True
  UPITInSubQuad _ := True
  upit_to_kunsat_compression _ _ _ _ := trivial
  ntime_mono _ _ _ _ _ _ _ _ _ := trivial

/-- `NSETH` holds in `emptyNTimeModel` and fails in `oracleAllNTimeModel`. -/
theorem nTimeModel_vacuous_split :
    NSETH emptyNTimeModel ∧ ¬ NSETH oracleAllNTimeModel := by
  refine ⟨fun _ _ => ⟨3, id⟩, fun h => ?_⟩
  obtain ⟨_, hk⟩ := h 1 le_rfl
  exact hk trivial

private def parityROBP {W n : Nat} (hW : 2 ≤ W) (S : Finset (Fin n)) : ROBP W n where
  start := ⟨0, by omega⟩
  step i s b :=
    if (i ∈ S && b) then
      if s.1 = 0 then ⟨1, by omega⟩
      else if s.1 = 1 then ⟨0, by omega⟩
      else s
    else s
  acc s := decide (s.1 = 1)

private def paritySign {W : Nat} (s : Fin W) : ℝ :=
  if s.1 = 1 then -1 else 1

private def parityStepChar {n : Nat} (S : Finset (Fin n)) (i : Fin n) (b : Bool) : ℝ :=
  if i ∈ S then boolSign b else 1

private theorem parityROBP_run_inv {W n : Nat} (hW : 2 ≤ W) (S : Finset (Fin n))
    (x : Fin n → Bool) :
    ∀ (m : Nat) (hm : 0 + m ≤ n),
      (robpRunFrom (parityROBP hW S) ⟨0, by omega⟩ 0 m hm
        (fun i => x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (by omega)⟩)).1 < 2 ∧
      paritySign (robpRunFrom (parityROBP hW S) ⟨0, by omega⟩ 0 m hm
        (fun i => x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (by omega)⟩)) =
        ∏ i : Fin m, parityStepChar S ⟨i.1, Nat.lt_of_lt_of_le i.isLt (by omega)⟩
          (x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (by omega)⟩)
  | 0, _ => by
      simp [robpRunFrom, paritySign]
  | m + 1, hm => by
      have ih := parityROBP_run_inv hW S x m (by omega)
      set st := robpRunFrom (parityROBP hW S) ⟨0, by omega⟩ 0 m (by omega)
        (fun i => x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (by omega)⟩)
      have hrun : robpRunFrom (parityROBP hW S) ⟨0, by omega⟩ 0 (m + 1) hm
            (fun i => x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (by omega)⟩) =
          (parityROBP hW S).step ⟨0 + m, by omega⟩ st (x ⟨m, by omega⟩) := rfl
      have hidx : (⟨0 + m, by omega⟩ : Fin n) = ⟨m, by omega⟩ := Fin.ext (Nat.zero_add m)
      have hst_lt : st.1 < 2 := ih.1
      have hstep :
          ((parityROBP hW S).step ⟨m, by omega⟩ st (x ⟨m, by omega⟩)).1 < 2 ∧
          paritySign ((parityROBP hW S).step ⟨m, by omega⟩ st (x ⟨m, by omega⟩)) =
            paritySign st * parityStepChar S ⟨m, by omega⟩ (x ⟨m, by omega⟩) := by
        dsimp only [parityROBP]
        by_cases hmS : (⟨m, by omega⟩ : Fin n) ∈ S <;> cases hx : x ⟨m, by omega⟩ <;>
          rcases (by omega : st.1 = 0 ∨ st.1 = 1) with h0 | h1
        all_goals
          first
          | simp [parityStepChar, paritySign, boolSign, hmS, h0]
          | simp [parityStepChar, paritySign, boolSign, hmS, h1]
      rw [hrun, hidx]
      refine ⟨hstep.1, ?_⟩
      rw [hstep.2, ih.2, Fin.prod_univ_castSucc]
      rfl

private def parityPermROBP {W n : Nat} (hW : 2 ≤ W) (S : Finset (Fin n)) : PermROBP W n where
  order := Equiv.refl (Fin n)
  prog := parityROBP hW S

private theorem parityPermROBP_boolToReal {W n : Nat} (hW : 2 ≤ W) (S : Finset (Fin n))
    (x : Fin n → Bool) :
    boolToReal ((parityPermROBP hW S).eval x) = (1 - fourierChar S x) / 2 := by
  have hrun := parityROBP_run_inv hW S x n (by omega)
  have hx_eq : (fun i : Fin n => x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (by omega)⟩) = x :=
    funext fun _ => rfl
  rw [hx_eq] at hrun
  set final := robpRunFrom (parityROBP hW S) ⟨0, by omega⟩ 0 n (by omega) x
  have hprod : (∏ i : Fin n, parityStepChar S i (x i)) = fourierChar S x := by
    unfold fourierChar parityStepChar
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hev : (parityPermROBP hW S).eval x = decide (final.1 = 1) := rfl
  have hlt := hrun.1
  have hsg := hrun.2.trans hprod
  rw [hev]
  rcases (by omega : final.1 = 0 ∨ final.1 = 1) with h0 | h1
  · simp [paritySign, h0, boolToReal] at hsg ⊢
    linarith
  · simp [paritySign, h1, boolToReal] at hsg ⊢
    linarith

private theorem empirical_density_expect {α β : Type} [Fintype α] [Nonempty α] [Fintype β]
    [DecidableEq α] (prg : β → α) (g : α → ℝ) :
    uniformExpect (fun x =>
        (Fintype.card α : ℝ) * (Fintype.card β : ℝ)⁻¹ *
          ((Finset.univ.filter fun sd : β => prg sd = x).card : ℝ) * g x) =
      (Fintype.card β : ℝ)⁻¹ * ∑ sd : β, g (prg sd) := by
  have hcard_pos : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold uniformExpect
  have hsum_fiber : ∑ x : α,
      ((Finset.univ.filter fun sd : β => prg sd = x).card : ℝ) * g x =
      ∑ sd : β, g (prg sd) := by
    have hrw : ∀ x : α,
        ((Finset.univ.filter fun sd : β => prg sd = x).card : ℝ) * g x =
          ∑ sd : β, (if prg sd = x then g (prg sd) else 0) := by
      intro x
      rw [Finset.card_filter]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun sd _ => ?_
      by_cases hp : prg sd = x <;> simp [hp]
    simp_rw [hrw]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun sd _ => ?_
    simp
  have hfac : ∀ x : α,
      (Fintype.card α : ℝ) * (Fintype.card β : ℝ)⁻¹ *
        ((Finset.univ.filter fun sd : β => prg sd = x).card : ℝ) * g x =
      ((Fintype.card α : ℝ) * (Fintype.card β : ℝ)⁻¹) *
        (((Finset.univ.filter fun sd : β => prg sd = x).card : ℝ) * g x) := fun _ => by ring
  simp_rw [hfac, ← Finset.mul_sum, hsum_fiber]
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hcard_pos, one_mul]

private theorem image_card_lt_of_seed_lt {K n : Nat} (hKn : K < n)
    (prg : (Fin K → Bool) → Fin n → Bool) :
    (Finset.univ.image prg).card < (Finset.univ : Finset (Fin n → Bool)).card := by
  have h1 : (Finset.univ.image prg).card ≤ (Finset.univ : Finset (Fin K → Bool)).card :=
    Finset.card_image_le
  have h2 : (Finset.univ : Finset (Fin K → Bool)).card = 2 ^ K := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have h3 : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [h3]
  exact lt_of_le_of_lt (h1.trans_eq h2) (Nat.pow_lt_pow_right Nat.one_lt_two hKn)

/-- **Refutation of `FK18DampedPRGSpec W 0` (`invEps = 0`) for Every Width `W ≥ 2`:**
At `n = 6000`, `fk18SeedLen 6000 W 0 = 4913 < 6000`; exact `boolToReal` agreement on width-`2`
parity `PermROBP`s forces all empirical Fourier coefficients to match the constant `1`, which via
`fourier_inversion` contradicts the existence of a string outside the range of `prg`. -/
theorem not_fk18DampedPRGSpec_invEps_zero {W : Nat} (hW : 2 ≤ W) :
    ¬ FK18DampedPRGSpec W 0 := by
  intro hSpec
  obtain ⟨prg, hprg⟩ := hSpec 6000 (by omega)
  have hseed : fk18SeedLen 6000 W 0 = 4913 := by
    have hclog_le : Nat.clog 2 6002 ≤ 13 :=
      (Nat.clog_le_iff_le_pow (by omega)).mpr (by norm_num)
    have hclog_ge : 13 ≤ Nat.clog 2 6002 := by
      by_contra hlt
      have h12 : 6002 ≤ 2 ^ 12 := (Nat.clog_le_iff_le_pow (by omega)).mp (by omega)
      norm_num at h12
    have hclog : Nat.clog 2 6002 = 13 := Nat.le_antisymm hclog_le hclog_ge
    simp only [fk18SeedLen, Nat.mul_zero, Nat.add_zero, hclog]
    norm_num
  let mu : (Fin 6000 → Bool) → ℝ := fun x =>
    (Fintype.card (Fin 6000 → Bool) : ℝ) *
      (Fintype.card (Fin (fk18SeedLen 6000 W 0) → Bool) : ℝ)⁻¹ *
      ((Finset.univ.filter fun sd : Fin (fk18SeedLen 6000 W 0) → Bool => prg sd = x).card : ℝ)
  have hmu_expect : ∀ g : (Fin 6000 → Bool) → ℝ,
      uniformExpect (fun x => mu x * g x) =
        uniformExpect (fun sd : Fin (fk18SeedLen 6000 W 0) → Bool => g (prg sd)) := by
    intro g
    exact empirical_density_expect prg g
  have hmu_one : uniformExpect mu = 1 := by
    have h := hmu_expect (fun _ => 1)
    simp only [mul_one, uniformExpect_const] at h
    exact h
  have hfc : ∀ S : Finset (Fin 6000),
      fourierCoeff mu S = fourierCoeff (fun _ : Fin 6000 → Bool => (1 : ℝ)) S := by
    intro S
    have habs := hprg (parityPermROBP hW S)
    rw [distExpectR_unifDist] at habs
    simp only [Nat.cast_zero, div_zero] at habs
    have heq : uniformExpect (fun sd => boolToReal ((parityPermROBP hW S).eval (prg sd))) =
        uniformExpect (fun x => boolToReal ((parityPermROBP hW S).eval x)) :=
      sub_eq_zero.mp (abs_nonpos_iff.mp habs)
    simp_rw [parityPermROBP_boolToReal] at heq
    have hlhs : uniformExpect (fun sd => (1 - fourierChar S (prg sd)) / 2) =
        (1 - fourierCoeff mu S) / 2 := by
      rw [← hmu_expect (fun x => (1 - fourierChar S x) / 2)]
      have hrw : (fun x : Fin 6000 → Bool => mu x * ((1 - fourierChar S x) / 2)) =
          fun x => (1 / 2 : ℝ) * (mu x - mu x * fourierChar S x) := by
        funext x; ring
      rw [hrw, uniformExpect_mul_const, uniformExpect_sub, hmu_one]
      change (1 / 2 : ℝ) * (1 - fourierCoeff mu S) = (1 - fourierCoeff mu S) / 2
      ring
    have hrhs : uniformExpect (fun x : Fin 6000 → Bool => (1 - fourierChar S x) / 2) =
        (1 - fourierCoeff (fun _ : Fin 6000 → Bool => (1 : ℝ)) S) / 2 := by
      have hrw : (fun x : Fin 6000 → Bool => (1 - fourierChar S x) / 2) =
          fun x => (1 / 2 : ℝ) * (1 - 1 * fourierChar S x) := by
        funext x; ring
      rw [hrw, uniformExpect_mul_const, uniformExpect_sub, uniformExpect_const]
      change (1 / 2 : ℝ) * (1 - fourierCoeff (fun _ => 1) S) =
        (1 - fourierCoeff (fun _ => 1) S) / 2
      ring
    linarith [hlhs, hrhs, heq]
  have hmu_pt : ∀ y : Fin 6000 → Bool, mu y = 1 := by
    intro y
    calc
      mu y = ∑ S : Finset (Fin 6000), fourierCoeff mu S * fourierChar S y :=
          (fourier_inversion mu y).symm
      _ = ∑ S : Finset (Fin 6000),
            fourierCoeff (fun _ : Fin 6000 → Bool => (1 : ℝ)) S * fourierChar S y := by
          refine Finset.sum_congr rfl fun S _ => by rw [hfc S]
      _ = 1 := fourier_inversion (fun _ : Fin 6000 → Bool => (1 : ℝ)) y
  have hcard_lt : (Finset.univ.image prg).card < (Finset.univ : Finset (Fin 6000 → Bool)).card :=
    image_card_lt_of_seed_lt (by rw [hseed]; decide) prg
  obtain ⟨y, _, hy_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  have hfilt_empty : Finset.univ.filter
      (fun sd : Fin (fk18SeedLen 6000 W 0) → Bool => prg sd = y) = ∅ := by
    ext sd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hsd
    exact hy_not (Finset.mem_image.mpr ⟨sd, Finset.mem_univ sd, hsd⟩)
  have hmu0 : mu y = 0 := by
    dsimp only [mu]
    rw [hfilt_empty, Finset.card_empty, Nat.cast_zero, mul_zero]
  linarith [hmu_pt y, hmu0]

/-- **Trivial `FK18DampedPRGSpec` Regime for Small Lengths `n ≤ 125`:**
Because `fk18SeedLen n W invEps ≥ 125 ≥ n`, raw coordinate projection achieves exact `0` error. -/
theorem fk18DampedPRGSpec_trivial_small_n {n W invEps : Nat} (hn : n ≤ 125) :
    ∃ prg : (Fin (fk18SeedLen n W invEps) → Bool) → Fin n → Bool,
      ∀ B : PermROBP W n,
        |distExpectR (unifDist (Fin (fk18SeedLen n W invEps) → Bool))
              (fun seed => boolToReal (B.eval (prg seed))) -
            uniformExpect (fun x => boolToReal (B.eval x))| ≤ (1 : ℝ) / (invEps : ℝ) := by
  set S := fk18SeedLen n W invEps
  have hlog : 1 ≤ Nat.clog 2 (n + W * invEps + 2) := by
    by_contra hlt
    have h1 : n + W * invEps + 2 ≤ 2 ^ 0 := (Nat.clog_le_iff_le_pow (by omega)).mp (by omega)
    omega
  have hS : n ≤ S := by
    have hp : 5 ^ 3 ≤ (Nat.clog 2 (n + W * invEps + 2) + 4) ^ 3 :=
      Nat.pow_le_pow_left (by omega) 3
    change n ≤ (Nat.clog 2 (n + W * invEps + 2) + 4) ^ 3
    omega
  let prg : (Fin S → Bool) → Fin n → Bool := fun sd i => sd ⟨i.1, Nat.lt_of_lt_of_le i.isLt hS⟩
  refine ⟨prg, fun B => ?_⟩
  let eqv : (Fin S → Bool) ≃ (Fin n → Bool) × (Fin (S - n) → Bool) :=
    { toFun := fun sd => (prg sd, fun j => sd ⟨n + j.1, by omega⟩)
      invFun := fun p k => if hk : k.1 < n then p.1 ⟨k.1, hk⟩ else p.2 ⟨k.1 - n, by omega⟩
      left_inv := fun sd => by
        funext k
        dsimp only [prg]
        split_ifs with hk
        · rfl
        · congr 1; exact Fin.ext (by dsimp only; omega)
      right_inv := fun p => by
        ext i
        · dsimp only [prg]; simp [i.isLt]
        · have hj : ¬ n + i.1 < n := by omega
          simp only [hj, ↓reduceDIte]
          exact congrArg p.2 (Fin.ext (by dsimp only; omega)) }
  have hsum : (∑ sd : Fin S → Bool, boolToReal (B.eval (prg sd))) =
      (Fintype.card (Fin (S - n) → Bool) : ℝ) *
        ∑ x : Fin n → Bool, boolToReal (B.eval x) := by
    have hcomp : (∑ sd : Fin S → Bool, boolToReal (B.eval (prg sd))) =
        ∑ p : (Fin n → Bool) × (Fin (S - n) → Bool), boolToReal (B.eval p.1) :=
      Fintype.sum_equiv eqv _ _ (fun _ => rfl)
    rw [hcomp, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum]
  have hcards : (Fintype.card (Fin S → Bool) : ℝ) =
      (Fintype.card (Fin n → Bool) : ℝ) * (Fintype.card (Fin (S - n) → Bool) : ℝ) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rw [← pow_add, Nat.add_sub_of_le hS]
  have hrem_ne : (Fintype.card (Fin (S - n) → Bool) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hex : distExpectR (unifDist (Fin S → Bool)) (fun sd => boolToReal (B.eval (prg sd))) =
      uniformExpect (fun x => boolToReal (B.eval x)) := by
    rw [distExpectR_unifDist]
    unfold uniformExpect
    rw [hsum, hcards, mul_inv]
    calc
      ((Fintype.card (Fin n → Bool) : ℝ)⁻¹ * (Fintype.card (Fin (S - n) → Bool) : ℝ)⁻¹) *
          ((Fintype.card (Fin (S - n) → Bool) : ℝ) *
            ∑ x : Fin n → Bool, boolToReal (B.eval x))
          = ((Fintype.card (Fin (S - n) → Bool) : ℝ)⁻¹ *
              (Fintype.card (Fin (S - n) → Bool) : ℝ)) *
              ((Fintype.card (Fin n → Bool) : ℝ)⁻¹ *
                ∑ x : Fin n → Bool, boolToReal (B.eval x)) := by ring
      _ = (Fintype.card (Fin n → Bool) : ℝ)⁻¹ *
            ∑ x : Fin n → Bool, boolToReal (B.eval x) := by
            rw [inv_mul_cancel₀ hrem_ne, one_mul]
  rw [hex, _root_.sub_self, abs_zero]
  positivity

/-- Always-true `𝚺ᴬ₁` oracle predicate, demonstrating non-vacuous filtering in
`OracleCircuitVerifier.OracleDelta1Hypothesis`. -/
def alwaysTrueSigma : 𝚺ᴬ₁.Semisentence 1 := .mkSigma “q. q = q”

/-- **Vacuity Rejection for `OracleDelta1Hypothesis`:**
Passing inconsistent always-true `𝚺ᴬ₁` bounds `(alwaysTrueSigma, alwaysTrueSigma)` refutes
`OracleDelta1Hypothesis O alwaysTrueSigma alwaysTrueSigma` in `Nat` for EVERY oracle formula `O`,
proving that `OracleDelta1Hypothesis` is genuinely restrictive (`counterexampleOracle_delta1_nat`
supplies the real `𝚫ᴬ₁` witness). -/
theorem oracleDelta1Hypothesis_not_alwaysTrue (O : ArithmeticSemisentence 1) :
    ¬ (OracleDelta1Hypothesis O alwaysTrueSigma alwaysTrueSigma).Evalb (M := Nat) ![] := by
  intro hΔ
  have hq := (oracleDelta1Hypothesis_eval (V := Nat) O alwaysTrueSigma alwaysTrueSigma).mp hΔ
    (0 : Nat) (WordNormalization.word_zero (V := Nat))
  have htr : alwaysTrueSigma.val.Evalb (M := Nat) ![(0 : Nat)] := by
    unfold alwaysTrueSigma
    simp [Bounding.HierarchySymbol.Semiformula.val_mkSigma]
  have hO : O.Evalb (M := Nat) ![(0 : Nat)] := hq.1.mpr htr
  have hnO : ¬ O.Evalb (M := Nat) ![(0 : Nat)] := hq.2.mpr htr
  exact hnO hO

/-- **Constructive Non-Vacuity Witness for `OracleDelta1Hypothesis`:**
Exports both the standard-model `𝚫ᴬ₁` correctness proof (`counterexampleOracle_delta1_nat`)
and the `Peano` provability theorem (`pa_counterexampleOracle_delta1`) for `counterexampleOracleDef`. -/
theorem oracleDelta1Hypothesis_nonvacuous_witness :
    (OracleDelta1Hypothesis counterexampleOracleDef
      counterexampleOraclePos counterexampleOracleNeg).Evalb (M := Nat) ![] ∧
    Nonempty (Peano ⊢ OracleDelta1Hypothesis counterexampleOracleDef
      counterexampleOraclePos counterexampleOracleNeg) :=
  ⟨counterexampleOracle_delta1_nat, ⟨pa_counterexampleOracle_delta1⟩⟩

end TimeModelsAndFK18AndOracleDelta1

end PNP.NonStreamingHypothesisRefutationsCore
