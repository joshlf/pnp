/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.JKZ25LinearHashPotentialCore
import PNP.JKZ25DoublingMartingaleTailCore
import PNP.JKZ25TwoSidedBlanketingTheorem
import PNP.BalancedAllocationsLayeredInductionCore
import PNP.BCP83MarkovLogSpaceCore
import PNP.HeytingFPBinaryBridge
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Linear Hashing Optimality Atlas (`JKZ '25` STOC 2025 / ECCC TR25-064)

This zero-direct-Mathlib synthesis atlas unifies our complete formalization of Michael Jaber,
Vinayak M. Kumar, and David Zuckerman, *"Linear Hashing Is Optimal"* (*STOC 2025*,
`doi:10.1145/3717823.3718208`; ECCC `TR25-064`; `doi:10.48550/arXiv.2505.14061`), spanning three
verified core modules:

1. `PNP.JKZ25LinearHashPotentialCore`: `𝔽₂`-linear hash kernel equivalence
   (`surjF2_prob_eq_linIndep_prob`), coset-load potential `Φ_i` (`Lemmas 1–4`, `Claim 1`),
   existential `O(log n / log log n)` bound (`Theorem 6`), quadratic martingale tail (`Lemma 5`
   and tight `Remark 1`), `[JKZ25-E1]` division-by-zero counterexample at `ℓ = 1` (`n = 2`), and
   the repaired `ℓ ≥ 2` warmup linear tail (`Theorem 7`).
2. `PNP.JKZ25DoublingMartingaleTailCore`: Bernoulli/doubling algebra (`Facts 1–2`, `Claims 3–5`),
   strong martingale tail (`Lemma 6` and tight `Remark 2`), `[JKZ25-E2]` fractional-shift
   counterexample and repaired `Theorem 8`, `[JKZ25-E3]` `m ≤ 5` witness and repaired `Theorem 9`
   (`48 / (r - 2)^2`), unconditional zero-padding and non-surjective lifting (`Theorem 10`:
   `49 / (r - 2)^2`), expected max-load (`Theorem 11`: `E[M] ≤ 16 opt(m, n)`), and the headline
   `Theorem 1` (`E[M] ≤ 16 log₂ n / log₂ log₂ n` for `m = n ≥ 4`).
3. `PNP.JKZ25TwoSidedBlanketingTheorem`: `[JKZ25-E5]` 3-state Doob martingale counterexample,
   compensated stride martingale (`compStrideDelta`) via `azuma_hoeffding_martingale`, `[JKZ25-E4]`
   `s = 1 ≤ k*` & `s = 470` counterexamples and `√2` constant repair (`thm12C2`), repaired
   sub-half potential tail (`Lemma 7`), uniform matrix-composition two-sided blanketing
   (`Theorem 12 / Theorem 4`), and bridges to `BalancedAllocationsLayeredInductionCore` (`ABKU '99`),
   `BCP83MarkovLogSpaceCore.ProbLogSpaceMachine`, and `HeytingFPBinaryBridge.BMPolyTimeFn`.

## Structure

- **Section 1:** Concrete errata witnesses (`[JKZ25-E1..E5]`, `thm12_c2_factor_sqrt2_check`).
- **Section 2:** Subspace kernel equivalence, martingale tail core (`Lemmas 5–7`, `Remarks 1–2`,
  `Theorem 8`), and headline optimality theorems (`Theorems 1, 6, 7, 9, 10, 11, 12`).
- **Section 3:** Cross-domain bridges to balanced allocations, `ProbLogSpaceMachine`, and clocked
  `BinaryMachine` transducers.
- **Section 4:** Peano-free classical complexity barriers and bounded-arithmetic unprovability.
- **Section 5:** Strictly isolated Peano-conditional grand barrier capstone.
-/

set_option autoImplicit false

namespace PNP.JKZ25LinearHashingOptimalityAtlas

open scoped BigOperators
open PNP.GZ97ErrorReductionAndUniversalHashCore hiding Word
open PNP.IK10MomentMethodChernoffCore
open PNP.SupermarketMeanFieldDoublyExpTheorem
open PNP.JKZ25LinearHashPotentialCore
open PNP.JKZ25DoublingMartingaleTailCore
open PNP.JKZ25TwoSidedBlanketingTheorem
open PNP.AlgebrizationBarrier
open PNP.NaturalProofsBarrier
open PNP.PichVTC0AndVNC1Unprovability
open PNP.SecondOrderBoundedArith
open PNP.VTC0AndVNC1KPTWitnessing
open PNP.ParisWilkieAC0FregeIndependence
open PNP.ThresholdAndNaturalProofsFrontier hiding Word
open PNP.Depth3TC0AndPRFFrontier hiding Word

/-! ## Section 1: Concrete Errata & Counterexample Showcase (`[JKZ25-E1..E5]`) -/

/-- **Errata & Counterexample Showcase (`jkz25_errata_and_counterexamples_showcase`):**
Packages all five formal errata detections and quantitative separations across `TR25-064`:
1. **`[JKZ25-E1]` (`ℓ = 1, n = 2`):** `log₂(log₂ 2) = 0` and `ln(ln 2) < 0` on `𝔽₂¹` while
   `maxLoad Finset.univ id = 1`, proving why `ℓ ≥ 2` (`n ≥ 4`) is essential in `Theorems 1, 6, 7`.
2. **`[JKZ25-E2]` (Fractional-Shift Bug):** at `t = 129/79, X₀ = 9/8`, `log₂(5 / (t - 1)) < 3 <
   2 * (5 / (t - 1))` and `t^{2^2} - 1 < 35`, refuting naive fractional shift indexing in `Thm 8`.
3. **`[JKZ25-E3]` (`m ≤ 5` Boundary):** `m < 6 * optLoad m ℓ` for every `1 ≤ m ≤ 5` and `ℓ ≥ 1`.
4. **`[JKZ25-E4]` (`Lemma 7` Cutoff, Arithmetic Reversal, & `√2` Factor):**
   deterministic `s = 1 ≤ k*` failure (`X₀ = 99/100, ε = 1/4`), published-constant reversal
   `lem7PublishedC (9999/10000) (1/4) * 2^470 < 7` and `1/128 < 2^(-lem7PublishedC * 2^470)`, and
   `49 / ((7 / √ε + 2) - 2)^2 = ε > ε / 2` vs `49 / (thm12C2 ε - 2)^2 = ε / 2`.
5. **`[JKZ25-E5]` (Doob Martingale Bounded-Differences Counterexample):**
   concrete 3-state Markov chain (`{3/5, 9/10, 0}`, `k* = 6`) satisfying `0 ≤ X_i < 1` and
   `E[X_{i+1} | X_i] ≤ X_i^2` with `|Y₁(9/10) - Y₀| = 1330 / 729 > 1`. -/
theorem jkz25_errata_and_counterexamples_showcase :
    -- (1) [JKZ25-E1] Division-by-zero / negative denominator at ℓ = 1 (n = 2):
    (let n : ℕ := 2;
      Real.logb 2 (Real.logb 2 (n : ℝ)) = 0 ∧
      Real.log (Real.log (n : ℝ)) < 0 ∧
      (let S : Finset (Cube 1) := Finset.univ;
       let h : SurjF2LinearMap 1 1 := ⟨projF2Map le_rfl, projF2Map_surj le_rfl⟩;
       S.card = n ∧
       maxLoad S h.1 = 1 ∧
       16 * Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)) < (maxLoad S h.1 : ℝ) ∧
       2 * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) < (maxLoad S h.1 : ℝ))) ∧
    -- (2) [JKZ25-E2] Fractional-shift counterexample for Theorem 8:
    (let t : ℝ := 129 / 79;
      let X₀ : ℝ := 9 / 8;
      1 < X₀ ∧ 1 + 4 * (X₀ - 1) ≤ t ∧ t ≤ 2 ∧
      Real.logb 2 (5 / (t - 1)) < 3 ∧
      (2 : ℝ) ^ (3 : ℕ) < 2 * (5 / (t - 1)) ∧
      t ^ (2 ^ 2) - 1 < 35) ∧
    -- (3) [JKZ25-E3] m < 6 * optLoad m ℓ for all 1 ≤ m ≤ 5:
    (∀ {m ℓ : ℕ}, 1 ≤ m → m ≤ 5 → 1 ≤ ℓ → (m : ℝ) < 6 * optLoad m ℓ) ∧
    -- (4) [JKZ25-E4] Lemma 7 small-s & arithmetic counterexamples + Theorem 12 C₂ factor-of-√2:
    ((∃ (step : ℝ → ℕ → Unit → ℕ) (w : ℕ → Unit → ℝ) (val : ℝ → ℕ → ℝ),
        let X₀ : ℝ := 99 / 100;
        let ε : ℝ := 1 / 4;
        (∀ i : ℕ, 0 ≤ val X₀ i ∧ val X₀ i < 1 ∧
          val X₀ (i + 1) ≤ val X₀ i ∧ 2 * val X₀ i - 1 ≤ val X₀ (i + 1) ∧
          (∑ c : Unit, w i c * val X₀ (step X₀ i c)) ≤ val X₀ i ^ 2) ∧
        ε ^ 2 / 8 ≤ val X₀ 1 ∧
        trajProb (step X₀) w 1 0
          (fun ω => ε ^ 2 / 8 ≤ val X₀ (runSeqStep (step X₀) 0 ω)) = 1 ∧
        ε < (1 : ℝ)) ∧
      (let X₀ : ℝ := 9999 / 10000;
       let ε : ℝ := 1 / 4;
       let s : ℕ := 470;
       lem7PublishedC X₀ ε * (2 : ℝ) ^ s < 7 ∧
       ε ^ 2 / 8 < (2 : ℝ) ^ (-lem7PublishedC X₀ ε * (2 : ℝ) ^ s)) ∧
      (∀ {ε : ℝ}, 0 < ε →
        49 / ((7 / Real.sqrt ε + 2) - 2) ^ 2 = ε ∧
        ε / 2 < 49 / ((7 / Real.sqrt ε + 2) - 2) ^ 2 ∧
        49 / (thm12C2 ε - 2) ^ 2 = ε / 2)) ∧
    -- (5) [JKZ25-E5] 3-state Doob martingale |Y₁ - Y₀| = 1330 / 729 > 1 counterexample:
    (∃ (step : Fin 3 → Fin 3 → Fin 3) (w : Fin 3 → Fin 3 → ℝ) (val : Fin 3 → ℝ)
        (isS : Fin 3 → Fin 3 → Bool),
      (∀ s : Fin 3, 0 ≤ val s ∧ val s < 1 ∧
        (∑ b : Fin 3, w s b * val (step s b)) ≤ val s ^ 2) ∧
      (∀ s b : Fin 3, isS s b = true ↔ isStrideReal (val s) (val (step s b))) ∧
      (let Y₀ := ∑ ω : Fin 6 → Fin 3,
          trajWeight step w 0 ω * (strideCountFrom step isS 0 ω : ℝ);
       let Y₁ := ∑ ω : Fin 5 → Fin 3,
          trajWeight step w 0 (Fin.cons 2 ω) / (1 / 3 : ℝ) *
            (strideCountFrom step isS 0 (Fin.cons 2 ω) : ℝ);
       Y₀ = 3709 / 729 ∧ Y₁ = 793 / 243 ∧ |Y₁ - Y₀| = 1330 / 729 ∧ 1 < |Y₁ - Y₀|)) :=
  ⟨jkz25_e1_ell_one_div_zero_witness,
   jkz25_e2_frac_shift_counterexample,
   fun hm1 hm5 hℓ => jkz25_e3_small_m_six_opt_gt_m hm1 hm5 hℓ,
   ⟨⟨_, _, _, jkz25_e4_lem7_l1122_counterexample.1⟩,
    jkz25_e4_lem7_l1122_counterexample.2,
    fun hε => thm12_c2_factor_sqrt2_check hε⟩,
   ⟨_, _, _, _, jkz25_e5_doob_martingale_counterexample⟩⟩

/-! ## Section 2: Kernel Equivalence, Martingale Tails, & `JKZ '25` Optimality Landscape -/

/-- **Subspace Kernel Equivalence & Martingale Core (`jkz25_martingale_and_kernel_lemma_core`):**
Bundles the five foundational structural tools underlying `JKZ '25`:
1. Exact kernel-distribution equivalence (`surjF2_prob_eq_linIndep_prob`): uniform surjective
   linear maps `𝔽₂^u → 𝔽₂^ℓ` induce uniformly random `(u - ℓ)`-dimensional subspaces;
2. Quadratic supermartingale tail (`jkz25_lemma5_quad_tail`) and exact 2-state tightness witness
   (`jkz25_remark1_lemma5_tight`);
3. Strong doubling-gap martingale tail (`jkz25_lemma6_strong_tail`), exact tightness witness
   (`jkz25_remark2_lemma6_tight`), and repaired `O(((X₀ - 1)/(t - 1))^2)` tail (`Theorem 8`);
4. Two-sided Azuma–Hoeffding inequality for the compensated stride martingale
   (`compStride_twoSided_azuma`);
5. Repaired `Lemma 7` sub-half potential concentration (`jkz25_lemma7_subhalf_potential_tail`) for
   all `s ≥ lem7KStar X₀ ε + 1`. -/
theorem jkz25_martingale_and_kernel_lemma_core :
    -- (1) Uniform surjective kernel = uniform (u - ℓ)-dim linearly independent subspace:
    (∀ {u ℓ : ℕ} (hℓu : ℓ ≤ u) (P : Finset (Cube u) → Prop) [DecidablePred P],
      let _instS : Nonempty (SurjF2LinearMap u ℓ) := surjF2LinearMap_nonempty hℓu
      let _instL : Nonempty { vs : Fin (u - ℓ) → Cube u // LinIndep vs } :=
        linIndepTuple_nonempty (Nat.sub_le u ℓ)
      probEvent (unifProbDist (SurjF2LinearMap u ℓ)) (fun h => P (kerFinset h.1)) =
        probEvent (unifProbDist { vs : Fin (u - ℓ) → Cube u // LinIndep vs })
          (fun vs => P (spanFinset vs.1))) ∧
    -- (2) Lemma 5 quadratic tail & Remark 1 exact tightness:
    (∀ {S C : Type*} [Fintype C] (step : S → C → S) (w : S → C → ℝ) (val : S → ℝ),
      (∀ s c, 0 ≤ w s c) → (∀ s, ∑ c : C, w s c = 1) →
      ∀ (k : ℕ), 1 ≤ k → ∀ (s₀ : S) {t : ℝ}, 1 < t → 1 ≤ val s₀ →
        (∀ (j : ℕ), j < k → ∀ (pref : Fin j → C), 0 < trajWeight step w s₀ pref →
          let s := runSeqStep step s₀ pref
          (∀ c, 0 < w s c → 1 ≤ val (step s c)) ∧
          ∑ c : C, w s c * val (step s c) ≤ (val s) ^ 2) →
        trajProb step w k s₀ (fun ω => t ^ (2 ^ (k - 1)) ≤ val (runSeqStep step s₀ ω)) ≤
          ((val s₀) ^ 2 - 1) / (t - 1)) ∧
    (∀ {X₀ t : ℝ}, 1 ≤ X₀ → X₀ ^ 2 < t → ∀ (k : ℕ), 1 ≤ k →
      let step : (ℕ × ℝ) → Bool → (ℕ × ℝ) := fun s b =>
        if s.1 = 0 then (1, if b then t else 1) else (s.1 + 1, s.2 ^ 2)
      let p : ℝ := (X₀ ^ 2 - 1) / (t - 1)
      let w : (ℕ × ℝ) → Bool → ℝ := fun s b =>
        if s.1 = 0 then (if b then p else 1 - p) else (if b then 1 else 0)
      (∀ s b, 0 ≤ w s b) ∧ (∀ s, ∑ b : Bool, w s b = 1) ∧
      (∑ b : Bool, w (0, X₀) b * (step (0, X₀) b).2 = X₀ ^ 2) ∧
      trajProb step w k (0, X₀) (fun ω => t ^ (2 ^ (k - 1)) ≤ (runSeqStep step (0, X₀) ω).2) =
        p) ∧
    -- (3) Lemma 6 strong tail, Remark 2 tightness, & Repaired Theorem 8 doubling tail:
    (∀ {S C : Type*} [Fintype C] (step : S → C → S) (w : S → C → ℝ) (val : S → ℝ),
      (∀ s c, 0 ≤ w s c) → (∀ s, ∑ c : C, w s c = 1) →
      ∀ (k : ℕ), 1 ≤ k → ∀ (s₀ : S) {t δ : ℝ}, 0 ≤ δ → 1 + 2 * δ < t →
        (∀ (j : ℕ), j < k → ∀ (pref : Fin j → C), 0 < trajWeight step w s₀ pref →
          let s := runSeqStep step s₀ pref
          (∀ c, 0 < w s c → 1 + (2 : ℝ) ^ (j + 1) * δ ≤ val (step s c)) ∧
          ∑ c : C, w s c * val (step s c) ≤ (val s) ^ 2) →
        trajProb step w k s₀ (fun ω => t ^ (2 ^ (k - 1)) ≤ val (runSeqStep step s₀ ω)) ≤
          1 - ((t - (val s₀) ^ 2) / (t - 1 - 2 * δ)) *
            ∏ i ∈ Finset.Ico 1 k, betaFunc i t δ) ∧
    (∀ {t δ : ℝ}, 0 ≤ δ → 1 + 2 * δ < t → (1 + δ) ^ 2 ≤ t → ∀ (k : ℕ), 1 ≤ k →
      let X₀ : ℝ := 1 + δ;
      ∃ (step : (ℕ × ℝ) → Bool → (ℕ × ℝ)) (w : (ℕ × ℝ) → Bool → ℝ),
        (∀ s b, 0 ≤ w s b) ∧ (∀ s, ∑ b : Bool, w s b = 1) ∧
        (∀ (j : ℕ) (pref : Fin j → Bool), 0 < trajWeight step w (0, X₀) pref →
          let s := runSeqStep step (0, X₀) pref;
          (∀ b, 0 < w s b → 1 + (2 : ℝ) ^ (j + 1) * δ ≤ (step s b).2) ∧
          ∑ b : Bool, w s b * (step s b).2 = s.2 ^ 2) ∧
        trajProb step w k (0, X₀) (fun ω => t ^ (2 ^ (k - 1)) ≤ (runSeqStep step (0, X₀) ω).2) =
          1 - ((t - X₀ ^ 2) / (t - 1 - 2 * δ)) * ∏ i ∈ Finset.Ico 1 k, betaFunc i t δ) ∧
    (∀ {S C : Type*} [Fintype C] (step : S → C → S) (w : S → C → ℝ) (val : S → ℝ),
      (∀ s c, 0 ≤ w s c) → (∀ s, ∑ c : C, w s c = 1) →
      ∀ (k : ℕ), 1 ≤ k → ∀ (s₀ : S) {t : ℝ},
        1 < val s₀ → 1 + 4 * (val s₀ - 1) ≤ t → t ≤ 2 →
        (∀ (j : ℕ), j < k → ∀ (pref : Fin j → C), 0 < trajWeight step w s₀ pref →
          let s := runSeqStep step s₀ pref
          (∀ c, 0 < w s c → 1 + 2 * (val s - 1) ≤ val (step s c)) ∧
          ∑ c : C, w s c * val (step s c) ≤ (val s) ^ 2) →
        trajProb step w k s₀ (fun ω => t ^ (2 ^ (k - 1)) ≤ val (runSeqStep step s₀ ω)) ≤
          48 * ((val s₀ - 1) / (t - 1)) ^ 2) ∧
    -- (4) Compensated stride Azuma–Hoeffding & Repaired Lemma 7 sub-half potential tail:
    (∀ {S C : Type*} [Fintype C] (step : S → C → S) (w : S → C → ℝ) (val : S → ℝ)
      {δ : ℝ} {N : ℕ}, 1 ≤ N → 0 < δ →
      (∀ s c, 0 ≤ w s c) → (∀ s, ∑ c : C, w s c = 1) → ∀ (s₀ : S),
      (∑ ω ∈ (Finset.univ.filter fun ω : Fin N → C =>
          δ ≤ |martSum step (compStrideDelta step w val) s₀ ω|),
          trajWeight step w s₀ ω) ≤
        2 * Real.exp (-(δ ^ 2) / (2 * (N : ℝ)))) ∧
    (∀ {S C : Type*} [Fintype C] (step : S → C → S) (w : S → C → ℝ) (val : S → ℝ) (s₀ : S)
      {ε : ℝ}, 0 < ε → ε < 1 → 0 ≤ val s₀ ∧ val s₀ < 1 →
      (∀ st c, 0 ≤ w st c) → (∀ st, ∑ c : C, w st c = 1) →
      ∀ {s : ℕ}, lem7KStar (val s₀) ε + 1 ≤ s →
      (∀ (j : ℕ), j < s → ∀ (pref : Fin j → C), 0 < trajWeight step w s₀ pref →
        let st := runSeqStep step s₀ pref
        (∀ c, 0 < w st c → 0 ≤ val (step st c) ∧ val (step st c) ≤ val st ∧
          2 * val st - 1 ≤ val (step st c)) ∧
        ∑ c : C, w st c * val (step st c) ≤ val st ^ 2) →
      trajProb step w s s₀
        (fun ω => (2 : ℝ) ^ (-lem7C (val s₀) ε * (2 : ℝ) ^ s) ≤ val (runSeqStep step s₀ ω)) ≤
        ε) :=
  ⟨surjF2_prob_eq_linIndep_prob,
   jkz25_lemma5_quad_tail,
   jkz25_remark1_lemma5_tight,
   jkz25_lemma6_strong_tail,
   fun hδ ht hsq k hk => ⟨_, _, jkz25_remark2_lemma6_tight hδ ht hsq k hk⟩,
   jkz25_theorem8_doubling_tail,
   compStride_twoSided_azuma,
   jkz25_lemma7_subhalf_potential_tail⟩

/-- **Main `JKZ '25` Linear Hashing Optimality Landscape (`jkz25_linear_hashing_optimality_landscape`):**
Unifies all seven headline algorithmic and probabilistic theorems of `JKZ '25` (`STOC 2025`):
1. **`Theorem 6`:** Existential surjective `h : 𝔽₂^u → 𝔽₂^ℓ` achieving `maxLoad < 2 ln n / ln ln n`
   (`ℓ ≥ 2`, `|S| = 2^ℓ`).
2. **Repaired `Theorem 7` (`[JKZ25-E1]`):** Linear tail `(3 * log₂ e) / (2 * (r - 1))` over
   surjective maps for `ℓ ≥ 2`, `u ≥ ℓ + Nat.clog 2 ℓ`.
3. **Repaired `Theorem 9` (`[JKZ25-E3]`):** Quadratic tail `48 / (r - 2)^2` over surjective maps
   for `ℓ ≥ 1, m ≥ 1, u ≥ ℓ + 2 * Nat.clog 2 (ℓ * m), r ≥ 6`.
4. **`Theorem 10` (Unconditional & Strict):** Quadratic tail `49 / (r - 2)^2` over uniform
   `F2LinearMap u ℓ` for ALL `1 ≤ ℓ ≤ u` and ALL subsets `S ⊆ 𝔽₂^u` via zero-padding.
5. **`Theorem 11`:** Universal expected max-load `E_h[M(S, h)] ≤ 16 * optLoad |S| ℓ` for all
   `1 ≤ ℓ ≤ u` and `S ⊆ 𝔽₂^u`.
6. **`Theorem 1` (Headline `m = n` Optimality):** `E_h[M(S, h)] ≤ 16 * log₂ n / log₂(log₂ n)` for
   all `ℓ ≥ 2`, `ℓ ≤ u`, and `|S| = 2^ℓ`.
7. **Repaired `Theorem 12 / Theorem 4` (`[JKZ25-E4, E5]`):** Two-sided blanketing
   `thm12C1 ε * (m / n) ≤ |h⁻¹(y) ∩ S| ≤ thm12C2 ε * (m / n)` across all `y ∈ 𝔽₂^ℓ` with
   probability `≥ 1 - ε` whenever `m ≥ (thm12C1 ε)⁻¹ n ℓ`. -/
theorem jkz25_linear_hashing_optimality_landscape :
    -- (1) Theorem 6 existential max-load bound (n >= 4):
    (∀ {u ℓ : ℕ}, 2 ≤ ℓ → ℓ ≤ u → ∀ (S : Finset (Cube u)), S.card = 2 ^ ℓ →
      ∃ h : SurjF2LinearMap u ℓ,
        (maxLoad S h.1 : ℝ) <
          2 * Real.log ((2 ^ ℓ : ℕ) : ℝ) / Real.log (Real.log ((2 ^ ℓ : ℕ) : ℝ))) ∧
    -- (2) Repaired Theorem 7 warmup linear tail:
    (∀ {u ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hu : ℓ + Nat.clog 2 ℓ ≤ u) (S : Finset (Cube u)),
      S.card = 2 ^ ℓ → ∀ {r : ℝ}, 1 < r →
      let _instS : Nonempty (SurjF2LinearMap u ℓ) := surjF2LinearMap_nonempty (by
        exact Nat.le_trans (Nat.le_add_right ℓ (Nat.clog 2 ℓ)) hu)
      let nR : ℝ := ((2 ^ ℓ : ℕ) : ℝ)
      probEvent (unifProbDist (SurjF2LinearMap u ℓ))
        (fun h => r * Real.logb 2 nR / Real.logb 2 (Real.logb 2 nR) ≤ (maxLoad S h.1 : ℝ)) ≤
        3 * Real.logb 2 (Real.exp 1) / (2 * (r - 1))) ∧
    -- (3) Repaired Theorem 9 surjective quadratic tail 48 / (r - 2)^2:
    (∀ {u ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hu : ℓ + 2 * Nat.clog 2 (ℓ * m) ≤ u)
      (S : Finset (Cube u)), S.card = m → ∀ {r : ℝ}, 6 ≤ r →
      let _instS : Nonempty (SurjF2LinearMap u ℓ) := surjF2LinearMap_nonempty (by
        exact Nat.le_trans (Nat.le_add_right ℓ (2 * Nat.clog 2 (ℓ * m))) hu)
      probEvent (unifProbDist (SurjF2LinearMap u ℓ))
        (fun h => r * optLoad m ℓ ≤ (maxLoad S h.1 : ℝ)) ≤ 48 / (r - 2) ^ 2) ∧
    -- (4) Unconditional Theorem 10 quadratic tail 49 / (r - 2)^2 (nonempty & general):
    (∀ {u ℓ : ℕ}, 1 ≤ ℓ → ℓ ≤ u → ∀ (S : Finset (Cube u)), 1 ≤ S.card → ∀ {r : ℝ}, 6 ≤ r →
      probEvent (unifProbDist (F2LinearMap u ℓ))
        (fun h => r * optLoad S.card ℓ ≤ (maxLoad S h : ℝ)) ≤ 49 / (r - 2) ^ 2) ∧
    (∀ {u ℓ : ℕ}, 1 ≤ ℓ → ℓ ≤ u → ∀ (S : Finset (Cube u)) {r : ℝ}, 6 ≤ r →
      probEvent (unifProbDist (F2LinearMap u ℓ))
        (fun h => r * optLoad S.card ℓ < (maxLoad S h : ℝ)) ≤ 49 / (r - 2) ^ 2) ∧
    -- (5) Theorem 11 expected max-load <= 16 * opt(m, n):
    (∀ {u ℓ : ℕ}, 1 ≤ ℓ → ℓ ≤ u → ∀ (S : Finset (Cube u)),
      IK10MomentMethodChernoffCore.expect (unifProbDist (F2LinearMap u ℓ))
        (fun h => (maxLoad S h : ℝ)) ≤ 16 * optLoad S.card ℓ) ∧
    -- (6) Theorem 1 optimal O(log n / log log n) linear hashing at m = n:
    (∀ {u ℓ : ℕ}, 2 ≤ ℓ → ℓ ≤ u → ∀ (S : Finset (Cube u)), S.card = 2 ^ ℓ →
      IK10MomentMethodChernoffCore.expect (unifProbDist (F2LinearMap u ℓ))
        (fun h => (maxLoad S h : ℝ)) ≤
        16 * Real.logb 2 ((2 ^ ℓ : ℕ) : ℝ) / Real.logb 2 (Real.logb 2 ((2 ^ ℓ : ℕ) : ℝ))) ∧
    -- (7) Repaired Theorem 12 / Theorem 4 two-sided blanketing for m = Ω_ε(n log n):
    (∀ {u ℓ : ℕ}, 1 ≤ ℓ → ℓ ≤ u → ∀ (S : Finset (Cube u)) {ε : ℝ},
      0 < ε → ε < 1 / 2 →
      (thm12C1 ε)⁻¹ * ((2 ^ ℓ : ℕ) : ℝ) * (ℓ : ℝ) ≤ (S.card : ℝ) →
      thm12C1 ε < 1 ∧ 1 < thm12C2 ε ∧
      1 - ε ≤ probEvent (unifProbDist (F2LinearMap u ℓ))
        (fun h => ∀ y : Cube ℓ,
          thm12C1 ε * ((S.card : ℝ) / ((2 ^ ℓ : ℕ) : ℝ)) ≤
            ((S.filter fun x => evalF2 h x = y).card : ℝ) ∧
          ((S.filter fun x => evalF2 h x = y).card : ℝ) ≤
            thm12C2 ε * ((S.card : ℝ) / ((2 ^ ℓ : ℕ) : ℝ)))) :=
  ⟨jkz25_theorem6_existential_max_load,
   jkz25_theorem7_warmup_linear_tail,
   jkz25_theorem9_surj_quad_tail,
   jkz25_theorem10_unconditional_quad_tail,
   jkz25_theorem10_strict_quad_tail,
   jkz25_theorem11_expected_max_load,
   jkz25_theorem1_main_log_div_loglog,
   jkz25_theorem12_two_sided_blanketing⟩

/-! ## Section 3: Bridges to Balanced Allocations, `ProbLogSpaceMachine`, & `BinaryMachine` -/

/-- **System & Complexity Bridges (`jkz25_allocations_logspace_and_bm_bridges`):**
Connects `JKZ '25` random `𝔽₂`-linear hashing cleanly to three existing `PNP.*` foundations:
1. `PNP.BalancedAllocationsLayeredInductionCore`: `ABKU '99` `d = 1` vs. `d ≥ 2` greedy allocations
   chasm paired with `JKZ '25` `O(log n / log log n)` linear-hash expectation, `49 / (r - 2)^2`
   tail, and `Ω_ε(n log n)` two-sided blanketing (`d = 1` linear hashing already matches `ABKU`
   `d = 1` up to constants despite pairwise-independent `2`-universality!);
2. `PNP.BCP83MarkovLogSpaceCore`: concrete `(u + 1) * 2^ℓ + 2`-state streaming
   `ProbLogSpaceMachine` hash-bin tester `hashBinTesterMachine h y` with exact `ℚ` acceptance
   probability `1 / 2^ℓ` across `u + 1` coin transitions;
3. `PNP.HeytingFPBinaryBridge`: single uniform physical clocked `BinaryMachine` transducer
   (`BMPolyTimeFn evalF2Uniform`) evaluating `evalF2 M x` for all `u, ℓ, M, x`. -/
theorem jkz25_allocations_logspace_and_bm_bridges :
    -- (1) ABKU '99 vs JKZ '25 balanced allocations bridge:
    ((∀ {n d : ℕ} (hd : 2 ≤ d), 10000000 ≤ n →
        let k1 := Nat.floor (Real.log (n : ℝ) / (2 * Real.log (Real.log (n : ℝ))))
        let t2 := BalancedAllocationsLayeredInductionCore.abkuKStop d n
        (((8 + t2 : ℕ) : ℝ) ≤ Real.log (Real.log (n : ℝ)) / Real.log (d : ℝ) + 10 ∧
          BalancedAllocationsLayeredInductionCore.unifProb (fun ω : Fin n → Fin d → Fin n =>
            9 + t2 ≤ BalancedAllocationsLayeredInductionCore.maxLoad
              (BalancedAllocationsLayeredInductionCore.runGreedyD (by
                exact Nat.lt_of_lt_of_le (by decide : 0 < 2) hd) ω)) ≤
            ((t2 : ℝ) + 1) / ((n : ℝ) ^ 2) + (6 * Real.log (n : ℝ)) ^ 6 / ((n : ℝ) ^ 3) +
              4 / (n : ℝ)) ∧
        (Real.log (n : ℝ) / (2 * Real.log (Real.log (n : ℝ))) - 1 < (k1 : ℝ) ∧
          1 - 8 / (Real.sqrt (n : ℝ) + 8) ≤
            BalancedAllocationsLayeredInductionCore.unifProb (fun ω : Fin n → Fin n =>
              k1 ≤ BalancedAllocationsLayeredInductionCore.maxLoad
                (BalancedAllocationsLayeredInductionCore.d1Load ω)))) ∧
      (∀ {u ℓ : ℕ}, 2 ≤ ℓ → ℓ ≤ u → ∀ (S : Finset (Cube u)), S.card = 2 ^ ℓ →
        IK10MomentMethodChernoffCore.expect (unifProbDist (F2LinearMap u ℓ))
          (fun h => (maxLoad S h : ℝ)) ≤
          16 * Real.logb 2 ((2 ^ ℓ : ℕ) : ℝ) / Real.logb 2 (Real.logb 2 ((2 ^ ℓ : ℕ) : ℝ))) ∧
      (∀ {u ℓ : ℕ}, 1 ≤ ℓ → ℓ ≤ u → ∀ (S : Finset (Cube u)), 1 ≤ S.card → ∀ {r : ℝ}, 6 ≤ r →
        probEvent (unifProbDist (F2LinearMap u ℓ))
          (fun h => r * optLoad S.card ℓ ≤ (maxLoad S h : ℝ)) ≤ 49 / (r - 2) ^ 2) ∧
      (∀ {u ℓ : ℕ}, 1 ≤ ℓ → ℓ ≤ u → ∀ (S : Finset (Cube u)) {ε : ℝ},
        0 < ε → ε < 1 / 2 →
        (thm12C1 ε)⁻¹ * ((2 ^ ℓ : ℕ) : ℝ) * (ℓ : ℝ) ≤ (S.card : ℝ) →
        1 - ε ≤ probEvent (unifProbDist (F2LinearMap u ℓ))
          (fun h => ∀ y : Cube ℓ,
            thm12C1 ε * ((S.card : ℝ) / ((2 ^ ℓ : ℕ) : ℝ)) ≤
              ((S.filter fun x => evalF2 h x = y).card : ℝ) ∧
            ((S.filter fun x => evalF2 h x = y).card : ℝ) ≤
              thm12C2 ε * ((S.card : ℝ) / ((2 ^ ℓ : ℕ) : ℝ))))) ∧
    -- (2) BCP '83 O(u * 2^ℓ)-state ProbLogSpaceMachine linear-hash tester (acceptProb = 1 / 2^ℓ):
    (∀ {u ℓ : ℕ}, ℓ ≤ u → ∀ (h : SurjF2LinearMap u ℓ) (y : Cube ℓ),
      Fintype.card (HashBinState u ℓ) = (u + 1) * 2 ^ ℓ + 2 ∧
      BCP83MarkovLogSpaceCore.acceptProb (hashBinTesterMachine h y) (u + 1) = 1 / (2 : ℚ) ^ ℓ) ∧
    -- (3) Uniform physical clocked BinaryMachine polynomial-time evaluator for evalF2:
    (HeytingFPBinaryBridge.BMPolyTimeFn evalF2Uniform ∧
      ∀ {u ℓ : ℕ} (M : F2LinearMap u ℓ) (x : Cube u),
        evalF2Uniform (HeytingRefutationLattice.pairWord (encF2Matrix M) (encCube x)) =
          encCube (evalF2 M x)) :=
  ⟨jkz25_vs_abku99_balanced_allocations_bridge,
   fun hℓu h y => jkz25_bcp83_probLogSpace_hash_tester hℓu h y,
   jkz25_heyting_bm_linear_hash_polytime⟩

/-! ## Section 4: Classical Complexity Barriers & Bounded-Arithmetic Bridge (Peano-Free) -/

/-- **Classical Barriers & Bounded-Arithmetic Bridge
(`jkz25_classical_barriers_and_bounded_arithmetic_bridge`):**
Places `JKZ '25`'s unconditional linear-hash optimality bounds alongside the classical `P vs NP`
barriers and second-order bounded-arithmetic unprovability results under standard Lean axioms
(`{propext, Classical.choice, Quot.sound}`):
1. `AlgebrizationBarrier.three_barriers_p_vs_np_synthesis` & `algebrization_prevents_p_eq_np_and_p_neq_np`;
2. `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`;
3. `PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast` plus Pich's `VTC⁰`
   and `VNC¹` conditional circuit lower-bound unprovability theorems. -/
theorem jkz25_classical_barriers_and_bounded_arithmetic_bridge :
    -- (1) Relativization + Razborov–Rudich + Algebrization bidirectional barrier:
    ((∀ L : List Bool → Bool,
        OracleComplexityClasses.InNPA CircuitClosureOracle.bstar L →
          OracleComplexityClasses.InPA CircuitClosureOracle.bstar L) ∧
      (OracleComplexityClasses.InNPA sepOracle (CircuitClosureOracle.satBool sepOracle) ∧
        ¬ OracleComplexityClasses.InPA (algExtOracle sepOracle)
          (CircuitClosureOracle.satBool sepOracle)) ∧
      (OracleComplexityClasses.InNPA (algExtOracle sepOracle)
          (CircuitClosureOracle.satBool (algExtOracle sepOracle)) ∧
        ¬ OracleComplexityClasses.InPA sepOracle
          (CircuitClosureOracle.satBool (algExtOracle sepOracle)))) ∧
    -- (2) Razborov–Rudich natural proofs barrier:
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬(ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    -- (3) Unconditional V⁰ vs VTC⁰ vs VNC¹ witnessing contrast:
    ((∀ L Γ Δ, Nonempty (V0CalcProof L Γ Δ) → Nonempty (VTC0Proof L Γ Δ)) ∧
      (∀ L Γ Δ, Nonempty (VTC0Proof L Γ Δ) → Nonempty (VNC1Proof L Γ Δ)) ∧
      Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
      IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm])) ∧
    -- (4) Pich's VTC⁰ & VNC¹ PRF-conditional unprovability of superpolynomial circuit lower bounds:
    (∀ {d A k : Nat} {invDenom : Nat → Nat} (F : TC0PRF d A k),
      TC0PRFSecure F invDenom →
      ∀ {tVar mVar cVar xVar wVar : Nat},
        tVar ≠ mVar → tVar ≠ cVar → tVar ≠ xVar → tVar ≠ wVar →
        mVar ≠ cVar → mVar ≠ xVar → mVar ≠ wVar →
        cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
        ∀ {nTerm pow2Term sTerm : NumTerm},
          nTerm.hasStrVar tVar = false → pow2Term.hasStrVar tVar = false →
          sTerm.hasStrVar tVar = false →
          nTerm.hasStrVar mVar = false → pow2Term.hasStrVar mVar = false →
          sTerm.hasStrVar mVar = false →
          nTerm.hasStrVar cVar = false → pow2Term.hasStrVar cVar = false →
          sTerm.hasStrVar cVar = false →
          nTerm.hasStrVar xVar = false → pow2Term.hasStrVar xVar = false →
          sTerm.hasStrVar xVar = false →
          nTerm.hasStrVar wVar = false → pow2Term.hasStrVar wVar = false →
          sTerm.hasStrVar wVar = false →
          ∀ (premForm : SigmaB0Form), premForm.hasStrVar cVar = false →
          ∀ (ρ : Nat → Nat → Nat) (n₀ : Nat),
            (∀ n ≥ n₀, nTerm.eval (ρ n) (fun _ => []) = n) →
            (∀ n ≥ n₀, pow2Term.eval (ρ n) (fun _ => []) = 2 ^ n) →
            (∀ n ≥ n₀, tc0CompiledPolyBound A k n + 1 ≤ sTerm.eval (ρ n) (fun _ => [])) →
            ∀ (P : List Bool → Bool), InUniformTC0 P → LargeDensity (fun _ T => P T) invDenom →
            (∀ n ≥ n₀, ∀ T : List Bool, T.length = 2 ^ n → P T = true →
              satSigmaB0 (ρ n) (updateEnv (updateEnv (fun _ => []) tVar T) mVar (pow2Table n))
                premForm = true) →
            IsEmpty (SecondOrderKPTProof .vtc0
              [(tVar, pow2Term), (mVar, .mul nTerm pow2Term),
               (cVar, circuitEncLenTerm nTerm sTerm)]
              [isPow2TableForm mVar nTerm pow2Term
                 (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1),
               premForm,
               circuitWellFormedForm cVar nTerm sTerm
                 (max (max nTerm.maxVar sTerm.maxVar)
                   (ttBitAtWord tVar mVar xVar nTerm pow2Term
                     (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1)).maxVar + 1)]
              [circuitLBTTBodyS2 tVar mVar cVar xVar wVar nTerm pow2Term sTerm])) ∧
    (∀ {c d A k : Nat} {invDenom : Nat → Nat} (F : NC1PRF c d A k),
      NC1PRFSecure F invDenom →
      ∀ {tVar mVar cVar xVar wVar : Nat},
        tVar ≠ mVar → tVar ≠ cVar → tVar ≠ xVar → tVar ≠ wVar →
        mVar ≠ cVar → mVar ≠ xVar → mVar ≠ wVar →
        cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
        ∀ {nTerm pow2Term sTerm : NumTerm},
          nTerm.hasStrVar tVar = false → pow2Term.hasStrVar tVar = false →
          sTerm.hasStrVar tVar = false →
          nTerm.hasStrVar mVar = false → pow2Term.hasStrVar mVar = false →
          sTerm.hasStrVar mVar = false →
          nTerm.hasStrVar cVar = false → pow2Term.hasStrVar cVar = false →
          sTerm.hasStrVar cVar = false →
          nTerm.hasStrVar xVar = false → pow2Term.hasStrVar xVar = false →
          sTerm.hasStrVar xVar = false →
          nTerm.hasStrVar wVar = false → pow2Term.hasStrVar wVar = false →
          sTerm.hasStrVar wVar = false →
          ∀ (premForm : SigmaB0Form), premForm.hasStrVar cVar = false →
          ∀ (ρ : Nat → Nat → Nat) (n₀ : Nat),
            (∀ n ≥ n₀, nTerm.eval (ρ n) (fun _ => []) = n) →
            (∀ n ≥ n₀, pow2Term.eval (ρ n) (fun _ => []) = 2 ^ n) →
            (∀ n ≥ n₀, nc1CompiledPolyBound A k n + 1 ≤ sTerm.eval (ρ n) (fun _ => [])) →
            ∀ (P : List Bool → Bool), InUniformNC1 P → LargeDensity (fun _ T => P T) invDenom →
            (∀ n ≥ n₀, ∀ T : List Bool, T.length = 2 ^ n → P T = true →
              satSigmaB0 (ρ n) (updateEnv (updateEnv (fun _ => []) tVar T) mVar (pow2Table n))
                premForm = true) →
            IsEmpty (SecondOrderKPTProof .vnc1
              [(tVar, pow2Term), (mVar, .mul nTerm pow2Term),
               (cVar, circuitEncLenTerm nTerm sTerm)]
              [isPow2TableForm mVar nTerm pow2Term
                 (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1),
               premForm,
               circuitWellFormedForm cVar nTerm sTerm
                 (max (max nTerm.maxVar sTerm.maxVar)
                   (ttBitAtWord tVar mVar xVar nTerm pow2Term
                     (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1)).maxVar + 1)]
              [circuitLBTTBodyS2 tVar mVar cVar xVar wVar nTerm pow2Term sTerm])) ∧
    (∀ {cVar xVar wVar : Nat}, cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
      ∀ {nTerm sTerm : NumTerm},
      nTerm.hasStrVar cVar = false → sTerm.hasStrVar cVar = false →
      nTerm.hasStrVar xVar = false → sTerm.hasStrVar xVar = false →
      nTerm.hasStrVar wVar = false → sTerm.hasStrVar wVar = false →
      ∀ (f : List Bool → Bool) (fBit : SigmaB0Form),
        fBit.hasStrVar cVar = false → fBit.hasStrVar wVar = false →
        ∀ (ρ : Nat → Nat → Nat) (s : Nat → Nat),
          (∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0) →
          (∀ n, nTerm.eval (ρ n) (fun _ => []) = n) →
          (∀ n, sTerm.eval (ρ n) (fun _ => []) = s n) →
          (∀ n, 1 ≤ s n) →
          (∀ n (x : List Bool), satSigmaB0 (ρ n) (updateEnv (fun _ => []) xVar x) fBit = f x) →
          NC1RefutationResistant f s →
          IsEmpty (SecondOrderKPTProof .vnc1
            [(cVar, circuitEncLenTerm nTerm sTerm)]
            [circuitWellFormedForm cVar nTerm sTerm
               (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
            [circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit])) :=
  ⟨⟨three_barriers_p_vs_np_synthesis.1.1,
    algebrization_prevents_p_eq_np_and_p_neq_np.2.1.1,
    algebrization_prevents_p_eq_np_and_p_neq_np.2.1.2⟩,
   razborov_rudich_natural_proofs_barrier,
   ⟨v0_vtc0_vnc1_unconditional_witnessing_contrast.1.1,
    v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.1,
    v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1,
    v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩,
   vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant⟩

/-! ## Section 5: Strictly Isolated Peano-Conditional Capstone -/

/-- **Isolated Peano-Conditional Grand Barrier Capstone
(`jkz25_linear_hashing_peano_capstone`):**
The sole declaration across the entire four-module `JKZ '25` formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing:
1. Unconditional `JKZ '25` linear hashing optimality (`Theorem 1` `E[M] ≤ 16 log₂ n / log₂ log₂ n`,
   `Theorem 10` `49 / (r - 2)^2` tail, and `Theorem 12` two-sided blanketing for `m = Ω_ε(n log n)`);
2. The constructive separation `¬ InPPoly diagonalHardLang` from
   `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`;
3. The conservativity separation `Peano ⊢ ClassLevelPolyAdvice` from
   `GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama`; and
4. The four-barrier synthesis (`Relativization`, `Natural Proofs`, `Indirect Diagonalization`,
   `Williams / Meta-Complexity`) from `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`,
while leaving unrelativized `P vs NP` completely neutral and unresolved. -/
theorem jkz25_linear_hashing_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Headline JKZ '25 linear-hash optimality, quadratic tail, & two-sided blanketing:
    ((∀ {u ℓ : ℕ}, 2 ≤ ℓ → ℓ ≤ u → ∀ (S : Finset (Cube u)), S.card = 2 ^ ℓ →
        IK10MomentMethodChernoffCore.expect (unifProbDist (F2LinearMap u ℓ))
          (fun h => (maxLoad S h : ℝ)) ≤
          16 * Real.logb 2 ((2 ^ ℓ : ℕ) : ℝ) / Real.logb 2 (Real.logb 2 ((2 ^ ℓ : ℕ) : ℝ))) ∧
      (∀ {u ℓ : ℕ}, 1 ≤ ℓ → ℓ ≤ u → ∀ (S : Finset (Cube u)), 1 ≤ S.card → ∀ {r : ℝ}, 6 ≤ r →
        probEvent (unifProbDist (F2LinearMap u ℓ))
          (fun h => r * optLoad S.card ℓ ≤ (maxLoad S h : ℝ)) ≤ 49 / (r - 2) ^ 2) ∧
      (∀ {u ℓ : ℕ}, 1 ≤ ℓ → ℓ ≤ u → ∀ (S : Finset (Cube u)) {ε : ℝ},
        0 < ε → ε < 1 / 2 →
        (thm12C1 ε)⁻¹ * ((2 ^ ℓ : ℕ) : ℝ) * (ℓ : ℝ) ≤ (S.card : ℝ) →
        thm12C1 ε < 1 ∧ 1 < thm12C2 ε ∧
        1 - ε ≤ probEvent (unifProbDist (F2LinearMap u ℓ))
          (fun h => ∀ y : Cube ℓ,
            thm12C1 ε * ((S.card : ℝ) / ((2 ^ ℓ : ℕ) : ℝ)) ≤
              ((S.filter fun x => evalF2 h x = y).card : ℝ) ∧
            ((S.filter fun x => evalF2 h x = y).card : ℝ) ≤
              thm12C2 ε * ((S.card : ℝ) / ((2 ^ ℓ : ℕ) : ℝ))))) ∧
    -- (2) Repository-wide constructive separations & Peano conservativity:
    (¬ConstructiveKarpLipton.InPPoly ConstructiveKarpLipton.diagonalHardLang ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊢
        Pi2AdviceVsSigma2Uniform.ClassLevelPolyAdvice)) ∧
    -- (3) Four-barrier synthesis (Relativization, Natural Proofs, Indirect Diag., Williams):
    (OracleComplexityClasses.InPA OracleCounterexample.counterexampleOracle
        (CircuitClosureOracle.satBool OracleCounterexample.counterexampleOracle) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ OracleCounterexample.counterexampleWordwiseEqBstar) ∧
      SATTimeSpaceTradeoff.SATInDTIMESpace SATTimeSpaceTradeoff.barrierModel 2 0 ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False)) :=
  let hc := GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  let hp := GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama
  let hb := GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨jkz25_linear_hashing_optimality_landscape.2.2.2.2.2.2.1,
    jkz25_linear_hashing_optimality_landscape.2.2.2.1,
    jkz25_linear_hashing_optimality_landscape.2.2.2.2.2.2.2⟩,
   ⟨hc.2.1, hp.2.2.1.2.1⟩,
   ⟨hb.1.1.1, hb.1.1.2.2.2.2.2.2, hb.2.2.1.2.2, hb.2.2.2.1⟩⟩

end PNP.JKZ25LinearHashingOptimalityAtlas
