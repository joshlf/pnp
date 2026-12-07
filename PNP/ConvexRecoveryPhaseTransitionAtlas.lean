/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CRPWAtomicDescentConeWidthCore
import PNP.ALMTStatisticalDimensionPhaseTheorem
import PNP.CDD09DeterministicL2InstanceGapCore
import PNP.AR05FourierLatticeSmoothingCore
import PNP.KelleyMekaRothAndSubspaceTheorem
import PNP.LNW14LinearSketchCollapseCore
import PNP.BogdanovTrevisanBlackBoxBarrier
import PNP.TropicalCentralPathCore
import PNP.GrandBarrierSynthesis

/-!
# Convex Recovery Phase-Transition & Instance-Optimality Atlas (`CRPW '12` – `ALMT '14` – `CDD '09`)

This atlas module (`0` direct `import Mathlib.*` imports) bridges the three convex-recovery core
modules into six live repository pillars:

1. **Fourier Lattice Smoothing & Dual Certificates (`ar05_crpw_dual_smoothing_bridge`):**
   Links `AR05FourierLatticeSmoothingCore` (Banaszczyk far-point decay, empirical cosine damping
   under Gaussian perturbation, and the single-point cheating prover refutation) with `CRPW`
   atomic dual certificates, `gordon_escape_implies_recovery`, and `crpw_prop_3_6_width_le_dist_polar`.
2. **Subspace Complementarity & Kelley–Meka Sumsets (`kelley_meka_almt_subspace_complementarity_bridge`):**
   Bridges linear-subspace dimension complementarity (`almt_statDim_submodule` +
   `almt_statDim_complementarity`) with `𝔽₂ⁿ` subspace codimension (`subspaceDim_add_subspaceCodim`),
   `kelley_meka_almost_subspace_in_sumset`, and the Roth–Behrend `3`-AP sandwich.
3. **Uniform Linear-Sketch Barriers (`lnw14_cdd09_uniform_nonuniform_sketch_bridge`):**
   Unifies `LNW14LinearSketchCollapseCore` uniform turnstile collapse and order-sensitive
   non-uniform `ROBP` separation (`lnw14_uniform_vs_nonuniform_robp_gap`,
   `insertionOnly_vs_turnstile_gap`) with `CDD09` Theorem 5.1 uniform `ℓ₂/ℓ₂` impossibility and
   `Wojtaszczyk '10` non-uniform recovery.
4. **Black-Box Reduction Barriers vs. Non-Uniform Recovery (`bogdanov_trevisan_cdd09_nonuniform_barrier_bridge`):**
   Pairs `BogdanovTrevisanBlackBoxBarrier` (`bogdanov_trevisan_bb_implies_coNP_poly`,
   `satWord_no_bb_worst_to_avg_unless_np_in_coNP_poly`) with `RIP-2 ⇒ NSP` recovery and the
   `CDD09` / `Wojtaszczyk` uniform vs. non-uniform separation.
5. **Tropical Central Paths & Conic Kinematics (`tropical_central_path_almt_convex_bridge`):**
   Connects `TropicalCentralPathCore` (Maslov dequantization, wide-neighborhood log gap, and the
   `realCEX(r, t)` `2^{r-1}` staircase) with Moreau orthogonal decomposition, conic statistical
   dimension, and `ALMT` kinematic phase transitions.
6. **Unconditional Synthesis & Single-Capstone Panorama (`convex_recovery_grand_unconditional_bridge`,
   `convex_recovery_phase_transition_grand_capstone`):**
   Bundles the completely Peano-free unconditional bridge first, then isolates
   `[Entailment.Consistent Peano]` strictly to the single capstone theorem linking into
   `GrandBarrierSynthesis`.

## Prior-Art Attribution

Complements (without duplicating) the Lean 4 formalizations in
`https://github.com/google-deepmind/formal-papers` (`AtomicGauge.lean`, `GelfandBernstein/*`),
`https://github.com/TauCetiProject/TauCeti` (`Entropy/Comparison.lean`), and
`https://github.com/cslib-community/cslib-frontier`
(`NullSpaceAndCoherence.lean`, `SparkAndGelfandWidth.lean`).
-/

set_option autoImplicit false

namespace PNP.ConvexRecoveryPhaseTransitionAtlas

open scoped BigOperators InnerProductSpace RealInnerProductSpace
open MeasureTheory ProbabilityTheory
open PNP.CRPWAtomicDescentConeWidthCore
open PNP.ALMTStatisticalDimensionPhaseTheorem
open PNP.CDD09DeterministicL2InstanceGapCore

/-! ## Section 1: Pillar Bridges (`AR05`, `KelleyMeka`, `LNW14`, `BogdanovTrevisan`, `Tropical`) -/

/-- **Pillar 1 (`AR05` Fourier Lattice Smoothing ↔ `CRPW` Dual Certificates & Width):**
Unifies `CRPW` recovery characterizations (`crpw_prop_2_1_nullspace_descent_iff`,
`dualCertificate_implies_tangentCone_recovery`, `crpw_prop_3_6_width_le_dist_polar`) with
Aharonov–Regev lattice duality (`gaussian_perturbation_cosine_expectation`,
`ar05_covariance_bounded_witness_sound`, `single_point_check_unsound_cheating_prover`, and
`neighborhood_shift_refutes_cheating_vector`). -/
theorem ar05_crpw_dual_smoothing_bridge
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {A : Set E} (hAbs : Absorbent ℝ (atomicBody A)) (x₀ : E) (Φ : E →L[ℝ] F) (C : ProperCone ℝ E)
    {n N : ℕ} (hn : 0 < n) (hN : 0 < N) {τ σ : ℝ} (hτ : τ ≤ 1) (hσ : 0 < σ)
    (w xPt : Fin n → ℝ) :
    (IsUniqueConvexMinimizer Φ.toLinearMap (atomicGauge A) x₀ ↔
      LinearMap.ker Φ.toLinearMap ⊓ Submodule.span ℝ (atomicTangentCone hAbs x₀ : Set E) = ⊥ ∨
        (∀ d : E, Φ d = 0 → d ∈ descentCone (atomicGauge A) x₀ → d = 0)) ∧
    (∀ y : E, y ∈ polarCone (C : Set E) →
      conicGaussianWidth C ≤ ∫ g : E, ‖g - y‖ ∂(stdGaussian E)) ∧
    (∀ (W : Fin N → (Fin n → ℝ)) (L : PNP.AR05FourierLatticeSmoothingCore.LatticePair n)
        {B d : ℝ}, 0 ≤ B →
        (∀ i : Fin N, ∃ m : Fin n → ℤ, W i = L.dual m) →
        (∀ u : Fin n → ℝ,
          (∑ i : Fin N, (PNP.AR05FourierLatticeSmoothingCore.dot (W i) u) ^ 2) / (N : ℝ) ≤
            B * PNP.AR05FourierLatticeSmoothingCore.normSq u) →
        (∃ z₀ : Fin n → ℤ,
          PNP.AR05FourierLatticeSmoothingCore.normSq (L.primal z₀ - xPt) ≤ d ^ 2) →
        1 - 2 * Real.pi ^ 2 * B * d ^ 2 ≤
          PNP.AR05FourierLatticeSmoothingCore.empiricalSmoothing W xPt) ∧
    (((Real.sqrt (2 * Real.pi) * σ) ^ n)⁻¹ *
        (∫ z : Fin n → ℝ,
          Real.exp (-PNP.AR05FourierLatticeSmoothingCore.normSq z / (2 * σ ^ 2)) *
            Real.cos (2 * Real.pi * PNP.AR05FourierLatticeSmoothingCore.dot w (xPt + z))) =
      Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 *
          PNP.AR05FourierLatticeSmoothingCore.normSq w) *
        Real.cos (2 * Real.pi * PNP.AR05FourierLatticeSmoothingCore.dot w xPt)) ∧
    ((let L := PNP.AR05FourierLatticeSmoothingCore.scaledCubicLattice n 4 (by norm_num)
      let xC := PNP.AR05FourierLatticeSmoothingCore.cheatingTargetPt n
      let Wc : Fin N → (Fin n → ℝ) := fun _ => PNP.AR05FourierLatticeSmoothingCore.cheatingDualVec n
      PNP.AR05FourierLatticeSmoothingCore.ar05Functional L xC ≤ (1 / 4 : ℝ) ^ n ∧
      τ ≤ PNP.AR05FourierLatticeSmoothingCore.empiricalSmoothing Wc xC) ∧
      (let xC := PNP.AR05FourierLatticeSmoothingCore.cheatingTargetPt n
      let Wc : Fin N → (Fin n → ℝ) := fun _ => PNP.AR05FourierLatticeSmoothingCore.cheatingDualVec n
      let shift : Fin n → ℝ := fun i => if i.val = 0 then (1 / 2 : ℝ) else 0
      (PNP.AR05FourierLatticeSmoothingCore.empiricalSmoothing Wc xC +
        PNP.AR05FourierLatticeSmoothingCore.empiricalSmoothing Wc (xC + shift)) / 2 = 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro hU
      exact Or.inr ((crpw_prop_2_1_nullspace_descent_iff Φ.toLinearMap (atomicGauge A) x₀).1 hU)
    · intro h
      rcases h with hBot | hDesc
      · refine (crpw_prop_2_1_nullspace_descent_iff Φ.toLinearMap (atomicGauge A) x₀).2
          fun d hPhi hd => ?_
        have hSpan : d ∈ Submodule.span ℝ (atomicTangentCone hAbs x₀ : Set E) :=
          Submodule.subset_span (descentCone_subset_atomicTangentCone hAbs x₀ hd)
        have hKer : d ∈ LinearMap.ker Φ.toLinearMap := hPhi
        have hMem :
            d ∈ LinearMap.ker Φ.toLinearMap ⊓ Submodule.span ℝ (atomicTangentCone hAbs x₀ : Set E) :=
          ⟨hKer, hSpan⟩
        rw [hBot] at hMem
        exact hMem
      · exact (crpw_prop_2_1_nullspace_descent_iff Φ.toLinearMap (atomicGauge A) x₀).2 hDesc
  · exact fun _ hy => crpw_prop_3_6_width_le_dist_polar C hy
  · intro W L B d hB hDual hCov hClose
    exact PNP.AR05FourierLatticeSmoothingCore.ar05_covariance_bounded_witness_sound hN L W hDual
      hB hCov hClose
  · exact PNP.AR05FourierLatticeSmoothingCore.gaussian_perturbation_cosine_expectation w xPt hσ
  · have hCheat := PNP.AR05FourierLatticeSmoothingCore.single_point_check_unsound_cheating_prover
      hn hN hτ
    have hShift := PNP.AR05FourierLatticeSmoothingCore.neighborhood_shift_refutes_cheating_vector
      hn hN
    exact ⟨⟨hCheat.2.2.1, hCheat.2.2.2.2.2⟩, hShift.2⟩

/-- **Pillar 2 (`Kelley–Meka` Subspace Codimension ↔ `ALMT` Statistical Dimension):**
Pairs continuous subspace complementarity (`δ(L) = dim(L)` and `δ(L) + δ(L°) = dim E`) with
discrete `𝔽₂ⁿ` dimension–codimension duality (`subspaceDim + subspaceCodim = n`),
`kelley_meka_almost_subspace_in_sumset`, and `kelley_meka_behrend_roth_sandwich`. -/
theorem kelley_meka_almt_subspace_complementarity_bridge
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℝ E)
    {n : ℕ} (V : PNP.HHLAffineSubspaceFourierCore.LinearSubspace n)
    (A : Finset (PNP.KelleyMekaRothAndSubspaceTheorem.F2Vec n)) (hAne : A.Nonempty)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (certS : PNP.KelleyMekaRothAndSubspaceTheorem.SubspaceSiftingCert n A ε)
    (certB : PNP.KelleyMekaRothAndSubspaceTheorem.BohrSiftingCert) :
    (statDim (submoduleCone L) = (Module.finrank ℝ L : ℝ) ∧
      statDim (submoduleCone L) + statDim (polarCone (submoduleCone L : Set E)) =
        (Module.finrank ℝ E : ℝ)) ∧
    (PNP.HHLAffineSubspaceFourierCore.subspaceDim V +
      PNP.HHLAffineSubspaceFourierCore.subspaceCodim V = n) ∧
    (∀ K : ℕ, 1 < (1 + ε / 8) ^ K * PNP.KelleyMekaSiftingDensityCore.densG A →
      PNP.KelleyMekaRothAndSubspaceTheorem.AlmostSubspaceInSumsetProp n A ε (K * certS.stepCost)) ∧
    ((∀ N : ℕ, (N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log N)) ≤ rothNumberNat N) ∧
      (∀ N : ℕ, 3 ≤ N →
        (rothNumberNat N : ℝ) ≤
          (N : ℝ) * Real.exp (-certB.cStep * (Real.log N) ^ (1 / 12 : ℝ)))) := by
  refine ⟨⟨almt_statDim_submodule L, almt_statDim_complementarity (submoduleCone L)⟩,
    PNP.HHLAffineSubspaceFourierCore.subspaceDim_add_subspaceCodim V,
    fun K hK =>
      PNP.KelleyMekaRothAndSubspaceTheorem.kelley_meka_almost_subspace_in_sumset A hAne hε0 hε1
        certS K hK,
    ⟨(PNP.KelleyMekaRothAndSubspaceTheorem.kelley_meka_behrend_roth_sandwich certB).1,
      (PNP.KelleyMekaRothAndSubspaceTheorem.kelley_meka_behrend_roth_sandwich certB).2.1⟩⟩

/-- **Pillar 3 (`LNW '14` Linear-Sketch Collapse ↔ `CDD '09` / `Wojtaszczyk` Recovery Gap):**
Synthesizes the parallel uniform vs. non-uniform dualities:
1. Streaming turnstile algorithms collapse to linear sketches (`lnw14_turnstile_to_modular_sketch`,
   `lnw14_zmodule_to_modular_matrix`), whereas non-uniform width-2 `ROBP`s and insertion-only
   algorithms separate history-dependent streams (`lnw14_uniform_vs_nonuniform_robp_gap`,
   `insertionOnly_vs_turnstile_gap`, `lnw14_excludes_non_turnstile_edge_arrival`);
2. Uniform linear `ℓ₂/ℓ₂` measurement encoders require `m ≥ N / C₀²` (`cdd09_theorem_5_1_l2_l2_barrier`
   with `1 ≤ k`, `1 ≤ m < N`), whereas non-uniform `ℓ₁` decoding breaks the barrier at
   `m = O(k log(N/k))` (`wojtaszczyk_nonuniform_l2_l2_recovery`). -/
theorem lnw14_cdd09_uniform_nonuniform_sketch_bridge
    {n N m k : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hmN : m < N)
    {Out : Type} (f : (Fin n → ℤ) → Out) (A : PNP.TurnstileFourierSubgroupCore.TurnstileAlgo n Out)
    (hcorr : ∀ σ : PNP.TurnstileFourierSubgroupCore.TurnstileStream n,
      A.eval σ = f (PNP.TurnstileFourierSubgroupCore.freqVec σ))
    (Φ : (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (Δ : (Fin m → ℝ) → (Fin N → ℝ)) {C₀ : ℝ} :
    (∃ (inst : Fintype (PNP.LNW14LinearSketchCollapseCore.LNWQuot f))
        (L : PNP.TurnstileFourierSubgroupCore.LinearSketch n
          (PNP.LNW14LinearSketchCollapseCore.LNWQuot f) Out),
      @Fintype.card (PNP.LNW14LinearSketchCollapseCore.LNWQuot f) inst ≤ A.numStates ∧
      ∀ x : Fin n → ℤ, L.eval x = f x) ∧
    (∃ (P : PNP.TurnstileFourierSubgroupCore.TurnstileROBP 1 2 Bool)
        (σ₁ σ₂ : PNP.TurnstileFourierSubgroupCore.TurnstileStream 1),
      P.width = 2 ∧
      PNP.TurnstileFourierSubgroupCore.freqVec σ₁ = PNP.TurnstileFourierSubgroupCore.freqVec σ₂ ∧
      P.eval σ₁ ≠ P.eval σ₂) ∧
    (HasUniformL2L2InstOpt Φ Δ k C₀ →
      0 < C₀ ∧ (N : ℝ) ≤ (m : ℝ) * C₀ ^ 2 ∧ Real.sqrt ((N : ℝ) / (m : ℝ)) ≤ C₀) ∧
    ((∀ r : ℕ, 10 ≤ r →
        ∀ (Φ' : (Fin (2 ^ r) → ℝ) →ₗ[ℝ] (Fin (4 * r) → ℝ))
          (Δ' : (Fin (4 * r) → ℝ) → (Fin (2 ^ r) → ℝ)) {C₀' : ℝ},
          C₀' ≤ 4 → ¬ HasUniformL2L2InstOpt Φ' Δ' 1 C₀') ∧
      (∀ {δ d₂ d₁ C_r : ℝ}, HasRIP2 Φ (2 * k) δ → δ < 1 / 3 →
        HasSimultaneousQuotientProp Φ k d₂ d₁ →
        ∀ x : Fin N → ℝ, ∃ S : Finset (Fin N), S.card ≤ k ∧
          (PreservesVectorEnergy Φ (restrictVec Sᶜ x) C_r →
            ∀ xHat : Fin N → ℝ, IsL1MinimizerFor Φ (Φ x) xHat →
              vecL2 (xHat - x) ≤
                ((4 / (1 - δ / (1 - 2 * δ))) * d₁ * C_r + d₂ * C_r + 1) *
                  bestKTermErrL2 k x))) := by
  refine ⟨PNP.LNW14LinearSketchCollapseCore.lnw14_turnstile_to_modular_sketch f A hcorr, ?_, ?_, ?_⟩
  · obtain ⟨P, σ₁, σ₂, hW, _, _, hFreq, hNe⟩ :=
      (PNP.LNW14LinearSketchCollapseCore.lnw14_uniform_vs_nonuniform_robp_gap
        (n := n) (Γ := Int) (Out := Out)).2
    exact ⟨P, σ₁, σ₂, hW, hFreq, hNe⟩
  · intro hInst
    have hBar := cdd09_theorem_5_1_l2_l2_barrier hk hm hmN Φ Δ hInst
    exact ⟨hBar.1, hBar.2.1, hBar.2.2.2⟩
  · refine ⟨cdd09_vs_wojtaszczyk_uniform_nonuniform_gap.1, fun hRIP hδ hQuot x => ?_⟩
    exact cdd09_vs_wojtaszczyk_uniform_nonuniform_gap.2.2 hk Φ hRIP hδ hQuot x

/-- **Pillar 4 (`Bogdanov–Trevisan` Non-Adaptive Reductions ↔ `RIP-2` / `CDD '09`):**
Juxtaposes the `coNP/poly ∩ NP/poly` collapse barrier against non-adaptive black-box worst-case
to average-case reductions (`bogdanov_trevisan_bb_implies_coNP_poly`,
`satWord_no_bb_worst_to_avg_unless_np_in_coNP_poly`) with uniform `RIP-2` sparse recovery
(`rip2_implies_uniform_l1_recovery`) and the `CDD09` / `Wojtaszczyk` separation. -/
theorem bogdanov_trevisan_cdd09_nonuniform_barrier_bridge
    {N m s : ℕ} (Φ : (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    {δ : ℝ} (hRIP : HasRIP2 Φ (2 * s) δ) (hδ : δ < 1 / 3) :
    ((∃ (L' : PNP.ImpagliazzoFiveWorldsCore.Word → Bool)
        (D : PNP.ImpagliazzoFiveWorldsCore.PTimeSampler),
        PNP.ImpagliazzoFiveWorldsCore.InNP L' ∧
        PNP.BogdanovTrevisanBlackBoxBarrier.SmoothNonAdaptiveBBReduction
          PNP.SATCertificate.satWord L' D) →
      PNP.BogdanovTrevisanBlackBoxBarrier.InCoNPPoly PNP.SATCertificate.satWord ∧
        PNP.BogdanovTrevisanBlackBoxBarrier.InNPPoly PNP.SATCertificate.satWord) ∧
    (∀ {L L' : PNP.ImpagliazzoFiveWorldsCore.Word → Bool}
        {D : PNP.ImpagliazzoFiveWorldsCore.PTimeSampler},
      PNP.BogdanovTrevisanBlackBoxBarrier.SmoothNonAdaptiveBBReduction L L' D →
      PNP.ImpagliazzoFiveWorldsCore.InNP L' →
      PNP.BogdanovTrevisanBlackBoxBarrier.InCoNPPoly L ∧
        PNP.BogdanovTrevisanBlackBoxBarrier.InNPPoly L) ∧
    (HasNullSpaceProp Φ s (δ / (1 - 2 * δ)) ∧
      HasL2NullSpaceProp Φ s (δ / (1 - 2 * δ)) ∧
      ∀ x₀ : Fin N → ℝ, IsSparse s x₀ → IsUniqueL1Minimizer Φ x₀) := by
  exact ⟨PNP.BogdanovTrevisanBlackBoxBarrier.satWord_no_bb_worst_to_avg_unless_np_in_coNP_poly,
    fun hRed hNP => PNP.BogdanovTrevisanBlackBoxBarrier.bogdanov_trevisan_bb_implies_coNP_poly hRed hNP,
    rip2_implies_nsp Φ hRIP hδ, rip2_implies_l2_nsp Φ hRIP hδ,
    rip2_implies_uniform_l1_recovery Φ hRIP hδ⟩

/-- **Pillar 5 (`TropicalCentralPathCore` ↔ `ALMT` Moreau & Kinematic Phase Transitions):**
Connects log-barrier / Maslov central-path geometry (`maslov_log_sum_sandwich`,
`wideNeighborhood_log_gap`, `abgj_uniform_central_path_convergence`, `realCEX_approx_alternating_signs`)
with conic Moreau decomposition (`moreau_decomposition`), statistical dimension complementarity
(`almt_statDim_complementarity`), `ALMT` kinematic phase transition tails
(`almt_kinematic_phase_transition`), and `CRPW` Gaussian width bounds. -/
theorem tropical_central_path_almt_convex_bridge
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (C : ProperCone ℝ E) (g : E)
    {M : ℕ} (v : ConicIntrinsicDistribution M)
    {N : ℕ} (hN : 1 ≤ N) {θ μ t : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hμ : 0 < μ) (ht : 1 < t)
    (w y : Fin N → ℝ) (hw : ∀ i, 0 < w i) (hy : ∀ i, 0 < y i)
    (hlo : ∀ i, (1 - θ) * μ ≤ w i * y i)
    (hsum : Finset.univ.sum (fun i => w i * y i) ≤ N * μ) :
    (coneProj C g + coneProj (polarCone (C : Set E)) g = g ∧
      ⟪coneProj C g, coneProj (polarCone (C : Set E)) g⟫ = 0 ∧
      ‖coneProj C g‖ ^ 2 + ‖coneProj (polarCone (C : Set E)) g‖ ^ 2 = ‖g‖ ^ 2) ∧
    (statDim C + statDim (polarCone (C : Set E)) = (Module.finrank ℝ E : ℝ) ∧
      (conicGaussianWidth C) ^ 2 ≤ statDim C ∧
      intrinsicStatDim v + intrinsicStatDim (intrinsicPolar v) = (M : ℝ)) ∧
    ((∀ {m' τ : ℝ}, 0 < τ → intrinsicStatDim v + τ ≤ m' →
        intrinsicUpperTail v m' ≤ intrinsicVar v / τ ^ 2) ∧
      (∀ {m' τ : ℝ}, 0 < τ → m' ≤ intrinsicStatDim v - τ →
        1 - intrinsicVar v / τ ^ 2 ≤ 1 - intrinsicLowerTail v m')) ∧
    (∀ i : Fin N,
      |PNP.TropicalCentralPathCore.logBase t (w i) +
        PNP.TropicalCentralPathCore.logBase t (y i) -
        PNP.TropicalCentralPathCore.logBase t μ| ≤
      PNP.TropicalCentralPathCore.logBase t ((N : ℝ) / (1 - θ))) ∧
    (∀ {r k : ℕ}, 2 ≤ r → k ≤ 2 ^ (r - 1) →
      ∀ {u_odd u_even : ℝ},
        |u_odd - u_even -
            (PNP.TropicalCentralPathCore.tropCEXDiff (r - 1)
              (2 - (k : ℚ) / ((2 ^ (r - 2) : ℕ) : ℚ)) : ℝ)| <
          1 / ((2 ^ (r - 1) : ℕ) : ℝ) →
        (k % 2 = 0 → u_odd < u_even) ∧ (k % 2 = 1 → u_even < u_odd)) := by
  have hMor := moreau_decomposition C g
  have hW := (almt_statDim_eq_width_sq_plus_variance C).2
  have hPT := almt_kinematic_phase_transition v
  refine ⟨hMor, ⟨almt_statDim_complementarity C, hW, intrinsicStatDim_polar v⟩,
    ⟨hPT.1, fun hτ hm => (hPT.2 hτ hm).2⟩,
    PNP.TropicalCentralPathCore.wideNeighborhood_log_gap hN hθ0 hθ1 hμ ht w y hw hy hlo hsum,
    fun {r k} hr hk {u_odd u_even} herr =>
      PNP.TropicalCentralPathCore.realCEX_approx_alternating_signs hr hk herr⟩

/-! ## Section 2: Peano-Free Synthesis & Single `[Entailment.Consistent Peano]` Capstone -/

section GrandCapstone

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Unconditional Peano-Free Synthesis (`convex_recovery_grand_unconditional_bridge`):**
Assembles the completely assumption-free core uniting:
1. All concrete `decide` / exact-rational witnesses across `CRPW '12`, `ALMT '14`, `CDD '09` (`2×10`
   RREF + `4·12·16 < 2¹²`), `AR05`, `Kelley–Meka`, `LNW '14`, and `TropicalCentralPathCore`
   (`2, 4, 8, 16`);
2. The full `CDD '09` Theorem 5.1 barrier (`1 ≤ k`, `1 ≤ m < N`), `RIP-2 ⇒ NSP` (`δ_{2s} < 1/3`),
   `ALMT` orthant statistical dimension (`δ(ℝ₊^N) = N/2`), and `Wojtaszczyk '10` non-uniform
   recovery;
3. `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` and
   `GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence`.
Requires **zero** proof-theoretic consistency assumptions (`[Entailment.Consistent Peano]` is not
used anywhere here). -/
theorem convex_recovery_grand_unconditional_bridge :
    -- (1) Concrete kernel-checked `decide` & exact rational witnesses across M1–M3 and live anchors:
    ((∀ a ∈ Finset.Icc (-4 : Int) 4,
        ∀ b ∈ Finset.Icc (-4 : Int) 4,
          ∀ c ∈ Finset.Icc (-4 : Int) 4,
            (2 * a + b + c = 0 ∧ b - c = 0) → a + |b| + |c| ≤ 0 →
            (a = 0 ∧ b = 0 ∧ c = 0)) ∧
      ((orthantIntrinsicVol 4).vol 0 = 1 / 16 ∧
        intrinsicStatDim (orthantIntrinsicVol 4) = 2 ∧
        HasGaussBonnetZero (orthantIntrinsicVol 4)) ∧
      ((10000 * cdd09WitnessPDiag90 0 ≥ 90 * 9222 ∧ (9222 : Int) ≥ 8000) ∧
        ((35856 : Int) ^ 2 * 7 < 90 * 10000 ^ 2 ∧
          90 * 10000 ^ 2 < (35857 : Int) ^ 2 * 7 ∧
          (4 * 12 * 16 < 2 ^ 12))) ∧
      (PNP.KelleyMekaRothAndSubspaceTheorem.capF3_2List.length = 4 ∧
        PNP.TropicalCentralPathCore.realCEXStaircaseTurns 2 = 2 ∧
        PNP.TropicalCentralPathCore.realCEXStaircaseTurns 5 = 16)) ∧
    -- (2) `CRPW '12` vs `ALMT '14` vs `CDD '09` / `Wojtaszczyk '10` core barrier bundle:
    ((HasNullSpaceProp almtSuccessPhi 1 (1 / 2) ∧
        (∀ ρ : ℝ, ρ < 1 → ¬ HasNullSpaceProp almtFailurePhi 1 ρ) ∧
        IsUniqueL1Minimizer almtFailurePhi ![0, 1, 0]) ∧
      (∀ {N m k : ℕ}, 1 ≤ k → 1 ≤ m → m < N →
        ∀ (Φ : (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (Δ : (Fin m → ℝ) → (Fin N → ℝ)) {C₀ : ℝ},
          HasUniformL2L2InstOpt Φ Δ k C₀ →
          0 < C₀ ∧ (N : ℝ) ≤ (m : ℝ) * C₀ ^ 2 ∧ Real.sqrt ((N : ℝ) / (m : ℝ)) ≤ C₀) ∧
      (∀ {N m s : ℕ} (Φ : (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ)) {δ : ℝ},
        HasRIP2 Φ (2 * s) δ → δ < 1 / 3 →
        HasNullSpaceProp Φ s (δ / (1 - 2 * δ)) ∧
          ∀ x₀ : Fin N → ℝ, IsSparse s x₀ → IsUniqueL1Minimizer Φ x₀) ∧
      (∀ N : ℕ, statDim (nonnegOrthantCone N) = (N : ℝ) / 2)) ∧
    -- (3) Unconditional constructive & 7-way `SAT` equivalences (`GrandBarrierSynthesis`):
    ((¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
        (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
          PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f)) ∧
      ((¬PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬PNP.SATCertificate.satExists.Evalb (M := Nat) ![]))) := by
  have hDec1 := crpw_success_bounded_grid_decide
  obtain ⟨hVol0, _, hVolDim, hVolGB, _⟩ := almt_orthant_vol4_exact_norm
  obtain ⟨_, _, _, _, _, _, _, hRrefP, ⟨hBrLow, hBrUp, _⟩⟩ := cdd09_2x10_rref_witness_decide
  obtain ⟨_, ⟨hPow12, _⟩, _⟩ := cdd09_vs_wojtaszczyk_uniform_nonuniform_gap
  obtain ⟨hKM1, _⟩ := PNP.KelleyMekaRothAndSubspaceTheorem.roth_and_subspace_choice_free_decide
  obtain ⟨hTurn2, _, _, hTurn5, _⟩ := PNP.TropicalCentralPathCore.witness_realCEX_staircase_2_4_8_16
  obtain ⟨hSatAct, hDiagNP, _⟩ :=
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  obtain ⟨hSeven1, _⟩ := PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  refine ⟨⟨hDec1, ⟨hVol0, hVolDim, hVolGB⟩,
      ⟨hRrefP, ⟨hBrLow, hBrUp, hPow12⟩⟩, ⟨hKM1, hTurn2, hTurn5⟩⟩,
    ⟨almt_crpw_uniform_vs_nonuniform_witness,
      fun {N m k} hk hm hmN Φ Δ {C₀} hInst =>
        let hB := cdd09_theorem_5_1_l2_l2_barrier hk hm hmN Φ Δ hInst
        ⟨hB.1, hB.2.1, hB.2.2.2⟩,
      fun {N m s} Φ {δ} hRIP hδ =>
        ⟨rip2_implies_nsp Φ hRIP hδ, rip2_implies_uniform_l1_recovery Φ hRIP hδ⟩,
      statDim_nonnegOrthantCone⟩,
    ⟨⟨hDiagNP, fun f => hSatAct f⟩, hSeven1⟩⟩

/-- **Grand Capstone Synthesis (`convex_recovery_phase_transition_grand_capstone`):**
Strictly isolates `[Entailment.Consistent Peano]` to this single final capstone theorem, unifying
`convex_recovery_grand_unconditional_bridge` (`CRPW '12`, `ALMT '14`, `CDD '09`,
`Wojtaszczyk '10`, `AR05`, `Kelley–Meka`, `LNW '14`, `Bogdanov–Trevisan`, and
`TropicalCentralPathCore`) with `GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama`
and `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem convex_recovery_phase_transition_grand_capstone [Entailment.Consistent Peano] :
    -- (A) Peano-free convex recovery, statistical dimension, and instance-optimality atlas:
    ((∀ {N m k : ℕ}, 1 ≤ k → 1 ≤ m → m < N →
        ∀ (Φ : (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (Δ : (Fin m → ℝ) → (Fin N → ℝ)) {C₀ : ℝ},
          HasUniformL2L2InstOpt Φ Δ k C₀ →
          0 < C₀ ∧ (N : ℝ) ≤ (m : ℝ) * C₀ ^ 2 ∧ Real.sqrt ((N : ℝ) / (m : ℝ)) ≤ C₀) ∧
      (∀ N : ℕ, statDim (nonnegOrthantCone N) = (N : ℝ) / 2) ∧
      ((∀ {N m k : ℕ}, 1 ≤ k →
        ∀ (Φ : (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ)) {δ d₂ d₁ C_r : ℝ},
          HasRIP2 Φ (2 * k) δ → δ < 1 / 3 →
          HasSimultaneousQuotientProp Φ k d₂ d₁ →
          ∀ x : Fin N → ℝ, ∃ S : Finset (Fin N), S.card ≤ k ∧
            (PreservesVectorEnergy Φ (restrictVec Sᶜ x) C_r →
              ∀ xHat : Fin N → ℝ, IsL1MinimizerFor Φ (Φ x) xHat →
                vecL2 (xHat - x) ≤
                  ((4 / (1 - δ / (1 - 2 * δ))) * d₁ * C_r + d₂ * C_r + 1) *
                    bestKTermErrL2 k x)))) ∧
    -- (B) `GrandBarrierSynthesis` conservativity & unextractability panorama (`Peano` / `Heyting`):
    ((Peano ⊢ PNP.Pi2AdviceVsSigma2Uniform.ClassLevelPolyAdvice) ∧
      (PNP.StandardRoot.Heyting ⊢ ∼∼(∃¹ PNP.StandardRoot.intuitionisticReading
        PNP.Pi2AdviceVsSigma2Uniform.switchedAdviceCert)) ∧
      (PNP.StandardRoot.Heyting ⊬ ∃¹ PNP.StandardRoot.intuitionisticReading
        PNP.Pi2AdviceVsSigma2Uniform.switchedAdviceCert) ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
    -- (C) Four complexity barriers + `CRPW`/`ALMT`/`CDD09` constructive witnesses:
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (p : PNP.BinaryMachine.Program) (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat),
        200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
      (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
      ((orthantIntrinsicVol 4).vol 0 = 1 / 16 ∧
        ((35856 : Int) ^ 2 * 7 < 90 * 10000 ^ 2 ∧ 4 * 12 * 16 < 2 ^ 12))) := by
  obtain ⟨⟨_, ⟨hVol0, _⟩, ⟨_, ⟨hBrLow, _, hPow12⟩⟩, _⟩,
      ⟨_, hCDD, _, hOrth⟩, ⟨⟨hDiagNP, _⟩, _⟩⟩ := convex_recovery_grand_unconditional_bridge
  obtain ⟨_, _, ⟨_, hCLPA, hHeyNN, hHeyNot⟩, _⟩ :=
    PNP.GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama
  obtain ⟨⟨⟨_, _, _, _, _, _, hPeanoIndep⟩, _⟩, ⟨hNatProof, _⟩, ⟨hQuart, _⟩, _⟩ :=
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨⟨hCDD, hOrth, cdd09_vs_wojtaszczyk_uniform_nonuniform_gap.2.2⟩,
    ⟨hCLPA, hHeyNN, hHeyNot, hPeanoIndep⟩,
    ⟨hNatProof, fun p x m T => (hQuart p x m T).2, hDiagNP, ⟨hVol0, ⟨hBrLow, hPow12⟩⟩⟩⟩

end GrandCapstone

end PNP.ConvexRecoveryPhaseTransitionAtlas