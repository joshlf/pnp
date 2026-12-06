/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ChebyshevAGSPGappedChainCore
import PNP.OneDGappedAreaLawMPSTheorem
import PNP.LVVViableMPSGroundStateAlgCore
import PNP.GI13Quantum1DTIQMAExpCore
import PNP.ABNNLTSAndCCNNTGateLowerBoundCore
import PNP.GoodLTCAndQLDPCNLTSAtlas
import PNP.PaturiMarkovChebyshevDegreeLB
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# 1D Gapped Area Law, Chebyshev AGSPs, and Poly-Time MPS vs. Gapless `QMA_EXP` and `NLTS` Atlas

This cross-trunk synthesis module unifies the 1D gapped area law, Chebyshev Approximate Ground
State Projection (AGSP), and Landau–Vazirani–Vidick polynomial-time MPS ground-state core
(`PNP.ChebyshevAGSPGappedChainCore`, `PNP.OneDGappedAreaLawMPSTheorem`,
`PNP.LVVViableMPSGroundStateAlgCore`) with six live repository anchors:
- `PNP.GI13Quantum1DTIQMAExpCore` (gapless `1/T²` 1D TI `QMA_EXP` clock & `CPGW` fence);
- `PNP.ABNNLTSAndCCNNTGateLowerBoundCore` and `PNP.GoodLTCAndQLDPCNLTSAtlas` (`NLTS`, `CCNN23`,
  and good `LTC`/`qLDPC` lower bounds);
- `PNP.PaturiMarkovChebyshevDegreeLB` (Chebyshev derivative extremal growth `T_ℓ^{(k)}(1) ≤ ℓ^{2k}/k!`);
- `PNP.NaturalProofsBarrier` and `PNP.GrandBarrierSynthesis` (barrier synthesis).

This module contains **zero** direct `import Mathlib.*` declarations and isolates
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the single final
capstone theorem `one_d_area_law_vs_gapless_qma_exp_grand_capstone`.

## Bridges & Capstone

1. `bridge_chebyshev_agsp_and_paturi_markov` (Peano-free): Chebyshev AGSP ground-state
   preservation, sharp & exponential excited-state damping `Δ_ℓ ≤ 2 exp(-2ℓ √(γ / ‖H‖))`,
   MPO operator Schmidt rank `D_AGSP(r, ℓ) = (ℓ + 1)(r + 2)^ℓ`, and the Markov–Chebyshev
   extremal growth envelope via `chebyshev_iterate_deriv_eval_one_le`.
2. `bridge_1d_gapped_area_law_and_lvv_mps` (Peano-free): `D_AGSP · Δ < 1/2` geometric Schmidt
   decay `δ_{D^k} ≤ 3^{-k}`, `S(ρ_A) ≤ O(log D)` and ALV ('12) `Õ((log d)³ / γ)` area laws,
   uniform poly-bond MPS approximation, and LVV ('15) / ALVV ('17) `poly(N)` RG termination.
3. `bridge_gapless_1d_qma_exp_and_nlts_contrasts` (Peano-free): separation against `GI13` gapless
   `γ = Θ(1/T²) = 2^{-Ω(m)}` forcing `ℓ ≥ 2^{m - 2}`, Kitaev `0` vs. `Ω(1/T³)` history gap,
   `CPGW` thermodynamic undecidability fence, and `ABN '23` / `CCNN '23` / `qLDPC` `NLTS` bounds.
4. `bridge_natural_proofs_kernel_witnesses_and_scope` (Peano-free): Razborov–Rudich natural
   proofs barrier/evasion, all kernel `decide` witnesses, and explicit open-problem scoping
   (2D gapped area law, general `qPCP`, and `P ≠ NP` remain open; unrefereed preprints quarantined).
5. `one_d_area_law_vs_gapless_qma_exp_unconditional_core` (Peano-free) and
   `one_d_area_law_vs_gapless_qma_exp_grand_capstone` (sole Peano-isolated theorem).

## Literature

- Matthew B. Hastings, *J. Stat. Mech.* P08024 (2007), `doi:10.1088/1742-5468/2007/08/P08024`.
- Itai Arad, Zeph Landau, and Umesh Vazirani, *Phys. Rev. B* **85**:195145 (2012),
  `doi:10.1103/PhysRevB.85.195145`.
- Zeph Landau, Umesh Vazirani, and Thomas Vidick, *Nature Physics* **11**:566–569 (2015),
  `doi:10.1038/nphys3345` (conf. *ITCS '14*, `doi:10.1145/2554797.2554825`).
- Itai Arad, Zeph Landau, Umesh Vazirani, and Thomas Vidick, *Commun. Math. Phys.* **356**:65–105
  (2017), `doi:10.1007/s00220-017-2973-z` (conf. *ITCS '17*, `doi:10.4230/LIPIcs.ITCS.2017.46`).
-/

set_option autoImplicit false

namespace PNP.OneDAreaLawVsGaplessQMAExpAtlas

open PNP.ChebyshevAGSPGappedChainCore
open PNP.OneDGappedAreaLawMPSTheorem
open PNP.LVVViableMPSGroundStateAlgCore

/-! ## Section 1: Bridge 1 — Chebyshev AGSP & Paturi–Markov Extremal Growth (Peano-Free) -/

/-- **Bridge 1 (`bridge_chebyshev_agsp_and_paturi_markov`, Peano-free):**
Unifies ALV ('12) Chebyshev AGSP ground-state preservation (`K_ℓ(H) |ψ₀⟩ = |ψ₀⟩`), exponential
damping (`Δ_ℓ ≤ 2 exp(-2ℓ √(γ / ‖H‖))`), MPO operator Schmidt rank (`dAGSP r ℓ`), and the live
`PNP.PaturiSymApprox.chebyshev_iterate_deriv_eval_one_le` extremal amplification bound. -/
theorem bridge_chebyshev_agsp_and_paturi_markov :
    (∀ {n : Nat} (E : GappedEigenSystem n) (ℓ : Nat),
      polyOp (hamOp E) (chebAGSPPoly E.opNorm E.γ ℓ) (E.basis ⟨0, E.dim_pos⟩) =
        E.basis ⟨0, E.dim_pos⟩) ∧
    (∀ {normH γ E : ℝ}, 0 < γ → γ < normH → γ ≤ E → E ≤ normH → ∀ ℓ : Nat,
      |(chebAGSPPoly normH γ ℓ).eval E| ≤
        2 * Real.exp (-2 * (ℓ : ℝ) * Real.sqrt (γ / normH))) ∧
    (∀ {dL dR : Nat} (H_L : RealMat dL) (H_R : RealMat dR)
        (H_cross : BipartiteDecomp dL dR) (c : Nat → ℝ) (ℓ : Nat),
      (decompPolyTrunc ([(H_L, matId dR), (matId dL, H_R)] ++ H_cross) c ℓ).length ≤
        dAGSP H_cross.length ℓ) ∧
    (∀ (ℓ : Nat) {δ : ℝ}, 0 ≤ δ →
      (∀ k : Nat,
        0 ≤ (Polynomial.derivative^[k] (Polynomial.Chebyshev.T ℝ (ℓ : ℤ))).eval 1 ∧
        (Polynomial.derivative^[k] (Polynomial.Chebyshev.T ℝ (ℓ : ℤ))).eval 1 ≤
          (ℓ : ℝ) ^ (2 * k) / ((Nat.factorial k : Nat) : ℝ)) ∧
      |(Polynomial.Chebyshev.T ℝ (ℓ : ℤ)).eval (1 + δ)| ≤
        Real.exp ((ℓ : ℝ) ^ 2 * δ)) :=
  ⟨fun E ℓ => chebAGSP_ground_preservation E ℓ,
   fun hγ hlt hlo hhi ℓ => chebAGSP_exp_damping hγ hlt hlo hhi ℓ,
   fun H_L H_R H_cross c ℓ => (mpo_schmidt_rank_bound H_L H_R H_cross c ℓ).1,
   fun ℓ {_} hδ => bridge_chebyshev_agsp_to_paturi_markov ℓ hδ⟩

/-! ## Section 2: Bridge 2 — 1D Gapped Area Law & LVV ('15) Poly-Time MPS (Peano-Free) -/

/-- **Bridge 2 (`bridge_1d_gapped_area_law_and_lvv_mps`, Peano-free):**
Unifies the `D_AGSP · Δ < 1/2` Schmidt-tail geometric decay (`δ_{D^k} ≤ 3^{-k}`), the general
entropy bound `S(ρ_A) ≤ (9/4) log D + 5`, the ALV ('12) frustration-free `Õ((log d)³ / γ)` law,
the multi-cut poly-bond MPS theorem, and LVV ('15) / ALVV ('17) `poly(N)` RG termination. -/
theorem bridge_1d_gapped_area_law_and_lvv_mps :
    (∀ {M : Nat} (C : AGSPCertificate M) (k : Nat),
      schmidtTail C.spec.val (C.op.length ^ k) ≤ (1 / 3 : ℝ) ^ k) ∧
    (∀ {M : Nat} (C : AGSPCertificate M),
      entanglementEntropy C.spec.val ≤ (9 / 4 : ℝ) * Real.log (C.op.length : ℝ) + 5) ∧
    (∀ {M : Nat} (C : AGSPCertificate M) (d : Nat), 2 ≤ d →
      ∀ (γ C_log : ℝ), 0 < γ →
      Real.log (C.op.length : ℝ) ≤ C_log * (Real.log (d : ℝ)) ^ 3 / γ →
      entanglementEntropy C.spec.val ≤
        (9 / 4 : ℝ) * C_log * (Real.log (d : ℝ)) ^ 3 / γ + 5) ∧
    (∀ (N M : Nat), 2 ≤ N → ∀ (cuts : Fin (N - 1) → AGSPCertificate M) (D_max : Nat),
      (∀ c : Fin (N - 1), (cuts c).op.length ≤ D_max) →
      ∀ {ε : ℝ}, 0 < ε → ∀ k : Nat, (N : ℝ) ≤ (3 : ℝ) ^ k * ε ^ 2 →
      ∑ c : Fin (N - 1), schmidtTail (cuts c).spec.val (D_max ^ k) ≤ ε ^ 2) ∧
    (∀ (N d s_max D_max D_agsp ℓ C a : Nat),
      1 ≤ s_max → 1 ≤ D_max → 1 ≤ N →
      ∀ {Δ η_trim ε : ℝ} (hη : 0 ≤ η_trim), 0 ≤ Δ → Δ ≤ 1 → 0 < ε →
      η_trim ≤ ε ^ 2 / (N : ℝ) →
      s_max ≤ C * N ^ a → D_max ≤ C * N ^ a → D_agsp ≤ C * N ^ a → ℓ ≤ C * N ^ a →
      (lvvRun N d s_max D_max D_agsp Δ η_trim hη).projError ≤ ε ^ 2 ∧
      lvvTotalOps N d s_max D_max D_agsp ℓ ≤
        N * ((d * (C * N ^ a) ^ 3) ^ 3 + (C * N ^ a) * (d * (C * N ^ a)) ^ 2)) :=
  ⟨fun C k => agsp_schmidt_tail_exp_decay C k,
   fun C => agsp_entanglement_entropy_area_law C,
   fun C d hd γ C_log hγ hD => alv12_frustration_free_area_law C d hd γ C_log hγ hD,
   fun N M hN cuts D_max hD {_} hε k hk =>
     (oneD_gapped_poly_bond_mps_theorem N M hN cuts D_max hD _ hε k hk).2,
   fun N d s_max D_max D_agsp ℓ C a hs hD hN {_ _ _} hη hΔ0 hΔ1 hε hstep hs_p hD_p hA_p hℓ_p =>
     let h := lvv_alvv_poly_time_termination N d s_max D_max D_agsp ℓ C a
       hs hD hN hη hΔ0 hΔ1 hε hstep hs_p hD_p hA_p hℓ_p
     ⟨h.2.2.1, h.2.2.2⟩⟩

/-! ## Section 3: Bridge 3 — Gapless 1D `QMA_EXP` & Expander `NLTS` Contrasts (Peano-Free) -/

/-- **Bridge 3 (`bridge_gapless_1d_qma_exp_and_nlts_contrasts`, Peano-free):**
Contrasts the 1D gapped regime against:
1. `GI13` gapless 1D TI spin chains (`hprop_spectral_gap_exact`, `hprop_inv_sq_lower_bound`,
   `kitaev_geometric_lemma`, `feynman_kitaev_yes_vs_no_gap`, and
   `gi13_gapless_forces_exp_agsp_degree`: `γ = Θ(1/T²) = 2^{-Ω(m)}` forces `ℓ ≥ 2^{m - 2}`);
2. `CPGW`/`BCLPG` thermodynamic-limit undecidability fenced from finite-`N` bounds
   (`cpgw_thermodynamic_gap_undecidable_and_finite_fence`);
3. Higher-dimensional / expander `NLTS` (`abn23_nlts_log_depth_lb`,
   `ccnn23_linear_t_gate_lower_bound`, and `good_ltc_qldpc_unconditional_core`). -/
theorem bridge_gapless_1d_qma_exp_and_nlts_contrasts :
    ((∀ T : Nat, (∀ ψ : Fin (T + 1) → ℝ,
        (1 - Real.cos (Real.pi / (2 * (T : ℝ) + 2))) * PNP.GI13Quantum1D.vecNormSq ψ ≤
          PNP.GI13Quantum1D.hpropQuad T ψ) ∧
      (1 : ℝ) / (2 * ((T : ℝ) + 1) ^ 2) ≤
        1 - Real.cos (Real.pi / (2 * (T : ℝ) + 2))) ∧
      (∀ (m : Nat), 2 ≤ m → ∀ {normH : ℝ}, 8 ≤ normH → ∀ ℓ : Nat,
        2 ≤ |(Polynomial.Chebyshev.T ℝ (ℓ : ℤ)).eval
            (alvAffineMap normH
              (1 - Real.cos (Real.pi / (2 * (PNP.GI13Quantum1D.binaryClockCapacity m : ℝ) + 2)))
              0)| →
          ((PNP.GI13Quantum1D.binaryClockCapacity m : ℝ) + 1) / 4 ≤ (ℓ : ℝ)) ∧
      (∀ {n : Nat} (c : ℝ), 0 ≤ c → ∀ (ψ p₁ p₂ : Fin n → ℝ),
        PNP.GI13Quantum1D.vecDot ψ p₁ = PNP.GI13Quantum1D.vecNormSq p₁ →
        PNP.GI13Quantum1D.vecDot ψ p₂ = PNP.GI13Quantum1D.vecNormSq p₂ →
        (PNP.GI13Quantum1D.vecDot p₁ p₂) ^ 2 ≤
          c ^ 2 * (PNP.GI13Quantum1D.vecNormSq p₁ * PNP.GI13Quantum1D.vecNormSq p₂) →
        (1 - c) * PNP.GI13Quantum1D.vecNormSq ψ ≤
          PNP.GI13Quantum1D.vecNormSq (ψ - p₁) + PNP.GI13Quantum1D.vecNormSq (ψ - p₂)) ∧
      (¬ ComputablePred PNP.GI13Quantum1D.CPGWThermodynamicGapped ∧
        ¬ REPred PNP.GI13Quantum1D.CPGWThermodynamicGapped)) ∧
    ((∀ {n D k d r : Nat} (μ : PNP.ABNNLTSAndCCNNTGateLowerBoundCore.ProbF2 n)
        (G : PNP.ABNNLTSAndCCNNTGateLowerBoundCore.LightconeGraph n D k),
      PNP.ABNNLTSAndCCNNTGateLowerBoundCore.RespectsLightcones μ G →
      ∀ c₁ c₂ : PNP.ResXorLinearAlgebraCore.F2Vec n,
      d ≤ PNP.ABNNLTSAndCCNNTGateLowerBoundCore.hammingDist c₁ c₂ → 2 * r < d →
      ∀ S₁ S₂ : Finset (PNP.ResXorLinearAlgebraCore.F2Vec n),
      (∀ x ∈ S₁, PNP.ABNNLTSAndCCNNTGateLowerBoundCore.hammingDist x c₁ ≤ r) →
      (∀ y ∈ S₂, PNP.ABNNLTSAndCCNNTGateLowerBoundCore.hammingDist y c₂ ≤ r) →
      4 * PNP.ABNNLTSAndCCNNTGateLowerBoundCore.probEvent μ S₁ *
          PNP.ABNNLTSAndCCNNTGateLowerBoundCore.probEvent μ S₂ *
          ((d - 2 * r : Nat) : Rat) ^ 2 ≤
        (n : Rat) * ((k ^ (2 * D) : Nat) : Rat)) ∧
      (∀ {n t : Nat}, 0 < n → ∀ {s2Inv ε : Rat}, 0 ≤ s2Inv → s2Inv ≤ 3 / 4 →
        ∀ st : PNP.ABNNLTSAndCCNNTGateLowerBoundCore.StabilizedStateBloch n,
        (∀ i : Fin n, 0 ≤ PNP.ABNNLTSAndCCNNTGateLowerBoundCore.magicLocalEnergy s2Inv
          (st.xExp i) (st.yExp i)) →
        n - t ≤ PNP.ResXorLinearAlgebraCore.f2Dim
          (st.gens.map PNP.ABNNLTSAndCCNNTGateLowerBoundCore.toSympVec) →
        PNP.ABNNLTSAndCCNNTGateLowerBoundCore.magicHamiltonianEnergy s2Inv st ≤ ε →
        (1 - 8 * ε) * (n : Rat) ≤ (t : Rat)) ∧
      (∀ n : Nat, 0 < n → PNP.ABNNLTSAndCCNNTGateLowerBoundCore.LocallyTestableCSS
        (PNP.TensorCodeRobustTestabilityDELMCore.repPairCSS n) 1 n)) :=
  ⟨⟨fun T => ⟨(PNP.GI13Quantum1D.hprop_spectral_gap_exact T).1,
      PNP.GI13Quantum1D.hprop_inv_sq_lower_bound T⟩,
    fun m hm {_} hnorm ℓ => (gi13_gapless_forces_exp_agsp_degree m hm hnorm ℓ).2.2.2,
    fun {_} c hc ψ p₁ p₂ hp1 hp2 hcos =>
      PNP.GI13Quantum1D.kitaev_geometric_lemma c hc ψ p₁ p₂ hp1 hp2 hcos,
    ⟨PNP.GI13Quantum1D.cpgw_thermodynamic_gap_undecidable_and_finite_fence.1,
      PNP.GI13Quantum1D.cpgw_thermodynamic_gap_undecidable_and_finite_fence.2.1⟩⟩,
   ⟨fun {_ _ _ _ _} μ G hL c₁ c₂ hdist hr S₁ S₂ h1 h2 =>
      PNP.ABNNLTSAndCCNNTGateLowerBoundCore.abn23_nlts_log_depth_lb μ G hL c₁ c₂ hdist hr
        S₁ S₂ h1 h2,
    fun {_ _} hn {_ _} hs0 hs3 st hloc hdim he =>
      (PNP.ABNNLTSAndCCNNTGateLowerBoundCore.ccnn23_linear_t_gate_lower_bound
        hn hs0 hs3 st hloc hdim he).2,
    PNP.GoodLTCAndQLDPCNLTSAtlas.good_ltc_qldpc_unconditional_core.1⟩⟩

/-! ## Section 4: Bridge 4 — Natural Proofs, Kernel Witnesses, & Scope Guard (Peano-Free) -/

/-- **Bridge 4 (`bridge_natural_proofs_kernel_witnesses_and_scope`, Peano-free):**
Combines `PNP.NaturalProofsBarrier` (Razborov–Rudich barrier and anti-large evasion), all
kernel-checked `decide` witnesses across this cluster and `GI13Quantum1D`, and the explicit
open-problem and preprint-quarantine guard (`open_problem_and_quarantine_guard`). -/
theorem bridge_natural_proofs_kernel_witnesses_and_scope :
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        PNP.NaturalProofsBarrier.UsefulAgainstBitSize
          (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n →
          PNP.NaturalProofsBarrier.uniformHits
            (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1))) ∧
    ((chebEvalHomogInt 2 (alvAffineNumInt 5 1 0) (5 - 1) = 56 ∧
      dAGSP 4 2 = 108 ∧
      (lvvRunInt 4 2 8 4 2).site = 4 ∧
      lvvTotalOps 4 2 8 4 2 3 = 8389376) ∧
      (2 * 70 ^ 2 < 100 ^ 2 ∧ 100 ^ 2 < 2 * 71 ^ 2)) ∧
    (canonicalOpenProblemGuard.twoDAreaLawOpen ∧
      canonicalOpenProblemGuard.generalQPCPOpen ∧
      canonicalOpenProblemGuard.pNeqNPOpen ∧
      canonicalOpenProblemGuard.peerReviewedCoreOnly = true) :=
  ⟨⟨PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
    fun S hS => let h := PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large S hS
      ⟨h.1, h.2.1⟩⟩,
   ⟨⟨chebAGSP_witness_decide.1, schmidt_rank_witness_decide.1,
     lvv_rg_loop_witness_decide.1, lvv_rg_loop_witness_decide.2.2.2.2⟩,
    PNP.GI13Quantum1D.hprop_T1_eigenvalue_envelope_decide⟩,
   open_problem_and_quarantine_guard⟩

/-- **Unconditional Peano-Free Core (`one_d_area_law_vs_gapless_qma_exp_unconditional_core`):**
Packages Bridges 1–4 with zero arithmetic-consistency hypothesis. -/
theorem one_d_area_law_vs_gapless_qma_exp_unconditional_core :
    (∀ {n : Nat} (E : GappedEigenSystem n) (ℓ : Nat),
      polyOp (hamOp E) (chebAGSPPoly E.opNorm E.γ ℓ) (E.basis ⟨0, E.dim_pos⟩) =
        E.basis ⟨0, E.dim_pos⟩) ∧
    (∀ {normH γ E : ℝ}, 0 < γ → γ < normH → γ ≤ E → E ≤ normH → ∀ ℓ : Nat,
      |(chebAGSPPoly normH γ ℓ).eval E| ≤
        2 * Real.exp (-2 * (ℓ : ℝ) * Real.sqrt (γ / normH))) ∧
    (∀ {M : Nat} (C : AGSPCertificate M),
      entanglementEntropy C.spec.val ≤ (9 / 4 : ℝ) * Real.log (C.op.length : ℝ) + 5) ∧
    (∀ (N d s_max D_max D_agsp ℓ C a : Nat),
      1 ≤ s_max → 1 ≤ D_max → 1 ≤ N →
      ∀ {Δ η_trim ε : ℝ} (hη : 0 ≤ η_trim), 0 ≤ Δ → Δ ≤ 1 → 0 < ε →
      η_trim ≤ ε ^ 2 / (N : ℝ) →
      s_max ≤ C * N ^ a → D_max ≤ C * N ^ a → D_agsp ≤ C * N ^ a → ℓ ≤ C * N ^ a →
      (lvvRun N d s_max D_max D_agsp Δ η_trim hη).projError ≤ ε ^ 2) ∧
    (¬ ComputablePred PNP.GI13Quantum1D.CPGWThermodynamicGapped ∧
      ¬ REPred PNP.GI13Quantum1D.CPGWThermodynamicGapped) ∧
    (canonicalOpenProblemGuard.twoDAreaLawOpen ∧
      canonicalOpenProblemGuard.generalQPCPOpen ∧
      canonicalOpenProblemGuard.pNeqNPOpen ∧
      canonicalOpenProblemGuard.peerReviewedCoreOnly = true) :=
  ⟨bridge_chebyshev_agsp_and_paturi_markov.1,
   bridge_chebyshev_agsp_and_paturi_markov.2.1,
   bridge_1d_gapped_area_law_and_lvv_mps.2.1,
   fun N d s_max D_max D_agsp ℓ C a hs hD hN {_ _ _} hη hΔ0 hΔ1 hε hstep hs_p hD_p hA_p hℓ_p =>
     (bridge_1d_gapped_area_law_and_lvv_mps.2.2.2.2
       N d s_max D_max D_agsp ℓ C a hs hD hN hη hΔ0 hΔ1 hε hstep hs_p hD_p hA_p hℓ_p).1,
   bridge_gapless_1d_qma_exp_and_nlts_contrasts.1.2.2.2,
   bridge_natural_proofs_kernel_witnesses_and_scope.2.2⟩

/-! ## Section 5: Peano-Isolated Grand Capstone -/

section PeanoIsolatedCapstone

/-- **Grand Capstone (`one_d_area_law_vs_gapless_qma_exp_grand_capstone`):**
Unites the Peano-free 1D gapped area law, Chebyshev AGSP, poly-bond MPS, LVV ('15) poly-time RG,
and gapless `GI13` `QMA_EXP` / `ABN '23` `NLTS` synthesis with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly to this single
final capstone theorem. -/
theorem one_d_area_law_vs_gapless_qma_exp_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {n : Nat} (E : GappedEigenSystem n) (ℓ : Nat),
        polyOp (hamOp E) (chebAGSPPoly E.opNorm E.γ ℓ) (E.basis ⟨0, E.dim_pos⟩) =
          E.basis ⟨0, E.dim_pos⟩) ∧
      (∀ {M : Nat} (C : AGSPCertificate M),
        entanglementEntropy C.spec.val ≤ (9 / 4 : ℝ) * Real.log (C.op.length : ℝ) + 5) ∧
      (¬ ComputablePred PNP.GI13Quantum1D.CPGWThermodynamicGapped) ∧
      (canonicalOpenProblemGuard.twoDAreaLawOpen ∧
        canonicalOpenProblemGuard.generalQPCPOpen ∧
        canonicalOpenProblemGuard.pNeqNPOpen ∧
        canonicalOpenProblemGuard.peerReviewedCoreOnly = true)) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) :=
  have hgb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨one_d_area_law_vs_gapless_qma_exp_unconditional_core.1,
    one_d_area_law_vs_gapless_qma_exp_unconditional_core.2.2.1,
    one_d_area_law_vs_gapless_qma_exp_unconditional_core.2.2.2.2.1.1,
    one_d_area_law_vs_gapless_qma_exp_unconditional_core.2.2.2.2.2⟩,
   ⟨hgb.1.1.1, hgb.1.1.2.2.2.2.2.2⟩⟩

end PeanoIsolatedCapstone

end PNP.OneDAreaLawVsGaplessQMAExpAtlas
