/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BEGKPotentialCapacityAndHittingCore
import PNP.FreidlinWentzellAndHolleyStroockCore
import PNP.SasakiHajekJerrumLocalMCMCBarrier
import PNP.ChenEldanLocalizationMLSICore
import PNP.SpectralIndependenceCore
import PNP.SamplingPhaseTransitionJVV86Atlas
import PNP.BCEIPBlackBoxPLSSeparationsCore
import PNP.ColoredPLSAndT22Core
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Metastability, Potential-Theoretic Capacity, & Local-MCMC Barrier Atlas

This capstone atlas synthesizes the complete three-module metastability and local-MCMC lower-bound
formalization (`BEGKPotentialCapacityAndHittingCore`, `FreidlinWentzellAndHolleyStroockCore`, and
`SasakiHajekJerrumLocalMCMCBarrier`) together with **six live cross-module bridges** into the
repository's sampling, `TFNP`/`PLS`/`CPLS`, natural-proofs, and arithmetic-barrier infrastructure:

1. **Core Formalization (`BEGK`, `Freidlin–Wentzell`, `Holley–Stroock`, `Hajek`, `Sasaki–Hajek`,
   `Jerrum`):**
   - Anton Bovier, Michael Eckhoff, Véronique Gayrard, and Markus Klein (*Commun. Math. Phys.*
     228:219–255, 2002, `doi:10.1007/s002200200609`; *J. Eur. Math. Soc.* 6(4):399–424, 2004,
     `doi:10.4171/JEMS/14`; *J. Eur. Math. Soc.* 7(1):69–99, 2005, `doi:10.4171/JEMS/22`) and
     Anton Bovier & Frank den Hollander (*Metastability*, Springer, 2015,
     `doi:10.1007/978-3-319-24777-9`) — discrete Green's identity, Dirichlet & Thomson variational
     principles, exact BEGK potential-theoretic mean hitting-time identity
     `E_{x₀}[τ_B] = ⟨π, h_{x₀, B}⟩ / Cap_π(x₀, B)`, linear `Cap / π(A)` low-lying spectra
     eliminating Cheeger's quadratic `Φ²` loss, and the explicit cyclic 4-state witness
     `E₀[τ₃] = 101 / 11`.
   - M. I. Freidlin & A. D. Wentzell (*Random Perturbations of Dynamical Systems*, Springer, 2012,
     `doi:10.1007/978-3-642-25847-3`), Amir Dembo & Ofer Zeitouni (2010,
     `doi:10.1007/978-3-642-03311-7`), Monroe D. Donsker & S. R. S. Varadhan (*Comm. Pure Appl.
     Math.* 28(1):1–47, 1975, `doi:10.1002/cpa.3160280102`), Richard Holley & Daniel Stroock
     (*Commun. Math. Phys.* 115:553–569, 1988, `doi:10.1007/BF01224127`), Bruce Hajek (*Math. Oper.
     Res.* 13(2):311–329, 1988, `doi:10.1287/moor.13.2.311`), and Olivier Catoni (*Ann. Probab.*
     20(3):1109–1146, 1992, `doi:10.1214/aop/1176989682`) — discrete quasipotentials, ultrametric
     communication heights, `exp(-osc(U)/T)` spectral-gap & `MLSI` perturbation, and Hajek's exact
     critical-depth `T(t) ≥ d* / log(t + 2)` cooling necessity and sufficiency.
   - Gale H. Sasaki & Bruce Hajek (*J. ACM* 35(2):387–403, 1988, `doi:10.1145/42282.46160`) and
     Mark Jerrum (*Random Struct. Algorithms* 3(4):347–359, 1992, `doi:10.1002/rsa.3240030402`) —
     exponential `2^{Ω(n)}` bipartite-matching and `n^{Ω(log n)}` planted-clique bottlenecks for
     local Metropolis chains, contrasted sharply with Edmonds augmenting paths,
     Alon–Krivelevich–Sudakov `k ≥ c√n` spectral recovery, and non-reversible cycles.

2. **Verified Live Cross-Module Bridges (Bridges 1–6):**
   - **Bridge 1 (`ChenEldanLocalizationMLSICore` & `SpectralIndependenceCore`):** Unites
     `η`-spectral independence, variance factorization, `MLSI` `O(n log(n / ε))` Glauber mixing, and
     `O(n)` KL vs. `2^n - 1` `χ²` separation with Holley–Stroock `exp(-osc(U)/T)` `MLSI`/Poincaré
     perturbation, BEGK mean hitting times, and Hajek cooling optimality.
   - **Bridge 2 (`SamplingPhaseTransitionJVV86Atlas`, `SlySunPhaseCoexistenceHardnessCore`, &
     `BISIndependentSetCNFCore`):** Unites subcritical tree-uniqueness (`λ_c(Δ)`), `JVV86`
     `FPRAS ↔ FPAUS`, supercritical `Sly–Sun` `K_{m,m}` coexistence, `#BIS` open-boundary respect,
     and `BIS` `cliqueCNF` `O(N^k)` `DAGRes` refutations with Sasaki–Hajek vs. Edmonds and Jerrum vs.
     AKS `√n` scope guards.
   - **Bridge 3 (`BCEIPBlackBoxPLSSeparationsCore` & `ColoredPLSAndT22Core`):** Contrasts local
     energy landscapes (`Hajek` multilevel ladder traps and `Sasaki–Hajek` plateaus) against
     black-box `TFNP` separations (`{PPAD, PPADS, PPA, PPP} ⊈ PLS`, `PLS ⊈ {PPA_p, PPA, PPAD}`)
     and bounded-arithmetic totalities (`T²₂ ⊢ CPLS`, `S²₂ ⊢ LogColorCPLS`, `LogLevelCPLS ∈ FP`).
   - **Bridge 4 (`NaturalProofsBarrier`):** Connects Razborov–Rudich natural-proofs obstruction,
     anti-large usefulness, and non-extensional tableau compilation with why local-MCMC bottlenecks
     do not prove unrestricted `P` or circuit lower bounds.
   - **Unconditional Core (`metastability_capacity_local_mcmc_unconditional_core`):** Combines the
     three core modules and Bridges 1–4 plus the choice-free Shannon separation
     `diagonalHardLang ∉ P/poly` from `GrandBarrierSynthesis` with **ZERO** arithmetic-consistency
     hypotheses.
   - **Bridge 6 & Unified Capstone (`bridge_metastability_peano_incompleteness`,
     `metastability_capacity_and_local_mcmc_atlas`):** Strictly isolates
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to these final two theorems.

## Prior Art & Honest Scope

- Prior Lean 4 Markov-chain, conductance, hitting-time, planted-clique, and Edmonds matching
  conventions are credited to `https://github.com/cslib-community/cslib-frontier` (`Conductance.lean`,
  `HittingTime.lean`, `DonskerVaradhan.lean`, `PlantedClique/*`, `Edmonds.lean`).
- Local-MCMC exponential/quasipolynomial lower bounds hold strictly for local reversible Metropolis
  dynamics; `BipartiteMatching ∈ P`, `PlantedClique` at `k = o(√n)` in `P` remains open, and
  unrelativized `P vs NP` remains open.
-/

set_option autoImplicit false

namespace PNP.MetastabilityCapacityAndLocalMCMCAtlas

open PNP.JVV86SelfReducibleTreeCore
open PNP.JVV86CountSampleEquivTheorem
open PNP.IndependentSetAndVertexCoverCNFCore (IsIndSet)
open PNP.SpectralIndependenceCore
open PNP.ChenEldanLocalizationMLSICore
open PNP.SlySunPhaseCoexistenceHardnessCore
open PNP.BISIndependentSetCNFCore
open PNP.SamplingPhaseTransitionJVV86Atlas
open PNP.BEGKPotentialCapacityAndHittingCore
open PNP.FreidlinWentzellAndHolleyStroockCore
open PNP.SasakiHajekJerrumLocalMCMCBarrier

/-! ## Section 1 — Bridge 1: `Chen–Eldan` `MLSI`, `SpectralIndependence`, BEGK Capacity, & Annealing -/

/-- **Bridge 1 (`bridge_mlsi_holley_stroock_annealing`):**
Connects `SpectralIndependenceCore` (`varianceFactorization_implies_glauber_spectralGap`) and
`ChenEldanLocalizationMLSICore` (`O(n log(n / ε))` `MLSI` mixing, `O(n)` KL vs. `2^n - 1` `χ²`
divergence) with:
1. Rational-to-real `MLSI` and spectral-gap embedding (`ofRatDist_satisfiesMLSI`) plus
   Holley–Stroock (1988) `exp(-β · osc(U))` Metropolis spectral-gap and `MLSI` perturbation bounds;
2. BEGK discrete Green's identity, Thomson flow duality, exact mean hitting-time identity
   `E_{x₀}[τ_B] = ⟨π, h⟩ / Cap_π(x₀, B)`, Cheeger quadratic-loss witness, and the cyclic 4-state
   witness `E₀[τ₃] = 101 / 11`;
3. Hajek (1988) critical-depth `p`-series dichotomy, multilevel ladder necessity (`d* = 2`,
   cooling `c < 2` trapped at `0`), and Holley–Stroock sufficient cooling convergence (`C > osc(U)`).
-/
theorem bridge_mlsi_holley_stroock_annealing :
    -- (A) Spectral Independence, `Chen–Eldan` `MLSI`, & Holley–Stroock perturbation:
    ((∀ {n : Nat} (hn : 0 < n) (G : PNP.GraphOrderingPrincipleCore.SimpleGraphSpec n)
        (lam : ℚ) (hlam : 0 ≤ lam) {C : ℚ} (hC : 0 < C),
        HasVarianceFactorization G lam hlam C →
        SpectralGap (glauberKernel hn G lam hlam) (hardcoreGibbs G lam hlam) (1 / (C * (n : ℚ)))) ∧
      (∀ {n : Nat} (hn : 0 < n) (G : PNP.GraphOrderingPrincipleCore.SimpleGraphSpec n)
        (lam : ℚ) (hlam : 0 < lam) {K : (Fin n → Bool) → RatDist (Fin n → Bool)} {c ε : ℝ},
        0 < c → c ≤ (n : ℝ) → 0 < ε →
        IsReversible K (hardcoreGibbs G lam (le_of_lt hlam)) →
        DiscreteEntropyContraction K (hardcoreGibbs G lam (le_of_lt hlam)) (c / (n : ℝ)) →
        ∀ t : Nat,
          ((n : ℝ) / c) * Real.log (((n : ℝ) * Real.log (1 + (lam : ℝ))) / ε ^ 2) ≤ (t : ℝ) →
          (tvDist (markovRun K t (diracDist (fun _ => false)))
            (hardcoreGibbs G lam (le_of_lt hlam)) : ℝ) ≤ ε) ∧
      (∀ n : Nat,
        chiSqDist (diracDist (fun _ => false)) (hardcoreGibbs (emptyGraph n) 1 (by norm_num)) =
          (2 : ℚ) ^ n - 1 ∧
        discreteKL (diracDist (fun _ => false)) (hardcoreGibbs (emptyGraph n) 1 (by norm_num)) =
          (n : ℝ) * Real.log 2) ∧
      (∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
        (Q : α → RatDist α) (U : α → ℝ) {β γ₀ ρ₀ : ℝ},
        0 ≤ β → 0 ≤ γ₀ → 0 ≤ ρ₀ →
        RealSpectralGap (fun x => ofRatDist (Q x)) realUnif γ₀ →
        RealSatisfiesMLSI (fun x => ofRatDist (Q x)) realUnif ρ₀ →
        RealSpectralGap (metropolisRealKernel Q U β) (gibbsRealDist U β)
          (γ₀ * Real.exp (-β * potentialOsc U)) ∧
        RealSatisfiesMLSI (metropolisRealKernel Q U β) (gibbsRealDist U β)
          (ρ₀ * Real.exp (-β * potentialOsc U)))) ∧
    -- (B) BEGK potential theory, linear `Cap / π` gap vs. Cheeger `Φ²`, & cyclic 4-state witness:
    ((∀ {α : Type} [Fintype α] [DecidableEq α] {K : α → RatDist α} {π : RatDist α},
        IsReversible K π → ∀ {x₀ : α} {B : Finset α}, x₀ ∉ B →
        ∀ {h m : α → ℚ}, IsEquilibriumPotential K {x₀} B h → IsMeanHittingTime K B m →
        0 < dirichletForm K π h → m x₀ = expect π h / dirichletForm K π h) ∧
      (∀ {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε ≤ 1),
        let K := twoWellKernel ε (le_of_lt hε0) hε1
        let π : RatDist Bool := @unifDist Bool _ ⟨false⟩
        SpectralGap K π (2 * ε) ∧
        (conductance K π (fun b => decide (b = false))) ^ 2 / 2 < 2 * ε) ∧
      (dirichletForm cyc4Kernel cyc4Pi cyc4H = 11 / 152 ∧
       expect cyc4Pi cyc4H = 101 / 152 ∧
       cyc4M 0 = 101 / 11 ∧
       cyc4M 0 = expect cyc4Pi cyc4H / dirichletForm cyc4Kernel cyc4Pi cyc4H)) ∧
    -- (C) Hajek critical-depth necessity (`d* = 2`) & Holley–Stroock cooling sufficiency:
    ((∀ {c d : ℝ}, 0 < c → 0 < d →
        (Summable (fun t : Nat => Real.exp (-d / (c / Real.log ((t + 2 : Nat) : ℝ)))) ↔ c < d)) ∧
      (stateDepth ladderAdj ladderU 0 = 2 ∧ criticalDepth ladderAdj ladderU = 2) ∧
      (∀ {c : ℝ}, 0 < c → c < 2 →
        ¬ Filter.Tendsto
            (fun t => realProbSet
              (annealRun ladderQ ladderUR (fun s => Real.log ((s + 2 : Nat) : ℝ) / c)
                (realDirac 0) t)
              (globalMinSet ladderU))
            Filter.atTop (nhds 1)) ∧
      (∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
        {Q : α → RatDist α}, (∀ x y : α, (Q x).p y = (Q y).p x) →
        ∀ (U : α → ℝ) {γ₀ C : ℝ}, 0 < γ₀ → potentialOsc U < C →
        RealSpectralGap (fun x => ofRatDist (Q x)) realUnif γ₀ →
        ∀ ν₀ : RealDist α,
          let β : Nat → ℝ := fun t => Real.log ((t + 2 : Nat) : ℝ) / C
          let K : Nat → α → RealDist α := fun t => realLazyKernel (metropolisRealKernel Q U (β t))
          Filter.Tendsto (fun t => realProbSet (inhomogRun K ν₀ t) (globalMinSetR U))
            Filter.atTop (nhds 1))) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ladder_criticalDepth_eq_two, ?_, ?_⟩⟩
  · intro n hn G lam hlam C hC hvf
    exact (varianceFactorization_implies_glauber_spectralGap hn G lam hlam hC hvf).1
  · intro n hn G lam hlam K c ε hc0 hcn hε hrev hdec t ht
    exact mlsi_optimal_glauber_mixing_time hn G lam hlam hc0 hcn hε hrev hdec t ht
  · intro n
    exact ⟨(emptyGraph_chiSq_exp_vs_kl_linear n).2.1,
      (emptyGraph_chiSq_exp_vs_kl_linear n).2.2⟩
  · intro α _ _ _ Q U β γ₀ ρ₀ hβ hγ₀ hρ₀ hgap hmlsi
    exact ⟨metropolis_holley_stroock_spectralGap Q U hβ hγ₀ hgap,
      metropolis_holley_stroock_mlsi Q U hβ hρ₀ hmlsi⟩
  · intro α _ _ K π hrev x₀ B hx₀ h m heq hm hpos
    exact (begk_mean_hitting_time_identity hrev hx₀ heq hm).2 hpos
  · intro ε hε0 hε1
    have hw := cheeger_quadratic_loss_vs_begk_witness hε0 hε1
    exact ⟨hw.2.2.2.2.2.1, hw.2.2.2.2.2.2⟩
  · have hcyc := cyc4_begk_hitting_full_witness
    exact ⟨hcyc.2.2.2.2.1, hcyc.2.2.2.2.2.1, hcyc.2.2.2.2.2.2.1, hcyc.2.2.2.2.2.2.2⟩
  · intro c d hc hd
    exact hajek_log_cooling_series_iff hc hd
  · intro c hc0 hc2
    exact hajek_multilevel_ladder_necessity hc0 hc2
  · intro α _ _ _ Q hsym U γ₀ C hγ₀ hC hgap ν₀
    exact (holley_stroock_annealing_convergence hsym U hγ₀ hC hgap ν₀).2.2

/-! ## Section 2 — Bridge 2: Phase Coexistence, `JVV86`, `BIS`, & Local-MCMC Barriers -/

/-- **Bridge 2 (`bridge_sampling_coexistence_and_jerrum_clique`):**
Bridges `SamplingPhaseTransitionJVV86Atlas`, `SlySunPhaseCoexistenceHardnessCore`, and
`BISIndependentSetCNFCore` with `SasakiHajekJerrumLocalMCMCBarrier`:
- Contrasts subcritical tree uniqueness (`λ_c(3) = 4`, `λ_c(4) = 27/16`) and `JVV86`
  `HasFPRAS ↔ HasFPAUS` against supercritical `Sly–Sun` `K_{m,m}` phase coexistence and strict
  `#BIS` open-boundary preservation;
- Synthesizes Sasaki–Hajek `2^{Ω(m)}` matching Metropolis bottlenecks vs. Edmonds augmenting paths,
  Jerrum `2^{a²/2}` planted-clique bottlenecks vs. `cliqueCNF` `DAGRes` refutations and
  AKS `k ≥ c√n` recovery, plus detailed-balance sharpness (`nonRev4Cycle`). -/
theorem bridge_sampling_coexistence_and_jerrum_clique :
    -- (A) Hardcore uniqueness sharpness, `JVV86`, `Sly–Sun`, & `#BIS`:
    ((treeUniquenessThreshold 3 = 4 ∧ treeUniquenessThreshold 4 = 27 / 16) ∧
      (∀ {R : PolyBalancedSelfReducible}
        {hnonemptyW : ∀ x, Nonempty (R.Witness x)}
        {hdepthAll : ∀ x y,
          @SelfReducibleTree.depth (R.Node x) (R.Witness x) (R.fintypeW x) (R.decEqW x)
            (R.tree x) y ≤ R.depthBound.eval (R.size x) + 1}
        {hnonemptyAll : ∀ x y,
          0 < @SelfReducibleTree.count (R.Node x) (R.Witness x) (R.fintypeW x) (R.decEqW x)
            (R.tree x) y}
        (M : JVVPolyReductionModel R hnonemptyW hdepthAll hnonemptyAll),
        HasFPRAS M ↔ HasFPAUS M) ∧
      (∀ {m : Nat} (hm : 0 < m) {lam : ℚ} (hlam : 0 < lam) {γ : ℚ},
        SpectralGap
          (glauberKernel (show 0 < m + m by omega) (completeBipartiteGraph m) lam (le_of_lt hlam))
          (hardcoreGibbs (completeBipartiteGraph m) lam (le_of_lt hlam)) γ →
        conductance
          (glauberKernel (show 0 < m + m by omega) (completeBipartiteGraph m) lam (le_of_lt hlam))
          (hardcoreGibbs (completeBipartiteGraph m) lam (le_of_lt hlam)) (leftPhase m) ≤
            1 / ((1 + lam) ^ m - 1) ∧
          γ ≤ 2 / ((1 + lam) ^ m - 1)) ∧
      ((indSetConfigs k33Graph).card = 15 ∧
       (¬ ∃ side : Fin 3 → Bool, IsBipartite k3Graph side) ∧
       maxCutValue k3Graph = 2) ∧
      (∀ {n : Nat} (G : PNP.GraphOrderingPrincipleCore.SimpleGraphSpec n) (S : Finset (Fin n)),
        IsClique G S ↔ IsIndSet (complGraph G) S)) ∧
    -- (B) Sasaki–Hajek vs. Edmonds, Jerrum vs. AKS `√n`, & reversibility sharpness:
    ((∀ {m : Nat} (hm : 4 ≤ m),
        (∀ {lam : ℚ} (hlam : 0 < lam),
          let hm_pos : 0 < m := by omega
          let K := matchingMetropolisKernel (triBipGraph m) hm_pos hm_pos hlam
          let π := matchingGibbs (triBipGraph m) hlam
          IsReversible K π ∧
          (lam ≤ (2 : ℚ) ^ (m / 2 - 1) →
            probEvent π (fun M => decide (M = diagBipMatching m)) ≤
              1 / ((2 ^ (m / 2) : Nat) : ℚ)) ∧
          ((2 : ℚ) ^ (m / 2 - 1) ≤ lam →
            ∀ γ : ℚ, SpectralGap K π γ → γ ≤ 1 / ((2 ^ (m / 2) : Nat) : ℚ))) ∧
        (∀ M : BipMatchingState (triBipGraph m), matchingCard M.1 < m →
          ∃ path : List (Fin m × Fin m), ∃ hpath : IsAugmentingPath (triBipGraph m) M path,
            path.length ≤ m ∧
            matchingCard (augmentBipMatching M path hpath).1 = matchingCard M.1 + 1)) ∧
      (∀ {a : Nat} (ha : 4 ≤ a),
        HasClique (jerrumTrapGraph a) (2 * a) ∧
        ¬ HasClique (jerrumTrapGraph a) (2 * a + 1) ∧
        (∃ π : PNP.DAGResolutionWidthSize.DAGResProof (cliqueCNF (jerrumTrapGraph a) (2 * a + 1)),
          π.size ≤ 2 * (a * 2 ^ a + 2 * a + 1) ^ (2 * a + 1) ∧
          π.width ≤ (a * 2 ^ a + 2 * a) + (2 * a + 1)) ∧
        (∀ {lam : ℚ} (hlam : 0 < lam),
          let hn_pos : 0 < a * 2 ^ a + 2 * a := by have := Nat.two_pow_pos a; nlinarith
          let K := cliqueMetropolisKernel (jerrumTrapGraph a) hn_pos hlam
          let π := cliqueGibbs (jerrumTrapGraph a) hlam
          let N_exp : Nat := 2 ^ (a * a / 2)
          IsReversible K π ∧
          (lam ≤ (1 / 2 : ℚ) ^ (a / 2) →
            probEvent π (fun S => decide (S = jerrumPlantedState a)) ≤ 1 / (N_exp : ℚ)) ∧
          (probEvent π (fun S => decide (S = jerrumPlantedState a)) < 1 / 2 ∨
            ∀ γ : ℚ, SpectralGap K π γ → γ ≤ 2 / (N_exp : ℚ)))) ∧
      (IsStationary nonRev4Cycle unif4Dist ∧ ¬ IsReversible nonRev4Cycle unif4Dist)) := by
  refine ⟨⟨bridge_jvv86_uniqueness_sharpness.1.1, bridge_jvv86_uniqueness_sharpness.2.2.1,
    fun hm _ hlam γ hgap => kmm_glauber_spectralGap_exp_small hm hlam hgap,
    ⟨k33_phase_splitting_witness.2.2.1, bis_open_boundary_separation.2.1,
      bis_open_boundary_separation.2.2⟩,
    fun G S => isClique_iff_isIndSet_compl G S⟩,
    ⟨fun hm => sasaki_hajek_vs_edmonds_scope_guard hm,
     fun ha => jerrum_vs_aks_and_open_subsqrt_guard ha,
     ⟨reversibility_sharpness_witness.1, reversibility_sharpness_witness.2.1⟩⟩⟩

/-! ## Section 3 — Bridge 3: `BCEIP` Black-Box `TFNP` Separations & `ColoredPLSAndT22Core` -/

/-- **Bridge 3 (`bridge_tfnp_pls_cpls_local_search`):**
Unites local-search / Simulated Annealing metastability (`hajek_multilevel_ladder_necessity`,
`sasaki_hajek_vs_edmonds_scope_guard`) with unconditional black-box `TFNP` query separations
(`{PPP, PPA, PPAD, PPADS} ⊈ PLS`, `PLS ⊈ {PPA_p, PPA, PPAD}` via `pyrSearchProblem`) and
Krajíček–Skelley–Thapen bounded-arithmetic `CPLS` (`cpls_total`, `PLS ≤_m CPLS`, `LogLevelCPLS ∈ FP`,
`LogColorCPLS ≤_m PLS`, `T²₂ ⊢ CPLS`, and `S²₂ ⊢ LogColorCPLS`). -/
theorem bridge_tfnp_pls_cpls_local_search :
    -- (A) `BCEIP` black-box `TFNP` pentagram separations wrt `PLS`:
    ((¬ PNP.QueryTFNP.InPLS PNP.QueryTFNP.pigeonProblem ∧
       ¬ PNP.QueryTFNP.InPLS PNP.QueryTFNP.lonelyProblem ∧
       ¬ PNP.QueryTFNP.InPLS PNP.QueryTFNP.endOfLineProblem ∧
       ¬ PNP.QueryTFNP.InPLS PNP.QueryTFNP.sinkOfLineProblem) ∧
      (PNP.QueryTFNP.InPLS PNP.BCEIPTFNP.pyrSearchProblem ∧
       (∀ {p : Nat} (hp : Nat.Prime p),
          ¬ PNP.QueryTFNP.InPPAP p hp.two_le PNP.BCEIPTFNP.pyrSearchProblem) ∧
       ¬ PNP.QueryTFNP.InPPA PNP.BCEIPTFNP.pyrSearchProblem ∧
       ¬ PNP.QueryTFNP.InPPAD PNP.BCEIPTFNP.pyrSearchProblem) ∧
      (∀ (F : Type) [CommRing F] [Nontrivial F] (h : Nat)
          (π : PNP.IdealProofSystem.NSProof F
            (PNP.IdealProofSystem.cnfToPolySystem F (PNP.BCEIPTFNP.pyrCNF h))),
          h + 1 ≤ π.degree)) ∧
    -- (B) `ColoredPLSAndT22Core` reductions, `LogLevelCPLS ∈ FP`, & `T²₂` / `S²₂` totalities:
    ((∀ I : PNP.ColoredPLSAndT22Core.CPLSInstance,
        Nonempty (PNP.ColoredPLSAndT22Core.CPLSSolution I)) ∧
      (∀ {ctx : Nat} (P : PNP.KPTStudentTeacherAndT12PLS.PV1PLSInstance ctx),
        Nonempty (PNP.TFNPBoundedArithLattice.ManyOneReduces
          (PNP.TFNPBoundedArithLattice.plsToSearchProblem P)
          (PNP.ColoredPLSAndT22Core.plsToCPLS P).toSearchProblem)) ∧
      (∀ {ctx : Nat} (L : PNP.ColoredPLSAndT22Core.PV1LogColorCPLS ctx),
        Nonempty (PNP.TFNPBoundedArithLattice.ManyOneReduces L.inst.toSearchProblem
          (PNP.TFNPBoundedArithLattice.plsToSearchProblem
            (PNP.ColoredPLSAndT22Core.logColorCplsToPLS L)))) ∧
      (∀ {ctx : Nat} (L : PNP.ColoredPLSAndT22Core.PV1LogLevelCPLS ctx),
        (∀ ρ : Fin ctx → Nat,
          L.inst.toSearchProblem.IsSolution ρ
            (PNP.PV1BoundedArithmetic.evalPV1Pure
              (PNP.ColoredPLSAndT22Core.logLevelCplsSolver L) ρ)) ∧
        PNP.HeytingFPBinaryBridge.BMPolyTimeFn
          (fun w => PNP.WindowCollapseAndMetaComplexity.natToBits
            (PNP.PV1BoundedArithmetic.evalPV1Pure
              (PNP.ColoredPLSAndT22Core.logLevelCplsSolver L)
              (PNP.KPTStudentTeacherAndT12PLS.decodeNatVec w)))) ∧
      (∀ {ctx : Nat} (I : PNP.ColoredPLSAndT22Core.PV1CPLSInstance ctx),
        PNP.BoundedArithHierarchyCore.Ti2Proof 2 [] [I.totalityBussForm]) ∧
      (∀ {ctx : Nat} (L : PNP.ColoredPLSAndT22Core.PV1LogColorCPLS ctx),
        PNP.BoundedArithHierarchyCore.Si2Proof 2 [] [L.inst.totalityBussForm])) ∧
    -- (C) Contrast with local-MCMC metastability traps (`Hajek` ladder & `Sasaki–Hajek`):
    ((∀ {c : ℝ}, 0 < c → c < 2 →
        ¬ Filter.Tendsto
            (fun t => realProbSet
              (annealRun ladderQ ladderUR (fun s => Real.log ((s + 2 : Nat) : ℝ) / c)
                (realDirac 0) t)
              (globalMinSet ladderU))
            Filter.atTop (nhds 1)) ∧
      (∀ {m : Nat} (_hm : 4 ≤ m) (M : BipMatchingState (triBipGraph m)), matchingCard M.1 < m →
        ∃ path : List (Fin m × Fin m), ∃ hpath : IsAugmentingPath (triBipGraph m) M path,
          path.length ≤ m ∧
          matchingCard (augmentBipMatching M path hpath).1 = matchingCard M.1 + 1)) := by
  refine ⟨⟨⟨PNP.BCEIPTFNP.pigeon_not_in_pls, PNP.BCEIPTFNP.lonely_not_in_pls,
      PNP.BCEIPTFNP.endOfLine_not_in_pls, PNP.BCEIPTFNP.sinkOfLine_not_in_pls⟩,
     ⟨PNP.BCEIPTFNP.pyr_in_pls, fun hp => PNP.BCEIPTFNP.pyr_not_in_ppap hp,
      PNP.BCEIPTFNP.pyr_not_in_ppa, PNP.BCEIPTFNP.pyr_not_in_ppad⟩,
     fun F _ _ h π => PNP.BCEIPTFNP.pyr_ns_degree_lower_bound F h π⟩,
    ⟨fun I => ⟨PNP.ColoredPLSAndT22Core.cpls_total I⟩,
     fun P => ⟨PNP.ColoredPLSAndT22Core.pls_reduces_to_cpls P⟩,
     fun L => ⟨PNP.ColoredPLSAndT22Core.logColorCpls_reduces_to_pls L⟩,
     fun L => PNP.ColoredPLSAndT22Core.logLevelCpls_in_fp L,
     fun I => PNP.ColoredPLSAndT22Core.t22_proves_cpls I,
     fun L => PNP.ColoredPLSAndT22Core.s22_proves_logColorCpls L⟩,
    ⟨fun hc0 hc2 => hajek_multilevel_ladder_necessity hc0 hc2,
     fun hm M hlt => (sasaki_hajek_vs_edmonds_scope_guard hm).2 M hlt⟩⟩

/-! ## Section 4 — Bridge 4: Natural-Proofs Barrier & Local-Algorithm Scope Guard (Peano-Free) -/

/-- **Bridge 4 (`bridge_natural_proofs_local_mcmc_scope`):**
Combines the Peano-free Razborov–Rudich natural-proofs barrier (`NaturalProofsBarrier`:
`razborov_rudich_natural_proofs_barrier`, `firstHardTable_useful_yet_anti_large`, and white-box
non-extensionality `compileTableauWord_non_extensional`) and `#k-SAT` LLL regime separation with the
three local-MCMC scope guards (`sasaki_hajek_vs_edmonds_scope_guard`,
`jerrum_vs_aks_and_open_subsqrt_guard`, `reversibility_sharpness_witness`): exponential local-MCMC
lower bounds reflect restrictions to **local reversible Metropolis chains**, NOT general circuit or
`P` lower bounds. -/
theorem bridge_natural_proofs_local_mcmc_scope :
    -- (A) Razborov–Rudich natural proofs barrier & constructive evasions (`NaturalProofsBarrier`):
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        PNP.NaturalProofsBarrier.UsefulAgainstBitSize (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n →
          PNP.NaturalProofsBarrier.uniformHits (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1)) ∧
      (∃ p₁ p₂ : PNP.BinaryMachine.Program,
        (∀ (x : PNP.NaturalProofsBarrier.Word) (m T : Nat) (w : PNP.NaturalProofsBarrier.Word),
          w.length = m →
          PNP.BinaryMachine.evaluate p₁ (x ++ w) T =
            PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : PNP.NaturalProofsBarrier.Word) (m T : Nat),
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T))) ∧
    -- (B) `#k-SAT` LLL tractability-vs.-hardness separation (`SamplingPhaseTransitionJVV86Atlas`):
    ((∀ k Δ : Nat, InHWYExponentRegime k Δ → ¬ InKSatLLLHardnessRegime k Δ) ∧
      (¬ InHWYExponentRegime 20 100 ∧ ¬ InKSatLLLHardnessRegime 20 100 ∧
       InKSatLLLHardnessRegime 20 5120)) ∧
    -- (C) Concrete local-MCMC scope boundaries & choice-free `decide` witnesses:
    (isMaximalTriMatchingListBool 3 (triBipTrapPredFn 3 fun i => i == 0 || i == 2) = true ∧
     isAugmentingPathTriBool 4 (triBipTrapPredFn 4 fun i => i == 1 || i == 3)
       [(1, 1), (3, 3)] = true ∧
     ((List.finRange 12).filter fun v : Fin 12 => decide (2 * 2 ^ 2 ≤ v.1)).length = 4 ∧
     (fun x : Fin 4 => x + 1)^[3] 0 = 3) := by
  obtain ⟨p₁, p₂, hp_eq, _, hp_ne⟩ := PNP.NaturalProofsBarrier.compileTableauWord_non_extensional
  exact ⟨⟨PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
      fun S hS => let h := PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large S hS
        ⟨h.1, h.2.1⟩,
      ⟨p₁, p₂, hp_eq, hp_ne⟩⟩,
    ⟨fun k Δ => (bridge_natural_proofs_and_ksat_lll_thresholds.1.1 k Δ).2.2,
     bridge_natural_proofs_and_ksat_lll_thresholds.1.2.1⟩,
    ⟨triBipGraph3_trap_decide_witness.1, triBipGraph4_edmonds_decide_witness.2.1,
     jerrum_trap2_combinatorial_decide_witness.1, nonrev4_cycle_decide_witness.1⟩⟩

/-! ## Section 5 — Unconditional Core Atlas (`Zero Consistent Peano Assumptions`) -/

/-- **Unconditional Metastability & Local-MCMC Core
(`metastability_capacity_local_mcmc_unconditional_core`):**
Packages Bridges 1–4, all four choice-free combinatorial `decide` witnesses plus `cyc4`
(`E₀[τ₃] = 101 / 11`), `sampling_phase_transition_jvv86_unconditional_core`, black-box `TFNP`
separations, `T²₂ ⊢ CPLS`, `NaturalProofsBarrier` metatheorems, and the Peano-free constructive
separations from `PNP.GrandBarrierSynthesis` (`unconditional_constructive_separations_choice_free`:
active-variable SAT, `diagonalHardLang ∉ P/poly`, Kannan `Σ₃ᵖ`, single-language Kannan `Σ₂ᵖ`) —
carrying **ZERO** `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` hypotheses. -/
theorem metastability_capacity_local_mcmc_unconditional_core :
    -- (1) BEGK potential theory & cyclic 4-state witness (`E₀[τ₃] = 101 / 11`) + Cheeger sharpness:
    ((cyc4M 0 = 101 / 11 ∧
       cyc4M 0 = expect cyc4Pi cyc4H / dirichletForm cyc4Kernel cyc4Pi cyc4H) ∧
      (∀ {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε ≤ 1),
        SpectralGap (twoWellKernel ε (le_of_lt hε0) hε1) (@unifDist Bool _ ⟨false⟩) (2 * ε) ∧
        (conductance (twoWellKernel ε (le_of_lt hε0) hε1) (@unifDist Bool _ ⟨false⟩)
          (fun b => decide (b = false))) ^ 2 / 2 < 2 * ε)) ∧
    -- (2) Holley–Stroock `exp(-osc/T)` & Hajek `d* = 2` ladder necessity + cooling sufficiency:
    ((stateDepth ladderAdj ladderU 0 = 2 ∧ criticalDepth ladderAdj ladderU = 2) ∧
      (∀ {c : ℝ}, 0 < c → c < 2 →
        ¬ Filter.Tendsto
            (fun t => realProbSet
              (annealRun ladderQ ladderUR (fun s => Real.log ((s + 2 : Nat) : ℝ) / c)
                (realDirac 0) t)
              (globalMinSet ladderU))
            Filter.atTop (nhds 1)) ∧
      (∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
        {Q : α → RatDist α}, (∀ x y : α, (Q x).p y = (Q y).p x) →
        ∀ (U : α → ℝ) {γ₀ C : ℝ}, 0 < γ₀ → potentialOsc U < C →
        RealSpectralGap (fun x => ofRatDist (Q x)) realUnif γ₀ →
        ∀ ν₀ : RealDist α,
          let β : Nat → ℝ := fun t => Real.log ((t + 2 : Nat) : ℝ) / C
          let K : Nat → α → RealDist α := fun t => realLazyKernel (metropolisRealKernel Q U (β t))
          Filter.Tendsto (fun t => realProbSet (inhomogRun K ν₀ t) (globalMinSetR U))
            Filter.atTop (nhds 1))) ∧
    -- (3) Sasaki–Hajek vs. Edmonds, Jerrum vs. AKS `√n`, & choice-free `decide` witnesses:
    ((∀ {m : Nat} (_hm : 4 ≤ m),
        ∀ M : BipMatchingState (triBipGraph m), matchingCard M.1 < m →
          ∃ path : List (Fin m × Fin m), ∃ hpath : IsAugmentingPath (triBipGraph m) M path,
            path.length ≤ m ∧
            matchingCard (augmentBipMatching M path hpath).1 = matchingCard M.1 + 1) ∧
      (∀ {a : Nat} (ha : 4 ≤ a) {lam : ℚ} (hlam : 0 < lam),
        let hn_pos : 0 < a * 2 ^ a + 2 * a := by have := Nat.two_pow_pos a; nlinarith
        let K := cliqueMetropolisKernel (jerrumTrapGraph a) hn_pos hlam
        let π := cliqueGibbs (jerrumTrapGraph a) hlam
        let N_exp : Nat := 2 ^ (a * a / 2)
        probEvent π (fun S => decide (S = jerrumPlantedState a)) < 1 / 2 ∨
          ∀ γ : ℚ, SpectralGap K π γ → γ ≤ 2 / (N_exp : ℚ)) ∧
      (IsStationary nonRev4Cycle unif4Dist ∧ ¬ IsReversible nonRev4Cycle unif4Dist) ∧
      (cyc4Cond 0 1 = 9 ∧
       isMaximalTriMatchingListBool 3 (triBipTrapPredFn 3 fun i => i == 0 || i == 2) = true ∧
       isAugmentingPathTriBool 4 (triBipTrapPredFn 4 fun i => i == 1 || i == 3)
         [(1, 1), (3, 3)] = true ∧
       ((List.finRange 12).filter fun v : Fin 12 => decide (2 * 2 ^ 2 ≤ v.1)).length = 4)) ∧
    -- (4) Phase-transition unconditional core (`JVV86` / `MLSI` / `Sly–Sun` / `#BIS`) + `TFNP`/`CPLS`:
    ((treeUniquenessThreshold 3 = 4 ∧
       treeUniquenessThreshold 4 = 27 / 16 ∧
       (indSetConfigs k33Graph).card = 15 ∧
       (¬ ∃ side : Fin 3 → Bool, IsBipartite k3Graph side) ∧
       ksatCount demo3CNF = 12) ∧
      (¬ PNP.QueryTFNP.InPLS PNP.QueryTFNP.pigeonProblem ∧
       ¬ PNP.QueryTFNP.InPLS PNP.QueryTFNP.endOfLineProblem ∧
       PNP.QueryTFNP.InPLS PNP.BCEIPTFNP.pyrSearchProblem ∧
       ¬ PNP.QueryTFNP.InPPAD PNP.BCEIPTFNP.pyrSearchProblem) ∧
      (∀ {ctx : Nat} (I : PNP.ColoredPLSAndT22Core.PV1CPLSInstance ctx),
        PNP.BoundedArithHierarchyCore.Ti2Proof 2 [] [I.totalityBussForm]) ∧
      (∀ {ctx : Nat} (L : PNP.ColoredPLSAndT22Core.PV1LogColorCPLS ctx),
        PNP.BoundedArithHierarchyCore.Si2Proof 2 [] [L.inst.totalityBussForm])) ∧
    -- (5) Peano-free `GrandBarrierSynthesis` constructive separations & Natural Proofs:
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ c k : Nat, ∀ n ≥ 2 ^ (c + k + 5),
          ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
            (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) := by
  have h1 := bridge_mlsi_holley_stroock_annealing
  have h2 := bridge_sampling_coexistence_and_jerrum_clique
  have h3 := bridge_tfnp_pls_cpls_local_search
  have h4 := bridge_natural_proofs_local_mcmc_scope
  have hj := sampling_phase_transition_jvv86_unconditional_core
  have hg := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  refine ⟨⟨h1.2.1.2.2.2.2, h1.2.1.2.1⟩,
    ⟨h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2⟩,
    ⟨fun {m} hm => (h2.2.1 hm).2,
     fun {a} ha {lam} hlam => ((h2.2.2.1 ha).2.2.2 hlam).2.2,
     h2.2.2.2,
     ⟨rfl, triBipGraph3_trap_decide_witness.1, triBipGraph4_edmonds_decide_witness.2.1,
      jerrum_trap2_combinatorial_decide_witness.1⟩⟩,
    ⟨⟨hj.1.1, hj.1.2.1, hj.2.2.1.1, hj.2.2.1.2.2.1, hj.2.2.2.1.2.2.2.2⟩,
     ⟨h3.1.1.1, h3.1.1.2.2.1, h3.1.2.1.1, h3.1.2.1.2.2.2⟩,
     h3.2.1.2.2.2.2.1, h3.2.1.2.2.2.2.2⟩,
    ⟨hg.2.1, fun c k => (hg.2.2.1 c k).2, h4.1.1⟩⟩

/-! ## Section 6 — Bridge 6 & Unified Capstone (Strictly Isolating `Consistent Peano`) -/

/-- **Bridge 6 (`bridge_metastability_peano_incompleteness`):**
Consistency-conditional bridge (strictly isolating
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`) connecting the unconditional
metastability & local-MCMC framework with:
- `NaturalProofsBarrier` Peano-unprovability of switched circuit hardness
  (`switchedHardTable_genuinely_hard_in_nat`, `pa_cannot_prove_no_contradiction_trigger`),
- `GrandBarrierSynthesis` full separation & conservativity panorama
  (`unconditional_proved_separations_and_conservativity_panorama`,
  `four_barrier_and_escape_route_synthesis`), and
- `SamplingPhaseTransitionJVV86Atlas.sampling_phase_transition_jvv86_atlas`. -/
theorem bridge_metastability_peano_incompleteness
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (A) `NaturalProofsBarrier` consistency-switched genuine hardness & PA incompleteness:
    ((∀ n S : Nat, S + 1 ≤ 2 ^ n →
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.ConstructiveKarpLipton.evalTable n
            (PNP.NaturalProofsBarrier.switchedHardTable n S)) n S) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.NaturalProofsBarrier.switchedGuardASTSentence ∧
       FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.NaturalProofsBarrier.switchedGuardBlueprintSentence ∧
       FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.NaturalProofsBarrier.switchedNonCollapsePiSentence)) ∧
    -- (B) `GrandBarrierSynthesis` conservativity, crossing lower bounds, & 4-barrier synthesis:
    ((∀ (R : FFL.FirstOrder.ArithmeticSemisentence 2),
        PNP.BoundedTranslation.Bounded R →
        ((FFL.FirstOrder.Arithmetic.Peano ⊢ ∀¹ (∃¹ R)) ↔
          (PNP.StandardRoot.Heyting ⊢
            ∀¹ (∃¹ PNP.StandardRoot.intuitionisticReading R)))) ∧
      (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
       PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0)) ∧
    -- (C) `SamplingPhaseTransitionJVV86Atlas` unified phase-transition anchor:
    (treeUniquenessThreshold 3 = 4 ∧
     (indSetConfigs k33Graph).card = 15 ∧
     ksatCount demo3CNF = 12) := by
  have hn := PNP.NaturalProofsBarrier.switchedHardTable_genuinely_hard_in_nat
  have hp := PNP.NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger
  have hpan := PNP.GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama
  have hfour := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have ha := sampling_phase_transition_jvv86_atlas
  exact ⟨⟨hn.2.2, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩,
    ⟨hpan.2.2.1.1, hfour.1.1.1, hfour.2.2.1.2.2⟩,
    ⟨ha.1.1.1, ha.2.1.1, ha.2.2.2.1.2.2.1⟩⟩

/-- **Unified Master Capstone (`metastability_capacity_and_local_mcmc_atlas`):**
Master synthesis theorem uniting all three metastability & local-MCMC core modules
(`BEGKPotentialCapacityAndHittingCore`, `FreidlinWentzellAndHolleyStroockCore`, and
`SasakiHajekJerrumLocalMCMCBarrier`) across all six live repository bridges (`SpectralIndependenceCore`,
`ChenEldanLocalizationMLSICore`, `SlySunPhaseCoexistenceHardnessCore`,
`SamplingPhaseTransitionJVV86Atlas`, `BISIndependentSetCNFCore`,
`BCEIPBlackBoxPLSSeparationsCore`, `ColoredPLSAndT22Core`, `NaturalProofsBarrier`, and
`GrandBarrierSynthesis`), strictly isolating
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to this theorem and Bridge 6. -/
theorem metastability_capacity_and_local_mcmc_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) BEGK potential capacity, `E₀[τ₃] = 101 / 11`, Cheeger gap sharpness, & `MLSI`:
    ((cyc4M 0 = 101 / 11 ∧
       cyc4M 0 = expect cyc4Pi cyc4H / dirichletForm cyc4Kernel cyc4Pi cyc4H) ∧
      (∀ {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε ≤ 1),
        SpectralGap (twoWellKernel ε (le_of_lt hε0) hε1) (@unifDist Bool _ ⟨false⟩) (2 * ε) ∧
        (conductance (twoWellKernel ε (le_of_lt hε0) hε1) (@unifDist Bool _ ⟨false⟩)
          (fun b => decide (b = false))) ^ 2 / 2 < 2 * ε)) ∧
    -- (2) Holley–Stroock perturbation & Hajek critical-depth `d* = 2` cooling optimality:
    ((stateDepth ladderAdj ladderU 0 = 2 ∧ criticalDepth ladderAdj ladderU = 2) ∧
      (∀ {c : ℝ}, 0 < c → c < 2 →
        ¬ Filter.Tendsto
            (fun t => realProbSet
              (annealRun ladderQ ladderUR (fun s => Real.log ((s + 2 : Nat) : ℝ) / c)
                (realDirac 0) t)
              (globalMinSet ladderU))
            Filter.atTop (nhds 1))) ∧
    -- (3) Sasaki–Hajek vs. Edmonds, Jerrum vs. AKS `√n`, & reversibility sharpness:
    ((∀ {m : Nat} (_hm : 4 ≤ m) (M : BipMatchingState (triBipGraph m)), matchingCard M.1 < m →
        ∃ path : List (Fin m × Fin m), ∃ hpath : IsAugmentingPath (triBipGraph m) M path,
          path.length ≤ m ∧
          matchingCard (augmentBipMatching M path hpath).1 = matchingCard M.1 + 1) ∧
      (∀ {a : Nat} (ha : 4 ≤ a) {lam : ℚ} (hlam : 0 < lam),
        let hn_pos : 0 < a * 2 ^ a + 2 * a := by have := Nat.two_pow_pos a; nlinarith
        let K := cliqueMetropolisKernel (jerrumTrapGraph a) hn_pos hlam
        let π := cliqueGibbs (jerrumTrapGraph a) hlam
        let N_exp : Nat := 2 ^ (a * a / 2)
        probEvent π (fun S => decide (S = jerrumPlantedState a)) < 1 / 2 ∨
          ∀ γ : ℚ, SpectralGap K π γ → γ ≤ 2 / (N_exp : ℚ)) ∧
      (IsStationary nonRev4Cycle unif4Dist ∧ ¬ IsReversible nonRev4Cycle unif4Dist)) ∧
    -- (4) `TFNP`/`PLS`/`CPLS` (`T²₂`/`S²₂`), sampling phase transitions, & `NaturalProofsBarrier`:
    ((¬ PNP.QueryTFNP.InPLS PNP.QueryTFNP.pigeonProblem ∧
       ¬ PNP.QueryTFNP.InPLS PNP.QueryTFNP.endOfLineProblem ∧
       PNP.QueryTFNP.InPLS PNP.BCEIPTFNP.pyrSearchProblem ∧
       (∀ {ctx : Nat} (I : PNP.ColoredPLSAndT22Core.PV1CPLSInstance ctx),
         PNP.BoundedArithHierarchyCore.Ti2Proof 2 [] [I.totalityBussForm]) ∧
       (∀ {ctx : Nat} (L : PNP.ColoredPLSAndT22Core.PV1LogColorCPLS ctx),
         PNP.BoundedArithHierarchyCore.Si2Proof 2 [] [L.inst.totalityBussForm])) ∧
      (treeUniquenessThreshold 3 = 4 ∧ (indSetConfigs k33Graph).card = 15 ∧
       ksatCount demo3CNF = 12)) ∧
    -- (5) Constructive separations, `PA` incompleteness, & honest four-barrier synthesis:
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.NaturalProofsBarrier.switchedGuardASTSentence) ∧
      PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) := by
  have hu := metastability_capacity_local_mcmc_unconditional_core
  have hb := bridge_metastability_peano_incompleteness
  exact ⟨hu.1, ⟨hu.2.1.1, hu.2.1.2.1⟩, ⟨hu.2.2.1.1, hu.2.2.1.2.1, hu.2.2.1.2.2.1⟩,
    ⟨⟨hu.2.2.2.1.2.1.1, hu.2.2.2.1.2.1.2.1, hu.2.2.2.1.2.1.2.2.1,
      hu.2.2.2.1.2.2.1, hu.2.2.2.1.2.2.2⟩,
     ⟨hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2⟩⟩,
    ⟨hu.2.2.2.2.1, hb.1.2.1, hb.2.1.2.1, hb.2.1.2.2⟩⟩

end PNP.MetastabilityCapacityAndLocalMCMCAtlas
