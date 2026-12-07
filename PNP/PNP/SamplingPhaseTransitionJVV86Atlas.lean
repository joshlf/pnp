/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SpectralIndependenceCore
import PNP.ChenEldanLocalizationMLSICore
import PNP.SlySunPhaseCoexistenceHardnessCore
import PNP.JVV86CountSampleEquivTheorem
import PNP.BISIndependentSetCNFCore
import PNP.SpaceTimeDerandomizationNisan94Atlas
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Sampling–Counting Phase Transitions, Spectral Independence, `MLSI`, & JVV86 Synthesis Atlas

This capstone atlas synthesizes the complete four-module formalization of the computational phase
transition for approximate counting and almost-uniform sampling across the hardcore independent-set
model, Lovász Local Lemma (`LLL`) `#k-SAT`, and `#BIS`:

- Nima Anari, Kuikui Liu, & Shayan Oveis Gharan (*FOCS* 2020, `doi:10.1109/FOCS46700.2020.00125`),
  Zongchen Chen, Kuikui Liu, & Eric Vigoda (*STOC* 2021, `doi:10.1145/3406325.3451035`), and
  Nima Anari, Vishesh Jain, Frederic Koehler, Huy Tuan Pham, & Thuy-Duong Vuong (*STOC* 2022,
  `doi:10.1145/3519935.3520048`) — pairwise influence `Ψ`, `η`-spectral independence, variance
  factorization, and polynomial-to-optimal Glauber mixing below Weitz's uniqueness threshold;
- Dror Weitz (*STOC* 2006, `doi:10.1145/1132516.1132538`) — tree-uniqueness threshold
  `λ_c(Δ) = (Δ - 1)^(Δ - 1) / (Δ - 2)^Δ` (`4` for `Δ = 3`, `27 / 16 = 1.6875` for `Δ = 4`);
- Yuansi Chen & Ronen Eldan (*FOCS* 2022, `doi:10.1109/FOCS54457.2022.00018`, `arXiv:2203.04163`) —
  discrete martingale localization schemes, `Ω(1 / n)` Modified Log-Sobolev Inequality (`MLSI`) /
  entropy contraction, and optimal `O(n log(n / ε))` Glauber mixing;
- Allan Sly (*FOCS* 2010, `doi:10.1109/FOCS.2010.34`), Allan Sly & Nike Sun (*FOCS* 2012,
  `doi:10.1109/FOCS.2012.56`), and Andreas Galanis, Daniel Štefankovič, & Eric Vigoda
  (*Combin. Probab. Comput.* 2016, `doi:10.1017/S0963548315000401`) — supercritical non-bipartite
  `Δ`-regular `#IS(Δ, λ > λ_c)` `MAX-CUT ≤_{RP}` hardness (`NP = RP` collapse);
- Martin Dyer, Leslie Ann Goldberg, Catherine Greenhill, & Mark Jerrum (*Algorithmica* 2004,
  `doi:10.1007/s00453-003-1073-y`) — `#BIS` open-boundary respect (strictly excluding `#BIS`
  from `NP`-hardness claims);
- Weiming Feng, Heng Guo, Yitong Yin, & Chihao Zhang (*J. ACM* 2021, `doi:10.1145/3469832`),
  Vishesh Jain, Huy Tuan Pham, & Thuy-Duong Vuong (`arXiv:2102.08342`), and Kun He, Chunyang Wang,
  & Yitong Yin (`arXiv:2204.01520`) vs. Andreas Galanis, Leslie Ann Goldberg, Heng Guo, & Kuan Yang
  (*SIAM J. Comput.* 2021, `doi:10.1137/20M1351527`) and Ivona Bezáková, Andreas Galanis, Leslie Ann
  Goldberg, Heng Guo, & Daniel Štefankovič (*SIAM J. Comput.* 2019, `doi:10.1137/16M1083906`) —
  the LLL `#k-SAT` tractability-vs.-hardness threshold separation (`2^{k / 20} ⊂ 2^{k / 5.741} ⊂
  2^{k / 5}` vs. `5 · 2^{k / 2}`);

together with **five verified live cross-module bridges** across the repository:

1. **Bridge 1 (`PNP.JVV86CountSampleEquivTheorem`):** Unites uniqueness-regime `MLSI` / spectral
   independence Glauber mixing (`λ < λ_c`) and supercritical `MAX-CUT` inapproximability
   (`λ > λ_c`) with JVV (1986) quantitative counting–sampling equivalence (`HasFPRAS ↔ HasFPAUS`)
   and the `skewedTree` heavy-child sharpness witness.
2. **Bridge 2 (`PNP.BISIndependentSetCNFCore`):** Unites the hardcore independent-set Gibbs model,
   `K_{3, 3}` `15`-state phase splitting, and the strict `#BIS` open-boundary exclusion with
   Beame–Impagliazzo–Sabharwal independent-set/clique complement duality and `O(n^k)` `TreeRes` /
   `DAGRes` upper bounds on `indSetCNF` and `cliqueCNF`.
3. **Bridge 3 (`PNP.SpaceTimeDerandomizationNisan94Atlas`):** Pairs deterministic `O(log² n)`-space
   stochastic-matrix-squaring derandomization (`L ⊆ RL ⊆ BPL ⊆ SC²`) with reversible finite Markov
   chains, `MLSI` `O(n log(n / ε))` mixing, and the `O(n)` KL vs. `2^n - 1` `χ²` separation.
4. **Bridge 4 (`PNP.NaturalProofsBarrier`):** Connects the `#k-SAT` LLL tractability-vs.-hardness
   separation (`FGYZ`/`JPV`/`HWY` vs. `GGGY`/`BGGGS`) and uniqueness sharpness (`λ < λ_c` vs.
   `λ > λ_c`) with Razborov–Rudich natural-proofs barriers and white-box non-extensionality,
   maintaining strict barrier honesty.
5. **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Strictly isolates
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to Bridge 5 and the unified
   capstone `sampling_phase_transition_jvv86_atlas`, leaving `sampling_phase_transition_jvv86_unconditional_core`
   100% free of Peano consistency assumptions.

## Honest Scope Notes

- Prior Lean 4 approximate-counting and Markov-chain formalizations are credited to
  `https://github.com/cslib-community/cslib-frontier` (`FPAUS/*`, `FPRAS.lean`, `MarkovChain/*`).
- Supercritical `#IS(Δ, λ > λ_c)` and `#k-SAT` (`d ≥ 5 · 2^{k / 2}`) inapproximability theorems
  yield conditional `NP = RP` hardness (and exponential mixing lower bounds for local Markov
  chains such as single-site Glauber dynamics on `K_{m, m}`), **never** claiming unconditional
  `P ≠ NP`, `#BIS` `NP`-hardness, or `SYM⁺` cancellation.
- Bridges 1–4 and `sampling_phase_transition_jvv86_unconditional_core` require **zero** Peano
  consistency hypotheses.
-/

set_option autoImplicit false

namespace PNP.SamplingPhaseTransitionJVV86Atlas

open scoped BigOperators
open PNP.JVV86SelfReducibleTreeCore
open PNP.JVV86CountSampleEquivTheorem
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.IndependentSetAndVertexCoverCNFCore (IsIndSet HasIndSet indSetCNF)
open PNP.BISIndependentSetCNFCore
open PNP.SpectralIndependenceCore
open PNP.ChenEldanLocalizationMLSICore
open PNP.SlySunPhaseCoexistenceHardnessCore

/-! ## Section 1: Bridge 1 — `PNP.JVV86CountSampleEquivTheorem` & Uniqueness Sharpness -/

/-- **Bridge 1 (`bridge_jvv86_uniqueness_sharpness`):**
Unites the sharp uniqueness-threshold dichotomy on `Δ`-regular graphs (`Δ ≥ 3`):
- **Subcritical (`λ < λ_c(Δ)`):** exact Weitz critical values `λ_c(3) = 4`, `λ_c(4) = 27 / 16`,
  variance factorization → `Ω(1 / (C · n))` Glauber spectral gap, and `Ω(1 / n)` `MLSI` /
  discrete entropy contraction → `O(n log(n / ε))` optimal mixing;
- **Supercritical (`λ > λ_c(Δ)`):** `Sly` / `Sly–Sun` / `GSV` exact `MAX-CUT` recovery from
  supercritical gadget approximation (`NP = RP` collapse) and exponential bottleneck on `K_{m, m}`
  (`γ ≤ 2 / ((1 + λ)^m - 1)`);
with JVV (1986) counting–sampling equivalence (`HasFPRAS M ↔ HasFPAUS M` and quantitative polynomial
reductions) plus the `skewedTree` heavy-child sharpness witness. -/
theorem bridge_jvv86_uniqueness_sharpness :
    -- (A) Exact Weitz uniqueness thresholds & subcritical variance-factorization spectral gap:
    ((treeUniquenessThreshold 3 = 4 ∧ treeUniquenessThreshold 4 = 27 / 16) ∧
     (∀ {Δ : Nat}, 3 ≤ Δ →
        weitzTreeRec (Δ - 1) (treeUniquenessThreshold Δ) (criticalTreeRatio Δ) =
          criticalTreeRatio Δ) ∧
     (∀ {n : Nat} (hn : 0 < n) (G : SimpleGraphSpec n) (lam : ℚ) (hlam : 0 ≤ lam) {C : ℚ},
        0 < C → HasVarianceFactorization G lam hlam C →
        SpectralGap (glauberKernel hn G lam hlam) (hardcoreGibbs G lam hlam)
          (1 / (C * (n : ℚ))))) ∧
    -- (B) `Chen–Eldan` `MLSI` optimal `O(n log(n / ε))` mixing vs. supercritical `MAX-CUT` collapse:
    ((∀ {n : Nat}, 0 < n → ∀ (G : SimpleGraphSpec n) (lam : ℚ) (hlam : 0 < lam)
        {K : (Fin n → Bool) → RatDist (Fin n → Bool)} {c ε : ℝ},
        0 < c → c ≤ (n : ℝ) → 0 < ε →
        IsReversible K (hardcoreGibbs G lam (le_of_lt hlam)) →
        DiscreteEntropyContraction K (hardcoreGibbs G lam (le_of_lt hlam)) (c / (n : ℝ)) →
        ∀ t : Nat,
          ((n : ℝ) / c) * Real.log (((n : ℝ) * Real.log (1 + (lam : ℝ))) / ε ^ 2) ≤ (t : ℝ) →
          (tvDist (markovRun K t (diracDist (fun _ => false)))
            (hardcoreGibbs G lam (le_of_lt hlam)) : ℝ) ≤ ε) ∧
     (∀ {Δ : Nat} {lam : ℚ} (C : SupercriticalGadgetCompiler Δ lam)
        {n : Nat} (G : SimpleGraphSpec n) (Est : ℚ),
        gadgetIsingPartitionFn G (C.coupling n) / C.approxFactor ≤ Est →
        Est ≤ C.approxFactor * gadgetIsingPartitionFn G (C.coupling n) →
        ∀ k : Nat, k ≤ maxCutValue G ↔ C.coupling n ^ k / C.approxFactor ≤ Est)) ∧
    -- (C) Live `PNP.JVV86CountSampleEquivTheorem` equivalence (`HasFPRAS ↔ HasFPAUS`) & sharpness:
    ((∀ {R : PolyBalancedSelfReducible}
        {hnonemptyW : ∀ x, Nonempty (R.Witness x)}
        {hdepthAll : ∀ x y,
          @SelfReducibleTree.depth (R.Node x) (R.Witness x) (R.fintypeW x) (R.decEqW x)
            (R.tree x) y ≤ R.depthBound.eval (R.size x) + 1}
        {hnonemptyAll : ∀ x y,
          0 < @SelfReducibleTree.count (R.Node x) (R.Witness x) (R.fintypeW x) (R.decEqW x)
            (R.tree x) y}
        (M : JVVPolyReductionModel R hnonemptyW hdepthAll hnonemptyAll),
        HasFPRAS M ↔ HasFPAUS M) ∧
     (∀ d : Nat,
        (skewedTree d).count [false] = 2 ^ d ∧
        (skewedTree d).count [true] = 1 ∧
        (skewedTree d).count [] = 2 ^ d + 1)) :=
  ⟨⟨⟨treeUniquenessThreshold_three, treeUniquenessThreshold_four⟩,
    fun {_} hΔ => weitzTreeRec_fixedPoint_at_critical hΔ,
    fun {_} hn G lam hlam {_} hC hvf =>
      (varianceFactorization_implies_glauber_spectralGap hn G lam hlam hC hvf).1⟩,
   ⟨fun {_} hn G lam hlam {_} {_ _} hc0 hcn hε hrev hdec t ht =>
      mlsi_optimal_glauber_mixing_time hn G lam hlam hc0 hcn hε hrev hdec t ht,
    fun {_ _} C {_} G Est hlo hhi k =>
      (sly_sun_gsv_supercritical_maxcut_collapse C G Est hlo hhi k).1⟩,
   ⟨fun M => jvv86_count_sample_equiv M,
    fun d => skewedTree_counts d⟩⟩

/-! ## Section 2: Bridge 2 — `PNP.BISIndependentSetCNFCore` & `#BIS` Open Boundary -/

/-- **Bridge 2 (`bridge_bis_cnf_and_independent_set_boundary`):**
Connects the repository's independent-set/clique CNF proof-complexity library
(`PNP.BISIndependentSetCNFCore`: exact complement duality and `O(n^k)` `TreeRes`/`DAGRes`
refutation bounds for `indSetCNF` and `cliqueCNF`) with our hardcore Gibbs independent-set
distribution (`isIndSetBool_iff_isIndSet`), the `K_{3, 3}` `15`-state bipartite phase-splitting
witness, and the strict `#BIS` open-boundary separation (`K_{3, 3}` bipartite vs. `K_3`
non-bipartite, never claiming `#BIS` is `NP`-hard). -/
theorem bridge_bis_cnf_and_independent_set_boundary :
    -- (A) Exact agreement between hardcore Gibbs configurations and `IsIndSet`:
    (∀ {n : Nat} (G : SimpleGraphSpec n) (σ : Fin n → Bool),
        isIndSetBool G σ = true ↔ IsIndSet G (spinSupport σ)) ∧
    -- (B) `K_{3, 3}` `15`-state witness & strict `#BIS` bipartite vs. non-bipartite separation:
    (((indSetConfigs k33Graph).card = 15 ∧
      hardcorePartitionFn k33Graph 1 = 15 ∧
      hardcorePartitionFn k33Graph 5 = 431 ∧
      IsBipartite k33Graph (kmmSide 3) ∧
      IsDeltaRegular k33Graph 3) ∧
     (¬ ∃ side : Fin 3 → Bool, IsBipartite k3Graph side) ∧
     maxCutValue k3Graph = 2) ∧
    -- (C) Live `PNP.BISIndependentSetCNFCore` complement duality & `O(n^k)` `TreeRes`/`DAGRes` UBs:
    ((∀ {n : Nat} (G : SimpleGraphSpec n) (S : Finset (Fin n)),
        IsClique G S ↔ IsIndSet (complGraph G) S) ∧
     (∀ {n k : Nat} (G : SimpleGraphSpec n), ¬ HasIndSet G k →
        ∃ π : PNP.DAGResolutionWidthSize.DAGResProof (indSetCNF G k),
          π.size ≤ 2 * (n + 1) ^ k ∧ π.width ≤ n + k) ∧
     (∀ {n k : Nat} (G : SimpleGraphSpec n), ¬ HasClique G k →
        ∃ π : PNP.DAGResolutionWidthSize.DAGResProof (cliqueCNF G k),
          π.size ≤ 2 * (n + 1) ^ k ∧ π.width ≤ n + k)) :=
  ⟨fun G σ => isIndSetBool_iff_isIndSet G σ,
   ⟨⟨k33_phase_splitting_witness.2.2.1,
     k33_phase_splitting_witness.2.2.2.1,
     k33_phase_splitting_witness.2.2.2.2.1,
     k33_phase_splitting_witness.2.1,
     k33_phase_splitting_witness.1⟩,
    bis_open_boundary_separation.2.1,
    bis_open_boundary_separation.2.2⟩,
   ⟨fun G S => isClique_iff_isIndSet_compl G S,
    fun G hno => indSetCNF_bruteForce_dagRes_ub G hno,
    fun G hno => cliqueCNF_bruteForce_dagRes_ub G hno⟩⟩

/-! ## Section 3: Bridge 3 — `PNP.SpaceTimeDerandomizationNisan94Atlas` & Markov Mixing -/

/-- **Bridge 3 (`bridge_nisan94_derandomization_vs_markov_mixing`):**
Pairs Nisan's deterministic `O(log² n)`-space stochastic-matrix-squaring derandomization of
bounded-error random walks (`L ⊆ RL ⊆ BPL ⊆ SC²` in `PNP.SpaceTimeDerandomizationNisan94Atlas`)
with our finite reversible Markov chain contraction hierarchy (`χ²` spectral-gap decay,
`Chen–Eldan` martingale variance/entropy localization, `O(n)` KL vs. `2^n - 1` `χ²` separation,
and `K_{m, m}` exponential Cheeger bottleneck). -/
theorem bridge_nisan94_derandomization_vs_markov_mixing :
    -- (A) Reversible Markov chain contraction, Hellinger–Pinsker, & `O(n)` KL vs. `2^n - 1` `χ²`:
    ((∀ {α : Type} [Fintype α] {K : α → RatDist α} {ν₀ π : RatDist α} {γ ε : ℚ},
        IsReversible K π → IsPSDKernel K π → SpectralGap K π γ → γ ≤ 1 →
        AbsCont ν₀ π → 0 ≤ ε → ∀ t : Nat,
        (1 - γ) ^ t * chiSqDist ν₀ π ≤ 4 * ε ^ 2 →
        tvDist (markovRun K t ν₀) π ≤ ε) ∧
     (∀ {α : Type} [Fintype α] {ν μ : RatDist α},
        AbsCont ν μ → (tvDist ν μ : ℝ) ^ 2 ≤ discreteKL ν μ) ∧
     (∀ n : Nat,
        chiSqDist (diracDist (fun _ => false)) (hardcoreGibbs (emptyGraph n) 1 (by norm_num)) =
          (2 : ℚ) ^ n - 1 ∧
        discreteKL (diracDist (fun _ => false)) (hardcoreGibbs (emptyGraph n) 1 (by norm_num)) =
          (n : ℝ) * Real.log 2)) ∧
    -- (B) Exponential slow-mixing bottleneck of Glauber dynamics on `K_{m, m}`:
    (∀ {m : Nat} (hm : 0 < m) {lam : ℚ} (hlam : 0 < lam) {γ : ℚ},
        SpectralGap
          (glauberKernel (show 0 < m + m by omega) (completeBipartiteGraph m) lam (le_of_lt hlam))
          (hardcoreGibbs (completeBipartiteGraph m) lam (le_of_lt hlam)) γ →
        γ ≤ 2 / ((1 + lam) ^ m - 1)) ∧
    -- (C) Live `PNP.SpaceTimeDerandomizationNisan94Atlas` `L ⊆ RL ⊆ BPL ⊆ SC²`:
    ((∀ L : List Bool → Bool, PNP.VLVNLSecondOrder.InL L → PNP.NisanRLInSC.InRL L) ∧
     (∀ L : List Bool → Bool, PNP.NisanRLInSC.InRL L → PNP.NisanRLInSC.InBPL L) ∧
     (∀ L : List Bool → Bool, PNP.NisanRLInSC.InBPL L → PNP.NisanRLInSC.InSC2 L) ∧
     (∀ L : List Bool → Bool, PNP.NisanRLInSC.InRL L → PNP.NisanRLInSC.InSC2 L)) :=
  ⟨⟨fun hrev hpsd hgap hγ1 hac hε t ht =>
      mixing_tvDist_le_of_spectralGap hrev hpsd hgap hγ1 hac hε t ht,
    fun hac => tvDist_sq_le_discreteKL hac,
    fun n => ⟨(emptyGraph_chiSq_exp_vs_kl_linear n).2.1,
      (emptyGraph_chiSq_exp_vs_kl_linear n).2.2⟩⟩,
   fun {_} hm {_} hlam {_} hgap => (kmm_glauber_spectralGap_exp_small hm hlam hgap).2,
   ⟨PNP.NisanRLInSC.nisan94_sc2_inclusions.1,
    PNP.NisanRLInSC.nisan94_sc2_inclusions.2.1,
    PNP.NisanRLInSC.nisan94_sc2_inclusions.2.2.1,
    PNP.NisanRLInSC.nisan94_sc2_inclusions.2.2.2.1⟩⟩

/-! ## Section 4: Bridge 4 — `PNP.NaturalProofsBarrier` & `#k-SAT` LLL Thresholds -/

/-- **Bridge 4 (`bridge_natural_proofs_and_ksat_lll_thresholds`):**
Unites the `#k-SAT` LLL tractability-vs.-hardness separation (`FGYZ '21` ⊂ `JPV '21` ⊂ `HWY '22`
disjoint from `GGGY '21` / `BGGGS '19` `d ≥ 5 · 2^{k / 2}`, with the explicit open window
`k = 20, Δ = 100` and concrete `3`-CNF witness `demo3CNF`) with the constructive Razborov–Rudich
natural-proofs barrier (`PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`),
anti-large usefulness (`firstHardTable_useful_yet_anti_large`), and non-extensional tableau
compilation (`compileTableauWord_non_extensional`). -/
theorem bridge_natural_proofs_and_ksat_lll_thresholds :
    -- (A) `#k-SAT` LLL hierarchy (`FGYZ ⊂ JPV ⊂ HWY`) & strict disjointness from `GGGY`/`BGGGS`:
    ((∀ k Δ : Nat,
        (InFGYZRegime k Δ → InJPVRegime k Δ) ∧
        (InJPVRegime k Δ → InHWYExponentRegime k Δ) ∧
        (InHWYExponentRegime k Δ → ¬ InKSatLLLHardnessRegime k Δ)) ∧
     (¬ InHWYExponentRegime 20 100 ∧ ¬ InKSatLLLHardnessRegime 20 100 ∧
      InKSatLLLHardnessRegime 20 5120) ∧
     ksatCount demo3CNF = 12) ∧
    -- (B) Live `PNP.NaturalProofsBarrier` Razborov–Rudich barrier & anti-large/non-extensional evasions:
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
          PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : PNP.NaturalProofsBarrier.Word) (m T : Nat),
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T))) := by
  obtain ⟨p₁, p₂, hp_eq, _, hp_ne⟩ := PNP.NaturalProofsBarrier.compileTableauWord_non_extensional
  exact ⟨⟨fun k Δ =>
      ⟨(fgyz_implies_jpv_implies_hwy_exp k Δ).1,
       (fgyz_implies_jpv_implies_hwy_exp k Δ).2,
       (ksat_lll_tractable_disjoint_from_hardness k Δ).1⟩,
     ksat_lll_open_window_witness,
     demo3CNF_ksat_count_witness.1⟩,
    ⟨PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
     fun S hS => let h := PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large S hS
       ⟨h.1, h.2.1⟩,
     ⟨p₁, p₂, hp_eq, hp_ne⟩⟩⟩

/-! ## Section 5: Unconditional Core Atlas & Bridge 5 (`PNP.GrandBarrierSynthesis`) -/

/-- **Unconditional Core Atlas (`sampling_phase_transition_jvv86_unconditional_core`):**
Bundles all three flagship cores (spectral independence + Weitz uniqueness, `Chen–Eldan`
localization + `MLSI` `O(n log(n / ε))` mixing + LLL `#k-SAT`, and `Sly–Sun`/`GSV` phase
coexistence + `GGGY`/`BGGGS` hardness + `#BIS` open-boundary respect), all concrete witnesses
(`K_2`, `K_{3, 3}` `15`-state split, `K_3`, `demo3CNF`), Bridges 1–4, and the Peano-free Shannon
lower bound `diagonalHardLang ∉ P/poly` from `PNP.GrandBarrierSynthesis` — with **ZERO**
`Consistent Peano` assumptions. -/
theorem sampling_phase_transition_jvv86_unconditional_core :
    -- (1) Hardcore uniqueness sharpness (`λ_c(3) = 4`, `λ_c(4) = 27/16`, `K_2` witness):
    (treeUniquenessThreshold 3 = 4 ∧
     treeUniquenessThreshold 4 = 27 / 16 ∧
     IsSpectralIndependent (hardcoreGibbs k2Graph 1 (by norm_num)) (1 / 2)) ∧
    -- (2) `Chen–Eldan` localization law of total entropy & `O(n)` KL vs. `2^n - 1` `χ²`:
    ((∀ {α ι : Type} [Fintype α] [Fintype ι]
        (L : LocSplit α ι) (f : α → ℝ),
        entR L.base f =
          (∑ i : ι, (L.weight.p i : ℝ) * entR (L.branch i) f) +
          entR L.weight (fun i => expectR (L.branch i) f)) ∧
     (∀ n : Nat,
        chiSqDist (diracDist (fun _ => false)) (hardcoreGibbs (emptyGraph n) 1 (by norm_num)) =
          (2 : ℚ) ^ n - 1 ∧
        discreteKL (diracDist (fun _ => false)) (hardcoreGibbs (emptyGraph n) 1 (by norm_num)) =
          (n : ℝ) * Real.log 2)) ∧
    -- (3) `K_{3, 3}` `15`-state phase splitting & `#BIS` open-boundary separation:
    ((indSetConfigs k33Graph).card = 15 ∧
     hardcorePartitionFn k33Graph 5 = 431 ∧
     (¬ ∃ side : Fin 3 → Bool, IsBipartite k3Graph side) ∧
     maxCutValue k3Graph = 2) ∧
    -- (4) `#k-SAT` LLL hierarchy vs. `GGGY`/`BGGGS` hardness + open window + `demo3CNF`:
    (InFGYZRegime 20 2 ∧
     (InJPVRegime 20 10 ∧ ¬ InFGYZRegime 20 10) ∧
     (InHWYExponentRegime 20 15 ∧ ¬ InJPVRegime 20 15) ∧
     (¬ InHWYExponentRegime 20 100 ∧ ¬ InKSatLLLHardnessRegime 20 100 ∧
      InKSatLLLHardnessRegime 20 5120) ∧
     ksatCount demo3CNF = 12) ∧
    -- (5) Live `PNP.GrandBarrierSynthesis` Peano-free constructive separation:
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨⟨treeUniquenessThreshold_three, treeUniquenessThreshold_four,
    k2_hardcore_spectral_independence_witness.2.2.2⟩,
   ⟨fun L f => locSplit_ent_decomp L f,
    fun n => ⟨(emptyGraph_chiSq_exp_vs_kl_linear n).2.1,
      (emptyGraph_chiSq_exp_vs_kl_linear n).2.2⟩⟩,
   ⟨k33_phase_splitting_witness.2.2.1,
    k33_phase_splitting_witness.2.2.2.2.1,
    bis_open_boundary_separation.2.1,
    bis_open_boundary_separation.2.2⟩,
   ⟨fgyz_jpv_hwy_strict_separation_k20.1,
    fgyz_jpv_hwy_strict_separation_k20.2.1,
    fgyz_jpv_hwy_strict_separation_k20.2.2.1,
    ksat_lll_open_window_witness,
    demo3CNF_ksat_count_witness.1⟩,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩

/-- **Bridge 5 (`bridge_grand_barrier_four_barriers`):**
Consistency-conditional bridge (strictly isolating
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`) connecting the sampling–counting
phase-transition theory (hardcore uniqueness, `MLSI`, `Sly–Sun`/`GSV` `MAX-CUT`, `#k-SAT` LLL,
and `#BIS` open boundary) with the repository's four-barrier synthesis
(`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem bridge_grand_barrier_four_barriers
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (A) Sampling phase-transition core invariants:
    (treeUniquenessThreshold 3 = 4 ∧
     treeUniquenessThreshold 4 = 27 / 16 ∧
     (indSetConfigs k33Graph).card = 15 ∧
     (¬ ∃ side : Fin 3 → Bool, IsBipartite k3Graph side) ∧
     (∀ k Δ : Nat, InHWYExponentRegime k Δ → ¬ InKSatLLLHardnessRegime k Δ)) ∧
    -- (B) Live `PNP.GrandBarrierSynthesis` four-barrier synthesis (relativization, natural proofs,
    -- indirect diagonalization):
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
     PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) :=
  ⟨⟨treeUniquenessThreshold_three,
    treeUniquenessThreshold_four,
    k33_phase_splitting_witness.2.2.1,
    k3_not_bipartite,
    fun k Δ => (ksat_lll_tractable_disjoint_from_hardness k Δ).1⟩,
   ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.1.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.2.1.2.2⟩⟩

/-- **Unified Capstone Atlas (`sampling_phase_transition_jvv86_atlas`):**
Master synthesis uniting all three phase-transition cores (`SpectralIndependenceCore`,
`ChenEldanLocalizationMLSICore`, `SlySunPhaseCoexistenceHardnessCore`) with all five live
cross-module bridges (`JVV86CountSampleEquivTheorem`, `BISIndependentSetCNFCore`,
`SpaceTimeDerandomizationNisan94Atlas`, `NaturalProofsBarrier`, and `GrandBarrierSynthesis`),
strictly isolating `[FFL.Entailment.Consistent Peano]` to this theorem and Bridge 5. -/
theorem sampling_phase_transition_jvv86_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Uniqueness sharpness (`λ < λ_c` `MLSI`/spectral gap vs. `λ > λ_c` `MAX-CUT`) & `JVV86`:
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
        HasFPRAS M ↔ HasFPAUS M)) ∧
    -- (2) `K_{3, 3}` `15`-state witness, `#BIS` open boundary, & `BISIndependentSetCNFCore`:
    ((indSetConfigs k33Graph).card = 15 ∧
     hardcorePartitionFn k33Graph 5 = 431 ∧
     (¬ ∃ side : Fin 3 → Bool, IsBipartite k3Graph side) ∧
     (∀ {n : Nat} (G : SimpleGraphSpec n) (S : Finset (Fin n)),
        IsClique G S ↔ IsIndSet (complGraph G) S)) ∧
    -- (3) `Nisan '94` `RL ⊆ SC²`, `O(n)` KL vs. `2^n - 1` `χ²`, & `K_{m, m}` slow mixing:
    ((∀ L : List Bool → Bool, PNP.NisanRLInSC.InRL L → PNP.NisanRLInSC.InSC2 L) ∧
     (∀ n : Nat,
        chiSqDist (diracDist (fun _ => false)) (hardcoreGibbs (emptyGraph n) 1 (by norm_num)) =
          (2 : ℚ) ^ n - 1 ∧
        discreteKL (diracDist (fun _ => false)) (hardcoreGibbs (emptyGraph n) 1 (by norm_num)) =
          (n : ℝ) * Real.log 2) ∧
     (∀ {m : Nat} (hm : 0 < m) {lam : ℚ} (hlam : 0 < lam) {γ : ℚ},
        SpectralGap
          (glauberKernel (show 0 < m + m by omega) (completeBipartiteGraph m) lam (le_of_lt hlam))
          (hardcoreGibbs (completeBipartiteGraph m) lam (le_of_lt hlam)) γ →
        γ ≤ 2 / ((1 + lam) ^ m - 1))) ∧
    -- (4) `#k-SAT` LLL threshold separation vs. `NaturalProofsBarrier`:
    ((∀ k Δ : Nat, InHWYExponentRegime k Δ → ¬ InKSatLLLHardnessRegime k Δ) ∧
     (¬ InHWYExponentRegime 20 100 ∧ ¬ InKSatLLLHardnessRegime 20 100 ∧
      InKSatLLLHardnessRegime 20 5120) ∧
     ksatCount demo3CNF = 12 ∧
     (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) ∧
    -- (5) `GrandBarrierSynthesis` honest barrier scoping:
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) :=
  ⟨⟨bridge_jvv86_uniqueness_sharpness.1.1,
    bridge_jvv86_uniqueness_sharpness.2.2.1⟩,
   ⟨bridge_bis_cnf_and_independent_set_boundary.2.1.1.1,
    bridge_bis_cnf_and_independent_set_boundary.2.1.1.2.2.1,
    bridge_bis_cnf_and_independent_set_boundary.2.1.2.1,
    bridge_bis_cnf_and_independent_set_boundary.2.2.1⟩,
   ⟨bridge_nisan94_derandomization_vs_markov_mixing.2.2.2.2.2,
    bridge_nisan94_derandomization_vs_markov_mixing.1.2.2,
    bridge_nisan94_derandomization_vs_markov_mixing.2.1⟩,
   ⟨fun k Δ => (bridge_natural_proofs_and_ksat_lll_thresholds.1.1 k Δ).2.2,
    bridge_natural_proofs_and_ksat_lll_thresholds.1.2.1,
    bridge_natural_proofs_and_ksat_lll_thresholds.1.2.2,
    bridge_natural_proofs_and_ksat_lll_thresholds.2.1⟩,
   ⟨sampling_phase_transition_jvv86_unconditional_core.2.2.2.2,
    bridge_grand_barrier_four_barriers.2.1,
    bridge_grand_barrier_four_barriers.2.2.2⟩⟩

end PNP.SamplingPhaseTransitionJVV86Atlas
