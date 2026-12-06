/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BarvinokTaylorLogZeroFreeCore
import PNP.HeilmannLiebMatchingsAndHardcoreFPTAS
import PNP.LeeYangIsingZeroAccumulationHardness
import PNP.SpectralIndependenceCore
import PNP.ChenEldanLocalizationMLSICore
import PNP.SlySunPhaseCoexistenceHardnessCore
import PNP.SamplingPhaseTransitionJVV86Atlas
import PNP.JVV86CountSampleEquivTheorem
import PNP.BISIndependentSetCNFCore
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Zero-Free Partition Functions, Barvinok `FPTAS`, & Phase-Transition Atlas

This capstone atlas unites the four-module Cross-Domain formalization of Barvinok–Patel–Regts
deterministic approximate counting (`FPTAS`) via complex zero-free disks with all three canonical
partition-function phase transitions and all **seven live cross-module bridges** across the
repository:

1. **Barvinok–Patel–Regts Engine (`PNP.BarvinokTaylorLogZeroFreeCore`):**
   - Complex root factorization, Newton–Girard power-sum identities and product additivity
     (`newtonPowerSums_mul`), truncated Taylor-log `O(log(n / ε))` error bounds
     (`barvinok_taylor_log_error_bound`, `barvinok_log_degree_threshold`), polynomial strip
     pullbacks (`barvinok_poly_pullback_zeroFree`), Patel–Regts `(Δ + 1)^{2 k}` connected induced
     subgraph bounds (`bounded_degree_connected_subsets_le`), and deterministic `DetFPTAS`
     certificates upgrading randomized `ApproxCounter` (`detFPTAS_implies_deterministic_approxCounter`).
2. **Matchings Phase Transition (`PNP.HeilmannLiebMatchingsAndHardcoreFPTAS`, Section 1):**
   - Heilmann–Lieb (*Commun. Math. Phys.* '72, `doi:10.1007/BF01877590`) real negative roots
     (`heilmann_lieb_real_negative_roots`) and bounded-`Δ` disk `‖z‖ < 1 / (4 (Δ - 1))`
     (`heilmann_lieb_bounded_deg_zeroFree`) → Barvinok `FPTAS`
     (`heilmann_lieb_barvinok_matching_fptas_bound`), contrasted with `BGGS '21`
     (`doi:10.1145/3448645`) `#P`-hardness past the boundary and the explicit unbounded-`Δ`
     `starGraph m` collapse guardrail (`starGraph_matching_collapse`, `‖root‖ = 1 / m → 0`).
3. **Hardcore Sokal-Cardioid Phase Transition (`PNP.HeilmannLiebMatchingsAndHardcoreFPTAS`, Section 2):**
   - Shearer disk (`1985`, `doi:10.1007/BF02579368`, `(Δ - 1)^{Δ - 1} / Δ^Δ`), Sokal cardioid
     boundary `sokalCardioidBoundary` connecting `-shearerThreshold Δ` to Weitz's
     `treeUniquenessThreshold Δ = (Δ - 1)^{Δ - 1} / (Δ - 2)^Δ` (`STOC '06`), and Peters–Regts
     (*Michigan Math. J.* '19, `doi:10.1307/mmj/1541667626`) cardioid pullback `FPTAS`
     (`peters_regts_cardioid_pullback_zeroFree`), contrasted with explicit non-real `K_{m, m}`
     complex roots (`bggs20_kmm_complex_zero`) and `BGGS '20` (`doi:10.1137/18M1184485`).
4. **Ising Lee–Yang Phase Transition & `3-SAT` Pinch (`PNP.LeeYangIsingZeroAccumulationHardness`):**
   - Unconditional Asano contraction and **Lee–Yang Circle Theorem** (*Phys. Rev.* '52,
     `doi:10.1103/PhysRev.87.410`, `lee_yang_circle_theorem`), yielding Liu–Sinclair–Srivastava
     (*FOCS '17*, `doi:10.1109/FOCS.2017.95`) degree-independent external-field `FPTAS`
     (`lss_ferro_external_field_fptas_bound`), vs. antiferromagnetic `x = 2` unit-circle violation
     (`ising_k2_antiferro_unit_circle_violation`, `Goldberg–Guo '17`), plus the satisfiable
     `3-SAT` zero-pinch sharpness guardrail (`sat3PinchFamily_zero_pinch`, `‖z_m - 1‖ ≤ 2π / m`).

## Seven Live Cross-Module Bridges

1. **`PNP.SpectralIndependenceCore` (`bridge1_spectral_independence_and_cardioid`):** Links Weitz's
   `λ_c(Δ)`, subcritical Jacobian `< 1`, `Ω(1 / (C n))` spectral gap, and `K_2` spectral
   independence directly with the Shearer disk, Sokal cardioid endpoints, Peters–Regts pullback
   `FPTAS`, and `BGGS '20` complex `K_{m, m}` roots.
2. **`PNP.ChenEldanLocalizationMLSICore` (`bridge2_chen_eldan_mlsi_and_3sat_pinch`):** Links
   `Ω(1 / n)` `MLSI` `O(n log(n / ε))` Glauber mixing, `O(n)` KL vs. `2^n - 1` `χ²`, and the
   tractable LLL `#k-SAT` hierarchy (`FGYZ ⊂ JPV ⊂ HWY`) against `sat3PinchFamily_zero_pinch`.
3. **`PNP.SlySunPhaseCoexistenceHardnessCore` & `PNP.SamplingPhaseTransitionJVV86Atlas`
   (`bridge3_sly_sun_sampling_atlas_and_phase_atlas`):** Links `sampling_phase_transition_jvv86_unconditional_core`,
   `K_{m, m}` exponential bottlenecks, supercritical `MAX-CUT` collapse, and LLL disjointness with
   all three Barvinok zero-free phase transitions (**Peano-free**).
4. **`PNP.JVV86CountSampleEquivTheorem` (`bridge4_jvv86_count_sample_and_det_fptas`):** Links
   `DetFPTAS` deterministic upgrades of `ApproxCounter` with `jvv86_count_sample_equiv` (`HasFPRAS ↔ HasFPAUS`),
   `k33MatchingTree`, and `skewedTree_counts`.
5. **`PNP.BISIndependentSetCNFCore` (`bridge5_bis_independent_set_cnf`):** Links `indSetsOn` / Shearer
   disk zero-freeness and `hardcore_small_graphs_decide` with `isClique_iff_isIndSet_compl` and
   `O(n^k)` `DAGRes` refutation bounds on `indSetCNF` and `cliqueCNF`.
6. **`PNP.NaturalProofsBarrier` (`bridge6_natural_proofs_barrier`):** Links Razborov–Rudich
   natural-proofs barriers, `firstHardTable_useful_yet_anti_large`, non-extensionality, and the
   Peano-free `diagonalHardLang ∉ P/poly` separation with Barvinok strip pullbacks and both negative
   guardrails (`starGraph_matching_collapse` and `sat3PinchFamily_zero_pinch`).
7. **`PNP.GrandBarrierSynthesis` (`bridge7_grand_barrier_four_barriers_zerofree` &
   `zero_free_partition_and_phase_atlas`):** Strictly isolates
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to Bridge 7 and the Peano-conditional
   capstone, leaving Bridges 1–6 and `zerofree_phase_transition_unconditional_master` 100% free of
   Peano consistency assumptions.

## Honest Scope Notes & Prior Art

- Prior Lean 4 bounded-degree partition-function contraction formalizations are credited to
  `https://github.com/cslib-community/cslib-frontier` (`ContractionPartitionFunction.lean`).
- All `#P`-hardness compilers (`MatchingBoundaryHardnessCompiler`, `BGGSHardcoreComplexHardnessCert`,
  `GoldbergGuoComplexIsingCompiler`) formalize polynomial-time oracle reductions without claiming
  unconditional `P ≠ NP` or `#BIS` `NP`-hardness; `sat3PinchFamily_zero_pinch` exhibits explicit
  `O(1 / m)` root pinching at `z = 1` blocking Lee–Yang `FPTAS` extensions to `#SAT`/`CAPP`.
-/

set_option autoImplicit false

namespace PNP.ZeroFreePartitionAndPhaseAtlas

open scoped BigOperators
open Polynomial
open PNP.JVV86SelfReducibleTreeCore
open PNP.JVV86CountSampleEquivTheorem
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec HasMaxDeg)
open PNP.IndependentSetAndVertexCoverCNFCore (IsIndSet HasIndSet indSetCNF)
open PNP.BISIndependentSetCNFCore
open PNP.SpectralIndependenceCore
open PNP.ChenEldanLocalizationMLSICore
open PNP.SlySunPhaseCoexistenceHardnessCore
open PNP.SamplingPhaseTransitionJVV86Atlas
open PNP.BarvinokTaylorLogZeroFreeCore
open PNP.HeilmannLiebMatchingsAndHardcoreFPTAS
open PNP.LeeYangIsingZeroAccumulationHardness

/-! ## Section 1: Bridges 1–6 (Strictly Peano-Free Live Integration) -/

section BridgesOneToSix

/-- **Bridge 1 (`bridge1_spectral_independence_and_cardioid`):**
Unites `PNP.SpectralIndependenceCore` (`λ_c(3) = 4`, `λ_c(4) = 27/16`, `λ_c(5) = 256/243`,
Weitz fixed-point and Jacobian `< 1` contraction, variance factorization spectral gap, and `K_2`
spectral independence) with Shearer's complex disk zero-freeness, exact Sokal cardioid endpoints,
Peters–Regts pullback `FPTAS`, and `BGGS '20` complex `K_{m, m}` zeros. -/
theorem bridge1_spectral_independence_and_cardioid :
    -- (A) `SpectralIndependenceCore` Weitz uniqueness & subcritical Jacobian/spectral-gap engine:
    ((treeUniquenessThreshold 3 = 4 ∧
      treeUniquenessThreshold 4 = 27 / 16 ∧
      treeUniquenessThreshold 5 = 256 / 243) ∧
     (∀ {Δ : Nat}, 3 ≤ Δ →
        weitzTreeRec (Δ - 1) (treeUniquenessThreshold Δ) (criticalTreeRatio Δ) =
          criticalTreeRatio Δ) ∧
     (∀ {Δ : Nat}, 3 ≤ Δ → ∀ {r : ℚ}, 0 ≤ r → r < criticalTreeRatio Δ →
        ((Δ - 1 : Nat) : ℚ) * r / (1 + r) < 1) ∧
     (∀ {n : Nat} (hn : 0 < n) (G : SimpleGraphSpec n) (lam : ℚ) (hlam : 0 ≤ lam) {C : ℚ},
        0 < C → HasVarianceFactorization G lam hlam C →
        SpectralGap (glauberKernel hn G lam hlam) (hardcoreGibbs G lam hlam)
          (1 / (C * (n : ℚ)))) ∧
     IsSpectralIndependent (hardcoreGibbs k2Graph 1 (by norm_num)) (1 / 2)) ∧
    -- (B) Shearer complex disk, Sokal cardioid endpoints, Peters–Regts pullback, & `K_{m, m}` zeros:
    ((∀ {n Δ : Nat} (G : SimpleGraphSpec n), HasMaxDeg G Δ →
        ∀ {z : ℂ}, ‖z‖ < shearerThreshold Δ →
          ∀ S : Finset (Fin n), hardcorePolyOnC G S z ≠ 0) ∧
     (∀ {Δ : Nat}, 3 ≤ Δ →
        sokalCardioidBoundary Δ 0 = (treeUniquenessThreshold Δ : ℂ) ∧
        sokalCardioidBoundary Δ Real.pi = -(shearerThreshold Δ : ℂ)) ∧
     (∀ {n Δ : Nat} {lam : ℚ} (cert : PetersRegtsCardioidNeighborhoodCert Δ lam)
        (G : SimpleGraphSpec n), HasMaxDeg G Δ → 1 ≤ n → 1 ≤ cert.pullbackPoly.natDegree →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
          IsZeroFreeOnDisk
            (((hardcorePolyQ G).map (algebraMap ℚ ℂ)).comp cert.pullbackPoly)
            cert.pullbackRadius) ∧
     (∀ m : Nat, 3 ≤ m → ∃ z₁ : ℂ,
        z₁.im ≠ 0 ∧ hardcorePolyOnC (completeBipartiteGraph m) Finset.univ z₁ = 0)) :=
  ⟨⟨⟨treeUniquenessThreshold_three, treeUniquenessThreshold_four, treeUniquenessThreshold_five⟩,
    fun {_} hΔ => weitzTreeRec_fixedPoint_at_critical hΔ,
    fun {_} hΔ {_} hr0 hr => (weitz_subcritical_derivative_lt_one hΔ hr0 hr).2,
    fun {_} hn G lam hlam {_} hC hvf =>
      (varianceFactorization_implies_glauber_spectralGap hn G lam hlam hC hvf).1,
    k2_hardcore_spectral_independence_witness.2.2.2⟩,
   ⟨fun {_ _} G hdeg {_} hz S => hardcore_shearer_disk_zeroFree G hdeg hz S,
    fun {_} hΔ => sokalCardioidBoundary_endpoints hΔ,
    fun {_ _ _} cert G hdeg hn hd {_} hε0 hε1 =>
      (peters_regts_cardioid_pullback_zeroFree cert G hdeg hn hd hε0 hε1).2.2.1,
    bggs20_kmm_complex_zero.1⟩⟩

/-- **Bridge 2 (`bridge2_chen_eldan_mlsi_and_3sat_pinch`):**
Unites `PNP.ChenEldanLocalizationMLSICore` (`Ω(1 / n)` `MLSI` `O(n log(n / ε))` Glauber mixing,
`O(n)` KL vs. `2^n - 1` `χ²` separation, `FGYZ ⊂ JPV ⊂ HWY` tractable LLL hierarchy, and
`demo3CNF`) with the `3-SAT` zero-pinch sharpness guardrail (`sat3PinchFamily_zero_pinch` and
`sat3ComplexPinchCNF_decide`), proving why satisfiable `3`-SAT evades Lee–Yang zero-freeness. -/
theorem bridge2_chen_eldan_mlsi_and_3sat_pinch :
    -- (A) `Chen–Eldan` `MLSI` `O(n log(n / ε))` mixing & `O(n)` KL vs. `2^n - 1` `χ²`:
    ((∀ {n : Nat}, 0 < n → ∀ (G : SimpleGraphSpec n) (lam : ℚ) (hlam : 0 < lam)
        {K : (Fin n → Bool) → RatDist (Fin n → Bool)} {c ε : ℝ},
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
     (∀ k Δ : Nat, (InFGYZRegime k Δ → InJPVRegime k Δ) ∧
        (InJPVRegime k Δ → InHWYExponentRegime k Δ)) ∧
     ksatCount demo3CNF = 12) ∧
    -- (B) `3-SAT` zero-pinch sharpness blocking Lee–Yang / Barvinok `FPTAS` on `#SAT`/`CAPP`:
    ((∀ m : Nat, 1 ≤ m → ∃ z : ℂ,
        ksatCount (sat3PinchFamily m) = 1 ∧
        satViolationPolyC (sat3PinchFamily m) z = 0 ∧
        ‖z - 1‖ ≤ 2 * Real.pi / (m : ℝ)) ∧
     (∀ R : ℝ, 0 < R → ∃ (m : Nat) (z : ℂ),
        1 ≤ m ∧ ksatCount (sat3PinchFamily m) = 1 ∧
        ‖z - 1‖ < R ∧ satViolationPolyC (sat3PinchFamily m) z = 0) ∧
     (∀ z : ℂ, satViolationPolyC sat3ComplexPinchCNF z = 1 + 2 * z + 5 * z ^ 2)) :=
  ⟨⟨fun {_} hn G lam hlam {_ _ _} hc0 hcn hε hrev hdec t ht =>
      mlsi_optimal_glauber_mixing_time hn G lam hlam hc0 hcn hε hrev hdec t ht,
    fun n => ⟨(emptyGraph_chiSq_exp_vs_kl_linear n).2.1,
      (emptyGraph_chiSq_exp_vs_kl_linear n).2.2⟩,
    fgyz_implies_jpv_implies_hwy_exp,
    demo3CNF_ksat_count_witness.1⟩,
   ⟨sat3PinchFamily_zero_pinch.1,
    sat3PinchFamily_zero_pinch.2,
    sat3ComplexPinchCNF_roots_inside_half_disk.1⟩⟩

/-- **Bridge 3 (`bridge3_sly_sun_sampling_atlas_and_phase_atlas`):**
Peano-free integration uniting `PNP.SlySunPhaseCoexistenceHardnessCore` and
`PNP.SamplingPhaseTransitionJVV86Atlas.sampling_phase_transition_jvv86_unconditional_core`
(`K_{m, m}` bottleneck, supercritical `MAX-CUT` collapse, `#BIS` open-boundary witness, LLL
disjointness) with all three complex zero-free phase transitions (Heilmann–Lieb matchings +
`starGraph` guardrail, Shearer hardcore, and Lee–Yang / `LSS '17` Ising + antiferromagnetic
violation). -/
theorem bridge3_sly_sun_sampling_atlas_and_phase_atlas :
    -- (A) `SamplingPhaseTransitionJVV86Atlas` Peano-free unconditional core & `Sly–Sun` hardness:
    ((indSetConfigs k33Graph).card = 15 ∧
     hardcorePartitionFn k33Graph 5 = 431 ∧
     (¬ ∃ side : Fin 3 → Bool, IsBipartite k3Graph side) ∧
     (∀ {m : Nat} (hm : 0 < m) {lam : ℚ} (hlam : 0 < lam) {γ : ℚ},
        SpectralGap
          (glauberKernel (show 0 < m + m by omega) (completeBipartiteGraph m) lam (le_of_lt hlam))
          (hardcoreGibbs (completeBipartiteGraph m) lam (le_of_lt hlam)) γ →
        γ ≤ 2 / ((1 + lam) ^ m - 1)) ∧
     (∀ {Δ : Nat} {lam : ℚ} (C : SupercriticalGadgetCompiler Δ lam)
        {n : Nat} (G : SimpleGraphSpec n) (Est : ℚ),
        gadgetIsingPartitionFn G (C.coupling n) / C.approxFactor ≤ Est →
        Est ≤ C.approxFactor * gadgetIsingPartitionFn G (C.coupling n) →
        ∀ k : Nat, k ≤ maxCutValue G ↔ C.coupling n ^ k / C.approxFactor ≤ Est) ∧
     (∀ k Δ : Nat, InHWYExponentRegime k Δ → ¬ InKSatLLLHardnessRegime k Δ)) ∧
    -- (B) All three Barvinok complex zero-free phase transitions + unbounded-`Δ` & Ising guardrails:
    ((∀ {n : Nat} (G : SimpleGraphSpec n) (z : ℂ),
        matchingPolyOnC G Finset.univ z = 0 → z.im = 0 ∧ z.re < 0) ∧
     (∀ R : ℝ, 0 < R → ∃ (k : Nat) (w : ℂ),
        HasMaxDeg (starGraph k) k ∧ ‖w‖ < R ∧
        matchingPolyOnC (starGraph k) Finset.univ w = 0) ∧
     (∀ {n : Nat} (G : SimpleGraphSpec n) {x : ℝ}, |x| ≤ 1 →
        (∀ z : ℂ, ‖z‖ < 1 → isingPoly G (x : ℂ) z ≠ 0) ∧
        (∀ z : ℂ, isingPoly G (x : ℂ) z = 0 → ‖z‖ = 1)) ∧
     (let z₁ : ℂ := ((-2 + Real.sqrt 3 : ℝ) : ℂ)
      isingPoly k2Graph 2 z₁ = 0 ∧ ‖z₁‖ < 1)) :=
  ⟨⟨sampling_phase_transition_jvv86_unconditional_core.2.2.1.1,
    sampling_phase_transition_jvv86_unconditional_core.2.2.1.2.1,
    sampling_phase_transition_jvv86_unconditional_core.2.2.1.2.2.1,
    fun {_} hm {_} hlam {_} hgap => (kmm_glauber_spectralGap_exp_small hm hlam hgap).2,
    fun {_ _} C {_} G Est hlo hhi k =>
      (sly_sun_gsv_supercritical_maxcut_collapse C G Est hlo hhi k).1,
    fun k Δ => (ksat_lll_tractable_disjoint_from_hardness k Δ).1⟩,
   ⟨fun {_} G z hroot => heilmann_lieb_real_negative_roots G z hroot,
    starGraph_matching_collapse 1 0 |>.2.2,
    fun {_} G {_} hx => lee_yang_circle_theorem G hx,
    ⟨ising_k2_antiferro_unit_circle_violation.2.1,
     ising_k2_antiferro_unit_circle_violation.2.2.1⟩⟩⟩

/-- **Bridge 4 (`bridge4_jvv86_count_sample_and_det_fptas`):**
Unites deterministic Barvinok–Patel–Regts `FPTAS` certificates (`DetFPTAS` upgrading randomized
`ApproxCounter` via `detFPTAS_implies_deterministic_approxCounter`, `barvinok_taylor_log_error_bound`,
and `patel_regts_log_cutoff_poly_bound`) with `PNP.JVV86CountSampleEquivTheorem`
(`jvv86_count_sample_equiv`, `k33MatchingTree_verified`, and `skewedTree_counts`). -/
theorem bridge4_jvv86_count_sample_and_det_fptas :
    -- (A) Deterministic `FPTAS` upgrades randomized `ApproxCounter`, plus Patel–Regts poly cutoff:
    ((∀ {Node Witness : Type} [Fintype Witness] [DecidableEq Witness]
        (T : SelfReducibleTree Node Witness), DetFPTAS T →
        ∀ {ε : ℚ}, 0 < ε → ε ≤ 1 → Nonempty (ApproxCounter T ε 0)) ∧
     (∀ {P : Polynomial ℂ} {R : ℝ} {n : Nat},
        P.eval 0 = 1 → P.natDegree ≤ n → 0 < R → IsZeroFreeOnDisk P R →
        ∀ {z : ℂ}, ‖z‖ < R → ∀ m : Nat,
          ‖rootBranchLog P z - barvinokTaylorLog (fun j => P.coeff j) m z‖ ≤
            (n : ℝ) * (‖z‖ / R) ^ (m + 1) / (((m : ℝ) + 1) * (1 - ‖z‖ / R))) ∧
     (∀ {Δ c k M : Nat}, k ≤ c * Nat.log 2 (M + 1) →
        (Δ + 1) ^ (2 * k) ≤ (M + 1) ^ (2 * c * (Nat.log 2 (Δ + 1) + 1)))) ∧
    -- (B) Live `PNP.JVV86CountSampleEquivTheorem` `HasFPRAS ↔ HasFPAUS` & `K_{3, 3}` / `skewedTree`:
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
     k33MatchingTree.count [] = 6 ∧
     (∀ d : Nat,
        (skewedTree d).count [false] = 2 ^ d ∧
        (skewedTree d).count [true] = 1 ∧
        (skewedTree d).count [] = 2 ^ d + 1)) :=
  ⟨⟨fun {_ _ _ _} _ F {_} hε0 hε1 => ⟨detFPTAS_implies_deterministic_approxCounter F hε0 hε1⟩,
    fun {_ _ _} h0 hdeg hR hzf {_} hz m => barvinok_taylor_log_error_bound h0 hdeg hR hzf hz m,
    fun {_ _ _ _} hk => patel_regts_log_cutoff_poly_bound hk⟩,
   ⟨fun {_ _ _ _} M => jvv86_count_sample_equiv M,
    k33MatchingTree_verified.1,
    skewedTree_counts⟩⟩

/-- **Bridge 5 (`bridge5_bis_independent_set_cnf`):**
Unites `PNP.BISIndependentSetCNFCore` (complement duality `IsClique G S ↔ IsIndSet (complGraph G) S`
and `O(n^k)` `DAGRes` refutation bounds on `indSetCNF` and `cliqueCNF`) with Shearer-disk complex
zero-freeness of `indSetsOn G S` and the `K_{3, 3}` `15`-state independent-set witness. -/
theorem bridge5_bis_independent_set_cnf :
    -- (A) Shearer complex zero-freeness on `indSetsOn G S` & `K_{3, 3}` `15`-state witness:
    ((∀ {n Δ : Nat} (G : SimpleGraphSpec n), HasMaxDeg G Δ →
        ∀ {z : ℂ}, ‖z‖ < shearerThreshold Δ →
          ∀ S : Finset (Fin n), hardcorePolyOnC G S z ≠ 0) ∧
     hardcorePartitionFn k33Graph 1 = 15 ∧
     hardcorePartitionFn k33Graph 5 = 431) ∧
    -- (B) Live `PNP.BISIndependentSetCNFCore` complement duality & `O(n^k)` `DAGRes` upper bounds:
    ((∀ {n : Nat} (G : SimpleGraphSpec n) (S : Finset (Fin n)),
        IsClique G S ↔ IsIndSet (complGraph G) S) ∧
     (∀ {n k : Nat} (G : SimpleGraphSpec n), ¬ HasIndSet G k →
        ∃ π : PNP.DAGResolutionWidthSize.DAGResProof (indSetCNF G k),
          π.size ≤ 2 * (n + 1) ^ k ∧ π.width ≤ n + k) ∧
     (∀ {n k : Nat} (G : SimpleGraphSpec n), ¬ HasClique G k →
        ∃ π : PNP.DAGResolutionWidthSize.DAGResProof (cliqueCNF G k),
          π.size ≤ 2 * (n + 1) ^ k ∧ π.width ≤ n + k)) :=
  ⟨⟨fun {_ _} G hdeg {_} hz S => hardcore_shearer_disk_zeroFree G hdeg hz S,
    k33_phase_splitting_witness.2.2.2.1,
    k33_phase_splitting_witness.2.2.2.2.1⟩,
   ⟨fun {_} G S => isClique_iff_isIndSet_compl G S,
    fun {_ _} G hno => indSetCNF_bruteForce_dagRes_ub G hno,
    fun {_ _} G hno => cliqueCNF_bruteForce_dagRes_ub G hno⟩⟩

/-- **Bridge 6 (`bridge6_natural_proofs_barrier`):**
Unites `PNP.NaturalProofsBarrier` (`razborov_rudich_natural_proofs_barrier`,
`firstHardTable_useful_yet_anti_large`, `compileTableauWord_non_extensional`) and the Peano-free
diagonal separation `diagonalHardLang ∉ P/poly` with Barvinok strip pullbacks, power-sum
product additivity, and both non-overclaiming negative guardrails (`starGraph_matching_collapse`
and `sat3PinchFamily_zero_pinch`). -/
theorem bridge6_natural_proofs_barrier :
    -- (A) `NaturalProofsBarrier` & `GrandBarrierSynthesis` Peano-free constructive separation:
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
            PNP.SATCertificate.compileTableauWord p₂ x m T)) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (B) Barvinok pullback, Newton additivity, & both `W8-B5`/`W1-B5` negative guardrails:
    ((∀ {P Q : Polynomial ℂ}, P.eval 0 = 1 → Q.eval 0 = 1 → ∀ {k : Nat}, 1 ≤ k →
        newtonPowerSums (fun j => (P * Q).coeff j) k =
          newtonPowerSums (fun j => P.coeff j) k + newtonPowerSums (fun j => Q.coeff j) k) ∧
     (IsZeroFreeOnDisk
        ((1 + Polynomial.X).comp
          (Polynomial.C (1 / 3 : ℂ) * (Polynomial.C 2 * Polynomial.X + Polynomial.X ^ 2)))
        (6 / 5 : ℝ)) ∧
     (∀ R : ℝ, 0 < R → ∃ (k : Nat) (w : ℂ),
        HasMaxDeg (starGraph k) k ∧ ‖w‖ < R ∧
        matchingPolyOnC (starGraph k) Finset.univ w = 0) ∧
     (∀ R : ℝ, 0 < R → ∃ (m : Nat) (z : ℂ),
        1 ≤ m ∧ ksatCount (sat3PinchFamily m) = 1 ∧
        ‖z - 1‖ < R ∧ satViolationPolyC (sat3PinchFamily m) z = 0)) := by
  obtain ⟨p₁, p₂, hp_eq, _, hp_ne⟩ := PNP.NaturalProofsBarrier.compileTableauWord_non_extensional
  exact ⟨⟨PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
    fun S hS => let h := PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large S hS
      ⟨h.1, h.2.1⟩,
    ⟨p₁, p₂, hp_eq, hp_ne⟩,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩,
   ⟨fun {_ _} hP0 hQ0 {_} hk => newtonPowerSums_mul hP0 hQ0 hk,
    barvinok_strip_pullback_witness.2.2.2.2.2,
    (starGraph_matching_collapse 1 0).2.2,
    sat3PinchFamily_zero_pinch.2⟩⟩

end BridgesOneToSix

/-! ## Section 2: Peano-Free Unconditional Master Synthesis -/

/-- **Peano-Free Unconditional Master (`zerofree_phase_transition_unconditional_master`):**
Aggregates the complete Barvinok–Patel–Regts complex-analytic/combinatorial core, all three
canonical zero-free vs. `#P`-hardness phase transitions (Heilmann–Lieb matchings, Shearer/Sokal
cardioid hardcore, Lee–Yang/`LSS '17` Ising), all concrete `decide` witnesses across all four
modules, both negative-filter guardrails (`starGraph_matching_collapse` and
`sat3PinchFamily_zero_pinch`), and live Bridges 1–6 — with **ZERO** `Consistent Peano`
assumptions. -/
theorem zerofree_phase_transition_unconditional_master :
    -- (1) Barvinok Newton–Girard round-trip, log error bound, Patel–Regts cutoff, & `DetFPTAS`:
    ((∀ {R : Type} [Field R] [CharZero R] (c : Nat → R), c 0 = 1 →
        ∀ k : Nat, newtonCoeffsFromPowerSums (newtonPowerSums c) k = c k) ∧
     (∀ {n Δ k : Nat} (G : SimpleGraphSpec n), HasMaxDeg G Δ → ∀ (r : Fin n)
        (T : Finset (Finset (Fin n))),
        (∀ S ∈ T, S.card = k ∧ r ∈ S ∧ IsConnectedSubset G S) →
        T.card ≤ (Δ + 1) ^ (2 * k)) ∧
     (∀ {Node Witness : Type} [Fintype Witness] [DecidableEq Witness]
        (T : SelfReducibleTree Node Witness), DetFPTAS T →
        ∀ {ε : ℚ}, 0 < ε → ε ≤ 1 → Nonempty (ApproxCounter T ε 0))) ∧
    -- (2) Matchings (`Heilmann–Lieb`), Hardcore (`Shearer`/`Sokal`/`Peters–Regts`), & Ising (`Lee–Yang`/`LSS`):
    ((∀ {n Δ : Nat}, 2 ≤ Δ → 2 ≤ n → ∀ (G : SimpleGraphSpec n), HasMaxDeg G Δ →
        ∀ {z : ℚ}, |(z : ℝ)| < heilmannLiebRadius Δ → 0 < (matchingPolyQ G).eval z →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
          ∃ m : Nat,
            (1 - ε) * (((matchingPolyQ G).eval z : ℚ) : ℝ) ≤
              Real.exp (barvinokTaylorLogQ (fun j => (matchingPolyQ G).coeff j) m z : ℝ) ∧
            Real.exp (barvinokTaylorLogQ (fun j => (matchingPolyQ G).coeff j) m z : ℝ) ≤
              (1 + ε) * (((matchingPolyQ G).eval z : ℚ) : ℝ)) ∧
     (∀ {n Δ : Nat}, 1 ≤ n → ∀ (G : SimpleGraphSpec n), HasMaxDeg G Δ →
        ∀ {lam : ℚ}, 0 ≤ lam → |(lam : ℝ)| < shearerThreshold Δ →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
          ∃ m : Nat,
            (1 - ε) * (hardcorePartitionFn G lam : ℝ) ≤
              Real.exp (barvinokTaylorLogQ (fun j => (hardcorePolyQ G).coeff j) m lam : ℝ) ∧
            Real.exp (barvinokTaylorLogQ (fun j => (hardcorePolyQ G).coeff j) m lam : ℝ) ≤
              (1 + ε) * (hardcorePartitionFn G lam : ℝ)) ∧
     (∀ {n : Nat}, 1 ≤ n → ∀ (G : SimpleGraphSpec n) {x z : ℚ},
        0 ≤ x → |(x : ℝ)| ≤ 1 → 0 ≤ z → |(z : ℝ)| < 1 →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
          ∃ m : Nat,
            (1 - ε) * (((isingPolyQ G x).eval z : ℚ) : ℝ) ≤
              Real.exp (barvinokTaylorLogQ (fun j => (isingPolyQ G x).coeff j) m z : ℝ) ∧
            Real.exp (barvinokTaylorLogQ (fun j => (isingPolyQ G x).coeff j) m z : ℝ) ≤
              (1 + ε) * (((isingPolyQ G x).eval z : ℚ) : ℝ))) ∧
    -- (3) Sharp complex root-accumulation boundaries & guardrails (`starGraph` & `sat3PinchFamily`):
    ((∀ R : ℝ, 0 < R → ∃ (k : Nat) (w : ℂ),
        HasMaxDeg (starGraph k) k ∧ ‖w‖ < R ∧
        matchingPolyOnC (starGraph k) Finset.univ w = 0) ∧
     (∀ m : Nat, 3 ≤ m → ∃ z₁ : ℂ,
        z₁.im ≠ 0 ∧ hardcorePolyOnC (completeBipartiteGraph m) Finset.univ z₁ = 0) ∧
     (let z₁ : ℂ := ((-2 + Real.sqrt 3 : ℝ) : ℂ)
      isingPoly k2Graph 2 z₁ = 0 ∧ ‖z₁‖ < 1) ∧
     (∀ R : ℝ, 0 < R → ∃ (m : Nat) (z : ℂ),
        1 ≤ m ∧ ksatCount (sat3PinchFamily m) = 1 ∧
        ‖z - 1‖ < R ∧ satViolationPolyC (sat3PinchFamily m) z = 0)) ∧
    -- (4) Verified small-instance witnesses across all four modules (`decide` + analytic):
    (matchingCoeffList c4Graph 2 = 2 ∧
     indSetCoeffList (completeBipartiteGraph 3) 3 = 2 ∧
     isingHalfCoeffList k2Graph 1 = 2 ∧
     satViolationCoeffList sat3ComplexPinchCNF 2 = 5 ∧
     treeUniquenessThreshold 3 = 4 ∧
     ksatCount demo3CNF = 12 ∧
     k33MatchingTree.count [] = 6 ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) :=
  ⟨⟨fun {_ _ _} c hc0 k => newtonCoeffsFromPowerSums_newtonPowerSums c hc0 k,
    fun {_ _ _} G hdeg r T hT => bounded_degree_connected_subsets_le G hdeg r T hT,
    fun {_ _ _ _} _ F {_} hε0 hε1 =>
      ⟨detFPTAS_implies_deterministic_approxCounter F hε0 hε1⟩⟩,
   ⟨fun {_ _} hΔ hn G hdeg {_} hz hpos {_} hε0 hε1 =>
      let ⟨m, _, hbd⟩ := heilmann_lieb_barvinok_matching_fptas_bound hΔ hn G hdeg hz hpos hε0 hε1
      ⟨m, hbd⟩,
    fun {_ _} hn G hdeg {_} hl0 hlb {_} hε0 hε1 =>
      let ⟨m, _, hbd⟩ := hardcore_shearer_barvinok_fptas_bound hn G hdeg hl0 hlb hε0 hε1
      ⟨m, hbd⟩,
    fun {_} hn G {_ _} hx0 hx1 hz0 hz1 {_} hε0 hε1 =>
      let ⟨m, _, hbd⟩ := lss_ferro_external_field_fptas_bound hn G hx0 hx1 hz0 hz1 hε0 hε1
      ⟨m, hbd⟩⟩,
   ⟨(starGraph_matching_collapse 1 0).2.2,
    bggs20_kmm_complex_zero.1,
    ⟨ising_k2_antiferro_unit_circle_violation.2.1,
     ising_k2_antiferro_unit_circle_violation.2.2.1⟩,
    sat3PinchFamily_zero_pinch.2⟩,
   ⟨matching_small_graphs_decide.2.1.2.2,
    hardcore_small_graphs_decide.2.2.2.2.2.1,
    ising_k2_k3_lee_yang_decide.1.2.1,
    sat3ComplexPinchCNF_decide.2.2.1,
    treeUniquenessThreshold_three,
    demo3CNF_ksat_count_witness.1,
    k33MatchingTree_verified.1,
    bridge6_natural_proofs_barrier.1.2.2.2⟩⟩

/-! ## Section 3: Bridge 7 & Capstone Atlas (Peano Strictly Isolated) -/

/-- **Bridge 7 (`bridge7_grand_barrier_four_barriers_zerofree`):**
Consistency-conditional bridge strictly isolating
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to this theorem and the final
capstone, uniting `zerofree_phase_transition_unconditional_master` with the full
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` (relativization,
natural proofs, indirect diagonalization, Williams `CAPP`) and
`PNP.SamplingPhaseTransitionJVV86Atlas.sampling_phase_transition_jvv86_atlas`. -/
theorem bridge7_grand_barrier_four_barriers_zerofree
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (A) `GrandBarrierSynthesis` four-barrier synthesis (relativization, natural proofs, diagonalization):
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
     (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
     PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
     (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) ∧
    -- (B) `SamplingPhaseTransitionJVV86Atlas` Peano-conditional capstone + zero-free unconditional core:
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
     (indSetConfigs k33Graph).card = 15 ∧
     treeUniquenessThreshold 4 = 27 / 16 ∧
     matchingCoeffList c4Graph 2 = 2 ∧
     satViolationCoeffList sat3ComplexPinchCNF 2 = 5) :=
  ⟨⟨⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1,
     PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2⟩,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.1.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.2.1.2.2,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.2.2.1⟩,
   ⟨sampling_phase_transition_jvv86_atlas.1.2,
    sampling_phase_transition_jvv86_atlas.2.1.1,
    sampling_phase_transition_jvv86_atlas.1.1.2,
    zerofree_phase_transition_unconditional_master.2.2.2.1,
    zerofree_phase_transition_unconditional_master.2.2.2.2.2.2.1⟩⟩

/-- **Unified Capstone Atlas (`zero_free_partition_and_phase_atlas`):**
Master theorem uniting all four zero-free Taylor-log modules (`BarvinokTaylorLogZeroFreeCore`,
`HeilmannLiebMatchingsAndHardcoreFPTAS`, `LeeYangIsingZeroAccumulationHardness`, and
`ZeroFreePartitionAndPhaseAtlas`) with all seven live cross-module bridges across the repository,
strictly isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to this theorem
and `bridge7_grand_barrier_four_barriers_zerofree`. -/
theorem zero_free_partition_and_phase_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Barvinok Newton–Girard & Patel–Regts bounded-degree `FPTAS` core:
    ((∀ {P : Polynomial ℂ} {R : ℝ} {n : Nat},
        P.eval 0 = 1 → P.natDegree ≤ n → 0 < R → IsZeroFreeOnDisk P R →
        ∀ {z : ℂ}, ‖z‖ < R → ∀ m : Nat,
          ‖rootBranchLog P z - barvinokTaylorLog (fun j => P.coeff j) m z‖ ≤
            (n : ℝ) * (‖z‖ / R) ^ (m + 1) / (((m : ℝ) + 1) * (1 - ‖z‖ / R))) ∧
     (∀ {n Δ k : Nat} (G : SimpleGraphSpec n), HasMaxDeg G Δ → ∀ (r : Fin n)
        (T : Finset (Finset (Fin n))),
        (∀ S ∈ T, S.card = k ∧ r ∈ S ∧ IsConnectedSubset G S) →
        T.card ≤ (Δ + 1) ^ (2 * k))) ∧
    -- (2) Matchings (`Heilmann–Lieb`), Hardcore (`Shearer`/`Sokal`), & Ising (`Lee–Yang`/`LSS`) disks:
    ((∀ {n : Nat} (G : SimpleGraphSpec n) (z : ℂ),
        matchingPolyOnC G Finset.univ z = 0 → z.im = 0 ∧ z.re < 0) ∧
     (∀ {Δ : Nat}, 3 ≤ Δ →
        sokalCardioidBoundary Δ 0 = (treeUniquenessThreshold Δ : ℂ) ∧
        sokalCardioidBoundary Δ Real.pi = -(shearerThreshold Δ : ℂ)) ∧
     (∀ {n : Nat} (G : SimpleGraphSpec n) {x : ℝ}, |x| ≤ 1 →
        (∀ z : ℂ, ‖z‖ < 1 → isingPoly G (x : ℂ) z ≠ 0) ∧
        (∀ z : ℂ, isingPoly G (x : ℂ) z = 0 → ‖z‖ = 1))) ∧
    -- (3) Explicit guardrails (`starGraph` unbounded-`Δ` & `sat3PinchFamily` `O(1 / m)` pinch):
    ((∀ R : ℝ, 0 < R → ∃ (k : Nat) (w : ℂ),
        HasMaxDeg (starGraph k) k ∧ ‖w‖ < R ∧
        matchingPolyOnC (starGraph k) Finset.univ w = 0) ∧
     (∀ R : ℝ, 0 < R → ∃ (m : Nat) (z : ℂ),
        1 ≤ m ∧ ksatCount (sat3PinchFamily m) = 1 ∧
        ‖z - 1‖ < R ∧ satViolationPolyC (sat3PinchFamily m) z = 0)) ∧
    -- (4) Bridges 1–7 live verification (`JVV86`, `MLSI`, `#BIS`, Natural Proofs, & Peano Barriers):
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
     (∀ {n : Nat} (G : SimpleGraphSpec n) (S : Finset (Fin n)),
        IsClique G S ↔ IsIndSet (complGraph G) S) ∧
     (∀ k Δ : Nat, InHWYExponentRegime k Δ → ¬ InKSatLLLHardnessRegime k Δ) ∧
     PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
       (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) :=
  ⟨⟨bridge4_jvv86_count_sample_and_det_fptas.1.2.1,
    zerofree_phase_transition_unconditional_master.1.2.1⟩,
   ⟨bridge3_sly_sun_sampling_atlas_and_phase_atlas.2.1,
    bridge1_spectral_independence_and_cardioid.2.2.1,
    bridge3_sly_sun_sampling_atlas_and_phase_atlas.2.2.2.1⟩,
   ⟨zerofree_phase_transition_unconditional_master.2.2.1.1,
    zerofree_phase_transition_unconditional_master.2.2.1.2.2.2⟩,
   ⟨bridge7_grand_barrier_four_barriers_zerofree.2.1,
    bridge5_bis_independent_set_cnf.2.1,
    bridge3_sly_sun_sampling_atlas_and_phase_atlas.1.2.2.2.2.2,
    bridge7_grand_barrier_four_barriers_zerofree.1.1.1,
    bridge7_grand_barrier_four_barriers_zerofree.1.2.2.1⟩⟩

end PNP.ZeroFreePartitionAndPhaseAtlas
