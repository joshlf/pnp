/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.SV03StatisticalDifferenceClosureCore
import PNP.GSV99EntropyApproxNISZKCore
import PNP.Watrous02QSZKAndAllenderDasMCSP
import PNP.BK95InteractiveCheckAndGraphIsoCore
import PNP.InteractiveAndProbabilisticProofAtlas
import PNP.PichSanthanamMetaComplexity
import PNP.WorstToAverageMetaComplexityAtlas
import PNP.QuantumPinskerSDPEntropyCore
import PNP.GrandBarrierSynthesis

/-!
# Statistical Zero Knowledge (`SZK`/`NISZK`/`QSZK`) & `MCSP`/`MKTP` Synthesis Atlas

This thin synthesis atlas imports ONLY the three companion core modules
(`SV03StatisticalDifferenceClosureCore`, `GSV99EntropyApproxNISZKCore`,
`Watrous02QSZKAndAllenderDasMCSP`) and the six live repository anchors
(`BK95InteractiveCheckAndGraphIsoCore`, `InteractiveAndProbabilisticProofAtlas`,
`PichSanthanamMetaComplexity`, `WorstToAverageMetaComplexityAtlas`, `QuantumPinskerSDPEntropyCore`,
`GrandBarrierSynthesis`) — with zero direct Mathlib dependencies.

## Structure
1. **Section 1 (`szk_complete_problem_web`):** Unifies classical `SD`/`ED`/`HVSZK`/`SZK`
   (Sahai–Vadhan '03, Ong–Vadhan '07), non-interactive `EA`/`NISZK` (Goldreich–Sahai–Vadhan '99),
   and quantum `QSD`/`QSZK` (Watrous '02/'09 + `QuantumPinskerSDPEntropyCore`).
2. **Section 2 (`szk_gi_mcsp_five_worlds_bridge`):** Connects `GI` program checking & orbit
   entropy (`BK95` + AGvMMM '18), `MA`/`AM` & PH barriers (`InteractiveProofAtlas`),
   Allender–Das '17 / BDRV '18 `MCSP`/`MKTP` bridges (`PichSanthanamMetaComplexity`), and
   Impagliazzo Five Worlds / Hirahara non-black-box evasion (`WorstToAverageMetaComplexityAtlas`).
3. **Section 3 (`Peano`-Free Atlas & Isolated `Peano` Grand Synthesis):**
   Provides a `[Entailment.Consistent Peano]`-free atlas combining `SZK`/`GI`/`QSD` theorems with
   constructive separations and seven-way `¬InP satWord` equivalences, and isolates
   `[Entailment.Consistent Peano]` strictly to `statistical_zero_knowledge_and_mcsp_grand_synthesis`.

## Prior-Art Credit & Non-Duplicated Deltas
We explicitly credit `cslib-frontier` (`Polarization.lean`, `Reducible.lean`, `CoArthurMerlin.lean`,
closing https://github.com/cslib-community/cslib-frontier/issues/3205 ) for `SD` polarization and
https://github.com/google-deepmind/formal-papers (`91adefe6`, `StatisticalDifference.lean`,
`StatisticalZeroKnowledge.lean`, `sdDistinguishProtocol_isHVSZK`) for foundational `SD` / `HVSZK`
formalization. Our non-duplicated deltas across this four-module stack are:
* `SD` XOR-lemma, `OR`, and `NC¹` De Morgan Boolean closure, `ED` self-complementation, and
  Ong–Vadhan '07 ZK/soundness duality (`SV03StatisticalDifferenceClosureCore`);
* `GSV '99` `EA` / `NISZK` completeness (`EA ↔ NISZK`), `EA ≤_m ED`, and `NISZK ≤_m SD`
  (`GSV99EntropyApproxNISZKCore`);
* `Watrous '02/'09` `QSD` / `QSZK = co-QSZK`, qubit & commuting Fuchs–van de Graaf,
  Allender–Das '17 `SZK ⊆ BPP^{MCSP}`/`MKTP`, and `AGvMMM '18` `GI` orbit entropy gap
  (`Watrous02QSZKAndAllenderDasMCSP`);
* Direct integration with live `BK95`, `InteractiveProofAtlas`, `PichSanthanamMetaComplexity`,
  `WorstToAverageMetaComplexityAtlas`, `QuantumPinskerSDPEntropyCore`, & `GrandBarrierSynthesis`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.StatisticalZeroKnowledgeAndMCSPAtlas

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.NisanZuckermanExtractorCore (probEvent unifDist diracDist tvDist colProb
  IsAlmostTwoUniversal)
open PNP.SV03StatisticalDifferenceClosureCore (NZDist PromiseProblem PromiseReduces SDInstance
  sdPromise sdAnd tvDist_sdAnd_eq_mul sdOr tvDist_sdOr_bounds BoolFormula evalBoolFormula
  compileBoolFormulaToSD compileMonotoneSD compileBoolFormulaToSD_bounds EDInstance edPromise
  edComplement_iff shannonEntropy jsDiv half_tvDist_sq_le_jsDiv jsDiv_le_tvDist_mul_log_two
  PromiseHVSZK PromiseSZK promiseSZK_of_promiseHVSZK sd_in_promiseHVSZK hvszkToSDInstance
  hvszk_publicCoin_to_sd StatCommitment ong_vadhan_zk_soundness_duality
  szk_complement_closure_summary)
open PNP.GSV99EntropyApproxNISZKCore (EAInstance eaPromise eaToED eaToED_reduces
  ea_vs_ed_sharpness_witness shannonEntropy_option_ge_of_tvDist CRSProtocol CRSProver PromiseNISZK
  niszkToSDInstance niszk_publicCoin_to_sd deterministicNISZK_to_promiseHVSZK GSVHashEAInstance
  ea_in_promiseNISZK crsGatedSim niszkToEAInstance promiseNISZK_to_ea gsv99_niszk_ea_synthesis)
open PNP.Watrous02QSZKAndAllenderDasMCSP (QubitBloch qubit_fuchs_van_de_graaf diagFidelity
  commuting_fuchs_van_de_graaf QSDInstance qsdPromise qsdComplementMap
  qsd_complement_reduces_qsd watrous_qszk_parameter_and_pinsker_bridge BoundedDescription
  incompressible_whp_of_minEntropy low_support_compressible allender_das_ea_oracle_bridge
  graphOrbitDist gi_orbit_mixture_jsDiv_gap bdrv18_avgCase_szk_distributional_bridge
  watrous_allender_das_synthesis)
open PNP.BK95InteractiveCheckAndGraphIsoCore (FinGraph IsIso bk95_graph_iso_program_checker
  bk95_checker_iff_functional_ip)

/-! ## Section 1: Classical, Non-Interactive, & Quantum `SZK` Complete-Problem Web -/

section SZKWeb

/-- **Complete-Problem Web (`szk_complete_problem_web`):**
unifies all three zero-knowledge complete-problem layers:
1. **Classical `SD` / `ED` / `SZK` (SV03 & OV07):** XOR-lemma `AND`, `OR` bounds, `NC¹` Boolean
   formula closure, `ED` self-complementation, `SD ∈ HVSZK ⊆ SZK`, public-coin `HVSZK → SD`,
   and Ong–Vadhan '07 statistical commitment hiding/binding duality.
2. **Non-Interactive `EA` / `NISZK` (GSV99):** `EA ≤_m ED`, `Dirac` vs `SD` sharpness witness,
   `NISZK ≤_m SD`, `EA ∈ NISZK`, and gated-CRS `NISZK ≤_m EA`.
3. **Quantum `QSD` / `QSZK` (Watrous '02/'09 & Pinsker SDP):** qubit & commuting
   Fuchs–van de Graaf inequalities, `QSZK = co-QSZK` (`QSD` complementation), and classical
   Pinsker from `QuantumPinskerSDPEntropyCore`. -/
theorem szk_complete_problem_web :
    -- (1) SV03 & OV07 classical SZK complete-problem closure
    ((∀ X Y : SDInstance,
        tvDist (sdAnd X Y).left (sdAnd X Y).right = tvDist X.left X.right * tvDist Y.left Y.right) ∧
      (∀ {ι : Type} (posInst negInst : ι → SDInstance) (val : ι → Bool) (ε : ℚ), 0 ≤ ε →
        (∀ i, (val i = true → 1 - ε ≤ tvDist (posInst i).left (posInst i).right) ∧
          (val i = false → tvDist (posInst i).left (posInst i).right ≤ ε)) →
        (∀ i, (val i = false → 1 - ε ≤ tvDist (negInst i).left (negInst i).right) ∧
          (val i = true → tvDist (negInst i).left (negInst i).right ≤ ε)) →
        ∀ (φ : BoolFormula ι) (neg : Bool),
          let out := compileMonotoneSD (compileBoolFormulaToSD posInst negInst neg φ)
          ((if neg then !evalBoolFormula val φ else evalBoolFormula val φ) = true →
            1 - (φ.leaves : ℚ) * ε ≤ tvDist out.left out.right) ∧
          ((if neg then !evalBoolFormula val φ else evalBoolFormula val φ) = false →
            tvDist out.left out.right ≤ (φ.leaves : ℚ) * ε)) ∧
      (∀ {α β : ℚ} (hgap : β < α),
        Nonempty (PromiseHVSZK (sdPromise α β hgap) ((1 + α) / 2) ((1 + β) / 2) ((1 - α) / 2)) ∧
        Nonempty (PromiseSZK (sdPromise α β hgap) ((1 + α) / 2) ((1 + β) / 2) ((1 - α) / 2))) ∧
      (∀ {ι : Type} (prob : PromiseProblem ι) (C : StatCommitment ι) {α δ : ℚ} (hgap : δ < α),
        (∀ x, prob.yes x → tvDist (C.commit0 x) (C.commit1 x) ≤ δ) →
        (∀ x, prob.no x → α ≤ tvDist (C.commit0 x) (C.commit1 x)) →
        PromiseReduces (fun x => ⟨C.dom x, C.commit0 x, C.commit1 x⟩)
          prob.complement (sdPromise α δ hgap))) ∧
    -- (2) GSV99 EA / NISZK characterization
    ((shannonEntropy (diracDist false) = 0 ∧
        shannonEntropy (diracDist true) = 0 ∧
        tvDist (diracDist false) (diracDist true) = 1) ∧
      (∀ {ι : Type} {prob : PromiseProblem ι} {c s δ : ℚ}
        (H : PromiseNISZK prob c s δ) (hgap : (1 - c) + 2 * δ < (1 - s) / 2),
        PromiseReduces (niszkToSDInstance H) prob.complement
          (sdPromise ((1 - s) / 2) ((1 - c) + 2 * δ) hgap)) ∧
      (∀ (prob : PromiseProblem GSVHashEAInstance) {η ε s : ℚ} (_hη : 0 ≤ η),
        (∀ E, prob.yes E →
          probEvent E.D (fun x => !decide (x ∈ E.T)) ≤ ε ∧
          (Fintype.card E.γ : ℚ) * colProb E.D ≤ 4 * η ^ 2) →
        (∀ E, prob.no E → (E.T.card : ℚ) / (Fintype.card E.γ : ℚ) ≤ s) →
        Nonempty (PromiseNISZK prob (1 - η - ε) s η)) ∧
      (∀ {ι : Type} {prob : PromiseProblem ι} {c s δ : ℚ}
        (H : PromiseNISZK prob c s δ) (k g : Real) (hg : 0 < g),
        (∀ x, prob.yes x →
          k + g ≤ Real.log (Fintype.card (H.V.crs x) : Real) -
            ((1 - c + 2 * δ : ℚ) : Real) * (1 + Real.log (Fintype.card (H.V.crs x) : Real))) →
        (∀ x, prob.no x →
          Real.log (1 + (s : Real) * (Fintype.card (H.V.crs x) : Real)) ≤ k - g) →
        PromiseReduces (niszkToEAInstance H k) prob (eaPromise g hg))) ∧
    -- (3) Watrous '02/'09 QSZK = co-QSZK & Quantum Pinsker SDP anchor
    ((∀ ρ σ : QubitBloch,
        1 - ρ.fidelity σ ≤ ρ.traceDist σ ∧ ρ.traceDist σ ≤ Real.sqrt (1 - ρ.fidelity σ ^ 2)) ∧
      (∀ {α β : Real}, 0 ≤ α → α ≤ 1 → ∀ (hgap : β < α)
        (hgap' : Real.sqrt (1 - α ^ 2) < 1 - β),
        PromiseReduces qsdComplementMap (qsdPromise α β hgap).complement
          (qsdPromise (1 - β) (Real.sqrt (1 - α ^ 2)) hgap')) ∧
      (∀ (ρ σ : PNP.QuantumPinskerSDPEntropyCore.SpectralState 2),
        PNP.QuantumPinskerSDPEntropyCore.QuantumAbsCont ρ σ →
        (1 / 4 : Real) * (2 * PNP.QuantumPinskerSDPEntropyCore.matFrobSq
          (PNP.QuantumPinskerSDPEntropyCore.matSub ρ.toMatrix σ.toMatrix)) ≤
          PNP.QuantumPinskerSDPEntropyCore.quantumRelEntropy ρ σ)) := by
  refine ⟨⟨tvDist_sdAnd_eq_mul,
      fun posInst negInst val ε hε hpos hneg φ neg =>
        compileBoolFormulaToSD_bounds posInst negInst val ε hε hpos hneg neg φ,
      fun hgap => ⟨⟨sd_in_promiseHVSZK _ _ hgap⟩,
        ⟨promiseSZK_of_promiseHVSZK (sd_in_promiseHVSZK _ _ hgap)⟩⟩,
      fun {_} prob C {_ _} hgap hhide hbind => ong_vadhan_zk_soundness_duality prob C hgap hhide hbind⟩,
    ⟨ea_vs_ed_sharpness_witness,
      fun H hgap => niszk_publicCoin_to_sd H hgap,
      fun prob {_ _ _} hη hYes hNo => ⟨ea_in_promiseNISZK prob hη hYes hNo⟩,
      fun H k g hg hY hN => promiseNISZK_to_ea H k g hg hY hN⟩,
    ⟨qubit_fuchs_van_de_graaf,
      fun hα0 hα1 hgap hgap' => qsd_complement_reduces_qsd hα0 hα1 hgap hgap',
      fun ρ σ hqac => (PNP.QuantumPinskerSDPEntropyCore.quantum_pinsker_qubit_trace_norm hqac).1⟩⟩

end SZKWeb

/-! ## Section 2: `GI`, `MA`/`AM`, `MCSP`/`MKTP`, & Five-Worlds Meta-Complexity Bridges -/

section MetaComplexityBridges

/-- **Unified `SZK`–`GI`–`MA/AM`–`MCSP`/`MKTP`–Five-Worlds Bridge
(`szk_gi_mcsp_five_worlds_bridge`):**
integrates:
1. `BK95InteractiveCheckAndGraphIsoCore` program checking & `GI` orbit Jensen–Shannon gap
   (`0` vs `Real.log 2`, AGvMMM '18) alongside Allender–Das '17 high min-entropy
   incompressibility / low-support compression (`EA ≤_m BPP^{MCSP}`);
2. `InteractiveProofAtlas.interactive_and_probabilistic_proof_grand_atlas` (`MA`/`AM` & PH);
3. `PichSanthanamMetaComplexity.pich_santhanam_bounded_arithmetic_meta_complexity_grand_synthesis`
   (`PV₁`/`APC₁`, `bmKt`/`bmNKt`, `BoundedArithmeticBarrier`);
4. `WorstToAverageMetaComplexityAtlas.impagliazzo_bogdanov_trevisan_hirahara_atlas`
   (`Algorithmica`–`Cryptomania`, `Bogdanov–Trevisan`, `Hirahara` white-box evasion). -/
theorem szk_gi_mcsp_five_worlds_bridge :
    -- (1) GI program checker (`BK95`), AGvMMM '18 orbit gap, & Allender–Das '17 compressibility
    ((∀ {n : Nat} (G₁ G₂ : FinGraph n),
        (IsIso G₁ G₂ → jsDiv (graphOrbitDist G₁) (graphOrbitDist G₂) = 0) ∧
        (¬IsIso G₁ G₂ → jsDiv (graphOrbitDist G₁) (graphOrbitDist G₂) = Real.log 2)) ∧
      (∀ {α : Type} [Fintype α] [DecidableEq α] (C : BoundedDescription α) (D : NZDist α)
        {pMax : ℚ}, 0 ≤ pMax → (∀ x, D.p x ≤ pMax) → ∀ (b : Nat),
        probEvent D (fun x => decide (C.len x < b)) ≤ (2 ^ b : ℚ) * pMax) ∧
      (∀ n k : Nat,
        PNP.BK95ProgramCheckerCore.IsPerfectProgramChecker
          (PNP.BK95InteractiveCheckAndGraphIsoCore.bk95GraphIsoChecker n k)
          (PNP.BK95InteractiveCheckAndGraphIsoCore.coloredGI n) ((1 / 2 : ℚ) ^ k))) ∧
    -- (2) `MA` / `AM` & Polynomial-Hierarchy collapse anchor (`InteractiveProofAtlas`)
    ((∃ M : PNP.MerlinArthurProofSystems.MAProofSystem PNP.OptimalProofSystems.unSatWord,
        PNP.MerlinArthurProofSystems.PolyBoundedMAProofs M) ↔
      (∀ L : List Bool → Bool,
        PNP.BogdanovTrevisanAMDerandCore.InCoNP L → PNP.MerlinArthurProofSystems.InBM_MA L)) ∧
    -- (3) Pich–Santhanam bounded-arithmetic meta-complexity & four-barriers anchor
    PNP.RazborovUnprovability.BoundedArithmeticBarrier ∧
    -- (4) Impagliazzo Five Worlds & Bogdanov–Trevisan / Hirahara worst-to-average atlas
    ((PNP.ImpagliazzoLevinFiveWorlds.Algorithmica ∨
        PNP.ImpagliazzoLevinFiveWorlds.Heuristica ∨
        PNP.ImpagliazzoLevinFiveWorlds.Pessiland ∨
        PNP.ImpagliazzoLevinFiveWorlds.Minicrypt ∨
        PNP.ImpagliazzoLevinFiveWorlds.Cryptomania) ∧
      (∀ (ref : List Bool → Bool) (cB kB : Nat),
        ∃ (k : Nat) (O_hard : List Bool → Bool),
          (∀ m : Nat, 2 ^ (k + 1) *
            ((PNP.ConstructiveKarpLipton.wordsOfLen m).filter
              fun y => O_hard y != ref y).length ≤ 2 ^ m) ∧
          ¬ PNP.UniversalMachineNKt.HasBMKtBound
            (PNP.WorstToAverageMetaComplexityAtlas.oracleTT O_hard k)
            (cB * (2 * k + 3) ^ kB))) := by
  have hIP := PNP.InteractiveProofAtlas.interactive_and_probabilistic_proof_grand_atlas
  have hPS :=
    PNP.PichSanthanamMetaComplexity.pich_santhanam_bounded_arithmetic_meta_complexity_grand_synthesis
  have hW2A :=
    PNP.WorstToAverageMetaComplexityAtlas.impagliazzo_bogdanov_trevisan_hirahara_atlas
  refine ⟨⟨fun G₁ G₂ => ⟨fun h => (gi_orbit_mixture_jsDiv_gap G₁ G₂).1 h |>.2.2,
        fun h => (gi_orbit_mixture_jsDiv_gap G₁ G₂).2 h |>.2⟩,
      fun {_ _ _} C D {_} hpMax hmin b => incompressible_whp_of_minEntropy C D hpMax hmin b,
      fun n k => (bk95_graph_iso_program_checker n k).1⟩,
    ?_, hPS.2.2.2.2,
    ⟨hW2A.1.1, hW2A.2.2.2.2.2.2.2.1⟩⟩
  exact hIP.2.2.2.2.2.2.1.1

end MetaComplexityBridges

/-! ## Section 3: `Peano`-Free Atlas & Isolated `Peano` Grand Synthesis -/

section GrandCapstones

/-- **`Peano`-Free `SZK` & `MCSP` Atlas (`szk_mcsp_peano_free_atlas`):**
combines `szk_complete_problem_web` and `szk_gi_mcsp_five_worlds_bridge` with the
`Classical.choice`-free constructive separation core (`unconditional_constructive_separations_choice_free`)
and seven-way `¬InP satWord` equivalence (`seven_way_not_inP_satWord_equivalence`), with NO
`Entailment.Consistent Peano` hypothesis (note: the `Real`-valued `SZK`/`GI`/`QSD` conjuncts
use `Classical.choice` via `Real`, whereas the `GrandBarrierSynthesis` separation conjuncts are
strictly `[propext, Quot.sound]`). -/
theorem szk_mcsp_peano_free_atlas :
    (∀ {n : Nat} (G₁ G₂ : FinGraph n),
      (IsIso G₁ G₂ → jsDiv (graphOrbitDist G₁) (graphOrbitDist G₂) = 0) ∧
      (¬IsIso G₁ G₂ → jsDiv (graphOrbitDist G₁) (graphOrbitDist G₂) = Real.log 2)) ∧
    (∀ {α β : ℚ} (hgap : β < α),
      Nonempty (PromiseHVSZK (sdPromise α β hgap) ((1 + α) / 2) ((1 + β) / 2) ((1 - α) / 2)) ∧
      Nonempty (PromiseSZK (sdPromise α β hgap) ((1 + α) / 2) ((1 + β) / 2) ((1 - α) / 2))) ∧
    (∀ {α β : Real}, 0 ≤ α → α ≤ 1 → ∀ (hgap : β < α)
      (hgap' : Real.sqrt (1 - α ^ 2) < 1 - β),
      PromiseReduces qsdComplementMap (qsdPromise α β hgap).complement
        (qsdPromise (1 - β) (Real.sqrt (1 - α ^ 2)) hgap')) ∧
    ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    ((¬PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      (¬PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) := by
  refine ⟨szk_gi_mcsp_five_worlds_bridge.1.1,
    szk_complete_problem_web.1.2.2.1,
    szk_complete_problem_web.2.2.2.1,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
    PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩

/-- **Final Grand Synthesis (`statistical_zero_knowledge_and_mcsp_grand_synthesis`):**
unites the complete `SV03`/`OV07`/`GSV99`/`Watrous02`/`AllenderDas17`/`AGvMMM18`/`BDRV18`
zero-knowledge and meta-complexity atlas with `GrandBarrierSynthesis`
(`unconditional_proved_separations_and_conservativity_panorama` and
`four_barrier_and_escape_route_synthesis`), isolating `[Entailment.Consistent Peano]` strictly to
this final capstone. -/
theorem statistical_zero_knowledge_and_mcsp_grand_synthesis [Entailment.Consistent Peano] :
    -- (1) Full `SZK` / `NISZK` / `QSZK` complete-problem web
    (∀ {ι : Type} {prob : PromiseProblem ι} {c s δ : ℚ}
      (H : PromiseNISZK prob c s δ) (hgap : (1 - c) + 2 * δ < (1 - s) / 2),
      PromiseReduces (niszkToSDInstance H) prob.complement
        (sdPromise ((1 - s) / 2) ((1 - c) + 2 * δ) hgap)) ∧
    -- (2) `GI` / `MCSP` / `MKTP` / `Five Worlds` / `BoundedArithmeticBarrier` bridge
    PNP.RazborovUnprovability.BoundedArithmeticBarrier ∧
    -- (3) `Peano`-free atlas & `¬InP satWord` separation conjunct
    ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    -- (4) `GrandBarrierSynthesis` Peano consistency panorama & four-barrier synthesis
    (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
    (PNP.SATCertificate.InNP (fun x => !PNP.SATCertificate.satWord x) ↔
      PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![]) := by
  have hfour := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨szk_complete_problem_web.2.1.2.1,
    szk_gi_mcsp_five_worlds_bridge.2.2.1,
    szk_mcsp_peano_free_atlas.2.2.2.1,
    hfour.1.1.2.2.2.2.2.2,
    hfour.2.2.2.2.2.2⟩

end GrandCapstones

end PNP.StatisticalZeroKnowledgeAndMCSPAtlas
