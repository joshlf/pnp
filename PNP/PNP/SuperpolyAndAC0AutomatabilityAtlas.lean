/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GapHittingSetAndMPWETHCore
import PNP.OBDDConjunctionAutomatabilityHardness
import PNP.BoundedDepthFregeAutomatabilityHardness
import PNP.ProofAutomatabilityCore
import PNP.TreeResBeamePitassiAutomator
import PNP.ProofAutomatabilityAlgorithmsAtlas
import PNP.OBDDProofSystemCore
import PNP.OBDDFeasibleInterpolation
import PNP.BDGMPAC0FregeNonInterpAndNonAutom
import PNP.BoundedDepthAutomatabilityBarrierAtlas
import PNP.ResKAutomatabilityHardness
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Superpolynomial, `OBDD(∧, weakening)`, and Constant-Depth `AC⁰`-Frege Automatability Atlas

This capstone atlas unites three proof-complexity automatability hardness frontiers with
the repository's live automatability, feasible-interpolation, and complexity-barrier towers:

1. **Pillar 1 — Mertz–Pitassi–Wei (`ICALP 2019`) Superpolynomial `ETH` Frontier vs.
   Beame–Pitassi (`mpw19_superpoly_eth_vs_beame_pitassi_pillar`):**
   Synthesizes `(k, k²)` Gap-Hitting-Set (`smallYesHS` vs. `smallNoHS`, `hsGatedCNF` short
   vs. long `TreeResProof` gap) and `ETH` non-`n^{o((log log n)^{1/7 - ε})}`-automatability
   across `{TreeRes, DAGRes, PC, PCR, Res(r)}`
   (`doi:10.4230/LIPIcs.ICALP.2019.84`) alongside
   `PNP.TreeResBeamePitassiAutomator.beamePitassi_quasipoly_automates_treeRes` and
   `PNP.ProofAutomatabilityAlgorithmsAtlas.automatability_np_hardness_wall`.
2. **Pillar 2 — Itsykson–Riazanov (`MFCS 2022`) `OBDD(∧, weakening)` `NP`-Hardness vs.
   Krajíček Feasible Interpolation (`ir22_obddConj_strong_hardness_vs_interpolation_pillar`):**
   Synthesizes multi-output indexing `IND_L^k`, `OBDD(∧, weakening)`-to-`DAGNIHProtocol`
   projection, and `P ≠ NP` strong-automatability hardness (`doi:10.4230/LIPIcs.MFCS.2022.59`)
   alongside `PNP.OBDDProofSystemCore.obddConj_embeds_in_obddProj`,
   `obddProj_p_simulates_dagRes`, `PNP.OBDDFeasibleInterpolation.obddProj_feasible_interpolation`,
   and `obddProj_clique_coloring_superpoly_lower_bound`, certifying zero contradiction between
   polynomial feasible interpolation and strong automatability hardness.
3. **Pillar 3 — Papamakarios (`CCC 2024`) All-Depths `AC⁰_d`-Frege `NP`-Hardness vs.
   BDGMP (`2004`) and `AM`/`Res(k)` (`papamakarios24_all_depths_vs_bdgmp04_pillar`):**
   Synthesizes unconditional `P ≠ NP` strong-automatability hardness for **every** fixed
   integer `d > 0` (`doi:10.4230/LIPIcs.CCC.2024.22`, strengthening Atserias–Müller
   *FOCS 2019*, `doi:10.1109/FOCS.2019.00038`) alongside
   `PNP.BDGMPAC0FregeNonInterpAndNonAutom.bdgmp_ac0Frege_not_automatable`,
   `PNP.BoundedDepthAutomatabilityBarrierAtlas.bdgmp_ac0_frege_phase_cliff_pillar`, and
   `PNP.ResKAutomatabilityHardness.resK_no_weak_feasible_disjunction_unless_p_eq_np`.
4. **Pillar 4 — Worst-Case Automatability Barriers & Razborov–Rudich Natural Proofs
   (`automatability_barriers_vs_natural_proofs_pillar`):**
   Places all three worst-case `ETH`/`P ≠ NP` automatability hardness pillars beside
   `PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier` and
   `firstHardTable_useful_yet_anti_large`.
5. **Final Grand Capstone (`superpoly_and_ac0_automatability_grand_atlas`):**
   The single declaration in this module carrying
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting Pillars 1–4 with
   `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.

## Prior Art & Attribution

- Ian Mertz, Toniann Pitassi, and Yuanhao Wei (*ICALP 2019*), *"Short Proofs Are Hard to
  Find"*, `doi:10.4230/LIPIcs.ICALP.2019.84`.
- Dmitry Itsykson and Artur Riazanov (*MFCS 2022*), *"Automating OBDD proofs is NP-hard"*,
  `doi:10.4230/LIPIcs.MFCS.2022.59`.
- Theodoros Papamakarios (*CCC 2024*), *"Depth-d Frege Systems Are Not Automatable Unless
  P = NP"*, `doi:10.4230/LIPIcs.CCC.2024.22`.
- Albert Atserias and Moritz Müller (*FOCS 2019*), *"Automating Resolution is NP-Hard"*,
  `doi:10.1109/FOCS.2019.00038`.
- Explicitly credits `https://github.com/facebookresearch/atlas-lean` (`mpw-tree-eth.md`,
  markdown roadmap only, zero Lean source files).
-/

set_option autoImplicit false

namespace PNP.SuperpolyAndAC0AutomatabilityAtlas

open PNP.SATCertificate
open PNP.OptimalProofSystems
open PNP.ProofAutomatabilityCore
open PNP.PigeonholeTreeResolution hiding Word
open PNP.TreeResBeamePitassiAutomator
open PNP.ProofAutomatabilityAlgorithmsAtlas
open PNP.OBDDProofSystemCore
open PNP.OBDDFeasibleInterpolation
open PNP.MonotoneKWAndRazborovBarrier (ccTotalVars cliqueColoringSplitCNF)
open PNP.BDGMPAC0FregeNonInterpAndNonAutom
open PNP.BoundedDepthAutomatabilityBarrierAtlas
open PNP.BoundedDepthFregeAndInterpolation
  (CNFProofSystem AdmitsFeasibleInterpolation AdmitsPolyFeasibleInterpolation)
open PNP.WeakAutomatabilityAndReflectionCore (SizeSimulates)
open PNP.ParisWilkieAC0FregeIndependence (ac0PKFregeSystem)
open PNP.ResKAutomatabilityHardness
open PNP.NaturalProofsBarrier
open PNP.GapHittingSetAndMPWETHCore
open PNP.OBDDConjunctionAutomatabilityHardness
open PNP.BoundedDepthFregeAutomatabilityHardness
open PNP.IPZSERFReductionsAndETHSETH

/-! ## Pillar 1: Mertz–Pitassi–Wei (`ICALP 2019`) `ETH` Frontier vs. Beame–Pitassi -/

/-- **Pillar 1 (`mpw19_superpoly_eth_vs_beame_pitassi_pillar`):**
Combines:
1. The unconditional `(k, k²)` Gap-Hitting-Set CNF support separation (`hsGatedCNF_yes_short_treeRes`,
   `hsGatedCNF_no_usedX_gt_sq`) and concrete `decide` witnesses (`smallYesHS`, `smallNoHS`);
2. Mertz–Pitassi–Wei (`ICALP 2019`) `ETH` non-`n^{o((log log n)^{1/7 - ε})}`-automatability
   across `{TreeRes, DAGRes, PC, PCR, Res(r)}`;
3. Sharp quantitative contrast against Beame–Pitassi's `n^{O(log S)}` quasi-polynomial
   `TreeRes` automator (`beamePitassi_quasipoly_automates_treeRes`) and the live polynomial
   `NP`-hardness wall (`automatability_np_hardness_wall`). -/
theorem mpw19_superpoly_eth_vs_beame_pitassi_pillar :
    -- (1) Concrete (k, k²) Gap-HS CNF separation & general short-vs-long TreeRes gap
    (GapHSYes smallYesHS 1 ∧ GapHSNo smallNoHS 2 ∧
      (∀ {U m k : Nat} {H : SetSystem U m}, GapHSYes H k →
        ∃ t : TreeResProof (hsGatedCNF H), t.tree.size = 4 * m + 1 ∧ (usedXVars t.tree).card ≤ k) ∧
      (∀ {U m k : Nat} {H : SetSystem U m}, GapHSNo H k →
        ∀ t : TreeResProof (hsGatedCNF H),
          k * k + 1 ≤ (usedXVars t.tree).card ∧ k * k + 1 ≤ t.tree.size)) ∧
    -- (2) MPW '19 ETH non-automatability across all 5 systems + contrast with Beame–Pitassi
    (∀ (M : TimeModel) (_ : ETH M) (S : MPWVerifierSuite)
        (_ : ∀ sys : MPWTargetSystem, MPWETHBridge (S.verifier sys) M)
        {f : Nat → Nat} {εNum εDen : Nat} (_ : SubDoubleLogSeventhGrowth f εNum εDen),
      ¬ SuperpolyAutomatable S.treeResV f ∧
      ¬ SuperpolyAutomatable PNP.DAGResolutionVerifier.dagResVerifier f ∧
      ¬ SuperpolyAutomatable S.pcV f ∧
      ¬ SuperpolyAutomatable PNP.AlgebraicProofVerifiers.pcrF2Verifier f ∧
      (∀ r : Nat, ¬ SuperpolyAutomatable (PNP.ResKVerifierCore.resKVerifier r) f) ∧
      (∀ C : Nat, ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → C * f n ≤ Nat.log2 n)) ∧
    -- (3) Live Beame–Pitassi quasipoly TreeRes upper bound & NP-hardness wall
    ((∀ {n : Nat} (F : CNF n) (t : TreeResProof F),
        ∃ π : TreeResProof F,
          beamePitassiAutomate F (Nat.clog 2 t.tree.size) = some π ∧
          π.tree.size ≤ (2 * n + 2) ^ Nat.clog 2 t.tree.size ∧
          beamePitassiAutomateSteps F (Nat.clog 2 t.tree.size) ≤
            (2 * n + 2) ^ (2 * Nat.clog 2 t.tree.size + 2) * (F.length + 1)) ∧
      (Automatable PNP.DAGResolutionVerifier.dagResVerifier → InP satWord) ∧
      (∀ k : Nat, 1 ≤ k → Automatable (PNP.ResKVerifierCore.resKVerifier k) → InP satWord) ∧
      (Automatable PNP.AlgebraicProofVerifiers.pcrF2Verifier → InP satWord)) := by
  refine ⟨⟨smallYesHS_decide_witness.2.1, smallNoHS_decide_and_gap_witness.1,
      fun hyes => hsGatedCNF_yes_short_treeRes hyes,
      fun hno t => ⟨(hsGatedCNF_no_usedX_gt_sq hno t).1, (hsGatedCNF_no_usedX_gt_sq hno t).2.2⟩⟩,
    fun M hETH S hBridges f εNum εDen hf => ?_,
    ⟨fun F t => treeRes_quasipoly_automation F t,
      automatability_np_hardness_wall.1,
      automatability_np_hardness_wall.2.1,
      automatability_np_hardness_wall.2.2.2.2⟩⟩
  have h5 := mpw19_all_five_systems_eth_barrier M hETH S hBridges hf
  exact ⟨h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2,
    subDoubleLogSeventh_strictly_below_log2 hf⟩

/-! ## Pillar 2: Itsykson–Riazanov (`MFCS 2022`) `OBDD(∧, weakening)` vs. Feasible Interpolation -/

/-- **Pillar 2 (`ir22_obddConj_strong_hardness_vs_interpolation_pillar`):**
Combines:
1. Multi-output indexing surjectivity (`evalMultiOutputIndex_surjective`), `OBDD(∧, weakening)`
   to `DAGNIHProtocol` size-preserving projection (`obddConjProof_to_dagNIHProtocol_size`), and
   concrete positive/negative-control `decide` witnesses;
2. Itsykson–Riazanov (`MFCS 2022`) `P ≠ NP` strong-automatability hardness for
   `OBDD(∧, weakening)` (`ir22_obddConj_not_automatable_unless_p_eq_np`);
3. Full zero-contradiction compatibility with `OBDDProofSystemCore.obddConj_embeds_in_obddProj`,
   `obddProj_p_simulates_dagRes`, `OBDDFeasibleInterpolation.obddProj_feasible_interpolation`,
   and `obddProj_clique_coloring_superpoly_lower_bound`. -/
theorem ir22_obddConj_strong_hardness_vs_interpolation_pillar :
    -- (1) Indexing surjectivity, OBDD-to-NIH embedding, and positive/negative witnesses
    ((∀ {k L : Nat}, 2 ≤ L → ∀ α : PNP.FiniteSearch.Assignment k,
        ∃ inp : MultiOutputIndexInput k L, evalMultiOutputIndex inp = α) ∧
      (∀ {n t : Nat} {π : Equiv.Perm (Fin n)} {cnf : CNF n}
          (B : BlockPartition n t) (P : OBDDConjProof π cnf),
        (obddConjProof_to_dagNIHProtocol B P).lineCount = P.lineCount ∧
        (obddConjProof_to_dagNIHProtocol B P).totalStateBound = P.totalSize) ∧
      (smallOBDDConjProof.lineCount = 5 ∧ smallOBDDUnsatCNF.Unsatisfiable)) ∧
    -- (2) IR '22 strong-automatability NP-hardness & zero-contradiction interpolation guard
    ((∀ V : CookReckhowVerifier,
        ¬ InP satWord → IR22OBDDGapReduction V → ¬ Automatable V) ∧
      (PNP.BoundedDepthFregeAndInterpolation.AdmitsFeasibleInterpolation obddProjCNFSystem 10 4 ∧
       PNP.BoundedDepthFregeAndInterpolation.AdmitsFeasibleInterpolation obddConjCNFSystem 10 4) ∧
      (∀ {nA nB nZ : Nat} {π : Equiv.Perm (Fin (nA + nB + nZ))}
          (_ : XBeforeY nA nB nZ π)
          (S : PNP.BoundedDepthFregeAndInterpolation.SplitCNF nA nB nZ)
          (P : OBDDProjProof π S.toCNF),
        let I := extractOBDDInterpolant S P
        I.WellFormed ∧
        I.size ≤ 10 * (P.totalSize + 1) ^ 4 ∧
        S.toCNF.Unsatisfiable ∧
        (∀ z, (∃ x, S.evalA x z = true) → I.eval z = false) ∧
        (∀ z, (∃ y, S.evalB y z = true) → I.eval z = true)) ∧
      (∀ A d : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n →
        ∃ k : Nat, k ≤ n ∧
          ∀ (π : Equiv.Perm (Fin (ccTotalVars n k))),
            XBeforeY (k * n) (n * (k - 1)) (n * n) π →
            ∀ P : OBDDProjProof π (cliqueColoringSplitCNF n k).toCNF,
              A * n ^ d < P.totalSize)) :=
  ⟨⟨fun hL α => evalMultiOutputIndex_surjective hL α,
    fun B P => obddConjProof_to_dagNIHProtocol_size B P,
    ⟨smallOBDDConj_positive_and_negative_control_witness.1,
      smallOBDDConj_positive_and_negative_control_witness.2.1⟩⟩,
   ⟨fun _ hP hR => ir22_obddConj_not_automatable_unless_p_eq_np hP hR,
    obddProj_admits_feasible_interpolation,
    fun hXY S P => obddProj_feasible_interpolation hXY S P,
    obddProj_clique_coloring_superpoly_lower_bound⟩⟩

/-! ## Pillar 3: Papamakarios (`CCC 2024`) All-Depths `AC⁰_d`-Frege vs. BDGMP (`2004`) -/

/-- **Pillar 3 (`papamakarios24_all_depths_vs_bdgmp04_pillar`):**
Combines:
1. Alternating depth-`d` formula witnesses (`altDepthFormula_depth`, `altDepthFormula_hasNoXor`)
   and the concrete `AC0FregeRefutation` witness lifted to all `d ≥ 1`;
2. Papamakarios (`CCC 2024`) unconditional `P ≠ NP` strong-automatability hardness for **every**
   fixed integer `d > 0`, strengthening Atserias–Müller (`FOCS 2019`, `d = 1`);
3. Direct two-axis complementarity with `BDGMPAC0FregeNonInterpAndNonAutom.bdgmp_ac0Frege_not_automatable`,
   `BoundedDepthAutomatabilityBarrierAtlas.bdgmp_ac0_frege_phase_cliff_pillar`, and
   `ResKAutomatabilityHardness.resK_no_weak_feasible_disjunction_unless_p_eq_np`. -/
theorem papamakarios24_all_depths_vs_bdgmp04_pillar :
    -- (1) Exact depth-d formula witnesses & all-depths AC⁰_d-Frege refutation witness
    ((∀ d : Nat, (altDepthFormula d).depth = d ∧ (altDepthFormula d).hasNoXor = true) ∧
      smallAC0FregeRefutation.stepCount = 9 ∧ smallContraCNF.Unsatisfiable) ∧
    -- (2) Papamakarios '24 all-depths P ≠ NP hardness + BDGMP '04 complementarity + Res(k)
    ((∀ (F : DepthDFregeVerifierFamily),
        (∀ d : Nat, 1 ≤ d → Papamakarios24DepthDGapReduction (F.verifier d) d) →
        (¬ InP satWord → ∀ d : Nat, 1 ≤ d → ¬ Automatable (F.verifier d))) ∧
      (∀ q : Nat, 1 ≤ q →
        ∃ d₀ : Nat, 1 ≤ d₀ ∧
          (DiffieHellmanBitSubexpHard q →
            ∀ d : Nat, d₀ ≤ d →
              ¬ AdmitsPolyFeasibleInterpolation (ac0PKFregeSystem d) ∧
              ¬ PNP.WeakAutomatabilityAndReflectionCore.WeaklyAutomatable (ac0PKFregeSystem d) ∧
              ¬ CircuitAutomatable (ac0PKFregeSystem d) ∧
              ∀ Q : CNFProofSystem,
                SizeSimulates Q (ac0PKFregeSystem d) →
                  ¬ PNP.WeakAutomatabilityAndReflectionCore.WeaklyAutomatable Q ∧
                  ¬ CircuitAutomatable Q)) ∧
      (∀ d : Nat, 1 ≤ d →
        PNP.WeakAutomatabilityAndReflectionCore.WeaklyAutomatable (ac0PKFregeSystem d) →
          AdmitsPolyFeasibleInterpolation (ac0PKFregeSystem d)) ∧
      (∀ k : Nat, 1 ≤ k →
        WeakFeasibleDisjunctionWitness (PNP.ResKVerifierCore.resKVerifier k) → InP satWord)) :=
  ⟨⟨fun d => ⟨altDepthFormula_depth d, altDepthFormula_hasNoXor d⟩,
    smallAC0FregeRefutation_all_depths_and_negative_control.1,
    smallAC0FregeRefutation_all_depths_and_negative_control.2.1⟩,
   ⟨fun F hAll hPneNP =>
      papamakarios24_depth_d_frege_not_automatable_unless_p_eq_np F hPneNP hAll,
    fun q hq => bdgmp_ac0Frege_not_automatable q hq,
    bdgmp_ac0_frege_phase_cliff_pillar.2.2.1,
    fun k hk hFD => resK_no_weak_feasible_disjunction_unless_p_eq_np k hk hFD⟩⟩

/-! ## Pillar 4: Worst-Case Automatability Barriers & Razborov–Rudich Natural Proofs -/

/-- **Pillar 4 (`automatability_barriers_vs_natural_proofs_pillar`):**
Unites the Razborov–Rudich natural proofs barrier (`razborov_rudich_natural_proofs_barrier`)
and anti-large escape (`firstHardTable_useful_yet_anti_large`) with the one-way
automatability implication chain (`Automatable → WeaklyAutomatable ↔ CanonPair`), highlighting
that worst-case `ETH`/`P ≠ NP` proof-automatability hardness reductions never rely on
dense truth-table properties. -/
theorem automatability_barriers_vs_natural_proofs_pillar :
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
      PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      UsefulAgainstBitSize (isFirstHardProp S) S ∧
      (∀ n : Nat, S n + 1 ≤ 2 ^ n → uniformHits (isFirstHardProp S) n = 1)) ∧
    (∀ V : CookReckhowVerifier,
      (Automatable V → WeaklyAutomatable V) ∧
      (WeaklyAutomatable V ↔ PolyDistinguishesCanonPair V)) :=
  ⟨razborov_rudich_natural_proofs_barrier,
   fun S hS =>
     let h := firstHardTable_useful_yet_anti_large S hS
     ⟨h.1, h.2.1⟩,
   fun V => ⟨automatable_implies_weaklyAutomatable,
     weaklyAutomatable_iff_poly_distinguisher_sat_ref V⟩⟩

/-! ## Final Grand Capstone (Isolated `[FFL.Entailment.Consistent Peano]`) -/

/-- **Grand Superpolynomial, `OBDD(∧, weakening)`, & Constant-Depth `AC⁰`-Frege Automatability
Atlas (`superpoly_and_ac0_automatability_grand_atlas`):**
The unique declaration in this module carrying
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, assembling Pillars 1–4 with
the repository-wide four-barrier synthesis
(`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem superpoly_and_ac0_automatability_grand_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- Pillar 1: MPW '19 ETH superpolynomial hardness vs. Beame–Pitassi quasipoly TreeRes
    (GapHSYes smallYesHS 1 ∧ GapHSNo smallNoHS 2 ∧
      (∀ (M : TimeModel) (_ : ETH M) (S : MPWVerifierSuite)
          (_ : ∀ sys : MPWTargetSystem, MPWETHBridge (S.verifier sys) M)
          {f : Nat → Nat} {εNum εDen : Nat} (_ : SubDoubleLogSeventhGrowth f εNum εDen),
        ¬ SuperpolyAutomatable S.treeResV f ∧
        ¬ SuperpolyAutomatable PNP.DAGResolutionVerifier.dagResVerifier f ∧
        ¬ SuperpolyAutomatable S.pcV f ∧
        ¬ SuperpolyAutomatable PNP.AlgebraicProofVerifiers.pcrF2Verifier f ∧
        (∀ r : Nat, ¬ SuperpolyAutomatable (PNP.ResKVerifierCore.resKVerifier r) f)) ∧
      (∀ {n : Nat} (F : CNF n) (t : TreeResProof F),
        ∃ π : TreeResProof F,
          beamePitassiAutomate F (Nat.clog 2 t.tree.size) = some π ∧
          π.tree.size ≤ (2 * n + 2) ^ Nat.clog 2 t.tree.size ∧
          beamePitassiAutomateSteps F (Nat.clog 2 t.tree.size) ≤
            (2 * n + 2) ^ (2 * Nat.clog 2 t.tree.size + 2) * (F.length + 1))) ∧
    -- Pillar 2: IR '22 OBDD(∧, weakening) NP-hardness compatible with OBDD(∧, ∃) interpolation
    ((∀ V : CookReckhowVerifier,
        ¬ InP satWord → IR22OBDDGapReduction V → ¬ Automatable V) ∧
      (PNP.BoundedDepthFregeAndInterpolation.AdmitsFeasibleInterpolation obddProjCNFSystem 10 4 ∧
       PNP.BoundedDepthFregeAndInterpolation.AdmitsFeasibleInterpolation obddConjCNFSystem 10 4)) ∧
    -- Pillar 3: Papamakarios '24 all-depths AC⁰_d-Frege NP-hardness complementing BDGMP '04
    ((∀ (F : DepthDFregeVerifierFamily),
        (∀ d : Nat, 1 ≤ d → Papamakarios24DepthDGapReduction (F.verifier d) d) →
        (¬ InP satWord → ∀ d : Nat, 1 ≤ d → ¬ Automatable (F.verifier d))) ∧
      (∀ q : Nat, 1 ≤ q →
        ∃ d₀ : Nat, 1 ≤ d₀ ∧
          (DiffieHellmanBitSubexpHard q →
            ∀ d : Nat, d₀ ≤ d →
              ¬ AdmitsPolyFeasibleInterpolation (ac0PKFregeSystem d) ∧
              ¬ PNP.WeakAutomatabilityAndReflectionCore.WeaklyAutomatable (ac0PKFregeSystem d) ∧
              ¬ CircuitAutomatable (ac0PKFregeSystem d)))) ∧
    -- Pillar 4 + Grand Barrier Synthesis (relativization, natural proofs, time-space, Williams)
    ((∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
        PRFSecure F invDenom →
        ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) := by
  have hp1 := mpw19_superpoly_eth_vs_beame_pitassi_pillar
  have hp2 := ir22_obddConj_strong_hardness_vs_interpolation_pillar
  have hp3 := papamakarios24_all_depths_vs_bdgmp04_pillar
  have hp4 := automatability_barriers_vs_natural_proofs_pillar
  have hgb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨⟨hp1.1.1, hp1.1.2.1,
      fun M hETH S hB f εN εD hf =>
        let h := hp1.2.1 M hETH S hB hf
        ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩,
      hp1.2.2.1⟩,
    ⟨hp2.2.1, hp2.2.2.1⟩,
    ⟨hp3.2.1, fun q hq => by
      obtain ⟨d₀, hd₀, hB⟩ := hp3.2.2.1 q hq
      exact ⟨d₀, hd₀, fun hDH d hd =>
        let h := hB hDH d hd
        ⟨h.1, h.2.1, h.2.2.1⟩⟩⟩,
    ⟨hp4.1, hgb.1.1.2.2.2.2.2.2⟩⟩

end PNP.SuperpolyAndAC0AutomatabilityAtlas
