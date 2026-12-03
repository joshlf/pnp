# Proof-Complexity Automatability Algorithms, CDCL & Gröbner Automation, Tightness, Bounded-Depth Barriers, and NP-Hardness in Lean 4

- **Target Venues:** ITP / CPP / LICS / CCC / JAR / ECCC
- **Author:** Josh Liebow-Feeser (`hello@joshlf.com`)
- **Verified Lean 4 Artifacts (`joshlf/pnp`, commit `ec2e1275`, `leanprover/lean4:v4.34.0`):**
  - **Track 1 — Barriers & DAG Resolution (`22,823` LoC, 9 modules):**
    - `PNP/ProofAutomatabilityCore.lean` (2,727 LoC)
    - `PNP/EFAutomatabilityBarrier.lean` (1,556 LoC)
    - `PNP/DAGResolutionWordCore.lean` (2,614 LoC)
    - `PNP/DAGResolutionVerifier.lean` (2,448 LoC)
    - `PNP/RRefReflectionCore.lean` (2,287 LoC)
    - `PNP/RRefWidthLowerBound.lean` (1,882 LoC)
    - `PNP/RRefExponentialLowerBound.lean` (2,535 LoC)
    - `PNP/BinarySATToCanonicalCNF.lean` (3,308 LoC)
    - `PNP/ResolutionAutomatabilityHardness.lean` (3,466 LoC)
  - **Track 2 — GKMP Cutting Planes (`18,001` LoC, 6 modules):**
    - `PNP/CuttingPlanesWordArith.lean` (3,010 LoC)
    - `PNP/CuttingPlanesVerifierCore.lean` (3,055 LoC)
    - `PNP/SimplexDAGLiftingCore.lean` (3,484 LoC)
    - `PNP/RRefWidth2Proof.lean` (2,050 LoC)
    - `PNP/GKMPDagLiftingAndRRefLB.lean` (2,902 LoC)
    - `PNP/CuttingPlanesAutomatabilityHardness.lean` (3,500 LoC)
  - **Track 3 — Krajíček `Res(k)` Hierarchy & Garlík Hardness (`23,456` LoC, 8 modules):**
    - `PNP/ResKCoreAndHierarchy.lean` (2,625 LoC)
    - `PNP/ResKSwitchingCore.lean` (3,272 LoC)
    - `PNP/ResKSwitchingAndSeparations.lean` (3,475 LoC)
    - `PNP/ResKVerifierCore.lean` (2,789 LoC)
    - `PNP/ResKGarlikFormulaAndUB.lean` (3,150 LoC)
    - `PNP/ResKGarlikPluckingCore.lean` (1,816 LoC)
    - `PNP/ResKGarlikRRefLB.lean` (2,836 LoC)
    - `PNP/ResKAutomatabilityHardness.lean` (3,493 LoC)
  - **Track 4 — Algebraic `NS` & `PCR` Hardness (`24,879` LoC, 9 modules):**
    - `PNP/AlgebraicProofCore.lean` (3,461 LoC)
    - `PNP/AlgebraicProofSimulations.lean` (3,315 LoC)
    - `PNP/AlgebraicBlockLifting.lean` (3,134 LoC)
    - `PNP/AlgebraicF2PolyWordCore.lean` (2,469 LoC)
    - `PNP/AlgebraicProofVerifiers.lean` (1,502 LoC)
    - `PNP/AlgebraicPCRVerifier.lean` (2,315 LoC)
    - `PNP/TreeRefFormulaAndSatUB.lean` (2,348 LoC)
    - `PNP/TreeRefAndBlockDegreeLB.lean` (3,498 LoC)
    - `PNP/AlgebraicAutomatabilityHardness.lean` (2,837 LoC)
  - **Track 5 — Positive Resolution Automation & Parameterized Hardness (`4,370` LoC, 5 modules):**
    - `PNP/TreeResBeamePitassiAutomator.lean` (1,337 LoC)
    - `PNP/BSWWidthBoundedResAutomator.lean` (1,523 LoC)
    - `PNP/AlekhnovichRazborovReductionCore.lean` (583 LoC)
    - `PNP/AlekhnovichRazborovWPHardness.lean` (723 LoC)
    - `PNP/ProofAutomatabilityAlgorithmsAtlas.lean` (204 LoC)
  - **Track 6 — Weak Automatability, `Res(2)` Reflection, & Atserias–Bonet Equivalence (`7,756` LoC, 4 modules):**
    - `PNP/WeakAutomatabilityAndReflectionCore.lean` (2,331 LoC)
    - `PNP/Res2ProvesResolutionReflection.lean` (3,496 LoC)
    - `PNP/AtseriasBonetWeakAutomEquivalence.lean` (1,580 LoC)
    - `PNP/WeakVsStrongAutomatabilityAtlas.lean` (349 LoC)
  - **Track 7 — CEI Gröbner `PC_F`/`PCR_F` Automation (`5,869` LoC, 4 modules):**
    - `PNP/GroebnerMonomialOrderCore.lean` (2,052 LoC)
    - `PNP/CEIDegreeBoundedGroebnerAlg.lean` (1,637 LoC)
    - `PNP/CEIResWidthToPCDegreeAndAutom.lean` (1,687 LoC)
    - `PNP/AlgebraicProofAutomationAtlas.lean` (493 LoC)
  - **Track 8 — AFT `1-UIP` `CDCL` Bounded-Width Simulation & Restarts (`4,972` LoC, 4 modules):**
    - `PNP/CDCLClauseLearning1UIPCore.lean` (2,545 LoC)
    - `PNP/AFTBoundedWidthCDCLSimulation.lean` (1,451 LoC)
    - `PNP/AFTBoundedTreeWidthAndRestartBounds.lean` (563 LoC)
    - `PNP/CDCLWidthAndRestartsAtlas.lean` (413 LoC)
  - **Track 9 — ALN Narrow Proofs Maximally Long (`1,934` LoC, 4 modules):**
    - `PNP/ALNRelativizedCliqueCNFCore.lean` (745 LoC)
    - `PNP/ALNRandomRestrictionCliqueLB.lean` (723 LoC)
    - `PNP/ALNWidthSizeTightnessAndHierarchy.lean` (272 LoC)
    - `PNP/NarrowProofsMaximallyLongAtlas.lean` (194 LoC)
  - **Track 10 — BDGMP Constant-Depth `AC⁰_d`-Frege & `TC⁰`-Frege Barriers (`8,068` LoC, 4 modules):**
    - `PNP/BDGMPRedundantArithmeticAC0Core.lean` (2,778 LoC)
    - `PNP/BDGMPDiffieHellmanAC0FregeProofs.lean` (3,171 LoC)
    - `PNP/BDGMPAC0FregeNonInterpAndNonAutom.lean` (1,699 LoC)
    - `PNP/BoundedDepthAutomatabilityBarrierAtlas.lean` (420 LoC)

Across these 57 modules (122,128 source lines [122,127 newline-terminated], 17,678 audited Lean 4.34.0 kernel declarations over prebuilt `.olean` artifacts totaling 338.75 MiB, 12,264 choice-free [69.4%], 17,486 computable [98.9%], 192 `noncomputable` [1.1%], 0 `sorry`s, and 0 custom axioms), we present a mechanized Lean 4 formalization uniting:
1. Classical proof-complexity automatability barriers (Krajíček–Pudlák feasible interpolation, Pudlák's canonical-pair equivalence, Extended Frege non-automatizability, and `p`-optimality collapse);
2. NP-hardness of automating general DAG Resolution (`automating_resolution_is_np_hard`), Cutting Planes (`automating_cp_is_np_hard`, plus `cp_explicit_exp_poly_separation`), Krajíček's `Res(k)` for every `k >= 1` (`automating_resK_is_np_hard`, `boundedAutomatable_resK_is_np_hard`, strict SBI switching separations, `res1_has_feasible_disjunction`, and `resK_no_weak_feasible_disjunction_unless_p_eq_np`), and algebraic Nullstellensatz (`automating_ns_is_np_hard`) and Polynomial Calculus with Resolution (`automating_pcr_is_np_hard`) over `F₂`, together with the arbitrary-field `[Field K]` separation (`algebraic_automatability_field_gap`);
3. Positive Resolution automation algorithms (Beame–Pitassi quasi-polynomial `TreeRes` automation and Ben-Sasson–Wigderson sub-exponential width-bounded `DAGRes` automation), polynomial-size blown-up pigeonhole super-polynomial `|F|^{Ω(k)}` tree-like lower bounds, and clocked `BinaryMachine` parameterized `W[P]` gap transfer under explicit `PolyGapReducible`;
4. Non-uniform circuit weak automatability (`WeaklyAutomatableCNF`), Pudlák's reflection-to-interpolation bridge, explicit polynomial-size `Res(k + 1)` and `Res(2)` reflection refutations, the `k`-extension `Res(k) -> DAGRes` translation, the Atserias–Bonet weak-automatability collapse across all `Res(k)` (`k >= 1`) and exact equivalence with `Res(2)` feasible interpolation (`dagRes_weakly_automatable_iff_res2_feasible_interpolation`), and `weak_vs_strong_automatability_grand_atlas`;
5. Clegg–Edmonds–Impagliazzo degree-bounded Gröbner proof search (`cei_degree_bounded_automates_pc_and_pcr`) over arbitrary `[Field F]`, exact Resolution width-to-`PCR`/`PC` degree compilation (`dagRes_width_to_pcr_and_pc_degree`), sub-exponential `PCR_F`/`PC_F` size automation (`cei_subexp_automates_pcr`, `cei_automates_pc_from_res`), constant-degree separation over static `AlgNS_F` (`chainIndCNF`, `pyrLiftCNF`), and universal and characteristic-sensitive expander defeats (`expander_kcnf_defeats_cei_groebner`, `cei_characteristic_sensitivity_on_expanders`);
6. Atserias–Fichte–Thurley and Pipatsrisawat–Darwiche `1-UIP` and generic asserting `CDCL` clause learning with RUP absorption (`aft_absorb_clause`), deterministic guided and oblivious randomized `n^{O(k)}` width-`k` simulation (`aft_cdcl_simulates_width_k_det`, `aft_random_cdcl_automates_narrowWidth`), bounded-branchwidth, bounded-treewidth, pebble-game, and majority/semilattice CSP upper bounds, and unconditional `2^{Ω(n)}` conflict lower bounds across five classical hard families (`aft_cdcl_width_and_restarts_grand_atlas`);
7. Atserias–Lauria–Nordström width-versus-size tightness (`aln_narrow_proofs_maximally_long`: `alnFamily k m` admits width `<= 3k + 1` refutations yet forces DAG size `>= m^{k - 1} / k`), non-reversibility of the BSW size-width trade-off (`no_fixed_degree_size_bound`), tightness of `widthBoundedResSearch`, and duality with Bonet–Galesi (`narrow_proofs_maximally_long_atlas`); and
8. Bonet–Domingo–Gavaldà–Maciel–Pitassi constant-depth `AC⁰_d`-Frege and `TC⁰`-Frege barriers: redundant carry-save `AC⁰` arithmetic, height-stratified depth compression of `DAGFregeProof` into `AC⁰_{2t}`-Frege, sub-exponential `2^{O(k^{1/q})}` `AC⁰_{d₀(q)}`-Frege refutations of `dhSplitCNF` (`bdgmp_ac0Frege_refutes_dhSplitCNF`), conditional non-interpolation and non-automatizability under `DiffieHellmanBitSubexpHard q` (`bdgmp_ac0Frege_no_feasible_interpolation`, `bdgmp_ac0Frege_not_automatable`), zero-overhead transfer to `TC⁰`-Frege (`bdgmp_tc0Frege_no_interp_and_not_automatable`), and `bounded_depth_automatability_barrier_grand_atlas`.

## Building the Paper

```bash
make clean && make
```

The build produces `main.pdf` via `pdflatex` and `bibtex` with zero LaTeX errors, zero undefined references, and zero BibTeX warnings.

## Artifact Map

See [`ARTIFACT_MAP.md`](ARTIFACT_MAP.md) for the exact 57-module Lean 4 kernel audit table and one-to-one correspondence between every Definition, Theorem, and Table entry in `main.tex` and verified declarations in `joshlf/pnp`.

## Disclosure of AI Assistance

Portions of the Lean 4 proof development and manuscript drafting were carried out by an AI agent acting on Josh Liebow-Feeser's behalf under human architectural direction, theorem specification review, and automated Lean 4 kernel auditing (`env.header.moduleData` / `Lean.collectAxioms`, zero `sorry`s, zero custom axioms). All scientific claims and error accountability remain the author's responsibility.
