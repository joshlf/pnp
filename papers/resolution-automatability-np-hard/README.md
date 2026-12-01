# Proof-Complexity Automatability Algorithms, Barriers, Weak Automatability, and NP-Hardness across Resolution, k-DNF Resolution, Cutting Planes, and Algebraic Proof Systems in Lean 4

- **Target Venues:** ITP / CPP / LICS / CCC / JAR / ECCC
- **Author:** Josh Liebow-Feeser (`hello@joshlf.com`)
- **Verified Lean 4 Artifacts (`joshlf/pnp`, commit `f1ae331`, `leanprover/lean4:v4.34.0`):**
  - **Barriers & DAG Resolution (`22,823` LoC, 9 modules):**
    - `PNP/ProofAutomatabilityCore.lean` (2,727 LoC)
    - `PNP/EFAutomatabilityBarrier.lean` (1,556 LoC)
    - `PNP/DAGResolutionWordCore.lean` (2,614 LoC)
    - `PNP/DAGResolutionVerifier.lean` (2,448 LoC)
    - `PNP/RRefReflectionCore.lean` (2,287 LoC)
    - `PNP/RRefWidthLowerBound.lean` (1,882 LoC)
    - `PNP/RRefExponentialLowerBound.lean` (2,535 LoC)
    - `PNP/BinarySATToCanonicalCNF.lean` (3,308 LoC)
    - `PNP/ResolutionAutomatabilityHardness.lean` (3,466 LoC)
  - **GKMP Cutting Planes (`18,001` LoC, 6 modules):**
    - `PNP/CuttingPlanesWordArith.lean` (3,010 LoC)
    - `PNP/CuttingPlanesVerifierCore.lean` (3,055 LoC)
    - `PNP/SimplexDAGLiftingCore.lean` (3,484 LoC)
    - `PNP/RRefWidth2Proof.lean` (2,050 LoC)
    - `PNP/GKMPDagLiftingAndRRefLB.lean` (2,902 LoC)
    - `PNP/CuttingPlanesAutomatabilityHardness.lean` (3,500 LoC)
  - **Krajíček `Res(k)` Hierarchy & Garlík Hardness (`23,456` LoC, 8 modules):**
    - `PNP/ResKCoreAndHierarchy.lean` (2,625 LoC)
    - `PNP/ResKSwitchingCore.lean` (3,272 LoC)
    - `PNP/ResKSwitchingAndSeparations.lean` (3,475 LoC)
    - `PNP/ResKVerifierCore.lean` (2,789 LoC)
    - `PNP/ResKGarlikFormulaAndUB.lean` (3,150 LoC)
    - `PNP/ResKGarlikPluckingCore.lean` (1,816 LoC)
    - `PNP/ResKGarlikRRefLB.lean` (2,836 LoC)
    - `PNP/ResKAutomatabilityHardness.lean` (3,493 LoC)
  - **Algebraic `NS` & `PCR` Hardness (`24,879` LoC, 9 modules):**
    - `PNP/AlgebraicProofCore.lean` (3,461 LoC)
    - `PNP/AlgebraicProofSimulations.lean` (3,315 LoC)
    - `PNP/AlgebraicBlockLifting.lean` (3,134 LoC)
    - `PNP/AlgebraicF2PolyWordCore.lean` (2,469 LoC)
    - `PNP/AlgebraicProofVerifiers.lean` (1,502 LoC)
    - `PNP/AlgebraicPCRVerifier.lean` (2,315 LoC)
    - `PNP/TreeRefFormulaAndSatUB.lean` (2,348 LoC)
    - `PNP/TreeRefAndBlockDegreeLB.lean` (3,498 LoC)
    - `PNP/AlgebraicAutomatabilityHardness.lean` (2,837 LoC)
  - **Positive Automation Algorithms & Parameterized Hardness (`4,370` LoC, 5 modules):**
    - `PNP/TreeResBeamePitassiAutomator.lean` (1,337 LoC)
    - `PNP/BSWWidthBoundedResAutomator.lean` (1,523 LoC)
    - `PNP/AlekhnovichRazborovReductionCore.lean` (583 LoC)
    - `PNP/AlekhnovichRazborovWPHardness.lean` (723 LoC)
    - `PNP/ProofAutomatabilityAlgorithmsAtlas.lean` (204 LoC)
  - **Weak Automatability, `Res(2)` Reflection, & Atserias–Bonet Equivalence (`7,756` LoC, 4 modules):**
    - `PNP/WeakAutomatabilityAndReflectionCore.lean` (2,331 LoC)
    - `PNP/Res2ProvesResolutionReflection.lean` (3,496 LoC)
    - `PNP/AtseriasBonetWeakAutomEquivalence.lean` (1,580 LoC)
    - `PNP/WeakVsStrongAutomatabilityAtlas.lean` (349 LoC)

Across these 41 modules (101,285 LoC, 13,631 audited Lean 4.34.0 kernel declarations over prebuilt `.olean` artifacts [1,195 in the 4 weak-automatability modules, or 1,105 under `--sync-elab`], 9,260 choice-free [67.9%], 13,490 computable [99.0%], 141 `noncomputable` [1.0%; 0 across the 4 new modules], 0 `sorry`s, 0 custom axioms), we present a mechanized Lean 4 formalization uniting:
1. Classical proof-complexity automatability barriers (Krajíček–Pudlák feasible interpolation, Pudlák's canonical-pair equivalence, Extended Frege non-automatizability, and `p`-optimality collapse);
2. NP-hardness of automating general DAG Resolution (`automating_resolution_is_np_hard`), Cutting Planes (`automating_cp_is_np_hard`, plus `cp_explicit_exp_poly_separation`), Krajíček's `Res(k)` for every `k >= 1` (`automating_resK_is_np_hard`, `boundedAutomatable_resK_is_np_hard`, strict SBI switching separations, `res1_has_feasible_disjunction`, and `resK_no_weak_feasible_disjunction_unless_p_eq_np`), and algebraic Nullstellensatz (`automating_ns_is_np_hard`) and Polynomial Calculus with Resolution (`automating_pcr_is_np_hard`) over `F₂`, together with the arbitrary-field `[Field K]` separation (`algebraic_automatability_field_gap`);
3. Constructive positive automation algorithms—Beame–Pitassi's quasi-polynomial `TreeRes` automator (`beamePitassi_quasipoly_automates_treeRes`) and Ben-Sasson–Wigderson's sub-exponential width-bounded `DAGRes` automator (`bsw_subexp_automates_dagRes`)—paired with the polynomial-size blown-up pigeonhole super-polynomial `|F|^{Ω(k)}` tree-like lower bound (`bphpCNF_treeRes_size_ge_half`), the `selectorCNF` Beame–Pitassi budget bound (`beamePitassi_budget_lower_bound_selector`), clocked `BinaryMachine` parameterized `W[P]` gap transfer (`automating_treeRes_poly_implies_wp_in_fpt` under explicit `PolyGapReducible`), and the unified algorithms-vs-hardness atlas (`proof_automatability_algorithms_vs_hardness_atlas`); and
4. Non-uniform circuit weak automatability (`WeaklyAutomatableCNF`) and the Atserias–Bonet–Pudlák reflection-to-interpolation correspondence: Pudlák's bridge (`short_reflection_plus_feasible_interp_implies_weaklyAutomatable`), Krajíček–Pudlák restriction interpolation for `Res(k)`, explicit polynomial-size `Res(k + 1)` refutations of `resKReflectionSplit` (`resKSucc_proves_resK_reflection_poly`) and `Res(2)` refutations of `dagResReflectionSplit` (`res2_proves_dagRes_reflection_poly`), the `k`-extension `Res(k) -> DAGRes` translation (`resK_to_dagRes`), the exact weak-automatability collapse `WeaklyAutomatableCNF (resKSystem k) <-> WeaklyAutomatableCNF dagResSystem` (`k >= 1`), the equivalence `WeaklyAutomatableCNF dagResSystem <-> AdmitsPolyFeasibleInterpolation (resKSystem 2)`, `AC⁰`-Frege feasible-interpolation downward transfer, and `weak_vs_strong_automatability_grand_atlas`.

## Building the Paper

```bash
make clean && make
```

The build produces `main.pdf` via `pdflatex` and `bibtex` with zero LaTeX errors, zero undefined references, and zero BibTeX warnings.

## Artifact Map

See [`ARTIFACT_MAP.md`](ARTIFACT_MAP.md) for the exact 41-module Lean 4 kernel audit table and one-to-one correspondence between every Definition, Theorem, and Table entry in `main.tex` and verified declarations in `joshlf/pnp`.

## Disclosure of AI Assistance

Portions of the Lean 4 proof development and manuscript drafting were carried out by an AI agent acting on Josh Liebow-Feeser's behalf under human architectural direction, theorem specification review, and automated Lean 4 kernel auditing (`env.constants.toList` / `Lean.collectAxioms`, zero `sorry`s, zero custom axioms). All scientific claims and error accountability remain the author's responsibility.
