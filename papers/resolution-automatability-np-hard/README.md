# Proof-Complexity Automatability Barriers and NP-Hardness across Resolution, k-DNF Resolution, Cutting Planes, and Algebraic Proof Systems in Lean 4

- **Target Venues:** ITP / CPP / LICS / CCC / JAR / ECCC
- **Author:** Josh Liebow-Feeser (`hello@joshlf.com`)
- **Verified Lean 4 Artifacts (`joshlf/pnp`, commit `5901ce1`, `leanprover/lean4:v4.34.0`):**
  - **Barriers & DAG Resolution (`22,823` LoC):**
    - `PNP/ProofAutomatabilityCore.lean` (2,727 LoC)
    - `PNP/EFAutomatabilityBarrier.lean` (1,556 LoC)
    - `PNP/DAGResolutionWordCore.lean` (2,614 LoC)
    - `PNP/DAGResolutionVerifier.lean` (2,448 LoC)
    - `PNP/RRefReflectionCore.lean` (2,287 LoC)
    - `PNP/RRefWidthLowerBound.lean` (1,882 LoC)
    - `PNP/RRefExponentialLowerBound.lean` (2,535 LoC)
    - `PNP/BinarySATToCanonicalCNF.lean` (3,308 LoC)
    - `PNP/ResolutionAutomatabilityHardness.lean` (3,466 LoC)
  - **GKMP Cutting Planes (`18,001` LoC):**
    - `PNP/CuttingPlanesWordArith.lean` (3,010 LoC)
    - `PNP/CuttingPlanesVerifierCore.lean` (3,055 LoC)
    - `PNP/SimplexDAGLiftingCore.lean` (3,484 LoC)
    - `PNP/RRefWidth2Proof.lean` (2,050 LoC)
    - `PNP/GKMPDagLiftingAndRRefLB.lean` (2,902 LoC)
    - `PNP/CuttingPlanesAutomatabilityHardness.lean` (3,500 LoC)
  - **Krajíček `Res(k)` Hierarchy & Garlík Hardness (`23,654` LoC):**
    - `PNP/ResKCoreAndHierarchy.lean` (2,625 LoC)
    - `PNP/ResKSwitchingCore.lean` (3,272 LoC)
    - `PNP/ResKSwitchingAndSeparations.lean` (3,475 LoC)
    - `PNP/ResKVerifierCore.lean` (2,789 LoC)
    - `PNP/ResKGarlikFormulaAndUB.lean` (3,348 LoC)
    - `PNP/ResKGarlikPluckingCore.lean` (1,816 LoC)
    - `PNP/ResKGarlikRRefLB.lean` (2,836 LoC)
    - `PNP/ResKAutomatabilityHardness.lean` (3,493 LoC)
  - **Algebraic `NS` & `PCR` Hardness (`24,879` LoC):**
    - `PNP/AlgebraicProofCore.lean` (3,461 LoC)
    - `PNP/AlgebraicProofSimulations.lean` (3,315 LoC)
    - `PNP/AlgebraicBlockLifting.lean` (3,134 LoC)
    - `PNP/AlgebraicF2PolyWordCore.lean` (2,469 LoC)
    - `PNP/AlgebraicProofVerifiers.lean` (1,502 LoC)
    - `PNP/AlgebraicPCRVerifier.lean` (2,315 LoC)
    - `PNP/TreeRefFormulaAndSatUB.lean` (2,348 LoC)
    - `PNP/TreeRefAndBlockDegreeLB.lean` (3,498 LoC)
    - `PNP/AlgebraicAutomatabilityHardness.lean` (2,837 LoC)

Across these 32 modules (89,357 LoC, 11,661 audited declarations, 7,793 choice-free [66.8%], 11,525 computable [98.8%], 136 `noncomputable`, 0 `sorry`s, 0 custom axioms), we present a mechanized Lean 4 formalization uniting proof-complexity automatability barriers (Krajíček–Pudlák feasible interpolation, Pudlák's canonical-pair equivalence, Extended Frege non-automatizability, and `p`-optimality collapse) with NP-hardness of automating general DAG Resolution (`automating_resolution_is_np_hard`), Cutting Planes (`automating_cp_is_np_hard`, plus `cp_explicit_exp_poly_separation`), Krajíček's `Res(k)` for every `k >= 1` (`automating_resK_is_np_hard`, `boundedAutomatable_resK_is_np_hard`, strict SBI switching separations, `res1_has_feasible_disjunction`, and `resK_no_weak_feasible_disjunction_unless_p_eq_np`), and algebraic Nullstellensatz (`automating_ns_is_np_hard`) and Polynomial Calculus with Resolution (`automating_pcr_is_np_hard`) over `F₂`, together with the arbitrary-field `[Field K]` separation (`algebraic_automatability_field_gap`) and top-level synthesis theorems (`cp_and_resolution_automatability_atlas`, `resK_hierarchy_and_automatability_atlas`, `proof_automatability_unified_atlas`).

## Building the Paper

```bash
make clean && make
```

The build produces `main.pdf` via `pdflatex` and `bibtex` with zero LaTeX errors, zero undefined references, and zero BibTeX warnings.

## Artifact Map

See [`ARTIFACT_MAP.md`](ARTIFACT_MAP.md) for the exact per-module Lean 4 audit table and one-to-one correspondence between every Definition, Theorem, and Table entry in `main.tex` and verified declarations in `joshlf/pnp`.

## Disclosure of AI Assistance

Portions of the Lean 4 proof development and manuscript drafting were carried out with AI assistance under human architectural direction, theorem specification review, and automated Lean 4 kernel auditing (`PNP.Audit.checkModules`, zero `sorry`s, zero custom axioms). All scientific claims and error accountability remain the author's responsibility.
