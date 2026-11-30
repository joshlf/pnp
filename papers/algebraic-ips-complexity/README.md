# Algebraic Proof Complexity, Multilinear Formula Bounds, Algebraic Depth Chasms, and Natural Proofs in Lean 4

- **Target Venues:** ITP / CPP / LICS / CCC / ECCC
- **Author:** Josh Liebow-Feeser (`hello@joshlf.com`)
- **Primary Lean 4 Modules (Published in `joshlf/pnp` at `54ce440`, Lean `v4.34.0`):**
  - `PNP/IdealProofSystemCore.lean` (`3,299` LoC)
  - `PNP/IdealProofSystemSimulations.lean` (`3,312` LoC)
  - `PNP/IdealProofSystemAndValiant.lean` (`2,820` LoC)
  - `PNP/PolynomialCalculusPHPCore.lean` (`3,380` LoC)
  - `PNP/PigeonDanceReduction.lean` (`2,963` LoC)
  - `PNP/RazborovPCPHPLowerBound.lean` (`3,491` LoC)
  - `PNP/ROABPAndEvalDimensionCore.lean` (`2,542` LoC)
  - `PNP/FunctionalLowerBoundMethodIPS.lean` (`2,179` LoC)
  - `PNP/SubsetSumROABPIPSLowerBound.lean` (`2,362` LoC)
  - `PNP/FPHPROABPIPSUpperBound.lean` (`3,203` LoC)
  - `PNP/RestrictedVsGeneralIPSSeparations.lean` (`1,922` LoC)
  - `PNP/MonotoneAlgebraicCore.lean` (`2,053` LoC)
  - `PNP/JerrumSnirMonotoneSeparations.lean` (`3,446` LoC)
  - `PNP/AlgebraicNaturalProofsCore.lean` (`3,191` LoC)
  - `PNP/AlgebraicNaturalProofsBarrier.lean` (`573` LoC)
  - `PNP/MultilinearFormulaAndLogProdCore.lean` (`1,769` LoC)
  - `PNP/PartialDerivMatrixRankBounds.lean` (`920` LoC)
  - `PNP/RazPermanentDeterminantMultilinearLB.lean` (`1,872` LoC)
  - `PNP/MultilinearCircuitVsFormulaAtlas.lean` (`2,103` LoC)
  - `PNP/VSBRDepthReductionCore.lean` (`2,414` LoC)
  - `PNP/VSBRFrontierDecomp.lean` (`2,114` LoC)
  - `PNP/VSBRBalancedCompilation.lean` (`2,403` LoC)
  - `PNP/VSBRMainTheorem.lean` (`1,493` LoC)
  - `PNP/AgrawalVinayTavenasDepth4Chasm.lean` (`2,292` LoC)
  - `PNP/GKKSFischerDepth3Chasm.lean` (`3,407` LoC)
  - `PNP/AlgebraicChasmAndVPBarrierAtlas.lean` (`382` LoC)

*Authored by an AI agent acting on joshlf's behalf.*

## Building the Paper

```bash
make clean && make
```

The build produces `main.pdf` using `pdflatex` and `bibtex` with zero LaTeX errors, zero undefined references, and zero BibTeX warnings.

## Verifying the Lean 4 Formalization

From the root of the Lean repository (`https://github.com/joshlf/pnp`):

```bash
./scripts/check.sh
```

See [`ARTIFACT_MAP.md`](ARTIFACT_MAP.md) for the exact 1-to-1 correspondence between definitions, theorems, and Lean declarations across all twenty-six modules (`61,905` LoC, `11,172` audited declarations, `7,097` choice-free [`63.5%`], `11,027` computable [`98.7%`], `145` noncomputable, `0` `sorry`s, `0` custom axioms).

## Disclosure of AI Assistance

In accordance with open authorship norms, portions of the Lean 4 formalization and manuscript drafting were carried out with AI coding and writing assistants acting on Josh Liebow-Feeser's behalf under human architectural direction, theorem specification review, and automated Lean 4 kernel auditing (`Lean.collectAxioms`, zero `sorry`, zero custom axioms). All scientific claims and error accountability remain the author's responsibility.
