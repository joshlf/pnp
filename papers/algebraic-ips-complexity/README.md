# Algebraic Proof Complexity, Expander PCR, Matrix Identities, Multilinear Bounds, and Depth Chasms in Lean 4

- **Target Venues:** ITP / CPP / LICS / CCC / ECCC
- **Author:** Josh Liebow-Feeser (`hello@joshlf.com`)
- **Primary Lean 4 Modules (Published in `joshlf/pnp` at `02e8d90`, Lean `v4.34.0`):**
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
  - `PNP/AgrawalVinayTavenasDepth4Chasm.lean` (`2,293` LoC)
  - `PNP/GKKSFischerDepth3Chasm.lean` (`3,407` LoC)
  - `PNP/AlgebraicChasmAndVPBarrierAtlas.lean` (`382` LoC)
  - `PNP/BoundaryExpanderKCNFCore.lean` (`1,631` LoC)
  - `PNP/BSWWidthSizeAndExpanderRes.lean` (`1,320` LoC)
  - `PNP/PCRMultilinearizationCore.lean` (`1,795` LoC)
  - `PNP/PCRSizeDegreeTradeoff.lean` (`1,828` LoC)
  - `PNP/ExpanderCosetROperatorCore.lean` (`1,639` LoC)
  - `PNP/AlekhnovichRazborovExpanderPC.lean` (`2,405` LoC)
  - `PNP/ExpanderCNFProofComplexityAtlas.lean` (`738` LoC)
  - `PNP/LinearAlgebraProofSystemCore.lean` (`3,412` LoC)
  - `PNP/BerkowitzNC2DeterminantCore.lean` (`2,981` LoC)
  - `PNP/HardMatrixIdentitiesIPS.lean` (`2,912` LoC)
  - `PNP/HardMatrixIdentitiesF2IPS.lean` (`1,570` LoC)
  - `PNP/HardMatrixIdentitiesERCore.lean` (`2,497` LoC)
  - `PNP/HardMatrixIdentitiesER.lean` (`1,958` LoC)
  - `PNP/HardMatrixIdentitiesIPSAndLA.lean` (`3,014` LoC)
  - `PNP/MatrixProofComplexityAtlas.lean` (`491` LoC)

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

See [`ARTIFACT_MAP.md`](ARTIFACT_MAP.md) for the exact 1-to-1 correspondence between definitions, theorems, and Lean declarations across all forty-one modules (`92,097` LoC, `19,301` audited declarations [`10,551` exported], `12,995` choice-free [`67.3%`], `19,116` computable [`99.04%`], `185` noncomputable, `0` `sorry`s, `0` custom axioms).

## Disclosure of AI Assistance

In accordance with open authorship norms, portions of the Lean 4 formalization and manuscript drafting were carried out with AI coding and writing assistants acting on Josh Liebow-Feeser's behalf under human architectural direction, theorem specification review, and automated Lean 4 kernel auditing (`Lean.collectAxioms`, zero `sorry`, zero custom axioms). All scientific claims and error accountability remain the author's responsibility.
