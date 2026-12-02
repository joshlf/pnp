# Algebraic Proof Complexity, Formula-vs.-Monomial Hierarchies, Multilinear Proofs, Non-Commutative Division Circuits, Modular Counting, Superlinear Bounds, Polynomial Factoring, Depth Chasms, Matrix Identities, and PIT Lower Bounds in Lean 4

- **Target Venues:** ITP / CPP / LICS / CCC / ECCC
- **Author:** Josh Liebow-Feeser (`hello@joshlf.com`)
- **Primary Lean 4 Modules (Published in `joshlf/pnp` at `60e8e06`, Lean `v4.34.0`):**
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
  - `PNP/BoundaryExpanderKCNFCore.lean` (`1,631` LoC)
  - `PNP/BSWWidthSizeAndExpanderRes.lean` (`1,320` LoC)
  - `PNP/PCRMultilinearizationCore.lean` (`1,795` LoC)
  - `PNP/PCRSizeDegreeTradeoff.lean` (`1,828` LoC)
  - `PNP/ExpanderCosetROperatorCore.lean` (`1,639` LoC)
  - `PNP/AlekhnovichRazborovExpanderPC.lean` (`2,405` LoC)
  - `PNP/ExpanderCNFProofComplexityAtlas.lean` (`738` LoC)
  - `PNP/LinearAlgebraProofSystemCore.lean` (`3,371` LoC)
  - `PNP/BerkowitzNC2DeterminantCore.lean` (`2,981` LoC)
  - `PNP/HardMatrixIdentitiesIPS.lean` (`2,912` LoC)
  - `PNP/HardMatrixIdentitiesF2IPS.lean` (`1,570` LoC)
  - `PNP/HardMatrixIdentitiesERCore.lean` (`2,497` LoC)
  - `PNP/HardMatrixIdentitiesER.lean` (`1,958` LoC)
  - `PNP/HardMatrixIdentitiesIPSAndLA.lean` (`3,014` LoC)
  - `PNP/MatrixProofComplexityAtlas.lean` (`491` LoC)
  - `PNP/SchwartzZippelAndPITCore.lean` (`1,414` LoC)
  - `PNP/AlgebraicNisanWigdersonHSG.lean` (`3,134` LoC)
  - `PNP/ValiantPermanentSelfReduce.lean` (`3,089` LoC)
  - `PNP/ValiantPermanentAssembly.lean` (`1,947` LoC)
  - `PNP/KabanetsImpagliazzoBmEvalCore.lean` (`849` LoC)
  - `PNP/KabanetsImpagliazzoWitnessIsolation.lean` (`2,754` LoC)
  - `PNP/KabanetsImpagliazzoPitUnSatCore.lean` (`2,875` LoC)
  - `PNP/KabanetsImpagliazzoPitVerifierCore.lean` (`3,096` LoC)
  - `PNP/KabanetsImpagliazzoPitStepCore.lean` (`1,851` LoC)
  - `PNP/KabanetsImpagliazzoPitVerifier.lean` (`1,602` LoC)
  - `PNP/KabanetsImpagliazzoShamirQBF.lean` (`2,049` LoC)
  - `PNP/KabanetsImpagliazzoShamirNEXP.lean` (`2,778` LoC)
  - `PNP/KabanetsImpagliazzoPITLowerBound.lean` (`409` LoC)
  - `PNP/PITDerandomizationBarrierAtlas.lean` (`505` LoC)
  - `PNP/NonCommutativeFormulaAndABPCore.lean` (`2,729` LoC)
  - `PNP/RazShpilkaDeterministicNCPIT.lean` (`1,891` LoC)
  - `PNP/NonCommutativeFormulaIPSAndEFSim.lean` (`2,512` LoC)
  - `PNP/LiTzameretWangEquivalenceAtlasCore.lean` (`2,802` LoC)
  - `PNP/LiTzameretWangWireGrid.lean` (`1,254` LoC)
  - `PNP/LiTzameretWangEABP.lean` (`1,067` LoC)
  - `PNP/LiTzameretWangVerify.lean` (`3,181` LoC)
  - `PNP/LiTzameretWangCertVerify.lean` (`2,323` LoC)
  - `PNP/LiTzameretWangEABPBridge.lean` (`3,278` LoC)
  - `PNP/LiTzameretWangFormulaVerify.lean` (`2,818` LoC)
  - `PNP/LiTzameretWangEquivalenceAtlas.lean` (`2,325` LoC)
  - `PNP/ModularCountingPrinciplesCore.lean` (`2,276` LoC)
  - `PNP/BIKPPNullstellensatzDesignCore.lean` (`1,564` LoC)
  - `PNP/BIKPPNullstellensatzDesignLB.lean` (`1,686` LoC)
  - `PNP/BIKPPAllPrimeAlgebraicIncomparability.lean` (`1,792` LoC)
  - `PNP/AC0ModPFregeCountingCore.lean` (`1,663` LoC)
  - `PNP/CountMV0Independence.lean` (`3,115` LoC)
  - `PNP/AC0ModPFregeCountingSeparations.lean` (`1,510` LoC)
  - `PNP/ModularCountingProofComplexityAtlas.lean` (`357` LoC)
  - `PNP/BaurStrassenReverseGradientCore.lean` (`2,140` LoC)
  - `PNP/StrassenDegreeGeometrySuperlinearLB.lean` (`3,495` LoC)
  - `PNP/MorgensternBoundedCoeffLinearLB.lean` (`1,275` LoC)
  - `PNP/AlgebraicGradientAndSuperlinearAtlas.lean` (`514` LoC)
  - `PNP/NullstellensatzInductionBoundsCore.lean` (`1,535` LoC)
  - `PNP/NullstellensatzInductionDegreeLB.lean` (`909` LoC)
  - `PNP/BCIPPebblingNSVsPCExponentialSep.lean` (`2,812` LoC)
  - `PNP/StaticVsDynamicAlgebraicAtlas.lean` (`432` LoC)
  - `PNP/MonicShiftAndMultiplicityElimCore.lean` (`1,879` LoC)
  - `PNP/MultivariateHenselFactorLifting.lean` (`2,256` LoC)
  - `PNP/KaltofenVPFactorClosureTheorem.lean` (`1,099` LoC)
  - `PNP/AlgebraicFactorClosureAtlas.lean` (`801` LoC)
  - `PNP/AlgebraicEquationalFregeDefs.lean` (`2,019` LoC)
  - `PNP/AlgebraicEquationalFregeCore.lean` (`3,481` LoC)
  - `PNP/GrigorievHirschPHPFormulaProof.lean` (`3,096` LoC)
  - `PNP/ExtendedPolynomialCalculusCore.lean` (`2,521` LoC)
  - `PNP/ExtendedPolynomialCalculusBridge.lean` (`2,807` LoC)
  - `PNP/ExtendedPolynomialCalculusZ3.lean` (`3,375` LoC)
  - `PNP/ExtendedPolynomialCalculusEquiv.lean` (`3,078` LoC)
  - `PNP/AlgebraicFormulaVsMonomialGrandAtlas.lean` (`1,533` LoC)
  - `PNP/SyntacticMultilinearCalculusCore.lean` (`3,464` LoC)
  - `PNP/RazTzameretMultilinearPHPCore.lean` (`3,219` LoC)
  - `PNP/RazTzameretMultilinearPHPProof.lean` (`2,164` LoC)
  - `PNP/MultilinearTseitinAndSeparations.lean` (`3,367` LoC)
  - `PNP/MultilinearAlgFregeSimulation.lean` (`1,020` LoC)
  - `PNP/MultilinearAlgebraicProofAtlas.lean` (`190` LoC)
  - `PNP/NonCommDivisionCircuitsCore.lean` (`2,830` LoC)
  - `PNP/HigmanLinearizationAndMatrixInvUB.lean` (`3,484` LoC)
  - `PNP/HrubesWigdersonMatrixInvFormulaLB.lean` (`2,558` LoC)
  - `PNP/NonCommDivisionAndCircuitAtlas.lean` (`2,728` LoC)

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

See [`ARTIFACT_MAP.md`](ARTIFACT_MAP.md) for the exact 1-to-1 correspondence between definitions, theorems, and Lean declarations across all 104 modules (`226,631` LoC, `52,590` audited declarations [`23,985` exported], `29,194` choice-free [`55.51%`], `51,773` computable [`98.45%`], `817` noncomputable, `0` `sorry`s, `0` custom axioms).

## Disclosure of AI Assistance

In accordance with open authorship norms, portions of the Lean 4 formalization and manuscript drafting were carried out with AI coding and writing assistants acting on Josh Liebow-Feeser's behalf under human architectural direction, theorem specification review, and automated Lean 4 kernel auditing (`Lean.collectAxioms`, zero `sorry`, zero custom axioms). All scientific claims and error accountability remain the author's responsibility.
