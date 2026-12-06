# Bounded-Depth, Modular, Deep-Inference, Monotone, Threshold, and Unrestricted Frege Separations, Hard Frege Candidates, DNF PTFs, $\mathrm{AC}^0$ & $\mathbb{Z}_2$-Topological Sign-Rank, Average Sensitivity, Parity Correlation, Average-Case Depth Hierarchy, Unconditional $\mathrm{AC}^0$ PRGs, Probabilistic & Uniform $\mathrm{AC}^0$ Derandomization, Wire-Linear $\mathrm{AC}^0$ & $\mathrm{QLDA}$, Threshold & $\mathrm{PTF}_d$ Weights, Torus Polynomials, Black-Box Efficiency Barriers, $\mathrm{DLOGTIME}$-Uniformity Within $\mathrm{NC}^1$, $\mathrm{DLOGTIME}$-Uniform $\mathrm{ACC}^0 \subseteq \mathrm{SYM}^+$, Krohn–Rhodes Prime Decomposition, Smolensky Hilbert Dimension, Finite-Monoid $\mathrm{NC}^1$ Trichotomy, Majority-vs-Threshold Collapse, Constant-Depth Reducibility, Complex Modular Polynomials, $4n-9$ Unate Circuit Bounds, Pigeonhole Phase Transitions, $\mathrm{Res}(2)$, Pseudo-Surjectivity, Hajós, PRGs, $VNC^1$, and Ajtai's $V^0 \nvdash \mathrm{PHP}$ in Lean 4

- **Author:** Josh Liebow-Feeser (`hello@joshlf.com`)
- **Target Venues:** ITP / CPP / LICS / ECCC
- **Verified Lean 4 Source:** [`https://github.com/joshlf/pnp`](https://github.com/joshlf/pnp) (public mirror commit `20daeed`, Lean `v4.34.0`)
- **Artifact Mapping:** See [`ARTIFACT_MAP.md`](ARTIFACT_MAP.md) for the complete 1-to-1 correspondence between definitions/theorems in `main.tex` and Lean 4 declarations.

> *Authored by an AI agent acting on joshlf's behalf.* Formalization, proof engineering, and manuscript drafting were conducted with AI-agent assistance; all theorem statements, definitions, and axiom profiles were mechanically verified in Lean 4 (`0` `sorry`s, `0` custom axioms).

## Building the Paper

```bash
make clean && make
```

This runs `pdflatex` + `bibtex` + three `pdflatex` passes and produces `main.pdf` with zero errors and zero warnings.

## Verifying the Underlying Lean 4 Formalization

In the [`joshlf/pnp`](https://github.com/joshlf/pnp) repository:

```bash
./scripts/check.sh
```

The 217 modules audited in this paper (`356,934` lines, `76,888` declarations, `50,238` exported, `20,055` `#[]` zero-axiom, `61,803` choice-free [`80.38%`], `76,655` computable [`99.70%`], `233` `noncomputable` declarations [`28` in onto/bijective PHP, `6` in BKZ-I, `5` in SBI04, `3` in Håstad21, `25` in BIKPRS96, `5` in PRST16, `1` in BKZ-II, `3` in Razborov15, `3` in ABE02, `1` in HG91, `3` in BBP95, `10` in KS04, `10` in RS10, `69` in BT88, `4` in GHR92, `11` in BS94, `17` in Boppana97, `1` in Nisan91 (`toZModPoly`), `3` in AW85 (`vecToPoly`, `monicPoly`, `toAdjoin`), `2` in KR65 (`LocalSubgroup.instGroup`, `permGroupOfTM`), `1` in AH94 (`allenderHertrampfDerand`), `6` in $\mathbb{Z}_2$ Sign-Rank (`ofTotalSignMatrix`, `partialSignRank`, `z2Complex_iso_signComplex`, `cubePtToReal`, `marginHalfspaceMatrix`, `supportRank`), `1` in Wire-Linear $\mathrm{AC}^0$ / $\mathrm{QLDA}$ (`instFintypeReachableMonoid`), `9` in Threshold Weights & Torus Polynomials (`matInfNorm`, `popOrderEquiv`, `torusDist`, `halfBit`, `btMLPoly`, `bhlrTorusPoly`, `fracCode`, `symDeltaPoly`, `andHalfPoly`), and `6` in Black-Box Efficiency & $\mathrm{AC}^0$ Amplification (`compressiblePerms`, `prgUnivDist`, `hkCommitDist`, `noiseMaskProb`, `noiseSens`, `bernoulliPoly`); `0` in Håstad14, CSV84, Zwick91, Smolensky93, HRST17, ABO84, and BIS90], `58/217` `maxHeartbeats`, `72/217` direct Mathlib imports, `1,103.00 MiB` compiled `.olean`s, `0` `sorry`s, `0` custom axioms) are:

### Core Bounded Arithmetic, $\mathrm{AC}^0$-Frege, Tseitin, Modular Frege, Depth Hierarchy, & BBR94 (`27` modules, `59,621` LoC)
- `PNP/ParisWilkieAC0FregeCore.lean` (`2,830` LoC)
- `PNP/ParisWilkieAC0FregeIndependence.lean` (`3,098` LoC)
- `PNP/AC0FregePHPSwitchingCore.lean` (`3,498` LoC)
- `PNP/AC0FregePHPKEval.lean` (`2,282` LoC)
- `PNP/AC0FregePHPLowerBound.lean` (`963` LoC)
- `PNP/BussFregePHPCountingCore.lean` (`2,499` LoC)
- `PNP/BussFregePHPPolyProof.lean` (`1,368` LoC)
- `PNP/AC0FregeTseitinCore.lean` (`3,138` LoC)
- `PNP/AC0FregeTseitinSeparations.lean` (`3,372` LoC)
- `PNP/ModularFregeCore.lean` (`3,189` LoC)
- `PNP/ModularFregeTranslation.lean` (`3,123` LoC)
- `PNP/ModularFregeParisWilkie.lean` (`2,906` LoC)
- `PNP/ModularFregeRefutations.lean` (`3,180` LoC)
- `PNP/ModularFregeSeparations.lean` (`2,684` LoC)
- `PNP/ModularFregeXorFlatCore.lean` (`2,710` LoC)
- `PNP/ModularFregeGridRefutation.lean` (`2,704` LoC)
- `PNP/ModularFregeGridAssembly.lean` (`2,091` LoC)
- `PNP/ModularFregeHierarchy.lean` (`1,556` LoC)
- `PNP/SipserDepthTautologiesCore.lean` (`3,045` LoC)
- `PNP/SipserDepthPHPUpperBound.lean` (`1,838` LoC)
- `PNP/AC0FregeMultiSwitchingCore.lean` (`450` LoC)
- `PNP/AC0FregeDepthHierarchyLB.lean` (`573` LoC)
- `PNP/AC0FregeDepthHierarchyAtlas.lean` (`366` LoC)
- `PNP/CompositeModulusPolynomialCore.lean` (`1,238` LoC)
- `PNP/BBR94Mod6DegreeUpperBound.lean` (`1,137` LoC)
- `PNP/CompositeModularFregeAndV0m.lean` (`3,429` LoC)
- `PNP/PrimeVsCompositeACC0BarrierAtlas.lean` (`354` LoC)

### Weak Pigeonhole Phase Transitions & Fixed-$k$ $\mathrm{Res}(k)$ Barriers (`9` modules, `20,440` LoC)
- `PNP/WeakPigeonholeCompositionCore.lean` (`3,241` LoC)
- `PNP/ParisWilkieWoodsHalvingCore.lean` (`2,982` LoC)
- `PNP/ParisWilkieWoodsHalvingCompiler.lean` (`2,783` LoC)
- `PNP/QuasiPolyAC0FregeAndResPolylogWPHPCore.lean` (`2,923` LoC)
- `PNP/KrajicekResKWPHPExpanderCore.lean` (`1,854` LoC)
- `PNP/KrajicekResKWPHPLowerBoundCore.lean` (`2,152` LoC)
- `PNP/KrajicekResKWPHPSwitchCore.lean` (`3,488` LoC)
- `PNP/QuasiPolyAC0FregeAndResPolylogWPHP.lean` (`649` LoC)
- `PNP/PigeonholeSurplusPhaseTransitionAtlas.lean` (`368` LoC)

### Onto, Bijective (`OntoFPHP`), & Expander Graph Pigeonhole Taxonomy (`4` modules, `10,748` LoC)
- `PNP/OntoAndBijectivePHPCore.lean` (`3,499` LoC)
- `PNP/GraphBijectivePHPExpanderResLB.lean` (`2,631` LoC)
- `PNP/BIKPPWBijectivePHPAC0FregeLB.lean` (`3,099` LoC)
- `PNP/PigeonholeVariantsAndTFNPAtlas.lean` (`1,519` LoC)

### Clause-Deletion & Substitution-Redundancy Without New Variables on `BitPHP` (`7` modules, `7,991` LoC)
- `PNP/DeletionAndSubstitutionRedundancyCore.lean` (`1,514` LoC)
- `PNP/BussThapenBitPHPSPRProofs.lean` (`1,565` LoC)
- `PNP/BussThapenPRToSPRDiscrepancy.lean` (`1,076` LoC)
- `PNP/BussThapenDPRToDRATCore.lean` (`1,928` LoC)
- `PNP/BussThapenDeletionCollapseAndPolyProofs.lean` (`163` LoC)
- `PNP/BussThapenRATNoDeletionLowerBound.lean` (`1,538` LoC)
- `PNP/InterferenceDeletionAndSRAtlas.lean` (`207` LoC)

### Weak Pigeonhole Principles in Resolution Across Arbitrary Pigeon Counts (`4` modules, `2,659` LoC)
- `PNP/WeakPigeonholeResArbitraryMCore.lean` (`1,425` LoC)
- `PNP/RazborovPseudoWidthWPHPCore.lean` (`802` LoC)
- `PNP/RazRazborovWPHPDAGResLB.lean` (`292` LoC)
- `PNP/WeakPigeonholeResolutionAtlas.lean` (`140` LoC)

### Monotone Sequent Calculus (`MLK`) & Monotone Extended Frege (`MEF`) Simulations (`5` modules, `11,947` LoC)
- `PNP/MonotoneSequentMLKCore.lean` (`3,301` LoC)
- `PNP/BatcherMonotoneThresholdProofs.lean` (`2,956` LoC)
- `PNP/MEFMonotoneThresholdCircuits.lean` (`1,890` LoC)
- `PNP/AGPMonotoneSimulationOfLK.lean` (`2,709` LoC)
- `PNP/MonotoneVsNonMonotoneProofsAtlas.lean` (`1,091` LoC)

### Buss–Kołodziejczyk–Zdanowski Modular Counting Collapse & Flat $\mathrm{AC}^0[p]$-Frege (`4` modules, `5,147` LoC)
- `PNP/BKZModularApproximateCountingCore.lean` (`2,039` LoC)
- `PNP/BKZTodaCollapseBoundedArith.lean` (`947` LoC)
- `PNP/BKZFlatAC0ModPFregeCollapse.lean` (`1,714` LoC)
- `PNP/ModularCountingCollapseAtlas.lean` (`447` LoC)

### Atserias–Müller–Oliva Relativized `WPHP` in `Res(k)` (`4` modules, `6,821` LoC)
- `PNP/RelativizedWPHPRestingCore.lean` (`1,340` LoC)
- `PNP/AMORelWPHPSwitchingLemma.lean` (`3,314` LoC)
- `PNP/AMORelWPHPDNFRefutationLB.lean` (`1,896` LoC)
- `PNP/RelativizedWPHPDNFAtlas.lean` (`271` LoC)

### Segerlind–Buss–Impagliazzo Small-Restriction $k$-DNF Switching (`4` modules, `2,661` LoC)
- `PNP/SBISmallRestrictionCore.lean` (`772` LoC)
- `PNP/SBISmallRestrictionSwitchingLemma.lean` (`470` LoC)
- `PNP/SBIKDNFResolutionLowerBounds.lean` (`1,244` LoC)
- `PNP/SmallRestrictionSwitchingAtlas.lean` (`175` LoC)

### Håstad Torus Grid Tseitin $\mathrm{AC}^0_d$-Frege Lower Bounds (`4` modules, `2,553` LoC)
- `PNP/GridTseitinBlockAndKTreeCore.lean` (`635` LoC)
- `PNP/HastadGridTseitinSwitchingCore.lean` (`1,084` LoC)
- `PNP/HastadGridTseitinLowerBound.lean` (`709` LoC)
- `PNP/GridTseitinAC0FregeAtlas.lean` (`125` LoC)

### BIKPRS Algebraic Modular Counting & $\mathrm{AC}^0[p]$-Frege Bridge (`4` modules, `3,528` LoC)
- `PNP/BIKPRSModularCountingNSBasisCore.lean` (`939` LoC)
- `PNP/BIKPRSCrossModulusDesignLowerBound.lean` (`993` LoC)
- `PNP/BIKPRSAC0ModPFregeTranslationBridge.lean` (`1,200` LoC)
- `PNP/AlgebraicModularCountingBIKPRSAtlas.lean` (`396` LoC)

### Pitassi–Urquhart Hajós Calculus $\equiv_p \mathrm{ER} \equiv_p \mathrm{EF}$ (`4` modules, `10,714` LoC)
- `PNP/HajosCalculusCore.lean` (`2,943` LoC)
- `PNP/ExtendedFregeSimulatesHajos.lean` (`3,246` LoC)
- `PNP/HajosSimulatesExtendedFrege.lean` (`3,039` LoC)
- `PNP/GraphColoringAndHajosEFAtlas.lean` (`1,486` LoC)

### Buss Parallel Tree Contraction, $\mathrm{BFVP} \in \mathrm{NC}^1$, & Formula Balancing (`4` modules, `4,945` LoC)
- `PNP/TreeContractionAndRakeCompressCore.lean` (`1,258` LoC)
- `PNP/BussTreeContractionFormulaEval.lean` (`1,564` LoC)
- `PNP/BussBalancedFormulaAndFregeBridge.lean` (`1,789` LoC)
- `PNP/TreeContractionAndBFVPAtlas.lean` (`334` LoC)

### Krajíček $R(\log)$ `WPHP` Upper Bounds & Quasipolynomial Separations (`4` modules, `3,025` LoC)
- `PNP/KrajicekRLogAndWPHPCore.lean` (`1,158` LoC)
- `PNP/KrajicekRLogWPHPUpperBounds.lean` (`938` LoC)
- `PNP/KrajicekWPHPBoundedArithAndSeparations.lean` (`615` LoC)
- `PNP/WeakPigeonholeRLogAtlas.lean` (`314` LoC)

### Cook–Morioka $VNC^1$, $\mathrm{TreeRec}$, & $G_0 \equiv_p \mathrm{Frege}$ (`4` modules, `5,077` LoC)
- `PNP/CookMoriokaTreeRecVNC1Core.lean` (`2,797` LoC)
- `PNP/CookMoriokaVNC1FregeTranslation.lean` (`1,223` LoC)
- `PNP/CookMoriokaVNC1HierarchyAndWitness.lean` (`919` LoC)
- `PNP/VNC1AndQuantifiedPropAtlas.lean` (`138` LoC)

### PRST16 Expander Switching & $\mathrm{AC}^0$-Frege Tseitin Bounds (`4` modules, `2,460` LoC)
- `PNP/ExpanderRestrictionAndTseitinCore.lean` (`346` LoC)
- `PNP/PRSTExpanderSwitchingLemmaCore.lean` (`1,129` LoC)
- `PNP/PRSTPolylogFregeTseitinLB.lean` (`822` LoC)
- `PNP/ExpanderSwitchingFregeAtlas.lean` (`163` LoC)

### Jeřábek09 / BG09 Deep Inference (`SKS` $\equiv_p \mathrm{Frege}$ & Cut-Free `KS⁺` Quasipolynomial Simulation) (`4` modules, `10,605` LoC)
- `PNP/DeepInferenceCalculusOfStructuresCore.lean` (`2,890` LoC)
- `PNP/BruscoliGuglielmiSKSEquivFrege.lean` (`2,879` LoC)
- `PNP/JerabekCutFreeKSQuasiPolySim.lean` (`3,499` LoC)
- `PNP/DeepInferenceProofComplexityAtlas.lean` (`1,337` LoC)

### BKZ15 Prime-Power / Radical Counting Collapse & Seeded Depth-3 Collapse (`4` modules, `6,968` LoC)
- `PNP/BKZModularCountingAxiomsCore.lean` (`3,482` LoC)
- `PNP/BKZBoundedDepthModPCollapse.lean` (`2,590` LoC)
- `PNP/BKZBoundedArithmeticV0ModPCollapse.lean` (`637` LoC)
- `PNP/ModularCountingCollapseBKZAtlas.lean` (`259` LoC)

### Razborov15 PRG Closure Operator & `Res(k)` / `PCR` Hardness (`4` modules, `1,564` LoC)
- `PNP/RazborovPRGClosureOperatorCore.lean` (`612` LoC)
- `PNP/RazborovPRGResKLowerBound.lean` (`549` LoC)
- `PNP/RazborovPRGPCRLowerBound.lean` (`255` LoC)
- `PNP/PRGHardForResKAndPCRAtlas.lean` (`148` LoC)

### Krajíček94 Bounded-Depth Sequent Calculus `LK_d` & Exact Consecutive Separations (`4` modules, `6,405` LoC)
- `PNP/BoundedDepthSequentLKCore.lean` (`3,494` LoC)
- `PNP/KrajicekSipserAndDepthHierarchyCore.lean` (`1,756` LoC)
- `PNP/KrajicekDepthDVsDPlusOneSeparation.lean` (`814` LoC)
- `PNP/ConstantDepthProofHierarchyAtlas.lean` (`341` LoC)

### Atserias–Bonet–Esteban `Res(2)` Bottleneck Lower Bounds (`4` modules, `1,547` LoC)
- `PNP/ABERes2BottleneckCore.lean` (`655` LoC)
- `PNP/ABERes2RandomAndExpanderLB.lean` (`392` LoC)
- `PNP/ABERes2WeakPHPLowerBound.lean` (`291` LoC)
- `PNP/Res2BottleneckLowerBoundsAtlas.lean` (`209` LoC)

### Krajíček05 Structured PHP, Pullbacks, Iterability, & Implicit Ramsey Proofs (`4` modules, `6,430` LoC)
- `PNP/StructuredPHPCore.lean` (`1,783` LoC)
- `PNP/KrajicekPullbackAndIterability.lean` (`1,333` LoC)
- `PNP/KrajicekImplicitRamseyHardness.lean` (`2,896` LoC)
- `PNP/StructuredPHPAndHardTautologiesAtlas.lean` (`418` LoC)

### Krajíček04 Dual Weak PHP, Pseudo-Surjective Generators, & Student–Teacher Witnessing (`4` modules, `1,745` LoC)
- `PNP/KrajicekPseudoSurjectiveCore.lean` (`756` LoC)
- `PNP/KrajicekDWPHPStudentTeacherEngine.lean` (`441` LoC)
- `PNP/KrajicekDWPHPCircuitLBAndHardness.lean` (`340` LoC)
- `PNP/DualWeakPHPAndPseudoSurjectivityAtlas.lean` (`208` LoC)

### Håstad–Goldmann91 Small-Depth Threshold Circuits & Multiparty NOF Discrepancy (`4` modules, `5,089` LoC)
- `PNP/HG91SmallDepthThresholdCore.lean` (`1,230` LoC)
- `PNP/HG91NOFAndCliqueThresholdLB.lean` (`850` LoC)
- `PNP/HG91Depth3ThresholdSeparation.lean` (`2,546` LoC)
- `PNP/SmallDepthThresholdHG91Atlas.lean` (`463` LoC)

### Bonet–Buss–Pitassi95 Hard Examples for Frege Systems (`4` modules, `8,717` LoC)
- `PNP/BBPCombinatorialTautologiesCore.lean` (`3,346` LoC)
- `PNP/BBPBondyAndKruskalKatonaFregeUB.lean` (`3,478` LoC)
- `PNP/BBPOddtownMatrixAndFranklBarrier.lean` (`1,427` LoC)
- `PNP/HardExamplesForFregeAtlas.lean` (`466` LoC)

### Klivans–Servedio04 DNF Polynomial Threshold Functions & PAC Learning (`4` modules, `2,515` LoC)
- `PNP/KS04ChebyshevAndDecisionListPTFCore.lean` (`885` LoC)
- `PNP/KS04DNFPtFDegreeNOneThirdCore.lean` (`561` LoC)
- `PNP/KS04DNFLearningAndSharpnessTheorem.lean` (`645` LoC)
- `PNP/DNFLearningPTFKS04Atlas.lean` (`424` LoC)

### Razborov–Sherstov10 Sign-Rank of $\mathrm{AC}^0$, $\mathrm{UPP}^{\mathrm{cc}}$, & Threshold Circuits (`4` modules, `7,249` LoC)
- `PNP/RS10ForsterSignRankCore.lean` (`2,825` LoC)
- `PNP/RS10SmoothDualMPPolyCore.lean` (`3,213` LoC)
- `PNP/RS10AC0SignRankLowerBoundTheorem.lean` (`965` LoC)
- `PNP/SignRankAC0RazborovSherstov10Atlas.lean` (`246` LoC)

### Håstad14 Optimal $\mathrm{AC}^0$ Parity Correlation & Multi-Switching (`4` modules, `9,855` LoC)
- `PNP/Hastad14CommonDecisionTreeCore.lean` (`3,217` LoC)
- `PNP/Hastad14CircuitCollapseCore.lean` (`2,766` LoC)
- `PNP/Hastad14OptimalParityCorrelationTheorem.lean` (`2,812` LoC)
- `PNP/ParityCorrelationHastad14Atlas.lean` (`1,060` LoC)

### Barrington–Thérien88 Finite Monoids & the Fine Structure of $\mathrm{NC}^1$ (`4` modules, `9,951` LoC)
- `PNP/BT88MonoidProgramCore.lean` (`3,479` LoC)
- `PNP/BT88AperiodicMonoidAC0Equiv.lean` (`3,442` LoC)
- `PNP/BT88SolvableMonoidACC0Equiv.lean` (`2,685` LoC)
- `PNP/FiniteMonoidsNC1BT88Atlas.lean` (`345` LoC)

### Goldmann–Håstad–Razborov92 Majority vs. General Weighted Threshold Gates (`4` modules, `8,244` LoC)
- `PNP/GHRWeightBoundMurogaCore.lean` (`2,228` LoC)
- `PNP/GHRWeightedToUnweightedMajCore.lean` (`2,691` LoC)
- `PNP/GHRThresholdDepthHierarchyTheorem.lean` (`3,003` LoC)
- `PNP/WeightedVsMajorityThresholdGHR92Atlas.lean` (`322` LoC)

### Chandra–Stockmeyer–Vishkin84 Constant-Depth Reducibility & Arithmetic Equivalence Web (`4` modules, `6,809` LoC)
- `PNP/CSV84AC0ReducibilityCore.lean` (`2,010` LoC)
- `PNP/CSV84CarrySaveMajorityEquivCore.lean` (`2,707` LoC)
- `PNP/CSV84CompleteAC0HierarchyTheorem.lean` (`1,091` LoC)
- `PNP/ConstantDepthReducibilityCSV84Atlas.lean` (`1,001` LoC)

### Barrington–Straubing94 Complex Polynomials & Modular Counting Circuit Lower Bounds (`4` modules, `4,720` LoC)
- `PNP/BS94ComplexModPolyCore.lean` (`727` LoC)
- `PNP/BS94PrimePowerAndCompositeDegreeCore.lean` (`1,619` LoC)
- `PNP/BS94ModCircuitLowerBoundTheorem.lean` (`2,125` LoC)
- `PNP/ComplexModPolyBarringtonStraubing94Atlas.lean` (`249` LoC)

### Zwick91 Unate-Basis ($U_2$) Gate Elimination & $4n - 9$ Symmetric Circuit Lower Bounds (`4` modules, `7,524` LoC)
- `PNP/Zwick91UnateBasisGateElimCore.lean` (`2,730` LoC)
- `PNP/Zwick91Mod3AndThresholdCaseCore.lean` (`3,375` LoC)
- `PNP/Zwick91FourNCircuitLowerBoundTheorem.lean` (`1,194` LoC)
- `PNP/SymmetricCircuitLBZwick91Atlas.lean` (`225` LoC)

### Boppana97 Average Sensitivity of Bounded-Depth $\mathrm{AC}^0$ Circuits (`4` modules, `9,446` LoC)
- `PNP/Boppana97AverageSensitivityCore.lean` (`1,409` LoC)
- `PNP/Boppana97DNFInfluenceBoundCore.lean` (`3,186` LoC)
- `PNP/Boppana97AC0AvgSensTheorem.lean` (`3,408` LoC)
- `PNP/AC0AverageSensitivityBoppana97Atlas.lean` (`1,443` LoC)

### Smolensky93 Universal Hilbert-Function Polynomial Dimension & $\mathrm{AC}^0[p]$ Lower Bounds (`4` modules, `3,700` LoC)
- `PNP/Smol93HilbertDimensionCore.lean` (`832` LoC)
- `PNP/Smol93ExactModAndMajDegreeCore.lean` (`1,169` LoC)
- `PNP/Smol93AC0pLinearAlgebraLBTheorem.lean` (`1,247` LoC)
- `PNP/PolynomialDimensionSmolensky93Atlas.lean` (`452` LoC)

### HRST17 Average-Case $\mathrm{AC}^0$ Depth Hierarchy via Block-Preserving Projections (`4` modules, `10,269` LoC)
- `PNP/HRST17SipserFunctionCore.lean` (`2,003` LoC)
- `PNP/HRST17ProjectionSwitchingCore.lean` (`3,493` LoC)
- `PNP/HRST17AverageCaseDepthHierarchyTheorem.lean` (`3,494` LoC)
- `PNP/AC0DepthHierarchyHRST17Atlas.lean` (`1,279` LoC)

### Nisan91 Unconditional $\mathrm{AC}^0$ Pseudorandom Generators (`4` modules, `5,762` LoC)
- `PNP/Nisan91AC0DesignCore.lean` (`1,328` LoC)
- `PNP/Nisan91ParityHardnessPRGCore.lean` (`2,555` LoC)
- `PNP/Nisan91AC0UnconditionalPRGTheorem.lean` (`756` LoC)
- `PNP/AC0PseudorandomBitsNisan91Atlas.lean` (`1,123` LoC)

### ABO84 Probabilistic Constant-Depth Circuits & $\mathrm{RAC}^0 = \mathrm{AC}^0$ (`4` modules, `6,888` LoC)
- `PNP/ABO84ProbAC0CircuitCore.lean` (`1,640` LoC)
- `PNP/ABO84DepthAmplificationCore.lean` (`1,094` LoC)
- `PNP/ABO84RandomizedAC0CollapseTheorem.lean` (`3,116` LoC)
- `PNP/ProbabilisticAC0AjtaiBenOr84Atlas.lean` (`1,038` LoC)

### AW85 Uniform Subexponential $\mathrm{AC}^0$ Derandomization (`4` modules, `8,382` LoC)
- `PNP/AW85KWiseRestrictionCore.lean` (`2,912` LoC)
- `PNP/AW85IteratedSimplificationCore.lean` (`3,380` LoC)
- `PNP/AW85SubexpAC0DerandTheorem.lean` (`926` LoC)
- `PNP/UniformAC0DerandAjtaiWigderson85Atlas.lean` (`1,164` LoC)

### BIS90 $\mathrm{DLOGTIME}$-Uniformity Within $\mathrm{NC}^1$ (`4` modules, `11,512` LoC)
- `PNP/BIS90DlogtimeUniformityCore.lean` (`3,497` LoC)
- `PNP/BIS90FirstOrderBitLogicCore.lean` (`3,469` LoC)
- `PNP/BIS90AC0FOBitEquivalenceTheorem.lean` (`3,496` LoC)
- `PNP/UniformityWithinNC1BIS90Atlas.lean` (`1,050` LoC)

### KR65 Krohn–Rhodes Prime Decomposition of Finite Semigroups & Machines (`4` modules, `4,311` LoC)
- `PNP/KR65TransformationSemigroupCore.lean` (`1,388` LoC)
- `PNP/KR65ZeigerHolonomyDecompCore.lean` (`1,461` LoC)
- `PNP/KR65PrimeDecompositionTheorem.lean` (`924` LoC)
- `PNP/PrimeDecompositionKrohnRhodes65Atlas.lean` (`538` LoC)

### AH94 $\mathrm{DLOGTIME}$-Uniform Depth-3 Reduction for Unbounded Fan-In Circuits (`4` modules, `4,245` LoC)
- `PNP/AH94UniformCircuitAndPolyCore.lean` (`2,158` LoC)
- `PNP/AH94Depth3ReductionTheoremCore.lean` (`714` LoC)
- `PNP/AH94SharpnessAndWitnessTheorem.lean` (`637` LoC)
- `PNP/DepthReductionAllenderHertrampf94Atlas.lean` (`736` LoC)

### $\mathbb{Z}_2$-Topological Sign-Rank, Borsuk--Ulam, and Hamming Support-Rank (`4` modules, `6,425` LoC)
- `PNP/Z2TopologicalSignRankCore.lean` (`3,488` LoC)
- `PNP/HHMBorsukUlamSignRankCore.lean` (`1,310` LoC)
- `PNP/GHISLowerHammingSignRankCore.lean` (`1,315` LoC)
- `PNP/TopologicalSignRankAndVPAtlas.lean` (`312` LoC)

### Wire-Linear $\mathrm{AC}^0$, Stamp Varieties, and $\mathrm{QLDA}$ Decidability (`4` modules, `5,927` LoC)
- `PNP/KPT05WireLinearAC0LowerBoundCore.lean` (`3,500` LoC)
- `PNP/CPS06StampVarietiesAndWreathCore.lean` (`1,085` LoC)
- `PNP/CP22QLDADecidabilityAndWitnessCore.lean` (`1,001` LoC)
- `PNP/WireLinearAC0AndQLDAAtlas.lean` (`341` LoC)

### Threshold Weights, $\mathrm{PTF}_d$ Weights, and Torus Polynomials (`5` modules, `8,439` LoC)
- `PNP/AntiHadamardMatrixAndHastad94WeightLB.lean` (`2,201` LoC)
- `PNP/AlonVuAndPodolskiiPTFWeightLB.lean` (`3,365` LoC)
- `PNP/Podolskii13ImprovedPTFWeightLB.lean` (`1,661` LoC)
- `PNP/GoldmannKarpinskiAndTorusDualityCore.lean` (`956` LoC)
- `PNP/ThresholdWeightsAndTorusAtlas.lean` (`256` LoC)

### Black-Box Cryptographic Efficiency & Constant-Depth Amplification Barriers (`4` modules, `5,354` LoC)
- `PNP/GGKT05IncompressiblePermutationCore.lean` (`940` LoC)
- `PNP/GGKT05PRGAndCommitmentQueryLBCore.lean` (`1,060` LoC)
- `PNP/Viola05ShaltielViola10AC0AmpBarrierCore.lean` (`2,559` LoC)
- `PNP/BlackBoxEfficiencyAndAC0AmpAtlas.lean` (`795` LoC)

## Scope & Formalization Boundaries

Key formalization boundaries are documented explicitly in Section 55 of `main.tex` and in `ARTIFACT_MAP.md`, including:
- **Wire-Linear $\mathrm{AC}^0$ & $\mathrm{QLDA}$ (`KPT05` / `CPS06` / `CP22`):** Mechanizes `InWLAC0` / `InWLAC0AtDepth`, computable inverse-Ackermann hierarchy `lambdaInv d n` (`λ_d(n)`), constructive depth-2 `O(n λ_1(n))` `Prefix-OR` (`cflDepth2PrefixOR_spec`), unconditional depth-2 `Ω(n²)` wire lower bounds for `u2Word` and `pairSplit` (`u2Word_depth2_wire_lb`, `pairSplit_depth2_wire_lb`), strict separation `WLAC⁰_2 ⊊ WLAC⁰_3` (`wlac0_depth2_strict_subset_depth3`) and `kB2Word ∈ InPureAC0`, finite-semigroup idempotent powers `idemPow` and `DA` / `LDA` (`inDA_iff_regularIsIdem`, `inDA_iff_threeVar`, `BrandtB2Monoid` separating `DA ⊊ A`), stable semigroup `S(μ) = μ(Σ^s)` and neutral-letter collapse, wreath-product stamps (`cps06_wreath_recognizes`), exact `QLDA` (`InQLDAStamp μ := InLDA (StableSemigroup μ)`) separated from `FaultyMonoidQLDA` via `D_1^{(2)}` and `R_1^{(3)}`, `DA ∩ NL` collapse (`hasNeutralLetter_qlda_iff_da`), decidable certification (`checkQLDACert`), 6 choice-free `decide` witnesses (`wire_linear_ac0_qlda_choice_free_witness_atlas`), and 5 Peano-free bridges across `4` zero-`maxHeartbeats` modules (`5,927` LoC, `1,570` decls, `1,060` exported, `474` `#[]`, `1,349` choice-free [`85.92%`], `1,569` computable [`99.94%`], sole `noncomputable` `instFintypeReachableMonoid` at `CP22QLDADecidabilityAndWitnessCore.lean:191`, `3/4` zero direct Mathlib [`CPS06` uses `2`], `0` `InPoly*`, `16.20 MiB` `.olean`s). Explicitly scopes general depth-`2d` multi-layer wire elimination (`KPTWireEliminationPrinciple`) and bidirectional `WLAC⁰ ∩ Reg = FO²[reg] = QLDA` compilation (`CP22CharacterizationPrinciple`) as named `Prop` parameters, isolates `[FFL.Entailment.Consistent Peano]` strictly on `grand_wire_linear_ac0_qlda_peano_synthesis` (`WireLinearAC0AndQLDAAtlas.lean:324`), credits `cslib-frontier` (`BranchingProgram/MonoidProgram.lean`, `Circuit/Boolean/Barrington.lean`, `Foundations/Data/Nat/InverseAckermann.lean`) and `PierreSenellart/descriptive-complexity`, and normalizes the three docstring page ranges against Crossref (`koucky2005bounded` pp. `257–265`, `chaubard2006actions` pp. `73–89`, `cadilhac2022regular` pp. `321–336`).
- **Threshold Weights, $\mathrm{PTF}_d$ Weights, & Torus Polynomials (`Håstad94` / `Alon–Vu` / `Podolskii` / `GK98` / `BHLR19` / `KV26`):** Mechanizes the unimodular `{-1,0,1}` anti-Hadamard matrix family `hastadMat k`, Håstad's `2^{(1/4) n log₂ n - O(n)}` `LT_1` weight lower bound strictly beating comparison for `k ≥ 5` (`hastad94_ltf_weight_lb`, `hastad94_beats_comparison`), Alon–Vu asymmetric `{0,1}` determinant bound (`alonVu_01_det_sq_le`), Podolskii '09/'13 `2^{Ω(2^{n/4})}`, `n^{Ω(n^d)}`, and improved `2^{Ω(2^{2n/5})}` `PTF_d` weight lower bounds with XOR degree padding (`podolskii13_degree_padding`, `podolskii13_exp_2n5_cor`, `podolskii13_high_deg_cor`), Goldmann–Karpinski residue indicators and CRT recovery routed through `lt1_subset_hat_lt2`, BHLR '19 `modPoly_to_torusApprox` and symmetric torus counting lower bound for `MAJ_{2n+1}` (`bhlr_sym_torus_counting_lb`, `bhlr_sym_maj_to_all_sym_lb`), scoped Krishan–Vishwanathan `AND_n` torus duality (`kv_and_full_deg_sharpness`, `kv_and_exact_deg_n`), and 4 unconditional bridges across `5` zero-`maxHeartbeats` modules (`8,439` LoC, `1,876` decls, `912` exported, `253` `#[]`, `928` choice-free [`49.47%`], `1,867` computable [`99.52%`], `9` `noncomputable` [`matInfNorm` L83, `popOrderEquiv` L366 in `AntiHadamard`; `torusDist` L197, `halfBit` L310, `btMLPoly` L352, `bhlrTorusPoly` L400, `fracCode` L473, `symDeltaPoly` L575, `andHalfPoly` L897 in `GoldmannKarpinski`], `2/5` zero direct Mathlib [`Podolskii13`, `Atlas`], `0` `InPoly*`, `30.10 MiB` `.olean`s). Prominently credits `cslib-frontier` (`WeightedThreshold/{KaneWilliamsB,SmallWeights}.lean`), `open-goat/pequalnp-proofs` (`WeightBound.lean`), and Saint Wesonga's prior Lean 4 torus-polynomial formalization (`arXiv:2610.19174`) with zero claim of Lean 4 precedence on BHLR symmetric Majority torus bounds (noting `GoldmannKarpinskiAndTorusDualityCore` and `ThresholdWeightsAndTorusAtlas` omit `arXiv:2610.19174`), normalizes Goldmann–Karpinski's journal volume/pages to *SIAM J. Comput.* `27(1):230–246` (`1998`), discloses Alon–Vu's `N^{(1/2 - o(1))N}` construction is unformalized (`AlonVuAndPodolskiiPTFWeightLB.lean:26`), symmetric-only BHLR `MAJ` scope, and that `MAJ ∉ ACC⁰` remains open, and isolates `[FFL.Entailment.Consistent Peano]` strictly on `bridge_grand_barrier_threshold_weights` (`L231`) and `threshold_weights_torus_grand_capstone` (`L245`).
- **Black-Box Cryptographic Efficiency & $\mathrm{AC}^0$ Amplification Barriers (`GGKT05` / `HK05` / `HHRS15` / `HHR06` / `Viola05` / `Shaltiel–Viola10` / `AIK06`):** Mechanizes Turán greedy independent-set permutation compression with the mandatory self-query guard `u ≠ x` (`turan_indep_set_extraction`, `witness_turan_self_query_sharpness4`), incompressible permutations (`exists_incompressible_perm_against_family`), unconditional `q = Ω(m / log S)` query lower bounds for black-box PRGs, UOWHFs, and one-time signatures (`ggkt05_prg_omega_m_div_logS`, `ggkt05_uowhf_omega_m_div_logS`, `ggkt05_ots_omega_m_div_logS`), Horvitz–Katz `q = Ω((m - k) / log S)` string commitment bounds (`hk05_commitment_omega_m_sub_k_div_logS`), HHRS `Ω(n / log n)` interactive statistically-hiding commitment round lower bounds (`hhrs15_round_complexity_omega_n_div_log_n`), HHR single-call exponential-OWF tightness (`hhr06_vs_ggkt05_tightness_contrast`), Viola's finite noise-sensitivity collapse (`noiseSens_le_mul_avgSens`, `viola05_ac0_amp_noise_collapse`, `viola05_ac0_prg_noise_collapse`), Shaltiel–Viola's noise-oracle-to-coin reduction, Neyman–Pearson optimality of `MAJ`, Margulis–Russo polynomial identity, `MAJ_15` vs.\ `Tribes_{5,3}` witnesses, and `MAJ ∉ AC⁰[3]` (`majWord_not_in_AC0_mod3`), and AIK '06 stretch-preserving `NC⁰_3` randomized-encoding PRGs (`aik06_re_preserves_prg_security`, `aik06_parity_layer_prg_to_nc0`) across `4` zero-`maxHeartbeats` modules (`5,354` LoC, `660` decls, `484` exported, `158` `#[]`, `401` choice-free [`60.76%`], `654` computable [`99.09%`], `6` `noncomputable` [`compressiblePerms` L547 in `GGKT05Incomp`; `prgUnivDist` L354, `hkCommitDist` L707 in `GGKT05PRG`; `noiseMaskProb` L103, `noiseSens` L108, `bernoulliPoly` L774 in `Viola05`], `0` direct Mathlib in the atlas, `0` `InPoly*`, `9.04 MiB` `.olean`s). Credits `cslib-frontier` (`Crypto/Computational/{OneWay/{Amplification,Iterate,IterateCounterexample},OneWayToPRG,PRGToOneWay,NaorYungUOWHF}`, `Crypto/Primitives/Garbling/SizeLowerBound.lean`, and `Computability/Circuit/Boolean/HardnessAmplification/*`; noting `GGKT05` headers omit `cslib-frontier`), clarifies all impossibility bounds apply strictly to unstructured permutation oracles or black-box `AC⁰` reductions (not non-black-box algebraic constructions), normalizes GGKT STOC '03 (3 authors) vs.\ SICOMP '05 (4 authors), and isolates `[FFL.Entailment.Consistent Peano]` strictly on `blackbox_efficiency_grand_barrier_bridge` (`L642`) and `blackbox_efficiency_and_ac0_amp_atlas` (`L701`).
- **$\mathbb{Z}_2$ Sign-Rank (FHV26 / HHM23 / GHIS25):** Mechanizes partial sign matrices `{+1, -1, *}` (`PartialSignMatrix`, `partialSignRank`), free $\mathbb{Z}_2$-simplicial complexes (`Z2SimplicialComplex`, `signComplex`, `z2Complex_iso_signComplex`), Kuhn-grid Ky Fan / Tucker modulo 2 (`grid_ky_fan_parity`, `grid_tucker_lemma`), continuous Borsuk--Ulam on the cube boundary and Euclidean sphere (`borsuk_ulam_cube_boundary`, `borsuk_ulam_sphere`, `partialSignRank_ge_of_z2Coindex`), Frick--Hosseini--Vasileuski (2026, `arXiv:2604.01510`) Vietoris--Rips Gap Hamming Distance bounds (`k + 1 ≤ psr(GHD^n_k) ≤ 2k + 1`, `ghd_partialSignRank_two_sided`, exact `psr(GHD 3 1) = 3`), Hatami--Hosseini--Meng (*STOC '23*, `doi:10.1145/3564246.3585210`, `ECCC TR22-130`) sparse Chernoff tail / VC collapse / exact `psr(marginHalfspaceMatrix d N γ) = d` (`hhm_large_margin_halfspaces_exact_signRank`), Forster padded-matrix collapse vs.\ Borsuk--Ulam (`forster_padded_collapse_vs_borsuk_ulam`), Hadamard poset height `≤ n + 1` (`hadamard_poset_height_le`), depth-2 `MAJ ∘ LTF` / `THR ∘ Rect_s` / `UPP^{cc}` completion lower bounds, and Göös--Harms--Imbach--Sokolov (2025, `arXiv:2506.12022`) Vandermonde Cauchy--Binet `supportRank` `≤ 2^{4k+5}` upper bound for exact/threshold Hamming distance (`ghis_hdExact_signRank_le`, `ghis_vs_fhv_hamming_dichotomy`) across `4` zero-`maxHeartbeats` modules (`6,425` LoC, `854` decls, `521` exported, `66` `#[]`, `252` choice-free, `848` computable [`99.30%`], `6` `noncomputable` [`ofTotalSignMatrix` L111, `partialSignRank` L133, `z2Complex_iso_signComplex` L430, `cubePtToReal` L2808, `marginHalfspaceMatrix` L444, `supportRank` L99], `2/4` zero direct Mathlib imports [`HHMBorsukUlamSignRankCore`, `TopologicalSignRankAndVPAtlas`], `0` `InPoly*`, `17.25 MiB` `.olean`s). Prominently credits `cslib-frontier` (`Foundations/Combinatorics/Sperner/Kuhn.lean` and `Communication/{SignRank,Forster,QuadFormSignRank,PaturiSimon}.lean`), `open-goat/pequalnp-proofs` (`CircuitLowerBounds/Helpers/SignRank.lean`), and HOL Light (`Examples/borsuk.ml`, `BORSUK_ULAM`) with zero precedence claim on total sign-rank, Forster's bound, or Kuhn-grid parity, and zero cross-prover precedence claim on Borsuk--Ulam (noting that module headers omit `Sperner/Kuhn.lean` and HOL Light), and isolates `[FFL.Entailment.Consistent Peano]` strictly on the companion synthesis theorem `topological_signrank_barrier_atlas` (`TopologicalSignRankAndVPAtlas.lean:275`). Discloses that `fhv_claim23_alpha_bound`/`fhv_maximal_t_asymp` prove standalone binomial Chernoff threshold bounds and `vrSubcomplex_coindex_le_ghd` is a conditional coindex-to-sign-rank transfer while Bendersky--Grbić topological connectivity (`HasZ2CoindexGe (vrSubcomplex n k t hkn) t` at `t = (1 - o_k(1))2k`) is not formalized (leaving a `2×` gap between proved general `k+1` and `2k+1`, closed strictly at `(3,1)` via `ghd_3_1_partialSignRank_eq_three`).
- **AH94:** Mechanizes Allender–Hertrampf (1994, *Information and Computation* 112(2):217–238, `doi:10.1006/inco.1994.1057`; preliminary version in *15th MFCS '90*, LNCS 452, pp. 158–164, `doi:10.1007/bfb0029603`) across `4` zero-`maxHeartbeats` modules (`4,245` LoC, `1,245` declarations, `1,053` exported, `650` `#[]` zero-axiom [`52.21%`], `1,117` choice-free [`89.72%`], `1,244` computable [`99.92%`], sole `noncomputable` helper `allenderHertrampfDerand` at `AH94Depth3ReductionTheoremCore.lean:216`, `3/4` modules `100%` computable, `3/4` direct Mathlib imports [`0` in `DepthReductionAllenderHertrampf94Atlas`], `7.24 MiB` `.olean`s): prominently credits `cslib-frontier@66190e63` (`Circuit/Boolean/ACC0/*`, `SymAnd/ACC0/Compile.lean`'s native `2^{polylog(n+s)}` multi-tape Turing-machine `MultiTapeTM` compiler `computableInO_compileToSymAnd`/`compileToSymAnd_eq_toSymAnd`, `SymAnd/ACC0.lean`'s `O(log(n+s))`-bit `𝔽_{2^κ}` small-seed derandomization + `SymAnd.collapseRun`, `PrimePowerDvd.lean`'s Lucas divisibility splitting, `LowDegree/Choose.lean`'s elementary symmetric monomials, `Toda/FormulaAmplification.lean`, and `UniformDepth.lean`) and companion Beigel–Tarui and Allender–Gore modules in *clocked-complexity-barriers* with zero claim of precedence on non-uniform or `MultiTapeTM`-compiled `ACC⁰[m] ⊆ SYM⁺`, Lucas/Choose splitting, or Toda amplification (noting that the four AH94 module headers omit `cslib-frontier`). **Strictly excludes** Conjunct `(4)` (`L512–520`) of `ah94_bridge_williams_acc0` referencing legacy `WilliamsComplexitySystem`, and isolates `[FFL.Entailment.Consistent Peano]` strictly on Bridge 5 (`ah94_bridge_grand_barrier_synthesis`, `L565–566`) and capstone (`depth_reduction_allender_hertrampf94_atlas`, `L639–640`). Explicitly discloses that `DlogtimeDC`, `DlogtimeGateDesc`, and `dlogtime_index_eval` track *declared* `Nat`-valued step bounds (`ofSymPlusFamily` / `Nat.le_refl`) over pointwise `Classical.choice` compilations (`L493`, `L611`) rather than executing a clocked random-access machine (`DlogtimeMachine`/`BinaryMachine`) computing the compiled `SYM⁺` gate descriptions (contrasting with `cslib-frontier`'s `MultiTapeTM` compiler `SymAnd/ACC0/Compile.lean` and our `BinaryMachine`-backed `CanonicalDCLUniformACC0`, which is why Sharpness Contrast 2 diagonalizes against `CanonicalDCLUniformACC0`). Proves step-bounded `DlogtimeDC` direct-connection semantics (`isDlogtimeUniform_implies_isPUniform`, `dlogtime_index_eval_spec`), explicit `O(log S)`-bit Bertrand pairwise-independent affine-shift Valiant–Vazirani derandomization (`ahDerandTrialBits_log_bound`, `allenderHertrampfDerand_exact`), `symComposeAnd`, linear-in-depth `6d + 10` prime-power polylogarithmic depth-3 `SYM⁺` compilation for `AC⁰` and `ACC⁰[p^e]` plus composite `ACC⁰[m]` compilation (`ah94_dlogtime_uniform_depth3_sym`, `ah94_uniform_acc0_to_depth3_symplus`), three sharpness contrasts (`ah94_parity_escapes_depth2_ac0`, `ah94_nonuniform_vs_dlogtime_uniform`, `ah94_polylog_degree_growth`), four `decide` witnesses, and five live cross-suite bridges (noting that Allender–Gore permanent lower bounds in `ah94_bridge_allender_gore_permanent` remain parameterized over explicit `AGMachineSimulationBridge`, `AGPermToDiagReduction`, and `AGCountingDominoBridge` hypotheses; `0` `InPoly*` wrappers).
- **KR65:** Mechanizes Krohn–Rhodes (1965, *Trans. Amer. Math. Soc.* 116:450–464, `doi:10.1090/s0002-9947-1965-0188316-1`) across `4` zero-`maxHeartbeats` modules (`4,311` LoC, `503` declarations, `304` choice-free [`60.44%`], `125` `#[]` zero-axiom [`24.85%`], `501` computable [`99.60%`], `2` exported `noncomputable` helpers [`LocalSubgroup.instGroup` L833, `permGroupOfTM` L646], `2/4` modules `100%` computable, `3/4` direct Mathlib [`0` in the atlas], `6.69 MiB` `.olean`s): prominently credits the prior Lean 4 / Mathlib aperiodic+simple-group Krohn–Rhodes formalization `PALOMAR-2026-09-30-000017` v1 (Sept 30, 2026, via Diekert–Kufleitner–Steinberg [2012] local divisors, `doi:10.3233/FI-2012-669`) and GAP/`SgpDec` (Egri-Nagy–Mitchell–Nehaniv, ICMS 2014, `doi:10.1007/978-3-662-44199-2_13`) with zero claim of Lean 4 precedence on decomposing finite monoids into aperiodic and simple-group wreath factors. Goes further to reduce every aperiodic layer explicitly down to $2$-state flip-flop reset units `U2` via Zeiger permutation-reset covers (`kr65_zeiger_perm_reset_cover`), Kaloujnine–Krasner normal-subgroup cascades (`kr65_normal_subgroup_cascade`, `kr65_group_cascade_simple_factors`), and left-ideal/monogenic splitting (`satCounterTM_divides_u2Cascade`, `kr65_inductive_step`, `kr65_transMonoid_prime_decomp`); proves simple-group primality in arbitrary cascades (`kr65_simple_group_prime_in_cascade`, `kr65_prime_decomposition_theorem`, `kr65_machine_prime_decomposition`); characterizes aperiodic $\leftrightarrow U_2$-cascade (`kr65_aperiodic_iff_u2_cascade`) and solvable $\leftrightarrow (U_2 + \mathbb{Z}/p\mathbb{Z})$-cascade (`kr65_solvable_iff_u2_and_cyclic_prime_cascade`) alongside `A5` non-solvability (`kr65_a5_not_divides_solvable_cascade`); verifies concrete `parityMach`/`satCounterTM 2`/`S_3` witnesses (`kr65_necessity_sharpness_and_witnesses`); and wires five live bridges onto `FiniteAutomata` (`bridge_finite_automata_kr65`), `PARITY ∉ AC⁰` (`bridge_ac0_parity_kr65`), BT88 (`ac0_iff_kr65_u2_cascade_monoid`, `acc0_iff_kr65_u2_cyclic_prime_cascade_monoid`, `bridge_bt88_aperiodic_and_solvable_kr65`), Williams's `ACC⁰` frontier (`bridge_williams_acc0_frontier_kr65`), and `GrandBarrierSynthesis` (isolating `[Entailment.Consistent Peano]` strictly on optional capstone `krohn_rhodes_1965_grand_atlas_synthesis` at `L481–482`). Explicitly discloses that minimizing group layers (Krohn–Rhodes group complexity `c(S)`) and Rhodes's Type-II conjecture lie outside scope (`PrimeDecompositionKrohnRhodes65Atlas.lean:63–69`), and that `PrimeDecompositionKrohnRhodes65Atlas.lean:54–62` omits `PALOMAR-2026-09-30-000017` v1.
- **BIS90:** Mechanizes Barrington–Immerman–Straubing (1990, *JCSS* 41(3):274–306, `doi:10.1016/0022-0000(90)90022-d`; *SCT '88*, `doi:10.1109/sct.1988.5262`) across `4` completely self-contained modules (`11,512` LoC, `4,365` declarations, `4,145` choice-free [`94.96%`], `2,063` `#[]` zero-axiom [`47.26%`], `100.0%` computable across all `4` modules, `0` `noncomputable`, `0/4` `maxHeartbeats`, `0/4` direct Mathlib imports, `0` Peano, `54.02 MiB` `.olean`s): deterministic random-access `DlogtimeMachine` / `InDlogtimePred`, `BISCircuit` with Direct Connection Language `L_DC(C)`, `NC1Circuit` with Ruzzo–BIS Extended Connection Language `L_EC(C)`, first-order word logics `FO[<, Bit]` (`FOForm`), `FOM` (`FOMForm`), and `FO + MOD_m` (`FOModForm`) with explicit Immerman–BIS arithmetic completeness (`foPlus_def`, `foTimes_def`), exact bidirectional equivalences `DLOGTIME-uniform AC⁰ = FO[<, Bit]` (`bis90_dlogtimeAC0_iff_foBit`), `DLOGTIME-uniform TC⁰ = FOM` (`bis90_dlogtimeTC0_iff_foM`), and `DLOGTIME-uniform AC⁰[m] = FO + MOD_m` (`bis90_dlogtimeAC0Mod_iff_foMod`), `FO[<, Bit]`-definability of `L_EC(C)` plus Barrington's `4^d` width-5 `S₅` branching-program reduction (`bis90_nc1_reduces_to_s5_word_product`), strict separations `FO[<] ⊊ FO[<, Bit] ⊊ FOM`, `FO[<, Bit] ⊊ FO + MOD_2`, and `FO + MOD_2 ⊈ FO + MOD_3` via finite linear-order Ehrenfeucht–Fraïssé games (`OrdMatch`, `ef_evalFOOrder`, `evenLenLang_not_in_foOrder`) and `compileBISToAC0Circuit` transfer of `PARITY ∉ AC⁰[3]`, concrete non-vacuity witnesses (`ALL_ONES`, `EXISTS_ADJ_11`, `EVEN_LEN`, `MAJ`, `PARITY`), and four Peano-free cross-frontier bridges + capstone `bis90_uniformity_within_nc1_grand_atlas`. Discloses the `DlogtimeMachine` binary-query random-access abstraction, `Nat.log2 n`-bit chunked path encoding for `L_EC(C)`, and the complementary algebraic direction (`S₅` word products back into `DLOGTIME`-uniform `NC¹` trees; `UniformityWithinNC1BIS90Atlas.lean:44–59`), and explicitly credits `PierreSenellart/descriptive-complexity@115a72f3` (`arXiv:2609.18261`) and `cslib-frontier@66190e63` (`Circuit/Boolean/Barrington.lean`, `UniformDepth.lean`).
- **AW85:** Mechanizes computable prime-field (`polyKWiseGen`) and binary extension-field `GF(2^r)` (`findIrredTail`, `polyKWiseBoolGen`, `polyKWiseBlockHash`) `k`-wise independent generators, exact zero-error shallow decision-tree fooling (`kWise_fools_shallow_dt`), `B`-block `k`-wise `R_{1/B}` pseudorandom restriction hybrids (`awBlockRestrict_isKWiseRestrict`, `awBlockPRG_hybrid_step`), iterated `k`-wise DNF/stage depth collapse (`aw85_kwise_dnf_simplify`, `aw85_kwise_stage_simplify`, `mergeZeroWidthStage_props`), the explicit computable `n^{1/m}`-seed `AC⁰` PRG (`aw85PRG`, `aw85_sublinear_seed_ac0_prg`, `s^m ≤ n`, error `≤ 1/n^c`), uniform zero-advice `DTIME(2^{O(n^{1/m})})` / `DSPACE(O(n^{1/m}))` `BPP-AC⁰` derandomization (`aw85DerandDecide`, `aw85_uniform_subexp_ac0_derand`), concrete `ZMod 5` (`9/25`), `ZMod 7` (`12/49`), and `GF(2^r)` (`3/4`) witnesses, sharp `(n - 1)`-wise `PARITY` break (`aw85_kwise_fails_parity`), bidirectional pure-`AC0Circuit` compilation (`aw85_fools_pure_AC0Circuit`), Raz–Tal Fourier `L₁` bound `L_{1,k} ≤ C(D, k)` on collapsed stage circuits (`aw85_stage_collapse_fourier_l1_bound`), `TV ≥ 1/2` statistical farness vs.\ `≤ 1/n^c` `AC⁰` pseudorandomness (`aw85_statistically_far_yet_ac0_pseudorandom`), and unconditional-vs-NW contrast (`aw85_vs_nw_unconditional_conditional_contrast`; `0/4` `maxHeartbeats`, `4/4` direct Mathlib imports, `18.72 MiB` `.olean`s, `3/4` modules `100%` computable, sole `3` `noncomputable` helpers `vecToPoly` [L452], `monicPoly` [L456], `toAdjoin` [L891] in `AW85KWiseRestrictionCore` for the `AdjoinRoot` field-isomorphism proof). Isolates `[FFL.Entailment.Consistent Peano]` strictly on the optional capstone `uniform_ac0_derand_ajtai_wigderson85_atlas` (`L1073–1074`); all core, theorem, and individual bridge claims are completely Peano-free. Positions cleanly between non-uniform `ABO84` (`RAC⁰ = AC⁰`) and polylogarithmic-seed `Nisan91` (with Braverman 2010 out of scope), and explicitly credits `cslib-frontier` (`Circuit/Boolean/Hastad/*`, `KWiseIndependent/*`).
- **ABO84:** Mechanizes probabilistic unbounded-fan-in circuits (`AC0Circ`, `ProbAC0`, `accProb`, `AC0Circ.fixCoins`), exact rational `repOR`/`repAND` product-probability laws, `+1`/`+3`/`+5`-depth one-sided, constant-gap, and `1/poly`-gap amplification (`abo84_one_sided_amplification`, `abo84_const_gap_amplification`, `abo84_poly_gap_amplification`), non-uniform Adleman union-bound derandomization (`abo84_derandomize_promise`) proving `InBPPAC0 = InRPAC0 = InRAC0Gap γ = InMultGapRAC0 = InLogGapRAC0 = InAC0` (`abo84_rac0_eq_ac0`), deterministic depth-`≤ 7`, size-`O_γ(n^5)` approximate majority (`abo84_approx_majority_in_ac0`) and `O(log n)` thresholds (`abo84_polylog_threshold_in_ac0`) separated from `majWord ∉ InAC0` (`exact_maj_not_in_ac0`, `abo84_approx_maj_vs_exact_maj_separation`) and the impossibility of amplifying `1/(4m)` additive gaps around `1/2` inside `AC⁰` (`abo84_inverse_n_additive_gap_around_half_impossible`), concrete `approxMaj8Witness`, `AND_4(OR_3)`, and single-layer counterexamples, bidirectional equivalence `inAC0_iff_published_pure_ac0` with `mod3`-free `AC0Circuit`, and four clean Peano-free bridges (`abo84_ac0_parity_bridge`, `abo84_threshold_tc0_frontier_bridge`, `abo84_nw_derandomization_bridge`, `abo84_nz_extractor_bridge`; `100%` computable across all `4` modules, `0` `noncomputable`, `0/4` `maxHeartbeats`, `4/4` direct Mathlib imports, `17.61 MiB` `.olean`s). **Strictly excludes** Conjunct `(6)` (`L985–991`) of `probabilistic_ac0_ajtai_ben_or_84_atlas_synthesis` (`L900`) referencing superseded `KannanTheorem.InPolySigma3` at `L988`, and isolates `[Entailment.Consistent Peano]` strictly on the optional companion `abo84_grand_barrier_companion` (`L1013`). Discloses non-uniform Adleman coin-fixing vs.\ uniform `AC⁰` derandomization (Ajtai–Wigderson 1985, Nisan 1991, Braverman 2010) and Viola (2009) depth–size bounds, and explicitly disambiguates `cslib-frontier@66190e63` `Circuit/Probabilistic.lean` (`275`L, decomposable SPNs, not Ajtai–Ben-Or probabilistic `AC⁰`).
- **Nisan91:** Mechanizes explicit algebraic polynomial-graph combinatorial designs (`NisanDesign`, `polyDesign`, `card_inter_polyGraphSet_le`), exact rational Yao hybrid-to-predictor reductions (`yao_hybrid_next_bit_predictor`), both formula-level leaf-DT collapse (`nisan91_distinguisher_to_ac0Formula_parity_approx`, seed length `O_d((log(S·m/ε))^{2d+2})`, `nisan91_unconditional_ac0_prg`) and direct depth-`(d + 2)` DAG-circuit composition (`nisan91_distinguisher_to_ac0_parity_approx`, textbook seed length `O_d((log(S·m/ε))^{2d+6})`, `nisan91_unconditional_ac0_prg_circuit_route`), quasipolynomial `2^{polylog}` `AC⁰`-`BPP` derandomization (`nisan91_ac0_derandomization_quasipoly`, `nisan91_ac0_bpp_derandomization`; not polynomial-time), concrete prime-field witnesses (`concreteDesign7`, `concreteDesign11`: `121 → 1,331` bits) and `depth1_or_fooled_by_log_seed`, exact `1/2`-advantage `AC⁰[2]` `PARITY` break (`ac0_mod2_breaks_nisanAC0PRG`, `ac0_mod2_breaks_concreteDesign11`), and four live bridges onto `HardnessVsRandomnessNW`, pure (`IsPureAC0`, `mod3`-free) `AC0ParityLowerBound.AC0Circuit`, `NisanZuckermanExtractorCore.Dist` / `SpaceBoundedPRGNisanZuckermanAtlas`, and `NaturalProofsBarrier` / `GrandBarrierSynthesis` (`0/4` `maxHeartbeats`, `4/4` direct Mathlib imports, `1` `noncomputable`: `toZModPoly` at `Nisan91AC0DesignCore.lean:204`; `3/4` modules `100%` computable). Discloses formula `2d + 2` vs.\ circuit `2d + 6` seed exponents, quasipolynomial derandomization, `IsPureAC0` vs.\ exact `1/2`-advantage `AC⁰[2]` break, and out-of-scope follow-ups Braverman (2010, `doi:10.1145/1754399.1754401`) and Tal (2017, `doi:10.4230/LIPIcs.CCC.2017.15`) (`AC0PseudorandomBitsNisan91Atlas.lean:73–84`). Explicitly credits `cslib-frontier@08e1b12c` (`PRG/NisanWigderson/*`, `Hastad/*`) and `mcmorrod-web/lean-complexity-theory` (`HardnessVsRandomness.lean`).
- **Boppana97:** Mechanizes Parseval influence (`avgSens_eq_fourier_weight`), exact `p`-random-restriction expectation (`avgSens_random_restriction`), sharp width-`w` (`≤ w`) and size-`s` (`≤ 2 log₂ s + 6`) DNF/CNF bounds, Håstad's `R_p` switching lemma (`hastad_switching_lemma_rp`), Boppana's `n`-independent bound `avgSens C.eval ≤ (896 * (log₂ s + 1))^{d-1}` (`boppana97_ac0_avgSens_bound`), exponential `PARITY`/`MAJ` size lower bounds, `L₂` Fourier tails, `Tribes`/`parityAC0Circuit` sharpness witnesses, and five bridges onto pure `AC0Circuit`, Raz–Tal Fourier coefficients, `TC⁰`, KKL level weights, and block sensitivity (`0/4` `maxHeartbeats`, `3/4` direct Mathlib imports, `17` `noncomputable` real-valued influence/Fourier/circuit builders). Discloses the explicit unoptimized constant `C = 896` (Tal 2017 / Rossman 2018 sharpenings are follow-ups), pure `mod3`-free De Morgan `AC⁰` scope vs.\ `AC⁰[3]`, and `L₂` vs.\ `L₁` Fourier tails (`AC0AverageSensitivityBoppana97Atlas.lean:68–86`). Explicitly credits `cslib-frontier@34d4003f` (`Circuit/Boolean/Hastad/*`, `DecisionTree/Switching.lean`).
- **Smolensky93:** Mechanizes multilinear subspace Hilbert dimensions (`finrank_polyLe`), restriction-kernel error lemma (`smol93_hilbert_error_lemma`), universal-characteristic lower/upper Hamming-layer interpolation proving exact degree `≥ ⌈n/2⌉` and `1/2 - O(d/√n)` error for `MAJ_n` over *every* field `F` including `𝔽_2` and `ℚ` (`smol93_maj_universal_field_approx_lb`), `AdjoinRoot` root-of-unity extensions and `(q - 2)`-bit shift-padding for coprime `MOD_q` (`smol93_mod_q_approx_lb_over_fp`), self-contained Razborov–Smolensky `𝔽_p` circuit approximation yielding `2^{Ω_p(n^{1/(2h)})}` lower bounds for `MAJ_n` (all primes `p`, including `p = 2`) and `MOD_q` (`p ≠ q`) on both `AC0pDagCircuit` and live `AC0ModPCircuit`, sharp `MAJ_3` (`𝔽_2` vs.\ `ℚ`) and `PARITY_n` contrasts, and `majLTFGate` (`100%` computable across all `4` modules, `0` `noncomputable`, `0/4` `maxHeartbeats`, `3/4` direct Mathlib imports). Discloses the field-only scope and explicit `ZMod 6` zero-divisor barrier (`2 * 3 = 0`) obstructing `ACC⁰[6]` (`PolynomialDimensionSmolensky93Atlas.lean:86–92`). Explicitly credits `mcmorrod-web/lean-complexity-theory@a363f2a8` (`SmolenskyAC0p.lean`), `cslib-frontier@34d4003f` (`Circuit/Boolean/Smolensky/*`), `open-goat/pequalnp-proofs`, and `astrogirlnim/SATurday`.
- **HRST17:** Mechanizes calibrated balanced depth-`d` Sipser trees `hrst17Sipser` (`|Pr[f = 1] - 1/2| ≤ 2^{-8m}`), exact rational block-preserving projection couplings (`BlockProj`, `multiProj_exact_coupling`), conditional rare-probability second-moment contraction (`hrst17_secondMoment_contraction`), unified projection switching (`(32 λ k / α)^t`), iterative depth-`(d - 1)` collapse, and dual-rail transfer `ac0CircuitToLayered` proving uniform agreement `≤ 1/2 + (20 m + d) · 2^{-h}` against both `LayeredAC0` trees and pure (`isPureAC0`) `AC0Circuit` DAGs of size `≤ 2^{2^{m-1}}`, plus strict worst-case depth separation at every `d ≥ 2` (`100%` computable across all `4` modules, `0` `noncomputable`, `0/4` `maxHeartbeats`, `4/4` direct Mathlib imports). Discloses `isPureAC0` (`mod3`-free) scope, the `1/2 + O((m + d) 2^{-m/2})` (`1/2 + o(1)`) correlation tail vs.\ paper-optimal `2^{-Ω(n^{1/(d-1)})}` (`AC0DepthHierarchyHRST17Atlas.lean:59–70`), and the omitted DOI string in `HRST17ProjectionSwitchingCore`'s header (normalized against `doi:10.1145/3095799` / `doi:10.1109/FOCS.2015.67` in `references.bib`). Explicitly credits `cslib-frontier@34d4003f` (`Circuit/Boolean/Hastad/*`, `DecisionTree/Switching*.lean`).
- **Zwick91:** Mechanizes the exact $14$-operation unate dyadic basis $U_2 = B_2 \setminus \{\oplus, \equiv\}$ (`b2Op_isU2_iff_andOr_neg`, `u2_compose_triangle_left`), the admissible symmetric spectrum class `ZwickSpectrum` avoiding `000`, `111`, `0101`, and `1010` (`MOD_3^r`, `bit1SumFn`; standard threshold functions `Th_k^n` lie outside for `n ≥ 4`), top-gate no-triangle normalization (`lexMin_topGate_no_triangle`), four-gate-per-variable potential induction proving $C_{U_2}(\mathrm{symFn}\;s) \ge 4n - 9$ (`zwick91_general_symmetric_four_n_lower_bound`, `zwick91_four_n_lower_bound`, beating `3n` for `n ≥ 10` via `zwick91_beats_blum_3n` and exceeding `PARITY_n`'s exact `3n - 3` `U_2` complexity for `n ≥ 7` via `zwick91_mod3_strictly_harder_than_parity_over_u2`), sharp `n = 3` base tightness (`maj3U2Circuit_spec`), and constructive linear upper bounds (`≤ 6n` over `U_2`, `≤ 4n` over `B_2`, `100%` computable across all `4` modules, `0` `noncomputable`, `1/4` `maxHeartbeats` in `Zwick91Mod3AndThresholdCaseCore`, `0/4` direct Mathlib imports). Discloses $U_2$ vs.\ $B_2$ scope (`mod3B2Circuit ≤ 4n`, Schnorr `2n - 3`), post-Zwick bounds out of scope (Lachish–Raz `4.5n - o(n)` and Iwama–Morizumi `5n - o(n)` over `U_2`; Find–Golovnev–Hirsch–Kulikov `(3 + 1/86)n` and Li–Yang `3.1n - o(n)` over `B_2`), and the archival CrossRef page range `pp. 499–505` (`doi:10.1137/0220032`). Explicitly credits `cslib-frontier@34d4003f` (`Circuit/Frontier/Basis/{U2,U2/Compression}.lean`, `GateElimination.lean`, and `WordRAM/Refuter4n/*`).
- **GHR92:** Mechanizes Hadamard's determinant inequality (`hadamard_det_sq_le`), Muroga's $2^{O(n\log n)}$ integer weight bound (`muroga_theorem`), strict depth-$1$ separation $\widehat{\mathrm{LT}}_1 \subsetneq \mathrm{LT}_1$ on `comparisonWord` (`hat_lt1_strict_subset_lt1`), carry-window bit-slicing and CRT gate packing proving $\mathrm{LT}_1 \subseteq \widehat{\mathrm{LT}}_2$ and $\widehat{\mathrm{LT}}_1 \circ \mathrm{LT}_1 \subseteq \widehat{\mathrm{LT}}_2$ (`lt1_subset_hat_lt2`, `hat_lt1_comp_lt1_subset_hat_lt2`), top-down DAG collapse $\mathrm{LT}_{d+1} \subseteq \widehat{\mathrm{LT}}_{d+2}$ (`lt_d_subset_hat_lt_d_succ`), exact four-way $\mathrm{TC}^0$ weight invariance (`tc0_weight_invariance_iff`), general weighted/unweighted majority discriminator lemmas (`weighted_maj_discriminator_lemma`), and $2^{\Omega(n)}$ $\mathrm{MAJ} \circ \mathrm{AND}$ lower bounds for $\mathrm{IP}_2$ (`ip2_unweighted_maj_and_exp_lb`, `0/4` `maxHeartbeats`, `3/4` direct Mathlib imports, `4` `noncomputable` real threshold evaluators in `GHRWeightBoundMurogaCore`). All circuits are non-uniform (`DLOGTIME`-uniform $\mathrm{TC}^0$ weight reduction of Hesse–Allender–Barrington / Chiu–Davida–Litow is not claimed), `comparison_in_hat_lt2_quadratic` constructs $2n^2+1$ gates with weight $\le 96n+2$ (Alon–Bruck / Hofmeister–Huhn $O(n/\log n)$ is out of scope), and depth-$2$ $\mathrm{IP}_2$ lower bounds cover $\mathrm{MAJ} \circ \mathrm{AND}$ and polynomially bottom-weighted $\mathrm{MAJ} \circ \mathrm{LTF}$ (`WeightedVsMajorityThresholdGHR92Atlas.lean:51–62`). Explicitly credits `cslib-frontier@2aa30f69` (`WeightedThreshold/DepthTwo.lean`, `Communication/Forster.lean`) and `open-goat/pequalnp-proofs`.
- **CSV84:** Mechanizes unbounded-fan-in oracle circuits `AC0OracleCircuit`, transitive `AC0Reduces`/`AC0Equiv`, depth-$\le 5$ $O(n^2)$ carry-lookahead `ADD_2 ∈ AC⁰` (`csv84_binary_addition_in_ac0`), two-pass carry-save `ITER_ADD ≤_{AC⁰} COUNT`, schoolbook `MULT ≤_{AC⁰} ITER_ADD`, spaced bit-packing `COUNT ≤_{AC⁰} MULT` (`csv84_bitpacking_extract`), the complete seven-way equivalence $\mathrm{MAJ} \equiv_{\mathrm{AC}^0} \mathrm{TH} \equiv_{\mathrm{AC}^0} \mathrm{EXACT} \equiv_{\mathrm{AC}^0} \mathrm{SORT} \equiv_{\mathrm{AC}^0} \mathrm{COUNT} \equiv_{\mathrm{AC}^0} \mathrm{ITER\_ADD} \equiv_{\mathrm{AC}^0} \mathrm{MULT}$ (`csv84_majority_equivalence_web`), the strict three-level hierarchy $\mathrm{AC}^0 \subsetneq \mathrm{AC}^0(\mathrm{PARITY}) \subsetneq \mathrm{AC}^0(\mathrm{MAJ}) \subseteq \mathrm{TC}^0$ (`csv84_complete_ac0_hierarchy_theorem`, `csv84_ac0Maj_implies_inTC0`), and bridges to `SecondOrderBoundedArithCarrySave` (`100%` computable across all `4` modules, `0` `noncomputable`, `0/4` `maxHeartbeats`, `2/4` direct Mathlib imports). All `AC0Reduces` reductions are non-uniform (`DLOGTIME`-uniformity and integer division $\mathrm{DIV} \equiv_{\mathrm{AC}^0} \mathrm{MULT}$ are out of scope), and `3/4` non-atlas `.lean` headers omit Crossref DOI strings (normalized alongside `ConstantDepthReducibilityCSV84Atlas.lean:85` in `references.bib`). Explicitly credits `cslib-frontier@2aa30f69` (`CarrySave/*`, `ThresholdNC1.lean`, `TC0.lean`).
- **BS94:** Mechanizes complex root-of-unity polynomial equivalence (`weakModPolyRep_iff_complexExpModRep`), prime $\lceil n/(p-1)\rceil$ and prime-power $\lceil n/(p^k-1)\rceil$ linear $\Omega(n)$ degree lower bounds (`bs94_prime_power_and_degree_lb`), inductive coprime prime-power factor elimination (`eliminate_primePow_factor`) proving unconditional composite-modulus lower bounds $n < 6 d 2^d$ ($\Omega(\log n)$ at $m = 6$, `bs94_mod6_or_log_degree_lb`) and $\lfloor\log_2 n\rfloor < r(m+1)d^{r-1}$ ($\Omega_m((\log n)^{1/(r-1)})$ for all composite $m$ with $r \ge 2$ distinct primes, `bs94_composite_mod_degree_lb`), complex exponential-sum Weyl-differencing bias bounds (`expBias_nonconstant_degree_bound`), and $2^{\Omega_{p,k}(n)}$ size lower bounds for depth-$2$ $\mathrm{MOD}_{p^k} \circ \mathrm{AND}$ computing $\mathrm{MOD}_q$ for any prime $q \ne p$ (`bs94_mod_pk_and_mod_q_exp_size_lb`, `0/4` `maxHeartbeats`, `3/4` direct Mathlib imports, `11` `noncomputable` complex/polynomial helpers). Discloses the open exponential gap between $\Omega(\log n)$ and $O(\sqrt{n})$ for weak $\mathrm{MOD}_6$ degree of $\mathrm{OR}_n$ (`ComplexModPolyBarringtonStraubing94Atlas.lean:64–70`), sharpness of $q \ne p$, and `3/4` non-atlas headers omitting journal DOIs (normalized in `references.bib`). Explicitly credits `cslib-frontier@2aa30f69` (`ACC0/*`, `Smolensky/*`) and `mcmorrod-web/lean-complexity-theory` (`SmolenskyAC0p.lean`).
- **BT88:** Mechanizes the three-level Barrington–Thérien trichotomy (`bt88_three_level_trichotomy`, `finite_monoid_complexity_dichotomy`, `finite_monoid_wordProblem_trichotomy`): `AC⁰ ↔ AperiodicMonoid` (`bt88_ac0_aperiodic_equiv` via iterated `U₂` stacks and an unconditional Krohn–Rhodes subset-chain cascade `krCascade_divides`), `ACC⁰ ↔ SolvableMonoid` (`bt88_acc0_solvable_equiv` via `SolvAccMonoid m d` wreath towers and Kaloujnine–Krasner / derived-series decomposition into cyclic `Multiplicative (ZMod m)` factors), and `NC¹ ↔ Non-Solvable` (`polyMonoidComputes_inNC1`, `nc1_equiv_polyMonoid_a5`, and `nc1_equiv_polyMonoid_of_nonSolvable` for every finite non-solvable monoid `M`), plus live bridges to `parity_not_in_AC0` and `PrimeVsCompositeACC0BarrierAtlas` (`0/4` `maxHeartbeats`, `3/4` direct Mathlib imports, `69` kernel `noncomputable` declarations across finite-monoid division sections, Krohn–Rhodes holonomy helpers, and `IteratedU2`/`SolvAccMonoid` compilers). `InPureAC0`, `InACC0 m`, `InNC1`, and `PolyMonoidComputes M` formalize **non-uniform** circuit and monoid-program families indexed by input length `n` (as in BT88 Theorems 4, 6, 7) instead of `DLOGTIME`-uniform descriptions; Krohn–Rhodes word-problem simulation achieves unconditional `n`-independent `O(|M|)` depth; the 3 non-atlas `.lean` headers omit Crossref DOI strings (normalized in `references.bib`); and separating `ACC⁰ ⊊ NC¹` remains open. Explicitly credits `cslib-frontier@2aa30f69` (`BranchingProgram/MonoidProgram.lean`, `Circuit/Boolean/{Barrington,BarringtonClass}.lean`, and `ACC0/{Basic,PrimePower,Simulation}.lean`) and `mcmorrod-web/lean-complexity-theory@a363f2a8` (`SL₃(𝔽₂)` formula evaluation).
- **Håstad14:** Mechanizes exact `ℚ`-weighted random restrictions `Restr n`, Razborov 3-level canonical multi-switching (`hastad14_multi_switching_lemma`, `hastad14_multi_switching_exp_bound`), composed depth-`d` `AC⁰` collapse (`hastad14_depth_d_collapse`), optimal `2^{-Ω(n / (log S)^{d-1})}` parity correlation (`hastad14_ac0_parity_correlation_bound`, `hastad14_ac0_parity_correlation_exp_bound` with explicit unoptimized constants `768` and `1536`), matching depth-`d` `AC⁰` exact and correlation upper bounds (`parity_ac0_matching_upper_bound`), and the factor-`2` dual-rail De Morgan compiler `ac0CircuitToAC0Dag` onto `mod3`-free `AC0ParityLowerBound.AC0Circuit`s (`100%` computable across all `4` modules, `0` `noncomputable`, `3/4` `maxHeartbeats 1600000`, `3/4` direct Mathlib imports). Explicitly credits `cslib-frontier@2aa30f69` (`Circuit/Boolean/Hastad/{AverageCase,ParityCorrelation,Sharp}.lean`) for classic Håstad (1986) switching and parity-correlation bounds.
- **RS10:** Mechanizes Forster radial isotropic position, Vandermonde general-position perturbation, exact Paturi–Simon `UPP^{cc}` equivalence, Razborov–Sherstov Theorem 2.1, the smooth degree-`(m/2 - 1)` Minsky–Papert dual `rs10SmoothDual` off the `2m(16/27)^{m²}` exception set `mpBadInputs`, explicit depth-3 `mod3`-free linear-size `AC⁰` circuits `rs10AC0Circuit m` on `rs10InputBits m = 262212 · m³` bits (fixed pointer width `b = 16`, `t = 65536`), unconditional `signRank ≥ (1/2)·(16/9)^{m/2}` (`m ≥ 2`) and `≥ 2^{m/4} = 2^{Ω(N^{1/3})}` (`m ≥ 8`), `AC⁰ ⊄ UPP^{cc}` (resolving Babai–Frankl–Simon 1986), unbounded-weight `THR ∘ Rect_s` and `THR ∘ AND` lower bounds, bounded-weight depth-2 `MAJ ∘ LTF` lower bounds (unbounded-weight `THR ∘ THR` remains open), and the `IP_n ∉ AC⁰` vs.\ `MP_m ∈ AC⁰_3` contrast over `ℝ` (`10` `noncomputable` helpers, `2/4` `maxHeartbeats 1600000`, `4/4` direct Mathlib imports). Explicitly credits `cslib-frontier@2aa30f69` (`Communication/{Forster,PaturiSimon,SignRank}.lean`) for prior Forster/Paturi–Simon/sign-rank mechanizations.
- **BBP95:** Propositional encodings `localLymShadowCNF`, `spernerAntichainCNF`, and `franklVC_CNF` allocate variables over the full powerset $2^{[n]}$ (exponential in $n$, so polynomial Frege bounds are polynomial in tautology size $N = \Theta(2^n)$). Polynomial `TC⁰`-Frege/Frege upper bounds are formalized for Bondy, Local LYM, Sperner, and Frankl $k=1$; general Kruskal–Katona (`bbp_kruskal_katona`) and Frankl $k=2$ (`frankl_vc2_lex_witness`) are semantic theorems without propositional Frege derivations, and polynomial Frege proofs of `oddtownCNF` (`OddtownFregeOpenFrontier`) and general $k \ge 2$ `franklVC_CNF` (`FranklFregeOpenFrontier`) remain open.
- **KS04:** Mechanizes Chebyshev/decision-list $O(\sqrt{w}\log s)$ PTFs, the $O(n^{1/3}\log s)$ DNF PTF degree bound, $\binom{n}{\le d}+1$ VC dimension, LP consistency and PAC sample complexity (`ks04_dnf_pac_learning`, `ks04_dnf_pac_explicit`), and Minsky–Papert $\Theta(n^{1/3})$ sharpness over `ℝ` (`10` `noncomputable` helpers), proving LP feasibility (`LPFeasible`) and the sample-complexity bound without a clocked polynomial-time ellipsoid LP solver runtime.
- **Krajíček94:** Proves `LK_0 ⊊_p LK_1` on 3-CNFs, `LK_d ⊊_p LK_{sepTargetDepth(d)}` for all `d`, infinitely many exact consecutive `+1` CNF separations (`∀ d, ∃ r ∈ [d, sepTargetDepth(d)), LK_r ⊊_p LK_{r+1}` and `PK_r ⊊_p PK_{r+1}`), and exact relativized `S^i_2(α) ⊊ T^i_2(α) ⊊ S^{i+1}_2(α)` for every `i ≥ 1`. Separating `LK_d` from `LK_{d+1}` at *every* individual `d ≥ 1` remains open; `exp_lk_lb_implies_unprovable_under_pw_bridge` takes an explicit `ParisWilkieQuasipolyLKBridge` witness.
- **ABE02:** `abe_res2_bottleneck_lower_bound` reduces to a counting hypothesis on `¬AbeGood` plus a restricted width bound (no unconditional random 3-CNF `Res(2)` LB is proved; random 3-CNF states only `DAGRes`). Explicit `Res(2)` LBs on Tseitin, `phpCNF`, `WPHP`, and relativized `WPHP` are library-derived via our `AC⁰`-Frege, SBI04, and `Res(k)` engines, and monotone feasible interpolation failure for `Res(2)` is omitted.
- **Krajíček05:** Strong-system hardness of `domSetGenCNF` is conditional on explicit `IsIterable` and `DomSetIterSimulation` witnesses; unconditional lower bounds on `domSetCNF` cover `TreeRes` size (`2^{(2^n-n)/n}`) and `DAGRes` narrow width (`2^n - 1`).
- **Krajíček04:** `prg_implies_pseudoSurjective` applies to restricted Student classes (counterexamples `not_isPseudoSurjective_of_const` and `not_secure_of_avoidTests` show unrestricted nonuniform Students/point tests win in 1 round); propositional Student–Teacher witnessing uses explicit `HasSTWitnessing` (while `APC₁` witnessing is proved unconditionally in `apc1_hard_truth_table_witnessing`).
- **HG91:** Closed-form `2^{n/(k·4^k)}` bounds hold for `4(k+1)4^{k-1} ≤ n` on normalized unit-weight `MAJ ∘ SYM ∘ ARB_{k-1}` and integer-weight `THR ∘ SYM ∘ ARB_{k-1}` via `topWeight`; depth-2 `THR ∘ ARB_{k-1}` and monotone `THR⁺ ∘ AND` handle arbitrary real weights (`ℝ`); monotone depth-3 compiles via `monoDepth3CompiledSize`. Companion `RW93` and `KW95` suites live in `papers/clocked-complexity-barriers/`.
- **PRST16 / Jeřábek09 / BKZ15-II / Razborov15 / Prior Baseline Parameters:** Explicit scope boundaries and named `Prop` hypotheses (`RazborovCoreBound`, `BKZQuasipolyGateRealizability`, `BIKPRSSwitchingTranslation`, `PWConstResKTranslation`, `PWRLog*Translation`, independent-$R_\ell$ vs.\ PRST expander switching, `KS⁺` vs.\ pure `KS`, seeded depth-3 vs.\ unextended flat `AC⁰[p]`-Frege, and `liftedTau` variable count $n(K+1) > 2n$) are preserved verbatim in Section 52 of `main.tex`, alongside external repository credits (`PALOMAR-2026-09-30-000017` v1, GAP/`SgpDec`, `cslib-frontier@db96c945`, `codula-code/SwitchingLemma@32e195c3`, `PierreSenellart/descriptive-complexity@115a72f3`, `astrogirlnim/SATurday@32fbd91a`, `open-goat/pequalnp-proofs@fbb77564`, `mcmorrod-web/lean-complexity-theory@ce8bdd80` [`SmolenskyAC0p.lean`, `HardnessVsRandomness.lean`, `ThresholdCircuitLowerBounds.lean`], `Quantyra/*`, and `Mintpath/kw-games-lean`).
