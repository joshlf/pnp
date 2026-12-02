# Bounded-Depth, Modular, Monotone, and Unrestricted Frege Separations, Pigeonhole Phase Transitions, Hajós / Tree Contraction / $VNC^1$, and Ajtai's $V^0 \nvdash \mathrm{PHP}$ in Lean 4

- **Author:** Josh Liebow-Feeser (`hello@joshlf.com`)
- **Target Venues:** ITP / CPP / LICS / ECCC
- **Verified Lean 4 Source:** [`https://github.com/joshlf/pnp`](https://github.com/joshlf/pnp) (public mirror commit `9f2f15a`, Lean `v4.34.0`)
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

The ninety-two modules audited in this paper (`158,178` lines, `38,232` declarations, `22,106` exported, `8,590` `#[]` zero-axiom, `33,190` choice-free [`86.81%`], `38,165` computable [`99.82%`], `67` `noncomputable` declarations [`34` across the onto/bijective pigeonhole and BKZ pillars plus `33` across SBI04 (`5`), Håstad21 (`3`), and BIKPRS96 (`25`)], `37/92` `maxHeartbeats`, `0` `sorry`s, `0` custom axioms) are:

### Core Bounded Arithmetic, $\mathrm{AC}^0$-Frege, Tseitin, Modular Frege, Depth Hierarchy, & BBR94 (`27` modules, `59,922` LoC)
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
- `PNP/ModularFregeXorFlatCore.lean` (`3,011` LoC)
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
