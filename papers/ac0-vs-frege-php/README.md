# Bounded-Depth, Modular, Deep-Inference, Monotone, and Unrestricted Frege Separations, Pigeonhole Phase Transitions, Hajós / PRGs / Tree Contraction / $VNC^1$, and Ajtai's $V^0 \nvdash \mathrm{PHP}$ in Lean 4

- **Author:** Josh Liebow-Feeser (`hello@joshlf.com`)
- **Target Venues:** ITP / CPP / LICS / ECCC
- **Verified Lean 4 Source:** [`https://github.com/joshlf/pnp`](https://github.com/joshlf/pnp) (public mirror commit `b5094bd4`, Lean `v4.34.0`)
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

The 108 modules audited in this paper (`179,775` lines, `43,380` declarations, `25,580` exported, `10,127` `#[]` zero-axiom, `37,566` choice-free [`86.60%`], `43,304` computable [`99.82%`], `76` `noncomputable` declarations [`28` in onto/bijective PHP, `6` in BKZ-I, `5` in SBI04, `3` in Håstad21, `25` in BIKPRS96, `5` in PRST16, `1` in BKZ-II, and `3` in Razborov15], `40/108` `maxHeartbeats`, `9/108` direct Mathlib imports, `0` `sorry`s, `0` custom axioms) are:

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

## Scope & Formalization Boundaries

Key formalization boundaries are documented explicitly in Section 28 of `main.tex` and in `ARTIFACT_MAP.md`, including:
- **PRST16:** `prst_switching_lemma` proves Razborov-style switching for independent random edge restrictions $R_\ell$ (leaving PRST's expander-preserving distribution unformalized), and `prst_ac0_frege_tseitin_lb` / `prst_superconstant_depth_lb` route by fixing `mgtGraph` overlay edges into `benSassonGraph` (reaching superpolynomial separation up to depth $\Theta(\log \log n)$ via PBI $5^{-d}$ instead of PRST's $\Theta(\sqrt{\log n})$).
- **Jeřábek09 / BG09:** Quasipolynomial simulation is proved for analytic cut-free `KS⁺ = KS + ac↑` (polynomially equivalent to Jeřábek's `KSg + c↑`), whereas quasipolynomial simulation by pure co-contraction-free `KS` remains open.
- **BKZ15 (Part II):** Unconditional fixed depth-$3$ quasipolynomial collapse (`bkz_unconditional_depth3_quasipoly_collapse`) targets the $< 1/2$-error seeded system `bkzSeededDepth3System p hp`, while deterministic unextended `flatAC0ModPFregeSystem` collapse continues to parameterize on `BKZQuasipolyGateRealizability`.
- **Razborov15:** Exponential `Res(k)` bounds target SBI XOR-lifted formulas `liftedTau G f b (4(k²+1)+16)` (whose $n(K+1) > 2n$ variables exceed the generator outputs under base stretch $m = 2n$), `PCR_F` bounds require $(2 : F) \ne 0$ for parity predicates, and bounded-arithmetic corollaries are omitted.
- **Prior Baseline Parameters:** Explicit unproved parameters `RazborovCoreBound`, `BIKPRSSwitchingTranslation` (`AC0CountKEval`), and Paris--Wilkie `PWConstResKTranslation` / `PWRLog*Translation` remain isolated as named `Prop` hypotheses alongside `Hastad21` PBI $5^{-d}$ pullback scope and external repository credits (`cslib-frontier`, `astrogirlnim/SATurday`, `open-goat/pequalnp-proofs`, `mcmorrod-web/lean-complexity-theory`, `Quantyra/*`, and `Mintpath/kw-games-lean`).
