# Bounded-Depth, Modular, and Unrestricted Frege Separations, Pigeonhole Phase Transitions, Deletion-Based Interference Systems, and Ajtai's $V^0 \nvdash \mathrm{PHP}$ in Lean 4

- **Author:** Josh Liebow-Feeser (`hello@joshlf.com`)
- **Target Venues:** ITP / CPP / LICS / ECCC
- **Verified Lean 4 Source:** [`https://github.com/joshlf/pnp`](https://github.com/joshlf/pnp) (public mirror commit `b408a1a`, Lean `v4.34.0`)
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

The forty-seven modules audited in this paper (`99,101` lines, `23,388` declarations, `12,285` exported, `4,829` `#[]` zero-axiom, `20,151` choice-free [`86.16%`], `23,360` computable [`99.88%`], `28` `noncomputable` `MvPolynomial`-backed algebraic proof builders in the onto/bijective pigeonhole pillar, `0` `sorry`s, `0` custom axioms) are:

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
