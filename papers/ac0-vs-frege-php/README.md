# Bounded-Depth, Modular, and Unrestricted Frege Separations and Ajtai's $V^0 \nvdash \mathrm{PHP}$ in Lean 4

- **Author:** Josh Liebow-Feeser (`hello@joshlf.com`)
- **Target Venues:** ITP / CPP / LICS / ECCC
- **Verified Lean 4 Source:** [`https://github.com/joshlf/pnp`](https://github.com/joshlf/pnp) (public mirror commit `6705762`, Lean `v4.34.0`)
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

The twenty-three modules audited in this paper (`54,363` lines, `15,423` declarations, `8,405` exported, `3,268` `#[]` zero-axiom, `14,016` choice-free, `15,423` computable, `0` `sorry`s, `0` custom axioms) are:
- `PNP/ParisWilkieAC0FregeCore.lean` (`2,830` LoC)
- `PNP/ParisWilkieAC0FregeIndependence.lean` (`3,098` LoC)
- `PNP/AC0FregePHPSwitchingCore.lean` (`3,498` LoC)
- `PNP/AC0FregePHPKEval.lean` (`2,282` LoC)
- `PNP/AC0FregePHPLowerBound.lean` (`1,028` LoC)
- `PNP/BussFregePHPCountingCore.lean` (`2,499` LoC)
- `PNP/BussFregePHPPolyProof.lean` (`1,368` LoC)
- `PNP/AC0FregeTseitinCore.lean` (`3,138` LoC)
- `PNP/AC0FregeTseitinSeparations.lean` (`3,490` LoC)
- `PNP/ModularFregeCore.lean` (`3,189` LoC)
- `PNP/ModularFregeTranslation.lean` (`3,123` LoC)
- `PNP/ModularFregeParisWilkie.lean` (`3,322` LoC)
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
