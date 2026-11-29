# Bounded-Depth, Modular, and Unrestricted Frege Separations and Ajtai's $V^0 \nvdash \mathrm{PHP}$ in Lean 4

- **Author:** Josh Liebow-Feeser (`hello@joshlf.com`)
- **Target Venues:** ITP / CPP / LICS / ECCC
- **Verified Lean 4 Source:** [`https://github.com/joshlf/pnp`](https://github.com/joshlf/pnp) (public mirror commit `2d48fbf`, Lean `v4.34.0`)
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

The eighteen modules audited in this paper (`49,162` lines, `14,287` declarations, `12,809` choice-free declarations, `14,287` computable declarations, `0` `sorry`s, `0` custom axioms) are:
- `PNP/ParisWilkieAC0FregeCore.lean` (`2,830` LoC)
- `PNP/ParisWilkieAC0FregeIndependence.lean` (`3,098` LoC)
- `PNP/AC0FregePHPSwitchingCore.lean` (`3,498` LoC)
- `PNP/AC0FregePHPKEval.lean` (`2,282` LoC)
- `PNP/AC0FregePHPLowerBound.lean` (`1,028` LoC)
- `PNP/BussFregePHPCountingCore.lean` (`2,499` LoC)
- `PNP/BussFregePHPPolyProof.lean` (`1,368` LoC)
- `PNP/AC0FregeTseitinCore.lean` (`3,137` LoC)
- `PNP/AC0FregeTseitinSeparations.lean` (`3,490` LoC)
- `PNP/ModularFregeCore.lean` (`3,474` LoC)
- `PNP/ModularFregeTranslation.lean` (`3,478` LoC)
- `PNP/ModularFregeParisWilkie.lean` (`3,322` LoC)
- `PNP/ModularFregeRefutations.lean` (`3,179` LoC)
- `PNP/ModularFregeSeparations.lean` (`2,824` LoC)
- `PNP/ModularFregeXorFlatCore.lean` (`3,011` LoC)
- `PNP/ModularFregeGridRefutation.lean` (`2,997` LoC)
- `PNP/ModularFregeGridAssembly.lean` (`2,091` LoC)
- `PNP/ModularFregeHierarchy.lean` (`1,556` LoC)
