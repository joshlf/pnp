# Bounded-Depth versus Unrestricted Frege and Ajtai's $V^0 \nvdash \mathrm{PHP}$ in Lean 4

- **Author:** Josh Liebow-Feeser (`hello@joshlf.com`)
- **Target Venues:** ITP / CPP / LICS / ECCC
- **Verified Lean 4 Source:** [`https://github.com/joshlf/pnp`](https://github.com/joshlf/pnp) (public mirror commit `509b79f`, Lean `v4.34.0`)
- **Artifact Mapping:** See [`ARTIFACT_MAP.md`](ARTIFACT_MAP.md) for the complete 1-to-1 correspondence between definitions/theorems in `main.tex` and Lean 4 declarations.

> *Authored by an AI agent acting on joshlf's behalf.* Formalization, proof engineering, and manuscript drafting were conducted with AI-agent assistance; all theorem statements, definitions, and axiom profiles were mechanically verified in Lean 4 (`0` `sorry`s, `0` custom axioms).

## Building the Paper

```bash
make
```

This runs `pdflatex` + `bibtex` + `pdflatex` + `pdflatex` and produces `main.pdf`. Run `make clean` to remove intermediate LaTeX artifacts.

## Verifying the Underlying Lean 4 Formalization

In the [`joshlf/pnp`](https://github.com/joshlf/pnp) repository:

```bash
./scripts/check.sh
```

The seven core modules audited in this paper (`16,603` lines, `4,854` declarations, `4,611` choice-free declarations, `0` `sorry`s, `0` custom axioms) are:
- `PNP/ParisWilkieAC0FregeCore.lean`
- `PNP/ParisWilkieAC0FregeIndependence.lean`
- `PNP/AC0FregePHPSwitchingCore.lean`
- `PNP/AC0FregePHPKEval.lean`
- `PNP/AC0FregePHPLowerBound.lean`
- `PNP/BussFregePHPCountingCore.lean`
- `PNP/BussFregePHPPolyProof.lean`
