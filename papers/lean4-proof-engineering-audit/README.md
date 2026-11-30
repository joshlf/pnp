# 4D-Pareto Proof Engineering and Zero-Trust Kernel Auditing at Scale in Lean 4

- **Target Venues:** CPP / ITP (Systems & Proof-Engineering Pearl)
- **Author:** Josh Liebow-Feeser (`hello@joshlf.com`)
- **Primary Artifacts:** Zero-trust axiom-auditing pipeline (`PNP/AuditSupport.lean`, `PNP/AxiomAudit.lean`, `scripts/generate_audit.py`, `scripts/test_audit.py`, `scripts/record_check.py`, `scripts/check.sh`, `docs/verification.json`) and empirical Lean `v4.34.0` optimization studies across `OPT-01`..`OPT-80` (`67` distinct modules, `6,939` exports), `OPT-OT-01`..`16`, tree/LLL/TFNP passes (`OPT-T01`..`T21`, `OPT-LLL-{CORE,PHASE-A}-P1`, `OPT-PHYS-TM-TFNP-P1`), `REJ-01`..`REJ-07`, and `REJ-T01`, verified against `joshlf/pnp` (`6705762`: `768` audited modules across `769` `PNP/*.lean` files totaling `1,428,897` LoC, `295,734` declarations, `3,736` strict `-DwarningAsError=true` build jobs, `8/8` negative audit regressions).

## Building the Paper

```bash
make clean && make
```

The build produces `main.pdf` using `pdflatex` and `bibtex` with zero LaTeX errors, zero undefined references, and zero BibTeX warnings.

## Verifying the Audit Harness

From the root of the Lean repository (`https://github.com/joshlf/pnp`):

```bash
./scripts/check.sh
python3 scripts/test_audit.py
```

See [`ARTIFACT_MAP.md`](ARTIFACT_MAP.md) for the exact correspondence between paper sections, optimization patterns, negative regressions, and Lean/Python artifacts.

## Disclosure of AI Assistance

In accordance with open authorship norms, portions of the Lean 4 refactoring, benchmarking scripts, and manuscript drafting were carried out with AI coding and writing assistants under human architectural direction, theorem specification review, and automated Lean 4 kernel auditing (`Lean.collectAxioms`, zero `sorry`, zero custom axioms). All scientific claims and error accountability remain the author's responsibility.
