#!/usr/bin/env bash
# End-to-end verification pipeline for the `joshlf/pnp` Lean 4 codebase.
#
# Run this script from any working directory to verify that every Lean module
# compiles cleanly under strict warning settings (`-DwarningAsError=true`,
# configured in `lakefile.toml`), that no declaration in the project depends on
# axioms beyond Lean's standard three (`propext`, `Classical.choice`,
# `Quot.sound`), and that the axiom-auditing harness itself rejects injected
# axioms and proof holes.
#
# Outputs written under `work/`:
#   - `work/audited-modules.txt`: sorted list of audited `PNP.*` modules.
#   - `work/build.log`: full `lake build` output.
#   - `work/axioms.log`: environment-wide `PNP.Audit.checkModules` report.
#   - `work/audit-regression.log`: negative regression suite results.
#   - `work/check-stamp.json`: SHA-256 manifest of all verified proof inputs.
set -euo pipefail

# Always execute relative to the repository root so `elan`, `lakefile.toml`,
# and relative `PNP/` / `work/` paths resolve consistently.
cd "$(dirname "$0")/.."
mkdir -p work

# 1. Regenerate `PNP/AxiomAudit.lean` so every local `PNP/*.lean` module is
#    imported and audited automatically, leaving no unimported stray files.
python3 scripts/generate_audit.py

# 2. Build all Lean targets; `lakefile.toml` enables `warningAsError = true`,
#    which rejects `sorry` warnings and linter warnings during compilation.
lake build 2>&1 | tee work/build.log

# 3. Run the environment-wide transitive axiom check over all declarations
#    owned by `PNP.*` modules. The Lean audit fails closed on any transitive
#    axiom outside `propext`, `Classical.choice`, and `Quot.sound`, including
#    private and compiler-generated declarations.
lake env lean PNP/AxiomAudit.lean 2>&1 | tee work/axioms.log

# 4. Run negative regression tests proving that the audit harness rejects
#    unexpected public, private, imported-private, unused, and anonymous axioms
#    as well as `sorry` proof holes.
python3 scripts/test_audit.py 2>&1 | tee work/audit-regression.log

# 5. Record a SHA-256 stamp over the verified Lean sources, toolchain/package
#    pins, and verification scripts so downstream packaging can detect drift.
python3 scripts/record_check.py
