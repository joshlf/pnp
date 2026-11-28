#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p work
python3 scripts/generate_audit.py
lake build 2>&1 | tee work/build.log
lake env lean PNP/AxiomAudit.lean 2>&1 | tee work/axioms.log
# The Lean audit fails closed on any transitive axiom outside the exact list
# propext, Classical.choice, Quot.sound, including private/generated declarations.
python3 scripts/test_audit.py 2>&1 | tee work/audit-regression.log
python3 scripts/record_check.py
