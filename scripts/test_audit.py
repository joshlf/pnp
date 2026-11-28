#!/usr/bin/env python3
"""Negative regression suite for the `PNP.Audit.checkModules` axiom auditor.

Verifying that `PNP/AxiomAudit.lean` passes is meaningful only if the auditor
actually rejects forbidden axioms and proof holes in every form Lean allows.
This script generates small standalone Lean fixtures under
`work/audit-regression/` and checks that:

1. A clean theorem using only standard axioms is accepted.
2. Public, private, anonymous (`example`), and completely unused custom axioms
   are rejected with an `unexpected axiom` diagnostic.
3. `sorry` proof holes are rejected both by the auditor (as `sorryAx`) and, for
   anonymous `example` declarations that may not remain in the environment, by
   strict compilation (`-DwarningAsError=true`).
4. Private axioms hidden inside a separately compiled imported `.olean` module
   (even when no public declaration references them) are still caught when the
   importing module runs `PNP.Audit.checkModules`.

Invoked automatically by `scripts/check.sh`. Exits non-zero on any mismatch.
"""
from pathlib import Path
import subprocess
root = Path(__file__).resolve().parent.parent
folder = root / 'work' / 'audit-regression'
folder.mkdir(parents=True, exist_ok=True)

# Single-file test cases: `(lean_source_snippet, should_pass)`.
cases = {
    'Allowed': ('theorem simple : True := True.intro', True),
    'Unexpected': ('axiom unexpected : False\ntheorem dependent : False := unexpected', False),
    'Private': ('private axiom concealed : False\nprivate theorem dependent : False := concealed', False),
    'Anonymous': ('axiom concealed : False\nexample : False := concealed', False),
    'ProofHole': ('theorem unfinished : False := by sorry', False),
    'Unused': ('axiom unused : False\ntheorem simple : True := True.intro', False),
}
for name, (source, expected) in cases.items():
    p = folder / (name + '.lean')
    p.write_text('import PNP.AuditSupport\n' + source
                 + '\nrun_cmd PNP.Audit.checkModules (← Lean.getEnv).mainModule\n')
    r = subprocess.run(['lake', 'env', 'lean', str(p)], cwd=root,
                       text=True, capture_output=True)
    passed = r.returncode == 0
    if passed != expected or (not expected and 'unexpected axiom' not in r.stdout + r.stderr):
        raise SystemExit(f'Unexpected audit result for {name}:\n{r.stdout}{r.stderr}')
    print(f'{name}: {"accepted" if passed else "rejected"} as expected')

# Cross-module regression check: imported private declarations must be audited
# as well as current-module declarations. The fixture deliberately defines no
# public declaration referencing `concealed`, ensuring the auditor scans all
# environment entries owned by the imported module rather than only traversing
# dependencies from public exports.
fixture = folder / 'ImportedPrivate.lean'
fixture.write_text('import PNP.AuditSupport\nprivate axiom concealed : False\n')
r = subprocess.run(['lake', 'env', 'lean', '-o', str(fixture.with_suffix('.olean')), str(fixture)],
                   cwd=root, text=True, capture_output=True)
if r.returncode:
    raise SystemExit(f'Fixture compilation failed:\n{r.stdout}{r.stderr}')
consumer = folder / 'CheckImported.lean'
consumer.write_text('import ImportedPrivate\nrun_cmd PNP.Audit.checkModules `ImportedPrivate\n')
import os
env = os.environ.copy()
env['LEAN_PATH'] = str(folder) + (os.pathsep + env['LEAN_PATH'] if env.get('LEAN_PATH') else '')
r = subprocess.run(['lake', 'env', 'lean', str(consumer)], cwd=root, env=env,
                   text=True, capture_output=True)
if not r.returncode or 'unexpected axiom' not in r.stdout + r.stderr:
    raise SystemExit(f'Imported private axiom escaped the audit:\n{r.stdout}{r.stderr}')
print('Imported unused private axiom: rejected as expected')

# Anonymous `example` declarations do not persist as named environment
# constants, so an environment-only audit cannot see them. Verify that Lean's
# `-DwarningAsError=true` flag (enabled project-wide in `lakefile.toml`)
# rejects an anonymous `sorry` at elaboration time.
anonymous = folder / 'AnonymousHole.lean'
anonymous.write_text('import PNP.AuditSupport\nexample : False := by sorry\n')
r = subprocess.run(['lake', 'env', 'lean', '-DwarningAsError=true', str(anonymous)],
                   cwd=root, text=True, capture_output=True)
if not r.returncode or 'sorry' not in r.stdout + r.stderr:
    raise SystemExit(f'Anonymous proof hole escaped strict compilation:\n{r.stdout}{r.stderr}')
print('Anonymous proof hole: rejected by strict compilation as expected')
