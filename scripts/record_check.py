#!/usr/bin/env python3
"""Record a SHA-256 verification stamp for the current proof inputs.

Invoked as the final step of `scripts/check.sh` only after `lake build`,
`PNP/AxiomAudit.lean`, and `scripts/test_audit.py` have all exited cleanly.
The resulting `work/check-stamp.json` file binds a UTC timestamp to the exact
SHA-256 digests of the Lean sources, toolchain and dependency pins, and
verification scripts, allowing `scripts/package.py` to refuse packaging if any
input was modified after the last verified run.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json

def proof_inputs(root):
    """Return a deterministic `{relative_path: sha256}` map of all proof inputs.

    The hashed set covers the top-level library root (`PNP.lean`), toolchain
    and package lockfiles (`lakefile.toml`, `lake-manifest.json`,
    `lean-toolchain`), every `.lean` module under `PNP/`, and every `.py` or
    `.sh` verification script under `scripts/`. Changing any of these files
    invalidates an existing `work/check-stamp.json`.
    """
    paths = [root / p for p in ['PNP.lean', 'lakefile.toml', 'lake-manifest.json', 'lean-toolchain']]
    paths += sorted((root / 'PNP').rglob('*.lean'))
    paths += sorted(p for p in (root / 'scripts').iterdir() if p.suffix in {'.py', '.sh'})
    return {str(p.relative_to(root)): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}

if __name__ == '__main__':
    root = Path(__file__).resolve().parent.parent
    stamp = {'verified_at_utc': datetime.now(timezone.utc).isoformat(),
             'command': './scripts/check.sh', 'proof_inputs_sha256': proof_inputs(root)}
    (root / 'work/check-stamp.json').write_text(json.dumps(stamp, indent=2) + '\n')
    print('Verification stamp recorded for current proof inputs.')
