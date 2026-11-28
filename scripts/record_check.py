#!/usr/bin/env python3
"""Stamp successful verification; invoked only at the end of check.sh."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json

def proof_inputs(root):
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
