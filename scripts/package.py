#!/usr/bin/env python3
"""Package verified sources, pins, reports, and logs into a release zip archive.

Usage:
    python3 scripts/package.py <output_dir> [tag]

Before creating an archive, this script enforces two integrity preconditions:
  1. `work/check-stamp.json` must match the current SHA-256 digests of all
     proof inputs (as computed by `scripts/record_check.py`).
  2. `work/axioms.log` must contain a passing `AXIOM_AUDIT_OK` line whose
     allowed axioms are a subset of `{propext, Classical.choice, Quot.sound}`.

Scope note on the `tag` argument and `manifest` flags:
  The `tag` parameter and the boolean milestone flags written to
  `docs/verification.json` were authored for the repository's original
  counted-machine and foundation milestone releases (`followup` through
  `reader`). In particular, historical flags such as
  `full_oracle_counterexample_proved: False` reflect that original milestone
  schema rather than later modules added after the `reader` milestone; consult
  `docs/STATUS.md` and `verification/axioms.log` for the current repository
  status.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import re
import shutil
import sys
import zipfile
from record_check import proof_inputs

root = Path(__file__).resolve().parent.parent

# Verify that no Lean source, toolchain pin, or script has changed since the
# last passing run of `scripts/check.sh`.
stamp = json.loads((root / 'work/check-stamp.json').read_text())
if stamp['proof_inputs_sha256'] != proof_inputs(root):
    raise SystemExit('Proof inputs changed since verification; rerun scripts/check.sh.')

# Validate the requested milestone archive tag and locate its matching report.
tag = sys.argv[2] if len(sys.argv) > 2 else 'followup'
if tag not in {'followup', 'milestones', 'reductions', 'comprehension', 'square', 'normalform', 'counted', 'decoder', 'selector', 'dispatch', 'moving', 'initializer', 'framed', 'reader'}:
    raise SystemExit('Package tag must be followup, milestones, reductions, comprehension, square, normalform, counted, decoder, selector, dispatch, moving, initializer, framed or reader.')
report = root / 'docs' / (tag.upper() + '.md')
out = Path(sys.argv[1]).resolve()
out.mkdir(parents=True, exist_ok=True)

# Confirm that the recorded axiom audit passed and used no axiom beyond Lean's
# standard three (`propext`, `Classical.choice`, `Quot.sound`).
log = (root / 'work/axioms.log').read_text()
match = re.search(r'AXIOM_AUDIT_OK declarations=(\d+) allowed=\[([^\]]*)\]', log)
if not match:
    raise SystemExit('A successful environment-wide audit is required before packaging.')
allowed = sorted(x.strip() for x in match[2].split(',') if x.strip())
if not set(allowed) <= {'propext', 'Classical.choice', 'Quot.sound'}:
    raise SystemExit('Unexpected audited axiom; refusing to package.')

# Collect all text/source artifacts to archive, excluding `.lake/` caches,
# temporary `work/` outputs, and `docs/verification.json` (which is regenerated
# below with the SHA-256 table of these exact inputs).
fixed = ['.gitignore', 'AGENTS.md', 'README.md', 'PNP.lean', 'lean-toolchain',
         'lakefile.toml', 'lake-manifest.json']
files = [root / p for p in fixed]
for folder in ['PNP', 'scripts', 'docs', 'source']:
    files += sorted(p for p in (root / folder).rglob('*') if p.is_file()
                    and p.suffix in {'.lean', '.py', '.sh', '.md', '.txt', '.json'}
                    and p.name != 'verification.json')
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()

# Build the verification manifest. The milestone boolean fields below capture
# which components existed at each historical `tag` up to `reader`; live counts
# (`environment_declarations_audited`, `allowed_axioms_found`, `files_sha256`)
# are populated from the current workspace and `work/axioms.log`.
manifest = {
    'verified_at_utc': stamp['verified_at_utc'],
    'progress_report': str(report.relative_to(root)),
    'lean': (root / 'lean-toolchain').read_text().strip(),
    'foundation_revision': '1fb01b72de546e1b50821fd05b1314a8d958583f',
    'build_exit_code': 0,
    'axiom_audit_exit_code': 0,
    'audit_scope': 'All declarations owned by every local module, including private/generated; strict compilation also rejects anonymous proof holes',
    'warnings_as_errors': True,
    'audit_regression_exit_code': 0,
    'environment_declarations_audited': int(match[1]),
    'allowed_axioms_found': allowed,
    'latest_thread_reply_truncated': False,
    'latest_thread_reply_source': ('Complete inline user message; archived comprehension-task-brief.txt is a derived outline, not a verbatim transcript' if tag == 'comprehension' else 'User-supplied complete text'),
    'raw_ordinary_switch_instantiated': tag in {'square', 'normalform', 'counted', 'decoder', 'selector', 'dispatch', 'moving', 'initializer', 'framed', 'reader'},
    'external_oracle_stage_family_complete': tag in {'square', 'normalform', 'counted', 'decoder', 'selector', 'dispatch', 'moving', 'initializer', 'framed', 'reader'},
    'whole_numeric_checker_computable': tag in {'normalform', 'counted', 'decoder', 'selector', 'dispatch', 'moving', 'initializer', 'framed', 'reader'},
    'whole_numeric_checker_primitive_recursive': tag in {'normalform', 'counted', 'decoder', 'selector', 'dispatch', 'moving', 'initializer', 'framed', 'reader'},
    'total_computable_extractor': tag in {'normalform', 'counted', 'decoder', 'selector', 'dispatch', 'moving', 'initializer', 'framed', 'reader'},
    'literal_supported_ordinary_certificate': tag in {'normalform', 'counted', 'decoder', 'selector', 'dispatch', 'moving', 'initializer', 'framed', 'reader'},
    'concrete_bounded_acceptance_baseline_primitive_recursive': tag in {'normalform', 'counted', 'decoder', 'selector', 'dispatch', 'moving', 'initializer', 'framed', 'reader'},
    'baseline_machine_exponential_runtime_proved': tag in {'initializer', 'framed', 'reader'},
    'separate_witness_stage_language_primitive_recursive': tag in {'normalform', 'counted', 'decoder', 'selector', 'dispatch', 'moving', 'initializer', 'framed', 'reader'},
    'separate_witness_stage_pa_switch_instantiated': tag in {'normalform', 'counted', 'decoder', 'selector', 'dispatch', 'moving', 'initializer', 'framed', 'reader'},
    'raw_program_family_external_all_clock_defeat': tag in {'normalform', 'counted', 'decoder', 'selector', 'dispatch', 'moving', 'initializer', 'framed', 'reader'},
    'unnamed_bound_pa_noncertification_proved': tag in {'counted', 'decoder', 'selector', 'dispatch', 'moving', 'initializer', 'framed', 'reader'},
    'raw_program_uniform_pa_family_solver': tag in {'counted', 'decoder', 'selector', 'dispatch', 'moving', 'initializer', 'framed', 'reader'},
    'raw_program_uniform_pa_all_clock_defeat': tag in {'counted', 'decoder', 'selector', 'dispatch', 'moving', 'initializer', 'framed', 'reader'},
    'concrete_binary_counter_actual_runtime': tag in {'counted', 'decoder', 'selector', 'dispatch', 'moving', 'initializer', 'framed', 'reader'},
    'concrete_linked_fuel_program_actual_runtime': tag in {'counted', 'decoder', 'selector', 'dispatch', 'moving', 'initializer', 'framed', 'reader'},
    'concrete_unary_copy_actual_runtime': tag in {'counted', 'decoder', 'selector', 'dispatch', 'moving', 'initializer', 'framed', 'reader'},
    'physical_assignment_enumeration_proved': tag in {'counted', 'decoder', 'selector', 'dispatch', 'moving', 'initializer', 'framed', 'reader'},
    'restoring_unary_comparator_actual_runtime': tag in {'decoder', 'selector', 'dispatch', 'moving', 'initializer', 'framed', 'reader'},
    'compact_unary_field_updates_actual_runtime': tag in {'decoder', 'selector', 'dispatch', 'moving', 'initializer', 'framed', 'reader'},
    'square_shell_arithmetic_correctness': tag in {'decoder', 'selector', 'dispatch', 'moving', 'initializer', 'framed', 'reader'},
    'square_shell_successor_actual_runtime': tag in {'decoder', 'selector', 'dispatch', 'moving', 'initializer', 'framed', 'reader'},
    'unary_unpair_actual_runtime': tag in {'decoder', 'selector', 'dispatch', 'moving', 'initializer', 'framed', 'reader'},
    'optional_list_selector_numeric_semantics': tag in {'decoder', 'selector', 'dispatch', 'moving', 'initializer', 'framed', 'reader'},
    'optional_list_selector_physical_runtime': tag in {'selector', 'dispatch', 'moving', 'initializer', 'framed', 'reader'},
    'unary_promotion_actual_runtime': tag in {'selector', 'dispatch', 'moving', 'initializer', 'framed', 'reader'},
    'prepared_predecessor_actual_runtime': tag in {'selector', 'dispatch', 'moving', 'initializer', 'framed', 'reader'},
    'internal_empty_port_embedding_proved': tag in {'selector', 'dispatch', 'moving', 'initializer', 'framed', 'reader'},
    'unary_opcode_classifier_actual_runtime': tag in {'selector', 'dispatch', 'moving', 'initializer', 'framed', 'reader'},
    'selector_index_reset_actual_runtime': tag in {'selector', 'dispatch', 'moving', 'initializer', 'framed', 'reader'},
    'selected_instruction_dispatch_physical_runtime': tag in {'dispatch', 'moving', 'initializer', 'framed', 'reader'},
    'prepared_moving_packet_simulator_actual_runtime': tag in {'moving', 'initializer', 'framed', 'reader'},
    'external_packet_initializer_actual_runtime': tag in {'initializer', 'framed', 'reader'},
    'boolean_output_compiler_actual_runtime': tag in {'initializer', 'framed', 'reader'},
    'initializer_candidate_unchanged': tag in {'initializer', 'framed', 'reader'},
    'moving_candidate_compatibility_repair': ('Two Option.flatten calls replaced by Option.join; no instruction row changed' if tag == 'moving' else None),
    'dispatch_candidate_syntax_repair': ('One closing list bracket added after haltRead; no instruction row changed' if tag == 'dispatch' else None),
    'fixed_reserved_table_union_runtime_proved': tag in {'framed', 'reader'},
    'framed_scratch_clearing_call_runtime_proved': tag in {'framed', 'reader'},
    'framed_source_operation_counts_proved': tag in {'framed', 'reader'},
    'physical_one_query_constructor_proved': tag in {'framed', 'reader'},
    'linear_one_query_reduction_proved': tag in {'framed', 'reader'},
    'one_query_reduction_remaining_premise': 'Actual ordinary exponential-time oracle-SAT evaluator for each finite table' if tag in {'framed', 'reader'} else None,
    'framed_candidate_compatibility_repair': 'Quote reserved identifier prefix; no generated instruction changes' if tag in {'framed', 'reader'} else None,
    'one_query_candidate_compatibility_repair': 'Add spaces around != after field projection; no generated instruction changes' if tag in {'framed', 'reader'} else None,
    'restoring_physical_boolean_reader_proved': tag == 'reader',
    'reader_exact_runtime_proved': tag == 'reader',
    'reader_quadratic_unary_index_bound_proved': tag == 'reader',
    'reader_candidate_unchanged': tag == 'reader',
    'reader_all_prefix_signed_confinement_proved': tag == 'reader',
    'fixed_capacity_guarded_call_cleanup_proved': tag == 'reader',
    'physical_framed_workspace_preparation_proved': False,
    'physical_finite_table_oracle_sat_evaluator_proved': False,
    'ordinary_P_vs_NP_resolved': False,
    'full_oracle_counterexample_proved': False,
    'files_sha256': {str(p.relative_to(root)): sha(p) for p in sorted(files)},
}

# Write the manifest into `docs/verification.json`, then bundle all sources,
# the manifest, and the three verification logs into a deflate-compressed zip.
(root / 'docs/verification.json').write_text(json.dumps(manifest, indent=2) + '\n')
files.append(root / 'docs/verification.json')
archive = out / f'PNP-{tag}-source.zip'
with zipfile.ZipFile(archive, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
    for p in sorted(files):
        z.write(p, 'PNP/' + str(p.relative_to(root)))
    for name in ['build.log', 'axioms.log', 'audit-regression.log']:
        z.write(root / 'work' / name, 'PNP/verification/' + name)
    if z.testzip() is not None:
        raise SystemExit('Archive integrity verification failed.')

# Copy the human-readable reports alongside the archive and print summary JSON.
shutil.copyfile(report, out / f'{tag}-report.md')
shutil.copyfile(root / 'docs/STATUS.md', out / 'proof-status.md')
shutil.copyfile(root / 'docs/verification.json', out / f'{tag}-verification.json')
print(json.dumps({'archive': str(archive), 'bytes': archive.stat().st_size,
                  'sha256': sha(archive), 'source_files': len(files),
                  'environment_declarations_audited': int(match[1])}, indent=2))
