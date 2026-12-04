# Checked snapshot

These records preserve the successful `./scripts/check.sh` run for the current
proof sources: 6,319 build jobs, 723,866 owned declarations in 2121 proof/support
modules, and eight audit regressions. Only `propext`, `Classical.choice` and
`Quot.sound` occur in the transitive axiom closure. `check-stamp.json` records
hashes of every proof input.

The packaged file hashes and proof-input stamp were rechecked before committing.
Fresh checks write to ignored `work/`; these committed files preserve this
snapshot. Earlier full-check logs and manifests under `history/` remain
historical records. Their ZIP archives are not required for this checkout.

Read `../docs/BEYOND_PNP_AND_POSSIBILITY_TREE.md`, `../docs/WAVES_0_4_SUMMARY.md`,
`../docs/EFFICIENCY_AND_GENERALIZATIONS.md`, `../docs/ARCHITECTURE_DECISION.md`,
and `../docs/STATUS.md` for completed results and remaining obligations.
