# Counted fuel subroutines and the raw-program PA switch

The complete latest response is preserved verbatim in
`source/counted-simulator-response.txt`. This pass makes concrete progress on its
counted-machine branch and closes its independent uniform PA raw-program branch.
The complete counted universal simulator and the oracle collapse remain open.
P versus NP and the SAT questions Q1–Q4 remain unresolved.

## Actual counted machine work

`BinaryCounter` implements the proposed eight-label decrement/zero-test table
in the existing three-symbol, finite-control machine. Its input is a delimited
little-endian Boolean field; its head begins at the left blank delimiter.
Every write and move is one actual transition. For arbitrary surrounding tapes:

- `positive_executes` transforms `0^j 1 u` to `1^j 0 u` in exactly `3*j+4` steps.
- `zero_executes` restores an all-zero width-r field in exactly `4*r+3` steps.
- `positive_value`, `positive_width`, `call_spec` and `actual_call_spec` give
  arithmetic correctness, width preservation, the `4*r+3` bound, actual TM0
  execution and equality of every cell outside the original bit field.
- The head returns to its original delimiter. Positive and zero are control
  exits, not Boolean outputs; the blank head cannot be a successful answer.
- `positive_potential_identity` proves the proposed seven-unit amortized balance.

`BinaryFuelInitialization` supplies a concrete five-label routine. It transforms
an **already isolated delimited** unary field `1^s0` into `0^s1`, preserves both
surrounding tapes, and returns to the left delimiter in exactly `3*s+4` steps.
The latter field is proved to have binary value `2^s`, so initialization takes
linear time and does not loop `2^s` times.

`BinarySubroutineComposition` relocates actual finite instruction tables and
concatenates them. Every successful source transition, and every finite successful
execution, is preserved with the identical number of steps. It deliberately does
not claim preservation of source invalid transitions: a formerly out-of-range
exit destination can become valid in the combined caller. No large-alphabet or
universal-machine compilation overhead theorem is hidden in this lemma.

`BinaryFuelLoop` implements repeated countdown in an actual eight-row table.
The positive exit performs one real blank-preserving write to restart. Its exact
potential balance is

```
t + 3*ones(bits) = 8*value(bits) + 4*bits.length + 3.
```

Thus total countdown takes at most `8*T+4*r+3` steps. The constant is eight
because the caller's restart costs one additional step per positive decrement;
the seven-unit balance for the counter itself remains unchanged. The proof is
about an actual execution trace, not an assigned arithmetic cost recurrence.

`BinaryFuelProgram` combines initialization, one bridge write, and countdown in
**one concrete 13-state table**. `initializes_and_counts`, `exact_runtime` and
`actual_moves` prove exact runtime

```
8*2^s + 7*s + 9
```

from the isolated unary field to a restored field of `s+1` zeros at the same
left delimiter. This includes the bridge and the final zero test. The theorem
also holds in Mathlib's ordinary three-symbol TM0 transition relation with the
same count. Arbitrary outside cells remain unchanged. Width zero, high-order
zeros, `s=0`, and fuel equal to the exact runtime are covered by the general
proofs or their specializations.

This combined program consumes fuel as a subroutine. It does not parse a whole
bounded-acceptance packet, simulate another program, or return a successful
Boolean result.

`BinaryAssignmentEnumeration` also proves that the real countdown, starting
from an all-ones field of width r, reaches the entry configuration for **every**
r-bit assignment strictly before halting. The all-zero assignment and the unique
empty assignment at r=0 are included. Its prefix cost plus the remaining exact
countdown cost equals the original total. The same statement is exported for
ordinary TM0 execution. This supplies physical enumeration, but does not insert
a circuit-evaluation callback or prove that such a callback preserves the field.

`BinaryUnaryCopy` implements an eleven-state source-preserving unary copier
using the same three-symbol machine. Starting at the left delimiter with a
source of n ones, a separating blank, **n explicitly reserved target blanks**
and a final blank delimiter, it creates a second unary copy, restores the source
and returns the head to the original left delimiter. Both arbitrary exterior
frames remain unchanged. `copies`, `exact_runtime`, `actual_moves` and
`code_actual_moves` establish exactly `3*n*n+8*n+3` real transitions, bounded by
`4*(n+1)^2`. Each intermediate shuttle is counted explicitly. The reserved blank
space is a precondition, not a free allocation or an assumption that arbitrary
existing tape data may be overwritten. This provides a physical copying primitive
for later decoding; it does not yet implement unpairing or full instruction lookup.

## Instruction and budget semantics

`BinaryObservation` makes the selected-instruction boundary explicit:

- Successful explicit halt ignores its stored successor label and succeeds even
  with zero remaining fuel.
- An active step requires a selected row/cell, an in-range successor, and one
  of opcodes 1–5. Invalid successors and opcodes produce no successful answer.
- A successful halt reached at exactly the supplied budget is observed.
- Missing instructions and invalid active instructions remain unsuccessful at
  all budgets.

The concrete encoded `haltWithUnusedInvalidRow` example has an ignored successor
999 and an unreachable row with opcode 999, yet correctly returns its explicit
Boolean halt. A future simulator must not reject unused malformed rows or apply
the active successor check before recognizing explicit halt.

## Uniform PA raw-program results

`ArithmeticEvaluationPersistence` proves successful-output persistence and
uniqueness across arbitrary arithmetic-model budgets. Its literal PA exports
include `pa_evaluate_persistence` and `pa_successful_output_unique`; the proof
respects the ignored successor of an explicit halt.

`ArithmeticPowerLaws` proves represented power addition/multiplication,
monotonicity, the square estimate, and domination at arbitrary model parameters.
`pa_explicit_channel_domination` uses the requested witness

```
c' = c*2^k,  m = 2*(c'+k+p+2),  N = 2^m.
```

`ArithmeticRawProgramDiagonal` defines the first successful fast-run family with
the original program enumeration. `pa_all_clock_defeat` and
`pa_no_clock_certificate` quantify over p, e, c and k **inside PA**, including
nonstandard parameters. Domination establishes that some fast stage exists;
uniqueness compares the least successful run with the certified run at its
possibly different budget. There is no domination assumption at the least
stage. `family_external` proves exact standard correspondence with the existing
external `RawProgramDiagonal.language` on HFS-encoded Boolean words.

`ArithmeticFiniteCollection` uses full PA induction with the family parameter
held fixed. Its finite collection and paired-vector choice schemas supply:

- `ArithmeticRectangularSupport.pa_successful_channel_bound`, the proposed
  single H bounding witnesses in every successful channel below p.
- `pa_support_representation`, internally chosen activity and length vectors
  representing the entire family on all inputs.

No computable support-selection function is claimed. The internal vectors need
not be those selected by the external `Classical.choose` definition.

The six `ArithmeticRectangular*` modules implement the new variable-length
compiler. It has prefix labels e, zero-counting labels `p+e*(H+1)+j`, sink
`p+p*(H+1)`, and an extra halt row. The represented code is an actual numeric
instruction table. A remaining-input induction proves successful output after
one move per input bit and one final Boolean write. The zero-state residual uses
the individual stored length, rather than a common endpoint.

The compiler accepts arbitrary numeric data using a clipped-language convention:
entries with stored length greater than H are inactive. This makes execution
unconditional. Collected support satisfies `TableData`, so the clipping disappears
for the intended family. `pa_rectangular_compiler`, `pa_uniformTables` and
`ArithmeticRectangularSolver.pa_raw_solver_exists` give the literal uniform PA
contracts, with coefficient and exponent both one. Compiler construction time
and minimal execution time are not asserted by these upper-bound theorems.

## A separate stronger switch

`ArithmeticRawProgramSwitch.language` is the length-bounded least-proof switch
for the new raw-program family. `matrix(e)` is literally an existentially
quantified coefficient, exponent and their packed candidate, followed by the
ordinary all-input certificate for this language.

All four computational/transport premises are discharged. The checked result is:

```
PA proves: there exists e with some polynomial clock certifying the new language.
Under consistency of PA:
  for every standard e, PA cannot prove that e has any such polynomial clock.
```

The cutoff is the **raw program e**, independent of the existentially quantified
clock. This is stronger than excluding each particular program-and-clock pair.
The proof uses existential elimination inside PA, not extraction of a clock from
a PA proof. `ordinary_switch` has PA consistency as its only metatheoretic
hypothesis; `pa_solver_exists` requires no consistency hypothesis.

`constructive_consequences` also supplies the existing negative-translation
Heyting double negation, nonexistence and nonstability results for this matrix.
No supported Π₁ classification, faithful-erasure theorem, or PR membership theorem
is asserted for this **new switched formula**. The raw family itself has its
previously checked PR membership theorem. Prior explicit-clock switches and their
supported/faithful and witness-stage results remain unchanged.

## Remaining work

The primary unresolved step is still the counted universal simulator. In
particular, the following have not been built and costed as one actual machine:

1. Physical packet validation, copying its fields, and initializing simulation
   storage from ordinary input, including rejection of malformed packets.
2. Exact decoding/lookup of the selected instruction in the original numerical
   program encoding, retaining its existing malformed-code behavior.
3. Tape scans, simulated reads/writes/moves, instruction dispatch, and fuel checks
   with explicit head positions, scratch restoration and a proved arena bound.
4. Any fixed-block alphabet compilation needed by the implementation, including
   setup and output extraction, with counted expansion into the current machine.
5. The resulting total polynomial-overhead ledger and the actual baseline program
   with exponential runtime in physical packet length.

The next decoder work is counted unary arithmetic for the existing square-pair
projections and selected row/index traversal, using the restoring copy and scan
primitives. The traversal needs an explicit presence flag: absence must be distinguished from a present `(0,0)`
halt instruction. Only selected rows should control invalidity. Halt recognition
must precede active successor validation and the fuel-zero test.

Once that simulator theorem exists, the concrete exhaustive circuit evaluator
V_S and the charged one-query oracle wrapper U_S still need construction, query
formation, scratch/table preservation and their runtime bounds. Uniform PA
internalization of the full oracle construction remains separate. The response's
optional emitted certificate/normalizer program numerals are also not supplied;
previous computability and totality results remain at their stated level.

## Verification

Every new module was strictly built, and independent read-only reviews checked
the machine counts/frames and the arithmetic quantifier/model boundaries. No
concrete defects were found. The final repository-wide `./scripts/check.sh` passed 1,426 strict build jobs,
audited 6,785 owned declarations across all 121 proof/support modules, and passed
all eight audit regressions. The only transitive axioms found were `propext`,
`Classical.choice`, and `Quot.sound`; no `sorry`, `admit` or custom axioms were
accepted. This pass adds 19 modules and 841 audited declarations over the
normal-form snapshot. Dependency pins are unchanged.
