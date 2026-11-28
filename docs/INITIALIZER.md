# External initializer and Boolean baseline

Completed: `BinaryExternalInitialization.intended_initialization` discharges
the exact supplied 484-state initializer contract, and
`BinaryExternalDecider.intended_baseline` discharges the exact supplied
3,402-state Boolean baseline contract. Every ordinary external input is covered,
including malformed words. The valid initialization count, all-input quadratic
initialization bound, and final `2^(5*m+18)` baseline clock are proved from
actual one-tape execution traces. No initializer or simulator premise remains.
The full strict build and transitive axiom audit pass, with all eight audit
regressions passing.

## Source and literal tables

The complete response is archived in
`source/external-initializer-response.txt`. Its inline Lean candidate is
`PNP/ExternalInitializerCandidate.lean`. A whitespace-insensitive comparison
confirms that the candidate matches the response’s sole inline Lean source.
Its supplied simulations are supporting context, not verification evidence
for these theorems.

`ExternalInitializerTableFacts` checks 372 initializer blocks and 484 states,
with distinct names. The complete baseline has 373 blocks and 3,402 states,
also with distinct names. The initializer metadata checks patch indices and
named references against the finite source layout. Strings, list generation,
and relocation construct these fixed tables; they are not target-machine
instructions.

The input is the existing ordinary `Word = List Bool` representation, initialized
by `BinaryMachine.initial`. The intended valid encoding is

```
0 U(e) U(n) x U(s),   n = x.length,   U(k) = 1^k 0.
```

Its length is `m = e + 2*n + s + 4`. This is not a claim about arbitrary initial
tapes containing internal blanks.

## Prepared physical layout

For a valid input, the exact requested endpoint is

```
(ready, B^(e+n+3), headDefault(x), K(e,s) ++ tail(x))
K(e,s) = payload e 0 (4*e+2) (0^s ++ [1]).
```

Here `B` denotes a blank tape symbol and input bits are mapped to their existing
Boolean tape symbols. The original program and length counters lie to the left
and have been physically erased. The current target label is zero; the
workspace parameter is `4*e+2`; the binary fuel has width `s+1` and numerical
value `2^s`. The payload length is `5*e+s+13`.

`BinaryTapeCongruence` proves that equal `toConfig` representations transport
an actual successful trace with exactly the same number of transitions and
produce equal final physical configurations. It also proves step, halt-output,
bounded-run count, and bounded-output congruence. Appending finite blank padding
to either represented half-tape preserves `toConfig`.

This equality only identifies representations of the same physical tape. It
does not copy input, allocate nonblank workspace, erase markers, or move the
physical head. Those operations require the initializer's counted traces.

## Checked parsing and malformed inputs

`BinaryExternalParser.raw_valid` proves an exact physical trace from the framed
valid external encoding to four separate fields. `valid` transports that trace
to the ordinary `initial (encode e x s)` configuration and returns a configuration
`toConfig`-equal to

```
B 1^e B 0^n B x B 1^s B.
```

Its exact count is

```
parserCost(e,n,s) = 3*n*n + 21*n + 2*e + 7*s + 29.
```

The checked insertion helper shifts a contiguous binary field right one cell
in `5*w.length+5` transitions. The length loop marks one unary counter cell per
input bit and moves that bit across the separating blank. Every scan, marker
write, field shift, terminator check, and return is counted. The parser does
not begin a target-machine computation.

`ExternalParserCases` gives an exhaustive decomposition of the actual codec's
failed parses. `BinaryExternalRejection` and `BinaryExternalMalformedPaths`
prove the physical paths for empty input, a leading one, unterminated program
or length fields, too few input bits, an unterminated exponent field, and extra
trailing input. Each rejection executes a real false write and enters the
explicit `rejectHalt` row.

`BinaryExternalMalformed.malformed` combines those paths with their arithmetic
bounds. For every ordinary word `y` with `BoundedAcceptance.parse y = none`,
it supplies an actual trace of at most `256*(y.length+1)^2` transitions, ending
at `rejectHalt` with a physical false head and `step program final = none`.
These bounds use the malformed word and its real partial-field decomposition;
no decoded parameters are invented for failed parses. Every such case remains
inside validation and its rejection continuation.

## Checked allocation and packet construction

`BinaryExternalSourceLoop` marks and restores the original program field while
crossing the intervening fields and invoking actual first-field increment calls.
A batch of `c` increments consumes exactly `c` supplied blank cells. The source
loop counts all outward and return scans, increments, source marks, and their
restoration. The original source field and both exterior frames are retained.

`BinaryExternalAllocation.allocates` first copies `e`, then uses seven constant
increments and four further increments per original program-field one to create
the `4*e+7` unary reservoir. The exact resulting fields are

```
B 1^e B 0^n B x B 1^e B 1^(4*e+7) B 1^s B.
```

Allocation consumes an explicit blank suffix of length `5*e+9`: two cells for
the inserted field separators, `e` for the copied program, and `4*e+7` for the
reservoir. Its exact count is

```
allocationCost(e,n,s) =
  23*e*e + 8*e*n + 10*e*s + 119*e + 10*n + 24*s + 129
    + (if s=0 then 0 else 10*e+14).
```

The empty/nonempty exponent branch is inherited from the existing compact
first-field increment and is retained in the proved count. Cases `e=0`, `n=0`,
and `s=0` are included.

`BinaryExternalPacket.constructs` physically turns the reservoir into dispatcher
blanks and its first false fence, creates the unary exponent terminator, invokes
the checked fuel initializer, and writes the final fence. It consumes exactly
two additional supplied blank cells and takes

```
packetCost(e,s) = 26*e + 7*s + 65.
```

The resulting suffix is exactly the existing payload for label zero, workspace
`4*e+2`, and fuel `0^s ++ [1]`; the original parser fields and target word remain
intact to its left.

`BinaryExternalAllocatedPacket.prepares` composes these two physical phases.
It starts from the parser's four-field layout with `5*e+11` explicit trailing
blanks and returns at `packet.done` on the payload’s initial blank.
Both exterior frames are arbitrary and preserved. Supplying those trailing
blanks in the ordinary-input application uses the proved equality of infinite
tapes; all writes that turn them into occupied fields remain counted.

## Checked rotation, placement, and cleanup

The initializer reuses the earlier rotation generators with different global
addresses and return labels. `ExternalRotationCopyNodes`,
`BinaryExternalRotationTables`, and `BinaryExternalRotationCopy` prove membership,
installed row lookups, target ranges, and four-transition cell-copy paths in the
actual initializer program. This is an execution instantiation, not an inference
from having equal generator source text.

`BinaryExternalRotationLeft.packet_move_left` and
`BinaryExternalRotationRight.packet_move_right` each prove an exact runtime of
`5*K.length+1`. They accept arbitrary exterior tape frames, including empty
sides, and preserve literal finite tape layouts. The left routine returns to
`rotate.back`; the right routine returns to `ready`.

`BinaryExternalPlacementLoop` uses the original length counter to move the
completed packet left across exactly the input bits. It marks one false counter
bit true per iteration. Its general invariant contains an already processed
counter prefix, a reversed remaining input prefix, the completed packet, and
an arbitrary preserved suffix. With `j` processed bits and `r` remaining bits,
the remaining loop's exact count is

```
2*j*r + 3*r*r + 6*r + 5*r*K.length.
```

Each iteration includes both scans, the entire physical packet rotation, and
the return to the length counter. No high-level block movement is charged as a
single transition.

`BinaryExternalWipe.erase_ones` physically writes blank and moves left for each
unary cell, using two transitions per cell. `wipe` erases both original counters,
returns across the resulting blanks, and restores the temporary packet marker
in exactly `3*e+3*n+5` transitions. Its output has `e+n+2` left blanks; the final
right packet rotation adds the remaining blank before the target input head.

`BinaryExternalPlacement.places` composes the initial scans, all left rotations,
cleanup, and final right rotation. Its generic count is

```
3*n*n + 12*n + 3*e + 5*(n+1)*K.length + 11.
```

`BinaryExternalPlacement.initialized` specializes the completed payload and
proves a literal endpoint equal to `prepared ready e x s`, with exact count

```
3*n*n + 25*e*n + 5*n*s + 77*n + 28*e + 5*s + 76.
```

The empty-input case is included. The physical head then rests on a blank,
with the same packet immediately to its right.

## Boolean terminal compilation

`BinaryBooleanize` proves the literal candidate transformation for any source
program. Every successful source step remains the same successful step. Active
successor validity is checked against the old program length, so appending a
halt row cannot revive an invalid source successor.

Starting at an in-range source label, a successful source trace retains that
range. At its halted final configuration, the transformed program executes one
actual write, writing true exactly when the original observation is
`some true`, and enters an appended explicit halt row. Missing instructions,
invalid active instructions, blank halts, and successful false outputs become
false. An explicit opcode-zero halt keeps the original semantics in which its
stored successor is irrelevant to the observed answer.

The transformed trace therefore has exactly one extra transition. The module
exports counted execution, bounded execution/output, and numerical-code
correspondence. It does not assume a special final control label from the
prepared simulator's theorem.

## Exact baseline assembly

`BinaryExternalBaselineTable` proves
`BinaryExternalBaselineAssembly.baseline_split`, identifying the literal complete
table as

```
initializerProgram.set 480 [(484,3), (484,4), (484,5)]
  ++ relocate 484 (booleanize movingPacketProgram).
```

The initializer's ready row at 480 is empty before patching. Its reject-halt
row is at 482. The appended kernel begins at 484. The exact identity is checked
without changing any candidate instruction.

`BinaryExternalBaselineAssembly.initial_execution` transports every successful
initializer trace unchanged. Such a trace cannot execute the old empty ready
row. `ready_step` then performs one actual symbol-preserving write into the
kernel, preserving blank, false, or true as appropriate. The malformed-input
reject row keeps its explicit physical false output in the larger table.

`kernel_execution` relocates the Booleanized kernel trace with no additional
transitions. `kernel_final_output` checks the actual appended halt opcode and
physical Boolean head after relocation; it does not identify a control tag with
an output bit.

`BinaryExternalBaseline.kernel_prepared` uses the completed moving-packet
simulator, exact-count blank-padding transport, and Booleanization to execute
from the actual prepared initializer layout. `ready_prepared` adds the one
charged entry write. These prepared-call theorems have no initializer-correctness
premise.

`BinaryExternalBaseline.baseline_of_initialization` then proves the explicitly
conditional implication

```
IntendedInitialization -> IntendedBaseline.
```

It handles every ordinary input word by splitting the existing parser:
valid inputs execute the prepared Boolean kernel; malformed inputs keep their
physically written false halt. The only premise is the concrete initializer
contract, including its successful and malformed-input branches.
`BinaryExternalInitialization.intended_initialization` supplies this premise,
and `BinaryExternalDecider.intended_baseline` instantiates the implication.
No additional machine, linking, output, or clock assumption remains.

## Checked clock bounds

The four checked phase counts—parser, allocation, packet construction, and
placement—sum to the candidate's exact `validCost` polynomial

```
23*e*e + 33*e*n + 10*e*s + 6*n*n + 5*n*s
  + 175*e + 108*n + 43*s + 299
  + (if s=0 then 0 else 10*e+14)
```

`ExternalInitializerBounds` proves that this polynomial is at most
`32*(m+1)^2` for encoded or successfully parsed inputs.
`BinaryExternalInitialization.total_cost` proves the exact sum identity, and
`valid` composes the physical phase traces at that count, starting from the
ordinary input initializer. The independent malformed-input theorem has the
looser bound `256*(m+1)^2`, so the complete candidate interface uses that
all-input allowance.

The fuel equations are proved for `0^s ++ [1]`. Substituting its length `s+1`,
value `2^s`, and workspace `4*e+2` in the existing prepared simulator budget gives

```
(2^s+1) * (256*(2*e+4)^4 + 35*e + 9*s + 96).
```

For `e,s <= m`, the complete ledger

```
256*(m+1)^2 + 1
  + (2^s+1) * (256*(2*e+4)^4 + 35*e + 9*s + 96) + 1
```

is at most `2^(5*m+18)`. The two additional transitions are precisely the ready
transfer and the terminal Boolean write. The rejection allowance also fits this
clock.

Consequently the concrete baseline has exactly the requested numerical
program statement:

```
evalCode baselineCode y (2^(5*y.length+18))
  = some (BoundedAcceptance.baseline y).
```

The runtime parameter here is the length of the ordinary external encoded word.
This closes the earlier prepared-input limitation: parsing, physical workspace
creation, placement, cleanup, entry transfer, simulation, and output compilation
are all included.

## Aggregate, ordinary TM0, and remaining scope

`BinaryExternalInitialization.continuation` composes allocation, packet creation,
and placement on an explicitly blank-padded parsed configuration. `parsed_padding`
identifies that finite blank suffix with the parser's actual physical tape, and
`valid` transports the continuation with its exact count. The final successful
configuration is `toConfig`-equal to the supplied `prepared` expression, exactly
as requested by the candidate. `intended_initialization` joins this result with
the exhaustive malformed-input theorem.

`BinaryExternalInitialization.actual_moves` gives the exact valid-input count
in ordinary three-symbol Mathlib TM0 semantics. `BinaryExternalDecider.evaluates`
gives the complete table's bounded Boolean evaluation; `actual_moves` supplies
an actual TM0 execution within the same external-word clock, a physically halted
final state, and the correct Boolean symbol under its head. `prefix_span` bounds
every actual execution prefix within that clock by

```
span <= y.length + 2^(5*y.length+18) + 1.
```

This is the standard coarse arena bound from charged one-cell transitions. It
does not assert a sharper local workspace invariant.

The finite-table oracle-collapse theorem and uniform PA internalization remain
separate mathematical obligations. The ordinary-machine
baseline result by itself does not establish either theorem, nor a P-versus-NP
conclusion. Previously completed switch, checker/extractor, dispatcher, prepared
simulator, and external oracle-family results keep their documented scopes.

## Verification status

The complete initializer and baseline chain passed its targeted strict build
through `PNP.BinaryExternalDecider` (1,129 build jobs). The proofs introduce no
custom axiom or machine-correctness assumption. Independent read-only reviews
found no issue in the physical rotations, allocation's explicit spare blanks,
packet construction, placement, cleanup, aggregate contracts, or final runtime
scope.

The complete `./scripts/check.sh` passes 1,526 strict build jobs. Its audit
covers all 8,963 owned declarations across 220 proof/support modules, including
private and generated declarations. Only `propext`, `Classical.choice`, and
`Quot.sound` appear in the transitive axiom closure. All eight audit regressions
pass. This adds 36 modules and 474 audited declarations over the preceding
prepared-simulator snapshot. No proof holes, custom axioms, or `native_decide`
are accepted. Dependency pins have not been changed.

The verification stamp hashes every proof input. `docs/verification.json`
records source hashes and checked results; the delivery manifest additionally
records archive integrity, exact supplied-source preservation, unchanged
candidate tokens, dependency pins, and verified report copies.
