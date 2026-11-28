# Prepared moving-packet simulation

This pass follows the response preserved in `source/moving-packet-response.txt`,
based on commit `f6ad70004bf87a54e4265a69a95b5c8820a43c0c`. Its inline candidate is
preserved in `MovingPacketCandidate`. Two unavailable uses of
`(targets[b]?).flatten` were replaced by Lean's equivalent `Option.join`.
No instruction row, reference, block order, or numerical convention was changed.
The supplementary finite simulations are not used as proof evidence.

**Completed:** `MovingPacketSimulator.intended_output` discharges the supplied
`MovingPacketCandidate.IntendedOutput` for the unchanged 2,917-state table.
Both rotations, all five fuel paths, one-cycle execution, and the complete
bounded-output theorem have concrete kernel-checked physical traces. Numerical
program-code and ordinary TM0 consequences, plus a coarse intermediate arena
bound, are proved. External packet preparation remains separate.

## The physical representation

The simulated target tape keeps the original three-symbol representation:
blank, false, and true. A metadata packet sits immediately to the right of the
physical cell representing the target's current head. Removing that packet
recovers the target tape.

For a target configuration `(q,l,s,R)`, the prepared configuration is

```
(label, l, s, payload e q M fuel ++ R)
```

The payload contains the saved original program number `e`, the current target
label `q`, fixed dispatcher capacity, two false-bit fences, and the existing
blank-delimited binary fuel field. The dispatcher data contains only blanks and
true bits between completed calls. Its first false fence therefore locates the
fuel area without searching the arbitrary target tape.

The caller must supply `q <= e` and `M >= 4*e+2`. These imply the dispatcher's
reserve condition `M-q >= 3*e+2`. The exact payload length is

```
ell = (e + M + 6) + fuel.length + 4.
```

At every live checkpoint, the program number and total capacity are unchanged.
The fuel width is unchanged, while its numerical value decreases once per
executed target action. Returned active labels satisfy `q' <= e`, preserving
the dispatcher capacity invariant. These are representation facts for an
already prepared packet; they do not allocate, initialize, or validate one.

## Literal table and assembly

`MovingPacketTableFacts` checks 273 named blocks and 2,917 states, with distinct
names. `MovingPacketTableMetadata` checks every patch index, every named
reference and its local target index, and a compact name/length layout.
`MovingPacketBlocks`, `MovingPacketReferences`, and `MovingPacketCopyNodes`
provide global row lookup, physical-step, source-call, and generated cell-copy
interfaces for the unchanged candidate. Names and finite-list generators operate
only while constructing this one fixed table.

The caller embeds the previously verified standalone 2,610-state dispatcher.
Its eight public rows are genuinely empty before patching. They are patched
with global references, avoiding the public-exit relocation issue from the
previous pass. `MovingPacketDispatch.dispatch_call` transports the complete
source trace and charges one additional symbol-preserving write into `fail`,
`false`, `true`, or the selected fuel adapter. Its exact count is
`DispatchCost.cost e q s + 1`.

This is successful-source-trace transport through empty ports. It does not
assume that arbitrary patches preserve failed behavior. Direct scan, branch,
copy, and return nodes are handled by their actual installed instructions.

`MovingPacketTerminal` checks the terminal distinction explicitly. `fail` has
an empty row and no Boolean output. The `false` and `true` exits have explicit
halt instructions; their output is the physical head symbol, whose required
value follows from the target-observation invariant. Write opcodes 3 through 5
perform exactly one physical write before returning to dispatcher entry zero.

## Exact movement and fuel execution

The two target-move adapters rotate the entire packet across one neighboring
target cell. They do not traverse the target's visited tape. Their general
packet interface accepts any data tail containing only blanks and true bits,
any binary fuel word, and arbitrary exterior target tape, including empty
sides. The copy-one path uses four actual transitions: move to the destination,
write the remembered source symbol, return, then advance to the next source.

`BinaryMovingPacketLeft.packet_move_left` and
`BinaryMovingPacketRight.packet_move_right` prove the exact count `5*ell+1`
for each direction. Their finite tape endpoints are literal equalities, including
blank extension; no trimming or tape-equivalence quotient is used. The left
helper uses `FuelCore.packet`, with the equality to the shared `Layout.packet`
proved in `MovingPacketActions.core_packet_eq`.

`BinaryMovingPacketFuel.positive` and `.zero` prove the exact excursion costs
`2*d+6+(3*j+4)` and `2*d+6+(4*r+3)`, respectively. Width zero is included.
The value-based interfaces cover every Boolean fuel word. Each active result
first visits the existing binary counter. The excursion
marks and later restores the first dispatcher delimiter, crosses the cleaned
data, calls the actual counter, and returns to the same target-head cell.
For positive fuel, it preserves the width and reduces the value by exactly one;
for zero fuel, it reaches failure without executing the target action. The
counter's exterior-frame theorem keeps the dispatcher packet, fences, and target
tape intact. Its complete excursion is bounded by

```
2*(e+M+6) + 6 + (4*fuel.length+3).
```

Dispatch and terminal observation happen before the fuel check. Consequently,
a target already halted successfully is observed even with zero fuel, and a
halt reached on the last permitted target transition is observed by the next
dispatch without another decrement.

The dispatcher consumes the old current-label field. The simulation theorem
therefore targets bounded output, not reconstruction of the original target
configuration on timeout. No uncharged recovery of the old label is assumed.

## Semantic and runtime composition

`MovingPacketSemantics` connects the dispatch tags to the original program
enumeration, target step, and halt observation. `MovingPacketCalls` frames the
actual dispatcher and fuel traces around the target configuration.
`MovingPacketIteration.output_of_cycles` is an explicitly conditional
composition theorem: a concrete physical-cycle theorem must discharge its
`CycleSpec` premise for the supplied candidate. `MovingPacketActions.action_spec`
discharges all action paths, and `MovingPacketCycle.cycle_of_action` supplies
the real cycles. `MovingPacketSimulator.intended_output` instantiates the
induction theorem with those proofs; no machine-execution premise remains.

A continuing cycle must execute one original target step, preserve the fuel
width, decrease its value by exactly one, and return to the prepared dispatcher
entry with the new target configuration. A terminating cycle must reach a real
halted caller configuration with the correct bounded target output.

Writing `w = fuel.length`, the per-cycle bound is

```
256*(2*e+4)^4 + 7*(e+M+6) + 9*w + 31.
```

The ledger includes dispatch, its preserving port transfer, the complete fuel
excursion, and the larger rotation cost (or one write). The live-state bound
`q <= e` justifies replacing the dispatcher's generic `e+q` dependence by
`2*e`; it is not asserted for arbitrary externally supplied labels.

For `T = BinaryCounter.value fuel`, the proved whole-run bound is

```
(T+1) * (256*(2*e+4)^4 + 7*(e+M+6) + 9*w + 31).
```

Strong induction follows the stored fuel value, using the unchanged width to
keep the per-cycle charge fixed. There are at most `T` active target actions
and one final dispatch. The discharged target contract is exactly
`MovingPacketCandidate.IntendedOutput`: an actual finite physical trace within
that budget, ending at a halted caller configuration whose Boolean output
equals the original target's bounded-run observation. The input packet remains
a precondition.

`MovingPacketSimulator.bounded_output` proves that running the actual table
with the proposed budget returns the original target's bounded output.
`actual_moves` preserves the count in Mathlib TM0 and proves the final state
halts. `code_bounded_output` places the same table in the unchanged numerical
program enumeration. `prepared_word` specializes to target entry zero and
`M=4*e+2`, agreeing with the existing `evalCode`; it still explicitly starts
from `embed`, not an ordinary external input.

`span_embed` gives the exact prepared finite-tape size. `intermediate_span`
and `bounded_prefix_span` prove the coarse bound

```
span target + (e+M+6) + fuel.length + 4 + budget e M fuel.length T
```

for every actual trace prefix within the budget. They use the proved one-cell
span growth per transition, not endpoint frame preservation. A tighter local
arena invariant is not needed for this bound.

## Remaining scope

The completed prepared simulator still needs a charged external packet
initializer: specify the ordinary external encoding, parse or validate it,
populate saved program/current-label/target-input/fuel fields, and physically
prepare the required workspace. The final baseline output wrapper and its
exponential clock must be connected to that actual external representation.
The runtime here is expressed using numerical unary program fields and binary
fuel width/value; it is not by itself a bound in external input bit length.

A concrete next target is the specified external word
`0 U(e) U(|x|) x U(s)`: validate it and physically produce target label zero,
the original target word `x`, `M=4*e+2`, and little-endian fuel `0^s1`. All copies,
shifts, delimiter checks, malformed-input paths, and removal of parsing scratch
from the target-tape region must be charged. Existing prepared fuel initialization
does not by itself establish that conversion. A useful proof plan is to maintain
a literal zipper layout after each parsed field, then compose a counted cleanup
and entry transfer with `prepared_word`. This is a proposed next step, not a
proved initializer.

The exponential baseline clock, finite-table oracle collapse, and uniform PA
oracle internalization remain separate obligations. The previously closed
dispatcher, arithmetic-language switches, checker/extractor results, and
external oracle-family results retain their established scopes. No
P-versus-NP conclusion is claimed.

## Verification

The full `./scripts/check.sh` passes 1,490 strict build jobs, audits all
8,489 owned declarations across 184 proof/support modules, and passes all
eight audit regressions. This adds 24 modules and 284 audited declarations
over the dispatcher snapshot. Only `propext`, `Classical.choice`, and `Quot.sound`
occur in the transitive axiom closure. Independent read-only reviews found no
issue in the physical routines, composed output theorem, costs, or arena scope.

Dependency pins are unchanged. The complete attached response is archived
verbatim. A token comparison confirms that the candidate matches its sole inline
Lean source after exactly the two stated `flatten`/`join` substitutions.
The archive manifest checks every packaged source hash and the verification logs.
