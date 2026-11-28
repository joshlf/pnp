# Counted unary decoding prerequisites

This pass addresses `source/decoder-response.txt`, the complete user-supplied
response to the repository's initial commit
`f1733d476040681784eaa3a6cb0cbdd0ef67b0a6`. Prior arithmetic switches, certificate
normal forms, checker computability, and oracle finite-stage results remain
unchanged. This pass adds concrete machine operations for the future simulator.

## Restoring comparison

`BinaryUnaryCompare` implements a 24-state three-symbol machine on the compact
record `blank, 1^a, blank, 1^b, blank`. It returns to the first blank with label
21, 22 or 23 for less, equal or greater. `compares` quantifies over arbitrary
left and right exterior frames and arbitrary caller-owned exit rows. The entire
raw final tape equals the initial tape, including the delimiters; the exit row
is not executed.

The exact physical transition count is:

```
a <= b: 3*a^2 + 11*a + 5
b < a:  2*a*b + b^2 + 2*a + 9*b + 7
```

`quadratic_bound` proves a common bound of `4*(a+b+2)^2`. The successful-match
shuttle, loop-arrival count, and both terminal restoration paths are proved,
including the extra left marker in the right-exhausted case. Empty operands use
the same table. Exact bounded execution, ordinary TM0 moves and the original
numerical program-code bridge are exported. The blank exit head is not a
successful Boolean output.

The response's sandbox attachment could not be retrieved with the available
tools. The table is therefore an independent implementation of the described
algorithm, with the proposed interface and exact counts proved from its own
concrete rows. No identity with the unavailable table, execution of its Python
tests, or separate whole-trace delimiter-confinement theorem is claimed.

## Arithmetic inverse and compact field updates

`SquareShell` proves the proposed `nextPair` arithmetic identity, `pair_walk`,
`walk_eq_unpair`, iteration identities and intermediate coordinate bounds. In
particular, the coordinate sum after i iterations is at most i. The executable
successor and walk are primitive recursive. These arithmetic statements alone
are not runtime theorems.

`BinaryUnaryRecord` supplies shared physical scans and the compact record
layout. Four concrete field-update programs preserve the other operand and
return to the original anchor. Every exit is caller-owned, and every theorem
quantifies over arbitrary exterior frames.

| Operation | States | Exact count | Workspace effect |
|---|---:|---|---|
| Increment first | 10 | `2*a+6` if b=0; otherwise `2*a+2*b+8` | Consumes one reserved blank |
| Increment second | 7 | `2*a+2*b+6` | Consumes one reserved blank |
| Clear first | 18 | `a*(a+1)+a*(if b=0 then 8 else 2*b+12)+3` | Releases a blank cells |
| Clear second | 8 | `2*a+4*b+5` | Releases b blank cells |

The increments require an explicit spare blank after the third delimiter. The
clears shift the remaining record as needed and return the released blank
capacity before the unchanged right frame. Both increments and the second clear
have linear bounds; the first clear has bound `4*(a+b+3)^2`. All have exact
execution, bounded-run and ordinary TM0/code bridges. No workspace allocation
from an ordinary input packet is supplied by these contracts.

## Physical square-shell successor and iteration

`BinaryTableAssembly` links successful traces into a larger table while keeping
caller exit rows in global coordinates. Source exits are empty, so a successful
source trace cannot execute them. `exit_transfer` then counts a real blank-write
transition into the caller's next block, including backward jumps. This theorem
does not identify arbitrary unsuccessful behavior before and after linking.

`BinarySquareShell` assembles a fixed 92-state successor program. It uses two
comparator blocks, both increments, both clears and the required continuations.
`advances` computes `nextPair(a,b)` on the compact record with exact physical
cost `cost a b`, preserving the anchor and exterior frames. For a capacity N,
the premise is `a+b<N`, and the reserved suffix is exactly `N-a-b` blanks.
The output restores the same total capacity. This handles the `(0,0)` case as
well as the boundary reset branches.

Every continuation write is included. The proved bound is
`cost a b <= 20*(a+b+3)^2`. Exact standalone bounded runtime, ordinary TM0 moves,
and the existing numerical enumeration are connected to this same execution
trace. The standalone table stops with a blank head and has no Boolean answer.

`BinaryUnpairDriver` proves charged iteration around a caller-supplied body
trace. It marks one unary source cell per iteration, traverses the remaining
source to the adjacent body, returns across the source, and eventually restores
all source marks. With source length n, each call has overhead `2*n+4` in
addition to its body count. Initial entry and final source restoration give a
total overhead of `2*n^2+7*n+3`. The body contract must preserve the entire
current marked-source frame; no head travel or source restoration is free.

`BinaryUnaryUnpair` discharges that body premise with the actual square-shell
successor. `unpairs` proves unconditional execution of one fixed 101-state table
from a unary source n, an empty adjacent two-field record and n+1 reserved blank
cells. `final_layout` returns the original source and head anchor together with
unary fields for `Nat.unpair n`; the unused capacity remains explicitly blank.
Arbitrary left/right exterior frames and caller-owned exits are preserved.

The exact count `cost n` includes all body transitions and driver travel. The
proved bound is `cost n <= 24*(n+3)^3`, including n=0. `exact_runtime`,
`bounded_runtime`, `actual_moves_with_exit` and `code_actual_moves` connect this
to bounded execution and actual ordinary TM0 transitions in the unchanged
program numbering. This is polynomial in the value of the unary input n.
It does not assert polynomial time in the binary length of n.

## Numerical optional selection and exact dispatch semantics

`SelectedListDecoder.select` uses zero for absence and payload-plus-one for
presence. `select_encode` agrees exactly with optional indexing under the
existing generic `Encodable` list encoding. `tailCode_iterate_encode` and
`select_loop_invariant` prove the proposed dropped-list invariant. Tail codes
strictly decrease on nonempty cells, and there are at most `code+1` tests even
when the requested index is arbitrarily large. The selector is primitive
recursive.

The instruction decoder performs two optional selections and unpairs the
instruction payload without the list-node subtraction. `lookupCode_eq`,
`selectedStep_eq` and `selectedObserve_eq` agree with the original machine on
every natural program code. `rowPresent_eq` gives exactly the old successor
range check. In particular:

- Missing rows/cells remain distinct from a present zero instruction payload.
- A present empty successor row is a valid active destination.
- Only the selected entries matter; unrelated rows are not validated.
- Explicit halt observation ignores an out-of-range successor, as before.

`decoderVisits_le` bounds the three possible list traversals by `3*(e+1)` tests.
`decoderShellWork_le` bounds their square-shell successor iterations plus the
instruction-payload split by `3*e*(e+1)+e`. These are numerical work bounds.
They do not yet count a physical optional-selector machine, field copying,
index decrement, selector branching or movement between selector records.

## Remaining work and next contracts

The physical optional list selector is still open. It needs a fixed table using
the counted unary operations, an invariant for the changing current code and
remaining index, explicit source-copy/reserved-space contracts, and distinct
absent/present exits. It must then be composed into selected row/cell lookup and
active-successor validation. The numerical equivalence theorems supply the exact
specification, rather than an assumed physical implementation.

A concrete next missing layout operation is **tail promotion and scratch reset**.
After unpairing a working source, prove a counted table implementing

```
blank 1^n blank 1^h blank 1^t blank blank^z R
  ->
blank 1^t blank blank blank blank^(z+n+h) R
```

at the same anchor and with unchanged exterior frames. This is a proposed
contract, not a completed theorem. It keeps the tail as the next current code,
reclaims the old working source and head fields, and preserves the total
footprint. A corresponding head-promotion operation can provide a fixed output
location for the present branch. Index decrement and the required list-code
subtraction can reuse `BinaryUnaryClear.First.decrement`; their invocation,
zero/presence dispatch and travel between anchors still need to be assembled
and counted. A suitable loop invariant combines `tailCode_iterate_encode` with this
fixed-footprint layout, blank scratch, the residual index and a saved original
source where required. The strict decrease of the current code supplies at most
e+1 traversals. A generic physical selector must also account for the unary
index's length and travel, even though the numerical visit bound is independent
of that index. Bounded simulator indices need their own established range bounds.
Selection of a head should return via a present exit even when that head is zero;
absence needs its own exit. These layout and control proofs
are the remaining bridge from the numerical selector to a counted decoder.

The caller still needs to parse and convert the original zero-terminated packet
fields into these blank-delimited working records, allocate or prepare their
workspace, and reject malformed packets. The universal simulator additionally
needs counted target-tape actions, scratch restoration, an arena bound, physical
fuel/dispatch integration and a total runtime ledger. The already proved
`e <= packet.length` bound can bound unary decoder work; it does not bound the
exponentially large simulation fuel by a unary workspace.

No complete counted universal simulator, exponential-time baseline machine,
finite-table oracle collapse, uniform PA oracle internalization, or resolution
of ordinary P versus NP is obtained here. The previously completed raw-program
all-clock PA switch is unchanged.

## Verification

The full `./scripts/check.sh` passed 1,436 strict build jobs, audited all 7,318
owned declarations across 131 proof/support modules, and passed all eight audit
regressions. The only transitive axioms found were `propext`, `Classical.choice`
and `Quot.sound`. No proof holes or custom axioms are accepted. Independent
read-only reviews found no defect in the machine layouts, counts, caller exits,
selector semantics or concrete unpairing instantiation.

This pass adds ten modules and 533 audited declarations over the counted
snapshot. Lean, Foundation and Mathlib pins are unchanged. The packaged source
manifest and delivery manifest verify every included file hash and the exact
user-supplied response.
