# Returning physical Boolean-field reader

The supplied 53-state reader contract is proved without changing its table or
its intended propositions:

```
IndexedBoolReader.intended_read : IndexedBoolReaderCandidate.IntendedRead
IndexedBoolReader.intended_bound : IndexedBoolReaderCandidate.IntendedBound
```

The complete exact execution covers every natural unary index, every ordinary
Boolean word, arbitrary caller exit rows, and arbitrary exterior tape frames.
The fixed-capacity guarded-call corollary and complete intermediate-position
confinement theorem are also proved. Full-project strict verification passes
1,573 build jobs and all eight audit regressions, auditing 9,934 owned declarations
across 267 proof/support modules.

## Supplied source and prepared layout

The complete response is archived in `source/indexed-reader-response.txt`.
`PNP/IndexedBoolReaderCandidate.lean` preserves its inline candidate verbatim.
No compatibility repair, instruction change, new opcode, or weakened intended
contract was required. The supplied independent simulations were not used as
proofs of the universal claims.

Write `B` for blank and `0,1` for the Boolean tape symbols. The reader starts
with its head on the first blank in the literal finite-zipper layout

```
L · B · 1^I · B · B · x · B · R.
```

The first blank between the index and `x` is the permanent index delimiter;
the second is the movable gap. Both are explicit cells. The machine does not
allocate the gap, prepare the unary index, parse a circuit reference, or travel
from another caller region to this anchor. Those are separate charged tasks.
`L` is the finite zipper's reversed left frame, and `R` is its right frame.
Both are universally quantified and preserved literally.

The result uses control flow:

| Final label | Optional result |
|---:|---|
| 27 | `x[I]? = none` |
| 39 | `x[I]? = some false` |
| 51 | `x[I]? = some true` |

The final tape and head position are exactly the initial tape and head position.
The result is not written over the blank anchor. Standalone exit rows are empty:
`IndexedBoolReaderCore.standalone_exit` proves both terminality and
`haltOutput = none`. Thus the absent port is not a successful false output,
and the false/true ports are also subroutine results rather than ordinary
Boolean-output halts. Arbitrary caller rows are installed literally and reached
before they execute; their continuation operations require their own charges.

The table metadata proves 53 rows, the actual forward/restoration lookups, valid
standalone targets, and literal caller exit-row lookup. States 0–15 form the
forward/capture control, the restoration copies occupy 16–27, 28–39, and 40–51,
and row 52 is the unused failure sink.

## Physical invariant and complete count

At a forward checkpoint after `j` successful shifts, the tape is

```
L · B · 0^j · 1^(I-j) · B · take j x · B · drop j x · B · R,
```

with the head on the first index cell at label 1. The definitions
`IndexedBoolReaderLayout.checkpoint` and `gap` expose the whole literal zipper;
they do not replace the Boolean word with a numerical encoding.

`IndexedBoolReaderForward.shift_bit` first moves the next actual Boolean cell
left into the gap in five separately charged operations. `commit` then changes
one index one to zero and returns to the checkpoint. The index marker is not
committed when the Boolean field has already ended. `one` proves the complete
iteration with the shifted-prefix length hypothesis; `arrives` iterates it to
any `k ≤ I` and `k ≤ x.length`, including the initial anchor crossing.

`IndexedBoolReader.capture_at` splits index exhaustion from word exhaustion.
It reaches the restoration copy for exactly `x[I]?`. This includes empty input,
index zero, out-of-range indices, and equality `I = x.length`, which reads the
terminating blank and returns absence.

The restoration copies retain this optional answer in their labels. Each
iteration restores the rightmost index zero, returns to the moving gap, moves
the last shifted word bit right across it, and clears the old bit cell. When
no zero remains, the machine crosses the restored index and writes the anchor
blank before reaching the chosen caller port.

For `k = min I x.length`, the proved charged phases are:

| Phase | Actual transition count |
|---|---:|
| Entry | `1` |
| Forward iteration `j → j+1` | `2*I + 2*j + 13` |
| All forward iterations, excluding entry | `2*I*k + k*k + 12*k` |
| Optional-answer capture | `I + k + 3` |
| Each restoration iteration | `2*I + 10` |
| Final anchor return/write | `I + 3` |

`IndexedBoolReaderRestore.restores` supplies the complete reverse trace in
`k*(2*I+10)+I+3` transitions. The aggregate theorem sums actual execution
traces, giving exactly

```
T(I,x) = 4*I*k + k*k + 23*k + 2*I + 7.
```

The checked bound is

```
T(I,x) ≤ 5*I^2 + 25*I + 7 ≤ 8*(I+2)^2.
```

This is a bound in the physical unary-index length. It is not a polynomial
bound in the binary length of the integer `I`, nor a claim that caller travel
or field preparation is free. The count is independent of the Boolean values
and of the length of an unvisited suffix.

`IndexedBoolReader.actual_moves` transports the exact trace to ordinary
Mathlib TM0 moves and writes. `prepared_run` proves that any larger standalone
fuel budget returns the same final configuration and exact executed count.
`code_prepared_run` proves the same prepared run after decoding the actual
natural code of the table. None of these bridges supplies an ordinary-input
initializer for the reader's prepared tape.

## Intermediate-position confinement

The separate complete confinement target passed strict compilation (1,031
jobs). `IndexedBoolReaderConfinement.intended_read_confined` constructs a
certified trace for the literal table from the prepared input to the original
final configuration at exactly the proved execution count. Forward movement,
answer capture, and restoration each establish bounds for every intermediate
configuration and preserve the explicit finite tape span at every transition.
There is no assumed confinement premise in the aggregate theorem.

`IndexedBoolReaderConfinement.every_prefix` quantifies over every actual
execution prefix through the return count. Its finite-zipper bound is

```
L.length ≤ currentLeft.length ≤ L.length + I + 3 + min I x.length.
```

The physical interpretation uses `BinaryTapePosition.motionStep`, which
updates a signed coordinate from the actual executed opcode: left contributes
`-1`, right contributes `+1`, and a write contributes `0`.
`IndexedBoolReaderPosition` proves that the certified constant-span traces
agree with these signed positions. A left move beyond an empty finite left
side would increase the represented span; it is therefore excluded, rather
than concealed by natural-number subtraction.

`IndexedBoolReaderPhysical.returns_at_anchor` supplies the complete signed
execution from coordinate zero back to zero. `physical_prefix` proves, for
every genuine signed execution prefix up to return,

```
0 ≤ headPosition ≤ I + 3 + min I x.length.
```

This includes an empty exterior left frame. `prefix_bounds` also supplies
constant-span preservation at every prefix. Finally, `exterior_not_visited`
proves that the position is nonnegative and strictly below `I+x.length+4`,
the first right-frame cell. Thus neither exterior frame is visited before
return. The upper bound allows the one symbol probed for the optional answer;
it does not assert that this selected cell is unread. These results strengthen
the literal endpoint theorem by certifying intermediate behavior, rather than
inferring confinement from restored endpoints.

## Fixed-capacity guarded-call workspace

`BinaryFramedCapacity.fixed_capacity` is a new consequence of the closed
framed-call theorem. For a fixed reserved finite table `S`, assume

```
∀ q ∈ S, ∃ z, q = true :: z.
```

Choose a common query-length capacity `N`, let

```
H = 2^(5*N+19),   N0 = max N 1,   n0 = max x.length 1,
```

and assume `x.length ≤ N`. The already prepared call region is

```
L · old · 1 · B^(2*H) · markedInput(x)
  · B^(2*(H+1+N0-n0)) · R.
```

The proved return writes the union-oracle answer at the same anchor and leaves

```
L · answer · 1 · B^(2*(2*H+N0+1)) · R.
```

The returned workspace shape is independent of `x.length`. Both regions to the
right of the result cell have the same proved length
`1 + 2*(2*H+N0+1)`. Empty input still uses one marked blank pair.
The call costs at most `20*(H+N+2)` actual transitions and preserves arbitrary
caller exits and exterior frames. `BinaryFramedCapacity.actual_moves` supplies
the same result in TM0 semantics.

The proof applies `BinaryFramedUnion.common_guard` with right frame
`B^(2*(N0-n0)) ++ R` and proves the resulting list equalities. This reuses unused
blank capacity; it does not allocate or load it. In particular, it contains no
instruction that jumps across `2*H` cells.

## Remaining loader and circuit work

A physical loader from the fixed cleared workspace to the prepared call region
is still open. It must preserve a separate query field, locate the destination
after `2*H` blanks by counted operations, copy each bit into a data/false-marker
pair, handle the empty query as a marked blank pair, remove temporary markers,
and return to the caller anchor. The reader provides one component for obtaining
source bits; it does not provide destination positioning or the return path.

A small next machine lemma would be one complete loader cycle with both source
and destination frontiers explicit in its input layout: read a source bit,
reach the destination through an explicitly delimited corridor, write its
physical data/marker pair, advance the frontier, and return to the same source
anchor while preserving the source and exterior frames. Its theorem should
include every outward and return move. Initializing the long-distance frontier
and any counter used to locate it must then have their own execution theorems;
those operations are not consequences of the workspace list equalities.

The ordinary exponential-time circuit evaluator `V_S` remains unconstructed.
It still requires physical parsing, persistent assignment/gate-value fields,
query loading and returning calls, and a counted assignment/evaluation loop.
The one-query SAT reduction therefore retains its actual all-input ordinary
solver premise, including malformed inputs. The finite-table union remains a
machine for each fixed `S`, with its previously documented noncomputable
finite-state enumeration; this pass does not produce a uniform executable
`S`-to-code compiler. Uniform PA internalization also remains separate.

## Verification status

- Reader aggregate: strict target build passed, 986 jobs.
- Reader candidate: preserved verbatim; no repairs.
- Independent restoration review: no material defect found in optional modes,
  literal frames, boundary cases, or transition counts.
- Full-project strict build: 1,573 jobs passed.
- Transitive axiom audit: all 9,934 owned declarations in 267 proof/support modules;
  only `propext`, `Classical.choice`, and `Quot.sound`.
- All eight audit regressions passed. The full-check stamp records every proof input;
  source packaging refuses changes after that check.
- Intermediate-position confinement and signed physical interpretation:
  strict aggregate target passed, 1,031 jobs; independent source review found
  no vacuous premise or omitted intermediate transition.

This pass adds 17 modules and 330 audited declarations. Dependency pins remain
Lean v4.34.0, Foundation `1fb01b72de546e1b50821fd05b1314a8d958583f`,
and Mathlib `5ed2965256430c3649e86755f9576b54eca72435`.
No simulation evidence, recurrence alone, or assumed machine interface
is used to discharge the reader execution contract. The broader oracle
construction and P versus NP remain unresolved.
