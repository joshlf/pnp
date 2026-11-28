# Counted physical instruction dispatch

This pass follows the full response preserved verbatim in
`source/dispatch-response.txt`, based on repository commit
`fc5f46a14bf622b68ca9a9e1ba3a64f76dcb400a`. The inline candidate is preserved in
`SelectedDispatchCandidate`. One closing list bracket was missing after the
`haltRead` block; adding that bracket was the only source repair. No instruction
row was changed. The corrected token stream is checked against the supplied
code when packaging. The response's supplementary simulation archive was not
needed, and its finite tests were not treated as proof evidence.

The central result is `BinarySelectedDispatch.dispatches`: the supplied
2,610-state table executes every prepared dispatch branch in exactly
`DispatchCost.cost e q s` physical transitions. `intended_execution` discharges
the candidate's originally unproved `IntendedExecution` contract, including
its bound `256*(e+q+4)^4`. The theorem quantifies over arbitrary exterior frames
and caller exit rows. It stops on arrival at the selected exit.

## Prepared packet and exact behavior

With B denoting blank, the input is

```
s B 1^e B 1^q B B B B B^C R,     C >= 3*e+2.
```

The head starts on s. The caller must establish that this cell contains the
simulated target head symbol. The dispatcher preserves that symbol, the saved
original program e, both exterior frames and the packet footprint. It consumes
q. For returned label d the final packet is

```
s B 1^e B 1^d B B B B B^(C+q-d) R.
```

The head returns to s. Tags 0, 1 and 2 return label zero and mean unsuccessful,
explicit halt false, and explicit halt true. Tags 3 through 7 correspond to
valid active opcodes 1 through 5 and return the decoded successor label. The
active action and fuel check remain caller operations. `footprint` proves the
final represented packet has the same length as the initial one.

`DispatchSemantics.result_original` identifies the result with the unchanged
original program lookup and successor-length condition for every natural
program code. `observation` identifies tags 1/2 with `BinaryMachine.haltOutput`.
`active_step` shows that applying the active result's opcode and label recovers
`BinaryMachine.step`. This last theorem is a semantic specification connection;
it does not charge or physically execute that target action.

The proof includes missing outer rows, missing instruction cells, present-zero
payloads, invalid opcodes, invalid active successors, all three input symbols,
and explicit halts whose unused successor is outside the program's row count.
Raw instruction j is unpaired directly. No additional list-node subtraction is
performed. Successor validation tests row presence, so a present empty row is
valid. Opcode-zero observation reads the preserved symbol and bypasses successor
lookup entirely.

Standalone exits are empty rows: even a Boolean physical head does not turn the
subroutine return into a successful machine halt answer. For arbitrary caller
rows, the candidate builder relocates those rows along with their exit blocks;
the trace theorem makes no claim about executing such continuations.

## Actual copying and assembly

`BinaryCopyAcross` proves the supplied 13-state copier, preserving the intervening
index and both exterior frames:

```
B 1^n B 1^I B B^(n+1) R  ->  B 1^n B 1^I B 1^n B R.
X(n,I) = 3*n^2 + (2*I+10)*n + 3 <= 4*(n+I+3)^2.
```

The count includes every shuttle across the extra field. The proof covers empty
source/index fields and arbitrary caller exits. Workspace is explicit; copying
does not infer allocation or scan unused reserve.

`BinaryFinitePortAssembly` extends successful-trace transport to multiple empty
ports using the candidate's actual renderer. Distinct names identify the true
physical prefix offset. Relocation and patching preserve each successful source
step, and installed continuations each consume a separate transition.

This transport theorem is applied only to library-call blocks whose patched
rows are empty. The candidate's bridge blocks patch nonempty scan rows; their
literal lookup equations and charged crossings are proved directly in
`BinaryDispatchBridges` and `BinarySelectedDispatchBlocks`.
`DispatchClassifierPorts` resolves the seven classified continuations using
abstract addresses before instantiating the full table. Thus the proof does
not assume preservation of arbitrary failed behavior under linking.

The builder has 88 blocks and 2,610 rows. Public exit labels are 2602 through
2609. Names and addresses are construction-time data for one fixed finite
control table, not additional machine instructions.

## Workspace and complete branch costs

`BinarySelectedDispatchLayout` frames every existing routine inside one packet
with fixed capacity M=C+q. `DispatchResources` derives the actual inequalities
from selected payload bounds and the initial reserve. In particular, a decoded
successor d<e leaves `M-d>=2*e` for a second selection from the saved program.
The proofs account for the extra empty delimiter used by the second head
promotion; it is already in the packet and requires no new allocation.

`BinarySelectedDispatchStages` composes the saved copy, outer selection, symbol
read, reset, inner selection, raw split, classification, two cleanup promotions,
and optional saved-program successor selection. `BinarySelectedDispatchExits`
clears the correct fields on all failure, halt and active-success paths and
returns over the saved program to s.

Write Σ(I,c)=SelectorCost.cost I I c, U(j)=BinaryUnaryUnpair.cost j,
ρ(a,I,r)=BinarySelectorIndexReset.cost a I r, H=the checked head-promotion cost,
K=the opcode-classifier cost, F(i)=BinaryUnaryClear.First.cost i 0, and
G(d,u)=2*d+4*u+5. The exact formulas from the response are proved without changing
their constants:

```
P = X(e,q) + Σ(q,e) + e+5
Q = P + 2*e+7 + ρ(a,q,r) + Σ(a,r)
R = Q + U(j) + K(o) + H(j,d,o) + H(a,d,0) + 2*(a+j+d)+14
Z = R + 2*e+6 + X(e,d) + Σ(d,e)

outer absent:       P + F(q) + e+3
inner absent:       Q + F(a) + e+3
halt:              R + F(d) + e+4
invalid opcode:    R + F(d) + e+3
successor absent:  Z + F(d) + e+3
successor present: Z + G(d,u) + e+3
```

Here a is the symbol tag, selected row/instruction payloads are r/j, and
Nat.unpair j=(d,o). `DispatchCostBounds.quartic_bound` bounds every branch by
`256*(e+q+4)^4`; composing it with the exact execution theorem makes it a
physical-runtime bound. The count is in prepared unary field lengths, not in
the binary bit lengths of e or q. No reachable-label assumption is required for
the externally supplied q.

The ordinary TM0 and numerical-code bridges use the same exact transition count,
without renumbering target programs or introducing unit-cost arithmetic actions.

## Remaining work

The complete prepared instruction dispatcher is closed. A counted universal
simulator still needs actual packet validation/conversion, initialization and
copying of its source data, physical workspace preparation, a representation of
the target tape with charged head-symbol acquisition and target actions, travel
between caller regions, and integration with the checked fuel routine. These
must establish the caller invariants used here and a full arena/runtime ledger.

The polynomial dispatch bound is one component of that ledger. It does not yet
supply the exponential-time baseline machine, finite-table oracle collapse, or
uniform PA oracle internalization. Earlier ordinary-language PA switches,
checker/extractor results and external oracle finite-family results remain
closed at their previously stated scope. No P-versus-NP result is claimed.

## Verification

The full `./scripts/check.sh` passes 1,466 strict build jobs, audits all
8,205 owned declarations across 160 proof/support modules, and passes
all eight audit regressions. This adds 17 modules and 486 audited
declarations over the selector snapshot. Independent read-only reviews found
no defect in the new copier, assembly, layouts, branches, costs or semantics.

Only `propext`, `Classical.choice` and `Quot.sound` occur in the transitive axiom
closure. No custom axioms or proof holes are accepted. Dependency pins are
unchanged. Packaging checks the complete supplied response, the one-bracket
candidate repair, all source hashes, dependency pins and report/archive agreement.
