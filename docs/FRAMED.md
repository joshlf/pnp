# Returning calls, reserved finite unions, and one-query construction

The supplied returning-call contract is proved:
`BinaryFramedCall.intended_return : FramedCallCandidate.IntendedReturn`.
The exact source-weighted execution count is proved separately in
`BinaryFramedExact.returns_exact`, with counted Mathlib TM0 execution in
`actual_moves_exact`. The prefix-dispatched finite union is also proved, and
`BinaryFramedUnion` instantiates returning calls to the existing baseline and
to each fixed reserved finite union.

The original one-query contract is also proved:
`OracleOneQuery.intended_query : OneQueryCandidate.IntendedQuery`. It supplies
the exact physical execution, successful answer, and singleton transcript for
every oracle. The full strict build passes
1,556 jobs. Its transitive audit covers all 9,604 owned declarations across 250
proof/support modules, and all eight audit regressions pass. The only axioms
found are `propext`, `Classical.choice`, and `Quot.sound`.

## Source and compatibility changes

The complete supplied response is archived in `source/framed-call-response.txt`.
Its two full inline candidates are `PNP/FramedCallCandidate.lean` and
`PNP/OneQueryCandidate.lean`. The only source repairs are escaping the reserved
Lean identifier as `«prefix»` and adding lexical whitespace around `!=`.
A comparison after removing whitespace and normalizing that escaped identifier
matches both original inline candidates. No instruction, branch, opcode,
layout, clock, or intended theorem contract was changed.

The response's Python simulations are useful context, but the results reported
here come from Lean proofs of the actual transition systems. No finite test
result is used as a proof of an unbounded execution claim.

## The reserved finite union

Let `B = BoundedAcceptance.baseline`, and let `S : List Word` satisfy exactly
its supplied reservation hypothesis:

```
∀ q ∈ S, ∃ z, q = true :: z.
```

`BinaryUnionDecider.evaluates` proves, for every ordinary binary input `x`,

```
evaluate (FramedCallCandidate.unionProgram S) x (2^(5*x.length+19))
  = some (OracleTapeMachine.finiteOracle B S x).
```

`code_evaluates` gives the corresponding actual natural program code, and
`actual_moves` gives a successful physical TM0 halt within the same clock.
The first transition writes the existing head symbol back and selects the
baseline branch for blank/false, or the finite-table branch for true. The
baseline rejects true-prefixed words; the reservation excludes empty and
false-prefixed words from `S`. The source clocks are `2^(5*n+18)` and `n+1`,
respectively, with one additional charged dispatch transition.

`BinaryUnionRelocation.halt_output` proves preservation of a successful Boolean
halt under relocation. It uses the present opcode-zero instruction and preserves
its Boolean head, without requiring its stored successor to be in range. This
is stronger than merely transporting successful active transitions and is the
terminal fact actually needed by both branches. Arbitrary unsuccessful terminal
behavior is not claimed to survive linking into a larger table.

The existing `CodedTableMachine.tableCode S` chooses a finite-state enumeration
classically. Consequently `unionProgram S` and its code are noncomputable Lean
definitions, and this theorem establishes a machine for each fixed finite `S`.
It does not provide an executable uniform compiler from a runtime table to its
program number. The table is compiled into fixed finite control, so its size
need not appear as an input-length term in this particular running-time bound.

## The returning-call contract

Write `B` for a blank, `0` for false, and `1` for true. Each simulated source
cell occupies a physical data/marker pair. Its marker is false while the cell
belongs to the initialized or visited interval, and blank outside that interval.
The caller's unique true marker is separate from source data.

For `n = x.length` and `n0 = max n 1`, the prepared layout is

```
L · old · 1 · (BB)^H · markedInput(x) · (BB)^(H+1) · R,
```

with the physical head on `old`. For nonempty input, `markedInput` consists of
`[some bit, some false]` pairs. Empty input has one marked blank pair `[B,0]`.
The proved endpoint, at the original caller result cell, is

```
L · answer · 1 · (BB)^(2*H+n0+1) · R.
```

The answer is `decide (haltOutput p c = some true)`, so successful true returns
true and every other source terminal observation returns false. The source
must be a nonempty finite program with an actual execution from `initial x`
that halts after `t ≤ H` successful transitions. These are precisely the
original candidate's premises. The theorem quantifies over arbitrary source
programs, old result symbols, false/true caller exit rows, and exterior frames
`L` and `R`.

The compiled trace reaches the selected caller exit row before executing it.
Thus the caller may provide further continuation instructions. The copied input
and the entire reserved scratch area are erased, the true anchor marker remains,
and both exterior frames are preserved. This is a theorem about the literal
physical configuration, not just a language-equivalence or equal-output theorem.

The guard is a prepared-layout precondition and a bound on an already-halting
source trace. It is not a timeout detector or a parser for malformed prepared
tapes. The cost of physically preparing that layout is not included in this
call theorem.

`FramedCallTableFacts.compile_length` proves the supplied `5*p.length+30` row
count. `BinaryFramedUnion.baseline_rows` specializes it to 17,040 rows for the
already-proved 3,402-state baseline. The active successor range is checked
against the original source length; opcode-zero halt interpretation ignores its
successor. No new primitive target instruction is introduced.

## Exact physical count and cleanup invariant

At each checkpoint, the source head is on a data cell whose marker is false.
`BinaryFramedSimulation` and `BinaryFramedWeighted` preserve a contiguous
marked interval and explicit remaining left/right blank guards. A left move
costs three transitions, a right move five, and a write one. Extension into a
fresh guard cell marks it using an actual write. Every physical operation is
an existing single-cell move or write.

`BinaryFramedCounts` counts the actual executed source opcodes and proves

```
traceWeight = 3*tL + 5*tR + tW,
tL + tR + tW = t
```

for a successful `t`-transition source trace. These are source-trace counts,
not unattached cost recurrences.

For the final source configuration `c`, let `V = FramedCallLayout.width c`,
`ell = c.2.1.length`, and let `lg` be the final remaining left guard. The exact
proved complete trace length is

```
2*H + 4 + traceWeight + 2*ell + 8*V + 2*lg + 9.
```

The layout ledger supplies

```
V ≤ max n 1 + t,
V + lg + rg = 2*H + max n 1 + 1.
```

The count includes entry, the source simulation, terminal entry, the left search,
six transitions per erased marked cell, return across the cleared area, and the
final Boolean write. To compare with the supplied interval notation, set
`u = lg+1`, `h = u+ell`, and `v = lg+V`. Substitution gives exactly

```
2*H+4 + 3*tL+5*tR+tW + 2*(h-u+1)+6*V+2*v+7.
```

The checked intermediate and external bounds are

```
k ≤ 4*H + 10*max n 1 + 15*t + 11 ≤ 20*(H+n+2).
```

`BinaryFramedUnion.baseline_returns` and `union_returns` discharge the source
halting premise using the existing ordinary-input decider theorems. Their
prepared guards are respectively `2^(5*n+18)` and `2^(5*n+19)`. `common_guard`
also allows the single guard `2^(5*N+19)` for any query of length at most `N`.
No additional baseline correctness or frame-preservation assumption remains
in those results. Physically constructing that common guarded layout remains
a separate task.

## The completed one-query construction

The supplied oracle machine uses the existing model's separately charged work
and query tapes. Its constants `e,a,b` are compiled into finite control. The
intended query is exactly

```
BoundedAcceptance.encode e x (a*x.length+b).
```

`OneQueryNames` proves decimal-label injectivity and separation of generated and
static names. `OneQueryTableFacts` proves unique names and actual resolved row
lookup/range theorems for all parameters, including zero cases. `entry` identifies
the actual starting address `prefix0 = 0`.

The strict-built quiet-trace libraries prove physical scans, head restoration,
and exact emission. In particular, `OracleOneQueryEmit.emits` writes a fixed
word using two transitions per bit. `exponent_scan` writes precisely
`a*x.length` ones in `(2*a+1)*x.length` transitions while scanning the input.
The proof includes `a=0` and empty input. There is no runtime multiplication
instruction. A quiet trace contains no oracle query and preserves the suffix
transcript when composed with a later query.

`OracleOneQuery.intended_query` closes the original aggregate contract. It
proves an actual trace of exactly

```
(3*a+11)*x.length + 3*e + 3*b + 20
```

transitions, a successful Boolean halt with the arbitrary oracle's answer, and
a singleton transcript containing the exact encoded query. The query head is
physically restored before the oracle instruction. Query formation, all three
input scans, the constant program/exponent fields, both work-head restorations,
the query-head restoration, the query itself, and the final answer write are
included. The construction covers
`a=0`, `b=0`, and empty input without extra hypotheses. The exact query length
is `e+(a+2)*x.length+b+4`.

## Conditional reduction and remaining work

`OracleOneQueryReduction` separates the numerical reserved-prefix identity and
linear clock from the computational premise. `OracleOneQueryApplication`
instantiates its generic composition with the now-proved `intended_query`; no
query-construction or query-runtime premise remains. `arbitrary_oracle` gives
both the real coded evaluator result and singleton transcript at the larger
linear clock. The remaining substantive reduction premise is an actual ordinary
program `v` deciding the existing `OracleCircuit.Sat (B ∪ S)` language on every
word, including malformed circuit inputs, at clock `2^(a*n+b)`.

Under that ordinary-solver premise, `sat_reduction` proves the explicit oracle clock

```
cS*(n+1),   cS = 3*a + 3*v + 3*b + 31.
```

The unary program field's contribution `3*v` is retained. This is a conditional
finite-table SAT reduction, not a completed finite-table collapse theorem.

`BinaryUnionBounds.circuit_ledger` proves the proposed arithmetic estimate:
if `A ≤ 2^K`, then

```
A*(n+1)^(d+1)*2^n*(2^(5*n+19)+1)^2
  ≤ 2^((d+12)*n+K+40).
```

It is an arithmetic bound on a prospective execution ledger; it does not supply
the machine that realizes that ledger. The remaining physical construction
still includes preparation of the long guarded call workspace with charged
travel; a restoring reader for an indexed physical Boolean field; circuit
parsing and gate evaluation with persistent assignment/value fields; and an
assignment loop whose steps contain actual evaluation and decrement traces.
These must produce the actual exponential-time circuit solver `V_S` required
by the conditional reduction.

Uniform PA internalization of these external machine/circuit constructions
remains separate. No external primitive-recursiveness theorem or standard-model
runtime proof is presented as a proof for possibly nonstandard parameters.
The earlier initializer, baseline, arithmetic-switch, and extraction results
retain their established scopes. This pass does not settle P versus NP or the
full oracle construction.

## Verification and delivery

This pass adds 30 modules and 641 audited declarations over the initializer
snapshot. Strict compilation and the environment-wide audit reject proof holes
and custom axioms, including private and generated declarations. Independent
read-only reviews found no material issue in the full framed-call, union,
one-query, and reduction results. No `native_decide` or finite simulation
substitutes for a proof.

Dependency pins remain Lean v4.34.0, Foundation
`1fb01b72de546e1b50821fd05b1314a8d958583f`, and Mathlib
`5ed2965256430c3649e86755f9576b54eca72435`. The full check stamp hashes every
proof input. `docs/verification.json` records packaged source hashes and scope;
the delivery manifest records archive integrity, supplied-source preservation,
candidate repair checks, verified report copies, and dependency pins.
