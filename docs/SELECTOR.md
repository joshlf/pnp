# A counted physical optional selector

This pass follows the full response preserved verbatim in
`source/selector-response.txt`, based on repository commit
`9e11fc1689281fd8c34a55a7816f6c676d3f2e15`. Its inline promotion, predecessor and
265-state selector tables are preserved in `PromotionSelectorCandidate`.
Their instruction rows are unchanged. The new execution proofs use these actual
tables. The response's independent Python tests were not treated as evidence
for a Lean theorem or rerun as a substitute for the proofs.

The physical optional selector is now proved. It consumes a prepared working
copy of the list code, restores the unary index and exterior frames, and returns
a raw payload with distinct present/absent control exits. Its exact count and
the proposed polynomial bound count real moves and writes. This closes the
physical selector gap recorded in `DECODER.md`; a complete instruction dispatcher
and universal simulator still require further composition and storage proofs.

## Promotion and a genuine predecessor return

`BinaryUnaryPromotion` proves the supplied 16-state tail and 19-state head
promotion tables, quantifying over arbitrary exterior frames and caller exit
rows. From `B 1^n B 1^h B 1^t B R`, where B denotes blank, tail promotion yields
`B 1^t B B B B^(n+h) R` and head promotion yields
`B 1^h B B B B^(n+t) R`. The anchor returns unchanged, the removed fields become
blank reserve, and no additional workspace is required. All empty-field cases
are included.

The exact transition counts are the proposed formulas:

```
T(n,h,t) = (2*n+2*h+10)*t + 4*n+4*h+11
H(n,h,t) = (2*n+10)*h + 4*n+4*t+11
```

The shared gap-compaction proof charges `2*g+5` transitions per transported one,
then charges gap erasure and return over the output. Both costs are bounded by
`12*(n+h+t+2)^2`, and by `12*(n+2)^2` under `h+t<=n`. Exact bounded-run and
ordinary TM0 bridges are supplied.

The response correctly identifies a call-interface limit in the old
`BinaryUnaryClear.First.decrement`: that lemma returns to the clearing loop's
entry label. It is not a separate call-return predecessor. This does not change
its earlier theorem, but the previous report's reuse suggestion needed an
explicit return mechanism.

`BinaryPreparedPredecessor` verifies the supplied six-state replacement.
For `c>0`, it transforms `B 1^c B R` into `B 1^(c-1) B B R` in exactly `2*c+4`
transitions and returns at caller port 5. The suffix and exterior frames are
preserved. The selector checks for an empty code before entering this routine.

## Linking the internal unpairer exit

`BinaryEmptyPortAssembly` proves exact-count transport of successful traces
when any specified empty source row is patched after relocation. The row may
be inside the source table. A successful source transition cannot originate at
that empty row, so its relocated instruction is unchanged. The patched
continuation then executes one separately counted transition.

This discharges the unpairer's actual internal return at label 8 in its
101-row table. Predecessor and unpairer continuations use blank-preserving
writes; promotion continuations move left into the index-return routine.
No equivalence of arbitrary unsuccessful behavior before/after linking is
asserted.

## The literal 265-state selector

The supplied selector duplicates the unpairer to remember head/tail mode in
finite control. `BinarySelectorDriver` proves scanning and marking of the fixed
index field. `BinarySelectorRestoration` proves both restoring exits, the
non-restoring return to the loop, and both empty-code cases, including the extra
index mark made before an absent tail branch discovers its empty code.

`BinarySelectorDecodeBlocks` embeds the actual predecessor, unpairer and
promotion traces at the candidate's fixed offsets. Its capacity calculation
shows that `C>=2*e` supplies the unpairer's reserve whenever a nonzero current
code is at most e. The predecessor's released blank and every continuation are
included in the proof.

`BinaryOptionalSelector.selects_from` establishes the complete loop invariant.
At a loop boundary the tape is

```
B 0^j 1^k B 1^c B B B B^(C-c) R,
j+k=I, c<=e, C>=2*e.
```

The main theorem `selects` starts with j=0, k=I and c=e. Put
`s = SelectedListDecoder.select e I` and `u = s-1`. It returns at the original
anchor with

```
B 1^I B 1^u B B B B^(C-u) R.
```

The exit is 15 if s=0 and 12 otherwise. Thus present zero has exit 12 with an
empty payload field, while absence has exit 15 with the same empty field.
Caller-owned exit rows are not executed. Both exterior frames and the index
are restored; the working source code is consumed. Preserving an original
program code for a later lookup remains the caller's responsibility.

`SelectorCost.cost I k c` is the exact remaining physical count established by
the execution theorem. With `U(n)=BinaryUnaryUnpair.cost n` and `(h,t)=Nat.unpair n`:

```
S(I,0,0)     = 3*I+5
S(I,k+1,0)   = 2*I+(I-(k+1))+7
S(I,0,n+1)   = 3*I+2*(n+1)+11+U(n)+H(n,h,t)
S(I,k+1,n+1) = 2*I+2*(n+1)+12+U(n)+T(n,h,t)+S(I,k,t)
```

`cost_le_visits` bounds this by the actual numerical visit count times a common
per-call bound. The resulting initial bound is exactly

```
S(I,I,e) <= (e+1)*(24*(e+2)^3 + 12*(e+1)^2 + 2*e + 3*I + 12).
```

The unary index width I remains visible. The result is polynomial in the
prepared unary code/index lengths, not in the binary length of their values.
The supplied capacity is a precondition, not free allocation or packet parsing.
`selects_encode`, `selects_present` and `selects_absent` connect the physical
result to the original optional list encoding. `exact_runtime`, `bounded_runtime`,
`actual_moves_with_exits` and `code_actual_moves` establish exact bounded
execution and the ordinary TM0/numerical-code bridges. Standalone selector exits
have a blank head and no Boolean machine answer.

## Support for the next dispatcher

`BinaryOpcodeClassifier` supplies an additional concrete 22-state machine.
It classifies a prepared unary field into 0, 1, 2, 3, 4, 5 or at least 6, with
seven arbitrary caller exits. It restores the entire field and anchor, preserves
exterior frames, and takes exactly `2*min(n,6)+3 <= 15` physical transitions.
It advances over at most six unary ones; the next symbol triggers the same
return in the saturated state. Exact bounded-run and TM0/code bridges are
proved. Classifying the decoder's opcode field does not itself implement
observation of the simulated target tape head.

`BinarySelectorIndexReset` supplies three concrete 39-state programs, one for
each symbol tag a=0,1,2. They clear the restored old index I, perform exactly a
increments, and charge every continuation. The selected row r and exterior
frames remain unchanged. The new selector capacity is `C+I-a`. Its general
prepared-layout contract requires `r<=C` and `r+a<=C+I`; after successful outer
selection, `r<e` and `C>=2*e` prove both these conditions and `2*r<=C+I-a`.
This covers the tight case I=0 and a=2. Exact execution, bounded evaluation and
TM0 bridges are provided, with a uniform bound `8*(I+r+4)^2`. Choosing and linking
one of these three modes belongs to the still-open complete dispatcher.

`DecoderResources` proves bounds in the unchanged program enumeration: list
length is at most its code, selected payloads are strictly below their containing
list code, and both selected instruction fields are bounded by the instruction's
containing program code. Successful steps validate their destination label
against program length. From the original zero-label initializer, the current
label stays at most e for every bounded run, including failed and zero-fuel runs.
This last theorem has a reachable-initialization premise; it is not a bound on
an arbitrary externally supplied control label. Symbol indices are at most two.

## Remaining work

A full physical selected instruction dispatcher still needs one counted
composition of outer selection, index reset, inner selection, unpairing the raw
instruction payload without list-node subtraction, opcode classification, and
active-successor presence checking on a saved original program code. These
individual operations must share an explicit tape layout and return convention.
The existing numerical `lookupCode_eq`, `selectedStep_eq`, `selectedObserve_eq`
and `rowPresent_eq` remain its exact specification.

Halt observation must inspect the simulated target tape symbol and ignore the
successor. An active successor requires only a present row, including a present
empty row. The new selector and classifier preserve the information needed for
these decisions, but are not yet that complete dispatcher.

The broader simulator still needs packet validation/conversion, preservation
and copying of original input data, workspace preparation, charged transfers
between caller regions, target-tape actions, scratch restoration, an arena
bound and integration with the physical binary fuel routine. Its full runtime
ledger, the exponential-time baseline machine, finite-table oracle collapse and
uniform PA oracle internalization remain open. All previously completed
arithmetic/logical/checker results remain unchanged; this pass makes no P-versus-NP
claim.

## Verification

The full `./scripts/check.sh` passes 1,448 strict build jobs, audits all 7,719
owned declarations across 143 proof/support modules, and passes all eight audit
regressions. Only `propext`, `Classical.choice` and `Quot.sound` occur in the
transitive axiom closure. No proof holes or custom axioms are accepted.
Independent read-only reviews found no defect in the promotions, predecessor,
internal-exit assembly, selector, classifier or index reset.

This pass adds twelve modules and 401 audited declarations over the decoder
snapshot. Dependency pins are unchanged. The two supplied Lean code blocks
match the checked candidate module apart from its added provenance comment and
whitespace. Source hashes, the complete supplied response, dependency pins and
archive/report consistency are recorded and checked when packaging.
