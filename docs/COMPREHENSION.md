# Finite comprehension, numerical checking, and concrete oracle tests

This pass follows the user's latest complete inline response. The file
`source/comprehension-task-brief.txt` is a derived working outline, **not a
verbatim transcript**. `REDUCTIONS.md` describes the preceding completed pass;
its remaining-work list should be read together with this update.

The new results prove word normalization, full-PA finite comprehension, a
smaller ordinary-language reduction, numerical parsing and sound checking of
annotated Heyting certificates, and concrete oracle circuits and machines.
They do not complete the ordinary-language or oracle consistency-switch
application. Ordinary P versus NP and the original SAT questions Q1–Q4 remain
unresolved. Specified program-and-clock candidates remain distinct from named
programs whose polynomial bound is left existential.

## Word representation and normalization

`WordNormalization` defines the actual arithmetic predicate

```text
Word(x) := Seq(x) and every in-range sequence entry is below 2.
```

Its normalization sends valid binary words to themselves and every other
natural-number code to the empty HFS sequence. The input length is the length
of that normalized word. Literal bounded graph formulas and actual PA proofs
establish totality, functionality, validity of the result, idempotence, and
zero length on malformed inputs.

Internal induction proves that appending repeated Boolean symbols preserves
word validity. Consequently `testWord(i,p)` is a valid nonempty word for
arbitrary parameters in every PA model, including nonstandard parameters.
The argument is not merely a transfer of separately checked standard words.

`WordCertificates` proves that the existing pattern language, its logical
switch, and its length-bounded switch are invariant under normalization. The
raw language formulas therefore need no new guard. Actual PA equivalences
connect all-input certificates for the normalized execution relation with
certificates guarded by `Word(x)` for the original relation. Malformed inputs
are accounted for explicitly.

Normalization is a mathematical input representation convention. It does not
claim that a target Turing machine decodes an HFS integer or normalizes a
malformed code without paying a computational cost. The represented machine
receives the decoded Boolean word, not the binary expansion of its HFS code.

## Full PA finite comprehension and the smaller reduction

`FiniteComprehension.pa_finite_comprehension` proves, for each supplied fixed
arithmetic formula `B(p,i)`, the actual PA sentence

```text
forall p n, exists v,
  BitVector(v,n) and forall i<n, (entry(v,i)=1 iff B(p,i)).
```

The induction keeps `p` fixed and varies a separate fresh bound `n`. The
successor step splits classically on `B(p,n)`, appends the appropriate Boolean
bit, and proves preservation of all earlier entries. Only after this proof is
complete does `pa_diagonal_comprehension` specialize `n=p`. A companion result
identifies zero bits with the negation of the predicate.

This is full-PA induction for each fixed formula, with no complexity
restriction on that formula. It is not a coded truth predicate, a universal
formula evaluator, a claim of arbitrary-formula comprehension in IΣ₁, or an
effective truth-vector algorithm for arbitrary `B`.

`DiagonalReduction` defines the diagonal bit by failure to obtain successful
true output on the distinguished test word. `test_membership` proves its
exact membership equation inside PA. `family_defeat` then derives uniform
defeat using only an actual PA proof that successful false and successful true
are mutually exclusive. Evaluator totality and correctness of the particular
external diagonal-vector algorithm are not premises of this argument.

The zero-parameter pattern family is empty. `baseline_from_family` therefore
derives baseline solvability from uniform family solvability rather than
retaining it as a separate computational assumption.

`ComprehensionReduction.family_from_tables` combines finite comprehension
with the remaining uniform table-machine contract. That contract requires an
actual PA proof that every internal Boolean vector of length `p` has a
numerical solver with the explicitly packed linear clock `c=k=1`, on all
normalized inputs. It must hold for nonstandard parameters as well.

`ComprehensionReduction.ordinary_switch` consequently has two explicit
computational PA premises: successful-output exclusivity and this uniform
table-solver theorem. With PA consistency, it yields PA-provable certificate
existence and unprovability of each specified standard candidate's
certificate. The concrete evaluator now discharges exclusivity; the uniform
table-solver premise remains. In particular, the previous external PR square
compiler is not itself the internal table-solver theorem.

## Represented deterministic evaluator and standard correspondence

`ArithmeticMachine` connects Foundation's cons-coded vectors with the
existing `Encodable` list layout. Its represented instruction lookup preserves
the distinction between a missing instruction and a present instruction whose
numeric code is zero. `instruction_encode` proves agreement on actual encoded
finite program tables. The program numbering has not been replaced by an
unrelated HFS-table enumeration.

`ArithmeticInput` closes the word-to-tape representation bridge. An actual
arithmetized backward scan converts the normalized HFS sequence to the
cons-coded list of tape symbols. Source bits `0/1` become tape tags `1/2`;
blank remains tag `0`. Internal induction proves the scan's exact length and
every entry, including for nonstandard model parameters. `pa_input_contract`
and `pa_input_entries` are actual PA theorems. The standard correspondence is

```text
input(ArithmeticCoding.encodeWord(xs)) = Encodable.encode(xs.map some).
```

`ArithmeticExecution` supplies concrete tape moves/writes, absorbing iteration,
and observation. Explicit halt is distinguished from invalid/missing instructions,
and successful observation requires a Boolean head symbol. The run is an actual
arithmetized primitive recursion whose fuel ranges over arbitrary model elements.
PA proves existence, uniqueness and the zero/successor equations in single uniform
sentences. Recognizing the halt row adds no active transition.

`ArithmeticPower` represents arbitrary-base exponentiation by another internal
primitive recursion. The coefficient, exponent and program projections retain
the previous enumeration. The represented clock is exactly
`coefficient(w) * (normalizedLength(x)+1)^exponent(w)`, including nonstandard
exponents, and the packed clock `c=k=1` simplifies internally to length plus one.

`ArithmeticEvaluator` assembles initialization and observation after bounded
iteration. Its literal Σ₁ graph `evaluateDef` is total and functional in PA,
with result below three. `pa_evaluate_recurrence` states the represented equations.
`relationDef` is the actual Σ₁ successful-answer formula: `b<2` and the evaluator
returns `b+1` at the candidate's supplied clock. `pa_exclusive` proves its two
successful answers are incompatible. `pa_family_defeat` therefore discharges
the abstract diagonal-defeat premise for this concrete relation.
Normalization is idempotent throughout initialization, evaluation and clocking.

`ArithmeticCorrespondence` now proves the standard bridge through each operation:
encoded configurations, tape actions, one-step absorption, halt observation,
iteration, initialization and evaluation. For every natural program number `e`,
Boolean list `u` and fuel `t`,

```text
evaluate(e, encodeWord(u), t) = Encodable.encode(BinaryMachine.evalCode(e,u,t)).
```

The HFS word wrapper is not identified with the external input wrapper by
definition: the proved tape conversion connects them. Every natural number is
already a program-table code in the existing list/pair enumeration, as shown by
`encode_decodeProgram`. Missing rows and invalid instruction opcodes still keep
their original behavior. A halt instruction's unused next-label field is not
range-checked, exactly as in the external `haltOutput`.

The correspondence covers typed external configurations and initialized word
runs. The total arithmetic state operators are also defined on other numbers,
but do not implement a separate decoder rejecting every malformed raw tape
configuration. In particular, observation checks halt status and the head symbol,
not validity of every cell in arbitrary externally supplied state codes. This is
an explicit difference from the response's stronger suggested malformed-state
convention; the exported evaluator always starts from normalized word input.

`ArithmeticApplication.bit_external` and `family_external` identify the selected
arithmetic diagonal predicate and whole family with the previously verified
external clocked language. `square_standard` transfers the external compiler's
length-plus-one correctness into this arithmetic evaluator in Nat. Finally,
`ArithmeticApplication.ordinary_switch` fixes the actual machine relation and
leaves just one computational PA premise: `uniformTables relation`. Exclusivity,
diagonal defeat, prefix correctness, transport and the comprehension reduction
are supplied by checked theorems. This is still a conditional application.

The uniform PA square-table execution theorem remains outstanding. Standard
compiler correctness does not prove it for nonstandard parameters.

The remaining representation and syntax obligations must also stay separate:
successful Boolean answers use tags `1/2`, while certificate labels are `0/1`;
timeout is not successful rejection. The desired certificate's supported
`PrenexBounded` presentation and a PR presentation of the bounded switched
language do not follow merely from naming their graph formulas.

## Numerical intuitionistic syntax and annotated checking

`NumericIntuitionisticSyntax` supplies an explicit recursive code for every
arithmetic intuitionistic formula. Lists use zero for nil and
`1+pair(head,tail)` for cons; formula nodes carry a tag and a coded field list.
The parser handles bottom, equality and order atoms, conjunction, disjunction,
implication, and both quantifiers. It reuses Foundation's actual arithmetic
term codec and checks field counts, relation symbols, and variable scope.

Child-code bounds justify recursion even when quantifiers change the number
of available bound variables. `ofNat_toNat` proves a round trip for every
typed formula. `primrec_normalized` proves joint primitive recursiveness in
the bound-variable count and raw code of the parser's normalized result;
`primrec_wellformed` proves the corresponding scope/formation test. Actual
`Primcodable` instances are obtained from this construction. Malformed input
has failure code zero; success uses the canonical parsed code plus one.

`NumericAnnotatedChecker` parses the entire existing annotated LJ rule set,
finite contexts, optional conclusions, witnesses, prior-node references,
Heyting base-axiom tags, and arbitrary parameterized induction bodies. Both
existential and stability modes are supported. The matrix header uses
Foundation's real classical decoder for `ArithmeticSemisentence 1`, with one
available bound variable and no free variables.

`decodeCertificate_code` represents every typed annotated certificate, and
`valid_code` proves exact agreement with the typed validator on those codes.
This includes invalid typed certificates; numerical parsing does not supply
a proof or bypass rule validation. The encoder's choice of a list representing
a multiset is used for the round-trip theorem, not by the executable raw
decoder or validator.

`accepted_sound` reconstructs actual Heyting provability from numerical
acceptance. `accepted_search_terminates` connects acceptance to the existing
search for a real PA certificate in the matching target mode.
`guardedSearch_total` proves metalevel termination for every raw input: reject
with zero, or return one plus a successful PA search index. Its result theorem
identifies an actual PA proof candidate for the mode-specific numeral
instance. An accepted example and rejection of malformed code zero are
checked.

The complete validator still lacks a proved `Computable`/`Primrec` theorem.
Formula parsing has those proofs, and several certificate-parser components
do too; the full rewriting/substitution, axiom/target expansion, context
comparison, and annotated-node validation pipeline has not been assembled
into that theorem. Therefore metalevel totality of `guardedSearch` is not yet
a theorem giving a total computable numerical extractor. No primitive-recursive
witness bound, PA proof of extractor totality, runtime estimate, or emitted
program numeral is claimed.

## Concrete oracle circuits and the exact size calculation

`OracleCircuit` implements the proposed binary circuit format with six gate
kinds, three-bit tags, self-delimiting unary fields, and a header containing
variable count, gate count, and output index. Oracle gates include their
argument count and explicit predecessor list. Parsing rejects unsupported
tags, invalid input/output indices, forward references, and trailing bits.
Encoder/parser round trips and the well-formedness of accepted circuits are
proved.

The test circuit has input gates `0,...,n-1`, a true gate at `n`, and an oracle
gate at `n+1` with arguments `[n,0,...,n-1]`. Its output therefore asks exactly
`A(1z)`. `testCircuit_sat` proves

```text
Sat_A(encode(testCircuit n)) iff exists z : List Bool,
  length(z)=n and A(true::z)=true.
```

The actual encoder, including every header field and oracle reference,
satisfies `testCircuit_length = n²+9n+15` and
`testCircuit_size_bound ≤ 16(n+1)²`. Both results include `n=0`; the proposed
count is confirmed without modification. `testCircuit_primrec` proves
primitive-recursive generation of the actual bitstring. This does not assert
SAT completeness or an efficient circuit-evaluation algorithm.

`OracleCircuitFresh` substitutes this encoder and size bound into `FreshBlock`
with `a=16,d=2`. Its stage theorem uses the actual encoded circuit and the
specified polynomial clock on its actual length. It obtains an unqueried
candidate and defeats successful SAT certification after the finite oracle
update. The earlier generic size and query-count premises are discharged.
Protection of the entire block is connected to preservation of the encoded
circuit's SAT truth.

## Concrete oracle machine and primitive-recursive bounded runs

`OracleTapeMachine` adds a numerical finite transition table with a work tape
and a query tape, each using the three-symbol alphabet blank/false/true. The
work tape initially contains the input; the query tape starts blank. An
ordinary opcode performs exactly one existing move or write on one tape.
The query opcode reads the contiguous nonblank word beginning at the query
head, branches on the oracle answer, and consumes one transition. It does not
alter either tape. This query convention is part of the explicit machine
model.

Only an explicit halt with a Boolean work-tape head succeeds. Missing rows,
invalid active instructions or active successors, and halted blank output fail.
Active successors stay inside the finite table; a halt instruction does not use
its successor fields. The direct numerical interpreter and transcript are
proved equal to the existing `OracleFuel` semantics; execution need not
materialize a branching query tree.

The physical nonblank-cell invariant is stronger than just a query-count
bound. Moves preserve the written-cell count, a write raises it by at most
one, and a query reads only existing cells. From the blank initial query tape,
every queried word has length strictly below the total fuel budget. Thus the
model cannot create an arbitrarily long query in an uncharged instruction.
The transcript contains at most `fuel` queries. `coded_stage_defeats` supplies
this actual numerical machine and its initializer to the circuit-stage
theorem. Its previous-protection and empty-fresh-block state hypotheses remain
explicit.

`OracleTapePrimitive` proves that the direct bounded numerical evaluator and
visited transcript are primitive recursive, jointly in program code, input,
and fuel, **for a fixed oracle whose membership function is PR**. The proof
uses a forward iteration with a transcript accumulator and proves its equality
to direct operational interpretation. Arbitrary oracles are not assumed
computable.

For `A_S(q)=baseline(q) or q in S`, membership is jointly PR in the finite
insertion list `S` and query `q`, given a PR baseline. The additional module
`OracleFiniteInterpreter` carries `S` as an unchanged recursion parameter and
proves `evalFinite_primrec` and `transcriptFinite_primrec`: **actual numerical
bounded evaluation and the complete visited transcript are jointly primitive
recursive in `S`, program number, input and fuel**, for that fixed PR baseline.
The theorem concerns the original interpreter by the established forward-run
correspondence, not a different computation. This closes the varying-table
interpreter gap left by the fixed-oracle theorem.

`finiteOracle_empty_block` separately derives empty fresh-block semantics from
the reserved prefix and the bound on lengths of earlier insertions. The full
coded stage schedule and its simultaneous insertion/protection invariant are
still not implemented.

The measured transitions are the actions of the target oracle machine, not
the implementation cost of its Lean table lookup or arithmetic. No polynomial
universal-interpreter overhead or baseline-collapse theorem is inferred.

## Remaining work and verification

The immediate mathematical tasks are now:

1. Represent the actual emitted square table and prove its instruction-lookup
   law, including the additional halt row and division/remainder indexing. Then
   prove the internal tape/control invariant through arbitrary model input
   length and successful output at length plus one. This supplies the remaining
   uniform table-solver premise; finite comprehension then finishes family
   solver existence, and the zero case supplies the baseline.
2. Check the intended certificate syntax and switched-language PR presentation;
   these are separate from the switch's logical transport.
3. Prove computability of the entire numerical annotated validator and its
   header operations to obtain the total computable extractor theorem.
4. Implement the full `p`-stage loop using the now-jointly-PR numerical
   interpreter, and establish its insertion/protection bounds and persistence
   of all prior defeated tests.
5. Supply oracle arithmetic internalization and the baseline finite-extension
   solver/collapse proof before drawing the full oracle conclusion.

These are remaining proof obligations, not new interfaces counted as solved
instances.

**Whole-project verification passed.** `scripts/check.sh` completed the strict
full build (1,378 jobs), checked all **4,493 owned declarations in 74
proof/support modules**, and passed all eight audit regression cases. This adds
19 modules and 1,277 audited declarations to the preceding reductions snapshot.
The transitive axiom audit found only `propext`, `Classical.choice`, and
`Quot.sound`; no custom axioms or proof holes were accepted. Warnings are errors.
Private and generated declarations are included. `verification.json` records the
current proof-input hashes and packaged-file hashes.

The first four new oracle modules independently pass strict builds (1,017 jobs in
their combined dependency closure) and audits of all 436 owned declarations:
270 circuit, 11 circuit/fresh-stage, 105 tape-machine, and 50 PR-interpreter
declarations. Only `propext`, `Classical.choice`, and `Quot.sound` occur in their
audited dependencies. These counts include private and generated declarations
and do not replace the final whole-project audit, which also includes the
additional joint finite-oracle interpreter module.

The project remains pinned to Lean 4.34.0 and Foundation revision
`1fb01b72de546e1b50821fd05b1314a8d958583f`. Arithmetic conclusions use actual PA
or Heyting formulas and proofs; consistency assumptions remain explicit in
noncertification results.
