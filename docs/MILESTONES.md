# Formalization after the revised milestones response

The complete source response is preserved in `source/revised-milestones-response.txt`.
This pass follows its smaller targets: syntactic translation erasure, the
least-proof unary-automaton example, explicit clocks, a finite-table solver,
and effective witness search. The earlier results remain in the project;
`FOLLOWUP.md` records the preceding pass.

## Complete coded unary-automata counterexample

`SingletonAutomata` completes the new response's section 2 using actual
arithmetic formulas, encoded finite transition and acceptance tables, and
Foundation's real PA contradiction-proof predicate. One natural number encodes
the state count, start state, transition table, and accepting-state set.

* `coded_recognizer_exists`: PA proves that some encoded DFA recognizes the
  unary language containing exactly the least contradiction-proof length, if
  such a proof exists.
* `no_named_coded_recognizer`: assuming PA is consistent, for **every standard
  numerical code d**, PA cannot prove that d recognizes this language.
* `standard_language_empty`: under that same consistency assumption, the
  language is empty in the standard model.

The missing internal obligations are now discharged. `runDef` represents
iteration of an actual finite transition table. `internal_singleton_compiler`
is uniform in the possibly nonstandard singleton length. `short_run_model`
proves the short-word property for each fixed standard table even at
nonstandard input lengths, using internal Σ₁ induction and absoluteness of the
evaluator. `named_recognizer_forces_cutoff` is the actual PA implication needed
by the existing finite-proof obstruction. No pumping, compiler, or PA-soundness
hypothesis is assumed in the final noncertification theorem.

The translated recognizer existential also has a Heyting double-negation
proof, while consistency excludes both its Heyting proof and its Heyting
stability proof. These statements retain the negative-translated recognizer
matrix; they do not silently erase its translation.

This is a theorem about finite automata. It does not exclude a PA-certified
general program and is not the ordinary polynomial-time or oracle theorem.

## Syntactic translation erasure: a checked fragment

`TranslationErasure` derives arithmetic atom decidability from the explicit
Heyting axioms, then proves decidability and translation erasure structurally
for quantifier-free arithmetic formulas. `UniversalQF` adds an explicit leading
universal prefix. The closed theorem is an actual Heyting derivation of
`∀w (Aᴺ(w) ↔ Aⁱ(w))` for matrices in that syntactic class.

The existential certificate characterization and the R01 stability/
conditional-certificate characterization are consequently available for the
faithful, untranslated reading of those matrices. `LJPropositional` supplies
actual intuitionistic proof rules over open formulas and the concrete theory;
these are not equivalences asserted merely in Lean's classical metatheory.

**This does not yet cover arbitrary bounded-quantifier terminal matrices.**
The response's full prenex Π₁ target still needs decidability and erasure of
variable-bounded quantifiers, with finite induction in Heyting arithmetic.
The same class also covers a single bounded universal with a
quantifier-free body by its literal guarded-universal syntax; this does not
supply general bounded-formula decidability. No classical prenex conversion
or broad hierarchy predicate is used as a substitute. A chosen SAT certificate also needs its own syntax/equivalence proof.

## Coded real-step bounded execution

`BinaryMachine` supplies a numerical enumeration of finite transition tables,
finite tape zippers, and a bounded evaluator `evalCode(e,x,t)`. Its alphabet is
blank/false/true. Its only active instructions move one cell or write one cell;
lookup and interpreter arithmetic are not counted as target-machine operations.

`step_corresponds` identifies each represented step with exactly one Mathlib
TM0 transition. The finite-control theorem, standard-initializer correspondence,
exact transition count, full-budget-or-early-halt theorem, and successful-halt
output theorem are all checked. Success requires an explicit halt opcode and a
Boolean on the tape; malformed instructions and timeout never become successful
answers. `evalCode_primrec` proves joint primitive recursiveness in the program
code, input, and actual step bound.

The interpreter's own execution speed is not being claimed polynomial, and is
not needed for this external finite-language construction. Uniform arithmetic
representation of these execution theorems is still open.

## Concrete finite-table Turing machines

`FiniteTableMachine` compiles the existing finite-word-list DFA into Mathlib's
TM0 model, with tape alphabet `Option Bool` (blank and two bit symbols), finite
control, single-cell right moves, and a final single-cell Boolean write. It
uses the DFA's start state as its distinguished initial control label;
`reading_is_init` connects that configuration to TM0's standard initializer.

`table_correct_and_time` proves the correct answer and exactly `|input|+1`
transitions for every finite word list and input. `run_writes_output` verifies
that the answer is physically written on the tape. This is an actual machine
execution theorem, rather than a numerical cost recurrence. No large arithmetic
operation is charged as a single machine instruction.

The finite table is part of fixed control. The interpreter that computes the
language's defining diagonal predicate need not be efficient. `CodedTableMachine` then encodes the DFA as an actual finite list of
numeric transition rows. Label zero is the genuine initial state; the program
uses an explicit halt opcode, and `tableCode_correct` proves successful output
under the same `|input|+1` clock in `BinaryMachine.evalCode`. Thus the numerical
solver bridge is also closed.

The compiler from a supplied finite-state enumeration is explicit. The
finite-word-list wrapper selects that enumeration using `Fintype.equivFin`
and is marked noncomputable. A uniform primitive-recursive compiler and its
internal PA representation have not been proved.

## Explicit-clock diagonalization

`ClockedDiagonal` computes the full finite support by a bounded loop over
`w<p`, testing the distinct words `1^w 0^(p+1)`. It proves immediate disagreement,
support size at most p, short-prefix agreement, and defeat of every candidate
whose certificate requires a successful Boolean halt within the supplied clock.
Timeout is retained as `none`; its default Boolean does not make it a valid
certificate. The generic support and membership constructions preserve primitive
recursiveness, and polynomial-clock composition is verified.

`CodedClockedFamily` discharges the evaluator premise using `BinaryMachine`
and a proved-surjective enumeration of numerical program/coefficient/exponent
triples. Its support and membership are unconditionally primitive recursive;
`defeats_program_and_bound` gives immediate disagreement for every indexed
program-and-bound candidate included in the family.

`ClockedDiagonal.tableMachine_correct_and_time` instantiates the real TM0
compiler: the constructed family has a solver taking exactly `|input|+1`
transitions. This establishes the external typed finite-family solver theorem.
`CodedClockedFamily.numeric_solver_correct` and `family_has_clocked_solver`
strengthen it to a **numerical program in the same enumerated machine model**,
with the explicit clock coefficient 1 and exponent 1. Its solver index is
proved outside the prefix that this family member diagonalizes against.
Uniform internal PA family proofs are still required to instantiate the full
consistency switch; the numerical code existence theorem alone is not that
uniform arithmetic theorem.

`ClockedOracle` uses query trees with `Option Bool` outcomes. Every stage
protects all queried inputs and the entire candidate block, including timeout
and invalid-output cases. The checked finite-stage theorem preserves every
failure in the final oracle. Freshness requires disjointness from prior frozen
inputs and fewer queries than candidate strings; it does not unnecessarily
count every previously frozen string against the current block's size.

These statements concern explicit program-and-bound candidates. They do not
exclude a PA proof with an existentially unspecified polynomial bound and do
not establish the stronger Q4 conclusion. Machine-to-query-tree compilation,
fresh clock-compatible block selection, and the oracle baseline collapse remain.

## Effective search with actual PA proof codes

`EffectiveWitnessSearch` uses Foundation's actual PA proof predicate and
encoded numeral substitution. A search index decodes into `(witness, proofCode)`.
The checker is proved computable; unbounded search is partial recursive and has
a proved `Nat.Partrec.Code` representation. This is a checked program-code
existence theorem, not an emitted executable code numeral. Every returned pair contains a
valid PA proof code of the claimed numeral instance.

The domain theorem is exact: search on a matrix A terminates iff the explicit
Heyting theory proves `∃x Aᴺ(x)`. The conditional search terminates iff Heyting
proves stability of that translated existential. For `UniversalQF` matrices,
both domain characterizations also hold for the faithful, untranslated reading. These are proved from the
completed certificate/witness results, not assumed extraction principles.

A separate totalization theorem checks a computable validity predicate first,
returns zero on invalid inputs, and searches on valid ones. Its explicit
premises are a computable formula decoder and a sound computable source-proof
validator. A numeric checker for the concrete HA proof presentation has not
been implemented in this module. No primitive-recursive extractor, useful
runtime bound, or PA proof of extractor totality is claimed.

## What remains, and the smallest useful next steps

1. Extend syntactic erasure through variable-bounded quantifiers. The concrete
   tasks are finite-induction proofs of bounded decidability and the corresponding
   negative-translation equivalences, followed by the existing universal lift.
2. Represent the numeric real-step evaluator and finite-list diagonalization
   inside PA. Prove the efficient finite-table compiler correct uniformly for
   all coded lists, including nonstandard lists in PA models.
3. Instantiate the existing five-premise `ConsistencySwitch` theorem with those
   formulas and uniform proofs. The explicit-clock ordinary-language
   existence/noncertification theorem remains open until this connection is done.
4. For the oracle application, compile clocked oracle machines to finite query
   trees, prove formula-size and fresh-block bounds, and establish the uniform
   baseline-plus-finite-table collapse theorem inside PA. Finite transcript
   protection is proved; these application premises remain open.
5. Implement a numeric checker for the exact Heyting proof presentation and
   its conclusion decoder, then instantiate the total extractor theorem.
   The actual PA target checker and unbounded search are already supplied.
6. Only after the explicit-clock theorem, return to named programs with
   existentially unspecified polynomial bounds. The stronger first-fast-run
   argument, I.10 runtime assembly, and the proposed Q4 separation remain separate.

The present work does not resolve ordinary P versus NP, the original ordinary
SAT questions Q1–Q4, or the complete oracle counterexample. A successful kernel
check certifies the precise formal statements above, not these still-open
applications. The package includes the build log, whole-project axiom audit,
audit regression log, source transcript, and a file-hash verification manifest.

## Verification of this snapshot

`./scripts/check.sh` completed successfully with the pinned Lean 4.34.0 and
Foundation revision. The full build completed 1,337 jobs (including cached
dependencies). The audit imported all 40 project proof/support modules and
checked all 2,174 owned declarations, including private and generated ones.
Only `propext`, `Classical.choice`, and `Quot.sound` occurred transitively.
Compilation used warnings as errors. All eight audit regression cases passed,
including rejection of private/unused axioms and anonymous proof holes.

The source snapshot contains no admitted proofs or added axioms. Ordinary Lean
classical axioms are metatheoretic; the object-level Heyting claims use actual
intuitionistic derivations. PA noncertification statements retain their explicit
PA-consistency assumption. File hashes, pinned dependencies, and verification
logs are included with the source archive.
