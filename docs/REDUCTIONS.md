# Formalization after the reductions response

The complete source response is preserved in `source/reductions-response.txt`.
This pass implements its smaller compiler, arithmetic-coding, ordinary-language
transport, Heyting proof-rule, annotated-checker, and fresh-oracle-stage targets.
`MILESTONES.md` and `FOLLOWUP.md` describe the preceding passes. Their completed
results remain available; their lists of outstanding work should be read with
this update.

The new results substantially reduce several interfaces. They do not yet
instantiate the full ordinary-language consistency switch or the oracle
counterexample. Ordinary P versus NP and the original SAT questions Q1–Q4
remain unresolved. In particular, the explicit-clock results concern specified
program-and-bound pairs; they do not exclude a certificate for a named program
whose polynomial bound remains existential.

## Explicit square-state compiler and concrete diagonal solver

`SquareCompiler` implements the proposed pattern recognizer for

```text
L(p,v) = { 1^i 0^(p+1) : i < p and bit(v,i) = true }.
```

Its states already have natural-number labels. There are exactly `(p+1)^2`
automaton states, including the rejecting sink; `p=0` is handled by the same
layout, with initial label zero equal to the sink. The transition rows use
bounded arithmetic, division, and remainder to distinguish prefix and
zero-counting states. `read_prefix`, `read_zero`, and `read_correct` establish
the recognition invariant and accepted language.

The actual machine program contains those `(p+1)^2` automaton rows followed
by **one additional halt row**. The blank transition writes the precomputed
acceptance bit onto the tape. `execution`, `exact_runtime`, and
`compile_correct` prove correct execution of this numerical program in the
existing `BinaryMachine` semantics, with exactly `|input|+1` real transitions.
A larger supplied fuel budget also returns the same successful Boolean output.
The previously established step correspondence connects these transitions to
Mathlib's TM0 model.

`compile_primrec` proves joint primitive recursiveness of the actual numerical
compiler. `compileVectorCode` gives an all-natural-number wrapper; malformed
vector encodings denote the empty list, and missing vector positions read as
false. No choice of a finite-state enumeration, compiler-existence hypothesis,
or `Fintype.equivFin` wrapper is used by this compiler.

`SquareClockedFamily` then computes the diagonal acceptance vector by bounded
simulation of the existing concrete clocked candidates. It proves:

* the compiled pattern language equals the existing clocked diagonal language;
* `solverCode` and the program/coefficient/exponent index `solverIndex` are
  primitive recursive;
* the resulting numerical program solves every input with coefficient `1`
  and exponent `1`;
* its index lies outside the prefix of candidates defeated by that family
  member.

These are uniform **external theorems over standard natural numbers and finite
lists**, including a concrete primitive-recursive solver construction. They do
not yet prove the source response's equation (14) or (18) inside PA. Those
contracts must also work for nonstandard family parameters and internally
coded vectors/tables in arbitrary PA models. Having an external PR compiler
is progress toward that task, not a replacement for it. The choice-based
finite-word-list compiler remains available, but is no longer needed for this
specific diagonal family.

## Actual uniform arithmetic coding

`ArithmeticCoding` begins the requested model-level implementation rather than
inferring PA provability from standard-model computation.

The nested program/coefficient/exponent packing uses Foundation's arithmetic
pairing functions. Bounded graph formulas represent packing and projection.
`pa_pack` is an actual PA theorem proving existence of the packed value and
all three projection identities, uniformly in every parameter. `pack_nat` and
`projections_nat` prove agreement with the external candidate enumeration.

For words, `repeatBlueprint` and `repeatConstruction` use Foundation's
arithmetized primitive recursion. `repeatAppend` appends a repeated symbol to
an internally coded finite sequence. Sequence preservation and exact length
are proved by internal Σ₁ induction in arbitrary IΣ₁ models. The derived
`testWord(i,p)` represents `1^i 0^(p+1)` even when `i` and `p` are nonstandard
model elements.

The actual PA theorems `pa_testWord_total_length`, `pa_testWord_functional`,
`pa_testWord_length`, and `pa_testWord_injective` establish a total functional
Σ₁ graph, sequence status, length `i+p+1`, and injectivity in `i` for fixed `p`.
The proofs first establish the relevant facts for arbitrary model elements,
then use classical completeness to obtain PA derivations. They are not merely
separate PA proofs for each standard numeral.

`encode_external_testWord` connects standard Boolean lists to this internal
sequence representation, and `testWord_natCast` gives the corresponding
absoluteness statement. The output-tag convention also agrees with the
external `Option Bool` encoding: `none`, `some false`, and `some true` have tags
`0`, `1`, and `2`; PA proves that these are precisely the values below `3`.

The boundary remains explicit: Foundation's HFS finite-sequence encoding is
not definitionally the same as `Encodable.encode` on the external machine's
lists. The program-table/input conversion, initializer, one-step evaluator,
bounded iteration, finalizer, and their model-level invariants are not yet
represented and connected here. The output-tag theorem is not itself an
arithmetic graph of the evaluator. Initializing the tape must also convert
HFS bits `0`/`1` into `Option Bool` symbol tags `1`/`2` (blank has tag `0`),
rather than copying the bit numbers directly. The intended certificate's Π₁
syntax still needs a proof using the selected representations.

## Ordinary-language transport closes two switch premises

`LanguageTransport` implements certificates in which a fixed relation
`R(w,x,b)` specifies successful execution of candidate `w` on input `x` with
Boolean answer `b`. The target language appears only in the membership
specification. Both true and false answers require success; timeout is not
accepted as a successful rejection. This relation's answer parameter uses
Boolean labels `0` and `1`, whereas `ArithmeticCoding.outputTag` encodes
`none`/`some false`/`some true` as `0`/`1`/`2`. The eventual execution relation
must connect successful answer `b` to result tag `b+1`; identifying these labels
directly would incorrectly equate successful false with timeout.
The certificate also quantifies over every natural-number input code without
a domain guard. The external machine consumes `List Bool`, while an HFS
`Seq` may contain non-Boolean entries. Instantiation therefore needs either a
binary-word domain guard or an explicit total decoding/normalization convention,
with malformed inputs and the associated length handled consistently.

`certificate_transport` and `family_certificate_transport` are actual PA
proofs that PA-provable language equality transports these certificates.
The evaluator and clock do not change, so this ordinary-language theorem
needs no induction over executions. The separate oracle problem still needs
transport of computations because changing an oracle can change a run.

Using the actual least PA contradiction-proof formula, `switched_empty` and
`switched_family` prove the two logical trigger cases inside PA: in the absence
of a contradiction proof, the language is empty; given its first proof code
`p`, the language equals family member `G(p,·)`. The unbounded logical switch
is deliberately not advertised as a primitive-recursive language definition.

`ordinary_switch` now discharges both transport inputs of the earlier
`ConsistencySwitch.switch_theorem`. Its three remaining computational PA
hypotheses are visible in its type:

1. a solver exists for the empty language;
2. every family member has a solver, uniformly in its parameter;
3. every member defeats the specified prefix of candidates, uniformly.

Assuming PA consistency and those contracts, it concludes PA-provable solver
existence but no PA certificate for any specified standard candidate numeral.
Since `R` and `G` remain arbitrary arithmetic formulas and those contracts
remain premises, this is a reduction of the application, not its completed
machine instance.

The length-bounded formula `boundedSwitched` is connected to the unbounded
one by `bounded_switch_eq`, given an actual PA proof of `prefixCondition`.
`bounded_ordinary_switch` therefore requires the same three contracts plus
that internal accepted-word length theorem; it assumes neither transport
premise. Identifying its length with the selected machine-input encoding and
proving a primitive-recursive presentation of its trigger remain separate.
“Length-bounded” describes the trigger restriction, not a syntactic Δ₀ formula
or a proved PR membership implementation: the displayed formula has an
unbounded outer length existential, and neither `leastProof.sigma` nor the
arbitrary family formula `G` is thereby syntactically bounded.

`PatternLanguage` discharges the remaining prefix condition for the actual
coded pattern family. Given an acceptance-bit formula `B(p,i)`, it defines
membership by `∃i<p (testWordDef(x,i,p) ∧ B(p,i))`.
`family_prefix` is a uniform PA proof, derived from the internal test-word
length theorem and valid for nonstandard parameters. Consequently
`PatternLanguage.ordinary_switch` needs only the three computational PA
contracts even for this length-bounded switched presentation: both transport
premises and the prefix premise have been supplied by the project. The
acceptance-bit formula `B` and execution relation `R` still remain parameters;
the actual evaluator, diagonal-bit correctness, uniform compiler and solver
contracts are not inferred from this length argument.

## Heyting equality, parameterized induction, and bounded decidability

`EqualityTransport` proves structural equality substitution inside the concrete
Heyting theory. `formula_transport` handles simultaneous substitutions for
arbitrary intuitionistic formulas, including implication and both quantifiers.
The implication case uses both directions; quantifier cases lift substitutions
and shift the object-language antecedent. `substitute_eq` yields

```text
H ⊢ s=t → (A[s] ↔ A[t])
```

with capture-avoiding substitution and arbitrary remaining parameters. It
requires no decidability of `A`. This is a derived object-calculus rule, not
Lean rewriting justified by an object-language equality assumption.

`OpenInduction` closes the finite parameter support of an arbitrary
intuitionistic induction matrix, restores its literal syntax after
specialization, and derives its open induction rule from an actual fully
closed induction axiom of the existing Heyting theory. Classical reading is
used to compute a syntactic support bound, not to replace the matrix's
intuitionistic connectives.

`BoundedErasure` proves the required order facts through the already completed
universal/quantifier-free translation bridge. It then proves the zero and
successor splitting laws for **arbitrary** fixed matrices:

```text
(∀x<0 A(x)) ↔ true
(∃x<0 A(x)) ↔ false
(∀x<t+1 A(x)) ↔ ((∀x<t A(x)) ∧ A(t))
(∃x<t+1 A(x)) ↔ ((∃x<t A(x)) ∨ A(t)).
```

No matrix-decidability premise is needed for these splitting results. The
matrix remains fixed as the bound changes, and equality transport handles the
endpoint case. `guard_equiv` also proves the equivalence between the faithful
NNF guard `¬(x<t) ∨ P` and the implication guard `x<t → P`, using order-atom
decidability; they are not identified by definitional equality.

`BoundedDecidability.bounded_decidable` combines those splitting rules with
actual parameterized Heyting induction. For arbitrary intuitionistic `A` and
bound term `t`, it proves inside H that `∀x (A(x) ∨ ¬A(x))` implies decidability
of both `∀x<t A(x)` and `∃x<t A(x)`. The accumulator contains the pointwise
decidability assumption and reserves a fresh variable for the bound; exact
shift/substitution identities ensure induction changes no matrix parameter.
Thus this is a uniform object-level finite-search theorem, not external
induction over standard numerical bounds.

`BoundedTranslation` completes the structural erasure target for an explicit
arithmetic grammar. `Bounded` contains quantifier-free formulas, conjunction,
disjunction, and arbitrarily nested literal `.ballLT`/`.bexsLT` quantifiers
with term bounds. The grammar is closed under rewriting and NNF negation.
`bounded_decidable_erasure_rew` simultaneously constructs actual H proofs of
decidability and negative-translation equivalence, with arbitrary substitution
and remaining parameters. Its bounded-existential case uses the completed
finite-search theorem; the bounded-universal case aligns the NNF guard with
its implication-based reading.

`PrenexBounded` adds a literal unbounded universal prefix. Erasure lifts through
this prefix, while decidability is asserted only for the bounded terminal
grammar. In particular, the development does not claim that arbitrary
universally quantified certificates are decidable.

`heyting_bounded_allClosure_decidable` and `heyting_allClosure_erasure`
close every bound parameter in actual H formulas. These are universally
quantified arithmetic conclusions, not just metalevel families of separate
numeral instances.

The public closed results also include `heyting_universal_erasure` and
`heyting_existential_erasure`. They yield an unwrapped
`existential_iff_pa_certificate` and
`stability_iff_conditional_pa_certificate` for supported one-variable matrices.
For supported sentences, `reading_provable_iff_pa` proves equivalence between
PA provability and provability of the faithful Heyting reading, using the
previous actual arithmetic embeddings and translation. These statements no
longer assume bounded erasure or finite-search decidability as interfaces.

This expands the completed unwrapped fragment beyond `UniversalQF`. Its scope
is deliberately syntactic: the project does not yet turn an arbitrary formula
merely classified semantically or classically as Π₁ into this grammar. A
particular machine/SAT certificate must still be shown to have the supported
syntax, or be connected to it by the requisite proved equivalences.

## Annotated LJ and Heyting proof validation

`AnnotatedLJChecker` defines finite syntax-only rule annotations for the actual
Foundation LJ calculus. A node contains its claim, rule parameters, and indices
of prior nodes; it contains no supplied proof. The checker reconstructs each
rule's precise premises and conclusion, including multiset contexts, optional
succedents, context shifts, free-variable operations, and quantifier
substitution. A reference must point into the already checked prefix.
`valid_sound` reconstructs an actual LJ derivation from acceptance.

`AnnotatedHeytingChecker` specializes this to the fixed arithmetic theory.
An explicit header contains the arithmetic matrix and either existential or
stability mode. The expected conclusion is reconstructed from the header,
avoiding an inverse parser for negative translation. Base-axiom tags and
induction tags carry syntax and reconstruct genuine axioms of the theory;
`AxiomTag.member` proves membership. The checker verifies a derivation from
that finite tagged axiom context.

Its `sound` theorem produces actual Heyting provability, not just validity in
a model. `accepted_search_terminates` then applies the existing arithmetic
witness/stability metatheorems: the actual PA proof-code search terminates for
every accepted typed certificate in either mode. The module includes an
accepted two-node existential certificate and rejection of a self-reference
in the first node.

`BoundedWitnessSearch` extends the existing actual PA search's exact domain
characterizations to the newly supported `PrenexBounded` grammar. Search
terminates exactly when H proves the faithful, unwrapped existential; the
conditional search terminates exactly when H proves that existential's
stability. Accepted typed certificates consequently imply the corresponding
unwrapped conclusion for matrices in this grammar. The source checker still
checks the translated conclusion computed from the header; erasure supplies
the unwrapped consequence afterward.

This closes the **typed annotated certificate soundness** task and connects
acceptance to target-search termination. It does not yet instantiate the
unconditional numerical totalizer. A concrete natural-number encoding/parser
for the intuitionistic syntax, rule annotations and headers, plus computability
proofs for decoding and checking, are still needed. Completeness of the
certificate format would be useful but is not needed for sound accepted-input
totalization. No primitive-recursive witness bound or PA proof of extractor
totality is claimed.

## Fueled oracle runs and explicit fresh full-block defeat

`OracleFuel` defines deterministic operational instructions: halt, ordinary
step, or oracle query. Every ordinary step and query consumes one unit of
fuel. An already successful terminal state is recognized even at zero fuel;
timeout and invalid output remain `none`. The bounded tree's outcome is proved
equal to direct execution, and its query list equal to the direct transcript.
The transcript length is bounded by the actual consumed steps and hence by
fuel. The tree is a proof interface; execution need only follow the actual
oracle answers rather than materialize all branches.

`FreshBlock` constructs the resources that earlier finite-stage theorems had
assumed. Given a supplied size bound `size(n) ≤ a*(n+1)^d`, it converts the
candidate clock to `C*(n+1)^K`, where `C=c*(a+1)^k` and `K=d*k`. The existing
explicit exponential witness chooses a fresh length beyond the old protection
bound and with `fuel < 2^n`.

The selector constructs only `fuel+1` distinct words `1 bits_n(j)`. Since the
transcript has at most `fuel` queries, bounded first-match search finds an
unqueried word. Primitive recursiveness is proved for the fresh length,
fixed-length bit words, candidate list, selector, and numerical protection
bound. These PR claims take the visited transcript as input; they do not yet
provide a coded oracle-machine transcript generator.

`operational_defeats_full_block` and `explicit_stage_defeats` connect the actual
fueled run to the adversary. They defeat the **whole** existential block
`{1z : |z|=n}`, not merely the small list searched for an insertion. Their state
premises include that the fresh block is initially empty and old protected
inputs lie below the supplied bound. Timeout is a failed successful-certificate
condition just as a wrong Boolean answer is.

The updated bound protects old inputs, the complete block by length, and the
visited transcript. `protected_defeat_persists` preserves both the bounded
outcome and full-block truth under any later oracle agreeing through that
bound. `advance_frozen_bound` and `advance_preserves_prefix` connect this bound
to the actual finite-stage update.

This completes the requested smaller operational finite-stage target for the
generic fueled machine and supplied input-size bound. It does not yet supply
a numerical oracle Turing-machine implementation, the particular circuit
encoder/size theorem, a full stage schedule maintaining the empty-block
invariant, arithmetic internalization, or the tagged baseline-collapse theorem.
Consequently the complete oracle consistency-switch application remains open.

## Remaining order of work

The immediate bottlenecks are now more specific:

1. Connect numerical machine encodings with arithmetic finite sequences;
   represent the bounded evaluator, diagonal vector and explicit compiler,
   proving their invariants for arbitrary PA-model parameters.
2. Discharge the three computational contracts of `PatternLanguage` using
   the actual diagonal bits and evaluator, with the intended certificate's
   syntax and input-domain convention checked. The structured family's
   bounded-prefix and ordinary transport obligations are already proved.
3. Add a numeric typed-certificate parser and formal computability proofs to
   instantiate the existing total extractor.
4. Supply the oracle machine/circuit encoding, recursive stage invariants,
   baseline solver and internal PA proofs before drawing the oracle conclusion.
5. Treat named programs with existentially unspecified bounds, I.10's complete
   runtime assembly, and Q4 as stronger subsequent problems.

These are formalization targets, not guarantees that every original proposed
application is correct. A successful kernel check verifies the exact theorem
types and their explicit hypotheses; it does not discharge still-uninstantiated
interfaces.

## Verification of this snapshot

Final whole-project verification: **passed** via `./scripts/check.sh`.

* Pinned compiler: Lean 4.34.0.
* Pinned Foundation revision: `1fb01b72de546e1b50821fd05b1314a8d958583f`.
* Full build jobs: **1,359**, including cached dependencies.
* Imported proof/support modules: **55**.
* Owned declarations audited, including private and generated declarations:
  **3,216**.
* Whole-project axiom result: only `propext`, `Classical.choice`, and `Quot.sound`; no proof holes or added axioms.
* Audit regression tests: **all eight passed**, including rejection of unused private axioms and anonymous proof holes.

Validation treated warnings as errors and audited the exact allowed transitive
axiom list `propext`, `Classical.choice`, and `Quot.sound`. The new package records
this run’s counts, source hashes and verification logs; its proof-input stamp
is checked again before packaging. Object-level
Heyting statements use actual intuitionistic derivations; PA noncertification
results retain their explicit consistency assumption.
