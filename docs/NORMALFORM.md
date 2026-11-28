# Supported certificates, numerical extraction, and a witness-stage switch

The complete latest response is preserved verbatim in
`source/normal-form-response.txt`. This pass follows its three independent
branches: certificate normalization, numerical checker computability, and the
concrete bounded-acceptance baseline. It also proves the additional old-reading
nonstability consequence and constructs a separate effective trigger language.

The original ordinary-language switch remains closed. Its certificate now has a
literal supported Π₁ presentation with a same-candidate PA equivalence. The
original complete numerical Heyting checker is primitive recursive, and the
original guarded PA search has a total computable extractor. A separately named
witness-stage language has primitive-recursive membership and its own complete
PA existence/noncertification theorem. The oracle baseline predicate and its
finite-stage family are instantiated, but the requested exponential machine
runtime and oracle collapse remain open. These results do not settle P versus NP,
Q1–Q4 for SAT, or noncertification of a named program with an unspecified bound.

## The old faithful reading

`ArithmeticFaithfulStability.faithful_stability_has_certificate` proves a general
rule: if PA proves ∃A and the explicit Heyting theory proves stability of the
faithful reading of ∃A, then some standard numeral instance of A is PA-provable.
The proof uses the already checked negative-premise standard-root witness rule
and compatibility of the faithful reading with its classical reading.

Specializing it to the original `ArithmeticSquareConsequences.matrix` proves
`faithful_stability_unprovable` under PA consistency. This does not require or
assert a positive Heyting proof of the old faithful existential's double
negation. The old formula and language are unchanged.

## A literal supported certificate

`ArithmeticCertificateNormalForm` supplies positive Σ₁ formulas for successful
and unsuccessful evaluation, and for both membership and nonmembership in the
existing bounded switched language. The total deterministic evaluator is
essential: failure includes the unsuccessful tag, and is distinct from successful
false output. Test-word functionality and totality justify the complementary
family formulas.

The positive failure witnesses yield a Π₁ certificate formula. Foundation's
proved witness-collection/prenex theorem produces an actual bounded terminal
matrix. `bounded_of_closure` proves that its exact syntax belongs to the project's
existing bounded-erasure grammar, including bounding-term independence from the
new variable. The resulting `matrix` is literally one universal quantifier over
that bounded matrix, with the original candidate parameter unchanged.

Key checked results:

- `matrix_supported : PrenexBounded matrix`.
- `pa_matrix_equivalence`: PA proves the uniform equivalence to the old matrix
  at the **same candidate code w**.
- `classical_result`: under PA consistency, PA proves ∃w matrix(w) and proves no
  specified standard instance.
- `heyting_matrix_erasure` and `heyting_existential_erasure`: the completed erasure
  theorem applies to this concrete supported presentation.
- `faithful_consequences`: the explicit Heyting theory proves the faithful
  existential's double negation, but proves neither the existential nor its
  stability. `stability_iff_conditional_certificate` is also instantiated.

The bounded matrix is selected using `Classical.choose` from a proved existence
and equivalence theorem. It is a Lean formula with proved syntax membership;
this work does not emit its numerical code or implement an executable normalizer.
PA equivalence alone is not used to infer Heyting equivalence of the old and new
faithful readings. Positive unwrapped consequences above refer to the new
supported presentation.

## Exact numerical validation and total extraction

`NumericFormulaOperations` performs formula rewriting using numerical task states
and code-level recursion. Binder depth and the rewrite descriptor can change
while the source child code decreases. It proves exact agreement with typed
rewriting, shifting, substitution, opening, fixing, and one-variable rewriting.
`NumericFormulaDescriptors` checks canonical term codes, scope and descriptor
length, proves preservation under binders, and rejects malformed descriptors or
source formulas. The operations used by the checker have proved valid generated
descriptors.

`NumericFormulaTemplates` reconstructs the literal faithful and Goedel–Gentzen
translations. The recursion follows source syntax and does not recursively visit
newly emitted negative-translation templates. `NumericFormulaAxioms` proves exact
base-axiom and parameterized induction expansion, universal closure, and
Empty-to-Nat embedding of closed formulas. Thus the numerical goal is precisely
the existing header goal for both existential and stability modes.

`NumericRuleReconstruction` implements all eighteen original LJ rule cases. Its
correspondence theorem holds on every raw input, not only codes manufactured by
an encoder. The quantifier rules retain the exact shifted contexts, opening,
term substitution, and optional succedent. Contexts are lists compared with
multiplicity; computation never chooses a multiset representative.

`NumericValidation.validRaw_eq` proves equality to the original
`NumericAnnotatedChecker.valid` for **all natural input codes**. The proof covers
malformed certificates, syntax failure, rule/claim mismatch, ordered premise
references, reference bounds, and the selected result index and goal. References
are checked only against the already validated prefix. From the numerical
implementation's PR proof it derives:

```lean
theorem primrec_valid : Primrec NumericAnnotatedChecker.valid
```

Together with the previously checked PR header and mode projections, this closes
the whole-checker obligation. This is the full original validator, rather than
a restricted sound subset. Its previous accepted-input soundness theorem and
coverage of typed certificates remain applicable unchanged.

`NumericSearchTarget` proves computability of the exact mode-specific arithmetic
quotation. The stability mode uses the existing conditional matrix. Its code
agreement follows from actual quotation, cast and implication theorems; encodings
are not equated by convention. Computability of this target is sufficient; a PR
bound on every target operation is not claimed here.

`NumericSearchTotalizer.partrec_guardedSearch` proves partial recursiveness of the
original complete guarded search. Its already proved termination on every raw
input then yields `extract_computable`. Rejected inputs return zero. Accepted
inputs return i+1, where i pairs a numeral witness with a genuine PA proof code
for the exact mode-specific instance. `extract_accepted_proof` states this using
Foundation's actual `Proof Peano` predicate.

`extract_program` proves existence of an actual `Nat.Partrec.Code` halting with
exactly this value on every input. It does not emit a particular numeral for the
program, give a useful runtime bound, prove primitive-recursive extraction, or
prove extractor totality inside PA. The totality statement is metatheoretic.

## A separate primitive-recursive switched language

The implementation takes the response's §3.2 option. `WitnessBoundedTrigger`
chooses a bounded witness body δ(p,u) for the **original** contradiction-proof
predicate B(p), using a proved normal-form theorem. PA proves
B(p) ↔ ∃u δ(p,u). The fixed Boolean test of δ is proved PR using bounded-formula
evaluation. Its graph has an actual uniform PA totality/correctness theorem.

`hit(s)` searches both p and u through s, inclusively. It is PR, and PA proves
that a hit gives a contradiction-proof code p≤s and that some hit exists exactly
when some contradiction proof exists. The witness stage is not identified with
the proof code.

`WitnessBoundedSwitch` defines a **new** language using the first hit stage r,
the existing family at parameter r, and the existing input-length cutoff. It
proves PA solver existence using the completed square compiler. A certificate
for candidate w forces r≤w; hit soundness then gives a real proof code p≤w.
The existing finite-proof obstruction excludes every named certificate under
PA consistency. This is its own complete `ordinary_switch` theorem.

The module also supplies `membership : List Bool → Bool`, proves
`membership_primrec`, and proves exact `membership_correspondence` to the new
arithmetic language on the existing HFS word encoding. This standard-model
correspondence is separate from the PA switch proof, which handles arbitrary
arithmetic-model inputs. The PR theorem certifies membership of the fixed chosen
formula; it does not emit a checker numeral. No same-code PR theorem for the old
proof predicate, PR theorem for the unchanged old switched language, or equality
of the two languages is claimed.

## Concrete oracle baseline and resource prerequisites

`BoundedAcceptance` uses the proposed prefix-zero packet

```text
0 U(e) U(|x|) x U(s),       U(n) = 1^n 0.
```

The parser rejects malformed/trailing data and is proved exactly inverse to the
encoder. Encoded length is e+2|x|+s+4, so every parsed field is bounded by input
length. The baseline accepts precisely when the **existing actual program e**
returns true on x within 2^s transitions; malformed and prefix-one inputs are
false. Encoding, parsing, and baseline membership are PR.

This concrete baseline discharges the two premises of `OracleFiniteSchedule`.
Its instantiated family is PR, has at most p insertions, agrees with the baseline
through length p, and defeats every specified indexed program/coefficient/degree
candidate below p. Reserved prefix-one insertions preserve the answer on every
prefix-zero baseline packet, regardless of packet length.

`OracleCircuitBounds` proves successful parsing implies exact reconstruction by
the circuit encoder, and bounds variable count, gate count, output index and
oracle-query length by the input length. `BinaryTapeResources` bounds the actual
target tape span after t moves by |x|+t+1 and gives a concrete finite-control unary
scanner with an exact real-move count.

These are prerequisites for an auditable simulator. The PR integer-coded
evaluator does not provide the requested runtime theorem. A finite-alphabet
universal simulation with a proved bound K(m+T+1)^r on actual moves and writes
has not been constructed. The existing qualitative simulation lemmas do not
supply a counted polynomial overhead. Consequently the exponential baseline
machine clock, finite-table oracle-SAT collapse, and uniform PA oracle
internalization remain open.

## External raw-program all-clock defeat

`RawProgramDiagonal` instantiates the first-fast-run proposal with the actual
machine evaluator at budget 2^n on channel word 1^e 0^(n+1). Its run and language
membership are jointly PR. `defeats_program_and_bound` proves that no raw program
e<p solves this family at any specified coefficient c and degree k, using the
existing (length+1) clock convention. `defeats_all_clocks` quantifies over the
otherwise unspecified c,k externally. This uses successful-output persistence
and uniqueness at different actual transition budgets, not an assumed runtime
function or clock-simulation interface.

The family has support size at most p and the required empty prefix. The existing
finite-table compiler supplies an actual linear-time machine for each member.
The support and resulting solver code are chosen noncomputably; PR uniform solver
selection is not claimed. `solver_outside_prefix` proves that each chosen solver
has program code at least p, consistently with all-clock defeat.

These theorems concern a distinct new family. They do not internalize all-clock
defeat in PA, implement the arithmetic variable-length-pattern compiler, or prove
the stronger named-program/unspecified-bound noncertification switch.

## Remaining work and proposed next steps

1. First implement a concrete delimited binary decrement/zero-test TM0 routine,
   including head restoration, unchanged surrounding tape, and a linear real-step
   bound. Then implement the ordinary finite-alphabet simulator with scans for
   instruction lookup, target head updates, and fuel handling. Prove its real
   step bound, then specialize T=2^s to the baseline. The checked parser and tape
   bounds supply parameters, not the missing cost theorem.
2. Compile assignment enumeration and topological circuit evaluation with the
   baseline machine and a hardcoded finite table. Prove its exponential budget
   and the prefix-zero one-query reduction; then internalize the required
   oracle computations and schedule in PA.
3. For the stronger unnamed-bound conclusion, internalize the newly checked
   raw-program all-clock defeat and implement an arithmetic compiler for
   variable-length finite patterns. The current square family defeats specified clocked candidates;
   that statement must not be strengthened by dropping its clock parameter.
4. If the exact old switched language must have a PR presentation, prove a
   same-proof-code PR checker and its uniform PA equivalence. The witness-stage
   language is a deliberately different completed option.
5. An emitted numerical extractor or normalizer requires code generation beyond
   the proved existence/computability contracts. No efficiency conclusion follows
   from the total computable extractor alone.

## Verification

The full check passed **1,407 build jobs**, auditing **5,944 owned declarations
in 102 proof/support modules**, with all **eight audit regressions** passing.
This adds 16 modules and 746 declarations over the square snapshot.
Final build and environment-wide axiom audit results are recorded in
`verification.json` and the archive's `verification/` logs. The audit covers every
owned declaration, including private and generated declarations. Only `propext`,
`Classical.choice` and `Quot.sound` are permitted; strict compilation rejects proof
holes and the audit regression suite checks that these protections fail closed.
Historical reports remain unchanged and describe their own earlier snapshots.
