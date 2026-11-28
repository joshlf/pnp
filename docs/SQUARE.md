# Uniform square execution and the finite oracle schedule

The complete latest response is preserved verbatim in
`source/square-execution-response.txt`. This pass follows its table-construction,
remaining-input induction, and two-component oracle schedule proposals.

The principal new result is **an actual PA proof of `uniformTables relation`**.
Consequently `ArithmeticSquareExecution.ordinary_switch` has only PA consistency
as a metatheoretic hypothesis; its machine-table premise has been discharged.
The complete external finite oracle schedule is also proved primitive recursive,
with prefix agreement and defeat of every specified candidate below its bound.
These results do not resolve ordinary P versus NP, SAT questions Q1–Q4, the
unnamed-polynomial-bound claim, or the complete oracle consistency switch.

## Arithmetic row compiler

`ArithmeticSquareArithmetic` uses the original external compiler's labels:

```text
sink(p) = p*(p+2)
count(p) = sink(p)+1
zeroState(p,i,j) = p+i*(p+1)+j, where i<p and j<=p.
```

Here `j` counts zeroes after the first zero has been consumed, starting at zero.
The response's zero-state coordinate starts at one; the implementation keeps the
existing compiler numbering and translates that coordinate consistently.
Arithmetic lemmas classify all labels below `count`, prove quotient/remainder
identities, and bound every transition target. They hold in arbitrary models of
IΣ₁, not only on standard natural inputs.

`ArithmeticSquareRows` represents the three-symbol instruction rows and constructs
the whole numerical program by a backward primitive recursion. The exact length
and indexed-row invariant are proved by internal induction at arbitrary model
bounds. The final table has `count(p)+1` rows, including the explicit halt row.

The lookup theorems `instruction_blank`, `instruction_false`, `instruction_true`,
and `instruction_halt` preserve the established encoding. A present instruction
with numeric code zero is returned as one; missing instructions are returned as
zero. Blank writes tape tag one or two and enters the halt row. Reading either
Boolean symbol performs one right move to the arithmetic `advance` label.

`ArithmeticSquareCorrespondence.compileVectorCode_nat` proves

```text
compile(p, encodeWord(v)) =
  SquareCompiler.compileVectorCode(p, Encodable.encode(v))
```

for standard Boolean lists with `v.length=p`. Thus the arithmetic compiler and
the external compiler use the same program numbers. HFS word/vector encoding and
the external cons-list encoding are connected by proof, not identified by
convention. The model-level functions are defined through Foundation's represented
recursion; their Lean `noncomputable` annotations do not stand in for an external
PR proof. The existing external compiler already has that PR theorem.

## Remaining-input induction and uniform PA solvability

`ArithmeticTapeWords` represents repetition on cons-coded tape vectors. Internal
induction proves its length and indexed entries, and decomposes every vector of
Boolean tape symbols of length `n+1` into a first symbol and a length-`n` suffix.
It proves the exact initialized tape of a test word and the converse needed to
identify raw input membership. Malformed HFS words still normalize to the empty
word; a nonempty test pattern cannot be confused with that default.

`ArithmeticSquareResidual` supplies a literal Σ₁ residual-language formula.
Its arbitrary-model theorems establish:

- At an empty suffix, residual membership is equivalent to the row's output bit.
- Consuming a Boolean symbol corresponds exactly to moving to `advance`.
- At initial label zero, residual membership of the normalized tape is exactly
  the existing `vectorLanguage(p,v,x)` on the raw input code.

Literal PA versions of these residual contracts are also proved.

`ArithmeticRunLaws` proves iteration splitting, fixed-state persistence, and the
first-step orientation `run(e,s,t+1)=run(e,next(e,s),t)` internally.

`ArithmeticSquareExecution.executes` then uses **full PA induction on one fresh
remaining-length variable**, keeping `p,v` fixed. Its literal induction formula
universally quantifies the control label, left tape, and remaining suffix. The
left tape is unrestricted because this program never reads back from it.
The induction uses the actual arithmetic compiler, actual represented transition,
and actual bounded iteration. It proves successful output after `n+1` transitions.
Recognizing the extra halt row consumes no additional transition, matching the
existing evaluator. No claim about minimal internal runtime is needed.

`evaluate_square` specializes this result to initialization and proves, for every
arithmetic-model input `x`, output tag two for vector-language membership and tag
one for nonmembership at fuel `normalizedLength(x)+1`. In fact it works for every
vector code: both compiler and language test whether an entry equals one. The
weaker requested contract with the `BitVector(v,p)` premise follows immediately.

`pa_compile_total_functional` and `pa_square_execution` export the compiler
existence/uniqueness and exact execution implications as literal PA sentences.
`pa_uniformTables` is the resulting actual PA theorem for the unchanged relation,
with program `compile(p,v)` and packed coefficient/exponent `c=k=1`.
Combining it with the already checked comprehension, exclusivity, diagonal defeat,
prefix, and transport theorems yields

```text
Assuming PA is consistent:
  PA proves there exists a certificate for the bounded switched language;
  for every standard candidate w, PA does not prove that candidate's certificate.
```

The certificate is the actual formula using the existing numerical program and
explicit polynomial clock. The theorem is
`ArithmeticSquareExecution.ordinary_switch`. It no longer assumes any uniform
machine-family theorem. Empty-language solvability comes from the zero-parameter
family, as proposed; no separate baseline program proof is required.

`ArithmeticSquareConsequences` also instantiates the existing constructive
results for this concrete matrix `C`. In the project's explicit Heyting theory,
under PA consistency:

```text
HA proves not-not exists w C^N(w);
HA does not prove exists w C^N(w);
HA does not prove stability of exists w C^N(w).
```

There is a further direct result: HA cannot prove the existential of the faithful
intuitionistic reading of `C`. The existing root-model witness rule would turn
such a proof into a standard PA certificate, contradicting `ordinary_switch`.
This negative result needs no translation-erasure theorem. It does not establish
the positive double-negation theorem for the faithful reading or the unwrapped
stability equivalence; those still require the appropriate syntax/equivalence.

This is the **raw arithmetic ordinary-language switch**. Literal supported Π₁
syntax, the remaining translation-erasure consequences for this certificate, and a
PR implementation of the final switched-language trigger are still separate.
Finite comprehension does not establish computability of an arbitrary truth
predicate. The explicit clock result does not imply noncertification of a named
program with an existentially unspecified polynomial bound.

`ArithmeticTapeValidity` additionally closes the optional general assurance
contract. `TapeValid` permits symbols below three, including blank; `ConfigValid`
requires a valid head and both valid tape vectors, with no control-label bound.
All actions and `next` preserve it, including missing/invalid/terminal cases.
Internal Σ₁ induction proves validity of every initialized run at arbitrary model
fuel; `pa_initialized_run_valid` exports the literal PA sentence.

No raw-state rejection guard was added. Existing correspondence claims retain
their encoded-configuration or initialized-input scope. Preservation of a valid
state does not assert rejection of every malformed externally supplied state.

## Concrete finite oracle schedule

`OracleFiniteSchedule` implements state `(S,L)`, starting with `([],p)` and
processing the original candidate enumeration at stages `j<p`. Each stage uses
the existing PR fresh-length function, the actual encoded test circuit, the
candidate's exact polynomial fuel, and the numerical oracle tape interpreter.
It inserts an unqueried reserved-prefix word exactly when the result is
`some false`. It always updates protection to cover the previous bound, the whole
test block, and every query, including when the outcome is timeout or `some true`.

Joint PR proofs cover all stage operations, iteration, and final membership. They
use a fixed baseline with an explicit `Primrec baseline` hypothesis; they do not
assert ordinary primitive recursiveness relative to an arbitrary oracle.

The structural invariant proves at most one insertion per stage, reserved prefix
one, and `p < word.length <= L`. The robustness invariant states that each earlier
recorded failure persists for every later finite table agreeing through the
protected length. Past test lengths are recovered from recursion prefixes and
are not runtime state fields. The successor proof treats unsuccessful, false,
and true outcomes separately and uses actual circuit SAT semantics and transcript
agreement.

Final theorems include:

- `family_primrec`: joint PR membership in the family parameter and word.
- `family_support_bound`: the insertion list has length at most `p`.
- `family_prefix`: agreement with the baseline through lengths **at most** `p`,
  slightly stronger than the requested strict-prefix bound.
- `family_defeats_candidate`: every candidate index below `p` fails its actual
  oracle-circuit-SAT certificate.
- `family_defeats_program_and_bound`: the same result for the unchanged numerical
  index of any specified program, coefficient, and exponent.
- `family_defeats_guarded_candidate`: failure persists even when certification is
  restricted to input lengths at least `p`; the chosen test satisfies that guard.
- `uniform_finite_family`: the bundled external PR, support, prefix, and defeat
  statement.

Defeat assumes the baseline contains no prefix-one word. The PR claim additionally
assumes baseline membership is PR. This completes the external family stage loop,
not its uniform PA internalization and not the tagged-baseline collapse theorem.
The latter still needs the actual exponential simulation-cost argument; baseline
membership being PR does not provide it.

## Numerical checker and remaining work

`NumericCheckerComputability` proves primitive recursiveness of the **original**
`NumericAnnotatedChecker.matrixCode` and `mode` on every raw input. Its numerical
`certificateOk` equals `decodeCertificate(q).isSome` for every natural number,
including malformed cases, all eighteen LJ rule tags, all base-axiom tags,
arbitrary-scope induction tags, and node/certificate lists. Header projection
therefore keeps the original whole-certificate parsing requirement and defaults;
it is not an unchecked extraction from a valid-looking header. Parser success is
not proof validity: reference ordering, rule correctness, and the final result
index remain responsibilities of the validator, exactly as in the original.

The same module proves numerical context equality is PR and equivalent to the
existence of a common decoded multiset. Multiplicities are retained, permutations
are accepted, and malformed contexts do not compare equal. It operates on parsed
lists and canonical formula codes, without choosing multiset representatives.

`NumericTermOperations` closes the term-level rewriting substrate. Numerical
rewriting is PR jointly in arbitrary primitively coded parameters and supplied PR
bound/free replacement maps. It agrees with Foundation's typed `Rew` on encoded
terms. A parser wrapper validates the source scope and preserves failure zero;
its result is the canonical transformed code plus one on valid inputs. Concrete
PR operations and correspondence cover bound lifting, free-variable shifting,
opening, closing, single free replacement and finite-vector substitution.
`qBound` and `qFree` implement exactly the lifted substitution `ω.q` under a
binder. Bound lifting and free-variable shifting remain distinct.

These results use explicit numerical recursion and compositional PR proofs,
not merely the fact that a Lean definition can execute. Inserted replacement
terms are emitted once rather than recursively rewritten again. The typed
correspondence hypotheses ensure replacement terms have the required scope;
no raw replacement-descriptor validation theorem is silently assumed.

The **whole validator** `valid` still lacks its Computable/Primrec theorem.
Remaining operations are formula-level traversal with binder depth, support and
induction closure, negative translation and target templates, exact LJ
rule-premise reconstruction, and the final validation fold. The term and header
results narrow this boundary but do not close it. Consequently the already total
guarded search is not yet proved to be a total computable extractor, and no PR
extraction bound, PA-provable totality, or emitted extractor numeral is claimed.

A promising next implementation is depth-parameterized numerical formula
recursion using the existing `nat_omega_rec'` infrastructure and the new exact
`ω.q` term operations; a fixed-depth history table would be insufficient. That
is a proposed next step, not a checked formula-rewriting theorem.

To finish the remaining proposed applications, the substantive obligations are:

1. A supported Π₁ presentation and PA equivalence for the chosen certificate,
   followed by application of the completed bounded-erasure theorem; also the
   effective switched-language trigger and its correspondence.
2. Computability of the complete numerical validator, including scope-uniform
   rewriting, closure, negative translation, rule reconstruction and axiom
   expansion, followed by composition with the existing total guarded search.
3. The oracle family's uniform arithmetic internalization and the specified
   baseline-plus-finite-table collapse proof, then the oracle switch instance.
4. The separate theorem for a named program whose bound is not specified.

## Verification

`./scripts/check.sh` passed: **1,391 build jobs**, **5,198 owned declarations in
86 proof/support modules**, and **all eight audit regressions**. This adds twelve
modules and 705 audited declarations to the previous comprehension snapshot.
Only `propext`, `Classical.choice`, and `Quot.sound` occur in audited transitive
axiom dependencies. Strict compilation rejects proof holes, and the environment
check includes private/generated declarations.

`verification.json` records the dependency pins, verification time and every
packaged source hash. The archive contains the full sources, this report, the
current proof inventory, and build/audit/regression logs; dependency caches are
excluded. No proof holes, custom axioms, or assumed machine-family interfaces
are used in the new completed results. Earlier reports remain historical
snapshots.
