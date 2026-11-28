# Follow-up proof work

> Historical report from the preceding pass. See `MILESTONES.md` for the
> subsequent full response, new formal results, and current remaining gaps.

This report covers the eight directions listed in the latest retrieved reply
of *Constructive Proof of P NP*.
The latest reply was initially truncated by the reading tool. The user then
supplied its full text, and every section has now been read and attempted. The
complete response, original four turns, and subsequent handoff feedback are
preserved with retrieval provenance in `source/`. Completion below always refers
to the exact stated theorem, not all of the source’s complexity claims.

## Results by suggested direction

| Direction | Checked result | Still needed |
|---|---|---|
| Finite proof-code obstruction | Actual PA refutations below each named cutoff; strict/inclusive obstruction; actual internal least-proof existence and uniqueness; a constant-zero-in-ℕ controller with no PA-provable named range bound | Effective proof-checker compilation and functional-interpretation extraction are separate tasks |
| Local SAT certification | `LocalCorrect ↔ Correct`; Option-valued local tests require every relevant run to halt; equivalence to bounded SAT correctness; structural size includes available variables | Concrete binary syntax/interpreter and PA/HA-provable equivalence of the encoded certificates |
| Standard-root witnesses | Function-symbol semantics, term/substitution transport, persistence, actual LJ/theory soundness, every PA-minus base axiom, all closed induction instances including parameters; actual PA countermodels give both standard and double-negated-premise witness rules | Effective witness algorithm; full HA numerical existence with an HA-provable instance; equivalence to an independently formalized HA presentation |
| Arithmetic translations | Concrete Heyting-to-PA embedding and full PA-to-Heyting negative translation, including every base axiom, every induction axiom, and all parameter closures | Fixed SAT certificate translation-equivalence and effective coded proof conversion remain separate |
| Clocked slowdown | Operational finite-fuel simulation, unique halting times, exact first-halting stage, repaired growth obstruction, concrete two-instruction register countdown with exact runtime | Assemble the actual proof-search/delay program, include exponential counter initialization and simulation overhead, and prove the complete runtime contract inside PA |
| Consistency-switched finite language | Bounded binary-word membership, at most one accepted input per channel, support size ≤p, first-fast-run disagreement, short-input prefix agreement; executable finite-list DFA compiler; uniform PR and actual program-code compiler from PR bounded runs; exact proposed exponential-domination witness and numerical polynomial-fastness bridge; actual PA consistency-switch schema | Fix a common machine enumeration and real clock; discharge the bounded-run clock contract; internalize finite support/solver existence/defeat/equality transport uniformly in PA, then instantiate the switch |
| Finite-stage oracle construction | Executable fresh choice and stage runner; freeze prior queries and complete candidate blocks; preserve every prior disagreement; at most one insertion per stage and protected-prefix agreement; bounded-monotone stabilization and guarded limit membership auxiliaries | Implement the complete bounded machine-selection stage recurrence and its PR/cost proofs; instantiate the tagged bounded-acceptance baseline and prove uniform finite-table collapse, internal PA invariants, and equality transport |
| Finite candidate cover and finite testing | Actual PA rectangle-cover equivalence and finite case analysis; halting reduction and s-m-n compiler rule out testing bounds for all total codes; computable least-failure search and bound/correctness-decidability equivalence | Internal PA combined-solver/cost theorem; derive a PA finite cover from arbitrary PA E; polynomial-time/SAT-specific finite-testing equivalence needs an effective compiler with a verified polynomial clock |

**The proposed final finite-language theorem (17) and oracle theorem (21) are
not yet verified.** Their uniform PA solver-family and runtime obligations
remain uninstantiated.

## Completed arithmetic separation

`PNP.Witnesses.pa_existence_without_heyting_existence` proves, under consistency
of Foundation's actual PA theory:

```lean
(Peano ⊢ Incompleteness.existential) ∧
(Heyting ⊬ intuitionisticReading Incompleteness.existential)
```

The earlier PA existential/no-numeral-instance result is retained. The new HA
half no longer assumes an existence property: it follows from the fully proved
root-model construction and actual classical PA countermodels. The matrix is
an explicit Π₁ formula and the existential is Σ₂. This sentence encodes
consistency/proof codes; it is not the ordinary SAT existence sentence.

`Heyting` is explicit: faithful intuitionistic readings of Foundation's NNF
ordered-semiring/equality base axioms, plus induction for every intuitionistic
formula with all parameters universally closed. No axiom-validity hypothesis
remains in the concrete witness or embedding theorems. The project has not
proved equivalence to a second, independent presentation of conventional HA.
The use of classical metatheory/choice does not add classical axioms to Heyting.

The other new incompleteness example is stronger than the original toy
controller. Its arithmetic graph says `f(m)=m+1` if m codes a PA contradiction
proof, and `f(m)=0` otherwise. PA proves the graph total and functional. Under
consistency it is zero on all standard inputs, but PA proves no particular
numerical bound on its entire range. The one-query controller is tied to this
same arithmetic graph; no effective Kreisel extraction theorem is claimed.

## Arithmetic certificate consequences

For an arbitrary actual arithmetic matrix A, `NegativeCertificates` proves:

- HA proves ∃x Aᴺ(x) exactly when some standard numeral instance A(n) has a PA proof.
- PA proves ∃x A(x) exactly when HA proves ¬¬∃x Aᴺ(x).
- If PA proves ∃x A(x), HA stability of ∃x Aᴺ(x) is equivalent to existence of a
  standard PA numeral certificate (R03).
- Without that PA existence premise, stability of ∃x Aᴺ(x) is equivalent to
  some standard numeral having the PA conditional certificate (∃x A(x))→A(n)
  (R01).
- For an actual Π₁ matrix with ∃x A(x) false in the standard natural numbers,
  stability of ∃x Aᴺ(x) is equivalent to PA proving ¬∃x A(x) (R02).

All quantification over numeral witnesses is explicitly `Nat`. These theorems
use the actual arithmetic theories and completed translations/witness rules;
they do not postulate certificate extraction or axiom-translation hypotheses.
Their matrix is genuinely the negative translation Aᴺ. Applying them to the
thread's original SAT certificate still requires its arithmetic encoding and
HA-provable equivalence with that negative translation.

## Additional results from the complete response

`ExponentialDomination.explicit_domination` verifies the proposed witness
exactly: m = 2(c+k+N+2), n = 2^m gives n≥N and c(n+1)^k<2^n. Its channel
corollary uses the actual encoded word length e+n+1 and connects a numerical
polynomial bound to the existing first-fast-run disagreement. This is an
external Nat theorem; the machine-clock contract and uniform encoded PA proof
remain distinct obligations.

`FiniteCover.pa_rectangle_iff_cover` proves inside actual PA that the finite
rectangle of independent tests is equivalent to the disjunction of universally
correct candidates. It also composes with actual PA branch proofs. The finite
controller lookup-table argument is separately proved as an extensional
metatheorem; actual finite range does not supply a PA range proof.

`ConsistencySwitch.switch_theorem` derives the stated existence and
noncertification consequences from five actual PA proof inputs. Its inputs are the baseline
existence proof, uniform family existence/defeat proofs, and both internal
transport proofs. Least-proof existence and the final finite-obstruction
argument are discharged. The completed translations also yield the HA
nonprovability and nonstability consequences for a negative-translated matrix.
This does not instantiate those inputs for the proposed language or oracle.

The revised oracle baseline is tagged bounded acceptance. Its one-query
collapse argument is plausible for a concrete explicit circuit encoding: an
ordinary exhaustive evaluator with a hardcoded finite table has exponential
runtime, which one bounded-acceptance query can represent. This assessment is
not a verified runtime theorem. Uniform table compilation, the chosen universal
simulator, and the PA proof of the bound must still be built.

The new `OracleLimit` scheduler ignores absent events and already marked
program labels. Its complete state therefore stabilizes after at most p marking
events, though there is no computed bound on the stage of the last event. A
local length guard proves that evaluating length+1 stages gives final membership;
the resulting oracle differs from the baseline on at most p inputs and preserves
every ready, frozen defeat. A separate coded-recursion theorem proves primitive
recursiveness when the initial state, stage update, state evaluator, and length
are jointly primitive recursive. The actual bounded machine-selection schedule
and its coding have not been supplied. These stabilization and length-guard
results are external Lean theorems; their internal PA versions remain to be
formalized.

`CounterexampleSearch` formalizes the converse search argument and its
computability infrastructure. The full semantic equivalence with P≠NP still
needs a real polynomially clocked SAT enumeration and an effective perturbation
compiler preserving that clock. Mathlib’s `Code.evaln` approximation alone is
insufficient for this runtime claim.

## Changes required by verification

- The slowdown searches for a halting **stage** of a fixed contradiction-search
  machine. It does not assume that checking all proof codes up to n is cheap.
- Local certification keeps timeouts as `none` and includes successful halting.
  The size measure now counts the declared variables as well as formula mass.
- Standard-root universal quantification checks all elements in each future PA
  model, including nonstandard elements. Full closed induction retains every
  parameter. Atomic reflection uses embeddings rather than only homomorphisms.
- Finite oracle stages freeze whole candidate blocks as well as query traces.
  Preserving a transcript alone does not preserve the existential block answer.
- Finite support extraction is classical, while compilation of a supplied
  finite word list into an automaton is executable. Those are distinct claims.
- The finite-testing reduction uses actual partial-recursive code compilation.
  Its evaluator approximation is not mislabeled a machine-step clock.
- The audit now examines every declaration owned by a local module, including
  private and generated declarations. Any axiom outside the exact three-name
  allowlist fails verification. Warnings are errors, so anonymous examples with
  proof holes are rejected even when they do not remain in the environment.
  Regression cases test both protections, including imported unused private axioms.

## Remaining routes to full closure

The largest shared obstacle is one concrete arithmetized machine model with a
verified bounded interpreter, syntax operations, proof checker, and bit-cost
semantics. It must support both real executions and PA proofs about those
executions. Merely proving a function computable does not give a polynomial
runtime theorem or a uniform PA derivation.

For the finite-language counterexample, combine the checked finite diagonal
and DFA construction with that machine model, then prove the resulting family
properties uniformly in PA. The actual bounded-proof and least-proof
obstruction lemmas can then finish the consistency-switch noncertification
argument. The oracle version additionally needs its collapse baseline and
finite-modification simulation. Syntactic self-reference need not be part of
this revised route.

For the ordinary SAT claims, encode the local checker and prove its arithmetic
negative-translation equivalence. The new witness rules can replace the much
larger full HA existence/Harrop-extraction projects for the stated consequences.
The verified results do not decide P versus NP or Q1–Q4 for ordinary SAT.

## Translation status

`HANegativeTranslation.paToHeyting` constructs an actual Heyting proof of Aᴺ
from an actual PA proof of A. `pa_to_heyting` states the corresponding provability
implication. Every base axiom and full parameterized induction axiom is handled;
there is no residual arithmetic axiom-translation assumption. Free parameters
are closed syntactically, instantiated by LJ rules, and generalized back to the
source universal closure. The axiom-list wrapper is marked noncomputable; this
is not yet a verified numerical code transformation.

## Verification

The final `./scripts/check.sh` run succeeded with Lean 4.34.0 and pinned
Foundation/Mathlib dependencies. The complete Lake build passed (1,317 jobs,
including cached dependencies). The environment audit checked 1,631
declarations across 30 imported project modules and found only `propext`,
`Classical.choice`, and `Quot.sound`. All eight audit regression cases passed,
including imported unused private axioms and anonymous proof holes. Formal
modules contain no `sorry`, `admit`, or added axioms. `verification.json` records
source hashes and the exact pins; the archive includes the build/audit logs.
