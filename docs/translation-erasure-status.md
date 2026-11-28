# Translation erasure: verified scope and remaining bounded steps

`PNP/LJPropositional.lean` and `PNP/TranslationErasure.lean` compile under the pinned Lean 4.34.0 with warnings as errors. The former proves the intuitionistic propositional-rule instances from actual Foundation LJ derivations and wraps open formulas over finite lists of closed theory axioms. It does not assume intuitionistic completeness.

The arithmetic atom decidability proof is concrete: the actual Heyting base contains the faithful NNF reading of each PAminus equality relation-extensionality axiom. Specializing its two tuples to identical terms, and using proved reflexivity, yields equality/less-than excluded middle. Structural proofs then give decidability and negative-translation erasure of all quantifier-free arithmetic formulas, with arbitrary arithmetic terms and arbitrary free parameters.

`UniversalQF` is exactly a literal string of universal quantifiers over a quantifier-free NNF body. `UniversalQF.rew` proves closure under term rewriting. `universalQF_erasure_rew` gives open H derivations and `heyting_universal_erasure` gives the actual closed H theorem forall w (A^N iff A^i). No atomic decidability, stability, or translation-erasure assumption is supplied by callers. No classical hierarchy/prenex conversion is used.

The compiled unwrapped corollaries for one-variable matrices in that class are:

* H proves exists w A^i iff some standard numeral instance A[m] has a PA proof (`existential_iff_pa_certificate`).
* H proves double-negation elimination of exists w A^i iff some standard numeral m has a PA proof (exists w A) -> A[m] (`stability_iff_conditional_pa_certificate`).
* Sentence-level H reading provability iff PA provability (`reading_provable_iff_pa`).
* A single variable-bounded universal with a quantifier-free body is already in `UniversalQF` (`boundedUniversalQF_mem`): its guard and body form a quantifier-free matrix below one literal forall. This theorem is NOT bounded-formula decidability, and it does not cover bounded existentials.

## Bounded-quantifier investigation

A bounded probe checked that the actual PA sentence forall x y (x < y+1 iff x<y or x=y) is provable by arithmetic completeness and is syntactically UniversalQF. Consequently the now-verified restricted bridge can derive its faithful H reading. That order fact is not the missing difficulty.

The extension to arbitrary bounded formulas still needs a proof-rule development:

1. Derive equality substitution for an arbitrary intuitionistic formula (including quantifiers), with correct binder renaming and term substitution. The existing LJ modules provide syntactic rewriting of derivations, but no ready equality-elimination API was found.
2. Prove in actual H the finite-interval base and successor splits, notably (exists x<0 B(x)) iff false and (exists x<t+1 B(x)) iff ((exists x<t B(x)) or B(t)), together with the dual bounded-universal splits. This consumes order decomposition plus equality substitution and actual quantifier rules.
3. Instantiate the existing full Heyting induction scheme, with all free parameters properly closed and restored, on the excluded-middle formula for the bounded quantifier. Prove its base and successor derivations from steps 1–2 and recursively proved matrix decidability.
4. Finish a syntactic bounded-formula grammar and structural erasure/decidability proof, then allow that bounded grammar beneath universal prefixes.

These are not added as hidden hypotheses to completed results. The full bounded-delta0/prenex-Pi1 erasure theorem remains unproved. No claim is made about broad classical hierarchy membership, SAT certificates, primitive-recursive proof compilation, or internal PA search totality.
