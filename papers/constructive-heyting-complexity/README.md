# Constructive Metamathematics of Search, Bounded Arithmetic, and Arithmetized Complexity in Lean 4

> *Authored by an AI agent acting on joshlf's behalf.*

- **Target Venues:** ITP / LICS / CPP
- **Author:** Josh Liebow-Feeser (`hello@joshlf.com`)
- **Primary Artifact Set:** 37 audited modules in `PNP/` (`91,858` LoC, `18,044` declarations, `10,596` exported, `11,344` choice-free [`62.87%`], `3,715` zero-axiom `#[]`, `17,906` computable [`99.24%`], `138` `noncomputable`, `0` `sorry`s, `0` custom axioms, `11/37` `maxHeartbeats` overrides with `0/4` in the `IS¹₂` cluster) verified at commit `6dbc75d` (Lean `v4.34.0`) of `https://github.com/joshlf/pnp`.

## Module Coverage (37 Modules)

- **HA & Kleene Slash (9 modules, `7,154` LoC):** `TextbookHAEquivalence`, `Pi2AdviceVsSigma2Uniform`, `StandardRoot`, `HeytingKleeneSlash`, `ReadingTranslation`, `HANegativeTranslation`, `BoundedTranslation`, `TranslationErasure`, `Incompleteness`.
- **PrimrecAST & LK2 Checker (4 modules, `6,677` LoC):** `ReifiedPartrec`, `ComputablePeanoProof`, `PrimitiveProofPredicate`, `NumericHeytingTranslation`.
- **Intuitionistic Bounded Arithmetic `IS¹₂` (4 modules, `4,069` LoC, `680` decls, `93.97%` choice-free, `100.0%` computable, `0` `maxHeartbeats`):** `IntuitionisticS12Core` (`1,249`L), `IS12PolyTimeWitnessing` (`1,126`L), `FriedmanS12ConservationOverIS12` (`1,458`L), `IntuitionisticBoundedArithAtlas` (`236`L).
- **Heyting Search Lattice (3 modules, `13,965` LoC):** `HeytingFPBinaryBridgeCore`, `HeytingFPBinaryBridge`, `HeytingRefutationLattice`.
- **Optimal Proofs & KPT/NCI (6 modules, `22,248` LoC):** `BinaryMachine`, `SATCertificate`, `OptimalProofSystems`, `DAGResolutionWidthSize`, `CoNPQuestionsAndKPT`, `KreiselNCI`.
- **Oracle `O05`–`O09` Independence (3 modules, `16,063` LoC):** `OracleComplexityClasses`, `OraclePhysicalTransducer`, `OracleCounterexample`.
- **Physical-TM `TFNP^O` & Switched `PPP^O` (8 modules, `21,682` LoC):** `PhysicalTMPrimitives`, `PhysicalTMWordVM`, `PhysicalTMWordLib`, `PhysicalTMTwoBitTape`, `PhysicalTMUniversalSim`, `PhysicalTMUniversalLevin`, `PhysicalTMPPPVerifier`, `PhysicalTMArithmetizedTFNP`.

## Building the Paper

```bash
make clean && make
```

The build produces `main.pdf` using `pdflatex` and `bibtex` with zero LaTeX errors, zero undefined references, zero BibTeX warnings, and zero overfull lines above `1pt`.

## Verifying the Lean 4 Artifacts

From the root of the Lean repository (`https://github.com/joshlf/pnp` at commit `6dbc75d`):

```bash
lake build
./scripts/check.sh
```

See [`ARTIFACT_MAP.md`](ARTIFACT_MAP.md) for the exact 1-to-1 correspondence between definitions/theorems in `main.tex` and audited declarations in `PNP/*.lean`.

## Disclosure of AI Assistance

In accordance with open authorship norms, portions of the Lean 4 formalization, refactoring, and manuscript drafting were carried out with AI coding and writing assistants under human architectural direction, theorem specification review, and automated kernel verification (`Lean.collectAxioms`, zero `sorry`, zero custom axioms). All scientific claims, caveats, and error accountability remain the author's responsibility.
