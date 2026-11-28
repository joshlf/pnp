# Waves 0–4 completion report — circuit-closure oracle counterexample, physical transducers, SAT certificates, and proof/register compilers

This report records the additive 33-module formalization completed in Waves 0–4
over the unchanged 267-module baseline (`a25ea08a5c7815eb093c33ab176e8ea37c0f8ff8`).

* **Unrelativized `P` versus `NP` and ordinary SAT questions `OrdinaryQ1`–`OrdinaryQ4`
  (`#45`–`#48`) remain open mathematical problems and are not resolved.**
* Over the primitive-recursive circuit-closure baseline `CircuitClosureOracle.bstar`
  (`docs/ARCHITECTURE_DECISION.md`, `#8`; distinct from `BoundedAcceptance.baseline`,
  which is preserved verbatim), the project proves **unconditional physical
  `NP^A`-completeness of `OracleCircuit.Sat A` (`#72`)**, **unconditional
  non-existence of a single uniform solver across all collapsing oracles (`O09`,
  `#74`)**, and — under `[Entailment.Consistent Peano]` — **the complete
  same-oracle `O05`–`O08` counterexample (`#73`)** simultaneously refuting
  relativized `Q1`–`Q4` while remaining extensionally equal to `bstar` on every
  input word in `ℕ`.
* Full-project strict verification (`./scripts/check.sh`) passes **1,606 build
  jobs** with `warningAsError = true`, audits **26,820 owned declarations**
  across **300 proof/support modules** (`299` imported in `PNP.lean` plus
  `PNP.AuditSupport`, audited by generated `PNP/AxiomAudit.lean`), passes all
  **eight negative audit regressions**, and finds only the standard axioms
  `propext`, `Classical.choice`, and `Quot.sound`.

---

## 1. Architectural choices and baseline preservation (`#6`, `#8`–`#11`)

Every file present in the 267-module baseline (`PNP/*.lean` excluding generated
`PNP/AxiomAudit.lean`, `lean-toolchain`, `lake-manifest.json`, `lakefile.toml`,
`AGENTS.md`, `scripts/*`, and `source/*`) is preserved with zero modifications.
As recorded in `docs/ARCHITECTURE_DECISION.md` (`#8`), three composable layers
avoid multi-thousand-state hand-assembled machine tables while preserving real
step-counted machine semantics:

1. **Primitive-recursive circuit-closure oracle baseline (`CircuitClosureOracle.bstar`,
   `#63`, `#64`, `#68`):** Defines `bstar` on packet `1 ++ encode e x 0` by
   evaluating `OracleCircuit.eval (finiteOracle bstar (decodeTable e)) x` when
   `x` parses as a valid circuit whose queries have length strictly smaller than
   the packet length (`q.length ≤ x.length < e + 2 * x.length + 4`, including
   `x = []` and malformed codes). Every reserved finite extension `finiteOracle bstar S`
   collapses `OracleCircuit.Sat` in `(3 * encodeTableNat S + 31) * (|x| + 1)`
   physical transitions via the existing 22-state `OneQueryCandidate.program`.
   The old-baseline exponential evaluator route (`#65`, `#66`, `#10`) and
   syntactic oracle self-reference (`#71`) are retired as not-planned
   alternatives rather than claimed for `BoundedAcceptance.baseline`.
2. **Relocatable `BinaryMachine` blocks and register-machine compilers
   (`BinaryBlock`, `RegisterMachineBlock`, `MinskyPartrec`,
   `ArithmeticRegisterExecution`, `#9`, `#54`, `#55`):** Provides composable
   single-entry/multi-exit relocatable `BinaryMachine` blocks, polynomial-overhead
   unary register simulation on `BinaryMachine`, `Partrec`-to-register halting
   compilation, and uniform `𝗜𝚺₁`/`Peano` register execution.
3. **Topological gate-witness checking and physical 2-tape oracle transducers
   (`OracleComplexityClasses`, `OracleCircuitVerifier`,
   `OraclePhysicalTransducer`, `#11`, `#72`):** Replaces exponential assignment
   search with linear-size topological wire traces (`LocalValid`, `#11`), proves
   `OracleCircuit.Sat A ∈ NP^A`, and compiles arbitrary polynomial-time `NP^A`
   verifiers into polynomial-size oracle circuits via a physical 2-tape
   Cook–Levin tableau transducer (`HasOracleTableauTransducer`), establishing
   `InPA A (satBool A) ↔ ∀ L, InNPA A L → InPA A L` unconditionally.

---

## 2. Summary of proved results by track

### 2.1 Relativized oracle hierarchy and counterexamples (`#5`: `#63`, `#64`, `#67`–`#70`, `#72`–`#74`)

* **External and internal circuit-closure collapse (`#63`, `#64`, `#67`, `#68`):**
  `HFSWordTable` supplies choice-free HFS word tables and `#[]`-axiom
  `wordRank`/`wordUnrank`. `CircuitClosureOracle` proves `bstar_primrec` and exact
  packet/prefix equations; `CircuitClosureCollapse` proves external linear-time
  collapse and instantiates `OracleFiniteSchedule`. `ArithmeticOracleCore`
  internalizes 2-tape `OracleTapeMachine` traces in `𝗜𝚺₁`/`Peano` and proves
  `pa_oracle_trace_transport` (`O04`). `ArithmeticCircuitClosure` internalizes
  `bstar` and `OneQueryCandidate.program e 0 0` uniformly across nonstandard
  HFS table parameters (`pa_reserved_table_solves_oracle`).
* **Specified-clock and all-clock `Peano` switches (`#69`, `#70`):**
  `ArithmeticOracleSchedule` internalizes `OracleFiniteSchedule` and proves the
  specified-triple `(e, c, k)` consistency switch `specifiedSwitchedOracle`.
  `OracleRawProgramLimit` internalizes a 3-field `OracleLimit` schedule
  (`allClockFamily`) freezing query transcripts and fresh circuit blocks,
  proving uniform `Peano` linear-time solvability alongside all-clock defeat for
  every raw program `e < p`.
* **End-to-end `O05`–`O08` counterexample (`#73`) and unconditional `O09` (`#74`):**
  `OracleCounterexample` defines `counterexampleOracle` (`Primrec` and `𝚫ᴬ₁` in
  `Peano`) via a non-self-referential witness-bounded `leastHitDef` trigger on
  `Peano` proofs of raw-program certification:
  - **`O05` (`o05_same_oracle_counterexample`):** Under `[Entailment.Consistent Peano]`,
    `Peano` proves an oracle-SAT solver certificate exists (`P^A = NP^A` via
    `#72`), yet for every standard raw program `e : ℕ`, `Peano` cannot prove
    even an existentially quantified polynomial clock (`∃ c k`) for `e`.
  - **`O06` (`counterexampleOracle_eq_bstar`, `o06_heyting_consequences`):**
    Under `[Consistent Peano]`, `counterexampleOracle` equals `bstar` on all
    words in `ℕ`, and `StandardRoot.Heyting` proves `∼∼∃¹` while proving neither
    `∃¹` nor Markov stability (`∼∼∃¹ → ∃¹`).
  - **`O07` (`o07_simultaneous_q1_q4_failure`, `o07_class_collapse_counterexample`):**
    The single oracle `counterexampleOracle` simultaneously refutes relativized
    `Q1`, `Q2`, `Q3`, and `Q4` (including same-`U` `RelativizedQ4`) in both
    negative-translated and faithful `PrenexBounded` forms.
  - **`O08` (`o08_extensional_equality_separation`):** Although
    `counterexampleOracle = bstar` extensionally on all words and `bstar` has a
    concrete `Peano`-certified linear-time solver (`#68`), `Peano` cannot prove
    wordwise equality (nor even finite query-prefix equality on the witness
    domain), directly illustrating why extensional equality in `ℕ` never implies
    `Peano`-provable equality.
  - **`O09` (`no_uniform_collapsing_solver`,
    `no_uniform_class_collapsing_solver_unconditional`):** Unconditionally (with
    no consistency hypothesis), no single oracle machine `e` decides
    `OracleCircuit.Sat A` across all collapsing oracles `A`, even when the
    polynomial clock `(c_A, k_A)` may depend arbitrarily on `A`.

### 2.2 Ordinary SAT formalization, constructive extraction, and open `Q1`–`Q4` bridges (`#4`: `#44`–`#55`)

* **SAT certificates, Cook–Levin reduction, and `OrdinaryQ1`–`OrdinaryQ4` (`#44`–`#48`):**
  `SATCertificate` defines a monotone bit codec (`f.restrict` strictly shrinks
  word length), proves `Primrec satWord`, defines literal `PrenexBounded`
  `satCert`, `satExists`, and `satPsi`, instantiates `R01`–`R04` directly on
  unwrapped `satCert`, and proves `inNP_polyPrimrecReduces_satWord` via a
  `Primrec` Cook–Levin tableau compiler. `SATQuestions` defines neutral
  propositions `OrdinaryQ1`–`OrdinaryQ4 : Prop` and proves their exact logical
  equivalences and conditional bridges without claiming unconditional truth or
  falsity.
* **Kleene-slash realizability and computable proof maps (`#49`, `#50`):**
  `HeytingKleeneSlash` proves full constructive numerical existence
  (`Heyting ⊢ ∃¹ A → ∃ n, Heyting ⊢ A/[↑n]`), the disjunction property,
  unprovability of `⊥`, and equivalence between `StandardRoot.Heyting` and
  `OpenHeyting`. `NumericHeytingTranslation` (`0` `noncomputable` declarations)
  proves `Primrec₂ validHeytingProof` (`44`-case completeness) and constructs
  `Partrec` proof-code transformers `i08Convert` (`I.8`), `paToHeytingMap`,
  `paToHeytingCertMap`, and `heytingToPaMap` (`I.3`).
* **Candidate combiner (`#51`), universal witness search (`#52`), Kreisel `NCI` (`#53`),
  `SlowProgram` (`#54`), and SAT perturbations (`#55`):**
  - `SATCandidateCombiner` (`#51`, `I.7`): Defines `Primrec combineCandidates`
    running self-reduction and explicit assignment verification over any finite
    candidate list, proving uniform `Peano` soundness and branch execution so
    any `Peano`-proved finite candidate rectangle/disjunction yields a single
    `Peano`-certified SAT solver (and `Heyting` existence), while explicitly
    preserving the open `N03`/`OrdinaryQ1` gap from bare `Peano ⊢ satExists`.
  - `SATUniversalSearch` (`#52`, `I.9`/`N04`/`N05`): Wraps `MovingPacketSimulator`
    into `universalSearchCode` and `timeoutSearchCode`, proving zero false
    positives, polynomial positive-instance halting from any valid bit-supplier,
    and certificate-justified polynomial-time SAT decision while keeping
    object-level `OrdinaryQ4` (`Peano ⊢ satExists → Polytime(↑U)`) separate.
  - `KreiselNCI` (`#53`, `N01`–`N03`): Constructs `#[]`-axiom
    `nciControllerOfCode` / choice-free `nciControllerCode` defeating every
    total recursive challenger on any `Peano`-proved `𝚺₂` sentence (`sat_kreisel_nci`),
    and proves via `obstructionOracleController` that semantic finite range does
    not imply a `Peano`-provable certificate (`N02`).
  - `SlowProgram` (`#54`, `I.10`): Assembles concrete `e_slow` solving the
    constant-false language by checking `checkProofPeanoAST` up to `n` and
    executing a `(n + 2)^(s + 3)` register countdown on contradiction hits:
    `Peano` proves correctness and `∃ c k` polynomial runtime of `e_slow`, yet
    under `[Consistent Peano]` no standard `(c, k)` is `Peano`-provable (and
    `e_slow` halts in quadratic time in `ℕ`).
  - `SATPerturbation` (`#55`, §8.2): Discharges `HasPerturbationCompilers` for
    polynomial-clocked `satWord` `BinaryMachine` candidates via `MinskyPartrec`,
    connecting computable finite-failure bounds to `¬InP satWord` without
    assuming `P = NP` or `P ≠ NP`.

### 2.3 Reified `PrimrecAST`, primitive-recursive `PA` proof checking, and choice-free code artifacts (`#7`: `#56`–`#58`, `#75`)

* **`ReifiedPartrec`, `ComputablePeanoProof`, `PrimitiveProofPredicate` (`#56`, `#58`):**
  A compact 7-constructor `PrimrecAST` (`zero`, `succ`, `left`, `right`, `pair`,
  `comp`, `prec`) compiles without axioms (`#[]`) to `Nat` evaluation (`evalAST`),
  `Nat.Partrec.Code` (`compileAST`), `PR.Blueprint` (`toBlueprint`), and register
  programs (`compileASTToReg`). `ComputablePeanoProof` reifies the full `Foundation`
  LK2 `Peano` proof checker (`checkProofPeanoAST`/`Nat`/`Code`, `#[]`) and
  `PrimitiveProofPredicate` proves uniform `Peano` equivalence (`#56` Target 1),
  giving `Primrec` membership for the unchanged `leastProof` switch and symbolic
  `normalizedCertificateCode` without `#eval` blowup.
* **`ExistentialClockErasure`, `RawProgramSwitchSyntax` (`#57`):** Proves `LJ`
  double-negation erasure for visible-`∃ c k` `PrenexBounded` certificates and
  establishes a separate `Primrec` witness-stage raw-program switch.
* **`ConstructivePrenex`, `NumericValidatorCode`, `ExtractorNumeral`,
  `ComputableTableCompiler` (`#58`, `#75`):** Eliminates `Classical.choice` from
  prenex normalization (`collectSigma1`/`collectPi1`), reifies all 93 annotated
  Heyting validator operations into `#[]`-axiom `validRawCode`, emits `#[]`-axiom
  `extractorCode`/`extractorCodeNumeral` equal to `NumericSearchTotalizer.extract`,
  and constructs a choice-free `Primrec` external arbitrary-width table compiler
  running in exact `|x| + 1` steps (`#75`).

---

## 3. Complete 33-module inventory

| Wave | Module | Lines | Issue(s) | Core verified contribution |
|---:|---|---:|---|---|
| W0 | `PNP/HFSWordTable.lean` | 635 | `#63`, `#67` | Choice-free HFS word tables; `#[]`-axiom `wordRank`/`wordUnrank` |
| W0 | `PNP/ArithmeticOracleCore.lean` | 781 | `#67` | Uniform `𝗜𝚺₁`/`Peano` 2-tape oracle traces & `O04` equality transport |
| W0 | `PNP/ExistentialClockErasure.lean` | 165 | `#57` | Constructive `LJ` double-negation erasure for `∃ c k` `PrenexBounded` certificates |
| W1 | `PNP/CircuitClosureOracle.lean` | 568 | `#63` | Primitive-recursive `bstar` by strict query-length rank descent |
| W1 | `PNP/CircuitClosureCollapse.lean` | 332 | `#64`, `#74` | External linear-time 1-query `bstar` collapse & circuit-SAT `O09` |
| W1 | `PNP/ArithmeticCircuitClosure.lean` | 6,185 | `#67`, `#68` | Uniform `Peano` internalization of `bstar` & `OneQueryCandidate` collapse |
| W1 | `PNP/SATCertificate.lean` | 4,591 | `#44` | Monotone `satWord`, `PrenexBounded` `satCert`, `R01`–`R04`, `Primrec` Cook–Levin |
| W1 | `PNP/HeytingKleeneSlash.lean` | 676 | `#49` | Kleene-slash numerical existence, disjunction property, `OpenHeyting` equivalence |
| W1 | `PNP/ReifiedPartrec.lean` | 758 | `#56`, `#58` | `#[]`-axiom `PrimrecAST`, `evalAST`, `compileAST`, `rfindBoolCode`, `toBlueprint` |
| W1 | `PNP/ComputablePeanoProof.lean` | 1,974 | `#56` | `#[]`-axiom `checkProofPeanoAST`/`Nat`/`Code`, `substNumeralNat`, `checkProofBlueprint` |
| W1 | `PNP/ConstructivePrenex.lean` | 194 | `#58` | Choice-free `collectSigma1`, `collectPi1`, `quoteSemiformulaNat` |
| W1 | `PNP/ComputableTableCompiler.lean` | 178 | `#75` | Choice-free `Primrec` arbitrary-width table compiler (`|x| + 1` steps) |
| W1 | `PNP/RawProgramSwitchSyntax.lean` | 212 | `#57` | `PrenexBounded` raw-program switch normal form & witness-stage switch |
| W1 | `PNP/BinaryBlock.lean` | 242 | `#9` | Relocatable single-entry/multi-exit `BinaryMachine` blocks & code bridges |
| W1 | `PNP/RegisterMachineBlock.lean` | 2,632 | `#9` | Counted unary Minsky register compiler & perturbation primitives |
| W2 | `PNP/OracleComplexityClasses.lean` | 3,845 | `#72` | Physical `InPA`/`InNPA` & `Primrec` `(T + 1)`-gate dynamic-mux verifier compiler |
| W2 | `PNP/OracleCircuitVerifier.lean` | 6,813 | `#11`, `#72`, `#74` | `LocalValid` topological checker, `inNPA_satBool`, `oracleCertPrenex`, `oraclePsi` |
| W2 | `PNP/MinskyPartrec.lean` | 1,807 | `#55` | `Primrec` `Partrec`-to-register compiler & exact halting equivalence |
| W2 | `PNP/SATPerturbation.lean` | 377 | `#55` | §8.2 `HasPerturbationCompilers` for polynomial-clocked `satWord` candidates |
| W2 | `PNP/ArithmeticRegisterExecution.lean` | 5,792 | `#54` | Uniform `𝗜𝚺₁`/`Peano` register execution, `compileASTToReg`, `slowDelayCode` |
| W2 | `PNP/NumericHeytingTranslation.lean` | 1,603 | `#50` | `Primrec₂ validHeytingProof` (`44` cases) & `Partrec` `i08Convert` / `PA`↔`HA` maps |
| W2 | `PNP/NumericValidatorCode.lean` | 2,380 | `#58` | `#[]`-axiom `validRawAST` & `validRawCode` (`93` reified validator defs) |
| W2 | `PNP/SATQuestions.lean` | 289 | `#45`–`#48` | Neutral `OrdinaryQ1`–`OrdinaryQ4` propositions & `R01`–`R03`/cover equivalences |
| W2 | `PNP/PrimitiveProofPredicate.lean` | 2,225 | `#56`, `#58` | Uniform `Peano` equivalence for `checkProofBlueprint`; symbolic `normalizedCertificateCode` |
| W2 | `PNP/ArithmeticOracleSchedule.lean` | 2,179 | `#67`, `#69` | Internal `Peano` `OracleFiniteSchedule` & specified-clock `specifiedSwitchedOracle` |
| W2 | `PNP/OracleRawProgramLimit.lean` | 3,700 | `#70` | 3-field `OracleLimit` `allClockFamily` & uniform `Peano` all-clock defeat |
| W3 | `PNP/ExtractorNumeral.lean` | 342 | `#58` | `#[]`-axiom `extractorCode` & `extractorCodeNumeral` = `NumericSearchTotalizer.extract` |
| W3 | `PNP/SlowProgram.lean` | 259 | `#54` | Concrete `I.10` `e_slow` with `Peano` `∃ c k` bound & uncertifiable standard `(c, k)` |
| W3 | `PNP/OracleCounterexample.lean` | 912 | `#73` | Same-oracle `O05`–`O08` & simultaneous relativized `Q1`–`Q4` failure |
| W3 | `PNP/OraclePhysicalTransducer.lean` | 11,988 | `#72`, `#74` | Physical 2-tape Cook–Levin oracle transducer & unconditional class-level `O09` |
| W4 | `PNP/KreiselNCI.lean` | 1,065 | `#53` | `#[]`-axiom `nciControllerOfCode` (`N01`) & `N02`/`N03` obstruction bridges |
| W4 | `PNP/SATUniversalSearch.lean` | 10,170 | `#52` | Counted `MovingPacketSimulator` `universalSearchCode` & `timeoutSearchCode` |
| W4 | `PNP/SATCandidateCombiner.lean` | 13,377 | `#51` | `Primrec combineCandidates`, uniform `Peano` branch execution, cover→certificate |

---

## 4. Companion proof-efficiency and theorem-generalization suites

Two strictly read-only companion verification suites were developed and kernel-checked
against the compiled `.olean` artifacts (archived separately so the 267 baseline modules in `PNP/` remain byte-for-byte untouched):

1. **4D Pareto Proof-Efficiency & Size Catalog (`OPT-01`–`OPT-19`):**
   19 self-contained drop-in replacements verified across 436 exported declarations
   (`isDefEq` types, `!isNoncomputable`, and `Lean.collectAxioms` non-regression)
   under 3-run interleaved `/usr/bin/time -v` + `#time` benchmarks, reducing
   targeted sections by **`-1,367` code lines (`-23.4%`)**, **`-8,141` lexical
   tokens (`-10.4%`)**, **`-179.5 s` elaboration `#time` (`2.10x` faster)**, and
   **`-20.57 MiB` serialized `.olean` size (`-28.5%`)** — led by `EqualityTransport`
   (`78.8 s → 2.4 s`, `-1.38 GiB` RSS, `-96.3%` `.olean`) and
   `ArithmeticCircuitClosure.OneQueryCompilerNat` (`53.6 s → 6.4 s`).
2. **Goal-Preserving Theorem Generalizations (`G01`–`G29`):**
   6 standalone `.lean` patch files (`3,270` lines, `0` warnings/sorries) proving
   92 generalized theorems alongside 1–3 line specialization proofs recovering
   every existing `PNP` signature: weakening `[V ⊧* Peano]` to `[V ⊧* 𝗜𝚺₁]`/`𝗣𝗔⁻`
   across machine, table, and register execution (`G01`, `G09`, `G14`, `G23`,
   `G24`), dropping `[Entailment.Consistent Peano]` on positive/constructive
   `∼∼∃¹` theorems and lifting `Heyting ⊢` to `OpenHeyting ⊢` & `OpenInduction.H ⊢`
   (`G02`, `G13`, `G16`, `G21`, `G25`, `G26`), eliminating `Classical.choice` on
   five families (`G06`, `G09`, `G10`, `G18`, `G26`), sharpening `O09` to
   unbounded arbitrary fuel (`G03`, `G27`), proving exact 4-way and 5-way `↔`
   equivalences for `SATCandidateCombiner` and `SATUniversalSearch` (`G28`, `G29`),
   and upgrading `SlowProgram`'s quadratic standard-model halting to an exact `↔`
   characterization of `Entailment.Consistent Peano` (`G23`).

---

## 5. Verification summary

* **Build & audit command:** `./scripts/check.sh`
* **Pinned toolchain:** `leanprover/lean4:v4.34.0`, Foundation
  `1fb01b72de546e1b50821fd05b1314a8d958583f`, Mathlib
  `5ed2965256430c3649e86755f9576b54eca72435`
* **Strict build jobs:** `1,606` passed (`warningAsError = true`)
* **Environment-wide axiom audit:** `26,820` owned declarations across `300`
  proof/support modules (`allowed = [propext, Classical.choice, Quot.sound]`)
* **Negative audit regressions (`scripts/test_audit.py`):** `8 / 8` passed
* **Standalone Three-Tier `Lean.collectAxioms` check:** `23 / 23` Tier-1 (`#[]`),
  `10 / 10` Tier-2 (`Classical.choice`-free), `11 / 11` Tier-3 (`!isNoncomputable`)
