# PNP: constructive provability and certificates

> **Live Results Dashboard:** [Overview & Theorem Catalog](https://serve-dot-zipline.appspot.com/asset/c7550a38-1df7-59e5-8c92-a4b022c0c993/zpc/n5uwtwlbtgv/)

A Lean 4 formalization of constructive provability, explicit certificates, and
complexity-theoretic barriers around P vs. NP, originating from the prompt below
and its follow-up mathematical questions. **Ordinary unrelativized P versus NP
and ordinary SAT provability questions (`OrdinaryQ1`–`OrdinaryQ4` in
`PNP/SATQuestions.lean`) remain genuinely open mathematical problems and are not
resolved here.** Over the primitive-recursive circuit-closure oracle baseline
`CircuitClosureOracle.bstar` (documented in `docs/ARCHITECTURE_DECISION.md`, and
distinct from the earlier `BoundedAcceptance.baseline`, which remains unchanged),
the repository proves a relativized same-oracle counterexample under
`[Entailment.Consistent Peano]` (`PNP/OracleCounterexample.lean`) and an
unconditional class-level non-uniformity theorem showing that no single oracle
machine collapses `NP^A` into `P^A` across all collapsing oracles
(`PNP/OraclePhysicalTransducer.lean`).

## Original prompt

> I have a hypothesis that *if* P = NP can be proven using classical logic, that implies
> the existence of a *constructive* proof of that equality.
>
> In particular:
>
> - Assume a classical proof of P = NP
> - Let Q be an NP-complete problem
> - By the preceding proof, there exists a `q` which is a polynomial-time solution for Q
> - `q` in and of itself constitutes a constructive proof of P = NP
>
> The only gap I see in this argument is that it’s possible that it might be impossible to
> construct a proof that `q` solves Q. I haven’t convinced myself that there must
> always exist *some* proof of `q` solving Q. Thus, a weaker form of the argument
> is that: a classical proof of P = NP implies the existence of a constructive proof of P = NP
> *or* implies that no polynomial-time solution to any NP-complete problem can be proven to
> be a polynomial-time solution to that problem.
>
> Help me think through:
>
> - Is my logic sound?
> - Is my weaker form of the argument sound?
> - Is there any way to prove the stronger form of the argument?
> - Is this a known result, or related to any known result?

The ordinary-language consistency switch is formalized in actual PA: assuming
PA consistency, PA proves that a solver-and-clock certificate exists but cannot
prove any specified standard candidate's certificate. Its machine-table premise
is discharged by an internal square compiler and execution theorem valid at
arbitrary arithmetic-model parameters.

The normal-form pass added a literal supported Π₁ certificate with uniform PA
equivalence at the same candidate code. The explicit Heyting theory proves the
new faithful existential's double negation, but neither its existence nor its
stability. Nonstability of the old faithful reading is proved separately, without
asserting positive double negation or an unproved Heyting equivalence.

The complete original numerical Heyting validator is now **primitive recursive**,
with exact agreement on every raw input, all eighteen LJ rules, both header
modes, and parameterized induction. Its guarded PA witness search now has a
**total computable extractor** returning genuine PA proof codes on acceptance and
zero on rejection. Existence of an implementing partial-recursive program is
proved; no concrete program numeral, extraction time bound, primitive-recursive
extraction bound, or PA-internal totality is claimed.

A separate witness-stage language has PR word membership, standard HFS
correspondence, and a complete PA solver-existence/noncertification theorem. It
uses bounded witnesses for the original proof predicate and deliberately changes
the old trigger language. The fixed witness formula is selected from a proved
normalization theorem; the unchanged old language is not silently declared PR.

The concrete bounded-acceptance oracle baseline and complete external finite
schedule are PR and instantiated. A concrete 3,402-state ordinary one-tape
machine now decides the baseline on every input within `2^(5*input_length+18)`
actual transitions. The supplied 484-state initializer is proved, including its
exact successful count, malformed-input rejection, physical workspace creation,
packet placement, and erasure of parser scratch. All counts use the existing
three-symbol machine semantics. The returning-call compiler runs a
source decider inside a prepared guarded frame, erases its input and scratch,
and returns its Boolean answer at the caller's original anchor. Its exact
count and `20*(H+input_length+2)` bound preserve both exterior frames.

A fixed reserved finite table can now be combined with the baseline into a
proved ordinary decider at clock `2^(5*input_length+19)`. The physical one-query
constructor also passes its exact all-oracle contract, including singleton
transcripts and zero cases. It gives a concrete linear-clock oracle reduction
conditional only on the remaining actual exponential-time circuit-SAT evaluator.
A literal 53-state reader now restores a prepared unary index, physical Boolean
field, blank anchor and arbitrary exterior frames, with distinct absence/false/true
return ports. Its exact cost is `4*I*k+k²+23*k+2*I+7`, where `k=min(I,|x|)`,
and is bounded by `8*(I+2)²`. The bound measures physical unary-index length.
A fixed-capacity guarded-call corollary gives every bounded-length query the same
cleared workspace shape; its preparation remains explicit.
Physical preparation of framed workspace, the circuit evaluator and assignment
loop, the resulting finite-table collapse, and uniform PA internalization
remain open.

The decoder pass adds a restoring 24-state unary comparator with exact physical
costs, four counted compact-field updates, the square-shell inverse arithmetic,
and a 92-state physical square-shell successor. A single 101-state machine now
computes `Nat.unpair n` from a preserved unary source, with explicit workspace
and at most `24*(n+3)^3` actual transitions. The optional-list selector is
primitive recursive and agrees exactly with the existing program decoder,
including missing/present distinctions and halt-before-successor observation.
The selector pass now implements those semantics with the supplied 265-state
table: exact physical execution, restored index, distinct present-zero/absent
exits, and the explicit polynomial bound. Counted promotion, predecessor,
internal-exit linking, symbol-index reset and opcode-classification routines
support it. The dispatch pass now proves the supplied 2,610-state instruction dispatcher:
saved program and symbol preservation, fixed workspace, all six exact branch
costs, and the bound `256*(e+q+4)^4` on actual transitions. The complete
prepared simulation is now closed by the moving-packet pass: the supplied
2,917-state table has exact `5*packet.length+1` rotations, counted fuel excursions,
and the proposed whole-run bound. Its output agrees with the original bounded
machine on every prepared configuration satisfying the stated capacity bound.
The initializer pass closes charged external packet preparation and the baseline
exponential clock, with no changes to the supplied initializer or baseline tables.

The distinct first-fast-run raw-program family now also has uniform PA all-clock
defeat, full PA finite support collection, and an actual represented rectangular
compiler executing in input length plus one. A separate raw-program consistency
switch is complete: PA proves solver existence, but under consistency no fixed
raw program has a PA-provable existential polynomial clock. This strengthens the
quantifier order for the newly defined language, leaving prior languages unchanged.

The earlier arithmetic incompleteness example, unary-automata counterexample,
full arithmetic translations, root-model witness rules, bounded erasure, external
square compiler, language transport and prefix results remain checked.
`docs/FRAMED.md` gives the current outcomes and exact remaining gaps.
`docs/INITIALIZER.md` preserves the preceding ordinary-input baseline snapshot.
`docs/MOVING.md` preserves the preceding prepared-simulator snapshot.
`docs/DISPATCH.md` preserves the preceding dispatcher snapshot.
`docs/SELECTOR.md`, `docs/DECODER.md` and `docs/COUNTED.md` preserve preceding snapshots.
`docs/NORMALFORM.md`, `docs/SQUARE.md`, `docs/COMPREHENSION.md`, `docs/REDUCTIONS.md`, `docs/MILESTONES.md`
and `docs/FOLLOWUP.md` preserve historical snapshots. `docs/STATUS.md` maintains
the full proof inventory.

## Build and verify

```sh
./scripts/check.sh
```

Pinned dependencies are Lean `leanprover/lean4:v4.34.0`, Foundation commit
`1fb01b72de546e1b50821fd05b1314a8d958583f`, and the transitive revisions in
`lake-manifest.json` (including Mathlib 4.34.0). On a fresh checkout, use
`lake update` and `lake exe cache get` as necessary before the check script.

The current snapshot passes **1,646 strict build jobs**, audits **51,082 owned
declarations** in all **333 proof/support modules** (`334` total `PNP/*.lean`
files including `PNP/AxiomAudit.lean`), and passes all eight audit regressions.
`docs/verification.json` and `verification/` record its provenance and source
hashes.

The script builds every local module and audits **every environment declaration
owned by a project module**, including private and generated declarations.
It fails on any transitive axiom outside exactly `propext`, `Classical.choice`,
and `Quot.sound`. Compilation treats warnings as errors, rejecting proof holes
even in anonymous examples that do not remain in the environment. Regression
cases check public/private/unused axioms, proof holes, imported unused private
axioms, and anonymous proof holes. No proof shortcuts or custom axioms
are accepted. Test fixtures containing deliberate bad axioms live only in the
ignored `work/` directory and are not part of the formalized mathematics.

The standard metatheoretic axioms do not grant classical reasoning inside HA.
Some proof-object wrappers and witness existence proofs use classical choice.
The numerical extractor has its own proved computability theorem; this does not
imply that every proof-object wrapper is an effective coded transformation.

## Main modules

| Modules | Contribution |
|---|---|
| `Incompleteness`, `FiniteObstruction` | Actual PA syntax, proof predicates, finite/least-proof obstructions, range-bound unprovability |
| `StandardRoot`, `Witnesses` | Explicit full Heyting presentation, soundness, countermodels, both witness rules, PA/HA separation |
| `ClassicalEmbedding`, `HAClassicalEmbedding` | Generic and concrete intuitionistic-to-classical proof-existence embeddings |
| `NegativeTranslation`, `ArithmeticTranslation`, `ReadingTranslation`, `CloseParameters`, `HANegativeTranslation` | Actual LJ derivations, axiom replacement, parameter closure, full PA-to-Heyting negative translation |
| `NegativeCertificates` | Certificate and existential consequences, including R01–R03, for genuinely translated arithmetic matrices |
| `ConsistencySwitch`, `FiniteCover` | Actual PA consistency-switch schema and finite rectangle-cover equivalence; remaining computational premises are explicit |
| `FiniteSearch`, `LocalCorrectness` | Concrete SAT, self-reduction, verification, candidate combination, local bounded-run tests |
| `ClockedSearch` | Transition semantics, halting stages, numerical slowdown bridge, operational register countdown |
| `FiniteDiagonal`, `FiniteAutomata`, `PrimitiveDiagonal`, `ExponentialDomination` | Finite binary language, executable automata, PR membership and code compilation, explicit domination witness and numerical fast-run bridge |
| `OracleTrigger`, `FiniteOracleStages`, `OracleLimit` | Bounded trigger/prefix argument, executable finite-stage adversary, bounded stabilization and guarded limit auxiliaries |
| `FiniteTesting`, `CounterexampleSearch` | Actual halting reduction and compiler, least-failure search, finite-bound/correctness-decidability equivalence; polynomial clock compilation remains separate |
| `ObjectLogic`, `Certificates`, `Challenge` | Original logical operations, explicitly conditional interfaces, and challenge examples |
| `SingletonAutomata` | Complete actual-code PA recognizer existence/noncertification, internal table evaluator and singleton compiler, translated Heyting separation |
| `LJPropositional`, `TranslationErasure` | Actual Heyting decidability and negative-translation erasure for universal/quantifier-free syntax; unwrapped certificate and stability characterizations |
| `BinaryMachine`, `FiniteTableMachine`, `CodedTableMachine` | Coded PR real-step evaluator; actual finite-control TM0 membership and linear transition count |
| `ClockedDiagonal`, `CodedClockedFamily`, `ClockedOracle` | Explicit-clock finite support, instantiated numerical candidates, and finite-stage timeout/transcript protection |
| `EffectiveWitnessSearch` | Actual PA proof checking, partial-recursive certificate search, exact domain characterizations, conditional totalization |
| `EqualityTransport`, `OpenInduction`, `BoundedErasure`, `BoundedDecidability`, `BoundedTranslation` | Actual equality transport, induction, bounded decidability and translation erasure for nested bounded NNF syntax and its universal prefix |
| `BoundedWitnessSearch` | Actual PA proof-code search domains extended to the supported bounded syntax |
| `LanguageTransport`, `ArithmeticCoding`, `PatternLanguage` | Actual PA language transport, nonstandard-uniform packing/test-word graphs, and coded-pattern prefix correctness |
| `SquareCompiler`, `SquareClockedFamily` | Choice-free PR numeric solver and exact linear real-step runtime |
| `OracleFuel`, `FreshBlock` | Fueled oracle unrolling, query bound, explicit PR resources and full-block defeat |
| `AnnotatedLJChecker`, `AnnotatedHeytingChecker` | Typed finite proof checker, axiom tags, actual soundness and accepted-search termination |
| `WordNormalization`, `WordCertificates`, `ArithmeticInput` | Internal binary-word normalization, guarded/all-input certificate equivalence and exact HFS-to-tape encoding conversion |
| `FiniteComprehension`, `DiagonalReduction`, `ComprehensionReduction`, `ArithmeticApplication` | Actual full-PA truth-vector existence and reduced computational switch premises |
| `ArithmeticMachine`, `ArithmeticExecution`, `ArithmeticPower`, `ArithmeticEvaluator`, `ArithmeticCorrespondence` | Existing-code instruction lookup, actual model-level steps/iteration and clocks, total evaluator graph, PA output exclusivity and exact external correspondence |
| `NumericIntuitionisticSyntax`, `NumericAnnotatedChecker` | PR scoped formula codec; full numerical certificate parser, soundness and guarded-search totality; computability completed by the modules below |
| `NumericCheckerComputability`, `NumericTermOperations` | All-raw PR header/mode and parser domain; exact numerical multiset comparison and scope-aware term rewriting/substitution |
| `OracleCircuit`, `OracleCircuitFresh`, `OracleTapeMachine`, `OracleTapePrimitive`, `OracleFiniteInterpreter` | Concrete circuit size/semantics, charged query tape, numerical transcripts and bounded interpretation jointly PR in finite insertions |
| `ArithmeticSquareArithmetic`, `ArithmeticSquareRows`, `ArithmeticSquareCorrespondence` | Internal backward table construction, present-instruction lookup, and exact standard compiler boundary |
| `ArithmeticTapeWords`, `ArithmeticSquareResidual`, `ArithmeticRunLaws`, `ArithmeticSquareExecution` | Internal suffix laws and execution; actual PA uniform tables and consistency-only ordinary switch |
| `ArithmeticTapeValidity` | Actual PA tape-symbol validity for all initialized programs and arbitrary model fuel, without label-range restrictions |
| `ArithmeticSquareConsequences` | Concrete translated Heyting double-negation/nonexistence/nonstability, plus faithful-reading existential nonprovability |
| `OracleFiniteSchedule` | Full two-component PR stage loop, prefix/support bounds and robust defeat for specified clocks |
| `ArithmeticFaithfulStability`, `ArithmeticCertificateNormalForm` | Old faithful nonstability; same-candidate literal Π₁ certificate, exact erasure grammar and faithful consequences |
| `WitnessBoundedTrigger`, `WitnessBoundedSwitch` | PR bounded-witness stage, uniform PA trigger contracts, separate PR language and complete PA switch |
| `NumericFormulaOperations`, `NumericFormulaDescriptors`, `NumericFormulaTemplates`, `NumericFormulaAxioms` | PR binder rewriting, descriptor validation, literal translations and exact induction/goal expansion |
| `NumericRuleReconstruction`, `NumericValidation` | All-raw exact reconstruction of all rules and PR original whole-validator theorem |
| `NumericSearchTarget`, `NumericSearchTotalizer` | Exact computable mode-specific quotation and total computable original guarded search with actual PA proof codes |
| `BoundedAcceptance`, `OracleCircuitBounds`, `BinaryTapeResources` | Concrete PR oracle baseline, general circuit size/query bounds, actual target tape span and unary scanner transition count |
| `RawProgramDiagonal` | Concrete first-fast-run PR family, external all-clock defeat, finite support and actual linear-time solver existence |
| `SquareShell`, `SelectedListDecoder` | Square-pair inverse by iteration; exact optional decoding/dispatch and numerical work bounds |
| `BinaryUnaryRecord`, `BinaryUnaryCompare`, `BinaryUnaryIncrement`, `BinaryUnaryClear` | Counted compact-record scans, restoring comparator, increments and clears |
| `BinaryTableAssembly`, `BinarySquareShell`, `BinaryUnpairDriver`, `BinaryUnaryUnpair` | Counted global continuations, concrete square-shell successor and cubic-time physical unary unpairing |
| `PromotionSelectorCandidate`, `BinaryUnaryPromotion`, `BinaryPreparedPredecessor`, `BinaryEmptyPortAssembly` | Supplied concrete tables, exact promotion/predecessor execution and internal empty-exit patching |
| `SelectorCost`, `BinarySelectorDriver`, `BinarySelectorRestoration`, `BinarySelectorDecodeBlocks`, `BinaryOptionalSelector` | One literal 265-state physical optional selector, exact recurrence and polynomial runtime |
| `BinarySelectorIndexReset`, `BinaryOpcodeClassifier`, `DecoderResources` | Counted index reset with adjusted capacity, seven-way opcode classification and reachable decoder resource bounds |
| `SelectedDispatchCandidate`, `BinaryCopyAcross`, `BinaryDispatchBridges` | Supplied 2,610-state table, counted saved-program copier and direct physical bridges |
| `BinaryFinitePortAssembly`, `DispatchTableFacts`, `DispatchTableMetadata`, `DispatchClassifierPorts` | Multiple-empty-port transport, exact named-block layout and relocated/empty exits |
| `DispatchResult`, `DispatchResources`, `DispatchSemantics`, `DispatchCost`, `DispatchCostBounds` | Exact numerical result, reserve bounds, original-machine correspondence and quartic branch bound |
| `BinarySelectedDispatchLayout`, `BinarySelectedDispatchBlocks`, `BinarySelectedDispatchStages`, `BinarySelectedDispatchExits`, `BinarySelectedDispatch` | Complete physical dispatcher, fixed footprint, exact runtime and TM0/code bridges |
| `MovingPacketCandidate`, `MovingPacketTableFacts`, `MovingPacketTableMetadata`, `MovingPacketBlocks`, `MovingPacketReferences`, `MovingPacketCopyNodes` | Supplied 2,917-state table, valid references and exact global rows |
| `BinaryMovingPacketFuelCore`, `BinaryMovingPacketFuel`, `BinaryMovingPacketRotationCore`, `BinaryMovingPacketRotationTables`, `BinaryMovingPacketCopy`, `BinaryMovingPacketLeft`, `BinaryMovingPacketRight` | Counted scans/counter excursions, four-step copies, and both exact packet rotations |
| `MovingPacketLayout`, `MovingPacketDispatch`, `MovingPacketTerminal`, `MovingPacketCalls`, `MovingPacketWrites`, `MovingPacketActions` | Literal prepared representation and all concrete action interfaces |
| `MovingPacketSemantics`, `MovingPacketCost`, `MovingPacketCycle`, `MovingPacketIteration`, `MovingPacketSimulator` | Complete bounded-output proof, charged budget, numerical-code/TM0 correspondence and intermediate arena bound |
| `ExternalInitializerCandidate`, `ExternalInitializerTableFacts`, `ExternalInitializerTableMetadata`, `ExternalInitializerBlocks` | Unchanged supplied 484-state initializer and 3,402-state baseline, exact global rows and references |
| `BinaryTapeCongruence`, `BinaryExternalCrossCore`, `BinaryExternalInsertCore`, `BinaryExternalHelpers` | Exact-count physical tape transport, field scans and word shifting |
| `BinaryExternalParserLoop`, `BinaryExternalParserPrefix`, `BinaryExternalParser`, `ExternalParserCases`, `ExternalParserBounds`, `BinaryExternalRejection`, `BinaryExternalMalformedPaths`, `BinaryExternalMalformed` | Exact valid parsing and exhaustive physically false malformed-input rejection within the quadratic clock |
| `BinaryExternalCalls`, `BinaryExternalSourceLoop`, `BinaryExternalAllocation`, `BinaryExternalPacket`, `BinaryExternalAllocatedPacket` | Charged subroutine calls, preserved source copying, actual reserve and fuel construction |
| `ExternalRotationCopyNodes`, `BinaryExternalRotationCopy`, `BinaryExternalRotationTables`, `BinaryExternalRotationLeft`, `BinaryExternalRotationRight` | Actual rotation instantiation inside the new containing table |
| `BinaryExternalPlacementLoop`, `BinaryExternalWipe`, `BinaryExternalPlacement`, `BinaryExternalInitialization` | Counted packet placement and physical scratch erasure; original complete initializer contract |
| `BinaryBooleanize`, `ExternalInitializerBounds`, `BinaryExternalBaselineTable`, `BinaryExternalBaselineAssembly`, `BinaryExternalBaseline`, `BinaryExternalDecider` | Charged terminal-output compiler, literal assembled table, full ordinary-input baseline clock and TM0 physical output |
| `FramedCallCandidate`, `FramedCallTableFacts`, `FramedCallLayout` | Supplied paired-cell compiler, exact row count/lookups, and literal guarded layouts |
| `BinaryFramedCallSteps`, `BinaryFramedSimulation`, `BinaryFramedWeighted`, `BinaryFramedCounts` | Actual 3/5/1-transition simulation, conserved guards/width and exact source operation counts |
| `BinaryFramedEntry`, `BinaryFramedCleanup`, `BinaryFramedReturn`, `BinaryFramedCall`, `BinaryFramedExact` | Charged guard traversal, full scratch erasure, original return contract, exact weighted count and TM0 bridge |
| `BinaryUnionRelocation`, `BinaryUnionBounds`, `BinaryUnionDecider`, `BinaryFramedUnion` | Correct terminal relocation, fixed reserved-table union decider and concrete returning calls/common guard |
| `OneQueryCandidate`, `OneQueryNames`, `OneQueryTableFacts`, `OracleOneQueryRows` | Supplied oracle query constructor with proved generated names and actual table lookup |
| `OracleOneQueryCore`, `OracleOneQueryScans`, `OracleOneQueryLoops`, `OracleOneQueryFinish`, `OracleOneQueryEmit`, `OracleOneQueryStages`, `OracleOneQueryConstruction`, `OracleOneQuery` | Actual charged query preparation, exact affine cost, arbitrary-oracle answer and singleton transcript |
| `OracleOneQueryReduction`, `OracleOneQueryApplication` | Concrete linear-clock reduction retaining only the actual exponential-time ordinary SAT solver premise |
| `IndexedBoolReader*`, `BinaryFramedCapacity` | Literal 53-state restoring physical Boolean-field reader (`8*(I+2)²`), all-prefix signed confinement, and fixed-capacity guarded-call cleanup |
| `HFSWordTable`, `ArithmeticOracleCore`, `ExistentialClockErasure` | Choice-free HFS word tables, `#[]`-axiom `wordRank`/`wordUnrank`, uniform `𝗜𝚺₁`/`Peano` oracle-machine trace transport, and `∃ c k` `PrenexBounded` double-negation erasure |
| `CircuitClosureOracle`, `CircuitClosureCollapse`, `ArithmeticCircuitClosure`, `ArithmeticOracleSchedule`, `OracleRawProgramLimit`, `OracleCounterexample` | Primitive-recursive circuit-closure baseline `bstar`, external and uniform `Peano` 1-query collapse, specified-clock and all-clock `OracleLimit` switches, and the same-oracle relativized `Q1`–`Q4` counterexample |
| `OracleComplexityClasses`, `OracleCircuitVerifier`, `OraclePhysicalTransducer` | Physical `InPA`/`InNPA`, `LocalValid` topological gate-witness checking, `inNPA_satBool`, 2-tape Cook–Levin oracle tableau transducer, and unconditional non-existence of a uniform collapsing oracle solver |
| `BinaryBlock`, `RegisterMachineBlock`, `MinskyPartrec`, `ArithmeticRegisterExecution`, `SlowProgram`, `SATPerturbation` | Relocatable `BinaryMachine`/register compilers, `Partrec` halting and SAT perturbation bridges, uniform `Peano` register execution, and a concrete named program with a PA-provable existential polynomial bound but no PA-provable numerical clock |
| `ReifiedPartrec`, `ComputablePeanoProof`, `PrimitiveProofPredicate`, `ConstructivePrenex`, `ComputableTableCompiler`, `RawProgramSwitchSyntax`, `NumericValidatorCode`, `ExtractorNumeral` | `#[]`-axiom `PrimrecAST` LK2 `Peano` proof checker and uniform `Peano` equivalence, choice-free prenex normalizer, symbolic `normalizedCertificateCode`, `validRawCode`, `extractorCode`, choice-free arbitrary-width table compiler, and witness-stage raw switch |
| `HeytingKleeneSlash`, `NumericHeytingTranslation`, `KreiselNCI` | Constructive `Heyting` numerical existence/disjunction and `OpenHeyting` equivalence, `Primrec₂ validHeytingProof` + `Partrec` proof maps, and operational `Code` Kreisel `NCI` controller |
| `SATCertificate`, `SATQuestions`, `SATCandidateCombiner`, `SATUniversalSearch` | Monotone `satWord`, `PrenexBounded` `satCert`, stability characterizations, Cook–Levin reduction, neutral open `OrdinaryQ1`–`OrdinaryQ4` bridges, `Peano` finite-cover combiner, and counted universal witness/timeout search |
| `AbstractBehavioralSwitch`, `SelfReduciblePSPACE`, `Pi2AdviceVsSigma2Uniform`, `TFNPUniversalQ4`, `UnextractableInvariants` | Parametric `SpecQ1`–`Q4` & modular `O08`, choice-free Prover–Skeptic `TQBF` referee & `O09_PSPACE`, Friedman 1978 $A$-translation $\Pi_2^0$-conservativity & $\Pi_2^0$ vs $\Sigma_2^0$ advice phase transition, unconditional `PA ⊢ TFNP_Q4` & switched `PPP^O` `Q4 ∧ ¬Q1–Q3` separation, and `M_inv` $k$-induction depth unextractability |
| `UniformSATRefuter`, `WindowCollapseAndMetaComplexity` | Bellman local defect projection, refutation of 1-query self-defeat (`A1.1`), Gutfreund–Shaltiel–Ta-Shma 3-query refuter (`A1.2`), lacunary obstruction (`A2.T`), `patchProgram` window collapse (`A3.F`/`A4`), `O(k log |y|)` Levin `Kt` (`A5`), and `NP`/`coNP` `Kt` polarity (`A6`) |
| `ConstructiveKarpLipton`, `KannanTheorem`, `EasyWitnessWilliamsBridge` | Choice-free Shannon hard slices & witness-circuit Karp–Lipton (`B1`), choice-free a.e. $\Sigma_3$ & **100% choice-free/LEM-free single-language constructive Kannan** (`B2.T`–`B4.C`), Kabanets/IKW easy-witness collapse (`B4.E`), Williams `CAPP` circuit-lower-bound bridge (`B5`), and Tseitin $n + G$ frontier (`B6`) |
| `BinaryCrossingLowerBound`, `WhiteBoxTableauDiagonal`, `SATTimeSpaceTradeoff` | Physical 1-tape crossing cut-and-paste, $\Omega(n^2)$ `blockEqWord`, and unconditional $\Omega(N^{3/2})$ / non-$O(n \log n)$ / non-linear `satWord` (`C1`), unary entropy cap & $D \cdot k \ge 1$ blowup barrier (`C2.T`–`C3`), matching $\Theta(T^4)$ unary tableaux (`C4`), $\sqrt{T \cdot S}$ waypoint compression (`C5`), and $c^2 < 2, c^3 < 2$ indirect diagonalization + `barrierModel` (`C6`) |
| `OptimalProofSystems`, `CoNPQuestionsAndKPT`, `NaturalProofsBarrier`, `GrandBarrierSynthesis` | Cook–Reckhow & Krajíček–Pudlák optimal proof systems $\implies$ `CoNP_Q4`, black-box combiner spoofing, & `Peano`-certified enumerator (`D1`), `coNP` `Q1`–`Q4` & `#[]`-axiom bounded student–teacher `KPT` (`D2`–`D3`), choice-free Razborov–Rudich barrier, anti-largeness evasion, & `Peano`-unprovable switched lower bounds (`D4`–`D6`), and Level-7 `[propext, Quot.sound]` constructive core, `7`-way `¬InP satWord` equivalence, & 4-barrier synthesis |
| `WilliamsPolynomialMethod`, `SymmetricAlternationKannan`, `AC0ParityLowerBound`, `PigeonholeTreeResolution` | Phase-2 Level-8 chokepoint frontier: choice-free Fast $\mathbb{F}_2$ Zeta/Möbius transform ($n \cdot 2^{n-1}$ XORs) + split-variable Williams `NEXP` bridge & degree-`n` `AND_n` barrier (`E8`), unconditional `S_2^p ⊈ SIZE(n^k)` + `S_2^p / 1` constructive single-language threshold (`F8`), choice-free arbitrary-depth Razborov–Smolensky `PARITY ∉ AC^0[3]` & Razborov–Rudich naturalization contrast (`G8`), and choice-free Pudlák–Impagliazzo $2^n$ `PHP` Tree-Resolution/DPLL lower bound + unconditional $o(N^{3/2})$ Bellman `hasLocalDefect` lower bounds (`H8`) |
| `WilliamsACC0Bridge`, `ObliviousSymmetricKannan`, `ThresholdAndNaturalProofsFrontier`, `DAGResolutionWidthSize` | Phase-2 Level-9 chokepoint frontier: `1,300/1,300` choice-free `fastZetaNat`, Toda/Beigel–Tarui `SYM⁺` degree-1 break of `E8c`, Williams `SYM⁺` `NEXP` bridge, & pure-`Int` Minsky–Papert `parity_ptf_requires_degree_n` (`E9`); oblivious `O_2^p ⊆ S_2^p ∩ P/poly` Chakaravarthy–Roy Karp–Lipton collapse, zero-`LEM` finite-window dichotomy, `O_2^p` `P/poly` ceiling, & `AMSelfCheckSpec → MA/1` hook (`F9`); choice-free `PARITY ∈ TC^0 \ AC^0[3]`, pure-`Int` Lindsey discrepancy `IP_2 ∉ MAJ ∘ LTF` vs linear depth-3 `TC^0`, & exact second-moment `LargeDensity` depth-3 Razborov–Rudich frontier (`G9`); and choice-free Ben-Sasson–Wigderson DAG Resolution width-to-size, 4D-grid Tseitin $2^{\Omega(\sqrt{N})}$ `CookReckhow` lower bound, linear $O(N)$ `ParityExtendedRes` separation, & constructive `KPT` `D3` fixed-budget defeat (`H9`) |
| `WilliamsTC0AndNonUniformBarrier`, `SanthanamMA1LowerBound`, `Depth3TC0AndPRFFrontier`, `BoundedDepthFregeAndInterpolation` | Phase-2 Level-10 chokepoint frontier: `1,439/1,439` choice-free multi-layer `ACC^0[m] → SYM⁺ → NEXP` (+ `O(1)` advice), `CAPP` faster-than-brute-force batching, `NEXP vs NP` witness barrier, & `TC^0` `(2W+1)^s` batch-eval state-space barrier (`E10`); constructive `GF(2^q)` Schwartz–Zippel + Shamir `IP = PSPACE` self-checker, Santhanam (`2007`) `MA / 1 ⊄ SIZE(n^k)` + zero-`LEM` window dichotomy, `MA/0` regime-spoofing obstruction, & choice-free `PRG → NP/1 ⊄ SIZE(n^k)` + `advice_elimination_iff_regime_decidable` (`F10`); keyed `Depth-3 TC^0 ⊄ Depth-2 PolyWeight TC^0`, sharp depth-3 `TC^0` Razborov–Rudich barrier, & dual constructive evasions (`firstHardDepth3TC0Prop` `uniformHits = 1` + syntactic non-extensionality) (`G10`); and `1,270/1,270` choice-free Krajíček–Pudlák DAG Resolution Feasible & Monotone Interpolation, sound Cutting Planes + `≤ 3(n+1)^3` `PHP` refutation exponentially separating `CP` from `TreeRes`, & Bonet–Pitassi–Raz cryptographic `Frege` interpolation barrier (`H10`) |
| `ChokepointFrontierSynthesis`, `HeytingRefutationLattice`, `UltimateKarpLiptonOM`, `ParallelKtAndWeakProofBarrier` | Phase-2 Level-11 synthesis (`22` choice-free separations & full advice/alternation descent ladder) + Phase-3 Level-12 frontiers: Heyting algebra of `TFNP` search/refutation ideals (`x ∧ ¬x = ⊥ → FP`, `LEM`/`Peirce` failure), input-oblivious `OM` lattice & ultimate Karp–Lipton collapse, and parallel $KP^t$ ↔ natural proofs, semantic pseudo-reductions, & unprovable `EF` ↔ succinct arguments |
| `ProbabilisticBoundedArithmeticAPX1`, `ExtendedFregeTFNPWitnessing`, `NearMaxCircuitAndLinearBounds`, `RangeAvoidanceAndNktAsymmetry` | Phase-3 Level-13 frontiers: choice-free `dWPHP →` approximate counting & relativized `APX_1 ⊬ rwPHP` query separation (`I13`); concrete Extended Frege `EF`, `⟨EF, R⟩` bidirectional `∀Σ_1^b` `TFNP` witnessing, Prover–Adversary lifting, `CanonPair`, & constructive $\mathbb{F}_2$ Gaussian Weak Rank Principle (`J13`); clocked `InBM_ExpPrMA_Advice1` near-maximum $2^n/(c \cdot n)$ circuit bounds & choice-free $B_2$/$U_2$ gate elimination (`K13`); and Korten Range Avoidance (`universalTTGen`), Savitch waypoint plasticity, `DetProg` `nKt` asymmetry, & top-down `AC^0` Parity (`L13`) |
| `BitLengthTFNPBridge`, `AvoidAndIntuitionisticBounds`, `ConcreteBoundedArithSNARG`, `PV1BoundedArithmetic`, `ExplicitDisperserLinearBounds`, `EFTFNPCanonicalPairCore`, `EFTFNPCanonicalPairReflection`, `EFTFNPCanonicalPairSplit`, `EFTFNPCanonicalPair` | Level-14 fidelity & frontier expansions: genuine binary bit-length `c * (bitLen x + 2)^k` `BitLengthTFNP_Q4` & 2-query `PPP^O` separation; Korten `AVOID` ↔ `E`/`E^{NP}` hard truth tables, `dWPHP → AVOID`, & intuitionistic circuit-bound refuter extraction (`TR24-083`); concrete `peanoEFTheory`/`peanoBoundedEFTheory`/`isigma1EFTheory` SNARG equivalences & Krajíček `DD_EF` + `efReflectionKPTController`; choice-free `1,504/1,504` Cook `PV₁` / Cobham `lrn` + `PIND` sequent calculus & strict `PV₁(α)`/`APX₁(α) ⊊ APC₁(α)` `rwPHP` separation; assumption-free `InP` `B_2` (`2n-3`) / `U_2` (`3n-5`) linear lower bounds + constructive `𝔽₂` affine dispersers; and unconditional concrete canonical disjoint NP-pair `concreteEFTFNPCanonPair` for `⟨EF, R⟩`, assumption-free feasible-interpolation equivalence, and choice-free multi-round query-bounded Prover–Adversary lower bounds beyond `PHP` |
| `HeytingFPBinaryBridgeCore`, `HeytingFPBinaryBridge`, `UniversalMachineNKt`, `AC02FregeWRPBarrierCore`, `AC02FregeResXorSim`, `AC02FregeWRPBarrier`, `TreeEvalCatalyticSpace` | Level-14 binary-machine & proof-complexity frontiers (`7` modules): bidirectional `corePolyTimeFn_iff_bmPolyTimeFn` (`WordExpr ↔ BinaryMachine FP`) without `OracleRAM`; universal prefix-free `BinaryMachine` `bmKt`/`bmNKt`, compiled `satAssignVerifierBM`, & `TR26-290` unique-witness SoI asymmetry; depth-`6` `AC⁰[2]`-Frege `p`-simulation of `Res(⊕)`, `gridTseitin` `O(m^12)` vs `2^Ω(m^2)` `DAGRes` separation, `wrpFixedBCNF`, `parity_switching_breakdown`, & choice-free `F2PCProof`; and Cook–Mertz reversible Lagrange-interpolation catalytic `TreeEval` compiler (`compileCatRoot_computesAndRestores`, `catalytic_beats_pebble_bits`) |
| `UniformOMCollapseCore`, `UniformOMLattice`, `UniformOMCollapse`, `TextbookHAEquivalence`, `MonotoneKWAndRazborovBarrier` | Level-14/15 uniform clocked, Heyting, & monotone lower-bound frontiers (`5` modules): uniform clocked `BinaryMachine` Hirsch–Volkovich lattice, `uniform_bm_ultimate_karp_lipton_collapse_to_OM`, & Adleman `P/poly` ceiling (`UniformOMCollapse*`); native intuitionistic `TextbookHA` atop `Foundation` `LJ`/`PeanoMinus` ↔ `OpenHeyting` ↔ `StandardRoot.Heyting` + Friedman $A$-translation + Kleene slash (`TextbookHAEquivalence`); and Erdős–Rado Sunflower, Razborov/Alon–Boppana $2^{\Omega(n^{1/8})}$ monotone `CLIQUE` lower bound, choice-free Karchmer–Wigderson depth equivalence, & `DAGRes` `cliqueColoringSplitCNF` separation (`MonotoneKWAndRazborovBarrier`) |
| `UniformEPrMANearMaxVM`, `UniformEPrMANearMaxCore`, `UniformEPrMANearMaxShamir`, `UniformEPrMANearMaxCheck`, `UniformEPrMANearMaxKannan`, `UniformEPrMANearMaxSynth`, `UniformEPrMANearMaxBounds`, `BinarySATCodecCore`, `BinarySATCodecForward`, `BinarySATCodecReverse`, `BinarySATCodecBridge`, `PhysicalTMPrimitives`, `PhysicalTMWordVM`, `PhysicalTMWordLib`, `PhysicalTMTwoBitTape`, `PhysicalTMUniversalSim`, `PhysicalTMUniversalLevin`, `PhysicalTMPPPVerifier`, `PhysicalTMArithmetizedTFNP`, `ClockedAlternationCore`, `ClockedAlternationHierarchy`, `ClockedAlternationEvaluators`, `ClockedAlternationPureTables`, `ClockedAlternationCookLevin`, `ClockedAlternationCookLevinCompiler`, `ClockedAlternationSelfReduce`, `ClockedAlternationSigma3`, `ClockedAlternationKannan`, `WilliamsBinaryInstantiationCore`, `WilliamsBinaryInstantiationMacros`, `WilliamsBinaryInstantiationDiag`, `WilliamsBinaryInstantiationHierarchy`, `WilliamsBinaryInstantiation`, `ClockedGSTRefuterCore`, `ClockedGSTTableauEmitter`, `ClockedGSTListRefuter`, `ClockedGSTRefuter` | Level-14 uniform `E^{prMA}` / `MA/1` / exponential-hierarchy near-max lower-bound suite (`7` modules); binary-indexed `satWordBin` ↔ unary-indexed `satWord` equivalence & crossing bounds (`4` modules); physical two-tape `OracleTapeMachine` arithmetized `Peano`/`Heyting` `TMBitLengthTFNP_Q1..Q4` & switched `PPP^O` separation (`8` modules); uniform clocked `BinaryMachine` alternation (`InBM_*`) for `Σ₃^p`, `O₂^p`, `S₂^p`, `Σ₂^p`, constructive single-language Kannan, & Santhanam `MA/1` (`9` modules); zero-assumption-field physical `BinaryMachine` Williams instantiation `binaryMachineWilliamsSystem` & conditional `InBM_NEXP L ∧ ¬ InMultiLayerACC0 L` bridge under `AdmitsSymPlusBatchSAT` (`5` modules); and polynomial-time clocked `BinaryMachine` Gutfreund–Shaltiel–Ta-Shma single-formula refuter & upgraded `¬InP satWord` equivalence (`4` modules) |
| `HardnessVsRandomnessNW`, `BussS12WitnessingCore`, `BussS12Witnessing`, `AlgebrizationBarrier`, `ImpagliazzoHardcoreCore`, `YaoXORAndImpagliazzoHardcore`, `S12FreeCutEliminationCore`, `S12FreeCutElimination`, `KPTStudentTeacherCore`, `T12PLSCore`, `KPTStudentTeacherAndT12PLS`, `ParisWilkieAC0FregeCore`, `ParisWilkieAC0FregeIndependence`, `BoundedArithmeticCollapseCore`, `BoundedArithmeticCollapseWitnessing`, `BoundedArithmeticCollapseKPT`, `BoundedArithmeticCollapseTheorem`, `RelativizedBoundedArithmeticCore`, `RelativizedBoundedArithmeticWitnessing`, `RelativizedBoundedArithmeticKPT`, `RelativizedBoundedArithmeticSeparations`, `AC0FregePHPSwitchingCore`, `AC0FregePHPKEval`, `AC0FregePHPLowerBound`, `MachineAlgebrizationCore`, `MachineAlgebrizationBarrier`, `BussFregePHPCountingCore`, `BussFregePHPPolyProof`, `ProofComplexityGeneratorsCore`, `ProofComplexityGenerators`, `EFReflectionPrincipleCore`, `EFReflectionPrinciple`, `ExtendedAndSubstitutionFregeCore`, `ExtendedAndSubstitutionFregeBasis`, `ExtendedAndSubstitutionFregeSFToEF`, `ExtendedAndSubstitutionFregeEquiv`, `SecondOrderPSpaceExpArithCore`, `SecondOrderPSpaceExpArithDefinability`, `SecondOrderPSpaceExpArith`, `QuantifiedFregeGCore`, `QuantifiedFregeG0AndG1Star`, `QuantifiedFregeGEquiv`, `PV1ToExtendedFregeCore`, `PV1ToExtendedFregeAxioms`, `PV1ToExtendedFregeVectorAlgebra`, `PV1ToExtendedFregeCongruence`, `PV1ToExtendedFregeEqAxioms`, `PV1ToExtendedFregeTranslation`, `SecondOrderBoundedArithCore`, `SecondOrderBoundedArithCalculi`, `SecondOrderBoundedArithInclusions`, `SecondOrderBoundedArithCarrySave`, `SecondOrderBoundedArithCounting`, `SecondOrderBoundedArithWitnessing`, `SecondOrderBoundedArithWitnessingV1`, `SecondOrderBoundedArithHierarchy`, `ProofAutomatabilityCore`, `EFAutomatabilityBarrier`, `DAGResolutionWordCore`, `DAGResolutionVerifier`, `RRefReflectionCore`, `RRefWidthLowerBound`, `RRefExponentialLowerBound`, `BinarySATToCanonicalCNF`, `ResolutionAutomatabilityHardness` | Level-15 derandomization, bounded-arithmetic & barrier frontiers (`65` modules): Nisan–Wigderson designs & `prBPP`/AVOID (`HardnessVsRandomnessNW`); Buss `S¹₂`/`IS¹₂` `Σᵇ₁` witnessing & conservativity (`BussS12Witnessing*`); polynomial-tower `AlgebrizationBarrier` & machine-grounded `MachineAlgebrization*` (`NP^O ⊄ P^Õ/poly`, `coNP^O ⊄ P^Õ/poly`, clocked `Sumcheck`); constructive Impagliazzo Hardcore, Yao XOR, & Goldreich–Levin (`ImpagliazzoHardcoreCore`, `YaoXORAndImpagliazzoHardcore`); unrestricted Gentzen–Buss free-cut elimination + Parikh's Bounding Theorem (`S12FreeCutElimination*`); `PV₁` `KPT` witnessing + `T¹₂` ↔ `PLS` (`KPTStudentTeacher*`, `T12PLSCore`); Paris–Wilkie `V⁰` → `AC⁰`-Frege & `V⁰ ⊊ V⁰[2]` (`ParisWilkieAC0Frege*`); `T¹₂ ⊆ S²₂` & KPT collapse (`BoundedArithmeticCollapse*`); relativized `V⁰(α) ⊊ PV₁(α) ⊊ S¹₂(α) ⊊ T¹₂(α)` & `S¹₂(α) ⊬ {PHP, WPHP, EndOfLine}` (`RelativizedBoundedArithmetic*`); exponential `AC⁰`-Frege `PHP_n` lower bound & `V⁰ ⊬ PHP` (`AC0FregePHP*`); Buss polynomial-size Frege `PHP_n` refutation & `AC⁰`-Frege `⊊_p` Frege (`BussFregePHP*`); proof complexity generators `τ(g)` / `gameCNF` / `dWPHP` (`ProofComplexityGenerators*`); Cook / Krajíček–Pudlák propositional reflection `RFN(P)`, `O((n+m+2)^3)` `EF` self-reflection, & `EF` `p`-optimality `↔` `RFN` (`EFReflectionPrinciple*`); Cook–Reckhow Frege rule-set/basis invariance, `EF ≡_p SF₀₁ ≡_p SF` (Dowd / Krajíček–Pudlák), & Circuit Frege `EF ≡_p CF` (`ExtendedAndSubstitutionFrege*`); Buss second-order bounded arithmetic `V¹ ⊆ U¹₂ ⊆ V¹₂` (`P`/`PSPACE`/`EXP`), `TQBF` & Savitch definability, `U¹₂ → G` translation, & `V¹=U¹₂ ⇒ P=PSPACE` / `U¹₂=V¹₂ ⇒ PSPACE=EXP` (`SecondOrderPSpaceExpArith*`); and Krajíček–Pudlák quantified propositional calculi `G`/`G_i`/`G_i^*`, `G_0 ≡_p Frege`, `G_1^* ≡_p EF`, & propositional `Σ^q_1-PIND` / binary-doubling `IND` compilers (`QuantifiedFregeG*`); and Cook (1975) `PV₁ → EF` polynomial propositional translation (`translateSeq_tautology_iff`, `pv1_proof_translates_to_poly_ef`, `ef_superpoly_lower_bound_implies_pv1_unprovable`, `PV1ToExtendedFrege*`); and Cook–Nguyen (2010) second-order bounded reverse mathematics `V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹` ↔ `AC⁰ ⊊ TC⁰ ⊆ NC¹ ⊆ P`, carry-save `BFV` adder `VTC⁰ ⊆ VNC¹`, `VTC⁰` `PARITY`/`MAJ`/`PHP_n` proofs, constructive `Σ^B_1` witnessing, & collapse corollaries (`SecondOrderBoundedArith*`); and Krajíček–Pudlák (1998) / Atserias–Müller (2020) `EF` weak-automatability barriers & unconditional polynomial-time `Ref(F, s)` `NP`-hardness of automating `DAGRes` (`dagResVerifier`, `rref_unsat_size_lower_bound`, `automating_resolution_is_np_hard`, `ProofAutomatability*`/`RRef*`/`ResolutionAutomatabilityHardness`) |
| `TFNPSubclassesCore`, `TFNPBoundedArithLattice`, `APC1ApproxCountingCore`, `APC1RandomizedComplexity`, `RazborovUnprovabilityCore`, `RazborovUnprovabilityBarrier`, `PudlakRealMonotoneCore`, `PudlakCuttingPlanesLowerBound`, `KrajicekRandomForcingCore`, `KrajicekRandomForcingModels`, `ModularBoundedArithCore`, `ModularBoundedArithSeparations`, `CookUrquhartPVOmegaCore`, `CookUrquhartIPVOmegaRealizability`, `WilkieParisExpIndependence`, `PudlakFinitisticConsistencyBounds`, `BoundedArithHierarchyCore`, `BoundedArithHierarchyWitnessing`, `BoundedArithHierarchyPLSWitnessing`, `BoundedArithHierarchyConservativity`, `AlgebraicNaturalProofsCore`, `AlgebraicNaturalProofsBarrier`, `FregeTreeAndDepthCore`, `SpiraFormulaBalancing`, `FregeTreeAndLogDepthEquiv`, `PichSanthanamUnprovCore`, `PichSanthanamMetaComplexity`, `BellantoniCookSafeRecCore`, `BellantoniCookFPCharacterization`, `MonotoneAlgebraicCore`, `JerrumSnirMonotoneSeparations`, `IdealProofSystemCore`, `IdealProofSystemSimulations`, `IdealProofSystemAndValiant`, `SheraliAdamsCore`, `SheraliAdamsPHPLowerBound`, `HerbrandAndCutFreeLKCore`, `StatmanOrevkovNonelementarySpeedup`, `ChvatalGomoryRankCore`, `ChvatalGomoryRankBounds`, `MullerPichProvableLBCore`, `MullerPichBoundedArithPhaseTransition`, `QBFProofComplexityCore`, `QBFStrategyLowerBounds`, `QBFStrategyAndSeparations`, `TC0FregeCore`, `TC0FregeParitySim`, `TC0FregeSimulations`, `BussPudlakLiarGameCore`, `BussPudlakGameToFrege`, `BussPudlakFregeGameEquiv`, `RegularResAndROBP`, `OrderingPrincipleSeparation`, `RegularVsDAGResolution`, `SoftLinearLogicCore`, `SoftLinearLogicNorm`, `SoftLinearLogicComplete`, `SoftLinearLogicTokens`, `SoftLinearLogicSound`, `SoftLinearLogicFPEquiv`, `AffineRelativizationCore`, `AffineOracleMachines`, `AffineRelativizationBarrier`, `ExtendedResAndPRCore`, `ExtendedResEquivEF`, `PRSimulatesInER`, `PRWithoutNewVarsEquiv`, `OBDDProofSystemCore`, `OBDDFeasibleInterpolation`, `OBDDUnaryCCRefutation`, `OBDDReorderingSeparations`, `HofmannLFPLCore`, `HofmannLFPLHeapSemantics`, `HofmannLFPLCostAndMachine`, `HofmannLFPLCharacterization`, `TreeCPCommunicationCore`, `TreeCPDensityCore`, `TreeCPVsDAGCP`, `ResXorLinearAlgebraCore`, `TreeResXorAndAtlas`, `ABSRWGeneratorCore`, `ABSRWBoundaryExpansion`, `ABSRWAC02UpperBounds`, `ABSRWAC0PHPLowerBounds`, `ABSRWGeneratorLowerBounds`, `PolynomialCalculusPHPCore`, `PigeonDanceReduction`, `RazborovPCPHPLowerBound`, `StabbingPlanesCore`, `StabbingPlanesTseitinAndPHP`, `StabbingPlanesLowerBounds`, `QBFFregeStrategyCore`, `QBFFregeParitySeparation`, `QBFFregeAC0Compile`, `QBFFregeHierarchySim`, `QBFFregeCircuitStrategy`, `QBFFregeReverseTransfer`, `QBFFregeGenuineTransfer`, `ElementaryLinearLogicCore`, `ElementaryLinearLogicConfluence`, `ElementaryLinearLogicNorm`, `ElementaryLinearLogicCombinators`, `ElementaryLinearLogicComplete`, `ElementaryLinearLogicSoundnessCore`, `ElementaryLinearLogicSoundness`, `ElementaryLinearLogicRoundStep`, `ElementaryLinearLogicEquiv`, `AC0FregeTseitinCore`, `AC0FregeTseitinSeparations`, `ModularFregeCore`, `ModularFregeTranslation`, `ModularFregeParisWilkie`, `ModularFregeRefutations`, `ModularFregeSeparations`, `ModularFregeXorFlatCore`, `ModularFregeGridRefutation`, `ModularFregeGridAssembly`, `ModularFregeHierarchy`, `ColoredPLSAndT22Core`, `Sigma2bNormalForm`, `SeqCPLSCombinators`, `SeqCPLSPi1AndInd`, `SeqCPLSQuantifiers`, `T22WitnessingCPLS`, `RelativizedT12PLSWitnessing`, `RelativizedS22AndT22Calculi`, `RelativizedT12VsT22Separation`, `BoundedLinearLogicCore`, `BoundedLinearLogicSubjectReduction`, `BoundedLinearLogicNorm`, `BoundedLinearLogicComplete`, `BoundedLinearLogicStrategy`, `BoundedLinearLogicTokens`, `BoundedLinearLogicConfluence`, `BoundedLinearLogicSound`, `BoundedLinearLogicFPEquiv`, `CuttingPlanesWordArith`, `CuttingPlanesVerifierCore`, `SimplexDAGLiftingCore`, `RRefWidth2Proof`, `GKMPDagLiftingAndRRefLB`, `CuttingPlanesAutomatabilityHardness`, `BlackboardProofSpaceCore`, `BlackboardSpaceSimulations`, `GalesiPudlakThapenCPSpace`, `GalesiKolodziejczykThapenPCRSpace`, `PCRShadowLocalityAndMatching`, `AlgebraicVsSemiAlgebraicSpaceAtlas`, `AlgebraicProofCore`, `AlgebraicProofSimulations`, `AlgebraicBlockLifting`, `AlgebraicF2PolyWordCore`, `AlgebraicPCRVerifier`, `AlgebraicProofVerifiers`, `TreeRefFormulaAndSatUB`, `TreeRefAndBlockDegreeLB`, `AlgebraicAutomatabilityHardness`, `ResKCoreAndHierarchy`, `ResKSwitchingCore`, `ResKSwitchingAndSeparations`, `ResKVerifierCore`, `ResKGarlikFormulaAndUB`, `ResKGarlikPluckingCore`, `ResKGarlikRRefLB`, `ResKAutomatabilityHardness`, `BonetPitassiRazModExpCore`, `BonetPitassiRazCRTModExp`, `BonetPitassiRazModExpProof`, `BonetPitassiRazNumberTheoryCRT`, `BonetPitassiRazModExpCRT`, `BonetPitassiRazSmallPrimes`, `BonetPitassiRazCRTPow`, `BonetPitassiRazCRTRecon`, `BonetPitassiRazModExpLaws`, `BonetPitassiRazModExpAdd`, `BonetPitassiRazRepSqProof`, `BonetPitassiRazFregeBarrier`, `ImplicationalNaturalDeductionCore`, `IntuitionisticFregeAndExtCore`, `DisjunctionFreeMonotoneInterpolation`, `IntuitionisticFregeLowerBounds`, `ClassicalFregeCore`, `ClassicalFregeAndBussTranslation`, `IntuitionisticVsClassicalFregeSeparation`, `MonotoneUnsatCertificateCore`, `BitPigeonholeCPLowerBound`, `PKFregeToFregeCompiler`, `UnaryVsBinaryPigeonholeDichotomy`, `SemanticVsSyntacticCuttingPlanes`, `SemanticVsSyntacticCPSeparation`, `FHL16SeparationAndKSemCP`, `LightLinearLogicCore`, `LightLinearLogicNorm`, `LightLinearLogicConfluence`, `LightLinearLogicPhaseA`, `LightLinearLogicPhaseB`, `LightLinearLogicBound`, `LightLinearLogicExpSep`, `LightLinearLogicComplete`, `LightLinearLogicStrat`, `LightLinearLogicTokens`, `LightLinearLogicSound`, `LightLinearLogicSoundStep`, `LightLinearLogicSoundBridge`, `LightLinearLogicPolyClock`, `LightLinearLogicFPEquivCore`, `LightLinearLogicExtract`, `LightLinearLogicFPEquiv`, `UniformOUPCore`, `UniformOUHHierarchy`, `UniformOUHCollapse`, `UniformOUHMainTheorems`, `UniformOUHTallyCollapse`, `UniformOUHTallyClosure`, `UniformOUHCanonicalCollapse`, `UniformOUHCanonicalOptP`, `UniformOUHCanonicalEquiv`, `UniformOUHLooseOptP`, `UniformOUHLooseOptPSound`, `UniformOUHLooseCollapse`, `UniformOUHLooseEvaluators`, `UniformOUHLooseTreeExtract`, `UniformOUHLooseEvalTrees`, `UniformOUHLooseCertStep`, `UniformOUHLooseCertCompile`, `UniformOUHLooseMain`, `UniformOUHLooseDecide`, `UniformOUHSynth`, `UniformOUHKarpLipton` | Level-16 syntactic `TFNP` lattice (`PLS`, `PPAD`, `PPA`, `PPP`, `PWPP`, `CLS`) & six bidirectional bounded-arithmetic equivalences (`TFNP*`); Jeřábek `APC₁` approximate counting, majority amplification, `BPP ⊆ Σ₂ᵖ ∩ Π₂ᵖ`, & NW derandomization (`APC1*`); Razborov/Pich unprovability of circuit lower bounds under PRFs/oracles + four-barriers synthesis (`RazborovUnprovability*`); Pudlák monotone real circuit `2^{Ω(n^{1/8})}` Cutting Planes `Clique–Coloring` lower bound & `O(n^3)` `CP` `PHP_n` separation (`Pudlak*`); Krajíček *Forcing with Random Variables* (`K(F)` Boolean-valued models, Birthday/Bernoulli bounds, `S¹₂(α) ⊬ {WPHP, PHP, dWPHP}`, & `K(F)/U` Łoś ultrafilter quotient, `KrajicekRandomForcing*`); Cook–Nguyen / Smolensky modular bounded arithmetic `V⁰[p]`, `AC⁰[p]` witnessing, `MOD_q ∉ AC⁰[p]` (`p ≠ q`), `MAJ ∉ AC⁰[p]`, `V⁰[p] ⊬ {MOD_q, MAJ}`, & `V⁰ ⊊ V⁰[2] ⊊ VTC⁰` (`ModularBoundedArith*`); Cook–Urquhart higher-type `PV^ω`/`IPV^ω` modified/`q`-realizability, Gödel Dialectica `D`-interpretation, feasible disjunction/existence properties, & `HA`/`BinaryMachine` unification (`CookUrquhart*`); Wilkie–Paris `S¹₂/S₂ ⊬ Exp`, `S¹₂ ⊊ S¹₂+Exp`, cut vs cut-free exponential speedup, & Pudlák `Ω(n)` finitistic consistency bounds (`WilkieParisExpIndependence`, `PudlakFinitisticConsistencyBounds`); Buss–Krajíček arbitrary-level `Sⁱ₂ ⊆ Tⁱ₂ ⊆ Sⁱ⁺¹₂`, `Sⁱ₂ ↔ FP^{Σᵖ_{i-1}}`, `Tⁱ₂ ↔ PLS^{Σᵖ_{i-1}}`, `∀Σᵢ₊₁ᵇ`-conservativity, & KPT collapses for all `i : ℕ` (`BoundedArithHierarchy*`); Forbes–Shpilka–Volk / Grochow–Kumar–Saks–Saraf algebraic natural proofs barrier, partial-derivative/partition-matrix rank lower bounds, `birdDetDAG`, `ZMod p` Schwartz–Zippel density, & evasion (`AlgebraicNaturalProofs*`); Krajíček `TreeFrege ≡_p DAGFrege`, Spira / Bonet–Buss formula balancing `O(log S)`-depth `NC¹`-Frege `≡_p` Frege, & `AC⁰`-Frege vs `NC¹`-Frege `PHP_n` bridge (`FregeTreeAndDepthCore`, `SpiraFormulaBalancing`, `FregeTreeAndLogDepthEquiv`); Pich–Santhanam / Krajíček–Oliveira `PV₁`/`APC₁` fixed-function & `NP ⊄ P/poly` unprovability, `KPT` learning/EQ-learning, NW `SubexpPRG` derandomization, `EF`/`⟨EF, R⟩` `tt(f, G)` bridge, & `MCSP`/`bmKt` meta-complexity (`PichSanthanam*`); Bellantoni–Cook safe recursion on notation `BC` & Leivant `RamifiedRec` implicit `FP` characterization (`BC ↔ PV₁ ↔ BMPolyTimeFn`) with zero explicit size bounds or `#` smash (`BellantoniCook*`); Jerrum–Snir balanced rectangle decomposition, Tutte directed matrix-tree / Bird determinant circuit, & unconditional `mVP ⊊ mVNP` + `mVP ⊊ VP` algebraic separations (`MonotoneAlgebraicCore`, `JerrumSnirMonotoneSeparations`); Grochow–Pitassi Ideal Proof System `IPS`/`IPS_LIN`, unconditional soundness, `p`-simulations of `NS`/`𝔽₂`-PC/`EF`/Hilbert `Frege`/Gentzen `PK`, explicit `O(n^3)` `IPS` `PHP_n` refutation, strict `p`-dominance over `TreeRes`/`DAGRes`/`AC⁰-Frege`, Ryser `Permanent ∈ VNP`, & `canonicalIPSVNPFamily` `IPS`-to-`VP ≠ VNP` bridge (`IdealProofSystem*`); Sherali–Adams `SA`, PSD-free `LS`, & `TreeSAProof`, Atserias–Dalmau weak LP duality, `DAGRes ≤_p SA`, exact `SA` degree `n` / `LS` rounds `≥ n - 1` / `2^{n-1}` `SA^*` lower bounds on `PHP_n`, & `O(n^3)` `CP` separation (`SheraliAdams*`); `100%` choice-free `[propext, Quot.sound]` Syntactic Herbrand's Theorem & Statman–Orevkov unconditional nonelementary `Tower(n)` cut-elimination speedup in first-order `LK` (`HerbrandAndCutFreeLKCore`, `StatmanOrevkovNonelementarySpeedup`); Chvátal–Gomory `CGClosure` ↔ `cpDivisionDepth`, `≤ n`-round `CG` completeness, BOGHMP Protection Lemma, exact `n - 1` `allCubeCNF`/`unsatParityCNF`, `Ω(|E|)` Expander Tseitin & `Ω(log n)` Clique vs `O(log n)` `PHP_n` `CG`-rank (`ChvatalGomoryRank*`); Razborov / Müller–Pich feasibly constructive `PV₁`/`APC₁` proofs of `AC⁰` `PARITY` & Monotone `CLIQUE` lower bounds, `BMPolyTimeFn` refuters, non-PRF proofs, & sharp phase transition at `Depth-3 TC⁰` / `P/poly` (`MullerPich*`); QBF resolution calculi `Q-Res`, `QU-Res`, & `∀Exp+Res`, constructive Skolem–Herbrand game duality, `AC⁰` / decision-tree strategy extraction, unconditional `QParity_n`/`QPrefixParity_n`/`Eq_n` exponential lower bounds, `Q-Res ⋈ ∀Exp+Res` (`JMS_n`), `Q-Res ⊊_p QU-Res` (`KBKF_n`), & `SplitCNF`/`TQBF` bridges (`QBF*`); Maciel–Pitassi / Cook–Nguyen threshold-gate `TC⁰`-Frege `PKT`, depth-`1` `O(n^{11})` `PHP_n`, `p`-simulations of `AC⁰[2]`-Frege / `Res(⊕)` / `CP`, `DAGRes ⊊_p AC⁰-Frege ⊊_p TC⁰-Frege ≤_p Frege`, & `gridTseitin` (`TC0Frege*`); Buss–Pudlák Prover–Liar games characterizing `TreeFrege` (`O(log S)` rounds), `DAGFrege`, & `AC⁰`-Frege, asymmetric weighted lower bounds (`2^W`), & unconditional `PHP_n` game depth separation (`BussPudlak*`); Regular Resolution ↔ `SearchROBP` exact equivalence, Total Ordering `GT_n` (`TreeRes ⊊_p RegularRes`), AJPU guarded `GT'_n` (`RegularRes ⊊_p DAGRes`), & three-tier Resolution hierarchy (`RegularRes*`); and Lafont (2004) second-order Soft Linear Logic (`SLL2`) subject reduction, polynomial Lafont-weight strong normalization, exponential digging obstruction (`2^n`), preorder Polish token soundness, & exact bidirectional `SLL2 ↔ BMPolyTimeFn` (`FP`) characterization (`SoftLinearLogic*`); and Aydinlioğlu–Bach / Aaronson–Wigderson (2009) Affine Relativization Barrier over arbitrary `ZMod 2` multilinear extensions `affineExt` subsuming BGS relativization & linear algebrization, affine-invariant Sumcheck invariance (`IP = PSPACE`), positive & negative affine relativization (`NP^{Õ_1} = P^{Õ_1}`, `NP^{Õ_2} ⊄ P^{Õ_2}/poly`, `coNP^{Õ_3} ⊄ NP^{Õ_3}`), non-affine white-box evasion, & six-barriers synthesis (`Affine*`); and Tseitin (1968) / Heule–Biere–Wetzler (2017) / Kiesl–Rebola-Pardo–Heule (2018) Extended Resolution & Clausal Interference hierarchy `DAGRes ≡_p RUP ≤_p RAT ≤_p SPR ≤_p PR`, `ER ≡_p EF`, polynomial `PR ≤_p ER`, explicit `(n+1)^3`-line `PHP_n` `PR` refutation without new variables, & effective `PR ≡_p ER ≡_p EF` (`PR*`); and Atserias–Kolaitis–Vardi / Krajíček / Buss–Itsykson–Knop–Sokolov OBDD proof systems `OBDD(∧)`, `OBDD(∧, ∃)`, `OBDD(∧, ∃, reorder)` (`OBDDProj ⊊_p` / `⋈` `DAGRes`, monotone interpolation & `Clique–Coloring` / `UnaryCC` / `biksReorderSepCNF` exponential separations, `OBDD*`); and Martin Hofmann (1999/2003) affine diamond calculus `LFPL` (`lfpl_zero_allocation_invariant`, first-order `LFPL₁ ↔ BM_FP` & `inBCFunc` vs. higher-order `≥ 2^n` stepping-up & `DTIME(2^{O(n)})` linear-space bound, `HofmannLFPL*`); and Impagliazzo–Pitassi–Urquhart (1994) & Itsykson–Sokolov (2020) Tree-vs-DAG proof complexity (`TreeCP ⊊_p DAG-CP`, `TreeCP ⋈_p DAGRes`, `TreeRes(⊕) ⊊_p DAG-Res(⊕)`, `𝔽₂` RREF/Rado pivot, & 5-regime Tree-vs-DAG atlas, `TreeCP*`/`ResXorLinearAlgebraCore`/`TreeResXorAndAtlas`); and Alekhnovich–Ben-Sasson–Razborov–Wigderson (2000/2002) unconditional proof-complexity generator lower bounds (`explicitExpanderMat_boundary_expander`, `unconditional_hardFor_{dagRes,regularRes,treeRes}`, `explicitABSRWGen_polyBoundedOn_ac02Frege` vs. `phpPCGen_not_polyBoundedOn_ac0Frege`, & `iterTauCNF` stretch amplification, `ABSRW*`); and Razborov (1998) / Impagliazzo–Pudlák–Sgall (1999) arbitrary-field `[Field F]` Nullstellensatz & Polynomial Calculus (`NS`/`PC`/`PCR`) `> n / 2` degree and `2^{Ω(n)}` monomial-size `FPHP_n^m`/`PHP_n^m` lower bounds (`pigeonDanceReduce`, `NS_F, PC_F ⊊_p IPS_LIN_F`, `PolynomialCalculusPHPCore`/`PigeonDanceReduction`/`RazborovPCPHPLowerBound`); and Beame–Fleming–Impagliazzo–Kolokolova–Pankratov–Pitassi–Robere (2018/2022) Stabbing Planes (`SP` ≡_p `Tree-Like R(CP)`, `DAG-CP ≤_p SP`, `Unary-SP ≤_p TC⁰-Frege`, poly `PHP_n` / quasipoly `Tseitin`, `DAGRes ⊊_p SP`, `RealCommProtocol` extraction, `Clique–Coloring` & `n-1` depth lower bounds, `StabbingPlanes*`); and Beyersdorff–Bonacina–Chew–Pich (2016/2020) QBF `C-Frege + ∀-red` proof complexity (`Q-Res ≤_p AC⁰-Frege+∀red ⊊_p TC⁰-Frege+∀red ≤_p Frege+∀red ≤_p EF+∀red` on `QParity_n`, `AC⁰`/`P/poly` strategy extraction, & exact BBCP dichotomy `qef_superpoly_iff_ef_hard_or_strategy_not_in_ppoly`, `QBFFrege*`); and Girard (1998) / Danos–Joinet (2003) second-order Elementary Linear Logic (`ELL2`, zero dereliction/digging, box-depth cut-elimination `≤ iterExp d (poly(S))`, `Tower(n)` unstratified blowup, & exact `ELL2 = BMElementaryFn` `ELEMENTARY` equivalence, `ElementaryLinearLogic*`); and Ben-Sasson (2002) / Urquhart (1987) / Maciel–Pitassi (1998) / Krajíček (1995) bounded-degree `Tseitin` lower bounds for `AC⁰`-Frege, depth-`6` `gridTseitin` refutation (`DAGRes ⊊_p AC⁰-Frege ⊊_p AC⁰[2]-Frege`), general `AC⁰[p]`-Frege `V⁰[p]` Paris–Wilkie translation, & distinct-prime `p ≠ q` incomparability (`AC0FregeTseitin*`, `ModularFrege*`); and Krajíček–Skelley–Thapen (2007) Colored `PLS` (`CPLS`), `S²₂ ⊢ LogCPLS` (`≤_m PLS`), bidirectional `T²₂ ↔ PV₁ + CPLS`, & unconditional relativized `V⁰(α) ⊊ PV₁(α) ⊊ S¹₂(α) ⊊ T¹₂(α) (⊆ S²₂(α)) ⊊ T²₂(α)` separations (`ColoredPLSAndT22Core`, `Sigma2bNormalForm`, `SeqCPLS*`, `T22WitnessingCPLS`, `Relativized*`); and Girard–Scedrov–Scott (1992) second-order Bounded Linear Logic (`BLL2`, resource-polynomial exponentials `!_p A`, safe dereliction & digging inside `FP`, & exact `BLL2 = SLL2 = FP` vs `ELL2 = ELEMENTARY` characterization, `BoundedLinearLogic*`); and Göös–Koroth–Mertz–Pitassi (2020) `NP`-hardness of automating Cutting Planes (`CorePolyTimeFn` `cpVerifier`, `TriangleDAG`/`MultiSimplexDAG` extraction, `blockLiftCNF` lifting of `rrefCNF`, exponential NO-case vs polynomial YES-case bounds, & `automating_cp_is_np_hard`, `CuttingPlanes*`/`SimplexDAGLiftingCore`/`RRefWidth2Proof`/`GKMPDagLiftingAndRRefLB`); and Galesi–Pudlák–Thapen / ABRW / FLNRT / Bonacina–Galesi / GKT25 blackboard proof-space complexity (`≤ 5` `CP` line space, GKT quadratic width–space, `(s,2)`-matching `Ω(n)` `PCR` space, `PCR_{𝔽_2}` `Tseitin`, & `O(1)` `CP` vs `Ω(n)` `PCR`/`Res`, `Blackboard*`/`Galesi*`/`PCRShadow*`/`AlgebraicVsSemiAlgebraicSpaceAtlas`); and dRGNPRS (2021) `NP`-hardness of automating `NS` and `PC`/`PCR` (`treeRefCNF` `O(1)`-block-degree YES UB vs `[Field K]` `2^{Ω(s)}` NO LB, `automating_{ns,pcr}_is_np_hard`, `AlgebraicProof*`/`AlgebraicBlockLifting`/`AlgebraicF2PolyWordCore`/`AlgebraicPCRVerifier`/`TreeRef*`/`AlgebraicAutomatabilityHardness`); and Segerlind–Buss–Impagliazzo / Garlík (2024) `k`-DNF Resolution `Res(k)` infinite hierarchy (`Res(1) ⊊_p ... ⊊_p Res(k) ⊊_p AC⁰-Frege`) & `automating_resK_is_np_hard` (`ResK*`); and Bonet–Pitassi–Raz (`2000`) / Krajíček–Pudlák (`1998`) Diffie–Hellman cryptographic non-interpolation barrier for `DAGFrege`, `TreeFrege`, & `NC¹`-Frege (`dh_split_characterization`, `dh_split_unsat`, `{frege,treeFrege,nc1_frege}_proves_dh_split_poly_size`, `bonet_pitassi_raz_{frege,treeFrege,nc1_frege}_non_interpolation_barrier`, `feasible_interpolation_horizon_grand_synthesis`, `BonetPitassiRaz*`, `177` modules) |
| `MonotoneNCHierarchyCore`, `PyramidPebblingAndDARTCore`, `RazMcKenzieLiftingTheorem`, `MonotoneNCHierarchySeparations`, `KRWBlockCompositionCore`, `UniversalRelationKRWLowerBound`, `MultiplexorAndKRWToPNotInNC1`, `KRWMonotoneVsNonMonotoneBarrier`, `WeakPigeonholeTFNPSubclasses`, `APC1WitnessingCore`, `APC1WitnessingAndPPLS`, `APC2HigherApproxCounting`, `RelativizedAPC2Core`, `RelativizedAPC1VsAPC2`, `RelativizedAPC1VsAPC2Separation`, `StockmeyerApproxSharpNPAndAtlas`, `ROABPAndEvalDimensionCore`, `FunctionalLowerBoundMethodIPS`, `SubsetSumROABPIPSLowerBound`, `FPHPROABPIPSUpperBound`, `RestrictedVsGeneralIPSSeparations`, `PredictabilityAndDeficiencyCore`, `SemiMonotoneKRWComposition`, `DinurMeirTopDownFormulaDepth`, `KRWFormulaDepthHorizonAtlas`, `PoolResolutionCore`, `PoolResStageElim`, `PoolResLemmaExtract`, `PoolResBeatsRegularRes`, `CDCLAssertingLearningCore`, `CDCLRestartsEquivDAGRes`, `SumOfSquaresCoreAndDuality`, `AtseriasHakoniemiSizeDegree`, `ExpanderSoSLowerBounds`, `BinaryRatPolyWordCore`, `SAAndSoSWordVerifiers`, `SoSWordVerifier`, `ODonnellSoSBitComplexity`, `SoSAndSheraliAdamsAtlas` | Level-17 monotone `NC` lifting, non-monotone `KRW` composition, `APC₂`/Stockmeyer higher counting, Restricted `IPS_LIN` separations, `GMWW18`/Dinur–Meir `KRW` depth bounds, `CDCL+Restarts` / Pool Resolution, & `SA` / `SoS` Trade-Offs & O'Donnell Bit Complexity (`39` modules): Raz & McKenzie (1997/1999) structured `DART` / query-to-KW-communication lifting separating `mNC¹ ⊊ mNC² ⊊ ... ⊊ mNC^i ⊊ mNC^{i+1}`, `mNC ⊊ mP`, `mNL ⊊ mP` (`MonotoneNCHierarchy*`); and Karchmer–Raz–Wigderson (`1995`) / `GMWW18` `DeMorganFormula`–`KW` duality, Spira balancing, Khrapchenko parity, unconditional `CC(R_g ⋄ U_n)` & `CC(U_m ⋄ U_n)` lower bounds (`gmww_leafCount_lower_bound`, `univCompRel_depth_lb`), multiplexor reduction & explicit `krwIteratedTarget ∈ InBM_P` (`KRWConjecture → P ⊄ NC¹`), and monotone vs. non-monotone negation-cancellation barrier (`KRW*`, `UniversalRelationKRWLowerBound`, `MultiplexorAndKRWToPNotInNC1`); and Jeřábek (`2004`/`2007`/`2009`) `APC₂ = S¹₂(PV) + dWPHP(PV(Σ₁ᵇ))`, weak-pigeonhole `TFNP` subclasses (`LossyCode`, `sWPHP`, `PPLS`), `AM ⊆ Π₂^p`, `BPP^{NP} ⊆ Σ₃^p ∩ Π₃^p`, Stockmeyer (`1985`) `(1 ± 1/q)` `#NP` approximation in `FP^{Σ₂ᵖ}` (`stockmeyer_amplified_sharp_np`), and unconditional relativized **`APC₁(α) ⊊ APC₂(α)`** (`apc1Alpha_strictly_below_apc2Alpha`, `jerabek_apc1_apc2_tfnp_counting_atlas`); and Forbes–Shpilka–Tzameret–Wigderson (`2016`/`2021`) evaluation-dimension functional lower-bound method (`NS_ℚ, PC_ℚ ⊊_p ROABP-IPS_LIN_ℚ ⊊_p IPS_LIN_ℚ`, `ΣΠΣ-IPS_LIN_ℚ ⊊_p IPS_LIN_ℚ`, `O(n^12)` `FPHP_n^{n+1}` `ROABP-IPS_LIN` refutations, & `fstw_restricted_ips_hierarchy_atlas`); and Gavinsky–Meir–Weinstein–Wigderson (`2018`) & Dinur–Meir (`2018`) predictability/deficiency calculus, semi-monotone `mKW(f) ⋄ U_k` lower bounds, top-down arbitrary-`(f,g)` compositional Khrapchenko bounds, & `f ⋄ PARITY_k` noise resilience (`semiMono_gmww_depth_lower_bound`, `khrapchenko_blockComp_depth_lb`, `blockComp_parity_noise_resilient_lb`, `krw_gmww_monotone_depth_horizon_atlas`); and Van Gelder / Bonet–Buss–Johannsen (`2014`) Pool Resolution & Pipatsrisawat–Darwiche / Atserias–Fichte–Thurley (`2011`) `CDCL+Restarts` (`RegularRes ⊊_p PoolRes`, `ajpuGtCNF_poolRes_poly_refutation`, `CDCL+Restarts ≡_p DAGRes`, `cdcl_equiv_dagRes`, & 6-tier SAT-solver lattice `sat_solver_resolution_lattice_synthesis`, `PoolRes*`/`CDCL*`); and Atserias–Hakoniemi (`FOCS` 2019), O'Donnell (`ITCS` 2017), & Pitassi–Segerlind–Tulsiani–Wu `SA` / `SoS` size–degree trade-offs, clocked `saVerifier`/`sosVerifier`, `dagRes_le_p_sa_le_p_sos`, `linearPhp_deg2_sos_refutation`, `php_sa_poly_size`, `treesa_strictly_weaker_than_sa`, `ah_tradeoffs_and_expander_bounds`, `verifiers_odonnell_and_treeref_obstruction` ($2^{2^{\Omega(n)}}$ coefficient & $2^{\Omega(n)}$ bit-complexity lower bounds), & `sos_sherali_adams_tradeoff_and_bit_complexity_atlas` (`SumOfSquaresCoreAndDuality`/`AtseriasHakoniemiSizeDegree`/`ExpanderSoSLowerBounds`/`BinaryRatPolyWordCore`/`SAAndSoSWordVerifiers`/`SoSWordVerifier`/`ODonnellSoSBitComplexity`/`SoSAndSheraliAdamsAtlas`) |
| `AuditSupport`, `AxiomAudit` | Exact environment-wide transitive axiom check (`284,251` declarations across `728` modules) |

## Source and presentation limits

`source/conversation.txt` preserves the complete original four turns;
`source/handoff-feedback.txt` preserves the complete subsequent feedback.
The preceding reply was initially truncated by the tool after 20,000 characters;
the user supplied its full text, preserved as `source/followup-response.txt`.
The next response is preserved as `source/revised-milestones-response.txt`, and
the following full response as `source/reductions-response.txt`. The subsequent complete response was supplied inline in the Codex task; its derived working
outline is `source/comprehension-task-brief.txt`, which is not a verbatim
transcript. The next response is preserved verbatim as
`source/square-execution-response.txt`, and the latest as
`source/normal-form-response.txt`, `source/counted-simulator-response.txt`, and
`source/decoder-response.txt`. The decoder response's linked sandbox candidate
was unavailable; its comparator was independently reconstructed and proved.
The next full response is `source/selector-response.txt`; its inline tables are
preserved and verified without changing their instruction rows.
The preceding response is `source/dispatch-response.txt`; its candidate required
one missing closing list bracket, with no instruction-row changes.
The preceding response is `source/moving-packet-response.txt`; its supplied table
required two `Option.flatten` calls to use the pinned version's `Option.join`.
The complete original candidate contract is now proved with no instruction changes.
The preceding response is `source/external-initializer-response.txt`. Its sole inline
Lean candidate is preserved unchanged; both original contracts are now proved.
The latest response is `source/indexed-reader-response.txt`; its 53-state candidate
is preserved without repairs. The preceding response is
`source/framed-call-response.txt`. Its candidate repairs
only quote the reserved identifier `prefix` and add lexical whitespace around
`!=`; both original contracts are now proved with no instruction changes.
All of these responses have been read. Retrieval prefixes and
provenance metadata are retained separately.

`StandardRoot.Heyting` uses faithful readings of Foundation's NNF
ordered-semiring/equality axioms and full universally closed intuitionistic
induction with parameters. This is the exact presentation proved here; an
equivalence to another independently formalized HA presentation is not supplied.
The original conversation's downloadable source attachment was unavailable;
this project was built from the retrieved text and newly checked source.

The counted-machine additions are `BinaryCounter`, `BinaryFuelInitialization`,
`BinarySubroutineComposition`, `BinaryFuelLoop`, `BinaryFuelProgram`,
`BinaryObservation`, `BinaryAssignmentEnumeration`, and `BinaryUnaryCopy`.
The new raw-program arithmetic branch is `ArithmeticEvaluationPersistence`,
`ArithmeticPowerLaws`, `ArithmeticRawProgramDiagonal`, `ArithmeticFiniteCollection`,
the six `ArithmeticRectangular*` modules, and `ArithmeticRawProgramSwitch`.

See [BEYOND_PNP_AND_POSSIBILITY_TREE.md](docs/BEYOND_PNP_AND_POSSIBILITY_TREE.md)
for the complexity-barrier, circuit-lower-bound, and proof-complexity synthesis,
[WAVES_0_4_SUMMARY.md](docs/WAVES_0_4_SUMMARY.md) for the circuit-closure oracle,
SAT formalization, and proof/register-compiler overview,
[EFFICIENCY_AND_GENERALIZATIONS.md](docs/EFFICIENCY_AND_GENERALIZATIONS.md)
for the proof-optimization and theorem-generalization summaries, and
[READER.md](docs/READER.md) for the physical reader and fixed-capacity call results.

## License

Licensed under either of

* Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE) or http://www.apache.org/licenses/LICENSE-2.0)
* MIT license ([LICENSE-MIT](LICENSE-MIT) or http://opensource.org/licenses/MIT)

at your option.

### Contribution

Unless you explicitly state otherwise, any contribution intentionally submitted
for inclusion in the work by you, as defined in the Apache-2.0 license, shall be
dual licensed as above, without any additional terms or conditions.
