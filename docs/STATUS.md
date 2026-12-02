# Proof status — circuit-closure oracle counterexample, physical transducers, SAT formalization, and proof/register compilers

The original thread and all user-supplied full responses have been read. The
latest attached response is preserved verbatim in `source/indexed-reader-response.txt`.
`ARCHITECTURE_DECISION.md` records the adopted `CircuitClosureOracle.bstar`,
`BinaryBlock`/`RegisterMachineBlock`, and `LocalValid` architecture, `WAVES_0_4_SUMMARY.md` synthesizes the 33-module Waves 0–4
formalization, `BEYOND_PNP_AND_POSSIBILITY_TREE.md` records the 5-module
Beyond-PNP generalization suite and 12-module (`35`-node) Possibility Tree +
Level-7 Capstone synthesis, and `EFFICIENCY_AND_GENERALIZATIONS.md` records the
companion 4D-Pareto proof-efficiency and theorem-generalization (`G01`–`G29`)
catalogs, while `READER.md`, `FRAMED.md`, `INITIALIZER.md`,
`MOVING.md`, `DISPATCH.md`, `SELECTOR.md`, `DECODER.md`, `COUNTED.md`,
`NORMALFORM.md`, `SQUARE.md`, `COMPREHENSION.md`, `REDUCTIONS.md`,
`MILESTONES.md` and `FOLLOWUP.md` preserve preceding snapshots and their
then-current boundaries. **Ordinary unrelativized P versus NP and ordinary SAT
questions `OrdinaryQ1`–`OrdinaryQ4` remain genuinely open
mathematical problems and are not resolved here.** The relativized same-oracle
counterexample (`O05`–`O08`) under `[Entailment.Consistent Peano]` and
unconditional class-level non-uniformity (`O09`) are proved over the
primitive-recursive circuit-closure baseline `CircuitClosureOracle.bstar`
(`bstar ≠ BoundedAcceptance.baseline`).

## Current results and boundaries

| Direction | Checked result | Remaining boundary |
|---|---|---|
| Word representation | Actual PA binary-word normalization, idempotence, valid nonempty test words, normalization-invariant pattern/switch formulas and equivalence to Word-guarded certificates; exact HFS-to-existing-tape conversion; choice-free HFS word tables and `wordRank`/`wordUnrank` (`HFSWordTable`) | Input complexity means decoded-word length, not bit length of the HFS integer |
| Finite comprehension | Full PA proves a truth vector exists for every fixed arithmetic formula, with its parameter held fixed during induction | No universal coded truth evaluator or PR truth-vector computation for arbitrary formulas |
| Ordinary consistency switch | Actual PA existence/noncertification under PA consistency; literal supported Π₁ certificate with same-candidate PA equivalence (`ArithmeticCertificateNormalForm` and constructive `PrimitiveProofPredicate.normalizedCertificate`); `PrimrecPred (Proof Peano)` and uniform PA equivalence give `Primrec` membership for the unchanged old `leastProof` language (uniform `Peano` equivalence) | Optional raw-`Fixpoint` `Heyting` `∼∼` proof for the unnormalized formula (optional) is unexercised; `PrenexBounded` certificates carry full faithful `Heyting` consequences |
| Witness-stage switch | Separate PR word language with standard HFS correspondence, bounded trigger with uniform PA contracts, complete PA existence/noncertification theorem, and symbolic `Code` numeral (`PrimitiveProofPredicate`) | Deliberately distinct from the least-proof-code language |
| Raw-program family and new switch | Concrete PR family; uniform PA all-clock defeat and finite support collection; actual rectangular compiler with uniform linear execution; `PrenexBounded` `rawCert` with faithful `Heyting` consequences via `ExistentialClockErasure` and separate `Primrec` witness-stage raw switch (`RawProgramSwitchSyntax`) | Least-proof-code and witness-stage raw-program languages remain distinct |
| Arithmetic machine & register execution | Existing-code lookup, actual PA totality and iteration, represented square/rectangular compilers, choice-free external arbitrary-width table compiler (`ComputableTableCompiler`), relocatable `BinaryBlock` + `RegisterMachineBlock`, `MinskyPartrec`, and internal PA register execution (`ArithmeticRegisterExecution`) | Internal PA arbitrary-width mixed-word trie compilation remains an optional refinement beyond external `ComputableTableCompiler` and fixed-width internal compilers |
| Compiler correspondence | Choice-free PR external square and arbitrary-width table compilers with exact `|x|+1` real-machine runtime; equality with the arithmetic square compiler on HFS-encoded Boolean vectors of length p | Compiler construction time remains distinct from execution time |
| Numerical Heyting checker & effective maps | Exact all-raw PR original validator (`NumericValidation`) plus pure `PrimrecAST` `validRawCode` (`#[]` axioms, `NumericValidatorCode`) and symbolic `extractorCode`/`extractorCodeNumeral` (`ExtractorNumeral`); `Primrec₂ validHeytingProof` (`44`-case completeness) and computable `Partrec` proof maps `i08Convert`, `paToHeytingMap`, `paToHeytingCertMap`, `heytingToPaMap` (`NumericHeytingTranslation`); full constructive `Heyting` numerical existence & disjunction properties (`HeytingKleeneSlash`) | `i08Convert`/`paToHeytingMap` use unbounded proof search (`Partrec`), without claiming `Primrec` runtime bounds or `Peano`-internal totality |
| Ordinary SAT, `Q1`–`Q4`, combiner, universal search, NCI & perturbations | Monotone bit-codec `satWord` (`Primrec`), `PrenexBounded` `satCert`, `satPsi`, `R01`–`R04`, and `Primrec` Cook-Levin reduction (`SATCertificate`); neutral `OrdinaryQ1`–`OrdinaryQ4` equivalences (`SATQuestions`); PA finite-cover candidate combiner (`SATCandidateCombiner`); counted `MovingPacketSimulator` universal witness search and certificate-justified timeout (`SATUniversalSearch`); operational `Code` Kreisel `NCI` controller (`KreiselNCI`); `SATPerturbation` §8.2 halting bridge; `SlowProgram` `I.10` | **Ordinary `P vs NP` and unconditional `OrdinaryQ1`–`OrdinaryQ4` remain open.** Extracting a PA-proved finite cover from bare `Peano ⊢ satExists` (`N03`/`OrdinaryQ1`) and proving object-level `Peano ⊢ satExists → Polytime(↑U)` (`OrdinaryQ4`) remain open |
| Oracle circuit & physical `P^A` / `NP^A` transducers | Validating binary codec, `LocalValid` topological gate-witness checker, physical `InPA`/`InNPA`, `Primrec` `(T+1)`-gate verifier compiler (`OracleComplexityClasses`), physical `inNPA_satBool` (`OracleCircuitVerifier`), and unconditional physical 2-tape Cook-Levin tableau transducer (`OraclePhysicalTransducer`) giving `InPA A (satBool A) ↔ ∀ L, InNPA A L → InPA A L` | Physical `P^A`/`NP^A` complexity is proved over `OracleTapeMachine` and `OracleCircuit.Sat A` |
| Circuit-closure oracle baseline & full relativized counterexample (`O01`–`O09`) | Primitive-recursive baseline `CircuitClosureOracle.bstar`, external linear-time 1-query collapse (`CircuitClosureCollapse`), uniform `Peano` oracle semantics & trace transport (`ArithmeticOracleCore`), uniform `Peano` `bstar` 1-query collapse (`ArithmeticCircuitClosure`), specified-clock PA switch (`ArithmeticOracleSchedule`), all-clock `OracleLimit` PA switch (`OracleRawProgramLimit`), full same-oracle `O05`–`O08` / `Q1`–`Q4` counterexample under `[Consistent Peano]` (`OracleCounterexample`), and unconditional `O09` | Uses `CircuitClosureOracle.bstar` (`docs/ARCHITECTURE_DECISION.md`). `BoundedAcceptance.baseline` is preserved unchanged; its physical `V_S` collapse route and syntactic oracle self-reference are retired as not-planned alternatives. Relativized `Q1`–`Q4` failures do **not** settle ordinary `SAT` |
| Earlier physical one-tape & reader routines | Supplied 484-state initializer, 3,402-state `BoundedAcceptance.baseline` decider (`2^(5|y|+18)`), 2,610-state dispatcher, 2,917-state `MovingPacketSimulator`, `BinaryFramedCall` (`20(H+n+2)`), `BinaryFramedCapacity`, `OracleOneQuery` (`(3a+11)|x|+3e+3b+20`), and 53-state `IndexedBoolReader` (`8(I+2)²`) | All 267 baseline modules are preserved verbatim |
| Earlier proof-theoretic & unary-automata results | Equality transport, full parameterized Heyting induction, bounded erasure and unwrapped results for explicit `PrenexBounded` syntax, actual PA search domains, and unary `SingletonAutomata` counterexample | `StandardRoot.Heyting` equivalence to `OpenHeyting` is now proved in `HeytingKleeneSlash`; external third-party HA presentations remain separate |
| Beyond-PNP generalizations (`5` modules) | Parametric `SpecQ1`–`Q4` & modular `O08` (`AbstractBehavioralSwitch`), Prover–Skeptic `TQBF` referee & `O09_PSPACE` (`SelfReduciblePSPACE`), Friedman 1978 $A$-translation $\Pi_2^0$-conservativity & $\Pi_2^0$ vs $\Sigma_2^0$ advice phase transition (`Pi2AdviceVsSigma2Uniform`), unconditional `PA ⊢ TFNP_Q4` & switched `PPP^O` `Q4 ∧ ¬Q1–Q3` (`TFNPUniversalQ4`), and `M_inv` $k$-induction depth unextractability (`UnextractableInvariants`) | Unrelativized `P vs PSPACE` and `TFNP_Q1` clock extraction for `uTFNPCode` remain open |
| Possibility Tree Trunks A–D & Level-7 Capstone (`12` modules, `35` nodes) | GST 3-query refuter, lacunary obstruction, window collapse, & Levin `Kt` (`UniformSATRefuter`, `WindowCollapseAndMetaComplexity`); choice-free Karp–Lipton, **100% choice-free/LEM-free single-language constructive Kannan** (`B4.C`), Kabanets/IKW easy-witness, & Williams `CAPP` bridge (`ConstructiveKarpLipton`, `KannanTheorem`, `EasyWitnessWilliamsBridge`); 1-tape crossing cut-and-paste refuting $O(n \log n)$ & linear-time `satWord` via $\Omega(N^{3/2})$, $\Theta(T^4)$ unary tableaux, $\sqrt{T \cdot S}$ waypoints, & $c^* < 2$ `barrierModel` (`BinaryCrossingLowerBound`, `WhiteBoxTableauDiagonal`, `SATTimeSpaceTradeoff`); Cook–Reckhow, Krajíček–Pudlák optimal proof systems, bounded `KPT`, choice-free Razborov–Rudich + evasion (`OptimalProofSystems`, `CoNPQuestionsAndKPT`, `NaturalProofsBarrier`); and `[propext, Quot.sound]` constructive core, 7-way `¬InP satWord` equivalence, & 4-barrier synthesis (`GrandBarrierSynthesis`) | **Ordinary `P vs NP`, `NP vs coNP`, `OrdinaryQ1`–`OrdinaryQ4`, and `OrdinaryCoNP_Q1`–`OrdinaryCoNP_Q4` remain open.** Crossing lower bounds hold on physical 1-tape `BinaryMachine`s and unary-variable `satWord` encoding |
| Phase-2 Chokepoint Frontier Level 8 (`4` modules: `E8`, `F8`, `G8`, `H8`) | Choice-free Fast $\mathbb{F}_2$ Zeta/Möbius transform ($n \cdot 2^{n-1}$ XORs) + projected-cover $n+G$ break & Williams `NEXP` bridge + degree-`n` `AND_n` barrier (`WilliamsPolynomialMethod`); unconditional **`S_2^p ⊈ SIZE(n^k)`** + `F8a` simultaneity spoofing + exact `S_2^p / 1` single-language constructive threshold (`SymmetricAlternationKannan`); choice-free arbitrary-depth Razborov–Smolensky **`PARITY ∉ AC^0[3]`** & Razborov–Rudich naturalization vs. `D5` evasion (`AC0ParityLowerBound`); and choice-free Pudlák–Impagliazzo **`≥ 2^n`** `PHP` Tree-Resolution/DPLL lower bound + unconditional $o(N^{3/2})$ Bellman `hasLocalDefect` lower bounds (`PigeonholeTreeResolution`) | Unrestricted `NEXP ⊄ P/poly`, `NP ⊄ P/poly`, depth-3 `TC^0`, and `P ≠ NP` remain open |
| Phase-2 Chokepoint Frontier Level 9 (`4` modules: `E9`, `F9`, `G9`, `H9`) | `1,300/1,300` choice-free `fastZetaNat`, Toda/Beigel–Tarui `SYM⁺` degree-1 compilation of `AND`/`OR`/`MOD_m` shattering `E8c`, Williams `SYM⁺` `NEXP` bridge, & pure-`Int` Minsky–Papert `parity_ptf_requires_degree_n` (`WilliamsACC0Bridge`); `O_2^p ⊆ S_2^p ∩ P/poly`, Chakaravarthy–Roy Karp–Lipton collapse, zero-`LEM` finite-window `O_2^p` dichotomy, `P/poly` ceiling, & `AMSelfCheckSpec → MA/1` lifter (`ObliviousSymmetricKannan`); choice-free `PARITY ∈ TC^0 \ AC^0[3]`, pure-`Int` Lindsey discrepancy `IP_2 ∉ MAJ ∘ LTF` vs linear depth-3 `TC^0`, & exact second-moment `LargeDensity` depth-3 Razborov–Rudich barrier (`ThresholdAndNaturalProofsFrontier`); and choice-free Ben-Sasson–Wigderson DAG Resolution width-to-size, 4D-grid Tseitin $2^{\Omega(\sqrt{N})}$ `CookReckhow` lower bound, linear $O(N)$ `ParityExtendedRes` separation, & constructive `KPT` `D3` fixed-budget defeat (`DAGResolutionWidthSize`) | Unrestricted `NEXP ⊄ TC^0`, `NP ⊄ P/poly`, depth-3 `TC^0` lower bounds, and `Frege` / `P ≠ NP` remain open |
| Phase-2 Chokepoint Frontier Level 10 (`4` modules: `E10`, `F10`, `G10`, `H10`) | `1,439/1,439` choice-free multi-layer `ACC^0[m] → SYM⁺ → NEXP` (+ `O(1)` advice), `CAPP` faster-than-brute-force batching, `NEXP vs NP` witness barrier, & `TC^0` `(2W+1)^s` batch-eval state-space barrier (`WilliamsTC0AndNonUniformBarrier`); constructive `GF(2^q)` Schwartz–Zippel + Shamir `IP = PSPACE` instance-checker, Santhanam (`2007`) **`MA / 1 ⊄ SIZE(n^k)`** + zero-`LEM` window dichotomy, `MA/0` regime-spoofing obstruction, & choice-free `PRG → NP/1 ⊄ SIZE(n^k)` (`IKW`) + `advice_elimination_iff_regime_decidable` (`SanthanamMA1LowerBound`); keyed `Depth-3 TC^0 ⊄ Depth-2 PolyWeight TC^0`, sharp depth-3 `TC^0` Razborov–Rudich barrier, & dual constructive evasions (`firstHardDepth3TC0Prop` `uniformHits = 1` + syntactic non-extensionality) (`Depth3TC0AndPRFFrontier`); and `1,270/1,270` choice-free Krajíček–Pudlák DAG Resolution Feasible & Monotone Interpolation, sound Cutting Planes + `≤ 3(n+1)^3` `PHP` refutation separating `CP` from `TreeRes`, & Bonet–Pitassi–Raz cryptographic `Frege` interpolation barrier (`BoundedDepthFregeAndInterpolation`) | Unrelativized `NEXP ⊄ TC^0`, `NP ⊄ P/poly`, `NP/1 ⊄ SIZE(n^k)`, depth-3 `TC^0` lower bounds, and `Frege` / `P ≠ NP` remain open |
| Phase-2 Capstone (`L11`) & Phase-3 Frontier (`L12`: `I12`, `J12`, `K12`) | Unified all `12` Phase-2 modules (`E8`–`H10`) + `GrandBarrierSynthesis` (`22` choice-free separations, full $\Sigma_3^p \to \Sigma_2^p \to S_2^p \to O_2^p \to MA/1 \to NP/1$ ladder, & cross-chokepoint dual walls in `ChokepointFrontierSynthesis`); Ben-David–Ebtehaj (`arXiv:2611.25046`) `HeytingAlgebra SearchIdeal`, `x ∧ ¬x = ⊥ → R ∈ FP`, constructive window dichotomy, `LJ`/`Heyting` soundness, & unconditional `LEM`/`Peirce` failure (`HeytingRefutationLattice`); Hirsch–Volkovich (`TR26-328`/`TR26-250`) `ONP ⊆ OM ⊆ OMIN ∩ O_2^p ∩ S_2^p ∩ P^{prOMA} ∩ ZPP^{ONP}`, `O_2^p ↔ ONP^{prONP}`, ultimate Karp–Lipton collapse into `OM`, & `OM ⊆ P/poly` ceiling (`UltimateKarpLiptonOM`); and Carmosino–Juvekar (`TR26-176`) $KP^t$ ↔ natural proofs/PRFs, Alekseev et al. (`TR26-316`/`TR26-319`) semantic pseudo-reductions, & Hsieh et al. (`2026/1180`) unprovable `EF` ↔ succinct arguments + `Peano` `D1d`/`D6` wiring (`ParallelKtAndWeakProofBarrier`) | Unrelativized `P vs NP`, `NP vs coNP`, `NEXP ⊄ TC^0`, `NP ⊄ P/poly`, and `Frege` lower bounds remain open; Unrelativized superlinear `B_2` lower bounds in `P` remain open |
| Phase-3 Frontier (`L13`: `I13`, `J13`, `K13`, `L13`) | Choice-free `dWPHP →` approx counting, $2^n$-query `RWPHPDecisionTree` lower bound, & stripped-calculus `APX_1 ⊬ rwPHP` (`ProbabilisticBoundedArithmeticAPX1`); concrete `EFDeriv`/`EFProof`, `⟨EF, R⟩` bidirectional `∀Σ_1^b` `TFNP` witnessing (`TR26-109`), Prover–Adversary lifting (`CCC 2026`), `CanonPair(⟨EF, R⟩)`, & constructive $\mathbb{F}_2$ Gaussian `WRP` (`TR26-133`) (`ExtendedFregeTFNPWitnessing`); clocked uniform `InBM_ExpPrMA_Advice1` Ren–Williams $2^n/(c \cdot n)$ framework + choice-free `B_2` `2n-3` / `U_2` `3n-3` / cycle-free `3n` / `IndepParamGateElim` `4n - O(\log n)` (`NearMaxCircuitAndLinearBounds`); and choice-free Korten `AVOID` (`universalTTGen`), Savitch waypoint plasticity, `DetProg` `nKt` asymmetry (`TR26-290`), & top-down `AC^0` Parity (`TR26-221`) (`RangeAvoidanceAndNktAsymmetry`) | Unrelativized `P vs NP`, `NP vs coNP`, `EF` / `Frege` superpolynomial lower bounds, and superlinear `B_2` lower bounds in `P` remain open |
| Level-14 Fidelity & Frontier Additions (`BitLengthTFNPBridge`, `AvoidAndIntuitionisticBounds`, `ConcreteBoundedArithSNARG`, `PV1BoundedArithmetic`, `ExplicitDisperserLinearBounds`, `HeytingFPBinaryBridgeCore`/`HeytingFPBinaryBridge`, `UniversalMachineNKt`, `AC02FregeWRPBarrierCore`/`AC02FregeResXorSim`/`AC02FregeWRPBarrier`, `TreeEvalCatalyticSpace`, `UniformOMCollapseCore`/`UniformOMLattice`/`UniformOMCollapse`, `TextbookHAEquivalence`, `EFTFNPCanonicalPairCore`/`EFTFNPCanonicalPairReflection`/`EFTFNPCanonicalPairSplit`/`EFTFNPCanonicalPair`, `UniformEPrMANearMaxVM`/`Core`/`Shamir`/`Check`/`Kannan`/`Synth`/`Bounds`, `BinarySATCodecCore`/`Forward`/`Reverse`/`Bridge`, `PhysicalTMPrimitives`/`WordVM`/`WordLib`/`TwoBitTape`/`UniversalSim`/`UniversalLevin`/`PPPVerifier`/`ArithmetizedTFNP`, `ClockedAlternation*`, `WilliamsBinaryInstantiation*`, `ClockedGST*`) | Genuine binary bit-length `c * (bitLen x + 2)^k` `BitLengthTFNP_Q4` & 2-query switched `PPP^O` separation (`BitLengthTFNPBridge`); Korten `AVOID` ↔ `E`/`E^{NP}` hard truth-table equivalences, `dWPHP → AVOID`, & intuitionistic circuit-bound refuter extraction (`TR24-083`, `AvoidAndIntuitionisticBounds`); concrete `peanoEFTheory`/`peanoBoundedEFTheory`/`isigma1EFTheory` SNARG equivalences & Krajíček `DD_EF` / `efReflectionKPTController` (`ConcreteBoundedArithSNARG`); `1,504/1,504` choice-free Cook `PV₁` / Cobham `lrn` + `PIND` sequent calculus, Herbrand `RWPHPDecisionTree` extraction, & strict `PV₁(α)`/`APX₁(α) ⊊ APC₁(α)` `rwPHP` separation (`PV1BoundedArithmetic`); assumption-free `InP` `B_2` (`2n-3`) / `U_2` (`3n-5`) linear lower bounds, constructive `𝔽₂` affine dispersers, & `IndepParamGateElim` (`ExplicitDisperserLinearBounds`); bidirectional `WordExpr ↔ BinaryMachine FP` equivalence without `OracleRAM` (`HeytingFPBinaryBridgeCore`/`HeytingFPBinaryBridge`); universal prefix-free `BinaryMachine` `bmKt`/`bmNKt` & `satAssignVerifierBM` (`UniversalMachineNKt`); depth-`6` `AC⁰[2]`-Frege `p`-simulation of `Res(⊕)`, `gridTseitin` separation, `wrpFixedBCNF`, `parity_switching_breakdown`, & `F2PCProof` (`AC02FregeWRPBarrierCore`/`AC02FregeResXorSim`/`AC02FregeWRPBarrier`); Cook–Mertz reversible Lagrange-interpolation catalytic `TreeEval` compiler (`TreeEvalCatalyticSpace`); uniform clocked `BinaryMachine` Hirsch–Volkovich `OM` lattice, Karp–Lipton collapse, & Adleman `P/poly` ceiling (`UniformOMCollapse*`); native intuitionistic `TextbookHA` atop `Foundation` `LJ`/`PeanoMinus` ↔ `OpenHeyting` ↔ `StandardRoot.Heyting` + Friedman $A$-translation + Kleene slash (`TextbookHAEquivalence`); unconditional concrete canonical disjoint NP-pair `concreteEFTFNPCanonPair` for `⟨EF, R⟩`, assumption-free feasible-interpolation equivalence, and choice-free multi-round query-bounded Prover–Adversary lower bounds beyond `PHP` (`EFTFNPCanonicalPair*`); unconditional discharge of `KannanShamirBMRealizable`, clocked `InBM_MA_Advice1` & `InBM_ExpPrMA_Advice1` superpolynomial bounds, unconditional `Σ₃^E` near-max `OracleCircuit` & `B_2` bounds (`2^n / (8n)`), conditional `Σ₂^E` collapse, and `ZMod p` multilinear PRG reconstruction (`UniformEPrMANearMax*`); binary-indexed `satWordBin` ↔ unary-indexed `satWord` clocked `BinaryMachine` / `P/poly` equivalence, crossing bounds, and 8-way `¬InP` synthesis (`BinarySATCodec*`); end-to-end physical two-tape `OracleTapeMachine` arithmetized `Peano`/`Heyting` `TMBitLengthTFNP_Q1..Q4` (`uTMTFNPCode`, `vCodeTMPPP`, linear-step `patchTMWordCode`, and switched `PPP^O` separation, zero `OracleRAM`, `PhysicalTM*`); uniform clocked `BinaryMachine` alternation (`InBM_*`) for `Σ₃^p`, `O₂^p`, `S₂^p`, `Σ₂^p`, constructive single-language Kannan, & Santhanam `MA/1` (`ClockedAlternation*`); zero-assumption-field `binaryMachineWilliamsSystem` + conditional `InBM_NEXP L ∧ ¬ InMultiLayerACC0 L` bridge under `AdmitsSymPlusBatchSAT` (`WilliamsBinaryInstantiation*`); and polynomial-time clocked `BinaryMachine` GST single-formula refuter & upgraded `¬InP satWord` equivalence (`ClockedGST*`) | Unrelativized `P vs NP`, `NP vs coNP`, `EF` / `Frege` lower bounds, and superlinear `B_2` lower bounds in `P` remain open |
| Level-15 Monotone, Derandomization, Bounded Arithmetic & Barriers (`MonotoneKWAndRazborovBarrier`, `HardnessVsRandomnessNW`, `BussS12WitnessingCore`/`BussS12Witnessing`, `AlgebrizationBarrier`, `ImpagliazzoHardcoreCore`/`YaoXORAndImpagliazzoHardcore`, `S12FreeCutEliminationCore`/`S12FreeCutElimination`, `KPTStudentTeacherCore`/`T12PLSCore`/`KPTStudentTeacherAndT12PLS`, `ParisWilkieAC0FregeCore`/`ParisWilkieAC0FregeIndependence`, `BoundedArithmeticCollapseCore`/`Witnessing`/`KPT`/`Theorem`, `RelativizedBoundedArithmeticCore`/`Witnessing`/`KPT`/`Separations`, `AC0FregePHPSwitchingCore`/`PHPKEval`/`PHPLowerBound`, `MachineAlgebrizationCore`/`Barrier`, `BussFregePHPCountingCore`/`PolyProof`, `ProofComplexityGeneratorsCore`/`.`, `EFReflectionPrincipleCore`/`.`, `ExtendedAndSubstitutionFregeCore`/`Basis`/`SFToEF`/`Equiv`, `SecondOrderPSpaceExpArithCore`/`Definability`/`.`, `QuantifiedFregeGCore`/`G0AndG1Star`/`GEquiv`, `PV1ToExtendedFregeCore`/`Axioms`/`VectorAlgebra`/`Congruence`/`EqAxioms`/`Translation`, `SecondOrderBoundedArithCore`/`Calculi`/`Inclusions`/`CarrySave`/`Counting`/`Witnessing`/`WitnessingV1`/`Hierarchy`, `ProofAutomatabilityCore`/`EFAutomatabilityBarrier`/`DAGResolutionWordCore`/`DAGResolutionVerifier`/`RRefReflectionCore`/`RRefWidthLowerBound`/`RRefExponentialLowerBound`/`BinarySATToCanonicalCNF`/`ResolutionAutomatabilityHardness`) | Erdős–Rado Sunflower Lemma (`ℓ!(p-1)^ℓ`), Razborov/Alon–Boppana $2^{\Omega(n^{1/8})}$ & superpolynomial monotone `CLIQUE` circuit lower bound, choice-free Karchmer–Wigderson communication-depth vs monotone formula-depth equivalence (`kw_monotone_depth_iff`), `DAGRes` `cliqueColoringSplitCNF` lower bound, & negation barrier (`MonotoneKWAndRazborovBarrier`); Nisan–Wigderson algebraic/greedy `(ℓ, a)`-designs, finite-counting Yao hybrid reconstruction, `prBPP` derandomization + Korten `AVOID`, & bidirectional CAPP/hitting-set converse (`HardnessVsRandomnessNW`); Buss (1986) syntactic `S¹₂`/`IS¹₂` (`LKB`/`LJB`), 23-rule `Σᵇ₁` witnessing (`s12_sigma1b_witnessing_pv1`), `∀Σᵇ₁`-conservativity over `PV₁`, `PV₁ → BinaryMachine` `BMPolyTimeFn` compilation, & syntactic `IS¹₂` discharge of `AvoidAndIntuitionisticBounds` (`BussS12Witnessing*`); Aaronson–Wigderson algebrization barrier (`AlgebrizationBarrier`) and machine-grounded upgrade over fixed Bertrand prime `algPrime n` + clocked `AlgOracleMachine`/`AlgOracleCircuit` (`NP^O ⊄ P^Õ/poly`, `coNP^O ⊄ P^Õ/poly`, clocked `Sumcheck`, `MachineAlgebrization*`); constructive Impagliazzo Hardcore Lemma + Yao XOR Lemma + Goldreich–Levin Parseval list-decoding (`ImpagliazzoHardcoreCore`, `YaoXORAndImpagliazzoHardcore`); unrestricted Gentzen–Buss free-cut elimination + Parikh's (1971) Bounding Theorem + unrestricted Buss witnessing (`S12FreeCutElimination*`); `PV₁` `KPT` witnessing + `T¹₂` ↔ `PLS` (`KPTStudentTeacherCore`, `T12PLSCore`, `KPTStudentTeacherAndT12PLS`); Paris–Wilkie `V⁰` → `AC⁰`-Frege, `V⁰` `Σ^B_1` witnessing, & `V⁰ ⊊ V⁰[2]` (`ParisWilkieAC0Frege*`); `T¹₂ ⊆ S²₂`, `S²₂ ↔ FP^{NP}`, & KPT collapse (`BoundedArithmeticCollapse*`); relativized `V⁰(α) ⊊ PV₁(α) ⊊ S¹₂(α) ⊊ T¹₂(α)` + `S¹₂(α) ⊬ {PHP, WPHP, EndOfLine}` (`RelativizedBoundedArithmetic*`); exponential `AC⁰`-Frege `PHP_n` lower bound + `V⁰ ⊬ PHP` (`AC0FregePHP*`); Buss polynomial-size Frege `PHP_n` refutation (`≤ 2^49·(n+2)^19`) + `AC⁰`-Frege `⊊_p` Frege (`BussFregePHP*`); Krajíček–Razborov proof complexity generators (`τ(g)`, `gameCNF`, `dWPHP` ↔ `AVOID` ↔ `KPT`, `ProofComplexityGenerators*`); Cook (1975) / Krajíček–Pudlák (1989) propositional reflection `RFN(P)`, `O((n+m+2)^3)` `EF` self-reflection, `EF` `p`-simulation ↔ `HasPolyRfn`, & unconditional `EFIsPOptimal ↔ EFProvesAllSoundRfn` (`EFReflectionPrinciple*`); Cook–Reckhow (1979) Frege rule-set/basis invariance, `EF ≡_p SF₀₁ ≡_p SF` (Dowd 1985 / Krajíček–Pudlák 1989), & Circuit Frege `EF ≡_p CF` (`ExtendedAndSubstitutionFrege*`); Buss (1986) second-order bounded arithmetic `V¹ ⊆ U¹₂ ⊆ V¹₂` (`P`/`PSPACE`/`EXP`), `TQBF` & Savitch definability, `U¹₂ → G` translation, & `V¹ = U¹₂ ⇒ P = PSPACE` / `U¹₂ = V¹₂ ⇒ PSPACE = EXP` (`SecondOrderPSpaceExpArith*`); and Krajíček–Pudlák (1990) quantified propositional calculi `G`/`G_i`/`G_i^*`, `G_0 ≡_p Frege`, `G_1^* ≡_p EF`, & propositional `Σ^q_1-PIND`/binary-doubling `IND` compilers (`QuantifiedFregeG*`); and Cook (1975) `PV₁ → EF` propositional translation (`translateSeq_tautology_iff`, `pv1_proof_translates_to_poly_ef`, `ef_superpoly_lower_bound_implies_pv1_unprovable`, `PV1ToExtendedFrege*`); and Cook–Nguyen (2010) second-order bounded reverse mathematics `V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹` ↔ `AC⁰ ⊊ TC⁰ ⊆ NC¹ ⊆ P`, carry-save `VTC⁰ ⊆ VNC¹`, `VTC⁰` `PARITY`/`MAJ`/`PHP_n`, constructive `Σ^B_1` witnessing, & collapse corollaries (`SecondOrderBoundedArith*`); and Krajíček–Pudlák (1998) `EF` weak-automatability barriers & Atserias–Müller (2020) `Ref(F, s)` polynomial-time `NP`-hardness of automating `DAGRes` (`ProofAutomatability*`, `RRef*`, `ResolutionAutomatabilityHardness`) | General non-monotone `CLIQUE` superpolynomial circuit lower bounds, unconditional `P = BPP`, `FP ≠ PLS`, `P = PSPACE = EXP`, `EF` `p`-optimality, `Frege` / `EF` / `G` superpolynomial lower bounds, and unrelativized `P vs NP` remain open |
| Level-16 TFNP Lattice, `APC₁`, Unprovability, Cutting Planes, Random Forcing, Modular Arithmetic, `IPV^ω`, Consistency Bounds, Arbitrary-Level Hierarchy, Algebraic Natural Proofs, Log-Depth Frege, Meta-Complexity, Implicit `FP`, Monotone Algebraic Complexity, Ideal Proof System, Sherali–Adams / `LS`, Nonelementary `LK` Cut-Elimination, Chvátal–Gomory Rank, Müller–Pich Constructive Lower Bounds, QBF Resolution Proof Complexity, `TC⁰`-Frege, Prover–Liar Frege Games, Regular Resolution Ordering Hierarchy, Soft Linear Logic, Affine Relativization Barrier, Extended Resolution / Clausal Interference, OBDD Proof Complexity, Hofmann `LFPL`, Tree-vs-DAG `CP` / `Res(⊕)`, ABSRW Proof-Complexity Generators, Arbitrary-Field `NS`/`PC`/`PCR` `PHP_n^m`, Stabbing Planes, QBF `C-Frege + ∀-red` Genuine Transfer, & Elementary Linear Logic `ELL2 = ELEMENTARY`, & Bounded-Degree `Tseitin` / `AC⁰[p]`-Frege Hierarchy, Colored `PLS` & Relativized `T²₂` Separation, Bounded Linear Logic `BLL2 = FP`, `NP`-Hardness of Automating Cutting Planes, Blackboard `CP`/`PCR` Space, `NP`-Hardness of Automating `NS`/`PCR`, `Res(k)` Hierarchy / Automatability, Diffie–Hellman Frege Non-Interpolation, Intuitionistic vs. Classical Frege, Weak `BPHP` / Semantic Cutting Planes, Light Linear Logic `LLL2 = FP`, & Hirsch `OUP`/`OUH` Uniform Synthesis, Complete 6-System QBF `LD-Q-Res`/`IR-calc`/`IR(M)-calc` Lattice, `RSUV` Isomorphism, `VTC⁰ ↔ PKT` / `VNC¹ ↔ Frege` Correspondence, `S¹₂/T¹₂ → G` Proof Compilers, & Arbitrary-Level `V^i ↔ G_i ↔ Σ^p_i` Hierarchy (`TFNPSubclassesCore`/`TFNPBoundedArithLattice`, `APC1ApproxCountingCore`/`APC1RandomizedComplexity`, `RazborovUnprovabilityCore`/`RazborovUnprovabilityBarrier`, `PudlakRealMonotoneCore`/`PudlakCuttingPlanesLowerBound`, `KrajicekRandomForcingCore`/`KrajicekRandomForcingModels`, `ModularBoundedArithCore`/`ModularBoundedArithSeparations`, `CookUrquhartPVOmegaCore`/`CookUrquhartIPVOmegaRealizability`, `WilkieParisExpIndependence`/`PudlakFinitisticConsistencyBounds`, `BoundedArithHierarchyCore`/`Witnessing`/`PLSWitnessing`/`Conservativity`, `AlgebraicNaturalProofsCore`/`Barrier`, `FregeTreeAndDepthCore`/`SpiraFormulaBalancing`/`FregeTreeAndLogDepthEquiv`, `PichSanthanamUnprovCore`/`MetaComplexity`, `BellantoniCookSafeRecCore`/`FPCharacterization`, `MonotoneAlgebraicCore`/`JerrumSnirMonotoneSeparations`, `IdealProofSystemCore`/`Simulations`/`AndValiant`, `SheraliAdamsCore`/`PHPLowerBound`, `HerbrandAndCutFreeLKCore`/`StatmanOrevkovNonelementarySpeedup`, `ChvatalGomoryRankCore`/`Bounds`, `MullerPichProvableLBCore`/`BoundedArithPhaseTransition`, `QBFProofComplexityCore`/`StrategyLowerBounds`/`StrategyAndSeparations`, `TC0FregeCore`/`ParitySim`/`Simulations`, `BussPudlakLiarGameCore`/`GameToFrege`/`FregeGameEquiv`, `RegularResAndROBP`/`OrderingPrincipleSeparation`/`RegularVsDAGResolution`, `SoftLinearLogicCore`/`Norm`/`Complete`/`Tokens`/`Sound`/`FPEquiv`, `AffineRelativizationCore`/`AffineOracleMachines`/`AffineRelativizationBarrier`, `ExtendedResAndPRCore`/`ExtendedResEquivEF`/`PRSimulatesInER`/`PRWithoutNewVarsEquiv`, `OBDDProofSystemCore`/`FeasibleInterpolation`/`UnaryCCRefutation`/`ReorderingSeparations`, `HofmannLFPLCore`/`HeapSemantics`/`CostAndMachine`/`Characterization`, `TreeCPCommunicationCore`/`DensityCore`/`VsDAGCP`/`ResXorLinearAlgebraCore`/`TreeResXorAndAtlas`, `ABSRWGeneratorCore`/`BoundaryExpansion`/`AC02UpperBounds`/`AC0PHPLowerBounds`/`GeneratorLowerBounds`, `PolynomialCalculusPHPCore`/`PigeonDanceReduction`/`RazborovPCPHPLowerBound`, `StabbingPlanesCore`/`TseitinAndPHP`/`LowerBounds`, `QBFFregeStrategyCore`/`ParitySeparation`/`AC0Compile`/`HierarchySim`/`CircuitStrategy`/`ReverseTransfer`/`GenuineTransfer`, `ElementaryLinearLogicCore`/`Confluence`/`Norm`/`Combinators`/`Complete`/`SoundnessCore`/`Soundness`/`RoundStep`/`Equiv`, `AC0FregeTseitinCore`/`Separations`, `ModularFregeCore`/`Translation`/`ParisWilkie`/`Refutations`/`Separations`/`XorFlatCore`/`GridRefutation`/`GridAssembly`/`Hierarchy`, `ColoredPLSAndT22Core`/`Sigma2bNormalForm`/`SeqCPLSCombinators`/`SeqCPLSPi1AndInd`/`SeqCPLSQuantifiers`/`T22WitnessingCPLS`/`RelativizedT12PLSWitnessing`/`RelativizedS22AndT22Calculi`/`RelativizedT12VsT22Separation`, `BoundedLinearLogicCore`/`SubjectReduction`/`Norm`/`Complete`/`Strategy`/`Tokens`/`Confluence`/`Sound`/`FPEquiv`, `CuttingPlanesWordArith`/`CuttingPlanesVerifierCore`/`SimplexDAGLiftingCore`/`RRefWidth2Proof`/`GKMPDagLiftingAndRRefLB`/`CuttingPlanesAutomatabilityHardness`, `BlackboardProofSpaceCore`/`BlackboardSpaceSimulations`/`GalesiPudlakThapenCPSpace`/`GalesiKolodziejczykThapenPCRSpace`/`PCRShadowLocalityAndMatching`/`AlgebraicVsSemiAlgebraicSpaceAtlas`, `AlgebraicProofCore`/`Simulations`/`BlockLifting`/`F2PolyWordCore`/`PCRVerifier`/`ProofVerifiers`/`TreeRefFormulaAndSatUB`/`TreeRefAndBlockDegreeLB`/`AlgebraicAutomatabilityHardness`, `ResKCoreAndHierarchy`/`SwitchingCore`/`SwitchingAndSeparations`/`VerifierCore`/`GarlikFormulaAndUB`/`GarlikPluckingCore`/`GarlikRRefLB`/`AutomatabilityHardness`, `LongDistanceQResCore`/`IRCalcCore`/`IRMCalcCore`/`IRMStrategyExtraction`/`IRMRoundInv`/`IRMCircuitExtraction`/`IRMStrategySoundness`/`QBFExpansionAndLDQResBounds`/`QBFKBKFAndIRCalcBounds`/`QBFKBKFLqCore`/`QBFKBKFLqLowerBound`/`QBFIRCalcKBKFLowerBound`/`QBFLatticeCompleteSeparations`, `RSUVIsomorphismCore`/`RSUVSOOps`/`RSUVS11AndS12Calculi`/`RSUVPV1LrnExistenceCore`/`RSUVPV1ExistenceV1`/`RSUVPV1FuncGraphV1`/`RSUVV1ForwardCompiler`/`RSUVS12BasicAxToV1`/`RSUVS12ToV1Compiler`/`RSUVS12ProofToV1`/`RSUVLevel1Compiler`/`RSUVLevel1S12Compiler`/`RSUVLevel1Biinterpret`/`RSUVBoundedArithEquiv`/`RSUVCrossSortTransfers`, `VTC0ToTC0FregeCore`..`VTC0AndVNC1FregeReflection`, `S12ToG1StarCircuitCore`..`S12AndT12ToGProofCompiler`, `SecondOrderPHHierarchyCore`..`ViCollapseAndPHSeparation`) | Syntactic `TFNP` subclass lattice (`PLS`, `PPAD`, `PPA`, `PPP`, `PWPP`, `CLS`) + all 6 bidirectional bounded-arithmetic equivalences (`T¹₂ ↔ PLS`, `PV₁+EoL ↔ PPAD`, `PV₁+Lonely ↔ PPA`, `PV₁+PHP ↔ PPP`, `PV₁+WPHP ↔ PWPP`, `PV₁+EOPL ↔ CLS`) & relativized `S¹₂(α)` separations (`TFNP*`); Jeřábek `APC₁` (`PV₁ + dWPHP`) approximate counting, Chernoff majority amplification, Adleman `BPP/poly`, Sipser–Gács–Lautemann `BPP ⊆ Σ₂ᵖ ∩ Π₂ᵖ`, & NW derandomization (`APC1*`); Razborov/Pich unprovability of circuit lower bounds under PRFs and relativized `S¹₂(α)` windows + `four_barriers_p_vs_np_grand_synthesis` (`RazborovUnprovability*`); Pudlák (1997) monotone real circuit feasible interpolation + sunflower plucking over `ℚ` yielding `2^{Ω(n^{1/8})}` `CP` `Clique–Coloring` lower bound + `O(n^3)` `CP` `PHP_n` (`Pudlak*`); Krajíček (2011) *Forcing with Random Variables* (`K(F)` Boolean-valued `PV₁`/`S¹₂` models, pure-`Nat` Birthday/Bernoulli bounds, random-oracle `S¹₂(α) ⊬ {WPHP, PHP, dWPHP}`, & `K(F)/U` Łoś ultrafilter quotient, `KrajicekRandomForcing*`); Cook–Nguyen / Smolensky modular bounded arithmetic `V⁰[p]`, `AC⁰[p]` `Σ^B_1`-witnessing, `MOD_q ∉ AC⁰[p]` (`p ≠ q`), `MAJ ∉ AC⁰[p]`, unconditional `V⁰[p] ⊬ {MOD_q, MAJ}`, & strict chain `V⁰ ⊊ V⁰[2] ⊊ VTC⁰` (`ModularBoundedArith*`); Cook–Urquhart (1993) higher-type `PV^ω`/`IPV^ω` modified/`q`-realizability, Gödel Dialectica `D`-interpretation (`IPV^ω + MP + IP_ef + AC-FT`), feasible disjunction/existence properties (`BinaryMachine` `BMPolyTimeFn`), & `HA` unification (`CookUrquhart*`); Wilkie–Paris `S¹₂/S₂ ⊬ Exp`, `S¹₂ ⊊ S¹₂+Exp`, cut vs cut-free exponential speedup, Pudlák `Ω(n)` finitistic consistency bounds `Con_T(n)`, & Gödel–Pudlák exponential speedup (`WilkieParisExpIndependence`, `PudlakFinitisticConsistencyBounds`); Buss–Krajíček arbitrary-level `Sⁱ₂ ⊆ Tⁱ₂ ⊆ Sⁱ⁺¹₂`, `Sⁱ₂ ↔ FP^{Σᵖ_{i-1}}`, `Tⁱ₂ ↔ PLS^{Σᵖ_{i-1}}`, Buss 1990 `∀Σᵢ₊₁ᵇ`-conservativity, & arbitrary-level KPT collapses (`BoundedArithHierarchy*`); Forbes–Shpilka–Volk / Grochow–Kumar–Saks–Saraf algebraic natural proofs barrier, partial-derivative/partition-matrix rank lower bounds, `birdDetDAG`, `ZMod p` Schwartz–Zippel density, evasion, & five-barriers synthesis (`AlgebraicNaturalProofs*`); Krajíček `TreeFrege ≡_p DAGFrege`, Spira / Bonet–Buss formula balancing `O(log S)`-depth `NC¹`-Frege `≡_p` Frege, & `AC⁰`-Frege vs `NC¹`-Frege `PHP_n` bridge (`FregeTreeAndDepthCore`, `SpiraFormulaBalancing`, `FregeTreeAndLogDepthEquiv`); Pich–Santhanam / Krajíček–Oliveira `PV₁`/`APC₁` fixed-function & `NP ⊄ P/poly` unprovability, `KPT` learning/EQ-learning, NW `SubexpPRG` derandomization, `EF`/`⟨EF, R⟩` `tt(f, G)` bridge, & `MCSP`/`bmKt` meta-complexity (`PichSanthanam*`); and Bellantoni–Cook safe recursion on notation `BC` & Leivant `RamifiedRec` implicit `FP` characterization (`BC ↔ PV₁ ↔ BMPolyTimeFn`) without explicit bounds or smash (`BellantoniCook*`); Jerrum–Snir balanced rectangle decomposition, Tutte directed matrix-tree / Bird determinant circuit, & unconditional `mVP ⊊ mVNP` + `mVP ⊊ VP` algebraic separations (`MonotoneAlgebraicCore`, `JerrumSnirMonotoneSeparations`); and Grochow–Pitassi Ideal Proof System `IPS`/`IPS_LIN`, unconditional soundness, `p`-simulations of `NS`/`𝔽₂`-PC/`EF`/Hilbert `Frege`/Gentzen `PK`, explicit `O(n^3)` `IPS` `PHP_n` refutation, strict `p`-dominance over `TreeRes`/`DAGRes`/`AC⁰-Frege`, Ryser `Permanent ∈ VNP`, & `canonicalIPSVNPFamily` `IPS`-to-`VP ≠ VNP` bridge (`IdealProofSystem*`); Sherali–Adams `SA`, PSD-free `LS`, & `TreeSAProof`, weak LP duality, `DAGRes ≤_p SA`, exact `SA` degree `n` / `LS` rounds `≥ n - 1` / `2^{n-1}` `SA^*` lower bounds on `PHP_n`, & `O(n^3)` `CP` separation (`SheraliAdams*`); and `100%` choice-free `[propext, Quot.sound]` Syntactic Herbrand's Theorem & Statman–Orevkov unconditional `Tower(n)` nonelementary cut-elimination speedup in first-order `LK` (`HerbrandAndCutFreeLKCore`, `StatmanOrevkovNonelementarySpeedup`); Chvátal–Gomory `CGClosure` ↔ `cpDivisionDepth`, `≤ n`-round completeness, BOGHMP Protection Lemma, exact `n - 1` `allCubeCNF`/`unsatParityCNF`, `Ω(|E|)` Expander Tseitin & `Ω(log n)` Clique vs `O(log n)` `PHP_n` `CG`-rank (`ChvatalGomoryRank*`); and Razborov / Müller–Pich feasibly constructive `PV₁`/`APC₁` proofs of `AC⁰` `PARITY` & Monotone `CLIQUE` lower bounds, `BMPolyTimeFn` refuters, non-PRF evasion, & sharp natural-proofs phase transition at `Depth-3 TC⁰` / `P/poly` (`MullerPich*`); and QBF resolution calculi `Q-Res`, `QU-Res`, & `∀Exp+Res`, constructive Skolem–Herbrand game duality, `AC⁰`/decision-tree strategy extraction, unconditional `QParity_n`/`QPrefixParity_n`/`Eq_n` exponential lower bounds, `Q-Res ⋈ ∀Exp+Res` (`JMS_n`), `Q-Res ⊊_p QU-Res` (`KBKF_n`), & `SplitCNF`/`TQBF` bridges (`QBF*`); and Maciel–Pitassi / Cook–Nguyen threshold-gate `TC⁰`-Frege `PKT`, depth-`1` `O(n^{11})` `PHP_n`, `p`-simulations of `AC⁰[2]`-Frege / `Res(⊕)` / `CP`, `DAGRes ⊊_p AC⁰-Frege ⊊_p TC⁰-Frege ≤_p Frege`, & `gridTseitin` (`TC0Frege*`); and Buss–Pudlák Prover–Liar games characterizing `TreeFrege` (`O(log S)` rounds), `DAGFrege`, & `AC⁰`-Frege, asymmetric weighted lower bounds (`2^W`), & unconditional `PHP_n` game depth separation (`BussPudlak*`); and Regular Resolution ↔ `SearchROBP` exact equivalence, Total Ordering `GT_n` (`TreeRes ⊊_p RegularRes`), AJPU guarded `GT'_n` (`RegularRes ⊊_p DAGRes`), & three-tier Resolution hierarchy (`RegularRes*`); and Lafont (2004) second-order Soft Linear Logic (`SLL2`) subject reduction, polynomial strong normalization, exponential digging obstruction, & exact `SLL2 ↔ BMPolyTimeFn` (`FP`) characterization (`SoftLinearLogic*`); and Aaronson–Wigderson (2009) Affine Relativization (`IsAffineOracle`, `affineExt` invariance under `AffineMap`), subsuming BGS & linear algebrization, affine-invariant Sumcheck, positive/negative affine oracles (`NP = P`, `NP ⊄ P/poly`, `coNP ⊄ NP`), non-affine white-box evasion, & six-barriers synthesis (`Affine*`); and Tseitin (1968) / Heule–Biere–Wetzler (2017) / Kiesl–Rebola-Pardo–Heule (2018) `DAGRes ≡_p RUP ≤_p RAT ≤_p SPR ≤_p PR`, `ER ≡_p EF`, `PR ≤_p ER`, explicit `(n+1)^3`-line `PHP_n` `PR` refutation without new variables, & effective `PR ≡_p ER ≡_p EF` (`ExtendedRes*`, `PR*`); and Atserias–Kolaitis–Vardi / Krajíček / Buss–Itsykson–Knop–Sokolov OBDD proof systems `OBDD(∧)`/`OBDD(∧, ∃)`/`OBDD(∧, ∃, reorder)` (`OBDDProj ⊊_p` / `⋈` `DAGRes`, monotone `Clique–Coloring`, `UnaryCC`, & dynamic reordering separations, `OBDD*`); and Hofmann (1999/2003) affine diamond `LFPL` (`lfpl_zero_allocation_invariant`, `LFPL₁ ↔ BM_FP` / `inBCFunc` vs. higher-order `≥ 2^n` stepping-up & `DTIME(2^{O(n)})`, `HofmannLFPL*`); and Impagliazzo–Pitassi–Urquhart (1994) & Itsykson–Sokolov (2020) Tree-vs-DAG phase transition (`TreeCP ⊊_p DAG-CP`, `TreeCP ⋈_p DAGRes`, `TreeRes(⊕) ⊊_p DAG-Res(⊕)`, `pebMaj3CNF`, `master_tree_vs_dag_phase_transition_atlas`, `TreeCP*`/`TreeResXorAndAtlas`); and Alekhnovich–Ben-Sasson–Razborov–Wigderson (2000/2002) unconditional proof-complexity generator `HardFor` lower bounds (`explicitExpanderMat_boundary_expander`, `unconditional_hardFor_{dagRes,regularRes,treeRes}`, `explicitABSRWGen` `AC⁰[2]`-Frege upper bound vs. `phpPCGen` `AC⁰`-Frege LB, & `iterTauCNF` stretch amplification, `ABSRW*`); and Razborov (1998) / Impagliazzo–Pudlák–Sgall (1999) arbitrary-field `[Field F]` `NS`/`PC`/`PCR` `> n/2` degree & `2^{Ω(n)}` monomial-size `FPHP_n^m`/`PHP_n^m` LBs + unconditional `NS_F, PC_F ⊊_p IPS_LIN_F` (`PolynomialCalculusPHPCore`/`PigeonDanceReduction`/`RazborovPCPHPLowerBound`); and Beame–Fleming–Impagliazzo–Kolokolova–Pankratov–Pitassi–Robere (2018/2022) Stabbing Planes (`SP` ≡_p `Tree-Like R(CP)`, `DAG-CP ≤_p SP`, `Unary-SP ≤_p TC⁰-Frege`, poly `PHP_n` / quasipoly `Tseitin`, `DAGRes ⊊_p SP`, `RealCommProtocol` extraction, `Clique–Coloring` & tight `n-1` depth LBs, `StabbingPlanes*`); and Beyersdorff–Bonacina–Chew–Pich (2016/2020) QBF `C-Frege + ∀-red` (`AC⁰-Frege+∀red ⊊_p TC⁰-Frege+∀red` on `QParity_n`, `AC⁰`/`P/poly` strategy extraction, & exact BBCP `qef_superpoly_iff_ef_hard_or_strategy_not_in_ppoly` dichotomy, `QBFFrege*`); and Girard (1998) / Danos–Joinet (2003) second-order Elementary Linear Logic (`ELL2`, zero dereliction/digging, box-depth cut-elimination `≤ iterExp d (poly(S))`, `Tower(n)` blowup, & exact `ELL2 = BMElementaryFn` equivalence, `ElementaryLinearLogic*`); and Ben-Sasson (2002) / Urquhart (1987) / Maciel–Pitassi (1998) / Krajíček (1995) bounded-degree `Tseitin` lower bounds for `AC⁰`-Frege, depth-`6` `gridTseitin` (`DAGRes ⊊_p AC⁰-Frege ⊊_p AC⁰[2]-Frege`), general `AC⁰[p]`-Frege `V⁰[p]` translation, & `p ≠ q` incomparability (`AC0FregeTseitin*`, `ModularFrege*`); and Krajíček–Skelley–Thapen (2007) Colored `PLS` (`CPLS`), `S²₂ ⊢ LogCPLS`, bidirectional `T²₂ ↔ PV₁ + CPLS`, & unconditional relativized `V⁰(α) ⊊ PV₁(α) ⊊ S¹₂(α) ⊊ T¹₂(α) (⊆ S²₂(α)) ⊊ T²₂(α)` separations (`ColoredPLSAndT22Core`, `SeqCPLS*`, `T22WitnessingCPLS`, `Relativized*`); and Girard–Scedrov–Scott (1992) second-order Bounded Linear Logic (`BLL2`, resource-polynomial `!_p A`, safe dereliction/digging inside `FP`, & `BLL2 = SLL2 = FP` vs `ELL2 = ELEMENTARY`, `BoundedLinearLogic*`); and Göös–Koroth–Mertz–Pitassi (2020) `NP`-hardness of automating Cutting Planes (`CorePolyTimeFn` `cpVerifier`, `TriangleDAG`/`MultiSimplexDAG` lifting of `rrefCNF`, YES/NO `gkmpLiftedRRef` bounds, & `automating_cp_is_np_hard`, `CuttingPlanes*`/`SimplexDAGLiftingCore`/`RRefWidth2Proof`/`GKMPDagLiftingAndRRefLB`); and Galesi–Pudlák–Thapen / GKT25 blackboard proof-space complexity (`≤ 5` `CP` line space, GKT quadratic width–space, `Ω(n)` `PCR` space, `O(1)` `CP` vs `Ω(n)` `PCR`/`Res`, `Blackboard*`/`Galesi*`/`PCRShadow*`/`AlgebraicVsSemiAlgebraicSpaceAtlas`); and dRGNPRS (2021) `NP`-hardness of automating `NS` and `PC`/`PCR` (`treeRefCNF` YES/NO bounds, `automating_{ns,pcr}_is_np_hard`, `AlgebraicProof*`/`AlgebraicF2PolyWordCore`/`TreeRef*`/`AlgebraicAutomatabilityHardness`); and SBI / Garlík (2024) `k`-DNF Resolution hierarchy (`Res(1) ⊊_p ... ⊊_p Res(k) ⊊_p AC⁰-Frege`) & `automating_resK_is_np_hard` (`ResK*`); and Bonet–Pitassi–Raz (2000) / Krajíček–Pudlák (1998) Diffie–Hellman cryptographic non-interpolation barrier (`dhSplitCNF` poly-size `DAGFrege`/`TreeFrege`/`NC¹`-Frege refutations, `bonet_pitassi_raz_{frege,treeFrege,nc1_frege}_non_interpolation_barrier`, & `feasible_interpolation_horizon_grand_synthesis`, `BonetPitassiRaz*`); and Hrubeš (`2007`) / Jeřábek (`2009`/`2025`) `2^{n^{Ω(1)}}` `NM_→`/`IPC_→`/`IPC-Frege`/`IPC-EF` lower bounds via Aczel `P`-slash monotone interpolation, polynomial `ClassicalFrege` `Φ_{n,k}`, & `ipcFrege_strictly_p_dominated_by_classicalFrege` (`excluded_middle_exponential_speedup_atlas`); and Hrubeš–Pudlák (2017/2018) & Filmus–Hrubeš–Lauria (2016) `BPHP_n^M` `CP` exponential LB, `O(log N)`-width `CP ⊊_p Frege / EF`, & `CP ⊊_p SemCP` (`cp_strictly_p_dominated_by_semCP`, `FHL16SeparationAndKSemCP`, `LightLinearLogicCore`/`Norm`/`Confluence`/`PhaseA`/`PhaseB`/`Bound`/`ExpSep`/`Complete`/`Strat`/`Tokens`/`Sound`/`SoundStep`/`SoundBridge`/`PolyClock`/`FPEquivCore`/`Extract`/`FPEquiv`, `UniformOUPCore`/`UniformOUHHierarchy`/`Collapse`/`MainTheorems`/`TallyCollapse`/`TallyClosure`/`CanonicalCollapse`/`CanonicalOptP`/`CanonicalEquiv`/`LooseOptP`/`LooseOptPSound`/`LooseCollapse`/`LooseEvaluators`/`LooseTreeExtract`/`LooseEvalTrees`/`LooseCertStep`/`LooseCertCompile`/`LooseMain`/`LooseDecide`/`Synth`/`KarpLipton`); and Beyersdorff–Chew–Janota / Balabanov–Jiang / Egly–Lonsing–Oetsch complete 6-system QBF resolution–expansion lattice (`Q-Res`, `QU-Res`, `LD-Q-Res`, `∀Exp+Res`, `IR-calc`, `IR(M)-calc`): strategy extraction & soundness, all `p`-simulations, strict dominations (`Q-Res ⊊_p {QU-Res, LD-Q-Res, IR-calc}`, `∀Exp+Res ⊊_p IR-calc`, `{IR-calc, LD-Q-Res} ⊊_p IR(M)-calc`), all six incomparabilities (`QU-Res ⋈_p {LD-Q-Res, ∀Exp+Res, IR-calc}`, `LD-Q-Res ⋈_p {∀Exp+Res, IR-calc}`), `O(n^3)` `irmCalc_kbkf_poly_refutation`, & `qbf_resolution_expansion_complete_lattice_atlas` (`LongDistanceQResCore`/`IRCalcCore`/`IRMCalcCore`/`IRMStrategy*`/`IRMRoundInv`/`IRMCircuitExtraction`/`QBFExpansionAndLDQResBounds`/`QBFKBKF*`/`QBFIRCalcKBKFLowerBound`/`QBFLatticeCompleteSeparations`); and Takeuti/Razborov/Cook–Nguyen `RSUV` isomorphism `V⁰ ≃_{RSUV} S¹₁`, `V¹ ≃_{RSUV} S¹₂`, `S¹₁ ⊊ S¹₂`, & `V¹` `BinaryMachine` witnessing (`v0_rsuv_iff_s11`, `v1_rsuv_biinterpretable_s12`, `s11_strictly_below_s12`, `v1_string_witnessing_bm_fp`, `RSUV*`); and Cook–Nguyen `VTC⁰ ↔ PKT` & `VNC¹ ↔ Frege` translations & reflection (`vtc0_proof_translates_to_poly_pkt`, `vnc1_proof_translates_to_poly_frege`, `vtc0_proves_pkt_reflection`, `vnc1_proves_frege_reflection`, `cook_nguyen_vtc0_vnc1_propositional_correspondence_atlas`); and Krajíček–Pudlák (1990) recursive `S¹₂ → G_1* ≡_p EF` & `T¹₂ → G_1 ≤_p G_2*` proof compilers (`s12_proof_compiles_to_poly_g1Star`, `s12_proof_compiles_to_poly_ef`, `t12_proof_compiles_to_poly_g1`, `t12_proof_compiles_to_poly_g2Star`, `s12_t12_quantified_frege_translation_atlas`); and Krajíček–Pudlák–Takeuti (1991) arbitrary-level `V^i ↔ G_i / G_i^* ↔ Σ^p_i` hierarchy, `V^i = V^{i+1} ⇒ PH ⊆ Σ^p_{i+1}` collapses (`i ≥ 2`), & strict `V^i` hierarchy under non-collapsing `PH` (`vi_proof_translates_to_poly_gi`, `vi_eq_v_succ_implies_ph_collapse`, `ph_proper_implies_vi_strict_hierarchy`, `second_order_vi_gi_ph_grand_atlas`) | Generic/relativized PRF unprovability vs fixed-function unprovability without feasible interpolation, unrelativized `P = BPP`, `VP ≠ VNP`, superpolynomial `IPS` / `EF` / `Frege` lower bounds, and `P vs NP` remain open |
| Level-17 Monotone `NC` Lifting, Non-Monotone `KRW` Composition, `APC₂`/Stockmeyer Higher Counting, Restricted `IPS_LIN`, `GMWW18`/Dinur–Meir `KRW` Depth, `CDCL+Restarts` / Pool Resolution, `SA` / `SoS` Trade-Offs & O'Donnell Bit Complexity, Disjoint `NP` Pairs / GSSZ / Finite Consistency, Raz Multilinear Formula Lower Bounds, DAG-Like `GGKS` Communication Lifting, Pich `V⁰`/`VTC⁰`/`VNC¹` Unprovability, Strict Infinite `AC⁰`-Frege Depth Hierarchy, Algebraic Depth Reduction / Depth-3 & Depth-4 Chasms, Existential Pebble Games / Atserias–Dalmau Width / Berkholz Hardness, Boundary-Expander `k`-CNFs / `BSW` / Alekhnovich–Razborov `PC`, Propositional Ramsey / Pudlák–Thapen `TFNP`, Asymmetric Prover–Delayer / `LNP` / Riis Gap, Lovász–Schrijver `LS₊` PSD Lift-and-Project, Soltys–Cook Matrix Identities / `LA`, `FLNRT` Frege Formula / Total Space, Cook–Nguyen `VL`/`VNL`/`VNC²` Lattice, Impagliazzo–Bogdanov–Trevisan–Hirahara Average-Case / `GapKt`, Resolution Automatability Algorithms / `W[P]`, Nordström–Bonacina Resolution Time–Space & Total Space, BBR94 Composite-Modulus `ACC⁰[m]`, BBH Semantic QBF Cost / Capacity, Buss `BFVP ∈ ALOGTIME = NC¹`, Kabanets–Impagliazzo `PIT` Derandomization, Karchmer–Wigderson `Θ(log² N)` `STCONN` Depth, Relativized Buss `S^i_2(α) ⊊ T^i_2(α) ⊊ S^{i+1}_2(α)` Hierarchy, Grigoriev–Laurent Knapsack `SoS` / `CP ⋈_p SoS`, Li–Tzameret–Wang `NCFormula-IPS ≡_p EF`, BBCP `Frege + ∀-red` Dichotomy, Hrubeš–Pudlák Random `Θ(log n)`-CNF `CP` LBs, MPW Quasi-Polynomial `WPHP`, `QRAT` / Henkin `DQBF`, Atserias–Bonet Weak Automatability, Allender–Koucký `TC⁰` Amplification, Atserias–Ochremiak `CSP(Γ)` Proof-Complexity Dichotomy, `BIKPP` Modular Counting `Count_m^N`, `BCEIP`/`GHJMPRT` Query-`TFNP` Pentagram Separations, Baur–Strassen–Morgenstern Algebraic Gradient / `Ω(n log n)` LBs, de Rezende–Nordström–Risse Algebraic Proof Space, Dantchev–Martin–Rhodes / BGL Parameterized Proof Complexity, Skelley–Thapen / Jurdziński `GI_k` & Parity Games, Pudlák–Buss Interactive Prover–Liar Games & `MA/AM`, Leivant–Marion Tiered Complexity & Sup-Interpretations, Buss–Pitassi / `BCIP` Static `NS_F` vs. Dynamic `PC_F`, Kaltofen `VP` Multivariate Factor Closure, `IPS` `TC⁰` Wire–Gate Bounds, Bonet–Galesi–Lauria Width–Degree Optimality, Göös–Pitassi–Watson Deterministic Lifting, Random `k`-CNF `DAGRes`/`PCR_F`/`SoS` Lower Bounds, Buss Intuitionistic `IS¹₂`, Krajíček `R(CP)`, Baillot–Terui `DLAL`, Buss–Thapen `DRAT⁻`/`SPR⁻`/`SR⁻`, BIKPPW Bijective/Graph `PHP`, Grigoriev–Hirsch `AlgFrege`/`ExtPC`, Esteban–Galesi–Messner `Tree-Res(k)`, Kullmann Autarky/Deficiency Resolution, Kołodziejczyk–Nguyen–Thapen Second-Order `TFNP`, Buresh-Oppenheim–Pitassi Sub-Resolution Hierarchy, Hrubeš Modal Frege, Krajíček Implicit Proofs, ABRW/Razborov Expander `NW` Generators, Pudlák–Dash `LS₀`/`LS`/`LS₊` DAG Interpolation, Raz–Tzameret `fMC`, Alekhnovich–Razborov Branchwidth, Hrubeš–Wigderson Noncommutative Division, Buss–Kołodziejczyk–Zdanowski `MOD_p` Collapse, Razborov Perfect Matching Resolution, CEI Gröbner `PC` Automation, BCMM Graph `k`-Coloring Resolution, AGP Monotone `MLK`/`MEF` Simulations, QBF Proof Space, Buss–Mints FDP/FEP, Bonacina–Galesi Algebraic Space, Raz–Razborov WPHP, AFT CDCL Width/Restarts, Reckhow–Bonet–Buss Frege Robustness, HAB/BCH Uniform `TC^0` Division & `VTC^0`, Nisan–Wigderson Depth-3 Partial Derivatives, Krajíček–Pudlák Diagonalization & Gödel II, & ALN Narrow Proofs Maximally Long (`MonotoneNCHierarchyCore`/`PyramidPebblingAndDARTCore`/`RazMcKenzieLiftingTheorem`/`MonotoneNCHierarchySeparations`, `KRWBlockCompositionCore`/`UniversalRelationKRWLowerBound`/`MultiplexorAndKRWToPNotInNC1`/`KRWMonotoneVsNonMonotoneBarrier`, `WeakPigeonholeTFNPSubclasses`/`APC1WitnessingCore`/`APC1WitnessingAndPPLS`/`APC2HigherApproxCounting`/`RelativizedAPC2Core`/`RelativizedAPC1VsAPC2`/`RelativizedAPC1VsAPC2Separation`/`StockmeyerApproxSharpNPAndAtlas`, `ROABPAndEvalDimensionCore`/`FunctionalLowerBoundMethodIPS`/`SubsetSumROABPIPSLowerBound`/`FPHPROABPIPSUpperBound`/`RestrictedVsGeneralIPSSeparations`, `PredictabilityAndDeficiencyCore`/`SemiMonotoneKRWComposition`/`DinurMeirTopDownFormulaDepth`/`KRWFormulaDepthHorizonAtlas`, `PoolResolutionCore`/`PoolResStageElim`/`PoolResLemmaExtract`/`PoolResBeatsRegularRes`/`CDCLAssertingLearningCore`/`CDCLRestartsEquivDAGRes`, `SumOfSquaresCoreAndDuality`/`AtseriasHakoniemiSizeDegree`/`ExpanderSoSLowerBounds`/`BinaryRatPolyWordCore`/`SAAndSoSWordVerifiers`/`SoSWordVerifier`/`ODonnellSoSBitComplexity`/`SoSAndSheraliAdamsAtlas`, `PolyTimeTransducerBridge`/`DisjointNPPairsCore`/`CanonicalPairsAndOptimalSystems`/`CanonicalPairsInterpolationBridge`/`PudlakFiniteConsistencyBounds`/`DisjNPAndFiniteConsistencyAtlas`, `MultilinearFormulaAndLogProdCore`/`PartialDerivMatrixRankBounds`/`RazPermanentDeterminantMultilinearLB`/`MultilinearCircuitVsFormulaAtlas`, `RectangleDAGCore`/`GGKSResolutionLifting`/`MonotoneCircuitFromResolutionLB`/`CommunicationLiftingGrandAtlas`, `PichCircuitLBFormulasCore`/`PichCircuitLBTTFormulas`/`VTC0AndVNC1KPTWitnessingCore`/`VTC0AndVNC1MultiCompilers`/`VTC0AndVNC1KPTWitnessing`/`VTC0AndVNC1KPTStudents`/`PichVTC0AndVNC1Unprovability`/`BoundedArithUnprovabilityHorizonAtlas`, `SipserDepthTautologiesCore`/`SipserDepthPHPUpperBound`/`AC0FregeMultiSwitchingCore`/`AC0FregeDepthHierarchyLB`/`AC0FregeDepthHierarchyAtlas`, `VSBRDepthReductionCore`/`VSBRFrontierDecomp`/`VSBRBalancedCompilation`/`VSBRMainTheorem`/`AgrawalVinayTavenasDepth4Chasm`/`GKKSFischerDepth3Chasm`/`AlgebraicChasmAndVPBarrierAtlas`, `ExistentialPebbleConsistencyCore`/`AtseriasDalmauWidthDuality`/`BerkholzResolutionWidthHardness`/`ResolutionWidthGameAndSAAtlas`, `BoundaryExpanderKCNFCore`/`BSWWidthSizeAndExpanderRes`/`PCRMultilinearizationCore`/`PCRSizeDegreeTradeoff`/`ExpanderCosetROperatorCore`/`AlekhnovichRazborovExpanderPC`/`ExpanderCNFProofComplexityAtlas`, `PropositionalRamseyCore`/`RamseyFregeUpperBounds`/`RamseyResolutionAndFregeBounds`/`RamseyBoundedArithAndTFNP`/`RamseyProofComplexityAtlas`, `AsymmetricProverDelayerCore`/`LeastNumberPrincipleSeparations`/`RiisCombinatorialGapTheorem`/`FirstOrderTreeVsDAGResolutionAtlas`, `LovaszSchrijverPSDCore`/`CliqueCardinalityLSPlusSeparation`/`LSPlusProtectionAndPHPLowerBound`/`LiftAndProjectGrandAtlas`, `LinearAlgebraProofSystemCore`..`MatrixProofComplexityAtlas`, `BlackboardFregeSpaceCore`..`TotalSymbolSpaceLowerBoundsAndAtlas`, `VLVNLSecondOrderAxioms`..`CookNguyenSevenTierLatticeAtlas`, `ImpagliazzoFiveWorldsCore`..`WorstToAverageMetaComplexityAtlas`, `TreeResBeamePitassiAutomator`..`ProofAutomatabilityAlgorithmsAtlas`, `ResolutionBlackboardSpaceCore`..`ResolutionSpaceTimeGrandAtlas`, `CompositeModulusPolynomialCore`..`PrimeVsCompositeACC0BarrierAtlas`, `QBFCostAndCapacityCore`..`QBFSemanticLowerBoundGrandAtlas`, `AlogtimeAndBFVPCore`..`FormulaEvalAndNC1Atlas`, `SchwartzZippelAndPITCore`..`PITDerandomizationBarrierAtlas`, `STConnMonotoneKWGameCore`..`MonotoneDepthConnectivityAtlas`, `BussHierarchyArbitraryLevelCore`..`BussArbitraryHierarchyGrandAtlas`, `KnapsackSymmetricPseudoExpCore`..`SemiAlgebraicIncomparabilityAtlas`, `NonCommutativeFormulaAndABPCore`..`LiTzameretWangEquivalenceAtlas`, `FregeAndEFForallRedCore`..`HigherQBFProofComplexityAtlas`, `CuttingPlanesRealInterpolationCore`..`CuttingPlanesRealInterpolationAtlas`, `WeakPigeonholeCompositionCore`..`PigeonholeSurplusPhaseTransitionAtlas`, `QuantifiedRATProofSystemCore`..`QRATAndDQBFGrandAtlas`, `WeakAutomatabilityAndReflectionCore`..`WeakVsStrongAutomatabilityAtlas`, `AllenderKouckySelfReducibilityCore`..`TC0AmplificationAndFrontierAtlas`, `CSPProofComplexityCore`..`CSPProofComplexityDichotomyAtlas`, `ModularCountingPrinciplesCore`..`ModularCountingProofComplexityAtlas`, `QueryTFNPAndReductionsCore`..`TFNPProofComplexityGrandAtlas`, `BaurStrassenReverseGradientCore`..`AlgebraicGradientAndSuperlinearAtlas`, `AlgebraicPebblingSpaceCore`..`AlgebraicProofSpaceTradeoffAtlas`, `ParameterizedProofSystemsCore`..`ParameterizedProofComplexityAtlas`, `GameInductionAndKTurnSearchCore`..`SubPSPACEGameHierarchyAtlas`, `PropositionalLiarGamesCore`..`InteractiveAndProbabilisticProofAtlas`, `LeivantTieredWordRecCore`..`ImplicitComplexityGrandAtlas`, `NullstellensatzInductionBoundsCore`..`StaticVsDynamicAlgebraicAtlas`, `MonicShiftAndMultiplicityElimCore`..`AlgebraicFactorClosureAtlas`, `ThresholdGateRestrictionCore`..`TC0WireVsGateFrontierAtlas`, `GraphOrderingPrincipleCore`..`WidthAndDegreeOptimalityAtlas`, `DeterministicQueryLiftingCore`..`DeterministicLiftingAndPartitionAtlas`, `RandomKCNFExpansionConcentrationCore`..`RandomSATProofComplexityAtlas`, `IntuitionisticS12Core`..`IntuitionisticBoundedArithAtlas`, `DisjunctiveCuttingPlanesCore`..`DisjunctiveCuttingPlanesAtlas`, `DualLightAffineLogicCore`..`SubstructuralICCGrandAtlas`, `DeletionAndSubstitutionRedundancyCore`..`InterferenceDeletionAndSRAtlas`, `OntoAndBijectivePHPCore`..`PigeonholeVariantsAndTFNPAtlas`, `AlgebraicEquationalFregeDefs`..`AlgebraicFormulaVsMonomialGrandAtlas`, `TreeResKAndSpaceCore`..`TreeResKAndDynamicalSpaceAtlas`, `AutarkyAndLeanKernelCore`..`AutarkyAndDeficiencyResolutionAtlas`, `AC0ReducibleTFNPCore`..`SecondOrderTFNPWitnessingAtlas`, `SubResolutionHierarchyCore`..`SubResolutionGrandAtlas`, `ModalFregeCalculiCore`..`NonClassicalFregeFrontierAtlas`, `ImplicitProofSystemsCore`..`ImplicitProofComplexityAtlas`, `ExpanderNWGeneratorTauCore`..`RazborovKernelGeneratorAtlas`, `LSAndLSPlusDAGProofCore`..`SemiDefiniteInterpolationHorizonAtlas`, `SyntacticMultilinearCalculusCore`..`MultilinearAlgebraicProofAtlas`, `GraphBranchWidthAndTreeWidthCore`..`BranchWidthResolutionDichotomyAtlas`, `NonCommDivisionCircuitsCore`..`NonCommDivisionAndCircuitAtlas`, `BKZModularApproximateCountingCore`..`ModularCountingCollapseAtlas`, `PerfectMatchingPrincipleCore`..`PerfectMatchingProofComplexityAtlas`, `GroebnerMonomialOrderCore`..`AlgebraicProofAutomationAtlas`, `GraphKColoringCNFCore`..`GraphColoringProofComplexityAtlas`, `MonotoneSequentMLKCore`..`MonotoneVsNonMonotoneProofsAtlas`, `QBFBlackboardSpaceCore`..`QBFProofSpaceGrandAtlas`, `IntuitionisticSequentLJAndHarropCore`..`FeasibleDisjunctionAndConstructiveProofAtlas`, `BonacinaGalesiMatchingFamiliesCore`..`AlgebraicMonomialSpaceFrameworkAtlas`, `WeakPigeonholeResArbitraryMCore`..`WeakPigeonholeResolutionAtlas`, `CDCLClauseLearning1UIPCore`..`CDCLWidthAndRestartsAtlas`, `GeneralFregeSystemsAndBasesCore`..`FregeRobustnessAndInvarianceAtlas`, `SmallPrimeCRTAndLogTableCore`..`VTC0IteratedMultAndDivisionAtlas`, `Depth3HomogeneousCircuitAndPDCore`..`PartialDerivativeDepth3BarrierAtlas`, `FinitisticConsistencyAndRefCore`..`ProofComplexityDiagonalizationAtlas`, `ALNRelativizedCliqueCNFCore`..`NarrowProofsMaximallyLongAtlas`) | Raz & McKenzie (1997/1999) `DART` query-to-KW-communication lifting (`dart_step_preservation`, `razMcKenzie_monotoneCircuit_pyrGen_depth_lb`), Savitch `mNL ⊆ mNC²`, strict infinite hierarchy `mNC^i ⊊ mNC^{i+1}` (`monotone_nc_strict_hierarchy`), `mNC ⊊ mP`, & `mNL ⊊ mP` (`monotone_vs_nonmonotone_nc_barrier_atlas`); and KRW (`1995`) / `GMWW18` non-monotone `DeMorganFormula`–`KW` duality, Spira balancing, Khrapchenko parity, unconditional `CC(R_g ⋄ U_n)` & `CC(U_m ⋄ U_n)` lower bounds (`gmww_leafCount_lower_bound`, `univCompRel_depth_lb`), `MUX ∈ NC¹` reduction & explicit `krwIteratedTarget ∈ InBM_P` (`krw_conjecture_implies_P_not_subseteq_NC1`), & non-monotone cancellation barrier (`krw_direct_sum_and_nc1_frontier_atlas`); and Jeřábek `APC₂` higher approximate counting, Stockmeyer `FP^{Σ₂ᵖ}` `#NP` approximation (`stockmeyer_amplified_sharp_np`), & unconditional relativized `APC₁(α) ⊊ APC₂(α)` (`apc1Alpha_strictly_below_apc2Alpha`, `jerabek_apc1_apc2_tfnp_counting_atlas`); and FSTW (`2016`/`2021`) evaluation-dimension functional method & strict three-tier hierarchy `NS_ℚ, PC_ℚ ⊊_p ROABP-IPS_LIN_ℚ ⊊_p IPS_LIN_ℚ` / `ΣΠΣ-IPS_LIN_ℚ ⊊_p IPS_LIN_ℚ` (`fstw_restricted_ips_hierarchy_atlas`); and GMWW18 / Dinur–Meir predictability/deficiency calculus, semi-monotone `mKW(f) ⋄ U_k`, top-down compositional Khrapchenko, & noise-resilient `f ⋄ PARITY_k` (`semiMono_gmww_depth_lower_bound`, `krw_gmww_monotone_depth_horizon_atlas`); and Pool Resolution (`RegularRes ⊊_p PoolRes`, `ajpuGtCNF_poolRes_poly_refutation`) & `CDCL+Restarts ≡_p DAGRes` (`cdcl_equiv_dagRes`, `sat_solver_resolution_lattice_synthesis`); and Atserias–Hakoniemi / O'Donnell `SA`/`SoS` size–degree trade-offs, clocked `saVerifier`/`sosVerifier`, `dagRes_le_p_sa_le_p_sos`, `linearPhp_deg2_sos_refutation`, `php_sa_poly_size`, `treesa_strictly_weaker_than_sa`, `ah_tradeoffs_and_expander_bounds`, `verifiers_odonnell_and_treeref_obstruction`, & `sos_sherali_adams_tradeoff_and_bit_complexity_atlas`; and Krajíček–Pudlák / Pudlák / `GSSZ` disjoint `NP` pairs `(DisjNP, ≤_m^pp)`, `CorePolyTimeFn ↔ PolyTimeBlockMap ↔ BMPolyTimeFn`, Cook–Levin `inBM_NP_cookLevin_reduction`, `optimal_proofSystem_implies_complete_canonicalPair`, `feasible_interpolation_iff_canonicalPair_separable`, `bonet_pitassi_raz_canonicalPair_barrier`, finite consistency bounds, & `cook_reckhow_disjnp_finite_consistency_atlas`; and Ran Raz arbitrary-field `[Field F]` `n^{Ω(log n)}` multilinear formula LBs (`raz_perm_multilinear_formula_n_pow_log_n`, `raz_det_multilinear_formula_n_pow_log_n`, `razWitnessCirc_spec`), `MultilinearFormula_poly ⊊ MultilinearCircuit_poly ⊆ VP` (`multilinear_formula_strictly_below_multilinear_circuit`, `multilinear_formula_strictly_below_vp`), & `raz_multilinear_and_algebraic_separations_atlas`; and Garg–Göös–Kamath–Sokolov (`2018`/`2020`) DAG-like lifting (`rectDAG_iff_monotoneCircuit`, `triangleDAG_iff_monotoneRealCircuit`, `ggks_rectDAG_width_simulation`, `monotoneCircuit_exp_lb_from_res_width` on lifted Tseitin/PHP/ABSRW, `ggks_cp_size_lb_from_res_width`, & `communication_lifting_grand_atlas`); and Ján Pich (`2015`) & Krajíček `V⁰`/`VTC⁰`/`VNC¹` KPT student witnessing & unprovability (`v0_cannot_prove_witnessed_lb_unconditional`, `vtc0_tt_lb_induces_tc0_natural_property`, `vtc0_cannot_prove_superpoly_circuit_lb_of_{tc0,depth3_tc0}_prf`, `vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf`, `vtc0_witnessed_lb_collapses_to_tc0`, `vnc1_witnessed_lb_collapses_to_nc1`, KPT refutation barriers, & `bounded_arithmetic_unprovability_horizon_atlas`); and Krajíček / Impagliazzo–Krajíček / PRST / Håstad (*JACM* `2020`) strict infinite `AC⁰`-Frege depth hierarchy (`ac0Frege_infinite_strict_depth_chain`, `ac0Frege_strictly_increasing_hierarchy`, `no_fixed_depth_simulates_ac0Frege`, `depthSepCNF_prover_liar_depth_separation`, `v0_paris_wilkie_depth_calibration`, & `ac0Frege_depth_hierarchy_grand_atlas`); and `VSBR` `O(log² d)`-depth reduction (`vsbr_log_depth_reduction`, `vsbr_alg_circuit_log_depth_reduction`), Agrawal–Vinay / Koiran / Tavenas depth-4 `ΣΠΣΠ` chasm (`tavenas_depth4_chasm`, `chasm_at_depth4_implies_vp_ne_vnp`), `GKKS` `ℚ` depth-3 `ΣΠΣ` chasm (`gkks_depth3_chasm_over_rat`, `gkks_depth3_chasm_implies_vp_ne_vnp`, `gkks_wireSize_chasm_implies_vp_ne_vnp`), & `algebraic_chasm_and_vp_vnp_horizon_atlas`; and Atserias–Dalmau (`2008`) & Berkholz (`2012`) existential `(k+1)`-pebble game / `(k+1)`-consistency / Resolution width 3-way duality (`atserias_dalmau_width_duality`), `SA` bridge (`sa_level_k_plus_1_implies_kConsistencyFamily`), strict `Res(⊕)` separation, width-saturation & Horn/MCVP/alternating-pebble hardness (`hornCNF_unsat_iff_narrowWidth`, `alternatingPebbleGame_reduces_to_width_k`), & `resolution_width_pebble_and_sa_atlas`; and boundary-expander `k`-CNFs, general `BSW` (`bsw_general_width_size_tradeoff`, `expanderKCNF_families_exp_dagRes_lb`), `PCR` multilinearization (`pcr_degree_to_monomial_size_lb`), coset `R`-operator & `[Field F]` `PC_F`/`PCR_F` `2^{Ω(n)}` bounds (`pcr_prime_field_incomparability`, `universalExpanderKCNF_pcr_exp_lb_all_fields`), & `expander_cnf_proof_complexity_grand_atlas`; and Propositional Ramsey (`tc0Frege_proves_diagRamsey_poly`, `dagRes_diagRamsey_pudlak_lb`, `ramsey_resolution_vs_frege_separation`, `erdos_wphp_collision_via_ramsey`, `queryRamsey_not_reducible_to_pls`, & `ramsey_proof_complexity_and_tfnp_atlas`); and Asymmetric Prover–Delayer (`asymDelayer_php_factorial_lb`), `LNP` (`treeRes_strictly_p_dominated_by_regularRes_on_lnp`), Riis Combinatorial Gap (`riis_combinatorial_gap_dichotomy`), & `first_order_resolution_gap_and_delayer_atlas`; and Lovász–Schrijver `LS₊` PSD lift-and-project (`isRatSOSPSD_iff_exists_ldlt`, `O(1)` `Clique`/`PHP` vs `Ω(n)` `allCube`/`Tseitin`, & `lift_and_project_grand_atlas`); and Soltys–Cook `LA`/`LAP`, Berkowitz `VNC²`, & Hrubeš–Tzameret `IPS`/`EF` hard matrix identities (`la_hm_identities_mutual_reductions`, `extendedFrege_refutes_hard_matrix_identity_poly`, `ac0Frege_rectMatInv_exponential_lower_bound`, & `matrix_proof_complexity_grand_atlas`); and `FLNRT` / Esteban–Torán Frege formula vs. total symbol space (`frege_constant_formula_space_completeness`, `linear_totalSpace_of_high_clause_width_or_sensitivity`, `frege_conjunction_packing_quadratic_total_space`, & `propositional_proof_space_grand_atlas`); and Cook–Nguyen `VL`/`VNL`/`VNC²` seven-tier lattice (`vnl_proves_immerman_szelepcsenyi`, `inNL_eq_coNL`, `vl_characterizes_L`, `vnl_characterizes_NL`, & `cook_nguyen_seven_tier_lattice_atlas`); and Impagliazzo Five Worlds, Bogdanov–Trevisan barrier, & Hirahara `GapKt` (`five_worlds_partition_universe`, `bogdanov_trevisan_bb_implies_coNP_poly`, `avgP_gapBMKt_implies_worstCase_approxGapBMKt`, & `impagliazzo_bogdanov_trevisan_hirahara_atlas`); and Resolution automatability algorithms vs. `bphpCNF~ & conditional `W[P]` transfer (`beamePitassi_quasipoly_automates_treeRes`, `bsw_subexp_automates_dagRes`, `bphp_poly_size_superpoly_treeRes`, & `proof_automatability_algorithms_vs_hardness_atlas`); and Nordström–Bonacina Resolution time–space & `Ω(n²)` total space (`pebbling_resolution_time_space_tradeoff`, `clauseSpace_strictly_exceeds_width`, `php_resSpace_totalSpace_quadratic_lb`, & `resolution_space_time_width_grand_atlas`); and BBR94 composite-modulus `ACC⁰[m]` / `V⁰[m]` (`bbr94_weakRep_or_mod6_sqrt_deg`, `ac0Mod6_strictly_p_dominates_ac0Frege`, `symPlus_degree_monomial_barrier`, & `prime_vs_composite_acc0_barrier_atlas`); and BBH semantic QBF `qbfCost`/capacity bounds (`quRes_size_ge_qbfCost`, `forallExpRes_size_ge_qbfTotalCost`, `quRes_strictly_p_dominated_by_qAC0Frege_semantic`, & `qbf_semantic_vs_circuit_lb_grand_atlas`); and Buss `BFVP ∈ ALOGTIME = NC¹`, `NC¹`-completeness of `BFVP`, `P`-completeness of `CVP`, & `CVP ≤_{NC¹} BFVP ↔ P = NC¹` (`inAlogtime_iff_inNC1`, `bfvp_is_nc1_complete`, `cvp_reduces_to_bfvp_iff_p_eq_nc1`, & `alogtime_bfvp_nc1_grand_atlas`); and Kabanets–Impagliazzo `PIT` derandomization, Algebraic NW `HSG`, Valiant Permanent, & `NEXP ⊄ P/poly ∨ Perm ∉ VP` (`schwartz_zippel_zero_count_le`, `hard_poly_implies_algNW_hsg`, `kabanets_impagliazzo_pit_in_p_dichotomy`, & `pit_derandomization_barrier_atlas`); and Karchmer–Wigderson `Θ(log² N)` monotone depth & `N^{Ω(log N)}` leaf-size bounds for directed/undirected `STCONN` separating `mNC¹ ⊊ mNL` (`kw_pathCut_omega_log_sq`, `stConn_monotone_formula_depth_lb`, `stConn_separates_mNC1_from_mNL`, & `monotone_depth_connectivity_grand_atlas`); and arbitrary-level relativized Buss `S^i_2(α) ⊊ T^i_2(α) ⊊ S^{i+1}_2(α)` (`∀ i ≥ 1`), `BBΣ^b_i` conservation, & KPT collapses (`buss_relativized_si2_succ_conservative_over_ti2`, `relativized_ba_infinite_strict_ladder`, & `buss_arbitrary_hierarchy_grand_atlas`); and Grigoriev–Laurent exact Knapsack `SoS` linear degree / `2^{n/256}` size LB vs. `1`-division `CP~ refutation, `CP ⋈_p SoS` (`polyCP_incomparable_polySoS`), `CP / CG ⋈ LS₊` (`cp_lsPlus_round_incomparable`), & `semi_algebraic_incomparability_atlas`; and Raz–Shpilka deterministic white-box `NC-PIT~ + Li–Tzameret–Wang `NCFormula-ExtIPS_{𝔽₂} ≡_p EF` (`raz_shpilka_ncabp_zero_iff`, `li_tzameret_wang_ncFormulaExtIPS_equiv_ef`, `li_tzameret_wang_ncFormulaIPS_equiv_ef`, & `algebraic_ips_and_ef_grand_atlas`); and Beyersdorff–Bonacina–Chew–Pich `Frege + ∀-red` (`NC¹` formula-strategy) dichotomy, direct `O(n²)` `qparity` refutation & Khrapchenko `Ω(n²)` LB (`qfrege_superpoly_iff_frege_hard_or_strategy_not_in_formulaPoly`, `qFrege_strictly_p_dominates_qAC0Frege_and_resolution`, & `higher_qbf_frege_dichotomy_grand_atlas`); and Hrubeš–Pudlák / Haken–Cook Cutting Planes monotone real interpolation, `BMS_m` `2^Ω(m^{1/6})` LB, & whp exponential `CP` LBs on random `Θ(log n)`-CNFs (`cp_to_monotone_real_unsatCert`, `cp_bms_exp_lb`, `hrubes_pudlak_random_kcnf_cp_exp_lb`, & `cutting_planes_real_interpolation_and_random_sat_atlas`); and Maciel–Pitassi–Woods / Paris–Wilkie–Woods quasi-polynomial `WPHP_{2n,n}` / `WPHP_{n²,n}` `AC⁰-Frege` & `Res(polylog n)` collapse vs. Krajíček `2^{⌊√n⌋}` `Res(k)` LB (`mpw_wphp2n_quasipoly_ac0Frege`, `resK_const_strictly_p_dominated_by_resPolylog`, & `pigeonhole_surplus_phase_transition_atlas`); and Heule–Seidl–Biere `QRAT` / `ExtQRAT` soundness, `QEF/QFrege ≤_p ExtQRAT` & BBCP transfer, plus Henkin `DQBF` (`DQ-∀Exp+Res` completeness, `DQ-Res` incompleteness on `nonLinearEqDQBF`, naive `Q-Res` unsoundness, & `qrat_and_dqbf_proof_complexity_grand_atlas`); and Atserias–Bonet / Pudlák `DAGRes` & `Res(k)` weak automatability equivalence (`resKSucc_proves_resK_reflection_poly`, `weaklyAutomatable_resK_iff_dagRes`, `dagRes_weakly_automatable_iff_res2_feasible_interpolation`, & `weak_vs_strong_automatability_grand_atlas`); and Allender–Koucký `S_5` / `BFVP` block self-reducibility, `n^{1+1/t}` `TC⁰`/`ACC⁰[m]` amplification (`allender_koucky_n_pow_1_plus_eps_separates_tc0_nc1`, `allender_koucky_acc0_amplification`, quantifier sharpness vs. IPS decay, `VTC⁰` LB blocking, & `tc0_amplification_and_nc1_frontier_atlas`); and Atserias–Ochremiak `CSP(Γ)` polymorphism-driven proof-complexity dichotomy (bounded-width `DAGRes`/`SA` for semilattice/majority, `lin_p_poly_pc_over_fp` vs. `2^{Ω(n)}` `char(F)≠p` & `oneInThreeExpanderCSP_all_systems_all_fields_exp_lb`, `threeSat_ppDefines_oneInThree`, & `csp_proof_complexity_dichotomy_atlas`); and `BIKPP`/`BGIP` modular counting principles `Count_m^N` (all-field `BIKPPDesign` linear `NS`/`PC` degree LBs, `all_prime_algebraic_incomparability`, `AC⁰[p]`-Frege / `QMatchTreeDeriv` LBs, `v0_cannot_prove_count_m`, `V⁰(p) ⋈ V⁰(q)`, `CP*`/`TC⁰`-Frege collapse, & `modular_counting_proof_complexity_atlas`); and `BCEIP`/`GHJMPRT` black-box `QueryTFNP` ↔ proof-complexity dictionary & pentagram separations (`bceip_query_tfnp_dictionary`, `PPAD ⊊ PPADS ⊊ PPP`, `PPA_p ⋈ PPA_q`, `PLS ⋈ {PPAD, PPADS, PPA, PPP}`, `tfnp_blackbox_pentagram_separations`, & `tfnp_pentagram_and_proof_complexity_grand_atlas`); and Baur–Strassen reverse-mode `≤ 5·L` gradient (`baur_strassen_reverse_gradient`), Strassen single-output `Ω(n log n)` power-sum / `esymm` bounds (`strassen_powerSum_n_log_n_lb`, `strassen_esymm_single_n_log_n`), Morgenstern `Θ(N log N)` WHT bounded-coeff linear LB (`morgenstern_sylvester_theta_n_log_n`), & `algebraic_gradient_superlinear_landscape_atlas`); de Rezende–Nordström–Risse blackboard `NS_F`/`PCR_F` size–space trade-offs (`pcr_monomialSpace_separates_from_degree_all_fields`, `ns_and_pcr_size_space_tradeoff_all_fields`, & `algebraic_proof_space_tradeoff_grand_atlas`); and Dantchev–Martin–Rhodes / Beyersdorff–Galesi–Lauria parameterized proof complexity (`fptDAGRes_strictlyDominates_fptTreeRes`, `turanClique_weightedDPLL_lower_bound`, `paramPHP_treeRes_lower_bound`, & `parameterized_proof_complexity_grand_atlas`); and Skelley–Thapen / Jurdziński `GI_k` sub-`PSPACE` hierarchy & parity games (`gi1_manyOneEquiv_pls`, `parityGame_positional_determinacy`, `parityGame_up_inter_coup_canonical_witness`, `giKCNF_poly_gStar`, `giK_strictly_below_succ_oracle`, & `sub_pspace_game_induction_grand_atlas`); and Pudlák–Buss / Boppana–Håstad–Zachos interactive Prover–Liar games & probabilistic `MA/AM` proof complexity (`skeptic_wins_in_r_rounds_iff_treeRes_depth_le_r`, `dagLiarStrategy_equiv_dagRes`, `php_omega_n_vs_log_n_round_separation`, `dag_liar_game_beats_tree_liar_game`, `coNP_in_AM_implies_ph_collapse_sigma2`, & `interactive_and_probabilistic_proof_grand_atlas`); Leivant–Marion tiered `FP`/`PSPACE` & Bonfante–Marion sup-interpretations (`leivant_tiered_word_rec_iff_fp`, `inBM_pspace_iff_tieredSubstRec`, `supInterp_predicative_iff_fp`, `implicit_complexity_seven_way_fp_equiv`, & `implicit_complexity_seven_way_fp_and_pspace_atlas`); and Buss–Pitassi / `BCIP` all-field static `AlgNS_F` vs. dynamic `PC_F` separations (`buss_pitassi_chainInd_tight_theta_log_separation`, `algNS_strictly_p_dominated_by_pc_all_fields`, & `master_static_vs_dynamic_algebraic_atlas`); and Kaltofen–Bürgisser–CKS `VP` closure under multivariate polynomial factoring over `[Field F] [CharZero F]` (`monic_shift_and_multiplicity_elim`, `hensel_monic_factor_circuit`, `kaltofen_factor_circuit`, `kaltofen_inVP_pow_const_iff`, `kaltofen_algNW_hardness_to_hittingSet`, & `kaltofen_vp_factor_closure_atlas`); and Impagliazzo–Paturi–Saks `TC⁰` arbitrary-weight wire–gate bounds (`depth_le_one_not_parity`, `depth2_layered_parity_tradeoff`, `parity_depth3_wire_ub`, `ips_parity_depth_d_superlinear_wire_lb` conditional on `IPSLayerCollapse`, `ips_vs_allender_koucky_quantifier_chasm`, & `tc0_wire_vs_gate_frontier_atlas`); and Bonet–Galesi–Lauria `BSW`/`IPS` width–degree optimality on `MGT(G)` (`mgtCNF_regularRes_poly_refutation`, `bsw_size_width_tradeoff_optimal`, `mgtCNF_explicit_pcr_deg_lb`, `ips_pcr_size_degree_tradeoff_optimal`, `gtCNF_sa_rank_lb`, & `width_and_degree_tradeoff_optimality_grand_atlas`); and Göös–Pitassi–Watson deterministic query-to-communication lifting & partition-number separation (`gpw_density_restoring_partition`, `gpw_deterministic_query_to_comm_lifting`, `gpw_lifting_bool_fn_tight`, `gpw_partition_number_polynomial_separation`, & `gpw_deterministic_lifting_grand_atlas`); Chvátal–Szemerédi / `BSI` whp `2^{Ω(n)}` random `k`-CNF bounds across `DAGRes`/`CDCL`/`PC_F`/`PCR_F`/`SoS`/`SA` (`goodRandomKCNF_simultaneous_whp`, `chvatal_szemeredi_random_kcnf_dagRes_exp_lb`, `random_kcnf_pcr_exp_lb_all_fields`, `random_kcnf_sos_sa_exp_lb`, & `random_kcnf_proof_complexity_grand_atlas`); and Buss intuitionistic `IS¹₂` `FP` witnessing & Friedman conservativity (`is12_sigma1b_witnessing_in_fp`, `friedman_pind_conservativity`, `is12_proves_sat_lem_implies_sat_in_p`, & `intuitionistic_bounded_arithmetic_grand_atlas`); and Krajíček `R(CP)` / `R_k(CP)` / `Tree-R(CP)` disjunctive Cutting Planes (`treeRCP_p_equiv_sp`, `rcpBoundedWidth_to_monotone_real_interpolant`, `unaryRCPBoundedWidth_clique_coloring_exp_lb`, `tc0Frege_p_simulates_unaryRCP`, & `disjunctive_cutting_planes_atlas`); and Baillot–Terui `DLAL` = `FP` & six-way ICC atlas (`dlal_poly_normalization`, `dlal_confluent`, `dlal_fixed_depth_vs_unstratified`, `dlal_iff_bm_polytime`, `dlal_strictly_below_ell2`, `six_way_icc_fp_equiv`, & `substructural_icc_grand_atlas`); Buss–Thapen `DRAT⁻`/`SPR⁻`/`SR⁻` separations (`drat_dspr_dpr_p_equivalent`, `bitPHPCNF_poly_sprNoDel`, `bitPHPCNF_ratNoDel_exp_lb`, `buss_thapen_interference_deletion_sr_grand_atlas`); and BIKPPW `AC⁰_d-Frege` & expander `DAGRes` vs. `NS`/`PC` `PHP` & `QueryTFNP` (`explicitExpanderGraphPHP_dagRes_exp_lb`, `bijectivePHP_ac0Frege_exp_lb`, `pigeon_vs_bijectivePigeon_separation`, & `pigeonhole_variants_proof_and_tfnp_grand_atlas`); and Grigoriev–Hirsch `AlgFrege_F` & `ExtPC_F` (`grigoriev_hirsch_php_poly_algFrege`, `pc_strictly_p_dominated_by_algFrege_charZero`, `extPC_zmod2_p_equiv_ef`, `pc_strictly_p_dominated_by_extPC_all_fields`, `ips_p_simulates_extPC`, & `algebraic_formula_vs_monomial_grand_atlas`); and Esteban–Galesi–Messner `Tree-Res(k)` size–space (`treeResK_space_le_log_leaves`, `dynSat_implies_dagResK_space_lb`, `gtCNF_treeResK_leaves_lb`, `treeResK_size_lattice`, & `esteban_galesi_messner_treeresk_space_grand_atlas`); and Kullmann autarky/deficiency resolution (`kullmann_leanKernel_iff_resUsable`, `maxDeficiency_zero_implies_sat`, `mu_treeRes_size_le_deficiency`, `random_kcnf_deficiency_exp_lb`, & `kullmann_autarky_deficiency_resolution_grand_atlas`); and Kołodziejczyk–Nguyen–Thapen second-order `TFNP` witnessing (`v0Calc_witnessing_summary`, `v0Calc_proves_sod`, `v1_proves_localSearch_exact`, `soPlusLocalSearch_to_v1`, `knt_second_order_search_tower`, & `second_order_tfnp_witnessing_atlas`); and Buresh-Oppenheim–Pitassi sub-Resolution hierarchy (`chang_unitRes_p_equiv_inputRes`, `treeRes_orderedRes_incomparable`, `treeRes_strictly_p_dominated_by_linearRes`, `horn_unsat_iff_inputRes`, & `sub_resolution_proof_complexity_hierarchy_atlas`); and Hrubeš `K`/`K4`/`GL` modal Frege lower bounds (`kFrege_monotone_interpolation`, `glFrege_feasible_disjunction`, `glFrege_exponential_line_lower_bound`, `modal_vs_classical_frege_separation`, & `hrubes_nonclassical_frege_frontier_grand_atlas`); Krajíček implicit proof systems (`iTreeRes_p_simulates_er`, `dagRes_strictly_p_dominated_by_iRes`, `dagRes_strictly_p_dominated_by_iEF`, `php_implicit_exponential_unfolding`, & `krajicek_implicit_proofs_grand_atlas`); and ABRW/Razborov expander `NW` generators (`abrwLinearPCGen_char_two_phase_transition`, `nwAllFieldGen_hardFor_all_fields`, `pcr_prime_field_incomp_via_abrw`, `abrwLinearPCGen_polyBoundedOn_frege_and_ef`, & `abrw_razborov_generator_grand_atlas`); and Pudlák–Dash `LS₀`/`LS`/`LS₊` DAG interpolation (`pureLS0DAG_to_monotone_real_interpolant`, `lsPlusSplitLocal_to_monotone_real_interpolant`, `lsPlusDAG_round1_to_msdp_interpolant`, `lovaszThetaMSDP_separates_clique_coloring`, `ls_lsplus_exponential_lb_and_separation_synthesis`, & `ls_lsplus_dag_interpolation_grand_atlas`); Raz–Tzameret syntactic multilinear calculus `fMC` (`raz_tzameret_php_poly_rat`, `fmc_tseitin_poly_all_fields`, `dagRes_strictly_below_fmc_all_fields`, `fmc_algFrege_ips_chain`, & `multilinear_algebraic_proof_complexity_atlas`); Alekhnovich–Razborov branchwidth–Resolution dichotomy (`bw_le_tw_plus_one`, `boundedBranchWidth_dagRes_fpt`, `alekhnovich_razborov_tseitin_width_eq_theta_bw`, `tseitin_dagRes_vs_resXor_dichotomy`, & `alekhnovich_razborov_branchwidth_resolution_grand_atlas`); Hrubeš–Wigderson noncommutative division (`matrixInverseMultiCircuit_spec`, `ncDet_ncDivFormula_exp_lb`, `rit_trunc_iff_razShpilka_all_slices`, `strassen_comm_division_elimination`, & `hrubes_wigderson_noncomm_division_grand_atlas`); and BKZ `MOD_p` collapse (`bkz_toda_existential_to_modP_collapse`, `bkz_compile_to_flat_depth3_refutation`, `bkz_depth3_lb_equivalence`, & `modular_counting_collapse_grand_atlas`); Razborov Perfect Matching Resolution (`pmCNF_bipartiteOddGraph_perm`, `expanderOddPM_dagRes_exp_lb`, `dagRes_cannot_p_simulate_algebraic_via_pm`, `completeOddPM_dagRes_exp_lb`, & `perfect_matching_proof_complexity_atlas`); and CEI Gröbner `PC_F`/`PCR_F` automation (`ceiGroebnerSearch_complete`, `dagRes_width_to_pcr_and_pc_degree`, `cei_subexp_automates_pcr`, `expander_kcnf_defeats_cei_groebner`, & `algebraic_proof_automation_grand_atlas`); BCMM graph `k`-coloring Resolution (`twoColorCNF_poly_dagRes`, `bcmm_kcolor_dagRes_width_lb`, `bcmm_random_graph_3color_exp_dagRes_lb`, `random_graph_2color_vs_3color_phase_transition`, & `graph_coloring_proof_complexity_grand_atlas`); and AGP monotone `MLK`/`MEF` simulations (`lk_quasipoly_simulated_by_mlk_log2`, `ef_poly_simulated_by_mef`, `php_mlk_quasipoly_proof`, `php_mef_poly_proof`, `mlk_superquasipoly_lb_iff_lk_superquasipoly_lb`, `mef_superpoly_lb_iff_ef_superpoly_lb`, & `atserias_galesi_pudlak_mlk_grand_atlas`); QBF proof space (`treeQRes_space_eq_strahler`, `qbf_php_totalSpace_lb`, `qResSpace_completionQBF_const_space`, `qbf_space_calculi_hierarchy_separations`, & `qbf_proof_space_grand_atlas`); Buss–Mints FDP/FEP (`bussMints_harrop_fdp`, `bussMints_fep_witness`, `no_classical_disjunction_selector`, & `feasible_disjunction_constructive_proof_grand_atlas`); Bonacina–Galesi algebraic monomial space (`bg_kfamily_pcr_monomial_space_lb`, `bg_pcr_random_kcnf_whp_linear_monomial_space_lb`, `pcr_f2_const_line_space_expanderTseitin3CNF`, & `algebraic_monomial_space_framework_grand_atlas`); Raz–Razborov WPHP Resolution (`treeRes_wphp_arbitrary_m_lb`, `buss_pitassi_wphp_subexp_dagRes_ub`, `wphp_dagRes_subexp_lb_le2n`, `fwphp_dagRes_pigeonWidth_lb`, & `weak_pigeonhole_resolution_and_frege_atlas`); and AFT CDCL width & restarts (`aft_cdcl_simulates_width_k_det`, `aft_random_cdcl_width_k_whp`, `bsw_width_to_cdcl_conflicts_lb`, & `aft_cdcl_width_and_restarts_grand_atlas`); and Reckhow–Bonet–Buss Frege robustness (`reckhow_all_complete_frege_systems_p_equiv`, `dagToBalancedLogDepthTree_exists`, `deductionToDAG_bounds`, `all_frege_geometries_and_bases_p_equiv`, `frege_polyBounded_universal_invariance`, & `cook_reckhow_frege_invariance_atlas`); HAB/BCH uniform `TC^0` `IMUL/POW/DIV` & `VTC^0` (`imulTC0_spec`, `divModTC0_spec`, `fom_eq_uniform_tc0`, `div_not_in_ac0ModP`, `vtc0_proves_exact_div_uniqueness`, `vtc0_imul_translates_to_tc0Frege`, & `tc0_division_and_vtc0_imul_grand_atlas`); and Nisan–Wigderson depth-3 partial derivatives (`esym_pdDimEq_ge_charFree`, `esym_pdDimEq_eq_choose_charZero`, `homog_vs_nonhomog_depth3_exp_sep`, `detPoly_pdDimEq_eq`, `plain_pdDim_cannot_separate_det_perm`, & `nisan_wigderson_depth3_partial_derivative_grand_atlas`); Krajíček–Pudlák diagonalization & Gödel II (`simulates_of_polyProvesRef`, `pudlak_con_lower_bound`, `p_optimal_iff_self_reflection`, `uniform_diagonal_separation`, & `proof_complexity_diagonalization_atlas`); and ALN narrow proofs maximally long (`aln_dagRes_size_lower_bound`, `aln_narrow_proofs_maximally_long`, `bsw_tradeoff_not_reversible`, & `narrow_proofs_maximally_long_atlas`) | Unconditional non-monotone `NC¹ ⊊ NC² ⊊ P` separations, general `VP ≠ VNP` & `MultilinearCircuit_poly ⊊ VP`, superpolynomial `ΣΠΣ` / `ΣΠΣΠ` lower bounds, the full `KRW` direct-sum conjecture, `SA` / `SoS` automatability, optimal propositional proof system existence, `DisjNP` complete-pair separability, & unconditional `Frege` / `TC⁰`-Frege superpolynomial lower bounds remain open (`monotone_vs_nonmonotone_nc_barrier_atlas`, `krw_direct_sum_and_nc1_frontier_atlas`, `jerabek_apc1_apc2_tfnp_counting_atlas`, `fstw_restricted_ips_hierarchy_atlas`, `krw_gmww_monotone_depth_horizon_atlas`, `sat_solver_resolution_lattice_synthesis`, `sos_sherali_adams_tradeoff_and_bit_complexity_atlas`, `cook_reckhow_disjnp_finite_consistency_atlas`, `raz_multilinear_and_algebraic_separations_atlas`, `communication_lifting_grand_atlas`, `bounded_arithmetic_unprovability_horizon_atlas`, `ac0Frege_depth_hierarchy_grand_atlas`, `algebraic_chasm_and_vp_vnp_horizon_atlas`, `resolution_width_pebble_and_sa_atlas`, `expander_cnf_proof_complexity_grand_atlas`, `ramsey_proof_complexity_and_tfnp_atlas`, `first_order_resolution_gap_and_delayer_atlas`, `lift_and_project_grand_atlas`, `matrix_proof_complexity_grand_atlas`, `propositional_proof_space_grand_atlas`, `cook_nguyen_seven_tier_lattice_atlas`, `impagliazzo_bogdanov_trevisan_hirahara_atlas`, `proof_automatability_algorithms_vs_hardness_atlas`, `resolution_space_time_width_grand_atlas`, `prime_vs_composite_acc0_barrier_atlas`, `qbf_semantic_vs_circuit_lb_grand_atlas`, `alogtime_bfvp_nc1_grand_atlas`, `pit_derandomization_barrier_atlas`, `monotone_depth_connectivity_grand_atlas`, `buss_arbitrary_hierarchy_grand_atlas`, `semi_algebraic_incomparability_atlas`, `algebraic_ips_and_ef_grand_atlas`, `higher_qbf_frege_dichotomy_grand_atlas`, `cutting_planes_real_interpolation_and_random_sat_atlas`, `pigeonhole_surplus_phase_transition_atlas`, `qrat_and_dqbf_proof_complexity_grand_atlas`, `weak_vs_strong_automatability_grand_atlas`, `tc0_amplification_and_nc1_frontier_atlas`, `csp_proof_complexity_dichotomy_atlas`, `modular_counting_proof_complexity_atlas`, `tfnp_pentagram_and_proof_complexity_grand_atlas`, `algebraic_gradient_superlinear_landscape_atlas`, `algebraic_proof_space_tradeoff_grand_atlas`, `parameterized_proof_complexity_grand_atlas`, `sub_pspace_game_induction_grand_atlas`, `interactive_and_probabilistic_proof_grand_atlas`, `implicit_complexity_seven_way_fp_and_pspace_atlas`, `master_static_vs_dynamic_algebraic_atlas`, `kaltofen_vp_factor_closure_atlas`, `tc0_wire_vs_gate_frontier_atlas`, `width_and_degree_tradeoff_optimality_grand_atlas`, `gpw_deterministic_lifting_grand_atlas`, `random_kcnf_proof_complexity_grand_atlas`, `intuitionistic_bounded_arithmetic_grand_atlas`, `disjunctive_cutting_planes_atlas`, `substructural_icc_grand_atlas`, `buss_thapen_interference_deletion_sr_grand_atlas`, `pigeonhole_variants_proof_and_tfnp_grand_atlas`, `algebraic_formula_vs_monomial_grand_atlas`, `esteban_galesi_messner_treeresk_space_grand_atlas`, `kullmann_autarky_deficiency_resolution_grand_atlas`, `second_order_tfnp_witnessing_atlas`, `sub_resolution_proof_complexity_hierarchy_atlas`, `hrubes_nonclassical_frege_frontier_grand_atlas`, `krajicek_implicit_proofs_grand_atlas`, `abrw_razborov_generator_grand_atlas`, `ls_lsplus_dag_interpolation_grand_atlas`, `multilinear_algebraic_proof_complexity_atlas`, `alekhnovich_razborov_branchwidth_resolution_grand_atlas`, `hrubes_wigderson_noncomm_division_grand_atlas`, `modular_counting_collapse_grand_atlas`, `perfect_matching_proof_complexity_atlas`, `algebraic_proof_automation_grand_atlas`, `graph_coloring_proof_complexity_grand_atlas`, `atserias_galesi_pudlak_mlk_grand_atlas`, `qbf_proof_space_grand_atlas`, `feasible_disjunction_constructive_proof_grand_atlas`, `algebraic_monomial_space_framework_grand_atlas`, `weak_pigeonhole_resolution_and_frege_atlas`, `aft_cdcl_width_and_restarts_grand_atlas`, `cook_reckhow_frege_invariance_atlas`, `tc0_division_and_vtc0_imul_grand_atlas`, `nisan_wigderson_depth3_partial_derivative_grand_atlas`, `proof_complexity_diagonalization_atlas`, `narrow_proofs_maximally_long_atlas`; proving `IPSLayerCollapse` for arbitrary-weight LTFs, `Random3CNFCPLowerBoundOpenProblem` at `k=3`, and full-PIND `∀Σ¹ᵇ`-conservativity into plain `IS¹₂` remain open) |

## Completed ordinary-language application

`ArithmeticSquareExecution.pa_uniformTables` proves the previously missing
uniform PA solver theorem for the actual encoded evaluator, with the packed
linear clock. `ordinary_switch`, under consistency of PA, now proves PA
certificate existence and metatheoretic nonprovability of each standard
candidate's certificate. The proof uses the internal compiler and execution
at arbitrary model parameters, not merely the standard correspondence.

This is the raw ordinary-language result for explicit program/coefficient/exponent
triples. It does not assert PA refutes each instance. Its quantifiers are unchanged.
The separate `ArithmeticRawProgramSwitch` now proves the stronger named-program
noncertification statement with the clock existentially quantified inside PA,
for its separately defined raw-program language.
`ArithmeticCertificateNormalForm` now supplies the supported Π₁ presentation for
the unchanged certificate; `WitnessBoundedSwitch` supplies a separate effective
trigger language with its own PA switch theorem.

`ArithmeticSquareConsequences` now also proves the translated Heyting double
negation, nonexistence and failure of stability. The faithful-reading existential
is unprovable directly by the root-model witness theorem. `ArithmeticFaithfulStability` additionally proves failure of stability for that
old faithful reading without assuming erasure. For the new supported certificate,
`ArithmeticCertificateNormalForm.faithful_consequences` proves faithful double
negation, nonexistence and nonstability using the completed erasure theorem. No
Heyting equivalence between the old and new faithful readings is inferred.

## Earlier completed arithmetic separation

`PNP.Incompleteness.classical_existence_without_certified_instance` proves:

```lean
theorem classical_existence_without_certified_instance
    [Entailment.Consistent Peano]:
    (Peano ⊢ existential) ∧ ∀ n: ℕ, Peano ⊬ instanceAt n
```

Here `⊢` is Foundation's actual first-order PA provability relation. The
statement is not an arbitrary predicate on Lean propositions. `counterexample`
is a Π₁ arithmetic formula, `existential` has Σ₂ complexity, and `instanceAt n`
substitutes the numeral for n. Its standard meaning is consistency at zero
and a contradiction-proof claim at a successor.

The existential proof uses classical completeness. The zero-instance exclusion
uses the formal second incompleteness theorem. Positive instances are refuted
using the real Δ₁ proof predicate and Σ₁ completeness for each finite code.
This establishes the PA portion of I.6. The follow-up now also proves
`Witnesses.pa_existence_without_heyting_existence`: PA proves the existential,
whereas the explicit `StandardRoot.Heyting` theory does not prove its faithful
intuitionistic reading. The root-model witness argument and HA-to-PA embedding
are actual proofs, not assumed interfaces. The presentation uses faithful NNF
readings of ordered-semiring base axioms and all closed parameterized induction
instances; no equivalence to an independently formalized HA presentation is
claimed.

## Original statements

| Claim | Checked contribution | Remaining obligation for the full source claim |
|---|---|---|
| I.1: primitive-recursive SAT matrix, Σ₂ existence, Π₁ certificate | **Completed (`SATCertificate`):** monotone bit-codec `satWord` (`Primrec`), internal `satWordDef`, literal `PrenexBounded` `satCert`, `satExists`, `satPsi`, `InP`/`InNP`, and `Primrec` Cook-Levin reduction `inNP_polyPrimrecReduces_satWord` | Does **not** settle whether `satExists` (`P = NP`) holds |
| I.2: HA numerical existence | **Completed (`HeytingKleeneSlash`):** Kleene-slash realizability proves full constructive numerical existence (`Heyting ⊢ ∃¹ A → ∃ n, Heyting ⊢ A/[↑n]`), disjunction property, and `OpenHeyting` equivalence | Equivalence to external non-`StandardRoot` HA presentations is not claimed |
| I.3: fixed PA/HA certificate equivalence | **Completed (`SATCertificate` + `BoundedTranslation`):** `satCert` is literally `PrenexBounded`, so `Peano` and `StandardRoot.Heyting` prove the exact same numeral instances without matrix negative-translation wrappers | Applies to `PrenexBounded` certificates; arbitrary classical formulas require negative translation |
| I.3: effective certificate conversion | **Completed (`NumericHeytingTranslation`):** `Primrec₂ validHeytingProof` (`44`-case completeness) and computable `Partrec` proof-code transformers `paToHeytingMap`, `paToHeytingCertMap`, `heytingToPaMap` (`0` `noncomputable` defs) | Proof-code maps use unbounded proof search (`Partrec`); no `Primrec` runtime bound or `Peano`-internal totality is claimed |
| I.4: HA E iff some PA certificate; weaker dichotomy | **Completed for ordinary SAT (`SATCertificate` + `HeytingKleeneSlash`):** constructive `Heyting` existence for `satCert` is unconditionally equivalent to a `Peano`-provable numeral solver certificate | Does **not** decide which branch of the classical dichotomy holds for ordinary SAT |
| I.5: PA E iff HA ¬¬E | **Completed for ordinary SAT (`SATCertificate`):** `PrenexBounded` erasure yields `Peano ⊢ satExists ↔ Heyting ⊢ ∼∼∃¹ (intuitionisticReading satCert)` without extra matrix translation | Removing `∼∼` (`OrdinaryQ1` / `OrdinaryQ2`) remains open for ordinary SAT |
| I.6: existential theorem without a provable numeral instance | **PA and explicit-presentation HA theorem completed**, with Π₁/Σ₂ syntax, proof coding, Gödel II, actual root soundness and countermodels | Not an ordinary SAT counterexample; no extraction from arbitrary PA existential proofs is claimed |
| I.7: finite candidate combination | **Completed (`SATCandidateCombiner`):** `Primrec combineCandidates`, uniform `Peano` soundness & branch correctness `pa_combineCandidates_branch`, and derivation of a `Peano` SAT certificate (`Heyting` existence) from any single `Peano`-proved finite disjunction/rectangle cover | Obtaining a `Peano`-proved finite rectangle/disjunction from bare `Peano ⊢ satExists` (`N03` / `OrdinaryQ1`) remains open |
| I.8: effective certificate search | **Completed (`NumericValidatorCode`, `ExtractorNumeral`):** pure `#[]`-axiom `PrimrecAST` `validRawCode` (`93` defs) and emitted `extractorCode` / `extractorCodeNumeral` equal to `NumericSearchTotalizer.extract` | Extraction time remains unbounded search (`Partrec`); no `Peano`-internal totality is claimed |
| I.8: proof transformation by enumeration | **Completed (`NumericHeytingTranslation.i08Convert`):** total-on-valid-inputs `Partrec` proof-code conversion over `ActualProofCoding` (`checkProofPeanoNat` / `validHeytingProof`) | Direct primitive-recursive syntax-directed proof normalization without search is separate |
| I.9: universal positive search | **Completed (`SATUniversalSearch`):** concrete `universalSearchCode` wrapping `MovingPacketSimulator`, zero false positives on unsatisfiable inputs, and polynomial positive-instance halting from any true/certified bit-supplier | Proving inside `Peano` that `satExists` implies polynomial runtime of `universalSearchCode` (`OrdinaryQ4`) remains open |
| I.9: explicit timeout yields a decider | **Completed (`SATUniversalSearch`):** concrete `timeoutSearchCode` yields a total polynomial-time SAT decider whenever supplied an explicit covering certificate/bound | Does **not** invent a polynomial timeout from bare `Peano ⊢ satExists` (`OrdinaryQ4` remains open) |
| I.10: named program with no provable numerical polynomial bound | **Completed (`ArithmeticRegisterExecution` + `SlowProgram`):** concrete `e_slow` for constant-false with `Peano`-provable correctness and `Peano`-provable `∃ c k` polynomial bound, yet under `[Consistent Peano]` no `Peano`-provable standard `(c, k)` (nor `Heyting`-extractable clock) | Proves clock non-extractability for a fixed constant-false program; does not separate `P` from `NP` |

## Stability and conditional-disproof statements

| Claim | Checked contribution | Remaining obligation |
|---|---|---|
| R01: stability iff conditional certification | **Completed (`SATCertificate` + `SATQuestions`):** instantiated directly on `PrenexBounded` `satCert` (`ordinaryQ2_iff_conditional_pa_cert`) alongside emitted `extractorCode` | Whether `OrdinaryQ2` holds unconditionally for SAT remains open |
| R01 negative-premise rule | **Completed (`BoundedWitnessSearch` + `SATCertificate` + `ExtractorNumeral`):** instantiated on unwrapped `satCert` with `#[]`-axiom `extractorCode` | Whether `Heyting` proves stability of `satCert` remains open |
| R02: if E is false, stability iff PA refutes E | **Completed (`SATCertificate` + `SATQuestions`):** instantiated directly on original `satCert` (`ordinaryQ2_of_false_iff_pa_refutes` and `ordinaryQ2_of_not_inP_iff_pa_refutes`) | Standard-model falsity (`¬InP satWord`) and `Peano` independence of `satExists` remain open mathematical hypotheses |
| R02: true but PA-independent separation obstructs stability | **Completed conditionally (`SATQuestions`):** follows for unwrapped `satCert` under explicit `¬InP satWord` and `Peano ⊬ ∼satExists` premises | Those premises are **not** established for ordinary SAT |
| R03: under PA E, HA E iff stability | **Completed (`SATCertificate` + `SATQuestions`):** proved directly for unwrapped `satCert` (`ordinaryQ2_of_pa_exists_iff_pa_cert`, `ordinaryQ1_iff_pa_cert_of_pa_exists`) | Unconditional `OrdinaryQ1` and `OrdinaryQ2` remain open |
| R04: finite failure implies PA refutation of a candidate | **Completed (`SATCertificate`):** numeralwise bounded-evaluation refutation inside `Peano` for any candidate failing a concrete SAT instance | Does not refute all polynomial-time candidates |

## Oracle proposal

| Claim | Checked contribution | Remaining obligation |
|---|---|---|
| O01: uniform primitive-recursive diagonal family | **Completed (`CircuitClosureOracle`, `CircuitClosureCollapse`, `ArithmeticCircuitClosure`, `ArithmeticOracleSchedule`, `OracleRawProgramLimit`):** proved both externally and uniformly inside `Peano` over the circuit-closure baseline `CircuitClosureOracle.bstar` | Uses `CircuitClosureOracle.bstar` (`docs/ARCHITECTURE_DECISION.md`); physical `V_S` collapse for `BoundedAcceptance.baseline` is retired as not planned |
| O02: extensional bounded fixed point | **Completed via non-self-referential witness switch (`OracleTrigger`, `ArithmeticOracleSchedule`, `OracleRawProgramLimit`):** prefix-preserving `leastHitDef` trigger equals `bstar` when unhit and stabilizes to the finite-extension family at the least hit | Syntactic oracle self-reference is retired as not planned in favor of witness-bounded switching |
| O03: PA-provable fixed point | **Completed via PA witness-switch characterization (`ArithmeticOracleSchedule`, `OracleRawProgramLimit`, `OracleCounterexample`):** `𝚫ᴬ₁` membership and uniform `Peano` case split between no-hit (`bstar`) and least-hit finite extension | Uses non-self-referential `leastHitDef` (syntactic self-reference retired as an alternative) |
| O04: certification transport under provable oracle equality | **Completed (`ArithmeticOracleCore.pa_oracle_trace_transport`):** uniform `𝗜𝚺₁`/`Peano` oracle-trace uniqueness and certification transport under `Peano`-provable wordwise oracle equality | Extensional equality in `ℕ` alone does **not** imply `Peano`-provable equality (`O08`) |
| O05: proof-sensitive counterexample | **Completed (`OracleCounterexample.o05_same_oracle_counterexample`):** under `[Entailment.Consistent Peano]`, `Peano` proves an oracle-SAT solver certificate exists for `counterexampleOracle` (`P^A = NP^A` via `OraclePhysicalTransducer`), yet no standard raw program `e` has a `Peano`-provable existential polynomial clock | Relativized theorem over `counterexampleOracle` / `bstar`; does **not** settle ordinary unrelativized SAT |
| O06: extension equals the baseline | **Completed (`OracleCounterexample.counterexampleOracle_eq_bstar` & `o06_heyting_consequences`):** under `[Entailment.Consistent Peano]`, `counterexampleOracle` equals `bstar` on every word in `ℕ`, and `Heyting` proves `∼∼∃¹` while proving neither `∃¹` nor Markov stability | Holds under `[Entailment.Consistent Peano]` |
| O07: the same oracle defeats Q1–Q4 | **Completed (`OracleCounterexample.o07_simultaneous_q1_q4_failure` & `o07_class_collapse_counterexample`):** one fixed computable `counterexampleOracle` simultaneously refutes relativized `Q1`–`Q4` (both negative-translated and faithful `PrenexBounded`, including same-`U` `RelativizedQ4`) | Oracle-relative failures do **not** resolve `OrdinaryQ1`–`OrdinaryQ4` |
| O08: extensional equality without PA-provable equality | **Completed (`OracleCounterexample.o08_extensional_equality_separation`):** under `[Consistent Peano]`, `counterexampleOracle = bstar` extensionally on all words, `bstar` has a concrete `Peano`-certified linear-time 1-query solver, and `Peano` proves neither wordwise nor point-specific equality | Illustrates the non-negotiable separation between `ℕ` truth and `Peano` provability |
| O09: no uniform oracle solver | **Completed unconditionally (`CircuitClosureCollapse.no_uniform_collapsing_solver` & `OraclePhysicalTransducer.no_uniform_class_collapsing_solver_unconditional`):** no single oracle program `e` decides `OracleCircuit.Sat A` across all collapsing oracles `A` ( whether `Sat A ∈ P^A` or full class collapse `NP^A ⊆ P^A`), even with oracle-dependent clocks `(c_A, k_A)` | Proved unconditionally without `[Consistent Peano]` |

The internal PA existence proof needs uniform family theorems because its
least proof code can be nonstandard. An external noncertification contradiction
can sometimes use numeralwise PA theorems after selecting an actual standard
least code; it should not be burdened with unnecessary uniformity assumptions.
The follow-up proposes a consistency switch that avoids syntactic self-reference.
Its finite binary-language core, finite automata, PR-preserving membership,
actual code compiler, elementary exponential domination, and internal least-proof
lemmas are now checked. `ConsistencySwitch.switch_theorem` proves the generic
PA implication with the actual uniform-family and equality-transport PA proofs
as explicit inputs; its translated HA consequences are also checked. The new
`LanguageTransport.ordinary_switch` discharges both transport inputs for its
actual ordinary-language certificate. The new comprehension and diagonal reduction derive the baseline and defeat obligations from family solvability and output exclusivity.
The generic bounded-input-length version additionally requires the PA prefix
condition. `PatternLanguage` discharges that condition for its actual coded
test-word family. The preceding square pass closes the actual uniform internal square-table solver and
`ArithmeticSquareExecution.ordinary_switch` supplies the raw ordinary-language
instance under PA consistency alone. Literal supported certificate syntax is
now proved for the same matrix/candidate meaning. A distinct witness-stage switch
now has PR membership and its own complete PA theorem.
The oracle instance remains unproved: the tagged PR bounded-acceptance predicate
is implemented, but its real exponential machine clock, collapse/finite-table
solver, and uniform PA interpreter/schedule proofs remain. `OracleFiniteSchedule` now supplies the actual external finite loop
and robustness proof; `OracleLimit`'s stabilization auxiliaries are unnecessary
for this fixed-p construction. Neither the ordinary compiler's runtime theorem
nor PR oracle membership supplies the baseline's exponential simulation cost.

## Effective extraction and open questions

| Claim | Result of this attempt |
|---|---|
| N01: computable no-counterexample interpretation of a PA proof | **Completed (`KreiselNCI`):** operational `Nat.Partrec.Code` controller `nciControllerOfCode` (`#[]` axioms) / `nciControllerCode` (`Classical.choice`-free) defeating every total recursive challenger for any `Peano`-proved `𝚺₂` sentence (`sat_kreisel_nci`) |
| Challenged success need not be global correctness | `Challenge.defeats_every_challenger`, `challenged_success_is_not_global`, and `KreiselNCI.obstructionOracleController_range_true_but_pa_uncertifiable` (`N02`) prove semantic challenge success / finite range does not yield a `Peano`-provable certificate |
| Least-counterexample search cannot be a total refuter if a correct candidate exists | `certificate_excludes_total_refuter` and concrete instances checked |
| N03: extract a global PA certificate from PA E | **Still unresolved for ordinary SAT.** `SATCandidateCombiner` and `KreiselNCI.ordinaryQ1_of_pa_certified_nci_rectangle` derive a `Peano` SAT certificate from any single `Peano`-proved finite rectangle/disjunction cover, while obtaining that `Peano` finite cover from bare `Peano ⊢ satExists` remains the open `OrdinaryQ1` question |
| §8.2 finite-testing converse | **Completed (`MinskyPartrec` + `SATPerturbation`):** `satCheck_hasPerturbationCompilers` discharges `CounterexampleSearch.HasPerturbationCompilers` for polynomial-clocked `satWord` `BinaryMachine` candidates (`satCandidateCheck_has_bound_iff_not_inP`, `satCheck_correctness_computable_iff_not_satExists`, and conditional `p_ne_np_iff_satCheck_of_correspondence` without assuming `P = NP` or `P ≠ NP`) |
| N04/N05: universal witness search and timeout | **Completed (`SATUniversalSearch`):** counted `MovingPacketSimulator` universal witness search `universalSearchCode` and certificate-justified timeout decider `timeoutSearchCode`, keeping object-level `OrdinaryQ4` explicitly separate |
| Q1–Q4 for ordinary SAT | **Not resolved (remain open).** `SATQuestions` defines neutral `OrdinaryQ1`–`OrdinaryQ4: Prop` and proves their logical equivalences and `R01`–`R03` characterizations without claiming unconditional truth or falsity; relativized `Q1`–`Q4` failures (`O07`) do not settle ordinary SAT |

The one-query example does not prove that every no-counterexample functional
has infinite range, or that no other extraction method can succeed. It only
refutes the inference from success at the selected challenge to that output's
global correctness.

## Verification and trust

The current snapshot passes **1,627 strict build jobs**, audits
**36,742 owned declarations** across **321 proof/support modules** (`322` total
`PNP/*.lean` files including `PNP/AxiomAudit.lean`), and passes all **eight
audit regressions**. Only `propext`, `Classical.choice`, and `Quot.sound` occur
in the transitive axiom closure, and a standalone three-tier `Lean.collectAxioms`
audit confirms zero axioms (`#[]`) on all pure AST/Code/evaluator/controller
definitions, `Classical.choice`-freedom on finite-table/prenex/NCI/constructive-Kannan/Razborov–Rudich
bridges, and `!Lean.isNoncomputable` on blueprint/translation/normalizer
maps. Source hashes are recorded in `verification.json` and `verification/`.
Earlier Waves 0–4 (`1,606` jobs, `26,820` declarations in `300` modules),
normal-form (`1,407` jobs, `5,944` declarations in `102` modules), and
square (`1,391` jobs, `5,198` declarations in `86` modules) counts below are
historical snapshots. Strict builds, the environment-wide axiom audit and all
eight audit regressions are required before packaging.

The current environment-wide audit and follow-up results supersede the original
124-named-declaration audit described below. Run `scripts/check.sh`; it imports
every local module and fails on any transitive axiom outside the exact list
`propext`, `Classical.choice`, `Quot.sound`. It covers private and generated declarations. Compilation treats warnings as
errors, rejecting proof holes even in anonymous examples that do not remain in
the environment. Regression tests exercise both protections, including imported
unused private axioms. Current counts and hashes are recorded in `verification.json`.

### Original snapshot

`./scripts/check.sh` completed successfully on 8 October 2026. The full Lake
build succeeded (1,256 jobs, including cached dependencies). The axiom audit
covered 124 explicitly named project definitions and theorems and found only
`propext`, `Classical.choice`, and `Quot.sound`. The project contains no added
axioms or proof holes.
`PNP/AxiomAudit.lean` prints the transitive axioms of all explicitly named
project definitions and theorems. Standard metatheoretic axioms are visible;
proofs in HA are not inferred merely because Lean uses classical logic.

The imported formalization is pinned to Foundation commit
`1fb01b72de546e1b50821fd05b1314a8d958583f`, using Lean and Mathlib 4.34.0.
The original generated archive was not available through the retrieved thread;
this is a fresh implementation of checked components from the full transcript.

Detailed correspondence audits are preserved as `oracle-audit.txt` and
`computational-notes.txt` beside this file.

## Counted machine and stronger raw-program pass

`BinaryCounter` gives exact physical step counts, numerical decrement/zero
correctness, composable exits and unchanged outside cells. `BinaryFuelProgram`
combines initialization and repeated countdown into one finite 13-state program:
from an isolated delimited `1^s0` field, exact runtime is `8*2^s+7*s+9`, returning
to the same delimiter with `s+1` zeros. It is a subroutine, not a Boolean answer
or a complete parser/simulator. The real countdown also visits every same-width Boolean assignment before
halting, including the width-zero assignment (`BinaryAssignmentEnumeration`).
A circuit callback is not inserted. `BinaryUnaryCopy` is a concrete restoring
unary copier with exact cost `3*n*n+8*n+3` and explicit reserved-target-blank
preconditions. The main counted universal simulator remains open.

`ArithmeticEvaluationPersistence` and `ArithmeticPowerLaws` supply arbitrary-model
successful-output uniqueness and explicit exponential domination.
`ArithmeticRawProgramDiagonal` uses them to defeat all internally quantified
polynomial clocks of each smaller raw program, and proves standard correspondence
with the existing external family. `ArithmeticFiniteCollection` and
`ArithmeticRectangularSupport` collect the internal finite support; the actual
rectangular rows/residual/execution proofs yield uniform linear solver existence.
`ArithmeticRawProgramSwitch` discharges all switch premises and obtains the
existential-clock noncertification conclusion under PA consistency. The new
matrix's negative-translated Heyting consequences are also proved.

See `COUNTED.md` for the exact contracts, limits and remaining machine work.

The final counted pass passes 1,426 strict build jobs, audits 6,785 owned declarations
in all 121 proof/support modules, and passes all eight audit regressions. Only
`propext`, `Classical.choice`, and `Quot.sound` occur in their transitive axiom closure.

## Unary decoder prerequisite pass

`BinaryUnaryCompare` proves a concrete restoring 24-state comparator with the
proposed exact counts and arbitrary exit rows/exterior frames. The supplied
sandbox candidate could not be retrieved; this is an independent implementation
of the described algorithm. `BinaryUnaryIncrement` and `BinaryUnaryClear` prove
all four compact-field updates, including moved delimiters, explicit reserved
blanks and exact physical counts. `BinaryUnaryRecord` supplies common scans.

`SquareShell` proves `walk n = Nat.unpair n` and intermediate coordinate bounds.
`BinaryTableAssembly` supplies counted caller continuations in global
coordinates. The 92-state `BinarySquareShell` computes an actual successor with
count at most `20*(a+b+3)^2` while conserving the explicit record capacity.
`BinaryUnpairDriver` accounts for source marking/restoration and all head travel
around successful body traces. `BinaryUnaryUnpair` fully instantiates that body
premise: one 101-state program restores the unary source and computes the actual
`Nat.unpair` fields in at most `24*(n+3)^3` transitions, using n+1 supplied blank
cells. Exact bounded execution and ordinary TM0/code bridges are checked.

`SelectedListDecoder` proves PR optional selection and exact instruction, step
and halt-observation agreement for every original numeric program code. It
retains present-zero instructions, present-empty rows and the existing halt
semantics. Its traversal/projection bounds are numerical work bounds. The
physical optional selector and complete instruction decoder remain open, as do
the packet parser, simulator tape operations/arena ledger, exponential baseline
machine clock, oracle collapse and uniform PA oracle instance. See `DECODER.md`
for exact contracts, provenance and remaining dependencies.

The final decoder pass passes 1,436 strict build jobs and all eight audit
regressions. Its environment-wide audit covers 7,318 owned declarations in 131
proof/support modules and finds only `propext`, `Classical.choice`, `Quot.sound`.
This adds ten modules and 533 declarations over the counted snapshot.

## Physical optional selector pass

The physical selector obligation recorded above is now closed.
`PromotionSelectorCandidate` preserves the inline tables from the complete
`source/selector-response.txt`. `BinaryUnaryPromotion` and
`BinaryPreparedPredecessor` prove their exact tape transformations and physical
counts; `BinaryEmptyPortAssembly` handles the unpairer's internal empty exit.
`BinarySelectorDriver`, `BinarySelectorRestoration` and `BinarySelectorDecodeBlocks`
prove the marked-index and arithmetic paths. `BinaryOptionalSelector.selects`
instantiates them into the literal 265-state table, with no assumed machine body.
It restores the index and exterior frames, resets scratch and distinguishes
absent from present zero. Its exact recurrence and stated polynomial runtime
are physical transition counts, with boundedRun/TM0/numerical-code bridges.

`BinarySelectorIndexReset` proves three actual symbol-tag reset programs with
new capacity C+I-a; the successful-row premise proves the next selector has
sufficient reserve. `BinaryOpcodeClassifier` restores its unary field and
classifies 0 through 5 versus at least 6 in at most 15 actual transitions.
`DecoderResources` bounds numerical payloads and labels reachable from the
original initializer without assuming a bound for arbitrary raw labels.

Prepared input and reserved workspace remain explicit premises. The working
code is consumed; an original program code needed for successor lookup must be
saved separately. Full physical selected instruction dispatch, packet parsing,
workspace preparation, target-tape operations, the universal runtime ledger,
exponential baseline clock, oracle collapse and uniform PA oracle instance
remain open. Earlier arithmetic/logical results are unchanged. `SELECTOR.md`
gives exact contracts, the corrected predecessor call boundary, and next steps.

The final selector pass passes 1,448 strict build jobs and all eight audit
regressions. Its complete audit covers 7,719 owned declarations in 143
proof/support modules and finds only `propext`, `Classical.choice`, `Quot.sound`.
This adds twelve modules and 401 declarations over the decoder snapshot.

## Counted instruction dispatcher pass (historical snapshot)

The full response is preserved as `source/dispatch-response.txt`. Its supplied
13-state copier and 2,610-state dispatcher are now physically verified. One
missing closing bracket in the candidate's block list was repaired; no
instruction rows changed. `BinarySelectedDispatch.dispatches` proves exact
physical execution with every linking transition charged, and
`intended_execution` discharges the original candidate contract. The proposed
quartic bound `256*(e+q+4)^4` is a bound on actual moves/writes.

The initial reserve is C>=3e+2. The saved program, actual supplied symbol, both
frames and footprint are preserved; q is consumed and replaced by the returned
label. Failure/halt clear the label. Active return validates even an empty
successor row, clears its payload, and leaves the successor. Halt observes the
actual symbol without successor lookup. Missing and present-zero codes remain
distinct. Empty standalone exits yield no Boolean machine answer. Arbitrary
caller rows are relocated by the builder and are not executed by the theorem.

`DispatchSemantics` connects output tags to the original machine's halt and
active-step semantics for every program number. This specification connection
does not perform a target action. The complete simulator still needs packet
validation/conversion and initialization, actual target-tape operations and
symbol acquisition, workspace preparation, charged transfers, fuel integration
and its full arena/runtime ledger. The exponential baseline machine, finite-table
oracle collapse and uniform PA oracle internalization remain open.

The full `./scripts/check.sh` passes 1,466 strict build jobs, audits all
8,205 owned declarations across 160 proof/support modules, and passes
all eight audit regressions. This adds 17 modules and 486 audited
declarations over the selector snapshot. Independent read-only reviews found
no defect in the new copier, assembly, layouts, branches, costs or semantics.

## Prepared moving-packet pass (historical snapshot)

`MovingPacketSimulator.intended_output` discharges the complete original
candidate contract. No action, fuel, dispatch or loop premise is assumed.
Both literal rotations take `5*ell+1` transitions. The counter excursion costs
`2*d+6+counterCost`. The complete runtime is bounded by
`(T+1)*(256*(2e+4)^4+7*(e+M+6)+9*width+31)` for every prepared configuration
with `q<=e` and `M>=4e+2`, where `T` is the binary fuel value. Halting is observed
before zero-fuel rejection. Only bounded output is reconstructed on terminal
paths; the consumed old label need not be restored.

The arbitrary frames remain the actual target tape, not uncharged storage.
`intermediate_span` and `bounded_prefix_span` bound actual intermediate tape
spans by initial prepared span plus the full budget. The existing enumeration
and TM0 semantics agree with the same machine and count.

The remaining ordinary external-input obligation is validation and charged
conversion of `0 U(e) U(|x|) x U(s)` to the prepared tape, including cleanup and
malformed inputs. No exponential baseline clock, baseline-plus-finite-table
collapse, or uniform PA oracle schedule theorem follows yet. The earlier
arithmetic, checker/extractor and external finite-schedule results remain closed.

The full `./scripts/check.sh` passes 1,490 strict build jobs, audits all
8,489 owned declarations across 184 proof/support modules, and passes all
eight audit regressions. This adds 24 modules and 284 audited declarations
over the dispatcher snapshot. Only `propext`, `Classical.choice`, and `Quot.sound`
occur in the transitive axiom closure. Independent read-only reviews found no
issue in the physical routines, composed output theorem, costs, or arena scope.

## Ordinary-input initializer and exponential baseline pass (historical snapshot)

`BinaryExternalInitialization.intended_initialization` proves the original
complete `ExternalInitializerCandidate.IntendedInitialization` without added
premises. The literal 484-state table is unchanged. Valid input
`0 U(e) U(n) x U(s)`, with `n=x.length`, reaches the exact requested physical
prepared configuration in

```
23e² + 33en + 10es + 6n² + 5ns + 175e + 108n + 43s + 299
  + (if s=0 then 0 else 10e+14)
```

transitions, at most `32*(input_length+1)^2`. Every malformed ordinary input
reaches an explicit false halt within `256*(input_length+1)^2` transitions.
Allocation creates the reserve and fuel by actual moves and writes, and cleanup
physically erases every nonblank parser marker. Blank-padding congruence then
preserves the same trace count and actual tape. It provides no free nonblank
storage. The rotation generators are instantiated through the new containing
table's actual lookups and return addresses.

`BinaryBooleanize` preserves valid active source steps and adds exactly one
terminal Boolean write, using the old source length for active-successor
validity and retaining opcode-zero halt semantics. Literal table assembly and
the charged ready transfer compose this with the prepared kernel.
`BinaryExternalDecider.intended_baseline` proves the original
`ExternalInitializerCandidate.IntendedBaseline` unconditionally:

```
evalCode baselineCode y (2^(5*y.length+18))
  = some (BoundedAcceptance.baseline y)
```

for every ordinary external word. `actual_moves` gives the same bound in
ordinary TM0 semantics with a physical Boolean head and halt; `prefix_span`
bounds every actual execution prefix by input length plus the clock plus one.
The full 3,402-state baseline table is unchanged. No earlier dispatcher or
prepared-kernel proof source was modified.

The full `./scripts/check.sh` passes 1,526 strict build jobs, audits all
8,963 owned declarations in 220 proof/support modules, and passes all eight
audit regressions. This adds 36 modules and 474 audited declarations over the
prepared-simulator snapshot. Only `propext`, `Classical.choice`, and `Quot.sound`
occur in the transitive axiom closure. Independent read-only reviews found no
defect in allocation, packet construction, rotations, cleanup, aggregate
initialization, or final scope.

The finite-table oracle-SAT evaluator, its one-query reduction, the actual
baseline-plus-finite-table collapse, and uniform PA oracle internalization
remain open. The completed ordinary-language switches and numerical
checker/extractor retain their earlier scopes. No P-versus-NP result follows.

## Returning-call and physical one-query pass

`BinaryFramedCall.intended_return` discharges the unchanged original supplied
returning-call contract for arbitrary nonempty source programs, caller exit rows,
result symbols and exterior frames. If the actual source halts in `t≤H` steps,
the literal compiled machine returns its Booleanized answer, erases the whole
copied input and scratch interval, restores the original caller head position,
and preserves both frames in at most `20*(H+n+2)` transitions. The paired-cell
invariant includes the empty-input marked blank cell and the extra right guard.
It neither validates malformed prepared layouts nor provides a timeout mechanism.

`BinaryFramedWeighted`, `BinaryFramedCounts`, and `BinaryFramedExact` prove the
exact count in terms of actual source opcodes:

```
2H+4 + 3*tL+5*tR+tW + 2*left_length + 8*visited_width + 2*left_guard + 9.
```

The guard/interval ledger turns this into the proposed bounds. Exact ordinary
TM0 transitions are exported. The compiled baseline has exactly 17,040 rows.
`BinaryFramedUnion.common_guard` proves that `2^(5N+19)` suffices for every
reserved-union query of length at most `N`, provided the actual guarded call
layout has already been prepared. No preparation cost is silently omitted.

`BinaryUnionDecider` proves the literal prefix-dispatched baseline-plus-reserved
finite-table program correct within `2^(5n+19)` on all ordinary words. The
successful Boolean halt is explicitly preserved under relocation. The existing
finite-table compiler remains noncomputable in Lean, so this result provides
fixed-table machine existence, not an executable uniform table compiler.

`OracleOneQuery.intended_query` discharges the unchanged original one-query
contract for every `e,a,b,A,x`. All writes, moves, scans and head restorations
are actual instructions. The singleton query is exactly
`BoundedAcceptance.encode e x (a*x.length+b)`, and the correct oracle answer
halts after exactly `(3*a+11)*x.length+3*e+3*b+20` transitions. Parameter-zero
and empty-input cases are included. Names, addresses and reference ranges are
proved for the actual parameter-generated program.

`OracleOneQueryApplication` supplies a concrete coded oracle reduction at clock
`(3*a+3*e+3*b+31)*(n+1)`, with its singleton transcript retained at that larger
budget. Its SAT specialization still requires an actual ordinary program
correct on all circuit input words, including malformed words, at `2^(a*n+b)`.
The one-query construction and runtime are fully discharged; that ordinary
circuit solver is the remaining computational premise.

The new candidates required only quoting Lean's reserved `prefix` identifier
and spacing `!=` after a field projection. Generated instructions, contracts,
encodings and proposed costs are unchanged. Existing closed machine and logical
proofs remain unchanged. The full `./scripts/check.sh` passes 1,556 strict build
jobs, audits 9,604 owned declarations across 250 proof/support modules, and
passes all eight audit regressions. This adds 30 modules and 641 audited
declarations. Only `propext`, `Classical.choice`, and `Quot.sound` occur in the
transitive axiom closure. Independent reviews found no material defect in the
complete framed-call or one-query/reduction tracks.

Remaining: physical long-guard workspace preparation, a restoring reader of
physical Boolean fields, counted circuit parsing/gate evaluation, and an
assignment loop containing actual evaluation calls. These must construct the
ordinary exponential-time `V_S`. The prospective ledger's linear-exponent
arithmetic is proved, but no corresponding execution is inferred. Full
finite-table collapse and uniform PA oracle internalization remain unproved.
No P-versus-NP conclusion is claimed.


## Returning physical Boolean-field reader pass

The unchanged 53-state candidate now satisfies both original contracts:
`IndexedBoolReader.intended_read` and `intended_bound`. For every prepared
unary index I, physical Boolean word x, arbitrary caller exit rows and exterior
frames, the reader restores the literal initial tape and head and returns at
27/39/51 according as `x[I]?` is absent/false/true. The anchor remains blank;
these are subroutine control-flow ports, not successful Boolean-output halts.

For k=min(I,|x|), actual execution costs exactly
`4*I*k+k*k+23*k+2*I+7 ≤ 5*I^2+25*I+7 ≤ 8*(I+2)^2`.
The forward proof commits an index marker only after moving a real source bit;
reverse traversal restores one marker and shifted bit per iteration. Equality
I=|x|, out-of-range I, index zero and empty words are included. Exact TM0 and
numerical prepared-run bridges are proved. There is no ordinary-input reader
initializer, and neither the gap nor the unary index is allocated by this table.

`BinaryFramedCapacity.fixed_capacity` applies the existing common-guard theorem
with a padded blank right frame. Every query of length at most N returns to
exactly the same cleared workspace, in at most `20*(2^(5*N+19)+N+2)` actual
transitions. Both prepared and final regions have fixed capacity, including
empty queries. This establishes reusable cleanup, not a loader.

The complete `Confined` trace certifies every intermediate state and constant
finite tape span. `IndexedBoolReaderPhysical.physical_prefix` proves signed head
positions stay in `[0,I+3+min(I,|x|)]` for every actual prefix, including an empty
left frame; neither exterior frame is visited. This is proved phase by phase,
not inferred from endpoint restoration.

The full `./scripts/check.sh` passes 1,573 strict build jobs, audits all 9,934
owned declarations across 267 proof/support modules, and passes all eight
regressions. This adds 17 modules and 330 declarations. The only axioms found
are `propext`, `Classical.choice`, and `Quot.sound`. Independent reviews found no
material defect in the reader, signed confinement, or fixed-capacity results.

Remaining (at the reader snapshot): a charged loader from the cleared region,
actual circuit parsing and gate evaluation on persistent fields, and the
assignment/evaluation loop needed for ordinary exponential-time `V_S`.

## Waves 0–4 completion pass (33 additive modules)

All 267 baseline proof/support modules above are preserved byte-for-byte intact.
Thirty-three additive modules (`89,246` lines, `+16,886` audited declarations)
resolve the architectural decision (`docs/ARCHITECTURE_DECISION.md`),
complete the circuit-closure oracle hierarchy and relativized counterexamples, complete the constructive Heyting,
primitive-recursive proof-predicate, symbolic normalizer/extractor, register
compiler, slow-program, Kreisel `NCI`, SAT combiner, universal witness search,
and perturbation-compiler tracks, and
formalize neutral equivalence bridges for the open ordinary SAT questions:

* **Wave 0 (`HFSWordTable`, `ArithmeticOracleCore`, `ExistentialClockErasure`):**
  Choice-free HFS word tables and `#[]`-axiom `wordRank`/`wordUnrank`; uniform
  `𝗜𝚺₁`/`Peano` 2-tape `OracleTapeMachine` semantics, trace uniqueness, and
  certification transport under `Peano`-provable wordwise oracle equality (`O04`); constructive `LJ` double-negation erasure for visible-`∃ c k`
  `PrenexBounded` raw-program certificates.
* **Wave 1 (`CircuitClosureOracle`, `CircuitClosureCollapse`,
  `ArithmeticCircuitClosure`, `SATCertificate`, `HeytingKleeneSlash`,
  `ReifiedPartrec`, `ComputablePeanoProof`, `ConstructivePrenex`,
  `ComputableTableCompiler`, `RawProgramSwitchSyntax`, `BinaryBlock`,
  `RegisterMachineBlock`):**
  Primitive-recursive circuit-closure baseline `CircuitClosureOracle.bstar` by
  strict query-length descent (distinct from `BoundedAcceptance.baseline`);
  external `(3 * encodeTableNat S + 31) * (|x| + 1)` 1-query collapse and
  uniform `Peano` 1-query collapse over internal HFS tables; monotone
  bit-codec `satWord`, `PrenexBounded` `satCert`, `R01`–`R04`, and `Primrec`
  Cook-Levin reduction; Kleene-slash numerical existence, disjunction
  property, and `OpenHeyting` equivalence; `#[]`-axiom `PrimrecAST`,
  `checkProofPeanoAST`/`Nat`/`Code`, `substNumeralNat`, and computable
  `toBlueprint`/`checkProofBlueprint`; choice-free prenex normalizer
; choice-free `|x| + 1`-step external table compiler;
  `PrenexBounded` raw-program switch syntax; relocatable `BinaryBlock`
  and `RegisterMachineBlock` compilers.
* **Wave 2 (`OracleComplexityClasses`, `OracleCircuitVerifier`, `MinskyPartrec`,
  `SATPerturbation`, `ArithmeticRegisterExecution`, `NumericHeytingTranslation`,
  `NumericValidatorCode`, `SATQuestions`, `PrimitiveProofPredicate`,
  `ArithmeticOracleSchedule`, `OracleRawProgramLimit`):**
  Physical `InPA`/`InNPA`, `(T + 1)`-gate verifier compilation, `LocalValid`
  gate-witness checking, and physical `inNPA_satBool`;
  `Partrec`-to-register halting compilation and §8.2 `HasPerturbationCompilers`
  for polynomial-clocked `satWord` `BinaryMachine` candidates; uniform
  `Peano` register execution; `Primrec₂ validHeytingProof` (`44`-case
  completeness) and `Partrec` proof-code transformers; `#[]`-axiom
  `validRawCode`; neutral `OrdinaryQ1`–`OrdinaryQ4` definitions and
  conditional equivalences; uniform `Peano` equivalence for
  `checkProofBlueprint` (uniform `Peano` equivalence) and symbolic `normalizedCertificateCode`
; specified-clock PA oracle switch; and 3-field
  `OracleLimit` all-clock PA defeat.
* **Wave 3 (`ExtractorNumeral`, `SlowProgram`, `OracleCounterexample`,
  `OraclePhysicalTransducer`):**
  `#[]`-axiom `extractorCode` and `extractorCodeNumeral` equal to
  `NumericSearchTotalizer.extract`; concrete `e_slow` for
  constant-false with `Peano`-provable `∃ c k` polynomial bound and
  non-certifiable standard `(c, k)` under `[Consistent Peano]` (`I.10`);
  same-oracle relativized counterexample `counterexampleOracle` establishing
  `O05`, `O06`, simultaneous `Q1`–`Q4` failure `O07`, and extensional vs.
  `Peano`-provable oracle equality separation `O08` under `[Consistent Peano]`; physical 2-tape Cook-Levin oracle tableau transducer proving
  `InPA A (satBool A) ↔ ∀ L, InNPA A L → InPA A L` and unconditional
  class-level non-uniformity `O09`.
* **Wave 4 (`KreiselNCI`, `SATUniversalSearch`, `SATCandidateCombiner`):**
  Operational `#[]`-axiom `nciControllerOfCode` / choice-free `nciControllerCode`
  defeating every total recursive challenger (`N01`); counted
  `MovingPacketSimulator` universal witness search `universalSearchCode` and
  certificate-justified timeout decider `timeoutSearchCode`; `Primrec`
  `combineCandidates` with uniform `Peano` branch execution deriving a `Peano`
  SAT certificate from any single `Peano`-proved finite rectangle/disjunction
  cover.

### Explicit scope and honesty boundaries (`AGENTS.md`)

1. **Ordinary `P vs NP` and `OrdinaryQ1`–`OrdinaryQ4` remain open:**
   No theorem resolves ordinary `P = NP`, `P ≠ NP`, `N03` finite-cover extraction
   from bare `Peano ⊢ satExists`, or object-level `Peano ⊢ satExists → Polytime(↑U)`.
2. **Five distinct modalities:** Truth in `ℕ`, `Peano` provability,
   `StandardRoot.Heyting` provability, computability (`Primrec`/`Partrec`), and
   counted physical `BinaryMachine` / `OracleTapeMachine` steps are kept strictly
   separate throughout.
3. **Baseline oracle distinction (`bstar ≠ BoundedAcceptance.baseline`):** The
   oracle collapse and counterexample theorems
   use `CircuitClosureOracle.bstar`; `BoundedAcceptance.baseline` is unchanged and
   its physical `V_S` collapse route plus syntactic oracle
   self-reference are retired as not-planned alternatives.
4. **Optional follow-up boundaries:** the optional raw-`Fixpoint`
   `Heyting` `∼∼` route (not needed by `PrenexBounded` certificates) and internal
   `Peano` arbitrary-width mixed-word trie compilation beyond `ComputableTableCompiler`'s external
   compiler and `ArithmeticCircuitClosure`/square/rectangular internal compilers remain optional
   refinements.

The full `./scripts/check.sh` passes **1,606 strict build jobs**, audits all
**26,820 owned declarations** across **300 proof/support modules**, and passes all
**eight audit regressions**, with only `propext`, `Classical.choice`, and
`Quot.sound` in the transitive axiom closure.
