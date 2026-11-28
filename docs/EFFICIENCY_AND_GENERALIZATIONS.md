# Proof-efficiency optimizations (`OPT-01`–`OPT-19`) and theorem generalizations (`G01`–`G29`)

Alongside the 33-module Waves 0–4 formalization (`docs/WAVES_0_4_SUMMARY.md`),
two read-only kernel-verified companion tracks profiled all **300**
`PNP/*.lean` proof/support modules (`116,459` non-comment code lines,
`1,625,874` lexical tokens, `686.5 MiB` of `.olean` artifacts) without altering
any of the 267 baseline modules:

1. **Strict 4D Pareto proof-efficiency and size optimizations (`OPT-01`–`OPT-19`):**
   Every accepted candidate improves verification speed/memory or source
   lines/tokens **without worsening any of the four dimensions** (declaration
   `#time` & process wall time, peak RSS, code/total lines, and lexical/whitespace
   tokens), while preserving 100% of exported declaration names, `isDefEq` types,
   computability (`!Lean.isNoncomputable`), and `Lean.collectAxioms` closures.
2. **Goal-preserving theorem generalizations (`G01`–`G29`):**
   Every accepted family strictly weakens preconditions or strengthens
   postconditions across `PNP` while providing a 1–3 line kernel-checked
   specialization proof recovering the exact original theorem signature, with
   zero new axioms and strict adherence to all `AGENTS.md` scope boundaries.

---

## 1. 4D Pareto proof-efficiency catalog (`OPT-01`–`OPT-19`)

### 1.1 Cumulative verified gains across 19 modules (`436` exported declarations)

| Metric (3-run interleaved medians, `v4.34.0` `-DElab.async=false -DwarningAsError=true`) | Baseline | Optimized | Net delta | Relative |
|---|---:|---:|---:|---:|
| Non-comment code lines | `5,833` | `4,466` | **`-1,367` lines** | **`-23.4%`** |
| Total lines | `6,606` | `4,957` | **`-1,649` lines** | **`-25.0%`** |
| Lean lexical tokens | `78,156` | `70,015` | **`-8,141` tokens** | **`-10.4%`** |
| Whitespace tokens | `50,698` | `44,468` | **`-6,230` tokens** | **`-12.3%`** |
| Declaration `#time` sum | `343,184 ms` | `163,675 ms` | **`-179,509 ms`** | **`-52.3%` (`2.10x` faster)** |
| Process wall-time sum | `442,660 ms` | `260,820 ms` | **`-181,840 ms`** | **`-41.1%`** |
| Serialized `.olean` sum | `74,007.4 KB` | `52,942.5 KB` | **`-21,064.9 KB`** | **`-28.5%` (`-20.57 MiB`)** |
| Peak RSS on top memory hotspot (`OPT-01`) | `3,480,468 KB` | `2,038,760 KB` | **`-1,441,708 KB`** | **`-41.4%` (`-1.38 GiB`)** |

### 1.2 Per-module verified summary

| ID | Target module & lines | Code lines (`Δ%`) | Lex tokens (`Δ%`) | `#time` ms (`Δ%`) | `.olean` KB (`Δ%`) | Core optimization technique |
|---|---|---:|---:|---:|---:|---|
| `OPT-01` | `EqualityTransport` (`L1–233`) | `199 → 136` (`-31.7%`) | `2,354 → 2,140` (`-9.1%`) | `78,824 → 2,413` (`-96.9%`) | `18,898.5 → 702.5` (`-96.3%`) | Replace exponential `int_prover` deduction-theorem SK blowup (`-1.38 GiB` RSS) with O(1) `Entailment` combinators |
| `OPT-02` | `ArithmeticCircuitClosure` (`L4625–4916`) | `285 → 234` (`-17.9%`) | `4,788 → 4,517` (`-5.7%`) | `53,551 → 6,409` (`-88.0%`) | `2,274.5 → 1,962.8` (`-13.7%`) | Abstract transparent `set ns` & `List.flatMap` behind parametric `range_flatMap_pair` (`8.36x` faster) |
| `OPT-03` | `ArithmeticRegisterExecution` (`L3673–4149`) | `469 → 367` (`-21.7%`) | `7,358 → 6,942` (`-5.7%`) | `19,322 → 19,152` (`-0.9%`) | `1,721.2 → 1,608.6` (`-6.5%`) | Scratch-clean `regSet_zero_of_eq` & shared `compileASTBlock` frame helpers (`-33.3 MB` RSS) |
| `OPT-04` | `PrimitiveProofPredicate` (`L956–1119`) | `163 → 116` (`-28.8%`) | `3,122 → 2,257` (`-27.7%`) | `2,058 → 1,808` (`-12.1%`) | `795.3 → 668.6` (`-15.9%`) | Deduplicate 7 `evalV_isUFormulaAST` tag-dispatch branches |
| `OPT-05` | `TranslationErasure` (`L20–285`) | `215 → 164` (`-23.7%`) | `2,434 → 2,256` (`-7.3%`) | `6,243 → 5,817` (`-6.8%`) | `1,653.4 → 1,644.0` (`-0.6%`) | Direct `FFL.Entailment` congruence combinators |
| `OPT-06` | `BoundedErasure` (`L11–275`) | `223 → 140` (`-37.2%`) | `2,905 → 2,540` (`-12.6%`) | `3,851 → 3,366` (`-12.6%`) | `591.4 → 483.8` (`-18.2%`) | Compact `FiniteContext` helpers + one-line `qfSchema` |
| `OPT-07` | `BoundedTranslation` (`L24–413`) | `318 → 217` (`-31.8%`) | `3,350 → 3,098` (`-7.5%`) | `6,539 → 3,128` (`-52.2%`) | `1,674.3 → 462.1` (`-72.4%`) | Replace `int_prover 1024` with typed `Entailment` equivalence combinators (`-114.5 MB` RSS) |
| `OPT-08` | `BinarySelectedDispatchExits` (`L19–205`) | `163 → 121` (`-25.8%`) | `2,363 → 1,901` (`-19.6%`) | `3,842 → 2,700` (`-29.7%`) | `296.1 → 245.1` (`-17.2%`) | Parametric two-branch `BinaryMachine` exit combinator |
| `OPT-09` | `NumericCheckerComputability` (`L18–449`) | `359 → 249` (`-30.6%`) | `4,299 → 4,132` (`-3.9%`) | `37,620 → 36,552` (`-2.8%`) | `8,171.4 → 8,194.4` (`+0.3%`) | Hoisted `@[local primrec]` parser/multiset combinators |
| `OPT-10` | `NumericRuleReconstruction` (`L16–328`) | `286 → 147` (`-48.6%`) | `3,749 → 2,831` (`-24.5%`) | `59,100 → 23,138` (`-60.8%`) | `4,580.6 → 4,821.0` (`+5.2%`) | Shared `@[local primrec]` rule-reconstruction combinators (`2.55x` faster) |
| `OPT-11` | `OracleCounterexample` (`L733–911`) | `159 → 152` (`-4.4%`) | `2,467 → 2,273` (`-7.9%`) | `5,196 → 5,056` (`-2.7%`) | `743.0 → 731.3` (`-1.6%`) | Pre-elaboration parametric `aux` abstraction in `O08` |
| `OPT-12` | `OracleRawProgramLimit` (`L3516–3697`) | `173 → 135` (`-22.0%`) | `2,134 → 2,049` (`-4.0%`) | `7,705 → 7,614` (`-1.2%`) | `542.7 → 539.9` (`-0.5%`) | Parametric `aux` + targeted `simp [hfq] at hval` |
| `OPT-13` | `NumericValidatorCode` (`L1293–1525`) | `210 → 159` (`-24.3%`) | `2,850 → 2,004` (`-29.7%`) | `9,451 → 5,271` (`-44.2%`) | `857.8 → 712.4` (`-17.0%`) | Replace `7.07 s` of `from rfl` kernel WHNF over `listCode` with `simp` |
| `OPT-14` | `ComputablePeanoProof` (`L1425–1838`) | `382 → 356` (`-6.8%`) | `5,903 → 5,761` (`-2.4%`) | `12,775 → 6,464` (`-49.4%`) | `4,570.5 → 3,910.4` (`-14.4%`) | Replace `6.91 s` bare `simp` over quoted `PeanoMinus` ASTs with `List.mem_map` |
| `OPT-15` | `OracleComplexityClasses` (`L16–458`) | `390 → 307` (`-21.3%`) | `4,772 → 4,215` (`-11.7%`) | `3,898 → 3,437` (`-11.8%`) | `1,355.1 → 1,110.4` (`-18.1%`) | Factored tape-congruence and `InPA`/`InNPA` closure lemmas |
| `OPT-16` | `OracleCircuitVerifier` (`L6305–6810`) | `447 → 394` (`-11.9%`) | `6,101 → 5,760` (`-5.6%`) | `7,820 → 6,619` (`-15.4%`) | `704.8 → 657.4` (`-6.7%`) | Consolidated `oracleCertPrenex`/`oraclePsi` substitution & `Heyting` bridges |
| `OPT-17` | `SATCertificate` (`L4040–4588`) | `509 → 396` (`-22.2%`) | `6,886 → 5,869` (`-14.8%`) | `11,843 → 11,815` (`-0.2%`) | `869.6 → 855.8` (`-1.6%`) | Typed domain projections (`Dom`, `MDom`, `ADom`) for Tseitin `Primrec` emitters |
| `OPT-18` | `SATUniversalSearch` (`L9396–10168`) | `664 → 502` (`-24.4%`) | `7,821 → 7,161` (`-8.4%`) | `12,162 → 11,647` (`-4.2%`) | `23,441.0 → 23,386.4` (`-0.2%`) | `[irreducible]` program codes & shared `searchBlock_lift_exec` |
| `OPT-19` | `SATCandidateCombiner` (`L13048–13375`) | `219 → 174` (`-20.5%`) | `2,500 → 2,309` (`-7.6%`) | `1,384 → 1,269` (`-8.3%`) | `266.2 → 245.6` (`-7.7%`) | Replace `cl_prover` bridges with O(1) `FFL.Entailment` combinators |

### 1.3 Empirically rejected anti-patterns (`REJ-01`–`REJ-06`)

Six candidate golfings that shortened lines at the expense of time/RAM (or vice
versa) were rejected under the 4D Pareto rule and documented as negative
engineering baselines:

1. **`REJ-01` (`int_prover 4096` on quantifier-guard lemmas in `BoundedErasure`):**
   Saved `47` lines (`-21.1%`) but timed out (`>180 s`, `>46.7x` slower) and
   spiked RSS by `+3.80 GiB` (`6.03 GiB`).
2. **`REJ-02` (10-lemma transition unrolling in `BinarySelectedDispatchExits`):**
   Saved `165 ms` (`-4.4%`) at the cost of `+20` code lines (`+12.3%`) and `+177`
   tokens.
3. **`REJ-03` (Untyped nested `mdp` inlining in `BoundedTranslation`):**
   Saved `83` lines but slowed elaboration by `+2.61%` from bidirectional
   typeclass unification across untyped nested `mdp` terms.
4. **`REJ-04` (22-lemma unioned `simp only` across 12 LK2 rules in `ComputablePeanoProof`):**
   Saved `53` lines but slowed `evalAST_mkCheckDerivationAST` (`+235 ms`) by
   trying every rule's rewrite equations on every branch.
5. **`REJ-05` (Post-elaboration `generalize` + `simp_all` in `OracleRawProgramLimit`):**
   Saved `47` lines (`-27.2%`) but slowed `allClockSwitchedOracleDef_nat` by
   **`23.4x`** (`167 ms → 3,912 ms`) via `kabstract` traversal and repeated
   context rewriting.
6. **`REJ-06` (`show ... = encDesc ... from rfl` in `NumericValidatorCode`):**
   Saved `59` lines (`-28.1%`) but forced raw kernel WHNF unfolding of `Encodable`
   and `listCode` (`~1,770 ms × 4 = 7,068 ms`, `+11.9%` total `#time`).

---

## 2. Goal-preserving theorem generalizations (`G01`–`G29`)

Across `45` modules (`29` families, `92` generalized theorems + `1`–`3` line
exact specialization proofs in 6 standalone `.lean` suites), key strengthenings
include:

* **Weakening `[V ⊧* Peano]` / `Peano ⊢` to finite-fragment `𝗜𝚺₁` and `𝗣𝗔⁻`
  (`G01`, `G09`, `G14`, `G23`, `G24`):**
  Exhibits square/rectangular residual predicates as `𝚫ᴬ₁` with explicit `𝚺ᴬ₁`
  complements (`ISigma1.pi1_succ_induction`) so `𝗜𝚺₁` proves uniform linear-time
  table compilation (`G01`); lifts foundational `BinaryMachine` coding/execution
  (`G24`), `RawProgramSwitchSyntax` (`G09`), `SlowProgram` (`G23`), and `I.6`
  incompleteness (`G14`, proved for every `𝗜𝚺₁ ⪯ T ⪯ Peano`) down to `𝗜𝚺₁ ⊢`
  (and `pa_output_tags` / `finite_proof_refutation` down to `𝗣𝗔⁻ ⊢`).
* **Exact `↔` characterization of `Entailment.Consistent Peano` via `SlowProgram`
  (`G23`):**
  Upgrades `[Consistent Peano] → ∃ c, halts in c * (|x| + 1)^2` for `e_slow` to
  an exact equivalence `Entailment.Consistent Peano ↔ ∃ c, ...` on `ℕ`.
* **Dropping `[Entailment.Consistent Peano]` and lifting `Heyting ⊢` to
  `OpenHeyting ⊢` & `OpenInduction.H ⊢` (`G02`, `G05`, `G13`, `G16`, `G21`,
  `G25`, `G26`):**
  Removes unneeded consistency assumptions from positive classical switches and
  constructive double-negation (`∼∼∃¹`) theorems across ordinary and oracle
  switches, proves 4-way and 5-way equivalences uniting `search(⌜A⌝).Dom`,
  `OpenHeyting ⊢`, `H ⊢`, `Heyting ⊢`, and `Peano` numeral witnessability, and
  strengthens `Witnesses` (`I.7`) unprovability to every `RootValid T`.
* **Eliminating `Classical.choice` (`G06`, `G09`, `G10`, `G18`, `G26`):**
  Constructs `#[]`-axiom `cookLevinMap`/`cookLevinCoeff`/`cookLevinDeg` with
  tighter degree `6 * max 1 (max kw kt)` (`G06`), `#[]`-axiom
  `constructiveRawCertMatrix` (`G09`), `#[]`-axiom `searchCode` with unique
  minimal `∃! extract` (`G10`), `[propext, Quot.sound]` wire-acyclic circuit
  validity (`G18`, upgrading `∃ gvals` to `∃! gvals`), and choice-free
  `(intuitionisticReading '' PeanoMinus)` base-certificate soundness (`G26`).
* **Oracle separations, unbounded-fuel `O09`, and multi-way `↔` bridges for
  `SATCandidateCombiner` & `SATUniversalSearch` (`G03`, `G04`, `G07`, `G08`,
  `G11`, `G12`, `G15`, `G17`, `G19`, `G20`, `G22`, `G27`–`G29`):**
  Proves 5-way extensional class equality `InNPA A = InPA A` and strengthens
  the uniform-solver obstruction (`O09` in `OraclePhysicalTransducer`) to refute
  any uniform `e` even when polynomial fuel is required
  *only* on `bstar` and **unbounded arbitrary fuel** is permitted on all other
  collapsing oracles (`G03`, `G27`); generalizes `O08` non-provable equality to
  yield a new separation for `ArithmeticOracleSchedule.specifiedSwitchedOracleDef` (`G12`);
  generalizes §8.2 perturbation equivalence (`SATPerturbation`) from `satWord` to any
  computable language with unboundedly long false instances (`G17`); upgrades
  all six `SATCandidateCombiner` `OrdinaryQ1`/`OrdinaryQ2` finite-cover theorems
  to exact 4-way `↔` equivalences (`G28`); and sharpens `SATUniversalSearch`'s
  timeout cutoff from `e + c + 1` to `max e c + 1` (up to `2^14 = 16,384x`
  smaller constant) alongside a 5-way `Peano`/`OpenHeyting`/`H`/`Heyting` `↔`
  equivalence (`G29`).

---

## 3. Installed whole-file 4D-Pareto replacements (`54 / 54` = `100%` of post-baseline modules)

Every single post-baseline module (`33 / 33` Waves 0–4 + `5 / 5` Beyond-PNP +
`12 / 12` Phase-1 Possibility Tree & Capstone + `4 / 4` Phase-2 Level-8 = **54 / 54
modules**) has a kernel-verified 4D-Pareto whole-file replacement installed in
`PNP/` (preserving 100% of the 267 baseline modules byte-for-byte untouched and
passing full `./scripts/check.sh` across all 321 proof/support modules):

* **33 / 33 Wave 0–4 backbone modules (`OPT-BB-01`–`OPT-BB-31` + `OPT-27`–`OPT-28`):**
  Cumulative `OPT-BB-01`..`OPT-BB-31` alone saves **`-198.98 MiB` (`-40.6%`) `.olean`**,
  **`-286.7s` wall**, **`-795.1s` CPU**, and **`-1,820` code lines**, led by
  `SATUniversalSearch` (`.olean` `200.0 → 34.9 MB` **`-82.6%`**, **`-5.28 GiB` RSS**),
  `ExtractorNumeral` (**`8.34x` faster wall `27.2 → 3.3s`**, **`-2.21 GiB` RSS**, Pattern 13),
  `OraclePhysicalTransducer` (**`-1.67 GiB` RSS**, `-46.3s` wall), `CircuitClosureCollapse`
  (**`2.30x` faster**, `-51.5%` `.olean`), `NumericHeytingTranslation` (`-43.0%` `.olean`),
  `MinskyPartrec` (`-42.5%` `.olean`), `ConstructivePrenex` (`-49.2%` `.olean`),
  `SATCertificate` (`-34.5%` wall), `OracleCounterexample` (`-27.1%` wall),
  `OracleComplexityClasses` (`1.51x` faster `#time`), `ArithmeticCircuitClosure` (`-24.8%` wall),
  and `RegisterMachineBlock` (`-22.2%` wall, `-18.8%` `.olean`, Pattern 14).
* **5 / 5 Beyond-PNP modules (`OPT-20`–`OPT-24`):** `SelfReduciblePSPACE`
  (`-19.4%` `#time`, `-78` lines), `TFNPUniversalQ4`, `AbstractBehavioralSwitch`,
  `Pi2AdviceVsSigma2Uniform`, and `UnextractableInvariants`.
* **16 / 16 Possibility Tree + Capstone + Level-8 modules (`OPT-T01`–`OPT-T14` + `OPT-25`–`OPT-26`):**
  `1,469 / 1,469` `Compat` checks passing across `OPT-T01`–`OPT-T14` (`-32.1%` `#time`,
  `-26.8%` wall, `-15.5%` `.olean`, `-1,634` code lines) plus `OPT-25`–`OPT-26`:
  `UniformSATRefuter` (**`4.63x` faster `#time`**, **`-2.83 GiB` RSS**),
  `WhiteBoxTableauDiagonal` (**`4.30x`**), `SATTimeSpaceTradeoff` (**`3.73x`**),
  `WindowCollapseAndMetaComplexity` (**`3.15x`**, `-70.5%` `.olean`), `NaturalProofsBarrier`
  (**`2.70x`**), `GrandBarrierSynthesis` (**`2.03x`**), `PigeonholeTreeResolution` (`1.54x`),
  `CoNPQuestionsAndKPT` (`1.46x`), `EasyWitnessWilliamsBridge` (`1.37x`),
  `SymmetricAlternationKannan` (`1.24x`, `-9.5%` `.olean`), `OptimalProofSystems` (`1.21x`,
  `-239 MB` RSS), `AC0ParityLowerBound` (`-9.0%` `#time`), `WilliamsPolynomialMethod`
  (`-8.2%` `#time`), `BinaryCrossingLowerBound` (`-369` lines), `ConstructiveKarpLipton`
  (`-143` lines), and `KannanTheorem`.
