/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Moore56SequentialMachineCore
import PNP.GM07SuccinctCellProbeCore
import PNP.EGWZ19SignalDetectionCore
import PNP.EGWZ19OneShotAndRestrictedBounds
import PNP.EGWZ19GeneralQuadLBAndTwoProcBarrierTheorem

/-!
# Signal Detection Space Complexity Atlas (Ellen–Gelashvili–Woelfel–Zhu, 2019/2021)

Unified public atlas for the complete formalization of:
- Faith Ellen, Rati Gelashvili, Philipp Woelfel, and Leqi Zhu,
  *Space Lower Bounds for the Signal Detection Problem*,
  36th International Symposium on Theoretical Aspects of Computer Science (STACS 2019),
  LIPIcs Vol. 126, Art. 26, pp. 26:1–26:13, `doi:10.4230/LIPIcs.STACS.2019.26`
  (journal version: *Theory of Computing Systems* 65:791–804, 2021,
  `doi:10.1007/s00224-020-09993-6`).

## Contents

1. **Unified Package (`EGWZ19SignalDetectionSpacePackage` & `egwz19_signal_detection_space_atlas`):**
   - Aggregates every theorem, lemma, protocol, inline strengthening, and erratum refutation from
     the paper:
     * Simple `m = 2^n` bitvector protocol (Section 1.2) — simultaneously oblivious,
       identical-signals, and blackboard-independent.
     * Exact `m = n + 1` one-shot characterization (`Lemma 5`, `Theorem 2`, Section 3) plus
       repaired `m = b * n + 1` `b`-shot upper bound and literal-prose refutation.
     * Exponential `m ≥ 2^n` lower bounds for identical signals (`Lemma 6`, `Theorem 4`),
       write-first / blackboard-independent read/write signallers (plus read-first refutation),
       and oblivious processes (`Theorem 3`, plus sequential dictionary reduction).
     * Unconditional general quadratic lower bound (`Lemmas 7–8`, paper `Theorem 1`
       `m ≥ n(n+1)/2`) sharpened inline to `m ≥ n(n+1)/2 + 1` for all `n : ℕ` (tight at
       `n = 0, 1, 2`).
     * Two-process `m = 16` proof-technique barrier (`Algorithm 1` Line 9, `Lemmas 9–12`),
       paired with explicit refutations of literal Prose Case 4 (breaking `Lemma 10` and reaching
       `5 > 3` reader-only values in violation of `Lemma 11`) and `both = false` initialization.
     * Sequential machine (`Moore56`) and static cell-probe (`GM07`) bridges.
2. **Kernel-Checked Concrete Witnesses:**
   - Verified concrete executions for `n = 3` one-shot separation, repaired vs. literal-prose
     `b`-shot (`n = 2, b = 2`), sharpened quadratic tightness at `n = 0, 1, 2`, `Algorithm 1`
     vs. Prose Case 4 at `n = 2`, and the `Moore56` oblivious blackboard machine trace.
-/

namespace PNP.EGWZ19SignalDetectionSpaceAtlas

open PNP.Moore56SequentialMachineCore
open PNP.GM07SuccinctCellProbeCore
open PNP.EGWZ19SignalDetectionCore
open PNP.EGWZ19SignalDetectionCore.SignalDetectionSys
open PNP.EGWZ19OneShotAndRestrictedBounds
open PNP.EGWZ19GeneralQuadLBAndTwoProcBarrierTheorem

/-! ## Section 1: Unified Theorem Package -/

section ClassicalPackage

open Classical

/-- Complete formal package bundling all theorems, upper bounds, lower bounds, inline
strengthenings, errata refutations, and `Moore56`/`GM07` bridges for Ellen–Gelashvili–Woelfel–Zhu
(STACS 2019 / TOCS 2021). -/
structure EGWZ19SignalDetectionSpacePackage : Prop where
  -- Section 1.2: `m = 2^n` bitvector protocol solves unrestricted signal detection and is
  -- simultaneously oblivious, identical-signals, and blackboard-independent.
  bitvector_upper :
    ∀ n : Nat,
      Fintype.card (Fin n → Bool) = 2 ^ n ∧
      (bitvectorProtocol n).SolvesSignalDetection ∧
      (bitvectorProtocol n).IsOblivious ∧
      (bitvectorProtocol n).HasIdenticalSignals ∧
      (bitvectorProtocol n).HasBlackboardIndependentSignaller
  -- Section 3 (Theorem 2 & Lemma 5): exact `m = n + 1` one-shot characterization for all `n`.
  oneshot_exact :
    ∀ n : Nat,
      (Fintype.card (Option (Fin n)) = n + 1 ∧ (oneShotProtocol n).SolvesOneShot) ∧
      (∀ {V S_s S_r : Type} [Fintype V] (sys : SignalDetectionSys n V S_s S_r),
        sys.SolvesOneShot → n + 1 ≤ Fintype.card V)
  -- Section 3 (`b`-shot): repaired `m = b * n + 1` protocol + literal-prose refutation.
  bshot_repaired_and_refutation :
    (∀ n b : Nat,
      Fintype.card (Option (Fin n × Fin b)) = b * n + 1 ∧
      (bShotProtocol n b).SolvesBoundedShot b) ∧
    ¬ (bShotLiteralProseBuggy 2 2).SolvesBoundedShot 2
  -- Section 4 (Lemma 6 & Theorem 4): identical signals force `m ≥ 2^n` (`≥ n` bits).
  identical_signals_lb :
    ∀ {n : Nat} {V S_s S_r : Type} [Fintype V] (sys : SignalDetectionSys n V S_s S_r),
      sys.SolvesSignalDetection → sys.HasIdenticalSignals →
      2 ^ n ≤ Fintype.card V ∧ n ≤ Nat.log 2 (Fintype.card V)
  -- Section 4 (read/write signaller corollary): blackboard-independent (write-first) signallers
  -- force `m ≥ 2^n`, while read-first signallers can branch on reader writes.
  write_first_signaller_and_refutation :
    (∀ {n : Nat} {V S_s S_r : Type} [Fintype V] (sys : SignalDetectionSys n V S_s S_r),
      sys.SolvesSignalDetection → sys.HasBlackboardIndependentSignaller →
      2 ^ n ≤ Fintype.card V ∧ n ≤ Nat.log 2 (Fintype.card V)) ∧
    (readFirstSignallerCounterexample.exec readFirstSignallerCounterexample.initConfig
      [.reader ⟨0, Nat.zero_lt_one⟩, .sig]).bb ≠
    (readFirstSignallerCounterexample.exec readFirstSignallerCounterexample.initConfig
      [.sig]).bb
  -- Section 5 (Theorem 3) & Section 1.4: oblivious processes force `m ≥ 2^n`, and any sequential
  -- dictionary reduces to an oblivious signal detection protocol.
  oblivious_lb_and_dict :
    (∀ {n : Nat} {V S_s S_r : Type} [Fintype V] (sys : SignalDetectionSys n V S_s S_r),
      sys.SolvesSignalDetection → sys.IsOblivious →
      2 ^ n ≤ Fintype.card V ∧ n ≤ Nat.log 2 (Fintype.card V)) ∧
    (∀ {n : Nat} {V : Type} (D : SeqDictionary n V),
      D.toObliviousSys.IsOblivious ∧ D.toObliviousSys.SolvesSignalDetection)
  -- Section 6 (Lemmas 7–8 & sharpened Theorem 1): unconditional `m ≥ n(n+1)/2 + 1` for all `n`
  -- (and hence `m ≥ n(n+1)/2`), plus concrete necessity witness for Lemma 7 recurrence.
  general_sharpened_quad_lb :
    (∀ {n : Nat} {V S_s S_r : Type} [Fintype V] (sys : SignalDetectionSys n V S_s S_r),
      sys.SolvesSignalDetection →
      n * (n + 1) / 2 + 1 ≤ Fintype.card V ∧ n * (n + 1) / 2 ≤ Fintype.card V) ∧
    ((bitvectorProtocol 2).exec (bitvectorProtocol 2).initConfig
      (deltaSched 2 0 1 (by omega) (by omega))).bb =
    ((bitvectorProtocol 2).exec (bitvectorProtocol 2).initConfig
      (deltaSched 2 0 2 (by omega) (by omega))).bb
  -- Section 7 (Algorithm 1 & Lemmas 9–12): `m = 16`, `n = 2` correct protocol with
  -- `v(C s r_0) = v(C s r_1)` and `≤ 3` `{r_0, r_1}`-only blackboard values from every reachable `C`.
  two_proc_barrier :
    Fintype.card TwoProcBB = 16 ∧
    alg1Protocol.SolvesSignalDetection ∧
    (∀ C, alg1Protocol.Reachable C → ∀ i : Fin 2,
      ((C.readerState i).t, (C.readerState i).p) ≠
        ((alg1Protocol.step (alg1Protocol.step C .sig) (.reader (otherReader i))).bb.track,
          (alg1Protocol.step (alg1Protocol.step C .sig) (.reader (otherReader i))).bb.pos)) ∧
    (∀ C, alg1Protocol.Reachable C →
      (alg1Protocol.step (alg1Protocol.step C .sig) (.reader ⟨0, by omega⟩)).bb =
        (alg1Protocol.step (alg1Protocol.step C .sig) (.reader ⟨1, by omega⟩)).bb) ∧
    (∀ C, alg1Protocol.Reachable C →
      (Finset.univ.filter (fun v : TwoProcBB =>
        ∃ α : Schedule 2, ReaderOnly α ∧ (alg1Protocol.exec C α).bb = v)).card ≤ 3)
  -- Section 7 errata witnesses: literal Prose Case 4 breaks Lemmas 10 and 11 (`5 > 3`), and
  -- `both = false` initialization breaks Lemmas 9 and 10.
  prose_case4_and_init_refutations :
    let r0 : Proc 2 := .reader ⟨0, by omega⟩
    let r1 : Proc 2 := .reader ⟨1, by omega⟩
    let C := alg1ProseCase4Buggy.exec alg1ProseCase4Buggy.initConfig [r0, .sig, r1]
    let Cs := alg1ProseCase4Buggy.exec alg1ProseCase4Buggy.initConfig [r0, .sig, r1, .sig]
    let C0 := alg1BothFalseInit.exec alg1BothFalseInit.initConfig [r0]
    (alg1ProseCase4Buggy.step (alg1ProseCase4Buggy.step C .sig) r0).bb ≠
      (alg1ProseCase4Buggy.step (alg1ProseCase4Buggy.step C .sig) r1).bb ∧
    5 ≤ (Finset.univ.filter (fun v : TwoProcBB =>
      ∃ α : Schedule 2, ReaderOnly α ∧ (alg1ProseCase4Buggy.exec Cs α).bb = v)).card ∧
    (alg1BothFalseInit.step (alg1BothFalseInit.step C0 .sig) r0).bb ≠
      (alg1BothFalseInit.step (alg1BothFalseInit.step C0 .sig) r1).bb
  -- Anchored bridges into `Moore56SequentialMachineCore` and `GM07SuccinctCellProbeCore`.
  moore56_and_gm07_bridges :
    (∀ {n : Nat} {V S_s S_r : Type} (sys : SignalDetectionSys n V S_s S_r) C α,
      sys.toMooreMach.run C α = sys.exec C α) ∧
    (∀ {n : Nat} {V S_s S_r : Type} (sys : SignalDetectionSys n V S_s S_r),
      sys.IsOblivious → ∀ C α, sys.obliviousBlackboardMach.run C.bb α = (sys.exec C α).bb) ∧
    (∀ {D V : Type} [Fintype D] [Fintype V] (enc : D → V),
      Function.Injective enc → Fintype.card D ≤ Fintype.card V) ∧
    (∀ {V : Type} [Fintype V] {k : Nat},
      2 ^ k ≤ Fintype.card V →
      k ≤ Nat.log 2 (Fintype.card V) ∧ 2 ^ Nat.log 2 (Fintype.card V) ≤ Fintype.card V)

/-- **Master Atlas Theorem (`egwz19_signal_detection_space_atlas`):** Constructs the complete
verified package of Ellen–Gelashvili–Woelfel–Zhu (STACS 2019 / TOCS 2021). -/
theorem egwz19_signal_detection_space_atlas : EGWZ19SignalDetectionSpacePackage where
  bitvector_upper := fun n =>
    ⟨bitvectorProtocol_card n, bitvectorProtocol_solves n, bitvectorProtocol_isOblivious n,
      bitvectorProtocol_hasIdenticalSignals n,
      bitvectorProtocol_hasBlackboardIndependentSignaller n⟩
  oneshot_exact := theorem2_oneShot_tight
  bshot_repaired_and_refutation :=
    ⟨fun n b => ⟨bShotProtocol_card n b, bShotProtocol_solves n b⟩,
      bShotLiteralProseBuggy_fails⟩
  identical_signals_lb := fun _ hsol hid =>
    theorem4_identicalSignals_lower_bound hsol hid
  write_first_signaller_and_refutation :=
    ⟨fun _ hsol hbi => corollary_writeFirstSignaller_lower_bound hsol hbi,
      readFirstSignaller_violates_bb_eq⟩
  oblivious_lb_and_dict :=
    ⟨fun _ hsol hobl => theorem3_oblivious_lower_bound hsol hobl,
      fun D => ⟨D.toObliviousSys_isOblivious, D.toObliviousSys_solves⟩⟩
  general_sharpened_quad_lb :=
    ⟨fun _ hsol =>
      ⟨theorem1_general_sharpened_lower_bound hsol, theorem1_general_lower_bound hsol⟩,
      bitvector2_init_collides_delta⟩
  two_proc_barrier :=
    ⟨twoProcBB_card, lemma12_alg1_solves,
      fun _ hreach i => lemma9_alg1_pair_distinct hreach i,
      fun _ hreach => lemma10_alg1_sig_readers_eq hreach,
      fun _ hreach => lemma11_alg1_readerOnly_card_le_three hreach⟩
  prose_case4_and_init_refutations :=
    ⟨alg1ProseCase4Buggy_refutes_lemma10.2,
      alg1ProseCase4Buggy_refutes_lemma11,
      alg1BothFalseInit_refutes_lemma9_and_lemma10.2.2⟩
  moore56_and_gm07_bridges :=
    ⟨fun sys C α => sys.toMooreMach_run_eq_exec C α,
      fun _ hobl C α => obliviousBlackboardMach_run_eq_bb hobl C α,
      fun enc hinj => card_le_bb_via_succinctDS enc hinj,
      fun h => bitSpace_le_log2_card h⟩

end ClassicalPackage

/-! ## Section 2: Kernel-Checked Concrete Witnesses -/

/-- Concrete `n = 3` one-shot witness: the four Theorem 2 schedules `oneShotTestSched 3` produce
four pairwise distinct blackboard values on `oneShotProtocol 3` (`m = 3 + 1 = 4`). -/
theorem witness_oneShot_n3_four_distinct_values :
    let sys := oneShotProtocol 3
    let v0 := (sys.exec sys.initConfig (oneShotTestSched 3 ⟨0, by omega⟩)).bb
    let v1 := (sys.exec sys.initConfig (oneShotTestSched 3 ⟨1, by omega⟩)).bb
    let v2 := (sys.exec sys.initConfig (oneShotTestSched 3 ⟨2, by omega⟩)).bb
    let v3 := (sys.exec sys.initConfig (oneShotTestSched 3 ⟨3, by omega⟩)).bb
    v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v2 ≠ v3 := by
  decide

/-- Concrete `n = 2, b = 2` contrast witness: on `[r_0, r_1, s, r_0, r_1]` followed by `r_1`,
the repaired `bShotProtocol 2 2` correctly returns `false` while `bShotLiteralProseBuggy 2 2`
falsely returns `true`. -/
theorem witness_bshot_repaired_vs_buggy_n2_b2 :
    let r0 : Proc 2 := .reader ⟨0, by omega⟩
    let r1 : Proc 2 := .reader ⟨1, by omega⟩
    let sched : Schedule 2 := [r0, r1, .sig, r0, r1]
    (bShotProtocol 2 2).readerOut
      ((bShotProtocol 2 2).exec (bShotProtocol 2 2).initConfig sched) ⟨1, by omega⟩ = false ∧
    (bShotLiteralProseBuggy 2 2).readerOut
      ((bShotLiteralProseBuggy 2 2).exec (bShotLiteralProseBuggy 2 2).initConfig sched)
        ⟨1, by omega⟩ = true := by
  decide

/-- Arithmetic tightness witness for sharpened Theorem 1: `n(n+1)/2 + 1` matches `2^n` tightly at
`n = 0, 1, 2` (`1, 2, 4`) and strictly separates from `2^3 = 8` at `n = 3` (`7 < 8`). -/
theorem witness_sharpened_quad_tight_n0_n1_n2 :
    0 * (0 + 1) / 2 + 1 = 2 ^ 0 ∧
    1 * (1 + 1) / 2 + 1 = 2 ^ 1 ∧
    2 * (2 + 1) / 2 + 1 = 2 ^ 2 ∧
    3 * (3 + 1) / 2 + 1 = 7 ∧
    7 < 2 ^ 3 := by
  decide

/-- Concrete `n = 2` contrast witness for `Algorithm 1` vs. literal Prose Case 4 on `[r_0, s, r_1]`:
`Algorithm 1` Line 9 satisfies `v(C s r_0) = v(C s r_1) = (false, false, false, false)`, while
Prose Case 4 splits into `(false, true, false, false) ≠ (false, false, false, false)`. -/
theorem witness_alg1_vs_prose_case4_n2 :
    let r0 : Proc 2 := .reader ⟨0, by omega⟩
    let r1 : Proc 2 := .reader ⟨1, by omega⟩
    let Cgood := alg1Protocol.exec alg1Protocol.initConfig [r0, .sig, r1]
    let Cbad := alg1ProseCase4Buggy.exec alg1ProseCase4Buggy.initConfig [r0, .sig, r1]
    (alg1Protocol.step (alg1Protocol.step Cgood .sig) r0).bb = ⟨false, false, false, false⟩ ∧
    (alg1Protocol.step (alg1Protocol.step Cgood .sig) r1).bb = ⟨false, false, false, false⟩ ∧
    (alg1ProseCase4Buggy.step (alg1ProseCase4Buggy.step Cbad .sig) r0).bb =
      ⟨false, true, false, false⟩ ∧
    (alg1ProseCase4Buggy.step (alg1ProseCase4Buggy.step Cbad .sig) r1).bb =
      ⟨false, false, false, false⟩ := by
  decide

/-- Concrete `Moore56` quotient-machine trace witness: running `obliviousBlackboardMach` for
`bitvectorProtocol 2` along `[s, r_0, r_1, s, r_0]` produces the exact blackboard vector
`(false, true)` matching `bitvectorProtocol 2` execution. -/
theorem witness_moore56_bitvector_trace :
    let r0 : Proc 2 := .reader ⟨0, by omega⟩
    let r1 : Proc 2 := .reader ⟨1, by omega⟩
    let sched : Schedule 2 := [.sig, r0, r1, .sig, r0]
    let bb := (bitvectorProtocol 2).obliviousBlackboardMach.run
      (bitvectorProtocol 2).initConfig.bb sched
    bb ⟨0, by omega⟩ = false ∧ bb ⟨1, by omega⟩ = true := by
  decide

end PNP.EGWZ19SignalDetectionSpaceAtlas
