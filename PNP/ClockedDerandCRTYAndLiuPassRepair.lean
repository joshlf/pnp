/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.CRTY23IteratedHSGAndCircuitLB
import PNP.LiuPass23LeakageResilientDerand
import PNP.ClockedAlternationCore
import PNP.HeytingFPBinaryBridge
import PNP.CuttingPlanesWordArith
import PNP.BinaryRatPolyWordCore

/-!
# Clocked Soundness Repair for `CRTY '23` and `Liu–Pass '23`

This module provides an additive, zero-tracked-edit soundness audit and clocked repair for:

1. **Chen–Rothblum–Tell–Yogev (`CRTY '23`, *J. ACM* 70(4):1–62, `doi:10.1145/3593581`;
   preliminary *FOCS 2020*, `doi:10.1109/FOCS46700.2020.00010`):**
   - **Refutation of unclocked/miscalibrated legacy carriers:** proves
     `crty23_not_prbpp_in_iosubexp` (witnessed at `invE = 4, n = 3` where `2^(3/4 + 1) = 2 < 3`),
     `crty23_prbpp_in_ionsubexp_trivial` (unclocked `IONonDetCAPPEstimator` collapse with
     `scale = 24`), `crty23_neth_bootstrap_isEmpty` (`IsEmpty CRTYNethBootstrap`), and
     `crty23_unclocked_ntime_uniform_collapse` (unclocked `NTIMEUniformB2Circuits` collapses
     non-uniform `HasB2Size` into time `0`).
   - **Repaired clocked carriers:** defines a canonical prefix-free `B2Circuit` codec
     `encodeB2Circuit`/`decodeB2Circuit` with leading `[false, false]` guard bits and logarithmic
     wire-index bit-length bound, plus clocked `BinaryMachine` transducer carriers
     `ClockedIODetCAPPEstimator`, `ClockedAADetCAPPEstimator`, `ClockedIONonDetCAPPEstimator`,
     `ClockedNTIMEUniformB2Circuits`, `ClockedIONTIMEUniformB2Circuits`, and
     `ClockedCRTYNethBootstrap`.
   - **Inhabitedness and anti-collapse:** proves physical exponential-time brute-force
     inhabitedness of `ClockedIODetCAPPEstimator` via a compiled `BinaryMachine.Program`,
     1-step impossibility anti-collapse (`IsEmpty` for both deterministic and nondeterministic
     1-step estimators), countable diagonalization anti-collapse for
     `ClockedNTIMEUniformB2Circuits`, consistency models of the re-anchored `NETH` equivalence
     graph, and re-anchored low-end and high-end `NETH` equivalences.

2. **Liu–Pass (`CCC '23`, LIPIcs 264:32, `doi:10.4230/LIPIcs.CCC.2023.32`):**
   - **Refutation of unclocked legacy carriers:** proves `liupass23_no_almost_all_leakage_hard`
     (unconstrained `att x _ _ := f x` breaks every `f` at leakage `0`),
     `liupass23_not_enum_complete` (Cantor diagonalization refuting `hEnumComplete`), and
     `liupass23_prbpp_subset_dtime_trivial` (unclocked `decider : Word → Bool` collapse).
   - **Repaired purely countable clocked carriers:** replaces function-valued attacker pairs with
     pure `Nat × Nat` program-code pairs `ClockedLeakageAttackerPair` with fixed class-level coin
     budget `coinBudget`, full `(x, z, c)` leakage evaluation `evalClockedLeak` unwrapping
     `Option Word`, and unconditional surjective enumeration `enumClockedPair` via `Nat.unpair_pair`
     discharging `hEnumComplete` completely.
   - **Unconditional non-vacuity and anti-collapse:** proves the randomized-leakage double-counting
     bound `clocked_leakage_counting_bound`, constructs an unconditional explicit length-preserving
     function achieving `ClockedAlmostAllLeakageHard T (fun n => n - 3 * Nat.clog 2 n) coinB`
     for all `n ≥ 36`, refutes hardness of the identity function via an explicit clocked
     `BinaryMachine.Program` attacker, proves 1-step and polynomial-time diagonal anti-collapse
     for `ClockedPrBPPSubsetDTIMEClass`, and re-anchors all six flagship `Liu–Pass '23` theorems
     with zero enumeration hypotheses.
-/

set_option autoImplicit false

namespace PNP.ClockedDerandCRTYAndLiuPassRepair

open PNP.OracleCircuit (Word)
open PNP.NearMaxCircuitAndLinearBounds
  (B2Op B2Out B2Gate B2Circuit ComputesB2Slice HasB2Size evalB2Gates padInput padInput_eq_self)
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff wordsOfLen_length)
open PNP.ClockedAlternationCore
  (bmEvaluate bmEvaluate_eq_evaluate bmEvaluate_mono_fuel bmTuple2 bmTuple3 bmTuple4)
open PNP.HeytingRefutationLattice
  (pairWord unpairWord fstWord sndWord pairWord_length fstWord_pairWord sndWord_pairWord
   fstWord_length_le sndWord_length_le unpairWord_pairWord pairWord_inj)
open PNP.HeytingFPBinaryBridge
  (evalTransducer evalTransducer_spec haltWordOutput isHaltConfig tapeWord readTapePrefix
   BMTransducerWitness BMPolyTimeFn CorePolyTimeFn corePolyTimeFn_iff_bmPolyTimeFn
   core_id core_const core_comp core_pair core_append core_eq core_ite core_iteBool
   core_fst core_snd core_tailW core_consBit core_headBit core_isNil
   core_fst_of core_snd_of core_tailW_of core_consBit_of core_isNil_of
   core_loopBits_bounded bmPolyTimeFn_id bmPolyTimeFn_const bmPolyTimeFn_comp
   bmPolyTimeFn_pair bmPolyTimeFn_fst bmPolyTimeFn_snd bmPolyTimeFn_of_add_two
   SProg SState SRuns SRun compileSProg compileSProg_exec compileSProgToBM initSState
   RProg RState RRuns RRun compileRProg compileRProg_runs initRState rtotalLen
   shiftBMRow stoList warena wslot blanks rView supd totalLen)
open PNP.CuttingPlanesWordArith
  (encodeNatB decodeNatB decodeNatB_nil decodeNatB_cons decodeNatB_encodeNatB
   isCanonNatB isCanonNatB_encodeNatB trimZerosW trimZerosW_spec core_trimZerosW_of
   core_isCanonNatB_of addNatB addNatB_spec core_addNatB_of subNatB subNatB_spec core_subNatB_of
   ltNatB ltNatB_iff core_ltNatB_of core_headBool_of core_notW core_orW core_xorW
   core_revW_of core_out_bound pairWord_of_unpair_isSome)
open PNP.BinaryRatPolyWordCore (encodeNatB_length_le_log2)

/-! ## Section 1: Shared Clocked `BinaryMachine` Bridge & 1-Step Locality Lemmas -/

/-- Definitional agreement between `bmTuple2` and `pairWord`. -/
theorem bmTuple2_eq_pairWord (x u : Word) : bmTuple2 x u = pairWord x u := rfl

/-- Definitional agreement between `bmTuple3` and nested `pairWord`. -/
theorem bmTuple3_eq_pairWord (x u v : Word) :
    bmTuple3 x u v = pairWord x (pairWord u v) := rfl

/-- Fuel monotonicity for `evalTransducer`: once a program halts with output `w`, larger fuel
yields the same output `w`. -/
theorem evalTransducer_mono_fuel {p : PNP.BinaryMachine.Program} {x w : Word} {t₁ t₂ : Nat}
    (hle : t₁ ≤ t₂) (h : evalTransducer p x t₁ = some w) :
    evalTransducer p x t₂ = some w := by
  rw [evalTransducer_spec] at h ⊢
  obtain ⟨t, ht, fin, hex, ho⟩ := h
  exact ⟨t, le_trans ht hle, fin, hex, ho⟩

/-- Any program producing a `some` answer under `evalTransducer` has non-empty transition table. -/
theorem prog_ne_nil_of_evalTransducer_some {p : PNP.BinaryMachine.Program} {x w : Word} {t : Nat}
    (h : evalTransducer p x t = some w) : p ≠ [] := by
  intro he
  rw [he] at h
  simp [evalTransducer, haltWordOutput, isHaltConfig, PNP.BinaryMachine.lookup] at h

/-- Extracting a Boolean `bmEvaluate` answer from a non-empty `evalTransducer` output word. -/
theorem bmEvaluate_of_evalTransducer_cons {p : PNP.BinaryMachine.Program} {x rest : Word}
    {fuel : Nat} {b : Bool} (h : evalTransducer p x fuel = some (b :: rest)) :
    bmEvaluate p x fuel = some b := by
  rw [bmEvaluate_eq_evaluate]
  unfold evalTransducer haltWordOutput isHaltConfig at h
  unfold PNP.BinaryMachine.evaluate PNP.BinaryMachine.haltOutput
  set cfg := (PNP.BinaryMachine.boundedRun p fuel (PNP.BinaryMachine.initial x)).1
  cases hlk : PNP.BinaryMachine.lookup p cfg.1 cfg.2.2.1 with
  | none => simp [hlk] at h
  | some ins =>
    simp only [hlk] at h ⊢
    by_cases h0 : ins.2 = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h ⊢
      unfold tapeWord at h
      cases hhd : cfg.2.2.1 with
      | none => simp [hhd, readTapePrefix] at h
      | some b' =>
        simp only [hhd, readTapePrefix, List.cons.injEq] at h
        simp [h0, h.1]
    · simp [h0] at h

/-- Prefix-free natural-number output decoder for clocked CAPP estimators: requires leading tag
bit `true` followed by unary length `k` (`1^k 0`) and `k` LSB-first binary bits. -/
def decodeEstOutput : Word → Option Nat
  | true :: rest =>
    match PNP.SATCertificate.parseUnary rest with
    | some (k, tail) =>
      if k ≤ tail.length then some (decodeNatB (tail.take k)) else none
    | none => none
  | _ => none

/-- Canonical encoder paired with `decodeEstOutput`. -/
def encodeEstOutput (v : Nat) : Word :=
  let bits := encodeNatB v
  true :: (PNP.SATCertificate.unary bits.length ++ bits)

/-- Exact round-trip decoding for `encodeEstOutput`. -/
theorem decodeEstOutput_encodeEstOutput (v : Nat) :
    decodeEstOutput (encodeEstOutput v) = some v := by
  unfold encodeEstOutput decodeEstOutput
  dsimp only
  rw [PNP.SATCertificate.parseUnary_append]
  simp [decodeNatB_encodeNatB]

/-- On any word beginning with `false :: false :: _`, one transition of any `BinaryMachine.Program`
produces a `decodeEstOutput` value completely independent of the remaining suffix `xs`. -/
theorem one_step_evalTransducer_decodeEst_indep (p : PNP.BinaryMachine.Program) (xs ys : Word) :
    (evalTransducer p (false :: false :: xs) 1).bind decodeEstOutput =
    (evalTransducer p (false :: false :: ys) 1).bind decodeEstOutput := by
  have hrun1 (zs : Word) :
      evalTransducer p (false :: false :: zs) 1 =
      haltWordOutput p (PNP.BinaryMachine.tick p
        ((0, ([], some false, some false :: zs.map some)), 0)).1 := rfl
  rw [hrun1 xs, hrun1 ys]
  simp only [PNP.BinaryMachine.tick, PNP.BinaryMachine.step]
  cases hlk : PNP.BinaryMachine.lookup p 0 (some false) with
  | none =>
    simp [haltWordOutput, isHaltConfig, hlk]
  | some ins =>
    simp only [Option.bind_some]
    by_cases hlt : ins.1 < p.length
    · simp only [hlt, ↓reduceIte]
      have hact : ∀ op : Nat,
          (haltWordOutput p
            ((match (PNP.BinaryMachine.action op ([], some false, some false :: xs.map some)).map
                (ins.1, ·) with
              | none => ((0, ([], some false, some false :: xs.map some)), 0)
              | some c => (c, 1)).1)).bind decodeEstOutput =
          (haltWordOutput p
            ((match (PNP.BinaryMachine.action op ([], some false, some false :: ys.map some)).map
                (ins.1, ·) with
              | none => ((0, ([], some false, some false :: ys.map some)), 0)
              | some c => (c, 1)).1)).bind decodeEstOutput := by
        intro op
        unfold PNP.BinaryMachine.action
        split_ifs with h1 h2 h3 h4 h5
        · simp only [Option.map_some, PNP.BinaryMachine.left, List.tail_nil, List.head?_nil,
            Option.getD_none, haltWordOutput, isHaltConfig, tapeWord, readTapePrefix]
        · simp only [Option.map_some, PNP.BinaryMachine.right, List.head?_cons, Option.getD_some,
            List.tail_cons, haltWordOutput, isHaltConfig, tapeWord, readTapePrefix]
          cases PNP.BinaryMachine.lookup p ins.1 (some false) with
          | none => rfl
          | some ins' =>
            by_cases h0 : ins'.2 = 0 <;> simp [h0, decodeEstOutput]
        · simp only [Option.map_some, PNP.BinaryMachine.write, haltWordOutput, isHaltConfig,
            tapeWord, readTapePrefix]
        · simp only [Option.map_some, PNP.BinaryMachine.write, haltWordOutput, isHaltConfig,
            tapeWord, readTapePrefix]
          cases PNP.BinaryMachine.lookup p ins.1 (some false) with
          | none => rfl
          | some ins' =>
            by_cases h0 : ins'.2 = 0 <;> simp [h0, decodeEstOutput]
        · simp only [Option.map_some, PNP.BinaryMachine.write, haltWordOutput, isHaltConfig,
            tapeWord, readTapePrefix]
          cases PNP.BinaryMachine.lookup p ins.1 (some true) with
          | none => rfl
          | some ins' =>
            by_cases h0 : ins'.2 = 0
            · simp [h0, decodeEstOutput, PNP.SATCertificate.parseUnary]
            · simp [h0]
        · simp only [Option.map_none, haltWordOutput, isHaltConfig, hlk, tapeWord, readTapePrefix]
          by_cases h0 : ins.2 = 0 <;> simp [h0, decodeEstOutput]
      exact hact ins.2
    · simp only [hlt, ↓reduceIte, haltWordOutput, isHaltConfig, hlk, tapeWord, readTapePrefix]
      by_cases h0 : ins.2 = 0 <;> simp [h0, decodeEstOutput]

/-- One-step locality for Boolean `bmEvaluate`: on any two words sharing their leading two
`false` bits, every `BinaryMachine.Program` produces the exact same `bmEvaluate` result at
fuel `1`. -/
theorem one_step_bmEvaluate_indep (p : PNP.BinaryMachine.Program) (xs ys : Word) :
    bmEvaluate p (false :: false :: xs) 1 = bmEvaluate p (false :: false :: ys) 1 := by
  rw [bmEvaluate_eq_evaluate, bmEvaluate_eq_evaluate]
  have hrun1 (zs : Word) :
      PNP.BinaryMachine.evaluate p (false :: false :: zs) 1 =
      PNP.BinaryMachine.haltOutput p (PNP.BinaryMachine.tick p
        ((0, ([], some false, some false :: zs.map some)), 0)).1 := rfl
  rw [hrun1 xs, hrun1 ys]
  simp only [PNP.BinaryMachine.tick, PNP.BinaryMachine.step]
  cases hlk : PNP.BinaryMachine.lookup p 0 (some false) with
  | none => simp [PNP.BinaryMachine.haltOutput, hlk]
  | some ins =>
    simp only [Option.bind_some]
    by_cases hlt : ins.1 < p.length
    · simp only [hlt, ↓reduceIte]
      unfold PNP.BinaryMachine.action
      split_ifs <;>
        simp [PNP.BinaryMachine.left, PNP.BinaryMachine.right, PNP.BinaryMachine.write,
          PNP.BinaryMachine.haltOutput]
    · simp [hlt, PNP.BinaryMachine.haltOutput, hlk]

/-- Zero-step locality for `bmEvaluate`: on any two words sharing their first bit `false`, every
`BinaryMachine.Program` produces the exact same `bmEvaluate` result at fuel `0`. -/
theorem zero_step_bmEvaluate_indep (p : PNP.BinaryMachine.Program) (xs ys : Word) :
    bmEvaluate p (false :: xs) 0 = bmEvaluate p (false :: ys) 0 := by
  rw [bmEvaluate_eq_evaluate, bmEvaluate_eq_evaluate]
  rfl

private theorem installed_compileSProg_prefix {k : Nat} (P : SProg (k + 1))
    (post : PNP.BinaryMachine.Program) (hpost : 0 < post.length) :
    PNP.BinaryBlock.Installed (compileSProg P)
      ((compileSProg P).rows 0 (PNP.BinaryBlock.exits1 (compileSProg P).len) ++ post)
      0 (PNP.BinaryBlock.exits1 (compileSProg P).len) := by
  have hlen : ((compileSProg P).rows 0 (PNP.BinaryBlock.exits1 (compileSProg P).len)).length =
      (compileSProg P).len := (compileSProg P).rows_length _ _
  refine ⟨fun _ => ?_, ?_, fun j hj => ?_⟩
  · simp [PNP.BinaryBlock.exits1, hlen]; omega
  · simp [hlen]
  · rw [Nat.zero_add, List.getElem?_append_left (by omega)]

private theorem shift_lookup_local (pre p : PNP.BinaryMachine.Program) (q : Nat)
    (a : PNP.BinaryMachine.Symbol) :
    PNP.BinaryMachine.lookup (pre ++ p.map (shiftBMRow pre.length)) (q + pre.length) a =
      (PNP.BinaryMachine.lookup p q a).map (fun ins => (ins.1 + pre.length, ins.2)) := by
  unfold PNP.BinaryMachine.lookup
  rw [List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel, List.getElem?_map]
  cases hq : p[q]? with
  | none => rfl
  | some row =>
    simp only [Option.map_some, Option.bind_some, shiftBMRow, List.getElem?_map]
    cases row[Encodable.encode a]? <;> rfl

private theorem shift_executes_local (pre p : PNP.BinaryMachine.Program)
    {c c' : PNP.BinaryMachine.Config} {t : Nat}
    (he : PNP.ClockedSearch.Executes (PNP.BinaryMachine.step p) c t c') :
    PNP.ClockedSearch.Executes
      (PNP.BinaryMachine.step (pre ++ p.map (shiftBMRow pre.length)))
      (c.1 + pre.length, c.2) t (c'.1 + pre.length, c'.2) := by
  induction he with
  | refl c => exact PNP.ClockedSearch.Executes.refl _
  | @next c₁ c₂ cf t hs _ ih =>
    refine PNP.ClockedSearch.Executes.next ?_ ih
    unfold PNP.BinaryMachine.step at hs ⊢
    rw [shift_lookup_local]
    cases hl : PNP.BinaryMachine.lookup p c₁.1 c₁.2.2.1 with
    | none => simp [hl] at hs
    | some ins =>
      simp only [hl, Option.bind_some, Option.map_some] at hs ⊢
      split_ifs at hs with hlt
      have hlt' : ins.1 + pre.length < (pre ++ p.map (shiftBMRow pre.length)).length := by
        simp; omega
      simp only [hlt', ↓reduceIte]
      obtain ⟨t', ha, hce⟩ := Option.map_eq_some_iff.mp hs
      rw [ha, Option.map_some, ← hce]

private theorem shift_haltWordOutput_local (pre p : PNP.BinaryMachine.Program)
    (c : PNP.BinaryMachine.Config) :
    haltWordOutput (pre ++ p.map (shiftBMRow pre.length)) (c.1 + pre.length, c.2) =
      haltWordOutput p c := by
  unfold haltWordOutput isHaltConfig
  rw [shift_lookup_local]
  cases PNP.BinaryMachine.lookup p c.1 c.2.2.1 <;> simp

private theorem stoList_eq_of_zero {k : Nat} (s : SState (k + 1)) (y : Word)
    (h0 : s 0 = y) (hrest : ∀ j : Fin (k + 1), j.val ≠ 0 → s j = []) :
    stoList s = y :: List.replicate k [] := by
  apply List.ext_getElem (by simp [stoList])
  intro i hi1 hi2
  simp only [stoList, List.getElem_map, List.getElem_finRange]
  cases i with
  | zero => exact h0
  | succ i' =>
    have hst : (stoList s).length = k + 1 := by simp [stoList]
    have hlt : i' + 1 < k + 1 := by rw [hst] at hi1; exact hi1
    simpa using hrest ⟨i' + 1, hlt⟩ (Nat.succ_ne_zero i')

private theorem warena_replicate_nil_local (k : Nat) :
    warena (List.replicate k ([] : Word)) = blanks k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, warena, wslot, List.map_nil, List.nil_append, ih, blanks,
      List.singleton_append]

/-- Sequential composition of an arbitrary-time `SProg (k + 1)` transducer (clearing auxiliary
stacks `1..k` to `[]`) with a downstream `BinaryMachine.Program` `p2`. -/
def composeSProgBM {k : Nat} (P : SProg (k + 1)) (p2 : PNP.BinaryMachine.Program) :
    PNP.BinaryMachine.Program :=
  (compileSProg P).rows 0 (PNP.BinaryBlock.exits1 (compileSProg P).len) ++
    p2.map (shiftBMRow (compileSProg P).len)

/-- Operational correctness of `composeSProgBM`: if `P` maps `x` to `y` in `(t, m)` steps/space
clearing auxiliary stacks and `p2` maps `y` to `z` in `T2` transitions, then `composeSProgBM P p2`
maps `x` to `z` within `16 * t * (m + k + 2) + T2` transitions. -/
theorem evalTransducer_composeSProgBM {k : Nat} (P : SProg (k + 1))
    (p2 : PNP.BinaryMachine.Program) {x y z : Word} {t m T2 : Nat} {s' : SState (k + 1)}
    (hruns : SRuns P (initSState k x) t m s') (h0 : s' 0 = y)
    (hrest : ∀ j : Fin (k + 1), j.val ≠ 0 → s' j = [])
    (hp2 : evalTransducer p2 y T2 = some z) :
    evalTransducer (composeSProgBM P p2) x (16 * t * (m + (k + 1) + 1) + T2) = some z := by
  have hp2_pos : 0 < p2.length :=
    List.length_pos_iff.mpr (prog_ne_nil_of_evalTransducer_some hp2)
  let pre := (compileSProg P).rows 0 (PNP.BinaryBlock.exits1 (compileSProg P).len)
  have hpre_len : pre.length = (compileSProg P).len := (compileSProg P).rows_length _ _
  let prog := composeSProgBM P p2
  have hprog_eq : prog = pre ++ p2.map (shiftBMRow pre.length) := by
    simp only [prog, composeSProgBM, pre, hpre_len]
  have hinstP := installed_compileSProg_prefix P (p2.map (shiftBMRow (compileSProg P).len))
    (by simp [hp2_pos])
  obtain ⟨T1, nl', nr', hT1, hex1⟩ := compileSProg_exec hruns hinstP 0 0
  have hpad : ∀ (q : Nat) (w : Word) (nl nr : Nat),
      PNP.BinaryMachine.toConfig
        (q, rView (blanks nl) (warena (w :: List.replicate k []) ++ blanks (nr + 1))) =
      PNP.BinaryMachine.toConfig (q, (PNP.BinaryMachine.initial w).2) := by
    intro q w nl nr
    rw [warena, wslot, warena_replicate_nil_local, List.append_assoc, List.append_assoc,
      show [none] ++ (blanks k ++ blanks (nr + 1)) = List.replicate (k + nr + 2) none by
        simp only [blanks, List.singleton_append, ← List.replicate_add, ← List.replicate_succ]
        exact congrArg (fun n => List.replicate n none) (by omega)]
    cases w with
    | nil =>
      rw [show ([].map some ++ List.replicate (k + nr + 2) none :
          List PNP.BinaryMachine.Symbol) = none :: List.replicate (k + nr + 1) none by
        simp [List.replicate_succ]]
      simpa [rView, blanks, PNP.BinaryMachine.initial] using
        PNP.BinaryTapeCongruence.padding q [] [] none nl (k + nr + 1)
    | cons b bs =>
      simpa [rView, blanks, PNP.BinaryMachine.initial] using
        PNP.BinaryTapeCongruence.padding q [] (bs.map some) (some b) nl (k + nr + 2)
  have hinit_list : stoList (initSState k x) = x :: List.replicate k [] :=
    stoList_eq_of_zero (initSState k x) x rfl (fun j hj => by simp [initSState, hj])
  have hent : PNP.BinaryBlock.entry (compileSProg P) 0
      (PNP.BinaryBlock.exits1 (compileSProg P).len) = 0 := by
    unfold PNP.BinaryBlock.entry PNP.BinaryBlock.exits1
    split_ifs <;> first | assumption | rfl
  rw [hent, hinit_list] at hex1
  have hstart_cfg := hpad 0 x 0 0
  obtain ⟨mid, hex1_f, hmid_cfg⟩ := PNP.BinaryTapeCongruence.executes prog hex1 hstart_cfg
  have hmid_y :
      PNP.BinaryMachine.toConfig ((compileSProg P).len,
        rView (blanks nl') (warena (stoList s') ++ blanks (nr' + 1))) =
      PNP.BinaryMachine.toConfig (0 + pre.length, (PNP.BinaryMachine.initial y).2) := by
    rw [stoList_eq_of_zero s' y h0 hrest, Nat.zero_add, hpre_len]
    exact hpad (compileSProg P).len y nl' nr'
  obtain ⟨t2, ht2, fin2, hex2, hhalt2⟩ := (evalTransducer_spec p2 y T2 z).mp hp2
  have hex2_s := shift_executes_local pre p2 hex2
  rw [← hprog_eq] at hex2_s
  obtain ⟨fin, hex2_f, hfin_cfg⟩ :=
    PNP.BinaryTapeCongruence.executes prog hex2_s (hmid_cfg.symm.trans hmid_y).symm
  have hhalt_fin : haltWordOutput prog fin = some z := by
    rw [← PNP.HeytingFPBinaryBridge.haltWordOutput_of_toConfig_eq prog hfin_cfg,
      hprog_eq, shift_haltWordOutput_local, hhalt2]
  exact (evalTransducer_spec prog x _ z).mpr
    ⟨T1 + t2, by omega, fin, PNP.BinaryBlock.execComp hex1_f hex2_f, hhalt_fin⟩

/-! ## Section 2: `CRTY '23` Legacy Defect Refutations -/

/-- Exact `decide`-verified failure set `{3, 5, 6, 7, 9, 10, 11}` of `n ≤ 2 ^ (n / 4 + 1)` on
`[0, 63]`, pinpointing the falsification of `IODetCAPPEstimator.time_le` at `invE = 4, n = 3`. -/
theorem crty23_time_le_failure_set_decide :
    (List.range 64).filter (fun n => decide (¬ (n ≤ 2 ^ (n / 4 + 1)))) =
      [3, 5, 6, 7, 9, 10, 11] ∧
    ¬ (3 ≤ 2 ^ (3 / 4 + 1)) := by
  decide

/-- **Refutation 1 (`crty23_not_prbpp_in_iosubexp`):** Legacy `PRBPPInIOSUBEXP` is unconditionally
`False` because `IODetCAPPEstimator.time_le` demands `∀ n, n ≤ 2 ^ (n / invE + 1)`, which fails at
`invE = 4, n = 3` (`2 ^ (3 / 4 + 1) = 2 < 3`). -/
theorem crty23_not_prbpp_in_iosubexp :
    ¬ PNP.CRTY23IteratedHSGAndCircuitLB.PRBPPInIOSUBEXP := by
  intro h
  obtain ⟨E⟩ := h 4 (by decide)
  have h3 := E.time_le 3
  norm_num at h3

/-- Sharpness guard for `IONonDetCAPPEstimator` scaling: `scale = 11` fails at `m = 4, hits = 13`
(`12 * 15 = 180 ≥ 176`), whereas `scale = 24` satisfies `12 * rem < 24 * 2^m` universally. -/
theorem crty23_capp_scale_sharpness_decide :
    let m := 4
    let hits := 13
    let v11 := (11 * hits) / 2 ^ m
    11 * 2 ^ m ≤ 12 * (hits * 11 - v11 * 2 ^ m) ∧
    12 * ((24 * hits) % 2 ^ m) < 24 * 2 ^ m := by
  decide

/-- **Refutation 2 (`crty23_prbpp_in_ionsubexp_trivial`):** Legacy `PRBPPInIONSUBEXP` is
unconditionally `True` because `IONonDetCAPPEstimator.est` is an unconstrained Lean function
allowing exact brute-force counting with `scale = 24` and `witLen = 0`. -/
theorem crty23_prbpp_in_ionsubexp_trivial :
    PNP.CRTY23IteratedHSGAndCircuitLB.PRBPPInIONSUBEXP := by
  intro invE _
  refine ⟨{
    est := fun C _ =>
      let m := C.varCount
      let hits := ((wordsOfLen m).filter (fun x => C.eval x)).length
      some ((24 * hits) / 2 ^ m)
    scale := 24
    scale_pos := by decide
    witLen := fun _ => 0
    wit_le := fun _ => Nat.zero_le _
    goodSize := fun _ => True
    good_io := fun n₀ => ⟨n₀, le_rfl, trivial⟩
    complete := fun _ _ _ => ⟨[], rfl, rfl⟩
    sound := fun C _ v _ _ hv => by
      dsimp only at hv
      injection hv with hveq
      subst hveq
      set m := C.varCount
      set hits := ((wordsOfLen m).filter (fun x => C.eval x)).length
      have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
      have hdiv := Nat.div_add_mod (24 * hits) (2 ^ m)
      have hmod : (24 * hits) % 2 ^ m < 2 ^ m := Nat.mod_lt _ hpos
      have hle : ((24 * hits) / 2 ^ m) * 2 ^ m ≤ hits * 24 := by
        have hcomm : 24 * hits = hits * 24 := Nat.mul_comm 24 hits
        have hmul : 2 ^ m * ((24 * hits) / 2 ^ m) = ((24 * hits) / 2 ^ m) * 2 ^ m :=
          Nat.mul_comm _ _
        omega
      have hdiff : hits * 24 - ((24 * hits) / 2 ^ m) * 2 ^ m = (24 * hits) % 2 ^ m := by
        have hcomm : 24 * hits = hits * 24 := Nat.mul_comm 24 hits
        have hmul : 2 ^ m * ((24 * hits) / 2 ^ m) = ((24 * hits) / 2 ^ m) * 2 ^ m :=
          Nat.mul_comm _ _
        omega
      change 12 * (if hits * 24 ≤ ((24 * hits) / 2 ^ m) * 2 ^ m
        then ((24 * hits) / 2 ^ m) * 2 ^ m - hits * 24
        else hits * 24 - ((24 * hits) / 2 ^ m) * 2 ^ m) < 24 * 2 ^ m
      by_cases hcmp : hits * 24 ≤ ((24 * hits) / 2 ^ m) * 2 ^ m
      · have heq : ((24 * hits) / 2 ^ m) * 2 ^ m = hits * 24 := Nat.le_antisymm hle hcmp
        rw [heq]
        simp only [le_refl, ↓reduceIte, Nat.sub_self, Nat.mul_zero]
        exact Nat.mul_pos (by decide : 0 < 24) hpos
      · simp only [hcmp, ↓reduceIte, hdiff]
        omega
  }⟩

/-- **Refutation 3 (`crty23_neth_bootstrap_isEmpty`):** Combining Refutations 1 and 2 with
`crty23_neth_low_end_equiv` proves `IsEmpty CRTYNethBootstrap`, rendering both legacy `NETH`
equivalence theorems vacuous. -/
theorem crty23_neth_bootstrap_isEmpty :
    IsEmpty PNP.CRTY23IteratedHSGAndCircuitLB.CRTYNethBootstrap :=
  ⟨fun B =>
    crty23_not_prbpp_in_iosubexp
      ((PNP.CRTY23IteratedHSGAndCircuitLB.crty23_neth_low_end_equiv B).1.mp
        crty23_prbpp_in_ionsubexp_trivial)⟩

/-- **Refutation 4 (`crty23_unclocked_ntime_uniform_collapse`):** Unclocked
`NTIMEUniformB2Circuits` collapses every non-uniform `HasB2Size L S` family into
`NTIME[0]`-uniform circuits (zero time, zero witness bits). -/
theorem crty23_unclocked_ntime_uniform_collapse {L : Word → Bool} {S : Nat → Nat}
    (h : ∀ n : Nat, HasB2Size L n (S n)) :
    Nonempty (PNP.CRTY23IteratedHSGAndCircuitLB.NTIMEUniformB2Circuits (fun _ => 0) S L) := by
  choose C hC using h
  exact ⟨{
    gen := fun n _ => some (C n)
    witLen := fun _ => 0
    wit_le := fun _ => le_rfl
    complete := fun _ => ⟨[], rfl, rfl⟩
    sound := fun n _ C' hEq => by
      injection hEq with hEq'
      subst hEq'
      exact ⟨(hC n).1, (hC n).2⟩
  }⟩

/-! ## Section 3: Canonical Prefix-Free `B2Circuit` Codec & Clocked `CRTY '23` Carriers -/

/-- Encode a `B2Op` as its 4-bit truth table. -/
def encodeB2Op (op : B2Op) : Word :=
  [op.f00, op.f01, op.f10, op.f11]

/-- Decode a 4-bit word into a `B2Op`. -/
def decodeB2Op : Word → Option B2Op
  | [a, b, c, d] => some ⟨a, b, c, d⟩
  | _ => none

/-- Exact round-trip decoding for `encodeB2Op`. -/
@[simp] theorem decodeB2Op_encodeB2Op (op : B2Op) :
    decodeB2Op (encodeB2Op op) = some op := by
  cases op; rfl

/-- Encode a `B2Gate` using `pairWord` and canonical binary wire indices `encodeNatB`. -/
def encodeB2Gate (g : B2Gate) : Word :=
  pairWord (encodeB2Op g.op) (pairWord (encodeNatB g.lhs) (encodeNatB g.rhs))

/-- Decode a `B2Gate` from its self-delimiting `pairWord` encoding. -/
def decodeB2Gate (w : Word) : Option B2Gate :=
  match unpairWord w with
  | some (opW, rest) =>
    match decodeB2Op opW, unpairWord rest with
    | some op, some (lhsW, rhsW) =>
      if isCanonNatB lhsW && isCanonNatB rhsW then
        some ⟨op, decodeNatB lhsW, decodeNatB rhsW⟩
      else none
    | _, _ => none
  | none => none

/-- Exact round-trip decoding for `encodeB2Gate`. -/
@[simp] theorem decodeB2Gate_encodeB2Gate (g : B2Gate) :
    decodeB2Gate (encodeB2Gate g) = some g := by
  cases g with
  | mk op lhs rhs =>
    simp [encodeB2Gate, decodeB2Gate, isCanonNatB_encodeNatB, decodeNatB_encodeNatB]

/-- Encode a list of `B2Gate`s as a right-nested `pairWord` list (`[] ↦ []`,
`g :: gs ↦ pairWord (encodeB2Gate g) (encodeB2Gates gs)`). -/
def encodeB2Gates : List B2Gate → Word
  | [] => []
  | g :: gs => pairWord (encodeB2Gate g) (encodeB2Gates gs)

/-- Fuel-bounded decoder for `encodeB2Gates`. -/
def decodeB2GatesFuel : Nat → Word → Option (List B2Gate)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, b :: bs =>
    match unpairWord (b :: bs) with
    | some (gW, restW) =>
      match decodeB2Gate gW, decodeB2GatesFuel fuel restW with
      | some g, some gs => some (g :: gs)
      | _, _ => none
    | none => none

/-- Total decoder for `encodeB2Gates`. -/
def decodeB2Gates (w : Word) : Option (List B2Gate) :=
  decodeB2GatesFuel w.length w

private theorem decodeB2GatesFuel_encodeB2Gates (gs : List B2Gate) :
    ∀ fuel : Nat, (encodeB2Gates gs).length ≤ fuel →
      decodeB2GatesFuel fuel (encodeB2Gates gs) = some gs := by
  induction gs with
  | nil => intro fuel _; cases fuel <;> rfl
  | cons g gs ih =>
    intro fuel hfuel
    cases fuel with
    | zero =>
      simp [encodeB2Gates, pairWord_length] at hfuel
    | succ fuel' =>
      have hne : encodeB2Gates (g :: gs) ≠ [] := by
        intro h
        have hl := congrArg List.length h
        simp [encodeB2Gates, pairWord_length] at hl
      cases hw : encodeB2Gates (g :: gs) with
      | nil => exact absurd hw hne
      | cons b bs =>
        dsimp only [decodeB2GatesFuel]
        rw [← hw]
        simp only [encodeB2Gates, unpairWord_pairWord, decodeB2Gate_encodeB2Gate]
        have hlen_lt : (encodeB2Gates gs).length ≤ fuel' := by
          simp only [encodeB2Gates, pairWord_length] at hfuel
          omega
        rw [ih fuel' hlen_lt]

/-- Exact round-trip decoding for `encodeB2Gates`. -/
@[simp] theorem decodeB2Gates_encodeB2Gates (gs : List B2Gate) :
    decodeB2Gates (encodeB2Gates gs) = some gs :=
  decodeB2GatesFuel_encodeB2Gates gs (encodeB2Gates gs).length le_rfl

/-- Encode a `B2Out` (`const b ↦ [false, b]`, `wire idx neg ↦ true :: pairWord [neg] (encodeNatB idx)`). -/
def encodeB2Out : B2Out → Word
  | .const b => [false, b]
  | .wire idx neg => true :: pairWord [neg] (encodeNatB idx)

/-- Decode a `B2Out`. -/
def decodeB2Out : Word → Option B2Out
  | [false, b] => some (.const b)
  | true :: rest =>
    match unpairWord rest with
    | some ([neg], idxW) =>
      if isCanonNatB idxW then some (.wire (decodeNatB idxW) neg) else none
    | _ => none
  | _ => none

/-- Exact round-trip decoding for `encodeB2Out`. -/
@[simp] theorem decodeB2Out_encodeB2Out (o : B2Out) :
    decodeB2Out (encodeB2Out o) = some o := by
  cases o <;> simp [encodeB2Out, decodeB2Out, isCanonNatB_encodeNatB, decodeNatB_encodeNatB]

/-- Canonical prefix-free encoding of a `B2Circuit` with two fixed leading guard bits
`[false, false]` so 1-step `BinaryMachine` execution cannot read circuit contents. -/
def encodeB2Circuit (C : B2Circuit) : Word :=
  false :: false ::
    pairWord (List.replicate C.varCount true)
      (pairWord (encodeB2Gates C.gates) (encodeB2Out C.out))

/-- Total prefix-free decoder for `encodeB2Circuit`. -/
def decodeB2Circuit : Word → Option B2Circuit
  | false :: false :: body =>
    match unpairWord body with
    | some (varW, rest) =>
      if varW.all id then
        match unpairWord rest with
        | some (gatesW, outW) =>
          match decodeB2Gates gatesW, decodeB2Out outW with
          | some gs, some o => some ⟨varW.length, gs, o⟩
          | _, _ => none
        | none => none
      else none
    | none => none
  | _ => none

/-- Exact round-trip decoding for `encodeB2Circuit`. -/
@[simp] theorem decodeB2Circuit_encodeB2Circuit (C : B2Circuit) :
    decodeB2Circuit (encodeB2Circuit C) = some C := by
  cases C with
  | mk v gs o =>
    simp [encodeB2Circuit, decodeB2Circuit]

/-- Injectivity of `encodeB2Circuit`. -/
theorem encodeB2Circuit_injective : Function.Injective encodeB2Circuit := by
  intro C₁ C₂ h
  have hd := congrArg decodeB2Circuit h
  simpa only [decodeB2Circuit_encodeB2Circuit, Option.some.injEq] using hd

private theorem encodeB2Gate_length_le (g : B2Gate) {B : Nat}
    (hl : g.lhs < B) (hr : g.rhs < B) :
    (encodeB2Gate g).length ≤ 3 * (Nat.clog 2 (B + 2) + 1) + 10 := by
  have hlog (k : Nat) (hk : k < B) : (encodeNatB k).length ≤ Nat.clog 2 (B + 2) + 1 := by
    have h1 := encodeNatB_length_le_log2 k
    have h2 : Nat.log2 k ≤ Nat.clog 2 (B + 2) := by
      rw [Nat.log2_eq_log_two]
      exact le_trans (Nat.log_mono_right (by omega : k ≤ B + 2)) (Nat.log_le_clog 2 (B + 2))
    omega
  have hl' := hlog g.lhs hl
  have hr' := hlog g.rhs hr
  simp only [encodeB2Gate, encodeB2Op, pairWord_length, List.length_cons, List.length_nil]
  omega

/-- Bit-length bound on `encodeB2Circuit C` for well-formed circuits with `C.varCount ≤ C.size`:
`(encodeB2Circuit C).length ≤ 30 * (C.size + 1) * (Nat.clog 2 (C.size + 2) + 2)`. -/
theorem encodeB2Circuit_length_le (C : B2Circuit) (hwf : C.WellFormed)
    (hv : C.varCount ≤ C.size) :
    (encodeB2Circuit C).length ≤ 30 * (C.size + 1) * (Nat.clog 2 (C.size + 2) + 2) := by
  set B := C.varCount + C.gates.length
  have hB_le : B ≤ 2 * C.size := by
    change C.varCount + C.gates.length ≤ 2 * C.gates.length
    change C.varCount ≤ C.gates.length at hv
    omega
  have hclogB : Nat.clog 2 (B + 2) ≤ Nat.clog 2 (C.size + 2) + 1 := by
    refine (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ?_
    have h1 : C.size + 2 ≤ 2 ^ Nat.clog 2 (C.size + 2) :=
      Nat.le_pow_clog (by decide : 1 < 2) (C.size + 2)
    rw [Nat.pow_succ']
    omega
  have hgates : ∀ (gs : List B2Gate),
      (∀ g ∈ gs, g.lhs < B ∧ g.rhs < B) →
      (encodeB2Gates gs).length ≤ gs.length * (6 * (Nat.clog 2 (B + 2) + 1) + 21) := by
    intro gs
    induction gs with
    | nil => intro _; simp [encodeB2Gates]
    | cons g rest ih =>
      intro hmem
      have hg := hmem g (by simp)
      have hgl := encodeB2Gate_length_le g hg.1 hg.2
      have hrl := ih (fun g' hg' => hmem g' (by simp [hg']))
      simp only [encodeB2Gates, pairWord_length, List.length_cons]
      have hmul : (rest.length + 1) * (6 * (Nat.clog 2 (B + 2) + 1) + 21) =
          rest.length * (6 * (Nat.clog 2 (B + 2) + 1) + 21) +
            (6 * (Nat.clog 2 (B + 2) + 1) + 21) := by ring
      omega
  have hgates_wf : ∀ g ∈ C.gates, g.lhs < B ∧ g.rhs < B := by
    intro g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
    have hgi := hwf.2 ⟨i, hi⟩
    exact ⟨Nat.lt_trans hgi.1 (Nat.add_lt_add_left hi _),
      Nat.lt_trans hgi.2 (Nat.add_lt_add_left hi _)⟩
  have hglen := hgates C.gates hgates_wf
  have hout : (encodeB2Out C.out).length ≤ Nat.clog 2 (B + 2) + 6 := by
    cases ho : C.out with
    | const b => simp [encodeB2Out]
    | wire idx neg =>
      have hval := hwf.1
      rw [ho] at hval
      simp only [B2Out.valid, decide_eq_true_eq] at hval
      have hidx : (encodeNatB idx).length ≤ Nat.clog 2 (B + 2) + 1 := by
        have h1 := encodeNatB_length_le_log2 idx
        have h2 : Nat.log2 idx ≤ Nat.clog 2 (B + 2) := by
          rw [Nat.log2_eq_log_two]
          exact le_trans (Nat.log_mono_right (by omega : idx ≤ B + 2)) (Nat.log_le_clog 2 (B + 2))
        omega
      simp only [encodeB2Out, pairWord_length, List.length_cons, List.length_nil]
      omega
  have hL : 1 ≤ Nat.clog 2 (C.size + 2) := by
    by_contra h0
    have hz : Nat.clog 2 (C.size + 2) = 0 := by omega
    have hle := Nat.le_pow_clog (by decide : 1 < 2) (C.size + 2)
    rw [hz] at hle
    omega
  simp only [encodeB2Circuit, List.length_cons, pairWord_length, List.length_replicate]
  have hgs_eq : C.gates.length = C.size := rfl
  rw [hgs_eq] at hglen
  set L := Nat.clog 2 (C.size + 2)
  have h1 : 2 * (C.size * (6 * (Nat.clog 2 (B + 2) + 1) + 21)) ≤
      C.size * (12 * (L + 2) + 42) := by
    have hstep : 2 * (6 * (Nat.clog 2 (B + 2) + 1) + 21) ≤ 12 * (L + 2) + 42 := by omega
    calc 2 * (C.size * (6 * (Nat.clog 2 (B + 2) + 1) + 21))
        = C.size * (2 * (6 * (Nat.clog 2 (B + 2) + 1) + 21)) := by ring
      _ ≤ C.size * (12 * (L + 2) + 42) := Nat.mul_le_mul_left _ hstep
  have hstep2 : 2 * (encodeB2Gates C.gates).length ≤ C.size * (12 * (L + 2) + 42) :=
    le_trans (Nat.mul_le_mul_left 2 hglen) h1
  have hL3 : 3 ≤ L + 2 := by omega
  nlinarith

/-- Exact acceptance count of a `B2Circuit` over all `2 ^ C.varCount` input assignments. -/
def b2AcceptCount (C : B2Circuit) : Nat :=
  ((wordsOfLen C.varCount).filter (fun x => C.eval x)).length

/-- **Repaired Clocked Deterministic `i.o.` `CAPP` Estimator (`ClockedIODetCAPPEstimator`):**
A physical `BinaryMachine.Program` evaluated via `evalTransducer` within time budget `T C.size`
(eliminating the spurious `∀ n, n ≤ T n` constraint), decoding via `decodeEstOutput` to a
`1/12`-accurate estimate of `b2AcceptCount C / 2 ^ C.varCount`. -/
structure ClockedIODetCAPPEstimator (T : Nat → Nat) where
  -- Concrete `BinaryMachine` transducer estimating acceptance probability.
  prog : PNP.BinaryMachine.Program
  -- Denominator scaling factor `scale ≥ 1`.
  scale : Nat
  -- Positivity of scaling factor.
  scale_pos : 1 ≤ scale
  -- Infinite set of good circuit sizes.
  goodSize : Nat → Prop
  -- Infinitely many good sizes.
  good_io : ∀ n₀ : Nat, ∃ n : Nat, n₀ ≤ n ∧ goodSize n
  -- Physical `evalTransducer` accuracy within clock `T C.size`.
  accurate : ∀ C : B2Circuit, C.WellFormed → C.varCount ≤ C.size → goodSize C.size →
    ∃ (wOut : Word) (v : Nat),
      evalTransducer prog (encodeB2Circuit C) (T C.size) = some wOut ∧
      decodeEstOutput wOut = some v ∧
      12 * Int.natAbs ((v : Int) * (2 ^ C.varCount : Nat) -
        (b2AcceptCount C : Int) * (scale : Nat)) < scale * 2 ^ C.varCount

/-- **Repaired Clocked Deterministic `a.a.` `CAPP` Estimator (`ClockedAADetCAPPEstimator`):**
Deterministic clocked `BinaryMachine` `CAPP` estimator succeeding on all sizes `≥ threshold`. -/
structure ClockedAADetCAPPEstimator (T : Nat → Nat) where
  -- Concrete `BinaryMachine` transducer.
  prog : PNP.BinaryMachine.Program
  -- Denominator scaling factor `scale ≥ 1`.
  scale : Nat
  -- Positivity of scaling factor.
  scale_pos : 1 ≤ scale
  -- Asymptotic size threshold.
  threshold : Nat
  -- Physical `evalTransducer` accuracy for all `threshold ≤ C.size`.
  accurate : ∀ C : B2Circuit, C.WellFormed → C.varCount ≤ C.size → threshold ≤ C.size →
    ∃ (wOut : Word) (v : Nat),
      evalTransducer prog (encodeB2Circuit C) (T C.size) = some wOut ∧
      decodeEstOutput wOut = some v ∧
      12 * Int.natAbs ((v : Int) * (2 ^ C.varCount : Nat) -
        (b2AcceptCount C : Int) * (scale : Nat)) < scale * 2 ^ C.varCount

/-- Canonical input packet for `ClockedIONonDetCAPPEstimator`: prefixed by `[false, false]` so
1-step transitions cannot read circuit or witness bits. -/
def encodeCAPPNonDetInput (C : B2Circuit) (w : Word) : Word :=
  false :: false :: bmTuple2 (encodeB2Circuit C) w

/-- **Repaired Clocked Nondeterministic `i.o.` `CAPP` Estimator (`ClockedIONonDetCAPPEstimator`):**
A physical `BinaryMachine.Program` verifying nondeterministic witnesses `w` of length `≤ T C.size`
within `T C.size` transitions via `evalTransducer`. -/
structure ClockedIONonDetCAPPEstimator (T : Nat → Nat) where
  -- Concrete `BinaryMachine` verifier transducer.
  prog : PNP.BinaryMachine.Program
  -- Denominator scaling factor `scale ≥ 1`.
  scale : Nat
  -- Positivity of scaling factor.
  scale_pos : 1 ≤ scale
  -- Infinite set of good circuit sizes.
  goodSize : Nat → Prop
  -- Infinitely many good sizes.
  good_io : ∀ n₀ : Nat, ∃ n : Nat, n₀ ≤ n ∧ goodSize n
  -- Completeness: some witness of length `≤ T C.size` yields a valid decoded estimate.
  complete : ∀ C : B2Circuit, C.WellFormed → C.varCount ≤ C.size → goodSize C.size →
    ∃ (w wOut : Word) (v : Nat),
      w.length ≤ T C.size ∧
      evalTransducer prog (encodeCAPPNonDetInput C w) (T C.size) = some wOut ∧
      decodeEstOutput wOut = some v
  -- Soundness: every witness of length `≤ T C.size` yielding a decoded estimate is `1/12`-accurate.
  sound : ∀ (C : B2Circuit) (w wOut : Word) (v : Nat),
    C.WellFormed → C.varCount ≤ C.size → goodSize C.size →
    w.length ≤ T C.size →
    evalTransducer prog (encodeCAPPNonDetInput C w) (T C.size) = some wOut →
    decodeEstOutput wOut = some v →
    12 * Int.natAbs ((v : Int) * (2 ^ C.varCount : Nat) -
      (b2AcceptCount C : Int) * (scale : Nat)) < scale * 2 ^ C.varCount

/-- Every `ClockedAADetCAPPEstimator T` induces a `ClockedIODetCAPPEstimator T`. -/
theorem clockedAADetCAPP_implies_ioDetCAPP {T : Nat → Nat} (E : ClockedAADetCAPPEstimator T) :
    Nonempty (ClockedIODetCAPPEstimator T) :=
  ⟨{
    prog := E.prog
    scale := E.scale
    scale_pos := E.scale_pos
    goodSize := fun s => E.threshold ≤ s
    good_io := fun n₀ => ⟨max E.threshold n₀, le_max_right _ _, le_max_left _ _⟩
    accurate := fun C hwf hv hsz => E.accurate C hwf hv hsz
  }⟩

/-- Clocked `prBPP ⊆ i.o.-prSUBEXP`. -/
def ClockedPRBPPInIOSUBEXP : Prop :=
  ∀ invE : Nat, 1 ≤ invE → Nonempty (ClockedIODetCAPPEstimator (fun s => 2 ^ (s / invE + 1)))

/-- Clocked `prBPP ⊆ i.o.-prNSUBEXP`. -/
def ClockedPRBPPInIONSUBEXP : Prop :=
  ∀ invE : Nat, 1 ≤ invE → Nonempty (ClockedIONonDetCAPPEstimator (fun s => 2 ^ (s / invE + 1)))

/-- Clocked `prBPP ⊆ i.o.-prP`. -/
def ClockedPRBPPInIOPRP : Prop :=
  ∃ c : Nat, 1 ≤ c ∧ Nonempty (ClockedIODetCAPPEstimator (fun s => (s + 2) ^ c))

/-- Clocked `prBPP ⊆ a.a.-prP`. -/
def ClockedPRBPPInAAPRP : Prop :=
  ∃ c : Nat, 1 ≤ c ∧ Nonempty (ClockedAADetCAPPEstimator (fun s => (s + 2) ^ c))

/-- Concrete 3-register `RProg` unpacking `false :: false :: bmTuple2 u w` to `u` while
clearing registers `1` and `2` to `[]`. -/
private def extractFirstFromNonDetR : RProg 3 :=
  let r0 : Fin 3 := 0
  let r1 : Fin 3 := 1
  let r2 : Fin 3 := 2
  let dropTwo : RProg 3 :=
    .seq (.popBit r0 .nop .nop .nop) (.popBit r0 .nop .nop .nop)
  let readUnaryStep : RProg 3 :=
    .popBit r0 .nop .nop (.seq (.pushBit r1 true) (.pushBit r2 true))
  let readUnary : RProg 3 :=
    .seq (.pushBit r2 true) (.whilePop r2 readUnaryStep readUnaryStep)
  let popOne : RProg 3 :=
    .popBit r0 .nop (.pushBit r2 false) (.pushBit r2 true)
  let copyPrefix : RProg 3 := .whilePop r1 popOne popOne
  .seq dropTwo (.seq readUnary (.seq copyPrefix (.seq (.clear r0) (.revMove r2 r0))))

private theorem extractFirstFromNonDetR_run (u w : Word) :
    RRun extractFirstFromNonDetR
      (initRState 2 (false :: false :: bmTuple2 u w))
      (initRState 2 u)
      (8 * u.length + 12) (4 * u.length + w.length + 6) := by
  let r0 : Fin 3 := 0
  let r1 : Fin 3 := 1
  let r2 : Fin 3 := 2
  have h02 : r2 ≠ r0 := by decide
  let mkSt (a b c : Word) : RState 3 := fun i =>
    if i = r0 then a else if i = r1 then b else c
  have hinit : initRState 2 (false :: false :: bmTuple2 u w) =
      mkSt (false :: false :: bmTuple2 u w) [] [] := by
    funext i; fin_cases i <;> rfl
  have hfin : initRState 2 u = mkSt u [] [] := by
    funext i; fin_cases i <;> rfl
  have htot (a b c : Word) : rtotalLen (mkSt a b c) = a.length + b.length + c.length := by
    change (List.map (fun z => z.length) (stoList (mkSt a b c))).sum = _
    simp [stoList, List.finRange, mkSt, r0, r1]
    omega
  have hsu0 (a b c x : Word) : supd (mkSt a b c) r0 x = mkSt x b c := by
    funext i; fin_cases i <;> rfl
  have hsu1 (a b c x : Word) : supd (mkSt a b c) r1 x = mkSt a x c := by
    funext i; fin_cases i <;> rfl
  have hsu2 (a b c x : Word) : supd (mkSt a b c) r2 x = mkSt a b x := by
    funext i; fin_cases i <;> rfl
  rw [hinit, hfin]
  let dropTwo : RProg 3 :=
    .seq (.popBit r0 .nop .nop .nop) (.popBit r0 .nop .nop .nop)
  let readUnaryStep : RProg 3 :=
    .popBit r0 .nop .nop (.seq (.pushBit r1 true) (.pushBit r2 true))
  let readUnary : RProg 3 :=
    .seq (.pushBit r2 true) (.whilePop r2 readUnaryStep readUnaryStep)
  let popOne : RProg 3 :=
    .popBit r0 .nop (.pushBit r2 false) (.pushBit r2 true)
  let copyPrefix : RProg 3 := .whilePop r1 popOne popOne
  have hd1 : RRun dropTwo (mkSt (false :: false :: bmTuple2 u w) [] [])
      (mkSt (bmTuple2 u w) [] []) 2 ((bmTuple2 u w).length + 2) := by
    have p1 : RRun (.popBit r0 .nop .nop .nop) (mkSt (false :: false :: bmTuple2 u w) [] [])
        (mkSt (false :: bmTuple2 u w) [] []) 1 ((bmTuple2 u w).length + 2) :=
      (RRun.popBitCons (pN := .nop) (p0 := .nop) (p1 := .nop) (r := r0) (b := false)
        (bs := false :: bmTuple2 u w) (s := mkSt (false :: false :: bmTuple2 u w) [] []) rfl
        (by rw [hsu0]; exact RRun.nop _)).mono (by omega) (by simp [htot])
    have p2 : RRun (.popBit r0 .nop .nop .nop) (mkSt (false :: bmTuple2 u w) [] [])
        (mkSt (bmTuple2 u w) [] []) 1 ((bmTuple2 u w).length + 1) :=
      (RRun.popBitCons (pN := .nop) (p0 := .nop) (p1 := .nop) (r := r0) (b := false)
        (bs := bmTuple2 u w) (s := mkSt (false :: bmTuple2 u w) [] []) rfl
        (by rw [hsu0]; exact RRun.nop _)).mono (by omega) (by simp [htot])
    exact (p1.seq p2).mono (by omega) (by omega)
  have hru_loop : ∀ (k : Nat) (acc tail : Word),
      RRun (.whilePop r2 readUnaryStep readUnaryStep)
        (mkSt (List.replicate k true ++ false :: tail) acc [true])
        (mkSt tail (List.replicate k true ++ acc) [])
        (4 * k + 3) (k + tail.length + acc.length + 2) := by
    intro k
    induction k with
    | zero =>
      intro acc tail
      have hb : RRun readUnaryStep (mkSt (false :: tail) acc []) (mkSt tail acc []) 1
          (tail.length + acc.length + 1) :=
        (RRun.popBitCons (pN := .nop) (p0 := .nop)
          (p1 := .seq (.pushBit r1 true) (.pushBit r2 true)) (r := r0) (b := false) (bs := tail)
          (s := mkSt (false :: tail) acc []) rfl
          (by rw [hsu0]; exact RRun.nop _)).mono (by omega) (by simp [htot]; omega)
      have hw := RRun.whileCons (r := r2) (p0 := readUnaryStep) (p1 := readUnaryStep)
        (b := true) (bs := []) (s := mkSt (false :: tail) acc [true]) rfl
        (by rw [hsu2]; exact hb) (RRun.whileNil (r := r2) rfl)
      exact hw.mono (by omega) (by simp [htot]; omega)
    | succ k ih =>
      intro acc tail
      have hstep1 := RRun.pushBit r1 true (mkSt (List.replicate k true ++ false :: tail) acc [])
      rw [hsu1] at hstep1
      have hstep2 := RRun.pushBit r2 true
        (mkSt (List.replicate k true ++ false :: tail) (true :: acc) [])
      rw [hsu2] at hstep2
      have hb : RRun readUnaryStep
          (mkSt (true :: (List.replicate k true ++ false :: tail)) acc [])
          (mkSt (List.replicate k true ++ false :: tail) (true :: acc) [true])
          3 (k + tail.length + acc.length + 3) := by
        have hp := RRun.popBitCons (pN := .nop) (p0 := .nop)
          (p1 := .seq (.pushBit r1 true) (.pushBit r2 true)) (r := r0) (b := true)
          (bs := List.replicate k true ++ false :: tail)
          (s := mkSt (true :: (List.replicate k true ++ false :: tail)) acc []) rfl
          (by rw [hsu0]; exact hstep1.seq hstep2)
        exact hp.mono (by omega) (by simp [htot]; omega)
      have hrec := ih (true :: acc) tail
      have hw := RRun.whileCons (r := r2) (p0 := readUnaryStep) (p1 := readUnaryStep)
        (b := true) (bs := [])
        (s := mkSt (true :: (List.replicate k true ++ false :: tail)) acc [true]) rfl
        (by rw [hsu2]; exact hb) hrec
      have hrep : List.replicate k true ++ true :: acc = List.replicate (k + 1) true ++ acc := by
        rw [List.replicate_succ', List.append_assoc]; rfl
      rw [hrep] at hw
      exact hw.mono (by omega) (by simp [htot]; omega)
  have hru : RRun readUnary (mkSt (bmTuple2 u w) [] [])
      (mkSt (u ++ w) (List.replicate u.length true) [])
      (4 * u.length + 4) (3 * u.length + w.length + 3) := by
    have hp := RRun.pushBit r2 true (mkSt (bmTuple2 u w) [] [])
    rw [hsu2] at hp
    have hbm : bmTuple2 u w = List.replicate u.length true ++ false :: (u ++ w) := by
      simp [bmTuple2, PNP.OptimalProofSystems.pairProof, PNP.SATCertificate.unary,
        List.append_assoc]
    rw [hbm] at hp ⊢
    have hl := hru_loop u.length [] (u ++ w)
    simp only [List.append_nil, List.length_nil, List.length_append] at hl
    exact (hp.seq hl).mono (by omega) (by simp [htot]; omega)
  have hcp : ∀ (xs acc : Word),
      RRun copyPrefix (mkSt (xs ++ w) (List.replicate xs.length true) acc)
        (mkSt w [] (xs.reverse ++ acc)) (3 * xs.length + 1)
        (2 * xs.length + w.length + acc.length) := by
    intro xs
    induction xs with
    | nil =>
      intro acc
      simpa [htot] using RRun.whileNil (r := r1) (p0 := popOne) (p1 := popOne)
        (s := mkSt w [] acc) rfl
    | cons b bs ih =>
      intro acc
      have hp : RRun popOne (mkSt (b :: (bs ++ w)) (List.replicate bs.length true) acc)
          (mkSt (bs ++ w) (List.replicate bs.length true) (b :: acc))
          2 (2 * bs.length + w.length + acc.length + 2) := by
        cases b with
        | false =>
          have hpb := RRun.pushBit r2 false (mkSt (bs ++ w) (List.replicate bs.length true) acc)
          rw [hsu2] at hpb
          exact (RRun.popBitCons (pN := .nop) (p0 := .pushBit r2 false) (p1 := .pushBit r2 true)
            (r := r0) (b := false) (bs := bs ++ w)
            (s := mkSt (false :: (bs ++ w)) (List.replicate bs.length true) acc) rfl
            (by rw [hsu0]; exact hpb)).mono (by omega) (by simp [htot]; omega)
        | true =>
          have hpb := RRun.pushBit r2 true (mkSt (bs ++ w) (List.replicate bs.length true) acc)
          rw [hsu2] at hpb
          exact (RRun.popBitCons (pN := .nop) (p0 := .pushBit r2 false) (p1 := .pushBit r2 true)
            (r := r0) (b := true) (bs := bs ++ w)
            (s := mkSt (true :: (bs ++ w)) (List.replicate bs.length true) acc) rfl
            (by rw [hsu0]; exact hpb)).mono (by omega) (by simp [htot]; omega)
      have hrec := ih (b :: acc)
      have hw := RRun.whileCons (r := r1) (p0 := popOne) (p1 := popOne) (b := true)
        (bs := List.replicate bs.length true)
        (s := mkSt (b :: (bs ++ w)) (List.replicate (b :: bs).length true) acc) rfl
        (by rw [hsu1]; exact hp) hrec
      have hrev : bs.reverse ++ b :: acc = (b :: bs).reverse ++ acc := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hrev] at hw
      exact hw.mono (by simp; omega) (by simp [htot]; omega)
  have hcp0 := hcp u []
  simp only [List.append_nil, List.length_nil] at hcp0
  have hcl := RRun.clear r0 (mkSt w [] u.reverse)
  rw [hsu0] at hcl
  have hrm := RRun.revMove h02 (mkSt [] [] u.reverse)
  have hrm' : supd (supd (mkSt [] [] u.reverse) r0
      ((mkSt [] [] u.reverse r2).reverse ++ mkSt [] [] u.reverse r0)) r2 [] = mkSt u [] [] := by
    funext i; fin_cases i <;> simp [supd, mkSt, r0, r1, r2]
  rw [hrm'] at hrm
  have hall := hd1.seq (hru.seq (hcp0.seq (hcl.seq hrm)))
  have hbmLen : (bmTuple2 u w).length = 2 * u.length + w.length + 1 := by
    simp [PNP.ClockedAlternationCore.bmTuple2_length]
  exact hall.mono (by omega) (by simp [htot, hbmLen]; omega)

/-- Lifting any `ClockedIODetCAPPEstimator T` to a `ClockedIONonDetCAPPEstimator` with explicit
polynomial input-extraction overhead and fuel-independent soundness. -/
theorem clockedIODetCAPP_to_ioNonDetCAPP {T : Nat → Nat} (E : ClockedIODetCAPPEstimator T) :
    ∃ (cOver : Nat) (EN : ClockedIONonDetCAPPEstimator (fun s => cOver * (s + 2) ^ 6 + T s)),
      EN.goodSize = E.goodSize ∧
      ∀ (C : B2Circuit) (w wOut : Word) (v fuel : Nat),
        C.WellFormed → C.varCount ≤ C.size → E.goodSize C.size →
        evalTransducer EN.prog (encodeCAPPNonDetInput C w) fuel = some wOut →
        decodeEstOutput wOut = some v →
        12 * Int.natAbs ((v : Int) * (2 ^ C.varCount : Nat) -
          (b2AcceptCount C : Int) * (EN.scale : Nat)) < EN.scale * 2 ^ C.varCount := by
  let prog := composeSProgBM (compileRProg extractFirstFromNonDetR) E.prog
  let cOver : Nat := 16 * 16 * 800000000
  have hDetSound : ∀ (C : B2Circuit) (w wOut : Word) (v fuel : Nat),
      C.WellFormed → C.varCount ≤ C.size → E.goodSize C.size →
      evalTransducer prog (encodeCAPPNonDetInput C w) fuel = some wOut →
      decodeEstOutput wOut = some v →
      12 * Int.natAbs ((v : Int) * (2 ^ C.varCount : Nat) -
        (b2AcceptCount C : Int) * (E.scale : Nat)) < E.scale * 2 ^ C.varCount := by
    intro C w wOut v fuel hwf hv hsz hev hdec
    obtain ⟨wOutE, vE, hevE, hdecE, haccE⟩ := E.accurate C hwf hv hsz
    obtain ⟨tR, mR, _, _, hrR⟩ := extractFirstFromNonDetR_run (encodeB2Circuit C) w
    obtain ⟨tS, mS, _, _, hrS⟩ := compileRProg_runs hrR
    have hrS' : SRuns (compileRProg extractFirstFromNonDetR)
        (initSState 6 (encodeCAPPNonDetInput C w)) tS mS (initSState 6 (encodeB2Circuit C)) := by
      convert hrS using 1 <;> (funext i; fin_cases i <;> rfl)
    have hrunBig : evalTransducer prog (encodeCAPPNonDetInput C w)
        (16 * tS * (mS + 7 + 1) + T C.size) = some wOutE :=
      evalTransducer_composeSProgBM (compileRProg extractFirstFromNonDetR) E.prog
        hrS' rfl (fun j hj => by simp [initSState, hj]) hevE
    set F := 16 * tS * (mS + 7 + 1) + T C.size
    have h1 := evalTransducer_mono_fuel (le_max_left fuel F) hev
    have h2 := evalTransducer_mono_fuel (le_max_right fuel F) hrunBig
    rw [h1] at h2
    injection h2 with hwEq
    rw [← hwEq, hdec] at hdecE
    injection hdecE with hvEq
    rw [hvEq]
    exact haccE
  refine ⟨cOver, {
    prog := prog
    scale := E.scale
    scale_pos := E.scale_pos
    goodSize := E.goodSize
    good_io := E.good_io
    complete := fun C hwf hv hsz => by
      obtain ⟨wOutE, vE, hevE, hdecE, _⟩ := E.accurate C hwf hv hsz
      obtain ⟨tR, mR, htR, hmR, hrR⟩ := extractFirstFromNonDetR_run (encodeB2Circuit C) []
      obtain ⟨tS, mS, htS, hmS, hrS⟩ := compileRProg_runs hrR
      have hrS' : SRuns (compileRProg extractFirstFromNonDetR)
          (initSState 6 (encodeCAPPNonDetInput C [])) tS mS (initSState 6 (encodeB2Circuit C)) := by
        convert hrS using 1 <;> (funext i; fin_cases i <;> rfl)
      have hrun := evalTransducer_composeSProgBM (compileRProg extractFirstFromNonDetR) E.prog
        hrS' rfl (fun j hj => by simp [initSState, hj]) hevE
      have hlen : (encodeB2Circuit C).length ≤ 90 * (C.size + 2) ^ 2 := by
        have h1 := encodeB2Circuit_length_le C hwf hv
        have h2 : Nat.clog 2 (C.size + 2) ≤ C.size + 2 := by
          refine (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ?_
          exact le_of_lt Nat.lt_two_pow_self
        nlinarith
      set N := (C.size + 2) ^ 2
      have hN : 4 ≤ N := by dsimp [N]; nlinarith
      have hUle : (encodeB2Circuit C).length ≤ 90 * N := hlen
      have htR' : tR ≤ 730 * N := by omega
      have hmR' : mR ≤ 370 * N := by simp at hmR; omega
      have htS' : tS ≤ 16 * (730 * N) * (370 * N + 1) :=
        le_trans htS (Nat.mul_le_mul (Nat.mul_le_mul_left 16 htR') (Nat.succ_le_succ hmR'))
      have hmS' : mS ≤ 4 * (370 * N) + 6 := by omega
      have hN3 : N * N * N = (C.size + 2) ^ 6 := by dsimp [N]; ring
      have hStep : 16 * tS * (mS + 7 + 1) ≤ cOver * (C.size + 2) ^ 6 := by
        have h1 : tS ≤ 16 * 730 * 371 * (N * N) := by
          have : 370 * N + 1 ≤ 371 * N := by omega
          calc tS ≤ 16 * (730 * N) * (370 * N + 1) := htS'
            _ ≤ 16 * (730 * N) * (371 * N) := Nat.mul_le_mul_left _ this
            _ = 16 * 730 * 371 * (N * N) := by ring
        have h2 : mS + 7 + 1 ≤ 1490 * N := by omega
        calc 16 * tS * (mS + 7 + 1)
            ≤ 16 * (16 * 730 * 371 * (N * N)) * (1490 * N) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 16 h1) h2
          _ = 16 * 16 * (730 * 371 * 1490) * (N * N * N) := by ring
          _ ≤ cOver * (C.size + 2) ^ 6 := by
              rw [hN3]; exact Nat.mul_le_mul_right _ (by dsimp [cOver]; decide)
      refine ⟨[], wOutE, vE, Nat.zero_le _, ?_, hdecE⟩
      exact evalTransducer_mono_fuel (by change 16 * tS * (mS + 7 + 1) + T C.size ≤ _; omega) hrun
    sound := fun C w wOut v hwf hv hsz _ hev hdec =>
      hDetSound C w wOut v _ hwf hv hsz hev hdec
  }, rfl, hDetSound⟩

/-- **Exact `i.o.-prSUBEXP ⊆ i.o.-prNSUBEXP` on Clocked Carriers
(`clocked_prbppInIOSUBEXP_implies_IONSUBEXP`):** absorbs the polynomial input-extraction overhead
asymptotically into `2 ^ (s / invE + 1)` by instantiating the deterministic estimator at
`2 * invE`. -/
theorem clocked_prbppInIOSUBEXP_implies_IONSUBEXP (h : ClockedPRBPPInIOSUBEXP) :
    ClockedPRBPPInIONSUBEXP := by
  intro invE hpos
  obtain ⟨E⟩ := h (2 * invE) (by omega)
  obtain ⟨cOver, EN, hgsEq, hSoundAll⟩ := clockedIODetCAPP_to_ioNonDetCAPP E
  have hAbsorb : ∃ s₀ : Nat, ∀ s : Nat, s₀ ≤ s →
      cOver * (s + 2) ^ 6 + 2 ^ (s / (2 * invE) + 1) ≤ 2 ^ (s / invE + 1) := by
    let K := (cOver + 1) * (2 * invE + 2) ^ 6
    let s₀ := 2 * invE * (K + 35)
    refine ⟨s₀, fun s hs => ?_⟩
    set q := s / (2 * invE)
    have hq_ge : K + 35 ≤ q := by
      have hmul : 2 * invE * (K + 35) ≤ s := hs
      exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * invE)).mpr (by rw [Nat.mul_comm]; exact hmul)
    have h2q_le : 2 * q ≤ s / invE := by
      refine (Nat.le_div_iff_mul_le (by omega : 0 < invE)).mpr ?_
      have hdiv : 2 * invE * q ≤ s := Nat.mul_div_le s (2 * invE)
      have heq : 2 * q * invE = 2 * invE * q := by ring
      omega
    have hs_lt : s + 2 ≤ (2 * invE + 2) * (q + 1) := by
      have hdm : 2 * invE * q + s % (2 * invE) = s := Nat.div_add_mod s (2 * invE)
      have hmod : s % (2 * invE) < 2 * invE := Nat.mod_lt s (by omega : 0 < 2 * invE)
      have hring : (2 * invE + 2) * (q + 1) = 2 * invE * q + 2 * invE + 2 * q + 2 := by ring
      omega
    have hpow6 : ∀ m : Nat, 30 ≤ m → (m + 1) ^ 6 ≤ 2 ^ (m + 1) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        rcases eq_or_lt_of_le hm with h30 | hgt
        · rw [← h30]; decide
        · have ih' := ih (by omega)
          have hstep : (m + 2) ^ 6 ≤ 2 * (m + 1) ^ 6 := by
            have hm30 : 30 ≤ m := by omega
            have h6 : 30 * m ^ 4 + 120 * m ^ 3 + 210 * m ^ 2 + 180 * m + 62 ≤ m ^ 6 := by
              have hm2 : 900 ≤ m ^ 2 := by nlinarith
              have hm3 : 30 * m ^ 2 ≤ m ^ 3 := by nlinarith
              have hm4 : 30 * m ^ 3 ≤ m ^ 4 := by nlinarith
              have hm5 : 900 * m ^ 4 ≤ m ^ 6 := by
                calc 900 * m ^ 4 ≤ m ^ 2 * m ^ 4 := Nat.mul_le_mul_right _ hm2
                  _ = m ^ 6 := by ring
              nlinarith
            have hexp1 : (m + 2) ^ 6 =
                m ^ 6 + 12 * m ^ 5 + 60 * m ^ 4 + 160 * m ^ 3 + 240 * m ^ 2 + 192 * m + 64 := by
              ring
            have hexp2 : 2 * (m + 1) ^ 6 =
                2 * m ^ 6 + 12 * m ^ 5 + 30 * m ^ 4 + 40 * m ^ 3 + 30 * m ^ 2 + 12 * m + 2 := by
              ring
            omega
          calc (m + 2) ^ 6 ≤ 2 * (m + 1) ^ 6 := hstep
            _ ≤ 2 * 2 ^ (m + 1) := Nat.mul_le_mul_left 2 ih'
            _ = 2 ^ (m + 2) := by rw [Nat.pow_succ']; ring
    have hK_lt : K ≤ 2 ^ (q - 2) := by
      have h2 : K ≤ q - 2 := by clear * - hq_ge; omega
      have h3 : q - 2 < 2 ^ (q - 2) := Nat.lt_pow_self (by decide : 1 < 2)
      exact le_trans h2 (Nat.le_of_lt h3)
    have hq1 : (q + 1) ^ 6 ≤ 2 ^ (q + 1) := hpow6 q (by clear * - hq_ge; omega)
    have hpoly : cOver * (s + 2) ^ 6 ≤ 2 ^ (2 * q - 1) := by
      have h1 : cOver * (s + 2) ^ 6 ≤ (cOver + 1) * ((2 * invE + 2) * (q + 1)) ^ 6 :=
        Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_left hs_lt 6)
      have h2 : (cOver + 1) * ((2 * invE + 2) * (q + 1)) ^ 6 = K * (q + 1) ^ 6 := by
        dsimp only [K]; rw [mul_pow]; ring
      have h3 : K * (q + 1) ^ 6 ≤ 2 ^ (q - 2) * 2 ^ (q + 1) :=
        Nat.mul_le_mul hK_lt hq1
      have h4 : 2 ^ (q - 2) * 2 ^ (q + 1) = 2 ^ (2 * q - 1) := by
        rw [← Nat.pow_add]; congr 1; clear * - hq_ge; omega
      exact le_trans h1 (le_trans (le_of_eq h2) (le_trans h3 (le_of_eq h4)))
    have h2nd : 2 ^ (q + 1) ≤ 2 ^ (2 * q - 1) :=
      Nat.pow_le_pow_right (by decide) (by clear * - hq_ge; omega)
    have hsum : 2 ^ (2 * q - 1) + 2 ^ (2 * q - 1) ≤ 2 ^ (2 * q + 1) := by
      rw [← Nat.two_mul, ← Nat.pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by clear * - hq_ge; omega)
    have htop : 2 ^ (2 * q + 1) ≤ 2 ^ (s / invE + 1) :=
      Nat.pow_le_pow_right (by decide) (by clear * - h2q_le; omega)
    exact le_trans (Nat.add_le_add hpoly h2nd) (le_trans hsum htop)
  obtain ⟨s₀, hs₀⟩ := hAbsorb
  refine ⟨{
    prog := EN.prog
    scale := EN.scale
    scale_pos := EN.scale_pos
    goodSize := fun s => s₀ ≤ s ∧ EN.goodSize s
    good_io := fun n₀ => by
      obtain ⟨n, hn, hgn⟩ := EN.good_io (max n₀ s₀)
      exact ⟨n, le_trans (le_max_left _ _) hn, le_trans (le_max_right _ _) hn, hgn⟩
    complete := fun C hwf hv ⟨hge, hgn⟩ => by
      obtain ⟨w, wOut, v, hw, hev, hdec⟩ := EN.complete C hwf hv hgn
      have hle := hs₀ C.size hge
      exact ⟨w, wOut, v, le_trans hw hle, evalTransducer_mono_fuel hle hev, hdec⟩
    sound := fun C w wOut v hwf hv ⟨_, hgn⟩ _ hev hdec => by
      rw [hgsEq] at hgn
      exact hSoundAll C w wOut v _ hwf hv hgn hev hdec
  }⟩

/-! ### Section 3.1: 1-Step Impossibility Anti-Collapse for Clocked `CAPP` Estimators -/

/-- Constant-`true` well-formed `B2Circuit` with `1` input variable and exactly `s` gates. -/
def constTrueB2Circuit (s : Nat) : B2Circuit :=
  { varCount := 1
    gates := List.replicate s ⟨B2Op.constOp true, 0, 0⟩
    out := .const true }

/-- Constant-`false` well-formed `B2Circuit` with `1` input variable and exactly `s` gates. -/
def constFalseB2Circuit (s : Nat) : B2Circuit :=
  { varCount := 1
    gates := List.replicate s ⟨B2Op.constOp true, 0, 0⟩
    out := .const false }

/-- Well-formedness, size, and acceptance count (`2`) of `constTrueB2Circuit s`. -/
theorem constTrueB2Circuit_spec (s : Nat) :
    (constTrueB2Circuit s).WellFormed ∧
    (constTrueB2Circuit s).size = s ∧
    b2AcceptCount (constTrueB2Circuit s) = 2 := by
  refine ⟨⟨rfl, fun i => by simp [constTrueB2Circuit]⟩, by simp [constTrueB2Circuit, B2Circuit.size], ?_⟩
  simp [b2AcceptCount, constTrueB2Circuit, B2Circuit.eval, B2Out.eval, wordsOfLen]

/-- Well-formedness, size, and acceptance count (`0`) of `constFalseB2Circuit s`. -/
theorem constFalseB2Circuit_spec (s : Nat) :
    (constFalseB2Circuit s).WellFormed ∧
    (constFalseB2Circuit s).size = s ∧
    b2AcceptCount (constFalseB2Circuit s) = 0 := by
  refine ⟨⟨rfl, fun i => by simp [constFalseB2Circuit]⟩, by simp [constFalseB2Circuit, B2Circuit.size], ?_⟩
  simp [b2AcceptCount, constFalseB2Circuit, B2Circuit.eval, B2Out.eval, wordsOfLen]

private theorem no_single_val_approx_zero_and_one (scale v : Nat) (_hpos : 1 ≤ scale)
    (h1 : 12 * Int.natAbs ((v : Int) * (2 ^ 1 : Nat) - (2 : Int) * (scale : Nat)) < scale * 2 ^ 1)
    (h0 : 12 * Int.natAbs ((v : Int) * (2 ^ 1 : Nat) - (0 : Int) * (scale : Nat)) < scale * 2 ^ 1) :
    False := by
  have h1' : 12 * Int.natAbs (2 * (v : Int) - 2 * (scale : Int)) < 2 * scale := by
    simpa [mul_comm] using h1
  have h0' : 12 * Int.natAbs (2 * (v : Int)) < 2 * scale := by
    simpa [mul_comm] using h0
  omega

/-- **1-Step Anti-Collapse (`clocked_ioDetCAPP_one_step_isEmpty`):** No `BinaryMachine.Program`
can estimate `CAPP` within `1/12` in `1` step, because `constTrueB2Circuit s` and
`constFalseB2Circuit s` share leading `[false, false]` guard bits and identical size `s`. -/
theorem clocked_ioDetCAPP_one_step_isEmpty :
    IsEmpty (ClockedIODetCAPPEstimator (fun _ => 1)) := by
  refine ⟨fun E => ?_⟩
  obtain ⟨s, hs1, hgs⟩ := E.good_io 1
  have hT := constTrueB2Circuit_spec s
  have hF := constFalseB2Circuit_spec s
  obtain ⟨wT, vT, hevT, hdecT, haccT⟩ :=
    E.accurate (constTrueB2Circuit s) hT.1 (by rw [hT.2.1]; exact hs1)
      (by rwa [hT.2.1])
  obtain ⟨wF, vF, hevF, hdecF, haccF⟩ :=
    E.accurate (constFalseB2Circuit s) hF.1 (by rw [hF.2.1]; exact hs1)
      (by rwa [hF.2.1])
  have hind := one_step_evalTransducer_decodeEst_indep E.prog
    (pairWord (List.replicate 1 true)
      (pairWord (encodeB2Gates (constTrueB2Circuit s).gates) (encodeB2Out (constTrueB2Circuit s).out)))
    (pairWord (List.replicate 1 true)
      (pairWord (encodeB2Gates (constFalseB2Circuit s).gates) (encodeB2Out (constFalseB2Circuit s).out)))
  change (evalTransducer E.prog (encodeB2Circuit (constTrueB2Circuit s)) 1).bind decodeEstOutput =
    (evalTransducer E.prog (encodeB2Circuit (constFalseB2Circuit s)) 1).bind decodeEstOutput at hind
  rw [hevT, hevF, Option.bind_some, Option.bind_some, hdecT, hdecF] at hind
  injection hind with hvEq
  rw [hvEq, hT.2.2] at haccT
  rw [hF.2.2] at haccF
  exact no_single_val_approx_zero_and_one E.scale vF E.scale_pos haccT haccF

/-- **1-Step Nondeterministic Anti-Collapse (`clocked_ioNonDetCAPP_one_step_isEmpty`):** Even with
nondeterministic witnesses, no `BinaryMachine.Program` can estimate `CAPP` within `1/12` in `1`
step. -/
theorem clocked_ioNonDetCAPP_one_step_isEmpty :
    IsEmpty (ClockedIONonDetCAPPEstimator (fun _ => 1)) := by
  refine ⟨fun E => ?_⟩
  obtain ⟨s, hs1, hgs⟩ := E.good_io 1
  have hT := constTrueB2Circuit_spec s
  have hF := constFalseB2Circuit_spec s
  obtain ⟨wT, wOutT, vT, hwT, hevT, hdecT⟩ :=
    E.complete (constTrueB2Circuit s) hT.1 (by rw [hT.2.1]; exact hs1)
      (by rwa [hT.2.1])
  obtain ⟨wF, wOutF, vF, hwF, hevF, hdecF⟩ :=
    E.complete (constFalseB2Circuit s) hF.1 (by rw [hF.2.1]; exact hs1)
      (by rwa [hF.2.1])
  have haccT := E.sound (constTrueB2Circuit s) wT wOutT vT hT.1
    (by rw [hT.2.1]; exact hs1) (by rwa [hT.2.1]) hwT hevT hdecT
  have haccF := E.sound (constFalseB2Circuit s) wF wOutF vF hF.1
    (by rw [hF.2.1]; exact hs1) (by rwa [hF.2.1]) hwF hevF hdecF
  have hind := one_step_evalTransducer_decodeEst_indep E.prog
    (bmTuple2 (encodeB2Circuit (constTrueB2Circuit s)) wT)
    (bmTuple2 (encodeB2Circuit (constFalseB2Circuit s)) wF)
  change (evalTransducer E.prog (encodeCAPPNonDetInput (constTrueB2Circuit s) wT) 1).bind
      decodeEstOutput =
    (evalTransducer E.prog (encodeCAPPNonDetInput (constFalseB2Circuit s) wF) 1).bind
      decodeEstOutput at hind
  rw [hevT, hevF, Option.bind_some, Option.bind_some, hdecT, hdecF] at hind
  injection hind with hvEq
  rw [hvEq, hT.2.2] at haccT
  rw [hF.2.2] at haccF
  exact no_single_val_approx_zero_and_one E.scale vF E.scale_pos haccT haccF

/-! ### Section 3.2: Clocked `NTIME`-Uniform `B2Circuit`s, Countable Anti-Collapse, & Re-Anchored `NETH` -/

/-- **Repaired Clocked `NTIME[T]`-Uniform `S`-Size `B2Circuit`s (`ClockedNTIMEUniformB2Circuits`):**
A physical `BinaryMachine.Program` generating a valid `B2Circuit` via `evalTransducer` and
`decodeB2Circuit` from `(1^n, w)` (`|w| ≤ T n`) within `T n` physical transitions. -/
structure ClockedNTIMEUniformB2Circuits (T S : Nat → Nat) (L : Word → Bool) where
  -- Concrete `BinaryMachine` circuit-generator transducer.
  prog : PNP.BinaryMachine.Program
  -- Completeness: on every length `n`, some witness `w` (`|w| ≤ T n`) produces a decoded circuit.
  complete : ∀ n : Nat,
    ∃ (w wOut : Word) (C : B2Circuit),
      w.length ≤ T n ∧
      evalTransducer prog (bmTuple2 (List.replicate n true) w) (T n) = some wOut ∧
      decodeB2Circuit wOut = some C
  -- Soundness: every witness `w` (`|w| ≤ T n`) yielding a decoded circuit produces a valid
  -- `≤ S n` circuit computing `L` on `{0,1}^n`.
  sound : ∀ (n : Nat) (w wOut : Word) (C : B2Circuit),
    w.length ≤ T n →
    evalTransducer prog (bmTuple2 (List.replicate n true) w) (T n) = some wOut →
    decodeB2Circuit wOut = some C →
    C.size ≤ S n ∧ ComputesB2Slice C L n

/-- **Repaired Clocked Infinitely-Often `NTIME[T]`-Uniform `S`-Size `B2Circuit`s:**
succeeds on an infinite set `goodLen` of input lengths via physical `evalTransducer`. -/
structure ClockedIONTIMEUniformB2Circuits (T S : Nat → Nat) (L : Word → Bool) where
  -- Concrete `BinaryMachine` circuit-generator transducer.
  prog : PNP.BinaryMachine.Program
  -- Infinite set of good input lengths.
  goodLen : Nat → Prop
  -- Infinitely many good lengths.
  good_io : ∀ n₀ : Nat, ∃ n : Nat, n₀ ≤ n ∧ goodLen n
  -- Completeness on `goodLen n`.
  complete : ∀ n : Nat, goodLen n →
    ∃ (w wOut : Word) (C : B2Circuit),
      w.length ≤ T n ∧
      evalTransducer prog (bmTuple2 (List.replicate n true) w) (T n) = some wOut ∧
      decodeB2Circuit wOut = some C
  -- Soundness on `goodLen n`.
  sound : ∀ (n : Nat) (w wOut : Word) (C : B2Circuit),
    goodLen n → w.length ≤ T n →
    evalTransducer prog (bmTuple2 (List.replicate n true) w) (T n) = some wOut →
    decodeB2Circuit wOut = some C →
    C.size ≤ S n ∧ ComputesB2Slice C L n

/-- **Countable Anti-Collapse for `ClockedNTIMEUniformB2Circuits`:** For EVERY pair of time/size
bounds `(T, S)`, diagonalizing over `BinaryMachine.decodeProgram` yields an explicit language
`L : Word → Bool` with NO `ClockedNTIMEUniformB2Circuits T S L`. -/
theorem clocked_ntime_uniform_countable_diag (T S : Nat → Nat) :
    ∃ L : Word → Bool, ¬ Nonempty (ClockedNTIMEUniformB2Circuits T S L) := by
  let firstCirc (n : Nat) : Option B2Circuit :=
    let p := PNP.BinaryMachine.decodeProgram n
    let cands := PNP.LiuPass23LeakageResilientDerand.wordsUpTo (T n)
    match cands.find? (fun w =>
        ((evalTransducer p (bmTuple2 (List.replicate n true) w) (T n)).bind
          decodeB2Circuit).isSome) with
    | none => none
    | some w =>
      (evalTransducer p (bmTuple2 (List.replicate n true) w) (T n)).bind decodeB2Circuit
  let L : Word → Bool := fun x =>
    match firstCirc x.length with
    | none => false
    | some C => !C.eval (List.replicate x.length false)
  refine ⟨L, fun ⟨U⟩ => ?_⟩
  let n := Encodable.encode U.prog
  have hdecP : PNP.BinaryMachine.decodeProgram n = U.prog :=
    PNP.BinaryMachine.decodeProgram_encode U.prog
  obtain ⟨w₀, wOut₀, C₀, hw₀, hev₀, hdec₀⟩ := U.complete n
  have hmem₀ : w₀ ∈ PNP.LiuPass23LeakageResilientDerand.wordsUpTo (T n) :=
    PNP.LiuPass23LeakageResilientDerand.mem_wordsUpTo_of_length_le hw₀
  have hpred₀ : ((evalTransducer (PNP.BinaryMachine.decodeProgram n)
      (bmTuple2 (List.replicate n true) w₀) (T n)).bind decodeB2Circuit).isSome = true := by
    rw [hdecP, hev₀, Option.bind_some, hdec₀]; rfl
  have hexSome : (PNP.LiuPass23LeakageResilientDerand.wordsUpTo (T n)).find? (fun w =>
      ((evalTransducer (PNP.BinaryMachine.decodeProgram n)
        (bmTuple2 (List.replicate n true) w) (T n)).bind decodeB2Circuit).isSome) ≠ none := by
    intro hnone
    have hfalse := List.find?_eq_none.mp hnone w₀ hmem₀
    rw [hpred₀] at hfalse
    exact hfalse rfl
  cases hfind : (PNP.LiuPass23LeakageResilientDerand.wordsUpTo (T n)).find? (fun w =>
      ((evalTransducer (PNP.BinaryMachine.decodeProgram n)
        (bmTuple2 (List.replicate n true) w) (T n)).bind decodeB2Circuit).isSome) with
  | none => exact hexSome hfind
  | some w₁ =>
    have hw₁_mem : w₁ ∈ PNP.LiuPass23LeakageResilientDerand.wordsUpTo (T n) :=
      List.mem_of_find?_eq_some hfind
    have hw₁_len : w₁.length ≤ T n := by
      unfold PNP.LiuPass23LeakageResilientDerand.wordsUpTo at hw₁_mem
      obtain ⟨k, hk_rng, hk_mem⟩ := List.mem_flatMap.mp hw₁_mem
      have hk_le : k ≤ T n := Nat.lt_succ_iff.mp (List.mem_range.mp hk_rng)
      have hlen_k : w₁.length = k := (mem_wordsOfLen_iff k w₁).mp hk_mem
      omega
    have hw₁_ok := List.find?_some hfind
    cases hev₁ : evalTransducer U.prog (bmTuple2 (List.replicate n true) w₁) (T n) with
    | none =>
      rw [hdecP, hev₁] at hw₁_ok
      simp at hw₁_ok
    | some wOut₁ =>
      cases hdec₁ : decodeB2Circuit wOut₁ with
      | none =>
        rw [hdecP, hev₁, Option.bind_some, hdec₁] at hw₁_ok
        simp at hw₁_ok
      | some C₁ =>
        have hcomp := (U.sound n w₁ wOut₁ C₁ hw₁_len hev₁ hdec₁).2
        have heq := hcomp.2.2 (List.replicate n false) (by simp)
        have hfc : firstCirc n = some C₁ := by
          dsimp only [firstCirc]
          rw [hfind]
          dsimp only
          rw [hdecP, hev₁, Option.bind_some, hdec₁]
        have hLval : L (List.replicate n false) = !C₁.eval (List.replicate n false) := by
          dsimp only [L]
          rw [List.length_replicate, hfc]
        rw [hLval] at heq
        cases hcv : C₁.eval (List.replicate n false) <;> simp [hcv] at heq

/-- **Re-Anchored Clocked `CRTY '23` `NETH` Bootstrap Interface (`ClockedCRTYNethBootstrap`):**
Replaces legacy vacuous/unclocked `PRBPPInIOSUBEXP`, `PRBPPInIONSUBEXP`, and
`NTIMEUniformB2Circuits` with their repaired physical `BinaryMachine` counterparts while reusing
`CRTY23`'s already-clocked `InEClass`, `ENotInPPoly`, `ENotInExpSizeIO`, and `ENotInExpSizeAA`. -/
structure ClockedCRTYNethBootstrap where
  -- Low-end `NETH` parameter (`δ = 1 / invDeltaLow > 0`).
  invDeltaLow : Nat
  -- Positivity of `invDeltaLow`.
  invDeltaLow_pos : 1 ≤ invDeltaLow
  -- Low-end `E`-hard language witness.
  hardLow : Word → Bool
  -- `hardLow` belongs to clocked `E = DTIME[2^{O(n)}]`.
  hardLow_in_E : PNP.CRTY23IteratedHSGAndCircuitLB.InEClass hardLow
  -- Low-end `NETH`: `hardLow` lacks clocked `NTIME[2^{n^δ}]`-uniform polynomial-size circuits.
  neth_low : ∀ c : Nat,
    ¬ Nonempty (ClockedNTIMEUniformB2Circuits
      (fun n => PNP.CRTY23IteratedHSGAndCircuitLB.nethSubexpTime invDeltaLow n)
      (fun n => (n + 2) ^ c)
      hardLow)
  -- Prop 6.6(2) low-end collapse onto clocked `NTIME`-uniform circuits.
  prop6_6_low :
    ClockedPRBPPInIONSUBEXP →
    (∃ c : Nat, ¬ PNP.CRTY23IteratedHSGAndCircuitLB.NotInB2SizeIO hardLow (fun n => (n + 2) ^ c)) →
    ∃ c' : Nat, Nonempty (ClockedNTIMEUniformB2Circuits
      (fun n => PNP.CRTY23IteratedHSGAndCircuitLB.nethSubexpTime invDeltaLow n)
      (fun n => (n + 2) ^ c')
      hardLow)
  -- Classical `[Bab+93; Uma03]` implication targeting clocked `i.o.-prSUBEXP`.
  bfnw_umans_low : PNP.CRTY23IteratedHSGAndCircuitLB.ENotInPPoly → ClockedPRBPPInIOSUBEXP
  -- High-end `NETH` parameter (`δ = 1 / invDeltaHigh > 0`).
  invDeltaHigh : Nat
  -- Positivity of `invDeltaHigh`.
  invDeltaHigh_pos : 1 ≤ invDeltaHigh
  -- High-end `E`-hard language witness.
  hardHigh : Word → Bool
  -- `hardHigh` belongs to clocked `E`.
  hardHigh_in_E : PNP.CRTY23IteratedHSGAndCircuitLB.InEClass hardHigh
  -- High-end `NETH`: `hardHigh` lacks clocked `i.o.` `NTIME[2^{δ n}]`-uniform poly-size circuits.
  neth_high_io : ∀ c : Nat,
    ¬ Nonempty (ClockedIONTIMEUniformB2Circuits
      (fun n => 2 ^ (n / invDeltaHigh))
      (fun n => (n + 2) ^ c)
      hardHigh)
  -- Prop 6.6(1) high-end `i.o.` collapse.
  prop6_6_high_io :
    ClockedPRBPPInIOPRP →
    (∃ invE : Nat, 1 ≤ invE ∧
      ¬ PNP.CRTY23IteratedHSGAndCircuitLB.NotInB2SizeIO hardHigh (fun n => 2 ^ (n / invE))) →
    ∃ c' : Nat, Nonempty (ClockedIONTIMEUniformB2Circuits
      (fun n => 2 ^ (n / invDeltaHigh))
      (fun n => (n + 2) ^ c')
      hardHigh)
  -- Prop 6.7 high-end `a.a.` collapse.
  prop6_7_high_aa :
    ClockedPRBPPInAAPRP →
    (∃ invE : Nat, 1 ≤ invE ∧
      ¬ PNP.CRTY23IteratedHSGAndCircuitLB.NotInB2SizeAA hardHigh (fun n => 2 ^ (n / invE))) →
    ∃ c' : Nat, Nonempty (ClockedIONTIMEUniformB2Circuits
      (fun n => 2 ^ (n / invDeltaHigh))
      (fun n => (n + 2) ^ c')
      hardHigh)
  -- Classical `[IW99]` implication targeting clocked `i.o.-prP`.
  iw99_high_io : PNP.CRTY23IteratedHSGAndCircuitLB.ENotInExpSizeIO → ClockedPRBPPInIOPRP
  -- Almost-always `[IW99]` implication targeting clocked `a.a.-prP`.
  iw99_high_aa : PNP.CRTY23IteratedHSGAndCircuitLB.ENotInExpSizeAA → ClockedPRBPPInAAPRP

/-- **Re-Anchored `CRTY '23` Theorem 6.8 / 1.4 (`clocked_crty23_neth_low_end_equiv`):**
Under `ClockedCRTYNethBootstrap`, `ClockedPRBPPInIONSUBEXP`, `ClockedPRBPPInIOSUBEXP`, and
`ENotInPPoly` are pairwise equivalent. -/
theorem clocked_crty23_neth_low_end_equiv (B : ClockedCRTYNethBootstrap) :
    (ClockedPRBPPInIONSUBEXP ↔ ClockedPRBPPInIOSUBEXP) ∧
    (ClockedPRBPPInIOSUBEXP ↔ PNP.CRTY23IteratedHSGAndCircuitLB.ENotInPPoly) ∧
    (ClockedPRBPPInIONSUBEXP ↔ PNP.CRTY23IteratedHSGAndCircuitLB.ENotInPPoly) := by
  have h13 : ClockedPRBPPInIONSUBEXP → PNP.CRTY23IteratedHSGAndCircuitLB.ENotInPPoly := by
    intro hns
    refine ⟨B.hardLow, B.hardLow_in_E, fun c => ?_⟩
    by_contra hnot
    obtain ⟨c', hc'⟩ := B.prop6_6_low hns ⟨c, hnot⟩
    exact B.neth_low c' hc'
  have h32 : PNP.CRTY23IteratedHSGAndCircuitLB.ENotInPPoly → ClockedPRBPPInIOSUBEXP :=
    B.bfnw_umans_low
  have h21 : ClockedPRBPPInIOSUBEXP → ClockedPRBPPInIONSUBEXP :=
    clocked_prbppInIOSUBEXP_implies_IONSUBEXP
  exact ⟨⟨fun h => h32 (h13 h), h21⟩, ⟨fun h => h13 (h21 h), h32⟩,
    ⟨h13, fun h => h21 (h32 h)⟩⟩

/-- **Re-Anchored `CRTY '23` Theorem 6.9 / 1.5 (`clocked_crty23_neth_high_end_equiv`):**
Under `ClockedCRTYNethBootstrap`, `ClockedPRBPPInIOPRP ↔ ENotInExpSizeIO` and
`ClockedPRBPPInAAPRP ↔ ENotInExpSizeAA`. -/
theorem clocked_crty23_neth_high_end_equiv (B : ClockedCRTYNethBootstrap) :
    (ClockedPRBPPInIOPRP ↔ PNP.CRTY23IteratedHSGAndCircuitLB.ENotInExpSizeIO) ∧
    (ClockedPRBPPInAAPRP ↔ PNP.CRTY23IteratedHSGAndCircuitLB.ENotInExpSizeAA) := by
  constructor
  · constructor
    · intro hprp
      by_contra hnot
      have hsmall : ∃ invE : Nat, 1 ≤ invE ∧
          ¬ PNP.CRTY23IteratedHSGAndCircuitLB.NotInB2SizeIO B.hardHigh
              (fun n => 2 ^ (n / invE)) :=
        ⟨1, le_refl _, fun hhard => hnot ⟨B.hardHigh, 1, B.hardHigh_in_E, le_refl _, hhard⟩⟩
      obtain ⟨c', hc'⟩ := B.prop6_6_high_io hprp hsmall
      exact B.neth_high_io c' hc'
    · exact B.iw99_high_io
  · constructor
    · intro haaprp
      by_contra hnot
      have hsmall : ∃ invE : Nat, 1 ≤ invE ∧
          ¬ PNP.CRTY23IteratedHSGAndCircuitLB.NotInB2SizeAA B.hardHigh
              (fun n => 2 ^ (n / invE)) :=
        ⟨1, le_refl _, fun hhard => hnot ⟨B.hardHigh, 1, B.hardHigh_in_E, le_refl _, hhard⟩⟩
      obtain ⟨c', hc'⟩ := B.prop6_7_high_aa haaprp hsmall
      exact B.neth_high_io c' hc'
    · exact B.iw99_high_aa

/-- **Non-Vacuity Consistency Model for the `CRTY '23` `NETH` Implication Graph:**
Demonstrates that unlike the legacy empty structure, the 3-node implication schema
`((P_NS → P_E) ∧ (P_E → P_S) ∧ (P_S → P_NS))` is simultaneously consistent with both the
all-true `(True, True, True)` and all-false `(False, False, False)` regimes. -/
theorem clocked_crty23_neth_graph_consistent :
    (∃ (P_NS P_S P_E : Prop),
      (P_NS → P_E) ∧ (P_E → P_S) ∧ (P_S → P_NS) ∧ P_NS ∧ P_S ∧ P_E) ∧
    (∃ (P_NS P_S P_E : Prop),
      (P_NS → P_E) ∧ (P_E → P_S) ∧ (P_S → P_NS) ∧ ¬ P_NS ∧ ¬ P_S ∧ ¬ P_E) :=
  ⟨⟨True, True, True, fun _ => trivial, fun _ => trivial, fun _ => trivial,
      trivial, trivial, trivial⟩,
   ⟨False, False, False, id, id, id, id, id, id⟩⟩

/-! ## Section 4: `Liu–Pass '23` Legacy Defect Refutations -/

/-- **Refutation 1 (`liupass23_no_almost_all_leakage_hard`):** Unconstrained
`LeakageAttackerPair.att` allows `att x _ _ := f x` (zero coins, zero leakage), breaking EVERY
function `f : Word → Word` at every leakage bound `ℓ` and time bound `T`. -/
theorem liupass23_no_almost_all_leakage_hard (T ℓ : Nat → Nat) (f : Word → Word) :
    ¬ PNP.LiuPass23LeakageResilientDerand.AlmostAllLeakageHard T ℓ f := by
  intro hHard
  let P : PNP.LiuPass23LeakageResilientDerand.LeakageAttackerPair T ℓ T := {
    leak := fun _ _ _ => []
    att := fun x _ _ => f x
    coinLen := fun _ => 0
    coin_le := fun _ => Nat.zero_le _
    leak_short := fun _ _ _ => Nat.zero_le _
  }
  obtain ⟨n₀, hn₀⟩ := hHard P
  let x := List.replicate n₀ false
  refine hn₀ x (by simp [x]) ?_
  unfold PNP.LiuPass23LeakageResilientDerand.LeakageAttackSucceeds
  simp [P, wordsOfLen]

/-- **Refutation 2 (`liupass23_not_enum_complete`):** Cantor diagonalization refutes
`hEnumComplete` for EVERY enumeration `enumPair : Nat → LeakageAttackerPair T_leak ℓ T_att`,
rendering all six legacy `Liu–Pass '23` flagship theorems vacuous. -/
theorem liupass23_not_enum_complete (T_leak ℓ T_att : Nat → Nat)
    (enumPair : Nat →
      PNP.LiuPass23LeakageResilientDerand.LeakageAttackerPair T_leak ℓ T_att) :
    ¬ ∀ P : PNP.LiuPass23LeakageResilientDerand.LeakageAttackerPair T_leak ℓ T_att,
        ∃ idx : Nat, enumPair idx = P := by
  intro hSurj
  let Pdiag : PNP.LiuPass23LeakageResilientDerand.LeakageAttackerPair T_leak ℓ T_att := {
    leak := fun _ _ _ => []
    att := fun x _ _ => if (enumPair x.length).att x [] [] = [] then [true] else []
    coinLen := fun _ => 0
    coin_le := fun _ => Nat.zero_le _
    leak_short := fun _ _ _ => Nat.zero_le _
  }
  obtain ⟨idx, hidx⟩ := hSurj Pdiag
  let x := List.replicate idx false
  have h1 : (enumPair idx).att x [] [] = Pdiag.att x [] [] := by rw [hidx]
  dsimp only [Pdiag] at h1
  rw [List.length_replicate] at h1
  split_ifs at h1 with hnil
  · rw [hnil] at h1; cases h1
  · exact hnil h1

/-- **Refutation 3 (`liupass23_prbpp_subset_dtime_trivial`):** Legacy `PrBPPSubsetDTIMEClass C`
collapses to `True` for EVERY inhabited time-bound class `C` because `decider : Word → Bool` is
completely unclocked. -/
theorem liupass23_prbpp_subset_dtime_trivial (C : (Nat → Nat) → Prop) (hC : ∃ T, C T) :
    PNP.LiuPass23LeakageResilientDerand.PrBPPSubsetDTIMEClass C := by
  classical
  obtain ⟨T, hT⟩ := hC
  intro P _ _ _
  refine ⟨T, hT, fun x => decide (P.yes x), fun x => ⟨fun hy => by simp [hy], fun hn => ?_⟩⟩
  have hnot : ¬ P.yes x := fun hy => P.disjoint x ⟨hy, hn⟩
  simp [hnot]

/-! ## Section 5: Repaired Purely Countable Clocked `Liu–Pass '23` Framework -/

/-- **Repaired Clocked Multi-Output Function (`ClockedMultiOutputFn`):**
A physical `BinaryMachine.Program` computing `fn : Word → Word` (`|fn x| = |x|`) within `T |x|`
physical transitions via `evalTransducer`. -/
structure ClockedMultiOutputFn (T : Nat → Nat) where
  -- Underlying length-preserving word map.
  fn : Word → Word
  -- Length preservation `|fn x| = |x|`.
  out_len : ∀ x : Word, (fn x).length = x.length
  -- Physical `BinaryMachine.Program` computing `fn`.
  prog : PNP.BinaryMachine.Program
  -- Operational soundness within clock `T |x|`.
  spec : ∀ x : Word, evalTransducer prog x (T x.length) = some (fn x)

/-- **Purely Countable Clocked Leakage Attacker Pair (`ClockedLeakageAttackerPair`):**
Indexed strictly by `Nat × Nat` (`leakCode`, `attCode`) with ZERO function fields (avoiding the
uncountable `coinLen : Nat → Nat` trap so `Nat.unpair` discharges `hEnumComplete` unconditionally). -/
structure ClockedLeakageAttackerPair where
  -- Numeric code of the leakage `BinaryMachine.Program`.
  leakCode : Nat
  -- Numeric code of the recovery `BinaryMachine.Program`.
  attCode : Nat
  deriving DecidableEq, Repr

/-- Clocked leakage evaluation `evalClockedLeak T_leak ℓ P x z c`, passing all three inputs
`(x, z, c)` via `bmTuple3 x z c`, unwrapping `Option Word` with `.getD []`, and structurally
enforcing the `ℓ |x|` bit-length cap via `.take (ℓ x.length)`. -/
def evalClockedLeak (T_leak ℓ : Nat → Nat) (P : ClockedLeakageAttackerPair)
    (x z c : Word) : Word :=
  ((evalTransducer (PNP.BinaryMachine.decodeProgram P.leakCode)
      (bmTuple3 x z c) (T_leak x.length)).getD []).take (ℓ x.length)

/-- Structural length bound: `evalClockedLeak` always outputs at most `ℓ |x|` bits. -/
theorem evalClockedLeak_length_le (T_leak ℓ : Nat → Nat) (P : ClockedLeakageAttackerPair)
    (x z c : Word) : (evalClockedLeak T_leak ℓ P x z c).length ≤ ℓ x.length := by
  unfold evalClockedLeak
  exact List.length_take_le _ _

/-- Clocked recovery evaluation `evalClockedAtt T_att P x w c`, unwrapping `Option Word` via
`.getD []`. -/
def evalClockedAtt (T_att : Nat → Nat) (P : ClockedLeakageAttackerPair)
    (x w c : Word) : Word :=
  (evalTransducer (PNP.BinaryMachine.decodeProgram P.attCode)
    (bmTuple3 x w c) (T_att x.length)).getD []

/-- Canonical surjective enumeration of all `ClockedLeakageAttackerPair`s via `Nat.unpair`. -/
def enumClockedPair (idx : Nat) : ClockedLeakageAttackerPair :=
  let p := Nat.unpair idx
  ⟨p.1, p.2⟩

/-- **Unconditional Enumeration Completeness (`enumClockedPair_complete`):**
Discharges `Liu–Pass '23`'s `hEnumComplete` hypothesis unconditionally via `Nat.unpair_pair`! -/
theorem enumClockedPair_complete (P : ClockedLeakageAttackerPair) :
    ∃ idx : Nat, enumClockedPair idx = P :=
  ⟨Nat.pair P.leakCode P.attCode, by simp [enumClockedPair, Nat.unpair_pair]⟩

/-- Clocked leakage-attack success predicate at threshold `≥ 1/3` with fixed class-level coin
budget `coinBudget : Nat → Nat`. -/
def ClockedLeakageAttackSucceeds (T_leak ℓ T_att coinBudget : Nat → Nat)
    (P : ClockedLeakageAttackerPair) (f : Word → Word) (x : Word) : Prop :=
  let m := coinBudget x.length
  2 ^ m ≤ 3 * ((wordsOfLen m).filter (fun c =>
    decide (evalClockedAtt T_att P x (evalClockedLeak T_leak ℓ P x (f x) c) c = f x))).length

/-- **Repaired Almost-All-Input `(T, ℓ)`-Leakage-Resilient Hardness
(`ClockedAlmostAllLeakageHard`):** quantifies strictly over countable
`ClockedLeakageAttackerPair`s with class-level `coinBudget`. -/
def ClockedAlmostAllLeakageHard (T ℓ coinBudget : Nat → Nat) (f : Word → Word) : Prop :=
  ∀ P : ClockedLeakageAttackerPair,
    ∃ n₀ : Nat, ∀ x : Word, n₀ ≤ x.length →
      ¬ ClockedLeakageAttackSucceeds T ℓ T coinBudget P f x

/-- Purely countable clocked local leakage attacker pair (`Nat × Nat`, zero function fields). -/
structure ClockedLocalLeakageAttackerPair where
  -- Numeric code of the leakage `BinaryMachine.Program`.
  leakCode : Nat
  -- Numeric code of the local bit-recovery `BinaryMachine.Program`.
  attBitCode : Nat
  deriving DecidableEq, Repr

/-- Clocked local bit-recovery evaluation reading strictly the `t_local |x|`-bit prefix of `x`
(enforcing locality structurally without extra proof fields). -/
def evalClockedLocalAttBit (t_local : Nat → Nat) (P : ClockedLocalLeakageAttackerPair)
    (x w : Word) (i : Nat) (c : Word) : Bool :=
  (bmEvaluate (PNP.BinaryMachine.decodeProgram P.attBitCode)
    (bmTuple4 (x.take (t_local x.length)) w (encodeNatB i) c) (t_local x.length)).getD false

/-- Clocked local leakage-attack success predicate at threshold `≥ 1/3`. -/
def ClockedLocalLeakageAttackSucceeds (T_leak ℓ t_local coinBudget : Nat → Nat)
    (P : ClockedLocalLeakageAttackerPair) (f : Word → Word) (x : Word) : Prop :=
  let m := coinBudget x.length
  2 ^ m ≤ 3 * ((wordsOfLen m).filter (fun c =>
    (List.range x.length).all (fun i =>
      evalClockedLocalAttBit t_local P x
        (evalClockedLeak T_leak ℓ ⟨P.leakCode, 0⟩ x (f x) c) i c == (f x).getD i false))).length

/-- **Repaired Almost-All-Input `(T, ℓ, t)`-Leakage-Resilient Local Hardness:**
quantifies strictly over countable `ClockedLocalLeakageAttackerPair`s. -/
def ClockedAlmostAllLeakageLocalHard (T ℓ t_local coinBudget : Nat → Nat)
    (f : Word → Word) : Prop :=
  ∀ P : ClockedLocalLeakageAttackerPair,
    ∃ n₀ : Nat, ∀ x : Word, n₀ ≤ x.length →
      ¬ ClockedLocalLeakageAttackSucceeds T ℓ t_local coinBudget P f x

/-- **Repaired Clocked `PromiseBPP` Verifier (`ClockedBM_PromiseBPPVerifier`):**
Replaces the unclocked `ver : Word → Word → Bool` with a physical `BinaryMachine.Program`
evaluated via `bmEvaluate` within `(cV + 1) * (|x| + 2) ^ kV` steps. -/
structure ClockedBM_PromiseBPPVerifier
    (P : PNP.ChenTell21TargetedHSGBootstrapCore.PromiseProblem) (cV kV : Nat) where
  -- Concrete `BinaryMachine` verifier program reading `bmTuple2 x r`.
  prog : PNP.BinaryMachine.Program
  -- Randomness bit-length bound.
  randLen : Nat → Nat
  -- Polynomial bound on `randLen`.
  rand_le : ∀ n : Nat, randLen n ≤ (cV + 1) * (n + 2) ^ kV
  -- Completeness (`≥ 2/3` acceptance on YES instances).
  yes_dense : ∀ x : Word, P.yes x →
    2 * 2 ^ randLen x.length ≤
      3 * ((wordsOfLen (randLen x.length)).filter (fun r =>
        bmEvaluate prog (bmTuple2 x r) ((cV + 1) * (x.length + 2) ^ kV) == some true)).length
  -- Soundness (`≤ 1/3` acceptance on NO instances).
  no_sparse : ∀ x : Word, P.no x →
    3 * ((wordsOfLen (randLen x.length)).filter (fun r =>
        bmEvaluate prog (bmTuple2 x r) ((cV + 1) * (x.length + 2) ^ kV) == some true)).length ≤
      2 ^ randLen x.length

/-- **Repaired Clocked `prBPP ⊆ prDTIME[C]` (`ClockedPrBPPSubsetDTIMEClass`):**
Every `ClockedBM_PromiseBPPVerifier` is decided by a physical `BinaryMachine.Program` clocked
by some `T` with `C T`. -/
def ClockedPrBPPSubsetDTIMEClass (C : (Nat → Nat) → Prop) : Prop :=
  ∀ {P : PNP.ChenTell21TargetedHSGBootstrapCore.PromiseProblem} {cV kV : Nat}
    (_V : ClockedBM_PromiseBPPVerifier P cV kV),
    ∃ (T : Nat → Nat) (_ : C T) (decProg : PNP.BinaryMachine.Program),
      ∀ x : Word,
        (P.yes x → bmEvaluate decProg x (T x.length) = some true) ∧
        (P.no x → bmEvaluate decProg x (T x.length) = some false)

/-! ### Section 5.1: Unconditional Non-Vacuity & Anti-Collapse for Clocked `Liu–Pass '23` -/

private theorem wordsOfLen_nodup_local : ∀ n : Nat, (wordsOfLen n).Nodup := by
  intro n
  induction n with
  | zero => simp [wordsOfLen]
  | succ n ih =>
    dsimp only [wordsOfLen]
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · exact ih.map (fun a b h => (List.cons.inj h).2)
    · exact ih.map (fun a b h => (List.cons.inj h).2)
    · intro w₁ hw₁ w₂ hw₂ heq
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hw₁
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hw₂
      cases heq

private theorem list_sum_map_filter_swap {α β : Type} (xs : List α) (ys : List β)
    (p : α → β → Bool) :
    (xs.map (fun x => (ys.filter (fun y => p x y)).length)).sum =
    (ys.map (fun y => (xs.filter (fun x => p x y)).length)).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction ys with
    | nil => rfl
    | cons _ _ ih =>
      rw [List.map_cons, List.sum_cons, List.filter_nil, List.length_nil, ← ih]; rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction ys with
    | nil => simp
    | cons y ys ihy =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.filter_cons,
        List.filter_cons]
      cases h : p x y
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte, List.length_cons]; omega

private theorem length_mul_le_sum_local {α : Type} (xs : List α) (f : α → Nat) (L : Nat)
    (hL : ∀ x ∈ xs, L ≤ f x) : xs.length * L ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hx := hL x (by simp)
    have hrest := ih (fun y hy => hL y (by simp [hy]))
    have hmul : (xs.length + 1) * L = xs.length * L + L := by ring
    omega

private theorem sum_filter_le_sum_local {α : Type} (xs : List α) (p : α → Bool) (f : α → Nat) :
    ((xs.filter p).map f).sum ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases p x <;> simp <;> omega

/-- **Randomized-Leakage Double-Counting Bound (`clocked_leakage_counting_bound`):**
Even when the leakage map `leak : Word → Word → Word` depends on the random coins `c`, for any
`ℓ`-bit leakage map and decoder `att`, strictly fewer than `6 * 2 ^ (ℓ + 1)` strings
`r ∈ {0,1}^n` satisfy `Pr_c[att (leak r c) c = r] ≥ 1/6` (and hence also for `≥ 1/3`). -/
theorem clocked_leakage_counting_bound (n ℓ coinM : Nat)
    (leak : Word → Word → Word) (att : Word → Word → Word)
    (hLeakLen : ∀ r ∈ wordsOfLen n, ∀ c ∈ wordsOfLen coinM, (leak r c).length ≤ ℓ) :
    let bad := (wordsOfLen n).filter (fun r =>
      decide (2 ^ coinM ≤ 6 * ((wordsOfLen coinM).filter (fun c =>
        decide (att (leak r c) c = r))).length))
    bad.length < 6 * 2 ^ (ℓ + 1) := by
  intro bad
  -- For each fixed coin `c`, `r ↦ leak r c` is injective on `{r | att (leak r c) c = r}`, so
  -- at most `(wordsUpTo ℓ).length` strings `r` are recovered on coin `c`.
  have hPerC : ∀ c ∈ wordsOfLen coinM,
      ((wordsOfLen n).filter (fun r => decide (att (leak r c) c = r))).length ≤
        (PNP.LiuPass23LeakageResilientDerand.wordsUpTo ℓ).length := by
    intro c hc
    let goodC := (wordsOfLen n).filter (fun r => decide (att (leak r c) c = r))
    have hnd : goodC.Nodup := (wordsOfLen_nodup_local n).filter _
    have hinj : ∀ r₁ ∈ goodC, ∀ r₂ ∈ goodC, leak r₁ c = leak r₂ c → r₁ = r₂ := by
      intro r₁ h1 r₂ h2 hlk
      have e1 : att (leak r₁ c) c = r₁ := of_decide_eq_true (List.mem_filter.mp h1).2
      have e2 : att (leak r₂ c) c = r₂ := of_decide_eq_true (List.mem_filter.mp h2).2
      rw [← e1, ← e2, hlk]
    have hmap_nd : (goodC.map (fun r => leak r c)).Nodup := by
      refine List.nodup_map_iff_inj_on hnd |>.mpr ?_
      intro a ha b hb hab
      exact hinj a ha b hb hab
    have hsub : ∀ w ∈ goodC.map (fun r => leak r c),
        w ∈ PNP.LiuPass23LeakageResilientDerand.wordsUpTo ℓ := by
      intro w hw
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw
      exact PNP.LiuPass23LeakageResilientDerand.mem_wordsUpTo_of_length_le
        (hLeakLen r (List.mem_filter.mp hr).1 c hc)
    have hle := PNP.HardnessVsRandomnessNW.nodup_length_le_of_subset hmap_nd hsub
    simpa [List.length_map] using hle
  -- Double counting over `(r, c) ∈ {0,1}^n × {0,1}^{coinM}`:
  have hSumSwap :
      ((wordsOfLen n).map (fun r =>
        ((wordsOfLen coinM).filter (fun c => decide (att (leak r c) c = r))).length)).sum =
      ((wordsOfLen coinM).map (fun c =>
        ((wordsOfLen n).filter (fun r => decide (att (leak r c) c = r))).length)).sum :=
    list_sum_map_filter_swap (wordsOfLen n) (wordsOfLen coinM)
      (fun r c => decide (att (leak r c) c = r))
  have hTotal :
      ((wordsOfLen n).map (fun r =>
        ((wordsOfLen coinM).filter (fun c => decide (att (leak r c) c = r))).length)).sum ≤
      2 ^ coinM * (PNP.LiuPass23LeakageResilientDerand.wordsUpTo ℓ).length := by
    rw [hSumSwap]
    have hSumLe : ∀ (cs : List Word),
        (∀ c ∈ cs,
          ((wordsOfLen n).filter (fun r => decide (att (leak r c) c = r))).length ≤
            (PNP.LiuPass23LeakageResilientDerand.wordsUpTo ℓ).length) →
        (cs.map (fun c =>
          ((wordsOfLen n).filter (fun r => decide (att (leak r c) c = r))).length)).sum ≤
          cs.length * (PNP.LiuPass23LeakageResilientDerand.wordsUpTo ℓ).length := by
      intro cs
      induction cs with
      | nil => intro _; simp
      | cons c cs ih =>
        intro hcs
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hc0 := hcs c (by simp)
        have hrest := ih (fun c' hc' => hcs c' (by simp [hc']))
        have hmul : (cs.length + 1) * (PNP.LiuPass23LeakageResilientDerand.wordsUpTo ℓ).length =
            cs.length * (PNP.LiuPass23LeakageResilientDerand.wordsUpTo ℓ).length +
            (PNP.LiuPass23LeakageResilientDerand.wordsUpTo ℓ).length := by ring
        omega
    have h := hSumLe (wordsOfLen coinM) hPerC
    rwa [wordsOfLen_length] at h
  have hBadSum :
      bad.length * 2 ^ coinM ≤
      6 * ((bad.map (fun r =>
        ((wordsOfLen coinM).filter (fun c => decide (att (leak r c) c = r))).length)).sum) := by
    have h1 := length_mul_le_sum_local bad
      (fun r => 6 * ((wordsOfLen coinM).filter (fun c => decide (att (leak r c) c = r))).length)
      (2 ^ coinM) (fun r hr => of_decide_eq_true (List.mem_filter.mp hr).2)
    have hmul : ∀ xs : List Word,
        (xs.map (fun r => 6 * ((wordsOfLen coinM).filter (fun c =>
          decide (att (leak r c) c = r))).length)).sum =
        6 * (xs.map (fun r => ((wordsOfLen coinM).filter (fun c =>
          decide (att (leak r c) c = r))).length)).sum := by
      intro xs; induction xs with
      | nil => simp
      | cons a as ih => simp [ih, Nat.mul_add]
    rwa [hmul] at h1
  have hBadSub := sum_filter_le_sum_local (wordsOfLen n)
    (fun r => decide (2 ^ coinM ≤ 6 * ((wordsOfLen coinM).filter (fun c =>
      decide (att (leak r c) c = r))).length))
    (fun r => ((wordsOfLen coinM).filter (fun c => decide (att (leak r c) c = r))).length)
  have hChain : bad.length * 2 ^ coinM ≤
      (6 * (PNP.LiuPass23LeakageResilientDerand.wordsUpTo ℓ).length) * 2 ^ coinM := by
    calc bad.length * 2 ^ coinM
        ≤ 6 * ((bad.map _).sum) := hBadSum
      _ ≤ 6 * ((wordsOfLen n).map _).sum := Nat.mul_le_mul_left 6 hBadSub
      _ ≤ 6 * (2 ^ coinM * (PNP.LiuPass23LeakageResilientDerand.wordsUpTo ℓ).length) :=
            Nat.mul_le_mul_left 6 hTotal
      _ = (6 * (PNP.LiuPass23LeakageResilientDerand.wordsUpTo ℓ).length) * 2 ^ coinM := by ring
  have hle6 : bad.length ≤ 6 * (PNP.LiuPass23LeakageResilientDerand.wordsUpTo ℓ).length :=
    Nat.le_of_mul_le_mul_right hChain (Nat.two_pow_pos coinM)
  have hlt := PNP.LiuPass23LeakageResilientDerand.wordsUpTo_length_lt ℓ
  omega

/-- **Unconditional Constructive Near-Full Leakage-Resilient Hard Function
(`explicitNearFullHardFn`):** on input `x` of length `n`, selects the first string
`r ∈ wordsOfLen n` defeating ALL `n ^ 2` clocked attacker pairs `{enumClockedPair 0, ...,
enumClockedPair (n^2 - 1)}` at leakage bound `n - 3 * Nat.clog 2 n` (defaulting to
`List.replicate n false` for `n < 36`). -/
def explicitNearFullHardFn (T coinBudget : Nat → Nat) (x : Word) : Word :=
  let n := x.length
  let ℓ := fun k => k - 3 * Nat.clog 2 k
  let m := coinBudget n
  match (wordsOfLen n).find? (fun r =>
      (List.range (n ^ 2)).all (fun idx =>
        let P := enumClockedPair idx
        decide (6 * ((wordsOfLen m).filter (fun c =>
          decide (evalClockedAtt T P x (evalClockedLeak T ℓ P x r c) c = r))).length <
          2 ^ m))) with
  | some r => r
  | none => List.replicate n false

/-- **Unconditional Non-Vacuity of `ClockedAlmostAllLeakageHard`
(`clocked_almost_all_leakage_hard_inhabited`):** For EVERY `(T, coinBudget)`,
`explicitNearFullHardFn T coinBudget` is length-preserving AND unconditionally satisfies
`ClockedAlmostAllLeakageHard T (fun n => n - 3 * Nat.clog 2 n) coinBudget` (zero hypotheses!). -/
theorem clocked_almost_all_leakage_hard_inhabited (T coinBudget : Nat → Nat) :
    (∀ x : Word, (explicitNearFullHardFn T coinBudget x).length = x.length) ∧
    ClockedAlmostAllLeakageHard T (fun n => n - 3 * Nat.clog 2 n) coinBudget
      (explicitNearFullHardFn T coinBudget) := by
  let ℓ := fun k => k - 3 * Nat.clog 2 k
  have hlen : ∀ x : Word, (explicitNearFullHardFn T coinBudget x).length = x.length := by
    intro x
    unfold explicitNearFullHardFn
    dsimp only
    cases hfind : (wordsOfLen x.length).find? _ with
    | none => simp
    | some r => exact (mem_wordsOfLen_iff x.length r).mp (List.mem_of_find?_eq_some hfind)
  refine ⟨hlen, fun P => ?_⟩
  obtain ⟨idx, hidx⟩ := enumClockedPair_complete P
  refine ⟨max 36 (idx + 2), fun x hx hsuc => ?_⟩
  set n := x.length
  have hn36 : 36 ≤ n := le_trans (le_max_left _ _) hx
  have hidx_lt : idx < n ^ 2 := by
    have : idx + 2 ≤ n := le_trans (le_max_right _ _) hx
    nlinarith
  -- Show `(wordsOfLen n).find? ...` MUST succeed for `n ≥ 36` by union bound + `leak_threshold_36`.
  let m := coinBudget n
  let badAt (j : Nat) : List Word :=
    (wordsOfLen n).filter (fun r =>
      decide (2 ^ m ≤ 6 * ((wordsOfLen m).filter (fun c =>
        decide (evalClockedAtt T (enumClockedPair j) x
          (evalClockedLeak T ℓ (enumClockedPair j) x r c) c = r))).length))
  have hBadCard : ∀ j : Nat, (badAt j).length < 6 * 2 ^ (ℓ n + 1) := fun j =>
    clocked_leakage_counting_bound n (ℓ n) m
      (fun r c => evalClockedLeak T ℓ (enumClockedPair j) x r c)
      (fun w c => evalClockedAtt T (enumClockedPair j) x w c)
      (fun r _ c _ => evalClockedLeak_length_le T ℓ (enumClockedPair j) x r c)
  let allBad := (List.range (n ^ 2)).flatMap badAt
  have hAllBadLen : allBad.length ≤ n ^ 2 * (6 * 2 ^ (ℓ n + 1)) := by
    have hfl : ∀ (js : List Nat),
        (js.flatMap badAt).length ≤ js.length * (6 * 2 ^ (ℓ n + 1)) := by
      intro js
      induction js with
      | nil => simp
      | cons j rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have hj := hBadCard j
        have hmul : (rest.length + 1) * (6 * 2 ^ (ℓ n + 1)) =
            rest.length * (6 * 2 ^ (ℓ n + 1)) + 6 * 2 ^ (ℓ n + 1) := by ring
        omega
    simpa [allBad] using hfl (List.range (n ^ 2))
  have hThr := (PNP.LiuPass23LeakageResilientDerand.liupass23_leak_threshold_36 n hn36).2
  have hStrict : allBad.length < (wordsOfLen n).length := by
    rw [wordsOfLen_length]
    have h1 : 3 * allBad.length ≤ 3 * (12 * n ^ 2 * 2 ^ (n - 3 * Nat.clog 2 n + 1)) := by
      have h1a : n ^ 2 * (6 * 2 ^ (ℓ n + 1)) ≤ 12 * n ^ 2 * 2 ^ (ℓ n + 1) := by nlinarith
      dsimp only [ℓ] at h1a
      have hAllBadLen' : allBad.length ≤ n ^ 2 * (6 * 2 ^ (n - 3 * Nat.clog 2 n + 1)) := by
        simpa only [ℓ] using hAllBadLen
      omega
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    omega
  have hExistsGood : ∃ r ∈ wordsOfLen n, r ∉ allBad := by
    by_contra hAllIn
    push Not at hAllIn
    have hle := PNP.HardnessVsRandomnessNW.nodup_length_le_of_subset
      (wordsOfLen_nodup_local n) hAllIn
    omega
  obtain ⟨rGood, hrGood_mem, hrGood_not⟩ := hExistsGood
  have hrGood_ok : (List.range (n ^ 2)).all (fun j =>
      decide (6 * ((wordsOfLen m).filter (fun c =>
        decide (evalClockedAtt T (enumClockedPair j) x
          (evalClockedLeak T ℓ (enumClockedPair j) x rGood c) c = rGood))).length < 2 ^ m)) =
      true := by
    rw [List.all_eq_true]
    intro j hj
    rw [decide_eq_true_eq]
    by_contra hge
    apply hrGood_not
    refine List.mem_flatMap.mpr ⟨j, hj, ?_⟩
    exact List.mem_filter.mpr ⟨hrGood_mem, decide_eq_true (by omega)⟩
  cases hfind : (wordsOfLen n).find? (fun r =>
      (List.range (n ^ 2)).all (fun j =>
        decide (6 * ((wordsOfLen m).filter (fun c =>
          decide (evalClockedAtt T (enumClockedPair j) x
            (evalClockedLeak T ℓ (enumClockedPair j) x r c) c = r))).length < 2 ^ m))) with
  | none =>
    have hfalse := List.find?_eq_none.mp hfind rGood hrGood_mem
    rw [hrGood_ok] at hfalse
    exact hfalse rfl
  | some rStar =>
    have hfEq : explicitNearFullHardFn T coinBudget x = rStar := by
      unfold explicitNearFullHardFn
      dsimp only
      change (match (wordsOfLen n).find? _ with | some r => r | none => _) = rStar
      rw [hfind]
    have hsome := List.find?_some hfind
    have hok := List.all_eq_true.mp hsome idx (List.mem_range.mpr hidx_lt)
    have hlt := of_decide_eq_true hok
    rw [hidx] at hlt
    dsimp only [m, n, ℓ] at hlt
    unfold ClockedLeakageAttackSucceeds at hsuc
    rw [hfEq] at hsuc
    dsimp only at hsuc
    omega

/-- **Anti-Collapse for `ClockedAlmostAllLeakageHard`:** An explicit clocked `BinaryMachine.Program`
extracting `x` from `bmTuple3 x w c` breaks the identity function `f x = x` at every leakage
bound `ℓ` (even `ℓ = 0`!) whenever `T` covers polynomial projection time. -/
theorem clocked_almost_all_leakage_hard_anti_collapse :
    ∃ (c₀ k₀ : Nat), ∀ (T ℓ coinBudget : Nat → Nat),
      (∀ n : Nat, c₀ * (2 * n + 2 * ℓ n + coinBudget n + 4) ^ k₀ ≤ T n) →
      ¬ ClockedAlmostAllLeakageHard T ℓ coinBudget (fun x => x) := by
  obtain ⟨wFst⟩ := bmPolyTimeFn_fst
  refine ⟨wFst.coeff, wFst.deg, fun T ℓ coinBudget hT hHard => ?_⟩
  let P : ClockedLeakageAttackerPair := ⟨0, Encodable.encode wFst.prog⟩
  obtain ⟨n₀, hn₀⟩ := hHard P
  let x := List.replicate n₀ false
  refine hn₀ x (by simp [x]) ?_
  unfold ClockedLeakageAttackSucceeds
  dsimp only
  have hall : ∀ c ∈ wordsOfLen (coinBudget x.length),
      evalClockedAtt T P x (evalClockedLeak T ℓ P x x c) c = x := by
    intro c hc
    have hcl : c.length = coinBudget x.length := (mem_wordsOfLen_iff _ _).mp hc
    have hll : (evalClockedLeak T ℓ P x x c).length ≤ ℓ x.length :=
      evalClockedLeak_length_le T ℓ P x x c
    have hspec := wFst.spec (bmTuple3 x (evalClockedLeak T ℓ P x x c) c)
    have hlen_pkt : (bmTuple3 x (evalClockedLeak T ℓ P x x c) c).length + 1 ≤
        2 * x.length + 2 * ℓ x.length + coinBudget x.length + 4 := by
      simp only [PNP.ClockedAlternationCore.bmTuple3_length]
      omega
    have hfuel : wFst.coeff * ((bmTuple3 x (evalClockedLeak T ℓ P x x c) c).length + 1) ^ wFst.deg ≤
        T x.length :=
      le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen_pkt _)) (hT x.length)
    have hev := evalTransducer_mono_fuel hfuel hspec
    unfold evalClockedAtt
    dsimp only [P]
    rw [PNP.BinaryMachine.decodeProgram_encode, hev, Option.getD_some]
    exact fstWord_pairWord x _
  have hfilt : (wordsOfLen (coinBudget x.length)).filter (fun c =>
      decide (evalClockedAtt T P x (evalClockedLeak T ℓ P x x c) c = x)) =
      wordsOfLen (coinBudget x.length) := by
    rw [List.filter_eq_self]
    intro c hc
    exact decide_eq_true (hall c hc)
  rw [hfilt, wordsOfLen_length]
  omega

/-- **1-Step Anti-Collapse for `ClockedPrBPPSubsetDTIMEClass`:** Unlike the legacy class which
collapsed to `True` even at `T = 0`, no `BinaryMachine.Program` running in `≤ 1` step can decide
all `ClockedBM_PromiseBPPVerifier` problems (witnessed by `3 ≤ |x|`). -/
theorem clocked_prbpp_subset_dtime_one_step_false :
    ¬ ClockedPrBPPSubsetDTIMEClass (fun T => ∀ n, T n ≤ 1) := by
  intro hDerand
  let L3 : Word → Bool := fun x => decide (3 ≤ x.length)
  let P3 : PNP.ChenTell21TargetedHSGBootstrapCore.PromiseProblem := {
    yes := fun x => L3 x = true
    no := fun x => L3 x = false
    disjoint := fun x ⟨hy, hn⟩ => by rw [hy] at hn; cases hn
  }
  -- Build a clocked `CorePolyTimeFn` verifier for `L3 (fstWord z)`:
  -- `3 ≤ |x| ↔ ¬ (x.tail.tail.isEmpty)`!
  have hCore : CorePolyTimeFn (fun z => [!(fstWord z).tail.tail.isEmpty]) :=
    core_notW (core_isNil_of (core_tailW_of (core_tailW_of core_fst)))
  obtain ⟨wV⟩ := (corePolyTimeFn_iff_bmPolyTimeFn _).mp hCore
  have hTail3 : ∀ x : Word, (!(x.tail.tail.isEmpty)) = L3 x := by
    intro x
    rcases x with _ | ⟨a, _ | ⟨b, _ | ⟨c, xs⟩⟩⟩ <;> rfl
  let cV := wV.coeff * 2 ^ wV.deg + 2
  let kV := wV.deg + 1
  have hFuel : ∀ x : Word,
      wV.coeff * ((bmTuple2 x []).length + 1) ^ wV.deg ≤ (cV + 1) * (x.length + 2) ^ kV := by
    intro x
    have hlen : (bmTuple2 x []).length + 1 ≤ 2 * (x.length + 2) := by
      simp [PNP.ClockedAlternationCore.bmTuple2_length]; omega
    have hpow : ((bmTuple2 x []).length + 1) ^ wV.deg ≤ 2 ^ wV.deg * (x.length + 2) ^ wV.deg := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hlen wV.deg
    have hpow2 : (x.length + 2) ^ wV.deg ≤ (x.length + 2) ^ kV :=
      Nat.pow_le_pow_right (by omega) (by dsimp [kV]; omega)
    calc wV.coeff * ((bmTuple2 x []).length + 1) ^ wV.deg
        ≤ wV.coeff * (2 ^ wV.deg * (x.length + 2) ^ wV.deg) := Nat.mul_le_mul_left _ hpow
      _ = (wV.coeff * 2 ^ wV.deg) * (x.length + 2) ^ wV.deg := by ring
      _ ≤ (cV + 1) * (x.length + 2) ^ kV := Nat.mul_le_mul (by dsimp [cV]; omega) hpow2
  let V3 : ClockedBM_PromiseBPPVerifier P3 cV kV := {
    prog := wV.prog
    randLen := fun _ => 0
    rand_le := fun _ => Nat.zero_le _
    yes_dense := fun x hx => by
      have hev := evalTransducer_mono_fuel (hFuel x) (wV.spec (bmTuple2 x []))
      have hfst : fstWord (bmTuple2 x []) = x := fstWord_pairWord x []
      rw [hfst, hTail3, hx] at hev
      have hbm := bmEvaluate_of_evalTransducer_cons hev
      simp [wordsOfLen, hbm]
    no_sparse := fun x hx => by
      have hev := evalTransducer_mono_fuel (hFuel x) (wV.spec (bmTuple2 x []))
      have hfst : fstWord (bmTuple2 x []) = x := fstWord_pairWord x []
      rw [hfst, hTail3, hx] at hev
      have hbm := bmEvaluate_of_evalTransducer_cons hev
      simp [wordsOfLen, hbm]
  }
  obtain ⟨T, hT1, decProg, hDec⟩ := hDerand V3
  have h2 := (hDec [false, false]).2 (by decide)
  have h3 := (hDec [false, false, false]).1 (by decide)
  have h2_1 := bmEvaluate_mono_fuel (hT1 2) h2
  have h3_1 := bmEvaluate_mono_fuel (hT1 3) h3
  have hind := one_step_bmEvaluate_indep decProg [] [false]
  rw [h2_1, h3_1] at hind
  cases hind

/-- **Countable Polynomial-Time Diagonal Anti-Collapse (`clocked_polyTime_dtime_diag`):**
Explicit diagonal language `L_diag : Word → Bool` that NO polynomial-time clocked
`BinaryMachine.Program` decides, witnessing non-triviality of `PolyTimeClass`. -/
theorem clocked_polyTime_dtime_diag :
    ∃ L : Word → Bool,
      ¬ ∃ (T : Nat → Nat) (_ : PNP.LiuPass23LeakageResilientDerand.PolyTimeClass T)
          (prog : PNP.BinaryMachine.Program),
        ∀ x : Word, bmEvaluate prog x (T x.length) = some (L x) := by
  let L : Word → Bool := fun x =>
    let p1 := Nat.unpair x.length
    let code := p1.1
    let p2 := Nat.unpair p1.2
    let c := p2.1
    let k := p2.2
    match bmEvaluate (PNP.BinaryMachine.decodeProgram code) x ((c + 1) * (x.length + 2) ^ k) with
    | some true => false
    | _ => true
  refine ⟨L, fun ⟨T, ⟨c, k, hT⟩, prog, hDec⟩ => ?_⟩
  let n := Nat.pair (Encodable.encode prog) (Nat.pair c k)
  let x := List.replicate n false
  have hxlen : x.length = n := List.length_replicate
  have hevT := hDec x
  have hevP := bmEvaluate_mono_fuel (hT x.length) hevT
  have hLx : L x = (match bmEvaluate prog x ((c + 1) * (x.length + 2) ^ k) with
      | some true => false
      | _ => true) := by
    dsimp only [L]
    rw [hxlen]
    simp [n, Nat.unpair_pair, PNP.BinaryMachine.decodeProgram_encode]
  rw [hevP] at hLx
  cases h : L x <;> simp [h] at hLx

/-! ### Section 5.2: Re-Anchored Flagship `Liu–Pass '23` Theorems (Zero `hEnumComplete` Hypotheses) -/

/-- Clocked negative promise set `ClockedLeakageSearchNO` parameterized over the unconditional
countable enumeration `enumClockedPair`. -/
def ClockedLeakageSearchNO (d : Nat) (coinBudget : Nat → Nat) (x r : Word) : Prop :=
  x.length ≠ r.length ∨
  ∃ idx : Nat, idx < x.length ^ 2 ∧
    let P := enumClockedPair idx
    let m := coinBudget x.length
    2 ^ m ≤ 3 * ((wordsOfLen m).filter (fun c_coin =>
      decide (evalClockedAtt (fun n => (n + 2) ^ d) P x
        (evalClockedLeak (fun n => (n + 2) ^ d) (fun n => n - 3 * Nat.clog 2 n) P x r c_coin)
        c_coin = r))).length

/-- Clocked deterministic search-to-decision witness outputting a `ClockedMultiOutputFn` outside
`ClockedLeakageSearchNO` (zero external enumeration parameters!). -/
structure ClockedSearchToDecisionWitness (t : Nat → Nat) (d : Nat) (coinBudget : Nat → Nat) where
  -- Polynomial padding exponent `p`.
  pExp : Nat
  -- Outer exponent `q`.
  qExp : Nat
  -- Clocked deterministic multi-output function running in `t((n + 2)^p)^q`.
  fOut : ClockedMultiOutputFn (fun n => (t ((n + 2) ^ pExp)) ^ qExp)
  -- Soundness: `fOut.fn x` never falls into `ClockedLeakageSearchNO`.
  not_in_no : ∀ x : Word, ¬ ClockedLeakageSearchNO d coinBudget x (fOut.fn x)

/-- **Re-Anchored `Liu–Pass '23` Theorem 3.8
(`clocked_liupass23_derand_implies_near_full_leakage_hard`):**
`hEnumComplete` is **DISCHARGED UNCONDITIONALLY** via `enumClockedPair_complete`! -/
theorem clocked_liupass23_derand_implies_near_full_leakage_hard
    (t : Nat → Nat) (d : Nat) (coinBudget : Nat → Nat)
    (W : ClockedSearchToDecisionWitness t d coinBudget) :
    ClockedAlmostAllLeakageHard (fun n => (n + 2) ^ d)
      (fun n => n - 3 * Nat.clog 2 n) coinBudget W.fOut.fn := by
  intro P
  obtain ⟨idx, hidx⟩ := enumClockedPair_complete P
  refine ⟨idx + 2, fun x hx hsuc => ?_⟩
  have hlt : idx < x.length ^ 2 := by
    have : idx + 2 ≤ x.length := hx
    nlinarith
  unfold ClockedLeakageAttackSucceeds at hsuc
  exact W.not_in_no x (Or.inr ⟨idx, hlt, by simpa only [hidx] using hsuc⟩)

/-- Re-anchored Goldreich search-to-decision interface inside a nice time class `C`. -/
def ClockedGol11aSearchToDecision (C : (Nat → Nat) → Prop) (coinBudget : Nat → Nat) : Prop :=
  ClockedPrBPPSubsetDTIMEClass C →
  ∀ d : Nat, ∃ (t : Nat → Nat), C t ∧ Nonempty (ClockedSearchToDecisionWitness t d coinBudget)

/-- Re-anchored `STV + NW` local reconstruction interface mapping clocked local leakage hardness
to clocked `prBPP` derandomization inside `C`. -/
def ClockedSTVNWLocalDerand (C : (Nat → Nat) → Prop) (c rSub : Nat)
    (coinBudget : Nat → Nat) : Prop :=
  ∀ {T : Nat → Nat}, C T → ∀ (f : ClockedMultiOutputFn T),
    (∀ cD : Nat, ClockedAlmostAllLeakageLocalHard
      (fun n => (n + 2) ^ c)
      (fun n => PNP.LiuPass23LeakageResilientDerand.iterSqrt (rSub + 1) n)
      (fun n => cD * PNP.LiuPass23LeakageResilientDerand.iterSqrt (rSub + 1) n)
      coinBudget f.fn) →
    ClockedPrBPPSubsetDTIMEClass C

/-- Re-anchored reduction from near-full `(n^d, n - 3 log n)` clocked leakage hardness
(for `c ≤ d`, `1 ≤ d`) to sublinear `(n^c, iterSqrt (rSub + 1) n)` clocked local leakage
hardness. -/
def ClockedNearFullToLocalReduction (c rSub : Nat) (coinBudget : Nat → Nat) : Prop :=
  ∀ {d : Nat}, c ≤ d → 1 ≤ d → ∀ (f : Word → Word), (∀ x, (f x).length = x.length) →
    ClockedAlmostAllLeakageHard
      (fun n => (n + 2) ^ d) (fun n => n - 3 * Nat.clog 2 n) coinBudget f →
    ∀ cD : Nat, ClockedAlmostAllLeakageLocalHard
      (fun n => (n + 2) ^ c)
      (fun n => PNP.LiuPass23LeakageResilientDerand.iterSqrt (rSub + 1) n)
      (fun n => cD * PNP.LiuPass23LeakageResilientDerand.iterSqrt (rSub + 1) n)
      coinBudget f

/-- **Re-Anchored `Liu–Pass '23` Theorem 3.1 (`clocked_liupass23_char_equiv`):**
3-way equivalence between `ClockedPrBPPSubsetDTIMEClass C`, clocked `(n^c, n^ε)` local leakage
hardness, and clocked `(n^d, n - 3 log n)` near-full leakage hardness — with **ZERO**
`hEnum` hypothesis! -/
theorem clocked_liupass23_char_equiv
    {C : (Nat → Nat) → Prop}
    (hNice : PNP.LiuPass23LeakageResilientDerand.NiceTimeClass C)
    (c rSub : Nat) (coinBudget : Nat → Nat)
    (hGol11 : ClockedGol11aSearchToDecision C coinBudget)
    (hNearToLoc : ClockedNearFullToLocalReduction c rSub coinBudget)
    (hSTV : ClockedSTVNWLocalDerand C c rSub coinBudget) :
    (ClockedPrBPPSubsetDTIMEClass C ↔
      (∃ (T : Nat → Nat) (_ : C T) (f : ClockedMultiOutputFn T),
        ∀ cD : Nat, ClockedAlmostAllLeakageLocalHard
          (fun n => (n + 2) ^ c)
          (fun n => PNP.LiuPass23LeakageResilientDerand.iterSqrt (rSub + 1) n)
          (fun n => cD * PNP.LiuPass23LeakageResilientDerand.iterSqrt (rSub + 1) n)
          coinBudget f.fn)) ∧
    ((∃ (T : Nat → Nat) (_ : C T) (f : ClockedMultiOutputFn T),
        ∀ cD : Nat, ClockedAlmostAllLeakageLocalHard
          (fun n => (n + 2) ^ c)
          (fun n => PNP.LiuPass23LeakageResilientDerand.iterSqrt (rSub + 1) n)
          (fun n => cD * PNP.LiuPass23LeakageResilientDerand.iterSqrt (rSub + 1) n)
          coinBudget f.fn) ↔
      (∀ d : Nat, 1 ≤ d → ∃ (T : Nat → Nat) (_ : C T) (f : ClockedMultiOutputFn T),
        ClockedAlmostAllLeakageHard (fun n => (n + 2) ^ d)
          (fun n => n - 3 * Nat.clog 2 n) coinBudget f.fn)) := by
  have h13 : ClockedPrBPPSubsetDTIMEClass C →
      ∀ d : Nat, 1 ≤ d → ∃ (T : Nat → Nat) (_ : C T) (f : ClockedMultiOutputFn T),
        ClockedAlmostAllLeakageHard (fun n => (n + 2) ^ d)
          (fun n => n - 3 * Nat.clog 2 n) coinBudget f.fn := by
    intro hDerand d _
    obtain ⟨t, htC, ⟨W⟩⟩ := hGol11 hDerand d
    exact ⟨_, hNice.comp_poly htC W.pExp W.qExp, W.fOut,
      clocked_liupass23_derand_implies_near_full_leakage_hard t d coinBudget W⟩
  have h32 :
      (∀ d : Nat, 1 ≤ d → ∃ (T : Nat → Nat) (_ : C T) (f : ClockedMultiOutputFn T),
        ClockedAlmostAllLeakageHard (fun n => (n + 2) ^ d)
          (fun n => n - 3 * Nat.clog 2 n) coinBudget f.fn) →
      (∃ (T : Nat → Nat) (_ : C T) (f : ClockedMultiOutputFn T),
        ∀ cD : Nat, ClockedAlmostAllLeakageLocalHard
          (fun n => (n + 2) ^ c)
          (fun n => PNP.LiuPass23LeakageResilientDerand.iterSqrt (rSub + 1) n)
          (fun n => cD * PNP.LiuPass23LeakageResilientDerand.iterSqrt (rSub + 1) n)
          coinBudget f.fn) := by
    intro hAll
    obtain ⟨T, hTC, f, hHard⟩ := hAll (max c 1) (le_max_right c 1)
    exact ⟨T, hTC, f, hNearToLoc (le_max_left c 1) (le_max_right c 1) f.fn f.out_len hHard⟩
  have h21 :
      (∃ (T : Nat → Nat) (_ : C T) (f : ClockedMultiOutputFn T),
        ∀ cD : Nat, ClockedAlmostAllLeakageLocalHard
          (fun n => (n + 2) ^ c)
          (fun n => PNP.LiuPass23LeakageResilientDerand.iterSqrt (rSub + 1) n)
          (fun n => cD * PNP.LiuPass23LeakageResilientDerand.iterSqrt (rSub + 1) n)
          coinBudget f.fn) →
      ClockedPrBPPSubsetDTIMEClass C := fun ⟨_, hTC, f, hHard⟩ => hSTV hTC f hHard
  exact ⟨⟨fun h => h32 (h13 h), h21⟩, ⟨fun h => h13 (h21 h), h32⟩⟩

/-- **Re-Anchored `Liu–Pass '23` Corollary 3.2 (`clocked_liupass23_poly_equiv`):**
Instantiation of `clocked_liupass23_char_equiv` at `C = PolyTimeClass`, characterizing clocked
`prBPP = prP` via polynomial-time `(n^c, √n)`-leakage-resilient local hardness with ZERO
`hEnum` hypothesis. -/
theorem clocked_liupass23_poly_equiv
    (c : Nat) (coinBudget : Nat → Nat)
    (hGol11 : ClockedGol11aSearchToDecision
      PNP.LiuPass23LeakageResilientDerand.PolyTimeClass coinBudget)
    (hNearToLoc : ClockedNearFullToLocalReduction c 0 coinBudget)
    (hSTV : ClockedSTVNWLocalDerand
      PNP.LiuPass23LeakageResilientDerand.PolyTimeClass c 0 coinBudget) :
    ClockedPrBPPSubsetDTIMEClass PNP.LiuPass23LeakageResilientDerand.PolyTimeClass ↔
      (∃ (T : Nat → Nat) (_ : PNP.LiuPass23LeakageResilientDerand.PolyTimeClass T)
          (f : ClockedMultiOutputFn T),
        ∀ cD : Nat, ClockedAlmostAllLeakageLocalHard
          (fun n => (n + 2) ^ c)
          (fun n => PNP.LiuPass23LeakageResilientDerand.iterSqrt 1 n)
          (fun n => cD * PNP.LiuPass23LeakageResilientDerand.iterSqrt 1 n)
          coinBudget f.fn) :=
  (clocked_liupass23_char_equiv PNP.LiuPass23LeakageResilientDerand.polyTimeClass_nice
    c 0 coinBudget hGol11 hNearToLoc hSTV).1

/-- **Re-Anchored `Liu–Pass '23` Corollary 3.3 (`clocked_liupass23_subexp_equiv`):**
Instantiation of `clocked_liupass23_char_equiv` at `C = SubexpTimeClass`, characterizing clocked
`prBPP ⊆ prSUBEXP` via subexponential-time `(n^c, √n)`-leakage-resilient local hardness with
ZERO `hEnum` hypothesis. -/
theorem clocked_liupass23_subexp_equiv
    (c : Nat) (coinBudget : Nat → Nat)
    (hGol11 : ClockedGol11aSearchToDecision
      PNP.LiuPass23LeakageResilientDerand.SubexpTimeClass coinBudget)
    (hNearToLoc : ClockedNearFullToLocalReduction c 0 coinBudget)
    (hSTV : ClockedSTVNWLocalDerand
      PNP.LiuPass23LeakageResilientDerand.SubexpTimeClass c 0 coinBudget) :
    ClockedPrBPPSubsetDTIMEClass PNP.LiuPass23LeakageResilientDerand.SubexpTimeClass ↔
      (∃ (T : Nat → Nat) (_ : PNP.LiuPass23LeakageResilientDerand.SubexpTimeClass T)
          (f : ClockedMultiOutputFn T),
        ∀ cD : Nat, ClockedAlmostAllLeakageLocalHard
          (fun n => (n + 2) ^ c)
          (fun n => PNP.LiuPass23LeakageResilientDerand.iterSqrt 1 n)
          (fun n => cD * PNP.LiuPass23LeakageResilientDerand.iterSqrt 1 n)
          coinBudget f.fn) :=
  (clocked_liupass23_char_equiv PNP.LiuPass23LeakageResilientDerand.subexpTimeClass_nice
    c 0 coinBudget hGol11 hNearToLoc hSTV).1

/-- **Re-Anchored `Liu–Pass '23` Theorem 3.4 (`clocked_liupass23_leakage_amplification`):**
Any nice time class `C` hosting a clocked `(n^c, n^ε)`-leakage-resilient locally hard function
amplifies leakage resilience all the way to clocked `(n^d, n - 3 log n)` hardness for EVERY
`d ≥ 1` with ZERO `hEnum` hypothesis. -/
theorem clocked_liupass23_leakage_amplification
    {C : (Nat → Nat) → Prop}
    (hNice : PNP.LiuPass23LeakageResilientDerand.NiceTimeClass C)
    {c rSub : Nat} (coinBudget : Nat → Nat)
    (hGol11 : ClockedGol11aSearchToDecision C coinBudget)
    (hNearToLoc : ClockedNearFullToLocalReduction c rSub coinBudget)
    (hSTV : ClockedSTVNWLocalDerand C c rSub coinBudget)
    {T₀ : Nat → Nat} (hT₀ : C T₀) (f₀ : ClockedMultiOutputFn T₀)
    (hHard₀ : ∀ cD : Nat, ClockedAlmostAllLeakageLocalHard
      (fun n => (n + 2) ^ c)
      (fun n => PNP.LiuPass23LeakageResilientDerand.iterSqrt (rSub + 1) n)
      (fun n => cD * PNP.LiuPass23LeakageResilientDerand.iterSqrt (rSub + 1) n)
      coinBudget f₀.fn) :
    ∀ d : Nat, 1 ≤ d → ∃ (T : Nat → Nat) (_ : C T) (f : ClockedMultiOutputFn T),
      ClockedAlmostAllLeakageHard (fun n => (n + 2) ^ d)
        (fun n => n - 3 * Nat.clog 2 n) coinBudget f.fn :=
  (clocked_liupass23_char_equiv hNice c rSub coinBudget hGol11 hNearToLoc hSTV).2.mp
    ⟨T₀, hT₀, f₀, hHard₀⟩

/-- **Re-Anchored `Liu–Pass '23` Theorem 3.5 (`clocked_liupass23_low_depth_to_near_full_leakage`):**
Combining `Chen–Tell '21` (`ct21_almost_all_inputs_hardness_implies_promise_bpp_eq_p`) with
re-anchored `Theorem 3.8`, any clocked `CT21UniformBootstrapSystem` bridge yields a clocked
polynomial-time `(n^d, n - 3 log n)`-leakage-resilient hard function for EVERY `d` with ZERO
`hEnum` hypothesis. -/
theorem clocked_liupass23_low_depth_to_near_full_leakage
    {evalM : Nat → Word → Option Bool} {g : Word → Bool}
    (coinBudget : Nat → Nat)
    (sys : PNP.ChenTell21TargetedHSGBootstrapCore.CT21UniformBootstrapSystem evalM g)
    (hAA : PNP.ChenTell21TargetedHSGBootstrapCore.AlmostAllInputsHard evalM g)
    (hCT21ToClockedPoly :
      (∀ {P : PNP.ChenTell21TargetedHSGBootstrapCore.PromiseProblem}
        (_V : PNP.ChenTell21TargetedHSGBootstrapCore.PromiseBPPVerifier P),
        ∃ D : Word → Bool, ∀ x : Word, (P.yes x → D x = true) ∧ (P.no x → D x = false)) →
      ClockedPrBPPSubsetDTIMEClass PNP.LiuPass23LeakageResilientDerand.PolyTimeClass)
    (hGol11 : ClockedGol11aSearchToDecision
      PNP.LiuPass23LeakageResilientDerand.PolyTimeClass coinBudget) :
    ∀ d : Nat, ∃ (T : Nat → Nat) (_ : PNP.LiuPass23LeakageResilientDerand.PolyTimeClass T)
        (f : ClockedMultiOutputFn T),
      ClockedAlmostAllLeakageHard (fun n => (n + 2) ^ d)
        (fun n => n - 3 * Nat.clog 2 n) coinBudget f.fn := by
  have hDec : ∀ {P : PNP.ChenTell21TargetedHSGBootstrapCore.PromiseProblem}
      (V : PNP.ChenTell21TargetedHSGBootstrapCore.PromiseBPPVerifier P),
      ∃ D : Word → Bool, ∀ x : Word, (P.yes x → D x = true) ∧ (P.no x → D x = false) :=
    fun V =>
      (PNP.ChenTell21TargetedHSGBootstrapCore.ct21_almost_all_inputs_hardness_implies_promise_bpp_eq_p
        sys hAA V).2
  have hClockedDerand :
      ClockedPrBPPSubsetDTIMEClass PNP.LiuPass23LeakageResilientDerand.PolyTimeClass :=
    hCT21ToClockedPoly hDec
  intro d
  obtain ⟨t, htPoly, ⟨W⟩⟩ := hGol11 hClockedDerand d
  exact ⟨_, PNP.LiuPass23LeakageResilientDerand.polyTimeClass_nice.comp_poly htPoly W.pExp W.qExp,
    W.fOut, clocked_liupass23_derand_implies_near_full_leakage_hard t d coinBudget W⟩


/-! ## Section 6: Physical Exponential-Time `ClockedAADetCAPPEstimator` Inhabitedness -/

/-- `RProg 4` prefix padder reading `encodeB2Circuit C` (`false :: false :: 1^m ++ 0 :: tail`)
and emitting `pairWord (encodeB2Circuit C) (List.replicate (2 ^ m) true)` in `O(m + |w|)` logical
steps and `O(|w| + 2^m)` space. -/
private def expPadPrefixR : RProg 4 :=
  let r0 : Fin 4 := 0
  let r1 : Fin 4 := 1
  let r2 : Fin 4 := 2
  let r3 : Fin 4 := 3
  let doubleR2 : RProg 4 := .seq (.copyTo r2 r3) (.seq (.appendTo r3 r2) (.clear r3))
  let step : RProg 4 := .popBit r0 .nop .nop (.seq doubleR2 (.pushBit r3 true))
  let dropTwo : RProg 4 := .seq (.popBit r0 .nop .nop .nop) (.popBit r0 .nop .nop .nop)
  .seq (.copyTo r0 r1) <| .seq dropTwo <|
    .seq (.seq (.pushBit r2 true) (.pushBit r3 true)) <|
    .seq (.whilePop r3 step step) <| .seq (.appendTo r1 r2) <| .seq (.pushBit r2 false) <|
    .seq (.whilePop r1 (.pushBit r2 true) (.pushBit r2 true)) <|
    .seq (.clear r0) (.seq (.copyTo r2 r0) (.clear r2))

private theorem expPadPrefixR_run (m : Nat) (tail : Word) :
    let w := false :: false :: List.replicate m true ++ false :: tail
    RRun expPadPrefixR (initRState 3 w)
      (initRState 3 (pairWord w (List.replicate (2 ^ m) true)))
      (7 * m + 2 * w.length + 14) (6 * w.length + 4 * 2 ^ m + 8) := by
  intro w
  let r0 : Fin 4 := 0; let r1 : Fin 4 := 1; let r2 : Fin 4 := 2; let r3 : Fin 4 := 3
  let mkSt (a b c d : Word) : RState 4 := fun i =>
    if i = r0 then a else if i = r1 then b else if i = r2 then c else d
  have hinit : initRState 3 w = mkSt w [] [] [] := by funext i; fin_cases i <;> rfl
  have hfin : initRState 3 (pairWord w (List.replicate (2 ^ m) true)) =
      mkSt (pairWord w (List.replicate (2 ^ m) true)) [] [] [] := by
    funext i; fin_cases i <;> rfl
  have htot (a b c d : Word) :
      rtotalLen (mkSt a b c d) = a.length + b.length + c.length + d.length := by
    change (List.map (fun z => z.length) (stoList (mkSt a b c d))).sum = _
    simp [stoList, List.finRange, mkSt, r0, r1, r2]; omega
  have hmk0 (a b c d : Word) : mkSt a b c d r0 = a := rfl
  have hmk1 (a b c d : Word) : mkSt a b c d r1 = b := rfl
  have hmk2 (a b c d : Word) : mkSt a b c d r2 = c := rfl
  have hmk3 (a b c d : Word) : mkSt a b c d r3 = d := rfl
  have hsu0 (a b c d x : Word) : supd (mkSt a b c d) r0 x = mkSt x b c d := by
    funext i; fin_cases i <;> rfl
  have hsu1 (a b c d x : Word) : supd (mkSt a b c d) r1 x = mkSt a x c d := by
    funext i; fin_cases i <;> rfl
  have hsu2 (a b c d x : Word) : supd (mkSt a b c d) r2 x = mkSt a b x d := by
    funext i; fin_cases i <;> rfl
  have hsu3 (a b c d x : Word) : supd (mkSt a b c d) r3 x = mkSt a b c x := by
    funext i; fin_cases i <;> rfl
  rw [hinit, hfin]
  have h01 : r0 ≠ r1 := by decide
  have h23 : r2 ≠ r3 := by decide
  have h32 : r3 ≠ r2 := by decide
  have h12 : r1 ≠ r2 := by decide
  have h20 : r2 ≠ r0 := by decide
  have htail_le : tail.length + m ≤ w.length := by
    simp only [w, List.length_cons, List.length_append, List.length_replicate]; omega
  let doubleR2 : RProg 4 := .seq (.copyTo r2 r3) (.seq (.appendTo r3 r2) (.clear r3))
  let step : RProg 4 := .popBit r0 .nop .nop (.seq doubleR2 (.pushBit r3 true))
  let dropTwo : RProg 4 := .seq (.popBit r0 .nop .nop .nop) (.popBit r0 .nop .nop .nop)
  have hs1 : RRun (.copyTo r0 r1) (mkSt w [] [] []) (mkSt w w [] []) 1 (2 * w.length) := by
    have h := RRun.copyTo h01 (mkSt w [] [] [])
    rw [hmk0, hsu1] at h
    exact h.mono (by omega) (by simp only [htot, List.length_nil]; omega)
  have hs2 : RRun dropTwo (mkSt w w [] [])
      (mkSt (List.replicate m true ++ false :: tail) w [] []) 2 (2 * w.length) := by
    have p1 := RRun.popBitCons (pN := .nop) (p0 := .nop) (p1 := .nop) (r := r0) (b := false)
      (bs := false :: List.replicate m true ++ false :: tail) (s := mkSt w w [] []) rfl
      (by rw [hsu0]; exact RRun.nop _)
    have p2 := RRun.popBitCons (pN := .nop) (p0 := .nop) (p1 := .nop) (r := r0) (b := false)
      (bs := List.replicate m true ++ false :: tail)
      (s := mkSt (false :: List.replicate m true ++ false :: tail) w [] []) rfl
      (by rw [hsu0]; exact RRun.nop _)
    exact (p1.seq p2).mono (by omega) (by simp only [htot, List.length_nil, w]; simp; omega)
  have hs3 : RRun (.seq (.pushBit r2 true) (.pushBit r3 true))
      (mkSt (List.replicate m true ++ false :: tail) w [] [])
      (mkSt (List.replicate m true ++ false :: tail) w [true] [true]) 2 (2 * w.length + 2) := by
    have p1 := RRun.pushBit r2 true (mkSt (List.replicate m true ++ false :: tail) w [] [])
    rw [hmk2, hsu2] at p1
    have p2 := RRun.pushBit r3 true (mkSt (List.replicate m true ++ false :: tail) w [true] [])
    rw [hmk3, hsu3] at p2
    exact (p1.seq p2).mono (by omega) (by simp only [htot, List.length_nil, w]; simp; omega)
  have hloop : ∀ (k K : Nat), k ≤ m →
      RRun (.whilePop r3 step step)
        (mkSt (List.replicate k true ++ false :: tail) w (List.replicate K true) [true])
        (mkSt tail w (List.replicate (K * 2 ^ k) true) [])
        (7 * k + 3) (2 * w.length + 3 * (K * 2 ^ k) + 3) := by
    intro k; induction k with
    | zero =>
      intro K _
      have hb := RRun.popBitCons (pN := .nop) (p0 := .nop)
        (p1 := .seq doubleR2 (.pushBit r3 true)) (r := r0) (b := false) (bs := tail)
        (s := mkSt (false :: tail) w (List.replicate K true) []) rfl
        (by rw [hsu0]; exact RRun.nop _)
      have hw := RRun.whileCons (r := r3) (p0 := step) (p1 := step) (b := true) (bs := [])
        (s := mkSt (false :: tail) w (List.replicate K true) [true]) rfl
        (by rw [hsu3]; exact hb) (RRun.whileNil (r := r3) rfl)
      rw [show K * 2 ^ 0 = K by simp]
      exact hw.mono (by omega) (by simp [htot]; omega)
    | succ k ih =>
      intro K hk
      have hc1 := RRun.copyTo h23
        (mkSt (List.replicate k true ++ false :: tail) w (List.replicate K true) [])
      rw [hmk2, hsu3] at hc1
      have hc2 := RRun.appendTo h32
        (mkSt (List.replicate k true ++ false :: tail) w (List.replicate K true)
          (List.replicate K true))
      have hrep2 : List.replicate K true ++ List.replicate K true = List.replicate (2 * K) true := by
        rw [← List.replicate_add]; congr 1; omega
      rw [hmk3, hmk2, hsu2, hrep2] at hc2
      have hc3 := RRun.clear r3
        (mkSt (List.replicate k true ++ false :: tail) w (List.replicate (2 * K) true)
          (List.replicate K true))
      rw [hsu3] at hc3
      have hc4 := RRun.pushBit r3 true
        (mkSt (List.replicate k true ++ false :: tail) w (List.replicate (2 * K) true) [])
      rw [hmk3, hsu3] at hc4
      have hbody : RRun step
          (mkSt (true :: (List.replicate k true ++ false :: tail)) w (List.replicate K true) [])
          (mkSt (List.replicate k true ++ false :: tail) w (List.replicate (2 * K) true) [true])
          5 (2 * w.length + 3 * K + 2) := by
        have hp := RRun.popBitCons (pN := .nop) (p0 := .nop)
          (p1 := .seq doubleR2 (.pushBit r3 true)) (r := r0) (b := true)
          (bs := List.replicate k true ++ false :: tail)
          (s := mkSt (true :: (List.replicate k true ++ false :: tail)) w
            (List.replicate K true) []) rfl
          (by rw [hsu0]; exact (hc1.seq (hc2.seq hc3)).seq hc4)
        exact hp.mono (by omega) (by simp [htot]; omega)
      have hrec := ih (2 * K) (by omega)
      rw [show 2 * K * 2 ^ k = K * 2 ^ (k + 1) by rw [Nat.pow_succ]; ring] at hrec
      have hw := RRun.whileCons (r := r3) (p0 := step) (p1 := step) (b := true) (bs := [])
        (s := mkSt (true :: (List.replicate k true ++ false :: tail)) w
          (List.replicate K true) [true]) rfl (by rw [hsu3]; exact hbody) hrec
      have hK_le : K ≤ K * 2 ^ (k + 1) := Nat.le_mul_of_pos_right K (Nat.two_pow_pos _)
      exact hw.mono (by omega) (by simp [htot]; omega)
  have hs4 := hloop m 1 le_rfl; rw [Nat.one_mul] at hs4
  let pad := List.replicate (2 ^ m) true
  have hs5a : RRun (.appendTo r1 r2) (mkSt tail w pad []) (mkSt tail w (w ++ pad) [])
      1 (3 * w.length + 2 ^ m) := by
    have h := RRun.appendTo h12 (mkSt tail w pad [])
    rw [hmk1, hmk2, hsu2] at h
    exact h.mono (by omega) (by simp [htot, pad]; omega)
  have hs5b : RRun (.pushBit r2 false) (mkSt tail w (w ++ pad) [])
      (mkSt tail w (false :: (w ++ pad)) []) 1 (3 * w.length + 2 ^ m + 1) := by
    have h := RRun.pushBit r2 false (mkSt tail w (w ++ pad) [])
    rw [hmk2, hsu2] at h
    exact h.mono (by omega) (by simp [htot, pad]; omega)
  have hunary : ∀ (u acc : Word),
      RRun (.whilePop r1 (.pushBit r2 true) (.pushBit r2 true))
        (mkSt tail u acc []) (mkSt tail [] (List.replicate u.length true ++ acc) [])
        (2 * u.length + 1) (tail.length + u.length + acc.length + 1) := by
    intro u; induction u with
    | nil =>
      intro acc
      exact (RRun.whileNil (r := r1) (s := mkSt tail [] acc []) rfl).mono
        (by omega) (by simp [htot])
    | cons b us ih =>
      intro acc
      have hpb := RRun.pushBit r2 true (mkSt tail us acc [])
      rw [hmk2, hsu2] at hpb
      have hrec := ih (true :: acc)
      rw [show List.replicate us.length true ++ (true :: acc) =
          List.replicate (us.length + 1) true ++ acc by
        rw [List.replicate_succ', List.append_assoc]; rfl] at hrec
      have hw := RRun.whileCons (r := r1) (p0 := .pushBit r2 true) (p1 := .pushBit r2 true)
        (b := b) (bs := us) (s := mkSt tail (b :: us) acc []) rfl
        (by rw [hsu1]; cases b <;> exact hpb) hrec
      exact hw.mono (by simp only [List.length_cons]; omega)
        (by simp only [htot, List.length_cons, List.length_nil]; omega)
  have hs5c := hunary w (false :: (w ++ pad))
  rw [show List.replicate w.length true ++ (false :: (w ++ pad)) = pairWord w pad by
    simp [pairWord, PNP.SATCertificate.unary, List.append_assoc]] at hs5c
  have hs5d : RRun (.seq (.clear r0) (.seq (.copyTo r2 r0) (.clear r2)))
      (mkSt tail [] (pairWord w pad) []) (mkSt (pairWord w pad) [] [] [])
      3 (6 * w.length + 4 * 2 ^ m + 8) := by
    have p1 := RRun.clear r0 (mkSt tail [] (pairWord w pad) []); rw [hsu0] at p1
    have p2 := RRun.copyTo h20 (mkSt [] [] (pairWord w pad) []); rw [hmk2, hsu0] at p2
    have p3 := RRun.clear r2 (mkSt (pairWord w pad) [] (pairWord w pad) []); rw [hsu2] at p3
    exact (p1.seq (p2.seq p3)).mono (by omega) (by simp [htot, pairWord_length, pad]; omega)
  exact (hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5a.seq (hs5b.seq (hs5c.seq hs5d))))))).mono
    (by omega) (by simp [pad]; omega)

/-- Bit lookup `vals[decodeNatB idxBin]?` (defaulting to `false`) in `CorePolyTimeFn`. -/
private def listGetBinW (vals idxBin : Word) : Word :=
  let step : Bool → Word → Word → Word := fun b acc _ =>
    let remIdx := fstWord acc
    let st := sndWord acc
    if (fstWord st).headD false then acc
    else if ltNatB [] remIdx then pairWord (subNatB remIdx [true]) (pairWord [false] [false])
    else pairWord remIdx (pairWord [true] [b])
  sndWord (sndWord (vals.foldl (fun a b => step b a [])
    (pairWord idxBin (pairWord [false] [false]))))

private theorem listGetBinW_spec (vals idxBin : Word) :
    listGetBinW vals idxBin = [OracleCircuit.lookup vals (decodeNatB idxBin)] := by
  let step : Bool → Word → Word → Word := fun b acc _ =>
    let remIdx := fstWord acc
    let st := sndWord acc
    if (fstWord st).headD false then acc
    else if ltNatB [] remIdx then pairWord (subNatB remIdx [true]) (pairWord [false] [false])
    else pairWord remIdx (pairWord [true] [b])
  have hfound : ∀ (xs rem : Word) (ans : Bool),
      xs.foldl (fun a b => step b a []) (pairWord rem (pairWord [true] [ans])) =
        pairWord rem (pairWord [true] [ans]) := by
    intro xs; induction xs with
    | nil => intro _ _; rfl
    | cons _ _ ih => intro rem ans; simpa [List.foldl, step] using ih rem ans
  have hmain : ∀ (xs rem : Word),
      sndWord (sndWord (xs.foldl (fun a b => step b a [])
        (pairWord rem (pairWord [false] [false])))) =
      [OracleCircuit.lookup xs (decodeNatB rem)] := by
    intro xs; induction xs with
    | nil => intro _; simp [OracleCircuit.lookup]
    | cons b bs ih =>
      intro rem; dsimp only [List.foldl]
      cases hlt : ltNatB [] rem with
      | false =>
        have hrem0 : decodeNatB rem = 0 := by
          by_contra hne
          have ht := (ltNatB_iff [] rem).mpr (by rw [decodeNatB_nil]; omega)
          rw [hlt] at ht; cases ht
        have hs : step b (pairWord rem (pairWord [false] [false])) [] =
            pairWord rem (pairWord [true] [b]) := by simp [step, hlt]
        rw [hs, hfound, hrem0]; simp [OracleCircuit.lookup]
      | true =>
        have hpos : 1 ≤ decodeNatB rem := by
          have := (ltNatB_iff [] rem).mp hlt; rw [decodeNatB_nil] at this; omega
        have hs : step b (pairWord rem (pairWord [false] [false])) [] =
            pairWord (subNatB rem [true]) (pairWord [false] [false]) := by simp [step, hlt]
        rw [hs, ih (subNatB rem [true])]
        have hsub : decodeNatB (subNatB rem [true]) = decodeNatB rem - 1 := by
          simpa [decodeNatB_cons, decodeNatB_nil] using
            (subNatB_spec (a := rem) (b := [true]) (by simpa using hpos)).2.1
        rw [hsub]
        cases hk : decodeNatB rem with
        | zero => omega
        | succ k' => simp [OracleCircuit.lookup]
  exact hmain vals idxBin

private theorem core_listGetBinW_of {fv fi : Word → Word}
    (hfv : CorePolyTimeFn fv) (hfi : CorePolyTimeFn fi) :
    CorePolyTimeFn (fun x => listGetBinW (fv x) (fi x)) := by
  let step : Bool → Word → Word → Word := fun b acc _ =>
    let remIdx := fstWord acc
    let st := sndWord acc
    if (fstWord st).headD false then acc
    else if ltNatB [] remIdx then pairWord (subNatB remIdx [true]) (pairWord [false] [false])
    else pairWord remIdx (pairWord [true] [b])
  have hb := core_headBool_of core_fst
  have hacc := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hfound := core_headBool_of (core_fst_of (core_snd_of hacc))
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite hfound hacc
      (core_ite (core_ltNatB_of (core_const []) hrem)
        (core_pair (core_subNatB_of hrem (core_const [true]))
          (core_const (pairWord [false] [false])))
        (core_pair hrem (core_pair (core_const [true]) hb)))).of_eq fun p => by
      dsimp only [step]
      cases (fstWord (sndWord (fstWord (sndWord p)))).headD false <;>
        cases ltNatB [] (fstWord (fstWord (sndWord p))) <;> rfl
  obtain ⟨Ci, Di, _, hCi⟩ := core_out_bound hfi
  have hloop := core_loopBits_bounded hfv
    (core_pair hfi (core_const (pairWord [false] [false]))) hstep
    (fun u acc => ∃ rem fnd ans, acc = pairWord rem (pairWord [fnd] [ans]) ∧
      rem.length ≤ max (fi u).length 1)
    (2 * Ci + 12) Di (fun u => ⟨fi u, false, false, rfl, le_max_left _ _⟩)
    (fun u b acc ⟨rem, fnd, ans, ha, hrl⟩ => by
      subst ha
      have hiu := hCi u
      have h1 : 1 ≤ (u.length + 1) ^ Di := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hbd : (pairWord rem (pairWord [fnd] [ans])).length ≤
          (2 * Ci + 12) * (u.length + 1) ^ Di := by
        rw [pairWord_length, pairWord_length]; simp only [List.length_cons, List.length_nil]
        have : (2 * Ci + 12) * (u.length + 1) ^ Di =
            2 * (Ci * (u.length + 1) ^ Di) + 12 * (u.length + 1) ^ Di := by ring
        omega
      refine ⟨hbd, ?_⟩
      dsimp only [step]; simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons]
      cases fnd with
      | true => exact ⟨rem, true, ans, rfl, hrl⟩
      | false =>
        cases hlt : ltNatB [] rem with
        | false => exact ⟨rem, true, b, rfl, hrl⟩
        | true =>
          have hpos : 1 ≤ decodeNatB rem := by
            have := (ltNatB_iff [] rem).mp hlt; rw [decodeNatB_nil] at this; omega
          have hsubLen := (subNatB_spec (a := rem) (b := [true]) (by simpa using hpos)).2.2
          simp only [List.length_cons, List.length_nil] at hsubLen
          exact ⟨subNatB rem [true], false, false, rfl, by omega⟩)
  exact (core_snd_of (core_snd_of hloop)).of_eq fun _ => rfl

/-- Evaluates an encoded `B2Op` (`[f00, f01, f10, f11]`) on 1-bit words `aW, bW`. -/
private def evalB2OpWord (opW aW bW : Word) : Word :=
  if aW.headD false then
    if bW.headD false then [opW.tail.tail.tail.headD false] else [opW.tail.tail.headD false]
  else
    if bW.headD false then [opW.tail.headD false] else [opW.headD false]

private theorem core_evalB2OpWord_of {fo fa fb : Word → Word}
    (hfo : CorePolyTimeFn fo) (hfa : CorePolyTimeFn fa) (hfb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => evalB2OpWord (fo x) (fa x) (fb x)) :=
  (core_ite (core_headBool_of hfa)
    (core_ite (core_headBool_of hfb)
      (core_headBool_of (core_tailW_of (core_tailW_of (core_tailW_of hfo))))
      (core_headBool_of (core_tailW_of (core_tailW_of hfo))))
    (core_ite (core_headBool_of hfb)
      (core_headBool_of (core_tailW_of hfo))
      (core_headBool_of hfo))).of_eq fun x => by
    dsimp only [evalB2OpWord]
    cases (fa x).headD false <;> cases (fb x).headD false <;> rfl

/-- Evaluates an encoded `B2Circuit` word `w` on an assignment `inp` of length `C.varCount`
entirely within `CorePolyTimeFn`. -/
private def evalB2CircuitWord (w inp : Word) : Word :=
  let rest := sndWord w.tail.tail
  let gatesW := fstWord rest
  let outW := sndWord rest
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let remStep := fstWord acc
    let st := sndWord acc
    let remG := fstWord st
    let vals := sndWord st
    if remStep.isEmpty then acc
    else if remG.isEmpty then pairWord remStep.tail st
    else
      let gW := fstWord remG
      let wiresW := sndWord gW
      let resW := evalB2OpWord (fstWord gW)
        (listGetBinW vals (fstWord wiresW)) (listGetBinW vals (sndWord wiresW))
      pairWord remStep.tail (pairWord (sndWord remG) (vals ++ resW))
  let vals := sndWord (sndWord (gatesW.foldl (fun a b => step b a [])
    (pairWord gatesW (pairWord gatesW inp))))
  if outW.headD false then
    let orest := outW.tail
    [xor ((listGetBinW vals (sndWord orest)).headD false) ((fstWord orest).headD false)]
  else [outW.tail.headD false]

private theorem evalB2CircuitWord_spec (C : B2Circuit) (inp : Word) (hinp : inp.length = C.varCount) :
    evalB2CircuitWord (encodeB2Circuit C) inp = [C.eval inp] := by
  dsimp only [evalB2CircuitWord, encodeB2Circuit, List.tail_cons]
  simp only [fstWord_pairWord, sndWord_pairWord]
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let remStep := fstWord acc
    let st := sndWord acc
    let remG := fstWord st
    let vals := sndWord st
    if remStep.isEmpty then acc
    else if remG.isEmpty then pairWord remStep.tail st
    else
      let gW := fstWord remG
      let wiresW := sndWord gW
      let resW := evalB2OpWord (fstWord gW)
        (listGetBinW vals (fstWord wiresW)) (listGetBinW vals (sndWord wiresW))
      pairWord remStep.tail (pairWord (sndWord remG) (vals ++ resW))
  have hdone : ∀ (xs remStep vals : Word),
      sndWord (sndWord (xs.foldl (fun a b => step b a [])
        (pairWord remStep (pairWord [] vals)))) = vals := by
    intro xs; induction xs with
    | nil => intro _ _; simp
    | cons _ _ ih =>
      intro remStep vals; dsimp only [List.foldl]
      cases remStep with
      | nil => simpa [step] using ih [] vals
      | cons _ rs => simpa [step] using ih rs vals
  have hrun : ∀ (gs : List B2Gate) (xs remStep vals : Word),
      remStep.length = xs.length → gs.length ≤ xs.length →
      sndWord (sndWord (xs.foldl (fun a b => step b a [])
        (pairWord remStep (pairWord (encodeB2Gates gs) vals)))) = evalB2Gates gs vals := by
    intro gs; induction gs with
    | nil => intro xs remStep vals _ _; exact hdone xs remStep vals
    | cons g rest ih =>
      intro xs remStep vals hrl hle
      cases xs with
      | nil => simp at hle
      | cons b xs' =>
        cases remStep with
        | nil => simp at hrl
        | cons b' rs =>
          dsimp only [List.foldl]
          have hne : (encodeB2Gates (g :: rest)).isEmpty = false := by
            simp [encodeB2Gates, pairWord, PNP.SATCertificate.unary]
          have hop : ∀ (op : B2Op) (a b : Bool),
              evalB2OpWord (encodeB2Op op) [a] [b] = [op.eval a b] := fun op a b => by
            cases a <;> cases b <;> rfl
          have hstep1 :
              step b (pairWord (b' :: rs) (pairWord (encodeB2Gates (g :: rest)) vals)) [] =
              pairWord rs (pairWord (encodeB2Gates rest)
                (vals ++ [g.op.eval (OracleCircuit.lookup vals g.lhs)
                  (OracleCircuit.lookup vals g.rhs)])) := by
            simp only [step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, hne, List.tail_cons]
            simp only [encodeB2Gates, encodeB2Gate, fstWord_pairWord, sndWord_pairWord,
              listGetBinW_spec, decodeNatB_encodeNatB, hop]
          rw [hstep1]
          exact ih xs' rs _ (by simp at hrl; omega) (by simp at hle; omega)
  have hlen_gates : ∀ gs : List B2Gate, gs.length ≤ (encodeB2Gates gs).length := by
    intro gs; induction gs with
    | nil => simp [encodeB2Gates]
    | cons _ _ ih => simp [encodeB2Gates, pairWord_length]; omega
  rw [hrun C.gates (encodeB2Gates C.gates) (encodeB2Gates C.gates) inp rfl (hlen_gates C.gates)]
  unfold B2Circuit.eval; rw [padInput_eq_self hinp]
  cases ho : C.out with
  | const b => simp [encodeB2Out, B2Out.eval]
  | wire idx neg => simp [encodeB2Out, B2Out.eval, listGetBinW_spec, decodeNatB_encodeNatB]

private theorem core_evalB2CircuitWord_of {fw fi : Word → Word}
    (hfw : CorePolyTimeFn fw) (hfi : CorePolyTimeFn fi) :
    CorePolyTimeFn (fun x => evalB2CircuitWord (fw x) (fi x)) := by
  have hrest := core_snd_of (core_tailW_of (core_tailW_of hfw))
  have hgates := core_fst_of hrest
  have hout := core_snd_of hrest
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let remStep := fstWord acc
    let st := sndWord acc
    let remG := fstWord st
    let vals := sndWord st
    if remStep.isEmpty then acc
    else if remG.isEmpty then pairWord remStep.tail st
    else
      let gW := fstWord remG
      let wiresW := sndWord gW
      let resW := evalB2OpWord (fstWord gW)
        (listGetBinW vals (fstWord wiresW)) (listGetBinW vals (sndWord wiresW))
      pairWord remStep.tail (pairWord (sndWord remG) (vals ++ resW))
  have hacc := core_fst_of core_snd
  have hremStep := core_fst_of hacc
  have hst := core_snd_of hacc
  have hremG := core_fst_of hst
  have hvals := core_snd_of hst
  have hgW := core_fst_of hremG
  have hwiresW := core_snd_of hgW
  have hresW := core_evalB2OpWord_of (core_fst_of hgW)
    (core_listGetBinW_of hvals (core_fst_of hwiresW))
    (core_listGetBinW_of hvals (core_snd_of hwiresW))
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hremStep) hacc
      (core_ite (core_isNil_of hremG) (core_pair (core_tailW_of hremStep) hst)
        (core_pair (core_tailW_of hremStep)
          (core_pair (core_snd_of hremG) (core_append hvals hresW))))).of_eq fun p => by
      dsimp only [step]
      cases (fstWord (fstWord (sndWord p))).isEmpty <;>
        cases (fstWord (sndWord (fstWord (sndWord p)))).isEmpty <;> rfl
  obtain ⟨Cg, Dg, _, hCg⟩ := core_out_bound hgates
  obtain ⟨Ci, Di, _, hCi⟩ := core_out_bound hfi
  let D := max Dg Di
  have hloop := core_loopBits_bounded hgates (core_pair hgates (core_pair hgates hfi)) hstep
    (fun u acc => ∃ remStep remG vals, acc = pairWord remStep (pairWord remG vals) ∧
      remG.length ≤ (fstWord (sndWord (fw u).tail.tail)).length ∧
      remStep.length + vals.length ≤ (fstWord (sndWord (fw u).tail.tail)).length + (fi u).length)
    (5 * Cg + 2 * Ci + 4) D
    (fun u => ⟨fstWord (sndWord (fw u).tail.tail), fstWord (sndWord (fw u).tail.tail), fi u,
      rfl, le_rfl, le_rfl⟩)
    (fun u _ acc ⟨remStep, remG, vals, ha, hrg, hsum⟩ => by
      subst ha
      have hgu : (fstWord (sndWord (fw u).tail.tail)).length ≤ Cg * (u.length + 1) ^ D :=
        le_trans (hCg u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
      have hiu : (fi u).length ≤ Ci * (u.length + 1) ^ D :=
        le_trans (hCi u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))
      have h1 : 1 ≤ (u.length + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hbd : (pairWord remStep (pairWord remG vals)).length ≤
          (5 * Cg + 2 * Ci + 4) * (u.length + 1) ^ D := by
        rw [pairWord_length, pairWord_length]
        have : (5 * Cg + 2 * Ci + 4) * (u.length + 1) ^ D =
            5 * (Cg * (u.length + 1) ^ D) + 2 * (Ci * (u.length + 1) ^ D) +
            4 * (u.length + 1) ^ D := by ring
        omega
      refine ⟨hbd, ?_⟩
      dsimp only [step]; simp only [fstWord_pairWord, sndWord_pairWord]
      cases remStep with
      | nil => exact ⟨[], remG, vals, rfl, hrg, hsum⟩
      | cons _ rs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
        cases hne : remG.isEmpty with
        | true =>
          simp only [List.length_cons] at hsum
          exact ⟨rs, remG, vals, rfl, hrg, by omega⟩
        | false =>
          have hres_len : (evalB2OpWord (fstWord (fstWord remG))
              (listGetBinW vals (fstWord (sndWord (fstWord remG))))
              (listGetBinW vals (sndWord (sndWord (fstWord remG))))).length = 1 := by
            dsimp only [evalB2OpWord]; split_ifs <;> rfl
          simp only [List.length_cons] at hsum
          refine ⟨rs, sndWord remG, vals ++ _, rfl,
            le_trans (sndWord_length_le remG) hrg, ?_⟩
          rw [List.length_append, hres_len]; omega)
  have hvalsOut : CorePolyTimeFn (fun x =>
      sndWord (sndWord ((fstWord (sndWord (fw x).tail.tail)).foldl (fun a b => step b a [])
        (pairWord (fstWord (sndWord (fw x).tail.tail))
          (pairWord (fstWord (sndWord (fw x).tail.tail)) (fi x)))))) :=
    (core_snd_of (core_snd_of hloop)).of_eq fun _ => rfl
  have horest := core_tailW_of hout
  exact (core_ite (core_headBool_of hout)
    (core_xorW (core_headBool_of (core_listGetBinW_of hvalsOut (core_snd_of horest)))
      (core_headBool_of (core_fst_of horest)))
    (core_headBool_of horest)).of_eq fun x => by
      dsimp only [evalB2CircuitWord]
      cases (sndWord (sndWord (fw x).tail.tail)).headD false <;> rfl

/-- Fixed-width LSB-first binary representation of `k mod 2^m`. -/
private def toBitsLSB : Nat → Nat → Word
  | 0, _ => []
  | m + 1, k => (decide (k % 2 = 1)) :: toBitsLSB m (k / 2)

private theorem toBitsLSB_length (m k : Nat) : (toBitsLSB m k).length = m := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => simp [toBitsLSB, ih]

private theorem filter_wordsOfLen_eq_range_toBitsLSB (m : Nat) (p : Word → Bool) :
    ((wordsOfLen m).filter p).length =
      ((List.range (2 ^ m)).filter (fun k => p (toBitsLSB m k))).length := by
  induction m generalizing p with
  | zero =>
    simp only [wordsOfLen, toBitsLSB, Nat.pow_zero, List.range_one]
    cases hp : p [] <;> simp [hp]
  | succ m ih =>
    have hsplit : ((wordsOfLen (m + 1)).filter p).length =
        ((wordsOfLen m).filter (fun w => p (false :: w))).length +
        ((wordsOfLen m).filter (fun w => p (true :: w))).length := by
      simp only [wordsOfLen, List.filter_append, List.length_append, List.filter_map,
        List.length_map, Function.comp_def]
    rw [hsplit, ih (fun w => p (false :: w)), ih (fun w => p (true :: w))]
    have hpair : ∀ (N : Nat) (q : Nat → Bool),
        ((List.range (2 * N)).filter q).length =
          ((List.range N).filter (fun k => q (2 * k))).length +
          ((List.range N).filter (fun k => q (2 * k + 1))).length := by
      intro N q; induction N with
      | zero => simp
      | succ n ihn =>
        rw [show 2 * (n + 1) = (2 * n) + 1 + 1 by omega,
          List.range_succ, List.range_succ, List.range_succ]
        simp only [List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
        cases q (2 * n) <;> cases q (2 * n + 1) <;> simp <;> omega
    rw [show 2 ^ (m + 1) = 2 * 2 ^ m by rw [Nat.pow_succ'],
      hpair (2 ^ m) (fun k => p (toBitsLSB (m + 1) k))]
    have heven : ∀ k, toBitsLSB (m + 1) (2 * k) = false :: toBitsLSB m k := fun k => by
      simp [toBitsLSB, Nat.mul_div_right k (by omega : 0 < 2)]
    have hodd : ∀ k, toBitsLSB (m + 1) (2 * k + 1) = true :: toBitsLSB m k := fun k => by
      simp [toBitsLSB, show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
    simp only [heven, hodd]

/-- Step helper for `incFixedWidthW` tracking remaining bits inside the accumulator. -/
private def incStepW (_b : Bool) (acc _u : Word) : Word :=
  let rem := fstWord acc
  let st := sndWord acc
  let carry := (fstWord st).headD false
  let revOut := sndWord st
  if rem.isEmpty then acc
  else
    let bit := rem.headD false
    pairWord rem.tail (pairWord [carry && bit] ((xor bit carry) :: revOut))

/-- Fixed-width LSB-first incrementer `x ↦ (x + 1) mod 2^|x|` in `CorePolyTimeFn`. -/
private def incFixedWidthW (x : Word) : Word :=
  (sndWord (sndWord (x.foldl (fun a b => incStepW b a [])
    (pairWord x (pairWord [true] []))))).reverse

private theorem incFixedWidthW_length (x : Word) : (incFixedWidthW x).length = x.length := by
  have hlen : ∀ (xs rem out : Word) (c : Bool), rem.length = xs.length →
      (sndWord (sndWord (xs.foldl (fun a b => incStepW b a [])
        (pairWord rem (pairWord [c] out))))).length = xs.length + out.length := by
    intro xs; induction xs with
    | nil => intro rem out c h; cases rem <;> simp at h ⊢
    | cons _ xs' ih =>
      intro rem out c h
      cases rem with
      | nil => simp at h
      | cons b rs =>
        dsimp only [List.foldl]
        have hs : ∀ b', incStepW b' (pairWord (b :: rs) (pairWord [c] out)) [] =
            pairWord rs (pairWord [c && b] ((xor b c) :: out)) := fun _ => by simp [incStepW]
        rw [hs, ih rs _ _ (by simp at h; omega)]
        simp; omega
  dsimp only [incFixedWidthW]; rw [List.length_reverse, hlen x x [] true rfl]; simp

private theorem incFixedWidthW_toBitsLSB (m k : Nat) :
    incFixedWidthW (toBitsLSB m k) = toBitsLSB m (k + 1) := by
  have hgen : ∀ (m k : Nat) (xs out : Word) (c : Bool), xs.length = m →
      (sndWord (sndWord (xs.foldl (fun a b => incStepW b a [])
        (pairWord (toBitsLSB m k) (pairWord [c] out))))).reverse =
      out.reverse ++ toBitsLSB m (k + if c then 1 else 0) := by
    intro m; induction m with
    | zero => intro k xs out c h; cases xs <;> simp [toBitsLSB] at h ⊢
    | succ m ih =>
      intro k xs out c h
      cases xs with
      | nil => simp at h
      | cons _ xs' =>
        dsimp only [toBitsLSB, List.foldl]
        have hs : ∀ b', incStepW b' (pairWord ((decide (k % 2 = 1)) :: toBitsLSB m (k / 2))
            (pairWord [c] out)) [] =
            pairWord (toBitsLSB m (k / 2))
              (pairWord [c && decide (k % 2 = 1)] ((xor (decide (k % 2 = 1)) c) :: out)) :=
          fun _ => by simp [incStepW]
        rw [hs, ih (k / 2) xs' _ _ (by simp at h; omega)]
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
        congr 1
        cases c with
        | false => simp
        | true =>
          simp only [Bool.true_and, ↓reduceIte, Bool.xor_true]
          by_cases hodd : k % 2 = 1
          · simp [hodd, show (k + 1) % 2 = 0 by omega, show (k + 1) / 2 = k / 2 + 1 by omega]
          · simp [hodd, show (k + 1) % 2 = 1 by omega, show (k + 1) / 2 = k / 2 by omega]
  simpa [incFixedWidthW] using hgen m k (toBitsLSB m k) [] true (toBitsLSB_length m k)

private theorem core_andW {a b : Word → Bool}
    (ha : CorePolyTimeFn (fun x => [a x])) (hb : CorePolyTimeFn (fun x => [b x])) :
    CorePolyTimeFn (fun x => [a x && b x]) :=
  (core_ite ha hb (core_const [false])).of_eq fun x => by cases a x <;> rfl

private theorem core_incFixedWidthW_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => incFixedWidthW (f x)) := by
  have hacc := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hst := core_snd_of hacc
  have hcarry := core_headBool_of (core_fst_of hst)
  have hout := core_snd_of hst
  have hbit := core_headBool_of hrem
  have hstep : CorePolyTimeFn (fun p =>
      incStepW ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem)
        (core_pair (core_andW hcarry hbit)
          (core_ite (core_xorW hbit hcarry) (core_consBit_of hout true)
            (core_consBit_of hout false))))).of_eq fun p => by
      dsimp only [incStepW]
      cases (fstWord (fstWord (sndWord p))) with
      | nil => rfl
      | cons b _ =>
        cases b <;> cases (fstWord (sndWord (fstWord (sndWord p)))).headD false <;> rfl
  obtain ⟨Cf, Df, _, hCf⟩ := core_out_bound hf
  have hloop := core_loopBits_bounded hf (core_pair hf (core_const (pairWord [true] []))) hstep
    (fun u acc => ∃ rem c out, acc = pairWord rem (pairWord [c] out) ∧
      rem.length + out.length = (f u).length)
    (2 * Cf + 8) Df (fun u => ⟨f u, true, [], rfl, Nat.add_zero _⟩)
    (fun u _ acc ⟨rem, c, out, ha, hl⟩ => by
      subst ha
      have hfu := hCf u
      have h1 : 1 ≤ (u.length + 1) ^ Df := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hbd : (pairWord rem (pairWord [c] out)).length ≤ (2 * Cf + 8) * (u.length + 1) ^ Df := by
        rw [pairWord_length, pairWord_length]; simp only [List.length_cons, List.length_nil]
        have : (2 * Cf + 8) * (u.length + 1) ^ Df =
            2 * (Cf * (u.length + 1) ^ Df) + 8 * (u.length + 1) ^ Df := by ring
        omega
      refine ⟨hbd, ?_⟩
      cases rem with
      | nil => exact ⟨[], c, out, by simp [incStepW], hl⟩
      | cons b rs =>
        refine ⟨rs, c && b, xor b c :: out, by simp [incStepW], ?_⟩
        simp only [List.length_cons] at hl ⊢; omega)
  exact (core_revW_of (core_snd_of (core_snd_of hloop))).of_eq fun _ => rfl

/-- 5-bit fixed-width output encoder matching `decodeEstOutput` for every `v` with
`decodeNatB v ≤ 31`: emits `true :: 1^5 0 ++ [b0, b1, b2, b3, b4]`. -/
private def encodeEstFromBin5 (v : Word) : Word :=
  [true, true, true, true, true, true, false,
    v.headD false, v.tail.headD false, v.tail.tail.headD false,
    v.tail.tail.tail.headD false, v.tail.tail.tail.tail.headD false]

private theorem decodeEstOutput_encodeEstFromBin5 (v : Word) (hv : decodeNatB v ≤ 31) :
    decodeEstOutput (encodeEstFromBin5 v) = some (decodeNatB v) := by
  have h5 : decodeNatB [v.headD false, v.tail.headD false, v.tail.tail.headD false,
      v.tail.tail.tail.headD false, v.tail.tail.tail.tail.headD false] = decodeNatB v := by
    rcases v with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, rest⟩⟩⟩⟩⟩
    · simp
    · cases b0 <;> simp
    · cases b0 <;> cases b1 <;> simp
    · cases b0 <;> cases b1 <;> cases b2 <;> simp
    · cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp
    · simp only [decodeNatB_cons] at hv
      have hr0 : decodeNatB rest = 0 := by
        cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> omega
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp [hr0]
  unfold encodeEstFromBin5 decodeEstOutput
  change (match PNP.SATCertificate.parseUnary (PNP.SATCertificate.unary 5 ++
      [v.headD false, v.tail.headD false, v.tail.tail.headD false,
       v.tail.tail.tail.headD false, v.tail.tail.tail.tail.headD false]) with
    | some (k, tail) => if k ≤ tail.length then some (decodeNatB (tail.take k)) else none
    | none => none) = some (decodeNatB v)
  rw [PNP.SATCertificate.parseUnary_append]
  dsimp only
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, le_refl, ↓reduceIte,
    List.take_succ_cons, List.take_zero]
  rw [h5]

private theorem core_encodeEstFromBin5_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => encodeEstFromBin5 (f x)) := by
  have hb0 := core_headBool_of hf
  have hb1 := core_headBool_of (core_tailW_of hf)
  have hb2 := core_headBool_of (core_tailW_of (core_tailW_of hf))
  have hb3 := core_headBool_of (core_tailW_of (core_tailW_of (core_tailW_of hf)))
  have hb4 := core_headBool_of (core_tailW_of (core_tailW_of (core_tailW_of (core_tailW_of hf))))
  exact (core_append (core_const [true, true, true, true, true, true, false])
    (core_append hb0 (core_append hb1 (core_append hb2 (core_append hb3 hb4))))).of_eq fun x => rfl

private theorem decodeNatB_drop (k : Nat) (w : Word) :
    decodeNatB (w.drop k) = decodeNatB w / 2 ^ k := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    cases w with
    | nil => simp
    | cons b bs =>
      simp only [List.drop_succ_cons, ih, decodeNatB_cons, Nat.pow_succ']
      rw [← Nat.div_div_eq_div_mul]
      congr 1
      cases b
      · simp
      · simp; omega

private def zeroLenStep (_b : Bool) (acc _u : Word) : Word :=
  let rem := fstWord acc
  if rem.isEmpty then acc else pairWord rem.tail (false :: sndWord acc)

private def cappCountStep (_b : Bool) (acc u : Word) : Word :=
  let rem := fstWord acc
  let st := sndWord acc
  let curX := fstWord st
  let hitsBin := sndWord st
  if rem.isEmpty then acc
  else
    let bitW := evalB2CircuitWord (fstWord u) curX
    let hits' := if bitW.headD false then addNatB hitsBin [true] else hitsBin
    pairWord rem.tail (pairWord (incFixedWidthW curX) hits')

/-- Brute-force `CAPP` counting transducer taking `pairWord (encodeB2Circuit C) (1^{2^m})` and
returning `encodeEstOutput ((16 * b2AcceptCount C) / 2^m)` in `CorePolyTimeFn`. -/
private def cappBruteCountWord (z : Word) : Word :=
  let varW := fstWord (fstWord z).tail.tail
  let pad := sndWord z
  let initX := sndWord (varW.foldl (fun a b => zeroLenStep b a z) (pairWord varW []))
  let hitsBin := sndWord (sndWord (pad.foldl (fun a b => cappCountStep b a z)
    (pairWord pad (pairWord initX []))))
  let scaled := false :: false :: false :: false :: hitsBin
  encodeEstFromBin5 (varW.foldl (fun acc _ => acc.tail) scaled)

private theorem cappBruteCountWord_spec (C : B2Circuit) :
    decodeEstOutput
      (cappBruteCountWord (pairWord (encodeB2Circuit C) (List.replicate (2 ^ C.varCount) true))) =
      some ((16 * b2AcceptCount C) / 2 ^ C.varCount) := by
  let z := pairWord (encodeB2Circuit C) (List.replicate (2 ^ C.varCount) true)
  have hvarW : fstWord (fstWord z).tail.tail = List.replicate C.varCount true := by
    simp [z, encodeB2Circuit]
  have hzero : ∀ (xs rem out : Word), rem.length = xs.length →
      sndWord (xs.foldl (fun a b => zeroLenStep b a z) (pairWord rem out)) =
        List.replicate xs.length false ++ out := by
    intro xs; induction xs with
    | nil => intro rem out h; cases rem <;> simp at h ⊢
    | cons _ xs' ih =>
      intro rem out h; cases rem with
      | nil => simp at h
      | cons _ rs =>
        dsimp only [List.foldl]
        have hs : ∀ b, zeroLenStep b (pairWord (true :: rs) out) z = pairWord rs (false :: out) :=
          fun _ => by simp [zeroLenStep]
        have hs' : ∀ b b', zeroLenStep b (pairWord (b' :: rs) out) z = pairWord rs (false :: out) :=
          fun _ _ => by simp [zeroLenStep]
        rw [hs', ih rs (false :: out) (by simp at h; omega), List.length_cons,
          List.replicate_succ', List.append_assoc]; rfl
  have hcount : ∀ (steps k : Nat) (hitsBin : Word),
      decodeNatB (sndWord (sndWord ((List.replicate steps true).foldl (fun a b => cappCountStep b a z)
        (pairWord (List.replicate steps true) (pairWord (toBitsLSB C.varCount k) hitsBin))))) =
      decodeNatB hitsBin +
        ((List.range steps).filter (fun j => C.eval (toBitsLSB C.varCount (k + j)))).length := by
    intro steps; induction steps with
    | zero => intro k hitsBin; simp
    | succ s ih =>
      intro k hitsBin
      dsimp only [List.replicate_succ, List.foldl]
      have hs : cappCountStep true
          (pairWord (true :: List.replicate s true) (pairWord (toBitsLSB C.varCount k) hitsBin)) z =
          pairWord (List.replicate s true) (pairWord (toBitsLSB C.varCount (k + 1))
            (if C.eval (toBitsLSB C.varCount k) then addNatB hitsBin [true] else hitsBin)) := by
        dsimp only [cappCountStep]
        simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
          ↓reduceIte, List.tail_cons, z,
          evalB2CircuitWord_spec C (toBitsLSB C.varCount k) (toBitsLSB_length C.varCount k),
          List.headD_cons, incFixedWidthW_toBitsLSB]
      rw [hs, ih (k + 1)]
      have hrng : ((List.range (s + 1)).filter
          (fun j => C.eval (toBitsLSB C.varCount (k + j)))).length =
          (if C.eval (toBitsLSB C.varCount k) then 1 else 0) +
          ((List.range s).filter (fun j => C.eval (toBitsLSB C.varCount (k + 1 + j)))).length := by
        rw [List.range_succ_eq_map, List.filter_cons, List.filter_map]
        have heq : ((fun j => C.eval (toBitsLSB C.varCount (k + j))) ∘ Nat.succ) =
            (fun j => C.eval (toBitsLSB C.varCount (k + 1 + j))) := by
          funext j; dsimp only [Function.comp_def]; congr 2; omega
        rw [Nat.add_zero, heq]
        cases C.eval (toBitsLSB C.varCount k)
        · simp [List.length_map]
        · simp [List.length_map]; omega
      rw [hrng]
      cases C.eval (toBitsLSB C.varCount k) with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        have hadd := (addNatB_spec hitsBin [true]).2.1
        simp only [decodeNatB_cons, decodeNatB_nil, ↓reduceIte] at hadd; omega
  have hto0 : List.replicate C.varCount false = toBitsLSB C.varCount 0 := by
    induction C.varCount with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, toBitsLSB, ih]
  have hdrop : ∀ (xs w : Word), xs.foldl (fun acc _ => acc.tail) w = w.drop xs.length := by
    intro xs; induction xs with
    | nil => intro w; simp
    | cons _ xs' ih =>
      intro w; dsimp only [List.foldl]; rw [ih w.tail, List.length_cons]
      cases w <;> simp
  have hhits_le : b2AcceptCount C ≤ 2 ^ C.varCount :=
    le_trans (List.length_filter_le _ _) (le_of_eq (wordsOfLen_length C.varCount))
  dsimp only [cappBruteCountWord]
  change decodeEstOutput (encodeEstFromBin5 ((fstWord (fstWord z).tail.tail).foldl (fun acc _ => acc.tail)
    (false :: false :: false :: false ::
      sndWord (sndWord ((sndWord z).foldl (fun a b => cappCountStep b a z)
        (pairWord (sndWord z) (pairWord (sndWord ((fstWord (fstWord z).tail.tail).foldl
          (fun a b => zeroLenStep b a z) (pairWord (fstWord (fstWord z).tail.tail) []))) []))))))) = _
  rw [hvarW, hzero _ _ [] rfl, List.append_nil, List.length_replicate,
    show sndWord z = List.replicate (2 ^ C.varCount) true by simp [z], hto0, hdrop,
    List.length_replicate]
  have hhits : decodeNatB (sndWord (sndWord ((List.replicate (2 ^ C.varCount) true).foldl
      (fun a b => cappCountStep b a z)
      (pairWord (List.replicate (2 ^ C.varCount) true) (pairWord (toBitsLSB C.varCount 0) []))))) =
      b2AcceptCount C := by
    rw [hcount (2 ^ C.varCount) 0 []]; simp only [decodeNatB_nil, Nat.zero_add]
    exact (filter_wordsOfLen_eq_range_toBitsLSB C.varCount (fun x => C.eval x)).symm
  have hdecV : decodeNatB ((false :: false :: false :: false ::
      sndWord (sndWord ((List.replicate (2 ^ C.varCount) true).foldl
        (fun a b => cappCountStep b a z)
        (pairWord (List.replicate (2 ^ C.varCount) true)
          (pairWord (toBitsLSB C.varCount 0) []))))).drop C.varCount) =
      (16 * b2AcceptCount C) / 2 ^ C.varCount := by
    rw [decodeNatB_drop, decodeNatB_cons, decodeNatB_cons, decodeNatB_cons, decodeNatB_cons, hhits]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; congr 1; ring
  have hv_le : (16 * b2AcceptCount C) / 2 ^ C.varCount ≤ 31 := by
    have hdiv : (16 * b2AcceptCount C) / 2 ^ C.varCount ≤ 16 :=
      Nat.div_le_of_le_mul (by have := Nat.mul_le_mul_left 16 hhits_le; omega)
    omega
  rw [decodeEstOutput_encodeEstFromBin5 _ (by rw [hdecV]; exact hv_le), hdecV]

private theorem core_cappBruteCountWord : CorePolyTimeFn cappBruteCountWord := by
  have hvarW := core_fst_of (core_tailW_of (core_tailW_of core_fst))
  have hpad := core_snd
  have hacc := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hzeroStep : CorePolyTimeFn (fun p =>
      zeroLenStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem) (core_consBit_of (core_snd_of hacc) false))).of_eq fun p => by
      dsimp only [zeroLenStep]; cases (fstWord (fstWord (sndWord p))).isEmpty <;> rfl
  obtain ⟨Cv, Dv, _, hCv⟩ := core_out_bound hvarW
  have hinitX := core_snd_of (core_loopBits_bounded hvarW (core_pair hvarW (core_const [])) hzeroStep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧
      rem.length + out.length = (fstWord (fstWord u).tail.tail).length)
    (2 * Cv + 2) Dv (fun u => ⟨fstWord (fstWord u).tail.tail, [], rfl, Nat.add_zero _⟩)
    (fun u _ acc ⟨rem, out, ha, hl⟩ => by
      subst ha; have hvu := hCv u
      have h1 : 1 ≤ (u.length + 1) ^ Dv := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hbd : (pairWord rem out).length ≤ (2 * Cv + 2) * (u.length + 1) ^ Dv := by
        rw [pairWord_length]
        have : (2 * Cv + 2) * (u.length + 1) ^ Dv =
            2 * (Cv * (u.length + 1) ^ Dv) + 2 * (u.length + 1) ^ Dv := by ring
        omega
      refine ⟨hbd, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp [zeroLenStep], hl⟩
      | cons _ rs => refine ⟨rs, false :: out, by simp [zeroLenStep], ?_⟩; simp at hl ⊢; omega))
  have hst := core_snd_of hacc
  have hcurX := core_fst_of hst
  have hhits := core_snd_of hst
  have hbit := core_evalB2CircuitWord_of (core_fst_of (core_snd_of core_snd)) hcurX
  have hcountStep : CorePolyTimeFn (fun p =>
      cappCountStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem)
        (core_pair (core_incFixedWidthW_of hcurX)
          (core_ite (core_headBool_of hbit)
            (core_addNatB_of hhits (core_const [true])) hhits)))).of_eq fun p => by
      dsimp only [cappCountStep]
      cases (fstWord (fstWord (sndWord p))).isEmpty <;>
        cases (evalB2CircuitWord (fstWord (sndWord (sndWord p)))
          (fstWord (sndWord (fstWord (sndWord p))))).headD false <;> rfl
  obtain ⟨Cx, Dx, _, hCx⟩ := core_out_bound hinitX
  obtain ⟨Cp, Dp, _, hCp⟩ := core_out_bound hpad
  let Dc := max Dx Dp
  have hhitsOut := core_snd_of (core_snd_of (core_loopBits_bounded hpad
    (core_pair hpad (core_pair hinitX (core_const []))) hcountStep
    (fun u acc => ∃ rem curX hitsBin, acc = pairWord rem (pairWord curX hitsBin) ∧
      curX.length = (sndWord ((fstWord (fstWord u).tail.tail).foldl
        (fun a b => zeroLenStep b a u) (pairWord (fstWord (fstWord u).tail.tail) []))).length ∧
      2 * rem.length + hitsBin.length ≤ 2 * (sndWord u).length + 2)
    (2 * Cx + 4 * Cp + 12) Dc (fun u => ⟨sndWord u, _, [], rfl, rfl, by simp⟩)
    (fun u _ acc ⟨rem, curX, hitsBin, ha, hxl, hsum⟩ => by
      subst ha
      have hxu : (sndWord ((fstWord (fstWord u).tail.tail).foldl
          (fun a b => zeroLenStep b a u) (pairWord (fstWord (fstWord u).tail.tail) []))).length ≤
          Cx * (u.length + 1) ^ Dc :=
        le_trans (hCx u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
      have hpu : (sndWord u).length ≤ Cp * (u.length + 1) ^ Dc :=
        le_trans (hCp u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))
      have h1 : 1 ≤ (u.length + 1) ^ Dc := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hbd : (pairWord rem (pairWord curX hitsBin)).length ≤
          (2 * Cx + 4 * Cp + 12) * (u.length + 1) ^ Dc := by
        rw [pairWord_length, pairWord_length]
        have : (2 * Cx + 4 * Cp + 12) * (u.length + 1) ^ Dc =
            2 * (Cx * (u.length + 1) ^ Dc) + 4 * (Cp * (u.length + 1) ^ Dc) +
            12 * (u.length + 1) ^ Dc := by ring
        omega
      refine ⟨hbd, ?_⟩
      dsimp only [cappCountStep]; simp only [fstWord_pairWord, sndWord_pairWord]
      cases rem with
      | nil => exact ⟨[], curX, hitsBin, rfl, hxl, hsum⟩
      | cons _ rs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
        refine ⟨rs, incFixedWidthW curX, _, rfl, by rw [incFixedWidthW_length, hxl], ?_⟩
        split_ifs
        · have hadd := (addNatB_spec hitsBin [true]).2.2
          simp only [List.length_cons, List.length_nil] at hadd hsum; omega
        · simp only [List.length_cons] at hsum; omega)))
  have hscaled := core_consBit_of (core_consBit_of (core_consBit_of
    (core_consBit_of hhitsOut false) false) false) false
  obtain ⟨Cs, Ds, _, hCs⟩ := core_out_bound hscaled
  let tailStep : Bool → Word → Word → Word := fun _ acc _ => acc.tail
  have htailStep : CorePolyTimeFn (fun p =>
      tailStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    core_tailW_of (core_fst_of core_snd)
  have hvBin := core_loopBits_bounded hvarW hscaled htailStep
    (fun u acc => acc.length ≤
      (false :: false :: false :: false ::
        sndWord (sndWord ((sndWord u).foldl (fun a b => cappCountStep b a u)
          (pairWord (sndWord u) (pairWord (sndWord ((fstWord (fstWord u).tail.tail).foldl
            (fun a b => zeroLenStep b a u)
            (pairWord (fstWord (fstWord u).tail.tail) []))) []))))).length)
    Cs Ds (fun _ => le_rfl)
    (fun u _ acc hle => ⟨le_trans hle (hCs u),
      le_trans (by cases acc <;> simp [tailStep]) hle⟩)
  exact core_encodeEstFromBin5_of hvBin

private theorem exp_capp_fuel_bound {s tR mR tS mS zLen c d B : Nat}
    (hB : B = 2 ^ (20 * (s + 1))) (hz : zLen + 1 ≤ B) (htR : tR ≤ B) (hmR : mR ≤ B)
    (htS : tS ≤ 16 * tR * (mR + 1)) (hmS : mS ≤ 4 * mR + 6) :
    16 * tS * (mS + 8 + 1) + c * (zLen + 1) ^ d ≤ 2 ^ ((c + 20 * d + 80) * (s + 1)) := by
  have hB_ge : 16 ≤ B := by
    rw [hB]; exact le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by omega) (by omega))
  have hpart1 : 16 * tS * (mS + 8 + 1) ≤ 2 ^ (72 * (s + 1)) := by
    have htS_b : tS ≤ 32 * B ^ 2 := by
      have h0 : tS ≤ 16 * B * (B + 1) :=
        le_trans htS (Nat.mul_le_mul (Nat.mul_le_mul_left 16 htR) (by omega))
      clear * - h0 hB_ge; nlinarith
    have hmS_b : mS + 9 ≤ 5 * B := by clear * - hmS hmR hB_ge; omega
    have hmul : 16 * tS * (mS + 9) ≤ 16 * (32 * B ^ 2) * (5 * B) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 16 htS_b) hmS_b
    have h1 : 16 * (32 * B ^ 2) * (5 * B) ≤ 2 ^ 12 * B ^ 3 := by
      have h2560 : 16 * (32 * B ^ 2) * (5 * B) = 2560 * B ^ 3 := by ring
      rw [h2560]; exact Nat.mul_le_mul_right (B ^ 3) (by decide)
    have h3 : 2 ^ 12 * B ^ 3 = 2 ^ (60 * (s + 1) + 12) := by
      rw [hB, ← Nat.pow_mul, Nat.mul_comm (2 ^ 12), ← Nat.pow_add]; congr 1; omega
    exact le_trans hmul (le_trans h1 (by rw [h3]; exact Nat.pow_le_pow_right (by omega) (by omega)))
  have hpart2 : c * (zLen + 1) ^ d ≤ 2 ^ ((c + 20 * d) * (s + 1)) := by
    have hc : c ≤ 2 ^ c := le_of_lt (Nat.lt_pow_self (by decide : 1 < 2))
    have hp : (zLen + 1) ^ d ≤ B ^ d := Nat.pow_le_pow_left hz d
    calc c * (zLen + 1) ^ d ≤ 2 ^ c * B ^ d := Nat.mul_le_mul hc hp
      _ = 2 ^ (c + 20 * (s + 1) * d) := by rw [hB, ← Nat.pow_mul, ← Nat.pow_add]
      _ ≤ 2 ^ ((c + 20 * d) * (s + 1)) := by
          refine Nat.pow_le_pow_right (by omega) ?_
          have hring : (c + 20 * d) * (s + 1) = c * (s + 1) + 20 * (s + 1) * d := by ring
          have hle : c ≤ c * (s + 1) := Nat.le_mul_of_pos_right c (Nat.succ_pos s)
          clear * - hring hle; omega
  let cExp := c + 20 * d + 80
  have h1 : 2 ^ (72 * (s + 1)) ≤ 2 ^ ((cExp - 1) * (s + 1)) :=
    Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by dsimp [cExp]; omega))
  have h2 : 2 ^ ((c + 20 * d) * (s + 1)) ≤ 2 ^ ((cExp - 1) * (s + 1)) :=
    Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by dsimp [cExp]; omega))
  have h3 : 2 * 2 ^ ((cExp - 1) * (s + 1)) ≤ 2 ^ (cExp * (s + 1)) := by
    rw [← Nat.pow_succ']
    refine Nat.pow_le_pow_right (by omega) ?_
    have hc1 : cExp = (cExp - 1) + 1 := by dsimp [cExp]
    have hsub : (cExp - 1) * (s + 1) + (s + 1) = cExp * (s + 1) := by
      calc (cExp - 1) * (s + 1) + (s + 1) = ((cExp - 1) + 1) * (s + 1) := by ring
        _ = cExp * (s + 1) := by rw [← hc1]
    clear * - hsub; omega
  dsimp only [cExp] at h1 h2 h3
  clear * - hpart1 hpart2 h1 h2 h3; omega

/-- **Physical Exponential-Time `ClockedAADetCAPPEstimator` Inhabitedness
(`clocked_aaDetCAPP_exp_inhabited`):** There exists an explicit exponential clock constant `cExp`
such that `ClockedAADetCAPPEstimator (fun s => 2 ^ (cExp * (s + 1)))` is constructively inhabited
by a genuine physical `BinaryMachine.Program` enumerating all `2 ^ C.varCount` circuit inputs. -/
theorem clocked_aaDetCAPP_exp_inhabited :
    ∃ cExp : Nat, Nonempty (ClockedAADetCAPPEstimator (fun s => 2 ^ (cExp * (s + 1)))) := by
  obtain ⟨wCount⟩ := (corePolyTimeFn_iff_bmPolyTimeFn _).mp core_cappBruteCountWord
  let prog : PNP.BinaryMachine.Program := composeSProgBM (compileRProg expPadPrefixR) wCount.prog
  let cExp := wCount.coeff + 20 * wCount.deg + 80
  refine ⟨cExp, ⟨{
    prog := prog
    scale := 16
    scale_pos := by omega
    threshold := 0
    accurate := fun C hwf hv _ => by
      let w := encodeB2Circuit C
      let pad := List.replicate (2 ^ C.varCount) true
      let z := pairWord w pad
      have hw_form : ∃ tail : Word,
          w = false :: false :: List.replicate C.varCount true ++ false :: tail :=
        ⟨List.replicate C.varCount true ++
          pairWord (encodeB2Gates C.gates) (encodeB2Out C.out), by
          simp [w, encodeB2Circuit, pairWord, PNP.SATCertificate.unary, List.append_assoc]⟩
      obtain ⟨tail, hwtail⟩ := hw_form
      have hrrun := expPadPrefixR_run C.varCount tail
      dsimp only at hrrun; rw [← hwtail] at hrrun
      obtain ⟨tR, mR, htR, hmR, hrr⟩ := hrrun
      obtain ⟨tS, mS, htS, hmS, hrS⟩ := compileRProg_runs hrr
      have hrS' : SRuns (compileRProg expPadPrefixR) (initSState 7 w) tS mS (initSState 7 z) := by
        convert hrS using 1 <;> (funext i; fin_cases i <;> rfl)
      have hstep2 := wCount.spec z
      have hcomp := evalTransducer_composeSProgBM (compileRProg expPadPrefixR) wCount.prog
        hrS' rfl (fun j hj => by simp [initSState, hj]) hstep2
      set s := C.size
      have hpow_var : 2 ^ C.varCount ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hv
      have hclog_le : Nat.clog 2 (C.size + 2) ≤ s + 2 :=
        (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
          (le_of_lt (Nat.lt_pow_self (a := 2) (n := s + 2) (by decide)))
      have hwlen : w.length ≤ 30 * (s + 1) * (s + 4) :=
        le_trans (encodeB2Circuit_length_le C hwf hv) (Nat.mul_le_mul_left _ (by omega))
      have hsq_exp : (s + 4) * (s + 4) ≤ 2 ^ (2 * (s + 4)) := by
        have h1 : s + 4 ≤ 2 ^ (s + 4) := le_of_lt (Nat.lt_pow_self (by decide : 1 < 2))
        calc (s + 4) * (s + 4) ≤ 2 ^ (s + 4) * 2 ^ (s + 4) := Nat.mul_le_mul h1 h1
          _ = 2 ^ (2 * (s + 4)) := by rw [← Nat.pow_add]; congr 1; omega
      have hw_pow : w.length ≤ 32 * 2 ^ (2 * (s + 4)) := by
        have : 30 * (s + 1) * (s + 4) ≤ 32 * ((s + 4) * (s + 4)) := by nlinarith
        nlinarith
      have h2a : 2 ^ (2 * (s + 4)) ≤ 2 ^ (20 * (s + 1) - 8) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h2b : 2 ^ s ≤ 2 ^ (20 * (s + 1) - 8) := Nat.pow_le_pow_right (by omega) (by omega)
      have hs_le : s ≤ 2 ^ (20 * (s + 1) - 8) :=
        le_trans (le_of_lt (Nat.lt_pow_self (by decide : 1 < 2))) h2b
      have hB_split : 2 ^ (20 * (s + 1)) = 256 * 2 ^ (20 * (s + 1) - 8) := by
        rw [show 20 * (s + 1) = (20 * (s + 1) - 8) + 8 by omega, Nat.pow_add, Nat.mul_comm]; rfl
      have hpos8 : 1 ≤ 2 ^ (20 * (s + 1) - 8) := Nat.one_le_two_pow
      have hzlen : z.length + 1 ≤ 2 ^ (20 * (s + 1)) := by
        have hz1 : z.length = 2 * w.length + 1 + 2 ^ C.varCount := by
          simp only [z, pairWord_length, pad, List.length_replicate]; omega
        clear * - hz1 hw_pow hpow_var h2a h2b hB_split hpos8; omega
      have htR_le : tR ≤ 2 ^ (20 * (s + 1)) := by
        clear * - htR hv hw_pow h2a hs_le hB_split hpos8; omega
      have hmR_le : mR ≤ 2 ^ (20 * (s + 1)) := by
        clear * - hmR hw_pow hpow_var h2a h2b hB_split hpos8; omega
      have hfuel := exp_capp_fuel_bound (s := s) (c := wCount.coeff) (d := wCount.deg)
        rfl hzlen htR_le hmR_le htS hmS
      have hev := evalTransducer_mono_fuel hfuel hcomp
      set v := (16 * b2AcceptCount C) / 2 ^ C.varCount with hv_def
      refine ⟨cappBruteCountWord z, v, hev, cappBruteCountWord_spec C, ?_⟩
      have hdiv := Nat.div_add_mod (16 * b2AcceptCount C) (2 ^ C.varCount)
      rw [← hv_def] at hdiv
      have hmod := Nat.mod_lt (16 * b2AcceptCount C) (Nat.two_pow_pos C.varCount)
      have hdiff : ((v : Int) * (2 ^ C.varCount : Nat) - (b2AcceptCount C : Int) * (16 : Nat)) =
          -((16 * b2AcceptCount C % 2 ^ C.varCount : Nat) : Int) := by
        have hnat : v * 2 ^ C.varCount + 16 * b2AcceptCount C % 2 ^ C.varCount =
            b2AcceptCount C * 16 := by
          have hm1 : 2 ^ C.varCount * v = v * 2 ^ C.varCount := Nat.mul_comm _ _
          have hm2 : 16 * b2AcceptCount C = b2AcceptCount C * 16 := Nat.mul_comm _ _
          clear * - hdiv hm1 hm2; omega
        have hint : ((v * 2 ^ C.varCount + 16 * b2AcceptCount C % 2 ^ C.varCount : Nat) : Int) =
            ((b2AcceptCount C * 16 : Nat) : Int) := by exact_mod_cast hnat
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at hint
        linarith
      rw [hdiff, Int.natAbs_neg, Int.natAbs_natCast]
      clear * - hmod; omega
  }⟩⟩

/-- **Physical Exponential-Time `ClockedIODetCAPPEstimator` Inhabitedness
(`clocked_ioDetCAPP_exp_inhabited`):** Immediate corollary of `clocked_aaDetCAPP_exp_inhabited`
via `clockedAADetCAPP_implies_ioDetCAPP`. -/
theorem clocked_ioDetCAPP_exp_inhabited :
    ∃ cExp : Nat, Nonempty (ClockedIODetCAPPEstimator (fun s => 2 ^ (cExp * (s + 1)))) := by
  obtain ⟨cExp, ⟨E⟩⟩ := clocked_aaDetCAPP_exp_inhabited
  exact ⟨cExp, clockedAADetCAPP_implies_ioDetCAPP E⟩

end PNP.ClockedDerandCRTYAndLiuPassRepair
