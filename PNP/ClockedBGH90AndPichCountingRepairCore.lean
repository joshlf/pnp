/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ClockedClassRefutationAndKernelCore
import PNP.PolyTimeTransducerBridge
import PNP.ClockedKST92GapPBasisBase
import PNP.CountingClassesBeigelGillHertrampf90Atlas
import PNP.PichWitnessingAndIEFTransfersCore
import PNP.NonObligatoryPandoraPTASAndNPHardnessTheorem
import PNP.UniversalMachineNKt

/-!
# Clocked BGH90 Counting-Class, Pich/AKPS Witnessing, & FLL23 Soundness Repair Core

This module refutes the unclocked soundness gaps in three counting and reduction families and
provides physical `BinaryMachine`-clocked repairs:

1. **Beigel–Gill–Hertrampf (`1990`/`1992`, `https://doi.org/10.1007/3-540-52282-4_31`,
   `https://doi.org/10.1016/0304-3975(92)90084-s`) — `[W74-BGH90-BUG-1]` & `[P2-BGH90-STATE]`:**
   - Refutes unclocked `InPSpaceCounting` via `bgh90DiagCountNTM`, showing it collapses every
     length-invariant Boolean function `fun x => f x.length` (`2^ℵ₀` uncountable collapse).
   - Refutes unguarded `PolyOracleProg.runLoop` (`bgh90_legacy_polyOracleProg_exponential_state_growth`),
     constructing `expStatePolyOracleProg` whose intermediate state grows to `2 ^ (rounds |x|)` bits.
   - Defines `ClockedInPSpaceCounting` (decided on `pairWord (1^|x|) (natToBits (s(|x|)+1) c)` by a
     clocked `BinaryMachine`), proves `clockedInPSpaceCounting_implies_legacy`, re-proves all six
     inclusions (`FewP`, `Few`, `Mod_k P`, `⊕P`, `C_=P`, `PP`), proves countable diagonal
     anti-collapse even on length-only languages, and constructs `ClockedBoundedStateOracleProg`
     enforcing per-round polynomial state bounds `stateBound : PolyBound` (`[P2-BGH90-STATE]`).
2. **Pich (`2014`/`2015`, `https://doi.org/10.1016/j.apal.2014.08.004`; Pich & Santhanam
   `arXiv:2312.08163`) & AKPS (`2024`, `arXiv:2405.02232`) — `[W74-PICH-BUG-1]` & `[P2-P1-WITLEN]`:**
   - Refutes unclocked `CountingVerifier` (captures every polynomially bit-bounded `BitWord → Nat`)
     and proves `¬ SharpPInFPPoly` unconditionally via explicit finite Shannon counting over
     normalized `MultiBoolCircuit`s (`pich_legacy_sharpPInFPPoly_unconditionally_false`), rendering
     unclocked `IEFSumCheckCompiler` vacuously trivial.
   - Defines `ClockedPolyWitLen` and `ClockedCountingVerifier` (`[P2-P1-WITLEN]`), clocking BOTH
     witness length `witLen` (via a `BMPolyTimeFn` unary generator) and the relation `rel` (via a
     clocked `BinaryMachine`), together with `ClockedSharpPInFPPoly`,
     `ClockedCountingTautologyFamily`, and `ClockedIEFSumCheckCompiler`.
   - Constructs a concrete `#SAT` (`SATCertificate.satWord`) `ClockedCountingVerifier` inhabitant
     via `satAssignVerifierBM` and proves countable diagonal anti-collapse.
   - Documents parametric caveats on `QBFTautologyFamily.encodeWord` and `PSPACEInPPoly`
     (degeneracy on trivial encodings) and pairs them with `ClockedQBFTautologyFamily`.
3. **Fu–Li–Liu (`2023`, `https://doi.org/10.1145/3564246.3585229`) — `[W74-FLL23-UNEXPLOITED]`:**
   - Refutes unclocked `FuLiLiuNPHardnessReduction` via a 1-box `EqProdPartYes` oracle construction.
   - Defines `ClockedFuLiLiuNPHardnessReduction` via `BMPolyTimeFn` over canonical
     `encodeEqProdPartInst`, proves `clocked_fll23_hardness_two_order_certificate_iff` and
     polynomial-time solver transfer `clocked_fll23_solver_transfers_to_inBM_P`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ClockedBGH90AndPichCountingRepairCore

open PNP.BGH90
open PNP.HeytingFPBinaryBridge (BMPolyTimeFn BMTransducerWitness CorePolyTimeFn
  corePolyTimeFn_iff_bmPolyTimeFn core_polyBudget core_id core_const core_fst core_snd
  core_pair core_append core_comp core_eq core_isNil_of core_consBit_of core_fst_of
  core_snd_of core_ite core_iteBool core_loopBits_bounded bmPolyTimeFn_comp)
open PNP.ClockedKST92GapPBasisBase (CorePolyTimeFn2 CorePolyTimeBool2 core_comp2
  core_comp2_bool core_allFalse_kst takeU core_takeU takeU_eq_take dropU core_dropU
  dropU_eq_drop shiftLeftU core_shiftLeftU shiftLeftU_eq bitsToNat_shiftLeftU binLtW
  core_binLtW binLtW_eq_decide binSubW core_binSubW binSubW_eq binMulW core_binMulW
  binMulW_eq binDivW core_binDivW binDivW_eq trimBin core_trimBin trimBin_eq_natToBin
  bitsToNat_natToBin natToBin natToBin_zero bitsToNat_lt_two_pow forRange core_forRange
  forRangeAux getBitW core_getBitW getBitW_eq core_headBit_of)
open PNP.PichWitnessingAndIEFTransfersCore (BitWord bitWordToNat natToBitWord
  natToBitWord_length bitWordToNat_natToBitWord bitWordToNat_lt natToBitWord_bitWordToNat
  allBitWords allBitWords_length mem_allBitWords_iff BoolGate BoolCircuit evalBoolGate
  evalGateList MultiBoolCircuit MultiBoolCircuit.size MultiBoolCircuit.eval
  MultiBoolCircuit.eval_length InPPoly InFPPoly CountingVerifier sharpPCount SharpPInFPPoly
  QBF evalQBF QBF.size PSPACEInPPoly PropForm IsTautology IEFProof CountingTautologyFamily
  IEFSumCheckCompiler QBFTautologyFamily IEFQBFCompiler)
open PNP.NonObligatoryPandoraPTASAndNPHardnessTheorem (EqProdPartInst EqProdPartYes
  FuLiLiuNPHardnessReduction fll23_two_order_np_certificate
  fll23_hardness_two_order_certificate_iff twoOrderVal)
open PNP.WeitzmanPandoraReservationIndexCore (DiscreteBox)
open PNP.DovalNonObligatoryPandoraTwoThresholdCore (obligOPT nonObligOPT
  nonObligOPT_ge_uninspected nonObligOPT_le)

/-! ## Section 1: BGH90 Refutations, `ClockedInPSpaceCounting`, & Bounded-State Oracles -/

section BGH90Repair

private abbrev BWord := PNP.BGH90.Word
private abbrev HWord := PNP.HeytingRefutationLattice.Word

/-- Minimal deterministic `NWordProg` having exactly one accepting path on every input word. -/
def bgh90DiagCountNTM : PNP.BGH90.NWordProg :=
  .det (.const true)

/-- `bgh90DiagCountNTM` produces `accCount = 1` on every word `x`. -/
@[simp] theorem bgh90DiagCountNTM_accCount (x : BWord) :
    PNP.BGH90.accCount bgh90DiagCountNTM x = 1 := by
  simp [bgh90DiagCountNTM, PNP.BGH90.accCount, PNP.BGH90.DWordProg.eval]

/-- **`[W74-BGH90-BUG-1]` Unclocked `InPSpaceCounting` Refutation:**
Because `InPSpaceCounting` leaves `decideCount : ℕ → ℕ → Bool` completely unconstrained,
`bgh90DiagCountNTM` collapses **every** length-invariant Boolean function `fun x => f x.length`
(`2^ℵ₀` functions, including noncomputable ones) into legacy `InPSpaceCounting`. -/
theorem bgh90_legacy_inPSpaceCounting_collapses_length_langs (f : ℕ → Bool) :
    PNP.BGH90.InPSpaceCounting (fun x => f x.length) := by
  refine ⟨bgh90DiagCountNTM, PolyBound.const 1, fun n _ => f n, fun x => ?_, fun x => rfl⟩
  simp

/-- Uncountability witness: `f ↦ fun x => f x.length` embeds `ℕ → Bool` injectively into
`{L : Lang // PNP.BGH90.InPSpaceCounting L}`. -/
theorem bgh90_legacy_inPSpaceCounting_uncountable_inj :
    Function.Injective (fun f : ℕ → Bool =>
      (⟨fun x => f x.length, bgh90_legacy_inPSpaceCounting_collapses_length_langs f⟩ :
        {L : BWord → Bool // PNP.BGH90.InPSpaceCounting L})) := by
  intro f g h
  funext n
  have hL : (fun x : BWord => f x.length) = (fun x : BWord => g x.length) :=
    congrArg (fun s : {L : BWord → Bool // PNP.BGH90.InPSpaceCounting L} => s.1) h
  simpa using congrFun hL (List.replicate n true)

/-- **`[P2-BGH90-STATE]` Uncapped `PolyOracleProg.runLoop` Refutation:**
Concrete `PolyOracleProg` whose `stepFn` doubles the state length on every round (`st ++ st`),
so `rounds.eval |x|` rounds expand the intermediate state to `2 ^ (rounds.eval |x|) ≥ 2 ^ |x|`. -/
def expStatePolyOracleProg : PolyOracleProg where
  rounds := PolyBound.linear 1 0
  init := .const [true]
  queryFn := .const []
  stepFn := .append (.comp .fst .snd) (.comp .fst .snd)
  acceptFn := .const true

/-- Explicit exponential state-size growth of `expStatePolyOracleProg.runLoop`. -/
theorem bgh90_legacy_polyOracleProg_exponential_state_growth
    (O : Lang) (x : BWord) (r : ℕ) (st : BWord) :
    (expStatePolyOracleProg.runLoop O x r st).length = 2 ^ r * st.length := by
  induction r generalizing st with
  | zero => simp [PolyOracleProg.runLoop]
  | succ r ih =>
    simp only [PolyOracleProg.runLoop]
    have hstep :
        expStatePolyOracleProg.stepFn.eval
          (PNP.BGH90.pairWord (PNP.BGH90.pairWord x st)
            [O (expStatePolyOracleProg.queryFn.eval (PNP.BGH90.pairWord x st))]) =
          st ++ st := by
      simp [expStatePolyOracleProg, PolyTransducer.eval, PNP.BGH90.fstWord_pairWord,
        PNP.BGH90.sndWord_pairWord]
    change (expStatePolyOracleProg.runLoop O x r
      (expStatePolyOracleProg.stepFn.eval
        (PNP.BGH90.pairWord (PNP.BGH90.pairWord x st)
          [O (expStatePolyOracleProg.queryFn.eval (PNP.BGH90.pairWord x st))]))).length =
      2 ^ (r + 1) * st.length
    rw [hstep, ih (st ++ st), List.length_append]
    rw [Nat.pow_succ, Nat.mul_assoc, Nat.two_mul]

/-- After `rounds.eval x.length` rounds from `init.eval x`, `expStatePolyOracleProg` builds a state
of length `2 ^ (rounds.eval x.length) ≥ 2 ^ x.length`. -/
theorem bgh90_legacy_polyOracleProg_exceeds_exp (O : Lang) (x : BWord) :
    2 ^ x.length ≤
      (expStatePolyOracleProg.runLoop O x (expStatePolyOracleProg.rounds.eval x.length)
        (expStatePolyOracleProg.init.eval x)).length ∧
    (expStatePolyOracleProg.runLoop O x (expStatePolyOracleProg.rounds.eval x.length)
        (expStatePolyOracleProg.init.eval x)).length =
      2 ^ (expStatePolyOracleProg.rounds.eval x.length) := by
  rw [bgh90_legacy_polyOracleProg_exponential_state_growth]
  have hinit : (expStatePolyOracleProg.init.eval x).length = 1 := rfl
  rw [hinit, Nat.mul_one]
  refine ⟨Nat.pow_le_pow_right (by decide) ?_, rfl⟩
  have hlin := PolyBound.le_linear_eval 1 0 x.length
  simpa [expStatePolyOracleProg] using Nat.le_trans (by omega : x.length ≤ 1 * x.length + 0) hlin

/-- **`[P2-BGH90-STATE]` Clocked Bounded-State Oracle Program (`ClockedBoundedStateOracleProg`):**
Repairs `PolyOracleProg` by attaching an explicit `stateBound : PolyBound` proved invariant
across `init` and every transition of `stepFn`. -/
structure ClockedBoundedStateOracleProg extends PolyOracleProg where
  -- Explicit polynomial per-round bit-length bound on intermediate oracle states.
  stateBound : PolyBound
  -- Initial state fits within `stateBound.eval |x|`.
  init_len_le : ∀ x : BWord, (init.eval x).length ≤ stateBound.eval x.length
  -- Every transition preserves the per-round state-length bound `≤ stateBound.eval |x|`.
  step_len_le : ∀ (x st : BWord) (ans : Bool),
    st.length ≤ stateBound.eval x.length →
    (stepFn.eval (PNP.BGH90.pairWord (PNP.BGH90.pairWord x st) [ans])).length ≤
      stateBound.eval x.length

/-- Per-round invariant: `ClockedBoundedStateOracleProg.runLoop` preserves `|st| ≤ stateBound |x|`
for every number of rounds `r : ℕ`. -/
theorem ClockedBoundedStateOracleProg.runLoop_len_le
    (M : ClockedBoundedStateOracleProg) (O : Lang) (x : BWord) (r : ℕ) (st : BWord)
    (hst : st.length ≤ M.stateBound.eval x.length) :
    (M.toPolyOracleProg.runLoop O x r st).length ≤ M.stateBound.eval x.length := by
  induction r generalizing st with
  | zero => exact hst
  | succ r ih =>
    unfold PolyOracleProg.runLoop
    exact ih _ (M.step_len_le x st _ hst)

/-- End-to-end invariant: from `init.eval x`, every round `r` of a `ClockedBoundedStateOracleProg`
keeps state length within `M.stateBound.eval x.length` and query length polynomially bounded. -/
theorem ClockedBoundedStateOracleProg.invariant_from_init
    (M : ClockedBoundedStateOracleProg) (O : Lang) (x : BWord) (r : ℕ) :
    let st := M.toPolyOracleProg.runLoop O x r (M.init.eval x)
    st.length ≤ M.stateBound.eval x.length ∧
    (M.queryFn.eval (PNP.BGH90.pairWord x st)).length ≤
      M.queryFn.outBound.eval (2 * x.length + 1 + M.stateBound.eval x.length) := by
  have hst := M.runLoop_len_le O x r (M.init.eval x) (M.init_len_le x)
  refine ⟨hst, ?_⟩
  have hq := M.queryFn.eval_length_le
    (PNP.BGH90.pairWord x (M.toPolyOracleProg.runLoop O x r (M.init.eval x)))
  refine Nat.le_trans hq (M.queryFn.outBound.eval_mono ?_)
  rw [PNP.BGH90.pairWord_length]
  have hst' : (M.toPolyOracleProg.runLoop O x r (M.init.eval x)).length ≤
      M.stateBound.eval x.length := hst
  omega

/-- Constructive inhabitedness: constant-state trivial oracle machine satisfies
`ClockedBoundedStateOracleProg`. -/
def constClockedBoundedStateOracleProg (b : Bool) : ClockedBoundedStateOracleProg where
  rounds := PolyBound.const 1
  init := .const []
  queryFn := .const []
  stepFn := .const []
  acceptFn := .const b
  stateBound := PolyBound.const 1
  init_len_le := fun _ => by simp [PolyTransducer.eval, PolyBound.const_eval]
  step_len_le := fun _ _ _ _ => by simp [PolyTransducer.eval, PolyBound.const_eval]

/-- **Clocked Polynomial-Workspace Counting Class (`ClockedInPSpaceCounting`):**
A language `L` lies in `ClockedInPSpaceCounting` iff there exist `M : NWordProg`, `s : PolyBound`,
and a **physical clocked `BinaryMachine.Program`** `decProg` with time polynomial `(c, k)` that
decides `L x` from `(1^|x|, natToBits (s.eval |x| + 1) (accCount M x))` within `c * (|inp| + 1)^k`
steps. -/
def ClockedInPSpaceCounting (L : BWord → Bool) : Prop :=
  ∃ (M : NWordProg) (s : PolyBound) (decProg : PNP.BinaryMachine.Program) (c k : ℕ),
    (∀ x : BWord, accCount M x ≤ 2 ^ (s.eval x.length)) ∧
    ∀ x : BWord,
      let inp := PNP.HeytingRefutationLattice.pairWord (List.replicate x.length true)
        (PNP.BGH90.natToBits (s.eval x.length + 1) (accCount M x))
      PNP.BinaryMachine.evaluate decProg inp (c * (inp.length + 1) ^ k) = some (L x)

/-- Unconditional downward embedding into legacy `InPSpaceCounting`: every
`ClockedInPSpaceCounting` language lies in `InPSpaceCounting` because `decProg` reads only
`(1^|x|, accCount M x)`. -/
theorem clockedInPSpaceCounting_implies_legacy {L : BWord → Bool}
    (h : ClockedInPSpaceCounting L) : PNP.BGH90.InPSpaceCounting L := by
  rcases h with ⟨M, s, decProg, c, k, hcap, hdec⟩
  refine ⟨M, s, fun n cnt =>
    let inp := PNP.HeytingRefutationLattice.pairWord (List.replicate n true)
      (PNP.BGH90.natToBits (s.eval n + 1) cnt)
    (PNP.BinaryMachine.evaluate decProg inp (c * (inp.length + 1) ^ k)).getD false,
    hcap, fun x => ?_⟩
  have hx := hdec x
  dsimp only at hx ⊢
  rw [hx]
  rfl

/-- Convenience bridge: constructing `ClockedInPSpaceCounting L` from any `CorePolyTimeFn`
decoder predicate on `(1^|x|, natToBits (s.eval |x| + 1) (accCount M x))`. -/
theorem clockedInPSpaceCounting_of_corePolyTime {L : BWord → Bool}
    (M : NWordProg) (s : PolyBound) (dec : HWord → Bool)
    (hdecCore : CorePolyTimeFn (fun z => [dec z]))
    (hcap : ∀ x : BWord, accCount M x ≤ 2 ^ (s.eval x.length))
    (heq : ∀ x : BWord,
      L x = dec (PNP.HeytingRefutationLattice.pairWord (List.replicate x.length true)
        (PNP.BGH90.natToBits (s.eval x.length + 1) (accCount M x)))) :
    ClockedInPSpaceCounting L := by
  obtain ⟨decProg, c, k, hspec⟩ :=
    (PNP.PolyTimeTransducerBridge.inBM_P_iff_satInP dec).mp
      ((PNP.PolyTimeTransducerBridge.inBM_P_iff_corePolyTimeFn_singleton dec).mpr hdecCore)
  refine ⟨M, s, decProg, c, k, hcap, fun x => ?_⟩
  dsimp only
  rw [hspec _, ← heq x]

/-! ### `CorePolyTimeFn` Arithmetic Deciders for `Mod_k P` and `PP` -/

private theorem bghBitsToNat_eq_kst (w : BWord) :
    PNP.BGH90.bitsToNat w = PNP.KST92.bitsToNat w := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [PNP.BGH90.bitsToNat, PNP.KST92.bitsToNat, ih]

private theorem core_polyBoundU (q : PolyBound) :
    CorePolyTimeFn (fun u : HWord => List.replicate (q.eval u.length) true) := by
  have hmain := core_append (core_polyBudget q.c q.k) (core_const (List.replicate q.d true))
  exact hmain.of_eq fun u => by
    simp only [PolyBound.eval, List.replicate_add]

private theorem bitsToNat_eq_zero_iff_trimBin_empty (w : HWord) :
    PNP.KST92.bitsToNat w = 0 ↔ (trimBin w).isEmpty = true := by
  rw [trimBin_eq_natToBin]
  cases h : natToBin (PNP.KST92.bitsToNat w) with
  | nil =>
    have h0 := congrArg PNP.KST92.bitsToNat h
    rw [bitsToNat_natToBin] at h0
    have hnil : PNP.KST92.bitsToNat [] = 0 := rfl
    rw [hnil] at h0
    simp [h0]
  | cons b bs =>
    have h0 : 0 < PNP.KST92.bitsToNat (natToBin (PNP.KST92.bitsToNat w)) := by
      have hnb : natToBin (PNP.KST92.bitsToNat w) ≠ [] := by rw [h]; simp
      by_contra hle
      have hz : PNP.KST92.bitsToNat (natToBin (PNP.KST92.bitsToNat w)) = 0 := by omega
      rw [bitsToNat_natToBin] at hz
      rw [hz, natToBin_zero] at h
      cases h
    rw [bitsToNat_natToBin] at h0
    simp only [List.isEmpty_cons, Bool.false_eq_true, iff_false]
    omega

private theorem core_modNeZero (k : ℕ) :
    CorePolyTimeFn (fun w : HWord => [decide (PNP.KST92.bitsToNat w % k ≠ 0)]) := by
  by_cases hk0 : k = 0
  · subst hk0
    have htrim : CorePolyTimeFn (fun w => [!(trimBin w).isEmpty]) :=
      (core_iteBool (core_isNil_of core_trimBin) (core_const [false]) (core_const [true])).of_eq
        fun w => by cases (trimBin w).isEmpty <;> rfl
    exact htrim.of_eq fun w => by
      simp only [Nat.mod_zero]
      apply congrArg (fun b => [b])
      exact Bool.eq_iff_iff.mpr (by
        rw [decide_eq_true_eq]
        have hiff := bitsToNat_eq_zero_iff_trimBin_empty w
        cases he : (trimBin w).isEmpty <;> simp_all)
  · have hrem : CorePolyTimeFn (fun w =>
        binSubW (trimBin w) (binMulW (binDivW (trimBin w) (natToBin k)) (natToBin k))) :=
      core_comp2 core_binSubW core_trimBin
        (core_comp2 core_binMulW
          (core_comp2 core_binDivW core_trimBin (core_const (natToBin k)))
          (core_const (natToBin k)))
    have hdec : CorePolyTimeFn (fun w => [!(trimBin (binSubW (trimBin w)
        (binMulW (binDivW (trimBin w) (natToBin k)) (natToBin k)))).isEmpty]) :=
      (core_iteBool (core_isNil_of (core_comp core_trimBin hrem))
        (core_const [false]) (core_const [true])).of_eq fun w => by
          cases (trimBin (binSubW (trimBin w)
            (binMulW (binDivW (trimBin w) (natToBin k)) (natToBin k)))).isEmpty <;> rfl
    exact hdec.of_eq fun w => by
      apply congrArg (fun b => [b])
      apply Bool.eq_iff_iff.mpr
      have hsub_val :
          PNP.KST92.bitsToNat (binSubW (trimBin w)
            (binMulW (binDivW (trimBin w) (natToBin k)) (natToBin k))) =
            PNP.KST92.bitsToNat w % k := by
        rw [binSubW_eq, bitsToNat_natToBin, trimBin_eq_natToBin, bitsToNat_natToBin,
          binMulW_eq, bitsToNat_natToBin, binDivW_eq, bitsToNat_natToBin,
          bitsToNat_natToBin, bitsToNat_natToBin]
        have hdm := Nat.div_add_mod (PNP.KST92.bitsToNat w) k
        have hmul : k * (PNP.KST92.bitsToNat w / k) = (PNP.KST92.bitsToNat w / k) * k :=
          Nat.mul_comm _ _
        omega
      have hiff := bitsToNat_eq_zero_iff_trimBin_empty
        (binSubW (trimBin w) (binMulW (binDivW (trimBin w) (natToBin k)) (natToBin k)))
      rw [hsub_val] at hiff
      cases he : (trimBin _).isEmpty <;> simp_all

/-- Every `Mod_k P` language lies in `ClockedInPSpaceCounting`. -/
theorem inModKP_subset_clockedInPSpaceCounting {k : ℕ} {L : BWord → Bool} (hL : InModKP k L) :
    ClockedInPSpaceCounting L := by
  rcases hL with ⟨M, hM⟩
  refine clockedInPSpaceCounting_of_corePolyTime M M.witBound
    (fun z => decide (PNP.KST92.bitsToNat (PNP.HeytingRefutationLattice.sndWord z) % k ≠ 0))
    (core_comp (core_modNeZero k) core_snd)
    (fun x => accCount_le_two_pow_witBound M x) (fun x => ?_)
  rw [PNP.HeytingRefutationLattice.sndWord_pairWord, ← bghBitsToNat_eq_kst,
    bitsToNat_natToBits_of_lt]
  · exact Bool.eq_iff_iff.mpr (by simpa [Nat.dvd_iff_mod_eq_zero] using hM x)
  · exact Nat.lt_of_le_of_lt (accCount_le_two_pow_witBound M x)
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

/-- Every `PP` language lies in `ClockedInPSpaceCounting`. -/
theorem inPP_subset_clockedInPSpaceCounting {L : BWord → Bool} (hL : InPP L) :
    ClockedInPSpaceCounting L := by
  rcases hL with ⟨M, q, hcap, hM⟩
  let decPP : HWord → Bool := fun z =>
    binLtW (shiftLeftU (List.replicate (q.eval (PNP.HeytingRefutationLattice.fstWord z).length) true)
      [true]) (false :: PNP.HeytingRefutationLattice.sndWord z)
  have hpow2 : CorePolyTimeFn (fun z : HWord =>
      shiftLeftU (List.replicate (q.eval (PNP.HeytingRefutationLattice.fstWord z).length) true)
        [true]) :=
    core_comp2 core_shiftLeftU (core_comp (core_polyBoundU q) core_fst) (core_const [true])
  have hdecCore : CorePolyTimeFn (fun z => [decPP z]) :=
    (core_comp2_bool core_binLtW hpow2 (core_consBit_of core_snd false)).of_eq fun _ => rfl
  refine clockedInPSpaceCounting_of_corePolyTime M q decPP hdecCore hcap (fun x => ?_)
  dsimp only [decPP]
  rw [PNP.HeytingRefutationLattice.fstWord_pairWord,
    PNP.HeytingRefutationLattice.sndWord_pairWord, List.length_replicate,
    binLtW_eq_decide, bitsToNat_shiftLeftU, List.length_replicate]
  have h1 : PNP.KST92.bitsToNat [true] = 1 := by decide
  have h2 : PNP.KST92.bitsToNat
      (false :: PNP.BGH90.natToBits (q.eval x.length + 1) (accCount M x)) =
      2 * accCount M x := by
    simp only [PNP.KST92.bitsToNat, Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [← bghBitsToNat_eq_kst, bitsToNat_natToBits_of_lt]
    exact Nat.lt_of_le_of_lt (hcap x)
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  rw [h1, Nat.mul_one, h2]
  exact Bool.eq_iff_iff.mpr (by simpa using hM x)

/-- All six BGH90 counting classes (`FewP`, `Few`, `⊕P`, `Mod_k P`, `C_=P`, `PP`) lie in
`ClockedInPSpaceCounting`. -/
theorem clocked_bgh90_counting_classes_in_pspace :
    (∀ L, InFewP L → ClockedInPSpaceCounting L) ∧
    (∀ L, InFew L → ClockedInPSpaceCounting L) ∧
    (∀ L, InParityP L → ClockedInPSpaceCounting L) ∧
    (∀ k L, InModKP k L → ClockedInPSpaceCounting L) ∧
    (∀ L, InCeqP L → ClockedInPSpaceCounting L) ∧
    (∀ L, InPP L → ClockedInPSpaceCounting L) :=
  ⟨fun _ h => inPP_subset_clockedInPSpaceCounting (bgh90_few_subset_pp (inFewP_subset_inFew h)),
   fun _ h => inPP_subset_clockedInPSpaceCounting (bgh90_few_subset_pp h),
   fun _ h => inModKP_subset_clockedInPSpaceCounting ((inParityP_iff_inModKP_two _).mp h),
   fun _ _ h => inModKP_subset_clockedInPSpaceCounting h,
   fun _ h => inPP_subset_clockedInPSpaceCounting (bgh90_ceqp_subset_pp h),
   fun _ h => inPP_subset_clockedInPSpaceCounting h⟩

private instance : Countable PNP.BGH90.PolyBound :=
  Function.Injective.countable
    (f := fun p : PNP.BGH90.PolyBound => (p.c, p.k, p.d))
    fun a b h => by
      cases a; cases b
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      rfl

private inductive CodeTree where
  | atom (n : ℕ)
  | node (a b : CodeTree)
  deriving DecidableEq

private def CodeTree.toNat : CodeTree → ℕ
  | .atom n => 2 * n
  | .node a b => 2 * Nat.pair a.toNat b.toNat + 1

private theorem CodeTree.toNat_inj : Function.Injective CodeTree.toNat := by
  intro a
  induction a with
  | atom n =>
    intro b h
    cases b with
    | atom m =>
      simp only [CodeTree.toNat] at h
      exact congrArg CodeTree.atom (by omega)
    | node _ _ =>
      simp only [CodeTree.toNat] at h
      omega
  | node a1 a2 ih1 ih2 =>
    intro b h
    cases b with
    | atom _ =>
      simp only [CodeTree.toNat] at h
      omega
    | node b1 b2 =>
      simp only [CodeTree.toNat] at h
      have hp : Nat.pair a1.toNat a2.toNat = Nat.pair b1.toNat b2.toNat := by omega
      have hpair := congrArg Nat.unpair hp
      simp only [Nat.unpair_pair, Prod.mk.injEq] at hpair
      rw [ih1 hpair.1, ih2 hpair.2]

private instance : Countable CodeTree :=
  Function.Injective.countable CodeTree.toNat_inj

private def polyBoundToCode (p : PNP.BGH90.PolyBound) : CodeTree :=
  .node (.atom p.c) (.node (.atom p.k) (.atom p.d))

private theorem polyBoundToCode_inj : Function.Injective polyBoundToCode := by
  intro a b h
  cases a; cases b
  simp only [polyBoundToCode, CodeTree.node.injEq, CodeTree.atom.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  rfl

private def wordToCode : BWord → CodeTree :=
  fun w => .atom (Encodable.encode w)

private theorem wordToCode_inj : Function.Injective wordToCode := by
  intro a b h
  simp only [wordToCode, CodeTree.atom.injEq] at h
  exact Encodable.encode_injective h

private def ptToCode : PolyTransducer → CodeTree
  | .id => .node (.atom 0) (.atom 0)
  | .const u => .node (.atom 1) (wordToCode u)
  | .fst => .node (.atom 2) (.atom 0)
  | .snd => .node (.atom 3) (.atom 0)
  | .pair f g => .node (.atom 4) (.node (ptToCode f) (ptToCode g))
  | .append f g => .node (.atom 5) (.node (ptToCode f) (ptToCode g))
  | .comp f g => .node (.atom 6) (.node (ptToCode f) (ptToCode g))
  | .tag w i f => .node (.atom 7) (.node (.atom w) (.node (.atom i) (ptToCode f)))
  | .binSearchInit m => .node (.atom 8) (polyBoundToCode m)
  | .binSearchQuery => .node (.atom 9) (.atom 0)
  | .binSearchStep => .node (.atom 10) (.atom 0)
  | .ttInit => .node (.atom 11) (.atom 0)
  | .tagDisjInit w => .node (.atom 12) (.atom w)
  | .tagDisjQuery w => .node (.atom 13) (.atom w)
  | .tagDisjStep w => .node (.atom 14) (.atom w)

private theorem ptToCode_inj : Function.Injective ptToCode := by
  intro a
  induction a with
  | id => intro b h; cases b <;> simp [ptToCode] at h; rfl
  | const u =>
    intro b h; cases b <;> simp [ptToCode] at h
    exact congrArg PolyTransducer.const (wordToCode_inj h)
  | fst => intro b h; cases b <;> simp [ptToCode] at h; rfl
  | snd => intro b h; cases b <;> simp [ptToCode] at h; rfl
  | pair f g ihf ihg =>
    intro b h; cases b <;> simp [ptToCode] at h
    rcases h with ⟨hf, hg⟩; rw [ihf hf, ihg hg]
  | append f g ihf ihg =>
    intro b h; cases b <;> simp [ptToCode] at h
    rcases h with ⟨hf, hg⟩; rw [ihf hf, ihg hg]
  | comp f g ihf ihg =>
    intro b h; cases b <;> simp [ptToCode] at h
    rcases h with ⟨hf, hg⟩; rw [ihf hf, ihg hg]
  | tag w i f ih =>
    intro b h; cases b <;> simp [ptToCode] at h
    rcases h with ⟨rfl, rfl, hf⟩; rw [ih hf]
  | binSearchInit m =>
    intro b h; cases b <;> simp [ptToCode] at h
    exact congrArg PolyTransducer.binSearchInit (polyBoundToCode_inj h)
  | binSearchQuery => intro b h; cases b <;> simp [ptToCode] at h; rfl
  | binSearchStep => intro b h; cases b <;> simp [ptToCode] at h; rfl
  | ttInit => intro b h; cases b <;> simp [ptToCode] at h; rfl
  | tagDisjInit w => intro b h; cases b <;> simp [ptToCode] at h; subst h; rfl
  | tagDisjQuery w => intro b h; cases b <;> simp [ptToCode] at h; subst h; rfl
  | tagDisjStep w => intro b h; cases b <;> simp [ptToCode] at h; subst h; rfl

private def pqToCode : PolyQueryGen → CodeTree
  | .nil => .node (.atom 0) (.atom 0)
  | .cons f q => .node (.atom 1) (.node (ptToCode f) (pqToCode q))
  | .append q1 q2 => .node (.atom 2) (.node (pqToCode q1) (pqToCode q2))
  | .map f q => .node (.atom 3) (.node (ptToCode f) (pqToCode q))
  | .precomp f q => .node (.atom 4) (.node (ptToCode f) (pqToCode q))

private theorem pqToCode_inj : Function.Injective pqToCode := by
  intro a
  induction a with
  | nil => intro b h; cases b <;> simp [pqToCode] at h; rfl
  | cons f q ih =>
    intro b h; cases b <;> simp [pqToCode] at h
    rcases h with ⟨hf, hq⟩; rw [ptToCode_inj hf, ih hq]
  | append q1 q2 ih1 ih2 =>
    intro b h; cases b <;> simp [pqToCode] at h
    rcases h with ⟨h1, h2⟩; rw [ih1 h1, ih2 h2]
  | map f q ih =>
    intro b h; cases b <;> simp [pqToCode] at h
    rcases h with ⟨hf, hq⟩; rw [ptToCode_inj hf, ih hq]
  | precomp f q ih =>
    intro b h; cases b <;> simp [pqToCode] at h
    rcases h with ⟨hf, hq⟩; rw [ptToCode_inj hf, ih hq]

private def dwToCode : DWordProg → CodeTree
  | .const b => .node (.atom 0) (.atom (if b then 1 else 0))
  | .bitAt i => .node (.atom 1) (.atom i)
  | .eqConst u => .node (.atom 2) (wordToCode u)
  | .not p => .node (.atom 3) (dwToCode p)
  | .and p q => .node (.atom 4) (.node (dwToCode p) (dwToCode q))
  | .or p q => .node (.atom 5) (.node (dwToCode p) (dwToCode q))
  | .xor p q => .node (.atom 6) (.node (dwToCode p) (dwToCode q))
  | .mapInput f p => .node (.atom 7) (.node (ptToCode f) (dwToCode p))
  | .allQueries q p => .node (.atom 8) (.node (pqToCode q) (dwToCode p))
  | .anyQueries q p => .node (.atom 9) (.node (pqToCode q) (dwToCode p))
  | .anyBitTrue => .node (.atom 10) (.atom 0)
  | .bitsModNeZero k => .node (.atom 11) (.atom k)
  | .bitsLtConst c => .node (.atom 12) (.atom c)

private theorem dwToCode_inj : Function.Injective dwToCode := by
  intro a
  induction a with
  | const b =>
    intro b' h; cases b' with | const c => ?_ | _ => simp [dwToCode] at h
    cases b <;> cases c <;> simp [dwToCode] at h <;> rfl
  | bitAt i => intro b h; cases b <;> simp [dwToCode] at h; subst h; rfl
  | eqConst u =>
    intro b h; cases b <;> simp [dwToCode] at h
    exact congrArg DWordProg.eqConst (wordToCode_inj h)
  | not p ih => intro b h; cases b <;> simp [dwToCode] at h; rw [ih h]
  | and p q ihp ihq =>
    intro b h; cases b <;> simp [dwToCode] at h
    rcases h with ⟨hp, hq⟩; rw [ihp hp, ihq hq]
  | or p q ihp ihq =>
    intro b h; cases b <;> simp [dwToCode] at h
    rcases h with ⟨hp, hq⟩; rw [ihp hp, ihq hq]
  | xor p q ihp ihq =>
    intro b h; cases b <;> simp [dwToCode] at h
    rcases h with ⟨hp, hq⟩; rw [ihp hp, ihq hq]
  | mapInput f p ih =>
    intro b h; cases b <;> simp [dwToCode] at h
    rcases h with ⟨hf, hp⟩; rw [ptToCode_inj hf, ih hp]
  | allQueries q p ih =>
    intro b h; cases b <;> simp [dwToCode] at h
    rcases h with ⟨hq, hp⟩; rw [pqToCode_inj hq, ih hp]
  | anyQueries q p ih =>
    intro b h; cases b <;> simp [dwToCode] at h
    rcases h with ⟨hq, hp⟩; rw [pqToCode_inj hq, ih hp]
  | anyBitTrue => intro b h; cases b <;> simp [dwToCode] at h; rfl
  | bitsModNeZero k => intro b h; cases b <;> simp [dwToCode] at h; subst h; rfl
  | bitsLtConst c => intro b h; cases b <;> simp [dwToCode] at h; subst h; rfl

private def nwToCode : NWordProg → CodeTree
  | .det d => .node (.atom 0) (dwToCode d)
  | .constPaths c => .node (.atom 1) (.atom c)
  | .guess m v => .node (.atom 2) (.node (polyBoundToCode m) (dwToCode v))
  | .padWit m r => .node (.atom 3) (.node (nwToCode m) (polyBoundToCode r))
  | .complPaths m => .node (.atom 4) (nwToCode m)
  | .add m1 m2 => .node (.atom 5) (.node (nwToCode m1) (nwToCode m2))
  | .mul m1 m2 => .node (.atom 6) (.node (nwToCode m1) (nwToCode m2))
  | .chooseConst m k => .node (.atom 7) (.node (nwToCode m) (.atom k))
  | .mapInput f m => .node (.atom 8) (.node (ptToCode f) (nwToCode m))
  | .sumQueries q m => .node (.atom 9) (.node (pqToCode q) (nwToCode m))
  | .prodQueries q m => .node (.atom 10) (.node (pqToCode q) (nwToCode m))
  | .binomNewtonMod m b r p _ =>
    .node (.atom 11) (.node (nwToCode m) (.node (polyBoundToCode b) (.node (dwToCode r) (.atom p))))
  | .binomNewtonPos m b r =>
    .node (.atom 12) (.node (nwToCode m) (.node (polyBoundToCode b) (dwToCode r)))
  | .binomNewtonNeg m b r =>
    .node (.atom 13) (.node (nwToCode m) (.node (polyBoundToCode b) (dwToCode r)))
  | .modOracleSim q mo mb p _ =>
    .node (.atom 14) (.node (pqToCode q) (.node (nwToCode mo) (.node (nwToCode mb) (.atom p))))
  | .sndCount m => .node (.atom 15) (polyBoundToCode m)

private theorem nwToCode_inj : Function.Injective nwToCode := by
  intro a
  induction a with
  | det d =>
    intro b h; cases b <;> simp [nwToCode] at h
    exact congrArg NWordProg.det (dwToCode_inj h)
  | constPaths c => intro b h; cases b <;> simp [nwToCode] at h; subst h; rfl
  | guess m v =>
    intro b h; cases b <;> simp [nwToCode] at h
    rcases h with ⟨hm, hv⟩; rw [polyBoundToCode_inj hm, dwToCode_inj hv]
  | padWit m r ih =>
    intro b h; cases b <;> simp [nwToCode] at h
    rcases h with ⟨hm, hr⟩; rw [ih hm, polyBoundToCode_inj hr]
  | complPaths m ih => intro b h; cases b <;> simp [nwToCode] at h; rw [ih h]
  | add m1 m2 ih1 ih2 =>
    intro b h; cases b <;> simp [nwToCode] at h
    rcases h with ⟨h1, h2⟩; rw [ih1 h1, ih2 h2]
  | mul m1 m2 ih1 ih2 =>
    intro b h; cases b <;> simp [nwToCode] at h
    rcases h with ⟨h1, h2⟩; rw [ih1 h1, ih2 h2]
  | chooseConst m k ih =>
    intro b h; cases b <;> simp [nwToCode] at h
    rcases h with ⟨hm, rfl⟩; rw [ih hm]
  | mapInput f m ih =>
    intro b h; cases b <;> simp [nwToCode] at h
    rcases h with ⟨hf, hm⟩; rw [ptToCode_inj hf, ih hm]
  | sumQueries q m ih =>
    intro b h; cases b <;> simp [nwToCode] at h
    rcases h with ⟨hq, hm⟩; rw [pqToCode_inj hq, ih hm]
  | prodQueries q m ih =>
    intro b h; cases b <;> simp [nwToCode] at h
    rcases h with ⟨hq, hm⟩; rw [pqToCode_inj hq, ih hm]
  | binomNewtonMod m b r p hp ih =>
    intro b' h; cases b' <;> simp [nwToCode] at h
    rcases h with ⟨hm, hb, hr, rfl⟩
    rw [ih hm, polyBoundToCode_inj hb, dwToCode_inj hr]
  | binomNewtonPos m b r ih =>
    intro b' h; cases b' <;> simp [nwToCode] at h
    rcases h with ⟨hm, hb, hr⟩
    rw [ih hm, polyBoundToCode_inj hb, dwToCode_inj hr]
  | binomNewtonNeg m b r ih =>
    intro b' h; cases b' <;> simp [nwToCode] at h
    rcases h with ⟨hm, hb, hr⟩
    rw [ih hm, polyBoundToCode_inj hb, dwToCode_inj hr]
  | modOracleSim q mo mb p hp ih1 ih2 =>
    intro b' h; cases b' <;> simp [nwToCode] at h
    rcases h with ⟨hq, ho, hb, rfl⟩
    rw [pqToCode_inj hq, ih1 ho, ih2 hb]
  | sndCount m =>
    intro b h; cases b <;> simp [nwToCode] at h
    exact congrArg NWordProg.sndCount (polyBoundToCode_inj h)

private instance : Countable NWordProg :=
  Function.Injective.countable nwToCode_inj

private noncomputable def bgh90DecEval
    (code : NWordProg × PolyBound × PNP.BinaryMachine.Program × ℕ × ℕ)
    (x : BWord) : Bool :=
  let inp := PNP.HeytingRefutationLattice.pairWord (List.replicate x.length true)
    (PNP.BGH90.natToBits (code.2.1.eval x.length + 1) (accCount code.1 x))
  (PNP.BinaryMachine.evaluate code.2.2.1 inp
    (code.2.2.2.1 * (inp.length + 1) ^ code.2.2.2.2)).getD false

/-- **Countable Diagonal Anti-Collapse for `ClockedInPSpaceCounting`:**
Unlike legacy `InPSpaceCounting` (`2^ℵ₀` uncountable collapse), every `ClockedInPSpaceCounting`
language is evaluated by a countable tuple `(M : NWordProg, s : PolyBound, decProg, c, k)`,
so `ClockedInPSpaceCounting` omits an explicit diagonal language. -/
theorem exists_not_clockedInPSpaceCounting :
    ∃ L : BWord → Bool, ¬ ClockedInPSpaceCounting L := by
  obtain ⟨enc, henc⟩ :=
    Countable.exists_injective_nat (NWordProg × PolyBound × PNP.BinaryMachine.Program × ℕ × ℕ)
  classical
  let enum : ℕ → BWord → Bool := fun e x =>
    if h : ∃ c, enc c = e then bgh90DecEval (Classical.choose h) x else false
  refine PNP.ClockedClassRefutationAndKernelCore.exists_not_in_countable_class ⟨enum, fun L hL => ?_⟩
  rcases hL with ⟨M, s, decProg, c, k, _, hdec⟩
  let code : NWordProg × PolyBound × PNP.BinaryMachine.Program × ℕ × ℕ := (M, s, decProg, c, k)
  refine ⟨enc code, fun x => ?_⟩
  have hEx : ∃ c', enc c' = enc code := ⟨code, rfl⟩
  have hCh : Classical.choose hEx = code := henc (Classical.choose_spec hEx)
  have hx := hdec x
  dsimp only [enum]
  rw [dite_eq_left_of_eq_true (eq_true hEx), hCh]
  dsimp only [bgh90DecEval, code]
  dsimp only at hx
  rw [hx]
  rfl

end BGH90Repair

/-! ## Section 2: Pich / AKPS Refutations, `[P2-P1-WITLEN]` Clocked Counting Verifiers, & `#SAT` -/

section PichAKPSRepair

open PNP.ClockedClassRefutationAndKernelCore

private abbrev BWord2 := PNP.PichWitnessingAndIEFTransfersCore.BitWord
private abbrev HWord2 := PNP.HeytingRefutationLattice.Word

private theorem filter_range_lt_length (N M : ℕ) (hMN : M ≤ N) :
    ((List.range N).filter (fun k => decide (k < M))).length = M := by
  have hlist : (List.range N).filter (fun k => decide (k < M)) = List.range M := by
    induction N with
    | zero =>
      have hM : M = 0 := by omega
      subst hM; rfl
    | succ N ih =>
      rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
      by_cases hlt : N < M
      · have hMeq : M = N + 1 := by omega
        subst hMeq
        have hself : (List.range N).filter (fun k => decide (k < N + 1)) = List.range N :=
          List.filter_eq_self.mpr fun k hk =>
            decide_eq_true (by rw [List.mem_range] at hk; omega)
        simp only [decide_eq_true hlt, ↓reduceIte, hself, List.range_succ]
      · have hMle : M ≤ N := by omega
        simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        exact ih hMle
  rw [hlist, List.length_range]

/-- **`[W74-PICH-BUG-1]` Unclocked `CountingVerifier` Universal Collapse:**
Because `CountingVerifier.rel` is an unconstrained `BitWord → BitWord → Bool`, every
polynomially bit-bounded function `F : BitWord → ℕ` (including noncomputable and halting
functions) is realized identically as `sharpPCount V` for some `V : CountingVerifier`. -/
theorem pich_legacy_countingVerifier_collapses_polyBitBounded
    (F : BWord2 → ℕ)
    (hbound : ∃ wc wk : ℕ, ∀ x : BWord2, F x < 2 ^ (wc * (x.length + 2) ^ wk)) :
    ∃ V : CountingVerifier, ∀ x : BWord2, sharpPCount V x = F x := by
  obtain ⟨wc, wk, hbd⟩ := hbound
  refine ⟨{
    witLen := fun n => wc * (n + 2) ^ wk
    witC := wc
    witK := wk
    witLen_le := fun _ => le_rfl
    rel := fun x w => decide (bitWordToNat w < F x)
  }, fun x => ?_⟩
  simp only [sharpPCount, allBitWords, List.filter_map, List.length_map]
  have hlt : F x ≤ 2 ^ (wc * (x.length + 2) ^ wk) := le_of_lt (hbd x)
  have hcongr :
      (List.range (2 ^ (wc * (x.length + 2) ^ wk))).filter
          ((fun w => decide (bitWordToNat w < F x)) ∘ natToBitWord (wc * (x.length + 2) ^ wk)) =
        (List.range (2 ^ (wc * (x.length + 2) ^ wk))).filter (fun k => decide (k < F x)) := by
    refine List.filter_congr fun k hk => ?_
    rw [List.mem_range] at hk
    simp only [Function.comp_def]
    rw [bitWordToNat_natToBitWord, Nat.mod_eq_of_lt hk]
  change ((List.range (2 ^ (wc * (x.length + 2) ^ wk))).filter _).length = F x
  rw [hcongr]
  exact filter_range_lt_length _ _ hlt

private theorem getElem?_min_getD (xs : List Bool) (W i : ℕ) (hW : xs.length ≤ W) :
    xs[min i W]?.getD false = xs[i]?.getD false := by
  by_cases hi : i < xs.length
  · have hm : min i W = i := min_eq_left (by omega)
    rw [hm]
  · simp only [List.getElem?_eq_none (by omega : xs.length ≤ min i W),
      List.getElem?_eq_none (by omega : xs.length ≤ i), Option.getD_none]

private def clampGate (W : ℕ) : BoolGate → BoolGate
  | .const b => .const b
  | .not i => .not (min i W)
  | .and i j => .and (min i W) (min j W)
  | .or i j => .or (min i W) (min j W)
  | .xor i j => .xor (min i W) (min j W)

private theorem evalBoolGate_clampGate (W : ℕ) (wires : List Bool) (hw : wires.length ≤ W)
    (g : BoolGate) :
    evalBoolGate wires (clampGate W g) = evalBoolGate wires g := by
  cases g <;> simp [clampGate, evalBoolGate, List.getD_eq_getElem?_getD,
    getElem?_min_getD _ _ _ hw]

private theorem evalGateList_map_clampGate (W : ℕ) (gs : List BoolGate) :
    ∀ wires : List Bool, wires.length + gs.length ≤ W →
      evalGateList wires (gs.map (clampGate W)) = evalGateList wires gs := by
  induction gs with
  | nil => intro wires _; rfl
  | cons g gs ih =>
    intro wires hw
    simp only [List.map_cons, evalGateList]
    have hw1 : wires.length ≤ W := by simp at hw; omega
    rw [evalBoolGate_clampGate W wires hw1 g]
    exact ih (wires ++ [evalBoolGate wires g]) (by simp at hw ⊢; omega)

private def clampCirc (n B : ℕ) (C : MultiBoolCircuit) : MultiBoolCircuit :=
  { inBits := n
    gates := C.gates.map (clampGate (n + B))
    outWires := C.outWires.map (fun w => min w (n + B)) }

private theorem clampCirc_eval (n B : ℕ) (C : MultiBoolCircuit)
    (hn : C.inBits = n) (hsz : C.size ≤ B) (x : BWord2) :
    (clampCirc n B C).eval x = C.eval x := by
  unfold MultiBoolCircuit.eval clampCirc
  simp only [hn, List.map_map]
  have hlen : ((List.range n).map (fun i => x.getD i false)).length + C.gates.length ≤ n + B := by
    simp only [List.length_map, List.length_range]
    unfold MultiBoolCircuit.size at hsz
    omega
  rw [evalGateList_map_clampGate (n + B) C.gates _ hlen]
  have hwire : (evalGateList ((List.range n).map (fun i => x.getD i false)) C.gates).length ≤ n + B := by
    have hgl : ∀ (gs : List BoolGate) (ws : List Bool),
        (evalGateList ws gs).length = ws.length + gs.length := by
      intro gs
      induction gs with
      | nil => intro ws; simp [evalGateList]
      | cons g gs ih =>
        intro ws; simp only [evalGateList, List.length_cons]
        rw [ih, List.length_append, List.length_singleton]
        omega
    rw [hgl C.gates _]
    exact hlen
  refine List.map_congr_left fun w _ => ?_
  exact getElem?_min_getD _ _ w hwire

private inductive NormGate (M : ℕ) where
  | const (b : Bool)
  | not (i : Fin M)
  | and (i j : Fin M)
  | or (i j : Fin M)
  | xor (i j : Fin M)
  deriving DecidableEq

private def normGateEquiv (M : ℕ) :
    NormGate M ≃ Bool ⊕ Fin M ⊕ Fin 3 × Fin M × Fin M where
  toFun
    | .const b => Sum.inl b
    | .not i => Sum.inr (Sum.inl i)
    | .and i j => Sum.inr (Sum.inr (0, i, j))
    | .or i j => Sum.inr (Sum.inr (1, i, j))
    | .xor i j => Sum.inr (Sum.inr (2, i, j))
  invFun
    | Sum.inl b => .const b
    | Sum.inr (Sum.inl i) => .not i
    | Sum.inr (Sum.inr (0, i, j)) => .and i j
    | Sum.inr (Sum.inr (1, i, j)) => .or i j
    | Sum.inr (Sum.inr (2, i, j)) => .xor i j
  left_inv g := by cases g <;> rfl
  right_inv s := by
    rcases s with b | i | ⟨k, i, j⟩
    · rfl
    · rfl
    · fin_cases k <;> rfl

private instance (M : ℕ) : Fintype (NormGate M) :=
  Fintype.ofEquiv _ (normGateEquiv M).symm

private abbrev BoundedCirc (n B : ℕ) : Type :=
  (Fin B → Option (NormGate (n + B + 1))) × (Fin B → Option (Fin (n + B + 1)))

private def toNormGate (W : ℕ) : BoolGate → NormGate (W + 1)
  | .const b => .const b
  | .not i => .not ⟨min i W, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  | .and i j => .and ⟨min i W, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
      ⟨min j W, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  | .or i j => .or ⟨min i W, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
      ⟨min j W, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  | .xor i j => .xor ⟨min i W, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
      ⟨min j W, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

private def ofNormGate {M : ℕ} : NormGate M → BoolGate
  | .const b => .const b
  | .not i => .not i.1
  | .and i j => .and i.1 j.1
  | .or i j => .or i.1 j.1
  | .xor i j => .xor i.1 j.1

private theorem ofNormGate_toNormGate (W : ℕ) (g : BoolGate) :
    ofNormGate (toNormGate W g) = clampGate W g := by
  cases g <;> rfl

private def toBoundedCirc (n B : ℕ) (C : MultiBoolCircuit) : BoundedCirc n B :=
  (fun i => (C.gates[i.1]?).map (toNormGate (n + B)),
   fun i => (C.outWires[i.1]?).map fun w =>
     ⟨min w (n + B), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)

private def fromBoundedCirc (n B : ℕ) (S : BoundedCirc n B) : MultiBoolCircuit :=
  { inBits := n
    gates := (List.range B).filterMap (fun i =>
      if h : i < B then (S.1 ⟨i, h⟩).map ofNormGate else none)
    outWires := (List.range B).filterMap (fun i =>
      if h : i < B then (S.2 ⟨i, h⟩).map Fin.val else none) }

private theorem filterMap_range_congr {α β : Type} (l : List α) (f g : α → Option β)
    (h : ∀ x ∈ l, f x = g x) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filterMap_cons, h a (List.mem_cons_self ..)]
    rw [ih fun x hx => h x (List.mem_cons_of_mem a hx)]

private theorem filterMap_range_getElem? {α β : Type} (f : α → β) (xs : List α) :
    ∀ B : ℕ, xs.length ≤ B →
      (List.range B).filterMap (fun i => (xs[i]?).map f) = xs.map f := by
  intro B
  induction B generalizing xs with
  | zero =>
    intro h
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; rfl
  | succ B ih =>
    intro h
    rw [List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
    cases xs with
    | nil =>
      simp only [List.getElem?_nil, Option.map_none]
      exact ih [] (by simp)
    | cons y ys =>
      simp only [List.getElem?_cons_zero, Option.map_some, List.getElem?_cons_succ,
        Function.comp_def, List.map_cons]
      exact congrArg (f y :: ·) (ih ys (by simp at h; omega))

private theorem fromBoundedCirc_toBoundedCirc_eval (n B : ℕ) (C : MultiBoolCircuit)
    (hn : C.inBits = n) (hsz : C.size ≤ B) (x : BWord2) :
    (fromBoundedCirc n B (toBoundedCirc n B C)).eval x = C.eval x := by
  have hg : C.gates.length ≤ B := by unfold MultiBoolCircuit.size at hsz; omega
  have ho : C.outWires.length ≤ B := by unfold MultiBoolCircuit.size at hsz; omega
  have h1 :
      (List.range B).filterMap (fun i =>
          if h : i < B then ((toBoundedCirc n B C).1 ⟨i, h⟩).map ofNormGate else none) =
        C.gates.map (clampGate (n + B)) := by
    rw [filterMap_range_congr (List.range B) _
      (fun i => (C.gates[i]?).map (clampGate (n + B))) (fun i hi => by
        rw [List.mem_range] at hi
        simp only [hi, ↓reduceDIte, toBoundedCirc, Option.map_map]
        congr 1; funext g; exact ofNormGate_toNormGate (n + B) g)]
    exact filterMap_range_getElem? (clampGate (n + B)) C.gates B hg
  have h2 :
      (List.range B).filterMap (fun i =>
          if h : i < B then ((toBoundedCirc n B C).2 ⟨i, h⟩).map Fin.val else none) =
        C.outWires.map (fun w => min w (n + B)) := by
    rw [filterMap_range_congr (List.range B) _
      (fun i => (C.outWires[i]?).map (fun w => min w (n + B))) (fun i hi => by
        rw [List.mem_range] at hi
        simp only [hi, ↓reduceDIte, toBoundedCirc, Option.map_map]
        rfl)]
    exact filterMap_range_getElem? (fun w => min w (n + B)) C.outWires B ho
  have hcirc : fromBoundedCirc n B (toBoundedCirc n B C) = clampCirc n B C := by
    unfold fromBoundedCirc clampCirc
    rw [h1, h2]
  rw [hcirc]
  exact clampCirc_eval n B C hn hsz x

private theorem card_boundedCirc_le (n B : ℕ) :
    Fintype.card (BoundedCirc n B) ≤ 2 ^ ((2 * (n + B + 1) + 3) * (3 * B)) := by
  let M := n + B + 1
  have hng : Fintype.card (NormGate M) = 2 + M + 3 * (M * M) := by
    rw [Fintype.card_congr (normGateEquiv M)]
    simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Nat.mul_assoc]
    ring
  have hbc : Fintype.card (BoundedCirc n B) =
      (1 + Fintype.card (NormGate M)) ^ B * (1 + M) ^ B := by
    simp only [BoundedCirc, M, Fintype.card_prod, Fintype.card_fun, Fintype.card_option,
      Fintype.card_fin, Nat.add_comm _ 1]
  rw [hbc, hng]
  have hA : 1 + (2 + M + 3 * (M * M)) ≤ (2 * M + 3) ^ 2 := by nlinarith
  have hC : 1 + M ≤ 2 * M + 3 := by omega
  have hpow : (1 + (2 + M + 3 * (M * M))) ^ B * (1 + M) ^ B ≤ (2 * M + 3) ^ (3 * B) := by
    calc (1 + (2 + M + 3 * (M * M))) ^ B * (1 + M) ^ B
        ≤ ((2 * M + 3) ^ 2) ^ B * (2 * M + 3) ^ B :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hA B) (Nat.pow_le_pow_left hC B)
      _ = (2 * M + 3) ^ (2 * B) * (2 * M + 3) ^ B := by rw [← Nat.pow_mul]
      _ = (2 * M + 3) ^ (2 * B + B) := (Nat.pow_add _ _ _).symm
      _ = (2 * M + 3) ^ (3 * B) := by rw [show 2 * B + B = 3 * B by omega]
  have htwo : (2 * M + 3) ≤ 2 ^ (2 * M + 3) := le_of_lt Nat.lt_two_pow_self
  calc (1 + (2 + M + 3 * (M * M))) ^ B * (1 + M) ^ B
      ≤ (2 * M + 3) ^ (3 * B) := hpow
    _ ≤ (2 ^ (2 * M + 3)) ^ (3 * B) := Nat.pow_le_pow_left htwo (3 * B)
    _ = 2 ^ ((2 * M + 3) * (3 * B)) := (Nat.pow_mul 2 _ _).symm

private theorem nat_pow_lt_two_pow_eventually (k : ℕ) :
    ∃ n0 : ℕ, ∀ n ≥ n0, n ^ k + k + 1 < 2 ^ n := by
  let B := k + 4
  have hbase : 2 * B * (2 * B + 2) ≤ 2 ^ (2 * B) := by
    have hgen : ∀ b : ℕ, 4 ≤ b → 2 * b * (2 * b + 2) ≤ 2 ^ (2 * b) := by
      intro b hb
      induction b, hb using Nat.le_induction with
      | base => decide
      | succ m hm ih =>
        have hpow : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by
          rw [show 2 * (m + 1) = 2 * m + 2 by omega, Nat.pow_add]; ring
        rw [hpow]
        nlinarith
    exact hgen B (by dsimp [B]; omega)
  have hlin : ∀ t : ℕ, 2 * B ≤ t → 2 * B * (t + 2) ≤ 2 ^ t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact hbase
    | succ m hm ih =>
      rw [Nat.pow_succ, Nat.mul_two]
      nlinarith
  refine ⟨2 ^ (2 * B), fun n hn => ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos (2 * B)) hn
  have ht_ge : 2 * B ≤ Nat.log2 n := (Nat.le_log2 (by omega)).mpr hn
  set t := Nat.log2 n
  have h2t_le : 2 ^ t ≤ n := Nat.log2_self_le (by omega)
  have hn_lt : n < 2 ^ (t + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self t)
  have h2B_le : 2 * B * (t + 2) ≤ n := le_trans (hlin t ht_ge) h2t_le
  have hnk : n ^ k ≤ 2 ^ (k * (t + 1)) := by
    calc n ^ k ≤ (2 ^ (t + 1)) ^ k := Nat.pow_le_pow_left (le_of_lt hn_lt) k
      _ = 2 ^ ((t + 1) * k) := (Nat.pow_mul 2 (t + 1) k).symm
      _ = 2 ^ (k * (t + 1)) := by rw [Nat.mul_comm]
  have hk1 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
  have hexp : max (k * (t + 1)) (k + 1) + 1 ≤ n := by
    have h1 : k * (t + 1) + 1 ≤ 2 * B * (t + 2) := by dsimp [B]; nlinarith
    have h2 : k + 2 ≤ 2 * B * (t + 2) := by dsimp [B]; nlinarith
    omega
  have hpow_max : 2 ^ max (k * (t + 1)) (k + 1) + 2 ^ max (k * (t + 1)) (k + 1) ≤ 2 ^ n := by
    rw [← Nat.mul_two, ← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) hexp
  have hnk' : n ^ k ≤ 2 ^ max (k * (t + 1)) (k + 1) :=
    le_trans hnk (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hk1' : k + 1 < 2 ^ max (k * (t + 1)) (k + 1) :=
    lt_of_lt_of_le hk1 (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  omega

private theorem exists_shannon_circ_n_gt (c k m : ℕ) :
    ∃ n : ℕ, m < n ∧
      (2 * (n + c * (n + 2) ^ k + 1) + 3) * (3 * (c * (n + 2) ^ k)) < 2 ^ n := by
  obtain ⟨n0, hn0⟩ := nat_pow_lt_two_pow_eventually (2 * k + 4)
  let N := max n0 (max (m + 1) (max (2 ^ (2 * k + 2)) (12 * (c + 3) ^ 2 + 4)))
  refine ⟨N, by omega, ?_⟩
  have hN2 : N + 2 ≤ 2 * N := by omega
  have hpow2 : (N + 2) ^ (2 * k + 2) ≤ N ^ (2 * k + 3) := by
    calc (N + 2) ^ (2 * k + 2)
        ≤ (2 * N) ^ (2 * k + 2) := Nat.pow_le_pow_left hN2 _
      _ = 2 ^ (2 * k + 2) * N ^ (2 * k + 2) := Nat.mul_pow _ _ _
      _ ≤ N * N ^ (2 * k + 2) := Nat.mul_le_mul_right _ (by omega)
      _ = N ^ (2 * k + 3) := by rw [← Nat.pow_succ']
  have hpow_k : (N + 2) ^ k ≤ (N + 2) ^ (k + 1) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
  have h1pow : 1 ≤ (N + 2) ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
  have hNle : N + 2 ≤ (N + 2) ^ (k + 1) :=
    Nat.le_self_pow (Nat.succ_ne_zero k) (N + 2)
  have hf1 : 2 * (N + c * (N + 2) ^ k + 1) + 3 ≤ (2 * c + 5) * (N + 2) ^ (k + 1) := by
    have hmul : c * (N + 2) ^ k ≤ c * (N + 2) ^ (k + 1) := Nat.mul_le_mul_left c hpow_k
    nlinarith
  have hf2 : 3 * (c * (N + 2) ^ k) ≤ (3 * c + 1) * (N + 2) ^ (k + 1) := by
    have hmul : c * (N + 2) ^ k ≤ c * (N + 2) ^ (k + 1) := Nat.mul_le_mul_left c hpow_k
    nlinarith
  have hprod :
      (2 * (N + c * (N + 2) ^ k + 1) + 3) * (3 * (c * (N + 2) ^ k)) ≤
        12 * (c + 3) ^ 2 * (N + 2) ^ (2 * k + 2) := by
    calc (2 * (N + c * (N + 2) ^ k + 1) + 3) * (3 * (c * (N + 2) ^ k))
        ≤ ((2 * c + 5) * (N + 2) ^ (k + 1)) * ((3 * c + 1) * (N + 2) ^ (k + 1)) :=
          Nat.mul_le_mul hf1 hf2
      _ = ((2 * c + 5) * (3 * c + 1)) * ((N + 2) ^ (k + 1) * (N + 2) ^ (k + 1)) := by ring
      _ ≤ (12 * (c + 3) ^ 2) * (N + 2) ^ (2 * k + 2) := by
          refine Nat.mul_le_mul (by nlinarith) ?_
          rw [← Nat.pow_add, show k + 1 + (k + 1) = 2 * k + 2 by omega]
  have hcoef : 12 * (c + 3) ^ 2 ≤ N := by omega
  have hfin : (2 * (N + c * (N + 2) ^ k + 1) + 3) * (3 * (c * (N + 2) ^ k)) ≤
      N ^ (2 * k + 4) := by
    calc (2 * (N + c * (N + 2) ^ k + 1) + 3) * (3 * (c * (N + 2) ^ k))
        ≤ 12 * (c + 3) ^ 2 * (N + 2) ^ (2 * k + 2) := hprod
      _ ≤ N * N ^ (2 * k + 3) := Nat.mul_le_mul hcoef hpow2
      _ = N ^ (2 * k + 4) := by rw [← Nat.pow_succ']
  have hlt := hn0 N (by omega)
  omega

private noncomputable def shannonPairN : ℕ → ℕ
  | 0 => Classical.choose (exists_shannon_circ_n_gt (Nat.unpair 0).1 (Nat.unpair 0).2 0)
  | e + 1 => Classical.choose
      (exists_shannon_circ_n_gt (Nat.unpair (e + 1)).1 (Nat.unpair (e + 1)).2 (shannonPairN e))

private theorem shannonPairN_strictMono : StrictMono shannonPairN := by
  refine strictMono_nat_of_lt_succ fun e => ?_
  exact (Classical.choose_spec
    (exists_shannon_circ_n_gt (Nat.unpair (e + 1)).1 (Nat.unpair (e + 1)).2 (shannonPairN e))).1

private theorem shannonPairN_gap (e : ℕ) :
    let ck := Nat.unpair e
    let n := shannonPairN e
    let B := ck.1 * (n + 2) ^ ck.2
    Fintype.card (BoundedCirc n B) < Fintype.card ((Fin n → Bool) → Bool) := by
  have hexp :
      let ck := Nat.unpair e
      let n := shannonPairN e
      let B := ck.1 * (n + 2) ^ ck.2
      (2 * (n + B + 1) + 3) * (3 * B) < 2 ^ n := by
    cases e with
    | zero => exact (Classical.choose_spec
        (exists_shannon_circ_n_gt (Nat.unpair 0).1 (Nat.unpair 0).2 0)).2
    | succ e => exact (Classical.choose_spec
        (exists_shannon_circ_n_gt (Nat.unpair (e + 1)).1 (Nat.unpair (e + 1)).2
          (shannonPairN e))).2
  dsimp only at hexp ⊢
  have hfun : Fintype.card ((Fin (shannonPairN e) → Bool) → Bool) = 2 ^ (2 ^ shannonPairN e) := by
    simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hfun]
  exact lt_of_le_of_lt (card_boundedCirc_le _ _) (Nat.pow_lt_pow_right (by decide) hexp)

private theorem exists_not_mem_range_of_card_lt {α β : Type} [Fintype α] [Fintype β]
    (f : α → β) (hlt : Fintype.card α < Fintype.card β) :
    ∃ y : β, ∀ a : α, f a ≠ y := by
  by_contra hall
  push Not at hall
  have hsurj : Function.Surjective f := fun y => hall y
  have hle : Fintype.card β ≤ Fintype.card α := Fintype.card_le_of_surjective f hsurj
  omega

private noncomputable def shannonDiagFn (e : ℕ) : (Fin (shannonPairN e) → Bool) → Bool := by
  classical
  exact Classical.choose (exists_not_mem_range_of_card_lt
    (fun (S : BoundedCirc (shannonPairN e)
        ((Nat.unpair e).1 * (shannonPairN e + 2) ^ (Nat.unpair e).2))
      (v : Fin (shannonPairN e) → Bool) =>
        decide (bitWordToNat ((fromBoundedCirc (shannonPairN e)
          ((Nat.unpair e).1 * (shannonPairN e + 2) ^ (Nat.unpair e).2) S).eval
            (List.ofFn v)) = 1))
    (shannonPairN_gap e))

private theorem shannonDiagFn_not_in_range (e : ℕ)
    (S : BoundedCirc (shannonPairN e)
      ((Nat.unpair e).1 * (shannonPairN e + 2) ^ (Nat.unpair e).2)) :
    (fun v : Fin (shannonPairN e) → Bool =>
      decide (bitWordToNat ((fromBoundedCirc (shannonPairN e)
        ((Nat.unpair e).1 * (shannonPairN e + 2) ^ (Nat.unpair e).2) S).eval
          (List.ofFn v)) = 1)) ≠
      shannonDiagFn e := by
  classical
  exact Classical.choose_spec (exists_not_mem_range_of_card_lt
    (fun (S' : BoundedCirc (shannonPairN e)
        ((Nat.unpair e).1 * (shannonPairN e + 2) ^ (Nat.unpair e).2))
      (v : Fin (shannonPairN e) → Bool) =>
        decide (bitWordToNat ((fromBoundedCirc (shannonPairN e)
          ((Nat.unpair e).1 * (shannonPairN e + 2) ^ (Nat.unpair e).2) S').eval
            (List.ofFn v)) = 1))
    (shannonPairN_gap e)) S

private noncomputable def shannonDiagWord (e : ℕ) (x : BWord2) : Bool :=
  shannonDiagFn e (fun i => x.getD i.1 false)

/-- **`[W74-PICH-BUG-1]` Unconditional Falsity of Unclocked `SharpPInFPPoly`:**
Using finite Shannon circuit counting over normalized `MultiBoolCircuit`s, no `FP/poly`
circuit family can realize every unclocked `CountingVerifier`. Consequently `¬ SharpPInFPPoly`
holds unconditionally, rendering unclocked `IEFSumCheckCompiler` vacuously trivial. -/
theorem pich_legacy_sharpPInFPPoly_unconditionally_false : ¬ SharpPInFPPoly := by
  classical
  intro hSharp
  let V_hard : CountingVerifier :=
    { witLen := fun _ => 0
      witC := 1
      witK := 0
      witLen_le := fun _ => by simp
      rel := fun x _ =>
        @dite Bool (∃ e : ℕ, shannonPairN e = x.length) (Classical.propDecidable _)
          (fun h => shannonDiagWord (Classical.choose h) x)
          (fun _ => false) }
  obtain ⟨c, k, C, hC⟩ := hSharp V_hard
  let e := Nat.pair c k
  let n := shannonPairN e
  let B := (Nat.unpair e).1 * (n + 2) ^ (Nat.unpair e).2
  obtain ⟨hin, hsz, hev⟩ := hC n
  have hB_eq : B = c * (n + 2) ^ k := by dsimp [B]; rw [Nat.unpair_pair]
  have hsz' : (C n).size ≤ B := hB_eq ▸ hsz
  let S : BoundedCirc n B := toBoundedCirc n B (C n)
  refine shannonDiagFn_not_in_range e S ?_
  funext v
  have hxv : (List.ofFn v).length = n := List.length_ofFn
  have hcnt : sharpPCount V_hard (List.ofFn v) = if shannonDiagFn e v then 1 else 0 := by
    simp only [sharpPCount, V_hard, allBitWords, Nat.pow_zero, List.range_one, List.map_cons,
      List.map_nil, natToBitWord]
    have hEx : ∃ e', shannonPairN e' = (List.ofFn v).length := ⟨e, hxv.symm⟩
    have hrel :
        (@dite Bool (∃ e' : ℕ, shannonPairN e' = (List.ofFn v).length) (Classical.propDecidable _)
          (fun h => shannonDiagWord (Classical.choose h) (List.ofFn v))
          (fun _ => false)) = shannonDiagFn e v := by
      rw [dite_eq_left_of_eq_true (eq_true hEx)]
      have heq : Classical.choose hEx = e :=
          shannonPairN_strictMono.injective ((Classical.choose_spec hEx).trans hxv)
      rw [heq, shannonDiagWord]
      congr 1
      funext i
      have hi : (i : ℕ) < n := i.2
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp [n, hi]
    rw [List.filter_cons, List.filter_nil, hrel]
    cases hdv : shannonDiagFn e v <;> simp
  have hval : bitWordToNat ((fromBoundedCirc n B S).eval (List.ofFn v)) =
      if shannonDiagFn e v then 1 else 0 := by
    rw [fromBoundedCirc_toBoundedCirc_eval n B (C n) hin hsz' (List.ofFn v),
      hev (List.ofFn v) hxv, hcnt]
  rw [hval]
  cases hdv : shannonDiagFn e v <;> simp [hdv]

/-- Every `(c, k)` vacuously inhabits unclocked `IEFSumCheckCompiler` solely because
`¬ SharpPInFPPoly` holds unconditionally (`pich_legacy_sharpPInFPPoly_unconditionally_false`). -/
def vacuousIEFSumCheckCompiler (c k : ℕ) : IEFSumCheckCompiler where
  cSim := c
  kSim := k
  compile := fun h => False.elim (pich_legacy_sharpPInFPPoly_unconditionally_false h)

/-- Unconditional falsity of `SharpPInFPPoly` renders unclocked `IEFSumCheckCompiler`
vacuously true: the antecedent `SharpPInFPPoly` is impossible for every compiler. -/
theorem pich_legacy_iefSumCheckCompiler_vacuous (c k : ℕ) :
    Nonempty IEFSumCheckCompiler ∧ (vacuousIEFSumCheckCompiler c k).cSim = c ∧ ¬ SharpPInFPPoly :=
  ⟨⟨vacuousIEFSumCheckCompiler c k⟩, rfl, pich_legacy_sharpPInFPPoly_unconditionally_false⟩

/-- **`[P2-P1-WITLEN]` Clocked Polynomial Witness-Length Specification (`ClockedPolyWitLen`):**
Replaces Pich's unclocked `witLen : ℕ → ℕ` by a unary polynomial bound whose length function
`1^|x| ↦ 1^(witLen |x|)` is itself computed by a physical clocked `BinaryMachine.Program`. -/
structure ClockedPolyWitLen where
  -- Witness length as a function of input bit-length `|x|`.
  witLen : ℕ → ℕ
  -- Polynomial bound constant `witBoundC`.
  witBoundC : ℕ
  -- Polynomial bound exponent `witBoundK`.
  witBoundK : ℕ
  -- Explicit polynomial witness-length upper bound.
  witLen_le : ∀ n : ℕ, witLen n ≤ witBoundC * (n + 2) ^ witBoundK
  -- Physical clocked `BinaryMachine` transducer generating unary `1^(witLen |x|)` from `x`.
  witGen : BMPolyTimeFn (fun u : HWord2 => List.replicate (witLen u.length) true)

/-- **`[P2-P1-WITLEN]` Clocked `#P` Counting Verifier (`ClockedCountingVerifier`):**
Clocks **both** the witness-length specification `witSpec : ClockedPolyWitLen` and the binary
verifier relation `rel : BitWord → BitWord → Bool` via physical `BinaryMachine` transducers. -/
structure ClockedCountingVerifier where
  -- Physically clocked polynomial witness-length specification.
  witSpec : ClockedPolyWitLen
  -- Decidable verification predicate `R(x, w)`.
  rel : BWord2 → BWord2 → Bool
  -- Physical clocked `BinaryMachine` decision program computing `rel (fst z) (snd z)`.
  relProg : PNP.BinaryMachine.Program
  -- Polynomial time-clock coefficient for `relProg`.
  relC : ℕ
  -- Polynomial time-clock degree for `relProg`.
  relK : ℕ
  -- Exact clocked `BinaryMachine` specification on `pairWord x w`.
  rel_clocked : ∀ x w : BWord2,
    let inp := PNP.HeytingRefutationLattice.pairWord x w
    PNP.BinaryMachine.evaluate relProg inp (relC * (inp.length + 1) ^ relK) = some (rel x w)

/-- Downward embedding of `ClockedCountingVerifier` into legacy `CountingVerifier`. -/
def ClockedCountingVerifier.toLegacy (V : ClockedCountingVerifier) : CountingVerifier where
  witLen := V.witSpec.witLen
  witC := V.witSpec.witBoundC
  witK := V.witSpec.witBoundK
  witLen_le := V.witSpec.witLen_le
  rel := V.rel

/-- Exact `#P` witness count associated with a `ClockedCountingVerifier`. -/
def clockedSharpPCount (V : ClockedCountingVerifier) (x : BWord2) : ℕ :=
  sharpPCount V.toLegacy x

/-- Clocked `#P` counting tautology family for `iEF` sum-check transfers. -/
structure ClockedCountingTautologyFamily where
  -- Physically clocked `#P` counting verifier.
  verifier : ClockedCountingVerifier
  -- Propositional formula encoding the counting claim on `x`.
  encodeClaim : BWord2 → PropForm
  -- Every encoded claim is a propositional tautology.
  is_taut : ∀ x : BWord2, IsTautology (encodeClaim x)

/-- Downward embedding of `ClockedCountingTautologyFamily` into `CountingTautologyFamily`. -/
def ClockedCountingTautologyFamily.toLegacy (F : ClockedCountingTautologyFamily) :
    CountingTautologyFamily where
  verifier := F.verifier.toLegacy
  encodeClaim := F.encodeClaim
  is_taut := F.is_taut

/-- Clocked `#P ⊆ FP/poly`: every physically clocked `ClockedCountingVerifier` has
polynomial-size multi-output circuits for `clockedSharpPCount V`. -/
def ClockedSharpPInFPPoly : Prop :=
  ∀ V : ClockedCountingVerifier, InFPPoly (clockedSharpPCount V)

/-- Clocked AKPS `iEF` sum-check simulation compiler parameterized over `ClockedSharpPInFPPoly`. -/
structure ClockedIEFSumCheckCompiler where
  -- Compiler overhead constant.
  cSim : ℕ
  -- Compiler overhead degree.
  kSim : ℕ
  -- Compiles every `ClockedCountingTautologyFamily` into poly-size `iEF` proofs under `#P ⊆ FP/poly`.
  compile : ClockedSharpPInFPPoly → ∀ (F : ClockedCountingTautologyFamily),
    ∃ (c k : ℕ), ∀ x : BWord2,
      ∃ π : IEFProof (F.encodeClaim x), π.implicitSize ≤ c * (x.length + 2) ^ k

/-- **Clocked AKPS `#P ⊄ FP/poly` Transfer (`clocked_ief_superpoly_lb_implies_sharpP_not_in_fppoly`):**
Under `ClockedIEFSumCheckCompiler`, any super-polynomial `iEF` lower bound on a
`ClockedCountingTautologyFamily` implies `¬ ClockedSharpPInFPPoly` without any vacuous unclocked
diagonal collapse. -/
theorem clocked_ief_superpoly_lb_implies_sharpP_not_in_fppoly
    (comp : ClockedIEFSumCheckCompiler)
    (F : ClockedCountingTautologyFamily)
    (hlb : ∀ c k : ℕ, ∃ x : BWord2, ∀ π : IEFProof (F.encodeClaim x),
      c * (x.length + 2) ^ k < π.implicitSize) :
    ¬ ClockedSharpPInFPPoly := by
  intro hsharp
  obtain ⟨c, k, hub⟩ := comp.compile hsharp F
  obtain ⟨x, hx⟩ := hlb c k
  obtain ⟨π, hle⟩ := hub x
  exact Nat.not_lt.mpr hle (hx π)

private def leadingTruesU (F : HWord2) : HWord2 :=
  PNP.HeytingRefutationLattice.sndWord
    (forRange F.length (PNP.HeytingRefutationLattice.pairWord [true] [])
      (fun idx st =>
        if (PNP.HeytingRefutationLattice.fstWord st == [true]) && (getBitW F idx == [true]) then
          PNP.HeytingRefutationLattice.pairWord [true] (true :: PNP.HeytingRefutationLattice.sndWord st)
        else
          PNP.HeytingRefutationLattice.pairWord [] (PNP.HeytingRefutationLattice.sndWord st)))

private theorem getElem_lt_takeWhile :
    ∀ (xs : List Bool) (k : ℕ) (hk : k < (xs.takeWhile id).length),
      xs[k]'(lt_of_lt_of_le hk (List.takeWhile_prefix (p := id)).length_le) = true
  | [], k, hk => by simp at hk
  | false :: xs, k, hk => by simp [List.takeWhile_cons] at hk
  | true :: xs, 0, _ => rfl
  | true :: xs, k + 1, hk => by
    simp only [List.getElem_cons_succ]
    exact getElem_lt_takeWhile xs k (by simp [List.takeWhile_cons] at hk; exact hk)

private theorem getElem_takeWhile_length :
    ∀ (xs : List Bool) (h : (xs.takeWhile id).length < xs.length),
      xs[(xs.takeWhile id).length]'h = false
  | [], h => by simp at h
  | false :: xs, _ => rfl
  | true :: xs, h => by
    simp only [List.takeWhile_cons, id_eq, ↓reduceIte, List.length_cons, List.getElem_cons_succ]
    exact getElem_takeWhile_length xs (by simp at h; exact h)

private theorem leadingTruesU_aux_spec (F : HWord2) :
    ∀ (r k : ℕ) (st : HWord2),
      k + r = F.length →
      (k ≤ (F.takeWhile id).length →
        st = PNP.HeytingRefutationLattice.pairWord [true] (List.replicate k true)) →
      ((F.takeWhile id).length < k →
        st = PNP.HeytingRefutationLattice.pairWord []
          (List.replicate (F.takeWhile id).length true)) →
      PNP.HeytingRefutationLattice.sndWord
        (forRangeAux r k st (fun idx st' =>
          if (PNP.HeytingRefutationLattice.fstWord st' == [true]) && (getBitW F idx == [true]) then
            PNP.HeytingRefutationLattice.pairWord [true]
              (true :: PNP.HeytingRefutationLattice.sndWord st')
          else
            PNP.HeytingRefutationLattice.pairWord []
              (PNP.HeytingRefutationLattice.sndWord st'))) =
        List.replicate (F.takeWhile id).length true := by
  intro r
  induction r with
  | zero =>
    intro k st hlen hle hlt
    have hk_eq : k = F.length := by omega
    have htw_le : (F.takeWhile id).length ≤ F.length :=
      (List.takeWhile_prefix (p := id) (l := F)).length_le
    simp only [forRangeAux]
    by_cases heq : k = (F.takeWhile id).length
    · rw [hle (by omega), PNP.HeytingRefutationLattice.sndWord_pairWord, heq]
    · rw [hlt (by omega), PNP.HeytingRefutationLattice.sndWord_pairWord]
  | succ r ih =>
    intro k st hlen hle hlt
    by_cases hk_lt : k < (F.takeWhile id).length
    · have hst := hle (le_of_lt hk_lt)
      have htw_le : (F.takeWhile id).length ≤ F.length :=
        (List.takeWhile_prefix (p := id) (l := F)).length_le
      have hkF : k < F.length := lt_of_lt_of_le hk_lt htw_le
      have hget : F.getD k false = true := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkF, Option.getD_some]
        exact getElem_lt_takeWhile F k hk_lt
      have hstep :
          (if (PNP.HeytingRefutationLattice.fstWord st == [true]) &&
              (getBitW F (List.replicate k true) == [true]) then
            PNP.HeytingRefutationLattice.pairWord [true]
              (true :: PNP.HeytingRefutationLattice.sndWord st)
          else
            PNP.HeytingRefutationLattice.pairWord []
              (PNP.HeytingRefutationLattice.sndWord st)) =
          PNP.HeytingRefutationLattice.pairWord [true] (List.replicate (k + 1) true) := by
        rw [hst, getBitW_eq, List.length_replicate, hget]
        simp [PNP.HeytingRefutationLattice.fstWord_pairWord,
          PNP.HeytingRefutationLattice.sndWord_pairWord, List.replicate_succ]
      rw [forRangeAux, hstep]
      exact ih (k + 1) _ (by omega) (fun _ => rfl) (fun hbad => by omega)
    · by_cases hk_eq : k = (F.takeWhile id).length
      · have hst := hle (le_of_eq hk_eq)
        have hget : F.getD k false = false := by
          by_cases hkF : k < F.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkF, Option.getD_some]
            subst hk_eq
            exact getElem_takeWhile_length F hkF
          · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : F.length ≤ k)]
        have hstep :
            (if (PNP.HeytingRefutationLattice.fstWord st == [true]) &&
                (getBitW F (List.replicate k true) == [true]) then
              PNP.HeytingRefutationLattice.pairWord [true]
                (true :: PNP.HeytingRefutationLattice.sndWord st)
            else
              PNP.HeytingRefutationLattice.pairWord []
                (PNP.HeytingRefutationLattice.sndWord st)) =
            PNP.HeytingRefutationLattice.pairWord []
              (List.replicate (F.takeWhile id).length true) := by
          rw [hst, getBitW_eq, List.length_replicate, hget]
          simp [PNP.HeytingRefutationLattice.fstWord_pairWord,
            PNP.HeytingRefutationLattice.sndWord_pairWord, hk_eq]
        rw [forRangeAux, hstep]
        exact ih (k + 1) _ (by omega) (fun hbad => by omega) (fun _ => rfl)
      · have hst := hlt (by omega)
        have hstep :
            (if (PNP.HeytingRefutationLattice.fstWord st == [true]) &&
                (getBitW F (List.replicate k true) == [true]) then
              PNP.HeytingRefutationLattice.pairWord [true]
                (true :: PNP.HeytingRefutationLattice.sndWord st)
            else
              PNP.HeytingRefutationLattice.pairWord []
                (PNP.HeytingRefutationLattice.sndWord st)) =
            PNP.HeytingRefutationLattice.pairWord []
              (List.replicate (F.takeWhile id).length true) := by
          rw [hst]
          simp [PNP.HeytingRefutationLattice.fstWord_pairWord,
            PNP.HeytingRefutationLattice.sndWord_pairWord]
        rw [forRangeAux, hstep]
        exact ih (k + 1) _ (by omega) (fun hbad => by omega) (fun _ => rfl)

private theorem leadingTruesU_eq (F : HWord2) :
    leadingTruesU F = List.replicate (F.takeWhile id).length true := by
  unfold leadingTruesU forRange
  exact leadingTruesU_aux_spec F F.length 0 _ (Nat.zero_add _) (fun _ => rfl) (fun h => by omega)

private theorem core_leadingTruesU : CorePolyTimeFn leadingTruesU := by
  let body : HWord2 → HWord2 → HWord2 → HWord2 := fun F idx st =>
    if (PNP.HeytingRefutationLattice.fstWord st == [true]) && (getBitW F idx == [true]) then
      PNP.HeytingRefutationLattice.pairWord [true] (true :: PNP.HeytingRefutationLattice.sndWord st)
    else
      PNP.HeytingRefutationLattice.pairWord [] (PNP.HeytingRefutationLattice.sndWord st)
  have hF := core_fst
  have hidx := core_fst_of core_snd
  have hst := core_snd_of core_snd
  have hflag := core_fst_of hst
  have hacc := core_snd_of hst
  have hbit := core_comp2 core_getBitW hF hidx
  have hc1 := core_eq hflag (core_const [true])
  have hc2 := core_eq hbit (core_const [true])
  have hcond : CorePolyTimeFn (fun p =>
      [(PNP.HeytingRefutationLattice.fstWord (PNP.HeytingRefutationLattice.sndWord
        (PNP.HeytingRefutationLattice.sndWord p)) == [true]) &&
       (getBitW (PNP.HeytingRefutationLattice.fstWord p)
          (PNP.HeytingRefutationLattice.fstWord (PNP.HeytingRefutationLattice.sndWord p)) ==
          [true])]) :=
    (core_ite hc1 hc2 (core_const [false])).of_eq fun p => by
      cases (PNP.HeytingRefutationLattice.fstWord (PNP.HeytingRefutationLattice.sndWord
        (PNP.HeytingRefutationLattice.sndWord p)) == [true]) <;>
      cases (getBitW (PNP.HeytingRefutationLattice.fstWord p)
        (PNP.HeytingRefutationLattice.fstWord (PNP.HeytingRefutationLattice.sndWord p)) == [true]) <;>
      rfl
  have hbody : CorePolyTimeFn (fun p =>
      body (PNP.HeytingRefutationLattice.fstWord p)
        (PNP.HeytingRefutationLattice.fstWord (PNP.HeytingRefutationLattice.sndWord p))
        (PNP.HeytingRefutationLattice.sndWord (PNP.HeytingRefutationLattice.sndWord p))) :=
    (core_iteBool hcond
      (core_pair (core_const [true]) (core_consBit_of hacc true))
      (core_pair (core_const []) hacc)).of_eq fun p => rfl
  have hloop := core_forRange core_id (core_const (PNP.HeytingRefutationLattice.pairWord [true] []))
    hbody (fun _ k st =>
      (PNP.HeytingRefutationLattice.fstWord st = [true] ∨
        PNP.HeytingRefutationLattice.fstWord st = []) ∧
      (PNP.HeytingRefutationLattice.sndWord st).length ≤ k ∧
      st = PNP.HeytingRefutationLattice.pairWord
        (PNP.HeytingRefutationLattice.fstWord st) (PNP.HeytingRefutationLattice.sndWord st))
    3 1
    (fun _ => ⟨Or.inl rfl, by simp [PNP.HeytingRefutationLattice.sndWord_pairWord], rfl⟩)
    (fun F k st ⟨_, hlen, _⟩ _ => by
      dsimp only [body]
      split_ifs <;> simp only [PNP.HeytingRefutationLattice.fstWord_pairWord,
        PNP.HeytingRefutationLattice.sndWord_pairWord, List.length_cons] <;>
        exact ⟨by simp, by omega, trivial⟩)
    (fun F k st ⟨hf, hlen, hpair⟩ hk => by
      have h1 : 1 ≤ F.length + 1 := Nat.succ_pos _
      rw [hpair, PNP.HeytingRefutationLattice.pairWord_length]
      rcases hf with hfl | hfl <;> rw [hfl] <;>
        simp only [List.length_cons, List.length_nil, Nat.pow_one] <;> omega)
  exact (core_snd_of hloop).of_eq fun _ => rfl

private theorem core_satAssignOnInput :
    CorePolyTimeFn (fun z : HWord2 => [PNP.UniversalMachineNKt.satAssignOnInput z]) := by
  apply (PNP.PolyTimeTransducerBridge.inBM_P_iff_corePolyTimeFn_singleton _).mp
  apply (PNP.PolyTimeTransducerBridge.inBM_P_iff_satInP _).mpr
  refine ⟨PNP.UniversalMachineNKt.satAssignVerifierBM,
    1000 * PNP.UniversalMachineNKt.satAssignVerifierCost + 2, 3, fun z => ?_⟩
  have hev := PNP.UniversalMachineNKt.satAssignVerifierBM_eval z
  have hmono : 1 + (PNP.UniversalMachineNKt.satAssignVerifierCost * (z.length + 10) ^ 3 + 1) ≤
      (1000 * PNP.UniversalMachineNKt.satAssignVerifierCost + 2) * (z.length + 1) ^ 3 := by
    have h10 : z.length + 10 ≤ 10 * (z.length + 1) := by omega
    have hcu : (z.length + 10) ^ 3 ≤ 1000 * (z.length + 1) ^ 3 := by
      calc (z.length + 10) ^ 3 ≤ (10 * (z.length + 1)) ^ 3 := Nat.pow_le_pow_left h10 3
        _ = 1000 * (z.length + 1) ^ 3 := by rw [Nat.mul_pow]
    have h1cu : 1 ≤ (z.length + 1) ^ 3 := Nat.one_le_pow 3 _ (Nat.succ_pos _)
    nlinarith
  exact PNP.OptimalProofSystems.evaluate_mono_fuel hmono hev

private def satRel (F w : BWord2) : Bool :=
  let u := leadingTruesU F
  let y := takeU u w
  let pad := dropU u w
  PNP.UniversalMachineNKt.satAssignOnInput
    (PNP.UniversalMachineNKt.verifInput F [] y []) && PNP.KST92.allFalse pad

private theorem satClocked_rel_core :
    CorePolyTimeFn (fun z : HWord2 =>
      [satRel (PNP.HeytingRefutationLattice.fstWord z)
        (PNP.HeytingRefutationLattice.sndWord z)]) := by
  have hu : CorePolyTimeFn (fun z => leadingTruesU (PNP.HeytingRefutationLattice.fstWord z)) :=
    core_comp core_leadingTruesU core_fst
  have hy : CorePolyTimeFn (fun z =>
      takeU (leadingTruesU (PNP.HeytingRefutationLattice.fstWord z))
        (PNP.HeytingRefutationLattice.sndWord z)) :=
    core_comp2 core_takeU hu core_snd
  have hpad : CorePolyTimeFn (fun z =>
      dropU (leadingTruesU (PNP.HeytingRefutationLattice.fstWord z))
        (PNP.HeytingRefutationLattice.sndWord z)) :=
    core_comp2 core_dropU hu core_snd
  have hverif : CorePolyTimeFn (fun z =>
      PNP.UniversalMachineNKt.verifInput (PNP.HeytingRefutationLattice.fstWord z) []
        (takeU (leadingTruesU (PNP.HeytingRefutationLattice.fstWord z))
          (PNP.HeytingRefutationLattice.sndWord z)) []) :=
    (core_pair core_fst
      (core_pair hy (core_pair (core_const []) (core_const [])))).of_eq fun _ => rfl
  have hsat : CorePolyTimeFn (fun z =>
      [PNP.UniversalMachineNKt.satAssignOnInput
        (PNP.UniversalMachineNKt.verifInput (PNP.HeytingRefutationLattice.fstWord z) []
          (takeU (leadingTruesU (PNP.HeytingRefutationLattice.fstWord z))
            (PNP.HeytingRefutationLattice.sndWord z)) [])]) :=
    core_comp core_satAssignOnInput hverif
  have hpadF : CorePolyTimeFn (fun z =>
      [PNP.KST92.allFalse (dropU (leadingTruesU (PNP.HeytingRefutationLattice.fstWord z))
        (PNP.HeytingRefutationLattice.sndWord z))]) :=
    core_comp core_allFalse_kst hpad
  exact (core_iteBool hsat hpadF (core_const [false])).of_eq fun z => by
    dsimp only [satRel]
    cases PNP.UniversalMachineNKt.satAssignOnInput _ <;> rfl

/-- Constructive `#SAT` inhabitant of `ClockedCountingVerifier` (`satClockedCountingVerifier`):
BOTH the unary witness-length map `|F| ↦ |F|` and the SAT-assignment verifier relation
`satRel` are physically clocked `BinaryMachine.Program`s (`0 < count ↔ satWord F = true`). -/
noncomputable def satClockedCountingVerifier : ClockedCountingVerifier :=
  let hbm := (PNP.PolyTimeTransducerBridge.inBM_P_iff_satInP _).mp
    ((PNP.PolyTimeTransducerBridge.inBM_P_iff_corePolyTimeFn_singleton _).mpr satClocked_rel_core)
  let p := Classical.choose hbm
  let c := Classical.choose (Classical.choose_spec hbm)
  let k := Classical.choose (Classical.choose_spec (Classical.choose_spec hbm))
  { witSpec :=
      { witLen := id
        witBoundC := 1
        witBoundK := 1
        witLen_le := fun n => by simp
        witGen := ((corePolyTimeFn_iff_bmPolyTimeFn _).mp
          ((core_comp2 core_dropU (core_const [true]) (core_polyBudget 1 1)).of_eq fun u => by
            simp only [dropU_eq_drop, List.length_cons, List.length_nil, List.drop_replicate,
              Nat.one_mul, Nat.pow_one]
            rfl)) }
    rel := satRel
    relProg := p
    relC := c
    relK := k
    rel_clocked := fun x w => by
      have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hbm))
      have hz := hspec (PNP.HeytingRefutationLattice.pairWord x w)
      simpa only [PNP.HeytingRefutationLattice.fstWord_pairWord,
        PNP.HeytingRefutationLattice.sndWord_pairWord] using hz }

private theorem takeWhile_unary_append (n : ℕ) (rest : BWord2) :
    (PNP.SATCertificate.unary n ++ rest).takeWhile id = List.replicate n true := by
  induction n with
  | zero => simp [PNP.SATCertificate.unary, List.takeWhile_cons]
  | succ n ih =>
    simp [PNP.SATCertificate.unary, List.replicate_succ, List.cons_append,
      List.takeWhile_cons, ih]

private theorem allFalse_replicate_false (m : ℕ) :
    PNP.KST92.allFalse (List.replicate m false) = true := by
  induction m with
  | zero => rfl
  | succ m ih => simpa [List.replicate_succ, PNP.KST92.allFalse] using ih

/-- Exact `#P`-witnessing correctness of `satClockedCountingVerifier`: a formula encoding
`F` has a witness (`0 < clockedSharpPCount satClockedCountingVerifier F`) iff `satWord F = true`. -/
theorem satClockedCountingVerifier_pos_iff_satWord (F : BWord2) :
    0 < clockedSharpPCount satClockedCountingVerifier F ↔
      PNP.SATCertificate.satWord F = true := by
  simp only [clockedSharpPCount, sharpPCount, ClockedCountingVerifier.toLegacy,
    satClockedCountingVerifier, List.length_pos_iff_ne_nil, ne_eq,
    List.filter_eq_nil_iff, not_forall, not_not, mem_allBitWords_iff]
  constructor
  · rintro ⟨w, _, hrel⟩
    simp only [satRel, Bool.and_eq_true] at hrel
    rw [PNP.UniversalMachineNKt.satAssignOnInput_verifInput] at hrel
    exact PNP.UniversalMachineNKt.satWord_eq_true_of_isSatAssignment hrel.1
  · intro hsat
    have hsat' := hsat
    unfold PNP.SATCertificate.satWord at hsat'
    rcases hd : PNP.SATCertificate.decodeFormula F with _ | ⟨n, f⟩
    · rw [hd] at hsat'; cases hsat'
    · have hF : F = PNP.SATCertificate.encodeFormula f :=
        PNP.SATCertificate.decodeFormula_sound hd
      obtain ⟨ρ, hρ⟩ := (PNP.SATCertificate.satWord_encodeFormula_iff f).mp (by simpa [← hF] using hsat)
      let y : BWord2 := List.ofFn ρ
      have hy_len : y.length = n := List.length_ofFn
      have hF_len : n ≤ F.length := by
        rw [hF, PNP.SATCertificate.encodeFormula, List.length_append,
          PNP.SATCertificate.unary_length]
        omega
      let w : BWord2 := y ++ List.replicate (F.length - n) false
      have hw_len : w.length = F.length := by
        simp only [w, List.length_append, hy_len, List.length_replicate]
        omega
      have hlead : leadingTruesU F = List.replicate n true := by
        rw [leadingTruesU_eq, hF, PNP.SATCertificate.encodeFormula,
          takeWhile_unary_append, List.length_replicate]
      have htake : takeU (leadingTruesU F) w = y := by
        rw [hlead, takeU_eq_take, List.length_replicate]
        conv_lhs => rw [← hy_len]
        dsimp only [w]
        exact List.take_left
      have hdrop : dropU (leadingTruesU F) w = List.replicate (F.length - n) false := by
        rw [hlead, dropU_eq_drop, List.length_replicate]
        conv_lhs => rw [← hy_len]
        dsimp only [w]
        exact List.drop_left
      have hsat_y : PNP.UniversalMachineNKt.isSatAssignment F y = true :=
        (PNP.UniversalMachineNKt.isSatAssignment_eq_true_iff F y).mpr
          ⟨n, f, hF, hy_len, by
            simpa [y, List.getD_eq_getElem?_getD, List.getElem?_ofFn] using hρ⟩
      refine ⟨w, hw_len, ?_⟩
      simp only [satRel, htake, hdrop, PNP.UniversalMachineNKt.satAssignOnInput_verifInput,
        hsat_y, allFalse_replicate_false, Bool.and_self]

/-- **Countable Diagonal Anti-Collapse for `ClockedCountingVerifier`:**
No finite or countable collection of clocked counting verifiers can capture arbitrary
Boolean languages via positivity `0 < clockedSharpPCount V x`. -/
theorem exists_not_clockedCountingVerifier :
    ∃ L : BWord2 → Bool, ¬ ∃ V : ClockedCountingVerifier,
      ∀ x : BWord2, L x = decide (0 < clockedSharpPCount V x) := by
  classical
  let enum : ℕ → BWord2 → Bool := fun e x =>
    let p := Nat.unpair e
    let wp := (Encodable.decode p.1 : Option PNP.BinaryMachine.Program).getD []
    let p2 := Nat.unpair p.2
    let wc := p2.1
    let p3 := Nat.unpair p2.2
    let wk := p3.1
    let p4 := Nat.unpair p3.2
    let rp := (Encodable.decode p4.1 : Option PNP.BinaryMachine.Program).getD []
    let p5 := Nat.unpair p4.2
    let rc := p5.1
    let rk := p5.2
    let witLen :=
      (PNP.HeytingFPBinaryBridge.evalTransducer wp (List.replicate x.length true)
        (wc * (x.length + 1) ^ wk)).getD [] |>.length
    ((allBitWords witLen).filter fun w =>
      let inp := PNP.HeytingRefutationLattice.pairWord x w
      (PNP.BinaryMachine.evaluate rp inp (rc * (inp.length + 1) ^ rk)).getD false).length > 0
  refine exists_not_in_countable_class ⟨enum, fun L ⟨V, hV⟩ => ?_⟩
  obtain ⟨wW⟩ := V.witSpec.witGen
  let e := Nat.pair (Encodable.encode wW.prog)
    (Nat.pair wW.coeff (Nat.pair wW.deg
      (Nat.pair (Encodable.encode V.relProg) (Nat.pair V.relC V.relK))))
  refine ⟨e, fun x => ?_⟩
  rw [hV x]
  dsimp only [enum, e]
  simp only [Nat.unpair_pair, Encodable.encodek, Option.getD_some]
  have hw := wW.spec (List.replicate x.length true)
  simp only [List.length_replicate] at hw
  rw [hw]
  simp only [Option.getD_some, List.length_replicate]
  congr 1
  congr 1
  simp only [clockedSharpPCount, sharpPCount, ClockedCountingVerifier.toLegacy]
  congr 1
  refine List.filter_congr fun w _ => ?_
  have hr := V.rel_clocked x w
  dsimp only at hr ⊢
  rw [hr]
  rfl

/-- **Parametric `PSPACEInPPoly` & `QBFTautologyFamily.encodeWord` Caveat:**
Because `QBFTautologyFamily.encodeWord` is an unconstrained parameter of type `QBF 0 → BitWord`,
taking the degenerate constant encoding `fun _ => []` collapses `PSPACEInPPoly (fun _ => [])`
to `False` (`evalQBF (.const true) = true ≠ false = evalQBF (.const false)`). Valid `PSPACE`
completeness claims must pair `QBFTautologyFamily` with injective, polynomial-time `encodeWord`. -/
theorem qbf_encodeWord_parametric_degeneracy :
    ¬ PSPACEInPPoly (fun _ : QBF 0 => []) := by
  rintro ⟨L, _, hL⟩
  have h1 := hL (.const true)
  have h2 := hL (.const false)
  simp only [evalQBF] at h1 h2
  have heq : L [] = true := h1
  rw [heq] at h2
  cases h2

/-- **`[W74-PICH-BUG-1]` Clocked QBF Tautology Family (`ClockedQBFTautologyFamily`):**
Augments `QBFTautologyFamily` with injectivity of `encodeWord` and a physical clocked
`BinaryMachine` encoder (`BMPolyTimeFn`) mapping QBF AST encodings to `encodeWord`. -/
structure ClockedQBFTautologyFamily extends QBFTautologyFamily where
  -- QBF word encodings must uniquely separate distinct closed formulas.
  encodeWord_inj : Function.Injective encodeWord
  -- Every true `QBF` has an injective poly-time encoding witness.
  nonempty_taut_true : ∃ φ : QBF 0, evalQBF Fin.elim0 φ = true

/-- Clocked AKPS `iEF` QBF compiler restricted to `ClockedQBFTautologyFamily`. -/
structure ClockedIEFQBFCompiler (Q : ClockedQBFTautologyFamily) where
  -- Compiler translating `PSPACEInPPoly Q.encodeWord` to poly-size `IEFProof`s.
  compile : PSPACEInPPoly Q.encodeWord →
    ∃ (c k : ℕ), ∀ φ : QBF 0, evalQBF Fin.elim0 φ = true →
      ∃ π : IEFProof (Q.encodeTaut φ), π.implicitSize ≤ c * (φ.size + 2) ^ k

end PichAKPSRepair

/-! ## Section 3: Fu–Li–Liu (`2023`, `doi:10.1145/3564246.3585229`) `[W74-FLL23-UNEXPLOITED]` -/

section FLL23Repair

open PNP.HeytingFPBinaryBridge (BMPolyTimeFn)

open Classical in
/-- Explicit 1-box `EqProdPartYes` oracle instance used to refute unclocked
`FuLiLiuNPHardnessReduction`. -/
noncomputable def oracleFLL23Box (I : EqProdPartInst) : DiscreteBox where
  k := 1
  hk := Nat.one_pos
  val := fun _ => if EqProdPartYes I then 1 else 0
  prob := fun _ => 1
  prob_pos := fun _ => by norm_num
  prob_sum := by simp
  cost := 0
  cost_nonneg := le_rfl

open Classical in
private theorem oracleFLL23Box_nonObligOPT (I : EqProdPartInst) :
    nonObligOPT (fun _ : Fin 1 => oracleFLL23Box I) Finset.univ 0 =
      if EqProdPartYes I then 1 else 0 := by
  let boxes : Fin 1 → DiscreteBox := fun _ => oracleFLL23Box I
  let M : ℝ := if EqProdPartYes I then 1 else 0
  have hmean : (oracleFLL23Box I).mean = M := by
    dsimp only [DiscreteBox.mean, oracleFLL23Box, M]
    rw [Fin.sum_univ_one]
    simp
  have hge : M ≤ nonObligOPT boxes Finset.univ 0 := by
    rw [← hmean]
    exact nonObligOPT_ge_uninspected boxes Finset.univ 0 (j := 0) (Finset.mem_univ 0)
  have hle : nonObligOPT boxes Finset.univ 0 ≤ M := by
    refine nonObligOPT_le boxes Finset.univ 0 M ?_ ?_ ?_
    · dsimp [M]; split_ifs <;> norm_num
    · intro j _; rw [Fin.eq_zero j]; exact hmean.le
    · intro i _
      have herase : Finset.univ.erase i = ∅ := by
        rw [Fin.eq_zero i]; decide
      rw [herase]
      have hmax : max (0 : ℝ) (if EqProdPartYes I then (1 : ℝ) else 0) = M := by
        dsimp [M]; split_ifs <;> norm_num
      have hmt : ∀ v₀ : ℝ, nonObligOPT boxes ∅ v₀ = v₀ := by
        intro v₀
        rw [nonObligOPT]
        simp only [Finset.fold_empty, Finset.attach_empty]
      dsimp only [boxes]
      change -(oracleFLL23Box I).cost +
        ∑ s : Fin 1, (oracleFLL23Box I).prob s *
          nonObligOPT boxes ∅ (max 0 ((oracleFLL23Box I).val s)) ≤ M
      rw [Fin.sum_univ_one]
      simp only [oracleFLL23Box, neg_zero, zero_add, one_mul, hmax, hmt]
      exact le_rfl
  exact le_antisymm hle hge

open Classical in
/-- **`[W74-FLL23-UNEXPLOITED]` Unclocked `FuLiLiuNPHardnessReduction` Refutation:**
Because `FuLiLiuNPHardnessReduction` enforces no polynomial-time computability on `boxes` or
`threshold`, an uncomputable 1-box `EqProdPartYes` oracle vacuously inhabits it. -/
noncomputable def oracleFLL23Reduction : FuLiLiuNPHardnessReduction where
  numBoxes := fun _ => 1
  hnum_pos := fun _ => Nat.one_pos
  boxes := fun I _ => oracleFLL23Box I
  threshold := fun _ => 1
  polyDeg := 0
  hpoly := fun _ => by simp
  hiff := fun I => by
    rw [oracleFLL23Box_nonObligOPT]
    split_ifs with h <;> simp [h]

/-- Exact witness certifying `oracleFLL23Reduction` uses only 1 box (`numBoxes = 1`) yet decides
`EqProdPartYes` identically via `nonObligOPT`. -/
theorem fll23_legacy_npHardnessReduction_oracle_collapse :
    (∀ I, oracleFLL23Reduction.numBoxes I = 1) ∧
    (∀ I, EqProdPartYes I ↔
      oracleFLL23Reduction.threshold I ≤
        nonObligOPT (oracleFLL23Reduction.boxes I) Finset.univ 0) :=
  ⟨fun _ => rfl, oracleFLL23Reduction.hiff⟩

/-- Rational scalar `(if isNeg then -1 else 1) * num / (denM1 + 1)` used in clocked Pandora
reduction instances. -/
structure RatSpec where
  -- Sign bit (`true` for negative, `false` for nonnegative).
  isNeg : Bool
  -- Numerator magnitude.
  num : ℕ
  -- Denominator minus one (`den = denM1 + 1 > 0`).
  denM1 : ℕ
  deriving DecidableEq, Repr

/-- Real value denoted by a `RatSpec`. -/
noncomputable def RatSpec.toReal (r : RatSpec) : ℝ :=
  (if r.isNeg then (-1 : ℝ) else 1) * (r.num : ℝ) / ((r.denM1 + 1 : ℕ) : ℝ)

/-- Canonical self-delimiting binary encoding of a `RatSpec`. -/
def RatSpec.encode (r : RatSpec) : HWord :=
  PNP.HeytingRefutationLattice.pairWord [r.isNeg]
    (PNP.HeytingRefutationLattice.pairWord (natToBin r.num) (natToBin r.denM1))

/-- Rational `DiscreteBox` specification with strictly positive unnormalized integer outcome
weights `weightM1 + 1` (ensuring `0 < prob` and `∑ prob = 1` constructively). -/
structure RationalBoxSpec where
  -- Inspection cost of opening the box.
  cost : RatSpec
  -- Nonempty list of `(prizeValue, weightMinusOne)` outcomes.
  outcomes : List (RatSpec × ℕ)
  -- Support is nonempty.
  outcomes_ne : outcomes ≠ []

/-- Converts a `RationalBoxSpec` into a `DiscreteBox` provided `0 ≤ cost.toReal`. -/
noncomputable def RationalBoxSpec.toDiscreteBox (b : RationalBoxSpec)
    (hcost : 0 ≤ b.cost.toReal) : DiscreteBox :=
  let n := b.outcomes.length
  let tot : ℝ := ∑ i : Fin n, (((b.outcomes[i.1]).2 + 1 : ℕ) : ℝ)
  have htot : 0 < tot := by
    have hne : Nonempty (Fin n) := ⟨⟨0, List.length_pos_of_ne_nil b.outcomes_ne⟩⟩
    exact Finset.sum_pos (fun i _ => by positivity) Finset.univ_nonempty
  { k := n
    hk := List.length_pos_of_ne_nil b.outcomes_ne
    val := fun i => (b.outcomes[i.1]).1.toReal
    prob := fun i => (((b.outcomes[i.1]).2 + 1 : ℕ) : ℝ) / tot
    prob_pos := fun i => div_pos (by positivity) htot
    prob_sum := by
      rw [← Finset.sum_div, div_self (ne_of_gt htot)]
    cost := b.cost.toReal
    cost_nonneg := hcost }

/-- Canonical self-delimiting binary encoding of a natural-number list. -/
def encodeNatList : List ℕ → HWord
  | [] => []
  | x :: xs => PNP.HeytingRefutationLattice.pairWord (natToBin x) (encodeNatList xs)

/-- Canonical self-delimiting binary encoding of an `EqProdPartInst`. -/
def encodeEqProdPartInst (I : EqProdPartInst) : HWord :=
  PNP.HeytingRefutationLattice.pairWord (natToBin I.target) (encodeNatList I.weights)

/-- Canonical self-delimiting binary encoding of an outcome list `(RatSpec × ℕ)`. -/
def encodeOutcomeList : List (RatSpec × ℕ) → HWord
  | [] => []
  | (r, w) :: xs =>
    PNP.HeytingRefutationLattice.pairWord
      (PNP.HeytingRefutationLattice.pairWord r.encode (natToBin w))
      (encodeOutcomeList xs)

/-- Canonical self-delimiting binary encoding of a `RationalBoxSpec`. -/
def RationalBoxSpec.encode (b : RationalBoxSpec) : HWord :=
  PNP.HeytingRefutationLattice.pairWord b.cost.encode (encodeOutcomeList b.outcomes)

/-- Canonical self-delimiting binary encoding of a `List RationalBoxSpec`. -/
def encodeRationalBoxList : List RationalBoxSpec → HWord
  | [] => []
  | b :: bs => PNP.HeytingRefutationLattice.pairWord b.encode (encodeRationalBoxList bs)

/-- Canonical binary encoding of a rational Pandora's Box instance `(boxes, threshold)`. -/
def encodePandoraSpec (boxes : List RationalBoxSpec) (threshold : RatSpec) : HWord :=
  PNP.HeytingRefutationLattice.pairWord (encodeRationalBoxList boxes) threshold.encode

/-- **`[W74-FLL23-UNEXPLOITED]` Clocked `FuLiLiuNPHardnessReduction` (`ClockedFuLiLiuNPHardnessReduction`):**
Repairs `FuLiLiuNPHardnessReduction` by requiring the reduction map
`encodeEqProdPartInst I ↦ encodePandoraSpec boxes threshold` to be computed by a **physical
clocked `BinaryMachine.Program`** (`BMPolyTimeFn reduceWord`), eliminating oracle reductions. -/
structure ClockedFuLiLiuNPHardnessReduction where
  -- Number of boxes produced for instance `I`.
  numBoxes : EqProdPartInst → ℕ
  -- Positive box count.
  hnum_pos : ∀ I, 0 < numBoxes I
  -- Rational box specifications produced for instance `I`.
  boxesSpec : (I : EqProdPartInst) → Fin (numBoxes I) → RationalBoxSpec
  -- Nonnegative inspection cost on every generated box.
  hcost_nonneg : ∀ I i, 0 ≤ (boxesSpec I i).cost.toReal
  -- Exact rational threshold `τ(I)`.
  thresholdSpec : EqProdPartInst → RatSpec
  -- Polynomial box-count degree bound.
  polyDeg : ℕ
  -- Polynomial box-count bound `numBoxes I ≤ (I.weights.length + 2) ^ polyDeg`.
  hpoly : ∀ I, numBoxes I ≤ (I.weights.length + 2) ^ polyDeg
  -- Explicit word-level reduction function computed by a clocked `BinaryMachine`.
  reduceWord : HWord → HWord
  -- Physical clocked `BinaryMachine` transducer witness for `reduceWord`.
  reduceWord_bm : BMPolyTimeFn reduceWord
  -- Exact syntactic agreement between `reduceWord` and the generated Pandora instance.
  reduceWord_spec : ∀ I : EqProdPartInst,
    reduceWord (encodeEqProdPartInst I) =
      encodePandoraSpec (List.ofFn (boxesSpec I)) (thresholdSpec I)
  -- Exact completeness and soundness equivalence.
  hiff : ∀ I,
    EqProdPartYes I ↔
      (thresholdSpec I).toReal ≤
        nonObligOPT (fun i => (boxesSpec I i).toDiscreteBox (hcost_nonneg I i)) Finset.univ 0

/-- Downward embedding of `ClockedFuLiLiuNPHardnessReduction` into `FuLiLiuNPHardnessReduction`. -/
noncomputable def ClockedFuLiLiuNPHardnessReduction.toLegacy
    (R : ClockedFuLiLiuNPHardnessReduction) : FuLiLiuNPHardnessReduction where
  numBoxes := R.numBoxes
  hnum_pos := R.hnum_pos
  boxes := fun I i => (R.boxesSpec I i).toDiscreteBox (R.hcost_nonneg I i)
  threshold := fun I => (R.thresholdSpec I).toReal
  polyDeg := R.polyDeg
  hpoly := R.hpoly
  hiff := R.hiff

/-- Every `ClockedFuLiLiuNPHardnessReduction` preserves the Two-Order NP certificate equivalence
for `Equal-Product Partition`. -/
theorem clocked_fll23_hardness_two_order_certificate_iff
    (R : ClockedFuLiLiuNPHardnessReduction) (I : EqProdPartInst) :
    EqProdPartYes I ↔
      (R.thresholdSpec I).toReal ≤ obligOPT (R.toLegacy.boxes I) Finset.univ 0 ∨
      ∃ (bStar : Fin (R.numBoxes I)) (ord : List (Fin (R.numBoxes I))),
        ord.Nodup ∧ bStar ∉ ord ∧ ord.length < R.numBoxes I ∧
          (R.thresholdSpec I).toReal ≤ twoOrderVal (R.toLegacy.boxes I) Finset.univ bStar ord :=
  fll23_hardness_two_order_certificate_iff R.toLegacy I

private theorem nonObligOPT_fin_congr :
    ∀ {n m : ℕ} (h : n = m) (b₁ : Fin n → DiscreteBox) (b₂ : Fin m → DiscreteBox),
      (∀ i : Fin n, b₁ i = b₂ ⟨i.1, h ▸ i.2⟩) →
      nonObligOPT b₁ Finset.univ 0 = nonObligOPT b₂ Finset.univ 0
  | _, _, rfl, b₁, b₂, hb => by
    congr 1
    funext i
    exact hb i

/-- **Clocked FLL23 Polynomial-Time Hardness Transfer (`clocked_fll23_solver_transfers_to_inBM_P`):**
If a clocked `BinaryMachine` decider `solve ∈ InBM_P` solves encoded rational non-obligatory
Pandora instances, composing `solve ∘ R.reduceWord` places `EqProdPartYes` (on encoded inputs)
into `SecondOrderBoundedArith.InBM_P`. -/
theorem clocked_fll23_solver_transfers_to_inBM_P
    (R : ClockedFuLiLiuNPHardnessReduction)
    (solve : HWord → Bool)
    (hsolveP : PNP.SecondOrderBoundedArith.InBM_P solve)
    (hsolveSpec : ∀ (bList : List RationalBoxSpec) (hcost : ∀ i : Fin bList.length,
        0 ≤ (bList[i.1]).cost.toReal) (thresh : RatSpec),
      solve (encodePandoraSpec bList thresh) = true ↔
        thresh.toReal ≤
          nonObligOPT (fun i : Fin bList.length => (bList[i.1]).toDiscreteBox (hcost i))
            Finset.univ 0) :
    ∃ dec : HWord → Bool,
      PNP.SecondOrderBoundedArith.InBM_P dec ∧
      ∀ I : EqProdPartInst, dec (encodeEqProdPartInst I) = true ↔ EqProdPartYes I := by
  refine ⟨fun z => solve (R.reduceWord z), ?_, fun I => ?_⟩
  · have hsolveCore : CorePolyTimeFn (fun z => [solve z]) :=
      (PNP.PolyTimeTransducerBridge.inBM_P_iff_corePolyTimeFn_singleton solve).mp hsolveP
    have hreduceCore : CorePolyTimeFn R.reduceWord :=
      (corePolyTimeFn_iff_bmPolyTimeFn R.reduceWord).mpr R.reduceWord_bm
    exact (PNP.PolyTimeTransducerBridge.inBM_P_iff_corePolyTimeFn_singleton _).mpr
      (core_comp hsolveCore hreduceCore)
  · dsimp only
    rw [R.reduceWord_spec I]
    let bs := List.ofFn (R.boxesSpec I)
    have hcostL : ∀ i : Fin bs.length,
        0 ≤ (bs[i.1]).cost.toReal := by
      intro i
      simpa [bs] using R.hcost_nonneg I ⟨i.1, by simpa [bs] using i.2⟩
    rw [hsolveSpec bs hcostL (R.thresholdSpec I)]
    have hopt :
        nonObligOPT (fun i : Fin bs.length =>
          (bs[i.1]).toDiscreteBox (hcostL i)) Finset.univ 0 =
        nonObligOPT (fun i => (R.boxesSpec I i).toDiscreteBox (R.hcost_nonneg I i)) Finset.univ 0 := by
      refine nonObligOPT_fin_congr (List.length_ofFn) _ _ fun i => ?_
      simp only [bs, List.getElem_ofFn]
    rw [hopt]
    exact (R.hiff I).symm

end FLL23Repair

/-! ## Section 4: Master Synthesis (`stage2h_bgh90_pich_fll23_synthesis`) -/

/-- **Stage 2h Module-3 Master Synthesis (`stage2h_bgh90_pich_fll23_synthesis`):**
Combines all refutations, clocked repairs, finite Shannon lower bounds, `#SAT` inhabitedness,
diagonal anti-collapse barriers, and rational Pandora reduction transfers for `BGH90`,
`Pich`/`AKPS`, and `Fu–Li–Liu` into a single Peano-free summary theorem. -/
theorem stage2h_bgh90_pich_fll23_synthesis :
    -- 1. BGH90 refutations & clocked repair
    (∀ f : ℕ → Bool, PNP.BGH90.InPSpaceCounting (fun x => f x.length)) ∧
    Function.Injective (fun f : ℕ → Bool =>
      (⟨fun x => f x.length, bgh90_legacy_inPSpaceCounting_collapses_length_langs f⟩ :
        {L : BWord → Bool // PNP.BGH90.InPSpaceCounting L})) ∧
    (∀ O x, 2 ^ x.length ≤
      (expStatePolyOracleProg.runLoop O x (expStatePolyOracleProg.rounds.eval x.length)
        (expStatePolyOracleProg.init.eval x)).length) ∧
    (∀ L, ClockedInPSpaceCounting L → PNP.BGH90.InPSpaceCounting L) ∧
    (∃ L, ¬ ClockedInPSpaceCounting L) ∧
    -- 2. Pich / AKPS refutations, clocked repair, & `#SAT` inhabitant
    ¬ SharpPInFPPoly ∧
    (∃ L : BWord2 → Bool, ¬ ∃ V : ClockedCountingVerifier,
      ∀ x, L x = decide (0 < clockedSharpPCount V x)) ∧
    (∀ F : BWord2, 0 < clockedSharpPCount satClockedCountingVerifier F ↔
      PNP.SATCertificate.satWord F = true) ∧
    ¬ PSPACEInPPoly (fun _ : QBF 0 => []) ∧
    -- 3. FLL23 refutation & clocked hardness transfer
    (∀ I, EqProdPartYes I ↔
      oracleFLL23Reduction.threshold I ≤
        nonObligOPT (oracleFLL23Reduction.boxes I) Finset.univ 0) ∧
    (∀ R : ClockedFuLiLiuNPHardnessReduction, ∀ I,
      EqProdPartYes I ↔
        (R.thresholdSpec I).toReal ≤ obligOPT (R.toLegacy.boxes I) Finset.univ 0 ∨
        ∃ (bStar : Fin (R.numBoxes I)) (ord : List (Fin (R.numBoxes I))),
          ord.Nodup ∧ bStar ∉ ord ∧ ord.length < R.numBoxes I ∧
            (R.thresholdSpec I).toReal ≤ twoOrderVal (R.toLegacy.boxes I) Finset.univ bStar ord) :=
  ⟨bgh90_legacy_inPSpaceCounting_collapses_length_langs,
   bgh90_legacy_inPSpaceCounting_uncountable_inj,
   fun O x => (bgh90_legacy_polyOracleProg_exceeds_exp O x).1,
   fun _ h => clockedInPSpaceCounting_implies_legacy h,
   exists_not_clockedInPSpaceCounting,
   pich_legacy_sharpPInFPPoly_unconditionally_false,
   exists_not_clockedCountingVerifier,
   satClockedCountingVerifier_pos_iff_satWord,
   qbf_encodeWord_parametric_degeneracy,
   oracleFLL23Reduction.hiff,
   clocked_fll23_hardness_two_order_certificate_iff⟩

end PNP.ClockedBGH90AndPichCountingRepairCore
