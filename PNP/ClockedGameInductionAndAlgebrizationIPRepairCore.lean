/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GameInductionAndKTurnSearchCore
import PNP.SkelleyThapenGIHierarchyBounds
import PNP.MachineAlgebrizationBarrier
import PNP.AffineRelativizationCore

/-!
# Clocked Repairs for Game-Induction `PSPACE` and Algebraic Interactive Proofs

Provides additive soundness refutations of legacy unclocked carriers alongside countable `Type 0`
clocked replacements and re-anchored main theorems across two complexity interfaces:

1. **Bounded-Arithmetic Game Induction & `InBM_PSPACE` / `InBM_FPSPACE_Search` (`Section 1`):**
   - Refutes legacy `GameInductionAndKTurnSearchCore.InBM_PSPACE` and `InBM_FPSPACE_Search`
     via unconstrained loop-state injection (`runLoop x _ := [L x]` / `Classical.choose`), using
     only the constant-time `fstWord` transducer (`cT = 0, dT = 0`).
   - Defines deterministic, pinned-initial `evalSpaceStep` and `clockedStepLoop` over
     `SATTimeSpaceTradeoff.stepNSpace`, yielding `Type 0`-witnessed `ClockedInBM_PSPACE` and
     `ClockedInBM_FPSPACE_Search`.
   - Proves `cB = 0` space blindness, countable Cantor diagonal anti-collapse against `2 ^ ℕ`,
     compatibility inclusion into the legacy classes, and re-anchors
     `clocked_pv1SearchProblem_in_bm_fpspace`, `clocked_giK_in_bm_fpspace`,
     `clocked_giK_solutionBit_in_bm_pspace`, and `clocked_giK_strictly_below_pspace_oracle`
     (citing Skelley–Thapen, `doi:10.1112/plms/pdq044`).

2. **Machine-Grounded Algebraic Interactive Proofs `InAlgIP` / `InSymIP` (`Section 2`):**
   - Refutes legacy `MachineAlgebrizationCore.InAlgIP` and `AffineRelativizationCore.InSymIP`
     at `dim _ := 0`, `c = 3, k = 0`, and non-uniform `Prover x := if L x then Unit else Empty`.
   - Proves that intermediate partial repairs (`NaiveHoistedInAlgIP` with `x`-dependent
     transcript encoder, and `NaiveUnclockedDimInAlgIP` with unconstrained `dim : Word → Nat`)
     also collapse unconditionally to all languages.
   - Defines completely `x`-independent `AlgRoundProver`, universal `x`-free
     `canonicalAlgTranscriptWork` matching `encodeSumcheckWork` at degree `d = 1`, and clocked
     `BinaryMachine.Program`-computed `clockedDim`, defining `ClockedInAlgIP` and `ClockedInSymIP`.
   - Proves `c = 0` step-budget blindness, countable Cantor anti-collapse for every algebraic or
     symmetric oracle, constructs an explicit 8-state linear-time `sumcheckDimProg`, and re-anchors
     `clocked_sumcheck_algOracleMachine_algebrizes` (`doi:10.1145/1490270.1490272`).
-/

set_option autoImplicit false

namespace PNP.ClockedGameInductionAndAlgebrizationIPRepairCore

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing hiding evalTermPure pairNat fstNat sndNat fstNat_pairNat sndNat_pairNat Word
open PNP.BoundedArithmeticCollapseCore
open PNP.KPTStudentTeacherAndT12PLS hiding succTerm predTerm bitLenTerm
  evalTerm_succTerm evalTerm_predTerm evalTerm_bitLenTerm
open PNP.TFNPBoundedArithLattice hiding evalTermPure_succTerm evalTermPure_predTerm
open PNP.ColoredPLSAndT22Core
open PNP.SATTimeSpaceTradeoff hiding Word
open PNP.HeytingRefutationLattice hiding Word
open PNP.HeytingFPBinaryBridge
open PNP.WindowCollapseAndMetaComplexity hiding Word natToBits
open PNP.GameInductionAndKTurnSearchCore
open PNP.SkelleyThapenGIHierarchyBounds
open PNP.AlgebrizationBarrier
open PNP.MachineAlgebrizationCore
open PNP.MachineAlgebrizationBarrier
open PNP.AffineRelativizationCore

/-- Binary word (`List Bool`) shared across the clocked complexity carriers. -/
abbrev Word := List Bool

/-! ## Section 1: Game-Induction `InBM_PSPACE` / `InBM_FPSPACE_Search` Refutations & Clocked Repair -/

section GameInductionRepair

private theorem gi_stepNSpace_mono_S {p : BinaryMachine.Program} {S₁ S₂ : Nat} (hS : S₁ ≤ S₂) :
    ∀ {t : Nat} {c c' : BinaryMachine.Config},
      stepNSpace p S₁ t c = some c' → stepNSpace p S₂ t c = some c'
  | 0, c, c', h => by
      by_cases hs1 : SpaceBounded S₁ c
      · simp only [stepNSpace, hs1, ↓reduceIte, Option.some.injEq] at h
        subst h
        have hs2 : SpaceBounded S₂ c := by unfold SpaceBounded at hs1 ⊢; omega
        simp [stepNSpace, hs2]
      · simp [stepNSpace, hs1] at h
  | t + 1, c, c', h => by
      by_cases hs1 : SpaceBounded S₁ c
      · simp only [stepNSpace, hs1, ↓reduceIte] at h
        have hs2 : SpaceBounded S₂ c := by unfold SpaceBounded at hs1 ⊢; omega
        simp only [stepNSpace, hs2, ↓reduceIte]
        cases hst : BinaryMachine.step p c with
        | none => simp [hst] at h
        | some cm =>
            simp only [hst, Option.bind_some] at h ⊢
            exact gi_stepNSpace_mono_S hS h
      · simp [stepNSpace, hs1] at h

private theorem gi_readTapePrefix_len_le : ∀ xs : List BinaryMachine.Symbol,
    (readTapePrefix xs).length ≤ xs.length
  | [] => Nat.le_refl 0
  | none :: _ => Nat.zero_le _
  | some _ :: rest => Nat.succ_le_succ (gi_readTapePrefix_len_le rest)

private theorem gi_haltWordOutput_len_le_space {p : BinaryMachine.Program} {S : Nat}
    {c : BinaryMachine.Config} {w : Word}
    (hs : SpaceBounded S c) (ho : haltWordOutput p c = some w) :
    w.length ≤ S := by
  dsimp only [haltWordOutput] at ho
  split_ifs at ho with hh
  injection ho with hw; subst hw
  dsimp only [tapeWord]
  have h1 := gi_readTapePrefix_len_le (c.2.2.1 :: c.2.2.2)
  dsimp only [List.length_cons] at h1
  unfold SpaceBounded at hs
  omega

/-- **Legacy Refutation of `GameInductionAndKTurnSearchCore.InBM_PSPACE`:**
because `runLoop : Word → Nat → Word` is an unconstrained existential function, setting
`cT = 0, dT = 0` and running `fstWord` on `pairWord [L x] x` places EVERY language
`L : Word → Bool` inside legacy `InBM_PSPACE L`. -/
theorem refute_gameInduction_inBM_PSPACE_universal (L : Word → Bool) :
    InBM_PSPACE L := by
  obtain ⟨pFst, cF, dF, hF⟩ := bmPolyTimeFn_runs_spaceBounded bmPolyTimeFn_fst
  let cB := cF * 3 ^ dF + 1
  let dB := dF
  refine ⟨pFst, 1, 0, cB, dB, 0, 0, fun x _ => [L x], ?_, ?_, ?_⟩
  · intro x; simp
  · intro x k hk
    have hk0 : k = 0 := by
      have : k < 1 := by simpa using hk
      omega
    subst hk0
    refine ⟨by simp, ?_⟩
    let wIn := pairWord [L x] x
    obtain ⟨t, ht, final, hsp, hout⟩ := hF wIn
    have hwin : wIn.length + 1 ≤ 3 * (x.length + 2) := by
      have hpw : wIn.length = 2 * ([L x]).length + x.length + 1 := by
        simp [wIn, pairWord_length]
      simp only [List.length_singleton] at hpw
      omega
    have hBound : cF * (wIn.length + 1) ^ dF ≤ cB * (x.length + 2) ^ dB := by
      have hp := Nat.pow_le_pow_left hwin dF
      rw [Nat.mul_pow] at hp
      calc cF * (wIn.length + 1) ^ dF
          ≤ cF * (3 ^ dF * (x.length + 2) ^ dB) := Nat.mul_le_mul_left cF hp
        _ = (cF * 3 ^ dF) * (x.length + 2) ^ dB := (Nat.mul_assoc cF _ _).symm
        _ ≤ cB * (x.length + 2) ^ dB := Nat.mul_le_mul_right _ (by dsimp only [cB]; omega)
    have hfst : fstWord wIn = [L x] := fstWord_pairWord [L x] x
    rw [hfst] at hout
    exact ⟨t, Nat.le_trans ht hBound, final, gi_stepNSpace_mono_S hBound hsp, hout⟩
  · intro x; simp

/-- **Legacy Refutation of `GameInductionAndKTurnSearchCore.InBM_FPSPACE_Search`:**
injecting `natToBits (Classical.choose (P.total (decodeNatVec x)))` into the unconstrained
`runLoop` witness at `cT = 0, dT = 0` witnesses `InBM_FPSPACE_Search P` for every
`PV1SearchProblem ctx` without computing any search step of `P`. -/
theorem refute_gameInduction_inBM_FPSPACE_Search_universal {ctx : Nat} (P : PV1SearchProblem ctx) :
    InBM_FPSPACE_Search P := by
  obtain ⟨pW, cW, dW, hW⟩ := bmPolyTimeFn_runs_spaceBounded (pv1Term_to_bmPolyTimeFn P.witBound)
  obtain ⟨pFst, cF, dF, hF⟩ := bmPolyTimeFn_runs_spaceBounded bmPolyTimeFn_fst
  let solFn : Word → Nat := fun x => Classical.choose (P.total (decodeNatVec x))
  let cS := cW + 1
  let dS := dW + 1
  let cPair := 2 * cS + 4
  let cB := cF * cPair ^ dF + 1
  let dB := dS * dF
  have hlenSol : ∀ x : Word, (natToBits (solFn x)).length ≤ cS * (x.length + 2) ^ dS := by
    intro x
    have hsol := Classical.choose_spec (P.total (decodeNatVec x))
    obtain ⟨tW, _, finalW, hspW, houtW⟩ := hW x
    have hsbW := (stepNSpace_implies_executes pW _ tW hspW).2.2
    have h1 := gi_haltWordOutput_len_le_space hsbW houtW
    rw [natToBits_length_eq_bitLen] at h1 ⊢
    have hp1 : (x.length + 1) ^ dW ≤ (x.length + 2) ^ dS := by
      calc (x.length + 1) ^ dW
          ≤ (x.length + 2) ^ dW := Nat.pow_le_pow_left (by omega) _
        _ ≤ (x.length + 2) ^ (dW + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
    calc bitLen (solFn x)
        ≤ bitLen (evalTermPure (decodeNatVec x) P.witBound) := bitLen_mono hsol.1
      _ ≤ cW * (x.length + 1) ^ dW := h1
      _ ≤ cW * (x.length + 2) ^ dS := Nat.mul_le_mul_left _ hp1
      _ ≤ (cW + 1) * (x.length + 2) ^ dS := Nat.mul_le_mul_right _ (by omega)
  refine ⟨pFst, cS, dS, cB, dB, 0, 0, fun x _ => natToBits (solFn x), fun x => hlenSol x, ?_, ?_⟩
  · intro x k hk
    have hk0 : k = 0 := by
      have : k < 1 := by simpa using hk
      omega
    subst hk0
    refine ⟨hlenSol x, ?_⟩
    let wIn := pairWord (natToBits (solFn x)) x
    obtain ⟨t, ht, final, hsp, hout⟩ := hF wIn
    have hwLen : wIn.length + 1 ≤ cPair * (x.length + 2) ^ dS := by
      have hr := hlenSol x
      have hp1 : x.length + 2 ≤ (x.length + 2) ^ dS := by
        have h1 := Nat.pow_le_pow_right (by omega : 0 < x.length + 2) (Nat.succ_pos dW)
        rwa [Nat.pow_one] at h1
      have hpw : wIn.length = 2 * (natToBits (solFn x)).length + x.length + 1 := by
        simp [wIn, pairWord_length]
      have hmul2 : 2 * (natToBits (solFn x)).length ≤ (2 * cS) * (x.length + 2) ^ dS := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hr
      dsimp only [cPair]
      rw [Nat.add_mul, hpw]
      omega
    have hBound : cF * (wIn.length + 1) ^ dF ≤ cB * (x.length + 2) ^ dB := by
      have hp := Nat.pow_le_pow_left hwLen dF
      rw [Nat.mul_pow, ← Nat.pow_mul] at hp
      calc cF * (wIn.length + 1) ^ dF
          ≤ cF * (cPair ^ dF * (x.length + 2) ^ dB) := Nat.mul_le_mul_left cF hp
        _ = (cF * cPair ^ dF) * (x.length + 2) ^ dB := (Nat.mul_assoc cF _ _).symm
        _ ≤ cB * (x.length + 2) ^ dB := Nat.mul_le_mul_right _ (by dsimp only [cB]; omega)
    have hfst : fstWord wIn = natToBits (solFn x) := fstWord_pairWord _ x
    rw [hfst] at hout
    exact ⟨t, Nat.le_trans ht hBound, final, gi_stepNSpace_mono_S hBound hsp, hout⟩
  · intro x
    refine ⟨solFn x, ?_, Classical.choose_spec (P.total (decodeNatVec x))⟩
    simp

/-- Deterministic space-bounded `BinaryMachine` evaluator: checks `SpaceBounded S c` at every
transition, returning `haltWordOutput p c` as soon as the machine reaches an explicit halt opcode,
and `none` on timeout, crash, or space overflow. -/
def evalSpaceStep (p : BinaryMachine.Program) (S : Nat) :
    Nat → BinaryMachine.Config → Option Word
  | 0, c => if SpaceBounded S c then haltWordOutput p c else none
  | fuel + 1, c =>
      if SpaceBounded S c then
        match haltWordOutput p c with
        | some w => some w
        | none =>
            match BinaryMachine.step p c with
            | none => none
            | some c' => evalSpaceStep p S fuel c'
      else none

/-- Every space-`0` evaluation fails immediately (`SpaceBounded 0 c` is impossible because the
head cell always occupies at least `1` cell). -/
@[simp] theorem evalSpaceStep_zero_space (p : BinaryMachine.Program) (fuel : Nat)
    (c : BinaryMachine.Config) : evalSpaceStep p 0 fuel c = none := by
  have hsb : ¬ SpaceBounded 0 c := by unfold SpaceBounded; omega
  cases fuel with
  | zero => simp [evalSpaceStep, hsb]
  | succ _ => simp [evalSpaceStep, hsb]

private theorem evalSpaceStep_of_halt {p : BinaryMachine.Program} {S : Nat}
    {c : BinaryMachine.Config} {w : Word} (hs : SpaceBounded S c) (ho : haltWordOutput p c = some w) :
    ∀ fuel : Nat, evalSpaceStep p S fuel c = some w
  | 0 => by simp [evalSpaceStep, hs, ho]
  | _ + 1 => by simp [evalSpaceStep, hs, ho]

/-- Exact equivalence between deterministic `evalSpaceStep p S B c = some out` and existential
bounded `stepNSpace` halting derivations. -/
theorem evalSpaceStep_iff_stepNSpace (p : BinaryMachine.Program) (S B : Nat)
    (c : BinaryMachine.Config) (out : Word) :
    evalSpaceStep p S B c = some out ↔
      ∃ t ≤ B, ∃ final : BinaryMachine.Config,
        stepNSpace p S t c = some final ∧ haltWordOutput p final = some out := by
  induction B generalizing c with
  | zero =>
      by_cases hs : SpaceBounded S c
      · constructor
        · intro h
          simp only [evalSpaceStep, hs, ↓reduceIte] at h
          exact ⟨0, Nat.le_refl 0, c, by simp [stepNSpace, hs], h⟩
        · rintro ⟨t, ht, final, hsp, ho⟩
          have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
          subst ht0
          simp only [stepNSpace, hs, ↓reduceIte, Option.some.injEq] at hsp
          subst hsp
          simp [evalSpaceStep, hs, ho]
      · constructor
        · intro h; simp [evalSpaceStep, hs] at h
        · rintro ⟨t, ht, final, hsp, _⟩
          have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
          subst ht0
          simp [stepNSpace, hs] at hsp
  | succ B ih =>
      by_cases hs : SpaceBounded S c
      · cases ho : haltWordOutput p c with
        | some w =>
            constructor
            · intro h
              rw [evalSpaceStep_of_halt hs ho (B + 1), Option.some.injEq] at h
              subst h
              exact ⟨0, Nat.zero_le _, c, by simp [stepNSpace, hs], ho⟩
            · rintro ⟨t, _, final, hsp, hfin⟩
              cases t with
              | zero =>
                  simp only [stepNSpace, hs, ↓reduceIte, Option.some.injEq] at hsp
                  subst hsp
                  rw [ho, Option.some.injEq] at hfin
                  subst hfin
                  exact evalSpaceStep_of_halt hs ho (B + 1)
              | succ s =>
                  simp only [stepNSpace, hs, ↓reduceIte, haltWordOutput_halts p c ho,
                    Option.bind_none] at hsp
                  cases hsp
        | none =>
            cases hst : BinaryMachine.step p c with
            | none =>
                constructor
                · intro h; simp [evalSpaceStep, hs, ho, hst] at h
                · rintro ⟨t, _, final, hsp, hfin⟩
                  cases t with
                  | zero =>
                      simp only [stepNSpace, hs, ↓reduceIte, Option.some.injEq] at hsp
                      subst hsp
                      rw [ho] at hfin
                      cases hfin
                  | succ s =>
                      simp [stepNSpace, hs, hst] at hsp
            | some c' =>
                have hev : evalSpaceStep p S (B + 1) c = evalSpaceStep p S B c' := by
                  simp [evalSpaceStep, hs, ho, hst]
                rw [hev, ih c']
                constructor
                · rintro ⟨s, hsB, final, hsp, hfin⟩
                  exact ⟨s + 1, Nat.succ_le_succ hsB, final,
                    by simp only [stepNSpace, hs, ↓reduceIte, hst, Option.bind_some]; exact hsp,
                    hfin⟩
                · rintro ⟨t, htB, final, hsp, hfin⟩
                  cases t with
                  | zero =>
                      simp only [stepNSpace, hs, ↓reduceIte, Option.some.injEq] at hsp
                      subst hsp
                      rw [ho] at hfin
                      cases hfin
                  | succ s =>
                      simp only [stepNSpace, hs, ↓reduceIte, hst, Option.bind_some] at hsp
                      exact ⟨s, Nat.le_of_succ_le_succ htB, final, hsp, hfin⟩
      · constructor
        · intro h; simp [evalSpaceStep, hs] at h
        · rintro ⟨t, _, final, hsp, _⟩
          cases t <;> simp [stepNSpace, hs] at hsp

/-- Deterministic clocked configuration-loop runner with pinned initial state `natToBits 0`:
at every step `k`, executes `evalSpaceStep` on `pairWord st x` with physical space and step
budget `B = cB * (|x| + 2)^dB` and enforces the output-length bound `≤ cS * (|x| + 2)^dS`. -/
def clockedStepLoop (pStep : BinaryMachine.Program) (cS dS cB dB : Nat)
    (x : Word) : Nat → Option Word
  | 0 => if (natToBits 0).length ≤ cS * (x.length + 2) ^ dS then some (natToBits 0) else none
  | k + 1 =>
      match clockedStepLoop pStep cS dS cB dB x k with
      | none => none
      | some st =>
          let B := cB * (x.length + 2) ^ dB
          match evalSpaceStep pStep B B (BinaryMachine.initial (pairWord st x)) with
          | none => none
          | some st' =>
              if st'.length ≤ cS * (x.length + 2) ^ dS then some st' else none

/-- If `clockedStepLoop` succeeds at step `k + 1`, then it succeeded at step `k` with a valid
space-bounded transition to step `k + 1`. -/
theorem clockedStepLoop_step_some {pStep : BinaryMachine.Program} {cS dS cB dB : Nat}
    {x : Word} {k : Nat} {st' : Word}
    (h : clockedStepLoop pStep cS dS cB dB x (k + 1) = some st') :
    ∃ st : Word,
      clockedStepLoop pStep cS dS cB dB x k = some st ∧
      st'.length ≤ cS * (x.length + 2) ^ dS ∧
      evalSpaceStep pStep (cB * (x.length + 2) ^ dB) (cB * (x.length + 2) ^ dB)
        (BinaryMachine.initial (pairWord st x)) = some st' := by
  dsimp only [clockedStepLoop] at h
  cases hk : clockedStepLoop pStep cS dS cB dB x k with
  | none => simp [hk] at h
  | some st =>
      simp only [hk] at h
      cases he : evalSpaceStep pStep (cB * (x.length + 2) ^ dB) (cB * (x.length + 2) ^ dB)
          (BinaryMachine.initial (pairWord st x)) with
      | none => simp [he] at h
      | some st0 =>
          simp only [he] at h
          split_ifs at h with hlen
          injection h with heq; subst heq
          exact ⟨st, rfl, hlen, he⟩

/-- Prefix totality of `clockedStepLoop`: success at step `K` implies success at every
earlier step `k ≤ K`. -/
theorem clockedStepLoop_mono_down {pStep : BinaryMachine.Program} {cS dS cB dB : Nat}
    {x : Word} :
    ∀ {k K : Nat} {out : Word}, k ≤ K →
      clockedStepLoop pStep cS dS cB dB x K = some out →
      ∃ st : Word, clockedStepLoop pStep cS dS cB dB x k = some st ∧
        st.length ≤ cS * (x.length + 2) ^ dS
  | k, 0, out, hk0, h => by
      have hk : k = 0 := Nat.eq_zero_of_le_zero hk0
      subst hk
      dsimp only [clockedStepLoop] at h
      split_ifs at h with hlen
      injection h with h0; subst h0
      exact ⟨natToBits 0, by simp [clockedStepLoop, hlen], hlen⟩
  | k, K + 1, out, hk, h => by
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · obtain ⟨st, _, hlen, _⟩ := clockedStepLoop_step_some h
        exact ⟨out, h, hlen⟩
      · obtain ⟨st, hkPrev, _, _⟩ := clockedStepLoop_step_some h
        exact clockedStepLoop_mono_down (Nat.le_of_lt_succ hlt) hkPrev

/-- **Clocked `Type 0` Physical-Space Decision Class (`ClockedInBM_PSPACE`):**
`L : Word → Bool` is decided by a uniform `BinaryMachine.Program` transition `pStep` and six
polynomial/exponential clock parameters `(cS, dS, cB, dB, cT, dT)` starting deterministically
from pinned initial state `natToBits 0`. -/
def ClockedInBM_PSPACE (L : Word → Bool) : Prop :=
  ∃ (pStep : BinaryMachine.Program) (cS dS cB dB cT dT : Nat),
    ∀ x : Word, ∃ out : Word,
      clockedStepLoop pStep cS dS cB dB x (2 ^ (cT * (x.length + 2) ^ dT)) = some out ∧
      out.headD false = L x

/-- **Clocked `Type 0` Physical-Space Total Search Class (`ClockedInBM_FPSPACE_Search`):**
solves every input `x` of `P : PV1SearchProblem ctx` via the deterministic pinned-initial
`clockedStepLoop`. -/
def ClockedInBM_FPSPACE_Search {ctx : Nat} (P : PV1SearchProblem ctx) : Prop :=
  ∃ (pStep : BinaryMachine.Program) (cS dS cB dB cT dT : Nat),
    ∀ x : Word, ∃ sol : Nat,
      clockedStepLoop pStep cS dS cB dB x (2 ^ (cT * (x.length + 2) ^ dT)) = some (natToBits sol) ∧
      P.IsSolution (decodeNatVec x) sol

/-- Every language in `ClockedInBM_PSPACE` satisfies legacy `GameInductionAndKTurnSearchCore.InBM_PSPACE`. -/
theorem clockedInBM_PSPACE_subset_legacy {L : Word → Bool} (h : ClockedInBM_PSPACE L) :
    InBM_PSPACE L := by
  obtain ⟨pStep, cS, dS, cB, dB, cT, dT, hrun⟩ := h
  let runLoop : Word → Nat → Word := fun x k => (clockedStepLoop pStep cS dS cB dB x k).getD []
  refine ⟨pStep, cS, dS, cB, dB, cT, dT, runLoop, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨out, hout, _⟩ := hrun x
    obtain ⟨st0, h0, hlen0⟩ := clockedStepLoop_mono_down (Nat.zero_le _) hout
    dsimp only [runLoop]; rw [h0]; exact hlen0
  · intro x k hk
    obtain ⟨out, hout, _⟩ := hrun x
    obtain ⟨st1, h1, _⟩ := clockedStepLoop_mono_down (Nat.succ_le_of_lt hk) hout
    obtain ⟨st0, h0, hlen1, hev⟩ := clockedStepLoop_step_some h1
    refine ⟨by dsimp only [runLoop]; rw [h1]; exact hlen1, ?_⟩
    have hsp := (evalSpaceStep_iff_stepNSpace pStep (cB * (x.length + 2) ^ dB)
      (cB * (x.length + 2) ^ dB) (BinaryMachine.initial (pairWord st0 x)) st1).mp hev
    simpa only [runLoop, h0, h1, Option.getD_some] using hsp
  · intro x
    obtain ⟨out, hout, hL⟩ := hrun x
    dsimp only [runLoop]; rw [hout]; exact hL

/-- Every search problem in `ClockedInBM_FPSPACE_Search` satisfies legacy `InBM_FPSPACE_Search`. -/
theorem clockedInBM_FPSPACE_subset_legacy {ctx : Nat} {P : PV1SearchProblem ctx}
    (h : ClockedInBM_FPSPACE_Search P) : InBM_FPSPACE_Search P := by
  obtain ⟨pStep, cS, dS, cB, dB, cT, dT, hrun⟩ := h
  let runLoop : Word → Nat → Word := fun x k => (clockedStepLoop pStep cS dS cB dB x k).getD []
  refine ⟨pStep, cS, dS, cB, dB, cT, dT, runLoop, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨sol, hsol, _⟩ := hrun x
    obtain ⟨st0, h0, hlen0⟩ := clockedStepLoop_mono_down (Nat.zero_le _) hsol
    dsimp only [runLoop]; rw [h0]; exact hlen0
  · intro x k hk
    obtain ⟨sol, hsol, _⟩ := hrun x
    obtain ⟨st1, h1, _⟩ := clockedStepLoop_mono_down (Nat.succ_le_of_lt hk) hsol
    obtain ⟨st0, h0, hlen1, hev⟩ := clockedStepLoop_step_some h1
    refine ⟨by dsimp only [runLoop]; rw [h1]; exact hlen1, ?_⟩
    have hsp := (evalSpaceStep_iff_stepNSpace pStep (cB * (x.length + 2) ^ dB)
      (cB * (x.length + 2) ^ dB) (BinaryMachine.initial (pairWord st0 x)) st1).mp hev
    simpa only [runLoop, h0, h1, Option.getD_some] using hsp
  · intro x
    obtain ⟨sol, hsol, hP⟩ := hrun x
    exact ⟨sol, by dsimp only [runLoop]; rw [hsol]; rfl, hP⟩

/-- **`cB = 0` Blindness Anti-Collapse for `ClockedInBM_PSPACE`:**
with physical tape-space multiplier `cB = 0`, no configuration is `SpaceBounded 0`, so
`clockedStepLoop` returns `none` at step `1` and cannot decide ANY language `L : Word → Bool`. -/
theorem clockedInBM_PSPACE_no_cB_zero (L : Word → Bool)
    (pStep : BinaryMachine.Program) (cS dS dB cT dT : Nat) :
    ¬ (∀ x : Word, ∃ out : Word,
        clockedStepLoop pStep cS dS 0 dB x (2 ^ (cT * (x.length + 2) ^ dT)) = some out ∧
        out.headD false = L x) := by
  intro h
  obtain ⟨out, hout, _⟩ := h []
  have h1le : 1 ≤ 2 ^ (cT * (([] : Word).length + 2) ^ dT) := Nat.one_le_pow _ 2 (by decide)
  obtain ⟨st1, hst1, _⟩ := clockedStepLoop_mono_down h1le hout
  obtain ⟨st0, _, _, hev⟩ := clockedStepLoop_step_some hst1
  rw [Nat.zero_mul] at hev
  simp at hev

/-- Encode a 7-tuple of clocked `BM_PSPACE` parameters `(pStep, cS, dS, cB, dB, cT, dT)` into `Nat`. -/
def encodeBMPSPACEParams
    (w : BinaryMachine.Program × Nat × Nat × Nat × Nat × Nat × Nat) : Nat :=
  Encodable.encode w

/-- Decode `e : Nat` into a clocked `BM_PSPACE` parameter 7-tuple (defaulting invalid codes to
trivial dummy parameters). -/
def decodeBMPSPACEParams (e : Nat) :
    BinaryMachine.Program × Nat × Nat × Nat × Nat × Nat × Nat :=
  (Encodable.decode (α := BinaryMachine.Program × Nat × Nat × Nat × Nat × Nat × Nat) e).getD
    ([], 0, 0, 0, 0, 0, 0)

/-- Exact round-trip decoding for `BM_PSPACE` parameter tuples. -/
@[simp] theorem decode_encodeBMPSPACEParams
    (w : BinaryMachine.Program × Nat × Nat × Nat × Nat × Nat × Nat) :
    decodeBMPSPACEParams (encodeBMPSPACEParams w) = w := by
  rw [encodeBMPSPACEParams, decodeBMPSPACEParams, Encodable.encodek, Option.getD_some]

/-- Diagonal language separating `2^ℕ` from `ClockedInBM_PSPACE`: at input `x`, runs
`decodeBMPSPACEParams x.length` and negates its returned leading bit. -/
def diagBMPSPACE (x : Word) : Bool :=
  let (pStep, cS, dS, cB, dB, cT, dT) := decodeBMPSPACEParams x.length
  match clockedStepLoop pStep cS dS cB dB x (2 ^ (cT * (x.length + 2) ^ dT)) with
  | some out => !out.headD false
  | none => true

/-- **Countable Cantor Anti-Collapse for `ClockedInBM_PSPACE`:**
`diagBMPSPACE ∉ ClockedInBM_PSPACE`. -/
theorem clockedInBM_PSPACE_cantor_anti_collapse :
    ∃ L : Word → Bool, ¬ ClockedInBM_PSPACE L := by
  refine ⟨diagBMPSPACE, fun h => ?_⟩
  rcases h with ⟨pStep, cS, dS, cB, dB, cT, dT, hrun⟩
  let e := encodeBMPSPACEParams (pStep, cS, dS, cB, dB, cT, dT)
  let x : Word := List.replicate e false
  have hxlen : x.length = e := List.length_replicate
  obtain ⟨out, hout, hdec⟩ := hrun x
  have hdec' : out.headD false = diagBMPSPACE x := hdec
  have hpar : decodeBMPSPACEParams x.length = (pStep, cS, dS, cB, dB, cT, dT) := by
    rw [hxlen]; exact decode_encodeBMPSPACEParams _
  dsimp only [diagBMPSPACE] at hdec'
  rw [hpar, hout] at hdec'
  cases hb : out.headD false
  · dsimp only at hdec'; rw [hb] at hdec'; cases hdec'
  · dsimp only at hdec'; rw [hb] at hdec'; cases hdec'

private def giSearchStepTerm {ctx : Nat} (P : PV1SearchProblem ctx) : PV1Term false (ctx + 1) :=
  let cand := minTerm (.var 0) (P.witBound.rename Fin.succ)
  let pMap : Fin ctx → PV1Term false (ctx + 1) := fun j => .var j.succ
  let verCand := PV1Term.app P.ver (Fin.cases cand pMap)
  iteTerm (eqBTerm verCand oneTerm) cand (minTerm (succTerm cand) (P.witBound.rename Fin.succ))

private def giIterSearch {ctx : Nat} (P : PV1SearchProblem ctx) (ρ : Fin ctx → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => evalTermPure (consEnv (giIterSearch P ρ k) ρ) (giSearchStepTerm P)

private theorem giIterSearch_le_witBound {ctx : Nat} (P : PV1SearchProblem ctx)
    (ρ : Fin ctx → Nat) : ∀ k : Nat, giIterSearch P ρ k ≤ evalTermPure ρ P.witBound
  | 0 => Nat.zero_le _
  | k + 1 => by
      dsimp only [giIterSearch, giSearchStepTerm]
      simp only [evalTermPure_iteTerm, evalTermPure_minTerm, evalTermPure_weaken]
      split_ifs
      · exact Nat.min_le_right _ _
      · exact Nat.min_le_right _ _

private theorem giIterSearch_step_eq {ctx : Nat} (P : PV1SearchProblem ctx)
    (ρ : Fin ctx → Nat) (k : Nat) :
    giIterSearch P ρ (k + 1) =
      if evalPV1Pure P.ver (consEnv (giIterSearch P ρ k) ρ) = 1 then giIterSearch P ρ k
      else min (giIterSearch P ρ k + 1) (evalTermPure ρ P.witBound) := by
  have hle := giIterSearch_le_witBound P ρ k
  have hcand : evalTermPure (consEnv (giIterSearch P ρ k) ρ)
      (minTerm (.var 0) (P.witBound.rename Fin.succ)) = giIterSearch P ρ k := by
    rw [evalTermPure_minTerm, evalTermPure_var, consEnv_zero, evalTermPure_weaken]
    exact Nat.min_eq_left hle
  have hver : evalTermPure (consEnv (giIterSearch P ρ k) ρ)
      (PV1Term.app P.ver (Fin.cases (minTerm (.var 0) (P.witBound.rename Fin.succ))
        (fun q => .var q.succ))) =
      evalPV1Pure P.ver (consEnv (giIterSearch P ρ k) ρ) := by
    change evalPV1Pure P.ver _ = evalPV1Pure P.ver _
    congr 1; funext j; cases j using Fin.cases with
    | zero => exact hcand
    | succ q => rfl
  have hsucc : evalTermPure (consEnv (giIterSearch P ρ k) ρ)
      (minTerm (succTerm (minTerm (.var 0) (P.witBound.rename Fin.succ)))
        (P.witBound.rename Fin.succ)) =
      min (giIterSearch P ρ k + 1) (evalTermPure ρ P.witBound) := by
    rw [evalTermPure_minTerm, evalTermPure_weaken]
    congr 1
    rw [show evalTermPure (consEnv (giIterSearch P ρ k) ρ)
        (succTerm (minTerm (.var 0) (P.witBound.rename Fin.succ))) =
      evalTermPure (consEnv (giIterSearch P ρ k) ρ)
        (minTerm (.var 0) (P.witBound.rename Fin.succ)) + 1 from
      BoundedArithmeticCollapseCore.evalTermPure_succTerm _ _]
    exact congrArg (· + 1) hcand
  dsimp only [giIterSearch, giSearchStepTerm]
  rw [evalTermPure_iteTerm, evalTermPure_eqBTerm, hver, evalTermPure_oneTerm, hcand, hsucc]
  by_cases hv : evalPV1Pure P.ver (consEnv (giIterSearch P ρ k) ρ) = 1 <;> simp [hv]

private theorem giIterSearch_reaches_sol {ctx : Nat} (P : PV1SearchProblem ctx)
    (ρ : Fin ctx → Nat) {y : Nat} (hy : P.IsSolution ρ y) :
    ∀ k : Nat, y ≤ k → P.IsSolution ρ (giIterSearch P ρ k) := by
  have hyLe : y ≤ evalTermPure ρ P.witBound := hy.1
  have hyVer : evalPV1Pure P.ver (consEnv y ρ) = 1 := hy.2
  have hmono_or_sol : ∀ j : Nat, j ≤ y →
      (∃ m ≤ j, P.IsSolution ρ (giIterSearch P ρ m)) ∨ giIterSearch P ρ j = j := by
    intro j hj
    induction j with
    | zero => exact Or.inr rfl
    | succ j ih =>
        rcases ih (Nat.le_of_succ_le hj) with ⟨m, hm, hsol⟩ | heq
        · exact Or.inl ⟨m, Nat.le_succ_of_le hm, hsol⟩
        · by_cases hv : evalPV1Pure P.ver (consEnv (giIterSearch P ρ j) ρ) = 1
          · exact Or.inl ⟨j, Nat.le_succ j, giIterSearch_le_witBound P ρ j, hv⟩
          · right
            rw [giIterSearch_step_eq, heq]
            rw [heq] at hv
            simp only [hv, ↓reduceIte]
            exact Nat.min_eq_left (by omega)
  have hat_y : P.IsSolution ρ (giIterSearch P ρ y) := by
    have hstay : ∀ m n : Nat, m ≤ n → P.IsSolution ρ (giIterSearch P ρ m) →
        P.IsSolution ρ (giIterSearch P ρ n) := by
      intro m n hmn hsol
      induction n with
      | zero =>
          have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmn
          rwa [hm0] at hsol
      | succ n ihn =>
          rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
          · exact hsol
          · have ihs := ihn (Nat.le_of_lt_succ hlt)
            rw [giIterSearch_step_eq]
            simp only [ihs.2, ↓reduceIte]
            exact ihs
    rcases hmono_or_sol y (Nat.le_refl y) with ⟨m, hm, hsol⟩ | heq
    · exact hstay m y hm hsol
    · rw [heq]; exact ⟨hyLe, hyVer⟩
  intro k hky
  induction k with
  | zero =>
      have hy0 : y = 0 := Nat.eq_zero_of_le_zero hky
      rwa [hy0] at hat_y
  | succ k ihk =>
      rcases Nat.eq_or_lt_of_le hky with rfl | hlt
      · exact hat_y
      · have ihs := ihk (Nat.le_of_lt_succ hlt)
        rw [giIterSearch_step_eq]
        simp only [ihs.2, ↓reduceIte]
        exact ihs

/-- **Re-Anchored `PV₁` Total Search Inclusion (`clocked_pv1SearchProblem_in_bm_fpspace`):**
every `PV1SearchProblem ctx` is genuinely solved by the pinned-initial deterministic
`clockedStepLoop` inside `ClockedInBM_FPSPACE_Search`. -/
theorem clocked_pv1SearchProblem_in_bm_fpspace {ctx : Nat} (P : PV1SearchProblem ctx) :
    ClockedInBM_FPSPACE_Search P := by
  obtain ⟨pW, cW, dW, hW⟩ :=
    bmPolyTimeFn_runs_spaceBounded (pv1Term_to_bmPolyTimeFn P.witBound)
  obtain ⟨pStep, cStep, dStep, hStep⟩ :=
    bmPolyTimeFn_runs_spaceBounded (pv1Term_to_bmPolyTimeFn (giSearchStepTerm P))
  let cS := cW + 1
  let dS := dW + 1
  let cPair := 2 * cS + 4
  let dPair := dS
  let cB := cStep * cPair ^ dStep + 1
  let dB := dPair * dStep
  have hlenW : ∀ x : Word, bitLen (evalTermPure (decodeNatVec x) P.witBound) ≤
      cS * (x.length + 2) ^ dS := by
    intro x
    obtain ⟨tW, _, finalW, hspW, houtW⟩ := hW x
    have hsbW := (stepNSpace_implies_executes pW _ tW hspW).2.2
    have h1 := gi_haltWordOutput_len_le_space hsbW houtW
    rw [natToBits_length_eq_bitLen] at h1
    have hp1 : (x.length + 1) ^ dW ≤ (x.length + 2) ^ dS := by
      calc (x.length + 1) ^ dW
          ≤ (x.length + 2) ^ dW := Nat.pow_le_pow_left (by omega) _
        _ ≤ (x.length + 2) ^ (dW + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
    calc bitLen (evalTermPure (decodeNatVec x) P.witBound)
        ≤ cW * (x.length + 1) ^ dW := h1
      _ ≤ cW * (x.length + 2) ^ dS := Nat.mul_le_mul_left _ hp1
      _ ≤ (cW + 1) * (x.length + 2) ^ dS := Nat.mul_le_mul_right _ (by omega)
  have hlenRun : ∀ x : Word, ∀ k : Nat,
      (natToBits (giIterSearch P (decodeNatVec x) k)).length ≤ cS * (x.length + 2) ^ dS := by
    intro x k
    rw [natToBits_length_eq_bitLen]
    exact Nat.le_trans (bitLen_mono (giIterSearch_le_witBound P (decodeNatVec x) k)) (hlenW x)
  have hloop : ∀ x : Word, ∀ k : Nat,
      clockedStepLoop pStep cS dS cB dB x k =
        some (natToBits (giIterSearch P (decodeNatVec x) k)) := by
    intro x k
    induction k with
    | zero =>
        dsimp only [clockedStepLoop, giIterSearch]
        have h0 := hlenRun x 0
        dsimp only [giIterSearch] at h0
        simp only [h0, ↓reduceIte]
    | succ k ih =>
        dsimp only [clockedStepLoop]
        rw [ih]
        let st := natToBits (giIterSearch P (decodeNatVec x) k)
        let wIn := pairWord st x
        obtain ⟨t, ht, final, hsp, hout⟩ := hStep wIn
        have hwLen : wIn.length + 1 ≤ cPair * (x.length + 2) ^ dPair := by
          have hr := hlenRun x k
          have hp1 : x.length + 2 ≤ (x.length + 2) ^ dPair := by
            have h1 := Nat.pow_le_pow_right (by omega : 0 < x.length + 2) (Nat.succ_pos dW)
            rwa [Nat.pow_one] at h1
          have hpw : wIn.length = 2 * st.length + x.length + 1 := by
            simp [wIn, pairWord_length]
          have hmul2 : 2 * st.length ≤ (2 * cS) * (x.length + 2) ^ dPair := by
            rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hr
          dsimp only [cPair]
          rw [Nat.add_mul, hpw]
          omega
        have hBound : cStep * (wIn.length + 1) ^ dStep ≤ cB * (x.length + 2) ^ dB := by
          have hp := Nat.pow_le_pow_left hwLen dStep
          rw [Nat.mul_pow, ← Nat.pow_mul] at hp
          calc cStep * (wIn.length + 1) ^ dStep
              ≤ cStep * (cPair ^ dStep * (x.length + 2) ^ (dPair * dStep)) :=
                Nat.mul_le_mul_left cStep hp
            _ = (cStep * cPair ^ dStep) * (x.length + 2) ^ dB := by
                dsimp only [dB]; rw [Nat.mul_assoc]
            _ ≤ cB * (x.length + 2) ^ dB := Nat.mul_le_mul_right _ (by dsimp only [cB]; omega)
        have hdec : decodeNatVec (k := ctx + 1) wIn =
            consEnv (giIterSearch P (decodeNatVec x) k) (decodeNatVec x) := by
          dsimp only [wIn, st, decodeNatVec]
          rw [fstWord_pairWord, sndWord_pairWord, KPTStudentTeacherAndT12PLS.bitsToNat_natToBits]
        have hout' : haltWordOutput pStep final =
            some (natToBits (giIterSearch P (decodeNatVec x) (k + 1))) := by
          rw [hout, hdec]; rfl
        have hev : evalSpaceStep pStep (cB * (x.length + 2) ^ dB) (cB * (x.length + 2) ^ dB)
            (BinaryMachine.initial wIn) =
            some (natToBits (giIterSearch P (decodeNatVec x) (k + 1))) :=
          (evalSpaceStep_iff_stepNSpace pStep _ _ _ _).mpr
            ⟨t, Nat.le_trans ht hBound, final, gi_stepNSpace_mono_S hBound hsp, hout'⟩
        dsimp only [wIn, st] at hev
        dsimp only
        rw [hev]
        simp only [hlenRun x (k + 1), ↓reduceIte]
  refine ⟨pStep, cS, dS, cB, dB, cS, dS, fun x => ?_⟩
  refine ⟨giIterSearch P (decodeNatVec x) (2 ^ (cS * (x.length + 2) ^ dS)),
    hloop x (2 ^ (cS * (x.length + 2) ^ dS)), ?_⟩
  obtain ⟨y, hy⟩ := P.total (decodeNatVec x)
  apply giIterSearch_reaches_sol P (decodeNatVec x) hy
  have hyW : y ≤ evalTermPure (decodeNatVec x) P.witBound := hy.1
  have hWlt : evalTermPure (decodeNatVec x) P.witBound <
      2 ^ bitLen (evalTermPure (decodeNatVec x) P.witBound) := lt_two_pow_bitLen _
  have hpow : 2 ^ bitLen (evalTermPure (decodeNatVec x) P.witBound) ≤
      2 ^ (cS * (x.length + 2) ^ dS) :=
    Nat.pow_le_pow_right (by decide) (hlenW x)
  omega

/-- **Re-Anchored `GI_k ⊆ FPSPACE` (`clocked_giK_in_bm_fpspace`):**
every alternation depth `k` instance `PV1GIKInstance k ctx` lies in `ClockedInBM_FPSPACE_Search`. -/
theorem clocked_giK_in_bm_fpspace (k : Nat) {ctx : Nat} (I : PV1GIKInstance k ctx) :
    ClockedInBM_FPSPACE_Search I.toSearchProblem :=
  clocked_pv1SearchProblem_in_bm_fpspace I.toSearchProblem

/-- **Re-Anchored `GI_k` Leading-Bit Decision (`clocked_giK_solutionBit_in_bm_pspace`):**
the canonical solution's leading bit is decided in `ClockedInBM_PSPACE`. -/
theorem clocked_giK_solutionBit_in_bm_pspace (k : Nat) {ctx : Nat} (I : PV1GIKInstance k ctx) :
    ∃ L : Word → Bool, ClockedInBM_PSPACE L ∧
      ∀ x : Word, ∃ sol : Nat, I.toSearchProblem.IsSolution (decodeNatVec x) sol ∧
        (natToBits sol).headD false = L x := by
  obtain ⟨pStep, cS, dS, cB, dB, cT, dT, hsol⟩ := clocked_giK_in_bm_fpspace k I
  let L : Word → Bool := fun x =>
    ((clockedStepLoop pStep cS dS cB dB x (2 ^ (cT * (x.length + 2) ^ dT))).getD []).headD false
  refine ⟨L, ⟨pStep, cS, dS, cB, dB, cT, dT, fun x => ?_⟩, fun x => ?_⟩
  · obtain ⟨sol, hloop, _⟩ := hsol x
    exact ⟨natToBits sol, hloop, by simp only [L, hloop, Option.getD_some]⟩
  · obtain ⟨sol, hloop, hIsSol⟩ := hsol x
    refine ⟨sol, hIsSol, ?_⟩
    simp only [L, hloop, Option.getD_some]

/-- **Re-Anchored Skelley–Thapen All-`k` Sub-`PSPACE` Separation (`doi:10.1112/plms/pdq044`):**
unites `ClockedInBM_FPSPACE_Search` (`∀ k, GI_k ⊆ FPSPACE`), `ClockedInBM_PSPACE` decision
projections, and the unconditional exponential `2^n` oracle separation `GI_k^O ⊊ PSPACE^O`. -/
theorem clocked_giK_strictly_below_pspace_oracle :
    (∀ (k : Nat) {ctx : Nat} (I : PV1GIKInstance k ctx),
      ClockedInBM_FPSPACE_Search I.toSearchProblem) ∧
    (∀ (k : Nat) {ctx : Nat} (I : PV1GIKInstance k ctx),
      ∃ L : Word → Bool, ClockedInBM_PSPACE L ∧
        ∀ x : Word, ∃ sol : Nat,
          I.toSearchProblem.IsSolution (decodeNatVec x) sol ∧
          (natToBits sol).headD false = L x) ∧
    (∀ (k n q : Nat), q < 2 ^ n →
      ∀ 𝒜 : GIMOracleAlg (k + 1) (2 ^ n) q,
        ∃ O_true O_false : (Fin (k + 1) → Fin (2 ^ n)) → Bool,
          (altGame (k + 1) (2 ^ n) (Nat.pow_pos (by decide)) O_true).zermeloValue = true ∧
          (altGame (k + 1) (2 ^ n) (Nat.pow_pos (by decide)) O_false).zermeloValue = false ∧
          𝒜.run O_true = 𝒜.run O_false) :=
  ⟨fun k {_ctx} I => clocked_giK_in_bm_fpspace k I,
   fun k {_ctx} I => clocked_giK_solutionBit_in_bm_pspace k I,
   fun k n q hq 𝒜 => giK_exponential_query_separation k n q hq 𝒜⟩

end GameInductionRepair

/-! ## Section 2: Machine Algebrization `InAlgIP` / `InSymIP` Refutations & Clocked Repair -/

section AlgebrizationIPRepair

/-- **Legacy Refutation of `MachineAlgebrizationCore.InAlgIP` and `AffineRelativizationCore.InSymIP`:**
because `dim`, `Prover : Word → Type`, and `encodeTranscript` are unconstrained and `x`-dependent,
setting `dim _ := 0`, `Prover x := if L x then Unit else Empty`, and the 2-instruction constant-accept
verifier places EVERY language `L : List Bool → Bool` in both `InAlgIP Õ L` and `InSymIP Õ L`. -/
theorem refute_inAlgIP_and_inSymIP_universal (Õ : AlgOracle) (L : List Bool → Bool) :
    InAlgIP Õ L ∧ InSymIP Õ L := by
  let V : AlgOracleMachine := { code := [.loadConst 0 1, .halt 0] }
  let PType : List Bool → Type := fun x => PLift (L x = true)
  have hrun (x : List Bool) (w : Nat → Nat) :
      (runAlgMachineSteps V Õ (3 * (x.length + 0 + 2) ^ 0) (initAlgState x [] w)).halted =
        some true := by
    have hT : 3 * (x.length + 0 + 2) ^ 0 = 3 := by simp
    rw [hT]
    simp [V, runAlgMachineSteps, stepAlgMachine, initAlgState, setReg]
  have hAlg : InAlgIP Õ L := by
    refine ⟨V, 3, 0, fun _ => 0, PType, fun _ _ _ _ => 0, fun x => ⟨fun hx => ?_, fun hx P => ?_⟩⟩
    · exact ⟨⟨hx⟩, fun _ => hrun x _⟩
    · exact absurd P.down (by simp [hx])
  exact ⟨hAlg, hAlg⟩

/-- Universal `x`-independent round prover type sending univariate polynomials over `ZMod (algPrime n)`
across `n` rounds. -/
abbrev AlgRoundProver (n _d : Nat) : Type := SumcheckProver (algPrime n) n

/-- Universal `x`-free round encoder serializing `(T.length, c_0, ..., c_d, r_i)` for an
`n`-round prover. At degree bound `d = 1`, this matches `encodeSumcheckRounds` verbatim. -/
def canonicalAlgRoundList {p : Nat} (d : Nat) :
    {n : Nat} → SumcheckProver p n → (Fin n → ZMod p) → List Nat
  | 0, .done, _ => []
  | _ + 1, .round g next, r =>
      let T := uPolyTrim p g
      [T.length] ++ (List.range (d + 1)).map (fun j => (T.getD j 0).val) ++ [(r 0).val] ++
        canonicalAlgRoundList d (next (r 0)) (Fin.tail r)

/-- Universal `x`-free work-tape accessor for an encoded `AlgRoundProver n d` transcript. -/
def canonicalAlgTranscriptWork (d : Nat) {n : Nat} (P : AlgRoundProver n d)
    (r : Fin n → ZMod (algPrime n)) : Nat → Nat :=
  fun addr => (canonicalAlgRoundList d P r).getD addr 0

/-- At degree `d = 1`, `canonicalAlgRoundList 1` equals `encodeSumcheckRounds` definitionally. -/
theorem canonicalAlgRoundList_one {p : Nat} :
    ∀ {n : Nat} (P : SumcheckProver p n) (r : Fin n → ZMod p),
      canonicalAlgRoundList 1 P r = encodeSumcheckRounds P r
  | 0, .done, _ => rfl
  | _ + 1, .round g next, r => by
      simp only [canonicalAlgRoundList, encodeSumcheckRounds, List.range_succ, List.range_zero,
        List.nil_append, List.map_cons, List.map_nil, List.cons_append]
      rw [canonicalAlgRoundList_one (next (r 0)) (Fin.tail r)]

/-- At degree `d = 1`, `canonicalAlgTranscriptWork 1` equals `encodeSumcheckWork` verbatim. -/
theorem canonicalAlgTranscriptWork_one {n : Nat} (P : AlgRoundProver n 1)
    (r : Fin n → ZMod (algPrime n)) :
    canonicalAlgTranscriptWork 1 P r = encodeSumcheckWork P r := by
  funext addr
  simp [canonicalAlgTranscriptWork, encodeSumcheckWork, canonicalAlgRoundList_one]

/-- Intermediate partial repair 1 (still unsound): hoisting `Prover : (n d : Nat) → Type` while
retaining an unconstrained `x`-dependent `encodeTranscript`. -/
def NaiveHoistedInAlgIP (Õ : AlgOracle) (L : List Bool → Bool) : Prop :=
  ∃ (V : AlgOracleMachine) (c k d : Nat) (dim : List Bool → Nat)
    (Prover : (n d : Nat) → Type)
    (encodeTranscript : (x : List Bool) → Prover (dim x) d →
      (Fin (dim x) → ZMod (algPrime (dim x))) → Nat → Nat),
    ∀ x : List Bool,
      let n := dim x
      let p := algPrime n
      let run (P : Prover n d) (r : Fin n → ZMod p) : Option Bool :=
        (runAlgMachineSteps V Õ (c * (x.length + n + 2) ^ k)
          (initAlgState x [] (encodeTranscript x P r))).halted
      (L x = true → ∃ P : Prover n d, ∀ r : Fin n → ZMod p, run P r = some true) ∧
      (L x = false → ∀ P : Prover n d,
        2 ^ n * ((allFieldPoints p n).filter fun r => run P r == some true).length < p ^ n)

/-- Intermediate partial repair 2 (still unsound): fixing both `AlgRoundProver` and universal `x`-free
`canonicalAlgTranscriptWork`, while leaving `dim : List Bool → Nat` unclocked. -/
def NaiveUnclockedDimInAlgIP (Õ : AlgOracle) (L : List Bool → Bool) : Prop :=
  ∃ (V : AlgOracleMachine) (c k d : Nat) (dim : List Bool → Nat),
    ∀ x : List Bool,
      let n := dim x
      let p := algPrime n
      let run (P : AlgRoundProver n d) (r : Fin n → ZMod p) : Option Bool :=
        (runAlgMachineSteps V Õ (c * (x.length + n + 2) ^ k)
          (initAlgState x [] (canonicalAlgTranscriptWork d P r))).halted
      (L x = true → ∃ P : AlgRoundProver n d, ∀ r : Fin n → ZMod p, run P r = some true) ∧
      (L x = false → ∀ P : AlgRoundProver n d,
        2 ^ n * ((allFieldPoints p n).filter fun r => run P r == some true).length < p ^ n)

/-- **Refutation of Both Intermediate Partial Repairs (`NaiveHoistedInAlgIP` & `NaiveUnclockedDimInAlgIP`):**
both intermediate definitions STILL collapse unconditionally to EVERY language `L : List Bool → Bool`,
because an `x`-dependent transcript encoder or unclocked `dim x := if L x then 1 else 0` can leak `L x`
directly onto work address `0` (detected in `3` steps by `[.loadConst 1 0, .loadWork 0 1, .halt 0]`). -/
theorem refute_naive_hoisted_and_unclocked_dim_inAlgIP (Õ : AlgOracle) (L : List Bool → Bool) :
    NaiveHoistedInAlgIP Õ L ∧ NaiveUnclockedDimInAlgIP Õ L := by
  let V : AlgOracleMachine := { code := [.loadConst 1 0, .loadWork 0 1, .halt 0] }
  have hrunWork (x : List Bool) (T : Nat) (w : Nat → Nat) :
      3 ≤ T →
      (runAlgMachineSteps V Õ T (initAlgState x [] w)).halted = some (decide (w 0 ≠ 0)) := by
    intro hT
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hT
    have h3 : (runAlgMachineSteps V Õ 3 (initAlgState x [] w)).halted = some (decide (w 0 ≠ 0)) := by
      simp [V, runAlgMachineSteps, stepAlgMachine, initAlgState, setReg]
    have hd : runAlgMachineSteps V Õ (3 + d) (initAlgState x [] w) =
        runAlgMachineSteps V Õ 3 (initAlgState x [] w) := by
      rw [runAlgMachineSteps_add, runAlgMachineSteps_of_halted V Õ d h3]
    rw [hd, h3]
  have hHoisted : NaiveHoistedInAlgIP Õ L := by
    refine ⟨V, 3, 0, 1, fun _ => 0, fun _ _ => Unit,
      fun x _ _ _ => if L x then 1 else 0, fun x => ?_⟩
    dsimp only
    have hT : 3 ≤ 3 * (x.length + 0 + 2) ^ 0 := by simp
    refine ⟨fun hx => ⟨(), fun r => ?_⟩, fun hx _ => ?_⟩
    · rw [hrunWork x _ _ hT]
      simp [hx]
    · have hfilt : ((allFieldPoints (algPrime 0) 0).filter fun r =>
          (runAlgMachineSteps V Õ (3 * (x.length + 0 + 2) ^ 0)
            (initAlgState x [] (fun _ => if L x then 1 else 0))).halted == some true) = [] := by
        rw [List.filter_eq_nil_iff]
        intro r _
        rw [hrunWork x _ _ hT]
        simp [hx]
      rw [hfilt]
      simp
  have hUnclockedDim : NaiveUnclockedDimInAlgIP Õ L := by
    refine ⟨V, 3, 0, 1, fun x => if L x then 1 else 0, fun x => ?_⟩
    dsimp only
    constructor
    · intro hx
      have hdim : (if L x then 1 else 0) = 1 := by simp [hx]
      have hT : 3 ≤ 3 * (x.length + (if L x then 1 else 0) + 2) ^ 0 := by simp
      let P1 : AlgRoundProver (if L x then 1 else 0) 1 :=
        hdim.symm ▸ SumcheckProver.round [1] (fun _ => .done)
      refine ⟨P1, fun r => ?_⟩
      rw [hrunWork x _ _ hT]
      have hw0 : canonicalAlgTranscriptWork 1 P1 r 0 = 1 := by
        let _ : Fact (1 < algPrime 1) := ⟨lt_of_lt_of_le (by decide) (algPrime_gt 1)⟩
        have h1ne : (1 : ZMod (algPrime 1)) ≠ 0 := one_ne_zero
        have htrim : uPolyTrim (algPrime 1) [(1 : ZMod (algPrime 1))] = [1] := by
          simp [uPolyTrim, h1ne]
        have heq : ∀ {a b : Nat} (h : a = b) (P : AlgRoundProver b 1) (r : Fin a → ZMod (algPrime a)),
            canonicalAlgTranscriptWork 1 (h.symm ▸ P) r 0 =
              canonicalAlgTranscriptWork 1 P (h ▸ r) 0 := by
          intro a b h P r; cases h; rfl
        rw [heq hdim _ r]
        change (canonicalAlgRoundList 1 (SumcheckProver.round [1] (fun _ => .done)) (hdim ▸ r)).getD 0 0 = 1
        simp only [canonicalAlgRoundList, List.range_succ, List.range_zero, List.nil_append,
          List.map_cons, List.map_nil, List.cons_append, htrim]
        rfl
      rw [hw0]
      rfl
    · intro hx P
      have hdim : (if L x then 1 else 0) = 0 := by simp [hx]
      have hT : 3 ≤ 3 * (x.length + (if L x then 1 else 0) + 2) ^ 0 := by simp
      have hw0 : ∀ r, canonicalAlgTranscriptWork 1 P r 0 = 0 := by
        intro r
        have heq : ∀ {a : Nat} (h : a = 0) (Q : AlgRoundProver a 1) (s : Fin a → ZMod (algPrime a)),
            canonicalAlgTranscriptWork 1 Q s 0 = 0 := by
          intro a h Q s; subst h; cases Q; rfl
        exact heq hdim P r
      have hfilt : ((allFieldPoints (algPrime (if L x then 1 else 0)) (if L x then 1 else 0)).filter fun r =>
          (runAlgMachineSteps V Õ (3 * (x.length + (if L x then 1 else 0) + 2) ^ 0)
            (initAlgState x [] (canonicalAlgTranscriptWork 1 P r))).halted == some true) = [] := by
        rw [List.filter_eq_nil_iff]
        intro r _
        rw [hrunWork x _ _ hT, hw0 r]
        simp
      rw [hfilt, List.length_nil, Nat.mul_zero, hdim, Nat.pow_zero]
      exact Nat.zero_lt_one
  exact ⟨hHoisted, hUnclockedDim⟩

/-- Clocked unary-output dimension extracted from `dimProg` within `c_d * (|x| + 2) ^ k_d`
`BinaryMachine` transducer transitions. -/
def clockedDim (dimProg : BinaryMachine.Program) (c_d k_d : Nat) (x : List Bool) : Nat :=
  ((evalTransducer dimProg x (c_d * (x.length + 2) ^ k_d)).getD []).length

/-- **Clocked `Type 0` Algebraic Interactive Proofs (`ClockedInAlgIP Õ L`):**
eliminates all three non-uniform leakage channels from `MachineAlgebrizationCore.InAlgIP`:
1. `Prover` is fixed to `AlgRoundProver (clockedDim dimProg c_d k_d x) d` (zero `x`-dependence);
2. `work` is initialized solely by universal `x`-free `canonicalAlgTranscriptWork d`;
3. `dim x` is computed in `Unary` by a clocked `BinaryMachine.Program` `dimProg` within
   `c_d * (|x| + 2) ^ k_d` transitions. -/
def ClockedInAlgIP (Õ : AlgOracle) (L : List Bool → Bool) : Prop :=
  ∃ (V : AlgOracleMachine) (c k d : Nat)
    (dimProg : BinaryMachine.Program) (c_d k_d : Nat),
    (∀ x : List Bool, ∃ w : Word,
      evalTransducer dimProg x (c_d * (x.length + 2) ^ k_d) = some w ∧
      w = List.replicate w.length true) ∧
    ∀ x : List Bool,
      let n := clockedDim dimProg c_d k_d x
      let p := algPrime n
      let run (P : AlgRoundProver n d) (r : Fin n → ZMod p) : Option Bool :=
        (runAlgMachineSteps V Õ (c * (x.length + n + 2) ^ k)
          (initAlgState x [] (canonicalAlgTranscriptWork d P r))).halted
      (L x = true → ∃ P : AlgRoundProver n d, ∀ r : Fin n → ZMod p, run P r = some true) ∧
      (L x = false → ∀ P : AlgRoundProver n d,
        2 ^ n * ((allFieldPoints p n).filter fun r => run P r == some true).length < p ^ n)

/-- **Clocked `Type 0` Symmetric Interactive Proofs (`ClockedInSymIP A L`):**
definitional clocked single-oracle counterpart of `AffineRelativizationCore.InSymIP`. -/
def ClockedInSymIP (A : AlgOracle) (L : List Bool → Bool) : Prop :=
  ClockedInAlgIP A L

/-- Every language in `ClockedInAlgIP Õ` embeds cleanly into legacy `MachineAlgebrizationCore.InAlgIP Õ`. -/
theorem clockedInAlgIP_subset_legacy {Õ : AlgOracle} {L : List Bool → Bool}
    (h : ClockedInAlgIP Õ L) : InAlgIP Õ L := by
  rcases h with ⟨V, c, k, d, dimProg, c_d, k_d, _, hspec⟩
  exact ⟨V, c, k, clockedDim dimProg c_d k_d,
    fun x => AlgRoundProver (clockedDim dimProg c_d k_d x) d,
    fun _ P r => canonicalAlgTranscriptWork d P r, hspec⟩

/-- **`c = 0` Step-Budget Blindness Anti-Collapse for `ClockedInAlgIP`:**
when the verifier step-budget multiplier `c = 0`, `runAlgMachineSteps` performs `0` transitions and
stays at `.halted = none`, rejecting every witness that accepts any input. -/
theorem clockedInAlgIP_no_c_zero (Õ : AlgOracle) (L : List Bool → Bool)
    (hxTrue : ∃ x : List Bool, L x = true)
    (V : AlgOracleMachine) (k d : Nat) (dimProg : BinaryMachine.Program) (c_d k_d : Nat) :
    ¬ (∀ x : List Bool,
        let n := clockedDim dimProg c_d k_d x
        let p := algPrime n
        let run (P : AlgRoundProver n d) (r : Fin n → ZMod p) : Option Bool :=
          (runAlgMachineSteps V Õ (0 * (x.length + n + 2) ^ k)
            (initAlgState x [] (canonicalAlgTranscriptWork d P r))).halted
        (L x = true → ∃ P : AlgRoundProver n d, ∀ r : Fin n → ZMod p, run P r = some true) ∧
        (L x = false → ∀ P : AlgRoundProver n d,
          2 ^ n * ((allFieldPoints p n).filter fun r => run P r == some true).length < p ^ n)) := by
  intro h
  rcases hxTrue with ⟨x, hx⟩
  obtain ⟨P, hP⟩ := (h x).1 hx
  have hpt : (allFieldPoints (algPrime (clockedDim dimProg c_d k_d x))
      (clockedDim dimProg c_d k_d x)) ≠ [] := by
    intro hemp
    have hlen := allFieldPoints_length (algPrime_pos (clockedDim dimProg c_d k_d x))
      (clockedDim dimProg c_d k_d x)
    rw [hemp, List.length_nil] at hlen
    have hpos : 0 < (algPrime (clockedDim dimProg c_d k_d x)) ^ (clockedDim dimProg c_d k_d x) :=
      Nat.pow_pos (algPrime_pos (clockedDim dimProg c_d k_d x))
    omega
  cases hpt_hd : allFieldPoints (algPrime (clockedDim dimProg c_d k_d x))
      (clockedDim dimProg c_d k_d x) with
  | nil => exact hpt hpt_hd
  | cons r₀ _ =>
      have hr0 := hP r₀
      simp [runAlgMachineSteps, initAlgState] at hr0

/-- Computably encode a `ClockedInAlgIP` witness tuple `(V, c, k, d, dimProg, c_d, k_d)` as `Nat`. -/
def encodeClockedAlgIPWitness
    (w : AlgOracleMachine × Nat × Nat × Nat × BinaryMachine.Program × Nat × Nat) : Nat :=
  encodeNatList
    [ encodeAlgMachine w.1
    , w.2.1
    , w.2.2.1
    , w.2.2.2.1
    , Encodable.encode w.2.2.2.2.1
    , w.2.2.2.2.2.1
    , w.2.2.2.2.2.2 ]

/-- Decode `e : Nat` back into a `ClockedInAlgIP` witness tuple. -/
def decodeClockedAlgIPWitness (e : Nat) :
    AlgOracleMachine × Nat × Nat × Nat × BinaryMachine.Program × Nat × Nat :=
  let ns := decodeNatList e
  ( decodeAlgMachine (ns.getD 0 0)
  , ns.getD 1 0
  , ns.getD 2 0
  , ns.getD 3 0
  , BinaryMachine.decodeProgram (ns.getD 4 0)
  , ns.getD 5 0
  , ns.getD 6 0 )

/-- Exact round-trip law `decodeClockedAlgIPWitness (encodeClockedAlgIPWitness w) = w`. -/
@[simp] theorem decode_encodeClockedAlgIPWitness
    (w : AlgOracleMachine × Nat × Nat × Nat × BinaryMachine.Program × Nat × Nat) :
    decodeClockedAlgIPWitness (encodeClockedAlgIPWitness w) = w := by
  rcases w with ⟨V, c, k, d, dimProg, c_d, k_d⟩
  simp [encodeClockedAlgIPWitness, decodeClockedAlgIPWitness]

/-- Deciding predicate induced by a `ClockedInAlgIP` parameter tuple on input `x` and oracle `Õ`. -/
def clockedAlgIPAccepts (Õ : AlgOracle)
    (w : AlgOracleMachine × Nat × Nat × Nat × BinaryMachine.Program × Nat × Nat)
    (x : List Bool) : Prop :=
  let (V, c, k, d, dimProg, c_d, k_d) := w
  let n := clockedDim dimProg c_d k_d x
  ∃ P : AlgRoundProver n d, ∀ r : Fin n → ZMod (algPrime n),
    (runAlgMachineSteps V Õ (c * (x.length + n + 2) ^ k)
      (initAlgState x [] (canonicalAlgTranscriptWork d P r))).halted = some true

/-- Diagonal language separating `2^ℕ` from `ClockedInAlgIP Õ` for any oracle `Õ`. -/
noncomputable def diagClockedAlgIP (Õ : AlgOracle) (x : List Bool) : Bool :=
  !(by
    classical
    exact decide (clockedAlgIPAccepts Õ (decodeClockedAlgIPWitness x.length) x))

/-- **Countable Cantor Anti-Collapse for `ClockedInAlgIP` and `ClockedInSymIP`:**
for EVERY algebraic oracle `Õ`, `diagClockedAlgIP Õ ∉ ClockedInAlgIP Õ` (hence `∉ ClockedInSymIP Õ`). -/
theorem clockedInAlgIP_cantor_anti_collapse (Õ : AlgOracle) :
    ∃ L : List Bool → Bool, ¬ ClockedInAlgIP Õ L ∧ ¬ ClockedInSymIP Õ L := by
  classical
  have hnot : ¬ ClockedInAlgIP Õ (diagClockedAlgIP Õ) := by
    intro h
    rcases h with ⟨V, c, k, d, dimProg, c_d, k_d, _, hspec⟩
    let w := (V, c, k, d, dimProg, c_d, k_d)
    let x : List Bool := List.replicate (encodeClockedAlgIPWitness w) false
    have hpar : decodeClockedAlgIPWitness x.length = w := by
      rw [List.length_replicate]; exact decode_encodeClockedAlgIPWitness w
    have hspecx := hspec x
    cases hL : diagClockedAlgIP Õ x with
    | true =>
        obtain ⟨P, hP⟩ := hspecx.1 hL
        have hacc : clockedAlgIPAccepts Õ w x := ⟨P, hP⟩
        dsimp only [diagClockedAlgIP] at hL
        rw [hpar] at hL
        simp [hacc] at hL
    | false =>
        have hacc : clockedAlgIPAccepts Õ w x := by
          dsimp only [diagClockedAlgIP] at hL
          rw [hpar] at hL
          by_contra hnone
          simp [hnone] at hL
        obtain ⟨P, hP⟩ := hacc
        have hsnd := hspecx.2 hL P
        let p := algPrime (clockedDim dimProg c_d k_d x)
        let n := clockedDim dimProg c_d k_d x
        have hfilt : ((allFieldPoints p n).filter fun r =>
            (runAlgMachineSteps V Õ (c * (x.length + n + 2) ^ k)
              (initAlgState x [] (canonicalAlgTranscriptWork d P r))).halted ==
              some true) = allFieldPoints p n := by
          rw [List.filter_eq_self]
          intro r _
          simp only [beq_iff_eq]
          exact hP r
        change 2 ^ n * ((allFieldPoints p n).filter _).length < p ^ n at hsnd
        rw [hfilt, allFieldPoints_length (algPrime_pos n) n] at hsnd
        have h2pos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
        have hmul : p ^ n ≤ 2 ^ n * p ^ n := Nat.le_mul_of_pos_left (p ^ n) h2pos
        exact absurd hsnd (Nat.not_lt_of_ge hmul)
  exact ⟨diagClockedAlgIP Õ, hnot, hnot⟩

/-- Eight-state linear-time `BinaryMachine.Program` computing `fun x => List.replicate (sumcheckDim x) true`:
validates `x = unary n ++ unary c`, erases the separator after `unary n`, and halts positioned at
cell `0` containing `n` `true` bits (or halts on blank `[]` for any malformed instance). -/
def sumcheckDimProg : BinaryMachine.Program :=
  [ [(7, 0), (1, 2), (0, 2)]
  , [(7, 0), (2, 2), (1, 2)]
  , [(3, 1), (7, 3), (7, 3)]
  , [(7, 0), (4, 1), (7, 0)]
  , [(7, 0), (5, 3), (4, 1)]
  , [(6, 1), (7, 0), (7, 0)]
  , [(7, 2), (7, 0), (6, 1)]
  , [(7, 0), (7, 0), (7, 0)]
  ]

private theorem sd_executes_add {p : BinaryMachine.Program} {a b : BinaryMachine.Config}
    {c : BinaryMachine.Config} {t₁ t₂ : Nat}
    (h₁ : ClockedSearch.Executes (BinaryMachine.step p) a t₁ b)
    (h₂ : ClockedSearch.Executes (BinaryMachine.step p) b t₂ c) :
    ClockedSearch.Executes (BinaryMachine.step p) a (t₁ + t₂) c := by
  induction h₁ with
  | refl _ => simpa using h₂
  | next hstep _ ih =>
      rw [Nat.succ_add]
      exact ClockedSearch.Executes.next hstep (ih h₂)

private theorem sd_scan0 (w : Word) (L : List BinaryMachine.Symbol) :
    match OracleCircuit.parseUnary w with
    | none =>
        ∃ t : Nat, t ≤ w.length ∧ ∃ L' R' : List BinaryMachine.Symbol,
          ClockedSearch.Executes (BinaryMachine.step sumcheckDimProg)
            (0, L, (w.map some).head?.getD none, (w.map some).tail) t (0, L', none, R')
    | some (n, r1) =>
        ClockedSearch.Executes (BinaryMachine.step sumcheckDimProg)
          (0, L, (w.map some).head?.getD none, (w.map some).tail) (n + 1)
          (1, some false :: List.replicate n (some true) ++ L,
            (r1.map some).head?.getD none, (r1.map some).tail) := by
  induction w generalizing L with
  | nil =>
      refine ⟨0, Nat.le_refl 0, L, [], ClockedSearch.Executes.refl _⟩
  | cons b ws ih =>
      cases b with
      | false =>
          dsimp only [OracleCircuit.parseUnary, List.map_cons, List.head?_cons, Option.getD_some,
            List.tail_cons]
          have hstep : BinaryMachine.step sumcheckDimProg
              (0, L, some false, ws.map some) =
              some (1, some false :: L, (ws.map some).head?.getD none, (ws.map some).tail) := by
            rfl
          exact ClockedSearch.Executes.next hstep (ClockedSearch.Executes.refl _)
      | true =>
          dsimp only [OracleCircuit.parseUnary, List.map_cons, List.head?_cons, Option.getD_some,
            List.tail_cons]
          have hstep : BinaryMachine.step sumcheckDimProg
              (0, L, some true, ws.map some) =
              some (0, some true :: L, (ws.map some).head?.getD none, (ws.map some).tail) := by
            rfl
          have ih' := ih (some true :: L)
          cases hu : OracleCircuit.parseUnary ws with
          | none =>
              simp only [hu] at ih' ⊢
              obtain ⟨t, ht, L', R', hex⟩ := ih'
              exact ⟨t + 1, Nat.succ_le_succ ht, L', R', ClockedSearch.Executes.next hstep hex⟩
          | some p =>
              simp only [hu, Option.map_some] at ih' ⊢
              rcases p with ⟨n, r1⟩
              dsimp only at ih' ⊢
              have hcons : some false :: List.replicate n (some true) ++ (some true :: L) =
                  some false :: List.replicate (n + 1) (some true) ++ L := by
                simp [List.replicate_succ']
              rw [← hcons]
              exact ClockedSearch.Executes.next hstep ih'

private theorem sd_scan1 (w : Word) (L : List BinaryMachine.Symbol) :
    match OracleCircuit.parseUnary w with
    | none =>
        ∃ t : Nat, t ≤ w.length ∧ ∃ L' R' : List BinaryMachine.Symbol,
          ClockedSearch.Executes (BinaryMachine.step sumcheckDimProg)
            (1, L, (w.map some).head?.getD none, (w.map some).tail) t (1, L', none, R')
    | some (c, r2) =>
        ClockedSearch.Executes (BinaryMachine.step sumcheckDimProg)
          (1, L, (w.map some).head?.getD none, (w.map some).tail) (c + 1)
          (2, some false :: List.replicate c (some true) ++ L,
            (r2.map some).head?.getD none, (r2.map some).tail) := by
  induction w generalizing L with
  | nil =>
      refine ⟨0, Nat.le_refl 0, L, [], ClockedSearch.Executes.refl _⟩
  | cons b ws ih =>
      cases b with
      | false =>
          dsimp only [OracleCircuit.parseUnary, List.map_cons, List.head?_cons, Option.getD_some,
            List.tail_cons]
          have hstep : BinaryMachine.step sumcheckDimProg
              (1, L, some false, ws.map some) =
              some (2, some false :: L, (ws.map some).head?.getD none, (ws.map some).tail) := by
            rfl
          exact ClockedSearch.Executes.next hstep (ClockedSearch.Executes.refl _)
      | true =>
          dsimp only [OracleCircuit.parseUnary, List.map_cons, List.head?_cons, Option.getD_some,
            List.tail_cons]
          have hstep : BinaryMachine.step sumcheckDimProg
              (1, L, some true, ws.map some) =
              some (1, some true :: L, (ws.map some).head?.getD none, (ws.map some).tail) := by
            rfl
          have ih' := ih (some true :: L)
          cases hu : OracleCircuit.parseUnary ws with
          | none =>
              simp only [hu] at ih' ⊢
              obtain ⟨t, ht, L', R', hex⟩ := ih'
              exact ⟨t + 1, Nat.succ_le_succ ht, L', R', ClockedSearch.Executes.next hstep hex⟩
          | some p =>
              simp only [hu, Option.map_some] at ih' ⊢
              rcases p with ⟨c, r2⟩
              dsimp only at ih' ⊢
              have hcons : some false :: List.replicate c (some true) ++ (some true :: L) =
                  some false :: List.replicate (c + 1) (some true) ++ L := by
                simp [List.replicate_succ']
              rw [← hcons]
              exact ClockedSearch.Executes.next hstep ih'

private theorem sd_scan4 :
    ∀ (m : Nat) (L_n R : List BinaryMachine.Symbol),
      ∃ R' : List BinaryMachine.Symbol,
        ClockedSearch.Executes (BinaryMachine.step sumcheckDimProg)
          (4, List.replicate m (some true) ++ some false :: L_n, some true, R) (m + 1)
          (4, L_n, some false, R')
  | 0, L_n, R => by
      have hstep : BinaryMachine.step sumcheckDimProg
          (4, some false :: L_n, some true, R) =
          some (4, L_n, some false, some true :: R) := rfl
      exact ⟨some true :: R, ClockedSearch.Executes.next hstep (ClockedSearch.Executes.refl _)⟩
  | m + 1, L_n, R => by
      have hstep : BinaryMachine.step sumcheckDimProg
          (4, some true :: (List.replicate m (some true) ++ some false :: L_n), some true, R) =
          some (4, List.replicate m (some true) ++ some false :: L_n, some true, some true :: R) :=
        rfl
      obtain ⟨R', hex⟩ := sd_scan4 m L_n (some true :: R)
      exact ⟨R', ClockedSearch.Executes.next hstep hex⟩

private theorem sd_scan6 :
    ∀ (m : Nat) (R : List BinaryMachine.Symbol),
      ClockedSearch.Executes (BinaryMachine.step sumcheckDimProg)
        (6, List.replicate m (some true), some true, R) (m + 1)
        (6, [], none, List.replicate (m + 1) (some true) ++ R)
  | 0, R => by
      have hstep : BinaryMachine.step sumcheckDimProg (6, [], some true, R) =
          some (6, [], none, some true :: R) := rfl
      exact ClockedSearch.Executes.next hstep (ClockedSearch.Executes.refl _)
  | m + 1, R => by
      have hstep : BinaryMachine.step sumcheckDimProg
          (6, some true :: List.replicate m (some true), some true, R) =
          some (6, List.replicate m (some true), some true, some true :: R) := rfl
      have hex := sd_scan6 m (some true :: R)
      have hrep : List.replicate (m + 1) (some true) ++ some true :: R =
          List.replicate (m + 2) (some true) ++ R := by
        simp [List.replicate_succ']
      rw [hrep] at hex
      exact ClockedSearch.Executes.next hstep hex

/-- **Specification of `sumcheckDimProg`:**
within `3 * (|x| + 2)` steps of `BinaryMachine` execution, `sumcheckDimProg` halts with
`List.replicate (sumcheckDim x) true` on the tape for every input `x : Word`. -/
theorem sumcheckDimProg_spec (x : Word) :
    evalTransducer sumcheckDimProg x (3 * (x.length + 2) ^ 1) =
      some (List.replicate (sumcheckDim x) true) := by
  rw [evalTransducer_spec]
  have hlen_parse : ∀ {w : Word} {k : Nat} {rest : Word},
      OracleCircuit.parseUnary w = some (k, rest) → w.length = k + 1 + rest.length := by
    intro w k rest hp
    rw [OracleCircuit.parseUnary_sound w k rest hp, List.length_append,
      OracleCircuit.unary_length]
  have hscan0 := sd_scan0 x []
  cases hu1 : OracleCircuit.parseUnary x with
  | none =>
      rw [hu1] at hscan0
      obtain ⟨t, ht, L', R', hex⟩ := hscan0
      have hdim0 : sumcheckDim x = 0 := by simp [sumcheckDim, parseCountInstance, hu1]
      rw [hdim0, List.replicate_zero]
      have hout : haltWordOutput sumcheckDimProg (0, L', none, R') = some [] := by rfl
      exact ⟨t, by simp only [Nat.pow_one]; omega, _, hex, hout⟩
  | some p1 =>
      rw [hu1] at hscan0
      rcases p1 with ⟨n, r1⟩
      have hxlen1 := hlen_parse hu1
      have hscan1 := sd_scan1 r1 (some false :: List.replicate n (some true))
      have hscan0' : ClockedSearch.Executes (BinaryMachine.step sumcheckDimProg)
          (0, [], (x.map some).head?.getD none, (x.map some).tail) (n + 1)
          (1, some false :: List.replicate n (some true),
            (r1.map some).head?.getD none, (r1.map some).tail) := by
        simpa using hscan0
      cases hu2 : OracleCircuit.parseUnary r1 with
      | none =>
          rw [hu2] at hscan1
          obtain ⟨t1, ht1, L', R', hex1⟩ := hscan1
          have hdim0 : sumcheckDim x = 0 := by simp [sumcheckDim, parseCountInstance, hu1, hu2]
          rw [hdim0, List.replicate_zero]
          have hout : haltWordOutput sumcheckDimProg (1, L', none, R') = some [] := by rfl
          exact ⟨(n + 1) + t1, by simp only [Nat.pow_one]; omega, _,
            sd_executes_add hscan0' hex1, hout⟩
      | some p2 =>
          rw [hu2] at hscan1
          rcases p2 with ⟨c, r2⟩
          dsimp only at hscan1
          have hxlen2 := hlen_parse hu2
          cases r2 with
          | cons b bs =>
              have hdim0 : sumcheckDim x = 0 := by
                simp [sumcheckDim, parseCountInstance, hu1, hu2]
              rw [hdim0, List.replicate_zero]
              have hstep2 : BinaryMachine.step sumcheckDimProg
                  (2, some false :: List.replicate c (some true) ++
                    some false :: List.replicate n (some true),
                    some b, bs.map some) =
                  some (7, some false :: List.replicate c (some true) ++
                    some false :: List.replicate n (some true),
                    none, bs.map some) := by
                cases b <;> rfl
              have hex := sd_executes_add (sd_executes_add hscan0' hscan1)
                (ClockedSearch.Executes.next hstep2 (ClockedSearch.Executes.refl _))
              have hout : haltWordOutput sumcheckDimProg
                  (7, some false :: List.replicate c (some true) ++
                    some false :: List.replicate n (some true),
                    none, bs.map some) = some [] := by rfl
              refine ⟨(n + 1) + (c + 1) + 1, ?_, _, hex, hout⟩
              simp only [List.length_cons] at hxlen2
              simp only [Nat.pow_one]; omega
          | nil =>
              have hdimn : sumcheckDim x = n := by
                simp [sumcheckDim, parseCountInstance, hu1, hu2]
              rw [hdimn]
              have hxlen : x.length = n + c + 2 := by
                simp only [List.length_nil] at hxlen2; omega
              have h23 : BinaryMachine.step sumcheckDimProg
                  (2, some false :: List.replicate c (some true) ++
                    some false :: List.replicate n (some true),
                    none, []) =
                  some (3, List.replicate c (some true) ++
                    some false :: List.replicate n (some true),
                    some false, [none]) := by rfl
              have hex_to3 := sd_executes_add (sd_executes_add hscan0' hscan1)
                (ClockedSearch.Executes.next h23 (ClockedSearch.Executes.refl _))
              have hex_3to4 : ∃ R'', ClockedSearch.Executes (BinaryMachine.step sumcheckDimProg)
                  (3, List.replicate c (some true) ++
                    some false :: List.replicate n (some true),
                    some false, [none])
                  (c + 1) (4, List.replicate n (some true), some false, R'') := by
                cases c with
                | zero =>
                    have h34 : BinaryMachine.step sumcheckDimProg
                        (3, some false :: List.replicate n (some true), some false, [none]) =
                        some (4, List.replicate n (some true), some false, [some false, none]) :=
                      rfl
                    exact ⟨_, ClockedSearch.Executes.next h34 (ClockedSearch.Executes.refl _)⟩
                | succ m =>
                    have h34 : BinaryMachine.step sumcheckDimProg
                        (3, some true :: (List.replicate m (some true) ++
                          some false :: List.replicate n (some true)), some false, [none]) =
                        some (4, List.replicate m (some true) ++
                          some false :: List.replicate n (some true), some true,
                          [some false, none]) := rfl
                    obtain ⟨R'', h4⟩ := sd_scan4 m (List.replicate n (some true)) [some false, none]
                    exact ⟨R'', ClockedSearch.Executes.next h34 h4⟩
              obtain ⟨R'', hex34⟩ := hex_3to4
              have h45 : BinaryMachine.step sumcheckDimProg
                  (4, List.replicate n (some true), some false, R'') =
                  some (5, List.replicate n (some true), none, R'') := by rfl
              cases n with
              | zero =>
                  have h56 : BinaryMachine.step sumcheckDimProg (5, [], none, R'') =
                      some (6, [], none, none :: R'') := by rfl
                  have h67 : BinaryMachine.step sumcheckDimProg (6, [], none, none :: R'') =
                      some (7, [none], none, R'') := by rfl
                  have hex := sd_executes_add
                    (sd_executes_add hex_to3 hex34)
                    (ClockedSearch.Executes.next h45
                      (ClockedSearch.Executes.next h56
                        (ClockedSearch.Executes.next h67 (ClockedSearch.Executes.refl _))))
                  have hout : haltWordOutput sumcheckDimProg (7, [none], none, R'') =
                      some (List.replicate 0 true) := by rfl
                  refine ⟨(0 + 1) + (c + 1) + 1 + (c + 1) + 3, ?_, _, hex, hout⟩
                  simp only [Nat.pow_one]; omega
              | succ n' =>
                  have h56 : BinaryMachine.step sumcheckDimProg
                      (5, some true :: List.replicate n' (some true), none, R'') =
                      some (6, List.replicate n' (some true), some true, none :: R'') := by rfl
                  have hex6 := sd_scan6 n' (none :: R'')
                  have h67 : BinaryMachine.step sumcheckDimProg
                      (6, [], none, List.replicate (n' + 1) (some true) ++ none :: R'') =
                      some (7, [none], some true,
                        List.replicate n' (some true) ++ none :: R'') := by rfl
                  have hex := sd_executes_add
                    (sd_executes_add hex_to3 hex34)
                    (ClockedSearch.Executes.next h45
                      (ClockedSearch.Executes.next h56
                        (sd_executes_add hex6
                          (ClockedSearch.Executes.next h67 (ClockedSearch.Executes.refl _)))))
                  have hout : haltWordOutput sumcheckDimProg
                      (7, [none], some true,
                        List.replicate n' (some true) ++ none :: R'') =
                      some (List.replicate (n' + 1) true) := by
                    simp only [haltWordOutput, isHaltConfig, sumcheckDimProg, BinaryMachine.lookup,
                      Encodable.encode, tapeWord, List.replicate_succ]
                    rw [show readTapePrefix
                        (some true :: (List.replicate n' (some true) ++ none :: R'')) =
                        true :: List.replicate n' true by
                      have hmap : List.replicate n' (some true) =
                          (List.replicate n' true).map some := List.map_replicate.symm
                      rw [hmap]
                      exact congrArg (true :: ·) (readTapePrefix_map_some_cons_none _ _)]
                    rfl
                  refine ⟨_, ?_, _, hex, hout⟩
                  simp only [Nat.pow_one]; omega

/-- **Re-Anchored Positive Algebrization (`clocked_sumcheck_algOracleMachine_algebrizes`,
`doi:10.1145/1490270.1490272`):**
over the fixed per-length prime field `ZMod (algPrime n)`, the clocked `AlgOracleMachine` verifier
`sumcheckVerifierMachine` paired with the 8-state unary dimension program `sumcheckDimProg`
decides `sumcheckCountLang A` inside `ClockedInAlgIP (mleExtFixed A)` and
`ClockedInSymIP (mleExtFixed A)` with completeness `1` and soundness `< 2 ^ (-n)`. -/
theorem clocked_sumcheck_algOracleMachine_algebrizes (A : BooleanOracle) :
    (∀ (n : Nat) (r : Fin n → ZMod (algPrime n)),
      let x := OracleCircuit.unary n ++ OracleCircuit.unary (boolSupportCount n (A n))
      let T := 30 * (x.length + n + 2) ^ 1
      (runAlgMachineSteps sumcheckVerifierMachine (mleExtFixed A) T
        (initAlgState x [] (canonicalAlgTranscriptWork 1
          (honestSumcheckProver (algPrime n) (mleExtFixed A n)) r))).halted = some true) ∧
    (∀ (n c : Nat) (P : AlgRoundProver n 1),
      c ≠ boolSupportCount n (A n) →
      let x := OracleCircuit.unary n ++ OracleCircuit.unary c
      let T := 30 * (x.length + n + 2) ^ 1
      let cnt := ((allFieldPoints (algPrime n) n).filter fun r =>
        (runAlgMachineSteps sumcheckVerifierMachine (mleExtFixed A) T
          (initAlgState x [] (canonicalAlgTranscriptWork 1 P r))).halted == some true).length
      cnt ≤ n * (algPrime n) ^ (n - 1) ∧ 2 ^ n * cnt < (algPrime n) ^ n) ∧
    ClockedInAlgIP (mleExtFixed A) (sumcheckCountLang A) ∧
    ClockedInSymIP (mleExtFixed A) (sumcheckCountLang A) := by
  have hbase := sumcheck_algOracleMachine_algebrizes A
  have hdimProg : ∀ x : Word, clockedDim sumcheckDimProg 3 1 x = sumcheckDim x := by
    intro x
    rw [clockedDim, sumcheckDimProg_spec x, Option.getD_some, List.length_replicate]
  have hAlg : ClockedInAlgIP (mleExtFixed A) (sumcheckCountLang A) := by
    refine ⟨sumcheckVerifierMachine, 30, 1, 1, sumcheckDimProg, 3, 1,
      fun x => ⟨List.replicate (sumcheckDim x) true, sumcheckDimProg_spec x,
        by simp⟩,
      fun x => ?_⟩
    have hspec_at : ∀ m : Nat, m = sumcheckDim x →
        (sumcheckCountLang A x = true → ∃ P : AlgRoundProver m 1,
          ∀ r : Fin m → ZMod (algPrime m),
            (runAlgMachineSteps sumcheckVerifierMachine (mleExtFixed A)
              (30 * (x.length + m + 2) ^ 1)
              (initAlgState x [] (canonicalAlgTranscriptWork 1 P r))).halted = some true) ∧
        (sumcheckCountLang A x = false → ∀ P : AlgRoundProver m 1,
          2 ^ m * ((allFieldPoints (algPrime m) m).filter fun r =>
            (runAlgMachineSteps sumcheckVerifierMachine (mleExtFixed A)
              (30 * (x.length + m + 2) ^ 1)
              (initAlgState x [] (canonicalAlgTranscriptWork 1 P r))).halted ==
              some true).length < (algPrime m) ^ m) := by
      intro m hm
      subst hm
      have hcomp := hbase.1
      have hsound := hbase.2.1
      cases hp : parseCountInstance x with
      | none =>
          constructor
          · intro hL
            simp [sumcheckCountLang, hp] at hL
          · intro _ P
            have hemp : ((allFieldPoints (algPrime (sumcheckDim x)) (sumcheckDim x)).filter fun r =>
                (runAlgMachineSteps sumcheckVerifierMachine (mleExtFixed A)
                  (30 * (x.length + sumcheckDim x + 2) ^ 1)
                  (initAlgState x [] (canonicalAlgTranscriptWork 1 P r))).halted ==
                  some true) = [] := by
              rw [List.filter_eq_nil_iff]
              intro r _
              rw [canonicalAlgTranscriptWork_one]
              rw [sumcheckVerifierMachine_spec A x P r, hp]
              simp
            rw [hemp, List.length_nil, Nat.mul_zero]
            exact Nat.pow_pos (algPrime_pos _)
      | some nc =>
          rcases nc with ⟨n, c'⟩
          have hx_eq : x = OracleCircuit.unary n ++ OracleCircuit.unary c' := by
            unfold parseCountInstance at hp
            cases hu1 : OracleCircuit.parseUnary x with
            | none => simp [hu1] at hp
            | some p1 =>
                rcases p1 with ⟨n1, r1⟩
                simp only [hu1] at hp
                cases hu2 : OracleCircuit.parseUnary r1 with
                | none => simp [hu2] at hp
                | some p2 =>
                    rcases p2 with ⟨c1, r2⟩
                    cases r2 with
                    | cons _ _ => simp [hu2] at hp
                    | nil =>
                        simp only [hu2, Option.some.injEq, Prod.mk.injEq] at hp
                        rcases hp with ⟨rfl, rfl⟩
                        rw [OracleCircuit.parseUnary_sound x n1 r1 hu1,
                          OracleCircuit.parseUnary_sound r1 c1 [] hu2, List.append_nil]
          have hdim_eq : sumcheckDim x = n := by simp [sumcheckDim, hp]
          constructor
          · intro hL
            simp only [sumcheckCountLang, hp, decide_eq_true_eq] at hL
            rcases hL with ⟨_, hcnt_eq⟩
            let P0 : AlgRoundProver (sumcheckDim x) 1 :=
              hdim_eq.symm ▸ honestSumcheckProver (algPrime n) (mleExtFixed A n)
            refine ⟨P0, fun r => ?_⟩
            rw [canonicalAlgTranscriptWork_one]
            have hcast : ∀ {a b : Nat} (h : a = b) (P : SumcheckProver (algPrime b) b)
                (r : Fin a → ZMod (algPrime a)),
                (runAlgMachineSteps sumcheckVerifierMachine (mleExtFixed A)
                  (30 * (x.length + a + 2) ^ 1)
                  (initAlgState x [] (encodeSumcheckWork (h.symm ▸ P) r))).halted =
                (runAlgMachineSteps sumcheckVerifierMachine (mleExtFixed A)
                  (30 * (x.length + b + 2) ^ 1)
                  (initAlgState x [] (encodeSumcheckWork P (h ▸ r)))).halted := by
              intro a b h P r; cases h; rfl
            dsimp only [P0]
            have hgoal := hcomp n (hdim_eq ▸ r)
            dsimp only at hgoal
            have heqx : OracleCircuit.unary n ++ OracleCircuit.unary (boolSupportCount n (A n)) = x := by
              rw [hcnt_eq, ← hx_eq]
            have hrun_x : ∀ {y z : Word}, y = z → ∀ (w : Nat → Nat),
                (runAlgMachineSteps sumcheckVerifierMachine (mleExtFixed A)
                  (30 * (y.length + n + 2) ^ 1) (initAlgState y [] w)).halted =
                (runAlgMachineSteps sumcheckVerifierMachine (mleExtFixed A)
                  (30 * (z.length + n + 2) ^ 1) (initAlgState z [] w)).halted := by
              intro y z hy w; subst hy; rfl
            rw [hcast hdim_eq (honestSumcheckProver (algPrime n) (mleExtFixed A n)) r]
            rw [← hrun_x heqx]
            exact hgoal
          · intro hL P
            by_cases hceq : c' = boolSupportCount n (A n)
            · subst hceq
              have hcnt_lt : boolSupportCount n (A n) < algPrime n := by
                have h1 : boolSupportCount n (A n) ≤ 2 ^ n :=
                  le_trans (List.length_filter_le _ _) (by rw [allBoolVecs_length])
                have h2 : 2 ^ n < 2 ^ (2 * n + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
                have h3 := algPrime_gt n
                omega
              simp [sumcheckCountLang, hp, hcnt_lt] at hL
            · have hsnd := (hsound n c' (hdim_eq ▸ P) hceq).2
              have hcast_cnt : ∀ {a b : Nat} (h : a = b) (Q : SumcheckProver (algPrime a) a),
                  2 ^ a * ((allFieldPoints (algPrime a) a).filter fun r =>
                    (runAlgMachineSteps sumcheckVerifierMachine (mleExtFixed A)
                      (30 * (x.length + a + 2) ^ 1)
                      (initAlgState x [] (canonicalAlgTranscriptWork 1 Q r))).halted ==
                      some true).length < (algPrime a) ^ a ↔
                  2 ^ b * ((allFieldPoints (algPrime b) b).filter fun r =>
                    (runAlgMachineSteps sumcheckVerifierMachine (mleExtFixed A)
                      (30 * (x.length + b + 2) ^ 1)
                      (initAlgState x [] (encodeSumcheckWork (h ▸ Q) r))).halted ==
                      some true).length < (algPrime b) ^ b := by
                intro a b h Q
                cases h
                simp only [canonicalAlgTranscriptWork_one]
              have hfilt_x : ∀ {y z : Word}, y = z → ∀ (Q : SumcheckProver (algPrime n) n),
                  ((allFieldPoints (algPrime n) n).filter fun r =>
                    (runAlgMachineSteps sumcheckVerifierMachine (mleExtFixed A)
                      (30 * (y.length + n + 2) ^ 1)
                      (initAlgState y [] (encodeSumcheckWork Q r))).halted == some true).length =
                  ((allFieldPoints (algPrime n) n).filter fun r =>
                    (runAlgMachineSteps sumcheckVerifierMachine (mleExtFixed A)
                      (30 * (z.length + n + 2) ^ 1)
                      (initAlgState z [] (encodeSumcheckWork Q r))).halted == some true).length := by
                intro y z hy Q; subst hy; rfl
              rw [hcast_cnt hdim_eq P, hfilt_x hx_eq (hdim_eq ▸ P)]
              exact hsnd
    exact hspec_at (clockedDim sumcheckDimProg 3 1 x) (hdimProg x)
  refine ⟨fun n r => ?_, fun n c P hne => ?_, hAlg, hAlg⟩
  · dsimp only
    rw [canonicalAlgTranscriptWork_one]
    exact hbase.1 n r
  · dsimp only
    have hstep := hbase.2.1 n c P hne
    dsimp only at hstep
    simp_rw [canonicalAlgTranscriptWork_one]
    exact hstep

end AlgebrizationIPRepair

end PNP.ClockedGameInductionAndAlgebrizationIPRepairCore
