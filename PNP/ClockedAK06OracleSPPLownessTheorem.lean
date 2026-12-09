/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ClockedAK06GapPAndSPPLownessRepair
import PNP.Hema87StrongExpHierCore

/-!
# Clocked Adaptive Oracle `GapP` Machines and `SPP` Self-Lowness (Arvind–Kurur 2006)

This module completes the clocked soundness reconstruction for Vikraman Arvind and Piyush P. Kurur,
*Graph isomorphism is in SPP* (*Information and Computation* **204**(5):835–852, May 2006,
`doi:10.1016/j.ic.2006.02.002`) and Stephen A. Fenner, Lance J. Fortnow, and Stuart A. Kurtz,
*Gap-definable counting classes* (*J. Comput. System Sci.* **48**(1):116–148, 1994,
`doi:10.1016/s0022-0000(05)80024-8`), over strictly `Type 0`, `Countable` clocked carriers.

## Main Results

1. **Countable Adaptive Oracle `GapP` / `#P` Machines (`Section 1`):**
   - `ClockedOracleGapPMachine` and `ClockedOracleSharpPMachine`: strictly `Type 0` countable
     machines over concrete `PNP.Hema87.OracleProg` programs with explicit uniform polynomial step
     bounds `stepC * (|x| + 1) ^ stepD` across all oracles `O : Word → Bool`.
   - Relativized clocked classes `InClockedGapP_Oracle`, `InClockedSPP_Oracle`,
     `InClockedModkP_Oracle`, `InClockedParityP_Oracle`, `InClockedCEqP_Oracle`,
     `InClockedPP_Oracle`, plus polynomial-time Turing reducibility `ClockedPolyTuringRed`
     and countable anti-collapse (`clocked_oracle_gapp_anti_collapse`).
2. **`CorePolyTimeFn` Compilation of `OracleProg` Primitives (`Section 2`):**
   - Compiles shortlex comparison (`wordLt`), trailing-zero stripping, LSB-first binary increment,
     decrement, upper midpoint, and exponential length check (`lenLeExp`) into `CorePolyTimeFn`
     with exact semantic equivalence lemmas.
3. **Tape-Driven `SPP` Oracle-Selector Simulator (`Section 3`):**
   - Compiles any `(M : ClockedOracleGapPMachine, W_O : ClockedGapPMachine)` pair where `W_O` is
     an `InClockedSPP` witness for oracle `O` into a non-relativized `ClockedGapPMachine`
     (`compileClockedOracleGap M W_O`) whose exact gap equals `M.gap O x` on every word `x`
     (`compileClockedOracleGap_gap`), using an exact factored `b`-vs-payload signed cancellation
     identity that handles arbitrary overlap between `W_O.acc` and `W_O.rej`.
4. **Re-Anchored `SPP` Lowness and `P^{SPP} ⊆ SPP` Theorems (`Section 4`):**
   - Proves `GapP^{SPP} ⊆ GapP`, `SPP^{SPP} ⊆ SPP`, `Mod_k P^{SPP} ⊆ Mod_k P` (for every
     `k ≥ 2`), `⊕P^{SPP} ⊆ ⊕P`, `C=P^{SPP} ⊆ C=P`, `PP^{SPP} ⊆ PP`,
     `clocked_spp_closed_under_polyTuringRed`, `clocked_ak06_SPP_low_for_SPP_ParityP_CEqP_PP`,
     and the specialized corollary for `GraphIsomorphismWord`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.ClockedAK06OracleSPPLownessTheorem

open scoped BigOperators
open PNP.ClockedAK06GapPAndSPPLownessRepair
open PNP.Hema87 (OracleProg ProgResult runProg runRepeat wordToBool natToBits bitsToNat
  lexLt wordLt encodeProg encodeProg_injective
  runProg_steps_pos runProg_val_length_le runProg_query_length_le runProg_queryCount_le)
open PNP.HeytingRefutationLattice
  (Word pairWord unpairWord fstWord sndWord isPairWord pairWord_length unpairWord_pairWord
    fstWord_pairWord sndWord_pairWord fstWord_length_le sndWord_length_le isPairWord_pairWord
    isPairWord_iff)
open PNP.HeytingFPBinaryBridge
  (CorePolyTimeFn CorePolyWitness core_id core_const core_consBit core_headBit core_tailW
    core_isNil core_fst core_snd core_comp core_consBit_of core_tailW_of core_isNil_of
    core_fst_of core_snd_of core_pair core_append core_eq core_ite core_iteBool)
open PNP.ImpagliazzoFiveWorldsCore
  (takeUnary takeUnary_eq dropUnary dropUnary_eq unaryLe unaryLe_eq revWord revWord_eq
    core_revWord core_takeUnary core_dropUnary core_unaryLe core_boundedIndexFold
    core_unaryId core_zeroRep core_log2)
open PNP.BogdanovTrevisanAMDerandCore
  (btUnaryMul btUnaryMul_len btUnaryMul_allTrue core_btUnaryMul
    core_andBit core_orBit core_notBit core_eqBit core_polyUnary)

/-! ## Section 1: Countable Clocked Adaptive Oracle `GapP` / `#P` Carriers -/

section ClockedOracleCarriers

/-- Countability of `PNP.Hema87.OracleProg` witnessed by `encodeProg_injective`. -/
instance : Countable OracleProg :=
  Function.Injective.countable encodeProg_injective

/-- Strictly `Type 0` clocked adaptive oracle `GapP` machine over `PNP.Hema87.OracleProg`,
with explicit witness bit-length `witC * (|x| + 1) ^ witD` and uniform polynomial step bound
`stepC * (|x| + 1) ^ stepD` across every oracle `O : Word → Bool`. -/
structure ClockedOracleGapPMachine : Type where
  -- Leading polynomial coefficient on witness bit-length.
  witC : ℕ
  -- Polynomial degree on witness bit-length.
  witD : ℕ
  -- Concrete adaptive oracle program deciding accepting leaves on `pairWord x w`.
  accProg : OracleProg
  -- Concrete adaptive oracle program deciding rejecting leaves on `pairWord x w`.
  rejProg : OracleProg
  -- Leading polynomial coefficient on uniform step bound.
  stepC : ℕ
  -- Polynomial degree on uniform step bound.
  stepD : ℕ
  -- Uniform polynomial step bound valid for every oracle `O`, input `x`, and witness `w`
  -- of length `witC * (|x| + 1) ^ witD`.
  stepBound : ∀ (O : Word → Bool) (x w : Word),
    w.length = witC * (x.length + 1) ^ witD →
    (runProg O accProg (pairWord x w)).steps ≤ stepC * (x.length + 1) ^ stepD ∧
    (runProg O rejProg (pairWord x w)).steps ≤ stepC * (x.length + 1) ^ stepD

/-- `ClockedOracleGapPMachine` is countable because its fields are `ℕ` and `OracleProg`. -/
instance : Countable ClockedOracleGapPMachine := by
  let f : ClockedOracleGapPMachine → ℕ × ℕ × OracleProg × OracleProg × ℕ × ℕ :=
    fun M => (M.witC, M.witD, M.accProg, M.rejProg, M.stepC, M.stepD)
  have hf : Function.Injective f := by
    rintro ⟨c1, d1, a1, r1, sc1, sd1, _⟩ ⟨c2, d2, a2, r2, sc2, sd2, _⟩ h
    simp only [f, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl
  exact Function.Injective.countable hf

/-- Witness bit-length `witC * (|x| + 1) ^ witD` of a `ClockedOracleGapPMachine`. -/
def ClockedOracleGapPMachine.witLen (M : ClockedOracleGapPMachine) (x : Word) : ℕ :=
  M.witC * (x.length + 1) ^ M.witD

/-- Uniform step bound `stepC * (|x| + 1) ^ stepD` of a `ClockedOracleGapPMachine`. -/
def ClockedOracleGapPMachine.stepLim (M : ClockedOracleGapPMachine) (x : Word) : ℕ :=
  M.stepC * (x.length + 1) ^ M.stepD

/-- Accepting-leaf predicate of `M` relative to oracle `O`. -/
def ClockedOracleGapPMachine.acc (M : ClockedOracleGapPMachine) (O : Word → Bool)
    (x w : Word) : Bool :=
  wordToBool (runProg O M.accProg (pairWord x w)).val

/-- Rejecting-leaf predicate of `M` relative to oracle `O`. -/
def ClockedOracleGapPMachine.rej (M : ClockedOracleGapPMachine) (O : Word → Bool)
    (x w : Word) : Bool :=
  wordToBool (runProg O M.rejProg (pairWord x w)).val

/-- Exact integer gap `#acc - #rej` of `M` relative to oracle `O` on input `x`. -/
def ClockedOracleGapPMachine.gap (M : ClockedOracleGapPMachine) (O : Word → Bool)
    (x : Word) : ℤ :=
  (((Finset.univ : Finset (Fin (M.witLen x) → Bool)).filter
      (fun w => M.acc O x (List.ofFn w) = true)).card : ℤ) -
  (((Finset.univ : Finset (Fin (M.witLen x) → Bool)).filter
      (fun w => M.rej O x (List.ofFn w) = true)).card : ℤ)

/-- Strictly `Type 0` clocked adaptive oracle `#P` machine over `PNP.Hema87.OracleProg`. -/
structure ClockedOracleSharpPMachine : Type where
  -- Leading polynomial coefficient on witness bit-length.
  witC : ℕ
  -- Polynomial degree on witness bit-length.
  witD : ℕ
  -- Concrete adaptive oracle program deciding accepting witnesses on `pairWord x w`.
  accProg : OracleProg
  -- Leading polynomial coefficient on uniform step bound.
  stepC : ℕ
  -- Polynomial degree on uniform step bound.
  stepD : ℕ
  -- Uniform polynomial step bound across every oracle `O`.
  stepBound : ∀ (O : Word → Bool) (x w : Word),
    w.length = witC * (x.length + 1) ^ witD →
    (runProg O accProg (pairWord x w)).steps ≤ stepC * (x.length + 1) ^ stepD

/-- `ClockedOracleSharpPMachine` is countable. -/
instance : Countable ClockedOracleSharpPMachine := by
  let f : ClockedOracleSharpPMachine → ℕ × ℕ × OracleProg × ℕ × ℕ :=
    fun M => (M.witC, M.witD, M.accProg, M.stepC, M.stepD)
  have hf : Function.Injective f := by
    rintro ⟨c1, d1, a1, sc1, sd1, _⟩ ⟨c2, d2, a2, sc2, sd2, _⟩ h
    simp only [f, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
    rfl
  exact Function.Injective.countable hf

/-- Witness bit-length of a `ClockedOracleSharpPMachine`. -/
def ClockedOracleSharpPMachine.witLen (M : ClockedOracleSharpPMachine) (x : Word) : ℕ :=
  M.witC * (x.length + 1) ^ M.witD

/-- Accepting-witness predicate of a `ClockedOracleSharpPMachine`. -/
def ClockedOracleSharpPMachine.acc (M : ClockedOracleSharpPMachine) (O : Word → Bool)
    (x w : Word) : Bool :=
  wordToBool (runProg O M.accProg (pairWord x w)).val

/-- Exact accepting-witness count of `M` relative to oracle `O` on input `x`. -/
def ClockedOracleSharpPMachine.count (M : ClockedOracleSharpPMachine) (O : Word → Bool)
    (x : Word) : ℕ :=
  ((Finset.univ : Finset (Fin (M.witLen x) → Bool)).filter
    (fun w => M.acc O x (List.ofFn w) = true)).card

/-- Embedding of any `ClockedOracleSharpPMachine` into `ClockedOracleGapPMachine` with
`rejProg := .const []`, preserving exact count as gap. -/
def ClockedOracleSharpPMachine.toOracleGap (M : ClockedOracleSharpPMachine) :
    ClockedOracleGapPMachine where
  witC := M.witC
  witD := M.witD
  accProg := M.accProg
  rejProg := .const []
  stepC := M.stepC + 1
  stepD := M.stepD
  stepBound := fun O x w hw => by
    have hpow : 1 ≤ (x.length + 1) ^ M.stepD := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hacc := M.stepBound O x w hw
    refine ⟨?_, ?_⟩
    · calc (runProg O M.accProg (pairWord x w)).steps
          ≤ M.stepC * (x.length + 1) ^ M.stepD := hacc
        _ ≤ (M.stepC + 1) * (x.length + 1) ^ M.stepD := Nat.mul_le_mul_right _ (Nat.le_succ _)
    · simp only [runProg, List.length_nil, zero_add]
      rw [Nat.add_mul, one_mul]; omega

/-- The embedded `M.toOracleGap` has exact gap equal to `(M.count O x : ℤ)`. -/
theorem ClockedOracleSharpPMachine.toOracleGap_gap (M : ClockedOracleSharpPMachine)
    (O : Word → Bool) (x : Word) :
    M.toOracleGap.gap O x = (M.count O x : ℤ) := by
  unfold ClockedOracleGapPMachine.gap ClockedOracleSharpPMachine.count
  have hrejEmpty : (Finset.univ.filter fun w : Fin (M.toOracleGap.witLen x) → Bool =>
      M.toOracleGap.rej O x (List.ofFn w) = true) = ∅ := by
    ext w; simp [ClockedOracleSharpPMachine.toOracleGap, ClockedOracleGapPMachine.rej, runProg, wordToBool]
  rw [hrejEmpty, Finset.card_empty, Nat.cast_zero, sub_zero]
  rfl

/-- Relativized clocked `GapP^O`. -/
def InClockedGapP_Oracle (O : Word → Bool) (f : Word → ℤ) : Prop :=
  ∃ M : ClockedOracleGapPMachine, ∀ x : Word, M.gap O x = f x

/-- Relativized clocked `SPP^O`. -/
def InClockedSPP_Oracle (O : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ M : ClockedOracleGapPMachine, ∀ x : Word, M.gap O x = if L x = true then 1 else 0

/-- Relativized clocked `Mod_k P^O`. -/
def InClockedModkP_Oracle (k : ℕ) (O : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ M : ClockedOracleSharpPMachine, ∀ x : Word,
    (if L x = true then M.count O x % k ≠ 0 else M.count O x % k = 0)

/-- Relativized clocked `⊕P^O = Mod_2 P^O`. -/
def InClockedParityP_Oracle (O : Word → Bool) (L : Word → Bool) : Prop :=
  InClockedModkP_Oracle 2 O L

/-- Relativized clocked `C=P^O`. -/
def InClockedCEqP_Oracle (O : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ M : ClockedOracleGapPMachine, ∀ x : Word, M.gap O x = 0 ↔ L x = true

/-- Relativized clocked `PP^O`. -/
def InClockedPP_Oracle (O : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ M : ClockedOracleGapPMachine, ∀ x : Word, 0 < M.gap O x ↔ L x = true

/-- Clocked polynomial-time adaptive Turing reduction `L ≤_T^P O` via a uniform polynomial-step
`PNP.Hema87.OracleProg`. -/
def ClockedPolyTuringRed (L O : Word → Bool) : Prop :=
  ∃ (P : OracleProg) (stepC stepD : ℕ),
    (∀ (A : Word → Bool) (x : Word), (runProg A P x).steps ≤ stepC * (x.length + 1) ^ stepD) ∧
    (∀ x : Word, wordToBool (runProg O P x).val = L x)

/-- Every deterministic polynomial-time Turing reduction `L ≤_T^P O` places `L` in
`InClockedSPP_Oracle O` (using witness length `0` and rejecting program `.const []`). -/
theorem clocked_polyTuringRed_to_spp_oracle {L O : Word → Bool}
    (hred : ClockedPolyTuringRed L O) : InClockedSPP_Oracle O L := by
  rcases hred with ⟨P, stepC, stepD, hstep, hdec⟩
  let M : ClockedOracleGapPMachine :=
    { witC := 0
      witD := 0
      accProg := .comp P (.fst .id)
      rejProg := .const []
      stepC := stepC + 4
      stepD := max stepD 1
      stepBound := fun A x w hw => by
        have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by simpa using hw)
        subst hw0
        have hp := hstep A x
        have hpow1 : (x.length + 1) ^ stepD ≤ (x.length + 1) ^ max stepD 1 :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
        have hpow2 : x.length + 1 ≤ (x.length + 1) ^ max stepD 1 := by
          simpa using Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right stepD 1)
        have h1 : 1 ≤ (x.length + 1) ^ max stepD 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hfst : (runProg A (.fst .id) (pairWord x [])).val = x ∧
            (runProg A (.fst .id) (pairWord x [])).steps = 2 * x.length + 3 := by
          simp only [runProg]
          have hunp : PNP.OracleComplexityClasses.unpairWord (pairWord x []) = some (x, []) := by
            have h1 : pairWord x [] = PNP.OracleComplexityClasses.pairWord x [] := rfl
            rw [h1, PNP.OracleComplexityClasses.unpairWord_pairWord]
          rw [hunp]; simp [pairWord_length]; omega
        refine ⟨?_, ?_⟩
        · change (runProg A (.fst .id) (pairWord x [])).steps +
              (runProg A P (runProg A (.fst .id) (pairWord x [])).val).steps + 1 ≤ _
          rw [hfst.1, hfst.2]
          have hmul : stepC * (x.length + 1) ^ stepD ≤ stepC * (x.length + 1) ^ max stepD 1 :=
            Nat.mul_le_mul_left stepC hpow1
          have hadd : (stepC + 4) * (x.length + 1) ^ max stepD 1 =
              stepC * (x.length + 1) ^ max stepD 1 + 4 * (x.length + 1) ^ max stepD 1 := by ring
          omega
        · simp only [runProg, List.length_nil, zero_add]
          have hadd : (stepC + 4) * (x.length + 1) ^ max stepD 1 =
              stepC * (x.length + 1) ^ max stepD 1 + 4 * (x.length + 1) ^ max stepD 1 := by ring
          omega }
  refine ⟨M, fun x => ?_⟩
  unfold ClockedOracleGapPMachine.gap
  have hL0 : M.witLen x = 0 := by simp [ClockedOracleGapPMachine.witLen, M]
  have hacc : ∀ w : Fin (M.witLen x) → Bool, M.acc O x (List.ofFn w) = L x := fun w => by
    have hnil : List.ofFn w = [] := List.eq_nil_of_length_eq_zero (by simp [hL0])
    rw [hnil]
    unfold ClockedOracleGapPMachine.acc
    simp only [M, runProg]
    have hunp : PNP.OracleComplexityClasses.unpairWord (pairWord x []) = some (x, []) := by
      have h1 : pairWord x [] = PNP.OracleComplexityClasses.pairWord x [] := rfl
      rw [h1, PNP.OracleComplexityClasses.unpairWord_pairWord]
    rw [hunp]; exact hdec x
  have hrej : ∀ w : Fin (M.witLen x) → Bool, M.rej O x (List.ofFn w) = false := fun _ => rfl
  simp_rw [hacc, hrej]
  have hcard1 : (Finset.univ : Finset (Fin (M.witLen x) → Bool)).card = 1 := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hL0, pow_zero]
  cases L x <;> simp [hcard1]

/-- **Countable Relativized Anti-Collapse (`clocked_oracle_gapp_anti_collapse`):**
For every oracle `O : Word → Bool`, there exists a language `L` simultaneously outside
`InClockedPP_Oracle O`, `InClockedSPP_Oracle O`, `InClockedCEqP_Oracle O`, and
`InClockedParityP_Oracle O`. -/
theorem clocked_oracle_gapp_anti_collapse (O : Word → Bool) :
    ∃ L : Word → Bool,
      ¬ InClockedPP_Oracle O L ∧ ¬ InClockedSPP_Oracle O L ∧
      ¬ InClockedCEqP_Oracle O L ∧ ¬ InClockedParityP_Oracle O L := by
  have _ : Nonempty ClockedOracleGapPMachine :=
    ⟨{ witC := 0, witD := 0, accProg := .const [], rejProg := .const [], stepC := 1, stepD := 0,
       stepBound := fun _ _ _ _ => by simp [runProg] }⟩
  have _ : Nonempty ClockedOracleSharpPMachine :=
    ⟨{ witC := 0, witD := 0, accProg := .const [], stepC := 1, stepD := 0,
       stepBound := fun _ _ _ _ => by simp [runProg] }⟩
  obtain ⟨eG, heG⟩ := exists_surjective_nat ClockedOracleGapPMachine
  obtain ⟨eS, heS⟩ := exists_surjective_nat ClockedOracleSharpPMachine
  let L : Word → Bool := fun x =>
    if x.length % 3 = 0 then !(decide (0 < (eG (x.length / 3)).gap O x))
    else if x.length % 3 = 1 then !(decide ((eG (x.length / 3)).gap O x = 0))
    else !(decide ((eS (x.length / 3)).count O x % 2 ≠ 0))
  have hnotPP : ¬ InClockedPP_Oracle O L := by
    rintro ⟨M, hM⟩; obtain ⟨n, rfl⟩ := heG M
    let x := List.replicate (3 * n) true
    have hspec := hM x
    have hLx : L x = !(decide (0 < (eG n).gap O x)) := by
      simp [L, x, show (3 * n) % 3 = 0 by omega, show (3 * n) / 3 = n by omega]
    rw [hLx] at hspec; by_cases hp : 0 < (eG n).gap O x <;> simp [hp] at hspec
  refine ⟨L, hnotPP, ?_, ?_, ?_⟩
  · rintro ⟨M, hM⟩
    apply hnotPP
    refine ⟨M, fun x => ?_⟩
    rw [hM x]; cases L x <;> simp
  · rintro ⟨M, hM⟩; obtain ⟨n, rfl⟩ := heG M
    let x := List.replicate (3 * n + 1) true
    have hspec := hM x
    have hLx : L x = !(decide ((eG n).gap O x = 0)) := by
      simp [L, x, show (3 * n + 1) % 3 = 1 by omega, show (3 * n + 1) / 3 = n by omega]
    rw [hLx] at hspec; by_cases hp : (eG n).gap O x = 0 <;> simp [hp] at hspec
  · rintro ⟨M, hM⟩; obtain ⟨n, rfl⟩ := heS M
    let x := List.replicate (3 * n + 2) true
    have hspec := hM x
    have hLx : L x = !(decide ((eS n).count O x % 2 ≠ 0)) := by
      simp [L, x, show (3 * n + 2) / 3 = n by omega]
    rw [hLx] at hspec; by_cases hp : (eS n).count O x % 2 ≠ 0 <;> simp [hp] at hspec

end ClockedOracleCarriers

/-! ## Section 2: `CorePolyTimeFn` Compilation of `OracleProg` Word Primitives -/

section OracleProgWordPrimitives

private theorem parseUnary_eq_oracleParseUnary (w : Word) :
    PNP.SATCertificate.parseUnary w = PNP.OracleCircuit.parseUnary w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · rfl
    · simp only [PNP.SATCertificate.parseUnary, PNP.OracleCircuit.parseUnary, ih]

/-- `HeytingRefutationLattice.unpairWord` equals `OracleComplexityClasses.unpairWord` identically. -/
theorem unpairWord_eq_oracleUnpairWord (w : Word) :
    unpairWord w = PNP.OracleComplexityClasses.unpairWord w := by
  unfold unpairWord PNP.OracleComplexityClasses.unpairWord
  rw [parseUnary_eq_oracleParseUnary]
  cases PNP.OracleCircuit.parseUnary w <;> rfl

/-- `isPairWord w` equals `(PNP.OracleComplexityClasses.unpairWord w).isSome`. -/
theorem isPairWord_eq_oracleIsPair (w : Word) :
    isPairWord w = (PNP.OracleComplexityClasses.unpairWord w).isSome := by
  rw [← unpairWord_eq_oracleUnpairWord]
  apply Bool.eq_iff_iff.mpr
  rw [isPairWord_iff]
  cases unpairWord w with
  | none => simp
  | some ab => rcases ab with ⟨x, y⟩; simp

/-- `fstWord w` equals `match OracleComplexityClasses.unpairWord w with | some (a, _) => a | none => []`. -/
theorem fstWord_eq_oracleFst (w : Word) :
    fstWord w = match PNP.OracleComplexityClasses.unpairWord w with | some (a, _) => a | none => [] := by
  rw [← unpairWord_eq_oracleUnpairWord]
  unfold fstWord; cases unpairWord w <;> rfl

/-- `sndWord w` equals `match OracleComplexityClasses.unpairWord w with | some (_, b) => b | none => []`. -/
theorem sndWord_eq_oracleSnd (w : Word) :
    sndWord w = match PNP.OracleComplexityClasses.unpairWord w with | some (_, b) => b | none => [] := by
  rw [← unpairWord_eq_oracleUnpairWord]
  unfold sndWord; cases unpairWord w <;> rfl

/-- `CorePolyTimeFn` closure for `isPairWord`. -/
theorem core_isPairWord {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun z => [isPairWord (f z)]) :=
  core_eq (core_pair (core_fst_of hf) (core_snd_of hf)) hf

/-- `CorePolyTimeFn` closure for `wordToBool`. -/
theorem core_wordToBool {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun z => [wordToBool (f z)]) :=
  (core_headD_false hf).of_eq fun z => by
    cases f z with | nil => rfl | cons b _ => cases b <;> rfl

/-- Bounded-fold implementation of `lexLt u v` (`[false, false]` = undecided, `[true, true]` = true,
`[false, true]` = false). -/
def lexLtStepW (u v kW st : Word) : Word :=
  if st == [false, false] then
    let du := dropUnary kW u
    let dv := dropUnary kW v
    if du.isEmpty then
      if dv.isEmpty then [false, true] else [true, true]
    else if dv.isEmpty then [false, true]
    else if du.headD false == dv.headD false then [false, false]
    else if dv.headD false then [true, true] else [false, true]
  else st

/-- Word-level strict lexicographic comparison `lexLtW u v`. -/
def lexLtW (u v : Word) : Bool :=
  (((List.range (true :: u).length).foldl
      (fun st k => lexLtStepW u v (List.replicate k true) st) [false, false]) == [true, true])

/-- Exact equivalence `lexLtW u v = lexLt u v`. -/
theorem lexLtW_eq (u v : Word) : lexLtW u v = lexLt u v := by
  unfold lexLtW
  have hmain : ∀ (u v : Word),
      (List.range (u.length + 1)).foldl
        (fun st k => lexLtStepW u v (List.replicate k true) st) [false, false] =
      if lexLt u v then [true, true] else [false, true] := by
    intro u
    induction u with
    | nil =>
      intro v
      simp only [List.length_nil, zero_add, List.range_one, List.foldl_cons, List.foldl_nil,
        lexLtStepW, dropUnary_eq, List.length_replicate, List.drop_zero, List.isEmpty_nil,
        beq_self_eq_true, ↓reduceIte]
      cases v <;> rfl
    | cons a as ih =>
      intro v
      rw [List.length_cons, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
      cases v with
      | nil =>
        have hstep0 : lexLtStepW (a :: as) [] (List.replicate 0 true) [false, false] = [false, true] := by
          simp [lexLtStepW, dropUnary_eq]
        rw [hstep0]
        have hfix : ∀ ks : List ℕ,
            ks.foldl (fun st k => lexLtStepW (a :: as) [] (List.replicate (k + 1) true) st) [false, true] =
              [false, true] := by
          intro ks; induction ks with | nil => rfl | cons _ _ ihk => simpa [lexLtStepW] using ihk
        rw [hfix]; rfl
      | cons b bs =>
        by_cases hab : a = b
        · subst hab
          have hstep0 : lexLtStepW (a :: as) (a :: bs) (List.replicate 0 true) [false, false] =
              [false, false] := by simp [lexLtStepW, dropUnary_eq]
          rw [hstep0]
          have hshift : (fun st k => lexLtStepW (a :: as) (a :: bs) (List.replicate (k + 1) true) st) =
              (fun st k => lexLtStepW as bs (List.replicate k true) st) := by
            funext st k; simp [lexLtStepW, dropUnary_eq]
          rw [hshift, ih bs]; simp [lexLt]
        · have hstep0 : lexLtStepW (a :: as) (b :: bs) (List.replicate 0 true) [false, false] =
              if (!a && b) then [true, true] else [false, true] := by
            cases a <;> cases b <;> simp_all [lexLtStepW, dropUnary_eq]
          rw [hstep0]
          have hfix : ∀ (w : Word) (_ : w ≠ [false, false]) (ks : List ℕ),
              ks.foldl (fun st k => lexLtStepW (a :: as) (b :: bs) (List.replicate (k + 1) true) st) w = w := by
            intro w hw ks; induction ks with
            | nil => rfl
            | cons _ _ ihk =>
              have hne : (w == [false, false]) = false := beq_false_of_ne hw
              simp only [List.foldl_cons, lexLtStepW, hne, Bool.false_eq_true, ↓reduceIte]; exact ihk
          have hlex : lexLt (a :: as) (b :: bs) = (!a && b) := by
            cases a <;> cases b <;> simp_all [lexLt]
          rw [hlex]
          cases (!a && b) <;> simp [hfix]
  rw [List.length_cons, hmain u v]
  cases lexLt u v <;> rfl

/-- `CorePolyTimeFn` closure for `lexLtW`. -/
theorem core_lexLtW {fu fv : Word → Word} (hu : CorePolyTimeFn fu) (hv : CorePolyTimeFn fv) :
    CorePolyTimeFn (fun z => [lexLtW (fu z) (fv z)]) := by
  have hu1 := core_comp hu core_fst; have hv1 := core_comp hv core_fst
  have hk1 := core_fst_of core_snd; have hst := core_snd_of core_snd
  have hdu := core_dropUnary hk1 hu1; have hdv := core_dropUnary hk1 hv1
  have hbitEq : CorePolyTimeFn (fun p =>
      [(dropUnary (fstWord (sndWord p)) (fu (fstWord p))).headD false ==
       (dropUnary (fstWord (sndWord p)) (fv (fstWord p))).headD false]) :=
    (core_eq (core_headD_false hdu) (core_headD_false hdv)).of_eq fun _ => by
      cases (dropUnary _ (fu _)).headD false <;> cases (dropUnary _ (fv _)).headD false <;> rfl
  have hstep : CorePolyTimeFn (fun p =>
      lexLtStepW (fu (fstWord p)) (fv (fstWord p)) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    core_iteBool (core_eq hst (core_const [false, false]))
      (core_iteBool (core_isNil_of hdu)
        (core_iteBool (core_isNil_of hdv) (core_const [false, true]) (core_const [true, true]))
        (core_iteBool (core_isNil_of hdv) (core_const [false, true])
          (core_iteBool hbitEq (core_const [false, false])
            (core_iteBool (core_headD_false hdv) (core_const [true, true]) (core_const [false, true])))))
      hst
  have hfold := core_boundedIndexFold (stepFn := fun z kW st => lexLtStepW (fu z) (fv z) kW st)
    (core_consBit_of hu true) (core_const [false, false]) hstep
    (fun _ _ st => st.length = 2) 2 0
    (fun _ => rfl)
    (fun z k st _ hlen => by unfold lexLtStepW; dsimp only; split_ifs <;> simp [hlen])
    (fun _ _ st hlen => by simp [hlen])
  exact core_eq hfold (core_const [true, true])

/-- Word-level shortlex comparison `wordLtW u v`. -/
def wordLtW (u v : Word) : Bool :=
  if lenEqW u v then lexLtW u v else lenLtW u v

/-- Exact equivalence `wordLtW u v = wordLt u v`. -/
theorem wordLtW_eq (u v : Word) : wordLtW u v = wordLt u v := by
  unfold wordLtW wordLt
  rw [lenEqW_eq, lenLtW_eq, lexLtW_eq]
  by_cases h : u.length = v.length <;> simp [h]

/-- `CorePolyTimeFn` closure for `wordLtW`. -/
theorem core_wordLtW {fu fv : Word → Word} (hu : CorePolyTimeFn fu) (hv : CorePolyTimeFn fv) :
    CorePolyTimeFn (fun z => [wordLtW (fu z) (fv z)]) :=
  (core_iteBool (core_lenEq hu hv) (core_lexLtW hu hv) (core_lenLt hu hv)).of_eq fun z => by
    unfold wordLtW; cases lenEqW (fu z) (fv z) <;> rfl

/-- Strips all leading `false` bits via a bounded fold over `v.length` steps. -/
def stripLeadingFalseW (v : Word) : Word :=
  (List.range v.length).foldl (fun st _ => if !st.isEmpty && !st.headD false then st.tail else st) v

/-- Strips all trailing `false` bits via `revWord ∘ stripLeadingFalseW ∘ revWord`. -/
def stripTrailingFalseW (w : Word) : Word :=
  revWord (stripLeadingFalseW (revWord w))

private theorem stripLeadingFalseW_eq (v : Word) :
    stripLeadingFalseW v = v.dropWhile (· == false) := by
  unfold stripLeadingFalseW
  have hgen : ∀ (m : ℕ) (w : Word), w.length ≤ m →
      (List.range m).foldl (fun st _ => if !st.isEmpty && !st.headD false then st.tail else st) w =
        w.dropWhile (· == false) := by
    intro m; induction m with
    | zero => intro w hw; cases w with | nil => rfl | cons _ _ => simp at hw
    | succ m ih =>
      intro w hw
      rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
      cases w with
      | nil =>
        have hnil : ∀ ks : List ℕ,
            ks.foldl (fun st _ => if !st.isEmpty && !st.headD false then st.tail else st) [] = [] := by
          intro ks; induction ks with | nil => rfl | cons _ _ ihk => simpa using ihk
        simpa using hnil (List.range m)
      | cons b bs =>
        cases b
        · simp only [List.isEmpty_cons, Bool.not_false, List.headD_cons, Bool.and_self,
            ↓reduceIte, List.tail_cons, List.dropWhile_cons, beq_self_eq_true]
          exact ih bs (by simp at hw; omega)
        · have hfix : ∀ ks : List ℕ,
              ks.foldl (fun st _ => if !st.isEmpty && !st.headD false then st.tail else st) (true :: bs) =
                true :: bs := by
            intro ks; induction ks with | nil => rfl | cons _ _ ihk => simpa using ihk
          simpa using hfix (List.range m)
  exact hgen v.length v (le_refl _)

/-- Stripping trailing `false` bits produces the exact canonical `natToBits (bitsToNat w)`. -/
theorem stripTrailingFalseW_eq_natToBits (w : Word) :
    stripTrailingFalseW w = natToBits (bitsToNat w) := by
  have hallF_zero : ∀ l : Word, allFalse l = true → bitsToNat l = 0 := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons c cs ihc =>
      intro hall
      have hcf : c = false := (allFalse_eq_true_iff _).mp hall c List.mem_cons_self
      have hcs : allFalse cs = true :=
        (allFalse_eq_true_iff _).mpr fun x hx => (allFalse_eq_true_iff _).mp hall x (List.mem_cons_of_mem c hx)
      subst hcf; simp [bitsToNat, ihc hcs]
  have hzero_allF : ∀ l : Word, bitsToNat l = 0 → ∀ x ∈ l, x = false := by
    intro l; induction l with
    | nil => intro _ _ h; cases h
    | cons c cs ihc =>
      intro h x hx; cases c
      · rcases List.mem_cons.mp hx with rfl | hm
        · rfl
        · exact ihc (by simp [bitsToNat] at h; omega) x hm
      · simp [bitsToNat] at h
  have hrev : ∀ u : Word, stripTrailingFalseW u =
      (u.reverse.dropWhile (· == false)).reverse := fun u => by
    simp [stripTrailingFalseW, revWord_eq, stripLeadingFalseW_eq]
  rw [hrev]
  induction w with
  | nil => simp [bitsToNat, natToBits]
  | cons b bs ih =>
    simp only [List.reverse_cons]
    by_cases hall : allFalse bs = true
    · have hbs0 : bitsToNat bs = 0 := hallF_zero bs hall
      have hdrop2 : (bs.reverse ++ [b]).dropWhile (· == false) = if b then [true] else [] := by
        have hstep : ∀ l : Word, (∀ x ∈ l, x = false) →
            (l ++ [b]).dropWhile (· == false) = if b then [true] else [] := by
          intro l hl; induction l with
          | nil => cases b <;> rfl
          | cons c cs ihc =>
            have hcf : c = false := hl c List.mem_cons_self
            subst hcf; simpa using ihc (fun x hx => hl x (List.mem_cons_of_mem false hx))
        exact hstep bs.reverse fun x hx => (allFalse_eq_true_iff _).mp hall x (List.mem_reverse.mp hx)
      rw [hdrop2]; cases b <;> simp [bitsToNat, hbs0, natToBits]
    · have hex : ∃ x ∈ bs.reverse, (x == false) = false := by
        by_contra h; push Not at h
        apply hall; rw [allFalse_eq_true_iff]
        intro x hx; have := h x (List.mem_reverse.mpr hx); cases x <;> simp_all
      have hdrop : (bs.reverse ++ [b]).dropWhile (· == false) =
          bs.reverse.dropWhile (· == false) ++ [b] := by
        have haux : ∀ l : Word, (∃ x ∈ l, (x == false) = false) →
            (l ++ [b]).dropWhile (· == false) = l.dropWhile (· == false) ++ [b] := by
          intro l; induction l with
          | nil => rintro ⟨_, h, _⟩; cases h
          | cons c cs ihc =>
            intro ⟨x, hx, hxf⟩
            cases c
            · rcases List.mem_cons.mp hx with rfl | hmem
              · simp at hxf
              · simpa using ihc ⟨x, hmem, hxf⟩
            · simp
        exact haux bs.reverse hex
      rw [hdrop, List.reverse_append, List.reverse_singleton, List.singleton_append, ih]
      have hpos : 0 < bitsToNat bs := by
        by_contra h0; apply hall; rw [allFalse_eq_true_iff]; exact hzero_allF bs (by omega)
      have hval : bitsToNat (b :: bs) = (if b then 1 else 0) + 2 * bitsToNat bs := rfl
      have hgt : 0 < bitsToNat (b :: bs) := by rw [hval]; omega
      conv_rhs => rw [show bitsToNat (b :: bs) = (bitsToNat (b :: bs) - 1) + 1 by omega, natToBits]
      have hmod : ((bitsToNat (b :: bs) - 1 + 1) % 2 == 1) = b := by
        rw [Nat.sub_add_cancel hgt, hval]; cases b <;> simp
      have hdiv : (bitsToNat (b :: bs) - 1 + 1) / 2 = bitsToNat bs := by
        rw [Nat.sub_add_cancel hgt, hval]
        cases b
        · simp
        · simp; omega
      rw [hmod, hdiv]

/-- `CorePolyTimeFn` closure for `stripTrailingFalseW`. -/
theorem core_stripTrailingFalseW {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun z => stripTrailingFalseW (f z)) := by
  have hrev := core_revWord hf
  rcases hrev with ⟨wr⟩; have hrev' : CorePolyTimeFn (fun z => revWord (f z)) := ⟨wr⟩
  have hst := core_snd_of core_snd
  have hstrip : CorePolyTimeFn (fun z => stripLeadingFalseW (revWord (f z))) :=
    core_boundedIndexFold
      (stepFn := fun _ _ st => if !st.isEmpty && !st.headD false then st.tail else st)
      hrev' hrev'
      (core_iteBool (core_andBit (core_notBit (core_isNil_of hst)) (core_notBit (core_headD_false hst)))
        (core_tailW_of hst) hst)
      (fun z _ st => st.length ≤ (revWord (f z)).length)
      wr.coeff wr.deg
      (fun _ => le_refl _)
      (fun _ _ st _ hlen => by
        split_ifs
        · cases st with | nil => exact hlen | cons _ tl => simp at hlen ⊢; omega
        · exact hlen)
      (fun z _ st hlen => hlen.trans (wr.toPolyWitness.len_le z))
  exact core_revWord hstrip

/-- Single-bit LSB-first ripple-carry addition step `(carry :: revOut)` for `u + v + initCarry`. -/
def addRippleStepW (u v kW st : Word) : Word :=
  let a := (dropUnary kW u).headD false
  let b := (dropUnary kW v).headD false
  let c := st.headD false
  let s := xor (xor a b) c
  let c' := (a && b) || (c && (a || b))
  c' :: s :: st.tail

private theorem bitsToNat_append_gen (p q : Word) :
    bitsToNat (p ++ q) = bitsToNat p + 2 ^ p.length * bitsToNat q := by
  induction p with
  | nil => simp [bitsToNat]
  | cons x xs ih => cases x <;> simp [bitsToNat, ih, Nat.pow_succ] <;> ring

private theorem bitsToNat_append_bit (p : Word) (bit : Bool) :
    bitsToNat (p ++ [bit]) = bitsToNat p + (if bit then 1 else 0) * 2 ^ p.length := by
  rw [bitsToNat_append_gen]; cases bit <;> simp [bitsToNat]

private theorem bitsToNat_take_succ (u : Word) (m : ℕ) :
    bitsToNat (u.take (m + 1)) =
      bitsToNat (u.take m) + (if (u.drop m).headD false then 1 else 0) * 2 ^ m := by
  by_cases hm : m < u.length
  · rw [List.take_succ_eq_append_getElem hm, List.drop_eq_getElem_cons hm, List.headD_cons,
      bitsToNat_append_bit, List.length_take, Nat.min_eq_left (Nat.le_of_lt hm)]
  · have hge : u.length ≤ m := Nat.le_of_not_lt hm
    rw [List.drop_eq_nil_of_le hge, List.take_of_length_le hge, List.take_of_length_le (by omega)]
    simp

private theorem addRipple_spec (u v : Word) (c0 : Bool) (m : ℕ) :
    let res := (List.range m).foldl
      (fun st k => addRippleStepW u v (List.replicate k true) st) [c0]
    res.length = m + 1 ∧
    bitsToNat (res.tail.reverse ++ if res.headD false then [true] else []) =
      bitsToNat (u.take m) + bitsToNat (v.take m) + (if c0 then 1 else 0) := by
  induction m with
  | zero => cases c0 <;> simp [bitsToNat]
  | succ m ih =>
    dsimp only at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set res := (List.range m).foldl (fun st k => addRippleStepW u v (List.replicate k true) st) [c0]
    obtain ⟨hlen, hsum⟩ := ih
    cases hres : res with
    | nil => simp [hres] at hlen
    | cons c revOut =>
      rw [hres] at hlen hsum
      simp only [List.length_cons, List.tail_cons, List.headD_cons] at hlen hsum
      have hrevLen : revOut.length = m := by omega
      simp only [addRippleStepW, List.headD_cons, List.tail_cons, List.length_cons,
        dropUnary_eq, List.length_replicate]
      refine ⟨by omega, ?_⟩
      rw [bitsToNat_take_succ u m, bitsToNat_take_succ v m]
      simp only [List.reverse_cons, List.append_assoc, bitsToNat_append_gen, List.length_reverse, hrevLen] at hsum ⊢
      cases (u.drop m).headD false <;> cases (v.drop m).headD false <;> cases c <;>
        simp [bitsToNat] at hsum ⊢ <;> omega

private theorem core_addRipple {fbud fu fv : Word → Word} (c0 : Bool)
    (hbud : CorePolyTimeFn fbud) (hu : CorePolyTimeFn fu) (hv : CorePolyTimeFn fv) :
    CorePolyTimeFn (fun z =>
      (List.range (fbud z).length).foldl
        (fun st k => addRippleStepW (fu z) (fv z) (List.replicate k true) st) [c0]) := by
  rcases hbud with ⟨wb⟩; have hbud' : CorePolyTimeFn fbud := ⟨wb⟩
  have hu1 := core_comp hu core_fst; have hv1 := core_comp hv core_fst
  have hk1 := core_fst_of core_snd; have hst := core_snd_of core_snd
  have ha := core_headD_false (core_dropUnary hk1 hu1)
  have hb := core_headD_false (core_dropUnary hk1 hv1)
  have hc := core_headD_false hst
  have hxor1 : CorePolyTimeFn (fun p =>
      [xor ((dropUnary (fstWord (sndWord p)) (fu (fstWord p))).headD false)
           ((dropUnary (fstWord (sndWord p)) (fv (fstWord p))).headD false)]) :=
    (core_notBit (core_eq ha hb)).of_eq fun _ => by
      cases (dropUnary _ (fu _)).headD false <;> cases (dropUnary _ (fv _)).headD false <;> rfl
  have hs : CorePolyTimeFn (fun p =>
      [xor (xor ((dropUnary (fstWord (sndWord p)) (fu (fstWord p))).headD false)
                ((dropUnary (fstWord (sndWord p)) (fv (fstWord p))).headD false))
           ((sndWord (sndWord p)).headD false)]) :=
    (core_notBit (core_eq hxor1 hc)).of_eq fun _ => by
      cases (dropUnary _ (fu _)).headD false <;> cases (dropUnary _ (fv _)).headD false <;>
        cases (sndWord (sndWord _)).headD false <;> rfl
  have hc' := core_orBit (core_andBit ha hb) (core_andBit hc (core_orBit ha hb))
  have hcons1 : CorePolyTimeFn (fun p =>
      xor (xor ((dropUnary (fstWord (sndWord p)) (fu (fstWord p))).headD false)
               ((dropUnary (fstWord (sndWord p)) (fv (fstWord p))).headD false))
          ((sndWord (sndWord p)).headD false) :: (sndWord (sndWord p)).tail) :=
    (core_append hs (core_tailW_of hst)).of_eq fun _ => rfl
  have hstep : CorePolyTimeFn (fun p =>
      addRippleStepW (fu (fstWord p)) (fv (fstWord p)) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_append hc' hcons1).of_eq fun _ => rfl
  exact core_boundedIndexFold (stepFn := fun z kW st => addRippleStepW (fu z) (fv z) kW st)
    hbud' (core_const [c0]) hstep
    (fun z k st => st.length ≤ k + 1 ∧ k ≤ (fbud z).length)
    (wb.coeff + 1) wb.deg
    (fun _ => ⟨le_refl 1, Nat.zero_le _⟩)
    (fun z k st hk ⟨hlen, _⟩ => by
      refine ⟨?_, by omega⟩
      unfold addRippleStepW; simp only [List.length_cons]
      cases st with | nil => simp | cons _ _ => simp at hlen ⊢; omega)
    (fun z k st ⟨hlen, hkb⟩ => by
      have hb := wb.toPolyWitness.len_le z
      have h1 : 1 ≤ (z.length + 1) ^ wb.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      rw [Nat.add_mul, one_mul]; omega)

/-- Word-level binary successor `binIncW u` computing `natToBits (bitsToNat u + 1)`. -/
def binIncW (u : Word) : Word :=
  let res := (List.range u.length).foldl
    (fun st k => addRippleStepW u [] (List.replicate k true) st) [true]
  stripTrailingFalseW (revWord res.tail ++ if res.headD false then [true] else [])

/-- Exact equivalence `binIncW u = natToBits (bitsToNat u + 1)`. -/
theorem binIncW_eq (u : Word) : binIncW u = natToBits (bitsToNat u + 1) := by
  unfold binIncW
  rw [stripTrailingFalseW_eq_natToBits, revWord_eq, (addRipple_spec u [] true u.length).2]
  simp [bitsToNat]

/-- `CorePolyTimeFn` closure for `binIncW`. -/
theorem core_binIncW {fu : Word → Word} (hu : CorePolyTimeFn fu) :
    CorePolyTimeFn (fun z => binIncW (fu z)) := by
  have hres := core_addRipple true hu hu (core_const [])
  exact core_stripTrailingFalseW
    (core_append (core_revWord (core_tailW_of hres))
      (core_iteBool (core_headD_false hres) (core_const [true]) (core_const [])))

/-- Word-level binary upper midpoint `binMidUpW u v` computing
`natToBits ((bitsToNat u + bitsToNat v + 1) / 2)`. -/
def binMidUpW (u v : Word) : Word :=
  let res := (List.range (u ++ v).length).foldl
    (fun st k => addRippleStepW u v (List.replicate k true) st) [true]
  stripTrailingFalseW (revWord res.tail ++ if res.headD false then [true] else []).tail

/-- Exact equivalence `binMidUpW u v = natToBits ((bitsToNat u + bitsToNat v + 1) / 2)`. -/
theorem binMidUpW_eq (u v : Word) :
    binMidUpW u v = natToBits ((bitsToNat u + bitsToNat v + 1) / 2) := by
  unfold binMidUpW
  have htail : ∀ w : Word, bitsToNat w.tail = bitsToNat w / 2 := by
    intro w; cases w with
    | nil => rfl
    | cons b bs =>
        cases b
        · simp [bitsToNat]
        · simp [bitsToNat]; omega
  rw [stripTrailingFalseW_eq_natToBits, htail, revWord_eq,
    (addRipple_spec u v true (u ++ v).length).2]
  rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp)]; simp

/-- `CorePolyTimeFn` closure for `binMidUpW`. -/
theorem core_binMidUpW {fu fv : Word → Word} (hu : CorePolyTimeFn fu) (hv : CorePolyTimeFn fv) :
    CorePolyTimeFn (fun z => binMidUpW (fu z) (fv z)) := by
  have hres := core_addRipple true (core_append hu hv) hu hv
  exact core_stripTrailingFalseW
    (core_tailW_of (core_append (core_revWord (core_tailW_of hres))
      (core_iteBool (core_headD_false hres) (core_const [true]) (core_const []))))

/-- Single-bit LSB-first ripple-borrow subtraction step `(borrow :: revOut)` for `u - 1`. -/
def subOneStepW (u kW st : Word) : Word :=
  let a := (dropUnary kW u).headD false
  let br := st.headD false
  let s := xor a br
  let br' := (!a) && br
  br' :: s :: st.tail

/-- Word-level binary predecessor `binDecW u` computing `natToBits (bitsToNat u - 1)`. -/
def binDecW (u : Word) : Word :=
  if allFalse u then []
  else
    let res := (List.range u.length).foldl
      (fun st k => subOneStepW u (List.replicate k true) st) [true]
    stripTrailingFalseW (revWord res.tail)

private theorem subOne_spec (u : Word) (br0 : Bool) (m : ℕ) :
    let res := (List.range m).foldl (fun st k => subOneStepW u (List.replicate k true) st) [br0]
    res.length = m + 1 ∧
    bitsToNat res.tail.reverse + (if br0 then 1 else 0) =
      bitsToNat (u.take m) + (if res.headD false then 2 ^ m else 0) := by
  induction m with
  | zero => cases br0 <;> simp [bitsToNat]
  | succ m ih =>
    dsimp only at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set res := (List.range m).foldl (fun st k => subOneStepW u (List.replicate k true) st) [br0]
    obtain ⟨hlen, hsum⟩ := ih
    cases hres : res with
    | nil => simp [hres] at hlen
    | cons br revOut =>
      rw [hres] at hlen hsum
      simp only [List.length_cons, List.tail_cons, List.headD_cons] at hlen hsum
      have hrevLen : revOut.length = m := by omega
      simp only [subOneStepW, List.headD_cons, List.tail_cons, List.length_cons,
        dropUnary_eq, List.length_replicate]
      refine ⟨by omega, ?_⟩
      rw [bitsToNat_take_succ u m, List.reverse_cons, bitsToNat_append_bit,
        List.length_reverse, hrevLen, Nat.pow_succ]
      cases (u.drop m).headD false <;> cases br <;> simp at hsum ⊢ <;> omega

/-- Exact equivalence `binDecW u = natToBits (bitsToNat u - 1)`. -/
theorem binDecW_eq (u : Word) : binDecW u = natToBits (bitsToNat u - 1) := by
  unfold binDecW
  cases hall : allFalse u
  · simp only [Bool.false_eq_true, ↓reduceIte, stripTrailingFalseW_eq_natToBits, revWord_eq]
    have hpos : 1 ≤ bitsToNat u := by
      by_contra h0
      have hff : allFalse u = true := by
        rw [allFalse_eq_true_iff]
        have haux : ∀ l : Word, bitsToNat l = 0 → ∀ x ∈ l, x = false := by
          intro l; induction l with
          | nil => intro _ _ h; cases h
          | cons c cs ihc =>
            intro h x hx; cases c
            · rcases List.mem_cons.mp hx with rfl | hm
              · rfl
              · exact ihc (by simp [bitsToNat] at h; omega) x hm
            · simp [bitsToNat] at h
        exact haux u (by omega)
      rw [hall] at hff; cases hff
    set res := (List.range u.length).foldl (fun st k => subOneStepW u (List.replicate k true) st) [true]
    obtain ⟨hlen, hsum⟩ := subOne_spec u true u.length
    change res.length = u.length + 1 at hlen
    change bitsToNat res.tail.reverse + (if true then 1 else 0) =
      bitsToNat (u.take u.length) + (if res.headD false then 2 ^ u.length else 0) at hsum
    rw [List.take_of_length_le (le_refl _)] at hsum
    have htl : res.tail.reverse.length = u.length := by
      rw [List.length_reverse]; cases h : res with
      | nil => simp [h] at hlen
      | cons _ _ => simp [h] at hlen ⊢; omega
    have hlt : bitsToNat res.tail.reverse < 2 ^ u.length := by
      simpa [htl] using PNP.Hema87.bitsToNat_lt_two_pow res.tail.reverse
    have hbrF : res.headD false = false := by
      cases hbr : res.headD false
      · rfl
      · rw [hbr] at hsum; simp at hsum; omega
    rw [hbrF] at hsum; simp at hsum
    change natToBits (bitsToNat res.tail.reverse) = natToBits (bitsToNat u - 1)
    congr 1; omega
  · have h0 : bitsToNat u = 0 := by
      induction u with
      | nil => rfl
      | cons c cs ihc =>
        have hcf : c = false := (allFalse_eq_true_iff _).mp hall c List.mem_cons_self
        have hcs : allFalse cs = true :=
          (allFalse_eq_true_iff _).mpr fun x hx => (allFalse_eq_true_iff _).mp hall x (List.mem_cons_of_mem c hx)
        subst hcf; simp [bitsToNat, ihc hcs]
    simp [h0, natToBits]

/-- `CorePolyTimeFn` closure for `binDecW`. -/
theorem core_binDecW {fu : Word → Word} (hu : CorePolyTimeFn fu) :
    CorePolyTimeFn (fun z => binDecW (fu z)) := by
  rcases hu with ⟨wu⟩; have hu' : CorePolyTimeFn fu := ⟨wu⟩
  have hu1 := core_comp hu' core_fst; have hk1 := core_fst_of core_snd; have hst := core_snd_of core_snd
  have ha := core_headD_false (core_dropUnary hk1 hu1)
  have hbr := core_headD_false hst
  have hs : CorePolyTimeFn (fun p =>
      [xor ((dropUnary (fstWord (sndWord p)) (fu (fstWord p))).headD false)
           ((sndWord (sndWord p)).headD false)]) :=
    (core_notBit (core_eq ha hbr)).of_eq fun _ => by
      cases (dropUnary _ (fu _)).headD false <;> cases (sndWord (sndWord _)).headD false <;> rfl
  have hbr' := core_andBit (core_notBit ha) hbr
  have hstep : CorePolyTimeFn (fun p =>
      subOneStepW (fu (fstWord p)) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_append hbr' ((core_append hs (core_tailW_of hst)).of_eq fun _ => rfl)).of_eq fun _ => rfl
  have hfold := core_boundedIndexFold (stepFn := fun z kW st => subOneStepW (fu z) kW st)
    hu' (core_const [true]) hstep
    (fun z k st => st.length ≤ k + 1 ∧ k ≤ (fu z).length)
    (wu.coeff + 1) wu.deg
    (fun _ => ⟨le_refl 1, Nat.zero_le _⟩)
    (fun z k st hk ⟨hlen, _⟩ => by
      refine ⟨?_, by omega⟩
      unfold subOneStepW; simp only [List.length_cons]
      cases st with | nil => simp | cons _ _ => simp at hlen ⊢; omega)
    (fun z k st ⟨hlen, hku⟩ => by
      have hlu := wu.toPolyWitness.len_le z
      have h1 : 1 ≤ (z.length + 1) ^ wu.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      rw [Nat.add_mul, one_mul]; omega)
  exact core_iteBool (core_allFalse hu') (core_const [])
    (core_stripTrailingFalseW (core_revWord (core_tailW_of hfold)))

/-- Word-level exponential length comparison `lenLeExpW c b t` deciding
`|t| ≤ 2 ^ (c * |b| + c)` via `Nat.log2`. -/
def lenLeExpW (c : ℕ) (b t : Word) : Bool :=
  t.tail.isEmpty ||
    lenLtW (List.replicate (Nat.log2 t.tail.length) true)
      (btUnaryMul (List.replicate c true) (true :: b))

/-- Exact equivalence `lenLeExpW c b t = decide (t.length ≤ 2 ^ (c * b.length + c))`. -/
theorem lenLeExpW_eq (c : ℕ) (b t : Word) :
    lenLeExpW c b t = decide (t.length ≤ 2 ^ (c * b.length + c)) := by
  unfold lenLeExpW
  rw [lenLtW_eq, List.length_replicate, btUnaryMul_len, List.length_replicate, List.length_cons]
  have heq : c * (b.length + 1) = c * b.length + c := by ring
  rw [heq]
  cases t with
  | nil => simp
  | cons _ tl =>
    cases tl with
    | nil => simp [Nat.one_le_two_pow]
    | cons _ tl2 =>
      simp only [List.tail_cons, List.isEmpty_cons, Bool.false_or, List.length_cons]
      have hne : tl2.length + 1 ≠ 0 := by omega
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Nat.log2_lt hne]
      omega

/-- `CorePolyTimeFn` closure for `lenLeExpW`. -/
theorem core_lenLeExpW (c : ℕ) {fb ft : Word → Word}
    (hb : CorePolyTimeFn fb) (ht : CorePolyTimeFn ft) :
    CorePolyTimeFn (fun z => [lenLeExpW c (fb z) (ft z)]) :=
  core_orBit (core_isNil_of (core_tailW_of ht))
    (core_lenLt (core_log2 (core_tailW_of ht))
      (core_btUnaryMul (core_const (List.replicate c true)) (core_consBit_of hb true)))

end OracleProgWordPrimitives

/-! ## Section 3: Tape-Driven `SPP` Oracle-Selector Simulator and Gap Preservation -/

section SPPOracleSimulator

/-- Sign negation on 2-bit unit signs (`+1 ↔ -1`, `0 ↦ 0`). -/
def negSignW (s : Word) : Word :=
  if s == [true, true] then [false, true]
  else if s == [false, true] then [true, true]
  else [false, false]

/-- `CorePolyTimeFn` closure for `negSignW`. -/
theorem core_negSignW {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun z => negSignW (f z)) :=
  core_iteBool (core_eq hf (core_const [true, true])) (core_const [false, true])
    (core_iteBool (core_eq hf (core_const [false, true])) (core_const [true, true])
      (core_const [false, false]))

/-- Exact decoding of a 2-bit unit sign word into `ℤ`. -/
def decUnitSign (s : Word) : ℤ :=
  if s == [true, true] then 1 else if s == [false, true] then -1 else 0

@[simp] private theorem decUnitSign_encUnitSign {z : ℤ} (hz : PNP.AK06UniqueSGSTableAndSPPCore.IsUnitSign z) :
    decUnitSign (encUnitSign z) = z := by
  rcases hz with rfl | rfl | rfl <;> rfl

private theorem mulSignW_decUnitSign {a b : Word}
    (ha : a = [true, true] ∨ a = [false, true] ∨ a = [false, false])
    (hb : b = [true, true] ∨ b = [false, true] ∨ b = [false, false]) :
    decUnitSign (mulSignW a b) = decUnitSign a * decUnitSign b := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> rfl

private theorem isUnitSignW_mulSignW {a b : Word}
    (ha : a = [true, true] ∨ a = [false, true] ∨ a = [false, false])
    (hb : b = [true, true] ∨ b = [false, true] ∨ b = [false, false]) :
    mulSignW a b = [true, true] ∨ mulSignW a b = [false, true] ∨ mulSignW a b = [false, false] := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp [mulSignW]

/-- Single-slot `SPP` oracle selector sign `slotPayloadSignW W_O q b payload` where `payload`
consists of 2 mode-selector bits `(t0, t1)` followed by `Lmax` padded witness bits for `W_O`.
For any query `q` with `W_O.witLen q ≤ payload.length - 2`, summing `decUnitSign` over all
`(2 + Lmax)`-bit payloads yields `W_O.gap q` when `b = true` and `1 - W_O.gap q` when `b = false`,
even when `W_O.acc` and `W_O.rej` overlap arbitrarily. -/
def slotPayloadSignW (W_O : ClockedGapPMachine) (q : Word) (b : Bool) (payload : Word) : Word :=
  let t0 := payload.headD false
  let r1 := payload.tail
  let t1 := r1.headD false
  let rest := r1.tail
  let wLenW := List.replicate (W_O.witC * (q.length + 1) ^ W_O.witD) true
  let u := takeUnary wLenW rest
  let pad := dropUnary wLenW rest
  if b then
    if t0 && t1 && allFalse pad && W_O.acc q u then [true, true]
    else if t0 && !t1 && allFalse pad && W_O.rej q u then [false, true]
    else [false, false]
  else
    if !t0 && !t1 && allFalse rest then [true, true]
    else if t0 && !t1 && allFalse pad && W_O.rej q u then [true, true]
    else if t0 && t1 && allFalse pad && W_O.acc q u then [false, true]
    else [false, false]

private theorem slotPayloadSignW_unit (W_O : ClockedGapPMachine) (q : Word) (b : Bool) (p : Word) :
    slotPayloadSignW W_O q b p = [true, true] ∨
    slotPayloadSignW W_O q b p = [false, true] ∨
    slotPayloadSignW W_O q b p = [false, false] := by
  unfold slotPayloadSignW; dsimp only; split_ifs <;> simp

/-- `CorePolyTimeFn` closure for `slotPayloadSignW`. -/
theorem core_slotPayloadSignW (W_O : ClockedGapPMachine) {fq fp : Word → Word} {fb : Word → Bool}
    (hq : CorePolyTimeFn fq) (hb : CorePolyTimeFn (fun z => [fb z])) (hp : CorePolyTimeFn fp) :
    CorePolyTimeFn (fun z => slotPayloadSignW W_O (fq z) (fb z) (fp z)) := by
  have ht0 := core_headD_false hp
  have hr1 := core_tailW_of hp
  have ht1 := core_headD_false hr1
  have hrest := core_tailW_of hr1
  have hwLen := core_polyUnary W_O.witC W_O.witD hq
  have hu := core_takeUnary hwLen hrest
  have hpad := core_dropUnary hwLen hrest
  have hpadF := core_allFalse hpad
  have hacc : CorePolyTimeFn (fun z => [W_O.acc (fq z) (takeUnary
      (List.replicate (W_O.witC * ((fq z).length + 1) ^ W_O.witD) true) (fp z).tail.tail)]) :=
    (core_comp W_O.accBit_core (core_pair hq hu)).of_eq fun _ => rfl
  have hrej : CorePolyTimeFn (fun z => [W_O.rej (fq z) (takeUnary
      (List.replicate (W_O.witC * ((fq z).length + 1) ^ W_O.witD) true) (fp z).tail.tail)]) :=
    (core_comp W_O.rejBit_core (core_pair hq hu)).of_eq fun _ => rfl
  have hT1 := core_andBit (core_andBit (core_andBit ht0 ht1) hpadF) hacc
  have hT2 := core_andBit (core_andBit (core_andBit ht0 (core_notBit ht1)) hpadF) hrej
  have hF1 := core_andBit (core_andBit (core_notBit ht0) (core_notBit ht1)) (core_allFalse hrest)
  exact core_iteBool hb
    (core_iteBool hT1 (core_const [true, true])
      (core_iteBool hT2 (core_const [false, true]) (core_const [false, false])))
    (core_iteBool hF1 (core_const [true, true])
      (core_iteBool hT2 (core_const [true, true])
        (core_iteBool hT1 (core_const [false, true]) (core_const [false, false]))))

private def splitFin2 (L : ℕ) : (Fin (2 + L) → Bool) ≃ Bool × Bool × (Fin L → Bool) where
  toFun p := (p ⟨0, by omega⟩, p ⟨1, by omega⟩, fun i => p ⟨2 + i.val, by omega⟩)
  invFun t i := if h0 : i.val = 0 then t.1 else if h1 : i.val = 1 then t.2.1
                else t.2.2 ⟨i.val - 2, by omega⟩
  left_inv p := by
    funext i; by_cases h0 : i.val = 0
    · have hi : (⟨0, by omega⟩ : Fin (2 + L)) = i := Fin.ext h0.symm; simp [h0, hi]
    · by_cases h1 : i.val = 1
      · have hi : (⟨1, by omega⟩ : Fin (2 + L)) = i := Fin.ext h1.symm; simp [h1, hi]
      · have hi : (⟨2 + (i.val - 2), by omega⟩ : Fin (2 + L)) = i := Fin.ext (by dsimp only; omega)
        simp [h0, h1, hi]
  right_inv := fun ⟨a, b, r⟩ => Prod.ext rfl <| Prod.ext rfl <| funext fun i => by
    dsimp only
    have h0 : 2 + i.val ≠ 0 := by omega
    have h1 : 2 + i.val ≠ 1 := by omega
    simp only [h0, h1, ↓reduceDIte, Nat.add_sub_cancel_left]

private theorem ofFn_splitFin2_symm {L : ℕ} (a b : Bool) (r : Fin L → Bool) :
    List.ofFn ((splitFin2 L).symm (a, b, r)) = a :: b :: List.ofFn r := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi₁ hi₂
    have hi' : i < 2 + L := by simpa using hi₁
    cases i with
    | zero => simp [splitFin2]
    | succ j =>
      cases j with
      | zero => simp [splitFin2]
      | succ k => simp [splitFin2]

/-- **Exact Slot-Sum Cancellation Lemma (`sum_slotPayloadSignW`):**
Whenever `W_O.witLen q ≤ Lmax`, summing `decUnitSign (slotPayloadSignW W_O q b (ofFn p))` over all
payloads `p : Fin (2 + Lmax) → Bool` equals `W_O.gap q` for `b = true` and `1 - W_O.gap q` for
`b = false`. -/
theorem sum_slotPayloadSignW (W_O : ClockedGapPMachine) {Lmax : ℕ} {q : Word}
    (hq : W_O.witLen q ≤ Lmax) (b : Bool) :
    ∑ p : Fin (2 + Lmax) → Bool, decUnitSign (slotPayloadSignW W_O q b (List.ofFn p)) =
      if b then W_O.gap q else 1 - W_O.gap q := by
  set L := W_O.witLen q
  have hpadGen : ∀ (P : Word → Bool),
      ((Finset.univ : Finset (Fin Lmax → Bool)).filter (fun r =>
        (allFalse ((List.ofFn r).drop L) && P ((List.ofFn r).take L)) = true)).card =
      ((Finset.univ : Finset (Fin L → Bool)).filter (fun u => P (List.ofFn u) = true)).card := by
    intro P
    have hEq : Lmax = L + (Lmax - L) := by omega
    let e : (Fin Lmax → Bool) ≃ (Fin (L + (Lmax - L)) → Bool) :=
      Equiv.arrowCongr (finCongr hEq) (Equiv.refl Bool)
    have hcard : ((Finset.univ : Finset (Fin Lmax → Bool)).filter (fun r =>
          (allFalse ((List.ofFn r).drop L) && P ((List.ofFn r).take L)) = true)).card =
        ((Finset.univ : Finset (Fin (L + (Lmax - L)) → Bool)).filter (fun r =>
          (P ((List.ofFn r).take L) && allFalse ((List.ofFn r).drop L)) = true)).card := by
      refine Finset.card_bij (fun r _ => e r) ?_ (fun _ _ _ _ h => e.injective h) ?_
      · intro r hr
        have hlist : List.ofFn (e r) = List.ofFn r := by
          apply List.ext_getElem
          · rw [List.length_ofFn, List.length_ofFn]; exact hEq.symm
          · intro i _ _; simp [e]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        rw [hlist, Bool.and_comm]; exact hr
      · intro r hr
        refine ⟨e.symm r, ?_, e.apply_symm_apply r⟩
        have hlist : List.ofFn (e.symm r) = List.ofFn r := by
          apply List.ext_getElem
          · rw [List.length_ofFn, List.length_ofFn]; exact hEq
          · intro i _ _; simp [e]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        rw [hlist, Bool.and_comm]; exact hr
    exact hcard.trans (card_filter_pad_zero (a := L) (b := Lmax - L) P)
  have hS_pos : ∀ (P : Word → Bool),
      ∑ r : Fin Lmax → Bool,
        (if (allFalse ((List.ofFn r).drop L) && P ((List.ofFn r).take L)) = true then (1 : ℤ) else 0) =
      (((Finset.univ : Finset (Fin L → Bool)).filter (fun u => P (List.ofFn u) = true)).card : ℤ) :=
    fun P => by rw [← hpadGen P, Finset.sum_boole]
  have hS_neg : ∀ (P : Word → Bool),
      ∑ r : Fin Lmax → Bool,
        (if (allFalse ((List.ofFn r).drop L) && P ((List.ofFn r).take L)) = true then (-1 : ℤ) else 0) =
      -(((Finset.univ : Finset (Fin L → Bool)).filter (fun u => P (List.ofFn u) = true)).card : ℤ) := fun P => by
    have h1 : ∀ r : Fin Lmax → Bool,
        (if (allFalse ((List.ofFn r).drop L) && P ((List.ofFn r).take L)) = true then (-1 : ℤ) else 0) =
        -(if (allFalse ((List.ofFn r).drop L) && P ((List.ofFn r).take L)) = true then (1 : ℤ) else 0) :=
      fun _ => by split_ifs <;> ring
    simp_rw [h1, Finset.sum_neg_distrib, hS_pos P]
  have hrew : ∑ p : Fin (2 + Lmax) → Bool, decUnitSign (slotPayloadSignW W_O q b (List.ofFn p)) =
      ∑ t : Bool × Bool × (Fin Lmax → Bool),
        decUnitSign (slotPayloadSignW W_O q b (t.1 :: t.2.1 :: List.ofFn t.2.2)) :=
    Fintype.sum_equiv (splitFin2 Lmax) _ _ fun p => by
      have hp : List.ofFn p = (splitFin2 Lmax p).1 :: (splitFin2 Lmax p).2.1 ::
          List.ofFn (splitFin2 Lmax p).2.2 := by
        simpa [(splitFin2 Lmax).symm_apply_apply] using
          ofFn_splitFin2_symm (splitFin2 Lmax p).1 (splitFin2 Lmax p).2.1 (splitFin2 Lmax p).2.2
      rw [hp]
  rw [hrew, Fintype.sum_prod_type, Fintype.sum_bool]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have hS_one : ∑ r : Fin Lmax → Bool,
      (if allFalse (List.ofFn r) = true then (1 : ℤ) else 0) = 1 := by
    rw [Finset.sum_boole, card_filter_allFalse_eq_one Lmax]; simp
  have hdecIte : ∀ (c : Bool) (w : Word),
      decUnitSign (if c = true then w else [false, false]) = if c = true then decUnitSign w else 0 :=
    fun c _ => by cases c <;> rfl
  have hdec0 : decUnitSign [false, false] = 0 := rfl
  have hdec1 : decUnitSign [true, true] = 1 := rfl
  have hdecN1 : decUnitSign [false, true] = -1 := rfl
  unfold ClockedGapPMachine.gap
  have hLdef : W_O.witC * (q.length + 1) ^ W_O.witD = L := rfl
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, slotPayloadSignW, List.headD_cons, List.tail_cons,
      Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, takeUnary_eq, dropUnary_eq,
      List.length_replicate, hLdef, hdecIte, hdec0, hdec1, hdecN1]
    rw [hS_neg (W_O.acc q), hS_pos (W_O.rej q), hS_one]
    simp only [Finset.sum_const_zero, zero_add]; ring
  · simp only [Bool.false_eq_true, ↓reduceIte, slotPayloadSignW, List.headD_cons, List.tail_cons,
      Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, takeUnary_eq, dropUnary_eq,
      List.length_replicate, hLdef, hdecIte, hdec0, hdec1, hdecN1]
    rw [hS_pos (W_O.acc q), hS_neg (W_O.rej q)]
    simp only [Finset.sum_const_zero, add_zero]; ring

/-- Bundled tape-simulation state: output `val`, unary consumed-query counter `usedQ`,
boolean validity bit `ok`, and 2-bit accumulated `SPP` oracle-selector sign `sign`. -/
def mkSimSt (val usedQ : Word) (ok : Bool) (sign : Word) : Word :=
  pairWord val (pairWord usedQ (pairWord [ok] sign))

/-- Extract `val` from a packed simulation state. -/
def simVal (st : Word) : Word := fstWord st

/-- Extract unary `usedQ` from a packed simulation state. -/
def simUsedQ (st : Word) : Word := fstWord (sndWord st)

/-- Extract boolean `ok` flag from a packed simulation state. -/
def simOk (st : Word) : Bool := (fstWord (sndWord (sndWord st))).headD false

/-- Extract 2-bit accumulated unit `sign` from a packed simulation state. -/
def simSign (st : Word) : Word := sndWord (sndWord (sndWord st))

@[simp] private theorem simVal_mk (v q : Word) (ok : Bool) (s : Word) :
    simVal (mkSimSt v q ok s) = v := by simp [simVal, mkSimSt]

@[simp] private theorem simUsedQ_mk (v q : Word) (ok : Bool) (s : Word) :
    simUsedQ (mkSimSt v q ok s) = q := by simp [simUsedQ, mkSimSt]

@[simp] private theorem simOk_mk (v q : Word) (ok : Bool) (s : Word) :
    simOk (mkSimSt v q ok s) = ok := by simp [simOk, mkSimSt]

@[simp] private theorem simSign_mk (v q : Word) (ok : Bool) (s : Word) :
    simSign (mkSimSt v q ok s) = s := by simp [simSign, mkSimSt]

/-- Length-capped state constructor: if `ok = true` and `v.length ≤ valCapW.length`, preserves
`mkSimSt v q true s`; otherwise aborts to `mkSimSt [] q false [false, false]`. -/
def capSimSt (valCapW v q : Word) (ok : Bool) (s : Word) : Word :=
  if ok && unaryLe v valCapW then mkSimSt v q true s
  else mkSimSt [] q false [false, false]

private theorem core_mkSimSt {fv fq fs : Word → Word} {fok : Word → Bool}
    (hv : CorePolyTimeFn fv) (hq : CorePolyTimeFn fq)
    (hok : CorePolyTimeFn (fun z => [fok z])) (hs : CorePolyTimeFn fs) :
    CorePolyTimeFn (fun z => mkSimSt (fv z) (fq z) (fok z) (fs z)) :=
  core_pair hv (core_pair hq (core_pair hok hs))

private theorem core_capSimSt {fcap fv fq fs : Word → Word} {fok : Word → Bool}
    (hcap : CorePolyTimeFn fcap) (hv : CorePolyTimeFn fv) (hq : CorePolyTimeFn fq)
    (hok : CorePolyTimeFn (fun z => [fok z])) (hs : CorePolyTimeFn fs) :
    CorePolyTimeFn (fun z => capSimSt (fcap z) (fv z) (fq z) (fok z) (fs z)) :=
  core_iteBool (core_andBit hok (core_unaryLe hv hcap))
    (core_mkSimSt hv hq (core_const [true]) hs)
    (core_mkSimSt (core_const []) hq (core_const [false]) (core_const [false, false]))

/-- Tape-driven fuel-bounded simulator for any fixed `OracleProg` relative to an `SPP` oracle
machine `W_O`. Context parameters:
- `qmaxW`: unary max query count & loop budget `1^{Qmax}`
- `valCapW`: unary max intermediate word length `1^{valCap}`
- `pLenW`: unary payload slot width `1^{2 + Lmax}`
- `bTape`: `Qmax`-bit guessed oracle answers
- `pTape`: `Qmax * (2 + Lmax)`-bit concatenated oracle payloads
- `usedQ`: unary count of slots consumed before entering this subprogram
- `sign`: 2-bit accumulated product sign before entering this subprogram
- `x`: input word to this subprogram. -/
def simProgW (W_O : ClockedGapPMachine) (qmaxW valCapW pLenW bTape pTape : Word) :
    OracleProg → Word → Word → Word → Word
  | .const w, usedQ, sign, _ => capSimSt valCapW w usedQ true sign
  | .id, usedQ, sign, x => capSimSt valCapW x usedQ true sign
  | .cons b p, usedQ, sign, x =>
      let r := simProgW W_O qmaxW valCapW pLenW bTape pTape p usedQ sign x
      capSimSt valCapW (b :: simVal r) (simUsedQ r) (simOk r) (simSign r)
  | .isNil p, usedQ, sign, x =>
      let r := simProgW W_O qmaxW valCapW pLenW bTape pTape p usedQ sign x
      capSimSt valCapW [(simVal r).isEmpty] (simUsedQ r) (simOk r) (simSign r)
  | .head p, usedQ, sign, x =>
      let r := simProgW W_O qmaxW valCapW pLenW bTape pTape p usedQ sign x
      capSimSt valCapW [(simVal r).headD false] (simUsedQ r) (simOk r) (simSign r)
  | .tail p, usedQ, sign, x =>
      let r := simProgW W_O qmaxW valCapW pLenW bTape pTape p usedQ sign x
      capSimSt valCapW (simVal r).tail (simUsedQ r) (simOk r) (simSign r)
  | .lenUnary p, usedQ, sign, x =>
      let r := simProgW W_O qmaxW valCapW pLenW bTape pTape p usedQ sign x
      capSimSt valCapW (List.replicate (simVal r).length true) (simUsedQ r) (simOk r) (simSign r)
  | .append p q, usedQ, sign, x =>
      let rp := simProgW W_O qmaxW valCapW pLenW bTape pTape p usedQ sign x
      if simOk rp then
        let rq := simProgW W_O qmaxW valCapW pLenW bTape pTape q (simUsedQ rp) (simSign rp) x
        capSimSt valCapW (simVal rp ++ simVal rq) (simUsedQ rq) (simOk rq) (simSign rq)
      else mkSimSt [] (simUsedQ rp) false [false, false]
  | .pair p q, usedQ, sign, x =>
      let rp := simProgW W_O qmaxW valCapW pLenW bTape pTape p usedQ sign x
      if simOk rp then
        let rq := simProgW W_O qmaxW valCapW pLenW bTape pTape q (simUsedQ rp) (simSign rp) x
        capSimSt valCapW (pairWord (simVal rp) (simVal rq)) (simUsedQ rq) (simOk rq) (simSign rq)
      else mkSimSt [] (simUsedQ rp) false [false, false]
  | .fst p, usedQ, sign, x =>
      let r := simProgW W_O qmaxW valCapW pLenW bTape pTape p usedQ sign x
      capSimSt valCapW (fstWord (simVal r)) (simUsedQ r) (simOk r) (simSign r)
  | .snd p, usedQ, sign, x =>
      let r := simProgW W_O qmaxW valCapW pLenW bTape pTape p usedQ sign x
      capSimSt valCapW (sndWord (simVal r)) (simUsedQ r) (simOk r) (simSign r)
  | .isPair p, usedQ, sign, x =>
      let r := simProgW W_O qmaxW valCapW pLenW bTape pTape p usedQ sign x
      capSimSt valCapW [isPairWord (simVal r)] (simUsedQ r) (simOk r) (simSign r)
  | .eqWord p q, usedQ, sign, x =>
      let rp := simProgW W_O qmaxW valCapW pLenW bTape pTape p usedQ sign x
      if simOk rp then
        let rq := simProgW W_O qmaxW valCapW pLenW bTape pTape q (simUsedQ rp) (simSign rp) x
        capSimSt valCapW [simVal rp == simVal rq] (simUsedQ rq) (simOk rq) (simSign rq)
      else mkSimSt [] (simUsedQ rp) false [false, false]
  | .ltWord p q, usedQ, sign, x =>
      let rp := simProgW W_O qmaxW valCapW pLenW bTape pTape p usedQ sign x
      if simOk rp then
        let rq := simProgW W_O qmaxW valCapW pLenW bTape pTape q (simUsedQ rp) (simSign rp) x
        capSimSt valCapW [wordLtW (simVal rp) (simVal rq)] (simUsedQ rq) (simOk rq) (simSign rq)
      else mkSimSt [] (simUsedQ rp) false [false, false]
  | .lenLe p q, usedQ, sign, x =>
      let rp := simProgW W_O qmaxW valCapW pLenW bTape pTape p usedQ sign x
      if simOk rp then
        let rq := simProgW W_O qmaxW valCapW pLenW bTape pTape q (simUsedQ rp) (simSign rp) x
        capSimSt valCapW [unaryLe (simVal rp) (simVal rq)] (simUsedQ rq) (simOk rq) (simSign rq)
      else mkSimSt [] (simUsedQ rp) false [false, false]
  | .notB p, usedQ, sign, x =>
      let r := simProgW W_O qmaxW valCapW pLenW bTape pTape p usedQ sign x
      capSimSt valCapW [!(wordToBool (simVal r))] (simUsedQ r) (simOk r) (simSign r)
  | .andB p q, usedQ, sign, x =>
      let rp := simProgW W_O qmaxW valCapW pLenW bTape pTape p usedQ sign x
      if simOk rp then
        let rq := simProgW W_O qmaxW valCapW pLenW bTape pTape q (simUsedQ rp) (simSign rp) x
        capSimSt valCapW [wordToBool (simVal rp) && wordToBool (simVal rq)]
          (simUsedQ rq) (simOk rq) (simSign rq)
      else mkSimSt [] (simUsedQ rp) false [false, false]
  | .binInc p, usedQ, sign, x =>
      let r := simProgW W_O qmaxW valCapW pLenW bTape pTape p usedQ sign x
      capSimSt valCapW (binIncW (simVal r)) (simUsedQ r) (simOk r) (simSign r)
  | .binDec p, usedQ, sign, x =>
      let r := simProgW W_O qmaxW valCapW pLenW bTape pTape p usedQ sign x
      capSimSt valCapW (binDecW (simVal r)) (simUsedQ r) (simOk r) (simSign r)
  | .binMidUp p q, usedQ, sign, x =>
      let rp := simProgW W_O qmaxW valCapW pLenW bTape pTape p usedQ sign x
      if simOk rp then
        let rq := simProgW W_O qmaxW valCapW pLenW bTape pTape q (simUsedQ rp) (simSign rp) x
        capSimSt valCapW (binMidUpW (simVal rp) (simVal rq)) (simUsedQ rq) (simOk rq) (simSign rq)
      else mkSimSt [] (simUsedQ rp) false [false, false]
  | .lenLeExp c b t, usedQ, sign, x =>
      let rb := simProgW W_O qmaxW valCapW pLenW bTape pTape b usedQ sign x
      if simOk rb then
        let rt := simProgW W_O qmaxW valCapW pLenW bTape pTape t (simUsedQ rb) (simSign rb) x
        capSimSt valCapW [lenLeExpW c (simVal rb) (simVal rt)] (simUsedQ rt) (simOk rt) (simSign rt)
      else mkSimSt [] (simUsedQ rb) false [false, false]
  | .comp g f, usedQ, sign, x =>
      let rf := simProgW W_O qmaxW valCapW pLenW bTape pTape f usedQ sign x
      if simOk rf then
        simProgW W_O qmaxW valCapW pLenW bTape pTape g (simUsedQ rf) (simSign rf) (simVal rf)
      else mkSimSt [] (simUsedQ rf) false [false, false]
  | .ite c t e, usedQ, sign, x =>
      let rc := simProgW W_O qmaxW valCapW pLenW bTape pTape c usedQ sign x
      if simOk rc then
        if wordToBool (simVal rc) then
          simProgW W_O qmaxW valCapW pLenW bTape pTape t (simUsedQ rc) (simSign rc) x
        else
          simProgW W_O qmaxW valCapW pLenW bTape pTape e (simUsedQ rc) (simSign rc) x
      else mkSimSt [] (simUsedQ rc) false [false, false]
  | .iter b i s, usedQ, sign, x =>
      let rb := simProgW W_O qmaxW valCapW pLenW bTape pTape b usedQ sign x
      if simOk rb && unaryLe (simVal rb) qmaxW then
        let ri := simProgW W_O qmaxW valCapW pLenW bTape pTape i (simUsedQ rb) (simSign rb) x
        (List.range qmaxW.length).foldl
          (fun st k =>
            let kW := List.replicate k true
            if simOk st && lenLtW kW (simVal rb) then
              simProgW W_O qmaxW valCapW pLenW bTape pTape s (simUsedQ st) (simSign st)
                (pairWord x (simVal st))
            else st)
          ri
      else mkSimSt [] (simUsedQ rb) false [false, false]
  | .query arg, usedQ, sign, x =>
      let ra := simProgW W_O qmaxW valCapW pLenW bTape pTape arg usedQ sign x
      if simOk ra && lenLtW (simUsedQ ra) qmaxW && unaryLe (simVal ra) qmaxW then
        let idxW := simUsedQ ra
        let ans := (dropUnary idxW bTape).headD false
        let payload := takeUnary pLenW (dropUnary (btUnaryMul idxW pLenW) pTape)
        let sgn := mulSignW (simSign ra) (slotPayloadSignW W_O (simVal ra) ans payload)
        capSimSt valCapW [ans] (true :: idxW) true sgn
      else mkSimSt [] (simUsedQ ra) false [false, false]

/-- Unconditional state-length invariant for `simProgW` (holds for EVERY tape, honest or cheating!). -/
theorem simProgW_inv (W_O : ClockedGapPMachine) (qmaxW valCapW pLenW bTape pTape : Word)
    (prog : OracleProg) :
    ∀ (usedQ sign x : Word), usedQ.length ≤ qmaxW.length → sign.length ≤ 2 →
      let r := simProgW W_O qmaxW valCapW pLenW bTape pTape prog usedQ sign x
      (simVal r).length ≤ valCapW.length ∧ (simUsedQ r).length ≤ qmaxW.length ∧
        (simSign r).length ≤ 2 ∧
        r = mkSimSt (simVal r) (simUsedQ r) (simOk r) (simSign r) := by
  have hmul2 : ∀ a b : Word, b.length ≤ 2 → (mulSignW a b).length ≤ 2 := fun a b hb => by
    unfold mulSignW; split_ifs <;> simp [hb]
  have hslot2 : ∀ q b p, (slotPayloadSignW W_O q b p).length ≤ 2 := fun q b p => by
    unfold slotPayloadSignW; dsimp only; split_ifs <;> simp
  have hcap : ∀ (v q s : Word) (ok : Bool), q.length ≤ qmaxW.length → s.length ≤ 2 →
      let r := capSimSt valCapW v q ok s
      (simVal r).length ≤ valCapW.length ∧ (simUsedQ r).length ≤ qmaxW.length ∧
        (simSign r).length ≤ 2 ∧
        r = mkSimSt (simVal r) (simUsedQ r) (simOk r) (simSign r) := by
    intro v q s ok hq hs; unfold capSimSt
    cases hc : (ok && unaryLe v valCapW)
    · simp only [Bool.false_eq_true, ↓reduceIte, simVal_mk, simUsedQ_mk, simOk_mk, simSign_mk]
      exact ⟨Nat.zero_le _, hq, by simp, trivial⟩
    · simp only [↓reduceIte, simVal_mk, simUsedQ_mk, simOk_mk, simSign_mk]
      simp only [Bool.and_eq_true, unaryLe_eq, decide_eq_true_eq] at hc
      exact ⟨hc.2, hq, hs, trivial⟩
  induction prog with
  | const w => intro u s _ hu hs; exact hcap w u s true hu hs
  | id => intro u s x hu hs; exact hcap x u s true hu hs
  | cons _ p ih | isNil p ih | head p ih | tail p ih | lenUnary p ih
  | fst p ih | snd p ih | isPair p ih | notB p ih | binInc p ih | binDec p ih =>
      intro u s x hu hs
      obtain ⟨_, hq, hs', _⟩ := ih u s x hu hs
      exact hcap _ _ _ _ hq hs'
  | append p q ihp ihq | pair p q ihp ihq | eqWord p q ihp ihq | ltWord p q ihp ihq
  | lenLe p q ihp ihq | andB p q ihp ihq | binMidUp p q ihp ihq | lenLeExp _ p q ihp ihq =>
      intro u s x hu hs
      obtain ⟨_, hqp, hsp, _⟩ := ihp u s x hu hs
      dsimp only [simProgW]; split_ifs
      · obtain ⟨_, hqq, hsq, _⟩ := ihq _ _ x hqp hsp
        exact hcap _ _ _ _ hqq hsq
      · simp [hqp]
  | comp g f ihg ihf =>
      intro u s x hu hs
      obtain ⟨_, hqf, hsf, _⟩ := ihf u s x hu hs
      dsimp only [simProgW]; split_ifs
      · exact ihg _ _ _ hqf hsf
      · simp [hqf]
  | ite c t e ihc iht ihe =>
      intro u s x hu hs
      obtain ⟨_, hqc, hsc, _⟩ := ihc u s x hu hs
      dsimp only [simProgW]; split_ifs
      · exact iht _ _ x hqc hsc
      · exact ihe _ _ x hqc hsc
      · simp [hqc]
  | iter b i s ihb ihi ihs =>
      intro u sgn x hu hs
      obtain ⟨_, hqb, hsb, _⟩ := ihb u sgn x hu hs
      dsimp only [simProgW]; split_ifs with hc
      · obtain ⟨hvi, hqi, hsi, hri⟩ := ihi _ _ x hqb hsb
        have hloop : ∀ m,
            let r := (List.range m).foldl (fun st k =>
              let kW := List.replicate k true
              if simOk st && lenLtW kW (simVal (simProgW W_O qmaxW valCapW pLenW bTape pTape b u sgn x)) then
                simProgW W_O qmaxW valCapW pLenW bTape pTape s (simUsedQ st) (simSign st)
                  (pairWord x (simVal st))
              else st) (simProgW W_O qmaxW valCapW pLenW bTape pTape i
                (simUsedQ (simProgW W_O qmaxW valCapW pLenW bTape pTape b u sgn x))
                (simSign (simProgW W_O qmaxW valCapW pLenW bTape pTape b u sgn x)) x)
            (simVal r).length ≤ valCapW.length ∧ (simUsedQ r).length ≤ qmaxW.length ∧
              (simSign r).length ≤ 2 ∧
              r = mkSimSt (simVal r) (simUsedQ r) (simOk r) (simSign r) := by
          intro m; induction m with
          | zero => exact ⟨hvi, hqi, hsi, hri⟩
          | succ m ihm =>
            dsimp only at ihm ⊢
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            split_ifs
            · exact ihs _ _ _ ihm.2.1 ihm.2.2.1
            · exact ihm
        exact hloop qmaxW.length
      · simp [hqb]
  | query arg ih =>
      intro u s x hu hs
      obtain ⟨_, hqa, hsa, _⟩ := ih u s x hu hs
      dsimp only [simProgW]; split_ifs with hc
      · simp only [Bool.and_eq_true, lenLtW_eq, decide_eq_true_eq] at hc
        exact hcap _ _ _ true (by simp only [List.length_cons]; omega)
          (hmul2 _ _ (hslot2 _ _ _))
      · simp [hqa]

/-- `CorePolyTimeFn` compilation of `simProgW W_O ... prog` for EVERY fixed `OracleProg`! -/
theorem core_simProgW (W_O : ClockedGapPMachine) (prog : OracleProg) :
    ∀ {fqm fvc fpl fbt fpt fu fs fx : Word → Word},
      CorePolyTimeFn fqm → CorePolyTimeFn fvc → CorePolyTimeFn fpl →
      CorePolyTimeFn fbt → CorePolyTimeFn fpt → CorePolyTimeFn fu →
      CorePolyTimeFn fs → CorePolyTimeFn fx →
      (∀ z, (fu z).length ≤ (fqm z).length) → (∀ z, (fs z).length ≤ 2) →
      CorePolyTimeFn (fun z =>
        simProgW W_O (fqm z) (fvc z) (fpl z) (fbt z) (fpt z) prog (fu z) (fs z) (fx z)) := by
  have hUn : ∀ (op : Word → Word) {fvc fr : Word → Word},
      CorePolyTimeFn fvc → CorePolyTimeFn fr →
      (∀ {g : Word → Word}, CorePolyTimeFn g → CorePolyTimeFn (fun z => op (g z))) →
      CorePolyTimeFn (fun z => capSimSt (fvc z) (op (simVal (fr z)))
        (simUsedQ (fr z)) (simOk (fr z)) (simSign (fr z))) := fun _ {_ _} hvc hr hop =>
    core_capSimSt hvc (hop (core_fst_of hr)) (core_fst_of (core_snd_of hr))
      (core_headD_false (core_fst_of (core_snd_of (core_snd_of hr))))
      (core_snd_of (core_snd_of (core_snd_of hr)))
  have hBin : ∀ (op : Word → Word → Word) {fvc frp frq : Word → Word},
      CorePolyTimeFn fvc → CorePolyTimeFn frp → CorePolyTimeFn frq →
      (∀ {g₁ g₂ : Word → Word}, CorePolyTimeFn g₁ → CorePolyTimeFn g₂ →
        CorePolyTimeFn (fun z => op (g₁ z) (g₂ z))) →
      CorePolyTimeFn (fun z =>
        if simOk (frp z) then
          capSimSt (fvc z) (op (simVal (frp z)) (simVal (frq z)))
            (simUsedQ (frq z)) (simOk (frq z)) (simSign (frq z))
        else mkSimSt [] (simUsedQ (frp z)) false [false, false]) := fun _ {_ _ _} hvc hrp hrq hop =>
    core_iteBool (core_headD_false (core_fst_of (core_snd_of (core_snd_of hrp))))
      (core_capSimSt hvc (hop (core_fst_of hrp) (core_fst_of hrq))
        (core_fst_of (core_snd_of hrq))
        (core_headD_false (core_fst_of (core_snd_of (core_snd_of hrq))))
        (core_snd_of (core_snd_of (core_snd_of hrq))))
      (core_mkSimSt (core_const []) (core_fst_of (core_snd_of hrp))
        (core_const [false]) (core_const [false, false]))
  induction prog with
  | const w =>
      intro _ fvc _ _ _ fu fs _ _ hvc _ _ _ hu hs _ _ _
      exact core_capSimSt hvc (core_const w) hu (core_const [true]) hs
  | id =>
      intro _ fvc _ _ _ fu fs fx _ hvc _ _ _ hu hs hx _ _
      exact core_capSimSt hvc hx hu (core_const [true]) hs
  | cons b p ih =>
      intro _ _ _ _ _ _ _ _ hqm hvc hpl hbt hpt hu hs hx hub hsb
      exact hUn (b :: ·) hvc (ih hqm hvc hpl hbt hpt hu hs hx hub hsb) (fun hg => core_consBit_of hg b)
  | isNil p ih =>
      intro _ _ _ _ _ _ _ _ hqm hvc hpl hbt hpt hu hs hx hub hsb
      exact hUn (fun w => [w.isEmpty]) hvc (ih hqm hvc hpl hbt hpt hu hs hx hub hsb) (fun hg => core_isNil_of hg)
  | head p ih =>
      intro _ _ _ _ _ _ _ _ hqm hvc hpl hbt hpt hu hs hx hub hsb
      exact hUn (fun w => [w.headD false]) hvc (ih hqm hvc hpl hbt hpt hu hs hx hub hsb)
        (fun hg => core_headD_false hg)
  | tail p ih =>
      intro _ _ _ _ _ _ _ _ hqm hvc hpl hbt hpt hu hs hx hub hsb
      exact hUn List.tail hvc (ih hqm hvc hpl hbt hpt hu hs hx hub hsb) (fun hg => core_tailW_of hg)
  | lenUnary p ih =>
      intro _ _ _ _ _ _ _ _ hqm hvc hpl hbt hpt hu hs hx hub hsb
      exact hUn (fun w => List.replicate w.length true) hvc
        (ih hqm hvc hpl hbt hpt hu hs hx hub hsb) (fun hg => core_unaryId hg)
  | fst p ih =>
      intro _ _ _ _ _ _ _ _ hqm hvc hpl hbt hpt hu hs hx hub hsb
      exact hUn fstWord hvc (ih hqm hvc hpl hbt hpt hu hs hx hub hsb) (fun hg => core_fst_of hg)
  | snd p ih =>
      intro _ _ _ _ _ _ _ _ hqm hvc hpl hbt hpt hu hs hx hub hsb
      exact hUn sndWord hvc (ih hqm hvc hpl hbt hpt hu hs hx hub hsb) (fun hg => core_snd_of hg)
  | isPair p ih =>
      intro _ _ _ _ _ _ _ _ hqm hvc hpl hbt hpt hu hs hx hub hsb
      exact hUn (fun w => [isPairWord w]) hvc
        (ih hqm hvc hpl hbt hpt hu hs hx hub hsb) (fun hg => core_isPairWord hg)
  | notB p ih =>
      intro _ _ _ _ _ _ _ _ hqm hvc hpl hbt hpt hu hs hx hub hsb
      exact hUn (fun w => [!wordToBool w]) hvc
        (ih hqm hvc hpl hbt hpt hu hs hx hub hsb) (fun hg => core_notBit (core_wordToBool hg))
  | binInc p ih =>
      intro _ _ _ _ _ _ _ _ hqm hvc hpl hbt hpt hu hs hx hub hsb
      exact hUn binIncW hvc (ih hqm hvc hpl hbt hpt hu hs hx hub hsb) (fun hg => core_binIncW hg)
  | binDec p ih =>
      intro _ _ _ _ _ _ _ _ hqm hvc hpl hbt hpt hu hs hx hub hsb
      exact hUn binDecW hvc (ih hqm hvc hpl hbt hpt hu hs hx hub hsb) (fun hg => core_binDecW hg)
  | append p q ihp ihq =>
      intro _ _ _ _ _ _ _ _ hqm hvc hpl hbt hpt hu hs hx hub hsb
      have hrp := ihp hqm hvc hpl hbt hpt hu hs hx hub hsb
      have hrq := ihq hqm hvc hpl hbt hpt (core_fst_of (core_snd_of hrp))
        (core_snd_of (core_snd_of (core_snd_of hrp))) hx
        (fun z => (simProgW_inv W_O _ _ _ _ _ p _ _ _ (hub z) (hsb z)).2.1)
        (fun z => (simProgW_inv W_O _ _ _ _ _ p _ _ _ (hub z) (hsb z)).2.2.1)
      exact hBin (· ++ ·) hvc hrp hrq (fun h1 h2 => core_append h1 h2)
  | pair p q ihp ihq =>
      intro _ _ _ _ _ _ _ _ hqm hvc hpl hbt hpt hu hs hx hub hsb
      have hrp := ihp hqm hvc hpl hbt hpt hu hs hx hub hsb
      have hrq := ihq hqm hvc hpl hbt hpt (core_fst_of (core_snd_of hrp))
        (core_snd_of (core_snd_of (core_snd_of hrp))) hx
        (fun z => (simProgW_inv W_O _ _ _ _ _ p _ _ _ (hub z) (hsb z)).2.1)
        (fun z => (simProgW_inv W_O _ _ _ _ _ p _ _ _ (hub z) (hsb z)).2.2.1)
      exact hBin pairWord hvc hrp hrq (fun h1 h2 => core_pair h1 h2)
  | eqWord p q ihp ihq =>
      intro _ _ _ _ _ _ _ _ hqm hvc hpl hbt hpt hu hs hx hub hsb
      have hrp := ihp hqm hvc hpl hbt hpt hu hs hx hub hsb
      have hrq := ihq hqm hvc hpl hbt hpt (core_fst_of (core_snd_of hrp))
        (core_snd_of (core_snd_of (core_snd_of hrp))) hx
        (fun z => (simProgW_inv W_O _ _ _ _ _ p _ _ _ (hub z) (hsb z)).2.1)
        (fun z => (simProgW_inv W_O _ _ _ _ _ p _ _ _ (hub z) (hsb z)).2.2.1)
      exact hBin (fun u v => [u == v]) hvc hrp hrq (fun h1 h2 => core_eq h1 h2)
  | ltWord p q ihp ihq =>
      intro _ _ _ _ _ _ _ _ hqm hvc hpl hbt hpt hu hs hx hub hsb
      have hrp := ihp hqm hvc hpl hbt hpt hu hs hx hub hsb
      have hrq := ihq hqm hvc hpl hbt hpt (core_fst_of (core_snd_of hrp))
        (core_snd_of (core_snd_of (core_snd_of hrp))) hx
        (fun z => (simProgW_inv W_O _ _ _ _ _ p _ _ _ (hub z) (hsb z)).2.1)
        (fun z => (simProgW_inv W_O _ _ _ _ _ p _ _ _ (hub z) (hsb z)).2.2.1)
      exact hBin (fun u v => [wordLtW u v]) hvc hrp hrq (fun h1 h2 => core_wordLtW h1 h2)
  | lenLe p q ihp ihq =>
      intro _ _ _ _ _ _ _ _ hqm hvc hpl hbt hpt hu hs hx hub hsb
      have hrp := ihp hqm hvc hpl hbt hpt hu hs hx hub hsb
      have hrq := ihq hqm hvc hpl hbt hpt (core_fst_of (core_snd_of hrp))
        (core_snd_of (core_snd_of (core_snd_of hrp))) hx
        (fun z => (simProgW_inv W_O _ _ _ _ _ p _ _ _ (hub z) (hsb z)).2.1)
        (fun z => (simProgW_inv W_O _ _ _ _ _ p _ _ _ (hub z) (hsb z)).2.2.1)
      exact hBin (fun u v => [unaryLe u v]) hvc hrp hrq (fun h1 h2 => core_unaryLe h1 h2)
  | andB p q ihp ihq =>
      intro _ _ _ _ _ _ _ _ hqm hvc hpl hbt hpt hu hs hx hub hsb
      have hrp := ihp hqm hvc hpl hbt hpt hu hs hx hub hsb
      have hrq := ihq hqm hvc hpl hbt hpt (core_fst_of (core_snd_of hrp))
        (core_snd_of (core_snd_of (core_snd_of hrp))) hx
        (fun z => (simProgW_inv W_O _ _ _ _ _ p _ _ _ (hub z) (hsb z)).2.1)
        (fun z => (simProgW_inv W_O _ _ _ _ _ p _ _ _ (hub z) (hsb z)).2.2.1)
      exact hBin (fun u v => [wordToBool u && wordToBool v]) hvc hrp hrq
        (fun h1 h2 => core_andBit (core_wordToBool h1) (core_wordToBool h2))
  | binMidUp p q ihp ihq =>
      intro _ _ _ _ _ _ _ _ hqm hvc hpl hbt hpt hu hs hx hub hsb
      have hrp := ihp hqm hvc hpl hbt hpt hu hs hx hub hsb
      have hrq := ihq hqm hvc hpl hbt hpt (core_fst_of (core_snd_of hrp))
        (core_snd_of (core_snd_of (core_snd_of hrp))) hx
        (fun z => (simProgW_inv W_O _ _ _ _ _ p _ _ _ (hub z) (hsb z)).2.1)
        (fun z => (simProgW_inv W_O _ _ _ _ _ p _ _ _ (hub z) (hsb z)).2.2.1)
      exact hBin binMidUpW hvc hrp hrq (fun h1 h2 => core_binMidUpW h1 h2)
  | lenLeExp c b t ihb iht =>
      intro _ _ _ _ _ _ _ _ hqm hvc hpl hbt hpt hu hs hx hub hsb
      have hrb := ihb hqm hvc hpl hbt hpt hu hs hx hub hsb
      have hrt := iht hqm hvc hpl hbt hpt (core_fst_of (core_snd_of hrb))
        (core_snd_of (core_snd_of (core_snd_of hrb))) hx
        (fun z => (simProgW_inv W_O _ _ _ _ _ b _ _ _ (hub z) (hsb z)).2.1)
        (fun z => (simProgW_inv W_O _ _ _ _ _ b _ _ _ (hub z) (hsb z)).2.2.1)
      exact hBin (fun u v => [lenLeExpW c u v]) hvc hrb hrt (fun h1 h2 => core_lenLeExpW c h1 h2)
  | comp g f ihg ihf =>
      intro _ _ _ _ _ _ _ _ hqm hvc hpl hbt hpt hu hs hx hub hsb
      have hrf := ihf hqm hvc hpl hbt hpt hu hs hx hub hsb
      have hrg := ihg hqm hvc hpl hbt hpt (core_fst_of (core_snd_of hrf))
        (core_snd_of (core_snd_of (core_snd_of hrf))) (core_fst_of hrf)
        (fun z => (simProgW_inv W_O _ _ _ _ _ f _ _ _ (hub z) (hsb z)).2.1)
        (fun z => (simProgW_inv W_O _ _ _ _ _ f _ _ _ (hub z) (hsb z)).2.2.1)
      exact core_iteBool (core_headD_false (core_fst_of (core_snd_of (core_snd_of hrf)))) hrg
        (core_mkSimSt (core_const []) (core_fst_of (core_snd_of hrf))
          (core_const [false]) (core_const [false, false]))
  | ite c t e ihc iht ihe =>
      intro fqm fvc fpl fbt fpt fu fs fx hqm hvc hpl hbt hpt hu hs hx hub hsb
      have hrc := ihc hqm hvc hpl hbt hpt hu hs hx hub hsb
      have hu' : ∀ z, (simUsedQ (simProgW W_O (fqm z) (fvc z) (fpl z) (fbt z) (fpt z)
          c (fu z) (fs z) (fx z))).length ≤ (fqm z).length :=
        fun z => (simProgW_inv W_O _ _ _ _ _ c _ _ _ (hub z) (hsb z)).2.1
      have hs' : ∀ z, (simSign (simProgW W_O (fqm z) (fvc z) (fpl z) (fbt z) (fpt z)
          c (fu z) (fs z) (fx z))).length ≤ 2 :=
        fun z => (simProgW_inv W_O _ _ _ _ _ c _ _ _ (hub z) (hsb z)).2.2.1
      have hrt := iht hqm hvc hpl hbt hpt (core_fst_of (core_snd_of hrc))
        (core_snd_of (core_snd_of (core_snd_of hrc))) hx hu' hs'
      have hre := ihe hqm hvc hpl hbt hpt (core_fst_of (core_snd_of hrc))
        (core_snd_of (core_snd_of (core_snd_of hrc))) hx hu' hs'
      exact core_iteBool (core_headD_false (core_fst_of (core_snd_of (core_snd_of hrc))))
        (core_iteBool (core_wordToBool (core_fst_of hrc)) hrt hre)
        (core_mkSimSt (core_const []) (core_fst_of (core_snd_of hrc))
          (core_const [false]) (core_const [false, false]))
  | iter b i s ihb ihi ihs =>
      intro fqm fvc fpl fbt fpt fu fs fx hqm hvc hpl hbt hpt hu hs hx hub hsb
      rcases hqm with ⟨wqm⟩; rcases hvc with ⟨wvc⟩
      have hqm' : CorePolyTimeFn fqm := ⟨wqm⟩; have hvc' : CorePolyTimeFn fvc := ⟨wvc⟩
      have hrb := ihb hqm' hvc' hpl hbt hpt hu hs hx hub hsb
      have hri := ihi hqm' hvc' hpl hbt hpt (core_fst_of (core_snd_of hrb))
        (core_snd_of (core_snd_of (core_snd_of hrb))) hx
        (fun z => (simProgW_inv W_O (fqm z) (fvc z) (fpl z) (fbt z) (fpt z) b _ _ _ (hub z) (hsb z)).2.1)
        (fun z => (simProgW_inv W_O (fqm z) (fvc z) (fpl z) (fbt z) (fpt z) b _ _ _ (hub z) (hsb z)).2.2.1)
      have hqm1 := core_comp hqm' core_fst; have hvc1 := core_comp hvc' core_fst
      have hpl1 := core_comp hpl core_fst; have hbt1 := core_comp hbt core_fst
      have hpt1 := core_comp hpt core_fst; have hx1 := core_comp hx core_fst
      have hrb1 := core_comp hrb core_fst
      have hk1 := core_fst_of core_snd; have hst := core_snd_of core_snd
      have htakeQ := core_takeUnary hqm1 (core_fst_of (core_snd_of hst))
      have htakeS := core_takeUnary (core_const [true, true])
        (core_snd_of (core_snd_of (core_snd_of hst)))
      have hsCall := ihs hqm1 hvc1 hpl1 hbt1 hpt1 htakeQ htakeS
        (core_pair hx1 (core_fst_of hst))
        (fun p => by rw [takeUnary_eq, List.length_take]; exact Nat.min_le_left _ _)
        (fun p => by rw [takeUnary_eq, List.length_take]; exact Nat.min_le_left _ _)
      let stepCap (z kW st : Word) : Word :=
        if simOk st && lenLtW kW (simVal (simProgW W_O (fqm z) (fvc z) (fpl z) (fbt z) (fpt z)
            b (fu z) (fs z) (fx z))) then
          simProgW W_O (fqm z) (fvc z) (fpl z) (fbt z) (fpt z) s
            (takeUnary (fqm z) (simUsedQ st))
            (takeUnary [true, true] (simSign st))
            (pairWord (fx z) (simVal st))
        else st
      have hstepCap : CorePolyTimeFn (fun p =>
          stepCap (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
        core_iteBool
          (core_andBit (core_headD_false (core_fst_of (core_snd_of (core_snd_of hst))))
            (core_lenLt hk1 (core_fst_of hrb1)))
          hsCall hst
      have hfoldCap := core_boundedIndexFold (stepFn := stepCap) hqm' hri hstepCap
        (fun z _ st => (simVal st).length ≤ (fvc z).length ∧
          (simUsedQ st).length ≤ (fqm z).length ∧ (simSign st).length ≤ 2 ∧
          st = mkSimSt (simVal st) (simUsedQ st) (simOk st) (simSign st))
        (2 * wvc.coeff + 2 * wqm.coeff + 10) (max wvc.deg wqm.deg)
        (fun z => simProgW_inv W_O (fqm z) (fvc z) (fpl z) (fbt z) (fpt z) i _ _ _
          (simProgW_inv W_O (fqm z) (fvc z) (fpl z) (fbt z) (fpt z) b _ _ _ (hub z) (hsb z)).2.1
          (simProgW_inv W_O (fqm z) (fvc z) (fpl z) (fbt z) (fpt z) b _ _ _ (hub z) (hsb z)).2.2.1)
        (fun z k st _ hinv => by
          dsimp only [stepCap]; split_ifs
          · exact simProgW_inv W_O (fqm z) (fvc z) (fpl z) (fbt z) (fpt z) s _ _ _
              (by rw [takeUnary_eq, List.length_take]; exact Nat.min_le_left _ _)
              (by rw [takeUnary_eq, List.length_take]; exact Nat.min_le_left _ _)
          · exact hinv)
        (fun z _ st ⟨hv, hq, hsg, hmk⟩ => by
          rw [hmk]; unfold mkSimSt
          simp only [pairWord_length, List.length_singleton]
          have h1 : 1 ≤ z.length + 1 := Nat.succ_pos _
          have hvcL := (wvc.toPolyWitness.len_le z).trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 (le_max_left wvc.deg wqm.deg)))
          have hqmL := (wqm.toPolyWitness.len_le z).trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 (le_max_right wvc.deg wqm.deg)))
          have hpow1 : 1 ≤ (z.length + 1) ^ max wvc.deg wqm.deg := Nat.one_le_pow _ _ h1
          have hadd : (2 * wvc.coeff + 2 * wqm.coeff + 10) * (z.length + 1) ^ max wvc.deg wqm.deg =
              2 * (wvc.coeff * (z.length + 1) ^ max wvc.deg wqm.deg) +
              2 * (wqm.coeff * (z.length + 1) ^ max wvc.deg wqm.deg) +
              10 * (z.length + 1) ^ max wvc.deg wqm.deg := by ring
          omega)
      have hfoldEq : CorePolyTimeFn (fun z =>
          (List.range (fqm z).length).foldl
            (fun st k =>
              let kW := List.replicate k true
              if simOk st && lenLtW kW (simVal (simProgW W_O (fqm z) (fvc z) (fpl z) (fbt z) (fpt z)
                  b (fu z) (fs z) (fx z))) then
                simProgW W_O (fqm z) (fvc z) (fpl z) (fbt z) (fpt z) s (simUsedQ st) (simSign st)
                  (pairWord (fx z) (simVal st))
              else st)
            (simProgW W_O (fqm z) (fvc z) (fpl z) (fbt z) (fpt z) i
              (simUsedQ (simProgW W_O (fqm z) (fvc z) (fpl z) (fbt z) (fpt z) b (fu z) (fs z) (fx z)))
              (simSign (simProgW W_O (fqm z) (fvc z) (fpl z) (fbt z) (fpt z) b (fu z) (fs z) (fx z)))
              (fx z))) :=
        hfoldCap.of_eq fun z => by
          let initSt := simProgW W_O (fqm z) (fvc z) (fpl z) (fbt z) (fpt z) i
            (simUsedQ (simProgW W_O (fqm z) (fvc z) (fpl z) (fbt z) (fpt z) b (fu z) (fs z) (fx z)))
            (simSign (simProgW W_O (fqm z) (fvc z) (fpl z) (fbt z) (fpt z) b (fu z) (fs z) (fx z)))
            (fx z)
          let stepRaw (st : Word) (k : ℕ) : Word :=
            let kW := List.replicate k true
            if simOk st && lenLtW kW (simVal (simProgW W_O (fqm z) (fvc z) (fpl z) (fbt z) (fpt z)
                b (fu z) (fs z) (fx z))) then
              simProgW W_O (fqm z) (fvc z) (fpl z) (fbt z) (fpt z) s (simUsedQ st) (simSign st)
                (pairWord (fx z) (simVal st))
            else st
          have hgen : ∀ m,
              (List.range m).foldl (fun st k => stepCap z (List.replicate k true) st) initSt =
              (List.range m).foldl stepRaw initSt ∧
              (simUsedQ ((List.range m).foldl (fun st k => stepCap z (List.replicate k true) st) initSt)).length ≤
                (fqm z).length ∧
              (simSign ((List.range m).foldl
                (fun st k => stepCap z (List.replicate k true) st) initSt)).length ≤ 2 := by
            intro m; induction m with
            | zero =>
              have hbI := simProgW_inv W_O (fqm z) (fvc z) (fpl z) (fbt z) (fpt z)
                b (fu z) (fs z) (fx z) (hub z) (hsb z)
              have hi := simProgW_inv W_O (fqm z) (fvc z) (fpl z) (fbt z) (fpt z) i
                (simUsedQ (simProgW W_O (fqm z) (fvc z) (fpl z) (fbt z) (fpt z) b (fu z) (fs z) (fx z)))
                (simSign (simProgW W_O (fqm z) (fvc z) (fpl z) (fbt z) (fpt z) b (fu z) (fs z) (fx z)))
                (fx z) hbI.2.1 hbI.2.2.1
              exact ⟨rfl, hi.2.1, hi.2.2.1⟩
            | succ m ihm =>
              obtain ⟨heqm, hqmL, hsmL⟩ := ihm
              rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
                List.foldl_append, List.foldl_cons, List.foldl_nil, ← heqm]
              set st0 := (List.range m).foldl (fun st k => stepCap z (List.replicate k true) st) initSt
              dsimp only [stepCap, stepRaw]
              have ht1 : takeUnary (fqm z) (simUsedQ st0) = simUsedQ st0 := by
                rw [takeUnary_eq, List.take_of_length_le hqmL]
              have ht2 : takeUnary [true, true] (simSign st0) = simSign st0 := by
                rw [takeUnary_eq, List.length_cons, List.length_cons, List.length_nil,
                  List.take_of_length_le hsmL]
              rw [ht1, ht2]
              split_ifs
              · have hsI := simProgW_inv W_O (fqm z) (fvc z) (fpl z) (fbt z) (fpt z) s
                  (simUsedQ st0) (simSign st0) (pairWord (fx z) (simVal st0)) hqmL hsmL
                exact ⟨rfl, hsI.2.1, hsI.2.2.1⟩
              · exact ⟨rfl, hqmL, hsmL⟩
          exact (hgen (fqm z).length).1
      exact core_iteBool
        (core_andBit (core_headD_false (core_fst_of (core_snd_of (core_snd_of hrb))))
          (core_unaryLe (core_fst_of hrb) hqm'))
        hfoldEq
        (core_mkSimSt (core_const []) (core_fst_of (core_snd_of hrb))
          (core_const [false]) (core_const [false, false]))
  | query arg ih =>
      intro fqm fvc fpl fbt fpt fu fs fx hqm hvc hpl hbt hpt hu hs hx hub hsb
      have hra := ih hqm hvc hpl hbt hpt hu hs hx hub hsb
      have hidx := core_fst_of (core_snd_of hra)
      have hans := core_headD_false (core_dropUnary hidx hbt)
      have hpay := core_takeUnary hpl (core_dropUnary (core_btUnaryMul hidx hpl) hpt)
      have hsgn := core_mulSignW (core_snd_of (core_snd_of (core_snd_of hra)))
        (core_slotPayloadSignW W_O (core_fst_of hra) hans hpay)
      exact core_iteBool
        (core_andBit
          (core_andBit (core_headD_false (core_fst_of (core_snd_of (core_snd_of hra))))
            (core_lenLt hidx hqm))
          (core_unaryLe (core_fst_of hra) hqm))
        (core_capSimSt hvc hans (core_consBit_of hidx true) (core_const [true]) hsgn)
        (core_mkSimSt (core_const []) hidx (core_const [false]) (core_const [false, false]))

/-- Pure answer-only simulator `simPure` depending ONLY on `bTape` (completely independent of
payloads `pTape`!), returning `(val, endIdx, ok, issuedQueries)`. -/
def simPure (Qmax valCap : ℕ) (bTape : Word) :
    OracleProg → ℕ → Word → Word × ℕ × Bool × List Word
  | .const w, idx, _ => if w.length ≤ valCap then (w, idx, true, []) else ([], idx, false, [])
  | .id, idx, x => if x.length ≤ valCap then (x, idx, true, []) else ([], idx, false, [])
  | .cons b p, idx, x =>
      let (v, i, ok, qs) := simPure Qmax valCap bTape p idx x
      if ok && (b :: v).length ≤ valCap then (b :: v, i, true, qs) else ([], i, false, qs)
  | .isNil p, idx, x =>
      let (v, i, ok, qs) := simPure Qmax valCap bTape p idx x
      if ok && 1 ≤ valCap then ([v.isEmpty], i, true, qs) else ([], i, false, qs)
  | .head p, idx, x =>
      let (v, i, ok, qs) := simPure Qmax valCap bTape p idx x
      if ok && 1 ≤ valCap then ([v.headD false], i, true, qs) else ([], i, false, qs)
  | .tail p, idx, x =>
      let (v, i, ok, qs) := simPure Qmax valCap bTape p idx x
      if ok && v.tail.length ≤ valCap then (v.tail, i, true, qs) else ([], i, false, qs)
  | .lenUnary p, idx, x =>
      let (v, i, ok, qs) := simPure Qmax valCap bTape p idx x
      if ok && v.length ≤ valCap then (List.replicate v.length true, i, true, qs) else ([], i, false, qs)
  | .append p q, idx, x =>
      let (vp, ip, okp, qsp) := simPure Qmax valCap bTape p idx x
      if okp then
        let (vq, iq, okq, qsq) := simPure Qmax valCap bTape q ip x
        if okq && (vp ++ vq).length ≤ valCap then (vp ++ vq, iq, true, qsp ++ qsq)
        else ([], iq, false, qsp ++ qsq)
      else ([], ip, false, qsp)
  | .pair p q, idx, x =>
      let (vp, ip, okp, qsp) := simPure Qmax valCap bTape p idx x
      if okp then
        let (vq, iq, okq, qsq) := simPure Qmax valCap bTape q ip x
        if okq && (pairWord vp vq).length ≤ valCap then (pairWord vp vq, iq, true, qsp ++ qsq)
        else ([], iq, false, qsp ++ qsq)
      else ([], ip, false, qsp)
  | .fst p, idx, x =>
      let (v, i, ok, qs) := simPure Qmax valCap bTape p idx x
      if ok && (fstWord v).length ≤ valCap then (fstWord v, i, true, qs) else ([], i, false, qs)
  | .snd p, idx, x =>
      let (v, i, ok, qs) := simPure Qmax valCap bTape p idx x
      if ok && (sndWord v).length ≤ valCap then (sndWord v, i, true, qs) else ([], i, false, qs)
  | .isPair p, idx, x =>
      let (v, i, ok, qs) := simPure Qmax valCap bTape p idx x
      if ok && 1 ≤ valCap then ([isPairWord v], i, true, qs) else ([], i, false, qs)
  | .eqWord p q, idx, x =>
      let (vp, ip, okp, qsp) := simPure Qmax valCap bTape p idx x
      if okp then
        let (vq, iq, okq, qsq) := simPure Qmax valCap bTape q ip x
        if okq && 1 ≤ valCap then ([vp == vq], iq, true, qsp ++ qsq) else ([], iq, false, qsp ++ qsq)
      else ([], ip, false, qsp)
  | .ltWord p q, idx, x =>
      let (vp, ip, okp, qsp) := simPure Qmax valCap bTape p idx x
      if okp then
        let (vq, iq, okq, qsq) := simPure Qmax valCap bTape q ip x
        if okq && 1 ≤ valCap then ([wordLt vp vq], iq, true, qsp ++ qsq) else ([], iq, false, qsp ++ qsq)
      else ([], ip, false, qsp)
  | .lenLe p q, idx, x =>
      let (vp, ip, okp, qsp) := simPure Qmax valCap bTape p idx x
      if okp then
        let (vq, iq, okq, qsq) := simPure Qmax valCap bTape q ip x
        if okq && 1 ≤ valCap then ([decide (vp.length ≤ vq.length)], iq, true, qsp ++ qsq)
        else ([], iq, false, qsp ++ qsq)
      else ([], ip, false, qsp)
  | .notB p, idx, x =>
      let (v, i, ok, qs) := simPure Qmax valCap bTape p idx x
      if ok && 1 ≤ valCap then ([!(wordToBool v)], i, true, qs) else ([], i, false, qs)
  | .andB p q, idx, x =>
      let (vp, ip, okp, qsp) := simPure Qmax valCap bTape p idx x
      if okp then
        let (vq, iq, okq, qsq) := simPure Qmax valCap bTape q ip x
        if okq && 1 ≤ valCap then ([wordToBool vp && wordToBool vq], iq, true, qsp ++ qsq)
        else ([], iq, false, qsp ++ qsq)
      else ([], ip, false, qsp)
  | .binInc p, idx, x =>
      let (v, i, ok, qs) := simPure Qmax valCap bTape p idx x
      if ok && (natToBits (bitsToNat v + 1)).length ≤ valCap then
        (natToBits (bitsToNat v + 1), i, true, qs)
      else ([], i, false, qs)
  | .binDec p, idx, x =>
      let (v, i, ok, qs) := simPure Qmax valCap bTape p idx x
      if ok && (natToBits (bitsToNat v - 1)).length ≤ valCap then
        (natToBits (bitsToNat v - 1), i, true, qs)
      else ([], i, false, qs)
  | .binMidUp p q, idx, x =>
      let (vp, ip, okp, qsp) := simPure Qmax valCap bTape p idx x
      if okp then
        let (vq, iq, okq, qsq) := simPure Qmax valCap bTape q ip x
        if okq && (natToBits ((bitsToNat vp + bitsToNat vq + 1) / 2)).length ≤ valCap then
          (natToBits ((bitsToNat vp + bitsToNat vq + 1) / 2), iq, true, qsp ++ qsq)
        else ([], iq, false, qsp ++ qsq)
      else ([], ip, false, qsp)
  | .lenLeExp c b t, idx, x =>
      let (vb, ib, okb, qsb) := simPure Qmax valCap bTape b idx x
      if okb then
        let (vt, it, okt, qst) := simPure Qmax valCap bTape t ib x
        if okt && 1 ≤ valCap then
          ([decide (vt.length ≤ 2 ^ (c * vb.length + c))], it, true, qsb ++ qst)
        else ([], it, false, qsb ++ qst)
      else ([], ib, false, qsb)
  | .comp g f, idx, x =>
      let (vf, if_, okf, qsf) := simPure Qmax valCap bTape f idx x
      if okf then
        let (vg, ig, okg, qsg) := simPure Qmax valCap bTape g if_ vf
        (vg, ig, okg, qsf ++ qsg)
      else ([], if_, false, qsf)
  | .ite c t e, idx, x =>
      let (vc, ic, okc, qsc) := simPure Qmax valCap bTape c idx x
      if okc then
        if wordToBool vc then
          let (vt, it, okt, qst) := simPure Qmax valCap bTape t ic x
          (vt, it, okt, qsc ++ qst)
        else
          let (ve, ie, oke, qse) := simPure Qmax valCap bTape e ic x
          (ve, ie, oke, qsc ++ qse)
      else ([], ic, false, qsc)
  | .iter b i s, idx, x =>
      let (vb, ib, okb, qsb) := simPure Qmax valCap bTape b idx x
      if okb && vb.length ≤ Qmax then
        let (vi, ii, oki, qsi) := simPure Qmax valCap bTape i ib x
        (List.range Qmax).foldl
          (fun acc k =>
            if acc.2.2.1 && k < vb.length then
              let (vs, is_, oks, qss) := simPure Qmax valCap bTape s acc.2.1 (pairWord x acc.1)
              (vs, is_, oks, acc.2.2.2 ++ qss)
            else acc)
          (vi, ii, oki, qsb ++ qsi)
      else ([], ib, false, qsb)
  | .query arg, idx, x =>
      let (va, ia, oka, qsa) := simPure Qmax valCap bTape arg idx x
      if oka && ia < Qmax && va.length ≤ Qmax then
        let ans := (bTape.drop ia).headD false
        if 1 ≤ valCap then ([ans], ia + 1, true, qsa ++ [va])
        else ([], ia + 1, false, qsa ++ [va])
      else ([], ia, false, qsa)

/-- Product of `decUnitSign (slotPayloadSignW ...)` across a query list `qs` starting at slot `idx`. -/
def queryProdSign (W_O : ClockedGapPMachine) (pLen : ℕ) (bTape pTape : Word)
    (idx : ℕ) : List Word → ℤ
  | [] => 1
  | q :: qs =>
      let ans := (bTape.drop idx).headD false
      let pay := (pTape.drop (idx * pLen)).take pLen
      decUnitSign (slotPayloadSignW W_O q ans pay) * queryProdSign W_O pLen bTape pTape (idx + 1) qs

private theorem queryProdSign_append (W_O : ClockedGapPMachine) (pLen : ℕ) (bTape pTape : Word)
    (idx : ℕ) (qs₁ qs₂ : List Word) :
    queryProdSign W_O pLen bTape pTape idx (qs₁ ++ qs₂) =
      queryProdSign W_O pLen bTape pTape idx qs₁ *
      queryProdSign W_O pLen bTape pTape (idx + qs₁.length) qs₂ := by
  induction qs₁ generalizing idx with
  | nil => simp [queryProdSign]
  | cons q qs ih =>
    simp only [List.cons_append, queryProdSign, List.length_cons]
    rw [ih (idx + 1), mul_assoc, show idx + 1 + qs.length = idx + (qs.length + 1) by omega]

/-- **Exact Factorization Theorem (`simProgW_eq_simPure`):**
For EVERY `OracleProg`, `simProgW` produces the exact `(val, usedQ, ok)` computed by the
payload-independent `simPure`, and when `ok = true`, its accumulated sign equals
`initSign * queryProdSign ... qs` (and every query in `qs` has length `≤ Qmax` and
`endIdx = idx + qs.length ≤ Qmax`)! -/
theorem simProgW_eq_simPure (W_O : ClockedGapPMachine) (Qmax valCap pLen : ℕ)
    (bTape pTape : Word) (prog : OracleProg) :
    ∀ (idx : ℕ) (sign x : Word),
      (sign = [true, true] ∨ sign = [false, true] ∨ sign = [false, false]) →
      let r := simProgW W_O (List.replicate Qmax true) (List.replicate valCap true)
        (List.replicate pLen true) bTape pTape prog (List.replicate idx true) sign x
      let p := simPure Qmax valCap bTape prog idx x
      simVal r = p.1 ∧
      simUsedQ r = List.replicate p.2.1 true ∧
      simOk r = p.2.2.1 ∧
      (simSign r = [true, true] ∨ simSign r = [false, true] ∨ simSign r = [false, false]) ∧
      p.2.1 = idx + p.2.2.2.length ∧
      (∀ q ∈ p.2.2.2, q.length ≤ Qmax) ∧
      (p.2.2.1 = true → decUnitSign (simSign r) =
        decUnitSign sign * queryProdSign W_O pLen bTape pTape idx p.2.2.2) := by
  have hcap_lem : ∀ (idx_init : ℕ) (sign_init : Word) (v : Word) (j : ℕ) (ok : Bool) (s : Word)
      (qs : List Word)
      (_ : s = [true, true] ∨ s = [false, true] ∨ s = [false, false])
      (_ : ok = true → decUnitSign s = decUnitSign sign_init * queryProdSign W_O pLen bTape pTape idx_init qs),
      let r := capSimSt (List.replicate valCap true) v (List.replicate j true) ok s
      let res := if ok && v.length ≤ valCap then (v, j, true, qs) else ([], j, false, qs)
      simVal r = res.1 ∧ simUsedQ r = List.replicate res.2.1 true ∧ simOk r = res.2.2.1 ∧
      (simSign r = [true, true] ∨ simSign r = [false, true] ∨ simSign r = [false, false]) ∧
      (res.2.2.1 = true → decUnitSign (simSign r) =
        decUnitSign sign_init * queryProdSign W_O pLen bTape pTape idx_init res.2.2.2) := by
    intro idx_init sign_init v j ok s qs hs hdec
    unfold capSimSt
    rw [unaryLe_eq, List.length_replicate]
    cases hc : (ok && decide (v.length ≤ valCap))
    · simp only [Bool.false_eq_true, ↓reduceIte, simVal_mk, simUsedQ_mk, simOk_mk, simSign_mk]
      exact ⟨trivial, trivial, trivial, Or.inr (Or.inr trivial), fun h => by cases h⟩
    · have hc' : (ok && decide (v.length ≤ valCap)) = true := hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
      simp only [↓reduceIte, simVal_mk, simUsedQ_mk, simOk_mk, simSign_mk]
      exact ⟨trivial, trivial, trivial, hs, fun _ => hdec hc'.1⟩
  induction prog with
  | const w =>
      intro idx sign x hs
      obtain ⟨h1, h2, h3, h4, h5⟩ := hcap_lem idx sign w idx true sign [] hs (by simp [queryProdSign])
      simp only [Bool.true_and, decide_eq_true_eq] at h1 h2 h3 h5
      dsimp only [simProgW, simPure]
      exact ⟨h1, h2, h3, h4, by split_ifs <;> simp, by split_ifs <;> simp, h5⟩
  | id =>
      intro idx sign x hs
      obtain ⟨h1, h2, h3, h4, h5⟩ := hcap_lem idx sign x idx true sign [] hs (by simp [queryProdSign])
      simp only [Bool.true_and, decide_eq_true_eq] at h1 h2 h3 h5
      dsimp only [simProgW, simPure]
      exact ⟨h1, h2, h3, h4, by split_ifs <;> simp, by split_ifs <;> simp, h5⟩
  | lenUnary p ih =>
      intro idx sign x hs; obtain ⟨hv, hq, hok, hsu, hlen, hql, hdec⟩ := ih idx sign x hs
      dsimp only [simProgW, simPure]; rw [hv, hq, hok]; set sp := simPure Qmax valCap bTape p idx x
      have hc := hcap_lem idx sign (List.replicate sp.1.length true) sp.2.1 sp.2.2.1 _ sp.2.2.2 hsu hdec
      simp only [List.length_replicate] at hc
      exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, by split_ifs <;> exact hlen, by split_ifs <;> exact hql, hc.2.2.2.2⟩
  | cons b p ih | isNil p ih | head p ih | tail p ih
  | fst p ih | snd p ih | isPair p ih | notB p ih | binInc p ih | binDec p ih =>
      have hunary : ∀ (idx : ℕ) (sign x v : Word)
          (_ : sign = [true, true] ∨ sign = [false, true] ∨ sign = [false, false]),
          let rp := simProgW W_O (List.replicate Qmax true) (List.replicate valCap true)
            (List.replicate pLen true) bTape pTape p (List.replicate idx true) sign x
          let sp := simPure Qmax valCap bTape p idx x
          let r := capSimSt (List.replicate valCap true) v (List.replicate sp.2.1 true) sp.2.2.1 (simSign rp)
          let res := if sp.2.2.1 && v.length ≤ valCap then (v, sp.2.1, true, sp.2.2.2)
            else ([], sp.2.1, false, sp.2.2.2)
          simVal r = res.1 ∧ simUsedQ r = List.replicate res.2.1 true ∧ simOk r = res.2.2.1 ∧
          (simSign r = [true, true] ∨ simSign r = [false, true] ∨ simSign r = [false, false]) ∧
          res.2.1 = idx + res.2.2.2.length ∧ (∀ u ∈ res.2.2.2, u.length ≤ Qmax) ∧
          (res.2.2.1 = true → decUnitSign (simSign r) =
            decUnitSign sign * queryProdSign W_O pLen bTape pTape idx res.2.2.2) := by
        intro idx sign x v hs; obtain ⟨_, _, _, hsu, hlen, hql, hdec⟩ := ih idx sign x hs
        have hc := hcap_lem idx sign v (simPure Qmax valCap bTape p idx x).2.1
          (simPure Qmax valCap bTape p idx x).2.2.1 _ (simPure Qmax valCap bTape p idx x).2.2.2 hsu hdec
        exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, by split_ifs <;> exact hlen, by split_ifs <;> exact hql, hc.2.2.2.2⟩
      intro idx sign x hs; obtain ⟨hv, hq, hok, _, _, _, _⟩ := ih idx sign x hs
      dsimp only [simProgW, simPure]; rw [hv, hq, hok]
      try rw [binIncW_eq]
      try rw [binDecW_eq]
      exact hunary idx sign x _ hs
  | append p q ihp ihq | pair p q ihp ihq | eqWord p q ihp ihq | ltWord p q ihp ihq
  | lenLe p q ihp ihq | andB p q ihp ihq | binMidUp p q ihp ihq | lenLeExp _ p q ihp ihq =>
      have hbin : ∀ (idx : ℕ) (sign x : Word) (v : Word)
          (_ : sign = [true, true] ∨ sign = [false, true] ∨ sign = [false, false]),
          let rp := simProgW W_O (List.replicate Qmax true) (List.replicate valCap true)
            (List.replicate pLen true) bTape pTape p (List.replicate idx true) sign x
          let sp := simPure Qmax valCap bTape p idx x
          let rq := simProgW W_O (List.replicate Qmax true) (List.replicate valCap true)
            (List.replicate pLen true) bTape pTape q (List.replicate sp.2.1 true) (simSign rp) x
          let sq := simPure Qmax valCap bTape q sp.2.1 x
          let r := if sp.2.2.1 then capSimSt (List.replicate valCap true) v
            (List.replicate sq.2.1 true) sq.2.2.1 (simSign rq)
            else mkSimSt [] (List.replicate sp.2.1 true) false [false, false]
          let res := if sp.2.2.1 then (if sq.2.2.1 && v.length ≤ valCap then
            (v, sq.2.1, true, sp.2.2.2 ++ sq.2.2.2) else ([], sq.2.1, false, sp.2.2.2 ++ sq.2.2.2))
            else ([], sp.2.1, false, sp.2.2.2)
          simVal r = res.1 ∧ simUsedQ r = List.replicate res.2.1 true ∧ simOk r = res.2.2.1 ∧
          (simSign r = [true, true] ∨ simSign r = [false, true] ∨ simSign r = [false, false]) ∧
          res.2.1 = idx + res.2.2.2.length ∧ (∀ u ∈ res.2.2.2, u.length ≤ Qmax) ∧
          (res.2.2.1 = true → decUnitSign (simSign r) =
            decUnitSign sign * queryProdSign W_O pLen bTape pTape idx res.2.2.2) := by
        intro idx sign x v hs
        obtain ⟨hvp, hqp, hokp, hsup, hlenp, hqlp, hdecp⟩ := ihp idx sign x hs
        dsimp only
        cases hokv : (simPure Qmax valCap bTape p idx x).2.2.1
        · simp only [Bool.false_eq_true, ↓reduceIte, simVal_mk, simUsedQ_mk, simOk_mk, simSign_mk]
          exact ⟨trivial, trivial, trivial, Or.inr (Or.inr trivial), hlenp, hqlp, fun h => by cases h⟩
        · simp only [↓reduceIte]
          obtain ⟨hvq, hqq, hokq, hsuq, hlenq, hqlq, hdecq⟩ :=
            ihq (simPure Qmax valCap bTape p idx x).2.1 _ x hsup
          have hdec_both : (simPure Qmax valCap bTape q (simPure Qmax valCap bTape p idx x).2.1 x).2.2.1 = true →
              decUnitSign (simSign (simProgW W_O (List.replicate Qmax true) (List.replicate valCap true)
                (List.replicate pLen true) bTape pTape q
                (List.replicate (simPure Qmax valCap bTape p idx x).2.1 true)
                (simSign (simProgW W_O (List.replicate Qmax true) (List.replicate valCap true)
                  (List.replicate pLen true) bTape pTape p (List.replicate idx true) sign x)) x)) =
              decUnitSign sign * queryProdSign W_O pLen bTape pTape idx
                ((simPure Qmax valCap bTape p idx x).2.2.2 ++
                 (simPure Qmax valCap bTape q (simPure Qmax valCap bTape p idx x).2.1 x).2.2.2) := by
            intro hqok; rw [hdecq hqok, hdecp hokv, queryProdSign_append, ← hlenp, mul_assoc]
          have hc := hcap_lem idx sign v
            (simPure Qmax valCap bTape q (simPure Qmax valCap bTape p idx x).2.1 x).2.1
            (simPure Qmax valCap bTape q (simPure Qmax valCap bTape p idx x).2.1 x).2.2.1 _
            ((simPure Qmax valCap bTape p idx x).2.2.2 ++
             (simPure Qmax valCap bTape q (simPure Qmax valCap bTape p idx x).2.1 x).2.2.2) hsuq hdec_both
          have hlen_both : (simPure Qmax valCap bTape q (simPure Qmax valCap bTape p idx x).2.1 x).2.1 =
              idx + ((simPure Qmax valCap bTape p idx x).2.2.2 ++
                (simPure Qmax valCap bTape q (simPure Qmax valCap bTape p idx x).2.1 x).2.2.2).length := by
            rw [hlenq, hlenp, List.length_append, Nat.add_assoc]
          have hql_both : ∀ u ∈ (simPure Qmax valCap bTape p idx x).2.2.2 ++
              (simPure Qmax valCap bTape q (simPure Qmax valCap bTape p idx x).2.1 x).2.2.2,
              u.length ≤ Qmax := fun u hu => by
            rcases List.mem_append.mp hu with hp' | hq' <;> [exact hqlp u hp'; exact hqlq u hq']
          exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, by split_ifs <;> exact hlen_both,
            by split_ifs <;> exact hql_both, hc.2.2.2.2⟩
      intro idx sign x hs
      obtain ⟨hvp, hqp, hokp, hsup, _, _, _⟩ := ihp idx sign x hs
      obtain ⟨hvq, hqq, hokq, _, _, _, _⟩ :=
        ihq (simPure Qmax valCap bTape p idx x).2.1 _ x hsup
      dsimp only [simProgW, simPure]
      rw [hokp, hvp, hqp]
      try rw [hvq]
      try rw [hqq]
      try rw [hokq]
      try rw [wordLtW_eq]
      try rw [unaryLe_eq]
      try rw [binMidUpW_eq]
      try rw [lenLeExpW_eq]
      exact hbin idx sign x _ hs
  | comp g f ihg ihf =>
      intro idx sign x hs
      obtain ⟨hvf, hqf, hokf, hsuf, hlenf, hqlf, hdecf⟩ := ihf idx sign x hs
      dsimp only [simProgW, simPure]; rw [hokf]
      cases hokv : (simPure Qmax valCap bTape f idx x).2.2.1
      · simp only [Bool.false_eq_true, ↓reduceIte, simVal_mk, simUsedQ_mk, simOk_mk, simSign_mk]
        exact ⟨trivial, hqf, trivial, Or.inr (Or.inr trivial), hlenf, hqlf, fun h => by cases h⟩
      · simp only [↓reduceIte]; rw [hqf, hvf]
        obtain ⟨hvg, hqg, hokg, hsug, hleng, hqlg, hdecg⟩ :=
          ihg (simPure Qmax valCap bTape f idx x).2.1 _ (simPure Qmax valCap bTape f idx x).1 hsuf
        refine ⟨hvg, hqg, hokg, hsug, by rw [hleng, hlenf, List.length_append, Nat.add_assoc],
          fun u hu => by rcases List.mem_append.mp hu with hf' | hg' <;> [exact hqlf u hf'; exact hqlg u hg'],
          fun hok => by rw [hdecg hok, hdecf hokv, queryProdSign_append, ← hlenf, mul_assoc]⟩
  | ite c t e ihc iht ihe =>
      intro idx sign x hs
      obtain ⟨hvc, hqc, hokc, hsuc, hlenc, hqlc, hdecc⟩ := ihc idx sign x hs
      dsimp only [simProgW, simPure]; rw [hokc]
      cases hokv : (simPure Qmax valCap bTape c idx x).2.2.1
      · simp only [Bool.false_eq_true, ↓reduceIte, simVal_mk, simUsedQ_mk, simOk_mk, simSign_mk]
        exact ⟨trivial, hqc, trivial, Or.inr (Or.inr trivial), hlenc, hqlc, fun h => by cases h⟩
      · simp only [↓reduceIte]; rw [hqc, hvc]
        cases hcond : wordToBool (simPure Qmax valCap bTape c idx x).1
        · simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hve, hqe, hoke, hsue, hlene, hqle, hdece⟩ :=
            ihe (simPure Qmax valCap bTape c idx x).2.1 _ x hsuc
          refine ⟨hve, hqe, hoke, hsue, by rw [hlene, hlenc, List.length_append, Nat.add_assoc],
            fun u hu => by rcases List.mem_append.mp hu with hc' | he' <;> [exact hqlc u hc'; exact hqle u he'],
            fun hok => by rw [hdece hok, hdecc hokv, queryProdSign_append, ← hlenc, mul_assoc]⟩
        · simp only [↓reduceIte]
          obtain ⟨hvt, hqt, hokt, hsut, hlent, hqlt, hdect⟩ :=
            iht (simPure Qmax valCap bTape c idx x).2.1 _ x hsuc
          refine ⟨hvt, hqt, hokt, hsut, by rw [hlent, hlenc, List.length_append, Nat.add_assoc],
            fun u hu => by rcases List.mem_append.mp hu with hc' | ht' <;> [exact hqlc u hc'; exact hqlt u ht'],
            fun hok => by rw [hdect hok, hdecc hokv, queryProdSign_append, ← hlenc, mul_assoc]⟩
  | iter b i s ihb ihi ihs =>
      intro idx sign x hs
      obtain ⟨hvb, hqb, hokb, hsub, hlenb, hqlb, hdecb⟩ := ihb idx sign x hs
      dsimp only [simProgW, simPure]
      rw [hokb, hvb, unaryLe_eq, List.length_replicate]
      cases hcond : ((simPure Qmax valCap bTape b idx x).2.2.1 &&
          decide ((simPure Qmax valCap bTape b idx x).1.length ≤ Qmax))
      · simp only [Bool.false_eq_true, ↓reduceIte, simVal_mk, simUsedQ_mk, simOk_mk, simSign_mk]
        exact ⟨trivial, hqb, trivial, Or.inr (Or.inr trivial), hlenb, hqlb, fun h => by cases h⟩
      · have hcond' : ((simPure Qmax valCap bTape b idx x).2.2.1 &&
            decide ((simPure Qmax valCap bTape b idx x).1.length ≤ Qmax)) = true := hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond'
        simp only [↓reduceIte]; rw [hqb]
        obtain ⟨hvi, hqi, hoki, hsui, hleni, hqli, hdeci⟩ :=
          ihi (simPure Qmax valCap bTape b idx x).2.1 _ x hsub
        have hloop : ∀ m,
            let r := (List.range m).foldl (fun st k =>
              let kW := List.replicate k true
              if simOk st && lenLtW kW (simPure Qmax valCap bTape b idx x).1 then
                simProgW W_O (List.replicate Qmax true) (List.replicate valCap true)
                  (List.replicate pLen true) bTape pTape s (simUsedQ st) (simSign st)
                  (pairWord x (simVal st))
              else st)
              (simProgW W_O (List.replicate Qmax true) (List.replicate valCap true)
                (List.replicate pLen true) bTape pTape i
                (List.replicate (simPure Qmax valCap bTape b idx x).2.1 true)
                (simSign (simProgW W_O (List.replicate Qmax true) (List.replicate valCap true)
                  (List.replicate pLen true) bTape pTape b (List.replicate idx true) sign x)) x)
            let p := (List.range m).foldl (fun acc k =>
              if acc.2.2.1 && k < (simPure Qmax valCap bTape b idx x).1.length then
                let (vs, is_, oks, qss) := simPure Qmax valCap bTape s acc.2.1 (pairWord x acc.1)
                (vs, is_, oks, acc.2.2.2 ++ qss)
              else acc)
              ((simPure Qmax valCap bTape i (simPure Qmax valCap bTape b idx x).2.1 x).1,
               (simPure Qmax valCap bTape i (simPure Qmax valCap bTape b idx x).2.1 x).2.1,
               (simPure Qmax valCap bTape i (simPure Qmax valCap bTape b idx x).2.1 x).2.2.1,
               (simPure Qmax valCap bTape b idx x).2.2.2 ++
                 (simPure Qmax valCap bTape i (simPure Qmax valCap bTape b idx x).2.1 x).2.2.2)
            simVal r = p.1 ∧ simUsedQ r = List.replicate p.2.1 true ∧ simOk r = p.2.2.1 ∧
            (simSign r = [true, true] ∨ simSign r = [false, true] ∨ simSign r = [false, false]) ∧
            p.2.1 = idx + p.2.2.2.length ∧ (∀ q ∈ p.2.2.2, q.length ≤ Qmax) ∧
            (p.2.2.1 = true → decUnitSign (simSign r) =
              decUnitSign sign * queryProdSign W_O pLen bTape pTape idx p.2.2.2) := by
          intro m; induction m with
          | zero =>
            dsimp only; simp only [List.range_zero, List.foldl_nil]
            refine ⟨hvi, hqi, hoki, hsui, by rw [hleni, hlenb, List.length_append, Nat.add_assoc],
              fun u hu => by rcases List.mem_append.mp hu with hb' | hi' <;> [exact hqlb u hb'; exact hqli u hi'],
              fun hok => by rw [hdeci hok, hdecb hcond'.1, queryProdSign_append, ← hlenb, mul_assoc]⟩
          | succ m ihm =>
            dsimp only at ihm ⊢
            obtain ⟨hvm, hqm, hokm, hsum, hlenm, hqlm, hdecm⟩ := ihm
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
              List.foldl_append, List.foldl_cons, List.foldl_nil, hokm, lenLtW_eq, List.length_replicate]
            cases hstep : (_ && decide (m < (simPure Qmax valCap bTape b idx x).1.length))
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨hvm, hqm, hokm, hsum, hlenm, hqlm, hdecm⟩
            · have hokm_true := ((Bool.and_eq_true _ _).mp hstep).1
              simp only [↓reduceIte, hqm, hvm]
              obtain ⟨hvs, hqs, hoks, hsus, hlens, hqls, hdecs⟩ := ihs _ _ _ hsum
              refine ⟨hvs, hqs, hoks, hsus,
                by rw [hlens, hlenm, List.length_append, Nat.add_assoc],
                fun u hu => by rcases List.mem_append.mp hu with hm' | hs' <;> [exact hqlm u hm'; exact hqls u hs'],
                fun hok => by rw [hdecs hok, hdecm hokm_true, queryProdSign_append, ← hlenm, mul_assoc]⟩
        exact hloop Qmax
  | query arg ih =>
      intro idx sign x hs
      obtain ⟨hva, hqa, hoka, hsua, hlena, hqla, hdeca⟩ := ih idx sign x hs
      dsimp only [simProgW, simPure]
      rw [hoka, hqa, hva, lenLtW_eq, unaryLe_eq, List.length_replicate, List.length_replicate]
      cases hc : (((simPure Qmax valCap bTape arg idx x).2.2.1 &&
          decide ((simPure Qmax valCap bTape arg idx x).2.1 < Qmax)) &&
          decide ((simPure Qmax valCap bTape arg idx x).1.length ≤ Qmax))
      · simp only [Bool.false_eq_true, ↓reduceIte, simVal_mk, simUsedQ_mk, simOk_mk, simSign_mk]
        exact ⟨trivial, trivial, trivial, Or.inr (Or.inr trivial), hlena, hqla, fun h => by cases h⟩
      · have hc' : (((simPure Qmax valCap bTape arg idx x).2.2.1 &&
            decide ((simPure Qmax valCap bTape arg idx x).2.1 < Qmax)) &&
            decide ((simPure Qmax valCap bTape arg idx x).1.length ≤ Qmax)) = true := hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
        simp only [↓reduceIte]
        have hrep : true :: List.replicate (simPure Qmax valCap bTape arg idx x).2.1 true =
            List.replicate ((simPure Qmax valCap bTape arg idx x).2.1 + 1) true := rfl
        rw [hrep]
        have hpayEq : takeUnary (List.replicate pLen true)
            (dropUnary (btUnaryMul (List.replicate (simPure Qmax valCap bTape arg idx x).2.1 true)
              (List.replicate pLen true)) pTape) =
            (pTape.drop ((simPure Qmax valCap bTape arg idx x).2.1 * pLen)).take pLen := by
          simp [takeUnary_eq, dropUnary_eq, btUnaryMul_len]
        have hansEq : (dropUnary (List.replicate (simPure Qmax valCap bTape arg idx x).2.1 true) bTape).headD false =
            (bTape.drop (simPure Qmax valCap bTape arg idx x).2.1).headD false := by
          simp [dropUnary_eq]
        rw [hpayEq, hansEq]
        let ra := simProgW W_O (List.replicate Qmax true) (List.replicate valCap true)
          (List.replicate pLen true) bTape pTape arg (List.replicate idx true) sign x
        let sa := simPure Qmax valCap bTape arg idx x
        set ans := (bTape.drop sa.2.1).headD false
        set pay := (pTape.drop (sa.2.1 * pLen)).take pLen
        have hsuNew := isUnitSignW_mulSignW hsua (slotPayloadSignW_unit W_O sa.1 ans pay)
        have hdecNew : true = true → decUnitSign (mulSignW (simSign ra) (slotPayloadSignW W_O sa.1 ans pay)) =
            decUnitSign sign * queryProdSign W_O pLen bTape pTape idx (sa.2.2.2 ++ [sa.1]) := by
          intro _
          rw [mulSignW_decUnitSign hsua (slotPayloadSignW_unit W_O sa.1 ans pay),
            hdeca hc'.1.1, queryProdSign_append]
          dsimp only [sa] at hlena ⊢
          rw [← hlena]
          simp only [queryProdSign, mul_one]
          dsimp only [ans, pay, sa]; ring
        have hcap := hcap_lem idx sign [ans] (sa.2.1 + 1) true
          (mulSignW (simSign ra) (slotPayloadSignW W_O sa.1 ans pay)) (sa.2.2.2 ++ [sa.1])
          hsuNew hdecNew
        have hlenN : (simPure Qmax valCap bTape arg idx x).2.1 + 1 =
            idx + ((simPure Qmax valCap bTape arg idx x).2.2.2 ++
              [(simPure Qmax valCap bTape arg idx x).1]).length := by
          rw [hlena, List.length_append, List.length_singleton]; omega
        have hqlN : ∀ u ∈ (simPure Qmax valCap bTape arg idx x).2.2.2 ++
            [(simPure Qmax valCap bTape arg idx x).1], u.length ≤ Qmax := fun u hu => by
          rcases List.mem_append.mp hu with ha' | h1
          · exact hqla u ha'
          · rw [List.mem_singleton.mp h1]; exact hc'.2
        simp only [List.length_singleton, Bool.true_and, decide_eq_true_eq] at hcap
        exact ⟨hcap.1, hcap.2.1, hcap.2.2.1, hcap.2.2.2.1, by split_ifs <;> exact hlenN,
          by split_ifs <;> exact hqlN, hcap.2.2.2.2⟩

private theorem bTape_agree_left {O : Word → Bool} {bTape : Word} {idx : ℕ} {q₁ q₂ : List Word}
    (hb : ∀ j, (hj : j < (q₁ ++ q₂).length) →
      (bTape.drop (idx + j)).headD false = O (GetElem.getElem (q₁ ++ q₂) j hj)) :
    ∀ j, (hj : j < q₁.length) → (bTape.drop (idx + j)).headD false = O (q₁[j]'hj) :=
  fun j hj => by
    have h := hb j (by rw [List.length_append]; omega)
    rwa [List.getElem_append_left hj] at h

private theorem bTape_agree_right {O : Word → Bool} {bTape : Word} {idx : ℕ} {q₁ q₂ : List Word}
    (hb : ∀ j, (hj : j < (q₁ ++ q₂).length) →
      (bTape.drop (idx + j)).headD false = O (GetElem.getElem (q₁ ++ q₂) j hj)) :
    ∀ j, (hj : j < q₂.length) →
      (bTape.drop (idx + q₁.length + j)).headD false = O (q₂[j]'hj) :=
  fun j hj => by
    have h := hb (q₁.length + j) (by rw [List.length_append]; omega)
    rw [Nat.add_assoc]
    simpa [List.getElem_append_right (Nat.le_add_right q₁.length j)] using h

private theorem bTape_agree_of_eq {O : Word → Bool} {bTape : Word} {idx : ℕ} {q₁ q₂ : List Word}
    (heq : q₁ = q₂)
    (hb : ∀ j, (hj : j < q₁.length) → (bTape.drop (idx + j)).headD false = O (GetElem.getElem q₁ j hj)) :
    ∀ j, (hj : j < q₂.length) → (bTape.drop (idx + j)).headD false = O (GetElem.getElem q₂ j hj) := by
  subst heq; exact hb

/-- **Existence (`simPure_of_honest`):** If `bTape` agrees with oracle `O` on all queries issued by
`runProg O prog x` and budgets `Qmax, valCap` cover `(runProg O prog x).steps`, then `simPure`
returns `ok = true` with exact `(r.val, idx + r.queries.length, r.queries)`. -/
theorem simPure_of_honest (O : Word → Bool) (Qmax valCap : ℕ) (bTape : Word) (prog : OracleProg) :
    ∀ (idx : ℕ) (x : Word),
      idx + (runProg O prog x).queries.length ≤ Qmax →
      (runProg O prog x).steps ≤ Qmax →
      x.length + (runProg O prog x).steps ≤ valCap →
      1 ≤ valCap →
      (∀ j : ℕ, (hj : j < (runProg O prog x).queries.length) →
        (bTape.drop (idx + j)).headD false = O ((runProg O prog x).queries[j]'hj)) →
      simPure Qmax valCap bTape prog idx x =
        ((runProg O prog x).val, idx + (runProg O prog x).queries.length, true, (runProg O prog x).queries) := by
  have hv_self : ∀ {q : OracleProg} {x : Word},
      x.length + (runProg O q x).steps ≤ valCap → (runProg O q x).val.length ≤ valCap :=
    fun h => le_trans (runProg_val_length_le O _ _) h
  have hpair_def : ∀ u v, PNP.OracleComplexityClasses.pairWord u v = pairWord u v := fun _ _ => rfl
  induction prog with
  | const w =>
      intro idx x _ _ hvc _ _
      simp only [runProg] at hvc ⊢
      have hw : w.length ≤ valCap := by omega
      simp [simPure, hw]
  | id =>
      intro idx x _ _ hvc _ _
      simp only [runProg] at hvc ⊢
      have hx : x.length ≤ valCap := by omega
      simp [simPure, hx]
  | fst p ih =>
      intro idx x hq hs hvc h1 hb
      have hvle := hv_self hvc
      have hsub := ih idx x (by simpa [runProg] using hq)
        (by simp [runProg] at hs; omega) (by simp [runProg] at hvc; omega) h1
        (by simpa [runProg] using hb)
      simp only [simPure, runProg, hsub] at hvle ⊢
      rw [← unpairWord_eq_oracleUnpairWord] at hvle ⊢
      unfold fstWord
      cases hup : unpairWord (runProg O p x).val with
      | none => simp [hup] at hvle ⊢
      | some ab => rcases ab with ⟨a, b⟩; simp [hup] at hvle; simp [hvle]
  | snd p ih =>
      intro idx x hq hs hvc h1 hb
      have hvle := hv_self hvc
      have hsub := ih idx x (by simpa [runProg] using hq)
        (by simp [runProg] at hs; omega) (by simp [runProg] at hvc; omega) h1
        (by simpa [runProg] using hb)
      simp only [simPure, runProg, hsub] at hvle ⊢
      rw [← unpairWord_eq_oracleUnpairWord] at hvle ⊢
      unfold sndWord
      cases hup : unpairWord (runProg O p x).val with
      | none => simp [hup] at hvle ⊢
      | some ab => rcases ab with ⟨a, b⟩; simp [hup] at hvle; simp [hvle]
  | cons b p ih | isNil p ih | head p ih | tail p ih | lenUnary p ih
  | isPair p ih | notB p ih | binInc p ih | binDec p ih =>
      intro idx x hq hs hvc h1 hb
      have hvle := hv_self hvc
      have hsub := ih idx x (by simpa [runProg] using hq)
        (by simp [runProg] at hs; omega) (by simp [runProg] at hvc; omega) h1
        (by simpa [runProg] using hb)
      simp only [simPure, runProg, hsub] at hvle ⊢
      try rw [← isPairWord_eq_oracleIsPair] at hvle ⊢
      try rw [List.length_replicate] at hvle
      simp only [Bool.true_and, hvle, h1, decide_true, ↓reduceIte]
  | append p q ihp ihq | pair p q ihp ihq | eqWord p q ihp ihq | ltWord p q ihp ihq
  | lenLe p q ihp ihq | andB p q ihp ihq | binMidUp p q ihp ihq | lenLeExp _ p q ihp ihq =>
      intro idx x hq hs hvc h1 hb
      have hvle := hv_self hvc
      simp only [runProg] at hq hs hvc hb hvle ⊢
      have hq' := hq; rw [List.length_append] at hq'
      have hp := ihp idx x (by omega) (by omega) (by omega) h1 (bTape_agree_left hb)
      have hqq := ihq (idx + (runProg O p x).queries.length) x (by omega) (by omega) (by omega) h1
        (bTape_agree_right hb)
      simp only [simPure, hp, hqq, ↓reduceIte, Bool.true_and]
      try rw [hpair_def] at hvle ⊢
      simp only [hvle, h1, decide_true, ↓reduceIte]
      simp only [List.length_append, Nat.add_assoc]
  | comp g f ihg ihf =>
      intro idx x hq hs hvc h1 hb
      simp only [runProg] at hq hs hvc hb ⊢
      have hq' := hq; rw [List.length_append] at hq'
      have hf := ihf idx x (by omega) (by omega) (by omega) h1 (bTape_agree_left hb)
      have hfv := runProg_val_length_le O f x
      have hg := ihg (idx + (runProg O f x).queries.length) (runProg O f x).val
        (by omega) (by omega) (by omega) h1 (bTape_agree_right hb)
      simp only [simPure, hf, hg, ↓reduceIte, List.length_append, Nat.add_assoc]
  | ite c t e ihc iht ihe =>
      intro idx x hq hs hvc h1 hb
      simp only [runProg] at hq hs hvc hb ⊢
      cases hc : wordToBool (runProg O c x).val
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hq hs hvc hb
        have hq' := hq; rw [List.length_append] at hq'
        have hrc := ihc idx x (by omega) (by omega) (by omega) h1 (bTape_agree_left hb)
        have hre := ihe (idx + (runProg O c x).queries.length) x (by omega) (by omega) (by omega) h1
          (bTape_agree_right hb)
        simp only [simPure, hrc, hc, Bool.false_eq_true, ↓reduceIte, hre, List.length_append, Nat.add_assoc]
      · simp only [hc, ↓reduceIte] at hq hs hvc hb
        have hq' := hq; rw [List.length_append] at hq'
        have hrc := ihc idx x (by omega) (by omega) (by omega) h1 (bTape_agree_left hb)
        have hrt := iht (idx + (runProg O c x).queries.length) x (by omega) (by omega) (by omega) h1
          (bTape_agree_right hb)
        simp only [simPure, hrc, hc, ↓reduceIte, hrt, List.length_append, Nat.add_assoc]
  | iter b i s ihb ihi ihs =>
      intro idx x hq hs hvc h1 hb
      simp only [simPure, runProg] at hq hs hvc hb ⊢
      let rb := runProg O b x
      let ri := runProg O i x
      let initAcc : ProgResult := ⟨ri.val, rb.steps + ri.steps + 1, rb.queries ++ ri.queries⟩
      have hrep_steps : ∀ (n : ℕ) (acc : ProgResult),
          acc.steps + n ≤ (runRepeat (runProg O s) x n acc).steps := by
        intro n; induction n with
        | zero => intro acc; simp [runRepeat]
        | succ n ihn =>
          intro acc; simp only [runRepeat, hpair_def]
          have h := ihn ⟨(runProg O s (pairWord x acc.val)).val,
            acc.steps + (runProg O s (pairWord x acc.val)).steps + 2 * x.length + 1,
            acc.queries ++ (runProg O s (pairWord x acc.val)).queries⟩
          dsimp only at h; omega
      have hrep_qpref : ∀ (n : ℕ) (acc : ProgResult),
          ∃ tailQ, (runRepeat (runProg O s) x n acc).queries = acc.queries ++ tailQ := by
        intro n; induction n with
        | zero => intro acc; exact ⟨[], by simp [runRepeat]⟩
        | succ n ihn =>
          intro acc; simp only [runRepeat, hpair_def]
          obtain ⟨tQ, htQ⟩ := ihn ⟨(runProg O s (pairWord x acc.val)).val,
            acc.steps + (runProg O s (pairWord x acc.val)).steps + 2 * x.length + 1,
            acc.queries ++ (runProg O s (pairWord x acc.val)).queries⟩
          exact ⟨(runProg O s (pairWord x acc.val)).queries ++ tQ, by simpa [List.append_assoc] using htQ⟩
      have htot_steps := hrep_steps rb.val.length initAcc
      have hblen_le : rb.val.length ≤ Qmax := by dsimp only [rb, ri, initAcc] at htot_steps hs ⊢; omega
      obtain ⟨tailAll, htailAll⟩ := hrep_qpref rb.val.length initAcc
      have hb_all : ∀ j, (hj : j < (rb.queries ++ (ri.queries ++ tailAll)).length) →
          (bTape.drop (idx + j)).headD false =
            O (GetElem.getElem (rb.queries ++ (ri.queries ++ tailAll)) j hj) := by
        have hqEq : (runRepeat (runProg O s) x rb.val.length initAcc).queries =
            rb.queries ++ (ri.queries ++ tailAll) := by simpa [initAcc, List.append_assoc] using htailAll
        exact bTape_agree_of_eq hqEq hb
      have hrb_sim := ihb idx x (by rw [htailAll] at hq; simp [rb, ri, initAcc] at hq; omega)
        (by dsimp only [rb, ri, initAcc] at htot_steps hs; omega)
        (by dsimp only [rb, ri, initAcc] at htot_steps hvc; omega) h1 (bTape_agree_left hb_all)
      have hri_sim := ihi (idx + rb.queries.length) x
        (by rw [htailAll] at hq; simp [rb, ri, initAcc] at hq ⊢; omega)
        (by dsimp only [rb, ri, initAcc] at htot_steps hs; omega)
        (by dsimp only [rb, ri, initAcc] at htot_steps hvc; omega) h1
        (bTape_agree_left (bTape_agree_right hb_all))
      dsimp only [rb, ri] at hblen_le hri_sim
      simp only [hrb_sim, hblen_le, decide_true, Bool.and_self, ↓reduceIte, hri_sim]
      have hsplit : List.range Qmax =
          List.range rb.val.length ++ (List.range (Qmax - rb.val.length)).map (· + rb.val.length) := by
        have h1' : rb.val.length + (Qmax - rb.val.length) = Qmax := by dsimp only [rb]; omega
        conv_lhs => rw [← h1', List.range_add]
        congr 1; exact List.map_congr_left fun k _ => Nat.add_comm _ _
      rw [hsplit, List.foldl_append]
      have h_inact : ∀ (ks : List ℕ) (acc : Word × ℕ × Bool × List Word),
          (∀ k ∈ ks, rb.val.length ≤ k) →
          ks.foldl (fun acc k =>
            if acc.2.2.1 && k < rb.val.length then
              let (vs, is_, oks, qss) := simPure Qmax valCap bTape s acc.2.1 (pairWord x acc.1)
              (vs, is_, oks, acc.2.2.2 ++ qss)
            else acc) acc = acc := by
        intro ks; induction ks with
        | nil => intro _ _; rfl
        | cons k ks ihk =>
          intro acc hge
          have hnk : ¬ (k < rb.val.length) := by have := hge k List.mem_cons_self; omega
          simp only [List.foldl_cons, hnk, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          exact ihk acc (fun u hu => hge u (List.mem_cons_of_mem k hu))
      rw [h_inact _ _ (fun k hk => by rcases List.mem_map.mp hk with ⟨_, _, rfl⟩; omega)]
      have hact : ∀ (n m : ℕ) (acc : ProgResult), m + n = rb.val.length →
          acc.val.length ≤ x.length + acc.steps →
          idx + (runRepeat (runProg O s) x n acc).queries.length ≤ Qmax →
          (runRepeat (runProg O s) x n acc).steps ≤ Qmax →
          x.length + (runRepeat (runProg O s) x n acc).steps ≤ valCap →
          (∀ j, (hj : j < (runRepeat (runProg O s) x n acc).queries.length) →
            (bTape.drop (idx + j)).headD false = O ((runRepeat (runProg O s) x n acc).queries[j]'hj)) →
          ((List.range n).map (· + m)).foldl
            (fun st k =>
              if st.2.2.1 && k < rb.val.length then
                let (vs, is_, oks, qss) := simPure Qmax valCap bTape s st.2.1 (pairWord x st.1)
                (vs, is_, oks, st.2.2.2 ++ qss)
              else st)
            (acc.val, idx + acc.queries.length, true, acc.queries) =
          ((runRepeat (runProg O s) x n acc).val,
            idx + (runRepeat (runProg O s) x n acc).queries.length,
            true, (runRepeat (runProg O s) x n acc).queries) := by
        intro n; induction n with
        | zero => intro _ acc _ _ _ _ _ _; simp [runRepeat]
        | succ n ihn =>
          intro m acc hmn hvalAcc hq' hs' hvc' hb'
          rw [List.range_succ_eq_map, List.map_cons, List.foldl_cons, Nat.zero_add, List.map_map]
          have hmap : ((· + m) ∘ Nat.succ) = (· + (m + 1)) := by funext y; dsimp; omega
          rw [hmap]
          have hmlt : m < rb.val.length := by omega
          simp only [hmlt, decide_true, Bool.and_self, ↓reduceIte]
          let rs := runProg O s (pairWord x acc.val)
          let acc1 : ProgResult :=
            ⟨rs.val, acc.steps + rs.steps + 2 * x.length + 1, acc.queries ++ rs.queries⟩
          have hrr_eq : runRepeat (runProg O s) x (n + 1) acc = runRepeat (runProg O s) x n acc1 := rfl
          have hrem_st := hrep_steps n acc1
          obtain ⟨tQ, htQ⟩ := hrep_qpref n acc1
          have hb_step : ∀ j, (hj : j < (acc.queries ++ (rs.queries ++ tQ)).length) →
              (bTape.drop (idx + j)).headD false =
                O (GetElem.getElem (acc.queries ++ (rs.queries ++ tQ)) j hj) := by
            have hq_eq : (runRepeat (runProg O s) x (n + 1) acc).queries =
                acc.queries ++ (rs.queries ++ tQ) := by
              rw [hrr_eq, htQ]; simp [acc1, List.append_assoc]
            exact bTape_agree_of_eq hq_eq hb'
          have h1' : acc1.steps ≤ (runRepeat (runProg O s) x (n + 1) acc).steps := by
            rw [hrr_eq]; omega
          have hpair_len : (pairWord x acc.val).length + rs.steps ≤ valCap := by
            rw [pairWord_length]; dsimp only [rs, acc1] at h1' ⊢; omega
          have hrs_sim := ihs (idx + acc.queries.length) (pairWord x acc.val)
            (by rw [hrr_eq, htQ] at hq'; simp [rs, acc1] at hq'; omega)
            (by dsimp only [rs, acc1] at h1' hs'; omega)
            hpair_len h1 (bTape_agree_left (bTape_agree_right hb_step))
          rw [hrs_sim]
          have hval1 : acc1.val.length ≤ x.length + acc1.steps := by
            have hv := runProg_val_length_le O s (pairWord x acc.val)
            rw [pairWord_length] at hv; dsimp only [rs, acc1] at hv ⊢; omega
          have hlen1 : idx + acc.queries.length + rs.queries.length = idx + acc1.queries.length := by
            simp [acc1, Nat.add_assoc]
          rw [hlen1, hrr_eq]
          exact ihn (m + 1) acc1 (by omega) hval1 (by rwa [← hrr_eq]) (by rwa [← hrr_eq])
            (by rwa [← hrr_eq]) (bTape_agree_of_eq (congrArg ProgResult.queries hrr_eq) hb')
      have hmap0 : (List.range rb.val.length).map (· + 0) = List.range rb.val.length := by simp
      have hval_init : initAcc.val.length ≤ x.length + initAcc.steps := by
        have hv := runProg_val_length_le O i x
        dsimp only [rb, ri, initAcc]; omega
      have hact0 := hact rb.val.length 0 initAcc (by omega) hval_init hq hs hvc hb
      rw [hmap0] at hact0
      dsimp only [rb, ri, initAcc] at hact0
      simpa only [List.length_append, Nat.add_assoc] using hact0
  | query arg ih =>
      intro idx x hq hs hvc h1 hb
      simp only [runProg] at hq hs hvc hb ⊢
      have hq' := hq; simp only [List.length_append, List.length_singleton] at hq'
      have ha := ih idx x (by omega) (by omega) (by omega) h1 (bTape_agree_left hb)
      have hql : (runProg O arg x).val.length ≤ Qmax := by omega
      have hlt : idx + (runProg O arg x).queries.length < Qmax := by omega
      have hlast : (bTape.drop (idx + (runProg O arg x).queries.length)).headD false =
          O (runProg O arg x).val := by
        have h0 := bTape_agree_right hb 0 (by simp)
        simpa [Nat.add_zero] using h0
      simp only [simPure, ha, hlt, hql, h1, decide_true, Bool.and_self, ↓reduceIte, hlast,
        List.length_append, List.length_singleton, Nat.add_assoc]

/-- **Uniqueness (`simPure_unique_of_ok`):** If `simPure` succeeds (`ok = true`) AND `bTape` agrees
with oracle `O` on every query issued in `qs`, then `simPure` agrees identically with `runProg O`! -/
theorem simPure_unique_of_ok (O : Word → Bool) (Qmax valCap : ℕ) (bTape : Word) (prog : OracleProg) :
    ∀ (idx : ℕ) (x : Word),
      (simPure Qmax valCap bTape prog idx x).2.2.1 = true →
      (∀ j : ℕ, (hj : j < (simPure Qmax valCap bTape prog idx x).2.2.2.length) →
        (bTape.drop (idx + j)).headD false = O ((simPure Qmax valCap bTape prog idx x).2.2.2[j]'hj)) →
      (simPure Qmax valCap bTape prog idx x).1 = (runProg O prog x).val ∧
      (simPure Qmax valCap bTape prog idx x).2.1 = idx + (runProg O prog x).queries.length ∧
      (simPure Qmax valCap bTape prog idx x).2.2.2 = (runProg O prog x).queries := by
  induction prog with
  | const w | id =>
      intro idx x hok _
      dsimp only [simPure] at hok ⊢; split_ifs at hok ⊢; simp_all [runProg]
  | fst p ih =>
      intro idx x hok hb; dsimp only [simPure] at hok hb ⊢; split_ifs at hok hb ⊢ with hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; obtain ⟨hv, hi, hqs⟩ := ih idx x hc.1 hb
      simp only [runProg, hv, hi, hqs, fstWord_eq_oracleFst]; exact ⟨rfl, trivial, trivial⟩
  | snd p ih =>
      intro idx x hok hb; dsimp only [simPure] at hok hb ⊢; split_ifs at hok hb ⊢ with hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; obtain ⟨hv, hi, hqs⟩ := ih idx x hc.1 hb
      simp only [runProg, hv, hi, hqs, sndWord_eq_oracleSnd]; exact ⟨rfl, trivial, trivial⟩
  | cons b p ih | isNil p ih | head p ih | tail p ih | lenUnary p ih
  | isPair p ih | notB p ih | binInc p ih | binDec p ih =>
      intro idx x hok hb; dsimp only [simPure] at hok hb ⊢; split_ifs at hok hb ⊢ with hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; obtain ⟨hv, hi, hqs⟩ := ih idx x hc.1 hb
      simp only [runProg, hv, hi, hqs, isPairWord_eq_oracleIsPair]; exact ⟨trivial, trivial, trivial⟩
  | append p q ihp ihq | pair p q ihp ihq | eqWord p q ihp ihq | ltWord p q ihp ihq
  | lenLe p q ihp ihq | andB p q ihp ihq | binMidUp p q ihp ihq | lenLeExp _ p q ihp ihq =>
      have hpair_eq : ∀ u v, PNP.OracleComplexityClasses.pairWord u v = pairWord u v := fun _ _ => rfl
      intro idx x hok hb
      dsimp only [simPure] at hok hb ⊢
      split_ifs at hok hb ⊢ with hokp hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hvp, hip, hqsp⟩ := ihp idx x hokp (bTape_agree_left hb)
      have hbq : ∀ j,
          (hj : j < (simPure Qmax valCap bTape q (simPure Qmax valCap bTape p idx x).2.1 x).2.2.2.length) →
          (bTape.drop ((simPure Qmax valCap bTape p idx x).2.1 + j)).headD false =
            O ((simPure Qmax valCap bTape q (simPure Qmax valCap bTape p idx x).2.1 x).2.2.2[j]'hj) := by
        intro j hj; have hr := bTape_agree_right hb j hj; rwa [hqsp, ← hip] at hr
      obtain ⟨hvq, hiq, hqsq⟩ := ihq _ x hc.1 hbq
      simp only [runProg, hvp, hvq, hqsp, hqsq, hpair_eq, List.length_append]
      exact ⟨trivial, by rw [hiq, hip, Nat.add_assoc], trivial⟩
  | comp g f ihg ihf =>
      intro idx x hok hb
      dsimp only [simPure] at hok hb ⊢
      split_ifs at hok hb ⊢ with hokf
      obtain ⟨hvf, hif, hqsf⟩ := ihf idx x hokf (bTape_agree_left hb)
      have hbg : ∀ j,
          (hj : j < (simPure Qmax valCap bTape g (simPure Qmax valCap bTape f idx x).2.1
            (simPure Qmax valCap bTape f idx x).1).2.2.2.length) →
          (bTape.drop ((simPure Qmax valCap bTape f idx x).2.1 + j)).headD false =
            O ((simPure Qmax valCap bTape g (simPure Qmax valCap bTape f idx x).2.1
              (simPure Qmax valCap bTape f idx x).1).2.2.2[j]'hj) := by
        intro j hj; have hr := bTape_agree_right hb j hj; rwa [hqsf, ← hif] at hr
      obtain ⟨hvg, hig, hqsg⟩ := ihg _ _ hok hbg
      have hi_tot : (simPure Qmax valCap bTape g (simPure Qmax valCap bTape f idx x).2.1
          (simPure Qmax valCap bTape f idx x).1).2.1 =
          idx + ((runProg O f x).queries ++ (runProg O g (runProg O f x).val).queries).length := by
        rw [hig, hif, hvf, List.length_append, Nat.add_assoc]
      refine ⟨by simp only [runProg]; rw [hvg, hvf], by simpa only [runProg] using hi_tot,
        by simp only [runProg]; rw [hqsf, hqsg, hvf]⟩
  | ite c t e ihc iht ihe =>
      intro idx x hok hb
      dsimp only [simPure] at hok hb ⊢
      split_ifs at hok hb ⊢ with hokc hcond
      · obtain ⟨hvc, hic, hqsc⟩ := ihc idx x hokc (bTape_agree_left hb)
        have hbt : ∀ j,
            (hj : j < (simPure Qmax valCap bTape t (simPure Qmax valCap bTape c idx x).2.1 x).2.2.2.length) →
            (bTape.drop ((simPure Qmax valCap bTape c idx x).2.1 + j)).headD false =
              O ((simPure Qmax valCap bTape t (simPure Qmax valCap bTape c idx x).2.1 x).2.2.2[j]'hj) := by
          intro j hj; have hr := bTape_agree_right hb j hj; rwa [hqsc, ← hic] at hr
        obtain ⟨hvt, hit, hqst⟩ := iht _ x hok hbt
        simp only [runProg, ← hvc, hcond, ↓reduceIte, hvt, hqsc, hqst, List.length_append]
        exact ⟨trivial, by rw [hit, hic, Nat.add_assoc], trivial⟩
      · obtain ⟨hvc, hic, hqsc⟩ := ihc idx x hokc (bTape_agree_left hb)
        have hbe : ∀ j,
            (hj : j < (simPure Qmax valCap bTape e (simPure Qmax valCap bTape c idx x).2.1 x).2.2.2.length) →
            (bTape.drop ((simPure Qmax valCap bTape c idx x).2.1 + j)).headD false =
              O ((simPure Qmax valCap bTape e (simPure Qmax valCap bTape c idx x).2.1 x).2.2.2[j]'hj) := by
          intro j hj; have hr := bTape_agree_right hb j hj; rwa [hqsc, ← hic] at hr
        obtain ⟨hve, hie, hqse⟩ := ihe _ x hok hbe
        simp only [runProg, ← hvc, hcond, Bool.false_eq_true, ↓reduceIte, hve, hqsc, hqse, List.length_append]
        exact ⟨trivial, by rw [hie, hic, Nat.add_assoc], trivial⟩
  | iter b i s ihb ihi ihs =>
      intro idx x hok hb
      dsimp only [simPure] at hok hb ⊢
      split_ifs at hok hb ⊢ with hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      set pb := simPure Qmax valCap bTape b idx x
      set pi := simPure Qmax valCap bTape i pb.2.1 x
      let stepP (acc : Word × ℕ × Bool × List Word) (k : ℕ) : Word × ℕ × Bool × List Word :=
        if acc.2.2.1 && k < pb.1.length then
          let (vs, is_, oks, qss) := simPure Qmax valCap bTape s acc.2.1 (pairWord x acc.1)
          (vs, is_, oks, acc.2.2.2 ++ qss)
        else acc
      have hmono : ∀ (ks : List ℕ) (acc : Word × ℕ × Bool × List Word),
          (ks.foldl stepP acc).2.2.1 = true →
          acc.2.2.1 = true ∧ ∃ tQ, (ks.foldl stepP acc).2.2.2 = acc.2.2.2 ++ tQ := by
        intro ks; induction ks with
        | nil => intro acc h; exact ⟨h, [], by simp⟩
        | cons k ks ihk =>
          intro acc h; simp only [List.foldl_cons] at h ⊢
          obtain ⟨h1, tQ, htQ⟩ := ihk (stepP acc k) h
          dsimp only [stepP] at h1 htQ
          split_ifs at h1 htQ with hc
          · simp only [Bool.and_eq_true] at hc
            exact ⟨hc.1, _ ++ tQ, by simpa only [stepP, hc.1, hc.2, Bool.and_self, ↓reduceIte,
              List.append_assoc] using htQ⟩
          · exact ⟨h1, tQ, by simpa only [stepP, hc, Bool.false_eq_true, ↓reduceIte] using htQ⟩
      have hsplit : List.range Qmax =
          List.range pb.1.length ++ (List.range (Qmax - pb.1.length)).map (· + pb.1.length) := by
        have h1' : pb.1.length + (Qmax - pb.1.length) = Qmax := by omega
        conv_lhs => rw [← h1', List.range_add]
        congr 1; exact List.map_congr_left fun k _ => Nat.add_comm _ _
      have h_inact : ∀ (ks : List ℕ) (acc : Word × ℕ × Bool × List Word),
          (∀ k ∈ ks, pb.1.length ≤ k) → ks.foldl stepP acc = acc := by
        intro ks; induction ks with
        | nil => intro _ _; rfl
        | cons k ks ihk =>
          intro acc hge; have hnk : ¬ (k < pb.1.length) := by have := hge k List.mem_cons_self; omega
          simp only [List.foldl_cons, stepP, hnk, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          exact ihk acc (fun u hu => hge u (List.mem_cons_of_mem k hu))
      change ((List.range Qmax).foldl stepP (pi.1, pi.2.1, pi.2.2.1, pb.2.2.2 ++ pi.2.2.2)).2.2.1 = true at hok
      have hfold_trim : (List.range Qmax).foldl stepP (pi.1, pi.2.1, pi.2.2.1, pb.2.2.2 ++ pi.2.2.2) =
          (List.range pb.1.length).foldl stepP (pi.1, pi.2.1, pi.2.2.1, pb.2.2.2 ++ pi.2.2.2) := by
        rw [hsplit, List.foldl_append,
          h_inact _ _ (fun k hk => by rcases List.mem_map.mp hk with ⟨_, _, rfl⟩; omega)]
      rw [hfold_trim] at hok ⊢
      have hb_trim := bTape_agree_of_eq (congrArg (fun st => st.2.2.2) hfold_trim) hb
      obtain ⟨hoki, tAll, htAll⟩ := hmono (List.range pb.1.length) _ hok
      have hb_all : ∀ j, (hj : j < (pb.2.2.2 ++ (pi.2.2.2 ++ tAll)).length) →
          (bTape.drop (idx + j)).headD false = O (GetElem.getElem (pb.2.2.2 ++ (pi.2.2.2 ++ tAll)) j hj) :=
        bTape_agree_of_eq (by simpa [List.append_assoc] using htAll) hb_trim
      obtain ⟨hvb, hib, hqsb⟩ := ihb idx x hcond.1 (bTape_agree_left hb_all)
      have hbi : ∀ j, (hj : j < pi.2.2.2.length) → (bTape.drop (pb.2.1 + j)).headD false = O (pi.2.2.2[j]'hj) := by
        intro j hj; have hr := bTape_agree_left (bTape_agree_right hb_all) j hj; rwa [hqsb, ← hib] at hr
      obtain ⟨hvi, hii, hqsi⟩ := ihi pb.2.1 x hoki hbi
      have hact : ∀ (n m : ℕ) (acc : ProgResult), m + n = pb.1.length →
          (((List.range n).map (· + m)).foldl stepP
            (acc.val, idx + acc.queries.length, true, acc.queries)).2.2.1 = true →
          (∀ j, (hj : j < (((List.range n).map (· + m)).foldl stepP
            (acc.val, idx + acc.queries.length, true, acc.queries)).2.2.2.length) →
            (bTape.drop (idx + j)).headD false = O ((((List.range n).map (· + m)).foldl stepP
              (acc.val, idx + acc.queries.length, true, acc.queries)).2.2.2[j]'hj)) →
          (((List.range n).map (· + m)).foldl stepP (acc.val, idx + acc.queries.length, true, acc.queries)).1 =
            (runRepeat (runProg O s) x n acc).val ∧
          (((List.range n).map (· + m)).foldl stepP (acc.val, idx + acc.queries.length, true, acc.queries)).2.1 =
            idx + (runRepeat (runProg O s) x n acc).queries.length ∧
          (((List.range n).map (· + m)).foldl stepP (acc.val, idx + acc.queries.length, true, acc.queries)).2.2.2 =
            (runRepeat (runProg O s) x n acc).queries := by
        intro n; induction n with
        | zero => intro _ acc _ _ _; simp [runRepeat]
        | succ n ihn =>
          intro m acc hmn hok' hb'
          have hmap : ((· + m) ∘ Nat.succ) = (· + (m + 1)) := by funext y; dsimp; omega
          have hmlt : m < pb.1.length := by omega
          let ps := simPure Qmax valCap bTape s (idx + acc.queries.length) (pairWord x acc.val)
          have hfold_step : (((List.range (n + 1)).map (· + m)).foldl stepP
              (acc.val, idx + acc.queries.length, true, acc.queries)) =
              (((List.range n).map (· + (m + 1))).foldl stepP (ps.1, ps.2.1, ps.2.2.1, acc.queries ++ ps.2.2.2)) := by
            rw [List.range_succ_eq_map, List.map_cons, List.foldl_cons, Nat.zero_add, List.map_map, hmap]
            simp only [stepP, hmlt, decide_true, Bool.and_self, ↓reduceIte]; rfl
          rw [hfold_step] at hok' ⊢
          have hb1 := bTape_agree_of_eq (congrArg (fun st => st.2.2.2) hfold_step) hb'
          obtain ⟨hoks, tQ, htQ⟩ := hmono _ _ hok'
          have hb_step : ∀ j, (hj : j < (acc.queries ++ (ps.2.2.2 ++ tQ)).length) →
              (bTape.drop (idx + j)).headD false = O (GetElem.getElem (acc.queries ++ (ps.2.2.2 ++ tQ)) j hj) :=
            bTape_agree_of_eq (by simpa [List.append_assoc] using htQ) hb1
          obtain ⟨hvs, his, hqss⟩ := ihs (idx + acc.queries.length) (pairWord x acc.val) hoks
            (bTape_agree_left (bTape_agree_right hb_step))
          let rs := runProg O s (pairWord x acc.val)
          let acc1 : ProgResult := ⟨rs.val, acc.steps + rs.steps + 2 * x.length + 1, acc.queries ++ rs.queries⟩
          have hrr_eq : runRepeat (runProg O s) x (n + 1) acc = runRepeat (runProg O s) x n acc1 := rfl
          have hstEq : (ps.1, ps.2.1, ps.2.2.1, acc.queries ++ ps.2.2.2) =
              (acc1.val, idx + acc1.queries.length, true, acc1.queries) :=
            Prod.ext hvs (Prod.ext (by dsimp only [ps, rs, acc1]; rw [his, List.length_append, Nat.add_assoc])
              (Prod.ext hoks (by dsimp only [ps, rs, acc1]; rw [hqss])))
          have hfold_st : (((List.range n).map (· + (m + 1))).foldl stepP
              (ps.1, ps.2.1, ps.2.2.1, acc.queries ++ ps.2.2.2)) =
              (((List.range n).map (· + (m + 1))).foldl stepP
                (acc1.val, idx + acc1.queries.length, true, acc1.queries)) := by rw [hstEq]
          rw [hfold_st] at hok' ⊢; rw [hrr_eq]
          exact ihn (m + 1) acc1 (by omega) hok' (bTape_agree_of_eq (congrArg (fun st => st.2.2.2) hfold_st) hb1)
      let initAcc : ProgResult :=
        ⟨(runProg O i x).val, (runProg O b x).steps + (runProg O i x).steps + 1,
          (runProg O b x).queries ++ (runProg O i x).queries⟩
      have hinitEq : (pi.1, pi.2.1, pi.2.2.1, pb.2.2.2 ++ pi.2.2.2) =
          (initAcc.val, idx + initAcc.queries.length, true, initAcc.queries) :=
        Prod.ext hvi (Prod.ext (by dsimp only [pb, pi, initAcc]; rw [hii, hib, List.length_append, Nat.add_assoc])
          (Prod.ext hoki (by dsimp only [pb, pi, initAcc]; rw [hqsb, hqsi])))
      have hmap0 : (List.range pb.1.length).map (· + 0) = List.range pb.1.length := by simp
      have hfold_init : ((List.range pb.1.length).foldl stepP (pi.1, pi.2.1, pi.2.2.1, pb.2.2.2 ++ pi.2.2.2)) =
          (((List.range pb.1.length).map (· + 0)).foldl stepP
            (initAcc.val, idx + initAcc.queries.length, true, initAcc.queries)) := by rw [hinitEq, hmap0]
      rw [hfold_init] at hok ⊢
      have hfin := hact pb.1.length 0 initAcc (by omega) hok
        (bTape_agree_of_eq (congrArg (fun st => st.2.2.2) hfold_init) hb_trim)
      dsimp only [pb, initAcc] at hfin ⊢
      simpa only [runProg, hvb, hmap0] using hfin
  | query arg ih =>
      intro idx x hok hb
      dsimp only [simPure] at hok hb ⊢
      split_ifs at hok hb ⊢ with hc h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hva, hia, hqsa⟩ := ih idx x hc.1.1 (bTape_agree_left hb)
      have hlast : (bTape.drop (idx + (runProg O arg x).queries.length)).headD false =
          O (runProg O arg x).val := by
        have h0 := bTape_agree_right hb 0 (by simp)
        rw [← hqsa]
        simpa [Nat.add_zero, hva] using h0
      simp only [runProg, hia, hlast, hqsa, hva, List.length_append, List.length_singleton]
      exact ⟨trivial, by omega, trivial⟩

/-- Checks that every unused slot `k` (`usedQ ≤ k < Qmax`) has `b_k = false` and all-`false`
payload. -/
def unusedSlotsZeroW (pLenW usedQ bTape pTape : Word) : Bool :=
  allFalse (dropUnary usedQ bTape) && allFalse (dropUnary (btUnaryMul usedQ pLenW) pTape)

/-- Complete word-level signed-leaf evaluator for compiling `ClockedOracleGapPMachine` `M` with
`SPP` oracle witness `W_O`. -/
def compileOracleWordSign (M : ClockedOracleGapPMachine) (W_O : ClockedGapPMachine)
    (x fullW : Word) : Word :=
  let witLenW := List.replicate (M.witC * (x.length + 1) ^ M.witD) true
  let qmaxW := List.replicate (M.stepC * (x.length + 1) ^ M.stepD) true
  let lmaxW := List.replicate (W_O.witC * (qmaxW.length + 1) ^ W_O.witD) true
  let pLenW := true :: true :: lmaxW
  let pTotW := btUnaryMul qmaxW pLenW
  let mode := fullW.headD false
  let r0 := fullW.tail
  let w := takeUnary witLenW r0
  let r1 := dropUnary witLenW r0
  let bTape := takeUnary qmaxW r1
  let r2 := dropUnary qmaxW r1
  let pTape := takeUnary pTotW r2
  let pad := dropUnary pTotW r2
  let z := pairWord x w
  let valCapW := true :: (List.replicate z.length true ++ qmaxW)
  let r :=
    if mode then simProgW W_O qmaxW valCapW pLenW bTape pTape M.accProg [] [true, true] z
    else simProgW W_O qmaxW valCapW pLenW bTape pTape M.rejProg [] [true, true] z
  if !fullW.isEmpty && allFalse pad && simOk r &&
      unusedSlotsZeroW pLenW (simUsedQ r) bTape pTape && wordToBool (simVal r) then
    if mode then simSign r else negSignW (simSign r)
  else [false, false]

/-- `CorePolyTimeFn` compilation of `compileOracleWordSign M W_O`. -/
theorem core_compileOracleWordSign (M : ClockedOracleGapPMachine) (W_O : ClockedGapPMachine) :
    CorePolyTimeFn (fun p => compileOracleWordSign M W_O (fstWord p) (sndWord p)) := by
  have hx := core_fst; have hw := core_snd
  have hwitLen := core_polyUnary M.witC M.witD hx
  have hqmax := core_polyUnary M.stepC M.stepD hx
  have hlmax := core_polyUnary W_O.witC W_O.witD hqmax
  have hpLen := core_consBit_of (core_consBit_of hlmax true) true
  have hpTot := core_btUnaryMul hqmax hpLen
  have hmode := core_headD_false hw
  have hr0 := core_tailW_of hw
  have hwPart := core_takeUnary hwitLen hr0
  have hr1 := core_dropUnary hwitLen hr0
  have hbTape := core_takeUnary hqmax hr1
  have hr2 := core_dropUnary hqmax hr1
  have hpTape := core_takeUnary hpTot hr2
  have hpad := core_dropUnary hpTot hr2
  have hz := core_pair hx hwPart
  have hvalCap := core_consBit_of (core_append (core_unaryId hz) hqmax) true
  have hrAcc := core_simProgW W_O M.accProg hqmax hvalCap hpLen hbTape hpTape
    (core_const []) (core_const [true, true]) hz (fun _ => Nat.zero_le _) (fun _ => le_refl 2)
  have hrRej := core_simProgW W_O M.rejProg hqmax hvalCap hpLen hbTape hpTape
    (core_const []) (core_const [true, true]) hz (fun _ => Nat.zero_le _) (fun _ => le_refl 2)
  have hr := core_iteBool hmode hrAcc hrRej
  have husedQ := core_fst_of (core_snd_of hr)
  have hok := core_headD_false (core_fst_of (core_snd_of (core_snd_of hr)))
  have hsign := core_snd_of (core_snd_of (core_snd_of hr))
  have hunused := core_andBit
    (core_allFalse (core_dropUnary husedQ hbTape))
    (core_allFalse (core_dropUnary (core_btUnaryMul husedQ hpLen) hpTape))
  have hcond := core_andBit
    (core_andBit (core_andBit (core_andBit (core_notBit (core_isNil_of hw)) (core_allFalse hpad)) hok) hunused)
    (core_wordToBool (core_fst_of hr))
  exact core_iteBool hcond (core_iteBool hmode hsign (core_negSignW hsign)) (core_const [false, false])

/-- Polynomial witness coefficient for `compileClockedOracleGap M W_O`. -/
def compileWitC (M : ClockedOracleGapPMachine) (W_O : ClockedGapPMachine) : ℕ :=
  1 + M.witC + M.stepC * (3 + W_O.witC * (M.stepC + 1) ^ W_O.witD)

/-- Polynomial witness degree for `compileClockedOracleGap M W_O`. -/
def compileWitD (M : ClockedOracleGapPMachine) (W_O : ClockedGapPMachine) : ℕ :=
  max M.witD (M.stepD + M.stepD * W_O.witD)

/-- Compiled non-relativized `ClockedGapPMachine` simulating `M` with `SPP` oracle witness `W_O`. -/
noncomputable def compileClockedOracleGap (M : ClockedOracleGapPMachine)
    (W_O : ClockedGapPMachine) : ClockedGapPMachine :=
  let accFn (x w : Word) : Bool := compileOracleWordSign M W_O x w == [true, true]
  let rejFn (x w : Word) : Bool := compileOracleWordSign M W_O x w == [false, true]
  ClockedGapPMachine.ofCore (compileWitC M W_O) (compileWitD M W_O) accFn rejFn
    ((core_eq (core_compileOracleWordSign M W_O) (core_const [true, true])).of_eq fun _ => rfl)
    ((core_eq (core_compileOracleWordSign M W_O) (core_const [false, true])).of_eq fun _ => rfl)

private theorem compileWitLen_ge (M : ClockedOracleGapPMachine) (W_O : ClockedGapPMachine) (x : Word) :
    let Q := M.stepC * (x.length + 1) ^ M.stepD
    let Lmax := W_O.witC * (Q + 1) ^ W_O.witD
    1 + M.witLen x + Q + Q * (2 + Lmax) ≤ (compileClockedOracleGap M W_O).witLen x := by
  dsimp only [ClockedGapPMachine.witLen, ClockedOracleGapPMachine.witLen,
    compileClockedOracleGap, ClockedGapPMachine.ofCore, compileWitC, compileWitD]
  set N := x.length + 1
  have hN : 1 ≤ N := Nat.succ_pos _
  set D := max M.witD (M.stepD + M.stepD * W_O.witD)
  have h1 : 1 ≤ N ^ D := Nat.one_le_pow _ _ hN
  have hwit : M.witC * N ^ M.witD ≤ M.witC * N ^ D :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN (le_max_left _ _))
  have hQ1 : M.stepC * N ^ M.stepD + 1 ≤ (M.stepC + 1) * N ^ M.stepD := by
    have hpow := Nat.one_le_pow M.stepD N hN
    rw [Nat.add_mul, one_mul]; omega
  have hLmax : W_O.witC * (M.stepC * N ^ M.stepD + 1) ^ W_O.witD ≤
      W_O.witC * (M.stepC + 1) ^ W_O.witD * N ^ (M.stepD * W_O.witD) := by
    calc W_O.witC * (M.stepC * N ^ M.stepD + 1) ^ W_O.witD
        ≤ W_O.witC * ((M.stepC + 1) * N ^ M.stepD) ^ W_O.witD :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hQ1 _)
      _ = W_O.witC * ((M.stepC + 1) ^ W_O.witD * (N ^ M.stepD) ^ W_O.witD) := by rw [mul_pow]
      _ = W_O.witC * (M.stepC + 1) ^ W_O.witD * N ^ (M.stepD * W_O.witD) := by
          rw [← pow_mul, mul_assoc]
  have h3L : 3 + W_O.witC * (M.stepC * N ^ M.stepD + 1) ^ W_O.witD ≤
      (3 + W_O.witC * (M.stepC + 1) ^ W_O.witD) * N ^ (M.stepD * W_O.witD) := by
    have hpow := Nat.one_le_pow (M.stepD * W_O.witD) N hN
    rw [Nat.add_mul]; omega
  have hQprod : M.stepC * N ^ M.stepD +
      M.stepC * N ^ M.stepD * (2 + W_O.witC * (M.stepC * N ^ M.stepD + 1) ^ W_O.witD) ≤
      M.stepC * (3 + W_O.witC * (M.stepC + 1) ^ W_O.witD) * N ^ D := by
    have hfact : M.stepC * N ^ M.stepD +
        M.stepC * N ^ M.stepD * (2 + W_O.witC * (M.stepC * N ^ M.stepD + 1) ^ W_O.witD) =
        M.stepC * N ^ M.stepD * (3 + W_O.witC * (M.stepC * N ^ M.stepD + 1) ^ W_O.witD) := by ring
    rw [hfact]
    calc M.stepC * N ^ M.stepD * (3 + W_O.witC * (M.stepC * N ^ M.stepD + 1) ^ W_O.witD)
        ≤ M.stepC * N ^ M.stepD * ((3 + W_O.witC * (M.stepC + 1) ^ W_O.witD) * N ^ (M.stepD * W_O.witD)) :=
          Nat.mul_le_mul_left _ h3L
      _ = M.stepC * (3 + W_O.witC * (M.stepC + 1) ^ W_O.witD) * N ^ (M.stepD + M.stepD * W_O.witD) := by
          rw [pow_add]; ring
      _ ≤ M.stepC * (3 + W_O.witC * (M.stepC + 1) ^ W_O.witD) * N ^ D :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN (le_max_right _ _))
  have hdist : (1 + M.witC + M.stepC * (3 + W_O.witC * (M.stepC + 1) ^ W_O.witD)) * N ^ D =
      N ^ D + M.witC * N ^ D + M.stepC * (3 + W_O.witC * (M.stepC + 1) ^ W_O.witD) * N ^ D := by ring
  omega

private def splitVecFlat (Q P : ℕ) : (Fin (Q * P) → Bool) ≃ (Fin Q → Fin P → Bool) where
  toFun v j k := v ⟨j.val * P + k.val, by
    have hmul : (j.val + 1) * P ≤ Q * P := Nat.mul_le_mul_right P j.isLt
    rw [Nat.add_mul, one_mul] at hmul; omega⟩
  invFun f i :=
    have hP : 0 < P := by
      rcases Nat.eq_zero_or_pos P with rfl | hp
      · exfalso; have := i.isLt; simp at this
      · exact hp
    f ⟨i.val / P, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.isLt (Nat.mul_comm Q P))⟩
      ⟨i.val % P, Nat.mod_lt _ hP⟩
  left_inv v := by
    funext i
    dsimp only
    exact congrArg v (Fin.ext (by dsimp only; rw [Nat.mul_comm]; exact Nat.div_add_mod i.val P))
  right_inv f := by
    funext j k
    have hP : 0 < P := lt_of_le_of_lt (Nat.zero_le _) k.isLt
    have hdiv : (j.val * P + k.val) / P = j.val := by
      rw [Nat.mul_comm j.val P, Nat.mul_add_div hP, Nat.div_eq_of_lt k.isLt, add_zero]
    have hmod : (j.val * P + k.val) % P = k.val := by
      rw [Nat.mul_comm j.val P, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
    dsimp only
    exact congrArg₂ f (Fin.ext hdiv) (Fin.ext hmod)

private theorem ofFn_splitVecFlat_slice {Q P : ℕ} (f : Fin Q → Fin P → Bool) (j : Fin Q) :
    ((List.ofFn ((splitVecFlat Q P).symm f)).drop (j.val * P)).take P = List.ofFn (f j) := by
  have hP : 0 < P ∨ P = 0 := Nat.eq_zero_or_pos P |>.symm
  rcases hP with hP | rfl
  · apply List.ext_getElem
    · rw [List.length_take, List.length_drop, List.length_ofFn, List.length_ofFn]
      have hmul : (j.val + 1) * P ≤ Q * P := Nat.mul_le_mul_right P j.isLt
      rw [Nat.add_mul, one_mul] at hmul; omega
    · intro k hk₁ hk₂
      have hk : k < P := by simpa using hk₂
      rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn]
      dsimp only [splitVecFlat]
      have hdiv : (j.val * P + k) / P = j.val := by
        rw [Nat.mul_comm j.val P, Nat.mul_add_div hP, Nat.div_eq_of_lt hk, add_zero]
      have hmod : (j.val * P + k) % P = k := by
        rw [Nat.mul_comm j.val P, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
      exact congrArg₂ f (Fin.ext hdiv) (Fin.ext hmod)
  · simp

private theorem allFalse_drop_splitVecFlat {Q P : ℕ} (f : Fin Q → Fin P → Bool) (m : ℕ) (_hm : m ≤ Q) :
    allFalse ((List.ofFn ((splitVecFlat Q P).symm f)).drop (m * P)) = true ↔
      ∀ j : Fin Q, m ≤ j.val → allFalse (List.ofFn (f j)) = true := by
  simp only [allFalse_eq_true_iff]
  constructor
  · intro hall j hj bit hbit
    rcases List.mem_ofFn.mp hbit with ⟨k, rfl⟩
    have hP : 0 < P := lt_of_le_of_lt (Nat.zero_le _) k.isLt
    have hpos : m * P ≤ j.val * P + k.val := by
      have := Nat.mul_le_mul_right P hj; omega
    have hlt : j.val * P + k.val < Q * P := by
      have hmul : (j.val + 1) * P ≤ Q * P := Nat.mul_le_mul_right P j.isLt
      rw [Nat.add_mul, one_mul] at hmul; omega
    have hmem : ((splitVecFlat Q P).symm f) ⟨j.val * P + k.val, hlt⟩ ∈
        (List.ofFn ((splitVecFlat Q P).symm f)).drop (m * P) := by
      rw [List.mem_iff_getElem]
      refine ⟨j.val * P + k.val - m * P, by simp; omega, ?_⟩
      simp [Nat.add_sub_of_le hpos]
    have hval : ((splitVecFlat Q P).symm f) ⟨j.val * P + k.val, hlt⟩ = f j k := by
      have h1 := congrArg (fun l => l[k.val]?) (ofFn_splitVecFlat_slice f j)
      simpa [List.getElem?_take, List.getElem?_drop, k.isLt, hlt] using h1
    rw [← hval]; exact hall _ hmem
  · intro hall bit hbit
    rw [List.mem_iff_getElem] at hbit
    rcases hbit with ⟨off, hoff, rfl⟩
    have hlt : m * P + off < Q * P := by simp at hoff; omega
    have hP : 0 < P := by
      rcases Nat.eq_zero_or_pos P with rfl | hp
      · simp at hlt
      · exact hp
    let j : Fin Q := ⟨(m * P + off) / P, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm P Q]; exact hlt)⟩
    let k : Fin P := ⟨(m * P + off) % P, Nat.mod_lt _ hP⟩
    have hjge : m ≤ j.val := by
      dsimp only [j]; rw [Nat.mul_comm m P, Nat.mul_add_div hP]; exact Nat.le_add_right _ _
    have hget : GetElem.getElem ((List.ofFn ((splitVecFlat Q P).symm f)).drop (m * P)) off hoff = f j k := by
      rw [List.getElem_drop, List.getElem_ofFn]; rfl
    exact hget ▸ hall j hjge (f j k) (List.mem_ofFn.mpr ⟨k, rfl⟩)

/-- **Flagship Compilation Theorem (`compileClockedOracleGap_gap`):**
If `W_O : ClockedGapPMachine` decides oracle `O` in `InClockedSPP`, then for EVERY
`M : ClockedOracleGapPMachine` and every word `x`, `(compileClockedOracleGap M W_O).gap x = M.gap O x`! -/
theorem compileClockedOracleGap_gap (M : ClockedOracleGapPMachine) (W_O : ClockedGapPMachine)
    {O : Word → Bool} (hWO : ∀ q : Word, W_O.gap q = if O q = true then 1 else 0) (x : Word) :
    (compileClockedOracleGap M W_O).gap x = M.gap O x := by
  set Lwit := M.witLen x
  set Q := M.stepC * (x.length + 1) ^ M.stepD
  set Lmax := W_O.witC * (Q + 1) ^ W_O.witD
  set P := 2 + Lmax
  set rawN := 1 + Lwit + Q + Q * P
  set Ltot := (compileClockedOracleGap M W_O).witLen x
  have hraw_le : rawN ≤ Ltot := compileWitLen_ge M W_O x
  set rem := Ltot - rawN
  have hLtot : Ltot = rawN + rem := by omega
  -- Gap equals sum of `decUnitSign (compileOracleWordSign M W_O x (ofFn fullW))`.
  have hgap_sum : (compileClockedOracleGap M W_O).gap x =
      ∑ fullW : Fin Ltot → Bool, decUnitSign (compileOracleWordSign M W_O x (List.ofFn fullW)) := by
    unfold ClockedGapPMachine.gap
    have hacc : ∀ fullW : Fin Ltot → Bool, (compileClockedOracleGap M W_O).acc x (List.ofFn fullW) =
        (compileOracleWordSign M W_O x (List.ofFn fullW) == [true, true]) := fun _ => by
      unfold compileClockedOracleGap; rw [ClockedGapPMachine.ofCore_acc]
    have hrej : ∀ fullW : Fin Ltot → Bool, (compileClockedOracleGap M W_O).rej x (List.ofFn fullW) =
        (compileOracleWordSign M W_O x (List.ofFn fullW) == [false, true]) := fun _ => by
      unfold compileClockedOracleGap; rw [ClockedGapPMachine.ofCore_rej]
    change (((Finset.univ : Finset (Fin Ltot → Bool)).filter
        (fun w => (compileClockedOracleGap M W_O).acc x (List.ofFn w) = true)).card : ℤ) -
      (((Finset.univ : Finset (Fin Ltot → Bool)).filter
        (fun w => (compileClockedOracleGap M W_O).rej x (List.ofFn w) = true)).card : ℤ) = _
    simp_rw [hacc, hrej, ← Finset.sum_boole, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun fullW _ => ?_
    unfold decUnitSign
    by_cases h1 : (compileOracleWordSign M W_O x (List.ofFn fullW) == [true, true]) = true
    · have h2 : (compileOracleWordSign M W_O x (List.ofFn fullW) == [false, true]) = false := by
        rw [beq_iff_eq] at h1; rw [h1]; decide
      simp [h1, h2]
    · by_cases h2 : (compileOracleWordSign M W_O x (List.ofFn fullW) == [false, true]) = true
      · simp [h1, h2]
      · simp [h1, h2]
  -- Split `Fin Ltot → Bool` into `(mode, w, b, payloads, pad)`.
  let toTuple : (Fin Ltot → Bool) ≃
      Bool × (Fin Lwit → Bool) × (Fin Q → Bool) × (Fin Q → Fin P → Bool) × (Fin rem → Bool) :=
    { toFun := fun f =>
        (f ⟨0, by omega⟩,
         fun i => f ⟨1 + i.val, by omega⟩,
         fun i => f ⟨1 + Lwit + i.val, by omega⟩,
         splitVecFlat Q P (fun i => f ⟨1 + Lwit + Q + i.val, by omega⟩),
         fun i => f ⟨rawN + i.val, by omega⟩)
      invFun := fun ⟨mode, w, b, pays, pad⟩ i =>
        if h0 : i.val = 0 then mode
        else if h1 : i.val < 1 + Lwit then w ⟨i.val - 1, by omega⟩
        else if h2 : i.val < 1 + Lwit + Q then b ⟨i.val - (1 + Lwit), by omega⟩
        else if h3 : i.val < rawN then (splitVecFlat Q P).symm pays ⟨i.val - (1 + Lwit + Q), by omega⟩
        else pad ⟨i.val - rawN, by omega⟩
      left_inv := fun f => by
        funext i; dsimp only
        split_ifs <;> first
          | (congr 1; apply Fin.ext; dsimp only; omega)
          | (rw [(splitVecFlat Q P).symm_apply_apply]; congr 1; apply Fin.ext; dsimp only; omega)
      right_inv := fun ⟨mode, w, b, pays, pad⟩ => by
        refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
        · funext i; dsimp only; split_ifs <;> first | rfl | omega | (congr 1; apply Fin.ext; dsimp only; omega)
        · funext i; dsimp only; split_ifs <;> first | rfl | omega | (congr 1; apply Fin.ext; dsimp only; omega)
        · have hsub : (fun i : Fin (Q * P) =>
              if h0 : 1 + Lwit + Q + i.val = 0 then mode
              else if h1 : 1 + Lwit + Q + i.val < 1 + Lwit then w ⟨1 + Lwit + Q + i.val - 1, by omega⟩
              else if h2 : 1 + Lwit + Q + i.val < 1 + Lwit + Q then b ⟨1 + Lwit + Q + i.val - (1 + Lwit), by omega⟩
              else if h3 : 1 + Lwit + Q + i.val < rawN then
                (splitVecFlat Q P).symm pays ⟨1 + Lwit + Q + i.val - (1 + Lwit + Q), by omega⟩
              else pad ⟨1 + Lwit + Q + i.val - rawN, by omega⟩) = (splitVecFlat Q P).symm pays := by
            funext i; split_ifs <;> first
              | rfl
              | omega
              | exact congrArg ((splitVecFlat Q P).symm pays) (Fin.ext (by dsimp only; omega))
          dsimp only; rw [hsub, (splitVecFlat Q P).apply_symm_apply]
        · funext i; dsimp only; split_ifs <;> first | rfl | omega | (congr 1; apply Fin.ext; dsimp only; omega) }
  have hofFn_symm : ∀ (mode : Bool) (w : Fin Lwit → Bool) (b : Fin Q → Bool)
      (pays : Fin Q → Fin P → Bool) (pad : Fin rem → Bool),
      List.ofFn (toTuple.symm (mode, w, b, pays, pad)) =
        mode :: (List.ofFn w ++ (List.ofFn b ++ (List.ofFn ((splitVecFlat Q P).symm pays) ++ List.ofFn pad))) := by
    intro mode w b pays pad
    apply List.ext_getElem
    · simp [rawN, hLtot]; omega
    · intro i hi₁ _
      cases i with
      | zero => simp [toTuple]
      | succ k =>
        simp only [List.getElem_ofFn, List.getElem_cons_succ, List.getElem_append, List.length_append,
          List.length_ofFn, toTuple, Equiv.coe_fn_symm_mk]
        dsimp only [rawN] at *
        split_ifs <;> first
          | rfl
          | contradiction
          | omega
          | (congr 1; apply Fin.ext; dsimp only; omega)
          | exact congrArg ((splitVecFlat Q P).symm pays) (Fin.ext (by dsimp only; omega))
  -- Evaluate `decUnitSign (compileOracleWordSign ...)` on any tuple, then sum out `(pad, pays, b, w, mode)`.
  have hinner : ∀ (mode : Bool) (w : Fin Lwit → Bool),
      ∑ b : Fin Q → Bool, ∑ pays : Fin Q → Fin P → Bool, ∑ pad : Fin rem → Bool,
        decUnitSign (compileOracleWordSign M W_O x
          (mode :: (List.ofFn w ++ (List.ofFn b ++
            (List.ofFn ((splitVecFlat Q P).symm pays) ++ List.ofFn pad))))) =
      if wordToBool (runProg O (if mode then M.accProg else M.rejProg) (pairWord x (List.ofFn w))).val = true then
        if mode then (1 : ℤ) else -1
      else 0 := by
    intro mode w
    set prog := if mode then M.accProg else M.rejProg
    set z := pairWord x (List.ofFn w)
    set valCap := z.length + Q + 1
    -- Collapse `pad` sum: only `pad = fun _ => false` survives (`card = 1`).
    have hpad_sum : ∀ (b : Fin Q → Bool) (pays : Fin Q → Fin P → Bool),
        ∑ pad : Fin rem → Bool,
          decUnitSign (compileOracleWordSign M W_O x
            (mode :: (List.ofFn w ++ (List.ofFn b ++
              (List.ofFn ((splitVecFlat Q P).symm pays) ++ List.ofFn pad))))) =
        let p := simPure Q valCap (List.ofFn b) prog 0 z
        if p.2.2.1 && allFalse ((List.ofFn b).drop p.2.1) &&
            allFalse ((List.ofFn ((splitVecFlat Q P).symm pays)).drop (p.2.1 * P)) &&
            wordToBool p.1 then
          (if mode then (1 : ℤ) else -1) *
            queryProdSign W_O P (List.ofFn b) (List.ofFn ((splitVecFlat Q P).symm pays)) 0 p.2.2.2
        else 0 := by
      intro b pays
      set bTape := List.ofFn b
      set pTape := List.ofFn ((splitVecFlat Q P).symm pays)
      have hterm : ∀ pad : Fin rem → Bool,
          decUnitSign (compileOracleWordSign M W_O x (mode :: (List.ofFn w ++ (bTape ++ (pTape ++ List.ofFn pad))))) =
          if allFalse (List.ofFn pad) = true then
            let p := simPure Q valCap bTape prog 0 z
            if p.2.2.1 && allFalse (bTape.drop p.2.1) &&
                allFalse (pTape.drop (p.2.1 * P)) && wordToBool p.1 then
              (if mode then (1 : ℤ) else -1) * queryProdSign W_O P bTape pTape 0 p.2.2.2
            else 0
          else 0 := by
        intro pad
        unfold compileOracleWordSign
        simp only [List.headD_cons, List.tail_cons, List.isEmpty_cons, Bool.not_false, Bool.true_and,
          takeUnary_eq, dropUnary_eq, List.length_replicate, btUnaryMul_len, List.length_cons]
        have hLw : (List.ofFn w).length = M.witC * (x.length + 1) ^ M.witD := List.length_ofFn
        have hLb : bTape.length = Q := List.length_ofFn
        have hLp : pTape.length = Q * P := List.length_ofFn
        have hQlen : (List.replicate Q true).length = Q := List.length_replicate
        have hPlen : (true :: true :: List.replicate Lmax true).length = P := by simp [P]; omega
        rw [List.take_left' hLw, List.drop_left' hLw, List.take_left' hLb, List.drop_left' hLb,
          show Q * (W_O.witC * (Q + 1) ^ W_O.witD + 1 + 1) = Q * P by dsimp only [P, Lmax]; ring,
          List.take_left' hLp, List.drop_left' hLp]
        have hvc_rep : (true :: (List.replicate z.length true ++ List.replicate Q true)) =
            List.replicate valCap true := by
          rw [← List.replicate_add]; rfl
        have hP_rep : (true :: true :: List.replicate Lmax true) = List.replicate P true := by
          dsimp only [P]; rw [show 2 + Lmax = (Lmax + 1) + 1 by omega]; rfl
        have hprog_sel :
            (if mode = true then
              simProgW W_O (List.replicate Q true) (true :: (List.replicate z.length true ++ List.replicate Q true))
                (true :: true :: List.replicate Lmax true) bTape pTape M.accProg [] [true, true] z
            else
              simProgW W_O (List.replicate Q true) (true :: (List.replicate z.length true ++ List.replicate Q true))
                (true :: true :: List.replicate Lmax true) bTape pTape M.rejProg [] [true, true] z) =
            simProgW W_O (List.replicate Q true) (List.replicate valCap true)
              (List.replicate P true) bTape pTape prog (List.replicate 0 true) [true, true] z := by
          rw [hvc_rep, hP_rep]; cases mode <;> rfl
        rw [hprog_sel]
        have hfact := simProgW_eq_simPure W_O Q valCap P bTape pTape prog 0 [true, true] z (Or.inl rfl)
        obtain ⟨hval, hused, hok, hsu, hlen, hql, hdec⟩ := hfact
        set p := simPure Q valCap bTape prog 0 z
        rw [hval, hused, hok]
        have hunused : unusedSlotsZeroW (true :: true :: List.replicate Lmax true)
            (List.replicate p.2.1 true) bTape pTape =
            (allFalse (bTape.drop p.2.1) && allFalse (pTape.drop (p.2.1 * P))) := by
          unfold unusedSlotsZeroW
          rw [hP_rep, dropUnary_eq, dropUnary_eq, btUnaryMul_len, List.length_replicate, List.length_replicate]
        rw [hunused]
        by_cases hpf : allFalse (List.ofFn pad) = true
        · simp only [hpf, Bool.true_and, ↓reduceIte]
          by_cases hokAll : (p.2.2.1 && allFalse (bTape.drop p.2.1) &&
              allFalse (pTape.drop (p.2.1 * P)) && wordToBool p.1) = true
          · have hokAll' := hokAll; simp only [Bool.and_eq_true] at hokAll'
            have hokAll'' : ((p.2.2.1 && (allFalse (bTape.drop p.2.1) && allFalse (pTape.drop (p.2.1 * P)))) &&
                wordToBool p.1) = true := by simp [hokAll'.1.1.1, hokAll'.1.1.2, hokAll'.1.2, hokAll'.2]
            simp only [hokAll, hokAll'', ↓reduceIte]
            have hsign_val := hdec hokAll'.1.1.1
            have hneg_eq : ∀ s : Word, (s = [true, true] ∨ s = [false, true] ∨ s = [false, false]) →
                decUnitSign (negSignW s) = -decUnitSign s := fun s hs => by
              rcases hs with rfl | rfl | rfl <;> rfl
            have hdec1 : decUnitSign [true, true] = 1 := rfl
            cases mode
            · simp only [Bool.false_eq_true, ↓reduceIte, hneg_eq _ hsu, hsign_val, hdec1]; ring
            · simp only [↓reduceIte, hsign_val, hdec1]
          · have hokAll'' : ((p.2.2.1 && (allFalse (bTape.drop p.2.1) && allFalse (pTape.drop (p.2.1 * P)))) &&
                wordToBool p.1) = false := by
              rw [← Bool.and_assoc p.2.2.1]
              exact Bool.eq_false_iff.mpr hokAll
            simp only [hokAll, hokAll'', Bool.false_eq_true, ↓reduceIte]; rfl
        · simp [hpf, decUnitSign]
      simp_rw [hterm]
      rw [← Finset.sum_filter, Finset.sum_const, card_filter_allFalse_eq_one rem, one_smul]
    simp_rw [hpad_sum]
    -- Now sum over `pays : Fin Q → Fin P → Bool` for each fixed `b : Fin Q → Bool` using `Fintype.prod_sum`!
    have hpays_sum : ∀ b : Fin Q → Bool,
        ∑ pays : Fin Q → Fin P → Bool,
          (let p := simPure Q valCap (List.ofFn b) prog 0 z
           if p.2.2.1 && allFalse ((List.ofFn b).drop p.2.1) &&
               allFalse ((List.ofFn ((splitVecFlat Q P).symm pays)).drop (p.2.1 * P)) &&
               wordToBool p.1 then
             (if mode then (1 : ℤ) else -1) *
               queryProdSign W_O P (List.ofFn b) (List.ofFn ((splitVecFlat Q P).symm pays)) 0 p.2.2.2
           else 0) =
        let p := simPure Q valCap (List.ofFn b) prog 0 z
        if p.2.2.1 = true ∧ allFalse ((List.ofFn b).drop p.2.1) = true ∧
            wordToBool p.1 = true ∧
            (∀ j : Fin Q, (hj : j.val < p.2.2.2.length) → b j = O (p.2.2.2[j.val]'hj)) then
          if mode then (1 : ℤ) else -1
        else 0 := by
      intro b
      set p := simPure Q valCap (List.ofFn b) prog 0 z
      have hmeta := simProgW_eq_simPure W_O Q valCap P (List.ofFn b) [] prog 0 [true, true] z (Or.inl rfl)
      have hlen_p : p.2.1 = p.2.2.2.length := by simpa using hmeta.2.2.2.2.1
      have hql_p : ∀ q ∈ p.2.2.2, q.length ≤ Q := hmeta.2.2.2.2.2.1
      have hQ_le : p.2.1 ≤ Q := by
        have h1 := (simProgW_inv W_O (List.replicate Q true) (List.replicate valCap true)
          (List.replicate P true) (List.ofFn b) [] prog (List.replicate 0 true) [true, true] z
          (Nat.zero_le _) (le_refl 2)).2.1
        rw [hmeta.2.1] at h1; simpa using h1
      by_cases hpre : p.2.2.1 = true ∧ allFalse ((List.ofFn b).drop p.2.1) = true ∧ wordToBool p.1 = true
      · rcases hpre with ⟨hok, hbdrop, hvalT⟩
        -- Factor each term as `(if mode then 1 else -1) * ∏ j : Fin Q, f_j (pays j)`.
        let slotFactor (j : Fin Q) (pay : Fin P → Bool) : ℤ :=
          if hlt : j.val < p.2.2.2.length then
            decUnitSign (slotPayloadSignW W_O (p.2.2.2[j.val]'hlt) (b j) (List.ofFn pay))
          else
            if allFalse (List.ofFn pay) = true then 1 else 0
        have hprod_eq : ∀ pays : Fin Q → Fin P → Bool,
            (if p.2.2.1 && allFalse ((List.ofFn b).drop p.2.1) &&
                allFalse ((List.ofFn ((splitVecFlat Q P).symm pays)).drop (p.2.1 * P)) &&
                wordToBool p.1 then
              (if mode then (1 : ℤ) else -1) *
                queryProdSign W_O P (List.ofFn b) (List.ofFn ((splitVecFlat Q P).symm pays)) 0 p.2.2.2
            else 0) =
            (if mode then (1 : ℤ) else -1) * ∏ j : Fin Q, slotFactor j (pays j) := by
          intro pays
          simp only [hok, hbdrop, hvalT, Bool.true_and, Bool.and_true]
          have hqprod : queryProdSign W_O P (List.ofFn b) (List.ofFn ((splitVecFlat Q P).symm pays)) 0 p.2.2.2 =
              ∏ j ∈ Finset.univ.filter (fun j : Fin Q => j.val < p.2.2.2.length),
                slotFactor j (pays j) := by
            have hgen : ∀ (qs : List Word) (idx : ℕ) (hle : idx + qs.length ≤ Q),
                queryProdSign W_O P (List.ofFn b) (List.ofFn ((splitVecFlat Q P).symm pays)) idx qs =
                ∏ k : Fin qs.length,
                  decUnitSign (slotPayloadSignW W_O (qs[k.val]'k.isLt)
                    (b ⟨idx + k.val, by omega⟩) (List.ofFn (pays ⟨idx + k.val, by omega⟩))) := by
              intro qs; induction qs with
              | nil => intro _ _; simp [queryProdSign]
              | cons q qs ih =>
                intro idx hle
                simp only [queryProdSign, List.length_cons] at hle ⊢
                have hidx_lt : idx < Q := by omega
                have hb_at : ((List.ofFn b).drop idx).headD false = b ⟨idx, hidx_lt⟩ := by
                  rw [List.drop_eq_getElem_cons (by simp; omega), List.headD_cons, List.getElem_ofFn]
                have hp_at : ((List.ofFn ((splitVecFlat Q P).symm pays)).drop (idx * P)).take P =
                    List.ofFn (pays ⟨idx, hidx_lt⟩) := ofFn_splitVecFlat_slice pays ⟨idx, hidx_lt⟩
                rw [hb_at, hp_at, ih (idx + 1) (by omega), Fin.prod_univ_succ]
                congr 1
                refine Finset.prod_congr rfl fun k _ => ?_
                have hadd : idx + 1 + k.val = idx + (k.val + 1) := by omega
                simp [hadd]
            rw [hgen p.2.2.2 0 (by omega)]
            refine Finset.prod_bij (fun (k : Fin p.2.2.2.length) _ => (⟨k.val, by omega⟩ : Fin Q))
              (fun k _ => by simp [k.isLt])
              (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin Q → ℕ) h))
              (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun k _ => by simp [slotFactor, k.isLt])
          have hsplitP : ∏ j : Fin Q, slotFactor j (pays j) =
              (∏ j ∈ Finset.univ.filter (fun j : Fin Q => j.val < p.2.2.2.length), slotFactor j (pays j)) *
              (∏ j ∈ Finset.univ.filter (fun j : Fin Q => ¬ j.val < p.2.2.2.length), slotFactor j (pays j)) :=
            (Finset.prod_filter_mul_prod_filter_not Finset.univ _ _).symm
          rw [hsplitP, ← hqprod]
          by_cases hun : allFalse ((List.ofFn ((splitVecFlat Q P).symm pays)).drop (p.2.1 * P)) = true
          · have hun' := (allFalse_drop_splitVecFlat pays p.2.1 hQ_le).mp hun
            have htail1 : ∏ j ∈ Finset.univ.filter (fun j : Fin Q => ¬ j.val < p.2.2.2.length),
                slotFactor j (pays j) = 1 := by
              refine Finset.prod_eq_one fun j hj => ?_
              have hge : ¬ j.val < p.2.2.2.length := (Finset.mem_filter.mp hj).2
              simp only [slotFactor, hge, ↓reduceDIte, hun' j (by omega), ↓reduceIte]
            simp only [hun, ↓reduceIte, htail1, mul_one]
          · have hnot : ¬ ∀ j : Fin Q, p.2.1 ≤ j.val → allFalse (List.ofFn (pays j)) = true := by
              rwa [← allFalse_drop_splitVecFlat pays p.2.1 hQ_le]
            push Not at hnot
            rcases hnot with ⟨j₀, hj₀ge, hj₀ne⟩
            have htail0 : ∏ j ∈ Finset.univ.filter (fun j : Fin Q => ¬ j.val < p.2.2.2.length),
                slotFactor j (pays j) = 0 := by
              refine Finset.prod_eq_zero (i := j₀) (by simp; omega) ?_
              have hge : ¬ j₀.val < p.2.2.2.length := by omega
              have hneF : allFalse (List.ofFn (pays j₀)) = false := Bool.eq_false_iff.mpr hj₀ne
              simp only [slotFactor, hge, ↓reduceDIte, hneF, Bool.false_eq_true, ↓reduceIte]
            have hunF : allFalse ((List.ofFn ((splitVecFlat Q P).symm pays)).drop (p.2.1 * P)) = false :=
              Bool.eq_false_iff.mpr hun
            simp only [hunF, Bool.false_eq_true, ↓reduceIte, htail0, mul_zero]
        simp_rw [hprod_eq, ← Finset.mul_sum, ← Fintype.prod_sum]
        have hfac_sum : ∀ j : Fin Q, ∑ pay : Fin P → Bool, slotFactor j pay =
            if hlt : j.val < p.2.2.2.length then
              if b j = O (p.2.2.2[j.val]'hlt) then (1 : ℤ) else 0
            else 1 := by
          intro j
          by_cases hlt : j.val < p.2.2.2.length
          · simp only [slotFactor, hlt, ↓reduceDIte]
            have hqlen : (p.2.2.2[j.val]'hlt).length ≤ Q := hql_p _ (List.getElem_mem hlt)
            have hwle : W_O.witLen (p.2.2.2[j.val]'hlt) ≤ Lmax :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
            rw [sum_slotPayloadSignW W_O hwle (b j), hWO]
            cases b j <;> cases O (p.2.2.2[j.val]'hlt) <;> simp
          · simp only [slotFactor, hlt, ↓reduceDIte, Finset.sum_boole, card_filter_allFalse_eq_one P]
            simp
        simp_rw [hfac_sum]
        by_cases hall : ∀ j : Fin Q, (hj : j.val < p.2.2.2.length) → b j = O (p.2.2.2[j.val]'hj)
        · have hprod1 : ∏ j : Fin Q, (if hlt : j.val < p.2.2.2.length then
              if b j = O (p.2.2.2[j.val]'hlt) then (1 : ℤ) else 0 else 1) = 1 :=
            Finset.prod_eq_one fun j _ => by
              by_cases hlt : j.val < p.2.2.2.length
              · simp only [hlt, ↓reduceDIte, hall j hlt, ↓reduceIte]
              · simp only [hlt, ↓reduceDIte]
          have hok_all : p.2.2.1 = true ∧ allFalse ((List.ofFn b).drop p.2.1) = true ∧
              wordToBool p.1 = true ∧
              ∀ j : Fin Q, (hj : j.val < p.2.2.2.length) → b j = O (p.2.2.2[j.val]'hj) :=
            ⟨hok, hbdrop, hvalT, hall⟩
          rw [hprod1, mul_one]; simp only [eq_true hok_all, ↓reduceIte]
        · push Not at hall
          rcases hall with ⟨j₀, hj₀, hne⟩
          have hprod0 : ∏ j : Fin Q, (if hlt : j.val < p.2.2.2.length then
              if b j = O (p.2.2.2[j.val]'hlt) then (1 : ℤ) else 0 else 1) = 0 :=
            Finset.prod_eq_zero (i := j₀) (Finset.mem_univ _) (by simp only [hj₀, ↓reduceDIte, hne, ↓reduceIte])
          have hnotAll : ¬ (p.2.2.1 = true ∧ allFalse ((List.ofFn b).drop p.2.1) = true ∧
              wordToBool p.1 = true ∧
              ∀ j : Fin Q, (hj : j.val < p.2.2.2.length) → b j = O (p.2.2.2[j.val]'hj)) :=
            fun h => hne (h.2.2.2 j₀ hj₀)
          rw [hprod0, mul_zero]; simp only [hnotAll, ↓reduceIte]
      · have hnot : ¬ (p.2.2.1 = true ∧ allFalse ((List.ofFn b).drop p.2.1) = true ∧ wordToBool p.1 = true) := hpre
        have hzero : ∀ pays : Fin Q → Fin P → Bool,
            (if p.2.2.1 && allFalse ((List.ofFn b).drop p.2.1) &&
                allFalse ((List.ofFn ((splitVecFlat Q P).symm pays)).drop (p.2.1 * P)) &&
                wordToBool p.1 then
              (if mode then (1 : ℤ) else -1) *
                queryProdSign W_O P (List.ofFn b) (List.ofFn ((splitVecFlat Q P).symm pays)) 0 p.2.2.2
            else 0) = 0 := fun pays => by
          have hcF : (p.2.2.1 && allFalse ((List.ofFn b).drop p.2.1) &&
              allFalse ((List.ofFn ((splitVecFlat Q P).symm pays)).drop (p.2.1 * P)) &&
              wordToBool p.1) = false := by
            apply Bool.eq_false_iff.mpr; intro ht
            simp only [Bool.and_eq_true] at ht
            exact hnot ⟨ht.1.1.1, ht.1.1.2, ht.2⟩
          rw [hcF]; rfl
        simp_rw [hzero]; simp only [Finset.sum_const_zero]
        have hnot' : ¬ (p.2.2.1 = true ∧ allFalse ((List.ofFn b).drop p.2.1) = true ∧
            wordToBool p.1 = true ∧
            ∀ j : Fin Q, (hj : j.val < p.2.2.2.length) → b j = O (p.2.2.2[j.val]'hj)) :=
          fun h => hnot ⟨h.1, h.2.1, h.2.2.1⟩
        simp only [hnot', ↓reduceIte]
    simp_rw [hpays_sum]
    -- Collapse the `b : Fin Q → Bool` sum to the unique honest answer vector `bStar`!
    let rHon := runProg O prog z
    have hsteps : rHon.steps ≤ Q := by
      have hbnd := M.stepBound O x (List.ofFn w) List.length_ofFn
      cases mode
      · simpa [rHon, prog, z, Q] using hbnd.2
      · simpa [rHon, prog, z, Q] using hbnd.1
    have hqcnt : rHon.queries.length ≤ Q := le_trans (runProg_queryCount_le O prog z) hsteps
    let bStar : Fin Q → Bool := fun j =>
      if h : j.val < rHon.queries.length then O (rHon.queries[j.val]'h) else false
    have hbStar_sim : simPure Q valCap (List.ofFn bStar) prog 0 z =
        (rHon.val, rHon.queries.length, true, rHon.queries) := by
      have h := simPure_of_honest O Q valCap (List.ofFn bStar) prog 0 z
        (by dsimp only [rHon] at hqcnt; omega) hsteps
        (by dsimp only [valCap, rHon] at hsteps ⊢; omega) (by dsimp only [valCap]; omega)
        (fun j hj => by
          have hjQ : j < Q := by dsimp only [rHon] at hqcnt; omega
          rw [Nat.zero_add, List.drop_eq_getElem_cons (by simp; exact hjQ), List.headD_cons, List.getElem_ofFn]
          dsimp only [bStar, rHon]; simp only [hj, ↓reduceDIte])
      simpa [rHon] using h
    rw [Finset.sum_eq_single bStar]
    · rw [hbStar_sim]
      have hdropF : allFalse ((List.ofFn bStar).drop rHon.queries.length) = true := by
        rw [allFalse_eq_true_iff]
        intro bit hbit
        rw [List.mem_iff_getElem] at hbit
        rcases hbit with ⟨off, hoff, rfl⟩
        simp only [List.getElem_drop, List.getElem_ofFn, bStar]
        have hnot : ¬ (rHon.queries.length + off < rHon.queries.length) := by omega
        simp only [hnot, ↓reduceDIte]
      have hallStar : ∀ j : Fin Q, (hj : j.val < rHon.queries.length) → bStar j = O (rHon.queries[j.val]'hj) :=
        fun j hj => by dsimp only [bStar]; simp only [hj, ↓reduceDIte]
      by_cases hv : wordToBool rHon.val = true
      · dsimp only [rHon] at hv hdropF hallStar ⊢
        simp only [true_and, hdropF, hv, eq_true hallStar, and_self, ↓reduceIte]
      · have hvF : wordToBool (runProg O prog z).val = false := Bool.eq_false_iff.mpr hv
        dsimp only [rHon] at hdropF hallStar ⊢
        simp only [true_and, hvF, Bool.false_eq_true, and_false, false_and, ↓reduceIte]
    · intro b _ hne
      by_cases hcond : (simPure Q valCap (List.ofFn b) prog 0 z).2.2.1 = true ∧
          allFalse ((List.ofFn b).drop (simPure Q valCap (List.ofFn b) prog 0 z).2.1) = true ∧
          wordToBool (simPure Q valCap (List.ofFn b) prog 0 z).1 = true ∧
          ∀ j : Fin Q, (hj : j.val < (simPure Q valCap (List.ofFn b) prog 0 z).2.2.2.length) →
            b j = O ((simPure Q valCap (List.ofFn b) prog 0 z).2.2.2[j.val]'hj)
      · simp only [hcond, ↓reduceIte]; exfalso
        rcases hcond with ⟨hok, hbdrop, _, hagree⟩
        have hb_drop_eq : ∀ j : ℕ, (hj : j < (simPure Q valCap (List.ofFn b) prog 0 z).2.2.2.length) →
            ((List.ofFn b).drop (0 + j)).headD false =
              O ((simPure Q valCap (List.ofFn b) prog 0 z).2.2.2[j]'hj) := by
          intro j hj
          have hlen_p :=
            (simProgW_eq_simPure W_O Q valCap P (List.ofFn b) [] prog 0 [true, true] z (Or.inl rfl)).2.2.2.2.1
          have hQ_le : (simPure Q valCap (List.ofFn b) prog 0 z).2.1 ≤ Q := by
            have h1 := (simProgW_inv W_O (List.replicate Q true) (List.replicate valCap true)
              (List.replicate P true) (List.ofFn b) [] prog (List.replicate 0 true) [true, true] z
              (Nat.zero_le _) (le_refl 2)).2.1
            have h2 :=
              (simProgW_eq_simPure W_O Q valCap P (List.ofFn b) [] prog 0 [true, true] z (Or.inl rfl)).2.1
            rw [h2] at h1; simpa using h1
          have hjQ : j < Q := by omega
          rw [Nat.zero_add, List.drop_eq_getElem_cons (by simp; omega), List.headD_cons, List.getElem_ofFn]
          exact hagree ⟨j, hjQ⟩ hj
        obtain ⟨_, hi_eq, hqs_eq⟩ := simPure_unique_of_ok O Q valCap (List.ofFn b) prog 0 z hok hb_drop_eq
        apply hne
        funext j
        by_cases hj : j.val < rHon.queries.length
        · have hj' : j.val < (simPure Q valCap (List.ofFn b) prog 0 z).2.2.2.length := by rwa [hqs_eq]
          have hbj := hagree j hj'
          simp only [bStar, hj, ↓reduceDIte]
          simpa [hqs_eq] using hbj
        · simp only [bStar, hj, ↓reduceDIte]
          have hmem : b j ∈ (List.ofFn b).drop (simPure Q valCap (List.ofFn b) prog 0 z).2.1 := by
            rw [List.mem_iff_getElem]
            refine ⟨j.val - rHon.queries.length, by dsimp only [rHon] at hj ⊢; simp [hi_eq]; omega, ?_⟩
            dsimp only [rHon] at hj ⊢
            simp [hi_eq, Nat.add_sub_of_le (Nat.le_of_not_lt hj)]
          exact (allFalse_eq_true_iff _).mp hbdrop _ hmem
      · simp only [hcond, ↓reduceIte]
    · intro hm; exact absurd (Finset.mem_univ bStar) hm
  -- Final assembly: reindex `Fin Ltot → Bool` via `toTuple` and evaluate outer `(mode, w)` sums!
  rw [hgap_sum]
  have hrew : ∑ fullW : Fin Ltot → Bool, decUnitSign (compileOracleWordSign M W_O x (List.ofFn fullW)) =
      ∑ t : Bool × (Fin Lwit → Bool) × (Fin Q → Bool) × (Fin Q → Fin P → Bool) × (Fin rem → Bool),
        decUnitSign (compileOracleWordSign M W_O x
          (t.1 :: (List.ofFn t.2.1 ++ (List.ofFn t.2.2.1 ++
            (List.ofFn ((splitVecFlat Q P).symm t.2.2.2.1) ++ List.ofFn t.2.2.2.2))))) :=
    Fintype.sum_equiv toTuple _ _ fun fullW => by
      have hlist : List.ofFn fullW = (toTuple fullW).1 :: (List.ofFn (toTuple fullW).2.1 ++
          (List.ofFn (toTuple fullW).2.2.1 ++
            (List.ofFn ((splitVecFlat Q P).symm (toTuple fullW).2.2.2.1) ++
              List.ofFn (toTuple fullW).2.2.2.2))) := by
        simpa [toTuple.symm_apply_apply] using hofFn_symm (toTuple fullW).1 (toTuple fullW).2.1
          (toTuple fullW).2.2.1 (toTuple fullW).2.2.2.1 (toTuple fullW).2.2.2.2
      rw [hlist]
  rw [hrew, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp_rw [hinner]
  rw [Fintype.sum_bool]
  unfold ClockedOracleGapPMachine.gap ClockedOracleGapPMachine.acc ClockedOracleGapPMachine.rej
  have hT : ∑ w : Fin Lwit → Bool,
      (if wordToBool (runProg O M.accProg (pairWord x (List.ofFn w))).val = true then (1 : ℤ) else 0) =
      (((Finset.univ : Finset (Fin Lwit → Bool)).filter
        (fun w => wordToBool (runProg O M.accProg (pairWord x (List.ofFn w))).val = true)).card : ℤ) := by
    rw [Finset.sum_boole]
  have hF : ∑ w : Fin Lwit → Bool,
      (if wordToBool (runProg O M.rejProg (pairWord x (List.ofFn w))).val = true then (-1 : ℤ) else 0) =
      -(((Finset.univ : Finset (Fin Lwit → Bool)).filter
        (fun w => wordToBool (runProg O M.rejProg (pairWord x (List.ofFn w))).val = true)).card : ℤ) := by
    have h1 : ∀ w : Fin Lwit → Bool,
        (if wordToBool (runProg O M.rejProg (pairWord x (List.ofFn w))).val = true then (-1 : ℤ) else 0) =
        -(if wordToBool (runProg O M.rejProg (pairWord x (List.ofFn w))).val = true then (1 : ℤ) else 0) :=
      fun _ => by split_ifs <;> ring
    simp_rw [h1, Finset.sum_neg_distrib, Finset.sum_boole]
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [hT, hF]; ring

end SPPOracleSimulator

/-! ## Section 4: Re-Anchored `SPP` Lowness and `P^{SPP} ⊆ SPP` Flagship Theorems -/

section ReAnchoredSPPLowness

/-- **`GapP^{SPP} ⊆ GapP` (`clocked_gapP_oracle_spp_subset_gapP`):**
Every function in `InClockedGapP_Oracle O` relative to an oracle `O ∈ InClockedSPP` lies in
unrelativized `InClockedGapP`. -/
theorem clocked_gapP_oracle_spp_subset_gapP {O : Word → Bool} {f : Word → ℤ}
    (hO : InClockedSPP O) (hf : InClockedGapP_Oracle O f) : InClockedGapP f := by
  rcases hO with ⟨W_O, hWO⟩
  rcases hf with ⟨M, hM⟩
  exact ⟨compileClockedOracleGap M W_O, fun x => (compileClockedOracleGap_gap M W_O hWO x).trans (hM x)⟩

/-- **`SPP^{SPP} ⊆ SPP` (`clocked_spp_oracle_spp_subset_spp`):**
Clocked `SPP` is self-low. -/
theorem clocked_spp_oracle_spp_subset_spp {O L : Word → Bool}
    (hO : InClockedSPP O) (hL : InClockedSPP_Oracle O L) : InClockedSPP L := by
  rcases hO with ⟨W_O, hWO⟩
  rcases hL with ⟨M, hM⟩
  exact ⟨compileClockedOracleGap M W_O, fun x => (compileClockedOracleGap_gap M W_O hWO x).trans (hM x)⟩

/-- **`Mod_k P^{SPP} ⊆ Mod_k P` (`clocked_modkP_oracle_spp_subset_modkP`):**
Clocked `SPP` is low for `Mod_k P` for every integer `k ≥ 2`. -/
theorem clocked_modkP_oracle_spp_subset_modkP {k : ℕ} (hk : 2 ≤ k) {O L : Word → Bool}
    (hO : InClockedSPP O) (hL : InClockedModkP_Oracle k O L) : InClockedModkP k L := by
  rcases hO with ⟨W_O, hWO⟩
  rcases hL with ⟨M, hM⟩
  let Mcomp := compileClockedOracleGap M.toOracleGap W_O
  refine ⟨gapToSharpModClocked k Mcomp, fun x => ?_⟩
  have hmod := clocked_gapP_to_sharpP_mod_k hk Mcomp x
  have hgap : Mcomp.gap x = (M.count O x : ℤ) :=
    (compileClockedOracleGap_gap M.toOracleGap W_O hWO x).trans (M.toOracleGap_gap O x)
  rw [hgap] at hmod
  have hnatMod : (gapToSharpModClocked k Mcomp).count x % k = M.count O x % k := by
    have h1 : (((gapToSharpModClocked k Mcomp).count x % k : ℕ) : ℤ) = ((M.count O x % k : ℕ) : ℤ) := by
      simpa [Int.ModEq] using hmod
    exact Nat.cast_injective h1
  have hx := hM x
  cases hLx : L x <;> simp [hLx, hnatMod] at hx ⊢ <;> exact hx

/-- **`⊕P^{SPP} ⊆ ⊕P` (`clocked_parityP_oracle_spp_subset_parityP`):**
Clocked `SPP` is low for `⊕P`. -/
theorem clocked_parityP_oracle_spp_subset_parityP {O L : Word → Bool}
    (hO : InClockedSPP O) (hL : InClockedParityP_Oracle O L) : InClockedParityP L :=
  clocked_modkP_oracle_spp_subset_modkP (le_refl 2) hO hL

/-- **`C=P^{SPP} ⊆ C=P` (`clocked_cEqP_oracle_spp_subset_cEqP`):**
Clocked `SPP` is low for `C=P`. -/
theorem clocked_cEqP_oracle_spp_subset_cEqP {O L : Word → Bool}
    (hO : InClockedSPP O) (hL : InClockedCEqP_Oracle O L) : InClockedCEqP L := by
  rcases hO with ⟨W_O, hWO⟩
  rcases hL with ⟨M, hM⟩
  exact ⟨compileClockedOracleGap M W_O, fun x => by
    rw [compileClockedOracleGap_gap M W_O hWO x]; exact hM x⟩

/-- **`PP^{SPP} ⊆ PP` (`clocked_pp_oracle_spp_subset_pp`):**
Clocked `SPP` is low for `PP`. -/
theorem clocked_pp_oracle_spp_subset_pp {O L : Word → Bool}
    (hO : InClockedSPP O) (hL : InClockedPP_Oracle O L) : InClockedPP L := by
  rcases hO with ⟨W_O, hWO⟩
  rcases hL with ⟨M, hM⟩
  exact ⟨compileClockedOracleGap M W_O, fun x => by
    rw [compileClockedOracleGap_gap M W_O hWO x]; exact hM x⟩

/-- **Re-Anchored Turing-Reduction Closure (`clocked_spp_closed_under_polyTuringRed`):**
`P^{SPP} ⊆ SPP`: if `L ≤_T^P O` via a clocked polynomial-step `OracleProg` and `O ∈ InClockedSPP`,
then `L ∈ InClockedSPP`. -/
theorem clocked_spp_closed_under_polyTuringRed {L O : Word → Bool}
    (hred : ClockedPolyTuringRed L O) (hO : InClockedSPP O) : InClockedSPP L :=
  clocked_spp_oracle_spp_subset_spp hO (clocked_polyTuringRed_to_spp_oracle hred)

/-- **Re-Anchored Flagship Lowness Theorem (`clocked_ak06_SPP_low_for_SPP_ParityP_CEqP_PP`):**
Every language `O ∈ InClockedSPP` (in particular `GraphIsomorphismWord`) is simultaneously low
for `GapP`, `SPP`, `Mod_k P` (every `k ≥ 2`), `⊕P`, `C=P`, and `PP`, and closed under clocked
polynomial-time Turing reductions (`P^O ⊆ SPP`). -/
theorem clocked_ak06_SPP_low_for_SPP_ParityP_CEqP_PP {O : Word → Bool} (hO : InClockedSPP O) :
    (∀ f, InClockedGapP_Oracle O f → InClockedGapP f) ∧
    (∀ L, InClockedSPP_Oracle O L → InClockedSPP L) ∧
    (∀ k, 2 ≤ k → ∀ L, InClockedModkP_Oracle k O L → InClockedModkP k L) ∧
    (∀ L, InClockedParityP_Oracle O L → InClockedParityP L) ∧
    (∀ L, InClockedCEqP_Oracle O L → InClockedCEqP L) ∧
    (∀ L, InClockedPP_Oracle O L → InClockedPP L) ∧
    (∀ L, ClockedPolyTuringRed L O → InClockedSPP L) :=
  ⟨fun _ hf => clocked_gapP_oracle_spp_subset_gapP hO hf,
   fun _ hL => clocked_spp_oracle_spp_subset_spp hO hL,
   fun _ hk _ hL => clocked_modkP_oracle_spp_subset_modkP hk hO hL,
   fun _ hL => clocked_parityP_oracle_spp_subset_parityP hO hL,
   fun _ hL => clocked_cEqP_oracle_spp_subset_cEqP hO hL,
   fun _ hL => clocked_pp_oracle_spp_subset_pp hO hL,
   fun _ hr => clocked_spp_closed_under_polyTuringRed hr hO⟩

/-- **Specialized Arvind–Kurur (2006) Lowness Corollary for Graph Isomorphism:**
`GraphIsomorphismWord` is unconditionally low for clocked `GapP`, `SPP`, `Mod_k P` (`k ≥ 2`),
`⊕P`, `C=P`, and `PP`, and every language polynomial-time Turing reducible to `GI` lies in
`InClockedSPP`. -/
theorem clocked_ak06_gi_low_for_counting_classes :
    (∀ f, InClockedGapP_Oracle GraphIsomorphismWord f → InClockedGapP f) ∧
    (∀ L, InClockedSPP_Oracle GraphIsomorphismWord L → InClockedSPP L) ∧
    (∀ k, 2 ≤ k → ∀ L, InClockedModkP_Oracle k GraphIsomorphismWord L → InClockedModkP k L) ∧
    (∀ L, InClockedParityP_Oracle GraphIsomorphismWord L → InClockedParityP L) ∧
    (∀ L, InClockedCEqP_Oracle GraphIsomorphismWord L → InClockedCEqP L) ∧
    (∀ L, InClockedPP_Oracle GraphIsomorphismWord L → InClockedPP L) ∧
    (∀ L, ClockedPolyTuringRed L GraphIsomorphismWord → InClockedSPP L) :=
  clocked_ak06_SPP_low_for_SPP_ParityP_CEqP_PP clocked_ak06_gi_in_spp

end ReAnchoredSPPLowness

end PNP.ClockedAK06OracleSPPLownessTheorem
