/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AK06UniqueSGSTableAndSPPCore
import PNP.AK06ParityModPAndLownessTheorem
import PNP.HeytingFPBinaryBridge
import PNP.ImpagliazzoFiveWorldsCore
import PNP.BogdanovTrevisanAMDerandCore
import PNP.Hema87StrongExpHierCore

/-!
# Clocked `GapP`, `SPP`, `⊕P`, `Mod_k P`, and Adaptive Oracle Self-Lowness Repair for Arvind–Kurur (2006)

This module provides additive refutations of the unclocked sized-family counting-class definitions
in `PNP.AK06UniqueSGSTableAndSPPCore` and `PNP.AK06ParityModPAndLownessTheorem`, followed by a
strictly `Type 0` clocked replacement backed by physical `BinaryMachine.Program` transducers
(`PNP.HeytingFPBinaryBridge.BMPolyTimeFn` / `CorePolyTimeFn`) and explicit step-bounded oracle
programs (`PNP.Hema87.OracleProg`), re-anchoring V. Arvind and Piyush P. Kurur,
*Graph Isomorphism is in SPP*, *Information and Computation* **204**(5):835–852 (2006),
`doi:10.1016/j.ic.2006.02.002`:

1. **Additive Refutations of Unclocked `AK06` Classes (`Section 1`):**
   - `ak06_unclocked_inSPP_collapses_all`: every sized predicate `L : ∀ n, Inst n → Prop` lies in
     the unclocked `InSPP`.
   - `ak06_unclocked_inGapP_collapses_bounded`: every integer family `f` bounded in magnitude by
     `2 ^ (c * (n + 1) ^ d)` lies in the unclocked `InGapP`.
   - `ak06_unclocked_all_classes_collapse`: unclocked `InSPP`, `InParityP`, `InModkP`, `InLWPP`,
     `InCEqP`, `InPP`, `InP`, `InNP`, and `InPH` all collapse to every predicate.
2. **Strictly `Type 0` Clocked `GapP`/`#P` Carriers & Countable Anti-Collapse (`Section 2`):**
   - Defines `ClockedGapPMachine` and `ClockedSharpPMachine` carrying solely finite `BinaryMachine`
     transition tables, polynomial witness-length clocks, polynomial evaluation clocks, and
     halting certificates (zero unclocked function fields).
   - Defines `InClockedGapP`, `InClockedSPP`, `InClockedModkP`, `InClockedParityP`, `InClockedLWPP`,
     `InClockedCEqP`, and `InClockedPP`, proves `clocked_spp_closed_under_complement` and all
     counting-class inclusions (`SPP ⊆ LWPP ∩ (⋂_{k ≥ 2} Mod_k P) ∩ ⊕P ∩ C=P ∩ PP`), and proves
     countable anti-collapse (`clocked_gapp_anti_collapse`: `∃ L, ¬ InClockedPP L ∧ ¬ InClockedSPP L`).
3. **Compiled `F_SPP_exec` Witness for `GraphIsomorphismWord ∈ InClockedSPP` (`Section 3`):**
   - Fixes a canonical polynomial-length bitstring encoding of graph pairs (`encGraphPair`) and
     fixed-width `n`-bit unary witness encodings for `AK06Witness n`, compiling every permutation,
     sifting, closure, greedy left-coset minimization, and `C_full` leaf-sign predicate into
     `CorePolyTimeFn` / `BinaryMachine.Program`.
   - Re-anchors `clocked_ak06_gi_in_spp` and `clocked_ak06_gi_in_parityP_and_all_modkP` by exact
     bijection with `ak06_acc_sub_rej_eq_F_SPP` and `F_SPP_exec_eq_F_SPP`.
4. **Companion Relativized `SPP` Lowness Module (`PNP.ClockedAK06OracleSPPLownessTheorem`):**
   - Builds directly on the `ClockedGapPMachine` / `ClockedSharpPMachine` / `InClocked*` carriers
     and `clocked_ak06_gi_in_spp` exported here to formalize `ClockedOracleGapPMachine` over
     `PNP.Hema87.OracleProg`, prove countable relativized anti-collapse, compile the adaptive
     oracle-selector simulator into `ClockedGapPMachine`, and re-anchor
     `clocked_ak06_SPP_low_for_SPP_ParityP_CEqP_PP` and `clocked_spp_closed_under_polyTuringRed`.
-/

set_option autoImplicit false

namespace PNP.ClockedAK06GapPAndSPPLownessRepair

open scoped BigOperators
open PNP.AK06SchreierSimsCosetMinCore
open PNP.AK06UniqueSGSTableAndSPPCore
open PNP.AK06ParityModPAndLownessTheorem
open PNP.BinaryMachine (Program)
open PNP.HeytingRefutationLattice
  (Word pairWord fstWord sndWord isPairWord pairWord_length fstWord_pairWord sndWord_pairWord
    fstWord_length_le sndWord_length_le isPairWord_pairWord)
open PNP.HeytingFPBinaryBridge
  (evalTransducer BMTransducerWitness BMPolyTimeFn CorePolyTimeFn corePolyTimeFn_iff_bmPolyTimeFn
    core_id core_const core_consBit core_headBit core_tailW core_isNil core_fst core_snd
    core_comp core_consBit_of core_tailW_of core_isNil_of core_fst_of core_snd_of
    core_pair core_append core_eq core_ite core_iteBool core_loopBits_bounded)
open PNP.ImpagliazzoFiveWorldsCore
  (takeUnary takeUnary_eq dropUnary dropUnary_eq unaryLe unaryLe_eq revWord revWord_eq
    core_revWord core_takeUnary core_dropUnary core_unaryLe core_boundedIndexFold
    core_unaryId core_zeroRep core_log2)
open PNP.BogdanovTrevisanAMDerandCore
  (btUnaryMul btUnaryMul_len btUnaryMul_allTrue core_btUnaryMul
    core_andBit core_orBit core_notBit core_eqBit core_polyUnary)

/-! ## Section 1: Additive Refutations of Unclocked `AK06` Counting Classes -/

section UnclockedRefutations

/-- **Additive Refutation (`ak06_unclocked_inSPP_collapses_all`):**
Because `AK06UniqueSGSTableAndSPPCore.GapPWitnessFamily` permits arbitrary unclocked Boolean leaf
functions `acc, rej : ∀ {n}, Inst n → Witness n → Bool`, **every** sized predicate
`L : ∀ n, Inst n → Prop` vacuously inhabits the unclocked `InSPP`. -/
theorem ak06_unclocked_inSPP_collapses_all {Inst : ℕ → Type} (L : ∀ n, Inst n → Prop) :
    AK06UniqueSGSTableAndSPPCore.InSPP L := by
  classical
  let M : GapPWitnessFamily Inst :=
    { Witness := fun _ => Unit
      fintypeWitness := fun _ => inferInstance
      polyC := 0
      polyD := 0
      card_le := fun _ => by simp
      acc := fun {n} x _ => decide (L n x)
      rej := fun _ _ => false }
  refine ⟨M, fun n x => ?_⟩
  have hgap : M.gap x = if L n x then 1 else 0 := by
    unfold GapPWitnessFamily.gap M
    dsimp only
    by_cases hLx : L n x <;> simp [hLx]
  rw [hgap]
  exact ⟨fun h => by simp [h], fun h => by simp [h]⟩

/-- **Additive Refutation (`ak06_unclocked_inGapP_collapses_bounded`):**
Every integer-valued function family `f : ∀ n, Inst n → ℤ` whose magnitude satisfies
`(f n x).natAbs ≤ 2 ^ (c * (n + 1) ^ d)` vacuously lies in the unclocked `InGapP`. -/
theorem ak06_unclocked_inGapP_collapses_bounded {Inst : ℕ → Type}
    (f : ∀ n, Inst n → ℤ) (c d : ℕ)
    (hbound : ∀ n x, (f n x).natAbs ≤ 2 ^ (c * (n + 1) ^ d)) :
    AK06UniqueSGSTableAndSPPCore.InGapP f := by
  let M : GapPWitnessFamily Inst :=
    { Witness := fun n => Fin (2 ^ (c * (n + 1) ^ d))
      fintypeWitness := fun _ => inferInstance
      polyC := c
      polyD := d
      card_le := fun n => by simp
      acc := fun {n} x w => decide (0 ≤ f n x ∧ w.val < (f n x).natAbs)
      rej := fun {n} x w => decide (f n x < 0 ∧ w.val < (f n x).natAbs) }
  refine ⟨M, fun n x => ?_⟩
  unfold GapPWitnessFamily.gap M
  dsimp only
  have hcard_lt : ∀ (m : ℕ), m ≤ 2 ^ (c * (n + 1) ^ d) →
      ((Finset.univ : Finset (Fin (2 ^ (c * (n + 1) ^ d)))).filter
        (fun w => w.val < m)).card = m := by
    intro m hm
    have hbij :
        ((Finset.univ : Finset (Fin (2 ^ (c * (n + 1) ^ d)))).filter (fun w => w.val < m)).card =
          (Finset.univ : Finset (Fin m)).card := by
      refine Finset.card_bij (fun w hw => ⟨w.val, (Finset.mem_filter.mp hw).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro w₁ _ w₂ _ heq
        exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro u _
        refine ⟨⟨u.val, lt_of_lt_of_le u.isLt hm⟩, ?_, ?_⟩
        · simp [u.isLt]
        · exact Fin.ext rfl
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  by_cases hnonneg : 0 ≤ f n x
  · have hnotneg : ¬ (f n x < 0) := not_lt.mpr hnonneg
    have hacc :
        ((Finset.univ : Finset (Fin (2 ^ (c * (n + 1) ^ d)))).filter
          (fun w => decide (0 ≤ f n x ∧ w.val < (f n x).natAbs) = true)).card =
        (f n x).natAbs := by
      simpa [hnonneg] using hcard_lt (f n x).natAbs (hbound n x)
    have hrej :
        ((Finset.univ : Finset (Fin (2 ^ (c * (n + 1) ^ d)))).filter
          (fun w => decide (f n x < 0 ∧ w.val < (f n x).natAbs) = true)).card = 0 := by
      simp [hnotneg]
    rw [hacc, hrej]
    omega
  · have hneg : f n x < 0 := lt_of_not_ge hnonneg
    have hacc :
        ((Finset.univ : Finset (Fin (2 ^ (c * (n + 1) ^ d)))).filter
          (fun w => decide (0 ≤ f n x ∧ w.val < (f n x).natAbs) = true)).card = 0 := by
      simp [hnonneg]
    have hrej :
        ((Finset.univ : Finset (Fin (2 ^ (c * (n + 1) ^ d)))).filter
          (fun w => decide (f n x < 0 ∧ w.val < (f n x).natAbs) = true)).card =
        (f n x).natAbs := by
      simpa [hneg] using hcard_lt (f n x).natAbs (hbound n x)
    rw [hacc, hrej]
    omega

/-- **Complete Unclocked Class Collapse (`ak06_unclocked_all_classes_collapse`):**
Every unclocked complexity class defined in `PNP.AK06UniqueSGSTableAndSPPCore` and
`PNP.AK06ParityModPAndLownessTheorem` (`InSPP`, `InParityP`, `InModkP`, `InLWPP`, `InCEqP`,
`InPP`, `InP`, `InNP`, `InPH`) collapses to the set of ALL predicates `L : ∀ n, Inst n → Prop`. -/
theorem ak06_unclocked_all_classes_collapse {Inst : ℕ → Type} (L : ∀ n, Inst n → Prop) :
    AK06UniqueSGSTableAndSPPCore.InSPP L ∧
    AK06ParityModPAndLownessTheorem.InParityP L ∧
    (∀ k : ℕ, 2 ≤ k → AK06ParityModPAndLownessTheorem.InModkP k L) ∧
    AK06ParityModPAndLownessTheorem.InLWPP L ∧
    AK06ParityModPAndLownessTheorem.InCEqP L ∧
    AK06ParityModPAndLownessTheorem.InPP L ∧
    AK06ParityModPAndLownessTheorem.InP L ∧
    AK06ParityModPAndLownessTheorem.InNP L ∧
    AK06ParityModPAndLownessTheorem.InPH L := by
  classical
  have hspp : AK06UniqueSGSTableAndSPPCore.InSPP L := ak06_unclocked_inSPP_collapses_all L
  have hP : AK06ParityModPAndLownessTheorem.InP L :=
    ⟨fun n x => decide (L n x), fun n x => by simp⟩
  have hNP : AK06ParityModPAndLownessTheorem.InNP L := by
    let M : OracleGapPWitnessFamily Inst (fun _ => Unit) :=
      { Witness := fun _ => Unit
        fintypeWitness := fun _ => inferInstance
        polyC := 0
        polyD := 0
        card_le := fun _ => by simp
        qCount := fun _ => 0
        qPolyC := 0
        qPolyD := 0
        qCount_le := fun _ => le_refl 0
        qSize := fun _ => 0
        sPolyC := 1
        sPolyD := 0
        qSize_le := fun _ => by simp
        nextQuery := fun _ _ r _ => Fin.elim0 r
        acc := fun {n} x _ _ => decide (L n x)
        rej := fun _ _ _ => false }
    exact ⟨M, fun n x => by simp [M]⟩
  have hPH : AK06ParityModPAndLownessTheorem.InPH L := ⟨0, InSigmaP.zero hP⟩
  exact ⟨hspp, spp_subset_parityP hspp, fun k hk => spp_subset_modkP hspp hk,
    spp_subset_lwpp hspp, spp_subset_cEqP hspp, spp_subset_pp hspp, hP, hNP, hPH⟩

end UnclockedRefutations

/-! ## Section 2: Strictly `Type 0` Clocked `GapP`/`#P` Carriers & Countable Anti-Collapse -/

section ClockedGapPCarriers

/-- Strictly `Type 0` polynomial-time clocked `GapP` machine backed by physical `BinaryMachine`
transducers:
- witness bit-length on input `x` is `witC * (x.length + 1) ^ witD`;
- accepting and rejecting leaves on `pairWord x w` are computed by physical `BinaryMachine.Program`
  transducers `accProg`, `rejProg` guaranteed to halt with a single Boolean bit within polynomial
  transition budgets `accC * (z.length + 1) ^ accD` and `rejC * (z.length + 1) ^ rejD`.
Zero unclocked function fields appear anywhere in this structure. -/
structure ClockedGapPMachine : Type where
  -- Polynomial witness bit-length coefficient.
  witC : ℕ
  -- Polynomial witness bit-length degree.
  witD : ℕ
  -- Physical `BinaryMachine` accepting-leaf transducer.
  accProg : BinaryMachine.Program
  -- Accepting-leaf polynomial clock coefficient.
  accC : ℕ
  -- Accepting-leaf polynomial clock degree.
  accD : ℕ
  -- Totality certificate: `accProg` halts with `[b]` within its polynomial clock.
  accHalts : ∀ z : Word, ∃ b : Bool,
    evalTransducer accProg z (accC * (z.length + 1) ^ accD) = some [b]
  -- Physical `BinaryMachine` rejecting-leaf transducer.
  rejProg : BinaryMachine.Program
  -- Rejecting-leaf polynomial clock coefficient.
  rejC : ℕ
  -- Rejecting-leaf polynomial clock degree.
  rejD : ℕ
  -- Totality certificate: `rejProg` halts with `[b]` within its polynomial clock.
  rejHalts : ∀ z : Word, ∃ b : Bool,
    evalTransducer rejProg z (rejC * (z.length + 1) ^ rejD) = some [b]

/-- Witness bit-length `witC * (x.length + 1) ^ witD` of a `ClockedGapPMachine` on input `x`. -/
def ClockedGapPMachine.witLen (M : ClockedGapPMachine) (x : Word) : ℕ :=
  M.witC * (x.length + 1) ^ M.witD

/-- Decoded accepting-leaf Boolean value on encoded input-witness packet `z`. -/
def ClockedGapPMachine.accBit (M : ClockedGapPMachine) (z : Word) : Bool :=
  evalTransducer M.accProg z (M.accC * (z.length + 1) ^ M.accD) == some [true]

/-- Decoded rejecting-leaf Boolean value on encoded input-witness packet `z`. -/
def ClockedGapPMachine.rejBit (M : ClockedGapPMachine) (z : Word) : Bool :=
  evalTransducer M.rejProg z (M.rejC * (z.length + 1) ^ M.rejD) == some [true]

/-- Exact transducer equation for `M.accBit`. -/
theorem ClockedGapPMachine.eval_accProg (M : ClockedGapPMachine) (z : Word) :
    evalTransducer M.accProg z (M.accC * (z.length + 1) ^ M.accD) = some [M.accBit z] := by
  obtain ⟨b, hb⟩ := M.accHalts z
  unfold ClockedGapPMachine.accBit
  rw [hb]
  cases b <;> rfl

/-- Exact transducer equation for `M.rejBit`. -/
theorem ClockedGapPMachine.eval_rejProg (M : ClockedGapPMachine) (z : Word) :
    evalTransducer M.rejProg z (M.rejC * (z.length + 1) ^ M.rejD) = some [M.rejBit z] := by
  obtain ⟨b, hb⟩ := M.rejHalts z
  unfold ClockedGapPMachine.rejBit
  rw [hb]
  cases b <;> rfl

/-- Every `ClockedGapPMachine`'s accepting-leaf predicate compiles to `CorePolyTimeFn`. -/
theorem ClockedGapPMachine.accBit_core (M : ClockedGapPMachine) :
    CorePolyTimeFn (fun z => [M.accBit z]) :=
  (corePolyTimeFn_iff_bmPolyTimeFn _).mpr ⟨⟨M.accProg, M.accC, M.accD, M.eval_accProg⟩⟩

/-- Every `ClockedGapPMachine`'s rejecting-leaf predicate compiles to `CorePolyTimeFn`. -/
theorem ClockedGapPMachine.rejBit_core (M : ClockedGapPMachine) :
    CorePolyTimeFn (fun z => [M.rejBit z]) :=
  (corePolyTimeFn_iff_bmPolyTimeFn _).mpr ⟨⟨M.rejProg, M.rejC, M.rejD, M.eval_rejProg⟩⟩

/-- Accepting-leaf predicate on `(x, w)`. -/
def ClockedGapPMachine.acc (M : ClockedGapPMachine) (x w : Word) : Bool :=
  M.accBit (pairWord x w)

/-- Rejecting-leaf predicate on `(x, w)`. -/
def ClockedGapPMachine.rej (M : ClockedGapPMachine) (x w : Word) : Bool :=
  M.rejBit (pairWord x w)

/-- Gap value `#(acc x) - #(rej x)` over all binary witnesses `w : Fin (M.witLen x) → Bool`. -/
def ClockedGapPMachine.gap (M : ClockedGapPMachine) (x : Word) : ℤ :=
  (((Finset.univ : Finset (Fin (M.witLen x) → Bool)).filter
    (fun w => M.acc x (List.ofFn w) = true)).card : ℤ) -
  (((Finset.univ : Finset (Fin (M.witLen x) → Bool)).filter
    (fun w => M.rej x (List.ofFn w) = true)).card : ℤ)

/-- Constructs a `ClockedGapPMachine` from `CorePolyTimeFn` accepting and rejecting predicates. -/
noncomputable def ClockedGapPMachine.ofCore (witC witD : ℕ)
    (accFn rejFn : Word → Word → Bool)
    (hacc : CorePolyTimeFn (fun z => [accFn (fstWord z) (sndWord z)]))
    (hrej : CorePolyTimeFn (fun z => [rejFn (fstWord z) (sndWord z)])) :
    ClockedGapPMachine :=
  let wA := Classical.choice ((corePolyTimeFn_iff_bmPolyTimeFn _).mp hacc)
  let wR := Classical.choice ((corePolyTimeFn_iff_bmPolyTimeFn _).mp hrej)
  { witC := witC
    witD := witD
    accProg := wA.prog
    accC := wA.coeff
    accD := wA.deg
    accHalts := fun z => ⟨accFn (fstWord z) (sndWord z), wA.spec z⟩
    rejProg := wR.prog
    rejC := wR.coeff
    rejD := wR.deg
    rejHalts := fun z => ⟨rejFn (fstWord z) (sndWord z), wR.spec z⟩ }

/-- Pointwise accepting-leaf specification of `ClockedGapPMachine.ofCore`. -/
theorem ClockedGapPMachine.ofCore_acc (witC witD : ℕ)
    (accFn rejFn : Word → Word → Bool)
    (hacc : CorePolyTimeFn (fun z => [accFn (fstWord z) (sndWord z)]))
    (hrej : CorePolyTimeFn (fun z => [rejFn (fstWord z) (sndWord z)]))
    (x w : Word) :
    (ClockedGapPMachine.ofCore witC witD accFn rejFn hacc hrej).acc x w = accFn x w := by
  unfold ClockedGapPMachine.acc ClockedGapPMachine.accBit ClockedGapPMachine.ofCore
  dsimp only
  have hspec := (Classical.choice ((corePolyTimeFn_iff_bmPolyTimeFn _).mp hacc)).spec (pairWord x w)
  rw [hspec, fstWord_pairWord, sndWord_pairWord]
  cases accFn x w <;> rfl

/-- Pointwise rejecting-leaf specification of `ClockedGapPMachine.ofCore`. -/
theorem ClockedGapPMachine.ofCore_rej (witC witD : ℕ)
    (accFn rejFn : Word → Word → Bool)
    (hacc : CorePolyTimeFn (fun z => [accFn (fstWord z) (sndWord z)]))
    (hrej : CorePolyTimeFn (fun z => [rejFn (fstWord z) (sndWord z)]))
    (x w : Word) :
    (ClockedGapPMachine.ofCore witC witD accFn rejFn hacc hrej).rej x w = rejFn x w := by
  unfold ClockedGapPMachine.rej ClockedGapPMachine.rejBit ClockedGapPMachine.ofCore
  dsimp only
  have hspec := (Classical.choice ((corePolyTimeFn_iff_bmPolyTimeFn _).mp hrej)).spec (pairWord x w)
  rw [hspec, fstWord_pairWord, sndWord_pairWord]
  cases rejFn x w <;> rfl

/-- Strictly `Type 0` polynomial-time clocked `#P` machine backed by a physical `BinaryMachine`
transducer (zero unclocked function fields). -/
structure ClockedSharpPMachine : Type where
  -- Polynomial witness bit-length coefficient.
  witC : ℕ
  -- Polynomial witness bit-length degree.
  witD : ℕ
  -- Physical `BinaryMachine` accepting-leaf transducer.
  accProg : BinaryMachine.Program
  -- Accepting-leaf polynomial clock coefficient.
  accC : ℕ
  -- Accepting-leaf polynomial clock degree.
  accD : ℕ
  -- Totality certificate: `accProg` halts with `[b]` within its polynomial clock.
  accHalts : ∀ z : Word, ∃ b : Bool,
    evalTransducer accProg z (accC * (z.length + 1) ^ accD) = some [b]

/-- Witness bit-length `witC * (x.length + 1) ^ witD` of a `ClockedSharpPMachine` on input `x`. -/
def ClockedSharpPMachine.witLen (M : ClockedSharpPMachine) (x : Word) : ℕ :=
  M.witC * (x.length + 1) ^ M.witD

/-- Decoded accepting-leaf Boolean value on packet `z`. -/
def ClockedSharpPMachine.accBit (M : ClockedSharpPMachine) (z : Word) : Bool :=
  evalTransducer M.accProg z (M.accC * (z.length + 1) ^ M.accD) == some [true]

/-- Accepting-leaf predicate on `(x, w)`. -/
def ClockedSharpPMachine.acc (M : ClockedSharpPMachine) (x w : Word) : Bool :=
  M.accBit (pairWord x w)

/-- Unsigned accepting-witness count `#(acc x)` over `Fin (M.witLen x) → Bool`. -/
def ClockedSharpPMachine.count (M : ClockedSharpPMachine) (x : Word) : ℕ :=
  ((Finset.univ : Finset (Fin (M.witLen x) → Bool)).filter
    (fun w => M.acc x (List.ofFn w) = true)).card

/-- Constructs a `ClockedSharpPMachine` from a `CorePolyTimeFn` accepting predicate. -/
noncomputable def ClockedSharpPMachine.ofCore (witC witD : ℕ)
    (accFn : Word → Word → Bool)
    (hacc : CorePolyTimeFn (fun z => [accFn (fstWord z) (sndWord z)])) :
    ClockedSharpPMachine :=
  let wA := Classical.choice ((corePolyTimeFn_iff_bmPolyTimeFn _).mp hacc)
  { witC := witC
    witD := witD
    accProg := wA.prog
    accC := wA.coeff
    accD := wA.deg
    accHalts := fun z => ⟨accFn (fstWord z) (sndWord z), wA.spec z⟩ }

/-- Pointwise accepting-leaf specification of `ClockedSharpPMachine.ofCore`. -/
theorem ClockedSharpPMachine.ofCore_acc (witC witD : ℕ)
    (accFn : Word → Word → Bool)
    (hacc : CorePolyTimeFn (fun z => [accFn (fstWord z) (sndWord z)]))
    (x w : Word) :
    (ClockedSharpPMachine.ofCore witC witD accFn hacc).acc x w = accFn x w := by
  unfold ClockedSharpPMachine.acc ClockedSharpPMachine.accBit ClockedSharpPMachine.ofCore
  dsimp only
  have hspec := (Classical.choice ((corePolyTimeFn_iff_bmPolyTimeFn _).mp hacc)).spec (pairWord x w)
  rw [hspec, fstWord_pairWord, sndWord_pairWord]
  cases accFn x w <;> rfl

/-- Clocked `GapP`: functions `f : Word → ℤ` realized by a `ClockedGapPMachine`. -/
def InClockedGapP (f : Word → ℤ) : Prop :=
  ∃ M : ClockedGapPMachine, ∀ x : Word, M.gap x = f x

/-- Clocked `SPP`: languages `L : Word → Bool` whose indicator is realized by a
`ClockedGapPMachine` with gap `1` on `L x = true` and `0` on `L x = false`. -/
def InClockedSPP (L : Word → Bool) : Prop :=
  ∃ M : ClockedGapPMachine, ∀ x : Word, M.gap x = if L x then 1 else 0

/-- Clocked `Mod_k P` (`k ≥ 2`): languages decided modulo `k` by a `ClockedSharpPMachine`. -/
def InClockedModkP (k : ℕ) (L : Word → Bool) : Prop :=
  ∃ M : ClockedSharpPMachine, ∀ x : Word, M.count x % k ≠ 0 ↔ L x = true

/-- Clocked `⊕P`: `InClockedModkP 2`. -/
def InClockedParityP (L : Word → Bool) : Prop :=
  InClockedModkP 2 L

/-- Clocked `LWPP`: languages realized by a `ClockedGapPMachine` with length-only non-vanishing
target `h : ℕ → ℤ`. -/
def InClockedLWPP (L : Word → Bool) : Prop :=
  ∃ (M : ClockedGapPMachine) (h : ℕ → ℤ),
    (∀ n, h n ≠ 0) ∧ ∀ x : Word, M.gap x = if L x then h x.length else 0

/-- Clocked `C=P`: languages characterized by `M.gap x = 0` for a `ClockedGapPMachine`. -/
def InClockedCEqP (L : Word → Bool) : Prop :=
  ∃ M : ClockedGapPMachine, ∀ x : Word, M.gap x = 0 ↔ L x = true

/-- Clocked `PP`: languages characterized by `0 < M.gap x` for a `ClockedGapPMachine`. -/
def InClockedPP (L : Word → Bool) : Prop :=
  ∃ M : ClockedGapPMachine, ∀ x : Word, 0 < M.gap x ↔ L x = true

/-- `ClockedGapPMachine` is countable because every field is a finite tuple of `ℕ` and
`BinaryMachine.Program` plus proof-irrelevant halting certificates. -/
instance instCountableClockedGapPMachine : Countable ClockedGapPMachine := by
  let f : ClockedGapPMachine →
      ℕ × ℕ × BinaryMachine.Program × ℕ × ℕ × BinaryMachine.Program × ℕ × ℕ :=
    fun M => (M.witC, M.witD, M.accProg, M.accC, M.accD, M.rejProg, M.rejC, M.rejD)
  have hf : Function.Injective f := by
    intro M₁ M₂ h
    cases M₁; cases M₂
    simp only [f, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl
  exact Function.Injective.countable hf

/-- `ClockedSharpPMachine` is countable. -/
instance instCountableClockedSharpPMachine : Countable ClockedSharpPMachine := by
  let f : ClockedSharpPMachine → ℕ × ℕ × BinaryMachine.Program × ℕ × ℕ :=
    fun M => (M.witC, M.witD, M.accProg, M.accC, M.accD)
  have hf : Function.Injective f := by
    intro M₁ M₂ h
    cases M₁; cases M₂
    simp only [f, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
    rfl
  exact Function.Injective.countable hf

/-- Every `InClockedSPP` language lies in `InClockedLWPP`. -/
theorem clocked_spp_subset_lwpp {L : Word → Bool} (hL : InClockedSPP L) :
    InClockedLWPP L := by
  rcases hL with ⟨M, hM⟩
  exact ⟨M, fun _ => 1, fun _ => one_ne_zero, hM⟩

/-- Every `InClockedSPP` language lies in `InClockedPP`. -/
theorem clocked_spp_subset_pp {L : Word → Bool} (hL : InClockedSPP L) :
    InClockedPP L := by
  rcases hL with ⟨M, hM⟩
  refine ⟨M, fun x => ?_⟩
  rw [hM x]
  cases L x <;> simp

/-- All-`false` test `w == List.replicate w.length false`. -/
def allFalse (w : Word) : Bool :=
  w == List.replicate w.length false

/-- Exact characterization of `allFalse`. -/
theorem allFalse_eq_true_iff (w : Word) :
    allFalse w = true ↔ ∀ b ∈ w, b = false := by
  unfold allFalse
  rw [beq_iff_eq]
  constructor
  · intro h b hb
    rw [h] at hb
    exact List.eq_of_mem_replicate hb
  · intro h
    exact List.eq_replicate_iff.mpr ⟨rfl, h⟩

/-- `allFalse` of a `CorePolyTimeFn` output is `CorePolyTimeFn`. -/
theorem core_allFalse {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [allFalse (f x)]) :=
  core_eq hf (core_zeroRep hf)

/-- All-`true` test `w == List.replicate w.length true`. -/
def allTrue (w : Word) : Bool :=
  w == List.replicate w.length true

/-- Exact characterization of `allTrue`. -/
theorem allTrue_eq_true_iff (w : Word) :
    allTrue w = true ↔ ∀ b ∈ w, b = true := by
  unfold allTrue
  rw [beq_iff_eq]
  constructor
  · intro h b hb
    rw [h] at hb
    exact List.eq_of_mem_replicate hb
  · intro h
    exact List.eq_replicate_iff.mpr ⟨rfl, h⟩

/-- `allTrue` of a `CorePolyTimeFn` output is `CorePolyTimeFn`. -/
theorem core_allTrue {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [allTrue (f x)]) :=
  core_eq hf (core_unaryId hf)

/-- `headD false` of a `CorePolyTimeFn` output is `CorePolyTimeFn`. -/
theorem core_headD_false {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun z => [(f z).headD false]) :=
  (core_eq (core_comp core_headBit hf) (core_const [true])).of_eq fun z => by
    cases f z with
    | nil => rfl
    | cons b _ => cases b <;> rfl

private def finAddEquiv (a b : ℕ) : (Fin (a + b) → Bool) ≃ (Fin a → Bool) × (Fin b → Bool) where
  toFun w := (fun i => w ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩,
              fun i => w ⟨a + i.val, Nat.add_lt_add_left i.isLt a⟩)
  invFun p i := if h : i.val < a then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - a, by omega⟩
  left_inv w := by
    funext i; by_cases h : i.val < a
    · simp [h]
    · have hi : (⟨a + (i.val - a), by omega⟩ : Fin (a + b)) = i := Fin.ext (by dsimp only; omega)
      simp [h, hi]
  right_inv := fun ⟨u, v⟩ => Prod.ext
    (funext fun i => by dsimp only; simp [i.isLt])
    (funext fun i => by
      dsimp only
      have h : ¬ (a + i.val < a) := by omega
      simp only [h, ↓reduceDIte, Nat.add_sub_cancel_left])

private theorem ofFn_finAddEquiv_symm {a b : ℕ} (p : (Fin a → Bool) × (Fin b → Bool)) :
    List.ofFn ((finAddEquiv a b).symm p) = List.ofFn p.1 ++ List.ofFn p.2 := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    have hi' : i < a + b := by simpa using hi₁
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    change (if h : i < a then p.1 ⟨i, h⟩ else p.2 ⟨i - a, by omega⟩) = _
    split_ifs <;> rfl

private theorem ofFn_finAddEquiv {a b : ℕ} (w : Fin (a + b) → Bool) :
    List.ofFn w = List.ofFn (finAddEquiv a b w).1 ++ List.ofFn (finAddEquiv a b w).2 := by
  simpa [(finAddEquiv a b).symm_apply_apply] using ofFn_finAddEquiv_symm (finAddEquiv a b w)

/-- Helper: counting over `Fin (a + b) → Bool` with a fixed predicate on the `a`-bit prefix and
an all-`false` requirement on the `b`-bit suffix equals counting over `Fin a → Bool`. -/
theorem card_filter_pad_zero {a b : ℕ} (P : Word → Bool) :
    ((Finset.univ : Finset (Fin (a + b) → Bool)).filter (fun w =>
      (P ((List.ofFn w).take a) && allFalse ((List.ofFn w).drop a)) = true)).card =
    ((Finset.univ : Finset (Fin a → Bool)).filter (fun u => P (List.ofFn u) = true)).card := by
  refine Finset.card_bij (fun w _ => (finAddEquiv a b w).1) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hw ⊢
    rw [ofFn_finAddEquiv w, List.take_left' (by simp)] at hw; exact hw.1
  · intro w₁ hw₁ w₂ hw₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
      allFalse_eq_true_iff] at hw₁ hw₂
    apply (finAddEquiv a b).injective
    refine Prod.ext heq (funext fun i => ?_)
    have h1 : (finAddEquiv a b w₁).2 i = false := by
      apply hw₁.2; rw [ofFn_finAddEquiv w₁, List.drop_left' (by simp), List.mem_ofFn]; exact ⟨i, rfl⟩
    have h2 : (finAddEquiv a b w₂).2 i = false := by
      apply hw₂.2; rw [ofFn_finAddEquiv w₂, List.drop_left' (by simp), List.mem_ofFn]; exact ⟨i, rfl⟩
    rw [h1, h2]
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine ⟨(finAddEquiv a b).symm (u, fun _ => false), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
      ofFn_finAddEquiv_symm, allFalse_eq_true_iff]
    rw [List.take_left' (List.length_ofFn), List.drop_left' (List.length_ofFn)]
    exact ⟨hu, fun bit hb => by rcases List.mem_ofFn.mp hb with ⟨_, rfl⟩; rfl⟩

/-- Helper: counting the unique all-`false` string of length `L` gives `1`. -/
theorem card_filter_allFalse_eq_one (L : ℕ) :
    ((Finset.univ : Finset (Fin L → Bool)).filter (fun w => allFalse (List.ofFn w) = true)).card = 1 := by
  have hsingle : (Finset.univ : Finset (Fin L → Bool)).filter
      (fun w => allFalse (List.ofFn w) = true) = {fun _ => false} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      allFalse_eq_true_iff]
    exact ⟨fun h => funext fun i => h (w i) (List.mem_ofFn.mpr ⟨i, rfl⟩),
           fun h b hb => by subst h; rcases List.mem_ofFn.mp hb with ⟨_, rfl⟩; rfl⟩
  rw [hsingle, Finset.card_singleton]

/-- Complement construction on `ClockedGapPMachine`: adds one leading sign-selection bit plus
zero-checked padding so `gap = 1 - M.gap x`. -/
noncomputable def complementClockedGap (M : ClockedGapPMachine) : ClockedGapPMachine :=
  let mLen (x : Word) : Word := List.replicate (M.witC * (x.length + 1) ^ M.witD) true
  let accFn (x w : Word) : Bool :=
    match w with
    | [] => false
    | false :: rest => allFalse rest
    | true :: rest => M.rej x (takeUnary (mLen x) rest) && allFalse (dropUnary (mLen x) rest)
  let rejFn (x w : Word) : Bool :=
    match w with
    | [] => false
    | false :: _ => false
    | true :: rest => M.acc x (takeUnary (mLen x) rest) && allFalse (dropUnary (mLen x) rest)
  have hmLen : CorePolyTimeFn (fun z => mLen (fstWord z)) := core_polyUnary M.witC M.witD core_fst
  have htake := core_takeUnary hmLen (core_tailW_of core_snd)
  have hdrop := core_dropUnary hmLen (core_tailW_of core_snd)
  have haccCore : CorePolyTimeFn (fun z => [accFn (fstWord z) (sndWord z)]) :=
    (core_iteBool (core_isNil_of core_snd) (core_const [false])
      (core_iteBool (core_headD_false core_snd)
        (core_andBit ((core_comp M.rejBit_core (core_pair core_fst htake)).of_eq fun _ => rfl)
          (core_allFalse hdrop))
        (core_allFalse (core_tailW_of core_snd)))).of_eq fun z => by
      cases sndWord z with | nil => rfl | cons b _ => cases b <;> rfl
  have hrejCore : CorePolyTimeFn (fun z => [rejFn (fstWord z) (sndWord z)]) :=
    (core_iteBool (core_isNil_of core_snd) (core_const [false])
      (core_iteBool (core_headD_false core_snd)
        (core_andBit ((core_comp M.accBit_core (core_pair core_fst htake)).of_eq fun _ => rfl)
          (core_allFalse hdrop))
        (core_const [false]))).of_eq fun z => by
      cases sndWord z with | nil => rfl | cons b _ => cases b <;> rfl
  ClockedGapPMachine.ofCore (M.witC + 1) M.witD accFn rejFn haccCore hrejCore

/-- Exact gap identity for `complementClockedGap M`: `gap = 1 - M.gap x`. -/
theorem complementClockedGap_gap (M : ClockedGapPMachine) (x : Word) :
    (complementClockedGap M).gap x = 1 - M.gap x := by
  have hpow : 1 ≤ (x.length + 1) ^ M.witD := Nat.one_le_pow M.witD (x.length + 1) (Nat.succ_pos _)
  set L := M.witLen x
  set rem := (x.length + 1) ^ M.witD - 1
  have hL'_eq : (complementClockedGap M).witLen x = 1 + (L + rem) := by
    dsimp only [L, rem, ClockedGapPMachine.witLen, complementClockedGap, ClockedGapPMachine.ofCore]
    rw [Nat.add_mul, one_mul]; omega
  have hsplit : ∀ (P : Word → Bool),
      ((Finset.univ : Finset (Fin (1 + (L + rem)) → Bool)).filter (fun w => P (List.ofFn w) = true)).card =
      ((Finset.univ : Finset (Fin (L + rem) → Bool)).filter (fun u => P (false :: List.ofFn u) = true)).card +
      ((Finset.univ : Finset (Fin (L + rem) → Bool)).filter (fun u => P (true :: List.ofFn u) = true)).card := by
    intro P
    have hbij : ((Finset.univ : Finset (Fin (1 + (L + rem)) → Bool)).filter
        (fun w => P (List.ofFn w) = true)).card =
      ((Finset.univ : Finset ((Fin 1 → Bool) × (Fin (L + rem) → Bool))).filter
        (fun p => P (p.1 0 :: List.ofFn p.2) = true)).card := by
      refine Finset.card_bij (fun w _ => finAddEquiv 1 (L + rem) w) ?_
        (fun _ _ _ _ h => (finAddEquiv _ _).injective h) ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        simpa [ofFn_finAddEquiv w] using hw
      · intro p hp
        refine ⟨(finAddEquiv 1 (L + rem)).symm p, ?_, (finAddEquiv _ _).apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        simpa [ofFn_finAddEquiv_symm p] using hp
    rw [hbij]
    have hsum : ((Finset.univ : Finset ((Fin 1 → Bool) × (Fin (L + rem) → Bool))).filter
        (fun p => P (p.1 0 :: List.ofFn p.2) = true)).card =
        ∑ b : Bool, ((Finset.univ : Finset (Fin (L + rem) → Bool)).filter
          (fun u => P (b :: List.ofFn u) = true)).card := by
      simp only [Finset.card_filter, Fintype.sum_prod_type]
      exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool)
        (fun f : Fin 1 → Bool => ∑ u : Fin (L + rem) → Bool,
          if P (f 0 :: List.ofFn u) = true then (1 : ℕ) else 0)
        (fun b : Bool => ∑ u : Fin (L + rem) → Bool,
          if P (b :: List.ofFn u) = true then (1 : ℕ) else 0)
        fun _ => rfl
    rw [hsum, Fintype.sum_bool, add_comm]
  have hacc_rw : ∀ w : Word, (complementClockedGap M).acc x w =
      match w with
      | [] => false
      | false :: rest => allFalse rest
      | true :: rest => M.rej x (rest.take L) && allFalse (rest.drop L) := by
    intro w; unfold complementClockedGap; rw [ClockedGapPMachine.ofCore_acc]
    cases w with
    | nil => rfl
    | cons b rest => cases b <;> simp [takeUnary_eq, dropUnary_eq, L, ClockedGapPMachine.witLen]
  have hrej_rw : ∀ w : Word, (complementClockedGap M).rej x w =
      match w with
      | [] => false
      | false :: _ => false
      | true :: rest => M.acc x (rest.take L) && allFalse (rest.drop L) := by
    intro w; unfold complementClockedGap; rw [ClockedGapPMachine.ofCore_rej]
    cases w with
    | nil => rfl
    | cons b rest => cases b <;> simp [takeUnary_eq, dropUnary_eq, L, ClockedGapPMachine.witLen]
  unfold ClockedGapPMachine.gap
  rw [hL'_eq, hsplit, hsplit]
  simp_rw [hacc_rw, hrej_rw]
  rw [card_filter_allFalse_eq_one (L + rem),
      card_filter_pad_zero (a := L) (b := rem) (fun u => M.rej x u),
      card_filter_pad_zero (a := L) (b := rem) (fun u => M.acc x u)]
  simp only [Bool.false_eq_true, Finset.filter_false, Finset.card_empty, zero_add]
  push_cast; ring

/-- **Re-Anchored Complement Closure (`clocked_spp_closed_under_complement`):**
`InClockedSPP` is closed under complementation (`co-SPP = SPP`). -/
theorem clocked_spp_closed_under_complement {L : Word → Bool} (hL : InClockedSPP L) :
    InClockedSPP (fun x => !L x) := by
  rcases hL with ⟨M, hM⟩
  refine ⟨complementClockedGap M, fun x => ?_⟩
  rw [complementClockedGap_gap, hM x]; by_cases hLx : L x = true <;> simp [hLx]

/-- Every `InClockedSPP` language lies in `InClockedCEqP`. -/
theorem clocked_spp_subset_cEqP {L : Word → Bool} (hL : InClockedSPP L) :
    InClockedCEqP L := by
  rcases hL with ⟨M, hM⟩
  refine ⟨complementClockedGap M, fun x => ?_⟩
  rw [complementClockedGap_gap, hM x]; cases L x <;> simp

/-- Fixed-constant LSB-first strict inequality test `bitsToNat w < k` on a word `w` of length `m`,
defined by structural recursion on `m` so it compiles directly to `CorePolyTimeFn`. -/
def ltFixedBits : ℕ → ℕ → Word → Bool
  | 0, k, _ => decide (0 < k)
  | m + 1, k, w =>
    if w.headD false then ltFixedBits m (k / 2) w.tail else ltFixedBits m ((k + 1) / 2) w.tail

/-- Exact specification of `ltFixedBits m k w` on words of length `m`. -/
theorem ltFixedBits_spec (m k : ℕ) (w : Word) (hlen : w.length = m) :
    ltFixedBits m k w = decide (PNP.Hema87.bitsToNat w < k) := by
  induction m generalizing k w with
  | zero => cases w with | nil => rfl | cons _ _ => simp at hlen
  | succ m ih =>
    cases w with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [ltFixedBits, List.headD_cons, List.tail_cons, PNP.Hema87.bitsToNat]
      cases b <;> simp [ih _ bs hlen, decide_eq_decide] <;> omega

/-- `ltFixedBits m k (f z)` is `CorePolyTimeFn` for any compile-time constants `m, k` and
`CorePolyTimeFn f`. -/
theorem core_ltFixedBits (m k : ℕ) {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun z => [ltFixedBits m k (f z)]) := by
  induction m generalizing k f with
  | zero => exact core_const [decide (0 < k)]
  | succ m ih =>
    exact (core_iteBool (core_headD_false hf) (ih (k / 2) (core_tailW_of hf))
      (ih ((k + 1) / 2) (core_tailW_of hf))).of_eq fun z => by
      dsimp only [ltFixedBits]; cases (f z).headD false <;> rfl

/-- Modular `ClockedGapPMachine → ClockedSharpPMachine` converter (`gapToSharpModClocked k M`):
prepends `Nat.size k` index bits `j` and accepts on `j = 0` iff `M.acc` and on `1 ≤ j < k` iff
`M.rej`, yielding exact count `#acc + (k - 1) * #rej`. -/
noncomputable def gapToSharpModClocked (k : ℕ) (M : ClockedGapPMachine) : ClockedSharpPMachine :=
  let s := Nat.size k
  let sW := List.replicate s true
  let mLen (x : Word) : Word := List.replicate (M.witC * (x.length + 1) ^ M.witD) true
  let accFn (x w : Word) : Bool :=
    let jW := takeUnary sW w
    let rest := dropUnary sW w
    ltFixedBits s k jW && allFalse (dropUnary (mLen x) rest) &&
      (if allFalse jW then M.acc x (takeUnary (mLen x) rest) else M.rej x (takeUnary (mLen x) rest))
  have hjW := core_takeUnary (core_const sW) core_snd
  have hrest := core_dropUnary (core_const sW) core_snd
  have hmLen : CorePolyTimeFn (fun z => mLen (fstWord z)) := core_polyUnary M.witC M.witD core_fst
  have hu := core_takeUnary hmLen hrest
  have hsel : CorePolyTimeFn (fun z =>
      [if allFalse (takeUnary sW (sndWord z)) then
        M.acc (fstWord z) (takeUnary (mLen (fstWord z)) (dropUnary sW (sndWord z)))
      else M.rej (fstWord z) (takeUnary (mLen (fstWord z)) (dropUnary sW (sndWord z)))]) :=
    (core_iteBool (core_allFalse hjW)
      ((core_comp M.accBit_core (core_pair core_fst hu)).of_eq fun _ => rfl)
      ((core_comp M.rejBit_core (core_pair core_fst hu)).of_eq fun _ => rfl)).of_eq fun z => by
      cases allFalse (takeUnary sW (sndWord z)) <;> rfl
  ClockedSharpPMachine.ofCore (M.witC + s) M.witD accFn
    (core_andBit (core_andBit (core_ltFixedBits s k hjW) (core_allFalse (core_dropUnary hmLen hrest))) hsel)

private theorem bitsToNat_eq_zero_iff_allFalse (w : Word) :
    PNP.Hema87.bitsToNat w = 0 ↔ allFalse w = true := by
  rw [allFalse_eq_true_iff]
  induction w with
  | nil => simp [PNP.Hema87.bitsToNat]
  | cons b bs ih => cases b <;> simp [PNP.Hema87.bitsToNat, ih]

private theorem card_bits_lt_k (k : ℕ) :
    ((Finset.univ : Finset (Fin (Nat.size k) → Bool)).filter
      (fun j => PNP.Hema87.bitsToNat (List.ofFn j) < k)).card = k := by
  set s := Nat.size k
  have hk_lt : k < 2 ^ s := Nat.lt_size_self k
  have hbij : ((Finset.univ : Finset (Fin s → Bool)).filter
      (fun j => PNP.Hema87.bitsToNat (List.ofFn j) < k)).card = (Finset.univ : Finset (Fin k)).card := by
    refine Finset.card_bij
      (fun j hj => ⟨PNP.Hema87.bitsToNat (List.ofFn j), (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro j₁ _ j₂ _ heq
      have hinj : ∀ (n : ℕ) (u v : Word), u.length = n → v.length = n →
          PNP.Hema87.bitsToNat u = PNP.Hema87.bitsToNat v → u = v := by
        intro n; induction n with
        | zero => intro u v hu hv _; cases u <;> cases v <;> simp_all
        | succ n ih =>
          rintro (_ | ⟨a, as⟩) (_ | ⟨b, bs⟩) hu hv h
          · simp at hu
          · simp at hu
          · simp at hv
          · simp only [List.length_cons, Nat.add_right_cancel_iff] at hu hv
            simp only [PNP.Hema87.bitsToNat] at h
            have hab : a = b := by cases a <;> cases b <;> simp at h ⊢ <;> omega
            subst hab
            have htail : PNP.Hema87.bitsToNat as = PNP.Hema87.bitsToNat bs := by
              cases a <;> simp at h <;> omega
            rw [ih as bs hu hv htail]
      have hlist := hinj s _ _ List.length_ofFn List.length_ofFn (congrArg Fin.val heq)
      exact funext fun i => by simpa using congrArg (fun l => l[i.val]?) hlist
    · intro u _
      let j : Fin s → Bool := fun i => (PNP.Hema87.natToBits u.val).getD i.val false
      have hlen_le := PNP.Hema87.natToBits_length_le (lt_trans u.isLt hk_lt)
      have hpad : List.ofFn j =
          PNP.Hema87.natToBits u.val ++ List.replicate (s - (PNP.Hema87.natToBits u.val).length) false := by
        apply List.ext_getElem
        · simp; omega
        · intro i _ _; simp only [List.getElem_ofFn, j, List.getElem_append]
          by_cases hlt : i < (PNP.Hema87.natToBits u.val).length <;>
            simp [hlt, List.getD_eq_getElem?_getD]
      have hbits_pad : ∀ (v : Word) (m : ℕ),
          PNP.Hema87.bitsToNat (v ++ List.replicate m false) = PNP.Hema87.bitsToNat v := by
        intro v m; induction v with
        | nil =>
          simp only [List.nil_append]
          induction m with
          | zero => rfl
          | succ m ihm => simp [List.replicate_succ, PNP.Hema87.bitsToNat, ihm]
        | cons a as ih => simp [List.cons_append, PNP.Hema87.bitsToNat, ih]
      have hval : PNP.Hema87.bitsToNat (List.ofFn j) = u.val := by
        rw [hpad, hbits_pad, PNP.Hema87.bitsToNat_natToBits]
      exact ⟨j, by simp [hval, u.isLt], Fin.ext hval⟩
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- Exact count identity for `gapToSharpModClocked k M` (`1 ≤ k`):
`count x = #acc + (k - 1) * #rej`. -/
theorem gapToSharpModClocked_count {k : ℕ} (hk : 1 ≤ k) (M : ClockedGapPMachine) (x : Word) :
    (gapToSharpModClocked k M).count x =
      ((Finset.univ : Finset (Fin (M.witLen x) → Bool)).filter
        (fun w => M.acc x (List.ofFn w) = true)).card +
      (k - 1) * ((Finset.univ : Finset (Fin (M.witLen x) → Bool)).filter
        (fun w => M.rej x (List.ofFn w) = true)).card := by
  set s := Nat.size k
  set L := M.witLen x
  have hpow : 1 ≤ (x.length + 1) ^ M.witD := Nat.one_le_pow M.witD (x.length + 1) (Nat.succ_pos _)
  have hs_le : s ≤ s * (x.length + 1) ^ M.witD := Nat.le_mul_of_pos_right s hpow
  set rem := s * (x.length + 1) ^ M.witD - s
  have hL'_eq : (gapToSharpModClocked k M).witLen x = s + (L + rem) := by
    dsimp only [L, ClockedSharpPMachine.witLen, ClockedGapPMachine.witLen,
      gapToSharpModClocked, ClockedSharpPMachine.ofCore, rem, s]
    rw [Nat.add_mul]; have hs_le' : k.size ≤ k.size * (x.length + 1) ^ M.witD := hs_le; omega
  have hacc_rw : ∀ w : Word, (gapToSharpModClocked k M).acc x w =
      (ltFixedBits s k (w.take s) && allFalse ((w.drop s).drop L) &&
        if allFalse (w.take s) then M.acc x ((w.drop s).take L) else M.rej x ((w.drop s).take L)) := by
    intro w; unfold gapToSharpModClocked; rw [ClockedSharpPMachine.ofCore_acc]
    simp [takeUnary_eq, dropUnary_eq, s, L, ClockedGapPMachine.witLen]
  unfold ClockedSharpPMachine.count
  rw [hL'_eq]
  have hcard_prod :
      ((Finset.univ : Finset (Fin (s + (L + rem)) → Bool)).filter
        (fun w => (gapToSharpModClocked k M).acc x (List.ofFn w) = true)).card =
      ((Finset.univ : Finset ((Fin s → Bool) × (Fin (L + rem) → Bool))).filter (fun p =>
        (decide (PNP.Hema87.bitsToNat (List.ofFn p.1) < k) && allFalse ((List.ofFn p.2).drop L) &&
          if allFalse (List.ofFn p.1) then M.acc x ((List.ofFn p.2).take L)
          else M.rej x ((List.ofFn p.2).take L)) = true)).card := by
    refine Finset.card_bij (fun w _ => finAddEquiv s (L + rem) w) ?_
      (fun _ _ _ _ h => (finAddEquiv _ _).injective h) ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rw [hacc_rw, ofFn_finAddEquiv w, List.take_left' (by simp), List.drop_left' (by simp),
          ltFixedBits_spec s k _ (by simp)] at hw
      exact hw
    · intro p hp
      refine ⟨(finAddEquiv s (L + rem)).symm p, ?_, (finAddEquiv _ _).apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [hacc_rw, ofFn_finAddEquiv_symm p, List.take_left' (by simp), List.drop_left' (by simp),
          ltFixedBits_spec s k _ (by simp)]
      exact hp
  rw [hcard_prod]
  have hsum :
      ((Finset.univ : Finset ((Fin s → Bool) × (Fin (L + rem) → Bool))).filter (fun p =>
        (decide (PNP.Hema87.bitsToNat (List.ofFn p.1) < k) && allFalse ((List.ofFn p.2).drop L) &&
          if allFalse (List.ofFn p.1) then M.acc x ((List.ofFn p.2).take L)
          else M.rej x ((List.ofFn p.2).take L)) = true)).card =
      ∑ j : Fin s → Bool,
        if PNP.Hema87.bitsToNat (List.ofFn j) < k then
          if allFalse (List.ofFn j) = true then
            ((Finset.univ : Finset (Fin L → Bool)).filter (fun u => M.acc x (List.ofFn u) = true)).card
          else
            ((Finset.univ : Finset (Fin L → Bool)).filter (fun u => M.rej x (List.ofFn u) = true)).card
        else 0 := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hlt : PNP.Hema87.bitsToNat (List.ofFn j) < k
    · simp only [hlt, decide_true, Bool.true_and, ↓reduceIte]
      by_cases h0 : allFalse (List.ofFn j) = true
      · simp only [h0, ↓reduceIte, ← card_filter_pad_zero (a := L) (b := rem) (fun u => M.acc x u),
          Finset.card_filter]; congr 1; ext u; simp [Bool.and_comm]
      · simp only [h0, ← card_filter_pad_zero (a := L) (b := rem) (fun u => M.rej x u),
          Finset.card_filter]; congr 1; ext u; simp [Bool.and_comm]
    · simp [hlt]
  rw [hsum]
  let j0 : Fin s → Bool := fun _ => false
  have hj0_allF : allFalse (List.ofFn j0) = true :=
    (allFalse_eq_true_iff _).mpr fun b hb => by rcases List.mem_ofFn.mp hb with ⟨_, rfl⟩; rfl
  have hj0_lt : PNP.Hema87.bitsToNat (List.ofFn j0) < k := by
    rw [(bitsToNat_eq_zero_iff_allFalse _).mpr hj0_allF]; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
  simp only [hj0_lt, hj0_allF, ↓reduceIte]; congr 1
  have hcongr :
      ∑ j ∈ Finset.univ.erase j0,
        (if PNP.Hema87.bitsToNat (List.ofFn j) < k then
          if allFalse (List.ofFn j) = true then
            ((Finset.univ : Finset (Fin L → Bool)).filter (fun u => M.acc x (List.ofFn u) = true)).card
          else
            ((Finset.univ : Finset (Fin L → Bool)).filter (fun u => M.rej x (List.ofFn u) = true)).card
        else 0) =
      ∑ j ∈ (Finset.univ.erase j0).filter (fun j => PNP.Hema87.bitsToNat (List.ofFn j) < k),
        ((Finset.univ : Finset (Fin L → Bool)).filter (fun u => M.rej x (List.ofFn u) = true)).card := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hnotF : allFalse (List.ofFn j) ≠ true := fun hall => (Finset.mem_erase.mp hj).1 <|
      funext fun i => (allFalse_eq_true_iff _).mp hall _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    simp [hnotF]
  rw [hcongr, Finset.sum_const, smul_eq_mul]; congr 1
  have hfilt : (Finset.univ.erase j0).filter (fun j => PNP.Hema87.bitsToNat (List.ofFn j) < k) =
      ((Finset.univ : Finset (Fin s → Bool)).filter
        (fun j => PNP.Hema87.bitsToNat (List.ofFn j) < k)).erase j0 := by ext j; simp [and_comm]
  rw [hfilt, Finset.card_erase_of_mem (by simp [hj0_lt]), card_bits_lt_k k]

/-- **Clocked Modular Congruence (`clocked_gapP_to_sharpP_mod_k`):**
For every `k ≥ 2`, `((gapToSharpModClocked k M).count x : ℤ) ≡ M.gap x [ZMOD k]`. -/
theorem clocked_gapP_to_sharpP_mod_k {k : ℕ} (hk : 2 ≤ k) (M : ClockedGapPMachine) (x : Word) :
    ((gapToSharpModClocked k M).count x : ℤ) ≡ M.gap x [ZMOD (k : ℤ)] := by
  rw [gapToSharpModClocked_count (Nat.le_trans (by decide) hk) M x]
  unfold ClockedGapPMachine.gap
  rw [Int.modEq_iff_dvd]
  refine ⟨-(((Finset.univ : Finset (Fin (M.witLen x) → Bool)).filter
      (fun w => M.rej x (List.ofFn w) = true)).card : ℤ), ?_⟩
  have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  push_cast; rw [hk1]; ring

/-- Every `InClockedSPP` language lies in `InClockedModkP k` for every integer `k ≥ 2`. -/
theorem clocked_spp_subset_modkP {L : Word → Bool} (hL : InClockedSPP L)
    {k : ℕ} (hk : 2 ≤ k) : InClockedModkP k L := by
  rcases hL with ⟨M, hM⟩
  refine ⟨gapToSharpModClocked k M, fun x => ?_⟩
  have hmod := clocked_gapP_to_sharpP_mod_k hk M x
  rw [hM x] at hmod
  cases hLx : L x
  · simp only [hLx, Bool.false_eq_true, ↓reduceIte] at hmod ⊢
    have hrem : ((gapToSharpModClocked k M).count x : ℤ) % (k : ℤ) = 0 :=
      Eq.trans hmod (Int.zero_emod _)
    simp [show (gapToSharpModClocked k M).count x % k = 0 by omega]
  · simp only [hLx, ↓reduceIte] at hmod ⊢
    have hrem : ((gapToSharpModClocked k M).count x : ℤ) % (k : ℤ) = 1 :=
      Eq.trans hmod (Int.emod_eq_of_lt (by omega) (by omega))
    simp [show (gapToSharpModClocked k M).count x % k = 1 by omega]

/-- Every `InClockedSPP` language lies in `InClockedParityP`. -/
theorem clocked_spp_subset_parityP {L : Word → Bool} (hL : InClockedSPP L) :
    InClockedParityP L :=
  clocked_spp_subset_modkP hL (le_refl 2)

/-- **Countable Anti-Collapse (`clocked_gapp_anti_collapse`):**
Because `ClockedGapPMachine` and `ClockedSharpPMachine` are strictly `Type 0` countable types,
there exists a single language `L : Word → Bool` lying outside `InClockedPP`, `InClockedSPP`,
`InClockedCEqP`, and `InClockedParityP` simultaneously. -/
theorem clocked_gapp_anti_collapse :
    ∃ L : Word → Bool,
      ¬ InClockedPP L ∧ ¬ InClockedSPP L ∧ ¬ InClockedCEqP L ∧ ¬ InClockedParityP L := by
  have _ : Nonempty ClockedGapPMachine :=
    ⟨ClockedGapPMachine.ofCore 0 0 (fun _ _ => false) (fun _ _ => false)
      (core_const [false]) (core_const [false])⟩
  have _ : Nonempty ClockedSharpPMachine :=
    ⟨ClockedSharpPMachine.ofCore 0 0 (fun _ _ => false) (core_const [false])⟩
  obtain ⟨eG, heG⟩ := exists_surjective_nat ClockedGapPMachine
  obtain ⟨eS, heS⟩ := exists_surjective_nat ClockedSharpPMachine
  let L : Word → Bool := fun x =>
    if x.length % 3 = 0 then !(decide (0 < (eG (x.length / 3)).gap x))
    else if x.length % 3 = 1 then !(decide ((eG (x.length / 3)).gap x = 0))
    else !(decide ((eS (x.length / 3)).count x % 2 ≠ 0))
  have hnotPP : ¬ InClockedPP L := by
    rintro ⟨M, hM⟩; obtain ⟨n, rfl⟩ := heG M
    let x := List.replicate (3 * n) true
    have hspec := hM x
    have hLx : L x = !(decide (0 < (eG n).gap x)) := by
      simp [L, x, show (3 * n) % 3 = 0 by omega, show (3 * n) / 3 = n by omega]
    rw [hLx] at hspec; by_cases hp : 0 < (eG n).gap x <;> simp [hp] at hspec
  refine ⟨L, hnotPP, fun h => hnotPP (clocked_spp_subset_pp h), ?_, ?_⟩
  · rintro ⟨M, hM⟩; obtain ⟨n, rfl⟩ := heG M
    let x := List.replicate (3 * n + 1) true
    have hspec := hM x
    have hLx : L x = !(decide ((eG n).gap x = 0)) := by
      simp [L, x, show (3 * n + 1) % 3 = 1 by omega, show (3 * n + 1) / 3 = n by omega]
    rw [hLx] at hspec; by_cases hp : (eG n).gap x = 0 <;> simp [hp] at hspec
  · rintro ⟨M, hM⟩; obtain ⟨n, rfl⟩ := heS M
    let x := List.replicate (3 * n + 2) true
    have hspec := hM x
    have hLx : L x = !(decide ((eS n).count x % 2 ≠ 0)) := by
      simp [L, x, show (3 * n + 2) / 3 = n by omega]
    rw [hLx] at hspec; by_cases hp : (eS n).count x % 2 ≠ 0 <;> simp [hp] at hspec

end ClockedGapPCarriers

/-! ## Section 3: Compiled `F_SPP_exec` Witness for `GraphIsomorphismWord ∈ InClockedSPP` -/

section ClockedAK06GraphIsomorphism

/-- Universal range quantifier `(List.range budget.length).all (fun k => p (List.replicate k true))`. -/
def forallRangeW (budget : Word) (p : Word → Bool) : Bool :=
  (List.range budget.length).all (fun k => p (List.replicate k true))

private theorem foldl_forallRange_eq (f : ℕ → Bool) (m : ℕ) :
    (List.range m).foldl
      (fun st k => if st == [true] then [f k] else [false]) [true] =
      [(List.range m).all f] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
      List.all_append, List.all_cons, List.all_nil, Bool.and_true]
    cases (List.range m).all f <;> simp

/-- `CorePolyTimeFn` closure for bounded universal range quantification `forallRangeW`. -/
theorem core_forallRange {budgetFn : Word → Word} {p : Word → Word → Bool}
    (hbud : CorePolyTimeFn budgetFn)
    (hp : CorePolyTimeFn (fun z => [p (fstWord z) (sndWord z)])) :
    CorePolyTimeFn (fun u => [forallRangeW (budgetFn u) (p u)]) := by
  let stepFn (u kW st : Word) : Word :=
    if st == [true] then [p u kW] else [false]
  have hstep : CorePolyTimeFn (fun z =>
      stepFn (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z))) :=
    core_iteBool
      (core_eq (core_snd_of core_snd) (core_const [true]))
      ((core_comp hp (core_pair core_fst (core_fst_of core_snd))).of_eq fun _ => by
        simp [fstWord_pairWord, sndWord_pairWord])
      (core_const [false])
  have hfold := core_boundedIndexFold hbud (core_const [true]) hstep
    (fun _ _ st => st.length = 1) 1 0
    (fun _ => rfl)
    (fun u k st _ _ => by
      dsimp only [stepFn]
      split_ifs <;> rfl)
    (fun _ _ st hst => by simp [hst])
  exact hfold.of_eq fun u => foldl_forallRange_eq (fun k => p u (List.replicate k true)) _

/-- Unary length equality test `a.length == b.length`. -/
def lenEqW (a b : Word) : Bool :=
  unaryLe a b && unaryLe b a

/-- Exact specification of `lenEqW`. -/
theorem lenEqW_eq (a b : Word) : lenEqW a b = decide (a.length = b.length) := by
  unfold lenEqW
  rw [unaryLe_eq, unaryLe_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- `CorePolyTimeFn` closure for `lenEqW`. -/
theorem core_lenEq {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun u => [lenEqW (f u) (g u)]) :=
  core_andBit (core_unaryLe hf hg) (core_unaryLe hg hf)

/-- Unary strict length inequality `a.length < b.length`. -/
def lenLtW (a b : Word) : Bool :=
  unaryLe (true :: a) b

/-- Exact specification of `lenLtW`. -/
theorem lenLtW_eq (a b : Word) : lenLtW a b = decide (a.length < b.length) := by
  unfold lenLtW
  rw [unaryLe_eq]
  simp only [List.length_cons]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

/-- `CorePolyTimeFn` closure for `lenLtW`. -/
theorem core_lenLt {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun u => [lenLtW (f u) (g u)]) :=
  core_unaryLe (core_consBit_of hf true) hg

/-- `CorePolyTimeFn` closure for Boolean implication `!p u || q u`. -/
theorem core_impBit {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun u => [p u])) (hq : CorePolyTimeFn (fun u => [q u])) :
    CorePolyTimeFn (fun u => [!p u || q u]) :=
  core_orBit (core_notBit hp) hq

/-- Unary count of leading `true` bits of `w`. -/
def countLeadingTrue (w : Word) : Word :=
  List.replicate (w.takeWhile (· == true)).length true

private def cltFoldStep (u kW st : Word) : Word :=
  if (fstWord st == [true]) && (dropUnary kW u).headD false then
    pairWord [true] (true :: sndWord st)
  else
    pairWord [false] (sndWord st)

private theorem cltFold_false (u : Word) (m k₀ : ℕ) (s : Word) :
    ((List.range m).map (· + k₀)).foldl
      (fun st k => cltFoldStep u (List.replicate k true) st) (pairWord [false] s) =
      pairWord [false] s := by
  induction m generalizing k₀ with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.foldl_cons]
    have h0 : cltFoldStep u (List.replicate (0 + k₀) true) (pairWord [false] s) =
        pairWord [false] s := by
      simp [cltFoldStep, fstWord_pairWord, sndWord_pairWord]
    rw [h0, List.map_map]
    have hmap : ((· + k₀) ∘ Nat.succ) = (· + (k₀ + 1)) := by
      funext x; dsimp only [Function.comp_apply]; omega
    rw [hmap]
    exact ih (k₀ + 1)

private theorem cltFold_spec (u : Word) :
    sndWord ((List.range u.length).foldl
      (fun st k => cltFoldStep u (List.replicate k true) st) (pairWord [true] [])) =
      countLeadingTrue u := by
  have hgen : ∀ (w pref : Word) (s : Word),
      sndWord (((List.range w.length).map (· + pref.length)).foldl
        (fun st k => cltFoldStep (pref ++ w) (List.replicate k true) st) (pairWord [true] s)) =
        List.replicate (w.takeWhile (· == true)).length true ++ s := by
    intro w
    induction w with
    | nil => intro pref s; simp
    | cons b bs ih =>
      intro pref s
      simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.foldl_cons,
        Nat.zero_add]
      have hdrop : (dropUnary (List.replicate pref.length true) (pref ++ b :: bs)).headD false = b := by
        rw [dropUnary_eq, List.length_replicate, List.drop_left]
        rfl
      cases b
      · have hstep : cltFoldStep (pref ++ false :: bs) (List.replicate pref.length true)
            (pairWord [true] s) = pairWord [false] s := by
          unfold cltFoldStep
          rw [fstWord_pairWord, sndWord_pairWord, hdrop]
          rfl
        rw [hstep, List.map_map]
        have hmap : ((· + pref.length) ∘ Nat.succ) = (· + (pref.length + 1)) := by
          funext x; dsimp only [Function.comp_apply]; omega
        rw [hmap, cltFold_false, sndWord_pairWord]
        simp
      · have hstep : cltFoldStep (pref ++ true :: bs) (List.replicate pref.length true)
            (pairWord [true] s) = pairWord [true] (true :: s) := by
          unfold cltFoldStep
          rw [fstWord_pairWord, sndWord_pairWord, hdrop]
          rfl
        rw [hstep, List.map_map]
        have hmap : ((· + pref.length) ∘ Nat.succ) = (· + (pref ++ [true]).length) := by
          funext x; dsimp only [Function.comp_apply]; simp; omega
        have hassoc : pref ++ true :: bs = (pref ++ [true]) ++ bs := by simp
        rw [hmap, hassoc, ih (pref ++ [true]) (true :: s)]
        simp only [List.takeWhile_cons, beq_self_eq_true, ↓reduceIte, List.length_cons]
        rw [List.replicate_succ', List.append_assoc, List.singleton_append]
  have h0 := hgen u [] []
  simpa [countLeadingTrue] using h0

/-- `countLeadingTrue` lies in `CorePolyTimeFn`. -/
theorem core_countLeadingTrue : CorePolyTimeFn countLeadingTrue := by
  have hstep : CorePolyTimeFn (fun z =>
      cltFoldStep (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z))) := by
    have hu := core_fst
    have hk := core_fst_of core_snd
    have hst := core_snd_of core_snd
    have hcond := core_andBit
      (core_eq (core_fst_of hst) (core_const [true]))
      (core_headD_false (core_dropUnary hk hu))
    exact core_iteBool hcond
      (core_pair (core_const [true]) (core_consBit_of (core_snd_of hst) true))
      (core_pair (core_const [false]) (core_snd_of hst))
  have hfold := core_boundedIndexFold core_id (core_const (pairWord [true] [])) hstep
    (fun u k st => isPairWord st = true ∧ (fstWord st).length = 1 ∧ (sndWord st).length ≤ k ∧ k ≤ u.length)
    3 1
    (fun _ => ⟨isPairWord_pairWord _ _, rfl, Nat.zero_le _, Nat.zero_le _⟩)
    (fun u k st hk ⟨_, _, hs, _⟩ => by
      dsimp only [cltFoldStep]
      split_ifs
      · exact ⟨isPairWord_pairWord _ _, by simp [fstWord_pairWord],
          by simp only [sndWord_pairWord, List.length_cons]; omega, by omega⟩
      · exact ⟨isPairWord_pairWord _ _, by simp [fstWord_pairWord],
          by simp only [sndWord_pairWord]; omega, by omega⟩)
    (fun u k st ⟨hp, h1, hs, hku⟩ => by
      have hp_eq : pairWord (fstWord st) (sndWord st) = st := by
        simpa only [isPairWord, beq_iff_eq] using hp
      have hlen : st.length = 2 * (fstWord st).length + (sndWord st).length + 1 := by
        conv_lhs => rw [← hp_eq]; exact pairWord_length _ _
      rw [Nat.pow_one]
      omega)
  exact (core_snd_of hfold).of_eq fun u => cltFold_spec u

/-- Composition of `countLeadingTrue` with any `CorePolyTimeFn`. -/
theorem core_countLeadingTrue_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => countLeadingTrue (f u)) :=
  core_comp core_countLeadingTrue hf

/-- Generic fixed-width flat-array length lemma for `(List.finRange n).flatMap f`. -/
theorem flatMap_finRange_length {n M : ℕ} (f : Fin n → Word) (hf : ∀ i, (f i).length = M) :
    ((List.finRange n).flatMap f).length = n * M := by
  rw [List.length_flatMap]
  have hmap : (List.finRange n).map (fun i => (f i).length) = List.replicate n M := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      simp [hf]
  rw [hmap, List.sum_replicate, smul_eq_mul]

/-- Generic fixed-width flat-array slice extraction lemma for `(List.finRange n).flatMap f`. -/
theorem flatMap_finRange_slice {n M : ℕ} (f : Fin n → Word) (hf : ∀ i, (f i).length = M)
    (i : Fin n) :
    (((List.finRange n).flatMap f).drop (i.val * M)).take M = f i := by
  let fr := List.finRange n
  have hsplit : fr = fr.take i.val ++ i :: fr.drop (i.val + 1) := by
    have hlen : i.val < fr.length := by simp [fr, i.isLt]
    have hget : fr[i.val]'hlen = i := by simp [fr]
    conv_lhs => rw [← List.take_append_drop i.val fr]
    congr 1
    rw [List.drop_eq_getElem_cons hlen, hget]
  change ((fr.flatMap f).drop (i.val * M)).take M = f i
  rw [hsplit, List.flatMap_append, List.flatMap_cons]
  have hpre : ((fr.take i.val).flatMap f).length = i.val * M := by
    rw [List.length_flatMap]
    have hmap : (fr.take i.val).map (fun j => (f j).length) = List.replicate i.val M := by
      apply List.ext_getElem
      · simp [fr]
      · intro k hk₁ hk₂
        simp [hf]
    rw [hmap, List.sum_replicate, smul_eq_mul]
  rw [List.drop_left' hpre, List.take_left' (hf i)]

/-- Fixed-width `n`-bit unary encoding of `v : Fin n`: `v` `true` bits followed by `n - v` `false`
bits. -/
def encFin (n : ℕ) (v : Fin n) : Word :=
  List.replicate v.val true ++ List.replicate (n - v.val) false

/-- Exact length of `encFin n v` is `n`. -/
@[simp] theorem encFin_length (n : ℕ) (v : Fin n) : (encFin n v).length = n := by
  simp [encFin]

/-- `countLeadingTrue` recovers `List.replicate v.val true` from `encFin n v`. -/
@[simp] theorem countLeadingTrue_encFin (n : ℕ) (v : Fin n) :
    countLeadingTrue (encFin n v) = List.replicate v.val true := by
  unfold countLeadingTrue encFin
  have htw : (List.replicate v.val true ++ List.replicate (n - v.val) false).takeWhile (· == true) =
      List.replicate v.val true := by
    have hpos : 0 < n - v.val := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [hm]
    induction v.val with
    | zero => simp [List.replicate_succ]
    | succ k _ => simp [List.replicate_succ]
  rw [htw, List.length_replicate]

/-- `encFin` is injective on `Fin n`. -/
theorem encFin_injective (n : ℕ) : Function.Injective (encFin n) := by
  intro v₁ v₂ h
  have hc := congrArg (fun w => (countLeadingTrue w).length) h
  simp only [countLeadingTrue_encFin, List.length_replicate] at hc
  exact Fin.ext hc

/-- Word-level `encFinW nW kW := kW ++ List.replicate (dropUnary kW nW).length false`. -/
def encFinW (nW kW : Word) : Word :=
  kW ++ List.replicate (dropUnary kW nW).length false

/-- `encFinW` agrees with `encFin` on unary inputs. -/
@[simp] theorem encFinW_eq_encFin {n : ℕ} (v : Fin n) :
    encFinW (List.replicate n true) (List.replicate v.val true) = encFin n v := by
  simp [encFinW, encFin, dropUnary_eq]

/-- `CorePolyTimeFn` closure for `encFinW`. -/
theorem core_encFinW {fn fk : Word → Word} (hn : CorePolyTimeFn fn) (hk : CorePolyTimeFn fk) :
    CorePolyTimeFn (fun u => encFinW (fn u) (fk u)) :=
  core_append hk (core_zeroRep (core_dropUnary hk hn))

/-- Word-level validator for fixed-width `n`-bit unary vertex encodings. -/
def isValidFinW (nW w : Word) : Bool :=
  let kW := countLeadingTrue w
  (w == encFinW nW kW) && unaryLe (true :: kW) nW

/-- `CorePolyTimeFn` closure for `isValidFinW`. -/
theorem core_isValidFinW {fn fw : Word → Word} (hn : CorePolyTimeFn fn) (hw : CorePolyTimeFn fw) :
    CorePolyTimeFn (fun u => [isValidFinW (fn u) (fw u)]) :=
  core_andBit (core_eq hw (core_encFinW hn (core_countLeadingTrue_of hw)))
    (core_unaryLe (core_consBit_of (core_countLeadingTrue_of hw) true) hn)

/-- Exact characterization of `isValidFinW`: valid words are precisely `encFin n v`. -/
theorem isValidFinW_iff (n : ℕ) (w : Word) :
    isValidFinW (List.replicate n true) w = true ↔ ∃ v : Fin n, w = encFin n v := by
  unfold isValidFinW
  simp only [Bool.and_eq_true, beq_iff_eq, unaryLe_eq, List.length_cons, List.length_replicate,
    decide_eq_true_eq]
  constructor
  · rintro ⟨hw, hlt⟩
    have hv : (countLeadingTrue w).length < n := by omega
    refine ⟨⟨(countLeadingTrue w).length, hv⟩, ?_⟩
    conv_lhs => rw [hw]
    simp [encFinW, encFin, countLeadingTrue, dropUnary_eq]
  · rintro ⟨v, rfl⟩
    refine ⟨?_, ?_⟩
    · simp [countLeadingTrue_encFin]
    · simp only [countLeadingTrue_encFin, List.length_replicate]; omega

/-- Canonical `n * n`-bit row-major adjacency-matrix encoding of `G : Graph n`. -/
def encGraph {n : ℕ} (G : Graph n) : Word :=
  (List.finRange n).flatMap fun u => (List.finRange n).map fun v => G.adj u v

/-- Exact length of `encGraph G` is `n * n`. -/
@[simp] theorem encGraph_length {n : ℕ} (G : Graph n) : (encGraph G).length = n * n :=
  flatMap_finRange_length _ (fun _ => by simp)

/-- Word-level adjacency lookup `adjBitW nW gW uW vW`. -/
def adjBitW (nW gW uW vW : Word) : Bool :=
  (dropUnary (btUnaryMul uW nW ++ vW) gW).headD false

/-- `CorePolyTimeFn` closure for `adjBitW`. -/
theorem core_adjBitW {fn fg fu fv : Word → Word}
    (hn : CorePolyTimeFn fn) (hg : CorePolyTimeFn fg)
    (hu : CorePolyTimeFn fu) (hv : CorePolyTimeFn fv) :
    CorePolyTimeFn (fun z => [adjBitW (fn z) (fg z) (fu z) (fv z)]) :=
  core_headD_false (core_dropUnary (core_append (core_btUnaryMul hu hn) hv) hg)

/-- `adjBitW` reads exact adjacency `G.adj u v` from `encGraph G`. -/
@[simp] theorem adjBitW_encGraph {n : ℕ} (G : Graph n) (u v : Fin n) :
    adjBitW (List.replicate n true) (encGraph G) (List.replicate u.val true)
      (List.replicate v.val true) = G.adj u v := by
  unfold adjBitW encGraph
  rw [dropUnary_eq, List.length_append, btUnaryMul_len, List.length_replicate,
    List.length_replicate, List.length_replicate, ← List.drop_drop]
  let rows := (List.finRange n).flatMap fun a => (List.finRange n).map fun b => G.adj a b
  let rowU := rows.drop (u.val * n)
  have hrow : rowU.take n = (List.finRange n).map fun b => G.adj u b :=
    flatMap_finRange_slice (n := n) (M := n)
      (fun a => (List.finRange n).map fun b => G.adj a b) (fun _ => by simp) u
  have hrowLen : n ≤ rowU.length := by
    dsimp only [rowU, rows]
    rw [List.length_drop, flatMap_finRange_length (M := n) _ (fun _ => by simp)]
    have hmul : (u.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n u.isLt
    rw [Nat.add_mul, one_mul] at hmul; omega
  have hv1 : v.val < rowU.length := lt_of_lt_of_le v.isLt hrowLen
  let rtk := rowU.take n
  have hv2 : v.val < rtk.length := by simp only [rtk, List.length_take]; omega
  change (rowU.drop v.val).headD false = G.adj u v
  rw [List.drop_eq_getElem_cons hv1, List.headD_cons, ← (List.getElem_take : rtk[v.val]'hv2 = rowU[v.val]'hv1)]
  have hmem : ∀ (l₁ l₂ : Word) (_ : l₁ = l₂) (i : ℕ) (h₁ : i < l₁.length) (h₂ : i < l₂.length),
      l₁[i]'h₁ = l₂[i]'h₂ := by rintro l _ rfl _ _ _; rfl
  rw [hmem rtk _ hrow v.val hv2 (by simp [v.isLt])]; simp

/-- Word-level validator for an `n`-vertex simple undirected graph adjacency string. -/
def isValidGraphW (nW gW : Word) : Bool :=
  lenEqW gW (btUnaryMul nW nW) &&
  forallRangeW nW (fun uW => !adjBitW nW gW uW uW) &&
  forallRangeW nW (fun uW => forallRangeW nW (fun vW =>
    adjBitW nW gW uW vW == adjBitW nW gW vW uW))

/-- `CorePolyTimeFn` closure for `isValidGraphW`. -/
theorem core_isValidGraphW {fn fg : Word → Word} (hn : CorePolyTimeFn fn) (hg : CorePolyTimeFn fg) :
    CorePolyTimeFn (fun z => [isValidGraphW (fn z) (fg z)]) := by
  have h1 := core_lenEq hg (core_btUnaryMul hn hn)
  have h2 := core_forallRange hn (p := fun z uW => !adjBitW (fn z) (fg z) uW uW)
    (core_notBit (core_adjBitW (core_comp hn core_fst) (core_comp hg core_fst) core_snd core_snd))
  have h3_eq : CorePolyTimeFn (fun zuv =>
      [adjBitW (fn (fstWord (fstWord zuv))) (fg (fstWord (fstWord zuv)))
          (sndWord (fstWord zuv)) (sndWord zuv) ==
        adjBitW (fn (fstWord (fstWord zuv))) (fg (fstWord (fstWord zuv)))
          (sndWord zuv) (sndWord (fstWord zuv))]) :=
    (core_eq
      (core_adjBitW (core_comp hn (core_fst_of core_fst)) (core_comp hg (core_fst_of core_fst))
        (core_snd_of core_fst) core_snd)
      (core_adjBitW (core_comp hn (core_fst_of core_fst)) (core_comp hg (core_fst_of core_fst))
        core_snd (core_snd_of core_fst))).of_eq fun _ => by
      cases adjBitW _ _ _ _ <;> cases adjBitW _ _ _ _ <;> rfl
  have h3_inner := core_forallRange (core_comp hn core_fst)
    (p := fun zu vW =>
      adjBitW (fn (fstWord zu)) (fg (fstWord zu)) (sndWord zu) vW ==
      adjBitW (fn (fstWord zu)) (fg (fstWord zu)) vW (sndWord zu))
    h3_eq
  have h3 := core_forallRange hn
    (p := fun z uW => forallRangeW (fn z) (fun vW =>
      adjBitW (fn z) (fg z) uW vW == adjBitW (fn z) (fg z) vW uW))
    h3_inner
  exact core_andBit (core_andBit h1 h2) h3

/-- Canonical polynomial-length encoding of a graph pair `(G₀, G₁) : GraphPair n`. -/
def encGraphPair {n : ℕ} (G₀ G₁ : Graph n) : Word :=
  pairWord (List.replicate n true) (encGraph G₀ ++ encGraph G₁)

/-- Word-level validator for canonical graph-pair words `encGraphPair G₀ G₁`. -/
def isValidGraphPairW (x : Word) : Bool :=
  let nW := fstWord x
  let nn := btUnaryMul nW nW
  let body := sndWord x
  isPairWord x && allTrue nW && lenEqW body (nn ++ nn) &&
    isValidGraphW nW (takeUnary nn body) && isValidGraphW nW (dropUnary nn body)

/-- `CorePolyTimeFn` closure for `isValidGraphPairW`. -/
theorem core_isValidGraphPairW : CorePolyTimeFn (fun x => [isValidGraphPairW x]) := by
  have hn := core_fst
  have hnn := core_btUnaryMul hn hn
  have hbody := core_snd
  have hisP : CorePolyTimeFn (fun x => [isPairWord x]) :=
    core_eq (core_pair core_fst core_snd) core_id
  exact core_andBit
    (core_andBit
      (core_andBit (core_andBit hisP (core_allTrue hn)) (core_lenEq hbody (core_append hnn hnn)))
      (core_isValidGraphW hn (core_takeUnary hnn hbody)))
    (core_isValidGraphW hn (core_dropUnary hnn hbody))

/-- Exact characterization of `isValidGraphW` on unary `n`: valid words are precisely `encGraph G`. -/
theorem isValidGraphW_iff (n : ℕ) (gW : Word) :
    isValidGraphW (List.replicate n true) gW = true ↔ ∃ G : Graph n, gW = encGraph G := by
  unfold isValidGraphW forallRangeW
  simp only [Bool.and_eq_true, lenEqW_eq, btUnaryMul_len, List.length_replicate,
    decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.not_eq_true', beq_iff_eq]
  constructor
  · rintro ⟨⟨hlen, hloop⟩, hsymm⟩
    let G : Graph n :=
      { adj := fun u v => adjBitW (List.replicate n true) gW
          (List.replicate u.val true) (List.replicate v.val true)
        symm := fun u v => hsymm u.val u.isLt v.val v.isLt
        loopless := fun u => hloop u.val u.isLt }
    refine ⟨G, ?_⟩
    apply List.ext_getElem
    · rw [hlen, encGraph_length]
    · intro k hk₁ hk₂
      have hn_pos : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | hp
        · rw [hlen] at hk₁; simp at hk₁
        · exact hp
      have hu : k / n < n := Nat.div_lt_of_lt_mul (by rwa [← hlen])
      have hv : k % n < n := Nat.mod_lt k hn_pos
      have hk_eq : (k / n) * n + k % n = k := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod k n
      have hG := adjBitW_encGraph G ⟨k / n, hu⟩ ⟨k % n, hv⟩
      let encG := encGraph G
      have hk₂' : k < encG.length := hk₂
      have hleft : adjBitW (List.replicate n true) gW
          (List.replicate (k / n) true) (List.replicate (k % n) true) = gW[k]'hk₁ := by
        unfold adjBitW
        rw [dropUnary_eq, List.length_append, btUnaryMul_len, List.length_replicate,
          List.length_replicate, List.length_replicate, hk_eq, List.drop_eq_getElem_cons hk₁]
        rfl
      have hright : adjBitW (List.replicate n true) encG
          (List.replicate (k / n) true) (List.replicate (k % n) true) = encG[k]'hk₂' := by
        unfold adjBitW
        rw [dropUnary_eq, List.length_append, btUnaryMul_len, List.length_replicate,
          List.length_replicate, List.length_replicate, hk_eq, List.drop_eq_getElem_cons hk₂']
        rfl
      change gW[k]'hk₁ = encG[k]'hk₂'
      rw [← hleft, ← hright]
      exact hG.symm
  · rintro ⟨G, rfl⟩
    refine ⟨⟨encGraph_length G, fun u hu => ?_⟩, fun u hu v hv => ?_⟩
    · rw [adjBitW_encGraph G ⟨u, hu⟩ ⟨u, hu⟩]; exact G.loopless ⟨u, hu⟩
    · rw [adjBitW_encGraph G ⟨u, hu⟩ ⟨v, hv⟩, adjBitW_encGraph G ⟨v, hv⟩ ⟨u, hu⟩]
      exact G.symm ⟨u, hu⟩ ⟨v, hv⟩

/-- Decodes a valid graph-pair word `x` back to `some ⟨n, G₀, G₁⟩`, or `none` if malformed. -/
noncomputable def decodeGraphPair (x : Word) : Option (Σ n : ℕ, GraphPair n) :=
  if h : isValidGraphPairW x = true then
    let n := (fstWord x).length
    let nn := btUnaryMul (fstWord x) (fstWord x)
    have hparts : isPairWord x = true ∧ allTrue (fstWord x) = true ∧
        (sndWord x).length = n * n + n * n ∧
        isValidGraphW (List.replicate n true) (takeUnary nn (sndWord x)) = true ∧
        isValidGraphW (List.replicate n true) (dropUnary nn (sndWord x)) = true := by
      unfold isValidGraphPairW at h
      simp only [Bool.and_eq_true, lenEqW_eq, List.length_append, btUnaryMul_len,
        decide_eq_true_eq] at h
      have hfst : fstWord x = List.replicate n true :=
        List.eq_replicate_iff.mpr ⟨rfl, (allTrue_eq_true_iff _).mp h.1.1.1.2⟩
      exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2,
        by simpa only [← hfst] using h.1.2, by simpa only [← hfst] using h.2⟩
    let G₀ := Classical.choose ((isValidGraphW_iff n _).mp hparts.2.2.2.1)
    let G₁ := Classical.choose ((isValidGraphW_iff n _).mp hparts.2.2.2.2)
    some ⟨n, G₀, G₁⟩
  else none

/-- `encGraph` is injective on `Graph n`. -/
theorem encGraph_injective {n : ℕ} : Function.Injective (@encGraph n) := by
  rintro ⟨a₁, s₁, l₁⟩ ⟨a₂, s₂, l₂⟩ h
  congr; funext u v
  have h1 := adjBitW_encGraph ⟨a₁, s₁, l₁⟩ u v
  have h2 := adjBitW_encGraph ⟨a₂, s₂, l₂⟩ u v
  rw [h] at h1; exact h1.symm.trans h2

/-- Round-trip decoding of `encGraphPair G₀ G₁`. -/
theorem decodeGraphPair_encGraphPair {n : ℕ} (G₀ G₁ : Graph n) :
    decodeGraphPair (encGraphPair G₀ G₁) = some ⟨n, G₀, G₁⟩ := by
  have hval : isValidGraphPairW (encGraphPair G₀ G₁) = true := by
    unfold isValidGraphPairW encGraphPair
    simp only [isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
      allTrue_eq_true_iff, lenEqW_eq, List.length_append, btUnaryMul_len,
      List.length_replicate, encGraph_length, decide_eq_true_eq, takeUnary_eq, dropUnary_eq]
    refine ⟨⟨⟨⟨trivial, fun b hb => List.eq_of_mem_replicate hb⟩, trivial⟩, ?_⟩, ?_⟩
    · rw [List.take_left' (encGraph_length G₀)]; exact (isValidGraphW_iff n _).mpr ⟨G₀, rfl⟩
    · rw [List.drop_left' (encGraph_length G₀)]; exact (isValidGraphW_iff n _).mpr ⟨G₁, rfl⟩
  unfold decodeGraphPair
  simp only [hval, ↓reduceDIte]
  have hlen : (fstWord (encGraphPair G₀ G₁)).length = n := by simp [encGraphPair, fstWord_pairWord]
  have htake : takeUnary (btUnaryMul (fstWord (encGraphPair G₀ G₁)) (fstWord (encGraphPair G₀ G₁)))
      (sndWord (encGraphPair G₀ G₁)) = encGraph G₀ := by
    simp [encGraphPair, fstWord_pairWord, sndWord_pairWord, takeUnary_eq, btUnaryMul_len,
      List.take_left' (encGraph_length G₀)]
  have hdrop : dropUnary (btUnaryMul (fstWord (encGraphPair G₀ G₁)) (fstWord (encGraphPair G₀ G₁)))
      (sndWord (encGraphPair G₀ G₁)) = encGraph G₁ := by
    simp [encGraphPair, fstWord_pairWord, sndWord_pairWord, dropUnary_eq, btUnaryMul_len,
      List.drop_left' (encGraph_length G₀)]
  congr 1
  have hsig_eq : ∀ {m : ℕ} (hm : m = n) (A B : Graph m),
      encGraph A = encGraph G₀ → encGraph B = encGraph G₁ →
      (⟨m, (A, B)⟩ : Σ k, GraphPair k) = ⟨n, (G₀, G₁)⟩ := by
    rintro m rfl A B hA hB
    rw [encGraph_injective hA, encGraph_injective hB]
  apply hsig_eq hlen
  · have hch : ∀ {m : ℕ} {w : Word} (h : ∃ G : Graph m, w = encGraph G),
        encGraph (Classical.choose h) = w := fun h => (Classical.choose_spec h).symm
    exact (hch _).trans htake
  · have hch : ∀ {m : ℕ} {w : Word} (h : ∃ G : Graph m, w = encGraph G),
        encGraph (Classical.choose h) = w := fun h => (Classical.choose_spec h).symm
    exact (hch _).trans hdrop

/-- Inverse characterization: if `decodeGraphPair x = some ⟨n, G₀, G₁⟩`, then
`x = encGraphPair G₀ G₁`. -/
theorem eq_encGraphPair_of_decodeGraphPair {x : Word} {n : ℕ} {G₀ G₁ : Graph n}
    (h : decodeGraphPair x = some ⟨n, G₀, G₁⟩) : x = encGraphPair G₀ G₁ := by
  unfold decodeGraphPair at h
  split_ifs at h with hval
  have hsig := Option.some.inj h
  have hval' := hval; unfold isValidGraphPairW at hval'; simp only [Bool.and_eq_true] at hval'
  have hfst : fstWord x = List.replicate (fstWord x).length true :=
    List.eq_replicate_iff.mpr ⟨rfl, (allTrue_eq_true_iff _).mp hval'.1.1.1.2⟩
  have hisP : pairWord (fstWord x) (sndWord x) = x := by
    simpa only [isPairWord, beq_iff_eq] using hval'.1.1.1.1
  rcases hsig with ⟨rfl, rfl⟩
  have h0 := Classical.choose_spec ((isValidGraphW_iff (fstWord x).length _).mp
    (by simpa only [← hfst] using hval'.1.2))
  have h1 := Classical.choose_spec ((isValidGraphW_iff (fstWord x).length _).mp
    (by simpa only [← hfst] using hval'.2))
  have hbody : sndWord x =
      takeUnary (btUnaryMul (fstWord x) (fstWord x)) (sndWord x) ++
      dropUnary (btUnaryMul (fstWord x) (fstWord x)) (sndWord x) := by
    rw [takeUnary_eq, dropUnary_eq, List.take_append_drop]
  conv_lhs => rw [← hisP]
  unfold encGraphPair; congr 1
  exact hbody.trans (congrArg₂ List.append h0 h1)

/-- Canonical word-level Graph Isomorphism decision language `GraphIsomorphismWord : Word → Bool`. -/
noncomputable def GraphIsomorphismWord (x : Word) : Bool :=
  match decodeGraphPair x with
  | some ⟨_, G₀, G₁⟩ => decide (Isomorphic G₀ G₁)
  | none => false

/-- `GraphIsomorphismWord` agrees with `Isomorphic G₀ G₁` on every encoded graph pair. -/
@[simp] theorem graphIsomorphismWord_encGraphPair {n : ℕ} (G₀ G₁ : Graph n) :
    GraphIsomorphismWord (encGraphPair G₀ G₁) = decide (Isomorphic G₀ G₁) := by
  simp [GraphIsomorphismWord, decodeGraphPair_encGraphPair]

/-- Reconstruction of a flat-array word from its fixed-width slices. -/
theorem eq_flatMap_finRange_of_slices {n M : ℕ} (w : Word) (f : Fin n → Word)
    (hw : w.length = n * M) (hf : ∀ i, (f i).length = M)
    (hslice : ∀ i : Fin n, (w.drop (i.val * M)).take M = f i) :
    w = (List.finRange n).flatMap f := by
  let rhs := (List.finRange n).flatMap f
  have hrhsLen : rhs.length = n * M := flatMap_finRange_length f hf
  apply List.ext_getElem
  · rw [hw, hrhsLen]
  · intro k hk₁ hk₂
    have hMpos : 0 < M := by
      rcases Nat.eq_zero_or_pos M with rfl | hp
      · rw [hw, Nat.mul_zero] at hk₁; omega
      · exact hp
    have hi : k / M < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hw]; exact hk₁)
    have hr : k % M < M := Nat.mod_lt k hMpos
    have hk_eq : (k / M) * M + k % M = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k M
    let i : Fin n := ⟨k / M, hi⟩
    have hgetSlice : ∀ (u sl : Word), sl = (u.drop (i.val * M)).take M →
        ∀ (hu : k < u.length) (hr' : k % M < sl.length), sl[k % M]'hr' = u[k]'hu := by
      rintro u _ rfl hu hr'; rw [List.getElem_take, List.getElem_drop]; congr 1
    have hdropLen : ∀ (u : Word), u.length = n * M → M ≤ (u.drop (i.val * M)).length := by
      intro u hulen; rw [List.length_drop, hulen]
      have hmul : (i.val + 1) * M ≤ n * M := Nat.mul_le_mul_right M i.isLt
      rw [Nat.add_mul, one_mul] at hmul; omega
    let sl1 := (w.drop (i.val * M)).take M
    let sl2 := (rhs.drop (i.val * M)).take M
    have hr1 : k % M < sl1.length := by simp only [sl1, List.length_take]; have := hdropLen w hw; omega
    have hr2 : k % M < sl2.length := by simp only [sl2, List.length_take]; have := hdropLen rhs hrhsLen; omega
    have hmem : ∀ (l₁ l₂ : Word) (_ : l₁ = l₂) (j : ℕ) (h₁ : j < l₁.length) (h₂ : j < l₂.length),
        l₁[j]'h₁ = l₂[j]'h₂ := by rintro l _ rfl _ _ _; rfl
    have heqSlices : sl1 = sl2 := (hslice i).trans (flatMap_finRange_slice f hf i).symm
    rw [← hgetSlice w sl1 rfl hk₁ hr1, ← hgetSlice rhs sl2 rfl hk₂ hr2]
    exact hmem sl1 sl2 heqSlices (k % M) hr1 hr2

/-- Fixed-width `n * n`-bit encoding of a permutation `π : Equiv.Perm (Fin n)`. -/
def encPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Word :=
  (List.finRange n).flatMap fun u => encFin n (π u)

/-- Exact length of `encPerm π` is `n * n`. -/
@[simp] theorem encPerm_length {n : ℕ} (π : Equiv.Perm (Fin n)) : (encPerm π).length = n * n :=
  flatMap_finRange_length _ (fun u => encFin_length n (π u))

/-- Word-level permutation evaluation `evalPermW nW pW uW` extracting the `n`-bit block for `u`. -/
def evalPermW (nW pW uW : Word) : Word :=
  takeUnary nW (dropUnary (btUnaryMul uW nW) pW)

/-- `CorePolyTimeFn` closure for `evalPermW`. -/
theorem core_evalPermW {fn fp fu : Word → Word}
    (hn : CorePolyTimeFn fn) (hp : CorePolyTimeFn fp) (hu : CorePolyTimeFn fu) :
    CorePolyTimeFn (fun z => evalPermW (fn z) (fp z) (fu z)) :=
  core_takeUnary hn (core_dropUnary (core_btUnaryMul hu hn) hp)

/-- Exact evaluation of `evalPermW` on `encPerm π`. -/
@[simp] theorem evalPermW_encPerm {n : ℕ} (π : Equiv.Perm (Fin n)) (u : Fin n) :
    evalPermW (List.replicate n true) (encPerm π) (List.replicate u.val true) = encFin n (π u) := by
  unfold evalPermW encPerm
  rw [takeUnary_eq, dropUnary_eq, btUnaryMul_len, List.length_replicate, List.length_replicate]
  exact flatMap_finRange_slice (fun a => encFin n (π a)) (fun a => encFin_length n (π a)) u

/-- Unary output vertex `applyPermU nW pW uW := countLeadingTrue (evalPermW nW pW uW)`. -/
def applyPermU (nW pW uW : Word) : Word :=
  countLeadingTrue (evalPermW nW pW uW)

/-- `CorePolyTimeFn` closure for `applyPermU`. -/
theorem core_applyPermU {fn fp fu : Word → Word}
    (hn : CorePolyTimeFn fn) (hp : CorePolyTimeFn fp) (hu : CorePolyTimeFn fu) :
    CorePolyTimeFn (fun z => applyPermU (fn z) (fp z) (fu z)) :=
  core_countLeadingTrue_of (core_evalPermW hn hp hu)

/-- Exact evaluation of `applyPermU` on `encPerm π`. -/
@[simp] theorem applyPermU_encPerm {n : ℕ} (π : Equiv.Perm (Fin n)) (u : Fin n) :
    applyPermU (List.replicate n true) (encPerm π) (List.replicate u.val true) =
      List.replicate (π u).val true := by
  simp [applyPermU]

/-- `encPerm` is injective on `Equiv.Perm (Fin n)`. -/
theorem encPerm_injective {n : ℕ} : Function.Injective (@encPerm n) := by
  intro p₁ p₂ h
  ext u
  have h1 := evalPermW_encPerm p₁ u
  have h2 := evalPermW_encPerm p₂ u
  rw [h] at h1
  exact congrArg Fin.val (encFin_injective n (h1.symm.trans h2))

/-- Word-level permutation validator checking length `n * n`, valid `encFin` entries, and injectivity. -/
def isValidPermW (nW pW : Word) : Bool :=
  lenEqW pW (btUnaryMul nW nW) &&
  forallRangeW nW (fun uW => isValidFinW nW (evalPermW nW pW uW)) &&
  forallRangeW nW (fun uW => forallRangeW nW (fun vW =>
    (uW == vW) || !(evalPermW nW pW uW == evalPermW nW pW vW)))

/-- `CorePolyTimeFn` closure for `isValidPermW`. -/
theorem core_isValidPermW {fn fp : Word → Word}
    (hn : CorePolyTimeFn fn) (hp : CorePolyTimeFn fp) :
    CorePolyTimeFn (fun z => [isValidPermW (fn z) (fp z)]) := by
  have h1 := core_lenEq hp (core_btUnaryMul hn hn)
  have h2 := core_forallRange hn
    (p := fun z uW => isValidFinW (fn z) (evalPermW (fn z) (fp z) uW))
    (core_isValidFinW (core_comp hn core_fst)
      (core_evalPermW (core_comp hn core_fst) (core_comp hp core_fst) core_snd))
  have h3_in := core_forallRange (core_comp hn core_fst)
    (p := fun zu vW =>
      (sndWord zu == vW) ||
        !(evalPermW (fn (fstWord zu)) (fp (fstWord zu)) (sndWord zu) ==
          evalPermW (fn (fstWord zu)) (fp (fstWord zu)) vW))
    (core_orBit
      (core_eq (core_snd_of core_fst) core_snd)
      (core_notBit (core_eq
        (core_evalPermW (core_comp hn (core_fst_of core_fst))
          (core_comp hp (core_fst_of core_fst)) (core_snd_of core_fst))
        (core_evalPermW (core_comp hn (core_fst_of core_fst))
          (core_comp hp (core_fst_of core_fst)) core_snd))))
  have h3 := core_forallRange hn
    (p := fun z uW => forallRangeW (fn z) (fun vW =>
      (uW == vW) || !(evalPermW (fn z) (fp z) uW == evalPermW (fn z) (fp z) vW)))
    h3_in
  exact core_andBit (core_andBit h1 h2) h3

/-- Exact characterization of `isValidPermW`: valid words are precisely `encPerm π`. -/
theorem isValidPermW_iff (n : ℕ) (pW : Word) :
    isValidPermW (List.replicate n true) pW = true ↔ ∃ π : Equiv.Perm (Fin n), pW = encPerm π := by
  unfold isValidPermW forallRangeW
  simp only [Bool.and_eq_true, lenEqW_eq, btUnaryMul_len, List.length_replicate,
    decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', beq_eq_false_iff_ne]
  constructor
  · rintro ⟨⟨hlen, hfin⟩, hinj⟩
    have hval : ∀ u : Fin n, ∃ v : Fin n,
        evalPermW (List.replicate n true) pW (List.replicate u.val true) = encFin n v :=
      fun u => (isValidFinW_iff n _).mp (hfin u.val u.isLt)
    let f : Fin n → Fin n := fun u => Classical.choose (hval u)
    have hf_spec : ∀ u : Fin n,
        evalPermW (List.replicate n true) pW (List.replicate u.val true) = encFin n (f u) :=
      fun u => Classical.choose_spec (hval u)
    have hf_inj : Function.Injective f := by
      intro u₁ u₂ heq
      rcases hinj u₁.val u₁.isLt u₂.val u₂.isLt with hrep | hne
      · exact Fin.ext (by simpa using congrArg List.length hrep)
      · exact False.elim (hne (by rw [hf_spec u₁, hf_spec u₂, heq]))
    let π : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    refine ⟨π, eq_flatMap_finRange_of_slices pW (fun u => encFin n (π u)) hlen
      (fun u => encFin_length n _) fun u => ?_⟩
    change (pW.drop (u.val * n)).take n = encFin n (f u)
    rw [← hf_spec u]; unfold evalPermW; simp [takeUnary_eq, dropUnary_eq, btUnaryMul_len]
  · rintro ⟨π, rfl⟩
    refine ⟨⟨encPerm_length π, fun u hu => ?_⟩, fun u hu v hv => ?_⟩
    · rw [evalPermW_encPerm π ⟨u, hu⟩]; exact (isValidFinW_iff n _).mpr ⟨π ⟨u, hu⟩, rfl⟩
    · by_cases huv : u = v
      · left; subst huv; rfl
      · right; intro heq
        rw [evalPermW_encPerm π ⟨u, hu⟩, evalPermW_encPerm π ⟨v, hv⟩] at heq
        exact huv (congrArg Fin.val (π.injective (encFin_injective n heq)))

private theorem map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

private theorem range_split_add {m n : ℕ} (hmn : m ≤ n) :
    List.range n = List.range m ++ (List.range (n - m)).map (· + m) := by
  have h1 : m + (n - m) = n := by omega
  conv_lhs => rw [← h1, List.range_add]
  congr 1; exact List.map_congr_left fun x _ => Nat.add_comm m x

private theorem sq_len_bound {fn : Word → Word} (wn : PNP.HeytingFPBinaryBridge.CorePolyWitness fn) (u : Word) :
    (fn u).length * (fn u).length ≤ wn.coeff * wn.coeff * (u.length + 1) ^ (2 * wn.deg) := by
  have hl := wn.toPolyWitness.len_le u
  calc (fn u).length * (fn u).length
      ≤ (wn.coeff * (u.length + 1) ^ wn.deg) * (wn.coeff * (u.length + 1) ^ wn.deg) := Nat.mul_le_mul hl hl
    _ = wn.coeff * wn.coeff * (u.length + 1) ^ (2 * wn.deg) := by rw [two_mul, pow_add]; ring

/-- Helper: appending `f k` over `List.range n` produces `(List.finRange n).flatMap`. -/
theorem foldl_append_range_eq_flatMap {n : ℕ} (f : ℕ → Word) :
    (List.range n).foldl (fun st k => st ++ f k) [] =
      (List.finRange n).flatMap (fun i => f i.val) := by
  have hgen : ∀ (m : ℕ) (g : ℕ → Word),
      (List.range m).foldl (fun st k => st ++ g k) [] = (List.range m).flatMap g := by
    intro m g; induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
        List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [hgen n f, ← map_val_finRange n, List.flatMap_map]

/-- Word-level identity permutation builder `idPermW nW`. -/
def idPermW (nW : Word) : Word :=
  (List.range nW.length).foldl (fun st k => st ++ encFinW nW (List.replicate k true)) []

private theorem idPermW_len_le (a : Word) : (idPermW a).length ≤ a.length * a.length := by
  unfold idPermW
  have hgen : ∀ m, m ≤ a.length →
      ((List.range m).foldl (fun st k => st ++ encFinW a (List.replicate k true)) []).length ≤
        m * a.length := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append]
      have henc : (encFinW a (List.replicate m true)).length = a.length := by
        unfold encFinW
        simp only [List.length_append, List.length_replicate, dropUnary_eq, List.length_drop]
        omega
      have h1 := ih (by omega); rw [henc, Nat.add_mul, one_mul]; omega
  exact hgen a.length (le_refl _)

/-- Exact equality `idPermW (List.replicate n true) = encPerm 1`. -/
@[simp] theorem idPermW_eq (n : ℕ) :
    idPermW (List.replicate n true) = encPerm (1 : Equiv.Perm (Fin n)) := by
  unfold idPermW encPerm
  rw [List.length_replicate, foldl_append_range_eq_flatMap]
  congr 1; funext i; exact encFinW_eq_encFin i

/-- `CorePolyTimeFn` closure for `idPermW`. -/
theorem core_idPermW {fn : Word → Word} (hn : CorePolyTimeFn fn) :
    CorePolyTimeFn (fun u => idPermW (fn u)) := by
  rcases hn with ⟨wn⟩; have hn' : CorePolyTimeFn fn := ⟨wn⟩
  exact core_boundedIndexFold (stepFn := fun u kW st => st ++ encFinW (fn u) kW)
    hn' (core_const [])
    (core_append (core_snd_of core_snd) (core_encFinW (core_comp hn' core_fst) (core_fst_of core_snd)))
    (fun u k st => st.length ≤ k * (fn u).length ∧ k ≤ (fn u).length)
    (wn.coeff * wn.coeff) (2 * wn.deg)
    (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
    (fun u k st hk ⟨hs, _⟩ => by
      refine ⟨?_, by omega⟩
      have henc : (encFinW (fn u) (List.replicate k true)).length = (fn u).length := by
        unfold encFinW; simp [dropUnary_eq]; omega
      rw [List.length_append, henc, Nat.add_mul, one_mul]; omega)
    (fun u k st ⟨hs, hkn⟩ => by
      have hk1 : k * (fn u).length ≤ (fn u).length * (fn u).length := Nat.mul_le_mul_right _ hkn
      exact (hs.trans hk1).trans (sq_len_bound wn u))

/-- Word-level permutation composition `mulPermW nW pW qW` (`π * σ`). -/
def mulPermW (nW pW qW : Word) : Word :=
  (List.range nW.length).foldl
    (fun st k => st ++ evalPermW nW pW (applyPermU nW qW (List.replicate k true))) []

private theorem mulPermW_len_le (a b c : Word) : (mulPermW a b c).length ≤ a.length * a.length := by
  unfold mulPermW
  have hgen : ∀ m, m ≤ a.length →
      ((List.range m).foldl (fun st k =>
        st ++ evalPermW a b (applyPermU a c (List.replicate k true))) []).length ≤ m * a.length := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append]
      have hev : (evalPermW a b (applyPermU a c (List.replicate m true))).length ≤ a.length := by
        unfold evalPermW; rw [takeUnary_eq, List.length_take]; exact Nat.min_le_left _ _
      have h1 := ih (by omega); rw [Nat.add_mul, one_mul]; omega
  exact hgen a.length (le_refl _)

/-- Exact equality `mulPermW` on `encPerm π`, `encPerm σ`. -/
@[simp] theorem mulPermW_encPerm {n : ℕ} (π σ : Equiv.Perm (Fin n)) :
    mulPermW (List.replicate n true) (encPerm π) (encPerm σ) = encPerm (π * σ) := by
  unfold mulPermW
  rw [List.length_replicate, foldl_append_range_eq_flatMap]
  conv_rhs => unfold encPerm
  congr 1; funext i; simp [Equiv.Perm.mul_apply]

/-- `CorePolyTimeFn` closure for `mulPermW`. -/
theorem core_mulPermW {fn fp fq : Word → Word}
    (hn : CorePolyTimeFn fn) (hp : CorePolyTimeFn fp) (hq : CorePolyTimeFn fq) :
    CorePolyTimeFn (fun u => mulPermW (fn u) (fp u) (fq u)) := by
  rcases hn with ⟨wn⟩; have hn' : CorePolyTimeFn fn := ⟨wn⟩
  exact core_boundedIndexFold
    (stepFn := fun u kW st => st ++ evalPermW (fn u) (fp u) (applyPermU (fn u) (fq u) kW))
    hn' (core_const [])
    (core_append (core_snd_of core_snd)
      (core_evalPermW (core_comp hn' core_fst) (core_comp hp core_fst)
        (core_applyPermU (core_comp hn' core_fst) (core_comp hq core_fst) (core_fst_of core_snd))))
    (fun u k st => st.length ≤ k * (fn u).length ∧ k ≤ (fn u).length)
    (wn.coeff * wn.coeff) (2 * wn.deg)
    (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
    (fun u k st hk ⟨hs, _⟩ => by
      refine ⟨?_, by omega⟩
      have hev : (evalPermW (fn u) (fp u) (applyPermU (fn u) (fq u) (List.replicate k true))).length ≤
          (fn u).length := by
        unfold evalPermW; rw [takeUnary_eq, List.length_take]; exact Nat.min_le_left _ _
      rw [List.length_append, Nat.add_mul, one_mul]; omega)
    (fun u k st ⟨hs, hkn⟩ =>
      (hs.trans (Nat.mul_le_mul_right _ hkn)).trans (sq_len_bound wn u))

/-- Single-vertex preimage finder `invPermLookupW nW pW vW`. -/
def invPermLookupW (nW pW vW : Word) : Word :=
  (List.range nW.length).foldl
    (fun st u =>
      if evalPermW nW pW (List.replicate u true) == encFinW nW vW then
        encFinW nW (List.replicate u true)
      else st)
    (List.replicate nW.length false)

/-- Exact specification of `invPermLookupW` on `encPerm π`. -/
theorem invPermLookupW_encPerm {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin n) :
    invPermLookupW (List.replicate n true) (encPerm π) (List.replicate v.val true) =
      encFin n (π⁻¹ v) := by
  unfold invPermLookupW; rw [List.length_replicate]
  let target := π⁻¹ v
  have hgen : ∀ (m : ℕ), m ≤ n →
      (List.range m).foldl
        (fun st u =>
          if evalPermW (List.replicate n true) (encPerm π) (List.replicate u true) ==
              encFinW (List.replicate n true) (List.replicate v.val true) then
            encFinW (List.replicate n true) (List.replicate u true)
          else st)
        (List.replicate n false) =
      if target.val < m then encFin n target else List.replicate n false := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
      have hm_lt : m < n := by omega
      rw [evalPermW_encPerm π ⟨m, hm_lt⟩, encFinW_eq_encFin v, encFinW_eq_encFin ⟨m, hm_lt⟩]
      by_cases hmeq : m = target.val
      · have hfin : (⟨m, hm_lt⟩ : Fin n) = target := Fin.ext hmeq
        have hπm : π ⟨m, hm_lt⟩ = v := by rw [hfin]; simp [target]
        have hlt_s : target.val < m + 1 := by omega
        rw [hπm, hfin]; simp [hlt_s]
      · have hπne : π ⟨m, hm_lt⟩ ≠ v := fun hEq => hmeq <|
          congrArg Fin.val (show (⟨m, hm_lt⟩ : Fin n) = π⁻¹ v by rw [← hEq]; simp)
        have hne_enc : encFin n (π ⟨m, hm_lt⟩) ≠ encFin n v := fun h => hπne (encFin_injective n h)
        have hiff : target.val < m + 1 ↔ target.val < m := by omega
        simp [hne_enc, hiff]
  simpa [target, target.isLt] using hgen n (le_refl n)

/-- `CorePolyTimeFn` closure for `invPermLookupW`. -/
theorem core_invPermLookupW {fn fp fv : Word → Word}
    (hn : CorePolyTimeFn fn) (hp : CorePolyTimeFn fp) (hv : CorePolyTimeFn fv) :
    CorePolyTimeFn (fun z => invPermLookupW (fn z) (fp z) (fv z)) := by
  rcases hn with ⟨wn⟩; have hn' : CorePolyTimeFn fn := ⟨wn⟩
  exact core_boundedIndexFold
    (stepFn := fun u kW st =>
      if evalPermW (fn u) (fp u) kW == encFinW (fn u) (fv u) then encFinW (fn u) kW else st)
    hn' (core_zeroRep hn')
    (core_iteBool
      (core_eq
        (core_evalPermW (core_comp hn' core_fst) (core_comp hp core_fst) (core_fst_of core_snd))
        (core_encFinW (core_comp hn' core_fst) (core_comp hv core_fst)))
      (core_encFinW (core_comp hn' core_fst) (core_fst_of core_snd))
      (core_snd_of core_snd))
    (fun u _ st => st.length ≤ (fn u).length)
    wn.coeff wn.deg
    (fun u => by simp)
    (fun u k st hk hst => by
      split_ifs
      · unfold encFinW; simp [dropUnary_eq]; omega
      · exact hst)
    (fun u _ st hst => hst.trans (wn.toPolyWitness.len_le u))

/-- Word-level permutation inversion `invPermW nW pW`. -/
def invPermW (nW pW : Word) : Word :=
  (List.range nW.length).foldl
    (fun st v => st ++ invPermLookupW nW pW (List.replicate v true)) []

/-- Exact equality `invPermW (List.replicate n true) (encPerm π) = encPerm π⁻¹`. -/
@[simp] theorem invPermW_encPerm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    invPermW (List.replicate n true) (encPerm π) = encPerm π⁻¹ := by
  unfold invPermW encPerm
  rw [List.length_replicate, foldl_append_range_eq_flatMap]
  congr 1; funext v; exact invPermLookupW_encPerm π v

/-- `CorePolyTimeFn` closure for `invPermW`. -/
theorem core_invPermW {fn fp : Word → Word}
    (hn : CorePolyTimeFn fn) (hp : CorePolyTimeFn fp) :
    CorePolyTimeFn (fun u => invPermW (fn u) (fp u)) := by
  rcases hn with ⟨wn⟩; have hn' : CorePolyTimeFn fn := ⟨wn⟩
  have hlenLook : ∀ (a b c : Word), (invPermLookupW a b c).length ≤ a.length := by
    intro a b c; unfold invPermLookupW
    have hgen : ∀ m, m ≤ a.length →
        ((List.range m).foldl (fun st u =>
          if evalPermW a b (List.replicate u true) == encFinW a c then
            encFinW a (List.replicate u true)
          else st) (List.replicate a.length false)).length ≤ a.length := by
      intro m hm; induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        split_ifs
        · unfold encFinW; simp [dropUnary_eq]; omega
        · exact ih (by omega)
    exact hgen a.length (le_refl _)
  exact core_boundedIndexFold
    (stepFn := fun u kW st => st ++ invPermLookupW (fn u) (fp u) kW)
    hn' (core_const [])
    (core_append (core_snd_of core_snd)
      (core_invPermLookupW (core_comp hn' core_fst) (core_comp hp core_fst) (core_fst_of core_snd)))
    (fun u k st => st.length ≤ k * (fn u).length ∧ k ≤ (fn u).length)
    (wn.coeff * wn.coeff) (2 * wn.deg)
    (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
    (fun u k st hk ⟨hs, _⟩ => by
      refine ⟨?_, by omega⟩
      have h1 := hlenLook (fn u) (fp u) (List.replicate k true)
      rw [List.length_append, Nat.add_mul, one_mul]; omega)
    (fun u k st ⟨hs, hkn⟩ =>
      (hs.trans (Nat.mul_le_mul_right _ hkn)).trans (sq_len_bound wn u))

/-- Word-level graph isomorphism checker `isIsoW nW g0W g1W pW`. -/
def isIsoW (nW g0W g1W pW : Word) : Bool :=
  forallRangeW nW (fun uW => forallRangeW nW (fun vW =>
    adjBitW nW g0W uW vW == adjBitW nW g1W (applyPermU nW pW uW) (applyPermU nW pW vW)))

/-- Exact equality `isIsoW` on encoded graphs and permutations. -/
@[simp] theorem isIsoW_enc {n : ℕ} (G₀ G₁ : Graph n) (π : Equiv.Perm (Fin n)) :
    isIsoW (List.replicate n true) (encGraph G₀) (encGraph G₁) (encPerm π) = isIso G₀ G₁ π := by
  unfold isIsoW forallRangeW isIso
  apply Bool.eq_iff_iff.mpr
  simp only [List.length_replicate, List.all_eq_true, List.mem_range, List.mem_finRange,
    true_implies, beq_iff_eq]
  constructor
  · intro h u v; simpa using h u.val u.isLt v.val v.isLt
  · intro h u hu v hv
    rw [adjBitW_encGraph G₀ ⟨u, hu⟩ ⟨v, hv⟩, applyPermU_encPerm π ⟨u, hu⟩,
      applyPermU_encPerm π ⟨v, hv⟩, adjBitW_encGraph G₁ _ _]
    exact h ⟨u, hu⟩ ⟨v, hv⟩

/-- `CorePolyTimeFn` closure for `isIsoW`. -/
theorem core_isIsoW {fn fg0 fg1 fp : Word → Word}
    (hn : CorePolyTimeFn fn) (hg0 : CorePolyTimeFn fg0)
    (hg1 : CorePolyTimeFn fg1) (hp : CorePolyTimeFn fp) :
    CorePolyTimeFn (fun z => [isIsoW (fn z) (fg0 z) (fg1 z) (fp z)]) := by
  have hn1 := core_comp hn core_fst
  have hn2 := core_comp hn (core_fst_of core_fst)
  have hg02 := core_comp hg0 (core_fst_of core_fst)
  have hg12 := core_comp hg1 (core_fst_of core_fst)
  have hp2 := core_comp hp (core_fst_of core_fst)
  have heq : CorePolyTimeFn (fun zuv =>
      [adjBitW (fn (fstWord (fstWord zuv))) (fg0 (fstWord (fstWord zuv)))
          (sndWord (fstWord zuv)) (sndWord zuv) ==
        adjBitW (fn (fstWord (fstWord zuv))) (fg1 (fstWord (fstWord zuv)))
          (applyPermU (fn (fstWord (fstWord zuv))) (fp (fstWord (fstWord zuv))) (sndWord (fstWord zuv)))
          (applyPermU (fn (fstWord (fstWord zuv))) (fp (fstWord (fstWord zuv))) (sndWord zuv))]) :=
    (core_eq
      (core_adjBitW hn2 hg02 (core_snd_of core_fst) core_snd)
      (core_adjBitW hn2 hg12
        (core_applyPermU hn2 hp2 (core_snd_of core_fst))
        (core_applyPermU hn2 hp2 core_snd))).of_eq fun _ => by
      cases adjBitW _ _ _ _ <;> cases adjBitW _ _ _ _ <;> rfl
  exact core_forallRange hn
    (p := fun z uW => forallRangeW (fn z) (fun vW =>
      adjBitW (fn z) (fg0 z) uW vW ==
        adjBitW (fn z) (fg1 z) (applyPermU (fn z) (fp z) uW) (applyPermU (fn z) (fp z) vW)))
    (core_forallRange hn1 heq)

/-- Word-level pointwise stabilizer prefix check `fixesLtW nW pW mW`. -/
def fixesLtW (nW pW mW : Word) : Bool :=
  forallRangeW nW (fun kW => !(lenLtW kW mW) || (evalPermW nW pW kW == encFinW nW kW))

/-- Exact equality `fixesLtW` on encoded permutation and unary level `m`. -/
@[simp] theorem fixesLtW_enc {n : ℕ} (π : Equiv.Perm (Fin n)) (m : ℕ) :
    fixesLtW (List.replicate n true) (encPerm π) (List.replicate m true) = fixesLt π m := by
  unfold fixesLtW forallRangeW
  apply Bool.eq_iff_iff.mpr
  rw [fixesLt_eq_true_iff]
  simp only [List.length_replicate, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', lenLtW_eq, decide_eq_false_iff_not, beq_iff_eq]
  constructor
  · intro h k hk
    rcases h k.val k.isLt with hnot | heq
    · exfalso; exact hnot hk
    · rw [evalPermW_encPerm π k, encFinW_eq_encFin k] at heq
      exact encFin_injective n heq
  · intro h k hk
    by_cases hkm : k < m
    · right
      rw [evalPermW_encPerm π ⟨k, hk⟩, encFinW_eq_encFin ⟨k, hk⟩, h ⟨k, hk⟩ hkm]
    · left; exact hkm

/-- `CorePolyTimeFn` closure for `fixesLtW`. -/
theorem core_fixesLtW {fn fp fm : Word → Word}
    (hn : CorePolyTimeFn fn) (hp : CorePolyTimeFn fp) (hm : CorePolyTimeFn fm) :
    CorePolyTimeFn (fun z => [fixesLtW (fn z) (fp z) (fm z)]) :=
  core_forallRange hn
    (p := fun z kW => !(lenLtW kW (fm z)) || (evalPermW (fn z) (fp z) kW == encFinW (fn z) kW))
    (core_impBit
      (core_lenLt core_snd (core_comp hm core_fst))
      (core_eq
        (core_evalPermW (core_comp hn core_fst) (core_comp hp core_fst) core_snd)
        (core_encFinW (core_comp hn core_fst) core_snd)))

/-- Fixed-width `(n * n + 1)`-bit encoding of `Option (Equiv.Perm (Fin n))`:
`false :: 0^{n^2}` for `none` and `true :: encPerm π` for `some π`. -/
def encOptPerm {n : ℕ} : Option (Equiv.Perm (Fin n)) → Word
  | none => false :: List.replicate (n * n) false
  | some π => true :: encPerm π

/-- Exact length of `encOptPerm opt` is `n * n + 1`. -/
@[simp] theorem encOptPerm_length {n : ℕ} (opt : Option (Equiv.Perm (Fin n))) :
    (encOptPerm opt).length = n * n + 1 := by
  cases opt <;> simp [encOptPerm]

/-- `encOptPerm` is injective. -/
theorem encOptPerm_injective {n : ℕ} : Function.Injective (@encOptPerm n) := by
  intro o₁ o₂ h
  cases o₁ <;> cases o₂ <;> simp only [encOptPerm, List.cons.injEq] at h
  · rfl
  · cases h.1
  · cases h.1
  · exact congrArg some (encPerm_injective h.2)

/-- Fixed-width encoding of an `n × n` grid of `Option (Equiv.Perm (Fin n))`. -/
def encOptGrid {n : ℕ} (M : Fin n → Fin n → Option (Equiv.Perm (Fin n))) : Word :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).flatMap fun j => encOptPerm (M i j)

/-- Exact length of `encOptGrid M` is `n * (n * (n * n + 1))`. -/
@[simp] theorem encOptGrid_length {n : ℕ} (M : Fin n → Fin n → Option (Equiv.Perm (Fin n))) :
    (encOptGrid M).length = n * (n * (n * n + 1)) :=
  flatMap_finRange_length _ (fun i => flatMap_finRange_length _ (fun j => encOptPerm_length (M i j)))

/-- Word-level cell lookup `getCellW nW TW iW jW` returning the `(n * n + 1)`-bit entry at `(i, j)`. -/
def getCellW (nW TW iW jW : Word) : Word :=
  let cellW := true :: btUnaryMul nW nW
  takeUnary cellW (dropUnary (btUnaryMul (btUnaryMul iW nW ++ jW) cellW) TW)

/-- `CorePolyTimeFn` closure for `getCellW`. -/
theorem core_getCellW {fn fT fi fj : Word → Word}
    (hn : CorePolyTimeFn fn) (hT : CorePolyTimeFn fT)
    (hi : CorePolyTimeFn fi) (hj : CorePolyTimeFn fj) :
    CorePolyTimeFn (fun z => getCellW (fn z) (fT z) (fi z) (fj z)) := by
  have hcell := core_consBit_of (core_btUnaryMul hn hn) true
  exact core_takeUnary hcell
    (core_dropUnary (core_btUnaryMul (core_append (core_btUnaryMul hi hn) hj) hcell) hT)

/-- Exact cell lookup on `encOptGrid M`. -/
@[simp] theorem getCellW_encOptGrid {n : ℕ}
    (M : Fin n → Fin n → Option (Equiv.Perm (Fin n))) (i j : Fin n) :
    getCellW (List.replicate n true) (encOptGrid M)
      (List.replicate i.val true) (List.replicate j.val true) = encOptPerm (M i j) := by
  unfold getCellW encOptGrid
  set C := n * n + 1
  rw [takeUnary_eq, dropUnary_eq, List.length_cons, btUnaryMul_len, btUnaryMul_len,
    List.length_append, btUnaryMul_len, List.length_cons, btUnaryMul_len,
    List.length_replicate, List.length_replicate, List.length_replicate]
  have hoff : (i.val * n + j.val) * C = i.val * (n * C) + j.val * C := by ring
  rw [hoff, ← List.drop_drop]
  have hrow := flatMap_finRange_slice (n := n) (M := n * C)
    (fun a => (List.finRange n).flatMap fun b => encOptPerm (M a b))
    (fun a => flatMap_finRange_length _ (fun b => encOptPerm_length (M a b))) i
  have hcell := flatMap_finRange_slice (n := n) (M := C)
    (fun b => encOptPerm (M i b)) (fun b => encOptPerm_length (M i b)) j
  let rowI := ((List.finRange n).flatMap fun a =>
      (List.finRange n).flatMap fun b => encOptPerm (M a b)).drop (i.val * (n * C))
  have htake_eq : (rowI.drop (j.val * C)).take C = ((rowI.take (n * C)).drop (j.val * C)).take C := by
    rw [List.drop_take, List.take_take]
    have hmul : (j.val + 1) * C ≤ n * C := Nat.mul_le_mul_right C j.isLt
    rw [Nat.add_mul, one_mul] at hmul
    rw [Nat.min_eq_left (by omega)]
  change (rowI.drop (j.val * C)).take C = encOptPerm (M i j)
  rw [htake_eq, hrow, hcell]

/-- Word-level validator for an `Option (Equiv.Perm (Fin n))` cell. -/
def isValidOptPermW (nW cW : Word) : Bool :=
  lenEqW cW (true :: btUnaryMul nW nW) &&
  if cW.headD false then isValidPermW nW cW.tail else allFalse cW.tail

/-- `CorePolyTimeFn` closure for `isValidOptPermW`. -/
theorem core_isValidOptPermW {fn fc : Word → Word}
    (hn : CorePolyTimeFn fn) (hc : CorePolyTimeFn fc) :
    CorePolyTimeFn (fun z => [isValidOptPermW (fn z) (fc z)]) :=
  core_andBit (core_lenEq hc (core_consBit_of (core_btUnaryMul hn hn) true))
    ((core_iteBool (core_headD_false hc)
      (core_isValidPermW hn (core_tailW_of hc))
      (core_allFalse (core_tailW_of hc))).of_eq fun z => by
      cases (fc z).headD false <;> rfl)

/-- Exact characterization of `isValidOptPermW`. -/
theorem isValidOptPermW_iff (n : ℕ) (cW : Word) :
    isValidOptPermW (List.replicate n true) cW = true ↔
      ∃ opt : Option (Equiv.Perm (Fin n)), cW = encOptPerm opt := by
  unfold isValidOptPermW
  simp only [Bool.and_eq_true, lenEqW_eq, List.length_cons, btUnaryMul_len,
    List.length_replicate, decide_eq_true_eq]
  constructor
  · rintro ⟨hlen, hbody⟩
    cases cW with
    | nil => simp at hlen
    | cons b rest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases b
      · simp only [List.headD_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
          allFalse_eq_true_iff] at hbody
        refine ⟨none, ?_⟩
        simp only [encOptPerm, List.cons.injEq, true_and]
        exact List.eq_replicate_iff.mpr ⟨hlen, hbody⟩
      · simp only [List.headD_cons, ↓reduceIte, List.tail_cons] at hbody
        obtain ⟨π, rfl⟩ := (isValidPermW_iff n rest).mp hbody
        exact ⟨some π, rfl⟩
  · rintro ⟨opt, rfl⟩
    cases opt with
    | none =>
      refine ⟨by simp [encOptPerm], ?_⟩
      simp [encOptPerm, allFalse_eq_true_iff]
    | some π =>
      refine ⟨by simp [encOptPerm], ?_⟩
      simpa [encOptPerm] using (isValidPermW_iff n (encPerm π)).mpr ⟨π, rfl⟩

/-- Word-level validator for an `n × n` `Option (Equiv.Perm (Fin n))` grid. -/
def isValidOptGridW (nW TW : Word) : Bool :=
  lenEqW TW (btUnaryMul (btUnaryMul nW nW) (true :: btUnaryMul nW nW)) &&
  forallRangeW nW (fun iW => forallRangeW nW (fun jW =>
    isValidOptPermW nW (getCellW nW TW iW jW)))

/-- `CorePolyTimeFn` closure for `isValidOptGridW`. -/
theorem core_isValidOptGridW {fn fT : Word → Word}
    (hn : CorePolyTimeFn fn) (hT : CorePolyTimeFn fT) :
    CorePolyTimeFn (fun z => [isValidOptGridW (fn z) (fT z)]) := by
  have h1 := core_lenEq hT
    (core_btUnaryMul (core_btUnaryMul hn hn) (core_consBit_of (core_btUnaryMul hn hn) true))
  have hn2 := core_comp hn (core_fst_of core_fst)
  have hT2 := core_comp hT (core_fst_of core_fst)
  have h2 := core_forallRange hn
    (p := fun z iW => forallRangeW (fn z) (fun jW => isValidOptPermW (fn z) (getCellW (fn z) (fT z) iW jW)))
    (core_forallRange (core_comp hn core_fst)
      (core_isValidOptPermW hn2 (core_getCellW hn2 hT2 (core_snd_of core_fst) core_snd)))
  exact core_andBit h1 h2

/-- Exact characterization of `isValidOptGridW`. -/
theorem isValidOptGridW_iff (n : ℕ) (TW : Word) :
    isValidOptGridW (List.replicate n true) TW = true ↔
      ∃ M : Fin n → Fin n → Option (Equiv.Perm (Fin n)), TW = encOptGrid M := by
  unfold isValidOptGridW forallRangeW
  simp only [Bool.and_eq_true, lenEqW_eq, btUnaryMul_len, List.length_cons,
    List.length_replicate, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨hlen, hcells⟩
    have hcellEx : ∀ (i j : Fin n), ∃ opt : Option (Equiv.Perm (Fin n)),
        getCellW (List.replicate n true) TW (List.replicate i.val true) (List.replicate j.val true) =
          encOptPerm opt :=
      fun i j => (isValidOptPermW_iff n _).mp (hcells i.val i.isLt j.val j.isLt)
    let M : Fin n → Fin n → Option (Equiv.Perm (Fin n)) :=
      fun i j => Classical.choose (hcellEx i j)
    have hM_spec : ∀ i j,
        getCellW (List.replicate n true) TW (List.replicate i.val true) (List.replicate j.val true) =
          encOptPerm (M i j) :=
      fun i j => Classical.choose_spec (hcellEx i j)
    refine ⟨M, ?_⟩
    set C := n * n + 1
    have hlen' : TW.length = n * (n * C) := by rw [hlen]; ring
    apply eq_flatMap_finRange_of_slices TW
      (fun i => (List.finRange n).flatMap fun j => encOptPerm (M i j))
      hlen' (fun i => flatMap_finRange_length _ (fun j => encOptPerm_length (M i j)))
    intro i
    let rowI := (TW.drop (i.val * (n * C))).take (n * C)
    have hrowLen : rowI.length = n * C := by
      dsimp only [rowI]
      rw [List.length_take, List.length_drop, hlen']
      have hmul : (i.val + 1) * (n * C) ≤ n * (n * C) := Nat.mul_le_mul_right _ i.isLt
      rw [Nat.add_mul, one_mul] at hmul
      omega
    apply eq_flatMap_finRange_of_slices rowI (fun j => encOptPerm (M i j))
      hrowLen (fun j => encOptPerm_length (M i j))
    intro j
    have hcellEq : (rowI.drop (j.val * C)).take C =
        (TW.drop ((i.val * n + j.val) * C)).take C := by
      dsimp only [rowI]
      rw [List.drop_take, List.take_take, List.drop_drop]
      have hmul : (j.val + 1) * C ≤ n * C := Nat.mul_le_mul_right C j.isLt
      rw [Nat.add_mul, one_mul] at hmul
      have hoff : i.val * (n * C) + j.val * C = (i.val * n + j.val) * C := by ring
      rw [Nat.min_eq_left (by omega), hoff]
    rw [hcellEq]
    simpa [getCellW, takeUnary_eq, dropUnary_eq, btUnaryMul_len, C] using hM_spec i j
  · rintro ⟨M, rfl⟩
    refine ⟨by simp [encOptGrid_length]; ring, fun i hi j hj => ?_⟩
    rw [getCellW_encOptGrid M ⟨i, hi⟩ ⟨j, hj⟩]
    exact (isValidOptPermW_iff n _).mpr ⟨M ⟨i, hi⟩ ⟨j, hj⟩, rfl⟩

/-- Word-level `isWellFormedSGSW nW TW` matching `isWellFormedSGS`. -/
def isWellFormedSGSW (nW TW : Word) : Bool :=
  forallRangeW nW (fun iW =>
    let c := getCellW nW TW iW iW
    c.headD false && (c.tail == idPermW nW)) &&
  forallRangeW nW (fun iW => forallRangeW nW (fun jW =>
    let c := getCellW nW TW iW jW
    if lenLtW jW iW then !(c.headD false)
    else !(c.headD false) || (fixesLtW nW c.tail iW && (evalPermW nW c.tail iW == encFinW nW jW))))

/-- Exact equivalence of `isWellFormedSGSW` and `isWellFormedSGS`. -/
@[simp] theorem isWellFormedSGSW_enc {n : ℕ} (T : SGSTable n) :
    isWellFormedSGSW (List.replicate n true) (encOptGrid T.entry) = isWellFormedSGS T := by
  unfold isWellFormedSGSW forallRangeW
  apply Bool.eq_iff_iff.mpr; rw [isWellFormedSGS_eq_true_iff]
  simp only [Bool.and_eq_true, List.length_replicate, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨hdiag, hbody⟩
    refine ⟨fun i => ?_, fun i j hji => ?_, fun i j r hr => ?_⟩
    · have hi := hdiag i.val i.isLt
      rw [getCellW_encOptGrid T.entry i i, idPermW_eq] at hi
      cases hr : T.entry i i with
      | none => simp [hr, encOptPerm] at hi
      | some r =>
        simp only [hr, encOptPerm, List.headD_cons, List.tail_cons, beq_iff_eq] at hi
        rw [encPerm_injective hi.2]
    · have hij := hbody i.val i.isLt j.val j.isLt
      rw [getCellW_encOptGrid T.entry i j, lenLtW_eq] at hij
      have hlt : j.val < i.val := hji
      simp only [List.length_replicate, hlt, decide_true, ↓reduceIte] at hij
      cases hr : T.entry i j with
      | none => rfl
      | some r => simp [hr, encOptPerm] at hij
    · have hij := hbody i.val i.isLt j.val j.isLt
      rw [getCellW_encOptGrid T.entry i j, hr, lenLtW_eq] at hij
      simp only [List.length_replicate, encOptPerm, List.headD_cons, List.tail_cons,
        Bool.not_true, Bool.false_or] at hij
      by_cases hji : j.val < i.val
      · simp [hji] at hij
      · simp only [hji, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          fixesLtW_enc, evalPermW_encPerm, encFinW_eq_encFin, beq_iff_eq] at hij
        exact ⟨hij.1, encFin_injective n hij.2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i hi => ?_, fun i hi j hj => ?_⟩
    · rw [getCellW_encOptGrid T.entry ⟨i, hi⟩ ⟨i, hi⟩, h1 ⟨i, hi⟩, idPermW_eq]; simp [encOptPerm]
    · rw [getCellW_encOptGrid T.entry ⟨i, hi⟩ ⟨j, hj⟩, lenLtW_eq]
      simp only [List.length_replicate]
      by_cases hji : j < i
      · rw [h2 ⟨i, hi⟩ ⟨j, hj⟩ hji]; simp [hji, encOptPerm]
      · simp only [hji, decide_false, Bool.false_eq_true, ↓reduceIte]
        cases hr : T.entry ⟨i, hi⟩ ⟨j, hj⟩ with
        | none => simp [encOptPerm]
        | some r =>
          obtain ⟨hf, hv⟩ := h3 ⟨i, hi⟩ ⟨j, hj⟩ r hr
          simp [encOptPerm, hf, evalPermW_encPerm r ⟨i, hi⟩, hv, encFinW_eq_encFin ⟨j, hj⟩]

/-- `CorePolyTimeFn` closure for `isWellFormedSGSW`. -/
theorem core_isWellFormedSGSW {fn fT : Word → Word}
    (hn : CorePolyTimeFn fn) (hT : CorePolyTimeFn fT) :
    CorePolyTimeFn (fun z => [isWellFormedSGSW (fn z) (fT z)]) := by
  have h1 := core_forallRange hn
    (p := fun z iW =>
      let c := getCellW (fn z) (fT z) iW iW
      c.headD false && (c.tail == idPermW (fn z)))
    (core_andBit
      (core_headD_false (core_getCellW (core_comp hn core_fst) (core_comp hT core_fst) core_snd core_snd))
      (core_eq
        (core_tailW_of (core_getCellW (core_comp hn core_fst) (core_comp hT core_fst) core_snd core_snd))
        (core_idPermW (core_comp hn core_fst))))
  have hn2 := core_comp hn (core_fst_of core_fst)
  have hT2 := core_comp hT (core_fst_of core_fst)
  have hi2 := core_snd_of core_fst; have hj2 := core_snd
  have hc2 := core_getCellW hn2 hT2 hi2 hj2
  have hbody : CorePolyTimeFn (fun zij =>
      [if lenLtW (sndWord zij) (sndWord (fstWord zij)) then
        !(getCellW (fn (fstWord (fstWord zij))) (fT (fstWord (fstWord zij)))
          (sndWord (fstWord zij)) (sndWord zij)).headD false
      else
        !(getCellW (fn (fstWord (fstWord zij))) (fT (fstWord (fstWord zij)))
          (sndWord (fstWord zij)) (sndWord zij)).headD false ||
        (fixesLtW (fn (fstWord (fstWord zij)))
          (getCellW (fn (fstWord (fstWord zij))) (fT (fstWord (fstWord zij)))
            (sndWord (fstWord zij)) (sndWord zij)).tail (sndWord (fstWord zij)) &&
          (evalPermW (fn (fstWord (fstWord zij)))
            (getCellW (fn (fstWord (fstWord zij))) (fT (fstWord (fstWord zij)))
              (sndWord (fstWord zij)) (sndWord zij)).tail (sndWord (fstWord zij)) ==
            encFinW (fn (fstWord (fstWord zij))) (sndWord zij)))]) :=
    (core_iteBool (core_lenLt hj2 hi2) (core_notBit (core_headD_false hc2))
      (core_impBit (core_headD_false hc2)
        (core_andBit (core_fixesLtW hn2 (core_tailW_of hc2) hi2)
          (core_eq (core_evalPermW hn2 (core_tailW_of hc2) hi2) (core_encFinW hn2 hj2))))).of_eq fun _ => by
      cases lenLtW _ _ <;> rfl
  have h2 := core_forallRange hn
    (p := fun z iW => forallRangeW (fn z) (fun jW =>
      let c := getCellW (fn z) (fT z) iW jW
      if lenLtW jW iW then !(c.headD false)
      else !(c.headD false) || (fixesLtW (fn z) c.tail iW && (evalPermW (fn z) c.tail iW == encFinW (fn z) jW))))
    (core_forallRange (core_comp hn core_fst) hbody)
  exact core_andBit h1 h2

/-- Word-level Sims sifting `siftFromW nW TW mW pW` returning `true :: encPerm r` or
`false :: 0^{n^2}`. -/
def siftFromW (nW TW mW pW : Word) : Word :=
  (List.range nW.length).foldl
    (fun st k =>
      let kW := List.replicate k true
      if st.headD false && unaryLe mW kW then
        let c := getCellW nW TW kW (applyPermU nW st.tail kW)
        if c.headD false then true :: mulPermW nW (invPermW nW c.tail) st.tail
        else false :: List.replicate (btUnaryMul nW nW).length false
      else st)
    (true :: pW)

/-- Exact specification of `siftFromW` matching `siftFrom T m π`. -/
@[simp] theorem siftFromW_enc {n : ℕ} (T : SGSTable n) (m : ℕ) (π : Equiv.Perm (Fin n)) :
    siftFromW (List.replicate n true) (encOptGrid T.entry) (List.replicate m true) (encPerm π) =
      encOptPerm (siftFrom T m π) := by
  unfold siftFromW; rw [List.length_replicate]
  let stepFn (st : Word) (k : ℕ) : Word :=
    let kW := List.replicate k true
    if st.headD false && unaryLe (List.replicate m true) kW then
      let c := getCellW (List.replicate n true) (encOptGrid T.entry) kW
        (applyPermU (List.replicate n true) st.tail kW)
      if c.headD false then
        true :: mulPermW (List.replicate n true) (invPermW (List.replicate n true) c.tail) st.tail
      else false :: List.replicate (btUnaryMul (List.replicate n true) (List.replicate n true)).length false
    else st
  have hnone : ∀ ks : List ℕ,
      ks.foldl stepFn (encOptPerm (n := n) none) = encOptPerm (n := n) none := by
    intro ks; induction ks with
    | nil => rfl
    | cons k ks ih =>
      simp only [List.foldl_cons, stepFn, encOptPerm, List.headD_cons, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]; exact ih
  have hprefix : ∀ j, j ≤ m → (List.range j).foldl stepFn (true :: encPerm π) = true :: encPerm π := by
    intro j hj; induction j with
    | zero => rfl
    | succ j ih =>
      rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
      dsimp only [stepFn]; rw [unaryLe_eq]; simp [show ¬ (m ≤ j) by omega]
  have hsuff : ∀ (steps k : ℕ) (σ : Equiv.Perm (Fin n)), m ≤ k → k + steps = n →
      ((List.range steps).map (· + k)).foldl stepFn (true :: encPerm σ) =
        encOptPerm (siftAux T steps k σ) := by
    intro steps; induction steps with
    | zero => intro k σ _ _; rfl
    | succ steps ih =>
      intro k σ hmk hsum
      have hkn : k < n := by omega
      rw [List.range_succ_eq_map, List.map_cons, List.foldl_cons, Nat.zero_add, List.map_map]
      have hmap : ((· + k) ∘ Nat.succ) = (· + (k + 1)) := by funext x; dsimp; omega
      rw [hmap]
      have hstep_eq : stepFn (true :: encPerm σ) k =
          match T.entry ⟨k, hkn⟩ (σ ⟨k, hkn⟩) with
          | none => encOptPerm (n := n) none
          | some r => true :: encPerm (r⁻¹ * σ) := by
        dsimp only [stepFn]; rw [unaryLe_eq]
        simp only [List.headD_cons, List.tail_cons, List.length_replicate, hmk, decide_true,
          Bool.true_and, ↓reduceIte, applyPermU_encPerm σ ⟨k, hkn⟩,
          getCellW_encOptGrid T.entry ⟨k, hkn⟩ (σ ⟨k, hkn⟩)]
        cases T.entry ⟨k, hkn⟩ (σ ⟨k, hkn⟩) with
        | none => simp [encOptPerm, btUnaryMul_len]
        | some r => simp [encOptPerm]
      rw [hstep_eq, siftAux]; simp only [hkn, ↓reduceDIte]
      cases T.entry ⟨k, hkn⟩ (σ ⟨k, hkn⟩) with
      | none => exact hnone _
      | some r => exact ih (k + 1) (r⁻¹ * σ) (by omega) (by omega)
  by_cases hmn : m ≤ n
  · change (List.range n).foldl stepFn (true :: encPerm π) = encOptPerm (siftFrom T m π)
    rw [range_split_add hmn, List.foldl_append, hprefix m (le_refl m)]
    exact hsuff (n - m) m π (le_refl m) (by omega)
  · have hnm : n ≤ m := by omega
    change (List.range n).foldl stepFn (true :: encPerm π) = encOptPerm (siftFrom T m π)
    rw [hprefix n hnm, siftFrom, Nat.sub_eq_zero_of_le hnm, siftAux]; rfl

/-- `CorePolyTimeFn` closure for `siftFromW`. -/
theorem core_siftFromW {fn fT fm fp : Word → Word}
    (hn : CorePolyTimeFn fn) (hT : CorePolyTimeFn fT)
    (hm : CorePolyTimeFn fm) (hp : CorePolyTimeFn fp) :
    CorePolyTimeFn (fun z => siftFromW (fn z) (fT z) (fm z) (fp z)) := by
  rcases hn with ⟨wn⟩; rcases hp with ⟨wp⟩
  have hn' : CorePolyTimeFn fn := ⟨wn⟩; have hp' : CorePolyTimeFn fp := ⟨wp⟩
  have hn1 := core_comp hn' core_fst; have hT1 := core_comp hT core_fst
  have hm1 := core_comp hm core_fst; have hk1 := core_fst_of core_snd; have hst := core_snd_of core_snd
  have hc := core_getCellW hn1 hT1 hk1 (core_applyPermU hn1 (core_tailW_of hst) hk1)
  exact core_boundedIndexFold
    (stepFn := fun u kW st =>
      if st.headD false && unaryLe (fm u) kW then
        let c := getCellW (fn u) (fT u) kW (applyPermU (fn u) st.tail kW)
        if c.headD false then true :: mulPermW (fn u) (invPermW (fn u) c.tail) st.tail
        else false :: List.replicate (btUnaryMul (fn u) (fn u)).length false
      else st)
    hn' (core_consBit_of hp' true)
    (core_iteBool (core_andBit (core_headD_false hst) (core_unaryLe hm1 hk1))
      (core_iteBool (core_headD_false hc)
        (core_consBit_of (core_mulPermW hn1 (core_invPermW hn1 (core_tailW_of hc)) (core_tailW_of hst)) true)
        (core_consBit_of (core_zeroRep (core_btUnaryMul hn1 hn1)) false))
      hst)
    (fun u _ st => st.length ≤ (fn u).length * (fn u).length + (fp u).length + 1)
    (wn.coeff * wn.coeff + wp.coeff + 1) (max (2 * wn.deg) wp.deg)
    (fun _ => by simp only [List.length_cons]; omega)
    (fun u k st _ hst => by
      dsimp only; split_ifs
      · simp only [List.length_cons]
        have := mulPermW_len_le (fn u)
          (invPermW (fn u) (getCellW (fn u) (fT u) (List.replicate k true)
            (applyPermU (fn u) st.tail (List.replicate k true))).tail) st.tail
        omega
      · simp only [List.length_cons, List.length_replicate, btUnaryMul_len]; omega
      · exact hst)
    (fun u _ st hst => by
      have h1 : 1 ≤ u.length + 1 := Nat.succ_pos _
      have hsq := (sq_len_bound wn u).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 (le_max_left (2 * wn.deg) wp.deg)))
      have hpl := (wp.toPolyWitness.len_le u).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 (le_max_right (2 * wn.deg) wp.deg)))
      have hpow0 : 1 ≤ (u.length + 1) ^ max (2 * wn.deg) wp.deg := Nat.one_le_pow _ _ h1
      simp only [Nat.add_mul, one_mul]; omega)

/-- Word-level `isClosedSGSW nW TW gW` matching `isClosedSGS T G`. -/
def isClosedSGSW (nW TW gW : Word) : Bool :=
  isWellFormedSGSW nW TW &&
  forallRangeW nW (fun iW => forallRangeW nW (fun jW =>
    let c := getCellW nW TW iW jW
    !(c.headD false) || isIsoW nW gW gW c.tail)) &&
  forallRangeW nW (fun mW => forallRangeW nW (fun i1W => forallRangeW nW (fun j1W =>
    !(unaryLe mW i1W) ||
      let c1 := getCellW nW TW i1W j1W
      !(c1.headD false) ||
        (siftFromW nW TW mW (invPermW nW c1.tail) == (true :: idPermW nW)) &&
        forallRangeW nW (fun i2W => forallRangeW nW (fun j2W =>
          !(unaryLe mW i2W) ||
            let c2 := getCellW nW TW i2W j2W
            !(c2.headD false) ||
              (siftFromW nW TW mW (mulPermW nW c1.tail c2.tail) == (true :: idPermW nW)))))))

/-- Exact equivalence of `isClosedSGSW` and `isClosedSGS`. -/
@[simp] theorem isClosedSGSW_enc {n : ℕ} (T : SGSTable n) (G : Graph n) :
    isClosedSGSW (List.replicate n true) (encOptGrid T.entry) (encGraph G) = isClosedSGS T G := by
  unfold isClosedSGSW forallRangeW
  apply Bool.eq_iff_iff.mpr; rw [isClosedSGS_eq_true_iff]
  simp only [Bool.and_eq_true, isWellFormedSGSW_enc, List.length_replicate, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true', unaryLe_eq, decide_eq_false_iff_not,
    beq_iff_eq]
  constructor
  · rintro ⟨⟨hwf, haut⟩, hcl⟩
    refine ⟨hwf, ?_, ?_, ?_⟩
    · intro i j r hr
      rcases haut i.val i.isLt j.val j.isLt with hno | hiso
      · rw [getCellW_encOptGrid T.entry i j, hr] at hno; simp [encOptPerm] at hno
      · rw [getCellW_encOptGrid T.entry i j, hr] at hiso; simpa [encOptPerm, isAut] using hiso
    · intro m i₁ j₁ i₂ j₂ hm1 hm2 a b ha hb
      rcases hcl m.val m.isLt i₁.val i₁.isLt j₁.val j₁.isLt with hnm1 | hno1 | ⟨_, hprod⟩
      · exact absurd hm1 hnm1
      · rw [getCellW_encOptGrid T.entry i₁ j₁, ha] at hno1; simp [encOptPerm] at hno1
      · rcases hprod i₂.val i₂.isLt j₂.val j₂.isLt with hnm2 | hno2 | hsift
        · exact absurd hm2 hnm2
        · rw [getCellW_encOptGrid T.entry i₂ j₂, hb] at hno2; simp [encOptPerm] at hno2
        · rw [getCellW_encOptGrid T.entry i₁ j₁, ha, getCellW_encOptGrid T.entry i₂ j₂, hb] at hsift
          simp only [encOptPerm, List.tail_cons, mulPermW_encPerm, siftFromW_enc, idPermW_eq] at hsift
          exact encOptPerm_injective (by simpa [encOptPerm] using hsift)
    · intro m i₁ j₁ hm1 a ha
      rcases hcl m.val m.isLt i₁.val i₁.isLt j₁.val j₁.isLt with hnm1 | hno1 | ⟨hinv, _⟩
      · exact absurd hm1 hnm1
      · rw [getCellW_encOptGrid T.entry i₁ j₁, ha] at hno1; simp [encOptPerm] at hno1
      · rw [getCellW_encOptGrid T.entry i₁ j₁, ha] at hinv
        simp only [encOptPerm, List.tail_cons, invPermW_encPerm, siftFromW_enc, idPermW_eq] at hinv
        exact encOptPerm_injective (by simpa [encOptPerm] using hinv)
  · rintro ⟨hwf, haut, hprod, hinv⟩
    refine ⟨⟨hwf, fun i hi j hj => ?_⟩, fun m hm i1 hi1 j1 hj1 => ?_⟩
    · rw [getCellW_encOptGrid T.entry ⟨i, hi⟩ ⟨j, hj⟩]
      cases hr : T.entry ⟨i, hi⟩ ⟨j, hj⟩ with
      | none => left; rfl
      | some r => right; simpa [encOptPerm, isAut] using haut ⟨i, hi⟩ ⟨j, hj⟩ r hr
    · by_cases hm1 : m ≤ i1
      · right; rw [getCellW_encOptGrid T.entry ⟨i1, hi1⟩ ⟨j1, hj1⟩]
        cases ha : T.entry ⟨i1, hi1⟩ ⟨j1, hj1⟩ with
        | none => left; rfl
        | some a =>
          right; refine ⟨?_, fun i2 hi2 j2 hj2 => ?_⟩
          · simp only [encOptPerm, List.tail_cons, invPermW_encPerm, siftFromW_enc, idPermW_eq]
            rw [hinv ⟨m, hm⟩ ⟨i1, hi1⟩ ⟨j1, hj1⟩ hm1 a ha]
          · by_cases hm2 : m ≤ i2
            · right; rw [getCellW_encOptGrid T.entry ⟨i2, hi2⟩ ⟨j2, hj2⟩]
              cases hb : T.entry ⟨i2, hi2⟩ ⟨j2, hj2⟩ with
              | none => left; rfl
              | some b =>
                right; simp only [encOptPerm, List.tail_cons, mulPermW_encPerm, siftFromW_enc, idPermW_eq]
                rw [hprod ⟨m, hm⟩ ⟨i1, hi1⟩ ⟨j1, hj1⟩ ⟨i2, hi2⟩ ⟨j2, hj2⟩ hm1 hm2 a b ha hb]
            · left; exact hm2
      · left; exact hm1

/-- `CorePolyTimeFn` closure for `isClosedSGSW`. -/
theorem core_isClosedSGSW {fn fT fg : Word → Word}
    (hn : CorePolyTimeFn fn) (hT : CorePolyTimeFn fT) (hg : CorePolyTimeFn fg) :
    CorePolyTimeFn (fun z => [isClosedSGSW (fn z) (fT z) (fg z)]) := by
  have h1 := core_isWellFormedSGSW hn hT
  have hn2 := core_comp hn (core_fst_of core_fst)
  have hT2 := core_comp hT (core_fst_of core_fst)
  have hg2 := core_comp hg (core_fst_of core_fst)
  have hc2 := core_getCellW hn2 hT2 (core_snd_of core_fst) core_snd
  have h2 := core_forallRange hn
    (p := fun z iW => forallRangeW (fn z) (fun jW =>
      let c := getCellW (fn z) (fT z) iW jW
      !(c.headD false) || isIsoW (fn z) (fg z) (fg z) c.tail))
    (core_forallRange (core_comp hn core_fst)
      (p := fun zi jW =>
        let c := getCellW (fn (fstWord zi)) (fT (fstWord zi)) (sndWord zi) jW
        !(c.headD false) || isIsoW (fn (fstWord zi)) (fg (fstWord zi)) (fg (fstWord zi)) c.tail)
      (core_impBit (core_headD_false hc2) (core_isIsoW hn2 hg2 hg2 (core_tailW_of hc2))))
  have hbase5 := core_fst_of (core_fst_of (core_fst_of (core_fst_of core_fst)))
  have hn5 := core_comp hn hbase5; have hT5 := core_comp hT hbase5
  have hm5 := core_snd_of (core_fst_of (core_fst_of (core_fst_of core_fst)))
  have hi15 := core_snd_of (core_fst_of (core_fst_of core_fst))
  have hj15 := core_snd_of (core_fst_of core_fst)
  have hi25 := core_snd_of core_fst; have hj25 := core_snd
  have hc15 := core_getCellW hn5 hT5 hi15 hj15; have hc25 := core_getCellW hn5 hT5 hi25 hj25
  have hbody5 := core_impBit (core_unaryLe hm5 hi25)
    (core_impBit (core_headD_false hc25)
      (core_eq
        (core_siftFromW hn5 hT5 hm5 (core_mulPermW hn5 (core_tailW_of hc15) (core_tailW_of hc25)))
        (core_consBit_of (core_idPermW hn5) true)))
  have hbase4 := core_fst_of (core_fst_of (core_fst_of core_fst))
  have hloop4 := core_forallRange (core_comp hn hbase4)
    (p := fun z4 j2W =>
      let z := fstWord (fstWord (fstWord (fstWord z4)))
      let mW := sndWord (fstWord (fstWord (fstWord z4)))
      let i1W := sndWord (fstWord (fstWord z4))
      let j1W := sndWord (fstWord z4)
      let i2W := sndWord z4
      let c1 := getCellW (fn z) (fT z) i1W j1W
      let c2 := getCellW (fn z) (fT z) i2W j2W
      !(unaryLe mW i2W) || (!(c2.headD false) ||
        (siftFromW (fn z) (fT z) mW (mulPermW (fn z) c1.tail c2.tail) == (true :: idPermW (fn z)))))
    (hbody5.of_eq fun _ => rfl)
  have hbase3 := core_fst_of (core_fst_of core_fst)
  have hn3 := core_comp hn hbase3; have hT3 := core_comp hT hbase3
  have hm3 := core_snd_of (core_fst_of core_fst)
  have hi13 := core_snd_of core_fst; have hj13 := core_snd
  have hc13 := core_getCellW hn3 hT3 hi13 hj13
  have hbody3 := core_impBit (core_unaryLe hm3 hi13)
    (core_impBit (core_headD_false hc13)
      (core_andBit
        (core_eq (core_siftFromW hn3 hT3 hm3 (core_invPermW hn3 (core_tailW_of hc13)))
          (core_consBit_of (core_idPermW hn3) true))
        (core_forallRange hn3
          (p := fun z3 i2W => forallRangeW (fn (fstWord (fstWord (fstWord z3)))) (fun j2W =>
            let z := fstWord (fstWord (fstWord z3))
            let mW := sndWord (fstWord (fstWord z3))
            let c1 := getCellW (fn z) (fT z) (sndWord (fstWord z3)) (sndWord z3)
            let c2 := getCellW (fn z) (fT z) i2W j2W
            !(unaryLe mW i2W) || (!(c2.headD false) ||
              (siftFromW (fn z) (fT z) mW (mulPermW (fn z) c1.tail c2.tail) == (true :: idPermW (fn z))))))
          (hloop4.of_eq fun _ => rfl))))
  have hloop2 := core_forallRange (core_comp hn (core_fst_of core_fst))
    (p := fun z2 j1W =>
      let z := fstWord (fstWord z2); let mW := sndWord (fstWord z2); let i1W := sndWord z2
      let c1 := getCellW (fn z) (fT z) i1W j1W
      !(unaryLe mW i1W) || (!(c1.headD false) ||
        (siftFromW (fn z) (fT z) mW (invPermW (fn z) c1.tail) == (true :: idPermW (fn z))) &&
        forallRangeW (fn z) (fun i2W => forallRangeW (fn z) (fun j2W =>
          let c2 := getCellW (fn z) (fT z) i2W j2W
          !(unaryLe mW i2W) || (!(c2.headD false) ||
            (siftFromW (fn z) (fT z) mW (mulPermW (fn z) c1.tail c2.tail) == (true :: idPermW (fn z))))))))
    (hbody3.of_eq fun _ => rfl)
  have hloop1 := core_forallRange (core_comp hn core_fst)
    (p := fun z1 i1W => forallRangeW (fn (fstWord z1)) (fun j1W =>
      let z := fstWord z1; let mW := sndWord z1
      let c1 := getCellW (fn z) (fT z) i1W j1W
      !(unaryLe mW i1W) || (!(c1.headD false) ||
        (siftFromW (fn z) (fT z) mW (invPermW (fn z) c1.tail) == (true :: idPermW (fn z))) &&
        forallRangeW (fn z) (fun i2W => forallRangeW (fn z) (fun j2W =>
          let c2 := getCellW (fn z) (fT z) i2W j2W
          !(unaryLe mW i2W) || (!(c2.headD false) ||
            (siftFromW (fn z) (fT z) mW (mulPermW (fn z) c1.tail c2.tail) == (true :: idPermW (fn z)))))))))
    (hloop2.of_eq fun _ => rfl)
  have h3 := core_forallRange hn
    (p := fun z mW => forallRangeW (fn z) (fun i1W => forallRangeW (fn z) (fun j1W =>
      let c1 := getCellW (fn z) (fT z) i1W j1W
      !(unaryLe mW i1W) || (!(c1.headD false) ||
        (siftFromW (fn z) (fT z) mW (invPermW (fn z) c1.tail) == (true :: idPermW (fn z))) &&
        forallRangeW (fn z) (fun i2W => forallRangeW (fn z) (fun j2W =>
          let c2 := getCellW (fn z) (fT z) i2W j2W
          !(unaryLe mW i2W) || (!(c2.headD false) ||
            (siftFromW (fn z) (fT z) mW (mulPermW (fn z) c1.tail c2.tail) == (true :: idPermW (fn z))))))))))
    (hloop1.of_eq fun _ => rfl)
  exact core_andBit (core_andBit h1 h2) h3

/-- Word-level greedy selector `bestEntryW nW TW mW pW` matching `bestEntry T m π`. -/
def bestEntryW (nW TW mW pW : Word) : Word :=
  (List.range nW.length).foldl
    (fun best j =>
      let jW := List.replicate j true
      let c := getCellW nW TW mW jW
      if c.headD false && lenLtW (applyPermU nW pW jW) (applyPermU nW pW (applyPermU nW best mW)) then
        c.tail
      else best)
    (idPermW nW)

/-- Exact equality `bestEntryW` on encoded table and permutation. -/
@[simp] theorem bestEntryW_enc {n : ℕ} (T : SGSTable n) (m : Fin n) (π : Equiv.Perm (Fin n)) :
    bestEntryW (List.replicate n true) (encOptGrid T.entry) (List.replicate m.val true) (encPerm π) =
      encPerm (bestEntry T m π) := by
  unfold bestEntryW bestEntry
  rw [List.length_replicate, idPermW_eq]
  let stepB (bW : Word) (j : ℕ) : Word :=
    let jW := List.replicate j true
    let c := getCellW (List.replicate n true) (encOptGrid T.entry) (List.replicate m.val true) jW
    if c.headD false &&
        lenLtW (applyPermU (List.replicate n true) (encPerm π) jW)
          (applyPermU (List.replicate n true) (encPerm π)
            (applyPermU (List.replicate n true) bW (List.replicate m.val true))) then
      c.tail
    else bW
  have hgen : ∀ (js : List (Fin n)) (best : Equiv.Perm (Fin n)),
      (js.map Fin.val).foldl stepB (encPerm best) = encPerm (bestEntryAux T m π js best) := by
    intro js; induction js with
    | nil => intro best; rfl
    | cons j rest ih =>
      intro best
      rw [List.map_cons, List.foldl_cons, bestEntryAux]
      have hst : stepB (encPerm best) j.val =
          match T.entry m j with
          | none => encPerm best
          | some r => if (π j).val < (π (best m)).val then encPerm r else encPerm best := by
        dsimp only [stepB]
        rw [getCellW_encOptGrid T.entry m j, applyPermU_encPerm π j,
          applyPermU_encPerm best m, applyPermU_encPerm π (best m)]
        cases T.entry m j with
        | none => simp [encOptPerm]
        | some r => simp [encOptPerm, lenLtW_eq]
      rw [hst]
      cases T.entry m j with
      | none => exact ih best
      | some r => split_ifs <;> [exact ih r; exact ih best]
  change (List.range n).foldl stepB (encPerm 1) = _
  rw [← map_val_finRange n]; exact hgen (List.finRange n) 1

/-- `CorePolyTimeFn` closure for `bestEntryW`. -/
theorem core_bestEntryW {fn fT fm fp : Word → Word}
    (hn : CorePolyTimeFn fn) (hT : CorePolyTimeFn fT)
    (hm : CorePolyTimeFn fm) (hp : CorePolyTimeFn fp) :
    CorePolyTimeFn (fun z => bestEntryW (fn z) (fT z) (fm z) (fp z)) := by
  rcases hn with ⟨wn⟩; have hn' : CorePolyTimeFn fn := ⟨wn⟩
  have hn1 := core_comp hn' core_fst; have hT1 := core_comp hT core_fst
  have hm1 := core_comp hm core_fst; have hp1 := core_comp hp core_fst
  have hj1 := core_fst_of core_snd; have hbest := core_snd_of core_snd
  have hc := core_getCellW hn1 hT1 hm1 hj1
  exact core_boundedIndexFold
    (stepFn := fun u jW best =>
      let c := getCellW (fn u) (fT u) (fm u) jW
      if c.headD false &&
          lenLtW (applyPermU (fn u) (fp u) jW)
            (applyPermU (fn u) (fp u) (applyPermU (fn u) best (fm u))) then c.tail else best)
    hn' (core_idPermW hn')
    (core_iteBool
      (core_andBit (core_headD_false hc)
        (core_lenLt (core_applyPermU hn1 hp1 hj1)
          (core_applyPermU hn1 hp1 (core_applyPermU hn1 hbest hm1))))
      (core_tailW_of hc) hbest)
    (fun u _ st => st.length ≤ (fn u).length * (fn u).length)
    (wn.coeff * wn.coeff) (2 * wn.deg)
    (fun u => idPermW_len_le (fn u))
    (fun u j st _ hst => by
      dsimp only; split_ifs
      · have hcl : (getCellW (fn u) (fT u) (fm u) (List.replicate j true)).length ≤
            (fn u).length * (fn u).length + 1 := by
          unfold getCellW; rw [takeUnary_eq, List.length_take, List.length_cons, btUnaryMul_len]
          exact Nat.min_le_left _ _
        cases hcell : getCellW (fn u) (fT u) (fm u) (List.replicate j true) with
        | nil => simp
        | cons _ tl => rw [hcell, List.length_cons] at hcl; simp; omega
      · exact hst)
    (fun u _ st hst => hst.trans (sq_len_bound wn u))

/-- Word-level greedy left-coset minimizer `canonCosetRepW nW TW mW pW`. -/
def canonCosetRepW (nW TW mW pW : Word) : Word :=
  (List.range nW.length).foldl
    (fun cur k =>
      let kW := List.replicate k true
      if unaryLe mW kW then mulPermW nW cur (bestEntryW nW TW kW cur) else cur)
    pW

/-- Exact equality `canonCosetRepW` matching `canonCosetRep T m π`. -/
@[simp] theorem canonCosetRepW_enc {n : ℕ} (T : SGSTable n) (m : ℕ) (π : Equiv.Perm (Fin n)) :
    canonCosetRepW (List.replicate n true) (encOptGrid T.entry) (List.replicate m true) (encPerm π) =
      encPerm (canonCosetRep T m π) := by
  unfold canonCosetRepW; rw [List.length_replicate]
  let stepFn (cur : Word) (k : ℕ) : Word :=
    let kW := List.replicate k true
    if unaryLe (List.replicate m true) kW then
      mulPermW (List.replicate n true) cur (bestEntryW (List.replicate n true) (encOptGrid T.entry) kW cur)
    else cur
  have hprefix : ∀ j, j ≤ m → (List.range j).foldl stepFn (encPerm π) = encPerm π := by
    intro j hj; induction j with
    | zero => rfl
    | succ j ih =>
      rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
      dsimp only [stepFn]; rw [unaryLe_eq]; simp [show ¬ (m ≤ j) by omega]
  have hsuff : ∀ (steps k : ℕ) (σ : Equiv.Perm (Fin n)), m ≤ k → k + steps = n →
      ((List.range steps).map (· + k)).foldl stepFn (encPerm σ) =
        encPerm (canonCosetRepAux T steps k σ) := by
    intro steps; induction steps with
    | zero => intro k σ _ _; rfl
    | succ steps ih =>
      intro k σ hmk hsum
      have hkn : k < n := by omega
      rw [List.range_succ_eq_map, List.map_cons, List.foldl_cons, Nat.zero_add, List.map_map]
      have hmap : ((· + k) ∘ Nat.succ) = (· + (k + 1)) := by funext x; dsimp; omega
      rw [hmap]
      have hst : stepFn (encPerm σ) k = encPerm (σ * bestEntry T ⟨k, hkn⟩ σ) := by
        dsimp only [stepFn]; rw [unaryLe_eq]
        simp only [List.length_replicate, hmk, decide_true, ↓reduceIte,
          bestEntryW_enc T ⟨k, hkn⟩ σ, mulPermW_encPerm]
      rw [hst, canonCosetRepAux]; simp only [hkn, ↓reduceDIte]
      exact ih (k + 1) (σ * bestEntry T ⟨k, hkn⟩ σ) (by omega) (by omega)
  by_cases hmn : m ≤ n
  · change (List.range n).foldl stepFn (encPerm π) = encPerm (canonCosetRep T m π)
    rw [range_split_add hmn, List.foldl_append, hprefix m (le_refl m)]
    exact hsuff (n - m) m π (le_refl m) (by omega)
  · have hnm : n ≤ m := by omega
    change (List.range n).foldl stepFn (encPerm π) = encPerm (canonCosetRep T m π)
    rw [hprefix n hnm, canonCosetRep, Nat.sub_eq_zero_of_le hnm, canonCosetRepAux]

/-- `CorePolyTimeFn` closure for `canonCosetRepW`. -/
theorem core_canonCosetRepW {fn fT fm fp : Word → Word}
    (hn : CorePolyTimeFn fn) (hT : CorePolyTimeFn fT)
    (hm : CorePolyTimeFn fm) (hp : CorePolyTimeFn fp) :
    CorePolyTimeFn (fun z => canonCosetRepW (fn z) (fT z) (fm z) (fp z)) := by
  rcases hn with ⟨wn⟩; rcases hp with ⟨wp⟩
  have hn' : CorePolyTimeFn fn := ⟨wn⟩; have hp' : CorePolyTimeFn fp := ⟨wp⟩
  have hn1 := core_comp hn' core_fst; have hT1 := core_comp hT core_fst
  have hm1 := core_comp hm core_fst; have hk1 := core_fst_of core_snd; have hcur := core_snd_of core_snd
  exact core_boundedIndexFold
    (stepFn := fun u kW cur =>
      if unaryLe (fm u) kW then mulPermW (fn u) cur (bestEntryW (fn u) (fT u) kW cur) else cur)
    hn' hp'
    (core_iteBool (core_unaryLe hm1 hk1)
      (core_mulPermW hn1 hcur (core_bestEntryW hn1 hT1 hk1 hcur)) hcur)
    (fun u _ st => st.length ≤ (fn u).length * (fn u).length + (fp u).length)
    (wn.coeff * wn.coeff + wp.coeff) (max (2 * wn.deg) wp.deg)
    (fun _ => Nat.le_add_left _ _)
    (fun u k st _ hst => by
      split_ifs
      · exact (mulPermW_len_le (fn u) st _).trans (Nat.le_add_right _ _)
      · exact hst)
    (fun u _ st hst => by
      have h1 : 1 ≤ u.length + 1 := Nat.succ_pos _
      have hsq := (sq_len_bound wn u).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 (le_max_left (2 * wn.deg) wp.deg)))
      have hpl := (wp.toPolyWitness.len_le u).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 (le_max_right (2 * wn.deg) wp.deg)))
      rw [Nat.add_mul]; omega)

/-- Word-level canonical coset-minimum test `isCosetMinW nW TW mW pW`. -/
def isCosetMinW (nW TW mW pW : Word) : Bool :=
  pW == canonCosetRepW nW TW mW pW

/-- Exact equivalence of `isCosetMinW` and `isCosetMin`. -/
@[simp] theorem isCosetMinW_enc {n : ℕ} (T : SGSTable n) (m : ℕ) (π : Equiv.Perm (Fin n)) :
    isCosetMinW (List.replicate n true) (encOptGrid T.entry) (List.replicate m true) (encPerm π) =
      isCosetMin T m π := by
  unfold isCosetMinW
  rw [canonCosetRepW_enc]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, isCosetMin_eq_true_iff]
  exact ⟨fun h => encPerm_injective h, fun h => congrArg encPerm h⟩

/-- `CorePolyTimeFn` closure for `isCosetMinW`. -/
theorem core_isCosetMinW {fn fT fm fp : Word → Word}
    (hn : CorePolyTimeFn fn) (hT : CorePolyTimeFn fT)
    (hm : CorePolyTimeFn fm) (hp : CorePolyTimeFn fp) :
    CorePolyTimeFn (fun z => [isCosetMinW (fn z) (fT z) (fm z) (fp z)]) :=
  core_eq hp (core_canonCosetRepW hn hT hm hp)

/-- Word-level canonical SGS table checker `isCanonicalSGSTableW nW TW gW`. -/
def isCanonicalSGSTableW (nW TW gW : Word) : Bool :=
  isClosedSGSW nW TW gW &&
  forallRangeW nW (fun iW => forallRangeW nW (fun jW =>
    !(lenLtW iW jW) ||
      let c := getCellW nW TW iW jW
      !(c.headD false) || isCosetMinW nW TW (true :: iW) c.tail))

/-- Exact equivalence of `isCanonicalSGSTableW` and `isCanonicalSGSTable`. -/
@[simp] theorem isCanonicalSGSTableW_enc {n : ℕ} (T : SGSTable n) (G : Graph n) :
    isCanonicalSGSTableW (List.replicate n true) (encOptGrid T.entry) (encGraph G) =
      isCanonicalSGSTable T G := by
  unfold isCanonicalSGSTableW forallRangeW
  apply Bool.eq_iff_iff.mpr
  rw [isCanonicalSGSTable_eq_true_iff]
  simp only [Bool.and_eq_true, isClosedSGSW_enc, List.length_replicate, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true', lenLtW_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨hcl, hcan⟩
    refine ⟨hcl, fun i j hij r hr => ?_⟩
    rcases hcan i.val i.isLt j.val j.isLt with hnot | hrest
    · exact absurd hij hnot
    · rcases hrest with hno | hmin
      · rw [getCellW_encOptGrid T.entry i j, hr] at hno; simp [encOptPerm] at hno
      · rw [getCellW_encOptGrid T.entry i j, hr] at hmin
        have hrep : true :: List.replicate i.val true = List.replicate (i.val + 1) true := rfl
        rw [hrep] at hmin
        simpa [encOptPerm] using hmin
  · rintro ⟨hcl, hcan⟩
    refine ⟨hcl, fun i hi j hj => ?_⟩
    by_cases hij : i < j
    · right
      rw [getCellW_encOptGrid T.entry ⟨i, hi⟩ ⟨j, hj⟩]
      cases hr : T.entry ⟨i, hi⟩ ⟨j, hj⟩ with
      | none => left; rfl
      | some r =>
        right
        have hrep : true :: List.replicate i true = List.replicate (i + 1) true := rfl
        rw [hrep]
        simpa [encOptPerm] using hcan ⟨i, hi⟩ ⟨j, hj⟩ hij r hr
    · left; exact hij

/-- `CorePolyTimeFn` closure for `isCanonicalSGSTableW`. -/
theorem core_isCanonicalSGSTableW {fn fT fg : Word → Word}
    (hn : CorePolyTimeFn fn) (hT : CorePolyTimeFn fT) (hg : CorePolyTimeFn fg) :
    CorePolyTimeFn (fun z => [isCanonicalSGSTableW (fn z) (fT z) (fg z)]) := by
  have hn2 := core_comp hn (core_fst_of core_fst)
  have hT2 := core_comp hT (core_fst_of core_fst)
  have hi2 := core_snd_of core_fst
  have hj2 := core_snd
  have hc2 := core_getCellW hn2 hT2 hi2 hj2
  exact core_andBit (core_isClosedSGSW hn hT hg)
    (core_forallRange hn
      (p := fun z iW => forallRangeW (fn z) (fun jW =>
        !(lenLtW iW jW) ||
          let c := getCellW (fn z) (fT z) iW jW
          !(c.headD false) || isCosetMinW (fn z) (fT z) (true :: iW) c.tail))
      (core_forallRange (core_comp hn core_fst)
        (core_impBit (core_lenLt hi2 hj2)
          (core_impBit (core_headD_false hc2)
            (core_isCosetMinW hn2 hT2 (core_consBit_of hi2 true) (core_tailW_of hc2))))))

/-- Two-bit encoding of unit signs `{-1, 0, +1}`: `[true, true]` for `+1`, `[false, true]` for `-1`,
`[false, false]` for `0`. -/
def encUnitSign (z : ℤ) : Word :=
  if z = 1 then [true, true] else if z = -1 then [false, true] else [false, false]

/-- Two-bit unit-sign multiplication `mulSignW a b`. -/
def mulSignW (a b : Word) : Word :=
  if a == [true, true] then b
  else if a == [false, true] then
    if b == [true, true] then [false, true]
    else if b == [false, true] then [true, true]
    else [false, false]
  else [false, false]

/-- `mulSignW` matches integer multiplication on unit signs. -/
theorem mulSignW_encUnitSign {a b : ℤ} (ha : IsUnitSign a) (hb : IsUnitSign b) :
    mulSignW (encUnitSign a) (encUnitSign b) = encUnitSign (a * b) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> rfl

/-- `CorePolyTimeFn` closure for `mulSignW`. -/
theorem core_mulSignW {fa fb : Word → Word} (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun u => mulSignW (fa u) (fb u)) :=
  core_iteBool (core_eq ha (core_const [true, true])) hb
    (core_iteBool (core_eq ha (core_const [false, true]))
      (core_iteBool (core_eq hb (core_const [true, true])) (core_const [false, true])
        (core_iteBool (core_eq hb (core_const [false, true])) (core_const [true, true])
          (core_const [false, false])))
      (core_const [false, false]))

/-- Word-level single-pair factor `cFullFactorW` returning a 2-bit unit sign. -/
def cFullFactorW (nW g0W TW psiW iW jW : Word) : Word :=
  let c := getCellW nW psiW iW jW
  if !c.headD false then [true, true]
  else
    let π := c.tail
    if lenLtW iW jW && !(getCellW nW TW iW jW).headD false &&
        isIsoW nW g0W g0W π && fixesLtW nW π iW &&
        (evalPermW nW π iW == encFinW nW jW) &&
        isCosetMinW nW TW (true :: iW) π then
      [false, true]
    else [false, false]

/-- Exact equality `cFullFactorW` matching `encUnitSign (cFullFactorLeaf G₀ T (i, j) (ψ (i, j)))`. -/
@[simp] theorem cFullFactorW_enc {n : ℕ} (G₀ : Graph n) (T : SGSTable n)
    (ψ : Fin n × Fin n → Option (Equiv.Perm (Fin n))) (i j : Fin n) :
    cFullFactorW (List.replicate n true) (encGraph G₀) (encOptGrid T.entry)
      (encOptGrid (fun a b => ψ (a, b))) (List.replicate i.val true) (List.replicate j.val true) =
      encUnitSign (cFullFactorLeaf G₀ T (i, j) (ψ (i, j))) := by
  unfold cFullFactorW cFullFactorLeaf
  rw [getCellW_encOptGrid (fun a b => ψ (a, b)) i j]
  cases hψ : ψ (i, j) with
  | none => rfl
  | some π =>
    dsimp only [encOptPerm]
    rw [List.headD_cons, List.tail_cons, getCellW_encOptGrid T.entry i j]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, lenLtW_eq, List.length_replicate,
      isIsoW_enc, fixesLtW_enc, evalPermW_encPerm, encFinW_eq_encFin]
    have hcond :
        (decide (i.val < j.val) && !(encOptPerm (T.entry i j)).headD false && isIso G₀ G₀ π &&
          fixesLt π i.val && (encFin n (π i) == encFin n j) && isCosetMin T (i.val + 1) π) =
        decide (i < j ∧ T.entry i j = none ∧ isMissingFiberMin G₀ T i j π = true) := by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq,
        isMissingFiberMin, inAutFiber, isAut]
      have hnone : (encOptPerm (T.entry i j)).headD false = false ↔ T.entry i j = none := by
        cases T.entry i j <;> simp [encOptPerm]
      have hfin : encFin n (π i) = encFin n j ↔ π i = j :=
        ⟨fun h => encFin_injective n h, fun h => congrArg (encFin n) h⟩
      rw [hnone, hfin]
      change (((((i < j ∧ T.entry i j = none) ∧ isIso G₀ G₀ π = true) ∧ fixesLt π i.val = true) ∧
          π i = j) ∧ isCosetMin T (i.val + 1) π = true) ↔ _
      tauto
    have hrep : true :: List.replicate i.val true = List.replicate (i.val + 1) true := rfl
    rw [hrep, isCosetMinW_enc, hcond]
    by_cases hP : i < j ∧ T.entry i j = none ∧ isMissingFiberMin G₀ T i j π = true <;>
      simp [hP, encUnitSign]

/-- `CorePolyTimeFn` closure for `cFullFactorW`. -/
theorem core_cFullFactorW {fn fg fT fpsi fi fj : Word → Word}
    (hn : CorePolyTimeFn fn) (hg : CorePolyTimeFn fg) (hT : CorePolyTimeFn fT)
    (hpsi : CorePolyTimeFn fpsi) (hi : CorePolyTimeFn fi) (hj : CorePolyTimeFn fj) :
    CorePolyTimeFn (fun z => cFullFactorW (fn z) (fg z) (fT z) (fpsi z) (fi z) (fj z)) := by
  have hc := core_getCellW hn hpsi hi hj
  have hpi := core_tailW_of hc
  have hcond := core_andBit
    (core_andBit
      (core_andBit
        (core_andBit
          (core_andBit (core_lenLt hi hj) (core_notBit (core_headD_false (core_getCellW hn hT hi hj))))
          (core_isIsoW hn hg hg hpi))
        (core_fixesLtW hn hpi hi))
      (core_eq (core_evalPermW hn hpi hi) (core_encFinW hn hj)))
    (core_isCosetMinW hn hT (core_consBit_of hi true) hpi)
  exact core_iteBool (core_notBit (core_headD_false hc)) (core_const [true, true])
    (core_iteBool hcond (core_const [false, true]) (core_const [false, false]))

/-- Word-level row product for `cFullLeafSignW`. -/
def cFullRowSignW (nW g0W TW psiW iW : Word) : Word :=
  (List.range nW.length).foldl
    (fun acc j => mulSignW acc (cFullFactorW nW g0W TW psiW iW (List.replicate j true)))
    [true, true]

/-- Word-level full grid product `cFullLeafSignW` returning a 2-bit unit sign. -/
def cFullLeafSignW (nW g0W TW psiW : Word) : Word :=
  (List.range nW.length).foldl
    (fun acc i => mulSignW acc (cFullRowSignW nW g0W TW psiW (List.replicate i true)))
    [true, true]

private theorem foldl_mulSignW_eq_prod {α : Type*} (l : List α) (f : α → ℤ)
    (hf : ∀ a ∈ l, IsUnitSign (f a)) (init : ℤ) (hinit : IsUnitSign init) :
    l.foldl (fun acc a => mulSignW acc (encUnitSign (f a))) (encUnitSign init) =
      encUnitSign (init * (l.map f).prod) := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    have ha : IsUnitSign (f a) := hf a List.mem_cons_self
    rw [mulSignW_encUnitSign hinit ha, ih (fun x hx => hf x (List.mem_cons_of_mem a hx))
      (init * f a) (isUnitSign_mul hinit ha), mul_assoc]

private theorem list_map_finRange_prod {n : ℕ} (f : Fin n → ℤ) :
    ((List.finRange n).map f).prod = ∏ i : Fin n, f i := by
  rw [← List.prod_toFinset _ (List.nodup_finRange n)]
  congr 1; ext i; simp

/-- Exact equality `cFullLeafSignW` matching `encUnitSign (cFullLeafSign G₀ T ψ)`. -/
@[simp] theorem cFullLeafSignW_enc {n : ℕ} (G₀ : Graph n) (T : SGSTable n)
    (ψ : Fin n × Fin n → Option (Equiv.Perm (Fin n))) :
    cFullLeafSignW (List.replicate n true) (encGraph G₀) (encOptGrid T.entry)
      (encOptGrid (fun a b => ψ (a, b))) = encUnitSign (cFullLeafSign G₀ T ψ) := by
  have hrow : ∀ i : Fin n,
      cFullRowSignW (List.replicate n true) (encGraph G₀) (encOptGrid T.entry)
        (encOptGrid (fun a b => ψ (a, b))) (List.replicate i.val true) =
      encUnitSign (∏ j : Fin n, cFullFactorLeaf G₀ T (i, j) (ψ (i, j))) := by
    intro i; unfold cFullRowSignW
    rw [List.length_replicate, ← map_val_finRange n, List.foldl_map]
    change (List.finRange n).foldl _ (encUnitSign 1) = _
    have heq : (fun acc (j : Fin n) => mulSignW acc
        (cFullFactorW (List.replicate n true) (encGraph G₀) (encOptGrid T.entry)
          (encOptGrid (fun a b => ψ (a, b))) (List.replicate i.val true) (List.replicate j.val true))) =
      (fun acc (j : Fin n) => mulSignW acc (encUnitSign (cFullFactorLeaf G₀ T (i, j) (ψ (i, j))))) :=
      funext fun acc => funext fun j => by rw [cFullFactorW_enc]
    rw [heq, foldl_mulSignW_eq_prod _ _ (fun j _ => isUnitSign_cFullFactorLeaf G₀ T (i, j) (ψ (i, j)))
      1 (Or.inr (Or.inr rfl)), one_mul, list_map_finRange_prod]
  unfold cFullLeafSignW
  rw [List.length_replicate, ← map_val_finRange n, List.foldl_map]
  change (List.finRange n).foldl _ (encUnitSign 1) = _
  have heq : (fun acc (i : Fin n) => mulSignW acc
      (cFullRowSignW (List.replicate n true) (encGraph G₀) (encOptGrid T.entry)
        (encOptGrid (fun a b => ψ (a, b))) (List.replicate i.val true))) =
    (fun acc (i : Fin n) => mulSignW acc
      (encUnitSign (∏ j : Fin n, cFullFactorLeaf G₀ T (i, j) (ψ (i, j))))) :=
    funext fun acc => funext fun i => by rw [hrow i]
  rw [heq, foldl_mulSignW_eq_prod _ _
      (fun i _ => isUnitSign_prod Finset.univ _ (fun j _ => isUnitSign_cFullFactorLeaf G₀ T (i, j) (ψ (i, j))))
      1 (Or.inr (Or.inr rfl)), one_mul, list_map_finRange_prod]
  congr 1; unfold cFullLeafSign; rw [Fintype.prod_prod_type]

/-- `CorePolyTimeFn` closure for `cFullLeafSignW`. -/
theorem core_cFullLeafSignW {fn fg fT fpsi : Word → Word}
    (hn : CorePolyTimeFn fn) (hg : CorePolyTimeFn fg)
    (hT : CorePolyTimeFn fT) (hpsi : CorePolyTimeFn fpsi) :
    CorePolyTimeFn (fun z => cFullLeafSignW (fn z) (fg z) (fT z) (fpsi z)) := by
  have hmulLen2 : ∀ a b : Word, b.length ≤ 2 → (mulSignW a b).length ≤ 2 := by
    intro a b hb; unfold mulSignW; split_ifs <;> simp [hb]
  have hfacLen2 : ∀ a b c d e f : Word, (cFullFactorW a b c d e f).length ≤ 2 := by
    intro a b c d e f; unfold cFullFactorW; dsimp only; split_ifs <;> simp
  have hrowCore : ∀ {fn' fg' fT' fpsi' fi' : Word → Word},
      CorePolyTimeFn fn' → CorePolyTimeFn fg' → CorePolyTimeFn fT' →
      CorePolyTimeFn fpsi' → CorePolyTimeFn fi' →
      CorePolyTimeFn (fun z => cFullRowSignW (fn' z) (fg' z) (fT' z) (fpsi' z) (fi' z)) := by
    intro fn' fg' fT' fpsi' fi' hn' hg' hT' hpsi' hi'
    exact core_boundedIndexFold
      (stepFn := fun u jW st => mulSignW st (cFullFactorW (fn' u) (fg' u) (fT' u) (fpsi' u) (fi' u) jW))
      hn' (core_const [true, true])
      (core_mulSignW (core_snd_of core_snd)
        (core_cFullFactorW (core_comp hn' core_fst) (core_comp hg' core_fst)
          (core_comp hT' core_fst) (core_comp hpsi' core_fst)
          (core_comp hi' core_fst) (core_fst_of core_snd)))
      (fun _ _ st => st.length ≤ 2) 2 0
      (fun _ => le_refl 2)
      (fun u j st _ _ => hmulLen2 st _ (hfacLen2 _ _ _ _ _ _))
      (fun _ _ st hst => by simpa using hst)
  have hrowLen2 : ∀ a b c d e : Word, (cFullRowSignW a b c d e).length ≤ 2 := by
    intro a b c d e; unfold cFullRowSignW
    induction a.length with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact hmulLen2 _ _ (hfacLen2 _ _ _ _ _ _)
  exact core_boundedIndexFold
    (stepFn := fun u iW st => mulSignW st (cFullRowSignW (fn u) (fg u) (fT u) (fpsi u) iW))
    hn (core_const [true, true])
    (core_mulSignW (core_snd_of core_snd)
      (hrowCore (core_comp hn core_fst) (core_comp hg core_fst)
        (core_comp hT core_fst) (core_comp hpsi core_fst) (core_fst_of core_snd)))
    (fun _ _ st => st.length ≤ 2) 2 0
    (fun _ => le_refl 2)
    (fun u i st _ _ => hmulLen2 st _ (hrowLen2 _ _ _ _ _))
    (fun _ _ st hst => by simpa using hst)

/-- Complete word-level signed-leaf evaluator `ak06WordSign x w` returning `[true, true]` (`+1`),
`[false, true]` (`-1`), or `[false, false]` (`0`). -/
def ak06WordSign (x w : Word) : Word :=
  if isValidGraphPairW x then
    let nW := fstWord x
    let nn := btUnaryMul nW nW
    let g0W := takeUnary nn (sndWord x)
    let g1W := dropUnary nn (sndWord x)
    let tabLen := btUnaryMul nn (true :: nn)
    let TW := takeUnary tabLen w
    let r1 := dropUnary tabLen w
    let psiW := takeUnary tabLen r1
    let r2 := dropUnary tabLen r1
    let sigW := takeUnary nn r2
    let pad := dropUnary nn r2
    if lenEqW TW tabLen && lenEqW psiW tabLen && lenEqW sigW nn && allFalse pad &&
        isValidOptGridW nW TW && isValidOptGridW nW psiW && isValidPermW nW sigW &&
        isCanonicalSGSTableW nW TW g0W && isIsoW nW g0W g1W sigW && isCosetMinW nW TW [] sigW then
      cFullLeafSignW nW g0W TW psiW
    else [false, false]
  else [false, false]

/-- Word-level accepting-leaf predicate `ak06WordAcc x w`. -/
def ak06WordAcc (x w : Word) : Bool :=
  ak06WordSign x w == [true, true]

/-- Word-level rejecting-leaf predicate `ak06WordRej x w`. -/
def ak06WordRej (x w : Word) : Bool :=
  ak06WordSign x w == [false, true]

/-- `ak06WordSign` compiles to `CorePolyTimeFn`. -/
theorem core_ak06WordSign : CorePolyTimeFn (fun z => ak06WordSign (fstWord z) (sndWord z)) := by
  have hx := core_fst; have hw := core_snd
  have hn := core_fst_of hx; have hnn := core_btUnaryMul hn hn
  have hg0 := core_takeUnary hnn (core_snd_of hx); have hg1 := core_dropUnary hnn (core_snd_of hx)
  have htabLen := core_btUnaryMul hnn (core_consBit_of hnn true)
  have hTW := core_takeUnary htabLen hw; have hr1 := core_dropUnary htabLen hw
  have hpsi := core_takeUnary htabLen hr1; have hr2 := core_dropUnary htabLen hr1
  have hsig := core_takeUnary hnn hr2; have hpad := core_dropUnary hnn hr2
  have hok :=
    core_andBit (core_andBit (core_andBit (core_andBit (core_andBit (core_andBit
      (core_andBit (core_andBit (core_andBit (core_lenEq hTW htabLen) (core_lenEq hpsi htabLen))
        (core_lenEq hsig hnn)) (core_allFalse hpad))
      (core_isValidOptGridW hn hTW)) (core_isValidOptGridW hn hpsi))
      (core_isValidPermW hn hsig)) (core_isCanonicalSGSTableW hn hTW hg0))
      (core_isIsoW hn hg0 hg1 hsig)) (core_isCosetMinW hn hTW (core_const []) hsig)
  exact core_iteBool (core_comp core_isValidGraphPairW hx)
    (core_iteBool hok (core_cFullLeafSignW hn hg0 hTW hpsi) (core_const [false, false]))
    (core_const [false, false])

/-- `CorePolyTimeFn` closure for `ak06WordAcc`. -/
theorem core_ak06WordAcc : CorePolyTimeFn (fun z => [ak06WordAcc (fstWord z) (sndWord z)]) :=
  (core_eq core_ak06WordSign (core_const [true, true])).of_eq fun _ => rfl

/-- `CorePolyTimeFn` closure for `ak06WordRej`. -/
theorem core_ak06WordRej : CorePolyTimeFn (fun z => [ak06WordRej (fstWord z) (sndWord z)]) :=
  (core_eq core_ak06WordSign (core_const [false, true])).of_eq fun _ => rfl

/-- Concrete `ClockedGapPMachine` realizing Arvind–Kurur's `F_SPP` / `F_SPP_exec` on
`GraphIsomorphismWord` with witness bit-length `5 * (|x| + 1) ^ 4`. -/
noncomputable def ak06ClockedMachine : ClockedGapPMachine :=
  ClockedGapPMachine.ofCore 5 4 ak06WordAcc ak06WordRej core_ak06WordAcc core_ak06WordRej

/-- Canonical witness encoding `encAK06Witness w` of length `2 * n^2 * (n^2 + 1) + n^2`. -/
def encAK06Witness {n : ℕ} (w : AK06Witness n) : Word :=
  encOptGrid w.1.entry ++ encOptGrid (fun i j => w.2.1 (i, j)) ++ encPerm w.2.2

/-- Exact length of `encAK06Witness w` is bounded by `5 * ((encGraphPair G₀ G₁).length + 1) ^ 4`. -/
theorem encAK06Witness_length_le {n : ℕ} (G₀ G₁ : Graph n) (w : AK06Witness n) :
    (encAK06Witness w).length ≤ ak06ClockedMachine.witLen (encGraphPair G₀ G₁) := by
  have hraw : (encAK06Witness w).length = 2 * (n * (n * (n * n + 1))) + n * n := by
    simp [encAK06Witness]; ring
  have hxlen : n ≤ (encGraphPair G₀ G₁).length := by simp [encGraphPair, pairWord_length]; omega
  have hpow : (n + 1) ^ 4 ≤ ((encGraphPair G₀ G₁).length + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have hpoly : 2 * (n * (n * (n * n + 1))) + n * n ≤ 5 * (n + 1) ^ 4 := by
    have h1n : (n + 1) ^ 4 = n ^ 4 + 4 * n ^ 3 + 6 * n ^ 2 + 4 * n + 1 := by ring
    nlinarith [sq_nonneg n, sq_nonneg (n * n)]
  change (encAK06Witness w).length ≤ 5 * ((encGraphPair G₀ G₁).length + 1) ^ 4
  rw [hraw]; exact hpoly.trans (Nat.mul_le_mul_left 5 hpow)

/-- Exact gap theorem on valid graph-pair inputs: `ak06ClockedMachine.gap (encGraphPair G₀ G₁)`
equals BOTH `F_SPP G₀ G₁` and the executable evaluator `F_SPP_exec G₀ G₁`! -/
theorem ak06ClockedMachine_gap_encGraphPair {n : ℕ} (G₀ G₁ : Graph n) :
    ak06ClockedMachine.gap (encGraphPair G₀ G₁) = F_SPP G₀ G₁ ∧
    ak06ClockedMachine.gap (encGraphPair G₀ G₁) = F_SPP_exec G₀ G₁ := by
  set x := encGraphPair G₀ G₁
  set L := ak06ClockedMachine.witLen x
  have hval : isValidGraphPairW x = true := by
    unfold isValidGraphPairW x encGraphPair
    simp only [isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
      allTrue_eq_true_iff, lenEqW_eq, List.length_append, btUnaryMul_len,
      List.length_replicate, encGraph_length, decide_eq_true_eq, takeUnary_eq, dropUnary_eq]
    refine ⟨⟨⟨⟨trivial, fun b hb => List.eq_of_mem_replicate hb⟩, trivial⟩, ?_⟩, ?_⟩
    · rw [List.take_left' (encGraph_length G₀)]; exact (isValidGraphW_iff n _).mpr ⟨G₀, rfl⟩
    · rw [List.drop_left' (encGraph_length G₀)]; exact (isValidGraphW_iff n _).mpr ⟨G₁, rfl⟩
  set tabN := n * (n * (n * n + 1))
  set rawN := tabN + tabN + n * n
  have hfst : fstWord x = List.replicate n true := by simp [x, encGraphPair, fstWord_pairWord]
  have hsnd : sndWord x = encGraph G₀ ++ encGraph G₁ := by simp [x, encGraphPair, sndWord_pairWord]
  have hnnLen : (btUnaryMul (List.replicate n true) (List.replicate n true)).length = n * n := by
    rw [btUnaryMul_len, List.length_replicate]
  have htabLen : (btUnaryMul (btUnaryMul (List.replicate n true) (List.replicate n true))
      (true :: btUnaryMul (List.replicate n true) (List.replicate n true))).length = tabN := by
    rw [btUnaryMul_len, List.length_cons, hnnLen]; dsimp only [tabN]; ring
  have hraw_le : rawN ≤ L := by
    have := encAK06Witness_length_le G₀ G₁ ⟨emptySGSTable n, fun _ => none, 1⟩
    have hl : (encAK06Witness ⟨emptySGSTable n, fun _ => none, 1⟩).length = rawN := by
      simp [encAK06Witness, rawN, tabN]; ring
    rwa [hl] at this
  have hsign_of_enc : ∀ (w : AK06Witness n) (pad : Word), allFalse pad = true →
      ak06WordSign x (encAK06Witness w ++ pad) = encUnitSign (ak06LeafSign G₀ G₁ w) := by
    intro w pad hpad
    unfold ak06WordSign; simp only [hval, ↓reduceIte, hfst, hsnd]
    have hg0 : takeUnary (btUnaryMul (List.replicate n true) (List.replicate n true))
        (encGraph G₀ ++ encGraph G₁) = encGraph G₀ := by
      rw [takeUnary_eq, hnnLen, List.take_left' (encGraph_length G₀)]
    have hg1 : dropUnary (btUnaryMul (List.replicate n true) (List.replicate n true))
        (encGraph G₀ ++ encGraph G₁) = encGraph G₁ := by
      rw [dropUnary_eq, hnnLen, List.drop_left' (encGraph_length G₀)]
    have hTlen : (encOptGrid w.1.entry).length = tabN := encOptGrid_length w.1.entry
    have hPslen : (encOptGrid (fun i j => w.2.1 (i, j))).length = tabN := encOptGrid_length _
    have hSlen : (encPerm w.2.2).length = n * n := encPerm_length w.2.2
    have hassoc : encAK06Witness w ++ pad =
        encOptGrid w.1.entry ++ (encOptGrid (fun i j => w.2.1 (i, j)) ++ (encPerm w.2.2 ++ pad)) := by
      simp [encAK06Witness, List.append_assoc]
    rw [hg0, hg1, hassoc, takeUnary_eq, dropUnary_eq, takeUnary_eq, dropUnary_eq,
      takeUnary_eq, dropUnary_eq, htabLen, hnnLen,
      List.take_left' hTlen, List.drop_left' hTlen,
      List.take_left' hPslen, List.drop_left' hPslen,
      List.take_left' hSlen, List.drop_left' hSlen]
    have hvalid_parts :
        lenEqW (encOptGrid w.1.entry)
          (btUnaryMul (btUnaryMul (List.replicate n true) (List.replicate n true))
            (true :: btUnaryMul (List.replicate n true) (List.replicate n true))) = true ∧
        lenEqW (encOptGrid (fun i j => w.2.1 (i, j)))
          (btUnaryMul (btUnaryMul (List.replicate n true) (List.replicate n true))
            (true :: btUnaryMul (List.replicate n true) (List.replicate n true))) = true ∧
        lenEqW (encPerm w.2.2) (btUnaryMul (List.replicate n true) (List.replicate n true)) = true ∧
        isValidOptGridW (List.replicate n true) (encOptGrid w.1.entry) = true ∧
        isValidOptGridW (List.replicate n true) (encOptGrid (fun i j => w.2.1 (i, j))) = true ∧
        isValidPermW (List.replicate n true) (encPerm w.2.2) = true :=
      ⟨by rw [lenEqW_eq, hTlen, htabLen]; simp,
       by rw [lenEqW_eq, hPslen, htabLen]; simp,
       by rw [lenEqW_eq, hSlen, hnnLen]; simp,
       (isValidOptGridW_iff n _).mpr ⟨w.1.entry, rfl⟩,
       (isValidOptGridW_iff n _).mpr ⟨fun i j => w.2.1 (i, j), rfl⟩,
       (isValidPermW_iff n _).mpr ⟨w.2.2, rfl⟩⟩
    have hnil : ([] : Word) = List.replicate 0 true := rfl
    rw [hvalid_parts.1, hvalid_parts.2.1, hvalid_parts.2.2.1, hpad,
      hvalid_parts.2.2.2.1, hvalid_parts.2.2.2.2.1, hvalid_parts.2.2.2.2.2,
      isCanonicalSGSTableW_enc, isIsoW_enc, hnil, isCosetMinW_enc, cFullLeafSignW_enc]
    simp only [Bool.true_and, ak06LeafSign, isIsoMin, Bool.and_assoc]
    by_cases hc : (isCanonicalSGSTable w.1 G₀ && (isIso G₀ G₁ w.2.2 && isCosetMin w.1 0 w.2.2)) = true <;>
      simp [hc, encUnitSign]
  have hcard_target : ∀ (target : Word) (zTarget : ℤ),
      (target = [true, true] ∧ zTarget = 1 ∨ target = [false, true] ∧ zTarget = -1) →
      ((Finset.univ : Finset (Fin L → Bool)).filter
        (fun wBits => (ak06WordSign x (List.ofFn wBits) == target) = true)).card =
      ((Finset.univ : Finset (AK06Witness n)).filter
        (fun w => decide (ak06LeafSign G₀ G₁ w = zTarget) = true)).card := by
    intro target zTarget htz
    have hne0 : target ≠ [false, false] := by rcases htz with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    have henc_iff : ∀ z : ℤ, IsUnitSign z → ((encUnitSign z == target) = true ↔ z = zTarget) := by
      intro z hz
      rcases htz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hz with rfl | rfl | rfl <;> decide
    let hpack : AK06Witness n → (Fin L → Bool) := fun w i => (encAK06Witness w).getD i.val false
    have hpack_list : ∀ w : AK06Witness n,
        List.ofFn (hpack w) = encAK06Witness w ++ List.replicate (L - rawN) false := by
      intro w
      have hlenW : (encAK06Witness w).length = rawN := by simp [encAK06Witness, rawN, tabN]; ring
      apply List.ext_getElem
      · simp [hlenW]; omega
      · intro i hi₁ hi₂
        simp only [List.getElem_ofFn, hpack, List.getElem_append]
        by_cases hlt : i < (encAK06Witness w).length <;> simp [hlt]
    refine (Finset.card_bij (fun w _ => hpack w) ?_ ?_ ?_).symm
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hw ⊢
      rw [hpack_list w, hsign_of_enc w _ (by simp [allFalse_eq_true_iff])]
      exact (henc_iff _ (isUnitSign_ak06LeafSign G₀ G₁ w)).mpr hw
    · intro w₁ _ w₂ _ heq
      have hlist := congrArg List.ofFn heq
      rw [hpack_list w₁, hpack_list w₂] at hlist
      have hrawEq : encAK06Witness w₁ = encAK06Witness w₂ := List.append_cancel_right hlist
      have hlenT1 : (encOptGrid w₁.1.entry).length = tabN := encOptGrid_length _
      have hlenT2 : (encOptGrid w₂.1.entry).length = tabN := encOptGrid_length _
      have hlenP1 : (encOptGrid (fun i j => w₁.2.1 (i, j))).length = tabN := encOptGrid_length _
      have hlenP2 : (encOptGrid (fun i j => w₂.2.1 (i, j))).length = tabN := encOptGrid_length _
      have hT : encOptGrid w₁.1.entry = encOptGrid w₂.1.entry := by
        simpa [encAK06Witness, List.append_assoc, List.take_left' hlenT1, List.take_left' hlenT2] using
          congrArg (List.take tabN) hrawEq
      have hrest : encOptGrid (fun i j => w₁.2.1 (i, j)) ++ encPerm w₁.2.2 =
          encOptGrid (fun i j => w₂.2.1 (i, j)) ++ encPerm w₂.2.2 := by
        simpa [encAK06Witness, List.append_assoc, List.drop_left' hlenT1, List.drop_left' hlenT2] using
          congrArg (List.drop tabN) hrawEq
      have hP : encOptGrid (fun i j => w₁.2.1 (i, j)) = encOptGrid (fun i j => w₂.2.1 (i, j)) := by
        simpa [List.take_left' hlenP1, List.take_left' hlenP2] using congrArg (List.take tabN) hrest
      have hS : encPerm w₁.2.2 = encPerm w₂.2.2 := by
        simpa [List.drop_left' hlenP1, List.drop_left' hlenP2] using congrArg (List.drop tabN) hrest
      rcases w₁ with ⟨T₁, ψ₁, σ₁⟩; rcases w₂ with ⟨T₂, ψ₂, σ₂⟩
      refine Prod.ext ?_ (Prod.ext ?_ (encPerm_injective hS))
      · apply SGSTable.ext; intro i j
        have h1 := getCellW_encOptGrid T₁.entry i j; rw [hT] at h1
        exact encOptPerm_injective (h1.symm.trans (getCellW_encOptGrid T₂.entry i j))
      · funext ⟨i, j⟩
        have h1 := getCellW_encOptGrid (fun a b => ψ₁ (a, b)) i j; rw [hP] at h1
        exact encOptPerm_injective (h1.symm.trans (getCellW_encOptGrid (fun a b => ψ₂ (a, b)) i j))
    · intro wBits hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hne_zero : ak06WordSign x (List.ofFn wBits) ≠ [false, false] := fun h0 => by
        rw [h0, beq_iff_eq] at hw; exact hne0 hw.symm
      unfold ak06WordSign at hne_zero
      simp only [hval, ↓reduceIte, hfst] at hne_zero
      split_ifs at hne_zero with hcond
      · simp only [Bool.and_eq_true] at hcond
        obtain ⟨MT, hMT⟩ := (isValidOptGridW_iff n _).mp hcond.1.1.1.1.1.2
        obtain ⟨MP, hMP⟩ := (isValidOptGridW_iff n _).mp hcond.1.1.1.1.2
        obtain ⟨σ, hσ⟩ := (isValidPermW_iff n _).mp hcond.1.1.1.2
        have hpadF := hcond.1.1.1.1.1.1.2
        let w : AK06Witness n := ⟨⟨MT⟩, fun p => MP p.1 p.2, σ⟩
        have hdecomp : List.ofFn wBits = encAK06Witness w ++ (List.ofFn wBits).drop rawN := by
          have hT' : (List.ofFn wBits).take tabN = encOptGrid MT := by
            simpa [takeUnary_eq, htabLen] using hMT
          have hP' : ((List.ofFn wBits).drop tabN).take tabN = encOptGrid MP := by
            simpa [takeUnary_eq, dropUnary_eq, htabLen] using hMP
          have hS' : (((List.ofFn wBits).drop tabN).drop tabN).take (n * n) = encPerm σ := by
            simpa [takeUnary_eq, dropUnary_eq, htabLen, hnnLen] using hσ
          have hd' : (((List.ofFn wBits).drop tabN).drop tabN).drop (n * n) =
              (List.ofFn wBits).drop rawN := by simp [List.drop_drop, rawN, Nat.add_assoc]
          calc List.ofFn wBits
              = (List.ofFn wBits).take tabN ++ (List.ofFn wBits).drop tabN :=
                (List.take_append_drop _ _).symm
            _ = encOptGrid MT ++ (((List.ofFn wBits).drop tabN).take tabN ++
                  ((List.ofFn wBits).drop tabN).drop tabN) := by
                rw [hT', List.take_append_drop]
            _ = encOptGrid MT ++ (encOptGrid MP ++
                  ((((List.ofFn wBits).drop tabN).drop tabN).take (n * n) ++
                   (((List.ofFn wBits).drop tabN).drop tabN).drop (n * n))) := by
                rw [hP', List.take_append_drop]
            _ = encAK06Witness w ++ (List.ofFn wBits).drop rawN := by
                rw [hS', hd']; simp [encAK06Witness, w, List.append_assoc]
        have hpad_eq : (List.ofFn wBits).drop rawN = List.replicate (L - rawN) false := by
          have hallF : allFalse ((List.ofFn wBits).drop rawN) = true := by
            simpa [dropUnary_eq, htabLen, hnnLen, List.drop_drop, rawN, Nat.add_assoc] using hpadF
          exact List.eq_replicate_iff.mpr ⟨by simp, (allFalse_eq_true_iff _).mp hallF⟩
        have hpack_eq : hpack w = wBits := by
          have hlist : List.ofFn (hpack w) = List.ofFn wBits := by rw [hpack_list w, hdecomp, hpad_eq]
          exact funext fun i => by simpa using congrArg (fun l => l[i.val]?) hlist
        refine ⟨w, ?_, hpack_eq⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        rw [← hpack_eq, hpack_list w, hsign_of_enc w _ (by simp [allFalse_eq_true_iff])] at hw
        exact (henc_iff _ (isUnitSign_ak06LeafSign G₀ G₁ w)).mp hw
      · exact False.elim (hne_zero rfl)
  have hacc_card :
      ((Finset.univ : Finset (Fin L → Bool)).filter
        (fun wBits => ak06ClockedMachine.acc x (List.ofFn wBits) = true)).card =
      ((Finset.univ : Finset (AK06Witness n)).filter (fun w => ak06Acc G₀ G₁ w = true)).card := by
    have hrw : ∀ wBits : Fin L → Bool, ak06ClockedMachine.acc x (List.ofFn wBits) =
        (ak06WordSign x (List.ofFn wBits) == [true, true]) := fun wBits => by
      unfold ak06ClockedMachine; rw [ClockedGapPMachine.ofCore_acc]; rfl
    simp_rw [hrw]; exact hcard_target [true, true] 1 (Or.inl ⟨rfl, rfl⟩)
  have hrej_card :
      ((Finset.univ : Finset (Fin L → Bool)).filter
        (fun wBits => ak06ClockedMachine.rej x (List.ofFn wBits) = true)).card =
      ((Finset.univ : Finset (AK06Witness n)).filter (fun w => ak06Rej G₀ G₁ w = true)).card := by
    have hrw : ∀ wBits : Fin L → Bool, ak06ClockedMachine.rej x (List.ofFn wBits) =
        (ak06WordSign x (List.ofFn wBits) == [false, true]) := fun wBits => by
      unfold ak06ClockedMachine; rw [ClockedGapPMachine.ofCore_rej]; rfl
    simp_rw [hrw]; exact hcard_target [false, true] (-1) (Or.inr ⟨rfl, rfl⟩)
  have hF : ak06ClockedMachine.gap x = F_SPP G₀ G₁ := by
    unfold ClockedGapPMachine.gap
    change (((Finset.univ : Finset (Fin L → Bool)).filter
        (fun wBits => ak06ClockedMachine.acc x (List.ofFn wBits) = true)).card : ℤ) -
      (((Finset.univ : Finset (Fin L → Bool)).filter
        (fun wBits => ak06ClockedMachine.rej x (List.ofFn wBits) = true)).card : ℤ) = _
    rw [hacc_card, hrej_card]; exact ak06_acc_sub_rej_eq_F_SPP G₀ G₁
  exact ⟨hF, hF.trans (F_SPP_exec_eq_F_SPP G₀ G₁).symm⟩

/-- On any malformed word `x` (`isValidGraphPairW x = false`), `ak06ClockedMachine.gap x = 0`. -/
theorem ak06ClockedMachine_gap_invalid {x : Word} (hinv : isValidGraphPairW x = false) :
    ak06ClockedMachine.gap x = 0 := by
  have hacc : ∀ w, ak06ClockedMachine.acc x w = false := fun w => by
    unfold ak06ClockedMachine; rw [ClockedGapPMachine.ofCore_acc]; simp [ak06WordAcc, ak06WordSign, hinv]
  have hrej : ∀ w, ak06ClockedMachine.rej x w = false := fun w => by
    unfold ak06ClockedMachine; rw [ClockedGapPMachine.ofCore_rej]; simp [ak06WordRej, ak06WordSign, hinv]
  unfold ClockedGapPMachine.gap; simp [hacc, hrej]

/-- **Re-Anchored Flagship Theorem 1 (`clocked_ak06_gi_in_spp` — Arvind–Kurur 2006):**
Graph Isomorphism (`GraphIsomorphismWord`) belongs to the strictly `Type 0`, physical
`BinaryMachine`-clocked class `InClockedSPP`, witnessed by `ak06ClockedMachine` whose gap equals
`F_SPP` and `F_SPP_exec` on every encoded graph pair. -/
theorem clocked_ak06_gi_in_spp : InClockedSPP GraphIsomorphismWord := by
  refine ⟨ak06ClockedMachine, fun x => ?_⟩
  unfold GraphIsomorphismWord
  cases hdec : decodeGraphPair x with
  | none =>
    have hinv : isValidGraphPairW x = false := by
      unfold decodeGraphPair at hdec
      cases hv : isValidGraphPairW x with
      | false => rfl
      | true => simp [hv] at hdec
    simp [ak06ClockedMachine_gap_invalid hinv]
  | some p =>
    rcases p with ⟨n, G₀, G₁⟩
    have hx := eq_encGraphPair_of_decodeGraphPair hdec
    rw [hx, (ak06ClockedMachine_gap_encGraphPair G₀ G₁).1, ak06_F_SPP_exact_zero_one]
    by_cases hiso : Isomorphic G₀ G₁ <;> simp [hiso]

/-- **Re-Anchored Flagship Theorem 2 (`clocked_ak06_gi_in_parityP_and_all_modkP`):**
Both `GraphIsomorphismWord` (`GI`) and its complement (`co-GI`) belong to clocked `SPP`, `⊕P`,
`Mod_k P` for every integer `k ≥ 2` (prime or composite), `LWPP`, `C=P`, and `PP`. -/
theorem clocked_ak06_gi_in_parityP_and_all_modkP :
    InClockedSPP GraphIsomorphismWord ∧
    InClockedSPP (fun x => !GraphIsomorphismWord x) ∧
    InClockedParityP GraphIsomorphismWord ∧
    InClockedParityP (fun x => !GraphIsomorphismWord x) ∧
    (∀ k : ℕ, 2 ≤ k →
      InClockedModkP k GraphIsomorphismWord ∧
      InClockedModkP k (fun x => !GraphIsomorphismWord x)) ∧
    InClockedLWPP GraphIsomorphismWord ∧
    InClockedCEqP GraphIsomorphismWord ∧
    InClockedCEqP (fun x => !GraphIsomorphismWord x) ∧
    InClockedPP GraphIsomorphismWord ∧
    InClockedPP (fun x => !GraphIsomorphismWord x) := by
  have hgi := clocked_ak06_gi_in_spp
  have hcogi := clocked_spp_closed_under_complement hgi
  exact ⟨hgi, hcogi, clocked_spp_subset_parityP hgi, clocked_spp_subset_parityP hcogi,
    fun k hk => ⟨clocked_spp_subset_modkP hgi hk, clocked_spp_subset_modkP hcogi hk⟩,
    clocked_spp_subset_lwpp hgi, clocked_spp_subset_cEqP hgi, clocked_spp_subset_cEqP hcogi,
    clocked_spp_subset_pp hgi, clocked_spp_subset_pp hcogi⟩

end ClockedAK06GraphIsomorphism

end PNP.ClockedAK06GapPAndSPPLownessRepair
