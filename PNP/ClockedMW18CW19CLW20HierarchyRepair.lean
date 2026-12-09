/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Equiv.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.AlmostEverywhereAC0THRLowerBoundCore
import PNP.ChenWilliams19PCPPTighteningAndSumApproxCore
import PNP.ClockedClassRefutationAndKernelCore
import PNP.ClockedNTimeHierarchyCore
import PNP.HeytingFPBinaryBridge
import PNP.MW18EasyWitnessForNPAndNQPCore
import PNP.MW18NQPNotInACC0AndCircuitSATCore
import PNP.MW18SharpnessHierarchyAndWitnessTheorem
import PNP.OgiwaraWatanabePeqNPTheorem
import PNP.PolyTimeTransducerBridge
import PNP.SublinearWitnessRefuterCore
import PNP.WilliamsBinaryInstantiationHierarchy

/-!
# Clocked Nondeterministic Hierarchy and Re-Anchored `MW18` / `CW19` / `CLW20` Lower Bounds

This module repairs the unclocked `NDVerifier`, `NTimeHierarchyGap`, `ENPWitness`, and
`PNPMxWitness` carriers across Murray–Williams (`STOC 2018`, `10.1145/3188745.3188910`;
`SICOMP 2020`, `10.1137/18m1195887`), Chen–Williams (`CCC 2019`,
`10.4230/LIPIcs.CCC.2019.19`), and Chen–Lyu–Williams (`FOCS 2020`,
`10.1109/focs46700.2020.00009`) with zero tracked edits:

1. **Unconditional Clocked `NTIME` Hierarchy & Physical `afsLang` Upgrade (`Section 1`):**
   - Re-exports `clocked_ntime_hierarchy_gap_inhabited`,
     `clocked_ntime_hierarchy_gap_exp_inhabited`, `clocked_ntime_hierarchy_gap_poly_to_quasipoly`,
     and `clocked_ntime_hierarchy_gap_const_to_quasipoly` from `PNP.ClockedNTimeHierarchyCore`.
   - Compiles `SublinearWitnessRefuterCore.afsLang` into physical `BinaryMachine.evalCode` via a
     two-pass bottom-up `CorePolyTimeFn` decoder for `BinaryMachine.decodeProgram` combined with
     `HeytingFPBinaryBridge.core_evalBMCodeBounded` and `sbBoundedReadInput`, establishing
     `afsLang_exp_inClockedNTIME`, `afsLang_exp_inClockedNEXP`, `afsLang_poly_inClockedNP`, and
     `clocked_clw20_thm1_12_ae_sublinear_ntime_hierarchy`.
2. **Re-Anchored Murray–Williams (`2018`/`2020`) Lower Bounds (`Section 2`):**
   - Formulates `ClockedMW18BootstrapSpec` and `ClockedMW18AlgorithmicLBSystem` over
     `ClockedNDVerifier`, `InClockedNTIME`, `InClockedNQP`, `ClockedHasEasyWitnesses`, and the
     inhabited `ClockedNTimeHierarchyGap`.
   - Proves `clocked_mw18_easy_witness_lemma_general`, `clocked_mw18_easy_witness_lemma_np`,
     `clocked_mw18_easy_witness_lemma_nqp`, `clocked_mw18_nontrivial_capp_plus_ewl_implies_nqp_lb`,
     `clocked_mw18_nqp_not_in_acc0_from_poly_method`,
     `clocked_mw18_nqp_not_in_acc0_thr_from_poly_method`, and the **unconditional** strict chain
     `clocked_strict_quasipoly_hierarchy_chain`.
3. **Re-Anchored Chen–Williams (`2019`) `2`-Query `PCPP` & Sum-Approximation Lower Bounds
   (`Section 3`):**
   - Formulates `ClockedCW19PCPPLBSystem` and `ClockedCW19SumApproxLBSystem` over
     `ClockedNTimeHierarchyGap` and re-proves `clocked_cw19_two_query_pcpp_to_lower_bound`,
     `clocked_cw19_ntime_not_in_sum_acc0_thr`, and
     `clocked_cw19_depth2_threshold_relu_inapproximability`.
4. **Re-Anchored Chen–Lyu–Williams (`2020`) Almost-Everywhere Lower Bounds (`Section 4`):**
   - Formulates `ClockedCLW20GapUnsatBridge`, `ClockedCLW20AvgCaseCAPPSystem`, and
     `ClockedCLW20RigidMatrixPNPSystem` over `ClockedENPWitness` (`InClockedENP`) and
     `ClockedPNPMxWitness` (`InClockedPNP`), re-proving `clocked_clw20_thm1_1..thm1_9`.
-/
set_option autoImplicit false
namespace PNP.ClockedMW18CW19CLW20HierarchyRepair
open PNP.BinaryMachine
open PNP.BinaryBlock
open PNP.BinarySubroutineComposition
open PNP.ClockedSearch
open PNP.OracleCircuit
open PNP.WilliamsBinaryInstantiation
open PNP.WilliamsACC0Bridge
open PNP.WilliamsPolynomialMethod
open PNP.HardnessVsRandomnessNW
open PNP.HeytingRefutationLattice (pairWord unpairWord fstWord sndWord isPairWord
  pairWord_length fstWord_pairWord sndWord_pairWord isPairWord_pairWord
  fstWord_length_le sndWord_length_le encodeWordList)
open PNP.HeytingFPBinaryBridge
open PNP.YapThirdLevelCollapseCore (core_headD_false core_isPairWord)
open PNP.OgiwaraWatanabePeqNPTheorem (decodeWordList
  decodeWordList_nil decodeWordList_pairWord decodeWordList_encodeWordList
  length_decodeWordList_le encodeWordList_decodeWordList_length_le
  core_foldWordList core_foldWordList_add core_loopN_bounded
  revWordListW core_revWordListW mapWordListW mapWordListW_encodeWordList core_mapWordListW
  countWordListW countWordListW_eq core_countWordListW)
open PNP.MW18EasyWitnessForNPAndNQPCore (log2Shift polyBound quasipolyBound expBound
  HasWitnessCircuitOfSize InCircuitSize polyBound_le_quasipolyBound_eventually
  quasipolyBound_le_expBound_eventually quasipolyBound_mono_exp)
open PNP.MW18NQPNotInACC0AndCircuitSATCore (CircuitClass b2CircuitClass NonTrivialCAPP
  BeatsBruteForceQuasipoly PolyMethodSymPlusCAPP polyMethodSymPlus_to_nontrivialCAPP
  symPlusSatTime_beats_quasipoly acc0CircuitClass acc0ThrCircuitClass
  InACC0Quasipoly InACC0ThrQuasipoly acc0CircuitClass_inClass_iff acc0ThrCircuitClass_inClass_iff)
open PNP.Williams14SymmetricRankCoppersmithEval (CoppersmithRectMMModel
  SymmetricRankCoppersmithCAPP symSymCAPP_to_nontrivialCAPP)
open PNP.ChenWilliams19PCPPTighteningAndSumApproxCore (TwoQueryGate twoQueryClass
  ApproxBySum LinearCombCircuit Depth2ReLUNet thrCircuitClass thrSumToReLUNet
  approxBySum_thr_subset_acc0Thr boolToRat)
open PNP.SublinearWitnessRefuterCore (GuessMachine IsClockDominated InIONTIMEGUESS
  afsLang afsVerifier afsVerifier_decides afsRefuter afsRefuter_sound_onesided
  afsLang_disagrees_at_length wordToNat natToWord wordToNat_cons wordToNat_append
  wordToNat_lt_two_pow natToWord_length wordToNat_natToWord)
open PNP.ApproxLinearSumXORLemmaCore (TypicalCircuitClass LinearSumCircuit
  probWordRat avgWordRat avgWordRat_congr epsK etaStep rCLW fXor l1Dist
  clw20_thm1_14_approx_lin_sum_xor_lemma avg_prod_capp_error_bound)
open PNP.AlmostEverywhereAC0THRLowerBoundCore (EscapesAE XorInapproxAE
  acc0Thr_polyMethod_capp_probWordRat avgCase_inapprox_acc0_of_acc0_thr
  IsRigidMatrix matrix_rank_le_factor_uv rigid_matrix_exists_of_budget
  f2PolyCircuitClass prob_f2_deg_averaging probWordRat_lt_implies_isAvgCaseHardB2)
open PNP.ClockedClassRefutationAndKernelCore
/-- Binary word alias shared across the repaired hierarchy and lower-bound modules. -/
abbrev Word := PNP.OracleCircuit.Word

/-! ## Section 1: Unconditional Clocked `NTIME` Hierarchy & Physical `afsLang` Upgrade -/

section ClockedHierarchyAndAFS
/-- **Unconditional Quasipolynomial `ClockedNTimeHierarchyGap` Inhabitation
(`clocked_ntime_hierarchy_gap_inhabited`):**
For every `k ≥ 1`, `ClockedNTimeHierarchyGap (quasipolyBound k) (quasipolyBound (k + 1))` is
unconditionally inhabited over concrete physical `BinaryMachine.evalCode`. -/
theorem clocked_ntime_hierarchy_gap_inhabited {k : Nat} (hk : 1 ≤ k) :
    Nonempty (ClockedNTimeHierarchyGap (quasipolyBound k) (quasipolyBound (k + 1))) :=
  PNP.ClockedNTimeHierarchyCore.clocked_ntime_hierarchy_gap_inhabited hk
/-- **Unconditional Exponential-Scale `ClockedNTimeHierarchyGap` Inhabitation
(`clocked_ntime_hierarchy_gap_exp_inhabited`):**
For every `tSmall` eventually `≤ 2 ^ (n / 3)`, both
`ClockedNTimeHierarchyGap tSmall (fun n => 2 ^ (2 * n + 1))` and
`ClockedNTimeHierarchyGap tSmall (expBound 2)` are unconditionally inhabited. -/
theorem clocked_ntime_hierarchy_gap_exp_inhabited {tSmall : Nat → Nat}
    (ht : ∃ n₀ : Nat, ∀ n ≥ n₀, tSmall n ≤ 2 ^ (n / 3)) :
    Nonempty (ClockedNTimeHierarchyGap tSmall (fun n => 2 ^ (2 * n + 1))) ∧
    Nonempty (ClockedNTimeHierarchyGap tSmall (expBound 2)) :=
  PNP.ClockedNTimeHierarchyCore.clocked_ntime_hierarchy_gap_exp_inhabited ht
/-- **Unconditional Polynomial-to-Quasipolynomial `ClockedNTimeHierarchyGap` Inhabitation:**
For every polynomial `polyBound c d`, `ClockedNTimeHierarchyGap (polyBound c d) (quasipolyBound 3)`
is unconditionally inhabited. -/
theorem clocked_ntime_hierarchy_gap_poly_to_quasipoly (c d : Nat) :
    Nonempty (ClockedNTimeHierarchyGap (polyBound c d) (quasipolyBound 3)) :=
  PNP.ClockedNTimeHierarchyCore.clocked_ntime_hierarchy_gap_poly_to_quasipoly c d
/-- **Unconditional Constant-to-Quasipolynomial `ClockedNTimeHierarchyGap` Inhabitation:**
`ClockedNTimeHierarchyGap (quasipolyBound 0) (quasipolyBound 2)` is unconditionally inhabited. -/
theorem clocked_ntime_hierarchy_gap_const_to_quasipoly :
    Nonempty (ClockedNTimeHierarchyGap (quasipolyBound 0) (quasipolyBound 2)) :=
  PNP.ClockedNTimeHierarchyCore.clocked_ntime_hierarchy_gap_const_to_quasipoly

/-! ### Part 1A: `CorePolyTimeFn` Compiler for `decodeProgram` and `afsVerifier` -/
private theorem evalBMCodeBounded_headD_eq_evaluate (p : Program) (arg : Word) {T : Nat} (hT : 1 ≤ T) :
    (evalBMCodeBounded (T - 1) 0 (encBMProg p) arg).headD false =
      (BinaryMachine.evaluate p arg T == some true) := by
  have hbud : (T - 1 + 1) * (arg.length + 1) ^ 0 = T := by
    rw [Nat.pow_zero, Nat.mul_one]; omega
  rw [evalBMCodeBounded_eq, hbud]
  unfold evalTransducer haltWordOutput isHaltConfig BinaryMachine.evaluate haltOutput
  set c := (BinaryMachine.boundedRun p T (BinaryMachine.initial arg)).1
  cases hl : BinaryMachine.lookup p c.1 c.2.2.1 with
  | none => rfl
  | some ins =>
      rcases ins with ⟨q', op⟩
      by_cases hop : op = 0
      · subst hop; simp only [beq_self_eq_true, ↓reduceIte, Option.getD_some, tapeWord]
        cases hh : c.2.2.1 with
        | none => rfl
        | some b => cases b <;> rfl
      · simp [hop, beq_false_of_ne hop]
/-- Truncating each row of a `Program` to its first `3` cells leaves `encBMProg` unchanged. -/
private theorem encBMProg_map_take3 (p : Program) : encBMProg (p.map (List.take 3)) = encBMProg p := by
  unfold encBMProg; rw [List.length_map, List.map_map]
  congr 2
  funext row
  unfold encBMRow; let rt := row.take 3
  have h0 : rt[0]? = row[0]? := by cases row <;> rfl
  have h1 : rt[1]? = row[1]? := by
    rcases row with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl
  have h2 : rt[2]? = row[2]? := by
    rcases row with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> rfl
  change pairWord (encBMCell p.length rt[0]?)
    (pairWord (encBMCell p.length rt[1]?) (encBMCell p.length rt[2]?)) = _
  rw [h0, h1, h2]
/-- Single step along Mathlib's Rosenberg–Strong pairing enumeration (`Nat.pair`). -/
private def nextUnpairNat (ab : Nat × Nat) : Nat × Nat :=
  let a := ab.1; let b := ab.2
  if a + 1 < b then (a + 1, b)
  else if a + 1 = b then (b, 0)
  else if a = b then (0, a + 1)
  else (a, b + 1)
private theorem pair_nextUnpairNat (ab : Nat × Nat) :
    Nat.pair (nextUnpairNat ab).1 (nextUnpairNat ab).2 = Nat.pair ab.1 ab.2 + 1 := by
  rcases ab with ⟨a, b⟩; unfold nextUnpairNat Nat.pair; dsimp only
  by_cases h1 : a + 1 < b
  · have hab : a < b := by omega
    simp only [h1, hab, ↓reduceIte]; ring
  · simp only [h1, ↓reduceIte]
    by_cases h2 : a + 1 = b
    · subst h2; have hab : a < a + 1 := Nat.lt_succ_self a; have hn0 : ¬ (a + 1 < 0) := Nat.not_lt_zero _
      simp only [hab, hn0, ↓reduceIte]; ring
    · simp only [h2, ↓reduceIte]
      have hba : b ≤ a := by omega
      have hnotlt : ¬ (a < b) := Nat.not_lt.mpr hba
      by_cases h3 : a = b
      · subst h3; have h0lt : 0 < a + 1 := Nat.succ_pos a; simp only [↓reduceIte, Nat.lt_irrefl, h0lt]; ring
      · have hblt : b + 1 ≤ a := by omega
        have hnlt2 : ¬ (a < b + 1) := Nat.not_lt.mpr hblt; simp only [h3, hnotlt, hnlt2, ↓reduceIte]; ring
private theorem nat_repeat_succ_inner {α : Type} (f : α → α) :
    ∀ (n : Nat) (x : α), Nat.repeat f (n + 1) x = Nat.repeat f n (f x)
  | 0, _ => rfl
  | n + 1, x => congrArg f (nat_repeat_succ_inner f n x)
private theorem core_not_of {p : Word → Bool} (hp : CorePolyTimeFn (fun u => [p u])) :
    CorePolyTimeFn (fun u => [!p u]) :=
  (core_iteBool hp (core_const [false]) (core_const [true])).of_eq fun u => by cases p u <;> rfl
private theorem core_and_of {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun u => [p u])) (hq : CorePolyTimeFn (fun u => [q u])) :
    CorePolyTimeFn (fun u => [p u && q u]) :=
  (core_iteBool hp hq (core_const [false])).of_eq fun u => by cases p u <;> rfl
private theorem core_or_of {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun u => [p u])) (hq : CorePolyTimeFn (fun u => [q u])) :
    CorePolyTimeFn (fun u => [p u || q u]) :=
  (core_iteBool hp (core_const [true]) hq).of_eq fun u => by cases p u <;> rfl
private theorem core_headBit_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => [(f u).headD false]) :=
  core_headD_false hf
private theorem repeat_nextUnpairNat_eq (v : Nat) : Nat.repeat nextUnpairNat v (0, 0) = Nat.unpair v := by
  suffices hpair : Nat.pair (Nat.repeat nextUnpairNat v (0, 0)).1
      (Nat.repeat nextUnpairNat v (0, 0)).2 = v by
    conv_rhs => rw [← hpair]
    rw [Nat.unpair_pair]
  induction v with
  | zero => rfl
  | succ v ih =>
      change Nat.pair (nextUnpairNat (Nat.repeat nextUnpairNat v (0, 0))).1
        (nextUnpairNat (Nat.repeat nextUnpairNat v (0, 0))).2 = v + 1
      rw [pair_nextUnpairNat, ih]
/-- Unary subtraction `List.replicate (b.length - a.length) true` via `Nat.repeat List.tail`. -/
private def unarySubW (bW aW : Word) : Word := Nat.repeat List.tail aW.length bW
private theorem unarySubW_length (bW aW : Word) : (unarySubW bW aW).length = bW.length - aW.length := by
  unfold unarySubW
  generalize aW.length = m
  induction m with
  | zero => rfl
  | succ m ih =>
      change (Nat.repeat List.tail m bW).tail.length = bW.length - (m + 1); rw [List.length_tail, ih]; omega
private theorem core_unarySubW {fb fa : Word → Word} (hb : CorePolyTimeFn fb) (ha : CorePolyTimeFn fa) :
    CorePolyTimeFn (fun u => unarySubW (fb u) (fa u)) := by
  rcases hb with ⟨wb⟩
  exact @core_loopN_bounded fa fb (fun acc _ => acc.tail)
    ha ⟨wb⟩ (core_tailW_of (core_fst_of core_snd))
    (fun u acc => acc.length ≤ (fb u).length) wb.coeff wb.deg
    (fun _ => le_rfl)
    (fun u acc h => ⟨le_trans h (wb.len_le u), le_trans (by simp) h⟩)
/-- Unary strict-less-than test `aW.length < bW.length`. -/
private def unaryLtW (aW bW : Word) : Bool := !(unarySubW bW aW).isEmpty
private theorem unaryLtW_eq (aW bW : Word) : unaryLtW aW bW = decide (aW.length < bW.length) := by
  unfold unaryLtW; have hl := unarySubW_length bW aW
  cases h : unarySubW bW aW with
  | nil =>
      rw [h, List.length_nil] at hl
      simp [show ¬ (aW.length < bW.length) by omega]
  | cons _ _ =>
      rw [h, List.length_cons] at hl
      simp [show aW.length < bW.length by omega]
private theorem core_unaryLtW {fa fb : Word → Word} (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun u => [unaryLtW (fa u) (fb u)]) :=
  core_not_of (core_isNil_of (core_unarySubW hb ha))
/-- Word-level step of `nextUnpairNat` on unary pairs `pairWord (1^a) (1^b)`. -/
private def nextUnpairW (st : Word) : Word :=
  let aW := fstWord st; let bW := sndWord st
  if unaryLtW (true :: aW) bW then pairWord (true :: aW) bW
  else if (true :: aW) == bW then pairWord bW []
  else if aW == bW then pairWord [] (true :: aW)
  else pairWord aW (true :: bW)
private theorem nextUnpairW_rep (a b : Nat) :
    nextUnpairW (pairWord (List.replicate a true) (List.replicate b true)) =
      pairWord (List.replicate (nextUnpairNat (a, b)).1 true)
        (List.replicate (nextUnpairNat (a, b)).2 true) := by
  have heq_rep : ∀ x y : Nat,
      (List.replicate x true == List.replicate y true) = decide (x = y) := fun x y => by
    by_cases h : x = y
    · subst h; simp
    · simp [h]
  unfold nextUnpairW nextUnpairNat
  simp only [fstWord_pairWord, sndWord_pairWord, unaryLtW_eq, List.length_cons,
    List.length_replicate]
  change (if decide (a + 1 < b) = true then _ else _) = _
  by_cases h1 : a + 1 < b
  · simp [h1, List.replicate_succ]
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [show (true :: List.replicate a true) = List.replicate (a + 1) true from rfl,
      heq_rep (a + 1) b]
    by_cases h2 : a + 1 = b
    · simp [h2]
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte, heq_rep a b]
      by_cases h3 : a = b
      · simp [h3, List.replicate_succ]
      · simp [h3, List.replicate_succ]
/-- Bounded step wrapper `pairWord rem ab ↦ pairWord rem.tail (nextUnpairW ab)`. -/
private def stepUnpairFuelW (st : Word) : Word :=
  let rem := fstWord st; let ab := sndWord st
  if rem.isEmpty then st else pairWord rem.tail (nextUnpairW ab)
/-- Computes `pairWord (1^(v.unpair.1)) (1^(v.unpair.2))` from unary `uV` (`|uV| = v`). -/
private def unaryUnpairW (uV : Word) : Word :=
  sndWord (Nat.repeat stepUnpairFuelW uV.length (pairWord uV (pairWord [] [])))
private theorem repeat_stepUnpairFuelW (k : Nat) : ∀ (rem : Word) (j : Nat), k ≤ rem.length →
      Nat.repeat stepUnpairFuelW k
        (pairWord rem (pairWord (List.replicate (Nat.repeat nextUnpairNat j (0, 0)).1 true)
          (List.replicate (Nat.repeat nextUnpairNat j (0, 0)).2 true))) =
      pairWord (rem.drop k)
        (pairWord (List.replicate (Nat.repeat nextUnpairNat (j + k) (0, 0)).1 true)
          (List.replicate (Nat.repeat nextUnpairNat (j + k) (0, 0)).2 true)) := by
  induction k with
  | zero => intro rem j _; rfl
  | succ k ih =>
      intro rem j hle
      cases rem with
      | nil => simp at hle
      | cons b rs =>
          have hle' : k ≤ rs.length := by simp at hle; omega
          rw [nat_repeat_succ_inner]
          have hst : stepUnpairFuelW
              (pairWord (b :: rs)
                (pairWord (List.replicate (Nat.repeat nextUnpairNat j (0, 0)).1 true)
                  (List.replicate (Nat.repeat nextUnpairNat j (0, 0)).2 true))) =
              pairWord rs
                (pairWord (List.replicate (Nat.repeat nextUnpairNat (j + 1) (0, 0)).1 true)
                  (List.replicate (Nat.repeat nextUnpairNat (j + 1) (0, 0)).2 true)) := by
            simp only [stepUnpairFuelW, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons, nextUnpairW_rep]
            rfl
          rw [hst, ih rs (j + 1) hle']; simp [Nat.add_assoc, Nat.add_comm 1 k]
private theorem unaryUnpairW_spec (uV : Word) : unaryUnpairW uV = pairWord (List.replicate uV.length.unpair.1 true)
        (List.replicate uV.length.unpair.2 true) := by
  unfold unaryUnpairW; have h := repeat_stepUnpairFuelW uV.length uV 0 le_rfl
  change Nat.repeat stepUnpairFuelW uV.length (pairWord uV (pairWord [] [])) = _ at h; rw [h, sndWord_pairWord]
  simp only [Nat.zero_add, repeat_nextUnpairNat_eq]
private theorem core_nextUnpairW : CorePolyTimeFn nextUnpairW := by
  have ha := core_fst; have hb := core_snd; have ha1 := core_consBit_of ha true; have hb1 := core_consBit_of hb true
  exact (core_iteBool (core_unaryLtW ha1 hb) (core_pair ha1 hb)
    (core_iteBool (core_eq ha1 hb) (core_pair hb (core_const []))
      (core_iteBool (core_eq ha hb) (core_pair (core_const []) ha1)
        (core_pair ha hb1)))).of_eq fun _ => rfl
private theorem nextUnpairW_len_sum_le (ab : Word) :
    (fstWord (nextUnpairW ab)).length + (sndWord (nextUnpairW ab)).length ≤
      (fstWord ab).length + (sndWord ab).length + 1 := by
  unfold nextUnpairW; dsimp only
  split_ifs <;> simp [fstWord_pairWord, sndWord_pairWord] <;> omega
private theorem core_unaryUnpairW {fv : Word → Word} (hv : CorePolyTimeFn fv) :
    CorePolyTimeFn (fun u => unaryUnpairW (fv u)) := by
  rcases hv with ⟨wv⟩; have hst := core_fst_of core_snd; have hrem := core_fst_of hst; have hab := core_snd_of hst
  have hstep : CorePolyTimeFn (fun p => stepUnpairFuelW (fstWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hst
      (core_pair (core_tailW_of hrem) (core_comp core_nextUnpairW hab))).of_eq fun _ => rfl
  have hloop := @core_loopN_bounded fv (fun u => pairWord (fv u) (pairWord [] []))
    (fun st _ => stepUnpairFuelW st) ⟨wv⟩
    (core_pair ⟨wv⟩ (core_const (pairWord [] []))) hstep
    (fun u st => ∃ rem ab, st = pairWord rem ab ∧
      rem.length + (fstWord ab).length + (sndWord ab).length ≤ (fv u).length ∧
      ab.length ≤ 2 * (fstWord ab).length + (sndWord ab).length + 1)
    (4 * wv.coeff + 3) wv.deg
    (fun u => ⟨fv u, pairWord [] [], rfl, by simp, by simp [pairWord_length]⟩)
    (fun u st ⟨rem, ab, hst_eq, hsum, hab_len⟩ => by
      subst hst_eq; have hfv_le := wv.len_le u
      have h1 : 1 ≤ (u.length + 1) ^ wv.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hbd : (pairWord rem ab).length ≤ (4 * wv.coeff + 3) * (u.length + 1) ^ wv.deg := by
        rw [pairWord_length]
        have hlin : 2 * rem.length + ab.length + 1 ≤ 4 * (fv u).length + 3 := by
          clear * - hsum hab_len; omega
        calc 2 * rem.length + ab.length + 1
            ≤ 4 * (fv u).length + 3 := hlin
          _ ≤ 4 * (wv.coeff * (u.length + 1) ^ wv.deg) + 3 * (u.length + 1) ^ wv.deg :=
              Nat.add_le_add (Nat.mul_le_mul_left 4 hfv_le) (Nat.le_mul_of_pos_right 3 h1)
          _ = (4 * wv.coeff + 3) * (u.length + 1) ^ wv.deg := by ring
      refine ⟨hbd, ?_⟩
      cases rem with
      | nil => exact ⟨[], ab, by unfold stepUnpairFuelW; simp [fstWord_pairWord], hsum, hab_len⟩
      | cons b rs =>
          have hnxt := nextUnpairW_len_sum_le ab
          have hpair_nxt : (nextUnpairW ab).length =
              2 * (fstWord (nextUnpairW ab)).length + (sndWord (nextUnpairW ab)).length + 1 := by
            unfold nextUnpairW; dsimp only; split_ifs <;>
              simp [pairWord_length, fstWord_pairWord, sndWord_pairWord]
          refine ⟨rs, nextUnpairW ab, ?_, ?_, le_of_eq hpair_nxt⟩
          · unfold stepUnpairFuelW; simp [fstWord_pairWord, sndWord_pairWord]
          · simp only [List.length_cons] at hsum; clear * - hsum hnxt; omega)
  exact (core_snd_of hloop).of_eq fun _ => rfl
/-- Look up the `idxU.length`-th word in `encodeWordList ws` (defaulting to `[]`). -/
private def lookupWordAtW (idxU tableW : Word) : Word := fstWord (Nat.repeat sndWord idxU.length tableW)
private theorem repeat_sndWord_encodeWordList : ∀ (i : Nat) (ws : List Word),
      Nat.repeat sndWord i (encodeWordList ws) = encodeWordList (ws.drop i)
  | 0, ws => rfl
  | i + 1, [] => by
      rw [nat_repeat_succ_inner]
      simpa [encodeWordList, show sndWord [] = [] from rfl] using
        repeat_sndWord_encodeWordList i []
  | i + 1, w :: ws => by
      rw [nat_repeat_succ_inner, encodeWordList, sndWord_pairWord, List.drop_succ_cons]
      exact repeat_sndWord_encodeWordList i ws
private theorem lookupWordAtW_encodeWordList (idxU : Word) (ws : List Word) :
    lookupWordAtW idxU (encodeWordList ws) = ws[idxU.length]?.getD [] := by
  unfold lookupWordAtW; rw [repeat_sndWord_encodeWordList]
  cases h : ws.drop idxU.length with
  | nil =>
      have hge : ws.length ≤ idxU.length := List.drop_eq_nil_iff.mp h
      simp [List.getElem?_eq_none hge, encodeWordList]; rfl
  | cons a rest =>
      have hlt : idxU.length < ws.length := by
        by_contra hn; rw [List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt hn)] at h
        cases h
      have hget : ws[idxU.length]? = some a := by
        have hd := List.drop_eq_getElem_cons hlt; rw [hd] at h
        injection h with ha _
        rw [List.getElem?_eq_getElem hlt, ha]
      simp [hget, encodeWordList]
private theorem core_lookupWordAtW {fi ft : Word → Word} (hi : CorePolyTimeFn fi) (ht : CorePolyTimeFn ft) :
    CorePolyTimeFn (fun u => lookupWordAtW (fi u) (ft u)) := by
  rcases ht with ⟨wt⟩
  have hloop := @core_loopN_bounded fi ft (fun acc _ => sndWord acc)
    hi ⟨wt⟩ (core_snd_of (core_fst_of core_snd))
    (fun u acc => acc.length ≤ (ft u).length) wt.coeff wt.deg
    (fun _ => le_rfl)
    (fun u acc h => ⟨le_trans h (wt.len_le u), le_trans (sndWord_length_le _) h⟩)
  exact (core_fst_of hloop).of_eq fun _ => rfl
/-- Constant-time 3-element prefix truncation on `encodeWordList`-packed lists. -/
private def take3WordListW (z : Word) : Word :=
  if isPairWord z then
    let w0 := fstWord z; let r1 := sndWord z
    if isPairWord r1 then
      let w1 := fstWord r1; let r2 := sndWord r1
      if isPairWord r2 then
        pairWord w0 (pairWord w1 (pairWord (fstWord r2) []))
      else
        pairWord w0 (pairWord w1 [])
    else
      pairWord w0 []
  else []
private theorem take3WordListW_encodeWordList (ws : List Word) :
    take3WordListW (encodeWordList ws) = encodeWordList (ws.take 3) := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, rest⟩⟩⟩ <;>
    simp [take3WordListW, encodeWordList, isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord,
      show isPairWord [] = false from rfl]
private theorem core_take3WordListW {fz : Word → Word} (hz : CorePolyTimeFn fz) :
    CorePolyTimeFn (fun u => take3WordListW (fz u)) := by
  have hw0 := core_fst_of hz; have hr1 := core_snd_of hz; have hw1 := core_fst_of hr1; have hr2 := core_snd_of hr1
  have hw2 := core_fst_of hr2; have hnil := core_const ([] : Word)
  exact (core_iteBool (core_isPairWord hz)
    (core_iteBool (core_isPairWord hr1)
      (core_iteBool (core_isPairWord hr2)
        (core_pair hw0 (core_pair hw1 (core_pair hw2 hnil)))
        (core_pair hw0 (core_pair hw1 hnil)))
      (core_pair hw0 hnil))
    hnil).of_eq fun _ => rfl
/-- Encodes a single `BinaryMachine.Instruction = Nat × Nat` in unary pair format. -/
private def encInstW (ins : BinaryMachine.Instruction) : Word :=
  pairWord (List.replicate ins.1 true) (List.replicate ins.2 true)
/-- Encodes a truncated row (`List BinaryMachine.Instruction`) as an `encodeWordList` of `encInstW`. -/
private def encRowInsts (row : List BinaryMachine.Instruction) : Word := encodeWordList (row.map encInstW)
/-- Encodes `Option α` as `[]` for `none` and `true :: f a` for `some a`. -/
private def encOptW {α : Type} (f : α → Word) : Option α → Word
  | none => []
  | some a => true :: f a
/-- Pass-1 table entry for code `v`: `decode (α := List BinaryMachine.Instruction) v` truncated to `3` cells. -/
private def pass1Entry (v : Nat) : Word :=
  encOptW (fun row => encRowInsts (row.take 3))
    (Encodable.decode (α := List BinaryMachine.Instruction) v)
/-- Pass-2 table entry for code `v`: `decode (α := Program) v` with rows truncated to `3` cells. -/
private def pass2Entry (v : Nat) : Word :=
  encOptW (fun p => encodeWordList (p.map (fun row => encRowInsts (row.take 3))))
    (Encodable.decode (α := Program) v)
private theorem decode_instruction_eq (n : Nat) :
    Encodable.decode (α := BinaryMachine.Instruction) n = some (Nat.unpair n) := by
  simp [BinaryMachine.Instruction]
/-- Reverse-index lookup helper: in `[f m, f (m - 1), ..., f 0]`, index `m - i` (`i ≤ m`) is `f i`. -/
private theorem getElem_reverse_range_map {α : Type} (f : Nat → α) (m i : Nat) (hi : i ≤ m) :
    GetElem?.getElem? ((List.range (m + 1)).reverse.map f) (m - i) = some (f i) := by
  have hlt : m - i < ((List.range (m + 1)).reverse.map f).length := by simp
  rw [List.getElem?_eq_getElem hlt, List.getElem_map, List.getElem_reverse]
  simp only [List.length_range, List.getElem_range]
  congr 2
  omega
/-- Pass-1 step updating `(pairWord rem (pairWord uM revTab1))` from `m` to `m + 1`. -/
private def pass1StepW (st : Word) : Word :=
  let rem := fstWord st; let body := sndWord st
  if rem.isEmpty then st
  else
    let uM := fstWord body; let revTab1 := sndWord body; let ab := unaryUnpairW uM; let i1 := fstWord ab
    let i2 := sndWord ab; let insW := unaryUnpairW i1; let prevOpt := lookupWordAtW (unarySubW uM i2) revTab1
    let newOpt :=
      if prevOpt.isEmpty then []
      else true :: take3WordListW (pairWord insW prevOpt.tail)
    pairWord rem.tail (pairWord (true :: uM) (pairWord newOpt revTab1))
/-- Builds the Pass-1 reverse table `[pass1Entry k, ..., pass1Entry 0]` from unary `uK = 1^k`. -/
private def buildPass1TableW (uK : Word) : Word :=
  sndWord (sndWord (Nat.repeat pass1StepW uK.length
    (pairWord uK (pairWord [] (encodeWordList [[true]])))))
private theorem pass1Entry_succ (m : Nat) : pass1Entry (m + 1) = let prevOpt := pass1Entry m.unpair.2
      if prevOpt.isEmpty then []
      else true :: take3WordListW (pairWord (encInstW m.unpair.1.unpair) prevOpt.tail) := by
  dsimp only [pass1Entry]; rw [Encodable.decode_list_succ, decode_instruction_eq]
  cases h2 : Encodable.decode (α := List BinaryMachine.Instruction) m.unpair.2 with
  | none => rfl
  | some row =>
      change encOptW (fun r => encRowInsts (r.take 3)) (some (m.unpair.1.unpair :: row)) = _
      simp only [encOptW, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
        encRowInsts]
      have hpair : pairWord (encInstW m.unpair.1.unpair)
          (encodeWordList ((row.take 3).map encInstW)) =
          encodeWordList ((m.unpair.1.unpair :: row.take 3).map encInstW) := rfl
      rw [hpair, take3WordListW_encodeWordList, ← List.map_take]
      have htake3 : (m.unpair.1.unpair :: row.take 3).take 3 =
          (m.unpair.1.unpair :: row).take 3 := by
        rcases row with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl
      rw [htake3]
private theorem repeat_pass1StepW_spec (s : Nat) : ∀ (rem : Word) (m : Nat), s ≤ rem.length →
      Nat.repeat pass1StepW s
        (pairWord rem (pairWord (List.replicate m true)
          (encodeWordList ((List.range (m + 1)).reverse.map pass1Entry)))) =
      pairWord (rem.drop s) (pairWord (List.replicate (m + s) true)
        (encodeWordList ((List.range (m + s + 1)).reverse.map pass1Entry))) := by
  induction s with
  | zero => intro rem m _; rfl
  | succ s ih =>
      intro rem m hle
      cases rem with
      | nil => simp at hle
      | cons b rs =>
          have hle' : s ≤ rs.length := by simp at hle; omega
          rw [nat_repeat_succ_inner]
          have hstep : pass1StepW
              (pairWord (b :: rs) (pairWord (List.replicate m true)
                (encodeWordList ((List.range (m + 1)).reverse.map pass1Entry)))) =
              pairWord rs (pairWord (List.replicate (m + 1) true)
                (encodeWordList ((List.range (m + 2)).reverse.map pass1Entry))) := by
            unfold pass1StepW
            simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
              ↓reduceIte, List.tail_cons, unaryUnpairW_spec, List.length_replicate]
            have hi2_le : m.unpair.2 ≤ m := Nat.unpair_right_le m
            have hsub : (unarySubW (List.replicate m true)
                (List.replicate m.unpair.2 true)).length = m - m.unpair.2 := by
              rw [unarySubW_length, List.length_replicate, List.length_replicate]
            rw [lookupWordAtW_encodeWordList, hsub,
              getElem_reverse_range_map pass1Entry m m.unpair.2 hi2_le, Option.getD_some]
            have hins : pairWord (List.replicate m.unpair.1.unpair.1 true)
                (List.replicate m.unpair.1.unpair.2 true) = encInstW m.unpair.1.unpair := rfl
            rw [hins, ← pass1Entry_succ m]
            have hrng : (List.range (m + 2)).reverse.map pass1Entry =
                pass1Entry (m + 1) :: (List.range (m + 1)).reverse.map pass1Entry := by
              rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
                List.map_cons]
            rw [hrng, List.replicate_succ]; rfl
          rw [hstep, ih rs (m + 1) hle']; simp [Nat.add_assoc, Nat.add_comm 1 s]
private theorem buildPass1TableW_spec (uK : Word) : buildPass1TableW uK =
      encodeWordList ((List.range (uK.length + 1)).reverse.map pass1Entry) := by
  unfold buildPass1TableW
  have h0 : encodeWordList [[true]] =
      encodeWordList ((List.range (0 + 1)).reverse.map pass1Entry) := by
    simp [pass1Entry, encOptW, encRowInsts, encodeWordList]
  change sndWord (sndWord (Nat.repeat pass1StepW uK.length
    (pairWord uK (pairWord (List.replicate 0 true) (encodeWordList [[true]]))))) = _
  rw [h0, repeat_pass1StepW_spec uK.length uK 0 le_rfl]; simp [sndWord_pairWord]
private theorem pass1Entry_length_le : ∀ (k v : Nat), v ≤ k → (pass1Entry v).length ≤ 24 * k + 20
  | k, 0, _ => by simp [pass1Entry, encOptW, encRowInsts, encodeWordList]
  | k, m + 1, hle => by
      rw [pass1Entry_succ m]; dsimp only
      cases hp : pass1Entry m.unpair.2 with
      | nil => simp
      | cons b tl =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
            List.length_cons]
          have h1 : m.unpair.1 ≤ m := Nat.unpair_left_le m
          have hq : m.unpair.1.unpair.1 ≤ k := le_trans (Nat.unpair_left_le _) (le_trans h1 (by omega))
          have hop : m.unpair.1.unpair.2 ≤ k := le_trans (Nat.unpair_right_le _) (le_trans h1 (by omega))
          have hins_le : (encInstW m.unpair.1.unpair).length ≤ 3 * k + 1 := by
            simp only [encInstW, pairWord_length, List.length_replicate]; clear * - hq hop; omega
          have hrow_all : ∀ v' ≤ k, ∀ row,
              Encodable.decode (α := List BinaryMachine.Instruction) v' = some row →
              ∀ ins ∈ row.take 3, ins.1 ≤ k ∧ ins.2 ≤ k := by
            intro v'
            induction v' using Nat.strongRecOn with
            | ind u ih =>
                intro huk row hdec ins hins_mem
                cases u with
                | zero =>
                    simp only [Encodable.decode_list_zero, Option.some.injEq] at hdec; subst hdec; simp at hins_mem
                | succ u' =>
                    rw [Encodable.decode_list_succ, decode_instruction_eq] at hdec
                    cases h2 : Encodable.decode (α := List BinaryMachine.Instruction) u'.unpair.2 with
                    | none => rw [h2] at hdec; cases hdec
                    | some r2 =>
                        rw [h2] at hdec; change some (u'.unpair.1.unpair :: r2) = some row at hdec
                        cases hdec
                        have hsub : ins = u'.unpair.1.unpair ∨ ins ∈ r2.take 3 := by
                          rcases r2 with _ | ⟨a, _ | ⟨b, rest⟩⟩
                          · simp only [List.take, List.mem_singleton] at hins_mem; exact Or.inl hins_mem
                          · simp only [List.take, List.mem_cons] at hins_mem ⊢
                            rcases hins_mem with rfl | rfl | h
                            · exact Or.inl rfl
                            · exact Or.inr (Or.inl rfl)
                            · cases h
                          · simp only [List.take, List.mem_cons] at hins_mem ⊢
                            rcases hins_mem with rfl | rfl | rfl | h
                            · exact Or.inl rfl
                            · exact Or.inr (Or.inl rfl)
                            · exact Or.inr (Or.inr (Or.inl rfl))
                            · cases h
                        rcases hsub with rfl | hmem
                        · have hu1 : u'.unpair.1 ≤ k := le_trans (Nat.unpair_left_le u') (by omega)
                          exact ⟨le_trans (Nat.unpair_left_le _) hu1,
                            le_trans (Nat.unpair_right_le _) hu1⟩
                        · exact ih u'.unpair.2 (Nat.lt_succ_of_le (Nat.unpair_right_le u'))
                            (le_trans (Nat.unpair_right_le u') (by omega)) r2 h2 ins hmem
          dsimp only [pass1Entry] at hp
          cases hd2 : Encodable.decode (α := List BinaryMachine.Instruction) m.unpair.2 with
          | none => rw [hd2] at hp; simp [encOptW] at hp
          | some row2 =>
              rw [hd2] at hp; simp only [encOptW, List.cons.injEq] at hp
              rcases hp with ⟨_, htl⟩; subst htl
              have hall := hrow_all (m + 1) hle (m.unpair.1.unpair :: row2) (by
                rw [Encodable.decode_list_succ, decode_instruction_eq, hd2]; rfl)
              dsimp only [encRowInsts]
              have hpair : pairWord (encInstW m.unpair.1.unpair)
                  (encodeWordList ((row2.take 3).map encInstW)) =
                  encodeWordList ((m.unpair.1.unpair :: row2.take 3).map encInstW) := rfl
              rw [hpair, take3WordListW_encodeWordList, ← List.map_take]
              have htake3 : (m.unpair.1.unpair :: row2.take 3).take 3 =
                  (m.unpair.1.unpair :: row2).take 3 := by
                rcases row2 with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl
              rw [htake3]
              have hbound_list : ∀ xs : List BinaryMachine.Instruction, xs.length ≤ 3 →
                  (∀ ins ∈ xs, ins.1 ≤ k ∧ ins.2 ≤ k) →
                  (encodeWordList (xs.map encInstW)).length ≤ 21 * k + 12 := by
                intro xs hxl hxi
                rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, rest⟩⟩⟩
                · simp [encodeWordList]
                · obtain ⟨a0, b0⟩ := hxi x0 (by simp)
                  simp only [List.map, encodeWordList, encInstW, pairWord_length,
                    List.length_replicate, List.length_nil]
                  clear * - a0 b0; omega
                · obtain ⟨a0, b0⟩ := hxi x0 (by simp)
                  obtain ⟨a1, b1⟩ := hxi x1 (by simp)
                  simp only [List.map, encodeWordList, encInstW, pairWord_length,
                    List.length_replicate, List.length_nil]
                  clear * - a0 b0 a1 b1; omega
                · cases rest with
                  | nil =>
                      obtain ⟨a0, b0⟩ := hxi x0 (by simp)
                      obtain ⟨a1, b1⟩ := hxi x1 (by simp)
                      obtain ⟨a2, b2⟩ := hxi x2 (by simp)
                      simp only [List.map, encodeWordList, encInstW, pairWord_length,
                        List.length_replicate, List.length_nil]
                      clear * - a0 b0 a1 b1 a2 b2; omega
                  | cons _ _ => simp at hxl; omega
              have hl3 : ((m.unpair.1.unpair :: row2).take 3).length ≤ 3 := List.length_take_le 3 _
              have hbl := hbound_list _ hl3 hall; clear * - hbl; omega
private theorem encodeWordList_uniform_bound {ws : List Word} {B : Nat} (h : ∀ w ∈ ws, w.length ≤ B) :
    (encodeWordList ws).length ≤ ws.length * (2 * B + 1) := by
  induction ws with
  | nil => simp [encodeWordList]
  | cons w ws ih =>
      have hw := h w List.mem_cons_self; have hws := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
      simp only [encodeWordList, pairWord_length, List.length_cons]; nlinarith
private theorem pass1Table_length_le (k m : Nat) (hm : m ≤ k) :
    (encodeWordList ((List.range (m + 1)).reverse.map pass1Entry)).length ≤
      50 * (k + 1) ^ 2 := by
  have h1 : (encodeWordList ((List.range (m + 1)).reverse.map pass1Entry)).length ≤
      ((List.range (m + 1)).reverse.map pass1Entry).length * (2 * (24 * k + 20) + 1) := by
    apply encodeWordList_uniform_bound
    intro w hw
    rcases List.mem_map.mp hw with ⟨v, hv, rfl⟩; rw [List.mem_reverse, List.mem_range] at hv
    exact pass1Entry_length_le k v (by omega)
  simp only [List.length_map, List.length_reverse, List.length_range] at h1
  have h2 : (m + 1) * (2 * (24 * k + 20) + 1) ≤ (k + 1) * (48 * k + 41) := Nat.mul_le_mul (by omega) (by omega)
  have h3 : (k + 1) * (48 * k + 41) ≤ 50 * (k + 1) ^ 2 := by
    rw [Nat.pow_two]; nlinarith
  exact le_trans h1 (le_trans h2 h3)
private theorem core_buildPass1TableW {fk : Word → Word} (hk : CorePolyTimeFn fk) :
    CorePolyTimeFn (fun u => buildPass1TableW (fk u)) := by
  rcases hk with ⟨wk⟩; have hst := core_fst_of core_snd; have hrem := core_fst_of hst
  have hbody := core_snd_of hst; have huM := core_fst_of hbody; have htab := core_snd_of hbody
  have hab := core_unaryUnpairW huM; have hi1 := core_fst_of hab; have hi2 := core_snd_of hab
  have hinsW := core_unaryUnpairW hi1; have hprev := core_lookupWordAtW (core_unarySubW huM hi2) htab
  have hnew := core_iteBool (core_isNil_of hprev) (core_const [])
    (core_consBit_of (core_take3WordListW (core_pair hinsW (core_tailW_of hprev))) true)
  have hstep : CorePolyTimeFn (fun p => pass1StepW (fstWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hst
      (core_pair (core_tailW_of hrem)
        (core_pair (core_consBit_of huM true) (core_pair hnew htab)))).of_eq fun _ => rfl
  let C1 := 120 * (wk.coeff + 1) ^ 2; let D1 := 2 * wk.deg
  have hloop := @core_loopN_bounded fk
    (fun u => pairWord (fk u) (pairWord [] (encodeWordList [[true]])))
    (fun st _ => pass1StepW st) ⟨wk⟩
    (core_pair ⟨wk⟩ (core_pair (core_const []) (core_const (encodeWordList [[true]])))) hstep
    (fun u st => ∃ (rem : Word) (m : Nat),
      rem.length + m = (fk u).length ∧
      st = pairWord rem (pairWord (List.replicate m true)
        (encodeWordList ((List.range (m + 1)).reverse.map pass1Entry))))
    C1 D1
    (fun u => ⟨fk u, 0, Nat.add_zero _, by
      simp [pass1Entry, encOptW, encRowInsts, encodeWordList]⟩)
    (fun u st ⟨rem, m, hsum, hst_eq⟩ => by
      subst hst_eq
      set K := (fk u).length
      have hmK : m ≤ K := by omega
      have hrK : rem.length ≤ K := by omega
      have htab_le := pass1Table_length_le K m hmK
      have hK_le : K + 1 ≤ (wk.coeff + 1) * (u.length + 1) ^ wk.deg := by
        have h1 : 1 ≤ (u.length + 1) ^ wk.deg := Nat.one_le_pow _ _ (Nat.succ_pos _); have hfk := wk.len_le u
        dsimp only [K]; rw [Nat.add_mul, Nat.one_mul]; omega
      have hK2 : (K + 1) ^ 2 ≤ (wk.coeff + 1) ^ 2 * (u.length + 1) ^ D1 := by
        calc (K + 1) ^ 2 ≤ ((wk.coeff + 1) * (u.length + 1) ^ wk.deg) ^ 2 :=
              Nat.pow_le_pow_left hK_le 2
          _ = (wk.coeff + 1) ^ 2 * (u.length + 1) ^ D1 := by
              dsimp only [D1]; rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm wk.deg 2]
      have hst_bd : (pairWord rem (pairWord (List.replicate m true)
          (encodeWordList ((List.range (m + 1)).reverse.map pass1Entry)))).length ≤
          C1 * (u.length + 1) ^ D1 := by
        simp only [pairWord_length, List.length_replicate]
        have hquad : 2 * rem.length + (2 * m +
            (encodeWordList ((List.range (m + 1)).reverse.map pass1Entry)).length + 1) + 1 ≤
            120 * (K + 1) ^ 2 := by
          have hk_sq : K ≤ (K + 1) ^ 2 := by rw [Nat.pow_two]; nlinarith
          clear * - hmK hrK htab_le hk_sq; nlinarith
        calc _ ≤ 120 * (K + 1) ^ 2 := hquad
          _ ≤ 120 * ((wk.coeff + 1) ^ 2 * (u.length + 1) ^ D1) := Nat.mul_le_mul_left 120 hK2
          _ = C1 * (u.length + 1) ^ D1 := by dsimp only [C1]; ring
      refine ⟨hst_bd, ?_⟩
      cases rem with
      | nil => exact ⟨[], m, hsum, by unfold pass1StepW; simp [fstWord_pairWord]⟩
      | cons b rs =>
          refine ⟨rs, m + 1, by simp at hsum; omega, ?_⟩
          have hs := repeat_pass1StepW_spec 1 (b :: rs) m (by simp); dsimp only [Nat.repeat, List.drop] at hs
          exact hs)
  exact (core_snd_of (core_snd_of hloop)).of_eq fun _ => rfl
/-- Pass-2 step updating `(pairWord rem (pairWord uM revTab2))` using `ctx = pairWord uK revTab1`. -/
private def pass2StepW (st ctx : Word) : Word :=
  let rem := fstWord st; let body := sndWord st
  if rem.isEmpty then st
  else
    let uK := fstWord ctx; let revTab1 := sndWord ctx; let uM := fstWord body; let revTab2 := sndWord body
    let ab := unaryUnpairW uM; let i1 := fstWord ab; let i2 := sndWord ab
    let rowOpt := lookupWordAtW (unarySubW uK i1) revTab1; let progOpt := lookupWordAtW (unarySubW uM i2) revTab2
    let newOpt :=
      if rowOpt.isEmpty || progOpt.isEmpty then []
      else true :: pairWord rowOpt.tail progOpt.tail
    pairWord rem.tail (pairWord (true :: uM) (pairWord newOpt revTab2))
/-- Builds `pass2Entry uK.length` (`decode (α := Program) uK.length` with 3-truncated rows). -/
private def buildPass2OptProgW (uK : Word) : Word :=
  let revTab1 := buildPass1TableW uK; let ctx := pairWord uK revTab1
  let endSt := Nat.repeat (fun st => pass2StepW st ctx) uK.length
    (pairWord uK (pairWord [] (encodeWordList [[true]])))
  fstWord (sndWord (sndWord endSt))
private theorem pass2Entry_succ (m : Nat) : pass2Entry (m + 1) = let rowOpt := pass1Entry m.unpair.1
      let progOpt := pass2Entry m.unpair.2
      if rowOpt.isEmpty || progOpt.isEmpty then []
      else true :: pairWord rowOpt.tail progOpt.tail := by
  dsimp only [pass2Entry, pass1Entry]; rw [Encodable.decode_list_succ]
  cases h1 : Encodable.decode (α := List BinaryMachine.Instruction) m.unpair.1 with
  | none => rfl
  | some row =>
      cases h2 : Encodable.decode (α := Program) m.unpair.2 with
      | none => rfl
      | some p =>
          change encOptW _ (some (row :: p)) = _; simp [encOptW, encodeWordList]
private theorem repeat_pass2StepW_spec (k s : Nat) : ∀ (rem : Word) (m : Nat), s ≤ rem.length → m + s ≤ k →
      let ctx := pairWord (List.replicate k true)
        (encodeWordList ((List.range (k + 1)).reverse.map pass1Entry))
      Nat.repeat (fun st => pass2StepW st ctx) s
        (pairWord rem (pairWord (List.replicate m true)
          (encodeWordList ((List.range (m + 1)).reverse.map pass2Entry)))) =
      pairWord (rem.drop s) (pairWord (List.replicate (m + s) true)
        (encodeWordList ((List.range (m + s + 1)).reverse.map pass2Entry))) := by
  induction s with
  | zero => intro rem m _ _; rfl
  | succ s ih =>
      intro rem m hle hmk; dsimp only
      set ctx := pairWord (List.replicate k true)
        (encodeWordList ((List.range (k + 1)).reverse.map pass1Entry))
      cases rem with
      | nil => simp at hle
      | cons b rs =>
          have hle' : s ≤ rs.length := by simp at hle; omega
          rw [nat_repeat_succ_inner]
          have hstep : pass2StepW
              (pairWord (b :: rs) (pairWord (List.replicate m true)
                (encodeWordList ((List.range (m + 1)).reverse.map pass2Entry)))) ctx =
              pairWord rs (pairWord (List.replicate (m + 1) true)
                (encodeWordList ((List.range (m + 2)).reverse.map pass2Entry))) := by
            unfold pass2StepW
            simp only [ctx, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons, unaryUnpairW_spec,
              List.length_replicate]
            have hi1_k : m.unpair.1 ≤ k := le_trans (Nat.unpair_left_le m) (by omega)
            have hi2_m : m.unpair.2 ≤ m := Nat.unpair_right_le m
            have hsub1 : (unarySubW (List.replicate k true)
                (List.replicate m.unpair.1 true)).length = k - m.unpair.1 := by
              rw [unarySubW_length, List.length_replicate, List.length_replicate]
            have hsub2 : (unarySubW (List.replicate m true)
                (List.replicate m.unpair.2 true)).length = m - m.unpair.2 := by
              rw [unarySubW_length, List.length_replicate, List.length_replicate]
            rw [lookupWordAtW_encodeWordList, lookupWordAtW_encodeWordList, hsub1, hsub2,
              getElem_reverse_range_map pass1Entry k m.unpair.1 hi1_k,
              getElem_reverse_range_map pass2Entry m m.unpair.2 hi2_m,
              Option.getD_some, Option.getD_some, ← pass2Entry_succ m]
            have hrng : (List.range (m + 2)).reverse.map pass2Entry =
                pass2Entry (m + 1) :: (List.range (m + 1)).reverse.map pass2Entry := by
              rw [List.range_succ, List.reverse_append, List.reverse_singleton,
                List.singleton_append, List.map_cons]
            rw [hrng, List.replicate_succ]; rfl
          rw [hstep, ih rs (m + 1) hle' (by omega)]; simp [Nat.add_assoc, Nat.add_comm 1 s]
private theorem buildPass2OptProgW_spec (uK : Word) (huK : uK = List.replicate uK.length true) :
    buildPass2OptProgW uK = pass2Entry uK.length := by
  unfold buildPass2OptProgW; dsimp only
  have hctx : pairWord uK (buildPass1TableW uK) =
      pairWord (List.replicate uK.length true)
        (encodeWordList ((List.range (uK.length + 1)).reverse.map pass1Entry)) := by
    rw [buildPass1TableW_spec, ← huK]
  have h0 : encodeWordList [[true]] =
      encodeWordList ((List.range (0 + 1)).reverse.map pass2Entry) := by
    simp [pass2Entry, encOptW, encodeWordList]
  change fstWord (sndWord (sndWord
    (Nat.repeat (fun st => pass2StepW st (pairWord uK (buildPass1TableW uK))) uK.length
      (pairWord uK (pairWord (List.replicate 0 true) (encodeWordList [[true]])))))) = _
  rw [hctx, h0]; have hrep := repeat_pass2StepW_spec uK.length uK.length uK 0 le_rfl (by omega); dsimp only at hrep
  rw [hrep]; simp only [Nat.zero_add, sndWord_pairWord]
  have hrng : (List.range (uK.length + 1)).reverse.map pass2Entry =
      pass2Entry uK.length :: (List.range uK.length).reverse.map pass2Entry := by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons]
  rw [hrng, encodeWordList, fstWord_pairWord]
private theorem decode_program_rows_bound : ∀ (k v : Nat), v ≤ k → ∀ p : Program,
      Encodable.decode (α := Program) v = some p →
      p.length ≤ v ∧ ∀ row ∈ p, (encRowInsts (row.take 3)).length ≤ 24 * k + 20 := by
  intro k v
  induction v using Nat.strongRecOn with
  | ind u ih =>
      intro huk p hdec
      cases u with
      | zero =>
          simp only [Encodable.decode_list_zero, Option.some.injEq] at hdec
          subst hdec; exact ⟨le_rfl, fun _ h => by simp at h⟩
      | succ m =>
          rw [Encodable.decode_list_succ] at hdec
          cases h1 : Encodable.decode (α := List BinaryMachine.Instruction) m.unpair.1 with
          | none => rw [h1] at hdec; cases hdec
          | some r1 =>
              cases h2 : Encodable.decode (α := Program) m.unpair.2 with
              | none => rw [h1, h2] at hdec; cases hdec
              | some p2 =>
                  rw [h1, h2] at hdec; change some (r1 :: p2) = some p at hdec
                  cases hdec
                  obtain ⟨hl2, hr2⟩ := ih m.unpair.2 (Nat.lt_succ_of_le (Nat.unpair_right_le m))
                    (le_trans (Nat.unpair_right_le m) (by omega)) p2 h2
                  refine ⟨by simp only [List.length_cons]; have := Nat.unpair_right_le m; omega,
                    fun row hrow => ?_⟩
                  rcases List.mem_cons.mp hrow with rfl | hmem
                  · have hp1 := pass1Entry_length_le k m.unpair.1
                      (le_trans (Nat.unpair_left_le m) (by omega))
                    dsimp only [pass1Entry] at hp1; rw [h1] at hp1
                    simpa [encOptW] using le_trans (Nat.le_succ _) hp1
                  · exact hr2 row hmem
private theorem pass2Entry_length_le (k v : Nat) (hv : v ≤ k) : (pass2Entry v).length ≤ 60 * (k + 1) ^ 2 := by
  dsimp only [pass2Entry]
  cases hd : Encodable.decode (α := Program) v with
  | none => simp [encOptW]
  | some p =>
      obtain ⟨hplen, hrows⟩ := decode_program_rows_bound k v hv p hd; simp only [encOptW, List.length_cons]
      have h1 : (encodeWordList (p.map fun row => encRowInsts (row.take 3))).length ≤
          (p.map fun row => encRowInsts (row.take 3)).length * (2 * (24 * k + 20) + 1) := by
        apply encodeWordList_uniform_bound
        intro w hw
        rcases List.mem_map.mp hw with ⟨row, hrow, rfl⟩; exact hrows row hrow
      rw [List.length_map] at h1
      have h2 : p.length * (2 * (24 * k + 20) + 1) + 1 ≤ (k + 1) * (48 * k + 41) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 1
      have h3 : (k + 1) * (48 * k + 41) + 1 ≤ 60 * (k + 1) ^ 2 := by
        rw [Nat.pow_two]; nlinarith
      exact le_trans (Nat.add_le_add_right h1 1) (le_trans h2 h3)
private theorem pass2Table_length_le (k m : Nat) (hm : m ≤ k) :
    (encodeWordList ((List.range (m + 1)).reverse.map pass2Entry)).length ≤
      130 * (k + 1) ^ 3 := by
  have h1 : (encodeWordList ((List.range (m + 1)).reverse.map pass2Entry)).length ≤
      ((List.range (m + 1)).reverse.map pass2Entry).length *
        (2 * (60 * (k + 1) ^ 2) + 1) := by
    apply encodeWordList_uniform_bound
    intro w hw
    rcases List.mem_map.mp hw with ⟨v, hv, rfl⟩; rw [List.mem_reverse, List.mem_range] at hv
    exact pass2Entry_length_le k v (by omega)
  simp only [List.length_map, List.length_reverse, List.length_range] at h1
  have h2 : (m + 1) * (2 * (60 * (k + 1) ^ 2) + 1) ≤ 130 * (k + 1) ^ 3 := by
    have hm1 : m + 1 ≤ k + 1 := Nat.add_le_add_right hm 1
    have h121 : 2 * (60 * (k + 1) ^ 2) + 1 ≤ 130 * (k + 1) ^ 2 := by
      have : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos k); omega
    calc (m + 1) * (2 * (60 * (k + 1) ^ 2) + 1)
        ≤ (k + 1) * (130 * (k + 1) ^ 2) := Nat.mul_le_mul hm1 h121
      _ = 130 * (k + 1) ^ 3 := by ring
  exact le_trans h1 h2
/-- Converts unary `w` (`|w| = k`) into canonical unary `List.replicate w.length true`. -/
private def toPureUnaryW (w : Word) : Word := Nat.repeat (fun acc => true :: acc) w.length []
private theorem toPureUnaryW_eq (w : Word) : toPureUnaryW w = List.replicate w.length true := by
  unfold toPureUnaryW
  generalize w.length = m
  induction m with
  | zero => rfl
  | succ m ih =>
      change true :: Nat.repeat (fun acc => true :: acc) m [] = List.replicate (m + 1) true; rw [ih]; rfl
private theorem core_toPureUnaryW {fw : Word → Word} (hw : CorePolyTimeFn fw) :
    CorePolyTimeFn (fun u => toPureUnaryW (fw u)) := by
  rcases hw with ⟨ww⟩; have hst := core_fst_of core_snd; have hrem := core_fst_of hst; have hout := core_snd_of hst
  have hstep := core_iteBool (core_isNil_of hrem) hst
    (core_pair (core_tailW_of hrem) (core_consBit_of hout true))
  have hloop := @core_loopN_bounded fw (fun u => pairWord (fw u) [])
    (fun st _ => if (fstWord st).isEmpty then st else pairWord (fstWord st).tail (true :: sndWord st))
    ⟨ww⟩ (core_pair ⟨ww⟩ (core_const [])) hstep
    (fun u st => ∃ rem out : Word, st = pairWord rem out ∧
      rem.length + out.length = (fw u).length ∧ out = List.replicate out.length true)
    (3 * ww.coeff + 2) ww.deg
    (fun u => ⟨fw u, [], rfl, Nat.add_zero _, rfl⟩)
    (fun u st ⟨rem, out, hst_eq, hsum, hout_rep⟩ => by
      subst hst_eq; have hfw_le := ww.len_le u
      have h1 : 1 ≤ (u.length + 1) ^ ww.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hbd : (pairWord rem out).length ≤ (3 * ww.coeff + 2) * (u.length + 1) ^ ww.deg := by
        rw [pairWord_length]
        have hlin : 2 * rem.length + out.length + 1 ≤ 3 * (fw u).length + 2 := by
          clear * - hsum; omega
        calc 2 * rem.length + out.length + 1 ≤ 3 * (fw u).length + 2 := hlin
          _ ≤ 3 * (ww.coeff * (u.length + 1) ^ ww.deg) + 2 * (u.length + 1) ^ ww.deg :=
              Nat.add_le_add (Nat.mul_le_mul_left 3 hfw_le) (Nat.le_mul_of_pos_right 2 h1)
          _ = (3 * ww.coeff + 2) * (u.length + 1) ^ ww.deg := by ring
      refine ⟨hbd, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp [fstWord_pairWord], hsum, hout_rep⟩
      | cons _ rs =>
          refine ⟨rs, true :: out, by simp [fstWord_pairWord, sndWord_pairWord],
            by simp at hsum ⊢; omega, ?_⟩
          simp only [List.length_cons, List.replicate_succ]; exact congrArg (true :: ·) hout_rep)
  exact (core_snd_of hloop).of_eq fun u => by
    suffices ∀ (s : Nat) (rem : Word) (m : Nat), s ≤ rem.length →
        Nat.repeat (fun st =>
          if (fstWord st).isEmpty then st
          else pairWord (fstWord st).tail (true :: sndWord st)) s
          (pairWord rem (List.replicate m true)) =
        pairWord (rem.drop s) (List.replicate (m + s) true) by
      rw [toPureUnaryW_eq]; have h := this (fw u).length (fw u) 0 le_rfl
      simp only [Nat.zero_add, List.replicate_zero] at h; rw [h, sndWord_pairWord]
    intro s
    induction s with
    | zero => intro rem m _; rfl
    | succ s ih =>
        intro rem m hle
        cases rem with
        | nil => simp at hle
        | cons b rs =>
            rw [nat_repeat_succ_inner]
            simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
              ↓reduceIte, List.tail_cons]
            rw [show (true :: List.replicate m true) = List.replicate (m + 1) true from rfl,
              ih rs (m + 1) (by simp at hle; omega)]
            simp [Nat.add_assoc, Nat.add_comm 1 s]
private theorem core_buildPass2OptProgW {fk : Word → Word} (hk : CorePolyTimeFn fk) :
    CorePolyTimeFn (fun u => buildPass2OptProgW (toPureUnaryW (fk u))) := by
  have huK := core_toPureUnaryW hk; have htab1 := core_buildPass1TableW huK; have hctx := core_pair huK htab1
  rcases huK with ⟨wk⟩; have huK' : CorePolyTimeFn (fun u => toPureUnaryW (fk u)) := ⟨wk⟩
  have hst := core_fst_of core_snd; have hu_in := core_snd_of core_snd; have hctx_in := core_comp hctx hu_in
  have hrem := core_fst_of hst; have hbody := core_snd_of hst; have huM := core_fst_of hbody
  have htab2 := core_snd_of hbody; have hab := core_unaryUnpairW huM; have hi1 := core_fst_of hab
  have hi2 := core_snd_of hab
  have hrowOpt := core_lookupWordAtW (core_unarySubW (core_fst_of hctx_in) hi1)
    (core_snd_of hctx_in)
  have hprogOpt := core_lookupWordAtW (core_unarySubW huM hi2) htab2
  have hnew := core_iteBool (core_or_of (core_isNil_of hrowOpt) (core_isNil_of hprogOpt))
    (core_const [])
    (core_consBit_of (core_pair (core_tailW_of hrowOpt) (core_tailW_of hprogOpt)) true)
  have hstep : CorePolyTimeFn (fun p =>
      pass2StepW (fstWord (sndWord p))
        (pairWord (toPureUnaryW (fk (sndWord (sndWord p))))
          (buildPass1TableW (toPureUnaryW (fk (sndWord (sndWord p))))))) :=
    (core_iteBool (core_isNil_of hrem) hst
      (core_pair (core_tailW_of hrem)
        (core_pair (core_consBit_of huM true) (core_pair hnew htab2)))).of_eq fun p => by
      simp [pass2StepW, fstWord_pairWord, sndWord_pairWord]
  let C2 := 200 * (wk.coeff + 1) ^ 3; let D2 := 3 * wk.deg
  have hloop := @core_loopN_bounded (fun u => toPureUnaryW (fk u))
    (fun u => pairWord (toPureUnaryW (fk u)) (pairWord [] (encodeWordList [[true]])))
    (fun st u => pass2StepW st
      (pairWord (toPureUnaryW (fk u)) (buildPass1TableW (toPureUnaryW (fk u)))))
    huK'
    (core_pair huK' (core_pair (core_const []) (core_const (encodeWordList [[true]])))) hstep
    (fun u st => ∃ (rem : Word) (m : Nat),
      rem.length + m = (toPureUnaryW (fk u)).length ∧
      st = pairWord rem (pairWord (List.replicate m true)
        (encodeWordList ((List.range (m + 1)).reverse.map pass2Entry))))
    C2 D2
    (fun u => ⟨toPureUnaryW (fk u), 0, Nat.add_zero _, by
      simp [pass2Entry, encOptW, encodeWordList]⟩)
    (fun u st ⟨rem, m, hsum, hst_eq⟩ => by
      subst hst_eq
      set K := (toPureUnaryW (fk u)).length
      have hmK : m ≤ K := by omega
      have hrK : rem.length ≤ K := by omega
      have htab_le := pass2Table_length_le K m hmK
      have hK_le : K + 1 ≤ (wk.coeff + 1) * (u.length + 1) ^ wk.deg := by
        have h1 : 1 ≤ (u.length + 1) ^ wk.deg := Nat.one_le_pow _ _ (Nat.succ_pos _); have hfk := wk.len_le u
        dsimp only [K]; rw [Nat.add_mul, Nat.one_mul]; omega
      have hK3 : (K + 1) ^ 3 ≤ (wk.coeff + 1) ^ 3 * (u.length + 1) ^ D2 := by
        calc (K + 1) ^ 3 ≤ ((wk.coeff + 1) * (u.length + 1) ^ wk.deg) ^ 3 :=
              Nat.pow_le_pow_left hK_le 3
          _ = (wk.coeff + 1) ^ 3 * (u.length + 1) ^ D2 := by
              dsimp only [D2]; rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm wk.deg 3]
      have hst_bd : (pairWord rem (pairWord (List.replicate m true)
          (encodeWordList ((List.range (m + 1)).reverse.map pass2Entry)))).length ≤
          C2 * (u.length + 1) ^ D2 := by
        simp only [pairWord_length, List.length_replicate]
        have hcub : 2 * rem.length + (2 * m +
            (encodeWordList ((List.range (m + 1)).reverse.map pass2Entry)).length + 1) + 1 ≤
            200 * (K + 1) ^ 3 := by
          have hk_cb : K ≤ (K + 1) ^ 3 := by
            calc K ≤ K + 1 := Nat.le_succ K
              _ ≤ (K + 1) ^ 3 := Nat.le_self_pow (by decide) (K + 1)
          have h1_cb : 1 ≤ (K + 1) ^ 3 := Nat.one_le_pow 3 _ (Nat.succ_pos K)
          clear * - hmK hrK htab_le hk_cb h1_cb; linarith
        calc _ ≤ 200 * (K + 1) ^ 3 := hcub
          _ ≤ 200 * ((wk.coeff + 1) ^ 3 * (u.length + 1) ^ D2) := Nat.mul_le_mul_left 200 hK3
          _ = C2 * (u.length + 1) ^ D2 := by dsimp only [C2]; ring
      refine ⟨hst_bd, ?_⟩
      cases rem with
      | nil => exact ⟨[], m, hsum, by unfold pass2StepW; simp [fstWord_pairWord]⟩
      | cons b rs =>
          refine ⟨rs, m + 1, by simp at hsum; omega, ?_⟩
          have huK_rep : toPureUnaryW (fk u) = List.replicate K true := by
            dsimp only [K]; rw [toPureUnaryW_eq, List.length_replicate]
          have hctx : pairWord (toPureUnaryW (fk u)) (buildPass1TableW (toPureUnaryW (fk u))) =
              pairWord (List.replicate K true)
                (encodeWordList ((List.range (K + 1)).reverse.map pass1Entry)) := by
            rw [buildPass1TableW_spec, ← huK_rep]
          rw [hctx]; have hs := repeat_pass2StepW_spec K 1 (b :: rs) m (by simp) (by simp at hsum; omega)
          dsimp only [Nat.repeat, List.drop] at hs; exact hs)
  exact (core_fst_of (core_snd_of (core_snd_of hloop))).of_eq fun _ => rfl
/-- Encodes one present `BinaryMachine.Instruction` word `insW = pairWord (1^q') (1^op)` via `encBMCell |uN|`. -/
private def encBMCellPresentW (uN insW : Word) : Word :=
  let q'W := fstWord insW; let opW := sndWord insW
  if opW.isEmpty then [false]
  else if unaryLtW q'W uN && unaryLtW opW [true, true, true, true, true, true] then
    true :: pairWord q'W opW
  else []
private theorem encBMCellPresentW_spec (n : Nat) (ins : BinaryMachine.Instruction) :
    encBMCellPresentW (List.replicate n true) (encInstW ins) =
      encBMCell n (some ins) := by
  rcases ins with ⟨q', op⟩; unfold encBMCellPresentW encInstW encBMCell
  simp only [fstWord_pairWord, sndWord_pairWord, unaryLtW_eq, List.length_replicate]
  cases op with
  | zero => simp
  | succ op' =>
      simp only [List.replicate_succ, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        Nat.succ_ne_zero]
      have hlen6 : ([true, true, true, true, true, true] : Word).length = 6 := rfl; rw [hlen6]
      by_cases hq : q' < n
      · by_cases hop5 : op' + 1 ≤ 5
        · have hlt6 : op' + 1 < 6 := by omega
          have h1 : 1 ≤ op' + 1 := by omega
          simp [hq, hop5, hlt6, h1]
        · have hnlt6 : ¬ (op' + 1 < 6) := by omega
          simp [hq, hop5, hnlt6]
      · simp [hq]
private theorem core_encBMCellPresentW {fn fi : Word → Word} (hn : CorePolyTimeFn fn) (hi : CorePolyTimeFn fi) :
    CorePolyTimeFn (fun u => encBMCellPresentW (fn u) (fi u)) := by
  have hq := core_fst_of hi; have hop := core_snd_of hi
  have hcond := core_and_of (core_unaryLtW hq hn)
    (core_unaryLtW hop (core_const [true, true, true, true, true, true]))
  exact (core_iteBool (core_isNil_of hop) (core_const [false])
    (core_iteBool hcond (core_consBit_of (core_pair hq hop) true) (core_const []))).of_eq
    fun _ => rfl
/-- Converts an `encRowInsts (row.take 3)` word into `encBMRow |uN| row`. -/
private def encBMRowFromInstsW (rowW uN : Word) : Word :=
  let c0 := if isPairWord rowW then encBMCellPresentW uN (fstWord rowW) else []; let r1 := sndWord rowW
  let c1 := if isPairWord rowW && isPairWord r1 then encBMCellPresentW uN (fstWord r1) else []; let r2 := sndWord r1
  let c2 :=
    if isPairWord rowW && isPairWord r1 && isPairWord r2 then
      encBMCellPresentW uN (fstWord r2)
    else []
  pairWord c0 (pairWord c1 c2)
private theorem encBMRowFromInstsW_spec (n : Nat) (row : List BinaryMachine.Instruction) :
    encBMRowFromInstsW (encRowInsts (row.take 3)) (List.replicate n true) =
      encBMRow n (row.take 3) := by
  rcases row with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, rest⟩⟩⟩ <;>
    simp [encBMRowFromInstsW, encRowInsts, encodeWordList, isPairWord_pairWord,
      fstWord_pairWord, sndWord_pairWord, show isPairWord [] = false from rfl,
      encBMCellPresentW_spec, encBMRow, encBMCell]
private theorem encBMCellPresentW_length_le (uN insW : Word) :
    (encBMCellPresentW uN insW).length ≤ 3 * insW.length + 2 := by
  unfold encBMCellPresentW; dsimp only; have h1 := fstWord_length_le insW; have h2 := sndWord_length_le insW
  split_ifs
  · simp
  · simp only [List.length_cons, pairWord_length]; omega
  · simp
private theorem encBMRowFromInstsW_length_le (rowW uN : Word) :
    (encBMRowFromInstsW rowW uN).length ≤ 24 * rowW.length + 18 := by
  unfold encBMRowFromInstsW; dsimp only
  have hc0 : (if isPairWord rowW then encBMCellPresentW uN (fstWord rowW) else []).length ≤
      3 * rowW.length + 2 := by
    split_ifs
    · exact le_trans (encBMCellPresentW_length_le _ _)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (fstWord_length_le rowW)) 2)
    · simp
  have hr1 := sndWord_length_le rowW
  have hc1 : (if isPairWord rowW && isPairWord (sndWord rowW) then
      encBMCellPresentW uN (fstWord (sndWord rowW)) else []).length ≤
      3 * rowW.length + 2 := by
    split_ifs
    · have hf := le_trans (fstWord_length_le (sndWord rowW)) hr1
      exact le_trans (encBMCellPresentW_length_le _ _)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hf) 2)
    · simp
  have hc2 : (if isPairWord rowW && isPairWord (sndWord rowW) &&
      isPairWord (sndWord (sndWord rowW)) then
      encBMCellPresentW uN (fstWord (sndWord (sndWord rowW))) else []).length ≤
      3 * rowW.length + 2 := by
    split_ifs
    · have hf := le_trans (fstWord_length_le _) (le_trans (sndWord_length_le _) hr1)
      exact le_trans (encBMCellPresentW_length_le _ _)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hf) 2)
    · simp
  simp only [pairWord_length]; clear * - hc0 hc1 hc2; omega
/-- Computes `encBMProg (decodeProgram uK.length)` in polynomial time from unary `uK`. -/
private def encDecodeProgramW (uK : Word) : Word :=
  let optProg := buildPass2OptProgW (toPureUnaryW uK)
  if optProg.isEmpty then []
  else
    let rowsW := optProg.tail; let uN := countWordListW rowsW
    mapWordListW encBMRowFromInstsW rowsW uN
private theorem encDecodeProgramW_spec (uK : Word) :
    encDecodeProgramW uK = encBMProg (decodeProgram uK.length) := by
  unfold encDecodeProgramW decodeProgram
  have hpure : toPureUnaryW uK = List.replicate (toPureUnaryW uK).length true := by
    rw [toPureUnaryW_eq, List.length_replicate]
  have hlen_uK : (toPureUnaryW uK).length = uK.length := by
    rw [toPureUnaryW_eq, List.length_replicate]
  rw [buildPass2OptProgW_spec _ hpure, hlen_uK]; dsimp only [pass2Entry]
  cases hd : Encodable.decode (α := Program) uK.length with
  | none => simp [encOptW, encBMProg, encodeWordList]
  | some p =>
      simp only [encOptW, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
        Option.getD_some]
      rw [countWordListW_eq, decodeWordList_encodeWordList, List.length_map,
        mapWordListW_encodeWordList]
      change encodeWordList
          ((p.map fun row => encRowInsts (row.take 3)).map fun w =>
            encBMRowFromInstsW w (List.replicate p.length true)) = encBMProg p
      rw [List.map_map, ← encBMProg_map_take3 p]; unfold encBMProg; rw [List.length_map, List.map_map]
      congr 2
      funext row
      exact encBMRowFromInstsW_spec p.length row
private theorem core_encDecodeProgramW {fk : Word → Word} (hk : CorePolyTimeFn fk) :
    CorePolyTimeFn (fun u => encDecodeProgramW (fk u)) := by
  have hopt := core_buildPass2OptProgW hk; have hrows := core_tailW_of hopt; have huN := core_countWordListW hrows
  rcases hrows with ⟨wr⟩
  have hrows' : CorePolyTimeFn (fun u => (buildPass2OptProgW (toPureUnaryW (fk u))).tail) := ⟨wr⟩
  have hrowFn : CorePolyTimeFn (fun p => encBMRowFromInstsW (fstWord p) (sndWord p)) := by
    have hr := core_fst; have hn := core_snd; have hp0 := core_isPairWord hr; have hr1 := core_snd_of hr
    have hp1 := core_and_of hp0 (core_isPairWord hr1); have hr2 := core_snd_of hr1
    have hp2 := core_and_of hp1 (core_isPairWord hr2)
    have hc0 := core_iteBool hp0 (core_encBMCellPresentW hn (core_fst_of hr)) (core_const [])
    have hc1 := core_iteBool hp1 (core_encBMCellPresentW hn (core_fst_of hr1)) (core_const [])
    have hc2 := core_iteBool hp2 (core_encBMCellPresentW hn (core_fst_of hr2)) (core_const [])
    exact (core_pair hc0 (core_pair hc1 hc2)).of_eq fun _ => rfl
  have hmap := core_mapWordListW hrows' huN hrowFn (24 * wr.coeff + 18) wr.deg
    (fun u w hw => by
      have h1 := encBMRowFromInstsW_length_le w
        (countWordListW (buildPass2OptProgW (toPureUnaryW (fk u))).tail)
      have h2 := wr.len_le u; have hpow : 1 ≤ (u.length + 1) ^ wr.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      calc (encBMRowFromInstsW w _).length
          ≤ 24 * w.length + 18 := h1
        _ ≤ 24 * (wr.coeff * (u.length + 1) ^ wr.deg) + 18 * (u.length + 1) ^ wr.deg :=
            Nat.add_le_add (Nat.mul_le_mul_left 24 (le_trans hw h2))
              (Nat.le_mul_of_pos_right 18 hpow)
        _ = (24 * wr.coeff + 18) * (u.length + 1) ^ wr.deg := by ring)
  exact (core_iteBool (core_isNil_of hopt) (core_const []) hmap).of_eq fun _ => rfl

/-! ### Part 1B: `CorePolyTimeFn` Evaluator for `afsVerifier` -/
/-- Parses `parseUnary x` into `[]` for `none` and `true :: pairWord (1^k) suff` for `some (k, suff)`. -/
private def parseUnaryStepW (st : Word) : Word :=
  let rem := fstWord st; let uK := sndWord st
  if rem.isEmpty then st
  else if rem.headD false then pairWord rem.tail (true :: uK)
  else st
private def parseUnaryW (x : Word) : Word :=
  let endSt := Nat.repeat parseUnaryStepW x.length (pairWord x []); let rem := fstWord endSt
  if rem.isEmpty then [] else true :: pairWord (sndWord endSt) rem.tail
private theorem repeat_parseUnaryStepW : ∀ (s : Nat) (rem : Word) (k : Nat), rem.length ≤ s →
      Nat.repeat parseUnaryStepW s (pairWord rem (List.replicate k true)) =
        match PNP.OracleCircuit.parseUnary rem with
        | none => pairWord [] (List.replicate (k + rem.length) true)
        | some (dk, suff) => pairWord (false :: suff) (List.replicate (k + dk) true)
  | 0, rem, k, hle => by
      have hr : rem = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle); subst hr; rfl
  | s + 1, rem, k, hle => by
      rw [nat_repeat_succ_inner]
      cases rem with
      | nil =>
          have hst : parseUnaryStepW (pairWord [] (List.replicate k true)) =
              pairWord [] (List.replicate k true) := by simp [parseUnaryStepW]
          rw [hst]; simpa using repeat_parseUnaryStepW s [] k (Nat.zero_le _)
      | cons b rs =>
          cases b with
          | false =>
              have hst : parseUnaryStepW (pairWord (false :: rs) (List.replicate k true)) =
                  pairWord (false :: rs) (List.replicate k true) := by simp [parseUnaryStepW]
              rw [hst]
              have hfix : ∀ r : Nat,
                  Nat.repeat parseUnaryStepW r (pairWord (false :: rs) (List.replicate k true)) =
                    pairWord (false :: rs) (List.replicate k true) := fun r => by
                induction r with
                | zero => rfl
                | succ r ihr => change parseUnaryStepW _ = _; rw [ihr, hst]
              rw [hfix s]; rfl
          | true =>
              have hst : parseUnaryStepW (pairWord (true :: rs) (List.replicate k true)) =
                  pairWord rs (List.replicate (k + 1) true) := by
                simp [parseUnaryStepW, List.replicate_succ]
              rw [hst, repeat_parseUnaryStepW s rs (k + 1) (by simp at hle; omega)]
              cases hp : PNP.OracleCircuit.parseUnary rs with
              | none =>
                  dsimp only [PNP.OracleCircuit.parseUnary]; rw [hp]; simp [Nat.add_assoc, Nat.add_comm 1 rs.length]
              | some p =>
                  rcases p with ⟨dk, suff⟩; dsimp only [PNP.OracleCircuit.parseUnary]; rw [hp]
                  simp [Nat.add_assoc, Nat.add_comm 1 dk]
private theorem parseUnaryW_spec (x : Word) : parseUnaryW x = match PNP.OracleCircuit.parseUnary x with
      | none => []
      | some (k, suff) => true :: pairWord (List.replicate k true) suff := by
  unfold parseUnaryW; have h := repeat_parseUnaryStepW x.length x 0 le_rfl
  simp only [List.replicate_zero, Nat.zero_add] at h; rw [h]
  cases hp : PNP.OracleCircuit.parseUnary x with
  | none => simp
  | some p => rcases p with ⟨k, suff⟩; simp
private theorem core_parseUnaryW {fx : Word → Word} (hx : CorePolyTimeFn fx) :
    CorePolyTimeFn (fun u => parseUnaryW (fx u)) := by
  rcases hx with ⟨wx⟩; have hst := core_fst_of core_snd; have hrem := core_fst_of hst; have huK := core_snd_of hst
  have hstep : CorePolyTimeFn (fun p => parseUnaryStepW (fstWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hst
      (core_iteBool (core_headBit_of hrem)
        (core_pair (core_tailW_of hrem) (core_consBit_of huK true))
        hst)).of_eq fun _ => rfl
  have hloop := @core_loopN_bounded fx (fun u => pairWord (fx u) []) (fun st _ => parseUnaryStepW st)
    ⟨wx⟩ (core_pair ⟨wx⟩ (core_const [])) hstep
    (fun u st => ∃ rem uK : Word, st = pairWord rem uK ∧ rem.length + uK.length ≤ (fx u).length)
    (3 * wx.coeff + 2) wx.deg
    (fun u => ⟨fx u, [], rfl, by simp⟩)
    (fun u st ⟨rem, uK, hst_eq, hsum⟩ => by
      subst hst_eq; have hfx := wx.len_le u
      have h1 : 1 ≤ (u.length + 1) ^ wx.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hbd : (pairWord rem uK).length ≤ (3 * wx.coeff + 2) * (u.length + 1) ^ wx.deg := by
        rw [pairWord_length]
        have hlin : 2 * rem.length + uK.length + 1 ≤ 3 * (fx u).length + 2 := by
          clear * - hsum; omega
        calc _ ≤ 3 * (fx u).length + 2 := hlin
          _ ≤ 3 * (wx.coeff * (u.length + 1) ^ wx.deg) + 2 * (u.length + 1) ^ wx.deg :=
              Nat.add_le_add (Nat.mul_le_mul_left 3 hfx) (Nat.le_mul_of_pos_right 2 h1)
          _ = (3 * wx.coeff + 2) * (u.length + 1) ^ wx.deg := by ring
      refine ⟨hbd, ?_⟩
      cases rem with
      | nil => exact ⟨[], uK, by simp [parseUnaryStepW], hsum⟩
      | cons b rs =>
          cases b with
          | false => exact ⟨false :: rs, uK, by simp [parseUnaryStepW], hsum⟩
          | true => exact ⟨rs, true :: uK, by simp [parseUnaryStepW], by simp at hsum ⊢; omega⟩)
  have hrem_end := core_fst_of hloop
  exact (core_iteBool (core_isNil_of hrem_end) (core_const [])
    (core_consBit_of (core_pair (core_snd_of hloop) (core_tailW_of hrem_end)) true)).of_eq
    fun _ => rfl
/-- Computes `List.replicate (x.length / 10) true` in `CorePolyTimeFn`. -/
private def div10StepW (st : Word) : Word :=
  let rem := fstWord st; let quot := sndWord st; let r9 := rem.tail.tail.tail.tail.tail.tail.tail.tail.tail
  if r9.isEmpty then pairWord [] quot else pairWord r9.tail (true :: quot)
private def unaryDiv10W (x : Word) : Word := sndWord (Nat.repeat div10StepW x.length (pairWord x []))
private theorem tail9_eq_drop9 (w : Word) : w.tail.tail.tail.tail.tail.tail.tail.tail.tail = w.drop 9 := by
  rcases w with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    rfl
private theorem repeat_div10StepW : ∀ (s : Nat) (rem : Word) (q : Nat), rem.length ≤ s →
      sndWord (Nat.repeat div10StepW s (pairWord rem (List.replicate q true))) =
        List.replicate (q + rem.length / 10) true
  | 0, rem, q, hle => by
      have hr : rem = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
      subst hr; exact sndWord_pairWord _ _
  | s + 1, rem, q, hle => by
      rw [nat_repeat_succ_inner]
      have hr9 : rem.tail.tail.tail.tail.tail.tail.tail.tail.tail = rem.drop 9 := tail9_eq_drop9 rem
      by_cases h10 : 10 ≤ rem.length
      · rcases hd9 : rem.drop 9 with _ | ⟨b9, tl10⟩
        · have := congrArg List.length hd9; simp [List.length_drop] at this; omega
        · have htl : tl10 = rem.drop 10 := by
            simpa [List.tail_drop] using (congrArg List.tail hd9).symm
          have hst : div10StepW (pairWord rem (List.replicate q true)) =
              pairWord (rem.drop 10) (List.replicate (q + 1) true) := by
            unfold div10StepW
            simp only [fstWord_pairWord, sndWord_pairWord, hr9, hd9, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons, htl]
            rfl
          rw [hst, repeat_div10StepW s (rem.drop 10) (q + 1) (by simp at hle ⊢; omega)]
          have hdiv : rem.length / 10 = (rem.length - 10) / 10 + 1 := by omega
          simp [List.length_drop, hdiv, Nat.add_assoc, Nat.add_comm 1]
      · have hd9 : rem.drop 9 = [] := List.drop_eq_nil_of_le (by omega)
        have hst : div10StepW (pairWord rem (List.replicate q true)) =
            pairWord [] (List.replicate q true) := by
          unfold div10StepW; simp [hr9, hd9]
        rw [hst, repeat_div10StepW s [] q (Nat.zero_le _)]
        have hdiv0 : rem.length / 10 = 0 := Nat.div_eq_of_lt (by omega); simp [hdiv0]
private theorem unaryDiv10W_spec (x : Word) : unaryDiv10W x = List.replicate (x.length / 10) true := by
  unfold unaryDiv10W; simpa using repeat_div10StepW x.length x 0 le_rfl
private theorem core_unaryDiv10W {fx : Word → Word} (hx : CorePolyTimeFn fx) :
    CorePolyTimeFn (fun u => unaryDiv10W (fx u)) := by
  rcases hx with ⟨wx⟩; have hst := core_fst_of core_snd; have hrem := core_fst_of hst; have hquot := core_snd_of hst
  have hr9 := core_tailW_of (core_tailW_of (core_tailW_of (core_tailW_of (core_tailW_of
    (core_tailW_of (core_tailW_of (core_tailW_of (core_tailW_of hrem))))))))
  have hstep : CorePolyTimeFn (fun p => div10StepW (fstWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hr9) (core_pair (core_const []) hquot)
      (core_pair (core_tailW_of hr9) (core_consBit_of hquot true))).of_eq fun _ => rfl
  have hloop := @core_loopN_bounded fx (fun u => pairWord (fx u) []) (fun st _ => div10StepW st)
    ⟨wx⟩ (core_pair ⟨wx⟩ (core_const [])) hstep
    (fun u st => ∃ rem quot : Word, st = pairWord rem quot ∧
      rem.length + quot.length ≤ (fx u).length)
    (3 * wx.coeff + 2) wx.deg
    (fun u => ⟨fx u, [], rfl, by simp⟩)
    (fun u st ⟨rem, quot, hst_eq, hsum⟩ => by
      subst hst_eq; have hfx := wx.len_le u
      have h1 : 1 ≤ (u.length + 1) ^ wx.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hbd : (pairWord rem quot).length ≤ (3 * wx.coeff + 2) * (u.length + 1) ^ wx.deg := by
        rw [pairWord_length]
        have hlin : 2 * rem.length + quot.length + 1 ≤ 3 * (fx u).length + 2 := by
          clear * - hsum; omega
        calc _ ≤ 3 * (fx u).length + 2 := hlin
          _ ≤ 3 * (wx.coeff * (u.length + 1) ^ wx.deg) + 2 * (u.length + 1) ^ wx.deg :=
              Nat.add_le_add (Nat.mul_le_mul_left 3 hfx) (Nat.le_mul_of_pos_right 2 h1)
          _ = (3 * wx.coeff + 2) * (u.length + 1) ^ wx.deg := by ring
      refine ⟨hbd, ?_⟩
      unfold div10StepW; simp only [fstWord_pairWord, sndWord_pairWord]
      set r9 := rem.tail.tail.tail.tail.tail.tail.tail.tail.tail
      have hr9_eq : r9 = rem.drop 9 := tail9_eq_drop9 rem
      cases h9 : r9 with
      | nil => exact ⟨[], quot, by simp, by simp; omega⟩
      | cons _ tl =>
          have hge : 10 ≤ rem.length := by
            rw [hr9_eq] at h9; have := congrArg List.length h9; simp [List.length_drop] at this; omega
          have htl_len : tl.length = rem.length - 10 := by
            rw [hr9_eq] at h9; have := congrArg List.length h9; simp [List.length_drop] at this; omega
          exact ⟨tl, true :: quot, by simp, by simp [htl_len]; omega⟩)
  exact (core_snd_of hloop).of_eq fun _ => rfl
private def revBitsStepW (st : Word) : Word :=
  let rem := fstWord st; let out := sndWord st
  if rem.isEmpty then st else pairWord rem.tail (rem.headD false :: out)
/-- Reverses a raw `Word` in `CorePolyTimeFn`. -/
private def revBitsW (w : Word) : Word := sndWord (Nat.repeat revBitsStepW w.length (pairWord w []))
private theorem revBitsW_eq (w : Word) : revBitsW w = w.reverse := by
  unfold revBitsW
  suffices ∀ (s : Nat) (rem out : Word), s = rem.length →
      sndWord (Nat.repeat revBitsStepW s (pairWord rem out)) = rem.reverse ++ out by
    simpa using this w.length w [] rfl
  intro s
  induction s with
  | zero =>
      intro rem out hs; have hr : rem = [] := List.eq_nil_of_length_eq_zero hs.symm
      subst hr; exact sndWord_pairWord _ _
  | succ s ih =>
      intro rem out hs
      cases rem with
      | nil => simp at hs
      | cons b rs =>
          rw [nat_repeat_succ_inner]
          simp only [revBitsStepW, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
          rw [ih rs (b :: out) (by simp at hs; omega)]; simp [List.reverse_cons, List.append_assoc]
private theorem core_revBitsW {fw : Word → Word} (hw : CorePolyTimeFn fw) :
    CorePolyTimeFn (fun u => revBitsW (fw u)) := by
  rcases hw with ⟨ww⟩; have hst := core_fst_of core_snd; have hrem := core_fst_of hst; have hout := core_snd_of hst
  have hpush := core_iteBool (core_headBit_of hrem)
    (core_consBit_of hout true) (core_consBit_of hout false)
  have hstep : CorePolyTimeFn (fun p => revBitsStepW (fstWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hst
      (core_pair (core_tailW_of hrem) hpush)).of_eq fun p => by
      unfold revBitsStepW; dsimp only
      cases hr : fstWord (fstWord (sndWord p)) with
      | nil => simp
      | cons b _ => cases b <;> simp
  have hloop := @core_loopN_bounded fw (fun u => pairWord (fw u) []) (fun st _ => revBitsStepW st)
    ⟨ww⟩ (core_pair ⟨ww⟩ (core_const [])) hstep
    (fun u st => ∃ rem out : Word, st = pairWord rem out ∧
      rem.length + out.length ≤ (fw u).length)
    (3 * ww.coeff + 2) ww.deg
    (fun u => ⟨fw u, [], rfl, by simp⟩)
    (fun u st ⟨rem, out, hst_eq, hsum⟩ => by
      subst hst_eq; have hfw := ww.len_le u
      have h1 : 1 ≤ (u.length + 1) ^ ww.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hbd : (pairWord rem out).length ≤ (3 * ww.coeff + 2) * (u.length + 1) ^ ww.deg := by
        rw [pairWord_length]
        have hlin : 2 * rem.length + out.length + 1 ≤ 3 * (fw u).length + 2 := by
          clear * - hsum; omega
        calc _ ≤ 3 * (fw u).length + 2 := hlin
          _ ≤ 3 * (ww.coeff * (u.length + 1) ^ ww.deg) + 2 * (u.length + 1) ^ ww.deg :=
              Nat.add_le_add (Nat.mul_le_mul_left 3 hfw) (Nat.le_mul_of_pos_right 2 h1)
          _ = (3 * ww.coeff + 2) * (u.length + 1) ^ ww.deg := by ring
      refine ⟨hbd, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp [revBitsStepW], hsum⟩
      | cons b rs => exact ⟨rs, b :: out, by simp [revBitsStepW], by simp at hsum ⊢; omega⟩)
  exact (core_snd_of hloop).of_eq fun _ => rfl
/-- Converts `w` (`|w| = m`) into `List.replicate w.length false` in `CorePolyTimeFn`. -/
private def allFalseW (w : Word) : Word := Nat.repeat (fun acc => false :: acc) w.length []
private theorem allFalseW_eq (w : Word) : allFalseW w = List.replicate w.length false := by
  unfold allFalseW
  generalize w.length = m
  induction m with
  | zero => rfl
  | succ m ih =>
      change false :: Nat.repeat (fun acc => false :: acc) m [] = List.replicate (m + 1) false; rw [ih]; rfl
private theorem core_allFalseW {fw : Word → Word} (hw : CorePolyTimeFn fw) :
    CorePolyTimeFn (fun u => allFalseW (fw u)) := by
  rcases hw with ⟨ww⟩; have hst := core_fst_of core_snd; have hrem := core_fst_of hst; have hout := core_snd_of hst
  have hstep := core_iteBool (core_isNil_of hrem) hst
    (core_pair (core_tailW_of hrem) (core_consBit_of hout false))
  have hloop := @core_loopN_bounded fw (fun u => pairWord (fw u) [])
    (fun st _ => if (fstWord st).isEmpty then st
      else pairWord (fstWord st).tail (false :: sndWord st))
    ⟨ww⟩ (core_pair ⟨ww⟩ (core_const [])) hstep
    (fun u st => ∃ rem out : Word, st = pairWord rem out ∧
      rem.length + out.length = (fw u).length ∧ out = List.replicate out.length false)
    (3 * ww.coeff + 2) ww.deg
    (fun u => ⟨fw u, [], rfl, Nat.add_zero _, rfl⟩)
    (fun u st ⟨rem, out, hst_eq, hsum, hout_rep⟩ => by
      subst hst_eq; have hfw_le := ww.len_le u
      have h1 : 1 ≤ (u.length + 1) ^ ww.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hbd : (pairWord rem out).length ≤ (3 * ww.coeff + 2) * (u.length + 1) ^ ww.deg := by
        rw [pairWord_length]
        have hlin : 2 * rem.length + out.length + 1 ≤ 3 * (fw u).length + 2 := by
          clear * - hsum; omega
        calc 2 * rem.length + out.length + 1 ≤ 3 * (fw u).length + 2 := hlin
          _ ≤ 3 * (ww.coeff * (u.length + 1) ^ ww.deg) + 2 * (u.length + 1) ^ ww.deg :=
              Nat.add_le_add (Nat.mul_le_mul_left 3 hfw_le) (Nat.le_mul_of_pos_right 2 h1)
          _ = (3 * ww.coeff + 2) * (u.length + 1) ^ ww.deg := by ring
      refine ⟨hbd, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp [fstWord_pairWord], hsum, hout_rep⟩
      | cons _ rs =>
          refine ⟨rs, false :: out, by simp [fstWord_pairWord, sndWord_pairWord],
            by simp at hsum ⊢; omega, ?_⟩
          simp only [List.length_cons, List.replicate_succ]; exact congrArg (false :: ·) hout_rep)
  exact (core_snd_of hloop).of_eq fun u => by
    suffices ∀ (s : Nat) (rem : Word) (m : Nat), s ≤ rem.length →
        Nat.repeat (fun st =>
          if (fstWord st).isEmpty then st
          else pairWord (fstWord st).tail (false :: sndWord st)) s
          (pairWord rem (List.replicate m false)) =
        pairWord (rem.drop s) (List.replicate (m + s) false) by
      rw [allFalseW_eq]; have h := this (fw u).length (fw u) 0 le_rfl
      simp only [Nat.zero_add, List.replicate_zero] at h; rw [h, sndWord_pairWord]
    intro s
    induction s with
    | zero => intro rem m _; rfl
    | succ s ih =>
        intro rem m hle
        cases rem with
        | nil => simp at hle
        | cons _ rs =>
            rw [nat_repeat_succ_inner]
            simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
              ↓reduceIte, List.tail_cons]
            rw [show (false :: List.replicate m false) = List.replicate (m + 1) false from rfl,
              ih rs (m + 1) (by simp at hle; omega)]
            simp [Nat.add_assoc, Nat.add_comm 1 s]
/-- Step for `takeByLenW`: transfers one bit from `rW` to `revOut` per unary tick of `rG`. -/
private def takeRevStepW (st : Word) : Word :=
  let rG := fstWord st; let body := sndWord st; let rW := fstWord body; let revOut := sndWord body
  if rG.isEmpty || rW.isEmpty then st
  else pairWord rG.tail (pairWord rW.tail (rW.headD false :: revOut))
/-- Computes `w.take uG.length` in `CorePolyTimeFn`. -/
private def takeByLenW (uG w : Word) : Word :=
  revBitsW (sndWord (sndWord
    (Nat.repeat takeRevStepW uG.length (pairWord uG (pairWord w [])))))
private theorem repeat_takeRevStepW : ∀ (s : Nat) (rG rW revOut : Word), s = rG.length →
      sndWord (sndWord (Nat.repeat takeRevStepW s (pairWord rG (pairWord rW revOut)))) =
        (rW.take s).reverse ++ revOut
  | 0, rG, _, revOut, hs => by
      have hg : rG = [] := List.eq_nil_of_length_eq_zero hs.symm
      subst hg; dsimp only [Nat.repeat]; simp [sndWord_pairWord]
  | s + 1, [], _, _, hs => by simp at hs
  | s + 1, g :: gs, [], revOut, hs => by
      rw [nat_repeat_succ_inner]
      have hfix : ∀ r (z : Word),
          Nat.repeat takeRevStepW r (pairWord z (pairWord [] revOut)) =
            pairWord z (pairWord [] revOut) := fun r z => by
        induction r with
        | zero => rfl
        | succ r ihr => change takeRevStepW _ = _; rw [ihr]; simp [takeRevStepW]
      have h0 : takeRevStepW (pairWord (g :: gs) (pairWord [] revOut)) =
          pairWord (g :: gs) (pairWord [] revOut) := by simp [takeRevStepW]
      rw [h0, hfix]; simp [sndWord_pairWord]
  | s + 1, g :: gs, b :: ws, revOut, hs => by
      rw [nat_repeat_succ_inner]
      have hst : takeRevStepW (pairWord (g :: gs) (pairWord (b :: ws) revOut)) =
          pairWord gs (pairWord ws (b :: revOut)) := by simp [takeRevStepW]
      rw [hst, repeat_takeRevStepW s gs ws (b :: revOut) (by simp at hs; omega)]
      simp [List.take_succ_cons, List.reverse_cons, List.append_assoc]
private theorem takeByLenW_spec (uG w : Word) : takeByLenW uG w = w.take uG.length := by
  unfold takeByLenW
  rw [revBitsW_eq, repeat_takeRevStepW uG.length uG w [] rfl, List.append_nil, List.reverse_reverse]
private theorem core_takeByLenW {fg fw : Word → Word} (hg : CorePolyTimeFn fg) (hw : CorePolyTimeFn fw) :
    CorePolyTimeFn (fun u => takeByLenW (fg u) (fw u)) := by
  rcases hg with ⟨wg⟩
  rcases hw with ⟨ww⟩; have hst := core_fst_of core_snd; have hrG := core_fst_of hst; have hbody := core_snd_of hst
  have hrW := core_fst_of hbody; have hout := core_snd_of hbody
  have hpush := core_iteBool (core_headBit_of hrW)
    (core_consBit_of hout true) (core_consBit_of hout false)
  have hstep : CorePolyTimeFn (fun p => takeRevStepW (fstWord (sndWord p))) :=
    (core_iteBool (core_or_of (core_isNil_of hrG) (core_isNil_of hrW)) hst
      (core_pair (core_tailW_of hrG) (core_pair (core_tailW_of hrW) hpush))).of_eq fun p => by
      unfold takeRevStepW; dsimp only
      cases fstWord (fstWord (sndWord p)) with
      | nil => simp
      | cons _ _ =>
          cases fstWord (sndWord (fstWord (sndWord p))) with
          | nil => simp
          | cons b _ => cases b <;> simp
  let dMax := max wg.deg ww.deg; let cMax := 2 * wg.coeff + 3 * ww.coeff + 4
  have hloop := @core_loopN_bounded fg (fun u => pairWord (fg u) (pairWord (fw u) []))
    (fun st _ => takeRevStepW st) ⟨wg⟩
    (core_pair ⟨wg⟩ (core_pair ⟨ww⟩ (core_const []))) hstep
    (fun u st => ∃ rG rW out : Word, st = pairWord rG (pairWord rW out) ∧
      rG.length ≤ (fg u).length ∧ rW.length + out.length ≤ (fw u).length)
    cMax dMax
    (fun u => ⟨fg u, fw u, [], rfl, le_rfl, by simp⟩)
    (fun u st ⟨rG, rW, out, hst_eq, hg_le, hw_le⟩ => by
      subst hst_eq; have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have h1 : 1 ≤ (u.length + 1) ^ dMax := Nat.one_le_pow _ _ hn
      have hfg_d : (fg u).length ≤ wg.coeff * (u.length + 1) ^ dMax :=
        le_trans (wg.len_le u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _)))
      have hfw_d : (fw u).length ≤ ww.coeff * (u.length + 1) ^ dMax :=
        le_trans (ww.len_le u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_right _ _)))
      have hbd : (pairWord rG (pairWord rW out)).length ≤ cMax * (u.length + 1) ^ dMax := by
        simp only [pairWord_length]
        have hlin : 2 * rG.length + (2 * rW.length + out.length + 1) + 1 ≤
            2 * (fg u).length + 3 * (fw u).length + 4 := by clear * - hg_le hw_le; omega
        calc _ ≤ 2 * (fg u).length + 3 * (fw u).length + 4 := hlin
          _ ≤ 2 * (wg.coeff * (u.length + 1) ^ dMax) +
                3 * (ww.coeff * (u.length + 1) ^ dMax) + 4 * (u.length + 1) ^ dMax :=
              Nat.add_le_add
                (Nat.add_le_add (Nat.mul_le_mul_left 2 hfg_d) (Nat.mul_le_mul_left 3 hfw_d))
                (Nat.le_mul_of_pos_right 4 h1)
          _ = cMax * (u.length + 1) ^ dMax := by dsimp only [cMax]; ring
      refine ⟨hbd, ?_⟩
      cases rG with
      | nil => exact ⟨[], rW, out, by simp [takeRevStepW], hg_le, hw_le⟩
      | cons _ gs =>
          cases rW with
          | nil => exact ⟨_ :: gs, [], out, by simp [takeRevStepW], hg_le, hw_le⟩
          | cons b ws =>
              exact ⟨gs, ws, b :: out, by simp [takeRevStepW],
                by simp at hg_le; omega, by simp at hw_le ⊢; omega⟩)
  exact (core_revBitsW (core_snd_of (core_snd_of hloop))).of_eq fun _ => rfl
/-- Little-endian ripple-carry increment step producing big-endian output directly in `revOut`. -/
private def incLEStepW (st : Word) : Word :=
  let rem := fstWord st; let body := sndWord st; let carryW := fstWord body; let revOut := sndWord body
  if rem.isEmpty then st
  else
    let b := rem.headD false
    if carryW.isEmpty then
      pairWord rem.tail (pairWord [] (b :: revOut))
    else if b then
      pairWord rem.tail (pairWord [true] (false :: revOut))
    else
      pairWord rem.tail (pairWord [] (true :: revOut))
/-- Computes `natToWord suff.length (wordToNat suff + 1)` in `CorePolyTimeFn`. -/
private def incBigEndianW (suff : Word) : Word :=
  let le := revBitsW suff
  sndWord (sndWord (Nat.repeat incLEStepW le.length (pairWord le (pairWord [true] []))))
private theorem repeat_incLEStepW : ∀ (s : Nat) (rem : Word) (c : Bool) (out : Word), s = rem.length →
      sndWord (sndWord
        (Nat.repeat incLEStepW s (pairWord rem (pairWord (if c then [true] else []) out)))) =
        natToWord rem.length (wordToNat rem.reverse + if c then 1 else 0) ++ out
  | 0, rem, _, out, hs => by
      have hr : rem = [] := List.eq_nil_of_length_eq_zero hs.symm
      subst hr; dsimp only [Nat.repeat]; simp [natToWord, sndWord_pairWord]
  | s + 1, [], _, _, hs => by simp at hs
  | s + 1, b :: rs, c, out, hs => by
      have hs' : s = rs.length := by simp at hs; omega
      rw [nat_repeat_succ_inner]
      have hw_app : wordToNat ((b :: rs).reverse) =
          2 * wordToNat rs.reverse + if b then 1 else 0 := by
        rw [List.reverse_cons, wordToNat_append]
        have hb1 : wordToNat [b] = if b then 1 else 0 := by
          cases b <;> simp [wordToNat_cons, show wordToNat [] = 0 from rfl]
        simp only [List.length_singleton, Nat.pow_one, hb1]; ring
      cases c with
      | false =>
          have hst : incLEStepW (pairWord (b :: rs) (pairWord (if false then [true] else []) out)) =
              pairWord rs (pairWord (if false then [true] else []) (b :: out)) := by
            simp [incLEStepW]
          rw [hst, repeat_incLEStepW s rs false (b :: out) hs']
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, List.length_cons, natToWord,
            hw_app]
          have hdiv : (2 * wordToNat rs.reverse + if b then 1 else 0) / 2 =
              wordToNat rs.reverse := by
            cases b
            · simp
            · simp; omega
          have hmod : decide (((2 * wordToNat rs.reverse + if b then 1 else 0) % 2) = 1) = b := by
            cases b
            · have h0 : (2 * wordToNat rs.reverse + 0) % 2 = 0 := by omega
              simp
            · simp
          rw [hdiv, hmod, List.append_assoc]; rfl
      | true =>
          cases b with
          | false =>
              have hst :
                  incLEStepW (pairWord (false :: rs) (pairWord (if true then [true] else []) out)) =
                    pairWord rs (pairWord (if false then [true] else []) (true :: out)) := by
                simp [incLEStepW]
              rw [hst, repeat_incLEStepW s rs false (true :: out) hs']
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, List.length_cons, natToWord,
                hw_app]
              have hdiv : (2 * wordToNat rs.reverse + 1) / 2 = wordToNat rs.reverse := by omega
              have hmod : decide ((2 * wordToNat rs.reverse + 1) % 2 = 1) = true := by simp
              rw [hdiv, hmod, List.append_assoc]; rfl
          | true =>
              have hst :
                  incLEStepW (pairWord (true :: rs) (pairWord (if true then [true] else []) out)) =
                    pairWord rs (pairWord (if true then [true] else []) (false :: out)) := by
                simp [incLEStepW]
              rw [hst, repeat_incLEStepW s rs true (false :: out) hs']
              simp only [↓reduceIte, List.length_cons, natToWord, hw_app]
              have hdiv : (2 * wordToNat rs.reverse + 1 + 1) / 2 = wordToNat rs.reverse + 1 := by
                omega
              have hmod : decide ((2 * wordToNat rs.reverse + 1 + 1) % 2 = 1) = false := by
                have : (2 * wordToNat rs.reverse + 1 + 1) % 2 = 0 := by omega
                simp [this]
              rw [hdiv, hmod, List.append_assoc]; rfl
private theorem incBigEndianW_spec (suff : Word) :
    incBigEndianW suff = natToWord suff.length (wordToNat suff + 1) := by
  unfold incBigEndianW; rw [revBitsW_eq]; have h := repeat_incLEStepW suff.reverse.length suff.reverse true [] rfl
  simpa [List.length_reverse, List.reverse_reverse] using h
private theorem core_incBigEndianW {fs : Word → Word} (hs : CorePolyTimeFn fs) :
    CorePolyTimeFn (fun u => incBigEndianW (fs u)) := by
  have hle := core_revBitsW hs
  rcases hle with ⟨wl⟩; have hst := core_fst_of core_snd; have hrem := core_fst_of hst
  have hbody := core_snd_of hst; have hcW := core_fst_of hbody; have hout := core_snd_of hbody
  have hpushB := core_iteBool (core_headBit_of hrem)
    (core_consBit_of hout true) (core_consBit_of hout false)
  have hstep : CorePolyTimeFn (fun p => incLEStepW (fstWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hst
      (core_iteBool (core_isNil_of hcW)
        (core_pair (core_tailW_of hrem) (core_pair (core_const []) hpushB))
        (core_iteBool (core_headBit_of hrem)
          (core_pair (core_tailW_of hrem) (core_pair (core_const [true])
            (core_consBit_of hout false)))
          (core_pair (core_tailW_of hrem) (core_pair (core_const [])
            (core_consBit_of hout true)))))).of_eq fun p => by
      unfold incLEStepW; dsimp only
      cases fstWord (fstWord (sndWord p)) with
      | nil => simp
      | cons b _ =>
          cases fstWord (sndWord (fstWord (sndWord p))) with
          | nil => cases b <;> simp
          | cons _ _ => cases b <;> simp
  have hloop := @core_loopN_bounded (fun u => revBitsW (fs u))
    (fun u => pairWord (revBitsW (fs u)) (pairWord [true] []))
    (fun st _ => incLEStepW st) ⟨wl⟩
    (core_pair ⟨wl⟩ (core_pair (core_const [true]) (core_const []))) hstep
    (fun u st => ∃ rem cW out : Word, st = pairWord rem (pairWord cW out) ∧
      cW.length ≤ 1 ∧ rem.length + out.length ≤ (revBitsW (fs u)).length)
    (3 * wl.coeff + 6) wl.deg
    (fun u => ⟨revBitsW (fs u), [true], [], rfl, le_rfl, by simp⟩)
    (fun u st ⟨rem, cW, out, hst_eq, hcw, hsum⟩ => by
      subst hst_eq; have hfl := wl.len_le u
      have h1 : 1 ≤ (u.length + 1) ^ wl.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hbd : (pairWord rem (pairWord cW out)).length ≤
          (3 * wl.coeff + 6) * (u.length + 1) ^ wl.deg := by
        simp only [pairWord_length]
        have hlin : 2 * rem.length + (2 * cW.length + out.length + 1) + 1 ≤
            3 * (revBitsW (fs u)).length + 6 := by clear * - hcw hsum; omega
        calc _ ≤ 3 * (revBitsW (fs u)).length + 6 := hlin
          _ ≤ 3 * (wl.coeff * (u.length + 1) ^ wl.deg) + 6 * (u.length + 1) ^ wl.deg :=
              Nat.add_le_add (Nat.mul_le_mul_left 3 hfl) (Nat.le_mul_of_pos_right 6 h1)
          _ = (3 * wl.coeff + 6) * (u.length + 1) ^ wl.deg := by ring
      refine ⟨hbd, ?_⟩
      cases rem with
      | nil => exact ⟨[], cW, out, by simp [incLEStepW], hcw, hsum⟩
      | cons b rs =>
          cases cW with
          | nil =>
              exact ⟨rs, [], b :: out, by simp [incLEStepW], by simp,
                by simp at hsum ⊢; omega⟩
          | cons _ _ =>
              cases b with
              | false =>
                  exact ⟨rs, [], true :: out, by simp [incLEStepW], by simp,
                    by simp at hsum ⊢; omega⟩
              | true =>
                  exact ⟨rs, [true], false :: out, by simp [incLEStepW], by simp,
                    by simp at hsum ⊢; omega⟩)
  exact (core_snd_of (core_snd_of hloop)).of_eq fun _ => rfl
private def afsCoreChecker (pkt : Word) : Bool :=
  let xy := fstWord pkt; let uFuel := sndWord pkt; let x := fstWord xy; let y := sndWord xy
  let parsed := parseUnaryW x
  if parsed.isEmpty then false
  else
    let uK := fstWord parsed.tail; let suff := sndWord parsed.tail; let uG := unaryDiv10W x
    if unaryLtW suff uG then false
    else
      let codeW := encDecodeProgramW uK; let xZero := uK ++ [false] ++ allFalseW suff
      let wZero := takeByLenW uG suff
      if (evalBMCodeBounded uFuel.tail.length 0 codeW (xZero ++ wZero)).headD false then
        false
      else if suff == toPureUnaryW suff then
        true
      else
        let xNext := uK ++ [false] ++ incBigEndianW suff
        (toPureUnaryW y == uG) &&
          (evalBMCodeBounded uFuel.tail.length 0 codeW (xNext ++ y)).headD false
private theorem afsCoreChecker_spec (T : Nat → Nat) (x y : Word) (hT : 1 ≤ T x.length) :
    afsCoreChecker (pairWord (pairWord x y) (List.replicate (T x.length) true)) =
      (afsVerifier T).check x y := by
  unfold afsCoreChecker afsVerifier
  simp only [fstWord_pairWord, sndWord_pairWord, parseUnaryW_spec, unaryDiv10W_spec]
  cases hp : PNP.OracleCircuit.parseUnary x with
  | none => simp
  | some p =>
      rcases p with ⟨k, suff⟩
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
        fstWord_pairWord, sndWord_pairWord, unaryLtW_eq, List.length_replicate,
        encDecodeProgramW_spec, allFalseW_eq, takeByLenW_spec, toPureUnaryW_eq,
        incBigEndianW_spec, List.tail_replicate]
      have hlt_iff : decide (suff.length < x.length / 10) =
          !decide (x.length / 10 ≤ suff.length) := by
        by_cases h : x.length / 10 ≤ suff.length
        · simp [h, show ¬ (suff.length < x.length / 10) by omega]
        · simp [h, show suff.length < x.length / 10 by omega]
      rw [hlt_iff]
      by_cases hgm : x.length / 10 ≤ suff.length
      · simp only [hgm, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hunary : List.replicate k true ++ [false] = PNP.OracleCircuit.unary k := rfl
        rw [hunary, evalBMCodeBounded_headD_eq_evaluate _ _ hT,
          evalBMCodeBounded_headD_eq_evaluate _ _ hT]
        change (if (BinaryMachine.evalCode k _ (T x.length) == some true) = true then false
          else if (suff == List.replicate suff.length true) = true then true
          else (List.replicate y.length true == List.replicate (x.length / 10) true) &&
            (BinaryMachine.evalCode k _ (T x.length) == some true)) = _
        cases hz : (BinaryMachine.evalCode k
            ((PNP.OracleCircuit.unary k ++ List.replicate suff.length false) ++
              suff.take (x.length / 10)) (T x.length) == some true)
        · cases hone : (suff == List.replicate suff.length true)
          · have hrep_eq : (List.replicate y.length true == List.replicate (x.length / 10) true) =
                decide (y.length = x.length / 10) := by
              by_cases hl : y.length = x.length / 10 <;> simp [hl]
            rw [hrep_eq, Bool.decide_and]
            congr 1
            cases BinaryMachine.evalCode k
              (PNP.OracleCircuit.unary k ++ natToWord suff.length (wordToNat suff + 1) ++ y)
              (T x.length) with
            | none => rfl
            | some v => cases v <;> rfl
          · simp
        · simp
      · simp [hgm]
private theorem core_afsCoreChecker : CorePolyTimeFn (fun pkt => [afsCoreChecker pkt]) := by
  have hxy := core_fst; have huFuel := core_snd; have hx := core_fst_of hxy; have hy := core_snd_of hxy
  have hparsed := core_parseUnaryW hx; have huK := core_fst_of (core_tailW_of hparsed)
  have hsuff := core_snd_of (core_tailW_of hparsed); have huG := core_unaryDiv10W hx
  have hcodeW := core_encDecodeProgramW huK
  have hxZero := core_append (core_append huK (core_const [false])) (core_allFalseW hsuff)
  have hwZero := core_takeByLenW huG hsuff
  have hev0 := core_headBit_of
    (core_evalBMCodeBounded hcodeW (core_append hxZero hwZero) (core_tailW_of huFuel) 0)
  have hxNext := core_append (core_append huK (core_const [false])) (core_incBigEndianW hsuff)
  have hev1 := core_headBit_of
    (core_evalBMCodeBounded hcodeW (core_append hxNext hy) (core_tailW_of huFuel) 0)
  have hlenEq := core_eq (core_toPureUnaryW hy) huG
  have hinner :=
    core_iteBool hev0 (core_const [false])
      (core_iteBool (core_eq hsuff (core_toPureUnaryW hsuff)) (core_const [true])
        (core_and_of hlenEq hev1))
  exact (core_iteBool (core_isNil_of hparsed) (core_const [false])
    (core_iteBool (core_unaryLtW hsuff huG) (core_const [false]) hinner)).of_eq fun pkt => by
    unfold afsCoreChecker; dsimp only
    split_ifs <;> rfl
attribute [irreducible] encDecodeProgramW afsCoreChecker
/-- Polynomial-clock `CorePolyTimeFn` specialization on `xy = pairWord x y` (`1 ≤ c`). -/
private def afsPolyChecker (c d : Nat) (xy : Word) : Bool :=
  let x := fstWord xy
  afsCoreChecker (pairWord xy
    (List.replicate c true ++ List.replicate (c * (x.length + 1) ^ d) true))
private theorem afsPolyChecker_spec {c : Nat} (hc : 1 ≤ c) (d : Nat) (x y : Word) :
    afsPolyChecker c d (pairWord x y) = (afsVerifier (polyBound c d)).check x y := by
  unfold afsPolyChecker; rw [fstWord_pairWord]; dsimp only; rw [← List.replicate_add, Nat.add_comm c]
  have hT : 1 ≤ polyBound c d x.length := by
    unfold polyBound; omega
  exact afsCoreChecker_spec (polyBound c d) x y hT
private theorem core_afsPolyChecker (c d : Nat) : CorePolyTimeFn (fun xy => [afsPolyChecker c d xy]) :=
  (core_comp core_afsCoreChecker
    (core_pair core_id
      (core_append (core_const (List.replicate c true))
        (core_comp (core_polyBudget c d) core_fst)))).of_eq fun _ => rfl

/-! ### Part 1C: Physical `BinaryMachine` Front-End & Clocked `afsLang` Upgrades -/
private theorem replicate_append_cons {α : Type} (d : Nat) (a : α) (r : List α) :
    List.replicate d a ++ a :: r = List.replicate (d + 1) a ++ r := by
  induction d with
  | zero => rfl
  | succ m ih => simp only [List.replicate_succ, List.cons_append]; exact congrArg (a :: ·) ih
private theorem flatten_replicate_pair_cons {α : Type} (d : Nat) (a b : α) (r : List α) :
    (List.replicate d [a, b]).flatten ++ a :: b :: r =
      (List.replicate (d + 1) [a, b]).flatten ++ r := by
  induction d with
  | zero => rfl
  | succ m ih =>
      simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append]
      exact congrArg (a :: b :: ·) ih
private theorem regsTotalLen_set_le (l : List Word) (i : Nat) (u : Word) :
    regsTotalLen (l.set i u) ≤ regsTotalLen l + u.length := by
  induction l generalizing i with
  | nil => simp [List.set, regsTotalLen]
  | cons hd tl ih =>
      cases i with
      | zero => simp [List.set, regsTotalLen]; omega
      | succ i => simp only [List.set, regsTotalLen]; have := ih i; omega
private def tailCallBlock (sub : Program) : Block 0 :=
  ⟨sub.length, fun base _ => relocate base sub, fun _ _ => relocate_length _ _⟩
private theorem evaluate_some_program_pos {sub : Program} {u : Word} {B : Nat} {b : Bool}
    (h : BinaryMachine.evaluate sub u B = some b) : 0 < sub.length := by
  obtain ⟨_, _, c, _, ho⟩ := (BinaryMachine.evaluate_spec sub u B b).mp h; unfold haltOutput at ho
  obtain ⟨_, hl, _⟩ := Option.bind_eq_some_iff.mp ho; exact lt_of_le_of_lt (Nat.zero_le c.1) (lookup_label_lt hl)
private theorem tailCallBlock_exec {sub p : Program} {base d B : Nat} {exits : Fin 0 → Nat} {u : Word} {b : Bool}
    (hinst : Installed (tailCallBlock sub) p base exits)
    (hev : BinaryMachine.evaluate sub u B = some b) :
    ∃ t ≤ B, ∃ fin : Config,
      Executes (step p)
        (base, (List.replicate d none, (u.map some).head?.getD none, (u.map some).tail))
        t fin ∧
      haltOutput p fin = some b := by
  obtain ⟨t, ht, c, hex_sub, ho_sub⟩ := (BinaryMachine.evaluate_spec sub u B b).mp hev
  have hsub_rows : ∀ j < sub.length,
      p[base + j]? = (sub[j]?).map (List.map (relocateInstruction base)) := by
    intro j hj; rw [hinst.2.2 j hj]; let relSub := relocate base sub; change relSub[j]? = _; simp [relSub, relocate]
  have hstep_cond : ∀ {x y : Config},
      step sub x = some y → x.1 < sub.length ∧ y.1 < sub.length := by
    intro x y hs; unfold step at hs
    obtain ⟨ins, hl, hact⟩ := Option.bind_eq_some_iff.mp hs
    split_ifs at hact with hi_lt
    obtain ⟨_, _, htd'⟩ := Option.map_eq_some_iff.mp hact
    cases htd'
    exact ⟨lookup_label_lt hl, hi_lt⟩
  have hex_rel : Executes (step p) (shiftConfig base (initial u)) t (shiftConfig base c) :=
    executes_relocate_prefix hsub_rows hinst.2.1 hstep_cond hex_sub
  have hcongr : toConfig (shiftConfig base (initial u)) =
      toConfig (base, (List.replicate d none, (u.map some).head?.getD none, (u.map some).tail)) :=
    (PNP.WilliamsBinaryInstantiation.toConfig_blanks_initial base d u).symm
  obtain ⟨fin, hex_fin, hfin_congr⟩ := PNP.BinaryTapeCongruence.executes p hex_rel hcongr
  have hho_shift : haltOutput p (shiftConfig base c) = some b := by
    unfold haltOutput at ho_sub ⊢
    obtain ⟨ins, hl, hins⟩ := Option.bind_eq_some_iff.mp ho_sub; have hc_lt : c.1 < sub.length := lookup_label_lt hl
    have hlook_p : BinaryMachine.lookup p (base + c.1) c.2.2.1 =
        some (relocateInstruction base ins) := by
      unfold BinaryMachine.lookup at hl ⊢
      obtain ⟨row, hrow, hcell⟩ := Option.bind_eq_some_iff.mp hl
      rw [hsub_rows c.1 hc_lt, hrow, Option.map_some, Option.bind_some,
        List.getElem?_map, hcell, Option.map_some]
    simp only [shiftConfig, hlook_p, Option.bind_some, relocateInstruction]; exact hins
  refine ⟨t, ht, fin, hex_fin, ?_⟩
  rw [← PNP.BinaryTapeCongruence.observation p hfin_congr, hho_shift]
private def initEmptyRegs12 : Block 1 :=
  (repBlock1 25 (Block.atom 1)).seq
    ((repBlock1 2 (Block.atom 2)).seq
      ((repBlock1 11 ((Block.atom 5).seq ((Block.atom 2).seq (Block.atom 2)))).seq
        ((Block.atom 5).seq (Block.atom 2))))
private theorem repAtom1_nil_exec {p : Program} : ∀ (d : Nat) (r : List Symbol) (base : Nat) (exits : Fin 1 → Nat),
      Installed (repBlock1 d (Block.atom 1)) p base exits →
      Executes (step p) (entry (repBlock1 d (Block.atom 1)) base exits, ([], none, r))
        d (exits 0, ([], none, List.replicate d none ++ r)) := by
  intro d
  induction d with
  | zero => intro _ _ _ _; exact Executes.refl _
  | succ d ih =>
      intro r base exits hinst; dsimp only [repBlock1] at hinst ⊢
      rw [entry_seq, entry_of_pos (by decide : 0 < (Block.atom 1).len)]
      have s1 := Block.atom_exec (hinst.seq_left (Or.inl Nat.zero_lt_one))
        (rfl : action 1 ([], none, r) = some ([], none, none :: r))
      rw [exits1_app] at s1; have hcomb := execComp s1 (ih (none :: r) _ _ hinst.seq_right)
      rw [show 1 + d = d + 1 by omega, replicate_append_cons d none r] at hcomb
      exact hcomb
private theorem repAtom2_none_exec {p : Program} :
    ∀ (d : Nat) (l r : List Symbol) (base : Nat) (exits : Fin 1 → Nat),
      Installed (repBlock1 d (Block.atom 2)) p base exits →
      Executes (step p)
        (entry (repBlock1 d (Block.atom 2)) base exits, (l, none, List.replicate d none ++ r))
        d (exits 0, (List.replicate d none ++ l, none, r)) := by
  intro d
  induction d with
  | zero => intro _ _ _ _ _; exact Executes.refl _
  | succ d ih =>
      intro l r base exits hinst; dsimp only [repBlock1] at hinst ⊢
      rw [entry_seq, entry_of_pos (by decide : 0 < (Block.atom 2).len)]
      have s1 := Block.atom_exec (hinst.seq_left (Or.inl Nat.zero_lt_one))
        (rfl : action 2 (l, none, none :: (List.replicate d none ++ r)) =
          some (none :: l, none, List.replicate d none ++ r))
      rw [exits1_app] at s1; have hcomb := execComp s1 (ih (none :: l) r _ _ hinst.seq_right)
      rw [show 1 + d = d + 1 by omega, replicate_append_cons d none l] at hcomb
      exact hcomb
private theorem repEmptyRegCell_exec {p : Program} :
    ∀ (d : Nat) (l r : List Symbol) (base : Nat) (exits : Fin 1 → Nat),
      Installed (repBlock1 d ((Block.atom 5).seq ((Block.atom 2).seq (Block.atom 2))))
        p base exits →
      Executes (step p)
        (entry (repBlock1 d ((Block.atom 5).seq ((Block.atom 2).seq (Block.atom 2)))) base exits,
          (l, none, List.replicate (2 * d) none ++ r))
        (3 * d)
        (exits 0, ((List.replicate d [none, some true]).flatten ++ l, none, r)) := by
  intro d
  induction d with
  | zero => intro _ _ _ _ _; exact Executes.refl _
  | succ d ih =>
      intro l r base exits hinst; dsimp only [repBlock1] at hinst ⊢
      have hcell_pos : 0 < ((Block.atom 5).seq ((Block.atom 2).seq (Block.atom 2))).len := by
        simp [Block.seq_len]
      rw [entry_seq, entry_of_pos hcell_pos]; have hstep := hinst.seq_left (Or.inl Nat.zero_lt_one)
      have h22_pos : 0 < ((Block.atom 2).seq (Block.atom 2)).len := by simp [Block.seq_len]
      have s1 := Block.atom_exec (hstep.seq_left (Or.inr h22_pos))
        (rfl : action 5 (l, none, none :: none :: (List.replicate (2 * d) none ++ r)) =
          some (l, some true, none :: none :: (List.replicate (2 * d) none ++ r)))
      rw [exits1_app, entry_of_pos h22_pos] at s1
      have s2 := Block.atom_exec
        (hstep.seq_right.seq_left (Or.inr (by decide : 0 < (Block.atom 2).len)))
        (rfl : action 2 (l, some true, none :: none :: (List.replicate (2 * d) none ++ r)) =
          some (some true :: l, none, none :: (List.replicate (2 * d) none ++ r)))
      rw [exits1_app, entry_of_pos (by decide : 0 < (Block.atom 2).len)] at s2
      have s3 := Block.atom_exec hstep.seq_right.seq_right
        (rfl : action 2 (some true :: l, none, none :: (List.replicate (2 * d) none ++ r)) =
          some (none :: some true :: l, none, List.replicate (2 * d) none ++ r))
      rw [exits1_app] at s3; have s4 := ih (none :: some true :: l) r _ _ hinst.seq_right
      have hrep2 : List.replicate (2 * (d + 1)) (none : Symbol) ++ r =
          none :: none :: (List.replicate (2 * d) none ++ r) := by
        rw [show 2 * (d + 1) = (2 * d + 1) + 1 by omega, List.replicate_succ, List.replicate_succ]
        rfl
      rw [hrep2]; have hcomb := execComp s1 (execComp s2 (execComp s3 s4))
      rw [show 1 + (1 + (1 + 3 * d)) = 3 * (d + 1) by omega,
        flatten_replicate_pair_cons d none (some true) l] at hcomb
      exact hcomb
private theorem initEmptyRegs12_pos : 0 < initEmptyRegs12.len := by
  dsimp only [initEmptyRegs12]; simp [Block.seq_len, repBlock1]
private theorem initEmptyRegs12_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed initEmptyRegs12 p base exits) (R : List Symbol) :
    Executes (step p) (base, ([], none, R)) 62
      (exits 0, stLeftTape (List.replicate 12 []) 2 R) := by
  dsimp only [initEmptyRegs12] at hinst
  have h1 := repAtom1_nil_exec 25 R base _ (hinst.seq_left (Or.inl Nat.zero_lt_one))
  rw [entry_of_pos (by decide : 0 < (repBlock1 25 (Block.atom 1)).len), exits1_app] at h1
  have h2 := repAtom2_none_exec 2 [] (List.replicate 23 none ++ R) _ _
    (hinst.seq_right.seq_left (Or.inl Nat.zero_lt_one))
  rw [exits1_app] at h2
  have h3 := repEmptyRegCell_exec 11 (List.replicate 2 none) (none :: R) _ _
    (hinst.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one))
  rw [exits1_app, entry_of_pos (by decide : 0 < ((Block.atom 5).seq (Block.atom 2)).len)] at h3
  have htail := hinst.seq_right.seq_right.seq_right
  have s4 := Block.atom_exec (htail.seq_left (Or.inr (by decide : 0 < (Block.atom 2).len)))
    (rfl : action 5 ((List.replicate 11 [none, some true]).flatten ++ List.replicate 2 none,
      none, none :: R) =
      some ((List.replicate 11 [none, some true]).flatten ++ List.replicate 2 none,
        some true, none :: R))
  rw [exits1_app, entry_of_pos (by decide : 0 < (Block.atom 2).len)] at s4
  have s5 := Block.atom_exec htail.seq_right
    (rfl : action 2 ((List.replicate 11 [none, some true]).flatten ++ List.replicate 2 none,
      some true, none :: R) =
      some (some true :: ((List.replicate 11 [none, some true]).flatten ++ List.replicate 2 none),
        none, R))
  rw [show List.replicate 25 (none : Symbol) ++ R =
      List.replicate 2 none ++ (List.replicate 23 none ++ R) by
    rw [← List.append_assoc, ← List.replicate_add]] at h1
  rw [show List.replicate 23 (none : Symbol) ++ R =
      List.replicate (2 * 11) none ++ (none :: R) by
    have : List.replicate 23 (none : Symbol) = List.replicate 22 none ++ [none] := by decide
    rw [this, List.append_assoc]; rfl] at h2
  have hcomb := execComp h1 (execComp h2 (execComp h3 (execComp s4 s5)))
  have hst : (some true :: ((List.replicate 11 [none, some true]).flatten ++ List.replicate 2 none),
      none, R) = stLeftTape (List.replicate 12 []) 2 R := by
    have hL : some true :: ((List.replicate 11 [none, some true]).flatten ++ List.replicate 2 none) =
        stEncodeLeft (stWords (List.replicate 12 [])) ++ List.replicate 2 none := by decide
    simp only [stLeftTape, hL]
  exact hst ▸ hcomb
private abbrev q0 : Fin 12 := ⟨0, by decide⟩
private abbrev q1 : Fin 12 := ⟨1, by decide⟩
private abbrev q2 : Fin 12 := ⟨2, by decide⟩
private abbrev q3 : Fin 12 := ⟨3, by decide⟩
private abbrev q4 : Fin 12 := ⟨4, by decide⟩
private abbrev q5 : Fin 12 := ⟨5, by decide⟩
private abbrev q6 : Fin 12 := ⟨6, by decide⟩
private abbrev q9 : Fin 12 := ⟨9, by decide⟩
private abbrev mkRegs12 (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : Word) : List Word :=
  [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11]
private theorem mkRegs12_totalLen (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : Word) :
    regsTotalLen (mkRegs12 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11) =
      w0.length + w1.length + w2.length + w3.length + w4.length + w5.length +
        w6.length + w7.length + w8.length + w9.length + w10.length + w11.length := by
  simp only [regsTotalLen]; omega
private def sbPopDrop {k : Nat} (r : Fin k) : LStackBlock k 1 := .retarget (.pop r) (fun _ => 0)
private theorem sbPopDrop_exec {k : Nat} (r : Fin k) {p : Program} {base : Nat}
    {exits : Fin 1 → Nat} (hinst : Installed (compileLStackBlock (sbPopDrop r)) p base exits)
    (regs : List Word) (hlen : regs.length = k) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    ∃ t ≤ 4 * regsTotalLen regs + 16 * k + 25, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape (regs.set r.val (regs[r.val]'(hlen.symm ▸ r.isLt)).tail) M' R) := by
  obtain ⟨t, ht, M', hM', s⟩ := lstack_pop_exec r (lstack_retarget_exec _ _ hinst) regs hlen M hM R
  exact ⟨t, ht, M', hM', s⟩
private def readDelimXBlock {k : Nat} (rX rTmp : Fin k) : LStackBlock k 1 :=
  .loop
    (.seq3 (.popInput rTmp)
      (.jump 0)
      (.seq (sbPopDrop rTmp)
        (.seq (.retarget (.popInput rTmp) (fun _ => 0))
          (.seq (sbPopDrop rTmp) (.jump 0))))
      (.seq (sbPopDrop rTmp)
        (.seq (.retarget (.popInput rX) (fun _ => 0)) (.jump 1))))
private theorem readDelimXBlock_exec {k : Nat} {rX rTmp : Fin k} (hne : rX ≠ rTmp)
    {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock (readDelimXBlock rX rTmp)) p base exits)
    (regs : List Word) (hlen : regs.length = k)
    (htmp : regs[rTmp.val]'(hlen.symm ▸ rTmp.isLt) = [])
    (M : Nat) (hM : 2 ≤ M) (x y : Word) :
    let T := regsTotalLen regs + x.length + 1
    ∃ t ≤ (x.length + 1) * (25 * T + 70 * k + 120), ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape regs M ((bmPairWord x y).map some)) t
        (exits 0, stLeftTape (regs.set rX.val (x.reverse ++ regs[rX.val]'(hlen.symm ▸ rX.isLt)))
          M' (y.map some)) := by
  dsimp only; let T := regsTotalLen regs + x.length + 1; let w0 := regs[rX.val]'(hlen.symm ▸ rX.isLt)
  let stepCost := 25 * T + 70 * k + 120
  let inv : Nat → TapeData → Prop := fun rem td =>
    ∃ (pref suf : Word) (M' : Nat),
      pref ++ suf = x ∧ suf.length = rem ∧ 2 ≤ M' ∧
      td = stLeftTape (regs.set rX.val (pref.reverse ++ w0)) M' ((bmPairWord suf y).map some)
  let post : TapeData → Prop := fun td =>
    ∃ M' ≥ 2, td = stLeftTape (regs.set rX.val (x.reverse ++ w0)) M' (y.map some)
  have hneVal : rX.val ≠ rTmp.val := fun h => hne (Fin.ext h)
  have hregs_len : ∀ w : Word, (regs.set rX.val w).length = k := fun w => by simp [hlen]
  have hregs_tot : ∀ (pref suf : Word), pref ++ suf = x →
      regsTotalLen (regs.set rX.val (pref.reverse ++ w0)) + 1 ≤ T := by
    intro pref suf hps
    have hplen : pref.length ≤ x.length := by
      have := congrArg List.length hps; simp at this; omega
    have hset : regsTotalLen (regs.set rX.val (pref.reverse ++ w0)) ≤
        regsTotalLen regs + pref.length := by
      have hlen_lt : rX.val < regs.length := hlen.symm ▸ rX.isLt
      have hsum : ∀ (l : List Word) (i : Nat) (hi : i < l.length) (u : Word),
          regsTotalLen (l.set i (u ++ l[i]'hi)) = regsTotalLen l + u.length := by
        intro l; induction l with
        | nil => intro _ hi; cases hi
        | cons hd tl ih =>
            intro i hi u; cases i with
            | zero => simp [List.set, regsTotalLen]; omega
            | succ i =>
                have hi' : i < tl.length := Nat.lt_of_succ_lt_succ hi
                simp only [List.set, regsTotalLen, List.getElem_cons_succ, ih i hi' u]; omega
      have heq := hsum regs rX.val hlen_lt pref.reverse; rw [List.length_reverse] at heq; dsimp only [w0]; omega
    dsimp only [T]; omega
  have htmp_eq : ∀ w : Word,
      GetElem.getElem (regs.set rX.val w) rTmp.val ((hregs_len w).symm ▸ rTmp.isLt) = [] := by
    intro w; let rsW := regs.set rX.val w; change rsW[rTmp.val]'((hregs_len w).symm ▸ rTmp.isLt) = []
    dsimp only [rsW]; rw [List.getElem_set_ne hneVal]; exact htmp
  obtain ⟨tot, htot, tdEnd, hexEnd, M', hM', htdEnd⟩ :=
    lstack_loop_exec _ hinst inv post (fun n => (n + 1) * stepCost)
      (fun n td hB hinv => by
        rcases hinv with ⟨pref, suf, M1, hps, hsufl, hM1, rfl⟩
        cases suf with
        | nil => simp at hsufl
        | cons b suf' =>
            simp only [List.length_cons, Nat.succ.injEq] at hsufl
            obtain ⟨hPopIn, _, _, hBr2⟩ := lstack_seq3_parts (by decide : 0 < 2) hB
            let rs := regs.set rX.val (pref.reverse ++ w0)
            have hT_rs : regsTotalLen rs + 1 ≤ T := hregs_tot pref (b :: suf') hps
            obtain ⟨t1, ht1, M2, hM2, s1⟩ := (lstack_popInput_exec rTmp hPopIn rs (hregs_len _)
              M1 hM1 (bmPairWord (b :: suf') y)).2 true (b :: bmPairWord suf' y) rfl
            simp only [↓reduceIte, exits3_two] at s1
            have htmp1 : rs[rTmp.val]'((hregs_len _).symm ▸ rTmp.isLt) = [] := htmp_eq _; rw [htmp1] at s1
            let rs1 := rs.set rTmp.val [true]
            have hlen1 : rs1.length = k := by simp [rs1, rs, hlen]
            have hT_rs1 : regsTotalLen rs1 ≤ T := by
              have hadd := regsTotalLen_set_le rs rTmp.val [true]; have h1 : ([true] : Word).length = 1 := rfl
              rw [h1] at hadd; change regsTotalLen (rs.set rTmp.val [true]) ≤ T; omega
            have hDrop := hBr2.seq_left (Or.inr (compileLStackBlock_pos _))
            rw [entry_of_pos (compileLStackBlock_pos _)] at hDrop
            obtain ⟨t2, ht2, M3, hM3, s2⟩ := sbPopDrop_exec rTmp hDrop rs1 hlen1 M2 hM2
              ((b :: bmPairWord suf' y).map some)
            have hrs1_back : rs1.set rTmp.val (rs1[rTmp.val]'(hlen1.symm ▸ rTmp.isLt)).tail = rs := by
              have hge : rs1[rTmp.val]'(hlen1.symm ▸ rTmp.isLt) = [true] :=
                List.getElem_set_self (by simp [rs, hlen])
              rw [hge]; simp only [List.tail_cons, rs1, List.set_set]; apply List.ext_getElem (by simp)
              intro j hj1 hj2
              by_cases hje : rTmp.val = j
              · subst hje; rw [List.getElem_set_self]; exact htmp1.symm
              · rw [List.getElem_set_ne hje]
            rw [hrs1_back] at s2; have hPop2_inst := hBr2.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
            rw [entry_of_pos (compileLStackBlock_pos _)] at hPop2_inst
            obtain ⟨t3, ht3, M4, hM4, s3⟩ := (lstack_popInput_exec rX
              (lstack_retarget_exec _ _ hPop2_inst) rs (hregs_len _) M3 hM3
              (b :: bmPairWord suf' y)).2 b (bmPairWord suf' y) rfl
            have hJmp := lstack_jump_exec (k := k) (m := 2) 1 hBr2.seq_right.seq_right
              (stLeftTape (rs.set rX.val (b :: rs[rX.val]'((hregs_len _).symm ▸ rX.isLt))) M4
                ((bmPairWord suf' y).map some))
            simp only [exits2_one] at hJmp; have hcomb := execComp s1 (execComp s2 (execComp s3 hJmp))
            have hrs_next : rs.set rX.val (b :: rs[rX.val]'((hregs_len _).symm ▸ rX.isLt)) =
                regs.set rX.val ((pref ++ [b]).reverse ++ w0) := by
              have hge : rs[rX.val]'((hregs_len _).symm ▸ rX.isLt) = pref.reverse ++ w0 :=
                List.getElem_set_self (by simp [hlen])
              rw [hge]; simp [rs, List.set_set, List.reverse_append]
            rw [hrs_next] at hcomb
            have hbd_diff : (n + 1 + 1) * stepCost - (n + 1) * stepCost = stepCost := by
              rw [Nat.succ_mul, Nat.add_sub_cancel_left]
            refine ⟨t1 + (t2 + (t3 + 1)), ?_, _, hcomb,
              ⟨pref ++ [b], suf', M4, by simpa [List.append_assoc] using hps, hsufl, hM4, rfl⟩,
              Nat.mul_le_mul_right stepCost (Nat.le_succ _)⟩
            rw [hbd_diff]; dsimp only [stepCost]; omega)
      (fun td hB hinv => by
        rcases hinv with ⟨pref, suf, M1, hps, hsufl, hM1, rfl⟩
        have hsuf_nil : suf = [] := List.length_eq_zero_iff.mp hsufl; subst hsuf_nil
        have hpx : pref = x := by simpa using hps
        subst pref
        obtain ⟨hPopIn, _, hBr1, _⟩ := lstack_seq3_parts (by decide : 0 < 2) hB
        let rs := regs.set rX.val (x.reverse ++ w0)
        have hT_rs : regsTotalLen rs + 1 ≤ T := hregs_tot x [] (List.append_nil x)
        have htmp1 : rs[rTmp.val]'((hregs_len _).symm ▸ rTmp.isLt) = [] := htmp_eq _
        obtain ⟨t1, ht1, M2, hM2, s1⟩ := (lstack_popInput_exec rTmp hPopIn rs (hregs_len _) M1 hM1
          (bmPairWord [] y)).2 false (false :: y) rfl
        simp only [Bool.false_eq_true, ↓reduceIte, exits3_one] at s1; rw [htmp1] at s1
        let rs1 := rs.set rTmp.val [false]
        have hlen1 : rs1.length = k := by simp [rs1, rs, hlen]
        have hT_rs1 : regsTotalLen rs1 ≤ T := by
          have hadd := regsTotalLen_set_le rs rTmp.val [false]; have h1 : ([false] : Word).length = 1 := rfl
          rw [h1] at hadd; change regsTotalLen (rs.set rTmp.val [false]) ≤ T; omega
        have hDrop1 := hBr1.seq_left (Or.inr (compileLStackBlock_pos _))
        rw [entry_of_pos (compileLStackBlock_pos _)] at hDrop1
        obtain ⟨t2, ht2, M3, hM3, s2⟩ := sbPopDrop_exec rTmp hDrop1 rs1 hlen1 M2 hM2
          ((false :: y).map some)
        have hrs1_back : rs1.set rTmp.val (rs1[rTmp.val]'(hlen1.symm ▸ rTmp.isLt)).tail = rs := by
          have hge : rs1[rTmp.val]'(hlen1.symm ▸ rTmp.isLt) = [false] := List.getElem_set_self (by simp [rs, hlen])
          rw [hge]; simp only [List.tail_cons, rs1, List.set_set]; apply List.ext_getElem (by simp); intro j hj1 hj2
          by_cases hje : rTmp.val = j
          · subst hje; rw [List.getElem_set_self]; exact htmp1.symm
          · rw [List.getElem_set_ne hje]
        rw [hrs1_back] at s2; have hPop2 := hBr1.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
        rw [entry_of_pos (compileLStackBlock_pos _)] at hPop2
        obtain ⟨t3, ht3, M4, hM4, s3⟩ := (lstack_popInput_exec rTmp
          (lstack_retarget_exec _ _ hPop2) rs (hregs_len _) M3 hM3 (false :: y)).2 false y rfl
        rw [htmp1] at s3; have hDrop2 := hBr1.seq_right.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
        rw [entry_of_pos (compileLStackBlock_pos _)] at hDrop2
        obtain ⟨t4, ht4, M5, hM5, s4⟩ := sbPopDrop_exec rTmp hDrop2 rs1 hlen1 M4 hM4 (y.map some)
        rw [hrs1_back] at s4
        have hJmp := lstack_jump_exec (k := k) (m := 2) 0 hBr1.seq_right.seq_right.seq_right
          (stLeftTape rs M5 (y.map some))
        simp only [exits2_zero] at hJmp
        refine ⟨t1 + (t2 + (t3 + (t4 + 1))), ?_, _,
          execComp s1 (execComp s2 (execComp s3 (execComp s4 hJmp))), M5, hM5, rfl⟩
        simp only [Nat.zero_add, Nat.one_mul]; dsimp only [stepCost]; omega)
      x.length (stLeftTape regs M ((bmPairWord x y).map some))
      ⟨[], x, M, rfl, rfl, hM, by
        have hset : regs.set rX.val ([] ++ w0) = regs := by
          apply List.ext_getElem (by simp)
          intro j hj1 hj2
          by_cases hje : rX.val = j
          · subst hje; rw [List.getElem_set_self]; rfl
          · rw [List.getElem_set_ne hje]
        rw [List.reverse_nil, hset]⟩
  rw [htdEnd] at hexEnd; exact ⟨tot, htot, M', hM', hexEnd⟩
attribute [irreducible] readDelimXBlock
private def packPairXYBlock : LStackBlock 12 1 :=
  .seq (sbCopy q0 q4 q9)
    (.seq (sbMulTo 1 q4 q5)
      (.seq (sbRevPushRight q2)
        (.seq (sbRevPushRight q0)
          (.seq (.pushRight false)
            (sbRevPushRight q5)))))
private theorem packPairXYBlock_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock packPairXYBlock) p base exits)
    (x y w6 : Word) (hw6 : w6.length ≤ 3 * x.length + 2)
    (hy_le : y.length ≤ x.length) (M : Nat) (hM : 2 ≤ M) (R₀ : List Symbol) :
    let rs0 := mkRegs12 x.reverse [] y.reverse [] [] [] w6 [] [] [] [] []
    ∃ t ≤ 100000 * (x.length + 10) ^ 2, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape rs0 M R₀) t
        (exits 0, stLeftTape (mkRegs12 [] [] [] [] [] [] w6 [] [] [] [] []) M'
          ((pairWord x y).map some ++ R₀)) := by
  dsimp only; let rs0 := mkRegs12 x.reverse [] y.reverse [] [] [] w6 [] [] [] [] []; let N := x.length + 10
  have hN10 : 10 ≤ N := by dsimp only [N]; omega
  have hN2 : N ^ 2 = N * N := Nat.pow_two N; have h1 := hinst.seq_left (Or.inr (compileLStackBlock_pos _))
  rw [entry_of_pos (compileLStackBlock_pos _)] at h1
  obtain ⟨t1, ht1, M1, hM1, s1⟩ := sbCopy_exec (by decide : q0 ≠ q4) (by decide : q0 ≠ q9)
    (by decide : q4 ≠ q9) h1 rs0 rfl rfl M hM R₀
  let rs1 := mkRegs12 x.reverse [] y.reverse [] x.reverse [] w6 [] [] [] [] []
  have hrs1 : ∀ a b, rs0.set 4 (rs0[q0.val]'a ++ rs0[q4.val]'b) = rs1 := fun _ _ => by
    change rs0.set 4 (x.reverse ++ []) = rs1; simp [rs0, rs1]
  rw [hrs1] at s1; have h2 := hinst.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
  rw [entry_of_pos (compileLStackBlock_pos _)] at h2
  obtain ⟨t2, ht2, M2, hM2, s2⟩ := sbMulTo_exec 1 (by decide : q4 ≠ q5) h2 rs1 rfl M1 hM1 R₀
  let rs2 := mkRegs12 x.reverse [] y.reverse [] [] (List.replicate x.length true) w6 [] [] [] [] []
  have hrs2 : ∀ a b, (rs1.set 4 []).set 5
      (List.replicate (1 * (rs1[q4.val]'a).length) true ++ rs1[q5.val]'b) = rs2 := fun _ _ => by
    change (rs1.set 4 []).set 5 (List.replicate (1 * x.reverse.length) true ++ []) = rs2; simp [rs1, rs2]
  rw [hrs2] at s2; have h3 := hinst.seq_right.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
  rw [entry_of_pos (compileLStackBlock_pos _)] at h3
  obtain ⟨t3, ht3, M3, hM3, s3⟩ := sbRevPushRight_exec q2 h3 rs2 rfl M2 hM2 R₀
  have hrevY : ∀ a, (rs2[q2.val]'a).reverse = y := fun _ => List.reverse_reverse y; rw [hrevY] at s3
  let rs3 := mkRegs12 x.reverse [] [] [] [] (List.replicate x.length true) w6 [] [] [] [] []
  have hrs3 : rs2.set 2 [] = rs3 := rfl; rw [hrs3] at s3
  have h4 := hinst.seq_right.seq_right.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
  rw [entry_of_pos (compileLStackBlock_pos _)] at h4
  obtain ⟨t4, ht4, M4, hM4, s4⟩ := sbRevPushRight_exec q0 h4 rs3 rfl M3 hM3 (y.map some ++ R₀)
  have hrevX : ∀ a, (rs3[q0.val]'a).reverse = x := fun _ => List.reverse_reverse x; rw [hrevX] at s4
  let rs4 := mkRegs12 [] [] [] [] [] (List.replicate x.length true) w6 [] [] [] [] []
  have hrs4 : rs3.set 0 [] = rs4 := rfl; rw [hrs4] at s4
  have h5 := hinst.seq_right.seq_right.seq_right.seq_right.seq_left
    (Or.inr (compileLStackBlock_pos _))
  rw [entry_of_pos (compileLStackBlock_pos _)] at h5
  obtain ⟨t5, ht5, M5, hM5, s5⟩ := lstack_pushRight_exec false h5 rs4 rfl M4 hM4
    (x.map some ++ (y.map some ++ R₀))
  obtain ⟨t6, ht6, M6, hM6, s6⟩ := sbRevPushRight_exec q5
    hinst.seq_right.seq_right.seq_right.seq_right.seq_right rs4 rfl M5 hM5
    (some false :: (x.map some ++ (y.map some ++ R₀)))
  have hrevU : ∀ a, (rs4[q5.val]'a).reverse = List.replicate x.length true := fun _ =>
    List.reverse_replicate
  rw [hrevU] at s6; have hrs5 : rs4.set 5 [] = mkRegs12 [] [] [] [] [] [] w6 [] [] [] [] [] := rfl; rw [hrs5] at s6
  have hR_eq : (List.replicate x.length true).map some ++
      (some false :: (x.map some ++ (y.map some ++ R₀))) =
      (pairWord x y).map some ++ R₀ := by
    simp [pairWord, PNP.SATCertificate.unary, List.map_append, List.append_assoc]
  rw [hR_eq] at s6
  refine ⟨t1 + (t2 + (t3 + (t4 + (t5 + t6)))), ?_, M6, hM6,
    execComp s1 (execComp s2 (execComp s3 (execComp s4 (execComp s5 s6))))⟩
  change t1 + (t2 + (t3 + (t4 + (t5 + t6)))) ≤ 100000 * N ^ 2
  have hT0 : regsTotalLen rs0 ≤ 5 * N := by rw [mkRegs12_totalLen]; simp; dsimp only [N]; omega
  have hT1 : regsTotalLen rs1 ≤ 6 * N := by rw [mkRegs12_totalLen]; simp; dsimp only [N]; omega
  have hT2 : regsTotalLen rs2 ≤ 6 * N := by rw [mkRegs12_totalLen]; simp; dsimp only [N]; omega
  have hT3 : regsTotalLen rs3 ≤ 5 * N := by rw [mkRegs12_totalLen]; simp; dsimp only [N]; omega
  have hT4 : regsTotalLen rs4 ≤ 4 * N := by rw [mkRegs12_totalLen]; simp; dsimp only [N]; omega
  have hl0 : ∀ a, (rs0[q0.val]'a).length = x.length := fun _ => List.length_reverse
  have hl1 : ∀ a, (rs1[q4.val]'a).length = x.length := fun _ => List.length_reverse
  have hl2 : ∀ a, (rs2[q2.val]'a).length = y.length := fun _ => List.length_reverse
  have hl3 : ∀ a, (rs3[q0.val]'a).length = x.length := fun _ => List.length_reverse
  have hl4 : ∀ a, (rs4[q5.val]'a).length = x.length := fun _ => List.length_replicate
  rw [hl0] at ht1; rw [hl1] at ht2; rw [hl2] at ht3; rw [hl3] at ht4; rw [hl4] at ht6
  have hxN : x.length ≤ N := by dsimp only [N]; omega
  have hyN : y.length ≤ N := le_trans hy_le hxN
  clear * - ht1 ht2 ht3 ht4 ht5 ht6 hT0 hT1 hT2 hT3 hT4 hxN hyN hN10 hN2; nlinarith
private theorem sbSeq2_parts {k m : Nat} (hm : 0 < m)
    {B : LStackBlock k 2} {C₀ C₁ : LStackBlock k m} {p : Program} {base : Nat} {exits : Fin m → Nat}
    (hinst : Installed (compileLStackBlock (sbSeq2 hm B C₀ C₁)) p base exits) :
    Installed (compileLStackBlock B) p base
      (exits2 (base + (compileLStackBlock B).len)
        (base + (compileLStackBlock B).len + (compileLStackBlock C₀).len)) ∧
    Installed (compileLStackBlock C₀) p (base + (compileLStackBlock B).len) exits ∧
    Installed (compileLStackBlock C₁) p
      (base + (compileLStackBlock B).len + (compileLStackBlock C₀).len) exits := by
  dsimp only [sbSeq2] at hinst; obtain ⟨hBr, h0, h1, _⟩ := lstack_seq3_parts hm hinst
  have hB := lstack_retarget_exec B (fun i => if i.val = 0 then (0 : Fin 3) else 1) hBr
  have hlen : (compileLStackBlock
      (.retarget B (fun i : Fin 2 => if i.val = 0 then (0 : Fin 3) else 1))).len =
      (compileLStackBlock B).len := by simp [compileLStackBlock, Block.retarget_len]
  rw [hlen] at hB h0 h1
  have hfn : (fun i : Fin 2 =>
      exits3 (base + (compileLStackBlock B).len)
        (base + (compileLStackBlock B).len + (compileLStackBlock C₀).len)
        (base + (compileLStackBlock B).len + (compileLStackBlock C₀).len +
          (compileLStackBlock C₁).len)
        (if i.val = 0 then (0 : Fin 3) else 1)) =
      exits2 (base + (compileLStackBlock B).len)
        (base + (compileLStackBlock B).len + (compileLStackBlock C₀).len) := by
    funext i; fin_cases i <;> rfl
  exact ⟨hfn ▸ hB, h0, h1⟩
private theorem regs_elem_le_total :
    ∀ (regs : List Word) {i : Nat} (hi : i < regs.length), regs[i].length ≤ regsTotalLen regs
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | w :: ws, 0, _ => by simp [regsTotalLen]
  | w :: ws, i + 1, hi => by
      have ih := regs_elem_le_total ws (Nat.lt_of_succ_lt_succ hi)
      simp only [List.getElem_cons_succ, regsTotalLen]; omega
private def afsFrontLStack (tailPack : LStackBlock 12 1) : LStackBlock 12 2 :=
  .seq (readDelimXBlock q0 q1)
    (.seq (sbCopy q0 q1 q9)
      (sbSeq2 (by decide) (sbBoundedReadInput q1 q2 q9)
        (.seq (sbClear q1) (.seq tailPack (.jump 1)))
        (.jump 0)))
private def afsFrontProg (tailPack : LStackBlock 12 1) (pSub : Program) : Program :=
  let B_tr : Block 2 := (Block.atom 1).seq (initEmptyRegs12.seq (compileLStackBlock (afsFrontLStack tailPack)))
  (B_tr.seq2 (Block.haltBool false)
    ((wipeLeftAndEnterHead 23).seq (tailCallBlock pSub))).toProgram
private theorem afsVerifier_accepts_iff_truncated (T : Nat → Nat) (x : Word) : (afsVerifier T).accepts x ↔
      ∃ y : Word, (decide (y.length ≤ x.length) && (afsVerifier T).check x y) = true := by
  unfold PNP.MW18EasyWitnessForNPAndNQPCore.NDVerifier.accepts
  constructor
  · rintro ⟨y, hyl, hchk⟩
    refine ⟨y, Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_, hchk⟩⟩
    unfold afsVerifier at hyl; dsimp only at hyl; omega
  · rintro ⟨y, hand⟩
    obtain ⟨_, hchk⟩ := Bool.and_eq_true_iff.mp hand; unfold afsVerifier at hchk ⊢; dsimp only at hchk ⊢
    split at hchk
    · simp at hchk
    · split at hchk
      · rename_i hgm
        simp only [hgm, ↓reduceIte]
        split at hchk
        · simp at hchk
        · rename_i hz
          simp only [hz]
          split at hchk
          · rename_i hone
            simp only [hone, ↓reduceIte]; exact ⟨List.replicate (x.length / 10) false, List.length_replicate, rfl⟩
          · rename_i hone
            simp only [hone]; exact ⟨y, (of_decide_eq_true hchk).1, hchk⟩
      · simp at hchk
/-- Master physical `InClockedNTIME` compiler for `afsLang T` via `afsFrontProg`. -/
private theorem afsFrontProg_inClockedNTIME {T T_out : Nat → Nat}
    (tailPack : LStackBlock 12 1) (pktFn : Word → Word → Word)
    (pSub : Program) (hpSub_pos : 0 < pSub.length) (tPack tSub : Nat → Nat)
    (hPack : ∀ {p : Program} {base : Nat} {exits : Fin 1 → Nat},
      Installed (compileLStackBlock tailPack) p base exits →
      ∀ (x y : Word) (M : Nat), y.length ≤ x.length → 2 ≤ M →
        ∃ t ≤ tPack x.length, ∃ M' ≥ 2,
          Executes (step p)
            (base, stLeftTape (mkRegs12 x.reverse [] y.reverse [] [] [] [] [] [] [] [] []) M []) t
            (exits 0, stLeftTape (List.replicate 12 []) M' ((pktFn x y).map some)))
    (hSub : ∀ x y : Word, y.length ≤ x.length →
      BinaryMachine.evaluate pSub (pktFn x y) (tSub x.length) =
        some ((afsVerifier T).check x y))
    (hBudget : ∀ n : Nat,
      100000 * (n + 10) ^ 2 + tPack n + tSub n + 100 ≤ T_out n) :
    InClockedNTIME T_out (afsLang T) := by
  let prog := afsFrontProg tailPack pSub
  have hrun : ∀ x y : Word,
      BinaryMachine.evaluate prog (bmPairWord x y) (T_out x.length) =
        some (decide (y.length ≤ x.length) && (afsVerifier T).check x y) := by
    intro x y
    let B_tr : Block 2 := (Block.atom 1).seq (initEmptyRegs12.seq (compileLStackBlock (afsFrontLStack tailPack)))
    let B_pass : Block 0 := (wipeLeftAndEnterHead 23).seq (tailCallBlock pSub)
    have hH0_pos : 0 < (Block.haltBool false).len := by rw [Block.haltBool_len]; decide
    have hPass_pos : 0 < B_pass.len := by
      dsimp only [B_pass]; rw [Block.seq_len]
      have : 0 < (wipeLeftAndEnterHead 23).len := by decide
      omega
    have hfull : Installed (B_tr.seq2 (Block.haltBool false) B_pass) prog 0 Fin.elim0 := Installed.toProgram _
    obtain ⟨hTr, hRej, hPass⟩ := hfull.seq2_parts (Or.inr hH0_pos) (Or.inr hPass_pos)
    rw [entry_of_pos hH0_pos, entry_of_pos hPass_pos] at hTr
    have hInit_pos :
        0 < (initEmptyRegs12.seq (compileLStackBlock (afsFrontLStack tailPack))).len := by
      rw [Block.seq_len]; exact lt_of_lt_of_le initEmptyRegs12_pos (Nat.le_add_right _ _)
    have hAtom1 := hTr.seq_left (Or.inr hInit_pos)
    have hInit := hTr.seq_right.seq_left (Or.inr (compileLStackBlock_pos _)); have hFront := hTr.seq_right.seq_right
    have s0 : Executes (step prog) (initial (bmPairWord x y)) 1
        (0 + (Block.atom 1).len, ([], none, (bmPairWord x y).map some)) := by
      have ha : action 1 (initial (bmPairWord x y)).2 =
          some ([], none, (bmPairWord x y).map some) := by
        cases hw : bmPairWord x y with
        | nil => cases x <;> simp [bmPairWord, encodeDelimX] at hw
        | cons _ _ => rfl
      have s := Block.atom_exec hAtom1 ha; rwa [exits1_app, entry_of_pos hInit_pos] at s
    have s1 := initEmptyRegs12_exec hInit ((bmPairWord x y).map some)
    rw [exits1_app, entry_of_pos (compileLStackBlock_pos _)] at s1
    have hRd := hFront.seq_left (Or.inr (compileLStackBlock_pos _))
    rw [entry_of_pos (compileLStackBlock_pos _)] at hRd; let rs0_emp : List Word := List.replicate 12 []
    obtain ⟨tR, htR, M1, hM1, sR⟩ := readDelimXBlock_exec (by decide : q0 ≠ q1)
      hRd rs0_emp rfl rfl 2 (le_refl 2) x y
    let rs1 := mkRegs12 x.reverse [] [] [] [] [] [] [] [] [] [] []
    have hrs1 : ∀ a, rs0_emp.set 0 (x.reverse ++ rs0_emp[q0.val]'a) = rs1 := fun _ => by
      change rs0_emp.set 0 (x.reverse ++ []) = rs1; simp [rs0_emp, rs1]
    rw [hrs1] at sR; have hCp := hFront.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
    rw [entry_of_pos (compileLStackBlock_pos _)] at hCp
    obtain ⟨tCp, htCp, M2, hM2, sCp⟩ := sbCopy_exec (by decide : q0 ≠ q1) (by decide : q0 ≠ q9)
      (by decide : q1 ≠ q9) hCp rs1 rfl rfl M1 hM1 (y.map some)
    let rs2 := mkRegs12 x.reverse x.reverse [] [] [] [] [] [] [] [] [] []
    have hrs2 : ∀ a b, rs1.set 1 (rs1[q0.val]'a ++ rs1[q1.val]'b) = rs2 := fun _ _ => by
      change rs1.set 1 (x.reverse ++ []) = rs2; simp [rs1, rs2]
    rw [hrs2] at sCp
    obtain ⟨hBnd, hB0, hB1⟩ := sbSeq2_parts (by decide : 0 < 2) hFront.seq_right.seq_right
    obtain ⟨tB, htB, regsB, hlenB, htotB, hpresB, M3, hM3, hLe, hGt⟩ :=
      sbBoundedReadInput_exec (by decide : q1 ≠ q2) (by decide : q1 ≠ q9) (by decide : q2 ≠ q9)
        hBnd rs2 rfl rfl rfl M2 hM2 y
    have hq1_len : ∀ a, (rs2[q1.val]'a).length = x.length := fun _ => List.length_reverse
    rw [hq1_len] at htB hLe hGt; let N := x.length + 10
    have hN10 : 10 ≤ N := by dsimp only [N]; omega
    have hN2 : N ^ 2 = N * N := Nat.pow_two N
    have hT_rs1 : regsTotalLen rs1 = x.length := by rw [mkRegs12_totalLen]; simp
    have hT_rs2 : regsTotalLen rs2 = 2 * x.length := by rw [mkRegs12_totalLen]; simp; omega
    have hpre_bd : 1 + 62 + tR + tCp + tB ≤ 50000 * N ^ 2 := by
      have hT0 : regsTotalLen rs0_emp = 0 := rfl
      have hl1 : ∀ a, (rs1[q0.val]'a).length = x.length := fun _ => List.length_reverse
      rw [hT0] at htR; rw [hT_rs1, hl1] at htCp; rw [hT_rs2] at htB
      have hxN : x.length ≤ N := by dsimp only [N]; omega
      clear * - htR htCp htB hxN hN10 hN2; nlinarith
    have hBud := hBudget x.length
    by_cases hxy : y.length ≤ x.length
    · simp only [hxy, decide_true, Bool.true_and]
      obtain ⟨hBy, hB9, sB⟩ := hLe hxy; have hCl := hB0.seq_left (Or.inr (compileLStackBlock_pos _))
      rw [entry_of_pos (compileLStackBlock_pos _)] at hCl
      obtain ⟨tCl, htCl, M4, hM4, sCl⟩ := sbClear_exec q1 hCl regsB hlenB M3 hM3 []
      have hregs_clean : regsB.set 1 [] =
          mkRegs12 x.reverse [] y.reverse [] [] [] [] [] [] [] [] [] := by
        let rSet := regsB.set 1 []; let rTgt := mkRegs12 x.reverse [] y.reverse [] [] [] [] [] [] [] [] []
        change rSet = rTgt; apply List.ext_getElem (by simp [rSet, rTgt, hlenB]); intro i hi1 hi2
        have hget : rSet[i]? = rTgt[i]? := by
          have hi12 : i < 12 := by simpa [rSet, hlenB] using hi1
          dsimp only [rSet, rTgt]
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
            i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 by omega) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rw [List.getElem?_set_ne (by decide),
              hpresB ⟨0, by decide⟩ (by decide) (by decide) (by decide)]; rfl
          · rw [List.getElem?_set_self (by simp [hlenB])]; rfl
          · rw [List.getElem?_set_ne (by decide), hBy]; rfl
          · rw [List.getElem?_set_ne (by decide),
              hpresB ⟨3, by decide⟩ (by decide) (by decide) (by decide)]; rfl
          · rw [List.getElem?_set_ne (by decide),
              hpresB ⟨4, by decide⟩ (by decide) (by decide) (by decide)]; rfl
          · rw [List.getElem?_set_ne (by decide),
              hpresB ⟨5, by decide⟩ (by decide) (by decide) (by decide)]; rfl
          · rw [List.getElem?_set_ne (by decide),
              hpresB ⟨6, by decide⟩ (by decide) (by decide) (by decide)]; rfl
          · rw [List.getElem?_set_ne (by decide),
              hpresB ⟨7, by decide⟩ (by decide) (by decide) (by decide)]; rfl
          · rw [List.getElem?_set_ne (by decide),
              hpresB ⟨8, by decide⟩ (by decide) (by decide) (by decide)]; rfl
          · rw [List.getElem?_set_ne (by decide), hB9]; rfl
          · rw [List.getElem?_set_ne (by decide),
              hpresB ⟨10, by decide⟩ (by decide) (by decide) (by decide)]; rfl
          · rw [List.getElem?_set_ne (by decide),
              hpresB ⟨11, by decide⟩ (by decide) (by decide) (by decide)]; rfl
        rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hget; exact Option.some.inj hget
      rw [hregs_clean] at sCl; have hPk := hB0.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
      rw [entry_of_pos (compileLStackBlock_pos _)] at hPk
      obtain ⟨tPk, htPk, M5, hM5, sPk⟩ := hPack hPk x y M4 hxy hM4
      have sJ1 := lstack_jump_exec (k := 12) (m := 2) 1 hB0.seq_right.seq_right
        (stLeftTape (List.replicate 12 []) M5 ((pktFn x y).map some))
      simp only [exits2_one] at sJ1; have hWipe := hPass.seq_left (Or.inr hpSub_pos); have hTail := hPass.seq_right
      have hst_len : (stEncodeLeft (stWords (List.replicate 12 []))).length = 23 := by decide
      have sW := wipeLeftAndEnterHead_exec 23 hWipe (stEncodeLeft (stWords (List.replicate 12 [])))
        hst_len M5 (pktFn x y)
      rw [entry_of_pos (B := wipeLeftAndEnterHead 23) (by decide), exits1_app,
        entry_of_pos (B := tailCallBlock pSub) hpSub_pos] at sW
      obtain ⟨tS, htS, fin, sSub, hhoSub⟩ := tailCallBlock_exec hTail (hSub x y hxy)
      have hall := execComp s0 (execComp s1 (execComp sR (execComp sCp (execComp sB
        (execComp sCl (execComp sPk (execComp sJ1 (execComp sW sSub))))))))
      have htCl_bd : tCl ≤ 50000 * N ^ 2 := by
        rw [hT_rs2] at htotB
        have hxN : x.length ≤ N := by dsimp only [N]; omega
        have hlB : (regsB[q1.val]'(by simp [hlenB])).length ≤ 3 * N :=
          le_trans (regs_elem_le_total regsB (by simp [hlenB])) (by omega)
        clear * - htCl htotB hlB hxN hN10 hN2; nlinarith
      have htot_bd : 1 + (62 + (tR + (tCp + (tB + (tCl + (tPk + (1 + (3 * 23 + 1 + tS)))))))) ≤
          T_out x.length := by
        dsimp only [N] at hpre_bd htCl_bd; clear * - hpre_bd htCl_bd htPk htS hBud; linarith
      exact evaluate_of_executes_halt htot_bd hall hhoSub
    · simp only [hxy, decide_false, Bool.false_and]
      obtain ⟨R', sB⟩ := hGt (Nat.lt_of_not_le hxy)
      have sJ0 := lstack_jump_exec (k := 12) (m := 2) 0 hB1 (stLeftTape regsB M3 R')
      simp only [exits2_zero] at sJ0; have hH := Block.haltBool_exec false hRej (stLeftTape regsB M3 R')
      have hall := execComp s0 (execComp s1 (execComp sR (execComp sCp (execComp sB
        (execComp sJ0 hH.1)))))
      have htot_bd : 1 + (62 + (tR + (tCp + (tB + (1 + 1))))) ≤ T_out x.length := by
        dsimp only [N] at hpre_bd; clear * - hpre_bd hBud; linarith
      exact evaluate_of_executes_halt htot_bd hall hH.2
  refine ⟨{ code := Encodable.encode prog
            pad := 0
            halts := fun x y => by
              rw [BinaryMachine.evalCode_encode, Nat.add_zero, hrun x y]; rfl },
    fun x => ?_⟩
  rw [afsVerifier_decides T x, afsVerifier_accepts_iff_truncated,
    ClockedNDVerifier.accepts_iff_unbounded]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, by simpa only [BinaryMachine.evalCode_encode, Nat.add_zero, hrun x y,
      Option.some.injEq] using hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, by simpa only [BinaryMachine.evalCode_encode, Nat.add_zero, hrun x y,
      Option.some.injEq] using hy⟩
/-- **`afsLang (polyBound c d) ∈ InClockedNP` (`afsLang_poly_inClockedNP`):**
For every polynomial clock `polyBound c d` with `1 ≤ c`, `afsLang (polyBound c d)` is decided by
an explicit physical `ClockedNDVerifier` in polynomial time (`InClockedNP`). -/
theorem afsLang_poly_inClockedNP {c : Nat} (hc : 1 ≤ c) (d : Nat) : InClockedNP (afsLang (polyBound c d)) := by
  obtain ⟨pSub, cP, dP, hpSub⟩ := (PNP.PolyTimeTransducerBridge.inBM_P_iff_satInP _).mp
    ((PNP.PolyTimeTransducerBridge.inBM_P_iff_corePolyTimeFn_singleton _).mpr
      (core_afsPolyChecker c d))
  have hpSub_pos : 0 < pSub.length := evaluate_some_program_pos (hpSub []); let D_out := max dP 2
  let C_out := 20000000 + cP * 6 ^ dP + 100
  refine ⟨C_out, D_out, afsFrontProg_inClockedNTIME packPairXYBlock pairWord pSub hpSub_pos
    (fun n => 100000 * (n + 10) ^ 2) (fun n => (cP * 6 ^ dP) * (n + 1) ^ D_out)
    (fun hPk x y M hxy hM => by
      obtain ⟨t, ht, M', hM', s⟩ := packPairXYBlock_exec hPk x y [] (by simp) hxy M hM []
      rw [List.append_nil] at s; exact ⟨t, ht, M', hM', s⟩)
    (fun x y hxy => by
      have hxy_len : (pairWord x y).length + 1 ≤ 6 * (x.length + 1) := by
        rw [pairWord_length]; omega
      have hle : cP * ((pairWord x y).length + 1) ^ dP ≤ (cP * 6 ^ dP) * (x.length + 1) ^ D_out := by
        calc cP * ((pairWord x y).length + 1) ^ dP
            ≤ cP * (6 * (x.length + 1)) ^ dP :=
              Nat.mul_le_mul_left cP (Nat.pow_le_pow_left hxy_len dP)
          _ = (cP * 6 ^ dP) * (x.length + 1) ^ dP := by rw [Nat.mul_pow]; ring
          _ ≤ (cP * 6 ^ dP) * (x.length + 1) ^ D_out :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left dP 2))
      have hev := evaluate_mono hle (hpSub (pairWord x y)); rwa [afsPolyChecker_spec hc d x y] at hev)
    (fun n => by
      unfold polyBound; dsimp only [C_out]
      have hN : (n + 10) ^ 2 ≤ 100 * (n + 1) ^ D_out := by
        calc (n + 10) ^ 2 ≤ (10 * (n + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ = 100 * (n + 1) ^ 2 := by ring
          _ ≤ 100 * (n + 1) ^ D_out :=
              Nat.mul_le_mul_left 100 (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right dP 2))
      have h1 : 1 ≤ (n + 1) ^ D_out := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hN' := Nat.mul_le_mul_left 100000 hN; have h1' := Nat.mul_le_mul_left 100 h1
      rw [Nat.add_mul, Nat.add_mul]; simp only [Nat.mul_assoc] at hN' ⊢; clear * - hN' h1'; omega)⟩
private def packExpPacketBlock (c d : Nat) : LStackBlock 12 1 :=
  .seq (sbCopy q0 q4 q9)
    (.seq (sbMulTo c q4 q1)
      (.seq (sbPushUnary q1 d)
        (.seq (sbUnaryPow2 q1 q3 q9)
          (.seq (sbRevPushRight q3)
            (.seq (sbCopy q0 q4 q9)
              (.seq (sbMulTo 2 q4 q6)
                (.seq (sbCopy q2 q4 q9)
                  (.seq (sbMulTo 1 q4 q6)
                    (.seq (sbPushUnary q6 1)
                      (.seq packPairXYBlock
                        (.seq (.pushRight false)
                          (sbRevPushRight q6))))))))))))
private theorem packExpPacketBlock_exec (c d : Nat) {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock (packExpPacketBlock c d)) p base exits)
    (x y : Word) (hy_le : y.length ≤ x.length) (M : Nat) (hM : 2 ≤ M) :
    let E := c * x.length + d; let uFuel := List.replicate (2 ^ E) true
    let rs0 := mkRegs12 x.reverse [] y.reverse [] [] [] [] [] [] [] [] []
    ∃ t ≤ (c + d + 4) ^ 2 * 500000 * (x.length + 10) ^ 2 * 2 ^ (2 * E), ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape rs0 M []) t
        (exits 0, stLeftTape (List.replicate 12 []) M'
          ((pairWord (pairWord x y) uFuel).map some)) := by
  dsimp only; let E := c * x.length + d; let uFuel := List.replicate (2 ^ E) true
  let rs0 := mkRegs12 x.reverse [] y.reverse [] [] [] [] [] [] [] [] []; let N := x.length + 10
  have hN10 : 10 ≤ N := by dsimp only [N]; omega
  have hN2 : N ^ 2 = N * N := Nat.pow_two N; have h1 := hinst.seq_left (Or.inr (compileLStackBlock_pos _))
  rw [entry_of_pos (compileLStackBlock_pos _)] at h1
  obtain ⟨t1, ht1, M1, hM1, s1⟩ := sbCopy_exec (by decide : q0 ≠ q4) (by decide : q0 ≠ q9)
    (by decide : q4 ≠ q9) h1 rs0 rfl rfl M hM []
  let rs1 := mkRegs12 x.reverse [] y.reverse [] x.reverse [] [] [] [] [] [] []
  have hrs1 : ∀ a b, rs0.set 4 (rs0[q0.val]'a ++ rs0[q4.val]'b) = rs1 := fun _ _ => by
    change rs0.set 4 (x.reverse ++ []) = rs1; simp [rs0, rs1]
  rw [hrs1] at s1; have h2 := hinst.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
  rw [entry_of_pos (compileLStackBlock_pos _)] at h2
  obtain ⟨t2, ht2, M2, hM2, s2⟩ := sbMulTo_exec c (by decide : q4 ≠ q1) h2 rs1 rfl M1 hM1 []
  let rs2 := mkRegs12 x.reverse (List.replicate (c * x.length) true) y.reverse [] [] [] [] [] [] [] [] []
  have hrs2 : ∀ a b, (rs1.set 4 []).set 1
      (List.replicate (c * (rs1[q4.val]'a).length) true ++ rs1[q1.val]'b) = rs2 := fun _ _ => by
    change (rs1.set 4 []).set 1 (List.replicate (c * x.reverse.length) true ++ []) = rs2; simp [rs1, rs2]
  rw [hrs2] at s2; have h3 := hinst.seq_right.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
  rw [entry_of_pos (compileLStackBlock_pos _)] at h3
  obtain ⟨t3, ht3, M3, hM3, s3⟩ := sbPushUnary_exec q1 d h3 rs2 rfl M2 hM2 []
  let rs3 := mkRegs12 x.reverse (List.replicate E true) y.reverse [] [] [] [] [] [] [] [] []
  have hrs3 : ∀ a, rs2.set 1 (List.replicate d true ++ rs2[q1.val]'a) = rs3 := fun _ => by
    change rs2.set 1 (List.replicate d true ++ List.replicate (c * x.length) true) = rs3
    rw [← List.replicate_add, Nat.add_comm d]; rfl
  rw [hrs3] at s3; have h4 := hinst.seq_right.seq_right.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
  rw [entry_of_pos (compileLStackBlock_pos _)] at h4
  obtain ⟨t4, ht4, M4, hM4, s4⟩ := sbUnaryPow2_exec (by decide : q1 ≠ q3) (by decide : q1 ≠ q9)
    (by decide : q3 ≠ q9) h4 rs3 rfl rfl rfl M3 hM3 []
  have hEl : ∀ a, (rs3[q1.val]'a).length = E := fun _ => List.length_replicate; rw [hEl] at s4 ht4
  let rs4 := mkRegs12 x.reverse [] y.reverse uFuel [] [] [] [] [] [] [] []
  have hrs4 : (rs3.set 1 []).set 3 uFuel = rs4 := rfl; rw [hrs4] at s4
  have h5 := hinst.seq_right.seq_right.seq_right.seq_right.seq_left
    (Or.inr (compileLStackBlock_pos _))
  rw [entry_of_pos (compileLStackBlock_pos _)] at h5
  obtain ⟨t5, ht5, M5, hM5, s5⟩ := sbRevPushRight_exec q3 h5 rs4 rfl M4 hM4 []
  have hrevF : ∀ a, (rs4[q3.val]'a).reverse = uFuel := fun _ => List.reverse_replicate
  rw [hrevF, List.append_nil] at s5; have hrs5 : rs4.set 3 [] = rs0 := rfl; rw [hrs5] at s5
  have hr5 := hinst.seq_right.seq_right.seq_right.seq_right.seq_right
  have h6 := hr5.seq_left (Or.inr (compileLStackBlock_pos _)); rw [entry_of_pos (compileLStackBlock_pos _)] at h6
  obtain ⟨t6, ht6, M6, hM6, s6⟩ := sbCopy_exec (by decide : q0 ≠ q4) (by decide : q0 ≠ q9)
    (by decide : q4 ≠ q9) h6 rs0 rfl rfl M5 hM5 (uFuel.map some)
  rw [hrs1] at s6; have h7 := hr5.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
  rw [entry_of_pos (compileLStackBlock_pos _)] at h7
  obtain ⟨t7, ht7, M7, hM7, s7⟩ := sbMulTo_exec 2 (by decide : q4 ≠ q6) h7 rs1 rfl M6 hM6
    (uFuel.map some)
  let rs7 := mkRegs12 x.reverse [] y.reverse [] [] [] (List.replicate (2 * x.length) true)
    [] [] [] [] []
  have hrs7 : ∀ a b, (rs1.set 4 []).set 6
      (List.replicate (2 * (rs1[q4.val]'a).length) true ++ rs1[q6.val]'b) = rs7 := fun _ _ => by
    change (rs1.set 4 []).set 6 (List.replicate (2 * x.reverse.length) true ++ []) = rs7; simp [rs1, rs7]
  rw [hrs7] at s7; have h8 := hr5.seq_right.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
  rw [entry_of_pos (compileLStackBlock_pos _)] at h8
  obtain ⟨t8, ht8, M8, hM8, s8⟩ := sbCopy_exec (by decide : q2 ≠ q4) (by decide : q2 ≠ q9)
    (by decide : q4 ≠ q9) h8 rs7 rfl rfl M7 hM7 (uFuel.map some)
  let rs8 := mkRegs12 x.reverse [] y.reverse [] y.reverse [] (List.replicate (2 * x.length) true)
    [] [] [] [] []
  have hrs8 : ∀ a b, rs7.set 4 (rs7[q2.val]'a ++ rs7[q4.val]'b) = rs8 := fun _ _ => by
    change rs7.set 4 (y.reverse ++ []) = rs8; simp [rs7, rs8]
  rw [hrs8] at s8; have h9 := hr5.seq_right.seq_right.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
  rw [entry_of_pos (compileLStackBlock_pos _)] at h9
  obtain ⟨t9, ht9, M9, hM9, s9⟩ := sbMulTo_exec 1 (by decide : q4 ≠ q6) h9 rs8 rfl M8 hM8
    (uFuel.map some)
  let rs9 := mkRegs12 x.reverse [] y.reverse [] [] []
    (List.replicate (y.length + 2 * x.length) true) [] [] [] [] []
  have hrs9 : ∀ a b, (rs8.set 4 []).set 6
      (List.replicate (1 * (rs8[q4.val]'a).length) true ++ rs8[q6.val]'b) = rs9 := fun _ _ => by
    change (rs8.set 4 []).set 6
      (List.replicate (1 * y.reverse.length) true ++ List.replicate (2 * x.length) true) = rs9
    rw [Nat.one_mul, List.length_reverse, ← List.replicate_add]; rfl
  rw [hrs9] at s9
  have h10 := hr5.seq_right.seq_right.seq_right.seq_right.seq_left
    (Or.inr (compileLStackBlock_pos _))
  rw [entry_of_pos (compileLStackBlock_pos _)] at h10
  obtain ⟨t10, ht10, M10, hM10, s10⟩ := sbPushUnary_exec q6 1 h10 rs9 rfl M9 hM9 (uFuel.map some)
  let w6 := List.replicate (2 * x.length + y.length + 1) true
  let rs10 := mkRegs12 x.reverse [] y.reverse [] [] [] w6 [] [] [] [] []
  have hrs10 : ∀ a, rs9.set 6 (List.replicate 1 true ++ rs9[q6.val]'a) = rs10 := fun _ => by
    change rs9.set 6 (List.replicate 1 true ++ List.replicate (y.length + 2 * x.length) true) = rs10
    rw [← List.replicate_add, show 1 + (y.length + 2 * x.length) = 2 * x.length + y.length + 1 by omega]
    rfl
  rw [hrs10] at s10
  have h11 := hr5.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left
    (Or.inr (compileLStackBlock_pos _))
  rw [entry_of_pos (compileLStackBlock_pos _)] at h11
  obtain ⟨t11, ht11, M11, hM11, s11⟩ := packPairXYBlock_exec h11 x y w6
    (by simp [w6]; omega) hy_le M10 hM10 (uFuel.map some)
  let rs11 := mkRegs12 [] [] [] [] [] [] w6 [] [] [] [] []
  have h12 := hr5.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left
    (Or.inr (compileLStackBlock_pos _))
  rw [entry_of_pos (compileLStackBlock_pos _)] at h12
  obtain ⟨t12, ht12, M12, hM12, s12⟩ := lstack_pushRight_exec false h12 rs11 rfl M11 hM11
    ((pairWord x y).map some ++ uFuel.map some)
  obtain ⟨t13, ht13, M13, hM13, s13⟩ := sbRevPushRight_exec q6
    hr5.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
    rs11 rfl M12 hM12 (some false :: ((pairWord x y).map some ++ uFuel.map some))
  have hrev6 : ∀ a, (rs11[q6.val]'a).reverse = w6 := fun _ => List.reverse_replicate; rw [hrev6] at s13
  have hrsEmpty : rs11.set 6 [] = List.replicate 12 [] := rfl; rw [hrsEmpty] at s13
  have hR_fin : w6.map some ++ (some false :: ((pairWord x y).map some ++ uFuel.map some)) =
      (pairWord (pairWord x y) uFuel).map some := by
    have hpw_len : (pairWord x y).length = 2 * x.length + y.length + 1 := pairWord_length x y; dsimp only [w6]
    rw [← hpw_len]; simp [pairWord, PNP.SATCertificate.unary, List.map_append, List.append_assoc]
  rw [hR_fin] at s13
  refine ⟨t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + (t8 + (t9 + (t10 + (t11 + (t12 + t13))))))))))),
    ?_, M13, hM13, execComp s1 (execComp s2 (execComp s3 (execComp s4 (execComp s5
      (execComp s6 (execComp s7 (execComp s8 (execComp s9 (execComp s10
        (execComp s11 (execComp s12 s13)))))))))))⟩
  let K := c + d + 4; change _ ≤ K ^ 2 * 500000 * N ^ 2 * 2 ^ (2 * E)
  have hK4 : 4 ≤ K := by dsimp only [K]; omega
  have hK2 : K ^ 2 = K * K := Nat.pow_two K; have h2E_pos : 1 ≤ 2 ^ E := Nat.one_le_two_pow
  have h22E_pos : 1 ≤ 2 ^ (2 * E) := Nat.one_le_two_pow
  have h2E_sq : 2 ^ E * 2 ^ E = 2 ^ (2 * E) := by
    rw [← Nat.pow_add, show E + E = 2 * E by omega]
  have h2E_le : 2 ^ E ≤ 2 ^ (2 * E) := Nat.pow_le_pow_right (by decide) (by omega)
  have hxN : x.length ≤ N := by dsimp only [N]; omega
  have hyN : y.length ≤ N := le_trans hy_le hxN
  have hcK : c ≤ K := by dsimp only [K]; omega
  have hdK : d ≤ K := by dsimp only [K]; omega
  have hcx_le : c * x.length ≤ (c + 1) * x.length := Nat.mul_le_mul_right _ (Nat.le_succ c)
  have hE_le : E + 1 ≤ K * N := by
    calc c * x.length + d + 1
        = c * x.length + (d + 1) := Nat.add_assoc _ _ _
      _ ≤ c * N + (d + 4) * 1 := Nat.add_le_add (Nat.mul_le_mul_left c hxN) (by omega)
      _ ≤ c * N + (d + 4) * N := Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
      _ = K * N := by dsimp only [K]; ring
  have hT0 : regsTotalLen rs0 ≤ 2 * N := by rw [mkRegs12_totalLen]; simp; dsimp only [N]; omega
  have hT1 : regsTotalLen rs1 ≤ 3 * N := by rw [mkRegs12_totalLen]; simp; dsimp only [N]; omega
  have hT2 : regsTotalLen rs2 ≤ K * N := by
    rw [mkRegs12_totalLen]; simp
    calc x.length + c * x.length + y.length
        ≤ 2 * N + c * N := by have := Nat.mul_le_mul_left c hxN; omega
      _ ≤ (d + 4) * N + c * N := Nat.add_le_add_right (Nat.mul_le_mul_right N (by omega)) _
      _ = K * N := by dsimp only [K]; ring
  have hT3 : regsTotalLen rs3 ≤ 2 * (K * N) := by
    rw [mkRegs12_totalLen]; simp; have : 2 * N ≤ K * N := Nat.mul_le_mul_right N (by omega); omega
  have hT4 : regsTotalLen rs4 ≤ 2 * N + 2 ^ E := by
    rw [mkRegs12_totalLen]; simp [uFuel]; omega
  have hT7 : regsTotalLen rs7 ≤ 4 * N := by rw [mkRegs12_totalLen]; simp; omega
  have hT8 : regsTotalLen rs8 ≤ 5 * N := by rw [mkRegs12_totalLen]; simp; omega
  have hT9 : regsTotalLen rs9 ≤ 5 * N := by rw [mkRegs12_totalLen]; simp; omega
  have hT11 : regsTotalLen rs11 ≤ 4 * N := by rw [mkRegs12_totalLen]; simp [w6]; omega
  have hl0 : ∀ a, (rs0[q0.val]'a).length = x.length := fun _ => List.length_reverse
  have hl1 : ∀ a, (rs1[q4.val]'a).length = x.length := fun _ => List.length_reverse
  have hl4 : ∀ a, (rs4[q3.val]'a).length = 2 ^ E := fun _ => List.length_replicate
  have hl7 : ∀ a, (rs7[q2.val]'a).length = y.length := fun _ => List.length_reverse
  have hl8 : ∀ a, (rs8[q4.val]'a).length = y.length := fun _ => List.length_reverse
  have hl11 : ∀ a, (rs11[q6.val]'a).length = 2 * x.length + y.length + 1 := fun _ => List.length_replicate
  rw [hl0] at ht1 ht6; rw [hl1] at ht2 ht7; rw [hl4] at ht5; rw [hl7] at ht8; rw [hl8] at ht9; rw [hl11] at ht13
  have hKN_ge : 40 ≤ K * N := by
    calc 40 = 4 * 10 := by decide
      _ ≤ K * N := Nat.mul_le_mul hK4 hN10
  have hKN_le_K2N : K * N ≤ K * (K * N) := Nat.le_mul_of_pos_left (K * N) (by omega)
  have hK2N_le_K2N2 : K * (K * N) ≤ K ^ 2 * N ^ 2 := by
    calc K * (K * N) = K ^ 2 * N * 1 := by ring
      _ ≤ K ^ 2 * N * N := Nat.mul_le_mul_left _ (by omega)
      _ = K ^ 2 * N ^ 2 := by ring
  have hb2 : t2 ≤ K ^ 2 * 50000 * N ^ 2 := by
    have h1 : regsTotalLen rs1 + c * x.length ≤ K * N := by
      calc regsTotalLen rs1 + c * x.length ≤ 3 * N + c * N :=
            Nat.add_le_add hT1 (Nat.mul_le_mul_left c hxN)
        _ ≤ (d + 4) * N + c * N := Nat.add_le_add_right (Nat.mul_le_mul_right N (by omega)) _
        _ = K * N := by dsimp only [K]; ring
    have h2 : c * (5 * (regsTotalLen rs1 + c * x.length) + 10 * 12 + 15) ≤ K * (10 * (K * N)) :=
      Nat.mul_le_mul hcK (by omega)
    have h2' : K * (10 * (K * N)) = 10 * (K * (K * N)) := by ring
    rw [h2'] at h2
    have hK2N_ge : 160 ≤ K * (K * N) := by
      calc 160 = 4 * 40 := by decide
        _ ≤ K * (K * N) := Nat.mul_le_mul hK4 hKN_ge
    have h4 : x.length * (4 * (regsTotalLen rs1 + c * x.length) + 16 * 12 +
        c * (5 * (regsTotalLen rs1 + c * x.length) + 10 * 12 + 15) + 27) ≤
        N * (20 * (K * (K * N))) := by
      apply Nat.mul_le_mul hxN
      clear * - h1 h2 hKN_le_K2N hK2N_ge; omega
    have h5 : 4 * (regsTotalLen rs1 + c * x.length) + 16 * 12 + 26 ≤ 20 * (K * N) + 1000 := by
      clear * - h1; omega
    have h4' : N * (20 * (K * (K * N))) = 20 * (K ^ 2 * N ^ 2) := by ring
    rw [h4'] at h4
    have hK2N2_ge : 1600 ≤ K ^ 2 * N ^ 2 := by
      calc 1600 = 160 * 10 := by decide
        _ ≤ (K * (K * N)) * N := Nat.mul_le_mul hK2N_ge hN10
        _ = K ^ 2 * N ^ 2 := by ring
    have h6 : 20 * (K ^ 2 * N ^ 2) + (20 * (K * N) + 1000) ≤ K ^ 2 * 50000 * N ^ 2 := by
      have hr : K ^ 2 * 50000 * N ^ 2 = 50000 * (K ^ 2 * N ^ 2) := by ring
      rw [hr]; clear * - hKN_le_K2N hK2N_le_K2N2 hK2N2_ge; linarith
    exact le_trans ht2 (le_trans (Nat.add_le_add h4 h5) h6)
  have hb3 : t3 ≤ K ^ 2 * 50000 * N ^ 2 := by
    have h1 : regsTotalLen rs2 + d ≤ 2 * (K * N) := by
      have : K * N + K ≤ 2 * (K * N) := by clear * - hK4 hN10; nlinarith
      omega
    have h1' : 5 * (regsTotalLen rs2 + d) + 10 * 12 + 15 ≤ 10 * (K * N) + 150 := by
      clear * - h1; omega
    have h2 : d * (5 * (regsTotalLen rs2 + d) + 10 * 12 + 15) + 1 ≤
        K * (10 * (K * N) + 150) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul hdK h1') 1
    have h3 : K * (10 * (K * N) + 150) + 1 ≤ K ^ 2 * 50000 * N ^ 2 := by
      have hl : K * (10 * (K * N) + 150) + 1 = 10 * (K * (K * N)) + 150 * K + 1 := by ring
      have hr : K ^ 2 * 50000 * N ^ 2 = 50000 * (K ^ 2 * N ^ 2) := by ring
      have hK_le : K ≤ K * N := Nat.le_mul_of_pos_right K (by omega)
      have hK2N2_ge : 40 ≤ K ^ 2 * N ^ 2 := le_trans hKN_ge (le_trans hKN_le_K2N hK2N_le_K2N2); rw [hl, hr]
      clear * - hK_le hKN_le_K2N hK2N_le_K2N2 hK2N2_ge; linarith
    exact le_trans ht3 (le_trans h2 h3)
  have hb_rest : t1 + t6 + t7 + t8 + t9 + t10 + t11 + t12 + t13 ≤ 200000 * N ^ 2 := by
    have hb1 : t1 ≤ 5000 * N ^ 2 := by clear * - ht1 hT0 hxN hN10 hN2; nlinarith
    have hb6 : t6 ≤ 5000 * N ^ 2 := by clear * - ht6 hT0 hxN hN10 hN2; nlinarith
    have hb7 : t7 ≤ 5000 * N ^ 2 := by clear * - ht7 hT1 hxN hN10 hN2; nlinarith
    have hb8 : t8 ≤ 5000 * N ^ 2 := by clear * - ht8 hT7 hyN hN10 hN2; nlinarith
    have hb9 : t9 ≤ 5000 * N ^ 2 := by clear * - ht9 hT8 hyN hN10 hN2; nlinarith
    have hb10 : t10 ≤ 5000 * N ^ 2 := by clear * - ht10 hT9 hN10 hN2; nlinarith
    have hb12 : t12 ≤ 5000 * N ^ 2 := by clear * - ht12 hT11 hN10 hN2; nlinarith
    have hb13 : t13 ≤ 5000 * N ^ 2 := by clear * - ht13 hT11 hxN hyN hN10 hN2; nlinarith
    have hb11 : t11 ≤ 100000 * N ^ 2 := ht11; clear * - hb1 hb6 hb7 hb8 hb9 hb10 hb11 hb12 hb13; linarith
  let Q := K * N * 2 ^ E
  have hQ_ge40 : 40 ≤ Q := by
    calc 40 = 40 * 1 := rfl
      _ ≤ (K * N) * 2 ^ E := Nat.mul_le_mul hKN_ge h2E_pos
  have hKN_Q : K * N ≤ Q := Nat.le_mul_of_pos_right (K * N) h2E_pos
  have hN_Q : N ≤ Q := le_trans (Nat.le_mul_of_pos_left N (by omega)) hKN_Q
  have h2E_Q : 2 ^ E ≤ Q := by
    calc 2 ^ E = 1 * 2 ^ E := (Nat.one_mul _).symm
      _ ≤ (K * N) * 2 ^ E := Nat.mul_le_mul_right _ (by omega)
  have hQQ_eq : ∀ C : Nat, C * (Q * Q) = K ^ 2 * C * N ^ 2 * 2 ^ (2 * E) := fun C => by
    calc C * (Q * Q) = C * (K ^ 2 * N ^ 2 * (2 ^ E * 2 ^ E)) := by dsimp only [Q]; ring
      _ = K ^ 2 * C * N ^ 2 * 2 ^ (2 * E) := by rw [h2E_sq]; ring
  have hQ_le_QQ : Q ≤ Q * Q := Nat.le_mul_of_pos_left Q (by omega)
  have hb4 : t4 ≤ 100000 * (Q * Q) := by
    have hTpw : regsTotalLen rs3 + 2 ^ E ≤ 2 * (K * N) + 2 ^ E := Nat.add_le_add_right hT3 _
    have h83 : 83 * (regsTotalLen rs3 + 2 ^ E) + 222 * 12 + 347 ≤ 400 * Q := by
      clear * - hTpw hKN_Q h2E_Q hQ_ge40; omega
    have h16 : 16 * (regsTotalLen rs3 + 2 ^ E) + 64 * 12 + 105 ≤ 100 * Q := by
      clear * - hTpw hKN_Q h2E_Q hQ_ge40; omega
    have h9 : 9 * (regsTotalLen rs3 + 2 ^ E) + 26 * 12 + 41 ≤ 50 * Q := by
      clear * - hTpw hKN_Q h2E_Q hQ_ge40; omega
    have hE_KN := hE_le
    have hpart1 : (E + 1) * (2 ^ E * (83 * (regsTotalLen rs3 + 2 ^ E) + 222 * 12 + 347) +
        (16 * (regsTotalLen rs3 + 2 ^ E) + 64 * 12 + 105)) ≤ 500 * (Q * Q) := by
      calc (E + 1) * (2 ^ E * (83 * (regsTotalLen rs3 + 2 ^ E) + 222 * 12 + 347) +
              (16 * (regsTotalLen rs3 + 2 ^ E) + 64 * 12 + 105))
          ≤ (K * N) * (2 ^ E * (400 * Q) + 100 * Q) :=
            Nat.mul_le_mul hE_KN (Nat.add_le_add (Nat.mul_le_mul_left (2 ^ E) h83) h16)
        _ = Q * (400 * Q) + (K * N) * (100 * Q) := by dsimp only [Q]; ring
        _ ≤ Q * (400 * Q) + Q * (100 * Q) :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hKN_Q) _
        _ = 500 * (Q * Q) := by ring
    rw [Nat.add_assoc _ (9 * _) (26 * 12 + 41)] at ht4; have hsum4 := le_trans ht4 (Nat.add_le_add hpart1 h9)
    clear * - hsum4 hQ_le_QQ; omega
  have hb5 : t5 ≤ 50000 * (Q * Q) := by
    have h11 : 11 * regsTotalLen rs4 + 32 * 12 + 41 ≤ 50 * Q := by
      clear * - hT4 hN_Q h2E_Q hQ_ge40; omega
    have h4r : 4 * regsTotalLen rs4 + 16 * 12 + 26 ≤ 50 * Q := by
      clear * - hT4 hN_Q h2E_Q hQ_ge40; omega
    have hpart := le_trans ht5 (Nat.add_le_add (Nat.mul_le_mul h2E_Q h11) h4r)
    have hr : Q * (50 * Q) = 50 * (Q * Q) := by ring
    rw [hr] at hpart; clear * - hpart hQ_le_QQ; omega
  have hb2Q : t2 ≤ 50000 * (Q * Q) := by
    rw [hQQ_eq 50000]; exact le_trans hb2 (Nat.le_mul_of_pos_right _ h22E_pos)
  have hb3Q : t3 ≤ 50000 * (Q * Q) := by
    rw [hQQ_eq 50000]; exact le_trans hb3 (Nat.le_mul_of_pos_right _ h22E_pos)
  have hbrQ : t1 + t6 + t7 + t8 + t9 + t10 + t11 + t12 + t13 ≤ 200000 * (Q * Q) := by
    calc t1 + t6 + t7 + t8 + t9 + t10 + t11 + t12 + t13
        ≤ 200000 * N ^ 2 := hb_rest
      _ = 1 * 200000 * N ^ 2 * 1 := by ring
      _ ≤ K ^ 2 * 200000 * N ^ 2 * 2 ^ (2 * E) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (by rw [hK2]; exact Nat.mul_pos (by omega) (by omega)))) h22E_pos
      _ = 200000 * (Q * Q) := (hQQ_eq 200000).symm
  rw [← hQQ_eq 500000]; clear * - hb2Q hb3Q hbrQ hb4 hb5; omega
/-- **`afsLang (fun n => 2 ^ (c * n + d))` Physical Exponential `InClockedNTIME` Upgrade
(`afsLang_exp_inClockedNTIME`):**
For every linear-exponent clock `T n = 2 ^ (c * n + d)`, there exist constants `c' d' : Nat` such
that `afsLang T ∈ InClockedNTIME (fun n => 2 ^ (c' * n + d'))`. -/
theorem afsLang_exp_inClockedNTIME (c d : Nat) : ∃ c' d' : Nat, InClockedNTIME (fun n => 2 ^ (c' * n + d'))
      (afsLang (fun n => 2 ^ (c * n + d))) := by
  obtain ⟨pCore, cC, dC, hpCore⟩ := (PNP.PolyTimeTransducerBridge.inBM_P_iff_satInP _).mp
    ((PNP.PolyTimeTransducerBridge.inBM_P_iff_corePolyTimeFn_singleton _).mpr core_afsCoreChecker)
  have hpCore_pos : 0 < pCore.length := evaluate_some_program_pos (hpCore []); let M := max dC 2 + 2
  let c' := M * (c + 2)
  let tRaw : Nat → Nat := fun n =>
    100000 * (n + 10) ^ 2 +
      (c + d + 4) ^ 2 * 500000 * (n + 10) ^ 2 * 2 ^ (2 * (c * n + d)) +
      (cC * 16 ^ dC) * (n + 1) ^ dC * 2 ^ (dC * (c * n + d)) + 100
  have hRaw : InClockedNTIME tRaw (afsLang (fun n => 2 ^ (c * n + d))) := by
    refine afsFrontProg_inClockedNTIME (packExpPacketBlock c d)
      (fun x y => pairWord (pairWord x y) (List.replicate (2 ^ (c * x.length + d)) true))
      pCore hpCore_pos
      (fun n => (c + d + 4) ^ 2 * 500000 * (n + 10) ^ 2 * 2 ^ (2 * (c * n + d)))
      (fun n => (cC * 16 ^ dC) * (n + 1) ^ dC * 2 ^ (dC * (c * n + d)))
      (fun hPk x y M0 hxy hM0 => packExpPacketBlock_exec c d hPk x y hxy M0 hM0)
      (fun x y hxy => by
        let E := c * x.length + d; let pkt := pairWord (pairWord x y) (List.replicate (2 ^ E) true)
        have hpkt_len : pkt.length + 1 ≤ 16 * (x.length + 1) * 2 ^ E := by
          have h1 : 1 ≤ 2 ^ E := Nat.one_le_two_pow; dsimp only [pkt]
          simp only [pairWord_length, List.length_replicate]; clear * - hxy h1; nlinarith
        have hle : cC * (pkt.length + 1) ^ dC ≤
            (cC * 16 ^ dC) * (x.length + 1) ^ dC * 2 ^ (dC * E) := by
          calc cC * (pkt.length + 1) ^ dC
              ≤ cC * (16 * (x.length + 1) * 2 ^ E) ^ dC :=
                Nat.mul_le_mul_left cC (Nat.pow_le_pow_left hpkt_len dC)
            _ = (cC * 16 ^ dC) * (x.length + 1) ^ dC * 2 ^ (dC * E) := by
                rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm E dC]; ring
        have hev := evaluate_mono hle (hpCore pkt)
        rwa [afsCoreChecker_spec (fun n => 2 ^ (c * n + d)) x y Nat.one_le_two_pow] at hev)
      (fun _ => le_rfl)
  let C_big := 1000000 + (c + d + 4) ^ 2 * 500000 + cC * 16 ^ dC; let d' := C_big + M * (d + 20)
  refine ⟨c', d', inClockedNTIME_mono_eventually ⟨0, fun n _ => ?_⟩ hRaw⟩
  have hle_2pow : ∀ m : Nat, m ≤ 2 ^ m := fun m => le_of_lt Nat.lt_two_pow_self
  have hN10_pow : (n + 10) ^ 2 ≤ 2 ^ (2 * (n + 10)) := by
    calc (n + 10) ^ 2 ≤ (2 ^ (n + 10)) ^ 2 := Nat.pow_le_pow_left (hle_2pow _) 2
      _ = 2 ^ (2 * (n + 10)) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hn1_pow : (n + 1) ^ dC ≤ 2 ^ (dC * (n + 1)) := by
    calc (n + 1) ^ dC ≤ (2 ^ (n + 1)) ^ dC := Nat.pow_le_pow_left (hle_2pow _) dC
      _ = 2 ^ (dC * (n + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hdC_M : dC ≤ M := le_trans (le_max_left dC 2) (Nat.le_add_right _ 2)
  have h2_M : 2 ≤ M := le_trans (le_max_right dC 2) (Nat.le_add_right _ 2)
  have hterm1 : (n + 10) ^ 2 * 2 ^ (2 * (c * n + d)) ≤ 2 ^ (c' * n + M * (d + 10)) := by
    calc (n + 10) ^ 2 * 2 ^ (2 * (c * n + d))
        ≤ 2 ^ (2 * (n + 10)) * 2 ^ (2 * (c * n + d)) := Nat.mul_le_mul_right _ hN10_pow
      _ = 2 ^ (2 * (n + 10) + 2 * (c * n + d)) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ (c' * n + M * (d + 10)) := by
          apply Nat.pow_le_pow_right (by decide)
          have h1 : 2 * (n + 10) + 2 * (c * n + d) = 2 * ((c + 1) * n) + 2 * (d + 10) := by ring
          have h2 : 2 * ((c + 1) * n) ≤ M * ((c + 2) * n) :=
            Nat.mul_le_mul h2_M (Nat.mul_le_mul_right n (by omega))
          have h3 : 2 * (d + 10) ≤ M * (d + 10) := Nat.mul_le_mul_right _ h2_M
          dsimp only [c']; rw [Nat.mul_assoc]; omega
  have hterm2 : (n + 1) ^ dC * 2 ^ (dC * (c * n + d)) ≤ 2 ^ (c' * n + M * (d + 10)) := by
    calc (n + 1) ^ dC * 2 ^ (dC * (c * n + d))
        ≤ 2 ^ (dC * (n + 1)) * 2 ^ (dC * (c * n + d)) := Nat.mul_le_mul_right _ hn1_pow
      _ = 2 ^ (dC * (n + 1) + dC * (c * n + d)) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ (c' * n + M * (d + 10)) := by
          apply Nat.pow_le_pow_right (by decide)
          have h1 : dC * (n + 1) + dC * (c * n + d) = dC * ((c + 1) * n) + dC * (d + 1) := by ring
          have h2 : dC * ((c + 1) * n) ≤ M * ((c + 2) * n) :=
            Nat.mul_le_mul hdC_M (Nat.mul_le_mul_right n (by omega))
          have h3 : dC * (d + 1) ≤ M * (d + 10) := Nat.mul_le_mul hdC_M (by omega)
          dsimp only [c']; rw [Nat.mul_assoc]; omega
  have hterm0 : (n + 10) ^ 2 ≤ 2 ^ (c' * n + M * (d + 10)) :=
    le_trans (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow) hterm1
  have h1_pow : 1 ≤ 2 ^ (c' * n + M * (d + 10)) := Nat.one_le_two_pow
  have hsum : tRaw n ≤ C_big * 2 ^ (c' * n + M * (d + 10)) := by
    have hs0 := Nat.mul_le_mul_left 100000 hterm0; have hs1 := Nat.mul_le_mul_left ((c + d + 4) ^ 2 * 500000) hterm1
    have hs2 := Nat.mul_le_mul_left (cC * 16 ^ dC) hterm2; have hs3 := Nat.mul_le_mul_left 100 h1_pow
    dsimp only [tRaw, C_big]; rw [Nat.add_mul, Nat.add_mul]; simp only [Nat.mul_assoc] at hs0 hs1 hs2 hs3 ⊢
    clear * - hs0 hs1 hs2 hs3; omega
  calc tRaw n ≤ C_big * 2 ^ (c' * n + M * (d + 10)) := hsum
    _ ≤ 2 ^ C_big * 2 ^ (c' * n + M * (d + 10)) := Nat.mul_le_mul_right _ (hle_2pow C_big)
    _ = 2 ^ (C_big + (c' * n + M * (d + 10))) := (Nat.pow_add 2 _ _).symm
    _ ≤ 2 ^ (c' * n + d') := by
        apply Nat.pow_le_pow_right (by decide)
        dsimp only [d']; clear * - h2_M; nlinarith
/-- **`afsLang (fun n => 2 ^ (c * n + d)) ∈ InClockedNEXP` (`afsLang_exp_inClockedNEXP`):**
Every linear-exponential `afsLang` belongs unconditionally to `InClockedNEXP`. -/
theorem afsLang_exp_inClockedNEXP (c d : Nat) : InClockedNEXP (afsLang (fun n => 2 ^ (c * n + d))) := by
  obtain ⟨c', d', hNT⟩ := afsLang_exp_inClockedNTIME c d
  refine ⟨2, inClockedNTIME_mono_eventually ⟨c' + d' + 2, fun n hn => ?_⟩ hNT⟩
  unfold expBound; apply Nat.pow_le_pow_right (by decide)
  have : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
  nlinarith
/-- **Repaired CLW20 Theorem 1.12 / FS16 Sublinear-Witness `NTIME` Hierarchy
(`clocked_clw20_thm1_12_ae_sublinear_ntime_hierarchy`):**
For every linear-exponential clock `T n = 2 ^ (c * n + d)`, `afsLang T` lies in concrete
physical `InClockedNTIME (fun n => 2 ^ (c' * n + d'))` (and `InClockedNEXP`), yet escapes
`InIONTIMEGUESS t (fun n => n / 10)` for every `t` dominated by `T`. -/
theorem clocked_clw20_thm1_12_ae_sublinear_ntime_hierarchy (c d : Nat) :
    (∃ c' d' : Nat, InClockedNTIME (fun n => 2 ^ (c' * n + d'))
      (afsLang (fun n => 2 ^ (c * n + d)))) ∧
    InClockedNEXP (afsLang (fun n => 2 ^ (c * n + d))) ∧
    ∀ t : Nat → Nat, IsClockDominated t (fun n => 2 ^ (c * n + d)) →
      ¬ InIONTIMEGUESS t (fun n => n / 10) (afsLang (fun n => 2 ^ (c * n + d))) := by
  refine ⟨afsLang_exp_inClockedNTIME c d, afsLang_exp_inClockedNEXP c d, fun t hdom hio => ?_⟩
  obtain ⟨M, hg, ⟨n₁, hn₁⟩, hinf⟩ := hio
  obtain ⟨n₂, hn₂⟩ := hdom; let n₀ := max (2 * (M.code + 1)) (max n₁ n₂)
  obtain ⟨n, hn, hagree⟩ := hinf n₀; have hlen : 2 * (M.code + 1) ≤ n := le_trans (le_max_left _ _) hn
  have hclock : M.timeBound n ≤ 2 ^ (c * n + d) :=
    le_trans (hn₁ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn))
      (hn₂ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn))
  obtain ⟨x, hxlen, hneq⟩ :=
    afsLang_disagrees_at_length (fun m => 2 ^ (c * m + d)) M hg n hlen hclock
  exact hneq (hagree x hxlen)

end ClockedHierarchyAndAFS

/-! ## Section 2: Re-Anchored Murray–Williams (`2018`/`2020`) Lower Bounds -/

section ClockedMurrayWilliams
private theorem exists_hard_witness_of_not_clockedHasEasyWitnesses
    {t : Nat → Nat} {V : ClockedNDVerifier t} {wSize : Nat → Nat}
    (hNot : ¬ ClockedHasEasyWitnesses V wSize) :
    ∃ x : Word, V.accepts x ∧
      ∀ y : Word, y.length ≤ t x.length + V.pad →
        BinaryMachine.evalCode V.code (bmPairWord x y) (t x.length + V.pad) = some true →
          ¬ HasWitnessCircuitOfSize (wSize x.length) y := by
  unfold ClockedHasEasyWitnesses at hNot; push Not at hNot; exact hNot
/-- **Clocked Murray–Williams Witness-Compression Simulation Package
(`ClockedMW18BootstrapSpec`, `10.1145/3188745.3188910`, `10.1137/18m1195887`):**
Re-anchors `MW18BootstrapSpec` onto physical `ClockedNDVerifier tBig` and `InClockedNTIME`:
if `InClockedNTIME tBig ⊆ InCircuitSize sCirc` and `V` lacks `wSize`-easy witnesses, then
Nisan–Wigderson hard-witness PCP derandomization simulates `InClockedNTIME tBig` inside
`InClockedNTIME tSmall`. -/
structure ClockedMW18BootstrapSpec (tSmall tBig sCirc wSize : Nat → Nat) (V : ClockedNDVerifier tBig) where
  hardWitness_collapses_ntime :
    (∀ L : Word → Bool, InClockedNTIME tBig L → InCircuitSize sCirc L) →
    (∃ x : Word, V.accepts x ∧
      ∀ y : Word, y.length ≤ tBig x.length + V.pad →
        BinaryMachine.evalCode V.code (bmPairWord x y) (tBig x.length + V.pad) = some true →
          ¬ HasWitnessCircuitOfSize (wSize x.length) y) →
    ∀ L : Word → Bool, InClockedNTIME tBig L → InClockedNTIME tSmall L
/-- **Re-Anchored General Murray–Williams Easy Witness Lemma
(`clocked_mw18_easy_witness_lemma_general`):**
Combining `InClockedNTIME tBig ⊆ InCircuitSize sCirc`, `ClockedMW18BootstrapSpec`, and a
genuinely inhabited `ClockedNTimeHierarchyGap tSmall tBig` forces `ClockedHasEasyWitnesses V wSize`. -/
theorem clocked_mw18_easy_witness_lemma_general {tSmall tBig sCirc wSize : Nat → Nat} {V : ClockedNDVerifier tBig}
    (hCollapse : ∀ L : Word → Bool, InClockedNTIME tBig L → InCircuitSize sCirc L)
    (boot : ClockedMW18BootstrapSpec tSmall tBig sCirc wSize V)
    (hier : ClockedNTimeHierarchyGap tSmall tBig) :
    ClockedHasEasyWitnesses V wSize := by
  by_contra hNotEasy; have hHard := exists_hard_witness_of_not_clockedHasEasyWitnesses hNotEasy
  exact hier.not_in_small (boot.hardWitness_collapses_ntime hCollapse hHard hier.sepLang hier.in_big)
/-- **Re-Anchored Murray–Williams Easy Witness Lemma for `InClockedNP`
(`clocked_mw18_easy_witness_lemma_np`):**
Under `InClockedNP ⊆ InCircuitSize (polyBound c_s k_s)` and a polynomial clocked hierarchy gap,
every `ClockedNDVerifier (polyBound c₂ k₂)` admits `polyBound c_w k_w`-size witness circuits. -/
theorem clocked_mw18_easy_witness_lemma_np
    {c₁ k₁ c₂ k₂ c_s k_s c_w k_w : Nat} {V : ClockedNDVerifier (polyBound c₂ k₂)}
    (hNPInSize : ∀ L : Word → Bool, InClockedNP L → InCircuitSize (polyBound c_s k_s) L)
    (boot : ClockedMW18BootstrapSpec (polyBound c₁ k₁) (polyBound c₂ k₂)
      (polyBound c_s k_s) (polyBound c_w k_w) V)
    (hier : ClockedNTimeHierarchyGap (polyBound c₁ k₁) (polyBound c₂ k₂)) :
    ClockedHasEasyWitnesses V (polyBound c_w k_w) :=
  clocked_mw18_easy_witness_lemma_general (fun L hL => hNPInSize L ⟨c₂, k₂, hL⟩) boot hier
/-- **Re-Anchored Murray–Williams Easy Witness Lemma for `InClockedNQP`
(`clocked_mw18_easy_witness_lemma_nqp`):**
Under `InClockedNQP ⊆ InCircuitSize (quasipolyBound k_s)`, **discharging the hierarchy gap
unconditionally** via `clocked_ntime_hierarchy_gap_inhabited hk` (`1 ≤ k`), every
`ClockedNDVerifier (quasipolyBound (k + 1))` admits `quasipolyBound k_w`-size witness circuits! -/
theorem clocked_mw18_easy_witness_lemma_nqp
    {k k_s k_w : Nat} (hk : 1 ≤ k) {V : ClockedNDVerifier (quasipolyBound (k + 1))}
    (hNQPInSize : ∀ L : Word → Bool, InClockedNQP L → InCircuitSize (quasipolyBound k_s) L)
    (boot : ClockedMW18BootstrapSpec (quasipolyBound k) (quasipolyBound (k + 1))
      (quasipolyBound k_s) (quasipolyBound k_w) V) :
    ClockedHasEasyWitnesses V (quasipolyBound k_w) := by
  obtain ⟨hier⟩ := clocked_ntime_hierarchy_gap_inhabited hk
  exact clocked_mw18_easy_witness_lemma_general (fun L hL => hNQPInSize L ⟨k + 1, hL⟩) boot hier
/-- **Re-Anchored Murray–Williams Algorithmic Lower-Bound System
(`ClockedMW18AlgorithmicLBSystem`):**
Replaces the uninhabitable unclocked `NTimeHierarchyGap` and `NDVerifier` with the **inhabited**
`ClockedNTimeHierarchyGap tSmall tBig`, `ClockedNDVerifier tBig`, `InClockedNTIME`, `InClockedNQP`,
and `ClockedHasEasyWitnesses`. -/
structure ClockedMW18AlgorithmicLBSystem
    (𝒞 : CircuitClass) (sCirc sCAPP tCAPP wSize tSmall tBig : Nat → Nat) (w : Nat) where
  hier : ClockedNTimeHierarchyGap tSmall tBig
  nqpExp : Nat
  tBig_le_nqp : ∃ n₀ : Nat, ∀ n ≥ n₀, tBig n ≤ quasipolyBound nqpExp n
  ewl_step :
    (∀ L : Word → Bool, InClockedNQP L → 𝒞.InClass sCirc L) →
    ∀ V : ClockedNDVerifier tBig, V.decides hier.sepLang →
      ClockedHasEasyWitnesses V wSize
  fast_sim_step :
    (∀ L : Word → Bool, InClockedNQP L → 𝒞.InClass sCirc L) →
    ∀ V : ClockedNDVerifier tBig, V.decides hier.sepLang →
      ClockedHasEasyWitnesses V wSize →
      NonTrivialCAPP 𝒞 sCAPP tCAPP →
      BeatsBruteForceQuasipoly tCAPP w →
      InClockedNTIME tSmall hier.sepLang
/-- Every `ClockedMW18AlgorithmicLBSystem` places `sys.hier.sepLang` inside `InClockedNQP`. -/
theorem clocked_mw18_sepLang_in_nqp {𝒞 : CircuitClass} {sCirc sCAPP tCAPP wSize tSmall tBig : Nat → Nat} {w : Nat}
    (sys : ClockedMW18AlgorithmicLBSystem 𝒞 sCirc sCAPP tCAPP wSize tSmall tBig w) :
    InClockedNQP sys.hier.sepLang :=
  ⟨sys.nqpExp, inClockedNTIME_mono_eventually sys.tBig_le_nqp sys.hier.in_big⟩
/-- **Re-Anchored Murray–Williams Theorem 1
(`clocked_mw18_nontrivial_capp_plus_ewl_implies_nqp_lb`):**
Non-trivial `CAPP` for `𝒞` beating brute force by a super-quasipolynomial factor together with
`ClockedMW18AlgorithmicLBSystem` implies `InClockedNQP ⊄ 𝒞(sCirc)`, witnessed concretely by
`sys.hier.sepLang ∈ InClockedNQP`. -/
theorem clocked_mw18_nontrivial_capp_plus_ewl_implies_nqp_lb
    {𝒞 : CircuitClass} {sCirc sCAPP tCAPP wSize tSmall tBig : Nat → Nat} {w : Nat}
    (sys : ClockedMW18AlgorithmicLBSystem 𝒞 sCirc sCAPP tCAPP wSize tSmall tBig w)
    (capp : NonTrivialCAPP 𝒞 sCAPP tCAPP)
    (hFast : BeatsBruteForceQuasipoly tCAPP w) :
    ¬ (∀ L : Word → Bool, InClockedNQP L → 𝒞.InClass sCirc L) ∧
      ∃ L : Word → Bool, InClockedNQP L ∧ ¬ 𝒞.InClass sCirc L := by
  have hnotAll : ¬ (∀ L : Word → Bool, InClockedNQP L → 𝒞.InClass sCirc L) := by
    intro hNQPInC
    obtain ⟨V, hVdec⟩ := sys.hier.in_big; have hEasy := sys.ewl_step hNQPInC V hVdec
    have hSmall := sys.fast_sim_step hNQPInC V hVdec hEasy capp hFast; exact sys.hier.not_in_small hSmall
  refine ⟨hnotAll, ?_⟩
  push Not at hnotAll; exact hnotAll
/-- **Quasi-Polynomial Specialization (`clocked_mw18_nqp_not_in_quasipoly_class`):**
Specializing `sCirc = quasipolyBound k` yields `L ∈ InClockedNQP` escaping `𝒞(quasipolyBound k)`. -/
theorem clocked_mw18_nqp_not_in_quasipoly_class
    {𝒞 : CircuitClass} {k w : Nat} {sCAPP tCAPP wSize tSmall tBig : Nat → Nat}
    (sys : ClockedMW18AlgorithmicLBSystem 𝒞 (quasipolyBound k) sCAPP tCAPP wSize tSmall tBig w)
    (capp : NonTrivialCAPP 𝒞 sCAPP tCAPP)
    (hFast : BeatsBruteForceQuasipoly tCAPP w) :
    ∃ L : Word → Bool, InClockedNQP L ∧ ¬ 𝒞.InClass (quasipolyBound k) L :=
  (clocked_mw18_nontrivial_capp_plus_ewl_implies_nqp_lb sys capp hFast).2
/-- **Re-Anchored `InClockedNQP ⊄ ACC⁰[m]` (`clocked_mw18_nqp_not_in_acc0_from_poly_method`):**
Instantiates `clocked_mw18_nqp_not_in_quasipoly_class` on `acc0CircuitClass m d` with the verified
`SYM⁺` polynomial-method `CAPP` engine `PolyMethodSymPlusCAPP`. -/
theorem clocked_mw18_nqp_not_in_acc0_from_poly_method
    {m d k w : Nat} {sCAPP M_bound T_compile wSize tSmall tBig : Nat → Nat}
    (sys : ClockedMW18AlgorithmicLBSystem (acc0CircuitClass m d) (quasipolyBound k)
      sCAPP (symPlusSatTime (fun r => r / 4) M_bound T_compile) wSize tSmall tBig w)
    (poly : PolyMethodSymPlusCAPP (acc0CircuitClass m d) sCAPP (fun r => r / 4) M_bound T_compile)
    (hM : ∃ m₁ : Nat, ∀ r ≥ m₁, M_bound r ≤ 2 ^ (r / 4))
    (hT : ∃ m₂ : Nat, ∀ r ≥ m₂, T_compile r ≤ 2 ^ (r / 2)) :
    ∃ L : Word → Bool, InClockedNQP L ∧ ¬ InACC0Quasipoly m d k L := by
  obtain ⟨L, hL_nqp, hL_not⟩ := clocked_mw18_nqp_not_in_quasipoly_class sys
    (polyMethodSymPlus_to_nontrivialCAPP poly) (symPlusSatTime_beats_quasipoly hM hT)
  exact ⟨L, hL_nqp, by rwa [acc0CircuitClass_inClass_iff] at hL_not⟩
/-- **Re-Anchored `InClockedNQP ⊄ ACC⁰[m] ∘ THR`
(`clocked_mw18_nqp_not_in_acc0_thr_from_poly_method`):**
Instantiates `clocked_mw18_nqp_not_in_quasipoly_class` on `acc0ThrCircuitClass m d` with
`PolyMethodSymPlusCAPP`, establishing `∃ L ∈ InClockedNQP, ¬ InACC0ThrQuasipoly m d k L`. -/
theorem clocked_mw18_nqp_not_in_acc0_thr_from_poly_method
    {m d k w : Nat} {sCAPP M_bound T_compile wSize tSmall tBig : Nat → Nat}
    (sys : ClockedMW18AlgorithmicLBSystem (acc0ThrCircuitClass m d) (quasipolyBound k)
      sCAPP (symPlusSatTime (fun r => r / 4) M_bound T_compile) wSize tSmall tBig w)
    (poly : PolyMethodSymPlusCAPP (acc0ThrCircuitClass m d) sCAPP
      (fun r => r / 4) M_bound T_compile)
    (hM : ∃ m₁ : Nat, ∀ r ≥ m₁, M_bound r ≤ 2 ^ (r / 4))
    (hT : ∃ m₂ : Nat, ∀ r ≥ m₂, T_compile r ≤ 2 ^ (r / 2)) :
    ∃ L : Word → Bool, InClockedNQP L ∧ ¬ InACC0ThrQuasipoly m d k L := by
  obtain ⟨L, hL_nqp, hL_not⟩ := clocked_mw18_nqp_not_in_quasipoly_class sys
    (polyMethodSymPlus_to_nontrivialCAPP poly) (symPlusSatTime_beats_quasipoly hM hT)
  exact ⟨L, hL_nqp, by rwa [acc0ThrCircuitClass_inClass_iff] at hL_not⟩
/-- **Unconditional Strict Clocked Quasi-Polynomial-to-Exponential Hierarchy Chain
(`clocked_strict_quasipoly_hierarchy_chain`):**
Unlike the unclocked `strict_quasipoly_hierarchy_chain` (whose `NTimeHierarchyGap` arguments were
uninhabitable!), this theorem requires **zero external hierarchy assumptions**: for every `c ≥ 1`,
`InClockedNTIME (quasipolyBound c) ⊊ InClockedNTIME (quasipolyBound (c + 1)) ⊊ InClockedNEXP`! -/
theorem clocked_strict_quasipoly_hierarchy_chain {c : Nat} (hc : 1 ≤ c) :
    (∀ L : Word → Bool, InClockedNTIME (quasipolyBound c) L →
      InClockedNTIME (quasipolyBound (c + 1)) L) ∧
    (∀ L : Word → Bool, InClockedNTIME (quasipolyBound (c + 1)) L → InClockedNEXP L) ∧
    (∃ L₁ : Word → Bool,
      InClockedNTIME (quasipolyBound (c + 1)) L₁ ∧ ¬ InClockedNTIME (quasipolyBound c) L₁) ∧
    (∃ L₂ : Word → Bool,
      InClockedNEXP L₂ ∧ ¬ InClockedNTIME (quasipolyBound (c + 1)) L₂) := by
  obtain ⟨hQP1⟩ := clocked_ntime_hierarchy_gap_inhabited hc
  obtain ⟨hQP2⟩ := clocked_ntime_hierarchy_gap_inhabited (Nat.succ_pos c)
  refine ⟨fun _ hL => inClockedNTIME_mono_eventually
      ⟨0, fun n _ => quasipolyBound_mono_exp (Nat.le_succ c) n⟩ hL,
    fun _ hL => inClockedNQP_subset_inClockedNEXP ⟨c + 1, hL⟩,
    ⟨hQP1.sepLang, hQP1.in_big, hQP1.not_in_small⟩,
    ⟨hQP2.sepLang, inClockedNQP_subset_inClockedNEXP ⟨c + 2, hQP2.in_big⟩, hQP2.not_in_small⟩⟩

end ClockedMurrayWilliams

/-! ## Section 3: Re-Anchored Chen–Williams (`2019`) `2`-Query `PCPP` & Sum-Approximation LBs -/

section ClockedChenWilliams19
/-- **Re-Anchored Chen–Williams (`2019`, `10.4230/LIPIcs.CCC.2019.19`) `2`-Query `PCPP`
Lower-Bound System (`ClockedCW19PCPPLBSystem`):**
Replaces the uninhabitable unclocked `NTimeHierarchyGap` with the inhabited
`ClockedNTimeHierarchyGap tSmall tBig` and `ClockedNDVerifier tBig`. -/
structure ClockedCW19PCPPLBSystem (𝒞 : CircuitClass) (q : TwoQueryGate)
    (sCirc sCAPP tCAPP wSize tSmall tBig : Nat → Nat) (w : Nat) where
  hier : ClockedNTimeHierarchyGap tSmall tBig
  nqpExp : Nat
  tBig_le_nqp : ∃ n₀ : Nat, ∀ n ≥ n₀, tBig n ≤ quasipolyBound nqpExp n
  ewl_step :
    (∀ L : Word → Bool, InClockedNQP L → 𝒞.InClass sCirc L) →
    ∀ V : ClockedNDVerifier tBig, V.decides hier.sepLang →
      ClockedHasEasyWitnesses V wSize
  pcpp_fast_sim :
    (∀ L : Word → Bool, InClockedNQP L → 𝒞.InClass sCirc L) →
    ∀ V : ClockedNDVerifier tBig, V.decides hier.sepLang →
      ClockedHasEasyWitnesses V wSize →
      NonTrivialCAPP (twoQueryClass 𝒞 q) sCAPP tCAPP →
      BeatsBruteForceQuasipoly tCAPP w →
      InClockedNTIME tSmall hier.sepLang
/-- **Re-Anchored Chen–Williams `2`-Query `PCPP` Lower-Bound Theorem
(`clocked_cw19_two_query_pcpp_to_lower_bound`):**
Non-trivial `CAPP` on `twoQueryClass 𝒞 q` (`OR₂ ∘ 𝒞`, `AND₂ ∘ 𝒞`, or `⊕₂ ∘ 𝒞`) beating brute
force by a super-quasipolynomial factor yields `∃ L ∈ InClockedNQP, ¬ 𝒞.InClass sCirc L`. -/
theorem clocked_cw19_two_query_pcpp_to_lower_bound {𝒞 : CircuitClass} {q : TwoQueryGate}
    {sCirc sCAPP tCAPP wSize tSmall tBig : Nat → Nat} {w : Nat}
    (sys : ClockedCW19PCPPLBSystem 𝒞 q sCirc sCAPP tCAPP wSize tSmall tBig w)
    (capp2 : NonTrivialCAPP (twoQueryClass 𝒞 q) sCAPP tCAPP)
    (hFast : BeatsBruteForceQuasipoly tCAPP w) :
    ¬ (∀ L : Word → Bool, InClockedNQP L → 𝒞.InClass sCirc L) ∧
      ∃ L : Word → Bool, InClockedNQP L ∧ ¬ 𝒞.InClass sCirc L := by
  have hnot : ¬ (∀ L : Word → Bool, InClockedNQP L → 𝒞.InClass sCirc L) := by
    intro hNQP
    obtain ⟨V, hVdec⟩ := sys.hier.in_big
    exact sys.hier.not_in_small (sys.pcpp_fast_sim hNQP V hVdec (sys.ewl_step hNQP V hVdec) capp2 hFast)
  refine ⟨hnot, ?_⟩; push Not at hnot; exact hnot
/-- **Re-Anchored Chen–Williams Sum-Approximation Lower-Bound System
(`ClockedCW19SumApproxLBSystem`):**
Re-anchors `CW19SumApproxLBSystem` onto `ClockedNTimeHierarchyGap`, `ClockedNDVerifier tBig`,
`InClockedNTIME`, and `ClockedHasEasyWitnesses`. -/
structure ClockedCW19SumApproxLBSystem (m d : Nat) (sBound sCAPP rankBound timeBound wSize tSmall tBig : Nat → Nat)
    (w : Nat) (M : CoppersmithRectMMModel) where
  hier : ClockedNTimeHierarchyGap tSmall tBig
  cappEngine : SymmetricRankCoppersmithCAPP (acc0ThrCircuitClass m d) M sCAPP rankBound timeBound
  cappFast : BeatsBruteForceQuasipoly timeBound w
  ewl_approx : ∀ ε : Rat, 0 ≤ ε → ε < 1 / 2 →
    ApproxBySum (acc0ThrCircuitClass m d) sBound ε hier.sepLang →
    ∀ V : ClockedNDVerifier tBig, V.decides hier.sepLang →
      ClockedHasEasyWitnesses V wSize
  fast_sim_approx : ∀ ε : Rat, 0 ≤ ε → ε < 1 / 2 →
    ApproxBySum (acc0ThrCircuitClass m d) sBound ε hier.sepLang →
    ∀ V : ClockedNDVerifier tBig, V.decides hier.sepLang →
      ClockedHasEasyWitnesses V wSize →
      NonTrivialCAPP (acc0ThrCircuitClass m d) sCAPP timeBound →
      BeatsBruteForceQuasipoly timeBound w →
      InClockedNTIME tSmall hier.sepLang
/-- **Re-Anchored Chen–Williams Theorem 1.13 (`clocked_cw19_ntime_not_in_sum_acc0_thr`):**
For every `0 ≤ ε < 1 / 2`, `sys.hier.sepLang ∈ InClockedNTIME tBig` cannot be `ε`-approximated
by any `sBound`-size linear combination over `ACC⁰[m] ∘ THR`. -/
theorem clocked_cw19_ntime_not_in_sum_acc0_thr
    {m d : Nat} {sBound sCAPP rankBound timeBound wSize tSmall tBig : Nat → Nat}
    {w : Nat} {M : CoppersmithRectMMModel}
    (sys : ClockedCW19SumApproxLBSystem m d sBound sCAPP rankBound timeBound wSize tSmall tBig w M)
    (ε : Rat) (h0 : 0 ≤ ε) (hlt : ε < 1 / 2) :
    InClockedNTIME tBig sys.hier.sepLang ∧
    ¬ ApproxBySum (acc0ThrCircuitClass m d) sBound ε sys.hier.sepLang ∧
    ∀ F : Nat → LinearCombCircuit (acc0ThrCircuitClass m d),
      (∀ n : Nat, (F n).varCount = n ∧ (F n).size ≤ sBound n) →
      ∃ (n : Nat) (x : Word),
        x.length = n ∧ ε < |(F n).evalRat x - boolToRat (sys.hier.sepLang x)| := by
  have hnot : ¬ ApproxBySum (acc0ThrCircuitClass m d) sBound ε sys.hier.sepLang := by
    intro happ
    obtain ⟨V, hVdec⟩ := sys.hier.in_big; have hew := sys.ewl_approx ε h0 hlt happ V hVdec
    have hcapp := symSymCAPP_to_nontrivialCAPP sys.cappEngine
    exact sys.hier.not_in_small (sys.fast_sim_approx ε h0 hlt happ V hVdec hew hcapp sys.cappFast)
  refine ⟨sys.hier.in_big, hnot, fun F hF => ?_⟩
  by_contra hnone; push Not at hnone; exact hnot ⟨F, hF, hnone⟩
private def termsToReLUsRepaired :
    List (Rat × thrCircuitClass.Circ) →
      List (Rat × PNP.ChenWilliams19PCPPTighteningAndSumApproxCore.ReLUGate)
  | [] => []
  | t :: rest =>
      (t.1, ⟨t.2.1.2.weights, 1 - t.2.1.2.threshold⟩) ::
      (-t.1, ⟨t.2.1.2.weights, -t.2.1.2.threshold⟩) :: termsToReLUsRepaired rest
private theorem termsToReLUsRepaired_vc (n : Nat) :
    ∀ (ts : List (Rat × thrCircuitClass.Circ)), (∀ t ∈ ts, t.2.1.1 = n) →
      ∀ q ∈ termsToReLUsRepaired ts, q.2.weights.length = n
  | [], _, _, hq => by simp [termsToReLUsRepaired] at hq
  | t :: rest, hts, q, hq => by
      simp only [termsToReLUsRepaired, List.mem_cons] at hq
      rcases hq with rfl | rfl | hmem
      · exact t.2.2.trans (hts t List.mem_cons_self)
      · exact t.2.2.trans (hts t List.mem_cons_self)
      · exact termsToReLUsRepaired_vc n rest (fun u hu => hts u (List.mem_cons_of_mem _ hu)) q hmem
private theorem termsToReLUsRepaired_eval (x : Word) :
    ∀ ts : List (Rat × thrCircuitClass.Circ),
      ((termsToReLUsRepaired ts).map fun q => q.1 * q.2.evalRat x).sum =
        (ts.map fun p => p.1 * boolToRat (thrCircuitClass.eval p.2 x)).sum
  | [] => rfl
  | t :: rest => by
      have ih := termsToReLUsRepaired_eval x rest
      have hrel := PNP.ChenWilliams19PCPPTighteningAndSumApproxCore.thr_to_two_relus t.2.1.2 x
      simp only [termsToReLUsRepaired, List.map_cons, List.sum_cons] at ih ⊢
      change t.1 * ({ weights := t.2.1.2.weights, bias := 1 - t.2.1.2.threshold } :
          PNP.ChenWilliams19PCPPTighteningAndSumApproxCore.ReLUGate).evalRat x +
          ((-t.1) * ({ weights := t.2.1.2.weights, bias := -t.2.1.2.threshold } :
            PNP.ChenWilliams19PCPPTighteningAndSumApproxCore.ReLUGate).evalRat x + _) =
        t.1 * boolToRat (t.2.1.2.eval x) + _
      rw [ih, hrel]; ring
/-- Transparent `LinearCombCircuit thrCircuitClass → Depth2ReLUNet` compiler exposing public
pointwise evaluation equivalence (`clockedThrSumToReLUNet_evalRat`). -/
def clockedThrSumToReLUNet (n : Nat) (F : LinearCombCircuit thrCircuitClass)
    (hn : F.varCount = n) : Depth2ReLUNet where
  varCount := n
  hidden := termsToReLUsRepaired F.terms
  hidden_vc := termsToReLUsRepaired_vc n F.terms fun t ht => hn ▸ F.terms_vc t ht
/-- Pointwise evaluation identity `(clockedThrSumToReLUNet n F hn).evalRat x = F.evalRat x`. -/
theorem clockedThrSumToReLUNet_evalRat (n : Nat) (F : LinearCombCircuit thrCircuitClass)
    (hn : F.varCount = n) (x : Word) :
    (clockedThrSumToReLUNet n F hn).evalRat x = F.evalRat x :=
  termsToReLUsRepaired_eval x F.terms
/-- **Re-Anchored Chen–Williams Depth-2 Threshold & ReLU `1/2 - δ` Inapproximability
(`clocked_cw19_depth2_threshold_relu_inapproximability`):**
For every margin `0 < δ ≤ 1 / 2` (`ε = 1 / 2 - δ`), `sys.hier.sepLang ∈ InClockedNTIME tBig`
cannot be `ε`-approximated by `ACC⁰[m] ∘ THR`, depth-2 `Sum ∘ THR`, or any compiled `Depth2ReLUNet`
`clockedThrSumToReLUNet n (F n)`. -/
theorem clocked_cw19_depth2_threshold_relu_inapproximability {m d : Nat} (hd : 1 ≤ d)
    {sBound sThr sCAPP rankBound timeBound wSize tSmall tBig : Nat → Nat}
    {w : Nat} {M : CoppersmithRectMMModel}
    (hsThr : ∀ n : Nat, 2 * sThr n + 1 ≤ sBound n)
    (sys : ClockedCW19SumApproxLBSystem m d sBound sCAPP rankBound timeBound wSize tSmall tBig w M)
    (δ : Rat) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 2) :
    let ε := 1 / 2 - δ
    (¬ ApproxBySum (acc0ThrCircuitClass m d) sBound ε sys.hier.sepLang) ∧
    (¬ ApproxBySum thrCircuitClass sThr ε sys.hier.sepLang) ∧
    (∀ (F : Nat → LinearCombCircuit thrCircuitClass)
        (hF : ∀ n : Nat, (F n).varCount = n ∧ (F n).size ≤ sThr n),
      ∃ (n : Nat) (x : Word), x.length = n ∧
        let reluN := clockedThrSumToReLUNet n (F n) (hF n).1
        reluN.evalRat x = (F n).evalRat x ∧
        ε < |reluN.evalRat x - boolToRat (sys.hier.sepLang x)|) := by
  intro ε
  have hε0 : 0 ≤ ε := by dsimp only [ε]; linarith
  have hεlt : ε < 1 / 2 := by dsimp only [ε]; linarith
  have hMain := (clocked_cw19_ntime_not_in_sum_acc0_thr sys ε hε0 hεlt).2
  have hThrNot : ¬ ApproxBySum thrCircuitClass sThr ε sys.hier.sepLang := by
    intro hThr
    obtain ⟨G, hGsz, hGapp⟩ := approxBySum_thr_subset_acc0Thr (m := m) (d := d) hd hThr
    exact hMain.1 ⟨G, fun n => ⟨(hGsz n).1, le_trans (hGsz n).2 (hsThr n)⟩, hGapp⟩
  refine ⟨hMain.1, hThrNot, fun F hF => ?_⟩
  have hex : ∃ (n : Nat) (x : Word), x.length = n ∧
      ε < |(F n).evalRat x - boolToRat (sys.hier.sepLang x)| := by
    by_contra hnone; push Not at hnone; exact hThrNot ⟨F, hF, hnone⟩
  obtain ⟨n, x, hx, herr⟩ := hex
  refine ⟨n, x, hx, ?_⟩
  dsimp only; have hr_eval := clockedThrSumToReLUNet_evalRat n (F n) (hF n).1 x; exact ⟨hr_eval, hr_eval ▸ herr⟩

end ClockedChenWilliams19

/-! ## Section 4: Re-Anchored Chen–Lyu–Williams (`2020`) Almost-Everywhere Lower Bounds -/

section ClockedChenLyuWilliams20
/-- **Re-Anchored CLW20 Theorem 1.1 `Gap-UNSAT` Bridge
(`ClockedCLW20GapUnsatBridge`, `10.1109/focs46700.2020.00009`):**
Replaces the collapsed unclocked `ENPWitness` with `ClockedENPWitness` (`Hema87.OracleProg`
clocked by `2 ^ (expConst * (|x| + 1))` over `InClockedNP`). -/
structure ClockedCLW20GapUnsatBridge (𝒞 : CircuitClass) (s tBound : Nat → Nat) where
  threshold : Nat
  capp : NonTrivialCAPP 𝒞 (fun m => m * s m) tBound
  hardLang : Word → Bool
  in_enp : ClockedENPWitness hardLang
  afsScale : Nat → Nat
  timeBound : Nat → Nat
  refutes_circuit : ∀ n : Nat, threshold ≤ n → ∀ C : 𝒞.Circ,
    𝒞.varCount C = n → 𝒞.size C ≤ s n →
      ∃ M : GuessMachine,
        M.guessBound = (fun l => l / 10) ∧
        2 * (M.code + 1) ≤ afsScale n ∧
        M.timeBound (afsScale n) ≤ timeBound (afsScale n) ∧
        (∀ x : Word, x.length = afsScale n → M.accepts x → afsLang timeBound x = true) ∧
        (((afsRefuter M (afsScale n)).1.length = afsScale n ∧
          afsLang timeBound (afsRefuter M (afsScale n)).1 = true ∧
          ¬ M.accepts (afsRefuter M (afsScale n)).1) →
         ∃ x : Word, x.length = n ∧ 𝒞.eval C x ≠ hardLang x)
/-- **Re-Anchored CLW20 Theorem 1.1 (`clocked_clw20_thm1_1_gap_unsat_implies_ae_lb`):**
Every `ClockedCLW20GapUnsatBridge 𝒞 s tBound` yields `B.hardLang ∈ InClockedENP` escaping `𝒞(s)`
almost everywhere (`EscapesAE 𝒞 s B.hardLang`). -/
theorem clocked_clw20_thm1_1_gap_unsat_implies_ae_lb {𝒞 : CircuitClass} {s tBound : Nat → Nat}
    (B : ClockedCLW20GapUnsatBridge 𝒞 s tBound) :
    InClockedENP B.hardLang ∧ EscapesAE 𝒞 s B.hardLang := by
  refine ⟨⟨B.in_enp⟩, B.threshold, fun n hn C hvc hsz => ?_⟩
  obtain ⟨M, hg, hlen, hclk, hone, href⟩ := B.refutes_circuit n hn C hvc hsz
  exact href (afsRefuter_sound_onesided B.timeBound M hg (B.afsScale n) hlen hclk hone)
/-- **Re-Anchored CLW20 Average-Case `CAPP` System (`ClockedCLW20AvgCaseCAPPSystem`):**
Replaces `ENPWitness` with `ClockedENPWitness` (`InClockedENP`) while preserving the full
`[0, 1]Sum ∘ 𝒯.base` XOR-lemma and quartic-moment `estAnd4` verification engine. -/
structure ClockedCLW20AvgCaseCAPPSystem (𝒯 : TypicalCircuitClass)
    (sCirc : Nat → Nat) (kBlocks : Nat → Nat) (δ : ℚ) where
  hδ0 : 0 < δ
  hδ1 : δ < 1 / 2
  threshold : Nat
  hk_pos : ∀ n : Nat, 1 ≤ kBlocks n
  estAnd4 : List 𝒯.base.Circ → ℚ
  errCAPP : Nat → ℚ
  errCAPP_nonneg : ∀ n : Nat, 0 ≤ errCAPP n
  estAnd4_accurate : ∀ (n : Nat) (Cs : List 𝒯.base.Circ), Cs.length ≤ 4 →
    (∀ C ∈ Cs, 𝒯.base.varCount C = n) →
    |estAnd4 Cs - probWordRat n (PNP.ApproxLinearSumXORLemmaCore.andCircEval Cs)| ≤ errCAPP n
  hardLang : Word → Bool
  in_enp : ClockedENPWitness hardLang
  blockFn : Word → Bool
  hardLang_eq_xor : ∀ n : Nat, threshold ≤ n → ∀ x : Word, x.length = kBlocks n * n →
    hardLang x = fXor blockFn (kBlocks n) n x
  linSum_contradicts_afs : ∀ n : Nat, threshold ≤ n →
    ∀ H : LinearSumCircuit 𝒯.base,
      H.varCount = n → H.WellFormed → H.IsUnitBounded →
      l1Dist H blockFn < δ →
      H.l1Norm ≤ 1 / rCLW δ (epsK δ (kBlocks n)) →
      H.circSize ≤ (Nat.ceil (((n : ℝ) + 2) /
          (2 * (etaStep δ (epsK δ (kBlocks n)) : ℝ) ^ 2)) + 1) *
        (sCirc n + kBlocks n * 𝒯.negPad) + 𝒯.constPad →
      False
/-- **Re-Anchored CLW20 Theorem 1.2 (`clocked_clw20_thm1_2_enp_ae_avg_case_lb`):**
From `ClockedCLW20AvgCaseCAPPSystem 𝒯 sCirc kBlocks δ`, `S.hardLang ∈ InClockedENP` and no
`sCirc n`-size `𝒯.base`-circuit can `(1/2 + epsK δ (kBlocks n))`-approximate `S.hardLang` at any
block length `kBlocks n * n` (`n ≥ S.threshold`). -/
theorem clocked_clw20_thm1_2_enp_ae_avg_case_lb {𝒯 : TypicalCircuitClass}
    {sCirc : Nat → Nat} {kBlocks : Nat → Nat} {δ : ℚ}
    (S : ClockedCLW20AvgCaseCAPPSystem 𝒯 sCirc kBlocks δ) :
    InClockedENP S.hardLang ∧
    ∀ n : Nat, S.threshold ≤ n → ∀ C : 𝒯.base.Circ,
      𝒯.base.varCount C = kBlocks n * n →
      𝒯.base.size C ≤ sCirc n →
      probWordRat (kBlocks n * n) (fun x => 𝒯.base.eval C x == S.hardLang x) <
        1 / 2 + epsK δ (kBlocks n) := by
  refine ⟨⟨S.in_enp⟩, fun n hn C hvc hsz => ?_⟩
  by_contra hge; push Not at hge
  have hacc : 1 / 2 + epsK δ (kBlocks n) ≤
      probWordRat (kBlocks n * n) (fun x => 𝒯.base.eval C x == fXor S.blockFn (kBlocks n) n x) := by
    have hcon : probWordRat (kBlocks n * n) (fun x => 𝒯.base.eval C x == S.hardLang x) =
        probWordRat (kBlocks n * n)
          (fun x => 𝒯.base.eval C x == fXor S.blockFn (kBlocks n) n x) := by
      apply avgWordRat_congr; intro x hx; dsimp only; rw [S.hardLang_eq_xor n hn x hx]
    rwa [← hcon]
  obtain ⟨H, hHvar, hHwf, hHunit, hHl1, hHnorm, hHsz⟩ :=
    clw20_thm1_14_approx_lin_sum_xor_lemma 𝒯 S.hδ0 S.hδ1 (kBlocks n) (S.hk_pos n) n
      S.blockFn C hvc hacc
  have hHsz' : H.circSize ≤ (Nat.ceil (((n : ℝ) + 2) /
      (2 * (etaStep δ (epsK δ (kBlocks n)) : ℝ) ^ 2)) + 1) *
      (sCirc n + kBlocks n * 𝒯.negPad) + 𝒯.constPad :=
    le_trans hHsz (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right hsz _)) _)
  have _hq1 := avg_prod_capp_error_bound n S.estAnd4 [H, H]
    (fun K hK => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
      rcases hK with rfl | rfl <;> exact ⟨hHvar, hHwf⟩)
    (S.errCAPP_nonneg n)
    (fun Cs hlen hCs => S.estAnd4_accurate n Cs (by rw [hlen]; simp) hCs)
  exact S.linSum_contradicts_afs n hn H hHvar hHwf hHunit hHl1 hHnorm hHsz'
/-- **Re-Anchored CLW20 Corollary 1.3 (`clocked_clw20_cor1_3_enp_ae_acc0_thr_inapprox`):**
Combines `clocked_clw20_thm1_2_enp_ae_avg_case_lb` with `PolyMethodSymPlusCAPP` and
`avgCase_inapprox_acc0_of_acc0_thr` to place `S.hardLang ∈ InClockedENP` with simultaneous
almost-everywhere average-case hardness against `ACC⁰_{d+1}[m] ∘ THR` and `ACC⁰_d[m]`. -/
theorem clocked_clw20_cor1_3_enp_ae_acc0_thr_inapprox {m d : Nat}
    {𝒯 : TypicalCircuitClass} (hbase : 𝒯.base = acc0ThrCircuitClass m (d + 1))
    {sCirc : Nat → Nat} {kBlocks : Nat → Nat} {δ : ℚ}
    (S : ClockedCLW20AvgCaseCAPPSystem 𝒯 sCirc kBlocks δ)
    {M_bound T_compile : Nat → Nat}
    (poly : PolyMethodSymPlusCAPP (acc0ThrCircuitClass m (d + 1))
      (fun r => sCirc r) (fun r => r / 4) M_bound T_compile)
    {sOut : Nat → Nat} {epsOut : Nat → ℚ}
    (hLift : (∀ n : Nat, S.threshold ≤ n → ∀ C : 𝒯.base.Circ,
      𝒯.base.varCount C = kBlocks n * n →
      𝒯.base.size C ≤ sCirc n →
      probWordRat (kBlocks n * n) (fun x => 𝒯.base.eval C x == S.hardLang x) <
        1 / 2 + epsK δ (kBlocks n)) →
      XorInapproxAE (acc0ThrCircuitClass m (d + 1)) (fun n => n + sOut n) epsOut S.hardLang) :
    InClockedENP S.hardLang ∧
    XorInapproxAE (acc0ThrCircuitClass m (d + 1)) (fun n => n + sOut n) epsOut S.hardLang ∧
    XorInapproxAE (acc0CircuitClass m d) sOut epsOut S.hardLang ∧
    (∀ C : (acc0ThrCircuitClass m (d + 1)).Circ,
      (acc0ThrCircuitClass m (d + 1)).size C ≤ sCirc ((acc0ThrCircuitClass m (d + 1)).varCount C) →
      let capp := polyMethodSymPlus_to_nontrivialCAPP poly
      |(capp.estimate C : ℚ) / (2 ^ ((acc0ThrCircuitClass m (d + 1)).varCount C) : ℚ) -
        probWordRat ((acc0ThrCircuitClass m (d + 1)).varCount C)
          ((acc0ThrCircuitClass m (d + 1)).eval C)| ≤ 1 / (capp.errDenom : ℚ)) := by
  have _ := hbase
  obtain ⟨hENP, hBlk⟩ := clocked_clw20_thm1_2_enp_ae_avg_case_lb S; have hThr := hLift hBlk
  exact ⟨hENP, hThr, avgCase_inapprox_acc0_of_acc0_thr hThr,
    fun C hsz => acc0Thr_polyMethod_capp_probWordRat poly C hsz⟩
/-- **Re-Anchored CLW20 Rigid-Matrix `P^{NP}` System (`ClockedCLW20RigidMatrixPNPSystem`):**
Replaces the collapsed unclocked `PNPMxWitness` with `ClockedPNPMxWitness` (`InClockedPNP` over
`Hema87.OracleProg` clocked by `polyConst * (n + 1) ^ polyDeg` on unary `1^n` with `InClockedNP`). -/
structure ClockedCLW20RigidMatrixPNPSystem (q : Nat) [Fact (Nat.Prime q)] (rBound sBound : Nat → Nat) where
  threshold : Nat
  decodeMat : (n : Nat) → Word → Matrix (Fin n) (Fin n) (ZMod q)
  genWord : Nat → Word
  in_pnp : ClockedPNPMxWitness genWord
  budget_ok : ∀ n ≥ threshold,
    q ^ (n * rBound n) * q ^ (rBound n * n) * (n * n * q + 1) ^ sBound n < q ^ (n * n)
  refutes_low_rank : ∀ n ≥ threshold,
    IsRigidMatrix n (rBound n) (sBound n) (ZMod q) (decodeMat n (genWord n))
/-- **Re-Anchored CLW20 Theorem 1.5 (`clocked_clw20_thm1_5_pnp_ae_rigid_matrices`):**
Every `ClockedCLW20RigidMatrixPNPSystem` certifies `InClockedPNP R.genWord` producing rigid
`n × n` matrices over `ZMod q` for all `n ≥ R.threshold`, paired with `matrix_rank_le_factor_uv`
and `rigid_matrix_exists_of_budget`. -/
theorem clocked_clw20_thm1_5_pnp_ae_rigid_matrices {q : Nat} [Fact (Nat.Prime q)]
    {rBound sBound : Nat → Nat} (R : ClockedCLW20RigidMatrixPNPSystem q rBound sBound) :
    InClockedPNP R.genWord ∧
    (∀ n ≥ R.threshold,
      IsRigidMatrix n (rBound n) (sBound n) (ZMod q) (R.decodeMat n (R.genWord n))) ∧
    (∀ (n : Nat) (B : Matrix (Fin n) (Fin n) (ZMod q)), B.rank ≤ rBound n →
      ∃ (U : Matrix (Fin n) (Fin (rBound n)) (ZMod q))
        (V : Matrix (Fin (rBound n)) (Fin n) (ZMod q)), B = U * V) ∧
    (∀ n ≥ R.threshold,
      ∃ H : Matrix (Fin n) (Fin n) (ZMod q), IsRigidMatrix n (rBound n) (sBound n) (ZMod q) H) :=
  ⟨⟨R.in_pnp⟩, R.refutes_low_rank, fun _ B hB => matrix_rank_le_factor_uv B hB,
    fun n hn => rigid_matrix_exists_of_budget n (rBound n) (sBound n) q (R.budget_ok n hn)⟩
/-- **Re-Anchored CLW20 Theorem 1.7 (`clocked_clw20_thm1_7_enp_ae_prob_deg_lb`):**
Almost-everywhere probabilistic `𝔽₂`-degree lower bound for genuinely clocked `L ∈ InClockedENP`
via `prob_f2_deg_averaging`. -/
theorem clocked_clw20_thm1_7_enp_ae_prob_deg_lb {d s : Nat → Nat} {eps err : Nat → ℚ}
    {L : Word → Bool} (hENP : InClockedENP L)
    (n₀ : Nat) (hHardAt : ∃ n₁ : Nat, ∀ n ≥ n₁, ∀ P : (f2PolyCircuitClass (d n)).Circ,
      (f2PolyCircuitClass (d n)).varCount P = n →
      (f2PolyCircuitClass (d n)).size P ≤ s n →
        probWordRat n (fun x => (f2PolyCircuitClass (d n)).eval P x == L x) < 1 / 2 + eps n)
    (heps : ∀ n : Nat, 1 / 2 + eps n ≤ 1 - err n) :
    InClockedENP L ∧
    (∃ n₁ : Nat, ∀ n ≥ max n₀ n₁, ∀ dist : List (f2PolyCircuitClass (d n)).Circ, dist ≠ [] →
      (∀ P ∈ dist, (f2PolyCircuitClass (d n)).varCount P = n) →
      (∀ P ∈ dist, (f2PolyCircuitClass (d n)).size P ≤ s n) →
      ((dist.map fun P =>
        probWordRat n (fun x => (f2PolyCircuitClass (d n)).eval P x == L x)).sum) /
          (dist.length : ℚ) < 1 - err n) := by
  obtain ⟨n₁, hn₁⟩ := hHardAt
  refine ⟨hENP, n₁, fun n hn dist hne hvc hsz => ?_⟩
  by_contra hbad; push Not at hbad
  obtain ⟨P, _, hPvc, hPsz, hPp⟩ := prob_f2_deg_averaging L dist hne hvc hsz hbad
  have hlt := hn₁ n (le_trans (le_max_right _ _) hn) P hPvc hPsz; have herr := heps n; linarith
/-- **Re-Anchored CLW20 Theorem 1.8 (`clocked_clw20_thm1_8_f2_deg_correlation_lb`):**
Almost-everywhere `𝔽₂`-degree correlation bound `< 1/2 + epsK δ (kBlocks n)` for genuinely
clocked `S.hardLang ∈ InClockedENP`. -/
theorem clocked_clw20_thm1_8_f2_deg_correlation_lb {𝒯 : TypicalCircuitClass}
    {d : Nat → Nat} {sCirc kBlocks : Nat → Nat} {δ : ℚ}
    (S : ClockedCLW20AvgCaseCAPPSystem 𝒯 sCirc kBlocks δ)
    (hEmbed : ∀ (n : Nat) (P : (f2PolyCircuitClass (d n)).Circ),
      (f2PolyCircuitClass (d n)).varCount P = kBlocks n * n →
      (f2PolyCircuitClass (d n)).size P ≤ sCirc n →
      ∃ C : 𝒯.base.Circ, 𝒯.base.varCount C = kBlocks n * n ∧
        𝒯.base.size C ≤ sCirc n ∧
        ∀ x : Word, x.length = kBlocks n * n →
          𝒯.base.eval C x = (f2PolyCircuitClass (d n)).eval P x) :
    InClockedENP S.hardLang ∧
    ∀ n ≥ S.threshold, ∀ P : (f2PolyCircuitClass (d n)).Circ,
      (f2PolyCircuitClass (d n)).varCount P = kBlocks n * n →
      (f2PolyCircuitClass (d n)).size P ≤ sCirc n →
      probWordRat (kBlocks n * n)
        (fun x => (f2PolyCircuitClass (d n)).eval P x == S.hardLang x) <
        1 / 2 + epsK δ (kBlocks n) := by
  obtain ⟨hENP, hBlk⟩ := clocked_clw20_thm1_2_enp_ae_avg_case_lb S
  refine ⟨hENP, fun n hn P hPvc hPsz => ?_⟩
  obtain ⟨C, hCvc, hCsz, hCeq⟩ := hEmbed n P hPvc hPsz
  have heq : probWordRat (kBlocks n * n)
      (fun x => (f2PolyCircuitClass (d n)).eval P x == S.hardLang x) =
      probWordRat (kBlocks n * n) (fun x => 𝒯.base.eval C x == S.hardLang x) := by
    apply avgWordRat_congr; intro x hx; dsimp only; rw [hCeq x hx]
  rw [heq]; exact hBlk n hn C hCvc hCsz
/-- **Re-Anchored CLW20 Theorem 1.9 (`clocked_clw20_thm1_9_enp_ae_prg_acc0`):**
Almost-everywhere `InClockedENP` Nisan–Wigderson pseudorandom generator fooling size-`s`
`B2Circuit`s (and `ACC⁰_d[m]` circuits compiling into size-`s` `B2Circuit`s) with bias
`< 1 / invEps`. -/
theorem clocked_clw20_thm1_9_enp_ae_prg_acc0 {L : Word → Bool} (hENP : InClockedENP L)
    {sBound : Nat → Nat} {invEpsBound : Nat → Nat}
    (hHard : ∀ n : Nat, ∀ C : b2CircuitClass.Circ,
      b2CircuitClass.varCount C = n → b2CircuitClass.size C ≤ sBound n →
        probWordRat n (fun x => b2CircuitClass.eval C x == L x) <
          1 / 2 + 1 / (invEpsBound n : ℚ))
    {q ℓ a s invEps : Nat} (hprime : Nat.Prime q) (hq : ℓ ≤ q)
    (hs_le : s + 3 * q ^ (a + 1) * 2 ^ a ≤ sBound ℓ)
    (hinv_le : invEps * q ^ (a + 1) ≤ invEpsBound ℓ)
    (hinv_ge : 1 ≤ invEps) :
    InClockedENP L ∧
    let f : (Fin ℓ → Bool) → Bool := fun v => L (finVecToWord v)
    FoolsB2Circuits (q ^ 2) (q ^ (a + 1)) (nwGen (polyNWDesign q ℓ a hq hprime.pos) f) s invEps := by
  refine ⟨hENP, ?_⟩
  intro f; have hInvPos' : 1 ≤ invEps * q ^ (a + 1) := Nat.mul_pos hinv_ge (Nat.pow_pos hprime.pos)
  have hAvgHard : IsAvgCaseHardB2 ℓ (s + 3 * q ^ (a + 1) * 2 ^ a) (invEps * q ^ (a + 1)) f := by
    apply probWordRat_lt_implies_isAvgCaseHardB2 hInvPos'
    intro C hCvc hCsz; have hlt := hHard ℓ C hCvc (le_trans hCsz hs_le)
    have hdiv : (1 : ℚ) / (invEpsBound ℓ : ℚ) ≤ 1 / ((invEps * q ^ (a + 1) : Nat) : ℚ) :=
      one_div_le_one_div_of_le (by exact_mod_cast hInvPos') (by exact_mod_cast hinv_le)
    linarith
  exact polyNW_hardness_implies_prg hprime hq hAvgHard

end ClockedChenLyuWilliams20

end PNP.ClockedMW18CW19CLW20HierarchyRepair
