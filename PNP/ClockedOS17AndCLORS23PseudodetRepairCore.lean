/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.OS17PseudodeterministicModelCore
import PNP.OS17PSPACEWinWinAndNWGeneratorCore
import PNP.OS17SubexpConstructionsAndSharpnessTheorem
import PNP.CLORS23IOPolyPseudodeterministicPrimesTheorem
import PNP.HeytingFPBinaryBridge
import PNP.CuttingPlanesWordArith
import PNP.ClockedAlternationCore
import PNP.ImpagliazzoFiveWorldsCore
import PNP.HiraharaBerlekampWelchCore
import PNP.BFTNonrelativizingMAExpCore
import PNP.HardnessVsRandomnessNW
import PNP.ClockedOS17AndCLORS23PseudodetRepairBase

/-!
# Clocked Repair Core of `OS '17` Subexponential Search & `CLORS '23` Pseudodet Primes

This additive module (Part 2 of 2, importing `PNP.ClockedOS17AndCLORS23PseudodetRepairBase`)
implements the remaining re-anchored theorems (`Section 5B–5C`):

1. **Exponential Register Clock (`expClockR`):** compiles a 6-register `RProg` clock computing
   the scale fuel `2 ^ D` and running `expClockR_run` in polynomial-in-`2^D` steps and tape.
2. **Nisan–Wigderson First-Seed Scanner (`clockedOS17NWSearchProg`):** compiles the polynomial-graph
   evaluator and multi-scale seed search over `expClockR`, proving
   `clockedOS17NWSearchProg_time_subexp` and `clockedOS17NWSearchProg_hits_of_avgCaseHard`.
3. **Re-Anchored Dichotomies & `CLORS '23` Bridges:** proves `clocked_os17_win_win_dichotomy`,
   `clocked_os17_io_subexp_zeroErrorPseudoDet`, `clocked_os17_subexp_prime_construction`,
   and `clocked_clors23_io_pseudodet_primes_bridge`.
-/

set_option autoImplicit false

namespace PNP.ClockedOS17AndCLORS23PseudodetRepairCore

open scoped BigOperators
open PNP.OracleCircuit (Word)
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff wordsOfLen_length)
open PNP.ClockedAlternationCore
  (bmEvaluate bmEvaluate_eq_evaluate bmEvaluate_mono_fuel bmTuple2 bmTuple3)
open PNP.HeytingRefutationLattice
  (pairWord unpairWord fstWord sndWord pairWord_length fstWord_pairWord sndWord_pairWord
   fstWord_length_le sndWord_length_le unpairWord_pairWord pairWord_inj)
open PNP.HeytingFPBinaryBridge
  (evalTransducer evalTransducer_spec haltWordOutput isHaltConfig tapeWord readTapePrefix
   BMTransducerWitness BMPolyTimeFn BMPolyTimeFn.of_eq BMDeciderWitness BMDecidableInP
   CorePolyTimeFn corePolyTimeFn_iff_bmPolyTimeFn core_id core_const core_comp core_pair
   core_append core_eq core_ite core_iteBool core_fst core_snd core_tailW core_consBit
   core_headBit core_isNil core_loopBits_bounded core_polyBudget_of
   bmDecider_to_coreWordExpr_polyTimeFn bmPolyTimeFn_evalBMCodeBounded
   core_evalBMCodeBounded evalBMCodeBounded evalBMCodeBounded_eq encBMProg
   SProg SState SRuns SRun compileSProg compileSProg_exec
   RProg RState RRuns RRun compileRProg compileRProg_runs initSState initRState rtotalLen
   shiftBMRow stoList warena wslot blanks rView supd totalLen)
open PNP.CuttingPlanesWordArith
  (encodeNatB decodeNatB decodeNatB_nil decodeNatB_cons decodeNatB_encodeNatB
   isCanonNatB isCanonNatB_encodeNatB trimZerosW trimZerosW_spec
   core_trimZerosW_of core_isCanonNatB_of addNatB addNatB_spec core_addNatB_of
   subNatB subNatB_spec core_subNatB_of ltNatB ltNatB_iff core_ltNatB_of
   mulNatB mulNatB_spec core_mulNatB_of core_fst_of core_snd_of core_tailW_of
   core_isNil_of core_consBit_of core_headBool_of core_notW core_orW core_xorW core_revW_of)
open PNP.OS17PseudodeterministicModelCore
open PNP.OS17PSPACEWinWinAndNWGeneratorCore
open PNP.OS17SubexpConstructionsAndSharpnessTheorem
open PNP.CLORS23IOPolyPseudodeterministicPrimesTheorem
open PNP.BFTNonrelativizingMAExpCore
  (setR6 rtotalLen_setR6 makePairR makePairR_run filter_length_le_of_imp_local)
open PNP.ImpagliazzoFiveWorldsCore (core_boundedIndexFold unaryLe unaryLe_eq core_unaryLe)
open PNP.HiraharaBerlekampWelchCore
  (uDivMod uDivMod_eq core_uDivMod uAddMod zmod_uAddMod_eq core_uAddMod
   uMulMod zmod_uMulMod_eq core_uMulMod tableauToB2 tableauToB2_spec)
open PNP.Nisan91AC0DesignCore (polyCoeff evalPolyAt pairToFinSq polyGraphSet polyDesignFull)
open PNP.HardnessVsRandomnessNW
  (finsetElems mem_finsetElems finsetElems_nodup restrictBit nwGen evalB2Fin finVecToWord
   finVecToWord_length)
open PNP.NearMaxCircuitAndLinearBounds (wordToNat)
open PNP.ClockedOS17AndCLORS23PseudodetRepairBase

/-! ## Section 5B–5C: Exponential Clock & Re-Anchored `OS '17` / `CLORS '23` Core Theorems -/

section ReAnchoredOS17AndCLORS23

private abbrev r0 : Fin 6 := 0
private abbrev r1 : Fin 6 := 1
private abbrev r2 : Fin 6 := 2
private abbrev r4 : Fin 6 := 4
private abbrev r5 : Fin 6 := 5

private theorem setR6_0 (a b c d e f : Word) : setR6 a b c d e f r0 = a := rfl
private theorem setR6_1 (a b c d e f : Word) : setR6 a b c d e f r1 = b := rfl
private theorem setR6_2 (a b c d e f : Word) : setR6 a b c d e f r2 = c := rfl
private theorem setR6_4 (a b c d e f : Word) : setR6 a b c d e f r4 = e := rfl
private theorem setR6_5 (a b c d e f : Word) : setR6 a b c d e f r5 = f := rfl
private theorem supd_setR6_0 (a b c d e f x : Word) :
    supd (setR6 a b c d e f) r0 x = setR6 x b c d e f := by funext i; fin_cases i <;> rfl
private theorem supd_setR6_1 (a b c d e f x : Word) :
    supd (setR6 a b c d e f) r1 x = setR6 a x c d e f := by funext i; fin_cases i <;> rfl
private theorem supd_setR6_2 (a b c d e f x : Word) :
    supd (setR6 a b c d e f) r2 x = setR6 a b x d e f := by funext i; fin_cases i <;> rfl
private theorem supd_setR6_4 (a b c d e f x : Word) :
    supd (setR6 a b c d e f) r4 x = setR6 a b c d x f := by funext i; fin_cases i <;> rfl
private theorem supd_setR6_5 (a b c d e f x : Word) :
    supd (setR6 a b c d e f) r5 x = setR6 a b c d e x := by funext i; fin_cases i <;> rfl

private def halveBodyR (r tmp : Fin 6) : RProg 6 := .popBit r .nop (.pushBit tmp true) (.pushBit tmp true)
private def halveStepR (src dst : Fin 6) : RProg 6 := .whilePop src (halveBodyR src dst) (halveBodyR src dst)
private def halveMoveR (r tmp : Fin 6) : RProg 6 := .seq (halveStepR r tmp) (.seq (.copyTo tmp r) (.clear tmp))
private def repeatR : Nat → RProg 6 → RProg 6
  | 0, _ => .nop
  | n + 1, p => .seq p (repeatR n p)
private def ifNonEmptyR0 (dst : Fin 6) : RProg 6 :=
  .popBit r0 .nop (.seq (.pushBit r0 false) (.pushBit dst true)) (.seq (.pushBit r0 true) (.pushBit dst true))
private def doubleR (dst tmp : Fin 6) : RProg 6 := .seq (.copyTo dst tmp) (.seq (.appendTo tmp dst) (.clear tmp))
private def pow2LoopR (src dst tmp : Fin 6) : RProg 6 := .whilePop src (doubleR dst tmp) (doubleR dst tmp)
private def mulLoopR (cnt src acc : Fin 6) : RProg 6 := .whilePop cnt (.appendTo src acc) (.appendTo src acc)
private def expClockStageA : RProg 6 :=
  .seq (.copyTo r0 r4) (.seq (.copyTo r0 r5) (.seq (halveMoveR r0 r2) (halveMoveR r0 r2)))
private def expClockStageB (k : Nat) : RProg 6 :=
  .whilePop r5 (.seq (repeatR (4 * k) (halveMoveR r0 r2)) (ifNonEmptyR0 r1))
    (.seq (repeatR (4 * k) (halveMoveR r0 r2)) (ifNonEmptyR0 r1))
private def expClockStageC : RProg 6 :=
  .seq (.clear r0) (.seq (.pushBit r0 true) (.seq (pow2LoopR r1 r0 r2) (.seq (.copyTo r0 r2) (mulLoopR r2 r0 r1))))
private def expClockStageD (cF : Nat) : RProg 6 :=
  .seq (.clear r0) (.seq (repeatR (5 * cF + 20) (.appendTo r1 r0)) (.seq (.clear r1) (.pushBit r1 true)))
private def expClockStageE : RProg 6 :=
  .seq (pow2LoopR r0 r1 r2) (.seq (.copyTo r4 r0) (.seq (.clear r4) makePairR))

/-- Physical 6-register `RProg` exponential clock `expClockR k cF`: on input `x` of length `N`,
computes `b` with `2^(4*k*b) ≤ N/4 < 2^(4*k*(b+1))`, `m₂ = 2^b`, `D = (5*cF + 20)*m₂^2`, and
`fuelW = 1^(2^D)`, returning `pairWord x fuelW` in register `0`. -/
def expClockR (k cF : Nat) : RProg 6 :=
  .seq expClockStageA (.seq (expClockStageB k) (.seq expClockStageC (.seq (expClockStageD cF) expClockStageE)))

private theorem halveStepR_02_run : ∀ (a b c d e f : Word),
    RRun (halveStepR r0 r2) (setR6 a b c d e f)
      (setR6 [] b (List.replicate (a.length / 2) true ++ c) d e f)
      (2 * a.length + 1) (a.length + b.length + c.length + d.length + e.length + f.length + 1)
  | [], b, c, d, e, f => by
      have hw := RRun.whileNil (p0 := halveBodyR r0 r2) (p1 := halveBodyR r0 r2)
        (setR6_0 [] b c d e f)
      rw [rtotalLen_setR6] at hw; exact hw.mono le_rfl (by simp)
  | [x], b, c, d, e, f => by
      have hpn := RRun.popBitNil (p0 := .pushBit r2 true) (p1 := .pushBit r2 true)
        (setR6_0 [] b c d e f) (RRun.nop (setR6 [] b c d e f))
      rw [rtotalLen_setR6] at hpn
      have hbody : RRun (if x then halveBodyR r0 r2 else halveBodyR r0 r2)
          (supd (setR6 [x] b c d e f) r0 []) (setR6 [] b c d e f) 1
          (b.length + c.length + d.length + e.length + f.length) := by
        rw [supd_setR6_0]
        cases x <;> exact hpn.mono le_rfl (by simp only [List.length_nil, Nat.zero_add, max_self]; omega)
      have hnil := RRun.whileNil (p0 := halveBodyR r0 r2) (p1 := halveBodyR r0 r2) (setR6_0 [] b c d e f)
      rw [rtotalLen_setR6] at hnil
      have hw := RRun.whileCons (setR6_0 [x] b c d e f) hbody hnil; rw [rtotalLen_setR6] at hw
      rw [show List.replicate ([x].length / 2) true ++ c = c by simp]
      exact hw.mono (by simp only [List.length_singleton]; omega) (by
        simp only [List.length_singleton, List.length_nil]
        repeat' apply max_le
        all_goals omega)
  | x :: y :: rest, b, c, d, e, f => by
      have ih := halveStepR_02_run rest b (true :: c) d e f
      have hp := RRun.pushBit r2 true (setR6 rest b c d e f); rw [setR6_2, supd_setR6_2, rtotalLen_setR6] at hp
      have hpc := RRun.popBitCons (pN := .nop) (p0 := .pushBit r2 true) (p1 := .pushBit r2 true)
        (setR6_0 (y :: rest) b c d e f) (by rw [supd_setR6_0]; cases y <;> exact hp)
      rw [rtotalLen_setR6] at hpc
      have hpop : RRun (if x then halveBodyR r0 r2 else halveBodyR r0 r2)
          (supd (setR6 (x :: y :: rest) b c d e f) r0 (y :: rest)) (setR6 rest b (true :: c) d e f)
          2 (rest.length + b.length + c.length + d.length + e.length + f.length + 2) := by
        rw [supd_setR6_0]; cases x <;> exact hpc.mono le_rfl (by simp only [List.length_cons]; apply max_le <;> omega)
      have hw := RRun.whileCons (setR6_0 (x :: y :: rest) b c d e f) hpop ih; rw [rtotalLen_setR6] at hw
      rw [show List.replicate (rest.length / 2) true ++ true :: c =
          List.replicate ((rest.length + 2) / 2) true ++ c by
        rw [show (rest.length + 2) / 2 = rest.length / 2 + 1 by omega,
          List.replicate_succ', List.append_assoc]; rfl] at hw
      refine hw.mono ?_ ?_ <;> simp only [List.length_cons]
      · omega
      · repeat' apply max_le
        all_goals omega

private theorem halveMoveR_02_run (a b d e f : Word) :
    RRun (halveMoveR r0 r2) (setR6 a b [] d e f) (setR6 (List.replicate (a.length / 2) true) b [] d e f)
      (2 * a.length + 3) (2 * a.length + b.length + d.length + e.length + f.length + 1) := by
  have h1 := halveStepR_02_run a b [] d e f
  simp only [List.append_nil, List.length_nil, Nat.add_zero] at h1
  have h2 := RRun.copyTo (by decide : r2 ≠ r0) (setR6 [] b (List.replicate (a.length / 2) true) d e f)
  rw [setR6_2, supd_setR6_0, rtotalLen_setR6] at h2
  have h3 := RRun.clear r2
    (setR6 (List.replicate (a.length / 2) true) b (List.replicate (a.length / 2) true) d e f)
  rw [supd_setR6_2, rtotalLen_setR6] at h3; simp only [List.length_nil, List.length_replicate] at h2 h3
  exact (h1.seq (h2.seq h3)).mono (by omega) (max_le (by omega) (max_le (by omega) (by omega)))

private theorem repeatR_halve02_run : ∀ (t len : Nat) (b d e f : Word),
    RRun (repeatR t (halveMoveR r0 r2)) (setR6 (List.replicate len true) b [] d e f)
      (setR6 (List.replicate (len / 2 ^ t) true) b [] d e f) (t * (2 * len + 3))
      (2 * len + b.length + d.length + e.length + f.length + 1)
  | 0, len, b, d, e, f => by
      simp only [repeatR, Nat.zero_mul, Nat.pow_zero, Nat.div_one]
      have h0 := RRun.nop (setR6 (List.replicate len true) b [] d e f); rw [rtotalLen_setR6] at h0
      exact h0.mono le_rfl (by simp only [List.length_replicate, List.length_nil]; omega)
  | t + 1, len, b, d, e, f => by
      have h1 := halveMoveR_02_run (List.replicate len true) b d e f; rw [List.length_replicate] at h1
      have h2 := repeatR_halve02_run t (len / 2) b d e f
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm 2 (2 ^ t), ← pow_succ] at h2
      have hmul : t * (2 * (len / 2) + 3) ≤ t * (2 * len + 3) := Nat.mul_le_mul_left t (by omega)
      rw [Nat.succ_mul]; exact (h1.seq h2).mono (by omega) (max_le (by omega) (by omega))

private theorem pushBit01_run (hd : Bool) (tl b d e f : Word) :
    RRun (.seq (.pushBit r0 hd) (.pushBit r1 true)) (setR6 tl b [] d e f)
      (setR6 (hd :: tl) (true :: b) [] d e f) 2
      ((hd :: tl).length + b.length + d.length + e.length + f.length + 1) := by
  have h1 := RRun.pushBit r0 hd (setR6 tl b [] d e f); rw [setR6_0, supd_setR6_0, rtotalLen_setR6] at h1
  have h2 := RRun.pushBit r1 true (setR6 (hd :: tl) b [] d e f)
  rw [setR6_1, supd_setR6_1, rtotalLen_setR6] at h2
  exact (h1.seq h2).mono le_rfl (by simp only [List.length_cons, List.length_nil]; exact max_le (by omega) (by omega))

private theorem ifNonEmptyR0_1_run (a b d e f : Word) :
    RRun (ifNonEmptyR0 r1) (setR6 a b [] d e f) (setR6 a (if a.isEmpty then b else true :: b) [] d e f)
      3 (a.length + b.length + d.length + e.length + f.length + 1) := by
  cases a with
  | nil =>
      have hpb := RRun.popBitNil (p0 := .seq (.pushBit r0 false) (.pushBit r1 true))
        (p1 := .seq (.pushBit r0 true) (.pushBit r1 true)) (setR6_0 [] b [] d e f) (RRun.nop _)
      rw [rtotalLen_setR6] at hpb; exact hpb.mono (by omega) (by simp only [List.length_nil]; omega)
  | cons hd tl =>
      have hs : RRun (if hd then .seq (.pushBit r0 true) (.pushBit r1 true)
            else .seq (.pushBit r0 false) (.pushBit r1 true))
          (supd (setR6 (hd :: tl) b [] d e f) r0 tl) (setR6 (hd :: tl) (true :: b) [] d e f)
          2 ((hd :: tl).length + b.length + d.length + e.length + f.length + 1) := by
        rw [supd_setR6_0]; cases hd <;> exact pushBit01_run _ _ _ _ _ _
      have hpb := RRun.popBitCons (pN := .nop) (setR6_0 (hd :: tl) b [] d e f) hs
      rw [rtotalLen_setR6] at hpb
      exact hpb.mono le_rfl (by simp only [List.length_cons, List.length_nil]; apply max_le <;> omega)

private def divStepCount : Nat → Nat → Nat → Nat
  | 0, _, _ => 0 | c + 1, u, s => if u / 2 ^ s = 0 then 0 else 1 + divStepCount c (u / 2 ^ s) s
private theorem divStepCount_zero : ∀ c s : Nat, divStepCount c 0 s = 0
  | 0, _ => rfl | _ + 1, _ => by simp [divStepCount]
private theorem divStepCount_le : ∀ c u s : Nat, divStepCount c u s ≤ c
  | 0, _, _ => le_rfl
  | c + 1, u, s => by
      simp only [divStepCount]; split_ifs <;> have := divStepCount_le c (u / 2 ^ s) s <;> omega
private theorem divStepCount_pow_le : ∀ c u s : Nat, 2 ^ (s * divStepCount c u s) ≤ max 1 u
  | 0, u, _ => by simp [divStepCount]
  | c + 1, u, s => by
      unfold divStepCount; by_cases h0 : u / 2 ^ s = 0
      · simp only [h0, ↓reduceIte, Nat.mul_zero, pow_zero]; exact le_max_left 1 u
      · have ih := divStepCount_pow_le c (u / 2 ^ s) s
        rw [Nat.max_eq_right (Nat.pos_of_ne_zero h0)] at ih
        simp only [h0, ↓reduceIte, Nat.mul_add, Nat.mul_one, pow_add]
        exact le_trans (Nat.mul_le_mul_left _ ih) (le_trans (Nat.mul_div_le u (2 ^ s)) (le_max_right 1 u))
private theorem divStepCount_lt_pow_succ :
    ∀ c u s : Nat, u / 2 ^ (s * c) = 0 → u < 2 ^ (s * (divStepCount c u s + 1))
  | 0, u, _, h => by simp at h; subst h; exact Nat.two_pow_pos _
  | c + 1, u, s, h => by
      unfold divStepCount; by_cases h0 : u / 2 ^ s = 0
      · simp only [h0, ↓reduceIte, Nat.zero_add, Nat.mul_one]; by_contra hge
        have := Nat.div_pos (not_lt.mp hge) (Nat.two_pow_pos s); omega
      · simp only [h0, ↓reduceIte]
        have h' : (u / 2 ^ s) / 2 ^ (s * c) = 0 := by
          rwa [Nat.div_div_eq_div_mul, ← pow_add, show s + s * c = s * (c + 1) by ring]
        have hlt := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s)).mp (divStepCount_lt_pow_succ c _ s h')
        rwa [← pow_add,
          show s * (divStepCount c (u / 2 ^ s) s + 1) + s =
            s * (1 + divStepCount c (u / 2 ^ s) s + 1) by ring] at hlt
private theorem divStepCount_div_eq_zero {c u s : Nat} (hs : 1 ≤ s) (hu : u ≤ c) :
    u / 2 ^ (s * c) = 0 := by
  have := Nat.lt_two_pow_self (n := c)
  have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.le_mul_of_pos_left c hs)
  exact Nat.div_eq_of_lt (by omega)

private theorem whilePop_halve_count_run (k : Nat) :
    ∀ (cnt : Word) (u b : Nat) (e : Word),
      RRun (expClockStageB k) (setR6 (List.replicate u true) (List.replicate b true) [] [] e cnt)
        (setR6 (List.replicate (u / 2 ^ (4 * k * cnt.length)) true)
          (List.replicate (b + divStepCount cnt.length u (4 * k)) true) [] [] e [])
        ((cnt.length + 1) * (4 * k * (2 * u + 3) + 5)) (2 * u + b + cnt.length + e.length + 3)
  | [], u, b, e => by
      have hw := RRun.whileNil (p0 := .seq (repeatR (4 * k) (halveMoveR r0 r2)) (ifNonEmptyR0 r1))
        (p1 := .seq (repeatR (4 * k) (halveMoveR r0 r2)) (ifNonEmptyR0 r1))
        (setR6_5 (List.replicate u true) (List.replicate b true) [] [] e [])
      rw [rtotalLen_setR6] at hw
      simpa [expClockStageB, divStepCount] using hw.mono (by omega) (by simp; omega)
  | bit :: cs, u, b, e => by
      set u' := u / 2 ^ (4 * k); set db := if u' = 0 then 0 else 1
      have h1 := repeatR_halve02_run (4 * k) u (List.replicate b true) [] e cs
      rw [List.length_replicate, List.length_nil, Nat.add_zero] at h1
      have h2 := ifNonEmptyR0_1_run (List.replicate u' true) (List.replicate b true) [] e cs
      have hif : (if (List.replicate u' true).isEmpty then List.replicate b true
          else true :: List.replicate b true) = List.replicate (b + db) true := by
        by_cases hu0 : u' = 0
        · simp [db, hu0]
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hu0
          simp only [hm, List.replicate_succ, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          simp [db, hu0, List.replicate_succ]
      rw [hif] at h2; have hu'_le : u' ≤ u := Nat.div_le_self u _
      have hbody : RRun (if bit then .seq (repeatR (4 * k) (halveMoveR r0 r2)) (ifNonEmptyR0 r1)
            else .seq (repeatR (4 * k) (halveMoveR r0 r2)) (ifNonEmptyR0 r1))
          (supd (setR6 (List.replicate u true) (List.replicate b true) [] [] e (bit :: cs)) r5 cs)
          (setR6 (List.replicate u' true) (List.replicate (b + db) true) [] [] e cs)
          (4 * k * (2 * u + 3) + 3) (2 * u + b + cs.length + e.length + 2) := by
        rw [supd_setR6_5]
        cases bit <;> exact (h1.seq h2).mono le_rfl
          (by simp only [List.length_replicate, List.length_nil]; apply max_le <;> omega)
      have hw := RRun.whileCons
        (setR6_5 (List.replicate u true) (List.replicate b true) [] [] e (bit :: cs))
        hbody (whilePop_halve_count_run k cs u' (b + db) e)
      rw [rtotalLen_setR6] at hw
      have hdiv : u' / 2 ^ (4 * k * cs.length) = u / 2 ^ (4 * k * (bit :: cs).length) := by
        rw [Nat.div_div_eq_div_mul, ← pow_add, List.length_cons, Nat.mul_succ, Nat.add_comm]
      have hsum : b + db + divStepCount cs.length u' (4 * k) =
          b + divStepCount (bit :: cs).length u (4 * k) := by
        rw [List.length_cons, show divStepCount (cs.length + 1) u (4 * k) =
          if u' = 0 then 0 else 1 + divStepCount cs.length u' (4 * k) from rfl]
        have hif_div : (if u' = 0 then 0 else 1 + divStepCount cs.length u' (4 * k)) =
            db + divStepCount cs.length u' (4 * k) := by
          by_cases hu0 : u' = 0 <;> simp [db, hu0, divStepCount_zero]
        rw [hif_div]; omega
      rw [hdiv, hsum] at hw
      have ht_le := Nat.mul_le_mul_left (cs.length + 1)
        (Nat.add_le_add_right (Nat.mul_le_mul_left (4 * k) (by omega : 2 * u' + 3 ≤ 2 * u + 3)) 5)
      have hdb_le : db ≤ 1 := by dsimp only [db]; split_ifs <;> omega
      have htime : 4 * k * (2 * u + 3) + 3 + (cs.length + 1) * (4 * k * (2 * u' + 3) + 5) + 1 ≤
          ((bit :: cs).length + 1) * (4 * k * (2 * u + 3) + 5) := by
        rw [List.length_cons, Nat.add_mul (cs.length + 1) 1 _, Nat.one_mul]; omega
      refine hw.mono htime ?_; simp only [List.length_replicate, List.length_nil, List.length_cons]
      exact max_le (by omega) (max_le (by omega) (by omega))

private theorem supd_self6 (s : RState 6) (j : Fin 6) (v : Word) : supd s j v j = v := by simp only [supd, ↓reduceIte]
private theorem supd_ne6 (s : RState 6) {i j : Fin 6} (h : i ≠ j) (v : Word) : supd s j v i = s i := by
  simp only [supd, h, ↓reduceIte]
private theorem supd_idem6 (s : RState 6) (j : Fin 6) (u v : Word) : supd (supd s j u) j v = supd s j v := by
  funext i; by_cases hi : i = j <;> simp only [supd, hi, ↓reduceIte]
private theorem supd_eq_self6 (s : RState 6) {j : Fin 6} {v : Word} (h : s j = v) : supd s j v = s := by
  subst h; funext i; by_cases hi : i = j <;> simp only [supd, hi, ↓reduceIte]
private theorem supd_comm6 (s : RState 6) {i j : Fin 6} (h : i ≠ j) (u v : Word) :
    supd (supd s i u) j v = supd (supd s j v) i u := by
  funext x; unfold supd; by_cases h1 : x = i <;> by_cases h2 : x = j
  · exact False.elim (h (h1.symm.trans h2))
  · subst h1; simp [h2]
  · subst h2; simp [h1]
  · simp [h1, h2]
private theorem rtotalLen_supd6 {j : Fin 6} (s : RState 6) (w : Word) :
    rtotalLen (supd s j w) + (s j).length = rtotalLen s + w.length := by
  simpa [rtotalLen] using PNP.HeytingFPBinaryBridge.totalLen_supd s j w
private theorem doubleR_run {dst tmp : Fin 6} (hne : dst ≠ tmp) (s : RState 6) (ht : s tmp = []) :
    RRun (doubleR dst tmp) s (supd s dst (s dst ++ s dst)) 3 (rtotalLen s + 2 * (s dst).length) := by
  have h1 := RRun.copyTo hne s
  have hl1 : rtotalLen (supd s tmp (s dst)) = rtotalLen s + (s dst).length := by
    have := rtotalLen_supd6 s (s dst) (j := tmp); rw [ht, List.length_nil, Nat.add_zero] at this; exact this
  have hs1d : (supd s tmp (s dst)) dst = s dst := supd_ne6 s hne _
  have hs1t : (supd s tmp (s dst)) tmp = s dst := supd_self6 s tmp _
  have h2 := RRun.appendTo hne.symm (supd s tmp (s dst)); rw [hs1d, hs1t] at h2
  have hl2 : rtotalLen (supd (supd s tmp (s dst)) dst (s dst ++ s dst)) =
      rtotalLen s + 2 * (s dst).length := by
    have := rtotalLen_supd6 (supd s tmp (s dst)) (s dst ++ s dst) (j := dst)
    rw [hs1d, List.length_append] at this; omega
  have hl3 : rtotalLen (supd s dst (s dst ++ s dst)) = rtotalLen s + (s dst).length := by
    have := rtotalLen_supd6 s (s dst ++ s dst) (j := dst); rw [List.length_append] at this; omega
  have h3 := RRun.clear tmp (supd (supd s tmp (s dst)) dst (s dst ++ s dst))
  rw [show supd (supd (supd s tmp (s dst)) dst (s dst ++ s dst)) tmp [] = supd s dst (s dst ++ s dst) by
    rw [supd_comm6 _ hne, supd_idem6, supd_eq_self6 _ ht]] at h3
  rw [hl1] at h2; rw [hl2] at h3; exact (h1.seq (h2.seq h3)).mono le_rfl (by repeat' apply max_le; all_goals omega)

private theorem pow2LoopR_run {src dst tmp : Fin 6} (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp) :
    ∀ (cnt : Word) (a : Nat) (s : RState 6), s src = cnt → s dst = List.replicate a true → s tmp = [] →
      RRun (pow2LoopR src dst tmp) s (supd (supd s src []) dst (List.replicate (2 ^ cnt.length * a) true))
        (4 * cnt.length + 1) (rtotalLen s - a + 3 * 2 ^ cnt.length * a)
  | [], a, s, hs, hd, _ => by
      rw [List.length_nil, pow_zero, Nat.one_mul, ← hd, supd_eq_self6 _ hs, supd_eq_self6 _ rfl]
      have ha_le : a ≤ rtotalLen s := by
        have := rtotalLen_supd6 s [] (j := dst); rw [hd, List.length_replicate, List.length_nil] at this; omega
      exact (RRun.whileNil hs).mono (by omega) (by omega)
  | bit :: cs, a, s, hs, hd, ht => by
      have hs1_len : rtotalLen (supd s src cs) + 1 = rtotalLen s := by
        have := rtotalLen_supd6 s cs (j := src); rw [hs, List.length_cons] at this; omega
      have hs1d : (supd s src cs) dst = List.replicate a true := (supd_ne6 s hsd.symm cs).trans hd
      have hs1t : (supd s src cs) tmp = [] := (supd_ne6 s hst.symm cs).trans ht
      have ha_le : a ≤ rtotalLen s := by
        have := rtotalLen_supd6 s [] (j := dst); rw [hd, List.length_replicate, List.length_nil] at this; omega
      have hdbl := doubleR_run hdt (supd s src cs) hs1t
      rw [hs1d, ← List.replicate_add, show a + a = 2 * a by omega, List.length_replicate] at hdbl
      have hs2_len : rtotalLen (supd (supd s src cs) dst (List.replicate (2 * a) true)) + a =
          rtotalLen (supd s src cs) + 2 * a := by
        have := rtotalLen_supd6 (supd s src cs) (List.replicate (2 * a) true) (j := dst)
        rw [hs1d, List.length_replicate, List.length_replicate] at this; exact this
      have ih := pow2LoopR_run hsd hst hdt cs (2 * a) (supd (supd s src cs) dst (List.replicate (2 * a) true))
        (by rw [supd_ne6 _ hsd, supd_self6]) (supd_self6 _ _ _) ((supd_ne6 _ hdt.symm _).trans hs1t)
      have hfin : supd (supd (supd (supd s src cs) dst (List.replicate (2 * a) true)) src []) dst
          (List.replicate (2 ^ cs.length * (2 * a)) true) =
          supd (supd s src []) dst (List.replicate (2 ^ (bit :: cs).length * a) true) := by
        rw [supd_comm6 _ hsd.symm, supd_idem6, supd_idem6, List.length_cons, pow_succ, mul_assoc, mul_comm 2 a]
      have hpow2 : 3 * 2 ^ cs.length * (2 * a) = 3 * 2 ^ (bit :: cs).length * a := by
        rw [List.length_cons, pow_succ]; ring
      rw [hfin, show rtotalLen (supd (supd s src cs) dst (List.replicate (2 * a) true)) - 2 * a =
        rtotalLen s - a - 1 by omega, hpow2] at ih
      have hw := RRun.whileCons hs (by cases bit <;> exact hdbl : RRun (if bit then _ else _) _ _ _ _) ih
      have h3a_le : 3 * a ≤ 3 * 2 ^ (bit :: cs).length * a := by
        have hp : 2 ≤ 2 ^ (bit :: cs).length := by
          rw [List.length_cons, pow_succ]; exact Nat.le_mul_of_pos_left 2 (Nat.two_pow_pos _)
        nlinarith
      exact hw.mono (by simp only [List.length_cons]; omega) (by rw [← hs1_len]; repeat' apply max_le; all_goals omega)

private theorem mulLoopR_run {cnt src acc : Fin 6} (hcs : cnt ≠ src) (hca : cnt ≠ acc) (hsa : src ≠ acc) :
    ∀ (c : Word) (u v : Nat) (s : RState 6),
      s cnt = c → s src = List.replicate u true → s acc = List.replicate v true →
      RRun (mulLoopR cnt src acc) s (supd (supd s cnt []) acc (List.replicate (v + c.length * u) true))
        (2 * c.length + 1) (rtotalLen s + c.length * u)
  | [], u, v, s, hc, _, ha => by
      rw [List.length_nil, Nat.zero_mul, Nat.add_zero, ← ha, supd_eq_self6 _ hc, supd_eq_self6 _ rfl]
      exact RRun.whileNil hc
  | bit :: cs, u, v, s, hc, hs, ha => by
      have hs1_len : rtotalLen (supd s cnt cs) + 1 = rtotalLen s := by
        have := rtotalLen_supd6 s cs (j := cnt); rw [hc, List.length_cons] at this; omega
      have hs1_src : (supd s cnt cs) src = List.replicate u true := (supd_ne6 s hcs.symm _).trans hs
      have hs1_acc : (supd s cnt cs) acc = List.replicate v true := (supd_ne6 s hca.symm _).trans ha
      have happ := RRun.appendTo hsa (supd s cnt cs)
      rw [hs1_src, hs1_acc, ← List.replicate_add, List.length_replicate] at happ
      have hs2_len : rtotalLen (supd (supd s cnt cs) acc (List.replicate (u + v) true)) =
          rtotalLen (supd s cnt cs) + u := by
        have := rtotalLen_supd6 (supd s cnt cs) (List.replicate (u + v) true) (j := acc)
        rw [hs1_acc, List.length_replicate, List.length_replicate] at this; omega
      have ih := mulLoopR_run hcs hca hsa cs u (u + v) (supd (supd s cnt cs) acc (List.replicate (u + v) true))
        (by rw [supd_ne6 _ hca, supd_self6]) ((supd_ne6 _ hsa _).trans hs1_src) (supd_self6 _ _ _)
      have hfin : supd (supd (supd (supd s cnt cs) acc (List.replicate (u + v) true)) cnt []) acc
          (List.replicate (u + v + cs.length * u) true) =
          supd (supd s cnt []) acc (List.replicate (v + (bit :: cs).length * u) true) := by
        rw [supd_comm6 _ hca.symm, supd_idem6, supd_idem6, List.length_cons, Nat.succ_mul]
        congr 1; exact congrArg (fun m => List.replicate m true) (by omega)
      have hsu : u + cs.length * u = (bit :: cs).length * u := by rw [List.length_cons, Nat.succ_mul]; omega
      rw [hfin] at ih
      have hw := RRun.whileCons hc (by cases bit <;> exact happ : RRun (if bit then _ else _) _ _ _ _) ih
      exact hw.mono (by simp only [List.length_cons]; omega)
        (max_le (by omega) (max_le (by omega) (by rw [hs2_len, ← hsu]; omega)))

private theorem repeatAppendR_run {src dst : Fin 6} (hne : src ≠ dst) :
    ∀ (t u v : Nat) (s : RState 6), s src = List.replicate u true → s dst = List.replicate v true →
      RRun (repeatR t (.appendTo src dst)) s (supd s dst (List.replicate (v + t * u) true)) t (rtotalLen s + t * u)
  | 0, _, v, s, _, hd => by rw [Nat.zero_mul, Nat.add_zero, ← hd, supd_eq_self6 _ rfl]; exact RRun.nop s
  | t + 1, u, v, s, hs, hd => by
      have h1 := RRun.appendTo hne s; rw [hs, hd, ← List.replicate_add, List.length_replicate] at h1
      have hs1_len : rtotalLen (supd s dst (List.replicate (u + v) true)) = rtotalLen s + u := by
        have := rtotalLen_supd6 s (List.replicate (u + v) true) (j := dst)
        rw [hd, List.length_replicate, List.length_replicate] at this; omega
      have ih := repeatAppendR_run hne t u (u + v) (supd s dst (List.replicate (u + v) true))
        ((supd_ne6 s hne _).trans hs) (supd_self6 _ _ _)
      rw [supd_idem6, show u + v + t * u = v + (t + 1) * u by ring] at ih
      have htu : u + t * u = (t + 1) * u := by ring
      exact (h1.seq ih).mono (by omega) (max_le (by omega) (by rw [hs1_len, ← htu]; omega))

private theorem expClockR_run (k cF : Nat) (hk : 1 ≤ k) (x : Word) :
    let b := divStepCount x.length (x.length / 4) (4 * k); let m2 := 2 ^ b; let D := (5 * cF + 20) * m2 ^ 2
    ∃ T M s', SRuns (compileRProg (expClockR k cF)) (initSState 9 x) T M s' ∧
      s' 0 = pairWord x (List.replicate (2 ^ D) true) ∧ (∀ j : Fin 10, j.val ≠ 0 → s' j = []) ∧
      T ≤ 16 * ((x.length + 1) * (4 * k * (2 * x.length + 3) + 5) + 5 * cF + 4 * D +
        16 * x.length + 60) * ((4 * 2 ^ D + 10 * x.length + 3 * D + 20) + 1) ∧
      M ≤ 4 * (4 * 2 ^ D + 10 * x.length + 3 * D + 20) + 6 := by
  dsimp only; set b := divStepCount x.length (x.length / 4) (4 * k); set m2 := 2 ^ b
  set D := (5 * cF + 20) * m2 ^ 2
  have hb_pow := divStepCount_pow_le x.length (x.length / 4) (4 * k)
  have hm2_le_x : m2 ≤ x.length + 1 := by
    by_cases hb0 : b = 0
    · simp [m2, hb0]
    · have hx4 : 1 ≤ x.length / 4 := by
        by_contra hlt; have hz : x.length / 4 = 0 := by omega
        have hb_eq0 : b = 0 := by dsimp [b]; rw [hz, divStepCount_zero]
        exact hb0 hb_eq0
      rw [Nat.max_eq_right hx4] at hb_pow
      exact le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left b (by omega)))
        (le_trans hb_pow (by omega))
  have hb_le_x : b ≤ x.length := divStepCount_le x.length (x.length / 4) (4 * k)
  have hm2_ge1 : 1 ≤ m2 := Nat.one_le_two_pow; have hm2_sq : m2 ≤ m2 ^ 2 := by rw [sq]; exact Nat.le_mul_self m2
  have hm2_le_D : m2 ≤ D := by change m2 ≤ (5 * cF + 20) * m2 ^ 2; nlinarith
  have hm2sq_le_D : m2 ^ 2 ≤ D := by change m2 ^ 2 ≤ (5 * cF + 20) * m2 ^ 2; nlinarith
  have hD_le_2D : D ≤ 2 ^ D := Nat.le_of_lt Nat.lt_two_pow_self
  have hA1 := RRun.copyTo (by decide : r0 ≠ r4) (setR6 x [] [] [] [] [])
  rw [setR6_0, supd_setR6_4, rtotalLen_setR6] at hA1
  have hA2 := RRun.copyTo (by decide : r0 ≠ r5) (setR6 x [] [] [] x [])
  rw [setR6_0, supd_setR6_5, rtotalLen_setR6] at hA2
  have hA3 := halveMoveR_02_run x [] [] x x
  have hA4 := halveMoveR_02_run (List.replicate (x.length / 2) true) [] [] x x
  rw [List.length_replicate, Nat.div_div_eq_div_mul] at hA4
  have hA : RRun expClockStageA (setR6 x [] [] [] [] [])
      (setR6 (List.replicate (x.length / 4) true) [] [] [] x x) (4 * x.length + 10) (4 * x.length + 2) := by
    simp only [List.length_nil, Nat.add_zero] at hA1 hA2 hA3 hA4
    exact (hA1.seq (hA2.seq (hA3.seq hA4))).mono (by omega) (by repeat' apply max_le; all_goals omega)
  have hB := whilePop_halve_count_run k x (x.length / 4) 0 x; simp only [Nat.zero_add] at hB
  rw [divStepCount_div_eq_zero (by omega) (Nat.div_le_self _ _)] at hB
  have hC1 := RRun.clear r0 (setR6 (List.replicate 0 true) (List.replicate b true) [] [] x [])
  rw [supd_setR6_0, rtotalLen_setR6] at hC1
  have hC2 := RRun.pushBit r0 true (setR6 [] (List.replicate b true) [] [] x [])
  rw [setR6_0, supd_setR6_0, rtotalLen_setR6] at hC2
  have hC3 := pow2LoopR_run (by decide : r1 ≠ r0) (by decide : r1 ≠ r2) (by decide : r0 ≠ r2)
    (List.replicate b true) 1 (setR6 [true] (List.replicate b true) [] [] x []) rfl rfl rfl
  rw [List.length_replicate, Nat.mul_one, rtotalLen_setR6,
    show supd (supd (setR6 [true] (List.replicate b true) [] [] x []) r1 []) r0 (List.replicate m2 true) =
      setR6 (List.replicate m2 true) [] [] [] x [] by funext i; fin_cases i <;> rfl] at hC3
  have hC4 := RRun.copyTo (by decide : r0 ≠ r2) (setR6 (List.replicate m2 true) [] [] [] x [])
  rw [setR6_0, supd_setR6_2, rtotalLen_setR6] at hC4
  have hC5 := mulLoopR_run (by decide : r2 ≠ r0) (by decide : r2 ≠ r1) (by decide : r0 ≠ r1)
    (List.replicate m2 true) m2 0 (setR6 (List.replicate m2 true) [] (List.replicate m2 true) [] x []) rfl rfl rfl
  rw [List.length_replicate, Nat.zero_add, ← sq m2, rtotalLen_setR6,
    show supd (supd (setR6 (List.replicate m2 true) [] (List.replicate m2 true) [] x []) r2 []) r1
      (List.replicate (m2 ^ 2) true) =
      setR6 (List.replicate m2 true) (List.replicate (m2 ^ 2) true) [] [] x [] by funext i; fin_cases i <;> rfl] at hC5
  have hC : RRun expClockStageC (setR6 [] (List.replicate b true) [] [] x [])
      (setR6 (List.replicate m2 true) (List.replicate (m2 ^ 2) true) [] [] x [])
      (4 * b + 2 * m2 + 5) (4 * x.length + 3 * D + 6) := by
    simp only [List.length_nil, List.length_replicate, List.length_singleton, Nat.add_zero] at hC1 hC2 hC3 hC4 hC5
    exact (hC1.seq (hC2.seq (hC3.seq (hC4.seq hC5)))).mono (by omega) (by repeat' apply max_le; all_goals omega)
  have hD1 := RRun.clear r0 (setR6 (List.replicate m2 true) (List.replicate (m2 ^ 2) true) [] [] x [])
  rw [supd_setR6_0, rtotalLen_setR6] at hD1
  have hD2 := repeatAppendR_run (by decide : r1 ≠ r0) (5 * cF + 20) (m2 ^ 2) 0
    (setR6 [] (List.replicate (m2 ^ 2) true) [] [] x []) rfl rfl
  rw [Nat.zero_add, rtotalLen_setR6, supd_setR6_0] at hD2
  change RRun (repeatR (5 * cF + 20) (.appendTo r1 r0)) _
    (setR6 (List.replicate D true) (List.replicate (m2 ^ 2) true) [] [] x []) _ _ at hD2
  have hD3 := RRun.clear r1 (setR6 (List.replicate D true) (List.replicate (m2 ^ 2) true) [] [] x [])
  rw [supd_setR6_1, rtotalLen_setR6] at hD3
  have hD4 := RRun.pushBit r1 true (setR6 (List.replicate D true) [] [] [] x [])
  rw [setR6_1, supd_setR6_1, rtotalLen_setR6] at hD4
  have hD_stg : RRun (expClockStageD cF) (setR6 (List.replicate m2 true) (List.replicate (m2 ^ 2) true) [] [] x [])
      (setR6 (List.replicate D true) [true] [] [] x []) (5 * cF + 23) (x.length + 3 * D + 2) := by
    simp only [List.length_nil, List.length_replicate, Nat.add_zero] at hD1 hD2 hD3 hD4
    exact (hD1.seq (hD2.seq (hD3.seq hD4))).mono (by omega) (by repeat' apply max_le; all_goals omega)
  have hE1 := pow2LoopR_run (by decide : r0 ≠ r1) (by decide : r0 ≠ r2) (by decide : r1 ≠ r2)
    (List.replicate D true) 1 (setR6 (List.replicate D true) [true] [] [] x []) rfl rfl rfl
  rw [List.length_replicate, Nat.mul_one, rtotalLen_setR6,
    show supd (supd (setR6 (List.replicate D true) [true] [] [] x []) r0 []) r1 (List.replicate (2 ^ D) true) =
      setR6 [] (List.replicate (2 ^ D) true) [] [] x [] by funext i; fin_cases i <;> rfl] at hE1
  have hE2 := RRun.copyTo (by decide : r4 ≠ r0) (setR6 [] (List.replicate (2 ^ D) true) [] [] x [])
  rw [setR6_4, supd_setR6_0, rtotalLen_setR6] at hE2
  have hE3 := RRun.clear r4 (setR6 x (List.replicate (2 ^ D) true) [] [] x [])
  rw [supd_setR6_4, rtotalLen_setR6] at hE3
  have hE4 := makePairR_run x (List.replicate (2 ^ D) true) [] []
  have hE : RRun expClockStageE (setR6 (List.replicate D true) [true] [] [] x [])
      (setR6 (pairWord x (List.replicate (2 ^ D) true)) [] [] [] [] [])
      (4 * D + 3 * x.length + 12) (4 * 2 ^ D + 4 * x.length + D + 6) := by
    simp only [List.length_nil, List.length_replicate, List.length_singleton, Nat.add_zero] at hE1 hE2 hE3 hE4
    exact (hE1.seq (hE2.seq (hE3.seq hE4))).mono (by omega) (by repeat' apply max_le; all_goals omega)
  have hAll : RRun (expClockR k cF) (initRState 5 x)
      (setR6 (pairWord x (List.replicate (2 ^ D) true)) [] [] [] [] [])
      ((x.length + 1) * (4 * k * (2 * x.length + 3) + 5) + 5 * cF + 4 * D + 16 * x.length + 60)
      (4 * 2 ^ D + 10 * x.length + 3 * D + 20) := by
    rw [show initRState 5 x = setR6 x [] [] [] [] [] by funext i; fin_cases i <;> rfl]
    have hmul := Nat.mul_le_mul_left (x.length + 1)
      (Nat.add_le_add_right (Nat.mul_le_mul_left (4 * k) (by omega : 2 * (x.length / 4) + 3 ≤ 2 * x.length + 3)) 5)
    exact (hA.seq (hB.seq (hC.seq (hD_stg.seq hE)))).mono (by omega) (by repeat' apply max_le; all_goals omega)
  obtain ⟨t, m, ht, hm, hrr⟩ := hAll; obtain ⟨T, M, hT, hM, hsr⟩ := compileRProg_runs hrr
  let s_fin : SState 10 := fun i => if h : i.val < 6 then
    (setR6 (pairWord x (List.replicate (2 ^ D) true)) [] [] [] [] []) ⟨i.val, h⟩ else []
  have hinit_eq : (fun i : Fin 10 => if h : i.val < 6 then initRState 5 x ⟨i.val, h⟩ else []) =
      initSState 9 x := by
    funext i; unfold initRState initSState
    by_cases h0 : i.val = 0
    · simp [h0]
    · by_cases hn : i.val < 6 <;> simp [h0, hn]
  change SRuns (compileRProg (expClockR k cF))
    (fun i : Fin 10 => if h : i.val < 6 then initRState 5 x ⟨i.val, h⟩ else []) T M s_fin at hsr
  rw [hinit_eq] at hsr
  refine ⟨T, M, s_fin, hsr, rfl, ?_,
    le_trans hT (Nat.mul_le_mul (Nat.mul_le_mul_left 16 ht) (by omega)), by omega⟩
  intro j hj; dsimp only [s_fin]
  split_ifs with hlt
  · fin_cases j <;> simp_all [setR6]
  · rfl

private theorem repeatBlockW_length (cnt blk : Word) : (repeatBlockW cnt blk).length = cnt.length * blk.length := by
  have hlen : ∀ xs rem acc : Word, xs.length = rem.length →
      (sndWord (xs.foldl (fun st b => repeatBlockStep b st blk) (pairWord rem acc))).length =
        acc.length + xs.length * blk.length := by
    intro xs; induction xs with
    | nil => intro _ _ _; simp
    | cons _ tl ih =>
        intro rem acc h; cases rem with
        | nil => simp at h
        | cons b rt =>
            have hst : ∀ c : Bool, repeatBlockStep c (pairWord (b :: rt) acc) blk = pairWord rt (acc ++ blk) :=
              fun c => by cases c <;> simp [repeatBlockStep, fstWord_pairWord, sndWord_pairWord]
            rw [List.foldl_cons, hst]
            rw [ih rt (acc ++ blk) (by simp only [List.length_cons] at h; omega), List.length_append, List.length_cons]
            ring
  simpa [repeatBlockW] using hlen cnt cnt [] rfl

private theorem core_iteBoolBit {P : Word → Bool} {r : Word → Word}
    (hP : CorePolyTimeFn (fun x => [P x])) (hr : CorePolyTimeFn r) :
    CorePolyTimeFn (fun x => P x :: r x) :=
  (core_ite_bool hP (core_consBit_of hr true) (core_consBit_of hr false)).of_eq fun x => by
    cases P x <;> rfl

private def pow2CheckedStep (_ : Bool) (acc fuelW : Word) : Word :=
  if acc.isEmpty then [] else if unaryLe acc (sndWord (splitChunkW acc fuelW)) then acc ++ acc else []

private def pow2CheckedW (u fuelW : Word) : Word :=
  if fuelW.isEmpty then [] else u.foldl (fun acc bit => pow2CheckedStep bit acc fuelW) [true]

private theorem pow2CheckedW_spec (u fuelW : Word) :
    pow2CheckedW u fuelW = if 2 ^ u.length ≤ fuelW.length then List.replicate (2 ^ u.length) true else [] := by
  by_cases hf : fuelW.isEmpty
  · have hf0 : fuelW.length = 0 := List.isEmpty_iff_length_eq_zero.mp hf
    have hp : ¬ 2 ^ u.length ≤ fuelW.length := by have := Nat.one_le_two_pow (n := u.length); omega
    simp [pow2CheckedW, hf, hp]
  · have hpos : 1 ≤ fuelW.length := by cases fuelW with | nil => simp at hf | cons _ _ => simp
    have hgen : ∀ (xs : Word) (a : Nat), 1 ≤ a → a ≤ fuelW.length →
        xs.foldl (fun acc bit => pow2CheckedStep bit acc fuelW) (List.replicate a true) =
          if a * 2 ^ xs.length ≤ fuelW.length then List.replicate (a * 2 ^ xs.length) true else [] := by
      intro xs; induction xs with
      | nil => intro a _ ha; simp [ha]
      | cons hd tl ih =>
          intro a ha1 haf; obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
          rw [List.foldl_cons]
          by_cases h2a : a' + 1 ≤ fuelW.length - (a' + 1)
          · have hst : pow2CheckedStep hd (List.replicate (a' + 1) true) fuelW =
                List.replicate (2 * (a' + 1)) true := by
              dsimp only [pow2CheckedStep]
              rw [List.replicate_succ, List.isEmpty_cons, unaryLe_eq, splitChunkW_eq, sndWord_pairWord,
                List.length_drop, List.length_cons, List.length_replicate, decide_eq_true h2a]
              simp only [Bool.false_eq_true, ↓reduceIte, ← List.replicate_succ, ← List.replicate_add]
              rw [show (a' + 1) + (a' + 1) = 2 * (a' + 1) by omega]
            rw [hst, ih (2 * (a' + 1)) (by omega) (by omega), List.length_cons]
            simp only [pow_succ', show (a' + 1) * (2 * 2 ^ tl.length) = 2 * (a' + 1) * 2 ^ tl.length by ring]
          · have hst : pow2CheckedStep hd (List.replicate (a' + 1) true) fuelW = [] := by
              dsimp only [pow2CheckedStep]
              rw [List.replicate_succ, List.isEmpty_cons, unaryLe_eq, splitChunkW_eq, sndWord_pairWord,
                List.length_drop, List.length_cons, List.length_replicate, decide_eq_false h2a]
              rfl
            have hfail : ¬ (a' + 1) * 2 ^ (tl.length + 1) ≤ fuelW.length := by
              have hlt : fuelW.length + 1 ≤ 2 * (a' + 1) := by omega
              have hle : 2 * (a' + 1) ≤ 2 * (a' + 1) * 2 ^ tl.length :=
                Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
              rw [pow_succ', show (a' + 1) * (2 * 2 ^ tl.length) = 2 * (a' + 1) * 2 ^ tl.length by ring]
              omega
            have hnil : ∀ (ys : Word),
                ys.foldl (fun acc bit => pow2CheckedStep bit acc fuelW) [] = [] := fun ys => by
              induction ys with
              | nil => rfl
              | cons c _ ixt =>
                  rw [List.foldl_cons, show pow2CheckedStep c [] fuelW = [] from rfl]; exact ixt
            rw [hst, hnil tl, List.length_cons]; simp [hfail]
    simpa [pow2CheckedW, hf] using hgen u 1 le_rfl hpos

private theorem core_pow2CheckedStep :
    CorePolyTimeFn (fun p =>
      pow2CheckedStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord (sndWord p)))) :=
  let acc := core_fst_of core_snd; let fw := core_snd_of (core_snd_of core_snd)
  (core_ite_bool (core_isNil_of acc) (core_const [])
    (core_ite_bool (core_unaryLe acc (core_snd_of (core_splitChunkW acc fw))) (core_append acc acc)
      (core_const []))).of_eq fun _ => by dsimp only [pow2CheckedStep]

private theorem core_pow2CheckedW {fu ff : Word → Word} (hu : CorePolyTimeFn fu) (hf : CorePolyTimeFn ff) :
    CorePolyTimeFn (fun x => pow2CheckedW (fu x) (ff x)) := by
  have hloop : CorePolyTimeFn (fun p => (fstWord p).foldl (fun acc b => pow2CheckedStep b acc (sndWord p)) [true]) :=
    core_loopBits_bounded core_fst (core_const [true]) core_pow2CheckedStep
      (fun p acc => acc.length ≤ (sndWord p).length + 1) 1 1 (fun _ => by simp)
      (fun p _ acc _ => by
        have hsp := sndWord_length_le p; refine ⟨by rw [pow_one]; omega, ?_⟩
        dsimp only [pow2CheckedStep]
        split_ifs with _ h2
        · simp
        · rw [unaryLe_eq, splitChunkW_eq, sndWord_pairWord, List.length_drop, decide_eq_true_eq] at h2
          rw [List.length_append]; omega
        · simp)
  exact (core_ite_bool (core_isNil_of hf) (core_const []) (core_comp hloop (core_pair hu hf))).of_eq fun x => by
    dsimp only [pow2CheckedW]; cases (ff x).isEmpty <;> simp [fstWord_pairWord, sndWord_pairWord]

private def evalPolyModRec : Nat → Word → Word → Word → Word
  | 0, _, _, _ => []
  | d + 1, qW, xW, idxW =>
      let dm := uDivMod qW idxW
      uAddMod qW (sndWord dm) (uMulMod qW xW (evalPolyModRec d qW xW (fstWord dm)))

private theorem core_evalPolyModRec : ∀ (d : Nat) {fq fx fi : Word → Word},
    CorePolyTimeFn fq → CorePolyTimeFn fx → CorePolyTimeFn fi →
    CorePolyTimeFn (fun u => evalPolyModRec d (fq u) (fx u) (fi u))
  | 0, _, _, _, _, _, _ => core_const []
  | d + 1, _, _, _, hq, hx, hi =>
      let hdm := core_uDivMod hq hi
      (core_uAddMod hq (core_snd_of hdm)
        (core_uMulMod hq hx (core_evalPolyModRec d hq hx (core_fst_of hdm)))).of_eq fun _ => rfl

private theorem evalPolyModRec_spec : ∀ (d q : Nat), 0 < q → ∀ (xVal : ZMod q) (idx : Nat),
    evalPolyModRec d (List.replicate q true) (List.replicate xVal.val true) (List.replicate idx true) =
      List.replicate (∑ j : Fin d, (((idx / q ^ j.val) % q : Nat) : ZMod q) * xVal ^ j.val).val true
  | 0, q, _, _, _ => by have : Fin 0 → ZMod q := Fin.elim0; simp [evalPolyModRec]
  | d + 1, q, hq, xVal, idx => by
      have : NeZero q := ⟨Nat.ne_of_gt hq⟩; have hdm := uDivMod_eq hq (idx := idx)
      dsimp only [evalPolyModRec]; rw [hdm.1, hdm.2, evalPolyModRec_spec d q hq xVal (idx / q)]
      set S : ZMod q := ∑ j : Fin d, (((idx / q / q ^ j.val) % q : Nat) : ZMod q) * xVal ^ j.val
      have hmod : idx % q = (((idx % q : Nat) : ZMod q)).val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ hq)]
      rw [hmod, zmod_uMulMod_eq hq xVal S, zmod_uAddMod_eq hq (((idx % q : Nat) : ZMod q)) (xVal * S)]
      congr 1; apply congrArg ZMod.val; symm
      rw [Fin.sum_univ_succ, Finset.mul_sum]; simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one]; congr 1
      refine Finset.sum_congr rfl fun j _ => by
        rw [Fin.val_succ, Nat.div_div_eq_div_mul, ← pow_succ', pow_succ' xVal j.val]; ring

private theorem list_pairwise_lt_eq_of_mem_iff {α : Type} [LinearOrder α] {xs ys : List α}
    (hxs : xs.Pairwise (· < ·)) (hys : ys.Pairwise (· < ·)) (hm : ∀ a, a ∈ xs ↔ a ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons y _ => exact absurd ((hm y).mpr List.mem_cons_self) List.not_mem_nil
  | cons x _ ih => cases ys with
    | nil => exact absurd ((hm x).mp List.mem_cons_self) List.not_mem_nil
    | cons y _ =>
        have hxy : x = y := by
          rcases List.mem_cons.mp ((hm x).mp List.mem_cons_self) with rfl | hxt; · rfl
          rcases List.mem_cons.mp ((hm y).mpr List.mem_cons_self) with h | hyt; · exact h.symm
          exact absurd (lt_trans (List.rel_of_pairwise_cons hys hxt) (List.rel_of_pairwise_cons hxs hyt)) (lt_irrefl y)
        subst hxy
        exact congrArg (x :: ·) (ih (List.pairwise_cons.mp hxs).2 (List.pairwise_cons.mp hys).2 fun a => by
          by_cases hax : a = x
          · subst hax; exact ⟨fun h => absurd h (fun h' => lt_irrefl _ (List.rel_of_pairwise_cons hxs h')),
              fun h => absurd h (fun h' => lt_irrefl _ (List.rel_of_pairwise_cons hys h'))⟩
          · simpa [List.mem_cons, hax] using hm a)

private theorem finsetElems_polyGraphSet_eq {q a : Nat} (hq : Nat.Prime q) (idx : Fin (q ^ (a + 1))) :
    finsetElems (polyGraphSet q q a le_rfl hq.pos idx) = List.ofFn (fun x : Fin q =>
      pairToFinSq x ⟨(evalPolyAt q a idx (x.val : ZMod q)).val, @ZMod.val_lt q ⟨Nat.ne_of_gt hq.pos⟩ _⟩) := by
  have : NeZero q := ⟨Nat.ne_of_gt hq.pos⟩
  have h1 : (finsetElems (polyGraphSet q q a le_rfl hq.pos idx)).Pairwise (· < ·) :=
    ((List.pairwise_iff_getElem (l := List.finRange (q * q)) (R := (· < ·))).mpr fun _ _ _ _ h => by
      simpa [Fin.lt_def] using h).filter _
  have h2 : (List.ofFn fun x : Fin q =>
      pairToFinSq x ⟨(evalPolyAt q a idx (x.val : ZMod q)).val, ZMod.val_lt _⟩).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]; intro i j _ _ hij; simp only [List.getElem_ofFn, Fin.lt_def, pairToFinSq]
    have hm := ZMod.val_lt (evalPolyAt q a idx (i : ZMod q))
    have hmul : i * q + q ≤ j * q := by simpa [Nat.succ_mul] using Nat.mul_le_mul_right q hij
    omega
  refine list_pairwise_lt_eq_of_mem_iff h1 h2 fun p => ?_
  rw [mem_finsetElems, polyGraphSet, Finset.mem_image, List.mem_ofFn]
  exact ⟨fun ⟨x, _, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨x, Finset.mem_univ x, h⟩⟩

private def evalFVecStep (k : Nat) (tw xW rV : Word) : Word :=
  let qW := fstWord tw; let iW := fstWord (sndWord tw); let zW := sndWord (sndWord tw)
  let pW := repeatBlockW xW qW ++ evalPolyModRec (4 * k + 1) qW xW iW
  (sndWord (splitChunkW pW zW)).headD false :: rV

private def evalFAt (Fprog : PNP.BinaryMachine.Program) (k : Nat) (qW iW zW ef : Word) : Bool :=
  let tw := pairWord qW (pairWord iW zW)
  let vW := ((List.range qW.length).foldl (fun rV x => evalFVecStep k tw (List.replicate x true) rV) []).reverse
  (evalBMCodeBounded ef.tail.length 0 (encBMProg Fprog) (false :: false :: vW)).headD false

private theorem core_evalFVecStep (k : Nat) :
    CorePolyTimeFn (fun p => evalFVecStep k (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
  let tw := core_fst; let xW := core_fst_of core_snd; let rV := core_snd_of core_snd
  let qW := core_fst_of tw; let iW := core_fst_of (core_snd_of tw); let zW := core_snd_of (core_snd_of tw)
  let pW := core_append (core_repeatBlockW xW qW) (core_evalPolyModRec (4 * k + 1) qW xW iW)
  (core_iteBoolBit (core_headBool_of (core_snd_of (core_splitChunkW pW zW))) rV).of_eq fun _ => by
    dsimp only [evalFVecStep]

private theorem core_evalFAt (Fprog : PNP.BinaryMachine.Program) (k : Nat) {fq fi fz fe : Word → Word}
    (hq : CorePolyTimeFn fq) (hi : CorePolyTimeFn fi) (hz : CorePolyTimeFn fz) (he : CorePolyTimeFn fe) :
    CorePolyTimeFn (fun u => [evalFAt Fprog k (fq u) (fi u) (fz u) (fe u)]) := by
  have hloop : CorePolyTimeFn (fun tw =>
      (List.range (fstWord tw).length).foldl (fun rV x => evalFVecStep k tw (List.replicate x true) rV) []) :=
    core_boundedIndexFold core_fst (core_const []) (core_evalFVecStep k)
      (fun tw x rV => rV.length = x ∧ x ≤ (fstWord tw).length) 1 1
      (fun _ => ⟨rfl, Nat.zero_le _⟩)
      (fun _ _ _ hx ⟨hr, _⟩ => ⟨by simp [evalFVecStep, hr], hx⟩)
      (fun tw _ rV ⟨hr, hle⟩ => by have := fstWord_length_le tw; rw [pow_one]; omega)
  let hv := core_revW_of (core_comp hloop (core_pair hq (core_pair hi hz)))
  exact (core_headBool_of (core_evalBMCodeBounded (core_const (encBMProg Fprog))
    (core_consBit_of (core_consBit_of hv false) false) (core_tailW_of he) 0)).of_eq fun _ => by
    simp only [evalFAt, fstWord_pairWord]

private theorem evalFVecStep_pair (k : Nat) (qW iW zW xW rV : Word) :
    evalFVecStep k (pairWord qW (pairWord iW zW)) xW rV =
      (sndWord (splitChunkW (repeatBlockW xW qW ++ evalPolyModRec (4 * k + 1) qW xW iW) zW)).headD false :: rV := by
  simp only [evalFVecStep, fstWord_pairWord, sndWord_pairWord]

private theorem evalFAt_eq {F : (m : Nat) → (Fin m → Bool) → Bool} {cF : Nat} (wF : ClockedExpFamily F cF)
    {k q i : Nat} (hq : Nat.Prime q) (hi : i < q ^ (4 * k + 1)) (z : Fin (q * q) → Bool) :
    evalFAt wF.prog k (List.replicate q true) (List.replicate i true) (vecToList z)
        (List.replicate (2 ^ (cF * (q + 1))) true) =
      F q (restrictBit (polyGraphSet q q (4 * k) le_rfl hq.pos ⟨i, hi⟩) z) := by
  have : NeZero q := ⟨Nat.ne_of_gt hq.pos⟩
  set qW := List.replicate q true; set iW := List.replicate i true; set tw := pairWord qW (pairWord iW (vecToList z))
  have hgen : ∀ (t : Nat) (htq : t ≤ q),
      let rV := (List.range t).foldl (fun rV x => evalFVecStep k tw (List.replicate x true) rV) []
      rV.length = t ∧ ∀ (x : Nat) (hx : x < t),
        rV.reverse.getD x false = z (pairToFinSq ⟨x, Nat.lt_of_lt_of_le hx htq⟩
          ⟨(evalPolyAt q (4 * k) ⟨i, hi⟩ (x : ZMod q)).val, ZMod.val_lt _⟩) := by
    intro t; induction t with
    | zero => intro _; exact ⟨rfl, fun _ hx => absurd hx (Nat.not_lt_zero _)⟩
    | succ t ih =>
        intro hle; obtain ⟨hr, hget⟩ := ih (by omega)
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only [tw]; rw [evalFVecStep_pair k qW iW (vecToList z)]
        have hx_val : t = (t : ZMod q).val := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        have hp_spec : evalPolyModRec (4 * k + 1) qW (List.replicate t true) iW =
            List.replicate (evalPolyAt q (4 * k) ⟨i, hi⟩ (t : ZMod q)).val true := by
          dsimp only [qW, iW]; conv_lhs => rw [hx_val]
          rw [evalPolyModRec_spec (4 * k + 1) q hq.pos (t : ZMod q) i]; rfl
        set pW := repeatBlockW (List.replicate t true) qW ++ evalPolyModRec (4 * k + 1) qW (List.replicate t true) iW
        have hplen : pW.length =
            (pairToFinSq ⟨t, by omega⟩ ⟨(evalPolyAt q (4 * k) ⟨i, hi⟩ (t : ZMod q)).val, ZMod.val_lt _⟩).val := by
          simp [pW, repeatBlockW_length, hp_spec, qW, pairToFinSq]
        have hlt_sq : (pairToFinSq ⟨t, by omega⟩
            ⟨(evalPolyAt q (4 * k) ⟨i, hi⟩ (t : ZMod q)).val, ZMod.val_lt _⟩).val < q * q := Fin.isLt _
        have hbit : (sndWord (splitChunkW pW (vecToList z))).headD false =
            z (pairToFinSq ⟨t, by omega⟩ ⟨(evalPolyAt q (4 * k) ⟨i, hi⟩ (t : ZMod q)).val, ZMod.val_lt _⟩) := by
          rw [splitChunkW_eq, sndWord_pairWord, List.headD_eq_head?, List.head?_drop,
            vecToList, List.getElem?_ofFn, hplen]
          simp [hlt_sq]
        have hcons_len :
            ((sndWord (splitChunkW pW (vecToList z))).headD false ::
              (List.range t).foldl (fun rV x => evalFVecStep k tw (List.replicate x true) rV) []).length = t + 1 := by
          rw [List.length_cons, hr]
        refine ⟨hcons_len, fun x hx => ?_⟩; rw [List.reverse_cons, List.getD_eq_getElem?_getD]
        by_cases hxl : x < t
        · rw [List.getElem?_append_left (by rw [List.length_reverse]; exact hxl.trans_le hr.symm.le)]
          simpa [tw, List.getD_eq_getElem?_getD] using hget x hxl
        · obtain rfl : x = t := by omega
          have hrev_len : ((List.range x).foldl
              (fun rV x => evalFVecStep k (pairWord qW (pairWord iW (vecToList z)))
                (List.replicate x true) rV) []).reverse.length = x := by
            rw [List.length_reverse]; exact hr
          rw [List.getElem?_append_right hrev_len.le, hrev_len, Nat.sub_self, List.getElem?_cons_zero,
            Option.getD_some]
          exact hbit
  obtain ⟨hrlen, hrget⟩ := hgen q le_rfl
  have hrev_eq : ((List.range qW.length).foldl (fun rV x => evalFVecStep k tw (List.replicate x true) rV) []).reverse =
      vecToList (restrictBit (ℓ := q) (polyGraphSet q q (4 * k) le_rfl hq.pos ⟨i, hi⟩) z) := by
    dsimp only [qW, vecToList]; rw [List.length_replicate]
    apply List.ext_getElem (by simp [hrlen]); intro x hx1 _; simp only [List.length_reverse, hrlen] at hx1
    have hg := hrget x hx1
    have hidx : x < (List.reverse (List.foldl (fun rV x => evalFVecStep k tw (List.replicate x true) rV) []
        (List.range q))).length := by rw [List.length_reverse, hrlen]; exact hx1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some] at hg
    rw [hg, List.getElem_ofFn]; dsimp only [restrictBit]
    rw [finsetElems_polyGraphSet_eq hq ⟨i, hi⟩, List.getElem?_ofFn]
    simp [hx1]
  dsimp only [evalFAt]; rw [hrev_eq]
  have hev : evalBMCodeBounded (List.replicate (2 ^ (cF * (q + 1))) true).tail.length 0 (encBMProg wF.prog)
      (false :: false :: vecToList (restrictBit (ℓ := q) (polyGraphSet q q (4 * k) le_rfl hq.pos ⟨i, hi⟩) z)) =
      [F q (restrictBit (polyGraphSet q q (4 * k) le_rfl hq.pos ⟨i, hi⟩) z)] := by
    rw [List.length_tail, List.length_replicate, evalBMCodeBounded_d0_eq _ _ Nat.one_le_two_pow, wF.spec]; rfl
  rw [hev]; rfl

private def evalCandStep (Fprog : PNP.BinaryMachine.Program) (k : Nat) (tw iW rC : Word) : Word :=
  evalFAt Fprog k (fstWord (sndWord tw)) iW (fstWord (sndWord (sndWord tw))) (sndWord (sndWord (sndWord tw))) :: rC

private theorem evalCandStep_pair (Fprog : PNP.BinaryMachine.Program) (k : Nat) (nW qW zW ef iW rC : Word) :
    evalCandStep Fprog k (pairWord nW (pairWord qW (pairWord zW ef))) iW rC =
      evalFAt Fprog k qW iW zW ef :: rC := by
  simp only [evalCandStep, fstWord_pairWord, sndWord_pairWord]

private theorem evalCandStep_length (Fprog : PNP.BinaryMachine.Program) (k : Nat) (tw iW rC : Word) :
    (evalCandStep Fprog k tw iW rC).length = rC.length + 1 := rfl

private def evalCandW (Fprog : PNP.BinaryMachine.Program) (k : Nat) (qW nW zW ef : Word) : Word :=
  ((List.range nW.length).foldl (fun rC i =>
    evalCandStep Fprog k (pairWord nW (pairWord qW (pairWord zW ef))) (List.replicate i true) rC) []).reverse

private theorem core_evalCandStep (Fprog : PNP.BinaryMachine.Program) (k : Nat) :
    CorePolyTimeFn (fun p => evalCandStep Fprog k (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
  let tw := core_fst; let iW := core_fst_of core_snd; let rC := core_snd_of core_snd
  let hb := core_evalFAt Fprog k (core_fst_of (core_snd_of tw)) iW (core_fst_of (core_snd_of (core_snd_of tw)))
    (core_snd_of (core_snd_of (core_snd_of tw)))
  (core_iteBoolBit hb rC).of_eq fun _ => by dsimp only [evalCandStep]

private theorem core_evalCandW (Fprog : PNP.BinaryMachine.Program) (k : Nat) {fq fn fz fe : Word → Word}
    (hq : CorePolyTimeFn fq) (hn : CorePolyTimeFn fn) (hz : CorePolyTimeFn fz) (he : CorePolyTimeFn fe) :
    CorePolyTimeFn (fun u => evalCandW Fprog k (fq u) (fn u) (fz u) (fe u)) := by
  have hloop : CorePolyTimeFn (fun tw => (List.range (fstWord tw).length).foldl
      (fun rC i => evalCandStep Fprog k tw (List.replicate i true) rC) []) :=
    core_boundedIndexFold core_fst (core_const []) (core_evalCandStep Fprog k)
      (fun tw i rC => rC.length = i ∧ i ≤ (fstWord tw).length) 1 1 (fun _ => ⟨rfl, Nat.zero_le _⟩)
      (fun _ _ _ hi ⟨hr, _⟩ => ⟨by rw [evalCandStep_length, hr], hi⟩)
      (fun tw _ rC ⟨hr, hle⟩ => by have := fstWord_length_le tw; rw [pow_one]; omega)
  exact (core_revW_of (core_comp hloop (core_pair hn (core_pair hq (core_pair hz he))))).of_eq fun _ => by
    simp only [evalCandW, fstWord_pairWord]

private theorem evalCandW_length (Fprog : PNP.BinaryMachine.Program) (k : Nat) (qW nW zW ef : Word) :
    (evalCandW Fprog k qW nW zW ef).length = nW.length := by
  have hlen : ∀ t : Nat, ((List.range t).foldl (fun rC i =>
      evalCandStep Fprog k (pairWord nW (pairWord qW (pairWord zW ef))) (List.replicate i true) rC) []).length = t :=
    fun t => by
      induction t with
      | zero => rfl
      | succ t ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, evalCandStep_length, ih]
  simp [evalCandW, hlen]

private theorem evalCandW_eq_nwGen {F : (m : Nat) → (Fin m → Bool) → Bool} {cF : Nat}
    (wF : ClockedExpFamily F cF) {k n : Nat} (hk : 1 ≤ k) (hthresh : os17DesignThreshold k ≤ n)
    (z : Fin (2 ^ (os17PrimeScale k n * os17PrimeScale k n))) :
    let q := os17PrimeScale k n
    evalCandW wF.prog k (List.replicate q true) (List.replicate n true) (vecToList (finPowToVec z))
        (List.replicate (2 ^ (cF * (q + 1))) true) =
      vecToList (nwGen (os17PolyDesign hk hthresh).sets (F q) (finPowToVec z)) := by
  let q := os17PrimeScale k n; have hq := os17PrimeScale_prime k n
  have hn_pow := (os17PrimeScale_bounds hk hthresh).2.2.2.2.1
  let qW := List.replicate q true; let zW := vecToList (finPowToVec z)
  let ef := List.replicate (2 ^ (cF * (q + 1))) true
  let tw := pairWord (List.replicate n true) (pairWord qW (pairWord zW ef))
  have hgen : ∀ (t : Nat) (htn : t ≤ n),
      let rC := (List.range t).foldl (fun rC i => evalCandStep wF.prog k tw (List.replicate i true) rC) []
      rC.length = t ∧ ∀ (i : Nat) (hi : i < t),
        rC.reverse.getD i false =
          nwGen (os17PolyDesign hk hthresh).sets (F q) (finPowToVec z) ⟨i, Nat.lt_of_lt_of_le hi htn⟩ := by
    intro t; induction t with
    | zero => intro _; exact ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ t ih =>
        intro hle; obtain ⟨hr, hget⟩ := ih (by omega)
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only [tw]; rw [evalCandStep_pair]
        have hbit : evalFAt wF.prog k qW (List.replicate t true) zW ef =
            nwGen (os17PolyDesign hk hthresh).sets (F q) (finPowToVec z) ⟨t, by omega⟩ := by
          dsimp only [qW, zW, ef]
          rw [evalFAt_eq wF hq (lt_of_lt_of_le (by omega) hn_pow)]
          dsimp only [nwGen, os17PolyDesign, PNP.Nisan91AC0DesignCore.NisanDesign.take, polyDesignFull,
            PNP.Nisan91AC0DesignCore.polyDesign, q]
        have hlen_s :
            (evalFAt wF.prog k qW (List.replicate t true) zW ef ::
              (List.range t).foldl (fun rC i => evalCandStep wF.prog k tw (List.replicate i true) rC) []).length =
              t + 1 := by
          rw [List.length_cons, hr]
        refine ⟨hlen_s, fun i hi => ?_⟩; rw [List.reverse_cons, List.getD_eq_getElem?_getD]
        by_cases hil : i < t
        · rw [List.getElem?_append_left (by rw [List.length_reverse]; exact hil.trans_le hr.symm.le)]
          exact List.getD_eq_getElem?_getD.symm.trans (hget i hil)
        · obtain rfl : i = t := by omega
          have hrev_len : ((List.range i).foldl
              (fun rC j => evalCandStep wF.prog k tw (List.replicate j true) rC) []).reverse.length = i := by
            rw [List.length_reverse]; exact hr
          rw [List.getElem?_append_right hrev_len.le, hrev_len, Nat.sub_self, List.getElem?_cons_zero,
            Option.getD_some]
          exact hbit
  obtain ⟨hr, hget⟩ := hgen n le_rfl
  dsimp only [vecToList]
  have heq_w : evalCandW wF.prog k (List.replicate (os17PrimeScale k n) true) (List.replicate n true)
      (List.ofFn (finPowToVec z)) (List.replicate (2 ^ (cF * (os17PrimeScale k n + 1))) true) =
      ((List.range n).foldl (fun rC j => evalCandStep wF.prog k tw (List.replicate j true) rC) []).reverse := by
    dsimp only [evalCandW, tw, q, qW, zW, ef, vecToList]; rw [List.length_replicate]
  rw [heq_w]
  apply List.ext_getElem (by rw [List.length_reverse, hr, List.length_ofFn])
  intro i hi1 _; have hi_n : i < n := by rw [List.length_reverse, hr] at hi1; exact hi1
  have hg := hget i hi_n
  have hidx_rev : i < ((List.range n).foldl (fun rC j =>
      evalCandStep wF.prog k tw (List.replicate j true) rC) []).reverse.length := by
    rw [List.length_reverse]; exact hr.symm ▸ hi_n
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_rev, Option.getD_some] at hg
  rw [List.getElem_ofFn]; dsimp only [q] at hg; exact hg

private def incStep (_ : Bool) (st : Word) : Word :=
  if (fstWord (fstWord st)).isEmpty then st else
    let rem := fstWord (fstWord st); let b := rem.headD false; let c := sndWord (fstWord st); let r := sndWord st
    if c.isEmpty then pairWord (pairWord rem.tail []) (b :: r)
    else if b then pairWord (pairWord rem.tail [true]) (false :: r)
    else pairWord (pairWord rem.tail []) (true :: r)

private def incWordLSB (w : Word) : Word :=
  (sndWord (w.foldl (fun st bit => incStep bit st) (pairWord (pairWord w [true]) []))).reverse

private def incWordLSBRec : Bool → Word → Word
  | false, w => w | true, [] => []
  | true, false :: bs => true :: bs | true, true :: bs => false :: incWordLSBRec true bs

private theorem core_incStep : CorePolyTimeFn (fun p => incStep ((fstWord p).headD false) (fstWord (sndWord p))) :=
  let st := core_fst_of core_snd; let rem := core_fst_of (core_fst_of st)
  let b := core_headBool_of rem; let c := core_snd_of (core_fst_of st); let r := core_snd_of st
  (core_ite_bool (core_isNil_of rem) st (core_ite_bool (core_isNil_of c)
    (core_pair (core_pair (core_tailW_of rem) (core_const [])) (core_iteBoolBit b r))
    (core_ite_bool b (core_pair (core_pair (core_tailW_of rem) (core_const [true])) (core_consBit_of r false))
      (core_pair (core_pair (core_tailW_of rem) (core_const [])) (core_consBit_of r true))))).of_eq fun _ => by
    dsimp only [incStep]

private theorem core_incWordLSB {fw : Word → Word} (hw : CorePolyTimeFn fw) :
    CorePolyTimeFn (fun x => incWordLSB (fw x)) := by
  have hloop : CorePolyTimeFn (fun w => w.foldl (fun st bit => incStep bit st) (pairWord (pairWord w [true]) [])) :=
    core_loopBits_bounded core_id (core_pair (core_pair core_id (core_const [true])) (core_const [])) core_incStep
      (fun w st => ∃ rem c r : Word, st = pairWord (pairWord rem c) r ∧ (c = [] ∨ c = [true]) ∧
        rem.length + r.length ≤ w.length) 16 1 (fun w => ⟨w, [true], [], rfl, Or.inr rfl, by simp⟩)
      (fun w _ st ⟨rem, c, r, hst, hc, hlen⟩ => by
        subst hst
        refine ⟨by rw [pairWord_length, pairWord_length, pow_one]; rcases hc with rfl | rfl <;> simp <;> omega, ?_⟩
        dsimp only [incStep]; simp only [fstWord_pairWord, sndWord_pairWord]; cases rem with
        | nil => exact ⟨[], c, r, rfl, hc, hlen⟩
        | cons bh rt =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
            rcases hc with rfl | rfl
            · exact ⟨rt, [], bh :: r, rfl, Or.inl rfl, by simp only [List.length_cons] at hlen ⊢; omega⟩
            · cases bh <;> [exact ⟨rt, [], true :: r, rfl, Or.inl rfl, by simp at hlen ⊢; omega⟩;
                exact ⟨rt, [true], false :: r, rfl, Or.inr rfl, by simp at hlen ⊢; omega⟩])
  exact (core_revW_of (core_snd_of (core_comp hloop hw))).of_eq fun _ => by dsimp only [incWordLSB]

private theorem incWordLSB_eq (w : Word) : incWordLSB w = incWordLSBRec true w := by
  have hgen : ∀ (pref rem acc : Word) (c : Bool), pref.length = rem.length →
      (sndWord (pref.foldl (fun st b => incStep b st)
        (pairWord (pairWord rem (if c then [true] else [])) acc))).reverse =
        acc.reverse ++ incWordLSBRec c rem := by
    intro pref; induction pref with
    | nil =>
        intro rem acc c h
        obtain rfl : rem = [] := List.length_eq_zero_iff.mp h.symm
        cases c <;> simp [incWordLSBRec]
    | cons _ pt ih =>
        intro rem acc c h; cases rem with
        | nil => simp at h
        | cons bh rt =>
            have htl : pt.length = rt.length := by simp only [List.length_cons] at h; omega
            rw [List.foldl_cons]; cases c
            · rw [show ∀ d, incStep d (pairWord (pairWord (bh :: rt) (if false then [true] else [])) acc) =
                  pairWord (pairWord rt (if false then [true] else [])) (bh :: acc) from fun _ => by
                simp only [incStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
                  ↓reduceIte, List.headD_cons, List.tail_cons, List.isEmpty_nil]]
              simpa [incWordLSBRec, List.reverse_cons, List.append_assoc] using ih rt (bh :: acc) false htl
            · cases bh
              · rw [show ∀ d, incStep d (pairWord (pairWord (false :: rt) (if true then [true] else [])) acc) =
                    pairWord (pairWord rt (if false then [true] else [])) (true :: acc) from fun _ => by
                  simp only [incStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
                    ↓reduceIte, List.headD_cons, List.tail_cons]]
                simpa [incWordLSBRec, List.reverse_cons, List.append_assoc] using ih rt (true :: acc) false htl
              · rw [show ∀ d, incStep d (pairWord (pairWord (true :: rt) (if true then [true] else [])) acc) =
                    pairWord (pairWord rt (if true then [true] else [])) (false :: acc) from fun _ => by
                  simp only [incStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
                    ↓reduceIte, List.headD_cons, List.tail_cons]]
                simpa [incWordLSBRec, List.reverse_cons, List.append_assoc] using ih rt (false :: acc) true htl
  simpa [incWordLSB] using hgen w w [] true rfl

private theorem incWordLSB_length (w : Word) : (incWordLSB w).length = w.length := by
  rw [incWordLSB_eq]; induction w with | nil => rfl | cons b bs ih => cases b <;> simp [incWordLSBRec, ih]

private def lsbVal : Word → Nat
  | [] => 0 | b :: bs => (if b then 1 else 0) + 2 * lsbVal bs
private def natToLSB : Nat → Nat → Word
  | 0, _ => [] | d + 1, m => decide (m % 2 = 1) :: natToLSB d (m / 2)
private theorem lsbVal_lt_two_pow : ∀ w : Word, lsbVal w < 2 ^ w.length
  | [] => by simp [lsbVal] | b :: bs => by have := lsbVal_lt_two_pow bs; cases b <;> simp [lsbVal, pow_succ'] <;> omega
private theorem natToLSB_zero : ∀ d : Nat, natToLSB d 0 = List.replicate d false
  | 0 => rfl | d + 1 => by simp [natToLSB, natToLSB_zero d, List.replicate_succ]
private theorem natToLSB_lsbVal : ∀ w : Word, natToLSB w.length (lsbVal w) = w
  | [] => rfl
  | b :: bs => by
      have ih := natToLSB_lsbVal bs
      cases b <;> simp [lsbVal, natToLSB, show ∀ n, (1 + 2 * n) % 2 = 1 by omega,
        show ∀ n, (1 + 2 * n) / 2 = n by omega, ih]
private theorem natToLSB_succ : ∀ d m : Nat, incWordLSBRec true (natToLSB d m) = natToLSB d (m + 1)
  | 0, _ => rfl | d + 1, m => by
      dsimp only [natToLSB]; by_cases h : m % 2 = 1
      · simp [h, incWordLSBRec, natToLSB_succ d (m / 2), show (m + 1) % 2 = 0 by omega,
          show (m + 1) / 2 = m / 2 + 1 by omega]
      · simp [h, incWordLSBRec, show (m + 1) % 2 = 1 by omega, show (m + 1) / 2 = m / 2 by omega]
private theorem iterate_incWordLSB (d t : Nat) :
    Nat.iterate incWordLSB t (List.replicate d false) = natToLSB d t := by
  induction t with
  | zero => simp [natToLSB_zero]
  | succ t ih => rw [Function.iterate_succ_apply', ih, incWordLSB_eq, natToLSB_succ]

private def scanSeedStep (Fprog : PNP.BinaryMachine.Program) (k : Nat) (Q : StringProp) (_ : Bool) (st tw : Word) :
    Word :=
  let qW := fstWord (sndWord tw); let nW := fstWord (sndWord (sndWord tw))
  let ef := sndWord (sndWord (sndWord tw))
  if !(sndWord st).isEmpty then st else
    let cand := evalCandW Fprog k qW nW (fstWord st) ef
    if Q cand then pairWord (fstWord st) (true :: cand) else pairWord (incWordLSB (fstWord st)) []

private theorem scanSeedStep_eq_nonempty (Fprog : PNP.BinaryMachine.Program) (k : Nat) (Q : StringProp)
    (b : Bool) (z0 ans0 tw : Word) (h : ans0.isEmpty = false) :
    scanSeedStep Fprog k Q b (pairWord z0 ans0) tw = pairWord z0 ans0 := by
  simp [scanSeedStep, h]

private theorem scanSeedStep_eq_nil (Fprog : PNP.BinaryMachine.Program) (k : Nat) (Q : StringProp)
    (b : Bool) (z0 sp qW nW ef : Word) :
    scanSeedStep Fprog k Q b (pairWord z0 []) (pairWord sp (pairWord qW (pairWord nW ef))) =
      if Q (evalCandW Fprog k qW nW z0 ef)
      then pairWord z0 (true :: evalCandW Fprog k qW nW z0 ef)
      else pairWord (incWordLSB z0) [] := by
  simp [scanSeedStep]

private def scanSeedsW (Fprog : PNP.BinaryMachine.Program) (k : Nat) (Q : StringProp) (qW nW sp ef : Word) : Word :=
  sndWord (sp.foldl (fun st b => scanSeedStep Fprog k Q b st (pairWord sp (pairWord qW (pairWord nW ef))))
    (pairWord (repeatBlockW (repeatBlockW qW qW) [false]) []))

private theorem core_scanSeedStep (Fprog : PNP.BinaryMachine.Program) (k : Nat) {Q : StringProp}
    (hQ : CorePolyTimeFn (fun x => [Q x])) :
    CorePolyTimeFn (fun p =>
      scanSeedStep Fprog k Q ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
  let st := core_fst_of core_snd; let tw := core_snd_of core_snd
  let qW := core_fst_of (core_snd_of tw); let nW := core_fst_of (core_snd_of (core_snd_of tw))
  let ef := core_snd_of (core_snd_of (core_snd_of tw))
  let candFn := fun p => evalCandW Fprog k (fstWord (sndWord (sndWord (sndWord p))))
    (fstWord (sndWord (sndWord (sndWord (sndWord p))))) (fstWord (fstWord (sndWord p)))
    (sndWord (sndWord (sndWord (sndWord (sndWord p)))))
  let cand : CorePolyTimeFn candFn := core_evalCandW Fprog k qW nW (core_fst_of st) ef
  let hQcand : CorePolyTimeFn (fun p => [Q (candFn p)]) := core_comp hQ cand
  (core_ite_bool (core_notW (core_isNil_of (core_snd_of st))) st
    (core_ite_bool hQcand (core_pair (core_fst_of st) (core_consBit_of cand true))
      (core_pair (core_incWordLSB (core_fst_of st)) (core_const [])))).of_eq fun _ => by
    dsimp only [scanSeedStep, candFn]

private theorem core_scanSeedsW (Fprog : PNP.BinaryMachine.Program) (k : Nat) {Q : StringProp}
    (hQ : CorePolyTimeFn (fun x => [Q x])) {fq fn fs fe : Word → Word}
    (hq : CorePolyTimeFn fq) (hn : CorePolyTimeFn fn) (hs : CorePolyTimeFn fs) (he : CorePolyTimeFn fe) :
    CorePolyTimeFn (fun u => scanSeedsW Fprog k Q (fq u) (fn u) (fs u) (fe u)) := by
  have hloop : CorePolyTimeFn (fun tw => (fstWord tw).foldl (fun st b => scanSeedStep Fprog k Q b st tw)
      (pairWord (repeatBlockW (repeatBlockW (fstWord (sndWord tw)) (fstWord (sndWord tw))) [false]) [])) :=
    core_loopBits_bounded core_fst
      (core_pair (core_repeatBlockW (core_repeatBlockW (core_fst_of core_snd) (core_fst_of core_snd))
        (core_const [false])) (core_const []))
      (core_scanSeedStep Fprog k hQ)
      (fun tw st => ∃ zW ans : Word, st = pairWord zW ans ∧
        zW.length = (fstWord (sndWord tw)).length * (fstWord (sndWord tw)).length ∧
        ans.length ≤ (fstWord (sndWord (sndWord tw))).length + 1)
      4 2 (fun _ => ⟨_, [], rfl, by simp [repeatBlockW_length], by simp⟩)
      (fun tw _ st ⟨zW, ans, hst, hz, ha⟩ => by
        subst hst
        have hqle : (fstWord (sndWord tw)).length ≤ tw.length := le_trans (fstWord_length_le _) (sndWord_length_le _)
        have hnle : (fstWord (sndWord (sndWord tw))).length ≤ tw.length :=
          le_trans (fstWord_length_le _) (le_trans (sndWord_length_le _) (sndWord_length_le _))
        have hsq : zW.length ≤ tw.length * tw.length := hz.symm ▸ Nat.mul_le_mul hqle hqle
        have h1 : ans.length ≤ tw.length + 1 := le_trans ha (Nat.add_le_add_right hnle 1)
        refine ⟨by rw [pairWord_length]; nlinarith, ?_⟩
        dsimp only [scanSeedStep]; simp only [fstWord_pairWord, sndWord_pairWord]; split_ifs
        · exact ⟨zW, ans, rfl, hz, ha⟩
        · exact ⟨zW, true :: _, rfl, hz, by simp [evalCandW_length]⟩
        · exact ⟨incWordLSB zW, [], rfl, by rw [incWordLSB_length, hz], Nat.zero_le _⟩)
  exact (core_snd_of (core_comp hloop (core_pair hs (core_pair hq (core_pair hn he))))).of_eq fun _ => by
    simp only [scanSeedsW, fstWord_pairWord, sndWord_pairWord]

private theorem scanSeedsW_sound (Fprog : PNP.BinaryMachine.Program) (k : Nat) (Q : StringProp) (qW nW sp ef : Word) :
    scanSeedsW Fprog k Q qW nW sp ef = [] ∨
      ∃ cand : Word, scanSeedsW Fprog k Q qW nW sp ef = true :: cand ∧ cand.length = nW.length ∧ Q cand = true := by
  set tw := pairWord sp (pairWord qW (pairWord nW ef))
  have hgen : ∀ xs z0 ans0 : Word,
      (ans0 = [] ∨ ∃ cand : Word, ans0 = true :: cand ∧ cand.length = nW.length ∧ Q cand = true) →
      let out := sndWord (xs.foldl (fun st b => scanSeedStep Fprog k Q b st tw) (pairWord z0 ans0))
      out = [] ∨ ∃ cand : Word, out = true :: cand ∧ cand.length = nW.length ∧ Q cand = true := by
    intro xs; induction xs with
    | nil => intro _ _ h; simpa using h
    | cons b xt ih =>
        intro z0 ans0 h0; rw [List.foldl_cons]
        rcases h0 with rfl | ⟨cand, rfl, hlen, hQ⟩
        · dsimp only [tw]; rw [scanSeedStep_eq_nil]
          split_ifs with hq
          · exact ih z0 _ (Or.inr ⟨_, rfl, evalCandW_length Fprog k qW nW z0 ef, hq⟩)
          · exact ih (incWordLSB z0) [] (Or.inl rfl)
        · rw [scanSeedStep_eq_nonempty Fprog k Q b z0 (true :: cand) tw rfl]
          exact ih z0 (true :: cand) (Or.inr ⟨cand, rfl, hlen, hQ⟩)
  exact hgen sp _ [] (Or.inl rfl)

private theorem scanSeedsW_complete (Fprog : PNP.BinaryMachine.Program) (k : Nat) (Q : StringProp) (qW nW ef z : Word)
    (hz : z.length = qW.length * qW.length) (hQ : Q (evalCandW Fprog k qW nW z ef) = true) :
    !(scanSeedsW Fprog k Q qW nW (List.replicate (2 ^ (qW.length * qW.length)) true) ef).isEmpty = true := by
  set d := qW.length * qW.length; set tw := pairWord (List.replicate (2 ^ d) true) (pairWord qW (pairWord nW ef))
  have hgen : ∀ (m j : Nat) (ans0 : Word),
      ((!ans0.isEmpty) = true ∨ ∃ t < m,
        Q (evalCandW Fprog k qW nW (Nat.iterate incWordLSB (j + t) (List.replicate d false)) ef) = true) →
      !(sndWord ((List.replicate m true).foldl (fun st b => scanSeedStep Fprog k Q b st tw)
        (pairWord (Nat.iterate incWordLSB j (List.replicate d false)) ans0))).isEmpty = true := by
    intro m; induction m with
    | zero => intro _ _ h; rcases h with ha | ⟨_, ht, _⟩ <;> [simpa using ha; omega]
    | succ m ih =>
        intro j ans0 h; rw [List.replicate_succ, List.foldl_cons]
        cases he : ans0.isEmpty
        · rw [scanSeedStep_eq_nonempty Fprog k Q true _ ans0 tw he]
          exact ih j ans0 (Or.inl (by simp [he]))
        · obtain rfl : ans0 = [] := List.isEmpty_iff.mp he
          dsimp only [tw]; rw [scanSeedStep_eq_nil]
          split_ifs with hq
          · exact ih j (true :: _) (Or.inl rfl)
          · rw [← Function.iterate_succ_apply' incWordLSB j _]
            refine ih (j + 1) [] (Or.inr ?_); rcases h with ha | ⟨t, ht, hqt⟩
            · simp at ha
            · cases t with
              | zero => exact absurd hqt hq
              | succ t' => exact ⟨t', by omega, by rw [show j + 1 + t' = j + (t' + 1) by omega]; exact hqt⟩
  have hrep0 : repeatBlockW (repeatBlockW qW qW) [false] = List.replicate d false := by
    rw [show ([false] : Word) = List.replicate 1 false from rfl, repeatBlockW_replicate, repeatBlockW_length,
      Nat.mul_one]
  change !(sndWord ((List.replicate (2 ^ d) true).foldl (fun st b => scanSeedStep Fprog k Q b st tw)
    (pairWord (repeatBlockW (repeatBlockW qW qW) [false]) []))).isEmpty = true
  rw [hrep0]
  have hz_step : Q (evalCandW Fprog k qW nW
      (Nat.iterate incWordLSB (0 + lsbVal z) (List.replicate d false)) ef) = true := by
    rw [Nat.zero_add, iterate_incWordLSB, ← hz, natToLSB_lsbVal]; exact hQ
  exact hgen (2 ^ d) 0 [] (Or.inr ⟨lsbVal z, hz ▸ lsbVal_lt_two_pow z, hz_step⟩)

private def scanScaleStep (Fprog : PNP.BinaryMachine.Program) (k cF : Nat) (Q : StringProp)
    (tw jW ans : Word) : Word :=
  let nW := fstWord tw; let fuelW := sndWord tw
  if !ans.isEmpty then ans else
    let qW := true :: jW
    let sp := pow2CheckedW (repeatBlockW qW qW) fuelW
    let ef := pow2CheckedW (repeatBlockW (true :: qW) (List.replicate cF true)) fuelW
    if sp.isEmpty || ef.isEmpty then [] else scanSeedsW Fprog k Q qW nW sp ef

private theorem scanScaleStep_eq_nonempty (Fprog : PNP.BinaryMachine.Program) (k cF : Nat) (Q : StringProp)
    (tw jW ans : Word) (h : ans.isEmpty = false) :
    scanScaleStep Fprog k cF Q tw jW ans = ans := by
  simp [scanScaleStep, h]

private theorem scanScaleStep_eq_nil (Fprog : PNP.BinaryMachine.Program) (k cF : Nat) (Q : StringProp)
    (nW fuelW jW : Word) :
    scanScaleStep Fprog k cF Q (pairWord nW fuelW) jW [] =
      let qW := true :: jW
      let sp := pow2CheckedW (repeatBlockW qW qW) fuelW
      let ef := pow2CheckedW (repeatBlockW (true :: qW) (List.replicate cF true)) fuelW
      if sp.isEmpty || ef.isEmpty then [] else scanSeedsW Fprog k Q qW nW sp ef := by
  simp [scanScaleStep]

private def scanScalesW (Fprog : PNP.BinaryMachine.Program) (k cF : Nat) (Q : StringProp)
    (nW fuelW : Word) : Word :=
  (List.range nW.length).foldl (fun ans j =>
    scanScaleStep Fprog k cF Q (pairWord nW fuelW) (List.replicate j true) ans) []

private theorem core_scanScaleStep (Fprog : PNP.BinaryMachine.Program) (k cF : Nat) {Q : StringProp}
    (hQ : CorePolyTimeFn (fun x => [Q x])) :
    CorePolyTimeFn (fun p => scanScaleStep Fprog k cF Q (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
  let tw := core_fst; let jW := core_fst_of core_snd; let ans := core_snd_of core_snd
  let nW := core_fst_of tw; let fuelW := core_snd_of tw; let qW := core_consBit_of jW true
  let sp := core_pow2CheckedW (core_repeatBlockW qW qW) fuelW
  let ef := core_pow2CheckedW (core_repeatBlockW (core_consBit_of qW true) (core_const (List.replicate cF true))) fuelW
  (core_ite_bool (core_notW (core_isNil_of ans)) ans
    (core_ite_bool (core_orW (core_isNil_of sp) (core_isNil_of ef)) (core_const [])
      (core_scanSeedsW Fprog k hQ qW nW sp ef))).of_eq fun _ => by dsimp only [scanScaleStep]

private theorem core_scanScalesW (Fprog : PNP.BinaryMachine.Program) (k cF : Nat) {Q : StringProp}
    (hQ : CorePolyTimeFn (fun x => [Q x])) {fn ff : Word → Word} (hn : CorePolyTimeFn fn) (hf : CorePolyTimeFn ff) :
    CorePolyTimeFn (fun u => scanScalesW Fprog k cF Q (fn u) (ff u)) := by
  have hloop : CorePolyTimeFn (fun tw => (List.range (fstWord tw).length).foldl
      (fun ans j => scanScaleStep Fprog k cF Q tw (List.replicate j true) ans) []) :=
    core_boundedIndexFold core_fst (core_const []) (core_scanScaleStep Fprog k cF hQ)
      (fun tw _ ans => ans = [] ∨ ∃ cand, ans = true :: cand ∧ cand.length = (fstWord tw).length ∧ Q cand = true)
      2 1 (fun _ => Or.inl rfl)
      (fun tw j ans _ hans => by
        dsimp only [scanScaleStep]; split_ifs
        · exact hans
        · exact Or.inl rfl
        · exact scanSeedsW_sound Fprog k Q _ _ _ _)
      (fun tw _ ans hans => by
        have := fstWord_length_le tw; rw [pow_one]; (rcases hans with rfl | ⟨_, rfl, hc, _⟩ <;> simp); omega)
  exact (core_comp hloop (core_pair hn hf)).of_eq fun _ => by dsimp only [scanScalesW]; rw [fstWord_pairWord]

private theorem scanScalesW_sound (Fprog : PNP.BinaryMachine.Program) (k cF : Nat) (Q : StringProp) (nW fuelW : Word) :
    scanScalesW Fprog k cF Q nW fuelW = [] ∨
      ∃ cand : Word, scanScalesW Fprog k cF Q nW fuelW = true :: cand ∧ cand.length = nW.length ∧ Q cand = true := by
  have hgen : ∀ m : Nat,
      let ans := (List.range m).foldl
        (fun ans j => scanScaleStep Fprog k cF Q (pairWord nW fuelW) (List.replicate j true) ans) []
      ans = [] ∨ ∃ cand : Word, ans = true :: cand ∧ cand.length = nW.length ∧ Q cand = true := fun m => by
    induction m with
    | zero => exact Or.inl rfl
    | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rcases ih with hnil | ⟨cand, hcand, hlen, hQ⟩
        · rw [hnil, scanScaleStep_eq_nil]; dsimp only; split_ifs
          · exact Or.inl rfl
          · exact scanSeedsW_sound Fprog k Q _ _ _ _
        · rw [scanScaleStep_eq_nonempty Fprog k cF Q _ _ _ (by rw [hcand]; rfl)]
          exact Or.inr ⟨cand, hcand, hlen, hQ⟩
  exact hgen nW.length

private theorem scanScalesW_complete (Fprog : PNP.BinaryMachine.Program) (k cF : Nat) (Q : StringProp) (n D q : Nat)
    (hq1 : 1 ≤ q) (hqn : q ≤ n) (hq2 : q * q ≤ D) (hcf : cF * (q + 1) ≤ D) (z : Word) (hz : z.length = q * q)
    (hQ : Q (evalCandW Fprog k (List.replicate q true) (List.replicate n true) z
      (List.replicate (2 ^ (cF * (q + 1))) true)) = true) :
    !(scanScalesW Fprog k cF Q (List.replicate n true) (List.replicate (2 ^ D) true)).isEmpty = true := by
  set nW := List.replicate n true; set fuelW := List.replicate (2 ^ D) true; set tw := pairWord nW fuelW
  have hstay : ∀ (m : Nat) (_hm : q ≤ m),
      !((List.range m).foldl (fun ans j => scanScaleStep Fprog k cF Q tw (List.replicate j true) ans) []).isEmpty =
        true := by
    intro m; induction m with
    | zero => intro h; omega
    | succ m ih =>
        intro hm; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set prev := (List.range m).foldl (fun ans j => scanScaleStep Fprog k cF Q tw (List.replicate j true) ans) []
        cases hprev : prev.isEmpty
        · rw [scanScaleStep_eq_nonempty Fprog k cF Q tw (List.replicate m true) prev hprev]
          simp [hprev]
        · by_cases hqm : q ≤ m
          · have hih := ih hqm; simp [hprev] at hih
          · obtain rfl : q = m + 1 := by omega
            have hprev_nil : prev = [] := List.isEmpty_iff.mp hprev; rw [hprev_nil]
            dsimp only [tw]; rw [scanScaleStep_eq_nil]; dsimp only
            have hqeq : true :: List.replicate m true = List.replicate (m + 1) true := by rw [List.replicate_succ]
            have hsp : pow2CheckedW (repeatBlockW (true :: List.replicate m true) (true :: List.replicate m true))
                fuelW = List.replicate (2 ^ ((m + 1) * (m + 1))) true := by
              rw [pow2CheckedW_spec, repeatBlockW_length, hqeq]
              simp [fuelW, Nat.pow_le_pow_right (by omega : 1 ≤ 2) hq2]
            have hef : pow2CheckedW (repeatBlockW (true :: (true :: List.replicate m true))
                (List.replicate cF true)) fuelW = List.replicate (2 ^ (cF * ((m + 1) + 1))) true := by
              rw [pow2CheckedW_spec, repeatBlockW_length]; simp only [List.length_cons, List.length_replicate, fuelW]
              rw [show (m + 1 + 1) * cF = cF * ((m + 1) + 1) by ring]
              simp [Nat.pow_le_pow_right (by omega : 1 ≤ 2) hcf]
            have hne1 : (List.replicate (2 ^ ((m + 1) * (m + 1))) true).isEmpty = false := by simp
            have hne2 : (List.replicate (2 ^ (cF * ((m + 1) + 1))) true).isEmpty = false := by simp
            simp only [hsp, hef, hne1, hne2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            have hres := scanSeedsW_complete Fprog k Q (true :: List.replicate m true) nW
              (List.replicate (2 ^ (cF * ((m + 1) + 1))) true) z (by simp [hqeq, hz])
              (by simpa [hqeq, nW] using hQ)
            simpa [hqeq] using hres
  simpa [scanScalesW, nW, fuelW] using hstay n hqn

private def nwSearchBody (Fprog : PNP.BinaryMachine.Program) (k cF : Nat) (Q : StringProp) (xIn fuelW : Word) : Word :=
  let out := scanScalesW Fprog k cF Q (fstWord xIn.tail.tail) fuelW
  if out.isEmpty then [false] else out

private theorem core_nwSearchBody (Fprog : PNP.BinaryMachine.Program) (k cF : Nat) {Q : StringProp}
    (hQ : CorePolyTimeFn (fun x => [Q x])) :
    CorePolyTimeFn (fun arg => nwSearchBody Fprog k cF Q (fstWord arg) (sndWord arg)) :=
  let out := core_scanScalesW Fprog k cF hQ (core_fst_of (core_tailW_of (core_tailW_of core_fst))) core_snd
  (core_ite_bool (core_isNil_of out) (core_const [false]) out).of_eq fun _ => by dsimp only [nwSearchBody]

private def nwSearchTime (k cF coeff deg n : Nat) : Nat :=
  let N := 2 * n + 3; let b := divStepCount N (N / 4) (4 * k); let m2 := 2 ^ b; let D := (5 * cF + 20) * m2 ^ 2
  let T1 := 16 * ((N + 1) * (4 * k * (2 * N + 3) + 5) + 5 * cF + 4 * D + 16 * N + 60) *
    ((4 * 2 ^ D + 10 * N + 3 * D + 20) + 1)
  let M1 := 4 * (4 * 2 ^ D + 10 * N + 3 * D + 20) + 6
  16 * T1 * (M1 + 11) + coeff * (2 * N + 2 ^ D + 3) ^ deg

/-- Physical clocked deterministic Nisan–Wigderson first-seed scanner
(`clockedOS17NWSearchProg`): composes the `6`-register `RProg` exponential clock `expClockR k cF`
with the compiled `CorePolyTimeFn` polynomial-graph scanner via `composeSProgBM`. -/
noncomputable def clockedOS17NWSearchProg (F : (m : Nat) → (Fin m → Bool) → Bool) (k cF : Nat)
    (wF : ClockedExpFamily F cF) (Q : StringProp) (wQ : BMDeciderWitness Q) : ClockedDetSearchProg :=
  let hQ : CorePolyTimeFn (fun x => [Q x]) := bmDecider_to_coreWordExpr_polyTimeFn ⟨wQ⟩
  let wBody := Classical.choice ((corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_nwSearchBody wF.prog k cF hQ))
  { prog := composeSProgBM (compileRProg (expClockR k cF)) wBody.prog
    timeBound := fun n => nwSearchTime k cF wBody.coeff wBody.deg n }

private theorem clockedOS17NWSearchProg_run_eq {F : (m : Nat) → (Fin m → Bool) → Bool} {k cF : Nat}
    (hk : 1 ≤ k) (wF : ClockedExpFamily F cF) (Q : StringProp) (wQ : BMDeciderWitness Q) (n : Nat) :
    let x := encodeSearchInput n []
    let D := (5 * cF + 20) * (2 ^ divStepCount x.length (x.length / 4) (4 * k)) ^ 2
    (clockedOS17NWSearchProg F k cF wF Q wQ).run n =
      decodeSearchOutput (nwSearchBody wF.prog k cF Q x (List.replicate (2 ^ D) true)) := by
  dsimp only [ClockedDetSearchProg.run, clockedOS17NWSearchProg]
  set wBody := Classical.choice ((corePolyTimeFn_iff_bmPolyTimeFn _).mp
    (core_nwSearchBody wF.prog k cF (bmDecider_to_coreWordExpr_polyTimeFn ⟨wQ⟩)))
  set x := encodeSearchInput n []
  have hxlen : x.length = 2 * n + 3 := by simp [x, encodeSearchInput, bmTuple2_eq_pairWord, pairWord_length]
  obtain ⟨T1, M1, s1, hsr, hs0, hsrest, hT1, hM1⟩ := expClockR_run k cF hk x
  set D := (5 * cF + 20) * (2 ^ divStepCount x.length (x.length / 4) (4 * k)) ^ 2
  have hsp2 := wBody.spec (pairWord x (List.replicate (2 ^ D) true))
  have harglen : (pairWord x (List.replicate (2 ^ D) true)).length + 1 = 2 * x.length + 2 ^ D + 2 := by
    rw [pairWord_length, List.length_replicate]
  have hsp2' := evalTransducer_mono_fuel
    (Nat.mul_le_mul_left wBody.coeff
      (Nat.pow_le_pow_left (by omega : 2 * x.length + 2 ^ D + 2 ≤ 2 * x.length + 2 ^ D + 3) wBody.deg))
    (harglen ▸ hsp2)
  have hcomp := evalTransducer_composeSProgBM (compileRProg (expClockR k cF)) wBody.prog hsr hs0 hsrest hsp2'
  have hM1_le : M1 + (6 + 3 + 1) + 1 ≤ 4 * (4 * 2 ^ D + 10 * x.length + 3 * D + 20) + 6 + 11 := by omega
  have hprod_le : 16 * T1 * (M1 + (6 + 3 + 1) + 1) ≤
      16 * (16 * ((x.length + 1) * (4 * k * (2 * x.length + 3) + 5) + 5 * cF + 4 * D + 16 * x.length + 60) *
        ((4 * 2 ^ D + 10 * x.length + 3 * D + 20) + 1)) *
        (4 * (4 * 2 ^ D + 10 * x.length + 3 * D + 20) + 6 + 11) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 16 hT1) hM1_le
  have hfuel : 16 * T1 * (M1 + (6 + 3 + 1) + 1) + wBody.coeff * (2 * x.length + 2 ^ D + 3) ^ wBody.deg ≤
      nwSearchTime k cF wBody.coeff wBody.deg n := by
    have htime_eq : nwSearchTime k cF wBody.coeff wBody.deg n =
        16 * (16 * ((x.length + 1) * (4 * k * (2 * x.length + 3) + 5) + 5 * cF + 4 * D + 16 * x.length + 60) *
          ((4 * 2 ^ D + 10 * x.length + 3 * D + 20) + 1)) *
          (4 * (4 * 2 ^ D + 10 * x.length + 3 * D + 20) + 6 + 11) +
          wBody.coeff * (2 * x.length + 2 ^ D + 3) ^ wBody.deg := by
      dsimp only [nwSearchTime, D]; rw [hxlen]
    rw [htime_eq]; exact Nat.add_le_add_right hprod_le _
  have hfin := evalTransducer_mono_fuel hfuel hcomp
  simp only [fstWord_pairWord, sndWord_pairWord] at hfin
  rw [hfin]; rfl

private theorem mul_add_le_two_pow (A b : Nat) (hb : max 8 (2 * A) ≤ b) : A * (b + 2) ≤ 2 ^ b := by
  have hlin : ∀ m : Nat, 4 ≤ m → 2 * m + 3 ≤ 2 ^ m := fun m hm => by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ r hr _ =>
        have : 16 ≤ 2 ^ r := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hr)
        rw [Nat.pow_succ']; omega
  have hm4 : 4 ≤ b / 2 := by omega
  have h1 : A ≤ 2 ^ (b / 2) := le_trans (by omega) (le_trans (by omega : b / 2 ≤ 2 * (b / 2) + 3) (hlin _ hm4))
  have h2 : b + 2 ≤ 2 ^ (b / 2) := le_trans (by omega : b + 2 ≤ 2 * (b / 2) + 3) (hlin _ hm4)
  exact le_trans (Nat.mul_le_mul h1 h2) (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))

/-- **Strict Subexponential Time Bound for `clockedOS17NWSearchProg`:**
For every `k ≥ 1`, `cF`, `wF`, `Q`, `wQ`, `clockedOS17NWSearchProg F k cF wF Q wQ` satisfies
`IsSubexpTimeBound k` (`timeBound n ≤ 2 ^ e` with `e ^ k ≤ n` for all large `n`). -/
theorem clockedOS17NWSearchProg_time_subexp (F : (m : Nat) → (Fin m → Bool) → Bool) {k cF : Nat}
    (hk : 1 ≤ k) (wF : ClockedExpFamily F cF) (Q : StringProp) (wQ : BMDeciderWitness Q) :
    IsSubexpTimeBound k (clockedOS17NWSearchProg F k cF wF Q wQ).timeBound := by
  dsimp only [clockedOS17NWSearchProg]
  set wBody := Classical.choice ((corePolyTimeFn_iff_bmPolyTimeFn _).mp
    (core_nwSearchBody wF.prog k cF (bmDecider_to_coreWordExpr_polyTimeFn ⟨wQ⟩)))
  let A := (wBody.deg + 8) * (5 * cF + 20) + 4 * k + wBody.coeff + 20; let B := max 8 (2 * A)
  refine ⟨2 ^ (4 * k * B + 2) + 4, fun n hn => ?_⟩
  set N := 2 * n + 3; set b := divStepCount N (N / 4) (4 * k); set m2 := 2 ^ b; set D := (5 * cF + 20) * m2 ^ 2
  have hb_ge : B ≤ b := by
    by_contra hlt
    have hltN := divStepCount_lt_pow_succ N (N / 4) (4 * k) (divStepCount_div_eq_zero (by omega) (by omega))
    have hpowB := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.mul_le_mul_left (4 * k) (by omega : b + 1 ≤ B))
    have h4B : 4 * 2 ^ (4 * k * B) = 2 ^ (4 * k * B + 2) := by rw [pow_add, show 2 ^ 2 = 4 by rfl, Nat.mul_comm]
    have h4le := Nat.mul_le_mul_left 4 (le_trans (Nat.succ_le_of_lt hltN) hpowB); omega
  have hm2_ge_m : A * (b + 2) ≤ m2 := mul_add_le_two_pow A b hb_ge
  have hm2_ge_A : A ≤ m2 := le_trans (Nat.le_mul_of_pos_right A (by omega)) hm2_ge_m
  have hm2_ge1 : 1 ≤ m2 := Nat.one_le_two_pow; have hm2_sq : m2 ≤ m2 ^ 2 := by rw [sq]; exact Nat.le_mul_self m2
  have hm2_le_D : m2 ≤ D := le_trans hm2_sq (Nat.le_mul_of_pos_left _ (by omega : 0 < 5 * cF + 20))
  have hD_ge26 : 26 ≤ D := by
    have : 2 ^ 8 ≤ m2 := Nat.pow_le_pow_right (by decide) (by omega); exact le_trans (by omega) hm2_le_D
  have hD_le_2D : D ≤ 2 ^ D := Nat.le_of_lt Nat.lt_two_pow_self
  have hN_le_2D : N ≤ 2 ^ D := by
    have hltN := divStepCount_lt_pow_succ N (N / 4) (4 * k) (divStepCount_div_eq_zero (by omega) (by omega))
    have h4k_le : 4 * k * (b + 1) + 3 ≤ D := by
      have hle := Nat.mul_le_mul_right (b + 2) (by dsimp [A]; omega : 4 * k ≤ A)
      have h4le : 4 * k * (b + 1) + 3 ≤ 4 * k * (b + 2) := by rw [Nat.mul_add, Nat.mul_add]; omega
      exact le_trans h4le (le_trans hle (le_trans hm2_ge_m hm2_le_D))
    have h4lt := Nat.mul_le_mul_left 4 (Nat.succ_le_of_lt hltN); rw [Nat.succ_eq_add_one] at h4lt
    have hpow2 : 4 * 2 ^ (4 * k * (b + 1)) ≤ 2 ^ (4 * k * (b + 1) + 3) := by
      rw [pow_add]; have : 1 ≤ 2 ^ (4 * k * (b + 1)) := Nat.one_le_two_pow; omega
    exact le_trans (by omega : N ≤ 4 * (N / 4 + 1))
      (le_trans h4lt (le_trans hpow2 (Nat.pow_le_pow_right (by decide) h4k_le)))
  refine ⟨(wBody.deg + 8) * D, ?_, ?_⟩
  · have hc_le : (wBody.deg + 8) * (5 * cF + 20) ≤ m2 := le_trans (by dsimp [A]; omega) hm2_ge_A
    have he_le : (wBody.deg + 8) * D ≤ m2 ^ 3 := by
      calc (wBody.deg + 8) * D = ((wBody.deg + 8) * (5 * cF + 20)) * m2 ^ 2 := by dsimp [D]; ring
        _ ≤ m2 * m2 ^ 2 := Nat.mul_le_mul_right _ hc_le
        _ = m2 ^ 3 := by ring
    have hpow_k : ((wBody.deg + 8) * D) ^ k ≤ m2 ^ (4 * k) :=
      le_trans (Nat.pow_le_pow_left he_le k) (by rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right hm2_ge1 (by omega))
    have hm4k : m2 ^ (4 * k) ≤ max 1 (N / 4) := by
      dsimp only [m2, b]; rw [← Nat.pow_mul, Nat.mul_comm b (4 * k)]; exact divStepCount_pow_le N (N / 4) (4 * k)
    have hn4_gt : 4 ≤ n := by have := Nat.one_le_two_pow (n := 4 * k * B + 2); omega
    exact le_trans hpow_k (le_trans hm4k (max_le (by omega) (by dsimp [N]; omega)))
  · dsimp only [nwSearchTime]
    have hcf_le_D : 5 * cF ≤ D := le_trans (Nat.le_mul_of_pos_right _ (by exact Nat.one_le_pow 2 m2 hm2_ge1))
      (Nat.mul_le_mul_right _ (by omega : 5 * cF ≤ 5 * cF + 20))
    have hk_le : 4 * k ≤ 2 ^ D := le_trans (by dsimp [A]; omega) (le_trans hm2_ge_A (le_trans hm2_le_D hD_le_2D))
    have hcf_le : 5 * cF ≤ 2 ^ D := le_trans hcf_le_D hD_le_2D
    have hco_le : wBody.coeff ≤ 2 ^ D := le_trans (by dsimp [A]; omega) (le_trans hm2_ge_A (le_trans hm2_le_D hD_le_2D))
    have hdeg_le_A : wBody.deg ≤ A := by
      have hmul : wBody.deg ≤ (wBody.deg + 8) * (5 * cF + 20) :=
        le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < 5 * cF + 20)) (Nat.mul_le_mul_right _ (by omega))
      dsimp only [A]; omega
    have hdeg_le : wBody.deg ≤ D := le_trans hdeg_le_A (le_trans hm2_ge_A hm2_le_D)
    have h2D_3D : 2 ^ D ≤ 2 ^ (3 * D) := Nat.pow_le_pow_right (by decide) (by omega)
    have hT1_f1 : (N + 1) * (4 * k * (2 * N + 3) + 5) + 5 * cF + 4 * D + 16 * N + 60 ≤ 2 ^ (3 * D + 5) := by
      have h1 : N + 1 ≤ 2 * 2 ^ D := by omega
      have h2 : 4 * k * (2 * N + 3) + 5 ≤ 4 * 2 ^ (2 * D) := by
        have hb : 4 * k * (2 * N + 3) ≤ 2 ^ D * (3 * 2 ^ D) := Nat.mul_le_mul hk_le (by omega)
        rw [show 2 ^ D * (3 * 2 ^ D) = 3 * 2 ^ (2 * D) by rw [show 2 * D = D + D by omega, pow_add]; ring] at hb
        have : 5 ≤ 2 ^ (2 * D) := le_trans (by decide : 5 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by decide) (by omega)); omega
      have h3 : (N + 1) * (4 * k * (2 * N + 3) + 5) ≤ 8 * 2 ^ (3 * D) :=
        le_trans (Nat.mul_le_mul h1 h2) (by rw [show 3 * D = D + 2 * D by omega, pow_add]; ring_nf; exact le_rfl)
      have h4 : 5 * cF + 4 * D + 16 * N + 60 ≤ 24 * 2 ^ (3 * D) := by
        have : 60 ≤ 2 ^ D := le_trans (by decide : 60 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by decide) (by omega)); omega
      calc _ ≤ 32 * 2 ^ (3 * D) := by omega
        _ = 2 ^ (3 * D + 5) := by rw [pow_add, show 2 ^ 5 = 32 by rfl, Nat.mul_comm]
    have hM_f2 : 4 * 2 ^ D + 10 * N + 3 * D + 20 + 1 ≤ 2 ^ (D + 5) := by
      rw [pow_add]; have : 2 ^ 5 = 32 := rfl; omega
    have hT1_all : 16 * (16 * ((N + 1) * (4 * k * (2 * N + 3) + 5) + 5 * cF + 4 * D + 16 * N + 60) *
        ((4 * 2 ^ D + 10 * N + 3 * D + 20) + 1)) * (4 * (4 * 2 ^ D + 10 * N + 3 * D + 20) + 6 + 11) ≤
        2 ^ ((wBody.deg + 7) * D) := by
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 16 hT1_f1) hM_f2
      have h4m := Nat.mul_le_mul_left 4 hM_f2
      have h17 : 13 ≤ 2 ^ (D + 7) :=
        le_trans (by decide : 13 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
      have h2p : 4 * 2 ^ (D + 5) = 2 ^ (D + 7) :=
        calc 4 * 2 ^ (D + 5) = 2 ^ 2 * 2 ^ (D + 5) := rfl
          _ = 2 ^ (2 + (D + 5)) := (pow_add 2 2 (D + 5)).symm
          _ = 2 ^ (D + 7) := congrArg (2 ^ ·) (by omega)
      have h8p : 2 ^ (D + 7) + 2 ^ (D + 7) = 2 ^ (D + 8) :=
        calc 2 ^ (D + 7) + 2 ^ (D + 7) = 2 * 2 ^ (D + 7) := (Nat.two_mul _).symm
          _ = 2 ^ (D + 7 + 1) := (pow_succ' 2 (D + 7)).symm
          _ = 2 ^ (D + 8) := congrArg (2 ^ ·) (by omega)
      have h2 : 4 * (4 * 2 ^ D + 10 * N + 3 * D + 20) + 6 + 11 ≤ 2 ^ (D + 8) :=
        calc 4 * (4 * 2 ^ D + 10 * N + 3 * D + 20) + 6 + 11
            = 4 * (4 * 2 ^ D + 10 * N + 3 * D + 20 + 1) + 13 := by omega
          _ ≤ 4 * 2 ^ (D + 5) + 2 ^ (D + 7) := Nat.add_le_add h4m h17
          _ = 2 ^ (D + 8) := by rw [h2p, h8p]
      have hprod := Nat.mul_le_mul (Nat.mul_le_mul_left 16 h1) h2
      have hpow : 16 * (16 * 2 ^ (3 * D + 5) * 2 ^ (D + 5)) * 2 ^ (D + 8) = 2 ^ (5 * D + 26) := by
        rw [show (16 : Nat) = 2 ^ 4 by rfl]
        simp only [← pow_add]
        exact congrArg (2 ^ ·) (by omega)
      have hexp : 5 * D + 26 ≤ (wBody.deg + 7) * D := by rw [Nat.add_mul, Nat.add_mul 5 2 D]; omega
      rw [hpow] at hprod; exact le_trans hprod (Nat.pow_le_pow_right (by decide) hexp)
    have hT2_all : wBody.coeff * (2 * N + 2 ^ D + 3) ^ wBody.deg ≤ 2 ^ ((wBody.deg + 7) * D) := by
      have hbase : 2 * N + 2 ^ D + 3 ≤ 2 ^ (D + 2) := by rw [pow_add]; have : 2 ^ 2 = 4 := rfl; omega
      have hpow := Nat.mul_le_mul hco_le (Nat.pow_le_pow_left hbase wBody.deg)
      rw [← Nat.pow_mul, ← pow_add] at hpow
      refine le_trans hpow (Nat.pow_le_pow_right (by decide) ?_)
      rw [Nat.add_mul D 2 wBody.deg, Nat.add_mul wBody.deg 7 D, Nat.mul_comm wBody.deg D]
      have : 2 * wBody.deg ≤ 2 * D := Nat.mul_le_mul_left 2 hdeg_le; omega
    have hsum_le := Nat.add_le_add hT1_all hT2_all
    have h2pow : 2 ^ ((wBody.deg + 7) * D) + 2 ^ ((wBody.deg + 7) * D) = 2 ^ ((wBody.deg + 7) * D + 1) := by
      rw [pow_succ']; omega
    have hexp_f : (wBody.deg + 7) * D + 1 ≤ (wBody.deg + 8) * D := by
      rw [Nat.add_mul (wBody.deg + 7) 1 D, Nat.one_mul]; omega
    exact le_trans hsum_le (h2pow ▸ Nat.pow_le_pow_right (by decide) hexp_f)

/-- **Case 2 Main Theorem (`clockedOS17NWSearchProg_hits_of_avgCaseHard`):**
For every `k ≥ 1`, `c`, `wF : ClockedExpFamily F cF`, dense `Q`, and `wQ : BMDeciderWitness Q`
with `wQ.deg ≤ c`, `clockedOS17NWSearchProg F k cF wF Q wQ` outputs a canonical `Q`-witness
at all sufficiently large `n` where `ClockedIsOS17AvgCaseHardAt F k c n` holds. -/
theorem clockedOS17NWSearchProg_hits_of_avgCaseHard (F : (m : Nat) → (Fin m → Bool) → Bool)
    {k c cF : Nat} (hk : 1 ≤ k) (wF : ClockedExpFamily F cF) {Q : StringProp}
    (wQ : BMDeciderWitness Q) (hwQ : wQ.deg ≤ c) (hDense : IsInvPolyDense Q c) :
    ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n → ClockedIsOS17AvgCaseHardAt F k c n →
      ∃ y : List Bool, (clockedOS17NWSearchProg F k cF wF Q wQ).run n = some y ∧ Q y = true ∧ y.length = n ∧
        IsZeroErrorPseudoDetAt
          (detToClockedRandSearchProg (clockedOS17NWSearchProg F k cF wF Q wQ)).toLegacy Q n y := by
  let P := clockedOS17NWSearchProg F k cF wF Q wQ; let Kcirc := 1320 * (wQ.prog.length + wQ.coeff + 2) ^ 3
  refine ⟨max (os17DesignThreshold k) (max Kcirc 1), fun n hn hHard => ?_⟩
  have hthresh : os17DesignThreshold k ≤ n := le_trans (le_max_left _ _) hn
  have hK : Kcirc ≤ n + 1 := by have := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn); omega
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  let C := tableauToB2 wQ.prog [] n (wQ.coeff * (n + 1) ^ wQ.deg)
  obtain ⟨hCwf, hCvc, hCsz0, hCev⟩ := tableauToB2_spec wQ.prog [] hn1 (wQ.coeff * (n + 1) ^ wQ.deg)
  have hCsz : C.size ≤ (n + 1) ^ (3 * c + 4) := by
    have hpow1 : 1 ≤ (n + 1) ^ (c + 1) := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have hpowd : (n + 1) ^ wQ.deg ≤ (n + 1) ^ (c + 1) := Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
    have hn_le : n + 1 ≤ (n + 1) ^ (c + 1) := Nat.le_self_pow (by omega) (n + 1)
    have hsum : wQ.prog.length + ([] : Word).length + n + wQ.coeff * (n + 1) ^ wQ.deg + 1 ≤
        (wQ.prog.length + wQ.coeff + 2) * (n + 1) ^ (c + 1) := by
      have : wQ.prog.length ≤ wQ.prog.length * (n + 1) ^ (c + 1) := Nat.le_mul_of_pos_right _ hpow1
      have : wQ.coeff * (n + 1) ^ wQ.deg ≤ wQ.coeff * (n + 1) ^ (c + 1) := Nat.mul_le_mul_left _ hpowd
      simp only [List.length_nil, Nat.add_zero]; nlinarith
    have hcube := Nat.pow_le_pow_left hsum 3; rw [Nat.mul_pow, ← Nat.pow_mul] at hcube
    calc C.size ≤ 1320 * (wQ.prog.length + ([] : Word).length + n + wQ.coeff * (n + 1) ^ wQ.deg + 1) ^ 3 := hCsz0
      _ ≤ Kcirc * (n + 1) ^ ((c + 1) * 3) := by dsimp [Kcirc]; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 1320 hcube
      _ ≤ (n + 1) * (n + 1) ^ (3 * c + 3) := by
          rw [show (c + 1) * 3 = 3 * c + 3 by ring]; exact Nat.mul_le_mul_right _ hK
      _ = (n + 1) ^ (3 * c + 4) := by rw [show 3 * c + 4 = (3 * c + 3) + 1 by omega, ← pow_succ']
  have hCeval : ∀ x : Word, x.length = n → C.eval x = Q x := fun x hx => by
    have hvec : evalB2Fin C (listToVec n x) = true ↔ Q (vecToList (listToVec n x)) = true := by
      rw [hCev (listToVec n x), List.nil_append, finVecToWord_eq_vecToList]
      have hev := wQ.spec (vecToList (listToVec n x)); rw [vecToList_length] at hev; rw [hev]; simp
    have hx_eq : vecToList (listToVec n x) = x := vecToList_listToVec hx
    have h1 : C.eval x = evalB2Fin C (listToVec n x) := by dsimp [evalB2Fin]; rw [finVecToWord_eq_vecToList, hx_eq]
    rw [hx_eq] at hvec; rw [h1]; exact Bool.eq_iff_iff.mpr hvec
  have hBdense : 2 ^ n ≤ (n + 1) ^ c * countSatisfying C.eval n := by
    have hcnt_eq : countSatisfying C.eval n = countSatisfying Q n := by
      unfold countSatisfying; congr 1; ext idx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hCeval _ (finToBits_length n idx)]
    rw [hcnt_eq]; simpa using (hDense n).2
  set x := encodeSearchInput n []; set b := divStepCount x.length (x.length / 4) (4 * k); set m2 := 2 ^ b
  set D := (5 * cF + 20) * m2 ^ 2; set q := os17PrimeScale k n; set m := floorRoot (4 * k) n (by omega)
  obtain ⟨z0, hz⟩ := nwGen_hits_b2_of_avgCaseHard hn1 (os17PolyDesign hk hthresh) hHard C hCwf hCvc hCsz hBdense
  have hzQ :
      Q (vecToList (nwGen (os17PolyDesign hk hthresh).sets (F (os17PrimeScale k n)) (finPowToVec z0))) = true := by
    rwa [← hCeval _ (vecToList_length _)]
  obtain ⟨_, _, _, hq_le_m, _⟩ := os17PrimeScale_bounds hk hthresh
  have hq_pos : 1 ≤ q := Nat.Prime.pos (os17PrimeScale_prime k n)
  have hm_le_n : m ≤ n := le_trans (Nat.le_self_pow (by omega) m) (floorRoot_pow_le (r := 4 * k) (n := n) (by omega))
  have hm_lt_4m2 : m < 4 * m2 := by
    have hxlen : x.length = 2 * n + 3 := by simp [x, encodeSearchInput, bmTuple2_eq_pairWord, pairWord_length]
    have hltN := divStepCount_lt_pow_succ x.length (x.length / 4) (4 * k)
      (divStepCount_div_eq_zero (by omega) (by omega))
    have hn_lt : n < (4 * m2) ^ (4 * k) := by
      have h4k2 : 4 * k * (b + 1) + 2 ≤ 4 * k * b + 8 * k := by rw [Nat.mul_add, Nat.mul_one]; omega
      have hpow : 2 ^ (4 * k * (b + 1) + 2) ≤ (4 * m2) ^ (4 * k) := by
        rw [show (4 * m2) ^ (4 * k) = 2 ^ (4 * k * b + 8 * k) by
          rw [show (4 : Nat) = 2 ^ 2 by rfl, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← pow_add]; ring]
        exact Nat.pow_le_pow_right (by decide) h4k2
      have h4p : 4 * 2 ^ (4 * k * (b + 1)) = 2 ^ (4 * k * (b + 1) + 2) := by
        rw [pow_add, show 2 ^ 2 = 4 by rfl, Nat.mul_comm]
      have hxdiv : n < 4 * (x.length / 4 + 1) := by omega
      exact lt_of_lt_of_le hxdiv (le_trans (Nat.mul_le_mul_left 4 (Nat.succ_le_of_lt hltN)) (by rw [h4p]; exact hpow))
    by_contra hge
    have hpow_le := Nat.pow_le_pow_left (not_lt.mp hge) (4 * k)
    have hfp := floorRoot_pow_le (r := 4 * k) (n := n) (by omega)
    exact absurd (lt_of_lt_of_le hn_lt (le_trans hpow_le hfp)) (lt_irrefl n)
  have hq_le_4m2 : q ≤ 4 * m2 := le_trans hq_le_m (le_of_lt hm_lt_4m2)
  have hm1 : 1 ≤ m2 := Nat.one_le_two_pow; have hsq : m2 ≤ m2 ^ 2 := by rw [sq]; exact Nat.le_mul_self m2
  have hq2 : q * q ≤ D := le_trans (Nat.mul_le_mul hq_le_4m2 hq_le_4m2)
    (by rw [show 4 * m2 * (4 * m2) = 16 * m2 ^ 2 by ring]; exact Nat.mul_le_mul_right _ (by omega))
  have hcf : cF * (q + 1) ≤ D := by
    have h5 : cF * (5 * m2 ^ 2) = (cF * 5) * m2 ^ 2 := by ring
    exact le_trans (Nat.mul_le_mul_left cF (by omega : q + 1 ≤ 5 * m2 ^ 2))
      (h5 ▸ Nat.mul_le_mul_right (m2 ^ 2) (by omega : cF * 5 ≤ 5 * cF + 20))
  have hne := scanScalesW_complete wF.prog k cF Q n D q hq_pos (le_trans hq_le_m hm_le_n) hq2 hcf
    (vecToList (finPowToVec z0)) (vecToList_length _) (by rw [evalCandW_eq_nwGen wF hk hthresh z0]; exact hzQ)
  rcases scanScalesW_sound wF.prog k cF Q (List.replicate n true) (List.replicate (2 ^ D) true) with
      he | ⟨y, hy_eq, hylen, hyQ⟩
  · exfalso; simp [he] at hne
  · have hrun : P.run n = some y := by
      dsimp only [P]; rw [clockedOS17NWSearchProg_run_eq hk wF Q wQ n]
      have hfst : fstWord (encodeSearchInput n []).tail.tail = List.replicate n true := fstWord_pairWord _ _
      dsimp only [nwSearchBody]; rw [hfst, hy_eq]; rfl
    have hylen' : y.length = n := by simpa using hylen
    exact ⟨y, hrun, hyQ, hylen', (det_to_zeroErrorPseudoDet P.toLegacy Q n y hrun hyQ hylen').2⟩

/-- **Re-Anchored `OS '17` Unconditional Hardness-vs-Subexponential HSG Dichotomy
(`clocked_os17_unconditional_hardness_vs_subexp_hsg_dichotomy`):**
Either `F` admits `a.e.` polynomial-size `(1/2 + 1/poly)`-approximating circuits along the prime
scale `os17PrimeScale k n` against `clockedOS17HardnessSize k c n`, OR for every `Q` with a clocked
decider witness `wQ.deg ≤ c`, `clockedOS17NWSearchProg` solves `Q` deterministically infinitely
often in strict subexponential time `IsSubexpTimeBound k`. -/
theorem clocked_os17_unconditional_hardness_vs_subexp_hsg_dichotomy
    (F : (m : Nat) → (Fin m → Bool) → Bool) {k c cF : Nat} (hk : 1 ≤ k) (wF : ClockedExpFamily F cF) :
    (∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n → ¬ ClockedIsOS17AvgCaseHardAt F k c n) ∨
    (∀ (Q : StringProp) (wQ : BMDeciderWitness Q), wQ.deg ≤ c → IsInvPolyDense Q c →
      let P := clockedOS17NWSearchProg F k cF wF Q wQ
      IsSubexpTimeBound k P.timeBound ∧ ClockedSolvesDetIO P Q ∧
        ClockedSolvesZeroErrorPseudoDetIO (detToClockedRandSearchProg P) Q) := by
  by_cases hHardIO : ∀ N₀ : Nat, ∃ n : Nat, N₀ ≤ n ∧ ClockedIsOS17AvgCaseHardAt F k c n
  · right; intro Q wQ hwQ hDense; dsimp only
    have hTime := clockedOS17NWSearchProg_time_subexp F hk wF Q wQ
    obtain ⟨n₀, hHit⟩ := clockedOS17NWSearchProg_hits_of_avgCaseHard F hk wF wQ hwQ hDense
    refine ⟨hTime, fun N₀ => ?_, fun N₀ => ?_⟩
    · obtain ⟨n, hn, hH⟩ := hHardIO (max N₀ n₀)
      obtain ⟨y, hr, hyQ, hyl, _⟩ := hHit n (le_trans (le_max_right _ _) hn) hH
      exact ⟨n, le_trans (le_max_left _ _) hn, y, hr, hyQ, hyl⟩
    · obtain ⟨n, hn, hH⟩ := hHardIO (max N₀ n₀)
      obtain ⟨y, _, _, _, hzp⟩ := hHit n (le_trans (le_max_right _ _) hn) hH
      exact ⟨n, le_trans (le_max_left _ _) hn, y, hzp⟩
  · left; push Not at hHardIO; exact hHardIO

/-- **Re-Anchored `OS '17` Win-Win Dichotomy Under `ClockedUniformPSPACECollapseBridge`:**
Either every `1 / (n + 1)^c`-dense `P`-checkable property (`wQ.deg ≤ c`) has an `a.e.`
polynomial-time zero-error pseudodeterministic algorithm (`ClockedRandSearchProg`) outputting
`lexFirstWitness Q n`, OR every such property has an `i.o.` deterministic subexponential-time
(`ClockedDetSearchProg`) algorithm. -/
theorem clocked_os17_win_win_dichotomy
    (F : (m : Nat) → (Fin m → Bool) → Bool) {k c cF : Nat} (hk : 1 ≤ k) (wF : ClockedExpFamily F cF)
    (hBridge : ClockedUniformPSPACECollapseBridge F k c) :
    (∀ Q : StringProp, (∃ wQ : BMDeciderWitness Q, wQ.deg ≤ c) → IsInvPolyDense Q c →
      ∃ A : ClockedRandSearchProg, IsPolyBound A.timeBound ∧ ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
        ∃ y : List Bool, lexFirstWitness Q n = some y ∧ IsZeroErrorPseudoDetAt A.toLegacy Q n y) ∨
    (∀ Q : StringProp, (∃ wQ : BMDeciderWitness Q, wQ.deg ≤ c) → IsInvPolyDense Q c →
      ∃ P : ClockedDetSearchProg, IsSubexpTimeBound k P.timeBound ∧ ClockedSolvesDetIO P Q) := by
  rcases clocked_os17_unconditional_hardness_vs_subexp_hsg_dichotomy F (c := c) hk wF with hEasy | hHard
  · left; intro Q hQ hDense; obtain ⟨B⟩ := hBridge hEasy Q hQ hDense
    have hZPP := clocked_zppBitOracle_to_zeroErrorPseudoDet (n₀ := 0) (num := fun _ => 1) (den := fun n => (n + 1) ^ c)
      (fun n _ => hDense n) (fun _ _ => Nat.one_pos) B
    exact ⟨clockedAssembleFromZeroError B, hZPP.1, max 0 B.threshold, hZPP.2⟩
  · right; intro Q ⟨wQ, hwQ⟩ hDense; obtain ⟨hT, hDet, _⟩ := hHard Q wQ hwQ hDense; exact ⟨_, hT, hDet⟩

/-- **Re-Anchored `OS '17` Corollary — `i.o.-SUBEXP` Zero-Error Pseudodeterminism in Both
Branches (`clocked_os17_io_subexp_zeroErrorPseudoDet`):**
Under `ClockedUniformPSPACECollapseBridge F k c`, in BOTH win-win branches every dense
`BMDeciderWitness` property `Q` (`wQ.deg ≤ c`) admits a `ClockedRandSearchProg` running in
strict subexponential time `IsSubexpTimeBound k` solving `Q` zero-error pseudodeterministically
infinitely often. -/
theorem clocked_os17_io_subexp_zeroErrorPseudoDet
    (F : (m : Nat) → (Fin m → Bool) → Bool) {k c cF : Nat} (hk : 1 ≤ k) (wF : ClockedExpFamily F cF)
    (hBridge : ClockedUniformPSPACECollapseBridge F k c) :
    ∀ Q : StringProp, (∃ wQ : BMDeciderWitness Q, wQ.deg ≤ c) → IsInvPolyDense Q c →
      ∃ A : ClockedRandSearchProg, IsSubexpTimeBound k A.timeBound ∧ ClockedSolvesZeroErrorPseudoDetIO A Q := by
  intro Q hQ hDense; rcases clocked_os17_win_win_dichotomy F hk wF hBridge with hC1 | hC2
  · obtain ⟨A, hAp, n₀, hAe⟩ := hC1 Q hQ hDense
    refine ⟨A, polyBound_implies_subexpTimeBound hAp hk, fun N₀ => ?_⟩
    obtain ⟨y, _, hzp⟩ := hAe (max N₀ n₀) (le_max_right N₀ n₀); exact ⟨max N₀ n₀, le_max_left _ _, y, hzp⟩
  · obtain ⟨P, hPs, hPio⟩ := hC2 Q hQ hDense
    refine ⟨detToClockedRandSearchProg P, hPs, fun N₀ => ?_⟩
    obtain ⟨n, hn, y, hr, hyQ, hyl⟩ := hPio N₀
    exact ⟨n, hn, y, (det_to_zeroErrorPseudoDet P.toLegacy Q n y hr hyQ hyl).2⟩

/-- **Re-Anchored `OS '17` Subexponential Prime Construction Corollary:**
Under `ClockedUniformPSPACECollapseBridge F k c` (`1 ≤ k`, `3 ≤ c`) and a polynomial-time
primality decider `wAKS : BMDeciderWitness paddedNBitPrime` (`wAKS.deg ≤ c`), there exists a
strict subexponential `ClockedRandSearchProg` finding canonical `n`-bit primes (`2^(n-1) ≤
bitsToNat y`, `Nat.Prime (bitsToNat y)`) for infinitely many `n ≥ 4`. -/
theorem clocked_os17_subexp_prime_construction
    (F : (m : Nat) → (Fin m → Bool) → Bool) {k c cF : Nat} (hk : 1 ≤ k) (hc : 3 ≤ c)
    (wF : ClockedExpFamily F cF) (hBridge : ClockedUniformPSPACECollapseBridge F k c)
    (wAKS : BMDeciderWitness paddedNBitPrime) (hwAKS : wAKS.deg ≤ c) :
    ∃ A : ClockedRandSearchProg, IsSubexpTimeBound k A.timeBound ∧ ∀ N₀ : Nat, ∃ n : Nat,
      max N₀ 4 ≤ n ∧ ∃ y : List Bool, IsZeroErrorPseudoDetAt A.toLegacy isNBitPrime n y ∧
        y.length = n ∧ 2 ^ (n - 1) ≤ bitsToNat y ∧ Nat.Prime (bitsToNat y) := by
  have hDenseC : IsInvPolyDense paddedNBitPrime c := fun n =>
    ⟨by positivity, le_trans (paddedNBitPrime_invPolyDense n).2
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos n) hc))⟩
  obtain ⟨A, hAsub, hAio⟩ :=
    clocked_os17_io_subexp_zeroErrorPseudoDet F hk wF hBridge paddedNBitPrime ⟨wAKS, hwAKS⟩ hDenseC
  refine ⟨A, hAsub, fun N₀ => ?_⟩; obtain ⟨n, hn, y, hzp⟩ := hAio (max N₀ 4)
  have hyl := hzp.1.2.1; have h4 : 4 ≤ n := le_trans (le_max_right _ _) hn
  have hyP : isNBitPrime y = true := by have h := hzp.1.1; rwa [paddedNBitPrime_eq_isNBitPrime (by omega)] at h
  have hyPr : 2 ^ (n - 1) ≤ bitsToNat y ∧ Nat.Prime (bitsToNat y) := by have := of_decide_eq_true hyP; rwa [hyl] at this
  exact ⟨n, hn, y, ⟨⟨hyP, hyl, hzp.1.2.2⟩, hzp.2⟩, hyl, hyPr.1, hyPr.2⟩

/-- Forgetful projection from `ClockedDensePProperty` to legacy `DensePProperty`, extracting the
polynomial clock exponents from the physical `BMDecidableInP` witness. -/
noncomputable def ClockedDensePProperty.toLegacy (P : ClockedDensePProperty) : DensePProperty where
  Q := P.Q
  timeC := (Classical.choice P.dec_bm).coeff
  timeK := (Classical.choice P.dec_bm).deg
  minLen := P.minLen
  denC := P.denC
  denK := P.denK
  denC_pos := P.denC_pos
  dense := P.dense

/-- Physical `ClockedDensePProperty` package for `primeWordPred`, requiring an explicit `BMDecidableInP`
primality decider witness `wAKS` and proving `2 ^ n ≤ 2 * (n + 2) ^ 1 * |P_n|` from Chebyshev. -/
def clockedPrimesDenseProperty (wAKS : BMDecidableInP primeWordPred) : ClockedDensePProperty where
  Q := primeWordPred
  dec_bm := wAKS
  minLen := 2
  denC := 2
  denK := 1
  denC_pos := by decide
  dense n hn := Nat.le_trans (prime_density_ge_one_over_2n hn) (Nat.mul_le_mul_right _ (by rw [Nat.pow_one]; omega))

/-- **Re-Anchored `CLORS '23` `i.o.` Polynomial-Time Pseudodeterministic Primes Theorem:**
Preserves the unconditional Chebyshev density (`≥ 1 / (2n)`), Bertrand `n`-bit prime witness,
failure of naive uniform sampling, and the `i.o.` vs `a.e.` scoping guard, while re-anchoring
both general `ClockedDensePProperty` ladders and `clockedPrimesDenseProperty wAKS` directly onto
`ClockedIOPolyPseudodet`. -/
theorem clocked_clors23_io_pseudodet_primes_bridge :
    (∀ n : Nat, 2 ≤ n → 2 ^ n ≤ (2 * n) * ((wordsOfLen n).filter primeWordPred).length) ∧
    (∀ n : Nat, 2 ≤ n → ∃ w ∈ wordsOfLen n,
      primeWordPred w = true ∧ 2 ^ (n - 1) < wordToNat w ∧ wordToNat w < 2 ^ n) ∧
    (∀ (n k : Nat), 2 ≤ n →
      ¬ uniformIdentityGen.SucceedsAt primeWordPred n ∧
      ¬ (uniformMultiSampleGen primeWordPred k).SucceedsAt primeWordPred n) ∧
    (∀ (P : ClockedDensePProperty) (_L : ClockedCLORSWinWinLadder P), ClockedIOPolyPseudodet P.Q) ∧
    (∀ (wAKS : BMDecidableInP primeWordPred)
      (_L : ClockedCLORSWinWinLadder (clockedPrimesDenseProperty wAKS)),
      ClockedIOPolyPseudodet primeWordPred) ∧
    (∀ Q : Word → Bool, ClockedAEPolyPseudodet Q → ClockedIOPolyPseudodet Q) := by
  have hwin : ∀ (P : ClockedDensePProperty) (L : ClockedCLORSWinWinLadder P), ClockedIOPolyPseudodet P.Q := by
    intro P L
    let R : Fin (L.depth + 1) → Nat → Prop := fun j n =>
      n ≤ L.winLen j n ∧ L.winLen j n ≤ L.winC * (n + 2) ^ L.winK ∧ (L.levelGen j).SucceedsAt P.Q (L.winLen j n)
    have hcov : ∀ n : Nat, L.minWin ≤ n → ∃ j : Fin (L.depth + 1), R j n := fun n hn => by
      by_contra hnone
      exact L.hardTarget_incomp n hn (L.compress_of_all_fail n hn fun j hs =>
        hnone ⟨j, L.winLen_ge j n hn, L.winLen_le j n, hs⟩)
    obtain ⟨jStar, hj⟩ := fin_pigeonhole_infinitely_often R hcov
    exact ⟨L.levelGen jStar, fun n₀ => by obtain ⟨n, hn, hl, _, hs⟩ := hj n₀; exact ⟨_, Nat.le_trans hn hl, hs⟩⟩
  exact ⟨clors23_io_poly_pseudodet_primes.1, clors23_io_poly_pseudodet_primes.2.1,
    clors23_io_poly_pseudodet_primes.2.2.1, hwin, fun wAKS L => hwin _ L,
    fun _ => clockedAEPolyPseudodet_implies_io⟩

end ReAnchoredOS17AndCLORS23

end PNP.ClockedOS17AndCLORS23PseudodetRepairCore
