/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ClockedFL93LogSpaceArithCore
import PNP.FL93InteractiveAlternationTheorem

/-!
# Clocked Fortnow-Lund (1993) Public-Coin `IP` and Soundness Amplification

This module provides the clocked public-coin interactive proof foundation for the clean-room
soundness repair of Lance Fortnow and Carsten Lund, *"Interactive proof systems and alternating
time-space complexity"*, *Theoret. Comput. Sci.* **113**(1):55-73 (1993),
`doi:10.1016/0304-3975(93)90210-k`, building a strictly `Type 0`, `Countable` public-coin
interactive proof class (`InClockedPublicCoinIP`) backed by physical
`SHL65OfflineSpaceTMCore.OfflineSpaceTM` verifiers compiled from `WProg` via
`ClockedFL93LogSpaceArithCore.compileWithPrefixScan`.

## Main Results

1. **Clocked Public-Coin IP (`ParamExpr`, `ClockedPublicCoinIPVerifier`, `InClockedPublicCoinIP`):**
   - Strictly `Type 0`, `Countable` verifiers using chunked radix transcripts (`encIPTranscript`),
     a 4-register ABI `(rN, rCopy, rCopies, rRoundOff)`, and physical `SHL65.OfflineSpaceTM`
     compilation (`toOfflineTM_spec`), with countable anti-collapse (`clocked_fl93_ip_anti_collapse`)
     and constructive inhabitation (`clocked_fl93_ip_inhabited`).
2. **Upper Bound & Soundness Amplification (`bellmanVal_equiv`, `clocked_fl93_ip_upper_bound`,
   `clocked_fl93_parAmplify`, `clocked_fl93_seqAmplify`):**
   - Proves exact Bellman invariance under message/coin bijections (`bellmanVal_equiv`), transfers
     the deterministic Bellman upper bound (`clocked_fl93_ip_upper_bound`), compiles `ParamExpr`
     into `WProg` (`wEvalParamExprU`), and proves genuine clocked parallel (`k * bM, k * bC`) and
     sequential (`k * R`) amplification preserving physical `OfflineSpaceTM` execution and raising
     optimal acceptance probability to the `k`-th power.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.ClockedFL93PublicCoinIPTheorem

open scoped BigOperators
open PNP.HeytingRefutationLattice (Word)
open PNP.FL93PublicCoinInteractiveCore
  (PublicCoinVerifier optProverProb bellmanCount bellmanVal bellmanVal_const_false
    bellmanCount_const_false bellmanCount_const_true bellmanVal_const_true
    seqRepeat seqRepeatPred parRepeat parRepeatPred
    optProverProb_seqRepeat optProverProb_parRepeat
    AltMode AltGridMachine)
open PNP.FL93IPToAlternatingSimCore
  (lagrange1 lagrangeGrid lde linePoint layerValBool layerLDE wiringAnd wiringOr gateComb
    fl93MsgDeg fl93LineCont fl93LayerPred fl93ArithVerifier fl93ArithVerifier_completeness
    fl93ArithVerifier_soundness fl93ArithVerifier_soundness_le_third polyMsgEquiv decodePoly
    coinToZMod sumCheckPred)
open PNP.FL93InteractiveAlternationTheorem
  (logLen logLen_ge_two bellmanDecide bellmanEvalNodes fl93_ip_upper_bound)
open PNP.ClockedFL93InteractiveAndATISPRepair
  (ClockedTapeATM InClockedATISP InClockedNC InClockedRuzzoNCk
    exists_lang_not_in_countable_family ClockedOfflineSpaceTM WProg WRes
    maxRegVal regs_le_maxRegVal maxRegVal_le_iff)
open PNP.ClockedFL93LogSpaceArithCore
  (uL sL WRuns WRuns.mono WRuns.seq_true WRuns.seq_sub WRuns.seq_false
    WRuns.seq_cut WRuns.seq_bool WRuns.loopDec_shortCircuit
    maxRegVal_update_le maxRegVal_update_le_of_le
    wSetZero_runs_le wInc_runs_le wSetConst wSetConst_wf wSetConst_runs
    wCopyRaw_runs_le
    NoHighScratch UserUpd UserPreserved
    wConstU wConstU_wf wConstU_nhs wConstU_runs
    wCopyU wCopyU_wf wCopyU_nhs wCopyU_runs
    wAddU wAddU_wf wAddU_nhs wAddU_runs
    wSubU wSubU_wf wSubU_nhs wSubU_runs
    wIfZeroU wIfZeroU_wf wIfZeroU_nhs wIfZeroU_runs
    wIfLtU wIfLtU_wf wIfLtU_nhs wIfLtU_runs
    wIfEqU wIfEqU_wf wIfEqU_nhs wIfEqU_runs
    wMulU wMulU_wf wMulU_nhs wMulU_runs
    wDivModU wDivU wModU wDivModU_wf wDivModU_nhs wDivModU_runs
    wAddModU wAddModU_wf wAddModU_nhs wAddModU_runs
    wMulModU wMulModU_wf wMulModU_nhs wMulModU_runs
    wSubModU wSubModU_wf wSubModU_nhs wSubModU_runs
    wPowModU wPowModU_wf wPowModU_nhs wPowModU_runs
    wClog2U wClog2U_wf wClog2U_nhs wClog2U_runs
    firstPrimeGe firstPrimeGe_spec wFirstPrimeGeU wFirstPrimeGeU_wf wFirstPrimeGeU_runs
    wForLoopU wForLoopU_wf wForLoopU_nhs wForLoopU_runs
    wSwitchU wSwitchU_wf wSwitchU_nhs wSwitchU_runs
    encInputPrefix encInputPrefix_length encInputPrefix_getElem encBitsBE encBitsBE_length encBitsBE_injective
    wReadBitsU wReadBitsU_wf wReadBitsU_nhs wReadBitsU_runs
    wSkipRightU wSkipRightU_wf wSkipRightU_nhs wSkipRightU_runs
    wRewindLeftU wRewindLeftU_wf wRewindLeftU_nhs wRewindLeftU_runs
    optBoolCode wReadInputBitU wReadInputBitU_wf wReadInputBitU_nhs wReadInputBitU_runs
    compileWithPrefixScan compileWithPrefixScan_spec)

/-! ## Section 1: `ParamExpr`, Chunked Radix Transcripts, and `ClockedPublicCoinIPVerifier` -/

section CoreModel

/-- User registers `uL u` are distinct from scratch registers `sL i`. -/
theorem uL_ne_sL {U : ℕ} (u : Fin U) (i : Fin 12) : uL u ≠ sL i := by
  intro h; have hv := congrArg Fin.val h; simp only [uL, sL, Fin.val_castAdd, Fin.val_natAdd] at hv; omega

/-- Scratch registers `sL i` are distinct from user registers `uL u`. -/
theorem sL_ne_uL {U : ℕ} (i : Fin 12) (u : Fin U) : sL i ≠ uL u :=
  (uL_ne_sL u i).symm

/-- Distinct scratch indices map to distinct scratch registers `sL i ≠ sL j`. -/
theorem sL_ne_sL {U : ℕ} {i j : Fin 12} (h : i ≠ j) : (sL i : Fin (U + 12)) ≠ sL j := by
  intro heq; apply h; ext; have hv := congrArg Fin.val heq; simp only [sL, Fin.val_natAdd] at hv; omega

/-- User register embedding `uL : Fin U → Fin (U + 12)` is injective. -/
theorem uL_injective {U : ℕ} : Function.Injective (uL : Fin U → Fin (U + 12)) := by
  intro a b h; ext; simpa [uL] using congrArg Fin.val h

/-- Read back the updated register `dst` from a `UserUpd` postcondition. -/
theorem userUpd_self {U : ℕ} {regs regs' : Fin (U + 12) → ℕ} {dst : Fin U} {val : ℕ}
    (h : UserUpd regs dst val regs') : regs' (uL dst) = val := by
  simpa using h dst

/-- Read back an unmodified user register `u ≠ dst` from a `UserUpd` postcondition. -/
theorem userUpd_ne {U : ℕ} {regs regs' : Fin (U + 12) → ℕ} {dst u : Fin U} {val : ℕ}
    (h : UserUpd regs dst val regs') (hne : u ≠ dst) : regs' (uL u) = regs (uL u) := by
  simpa [hne] using h u

/-- Read back an unmodified user register `u` from `UserUpd` via `u.val ≠ dst.val`. -/
theorem userUpd_val_ne {U : ℕ} {regs regs' : Fin (U + 12) → ℕ} {dst u : Fin U} {val : ℕ}
    (h : UserUpd regs dst val regs') (hne : u.val ≠ dst.val) : regs' (uL u) = regs (uL u) :=
  userUpd_ne h (Fin.ne_of_val_ne hne)

/-- Finite `Type 0`, `Countable` arithmetic expression AST specifying input-length-dependent
protocol parameters (`rounds`, `msgBase`, `msgChunks`, `coinBase`, `coinChunks`) uniformly without
arbitrary unclocked `ℕ → ℕ` function fields. -/
inductive ParamExpr : Type where
  -- Constant natural number `k`.
  | const (k : ℕ)
  -- Input length variable `n = |x|`.
  | nVar
  -- Sum `a + b`.
  | add (a b : ParamExpr)
  -- Truncated subtraction `a - b`.
  | sub (a b : ParamExpr)
  -- Product `a * b`.
  | mul (a b : ParamExpr)
  -- Power `a ^ b`.
  | powE (a b : ParamExpr)
  -- Ceiling base-`2` logarithm `Nat.clog 2 a`.
  | clog2 (a : ParamExpr)
  -- Smallest prime `≥ max 2 a`.
  | firstPrimeGe (a : ParamExpr)
  -- Maximum `max a b`.
  | maxE (a b : ParamExpr)
  deriving DecidableEq

/-- Evaluate a `ParamExpr` at input length `n : ℕ`. -/
noncomputable def ParamExpr.eval : ParamExpr → ℕ → ℕ
  | .const k, _ => k
  | .nVar, n => n
  | .add a b, n => a.eval n + b.eval n
  | .sub a b, n => a.eval n - b.eval n
  | .mul a b, n => a.eval n * b.eval n
  | .powE a b, n => a.eval n ^ b.eval n
  | .clog2 a, n => Nat.clog 2 (a.eval n)
  | .firstPrimeGe a, n => PNP.ClockedFL93LogSpaceArithCore.firstPrimeGe (a.eval n)
  | .maxE a b, n => max (a.eval n) (b.eval n)

/-- Canonical `ParamExpr` for `logLen n = Nat.clog 2 (n + 2) + 1`. -/
def logLenExpr : ParamExpr :=
  .add (.clog2 (.add .nVar (.const 2))) (.const 1)

/-- `logLenExpr` evaluates identically to `FL93InteractiveAlternationTheorem.logLen`. -/
@[simp] theorem logLenExpr_eval (n : ℕ) : logLenExpr.eval n = logLen n := rfl

private def encParamExpr : ParamExpr → ℕ
  | .const k => Nat.pair 0 k
  | .nVar => Nat.pair 1 0
  | .add a b => Nat.pair 2 (Nat.pair (encParamExpr a) (encParamExpr b))
  | .sub a b => Nat.pair 3 (Nat.pair (encParamExpr a) (encParamExpr b))
  | .mul a b => Nat.pair 4 (Nat.pair (encParamExpr a) (encParamExpr b))
  | .powE a b => Nat.pair 5 (Nat.pair (encParamExpr a) (encParamExpr b))
  | .clog2 a => Nat.pair 6 (encParamExpr a)
  | .firstPrimeGe a => Nat.pair 7 (encParamExpr a)
  | .maxE a b => Nat.pair 8 (Nat.pair (encParamExpr a) (encParamExpr b))

private theorem encParamExpr_injective : Function.Injective encParamExpr := by
  intro e₁; induction e₁ with
  | const k₁ => intro e₂ h; cases e₂ <;> simp [encParamExpr, Nat.pair_eq_pair] at h ⊢; exact h
  | nVar => intro e₂ h; cases e₂ <;> simp [encParamExpr, Nat.pair_eq_pair] at h ⊢
  | add _ _ iha ihb =>
    intro e₂ h; cases e₂ <;> simp [encParamExpr, Nat.pair_eq_pair] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
  | sub _ _ iha ihb =>
    intro e₂ h; cases e₂ <;> simp [encParamExpr, Nat.pair_eq_pair] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
  | mul _ _ iha ihb =>
    intro e₂ h; cases e₂ <;> simp [encParamExpr, Nat.pair_eq_pair] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
  | powE _ _ iha ihb =>
    intro e₂ h; cases e₂ <;> simp [encParamExpr, Nat.pair_eq_pair] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
  | clog2 _ iha =>
    intro e₂ h; cases e₂ <;> simp [encParamExpr, Nat.pair_eq_pair] at h ⊢; exact iha h
  | firstPrimeGe _ iha =>
    intro e₂ h; cases e₂ <;> simp [encParamExpr, Nat.pair_eq_pair] at h ⊢; exact iha h
  | maxE _ _ iha ihb =>
    intro e₂ h; cases e₂ <;> simp [encParamExpr, Nat.pair_eq_pair] at h ⊢; exact ⟨iha h.1, ihb h.2⟩

/-- `ParamExpr` is `Countable`. -/
instance instCountableParamExpr : Countable ParamExpr :=
  encParamExpr_injective.countable

/-- Number of contiguous user registers `[base, base + regNeed)` needed to evaluate `ParamExpr`. -/
def ParamExpr.regNeed : ParamExpr → ℕ
  | .const _ | .nVar => 2
  | .clog2 a | .firstPrimeGe a => a.regNeed
  | .add a b | .sub a b | .mul a b | .maxE a b => max a.regNeed (b.regNeed + 1)
  | .powE a b => max a.regNeed (max (b.regNeed + 1) 4)

/-- `ParamExpr.regNeed` is always at least `2`. -/
theorem ParamExpr.regNeed_ge_two : ∀ e : ParamExpr, 2 ≤ e.regNeed
  | .const _ | .nVar => le_rfl
  | .clog2 a | .firstPrimeGe a => a.regNeed_ge_two
  | .add a _ | .sub a _ | .mul a _ | .maxE a _ => le_trans a.regNeed_ge_two (le_max_left _ _)
  | .powE a _ => le_trans a.regNeed_ge_two (le_max_left _ _)

/-- Explicit upper bound on peak register value during `wEvalParamExprU`. -/
noncomputable def ParamExpr.peakBound : ParamExpr → ℕ → ℕ
  | .const k, n => max n k + 1
  | .nVar, n => n + 1
  | .clog2 a, n => max (a.peakBound n) (2 * a.eval n + 1)
  | .firstPrimeGe a, n => max (a.peakBound n) (2 * max 2 (a.eval n) + 2)
  | .add a b, n => max (max (a.peakBound n) (b.peakBound n)) (a.eval n + b.eval n + 1)
  | .sub a b, n => max (a.peakBound n) (b.peakBound n)
  | .mul a b, n => max (max (a.peakBound n) (b.peakBound n)) (a.eval n * b.eval n + 1)
  | .maxE a b, n => max (a.peakBound n) (b.peakBound n)
  | .powE a b, n =>
    max (max (a.peakBound n) (b.peakBound n))
      (max 1 (a.eval n ^ b.eval n) + a.eval n + b.eval n + 1)

/-- Explicit upper bound on `WProg` step count of `wEvalParamExprU`. -/
noncomputable def ParamExpr.stepBound : ParamExpr → ℕ → ℕ
  | .const k, _ => k + 1
  | .nVar, n => 14 * n + 10
  | .clog2 a, n => a.stepBound n + 70 * (a.eval n + 1) ^ 2 + 30
  | .firstPrimeGe a, n => a.stepBound n + 120 * (2 * max 2 (a.eval n) + 3) ^ 4
  | .add a b, n => a.stepBound n + b.stepBound n + 14 * (a.eval n + b.eval n) + 14
  | .sub a b, n => a.stepBound n + b.stepBound n + 14 * (a.eval n + b.eval n) + 14
  | .mul a b, n => a.stepBound n + b.stepBound n + 22 * (a.eval n + 1) * (b.eval n + 1) + 16
  | .maxE a b, n => a.stepBound n + b.stepBound n + 8 * (a.eval n + b.eval n) + 14 * b.eval n + 21
  | .powE a b, n =>
    a.stepBound n + b.stepBound n + 14 * a.eval n + 10 +
      b.eval n * (22 * (max 1 (a.eval n ^ b.eval n) + 1) * (a.eval n + 1) + 30) + 15

private def encSHLDir : PNP.SHL65OfflineSpaceTMCore.Dir → ℕ
  | .left => 0 | .stay => 1 | .right => 2

private theorem encSHLDir_injective : Function.Injective encSHLDir := by
  intro d₁ d₂ h; cases d₁ <;> cases d₂ <;> simp [encSHLDir] at h <;> rfl

private def encWProg {R : ℕ} : WProg R → ℕ
  | .skip => Nat.pair 0 0
  | .fail => Nat.pair 1 0
  | .seq p q => Nat.pair 2 (Nat.pair (encWProg p) (encWProg q))
  | .moveIn d => Nat.pair 3 (encSHLDir d)
  | .ifIn a b c d =>
    Nat.pair 4 (Nat.pair (Nat.pair (encWProg a) (encWProg b)) (Nat.pair (encWProg c) (encWProg d)))
  | .ifDec r a b => Nat.pair 5 (Nat.pair r.val (Nat.pair (encWProg a) (encWProg b)))
  | .setZero r => Nat.pair 6 r.val
  | .inc r => Nat.pair 7 r.val
  | .loopDec r body => Nat.pair 8 (Nat.pair r.val (encWProg body))

private theorem encWProg_injective {R : ℕ} : Function.Injective (@encWProg R) := by
  intro p₁; induction p₁ with
  | skip => intro p₂ h; cases p₂ <;> simp [encWProg, Nat.pair_eq_pair] at h ⊢
  | fail => intro p₂ h; cases p₂ <;> simp [encWProg, Nat.pair_eq_pair] at h ⊢
  | seq _ _ iha ihb =>
    intro p₂ h; cases p₂ <;> simp [encWProg, Nat.pair_eq_pair] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
  | moveIn _ =>
    intro p₂ h; cases p₂ <;> simp [encWProg, Nat.pair_eq_pair] at h ⊢; exact encSHLDir_injective h
  | ifIn _ _ _ _ iha ihb ihc ihd =>
    intro p₂ h; cases p₂ <;> simp [encWProg, Nat.pair_eq_pair] at h ⊢
    exact ⟨iha h.1.1, ihb h.1.2, ihc h.2.1, ihd h.2.2⟩
  | ifDec _ _ _ iha ihb =>
    intro p₂ h; cases p₂ <;> simp [encWProg, Nat.pair_eq_pair] at h ⊢
    exact ⟨Fin.ext h.1, iha h.2.1, ihb h.2.2⟩
  | setZero _ =>
    intro p₂ h; cases p₂ <;> simp [encWProg, Nat.pair_eq_pair] at h ⊢; exact Fin.ext h
  | inc _ =>
    intro p₂ h; cases p₂ <;> simp [encWProg, Nat.pair_eq_pair] at h ⊢; exact Fin.ext h
  | loopDec _ _ ih =>
    intro p₂ h; cases p₂ <;> simp [encWProg, Nat.pair_eq_pair] at h ⊢; exact ⟨Fin.ext h.1, ih h.2⟩

/-- `WProg R` is `Countable` for every register count `R`. -/
instance instCountableWProg (R : ℕ) : Countable (WProg R) :=
  encWProg_injective.countable

/-- Fixed bit-width per radix-`base` digit (`max 1 (Nat.clog 2 base)`). -/
def chunkBits (base : ℕ) : ℕ := max 1 (Nat.clog 2 base)

/-- Every `v < base` fits strictly below `2 ^ chunkBits base`. -/
theorem lt_two_pow_chunkBits {base v : ℕ} (hv : v < base) : v < 2 ^ chunkBits base := by
  have h1 : base ≤ 2 ^ Nat.clog 2 base := Nat.le_pow_clog Nat.one_lt_two base
  have h2 : 2 ^ Nat.clog 2 base ≤ 2 ^ chunkBits base :=
    Nat.pow_le_pow_right (by decide) (le_max_right _ _)
  omega

/-- Extract digit `j` (LSB-first) of `v : ℕ` in radix `base`. -/
def digitAt (base v j : ℕ) : ℕ := (v / base ^ j) % base

/-- When `0 < base`, every radix-`base` digit lies strictly below `base`. -/
theorem digitAt_lt {base : ℕ} (hb : 0 < base) (v j : ℕ) : digitAt base v j < base :=
  Nat.mod_lt _ hb

/-- Encode the `chunks` LSB-first radix-`base` digits of `v`, each in `chunkBits base` big-endian
bits. -/
def encodeDigits (base chunks v : ℕ) : List Bool :=
  (List.finRange chunks).flatMap fun j => encBitsBE (chunkBits base) (digitAt base v j.val)

/-- Exact bit-length of `encodeDigits base chunks v`. -/
@[simp] theorem encodeDigits_length (base chunks v : ℕ) :
    (encodeDigits base chunks v).length = chunks * chunkBits base := by
  unfold encodeDigits; rw [List.length_flatMap]; simp [encBitsBE_length]

/-- Invariance of `encodeDigits` under a cast of the chunk count `a = b`. -/
theorem encodeDigits_cast {base a b : ℕ} (hab : a = b) (v : Fin (base ^ a)) :
    encodeDigits base a v.val = encodeDigits base b (v.cast (congrArg (base ^ ·) hab)).val := by
  subst hab; rfl

/-- Pack a radix-`base` digit vector `f : Fin chunks → Fin base` back into `Fin (base ^ chunks)`. -/
def packDigits (base : ℕ) : (chunks : ℕ) → (Fin chunks → Fin base) → ℕ
  | 0, _ => 0
  | c + 1, f => (f 0).val + base * packDigits base c (fun j => f j.succ)

/-- `packDigits base chunks f` is always strictly less than `base ^ chunks`. -/
theorem packDigits_lt {base : ℕ} (hb : 0 < base) :
    ∀ (chunks : ℕ) (f : Fin chunks → Fin base), packDigits base chunks f < base ^ chunks
  | 0, _ => by simp [packDigits]
  | c + 1, f => by
    have ih := packDigits_lt hb c (fun j => f j.succ)
    have h0 := (f 0).isLt
    unfold packDigits; rw [pow_succ']
    have hmul : base * packDigits base c (fun j => f j.succ) + base ≤ base * base ^ c := by
      have : packDigits base c (fun j => f j.succ) + 1 ≤ base ^ c := ih; nlinarith
    omega

/-- `digitAt` recovers `f j` from `packDigits base chunks f`. -/
theorem digitAt_packDigits {base : ℕ} (hb : 0 < base) :
    ∀ (chunks : ℕ) (f : Fin chunks → Fin base) (j : Fin chunks),
      digitAt base (packDigits base chunks f) j.val = (f j).val
  | 0, _, j => Fin.elim0 j
  | c + 1, f, j => by
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, digitAt, pow_zero, Nat.div_one, packDigits,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f 0).isLt]
    | succ k =>
      simp only [Fin.val_succ, digitAt, pow_succ', packDigits]
      rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt (f 0).isLt, Nat.zero_add]
      exact digitAt_packDigits hb c (fun i => f i.succ) k

/-- `packDigits` recovers `v < base ^ chunks` from its `digitAt` digits. -/
theorem packDigits_digitAt {base : ℕ} (hb : 0 < base) :
    ∀ (chunks v : ℕ), v < base ^ chunks →
      packDigits base chunks (fun j => ⟨digitAt base v j.val, digitAt_lt hb v j.val⟩) = v
  | 0, v, hv => by simp at hv; simp [packDigits, hv]
  | c + 1, v, hv => by
    have hdiv_lt : v / base < base ^ c := by
      rw [pow_succ'] at hv; exact Nat.div_lt_of_lt_mul hv
    have ih := packDigits_digitAt hb c (v / base) hdiv_lt
    unfold packDigits
    have hstep : (fun j : Fin c =>
        (⟨digitAt base v j.succ.val, digitAt_lt hb v j.succ.val⟩ : Fin base)) =
        (fun j : Fin c => ⟨digitAt base (v / base) j.val, digitAt_lt hb (v / base) j.val⟩) := by
      funext j; apply Fin.ext
      simp only [Fin.val_succ, digitAt, pow_succ', ← Nat.div_div_eq_div_mul]
    rw [hstep, ih]
    simp only [Fin.val_zero, digitAt, pow_zero, Nat.div_one]
    exact Nat.mod_add_div v base

/-- Explicit computable radix-`base` equivalence `Fin (base ^ chunks) ≃ (Fin chunks → Fin base)`. -/
def radixFinEquiv (base chunks : ℕ) (hb : 0 < base) :
    Fin (base ^ chunks) ≃ (Fin chunks → Fin base) where
  toFun v j := ⟨digitAt base v.val j.val, digitAt_lt hb v.val j.val⟩
  invFun f := ⟨packDigits base chunks f, packDigits_lt hb chunks f⟩
  left_inv v := Fin.ext (packDigits_digitAt hb chunks v.val v.isLt)
  right_inv f := by funext j; exact Fin.ext (digitAt_packDigits hb chunks f j)

/-- Chunked radix transcript encoding for an `r`-round public-coin protocol with message space
`Fin (mBase ^ mChunks)` and coin space `Fin (cBase ^ cChunks)`. -/
def encIPTranscript (r mBase mChunks cBase cChunks : ℕ)
    (ms : Fin r → Fin (mBase ^ mChunks)) (cs : Fin r → Fin (cBase ^ cChunks)) : List Bool :=
  (List.finRange r).flatMap fun i =>
    encodeDigits mBase mChunks (ms i).val ++ encodeDigits cBase cChunks (cs i).val

/-- Exact bit-length of `encIPTranscript`. -/
@[simp] theorem encIPTranscript_length (r mBase mChunks cBase cChunks : ℕ)
    (ms : Fin r → Fin (mBase ^ mChunks)) (cs : Fin r → Fin (cBase ^ cChunks)) :
    (encIPTranscript r mBase mChunks cBase cChunks ms cs).length =
      r * (mChunks * chunkBits mBase + cChunks * chunkBits cBase) := by
  unfold encIPTranscript; rw [List.length_flatMap]; simp [encodeDigits_length]

private theorem flatMap_finRange_const_getElem? {α : Type} (n L : ℕ) (g : Fin n → List α)
    (hlen : ∀ idx : Fin n, (g idx).length = L) (idx : Fin n) (off : ℕ) (hoff : off < L) :
    GetElem?.getElem? ((List.finRange n).flatMap g) (idx.val * L + off) =
      GetElem?.getElem? (g idx) off := by
  induction n with
  | zero => exact Fin.elim0 idx
  | succ m ih =>
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    cases idx using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, zero_mul, zero_add]
      rw [List.getElem?_append_left (by rw [hlen 0]; exact hoff)]
    | succ t' =>
      have hge : (g 0).length ≤ t'.succ.val * L + off := by
        rw [hlen 0, Fin.val_succ, Nat.add_mul, Nat.one_mul]; omega
      rw [List.getElem?_append_right hge, hlen 0,
        show t'.succ.val * L + off - L = t'.val * L + off by
          rw [Fin.val_succ, Nat.add_mul, Nat.one_mul]; omega]
      exact ih (fun z => g z.succ) (fun z => hlen z.succ) t'

/-- Slice extraction for prover messages in `encIPTranscript`. -/
theorem encIPTranscript_getElem?_msg (r mBase mChunks cBase cChunks : ℕ)
    (ms : Fin r → Fin (mBase ^ mChunks)) (cs : Fin r → Fin (cBase ^ cChunks))
    (i : Fin r) (j : Fin mChunks) (k : ℕ) (hk : k < chunkBits mBase) :
    let roundBits := mChunks * chunkBits mBase + cChunks * chunkBits cBase
    GetElem?.getElem? (encIPTranscript r mBase mChunks cBase cChunks ms cs)
        (i.val * roundBits + j.val * chunkBits mBase + k) =
      GetElem?.getElem? (encBitsBE (chunkBits mBase) (digitAt mBase (ms i).val j.val)) k := by
  intro roundBits
  have hmul : (j.val + 1) * chunkBits mBase ≤ mChunks * chunkBits mBase :=
    Nat.mul_le_mul_right _ j.isLt
  rw [Nat.add_mul, Nat.one_mul] at hmul
  rw [show i.val * roundBits + j.val * chunkBits mBase + k =
      i.val * roundBits + (j.val * chunkBits mBase + k) by omega]
  unfold encIPTranscript
  rw [flatMap_finRange_const_getElem? r roundBits _
    (fun _ => by simp [encodeDigits_length, roundBits]) i _ (by dsimp only [roundBits]; omega)]
  rw [List.getElem?_append_left (by rw [encodeDigits_length]; omega)]
  exact flatMap_finRange_const_getElem? mChunks (chunkBits mBase) _
    (fun _ => encBitsBE_length _ _) j k hk

/-- Slice extraction for verifier coins in `encIPTranscript`. -/
theorem encIPTranscript_getElem?_coin (r mBase mChunks cBase cChunks : ℕ)
    (ms : Fin r → Fin (mBase ^ mChunks)) (cs : Fin r → Fin (cBase ^ cChunks))
    (i : Fin r) (j : Fin cChunks) (k : ℕ) (hk : k < chunkBits cBase) :
    let roundBits := mChunks * chunkBits mBase + cChunks * chunkBits cBase
    GetElem?.getElem? (encIPTranscript r mBase mChunks cBase cChunks ms cs)
        (i.val * roundBits + mChunks * chunkBits mBase + j.val * chunkBits cBase + k) =
      GetElem?.getElem? (encBitsBE (chunkBits cBase) (digitAt cBase (cs i).val j.val)) k := by
  intro roundBits
  have hmul : (j.val + 1) * chunkBits cBase ≤ cChunks * chunkBits cBase :=
    Nat.mul_le_mul_right _ j.isLt
  rw [Nat.add_mul, Nat.one_mul] at hmul
  rw [show i.val * roundBits + mChunks * chunkBits mBase + j.val * chunkBits cBase + k =
      i.val * roundBits + (mChunks * chunkBits mBase + j.val * chunkBits cBase + k) by omega]
  unfold encIPTranscript
  rw [flatMap_finRange_const_getElem? r roundBits _
    (fun _ => by simp [encodeDigits_length, roundBits]) i _ (by dsimp only [roundBits]; omega)]
  rw [List.getElem?_append_right (by rw [encodeDigits_length]; omega), encodeDigits_length,
    show mChunks * chunkBits mBase + j.val * chunkBits cBase + k - mChunks * chunkBits mBase =
      j.val * chunkBits cBase + k by omega]
  exact flatMap_finRange_const_getElem? cChunks (chunkBits cBase) _
    (fun _ => encBitsBE_length _ _) j k hk

/-- Initial 4-register ABI assignment `(rN = n, rCopy = copyIdx, rCopies = numCopies,
rRoundOff = roundOff)` with all remaining user and scratch registers zeroed. -/
def initABIRegs (U : ℕ) (hU : 4 ≤ U) (n copyIdx numCopies roundOff : ℕ) : Fin (U + 12) → ℕ :=
  fun r =>
    if r = uL ⟨0, by omega⟩ then n
    else if r = uL ⟨1, by omega⟩ then copyIdx
    else if r = uL ⟨2, by omega⟩ then numCopies
    else if r = uL ⟨3, by omega⟩ then roundOff
    else 0

/-- Register `0` (`rN`) of `initABIRegs` equals `n`. -/
theorem initABIRegs_0 {U : ℕ} (hU : 4 ≤ U) (n c C off : ℕ) :
    initABIRegs U hU n c C off (uL ⟨0, by omega⟩) = n := by
  simp [initABIRegs]

/-- Register `1` (`rCopy`) of `initABIRegs` equals `c`. -/
theorem initABIRegs_1 {U : ℕ} (hU : 4 ≤ U) (n c C off : ℕ) :
    initABIRegs U hU n c C off (uL ⟨1, by omega⟩) = c := by
  have h10 : (uL (U := U) ⟨1, by omega⟩) ≠ uL ⟨0, by omega⟩ :=
    uL_injective.ne (Fin.ne_of_val_ne (by dsimp only; decide))
  simp [initABIRegs, h10]

/-- Register `2` (`rCopies`) of `initABIRegs` equals `C`. -/
theorem initABIRegs_2 {U : ℕ} (hU : 4 ≤ U) (n c C off : ℕ) :
    initABIRegs U hU n c C off (uL ⟨2, by omega⟩) = C := by
  have h20 : (uL (U := U) ⟨2, by omega⟩) ≠ uL ⟨0, by omega⟩ :=
    uL_injective.ne (Fin.ne_of_val_ne (by dsimp only; decide))
  have h21 : (uL (U := U) ⟨2, by omega⟩) ≠ uL ⟨1, by omega⟩ :=
    uL_injective.ne (Fin.ne_of_val_ne (by dsimp only; decide))
  simp [initABIRegs, h20, h21]

/-- Register `3` (`rRoundOff`) of `initABIRegs` equals `off`. -/
theorem initABIRegs_3 {U : ℕ} (hU : 4 ≤ U) (n c C off : ℕ) :
    initABIRegs U hU n c C off (uL ⟨3, by omega⟩) = off := by
  have h30 : (uL (U := U) ⟨3, by omega⟩) ≠ uL ⟨0, by omega⟩ :=
    uL_injective.ne (Fin.ne_of_val_ne (by dsimp only; decide))
  have h31 : (uL (U := U) ⟨3, by omega⟩) ≠ uL ⟨1, by omega⟩ :=
    uL_injective.ne (Fin.ne_of_val_ne (by dsimp only; decide))
  have h32 : (uL (U := U) ⟨3, by omega⟩) ≠ uL ⟨2, by omega⟩ :=
    uL_injective.ne (Fin.ne_of_val_ne (by dsimp only; decide))
  simp [initABIRegs, h30, h31, h32]

/-- Extract slice `(copyIdx, numCopies)` out of a `numCopies * chunks`-chunk radix-`base` value. -/
def extractCopyFin {base chunks : ℕ} (hb : 0 < base) (numCopies copyIdx : ℕ)
    (hc : copyIdx < numCopies) (v : Fin (base ^ (numCopies * chunks))) :
    Fin (base ^ chunks) :=
  (radixFinEquiv base chunks hb).symm fun j =>
    radixFinEquiv base (numCopies * chunks) hb v
      ⟨copyIdx * chunks + j.val, by
        have h1 : (copyIdx + 1) * chunks ≤ numCopies * chunks :=
          Nat.mul_le_mul_right chunks hc
        rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩

/-- Digit compatibility between `extractCopyFin` and the parent `numCopies * chunks` digit stream. -/
theorem digitAt_extractCopyFin {base chunks : ℕ} (hb : 0 < base) (numCopies copyIdx : ℕ)
    (hc : copyIdx < numCopies) (v : Fin (base ^ (numCopies * chunks))) (j : Fin chunks) :
    digitAt base (extractCopyFin hb numCopies copyIdx hc v).val j.val =
      digitAt base v.val (copyIdx * chunks + j.val) := by
  unfold extractCopyFin
  simpa [radixFinEquiv] using
    digitAt_packDigits hb chunks
      (fun j' : Fin chunks =>
        (⟨digitAt base v.val (copyIdx * chunks + j'.val), digitAt_lt hb _ _⟩ : Fin base)) j

/-- Nested slice extraction compatibility: extracting copy `j` of `k` inside copy `c` of `C`
equals extracting copy `c * k + j` of `C * k`. -/
theorem extractCopyFin_nested {base chunks : ℕ} (hb : 0 < base) (C c k j : ℕ)
    (hc : c < C) (hj : j < k) (v : Fin (base ^ (C * (k * chunks)))) :
    extractCopyFin hb k j hj (extractCopyFin hb C c hc v) =
      extractCopyFin hb (C * k) (c * k + j) (by
        have h1 : (c + 1) * k ≤ C * k := Nat.mul_le_mul_right k hc
        rw [Nat.add_mul, Nat.one_mul] at h1; omega)
        (v.cast (by rw [mul_assoc])) := by
  apply (radixFinEquiv base chunks hb).injective
  funext idx; apply Fin.ext
  simp only [radixFinEquiv, Equiv.coe_fn_mk, digitAt_extractCopyFin, Fin.val_cast]
  have h1 := digitAt_extractCopyFin hb C c hc v
    ⟨j * chunks + idx.val, by
      have hle : (j + 1) * chunks ≤ k * chunks := Nat.mul_le_mul_right chunks hj
      rw [Nat.add_mul, Nat.one_mul] at hle; omega⟩
  rw [h1]; apply congrArg (digitAt base v.val); ring

/-- Extracting the unique copy `(0, 1)` is the identity modulo `1 * chunks = chunks`. -/
theorem extractCopyFin_one {base chunks : ℕ} (hb : 0 < base)
    (v : Fin (base ^ (1 * chunks))) :
    extractCopyFin hb 1 0 (by decide) v = v.cast (by rw [one_mul]) := by
  apply (radixFinEquiv base chunks hb).injective
  funext idx; apply Fin.ext
  simp [radixFinEquiv, digitAt_extractCopyFin]

/-- Strictly `Type 0`, `Countable` clocked public-coin interactive proof verifier: carries 5
`ParamExpr` protocol schedules and a concrete `WProg (numRegs + 12)` verifier body obeying the
4-register ABI `(rN, rCopy, rCopies, rRoundOff)`, compiling via `compileWithPrefixScan` to a
single uniform physical `SHL65.OfflineSpaceTM`. -/
structure ClockedPublicCoinIPVerifier : Type where
  -- User register count (`≥ 4` for the ABI registers `rN, rCopy, rCopies, rRoundOff`).
  numRegs : ℕ
  -- Proof that the 4 ABI registers fit in `Fin numRegs`.
  numRegs_ge : 4 ≤ numRegs
  -- Round-count schedule `R(n)`.
  roundsExpr : ParamExpr
  -- Per-chunk message radix `mBase(n)`.
  msgBaseExpr : ParamExpr
  -- Message chunks per round `mChunks(n)`.
  msgChunksExpr : ParamExpr
  -- Per-chunk coin radix `cBase(n)`.
  coinBaseExpr : ParamExpr
  -- Coin chunks per round `cChunks(n)`.
  coinChunksExpr : ParamExpr
  -- Structured total verifier program obeying the 4-register ABI.
  body : WProg (numRegs + 12)

private def encClockedIPVerifier (V : ClockedPublicCoinIPVerifier) : ℕ :=
  Nat.pair V.numRegs
    (Nat.pair (encParamExpr V.roundsExpr)
      (Nat.pair (encParamExpr V.msgBaseExpr)
        (Nat.pair (encParamExpr V.msgChunksExpr)
          (Nat.pair (encParamExpr V.coinBaseExpr)
            (Nat.pair (encParamExpr V.coinChunksExpr) (encWProg V.body))))))

private theorem encClockedIPVerifier_injective : Function.Injective encClockedIPVerifier := by
  rintro ⟨U₁, hU₁, r₁, mb₁, mc₁, cb₁, cc₁, b₁⟩ ⟨U₂, hU₂, r₂, mb₂, mc₂, cb₂, cc₂, b₂⟩ h
  unfold encClockedIPVerifier at h
  have h1 := Nat.pair_eq_pair.mp h
  have h2 := Nat.pair_eq_pair.mp h1.2
  have h3 := Nat.pair_eq_pair.mp h2.2
  have h4 := Nat.pair_eq_pair.mp h3.2
  have h5 := Nat.pair_eq_pair.mp h4.2
  have h6 := Nat.pair_eq_pair.mp h5.2
  rcases h1.1 with rfl
  have hr := encParamExpr_injective h2.1
  have hmb := encParamExpr_injective h3.1
  have hmc := encParamExpr_injective h4.1
  have hcb := encParamExpr_injective h5.1
  have hcc := encParamExpr_injective h6.1
  have hb := encWProg_injective h6.2
  subst hr; subst hmb; subst hmc; subst hcb; subst hcc; subst hb; rfl

/-- `ClockedPublicCoinIPVerifier` is `Countable`. -/
instance instCountableClockedPublicCoinIPVerifier : Countable ClockedPublicCoinIPVerifier :=
  encClockedIPVerifier_injective.countable

/-- Round count `R(n)` of `V` on inputs of length `n`. -/
noncomputable def ClockedPublicCoinIPVerifier.rounds (V : ClockedPublicCoinIPVerifier) (n : ℕ) : ℕ :=
  V.roundsExpr.eval n

/-- Per-chunk message radix of `V` on inputs of length `n`. -/
noncomputable def ClockedPublicCoinIPVerifier.msgBase (V : ClockedPublicCoinIPVerifier) (n : ℕ) : ℕ :=
  V.msgBaseExpr.eval n

/-- Message chunks per round of `V` on inputs of length `n`. -/
noncomputable def ClockedPublicCoinIPVerifier.msgChunks (V : ClockedPublicCoinIPVerifier) (n : ℕ) : ℕ :=
  V.msgChunksExpr.eval n

/-- Prover message cardinality `mBase(n) ^ mChunks(n)` of `V`. -/
noncomputable def ClockedPublicCoinIPVerifier.msgCard (V : ClockedPublicCoinIPVerifier) (n : ℕ) : ℕ :=
  V.msgBase n ^ V.msgChunks n

/-- Per-chunk coin radix of `V` on inputs of length `n`. -/
noncomputable def ClockedPublicCoinIPVerifier.coinBase (V : ClockedPublicCoinIPVerifier) (n : ℕ) : ℕ :=
  V.coinBaseExpr.eval n

/-- Coin chunks per round of `V` on inputs of length `n`. -/
noncomputable def ClockedPublicCoinIPVerifier.coinChunks (V : ClockedPublicCoinIPVerifier) (n : ℕ) : ℕ :=
  V.coinChunksExpr.eval n

/-- Verifier coin cardinality `cBase(n) ^ cChunks(n)` of `V`. -/
noncomputable def ClockedPublicCoinIPVerifier.coinCard (V : ClockedPublicCoinIPVerifier) (n : ℕ) : ℕ :=
  V.coinBase n ^ V.coinChunks n

/-- Top-level `WProg` driver of `V`: sets `rCopies := 1` and invokes `V.body`. -/
def ClockedPublicCoinIPVerifier.driverProg (V : ClockedPublicCoinIPVerifier) :
    WProg (V.numRegs + 12) :=
  .inc (uL ⟨2, by have := V.numRegs_ge; omega⟩) ;; V.body

/-- Compiles `V` into a single uniform physical `ClockedOfflineSpaceTM` (`SHL65.OfflineSpaceTM`)
via `compileWithPrefixScan`. -/
noncomputable def ClockedPublicCoinIPVerifier.toOfflineTM (V : ClockedPublicCoinIPVerifier) :
    ClockedOfflineSpaceTM :=
  compileWithPrefixScan (uL ⟨0, by have := V.numRegs_ge; omega⟩) V.driverProg

/-- Transcript decision bit of `V` on input `x` and transcript `(ms, cs)`. -/
noncomputable def ClockedPublicCoinIPVerifier.decideAt (V : ClockedPublicCoinIPVerifier) (x : Word)
    (ms : Fin (V.rounds x.length) → Fin (V.msgCard x.length))
    (cs : Fin (V.rounds x.length) → Fin (V.coinCard x.length)) : Bool :=
  let w := encInputPrefix x ++
    encIPTranscript (V.rounds x.length) (V.msgBase x.length) (V.msgChunks x.length)
      (V.coinBase x.length) (V.coinChunks x.length) ms cs
  (V.body.eval w (2 * x.length + 3) (initABIRegs V.numRegs V.numRegs_ge x.length 0 1 0)).ok

/-- Resource and 4-register ABI soundness certificate for `V : ClockedPublicCoinIPVerifier` within
physical `SHL65.OfflineSpaceTM` time `T(|x|)` and work space `S(|x|)`. -/
def ClockedPublicCoinIPVerifier.RunsWithin (V : ClockedPublicCoinIPVerifier)
    (T S : ℕ → ℕ) : Prop :=
  V.body.WF = true ∧
  (∀ n, 1 ≤ V.msgBase n ∧ 1 ≤ V.coinBase n) ∧
  (∃ S₀ : ℕ → ℕ, (∀ n, 2 ≤ S₀ n ∧ S₀ n ≤ S n) ∧
    (∀ n, V.roundsExpr.peakBound n ≤ 2 ^ (S₀ n - 1) ∧ V.roundsExpr.stepBound n ≤ T n + 1) ∧
    (∀ (x : Word) (hMB : 0 < V.msgBase x.length) (hCB : 0 < V.coinBase x.length)
        (C c R_tot off : ℕ) (_hC : 1 ≤ C) (hc : c < C) (hoff : off + V.rounds x.length ≤ R_tot)
        (MS : Fin R_tot → Fin (V.msgBase x.length ^ (C * V.msgChunks x.length)))
        (CS : Fin R_tot → Fin (V.coinBase x.length ^ (C * V.coinChunks x.length))),
      let w := encInputPrefix x ++
        encIPTranscript R_tot (V.msgBase x.length) (C * V.msgChunks x.length)
          (V.coinBase x.length) (C * V.coinChunks x.length) MS CS
      let ms : Fin (V.rounds x.length) → Fin (V.msgCard x.length) :=
        fun i => extractCopyFin hMB C c hc (MS ⟨off + i.val, by omega⟩)
      let cs : Fin (V.rounds x.length) → Fin (V.coinCard x.length) :=
        fun i => extractCopyFin hCB C c hc (CS ⟨off + i.val, by omega⟩)
      let res := V.body.eval w (2 * x.length + 3)
        (initABIRegs V.numRegs V.numRegs_ge x.length c C off)
      res.ok = V.decideAt x ms cs ∧
      (res.ok = true → res.inPos = 2 * x.length + 3) ∧
      res.peak ≤ 2 ^ (S₀ x.length - 1) * (C * (R_tot + 1) + 1) + w.length + 2 ∧
      res.steps ≤ (T x.length + 1) * (C * (R_tot + 1) + w.length + 2) ^ 2) ∧
    (∀ (x : Word)
        (ms : Fin (V.rounds x.length) → Fin (V.msgCard x.length))
        (cs : Fin (V.rounds x.length) → Fin (V.coinCard x.length)),
      let w := encInputPrefix x ++
        encIPTranscript (V.rounds x.length) (V.msgBase x.length) (V.msgChunks x.length)
          (V.coinBase x.length) (V.coinChunks x.length) ms cs
      let res := V.body.eval w (2 * x.length + 3)
        (initABIRegs V.numRegs V.numRegs_ge x.length 0 1 0)
      max x.length res.peak < 2 ^ (S₀ x.length - 1) ∧
      (5 * x.length + 6 + res.steps) * (2 * (S₀ x.length - 1) + 5) + 2 ≤ T x.length))

/-- **Physical `SHL65.OfflineSpaceTM` Execution Guarantee (`toOfflineTM_spec`):**
Whenever `V.RunsWithin T S`, the compiled uniform physical `SHL65.OfflineSpaceTM` `V.toOfflineTM`
halts within `T |x|` steps in `accept`/`reject` matching `V.decideAt x ms cs` and strictly obeys
`SHL65.UsesAtMostSpace ... (S |x|)` on every transcript `(ms, cs)`. -/
theorem ClockedPublicCoinIPVerifier.toOfflineTM_spec (V : ClockedPublicCoinIPVerifier)
    {T S : ℕ → ℕ} (hRuns : V.RunsWithin T S) (x : Word)
    (ms : Fin (V.rounds x.length) → Fin (V.msgCard x.length))
    (cs : Fin (V.rounds x.length) → Fin (V.coinCard x.length)) :
    let w := encInputPrefix x ++
      encIPTranscript (V.rounds x.length) (V.msgBase x.length) (V.msgChunks x.length)
        (V.coinBase x.length) (V.coinChunks x.length) ms cs
    let M := V.toOfflineTM
    (PNP.SHL65OfflineSpaceTMCore.runCfg M.tm w (T x.length)).state =
      (if V.decideAt x ms cs then M.tm.accept else M.tm.reject) ∧
    PNP.SHL65OfflineSpaceTMCore.UsesAtMostSpace M.tm w (S x.length) := by
  intro w M
  obtain ⟨hWF, _, S₀, hS₀, _, _, hDirect⟩ := hRuns
  obtain ⟨hS₀2, hS₀le⟩ := hS₀ x.length
  obtain ⟨hpk, hT⟩ := hDirect x ms cs
  have hWFd : V.driverProg.WF = true := by
    simp [ClockedPublicCoinIPVerifier.driverProg, WProg.WF, hWF]
  have hne20 : uL (U := V.numRegs) ⟨2, by have := V.numRegs_ge; omega⟩ ≠
      uL ⟨0, by have := V.numRegs_ge; omega⟩ := fun h => by
    have := congrArg Fin.val (uL_injective h); simp at this
  have hne21 : uL (U := V.numRegs) ⟨2, by have := V.numRegs_ge; omega⟩ ≠
      uL ⟨1, by have := V.numRegs_ge; omega⟩ := fun h => by
    have := congrArg Fin.val (uL_injective h); simp at this
  have hr0 : Function.update (Function.update (fun _ : Fin (V.numRegs + 12) => 0)
      (uL ⟨0, by have := V.numRegs_ge; omega⟩) x.length)
      (uL ⟨2, by have := V.numRegs_ge; omega⟩)
      (Function.update (fun _ : Fin (V.numRegs + 12) => 0)
        (uL ⟨0, by have := V.numRegs_ge; omega⟩) x.length
        (uL ⟨2, by have := V.numRegs_ge; omega⟩) + 1) =
      initABIRegs V.numRegs V.numRegs_ge x.length 0 1 0 := by
    funext r; unfold initABIRegs
    by_cases h2 : r = uL ⟨2, by have := V.numRegs_ge; omega⟩
    · subst h2; simp [Function.update, hne20, hne21]
    · by_cases h0 : r = uL ⟨0, by have := V.numRegs_ge; omega⟩
      · subst h0; simp [Function.update, h2]
      · by_cases h1 : r = uL ⟨1, by have := V.numRegs_ge; omega⟩
        · subst h1; simp [Function.update, h2, h0]
        · by_cases h3 : r = uL ⟨3, by have := V.numRegs_ge; omega⟩
          · subst h3; simp [Function.update, h2, h0, h1]
          · simp [Function.update, h2, h0, h1, h3]
  have hEvalD : V.driverProg.eval w (2 * x.length + 3)
      (Function.update (fun _ => 0) (uL ⟨0, by have := V.numRegs_ge; omega⟩) x.length) =
      let res := V.body.eval w (2 * x.length + 3)
        (initABIRegs V.numRegs V.numRegs_ge x.length 0 1 0)
      { ok := res.ok, inPos := res.inPos, regs := res.regs,
        steps := 1 + res.steps, peak := max (max x.length 1) res.peak } := by
    unfold ClockedPublicCoinIPVerifier.driverProg
    simp only [WProg.eval, ↓reduceIte, hr0]
    have hm1 : maxRegVal (Function.update (fun _ : Fin (V.numRegs + 12) => 0)
        (uL ⟨0, by have := V.numRegs_ge; omega⟩) x.length) ≤ x.length := by
      rw [maxRegVal_le_iff]; intro r
      by_cases h : r = uL ⟨0, by have := V.numRegs_ge; omega⟩ <;> simp [Function.update, h]
    have hm2 : maxRegVal (initABIRegs V.numRegs V.numRegs_ge x.length 0 1 0) = max x.length 1 := by
      apply le_antisymm
      · rw [maxRegVal_le_iff]; intro r; unfold initABIRegs; split_ifs <;> omega
      · apply max_le
        · simpa [initABIRegs] using regs_le_maxRegVal
            (initABIRegs V.numRegs V.numRegs_ge x.length 0 1 0)
            (uL ⟨0, by have := V.numRegs_ge; omega⟩)
        · simpa [initABIRegs, hne20, hne21] using regs_le_maxRegVal
            (initABIRegs V.numRegs V.numRegs_ge x.length 0 1 0)
            (uL ⟨2, by have := V.numRegs_ge; omega⟩)
    have hmaxEq : max (maxRegVal (Function.update (fun _ : Fin (V.numRegs + 12) => 0)
          (uL ⟨0, by have := V.numRegs_ge; omega⟩) x.length))
        (maxRegVal (initABIRegs V.numRegs V.numRegs_ge x.length 0 1 0)) = max x.length 1 := by
      rw [hm2]; omega
    simp only [hmaxEq]
  have h2le : 2 ≤ 2 ^ (S₀ x.length - 1) := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (S₀ x.length - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpk' : max x.length (V.driverProg.eval w (2 * x.length + 3)
      (Function.update (fun _ => 0) (uL ⟨0, by have := V.numRegs_ge; omega⟩) x.length)).peak <
      2 ^ (S₀ x.length - 1) := by
    rw [hEvalD]; dsimp only [w]; omega
  have hspec := compileWithPrefixScan_spec (uL ⟨0, by have := V.numRegs_ge; omega⟩)
    V.driverProg hWFd x
    (encIPTranscript (V.rounds x.length) (V.msgBase x.length) (V.msgChunks x.length)
      (V.coinBase x.length) (V.coinChunks x.length) ms cs)
    (S₀ x.length - 1) (T x.length) hpk' (by
      rw [hEvalD]; dsimp only [w]
      have : 5 * x.length + 5 + (1 + (V.body.eval (encInputPrefix x ++
          encIPTranscript (V.rounds x.length) (V.msgBase x.length) (V.msgChunks x.length)
            (V.coinBase x.length) (V.coinChunks x.length) ms cs) (2 * x.length + 3)
          (initABIRegs V.numRegs V.numRegs_ge x.length 0 1 0)).steps) =
        5 * x.length + 6 + (V.body.eval (encInputPrefix x ++
          encIPTranscript (V.rounds x.length) (V.msgBase x.length) (V.msgChunks x.length)
            (V.coinBase x.length) (V.coinChunks x.length) ms cs) (2 * x.length + 3)
          (initABIRegs V.numRegs V.numRegs_ge x.length 0 1 0)).steps := by omega
      rw [this]; exact hT)
  dsimp only at hspec
  dsimp only [w, M, ClockedPublicCoinIPVerifier.toOfflineTM] at hEvalD ⊢
  rw [hEvalD] at hspec
  refine ⟨hspec.1, fun t => lt_of_lt_of_le (hspec.2 t) (by omega)⟩

/-- View a clocked verifier `V` on input `x` as an `FL93PublicCoinInteractiveCore.PublicCoinVerifier`. -/
noncomputable def ClockedPublicCoinIPVerifier.toPublicCoinVerifier (V : ClockedPublicCoinIPVerifier)
    {T S : ℕ → ℕ} (hRuns : V.RunsWithin T S) (x : Word) : PublicCoinVerifier where
  rounds := V.rounds x.length
  msgCard := V.msgCard x.length
  coinCard := V.coinCard x.length
  msgCard_pos := Nat.pow_pos (hRuns.2.1 x.length).1
  coinCard_pos := Nat.pow_pos (hRuns.2.1 x.length).2
  timeBound := T x.length
  spaceBound := S x.length
  decideTranscript := V.decideAt x

/-- **Repaired Clocked Public-Coin Interactive Proof Class (`InClockedPublicCoinIP`):**
A language `L : Word → Bool` belongs to `InClockedPublicCoinIP T S R bM bC c s L` iff a single
uniform `Type 0`, `Countable` `ClockedPublicCoinIPVerifier V` executes within physical
`SHL65.OfflineSpaceTM` time `T(|x|)` and work space `S(|x|)`, respects round/message/coin bounds
`(R, bM, bC)`, and achieves completeness `≥ c` on `L x = true` and soundness `≤ s` on
`L x = false`. -/
def InClockedPublicCoinIP (T S R bM bC : ℕ → ℕ) (c s : ℚ) (L : Word → Bool) : Prop :=
  ∃ (V : ClockedPublicCoinIPVerifier) (hRuns : V.RunsWithin T S),
    (∀ n, V.rounds n ≤ R n ∧
      V.msgChunks n * chunkBits (V.msgBase n) ≤ bM n ∧
      V.coinChunks n * chunkBits (V.coinBase n) ≤ bC n) ∧
    (∀ x : Word,
      if L x then c ≤ optProverProb (V.toPublicCoinVerifier hRuns x)
      else optProverProb (V.toPublicCoinVerifier hRuns x) ≤ s)

/-- Clocked public-coin `IP` with perfect completeness (`1`) and soundness `1 / 3`. -/
def InClockedPublicCoinIP_Perfect (T S R bM bC : ℕ → ℕ) (L : Word → Bool) : Prop :=
  InClockedPublicCoinIP T S R bM bC 1 (1 / 3) L

/-- Clocked public-coin `IP` with standard two-sided bounds `(2 / 3, 1 / 3)`. -/
def InClockedPublicCoinIP_Standard (T S R bM bC : ℕ → ℕ) (L : Word → Bool) : Prop :=
  InClockedPublicCoinIP T S R bM bC (2 / 3) (1 / 3) L

/-- Monotonicity of `InClockedPublicCoinIP` in `(T, S, R, bM, bC)` and thresholds `(c, s)`. -/
theorem inClockedPublicCoinIP_mono {T T' S S' R R' bM bM' bC bC' : ℕ → ℕ}
    {c c' s s' : ℚ} {L : Word → Bool}
    (h : InClockedPublicCoinIP T S R bM bC c s L)
    (hT : ∀ n, T n ≤ T' n) (hS : ∀ n, S n ≤ S' n)
    (hR : ∀ n, R n ≤ R' n) (hbM : ∀ n, bM n ≤ bM' n) (hbC : ∀ n, bC n ≤ bC' n)
    (hc : c' ≤ c) (hs : s ≤ s') :
    InClockedPublicCoinIP T' S' R' bM' bC' c' s' L := by
  obtain ⟨V, hRuns, hBnd, hDec⟩ := h
  have hRuns' : V.RunsWithin T' S' := by
    obtain ⟨hWF, hB, S₀, hS₀, hRE, hGen, hDir⟩ := hRuns
    refine ⟨hWF, hB, S₀, fun n => ⟨(hS₀ n).1, le_trans (hS₀ n).2 (hS n)⟩,
      fun n => ⟨(hRE n).1, le_trans (hRE n).2 (Nat.add_le_add_right (hT n) 1)⟩,
      fun x hMB hCB C c_ R_tot off hC hc' hoff MS CS => ?_,
      fun x ms cs => ⟨(hDir x ms cs).1, le_trans (hDir x ms cs).2 (hT x.length)⟩⟩
    obtain ⟨h1, h2, h3, h4⟩ := hGen x hMB hCB C c_ R_tot off hC hc' hoff MS CS
    refine ⟨h1, h2, h3, le_trans h4 ?_⟩
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (hT x.length) 1)
  refine ⟨V, hRuns', fun n => ⟨le_trans (hBnd n).1 (hR n), le_trans (hBnd n).2.1 (hbM n),
    le_trans (hBnd n).2.2 (hbC n)⟩, fun x => ?_⟩
  have hx := hDec x
  have hEq : optProverProb (V.toPublicCoinVerifier hRuns' x) =
      optProverProb (V.toPublicCoinVerifier hRuns x) := rfl
  rw [hEq]
  cases hLx : L x <;> simp only [hLx, Bool.false_eq_true, ↓reduceIte] at hx ⊢
  · exact le_trans hx hs
  · exact le_trans hc hx

/-- **Countable Anti-Collapse for `InClockedPublicCoinIP` (`clocked_fl93_ip_anti_collapse`):**
For ANY resource bounds `(T, S, R, bM, bC)` and ANY strict soundness gap `s < c`, there exists a
language `L : Word → Bool` outside `InClockedPublicCoinIP T S R bM bC c s` (refuting the
unclocked `∀ L` collapse of `FL93PublicCoinInteractiveCore.InPublicCoinIP`). -/
theorem clocked_fl93_ip_anti_collapse (T S R bM bC : ℕ → ℕ) (c s : ℚ) (hcs : s < c) :
    ∃ L : Word → Bool, ¬ InClockedPublicCoinIP T S R bM bC c s L := by
  classical
  let evalCode : ClockedPublicCoinIPVerifier → Word → Bool := fun V x =>
    if hMB : 0 < V.msgBase x.length then
      if _hCB : 0 < V.coinBase x.length then
        decide (c ≤ bellmanVal (V.msgCard x.length) (V.coinCard x.length)
          (Nat.pow_pos hMB) (V.rounds x.length) (V.decideAt x))
      else false
    else false
  obtain ⟨L, hL⟩ := exists_lang_not_in_countable_family evalCode
  refine ⟨L, ?_⟩
  rintro ⟨V, hRuns, _, hDec⟩
  apply hL V; intro x
  have hx := hDec x
  have hMB : 0 < V.msgBase x.length := (hRuns.2.1 x.length).1
  have hCB : 0 < V.coinBase x.length := (hRuns.2.1 x.length).2
  dsimp only [evalCode]
  simp only [hMB, hCB, ↓reduceDIte]
  change decide (c ≤ optProverProb (V.toPublicCoinVerifier hRuns x)) = L x
  cases hLx : L x <;> simp only [hLx, Bool.false_eq_true, ↓reduceIte] at hx ⊢
  · exact decide_eq_false (by linarith)
  · exact decide_eq_true hx

/-- **Constructive Inhabitation (`clocked_fl93_ip_inhabited`):**
The constant-`false` language is genuinely decided by a `0`-round `ClockedPublicCoinIPVerifier`
in `O(n log n)` time and `O(log n)` space with perfect completeness and `0` soundness error. -/
theorem clocked_fl93_ip_inhabited :
    InClockedPublicCoinIP_Perfect
      (fun n => (5 * n + 10) * (2 * logLen n + 8) + 2)
      (fun n => logLen n + 2)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => false) := by
  let V : ClockedPublicCoinIPVerifier :=
    { numRegs := 4, numRegs_ge := le_rfl,
      roundsExpr := .const 0, msgBaseExpr := .const 1, msgChunksExpr := .const 0,
      coinBaseExpr := .const 1, coinChunksExpr := .const 0, body := .fail }
  have hRuns : V.RunsWithin (fun n => (5 * n + 10) * (2 * logLen n + 8) + 2)
      (fun n => logLen n + 2) := by
    refine ⟨rfl, fun _ => ⟨le_rfl, le_rfl⟩, fun n => logLen n + 2,
      fun n => ⟨by dsimp only; have := logLen_ge_two n; omega, le_rfl⟩,
      fun n => ⟨by
        have h1 : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog Nat.one_lt_two _
        have h2 : 2 ^ Nat.clog 2 (n + 2) ≤ 2 ^ (logLen n + 1) :=
          Nat.pow_le_pow_right (by decide) (by unfold logLen; omega)
        have hEq : (logLen n + 2) - 1 = logLen n + 1 := by omega
        dsimp only [V, ParamExpr.peakBound]
        rw [hEq]; omega,
        by dsimp only [V, ParamExpr.stepBound]; omega⟩, ?_, ?_⟩
    · intro x _ _ C c R_tot off hC _ _ MS CS
      dsimp only [V, ClockedPublicCoinIPVerifier.decideAt, WProg.eval]
      have hmax : maxRegVal (initABIRegs 4 le_rfl x.length c C off) ≤ max x.length (max C off) := by
        rw [maxRegVal_le_iff]; intro r; unfold initABIRegs; split_ifs <;> omega
      have hxlt : x.length < 2 ^ (logLen x.length + 1) := by
        have h1 : x.length + 2 ≤ 2 ^ Nat.clog 2 (x.length + 2) :=
          Nat.le_pow_clog Nat.one_lt_two _
        have h2 : 2 ^ Nat.clog 2 (x.length + 2) ≤ 2 ^ (logLen x.length + 1) :=
          Nat.pow_le_pow_right (by decide) (by unfold logLen; omega)
        omega
      have h1le : 1 ≤ 2 ^ (logLen x.length + 1) := Nat.one_le_pow _ _ (by decide)
      refine ⟨rfl, fun h => Bool.noConfusion h, ?_, Nat.zero_le _⟩
      have hEq : logLen x.length + 2 - 1 = logLen x.length + 1 := by omega
      rw [hEq]
      have hC1 : C ≤ C * (R_tot + 1) + 1 := by nlinarith
      have hOff1 : off ≤ C * (R_tot + 1) + 1 := by
        have : off ≤ R_tot := by omega
        nlinarith
      have hm1 : 1 * (C * (R_tot + 1) + 1) ≤ 2 ^ (logLen x.length + 1) * (C * (R_tot + 1) + 1) :=
        Nat.mul_le_mul_right _ h1le
      have hm2 : 2 ^ (logLen x.length + 1) ≤ 2 ^ (logLen x.length + 1) * (C * (R_tot + 1) + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    · intro x ms cs
      dsimp only [V, WProg.eval]
      have hmax : maxRegVal (initABIRegs 4 le_rfl x.length 0 1 0) ≤ max x.length 1 := by
        rw [maxRegVal_le_iff]; intro r; unfold initABIRegs; split_ifs <;> omega
      have hEq : logLen x.length + 2 - 1 = logLen x.length + 1 := by omega
      rw [hEq]
      have hxlt : max x.length 1 < 2 ^ (logLen x.length + 1) := by
        have h1 : x.length + 2 ≤ 2 ^ Nat.clog 2 (x.length + 2) :=
          Nat.le_pow_clog Nat.one_lt_two _
        have h2 : 2 ^ Nat.clog 2 (x.length + 2) ≤ 2 ^ (logLen x.length + 1) :=
          Nat.pow_le_pow_right (by decide) (by unfold logLen; omega)
        omega
      refine ⟨by omega, ?_⟩
      have : (5 * x.length + 6 + 0) * (2 * (logLen x.length + 1) + 5) + 2 ≤
          (5 * x.length + 10) * (2 * logLen x.length + 8) + 2 := by nlinarith
      exact this
  refine ⟨V, hRuns, fun _ => ⟨le_rfl,
    by simp [V, ClockedPublicCoinIPVerifier.msgChunks, ParamExpr.eval],
    by simp [V, ClockedPublicCoinIPVerifier.coinChunks, ParamExpr.eval]⟩, fun x => ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold optProverProb ClockedPublicCoinIPVerifier.toPublicCoinVerifier
  dsimp only
  have hdec : V.decideAt x = fun _ _ => false := funext fun _ => funext fun _ => rfl
  rw [hdec, bellmanVal_const_false]; norm_num

end CoreModel

/-! ## Section 2: Bellman Invariance, Upper Bound, and Soundness Amplification -/

section BellmanAndAmplification

/-- Exact invariance of `bellmanCount` under arbitrary bijections on message and coin alphabets. -/
theorem bellmanCount_equiv {M₁ M₂ C₁ C₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (eM : Fin M₁ ≃ Fin M₂) (eC : Fin C₁ ≃ Fin C₂) :
    ∀ (r : ℕ) (f : (Fin r → Fin M₂) → (Fin r → Fin C₂) → Bool),
      bellmanCount M₁ C₁ hM₁ r (fun ms cs => f (fun i => eM (ms i)) (fun i => eC (cs i))) =
        bellmanCount M₂ C₂ hM₂ r f
  | 0, f => by
    unfold bellmanCount; dsimp only
    have h1 : (fun i : Fin 0 => eM (Fin.elim0 i)) = Fin.elim0 := funext fun i => Fin.elim0 i
    have h2 : (fun i : Fin 0 => eC (Fin.elim0 i)) = Fin.elim0 := funext fun i => Fin.elim0 i
    simp only [h1, h2]
  | r + 1, f => by
    unfold bellmanCount
    have hinner : ∀ m₁ : Fin M₁,
        (∑ c₁ : Fin C₁, bellmanCount M₁ C₁ hM₁ r (fun ms cs =>
          f (fun i => eM (Fin.cons (α := fun _ => Fin M₁) m₁ ms i))
            (fun i => eC (Fin.cons (α := fun _ => Fin C₁) c₁ cs i)))) =
        (∑ c₂ : Fin C₂, bellmanCount M₂ C₂ hM₂ r (fun ms cs =>
          f (Fin.cons (eM m₁) ms) (Fin.cons c₂ cs))) := by
      intro m₁
      rw [← Equiv.sum_comp eC (fun c₂ : Fin C₂ =>
        bellmanCount M₂ C₂ hM₂ r (fun ms cs => f (Fin.cons (eM m₁) ms) (Fin.cons c₂ cs)))]
      apply Finset.sum_congr rfl
      intro c₁ _
      have ih := bellmanCount_equiv hM₁ hM₂ eM eC r
        (fun ms cs => f (Fin.cons (eM m₁) ms) (Fin.cons (eC c₁) cs))
      rw [← ih]; congr 1
      funext ms cs; congr 1
      · funext i; cases i using Fin.cases <;> rfl
      · funext i; cases i using Fin.cases <;> rfl
    simp_rw [hinner]
    apply le_antisymm
    · apply Finset.sup'_le; intro m₁ _
      exact Finset.le_sup' (f := fun m₂ : Fin M₂ =>
        ∑ c₂ : Fin C₂, bellmanCount M₂ C₂ hM₂ r (fun ms cs => f (Fin.cons m₂ ms) (Fin.cons c₂ cs)))
        (Finset.mem_univ (eM m₁))
    · apply Finset.sup'_le; intro m₂ _
      have := Finset.le_sup' (f := fun m₁ : Fin M₁ =>
        ∑ c₂ : Fin C₂, bellmanCount M₂ C₂ hM₂ r (fun ms cs =>
          f (Fin.cons (eM m₁) ms) (Fin.cons c₂ cs))) (Finset.mem_univ (eM.symm m₂))
      simpa using this

/-- Exact invariance of `bellmanVal` under arbitrary bijections on message and coin alphabets. -/
theorem bellmanVal_equiv {M₁ M₂ C₁ C₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (eM : Fin M₁ ≃ Fin M₂) (eC : Fin C₁ ≃ Fin C₂) (r : ℕ)
    (f : (Fin r → Fin M₂) → (Fin r → Fin C₂) → Bool) :
    bellmanVal M₁ C₁ hM₁ r (fun ms cs => f (fun i => eM (ms i)) (fun i => eC (cs i))) =
      bellmanVal M₂ C₂ hM₂ r f := by
  have hCeq : C₁ = C₂ := by
    have := Fintype.card_congr eC; simpa using this
  unfold bellmanVal
  rw [bellmanCount_equiv hM₁ hM₂ eM eC r f, hCeq]

/-- **Clocked Deterministic Bellman Upper Bound (`clocked_fl93_ip_upper_bound`):**
Every language in `InClockedPublicCoinIP T S R bM bC c s` with `s < c ≤ 1` is decided
deterministically by `bellmanDecide`, with Bellman evaluation tree size at most
`2 ^ (R |x| * (bM |x| + bC |x|))`. -/
theorem clocked_fl93_ip_upper_bound {T S R bM bC : ℕ → ℕ} {c s : ℚ} {L : Word → Bool}
    (h : InClockedPublicCoinIP T S R bM bC c s L) (hsc : s < c) (hc1 : c ≤ 1) :
    ∃ (V : ClockedPublicCoinIPVerifier) (hRuns : V.RunsWithin T S),
      (∀ x : Word, bellmanDecide (V.toPublicCoinVerifier hRuns x) c = L x) ∧
      (∀ x : Word,
        bellmanEvalNodes (V.toPublicCoinVerifier hRuns x).msgCard
          (V.toPublicCoinVerifier hRuns x).coinCard (V.toPublicCoinVerifier hRuns x).rounds ≤
          2 ^ (R x.length * (bM x.length + bC x.length))) := by
  obtain ⟨V, hRuns, hBnd, hDec⟩ := h
  refine ⟨V, hRuns, fun x => ?_, fun x => ?_⟩
  · have hsep := PNP.FL93IPToAlternatingSimCore.ceil_threshold_separates hsc hc1
      ((V.toPublicCoinVerifier hRuns x).coinCard ^ (V.toPublicCoinVerifier hRuns x).rounds)
      (Nat.pow_pos (V.toPublicCoinVerifier hRuns x).coinCard_pos)
    have hx := hDec x
    unfold bellmanDecide
    cases hLx : L x <;> simp only [hLx, Bool.false_eq_true, ↓reduceIte] at hx ⊢
    · rw [decide_eq_false_iff_not]; intro hle
      exact hsep.2.2 _ (by simpa [optProverProb, bellmanVal, Nat.cast_pow] using hx) hle
    · rw [decide_eq_true_iff]
      exact hsep.2.1 _ (by simpa [optProverProb, bellmanVal, Nat.cast_pow] using hx)
  · unfold bellmanEvalNodes ClockedPublicCoinIPVerifier.toPublicCoinVerifier
    dsimp only
    obtain ⟨hR, hM, hC⟩ := hBnd x.length
    have hcard_le : ∀ base chunks b : ℕ, 1 ≤ base → chunks * chunkBits base ≤ b →
        base ^ chunks ≤ 2 ^ b := by
      intro base chunks b _ hle
      have hb : base ≤ 2 ^ chunkBits base := by
        calc base ≤ 2 ^ Nat.clog 2 base := Nat.le_pow_clog Nat.one_lt_two base
          _ ≤ 2 ^ chunkBits base := Nat.pow_le_pow_right (by decide) (le_max_right _ _)
      calc base ^ chunks ≤ (2 ^ chunkBits base) ^ chunks := Nat.pow_le_pow_left hb chunks
        _ = 2 ^ (chunkBits base * chunks) := (pow_mul _ _ _).symm
        _ = 2 ^ (chunks * chunkBits base) := by rw [Nat.mul_comm]
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hle
    have hMl := hcard_le (V.msgBase x.length) (V.msgChunks x.length) (bM x.length)
      (hRuns.2.1 x.length).1 hM
    have hCl := hcard_le (V.coinBase x.length) (V.coinChunks x.length) (bC x.length)
      (hRuns.2.1 x.length).2 hC
    calc (V.msgCard x.length * V.coinCard x.length) ^ V.rounds x.length
        ≤ (2 ^ bM x.length * 2 ^ bC x.length) ^ V.rounds x.length :=
          Nat.pow_le_pow_left (Nat.mul_le_mul hMl hCl) _
      _ = 2 ^ ((bM x.length + bC x.length) * V.rounds x.length) := by
          rw [← pow_add, ← pow_mul]
      _ ≤ 2 ^ (R x.length * (bM x.length + bC x.length)) := by
          rw [Nat.mul_comm]; exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hR)

/-- Remap all register indices in a `WProg R₁` along a map `f : Fin R₁ → Fin R₂`. -/
def _root_.PNP.ClockedFL93InteractiveAndATISPRepair.WProg.mapReg {R₁ R₂ : ℕ}
    (f : Fin R₁ → Fin R₂) : WProg R₁ → WProg R₂
  | .skip => .skip
  | .fail => .fail
  | .seq p q => .seq (p.mapReg f) (q.mapReg f)
  | .moveIn d => .moveIn d
  | .ifIn a b c d => .ifIn (a.mapReg f) (b.mapReg f) (c.mapReg f) (d.mapReg f)
  | .ifDec r a b => .ifDec (f r) (a.mapReg f) (b.mapReg f)
  | .setZero r => .setZero (f r)
  | .inc r => .inc (f r)
  | .loopDec r body => .loopDec (f r) (body.mapReg f)

/-- Register-write preservation under an injective register embedding `WProg.mapReg f`. -/
theorem WProg.mapReg_writes {R₁ R₂ : ℕ} {f : Fin R₁ → Fin R₂} (hf : Function.Injective f) :
    ∀ (p : WProg R₁) (r : Fin R₁), (p.mapReg f).writes (f r) = p.writes r
  | .skip, _ | .fail, _ | .moveIn _, _ => rfl
  | .seq p q, r => by
    simp [WProg.mapReg, WProg.writes, mapReg_writes hf p r, mapReg_writes hf q r]
  | .ifIn a b c d, r => by
    simp [WProg.mapReg, WProg.writes, mapReg_writes hf a r, mapReg_writes hf b r,
      mapReg_writes hf c r, mapReg_writes hf d r]
  | .ifDec r' a b, r => by
    have hbeq : (f r' == f r) = (r' == r) := by
      by_cases h : r' = r
      · subst h; simp
      · rw [beq_false_of_ne h, beq_false_of_ne (hf.ne h)]
    simp [WProg.mapReg, WProg.writes, hbeq, mapReg_writes hf a r, mapReg_writes hf b r]
  | .setZero r', r | .inc r', r => by
    by_cases h : r' = r
    · subst h; simp [WProg.mapReg, WProg.writes]
    · simp [WProg.mapReg, WProg.writes, beq_false_of_ne h, beq_false_of_ne (hf.ne h)]
  | .loopDec r' body, r => by
    have hbeq : (f r' == f r) = (r' == r) := by
      by_cases h : r' = r
      · subst h; simp
      · rw [beq_false_of_ne h, beq_false_of_ne (hf.ne h)]
    simp [WProg.mapReg, WProg.writes, hbeq, mapReg_writes hf body r]

/-- Well-formedness preservation under an injective register embedding `WProg.mapReg f`. -/
theorem WProg.mapReg_wf {R₁ R₂ : ℕ} {f : Fin R₁ → Fin R₂} (hf : Function.Injective f) :
    ∀ (p : WProg R₁), (p.mapReg f).WF = p.WF
  | .skip | .fail | .moveIn _ | .setZero _ | .inc _ => rfl
  | .seq p q => by simp [WProg.mapReg, WProg.WF, mapReg_wf hf p, mapReg_wf hf q]
  | .ifIn a b c d => by
    simp [WProg.mapReg, WProg.WF, mapReg_wf hf a, mapReg_wf hf b, mapReg_wf hf c, mapReg_wf hf d]
  | .ifDec _ a b => by simp [WProg.mapReg, WProg.WF, mapReg_wf hf a, mapReg_wf hf b]
  | .loopDec r body => by
    simp [WProg.mapReg, WProg.WF, mapReg_writes hf body r, mapReg_wf hf body]

/-- Exact operational semantics preservation under an injective register embedding `WProg.mapReg f`. -/
theorem WProg.mapReg_eval {R₁ R₂ : ℕ} {f : Fin R₁ → Fin R₂} (hf : Function.Injective f)
    (w : List Bool) :
    ∀ (p : WProg R₁) (ip : ℕ) (regs : Fin R₂ → ℕ),
      let r1 := p.eval w ip (regs ∘ f)
      let r2 := (p.mapReg f).eval w ip regs
      r2.ok = r1.ok ∧ r2.inPos = r1.inPos ∧ r2.steps = r1.steps ∧
      (∀ i : Fin R₁, r2.regs (f i) = r1.regs i) ∧
      (∀ j : Fin R₂, (∀ i : Fin R₁, f i ≠ j) → r2.regs j = regs j) ∧
      r2.peak ≤ max (maxRegVal regs) r1.peak := by
  intro p; induction p with
  | skip | fail | moveIn _ =>
    intro ip regs; simp [WProg.mapReg, WProg.eval]
  | setZero r =>
    intro ip regs
    refine ⟨rfl, rfl, rfl, fun i => ?_, fun j hj => ?_, ?_⟩
    · by_cases h : i = r
      · subst h; simp [WProg.mapReg, WProg.eval]
      · simp [WProg.mapReg, WProg.eval, Function.update, h, hf.ne h]
    · simp [WProg.mapReg, WProg.eval, Function.update, (hj r).symm]
    · simp only [WProg.mapReg, WProg.eval]
      have h1 : maxRegVal (Function.update regs (f r) 0) ≤ max (maxRegVal regs) 0 :=
        maxRegVal_update_le regs (f r) 0
      omega
  | inc r =>
    intro ip regs
    refine ⟨rfl, rfl, rfl, fun i => ?_, fun j hj => ?_, ?_⟩
    · by_cases h : i = r
      · subst h; simp [WProg.mapReg, WProg.eval]
      · simp [WProg.mapReg, WProg.eval, Function.update, h, hf.ne h]
    · simp [WProg.mapReg, WProg.eval, Function.update, (hj r).symm]
    · simp only [WProg.mapReg, WProg.eval]
      have h1 : maxRegVal (Function.update regs (f r) (regs (f r) + 1)) ≤
          max (maxRegVal regs) (regs (f r) + 1) := maxRegVal_update_le regs (f r) (regs (f r) + 1)
      have hreg := regs_le_maxRegVal (Function.update (regs ∘ f) r ((regs ∘ f) r + 1)) r
      simp only [Function.update_self] at hreg
      change regs (f r) + 1 ≤ maxRegVal (Function.update (regs ∘ f) r ((regs ∘ f) r + 1)) at hreg
      have h2 := le_max_right (maxRegVal (regs ∘ f))
        (maxRegVal (Function.update (regs ∘ f) r ((regs ∘ f) r + 1)))
      exact max_le (le_max_left _ _)
        (le_trans h1 (max_le (le_max_left _ _) (le_trans hreg (le_trans h2 (le_max_right _ _)))))
  | seq p q ihp ihq =>
    intro ip regs
    have hp := ihp ip regs
    dsimp only [WProg.mapReg, WProg.eval]
    rw [hp.1]
    cases hok : (p.eval w ip (regs ∘ f)).ok with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩
    | true =>
      simp only [↓reduceIte]
      have hcomp : ((p.mapReg f).eval w ip regs).regs ∘ f = (p.eval w ip (regs ∘ f)).regs :=
        funext hp.2.2.2.1
      have hq := ihq ((p.mapReg f).eval w ip regs).inPos ((p.mapReg f).eval w ip regs).regs
      rw [hp.2.1, hcomp] at hq
      rw [hp.2.1]
      have hmaxP : maxRegVal ((p.mapReg f).eval w ip regs).regs ≤
          max (maxRegVal regs) (p.eval w ip (regs ∘ f)).peak :=
        le_trans ((WProg.eval_peak_bounds w (p.mapReg f) ip regs).2 (hp.1.trans hok)) hp.2.2.2.2.2
      refine ⟨hq.1, hq.2.1, by rw [hp.2.2.1, hq.2.2.1], hq.2.2.2.1,
        fun j hj => (hq.2.2.2.2.1 j hj).trans (hp.2.2.2.2.1 j hj), ?_⟩
      exact max_le
        (le_trans hp.2.2.2.2.2 (max_le (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))))
        (le_trans hq.2.2.2.2.2 (max_le
          (le_trans hmaxP (max_le (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))))
          (le_trans (le_max_right _ _) (le_max_right _ _))))
  | ifIn a b c d iha ihb ihc ihd =>
    intro ip regs
    dsimp only [WProg.mapReg, WProg.eval]
    cases PNP.SHL65OfflineSpaceTMCore.inputSymAt w ip with
    | leftEnd =>
      dsimp only; have h := iha ip regs
      exact ⟨h.1, h.2.1, congrArg (· + 2) h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, by have := h.2.2.2.2.2; omega⟩
    | sym v =>
      cases v with
      | false =>
        dsimp only; have h := ihb ip regs
        exact ⟨h.1, h.2.1, congrArg (· + 2) h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, by have := h.2.2.2.2.2; omega⟩
      | true =>
        dsimp only; have h := ihc ip regs
        exact ⟨h.1, h.2.1, congrArg (· + 2) h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, by have := h.2.2.2.2.2; omega⟩
    | rightEnd =>
      dsimp only; have h := ihd ip regs
      exact ⟨h.1, h.2.1, congrArg (· + 2) h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, by have := h.2.2.2.2.2; omega⟩
  | ifDec r a b iha ihb =>
    intro ip regs
    dsimp only [WProg.mapReg, WProg.eval]
    by_cases hrv : regs (f r) = 0
    · have hrv' : (regs ∘ f) r = 0 := hrv
      simp only [hrv, hrv', ↓reduceIte]
      have h := iha ip regs
      exact ⟨h.1, h.2.1, congrArg (· + 2) h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, by have := h.2.2.2.2.2; omega⟩
    · have hrv' : (regs ∘ f) r ≠ 0 := hrv
      simp only [hrv, hrv', ↓reduceIte]
      have hupd : Function.update regs (f r) (regs (f r) - 1) ∘ f =
          Function.update (regs ∘ f) r ((regs ∘ f) r - 1) := by
        funext i; by_cases h : i = r
        · subst h; simp
        · simp [Function.update, h, hf.ne h]
      have h := ihb ip (Function.update regs (f r) (regs (f r) - 1))
      rw [hupd] at h
      have hmaxU : maxRegVal (Function.update regs (f r) (regs (f r) - 1)) ≤ maxRegVal regs :=
        maxRegVal_update_le_of_le le_rfl (f r)
          (le_trans (Nat.sub_le _ 1) (regs_le_maxRegVal regs (f r)))
      refine ⟨h.1, h.2.1, congrArg (· + 2) h.2.2.1, h.2.2.2.1, fun j hj => ?_, ?_⟩
      · rw [h.2.2.2.2.1 j hj]; simp [Function.update, (hj r).symm]
      · have := h.2.2.2.2.2; omega
  | loopDec r body ih =>
    intro ip regs
    dsimp only [WProg.mapReg, WProg.eval]
    have hloop : ∀ (n ip' : ℕ) (rg : Fin R₂ → ℕ) (st pk1 pk2 : ℕ),
        pk2 ≤ max (maxRegVal rg) pk1 →
        let r1 := PNP.ClockedFL93InteractiveAndATISPRepair.wLoopAux (body.eval w) r n ip' (rg ∘ f) st pk1
        let r2 := PNP.ClockedFL93InteractiveAndATISPRepair.wLoopAux ((body.mapReg f).eval w) (f r) n ip' rg st pk2
        r2.ok = r1.ok ∧ r2.inPos = r1.inPos ∧ r2.steps = r1.steps ∧
        (∀ i : Fin R₁, r2.regs (f i) = r1.regs i) ∧
        (∀ j : Fin R₂, (∀ i : Fin R₁, f i ≠ j) → r2.regs j = rg j) ∧
        r2.peak ≤ max (maxRegVal rg) r1.peak := by
      intro n; induction n with
      | zero =>
        intro ip' rg st pk1 pk2 hpk
        dsimp only [PNP.ClockedFL93InteractiveAndATISPRepair.wLoopAux]
        exact ⟨rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, by omega⟩
      | succ n ihn =>
        intro ip' rg st pk1 pk2 hpk
        dsimp only [PNP.ClockedFL93InteractiveAndATISPRepair.wLoopAux]
        have hupd : Function.update rg (f r) (rg (f r) - 1) ∘ f =
            Function.update (rg ∘ f) r ((rg ∘ f) r - 1) := by
          funext i; by_cases h : i = r
          · subst h; simp
          · simp [Function.update, h, hf.ne h]
        have hb := ih ip' (Function.update rg (f r) (rg (f r) - 1))
        rw [hupd] at hb
        have hmaxU : maxRegVal (Function.update rg (f r) (rg (f r) - 1)) ≤ maxRegVal rg :=
          maxRegVal_update_le_of_le le_rfl (f r)
            (le_trans (Nat.sub_le _ 1) (regs_le_maxRegVal rg (f r)))
        rw [hb.1]
        cases hok : (body.eval w ip' (Function.update (rg ∘ f) r ((rg ∘ f) r - 1))).ok with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨trivial, hb.2.1, by rw [hb.2.2.1], hb.2.2.2.1, fun j hj => ?_, ?_⟩
          · rw [hb.2.2.2.2.1 j hj]; simp [Function.update, (hj r).symm]
          · have := hb.2.2.2.2.2; omega
        | true =>
          simp only [↓reduceIte]
          have hcomp : ((body.mapReg f).eval w ip' (Function.update rg (f r) (rg (f r) - 1))).regs ∘ f =
              (body.eval w ip' (Function.update (rg ∘ f) r ((rg ∘ f) r - 1))).regs := funext hb.2.2.2.1
          have hpkB : max (max pk2 (max (maxRegVal rg) (maxRegVal (Function.update rg (f r) (rg (f r) - 1)))))
              ((body.mapReg f).eval w ip' (Function.update rg (f r) (rg (f r) - 1))).peak ≤
              max (maxRegVal ((body.mapReg f).eval w ip' (Function.update rg (f r) (rg (f r) - 1))).regs)
                (max (max pk1 (max (maxRegVal (rg ∘ f))
                  (maxRegVal (Function.update (rg ∘ f) r ((rg ∘ f) r - 1)))))
                  (body.eval w ip' (Function.update (rg ∘ f) r ((rg ∘ f) r - 1))).peak) := by
            have := hb.2.2.2.2.2
            have hrg_le : maxRegVal rg ≤ max (maxRegVal ((body.mapReg f).eval w ip'
                (Function.update rg (f r) (rg (f r) - 1))).regs)
                (maxRegVal (rg ∘ f)) := by
              rw [maxRegVal_le_iff]; intro j
              by_cases hex : ∃ i : Fin R₁, f i = j
              · obtain ⟨i, rfl⟩ := hex
                exact le_trans (regs_le_maxRegVal (rg ∘ f) i) (le_max_right _ _)
              · have hnot : ∀ i : Fin R₁, f i ≠ j := fun i hi => hex ⟨i, hi⟩
                have hjeq := hb.2.2.2.2.1 j hnot
                have hne : j ≠ f r := (hnot r).symm
                rw [Function.update_of_ne hne] at hjeq
                have hle := regs_le_maxRegVal ((body.mapReg f).eval w ip'
                  (Function.update rg (f r) (rg (f r) - 1))).regs j
                rw [hjeq] at hle
                exact le_trans hle (le_max_left _ _)
            omega
          have hrest := ihn ((body.mapReg f).eval w ip' (Function.update rg (f r) (rg (f r) - 1))).inPos
            ((body.mapReg f).eval w ip' (Function.update rg (f r) (rg (f r) - 1))).regs
            (st + ((body.mapReg f).eval w ip' (Function.update rg (f r) (rg (f r) - 1))).steps + 2)
            (max (max pk1 (max (maxRegVal (rg ∘ f))
              (maxRegVal (Function.update (rg ∘ f) r ((rg ∘ f) r - 1)))))
              (body.eval w ip' (Function.update (rg ∘ f) r ((rg ∘ f) r - 1))).peak)
            (max (max pk2 (max (maxRegVal rg) (maxRegVal (Function.update rg (f r) (rg (f r) - 1)))))
              ((body.mapReg f).eval w ip' (Function.update rg (f r) (rg (f r) - 1))).peak)
            hpkB
          rw [hb.2.1, hb.2.2.1, hcomp] at hrest
          have hmaxB : maxRegVal ((body.mapReg f).eval w ip' (Function.update rg (f r) (rg (f r) - 1))).regs ≤
              max (maxRegVal rg) (body.eval w ip' (Function.update (rg ∘ f) r ((rg ∘ f) r - 1))).peak := by
            have h1 := (WProg.eval_peak_bounds w (body.mapReg f) ip' (Function.update rg (f r) (rg (f r) - 1))).2
              (hb.1.trans hok)
            have h2 := hb.2.2.2.2.2; omega
          have hpkR : (body.eval w ip' (Function.update (rg ∘ f) r ((rg ∘ f) r - 1))).peak ≤
              (PNP.ClockedFL93InteractiveAndATISPRepair.wLoopAux (body.eval w) r n
                (body.eval w ip' (Function.update (rg ∘ f) r ((rg ∘ f) r - 1))).inPos
                (body.eval w ip' (Function.update (rg ∘ f) r ((rg ∘ f) r - 1))).regs
                (st + (body.eval w ip' (Function.update (rg ∘ f) r ((rg ∘ f) r - 1))).steps + 2)
                (max (max pk1 (max (maxRegVal (rg ∘ f))
                  (maxRegVal (Function.update (rg ∘ f) r ((rg ∘ f) r - 1)))))
                  (body.eval w ip' (Function.update (rg ∘ f) r ((rg ∘ f) r - 1))).peak)).peak := by
            have hmono : ∀ (m ci : ℕ) (cr : Fin R₁ → ℕ) (s p0 : ℕ),
                p0 ≤ (PNP.ClockedFL93InteractiveAndATISPRepair.wLoopAux (body.eval w) r m ci cr s p0).peak := by
              intro m; induction m with
              | zero => intro _ _ _ _; exact le_max_left _ _
              | succ m ihm =>
                intro ci cr s p0
                dsimp only [PNP.ClockedFL93InteractiveAndATISPRepair.wLoopAux]
                split_ifs
                · exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (ihm _ _ _ _)
                · exact le_trans (le_max_left _ _) (le_max_left _ _)
            exact le_trans (le_max_right _ _) (hmono _ _ _ _ _)
          rw [hb.2.1, hb.2.2.1]
          refine ⟨hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2.1, fun j hj => ?_, ?_⟩
          · rw [hrest.2.2.2.2.1 j hj, hb.2.2.2.2.1 j hj]; simp [Function.update, (hj r).symm]
          · have h2 := hrest.2.2.2.2.2; omega
    exact hloop (regs (f r)) ip regs 0 (maxRegVal (regs ∘ f)) (maxRegVal regs) (le_max_left _ _)

/-- Lift `Fin (U + 12)` into `Fin (U' + 12)` (`U ≤ U'`) preserving user registers `uL 0 .. uL (U-1)`
and scratch registers `sL 0 .. sL 11`. -/
def liftUserReg {U U' : ℕ} (hU : U ≤ U') (r : Fin (U + 12)) : Fin (U' + 12) :=
  if h : r.val < U then uL ⟨r.val, by omega⟩
  else sL ⟨r.val - U, by have := r.isLt; omega⟩

private theorem liftUserReg_injective {U U' : ℕ} (hU : U ≤ U') :
    Function.Injective (liftUserReg hU) := by
  intro a b hab
  unfold liftUserReg at hab
  split_ifs at hab with ha hb hb
  · have := congrArg Fin.val hab; simp [uL] at this; exact Fin.ext this
  · exact absurd hab (uL_ne_sL _ _)
  · exact absurd hab (sL_ne_uL _ _)
  · have := congrArg Fin.val hab; simp [sL] at this; exact Fin.ext (by omega)

private theorem liftUserReg_uL {U U' : ℕ} (hU : U ≤ U') (i : Fin U) :
    liftUserReg hU (uL i) = uL ⟨i.val, by omega⟩ := by
  unfold liftUserReg; simp [uL, i.isLt]

private theorem liftUserReg_ne_extra {U U' : ℕ} (hU : U ≤ U') (j : Fin U') (hj : U ≤ j.val)
    (r : Fin (U + 12)) : liftUserReg hU r ≠ uL j := by
  unfold liftUserReg; split_ifs with hr
  · intro h; have := congrArg Fin.val (uL_injective h); simp at this; omega
  · exact sL_ne_uL _ _

/-- Zero user registers `lo, lo + 1, ..., lo + cnt - 1` sequentially. -/
def wZeroUserRange {U : ℕ} (lo : ℕ) : (cnt : ℕ) → (lo + cnt ≤ U) → WProg (U + 12)
  | 0, _ => .skip
  | cnt + 1, h => .setZero (uL ⟨lo, by omega⟩) ;; wZeroUserRange (lo + 1) cnt (by omega)

/-- `wZeroUserRange` is always well-formed. -/
theorem wZeroUserRange_wf {U : ℕ} (lo : ℕ) :
    ∀ (cnt : ℕ) (h : lo + cnt ≤ U), (wZeroUserRange lo cnt h).WF = true
  | 0, _ => rfl
  | cnt + 1, h => by
    simp [wZeroUserRange, WProg.WF, wZeroUserRange_wf (U := U) (lo + 1) cnt (by omega)]

/-- Exact specification of `wZeroUserRange`. -/
theorem wZeroUserRange_runs {U : ℕ} (lo : ℕ) :
    ∀ (cnt : ℕ) (h : lo + cnt ≤ U) (w : List Bool) (ip : ℕ) (regs : Fin (U + 12) → ℕ),
      WRuns (wZeroUserRange lo cnt h) w ip regs true ip
        (fun r' => ∀ r, r' r = if ∃ i : Fin U, r = uL i ∧ lo ≤ i.val ∧ i.val < lo + cnt then 0 else regs r)
        cnt (maxRegVal regs)
  | 0, _, w, ip, regs => by
    refine ⟨rfl, fun _ => rfl, fun _ r => ?_, by simp [wZeroUserRange, WProg.eval],
      by simp [wZeroUserRange, WProg.eval]⟩
    dsimp only [wZeroUserRange, WProg.eval]
    split_ifs with hx
    · obtain ⟨i, _, h1, h2⟩ := hx; omega
    · rfl
  | cnt + 1, h, w, ip, regs => by
    have s1 := wSetZero_runs_le (uL ⟨lo, by omega⟩) w ip regs le_rfl
    refine WRuns.seq_sub s1 (by omega) fun r1 hr1 h1K => ?_
    exact (wZeroUserRange_runs (U := U) (lo + 1) cnt (by omega) w ip r1).mono
      (fun r' hr' r => by
        rw [hr' r]
        split_ifs with hA hB hB
        · rfl
        · exfalso; obtain ⟨i, rfl, h1, h2⟩ := hA; exact hB ⟨i, rfl, by omega, by omega⟩
        · obtain ⟨i, rfl, h1, h2⟩ := hB
          have hi : i.val = lo := by
            by_contra hne; exact hA ⟨i, rfl, by omega, by omega⟩
          have hieq : i = ⟨lo, by omega⟩ := Fin.ext hi
          rw [hr1, hieq]; simp
        · rw [hr1]
          have hne : r ≠ uL ⟨lo, by omega⟩ :=
            fun heq => hB ⟨⟨lo, by omega⟩, heq, le_rfl, by dsimp only; omega⟩
          simp [Function.update, hne])
      (by omega) h1K

/-- Zero all scratch registers `sL 0 .. sL 11`. -/
def wZeroScratch {U : ℕ} : WProg (U + 12) :=
  let rec go : (k : ℕ) → (k ≤ 12) → WProg (U + 12)
    | 0, _ => .skip
    | k + 1, h => .setZero (sL ⟨k, by omega⟩) ;; go k (by omega)
  go 12 le_rfl

/-- `wZeroScratch` is always well-formed. -/
theorem wZeroScratch_wf {U : ℕ} : (wZeroScratch (U := U)).WF = true := by
  have hgo : ∀ k (h : k ≤ 12), (wZeroScratch.go (U := U) k h).WF = true := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih => intro h; simp [wZeroScratch.go, WProg.WF, ih (by omega)]
  exact hgo 12 le_rfl

/-- Exact specification of `wZeroScratch`. -/
theorem wZeroScratch_runs {U : ℕ} (w : List Bool) (ip : ℕ) (regs : Fin (U + 12) → ℕ) :
    WRuns (wZeroScratch (U := U)) w ip regs true ip
      (fun r' => (∀ u : Fin U, r' (uL u) = regs (uL u)) ∧ ∀ i : Fin 12, r' (sL i) = 0)
      12 (maxRegVal regs) := by
  have hgo : ∀ (k : ℕ) (hk : k ≤ 12) (rg : Fin (U + 12) → ℕ),
      WRuns (wZeroScratch.go (U := U) k hk) w ip rg true ip
        (fun r' => (∀ u : Fin U, r' (uL u) = rg (uL u)) ∧
          (∀ i : Fin 12, i.val < k → r' (sL i) = 0) ∧
          (∀ i : Fin 12, k ≤ i.val → r' (sL i) = rg (sL i)))
        k (maxRegVal rg) := by
    intro k; induction k with
    | zero =>
      intro _ rg
      exact ⟨rfl, fun _ => rfl, fun _ => ⟨fun _ => rfl, fun _ h => by omega, fun _ _ => rfl⟩,
        by simp [wZeroScratch.go, WProg.eval], by simp [wZeroScratch.go, WProg.eval]⟩
    | succ k ih =>
      intro hk rg
      have s1 := wSetZero_runs_le (sL ⟨k, by omega⟩) w ip rg le_rfl
      refine WRuns.seq_sub s1 (by omega) fun r1 hr1 h1K => ?_
      exact (ih (by omega) r1).mono (fun r' ⟨hu, hlt, hge⟩ => by
        refine ⟨fun u => by rw [hu u, hr1]; simp [uL_ne_sL], fun i hi => ?_, fun i hi => ?_⟩
        · by_cases hik : i.val < k
          · exact hlt i hik
          · have heq : i = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hge i (by omega), hr1, heq]; simp
        · rw [hge i (by omega), hr1]
          have hne : sL (U := U) i ≠ sL ⟨k, by omega⟩ :=
            sL_ne_sL (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
          simp [Function.update, hne]) (by omega) h1K
  exact (hgo 12 le_rfl regs).mono (fun r' ⟨hu, hlt, _⟩ => ⟨hu, fun i => hlt i i.isLt⟩) le_rfl le_rfl

private def parAmplifyLoop (V : ClockedPublicCoinIPVerifier) : ℕ → WProg (V.numRegs + 7 + 12)
  | 0 => .skip
  | j + 1 =>
    let U' := V.numRegs + 7
    let rN : Fin U' := ⟨0, by have := V.numRegs_ge; omega⟩
    let rCopy : Fin U' := ⟨1, by have := V.numRegs_ge; omega⟩
    let rCopies : Fin U' := ⟨2, by have := V.numRegs_ge; omega⟩
    let rOff : Fin U' := ⟨3, by have := V.numRegs_ge; omega⟩
    let rSN : Fin U' := ⟨V.numRegs, by omega⟩
    let rSOff : Fin U' := ⟨V.numRegs + 3, by omega⟩
    let rK : Fin U' := ⟨V.numRegs + 4, by omega⟩
    let rBase : Fin U' := ⟨V.numRegs + 5, by omega⟩
    let rNewCs : Fin U' := ⟨V.numRegs + 6, by omega⟩
    let lifted := V.body.mapReg (liftUserReg (U' := U') (by omega))
    parAmplifyLoop V j ;;
    wCopyU rN rSN ;;
    wConstU rK j ;;
    wAddU rCopy rBase rK ;;
    wCopyU rCopies rNewCs ;;
    wCopyU rOff rSOff ;;
    wZeroUserRange 4 (V.numRegs - 4) (by have := V.numRegs_ge; omega) ;;
    wZeroScratch ;;
    lifted

/-- Unrolled `k`-copy parallel amplification body (`k ≥ 1`): saves `(rN, rCopy, rCopies, rRoundOff)`
into untouched registers `V.numRegs .. V.numRegs + 3`, computes `rBaseCopy := rCopy * k` and
`rNewCopies := rCopies * k`, and runs `k` sequential copies invoking `V.body` with
`(rN, rBaseCopy + j, rNewCopies, rRoundOff)` for `j = 0, ..., k - 1`. -/
def parAmplifyBody (V : ClockedPublicCoinIPVerifier) (k : ℕ) : WProg (V.numRegs + 7 + 12) :=
  let U' := V.numRegs + 7
  let rN : Fin U' := ⟨0, by have := V.numRegs_ge; omega⟩
  let rCopy : Fin U' := ⟨1, by have := V.numRegs_ge; omega⟩
  let rCopies : Fin U' := ⟨2, by have := V.numRegs_ge; omega⟩
  let rOff : Fin U' := ⟨3, by have := V.numRegs_ge; omega⟩
  let rSN : Fin U' := ⟨V.numRegs, by omega⟩
  let rSC : Fin U' := ⟨V.numRegs + 1, by omega⟩
  let rSCs : Fin U' := ⟨V.numRegs + 2, by omega⟩
  let rSOff : Fin U' := ⟨V.numRegs + 3, by omega⟩
  let rK : Fin U' := ⟨V.numRegs + 4, by omega⟩
  let rBase : Fin U' := ⟨V.numRegs + 5, by omega⟩
  let rNewCs : Fin U' := ⟨V.numRegs + 6, by omega⟩
  (wCopyU rSN rN ;;
    wCopyU rSC rCopy ;;
    wCopyU rSCs rCopies ;;
    wCopyU rSOff rOff ;;
    wConstU rK k ;;
    wMulU rBase rSC rK ;;
    wMulU rNewCs rSCs rK) ;;
  parAmplifyLoop V k

/-- **`k`-Fold Parallel-Amplified Clocked Verifier (`parAmplifyVerifier V k`):**
Preserves `rounds`, multiplies `msgChunks` and `coinChunks` by `k`, and runs `k` lockstep copies
inside `parAmplifyBody V k`. -/
def parAmplifyVerifier (V : ClockedPublicCoinIPVerifier) (k : ℕ) : ClockedPublicCoinIPVerifier where
  numRegs := V.numRegs + 7
  numRegs_ge := by have := V.numRegs_ge; omega
  roundsExpr := V.roundsExpr
  msgBaseExpr := V.msgBaseExpr
  msgChunksExpr := .mul (.const k) V.msgChunksExpr
  coinBaseExpr := V.coinBaseExpr
  coinChunksExpr := .mul (.const k) V.coinChunksExpr
  body := parAmplifyBody V k

private theorem parAmplifyBody_wf (V : ClockedPublicCoinIPVerifier) (hWF : V.body.WF = true)
    (k : ℕ) : (parAmplifyBody V k).WF = true := by
  have hloop : ∀ j, (parAmplifyLoop V j).WF = true := by
    intro j; induction j with
    | zero => rfl
    | succ j ih =>
      simp [parAmplifyLoop, WProg.WF, ih, wCopyU_wf, wConstU_wf, wAddU_wf, wZeroUserRange_wf,
        wZeroScratch_wf, WProg.mapReg_wf (liftUserReg_injective _), hWF]
  simp [parAmplifyBody, WProg.WF, wCopyU_wf, wConstU_wf, wMulU_wf, hloop]

/-- Semantic upward short-circuit specification of `wForLoopU` that replaces syntactic
`body.writes (uL iReg) = false` with semantic preservation `nxt (uL iReg) = i` in `hstep`. -/
theorem wForLoopU_runs_pres {U : ℕ} (iReg boundReg : Fin U) (slot : Fin 3)
    (body : WProg (U + 12))
    (hnhs : NoHighScratch (9 + slot.val) body)
    {w : List Bool} {ip : ℕ} {regs : Fin (U + 12) → ℕ}
    (okStep : ℕ → Bool) (ipStep : ℕ → ℕ)
    (UInv : ℕ → (Fin U → ℕ) → Prop) {S_body K : ℕ}
    (hip0 : ipStep 0 = ip) (hK0 : maxRegVal regs ≤ K)
    (hinit : UInv 0 (Function.update (regs ∘ uL) iReg 0))
    (hstep : ∀ (i : ℕ) (cur : Fin (U + 12) → ℕ),
      i < regs (uL boundReg) → (∀ j < i, okStep j = true) → cur (uL iReg) = i →
      maxRegVal cur ≤ K → UInv i (cur ∘ uL) →
      WRuns body w (ipStep i) cur (okStep i) (ipStep (i + 1))
        (fun nxt => UInv (i + 1) (Function.update (nxt ∘ uL) iReg (i + 1)) ∧ nxt (uL iReg) = i)
        S_body K) :
    let B := regs (uL boundReg); let allOk := (List.range B).all okStep
    WRuns (wForLoopU iReg boundReg slot body) w ip regs allOk (ipStep B)
      (fun r' => UInv B (r' ∘ uL) ∧ r' (uL iReg) = B) (B * (S_body + 3) + 7 * B + 7) K := by
  intro B allOk
  let idx : Fin 12 := ⟨9 + slot.val, by omega⟩; let cnt : Fin (U + 12) := sL idx
  have hB_K : B ≤ K := le_trans (regs_le_maxRegVal regs (uL boundReg)) hK0
  unfold wForLoopU
  have s1 := wCopyRaw_runs_le (sL_ne_uL idx boundReg)
    (sL_ne_sL (by intro h; have := congrArg Fin.val h; dsimp [idx] at this; omega))
    (uL_ne_sL boundReg 1) w ip regs hK0
  refine WRuns.seq_sub s1 (by omega) fun r1 hr1 h1K => ?_
  have s2 := wSetZero_runs_le (uL iReg) w ip r1 h1K
  refine WRuns.seq_sub s2 (by omega) fun r2 hr2 h2K => ?_
  have hr2_cnt : r2 cnt = B := by
    rw [hr2, hr1]; simp [cnt, B, sL_ne_uL,
      sL_ne_sL (by intro h; have := congrArg Fin.val h; dsimp [idx] at this; omega : idx ≠ 1)]
  have hr2_u : r2 ∘ uL = Function.update (regs ∘ uL) iReg 0 := by
    funext u; rw [hr2, hr1]; by_cases hu : u = iReg
    · subst hu; simp
    · simp [Function.update, uL_injective.ne hu, hu, cnt, uL_ne_sL]
  have hnw_cnt : (body ;; .inc (uL iReg)).writes cnt = false := by
    simp [WProg.writes, cnt, hnhs idx le_rfl, (uL_ne_sL iReg idx).symm]
  let LInv (i : ℕ) (cur : Fin (U + 12) → ℕ) : Prop := UInv i (cur ∘ uL) ∧ cur (uL iReg) = i
  have hL := WRuns.loopDec_shortCircuit (rCnt := cnt) (body := body ;; .inc (uL iReg)) hnw_cnt
    okStep ipStep LInv (S_body := S_body + 1) (K := K) hip0 ⟨hr2_u ▸ hinit, by rw [hr2]; simp⟩ h2K
    (fun i cur hilt hprev _ hcurK ⟨huinv, hcuri⟩ => by
      rw [hr2_cnt] at hilt ⊢
      set c0 := Function.update cur cnt (B - 1 - i)
      have hc0K : maxRegVal c0 ≤ K := maxRegVal_update_le_of_le hcurK cnt (by omega)
      have hc0_u : c0 ∘ uL = cur ∘ uL := by funext u; simp [c0, cnt, uL_ne_sL]
      have hc0_i : c0 (uL iReg) = i := by simp [c0, cnt, uL_ne_sL, hcuri]
      have hB_run := hstep i c0 hilt hprev hc0_i hc0K (hc0_u ▸ huinv)
      cases hoki : okStep i with
      | false =>
        rw [hoki] at hB_run
        exact (WRuns.seq_false hB_run).mono (fun _ h => h) le_rfl (le_of_eq (max_self _))
      | true =>
        rw [hoki] at hB_run
        refine WRuns.seq_sub hB_run (by omega) fun nxt ⟨hu_nxt, hi_nxt⟩ hnxtK => ?_
        exact (wInc_runs_le (uL iReg) w (ipStep (i + 1)) nxt hnxtK (by rw [hi_nxt]; omega)).mono
          (fun nxt' hnxt' => by
            rw [hnxt']
            have hcomp' : Function.update nxt (uL iReg) (nxt (uL iReg) + 1) ∘ uL =
                Function.update (nxt ∘ uL) iReg (i + 1) := by
              funext u; by_cases hu : u = iReg
              · subst hu; simp [hi_nxt]
              · simp [Function.update, uL_injective.ne hu, hu]
            exact ⟨hcomp' ▸ hu_nxt, by simp [hi_nxt]⟩) (by omega) le_rfl)
  dsimp only at hL
  rw [hr2_cnt] at hL
  exact hL.mono (fun _ h => h.1) (by rw [show S_body + 1 + 2 = S_body + 3 by omega]; omega) le_rfl

/-- Non-modular exponentiation `dst := a ^ e` using `wForLoopU` on `slot 0` and an auxiliary
user register `iReg` (`iReg ≠ dst`, `iReg ≠ a`, `iReg ≠ e`, `dst ≠ a`, `dst ≠ e`). -/
def wPowU {U : ℕ} (dst a e iReg : Fin U) : WProg (U + 12) :=
  wConstU dst 1 ;; wForLoopU iReg e 0 (wMulU dst dst a)

/-- `wPowU` is always well-formed. -/
theorem wPowU_wf {U : ℕ} (dst a e iReg : Fin U) : (wPowU dst a e iReg).WF = true := by
  simp only [wPowU, WProg.WF, wConstU_wf, Bool.true_and]
  exact wForLoopU_wf iReg e 0 (wMulU_wf dst dst a) ((wMulU_nhs dst dst a).mono (by decide))

/-- `wPowU` satisfies `NoHighScratch 10`. -/
theorem wPowU_nhs {U : ℕ} (dst a e iReg : Fin U) : NoHighScratch 10 (wPowU dst a e iReg) :=
  NoHighScratch.seq ((wConstU_nhs dst 1).mono (by decide))
    (wForLoopU_nhs iReg e 0 ((wMulU_nhs dst dst a).mono (by decide)))

/-- Exact specification of `wPowU dst a e iReg`. -/
theorem wPowU_runs {U : ℕ} {dst a e iReg : Fin U}
    (hda : dst ≠ a) (hde : dst ≠ e) (hia : iReg ≠ a) (hid : iReg ≠ dst)
    (w : List Bool) (ip : ℕ) (regs : Fin (U + 12) → ℕ) :
    let va := regs (uL a); let ve := regs (uL e)
    let K := max (maxRegVal regs) (max 1 (va ^ ve) + va + ve + 1)
    WRuns (wPowU dst a e iReg) w ip regs true ip
      (fun r' => ∀ u : Fin U, u ≠ iReg → r' (uL u) = if u = dst then va ^ ve else regs (uL u))
      (ve * (22 * (max 1 (va ^ ve) + 1) * (va + 1) + 30) + 15) K := by
  intro va ve K
  have hK0 : maxRegVal regs ≤ K := le_max_left _ _
  have s1 := (wConstU_runs dst 1 w ip regs).mono (fun _ h => h) le_rfl (max_le hK0 (by omega))
  have hfull := WRuns.seq_true s1 fun r1 hr1 h1K => by
    have hr1_e : r1 (uL e) = ve := userUpd_ne hr1 hde.symm
    have hr1_a : r1 (uL a) = va := userUpd_ne hr1 hda.symm
    have hpow_mono : ∀ i ≤ ve, va ^ i ≤ max 1 (va ^ ve) := fun i hi => by
      cases va with
      | zero => cases i with | zero => simp | succ _ => simp
      | succ va' =>
        exact le_trans (Nat.pow_le_pow_right (Nat.succ_pos _) hi) (le_max_right _ _)
    let UInv (i : ℕ) (u : Fin U → ℕ) : Prop :=
      ∀ x : Fin U, x ≠ iReg → u x = if x = dst then va ^ i else regs (uL x)
    have hloop := wForLoopU_runs_pres iReg e 0 (wMulU dst dst a)
      ((wMulU_nhs dst dst a).mono (by decide))
      (fun _ => true) (fun _ => ip) UInv (S_body := 22 * (max 1 (va ^ ve) + 1) * (va + 1) + 16)
      (K := K) rfl h1K
      (fun x hx => by
        rw [Function.update_of_ne hx, Function.comp_apply, hr1 x]
        by_cases hxd : x = dst <;> simp [hxd])
      (fun i cur hilt _ hcuri hcurK hinv => by
        rw [hr1_e] at hilt
        have hc_a : cur (uL a) = va := by
          have := hinv a hia.symm; simpa [hda.symm] using this
        have hc_d : cur (uL dst) = va ^ i := by
          have := hinv dst hid.symm; simpa using this
        have hdm : va ^ i ≤ max 1 (va ^ ve) := hpow_mono i (le_of_lt hilt)
        have hdm1 : va ^ (i + 1) ≤ max 1 (va ^ ve) := hpow_mono (i + 1) hilt
        exact (wMulU_runs dst dst a w ip cur).mono
          (fun r' hr' => ⟨fun x hx => by
              rw [Function.update_of_ne hx, Function.comp_apply, hr' x]
              by_cases hxd : x = dst
              · subst hxd; simp [hc_d, hc_a, pow_succ]
              · simpa [hxd] using hinv x hx,
            by rw [userUpd_ne hr' hid, hcuri]⟩)
          (by rw [hc_d, hc_a]; nlinarith only [hdm])
          (max_le hcurK (by rw [hc_d, hc_a, ← pow_succ]; omega)))
    dsimp only at hloop
    rw [hr1_e] at hloop
    have hall : (List.range ve).all (fun _ => true) = true := by simp
    rw [hall] at hloop
    exact hloop.mono (fun r' hr' => hr'.1) le_rfl le_rfl
  exact hfull.mono (fun _ h => h) (by nlinarith only []) (le_of_eq (max_self K))

/-- Compile any `ParamExpr` into a total `WProg (U + 12)` storing `e.eval (regs (uL rN))` into
user register `uL ⟨base, ...⟩`, modifying ONLY user registers `≥ base` and scratch registers. -/
def wEvalParamExprU {U : ℕ} (rN : Fin U) :
    (e : ParamExpr) → (base : ℕ) → (base + e.regNeed ≤ U) → WProg (U + 12)
  | .const k, base, h => wConstU ⟨base, by have := ParamExpr.regNeed_ge_two (.const k); omega⟩ k
  | .nVar, base, h => wCopyU ⟨base, by have := ParamExpr.regNeed_ge_two .nVar; omega⟩ rN
  | .clog2 a, base, h =>
    have ha : base + a.regNeed ≤ U := by dsimp only [ParamExpr.regNeed] at h; exact h
    wEvalParamExprU rN a base ha ;;
      wClog2U ⟨base, by have := a.regNeed_ge_two; omega⟩
        ⟨base, by have := a.regNeed_ge_two; omega⟩
  | .firstPrimeGe a, base, h =>
    have ha : base + a.regNeed ≤ U := by dsimp only [ParamExpr.regNeed] at h; exact h
    wEvalParamExprU rN a base ha ;;
      wFirstPrimeGeU ⟨base, by have := a.regNeed_ge_two; omega⟩
        ⟨base, by have := a.regNeed_ge_two; omega⟩
  | .add a b, base, h =>
    have ha : base + a.regNeed ≤ U := by dsimp only [ParamExpr.regNeed] at h; omega
    have hb : (base + 1) + b.regNeed ≤ U := by dsimp only [ParamExpr.regNeed] at h; omega
    wEvalParamExprU rN a base ha ;; wEvalParamExprU rN b (base + 1) hb ;;
      wAddU ⟨base, by have := a.regNeed_ge_two; omega⟩ ⟨base, by have := a.regNeed_ge_two; omega⟩
        ⟨base + 1, by have := b.regNeed_ge_two; omega⟩
  | .sub a b, base, h =>
    have ha : base + a.regNeed ≤ U := by dsimp only [ParamExpr.regNeed] at h; omega
    have hb : (base + 1) + b.regNeed ≤ U := by dsimp only [ParamExpr.regNeed] at h; omega
    wEvalParamExprU rN a base ha ;; wEvalParamExprU rN b (base + 1) hb ;;
      wSubU ⟨base, by have := a.regNeed_ge_two; omega⟩ ⟨base, by have := a.regNeed_ge_two; omega⟩
        ⟨base + 1, by have := b.regNeed_ge_two; omega⟩
  | .mul a b, base, h =>
    have ha : base + a.regNeed ≤ U := by dsimp only [ParamExpr.regNeed] at h; omega
    have hb : (base + 1) + b.regNeed ≤ U := by dsimp only [ParamExpr.regNeed] at h; omega
    wEvalParamExprU rN a base ha ;; wEvalParamExprU rN b (base + 1) hb ;;
      wMulU ⟨base, by have := a.regNeed_ge_two; omega⟩ ⟨base, by have := a.regNeed_ge_two; omega⟩
        ⟨base + 1, by have := b.regNeed_ge_two; omega⟩
  | .maxE a b, base, h =>
    have ha : base + a.regNeed ≤ U := by dsimp only [ParamExpr.regNeed] at h; omega
    have hb : (base + 1) + b.regNeed ≤ U := by dsimp only [ParamExpr.regNeed] at h; omega
    wEvalParamExprU rN a base ha ;; wEvalParamExprU rN b (base + 1) hb ;;
      wIfLtU ⟨base, by have := a.regNeed_ge_two; omega⟩
        ⟨base + 1, by have := b.regNeed_ge_two; omega⟩
        (wCopyU ⟨base, by have := a.regNeed_ge_two; omega⟩
          ⟨base + 1, by have := b.regNeed_ge_two; omega⟩) .skip
  | .powE a b, base, h =>
    have ha : base + a.regNeed ≤ U := by dsimp only [ParamExpr.regNeed] at h; omega
    have hb : (base + 1) + b.regNeed ≤ U := by dsimp only [ParamExpr.regNeed] at h; omega
    have h2 : base + 2 < U := by dsimp only [ParamExpr.regNeed] at h; omega
    have h3 : base + 3 < U := by dsimp only [ParamExpr.regNeed] at h; omega
    wEvalParamExprU rN a base ha ;; wEvalParamExprU rN b (base + 1) hb ;;
      wCopyU ⟨base + 2, h2⟩ ⟨base, by omega⟩ ;;
      wPowU ⟨base, by omega⟩ ⟨base + 2, h2⟩ ⟨base + 1, by omega⟩ ⟨base + 3, h3⟩

/-- `wEvalParamExprU` is always well-formed. -/
theorem wEvalParamExprU_wf {U : ℕ} (rN : Fin U) :
    ∀ (e : ParamExpr) (base : ℕ) (h : base + e.regNeed ≤ U),
      (wEvalParamExprU rN e base h).WF = true
  | .const _, _, _ => wConstU_wf _ _
  | .nVar, _, _ => wCopyU_wf _ _
  | .clog2 a, base, h => by
    simp only [wEvalParamExprU, WProg.WF, wClog2U_wf, Bool.and_true]
    exact wEvalParamExprU_wf rN a base _
  | .firstPrimeGe a, base, h => by
    simp only [wEvalParamExprU, WProg.WF, wFirstPrimeGeU_wf, Bool.and_true]
    exact wEvalParamExprU_wf rN a base _
  | .add a b, base, h => by
    simp [wEvalParamExprU, WProg.WF, wEvalParamExprU_wf rN a, wEvalParamExprU_wf rN b, wAddU_wf]
  | .sub a b, base, h => by
    simp [wEvalParamExprU, WProg.WF, wEvalParamExprU_wf rN a, wEvalParamExprU_wf rN b, wSubU_wf]
  | .mul a b, base, h => by
    simp [wEvalParamExprU, WProg.WF, wEvalParamExprU_wf rN a, wEvalParamExprU_wf rN b, wMulU_wf]
  | .maxE a b, base, h => by
    simp only [wEvalParamExprU, WProg.WF, wEvalParamExprU_wf rN a, wEvalParamExprU_wf rN b,
      Bool.true_and]
    exact wIfLtU_wf _ _ (wCopyU_wf _ _) rfl
  | .powE a b, base, h => by
    simp [wEvalParamExprU, WProg.WF, wEvalParamExprU_wf rN a, wEvalParamExprU_wf rN b,
      wCopyU_wf, wPowU_wf]

/-- Functional and resource specification of `wEvalParamExprU`. -/
theorem wEvalParamExprU_runs {U : ℕ} (rN : Fin U) :
    ∀ (e : ParamExpr) (base : ℕ) (h : base + e.regNeed ≤ U) (_hrN : rN.val < base)
      (w : List Bool) (ip : ℕ) (regs : Fin (U + 12) → ℕ),
      let n := regs (uL rN)
      WRuns (wEvalParamExprU rN e base h) w ip regs true ip
        (fun r' => r' (uL ⟨base, by have := e.regNeed_ge_two; omega⟩) = e.eval n ∧
          ∀ u : Fin U, u.val < base → r' (uL u) = regs (uL u))
        (e.stepBound n) (max (maxRegVal regs) (e.peakBound n))
  | .const k, base, h, _, w, ip, regs =>
    (wConstU_runs ⟨base, by have := ParamExpr.regNeed_ge_two (.const k); omega⟩ k w ip regs).mono
      (fun r' hr' => ⟨userUpd_self hr', fun u hu => userUpd_val_ne hr' (by dsimp only; omega)⟩)
      le_rfl (max_le (le_max_left _ _) (le_trans (by simp [ParamExpr.peakBound]; omega) (le_max_right _ _)))
  | .nVar, base, h, hrN, w, ip, regs =>
    (wCopyU_runs ⟨base, by have := ParamExpr.regNeed_ge_two .nVar; omega⟩ rN w ip regs).mono
      (fun r' hr' => ⟨userUpd_self hr', fun u hu => userUpd_val_ne hr' (by dsimp only; omega)⟩)
      le_rfl (le_max_left _ _)
  | .clog2 a, base, h, hrN, w, ip, regs => by
    dsimp only
    have ha : base + a.regNeed ≤ U := by dsimp only [ParamExpr.regNeed] at h; exact h
    let K := max (maxRegVal regs) ((ParamExpr.clog2 a).peakBound (regs (uL rN)))
    have s1 := (wEvalParamExprU_runs rN a base ha hrN w ip regs).mono (fun _ h => h) le_rfl
      (max_le (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)) : _ ≤ K)
    refine (WRuns.seq_true s1 fun r1 ⟨h1v, h1p⟩ h1K =>
      (wClog2U_runs ⟨base, by have := a.regNeed_ge_two; omega⟩
        ⟨base, by have := a.regNeed_ge_two; omega⟩ w ip r1).mono
        (fun r2 hr2 => ⟨by rw [userUpd_self hr2, h1v]; rfl, fun u hu => by
          rw [userUpd_val_ne hr2 (by dsimp only; omega), h1p u hu]⟩)
        (by rw [h1v])
        (max_le h1K (by rw [h1v]; exact le_trans (le_max_right _ _) (le_max_right _ _)) : _ ≤ K)).mono
      (fun _ h => h) (by dsimp only [ParamExpr.stepBound]; omega) (le_of_eq (max_self K))
  | .firstPrimeGe a, base, h, hrN, w, ip, regs => by
    dsimp only
    have ha : base + a.regNeed ≤ U := by dsimp only [ParamExpr.regNeed] at h; exact h
    let K := max (maxRegVal regs) ((ParamExpr.firstPrimeGe a).peakBound (regs (uL rN)))
    have s1 := (wEvalParamExprU_runs rN a base ha hrN w ip regs).mono (fun _ h => h) le_rfl
      (max_le (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)) : _ ≤ K)
    refine (WRuns.seq_true s1 fun r1 ⟨h1v, h1p⟩ h1K =>
      (wFirstPrimeGeU_runs ⟨base, by have := a.regNeed_ge_two; omega⟩
        ⟨base, by have := a.regNeed_ge_two; omega⟩ w ip r1).mono
        (fun r2 hr2 => ⟨by rw [userUpd_self hr2, h1v]; rfl, fun u hu => by
          rw [userUpd_val_ne hr2 (by dsimp only; omega), h1p u hu]⟩)
        (by rw [h1v])
        (max_le h1K (by rw [h1v]; exact le_trans (le_max_right _ _) (le_max_right _ _)) : _ ≤ K)).mono
      (fun _ h => h) (by dsimp only [ParamExpr.stepBound]; omega) (le_of_eq (max_self K))
  | .add a b, base, h, hrN, w, ip, regs => by
    dsimp only
    have ha : base + a.regNeed ≤ U := by dsimp only [ParamExpr.regNeed] at h; omega
    have hb : (base + 1) + b.regNeed ≤ U := by dsimp only [ParamExpr.regNeed] at h; omega
    let K := max (maxRegVal regs) ((ParamExpr.add a b).peakBound (regs (uL rN)))
    have s1 := (wEvalParamExprU_runs rN a base ha hrN w ip regs).mono (fun _ h => h) le_rfl
      (max_le (le_max_left _ _) (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) : _ ≤ K)
    refine (WRuns.seq_true s1 fun r1 ⟨h1v, h1p⟩ h1K => by
      have hr1n : r1 (uL rN) = regs (uL rN) := h1p rN hrN
      have s2 := (wEvalParamExprU_runs rN b (base + 1) hb (by omega) w ip r1).mono
        (fun _ h => h) (by rw [hr1n])
        (max_le h1K (by
          rw [hr1n]
          exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) : _ ≤ K)
      exact WRuns.seq_true s2 fun r2 ⟨h2v, h2p⟩ h2K => by
        have hr2a : r2 (uL ⟨base, by have := a.regNeed_ge_two; omega⟩) = a.eval (regs (uL rN)) := by
          rw [h2p ⟨base, by have := a.regNeed_ge_two; omega⟩ (by dsimp only; omega), h1v]
        have hr2b : r2 (uL ⟨base + 1, by have := b.regNeed_ge_two; omega⟩) = b.eval (regs (uL rN)) := by
          rw [h2v, hr1n]
        exact (wAddU_runs ⟨base, by have := a.regNeed_ge_two; omega⟩
          ⟨base, by have := a.regNeed_ge_two; omega⟩
          ⟨base + 1, by have := b.regNeed_ge_two; omega⟩ w ip r2).mono
          (fun r3 hr3 => ⟨by rw [userUpd_self hr3, hr2a, hr2b]; rfl, fun u hu => by
            rw [userUpd_val_ne hr3 (by dsimp only; omega), h2p u (by omega), h1p u hu]⟩)
          (by rw [hr2a, hr2b])
          (max_le h2K (by
            rw [hr2a, hr2b]
            exact le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_max_right _ _))) : _ ≤ K)).mono
      (fun _ h => h) (by dsimp only [ParamExpr.stepBound]; omega) (by simp only [max_self]; exact le_rfl)
  | .sub a b, base, h, hrN, w, ip, regs => by
    dsimp only
    have ha : base + a.regNeed ≤ U := by dsimp only [ParamExpr.regNeed] at h; omega
    have hb : (base + 1) + b.regNeed ≤ U := by dsimp only [ParamExpr.regNeed] at h; omega
    let K := max (maxRegVal regs) ((ParamExpr.sub a b).peakBound (regs (uL rN)))
    have s1 := (wEvalParamExprU_runs rN a base ha hrN w ip regs).mono (fun _ h => h) le_rfl
      (max_le (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)) : _ ≤ K)
    refine (WRuns.seq_true s1 fun r1 ⟨h1v, h1p⟩ h1K => by
      have hr1n : r1 (uL rN) = regs (uL rN) := h1p rN hrN
      have s2 := (wEvalParamExprU_runs rN b (base + 1) hb (by omega) w ip r1).mono
        (fun _ h => h) (by rw [hr1n])
        (max_le h1K (by rw [hr1n]; exact le_trans (le_max_right _ _) (le_max_right _ _)) : _ ≤ K)
      exact WRuns.seq_true s2 fun r2 ⟨h2v, h2p⟩ h2K => by
        have hr2a : r2 (uL ⟨base, by have := a.regNeed_ge_two; omega⟩) = a.eval (regs (uL rN)) := by
          rw [h2p ⟨base, by have := a.regNeed_ge_two; omega⟩ (by dsimp only; omega), h1v]
        have hr2b : r2 (uL ⟨base + 1, by have := b.regNeed_ge_two; omega⟩) = b.eval (regs (uL rN)) := by
          rw [h2v, hr1n]
        exact (wSubU_runs ⟨base, by have := a.regNeed_ge_two; omega⟩
          ⟨base, by have := a.regNeed_ge_two; omega⟩
          ⟨base + 1, by have := b.regNeed_ge_two; omega⟩ w ip r2).mono
          (fun r3 hr3 => ⟨by rw [userUpd_self hr3, hr2a, hr2b]; rfl, fun u hu => by
            rw [userUpd_val_ne hr3 (by dsimp only; omega), h2p u (by omega), h1p u hu]⟩)
          (by rw [hr2a, hr2b]) h2K).mono
      (fun _ h => h) (by dsimp only [ParamExpr.stepBound]; omega) (by simp only [max_self]; exact le_rfl)
  | .mul a b, base, h, hrN, w, ip, regs => by
    dsimp only
    have ha : base + a.regNeed ≤ U := by dsimp only [ParamExpr.regNeed] at h; omega
    have hb : (base + 1) + b.regNeed ≤ U := by dsimp only [ParamExpr.regNeed] at h; omega
    let K := max (maxRegVal regs) ((ParamExpr.mul a b).peakBound (regs (uL rN)))
    have s1 := (wEvalParamExprU_runs rN a base ha hrN w ip regs).mono (fun _ h => h) le_rfl
      (max_le (le_max_left _ _) (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) : _ ≤ K)
    refine (WRuns.seq_true s1 fun r1 ⟨h1v, h1p⟩ h1K => by
      have hr1n : r1 (uL rN) = regs (uL rN) := h1p rN hrN
      have s2 := (wEvalParamExprU_runs rN b (base + 1) hb (by omega) w ip r1).mono
        (fun _ h => h) (by rw [hr1n])
        (max_le h1K (by
          rw [hr1n]
          exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) : _ ≤ K)
      exact WRuns.seq_true s2 fun r2 ⟨h2v, h2p⟩ h2K => by
        have hr2a : r2 (uL ⟨base, by have := a.regNeed_ge_two; omega⟩) = a.eval (regs (uL rN)) := by
          rw [h2p ⟨base, by have := a.regNeed_ge_two; omega⟩ (by dsimp only; omega), h1v]
        have hr2b : r2 (uL ⟨base + 1, by have := b.regNeed_ge_two; omega⟩) = b.eval (regs (uL rN)) := by
          rw [h2v, hr1n]
        exact (wMulU_runs ⟨base, by have := a.regNeed_ge_two; omega⟩
          ⟨base, by have := a.regNeed_ge_two; omega⟩
          ⟨base + 1, by have := b.regNeed_ge_two; omega⟩ w ip r2).mono
          (fun r3 hr3 => ⟨by rw [userUpd_self hr3, hr2a, hr2b]; rfl, fun u hu => by
            rw [userUpd_val_ne hr3 (by dsimp only; omega), h2p u (by omega), h1p u hu]⟩)
          (by rw [hr2a, hr2b])
          (max_le h2K (by
            rw [hr2a, hr2b]
            exact le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_max_right _ _))) : _ ≤ K)).mono
      (fun _ h => h) (by dsimp only [ParamExpr.stepBound]; omega) (by simp only [max_self]; exact le_rfl)
  | .maxE a b, base, h, hrN, w, ip, regs => by
    dsimp only
    have ha : base + a.regNeed ≤ U := by dsimp only [ParamExpr.regNeed] at h; omega
    have hb : (base + 1) + b.regNeed ≤ U := by dsimp only [ParamExpr.regNeed] at h; omega
    let K := max (maxRegVal regs) ((ParamExpr.maxE a b).peakBound (regs (uL rN)))
    have s1 := (wEvalParamExprU_runs rN a base ha hrN w ip regs).mono (fun _ h => h) le_rfl
      (max_le (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)) : _ ≤ K)
    refine (WRuns.seq_true s1 fun r1 ⟨h1v, h1p⟩ h1K => by
      have hr1n : r1 (uL rN) = regs (uL rN) := h1p rN hrN
      have s2 := (wEvalParamExprU_runs rN b (base + 1) hb (by omega) w ip r1).mono
        (fun _ h => h) (by rw [hr1n])
        (max_le h1K (by rw [hr1n]; exact le_trans (le_max_right _ _) (le_max_right _ _)) : _ ≤ K)
      exact WRuns.seq_true s2 fun r2 ⟨h2v, h2p⟩ h2K => by
        have hr2a : r2 (uL ⟨base, by have := a.regNeed_ge_two; omega⟩) = a.eval (regs (uL rN)) := by
          rw [h2p ⟨base, by have := a.regNeed_ge_two; omega⟩ (by dsimp only; omega), h1v]
        have hr2b : r2 (uL ⟨base + 1, by have := b.regNeed_ge_two; omega⟩) = b.eval (regs (uL rN)) := by
          rw [h2v, hr1n]
        have hif := wIfLtU_runs ⟨base, by have := a.regNeed_ge_two; omega⟩
          ⟨base + 1, by have := b.regNeed_ge_two; omega⟩
          (wCopyU ⟨base, by have := a.regNeed_ge_two; omega⟩ ⟨base + 1, by have := b.regNeed_ge_two; omega⟩)
          .skip w ip r2
          (ok' := true) (ip' := ip)
          (P := fun r' => r' (uL ⟨base, by have := a.regNeed_ge_two; omega⟩) =
            max (a.eval (regs (uL rN))) (b.eval (regs (uL rN))) ∧
            ∀ u : Fin U, u.val < base → r' (uL u) = regs (uL u))
          (S_br := 14 * b.eval (regs (uL rN)) + 10) h2K
          (fun hlt r3 hr3 h3K => by
            have h3b : r3 (uL ⟨base + 1, by have := b.regNeed_ge_two; omega⟩) = b.eval (regs (uL rN)) := by
              rw [hr3, hr2b]
            exact (wCopyU_runs ⟨base, by have := a.regNeed_ge_two; omega⟩
              ⟨base + 1, by have := b.regNeed_ge_two; omega⟩ w ip r3).mono
              (fun r4 hr4 => ⟨by rw [userUpd_self hr4, h3b]; rw [hr2a, hr2b] at hlt; omega,
                fun u hu => by rw [userUpd_val_ne hr4 (by dsimp only; omega), hr3 u, h2p u (by omega), h1p u hu]⟩)
              (by rw [h3b]) h3K)
          (fun hge r3 hr3 h3K =>
            ⟨rfl, fun _ => rfl, fun _ => ⟨by dsimp only [WProg.eval]; rw [hr3, hr2a]; rw [hr2a, hr2b] at hge; omega,
              fun u hu => by dsimp only [WProg.eval]; rw [hr3 u, h2p u (by omega), h1p u hu]⟩,
              by simp [WProg.eval], by simpa [WProg.eval] using h3K⟩)
        exact hif.mono (fun _ h => h) (by rw [hr2a, hr2b]) le_rfl).mono
      (fun _ h => h) (by dsimp only [ParamExpr.stepBound]; omega) (by simp only [max_self]; exact le_rfl)
  | .powE a b, base, h, hrN, w, ip, regs => by
    dsimp only
    have ha : base + a.regNeed ≤ U := by dsimp only [ParamExpr.regNeed] at h; omega
    have hb : (base + 1) + b.regNeed ≤ U := by dsimp only [ParamExpr.regNeed] at h; omega
    have h2 : base + 2 < U := by dsimp only [ParamExpr.regNeed] at h; omega
    have h3 : base + 3 < U := by dsimp only [ParamExpr.regNeed] at h; omega
    let K := max (maxRegVal regs) ((ParamExpr.powE a b).peakBound (regs (uL rN)))
    have s1 := (wEvalParamExprU_runs rN a base ha hrN w ip regs).mono (fun _ h => h) le_rfl
      (max_le (le_max_left _ _) (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) : _ ≤ K)
    refine (WRuns.seq_true s1 fun r1 ⟨h1v, h1p⟩ h1K => by
      have hr1n : r1 (uL rN) = regs (uL rN) := h1p rN hrN
      have s2 := (wEvalParamExprU_runs rN b (base + 1) hb (by omega) w ip r1).mono
        (fun _ h => h) (by rw [hr1n])
        (max_le h1K (by
          rw [hr1n]
          exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) : _ ≤ K)
      exact WRuns.seq_true s2 fun r2 ⟨h2v, h2p⟩ h2K => by
        have hr2a : r2 (uL ⟨base, by omega⟩) = a.eval (regs (uL rN)) := by
          rw [h2p ⟨base, by omega⟩ (by dsimp only; omega), h1v]
        have hr2b : r2 (uL ⟨base + 1, by omega⟩) = b.eval (regs (uL rN)) := by rw [h2v, hr1n]
        have s3 := (wCopyU_runs ⟨base + 2, h2⟩ ⟨base, by omega⟩ w ip r2).mono
          (fun _ h => h) (by rw [hr2a]) h2K
        exact WRuns.seq_true s3 fun r3 hr3 h3K => by
          have hr3a : r3 (uL ⟨base + 2, h2⟩) = a.eval (regs (uL rN)) := by rw [userUpd_self hr3, hr2a]
          have hr3b : r3 (uL ⟨base + 1, by omega⟩) = b.eval (regs (uL rN)) := by
            rw [userUpd_val_ne hr3 (by dsimp only; omega), hr2b]
          exact (wPowU_runs
            (Fin.ne_of_val_ne (by dsimp only; omega))
            (Fin.ne_of_val_ne (by dsimp only; omega))
            (Fin.ne_of_val_ne (by dsimp only; omega))
            (Fin.ne_of_val_ne (by dsimp only; omega))
            w ip r3).mono
            (fun r4 hr4 => ⟨by
                have := hr4 ⟨base, by omega⟩ (Fin.ne_of_val_ne (by dsimp only; omega))
                simpa [hr3a, hr3b, ParamExpr.eval] using this,
              fun u hu => by
                have := hr4 u (Fin.ne_of_val_ne (by omega : u.val ≠ base + 3))
                have hne : u ≠ ⟨base, by omega⟩ := Fin.ne_of_val_ne (by dsimp only; omega)
                simp only [hne, ↓reduceIte] at this
                rw [this, userUpd_val_ne hr3 (by dsimp only; omega), h2p u (by omega), h1p u hu]⟩)
            (by rw [hr3a, hr3b])
            (max_le h3K (by rw [hr3a, hr3b]; exact le_trans (le_max_right _ _) (le_max_right _ _)) : _ ≤ K)).mono
      (fun _ h => h) (by dsimp only [ParamExpr.stepBound]; omega) (by simp only [max_self]; exact le_rfl)

private def seqAmplifyLoop (V : ClockedPublicCoinIPVerifier) :
    ℕ → WProg (V.numRegs + 5 + V.roundsExpr.regNeed + 12)
  | 0 => .skip
  | s + 1 =>
    let U' := V.numRegs + 5 + V.roundsExpr.regNeed
    let rN : Fin U' := ⟨0, by have := V.numRegs_ge; omega⟩
    let rCopy : Fin U' := ⟨1, by have := V.numRegs_ge; omega⟩
    let rCopies : Fin U' := ⟨2, by have := V.numRegs_ge; omega⟩
    let rOff : Fin U' := ⟨3, by have := V.numRegs_ge; omega⟩
    let rSN : Fin U' := ⟨V.numRegs, by omega⟩
    let rSC : Fin U' := ⟨V.numRegs + 1, by omega⟩
    let rSCs : Fin U' := ⟨V.numRegs + 2, by omega⟩
    let rCurOff : Fin U' := ⟨V.numRegs + 4, by omega⟩
    let rDelta : Fin U' := ⟨V.numRegs + 5, by have := V.roundsExpr.regNeed_ge_two; omega⟩
    let lifted := V.body.mapReg (liftUserReg (U' := U') (by omega))
    seqAmplifyLoop V s ;;
    wCopyU rN rSN ;;
    wCopyU rCopy rSC ;;
    wCopyU rCopies rSCs ;;
    wCopyU rOff rCurOff ;;
    wZeroUserRange 4 (V.numRegs - 4) (by have := V.numRegs_ge; omega) ;;
    wZeroScratch ;;
    lifted ;;
    wAddU rCurOff rCurOff rDelta

/-- Unrolled `k`-copy sequential amplification body (`k ≥ 1`): saves `(rN, rCopy, rCopies,
rRoundOff)` into untouched registers `V.numRegs .. V.numRegs + 3`, evaluates `V.roundsExpr` into
`rDelta := V.numRegs + 5`, and runs `k` sequential copies advancing `rCurOff` (`V.numRegs + 4`) by
`rDelta` each iteration. -/
def seqAmplifyBody (V : ClockedPublicCoinIPVerifier) (k : ℕ) :
    WProg (V.numRegs + 5 + V.roundsExpr.regNeed + 12) :=
  let U' := V.numRegs + 5 + V.roundsExpr.regNeed
  let rN : Fin U' := ⟨0, by have := V.numRegs_ge; omega⟩
  let rCopy : Fin U' := ⟨1, by have := V.numRegs_ge; omega⟩
  let rCopies : Fin U' := ⟨2, by have := V.numRegs_ge; omega⟩
  let rOff : Fin U' := ⟨3, by have := V.numRegs_ge; omega⟩
  let rSN : Fin U' := ⟨V.numRegs, by omega⟩
  let rSC : Fin U' := ⟨V.numRegs + 1, by omega⟩
  let rSCs : Fin U' := ⟨V.numRegs + 2, by omega⟩
  let rSOff : Fin U' := ⟨V.numRegs + 3, by omega⟩
  let rCurOff : Fin U' := ⟨V.numRegs + 4, by omega⟩
  (wCopyU rSN rN ;;
    wCopyU rSC rCopy ;;
    wCopyU rSCs rCopies ;;
    wCopyU rSOff rOff ;;
    wCopyU rCurOff rSOff ;;
    wEvalParamExprU rSN V.roundsExpr (V.numRegs + 5) (by omega)) ;;
  seqAmplifyLoop V k

/-- **`k`-Fold Sequential-Amplified Clocked Verifier (`seqAmplifyVerifier V k`):**
Multiplies `rounds` by `k`, preserves `msgCard` and `coinCard`, and runs `k` sequential copies
inside `seqAmplifyBody V k`. -/
def seqAmplifyVerifier (V : ClockedPublicCoinIPVerifier) (k : ℕ) : ClockedPublicCoinIPVerifier where
  numRegs := V.numRegs + 5 + V.roundsExpr.regNeed
  numRegs_ge := by have := V.numRegs_ge; omega
  roundsExpr := .mul (.const k) V.roundsExpr
  msgBaseExpr := V.msgBaseExpr
  msgChunksExpr := V.msgChunksExpr
  coinBaseExpr := V.coinBaseExpr
  coinChunksExpr := V.coinChunksExpr
  body := seqAmplifyBody V k

private theorem seqAmplifyBody_wf (V : ClockedPublicCoinIPVerifier) (hWF : V.body.WF = true)
    (k : ℕ) : (seqAmplifyBody V k).WF = true := by
  have hloop : ∀ s, (seqAmplifyLoop V s).WF = true := by
    intro s; induction s with
    | zero => rfl
    | succ s ih =>
      simp [seqAmplifyLoop, WProg.WF, ih, wCopyU_wf, wZeroUserRange_wf, wZeroScratch_wf,
        WProg.mapReg_wf (liftUserReg_injective _), hWF, wAddU_wf]
  simp [seqAmplifyBody, WProg.WF, wCopyU_wf, wEvalParamExprU_wf, hloop]

private theorem parRepeatPred_iff_forall {M C r : ℕ} (hM : 0 < M) (hC : 0 < C)
    (f : (Fin r → Fin M) → (Fin r → Fin C) → Bool) :
    ∀ (k : ℕ) (ms : Fin r → Fin (M ^ k)) (cs : Fin r → Fin (C ^ k)),
      parRepeatPred hM hC f k ms cs = true ↔
        ∀ j : Fin k, f
          (fun i => ⟨digitAt M (ms i).val (k - 1 - j.val), digitAt_lt hM _ _⟩)
          (fun i => ⟨digitAt C (cs i).val (k - 1 - j.val), digitAt_lt hC _ _⟩) = true
  | 0, _, _ => by simp [parRepeatPred]
  | k + 1, ms, cs => by
    simp only [parRepeatPred, PNP.FL93PublicCoinInteractiveCore.parPred, Bool.and_eq_true]
    rw [parRepeatPred_iff_forall hM hC f k]
    constructor
    · rintro ⟨h1, h2⟩ j
      cases j using Fin.lastCases with
      | last =>
        simpa [digitAt, pow_zero, Nat.div_one, Nat.sub_self] using h2
      | cast j' =>
        have hsub : k + 1 - 1 - j'.val = (k - 1 - j'.val) + 1 := by have := j'.isLt; omega
        have hstep := h1 j'
        have hdM : ∀ i : Fin r,
            digitAt M ((ms i).val / M) (k - 1 - j'.val) = digitAt M (ms i).val (k + 1 - 1 - j'.val) := by
          intro i; simp only [digitAt, hsub, pow_succ', Nat.div_div_eq_div_mul]
        have hdC : ∀ i : Fin r,
            digitAt C ((cs i).val / C) (k - 1 - j'.val) = digitAt C (cs i).val (k + 1 - 1 - j'.val) := by
          intro i; simp only [digitAt, hsub, pow_succ', Nat.div_div_eq_div_mul]
        simpa [hdM, hdC] using hstep
    · intro hall
      refine ⟨fun j' => ?_, ?_⟩
      · have hsub : k + 1 - 1 - j'.val = (k - 1 - j'.val) + 1 := by have := j'.isLt; omega
        have hdM : ∀ i : Fin r,
            digitAt M ((ms i).val / M) (k - 1 - j'.val) = digitAt M (ms i).val (k + 1 - 1 - j'.val) := by
          intro i; simp only [digitAt, hsub, pow_succ', Nat.div_div_eq_div_mul]
        have hdC : ∀ i : Fin r,
            digitAt C ((cs i).val / C) (k - 1 - j'.val) = digitAt C (cs i).val (k + 1 - 1 - j'.val) := by
          intro i; simp only [digitAt, hsub, pow_succ', Nat.div_div_eq_div_mul]
        simpa [hdM, hdC] using hall j'.castSucc
      · simpa [digitAt, pow_zero, Nat.div_one, Nat.sub_self] using hall (Fin.last k)

private theorem seqRepeatPred_iff_forall {M C r : ℕ}
    (f : (Fin r → Fin M) → (Fin r → Fin C) → Bool) :
    ∀ (k : ℕ) (ms : Fin (k * r) → Fin M) (cs : Fin (k * r) → Fin C),
      seqRepeatPred f k ms cs = true ↔
        ∀ s : Fin k, f
          (fun i => ms ⟨s.val * r + i.val, by
            have h1 : (s.val + 1) * r ≤ k * r := Nat.mul_le_mul_right r s.isLt
            rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩)
          (fun i => cs ⟨s.val * r + i.val, by
            have h1 : (s.val + 1) * r ≤ k * r := Nat.mul_le_mul_right r s.isLt
            rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩) = true
  | 0, _, _ => by simp [seqRepeatPred]
  | k + 1, ms, cs => by
    simp only [seqRepeatPred, PNP.FL93PublicCoinInteractiveCore.seqPred, Bool.and_eq_true]
    rw [seqRepeatPred_iff_forall f k]
    have hmul : (k + 1) * r = k * r + r := by ring
    have hSuf : ∀ {α : Type} (v : Fin ((k + 1) * r) → α),
        PNP.FL93PublicCoinInteractiveCore.suffixVec (v ∘ Fin.cast hmul.symm) =
          fun i : Fin r => v ⟨k * r + i.val, by have := i.isLt; omega⟩ :=
      fun v => funext fun i => congrArg v (Fin.ext (by
        simp [PNP.FL93PublicCoinInteractiveCore.suffixVec]))
    have hPre : ∀ {α : Type} (v : Fin ((k + 1) * r) → α) (s' : Fin k),
        (fun i : Fin r => PNP.FL93PublicCoinInteractiveCore.prefixVec (v ∘ Fin.cast hmul.symm)
            ⟨s'.val * r + i.val, by
              have h1 : (s'.val + 1) * r ≤ k * r := Nat.mul_le_mul_right r s'.isLt
              have := i.isLt
              rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩) =
          (fun i : Fin r => v ⟨s'.val * r + i.val, by
            have h1 : (s'.val + 1) * r ≤ (k + 1) * r :=
              Nat.mul_le_mul_right r (Nat.lt_succ_of_lt s'.isLt)
            have := i.isLt
            rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩) :=
      fun v s' => funext fun i => congrArg v (Fin.ext (by
        simp [PNP.FL93PublicCoinInteractiveCore.prefixVec]))
    rw [hSuf ms, hSuf cs]
    constructor
    · rintro ⟨h1, h2⟩ s
      cases s using Fin.lastCases with
      | last => exact h2
      | cast s' =>
        have hs' := h1 s'
        rw [hPre ms s', hPre cs s'] at hs'
        exact hs'
    · intro hall
      refine ⟨fun s' => ?_, hall (Fin.last k)⟩
      rw [hPre ms s', hPre cs s']
      exact hall s'.castSucc

/-- Helper: `extractCopyFin` for `k` copies matches radix-`(base ^ chunks)` digit extraction up to
the canonical `Fin (base ^ (k * chunks)) ≃ Fin ((base ^ chunks) ^ k)` order-reversing bijection. -/
private def parCardEquiv (base chunks k : ℕ) (hb : 0 < base) :
    Fin (base ^ (k * chunks)) ≃ Fin ((base ^ chunks) ^ k) :=
  let hB : 0 < base ^ chunks := Nat.pow_pos hb
  { toFun v := (radixFinEquiv (base ^ chunks) k hB).symm fun j =>
      extractCopyFin hb k (k - 1 - j.val) (by have := j.isLt; omega) v
    invFun u := (radixFinEquiv base (k * chunks) hb).symm fun idx =>
      let j := idx.val / chunks
      let r := idx.val % chunks
      have hcpos : 0 < chunks := by
        by_contra h0; have hcz : chunks = 0 := by omega
        subst hcz; have hlt := idx.isLt; simp at hlt
      have hj : j < k := Nat.div_lt_of_lt_mul (Nat.mul_comm k chunks ▸ idx.isLt)
      have hr : r < chunks := Nat.mod_lt _ hcpos
      radixFinEquiv base chunks hb
        (radixFinEquiv (base ^ chunks) k hB u
          ⟨k - 1 - j, Nat.lt_of_le_of_lt (Nat.sub_le (k - 1) j)
            (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hj) Nat.zero_lt_one)⟩) ⟨r, hr⟩
    left_inv v := by
      apply (radixFinEquiv base (k * chunks) hb).injective
      funext idx; apply Fin.ext
      have hcpos : 0 < chunks := by
        by_contra h0; have hcz : chunks = 0 := by omega
        subst hcz; have hlt := idx.isLt; simp at hlt
      have hj : idx.val / chunks < k := Nat.div_lt_of_lt_mul (Nat.mul_comm k chunks ▸ idx.isLt)
      have hsub : k - 1 - (k - 1 - idx.val / chunks) = idx.val / chunks :=
        Nat.sub_sub_self (Nat.le_sub_one_of_lt hj)
      simp only [Equiv.apply_symm_apply, radixFinEquiv, Equiv.coe_fn_mk]
      rw [show idx.val % chunks = (⟨idx.val % chunks, Nat.mod_lt _ hcpos⟩ : Fin chunks).val from rfl,
        digitAt_extractCopyFin, hsub]
      congr 1; rw [Nat.mul_comm]; exact Nat.div_add_mod idx.val chunks
    right_inv u := by
      apply (radixFinEquiv (base ^ chunks) k hB).injective
      funext j
      apply (radixFinEquiv base chunks hb).injective
      funext r; apply Fin.ext
      have hidx_lt : (k - 1 - j.val) * chunks + r.val < k * chunks := by
        have hle : (k - 1 - j.val + 1) * chunks ≤ k * chunks :=
          Nat.mul_le_mul_right chunks (by have := j.isLt; omega)
        rw [Nat.add_mul, Nat.one_mul] at hle; have := r.isLt; omega
      simp only [Equiv.apply_symm_apply, radixFinEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      rw [digitAt_packDigits hB k, digitAt_extractCopyFin,
        show (k - 1 - j.val) * chunks + r.val = (⟨(k - 1 - j.val) * chunks + r.val, hidx_lt⟩ : Fin (k * chunks)).val
          from rfl,
        digitAt_packDigits hb (k * chunks)]
      have hdiv : ((k - 1 - j.val) * chunks + r.val) / chunks = k - 1 - j.val := by
        rw [Nat.mul_comm, Nat.mul_add_div (Nat.pos_of_ne_zero (by have := r.isLt; omega)),
          Nat.div_eq_of_lt r.isLt, Nat.add_zero]
      have hmod : ((k - 1 - j.val) * chunks + r.val) % chunks = r.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      have hsub : k - 1 - (k - 1 - j.val) = j.val := Nat.sub_sub_self (Nat.le_sub_one_of_lt j.isLt)
      simp only [radixFinEquiv, Equiv.coe_fn_mk, hdiv, hmod, hsub] }

private theorem digitAt_parCardEquiv {base chunks k : ℕ} (hb : 0 < base)
    (v : Fin (base ^ (k * chunks))) (j : ℕ) (hj : j < k) :
    digitAt (base ^ chunks) (parCardEquiv base chunks k hb v).val (k - 1 - j) =
      (extractCopyFin hb k j hj v).val := by
  have hB : 0 < base ^ chunks := Nat.pow_pos hb
  have h1 : parCardEquiv base chunks k hb v =
      (radixFinEquiv (base ^ chunks) k hB).symm (fun idx =>
        extractCopyFin hb k (k - 1 - idx.val) (by have := idx.isLt; omega) v) := rfl
  have hr : radixFinEquiv (base ^ chunks) k hB (parCardEquiv base chunks k hb v)
      ⟨k - 1 - j, by omega⟩ =
      extractCopyFin hb k (k - 1 - (k - 1 - j)) (by omega) v := by
    rw [h1, Equiv.apply_symm_apply]
  have hv : digitAt (base ^ chunks) (parCardEquiv base chunks k hb v).val (k - 1 - j) =
      (extractCopyFin hb k (k - 1 - (k - 1 - j)) (by omega) v).val := congrArg Fin.val hr
  have hExt : ∀ (a b : ℕ) (ha : a < k) (hb' : b < k), a = b →
      (extractCopyFin hb k a ha v).val = (extractCopyFin hb k b hb' v).val := by
    rintro a _ ha _ rfl; rfl
  exact hv.trans (hExt _ _ _ _ (Nat.sub_sub_self (Nat.le_sub_one_of_lt hj)))

private theorem abi_regs_of_setup {U U' : ℕ} (hU : 4 ≤ U) (hle : U ≤ U')
    (n c C off : ℕ) (rg : Fin (U' + 12) → ℕ)
    (h0 : rg (uL ⟨0, by omega⟩) = n)
    (h1 : rg (uL ⟨1, by omega⟩) = c)
    (h2 : rg (uL ⟨2, by omega⟩) = C)
    (h3 : rg (uL ⟨3, by omega⟩) = off)
    (hmid : ∀ i : Fin U', 4 ≤ i.val → i.val < U → rg (uL i) = 0)
    (hscr : ∀ s : Fin 12, rg (sL s) = 0) :
    rg ∘ liftUserReg hle = initABIRegs U hU n c C off := by
  funext r; simp only [Function.comp_apply]; unfold liftUserReg
  split_ifs with hrU
  · have hcases : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ 4 ≤ r.val := by omega
    rcases hcases with hrv | hrv | hrv | hrv | hrv
    · have hr : r = uL ⟨0, by omega⟩ := Fin.ext (by simp [uL, hrv])
      have hidx : (⟨r.val, by omega⟩ : Fin U') = ⟨0, by omega⟩ := Fin.ext hrv
      rw [hidx, hr]; simpa [initABIRegs] using h0
    · have hr : r = uL ⟨1, by omega⟩ := Fin.ext (by simp [uL, hrv])
      have hidx : (⟨r.val, by omega⟩ : Fin U') = ⟨1, by omega⟩ := Fin.ext hrv
      rw [hidx, hr, initABIRegs_1]; exact h1
    · have hr : r = uL ⟨2, by omega⟩ := Fin.ext (by simp [uL, hrv])
      have hidx : (⟨r.val, by omega⟩ : Fin U') = ⟨2, by omega⟩ := Fin.ext hrv
      rw [hidx, hr, initABIRegs_2]; exact h2
    · have hr : r = uL ⟨3, by omega⟩ := Fin.ext (by simp [uL, hrv])
      have hidx : (⟨r.val, by omega⟩ : Fin U') = ⟨3, by omega⟩ := Fin.ext hrv
      rw [hidx, hr, initABIRegs_3]; exact h3
    · rw [hmid ⟨r.val, by omega⟩ (by dsimp only; omega) hrU]
      unfold initABIRegs
      have hne : ∀ a (ha : a < U), a < 4 → r ≠ uL ⟨a, ha⟩ := fun a ha hlt heq => by
        have := congrArg Fin.val heq; simp [uL] at this; omega
      simp [hne 0 _ (by omega), hne 1 _ (by omega), hne 2 _ (by omega), hne 3 _ (by omega)]
  · rw [hscr]
    unfold initABIRegs
    have hne : ∀ a (ha : a < U), r ≠ uL ⟨a, ha⟩ := fun a ha heq => by
      have := congrArg Fin.val heq; simp [uL] at this; omega
    simp [hne 0 _, hne 1 _, hne 2 _, hne 3 _]

private theorem parAmplifyBody_eval_spec (V : ClockedPublicCoinIPVerifier)
    {T S : ℕ → ℕ} (hRuns : V.RunsWithin T S) (k : ℕ) (hk : 1 ≤ k) :
    let V' := parAmplifyVerifier V k
    ∃ S₀ : ℕ → ℕ, (∀ n, 2 ≤ S₀ n ∧ S₀ n ≤ S n) ∧
    (∀ n, V.roundsExpr.peakBound n ≤ 2 ^ (S₀ n - 1) ∧ V.roundsExpr.stepBound n ≤ T n + 1) ∧
    ∀ (x : Word) (hMB : 0 < V.msgBase x.length) (hCB : 0 < V.coinBase x.length)
      (C c R_tot off : ℕ) (_hC : 1 ≤ C) (hc : c < C) (hoff : off + V.rounds x.length ≤ R_tot)
      (MS : Fin R_tot → Fin (V.msgBase x.length ^ (C * (k * V.msgChunks x.length))))
      (CS : Fin R_tot → Fin (V.coinBase x.length ^ (C * (k * V.coinChunks x.length)))),
      let w := encInputPrefix x ++
        encIPTranscript R_tot (V.msgBase x.length) (C * (k * V.msgChunks x.length))
          (V.coinBase x.length) (C * (k * V.coinChunks x.length)) MS CS
      let ms : Fin (V.rounds x.length) → Fin (V'.msgCard x.length) :=
        fun i => extractCopyFin hMB C c hc (MS ⟨off + i.val, by omega⟩)
      let cs : Fin (V.rounds x.length) → Fin (V'.coinCard x.length) :=
        fun i => extractCopyFin hCB C c hc (CS ⟨off + i.val, by omega⟩)
      let res := V'.body.eval w (2 * x.length + 3)
        (initABIRegs V'.numRegs V'.numRegs_ge x.length c C off)
      let wantOk := (List.range k).all fun j =>
        if hj : j < k then
          V.decideAt x (fun i => extractCopyFin hMB k j hj (ms i))
            (fun i => extractCopyFin hCB k j hj (cs i))
        else true
      res.ok = wantOk ∧
      (res.ok = true → res.inPos = 2 * x.length + 3) ∧
      res.peak ≤ 2 ^ (S₀ x.length - 1) * (C * k * (R_tot + 1) + 1) + w.length + C * k + x.length + off + 10 ∧
      res.steps ≤ (k + 1) * ((T x.length + 1) * (C * k * (R_tot + 1) + w.length + 2) ^ 2 +
        120 * (C * k + x.length + off + V.numRegs + 20) ^ 2) := by
  intro V'
  obtain ⟨hWF, _, S₀, hS₀, hRE, hGen, _⟩ := hRuns
  refine ⟨S₀, hS₀, hRE, fun x hMB hCB C c R_tot off hC hc hoff MS CS => ?_⟩
  intro w ms cs res wantOk
  let U' := V.numRegs + 7
  let rN : Fin U' := ⟨0, by have := V.numRegs_ge; omega⟩
  let rCopy : Fin U' := ⟨1, by have := V.numRegs_ge; omega⟩
  let rCopies : Fin U' := ⟨2, by have := V.numRegs_ge; omega⟩
  let rOff : Fin U' := ⟨3, by have := V.numRegs_ge; omega⟩
  let rSN : Fin U' := ⟨V.numRegs, by omega⟩
  let rSC : Fin U' := ⟨V.numRegs + 1, by omega⟩
  let rSCs : Fin U' := ⟨V.numRegs + 2, by omega⟩
  let rSOff : Fin U' := ⟨V.numRegs + 3, by omega⟩
  let rK : Fin U' := ⟨V.numRegs + 4, by omega⟩
  let rBase : Fin U' := ⟨V.numRegs + 5, by omega⟩
  let rNewCs : Fin U' := ⟨V.numRegs + 6, by omega⟩
  let w' := encInputPrefix x ++
    encIPTranscript R_tot (V.msgBase x.length) ((C * k) * V.msgChunks x.length)
      (V.coinBase x.length) ((C * k) * V.coinChunks x.length)
      (fun i => (MS i).cast (by rw [mul_assoc]))
      (fun i => (CS i).cast (by rw [mul_assoc]))
  have hwEq : w = w' := by
    dsimp only [w, w']; congr 1
    unfold encIPTranscript; congr 1; funext i
    rw [encodeDigits_cast (mul_assoc C k _).symm (MS i),
      encodeDigits_cast (mul_assoc C k _).symm (CS i)]
  have hk_le : k ≤ C * k := Nat.le_mul_of_pos_left _ hC
  have hck_le : c * k ≤ C * k := Nat.mul_le_mul_right k (le_of_lt hc)
  have hC_le : C ≤ C * k := Nat.le_mul_of_pos_right _ hk
  have hc_le : c ≤ C * k := le_trans (le_of_lt hc) hC_le
  let K := 2 ^ (S₀ x.length - 1) * (C * k * (R_tot + 1) + 1) + w.length + C * k + x.length + off + 10
  let stepOne := (T x.length + 1) * (C * k * (R_tot + 1) + w.length + 2) ^ 2 +
    100 * (C * k + x.length + off + V.numRegs + 20)
  let r0 := initABIRegs U' V'.numRegs_ge x.length c C off
  have hmax0 : maxRegVal r0 ≤ K := by
    rw [maxRegVal_le_iff]; intro r; unfold r0 initABIRegs; split_ifs <;> omega
  have h0_n : r0 (uL rN) = x.length := initABIRegs_0 V'.numRegs_ge x.length c C off
  have h0_c : r0 (uL rCopy) = c := initABIRegs_1 V'.numRegs_ge x.length c C off
  have h0_C : r0 (uL rCopies) = C := initABIRegs_2 V'.numRegs_ge x.length c C off
  have h0_off : r0 (uL rOff) = off := initABIRegs_3 V'.numRegs_ge x.length c C off
  let SavedInv (rg : Fin (U' + 12) → ℕ) : Prop :=
    rg (uL rSN) = x.length ∧ rg (uL rSOff) = off ∧
    rg (uL rBase) = c * k ∧ rg (uL rNewCs) = C * k
  have hpre : WRuns (wCopyU rSN rN ;; wCopyU rSC rCopy ;; wCopyU rSCs rCopies ;;
      wCopyU rSOff rOff ;; wConstU rK k ;; wMulU rBase rSC rK ;; wMulU rNewCs rSCs rK)
      w (2 * x.length + 3) r0 true (2 * x.length + 3) SavedInv
      (80 * (C * k + x.length + off + V.numRegs + 20) ^ 2) K := by
    have hVge := V.numRegs_ge
    have s1 := (wCopyU_runs rSN rN w (2 * x.length + 3) r0).mono (fun _ h => h) (by rw [h0_n]) hmax0
    refine (WRuns.seq_true s1 fun r1 hr1 h1K => by
      have h1c : r1 (uL rCopy) = c := by rw [userUpd_val_ne hr1 (by dsimp only [rCopy, rSN]; omega), h0_c]
      have s2 := (wCopyU_runs rSC rCopy w (2 * x.length + 3) r1).mono (fun _ h => h) (by rw [h1c]) h1K
      exact WRuns.seq_true s2 fun r2 hr2 h2K => by
        have h2C : r2 (uL rCopies) = C := by
          rw [userUpd_val_ne hr2 (by dsimp only [rCopies, rSC]; omega),
            userUpd_val_ne hr1 (by dsimp only [rCopies, rSN]; omega), h0_C]
        have s3 := (wCopyU_runs rSCs rCopies w (2 * x.length + 3) r2).mono (fun _ h => h) (by rw [h2C]) h2K
        exact WRuns.seq_true s3 fun r3 hr3 h3K => by
          have h3o : r3 (uL rOff) = off := by
            rw [userUpd_val_ne hr3 (by dsimp only [rOff, rSCs]; omega),
              userUpd_val_ne hr2 (by dsimp only [rOff, rSC]; omega),
              userUpd_val_ne hr1 (by dsimp only [rOff, rSN]; omega), h0_off]
          have s4 := (wCopyU_runs rSOff rOff w (2 * x.length + 3) r3).mono (fun _ h => h) (by rw [h3o]) h3K
          exact WRuns.seq_true s4 fun r4 hr4 h4K => by
            have s5 := (wConstU_runs rK k w (2 * x.length + 3) r4).mono (fun _ h => h) le_rfl (max_le h4K (by omega))
            exact WRuns.seq_true s5 fun r5 hr5 h5K => by
              have h5sc : r5 (uL rSC) = c := by
                rw [userUpd_val_ne hr5 (by dsimp only [rSC, rK]; omega),
                  userUpd_val_ne hr4 (by dsimp only [rSC, rSOff]; omega),
                  userUpd_val_ne hr3 (by dsimp only [rSC, rSCs]; omega), userUpd_self hr2, h1c]
              have h5k : r5 (uL rK) = k := userUpd_self hr5
              have s6 := (wMulU_runs rBase rSC rK w (2 * x.length + 3) r5).mono (fun _ h => h)
                (by rw [h5sc, h5k]) (max_le h5K (by rw [h5sc, h5k]; omega))
              exact WRuns.seq_true s6 fun r6 hr6 h6K => by
                have h6sC : r6 (uL rSCs) = C := by
                  rw [userUpd_val_ne hr6 (by dsimp only [rSCs, rBase]; omega),
                    userUpd_val_ne hr5 (by dsimp only [rSCs, rK]; omega),
                    userUpd_val_ne hr4 (by dsimp only [rSCs, rSOff]; omega), userUpd_self hr3, h2C]
                have h6k : r6 (uL rK) = k := by rw [userUpd_val_ne hr6 (by dsimp only [rK, rBase]; omega), h5k]
                exact (wMulU_runs rNewCs rSCs rK w (2 * x.length + 3) r6).mono
                  (fun r7 hr7 => ⟨by
                      rw [userUpd_val_ne hr7 (by dsimp only [rSN, rNewCs]; omega),
                        userUpd_val_ne hr6 (by dsimp only [rSN, rBase]; omega),
                        userUpd_val_ne hr5 (by dsimp only [rSN, rK]; omega),
                        userUpd_val_ne hr4 (by dsimp only [rSN, rSOff]; omega),
                        userUpd_val_ne hr3 (by dsimp only [rSN, rSCs]; omega),
                        userUpd_val_ne hr2 (by dsimp only [rSN, rSC]; omega), userUpd_self hr1, h0_n],
                    by rw [userUpd_val_ne hr7 (by dsimp only [rSOff, rNewCs]; omega),
                        userUpd_val_ne hr6 (by dsimp only [rSOff, rBase]; omega),
                        userUpd_val_ne hr5 (by dsimp only [rSOff, rK]; omega), userUpd_self hr4, h3o],
                    by rw [userUpd_val_ne hr7 (by dsimp only [rBase, rNewCs]; omega), userUpd_self hr6, h5sc, h5k],
                    by rw [userUpd_self hr7, h6sC, h6k]⟩)
                  (by rw [h6sC, h6k]) (max_le h6K (by rw [h6sC, h6k]; omega))).mono
      (fun _ h => h)
      (by nlinarith only [hk, hC, hc, hVge, hk_le, hck_le, hC_le, hc_le])
      (by simp only [max_self]; exact le_rfl)
  have hloop : ∀ (m : ℕ) (hm : m ≤ k) (rg : Fin (U' + 12) → ℕ),
      SavedInv rg → maxRegVal rg ≤ K →
      let okM := (List.range m).all fun j =>
        if hj : j < k then
          V.decideAt x (fun i => extractCopyFin hMB k j hj (ms i))
            (fun i => extractCopyFin hCB k j hj (cs i))
        else true
      WRuns (parAmplifyLoop V m) w (2 * x.length + 3) rg okM (2 * x.length + 3)
        SavedInv (m * stepOne) K := by
    intro m; induction m with
    | zero =>
      intro _ rg hrg hrgK
      exact ⟨rfl, fun _ => rfl, fun _ => hrg, by simp [parAmplifyLoop, WProg.eval],
        by simpa [parAmplifyLoop, WProg.eval] using hrgK⟩
    | succ m ih =>
      intro hm rg hrg hrgK
      have hmlt : m < k := hm
      have hprev := ih (by omega) rg hrg hrgK
      have hrange : (List.range (m + 1)).all (fun j =>
          if hj : j < k then V.decideAt x (fun i => extractCopyFin hMB k j hj (ms i))
            (fun i => extractCopyFin hCB k j hj (cs i)) else true) =
        (((List.range m).all fun j =>
          if hj : j < k then V.decideAt x (fun i => extractCopyFin hMB k j hj (ms i))
            (fun i => extractCopyFin hCB k j hj (cs i)) else true) &&
        V.decideAt x (fun i => extractCopyFin hMB k m hmlt (ms i))
          (fun i => extractCopyFin hCB k m hmlt (cs i))) := by
        rw [List.range_succ, List.all_append]; simp [hmlt]
      rw [hrange]
      refine (WRuns.seq_bool hprev (S₂ := stepOne) fun _ r1 hr1 h1K => ?_).mono
        (fun _ h => h) (Nat.le_of_eq (Nat.succ_mul m stepOne).symm) le_rfl
      have sN := (wCopyU_runs rN rSN w (2 * x.length + 3) r1).mono (fun _ h => h) (by rw [hr1.1]) h1K
      refine WRuns.seq_sub sN (by dsimp only [stepOne]; omega) fun r2 hr2 h2K => ?_
      have sK := (wConstU_runs rK m w (2 * x.length + 3) r2).mono (fun _ h => h) le_rfl
        (max_le h2K (by omega))
      refine WRuns.seq_sub sK (by dsimp only [stepOne]; omega) fun r3 hr3 h3K => ?_
      have hVge := V.numRegs_ge
      have h3b : r3 (uL rBase) = c * k := by
        rw [userUpd_val_ne hr3 (by dsimp only [rBase, rK]; omega),
          userUpd_val_ne hr2 (by dsimp only [rBase, rN]; omega), hr1.2.2.1]
      have h3k : r3 (uL rK) = m := userUpd_self hr3
      have hckm_lt : c * k + m < C * k := by
        have : (c + 1) * k ≤ C * k := Nat.mul_le_mul_right k hc
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      have sAdd := (wAddU_runs rCopy rBase rK w (2 * x.length + 3) r3).mono (fun _ h => h)
        (by rw [h3b, h3k]) (max_le h3K (by rw [h3b, h3k]; omega))
      refine WRuns.seq_sub sAdd (by dsimp only [stepOne]; omega) fun r4 hr4 h4K => ?_
      have h4Cs : r4 (uL rNewCs) = C * k := by
        rw [userUpd_val_ne hr4 (by dsimp only [rNewCs, rCopy]; omega),
          userUpd_val_ne hr3 (by dsimp only [rNewCs, rK]; omega),
          userUpd_val_ne hr2 (by dsimp only [rNewCs, rN]; omega), hr1.2.2.2]
      have sCs := (wCopyU_runs rCopies rNewCs w (2 * x.length + 3) r4).mono (fun _ h => h)
        (by rw [h4Cs]) h4K
      refine WRuns.seq_sub sCs (by dsimp only [stepOne]; omega) fun r5 hr5 h5K => ?_
      have h5o : r5 (uL rSOff) = off := by
        rw [userUpd_val_ne hr5 (by dsimp only [rSOff, rCopies]; omega),
          userUpd_val_ne hr4 (by dsimp only [rSOff, rCopy]; omega),
          userUpd_val_ne hr3 (by dsimp only [rSOff, rK]; omega),
          userUpd_val_ne hr2 (by dsimp only [rSOff, rN]; omega), hr1.2.1]
      have sOff := (wCopyU_runs rOff rSOff w (2 * x.length + 3) r5).mono (fun _ h => h)
        (by rw [h5o]) h5K
      refine WRuns.seq_sub sOff (by dsimp only [stepOne]; omega) fun r6 hr6 h6K => ?_
      have sZ1 := (wZeroUserRange_runs 4 (V.numRegs - 4) (by have := V.numRegs_ge; omega)
        w (2 * x.length + 3) r6).mono (fun _ h => h) le_rfl h6K
      refine WRuns.seq_sub sZ1 (by dsimp only [stepOne]; omega) fun r7 hr7 h7K => ?_
      have sZ2 := (wZeroScratch_runs w (2 * x.length + 3) r7).mono (fun _ h => h) le_rfl h7K
      refine WRuns.seq_sub sZ2 (by dsimp only [stepOne]; omega) fun r8 ⟨h8u, h8s⟩ h8K => ?_
      have hnotZ : ∀ j : Fin U', (j.val < 4 ∨ V.numRegs ≤ j.val) →
          r8 (uL j) = r6 (uL j) := fun j hj => by
        rw [h8u, hr7]
        have hnot : ¬ ∃ i : Fin (V.numRegs + 7), uL j = uL i ∧ 4 ≤ i.val ∧ i.val < 4 + (V.numRegs - 4) := by
          rintro ⟨i, hi, h1, h2⟩
          have := congrArg Fin.val (uL_injective hi); omega
        simp only [hnot, ↓reduceIte]
      have hr8_abi : Function.comp r8 (liftUserReg (U := V.numRegs) (U' := U') (by omega)) =
          initABIRegs V.numRegs V.numRegs_ge x.length (c * k + m) (C * k) off := by
        apply abi_regs_of_setup V.numRegs_ge (by omega)
        · rw [hnotZ rN (Or.inl (by dsimp only [rN]; omega)),
            userUpd_val_ne hr6 (by dsimp only [rN, rOff]; omega),
            userUpd_val_ne hr5 (by dsimp only [rN, rCopies]; omega),
            userUpd_val_ne hr4 (by dsimp only [rN, rCopy]; omega),
            userUpd_val_ne hr3 (by dsimp only [rN, rK]; omega), userUpd_self hr2, hr1.1]
        · rw [hnotZ rCopy (Or.inl (by dsimp only [rCopy]; omega)),
            userUpd_val_ne hr6 (by dsimp only [rCopy, rOff]; omega),
            userUpd_val_ne hr5 (by dsimp only [rCopy, rCopies]; omega), userUpd_self hr4, h3b, h3k]
        · rw [hnotZ rCopies (Or.inl (by dsimp only [rCopies]; omega)),
            userUpd_val_ne hr6 (by dsimp only [rCopies, rOff]; omega), userUpd_self hr5, h4Cs]
        · rw [hnotZ rOff (Or.inl (by dsimp only [rOff]; omega)), userUpd_self hr6, h5o]
        · intro i h1 h2; rw [h8u, hr7]
          have hex : ∃ i' : Fin (V.numRegs + 7), uL i = uL i' ∧ 4 ≤ i'.val ∧ i'.val < 4 + (V.numRegs - 4) :=
            ⟨i, rfl, h1, by omega⟩
          simp only [hex, ↓reduceIte]
        · exact h8s
      have hmap := WProg.mapReg_eval (liftUserReg_injective (U := V.numRegs) (U' := U') (by omega))
        w V.body (2 * x.length + 3) r8
      rw [hr8_abi] at hmap
      have hg := hGen x hMB hCB (C * k) (c * k + m) R_tot off (Nat.mul_pos hC hk) hckm_lt hoff
        (fun i => (MS i).cast (by rw [mul_assoc]))
        (fun i => (CS i).cast (by rw [mul_assoc]))
      have hwEq' : encInputPrefix x ++
          encIPTranscript R_tot (V.msgBase x.length) (C * k * V.msgChunks x.length)
            (V.coinBase x.length) (C * k * V.coinChunks x.length)
            (fun i => (MS i).cast (by rw [mul_assoc]))
            (fun i => (CS i).cast (by rw [mul_assoc])) = w := hwEq.symm
      dsimp only at hg
      rw [hwEq'] at hg
      have hmsEq : (fun i : Fin (V.rounds x.length) =>
          extractCopyFin hMB (C * k) (c * k + m) hckm_lt
            ((MS ⟨off + i.val, by omega⟩).cast (by rw [mul_assoc]; rfl))) =
          (fun i => extractCopyFin hMB k m hmlt (ms i)) := by
        funext i; apply Fin.ext
        exact (congrArg Fin.val (extractCopyFin_nested (chunks := V.msgChunks x.length)
          hMB C c k m hc hmlt (MS ⟨off + i.val, by omega⟩))).symm
      have hcsEq : (fun i : Fin (V.rounds x.length) =>
          extractCopyFin hCB (C * k) (c * k + m) hckm_lt
            ((CS ⟨off + i.val, by omega⟩).cast (by rw [mul_assoc]; rfl))) =
          (fun i => extractCopyFin hCB k m hmlt (cs i)) := by
        funext i; apply Fin.ext
        exact (congrArg Fin.val (extractCopyFin_nested (chunks := V.coinChunks x.length)
          hCB C c k m hc hmlt (CS ⟨off + i.val, by omega⟩))).symm
      have hok_g : (V.body.eval w (2 * x.length + 3)
          (initABIRegs V.numRegs V.numRegs_ge x.length (c * k + m) (C * k) off)).ok =
          V.decideAt x (fun i => extractCopyFin hMB k m hmlt (ms i))
            (fun i => extractCopyFin hCB k m hmlt (cs i)) :=
        hg.1.trans (congrArg₂ (V.decideAt x) hmsEq hcsEq)
      refine ⟨hmap.1.trans hok_g, fun hok => hmap.2.1.trans (hg.2.1 (hok_g.trans hok)),
        fun _ => ?_, by rw [hmap.2.2.1]; have := hg.2.2.2; dsimp only [stepOne]; omega,
        le_trans hmap.2.2.2.2.2 (max_le h8K (by have := hg.2.2.1; dsimp only [K]; omega))⟩
      have hextra : ∀ j : Fin U', V.numRegs ≤ j.val →
          ((V.body.mapReg (liftUserReg (U' := U') (by omega))).eval w (2 * x.length + 3) r8).regs (uL j) =
            r6 (uL j) := fun j hj => by
        rw [hmap.2.2.2.2.1 (uL j) (liftUserReg_ne_extra (by omega) j hj), hnotZ j (Or.inr hj)]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hextra rSN (by dsimp only [rSN]; omega),
          userUpd_val_ne hr6 (by dsimp only [rSN, rOff]; omega),
          userUpd_val_ne hr5 (by dsimp only [rSN, rCopies]; omega),
          userUpd_val_ne hr4 (by dsimp only [rSN, rCopy]; omega),
          userUpd_val_ne hr3 (by dsimp only [rSN, rK]; omega),
          userUpd_val_ne hr2 (by dsimp only [rSN, rN]; omega), hr1.1]
      · rw [hextra rSOff (by dsimp only [rSOff]; omega),
          userUpd_val_ne hr6 (by dsimp only [rSOff, rOff]; omega), h5o]
      · rw [hextra rBase (by dsimp only [rBase]; omega),
          userUpd_val_ne hr6 (by dsimp only [rBase, rOff]; omega),
          userUpd_val_ne hr5 (by dsimp only [rBase, rCopies]; omega),
          userUpd_val_ne hr4 (by dsimp only [rBase, rCopy]; omega), h3b]
      · rw [hextra rNewCs (by dsimp only [rNewCs]; omega),
          userUpd_val_ne hr6 (by dsimp only [rNewCs, rOff]; omega),
          userUpd_val_ne hr5 (by dsimp only [rNewCs, rCopies]; omega), h4Cs]
  have hfull : WRuns V'.body w (2 * x.length + 3) r0 wantOk (2 * x.length + 3) SavedInv
      ((k + 1) * ((T x.length + 1) * (C * k * (R_tot + 1) + w.length + 2) ^ 2 +
        120 * (C * k + x.length + off + V.numRegs + 20) ^ 2)) K := by
    unfold V' parAmplifyVerifier parAmplifyBody
    dsimp only
    have hst : 80 * (C * k + x.length + off + V.numRegs + 20) ^ 2 + k * stepOne ≤
        (k + 1) * ((T x.length + 1) * (C * k * (R_tot + 1) + w.length + 2) ^ 2 +
          120 * (C * k + x.length + off + V.numRegs + 20) ^ 2) := by
      dsimp only [stepOne]
      have hsq : C * k + x.length + off + V.numRegs + 20 ≤
          (C * k + x.length + off + V.numRegs + 20) ^ 2 := by nlinarith only []
      nlinarith only [hsq]
    exact (WRuns.seq_true hpre (fun r1 hr1 h1K => hloop k le_rfl r1 hr1 h1K)).mono
      (fun _ h => h) hst (le_of_eq (max_self K))
  exact ⟨hfull.ok_eq, fun h => hfull.inPos_eq (hfull.ok_eq.symm.trans h), hfull.peak_le, hfull.steps_le⟩

/-- **Clocked Parallel Soundness Amplification (`clocked_fl93_parAmplify`):**
For every `k ≥ 1`, `k`-fold lockstep parallel repetition of a clocked public-coin IP verifier
preserves the round count `R(n)`, multiplies per-round message and coin bit-lengths by `k`, adds
only `O(log(k · (n + R · (bM + bC))))` bits of physical `SHL65.OfflineSpaceTM` work space, and
raises both completeness and soundness thresholds to the `k`-th power. -/
theorem clocked_fl93_parAmplify {T S R bM bC : ℕ → ℕ} {c s : ℚ} {L : Word → Bool}
    (k : ℕ) (hk : 1 ≤ k) (hc0 : 0 ≤ c) (_hs0 : 0 ≤ s)
    (h : InClockedPublicCoinIP T S R bM bC c s L) :
    ∃ T' S' : ℕ → ℕ,
      InClockedPublicCoinIP T' S' R (fun n => k * bM n) (fun n => k * bC n) (c ^ k) (s ^ k) L ∧
      (∀ n, S' n ≤ S n + Nat.clog 2 (k * (R n + 1) + 2) +
        Nat.clog 2 (2 * n + k * R n * (bM n + bC n) + k + 20) + 6) := by
  obtain ⟨V, hRuns, hBnd, hDec⟩ := h
  let V' := parAmplifyVerifier V k
  obtain ⟨S₀, hS₀, hRE, hBody⟩ := parAmplifyBody_eval_spec V hRuns k hk
  let WLen (n : ℕ) : ℕ := 2 * n + 2 + R n * (k * bM n + k * bC n)
  let S' (n : ℕ) : ℕ :=
    S₀ n + Nat.clog 2 (k * (R n + 1) + 2) + Nat.clog 2 (2 * n + k * R n * (bM n + bC n) + k + 20) + 6
  let stepsDir (n : ℕ) : ℕ :=
    (k + 1) * ((T n + 1) * (k * (R n + 1) + WLen n + 2) ^ 2 +
      120 * (k + n + V.numRegs + 20) ^ 2)
  let T' (n : ℕ) : ℕ :=
    (5 * n + 6 + stepsDir n) * (2 * (S' n - 1) + 5) + 2 +
    (k + 1) * ((T n + 1) * k ^ 2 + 120 * (k + V.numRegs + 20) ^ 2)
  have hS'le : ∀ n, S' n ≤ S n + Nat.clog 2 (k * (R n + 1) + 2) +
      Nat.clog 2 (2 * n + k * R n * (bM n + bC n) + k + 20) + 6 := fun n => by
    dsimp only [S']; have := (hS₀ n).2; omega
  have hS'ge : ∀ n, S₀ n ≤ S' n := fun n => by dsimp only [S']; omega
  have hT'ge : ∀ n, T n ≤ T' n := fun n => by
    dsimp only [T']
    have h1 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k hk
    have h2 : T n ≤ (T n + 1) * k ^ 2 := by nlinarith
    have h3 : (T n + 1) * k ^ 2 ≤ (k + 1) * ((T n + 1) * k ^ 2 + 120 * (k + V.numRegs + 20) ^ 2) := by
      nlinarith
    omega
  have hMCardEq : ∀ n, V'.msgCard n = V.msgBase n ^ (1 * (k * V.msgChunks n)) := fun n => by
    dsimp only [V', parAmplifyVerifier, ClockedPublicCoinIPVerifier.msgCard,
      ClockedPublicCoinIPVerifier.msgBase, ClockedPublicCoinIPVerifier.msgChunks, ParamExpr.eval]
    rw [one_mul]
  have hCCardEq : ∀ n, V'.coinCard n = V.coinBase n ^ (1 * (k * V.coinChunks n)) := fun n => by
    dsimp only [V', parAmplifyVerifier, ClockedPublicCoinIPVerifier.coinCard,
      ClockedPublicCoinIPVerifier.coinBase, ClockedPublicCoinIPVerifier.coinChunks, ParamExpr.eval]
    rw [one_mul]
  have hdecEq : ∀ (x : Word) (hMB : 0 < V.msgBase x.length) (hCB : 0 < V.coinBase x.length)
      (ms : Fin (V'.rounds x.length) → Fin (V'.msgCard x.length))
      (cs : Fin (V'.rounds x.length) → Fin (V'.coinCard x.length)),
      V'.decideAt x ms cs =
        (List.range k).all fun j =>
          if hj : j < k then
            V.decideAt x (fun i => extractCopyFin hMB k j hj (ms i))
              (fun i => extractCopyFin hCB k j hj (cs i))
          else true := by
    intro x hMB hCB ms cs
    have hb := hBody x hMB hCB 1 0 (V.rounds x.length) 0 le_rfl (by decide) (by omega)
      (fun i => (ms i).cast (hMCardEq x.length))
      (fun i => (cs i).cast (hCCardEq x.length))
    have hR' : V'.rounds x.length = V.rounds x.length := rfl
    have hms1 : ∀ i : Fin (V.rounds x.length),
        extractCopyFin hMB 1 0 (by decide)
          ((ms ⟨0 + i.val, by rw [hR', Nat.zero_add]; exact i.isLt⟩).cast (hMCardEq x.length)) =
          ms i := fun i => by
      apply Fin.ext
      have h1 := congrArg Fin.val
        (extractCopyFin_one hMB ((ms ⟨0 + i.val, by rw [hR', Nat.zero_add]; exact i.isLt⟩).cast (hMCardEq x.length)))
      simp only [Fin.val_cast] at h1
      rw [h1]; exact congrArg (fun idx => (ms idx).val) (Fin.ext (Nat.zero_add i.val))
    have hcs1 : ∀ i : Fin (V.rounds x.length),
        extractCopyFin hCB 1 0 (by decide)
          ((cs ⟨0 + i.val, by rw [hR', Nat.zero_add]; exact i.isLt⟩).cast (hCCardEq x.length)) =
          cs i := fun i => by
      apply Fin.ext
      have h1 := congrArg Fin.val
        (extractCopyFin_one hCB ((cs ⟨0 + i.val, by rw [hR', Nat.zero_add]; exact i.isLt⟩).cast (hCCardEq x.length)))
      simp only [Fin.val_cast] at h1
      rw [h1]; exact congrArg (fun idx => (cs idx).val) (Fin.ext (Nat.zero_add i.val))
    have hw1 : encInputPrefix x ++
        encIPTranscript (V.rounds x.length) (V.msgBase x.length) (1 * (k * V.msgChunks x.length))
          (V.coinBase x.length) (1 * (k * V.coinChunks x.length))
          (fun i => (ms i).cast (hMCardEq x.length))
          (fun i => (cs i).cast (hCCardEq x.length)) =
        encInputPrefix x ++
        encIPTranscript (V'.rounds x.length) (V'.msgBase x.length) (V'.msgChunks x.length)
          (V'.coinBase x.length) (V'.coinChunks x.length) ms cs := by
      congr 1; unfold encIPTranscript; congr 1; funext i
      dsimp only [V', parAmplifyVerifier, ClockedPublicCoinIPVerifier.msgBase,
        ClockedPublicCoinIPVerifier.msgChunks, ClockedPublicCoinIPVerifier.coinBase,
        ClockedPublicCoinIPVerifier.coinChunks, ParamExpr.eval]
      simp only [one_mul]; rfl
    have hok := hb.1
    dsimp only at hok
    rw [hw1] at hok
    refine hok.trans ?_
    apply congrArg (List.all (List.range k))
    funext j; split_ifs with hj
    · congr 1 <;> funext i
      · exact congrArg (extractCopyFin hMB k j hj) (hms1 i)
      · exact congrArg (extractCopyFin hCB k j hj) (hcs1 i)
    · rfl
  have hS'pow : ∀ n, 2 ^ (S₀ n - 1) * (k * (R n + 1) + 2) *
      (2 * n + k * R n * (bM n + bC n) + k + 20) * 64 ≤ 2 ^ (S' n - 1) := by
    intro n
    have hS0ge := (hS₀ n).1
    have hEq : S' n - 1 = (S₀ n - 1) + Nat.clog 2 (k * (R n + 1) + 2) +
        Nat.clog 2 (2 * n + k * R n * (bM n + bC n) + k + 20) + 6 := by
      dsimp only [S']; omega
    rw [hEq, pow_add, pow_add, pow_add]
    have hP1 := Nat.le_pow_clog Nat.one_lt_two (k * (R n + 1) + 2)
    have hP2 := Nat.le_pow_clog Nat.one_lt_two (2 * n + k * R n * (bM n + bC n) + k + 20)
    have h26 : (64 : ℕ) = 2 ^ 6 := by decide
    rw [h26]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hP1) hP2)
  have hRuns' : V'.RunsWithin T' S' := by
    refine ⟨parAmplifyBody_wf V hRuns.1 k, hRuns.2.1, S',
      fun n => ⟨by have := (hS₀ n).1; dsimp only [S']; omega, le_rfl⟩,
      fun n => ⟨le_trans (hRE n).1 (Nat.pow_le_pow_right (by decide) (by have := hS'ge n; omega)),
        le_trans (hRE n).2 (Nat.add_le_add_right (hT'ge n) 1)⟩, ?_, ?_⟩
    · intro x hMB hCB C c R_tot off hC hc hoff MS CS
      have hMB' : 0 < V.msgBase x.length := hMB
      have hCB' : 0 < V.coinBase x.length := hCB
      have hoff' : off + V.rounds x.length ≤ R_tot := hoff
      let ms' : Fin (V'.rounds x.length) → Fin (V'.msgCard x.length) :=
        fun i => extractCopyFin hMB' C c hc (MS ⟨off + i.val, by omega⟩)
      let cs' : Fin (V'.rounds x.length) → Fin (V'.coinCard x.length) :=
        fun i => extractCopyFin hCB' C c hc (CS ⟨off + i.val, by omega⟩)
      have hb := hBody x hMB' hCB' C c R_tot off hC hc hoff' MS CS
      refine ⟨hb.1.trans (hdecEq x hMB' hCB' ms' cs').symm, hb.2.1, ?_, ?_⟩
      · have hS0pos : 1 ≤ 2 ^ (S₀ x.length - 1) := Nat.one_le_pow _ _ (by decide)
        have hPow := hS'pow x.length
        have hP1 : k ≤ k * (R x.length + 1) + 2 := by nlinarith only []
        have hP2 : 2 * x.length + k + 20 ≤
            2 * x.length + k * R x.length * (bM x.length + bC x.length) + k + 20 := by omega
        have hS'big : 2 ^ (S₀ x.length - 1) * k + (2 * x.length + k + 20) ≤ 2 ^ (S' x.length - 1) := by
          have hmul : 2 ^ (S₀ x.length - 1) * k * (2 * x.length + k + 20) * 64 ≤
              2 ^ (S' x.length - 1) :=
            le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hP1) hP2)) hPow
          set A := 2 ^ (S₀ x.length - 1) * k
          set B := 2 * x.length + k + 20
          have hA : 1 ≤ A := Nat.mul_pos hS0pos hk
          have hB : 20 ≤ B := by omega
          have hAB : A + B ≤ A * B * 64 := by nlinarith only [hA, hB]
          omega
        have hoff_le : off ≤ R_tot := by omega
        have h1 : C * k * (R_tot + 1) + 1 ≤ k * (C * (R_tot + 1) + 1) := by nlinarith only [hk]
        have h2 : 2 ^ (S₀ x.length - 1) * (C * k * (R_tot + 1) + 1) ≤
            2 ^ (S₀ x.length - 1) * k * (C * (R_tot + 1) + 1) := by
          calc 2 ^ (S₀ x.length - 1) * (C * k * (R_tot + 1) + 1)
              ≤ 2 ^ (S₀ x.length - 1) * (k * (C * (R_tot + 1) + 1)) := Nat.mul_le_mul_left _ h1
            _ = 2 ^ (S₀ x.length - 1) * k * (C * (R_tot + 1) + 1) := by ring
        have h3 : C * k + x.length + off + 10 ≤
            (2 * x.length + k + 20) * (C * (R_tot + 1) + 1) := by
          have hCk : C * k ≤ k * (C * (R_tot + 1) + 1) := by
            calc C * k = k * C := Nat.mul_comm _ _
              _ ≤ k * (C * (R_tot + 1) + 1) := Nat.mul_le_mul_left k (by nlinarith only [hC])
          have hO : off ≤ C * (R_tot + 1) + 1 := by nlinarith only [hC, hoff_le]
          have h1le : 1 ≤ C * (R_tot + 1) + 1 := by omega
          nlinarith only [hCk, hO, h1le]
        have hpk : (V'.body.eval
            (encInputPrefix x ++ encIPTranscript R_tot (V'.msgBase x.length) (C * V'.msgChunks x.length)
              (V'.coinBase x.length) (C * V'.coinChunks x.length) MS CS)
            (2 * x.length + 3) (initABIRegs V'.numRegs V'.numRegs_ge x.length c C off)).peak ≤
            2 ^ (S₀ x.length - 1) * (C * k * (R_tot + 1) + 1) +
            (encInputPrefix x ++ encIPTranscript R_tot (V'.msgBase x.length) (C * V'.msgChunks x.length)
              (V'.coinBase x.length) (C * V'.coinChunks x.length) MS CS).length +
            C * k + x.length + off + 10 := hb.2.2.1
        have h4 : (2 ^ (S₀ x.length - 1) * k + (2 * x.length + k + 20)) * (C * (R_tot + 1) + 1) ≤
            2 ^ (S' x.length - 1) * (C * (R_tot + 1) + 1) := Nat.mul_le_mul_right _ hS'big
        nlinarith only [hpk, h2, h3, h4]
      · have hst := hb.2.2.2
        let wLen := (encInputPrefix x ++ encIPTranscript R_tot (V.msgBase x.length)
          (C * (k * V.msgChunks x.length)) (V.coinBase x.length)
          (C * (k * V.coinChunks x.length)) MS CS).length
        have hwge : 2 * x.length + 2 ≤ wLen := by
          dsimp only [wLen]; rw [List.length_append, encInputPrefix_length]; omega
        have hoff_le : off ≤ R_tot := by omega
        have hBase1 : C * k * (R_tot + 1) + wLen + 2 ≤ k * (C * (R_tot + 1) + wLen + 2) := by
          nlinarith only [hk]
        have hBase1_sq : (C * k * (R_tot + 1) + wLen + 2) ^ 2 ≤
            k ^ 2 * (C * (R_tot + 1) + wLen + 2) ^ 2 := by
          rw [← mul_pow]; exact Nat.pow_le_pow_left hBase1 2
        have hBase2 : C * k + x.length + off + V.numRegs + 20 ≤
            (k + V.numRegs + 20) * (C * (R_tot + 1) + wLen + 2) := by
          have hCk : C * k ≤ k * (C * (R_tot + 1)) := by
            calc C * k = k * C := Nat.mul_comm _ _
              _ ≤ k * (C * (R_tot + 1)) := Nat.mul_le_mul_left k (Nat.le_mul_of_pos_right C (Nat.succ_pos _))
          have hoff1 : off ≤ C * (R_tot + 1) := by nlinarith only [hC, hoff_le]
          nlinarith only [hCk, hoff1, hwge, hk]
        have hBase2_sq : (C * k + x.length + off + V.numRegs + 20) ^ 2 ≤
            (k + V.numRegs + 20) ^ 2 * (C * (R_tot + 1) + wLen + 2) ^ 2 := by
          rw [← mul_pow]; exact Nat.pow_le_pow_left hBase2 2
        have hT'part : (k + 1) * ((T x.length + 1) * k ^ 2 + 120 * (k + V.numRegs + 20) ^ 2) ≤
            T' x.length + 1 := by dsimp only [T']; omega
        calc _ ≤ (k + 1) * ((T x.length + 1) * (k ^ 2 * (C * (R_tot + 1) + wLen + 2) ^ 2) +
              120 * ((k + V.numRegs + 20) ^ 2 * (C * (R_tot + 1) + wLen + 2) ^ 2)) := by
                have hm1 := Nat.mul_le_mul_left (T x.length + 1) hBase1_sq
                have hm2 := Nat.mul_le_mul_left 120 hBase2_sq
                exact le_trans hst (Nat.mul_le_mul_left (k + 1) (Nat.add_le_add hm1 hm2))
          _ = (k + 1) * ((T x.length + 1) * k ^ 2 + 120 * (k + V.numRegs + 20) ^ 2) *
              (C * (R_tot + 1) + wLen + 2) ^ 2 := by ring
          _ ≤ (T' x.length + 1) * (C * (R_tot + 1) + wLen + 2) ^ 2 :=
              Nat.mul_le_mul_right _ hT'part
    · intro x ms cs
      have hMB : 0 < V.msgBase x.length := (hRuns.2.1 x.length).1
      have hCB : 0 < V.coinBase x.length := (hRuns.2.1 x.length).2
      have hb := hBody x hMB hCB 1 0 (V.rounds x.length) 0 le_rfl (by decide) (by omega)
        (fun i => (ms i).cast (hMCardEq x.length))
        (fun i => (cs i).cast (hCCardEq x.length))
      have hw1 : encInputPrefix x ++
          encIPTranscript (V.rounds x.length) (V.msgBase x.length) (1 * (k * V.msgChunks x.length))
            (V.coinBase x.length) (1 * (k * V.coinChunks x.length))
            (fun i => (ms i).cast (hMCardEq x.length))
            (fun i => (cs i).cast (hCCardEq x.length)) =
          encInputPrefix x ++
          encIPTranscript (V'.rounds x.length) (V'.msgBase x.length) (V'.msgChunks x.length)
            (V'.coinBase x.length) (V'.coinChunks x.length) ms cs := by
        congr 1; unfold encIPTranscript; congr 1; funext i
        dsimp only [V', parAmplifyVerifier, ClockedPublicCoinIPVerifier.msgBase,
          ClockedPublicCoinIPVerifier.msgChunks, ClockedPublicCoinIPVerifier.coinBase,
          ClockedPublicCoinIPVerifier.coinChunks, ParamExpr.eval]
        simp only [one_mul]; rfl
      rw [hw1] at hb
      obtain ⟨hR, hbM, hbC⟩ := hBnd x.length
      have hwLenLe : (encInputPrefix x ++
          encIPTranscript (V'.rounds x.length) (V'.msgBase x.length) (V'.msgChunks x.length)
            (V'.coinBase x.length) (V'.coinChunks x.length) ms cs).length ≤ WLen x.length := by
        have hlen := encIPTranscript_length (V'.rounds x.length) (V'.msgBase x.length)
          (V'.msgChunks x.length) (V'.coinBase x.length) (V'.coinChunks x.length) ms cs
        have hR_eq : V'.rounds x.length = V.rounds x.length := rfl
        have hMB_eq : V'.msgBase x.length = V.msgBase x.length := rfl
        have hMC_eq : V'.msgChunks x.length = k * V.msgChunks x.length := rfl
        have hCB_eq : V'.coinBase x.length = V.coinBase x.length := rfl
        have hCC_eq : V'.coinChunks x.length = k * V.coinChunks x.length := rfl
        rw [List.length_append, encInputPrefix_length, hlen, hR_eq, hMB_eq, hMC_eq, hCB_eq, hCC_eq]
        dsimp only [WLen]
        have hM1 : k * V.msgChunks x.length * chunkBits (V.msgBase x.length) ≤ k * bM x.length := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left k hbM
        have hC1 : k * V.coinChunks x.length * chunkBits (V.coinBase x.length) ≤ k * bC x.length := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left k hbC
        have hprod : V.rounds x.length * (k * V.msgChunks x.length * chunkBits (V.msgBase x.length) +
            k * V.coinChunks x.length * chunkBits (V.coinBase x.length)) ≤
            R x.length * (k * bM x.length + k * bC x.length) :=
          Nat.mul_le_mul hR (Nat.add_le_add hM1 hC1)
        omega
      refine ⟨?_, ?_⟩
      · have hPow := hS'pow x.length
        have hS0pos : 1 ≤ 2 ^ (S₀ x.length - 1) := Nat.one_le_pow _ _ (by decide)
        have h1 : 1 * k * (V.rounds x.length + 1) + 1 ≤ k * (R x.length + 1) + 2 := by nlinarith only [hR]
        have h2 : 2 ^ (S₀ x.length - 1) * (1 * k * (V.rounds x.length + 1) + 1) ≤
            2 ^ (S₀ x.length - 1) * (k * (R x.length + 1) + 2) := Nat.mul_le_mul_left _ h1
        have hW : WLen x.length + 1 * k + x.length + 0 + 10 ≤
            2 * (2 * x.length + k * R x.length * (bM x.length + bC x.length) + k + 20) := by
          dsimp only [WLen]
          have : R x.length * (k * bM x.length + k * bC x.length) =
              k * R x.length * (bM x.length + bC x.length) := by ring
          omega
        have hpk := hb.2.2.1
        set A := 2 ^ (S₀ x.length - 1) * (k * (R x.length + 1) + 2)
        set B := 2 * x.length + k * R x.length * (bM x.length + bC x.length) + k + 20
        have hk2 : 2 ≤ k * (R x.length + 1) + 2 := by omega
        have hA1 : 2 ≤ A := by dsimp only [A]; nlinarith only [hS0pos, hk2]
        have hB1 : 20 ≤ B := by omega
        have hxB : x.length ≤ B := by dsimp only [B]; omega
        have hA : A + 2 * B < 2 ^ (S' x.length - 1) := by nlinarith only [hPow, hA1, hB1]
        dsimp only [V'] at hpk hwLenLe ⊢
        omega
      · have hst := hb.2.2.2
        have hstLe : (V'.body.eval
            (encInputPrefix x ++ encIPTranscript (V'.rounds x.length) (V'.msgBase x.length)
              (V'.msgChunks x.length) (V'.coinBase x.length) (V'.coinChunks x.length) ms cs)
            (2 * x.length + 3) (initABIRegs V'.numRegs V'.numRegs_ge x.length 0 1 0)).steps ≤
            stepsDir x.length := by
          dsimp only [stepsDir]
          have hB1 : 1 * k * (V.rounds x.length + 1) +
              (encInputPrefix x ++ encIPTranscript (V'.rounds x.length) (V'.msgBase x.length)
                (V'.msgChunks x.length) (V'.coinBase x.length) (V'.coinChunks x.length) ms cs).length + 2 ≤
              k * (R x.length + 1) + WLen x.length + 2 := by nlinarith only [hR, hwLenLe]
          have hB1_sq := Nat.pow_le_pow_left hB1 2
          have hB2 : 1 * k + x.length + 0 + V.numRegs + 20 = k + x.length + V.numRegs + 20 := by omega
          rw [hB2] at hst
          exact le_trans hst (Nat.mul_le_mul_left _ (Nat.add_le_add_right
            (Nat.mul_le_mul_left _ hB1_sq) _))
        dsimp only [T']
        have hmul := Nat.mul_le_mul_right (2 * (S' x.length - 1) + 5)
          (Nat.add_le_add_left hstLe (5 * x.length + 6))
        omega
  refine ⟨T', S', ⟨V', hRuns', fun n => ?_, fun x => ?_⟩, hS'le⟩
  · obtain ⟨hR, hbM, hbC⟩ := hBnd n
    refine ⟨hR, ?_, ?_⟩
    · dsimp only [V', parAmplifyVerifier, ClockedPublicCoinIPVerifier.msgChunks,
        ClockedPublicCoinIPVerifier.msgBase, ParamExpr.eval]
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left k hbM
    · dsimp only [V', parAmplifyVerifier, ClockedPublicCoinIPVerifier.coinChunks,
        ClockedPublicCoinIPVerifier.coinBase, ParamExpr.eval]
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left k hbC
  · have hMB : 0 < V.msgBase x.length := (hRuns.2.1 x.length).1
    have hCB : 0 < V.coinBase x.length := (hRuns.2.1 x.length).2
    have hMpos : 0 < V.msgCard x.length := Nat.pow_pos hMB
    have hCpos : 0 < V.coinCard x.length := Nat.pow_pos hCB
    let eM := parCardEquiv (V.msgBase x.length) (V.msgChunks x.length) k hMB
    let eC := parCardEquiv (V.coinBase x.length) (V.coinChunks x.length) k hCB
    have hpredEq : ∀ (ms : Fin (V.rounds x.length) → Fin (V.msgBase x.length ^ (k * V.msgChunks x.length)))
        (cs : Fin (V.rounds x.length) → Fin (V.coinBase x.length ^ (k * V.coinChunks x.length))),
        V'.decideAt x ms cs =
          parRepeatPred hMpos hCpos (V.decideAt x) k
            (fun i => eM (ms i)) (fun i => eC (cs i)) := by
      intro ms cs
      have hpar := parRepeatPred_iff_forall hMpos hCpos (V.decideAt x) k
        (fun i => eM (ms i)) (fun i => eC (cs i))
      rw [Bool.eq_iff_iff, hdecEq x hMB hCB ms cs, hpar, List.all_eq_true]
      have hCopyM : ∀ (j : ℕ) (hj : j < k),
          (fun i : Fin (V.rounds x.length) =>
            (⟨digitAt (V.msgCard x.length) (eM (ms i)).val (k - 1 - j),
              digitAt_lt hMpos _ _⟩ : Fin (V.msgCard x.length))) =
          (fun i => extractCopyFin hMB k j hj (ms i)) := fun j hj =>
        funext fun i => Fin.ext (digitAt_parCardEquiv hMB (ms i) j hj)
      have hCopyC : ∀ (j : ℕ) (hj : j < k),
          (fun i : Fin (V.rounds x.length) =>
            (⟨digitAt (V.coinCard x.length) (eC (cs i)).val (k - 1 - j),
              digitAt_lt hCpos _ _⟩ : Fin (V.coinCard x.length))) =
          (fun i => extractCopyFin hCB k j hj (cs i)) := fun j hj =>
        funext fun i => Fin.ext (digitAt_parCardEquiv hCB (cs i) j hj)
      constructor
      · intro hall j
        have hj := hall j.val (List.mem_range.mpr j.isLt)
        simp only [j.isLt, ↓reduceDIte] at hj
        rw [hCopyM j.val j.isLt, hCopyC j.val j.isLt]; exact hj
      · intro hall j hjmem
        have hjlt : j < k := List.mem_range.mp hjmem
        simp only [hjlt, ↓reduceDIte]
        have hj := hall ⟨j, hjlt⟩
        rw [hCopyM j hjlt, hCopyC j hjlt] at hj; exact hj
    have hprobEq : optProverProb (V'.toPublicCoinVerifier hRuns' x) =
        (optProverProb (V.toPublicCoinVerifier hRuns x)) ^ k := by
      have heq1 : optProverProb (V'.toPublicCoinVerifier hRuns' x) =
          optProverProb (parRepeat (V.toPublicCoinVerifier hRuns x) k) := by
        unfold optProverProb ClockedPublicCoinIPVerifier.toPublicCoinVerifier parRepeat
        dsimp only
        have hfn : V'.decideAt x = fun ms cs =>
            parRepeatPred hMpos hCpos (V.decideAt x) k
              (fun i => eM (ms i)) (fun i => eC (cs i)) :=
          funext fun ms => funext fun cs => hpredEq ms cs
        rw [hfn]
        exact bellmanVal_equiv (Nat.pow_pos hMB) (Nat.pow_pos hMpos) eM eC (V.rounds x.length)
          (parRepeatPred hMpos hCpos (V.decideAt x) k)
      rw [heq1, optProverProb_parRepeat]
    have hprob_nonneg : 0 ≤ optProverProb (V.toPublicCoinVerifier hRuns x) := by
      unfold optProverProb bellmanVal
      exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
    have hx := hDec x
    rw [hprobEq]
    cases hLx : L x <;> simp only [hLx, Bool.false_eq_true, ↓reduceIte] at hx ⊢
    · exact pow_le_pow_left₀ hprob_nonneg hx k
    · exact pow_le_pow_left₀ hc0 hx k

private theorem seqAmplifyBody_eval_spec (V : ClockedPublicCoinIPVerifier)
    {T S : ℕ → ℕ} (hRuns : V.RunsWithin T S) (k : ℕ) (hk : 1 ≤ k) :
    let V' := seqAmplifyVerifier V k
    ∃ S₀ : ℕ → ℕ, (∀ n, 2 ≤ S₀ n ∧ S₀ n ≤ S n) ∧
    (∀ n, V.roundsExpr.peakBound n ≤ 2 ^ (S₀ n - 1) ∧ V.roundsExpr.stepBound n ≤ T n + 1) ∧
    ∀ (x : Word) (hMB : 0 < V.msgBase x.length) (hCB : 0 < V.coinBase x.length)
      (C c R_tot off : ℕ) (_hC : 1 ≤ C) (hc : c < C) (hoff : off + k * V.rounds x.length ≤ R_tot)
      (MS : Fin R_tot → Fin (V.msgBase x.length ^ (C * V.msgChunks x.length)))
      (CS : Fin R_tot → Fin (V.coinBase x.length ^ (C * V.coinChunks x.length))),
      let w := encInputPrefix x ++
        encIPTranscript R_tot (V.msgBase x.length) (C * V.msgChunks x.length)
          (V.coinBase x.length) (C * V.coinChunks x.length) MS CS
      let ms : Fin (k * V.rounds x.length) → Fin (V.msgCard x.length) :=
        fun i => extractCopyFin hMB C c hc (MS ⟨off + i.val, by omega⟩)
      let cs : Fin (k * V.rounds x.length) → Fin (V.coinCard x.length) :=
        fun i => extractCopyFin hCB C c hc (CS ⟨off + i.val, by omega⟩)
      let res := V'.body.eval w (2 * x.length + 3)
        (initABIRegs V'.numRegs V'.numRegs_ge x.length c C off)
      let wantOk := (List.range k).all fun s =>
        if hs : s < k then
          V.decideAt x
            (fun i => ms ⟨s * V.rounds x.length + i.val, by
              have h1 : (s + 1) * V.rounds x.length ≤ k * V.rounds x.length :=
                Nat.mul_le_mul_right _ hs
              rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩)
            (fun i => cs ⟨s * V.rounds x.length + i.val, by
              have h1 : (s + 1) * V.rounds x.length ≤ k * V.rounds x.length :=
                Nat.mul_le_mul_right _ hs
              rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩)
        else true
      res.ok = wantOk ∧
      (res.ok = true → res.inPos = 2 * x.length + 3) ∧
      res.peak ≤ 2 ^ (S₀ x.length - 1) * (C * (R_tot + 1) + 1) + w.length + C + x.length + R_tot + 10 ∧
      res.steps ≤ (k + 1) * ((T x.length + 1) * (C * (R_tot + 1) + w.length + 2) ^ 2 +
        100 * (C + x.length + R_tot + V.numRegs + 20)) := by
  intro V'
  obtain ⟨hWF, _, S₀, hS₀, hRE, hGen, _⟩ := hRuns
  refine ⟨S₀, hS₀, hRE, fun x hMB hCB C c R_tot off hC hc hoff MS CS => ?_⟩
  intro w ms cs res wantOk
  let U' := V.numRegs + 5 + V.roundsExpr.regNeed
  let rN : Fin U' := ⟨0, by have := V.numRegs_ge; omega⟩
  let rCopy : Fin U' := ⟨1, by have := V.numRegs_ge; omega⟩
  let rCopies : Fin U' := ⟨2, by have := V.numRegs_ge; omega⟩
  let rOff : Fin U' := ⟨3, by have := V.numRegs_ge; omega⟩
  let rSN : Fin U' := ⟨V.numRegs, by omega⟩
  let rSC : Fin U' := ⟨V.numRegs + 1, by omega⟩
  let rSCs : Fin U' := ⟨V.numRegs + 2, by omega⟩
  let rSOff : Fin U' := ⟨V.numRegs + 3, by omega⟩
  let rCurOff : Fin U' := ⟨V.numRegs + 4, by omega⟩
  let rDelta : Fin U' := ⟨V.numRegs + 5, by have := V.roundsExpr.regNeed_ge_two; omega⟩
  let K := 2 ^ (S₀ x.length - 1) * (C * (R_tot + 1) + 1) + w.length + C + x.length + R_tot + 10
  let stepOne := (T x.length + 1) * (C * (R_tot + 1) + w.length + 2) ^ 2 +
    90 * (C + x.length + R_tot + V.numRegs + 20)
  let r0 := initABIRegs U' V'.numRegs_ge x.length c C off
  have hmax0 : maxRegVal r0 ≤ K := by
    rw [maxRegVal_le_iff]; intro r; unfold r0 initABIRegs; split_ifs <;> omega
  have h0_n : r0 (uL rN) = x.length := initABIRegs_0 V'.numRegs_ge x.length c C off
  have h0_c : r0 (uL rCopy) = c := initABIRegs_1 V'.numRegs_ge x.length c C off
  have h0_C : r0 (uL rCopies) = C := initABIRegs_2 V'.numRegs_ge x.length c C off
  have h0_off : r0 (uL rOff) = off := initABIRegs_3 V'.numRegs_ge x.length c C off
  let SavedInv (s : ℕ) (rg : Fin (U' + 12) → ℕ) : Prop :=
    rg (uL rSN) = x.length ∧ rg (uL rSC) = c ∧ rg (uL rSCs) = C ∧
    rg (uL rCurOff) = off + s * V.rounds x.length ∧ rg (uL rDelta) = V.rounds x.length
  have hRle : V.rounds x.length ≤ R_tot := by
    have : 1 * V.rounds x.length ≤ k * V.rounds x.length := Nat.mul_le_mul_right _ hk
    omega
  have hpre : WRuns (wCopyU rSN rN ;; wCopyU rSC rCopy ;; wCopyU rSCs rCopies ;;
      wCopyU rSOff rOff ;; wCopyU rCurOff rSOff ;;
      wEvalParamExprU rSN V.roundsExpr (V.numRegs + 5) (by omega))
      w (2 * x.length + 3) r0 true (2 * x.length + 3) (SavedInv 0)
      ((T x.length + 1) + 90 * (C + x.length + R_tot + V.numRegs + 20)) K := by
    have hVge := V.numRegs_ge
    have s1 := (wCopyU_runs rSN rN w (2 * x.length + 3) r0).mono (fun _ h => h) (by rw [h0_n]) hmax0
    refine WRuns.seq_sub s1 (by omega) fun r1 hr1 h1K => ?_
    have h1c : r1 (uL rCopy) = c := by rw [userUpd_val_ne hr1 (by dsimp only [rCopy, rSN]; omega), h0_c]
    have s2 := (wCopyU_runs rSC rCopy w (2 * x.length + 3) r1).mono (fun _ h => h) (by rw [h1c]) h1K
    refine WRuns.seq_sub s2 (by omega) fun r2 hr2 h2K => ?_
    have h2C : r2 (uL rCopies) = C := by
      rw [userUpd_val_ne hr2 (by dsimp only [rCopies, rSC]; omega),
        userUpd_val_ne hr1 (by dsimp only [rCopies, rSN]; omega), h0_C]
    have s3 := (wCopyU_runs rSCs rCopies w (2 * x.length + 3) r2).mono (fun _ h => h) (by rw [h2C]) h2K
    refine WRuns.seq_sub s3 (by omega) fun r3 hr3 h3K => ?_
    have h3o : r3 (uL rOff) = off := by
      rw [userUpd_val_ne hr3 (by dsimp only [rOff, rSCs]; omega),
        userUpd_val_ne hr2 (by dsimp only [rOff, rSC]; omega),
        userUpd_val_ne hr1 (by dsimp only [rOff, rSN]; omega), h0_off]
    have s4 := (wCopyU_runs rSOff rOff w (2 * x.length + 3) r3).mono (fun _ h => h) (by rw [h3o]) h3K
    refine WRuns.seq_sub s4 (by omega) fun r4 hr4 h4K => ?_
    have h4so : r4 (uL rSOff) = off := by rw [userUpd_self hr4, h3o]
    have s5 := (wCopyU_runs rCurOff rSOff w (2 * x.length + 3) r4).mono (fun _ h => h) (by rw [h4so]) h4K
    refine WRuns.seq_sub s5 (by omega) fun r5 hr5 h5K => ?_
    have h5n : r5 (uL rSN) = x.length := by
      rw [userUpd_val_ne hr5 (by dsimp only [rSN, rCurOff]; omega),
        userUpd_val_ne hr4 (by dsimp only [rSN, rSOff]; omega),
        userUpd_val_ne hr3 (by dsimp only [rSN, rSCs]; omega),
        userUpd_val_ne hr2 (by dsimp only [rSN, rSC]; omega), userUpd_self hr1, h0_n]
    have h5c : r5 (uL rSC) = c := by
      rw [userUpd_val_ne hr5 (by dsimp only [rSC, rCurOff]; omega),
        userUpd_val_ne hr4 (by dsimp only [rSC, rSOff]; omega),
        userUpd_val_ne hr3 (by dsimp only [rSC, rSCs]; omega), userUpd_self hr2, h1c]
    have h5C : r5 (uL rSCs) = C := by
      rw [userUpd_val_ne hr5 (by dsimp only [rSCs, rCurOff]; omega),
        userUpd_val_ne hr4 (by dsimp only [rSCs, rSOff]; omega), userUpd_self hr3, h2C]
    have h5co : r5 (uL rCurOff) = off := by rw [userUpd_self hr5, h4so]
    have hREpk : V.roundsExpr.peakBound x.length ≤ K := by
      have h1 := (hRE x.length).1
      have h2 : 2 ^ (S₀ x.length - 1) ≤ 2 ^ (S₀ x.length - 1) * (C * (R_tot + 1) + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      dsimp only [K]; omega
    exact (wEvalParamExprU_runs rSN V.roundsExpr (V.numRegs + 5) (by omega) (by dsimp only [rSN]; omega)
      w (2 * x.length + 3) r5).mono
      (fun r6 ⟨h6v, h6p⟩ => ⟨by rw [h6p rSN (by dsimp only [rSN]; omega), h5n],
        by rw [h6p rSC (by dsimp only [rSC]; omega), h5c],
        by rw [h6p rSCs (by dsimp only [rSCs]; omega), h5C],
        by rw [h6p rCurOff (by dsimp only [rCurOff]; omega), h5co]; simp,
        by rw [h6v, h5n]; rfl⟩)
      (by rw [h5n]; have := (hRE x.length).2; omega)
      (max_le h5K (by rw [h5n]; exact hREpk))
  have hloop : ∀ (m : ℕ) (hm : m ≤ k) (rg : Fin (U' + 12) → ℕ),
      SavedInv 0 rg → maxRegVal rg ≤ K →
      let okM := (List.range m).all fun s =>
        if hs : s < k then
          V.decideAt x
            (fun i => ms ⟨s * V.rounds x.length + i.val, by
              have h1 : (s + 1) * V.rounds x.length ≤ k * V.rounds x.length :=
                Nat.mul_le_mul_right _ hs
              rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩)
            (fun i => cs ⟨s * V.rounds x.length + i.val, by
              have h1 : (s + 1) * V.rounds x.length ≤ k * V.rounds x.length :=
                Nat.mul_le_mul_right _ hs
              rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩)
        else true
      WRuns (seqAmplifyLoop V m) w (2 * x.length + 3) rg okM (2 * x.length + 3)
        (SavedInv m) (m * stepOne) K := by
    intro m; induction m with
    | zero =>
      intro _ rg hrg hrgK
      exact ⟨rfl, fun _ => rfl, fun _ => hrg, by simp [seqAmplifyLoop, WProg.eval],
        by simpa [seqAmplifyLoop, WProg.eval] using hrgK⟩
    | succ m ih =>
      intro hm rg hrg hrgK
      have hVge := V.numRegs_ge
      have hmlt : m < k := hm
      have hprev := ih (by omega) rg hrg hrgK
      have hrange : (List.range (m + 1)).all (fun s =>
          if hs : s < k then
            V.decideAt x
              (fun i => ms ⟨s * V.rounds x.length + i.val, by
                have h1 : (s + 1) * V.rounds x.length ≤ k * V.rounds x.length :=
                  Nat.mul_le_mul_right _ hs
                rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩)
              (fun i => cs ⟨s * V.rounds x.length + i.val, by
                have h1 : (s + 1) * V.rounds x.length ≤ k * V.rounds x.length :=
                  Nat.mul_le_mul_right _ hs
                rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩)
          else true) =
        (((List.range m).all fun s =>
          if hs : s < k then
            V.decideAt x
              (fun i => ms ⟨s * V.rounds x.length + i.val, by
                have h1 : (s + 1) * V.rounds x.length ≤ k * V.rounds x.length :=
                  Nat.mul_le_mul_right _ hs
                rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩)
              (fun i => cs ⟨s * V.rounds x.length + i.val, by
                have h1 : (s + 1) * V.rounds x.length ≤ k * V.rounds x.length :=
                  Nat.mul_le_mul_right _ hs
                rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩)
          else true) &&
        V.decideAt x
          (fun i => ms ⟨m * V.rounds x.length + i.val, by
            have h1 : (m + 1) * V.rounds x.length ≤ k * V.rounds x.length :=
              Nat.mul_le_mul_right _ hmlt
            rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩)
          (fun i => cs ⟨m * V.rounds x.length + i.val, by
            have h1 : (m + 1) * V.rounds x.length ≤ k * V.rounds x.length :=
              Nat.mul_le_mul_right _ hmlt
            rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩)) := by
        rw [List.range_succ, List.all_append]; simp [hmlt]
      rw [hrange]
      refine (WRuns.seq_bool hprev (S₂ := stepOne) fun _ r1 hr1 h1K => ?_).mono
        (fun _ h => h) (Nat.le_of_eq (Nat.succ_mul m stepOne).symm) le_rfl
      have hm1R : off + (m + 1) * V.rounds x.length ≤ R_tot := by
        have : (m + 1) * V.rounds x.length ≤ k * V.rounds x.length := Nat.mul_le_mul_right _ hmlt
        omega
      have hmR : off + m * V.rounds x.length + V.rounds x.length ≤ R_tot := by
        rw [Nat.add_mul, Nat.one_mul] at hm1R; omega
      have sN := (wCopyU_runs rN rSN w (2 * x.length + 3) r1).mono (fun _ h => h) (by rw [hr1.1]) h1K
      refine WRuns.seq_sub sN (by dsimp only [stepOne]; omega) fun r2 hr2 h2K => ?_
      have h2c : r2 (uL rSC) = c := by rw [userUpd_val_ne hr2 (by dsimp only [rSC, rN]; omega), hr1.2.1]
      have sC := (wCopyU_runs rCopy rSC w (2 * x.length + 3) r2).mono (fun _ h => h) (by rw [h2c]) h2K
      refine WRuns.seq_sub sC (by dsimp only [stepOne]; omega) fun r3 hr3 h3K => ?_
      have h3C : r3 (uL rSCs) = C := by
        rw [userUpd_val_ne hr3 (by dsimp only [rSCs, rCopy]; omega),
          userUpd_val_ne hr2 (by dsimp only [rSCs, rN]; omega), hr1.2.2.1]
      have sCs := (wCopyU_runs rCopies rSCs w (2 * x.length + 3) r3).mono (fun _ h => h) (by rw [h3C]) h3K
      refine WRuns.seq_sub sCs (by dsimp only [stepOne]; omega) fun r4 hr4 h4K => ?_
      have h4o : r4 (uL rCurOff) = off + m * V.rounds x.length := by
        rw [userUpd_val_ne hr4 (by dsimp only [rCurOff, rCopies]; omega),
          userUpd_val_ne hr3 (by dsimp only [rCurOff, rCopy]; omega),
          userUpd_val_ne hr2 (by dsimp only [rCurOff, rN]; omega), hr1.2.2.2.1]
      have sOff := (wCopyU_runs rOff rCurOff w (2 * x.length + 3) r4).mono (fun _ h => h) (by rw [h4o]) h4K
      refine WRuns.seq_sub sOff (by dsimp only [stepOne]; omega) fun r5 hr5 h5K => ?_
      have sZ1 := (wZeroUserRange_runs 4 (V.numRegs - 4) (by omega)
        w (2 * x.length + 3) r5).mono (fun _ h => h) le_rfl h5K
      refine WRuns.seq_sub sZ1 (by dsimp only [stepOne]; omega) fun r6 hr6 h6K => ?_
      have sZ2 := (wZeroScratch_runs w (2 * x.length + 3) r6).mono (fun _ h => h) le_rfl h6K
      refine WRuns.seq_sub sZ2 (by dsimp only [stepOne]; omega) fun r7 ⟨h7u, h7s⟩ h7K => ?_
      have hnotZ : ∀ j : Fin U', (j.val < 4 ∨ V.numRegs ≤ j.val) →
          r7 (uL j) = r5 (uL j) := fun j hj => by
        rw [h7u, hr6]
        have hnot : ¬ ∃ i : Fin (V.numRegs + 5 + V.roundsExpr.regNeed),
            uL j = uL i ∧ 4 ≤ i.val ∧ i.val < 4 + (V.numRegs - 4) := by
          rintro ⟨i, hi, h1, h2⟩
          have := congrArg Fin.val (uL_injective hi); omega
        simp only [hnot, ↓reduceIte]
      have hr7_abi : Function.comp r7 (liftUserReg (U := V.numRegs) (U' := U') (by omega)) =
          initABIRegs V.numRegs V.numRegs_ge x.length c C (off + m * V.rounds x.length) := by
        apply abi_regs_of_setup V.numRegs_ge (by omega)
        · rw [hnotZ rN (Or.inl (by dsimp only [rN]; omega)),
            userUpd_val_ne hr5 (by dsimp only [rN, rOff]; omega),
            userUpd_val_ne hr4 (by dsimp only [rN, rCopies]; omega),
            userUpd_val_ne hr3 (by dsimp only [rN, rCopy]; omega), userUpd_self hr2, hr1.1]
        · rw [hnotZ rCopy (Or.inl (by dsimp only [rCopy]; omega)),
            userUpd_val_ne hr5 (by dsimp only [rCopy, rOff]; omega),
            userUpd_val_ne hr4 (by dsimp only [rCopy, rCopies]; omega), userUpd_self hr3, h2c]
        · rw [hnotZ rCopies (Or.inl (by dsimp only [rCopies]; omega)),
            userUpd_val_ne hr5 (by dsimp only [rCopies, rOff]; omega), userUpd_self hr4, h3C]
        · rw [hnotZ rOff (Or.inl (by dsimp only [rOff]; omega)), userUpd_self hr5, h4o]
        · intro i h1 h2; rw [h7u, hr6]
          have hex : ∃ i' : Fin (V.numRegs + 5 + V.roundsExpr.regNeed),
              uL i = uL i' ∧ 4 ≤ i'.val ∧ i'.val < 4 + (V.numRegs - 4) :=
            ⟨i, rfl, h1, by omega⟩
          simp only [hex, ↓reduceIte]
        · exact h7s
      have hmap := WProg.mapReg_eval (liftUserReg_injective (U := V.numRegs) (U' := U') (by omega))
        w V.body (2 * x.length + 3) r7
      rw [hr7_abi] at hmap
      have hg := hGen x hMB hCB C c R_tot (off + m * V.rounds x.length) hC hc hmR MS CS
      have hmsEq : (fun i : Fin (V.rounds x.length) =>
          extractCopyFin hMB C c hc (MS ⟨off + m * V.rounds x.length + i.val, by omega⟩)) =
          (fun i => ms ⟨m * V.rounds x.length + i.val, by
            have h1 : (m + 1) * V.rounds x.length ≤ k * V.rounds x.length :=
              Nat.mul_le_mul_right _ hmlt
            rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩) := by
        funext i; dsimp only [ms]; congr 2; ext; dsimp only; omega
      have hcsEq : (fun i : Fin (V.rounds x.length) =>
          extractCopyFin hCB C c hc (CS ⟨off + m * V.rounds x.length + i.val, by omega⟩)) =
          (fun i => cs ⟨m * V.rounds x.length + i.val, by
            have h1 : (m + 1) * V.rounds x.length ≤ k * V.rounds x.length :=
              Nat.mul_le_mul_right _ hmlt
            rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩) := by
        funext i; dsimp only [cs]; congr 2; ext; dsimp only; omega
      rw [hmsEq, hcsEq] at hg
      have hlifted : WRuns (V.body.mapReg (liftUserReg (U' := U') (by omega)))
          w (2 * x.length + 3) r7
          (V.decideAt x
            (fun i => ms ⟨m * V.rounds x.length + i.val, by
              have h1 : (m + 1) * V.rounds x.length ≤ k * V.rounds x.length :=
                Nat.mul_le_mul_right _ hmlt
              rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩)
            (fun i => cs ⟨m * V.rounds x.length + i.val, by
              have h1 : (m + 1) * V.rounds x.length ≤ k * V.rounds x.length :=
                Nat.mul_le_mul_right _ hmlt
              rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩))
          (2 * x.length + 3) (SavedInv m)
          ((T x.length + 1) * (C * (R_tot + 1) + w.length + 2) ^ 2) K := by
        refine ⟨hmap.1.trans hg.1, fun hok => hmap.2.1.trans (hg.2.1 (hg.1.trans hok)),
          fun _ => ?_, by rw [hmap.2.2.1]; exact hg.2.2.2,
          le_trans hmap.2.2.2.2.2 (max_le h7K (by
            have hpk_g := hg.2.2.1; dsimp only [K, w] at hpk_g ⊢; omega))⟩
        have hextra : ∀ j : Fin U', V.numRegs ≤ j.val →
            ((V.body.mapReg (liftUserReg (U' := U') (by omega))).eval w (2 * x.length + 3) r7).regs (uL j) =
              r5 (uL j) := fun j hj => by
          rw [hmap.2.2.2.2.1 (uL j) (liftUserReg_ne_extra (by omega) j hj), hnotZ j (Or.inr hj)]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hextra rSN (by dsimp only [rSN]; omega),
            userUpd_val_ne hr5 (by dsimp only [rSN, rOff]; omega),
            userUpd_val_ne hr4 (by dsimp only [rSN, rCopies]; omega),
            userUpd_val_ne hr3 (by dsimp only [rSN, rCopy]; omega),
            userUpd_val_ne hr2 (by dsimp only [rSN, rN]; omega), hr1.1]
        · rw [hextra rSC (by dsimp only [rSC]; omega),
            userUpd_val_ne hr5 (by dsimp only [rSC, rOff]; omega),
            userUpd_val_ne hr4 (by dsimp only [rSC, rCopies]; omega),
            userUpd_val_ne hr3 (by dsimp only [rSC, rCopy]; omega), h2c]
        · rw [hextra rSCs (by dsimp only [rSCs]; omega),
            userUpd_val_ne hr5 (by dsimp only [rSCs, rOff]; omega),
            userUpd_val_ne hr4 (by dsimp only [rSCs, rCopies]; omega), h3C]
        · rw [hextra rCurOff (by dsimp only [rCurOff]; omega),
            userUpd_val_ne hr5 (by dsimp only [rCurOff, rOff]; omega), h4o]
        · rw [hextra rDelta (by dsimp only [rDelta]; omega),
            userUpd_val_ne hr5 (by dsimp only [rDelta, rOff]; omega),
            userUpd_val_ne hr4 (by dsimp only [rDelta, rCopies]; omega),
            userUpd_val_ne hr3 (by dsimp only [rDelta, rCopy]; omega),
            userUpd_val_ne hr2 (by dsimp only [rDelta, rN]; omega), hr1.2.2.2.2]
      have htail := WRuns.seq_bool hlifted (P₂ := SavedInv (m + 1)) fun _ r8 hr8 h8K =>
        (wAddU_runs rCurOff rCurOff rDelta w (2 * x.length + 3) r8).mono
          (fun r9 hr9 => ⟨by rw [userUpd_val_ne hr9 (by dsimp only [rSN, rCurOff]; omega), hr8.1],
            by rw [userUpd_val_ne hr9 (by dsimp only [rSC, rCurOff]; omega), hr8.2.1],
            by rw [userUpd_val_ne hr9 (by dsimp only [rSCs, rCurOff]; omega), hr8.2.2.1],
            by rw [userUpd_self hr9, hr8.2.2.2.1, hr8.2.2.2.2]; ring,
            by rw [userUpd_val_ne hr9 (by dsimp only [rDelta, rCurOff]; omega), hr8.2.2.2.2]⟩)
          (by rw [hr8.2.2.2.1, hr8.2.2.2.2])
          (max_le h8K (by rw [hr8.2.2.2.1, hr8.2.2.2.2]; dsimp only [K]; omega))
      rw [Bool.and_true] at htail
      exact htail.mono (fun _ h => h) (by dsimp only [stepOne]; omega) le_rfl
  have hfull : WRuns V'.body w (2 * x.length + 3) r0 wantOk (2 * x.length + 3) (SavedInv k)
      ((k + 1) * ((T x.length + 1) * (C * (R_tot + 1) + w.length + 2) ^ 2 +
        100 * (C + x.length + R_tot + V.numRegs + 20))) K := by
    unfold V' seqAmplifyVerifier seqAmplifyBody
    dsimp only
    have hst : ((T x.length + 1) + 90 * (C + x.length + R_tot + V.numRegs + 20)) + k * stepOne ≤
        (k + 1) * ((T x.length + 1) * (C * (R_tot + 1) + w.length + 2) ^ 2 +
          100 * (C + x.length + R_tot + V.numRegs + 20)) := by
      dsimp only [stepOne]
      have h1 : 1 ≤ (C * (R_tot + 1) + w.length + 2) ^ 2 := Nat.one_le_pow 2 _ (by omega)
      have h2 : T x.length + 1 ≤ (T x.length + 1) * (C * (R_tot + 1) + w.length + 2) ^ 2 :=
        Nat.le_mul_of_pos_right _ h1
      nlinarith only [h2]
    exact (WRuns.seq_true hpre (fun r1 hr1 h1K => hloop k le_rfl r1 hr1 h1K)).mono
      (fun _ h => h) hst (le_of_eq (max_self K))
  exact ⟨hfull.ok_eq, fun h => hfull.inPos_eq (hfull.ok_eq.symm.trans h), hfull.peak_le, hfull.steps_le⟩

/-- **Clocked Sequential Soundness Amplification (`clocked_fl93_seqAmplify`):**
For every `k ≥ 1`, `k`-fold sequential repetition of a clocked public-coin IP verifier multiplies
the round count by `k`, preserves per-round message and coin bit-lengths `(bM, bC)`, adds only
`O(log(k · (n + R · (bM + bC))))` bits of physical `SHL65.OfflineSpaceTM` work space, and raises
both completeness and soundness thresholds to the `k`-th power. -/
theorem clocked_fl93_seqAmplify {T S R bM bC : ℕ → ℕ} {c s : ℚ} {L : Word → Bool}
    (k : ℕ) (hk : 1 ≤ k) (hc0 : 0 ≤ c) (_hs0 : 0 ≤ s)
    (h : InClockedPublicCoinIP T S R bM bC c s L) :
    ∃ T' S' : ℕ → ℕ,
      InClockedPublicCoinIP T' S' (fun n => k * R n) bM bC (c ^ k) (s ^ k) L ∧
      (∀ n, S' n ≤ S n + Nat.clog 2 (k * (R n + 1) + 2) +
        Nat.clog 2 (2 * n + k * R n * (bM n + bC n) + k + 20) + 6) := by
  obtain ⟨V, hRuns, hBnd, hDec⟩ := h
  let V' := seqAmplifyVerifier V k
  obtain ⟨S₀, hS₀, hRE, hBody⟩ := seqAmplifyBody_eval_spec V hRuns k hk
  let WLen (n : ℕ) : ℕ := 2 * n + 2 + k * R n * (bM n + bC n)
  let S' (n : ℕ) : ℕ :=
    S₀ n + Nat.clog 2 (k * (R n + 1) + 2) + Nat.clog 2 (2 * n + k * R n * (bM n + bC n) + k + 20) + 6
  let stepsDir (n : ℕ) : ℕ :=
    (k + 1) * ((T n + 1) * (k * R n + 1 + WLen n + 2) ^ 2 +
      100 * (1 + n + k * R n + V.numRegs + 20))
  let T' (n : ℕ) : ℕ :=
    (5 * n + 6 + stepsDir n) * (2 * (S' n - 1) + 5) + 2 +
    (k + 1) * ((T n + 1) + 100 * (V.numRegs + 25)) +
    22 * (k + 1) * (R n + 1) + k + 30
  have hS'le : ∀ n, S' n ≤ S n + Nat.clog 2 (k * (R n + 1) + 2) +
      Nat.clog 2 (2 * n + k * R n * (bM n + bC n) + k + 20) + 6 := fun n => by
    dsimp only [S']; have := (hS₀ n).2; omega
  have hS'ge : ∀ n, S₀ n ≤ S' n := fun n => by dsimp only [S']; omega
  have hS'pow : ∀ n, 2 ^ (S₀ n - 1) * (k * (R n + 1) + 2) *
      (2 * n + k * R n * (bM n + bC n) + k + 20) * 64 ≤ 2 ^ (S' n - 1) := by
    intro n
    have hS0ge := (hS₀ n).1
    have hEq : S' n - 1 = (S₀ n - 1) + Nat.clog 2 (k * (R n + 1) + 2) +
        Nat.clog 2 (2 * n + k * R n * (bM n + bC n) + k + 20) + 6 := by
      dsimp only [S']; omega
    rw [hEq, pow_add, pow_add, pow_add]
    have hP1 := Nat.le_pow_clog Nat.one_lt_two (k * (R n + 1) + 2)
    have hP2 := Nat.le_pow_clog Nat.one_lt_two (2 * n + k * R n * (bM n + bC n) + k + 20)
    have h26 : (64 : ℕ) = 2 ^ 6 := by decide
    rw [h26]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hP1) hP2)
  have hMCardEq : ∀ n, V'.msgCard n = V.msgBase n ^ (1 * V.msgChunks n) := fun n => by
    dsimp only [V', seqAmplifyVerifier, ClockedPublicCoinIPVerifier.msgCard,
      ClockedPublicCoinIPVerifier.msgBase, ClockedPublicCoinIPVerifier.msgChunks, ParamExpr.eval]
    rw [one_mul]
  have hCCardEq : ∀ n, V'.coinCard n = V.coinBase n ^ (1 * V.coinChunks n) := fun n => by
    dsimp only [V', seqAmplifyVerifier, ClockedPublicCoinIPVerifier.coinCard,
      ClockedPublicCoinIPVerifier.coinBase, ClockedPublicCoinIPVerifier.coinChunks, ParamExpr.eval]
    rw [one_mul]
  have hdecEq : ∀ (x : Word) (hMB : 0 < V.msgBase x.length) (hCB : 0 < V.coinBase x.length)
      (ms : Fin (V'.rounds x.length) → Fin (V'.msgCard x.length))
      (cs : Fin (V'.rounds x.length) → Fin (V'.coinCard x.length)),
      V'.decideAt x ms cs =
        (List.range k).all fun s =>
          if hs : s < k then
            V.decideAt x
              (fun i => ms ⟨s * V.rounds x.length + i.val, by
                have hR' : V'.rounds x.length = k * V.rounds x.length := rfl
                have h1 : (s + 1) * V.rounds x.length ≤ k * V.rounds x.length :=
                  Nat.mul_le_mul_right _ hs
                rw [Nat.add_mul, Nat.one_mul] at h1; rw [hR']; omega⟩)
              (fun i => cs ⟨s * V.rounds x.length + i.val, by
                have hR' : V'.rounds x.length = k * V.rounds x.length := rfl
                have h1 : (s + 1) * V.rounds x.length ≤ k * V.rounds x.length :=
                  Nat.mul_le_mul_right _ hs
                rw [Nat.add_mul, Nat.one_mul] at h1; rw [hR']; omega⟩)
          else true := by
    intro x hMB hCB ms cs
    have hR' : V'.rounds x.length = k * V.rounds x.length := rfl
    have hb := hBody x hMB hCB 1 0 (k * V.rounds x.length) 0 le_rfl (by decide) (by omega)
      (fun i => (ms i).cast (hMCardEq x.length))
      (fun i => (cs i).cast (hCCardEq x.length))
    have hms1 : ∀ i : Fin (k * V.rounds x.length),
        extractCopyFin hMB 1 0 (by decide)
          ((ms ⟨0 + i.val, by rw [hR', Nat.zero_add]; exact i.isLt⟩).cast (hMCardEq x.length)) =
          ms ⟨i.val, by rw [hR']; exact i.isLt⟩ := fun i => by
      apply Fin.ext
      have h1 := congrArg Fin.val
        (extractCopyFin_one hMB ((ms ⟨0 + i.val, by rw [hR', Nat.zero_add]; exact i.isLt⟩).cast (hMCardEq x.length)))
      simp only [Fin.val_cast] at h1
      rw [h1]; exact congrArg (fun idx => (ms idx).val) (Fin.ext (Nat.zero_add i.val))
    have hcs1 : ∀ i : Fin (k * V.rounds x.length),
        extractCopyFin hCB 1 0 (by decide)
          ((cs ⟨0 + i.val, by rw [hR', Nat.zero_add]; exact i.isLt⟩).cast (hCCardEq x.length)) =
          cs ⟨i.val, by rw [hR']; exact i.isLt⟩ := fun i => by
      apply Fin.ext
      have h1 := congrArg Fin.val
        (extractCopyFin_one hCB ((cs ⟨0 + i.val, by rw [hR', Nat.zero_add]; exact i.isLt⟩).cast (hCCardEq x.length)))
      simp only [Fin.val_cast] at h1
      rw [h1]; exact congrArg (fun idx => (cs idx).val) (Fin.ext (Nat.zero_add i.val))
    have hw1 : encInputPrefix x ++
        encIPTranscript (k * V.rounds x.length) (V.msgBase x.length) (1 * V.msgChunks x.length)
          (V.coinBase x.length) (1 * V.coinChunks x.length)
          (fun i => (ms i).cast (hMCardEq x.length))
          (fun i => (cs i).cast (hCCardEq x.length)) =
        encInputPrefix x ++
        encIPTranscript (V'.rounds x.length) (V'.msgBase x.length) (V'.msgChunks x.length)
          (V'.coinBase x.length) (V'.coinChunks x.length) ms cs := by
      congr 1; unfold encIPTranscript; congr 1; funext i
      dsimp only [V', seqAmplifyVerifier, ClockedPublicCoinIPVerifier.msgBase,
        ClockedPublicCoinIPVerifier.msgChunks, ClockedPublicCoinIPVerifier.coinBase,
        ClockedPublicCoinIPVerifier.coinChunks, ParamExpr.eval]
      simp only [one_mul]; rfl
    have hok := hb.1
    dsimp only at hok
    rw [hw1] at hok
    refine hok.trans ?_
    apply congrArg (List.all (List.range k))
    funext s; split_ifs with hs
    · congr 1 <;> funext i
      · exact hms1 ⟨s * V.rounds x.length + i.val, by
          have h1 : (s + 1) * V.rounds x.length ≤ k * V.rounds x.length :=
            Nat.mul_le_mul_right _ hs
          rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩
      · exact hcs1 ⟨s * V.rounds x.length + i.val, by
          have h1 : (s + 1) * V.rounds x.length ≤ k * V.rounds x.length :=
            Nat.mul_le_mul_right _ hs
          rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩
    · rfl
  have hRuns' : V'.RunsWithin T' S' := by
    refine ⟨seqAmplifyBody_wf V hRuns.1 k, hRuns.2.1, S',
      fun n => ⟨by have := (hS₀ n).1; dsimp only [S']; omega, le_rfl⟩,
      fun n => ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · dsimp only [V', seqAmplifyVerifier, ParamExpr.peakBound, ParamExpr.eval]
        have hPow := hS'pow n
        have hS0pos : 1 ≤ 2 ^ (S₀ n - 1) := Nat.one_le_pow _ _ (by decide)
        have hR : V.roundsExpr.eval n ≤ R n := (hBnd n).1
        have hRE1 := (hRE n).1
        have h1 : 2 ^ (S₀ n - 1) ≤ 2 ^ (S' n - 1) :=
          Nat.pow_le_pow_right (by decide) (by have := hS'ge n; omega)
        set P0 := 2 ^ (S₀ n - 1)
        set A := k * (R n + 1) + 2
        set B := 2 * n + k * R n * (bM n + bC n) + k + 20
        have hA : 2 ≤ A := by dsimp only [A]; omega
        have hB : 20 ≤ B := by omega
        have hP0A : A ≤ P0 * A := Nat.le_mul_of_pos_left A hS0pos
        have hP0AB : A * B * 64 ≤ P0 * A * B * 64 :=
          Nat.mul_le_mul_right 64 (Nat.mul_le_mul_right B hP0A)
        have h2 : max n k + 1 ≤ 2 ^ (S' n - 1) := by
          have hmk : max n k + 1 ≤ B := by omega
          nlinarith only [hPow, hP0AB, hmk, hA, hB]
        have h3 : k * V.roundsExpr.eval n + 1 ≤ 2 ^ (S' n - 1) := by
          have hkr : k * V.roundsExpr.eval n + 1 ≤ A := by
            have hmulR := Nat.mul_le_mul_left k hR
            dsimp only [A]; nlinarith only [hmulR, hk]
          nlinarith only [hPow, hP0AB, hkr, hA, hB]
        exact max_le (max_le h2 (le_trans hRE1 h1)) h3
      · dsimp only [V', seqAmplifyVerifier, ParamExpr.stepBound, ParamExpr.eval, T']
        have hRE2 := (hRE n).2
        have hR : V.roundsExpr.eval n ≤ R n := (hBnd n).1
        have hmul : 22 * (k + 1) * (V.roundsExpr.eval n + 1) ≤ 22 * (k + 1) * (R n + 1) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right hR 1)
        have hTle : T n + 1 ≤ (k + 1) * (T n + 1 + 100 * (V.numRegs + 25)) := by nlinarith only []
        omega
    · intro x hMB hCB C c R_tot off hC hc hoff MS CS
      have hMB' : 0 < V.msgBase x.length := hMB
      have hCB' : 0 < V.coinBase x.length := hCB
      have hoff' : off + k * V.rounds x.length ≤ R_tot := hoff
      let ms' : Fin (V'.rounds x.length) → Fin (V'.msgCard x.length) :=
        fun i => extractCopyFin hMB' C c hc (MS ⟨off + i.val, by omega⟩)
      let cs' : Fin (V'.rounds x.length) → Fin (V'.coinCard x.length) :=
        fun i => extractCopyFin hCB' C c hc (CS ⟨off + i.val, by omega⟩)
      have hb := hBody x hMB' hCB' C c R_tot off hC hc hoff' MS CS
      refine ⟨hb.1.trans (hdecEq x hMB' hCB' ms' cs').symm, hb.2.1, ?_, ?_⟩
      · have hS0pos : 1 ≤ 2 ^ (S₀ x.length - 1) := Nat.one_le_pow _ _ (by decide)
        have hPow := hS'pow x.length
        have hS'big : 2 ^ (S₀ x.length - 1) + (2 * x.length + 20) ≤ 2 ^ (S' x.length - 1) := by
          set P0 := 2 ^ (S₀ x.length - 1)
          set A := k * (R x.length + 1) + 2
          set B := 2 * x.length + k * R x.length * (bM x.length + bC x.length) + k + 20
          have hA : 2 ≤ A := by dsimp only [A]; omega
          have hB : 2 * x.length + 20 ≤ B := by omega
          have hP0A : P0 * 2 ≤ P0 * A := Nat.mul_le_mul_left P0 hA
          have hP0AB : P0 * 2 * B * 64 ≤ P0 * A * B * 64 :=
            Nat.mul_le_mul_right 64 (Nat.mul_le_mul_right B hP0A)
          have hB20 : 20 ≤ B := by omega
          nlinarith only [hPow, hP0AB, hS0pos, hB, hB20]
        have h3 : C + x.length + R_tot + 10 ≤ (2 * x.length + 20) * (C * (R_tot + 1) + 1) := by
          have hCR : C + R_tot ≤ 2 * (C * (R_tot + 1)) := by nlinarith only [hC]
          have h1 : 1 ≤ C * (R_tot + 1) + 1 := by omega
          nlinarith only [hCR, h1]
        have hpk : (V'.body.eval
            (encInputPrefix x ++ encIPTranscript R_tot (V'.msgBase x.length) (C * V'.msgChunks x.length)
              (V'.coinBase x.length) (C * V'.coinChunks x.length) MS CS)
            (2 * x.length + 3) (initABIRegs V'.numRegs V'.numRegs_ge x.length c C off)).peak ≤
            2 ^ (S₀ x.length - 1) * (C * (R_tot + 1) + 1) +
            (encInputPrefix x ++ encIPTranscript R_tot (V'.msgBase x.length) (C * V'.msgChunks x.length)
              (V'.coinBase x.length) (C * V'.coinChunks x.length) MS CS).length +
            C + x.length + R_tot + 10 := hb.2.2.1
        have h4 : (2 ^ (S₀ x.length - 1) + (2 * x.length + 20)) * (C * (R_tot + 1) + 1) ≤
            2 ^ (S' x.length - 1) * (C * (R_tot + 1) + 1) := Nat.mul_le_mul_right _ hS'big
        nlinarith only [hpk, h3, h4]
      · have hst := hb.2.2.2
        let wLen := (encInputPrefix x ++ encIPTranscript R_tot (V.msgBase x.length)
          (C * V.msgChunks x.length) (V.coinBase x.length) (C * V.coinChunks x.length) MS CS).length
        have hwge : 2 * x.length + 2 ≤ wLen := by
          dsimp only [wLen]; rw [List.length_append, encInputPrefix_length]; omega
        have hLin : C + x.length + R_tot + V.numRegs + 20 ≤
            (V.numRegs + 25) * (C * (R_tot + 1) + wLen + 2) ^ 2 := by
          have h1 : C + x.length + R_tot + V.numRegs + 20 ≤
              (V.numRegs + 25) * (C * (R_tot + 1) + wLen + 2) := by
            have hCR : C + R_tot ≤ 2 * (C * (R_tot + 1)) := by nlinarith only [hC]
            nlinarith only [hCR, hwge]
          have hsq : C * (R_tot + 1) + wLen + 2 ≤ (C * (R_tot + 1) + wLen + 2) ^ 2 := by nlinarith only []
          exact le_trans h1 (Nat.mul_le_mul_left _ hsq)
        have hT'part : (k + 1) * ((T x.length + 1) + 100 * (V.numRegs + 25)) ≤ T' x.length + 1 := by
          dsimp only [T']; omega
        calc _ ≤ (k + 1) * ((T x.length + 1) * (C * (R_tot + 1) + wLen + 2) ^ 2 +
              100 * ((V.numRegs + 25) * (C * (R_tot + 1) + wLen + 2) ^ 2)) :=
                le_trans hst (Nat.mul_le_mul_left (k + 1) (Nat.add_le_add_left
                  (Nat.mul_le_mul_left 100 hLin) _))
          _ = (k + 1) * ((T x.length + 1) + 100 * (V.numRegs + 25)) *
              (C * (R_tot + 1) + wLen + 2) ^ 2 := by ring
          _ ≤ (T' x.length + 1) * (C * (R_tot + 1) + wLen + 2) ^ 2 :=
              Nat.mul_le_mul_right _ hT'part
    · intro x ms cs
      have hMB : 0 < V.msgBase x.length := (hRuns.2.1 x.length).1
      have hCB : 0 < V.coinBase x.length := (hRuns.2.1 x.length).2
      have hb := hBody x hMB hCB 1 0 (k * V.rounds x.length) 0 le_rfl (by decide) (by omega)
        (fun i => (ms i).cast (hMCardEq x.length))
        (fun i => (cs i).cast (hCCardEq x.length))
      have hw1 : encInputPrefix x ++
          encIPTranscript (k * V.rounds x.length) (V.msgBase x.length) (1 * V.msgChunks x.length)
            (V.coinBase x.length) (1 * V.coinChunks x.length)
            (fun i => (ms i).cast (hMCardEq x.length))
            (fun i => (cs i).cast (hCCardEq x.length)) =
          encInputPrefix x ++
          encIPTranscript (V'.rounds x.length) (V'.msgBase x.length) (V'.msgChunks x.length)
            (V'.coinBase x.length) (V'.coinChunks x.length) ms cs := by
        congr 1; unfold encIPTranscript; congr 1; funext i
        dsimp only [V', seqAmplifyVerifier, ClockedPublicCoinIPVerifier.msgBase,
          ClockedPublicCoinIPVerifier.msgChunks, ClockedPublicCoinIPVerifier.coinBase,
          ClockedPublicCoinIPVerifier.coinChunks, ParamExpr.eval]
        simp only [one_mul]; rfl
      rw [hw1] at hb
      obtain ⟨hR, hbM, hbC⟩ := hBnd x.length
      have hkR : k * V.rounds x.length ≤ k * R x.length := Nat.mul_le_mul_left k hR
      have hwLenLe : (encInputPrefix x ++
          encIPTranscript (V'.rounds x.length) (V'.msgBase x.length) (V'.msgChunks x.length)
            (V'.coinBase x.length) (V'.coinChunks x.length) ms cs).length ≤ WLen x.length := by
        have hlen := encIPTranscript_length (V'.rounds x.length) (V'.msgBase x.length)
          (V'.msgChunks x.length) (V'.coinBase x.length) (V'.coinChunks x.length) ms cs
        have hR_eq : V'.rounds x.length = k * V.rounds x.length := rfl
        have hMB_eq : V'.msgBase x.length = V.msgBase x.length := rfl
        have hMC_eq : V'.msgChunks x.length = V.msgChunks x.length := rfl
        have hCB_eq : V'.coinBase x.length = V.coinBase x.length := rfl
        have hCC_eq : V'.coinChunks x.length = V.coinChunks x.length := rfl
        rw [List.length_append, encInputPrefix_length, hlen, hR_eq, hMB_eq, hMC_eq, hCB_eq, hCC_eq]
        dsimp only [WLen]
        have hprod := Nat.mul_le_mul hkR (Nat.add_le_add hbM hbC)
        omega
      refine ⟨?_, ?_⟩
      · have hPow := hS'pow x.length
        have hS0pos : 1 ≤ 2 ^ (S₀ x.length - 1) := Nat.one_le_pow _ _ (by decide)
        have h1 : 1 * (k * V.rounds x.length + 1) + 1 ≤ k * (R x.length + 1) + 2 := by nlinarith only [hkR]
        have h2 : 2 ^ (S₀ x.length - 1) * (1 * (k * V.rounds x.length + 1) + 1) ≤
            2 ^ (S₀ x.length - 1) * (k * (R x.length + 1) + 2) := Nat.mul_le_mul_left _ h1
        have hW : WLen x.length + 1 + x.length + k * V.rounds x.length + 10 ≤
            2 * (2 * x.length + k * R x.length * (bM x.length + bC x.length) + k + 20) +
              (k * (R x.length + 1) + 2) := by
          dsimp only [WLen]; omega
        have hpk := hb.2.2.1
        set P0 := 2 ^ (S₀ x.length - 1)
        set A := k * (R x.length + 1) + 2
        set B := 2 * x.length + k * R x.length * (bM x.length + bC x.length) + k + 20
        have hPA : 2 ≤ P0 * A := by
          have hA2' : 2 ≤ A := by dsimp only [A]; omega
          nlinarith only [hS0pos, hA2']
        have hA2 : 2 ≤ A := by dsimp only [A]; omega
        have hB20 : 20 ≤ B := by omega
        have hxB : x.length ≤ B := by dsimp only [B]; omega
        have hAle : A ≤ P0 * A := Nat.le_mul_of_pos_left A hS0pos
        have hA : P0 * A + 2 * B + A < 2 ^ (S' x.length - 1) := by
          nlinarith only [hPow, hPA, hA2, hB20, hAle]
        dsimp only [V'] at hpk hwLenLe ⊢
        omega
      · have hst := hb.2.2.2
        have hstLe : (V'.body.eval
            (encInputPrefix x ++ encIPTranscript (V'.rounds x.length) (V'.msgBase x.length)
              (V'.msgChunks x.length) (V'.coinBase x.length) (V'.coinChunks x.length) ms cs)
            (2 * x.length + 3) (initABIRegs V'.numRegs V'.numRegs_ge x.length 0 1 0)).steps ≤
            stepsDir x.length := by
          dsimp only [stepsDir]
          have hB1 : 1 * (k * V.rounds x.length + 1) +
              (encInputPrefix x ++ encIPTranscript (V'.rounds x.length) (V'.msgBase x.length)
                (V'.msgChunks x.length) (V'.coinBase x.length) (V'.coinChunks x.length) ms cs).length + 2 ≤
              k * R x.length + 1 + WLen x.length + 2 := by omega
          have hB1_sq := Nat.pow_le_pow_left hB1 2
          exact le_trans hst (Nat.mul_le_mul_left _ (Nat.add_le_add
            (Nat.mul_le_mul_left _ hB1_sq) (Nat.mul_le_mul_left 100 (by omega))))
        dsimp only [T']
        have hmul := Nat.mul_le_mul_right (2 * (S' x.length - 1) + 5)
          (Nat.add_le_add_left hstLe (5 * x.length + 6))
        omega
  refine ⟨T', S', ⟨V', hRuns', fun n => ?_, fun x => ?_⟩, hS'le⟩
  · obtain ⟨hR, hbM, hbC⟩ := hBnd n
    exact ⟨Nat.mul_le_mul_left k hR, hbM, hbC⟩
  · have hMB : 0 < V.msgBase x.length := (hRuns.2.1 x.length).1
    have hCB : 0 < V.coinBase x.length := (hRuns.2.1 x.length).2
    have hpredEq : ∀ (ms : Fin (k * V.rounds x.length) → Fin (V.msgCard x.length))
        (cs : Fin (k * V.rounds x.length) → Fin (V.coinCard x.length)),
        V'.decideAt x ms cs = seqRepeatPred (V.decideAt x) k ms cs := by
      intro ms cs
      rw [Bool.eq_iff_iff, hdecEq x hMB hCB ms cs, seqRepeatPred_iff_forall, List.all_eq_true]
      constructor
      · intro hall s
        have hs := hall s.val (List.mem_range.mpr s.isLt)
        simp only [s.isLt, ↓reduceDIte] at hs; exact hs
      · intro hall s hsmem
        have hslt : s < k := List.mem_range.mp hsmem
        simp only [hslt, ↓reduceDIte]; exact hall ⟨s, hslt⟩
    have hprobEq : optProverProb (V'.toPublicCoinVerifier hRuns' x) =
        (optProverProb (V.toPublicCoinVerifier hRuns x)) ^ k := by
      have heq1 : optProverProb (V'.toPublicCoinVerifier hRuns' x) =
          optProverProb (seqRepeat (V.toPublicCoinVerifier hRuns x) k) := by
        unfold optProverProb ClockedPublicCoinIPVerifier.toPublicCoinVerifier seqRepeat
        exact congrArg (bellmanVal (V.msgCard x.length) (V.coinCard x.length) _ (k * V.rounds x.length))
          (funext fun ms => funext fun cs => hpredEq ms cs)
      rw [heq1, optProverProb_seqRepeat]
    have hprob_nonneg : 0 ≤ optProverProb (V.toPublicCoinVerifier hRuns x) := by
      unfold optProverProb bellmanVal
      exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
    have hx := hDec x
    rw [hprobEq]
    cases hLx : L x <;> simp only [hLx, Bool.false_eq_true, ↓reduceIte] at hx ⊢
    · exact pow_le_pow_left₀ hprob_nonneg hx k
    · exact pow_le_pow_left₀ hc0 hx k

end BellmanAndAmplification

end PNP.ClockedFL93PublicCoinIPTheorem


