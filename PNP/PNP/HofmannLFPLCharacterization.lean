/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HofmannLFPLCostAndMachine
import PNP.BellantoniCookFPCharacterization

/-!
# First-Order `LFPL₁ = FP` vs. Higher-Order `LFPL` Exponential Stepping-Up (`PNP.HofmannLFPLCharacterization`)

This module completes the formalization of Martin Hofmann's affine resource-bounded programming
language `LFPL` (*LICS 1999*, *POPL 2000*, *ICC 2001*, *Information & Computation* 2003,
*Linear types and non-size-increasing polynomial time computation*), building on:
- `PNP.HofmannLFPLCore` (syntax, affine context splitting, `♢` typing, diamond conservation,
  and the direct diamond-conserving `BinaryMachine → LFPL₁` simulator `simBM_LFPL`),
- `PNP.HofmannLFPLHeapSemantics` (concrete in-place heap semantics, zero-allocation theorem
  `lfpl_zero_allocation_invariant`, CEK abstract machine, and finite value/configuration counting),
- `PNP.HofmannLFPLCostAndMachine` (6-bit additive prefix-tree encodings, credit-potential step and
  peak-value bounds `lfpl1_poly_step_bound` / `higherOrder_lfpl_exp_step_bound`, and the
  `CorePolyTimeFn` single-step CEK compiler `core_cekStepW`).

Unlike earlier bytecode heap-safety verifications of first-order `LFPL` (Beringer, Hofmann,
Momigliano, and Pientka, *LPAR 2003* in Isabelle/HOL) and linear-logic proof-theory libraries
(such as Olivier Laurent's Coq `Yalla`), this development establishes end-to-end physical Turing
machine complexity-class characterizations for both the first-order fragment `LFPL₁` and the
higher-order fragment `LFPL` directly over `PNP.BinaryMachine` and `PNP.BellantoniCookFPCharacterization`.

## Main Results

1. **CEK Peak-Size Bounds & Physical `BinaryMachine` Compilers (`Section 1`):**
   - Proves a uniform quadratic peak-encoding bound `cekBound` on every intermediate CEK state
     (`cekRun_bounded_of_evalLFPLMax`), compiles bounded CEK evaluation into `CorePolyTimeFn` via
     a length-guarded iterator (`core_cekIterWord`, `core_cekIterPairFst`), and derives physical
     polynomial-time `BinaryMachine` soundness (`lfpl1_to_bmPolyTimeFn`,
     `lfpl1_pair_to_bmPolyTimeFn`, `lfpl1_pairToPair_to_bmPolyTimeFn`).
   - Defines physical exponential-time transducers `BMExpTimeFn`, builds a 4-stack exponential
     budget-padding machine `expPadS` chained via `chainTransducer_eval` in front of the
     `BinaryMachine` CEK evaluator, and proves **`higherOrder_to_bmExpTimeFn`**.

2. **Exact `LFPL₁ = FP`, Non-Size-Increasing `FP`, & `BC` / `RamifiedRec` Characterizations
   (`Section 2`):**
   - Lifts the diamond-conserving `BinaryMachine → LFPL₁` simulator `simBM_LFPL p` from
     `PNP.HofmannLFPLCore` to `evalTransducer` and proves exact bidirectional characterizations:
     * **`lfpl1_pure_sound_nonSizeIncreasing_bmFP`**: every pure closed `LFPL₁` word program
       computes a non-size-increasing `BMPolyTimeFn`,
     * **`bmPolyTimeFn_iff_lfpl1_with_poly_diamonds`**: `BMPolyTimeFn F ↔ LFPL1WithPolyDiamonds F`,
     * **`lfpl1_computable_iff_nonSizeIncreasing_bmFP`**:
       `LFPL1ScratchPreserving F ↔ BMPolyTimeFn F ∧ NonSizeIncreasing F`,
     * **`lfpl1_with_poly_diamonds_iff_inBCFunc`** and
       **`lfpl1_with_poly_diamonds_iff_inRamifiedRec`**:
       `LFPL1WithPolyDiamonds F ↔ InBCFunc F ↔ InRamifiedRec F`.

3. **Higher-Order `LFPL` `2^n` Stepping-Up Separation & Grand Synthesis (`Section 3`):**
   - Constructs Hofmann's closed higher-order stepping-up term `expCounterLFPL` (and its word-valued
     wrapper `expCounterWordLFPL`), proves **`higherOrder_lfpl_exponential_lower_bound`** (`≥ 2^n`
     beta-reductions and CEK transitions with zero fresh heap allocations), establishes strict
     separation from all `LFPL₁` polynomial bounds (**`higherOrder_lfpl_computes_exp_steps`**),
     proves the matching `2^{O(n)}` linear-space / `BMExpTimeFn` upper bound
     (**`higherOrder_lfpl_bounded_by_linear_space_exp_time`**), and unifies Theorems 1–3 in
     **`hofmann_lfpl_grand_synthesis`**.
-/

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace PNP.HofmannLFPLCharacterization

open PNP.ClockedSearch
open PNP.BinarySubroutineComposition
open PNP.BinaryBlock
open PNP.BinaryTapeCongruence
open PNP.HeytingRefutationLattice hiding Word
open PNP.HeytingFPBinaryBridge
open PNP.BellantoniCookSafeRecCore hiding Word
open PNP.BellantoniCookFPCharacterization hiding Word
open PNP.HofmannLFPLCore
open PNP.HofmannLFPLHeapSemantics
open PNP.HofmannLFPLCostAndMachine

/-! ## Section 1: CEK Peak-Size Bounds & Physical `BinaryMachine` Compilers -/

section CEKPeakBoundsAndMachines

/-- Monotonicity of `AllStates` under predicate weakening. -/
theorem allStates_mono {C : Type} {step : C → Option C} {P Q : C → Prop}
    (himp : ∀ c, P c → Q c) {a b : C} {t : Nat}
    (h : AllStates step P a t b) : AllStates step Q a t b := by
  induction h with
  | refl hp => exact .refl (himp _ hp)
  | next hp hs _ ih => exact .next (himp _ hp) hs ih

/-- Transitivity of `AllStates` along sequential executions. -/
theorem allStates_trans {C : Type} {step : C → Option C} {P : C → Prop}
    {a b c : C} {t₁ t₂ : Nat}
    (h₁ : AllStates step P a t₁ b) (h₂ : AllStates step P b t₂ c) :
    AllStates step P a (t₁ + t₂) c := by
  induction h₁ with
  | refl _ => simpa only [Nat.zero_add] using h₂
  | next hp hs _ ih =>
      rw [Nat.succ_add]
      exact .next hp hs (ih h₂)

/-- Forget the intermediate state predicate from `AllStates` to recover `Executes`. -/
theorem allStates_executes {C : Type} {step : C → Option C} {P : C → Prop}
    {a b : C} {t : Nat} (h : AllStates step P a t b) : Executes step a t b := by
  induction h with
  | refl _ => exact .refl _
  | next _ hs _ ih => exact .next hs ih

/-- Uniform quadratic peak encoding-length bound for CEK states reached during an `EvalLFPLMax`
derivation of `s` big-step transitions with initial environment length `≤ E`, continuation stack
length `≤ K`, and term/value encoding ceiling `M`. -/
def cekBound (E K M s : Nat) : Nat :=
  K + (s + 1) * (E + (s + 1) * (4 * M + 30)) + 2 * M + 24

private theorem cekBound_mono {E E' K K' M M' s s' : Nat}
    (hE : E ≤ E') (hK : K ≤ K') (hM : M ≤ M') (hs : s ≤ s') :
    cekBound E K M s ≤ cekBound E' K' M' s' := by
  unfold cekBound
  have h1 : (s + 1) * (4 * M + 30) ≤ (s' + 1) * (4 * M' + 30) :=
    Nat.mul_le_mul (Nat.succ_le_succ hs) (by omega)
  have h2 : (s + 1) * (E + (s + 1) * (4 * M + 30)) ≤
      (s' + 1) * (E' + (s' + 1) * (4 * M' + 30)) :=
    Nat.mul_le_mul (Nat.succ_le_succ hs) (by omega)
  omega

private theorem cekBound_step_K {E K K' M s' s : Nat}
    (hK : K' ≤ K + E + 4 * M + 30) (hs : s' + 1 ≤ s) :
    cekBound E K' M s' ≤ cekBound E K M s := by
  have h1 : cekBound E K' M s' ≤ cekBound E (K + E + 4 * M + 30) M (s - 1) :=
    cekBound_mono le_rfl hK le_rfl (by omega)
  refine le_trans h1 ?_
  unfold cekBound
  have hsub : s - 1 + 1 = s := by omega
  rw [hsub]
  have hmul : (s + 1) * (E + (s + 1) * (4 * M + 30)) =
      s * (E + (s + 1) * (4 * M + 30)) + (E + (s + 1) * (4 * M + 30)) := by
    rw [Nat.succ_mul]
  have hmul2 : s * (E + s * (4 * M + 30)) ≤ s * (E + (s + 1) * (4 * M + 30)) :=
    Nat.mul_le_mul_left s (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ s)) E)
  have hlin : 4 * M + 30 ≤ (s + 1) * (4 * M + 30) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos s)
  omega

private theorem cekBound_step_E {E E' K M s' s : Nat}
    (hE : E' ≤ E + (4 * M + 30)) (hs : s' + 1 ≤ s) :
    cekBound E' K M s' ≤ cekBound E K M s := by
  have h1 : cekBound E' K M s' ≤ cekBound (E + (4 * M + 30)) K M (s - 1) :=
    cekBound_mono hE le_rfl le_rfl (by omega)
  refine le_trans h1 ?_
  unfold cekBound
  have hsub : s - 1 + 1 = s := by omega
  rw [hsub]
  have heq : E + (4 * M + 30) + s * (4 * M + 30) = E + (s + 1) * (4 * M + 30) := by
    rw [Nat.succ_mul s]; omega
  rw [heq]
  have hmul : s * (E + (s + 1) * (4 * M + 30)) ≤ (s + 1) * (E + (s + 1) * (4 * M + 30)) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

private theorem cekBound_step_fold {E K K' M w s' s : Nat}
    (hK : K' ≤ K + w * (E + 4 * M + 30)) (hs : w + s' + 1 ≤ s) :
    cekBound E K' M s' ≤ cekBound E K M s := by
  induction w generalizing K' s' s with
  | zero =>
      simp only [Nat.zero_mul, Nat.add_zero] at hK
      exact cekBound_mono le_rfl hK le_rfl (by omega)
  | succ w ih =>
      have hmid : cekBound E K' M s' ≤
          cekBound E (K + w * (E + 4 * M + 30) + E + 4 * M + 30) M s' := by
        apply cekBound_mono le_rfl _ le_rfl le_rfl
        rw [Nat.succ_mul] at hK; omega
      have hst : cekBound E (K + w * (E + 4 * M + 30) + E + 4 * M + 30) M s' ≤
          cekBound E (K + w * (E + 4 * M + 30)) M (s' + 1) :=
        cekBound_step_K le_rfl le_rfl
      exact le_trans (le_trans hmid hst) (ih le_rfl (by omega))

private theorem encTermP_ifB_le (c t f : LFPLTerm) :
    (encTermP c).length ≤ (encTermP (.ifB c t f)).length ∧
    (encTermP t).length ≤ (encTermP (.ifB c t f)).length ∧
    (encTermP f).length ≤ (encTermP (.ifB c t f)).length := by
  simp only [encTermP, List.length_append]; omega

private theorem encTermP_pair_le (e₁ e₂ : LFPLTerm) :
    (encTermP e₁).length ≤ (encTermP (.pair e₁ e₂)).length ∧
    (encTermP e₂).length ≤ (encTermP (.pair e₁ e₂)).length := by
  simp only [encTermP, List.length_append]; omega

private theorem encTermP_letPair_le (e body : LFPLTerm) :
    (encTermP e).length ≤ (encTermP (.letPair e body)).length ∧
    (encTermP body).length ≤ (encTermP (.letPair e body)).length := by
  simp only [encTermP, List.length_append]; omega

private theorem encTermP_caseSum_le (e l r : LFPLTerm) :
    (encTermP e).length ≤ (encTermP (.caseSum e l r)).length ∧
    (encTermP l).length ≤ (encTermP (.caseSum e l r)).length ∧
    (encTermP r).length ≤ (encTermP (.caseSum e l r)).length := by
  simp only [encTermP, List.length_append]; omega

private theorem encTermP_cons_le (d b tl : LFPLTerm) :
    (encTermP d).length ≤ (encTermP (.cons d b tl)).length ∧
    (encTermP b).length ≤ (encTermP (.cons d b tl)).length ∧
    (encTermP tl).length ≤ (encTermP (.cons d b tl)).length := by
  simp only [encTermP, List.length_append]; omega

private theorem encTermP_matchWord_le (e eNil eCons : LFPLTerm) :
    (encTermP e).length ≤ (encTermP (.matchWord e eNil eCons)).length ∧
    (encTermP eNil).length ≤ (encTermP (.matchWord e eNil eCons)).length ∧
    (encTermP eCons).length ≤ (encTermP (.matchWord e eNil eCons)).length := by
  simp only [encTermP, List.length_append]; omega

private theorem encTermP_foldWord_le (w eNil eStep : LFPLTerm) :
    (encTermP w).length ≤ (encTermP (.foldWord w eNil eStep)).length ∧
    (encTermP eNil).length ≤ (encTermP (.foldWord w eNil eStep)).length ∧
    (encTermP eStep).length ≤ (encTermP (.foldWord w eNil eStep)).length := by
  simp only [encTermP, List.length_append]; omega

private theorem encTermP_letIn_le (e body : LFPLTerm) :
    (encTermP e).length ≤ (encTermP (.letIn e body)).length ∧
    (encTermP body).length ≤ (encTermP (.letIn e body)).length := by
  simp only [encTermP, List.length_append]; omega

private theorem encTermP_app_le (fn arg : LFPLTerm) :
    (encTermP fn).length ≤ (encTermP (.app fn arg)).length ∧
    (encTermP arg).length ≤ (encTermP (.app fn arg)).length := by
  simp only [encTermP, List.length_append]; omega

private theorem encWordP_length (w : Word) : (encWordP w).length = 6 * w.length + 6 := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      cases b <;> simp only [encWordP, tagWConsF, tagWConsT, op6, List.length_append,
        List.length_cons, List.length_nil, ih] <;> omega

private theorem encKP_foldFrames_length (eStep : LFPLTerm) (env : List LFPLVal) :
    ∀ (ws : Word) (k : List CEKFrame),
      (encKP (foldFrames eStep env ws k)).length =
        (encKP k).length + ws.length * (18 + (encTermP eStep).length + (encEnvP env).length)
  | [], k => by simp only [foldFrames, List.length_nil, Nat.zero_mul, Nat.add_zero]
  | b :: bs, k => by
      have ih := encKP_foldFrames_length eStep env bs (.foldStep b eStep env :: k)
      have hb : (encValP (.bool b)).length = 6 := by cases b <;> rfl
      have hkf : (encKP (.foldStep b eStep env :: k)).length =
          (encKP k).length + (18 + (encTermP eStep).length + (encEnvP env).length) := by
        simp only [encKP, encFrameP, tagKCons, tagFFoldStep, op6, List.length_append,
          List.length_cons, List.length_nil, hb]
        omega
      simp only [foldFrames, List.length_cons]
      rw [ih, hkf, Nat.succ_mul]
      omega

private theorem cek_unwind_bounded (eNil eStep : LFPLTerm) (env : List LFPLVal)
    {E M : Nat} (hE : (encEnvP env).length ≤ E)
    (heNil : (encTermP eNil).length ≤ M) (heStep : (encTermP eStep).length ≤ M) :
    ∀ (ws : Word) (k : List CEKFrame) (K s : Nat),
      (encKP k).length ≤ K →
      (encWordP ws).length ≤ M →
      ws.length ≤ s →
      AllStates cekStep (fun st => (encCEKP st).length ≤ cekBound E K M s)
        (.apply (.foldUnwind ws eNil eStep env :: k) .unit) (ws.length + 1)
        (.eval eNil env (foldFrames eStep env ws k))
  | [], k, K, s, hK, _, _ => by
      have h1 : (encCEKP (.apply (.foldUnwind [] eNil eStep env :: k) .unit)).length ≤
          cekBound E K M s := by
        simp only [encCEKP, encKP, encFrameP, encWordP, encValP, tagSApply, tagKCons,
          tagFFoldUnwind, tagWNil, tagPPair, tagVUnit, op6, List.length_append, List.length_cons,
          List.length_nil]
        unfold cekBound
        have hmul : E + (4 * M + 30) ≤ (s + 1) * (E + (s + 1) * (4 * M + 30)) :=
          le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos s)) E)
            (Nat.le_mul_of_pos_left _ (Nat.succ_pos s))
        omega
      have h2 : (encCEKP (.eval eNil env k)).length ≤ cekBound E K M s := by
        simp only [encCEKP, tagSEval, op6, List.length_append, List.length_cons, List.length_nil]
        unfold cekBound
        have hmul : E + (4 * M + 30) ≤ (s + 1) * (E + (s + 1) * (4 * M + 30)) :=
          le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos s)) E)
            (Nat.le_mul_of_pos_left _ (Nat.succ_pos s))
        omega
      exact .next h1 rfl (.refl h2)
  | b :: bs, k, K, s, hK, hwM, hws => by
      have hbsM : (encWordP bs).length ≤ M := by
        rw [encWordP_length] at hwM ⊢
        simp only [List.length_cons] at hwM
        omega
      have hK' : (encKP (.foldStep b eStep env :: k)).length ≤ K + E + 4 * M + 30 := by
        have hb : (encValP (.bool b)).length = 6 := by cases b <;> rfl
        simp only [encKP, encFrameP, tagKCons, tagFFoldStep, op6, List.length_append,
          List.length_cons, List.length_nil, hb]
        omega
      have hrest := cek_unwind_bounded eNil eStep env hE heNil heStep bs
        (.foldStep b eStep env :: k) (K + E + 4 * M + 30) (s - 1) hK' hbsM
        (by simp only [List.length_cons] at hws; omega)
      have hrest' := allStates_mono
        (fun st hst => le_trans hst (cekBound_step_K (s := s) le_rfl (by
          simp only [List.length_cons] at hws; omega))) hrest
      have hcur : (encCEKP (.apply (.foldUnwind (b :: bs) eNil eStep env :: k) .unit)).length ≤
          cekBound E K M s := by
        simp only [encCEKP, encKP, encFrameP, encValP, tagSApply, tagKCons, tagFFoldUnwind,
          tagPPair, tagVUnit, op6, List.length_append, List.length_cons, List.length_nil]
        unfold cekBound
        have hmul : E + (4 * M + 30) ≤ (s + 1) * (E + (s + 1) * (4 * M + 30)) :=
          le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos s)) E)
            (Nat.le_mul_of_pos_left _ (Nat.succ_pos s))
        omega
      simpa only [foldFrames, List.length_cons] using .next hcur rfl hrest'

private theorem cek_state_eval_le {E K M s : Nat} {e : LFPLTerm} {ρ : List LFPLVal}
    {k : List CEKFrame} (he : (encTermP e).length ≤ M) (hρ : (encEnvP ρ).length ≤ E)
    (hk : (encKP k).length ≤ K) :
    (encCEKP (.eval e ρ k)).length ≤ cekBound E K M s := by
  simp only [encCEKP, tagSEval, op6, List.length_append, List.length_cons, List.length_nil]
  unfold cekBound
  have hmul : E + (4 * M + 30) ≤ (s + 1) * (E + (s + 1) * (4 * M + 30)) :=
    le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos s)) E)
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos s))
  omega

private theorem cek_state_apply_le {E K M s : Nat} {k : List CEKFrame} {v : LFPLVal}
    (hk : (encKP k).length ≤ K) (hv : (encValP v).length ≤ M) :
    (encCEKP (.apply k v)).length ≤ cekBound E K M s := by
  simp only [encCEKP, tagSApply, op6, List.length_append, List.length_cons, List.length_nil]
  unfold cekBound
  omega

private theorem cek_mid_K {E K M s : Nat} {k : List CEKFrame} {v : LFPLVal}
    (hk : (encKP k).length ≤ K + E + 4 * M + 30) (hv : (encValP v).length ≤ M) (hs : 1 ≤ s) :
    (encCEKP (.apply k v)).length ≤ cekBound E K M s :=
  le_trans (cek_state_apply_le (E := E) (K := K + E + 4 * M + 30) (M := M) (s := 0) hk hv)
    (cekBound_step_K le_rfl hs)

private theorem allStates_lift_K {E K M s' s t : Nat} {a b : CEKState}
    (hs : s' + 1 ≤ s)
    (h : AllStates cekStep (fun st => (encCEKP st).length ≤ cekBound E (K + E + 4 * M + 30) M s')
      a t b) :
    AllStates cekStep (fun st => (encCEKP st).length ≤ cekBound E K M s) a t b :=
  allStates_mono (fun _ hst => le_trans hst (cekBound_step_K le_rfl hs)) h

private theorem allStates_lift_E {E K M s' s t : Nat} {a b : CEKState}
    (hs : s' + 1 ≤ s)
    (h : AllStates cekStep (fun st => (encCEKP st).length ≤ cekBound (E + (4 * M + 30)) K M s')
      a t b) :
    AllStates cekStep (fun st => (encCEKP st).length ≤ cekBound E K M s) a t b :=
  allStates_mono (fun _ hst => le_trans hst (cekBound_step_E le_rfl hs)) h

private theorem allStates_lift_s {E K M s' s t : Nat} {a b : CEKState}
    (hs : s' ≤ s)
    (h : AllStates cekStep (fun st => (encCEKP st).length ≤ cekBound E K M s') a t b) :
    AllStates cekStep (fun st => (encCEKP st).length ≤ cekBound E K M s) a t b :=
  allStates_mono (fun _ hst => le_trans hst (cekBound_mono le_rfl le_rfl le_rfl hs)) h

private theorem allStates_lift_fold {E K M w s' s t : Nat} {a b : CEKState}
    (hs : w + s' + 1 ≤ s)
    (h : AllStates cekStep
      (fun st => (encCEKP st).length ≤ cekBound E (K + w * (E + 4 * M + 30)) M s') a t b) :
    AllStates cekStep (fun st => (encCEKP st).length ≤ cekBound E K M s) a t b :=
  allStates_mono (fun _ hst => le_trans hst (cekBound_step_fold le_rfl hs)) h

mutual
  /-- Peak-state-bounded CEK simulation of `EvalLFPLMax`: every intermediate CEK state satisfies
  `(encCEKP st).length ≤ cekBound E K M steps`. -/
  theorem cek_bounded_of_evalLFPLMax :
      ∀ {ρ : List LFPLVal} {e : LFPLTerm} {v : LFPLVal} {steps vmax : Nat}
        (k : List CEKFrame) (E K M : Nat),
        EvalLFPLMax ρ e v steps vmax →
        12 ≤ M →
        vmax ≤ M →
        (encTermP e).length ≤ M →
        (encEnvP ρ).length ≤ E →
        (encKP k).length ≤ K →
        ∃ t, steps ≤ t ∧ t ≤ 5 * steps ∧
          AllStates cekStep (fun st => (encCEKP st).length ≤ cekBound E K M steps)
            (.eval e ρ k) t (.apply k v)
    | _, _, _, _, _, k, E, K, M, .var hg, _, hvm, heM, hE, hK =>
        ⟨1, le_rfl, by omega,
          .next (cek_state_eval_le heM hE hK) (by simp only [cekStep, hg, Option.map_some])
            (.refl (cek_state_apply_le hK hvm))⟩
    | _, _, _, _, _, k, E, K, M, .unit, hM, _, heM, hE, hK =>
        ⟨1, le_rfl, by omega,
          .next (cek_state_eval_le heM hE hK) rfl
            (.refl (cek_state_apply_le hK (by change 6 ≤ M; omega)))⟩
    | _, _, _, _, _, k, E, K, M, .bLit b, hM, _, heM, hE, hK =>
        ⟨1, le_rfl, by omega,
          .next (cek_state_eval_le heM hE hK) rfl
            (.refl (cek_state_apply_le hK (by cases b <;> (change 6 ≤ M; omega))))⟩
    | _, _, _, _, _, k, E, K, M, @EvalLFPLMax.ifTrue ρ c t f _ _ _ _ _ hc ht,
        hM, hvm, heM, hE, hK => by
        obtain ⟨hcM, htM, _⟩ := encTermP_ifB_le c t f
        have hK1 : (encKP (.ifK t f ρ :: k)).length ≤ K + E + 4 * M + 30 := by
          simp only [encKP, encFrameP, tagKCons, tagFIfK, op6, List.length_append,
            List.length_cons, List.length_nil]
          omega
        obtain ⟨t₁, hl₁, hu₁, ha₁⟩ := cek_bounded_of_evalLFPLMax (.ifK t f ρ :: k) E
          (K + E + 4 * M + 30) M hc hM (le_trans (le_max_left _ _) hvm) (le_trans hcM heM) hE hK1
        obtain ⟨t₂, hl₂, hu₂, ha₂⟩ := cek_bounded_of_evalLFPLMax k E K M ht hM
          (le_trans (le_max_right _ _) hvm) (le_trans htM heM) hE hK
        refine ⟨(t₁ + (t₂ + 1)) + 1, by omega, by omega,
          .next (cek_state_eval_le heM hE hK) rfl
            (allStates_trans (allStates_lift_K (by omega) ha₁)
              (.next (cek_mid_K hK1 (by change 6 ≤ M; omega) (by omega)) rfl
                (allStates_lift_s (by omega) ha₂)))⟩
    | _, _, _, _, _, k, E, K, M, @EvalLFPLMax.ifFalse ρ c t f _ _ _ _ _ hc hf,
        hM, hvm, heM, hE, hK => by
        obtain ⟨hcM, _, hfM⟩ := encTermP_ifB_le c t f
        have hK1 : (encKP (.ifK t f ρ :: k)).length ≤ K + E + 4 * M + 30 := by
          simp only [encKP, encFrameP, tagKCons, tagFIfK, op6, List.length_append,
            List.length_cons, List.length_nil]
          omega
        obtain ⟨t₁, hl₁, hu₁, ha₁⟩ := cek_bounded_of_evalLFPLMax (.ifK t f ρ :: k) E
          (K + E + 4 * M + 30) M hc hM (le_trans (le_max_left _ _) hvm) (le_trans hcM heM) hE hK1
        obtain ⟨t₂, hl₂, hu₂, ha₂⟩ := cek_bounded_of_evalLFPLMax k E K M hf hM
          (le_trans (le_max_right _ _) hvm) (le_trans hfM heM) hE hK
        refine ⟨(t₁ + (t₂ + 1)) + 1, by omega, by omega,
          .next (cek_state_eval_le heM hE hK) rfl
            (allStates_trans (allStates_lift_K (by omega) ha₁)
              (.next (cek_mid_K hK1 (by change 6 ≤ M; omega) (by omega)) rfl
                (allStates_lift_s (by omega) ha₂)))⟩
    | _, _, _, _, _, k, E, K, M, @EvalLFPLMax.pair ρ e₁ e₂ v₁ v₂ _ _ _ _ h₁ h₂,
        hM, hvm, heM, hE, hK => by
        obtain ⟨he₁, he₂⟩ := encTermP_pair_le e₁ e₂
        have hm₁ : _ ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hvm)
        have hm₂ : _ ≤ M := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hvm)
        have hv₁M : (encValP v₁).length ≤ M := le_trans (evalLFPLMax_val_le h₁) hm₁
        have hv₂M : (encValP v₂).length ≤ M := le_trans (evalLFPLMax_val_le h₂) hm₂
        have hpM : (encValP (.pair v₁ v₂)).length ≤ M := le_trans (le_max_left _ _) hvm
        have hK1 : (encKP (.pairL e₂ ρ :: k)).length ≤ K + E + 4 * M + 30 := by
          simp only [encKP, encFrameP, tagKCons, tagFPairL, op6, List.length_append,
            List.length_cons, List.length_nil]
          omega
        have hK2 : (encKP (.pairR v₁ :: k)).length ≤ K + E + 4 * M + 30 := by
          simp only [encKP, encFrameP, tagKCons, tagFPairR, op6, List.length_append,
            List.length_cons, List.length_nil]
          omega
        obtain ⟨t₁, hl₁, hu₁, ha₁⟩ := cek_bounded_of_evalLFPLMax (.pairL e₂ ρ :: k) E
          (K + E + 4 * M + 30) M h₁ hM hm₁ (le_trans he₁ heM) hE hK1
        obtain ⟨t₂, hl₂, hu₂, ha₂⟩ := cek_bounded_of_evalLFPLMax (.pairR v₁ :: k) E
          (K + E + 4 * M + 30) M h₂ hM hm₂ (le_trans he₂ heM) hE hK2
        refine ⟨(t₁ + ((t₂ + 1) + 1)) + 1, by omega, by omega,
          .next (cek_state_eval_le heM hE hK) rfl
            (allStates_trans (allStates_lift_K (by omega) ha₁)
              (.next (cek_mid_K hK1 hv₁M (by omega)) rfl
                (allStates_trans (allStates_lift_K (by omega) ha₂)
                  (.next (cek_mid_K hK2 hv₂M (by omega)) rfl
                    (.refl (cek_state_apply_le hK hpM))))))⟩
    | _, _, _, _, _, k, E, K, M, @EvalLFPLMax.letPair ρ e body v₁ v₂ _ _ _ _ _ h₁ h₂,
        hM, hvm, heM, hE, hK => by
        obtain ⟨he₁, he₂⟩ := encTermP_letPair_le e body
        have hm₁ : _ ≤ M := le_trans (le_max_left _ _) hvm
        have hm₂ : _ ≤ M := le_trans (le_max_right _ _) hvm
        have hpM : (encValP (.pair v₁ v₂)).length ≤ M := le_trans (evalLFPLMax_val_le h₁) hm₁
        have hK1 : (encKP (.letPairK body ρ :: k)).length ≤ K + E + 4 * M + 30 := by
          simp only [encKP, encFrameP, tagKCons, tagFLetPairK, op6, List.length_append,
            List.length_cons, List.length_nil]
          omega
        have hE2 : (encEnvP (v₁ :: v₂ :: ρ)).length ≤ E + (4 * M + 30) := by
          simp only [encValP, tagVPair, op6, List.length_append, List.length_cons,
            List.length_nil] at hpM
          simp only [encEnvP, tagECons, op6, List.length_append, List.length_cons, List.length_nil]
          omega
        obtain ⟨t₁, hl₁, hu₁, ha₁⟩ := cek_bounded_of_evalLFPLMax (.letPairK body ρ :: k) E
          (K + E + 4 * M + 30) M h₁ hM hm₁ (le_trans he₁ heM) hE hK1
        obtain ⟨t₂, hl₂, hu₂, ha₂⟩ := cek_bounded_of_evalLFPLMax k (E + (4 * M + 30)) K M
          h₂ hM hm₂ (le_trans he₂ heM) hE2 hK
        refine ⟨(t₁ + (t₂ + 1)) + 1, by omega, by omega,
          .next (cek_state_eval_le heM hE hK) rfl
            (allStates_trans (allStates_lift_K (by omega) ha₁)
              (.next (cek_mid_K hK1 hpM (by omega)) rfl (allStates_lift_E (by omega) ha₂)))⟩
    | _, _, _, _, _, k, E, K, M, @EvalLFPLMax.inl ρ e v _ _ h₁, hM, hvm, heM, hE, hK => by
        have he₁ : (encTermP e).length ≤ M := by
          simp only [encTermP, List.length_append] at heM; omega
        have hm₁ : _ ≤ M := le_trans (le_max_right _ _) hvm
        have hvM : (encValP v).length ≤ M := le_trans (evalLFPLMax_val_le h₁) hm₁
        have hiM : (encValP (.inl v)).length ≤ M := le_trans (le_max_left _ _) hvm
        have hK1 : (encKP (.inlK :: k)).length ≤ K + E + 4 * M + 30 := by
          simp only [encKP, encFrameP, tagKCons, tagFInlK, op6, List.length_append,
            List.length_cons, List.length_nil]
          omega
        obtain ⟨t₁, hl₁, hu₁, ha₁⟩ := cek_bounded_of_evalLFPLMax (.inlK :: k) E
          (K + E + 4 * M + 30) M h₁ hM hm₁ he₁ hE hK1
        refine ⟨(t₁ + 1) + 1, by omega, by omega,
          .next (cek_state_eval_le heM hE hK) rfl
            (allStates_trans (allStates_lift_K (by omega) ha₁)
              (.next (cek_mid_K hK1 hvM (by omega)) rfl (.refl (cek_state_apply_le hK hiM))))⟩
    | _, _, _, _, _, k, E, K, M, @EvalLFPLMax.inr ρ e v _ _ h₁, hM, hvm, heM, hE, hK => by
        have he₁ : (encTermP e).length ≤ M := by
          simp only [encTermP, List.length_append] at heM; omega
        have hm₁ : _ ≤ M := le_trans (le_max_right _ _) hvm
        have hvM : (encValP v).length ≤ M := le_trans (evalLFPLMax_val_le h₁) hm₁
        have hiM : (encValP (.inr v)).length ≤ M := le_trans (le_max_left _ _) hvm
        have hK1 : (encKP (.inrK :: k)).length ≤ K + E + 4 * M + 30 := by
          simp only [encKP, encFrameP, tagKCons, tagFInrK, op6, List.length_append,
            List.length_cons, List.length_nil]
          omega
        obtain ⟨t₁, hl₁, hu₁, ha₁⟩ := cek_bounded_of_evalLFPLMax (.inrK :: k) E
          (K + E + 4 * M + 30) M h₁ hM hm₁ he₁ hE hK1
        refine ⟨(t₁ + 1) + 1, by omega, by omega,
          .next (cek_state_eval_le heM hE hK) rfl
            (allStates_trans (allStates_lift_K (by omega) ha₁)
              (.next (cek_mid_K hK1 hvM (by omega)) rfl (.refl (cek_state_apply_le hK hiM))))⟩
    | _, _, _, _, _, k, E, K, M, @EvalLFPLMax.caseInl ρ e l r v₁ _ _ _ _ _ h₁ h₂,
        hM, hvm, heM, hE, hK => by
        obtain ⟨he₁, hlM, _⟩ := encTermP_caseSum_le e l r
        have hm₁ : _ ≤ M := le_trans (le_max_left _ _) hvm
        have hm₂ : _ ≤ M := le_trans (le_max_right _ _) hvm
        have hiM : (encValP (.inl v₁)).length ≤ M := le_trans (evalLFPLMax_val_le h₁) hm₁
        have hK1 : (encKP (.caseSumK l r ρ :: k)).length ≤ K + E + 4 * M + 30 := by
          simp only [encKP, encFrameP, tagKCons, tagFCaseSumK, op6, List.length_append,
            List.length_cons, List.length_nil]
          omega
        have hE2 : (encEnvP (v₁ :: ρ)).length ≤ E + (4 * M + 30) := by
          simp only [encValP, tagVInl, op6, List.length_append, List.length_cons,
            List.length_nil] at hiM
          simp only [encEnvP, tagECons, op6, List.length_append, List.length_cons, List.length_nil]
          omega
        obtain ⟨t₁, hl₁, hu₁, ha₁⟩ := cek_bounded_of_evalLFPLMax (.caseSumK l r ρ :: k) E
          (K + E + 4 * M + 30) M h₁ hM hm₁ (le_trans he₁ heM) hE hK1
        obtain ⟨t₂, hl₂, hu₂, ha₂⟩ := cek_bounded_of_evalLFPLMax k (E + (4 * M + 30)) K M
          h₂ hM hm₂ (le_trans hlM heM) hE2 hK
        refine ⟨(t₁ + (t₂ + 1)) + 1, by omega, by omega,
          .next (cek_state_eval_le heM hE hK) rfl
            (allStates_trans (allStates_lift_K (by omega) ha₁)
              (.next (cek_mid_K hK1 hiM (by omega)) rfl (allStates_lift_E (by omega) ha₂)))⟩
    | _, _, _, _, _, k, E, K, M, @EvalLFPLMax.caseInr ρ e l r v₂ _ _ _ _ _ h₁ h₂,
        hM, hvm, heM, hE, hK => by
        obtain ⟨he₁, _, hrM⟩ := encTermP_caseSum_le e l r
        have hm₁ : _ ≤ M := le_trans (le_max_left _ _) hvm
        have hm₂ : _ ≤ M := le_trans (le_max_right _ _) hvm
        have hiM : (encValP (.inr v₂)).length ≤ M := le_trans (evalLFPLMax_val_le h₁) hm₁
        have hK1 : (encKP (.caseSumK l r ρ :: k)).length ≤ K + E + 4 * M + 30 := by
          simp only [encKP, encFrameP, tagKCons, tagFCaseSumK, op6, List.length_append,
            List.length_cons, List.length_nil]
          omega
        have hE2 : (encEnvP (v₂ :: ρ)).length ≤ E + (4 * M + 30) := by
          simp only [encValP, tagVInr, op6, List.length_append, List.length_cons,
            List.length_nil] at hiM
          simp only [encEnvP, tagECons, op6, List.length_append, List.length_cons, List.length_nil]
          omega
        obtain ⟨t₁, hl₁, hu₁, ha₁⟩ := cek_bounded_of_evalLFPLMax (.caseSumK l r ρ :: k) E
          (K + E + 4 * M + 30) M h₁ hM hm₁ (le_trans he₁ heM) hE hK1
        obtain ⟨t₂, hl₂, hu₂, ha₂⟩ := cek_bounded_of_evalLFPLMax k (E + (4 * M + 30)) K M
          h₂ hM hm₂ (le_trans hrM heM) hE2 hK
        refine ⟨(t₁ + (t₂ + 1)) + 1, by omega, by omega,
          .next (cek_state_eval_le heM hE hK) rfl
            (allStates_trans (allStates_lift_K (by omega) ha₁)
              (.next (cek_mid_K hK1 hiM (by omega)) rfl (allStates_lift_E (by omega) ha₂)))⟩
    | _, _, _, _, _, k, E, K, M, .nil, hM, _, heM, hE, hK =>
        ⟨1, le_rfl, by omega,
          .next (cek_state_eval_le heM hE hK) rfl
            (.refl (cek_state_apply_le hK (by change 12 ≤ M; omega)))⟩
    | _, _, _, _, _, k, E, K, M, @EvalLFPLMax.cons ρ d b tl bit ws _ _ _ _ _ _ h₁ h₂ h₃,
        hM, hvm, heM, hE, hK => by
        obtain ⟨hdM, hbM, htlM⟩ := encTermP_cons_le d b tl
        have hm₁ : _ ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hvm)
        have hm₂ : _ ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) hvm))
        have hm₃ : _ ≤ M := le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) hvm))
        have hwsM : (encValP (.word ws)).length ≤ M := le_trans (evalLFPLMax_val_le h₃) hm₃
        have hwM : (encValP (.word (bit :: ws))).length ≤ M := le_trans (le_max_left _ _) hvm
        have hK1 : (encKP (.consD b tl ρ :: k)).length ≤ K + E + 4 * M + 30 := by
          simp only [encKP, encFrameP, tagKCons, tagFConsD, op6, List.length_append,
            List.length_cons, List.length_nil]
          omega
        have hK2 : (encKP (.consB tl ρ :: k)).length ≤ K + E + 4 * M + 30 := by
          simp only [encKP, encFrameP, tagKCons, tagFConsB, op6, List.length_append,
            List.length_cons, List.length_nil]
          omega
        have hK3 : (encKP (.consT bit :: k)).length ≤ K + E + 4 * M + 30 := by
          cases bit <;> (simp only [encKP, encFrameP, tagKCons, tagFConsTF, tagFConsTT, op6,
            List.length_append, List.length_cons, List.length_nil]; omega)
        obtain ⟨t₁, hl₁, hu₁, ha₁⟩ := cek_bounded_of_evalLFPLMax (.consD b tl ρ :: k) E
          (K + E + 4 * M + 30) M h₁ hM hm₁ (le_trans hdM heM) hE hK1
        obtain ⟨t₂, hl₂, hu₂, ha₂⟩ := cek_bounded_of_evalLFPLMax (.consB tl ρ :: k) E
          (K + E + 4 * M + 30) M h₂ hM hm₂ (le_trans hbM heM) hE hK2
        obtain ⟨t₃, hl₃, hu₃, ha₃⟩ := cek_bounded_of_evalLFPLMax (.consT bit :: k) E
          (K + E + 4 * M + 30) M h₃ hM hm₃ (le_trans htlM heM) hE hK3
        refine ⟨(t₁ + ((t₂ + ((t₃ + 1) + 1)) + 1)) + 1, by omega, by omega,
          .next (cek_state_eval_le heM hE hK) rfl
            (allStates_trans (allStates_lift_K (by omega) ha₁)
              (.next (cek_mid_K hK1 (by change 6 ≤ M; omega) (by omega)) rfl
                (allStates_trans (allStates_lift_K (by omega) ha₂)
                  (.next (cek_mid_K hK2 (by cases bit <;> (change 6 ≤ M; omega)) (by omega)) rfl
                    (allStates_trans (allStates_lift_K (by omega) ha₃)
                      (.next (cek_mid_K hK3 hwsM (by omega)) rfl
                        (.refl (cek_state_apply_le hK hwM))))))))⟩
    | _, _, _, _, _, k, E, K, M, @EvalLFPLMax.matchNil ρ e eNil eCons _ _ _ _ _ h₁ h₂,
        hM, hvm, heM, hE, hK => by
        obtain ⟨he₁, heN, _⟩ := encTermP_matchWord_le e eNil eCons
        have hK1 : (encKP (.matchWordK eNil eCons ρ :: k)).length ≤ K + E + 4 * M + 30 := by
          simp only [encKP, encFrameP, tagKCons, tagFMatchWordK, op6, List.length_append,
            List.length_cons, List.length_nil]
          omega
        obtain ⟨t₁, hl₁, hu₁, ha₁⟩ := cek_bounded_of_evalLFPLMax (.matchWordK eNil eCons ρ :: k) E
          (K + E + 4 * M + 30) M h₁ hM (le_trans (le_max_left _ _) hvm) (le_trans he₁ heM) hE hK1
        obtain ⟨t₂, hl₂, hu₂, ha₂⟩ := cek_bounded_of_evalLFPLMax k E K M h₂ hM
          (le_trans (le_max_right _ _) hvm) (le_trans heN heM) hE hK
        refine ⟨(t₁ + (t₂ + 1)) + 1, by omega, by omega,
          .next (cek_state_eval_le heM hE hK) rfl
            (allStates_trans (allStates_lift_K (by omega) ha₁)
              (.next (cek_mid_K hK1 (by change 12 ≤ M; omega) (by omega)) rfl
                (allStates_lift_s (by omega) ha₂)))⟩
    | _, _, _, _, _, k, E, K, M, @EvalLFPLMax.matchCons ρ e eNil eCons b ws _ _ _ _ _ h₁ h₂,
        hM, hvm, heM, hE, hK => by
        obtain ⟨he₁, _, heC⟩ := encTermP_matchWord_le e eNil eCons
        have hm₁ : _ ≤ M := le_trans (le_max_left _ _) hvm
        have hm₂ : _ ≤ M := le_trans (le_max_right _ _) hvm
        have hwM : (encValP (.word (b :: ws))).length ≤ M := le_trans (evalLFPLMax_val_le h₁) hm₁
        have hK1 : (encKP (.matchWordK eNil eCons ρ :: k)).length ≤ K + E + 4 * M + 30 := by
          simp only [encKP, encFrameP, tagKCons, tagFMatchWordK, op6, List.length_append,
            List.length_cons, List.length_nil]
          omega
        have hE2 : (encEnvP (.diamond :: .bool b :: .word ws :: ρ)).length ≤ E + (4 * M + 30) := by
          have hb : (encValP (.bool b)).length = 6 := by cases b <;> rfl
          have hd : (encValP .diamond).length = 6 := rfl
          have hws : (encValP (.word ws)).length ≤ M := by
            simp only [encValP, tagVWord, op6, List.length_append, List.length_cons,
              List.length_nil, encWordP_length] at hwM ⊢
            omega
          simp only [encEnvP, tagECons, op6, List.length_append, List.length_cons, List.length_nil,
            hb, hd]
          omega
        obtain ⟨t₁, hl₁, hu₁, ha₁⟩ := cek_bounded_of_evalLFPLMax (.matchWordK eNil eCons ρ :: k) E
          (K + E + 4 * M + 30) M h₁ hM hm₁ (le_trans he₁ heM) hE hK1
        obtain ⟨t₂, hl₂, hu₂, ha₂⟩ := cek_bounded_of_evalLFPLMax k (E + (4 * M + 30)) K M
          h₂ hM hm₂ (le_trans heC heM) hE2 hK
        refine ⟨(t₁ + (t₂ + 1)) + 1, by omega, by omega,
          .next (cek_state_eval_le heM hE hK) rfl
            (allStates_trans (allStates_lift_K (by omega) ha₁)
              (.next (cek_mid_K hK1 hwM (by omega)) rfl (allStates_lift_E (by omega) ha₂)))⟩
    | _, _, _, _, _, k, E, K, M,
        @EvalLFPLMax.foldWord ρ w eNil eStep ws v₀ _ s₁ s₂ s₃ m₁ m₂ m₃ h₁ h₂ h₃,
        hM, hvm, heM, hE, hK => by
        obtain ⟨hwT, heN, heS⟩ := encTermP_foldWord_le w eNil eStep
        have hm₁ : m₁ ≤ M := le_trans (le_max_left _ _) hvm
        have hm₂ : m₂ ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hvm)
        have hm₃ : m₃ ≤ M := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hvm)
        have hwValM : (encValP (.word ws)).length ≤ M := le_trans (evalLFPLMax_val_le h₁) hm₁
        have hwsWordM : (encWordP ws).length ≤ M := by
          simp only [encValP, tagVWord, op6, List.length_append, List.length_cons,
            List.length_nil] at hwValM
          omega
        have hwsLe : ws.length ≤ s₃ := evalFold_len_le (evalFoldMax_to_evalFold h₃)
        have hK1 : (encKP (.foldW eNil eStep ρ :: k)).length ≤ K + E + 4 * M + 30 := by
          simp only [encKP, encFrameP, tagKCons, tagFFoldW, op6, List.length_append,
            List.length_cons, List.length_nil]
          omega
        have hKf : (encKP (foldFrames eStep ρ ws k)).length ≤ K + ws.length * (E + 4 * M + 30) := by
          rw [encKP_foldFrames_length]
          have hstep : 18 + (encTermP eStep).length + (encEnvP ρ).length ≤ E + 4 * M + 30 := by omega
          have hmul := Nat.mul_le_mul_left ws.length hstep
          omega
        obtain ⟨t₁, hl₁, hu₁, ha₁⟩ := cek_bounded_of_evalLFPLMax (.foldW eNil eStep ρ :: k) E
          (K + E + 4 * M + 30) M h₁ hM hm₁ (le_trans hwT heM) hE hK1
        have hunw := cek_unwind_bounded eNil eStep ρ hE (le_trans heN heM) (le_trans heS heM)
          ws k K (1 + s₁ + s₂ + s₃) hK hwsWordM (by omega)
        obtain ⟨t₂, hl₂, hu₂, ha₂⟩ := cek_bounded_of_evalLFPLMax (foldFrames eStep ρ ws k) E
          (K + ws.length * (E + 4 * M + 30)) M h₂ hM hm₂ (le_trans heN heM) hE hKf
        obtain ⟨t₃, hl₃, hu₃, ha₃⟩ := cek_bounded_of_evalFoldMax k E K M h₃ hM hm₃
          (le_trans heS heM) hE hK
        refine ⟨(t₁ + (((ws.length + 1) + (t₂ + t₃)) + 1)) + 1, by omega, by omega,
          .next (cek_state_eval_le heM hE hK) rfl
            (allStates_trans (allStates_lift_K (by omega) ha₁)
              (.next (cek_mid_K hK1 hwValM (by omega)) rfl
                (allStates_trans hunw
                  (allStates_trans (allStates_lift_fold (by omega) ha₂)
                    (allStates_lift_s (by omega) ha₃)))))⟩
    | _, _, _, _, _, k, E, K, M, @EvalLFPLMax.dupScalar ρ e v _ _ h₁, hM, hvm, heM, hE, hK => by
        have he₁ : (encTermP e).length ≤ M := by
          simp only [encTermP, List.length_append] at heM; omega
        have hm₁ : _ ≤ M := le_trans (le_max_right _ _) hvm
        have hvM : (encValP v).length ≤ M := le_trans (evalLFPLMax_val_le h₁) hm₁
        have hpM : (encValP (.pair v v)).length ≤ M := le_trans (le_max_left _ _) hvm
        have hK1 : (encKP (.dupScalarK :: k)).length ≤ K + E + 4 * M + 30 := by
          simp only [encKP, encFrameP, tagKCons, tagFDupK, op6, List.length_append,
            List.length_cons, List.length_nil]
          omega
        obtain ⟨t₁, hl₁, hu₁, ha₁⟩ := cek_bounded_of_evalLFPLMax (.dupScalarK :: k) E
          (K + E + 4 * M + 30) M h₁ hM hm₁ he₁ hE hK1
        refine ⟨(t₁ + 1) + 1, by omega, by omega,
          .next (cek_state_eval_le heM hE hK) rfl
            (allStates_trans (allStates_lift_K (by omega) ha₁)
              (.next (cek_mid_K hK1 hvM (by omega)) rfl (.refl (cek_state_apply_le hK hpM))))⟩
    | _, _, _, _, _, k, E, K, M, @EvalLFPLMax.letIn ρ e body v₁ _ _ _ _ _ h₁ h₂,
        hM, hvm, heM, hE, hK => by
        obtain ⟨he₁, he₂⟩ := encTermP_letIn_le e body
        have hm₁ : _ ≤ M := le_trans (le_max_left _ _) hvm
        have hm₂ : _ ≤ M := le_trans (le_max_right _ _) hvm
        have hv₁M : (encValP v₁).length ≤ M := le_trans (evalLFPLMax_val_le h₁) hm₁
        have hK1 : (encKP (.letInK body ρ :: k)).length ≤ K + E + 4 * M + 30 := by
          simp only [encKP, encFrameP, tagKCons, tagFLetInK, op6, List.length_append,
            List.length_cons, List.length_nil]
          omega
        have hE2 : (encEnvP (v₁ :: ρ)).length ≤ E + (4 * M + 30) := by
          simp only [encEnvP, tagECons, op6, List.length_append, List.length_cons, List.length_nil]
          omega
        obtain ⟨t₁, hl₁, hu₁, ha₁⟩ := cek_bounded_of_evalLFPLMax (.letInK body ρ :: k) E
          (K + E + 4 * M + 30) M h₁ hM hm₁ (le_trans he₁ heM) hE hK1
        obtain ⟨t₂, hl₂, hu₂, ha₂⟩ := cek_bounded_of_evalLFPLMax k (E + (4 * M + 30)) K M
          h₂ hM hm₂ (le_trans he₂ heM) hE2 hK
        refine ⟨(t₁ + (t₂ + 1)) + 1, by omega, by omega,
          .next (cek_state_eval_le heM hE hK) rfl
            (allStates_trans (allStates_lift_K (by omega) ha₁)
              (.next (cek_mid_K hK1 hv₁M (by omega)) rfl (allStates_lift_E (by omega) ha₂)))⟩
    | _, _, _, _, _, k, E, K, M, .lam _ _ _, _, hvm, heM, hE, hK =>
        ⟨1, le_rfl, by omega,
          .next (cek_state_eval_le heM hE hK) rfl (.refl (cek_state_apply_le hK hvm))⟩
    | _, _, _, _, _, k, E, K, M,
        @EvalLFPLMax.app ρ env fn arg body va _ _ _ _ _ _ _ h₁ h₂ h₃, hM, hvm, heM, hE, hK => by
        obtain ⟨hfnM, hargM⟩ := encTermP_app_le fn arg
        have hm₁ : _ ≤ M := le_trans (le_max_left _ _) hvm
        have hm₂ : _ ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hvm)
        have hm₃ : _ ≤ M := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hvm)
        have hclM : (encValP (.clos env body)).length ≤ M := le_trans (evalLFPLMax_val_le h₁) hm₁
        have hvaM : (encValP va).length ≤ M := le_trans (evalLFPLMax_val_le h₂) hm₂
        have henvM : (encEnvP env).length ≤ M ∧ (encTermP body).length ≤ M := by
          simp only [encValP, tagVClos, op6, List.length_append, List.length_cons,
            List.length_nil] at hclM
          omega
        have hK1 : (encKP (.appFn arg ρ :: k)).length ≤ K + E + 4 * M + 30 := by
          simp only [encKP, encFrameP, tagKCons, tagFAppFn, op6, List.length_append,
            List.length_cons, List.length_nil]
          omega
        have hK2 : (encKP (.appArg (.clos env body) :: k)).length ≤ K + E + 4 * M + 30 := by
          simp only [encKP, encFrameP, tagKCons, tagFAppArg, op6, List.length_append,
            List.length_cons, List.length_nil]
          omega
        have hE3 : (encEnvP (va :: env)).length ≤ E + (4 * M + 30) := by
          simp only [encEnvP, tagECons, op6, List.length_append, List.length_cons, List.length_nil]
          omega
        obtain ⟨t₁, hl₁, hu₁, ha₁⟩ := cek_bounded_of_evalLFPLMax (.appFn arg ρ :: k) E
          (K + E + 4 * M + 30) M h₁ hM hm₁ (le_trans hfnM heM) hE hK1
        obtain ⟨t₂, hl₂, hu₂, ha₂⟩ := cek_bounded_of_evalLFPLMax (.appArg (.clos env body) :: k) E
          (K + E + 4 * M + 30) M h₂ hM hm₂ (le_trans hargM heM) hE hK2
        obtain ⟨t₃, hl₃, hu₃, ha₃⟩ := cek_bounded_of_evalLFPLMax k (E + (4 * M + 30)) K M
          h₃ hM hm₃ henvM.2 hE3 hK
        refine ⟨(t₁ + ((t₂ + (t₃ + 1)) + 1)) + 1, by omega, by omega,
          .next (cek_state_eval_le heM hE hK) rfl
            (allStates_trans (allStates_lift_K (by omega) ha₁)
              (.next (cek_mid_K hK1 hclM (by omega)) rfl
                (allStates_trans (allStates_lift_K (by omega) ha₂)
                  (.next (cek_mid_K hK2 hvaM (by omega)) rfl
                    (allStates_lift_E (by omega) ha₃)))))⟩

  /-- Companion peak-state-bounded CEK simulation of `EvalFoldMax`. -/
  theorem cek_bounded_of_evalFoldMax :
      ∀ {ρ : List LFPLVal} {eStep : LFPLTerm} {ws : Word} {v₀ v : LFPLVal} {steps vmax : Nat}
        (k : List CEKFrame) (E K M : Nat),
        EvalFoldMax ρ eStep ws v₀ v steps vmax →
        12 ≤ M →
        vmax ≤ M →
        (encTermP eStep).length ≤ M →
        (encEnvP ρ).length ≤ E →
        (encKP k).length ≤ K →
        ∃ t, steps ≤ t ∧ t + ws.length ≤ 5 * steps ∧
          AllStates cekStep (fun st => (encCEKP st).length ≤ cekBound E K M steps)
            (.apply (foldFrames eStep ρ ws k) v₀) t (.apply k v)
    | _, _, _, _, _, _, _, k, E, K, M, .nil, _, hvm, _, _, hK =>
        ⟨0, le_rfl, le_rfl, .refl (cek_state_apply_le hK hvm)⟩
    | _, _, _, _, _, _, _, k, E, K, M,
        @EvalFoldMax.cons ρ eStep b bs _ acc _ _ _ _ _ hf hst, hM, hvm, heS, hE, hK => by
        have hm₁ : _ ≤ M := le_trans (le_max_left _ _) hvm
        have hm₂ : _ ≤ M := le_trans (le_max_right _ _) hvm
        have haccM : (encValP acc).length ≤ M := le_trans (evalFoldMax_val_le hf) hm₁
        have hb : (encValP (.bool b)).length = 6 := by cases b <;> rfl
        have hd : (encValP .diamond).length = 6 := rfl
        have hK1 : (encKP (.foldStep b eStep ρ :: k)).length ≤ K + E + 4 * M + 30 := by
          simp only [encKP, encFrameP, tagKCons, tagFFoldStep, op6, List.length_append,
            List.length_cons, List.length_nil, hb]
          omega
        have hE2 : (encEnvP (.diamond :: .bool b :: acc :: ρ)).length ≤ E + (4 * M + 30) := by
          simp only [encEnvP, tagECons, op6, List.length_append, List.length_cons, List.length_nil,
            hb, hd]
          omega
        obtain ⟨t₁, hl₁, hu₁, ha₁⟩ := cek_bounded_of_evalFoldMax (.foldStep b eStep ρ :: k) E
          (K + E + 4 * M + 30) M hf hM hm₁ heS hE hK1
        obtain ⟨t₂, hl₂, hu₂, ha₂⟩ := cek_bounded_of_evalLFPLMax k (E + (4 * M + 30)) K M
          hst hM hm₂ heS hE2 hK
        refine ⟨t₁ + (t₂ + 1), by omega, by simp only [List.length_cons]; omega,
          allStates_trans (allStates_lift_K (by omega) ha₁)
            (.next (cek_mid_K hK1 haccM (by omega)) rfl (allStates_lift_E (by omega) ha₂))⟩
end

/-- Top-level peak-state-bounded CEK execution theorem for `EvalLFPLMax`. -/
theorem cekRun_bounded_of_evalLFPLMax {ρ : List LFPLVal} {e : LFPLTerm} {v : LFPLVal}
    {steps vmax : Nat} (h : EvalLFPLMax ρ e v steps vmax) :
    let E := (encEnvP ρ).length
    let M := max (encTermP e).length vmax + 12
    ∃ t, steps + 1 ≤ t ∧ t ≤ 5 * steps + 1 ∧
      AllStates cekStep (fun st => (encCEKP st).length ≤ cekBound E 6 M steps)
        (.eval e ρ []) t (.done v) := by
  intro E M
  have hM : 12 ≤ M := Nat.le_add_left 12 _
  have hvm : vmax ≤ M := le_trans (le_max_right _ _) (Nat.le_add_right _ 12)
  have heM : (encTermP e).length ≤ M := le_trans (le_max_left _ _) (Nat.le_add_right _ 12)
  have hK : (encKP []).length ≤ 6 := le_rfl
  obtain ⟨t, hl, hu, hall⟩ := cek_bounded_of_evalLFPLMax [] E 6 M h hM hvm heM le_rfl hK
  have hvM : (encValP v).length ≤ M := le_trans (evalLFPLMax_val_le h) hvm
  have hfin : (encCEKP (.done v)).length ≤ cekBound E 6 M steps := by
    simp only [encCEKP, tagSDone, op6, List.length_append, List.length_cons, List.length_nil]
    unfold cekBound; omega
  have happ : (encCEKP (.apply [] v)).length ≤ cekBound E 6 M steps := cek_state_apply_le hK hvM
  exact ⟨t + 1, by omega, by omega, allStates_trans hall (.next happ rfl (.refl hfin))⟩

/-! ### Guarded `CorePolyTimeFn` CEK Iterator & `LFPL₁ → BMPolyTimeFn` -/

private def lenLeStep (_ : Bool) (acc _ : Word) : Word :=
  let rem := fstWord acc
  if rem.isEmpty then pairWord [] [false]
  else pairWord rem.tail (sndWord acc)

private theorem lenLe_foldl :
    ∀ (a b : Word) (ok : Bool),
      a.foldl (fun acc bit => lenLeStep bit acc (pairWord a b)) (pairWord b [ok]) =
        pairWord (b.drop a.length) [ok && decide (a.length ≤ b.length)]
  | [], b, ok => by simp only [List.foldl_nil, List.length_nil, List.drop_zero, Nat.zero_le,
      decide_true, Bool.and_true]
  | x :: xs, [], ok => by
      have aux : ∀ (ys : Word) (u : Word),
          ys.foldl (fun acc bit => lenLeStep bit acc u) (pairWord [] [false]) =
            pairWord [] [false] := by
        intro ys u; induction ys with
        | nil => rfl
        | cons bit ys' ih =>
            have hs : lenLeStep bit (pairWord [] [false]) u = pairWord [] [false] := by
              simp only [lenLeStep, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte]
            rw [List.foldl_cons, hs]
            exact ih
      have hs0 : lenLeStep x (pairWord [] [ok]) (pairWord (x :: xs) []) = pairWord [] [false] := by
        simp only [lenLeStep, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte]
      rw [List.foldl_cons, hs0, aux xs (pairWord (x :: xs) [])]
      simp only [List.drop_nil, List.length_cons, List.length_nil,
        show ¬(xs.length + 1 ≤ 0) by omega, decide_false, Bool.and_false]
  | x :: xs, y :: ys, ok => by
      have hs0 : lenLeStep x (pairWord (y :: ys) [ok]) (pairWord (x :: xs) (y :: ys)) =
          pairWord ys [ok] := by
        simp only [lenLeStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
          Bool.false_eq_true, ↓reduceIte, List.tail_cons]
      rw [List.foldl_cons, hs0]
      have hsame : xs.foldl (fun acc bit => lenLeStep bit acc (pairWord (x :: xs) (y :: ys)))
          (pairWord ys [ok]) =
          xs.foldl (fun acc bit => lenLeStep bit acc (pairWord xs ys)) (pairWord ys [ok]) := rfl
      rw [hsame, lenLe_foldl xs ys ok]
      simp only [List.length_cons, List.drop_succ_cons]
      have hle : decide (xs.length ≤ ys.length) = decide (xs.length + 1 ≤ ys.length + 1) := by
        by_cases h : xs.length ≤ ys.length <;> simp [h]
      rw [hle]

/-- Word-level length comparison predicate `a.length ≤ b.length` encoded as a 1-bit Boolean word. -/
def lenLeW (a b : Word) : Bool := decide (a.length ≤ b.length)

/-- `lenLeW` is computable in `CorePolyTimeFn`. -/
theorem core_lenLeW : CorePolyTimeFn (fun z => [lenLeW (fstWord z) (sndWord z)]) := by
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hok := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun p =>
      lenLeStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) (core_const (pairWord [] [false]))
      (core_pair (core_tailW_of hrem) hok)).of_eq fun p => by
      dsimp only [lenLeStep]; cases fstWord (fstWord (sndWord p)) <;> rfl
  have hloop := core_loopBits_bounded core_fst (core_pair core_snd (core_const [true])) hstep
    (fun u acc => ∃ rem ok, acc = pairWord rem [ok] ∧ rem.length ≤ (sndWord u).length) 4 1
    (fun u => ⟨sndWord u, true, rfl, le_rfl⟩)
    (fun u _ acc ⟨rem, ok, hacc, hl⟩ => by
      subst hacc
      have hsnd : (sndWord u).length ≤ u.length := sndWord_length_le u
      refine ⟨by rw [pairWord_length, Nat.pow_one]; simp only [List.length_singleton]; omega, ?_⟩
      cases rem with
      | nil =>
          exact ⟨[], false, by simp only [lenLeStep, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte],
            Nat.zero_le _⟩
      | cons _ rs =>
          exact ⟨rs, ok, by simp only [lenLeStep, fstWord_pairWord, sndWord_pairWord,
            List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons],
            by simp only [List.length_cons] at hl; omega⟩)
  exact (core_snd_of hloop).of_eq fun z => by
    have hsame : (fstWord z).foldl (fun acc bit => lenLeStep bit acc z)
        (pairWord (sndWord z) [true]) =
        (fstWord z).foldl (fun acc bit => lenLeStep bit acc (pairWord (fstWord z) (sndWord z)))
          (pairWord (sndWord z) [true]) := rfl
    rw [hsame, lenLe_foldl]
    simp only [sndWord_pairWord, Bool.true_and, lenLeW]

/-- Single size-guarded CEK transition on word encodings: advances `stW` via `cekStepW` only if the
resulting state encoding fits within `bud.length`, preserving the invariant `|acc| ≤ |bud|`. -/
def cekStepGuarded (stW bud : Word) : Word :=
  let nxt := cekStepW stW
  if lenLeW nxt bud then nxt else stW

private theorem cekStepGuarded_len_le {stW bud : Word} (h : stW.length ≤ bud.length) :
    (cekStepGuarded stW bud).length ≤ bud.length := by
  unfold cekStepGuarded lenLeW
  by_cases hn : (cekStepW stW).length ≤ bud.length
  · simp only [hn, decide_true, ↓reduceIte]
  · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]; exact h

private theorem cekStepGuarded_foldl_done (v : LFPLVal) (bud : Word)
    (hlen : (encCEKP (.done v)).length ≤ bud.length) :
    ∀ xs : Word,
      xs.foldl (fun acc _ => cekStepGuarded acc bud) (encCEKP (.done v)) = encCEKP (.done v)
  | [] => rfl
  | _ :: xs => by
      simp only [List.foldl_cons, cekStepGuarded, cekStepW_enc, cekStep, lenLeW, hlen, decide_true,
        ↓reduceIte]
      exact cekStepGuarded_foldl_done v bud hlen xs

private theorem cekStepGuarded_foldl_allStates_aux {st st' : CEKState} {v : LFPLVal} {t : Nat}
    {bud : Word}
    (hall : AllStates cekStep (fun s => (encCEKP s).length ≤ bud.length) st t st') :
    st' = .done v →
    ∀ xs : Word, t ≤ xs.length →
      xs.foldl (fun acc _ => cekStepGuarded acc bud) (encCEKP st) = encCEKP (.done v) := by
  induction hall with
  | refl hp =>
      intro hdone xs _
      subst hdone
      exact cekStepGuarded_foldl_done v bud hp xs
  | @next c c' final t' hp hst hrest ih =>
      intro hdone xs hle
      cases xs with
      | nil => simp only [List.length_nil] at hle; omega
      | cons _ xs' =>
          have hp' : (encCEKP c').length ≤ bud.length := by
            cases hrest with
            | refl h => exact h
            | next h _ _ => exact h
          simp only [List.foldl_cons, cekStepGuarded, cekStepW_enc, hst, lenLeW, hp', decide_true,
            ↓reduceIte]
          exact ih hdone xs' (by simp only [List.length_cons] at hle; omega)

private theorem cekStepGuarded_foldl_allStates {st : CEKState} {v : LFPLVal} {t : Nat}
    {bud : Word}
    (hall : AllStates cekStep (fun s => (encCEKP s).length ≤ bud.length) st t (.done v)) :
    ∀ xs : Word, t ≤ xs.length →
      xs.foldl (fun acc _ => cekStepGuarded acc bud) (encCEKP st) = encCEKP (.done v) :=
  cekStepGuarded_foldl_allStates_aux hall rfl

/-- Decode the word inside a halted CEK state `encCEKP (.done (.word w))`. -/
def decDoneWordP (stW : Word) : Word :=
  decWordP (drop6W (drop6W stW))

/-- `decDoneWordP` recovers `w` verbatim from `encCEKP (.done (.word w))`. -/
theorem decDoneWordP_enc (w : Word) :
    decDoneWordP (encCEKP (.done (.word w))) = w := by
  have hd1 : drop6W (tagSDone ++ (tagVWord ++ encWordP w)) = tagVWord ++ encWordP w := by
    simp only [drop6W, tagSDone, op6, List.cons_append, List.nil_append, List.drop_succ_cons,
      List.drop_zero]
  have hd2 : drop6W (tagVWord ++ encWordP w) = encWordP w := by
    simp only [drop6W, tagVWord, op6, List.cons_append, List.nil_append, List.drop_succ_cons,
      List.drop_zero]
  simp only [decDoneWordP, encCEKP, encValP, hd1, hd2, decWordP_encWordP]

/-- `decDoneWordP` is computable in `CorePolyTimeFn`. -/
theorem core_decDoneWordP : CorePolyTimeFn decDoneWordP :=
  (core_comp core_decWordP (core_comp core_drop6W core_drop6W)).of_eq fun _ => rfl

/-- Decode the first component word of a halted CEK pair state `encCEKP (.done (.pair (.word w) _))`. -/
def decDonePairFstWordP (stW : Word) : Word :=
  decWordP (drop6W (c1P (drop6W stW)))

/-- `decDonePairFstWordP` recovers `w` verbatim from `encCEKP (.done (.pair (.word w) v₂))`. -/
theorem decDonePairFstWordP_enc (w : Word) (v₂ : LFPLVal) :
    decDonePairFstWordP (encCEKP (.done (.pair (.word w) v₂))) = w := by
  have hd1 : drop6W (tagSDone ++ (tagVPair ++ (tagVWord ++ encWordP w) ++ encValP v₂)) =
      tagVPair ++ (tagVWord ++ encWordP w) ++ encValP v₂ := by
    simp only [drop6W, tagSDone, op6, List.cons_append, List.nil_append, List.drop_succ_cons,
      List.drop_zero]
  have hd2 : drop6W (tagVPair ++ ((tagVWord ++ encWordP w) ++ encValP v₂)) =
      (tagVWord ++ encWordP w) ++ encValP v₂ := by
    simp only [drop6W, tagVPair, op6, List.cons_append, List.nil_append, List.drop_succ_cons,
      List.drop_zero]
  have hd3 : drop6W (tagVWord ++ encWordP w) = encWordP w := by
    simp only [drop6W, tagVWord, op6, List.cons_append, List.nil_append, List.drop_succ_cons,
      List.drop_zero]
  have hf : fstP ((tagVWord ++ encWordP w) ++ encValP v₂) = tagVWord ++ encWordP w :=
    fstP_append (isPTree_encValP (.word w)) (encValP v₂)
  simp only [decDonePairFstWordP, encCEKP, encValP, hd1, c1P]
  rw [List.append_assoc tagVPair, hd2, hf, hd3, decWordP_encWordP]

/-- `decDonePairFstWordP` is computable in `CorePolyTimeFn`. -/
theorem core_decDonePairFstWordP : CorePolyTimeFn decDonePairFstWordP :=
  (core_comp core_decWordP
    (core_comp core_drop6W (core_comp (core_comp core_fstP core_drop6W) core_drop6W))).of_eq
    fun _ => rfl

/-- Budgeted CEK machine evaluator on `z = pairWord inp bud`: constructs the initial encoded state
`tagSEval ++ encTermP e ++ (tagECons ++ initValFn inp ++ tagENil) ++ tagKNil`, guards it by
`bud.length`, iterates `cekStepGuarded` `bud.length` times, and applies `post`. -/
def cekIterExec (e : LFPLTerm) (initValFn post : Word → Word) (z : Word) : Word :=
  let bud := sndWord z
  let rawInit :=
    tagSEval ++ encTermP e ++ (tagECons ++ initValFn (fstWord z) ++ tagENil) ++ tagKNil
  let init := if lenLeW rawInit bud then rawInit else []
  post (bud.foldl (fun acc _ => cekStepGuarded acc bud) init)

/-- Generic `CorePolyTimeFn` compilation of `cekIterExec` for any `CorePolyTimeFn` input encoder
and output decoder. -/
theorem core_cekIterExec (e : LFPLTerm) {initValFn post : Word → Word}
    (hinit : CorePolyTimeFn initValFn) (hpost : CorePolyTimeFn post) :
    CorePolyTimeFn (cekIterExec e initValFn post) := by
  have hraw : CorePolyTimeFn (fun z =>
      tagSEval ++ encTermP e ++ (tagECons ++ initValFn (fstWord z) ++ tagENil) ++ tagKNil) :=
    core_append
      (core_append (core_const (tagSEval ++ encTermP e))
        (core_append (core_append (core_const tagECons) (core_comp hinit core_fst))
          (core_const tagENil)))
      (core_const tagKNil)
  have hinitG : CorePolyTimeFn (fun z =>
      let rawInit :=
        tagSEval ++ encTermP e ++ (tagECons ++ initValFn (fstWord z) ++ tagENil) ++ tagKNil
      if lenLeW rawInit (sndWord z) then rawInit else []) :=
    (core_ite (core_comp core_lenLeW (core_pair hraw core_snd)) hraw (core_const [])).of_eq fun z => by
      simp only [fstWord_pairWord, sndWord_pairWord]
      cases lenLeW _ (sndWord z) <;> rfl
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hbud : CorePolyTimeFn (fun p : Word => sndWord (sndWord (sndWord p))) :=
    core_snd_of (core_snd_of core_snd)
  have hnxt : CorePolyTimeFn (fun p : Word => cekStepW (fstWord (sndWord p))) :=
    core_comp core_cekStepW hacc
  have hstep : CorePolyTimeFn (fun p : Word =>
      cekStepGuarded (fstWord (sndWord p)) (sndWord (sndWord (sndWord p)))) :=
    (core_ite (core_comp core_lenLeW (core_pair hnxt hbud)) hnxt hacc).of_eq fun p => by
      simp only [cekStepGuarded, fstWord_pairWord, sndWord_pairWord]
      cases lenLeW (cekStepW (fstWord (sndWord p))) (sndWord (sndWord (sndWord p))) <;> rfl
  have hloop := core_loopBits_bounded core_snd hinitG hstep
    (fun u acc => acc.length ≤ (sndWord u).length) 2 1
    (fun u => by
      dsimp only
      by_cases h : (tagSEval ++ encTermP e ++ (tagECons ++ initValFn (fstWord u) ++ tagENil) ++
          tagKNil).length ≤ (sndWord u).length
      · simp only [lenLeW, h, decide_true, ↓reduceIte]
      · simp only [lenLeW, h, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_nil]
        exact Nat.zero_le _)
    (fun u _ acc hl => by
      have hsnd := sndWord_length_le u
      exact ⟨by rw [Nat.pow_one]; omega, cekStepGuarded_len_le hl⟩)
  exact (core_comp hpost hloop).of_eq fun z => by rfl

/-- Exact correctness of `cekIterExec` whenever `bud.length` dominates both the CEK transition
count `t` and the peak CEK state encoding length `cekBound`. -/
theorem cekIterExec_eq (e : LFPLTerm) {initValFn post : Word → Word}
    {x bud : Word} {initV v : LFPLVal} {steps vmax : Nat}
    (hinit : initValFn x = encValP initV)
    (hev : EvalLFPLMax [initV] e v steps vmax)
    (hbud_t : 5 * steps + 1 ≤ bud.length)
    (hbud_sz : cekBound (encEnvP [initV]).length 6 (max (encTermP e).length vmax + 12) steps ≤
      bud.length) :
    cekIterExec e initValFn post (pairWord x bud) = post (encCEKP (.done v)) := by
  obtain ⟨t, _, ht_le, hall⟩ := cekRun_bounded_of_evalLFPLMax hev
  have hall' := allStates_mono (fun st hst => le_trans hst hbud_sz) hall
  have hstart_len : (encCEKP (.eval e [initV] [])).length ≤ bud.length := by
    cases hall' with
    | next h _ _ => exact h
  have hraw_eq : tagSEval ++ encTermP e ++ (tagECons ++ initValFn x ++ tagENil) ++ tagKNil =
      encCEKP (.eval e [initV] []) := by
    simp only [hinit, encCEKP, encEnvP, encKP, List.append_assoc]
  unfold cekIterExec
  simp only [fstWord_pairWord, sndWord_pairWord, hraw_eq, lenLeW, hstart_len, decide_true,
    ↓reduceIte]
  rw [cekStepGuarded_foldl_allStates hall' bud (le_trans ht_le hbud_t)]

/-- Polynomial diamond-supply word `padDiamonds c d x := List.replicate (c * (x.length + 1) ^ d) true`. -/
def padDiamonds (c d : Nat) (x : Word) : Word :=
  List.replicate (c * (x.length + 1) ^ d) true

/-- Length of `padDiamonds c d x` is identically `c * (x.length + 1) ^ d`. -/
theorem padDiamonds_length (c d : Nat) (x : Word) :
    (padDiamonds c d x).length = c * (x.length + 1) ^ d :=
  List.length_replicate

/-- Every polynomial diamond-supply generator `padDiamonds c d` is computable in `CorePolyTimeFn`. -/
theorem core_padDiamonds (c : Nat) : ∀ d : Nat, CorePolyTimeFn (padDiamonds c d)
  | 0 =>
      (core_const (List.replicate c true)).of_eq fun x => by
        simp only [padDiamonds, Nat.pow_zero, Nat.mul_one]
  | d + 1 =>
      (core_unaryLenMul (core_padDiamonds c d) (core_consBit_of core_id true)).of_eq fun x => by
        simp only [padDiamonds, List.length_replicate, List.length_cons, Nat.pow_succ,
          Nat.mul_assoc]

private theorem poly_cek_budget_exists (c d E0 T0 : Nat) :
    ∃ C D, ∀ n s vm : Nat,
      s ≤ c * (n + 1) ^ d →
      vm ≤ c * (n + 1) ^ d →
      5 * s + 1 ≤ C * (n + 1) ^ D ∧
      cekBound (6 * n + E0) 6 (max T0 vm + 12) s ≤ C * (n + 1) ^ D := by
  let A := c + T0 + E0 + 60
  let D := 3 * d + 2
  refine ⟨100 * A * A * A + 100, D, fun n s vm hs hvm => ?_⟩
  have hn : 1 ≤ n + 1 := Nat.succ_pos n
  have h1d : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) hn
  have h1D : 1 ≤ (n + 1) ^ D := Nat.one_le_pow D (n + 1) hn
  have hnd : (n + 1) ^ d ≤ (n + 1) ^ D := Nat.pow_le_pow_right hn (by omega)
  have hA1 : 1 ≤ A := by omega
  have hA_le_A3 : A ≤ A * A * A := by
    have h1 : A ≤ A * A := Nat.le_mul_of_pos_right A hA1
    exact le_trans h1 (Nat.le_mul_of_pos_right (A * A) hA1)
  have h5s : 5 * s + 1 ≤ (100 * A * A * A + 100) * (n + 1) ^ D := by
    have h1 : s ≤ A * (n + 1) ^ D := le_trans hs (Nat.mul_le_mul (by omega) hnd)
    have h2 : A * (n + 1) ^ D ≤ (A * A * A) * (n + 1) ^ D := Nat.mul_le_mul_right _ hA_le_A3
    have h3 : 5 * s ≤ 5 * (A * A * A * (n + 1) ^ D) := Nat.mul_le_mul_left 5 (le_trans h1 h2)
    have h4 : 1 ≤ 100 * (n + 1) ^ D := by omega
    rw [Nat.add_mul, Nat.mul_assoc 100, Nat.mul_assoc 100, Nat.mul_assoc 100]
    omega
  refine ⟨h5s, ?_⟩
  have hs1 : s + 1 ≤ A * (n + 1) ^ d := by
    have : 1 ≤ (n + 1) ^ d := h1d
    have : c * (n + 1) ^ d + 1 ≤ (c + 1) * (n + 1) ^ d := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact le_trans (by omega) (le_trans this (Nat.mul_le_mul_right _ (by omega)))
  have hM6 : 4 * (max T0 vm + 12) + 30 ≤ 6 * A * (n + 1) ^ d := by
    have hmax : max T0 vm ≤ A * (n + 1) ^ d := by
      apply max_le
      · exact le_trans (show T0 ≤ A by omega) (Nat.le_mul_of_pos_right A h1d)
      · exact le_trans hvm (Nat.mul_le_mul_right _ (by omega))
    have h78 : 78 ≤ 2 * A * (n + 1) ^ d := by
      have h60 : 78 ≤ 2 * A := by omega
      exact le_trans h60 (Nat.le_mul_of_pos_right _ h1d)
    have h4m : 4 * max T0 vm ≤ 4 * A * (n + 1) ^ d := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 hmax
    have h6e : 6 * A * (n + 1) ^ d = 4 * A * (n + 1) ^ d + 2 * A * (n + 1) ^ d := by
      rw [← Nat.add_mul, ← Nat.add_mul]
    omega
  have hE : 6 * n + E0 ≤ 6 * A * (n + 1) ^ (d + 1) := by
    have h1 : 6 * n + E0 ≤ 6 * A * (n + 1) := by
      have : E0 ≤ A := by omega
      have : 6 ≤ 6 * A := by omega
      rw [Nat.mul_add, Nat.mul_one]
      have : 6 * n ≤ 6 * A * n := Nat.mul_le_mul_right n (by omega)
      omega
    have hp : (n + 1) ≤ (n + 1) ^ (d + 1) := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right hn (show 1 ≤ d + 1 by omega)
    exact le_trans h1 (Nat.mul_le_mul_left (6 * A) hp)
  have hprod1 : (s + 1) * (4 * (max T0 vm + 12) + 30) ≤
      (6 * A * A) * (n + 1) ^ (2 * d) := by
    have h1 := Nat.mul_le_mul hs1 hM6
    have heq : (A * (n + 1) ^ d) * (6 * A * (n + 1) ^ d) = (6 * A * A) * (n + 1) ^ (2 * d) := by
      rw [show 2 * d = d + d by omega, Nat.pow_add]; ac_rfl
    omega
  have hinner : (6 * n + E0) + (s + 1) * (4 * (max T0 vm + 12) + 30) ≤
      (12 * A * A) * (n + 1) ^ (2 * d + 1) := by
    have hp1 : (n + 1) ^ (d + 1) ≤ (n + 1) ^ (2 * d + 1) := Nat.pow_le_pow_right hn (by omega)
    have hp2 : (n + 1) ^ (2 * d) ≤ (n + 1) ^ (2 * d + 1) := Nat.pow_le_pow_right hn (by omega)
    have hA_A2 : 6 * A ≤ 6 * A * A := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 6 (Nat.le_mul_of_pos_right A hA1)
    have he1 : 6 * n + E0 ≤ (6 * A * A) * (n + 1) ^ (2 * d + 1) :=
      le_trans hE (Nat.mul_le_mul hA_A2 hp1)
    have he2 : (s + 1) * (4 * (max T0 vm + 12) + 30) ≤ (6 * A * A) * (n + 1) ^ (2 * d + 1) :=
      le_trans hprod1 (Nat.mul_le_mul_left _ hp2)
    have hsum : (12 * A * A) * (n + 1) ^ (2 * d + 1) =
        (6 * A * A) * (n + 1) ^ (2 * d + 1) + (6 * A * A) * (n + 1) ^ (2 * d + 1) := by
      have h12 : 12 * A * A = 6 * A * A + 6 * A * A := by
        rw [Nat.mul_assoc 12, Nat.mul_assoc 6, ← Nat.add_mul]
      rw [h12, Nat.add_mul]
    omega
  have houter : (s + 1) * ((6 * n + E0) + (s + 1) * (4 * (max T0 vm + 12) + 30)) ≤
      (12 * A * A * A) * (n + 1) ^ D := by
    have h1 := Nat.mul_le_mul hs1 hinner
    have heq : (A * (n + 1) ^ d) * ((12 * A * A) * (n + 1) ^ (2 * d + 1)) =
        (12 * A * A * A) * (n + 1) ^ (3 * d + 1) := by
      rw [show 3 * d + 1 = d + (2 * d + 1) by omega, Nat.pow_add (n + 1) d (2 * d + 1)]; ac_rfl
    have hp : (n + 1) ^ (3 * d + 1) ≤ (n + 1) ^ D := Nat.pow_le_pow_right hn (by omega)
    exact le_trans (by omega) (Nat.mul_le_mul_left _ hp)
  have htail : 6 + (2 * (max T0 vm + 12) + 24) ≤ (6 * A * A * A + 100) * (n + 1) ^ D := by
    have h2m : 2 * (max T0 vm + 12) ≤ 6 * A * (n + 1) ^ d := by omega
    have h2m' : 2 * (max T0 vm + 12) ≤ (6 * A * A * A) * (n + 1) ^ D := by
      have : 6 * A ≤ 6 * A * A * A := by
        have h6 := Nat.mul_le_mul_left 6 hA_le_A3
        rw [← Nat.mul_assoc, ← Nat.mul_assoc] at h6
        exact h6
      exact le_trans h2m (Nat.mul_le_mul this hnd)
    rw [Nat.add_mul]; omega
  unfold cekBound
  have h100 : (100 * A * A * A + 100) * (n + 1) ^ D =
      100 * (A * A * A * (n + 1) ^ D) + 100 * (n + 1) ^ D := by
    rw [Nat.add_mul, Nat.mul_assoc 100, Nat.mul_assoc 100, Nat.mul_assoc 100]
  have h12 : (12 * A * A * A) * (n + 1) ^ D = 12 * (A * A * A * (n + 1) ^ D) := by ac_rfl
  have h6 : (6 * A * A * A + 100) * (n + 1) ^ D =
      6 * (A * A * A * (n + 1) ^ D) + 100 * (n + 1) ^ D := by
    rw [Nat.add_mul, Nat.mul_assoc 6, Nat.mul_assoc 6, Nat.mul_assoc 6]
  omega

/-- **First-Order `LFPL₁` Physical `BinaryMachine` Soundness (`lfpl1_to_bmPolyTimeFn`):**
Every closed first-order `LFPL₁` program `e : [.affine .word] ⊢ .word` computes a polynomial-time
clocked 3-symbol `BinaryMachine` transducer function (`BMPolyTimeFn`). -/
theorem lfpl1_to_bmPolyTimeFn {e : LFPLTerm} {F : Word → Word}
    (ht : HasLFPLType .firstOrder [.affine .word] e .word)
    (heval : ∀ w : Word, ∃ s, EvalLFPL [.word w] e (.word (F w)) s) :
    BMPolyTimeFn F := by
  obtain ⟨c, d, hbd⟩ := lfpl1_poly_step_bound ht
  obtain ⟨C, D, hCD⟩ := poly_cek_budget_exists c d 24 (encTermP e).length
  let initValFn : Word → Word := fun w => tagVWord ++ encWordP w
  have hinit : CorePolyTimeFn initValFn := core_append (core_const tagVWord) core_encWordP
  have hiter : CorePolyTimeFn (cekIterExec e initValFn decDoneWordP) :=
    core_cekIterExec e hinit core_decDoneWordP
  have hcore : CorePolyTimeFn F :=
    (core_comp hiter (core_pair core_id (core_padDiamonds C D))).of_eq fun w => by
      obtain ⟨out, steps, vmax, hevMax, hev1, hs, hvm, _⟩ := hbd w
      obtain ⟨s', hev2⟩ := heval w
      have hout : out = F w := by
        have hv := evalLFPL_val_unique hev1 hev2
        injection hv
      subst hout
      obtain ⟨hb1, hb2⟩ := hCD w.length steps vmax hs hvm
      have hE : (encEnvP [.word w]).length ≤ 6 * w.length + 24 := by
        simp only [encEnvP, encValP, tagECons, tagVWord, tagENil, op6, List.length_append,
          List.length_cons, List.length_nil, encWordP_length]
        omega
      have hbud_sz : cekBound (encEnvP [.word w]).length 6
          (max (encTermP e).length vmax + 12) steps ≤ (padDiamonds C D w).length := by
        rw [padDiamonds_length]
        exact le_trans (cekBound_mono hE le_rfl le_rfl le_rfl) hb2
      have hbud_t : 5 * steps + 1 ≤ (padDiamonds C D w).length := by
        rw [padDiamonds_length]; exact hb1
      exact (cekIterExec_eq e (initValFn := initValFn) (initV := .word w) (v := .word (F w))
        rfl hevMax hbud_t hbud_sz).trans (decDoneWordP_enc (F w))
  exact (corePolyTimeFn_iff_bmPolyTimeFn F).mp hcore

private theorem lfpl1_pair_poly_budget {e : LFPLTerm} {T : LFPLTy}
    (ht : HasLFPLType .firstOrder [.affine (.tensor .word .word)] e T) (cp dp : Nat) :
    ∃ C D, ∀ x : Word, ∃ v steps vmax,
      EvalLFPLMax [.pair (.word x) (.word (padDiamonds cp dp x))] e v steps vmax ∧
      EvalLFPL [.pair (.word x) (.word (padDiamonds cp dp x))] e v steps ∧
      5 * steps + 1 ≤ (padDiamonds C D x).length ∧
      cekBound (encEnvP [.pair (.word x) (.word (padDiamonds cp dp x))]).length 6
        (max (encTermP e).length vmax + 12) steps ≤ (padDiamonds C D x).length := by
  obtain ⟨c, d, hbd⟩ := lfpl1_pair_poly_step_bound ht
  obtain ⟨C₀, D₀, hCD⟩ := poly_cek_budget_exists c d 42 (encTermP e).length
  let K := cp + 2
  let D := D₀ * (dp + 1)
  let C := C₀ * K ^ D₀
  refine ⟨C, D, fun x => ?_⟩
  obtain ⟨v, steps, vmax, hevMax, hev, hs, hvm, _⟩ := hbd x (padDiamonds cp dp x)
  let m := x.length + (padDiamonds cp dp x).length
  obtain ⟨hb1, hb2⟩ := hCD m steps vmax hs hvm
  have hm_le : m + 1 ≤ K * (x.length + 1) ^ (dp + 1) := by
    have hxn : 1 ≤ x.length + 1 := Nat.succ_pos x.length
    have hp1 : x.length + 1 ≤ (x.length + 1) ^ (dp + 1) := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right hxn (show 1 ≤ dp + 1 by omega)
    have hpd : (x.length + 1) ^ dp ≤ (x.length + 1) ^ (dp + 1) :=
      Nat.pow_le_pow_right hxn (Nat.le_succ dp)
    have hpad : (padDiamonds cp dp x).length ≤ cp * (x.length + 1) ^ (dp + 1) := by
      rw [padDiamonds_length]; exact Nat.mul_le_mul_left cp hpd
    have hsum : K * (x.length + 1) ^ (dp + 1) =
        cp * (x.length + 1) ^ (dp + 1) + 2 * (x.length + 1) ^ (dp + 1) := by
      dsimp only [K]; rw [Nat.add_mul]
    dsimp only [m]; omega
  have hpow_le : C₀ * (m + 1) ^ D₀ ≤ (padDiamonds C D x).length := by
    rw [padDiamonds_length]
    have h1 : (m + 1) ^ D₀ ≤ (K * (x.length + 1) ^ (dp + 1)) ^ D₀ :=
      Nat.pow_le_pow_left hm_le D₀
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (dp + 1) D₀] at h1
    dsimp only [C, D]
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left C₀ h1
  have hE : (encEnvP [.pair (.word x) (.word (padDiamonds cp dp x))]).length ≤ 6 * m + 42 := by
    simp only [encEnvP, encValP, tagECons, tagVPair, tagVWord, tagENil, op6, List.length_append,
      List.length_cons, List.length_nil, encWordP_length]
    dsimp only [m]; omega
  exact ⟨v, steps, vmax, hevMax, hev, le_trans hb1 hpow_le,
    le_trans (le_trans (cekBound_mono hE le_rfl le_rfl le_rfl) hb2) hpow_le⟩

/-- **Soundness of `LFPL₁` with Polynomial Diamond Supply (`lfpl1_pair_to_bmPolyTimeFn`):**
Every closed `LFPL₁` program `e : [.affine (.tensor .word .word)] ⊢ .word` supplied with
`padDiamonds cp dp x` computes a physical `BMPolyTimeFn`. -/
theorem lfpl1_pair_to_bmPolyTimeFn {e : LFPLTerm} {F : Word → Word} {cp dp : Nat}
    (ht : HasLFPLType .firstOrder [.affine (.tensor .word .word)] e .word)
    (heval : ∀ x : Word, ∃ s,
      EvalLFPL [.pair (.word x) (.word (padDiamonds cp dp x))] e (.word (F x)) s) :
    BMPolyTimeFn F := by
  obtain ⟨C, D, hbd⟩ := lfpl1_pair_poly_budget ht cp dp
  let initValFn : Word → Word := fun x =>
    tagVPair ++ (tagVWord ++ encWordP x) ++ (tagVWord ++ encWordP (padDiamonds cp dp x))
  have hinit : CorePolyTimeFn initValFn :=
    core_append
      (core_append (core_const tagVPair) (core_append (core_const tagVWord) core_encWordP))
      (core_append (core_const tagVWord) (core_comp core_encWordP (core_padDiamonds cp dp)))
  have hiter : CorePolyTimeFn (cekIterExec e initValFn decDoneWordP) :=
    core_cekIterExec e hinit core_decDoneWordP
  have hcore : CorePolyTimeFn F :=
    (core_comp hiter (core_pair core_id (core_padDiamonds C D))).of_eq fun x => by
      obtain ⟨v, steps, vmax, hevMax, hev1, hb1, hb2⟩ := hbd x
      obtain ⟨s', hev2⟩ := heval x
      have hv : v = .word (F x) := evalLFPL_val_unique hev1 hev2
      subst hv
      exact (cekIterExec_eq e (initV := .pair (.word x) (.word (padDiamonds cp dp x)))
        (v := .word (F x)) (by simp only [initValFn, encValP, List.append_assoc])
        hevMax hb1 hb2).trans (decDoneWordP_enc (F x))
  exact (corePolyTimeFn_iff_bmPolyTimeFn F).mp hcore

/-- **Soundness of Scratch-Preserving `LFPL₁` Programs (`lfpl1_pairToPair_to_bmPolyTimeFn`):**
Every closed `LFPL₁` program `e : [.affine (.tensor .word .word)] ⊢ .tensor .word .word` returning
`(F x, rem)` on `(x, padDiamonds cp dp x)` computes `F` in `BMPolyTimeFn`. -/
theorem lfpl1_pairToPair_to_bmPolyTimeFn {e : LFPLTerm} {F : Word → Word} {cp dp : Nat}
    (ht : HasLFPLType .firstOrder [.affine (.tensor .word .word)] e (.tensor .word .word))
    (heval : ∀ x : Word, ∃ rem s,
      EvalLFPL [.pair (.word x) (.word (padDiamonds cp dp x))] e
        (.pair (.word (F x)) (.word rem)) s) :
    BMPolyTimeFn F := by
  obtain ⟨C, D, hbd⟩ := lfpl1_pair_poly_budget ht cp dp
  let initValFn : Word → Word := fun x =>
    tagVPair ++ (tagVWord ++ encWordP x) ++ (tagVWord ++ encWordP (padDiamonds cp dp x))
  have hinit : CorePolyTimeFn initValFn :=
    core_append
      (core_append (core_const tagVPair) (core_append (core_const tagVWord) core_encWordP))
      (core_append (core_const tagVWord) (core_comp core_encWordP (core_padDiamonds cp dp)))
  have hiter : CorePolyTimeFn (cekIterExec e initValFn decDonePairFstWordP) :=
    core_cekIterExec e hinit core_decDonePairFstWordP
  have hcore : CorePolyTimeFn F :=
    (core_comp hiter (core_pair core_id (core_padDiamonds C D))).of_eq fun x => by
      obtain ⟨v, steps, vmax, hevMax, hev1, hb1, hb2⟩ := hbd x
      obtain ⟨rem, s', hev2⟩ := heval x
      have hv : v = .pair (.word (F x)) (.word rem) := evalLFPL_val_unique hev1 hev2
      subst hv
      exact (cekIterExec_eq e (initV := .pair (.word x) (.word (padDiamonds cp dp x)))
        (v := .pair (.word (F x)) (.word rem))
        (by simp only [initValFn, encValP, List.append_assoc])
        hevMax hb1 hb2).trans (decDonePairFstWordP_enc (F x) (.word rem))
  exact (corePolyTimeFn_iff_bmPolyTimeFn F).mp hcore

/-! ### Physical `BinaryMachine` Exponential-Time Transducers (`BMExpTimeFn`) & `higherOrder_to_bmExpTimeFn` -/

/-- Uniform exponential-time (`DTIME(2^{O(n)})`) computability of `f : Word → Word` by a physical
clocked 3-symbol `BinaryMachine` transducer. -/
def BMExpTimeFn (f : Word → Word) : Prop :=
  ∃ (p : BinaryMachine.Program) (c k : Nat),
    ∀ x : Word, evalTransducer p x (c * 2 ^ (k * (x.length + 1))) = some (f x)

/-- Transducer chaining theorem for `BinaryBlock.Block.chainProgram`: if 1-exit block `B`
transforms `initial x` into a configuration tape-congruent to `shiftConfig (B.len + 2) (initial y)`
in `t₀` steps and `tail` evaluates `y` to `some out` within `t₁` steps, then `B.chainProgram tail`
evaluates `x` to `some out` within any `fuel ≥ t₀ + t₁`. -/
theorem chainTransducer_eval {B : Block 1} {tail : BinaryMachine.Program} {x y out : Word}
    {t₀ t₁ fuel : Nat} {c₀ : BinaryMachine.Config} (ht : t₀ + t₁ ≤ fuel)
    (he₀ : Executes (BinaryMachine.step (B.chainProgram tail)) (BinaryMachine.initial x) t₀ c₀)
    (hcfg : BinaryMachine.toConfig c₀ =
      BinaryMachine.toConfig (shiftConfig (B.len + 2) (BinaryMachine.initial y)))
    (hev : evalTransducer tail y t₁ = some out) :
    evalTransducer (B.chainProgram tail) x fuel = some out := by
  obtain ⟨t₂, ht₂, fin, hex, hhalt⟩ := (evalTransducer_spec tail y t₁ out).mp hev
  let B' := B.retarget (fun _ => (0 : Fin 2))
  let pre := B'.rows 0 (exits2 (B.len + 2) B.len) ++ (Block.haltBool false).rows B.len Fin.elim0
  have hpre : pre.length = B.len + 2 := by
    rw [List.length_append, B'.rows_length]; rfl
  have hp_eq : B.chainProgram tail = linked pre tail [constRow 0 6] := rfl
  obtain ⟨d, hd, hcd⟩ := BinaryTapeCongruence.executes _
    (hp_eq.symm ▸ hpre ▸ executes_linked pre [constRow 0 6] hex) hcfg.symm
  have hobs : haltWordOutput (B.chainProgram tail) (shiftConfig (B.len + 2) fin) = some out := by
    unfold haltWordOutput isHaltConfig at hhalt ⊢
    cases hl : BinaryMachine.lookup tail fin.1 fin.2.2.1 with
    | none => simp only [hl, Bool.false_eq_true, ↓reduceIte] at hhalt; cases hhalt
    | some ins =>
        simp only [hl] at hhalt
        by_cases ho : ins.2 = 0
        · have hlt : fin.1 < tail.length := lookup_label_lt hl
          have hll := lookup_linked pre tail [constRow 0 6] fin.1 fin.2.2.1 hlt
          rw [hp_eq, shiftConfig, ← hpre, hll, hl, Option.map_some]
          simp only [relocateInstruction, ho, beq_self_eq_true, ↓reduceIte] at hhalt ⊢
          exact hhalt
        · have hbf : (ins.2 == 0) = false := beq_false_of_ne ho
          simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hhalt; cases hhalt
  exact (evalTransducer_spec (B.chainProgram tail) x fuel out).mpr
    ⟨t₀ + t₂, le_trans (Nat.add_le_add_left ht₂ t₀) ht, d, execComp he₀ hd,
      (haltWordOutput_of_toConfig_eq (B.chainProgram tail) hcd.symm).trans hobs⟩

private def s4 (a b c d : Word) : SState 4 :=
  fun i => match i.val with | 0 => a | 1 => b | 2 => c | _ => d

private theorem s4_0 (a b c d : Word) : s4 a b c d 0 = a := rfl
private theorem s4_1 (a b c d : Word) : s4 a b c d 1 = b := rfl
private theorem s4_2 (a b c d : Word) : s4 a b c d 2 = c := rfl
private theorem s4_3 (a b c d : Word) : s4 a b c d 3 = d := rfl

private theorem supd_s4_0 (a b c d w : Word) : supd (s4 a b c d) 0 w = s4 w b c d := by
  funext i; fin_cases i <;> rfl
private theorem supd_s4_1 (a b c d w : Word) : supd (s4 a b c d) 1 w = s4 a w c d := by
  funext i; fin_cases i <;> rfl
private theorem supd_s4_2 (a b c d w : Word) : supd (s4 a b c d) 2 w = s4 a b w d := by
  funext i; fin_cases i <;> rfl
private theorem supd_s4_3 (a b c d w : Word) : supd (s4 a b c d) 3 w = s4 a b c w := by
  funext i; fin_cases i <;> rfl

private theorem totalLen_s4 (a b c d : Word) :
    totalLen (s4 a b c d) = a.length + b.length + c.length + d.length := by
  simp only [totalLen, stoList, List.finRange, List.ofFn_succ, List.ofFn_zero, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, s4, Fin.val_zero, Fin.val_succ, Nat.add_zero]
  omega

private theorem initSState3_eq (w : Word) : initSState 3 w = s4 w [] [] [] := by
  funext i; fin_cases i <;> rfl

private theorem supd_self4 (s : SState 4) (j : Fin 4) (w : Word) : supd s j w j = w := by
  simp only [supd, ↓reduceIte]

private theorem supd_ne4 (s : SState 4) {i j : Fin 4} (h : i ≠ j) (w : Word) :
    supd s j w i = s i := by
  simp only [supd, h, ↓reduceIte]

private theorem supd_eq_self4 (s : SState 4) {j : Fin 4} {w : Word} (h : s j = w) :
    supd s j w = s := by
  funext i; by_cases hi : i = j <;> simp only [supd, hi, ↓reduceIte, h]

private theorem supd_same4 (s : SState 4) (j : Fin 4) : supd s j (s j) = s :=
  supd_eq_self4 s rfl

private def pushTruesS (j : Fin 4) : Nat → SProg 4
  | 0 => .nop
  | n + 1 => .seq (pushTruesS j n) (.push j true)

private theorem pushTruesS_1_run :
    ∀ (n : Nat) (a b c d : Word),
      SRun (pushTruesS 1 n) (s4 a b c d) (s4 a (List.replicate n true ++ b) c d)
        n (a.length + b.length + c.length + d.length + n)
  | 0, a, b, c, d =>
      ⟨0, totalLen (s4 a b c d), le_rfl, by rw [totalLen_s4]; omega, SRuns.nop (s4 a b c d)⟩
  | n + 1, a, b, c, d => by
      have h1 := pushTruesS_1_run n a b c d
      have h2 : SRun (.push 1 true) (s4 a (List.replicate n true ++ b) c d)
          (s4 a (true :: (List.replicate n true ++ b)) c d) 1
          (a.length + b.length + c.length + d.length + (n + 1)) := by
        refine ⟨1, totalLen (s4 a (List.replicate n true ++ b) c d) + 1, le_rfl, ?_, ?_⟩
        · rw [totalLen_s4, List.length_append, List.length_replicate]; omega
        · simpa only [supd_s4_1, s4_1] using SRuns.push (1 : Fin 4) true
            (s4 a (List.replicate n true ++ b) c d)
      exact (h1.seq h2).mono (by omega) (by omega)

private def revMoveS4 (src dst : Fin 4) : SProg 4 :=
  .whilePop src (.push dst false) (.push dst true)

private theorem revMoveS4_run {src dst : Fin 4} (hne : src ≠ dst) :
    ∀ (w : Word) (s : SState 4), s src = w →
      SRun (revMoveS4 src dst) s (supd (supd s dst (w.reverse ++ s dst)) src [])
        (2 * w.length + 1) (totalLen s + 1)
  | [], s, hs => by
      rw [List.reverse_nil, List.nil_append, supd_same4, supd_eq_self4 s hs]
      exact ⟨1, totalLen s, by omega, by omega, SRuns.whileNil hs⟩
  | bit :: ws, s, hs => by
      let s1 := supd s src ws
      let s2 := supd s1 dst (bit :: s1 dst)
      have hl1 : totalLen s1 + 1 = totalLen s := by
        have ht := totalLen_supd s src ws
        change totalLen s1 + (s src).length = totalLen s + ws.length at ht
        rw [hs, List.length_cons] at ht; omega
      have hl2 : totalLen s2 = totalLen s := by
        have ht := totalLen_supd s1 dst (bit :: s1 dst)
        change totalLen s2 + (s1 dst).length = totalLen s1 + (bit :: s1 dst).length at ht
        rw [List.length_cons] at ht; omega
      have ih := revMoveS4_run hne ws s2 (by dsimp only [s2, s1]; rw [supd_ne4 _ hne, supd_self4])
      have hfin : supd (supd s2 dst (ws.reverse ++ s2 dst)) src [] =
          supd (supd s dst ((bit :: ws).reverse ++ s dst)) src [] := by
        funext i; dsimp only [s2, s1, supd]
        simp only [hne, hne.symm, ↓reduceIte, List.reverse_cons, List.append_assoc,
          List.singleton_append]
        split_ifs <;> rfl
      rw [hfin] at ih
      obtain ⟨t2, m2, ht2, hm2, hr2⟩ := ih
      refine ⟨1 + t2 + 1, max (totalLen s) (max (totalLen s1 + 1) m2),
        by simp only [List.length_cons]; omega, by omega, ?_⟩
      exact SRuns.whileCons hs (by cases bit <;> exact SRuns.push dst _ s1) hr2

private def dupMoveS4 (src d1 d2 : Fin 4) : SProg 4 :=
  .whilePop src (.seq (.push d1 false) (.push d2 false)) (.seq (.push d1 true) (.push d2 true))

private theorem dupMoveS4_run {src d1 d2 : Fin 4} (h1 : src ≠ d1) (h2 : src ≠ d2) (h12 : d1 ≠ d2) :
    ∀ (w : Word) (s : SState 4), s src = w →
      SRun (dupMoveS4 src d1 d2) s
        (supd (supd (supd s d1 (w.reverse ++ s d1)) d2 (w.reverse ++ s d2)) src [])
        (3 * w.length + 1) (totalLen s + w.length + 2)
  | [], s, hs => by
      rw [List.reverse_nil, List.nil_append, List.nil_append, supd_same4, supd_same4,
        supd_eq_self4 s hs]
      exact ⟨1, totalLen s, by omega, by omega, SRuns.whileNil hs⟩
  | bit :: ws, s, hs => by
      let s1 := supd s src ws
      let s2 := supd s1 d1 (bit :: s1 d1)
      let s3 := supd s2 d2 (bit :: s2 d2)
      have hl1 : totalLen s1 + 1 = totalLen s := by
        have ht := totalLen_supd s src ws
        change totalLen s1 + (s src).length = totalLen s + ws.length at ht
        rw [hs, List.length_cons] at ht; omega
      have hl2 : totalLen s2 = totalLen s := by
        have ht := totalLen_supd s1 d1 (bit :: s1 d1)
        change totalLen s2 + (s1 d1).length = totalLen s1 + (bit :: s1 d1).length at ht
        rw [List.length_cons] at ht; omega
      have hl3 : totalLen s3 = totalLen s + 1 := by
        have ht := totalLen_supd s2 d2 (bit :: s2 d2)
        change totalLen s3 + (s2 d2).length = totalLen s2 + (bit :: s2 d2).length at ht
        rw [List.length_cons] at ht; omega
      have hbody : SRun (.seq (.push d1 bit) (.push d2 bit)) s1 s3 2 (totalLen s + 1) :=
        ⟨1 + 1, max (totalLen s1 + 1) (totalLen s2 + 1), le_rfl, by omega,
          SRuns.seq (SRuns.push d1 bit s1) (SRuns.push d2 bit s2)⟩
      have ih := dupMoveS4_run h1 h2 h12 ws s3
        (by dsimp only [s3, s2, s1]; rw [supd_ne4 _ h2, supd_ne4 _ h1, supd_self4])
      have hfin : supd (supd (supd s3 d1 (ws.reverse ++ s3 d1)) d2 (ws.reverse ++ s3 d2)) src [] =
          supd (supd (supd s d1 ((bit :: ws).reverse ++ s d1)) d2 ((bit :: ws).reverse ++ s d2))
            src [] := by
        funext i; dsimp only [s3, s2, s1, supd]
        simp only [h1, h1.symm, h2, h2.symm, h12, h12.symm, ↓reduceIte, List.reverse_cons,
          List.append_assoc, List.singleton_append]
        split_ifs <;> rfl
      rw [hfin] at ih
      obtain ⟨t1, m1, ht1, hm1, hr1⟩ := hbody
      obtain ⟨t2, m2, ht2, hm2, hr2⟩ := ih
      refine ⟨t1 + t2 + 1, max (totalLen s) (max m1 m2),
        by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega, ?_⟩
      exact SRuns.whileCons hs (by cases bit <;> exact hr1) hr2

private def double1S : SProg 4 :=
  .seq (.whilePop 1 (.seq (.push 3 true) (.push 3 true)) (.seq (.push 3 true) (.push 3 true)))
       (.whilePop 3 (.push 1 true) (.push 1 true))

private theorem double1S_phase1 :
    ∀ (n : Nat) (a c d : Word),
      SRun (.whilePop 1 (.seq (.push 3 true) (.push 3 true)) (.seq (.push 3 true) (.push 3 true)))
        (s4 a (List.replicate n true) c d) (s4 a [] c (List.replicate (2 * n) true ++ d))
        (3 * n + 1) (a.length + c.length + d.length + 2 * n + 2)
  | 0, a, c, d =>
      ⟨1, totalLen (s4 a [] c d), by omega, by rw [totalLen_s4]; simp only [List.length_nil]; omega,
        SRuns.whileNil (s4_1 a [] c d)⟩
  | n + 1, a, c, d => by
      have h1 : SRun (.push 3 true) (s4 a (List.replicate n true) c d)
          (s4 a (List.replicate n true) c (true :: d)) 1
          (a.length + n + c.length + d.length + 1) :=
        ⟨1, totalLen (s4 a (List.replicate n true) c d) + 1, le_rfl,
          by rw [totalLen_s4, List.length_replicate],
          by simpa only [supd_s4_3, s4_3] using
            SRuns.push (3 : Fin 4) true (s4 a (List.replicate n true) c d)⟩
      have h2 : SRun (.push 3 true) (s4 a (List.replicate n true) c (true :: d))
          (s4 a (List.replicate n true) c (true :: true :: d)) 1
          (a.length + n + c.length + d.length + 2) :=
        ⟨1, totalLen (s4 a (List.replicate n true) c (true :: d)) + 1, le_rfl,
          by rw [totalLen_s4, List.length_replicate, List.length_cons]; omega,
          by simpa only [supd_s4_3, s4_3] using
            SRuns.push (3 : Fin 4) true (s4 a (List.replicate n true) c (true :: d))⟩
      have ih := double1S_phase1 n a c (true :: true :: d)
      obtain ⟨t1, m1, ht1, hm1, hr1⟩ := h1.seq h2
      obtain ⟨t2, m2, ht2, hm2, hr2⟩ := ih
      have hr : SRuns _ (s4 a (true :: List.replicate n true) c d) (t1 + t2 + 1)
          (max (totalLen (s4 a (true :: List.replicate n true) c d)) (max m1 m2))
          (s4 a [] c (List.replicate (2 * n) true ++ true :: true :: d)) :=
        SRuns.whileCons (s4_1 a (true :: List.replicate n true) c d)
          (by rw [supd_s4_1]; exact hr1) hr2
      have hrep : List.replicate (2 * n) true ++ true :: true :: d =
          List.replicate (2 * (n + 1)) true ++ d := by
        rw [show 2 * (n + 1) = 2 * n + 2 by omega, List.replicate_add, List.append_assoc]
        rfl
      rw [hrep] at hr
      rw [List.replicate_succ]
      refine ⟨t1 + t2 + 1, max (totalLen (s4 a (true :: List.replicate n true) c d)) (max m1 m2),
        by omega, ?_, hr⟩
      rw [totalLen_s4, List.length_cons, List.length_replicate]
      simp only [List.length_cons] at hm2
      omega

private theorem double1S_phase2 :
    ∀ (m : Nat) (a b c : Word),
      SRun (.whilePop 3 (.push 1 true) (.push 1 true))
        (s4 a b c (List.replicate m true)) (s4 a (List.replicate m true ++ b) c [])
        (2 * m + 1) (a.length + b.length + c.length + m + 1)
  | 0, a, b, c =>
      ⟨1, totalLen (s4 a b c []), by omega, by rw [totalLen_s4]; simp only [List.length_nil]; omega,
        SRuns.whileNil (s4_3 a b c [])⟩
  | m + 1, a, b, c => by
      have hbody : SRun (.push 1 true) (s4 a b c (List.replicate m true))
          (s4 a (true :: b) c (List.replicate m true)) 1
          (a.length + b.length + c.length + m + 1) :=
        ⟨1, totalLen (s4 a b c (List.replicate m true)) + 1, le_rfl,
          by rw [totalLen_s4, List.length_replicate],
          by simpa only [supd_s4_1, s4_1] using
            SRuns.push (1 : Fin 4) true (s4 a b c (List.replicate m true))⟩
      have ih := double1S_phase2 m a (true :: b) c
      obtain ⟨t1, m1, ht1, hm1, hr1⟩ := hbody
      obtain ⟨t2, m2, ht2, hm2, hr2⟩ := ih
      have hr : SRuns _ (s4 a b c (true :: List.replicate m true)) (t1 + t2 + 1)
          (max (totalLen (s4 a b c (true :: List.replicate m true))) (max m1 m2))
          (s4 a (List.replicate m true ++ true :: b) c []) :=
        SRuns.whileCons (s4_3 a b c (true :: List.replicate m true))
          (by rw [supd_s4_3]; exact hr1) hr2
      have hrep : List.replicate m true ++ true :: b = List.replicate (m + 1) true ++ b := by
        rw [List.replicate_succ', List.append_assoc]; rfl
      rw [hrep] at hr
      rw [List.replicate_succ]
      refine ⟨t1 + t2 + 1, max (totalLen (s4 a b c (true :: List.replicate m true))) (max m1 m2),
        by omega, ?_, hr⟩
      rw [totalLen_s4, List.length_cons, List.length_replicate]
      simp only [List.length_cons] at hm2
      omega

private theorem double1S_run (n : Nat) (a c : Word) :
    SRun double1S (s4 a (List.replicate n true) c [])
      (s4 a (List.replicate (2 * n) true) c [])
      (7 * n + 2) (a.length + c.length + 2 * n + 2) := by
  have h1 := double1S_phase1 n a c []
  have h2 := double1S_phase2 (2 * n) a [] c
  simp only [List.append_nil, List.length_nil] at h1 h2
  exact (h1.seq h2).mono (by omega) (by omega)

private def repS4 : Nat → SProg 4 → SProg 4
  | 0, _ => .nop
  | k + 1, P => .seq P (repS4 k P)

private theorem repDouble1S_run_clean :
    ∀ (k n : Nat) (a c : Word),
      SRun (repS4 k double1S) (s4 a (List.replicate n true) c [])
        (s4 a (List.replicate (n * 2 ^ k) true) c [])
        (9 * (n + 1) * (2 ^ k - 1)) (a.length + c.length + n * 2 ^ k + 2) := by
  intro k; induction k with
  | zero =>
      intro n a c
      exact ⟨0, totalLen (s4 a (List.replicate n true) c []), Nat.zero_le _,
        by rw [totalLen_s4, List.length_replicate, List.length_nil, Nat.pow_zero, Nat.mul_one]; omega,
        by simpa only [repS4, Nat.pow_zero, Nat.mul_one] using
          SRuns.nop (s4 a (List.replicate n true) c [])⟩
  | succ k ih =>
      intro n a c
      have h1 := double1S_run n a c
      have h2 := ih (2 * n) a c
      have heq : 2 * n * 2 ^ k = n * 2 ^ (k + 1) := by rw [Nat.pow_succ]; ac_rfl
      rw [heq] at h2
      have hT : (7 * n + 2) + 9 * (2 * n + 1) * (2 ^ k - 1) ≤
          9 * (n + 1) * (2 ^ (k + 1) - 1) := by
        have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        rw [Nat.pow_succ]
        have hsub : 2 ^ k * 2 - 1 = 2 * (2 ^ k - 1) + 1 := by omega
        rw [hsub, Nat.mul_add (9 * (n + 1)), Nat.mul_one]
        have he1 : 9 * (n + 1) * (2 * (2 ^ k - 1)) = 18 * (n + 1) * (2 ^ k - 1) := by
          have : 9 * (n + 1) * (2 * (2 ^ k - 1)) = (9 * 2) * (n + 1) * (2 ^ k - 1) := by ac_rfl
          rw [this]
        have hle1 : 9 * (2 * n + 1) * (2 ^ k - 1) ≤ 18 * (n + 1) * (2 ^ k - 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      exact (h1.seq h2).mono hT (by
        have : 2 * n ≤ n * 2 ^ (k + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc, Nat.mul_comm n 2]
          exact Nat.le_mul_of_pos_right (2 * n) (Nat.one_le_pow k 2 (by decide))
        omega)

private theorem whileExpDouble_run (K : Nat) :
    ∀ (c : Word) (n : Nat) (a : Word),
      SRun (.whilePop 2 (repS4 K double1S) (repS4 K double1S))
        (s4 a (List.replicate n true) c [])
        (s4 a (List.replicate (n * 2 ^ (K * c.length)) true) [] [])
        (10 * (n + 1) * (c.length + 1) * 2 ^ (K * c.length))
        (a.length + c.length + n * 2 ^ (K * c.length) + 2)
  | [], n, a =>
      ⟨1, totalLen (s4 a (List.replicate n true) [] []),
        by simp only [List.length_nil, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]; omega,
        by rw [totalLen_s4, List.length_replicate, List.length_nil, Nat.mul_zero, Nat.pow_zero,
          Nat.mul_one]; omega,
        by simpa only [List.length_nil, Nat.mul_zero, Nat.pow_zero, Nat.mul_one] using
          SRuns.whileNil (s4_2 a (List.replicate n true) [] [])⟩
  | bit :: cs, n, a => by
      have hstep := repDouble1S_run_clean K n a cs
      have ih := whileExpDouble_run K cs (n * 2 ^ K) a
      have hexp : n * 2 ^ K * 2 ^ (K * cs.length) = n * 2 ^ (K * (bit :: cs).length) := by
        rw [List.length_cons, Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm (2 ^ (K * cs.length)),
          ← Nat.mul_assoc]
      rw [hexp] at ih
      obtain ⟨t1, m1, ht1, hm1, hr1⟩ := hstep
      obtain ⟨t2, m2, ht2, hm2, hr2⟩ := ih
      have hr : SRuns _ (s4 a (List.replicate n true) (bit :: cs) []) (t1 + t2 + 1)
          (max (totalLen (s4 a (List.replicate n true) (bit :: cs) [])) (max m1 m2))
          (s4 a (List.replicate (n * 2 ^ (K * (bit :: cs).length)) true) [] []) :=
        SRuns.whileCons (s4_2 a (List.replicate n true) (bit :: cs) [])
          (by rw [supd_s4_2]; cases bit <;> exact hr1) hr2
      have hpK : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by decide)
      have hpC : 1 ≤ 2 ^ (K * cs.length) := Nat.one_le_pow _ 2 (by decide)
      have hpAll : 2 ^ (K * (bit :: cs).length) = 2 ^ K * 2 ^ (K * cs.length) := by
        rw [List.length_cons, Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
      have hT : t1 + t2 + 1 ≤
          10 * (n + 1) * ((bit :: cs).length + 1) * 2 ^ (K * (bit :: cs).length) := by
        have hA : 9 * (n + 1) * (2 ^ K - 1) + 1 ≤ 10 * (n + 1) * 2 ^ (K * (bit :: cs).length) := by
          have h1 : 9 * (n + 1) * (2 ^ K - 1) + 1 ≤ 10 * (n + 1) * 2 ^ K := by
            have hle : 9 * (n + 1) * (2 ^ K - 1) ≤ 9 * (n + 1) * 2 ^ K :=
              Nat.mul_le_mul_left _ (Nat.sub_le _ _)
            have hpos : 1 ≤ (n + 1) * 2 ^ K := Nat.mul_pos (Nat.succ_pos n) hpK
            have h10 : 10 * (n + 1) * 2 ^ K = 9 * (n + 1) * 2 ^ K + (n + 1) * 2 ^ K := by
              rw [← Nat.add_mul, show 10 * (n + 1) = 9 * (n + 1) + (n + 1) by omega]
            omega
          rw [hpAll, ← Nat.mul_assoc]
          exact le_trans h1 (Nat.le_mul_of_pos_right _ hpC)
        have hB : 10 * (n * 2 ^ K + 1) * (cs.length + 1) * 2 ^ (K * cs.length) ≤
            10 * (n + 1) * (cs.length + 1) * 2 ^ (K * (bit :: cs).length) := by
          have hle : n * 2 ^ K + 1 ≤ (n + 1) * 2 ^ K := by rw [Nat.add_mul, Nat.one_mul]; omega
          have hmul := Nat.mul_le_mul_right (2 ^ (K * cs.length))
            (Nat.mul_le_mul_right (cs.length + 1) (Nat.mul_le_mul_left 10 hle))
          have heq : 10 * ((n + 1) * 2 ^ K) * (cs.length + 1) * 2 ^ (K * cs.length) =
              10 * (n + 1) * (cs.length + 1) * (2 ^ K * 2 ^ (K * cs.length)) := by ac_rfl
          rw [hpAll]; omega
        have hsplit : 10 * (n + 1) * ((bit :: cs).length + 1) * 2 ^ (K * (bit :: cs).length) =
            10 * (n + 1) * (cs.length + 1) * 2 ^ (K * (bit :: cs).length) +
            10 * (n + 1) * 2 ^ (K * (bit :: cs).length) := by
          simp only [List.length_cons]
          rw [Nat.mul_add (10 * (n + 1)), Nat.mul_one, Nat.add_mul]
        omega
      have hM : max (totalLen (s4 a (List.replicate n true) (bit :: cs) [])) (max m1 m2) ≤
          a.length + (bit :: cs).length + n * 2 ^ (K * (bit :: cs).length) + 2 := by
        rw [totalLen_s4, List.length_replicate, List.length_nil]
        have hle1 : n ≤ n * 2 ^ (K * (bit :: cs).length) :=
          Nat.le_mul_of_pos_right n (Nat.one_le_pow _ 2 (by decide))
        have hle2 : n * 2 ^ K ≤ n * 2 ^ (K * (bit :: cs).length) := by
          rw [hpAll, ← Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ hpC
        simp only [List.length_cons] at *; omega
      exact ⟨t1 + t2 + 1, _, hT, hM, hr⟩

private theorem whilePushTrue31_run :
    ∀ (d a b c : Word),
      SRun (.whilePop 3 (.push 1 true) (.push 1 true)) (s4 a b c d)
        (s4 a (List.replicate d.length true ++ b) c [])
        (2 * d.length + 1) (a.length + b.length + c.length + d.length + 1)
  | [], a, b, c =>
      ⟨1, totalLen (s4 a b c []), by omega, by rw [totalLen_s4]; simp only [List.length_nil]; omega,
        SRuns.whileNil (s4_3 a b c [])⟩
  | bit :: ds, a, b, c => by
      have hbody : SRun (.push 1 true) (s4 a b c ds) (s4 a (true :: b) c ds) 1
          (a.length + b.length + c.length + ds.length + 1) :=
        ⟨1, totalLen (s4 a b c ds) + 1, le_rfl, by rw [totalLen_s4],
          by simpa only [supd_s4_1, s4_1] using SRuns.push (1 : Fin 4) true (s4 a b c ds)⟩
      have ih := whilePushTrue31_run ds a (true :: b) c
      obtain ⟨t1, m1, ht1, hm1, hr1⟩ := hbody
      obtain ⟨t2, m2, ht2, hm2, hr2⟩ := ih
      have hr : SRuns _ (s4 a b c (bit :: ds)) (t1 + t2 + 1)
          (max (totalLen (s4 a b c (bit :: ds))) (max m1 m2))
          (s4 a (List.replicate ds.length true ++ true :: b) c []) :=
        SRuns.whileCons (s4_3 a b c (bit :: ds)) (by rw [supd_s4_3]; cases bit <;> exact hr1) hr2
      have hrep : List.replicate ds.length true ++ true :: b =
          List.replicate (bit :: ds).length true ++ b := by
        simp only [List.length_cons, List.replicate_succ', List.append_assoc]; rfl
      rw [hrep] at hr
      exact ⟨t1 + t2 + 1, _, by simp only [List.length_cons]; omega,
        by rw [totalLen_s4]; simp only [List.length_cons] at hm2 ⊢; omega, hr⟩

/-- 4-stack machine `expPadS C K` mapping `x ↦ pairWord x (List.replicate (C * 2 ^ (K * (|x| + 1))) true)`
in stack `0` while clearing stacks `1, 2, 3`. -/
def expPadS (C K : Nat) : SProg 4 :=
  .seq (dupMoveS4 0 1 2) <|
  .seq (revMoveS4 1 0) <|
  .seq (.push 2 true) <|
  .seq (pushTruesS 1 C) <|
  .seq (.whilePop 2 (repS4 K double1S) (repS4 K double1S)) <|
  .seq (dupMoveS4 0 2 3) <|
  .seq (revMoveS4 2 1) <|
  .seq (.push 1 false) <|
  .seq (.whilePop 3 (.push 1 true) (.push 1 true)) <|
  .seq (revMoveS4 1 2) (revMoveS4 2 0)

/-- Exact functional, step, and space specification of `expPadS C K`. -/
theorem expPadS_run (C K : Nat) (x : Word) :
    let E := C * 2 ^ (K * (x.length + 1))
    SRun (expPadS C K) (initSState 3 x) (initSState 3 (pairWord x (List.replicate E true)))
      (10 * (C + 1) * (x.length + 2) * 2 ^ (K * (x.length + 1)) + 20 * x.length + 4 * E + C + 20)
      (4 * x.length + E + C + 6) := by
  intro E
  rw [initSState3_eq, initSState3_eq]
  have h1 := dupMoveS4_run (src := 0) (d1 := 1) (d2 := 2) (by decide) (by decide) (by decide)
    x (s4 x [] [] []) (s4_0 ..)
  simp only [supd_s4_0, supd_s4_1, supd_s4_2, s4_1, s4_2, totalLen_s4, List.append_nil,
    List.length_nil] at h1
  have h2 := revMoveS4_run (src := 1) (dst := 0) (by decide)
    x.reverse (s4 [] x.reverse x.reverse []) (s4_1 ..)
  simp only [supd_s4_0, supd_s4_1, s4_0, totalLen_s4, List.reverse_reverse, List.append_nil,
    List.length_reverse, List.length_nil] at h2
  have h3 : SRun (.push 2 true) (s4 x [] x.reverse []) (s4 x [] (true :: x.reverse) []) 1
      (2 * x.length + 1) :=
    ⟨1, totalLen (s4 x [] x.reverse []) + 1, le_rfl,
      by rw [totalLen_s4, List.length_nil, List.length_reverse]; omega,
      by simpa only [supd_s4_2, s4_2] using SRuns.push (2 : Fin 4) true (s4 x [] x.reverse [])⟩
  have h4 := pushTruesS_1_run C x [] (true :: x.reverse) []
  simp only [List.append_nil, List.length_nil, List.length_cons, List.length_reverse] at h4
  have h5 := whileExpDouble_run K (true :: x.reverse) C x
  simp only [List.length_cons, List.length_reverse] at h5
  rw [show x.length + 1 + 1 = x.length + 2 by omega] at h5
  have h6 := dupMoveS4_run (src := 0) (d1 := 2) (d2 := 3) (by decide) (by decide) (by decide)
    x (s4 x (List.replicate E true) [] []) (s4_0 ..)
  simp only [supd_s4_0, supd_s4_2, supd_s4_3, s4_2, s4_3, totalLen_s4, List.append_nil,
    List.length_nil, List.length_replicate] at h6
  have h7 := revMoveS4_run (src := 2) (dst := 1) (by decide)
    x.reverse (s4 [] (List.replicate E true) x.reverse x.reverse) (s4_2 ..)
  simp only [supd_s4_1, supd_s4_2, s4_1, totalLen_s4, List.reverse_reverse, List.length_reverse,
    List.length_nil, List.length_replicate] at h7
  have h8 : SRun (.push 1 false) (s4 [] (x ++ List.replicate E true) [] x.reverse)
      (s4 [] (false :: (x ++ List.replicate E true)) [] x.reverse) 1 (2 * x.length + E + 1) :=
    ⟨1, totalLen (s4 [] (x ++ List.replicate E true) [] x.reverse) + 1, le_rfl,
      by rw [totalLen_s4, List.length_nil, List.length_append, List.length_replicate,
        List.length_reverse]; omega,
      by simpa only [supd_s4_1, s4_1] using
        SRuns.push (1 : Fin 4) false (s4 [] (x ++ List.replicate E true) [] x.reverse)⟩
  have h9 := whilePushTrue31_run x.reverse [] (false :: (x ++ List.replicate E true)) []
  simp only [List.length_reverse, List.length_nil, List.length_cons, List.length_append,
    List.length_replicate] at h9
  have hpw : List.replicate x.length true ++ false :: (x ++ List.replicate E true) =
      pairWord x (List.replicate E true) := by
    simp only [pairWord, SATCertificate.unary, List.append_assoc, List.cons_append, List.nil_append]
  rw [hpw] at h9
  have h10 := revMoveS4_run (src := 1) (dst := 2) (by decide)
    (pairWord x (List.replicate E true)) (s4 [] (pairWord x (List.replicate E true)) [] [])
    (s4_1 ..)
  simp only [supd_s4_1, supd_s4_2, s4_2, totalLen_s4, List.append_nil, List.length_nil,
    pairWord_length, List.length_replicate] at h10
  have h11 := revMoveS4_run (src := 2) (dst := 0) (by decide)
    (pairWord x (List.replicate E true)).reverse
    (s4 [] [] (pairWord x (List.replicate E true)).reverse []) (s4_2 ..)
  simp only [supd_s4_0, supd_s4_2, s4_0, totalLen_s4, List.reverse_reverse, List.append_nil,
    List.length_reverse, List.length_nil, pairWord_length, List.length_replicate] at h11
  have hall := h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq (h8.seq (h9.seq
    (h10.seq h11)))))))))
  exact hall.mono (by omega) (by omega)

private theorem toConfig_initSState3 (w : Word) (nl nr : Nat) :
    BinaryMachine.toConfig (0, rView (blanks nl) (warena (stoList (initSState 3 w)) ++ blanks (nr + 1))) =
    BinaryMachine.toConfig (BinaryMachine.initial w) := by
  have hst : stoList (initSState 3 w) = [w, [], [], []] := by
    simp only [stoList, List.finRange, List.ofFn_succ, List.ofFn_zero, List.map_cons,
      List.map_nil, initSState]
    rfl
  rw [hst]
  have hwar : warena [w, [], [], []] ++ blanks (nr + 1) =
      w.map some ++ List.replicate (nr + 5) none := by
    simp only [warena, wslot, blanks, List.map_nil, List.nil_append, List.append_assoc,
      List.cons_append, ← List.replicate_succ]
  rw [hwar]
  cases w with
  | nil =>
      rw [show ([].map some ++ List.replicate (nr + 5) none : List Sym) =
          none :: List.replicate (nr + 4) none by simp [List.replicate_succ]]
      simpa only [rView, blanks, BinaryMachine.initial, List.map_nil, List.nil_append,
        List.head?_nil, Option.getD_none, List.tail_nil, List.head?_cons, Option.getD_some,
        List.tail_cons] using BinaryTapeCongruence.padding 0 [] [] none nl (nr + 4)
  | cons b ws =>
      simpa only [rView, blanks, BinaryMachine.initial, List.map_cons, List.cons_append,
        List.nil_append, List.head?_cons, Option.getD_some, List.tail_cons] using
        BinaryTapeCongruence.padding 0 [] (ws.map some) (some b) nl (nr + 5)

private theorem toConfig_shift_rView (q : Nat) (w : Word) (nl nr : Nat) :
    BinaryMachine.toConfig (q, rView (blanks nl) (warena (stoList (initSState 3 w)) ++ blanks (nr + 1))) =
    BinaryMachine.toConfig (shiftConfig q (BinaryMachine.initial w)) := by
  have h0 := toConfig_initSState3 w nl nr
  have ht : BinaryMachine.toTape (rView (blanks nl) (warena (stoList (initSState 3 w)) ++ blanks (nr + 1))) =
      BinaryMachine.toTape (BinaryMachine.initial w).2 := congrArg (fun c => c.Tape) h0
  change (⟨q, BinaryMachine.toTape _⟩ : Turing.TM0.Cfg _ _) = ⟨q, BinaryMachine.toTape _⟩
  rw [ht]; rfl

private theorem lin_le_pow2 (n : Nat) : n + 1 ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
      rw [Nat.pow_succ]; omega

/-- Any `BMPolyTimeFn g` composed after the exponential padder `x ↦ pairWord x (replicate (C * 2^(K*(|x|+1))) true)`
is computable by a physical 3-symbol `BinaryMachine` transducer in `DTIME(2^{O(|x|)})`. -/
theorem bmExpTimeFn_of_poly_on_expPad {g f : Word → Word} (hg : BMPolyTimeFn g) (C K : Nat)
    (heq : ∀ x : Word, g (pairWord x (List.replicate (C * 2 ^ (K * (x.length + 1))) true)) = f x) :
    BMExpTimeFn f := by
  rcases hg with ⟨⟨tail, cg, dg, hspec⟩⟩
  let B := compileSProg (expPadS C K)
  let prog := B.chainProgram tail
  have hK1 : 1 ≤ K + 1 := Nat.succ_pos K
  let K' := max (2 * (K + 1)) (dg * (K + 1) + 1)
  let A := C + 20
  let C_tot := 16 * (40 * A * (5 * A + 10)) + cg * (5 * A) ^ dg + 200
  refine ⟨prog, C_tot, K', fun x => ?_⟩
  let E := C * 2 ^ (K * (x.length + 1))
  let y := pairWord x (List.replicate E true)
  obtain ⟨tS, mS, htS, hmS, hruns⟩ := expPadS_run C K x
  have hinst : Installed B prog 0 (exits1 (B.len + 2)) := chainProgram_installed B tail
  obtain ⟨T0, nl', nr', hT0, hex0⟩ := compileSProg_exec hruns hinst 0 0
  have hBpos : 0 < B.len := by
    have h1 : 0 < (compileSProg (dupMoveS4 0 1 2)).len := by
      simp only [dupMoveS4, compileSProg, Block.loop_len, Block.seq2_len, Block.branch3_len]
      omega
    have h2 : B.len = (compileSProg (dupMoveS4 0 1 2)).len +
        (compileSProg (.seq (revMoveS4 1 0) (.seq (.push 2 true) (.seq (pushTruesS 1 C)
          (.seq (.whilePop 2 (repS4 K double1S) (repS4 K double1S))
            (.seq (dupMoveS4 0 2 3) (.seq (revMoveS4 2 1) (.seq (.push 1 false)
              (.seq (.whilePop 3 (.push 1 true) (.push 1 true))
                (.seq (revMoveS4 1 2) (revMoveS4 2 0))))))))))).len := by
      simp only [B, expPadS, compileSProg, Block.seq_len]
    omega
  have hent : entry B 0 (exits1 (B.len + 2)) = 0 := entry_of_pos hBpos 0 (exits1 (B.len + 2))
  rw [hent] at hex0
  have hstart : BinaryMachine.toConfig (0,
      rView (blanks 0) (warena (stoList (initSState 3 x)) ++ blanks 1)) =
      BinaryMachine.toConfig (BinaryMachine.initial x) := toConfig_initSState3 x 0 0
  obtain ⟨c₀, hex_c0, hcfg_c0⟩ := BinaryTapeCongruence.executes prog hex0 hstart
  have hcfg_y : BinaryMachine.toConfig c₀ =
      BinaryMachine.toConfig (shiftConfig (B.len + 2) (BinaryMachine.initial y)) :=
    hcfg_c0.symm.trans (toConfig_shift_rView (B.len + 2) y nl' nr')
  have htail := hspec y
  rw [heq x] at htail
  have hpow_base : 2 ^ (K * (x.length + 1)) ≤ 2 ^ ((K + 1) * (x.length + 1)) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_succ K))
  have hx_pow : x.length + 1 ≤ 2 ^ (x.length + 1) := lin_le_pow2 x.length
  have hx_powK : x.length + 1 ≤ 2 ^ ((K + 1) * (x.length + 1)) :=
    le_trans hx_pow (Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_left (x.length + 1) (Nat.succ_pos K)))
  have h2x_pow : (x.length + 2) * 2 ^ (K * (x.length + 1)) ≤
      2 * 2 ^ ((K + 1) * (x.length + 1)) := by
    have h1 : x.length + 2 ≤ 2 * 2 ^ (x.length + 1) := by omega
    have h2 := Nat.mul_le_mul_right (2 ^ (K * (x.length + 1))) h1
    have heq2 : 2 * 2 ^ (x.length + 1) * 2 ^ (K * (x.length + 1)) =
        2 * 2 ^ ((K + 1) * (x.length + 1)) := by
      rw [Nat.succ_mul K (x.length + 1), Nat.add_comm (K * (x.length + 1)),
        Nat.pow_add 2 (x.length + 1) (K * (x.length + 1))]
      ac_rfl
    omega
  have hE_le : E ≤ C * 2 ^ ((K + 1) * (x.length + 1)) :=
    Nat.mul_le_mul_left C hpow_base
  have hP1 : 1 ≤ 2 ^ ((K + 1) * (x.length + 1)) := Nat.one_le_pow _ 2 (by decide)
  have htS_le : tS ≤ 40 * A * 2 ^ ((K + 1) * (x.length + 1)) := by
    have h1 : 10 * (C + 1) * ((x.length + 2) * 2 ^ (K * (x.length + 1))) ≤
        20 * (C + 1) * 2 ^ ((K + 1) * (x.length + 1)) := by
      have hm := Nat.mul_le_mul_left (10 * (C + 1)) h2x_pow
      have heq' : 10 * (C + 1) * (2 * 2 ^ ((K + 1) * (x.length + 1))) =
          20 * (C + 1) * 2 ^ ((K + 1) * (x.length + 1)) := by
        have : 10 * (C + 1) * (2 * 2 ^ ((K + 1) * (x.length + 1))) =
            (10 * 2) * ((C + 1) * 2 ^ ((K + 1) * (x.length + 1))) := by ac_rfl
        rw [this, Nat.mul_assoc 20]
      omega
    have h1' : 10 * (C + 1) * (x.length + 2) * 2 ^ (K * (x.length + 1)) =
        10 * (C + 1) * ((x.length + 2) * 2 ^ (K * (x.length + 1))) := by ac_rfl
    have h2 : 20 * x.length ≤ 20 * 2 ^ ((K + 1) * (x.length + 1)) := by omega
    have h3 : 4 * E ≤ 4 * C * 2 ^ ((K + 1) * (x.length + 1)) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 hE_le
    have h4 : C + 20 ≤ A * 2 ^ ((K + 1) * (x.length + 1)) := Nat.le_mul_of_pos_right A hP1
    have hsum : 40 * A * 2 ^ ((K + 1) * (x.length + 1)) =
        40 * (C * 2 ^ ((K + 1) * (x.length + 1))) + 800 * 2 ^ ((K + 1) * (x.length + 1)) := by
      dsimp only [A]
      rw [show 40 * (C + 20) = 40 * C + 800 by omega, Nat.add_mul, Nat.mul_assoc 40]
    have h20 : 20 * (C + 1) * 2 ^ ((K + 1) * (x.length + 1)) =
        20 * (C * 2 ^ ((K + 1) * (x.length + 1))) + 20 * 2 ^ ((K + 1) * (x.length + 1)) := by
      rw [show 20 * (C + 1) = 20 * C + 20 by omega, Nat.add_mul, Nat.mul_assoc 20]
    have hCA : A * 2 ^ ((K + 1) * (x.length + 1)) =
        C * 2 ^ ((K + 1) * (x.length + 1)) + 20 * 2 ^ ((K + 1) * (x.length + 1)) := by
      dsimp only [A]; rw [Nat.add_mul]
    rw [hsum]; rw [← h1', h20] at h1; rw [Nat.mul_assoc 4] at h3; rw [hCA] at h4
    omega
  have hmS_le : mS + 4 + 1 ≤ (5 * A + 10) * 2 ^ ((K + 1) * (x.length + 1)) := by
    have h4x : 4 * x.length ≤ 4 * 2 ^ ((K + 1) * (x.length + 1)) := by omega
    have hC11 : C + 11 ≤ A * 2 ^ ((K + 1) * (x.length + 1)) :=
      le_trans (show C + 11 ≤ A by omega) (Nat.le_mul_of_pos_right A hP1)
    have hsum : (5 * A + 10) * 2 ^ ((K + 1) * (x.length + 1)) =
        5 * (C * 2 ^ ((K + 1) * (x.length + 1))) + 110 * 2 ^ ((K + 1) * (x.length + 1)) := by
      dsimp only [A]
      rw [show 5 * (C + 20) + 10 = 5 * C + 110 by omega, Nat.add_mul, Nat.mul_assoc 5]
    have hCA : A * 2 ^ ((K + 1) * (x.length + 1)) =
        C * 2 ^ ((K + 1) * (x.length + 1)) + 20 * 2 ^ ((K + 1) * (x.length + 1)) := by
      dsimp only [A]; rw [Nat.add_mul]
    rw [hsum]; rw [hCA] at hC11; omega
  have hT0_le : T0 ≤ 16 * (40 * A * (5 * A + 10)) * 2 ^ (K' * (x.length + 1)) := by
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 16 htS_le) hmS_le
    have heq' : 16 * (40 * A * 2 ^ ((K + 1) * (x.length + 1))) *
        ((5 * A + 10) * 2 ^ ((K + 1) * (x.length + 1))) =
        16 * (40 * A * (5 * A + 10)) * 2 ^ (2 * (K + 1) * (x.length + 1)) := by
      have h2k : 2 * (K + 1) * (x.length + 1) = (K + 1) * (x.length + 1) + (K + 1) * (x.length + 1) := by
        rw [Nat.two_mul, Nat.add_mul]
      rw [h2k, Nat.pow_add]
      ac_rfl
    have hp : 2 ^ (2 * (K + 1) * (x.length + 1)) ≤ 2 ^ (K' * (x.length + 1)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (le_max_left _ _))
    exact le_trans hT0 (le_trans h1 (by rw [heq']; exact Nat.mul_le_mul_left _ hp))
  have hy_le : y.length + 1 ≤ 5 * A * 2 ^ ((K + 1) * (x.length + 1)) := by
    have hyl : y.length = 2 * x.length + 1 + E := by
      dsimp only [y]; rw [pairWord_length, List.length_replicate]; omega
    have h2x : 2 * x.length + 2 ≤ 2 * 2 ^ ((K + 1) * (x.length + 1)) := by omega
    have h5A : 5 * A * 2 ^ ((K + 1) * (x.length + 1)) =
        5 * (C * 2 ^ ((K + 1) * (x.length + 1))) + 100 * 2 ^ ((K + 1) * (x.length + 1)) := by
      dsimp only [A]
      rw [show 5 * (C + 20) = 5 * C + 100 by omega, Nat.add_mul, Nat.mul_assoc 5]
    rw [h5A]; omega
  have hT1_le : cg * (y.length + 1) ^ dg ≤ cg * (5 * A) ^ dg * 2 ^ (K' * (x.length + 1)) := by
    have h1 : (y.length + 1) ^ dg ≤ (5 * A) ^ dg * 2 ^ (dg * (K + 1) * (x.length + 1)) := by
      have hpow := Nat.pow_le_pow_left hy_le dg
      rw [Nat.mul_pow, ← Nat.pow_mul, show (K + 1) * (x.length + 1) * dg =
        dg * (K + 1) * (x.length + 1) by ac_rfl] at hpow
      exact hpow
    have hp : 2 ^ (dg * (K + 1) * (x.length + 1)) ≤ 2 ^ (K' * (x.length + 1)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _
        (le_trans (Nat.le_succ _) (le_max_right _ _)))
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left cg (le_trans h1 (Nat.mul_le_mul_left _ hp))
  have htot : T0 + cg * (y.length + 1) ^ dg ≤ C_tot * 2 ^ (K' * (x.length + 1)) := by
    dsimp only [C_tot]; simp only [Nat.add_mul]; omega
  exact chainTransducer_eval htot hex_c0 hcfg_y htail

private theorem exp_cek_budget_exists (c k T0 : Nat) :
    ∃ C K, ∀ n s vm : Nat,
      s ≤ c * 2 ^ (k * (n + 1)) →
      vm ≤ c * 2 ^ (k * (n + 1)) →
      5 * s + 1 ≤ C * 2 ^ (K * (n + 1)) ∧
      cekBound (6 * n + 24) 6 (max T0 vm + 12) s ≤ C * 2 ^ (K * (n + 1)) := by
  let A := c + T0 + 60
  let K := 3 * (k + 1)
  refine ⟨100 * A * A * A + 100, K, fun n s vm hs hvm => ?_⟩
  have hP1 : 1 ≤ 2 ^ ((k + 1) * (n + 1)) := Nat.one_le_pow _ 2 (by decide)
  have hPK : 1 ≤ 2 ^ (K * (n + 1)) := Nat.one_le_pow _ 2 (by decide)
  have hpk_le : 2 ^ (k * (n + 1)) ≤ 2 ^ ((k + 1) * (n + 1)) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_succ k))
  have hpk_K : 2 ^ ((k + 1) * (n + 1)) ≤ 2 ^ (K * (n + 1)) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
  have hA1 : 1 ≤ A := by omega
  have hA_A3 : A ≤ A * A * A :=
    le_trans (Nat.le_mul_of_pos_right A hA1) (Nat.le_mul_of_pos_right (A * A) hA1)
  have hs1 : s + 1 ≤ A * 2 ^ ((k + 1) * (n + 1)) := by
    have h1 : s ≤ c * 2 ^ ((k + 1) * (n + 1)) := le_trans hs (Nat.mul_le_mul_left c hpk_le)
    have h2 : (c + 1) * 2 ^ ((k + 1) * (n + 1)) ≤ A * 2 ^ ((k + 1) * (n + 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h2; omega
  have h5s : 5 * s + 1 ≤ (100 * A * A * A + 100) * 2 ^ (K * (n + 1)) := by
    have h1 : s ≤ A * 2 ^ (K * (n + 1)) := le_trans (by omega) (Nat.mul_le_mul_left A hpk_K)
    have h2 : A * 2 ^ (K * (n + 1)) ≤ (A * A * A) * 2 ^ (K * (n + 1)) :=
      Nat.mul_le_mul_right _ hA_A3
    have h3 : (100 * A * A * A + 100) * 2 ^ (K * (n + 1)) =
        100 * (A * A * A * 2 ^ (K * (n + 1))) + 100 * 2 ^ (K * (n + 1)) := by
      rw [Nat.add_mul]; congr 1; ac_rfl
    omega
  refine ⟨h5s, ?_⟩
  have hM6 : 4 * (max T0 vm + 12) + 30 ≤ 6 * A * 2 ^ ((k + 1) * (n + 1)) := by
    have hmax : max T0 vm ≤ A * 2 ^ ((k + 1) * (n + 1)) := by
      apply max_le
      · exact le_trans (show T0 ≤ A by omega) (Nat.le_mul_of_pos_right A hP1)
      · exact le_trans hvm (Nat.mul_le_mul (by omega) hpk_le)
    have h78 : 78 ≤ 2 * A * 2 ^ ((k + 1) * (n + 1)) :=
      le_trans (show 78 ≤ 2 * A by omega) (Nat.le_mul_of_pos_right _ hP1)
    have h4m : 4 * max T0 vm ≤ 4 * A * 2 ^ ((k + 1) * (n + 1)) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 hmax
    have h6e : 6 * A * 2 ^ ((k + 1) * (n + 1)) =
        4 * A * 2 ^ ((k + 1) * (n + 1)) + 2 * A * 2 ^ ((k + 1) * (n + 1)) := by
      rw [← Nat.add_mul, ← Nat.add_mul]
    omega
  have hE : 6 * n + 24 ≤ 6 * A * 2 ^ ((k + 1) * (n + 1)) := by
    have hxn : n + 1 ≤ 2 ^ ((k + 1) * (n + 1)) :=
      le_trans (lin_le_pow2 n) (Nat.pow_le_pow_right (by decide)
        (Nat.le_mul_of_pos_left (n + 1) (Nat.succ_pos k)))
    have h6 : 6 * n + 24 ≤ 24 * (n + 1) := by omega
    exact le_trans h6 (Nat.mul_le_mul (by omega) hxn)
  have hprod1 : (s + 1) * (4 * (max T0 vm + 12) + 30) ≤
      (6 * A * A) * 2 ^ (2 * (k + 1) * (n + 1)) := by
    have h1 := Nat.mul_le_mul hs1 hM6
    have heq : (A * 2 ^ ((k + 1) * (n + 1))) * (6 * A * 2 ^ ((k + 1) * (n + 1))) =
        (6 * A * A) * 2 ^ (2 * (k + 1) * (n + 1)) := by
      have h2k : 2 * (k + 1) * (n + 1) = (k + 1) * (n + 1) + (k + 1) * (n + 1) := by
        rw [Nat.two_mul, Nat.add_mul]
      rw [h2k, Nat.pow_add]
      ac_rfl
    omega
  have hinner : (6 * n + 24) + (s + 1) * (4 * (max T0 vm + 12) + 30) ≤
      (12 * A * A) * 2 ^ (2 * (k + 1) * (n + 1)) := by
    have hp : 2 ^ ((k + 1) * (n + 1)) ≤ 2 ^ (2 * (k + 1) * (n + 1)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right (n + 1) (by omega))
    have hA_A2 : 6 * A ≤ 6 * A * A := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 6 (Nat.le_mul_of_pos_right A hA1)
    have hE' : 6 * n + 24 ≤ (6 * A * A) * 2 ^ (2 * (k + 1) * (n + 1)) :=
      le_trans hE (Nat.mul_le_mul hA_A2 hp)
    have hsum : (12 * A * A) * 2 ^ (2 * (k + 1) * (n + 1)) =
        (6 * A * A) * 2 ^ (2 * (k + 1) * (n + 1)) +
        (6 * A * A) * 2 ^ (2 * (k + 1) * (n + 1)) := by
      have h12 : 12 * A * A = 6 * A * A + 6 * A * A := by
        rw [Nat.mul_assoc 12, Nat.mul_assoc 6, ← Nat.add_mul]
      rw [h12, Nat.add_mul]
    omega
  have houter : (s + 1) * ((6 * n + 24) + (s + 1) * (4 * (max T0 vm + 12) + 30)) ≤
      (12 * A * A * A) * 2 ^ (K * (n + 1)) := by
    have h1 := Nat.mul_le_mul hs1 hinner
    have heq : (A * 2 ^ ((k + 1) * (n + 1))) * ((12 * A * A) * 2 ^ (2 * (k + 1) * (n + 1))) =
        (12 * A * A * A) * 2 ^ (K * (n + 1)) := by
      have hk : K * (n + 1) = (k + 1) * (n + 1) + 2 * (k + 1) * (n + 1) := by
        dsimp only [K]
        rw [show 3 * (k + 1) = (k + 1) + 2 * (k + 1) by omega, Nat.add_mul]
      rw [hk, Nat.pow_add]
      ac_rfl
    omega
  have htail : 6 + (2 * (max T0 vm + 12) + 24) ≤ (6 * A * A * A + 100) * 2 ^ (K * (n + 1)) := by
    have h2m : 2 * (max T0 vm + 12) ≤ 6 * A * 2 ^ ((k + 1) * (n + 1)) := by omega
    have h6A : 6 * A ≤ 6 * A * A * A := by
      have h6 := Nat.mul_le_mul_left 6 hA_A3
      rw [← Nat.mul_assoc, ← Nat.mul_assoc] at h6
      exact h6
    have h2m' : 2 * (max T0 vm + 12) ≤ (6 * A * A * A) * 2 ^ (K * (n + 1)) :=
      le_trans h2m (Nat.mul_le_mul h6A hpk_K)
    rw [Nat.add_mul]; omega
  unfold cekBound
  have h100 : (100 * A * A * A + 100) * 2 ^ (K * (n + 1)) =
      100 * (A * A * A * 2 ^ (K * (n + 1))) + 100 * 2 ^ (K * (n + 1)) := by
    rw [Nat.add_mul, Nat.mul_assoc 100, Nat.mul_assoc 100, Nat.mul_assoc 100]
  have h12 : (12 * A * A * A) * 2 ^ (K * (n + 1)) = 12 * (A * A * A * 2 ^ (K * (n + 1))) := by ac_rfl
  have h6 : (6 * A * A * A + 100) * 2 ^ (K * (n + 1)) =
      6 * (A * A * A * 2 ^ (K * (n + 1))) + 100 * 2 ^ (K * (n + 1)) := by
    rw [Nat.add_mul, Nat.mul_assoc 6, Nat.mul_assoc 6, Nat.mul_assoc 6]
  omega

/-- **Higher-Order `LFPL` Physical Exponential-Time Soundness (`higherOrder_to_bmExpTimeFn`):**
Every closed higher-order `LFPL` program `e : [.affine .word] ⊢ .word` computes a physical
3-symbol `BinaryMachine` transducer function in `DTIME(2^{O(|x|)})` (`BMExpTimeFn`). -/
theorem higherOrder_to_bmExpTimeFn {e : LFPLTerm} {F : Word → Word}
    (ht : HasLFPLType .higherOrder [.affine .word] e .word)
    (heval : ∀ w : Word, ∃ s, EvalLFPL [.word w] e (.word (F w)) s) :
    BMExpTimeFn F := by
  obtain ⟨c, k, hbd⟩ := higherOrder_lfpl_exp_step_bound ht
  obtain ⟨C, K, hCK⟩ := exp_cek_budget_exists c k (encTermP e).length
  let initValFn : Word → Word := fun w => tagVWord ++ encWordP w
  have hinit : CorePolyTimeFn initValFn := core_append (core_const tagVWord) core_encWordP
  have hiter : BMPolyTimeFn (cekIterExec e initValFn decDoneWordP) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_cekIterExec e hinit core_decDoneWordP)
  refine bmExpTimeFn_of_poly_on_expPad hiter C K fun w => ?_
  obtain ⟨out, steps, vmax, hevMax, hev1, hs, hvm, _⟩ := hbd w
  obtain ⟨s', hev2⟩ := heval w
  have hout : out = F w := by
    have hv := evalLFPL_val_unique hev1 hev2
    injection hv
  subst hout
  obtain ⟨hb1, hb2⟩ := hCK w.length steps vmax hs hvm
  have hE : (encEnvP [.word w]).length ≤ 6 * w.length + 24 := by
    simp only [encEnvP, encValP, tagECons, tagVWord, tagENil, op6, List.length_append,
      List.length_cons, List.length_nil, encWordP_length]
    omega
  have hbud_t : 5 * steps + 1 ≤ (List.replicate (C * 2 ^ (K * (w.length + 1))) true).length := by
    rw [List.length_replicate]; exact hb1
  have hbud_sz : cekBound (encEnvP [.word w]).length 6 (max (encTermP e).length vmax + 12) steps ≤
      (List.replicate (C * 2 ^ (K * (w.length + 1))) true).length := by
    rw [List.length_replicate]
    exact le_trans (cekBound_mono hE le_rfl le_rfl le_rfl) hb2
  exact (cekIterExec_eq e (initValFn := initValFn) (initV := .word w) (v := .word (F w))
    rfl hevMax hbud_t hbud_sz).trans (decDoneWordP_enc (F w))

end CEKPeakBoundsAndMachines

/-! ## Section 2: Exact `LFPL₁ = FP`, Non-Size-Increasing `FP`, & `BC` / `RamifiedRec` Equivalences -/

section ExactFPAndBCEquivalences

/-- `bmReadPrefix` in `PNP.HofmannLFPLCore` agrees identically with `readTapePrefix` in
`PNP.HeytingFPBinaryBridge`. -/
theorem bmReadPrefix_eq_readTapePrefix :
    ∀ xs : List BinaryMachine.Symbol, bmReadPrefix xs = readTapePrefix xs
  | [] => rfl
  | none :: _ => rfl
  | some b :: rest => congrArg (b :: ·) (bmReadPrefix_eq_readTapePrefix rest)

/-- Non-size-increasing property for binary word functions: `∀ x, |F x| ≤ |x|`. -/
def NonSizeIncreasing (F : Word → Word) : Prop :=
  ∀ x : Word, (F x).length ≤ x.length

/-- Computability of `F : Word → Word` by a closed first-order `LFPL₁` program supplied with
polynomial diamond padding `padDiamonds cp dp x`. -/
def LFPL1WithPolyDiamonds (F : Word → Word) : Prop :=
  ∃ (e : LFPLTerm) (cp dp : Nat),
    HasLFPLType .firstOrder [.affine (.tensor .word .word)] e .word ∧
    ∀ x : Word, ∃ s,
      EvalLFPL [.pair (.word x) (.word (padDiamonds cp dp x))] e (.word (F x)) s

/-- Scratch-preserving computability of `F : Word → Word` in `LFPL₁`: a closed program
`e : Word ⊗ Word ⊢ Word ⊗ Word` taking `(x, padDiamonds cp dp x)` returns `(F x, rem)` with
the borrowed polynomial diamond scratch returned intact (`(padDiamonds cp dp x).length ≤ rem.length`). -/
def LFPL1ScratchPreserving (F : Word → Word) : Prop :=
  ∃ (e : LFPLTerm) (cp dp : Nat),
    HasLFPLType .firstOrder [.affine (.tensor .word .word)] e (.tensor .word .word) ∧
    ∀ x : Word, ∃ rem s,
      EvalLFPL [.pair (.word x) (.word (padDiamonds cp dp x))] e
        (.pair (.word (F x)) (.word rem)) s ∧
      (padDiamonds cp dp x).length ≤ rem.length

/-- **Pure `LFPL₁` Non-Size-Increasing `FP` Soundness (`lfpl1_pure_sound_nonSizeIncreasing_bmFP`):**
Every closed pure first-order `LFPL₁` program `e : [.affine .word] ⊢ .word` computes a
non-size-increasing (`|F x| ≤ |x|`) physical polynomial-time `BinaryMachine` transducer function. -/
theorem lfpl1_pure_sound_nonSizeIncreasing_bmFP {e : LFPLTerm} {F : Word → Word}
    (ht : HasLFPLType .firstOrder [.affine .word] e .word)
    (heval : ∀ x : Word, ∃ s, EvalLFPL [.word x] e (.word (F x)) s) :
    BMPolyTimeFn F ∧ NonSizeIncreasing F := by
  refine ⟨lfpl1_to_bmPolyTimeFn ht heval, fun x => ?_⟩
  obtain ⟨s, hs⟩ := heval x
  exact lfpl_word_nonSizeIncreasing ht hs

private theorem bmPolyTimeFn_to_simBM_LFPL {F : Word → Word} (hF : BMPolyTimeFn F) :
    ∃ (p : BinaryMachine.Program) (cp dp : Nat),
      ∀ x : Word, ∃ rem s,
        EvalLFPL [.pair (.word x) (.word (padDiamonds cp dp x))] (simBM_LFPL p)
          (.pair (.word (F x)) (.word rem)) s ∧
        (F x).length + rem.length = x.length + (padDiamonds cp dp x).length := by
  rcases hF with ⟨w⟩
  let cp := 4 * w.coeff + 16
  let dp := max w.deg 1
  refine ⟨w.prog, cp, dp, fun x => ?_⟩
  have hxn : 1 ≤ x.length + 1 := Nat.succ_pos x.length
  have hpow1 : x.length + 1 ≤ (x.length + 1) ^ dp := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hxn (le_max_right w.deg 1)
  have hpowd : (x.length + 1) ^ w.deg ≤ (x.length + 1) ^ dp :=
    Nat.pow_le_pow_right hxn (le_max_left w.deg 1)
  have hpad_len : (padDiamonds cp dp x).length = cp * (x.length + 1) ^ dp :=
    padDiamonds_length cp dp x
  have hpad_ge : 2 * x.length + 8 ≤ (padDiamonds cp dp x).length := by
    have h16 : 16 * (x.length + 1) ≤ cp * (x.length + 1) ^ dp :=
      Nat.mul_le_mul (by dsimp only [cp]; omega) hpow1
    omega
  have hT_le : w.coeff * (x.length + 1) ^ w.deg ≤ (padDiamonds cp dp x).length / 4 := by
    have h4 : 4 * (w.coeff * (x.length + 1) ^ w.deg) ≤ cp * (x.length + 1) ^ dp := by
      have h1 : 4 * w.coeff ≤ cp := by dsimp only [cp]; omega
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul h1 hpowd
    omega
  obtain ⟨t, ht, final, hex, hhalt⟩ := (evalTransducer_spec w.prog x _ (F x)).mp (w.spec x)
  have hev_pad : evalTransducer w.prog x ((padDiamonds cp dp x).length / 4) = some (F x) :=
    (evalTransducer_spec w.prog x ((padDiamonds cp dp x).length / 4) (F x)).mpr
      ⟨t, le_trans ht hT_le, final, hex, hhalt⟩
  unfold evalTransducer haltWordOutput at hev_pad
  split_ifs at hev_pad with hisHalt
  have hout : bmReadPrefix
      ((BinaryMachine.boundedRun w.prog ((padDiamonds cp dp x).length / 4)
          (BinaryMachine.initial x)).1.2.2.1 ::
        (BinaryMachine.boundedRun w.prog ((padDiamonds cp dp x).length / 4)
          (BinaryMachine.initial x)).1.2.2.2) = F x := by
    rw [bmReadPrefix_eq_readTapePrefix]
    exact Option.some.inj hev_pad
  have hsim := evalLFPL_simBM_LFPL w.prog x (padDiamonds cp dp x) hpad_ge
  dsimp only at hsim
  rw [hout] at hsim
  exact hsim

/-- **Theorem 2a — First-Order `LFPL₁` with Polynomial Diamond Supply Equals `FP`
(`bmPolyTimeFn_iff_lfpl1_with_poly_diamonds`):**
A word function `F : Word → Word` is computable by a physical clocked polynomial-time
3-symbol `BinaryMachine` transducer (`BMPolyTimeFn F`) if and only if it is computed by a closed
first-order `LFPL₁` program supplied with polynomial diamond padding `padDiamonds cp dp x`. -/
theorem bmPolyTimeFn_iff_lfpl1_with_poly_diamonds (F : Word → Word) :
    BMPolyTimeFn F ↔ LFPL1WithPolyDiamonds F := by
  constructor
  · intro hF
    obtain ⟨p, cp, dp, hsim⟩ := bmPolyTimeFn_to_simBM_LFPL hF
    refine ⟨.letPair (simBM_LFPL p) (.var 0), cp, dp, ?_, fun x => ?_⟩
    · exact .letPair (.cons (.left (.tensor .word .word)) .nil) (hasLFPLType_simBM_LFPL p)
        (.varAffine rfl)
    · obtain ⟨rem, s, hs, _⟩ := hsim x
      exact ⟨_, .letPair hs (.var rfl)⟩
  · rintro ⟨e, cp, dp, ht, heval⟩
    exact lfpl1_pair_to_bmPolyTimeFn ht heval

/-- **Theorem 2b — Scratch-Preserving `LFPL₁` Equals Non-Size-Increasing `FP`
(`lfpl1_computable_iff_nonSizeIncreasing_bmFP`):**
A word function `F : Word → Word` is computed by a scratch-preserving closed first-order `LFPL₁`
program returning its borrowed polynomial diamond pad intact (`LFPL1ScratchPreserving F`) if and
only if `F` is in `FP` (`BMPolyTimeFn F`) AND non-size-increasing (`∀ x, |F x| ≤ |x|`). -/
theorem lfpl1_computable_iff_nonSizeIncreasing_bmFP (F : Word → Word) :
    LFPL1ScratchPreserving F ↔ BMPolyTimeFn F ∧ NonSizeIncreasing F := by
  constructor
  · rintro ⟨e, cp, dp, ht, heval⟩
    refine ⟨lfpl1_pairToPair_to_bmPolyTimeFn ht (fun x => by
      obtain ⟨rem, s, hs, _⟩ := heval x
      exact ⟨rem, s, hs⟩), fun x => ?_⟩
    obtain ⟨rem, s, hs, hrem⟩ := heval x
    have hnsi := lfpl_wordPair_nonSizeIncreasing ht hs
    omega
  · rintro ⟨hF, hnsi⟩
    obtain ⟨p, cp, dp, hsim⟩ := bmPolyTimeFn_to_simBM_LFPL hF
    refine ⟨simBM_LFPL p, cp, dp, hasLFPLType_simBM_LFPL p, fun x => ?_⟩
    obtain ⟨rem, s, hs, hcons⟩ := hsim x
    have hx := hnsi x
    exact ⟨rem, s, hs, by omega⟩

/-- **Theorem 2c — Exact Equivalence of `LFPL₁` with Bellantoni–Cook Safe Recursion `BC`
(`lfpl1_with_poly_diamonds_iff_inBCFunc`):**
`LFPL1WithPolyDiamonds F ↔ InBCFunc F`, bridging Hofmann's diamond-linear type system directly
to Bellantoni and Cook's (1992) tiered function algebra `BC`. -/
theorem lfpl1_with_poly_diamonds_iff_inBCFunc (F : Word → Word) :
    LFPL1WithPolyDiamonds F ↔ InBCFunc F :=
  (bmPolyTimeFn_iff_lfpl1_with_poly_diamonds F).symm.trans (bellantoni_cook_fp_equivalence F).2.2.symm

/-- **Corollary — Exact Equivalence of `LFPL₁` with Leivant's Ramified Recurrence `RamifiedRec`:**
`LFPL1WithPolyDiamonds F ↔ InRamifiedRec F`. -/
theorem lfpl1_with_poly_diamonds_iff_inRamifiedRec (F : Word → Word) :
    LFPL1WithPolyDiamonds F ↔ InRamifiedRec F :=
  (lfpl1_with_poly_diamonds_iff_inBCFunc F).trans (inRamifiedRec_iff_inBCFunc F).symm

end ExactFPAndBCEquivalences

/-! ## Section 3: Higher-Order `LFPL` `2^n` Stepping-Up Separation & Grand Synthesis -/

section HigherOrderSeparationAndSynthesis

mutual
  /-- Beta-reduction-instrumented big-step evaluation `EvalLFPLBetas ρ e v steps betas`:
  mirrors `EvalLFPL` rule-for-rule while explicitly counting the exact number `betas` of
  function applications (beta-reductions) performed during evaluation. -/
  inductive EvalLFPLBetas : List LFPLVal → LFPLTerm → LFPLVal → Nat → Nat → Prop
    | var {ρ : List LFPLVal} {i : Nat} {v : LFPLVal} :
        ρ[i]? = some v →
        EvalLFPLBetas ρ (.var i) v 1 0
    | unit {ρ : List LFPLVal} :
        EvalLFPLBetas ρ .unit .unit 1 0
    | bLit {ρ : List LFPLVal} (b : Bool) :
        EvalLFPLBetas ρ (.bLit b) (.bool b) 1 0
    | ifTrue {ρ : List LFPLVal} {c t f : LFPLTerm} {v : LFPLVal} {s₁ s₂ b₁ b₂ : Nat} :
        EvalLFPLBetas ρ c (.bool true) s₁ b₁ →
        EvalLFPLBetas ρ t v s₂ b₂ →
        EvalLFPLBetas ρ (.ifB c t f) v (1 + s₁ + s₂) (b₁ + b₂)
    | ifFalse {ρ : List LFPLVal} {c t f : LFPLTerm} {v : LFPLVal} {s₁ s₂ b₁ b₂ : Nat} :
        EvalLFPLBetas ρ c (.bool false) s₁ b₁ →
        EvalLFPLBetas ρ f v s₂ b₂ →
        EvalLFPLBetas ρ (.ifB c t f) v (1 + s₁ + s₂) (b₁ + b₂)
    | pair {ρ : List LFPLVal} {e₁ e₂ : LFPLTerm} {v₁ v₂ : LFPLVal} {s₁ s₂ b₁ b₂ : Nat} :
        EvalLFPLBetas ρ e₁ v₁ s₁ b₁ →
        EvalLFPLBetas ρ e₂ v₂ s₂ b₂ →
        EvalLFPLBetas ρ (.pair e₁ e₂) (.pair v₁ v₂) (1 + s₁ + s₂) (b₁ + b₂)
    | letPair {ρ : List LFPLVal} {e body : LFPLTerm} {v₁ v₂ v : LFPLVal} {s₁ s₂ b₁ b₂ : Nat} :
        EvalLFPLBetas ρ e (.pair v₁ v₂) s₁ b₁ →
        EvalLFPLBetas (v₁ :: v₂ :: ρ) body v s₂ b₂ →
        EvalLFPLBetas ρ (.letPair e body) v (1 + s₁ + s₂) (b₁ + b₂)
    | inl {ρ : List LFPLVal} {e : LFPLTerm} {v : LFPLVal} {s b : Nat} :
        EvalLFPLBetas ρ e v s b →
        EvalLFPLBetas ρ (.inl e) (.inl v) (1 + s) b
    | inr {ρ : List LFPLVal} {e : LFPLTerm} {v : LFPLVal} {s b : Nat} :
        EvalLFPLBetas ρ e v s b →
        EvalLFPLBetas ρ (.inr e) (.inr v) (1 + s) b
    | caseInl {ρ : List LFPLVal} {e l r : LFPLTerm} {v₁ v : LFPLVal} {s₁ s₂ b₁ b₂ : Nat} :
        EvalLFPLBetas ρ e (.inl v₁) s₁ b₁ →
        EvalLFPLBetas (v₁ :: ρ) l v s₂ b₂ →
        EvalLFPLBetas ρ (.caseSum e l r) v (1 + s₁ + s₂) (b₁ + b₂)
    | caseInr {ρ : List LFPLVal} {e l r : LFPLTerm} {v₂ v : LFPLVal} {s₁ s₂ b₁ b₂ : Nat} :
        EvalLFPLBetas ρ e (.inr v₂) s₁ b₁ →
        EvalLFPLBetas (v₂ :: ρ) r v s₂ b₂ →
        EvalLFPLBetas ρ (.caseSum e l r) v (1 + s₁ + s₂) (b₁ + b₂)
    | nil {ρ : List LFPLVal} :
        EvalLFPLBetas ρ .nil (.word []) 1 0
    | cons {ρ : List LFPLVal} {d b tl : LFPLTerm} {bit : Bool} {ws : Word}
        {s₁ s₂ s₃ b₁ b₂ b₃ : Nat} :
        EvalLFPLBetas ρ d .diamond s₁ b₁ →
        EvalLFPLBetas ρ b (.bool bit) s₂ b₂ →
        EvalLFPLBetas ρ tl (.word ws) s₃ b₃ →
        EvalLFPLBetas ρ (.cons d b tl) (.word (bit :: ws)) (1 + s₁ + s₂ + s₃) (b₁ + b₂ + b₃)
    | matchNil {ρ : List LFPLVal} {e eNil eCons : LFPLTerm} {v : LFPLVal} {s₁ s₂ b₁ b₂ : Nat} :
        EvalLFPLBetas ρ e (.word []) s₁ b₁ →
        EvalLFPLBetas ρ eNil v s₂ b₂ →
        EvalLFPLBetas ρ (.matchWord e eNil eCons) v (1 + s₁ + s₂) (b₁ + b₂)
    | matchCons {ρ : List LFPLVal} {e eNil eCons : LFPLTerm} {bit : Bool} {ws : Word}
        {v : LFPLVal} {s₁ s₂ b₁ b₂ : Nat} :
        EvalLFPLBetas ρ e (.word (bit :: ws)) s₁ b₁ →
        EvalLFPLBetas (.diamond :: .bool bit :: .word ws :: ρ) eCons v s₂ b₂ →
        EvalLFPLBetas ρ (.matchWord e eNil eCons) v (1 + s₁ + s₂) (b₁ + b₂)
    | foldWord {ρ : List LFPLVal} {w eNil eStep : LFPLTerm} {ws : Word}
        {v₀ v : LFPLVal} {s₁ s₂ s₃ b₁ b₂ b₃ : Nat} :
        EvalLFPLBetas ρ w (.word ws) s₁ b₁ →
        EvalLFPLBetas ρ eNil v₀ s₂ b₂ →
        EvalFoldBetas ρ eStep ws v₀ v s₃ b₃ →
        EvalLFPLBetas ρ (.foldWord w eNil eStep) v (1 + s₁ + s₂ + s₃) (b₁ + b₂ + b₃)
    | dupScalar {ρ : List LFPLVal} {e : LFPLTerm} {v : LFPLVal} {s b : Nat} :
        EvalLFPLBetas ρ e v s b →
        EvalLFPLBetas ρ (.dupScalar e) (.pair v v) (1 + s) b
    | letIn {ρ : List LFPLVal} {e body : LFPLTerm} {v₁ v : LFPLVal} {s₁ s₂ b₁ b₂ : Nat} :
        EvalLFPLBetas ρ e v₁ s₁ b₁ →
        EvalLFPLBetas (v₁ :: ρ) body v s₂ b₂ →
        EvalLFPLBetas ρ (.letIn e body) v (1 + s₁ + s₂) (b₁ + b₂)
    | lam {ρ : List LFPLVal} (A : LFPLTy) (cap : List Bool) (body : LFPLTerm) :
        EvalLFPLBetas ρ (.lam A cap body) (.clos (maskEnv ρ cap) body) 1 0
    | app {ρ env : List LFPLVal} {fn arg body : LFPLTerm} {va vr : LFPLVal}
        {s₁ s₂ s₃ b₁ b₂ b₃ : Nat} :
        EvalLFPLBetas ρ fn (.clos env body) s₁ b₁ →
        EvalLFPLBetas ρ arg va s₂ b₂ →
        EvalLFPLBetas (va :: env) body vr s₃ b₃ →
        EvalLFPLBetas ρ (.app fn arg) vr (1 + s₁ + s₂ + (1 + s₃)) (b₁ + b₂ + b₃ + 1)

  /-- Companion beta-counted fold relation for `foldWord`. -/
  inductive EvalFoldBetas : List LFPLVal → LFPLTerm → Word → LFPLVal → LFPLVal → Nat → Nat → Prop
    | nil {ρ : List LFPLVal} {eStep : LFPLTerm} {v₀ : LFPLVal} :
        EvalFoldBetas ρ eStep [] v₀ v₀ 0 0
    | cons {ρ : List LFPLVal} {eStep : LFPLTerm} {bit : Bool} {ws : Word}
        {v₀ acc v : LFPLVal} {s₁ s₂ b₁ b₂ : Nat} :
        EvalFoldBetas ρ eStep ws v₀ acc s₁ b₁ →
        EvalLFPLBetas (.diamond :: .bool bit :: acc :: ρ) eStep v s₂ b₂ →
        EvalFoldBetas ρ eStep (bit :: ws) v₀ v (1 + s₁ + s₂) (b₁ + b₂)
end

mutual
  /-- Project `EvalLFPLBetas` to the uninstrumented big-step relation `EvalLFPL`. -/
  theorem evalLFPLBetas_to_evalLFPL :
      ∀ {ρ : List LFPLVal} {e : LFPLTerm} {v : LFPLVal} {s b : Nat},
        EvalLFPLBetas ρ e v s b → EvalLFPL ρ e v s
    | _, _, _, _, _, .var hg => .var hg
    | _, _, _, _, _, .unit => .unit
    | _, _, _, _, _, .bLit b => .bLit b
    | _, _, _, _, _, .ifTrue h1 h2 => .ifTrue (evalLFPLBetas_to_evalLFPL h1) (evalLFPLBetas_to_evalLFPL h2)
    | _, _, _, _, _, .ifFalse h1 h2 => .ifFalse (evalLFPLBetas_to_evalLFPL h1) (evalLFPLBetas_to_evalLFPL h2)
    | _, _, _, _, _, .pair h1 h2 => .pair (evalLFPLBetas_to_evalLFPL h1) (evalLFPLBetas_to_evalLFPL h2)
    | _, _, _, _, _, .letPair h1 h2 => .letPair (evalLFPLBetas_to_evalLFPL h1) (evalLFPLBetas_to_evalLFPL h2)
    | _, _, _, _, _, .inl h => .inl (evalLFPLBetas_to_evalLFPL h)
    | _, _, _, _, _, .inr h => .inr (evalLFPLBetas_to_evalLFPL h)
    | _, _, _, _, _, .caseInl h1 h2 => .caseInl (evalLFPLBetas_to_evalLFPL h1) (evalLFPLBetas_to_evalLFPL h2)
    | _, _, _, _, _, .caseInr h1 h2 => .caseInr (evalLFPLBetas_to_evalLFPL h1) (evalLFPLBetas_to_evalLFPL h2)
    | _, _, _, _, _, .nil => .nil
    | _, _, _, _, _, .cons h1 h2 h3 =>
        .cons (evalLFPLBetas_to_evalLFPL h1) (evalLFPLBetas_to_evalLFPL h2) (evalLFPLBetas_to_evalLFPL h3)
    | _, _, _, _, _, .matchNil h1 h2 => .matchNil (evalLFPLBetas_to_evalLFPL h1) (evalLFPLBetas_to_evalLFPL h2)
    | _, _, _, _, _, .matchCons h1 h2 => .matchCons (evalLFPLBetas_to_evalLFPL h1) (evalLFPLBetas_to_evalLFPL h2)
    | _, _, _, _, _, .foldWord h1 h2 h3 =>
        .foldWord (evalLFPLBetas_to_evalLFPL h1) (evalLFPLBetas_to_evalLFPL h2) (evalFoldBetas_to_evalFold h3)
    | _, _, _, _, _, .dupScalar h => .dupScalar (evalLFPLBetas_to_evalLFPL h)
    | _, _, _, _, _, .letIn h1 h2 => .letIn (evalLFPLBetas_to_evalLFPL h1) (evalLFPLBetas_to_evalLFPL h2)
    | _, _, _, _, _, .lam A cap body => .lam A cap body
    | _, _, _, _, _, .app h1 h2 h3 =>
        .app (evalLFPLBetas_to_evalLFPL h1) (evalLFPLBetas_to_evalLFPL h2) (evalLFPLBetas_to_evalLFPL h3)

  /-- Project `EvalFoldBetas` to `EvalFold`. -/
  theorem evalFoldBetas_to_evalFold :
      ∀ {ρ : List LFPLVal} {eStep : LFPLTerm} {ws : Word} {v₀ v : LFPLVal} {s b : Nat},
        EvalFoldBetas ρ eStep ws v₀ v s b → EvalFold ρ eStep ws v₀ v s
    | _, _, _, _, _, _, _, .nil => .nil
    | _, _, _, _, _, _, _, .cons h1 h2 =>
        .cons (evalFoldBetas_to_evalFold h1) (evalLFPLBetas_to_evalLFPL h2)
end

mutual
  /-- Beta-reduction count never exceeds big-step evaluation steps (`betas ≤ steps`). -/
  theorem evalLFPLBetas_betas_le_steps :
      ∀ {ρ : List LFPLVal} {e : LFPLTerm} {v : LFPLVal} {s b : Nat},
        EvalLFPLBetas ρ e v s b → b ≤ s
    | _, _, _, _, _, .var _ => Nat.zero_le _
    | _, _, _, _, _, .unit => Nat.zero_le _
    | _, _, _, _, _, .bLit _ => Nat.zero_le _
    | _, _, _, _, _, .ifTrue h1 h2 => by
        have := evalLFPLBetas_betas_le_steps h1; have := evalLFPLBetas_betas_le_steps h2; omega
    | _, _, _, _, _, .ifFalse h1 h2 => by
        have := evalLFPLBetas_betas_le_steps h1; have := evalLFPLBetas_betas_le_steps h2; omega
    | _, _, _, _, _, .pair h1 h2 => by
        have := evalLFPLBetas_betas_le_steps h1; have := evalLFPLBetas_betas_le_steps h2; omega
    | _, _, _, _, _, .letPair h1 h2 => by
        have := evalLFPLBetas_betas_le_steps h1; have := evalLFPLBetas_betas_le_steps h2; omega
    | _, _, _, _, _, .inl h => by
        have := evalLFPLBetas_betas_le_steps h; omega
    | _, _, _, _, _, .inr h => by
        have := evalLFPLBetas_betas_le_steps h; omega
    | _, _, _, _, _, .caseInl h1 h2 => by
        have := evalLFPLBetas_betas_le_steps h1; have := evalLFPLBetas_betas_le_steps h2; omega
    | _, _, _, _, _, .caseInr h1 h2 => by
        have := evalLFPLBetas_betas_le_steps h1; have := evalLFPLBetas_betas_le_steps h2; omega
    | _, _, _, _, _, .nil => Nat.zero_le _
    | _, _, _, _, _, .cons h1 h2 h3 => by
        have := evalLFPLBetas_betas_le_steps h1; have := evalLFPLBetas_betas_le_steps h2
        have := evalLFPLBetas_betas_le_steps h3; omega
    | _, _, _, _, _, .matchNil h1 h2 => by
        have := evalLFPLBetas_betas_le_steps h1; have := evalLFPLBetas_betas_le_steps h2; omega
    | _, _, _, _, _, .matchCons h1 h2 => by
        have := evalLFPLBetas_betas_le_steps h1; have := evalLFPLBetas_betas_le_steps h2; omega
    | _, _, _, _, _, .foldWord h1 h2 h3 => by
        have := evalLFPLBetas_betas_le_steps h1; have := evalLFPLBetas_betas_le_steps h2
        have := evalFoldBetas_betas_le_steps h3; omega
    | _, _, _, _, _, .dupScalar h => by
        have := evalLFPLBetas_betas_le_steps h; omega
    | _, _, _, _, _, .letIn h1 h2 => by
        have := evalLFPLBetas_betas_le_steps h1; have := evalLFPLBetas_betas_le_steps h2; omega
    | _, _, _, _, _, .lam _ _ _ => Nat.zero_le _
    | _, _, _, _, _, .app h1 h2 h3 => by
        have := evalLFPLBetas_betas_le_steps h1; have := evalLFPLBetas_betas_le_steps h2
        have := evalLFPLBetas_betas_le_steps h3; omega

  /-- Companion bound for `EvalFoldBetas`: `betas ≤ steps`. -/
  theorem evalFoldBetas_betas_le_steps :
      ∀ {ρ : List LFPLVal} {eStep : LFPLTerm} {ws : Word} {v₀ v : LFPLVal} {s b : Nat},
        EvalFoldBetas ρ eStep ws v₀ v s b → b ≤ s
    | _, _, _, _, _, _, _, .nil => Nat.zero_le _
    | _, _, _, _, _, _, _, .cons h1 h2 => by
        have := evalFoldBetas_betas_le_steps h1; have := evalLFPLBetas_betas_le_steps h2; omega
end

/-- Base identity closure `λx : Bool. x` used by Hofmann's higher-order stepping-up term. -/
def idBoolLFPL : LFPLTerm :=
  .lam .bool [false] (.var 0)

/-- Self-composition step closure `λx : Bool. f (f x)` capturing the pure higher-order accumulator
`f : Bool ⊸ Bool` at slot `2` of the `foldWordHO` step context (slot `3` under the binder). -/
def twiceBoolLFPL : LFPLTerm :=
  .lam .bool [false, false, true, false] (.app (.var 3) (.app (.var 3) (.var 0)))

/-- **Hofmann's Higher-Order `LFPL` Exponential Stepping-Up Term (`expCounterLFPL`):**
Folds `twiceBoolLFPL` starting from `idBoolLFPL` over the input word `var 0 : Word` and applies
the resulting `2 ^ |w|`-iterated closure to `true`, executing `2 ^ (|w| + 1) - 1 ≥ 2 ^ |w|`
beta-reductions using zero extra heap cells. -/
def expCounterLFPL : LFPLTerm :=
  .app (.foldWord (.var 0) idBoolLFPL twiceBoolLFPL) (.bLit true)

/-- Word-valued wrapper around `expCounterLFPL` (`Word ⊢ Word`) admitting direct in-place heap
execution via `lfpl_closed_word_zero_allocation`. -/
def expCounterWordLFPL : LFPLTerm :=
  .ifB expCounterLFPL .nil .nil

/-- Higher-order `LFPL` typing certification of `expCounterLFPL : [.affine .word] ⊢ .bool`. -/
theorem hasLFPLType_expCounterLFPL :
    HasLFPLType .higherOrder [.affine .word] expCounterLFPL .bool := by
  refine .app (.cons (.left .word) .nil) ?_ (.bLit true)
  refine .foldWordHO rfl rfl rfl (.varAffine rfl) ?_ ?_
  · exact .lam (.drop .dead .nil) (.varAffine rfl)
  · refine .lam (.drop .dead (.drop (.affine .bool) (.keepPureFun .bool .bool (.drop .dead .nil)))) ?_
    refine .app
      (.cons (.right .bool) (.cons .dead (.cons .dead (.cons (.sharePureFun .bool .bool) (.cons .dead .nil)))))
      (.varPureFun rfl rfl rfl) ?_
    exact .app
      (.cons (.right .bool) (.cons .dead (.cons .dead (.cons (.pureLeft .bool .bool) (.cons .dead .nil)))))
      (.varPureFun rfl rfl rfl) (.varAffine rfl)

/-- Higher-order `LFPL` typing certification of `expCounterWordLFPL : [.affine .word] ⊢ .word`. -/
theorem hasLFPLType_expCounterWordLFPL :
    HasLFPLType .higherOrder [.affine .word] expCounterWordLFPL .word :=
  .ifB (.cons (.left .word) .nil) hasLFPLType_expCounterLFPL .nil .nil

private def iterClosBody : Nat → LFPLTerm
  | 0 => .var 0
  | _ + 1 => .app (.var 3) (.app (.var 3) (.var 0))

private def iterClosEnv : Nat → List LFPLVal
  | 0 => [.unit]
  | n + 1 => [.unit, .unit, .clos (iterClosEnv n) (iterClosBody n), .unit]

private def iterClosVal (n : Nat) : LFPLVal :=
  .clos (iterClosEnv n) (iterClosBody n)

private theorem evalLFPLBetas_iterClos_body :
    ∀ (n : Nat) (b : Bool),
      ∃ s, EvalLFPLBetas (.bool b :: iterClosEnv n) (iterClosBody n) (.bool b) s (2 ^ (n + 1) - 2)
  | 0, _ => ⟨1, .var (i := 0) rfl⟩
  | n + 1, b => by
      obtain ⟨sb, hsb⟩ := evalLFPLBetas_iterClos_body n b
      have hp : 2 ≤ 2 ^ (n + 1) := by
        have := Nat.one_le_pow n 2 (by decide)
        rw [Nat.pow_succ]; omega
      have hcall1 : EvalLFPLBetas (.bool b :: iterClosEnv (n + 1))
          (.app (.var 3) (.var 0)) (.bool b) _ (0 + 0 + (2 ^ (n + 1) - 2) + 1) :=
        .app (.var (i := 3) rfl) (.var (i := 0) rfl) hsb
      have hcall2 : EvalLFPLBetas (.bool b :: iterClosEnv (n + 1))
          (.app (.var 3) (.app (.var 3) (.var 0))) (.bool b) _
          (0 + (0 + 0 + (2 ^ (n + 1) - 2) + 1) + (2 ^ (n + 1) - 2) + 1) :=
        .app (.var (i := 3) rfl) hcall1 hsb
      have hsum : 0 + (0 + 0 + (2 ^ (n + 1) - 2) + 1) + (2 ^ (n + 1) - 2) + 1 =
          2 ^ (n + 2) - 2 := by
        rw [Nat.pow_succ 2 (n + 1)]; omega
      rw [hsum] at hcall2
      exact ⟨_, hcall2⟩

private theorem evalFoldBetas_twiceBool (w : Word) :
    ∀ ws : Word, ∃ s,
      EvalFoldBetas [.word w] twiceBoolLFPL ws (iterClosVal 0) (iterClosVal ws.length) s 0
  | [] => ⟨0, .nil⟩
  | b :: bs => by
      obtain ⟨s1, hf⟩ := evalFoldBetas_twiceBool w bs
      have hstep : EvalLFPLBetas [.diamond, .bool b, iterClosVal bs.length, .word w]
          twiceBoolLFPL (iterClosVal (b :: bs).length) 1 0 :=
        .lam .bool [false, false, true, false] (.app (.var 3) (.app (.var 3) (.var 0)))
      exact ⟨1 + s1 + 1, .cons hf hstep⟩

/-- **Theorem 3a — Hofmann's Higher-Order `2^n` Beta-Reduction Lower Bound
(`higherOrder_lfpl_exponential_lower_bound`):**
For every input word `w : Word`, `expCounterLFPL` evaluates to `true` in exactly
`betas = 2 ^ (w.length + 1) - 1 ≥ 2 ^ w.length` beta-reductions and `steps ≥ 2 ^ w.length`
big-step evaluation transitions. -/
theorem higherOrder_lfpl_exponential_lower_bound (w : Word) :
    ∃ steps betas,
      EvalLFPLBetas [.word w] expCounterLFPL (.bool true) steps betas ∧
      EvalLFPL [.word w] expCounterLFPL (.bool true) steps ∧
      betas = 2 ^ (w.length + 1) - 1 ∧
      2 ^ w.length ≤ betas ∧
      2 ^ w.length ≤ steps := by
  obtain ⟨sf, hsf⟩ := evalFoldBetas_twiceBool w w
  have hfold : EvalLFPLBetas [.word w] (.foldWord (.var 0) idBoolLFPL twiceBoolLFPL)
      (iterClosVal w.length) (1 + 1 + 1 + sf) (0 + 0 + 0) :=
    .foldWord (.var (i := 0) rfl) (.lam .bool [false] (.var 0)) hsf
  obtain ⟨sb, hsb⟩ := evalLFPLBetas_iterClos_body w.length true
  have happ : EvalLFPLBetas [.word w] expCounterLFPL (.bool true) _
      ((0 + 0 + 0) + 0 + (2 ^ (w.length + 1) - 2) + 1) :=
    .app hfold (.bLit true) hsb
  have hp : 1 ≤ 2 ^ w.length := Nat.one_le_pow w.length 2 (by decide)
  have hp2 : 2 ≤ 2 ^ (w.length + 1) := by rw [Nat.pow_succ]; omega
  have hbeq : (0 + 0 + 0) + 0 + (2 ^ (w.length + 1) - 2) + 1 = 2 ^ (w.length + 1) - 1 := by omega
  rw [hbeq] at happ
  have hle : 2 ^ w.length ≤ 2 ^ (w.length + 1) - 1 := by rw [Nat.pow_succ]; omega
  have hbs := evalLFPLBetas_betas_le_steps happ
  exact ⟨_, _, happ, evalLFPLBetas_to_evalLFPL happ, rfl, hle, le_trans hle hbs⟩

private theorem sq_lt_pow2_add_two : ∀ k : Nat, k * k < 2 ^ (k + 2)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | k + 4 => by
      have ih := sq_lt_pow2_add_two (k + 3)
      have h1 : (k + 4) * (k + 4) ≤ 2 * ((k + 3) * (k + 3)) := by
        have hsq : (k + 4) * (k + 4) = (k + 3) * (k + 3) + (2 * k + 7) := by
          simp only [Nat.mul_add, Nat.add_mul]; omega
        have hlin : 2 * k + 7 ≤ (k + 3) * (k + 3) := by
          simp only [Nat.mul_add, Nat.add_mul]; omega
        omega
      have hpow : 2 ^ (k + 4 + 2) = 2 * 2 ^ (k + 3 + 2) := by
        rw [show k + 4 + 2 = (k + 3 + 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      omega

/-- Elementary choice-free asymptotic domination: every polynomial `c * (n + 1) ^ d` is strictly
dominated by `2 ^ n` at some explicit `n : Nat`. -/
theorem poly_lt_exp2 (c d : Nat) : ∃ n : Nat, c * (n + 1) ^ d < 2 ^ n := by
  let s := c + d
  let k := s + 5
  let m := k + 2
  refine ⟨2 ^ m, ?_⟩
  have hc : c < 2 ^ c := Nat.lt_two_pow_self
  have h1 : 2 ^ m + 1 ≤ 2 ^ (m + 1) := by
    have hp : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    have hsucc : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
    omega
  have hpow_d : (2 ^ m + 1) ^ d ≤ 2 ^ (d * (m + 1)) := by
    have h := Nat.pow_le_pow_left h1 d
    rw [← Nat.pow_mul, Nat.mul_comm (m + 1) d] at h
    exact h
  have hmul_lt : c * (2 ^ m + 1) ^ d < 2 ^ (c + d * (m + 1)) := by
    have hpos : 0 < (2 ^ m + 1) ^ d := Nat.pow_pos (Nat.succ_pos _)
    have hlt1 : c * (2 ^ m + 1) ^ d < 2 ^ c * (2 ^ m + 1) ^ d :=
      Nat.mul_lt_mul_of_pos_right hc hpos
    have hle2 : 2 ^ c * (2 ^ m + 1) ^ d ≤ 2 ^ c * 2 ^ (d * (m + 1)) :=
      Nat.mul_le_mul_left (2 ^ c) hpow_d
    rw [← Nat.pow_add] at hle2
    exact Nat.lt_of_lt_of_le hlt1 hle2
  have hexp_le : c + d * (m + 1) ≤ 2 ^ m := by
    have hm_eq : m + 1 = s + 8 := rfl
    have hlin : c + d * (s + 8) ≤ s * (s + 8) := by
      have hc1 : c ≤ c * (s + 8) := Nat.le_mul_of_pos_right c (by omega)
      have hdist : s * (s + 8) = c * (s + 8) + d * (s + 8) := by
        dsimp only [s]; rw [Nat.add_mul]
      omega
    have hquad : s * (s + 8) ≤ k * k := by
      dsimp only [k]
      have h1 : s * (s + 8) = s * s + 8 * s := by rw [Nat.mul_add, Nat.mul_comm s 8]
      have h2 : (s + 5) * (s + 5) = s * s + 10 * s + 25 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      omega
    have hlt := sq_lt_pow2_add_two k
    rw [hm_eq]
    exact le_trans (le_trans hlin hquad) (Nat.le_of_lt hlt)
  exact Nat.lt_of_lt_of_le hmul_lt (Nat.pow_le_pow_right (by decide) hexp_le)

/-- **Theorem 3b — Higher-Order `LFPL` Exponential Separation from First-Order `LFPL₁`
(`higherOrder_lfpl_computes_exp_steps`):**
The closed higher-order `LFPL` program `expCounterWordLFPL : Word ⊢ Word`:
1. is well-typed in higher-order `LFPL` (`HasLFPLType .higherOrder [.affine .word] expCounterWordLFPL .word`),
2. runs completely in place on the concrete `w.length`-cell heap `initWordHeap w` with **zero**
   fresh heap allocations (`H'.length = w.length`),
3. executes `≥ 2 ^ w.length` beta-reductions, big-step steps, and concrete CEK machine transitions
   on every input word `w`, and
4. strictly escapes every polynomial step bound `c * (|w| + 1) ^ d` satisfied by every first-order
   `LFPL₁` program (`lfpl1_poly_step_bound`). -/
theorem higherOrder_lfpl_computes_exp_steps :
    HasLFPLType .higherOrder [.affine .word] expCounterWordLFPL .word ∧
    (∀ w : Word, ∃ steps betas t H' vh O',
      EvalLFPLBetas [.word w] expCounterWordLFPL (.word []) steps betas ∧
      EvalLFPL [.word w] expCounterWordLFPL (.word []) steps ∧
      EvalHeapLFPL (initWordHeap w) [.word (initWordPtr 0 w)] expCounterWordLFPL H' vh steps ∧
      H'.length = w.length ∧
      HeapValRel H' vh (.word []) O' ∧
      Executes cekStep (.eval expCounterWordLFPL [.word w] []) t (.done (.word [])) ∧
      cekStep (.done (.word [])) = none ∧
      2 ^ w.length ≤ betas ∧
      2 ^ w.length ≤ steps ∧
      2 ^ w.length ≤ t) ∧
    (∀ c d : Nat, ∃ w : Word, ∀ steps : Nat,
      EvalLFPL [.word w] expCounterWordLFPL (.word []) steps →
      c * (w.length + 1) ^ d < steps) := by
  have hmain : ∀ w : Word, ∃ steps betas t H' vh O',
      EvalLFPLBetas [.word w] expCounterWordLFPL (.word []) steps betas ∧
      EvalLFPL [.word w] expCounterWordLFPL (.word []) steps ∧
      EvalHeapLFPL (initWordHeap w) [.word (initWordPtr 0 w)] expCounterWordLFPL H' vh steps ∧
      H'.length = w.length ∧
      HeapValRel H' vh (.word []) O' ∧
      Executes cekStep (.eval expCounterWordLFPL [.word w] []) t (.done (.word [])) ∧
      cekStep (.done (.word [])) = none ∧
      2 ^ w.length ≤ betas ∧
      2 ^ w.length ≤ steps ∧
      2 ^ w.length ≤ t := by
    intro w
    obtain ⟨sc, bc, hevb, _, _, hbc_ge, hsc_ge⟩ := higherOrder_lfpl_exponential_lower_bound w
    have hwb : EvalLFPLBetas [.word w] expCounterWordLFPL (.word []) (1 + sc + 1) (bc + 0) :=
      .ifTrue hevb .nil
    have hw : EvalLFPL [.word w] expCounterWordLFPL (.word []) (1 + sc + 1) :=
      evalLFPLBetas_to_evalLFPL hwb
    obtain ⟨H', vh, O', hevh, hHlen, hrel, _, _, _⟩ :=
      lfpl_closed_word_zero_allocation hasLFPLType_expCounterWordLFPL hw
    obtain ⟨t, ht_lo, _, hcek, hdone⟩ := cekRun_of_evalLFPL hw
    exact ⟨1 + sc + 1, bc + 0, t, H', vh, O', hwb, hw, hevh, hHlen, hrel, hcek, hdone,
      by omega, by omega, by omega⟩
  refine ⟨hasLFPLType_expCounterWordLFPL, hmain, fun c d => ?_⟩
  obtain ⟨n, hn⟩ := poly_lt_exp2 c d
  refine ⟨List.replicate n true, fun steps hsteps => ?_⟩
  obtain ⟨s₀, _, _, _, _, _, _, hs₀, _, _, _, _, _, _, hge, _⟩ := hmain (List.replicate n true)
  have hseq : steps = s₀ := evalLFPL_steps_unique hsteps hs₀
  rw [hseq, List.length_replicate] at *
  exact Nat.lt_of_lt_of_le hn hge

/-- **Theorem 3c — Higher-Order `LFPL` Linear-Space / `DTIME(2^{O(n)})` Upper Bound
(`higherOrder_lfpl_bounded_by_linear_space_exp_time`):**
Unites Hofmann's four upper-bound pillars for higher-order `LFPL`:
1. Every closed higher-order `LFPL` program `e : Word ⊢ Word` runs in `≤ c * 2 ^ (k * (|w| + 1))`
   big-step and CEK steps with zero fresh heap allocations (`H'.length = w.length`, `|out| ≤ |w|`),
2. Every function computed by a closed higher-order `LFPL` program belongs to physical
   exponential time `BMExpTimeFn` (`DTIME(2^{O(|w|)})`) on a concrete 3-symbol `BinaryMachine`,
3. Every first-order `LFPL` type `T` at cell budget `n` admits at most `2 ^ (foBits T * (n + 1) + 1)`
   distinct values (`card_firstOrder_values_le_exp`), and
4. Every halting `S`-space-bounded physical `BinaryMachine` terminates in `< 2 ^ (3 * S + |p| + 6)`
   transitions (`linear_space_bm_terminates_in_exp_time`). -/
theorem higherOrder_lfpl_bounded_by_linear_space_exp_time :
    (∀ {e : LFPLTerm}, HasLFPLType .higherOrder [.affine .word] e .word →
      ∃ c k, ∀ w : Word, ∃ out steps t H' vh O',
        EvalLFPL [.word w] e (.word out) steps ∧
        EvalHeapLFPL (initWordHeap w) [.word (initWordPtr 0 w)] e H' vh steps ∧
        H'.length = w.length ∧
        HeapValRel H' vh (.word out) O' ∧
        out.length ≤ w.length ∧
        Executes cekStep (.eval e [.word w] []) t (.done (.word out)) ∧
        cekStep (.done (.word out)) = none ∧
        steps ≤ c * 2 ^ (k * (w.length + 1)) ∧
        t ≤ 5 * (c * 2 ^ (k * (w.length + 1))) + 1) ∧
    (∀ {e : LFPLTerm} {F : Word → Word},
      HasLFPLType .higherOrder [.affine .word] e .word →
      (∀ w : Word, ∃ s, EvalLFPL [.word w] e (.word (F w)) s) →
      BMExpTimeFn F) ∧
    (∀ {mode : LFPLMode} {T : LFPLTy}, IsFirstOrder T = true → ∀ n : Nat,
      ∃ code : {v : LFPLVal // ValTyped mode v T ∧ valCells v ≤ n} →
          Fin (2 ^ (foBits T * (n + 1) + 1)),
        Function.Injective code) ∧
    (∀ (p : BinaryMachine.Program) (S : Nat) {start final : BinaryMachine.Config} {t : Nat},
      AllStates (BinaryMachine.step p)
        (fun cfg => cfg.1 ≤ p.length ∧ cfg.2.1.length + cfg.2.2.2.length ≤ S) start t final →
      BinaryMachine.step p final = none →
      t < 2 ^ (3 * S + p.length + 6)) := by
  refine ⟨?_, fun ht hev => higherOrder_to_bmExpTimeFn ht hev,
    fun hfo n => card_firstOrder_values_le_exp hfo n,
    fun p S _ _ _ hall hhalt => linear_space_bm_terminates_in_exp_time p S hall hhalt⟩
  intro e ht
  obtain ⟨c, k, hbd⟩ := higherOrder_lfpl_exp_step_bound ht
  refine ⟨c, k, fun w => ?_⟩
  obtain ⟨out, steps, _, _, hev, hs, _, hout⟩ := hbd w
  obtain ⟨H', vh, O', hevh, hHlen, hrel, _, _, _⟩ := lfpl_closed_word_zero_allocation ht hev
  obtain ⟨t, _, ht_hi, hcek, hdone⟩ := cekRun_of_evalLFPL hev
  exact ⟨out, steps, t, H', vh, O', hev, hevh, hHlen, hrel, hout, hcek, hdone, hs, by omega⟩

/-- **Hofmann `LFPL` Grand Synthesis (`hofmann_lfpl_grand_synthesis`):**
Unifies all three principal theorems of Martin Hofmann's affine diamond calculus (*LICS 1999* /
*Information & Computation* 2003, *POPL 2000*, *ICC 2001*) over concrete in-place heaps and
physical 3-symbol `BinaryMachine` transducers:
1. **Theorem 1 (Zero-Allocation Heap Invariant & `♢`-Contraction Rejection):**
   Every well-typed `LFPL` evaluation executes in place on `initWordHeap w` with `0` fresh cell
   allocations (`H'.length = w.length`, `|out| ≤ |w|`), and contracting a recycled `♢`
   (`twiceBad`) is statically untypable (`twiceBad_not_typable`).
2. **Theorem 2 (Exact First-Order `LFPL₁` Characterizations of `FP`, Non-Size-Increasing `FP`,
   Bellantoni–Cook `BC`, and Leivant `RamifiedRec`):**
   - Pure closed `LFPL₁` programs compute non-size-increasing `BMPolyTimeFn` functions,
   - `BMPolyTimeFn F ↔ LFPL1WithPolyDiamonds F ↔ InBCFunc F ↔ InRamifiedRec F`,
   - `LFPL1ScratchPreserving F ↔ BMPolyTimeFn F ∧ NonSizeIncreasing F`.
3. **Theorem 3 (Higher-Order `LFPL` `2^n` Stepping-Up Separation vs. `2^{O(n)}` Linear-Space
   Upper Bound):**
   - `expCounterWordLFPL` runs in place with `0` fresh allocations while executing `≥ 2 ^ |w|`
     beta-reductions and CEK transitions, strictly escaping every polynomial bound of `LFPL₁`,
   - Every higher-order `LFPL` word program executes in `DTIME(2^{O(|w|)})` (`BMExpTimeFn`) with
     zero fresh heap allocations. -/
theorem hofmann_lfpl_grand_synthesis :
    ((∀ {mode : LFPLMode} {e : LFPLTerm} {w out : Word} {steps : Nat},
        HasLFPLType mode [.affine .word] e .word →
        EvalLFPL [.word w] e (.word out) steps →
        ∃ H' vh O',
          EvalHeapLFPL (initWordHeap w) [.word (initWordPtr 0 w)] e H' vh steps ∧
          H'.length = w.length ∧
          HeapValRel H' vh (.word out) O' ∧
          out.length ≤ w.length) ∧
      (∀ mode : LFPLMode, ¬ HasLFPLType mode [.affine .word] twiceBad .word)) ∧
    ((∀ F : Word → Word,
        (BMPolyTimeFn F ↔ LFPL1WithPolyDiamonds F) ∧
        (LFPL1ScratchPreserving F ↔ BMPolyTimeFn F ∧ NonSizeIncreasing F) ∧
        (LFPL1WithPolyDiamonds F ↔ InBCFunc F) ∧
        (LFPL1WithPolyDiamonds F ↔ InRamifiedRec F)) ∧
      (∀ {e : LFPLTerm} {F : Word → Word},
        HasLFPLType .firstOrder [.affine .word] e .word →
        (∀ x : Word, ∃ s, EvalLFPL [.word x] e (.word (F x)) s) →
        BMPolyTimeFn F ∧ NonSizeIncreasing F)) ∧
    ((HasLFPLType .higherOrder [.affine .word] expCounterWordLFPL .word ∧
        (∀ w : Word, ∃ steps betas t H' vh O',
          EvalLFPLBetas [.word w] expCounterWordLFPL (.word []) steps betas ∧
          EvalLFPL [.word w] expCounterWordLFPL (.word []) steps ∧
          EvalHeapLFPL (initWordHeap w) [.word (initWordPtr 0 w)] expCounterWordLFPL H' vh steps ∧
          H'.length = w.length ∧
          HeapValRel H' vh (.word []) O' ∧
          Executes cekStep (.eval expCounterWordLFPL [.word w] []) t (.done (.word [])) ∧
          cekStep (.done (.word [])) = none ∧
          2 ^ w.length ≤ betas ∧
          2 ^ w.length ≤ steps ∧
          2 ^ w.length ≤ t) ∧
        (∀ c d : Nat, ∃ w : Word, ∀ steps : Nat,
          EvalLFPL [.word w] expCounterWordLFPL (.word []) steps →
          c * (w.length + 1) ^ d < steps)) ∧
      (∀ {e : LFPLTerm} {F : Word → Word},
        HasLFPLType .higherOrder [.affine .word] e .word →
        (∀ w : Word, ∃ s, EvalLFPL [.word w] e (.word (F w)) s) →
        BMExpTimeFn F)) := by
  refine ⟨⟨?_, twiceBad_not_typable⟩, ⟨fun F => ?_, fun ht hev =>
    lfpl1_pure_sound_nonSizeIncreasing_bmFP ht hev⟩,
    ⟨higherOrder_lfpl_computes_exp_steps, fun ht hev => higherOrder_to_bmExpTimeFn ht hev⟩⟩
  · intro mode e w out steps ht hev
    obtain ⟨H', vh, O', hevh, hHlen, hrel, _, _, hout⟩ := lfpl_closed_word_zero_allocation ht hev
    exact ⟨H', vh, O', hevh, hHlen, hrel, hout⟩
  · exact ⟨bmPolyTimeFn_iff_lfpl1_with_poly_diamonds F,
      lfpl1_computable_iff_nonSizeIncreasing_bmFP F,
      lfpl1_with_poly_diamonds_iff_inBCFunc F,
      lfpl1_with_poly_diamonds_iff_inRamifiedRec F⟩

end HigherOrderSeparationAndSynthesis

end PNP.HofmannLFPLCharacterization
