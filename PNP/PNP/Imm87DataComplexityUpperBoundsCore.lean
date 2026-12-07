/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.Imm87FixedPointAndTCLogicCore

/-!
# Immerman (1987) Multi-Tape `DTM`/`NTM` Combinators & Canonical Tuple Library

This module builds the concrete multi-tape Turing-machine programming infrastructure supporting the
four data-complexity upper bounds of Neil Immerman (1987), *"Languages That Capture Complexity
Classes"*, *SIAM Journal on Computing* **16**(4):760–778 (`doi:10.1137/0216051`):

1. **Multi-Tape `DTM`/`NTM` Combinators (Section 1):**
   - Modular control-flow combinators (`dtmIte`, `dtmSeq`, `dtmNeg`, `dtmWhile`, `dtmLiftTape`)
     and two-sided nondeterministic combinators (`ntmAbort`, `ntmChoose`, `ntmIte`, `ntmSeq`,
     `ntmNeg`, `ntmWhile`, `ntmLiftTape`, `ntmComputes`) with exact step, space, and frame theorems.
2. **Scan-and-Rewind Binary Tape Gadgets & Canonical Tuple Operators (Section 2):**
   - Generic 1-tape (`dtmScan1`) and 2-tape (`dtmScan2`) left-to-right scan-and-rewind engines
     instantiating zeroing, copying, equality, `<`-comparison, modular increment, appending,
     erasing, variable-width length computation (`dtmComputeLen`), and input-bit lookup
     (`dtmReadInputBit`).
   - Canonical tape and tuple state abstractions (`blankTape`, `bitsTape`, `valTape`, `setTuple`,
     `eraseTuple`) with verified `k`-tuple machines (`dtmTupleZero`, `dtmTupleCopy`, `dtmTupleEq`,
     `dtmTupleErase`, `dtmTupleInc`, `dtmTupleFind`, `dtmTupleExists`) and empty-word guards
     (`dtmGuardEmpty`, `ntmGuardEmpty`).
-/

namespace PNP.Imm87DataComplexityUpperBoundsCore

open PNP.Imm87FixedPointAndTCLogicCore

/-- Single-bit width `bitWidth n := Nat.log2 (n + 1) + 1`, always `≥ 1` and `n < 2 ^ bitWidth n`. -/
def bitWidth (n : Nat) : Nat := Nat.log2 (n + 1) + 1

/-- Every `x ≤ n` fits strictly below `2 ^ bitWidth n`. -/
theorem lt_two_pow_bitWidth {n x : Nat} (hx : x ≤ n) : x < 2 ^ bitWidth n := by
  unfold bitWidth
  have h1 : n + 1 < 2 ^ (Nat.log2 (n + 1) + 1) := Nat.lt_log2_self
  omega

/-! ## Section 1: Multi-Tape `DTM` & `NTM` Combinators -/

/-- State-free tape snapshot (input head, work heads, and work-tape contents) for `t` work tapes. -/
@[ext] structure TMState (t : Nat) where
  -- Read-only input head position.
  inHead : Nat
  -- Current work-head positions.
  workHead : Fin t → Nat
  -- Current work-tape contents.
  workTape : Fin t → Nat → TapeSym

/-- Attaches a control state `q : Q` to a `TMState t`. -/
def TMState.withState {Q : Type} {t : Nat} (s : TMState t) (q : Q) : TMConfig Q t where
  state := q; inHead := s.inHead; workHead := s.workHead; workTape := s.workTape

/-- Forgets the control state of a `TMConfig Q t`. -/
def cfgToState {Q : Type} {t : Nat} (c : TMConfig Q t) : TMState t where
  inHead := c.inHead; workHead := c.workHead; workTape := c.workTape

/-- Maps the control state of a `TMConfig Q₁ t` via `f : Q₁ → Q₂`, preserving all tapes/heads. -/
def mapCfgState {Q₁ Q₂ : Type} {t : Nat} (f : Q₁ → Q₂) (c : TMConfig Q₁ t) :
    TMConfig Q₂ t where
  state := f c.state; inHead := c.inHead; workHead := c.workHead; workTape := c.workTape

/-- `mapCfgState f (s.withState q) = s.withState (f q)` by `rfl`. -/
@[simp] theorem mapCfgState_withState {Q₁ Q₂ : Type} {t : Nat} (f : Q₁ → Q₂) (s : TMState t)
    (q : Q₁) : mapCfgState f (s.withState q) = s.withState (f q) := rfl

/-- `mapCfgState f (applyStep w c q' d act) = applyStep w (mapCfgState f c) (f q') d act`. -/
@[simp] theorem mapCfgState_applyStep {Q₁ Q₂ : Type} {t : Nat} (f : Q₁ → Q₂) (w : List Bool)
    (c : TMConfig Q₁ t) (q' : Q₁) (d : Dir) (act : Fin t → TapeSym × Dir) :
    mapCfgState f (applyStep w c q' d act) = applyStep w (mapCfgState f c) (f q') d act := rfl

/-- Initial tape snapshot for `t` work tapes: all heads at `0`, cell `0 = bos`, others `blank`. -/
def initTMState (t : Nat) : TMState t where
  inHead := 0; workHead := fun _ => 0; workTape := fun _ p => if p = 0 then .bos else .blank

/-- `(initTMState t).withState q = initConfig q t`. -/
@[simp] theorem initTMState_withState {Q : Type} (q : Q) (t : Nat) :
    (initTMState t).withState q = initConfig q t := rfl

/-- State-free transition step on a `TMState t`. -/
def applyStepState {t : Nat} (w : List Bool) (s : TMState t) (inDir : Dir)
    (workAct : Fin t → TapeSym × Dir) : TMState t where
  inHead := moveInHead w.length s.inHead inDir
  workHead j := moveWorkHead (s.workHead j) (workAct j).2
  workTape j := writeCell (s.workTape j) (s.workHead j) (workAct j).1

/-- Keeps every work tape unchanged in a single in-place transition. -/
def keepTapes {t : Nat} (syms : Fin t → TapeSym) : Fin t → TapeSym × Dir :=
  fun j => (syms j, .stay)

/-- Applying an in-place transition leaves `TMState` unchanged. -/
theorem applyStepState_keep {t : Nat} (w : List Bool) (s : TMState t) :
    applyStepState w s .stay (keepTapes (fun j => s.workTape j (s.workHead j))) = s := by
  ext
  · rfl
  · next j => rfl
  · next j p =>
    simp only [applyStepState, keepTapes, writeCell]
    by_cases hp : p = s.workHead j
    · subst hp; simp
    · simp [hp]

/-- Applying an in-place transition to any `TMConfig` updates only its control state. -/
theorem applyStep_keep_cfg {Q : Type} {t : Nat} (w : List Bool) (c : TMConfig Q t) (q' : Q) :
    applyStep w c q' .stay (keepTapes (fun j => c.workTape j (c.workHead j))) =
      (cfgToState c).withState q' :=
  congrArg (fun s => s.withState q') (applyStepState_keep w (cfgToState c))

/-- Deterministic run relation hiding final control state. -/
def dtmRuns {Q : Type} {t : Nat} (M : DTM Q t) (w : List Bool) (S k : Nat)
    (s₁ s₂ : TMState t) (out : Bool) : Prop :=
  ∃ q_end, M.Exec w S k (s₁.withState M.start) (s₂.withState q_end) out

/-- Nondeterministic run relation hiding final control state. -/
def ntmRuns {Q : Type} {t : Nat} (M : NTM Q t) (w : List Bool) (S k : Nat)
    (s₁ s₂ : TMState t) (out : Bool) : Prop :=
  ∃ q_end, M.Exec w S k (s₁.withState M.start) (s₂.withState q_end) out

/-- Two-sided (total-witnessing) nondeterministic computation in space `S`. -/
def ntmComputes {Q : Type} {t : Nat} (M : NTM Q t) (w : List Bool) (S : Nat)
    (s₁ s₂ : TMState t) (out : Bool) : Prop :=
  (∃ k, ntmRuns M w S k s₁ s₂ out) ∧ (∀ k s' b', ntmRuns M w S k s₁ s' b' → s' = s₂ ∧ b' = out)

/-- Space monotonicity for `dtmRuns`. -/
theorem dtmRuns_mono {Q : Type} {t : Nat} {M : DTM Q t} {w : List Bool}
    {S₁ S₂ k : Nat} {s₁ s₂ : TMState t} {b : Bool} (hS : S₁ ≤ S₂) (h : dtmRuns M w S₁ k s₁ s₂ b) :
    dtmRuns M w S₂ k s₁ s₂ b :=
  let ⟨qe, he⟩ := h; ⟨qe, DTM.exec_mono_space hS he⟩

/-- Every deterministic `dtmRuns` witnesses two-sided `ntmComputes` for `M.toNTM`. -/
theorem dtmRuns_toNTM_computes {Q : Type} {t : Nat} {M : DTM Q t} {w : List Bool} {S k : Nat}
    {s₁ s₂ : TMState t} {b : Bool} (h : dtmRuns M w S k s₁ s₂ b) :
    ntmComputes M.toNTM w S s₁ s₂ b := by
  obtain ⟨qe, he⟩ := h
  refine ⟨⟨k, qe, (M.toNTM_exec_iff w S k _ _ b).mpr he⟩, ?_⟩
  rintro k' s' b' ⟨qe', he'⟩
  have ⟨_, hc, hb⟩ := DTM.exec_deterministic ((M.toNTM_exec_iff w S k' _ _ b').mp he') he
  exact ⟨by cases s'; cases s₂; cases hc; rfl, hb⟩

/-- Constant Boolean `DTM` returning `b` in `0` steps without moving heads. -/
def dtmConst (t : Nat) (b : Bool) : DTM Unit t where
  start := (); delta _ _ _ := .halt b

/-- `dtmConst t b` runs in `0` steps preserving `s`. -/
theorem dtmRuns_const {t : Nat} (b : Bool) (w : List Bool) (S : Nat) (s : TMState t)
    (hS : ∀ j, s.workHead j ≤ S) : dtmRuns (dtmConst t b) w S 0 s s b :=
  ⟨(), .halt hS rfl⟩

/-- Conditional branch `if C then T else E` of deterministic machines. -/
def dtmIte {QC QT QE : Type} {t : Nat} (C : DTM QC t) (T : DTM QT t) (E : DTM QE t) :
    DTM (QC ⊕ (QT ⊕ QE)) t where
  start := .inl C.start
  delta q a syms := match q with
    | .inl qc => match C.delta qc a syms with
      | .cont qc' d act => .cont (.inl qc') d act
      | .halt true => .cont (.inr (.inl T.start)) .stay (keepTapes syms)
      | .halt false => .cont (.inr (.inr E.start)) .stay (keepTapes syms)
    | .inr (.inl qt) => match T.delta qt a syms with
      | .cont qt' d act => .cont (.inr (.inl qt')) d act
      | .halt b => .halt b
    | .inr (.inr qe) => match E.delta qe a syms with
      | .cont qe' d act => .cont (.inr (.inr qe')) d act
      | .halt b => .halt b

private theorem dtmExec_map {Q₁ Q₂ : Type} {t : Nat} (f : Q₁ → Q₂) {M₁ : DTM Q₁ t} {M₂ : DTM Q₂ t}
    (hstep : ∀ q a syms, match M₁.delta q a syms with
      | .halt b => M₂.delta (f q) a syms = .halt b
      | .cont q' d act => M₂.delta (f q) a syms = .cont (f q') d act)
    {w : List Bool} {S k : Nat} {c₁ c₂ : TMConfig Q₁ t} {b : Bool} (h : M₁.Exec w S k c₁ c₂ b) :
    M₂.Exec w S k (mapCfgState f c₁) (mapCfgState f c₂) b := by
  induction h with
  | @halt c b hs hδ =>
    have hm := hstep c.state (readInput w c.inHead) (fun j => c.workTape j (c.workHead j))
    rw [hδ] at hm; exact .halt hs hm
  | @step _ c _ q' d act _ hs hδ _ ih =>
    have hm := hstep c.state (readInput w c.inHead) (fun j => c.workTape j (c.workHead j))
    rw [hδ] at hm; exact .step hs hm ih

private theorem dtmExec_ite_cond {QC QT QE : Type} {t : Nat} (C : DTM QC t) (T : DTM QT t)
    (E : DTM QE t) {w : List Bool} {S kC kB : Nat} {c₁ c₂ : TMConfig QC t}
    {c₃ : TMConfig (QC ⊕ (QT ⊕ QE)) t} {b r : Bool} (hC : C.Exec w S kC c₁ c₂ b)
    (hB : (dtmIte C T E).Exec w S kB
      ((cfgToState c₂).withState (if b then .inr (.inl T.start) else .inr (.inr E.start))) c₃ r) :
    (dtmIte C T E).Exec w S (kC + 1 + kB) (mapCfgState .inl c₁) c₃ r := by
  induction hC with
  | @halt c b' hs hδ =>
    rw [Nat.zero_add, Nat.add_comm 1 kB]
    cases b' with
    | true =>
      refine .step hs (by simp only [dtmIte, mapCfgState, hδ]; rfl) ?_
      have hkeep := applyStep_keep_cfg w (mapCfgState (Q₂ := QC ⊕ (QT ⊕ QE)) .inl c) (.inr (.inl T.start))
      exact hkeep.symm ▸ hB
    | false =>
      refine .step hs (by simp only [dtmIte, mapCfgState, hδ]; rfl) ?_
      have hkeep := applyStep_keep_cfg w (mapCfgState (Q₂ := QC ⊕ (QT ⊕ QE)) .inl c) (.inr (.inr E.start))
      exact hkeep.symm ▸ hB
  | @step k' c _ q' d act _ hs hδ _ ih =>
    rw [show k' + 1 + 1 + kB = (k' + 1 + kB) + 1 by omega]
    exact .step hs (by simp only [dtmIte, mapCfgState, hδ]; rfl) (ih hB)

/-- Semantics of `dtmIte`: runs `C`, then branches to `T` or `E`. -/
theorem dtmRuns_ite {QC QT QE : Type} {t : Nat} {C : DTM QC t} {T : DTM QT t} {E : DTM QE t}
    {w : List Bool} {S kC kB : Nat} {s₁ s₂ s₃ : TMState t} {b r : Bool}
    (hC : dtmRuns C w S kC s₁ s₂ b)
    (hB : if b then dtmRuns T w S kB s₂ s₃ r else dtmRuns E w S kB s₂ s₃ r) :
    dtmRuns (dtmIte C T E) w S (kC + 1 + kB) s₁ s₃ r := by
  obtain ⟨_, hCe⟩ := hC
  cases b with
  | true =>
    obtain ⟨qte, hTe⟩ := hB
    refine ⟨.inr (.inl qte), dtmExec_ite_cond C T E hCe ?_⟩
    exact dtmExec_map (fun q => Sum.inr (Sum.inl q)) (fun q a syms => by
      simp only [dtmIte]; cases T.delta q a syms <;> rfl) hTe
  | false =>
    obtain ⟨qee, hEe⟩ := hB
    refine ⟨.inr (.inr qee), dtmExec_ite_cond C T E hCe ?_⟩
    exact dtmExec_map (fun q => Sum.inr (Sum.inr q)) (fun q a syms => by
      simp only [dtmIte]; cases E.delta q a syms <;> rfl) hEe

/-- Sequential composition `M₁; M₂` derived from `dtmIte`. -/
def dtmSeq {Q₁ Q₂ : Type} {t : Nat} (M₁ : DTM Q₁ t) (M₂ : DTM Q₂ t) : DTM (Q₁ ⊕ (Q₂ ⊕ Q₂)) t :=
  dtmIte M₁ M₂ M₂

/-- Semantics of `dtmSeq`. -/
theorem dtmRuns_seq {Q₁ Q₂ : Type} {t : Nat} {M₁ : DTM Q₁ t} {M₂ : DTM Q₂ t}
    {w : List Bool} {S k₁ k₂ : Nat} {s₁ s₂ s₃ : TMState t} {b₁ b₂ : Bool}
    (h1 : dtmRuns M₁ w S k₁ s₁ s₂ b₁) (h2 : dtmRuns M₂ w S k₂ s₂ s₃ b₂) :
    dtmRuns (dtmSeq M₁ M₂) w S (k₁ + 1 + k₂) s₁ s₃ b₂ :=
  dtmRuns_ite h1 (by cases b₁ <;> exact h2)

/-- Negation of a `DTM` derived from `dtmIte`. -/
def dtmNeg {Q : Type} {t : Nat} (M : DTM Q t) : DTM (Q ⊕ (Unit ⊕ Unit)) t :=
  dtmIte M (dtmConst t false) (dtmConst t true)

/-- Semantics of `dtmNeg`. -/
theorem dtmRuns_neg {Q : Type} {t : Nat} {M : DTM Q t} {w : List Bool} {S k : Nat}
    {s₁ s₂ : TMState t} {b : Bool} (hS : ∀ j, s₂.workHead j ≤ S)
    (h : dtmRuns M w S k s₁ s₂ b) : dtmRuns (dtmNeg M) w S (k + 1) s₁ s₂ (!b) := by
  cases b with
  | true => exact dtmRuns_ite h (dtmRuns_const false w S s₂ hS)
  | false => exact dtmRuns_ite h (dtmRuns_const true w S s₂ hS)

/-- While loop `while C do B` of deterministic machines. -/
def dtmWhile {QC QB : Type} {t : Nat} (C : DTM QC t) (B : DTM QB t) : DTM (QC ⊕ QB) t where
  start := .inl C.start
  delta q a syms := match q with
    | .inl qc => match C.delta qc a syms with
      | .cont qc' d act => .cont (.inl qc') d act
      | .halt true => .cont (.inr B.start) .stay (keepTapes syms)
      | .halt false => .halt false
    | .inr qb => match B.delta qb a syms with
      | .cont qb' d act => .cont (.inr qb') d act
      | .halt _ => .cont (.inl C.start) .stay (keepTapes syms)

private theorem dtmExec_while_stop {QC QB : Type} {t : Nat} (C : DTM QC t) (B : DTM QB t)
    {w : List Bool} {S k : Nat} {c₁ c₂ : TMConfig QC t} {b : Bool} (h : C.Exec w S k c₁ c₂ b)
    (hb : b = false) :
    (dtmWhile C B).Exec w S k (mapCfgState .inl c₁) (mapCfgState .inl c₂) false := by
  induction h with
  | halt hs hδ => subst hb; exact .halt hs (by simp only [dtmWhile, mapCfgState, hδ])
  | step hs hδ _ ih => exact .step hs (by simp only [dtmWhile, mapCfgState, hδ]; rfl) (ih hb)

private theorem dtmExec_while_body {QC QB : Type} {t : Nat} (C : DTM QC t) (B : DTM QB t)
    {w : List Bool} {S kB kR : Nat} {c₁ c₂ : TMConfig QB t} {c₃ : TMConfig (QC ⊕ QB) t}
    {bB out : Bool} (hB : B.Exec w S kB c₁ c₂ bB)
    (hR : (dtmWhile C B).Exec w S kR ((cfgToState c₂).withState (.inl C.start)) c₃ out) :
    (dtmWhile C B).Exec w S (kB + 1 + kR) (mapCfgState .inr c₁) c₃ out := by
  induction hB with
  | @halt c _ hs hδ =>
    rw [Nat.zero_add, Nat.add_comm 1 kR]
    refine .step hs (by simp only [dtmWhile, mapCfgState, hδ]; rfl) ?_
    have hkeep := applyStep_keep_cfg w (mapCfgState (Q₂ := QC ⊕ QB) .inr c) (.inl C.start)
    exact hkeep.symm ▸ hR
  | @step k' _ _ _ _ _ _ hs hδ _ ih =>
    rw [show k' + 1 + 1 + kR = (k' + 1 + kR) + 1 by omega]
    exact .step hs (by simp only [dtmWhile, mapCfgState, hδ]; rfl) (ih hR)

private theorem dtmExec_while_cond {QC QB : Type} {t : Nat} (C : DTM QC t) (B : DTM QB t)
    {w : List Bool} {S kC kR : Nat} {c₁ c₂ : TMConfig QC t} {c₃ : TMConfig (QC ⊕ QB) t}
    {bC out : Bool} (hC : C.Exec w S kC c₁ c₂ bC) (hbC : bC = true)
    (hR : (dtmWhile C B).Exec w S kR ((cfgToState c₂).withState (.inr B.start)) c₃ out) :
    (dtmWhile C B).Exec w S (kC + 1 + kR) (mapCfgState .inl c₁) c₃ out := by
  induction hC with
  | @halt c _ hs hδ =>
    subst hbC; rw [Nat.zero_add, Nat.add_comm 1 kR]
    refine .step hs (by simp only [dtmWhile, mapCfgState, hδ]; rfl) ?_
    have hkeep := applyStep_keep_cfg w (mapCfgState (Q₂ := QC ⊕ QB) .inl c) (.inr B.start)
    exact hkeep.symm ▸ hR
  | @step k' _ _ _ _ _ _ hs hδ _ ih =>
    rw [show k' + 1 + 1 + kR = (k' + 1 + kR) + 1 by omega]
    exact .step hs (by simp only [dtmWhile, mapCfgState, hδ]; rfl) (ih hbC hR)

/-- Exit step of `dtmWhile`. -/
theorem dtmRuns_while_stop {QC QB : Type} {t : Nat} {C : DTM QC t} {B : DTM QB t}
    {w : List Bool} {S kC : Nat} {s₁ s₂ : TMState t}
    (hC : dtmRuns C w S kC s₁ s₂ false) : dtmRuns (dtmWhile C B) w S kC s₁ s₂ false :=
  let ⟨qce, hCe⟩ := hC; ⟨.inl qce, dtmExec_while_stop C B hCe rfl⟩

/-- Iteration step of `dtmWhile`. -/
theorem dtmRuns_while_step {QC QB : Type} {t : Nat} {C : DTM QC t} {B : DTM QB t}
    {w : List Bool} {S kC kB kR : Nat} {s₁ s₂ s₃ s₄ : TMState t} {bB out : Bool}
    (hC : dtmRuns C w S kC s₁ s₂ true) (hB : dtmRuns B w S kB s₂ s₃ bB)
    (hRest : dtmRuns (dtmWhile C B) w S kR s₃ s₄ out) :
    dtmRuns (dtmWhile C B) w S (kC + 1 + kB + 1 + kR) s₁ s₄ out := by
  obtain ⟨_, hCe⟩ := hC; obtain ⟨_, hBe⟩ := hB; obtain ⟨qfe, hFe⟩ := hRest
  have heq : kC + 1 + (kB + 1 + kR) = kC + 1 + kB + 1 + kR := by omega
  exact ⟨qfe, heq ▸ dtmExec_while_cond C B hCe rfl (dtmExec_while_body C B hBe hFe)⟩

/-- Embeds a `t₁`-tape `DTM` onto distinct tape indices `f : Fin t₁ → Fin t₂` of a `t₂`-tape
machine, leaving all other tapes untouched. -/
def dtmLiftTape {Q : Type} {t₁ t₂ : Nat} (f : Fin t₁ → Fin t₂) (M : DTM Q t₁) : DTM Q t₂ where
  start := M.start
  delta q a syms := match M.delta q a (fun i => syms (f i)) with
    | .halt b => .halt b
    | .cont q' d act => .cont q' d fun j =>
        match (List.finRange t₁).find? (fun i => decide (f i = j)) with
        | some i => act i
        | none => (syms j, .stay)

/-- Restricts a `t₂`-tape state to the `t₁` tapes selected by `f`. -/
def TMState.restrict {t₁ t₂ : Nat} (f : Fin t₁ → Fin t₂) (s : TMState t₂) : TMState t₁ where
  inHead := s.inHead; workHead i := s.workHead (f i); workTape i := s.workTape (f i)

/-- Updates the tapes of `s` at positions `f i` with the tapes of `s'`, keeping others intact. -/
def TMState.update {t₁ t₂ : Nat} (f : Fin t₁ → Fin t₂) (s : TMState t₂) (s' : TMState t₁) :
    TMState t₂ where
  inHead := s'.inHead
  workHead j := match (List.finRange t₁).find? (fun i => decide (f i = j)) with
    | some i => s'.workHead i | none => s.workHead j
  workTape j := match (List.finRange t₁).find? (fun i => decide (f i = j)) with
    | some i => s'.workTape i | none => s.workTape j

private theorem find?_finRange_some_eq {t₁ t₂ : Nat} {f : Fin t₁ → Fin t₂} {j : Fin t₂} {i : Fin t₁}
    (h : (List.finRange t₁).find? (fun a => decide (f a = j)) = some i) : f i = j :=
  of_decide_eq_true (List.find?_some (p := fun a => decide (f a = j)) h)

private theorem find?_finRange_eq {t₁ t₂ : Nat} {f : Fin t₁ → Fin t₂}
    (hf : ∀ i₁ i₂, f i₁ = f i₂ → i₁ = i₂) (i : Fin t₁) :
    (List.finRange t₁).find? (fun a => decide (f a = f i)) = some i := by
  cases h : (List.finRange t₁).find? (fun a => decide (f a = f i)) with
  | none => exact absurd (decide_eq_true rfl) (List.find?_eq_none.mp h i (List.mem_finRange i))
  | some a => rw [hf a i (find?_finRange_some_eq h)]

/-- `TMState.update` preserves any tape `j` not in the range of `f`. -/
theorem TMState.update_other {t₁ t₂ : Nat} {f : Fin t₁ → Fin t₂} (s : TMState t₂) (s' : TMState t₁)
    {j : Fin t₂} (hj : ∀ i, f i ≠ j) :
    (s.update f s').workHead j = s.workHead j ∧ (s.update f s').workTape j = s.workTape j := by
  have hnone : (List.finRange t₁).find? (fun a => decide (f a = j)) = none :=
    List.find?_eq_none.mpr fun a _ => by simp [hj a]
  simp [TMState.update, hnone]

/-- `TMState.update` sets tape `f i` to `s'`'s tape `i` when `f` is injective. -/
theorem TMState.update_at {t₁ t₂ : Nat} {f : Fin t₁ → Fin t₂}
    (hf : ∀ i₁ i₂, f i₁ = f i₂ → i₁ = i₂) (s : TMState t₂) (s' : TMState t₁) (i : Fin t₁) :
    (s.update f s').workHead (f i) = s'.workHead i ∧
    (s.update f s').workTape (f i) = s'.workTape i := by
  simp [TMState.update, find?_finRange_eq hf i]

private theorem TMState.update_self_of_restrict {t₁ t₂ : Nat} {f : Fin t₁ → Fin t₂}
    {s : TMState t₂} {s₁ : TMState t₁} (hres : s.restrict f = s₁) : s.update f s₁ = s := by
  subst hres; ext
  · rfl
  · next j =>
    simp only [TMState.update, TMState.restrict]
    cases hfind : (List.finRange t₁).find? (fun a => decide (f a = j)) with
    | none => rfl | some i => dsimp only; rw [find?_finRange_some_eq hfind]
  · next j p =>
    simp only [TMState.update, TMState.restrict]
    cases hfind : (List.finRange t₁).find? (fun a => decide (f a = j)) with
    | none => rfl | some i => dsimp only; rw [find?_finRange_some_eq hfind]

private theorem dtmExec_liftTape {Q : Type} {t₁ t₂ : Nat} {f : Fin t₁ → Fin t₂}
    (hf : ∀ i₁ i₂, f i₁ = f i₂ → i₁ = i₂) {M : DTM Q t₁} {w : List Bool} {S k : Nat}
    {c₁ c₂ : TMConfig Q t₁} {b : Bool} (h : M.Exec w S k c₁ c₂ b) :
    ∀ (s : TMState t₂), (∀ j, s.workHead j ≤ S) → s.restrict f = cfgToState c₁ →
      (dtmLiftTape f M).Exec w S k (s.withState c₁.state)
        ((s.update f (cfgToState c₂)).withState c₂.state) b := by
  induction h with
  | @halt c b hs hδ =>
    intro s hSs hres; rw [TMState.update_self_of_restrict hres]
    refine .halt hSs ?_
    have hread : s.inHead = c.inHead := congrArg TMState.inHead hres
    have hsyms : (fun i => s.workTape (f i) (s.workHead (f i))) =
        (fun i => c.workTape i (c.workHead i)) := by
      funext i
      have ht : s.workTape (f i) = c.workTape i := congrFun (congrArg TMState.workTape hres) i
      have hh : s.workHead (f i) = c.workHead i := congrFun (congrArg TMState.workHead hres) i
      rw [ht, hh]
    simp only [dtmLiftTape, TMState.withState, hread, hsyms, hδ]
  | @step _ c₁ c₂ q' inDir workAct b hs hδ hrest ih =>
    intro s hSs hres
    have hread : s.inHead = c₁.inHead := congrArg TMState.inHead hres
    have hsyms : (fun i => s.workTape (f i) (s.workHead (f i))) =
        (fun i => c₁.workTape i (c₁.workHead i)) := by
      funext i
      have ht : s.workTape (f i) = c₁.workTape i := congrFun (congrArg TMState.workTape hres) i
      have hh : s.workHead (f i) = c₁.workHead i := congrFun (congrArg TMState.workHead hres) i
      rw [ht, hh]
    let act₂ : Fin t₂ → TapeSym × Dir := fun j =>
      match (List.finRange t₁).find? (fun i => decide (f i = j)) with
      | some i => workAct i | none => (s.workTape j (s.workHead j), .stay)
    refine .step (q' := q') (inDir := inDir) (workAct := act₂) hSs
      (by simp only [dtmLiftTape, TMState.withState, hread, hsyms, hδ]; rfl) ?_
    let sNext := applyStepState w s inDir act₂
    have hsNext_res : sNext.restrict f = cfgToState (applyStep w c₁ q' inDir workAct) := by
      ext
      · simp [sNext, applyStepState, applyStep, TMState.restrict, cfgToState, hread]
      · next i =>
        simp only [sNext, applyStepState, applyStep, TMState.restrict, cfgToState, act₂,
          find?_finRange_eq hf i]
        have hh : s.workHead (f i) = c₁.workHead i := congrFun (congrArg TMState.workHead hres) i
        rw [hh]
      · next i p =>
        simp only [sNext, applyStepState, applyStep, TMState.restrict, cfgToState, act₂,
          find?_finRange_eq hf i]
        have ht : s.workTape (f i) = c₁.workTape i := congrFun (congrArg TMState.workTape hres) i
        have hh : s.workHead (f i) = c₁.workHead i := congrFun (congrArg TMState.workHead hres) i
        rw [ht, hh]
    have hSnext : ∀ j, sNext.workHead j ≤ S := fun j => by
      simp only [sNext, applyStepState, act₂]
      cases hfind : (List.finRange t₁).find? (fun a => decide (f a = j)) with
      | none => exact hSs j
      | some i =>
        have hfi : f i = j := find?_finRange_some_eq hfind
        have hrestS : ∀ i', (applyStep w c₁ q' inDir workAct).workHead i' ≤ S := by
          cases hrest with | halt h _ => exact h | step h _ _ => exact h
        have hiS := hrestS i; simp only [applyStep] at hiS
        have hh : s.workHead (f i) = c₁.workHead i := congrFun (congrArg TMState.workHead hres) i
        rw [← hfi, hh]; exact hiS
    have hupd_eq : sNext.update f (cfgToState c₂) = s.update f (cfgToState c₂) := by
      ext
      · rfl
      · next j =>
        simp only [TMState.update]
        cases hfind : (List.finRange t₁).find? (fun a => decide (f a = j)) with
        | some _ => rfl | none => simp [sNext, applyStepState, act₂, hfind, moveWorkHead]
      · next j p =>
        simp only [TMState.update]
        cases hfind : (List.finRange t₁).find? (fun a => decide (f a = j)) with
        | some _ => rfl
        | none =>
          simp only [sNext, applyStepState, act₂, hfind, writeCell]
          by_cases hp : p = s.workHead j
          · subst hp; simp
          · simp [hp]
    have hrec := ih sNext hSnext hsNext_res
    rw [hupd_eq] at hrec; exact hrec

/-- Frame theorem for `dtmLiftTape`. -/
theorem dtmRuns_liftTape {Q : Type} {t₁ t₂ : Nat} {f : Fin t₁ → Fin t₂}
    (hf : ∀ i₁ i₂, f i₁ = f i₂ → i₁ = i₂) {M : DTM Q t₁} {w : List Bool} {S k : Nat}
    {s₂ : TMState t₂} {s₁' : TMState t₁} {b : Bool}
    (hS : ∀ j, s₂.workHead j ≤ S) (hM : dtmRuns M w S k (s₂.restrict f) s₁' b) :
    dtmRuns (dtmLiftTape f M) w S k s₂ (s₂.update f s₁') b :=
  let ⟨qe, he⟩ := hM; ⟨qe, dtmExec_liftTape hf he s₂ hS rfl⟩

/-! ### Section 1.2: Minimal Nondeterministic TM Combinators (`ntmComputes`) -/

/-- Aborting `NTM` with no outgoing transitions (never halts). -/
def ntmAbort (t : Nat) : NTM Unit t where
  start := (); delta _ _ _ := []

/-- `ntmAbort` never halts. -/
theorem not_ntmRuns_abort {t : Nat} (w : List Bool) (S k : Nat) (s₁ s₂ : TMState t) (b : Bool) :
    ¬ ntmRuns (ntmAbort t) w S k s₁ s₂ b := by
  rintro ⟨_, h⟩
  have hgen : ∀ c₁ c₂, (ntmAbort t).Exec w S k c₁ c₂ b → False := fun _ _ hex => by
    cases hex with | halt _ hδ => cases hδ | step _ hδ _ => cases hδ
  exact hgen _ _ h

/-- Nondeterministic choice between `M₁` and `M₂`. -/
def ntmChoose {Q₁ Q₂ : Type} {t : Nat} (M₁ : NTM Q₁ t) (M₂ : NTM Q₂ t) :
    NTM (Option (Q₁ ⊕ Q₂)) t where
  start := none
  delta q a syms := match q with
    | none => [.cont (some (.inl M₁.start)) .stay (keepTapes syms),
               .cont (some (.inr M₂.start)) .stay (keepTapes syms)]
    | some (.inl q₁) => (M₁.delta q₁ a syms).map fun
      | .cont q₁' d act => .cont (some (.inl q₁')) d act | .halt b => .halt b
    | some (.inr q₂) => (M₂.delta q₂ a syms).map fun
      | .cont q₂' d act => .cont (some (.inr q₂')) d act | .halt b => .halt b

private theorem ntmExec_map {Q₁ Q₂ : Type} {t : Nat} (f : Q₁ → Q₂) {M₁ : NTM Q₁ t} {M₂ : NTM Q₂ t}
    (hstep : ∀ q a syms, M₂.delta (f q) a syms = (M₁.delta q a syms).map fun
      | .cont q' d act => .cont (f q') d act | .halt b => .halt b)
    {w : List Bool} {S k : Nat} {c₁ c₂ : TMConfig Q₁ t} {b : Bool} (h : M₁.Exec w S k c₁ c₂ b) :
    M₂.Exec w S k (mapCfgState f c₁) (mapCfgState f c₂) b := by
  induction h with
  | @halt c b hs hδ =>
    exact .halt hs (by rw [mapCfgState, hstep]; exact List.mem_map.mpr ⟨.halt b, hδ, rfl⟩)
  | @step _ c _ q' d act _ hs hδ _ ih =>
    exact .step hs (by rw [mapCfgState, hstep]; exact List.mem_map.mpr ⟨.cont q' d act, hδ, rfl⟩) ih

private theorem ntmExec_map_inv_cfg {Q₁ Q₂ : Type} {t : Nat} (f : Q₁ → Q₂) {M₁ : NTM Q₁ t}
    {M₂ : NTM Q₂ t}
    (hstep : ∀ q a syms, M₂.delta (f q) a syms = (M₁.delta q a syms).map fun
      | .cont q' d act => .cont (f q') d act | .halt b => .halt b)
    {w : List Bool} {S k : Nat} {c₁ c₂ : TMConfig Q₂ t} {b : Bool} (h : M₂.Exec w S k c₁ c₂ b) :
    ∀ q₁, c₁.state = f q₁ →
      ∃ q₁e, M₁.Exec w S k ((cfgToState c₁).withState q₁) ((cfgToState c₂).withState q₁e) b := by
  induction h with
  | @halt c b hs hδ =>
    intro q₁ hq; rw [hq, hstep, List.mem_map] at hδ
    rcases hδ with ⟨o, ho, heq⟩; cases o with
    | cont _ _ _ => cases heq
    | halt _ => cases heq; exact ⟨q₁, .halt hs ho⟩
  | @step _ c _ q' d act _ hs hδ _ ih =>
    intro q₁ hq; rw [hq, hstep, List.mem_map] at hδ
    rcases hδ with ⟨o, ho, heq⟩; cases o with
    | halt _ => cases heq
    | cont q₁' d' act' =>
      cases heq
      obtain ⟨q₁e, hr⟩ := ih q₁' rfl
      exact ⟨q₁e, .step hs ho hr⟩

private theorem ntmExec_map_inv {Q₁ Q₂ : Type} {t : Nat} (f : Q₁ → Q₂) {M₁ : NTM Q₁ t}
    {M₂ : NTM Q₂ t}
    (hstep : ∀ q a syms, M₂.delta (f q) a syms = (M₁.delta q a syms).map fun
      | .cont q' d act => .cont (f q') d act | .halt b => .halt b)
    {w : List Bool} {S k : Nat} {s₁ s₂ : TMState t} {q₁ : Q₁} {qe : Q₂} {b : Bool}
    (h : M₂.Exec w S k (s₁.withState (f q₁)) (s₂.withState qe) b) :
    ∃ q₁e, M₁.Exec w S k (s₁.withState q₁) (s₂.withState q₁e) b :=
  ntmExec_map_inv_cfg f hstep h q₁ rfl

/-- Left introduction for `ntmChoose`. -/
theorem ntmRuns_choose_left {Q₁ Q₂ : Type} {t : Nat} {M₁ : NTM Q₁ t} {M₂ : NTM Q₂ t}
    {w : List Bool} {S k : Nat} {s₁ s₂ : TMState t} {b : Bool}
    (hS : ∀ j, s₁.workHead j ≤ S) (h : ntmRuns M₁ w S k s₁ s₂ b) :
    ntmRuns (ntmChoose M₁ M₂) w S (k + 1) s₁ s₂ b := by
  obtain ⟨q₁e, h1⟩ := h
  refine ⟨some (.inl q₁e), .step (q' := some (.inl M₁.start)) (inDir := .stay)
    (workAct := keepTapes (fun j => s₁.workTape j (s₁.workHead j))) hS
    (by simp [ntmChoose, TMState.withState]) ?_⟩
  have hkeep := applyStep_keep_cfg w (s₁.withState (none : Option (Q₁ ⊕ Q₂))) (some (Sum.inl M₁.start))
  exact hkeep.symm ▸ ntmExec_map (M₂ := ntmChoose M₁ M₂) (fun q => some (Sum.inl q))
    (fun _ _ _ => rfl) h1

/-- Right introduction for `ntmChoose`. -/
theorem ntmRuns_choose_right {Q₁ Q₂ : Type} {t : Nat} {M₁ : NTM Q₁ t} {M₂ : NTM Q₂ t}
    {w : List Bool} {S k : Nat} {s₁ s₂ : TMState t} {b : Bool}
    (hS : ∀ j, s₁.workHead j ≤ S) (h : ntmRuns M₂ w S k s₁ s₂ b) :
    ntmRuns (ntmChoose M₁ M₂) w S (k + 1) s₁ s₂ b := by
  obtain ⟨q₂e, h2⟩ := h
  refine ⟨some (.inr q₂e), .step (q' := some (.inr M₂.start)) (inDir := .stay)
    (workAct := keepTapes (fun j => s₁.workTape j (s₁.workHead j))) hS
    (by simp [ntmChoose, TMState.withState]) ?_⟩
  have hkeep := applyStep_keep_cfg w (s₁.withState (none : Option (Q₁ ⊕ Q₂))) (some (Sum.inr M₂.start))
  exact hkeep.symm ▸ ntmExec_map (M₂ := ntmChoose M₁ M₂) (fun q => some (Sum.inr q))
    (fun _ _ _ => rfl) h2

/-- Elimination for `ntmChoose`. -/
theorem ntmRuns_choose_elim {Q₁ Q₂ : Type} {t : Nat} {M₁ : NTM Q₁ t} {M₂ : NTM Q₂ t}
    {w : List Bool} {S k : Nat} {s₁ s₂ : TMState t} {b : Bool}
    (h : ntmRuns (ntmChoose M₁ M₂) w S k s₁ s₂ b) :
    (∃ k', ntmRuns M₁ w S k' s₁ s₂ b) ∨ (∃ k', ntmRuns M₂ w S k' s₁ s₂ b) := by
  obtain ⟨qe, he⟩ := h
  have hgen : ∀ c₁ c₂, (ntmChoose M₁ M₂).Exec w S k c₁ c₂ b → c₁.state = none →
      (∃ k', ntmRuns M₁ w S k' (cfgToState c₁) (cfgToState c₂) b) ∨
      (∃ k', ntmRuns M₂ w S k' (cfgToState c₁) (cfgToState c₂) b) := by
    intro c₁ c₂ hex hst
    cases hex with
    | halt _ hδ => rw [hst] at hδ; simp [ntmChoose] at hδ
    | @step k' _ _ q' d act _ _ hδ hrest =>
      rw [hst] at hδ
      simp only [ntmChoose, List.mem_cons, List.not_mem_nil, or_false] at hδ
      rcases hδ with h1 | h2
      · cases h1
        have hkeep := applyStep_keep_cfg w c₁ (some (Sum.inl M₁.start))
        rw [hkeep] at hrest
        exact Or.inl ⟨k', ntmExec_map_inv_cfg (M₁ := M₁) (fun q => some (Sum.inl q))
          (fun _ _ _ => rfl) hrest M₁.start rfl⟩
      · cases h2
        have hkeep := applyStep_keep_cfg w c₁ (some (Sum.inr M₂.start))
        rw [hkeep] at hrest
        exact Or.inr ⟨k', ntmExec_map_inv_cfg (M₁ := M₂) (fun q => some (Sum.inr q))
          (fun _ _ _ => rfl) hrest M₂.start rfl⟩
  exact hgen _ _ he rfl

/-- Conditional branch `if C then T else E` of nondeterministic machines. -/
def ntmIte {QC QT QE : Type} {t : Nat} (C : NTM QC t) (T : NTM QT t) (E : NTM QE t) :
    NTM (QC ⊕ (QT ⊕ QE)) t where
  start := .inl C.start
  delta q a syms := match q with
    | .inl qc => (C.delta qc a syms).map fun
      | .cont qc' d act => .cont (.inl qc') d act
      | .halt true => .cont (.inr (.inl T.start)) .stay (keepTapes syms)
      | .halt false => .cont (.inr (.inr E.start)) .stay (keepTapes syms)
    | .inr (.inl qt) => (T.delta qt a syms).map fun
      | .cont qt' d act => .cont (.inr (.inl qt')) d act | .halt b => .halt b
    | .inr (.inr qe) => (E.delta qe a syms).map fun
      | .cont qe' d act => .cont (.inr (.inr qe')) d act | .halt b => .halt b

private theorem ntmExec_ite_cond {QC QT QE : Type} {t : Nat} (C : NTM QC t) (T : NTM QT t)
    (E : NTM QE t) {w : List Bool} {S kC kB : Nat} {c₁ c₂ : TMConfig QC t}
    {c₃ : TMConfig (QC ⊕ (QT ⊕ QE)) t} {b r : Bool} (hC : C.Exec w S kC c₁ c₂ b)
    (hB : (ntmIte C T E).Exec w S kB
      ((cfgToState c₂).withState (if b then .inr (.inl T.start) else .inr (.inr E.start))) c₃ r) :
    (ntmIte C T E).Exec w S (kC + 1 + kB) (mapCfgState .inl c₁) c₃ r := by
  induction hC with
  | @halt c b' hs hδ =>
    rw [Nat.zero_add, Nat.add_comm 1 kB]
    cases b' with
    | true =>
      have hδ₂ : StepOutcome.cont (Sum.inr (Sum.inl T.start)) .stay
          (keepTapes (fun j => c.workTape j (c.workHead j))) ∈
          (ntmIte C T E).delta (.inl c.state) (readInput w c.inHead)
            (fun j => c.workTape j (c.workHead j)) :=
        List.mem_map.mpr ⟨.halt true, hδ, rfl⟩
      refine .step hs hδ₂ ?_
      have hkeep := applyStep_keep_cfg w (mapCfgState (Q₂ := QC ⊕ (QT ⊕ QE)) .inl c) (.inr (.inl T.start))
      exact hkeep.symm ▸ hB
    | false =>
      have hδ₂ : StepOutcome.cont (Sum.inr (Sum.inr E.start)) .stay
          (keepTapes (fun j => c.workTape j (c.workHead j))) ∈
          (ntmIte C T E).delta (.inl c.state) (readInput w c.inHead)
            (fun j => c.workTape j (c.workHead j)) :=
        List.mem_map.mpr ⟨.halt false, hδ, rfl⟩
      refine .step hs hδ₂ ?_
      have hkeep := applyStep_keep_cfg w (mapCfgState (Q₂ := QC ⊕ (QT ⊕ QE)) .inl c) (.inr (.inr E.start))
      exact hkeep.symm ▸ hB
  | @step k' c _ q' d act _ hs hδ _ ih =>
    rw [show k' + 1 + 1 + kB = (k' + 1 + kB) + 1 by omega]
    have hδ₂ : StepOutcome.cont (Sum.inl q') d act ∈
        (ntmIte C T E).delta (.inl c.state) (readInput w c.inHead)
          (fun j => c.workTape j (c.workHead j)) :=
      List.mem_map.mpr ⟨.cont q' d act, hδ, rfl⟩
    exact .step hs hδ₂ (ih hB)

private theorem ntmExec_ite_inv_cfg {QC QT QE : Type} {t : Nat} (C : NTM QC t) (T : NTM QT t)
    (E : NTM QE t) {w : List Bool} {S k : Nat} {c₁ c₃ : TMConfig (QC ⊕ (QT ⊕ QE)) t} {r : Bool}
    (h : (ntmIte C T E).Exec w S k c₁ c₃ r) :
    ∀ qc, c₁.state = .inl qc →
      ∃ kC kB s₂ qce b, C.Exec w S kC ((cfgToState c₁).withState qc) (s₂.withState qce) b ∧
        (if b then ntmRuns T w S kB s₂ (cfgToState c₃) r
         else ntmRuns E w S kB s₂ (cfgToState c₃) r) := by
  induction h with
  | @halt c _ hs hδ =>
    intro qc hst; rw [hst] at hδ; simp only [ntmIte, List.mem_map] at hδ
    rcases hδ with ⟨o, _, heq⟩; cases o with
    | cont _ _ _ => cases heq | halt b => cases b <;> cases heq
  | @step k' c _ q' d act _ hs hδ hrest ih =>
    intro qc hst; rw [hst] at hδ; simp only [ntmIte, List.mem_map] at hδ
    rcases hδ with ⟨o, ho, heq⟩; cases o with
    | cont qc' d' act' =>
      cases heq
      obtain ⟨kC, kB, s₂, qce, b, hC, hB⟩ := ih qc' rfl
      exact ⟨kC + 1, kB, s₂, qce, b, .step hs ho hC, hB⟩
    | halt b =>
      cases b with
      | true =>
        cases heq
        have hkeep := applyStep_keep_cfg w c (Sum.inr (Sum.inl T.start))
        rw [hkeep] at hrest
        exact ⟨0, k', cfgToState c, qc, true, .halt hs ho,
          ntmExec_map_inv_cfg (M₁ := T) (fun q => Sum.inr (Sum.inl q)) (fun _ _ _ => rfl)
            hrest T.start rfl⟩
      | false =>
        cases heq
        have hkeep := applyStep_keep_cfg w c (Sum.inr (Sum.inr E.start))
        rw [hkeep] at hrest
        exact ⟨0, k', cfgToState c, qc, false, .halt hs ho,
          ntmExec_map_inv_cfg (M₁ := E) (fun q => Sum.inr (Sum.inr q)) (fun _ _ _ => rfl)
            hrest E.start rfl⟩

/-- Introduction for `ntmIte` runs. -/
theorem ntmRuns_ite {QC QT QE : Type} {t : Nat} {C : NTM QC t} {T : NTM QT t} {E : NTM QE t}
    {w : List Bool} {S kC kB : Nat} {s₁ s₂ s₃ : TMState t} {b r : Bool}
    (hC : ntmRuns C w S kC s₁ s₂ b)
    (hB : if b then ntmRuns T w S kB s₂ s₃ r else ntmRuns E w S kB s₂ s₃ r) :
    ntmRuns (ntmIte C T E) w S (kC + 1 + kB) s₁ s₃ r := by
  obtain ⟨_, hCe⟩ := hC
  cases b with
  | true =>
    obtain ⟨qte, hTe⟩ := hB
    exact ⟨.inr (.inl qte), ntmExec_ite_cond C T E hCe
      (ntmExec_map (M₂ := ntmIte C T E) (fun q => Sum.inr (Sum.inl q)) (fun _ _ _ => rfl) hTe)⟩
  | false =>
    obtain ⟨qee, hEe⟩ := hB
    exact ⟨.inr (.inr qee), ntmExec_ite_cond C T E hCe
      (ntmExec_map (M₂ := ntmIte C T E) (fun q => Sum.inr (Sum.inr q)) (fun _ _ _ => rfl) hEe)⟩

/-- Elimination for `ntmIte` runs. -/
theorem ntmRuns_ite_elim {QC QT QE : Type} {t : Nat} {C : NTM QC t} {T : NTM QT t} {E : NTM QE t}
    {w : List Bool} {S k : Nat} {s₁ s₃ : TMState t} {r : Bool}
    (h : ntmRuns (ntmIte C T E) w S k s₁ s₃ r) :
    ∃ kC kB s₂ b, ntmRuns C w S kC s₁ s₂ b ∧
      (if b then ntmRuns T w S kB s₂ s₃ r else ntmRuns E w S kB s₂ s₃ r) := by
  obtain ⟨_, he⟩ := h
  obtain ⟨kC, kB, s₂, qce, b, hC, hB⟩ := ntmExec_ite_inv_cfg C T E he C.start rfl
  exact ⟨kC, kB, s₂, b, ⟨qce, hC⟩, hB⟩

/-- Two-sided composition for `ntmIte`. -/
theorem ntmComputes_ite {QC QT QE : Type} {t : Nat} {C : NTM QC t} {T : NTM QT t} {E : NTM QE t}
    {w : List Bool} {S : Nat} {s₁ s₂ s₃ : TMState t} {b r : Bool}
    (hC : ntmComputes C w S s₁ s₂ b)
    (hB : if b then ntmComputes T w S s₂ s₃ r else ntmComputes E w S s₂ s₃ r) :
    ntmComputes (ntmIte C T E) w S s₁ s₃ r := by
  refine ⟨?_, ?_⟩
  · rcases hC.1 with ⟨kC, rC⟩
    cases b with
    | true => rcases hB.1 with ⟨kT, rT⟩; exact ⟨kC + 1 + kT, ntmRuns_ite rC rT⟩
    | false => rcases hB.1 with ⟨kE, rE⟩; exact ⟨kC + 1 + kE, ntmRuns_ite rC rE⟩
  · intro k s' r' hrun
    obtain ⟨kC, kB, sm, bm, rC, rB⟩ := ntmRuns_ite_elim hrun
    have ⟨hsm, hbm⟩ := hC.2 kC sm bm rC; subst hsm; subst hbm
    cases bm <;> exact hB.2 kB s' r' rB

/-- Sequential composition of `NTM`s derived from `ntmIte`. -/
def ntmSeq {Q₁ Q₂ : Type} {t : Nat} (M₁ : NTM Q₁ t) (M₂ : NTM Q₂ t) : NTM (Q₁ ⊕ (Q₂ ⊕ Q₂)) t :=
  ntmIte M₁ M₂ M₂

/-- Two-sided composition for `ntmSeq`. -/
theorem ntmComputes_seq {Q₁ Q₂ : Type} {t : Nat} {M₁ : NTM Q₁ t} {M₂ : NTM Q₂ t}
    {w : List Bool} {S : Nat} {s₁ s₂ s₃ : TMState t} {b₁ b₂ : Bool}
    (h1 : ntmComputes M₁ w S s₁ s₂ b₁) (h2 : ntmComputes M₂ w S s₂ s₃ b₂) :
    ntmComputes (ntmSeq M₁ M₂) w S s₁ s₃ b₂ :=
  ntmComputes_ite h1 (by cases b₁ <;> exact h2)

/-- Negation of an `NTM` derived from `ntmIte`. -/
def ntmNeg {Q : Type} {t : Nat} (M : NTM Q t) : NTM (Q ⊕ (Unit ⊕ Unit)) t :=
  ntmIte M (dtmConst t false).toNTM (dtmConst t true).toNTM

/-- Two-sided semantics of `ntmNeg`. -/
theorem ntmComputes_neg {Q : Type} {t : Nat} {M : NTM Q t} {w : List Bool} {S : Nat}
    {s₁ s₂ : TMState t} {b : Bool} (hS : ∀ j, s₂.workHead j ≤ S)
    (h : ntmComputes M w S s₁ s₂ b) : ntmComputes (ntmNeg M) w S s₁ s₂ (!b) := by
  cases b with
  | true => exact ntmComputes_ite h (dtmRuns_toNTM_computes (dtmRuns_const false w S s₂ hS))
  | false => exact ntmComputes_ite h (dtmRuns_toNTM_computes (dtmRuns_const true w S s₂ hS))

/-- While loop `while C do B` of nondeterministic machines. -/
def ntmWhile {QC QB : Type} {t : Nat} (C : NTM QC t) (B : NTM QB t) : NTM (QC ⊕ QB) t where
  start := .inl C.start
  delta q a syms := match q with
    | .inl qc => (C.delta qc a syms).map fun
      | .cont qc' d act => .cont (.inl qc') d act
      | .halt true => .cont (.inr B.start) .stay (keepTapes syms)
      | .halt false => .halt false
    | .inr qb => (B.delta qb a syms).map fun
      | .cont qb' d act => .cont (.inr qb') d act
      | .halt _ => .cont (.inl C.start) .stay (keepTapes syms)

private theorem ntmExec_while_stop {QC QB : Type} {t : Nat} (C : NTM QC t) (B : NTM QB t)
    {w : List Bool} {S k : Nat} {c₁ c₂ : TMConfig QC t} {b : Bool} (h : C.Exec w S k c₁ c₂ b)
    (hb : b = false) :
    (ntmWhile C B).Exec w S k (mapCfgState .inl c₁) (mapCfgState .inl c₂) false := by
  induction h with
  | @halt c _ hs hδ =>
    subst hb
    have hδ₂ : StepOutcome.halt false ∈
        (ntmWhile C B).delta (.inl c.state) (readInput w c.inHead)
          (fun j => c.workTape j (c.workHead j)) :=
      List.mem_map.mpr ⟨.halt false, hδ, rfl⟩
    exact .halt hs hδ₂
  | @step _ c _ q' d act _ hs hδ _ ih =>
    have hδ₂ : StepOutcome.cont (Sum.inl q') d act ∈
        (ntmWhile C B).delta (.inl c.state) (readInput w c.inHead)
          (fun j => c.workTape j (c.workHead j)) :=
      List.mem_map.mpr ⟨.cont q' d act, hδ, rfl⟩
    exact .step hs hδ₂ (ih hb)

private theorem ntmExec_while_body {QC QB : Type} {t : Nat} (C : NTM QC t) (B : NTM QB t)
    {w : List Bool} {S kB kR : Nat} {c₁ c₂ : TMConfig QB t} {c₃ : TMConfig (QC ⊕ QB) t}
    {bB out : Bool} (hB : B.Exec w S kB c₁ c₂ bB)
    (hR : (ntmWhile C B).Exec w S kR ((cfgToState c₂).withState (.inl C.start)) c₃ out) :
    (ntmWhile C B).Exec w S (kB + 1 + kR) (mapCfgState .inr c₁) c₃ out := by
  induction hB with
  | @halt c bB' hs hδ =>
    rw [Nat.zero_add, Nat.add_comm 1 kR]
    have hδ₂ : StepOutcome.cont (Sum.inl C.start) .stay
        (keepTapes (fun j => c.workTape j (c.workHead j))) ∈
        (ntmWhile C B).delta (.inr c.state) (readInput w c.inHead)
          (fun j => c.workTape j (c.workHead j)) :=
      List.mem_map.mpr ⟨.halt bB', hδ, rfl⟩
    refine .step hs hδ₂ ?_
    have hkeep := applyStep_keep_cfg w (mapCfgState (Q₂ := QC ⊕ QB) .inr c) (.inl C.start)
    exact hkeep.symm ▸ hR
  | @step k' c _ q' d act _ hs hδ _ ih =>
    rw [show k' + 1 + 1 + kR = (k' + 1 + kR) + 1 by omega]
    have hδ₂ : StepOutcome.cont (Sum.inr q') d act ∈
        (ntmWhile C B).delta (.inr c.state) (readInput w c.inHead)
          (fun j => c.workTape j (c.workHead j)) :=
      List.mem_map.mpr ⟨.cont q' d act, hδ, rfl⟩
    exact .step hs hδ₂ (ih hR)

private theorem ntmExec_while_cond {QC QB : Type} {t : Nat} (C : NTM QC t) (B : NTM QB t)
    {w : List Bool} {S kC kR : Nat} {c₁ c₂ : TMConfig QC t} {c₃ : TMConfig (QC ⊕ QB) t}
    {bC out : Bool} (hC : C.Exec w S kC c₁ c₂ bC) (hbC : bC = true)
    (hR : (ntmWhile C B).Exec w S kR ((cfgToState c₂).withState (.inr B.start)) c₃ out) :
    (ntmWhile C B).Exec w S (kC + 1 + kR) (mapCfgState .inl c₁) c₃ out := by
  induction hC with
  | @halt c _ hs hδ =>
    subst hbC; rw [Nat.zero_add, Nat.add_comm 1 kR]
    have hδ₂ : StepOutcome.cont (Sum.inr B.start) .stay
        (keepTapes (fun j => c.workTape j (c.workHead j))) ∈
        (ntmWhile C B).delta (.inl c.state) (readInput w c.inHead)
          (fun j => c.workTape j (c.workHead j)) :=
      List.mem_map.mpr ⟨.halt true, hδ, rfl⟩
    refine .step hs hδ₂ ?_
    have hkeep := applyStep_keep_cfg w (mapCfgState (Q₂ := QC ⊕ QB) .inl c) (.inr B.start)
    exact hkeep.symm ▸ hR
  | @step k' c _ q' d act _ hs hδ _ ih =>
    rw [show k' + 1 + 1 + kR = (k' + 1 + kR) + 1 by omega]
    have hδ₂ : StepOutcome.cont (Sum.inl q') d act ∈
        (ntmWhile C B).delta (.inl c.state) (readInput w c.inHead)
          (fun j => c.workTape j (c.workHead j)) :=
      List.mem_map.mpr ⟨.cont q' d act, hδ, rfl⟩
    exact .step hs hδ₂ (ih hbC hR)

private theorem ntmExec_while_inv_body {QC QB : Type} {t : Nat} (C : NTM QC t) (B : NTM QB t)
    {w : List Bool} {S k : Nat} {c₁ c₃ : TMConfig (QC ⊕ QB) t} {out : Bool}
    (h : (ntmWhile C B).Exec w S k c₁ c₃ out) :
    ∀ qb, c₁.state = .inr qb →
      ∃ kB kR s₂ qbe bB, B.Exec w S kB ((cfgToState c₁).withState qb) (s₂.withState qbe) bB ∧
        ntmRuns (ntmWhile C B) w S kR s₂ (cfgToState c₃) out ∧ kR < k := by
  induction h with
  | @halt c _ _ hδ =>
    intro qb hst; rw [hst] at hδ; simp only [ntmWhile, List.mem_map] at hδ
    rcases hδ with ⟨o, _, heq⟩; cases o <;> cases heq
  | @step k' c c_end q' d act _ hs hδ hrest ih =>
    intro qb hst; rw [hst] at hδ; simp only [ntmWhile, List.mem_map] at hδ
    rcases hδ with ⟨o, ho, heq⟩; cases o with
    | halt bB =>
      cases heq
      have hkeep := applyStep_keep_cfg w c (Sum.inl C.start)
      rw [hkeep] at hrest
      exact ⟨0, k', cfgToState c, qb, bB, .halt hs ho, ⟨c_end.state, hrest⟩, Nat.lt_succ_self k'⟩
    | cont qb' d' act' =>
      cases heq; obtain ⟨kB, kR, s₂, qbe, bB, hB, hR, hlt⟩ := ih qb' rfl
      exact ⟨kB + 1, kR, s₂, qbe, bB, .step hs ho hB, hR, Nat.lt_succ_of_lt hlt⟩

private theorem ntmExec_while_inv_cond {QC QB : Type} {t : Nat} (C : NTM QC t) (B : NTM QB t)
    {w : List Bool} {S k : Nat} {c₁ c₃ : TMConfig (QC ⊕ QB) t} {out : Bool}
    (h : (ntmWhile C B).Exec w S k c₁ c₃ out) :
    ∀ qc, c₁.state = .inl qc →
      (out = false ∧ ∃ qce, C.Exec w S k ((cfgToState c₁).withState qc)
        ((cfgToState c₃).withState qce) false) ∨
      (∃ kC kB kR s₂ s₂' qce bB,
        C.Exec w S kC ((cfgToState c₁).withState qc) (s₂.withState qce) true ∧
        ntmRuns B w S kB s₂ s₂' bB ∧ ntmRuns (ntmWhile C B) w S kR s₂' (cfgToState c₃) out ∧
        kR < k) := by
  induction h with
  | @halt c _ hs hδ =>
    intro qc hst; rw [hst] at hδ; simp only [ntmWhile, List.mem_map] at hδ
    rcases hδ with ⟨o, ho, heq⟩; cases o with
    | cont _ _ _ => cases heq
    | halt b => cases b with
      | true => cases heq
      | false => cases heq; exact Or.inl ⟨rfl, qc, .halt hs ho⟩
  | @step k' c _ q' d act _ hs hδ hrest ih =>
    intro qc hst; rw [hst] at hδ; simp only [ntmWhile, List.mem_map] at hδ
    rcases hδ with ⟨o, ho, heq⟩; cases o with
    | cont qc' d' act' =>
      cases heq
      rcases ih qc' rfl with ⟨hout, qce, hC⟩ | ⟨kC, kB, kR, s₂, s₂', qce, bB, hC, hB, hR, hlt⟩
      · exact Or.inl ⟨hout, qce, .step hs ho hC⟩
      · exact Or.inr ⟨kC + 1, kB, kR, s₂, s₂', qce, bB, .step hs ho hC, hB, hR, Nat.lt_succ_of_lt hlt⟩
    | halt b =>
      cases b with
      | false => cases heq
      | true =>
        cases heq
        have hkeep := applyStep_keep_cfg w c (Sum.inr B.start)
        rw [hkeep] at hrest
        obtain ⟨kB, kR, s₂', qbe, bB, hB, hR, hlt⟩ := ntmExec_while_inv_body C B hrest B.start rfl
        exact Or.inr ⟨0, kB, kR, cfgToState c, s₂', qc, bB, .halt hs ho, ⟨qbe, hB⟩, hR,
          Nat.lt_succ_of_lt hlt⟩

/-- Exit step of `ntmWhile` under `ntmRuns`. -/
theorem ntmRuns_while_stop {QC QB : Type} {t : Nat} {C : NTM QC t} {B : NTM QB t}
    {w : List Bool} {S kC : Nat} {s₁ s₂ : TMState t} (hC : ntmRuns C w S kC s₁ s₂ false) :
    ntmRuns (ntmWhile C B) w S kC s₁ s₂ false :=
  let ⟨qce, hCe⟩ := hC; ⟨.inl qce, ntmExec_while_stop C B hCe rfl⟩

/-- Iteration step of `ntmWhile` under `ntmRuns`. -/
theorem ntmRuns_while_step {QC QB : Type} {t : Nat} {C : NTM QC t} {B : NTM QB t}
    {w : List Bool} {S kC kB kR : Nat} {s₁ s₂ s₃ s₄ : TMState t} {bB out : Bool}
    (hC : ntmRuns C w S kC s₁ s₂ true) (hB : ntmRuns B w S kB s₂ s₃ bB)
    (hRest : ntmRuns (ntmWhile C B) w S kR s₃ s₄ out) :
    ntmRuns (ntmWhile C B) w S (kC + 1 + (kB + 1 + kR)) s₁ s₄ out :=
  let ⟨_, hCe⟩ := hC; let ⟨_, hBe⟩ := hB; let ⟨qfe, hFe⟩ := hRest
  ⟨qfe, ntmExec_while_cond C B hCe rfl (ntmExec_while_body C B hBe hFe)⟩

/-- Elimination for `ntmWhile` runs (with strictly decreasing step count `kR < k`). -/
theorem ntmRuns_while_elim {QC QB : Type} {t : Nat} {C : NTM QC t} {B : NTM QB t}
    {w : List Bool} {S k : Nat} {s₁ s₃ : TMState t} {out : Bool}
    (h : ntmRuns (ntmWhile C B) w S k s₁ s₃ out) :
    (out = false ∧ ntmRuns C w S k s₁ s₃ false) ∨
    (∃ kC kB kR s₂ s₂' bB, ntmRuns C w S kC s₁ s₂ true ∧ ntmRuns B w S kB s₂ s₂' bB ∧
      ntmRuns (ntmWhile C B) w S kR s₂' s₃ out ∧ kR < k) := by
  obtain ⟨_, he⟩ := h
  rcases ntmExec_while_inv_cond C B he C.start rfl with
    ⟨hout, qce, hCe⟩ | ⟨kC, kB, kR, s₂, s₂', qce, bB, hCe, hBe, hRe, hlt⟩
  · exact Or.inl ⟨hout, qce, hCe⟩
  · exact Or.inr ⟨kC, kB, kR, s₂, s₂', bB, ⟨qce, hCe⟩, hBe, hRe, hlt⟩

/-- Exit step of `ntmWhile` under `ntmComputes`. -/
theorem ntmComputes_while_stop {QC QB : Type} {t : Nat} {C : NTM QC t} {B : NTM QB t}
    {w : List Bool} {S : Nat} {s₁ s₂ : TMState t} (hC : ntmComputes C w S s₁ s₂ false) :
    ntmComputes (ntmWhile C B) w S s₁ s₂ false := by
  refine ⟨?_, ?_⟩
  · rcases hC.1 with ⟨kC, qce, hCe⟩; exact ⟨kC, .inl qce, ntmExec_while_stop C B hCe rfl⟩
  · rintro k s' out ⟨_, he⟩
    rcases ntmExec_while_inv_cond C B he C.start rfl with
      ⟨hout, qce, hCe⟩ | ⟨kC, _, _, sm, _, qce, _, hCe, _, _, _⟩
    · have ⟨hs, _⟩ := hC.2 k s' false ⟨qce, hCe⟩; exact ⟨hs, hout⟩
    · have ⟨_, hbf⟩ := hC.2 kC sm true ⟨qce, hCe⟩; cases hbf

/-- Iteration step of `ntmWhile` under `ntmComputes`. -/
theorem ntmComputes_while_step {QC QB : Type} {t : Nat} {C : NTM QC t} {B : NTM QB t}
    {w : List Bool} {S : Nat} {s₁ s₂ s₃ s₄ : TMState t} {bB out : Bool}
    (hC : ntmComputes C w S s₁ s₂ true) (hB : ntmComputes B w S s₂ s₃ bB)
    (hRest : ntmComputes (ntmWhile C B) w S s₃ s₄ out) :
    ntmComputes (ntmWhile C B) w S s₁ s₄ out := by
  refine ⟨?_, ?_⟩
  · rcases hC.1 with ⟨kC, _, hCe⟩; rcases hB.1 with ⟨kB, _, hBe⟩; rcases hRest.1 with ⟨kR, qfe, hFe⟩
    exact ⟨kC + 1 + (kB + 1 + kR), qfe, ntmExec_while_cond C B hCe rfl (ntmExec_while_body C B hBe hFe)⟩
  · rintro k s' out' ⟨_, he⟩
    rcases ntmExec_while_inv_cond C B he C.start rfl with
      ⟨_, qce, hCe⟩ | ⟨kC, kB, kR, sm, sm', qce, bB', hCe, hBe, hRe, _⟩
    · have ⟨_, hbt⟩ := hC.2 k s' false ⟨qce, hCe⟩; cases hbt
    · have ⟨hsm, _⟩ := hC.2 kC sm true ⟨qce, hCe⟩; subst hsm
      have ⟨hsm', _⟩ := hB.2 kB sm' bB' hBe; subst hsm'
      exact hRest.2 kR s' out' hRe

/-- Embeds a `t₁`-tape `NTM` onto distinct tape indices `f : Fin t₁ → Fin t₂` of a `t₂`-tape
machine, leaving all other tapes untouched. -/
def ntmLiftTape {Q : Type} {t₁ t₂ : Nat} (f : Fin t₁ → Fin t₂) (M : NTM Q t₁) : NTM Q t₂ where
  start := M.start
  delta q a syms := (M.delta q a (fun i => syms (f i))).map fun
    | .halt b => .halt b
    | .cont q' d act => .cont q' d fun j =>
        match (List.finRange t₁).find? (fun i => decide (f i = j)) with
        | some i => act i | none => (syms j, .stay)

private theorem ntmExec_liftTape {Q : Type} {t₁ t₂ : Nat} {f : Fin t₁ → Fin t₂}
    (hf : ∀ i₁ i₂, f i₁ = f i₂ → i₁ = i₂) {M : NTM Q t₁} {w : List Bool} {S k : Nat}
    {c₁ c₂ : TMConfig Q t₁} {b : Bool} (h : M.Exec w S k c₁ c₂ b) :
    ∀ (s : TMState t₂), (∀ j, s.workHead j ≤ S) → s.restrict f = cfgToState c₁ →
      (ntmLiftTape f M).Exec w S k (s.withState c₁.state)
        ((s.update f (cfgToState c₂)).withState c₂.state) b := by
  induction h with
  | @halt c b hs hδ =>
    intro s hSs hres; rw [TMState.update_self_of_restrict hres]
    refine .halt hSs ?_
    have hread : s.inHead = c.inHead := congrArg TMState.inHead hres
    have hsyms : (fun i => s.workTape (f i) (s.workHead (f i))) =
        (fun i => c.workTape i (c.workHead i)) := by
      funext i
      have ht : s.workTape (f i) = c.workTape i := congrFun (congrArg TMState.workTape hres) i
      have hh : s.workHead (f i) = c.workHead i := congrFun (congrArg TMState.workHead hres) i
      rw [ht, hh]
    simp only [ntmLiftTape, TMState.withState, hread, hsyms]
    exact List.mem_map.mpr ⟨.halt b, hδ, rfl⟩
  | @step _ c₁ c₂ q' inDir workAct b hs hδ hrest ih =>
    intro s hSs hres
    have hread : s.inHead = c₁.inHead := congrArg TMState.inHead hres
    have hsyms : (fun i => s.workTape (f i) (s.workHead (f i))) =
        (fun i => c₁.workTape i (c₁.workHead i)) := by
      funext i
      have ht : s.workTape (f i) = c₁.workTape i := congrFun (congrArg TMState.workTape hres) i
      have hh : s.workHead (f i) = c₁.workHead i := congrFun (congrArg TMState.workHead hres) i
      rw [ht, hh]
    let act₂ : Fin t₂ → TapeSym × Dir := fun j =>
      match (List.finRange t₁).find? (fun i => decide (f i = j)) with
      | some i => workAct i | none => (s.workTape j (s.workHead j), .stay)
    have hδ₂ : StepOutcome.cont q' inDir act₂ ∈
        (ntmLiftTape f M).delta c₁.state (readInput w s.inHead)
          (fun j => s.workTape j (s.workHead j)) := by
      simp only [ntmLiftTape, hread, hsyms]
      exact List.mem_map.mpr ⟨.cont q' inDir workAct, hδ, rfl⟩
    refine .step (q' := q') (inDir := inDir) (workAct := act₂) hSs hδ₂ ?_
    let sNext := applyStepState w s inDir act₂
    have hsNext_res : sNext.restrict f = cfgToState (applyStep w c₁ q' inDir workAct) := by
      ext
      · simp [sNext, applyStepState, applyStep, TMState.restrict, cfgToState, hread]
      · next i =>
        simp only [sNext, applyStepState, applyStep, TMState.restrict, cfgToState, act₂,
          find?_finRange_eq hf i]
        have hh : s.workHead (f i) = c₁.workHead i := congrFun (congrArg TMState.workHead hres) i
        rw [hh]
      · next i p =>
        simp only [sNext, applyStepState, applyStep, TMState.restrict, cfgToState, act₂,
          find?_finRange_eq hf i]
        have ht : s.workTape (f i) = c₁.workTape i := congrFun (congrArg TMState.workTape hres) i
        have hh : s.workHead (f i) = c₁.workHead i := congrFun (congrArg TMState.workHead hres) i
        rw [ht, hh]
    have hSnext : ∀ j, sNext.workHead j ≤ S := fun j => by
      simp only [sNext, applyStepState, act₂]
      cases hfind : (List.finRange t₁).find? (fun a => decide (f a = j)) with
      | none => exact hSs j
      | some i =>
        have hfi : f i = j := find?_finRange_some_eq hfind
        have hrestS : ∀ i', (applyStep w c₁ q' inDir workAct).workHead i' ≤ S := by
          cases hrest with | halt h _ => exact h | step h _ _ => exact h
        have hiS := hrestS i; simp only [applyStep] at hiS
        have hh : s.workHead (f i) = c₁.workHead i := congrFun (congrArg TMState.workHead hres) i
        rw [← hfi, hh]; exact hiS
    have hupd_eq : sNext.update f (cfgToState c₂) = s.update f (cfgToState c₂) := by
      ext
      · rfl
      · next j =>
        simp only [TMState.update]
        cases hfind : (List.finRange t₁).find? (fun a => decide (f a = j)) with
        | some _ => rfl | none => simp [sNext, applyStepState, act₂, hfind, moveWorkHead]
      · next j p =>
        simp only [TMState.update]
        cases hfind : (List.finRange t₁).find? (fun a => decide (f a = j)) with
        | some _ => rfl
        | none =>
          simp only [sNext, applyStepState, act₂, hfind, writeCell]
          by_cases hp : p = s.workHead j
          · subst hp; simp
          · simp [hp]
    have hrec := ih sNext hSnext hsNext_res
    rw [hupd_eq] at hrec; exact hrec

private theorem ntmExec_liftTape_inv {Q : Type} {t₁ t₂ : Nat} {f : Fin t₁ → Fin t₂}
    (hf : ∀ i₁ i₂, f i₁ = f i₂ → i₁ = i₂) {M : NTM Q t₁} {w : List Bool} {S k : Nat}
    {c₁ c₂ : TMConfig Q t₂} {b : Bool} (h : (ntmLiftTape f M).Exec w S k c₁ c₂ b) :
    M.Exec w S k (((cfgToState c₁).restrict f).withState c₁.state)
      (((cfgToState c₂).restrict f).withState c₂.state) b ∧
    cfgToState c₂ = (cfgToState c₁).update f ((cfgToState c₂).restrict f) := by
  induction h with
  | @halt c b hs hδ =>
    simp only [ntmLiftTape, List.mem_map] at hδ
    rcases hδ with ⟨o, ho, heq⟩; cases o with
    | cont _ _ _ => cases heq
    | halt _ =>
      cases heq
      exact ⟨.halt (fun i => hs (f i)) ho, (TMState.update_self_of_restrict rfl).symm⟩
  | @step _ c₁ c₂ q' d act₂ b hs hδ _ ih =>
    simp only [ntmLiftTape, List.mem_map] at hδ
    rcases hδ with ⟨o, ho, heq⟩; cases o with
    | halt _ => cases heq
    | cont q'' d' act =>
      cases heq
      obtain ⟨hMrest, hupd⟩ := ih
      let act₂' : Fin t₂ → TapeSym × Dir := fun j =>
        match (List.finRange t₁).find? (fun i => decide (f i = j)) with
        | some i => act i | none => (c₁.workTape j (c₁.workHead j), .stay)
      have hres_eq : (cfgToState (applyStep w c₁ q' d act₂')).restrict f =
          applyStepState w ((cfgToState c₁).restrict f) d act := by
        ext
        · rfl
        · next i =>
          simp only [cfgToState, applyStep, applyStepState, TMState.restrict, act₂',
            find?_finRange_eq hf i]
        · next i p =>
          simp only [cfgToState, applyStep, applyStepState, TMState.restrict, act₂',
            find?_finRange_eq hf i]
      have hcfg_eq : ((cfgToState (applyStep w c₁ q' d act₂')).restrict f).withState
          (applyStep w c₁ q' d act₂').state =
          applyStep w (((cfgToState c₁).restrict f).withState c₁.state) q' d act := by
        change ((cfgToState (applyStep w c₁ q' d act₂')).restrict f).withState q' =
          (applyStepState w ((cfgToState c₁).restrict f) d act).withState q'
        rw [hres_eq]
      change M.Exec w S _
        (((cfgToState (applyStep w c₁ q' d act₂')).restrict f).withState
          (applyStep w c₁ q' d act₂').state)
        (((cfgToState c₂).restrict f).withState c₂.state) b at hMrest
      rw [hcfg_eq] at hMrest
      refine ⟨.step (fun i => hs (f i)) ho hMrest, ?_⟩
      refine hupd.trans ?_
      ext
      · rfl
      · next j =>
        simp only [TMState.update]
        cases hfind : (List.finRange t₁).find? (fun a => decide (f a = j)) with
        | some i => rfl
        | none =>
          simp only [cfgToState, applyStep, hfind, moveWorkHead]
      · next j p =>
        simp only [TMState.update]
        cases hfind : (List.finRange t₁).find? (fun a => decide (f a = j)) with
        | some i => rfl
        | none =>
          simp only [cfgToState, applyStep, hfind, writeCell]
          by_cases hp : p = c₁.workHead j
          · subst hp; simp
          · simp [hp]

/-- Frame introduction for `ntmLiftTape`. -/
theorem ntmRuns_liftTape {Q : Type} {t₁ t₂ : Nat} {f : Fin t₁ → Fin t₂}
    (hf : ∀ i₁ i₂, f i₁ = f i₂ → i₁ = i₂) {M : NTM Q t₁} {w : List Bool} {S k : Nat}
    {s₂ : TMState t₂} {s₁' : TMState t₁} {b : Bool}
    (hS : ∀ j, s₂.workHead j ≤ S) (hM : ntmRuns M w S k (s₂.restrict f) s₁' b) :
    ntmRuns (ntmLiftTape f M) w S k s₂ (s₂.update f s₁') b :=
  let ⟨qe, he⟩ := hM; ⟨qe, ntmExec_liftTape hf he s₂ hS rfl⟩

/-- Two-sided frame theorem for `ntmLiftTape`. -/
theorem ntmComputes_liftTape {Q : Type} {t₁ t₂ : Nat} {f : Fin t₁ → Fin t₂}
    (hf : ∀ i₁ i₂, f i₁ = f i₂ → i₁ = i₂) {M : NTM Q t₁} {w : List Bool} {S : Nat}
    {s₂ : TMState t₂} {s₁' : TMState t₁} {b : Bool}
    (hS : ∀ j, s₂.workHead j ≤ S) (hM : ntmComputes M w S (s₂.restrict f) s₁' b) :
    ntmComputes (ntmLiftTape f M) w S s₂ (s₂.update f s₁') b := by
  refine ⟨?_, ?_⟩
  · rcases hM.1 with ⟨k, rM⟩; exact ⟨k, ntmRuns_liftTape hf hS rM⟩
  · rintro k s' b' ⟨qe, he⟩
    have ⟨hMex, hupd⟩ := ntmExec_liftTape_inv hf he
    have ⟨hres, hb⟩ := hM.2 k (s'.restrict f) b' ⟨qe, hMex⟩
    change s' = s₂.update f (s'.restrict f) at hupd
    exact ⟨by rw [hupd, hres], hb⟩

/-! ## Section 2: Generic Scan-and-Rewind Tape Gadgets, Binary Arithmetic, & Bit Tables -/

/-- Converts a Boolean to its work-tape bit symbol (`true ↦ b1`, `false ↦ b0`). -/
def boolToSym (b : Bool) : TapeSym := if b then .b1 else .b0

/-- Converts a work-tape symbol to a Boolean (`b1 ↦ true`, all others `↦ false`). -/
def symToBool : TapeSym → Bool | .b1 => true | _ => false

/-- `symToBool (boolToSym b) = b`. -/
@[simp] theorem symToBool_boolToSym (b : Bool) : symToBool (boolToSym b) = b := by
  cases b <;> rfl

/-- `boolToSym b ≠ .bos` and `boolToSym b ≠ .blank`. -/
theorem boolToSym_ne (b : Bool) : boolToSym b ≠ .bos ∧ boolToSym b ≠ .blank := by
  cases b <;> decide

/-- Tape invariant: cell `0 = bos`, cells `1..L` hold `bits`, and all cells `> L` are `blank`. -/
def TapeBits (tape : Nat → TapeSym) (L : Nat) (bits : Fin L → Bool) : Prop :=
  tape 0 = .bos ∧ (∀ i : Fin L, tape (i.val + 1) = boolToSym (bits i)) ∧
  (∀ p, L < p → tape p = .blank)

/-- Tape invariant for a blank work tape (cell `0 = bos`, all cells `> 0` are `blank`). -/
def TapeBlank (tape : Nat → TapeSym) : Prop :=
  tape 0 = .bos ∧ ∀ p, 0 < p → tape p = .blank

/-- LSB-first `L`-bit integer representation of `v < 2 ^ L` on a work tape. -/
def TapeVal (tape : Nat → TapeSym) (L v : Nat) : Prop :=
  v < 2 ^ L ∧ TapeBits tape L (fun i => decide ((v / 2 ^ i.val) % 2 = 1))

/-- Fresh tape from `initTMState` satisfies `TapeBlank`. -/
theorem initTMState_tapeBlank (t : Nat) (j : Fin t) : TapeBlank ((initTMState t).workTape j) :=
  ⟨rfl, fun p hp => by simp [initTMState, Nat.ne_of_gt hp]⟩

/-- Fresh tape from `initTMState` satisfies `TapeVal _ 0 0`. -/
theorem initTMState_tapeVal_zero (t : Nat) (j : Fin t) : TapeVal ((initTMState t).workTape j) 0 0 :=
  ⟨by decide, rfl, fun i => Fin.elim0 i, fun p hp => by simp [initTMState, Nat.ne_of_gt hp]⟩

/-- Decodes an `L`-bit vector `bits : Fin L → Bool` LSB-first to a natural number `< 2 ^ L`. -/
def bitsToNat : ∀ {L : Nat}, (Fin L → Bool) → Nat
  | 0, _ => 0
  | L + 1, b => (if b ⟨0, Nat.zero_lt_succ L⟩ then 1 else 0) +
      2 * bitsToNat (fun i : Fin L => b ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- `bitsToNat b < 2 ^ L`. -/
theorem bitsToNat_lt : ∀ {L : Nat} (b : Fin L → Bool), bitsToNat b < 2 ^ L
  | 0, _ => by simp [bitsToNat]
  | L + 1, b => by
    have ih := bitsToNat_lt (fun i : Fin L => b ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    simp only [bitsToNat, Nat.pow_succ]
    cases b ⟨0, Nat.zero_lt_succ L⟩ <;> simp <;> omega

/-- `bitsToNat` is left-inverse to bit extraction for `v < 2 ^ L`. -/
theorem bitsToNat_of_val : ∀ {L v : Nat}, v < 2 ^ L →
    bitsToNat (L := L) (fun i => decide ((v / 2 ^ i.val) % 2 = 1)) = v
  | 0, v, hv => by simp [bitsToNat]; omega
  | L + 1, v, hv => by
    have hv' : v / 2 < 2 ^ L := by rw [Nat.pow_succ] at hv; omega
    have ih := bitsToNat_of_val (L := L) hv'
    have hshift : (fun i : Fin L => decide ((v / 2 ^ (i.val + 1)) % 2 = 1)) =
        (fun i : Fin L => decide (((v / 2) / 2 ^ i.val) % 2 = 1)) := by
      funext i; congr 2; rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
    simp only [bitsToNat, Nat.pow_zero, Nat.div_one, hshift, ih]
    have hmod : v % 2 = 0 ∨ v % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

/-- Extracts bit `i` of `bitsToNat b`. -/
theorem bit_of_bitsToNat : ∀ {L : Nat} (b : Fin L → Bool) (i : Fin L),
    decide ((bitsToNat b / 2 ^ i.val) % 2 = 1) = b i
  | 0, _, i => Fin.elim0 i
  | L + 1, b, ⟨0, _⟩ => by
    simp only [bitsToNat, Nat.pow_zero, Nat.div_one]
    cases hb : b ⟨0, Nat.zero_lt_succ L⟩ <;> simp <;> omega
  | L + 1, b, ⟨k + 1, hk⟩ => by
    have ih := bit_of_bitsToNat (fun j : Fin L => b ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
      ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    have hdiv : bitsToNat b / 2 =
        bitsToNat (fun j : Fin L => b ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by
      simp only [bitsToNat]; cases b ⟨0, Nat.zero_lt_succ L⟩ <;> simp <;> omega
    rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul, hdiv]
    exact ih

/-- State-folding semantics for a 1-tape left-to-right pass over `L` bits. -/
def scan1Fold {S : Type} (step : S → Bool → S × Bool) :
    ∀ {L : Nat}, S → (Fin L → Bool) → S × (Fin L → Bool)
  | 0, st, _ => (st, Fin.elim0)
  | L + 1, st, bits =>
    let (st₁, b₀) := step st (bits ⟨0, Nat.zero_lt_succ L⟩)
    let (st₂, rest) := scan1Fold step st₁ (fun i : Fin L => bits ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    (st₂, fun i => match i with
      | ⟨0, _⟩ => b₀
      | ⟨k + 1, hk⟩ => rest ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

/-- Generic 1-tape single-pass scan-right-and-rewind `DTM`. -/
def dtmScan1 {S : Type} (init : S) (step : S → Bool → S × Bool)
    (onBlank : S → S × Option Bool) (out : S → Bool) : DTM (Option (Bool × S)) 1 where
  start := none
  delta q _ syms := match q with
    | none => .cont (some (true, init)) .stay (fun _ => (syms 0, .right))
    | some (true, st) => match syms 0 with
      | .blank =>
        let (st', ob) := onBlank st
        .cont (some (false, st')) .stay (fun _ => (match ob with | some b => boolToSym b | none => .blank, .left))
      | s =>
        let (st', b') := step st (symToBool s)
        .cont (some (true, st')) .stay (fun _ => (boolToSym b', .right))
    | some (false, st) => match syms 0 with
      | .bos => .halt (out st)
      | s => .cont (some (false, st)) .stay (fun _ => (s, .left))

private def mkState1 (ih pos : Nat) (tape : Nat → TapeSym) : TMState 1 :=
  { inHead := ih, workHead := fun _ => pos, workTape := fun _ => tape }

private def mkState2 (ih pos : Nat) (t0 t1 : Nat → TapeSym) : TMState 2 :=
  { inHead := ih, workHead := fun _ => pos, workTape := fun j => if j.val = 0 then t0 else t1 }

private theorem dtmScan1_rewind {S : Type} (init : S) (step : S → Bool → S × Bool)
    (onBlank : S → S × Option Bool) (out : S → Bool) (w : List Bool) (Sp : Nat) (st : S)
    (ih : Nat) (tape : Nat → TapeSym) (ht0 : tape 0 = .bos) :
    ∀ pos, pos ≤ Sp → (∀ p, 0 < p → p ≤ pos → tape p ≠ .bos) →
      (dtmScan1 init step onBlank out).Exec w Sp pos
        ((mkState1 ih pos tape).withState (some (false, st)))
        ((mkState1 ih 0 tape).withState (some (false, st)))
        (out st) := by
  intro pos
  induction pos with
  | zero =>
    intro hle _
    exact .halt (fun _ => hle) (by simp [dtmScan1, mkState1, TMState.withState, ht0])
  | succ p ihp =>
    intro hle hne
    have hnb : tape (p + 1) ≠ .bos := hne (p + 1) (Nat.zero_lt_succ p) (Nat.le_refl _)
    have hδ : (dtmScan1 init step onBlank out).delta (some (false, st)) (readInput w ih)
        (fun _ => tape (p + 1)) = .cont (some (false, st)) .stay (fun _ => (tape (p + 1), .left)) := by
      dsimp only [dtmScan1]
      cases ht : tape (p + 1) with
      | bos => exact absurd ht hnb
      | blank => rfl
      | b0 => rfl
      | b1 => rfl
    refine .step (fun _ => hle) hδ ?_
    have hnext : applyStep w ((mkState1 ih (p + 1) tape).withState (some (false, st)))
        (some (false, st)) .stay (fun _ => (tape (p + 1), .left)) =
        (mkState1 ih p tape).withState (some (false, st)) := by
      simp only [applyStep, mkState1, TMState.withState, moveInHead, moveWorkHead, Nat.add_sub_cancel]
      congr 1; funext j q; simp only [writeCell]
      by_cases hq : q = p + 1 <;> simp [hq]
    rw [hnext]
    exact ihp (by omega) (fun q hq1 hq2 => hne q hq1 (by omega))

private theorem dtmScan1_loop {S : Type} (init : S) (step : S → Bool → S × Bool)
    (onBlank : S → S × Option Bool) (out : S → Bool) (w : List Bool) (Sp ih : Nat) :
    ∀ (rem off : Nat) (st : S) (tape : Nat → TapeSym) (bits : Fin rem → Bool),
      off + rem + 1 ≤ Sp →
      tape 0 = .bos →
      (∀ p, 0 < p → p ≤ off → tape p ≠ .bos) →
      (∀ i : Fin rem, tape (off + 1 + i.val) = boolToSym (bits i)) →
      (∀ p, off + rem < p → tape p = .blank) →
      let (st₁, bits') := scan1Fold step st bits
      let (st₂, ob) := onBlank st₁
      let tape' : Nat → TapeSym := fun p =>
        if h1 : off + 1 ≤ p ∧ p ≤ off + rem then
          boolToSym (bits' ⟨p - (off + 1), by omega⟩)
        else if p = off + rem + 1 then
          match ob with | some b => boolToSym b | none => .blank
        else tape p
      (dtmScan1 init step onBlank out).Exec w Sp (2 * rem + off + 1)
        ((mkState1 ih (off + 1) tape).withState (some (true, st)))
        ((mkState1 ih 0 tape').withState (some (false, st₂)))
        (out st₂) := by
  intro rem
  induction rem with
  | zero =>
    intro off st tape bits hSp ht0 hne _ hblk
    simp only [scan1Fold, Nat.add_zero, Nat.mul_zero, Nat.zero_add]
    have hb : tape (off + 1) = .blank := hblk (off + 1) (by omega)
    refine .step (fun _ => hSp) (by simp only [dtmScan1, mkState1, TMState.withState, hb]; rfl) ?_
    let (st₂, ob) := onBlank st
    let tape' : Nat → TapeSym := fun p =>
      if _ : off + 1 ≤ p ∧ p ≤ off then boolToSym (Fin.elim0 (α := Bool) ⟨p - (off + 1), by omega⟩)
      else if p = off + 1 then match ob with | some b => boolToSym b | none => .blank
      else tape p
    have hstep : applyStep w
        ((mkState1 ih (off + 1) tape).withState (some (true, st)))
        (some (false, st₂)) .stay
        (fun _ => (match ob with | some b => boolToSym b | none => .blank, .left)) =
        (mkState1 ih off tape').withState (some (false, st₂)) := by
      simp only [applyStep, mkState1, TMState.withState, moveInHead, moveWorkHead, Nat.add_sub_cancel]
      congr 1; funext j p
      have hnot : ¬(off + 1 ≤ p ∧ p ≤ off) := by omega
      simp only [writeCell, tape', hnot, ↓reduceDIte]
    rw [hstep]
    have ht0' : tape' 0 = .bos := by
      simp [tape', ht0]
    have hne' : ∀ p, 0 < p → p ≤ off → tape' p ≠ .bos := fun p hp1 hp2 => by
      have hnot : ¬(off + 1 ≤ p ∧ p ≤ off) := by omega
      have hnep : p ≠ off + 1 := by omega
      simp [tape', hnot, hnep, hne p hp1 hp2]
    exact dtmScan1_rewind init step onBlank out w Sp st₂ ih tape' ht0' off (by omega) hne'
  | succ r ihr =>
    intro off st tape bits hSp ht0 hne hbits hblk
    have h0 : tape (off + 1) = boolToSym (bits ⟨0, Nat.zero_lt_succ r⟩) := by
      simpa using hbits ⟨0, Nat.zero_lt_succ r⟩
    have hδ : (dtmScan1 init step onBlank out).delta (some (true, st)) (readInput w ih)
        (fun _ => tape (off + 1)) =
        .cont (some (true, (step st (bits ⟨0, Nat.zero_lt_succ r⟩)).1)) .stay
          (fun _ => (boolToSym (step st (bits ⟨0, Nat.zero_lt_succ r⟩)).2, .right)) := by
      rw [h0]; cases bits ⟨0, Nat.zero_lt_succ r⟩ <;> rfl
    rw [show 2 * (r + 1) + off + 1 = (2 * r + (off + 1) + 1) + 1 by omega]
    refine .step (fun _ => show off + 1 ≤ Sp by omega) hδ ?_
    let res0 := step st (bits ⟨0, Nat.zero_lt_succ r⟩)
    let tape1 : Nat → TapeSym := writeCell tape (off + 1) (boolToSym res0.2)
    have hstep : applyStep w
        ((mkState1 ih (off + 1) tape).withState (some (true, st)))
        (some (true, res0.1)) .stay (fun _ => (boolToSym res0.2, .right)) =
        (mkState1 ih (off + 1 + 1) tape1).withState (some (true, res0.1)) := rfl
    rw [hstep]
    have hrec := ihr (off + 1) res0.1 tape1
      (fun i : Fin r => bits ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (by omega)
      (by simp [tape1, writeCell, ht0])
      (fun p hp1 hp2 => by
        simp only [tape1, writeCell]
        by_cases hp : p = off + 1
        · subst hp; simp [(boolToSym_ne _).1]
        · simp [hp]; exact hne p hp1 (by omega))
      (fun i => by
        have hne1 : off + 1 + 1 + i.val ≠ off + 1 := by omega
        simp only [tape1, writeCell, hne1, ↓reduceIte]
        have hi := hbits ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        rwa [show off + 1 + (i.val + 1) = off + 1 + 1 + i.val by omega] at hi)
      (fun p hp => by
        have hne1 : p ≠ off + 1 := by omega
        simp only [tape1, writeCell, hne1, ↓reduceIte]
        exact hblk p (by omega))
    have htape_eq : (fun p =>
        if h1 : off + 1 + 1 ≤ p ∧ p ≤ off + 1 + r then
          boolToSym ((scan1Fold step res0.1 (fun i : Fin r => bits ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)).2
            ⟨p - (off + 1 + 1), by omega⟩)
        else if p = off + 1 + r + 1 then
          match (onBlank (scan1Fold step res0.1 (fun i : Fin r => bits ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)).1).2 with
          | some b => boolToSym b | none => .blank
        else tape1 p) =
      (fun p =>
        if h1 : off + 1 ≤ p ∧ p ≤ off + (r + 1) then
          boolToSym ((scan1Fold step st bits).2 ⟨p - (off + 1), by omega⟩)
        else if p = off + (r + 1) + 1 then
          match (onBlank (scan1Fold step st bits).1).2 with
          | some b => boolToSym b | none => .blank
        else tape p) := by
      funext p
      by_cases hp0 : p = off + 1
      · subst hp0
        have h1 : ¬(off + 1 + 1 ≤ off + 1 ∧ off + 1 ≤ off + 1 + r) := by omega
        have h2 : off + 1 ≠ off + 1 + r + 1 := by omega
        have h3 : off + 1 ≤ off + 1 ∧ off + 1 ≤ off + (r + 1) := by omega
        rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h3)]
        simp only [h2, ↓reduceIte, tape1, writeCell]
        have hfin : (⟨off + 1 - (off + 1), by omega⟩ : Fin (r + 1)) = ⟨0, Nat.zero_lt_succ r⟩ :=
          Fin.ext (Nat.sub_self _)
        rw [hfin]; rfl
      · by_cases hmid : off + 1 + 1 ≤ p ∧ p ≤ off + 1 + r
        · have h3 : off + 1 ≤ p ∧ p ≤ off + (r + 1) := by omega
          rw [dite_eq_left_of_eq_true (eq_true hmid), dite_eq_left_of_eq_true (eq_true h3)]
          have hfin : (⟨p - (off + 1), by omega⟩ : Fin (r + 1)) =
              ⟨(p - (off + 1 + 1)) + 1, by omega⟩ :=
            Fin.ext (show p - (off + 1) = (p - (off + 1 + 1)) + 1 by omega)
          rw [hfin]; rfl
        · have h3 : ¬(off + 1 ≤ p ∧ p ≤ off + (r + 1)) := by omega
          rw [dite_eq_right_of_eq_false (eq_false hmid), dite_eq_right_of_eq_false (eq_false h3)]
          simp only [show off + 1 + r + 1 = off + (r + 1) + 1 by omega,
            scan1Fold, res0, tape1, writeCell, hp0, ↓reduceIte]
    simpa only [scan1Fold, res0, htape_eq] using hrec

/-- Main correctness theorem for `dtmScan1` when `onBlank` preserves length (`ob = none`). -/
theorem dtmScan1_runs_same {S : Type} (init : S) (step : S → Bool → S × Bool)
    (out : S → Bool) (w : List Bool) (Sp L : Nat) (s : TMState 1) (bits : Fin L → Bool)
    (hSp : L + 1 ≤ Sp) (hh : s.workHead 0 = 0) (ht : TapeBits (s.workTape 0) L bits) :
    let (st₁, bits') := scan1Fold step init bits
    ∃ tape', TapeBits tape' L bits' ∧
      dtmRuns (dtmScan1 init step (fun st => (st, none)) out) w Sp (2 * L + 2) s
        { inHead := s.inHead, workHead := fun _ => 0, workTape := fun _ => tape' } (out st₁) := by
  have hloop := dtmScan1_loop init step (fun st => (st, none)) out w Sp s.inHead L 0 init
    (s.workTape 0) bits (by omega) ht.1 (fun p hp1 hp2 => by omega)
    (fun i => by simpa [Nat.zero_add, Nat.add_comm] using ht.2.1 i)
    (fun p hp => ht.2.2 p (by omega))
  dsimp only at hloop ⊢
  let res := scan1Fold step init bits
  let tape' : Nat → TapeSym := fun p =>
    if h1 : 1 ≤ p ∧ p ≤ L then boolToSym (res.2 ⟨p - 1, by omega⟩)
    else if p = L + 1 then .blank
    else s.workTape 0 p
  refine ⟨tape', ⟨by simp [tape', ht.1], fun i => ?_, fun p hp => ?_⟩, some (false, res.1), ?_⟩
  · have h1 : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ L := by omega
    dsimp only [tape']; rw [dite_eq_left_of_eq_true (eq_true h1)]; rfl
  · have h1 : ¬(1 ≤ p ∧ p ≤ L) := by omega
    dsimp only [tape']; rw [dite_eq_right_of_eq_false (eq_false h1)]
    by_cases hp1 : p = L + 1 <;> simp [hp1, ht.2.2 p hp]
  · rw [show 2 * L + 2 = (2 * L + 0 + 1) + 1 by omega]
    have hS0 : ∀ j : Fin 1, s.workHead j ≤ Sp := fun j => by
      match j with | ⟨0, _⟩ => exact Nat.le_trans (Nat.le_of_eq hh) (Nat.zero_le _)
    refine .step hS0 (by simp only [dtmScan1, TMState.withState]; rfl) ?_
    have hstep : applyStep w (s.withState (dtmScan1 init step (fun st => (st, none)) out).start)
        (some (true, init)) .stay (fun _ => (s.workTape 0 (s.workHead 0), .right)) =
        (mkState1 s.inHead 1 (s.workTape 0)).withState (some (true, init)) := by
      simp only [applyStep, mkState1, TMState.withState, moveInHead, moveWorkHead]
      congr 1
      · funext j; match j with | ⟨0, _⟩ => exact congrArg (· + 1) hh
      · funext j p; match j with
        | ⟨0, _⟩ =>
          change writeCell (s.workTape 0) (s.workHead 0) (s.workTape 0 (s.workHead 0)) p = s.workTape 0 p
          simp only [writeCell]; by_cases hp : p = s.workHead 0 <;> simp [hp]
    rw [hstep]
    simpa [res, tape', mkState1] using hloop

/-- Correctness of `dtmScan1` when `onBlank` optionally appends a bit (`ob = some b`). -/
theorem dtmScan1_runs_ext {S : Type} (init : S) (step : S → Bool → S × Bool)
    (onBlank : S → S × Option Bool) (out : S → Bool) (w : List Bool) (Sp L : Nat) (s : TMState 1)
    (bits : Fin L → Bool) (hSp : L + 1 ≤ Sp) (hh : s.workHead 0 = 0)
    (ht : TapeBits (s.workTape 0) L bits) :
    let (st₁, bits') := scan1Fold step init bits
    let (st₂, ob) := onBlank st₁
    ∃ tape',
      (match ob with
       | none => TapeBits tape' L bits'
       | some b => TapeBits tape' (L + 1) (fun i =>
           if hi : i.val < L then bits' ⟨i.val, hi⟩ else b)) ∧
      dtmRuns (dtmScan1 init step onBlank out) w Sp (2 * L + 2) s
        { inHead := s.inHead, workHead := fun _ => 0, workTape := fun _ => tape' } (out st₂) := by
  have hloop := dtmScan1_loop init step onBlank out w Sp s.inHead L 0 init
    (s.workTape 0) bits (by omega) ht.1 (fun p hp1 hp2 => by omega)
    (fun i => by simpa [Nat.zero_add, Nat.add_comm] using ht.2.1 i)
    (fun p hp => ht.2.2 p (by omega))
  dsimp only at hloop ⊢
  let res := scan1Fold step init bits
  let obRes := onBlank res.1
  let tape' : Nat → TapeSym := fun p =>
    if h1 : 1 ≤ p ∧ p ≤ L then boolToSym (res.2 ⟨p - 1, by omega⟩)
    else if p = L + 1 then match obRes.2 with | some b => boolToSym b | none => .blank
    else s.workTape 0 p
  refine ⟨tape', ?_, some (false, obRes.1), ?_⟩
  · cases hob : obRes.2 with
    | none =>
      refine ⟨by simp [tape', ht.1], fun i => ?_, fun p hp => ?_⟩
      · have h1 : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ L := by omega
        dsimp only [tape']; rw [dite_eq_left_of_eq_true (eq_true h1)]; rfl
      · have h1 : ¬(1 ≤ p ∧ p ≤ L) := by omega
        dsimp only [tape']; rw [dite_eq_right_of_eq_false (eq_false h1)]
        by_cases hp1 : p = L + 1 <;> simp [hp1, hob, ht.2.2 p hp]
    | some b =>
      refine ⟨by simp [tape', ht.1], fun i => ?_, fun p hp => ?_⟩
      · by_cases hi : i.val < L
        · have h1 : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ L := by omega
          dsimp only [tape']
          rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true hi)]; rfl
        · have heq : i.val = L := by omega
          have h1 : ¬(1 ≤ i.val + 1 ∧ i.val + 1 ≤ L) := by omega
          dsimp only [tape']
          rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false hi)]
          simp [heq, hob]
      · have h1 : ¬(1 ≤ p ∧ p ≤ L) := by omega
        have h2 : p ≠ L + 1 := by omega
        dsimp only [tape']; rw [dite_eq_right_of_eq_false (eq_false h1)]
        simp [h2, ht.2.2 p (by omega)]
  · rw [show 2 * L + 2 = (2 * L + 0 + 1) + 1 by omega]
    have hS0 : ∀ j : Fin 1, s.workHead j ≤ Sp := fun j => by
      match j with | ⟨0, _⟩ => exact Nat.le_trans (Nat.le_of_eq hh) (Nat.zero_le _)
    refine .step hS0 (by simp only [dtmScan1, TMState.withState]; rfl) ?_
    have hstep : applyStep w (s.withState (dtmScan1 init step onBlank out).start)
        (some (true, init)) .stay (fun _ => (s.workTape 0 (s.workHead 0), .right)) =
        (mkState1 s.inHead 1 (s.workTape 0)).withState (some (true, init)) := by
      simp only [applyStep, mkState1, TMState.withState, moveInHead, moveWorkHead]
      congr 1
      · funext j; match j with | ⟨0, _⟩ => exact congrArg (· + 1) hh
      · funext j p; match j with
        | ⟨0, _⟩ =>
          change writeCell (s.workTape 0) (s.workHead 0) (s.workTape 0 (s.workHead 0)) p = s.workTape 0 p
          simp only [writeCell]; by_cases hp : p = s.workHead 0 <;> simp [hp]
    rw [hstep]
    simpa [res, obRes, tape', mkState1] using hloop

/-- State-folding semantics for a 2-tape lockstep pass over `L` bits (tape `0` read-only). -/
def scan2Fold {S : Type} (step : S → Bool → Bool → S × Bool) :
    ∀ {L : Nat}, S → (Fin L → Bool) → (Fin L → Bool) → S × (Fin L → Bool)
  | 0, st, _, _ => (st, Fin.elim0)
  | L + 1, st, b0, b1 =>
    let (st₁, out₀) := step st (b0 ⟨0, Nat.zero_lt_succ L⟩) (b1 ⟨0, Nat.zero_lt_succ L⟩)
    let (st₂, rest) := scan2Fold step st₁
      (fun i : Fin L => b0 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun i : Fin L => b1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    (st₂, fun i => match i with
      | ⟨0, _⟩ => out₀
      | ⟨k + 1, hk⟩ => rest ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

/-- Generic 2-tape lockstep scan-right-and-rewind `DTM` (tape `0` preserved, tape `1` updated). -/
def dtmScan2 {S : Type} (init : S) (step : S → Bool → Bool → S × Bool) (out : S → Bool) :
    DTM (Option (Bool × S)) 2 where
  start := none
  delta q _ syms := match q with
    | none => .cont (some (true, init)) .stay (fun j => (syms j, .right))
    | some (true, st) => match syms 0 with
      | .blank => .cont (some (false, st)) .stay (fun j => (syms j, .left))
      | s0 =>
        let (st', b1') := step st (symToBool s0) (symToBool (syms 1))
        .cont (some (true, st')) .stay (fun j => if j.val = 0 then (s0, .right) else (boolToSym b1', .right))
    | some (false, st) => match syms 0 with
      | .bos => .halt (out st)
      | _ => .cont (some (false, st)) .stay (fun j => (syms j, .left))

private theorem dtmScan2_rewind {S : Type} (init : S) (step : S → Bool → Bool → S × Bool)
    (out : S → Bool) (w : List Bool) (Sp : Nat) (st : S) (ih : Nat) (t0 t1 : Nat → TapeSym)
    (ht0 : t0 0 = .bos) :
    ∀ pos, pos ≤ Sp → (∀ p, 0 < p → p ≤ pos → t0 p ≠ .bos) →
      (dtmScan2 init step out).Exec w Sp pos
        ((mkState2 ih pos t0 t1).withState (some (false, st)))
        ((mkState2 ih 0 t0 t1).withState (some (false, st)))
        (out st) := by
  intro pos
  induction pos with
  | zero =>
    intro hle _
    exact .halt (fun _ => hle) (by simp [dtmScan2, mkState2, TMState.withState, ht0])
  | succ p ihp =>
    intro hle hne
    have hnb : t0 (p + 1) ≠ .bos := hne (p + 1) (Nat.zero_lt_succ p) (Nat.le_refl _)
    have hδ : (dtmScan2 init step out).delta (some (false, st)) (readInput w ih)
        (fun j => (if j.val = 0 then t0 else t1) (p + 1)) =
        .cont (some (false, st)) .stay (fun j => ((if j.val = 0 then t0 else t1) (p + 1), .left)) := by
      cases ht : t0 (p + 1) with
      | bos => exact absurd ht hnb
      | blank => simp [dtmScan2, ht]
      | b0 => simp [dtmScan2, ht]
      | b1 => simp [dtmScan2, ht]
    refine .step (fun _ => hle) hδ ?_
    have hnext : applyStep w
        ((mkState2 ih (p + 1) t0 t1).withState (some (false, st)))
        (some (false, st)) .stay (fun j => ((if j.val = 0 then t0 else t1) (p + 1), .left)) =
        (mkState2 ih p t0 t1).withState (some (false, st)) := by
      simp only [applyStep, mkState2, TMState.withState, moveInHead, moveWorkHead, Nat.add_sub_cancel]
      congr 1; funext j q; simp only [writeCell]
      by_cases hq : q = p + 1 <;> simp [hq]
    rw [hnext]; exact ihp (by omega) (fun q hq1 hq2 => hne q hq1 (by omega))

private theorem dtmScan2_loop {S : Type} (init : S) (step : S → Bool → Bool → S × Bool)
    (out : S → Bool) (w : List Bool) (Sp ih : Nat) :
    ∀ (rem off : Nat) (st : S) (t0 t1 : Nat → TapeSym) (b0 b1 : Fin rem → Bool),
      off + rem + 1 ≤ Sp →
      t0 0 = .bos →
      (∀ p, 0 < p → p ≤ off → t0 p ≠ .bos) →
      (∀ i : Fin rem, t0 (off + 1 + i.val) = boolToSym (b0 i)) →
      (∀ p, off + rem < p → t0 p = .blank) →
      (∀ i : Fin rem, symToBool (t1 (off + 1 + i.val)) = b1 i) →
      let (st₁, b1') := scan2Fold step st b0 b1
      let t1' : Nat → TapeSym := fun p =>
        if h1 : off + 1 ≤ p ∧ p ≤ off + rem then boolToSym (b1' ⟨p - (off + 1), by omega⟩)
        else t1 p
      (dtmScan2 init step out).Exec w Sp (2 * rem + off + 1)
        ((mkState2 ih (off + 1) t0 t1).withState (some (true, st)))
        ((mkState2 ih 0 t0 t1').withState (some (false, st₁)))
        (out st₁) := by
  intro rem
  induction rem with
  | zero =>
    intro off st t0 t1 b0 b1 hSp ht0 hne _ hblk _
    simp only [scan2Fold, Nat.add_zero, Nat.mul_zero, Nat.zero_add]
    have hb : t0 (off + 1) = .blank := hblk (off + 1) (by omega)
    refine .step (fun _ => hSp)
      (by simp only [dtmScan2, mkState2, TMState.withState, Fin.val_zero, ↓reduceIte, hb]; rfl) ?_
    have hstep : applyStep w
        ((mkState2 ih (off + 1) t0 t1).withState (some (true, st)))
        (some (false, st)) .stay (fun j => ((if j.val = 0 then t0 else t1) (off + 1), .left)) =
        (mkState2 ih off t0 t1).withState (some (false, st)) := by
      simp only [applyStep, mkState2, TMState.withState, moveInHead, moveWorkHead, Nat.add_sub_cancel]
      congr 1; funext j q; simp only [writeCell]
      by_cases hq : q = off + 1 <;> simp [hq]
    rw [hstep]
    have ht1eq :
        (fun p => if _ : off + 1 ≤ p ∧ p ≤ off then
          boolToSym (Fin.elim0 ⟨p - (off + 1), by omega⟩) else t1 p) = t1 := by
      funext p; split
      · omega
      · rfl
    rw [ht1eq]
    exact dtmScan2_rewind init step out w Sp st ih t0 t1 ht0 off (by omega) hne
  | succ r ihr =>
    intro off st t0 t1 b0 b1 hSp ht0 hne hb0 hblk hb1
    have h0 : t0 (off + 1) = boolToSym (b0 ⟨0, Nat.zero_lt_succ r⟩) := by
      simpa using hb0 ⟨0, Nat.zero_lt_succ r⟩
    have h1 : symToBool (t1 (off + 1)) = b1 ⟨0, Nat.zero_lt_succ r⟩ := by
      simpa using hb1 ⟨0, Nat.zero_lt_succ r⟩
    let res0 := step st (b0 ⟨0, Nat.zero_lt_succ r⟩) (b1 ⟨0, Nat.zero_lt_succ r⟩)
    have hδ : (dtmScan2 init step out).delta (some (true, st)) (readInput w ih)
        (fun j => (if j.val = 0 then t0 else t1) (off + 1)) =
        .cont (some (true, res0.1)) .stay
          (fun j => if j.val = 0 then (t0 (off + 1), .right) else (boolToSym res0.2, .right)) := by
      simp only [dtmScan2, Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero, res0]
      rw [h0, h1]; cases b0 ⟨0, Nat.zero_lt_succ r⟩ <;> rfl
    rw [show 2 * (r + 1) + off + 1 = (2 * r + (off + 1) + 1) + 1 by omega]
    refine .step (fun _ => show off + 1 ≤ Sp by omega) hδ ?_
    let t1Next : Nat → TapeSym := writeCell t1 (off + 1) (boolToSym res0.2)
    have hstep : applyStep w
        ((mkState2 ih (off + 1) t0 t1).withState (some (true, st)))
        (some (true, res0.1)) .stay
        (fun j => if j.val = 0 then (t0 (off + 1), .right) else (boolToSym res0.2, .right)) =
        (mkState2 ih (off + 1 + 1) t0 t1Next).withState (some (true, res0.1)) := by
      simp only [applyStep, mkState2, TMState.withState, moveInHead, moveWorkHead]
      congr 1
      · funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      · funext j p
        match j with
        | ⟨0, _⟩ =>
          simp only [↓reduceIte, writeCell]
          by_cases hp : p = off + 1 <;> simp [hp]
        | ⟨1, _⟩ =>
          change writeCell t1 (off + 1) (boolToSym res0.2) p = t1Next p
          rfl
    rw [hstep]
    have hrec := ihr (off + 1) res0.1 t0 t1Next
      (fun i : Fin r => b0 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun i : Fin r => b1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (by omega) ht0
      (fun p hp1 hp2 => by
        by_cases hp : p = off + 1
        · subst hp; rw [h0]; exact (boolToSym_ne _).1
        · exact hne p hp1 (by omega))
      (fun i => by
        have hi := hb0 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        rwa [show off + 1 + (i.val + 1) = off + 1 + 1 + i.val by omega] at hi)
      (fun p hp => hblk p (by omega))
      (fun i => by
        have hne1 : off + 1 + 1 + i.val ≠ off + 1 := by omega
        simp only [t1Next, writeCell, hne1, ↓reduceIte]
        have hi := hb1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        rwa [show off + 1 + (i.val + 1) = off + 1 + 1 + i.val by omega] at hi)
    have ht1_eq : (fun p =>
        if h1 : off + 1 + 1 ≤ p ∧ p ≤ off + 1 + r then
          boolToSym ((scan2Fold step res0.1
            (fun i : Fin r => b0 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
            (fun i : Fin r => b1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)).2 ⟨p - (off + 1 + 1), by omega⟩)
        else t1Next p) =
      (fun p =>
        if h1 : off + 1 ≤ p ∧ p ≤ off + (r + 1) then
          boolToSym ((scan2Fold step st b0 b1).2 ⟨p - (off + 1), by omega⟩)
        else t1 p) := by
      funext p
      by_cases hp0 : p = off + 1
      · subst hp0
        have h1' : ¬(off + 1 + 1 ≤ off + 1 ∧ off + 1 ≤ off + 1 + r) := by omega
        have h3 : off + 1 ≤ off + 1 ∧ off + 1 ≤ off + (r + 1) := by omega
        rw [dite_eq_right_of_eq_false (eq_false h1'), dite_eq_left_of_eq_true (eq_true h3)]
        simp only [t1Next, writeCell, ↓reduceIte]
        have hfin : (⟨off + 1 - (off + 1), by omega⟩ : Fin (r + 1)) = ⟨0, Nat.zero_lt_succ r⟩ :=
          Fin.ext (Nat.sub_self _)
        rw [hfin]; rfl
      · by_cases hmid : off + 1 + 1 ≤ p ∧ p ≤ off + 1 + r
        · have h3 : off + 1 ≤ p ∧ p ≤ off + (r + 1) := by omega
          rw [dite_eq_left_of_eq_true (eq_true hmid), dite_eq_left_of_eq_true (eq_true h3)]
          have hfin : (⟨p - (off + 1), by omega⟩ : Fin (r + 1)) =
              ⟨(p - (off + 1 + 1)) + 1, by omega⟩ :=
            Fin.ext (show p - (off + 1) = (p - (off + 1 + 1)) + 1 by omega)
          rw [hfin]; rfl
        · have h3 : ¬(off + 1 ≤ p ∧ p ≤ off + (r + 1)) := by omega
          rw [dite_eq_right_of_eq_false (eq_false hmid), dite_eq_right_of_eq_false (eq_false h3)]
          simp only [t1Next, writeCell, hp0, ↓reduceIte]
    simpa only [scan2Fold, res0, ht1_eq] using hrec

/-- Main correctness theorem for `dtmScan2`: preserves tape `0`, updates tape `1` to `b1'`. -/
theorem dtmScan2_runs {S : Type} (init : S) (step : S → Bool → Bool → S × Bool)
    (out : S → Bool) (w : List Bool) (Sp L : Nat) (s : TMState 2)
    (b0 b1 : Fin L → Bool) (hSp : L + 1 ≤ Sp) (hh0 : s.workHead 0 = 0) (hh1 : s.workHead 1 = 0)
    (ht0 : TapeBits (s.workTape 0) L b0)
    (ht1_0 : s.workTape 1 0 = .bos)
    (ht1_b : ∀ i : Fin L, symToBool (s.workTape 1 (i.val + 1)) = b1 i)
    (ht1_blk : ∀ p, L < p → s.workTape 1 p = .blank) :
    let (st₁, b1') := scan2Fold step init b0 b1
    ∃ t1', TapeBits t1' L b1' ∧
      dtmRuns (dtmScan2 init step out) w Sp (2 * L + 2) s
        { inHead := s.inHead, workHead := fun _ => 0,
          workTape := fun j => if j.val = 0 then s.workTape 0 else t1' } (out st₁) := by
  have hloop := dtmScan2_loop init step out w Sp s.inHead L 0 init
    (s.workTape 0) (s.workTape 1) b0 b1 (by omega) ht0.1 (fun p hp1 hp2 => by omega)
    (fun i => by simpa [Nat.zero_add, Nat.add_comm] using ht0.2.1 i)
    (fun p hp => ht0.2.2 p (by omega))
    (fun i => by simpa [Nat.zero_add, Nat.add_comm] using ht1_b i)
  dsimp only at hloop ⊢
  let res := scan2Fold step init b0 b1
  let t1' : Nat → TapeSym := fun p =>
    if h1 : 1 ≤ p ∧ p ≤ L then boolToSym (res.2 ⟨p - 1, by omega⟩) else s.workTape 1 p
  refine ⟨t1', ⟨by simp [t1', ht1_0], fun i => ?_, fun p hp => ?_⟩, some (false, res.1), ?_⟩
  · have h1 : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ L := by omega
    dsimp only [t1']; rw [dite_eq_left_of_eq_true (eq_true h1)]; rfl
  · have h1 : ¬(1 ≤ p ∧ p ≤ L) := by omega
    dsimp only [t1']; rw [dite_eq_right_of_eq_false (eq_false h1)]; exact ht1_blk p hp
  · rw [show 2 * L + 2 = (2 * L + 0 + 1) + 1 by omega]
    have hS0 : ∀ j : Fin 2, s.workHead j ≤ Sp := fun j => by
      match j with
      | ⟨0, _⟩ => exact Nat.le_trans (Nat.le_of_eq hh0) (Nat.zero_le _)
      | ⟨1, _⟩ => exact Nat.le_trans (Nat.le_of_eq hh1) (Nat.zero_le _)
    refine .step hS0 (by simp only [dtmScan2, TMState.withState]; rfl) ?_
    have hstep : applyStep w (s.withState (dtmScan2 init step out).start) (some (true, init)) .stay
        (fun j => (s.workTape j (s.workHead j), .right)) =
        (mkState2 s.inHead 1 (s.workTape 0) (s.workTape 1)).withState (some (true, init)) := by
      simp only [applyStep, mkState2, TMState.withState, moveInHead, moveWorkHead]
      congr 1
      · funext j; match j with
        | ⟨0, _⟩ => exact congrArg (· + 1) hh0
        | ⟨1, _⟩ => exact congrArg (· + 1) hh1
      · funext j p; match j with
        | ⟨0, _⟩ =>
          change writeCell (s.workTape 0) (s.workHead 0) (s.workTape 0 (s.workHead 0)) p = s.workTape 0 p
          simp only [writeCell]; by_cases hp : p = s.workHead 0 <;> simp [hp]
        | ⟨1, _⟩ =>
          change writeCell (s.workTape 1) (s.workHead 1) (s.workTape 1 (s.workHead 1)) p = s.workTape 1 p
          simp only [writeCell]; by_cases hp : p = s.workHead 1 <;> simp [hp]
    rw [hstep]
    simpa [res, t1', mkState2] using hloop

/-! ### Section 2.2: Lifted Binary Arithmetic, Length, Input-Bit, & Tuple Gadgets -/

/-- `bitsToNat` is injective on `Fin L → Bool`. -/
theorem bitsToNat_injective {L : Nat} {b0 b1 : Fin L → Bool}
    (h : bitsToNat b0 = bitsToNat b1) : b0 = b1 :=
  funext fun i => by rw [← bit_of_bitsToNat b0 i, h, bit_of_bitsToNat b1 i]

/-- Runs `M` then cleanup `C`, returning `M`'s Boolean output. -/
def dtmSaveOut {QM QC : Type} {t : Nat} (M : DTM QM t) (C : DTM QC t) :=
  dtmIte M (dtmSeq C (dtmConst t true)) (dtmSeq C (dtmConst t false))

/-- Semantics of `dtmSaveOut`. -/
theorem dtmRuns_saveOut {QM QC : Type} {t : Nat} {M : DTM QM t} {C : DTM QC t}
    {w : List Bool} {S kM kC : Nat} {s₁ s₂ s₃ : TMState t} {bM bC : Bool}
    (hS : ∀ j, s₃.workHead j ≤ S)
    (hM : dtmRuns M w S kM s₁ s₂ bM) (hC : dtmRuns C w S kC s₂ s₃ bC) :
    dtmRuns (dtmSaveOut M C) w S (kM + 1 + (kC + 1 + 0)) s₁ s₃ bM := by
  refine dtmRuns_ite hM ?_
  cases bM with
  | true => exact dtmRuns_seq hC (dtmRuns_const true w S s₃ hS)
  | false => exact dtmRuns_seq hC (dtmRuns_const false w S s₃ hS)

/-- Runs `M` then cleanup `C` under two-sided `ntmComputes`, returning `M`'s output. -/
def ntmSaveOut {QM QC : Type} {t : Nat} (M : NTM QM t) (C : NTM QC t) :=
  ntmIte M (ntmSeq C (dtmConst t true).toNTM) (ntmSeq C (dtmConst t false).toNTM)

/-- Semantics of `ntmSaveOut`. -/
theorem ntmComputes_saveOut {QM QC : Type} {t : Nat} {M : NTM QM t} {C : NTM QC t}
    {w : List Bool} {S : Nat} {s₁ s₂ s₃ : TMState t} {bM bC : Bool}
    (hS : ∀ j, s₃.workHead j ≤ S)
    (hM : ntmComputes M w S s₁ s₂ bM) (hC : ntmComputes C w S s₂ s₃ bC) :
    ntmComputes (ntmSaveOut M C) w S s₁ s₃ bM := by
  refine ntmComputes_ite hM ?_
  cases bM with
  | true => exact ntmComputes_seq hC (dtmRuns_toNTM_computes (dtmRuns_const true w S s₃ hS))
  | false => exact ntmComputes_seq hC (dtmRuns_toNTM_computes (dtmRuns_const false w S s₃ hS))

/-- Replaces work tape `j` in `s : TMState t`, preserving `inHead`, `workHead`, and other tapes. -/
def TMState.setTape {t : Nat} (s : TMState t) (j : Fin t) (tape : Nat → TapeSym) : TMState t where
  inHead := s.inHead
  workHead := s.workHead
  workTape k := if k = j then tape else s.workTape k

/-- Replaces work head `j` in `s : TMState t`, preserving `inHead`, `workTape`, and other heads. -/
def TMState.setHead {t : Nat} (s : TMState t) (j : Fin t) (pos : Nat) : TMState t where
  inHead := s.inHead
  workHead k := if k = j then pos else s.workHead k
  workTape := s.workTape

/-- Lifts a 1-tape `DTM` to tape `j` of a `t`-tape machine. -/
def dtmLift1 {Q : Type} {t : Nat} (j : Fin t) (M : DTM Q 1) : DTM Q t :=
  dtmLiftTape (fun (_ : Fin 1) => j) M

/-- Lifts a 2-tape `DTM` to distinct tapes `j0, j1` of a `t`-tape machine. -/
def dtmLift2 {Q : Type} {t : Nat} (j0 j1 : Fin t) (M : DTM Q 2) : DTM Q t :=
  dtmLiftTape (fun i : Fin 2 => if i.val = 0 then j0 else j1) M

/-- Lifts a 2-tape `NTM` to distinct tapes `j0, j1` of a `t`-tape machine. -/
def ntmLift2 {Q : Type} {t : Nat} (j0 j1 : Fin t) (M : NTM Q 2) : NTM Q t :=
  ntmLiftTape (fun i : Fin 2 => if i.val = 0 then j0 else j1) M

/-- Injectivity helper for `Fin 1 → Fin t`. -/
theorem fin1_inj {t : Nat} (j : Fin t) :
    ∀ (i₁ i₂ : Fin 1), (fun _ : Fin 1 => j) i₁ = (fun _ : Fin 1 => j) i₂ → i₁ = i₂ :=
  fun i₁ i₂ _ => Fin.ext (by have := i₁.isLt; have := i₂.isLt; omega)

/-- Injectivity helper for `Fin 2 → Fin t` when `j0 ≠ j1`. -/
theorem fin2_inj {t : Nat} {j0 j1 : Fin t} (hne : j0 ≠ j1) :
    ∀ (i₁ i₂ : Fin 2),
      (if i₁.val = 0 then j0 else j1) = (if i₂.val = 0 then j0 else j1) → i₁ = i₂ := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ h
  match a, b with
  | 0, 0 => rfl
  | 0, 1 => exact absurd h hne
  | 1, 0 => exact absurd h.symm hne
  | 1, 1 => rfl

/-- Frame lemma for `dtmLift1` updating only tape `j` (head stays at `0`). -/
theorem dtmRuns_lift1_setTape {Q : Type} {t : Nat} {j : Fin t} {M : DTM Q 1} {w : List Bool}
    {S k : Nat} {s : TMState t} {t' : Nat → TapeSym} {b : Bool}
    (hS : ∀ r, s.workHead r ≤ S) (hj : s.workHead j = 0)
    (hM : dtmRuns M w S k (s.restrict (fun _ => j))
      { inHead := s.inHead, workHead := fun _ => 0, workTape := fun _ => t' } b) :
    dtmRuns (dtmLift1 j M) w S k s (s.setTape j t') b := by
  have hL := dtmRuns_liftTape (fin1_inj j) hS hM
  have heq : s.update (fun _ : Fin 1 => j)
      { inHead := s.inHead, workHead := fun _ => 0, workTape := fun _ => t' } =
      s.setTape j t' := by
    ext
    · rfl
    · next r =>
      by_cases hr : r = j
      · subst hr; simp [TMState.setTape, (TMState.update_at (fin1_inj r) s _ ⟨0, by decide⟩).1, hj]
      · simp [TMState.setTape, (TMState.update_other s _ (fun _ h => hr h.symm)).1]
    · next r p =>
      by_cases hr : r = j
      · subst hr; simp [TMState.setTape, (TMState.update_at (fin1_inj r) s _ ⟨0, by decide⟩).2]
      · simp [TMState.setTape, hr, (TMState.update_other s _ (fun _ h => hr h.symm)).2]
  rwa [heq] at hL

/-- Frame lemma for `dtmLift1` updating only head `j` (tape unchanged). -/
theorem dtmRuns_lift1_setHead {Q : Type} {t : Nat} {j : Fin t} {M : DTM Q 1} {w : List Bool}
    {S k pos : Nat} {s : TMState t} {b : Bool} (hS : ∀ r, s.workHead r ≤ S)
    (hM : dtmRuns M w S k (s.restrict (fun _ => j))
      { inHead := s.inHead, workHead := fun _ => pos, workTape := fun _ => s.workTape j } b) :
    dtmRuns (dtmLift1 j M) w S k s (s.setHead j pos) b := by
  have hL := dtmRuns_liftTape (fin1_inj j) hS hM
  have heq : s.update (fun _ : Fin 1 => j)
      { inHead := s.inHead, workHead := fun _ => pos, workTape := fun _ => s.workTape j } =
      s.setHead j pos := by
    ext
    · rfl
    · next r =>
      by_cases hr : r = j
      · subst hr; simp [TMState.setHead, (TMState.update_at (fin1_inj r) s _ ⟨0, by decide⟩).1]
      · simp [TMState.setHead, hr, (TMState.update_other s _ (fun _ h => hr h.symm)).1]
    · next r p =>
      by_cases hr : r = j
      · subst hr; simp [TMState.setHead, (TMState.update_at (fin1_inj r) s _ ⟨0, by decide⟩).2]
      · simp [TMState.setHead, (TMState.update_other s _ (fun _ h => hr h.symm)).2]
  rwa [heq] at hL

/-- Frame lemma for `dtmLift2` updating only tape `j1` (heads at `0`, `j0` preserved). -/
theorem dtmRuns_lift2_setTape {Q : Type} {t : Nat} {j0 j1 : Fin t} (hne : j0 ≠ j1)
    {M : DTM Q 2} {w : List Bool} {S k : Nat} {s : TMState t} {t1' : Nat → TapeSym} {b : Bool}
    (hS : ∀ r, s.workHead r ≤ S) (h0 : s.workHead j0 = 0) (h1 : s.workHead j1 = 0)
    (hM : dtmRuns M w S k (s.restrict (fun i : Fin 2 => if i.val = 0 then j0 else j1))
      { inHead := s.inHead, workHead := fun _ => 0,
        workTape := fun i => if i.val = 0 then s.workTape j0 else t1' } b) :
    dtmRuns (dtmLift2 j0 j1 M) w S k s (s.setTape j1 t1') b := by
  let f : Fin 2 → Fin t := fun i => if i.val = 0 then j0 else j1
  have hL := dtmRuns_liftTape (fin2_inj hne) hS hM
  have heq : s.update f
      { inHead := s.inHead, workHead := fun _ => 0,
        workTape := fun i => if i.val = 0 then s.workTape j0 else t1' } = s.setTape j1 t1' := by
    ext
    · rfl
    · next r =>
      by_cases hr0 : r = j0
      · subst hr0
        have ha := (TMState.update_at (fin2_inj hne) s
          { inHead := s.inHead, workHead := fun _ => 0,
            workTape := fun i => if i.val = 0 then s.workTape r else t1' } ⟨0, by decide⟩).1
        simp only [↓reduceIte] at ha
        exact ha.trans h0.symm
      · by_cases hr1 : r = j1
        · subst hr1
          have ha := (TMState.update_at (fin2_inj hne) s
            { inHead := s.inHead, workHead := fun _ => 0,
              workTape := fun i => if i.val = 0 then s.workTape j0 else t1' } ⟨1, by decide⟩).1
          simp only [Nat.one_ne_zero, ↓reduceIte] at ha
          exact ha.trans h1.symm
        · exact (TMState.update_other s _ (fun i hi => by
            match i with
            | ⟨0, _⟩ => exact hr0 hi.symm
            | ⟨1, _⟩ => exact hr1 hi.symm)).1
    · next r p =>
      let s' : TMState 2 := TMState.mk s.inHead (fun _ => 0)
        (fun i => if i.val = 0 then s.workTape j0 else t1')
      by_cases hr0 : r = j0
      · subst hr0
        have ha := congrFun (TMState.update_at (fin2_inj hne) s s' ⟨0, by decide⟩).2 p
        simp only [↓reduceIte] at ha
        change (s.update f s').workTape r p = (s.setTape j1 t1').workTape r p
        rw [ha]; simp [s', TMState.setTape, hne]
      · by_cases hr1 : r = j1
        · subst hr1
          have ha := congrFun (TMState.update_at (fin2_inj hne) s s' ⟨1, by decide⟩).2 p
          simp only [Nat.one_ne_zero, ↓reduceIte] at ha
          change (s.update f s').workTape r p = (s.setTape r t1').workTape r p
          rw [ha]; simp [s', TMState.setTape]
        · have ho := congrFun (TMState.update_other (f := f) (j := r) s s' (fun i hi => by
            match i with
            | ⟨0, _⟩ => exact hr0 hi.symm
            | ⟨1, _⟩ => exact hr1 hi.symm)).2 p
          change (s.update f s').workTape r p = (s.setTape j1 t1').workTape r p
          rw [ho]; simp [TMState.setTape, hr1]
  rwa [heq] at hL

/-- Frame lemma for `dtmLift2` preserving `s` identically. -/
theorem dtmRuns_lift2_keep {Q : Type} {t : Nat} {j0 j1 : Fin t} (hne : j0 ≠ j1)
    {M : DTM Q 2} {w : List Bool} {S k : Nat} {s : TMState t} {b : Bool}
    (hS : ∀ r, s.workHead r ≤ S)
    (hM : dtmRuns M w S k (s.restrict (fun i : Fin 2 => if i.val = 0 then j0 else j1))
      (s.restrict (fun i : Fin 2 => if i.val = 0 then j0 else j1)) b) :
    dtmRuns (dtmLift2 j0 j1 M) w S k s s b := by
  have hL := dtmRuns_liftTape (fin2_inj hne) hS hM
  rwa [TMState.update_self_of_restrict rfl] at hL

/-- Helper: `TapeBits` determines `TapeVal` via `bitsToNat`. -/
theorem tapeBits_to_tapeVal {tape : Nat → TapeSym} {L : Nat} {b : Fin L → Bool}
    (h : TapeBits tape L b) : TapeVal tape L (bitsToNat b) := by
  refine ⟨bitsToNat_lt b, ?_⟩
  have heq : (fun i : Fin L => decide ((bitsToNat b / 2 ^ i.val) % 2 = 1)) = b :=
    funext (bit_of_bitsToNat b)
  rwa [heq]

/-- Tape-ready predicate for overwriting a tape of width `≤ L` (`TapeBlank` or `TapeBits _ L _`). -/
def TapeReady (tape : Nat → TapeSym) (L : Nat) : Prop :=
  tape 0 = .bos ∧ ∀ p, L < p → tape p = .blank

/-- `TapeBlank` implies `TapeReady _ L` for every `L`. -/
theorem tapeBlank_ready {tape : Nat → TapeSym} (h : TapeBlank tape) (L : Nat) :
    TapeReady tape L := ⟨h.1, fun p hp => h.2 p (by omega)⟩

/-- `TapeBits _ L _` implies `TapeReady _ L`. -/
theorem tapeBits_ready {tape : Nat → TapeSym} {L : Nat} {b : Fin L → Bool}
    (h : TapeBits tape L b) : TapeReady tape L := ⟨h.1, h.2.2⟩

/-- 2-tape gadget: sets tape `1` to `L` zero bits (`TapeVal _ L 0`) matching tape `0`'s length. -/
def dtmZero : DTM (Option (Bool × Unit)) 2 :=
  dtmScan2 () (fun _ _ _ => ((), false)) (fun _ => true)

/-- 2-tape gadget: copies `L` bits from tape `0` to tape `1`. -/
def dtmCopy : DTM (Option (Bool × Unit)) 2 :=
  dtmScan2 () (fun _ b0 _ => ((), b0)) (fun _ => true)

/-- 2-tape gadget: tests bitwise equality of two `L`-bit tapes while preserving both. -/
def dtmEq : DTM (Option (Bool × Bool)) 2 :=
  dtmScan2 true (fun eq b0 b1 => (eq && (b0 == b1), b1)) id

/-- 2-tape gadget: tests `bitsToNat b0 < bitsToNat b1` while preserving both tapes. -/
def dtmLt : DTM (Option (Bool × Bool)) 2 :=
  dtmScan2 false (fun lt b0 b1 => (if b0 == b1 then lt else b1, b1)) id

private theorem scan2Fold_zero {L : Nat} (b0 b1 : Fin L → Bool) :
    (scan2Fold (fun (_ : Unit) _ _ => ((), false)) () b0 b1).2 = fun _ => false := by
  induction L with
  | zero => funext i; exact i.elim0
  | succ L ih =>
    funext i; simp only [scan2Fold]
    match i with | ⟨0, _⟩ => rfl | ⟨k + 1, hk⟩ => exact congrFun (ih _ _) ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private theorem scan2Fold_copy {L : Nat} (b0 b1 : Fin L → Bool) :
    (scan2Fold (fun (_ : Unit) x _ => ((), x)) () b0 b1).2 = b0 := by
  induction L with
  | zero => funext i; exact i.elim0
  | succ L ih =>
    funext i; simp only [scan2Fold]
    match i with | ⟨0, _⟩ => rfl | ⟨k + 1, hk⟩ => exact congrFun (ih _ _) ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private theorem scan2Fold_eq {L : Nat} : ∀ (st : Bool) (b0 b1 : Fin L → Bool),
    scan2Fold (fun eq x y => (eq && (x == y), y)) st b0 b1 =
      (st && decide (bitsToNat b0 = bitsToNat b1), b1) := by
  induction L with
  | zero =>
    intro st b0 b1
    refine Prod.ext (by simp [scan2Fold, bitsToNat]) (funext fun i => i.elim0)
  | succ L ih =>
    intro st b0 b1
    simp only [scan2Fold]
    rw [ih]
    refine Prod.ext ?_ (funext fun i => by match i with | ⟨0, _⟩ => rfl | ⟨k + 1, _⟩ => rfl)
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    simp only [bitsToNat]
    have harith : ∀ (x y : Bool) (r0 r1 : Nat),
        ((st = true ∧ x = y) ∧ r0 = r1) ↔
        (st = true ∧ (if x then 1 else 0) + 2 * r0 = (if y then 1 else 0) + 2 * r1) := by
      intro x y r0 r1; cases st <;> cases x <;> cases y <;> simp <;>
        first | omega | exact ⟨fun h => by omega, fun h => by omega⟩
    exact harith (b0 ⟨0, Nat.zero_lt_succ L⟩) (b1 ⟨0, Nat.zero_lt_succ L⟩) _ _

private theorem scan2Fold_lt {L : Nat} : ∀ (st : Bool) (b0 b1 : Fin L → Bool),
    scan2Fold (fun lt x y => (if x == y then lt else y, y)) st b0 b1 =
      (decide (bitsToNat b0 < bitsToNat b1 ∨ (bitsToNat b0 = bitsToNat b1 ∧ st = true)), b1) := by
  induction L with
  | zero =>
    intro st b0 b1
    refine Prod.ext (by cases st <;> simp [scan2Fold, bitsToNat]) (funext fun i => i.elim0)
  | succ L ih =>
    intro st b0 b1
    simp only [scan2Fold]
    rw [ih]
    refine Prod.ext ?_ (funext fun i => by match i with | ⟨0, _⟩ => rfl | ⟨k + 1, _⟩ => rfl)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    simp only [bitsToNat]
    have harith : ∀ (x y : Bool) (r0 r1 : Nat),
        (r0 < r1 ∨ r0 = r1 ∧ (if (x == y) = true then st else y) = true) ↔
        ((if x then 1 else 0) + 2 * r0 < (if y then 1 else 0) + 2 * r1 ∨
         (if x then 1 else 0) + 2 * r0 = (if y then 1 else 0) + 2 * r1 ∧ st = true) := by
      intro x y r0 r1; cases st <;> cases x <;> cases y <;> simp <;>
        first | omega | exact ⟨fun h => by omega, fun h => by omega⟩
    exact harith (b0 ⟨0, Nat.zero_lt_succ L⟩) (b1 ⟨0, Nat.zero_lt_succ L⟩) _ _

/-- Lifted correctness of `dtmZero`: sets tape `dst` to `TapeVal _ L 0`. -/
theorem dtmZero_lift {t : Nat} {ref dst : Fin t} (hne : ref ≠ dst) (w : List Bool)
    (Sp L : Nat) (s : TMState t) (b0 : Fin L → Bool)
    (hS : ∀ r, s.workHead r ≤ Sp) (hSp : L + 1 ≤ Sp) (h0 : s.workHead ref = 0)
    (h1 : s.workHead dst = 0) (ht0 : TapeBits (s.workTape ref) L b0)
    (hr : TapeReady (s.workTape dst) L) :
    ∃ t', TapeVal t' L 0 ∧ dtmRuns (dtmLift2 ref dst dtmZero) w Sp (2 * L + 2) s (s.setTape dst t') true := by
  let f : Fin 2 → Fin t := fun i => if i.val = 0 then ref else dst
  have h := dtmScan2_runs () (fun _ _ _ => ((), false)) (fun _ => true) w Sp L (s.restrict f)
    b0 (fun i => symToBool (s.workTape dst (i.val + 1))) hSp h0 h1 ht0 hr.1 (fun _ => rfl) hr.2
  dsimp only at h
  obtain ⟨t', ht', hrun⟩ := h
  rw [scan2Fold_zero] at ht'
  have htv : TapeVal t' L 0 := ⟨Nat.two_pow_pos L, by
    have hz : (fun i : Fin L => decide ((0 / 2 ^ i.val) % 2 = 1)) = fun _ => false := by
      funext i; simp
    rwa [hz]⟩
  exact ⟨t', htv, dtmRuns_lift2_setTape hne hS h0 h1 hrun⟩

/-- Lifted correctness of `dtmCopy`: copies `L` bits from `src` to `dst`. -/
theorem dtmCopy_lift {t : Nat} {src dst : Fin t} (hne : src ≠ dst) (w : List Bool)
    (Sp L : Nat) (s : TMState t) (b0 : Fin L → Bool)
    (hS : ∀ r, s.workHead r ≤ Sp) (hSp : L + 1 ≤ Sp) (h0 : s.workHead src = 0)
    (h1 : s.workHead dst = 0) (ht0 : TapeBits (s.workTape src) L b0)
    (hr : TapeReady (s.workTape dst) L) :
    ∃ t', TapeBits t' L b0 ∧ dtmRuns (dtmLift2 src dst dtmCopy) w Sp (2 * L + 2) s (s.setTape dst t') true := by
  let f : Fin 2 → Fin t := fun i => if i.val = 0 then src else dst
  have h := dtmScan2_runs () (fun _ x _ => ((), x)) (fun _ => true) w Sp L (s.restrict f)
    b0 (fun i => symToBool (s.workTape dst (i.val + 1))) hSp h0 h1 ht0 hr.1 (fun _ => rfl) hr.2
  dsimp only at h
  obtain ⟨t', ht', hrun⟩ := h
  rw [scan2Fold_copy] at ht'
  exact ⟨t', ht', dtmRuns_lift2_setTape hne hS h0 h1 hrun⟩

private theorem tapeBits_ext {L : Nat} {b : Fin L → Bool} {t₁ t₂ : Nat → TapeSym}
    (h1 : TapeBits t₁ L b) (h2 : TapeBits t₂ L b) : t₁ = t₂ := by
  funext p
  by_cases hp0 : p = 0
  · subst hp0; rw [h1.1, h2.1]
  · by_cases hpL : p ≤ L
    · have a := h1.2.1 ⟨p - 1, by omega⟩
      have c := h2.2.1 ⟨p - 1, by omega⟩
      simp only [Nat.sub_add_cancel (show 1 ≤ p by omega)] at a c; rw [a, c]
    · rw [h1.2.2 p (by omega), h2.2.2 p (by omega)]

/-- Lifted correctness of `dtmEq`: tests `bitsToNat b0 = bitsToNat b1`, preserving `s`. -/
theorem dtmEq_lift {t : Nat} {a b : Fin t} (hne : a ≠ b) (w : List Bool)
    (Sp L : Nat) (s : TMState t) (b0 b1 : Fin L → Bool)
    (hS : ∀ r, s.workHead r ≤ Sp) (hSp : L + 1 ≤ Sp) (h0 : s.workHead a = 0)
    (h1 : s.workHead b = 0) (ht0 : TapeBits (s.workTape a) L b0)
    (ht1 : TapeBits (s.workTape b) L b1) :
    dtmRuns (dtmLift2 a b dtmEq) w Sp (2 * L + 2) s s (decide (bitsToNat b0 = bitsToNat b1)) := by
  let f : Fin 2 → Fin t := fun i => if i.val = 0 then a else b
  have h := dtmScan2_runs true (fun eq x y => (eq && (x == y), y)) id w Sp L (s.restrict f)
    b0 b1 hSp h0 h1 ht0 ht1.1 (fun i => by simp [TMState.restrict, f, ht1.2.1 i]) ht1.2.2
  dsimp only at h
  obtain ⟨t1', ht1', hrun⟩ := h
  rw [scan2Fold_eq] at ht1' hrun
  have hteq := tapeBits_ext ht1' ht1
  have hst := dtmRuns_lift2_setTape hne hS h0 h1 (by simpa [dtmEq, TMState.restrict, f] using hrun)
  have hset : s.setTape b t1' = s := by
    ext
    · rfl
    · next r => rfl
    · next r p => simp only [TMState.setTape]; by_cases hr : r = b <;> simp [hr, hteq]
  rwa [hset] at hst

/-- Lifted correctness of `dtmLt`: tests `bitsToNat b0 < bitsToNat b1`, preserving `s`. -/
theorem dtmLt_lift {t : Nat} {a b : Fin t} (hne : a ≠ b) (w : List Bool)
    (Sp L : Nat) (s : TMState t) (b0 b1 : Fin L → Bool)
    (hS : ∀ r, s.workHead r ≤ Sp) (hSp : L + 1 ≤ Sp) (h0 : s.workHead a = 0)
    (h1 : s.workHead b = 0) (ht0 : TapeBits (s.workTape a) L b0)
    (ht1 : TapeBits (s.workTape b) L b1) :
    dtmRuns (dtmLift2 a b dtmLt) w Sp (2 * L + 2) s s (decide (bitsToNat b0 < bitsToNat b1)) := by
  let f : Fin 2 → Fin t := fun i => if i.val = 0 then a else b
  have h := dtmScan2_runs false (fun lt x y => (if x == y then lt else y, y)) id w Sp L (s.restrict f)
    b0 b1 hSp h0 h1 ht0 ht1.1 (fun i => by simp [TMState.restrict, f, ht1.2.1 i]) ht1.2.2
  dsimp only at h
  obtain ⟨t1', ht1', hrun⟩ := h
  rw [scan2Fold_lt] at ht1' hrun
  have hteq := tapeBits_ext ht1' ht1
  have hrun' : dtmRuns dtmLt w Sp (2 * L + 2) (s.restrict f)
      (TMState.mk s.inHead (fun _ => 0) (fun j => if j.val = 0 then s.workTape a else t1'))
      (decide (bitsToNat b0 < bitsToNat b1)) := by
    have hout : (decide (bitsToNat b0 < bitsToNat b1 ∨ bitsToNat b0 = bitsToNat b1 ∧ false = true)) =
        decide (bitsToNat b0 < bitsToNat b1) := by simp
    rw [hout] at hrun; exact hrun
  have hst := dtmRuns_lift2_setTape hne hS h0 h1 hrun'
  have hset : s.setTape b t1' = s := by
    ext
    · rfl
    · next r => rfl
    · next r p => simp only [TMState.setTape]; by_cases hr : r = b <;> simp [hr, hteq]
  rwa [hset] at hst

/-- 1-tape binary incrementer mod `2^L`, returning carry-out `decide (v + 1 = 2^L)`. -/
def dtmInc : DTM (Option (Bool × Bool)) 1 :=
  dtmScan1 true (fun c b => (c && b, xor c b)) (fun c => (c, none)) id

/-- 1-tape extending binary incrementer (`v ↦ v + 1`, appending `b1` on overflow). -/
def dtmIncExt : DTM (Option (Bool × Bool)) 1 :=
  dtmScan1 true (fun c b => (c && b, xor c b))
    (fun c => if c then (false, some true) else (false, none)) (fun _ => true)

/-- 1-tape gadget appending a fixed bit `b` at the end of a `TapeBits` tape. -/
def dtmAppendBit (b : Bool) : DTM (Option (Bool × Unit)) 1 :=
  dtmScan1 () (fun _ x => ((), x)) (fun _ => ((), some b)) (fun _ => true)

private theorem scan1Fold_inc {L : Nat} : ∀ (c : Bool) (b : Fin L → Bool),
    let res := scan1Fold (fun carry x => (carry && x, xor carry x)) c b
    bitsToNat res.2 + (if res.1 then 2 ^ L else 0) = bitsToNat b + (if c then 1 else 0) := by
  induction L with
  | zero => intro c b; cases c <;> simp [scan1Fold, bitsToNat]
  | succ L ih =>
    intro c b
    simp only [scan1Fold, bitsToNat]
    have hrec := ih (c && b ⟨0, Nat.zero_lt_succ L⟩)
      (fun i : Fin L => b ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    dsimp only at hrec; rw [Nat.pow_succ]
    have hcases : ∀ (c' : Bool) (r : Bool × (Fin L → Bool)),
        bitsToNat r.2 + (if r.1 then 2 ^ L else 0) =
          bitsToNat (fun i : Fin L => b ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) + (if c' then 1 else 0) →
        ∀ (x : Bool), c' = (c && x) →
          (if xor c x then 1 else 0) + 2 * bitsToNat r.2 + (if r.1 then 2 ^ L * 2 else 0) =
          (if x then 1 else 0) + 2 * bitsToNat (fun i : Fin L => b ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) +
          (if c then 1 else 0) := by
      intro c' ⟨r1, r2⟩ hr x hc'; subst hc'
      cases c <;> cases x <;> cases r1 <;> simp at hr ⊢ <;> omega
    exact hcases _ _ hrec _ rfl

/-- Lifted correctness of `dtmInc`: increments `v` mod `2^L` on tape `j`. -/
theorem dtmInc_lift {t : Nat} (j : Fin t) (w : List Bool) (Sp L v : Nat) (s : TMState t)
    (hS : ∀ r, s.workHead r ≤ Sp) (hSp : L + 1 ≤ Sp) (hj : s.workHead j = 0)
    (hv : TapeVal (s.workTape j) L v) :
    ∃ t', TapeVal t' L ((v + 1) % 2 ^ L) ∧
      dtmRuns (dtmLift1 j dtmInc) w Sp (2 * L + 2) s (s.setTape j t') (decide (v + 1 = 2 ^ L)) := by
  let b : Fin L → Bool := fun i => decide ((v / 2 ^ i.val) % 2 = 1)
  have h := dtmScan1_runs_same true (fun c x => (c && x, xor c x)) id w Sp L
    (s.restrict (fun _ => j)) b hSp hj hv.2
  dsimp only at h
  obtain ⟨t', ht', hrun⟩ := h
  have hsum := scan1Fold_inc (L := L) true b
  dsimp only at hsum; rw [bitsToNat_of_val hv.1] at hsum
  have hlt := bitsToNat_lt (scan1Fold (fun c x => (c && x, xor c x)) true b).2
  have hvlt := hv.1
  have hcarry : (scan1Fold (fun c x => (c && x, xor c x)) true b).1 = decide (v + 1 = 2 ^ L) := by
    cases hc : (scan1Fold (fun c x => (c && x, xor c x)) true b).1 with
    | true => simp [hc] at hsum; symm; exact decide_eq_true (by omega)
    | false => simp [hc] at hsum; symm; exact decide_eq_false (by omega)
  have hval : bitsToNat (scan1Fold (fun c x => (c && x, xor c x)) true b).2 = (v + 1) % 2 ^ L := by
    cases hc : (scan1Fold (fun c x => (c && x, xor c x)) true b).1 with
    | true =>
      simp [hc] at hsum; have heq : v + 1 = 2 ^ L := by omega
      rw [heq, Nat.mod_self]; omega
    | false => simp [hc] at hsum; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hrun' : dtmRuns dtmInc w Sp (2 * L + 2) (s.restrict (fun _ => j))
      (TMState.mk s.inHead (fun _ => 0) (fun _ => t')) (decide (v + 1 = 2 ^ L)) := by
    dsimp only [id] at hrun; rw [hcarry] at hrun; exact hrun
  refine ⟨t', ?_, dtmRuns_lift1_setTape hS hj hrun'⟩
  have htv := tapeBits_to_tapeVal ht'; rwa [hval] at htv

/-- Correctness of `dtmIncExt`: increments `v` to `v + 1` extending length iff `v + 1 = 2^L`. -/
theorem dtmIncExt_runs (w : List Bool) (Sp L v : Nat) (s : TMState 1)
    (hSp : L + 1 ≤ Sp) (hh : s.workHead 0 = 0) (hv : TapeVal (s.workTape 0) L v) :
    let L' := if v + 1 = 2 ^ L then L + 1 else L
    ∃ t', TapeVal t' L' (v + 1) ∧
      dtmRuns dtmIncExt w Sp (2 * L + 2) s
        { inHead := s.inHead, workHead := fun _ => 0, workTape := fun _ => t' } true := by
  let b : Fin L → Bool := fun i => decide ((v / 2 ^ i.val) % 2 = 1)
  have h := dtmScan1_runs_ext true (fun c x => (c && x, xor c x))
    (fun c => if c then (false, some true) else (false, none)) (fun _ => true) w Sp L s b hSp hh hv.2
  dsimp only at h
  obtain ⟨t', ht', hrun⟩ := h
  have hsum := scan1Fold_inc (L := L) true b
  dsimp only at hsum; rw [bitsToNat_of_val hv.1] at hsum
  have hlt := bitsToNat_lt (scan1Fold (fun c x => (c && x, xor c x)) true b).2
  have hvlt := hv.1
  dsimp only
  cases hc : (scan1Fold (fun c x => (c && x, xor c x)) true b).1 with
  | true =>
    simp [hc] at hsum ht'
    have heq : v + 1 = 2 ^ L := by omega
    have hzero : bitsToNat (scan1Fold (fun c x => (c && x, xor c x)) true b).2 = 0 := by omega
    simp only [heq, ↓reduceIte]
    refine ⟨t', ?_, hrun⟩
    have htv := tapeBits_to_tapeVal ht'
    have haux : ∀ (m : Nat) (f : Fin m → Bool),
        bitsToNat (L := m + 1) (fun i => if hi : i.val < m then f ⟨i.val, hi⟩ else true) =
          bitsToNat f + 2 ^ m := by
      intro m; induction m with
      | zero => intro f; simp [bitsToNat]
      | succ m ihm =>
        intro f
        change (if f ⟨0, Nat.zero_lt_succ m⟩ then 1 else 0) +
          2 * bitsToNat (L := m + 1)
            (fun i => if hi : i.val + 1 < m + 1 then f ⟨i.val + 1, hi⟩ else true) =
          (if f ⟨0, Nat.zero_lt_succ m⟩ then 1 else 0) +
          2 * bitsToNat (fun i : Fin m => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) + 2 ^ (m + 1)
        have hsub : (fun i : Fin (m + 1) =>
            if hi : i.val + 1 < m + 1 then f ⟨i.val + 1, hi⟩ else true) =
            (fun i : Fin (m + 1) =>
              if hi : i.val < m then f ⟨i.val + 1, Nat.succ_lt_succ hi⟩ else true) := by
          funext i; by_cases hi : i.val < m <;>
            simp [hi, show i.val + 1 < m + 1 ↔ i.val < m by omega]
        rw [hsub, ihm (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩), Nat.pow_succ]; omega
    rw [haux, hzero, Nat.zero_add, ← heq] at htv
    simpa [heq] using htv
  | false =>
    simp [hc] at hsum ht'
    have hne : v + 1 ≠ 2 ^ L := by omega
    simp only [hne, ↓reduceIte]
    have htv := tapeBits_to_tapeVal ht'; rw [hsum] at htv
    exact ⟨t', htv, hrun⟩

/-- Lifted correctness of `dtmAppendBit`: appends `b` to tape `j`. -/
theorem dtmAppendBit_lift {t : Nat} (j : Fin t) (b : Bool) (w : List Bool) (Sp L : Nat)
    (s : TMState t) (bits : Fin L → Bool) (hS : ∀ r, s.workHead r ≤ Sp) (hSp : L + 1 ≤ Sp)
    (hj : s.workHead j = 0) (ht : TapeBits (s.workTape j) L bits) :
    ∃ t', TapeBits t' (L + 1) (fun i => if hi : i.val < L then bits ⟨i.val, hi⟩ else b) ∧
      dtmRuns (dtmLift1 j (dtmAppendBit b)) w Sp (2 * L + 2) s (s.setTape j t') true := by
  have h := dtmScan1_runs_ext () (fun _ x => ((), x)) (fun _ => ((), some b)) (fun _ => true)
    w Sp L (s.restrict (fun _ => j)) bits hSp hj ht
  dsimp only at h
  obtain ⟨t', ht', hrun⟩ := h
  have hkeep : ∀ (m : Nat) (f : Fin m → Bool),
      (scan1Fold (fun (_ : Unit) x => ((), x)) () f).2 = f := by
    intro m; induction m with
    | zero => intro f; funext i; exact i.elim0
    | succ m ihm =>
      intro f; funext i; simp only [scan1Fold]
      match i with | ⟨0, _⟩ => rfl | ⟨k + 1, hk⟩ => exact congrFun (ihm _) ⟨k, Nat.lt_of_succ_lt_succ hk⟩
  rw [hkeep] at ht'
  exact ⟨t', ht', dtmRuns_lift1_setTape hS hj hrun⟩

/-- 1-tape eraser: clears all non-blank cells after `.bos` back to `.blank` and rewinds to `0`. -/
def dtmErase : DTM (Option Bool) 1 where
  start := none
  delta q _ syms := match q with
    | none => .cont (some true) .stay (fun _ => (syms 0, .right))
    | some true => match syms 0 with
      | .blank => .cont (some false) .stay (fun _ => (.blank, .left))
      | _ => .cont (some true) .stay (fun _ => (.blank, .right))
    | some false => match syms 0 with
      | .bos => .halt true
      | s => .cont (some false) .stay (fun _ => (s, .left))

private theorem dtmErase_rewind (w : List Bool) (Sp ih : Nat) (tape : Nat → TapeSym)
    (ht0 : tape 0 = .bos) :
    ∀ pos, pos ≤ Sp → (∀ p, 0 < p → p ≤ pos → tape p = .blank) →
      dtmErase.Exec w Sp pos ((mkState1 ih pos tape).withState (some false))
        ((mkState1 ih 0 tape).withState (some false)) true := by
  intro pos; induction pos with
  | zero => intro hle _; exact .halt (fun _ => hle) (by simp [dtmErase, mkState1, TMState.withState, ht0])
  | succ p ihp =>
    intro hle hblk
    have hp := hblk (p + 1) (Nat.zero_lt_succ p) (Nat.le_refl _)
    have hδ : dtmErase.delta (some false) (readInput w ih) (fun _ => tape (p + 1)) =
        .cont (some false) .stay (fun _ => (.blank, .left)) := by
      simp [dtmErase, hp]
    refine .step (fun _ => hle) hδ ?_
    have hstep : applyStep w ((mkState1 ih (p + 1) tape).withState (some false)) (some false) .stay
        (fun _ => (.blank, .left)) = (mkState1 ih p tape).withState (some false) := by
      simp only [applyStep, mkState1, TMState.withState, moveInHead, moveWorkHead, Nat.add_sub_cancel]
      congr 1; funext j q; simp only [writeCell]
      by_cases hq : q = p + 1
      · subst hq; simp [hp]
      · simp [hq]
    rw [hstep]; exact ihp (by omega) (fun q hq1 hq2 => hblk q hq1 (by omega))

private theorem dtmErase_loop (w : List Bool) (Sp ih : Nat) :
    ∀ (rem off : Nat) (tape : Nat → TapeSym),
      off + rem + 1 ≤ Sp → tape 0 = .bos →
      (∀ p, 0 < p → p ≤ off → tape p = .blank) →
      (∀ p, off < p → p ≤ off + rem → tape p ≠ .blank) →
      (∀ p, off + rem < p → tape p = .blank) →
      dtmErase.Exec w Sp (2 * rem + off + 1)
        ((mkState1 ih (off + 1) tape).withState (some true))
        ((mkState1 ih 0 (fun p => if p = 0 then .bos else .blank)).withState (some false)) true := by
  intro rem; induction rem with
  | zero =>
    intro off tape hSp ht0 hpre _ hpost
    simp only [Nat.mul_zero, Nat.zero_add]
    have hb := hpost (off + 1) (by omega)
    have hδ : dtmErase.delta (some true) (readInput w ih) (fun _ => tape (off + 1)) =
        .cont (some false) .stay (fun _ => (.blank, .left)) := by
      simp [dtmErase, hb]
    refine .step (fun _ => hSp) hδ ?_
    have hblk : tape = fun p => if p = 0 then .bos else .blank := by
      funext p; by_cases hp0 : p = 0
      · subst hp0; simp [ht0]
      · simp only [hp0, ↓reduceIte]
        by_cases hpo : p ≤ off
        · exact hpre p (by omega) hpo
        · exact hpost p (by omega)
    have hstep : applyStep w ((mkState1 ih (off + 1) tape).withState (some true)) (some false) .stay
        (fun _ => (.blank, .left)) =
        (mkState1 ih off (fun p => if p = 0 then .bos else .blank)).withState (some false) := by
      simp only [applyStep, mkState1, TMState.withState, moveInHead, moveWorkHead, Nat.add_sub_cancel]
      congr 1; funext j p; simp only [writeCell]
      by_cases hp : p = off + 1
      · subst hp; simp
      · simp [hp, hblk]
    rw [hstep]
    exact dtmErase_rewind w Sp ih _ rfl off (by omega) (fun p hp1 _ => by simp [Nat.ne_of_gt hp1])
  | succ r ihr =>
    intro off tape hSp ht0 hpre hmid hpost
    have hnb := hmid (off + 1) (by omega) (by omega)
    have hδ : dtmErase.delta (some true) (readInput w ih) (fun _ => tape (off + 1)) =
        .cont (some true) .stay (fun _ => (.blank, .right)) := by
      dsimp only [dtmErase]; cases ht : tape (off + 1) with
      | blank => exact absurd ht hnb | bos => rfl | b0 => rfl | b1 => rfl
    rw [show 2 * (r + 1) + off + 1 = (2 * r + (off + 1) + 1) + 1 by omega]
    refine .step (fun _ => by simp only [mkState1, TMState.withState]; omega) hδ ?_
    exact ihr (off + 1) (writeCell tape (off + 1) .blank) (by omega)
      (by simp [writeCell, ht0])
      (fun p hp1 hp2 => by
        simp only [writeCell]; by_cases hp : p = off + 1
        · simp [hp]
        · simp [hp]; exact hpre p hp1 (by omega))
      (fun p hp1 hp2 => by
        simp only [writeCell, show p ≠ off + 1 by omega, ↓reduceIte]; exact hmid p (by omega) (by omega))
      (fun p hp => by
        simp only [writeCell, show p ≠ off + 1 by omega, ↓reduceIte]; exact hpost p (by omega))

/-- Lifted correctness of `dtmErase`: resets an `L`-bit `TapeBits` tape `j` to `TapeBlank`. -/
theorem dtmErase_lift {t : Nat} (j : Fin t) (w : List Bool) (Sp L : Nat) (s : TMState t)
    (bits : Fin L → Bool) (hS : ∀ r, s.workHead r ≤ Sp) (hSp : L + 1 ≤ Sp)
    (hj : s.workHead j = 0) (ht : TapeBits (s.workTape j) L bits) :
    ∃ t', TapeBlank t' ∧ dtmRuns (dtmLift1 j dtmErase) w Sp (2 * L + 2) s (s.setTape j t') true := by
  let tBlank : Nat → TapeSym := fun p => if p = 0 then .bos else .blank
  refine ⟨tBlank, ⟨rfl, fun p hp => by simp [tBlank, Nat.ne_of_gt hp]⟩, dtmRuns_lift1_setTape hS hj ?_⟩
  refine ⟨some false, ?_⟩
  rw [show 2 * L + 2 = (2 * L + 0 + 1) + 1 by omega]
  refine .step (fun i => by simp only [TMState.withState, TMState.restrict, hj]; exact Nat.zero_le Sp)
    (show dtmErase.delta dtmErase.start _ _ = .cont (some true) .stay
      (fun _ => (s.workTape j (s.workHead j), .right)) from rfl) ?_
  have hstep : applyStep w ((s.restrict (fun _ => j)).withState dtmErase.start) (some true) .stay
      (fun _ => (s.workTape j (s.workHead j), .right)) =
      (mkState1 s.inHead 1 (s.workTape j)).withState (some true) := by
    simp only [applyStep, mkState1, TMState.withState, TMState.restrict, moveInHead, moveWorkHead, hj]
    congr 1; funext i p; simp only [writeCell]; by_cases hp : p = 0 <;> simp [hp]
  rw [hstep]
  exact dtmErase_loop w Sp s.inHead L 0 (s.workTape j) (by omega) ht.1
    (fun _ hp1 hp2 => by omega)
    (fun p hp1 hp2 => by
      have h1 := ht.2.1 ⟨p - 1, by omega⟩
      simp only [Nat.sub_add_cancel (show 1 ≤ p by omega)] at h1
      rw [h1]; exact (boolToSym_ne _).2)
    (fun p hp => ht.2.2 p (by omega))

/-- 1-tape work-head primitives: step right, read current bit, rewind to `.bos`. -/
def dtmWorkRight : DTM Bool 1 where
  start := false
  delta q _ syms := match q with
    | false => .cont true .stay (fun _ => (syms 0, .right))
    | true => .halt true

/-- Reads `symToBool` at current work-head cell in `0` steps. -/
def dtmReadCurWork : DTM Unit 1 where
  start := ()
  delta _ _ syms := .halt (symToBool (syms 0))

/-- Rewinds work head left until `.bos`. -/
def dtmRewindWork : DTM Unit 1 where
  start := ()
  delta _ _ syms := match syms 0 with
    | .bos => .halt true
    | s => .cont () .stay (fun _ => (s, .left))

/-- Lifted correctness of `dtmWorkRight`. -/
theorem dtmWorkRight_lift {t : Nat} (j : Fin t) (w : List Bool) (Sp : Nat) (s : TMState t)
    (hS : ∀ r, s.workHead r ≤ Sp) (hj : s.workHead j + 1 ≤ Sp) :
    dtmRuns (dtmLift1 j dtmWorkRight) w Sp 1 s (s.setHead j (s.workHead j + 1)) true := by
  refine dtmRuns_lift1_setHead hS ⟨true, .step (fun _ => by simp [TMState.restrict]; exact hS j)
    (show dtmWorkRight.delta dtmWorkRight.start _ _ = .cont true .stay
      (fun _ => (s.workTape j (s.workHead j), .right)) from rfl) ?_⟩
  have hstep : applyStep w ((s.restrict (fun _ : Fin 1 => j)).withState dtmWorkRight.start) true .stay
      (fun _ => (s.workTape j (s.workHead j), .right)) =
      (TMState.mk (t := 1) s.inHead (fun _ => s.workHead j + 1) (fun _ => s.workTape j)).withState true := by
    simp only [applyStep, TMState.withState, TMState.restrict, moveInHead, moveWorkHead]
    congr 1; funext i p; simp only [writeCell]; by_cases hp : p = s.workHead j <;> simp [hp]
  rw [hstep]; exact .halt (fun _ => hj) rfl

/-- Lifted correctness of `dtmReadCurWork`. -/
theorem dtmReadCurWork_lift {t : Nat} (j : Fin t) (w : List Bool) (Sp : Nat) (s : TMState t)
    (hS : ∀ r, s.workHead r ≤ Sp) :
    dtmRuns (dtmLift1 j dtmReadCurWork) w Sp 0 s s (symToBool (s.workTape j (s.workHead j))) := by
  have hL := dtmRuns_liftTape (fin1_inj j) hS
    (⟨(), .halt (fun _ => hS j) rfl⟩ : dtmRuns dtmReadCurWork w Sp 0 (s.restrict (fun _ => j))
      (s.restrict (fun _ => j)) (symToBool (s.workTape j (s.workHead j))))
  rwa [TMState.update_self_of_restrict rfl] at hL

/-- Lifted correctness of `dtmRewindWork`. -/
theorem dtmRewindWork_lift {t : Nat} (j : Fin t) (w : List Bool) (Sp : Nat) (s : TMState t)
    (hS : ∀ r, s.workHead r ≤ Sp) (ht0 : s.workTape j 0 = .bos)
    (hne : ∀ p, 0 < p → p ≤ s.workHead j → s.workTape j p ≠ .bos) :
    dtmRuns (dtmLift1 j dtmRewindWork) w Sp (s.workHead j) s (s.setHead j 0) true := by
  refine dtmRuns_lift1_setHead hS ?_
  have haux : ∀ pos, pos ≤ Sp → (∀ p, 0 < p → p ≤ pos → s.workTape j p ≠ .bos) →
      dtmRewindWork.Exec w Sp pos ((mkState1 s.inHead pos (s.workTape j)).withState ())
        ((mkState1 s.inHead 0 (s.workTape j)).withState ()) true := by
    intro pos; induction pos with
    | zero => intro hle _; exact .halt (fun _ => hle) (by simp [dtmRewindWork, mkState1, TMState.withState, ht0])
    | succ p ihp =>
      intro hle hne'
      have hnb := hne' (p + 1) (Nat.zero_lt_succ p) (Nat.le_refl _)
      have hδ : dtmRewindWork.delta () (readInput w s.inHead) (fun _ => s.workTape j (p + 1)) =
          .cont () .stay (fun _ => (s.workTape j (p + 1), .left)) := by
        dsimp only [dtmRewindWork]; cases ht : s.workTape j (p + 1) with
        | bos => exact absurd ht hnb | blank => rfl | b0 => rfl | b1 => rfl
      refine .step (fun _ => hle) hδ ?_
      have hnext : applyStep w ((mkState1 s.inHead (p + 1) (s.workTape j)).withState ()) () .stay
          (fun _ => (s.workTape j (p + 1), .left)) = (mkState1 s.inHead p (s.workTape j)).withState () := by
        simp only [applyStep, mkState1, TMState.withState, moveInHead, moveWorkHead, Nat.add_sub_cancel]
        congr 1; funext i q; simp only [writeCell]; by_cases hq : q = p + 1 <;> simp [hq]
      rw [hnext]; exact ihp (by omega) (fun q hq1 hq2 => hne' q hq1 (by omega))
  exact ⟨(), haux (s.workHead j) (hS j) hne⟩

/-- Input-head primitives: step right, test `.bit true`, test `≠ .eos`, rewind to `.bos`. -/
def dtmInRight (t : Nat) : DTM Bool t where
  start := false
  delta q _ syms := match q with
    | false => .cont true .right (keepTapes syms)
    | true => .halt true

/-- Returns `true` iff `readInput w inHead = .bit true`. -/
def dtmReadInBit (t : Nat) : DTM Unit t where
  start := ()
  delta _ a _ := .halt (match a with | .bit true => true | _ => false)

/-- Returns `true` iff `readInput w inHead ≠ .eos`. -/
def dtmInNotEos (t : Nat) : DTM Unit t where
  start := ()
  delta _ a _ := .halt (match a with | .eos => false | _ => true)

/-- Rewinds `inHead` left until `.bos`, preserving all work tapes. -/
def dtmRewindIn (t : Nat) : DTM Unit t where
  start := ()
  delta _ a syms := match a with
    | .bos => .halt true
    | _ => .cont () .left (keepTapes syms)

/-- Correctness of `dtmInRight`. -/
theorem dtmInRight_runs {t : Nat} (w : List Bool) (Sp : Nat) (s : TMState t)
    (hSp : ∀ j, s.workHead j ≤ Sp) :
    dtmRuns (dtmInRight t) w Sp 1 s
      { inHead := moveInHead w.length s.inHead .right, workHead := s.workHead, workTape := s.workTape }
      true := by
  refine ⟨true, .step hSp (show (dtmInRight t).delta (dtmInRight t).start _ _ =
      .cont true .right (keepTapes (fun j => s.workTape j (s.workHead j))) from rfl) ?_⟩
  have hstep : applyStep w (s.withState (dtmInRight t).start) true .right
      (keepTapes (fun j => s.workTape j (s.workHead j))) =
      (TMState.mk (moveInHead w.length s.inHead .right) s.workHead s.workTape).withState true := by
    simp only [applyStep, TMState.withState, keepTapes, moveWorkHead]
    congr 1; funext j p; simp only [writeCell]; by_cases hp : p = s.workHead j <;> simp [hp]
  rw [hstep]; exact .halt hSp rfl

/-- Correctness of `dtmRewindIn`. -/
theorem dtmRewindIn_runs {t : Nat} (w : List Bool) (Sp : Nat) (s : TMState t)
    (hSp : ∀ j, s.workHead j ≤ Sp) :
    dtmRuns (dtmRewindIn t) w Sp s.inHead s
      { inHead := 0, workHead := s.workHead, workTape := s.workTape } true := by
  have haux : ∀ pos, (dtmRewindIn t).Exec w Sp pos
      ((TMState.mk pos s.workHead s.workTape).withState ())
      ((TMState.mk 0 s.workHead s.workTape).withState ()) true := by
    intro pos; induction pos with
    | zero => exact .halt hSp (by simp [dtmRewindIn, TMState.withState, readInput])
    | succ p ihp =>
      have hδ : (dtmRewindIn t).delta () (readInput w (p + 1)) (fun j => s.workTape j (s.workHead j)) =
          .cont () .left (keepTapes (fun j => s.workTape j (s.workHead j))) := by
        by_cases hp : p < w.length <;> simp [dtmRewindIn, readInput, hp]
      refine .step hSp hδ ?_
      have hstep : applyStep w ((TMState.mk (p + 1) s.workHead s.workTape).withState ())
          () .left (keepTapes (fun j => s.workTape j (s.workHead j))) =
          (TMState.mk p s.workHead s.workTape).withState () := by
        simp only [applyStep, TMState.withState, keepTapes, moveInHead, moveWorkHead, Nat.add_sub_cancel]
        congr 1; funext j q; simp only [writeCell]; by_cases hq : q = s.workHead j <;> simp [hq]
      rw [hstep]; exact ihp
  exact ⟨(), haux s.inHead⟩

/-- Computes `n = w.length` (`TapeVal _ (Nat.log2 n + 1) n`) on tape `0` (for `n ≥ 1`). -/
def dtmComputeLen :=
  dtmSeq (dtmInRight 1)
    (dtmSeq (dtmWhile (dtmInNotEos 1) (dtmSeq dtmIncExt (dtmInRight 1))) (dtmRewindIn 1))

/-- Monotonicity of `Nat.log2`. -/
theorem nat_log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; exact Nat.zero_le _
  · apply Classical.byContradiction; intro hlt
    have h1 : b < 2 ^ (Nat.log2 b + 1) := Nat.lt_log2_self
    have h2 : 2 ^ (Nat.log2 b + 1) ≤ 2 ^ Nat.log2 a := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 2 ^ Nat.log2 a ≤ a := Nat.log2_self_le ha
    omega

/-- Exact bit width `lenWidth n := Nat.log2 n + 1` of `n ≥ 1`. -/
def lenWidth (n : Nat) : Nat := Nat.log2 n + 1

/-- Width bound `n < 2 ^ lenWidth n` and `lenWidth n ≤ bitWidth n`. -/
theorem lt_two_pow_lenWidth {n : Nat} (_ : 0 < n) :
    n < 2 ^ lenWidth n ∧ lenWidth n ≤ bitWidth n :=
  ⟨Nat.lt_log2_self, by
    unfold lenWidth bitWidth; exact Nat.add_le_add_right (nat_log2_mono (Nat.le_succ n)) 1⟩

/-- Width of `v` after `v` calls to `dtmIncExt`: `0` if `v = 0`, else `Nat.log2 v + 1`. -/
def incWidth (v : Nat) : Nat := if v = 0 then 0 else Nat.log2 v + 1

/-- Recurrence for `incWidth (v + 1)`. -/
theorem incWidth_succ (v : Nat) :
    incWidth (v + 1) = if v + 1 = 2 ^ incWidth v then incWidth v + 1 else incWidth v := by
  unfold incWidth; cases v with
  | zero => decide
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hhi : m + 1 < 2 ^ (Nat.log2 (m + 1) + 1) := Nat.lt_log2_self
    by_cases heq : m + 2 = 2 ^ (Nat.log2 (m + 1) + 1)
    · simp only [heq, ↓reduceIte]; rw [Nat.log2_two_pow]
    · simp only [heq, ↓reduceIte]
      have hle1 := nat_log2_mono (show m + 1 ≤ m + 2 by omega)
      have hle2 : Nat.log2 (m + 2) < Nat.log2 (m + 1) + 1 := by
        apply Classical.byContradiction; intro hge
        have h1 : 2 ^ (Nat.log2 (m + 1) + 1) ≤ 2 ^ Nat.log2 (m + 2) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : 2 ^ Nat.log2 (m + 2) ≤ m + 2 := Nat.log2_self_le (by omega)
        omega
      have : Nat.log2 (m + 2) = Nat.log2 (m + 1) := by omega
      exact congrArg (· + 1) this

/-- Lifted correctness of `dtmComputeLen` on tape `j` for nonempty `w`. -/
theorem dtmComputeLen_lift {t : Nat} (j : Fin t) (w : List Bool) (Sp : Nat) (s : TMState t)
    (hn : 0 < w.length) (hS : ∀ r, s.workHead r ≤ Sp) (hSp : lenWidth w.length + 1 ≤ Sp)
    (hin : s.inHead = 0) (hj : s.workHead j = 0) (ht : TapeBlank (s.workTape j)) :
    ∃ steps ≤ 4 * (w.length + 1) * (lenWidth w.length + 3), ∃ t',
      TapeVal t' (lenWidth w.length) w.length ∧
      dtmRuns (dtmLift1 j dtmComputeLen) w Sp steps s (s.setTape j t') true := by
  have hloop : ∀ (rem : Nat) (s₀ : TMState 1), rem ≤ w.length →
      s₀.inHead = w.length - rem + 1 → s₀.workHead 0 = 0 →
      TapeVal (s₀.workTape 0) (incWidth (w.length - rem)) (w.length - rem) →
      ∃ steps ≤ rem * (2 * lenWidth w.length + 8), ∃ t',
        TapeVal t' (lenWidth w.length) w.length ∧
        dtmRuns (dtmWhile (dtmInNotEos 1) (dtmSeq dtmIncExt (dtmInRight 1))) w Sp steps s₀
          { inHead := w.length + 1, workHead := fun _ => 0, workTape := fun _ => t' } false := by
    intro rem; induction rem with
    | zero =>
      intro s₀ _ hih hhh htv
      simp only [Nat.sub_zero] at hih htv
      have hW : incWidth w.length = lenWidth w.length := by
        unfold incWidth lenWidth; simp [Nat.ne_of_gt hn]
      rw [hW] at htv
      refine ⟨0, Nat.zero_le _, s₀.workTape 0, htv, ?_⟩
      have hcond : dtmRuns (dtmInNotEos 1) w Sp 0 s₀ s₀ false :=
        ⟨(), .halt (fun i => by
          have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
          simp only [TMState.withState, hi, hhh]; exact Nat.zero_le Sp)
          (by simp [dtmInNotEos, TMState.withState, hih, readInput])⟩
      have hseq : TMState.mk (w.length + 1) (fun _ => 0) (fun _ => s₀.workTape 0) = s₀ := by
        ext
        · exact hih.symm
        · next i => match i with | ⟨0, _⟩ => exact hhh.symm
        · next i p => match i with | ⟨0, _⟩ => rfl
      rw [hseq]; exact dtmRuns_while_stop hcond
    | succ r ihr =>
      intro s₀ hr hih hhh htv
      have hlt : w.length - (r + 1) < w.length := by omega
      have hcond : dtmRuns (dtmInNotEos 1) w Sp 0 s₀ s₀ true :=
        ⟨(), .halt (fun i => by
          have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
          simp only [TMState.withState, hi, hhh]; exact Nat.zero_le Sp)
          (by simp [dtmInNotEos, TMState.withState, hih, readInput, hlt])⟩
      have hincW_le : incWidth (w.length - (r + 1)) ≤ lenWidth w.length := by
        unfold incWidth lenWidth; split
        · exact Nat.zero_le _
        · have := nat_log2_mono (show w.length - (r + 1) ≤ w.length by omega); omega
      obtain ⟨t₁, ht₁, hinc⟩ := dtmIncExt_runs w Sp _ _ s₀ (by omega) hhh htv
      rw [← incWidth_succ] at ht₁
      let s₁ : TMState 1 := TMState.mk s₀.inHead (fun _ => 0) (fun _ => t₁)
      have hr1 := dtmInRight_runs w Sp s₁ (fun _ => Nat.zero_le _)
      have hmv : moveInHead w.length s₀.inHead .right = w.length - r + 1 := by
        simp only [moveInHead, hih, show w.length - (r + 1) + 1 ≤ w.length by omega, ↓reduceIte]; omega
      let s₂ : TMState 1 := TMState.mk (w.length - r + 1) (fun _ => 0) (fun _ => t₁)
      have hr1' : dtmRuns (dtmInRight 1) w Sp 1 s₁ s₂ true := by simpa [s₁, s₂, hmv] using hr1
      have hsub : w.length - (r + 1) + 1 = w.length - r := by omega
      rw [hsub] at ht₁
      obtain ⟨steps', hst', t', ht', hrest⟩ := ihr s₂ (by omega) rfl rfl ht₁
      refine ⟨0 + 1 + (2 * incWidth (w.length - (r + 1)) + 2 + 1 + 1) + 1 + steps', ?_, t', ht',
        dtmRuns_while_step hcond (dtmRuns_seq hinc hr1') hrest⟩
      have : (r + 1) * (2 * lenWidth w.length + 8) =
          r * (2 * lenWidth w.length + 8) + (2 * lenWidth w.length + 8) := by rw [Nat.add_mul, Nat.one_mul]
      omega
  let s0 := s.restrict (fun _ : Fin 1 => j)
  have hr0 := dtmInRight_runs w Sp s0 (fun _ => by simp [s0, TMState.restrict, hj])
  have hmv0 : moveInHead w.length s0.inHead .right = 1 := by simp [moveInHead, s0, TMState.restrict, hin]
  let s1 : TMState 1 := TMState.mk 1 (fun _ => 0) (fun _ => s.workTape j)
  have hr0' : dtmRuns (dtmInRight 1) w Sp 1 s0 s1 true := by
    have h1 : TMState.mk (moveInHead w.length s0.inHead .right) s0.workHead s0.workTape = s1 := by
      ext
      · exact hmv0
      · next i => simp [s0, s1, TMState.restrict, hj]
      · next i p => rfl
    rwa [h1] at hr0
  have htv0 : TapeVal (s1.workTape 0) (incWidth (w.length - w.length)) (w.length - w.length) := by
    simp only [Nat.sub_self, incWidth, ↓reduceIte]
    exact ⟨by decide, ht.1, fun i => i.elim0, fun p hp => ht.2 p hp⟩
  obtain ⟨stL, hstL, t', ht', hL⟩ := hloop w.length s1 (Nat.le_refl _) (by simp [s1]) rfl htv0
  let s2 : TMState 1 := { inHead := w.length + 1, workHead := fun _ => 0, workTape := fun _ => t' }
  have hrew := dtmRewindIn_runs w Sp s2 (fun _ => Nat.zero_le _)
  refine ⟨1 + 1 + (stL + 1 + (w.length + 1)), ?_, t', ht',
    dtmRuns_lift1_setTape hS hj (by simpa [dtmComputeLen, hin] using dtmRuns_seq hr0' (dtmRuns_seq hL hrew))⟩
  have h1 : w.length * (2 * lenWidth w.length + 8) ≤ w.length * (4 * lenWidth w.length + 11) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : 4 * (w.length + 1) * (lenWidth w.length + 3) =
      w.length * (4 * lenWidth w.length + 11) + w.length + (4 * lenWidth w.length + 12) := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
    have h4 : 4 * w.length * lenWidth w.length = w.length * (4 * lenWidth w.length) := by
      rw [Nat.mul_comm 4 w.length, Nat.mul_assoc]
    have h3 : 4 * w.length * 3 = w.length * 11 + w.length := by
      rw [Nat.mul_comm 4 w.length, Nat.mul_assoc]; omega
    omega
  omega

/-- 2-tape gadget reading `w[x]` given `x < w.length` on tape `0` and scratch tape `1` (restored
to `TapeBlank`). -/
def dtmReadInputBit :=
  dtmSeq dtmZero
    (dtmSeq (dtmInRight 2)
      (dtmSeq (dtmWhile (dtmNeg dtmEq) (dtmSeq (dtmLift1 ⟨1, by decide⟩ dtmInc) (dtmInRight 2)))
        (dtmSaveOut (dtmReadInBit 2) (dtmSeq (dtmRewindIn 2) (dtmLift1 ⟨1, by decide⟩ dtmErase)))))

/-- Lifted correctness of `dtmReadInputBit` on distinct tapes `r, tmp` (preserving `s`). -/
theorem dtmReadInputBit_lift {t : Nat} {r tmp : Fin t} (hne : r ≠ tmp) (w : List Bool)
    (Sp W x : Nat) (s : TMState t) (hx : x < w.length) (hS : ∀ q, s.workHead q ≤ Sp)
    (hSp : W + 1 ≤ Sp) (hin : s.inHead = 0) (hr : s.workHead r = 0) (htmp : s.workHead tmp = 0)
    (ht0 : TapeVal (s.workTape r) W x) (ht1 : TapeBlank (s.workTape tmp)) :
    ∃ steps ≤ (x + 2) * (6 * W + 16),
      dtmRuns (dtmLift2 r tmp dtmReadInputBit) w Sp steps s s (w[x]'hx) := by
  let f : Fin 2 → Fin t := fun i => if i.val = 0 then r else tmp
  let s0 : TMState 2 := s.restrict f
  have hs0S : ∀ q : Fin 2, s0.workHead q ≤ Sp := fun q => by
    match q with | ⟨0, _⟩ => simp [s0, TMState.restrict, f, hr] | ⟨1, _⟩ => simp [s0, TMState.restrict, f, htmp]
  have hs0_0 : s0.workHead 0 = 0 := hr
  have hs0_1 : s0.workHead 1 = 0 := htmp
  have hpre1 := tapeBlank_ready ht1 W
  have hzraw := dtmScan2_runs () (fun _ _ _ => ((), false)) (fun _ => true) w Sp W s0
    _ (fun i => symToBool (s.workTape tmp (i.val + 1))) hSp hs0_0 hs0_1 ht0.2 hpre1.1 (fun _ => rfl) hpre1.2
  dsimp only at hzraw
  obtain ⟨t1z', ht1z'b, hz'⟩ := hzraw
  rw [scan2Fold_zero] at ht1z'b
  have ht1z' : TapeVal t1z' W 0 := ⟨Nat.two_pow_pos W, by
    have : (fun i : Fin W => decide ((0 / 2 ^ i.val) % 2 = 1)) = fun _ => false := by funext i; simp
    rwa [this]⟩
  let s1 : TMState 2 := {
    inHead := 0
    workHead := fun _ => 0
    workTape := fun j => if j.val = 0 then s.workTape r else t1z' }
  have hz1 : dtmRuns dtmZero w Sp (2 * W + 2) s0 s1 true := by
    simpa [dtmZero, s1, s0, TMState.restrict, f, hin] using hz'
  have hr0 := dtmInRight_runs w Sp s1 (fun _ => Nat.zero_le _)
  let s2 : TMState 2 := { inHead := 1, workHead := fun _ => 0, workTape := s1.workTape }
  have hr0' : dtmRuns (dtmInRight 2) w Sp 1 s1 s2 true := by
    simpa [s1, s2, moveInHead] using hr0
  have hloop : ∀ (rem : Nat) (t1 : Nat → TapeSym), rem ≤ x → TapeVal t1 W (x - rem) →
      ∃ stL ≤ rem * (4 * W + 10) + (2 * W + 3), ∃ t1e, TapeVal t1e W x ∧
        dtmRuns (dtmWhile (dtmNeg dtmEq) (dtmSeq (dtmLift1 ⟨1, by decide⟩ dtmInc) (dtmInRight 2)))
          w Sp stL
          (TMState.mk (x - rem + 1) (fun _ => 0) (fun j => if j.val = 0 then s.workTape r else t1))
          (TMState.mk (x + 1) (fun _ => 0) (fun j => if j.val = 0 then s.workTape r else t1e)) false := by
    intro rem; induction rem with
    | zero =>
      intro t1 _ htv
      simp only [Nat.sub_zero] at htv ⊢
      let sc : TMState 2 := TMState.mk (x + 1) (fun _ => 0)
        (fun j => if j.val = 0 then s.workTape r else t1)
      have heq_raw := dtmScan2_runs true (fun eq a b => (eq && (a == b), b)) id w Sp W sc
        (fun i => decide ((x / 2 ^ i.val) % 2 = 1))
        (fun i => decide ((x / 2 ^ i.val) % 2 = 1)) hSp
        rfl rfl ht0.2 htv.2.1 (fun i => by simp [sc, htv.2.2.1 i]) htv.2.2.2
      dsimp only at heq_raw
      obtain ⟨t1c, ht1c, hrun_eq⟩ := heq_raw
      rw [scan2Fold_eq] at ht1c hrun_eq
      have ht1eq := tapeBits_ext ht1c htv.2
      have hsc_eq : TMState.mk sc.inHead (fun _ => 0)
          (fun j => if j.val = 0 then sc.workTape 0 else t1c) = sc := by
        ext
        · rfl
        · next j => rfl
        · next j p => match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => simp [sc, ht1eq]
      rw [hsc_eq, bitsToNat_of_val ht0.1] at hrun_eq
      have hrun_eq' : dtmRuns dtmEq w Sp (2 * W + 2) sc sc true := by
        simpa [dtmEq] using hrun_eq
      have hneg := dtmRuns_neg (fun _ => Nat.zero_le _) hrun_eq'
      exact ⟨2 * W + 2 + 1, by omega, t1, htv, dtmRuns_while_stop hneg⟩
    | succ k ihk =>
      intro t1 hk htv
      let sc : TMState 2 := TMState.mk (x - (k + 1) + 1) (fun _ => 0)
        (fun j => if j.val = 0 then s.workTape r else t1)
      have heq_raw := dtmScan2_runs true (fun eq a b => (eq && (a == b), b)) id w Sp W sc
        (fun i => decide ((x / 2 ^ i.val) % 2 = 1))
        (fun i => decide (((x - (k + 1)) / 2 ^ i.val) % 2 = 1)) hSp
        rfl rfl ht0.2 htv.2.1 (fun i => by simp [sc, htv.2.2.1 i]) htv.2.2.2
      dsimp only at heq_raw
      obtain ⟨t1c, ht1c, hrun_eq⟩ := heq_raw
      rw [scan2Fold_eq] at ht1c hrun_eq
      have ht1eq := tapeBits_ext ht1c htv.2
      have hsc_eq : TMState.mk sc.inHead (fun _ => 0)
          (fun j => if j.val = 0 then sc.workTape 0 else t1c) = sc := by
        ext
        · rfl
        · next j => rfl
        · next j p => match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => simp [sc, ht1eq]
      rw [hsc_eq, bitsToNat_of_val ht0.1, bitsToNat_of_val htv.1,
        decide_eq_false (show x ≠ x - (k + 1) by omega)] at hrun_eq
      have hrun_eq' : dtmRuns dtmEq w Sp (2 * W + 2) sc sc false := by
        simpa [dtmEq] using hrun_eq
      have hneg := dtmRuns_neg (fun _ => Nat.zero_le _) hrun_eq'
      obtain ⟨t1', ht1', hinc⟩ := dtmInc_lift ⟨1, by decide⟩ w Sp W (x - (k + 1)) sc
        (fun _ => Nat.zero_le _) hSp rfl htv
      have hlt_pow : x - (k + 1) + 1 < 2 ^ W := by have := ht0.1; omega
      rw [Nat.mod_eq_of_lt hlt_pow, show x - (k + 1) + 1 = x - k by omega] at ht1'
      let sc1 : TMState 2 := TMState.mk (x - (k + 1) + 1) (fun _ => 0)
        (fun j => if j.val = 0 then s.workTape r else t1')
      have hset1 : sc.setTape ⟨1, by decide⟩ t1' = sc1 := by
        ext
        · rfl
        · next j => rfl
        · next j p => match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      rw [hset1] at hinc
      have hmv : moveInHead w.length sc1.inHead .right = x - k + 1 := by
        simp only [moveInHead, sc1, show x - (k + 1) + 1 ≤ w.length by omega, ↓reduceIte]; omega
      let sc2 : TMState 2 := TMState.mk (x - k + 1) (fun _ => 0)
        (fun j => if j.val = 0 then s.workTape r else t1')
      have hri : dtmRuns (dtmInRight 2) w Sp 1 sc1 sc2 true := by
        simpa [sc1, sc2, hmv] using dtmInRight_runs w Sp sc1 (fun _ => Nat.zero_le _)
      obtain ⟨stR, hstR, t1e, ht1e, hrest⟩ := ihk t1' (by omega) ht1'
      refine ⟨(2 * W + 2 + 1) + 1 + (2 * W + 2 + 1 + 1) + 1 + stR, ?_, t1e, ht1e,
        dtmRuns_while_step hneg (dtmRuns_seq hinc hri) hrest⟩
      have : (k + 1) * (4 * W + 10) = k * (4 * W + 10) + (4 * W + 10) := by rw [Nat.add_mul, Nat.one_mul]
      omega
  obtain ⟨stL, hstL, t1e, ht1e, hL⟩ := hloop x t1z' (Nat.le_refl x) (by simpa [Nat.sub_self] using ht1z')
  let s3 : TMState 2 := TMState.mk (x + 1) (fun _ => 0)
    (fun j => if j.val = 0 then s.workTape r else t1e)
  have hL' : dtmRuns (dtmWhile (dtmNeg dtmEq) (dtmSeq (dtmLift1 ⟨1, by decide⟩ dtmInc) (dtmInRight 2)))
      w Sp stL s2 s3 false := by simpa [s2, s1, s3, Nat.sub_self] using hL
  have hread : dtmRuns (dtmReadInBit 2) w Sp 0 s3 s3 (w[x]'hx) := by
    refine ⟨(), .halt (fun _ => Nat.zero_le _) ?_⟩
    simp only [dtmReadInBit, TMState.withState, s3, readInput, hx, ↓reduceDIte]; cases w[x]'hx <;> rfl
  let s4 : TMState 2 := { inHead := 0, workHead := fun _ => 0, workTape := s3.workTape }
  have hrew : dtmRuns (dtmRewindIn 2) w Sp (x + 1) s3 s4 true :=
    dtmRewindIn_runs w Sp s3 (fun _ => Nat.zero_le _)
  obtain ⟨tBlank, htBlank, her⟩ := dtmErase_lift ⟨1, by decide⟩ w Sp W s4 _
    (fun _ => Nat.zero_le _) hSp rfl ht1e.2
  have hback : s4.setTape ⟨1, by decide⟩ tBlank = s0 := by
    ext
    · exact hin.symm
    · next j => match j with | ⟨0, _⟩ => exact hr.symm | ⟨1, _⟩ => exact htmp.symm
    · next j p => match j with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ =>
        simp only [TMState.setTape, ↓reduceIte, s0, TMState.restrict, f, Nat.one_ne_zero]
        by_cases hp : p = 0
        · subst hp; rw [htBlank.1, ht1.1]
        · rw [htBlank.2 p (by omega), ht1.2 p (by omega)]
  rw [hback] at her
  have hclean := dtmRuns_saveOut hs0S hread (dtmRuns_seq hrew her)
  refine ⟨(2 * W + 2) + 1 + (1 + 1 + (stL + 1 + (0 + 1 + ((x + 1) + 1 + (2 * W + 2) + 1 + 0)))), ?_,
    dtmRuns_lift2_keep hne hS (dtmRuns_seq hz1 (dtmRuns_seq hr0' (dtmRuns_seq hL' hclean)))⟩
  have ha : x * (4 * W + 10) ≤ x * (6 * W + 15) := Nat.mul_le_mul_left x (by omega)
  have hb : (x + 2) * (6 * W + 16) = x * (6 * W + 15) + x + (12 * W + 32) := by
    rw [Nat.add_mul, Nat.mul_add x (6 * W + 15) 1, Nat.mul_one]; omega
  omega

/-! ### Section 2.3: Canonical Tape Encodings & Exact Tuple Operators -/

/-- Canonical blank work tape (cell `0 = bos`, cells `> 0 = blank`). -/
def blankTape : Nat → TapeSym := fun p => if p = 0 then .bos else .blank

/-- Canonical `L`-bit work tape holding `bits : Fin L → Bool`. -/
def bitsTape (L : Nat) (bits : Fin L → Bool) : Nat → TapeSym :=
  fun p => if hp : p = 0 then .bos else if h : p ≤ L then boolToSym (bits ⟨p - 1, by omega⟩) else .blank

/-- Canonical `W`-bit work tape holding natural number `v`. -/
def valTape (W v : Nat) : Nat → TapeSym :=
  bitsTape W (fun i => decide ((v / 2 ^ i.val) % 2 = 1))

/-- `blankTape` satisfies `TapeBlank`. -/
theorem blankTape_spec : TapeBlank blankTape := ⟨rfl, fun p hp => by simp [blankTape, Nat.ne_of_gt hp]⟩

/-- Every `TapeBlank` tape equals `blankTape`. -/
theorem tapeBlank_eq {t : Nat → TapeSym} (h : TapeBlank t) : t = blankTape := by
  funext p; by_cases hp : p = 0
  · subst hp; exact h.1
  · simp [blankTape, hp, h.2 p (by omega)]

/-- `bitsTape L b` satisfies `TapeBits _ L b`. -/
theorem bitsTape_spec (L : Nat) (b : Fin L → Bool) : TapeBits (bitsTape L b) L b :=
  ⟨rfl, fun i => by simp [bitsTape, show i.val + 1 ≤ L by omega],
   fun p hp => by simp [bitsTape, show p ≠ 0 by omega, show ¬(p ≤ L) by omega]⟩

/-- Every `TapeBits _ L b` tape equals `bitsTape L b`. -/
theorem tapeBits_eq {t : Nat → TapeSym} {L : Nat} {b : Fin L → Bool} (h : TapeBits t L b) :
    t = bitsTape L b := tapeBits_ext h (bitsTape_spec L b)

/-- `valTape W v` satisfies `TapeVal _ W v` whenever `v < 2 ^ W`. -/
theorem valTape_spec {W v : Nat} (hv : v < 2 ^ W) : TapeVal (valTape W v) W v :=
  ⟨hv, bitsTape_spec W _⟩

/-- Every `TapeVal _ W v` tape equals `valTape W v`. -/
theorem tapeVal_eq {t : Nat → TapeSym} {W v : Nat} (h : TapeVal t W v) : t = valTape W v :=
  tapeBits_eq h.2

/-- Writes `u : Tuple n k` canonically into tapes `ts : Fin k → Fin t`. -/
def setTuple {n k t : Nat} (s : TMState t) (W : Nat) (ts : Fin k → Fin t) (u : Tuple n k) :
    TMState t where
  inHead := s.inHead
  workHead := s.workHead
  workTape r := match (List.finRange k).find? (fun i => decide (ts i = r)) with
    | some i => valTape W (u i).val | none => s.workTape r

/-- Erases tapes `ts : Fin k → Fin t` to `blankTape`. -/
def eraseTuple {k t : Nat} (s : TMState t) (ts : Fin k → Fin t) : TMState t where
  inHead := s.inHead
  workHead := s.workHead
  workTape r := match (List.finRange k).find? (fun i => decide (ts i = r)) with
    | some _ => blankTape | none => s.workTape r

private theorem find?_ts_eq {k t : Nat} {ts : Fin k → Fin t} (hinj : ∀ i j, ts i = ts j → i = j)
    (i : Fin k) : (List.finRange k).find? (fun a => decide (ts a = ts i)) = some i := by
  cases h : (List.finRange k).find? (fun a => decide (ts a = ts i)) with
  | none => exact absurd (decide_eq_true rfl) (List.find?_eq_none.mp h i (List.mem_finRange i))
  | some a =>
    have ha : ts a = ts i := of_decide_eq_true (List.find?_some (p := fun a => decide (ts a = ts i)) h)
    rw [hinj a i ha]

/-- Lookup at `ts i` inside `setTuple`. -/
theorem setTuple_at {n k t : Nat} {ts : Fin k → Fin t} (hinj : ∀ i j, ts i = ts j → i = j)
    (s : TMState t) (W : Nat) (u : Tuple n k) (i : Fin k) :
    (setTuple s W ts u).workTape (ts i) = valTape W (u i).val := by
  simp [setTuple, find?_ts_eq hinj i]

/-- Lookup outside `range ts` inside `setTuple`. -/
theorem setTuple_other {n k t : Nat} {ts : Fin k → Fin t} (s : TMState t) (W : Nat)
    (u : Tuple n k) {r : Fin t} (hr : ∀ i, r ≠ ts i) :
    (setTuple s W ts u).workTape r = s.workTape r := by
  have hnone : (List.finRange k).find? (fun a => decide (ts a = r)) = none :=
    List.find?_eq_none.mpr fun a _ => by simp [(hr a).symm]
  simp [setTuple, hnone]

/-- Lookup at `ts i` inside `eraseTuple`. -/
theorem eraseTuple_at {k t : Nat} {ts : Fin k → Fin t} (hinj : ∀ i j, ts i = ts j → i = j)
    (s : TMState t) (i : Fin k) : (eraseTuple s ts).workTape (ts i) = blankTape := by
  simp [eraseTuple, find?_ts_eq hinj i]

/-- Lookup outside `range ts` inside `eraseTuple`. -/
theorem eraseTuple_other {k t : Nat} {ts : Fin k → Fin t} (s : TMState t) {r : Fin t}
    (hr : ∀ i, r ≠ ts i) : (eraseTuple s ts).workTape r = s.workTape r := by
  have hnone : (List.finRange k).find? (fun a => decide (ts a = r)) = none :=
    List.find?_eq_none.mpr fun a _ => by simp [(hr a).symm]
  simp [eraseTuple, hnone]

/-- Overwriting a `setTuple` on the same indices replaces the tuple cleanly. -/
theorem setTuple_setTuple {n k t : Nat} {ts : Fin k → Fin t} (s : TMState t) (W : Nat)
    (u₁ u₂ : Tuple n k) : setTuple (setTuple s W ts u₁) W ts u₂ = setTuple s W ts u₂ := by
  ext
  · rfl
  · next r => rfl
  · next r p =>
    simp only [setTuple]
    cases (List.finRange k).find? (fun i => decide (ts i = r)) <;> rfl

/-- Erasing a `setTuple` restores `s` when `ts` were initially `blankTape`. -/
theorem eraseTuple_setTuple {n k t : Nat} {ts : Fin k → Fin t} (s : TMState t) (W : Nat)
    (u : Tuple n k) (hblk : ∀ i, s.workTape (ts i) = blankTape) :
    eraseTuple (setTuple s W ts u) ts = s := by
  ext
  · rfl
  · next r => rfl
  · next r p =>
    simp only [eraseTuple, setTuple]
    cases h : (List.finRange k).find? (fun i => decide (ts i = r)) with
    | none => rfl
    | some i =>
      have hi : ts i = r := of_decide_eq_true (List.find?_some (p := fun a => decide (ts a = r)) h)
      rw [← hi, hblk i]

/-- Head-tail decomposition of `setTuple` on `k + 1` injective indices. -/
theorem setTuple_cons {n k t : Nat} {ts : Fin (k + 1) → Fin t}
    (hinj : ∀ i j, ts i = ts j → i = j) (s : TMState t) (W : Nat) (u : Tuple n (k + 1)) :
    setTuple (s.setTape (ts 0) (valTape W (u 0).val)) W
      (fun i : Fin k => ts i.succ) (fun i => u i.succ) = setTuple s W ts u := by
  have hinj' : ∀ i j : Fin k, ts i.succ = ts j.succ → i = j :=
    fun _ _ h => Fin.ext (Nat.succ.inj (congrArg Fin.val (hinj _ _ h)))
  ext
  · rfl
  · next r => rfl
  · next r p =>
    by_cases h0 : r = ts 0
    · subst h0
      have hne : ∀ i : Fin k, ts 0 ≠ ts i.succ := fun i h => by
        have := hinj 0 i.succ h; simp [Fin.ext_iff] at this
      rw [setTuple_other _ _ _ hne, setTuple_at hinj]; simp [TMState.setTape]
    · by_cases hs : ∃ i : Fin k, r = ts i.succ
      · obtain ⟨i, rfl⟩ := hs
        rw [setTuple_at hinj', setTuple_at hinj]
      · have hne1 : ∀ i : Fin k, r ≠ ts i.succ := fun i h => hs ⟨i, h⟩
        have hne2 : ∀ i : Fin (k + 1), r ≠ ts i := fun i => Fin.cases h0 hne1 i
        rw [setTuple_other _ _ _ hne1, setTuple_other _ _ _ hne2]; simp [TMState.setTape, h0]

/-- Head-tail decomposition of `eraseTuple` on `k + 1` injective indices. -/
theorem eraseTuple_cons {k t : Nat} {ts : Fin (k + 1) → Fin t}
    (hinj : ∀ i j, ts i = ts j → i = j) (s : TMState t) :
    eraseTuple (s.setTape (ts 0) blankTape) (fun i : Fin k => ts i.succ) = eraseTuple s ts := by
  have hinj' : ∀ i j : Fin k, ts i.succ = ts j.succ → i = j :=
    fun _ _ h => Fin.ext (Nat.succ.inj (congrArg Fin.val (hinj _ _ h)))
  ext
  · rfl
  · next r => rfl
  · next r p =>
    by_cases h0 : r = ts 0
    · subst h0
      have hne : ∀ i : Fin k, ts 0 ≠ ts i.succ := fun i h => by
        have := hinj 0 i.succ h; simp [Fin.ext_iff] at this
      rw [eraseTuple_other _ hne, eraseTuple_at hinj]; simp [TMState.setTape]
    · by_cases hs : ∃ i : Fin k, r = ts i.succ
      · obtain ⟨i, rfl⟩ := hs; rw [eraseTuple_at hinj', eraseTuple_at hinj]
      · have hne1 : ∀ i : Fin k, r ≠ ts i.succ := fun i h => hs ⟨i, h⟩
        have hne2 : ∀ i : Fin (k + 1), r ≠ ts i := fun i => Fin.cases h0 hne1 i
        rw [eraseTuple_other _ hne1, eraseTuple_other _ hne2]; simp [TMState.setTape, h0]

/-- Sets `k` tapes `ts` to `0` (`ofLexIdx 0`) using width reference `nTape`. -/
def dtmTupleZero {t : Nat} (nTape : Fin t) : ∀ {k : Nat}, (Fin k → Fin t) →
    Σ Q : Type, FinStates Q × DTM Q t
  | 0, _ => ⟨Unit, inferInstance, dtmConst t true⟩
  | _ + 1, ts =>
    let ⟨_, _, Mr⟩ := dtmTupleZero nTape (fun i => ts i.succ)
    ⟨_, inferInstance, dtmSeq (dtmLift2 nTape (ts 0) dtmZero) Mr⟩

/-- Copies `k` tapes `src` to `dst`. -/
def dtmTupleCopy {t : Nat} : ∀ {k : Nat}, (Fin k → Fin t) → (Fin k → Fin t) →
    Σ Q : Type, FinStates Q × DTM Q t
  | 0, _, _ => ⟨Unit, inferInstance, dtmConst t true⟩
  | _ + 1, src, dst =>
    let ⟨_, _, Mr⟩ := dtmTupleCopy (fun i => src i.succ) (fun i => dst i.succ)
    ⟨_, inferInstance, dtmSeq (dtmLift2 (src 0) (dst 0) dtmCopy) Mr⟩

/-- Tests equality of two `k`-tuples `a, b`, preserving all tapes. -/
def dtmTupleEq {t : Nat} : ∀ {k : Nat}, (Fin k → Fin t) → (Fin k → Fin t) →
    Σ Q : Type, FinStates Q × DTM Q t
  | 0, _, _ => ⟨Unit, inferInstance, dtmConst t true⟩
  | _ + 1, a, b =>
    let ⟨_, _, Mr⟩ := dtmTupleEq (fun i => a i.succ) (fun i => b i.succ)
    ⟨_, inferInstance, dtmIte (dtmLift2 (a 0) (b 0) dtmEq) Mr (dtmConst t false)⟩

/-- Erases `k` tapes `ts` to `blankTape`. -/
def dtmTupleErase {t : Nat} : ∀ {k : Nat}, (Fin k → Fin t) → Σ Q : Type, FinStates Q × DTM Q t
  | 0, _ => ⟨Unit, inferInstance, dtmConst t true⟩
  | _ + 1, ts =>
    let ⟨_, _, Mr⟩ := dtmTupleErase (fun i => ts i.succ)
    ⟨_, inferInstance, dtmSeq (dtmLift1 (ts 0) dtmErase) Mr⟩

/-- Increments `k`-tuple `ts` in `lexIdx` order mod `n^k` (reference `nTape`), returning overflow. -/
def dtmTupleInc {t : Nat} (nTape : Fin t) : ∀ {k : Nat}, (Fin k → Fin t) →
    Σ Q : Type, FinStates Q × DTM Q t
  | 0, _ => ⟨Unit, inferInstance, dtmConst t true⟩
  | _ + 1, ts =>
    let ⟨_, _, Mr⟩ := dtmTupleInc nTape (fun i => ts i.succ)
    ⟨_, inferInstance,
      dtmSeq (dtmLift1 (ts 0) dtmInc)
        (dtmIte (dtmLift2 nTape (ts 0) dtmEq)
          (dtmSeq (dtmLift2 nTape (ts 0) dtmZero) Mr) (dtmConst t false))⟩

/-- Exact canonical correctness of `dtmTupleZero`. -/
theorem dtmTupleZero_runs {t : Nat} (nTape : Fin t) :
    ∀ {k : Nat} (ts : Fin k → Fin t) (w : List Bool) (Sp W n : Nat) (s : TMState t) (hn : 0 < n),
      (∀ i, nTape ≠ ts i) → (∀ i j, ts i = ts j → i = j) →
      (∀ r, s.workHead r ≤ Sp) → W + 1 ≤ Sp → s.workHead nTape = 0 →
      TapeVal (s.workTape nTape) W n →
      (∀ i, s.workHead (ts i) = 0 ∧ TapeReady (s.workTape (ts i)) W) →
      ∃ steps ≤ k * (2 * W + 4),
        dtmRuns (dtmTupleZero nTape ts).2.2 w Sp steps s (setTuple s W ts (ofLexIdx n hn k 0)) true
  | 0, ts, w, Sp, W, n, s, hn, _, _, hS, _, _, _, _ => by
    have heq : setTuple s W ts (ofLexIdx n hn 0 0) = s := by ext <;> simp [setTuple]
    rw [heq]; exact ⟨0, Nat.zero_le _, dtmRuns_const true w Sp s hS⟩
  | k + 1, ts, w, Sp, W, n, s, hn, hneN, hinj, hS, hSp, hN0, htN, hpre => by
    obtain ⟨t0, ht0, hz0⟩ := dtmZero_lift (hneN 0) w Sp W s _ hS hSp hN0
      (hpre 0).1 htN.2 (hpre 0).2
    rw [tapeVal_eq ht0] at hz0
    let s1 := s.setTape (ts 0) (valTape W 0)
    have hne0 : ∀ i : Fin k, ts i.succ ≠ ts 0 := fun i h => by
      have := hinj i.succ 0 h; simp [Fin.ext_iff] at this
    obtain ⟨stR, hstR, hr⟩ := dtmTupleZero_runs nTape (fun i => ts i.succ) w Sp W n s1 hn
      (fun i => hneN i.succ) (fun _ _ h => Fin.ext (Nat.succ.inj (congrArg Fin.val (hinj _ _ h))))
      hS hSp hN0 (by simpa [s1, TMState.setTape, hneN 0] using htN)
      (fun i => by simpa [s1, TMState.setTape, hne0 i] using hpre i.succ)
    have hcons : setTuple s1 W (fun i : Fin k => ts i.succ) (ofLexIdx n hn k 0) =
        setTuple s W ts (ofLexIdx n hn (k + 1) 0) := by
      simpa [s1, ofLexIdx, consTuple, Nat.zero_mod, Nat.zero_div] using
        setTuple_cons hinj s W (ofLexIdx n hn (k + 1) 0)
    rw [hcons] at hr
    refine ⟨(2 * W + 2) + 1 + stR, ?_, dtmRuns_seq hz0 hr⟩
    have : (k + 1) * (2 * W + 4) = k * (2 * W + 4) + (2 * W + 4) := by rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Exact canonical correctness of `dtmTupleCopy`. -/
theorem dtmTupleCopy_runs {t : Nat} :
    ∀ {k : Nat} (src dst : Fin k → Fin t) (w : List Bool) (Sp W n : Nat) (s : TMState t)
      (u : Tuple n k), (∀ i j, src i ≠ dst j) → (∀ i j, dst i = dst j → i = j) →
      (∀ r, s.workHead r ≤ Sp) → W + 1 ≤ Sp →
      (∀ i, s.workHead (src i) = 0 ∧ TapeVal (s.workTape (src i)) W (u i).val) →
      (∀ i, s.workHead (dst i) = 0 ∧ TapeReady (s.workTape (dst i)) W) →
      ∃ steps ≤ k * (2 * W + 4),
        dtmRuns (dtmTupleCopy src dst).2.2 w Sp steps s (setTuple s W dst u) true
  | 0, _, dst, w, Sp, W, _, s, u, _, _, hS, _, _, _ => by
    have heq : setTuple s W dst u = s := by ext <;> simp [setTuple]
    rw [heq]; exact ⟨0, Nat.zero_le _, dtmRuns_const true w Sp s hS⟩
  | k + 1, src, dst, w, Sp, W, n, s, u, hdisj, hinj, hS, hSp, hu, hpre => by
    obtain ⟨t0, ht0, hc0⟩ := dtmCopy_lift (hdisj 0 0) w Sp W s _ hS hSp
      (hu 0).1 (hpre 0).1 (hu 0).2.2 (hpre 0).2
    rw [tapeBits_eq ht0] at hc0
    let s1 := s.setTape (dst 0) (valTape W (u 0).val)
    have hne0 : ∀ i : Fin k, dst i.succ ≠ dst 0 := fun i h => by
      have := hinj i.succ 0 h; simp [Fin.ext_iff] at this
    obtain ⟨stR, hstR, hr⟩ := dtmTupleCopy_runs (fun i => src i.succ) (fun i => dst i.succ)
      w Sp W n s1 (fun i => u i.succ) (fun i j => hdisj i.succ j.succ)
      (fun _ _ h => Fin.ext (Nat.succ.inj (congrArg Fin.val (hinj _ _ h)))) hS hSp
      (fun i => by simpa [s1, TMState.setTape, hdisj i.succ 0] using hu i.succ)
      (fun i => by simpa [s1, TMState.setTape, hne0 i] using hpre i.succ)
    rw [setTuple_cons hinj s W u] at hr
    refine ⟨(2 * W + 2) + 1 + stR, ?_, dtmRuns_seq hc0 hr⟩
    have : (k + 1) * (2 * W + 4) = k * (2 * W + 4) + (2 * W + 4) := by rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Exact correctness of `dtmTupleEq`: returns `tupleEq u v`, preserving `s` identically. -/
theorem dtmTupleEq_runs {t : Nat} :
    ∀ {k : Nat} (a b : Fin k → Fin t) (w : List Bool) (Sp W n : Nat) (s : TMState t)
      (u v : Tuple n k), (∀ i, a i ≠ b i) → (∀ r, s.workHead r ≤ Sp) → W + 1 ≤ Sp →
      (∀ i, s.workHead (a i) = 0 ∧ TapeVal (s.workTape (a i)) W (u i).val) →
      (∀ i, s.workHead (b i) = 0 ∧ TapeVal (s.workTape (b i)) W (v i).val) →
      ∃ steps ≤ k * (2 * W + 4), dtmRuns (dtmTupleEq a b).2.2 w Sp steps s s (tupleEq u v)
  | 0, _, _, w, Sp, _, _, s, u, v, _, hS, _, _, _ => by
    rw [(tupleEq_eq_true u v).mpr (funext fun i => i.elim0)]
    exact ⟨0, Nat.zero_le _, dtmRuns_const true w Sp s hS⟩
  | k + 1, a, b, w, Sp, W, n, s, u, v, hne, hS, hSp, hu, hv => by
    have heq0 := dtmEq_lift (hne 0) w Sp W s _ _ hS hSp
      (hu 0).1 (hv 0).1 (hu 0).2.2 (hv 0).2.2
    rw [bitsToNat_of_val (hu 0).2.1, bitsToNat_of_val (hv 0).2.1] at heq0
    by_cases h0 : (u 0).val = (v 0).val
    · rw [decide_eq_true h0] at heq0
      obtain ⟨stR, hstR, hr⟩ := dtmTupleEq_runs (fun i => a i.succ) (fun i => b i.succ) w Sp W n s
        (fun i => u i.succ) (fun i => v i.succ) (fun i => hne i.succ) hS hSp
        (fun i => hu i.succ) (fun i => hv i.succ)
      have hres : tupleEq (fun i : Fin k => u i.succ) (fun i : Fin k => v i.succ) = tupleEq u v := by
        apply Bool.eq_iff_iff.mpr; simp only [tupleEq_eq_true]
        exact ⟨fun h => funext fun i => Fin.cases (Fin.ext h0) (fun j => congrFun h j) i,
          fun h => funext fun j => congrFun h j.succ⟩
      rw [hres] at hr
      refine ⟨(2 * W + 2) + 1 + stR, ?_, dtmRuns_ite heq0 hr⟩
      have : (k + 1) * (2 * W + 4) = k * (2 * W + 4) + (2 * W + 4) := by rw [Nat.add_mul, Nat.one_mul]
      omega
    · rw [decide_eq_false h0] at heq0
      have hnev : tupleEq u v = false := by
        cases h : tupleEq u v with
        | false => rfl
        | true => exact absurd (congrArg Fin.val (congrFun ((tupleEq_eq_true u v).mp h) 0)) h0
      rw [hnev]
      refine ⟨(2 * W + 2) + 1 + 0, ?_, dtmRuns_ite heq0 (dtmRuns_const false w Sp s hS)⟩
      have : (k + 1) * (2 * W + 4) = k * (2 * W + 4) + (2 * W + 4) := by rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Exact canonical correctness of `dtmTupleErase`. -/
theorem dtmTupleErase_runs {t : Nat} :
    ∀ {k : Nat} (ts : Fin k → Fin t) (w : List Bool) (Sp W : Nat) (s : TMState t)
      (bits : Fin k → Fin W → Bool), (∀ i j, ts i = ts j → i = j) →
      (∀ r, s.workHead r ≤ Sp) → W + 1 ≤ Sp →
      (∀ i, s.workHead (ts i) = 0 ∧ TapeBits (s.workTape (ts i)) W (bits i)) →
      ∃ steps ≤ k * (2 * W + 4), dtmRuns (dtmTupleErase ts).2.2 w Sp steps s (eraseTuple s ts) true
  | 0, ts, w, Sp, _, s, _, _, hS, _, _ => by
    have heq : eraseTuple s ts = s := by ext <;> simp [eraseTuple]
    rw [heq]; exact ⟨0, Nat.zero_le _, dtmRuns_const true w Sp s hS⟩
  | k + 1, ts, w, Sp, W, s, bits, hinj, hS, hSp, hpre => by
    obtain ⟨t0, ht0, he0⟩ := dtmErase_lift (ts 0) w Sp W s (bits 0) hS hSp (hpre 0).1 (hpre 0).2
    rw [tapeBlank_eq ht0] at he0
    let s1 := s.setTape (ts 0) blankTape
    have hne0 : ∀ i : Fin k, ts i.succ ≠ ts 0 := fun i h => by
      have := hinj i.succ 0 h; simp [Fin.ext_iff] at this
    obtain ⟨stR, hstR, hr⟩ := dtmTupleErase_runs (fun i => ts i.succ) w Sp W s1 (fun i => bits i.succ)
      (fun _ _ h => Fin.ext (Nat.succ.inj (congrArg Fin.val (hinj _ _ h)))) hS hSp
      (fun i => by simpa [s1, TMState.setTape, hne0 i] using hpre i.succ)
    rw [eraseTuple_cons hinj s] at hr
    refine ⟨(2 * W + 2) + 1 + stR, ?_, dtmRuns_seq he0 hr⟩
    have : (k + 1) * (2 * W + 4) = k * (2 * W + 4) + (2 * W + 4) := by rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Exact canonical correctness of `dtmTupleInc`: advances `u` mod `n^k`, returning overflow. -/
theorem dtmTupleInc_runs {t : Nat} (nTape : Fin t) :
    ∀ {k : Nat} (ts : Fin k → Fin t) (w : List Bool) (Sp W n : Nat) (s : TMState t)
      (hn : 0 < n) (u : Tuple n k), (∀ i, nTape ≠ ts i) → (∀ i j, ts i = ts j → i = j) →
      (∀ r, s.workHead r ≤ Sp) → W + 1 ≤ Sp → s.workHead nTape = 0 →
      TapeVal (s.workTape nTape) W n →
      (∀ i, s.workHead (ts i) = 0 ∧ TapeVal (s.workTape (ts i)) W (u i).val) →
      ∃ steps ≤ k * (6 * W + 12),
        dtmRuns (dtmTupleInc nTape ts).2.2 w Sp steps s
          (setTuple s W ts (ofLexIdx n hn k ((lexIdx u + 1) % n ^ k)))
          (decide (lexIdx u + 1 = n ^ k))
  | 0, ts, w, Sp, W, n, s, hn, u, _, _, hS, _, _, _, _ => by
    have heq : setTuple s W ts (ofLexIdx n hn 0 ((lexIdx u + 1) % n ^ 0)) = s := by
      ext <;> simp [setTuple]
    rw [heq]; simp only [lexIdx, Nat.pow_zero, Nat.zero_add, decide_true]
    exact ⟨0, Nat.zero_le _, dtmRuns_const true w Sp s hS⟩
  | k + 1, ts, w, Sp, W, n, s, hn, u, hneN, hinj, hS, hSp, hN0, htN, hu => by
    let u0 := u 0
    let uR : Tuple n k := fun i => u i.succ
    have hlt_pow : u0.val + 1 < 2 ^ W := by have := u0.isLt; have := htN.1; omega
    obtain ⟨t1, ht1, hinc⟩ := dtmInc_lift (ts 0) w Sp W u0.val s hS hSp (hu 0).1 (hu 0).2
    rw [Nat.mod_eq_of_lt hlt_pow] at ht1; rw [tapeVal_eq ht1] at hinc
    let s1 := s.setTape (ts 0) (valTape W (u0.val + 1))
    have hne0 : ∀ i : Fin k, ts i.succ ≠ ts 0 := fun i h => by
      have := hinj i.succ 0 h; simp [Fin.ext_iff] at this
    have heq := dtmEq_lift (hneN 0) w Sp W s1 _ _ hS hSp hN0 (hu 0).1
      (by simpa [s1, TMState.setTape, hneN 0] using htN.2)
      (by simpa [s1, TMState.setTape] using (valTape_spec hlt_pow).2)
    rw [bitsToNat_of_val htN.1, bitsToNat_of_val hlt_pow] at heq
    have hlex_def : lexIdx u = u0.val + n * lexIdx uR := rfl
    by_cases hwrap : n = u0.val + 1
    · rw [decide_eq_true hwrap] at heq
      obtain ⟨tz, htz, hz0⟩ := dtmZero_lift (hneN 0) w Sp W s1 _ hS hSp hN0 (hu 0).1
        (by simpa [s1, TMState.setTape, hneN 0] using htN.2)
        (by simpa [s1, TMState.setTape] using tapeBits_ready (valTape_spec hlt_pow).2)
      rw [tapeVal_eq htz] at hz0
      have hs2eq : s1.setTape (ts 0) (valTape W 0) = s.setTape (ts 0) (valTape W 0) := by
        ext <;> simp [s1, TMState.setTape]; next r p => by_cases h : r = ts 0 <;> simp [h]
      rw [hs2eq] at hz0
      obtain ⟨stR, hstR, hr⟩ := dtmTupleInc_runs nTape (fun i => ts i.succ) w Sp W n
        (s.setTape (ts 0) (valTape W 0)) hn uR (fun i => hneN i.succ)
        (fun _ _ h => Fin.ext (Nat.succ.inj (congrArg Fin.val (hinj _ _ h))))
        hS hSp hN0 (by simpa [TMState.setTape, hneN 0] using htN)
        (fun i => by simpa [TMState.setTape, hne0 i] using hu i.succ)
      have hlex_eq : lexIdx u + 1 = n * (lexIdx uR + 1) := by
        rw [hlex_def, Nat.mul_add, Nat.mul_one]; omega
      have hpow_eq : n ^ (k + 1) = n * n ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hovf : decide (lexIdx uR + 1 = n ^ k) = decide (lexIdx u + 1 = n ^ (k + 1)) := by
        apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, hlex_eq, hpow_eq]
        exact ⟨fun h => by rw [h], fun h => Nat.eq_of_mul_eq_mul_left hn h⟩
      have hmod_mul : (lexIdx u + 1) % n ^ (k + 1) = n * ((lexIdx uR + 1) % n ^ k) := by
        rw [hlex_eq, hpow_eq, Nat.mul_mod_mul_left]
      have hdiv : (lexIdx u + 1) % n ^ (k + 1) / n = (lexIdx uR + 1) % n ^ k := by
        rw [hmod_mul, Nat.mul_div_cancel_left _ hn]
      have hstEq : setTuple (s.setTape (ts 0) (valTape W 0)) W (fun i : Fin k => ts i.succ)
          (ofLexIdx n hn k ((lexIdx uR + 1) % n ^ k)) =
          setTuple s W ts (ofLexIdx n hn (k + 1) ((lexIdx u + 1) % n ^ (k + 1))) := by
        rw [← setTuple_cons hinj s W (ofLexIdx n hn (k + 1) ((lexIdx u + 1) % n ^ (k + 1)))]
        have h0v : (ofLexIdx n hn (k + 1) ((lexIdx u + 1) % n ^ (k + 1)) 0).val = 0 := by
          simp [ofLexIdx, consTuple, hmod_mul, Nat.mul_mod_right]
        have htl : (fun i : Fin k => ofLexIdx n hn (k + 1) ((lexIdx u + 1) % n ^ (k + 1)) i.succ) =
            ofLexIdx n hn k ((lexIdx uR + 1) % n ^ k) := by
          funext i; simp [ofLexIdx, consTuple, hdiv]
        rw [h0v, htl]
      rw [hovf, hstEq] at hr
      refine ⟨(2 * W + 2) + 1 + ((2 * W + 2) + 1 + ((2 * W + 2) + 1 + stR)), ?_,
        dtmRuns_seq hinc (dtmRuns_ite heq (dtmRuns_seq hz0 hr))⟩
      have : (k + 1) * (6 * W + 12) = k * (6 * W + 12) + (6 * W + 12) := by rw [Nat.add_mul, Nat.one_mul]
      omega
    · rw [decide_eq_false hwrap] at heq
      have hlt_u0 : u0.val + 1 < n := by have := u0.isLt; omega
      have hlex_lt : lexIdx u + 1 < n ^ (k + 1) := by
        have h1 : lexIdx uR + 1 ≤ n ^ k := lexIdx_lt uR
        have h2 : n * (lexIdx uR + 1) ≤ n * n ^ k := Nat.mul_le_mul_left n h1
        rw [Nat.mul_add, Nat.mul_one] at h2; rw [hlex_def, Nat.pow_succ, Nat.mul_comm (n ^ k) n]; omega
      rw [decide_eq_false (show lexIdx u + 1 ≠ n ^ (k + 1) by omega), Nat.mod_eq_of_lt hlex_lt]
      have hlex_split : lexIdx u + 1 = (u0.val + 1) + n * lexIdx uR := by rw [hlex_def]; omega
      have hmod : (lexIdx u + 1) % n = u0.val + 1 := by
        rw [hlex_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_u0]
      have hdiv : (lexIdx u + 1) / n = lexIdx uR := by
        rw [hlex_split, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hlt_u0, Nat.zero_add]
      have hs1Eq : s1 = setTuple s W ts (ofLexIdx n hn (k + 1) (lexIdx u + 1)) := by
        ext
        · rfl
        · next r => rfl
        · next r p =>
          by_cases hr : ∃ i, r = ts i
          · obtain ⟨i, rfl⟩ := hr
            rw [setTuple_at hinj]
            refine Fin.cases ?_ (fun a => ?_) i
            · simp [s1, TMState.setTape, ofLexIdx, consTuple, hmod]
            · simp only [s1, TMState.setTape, hne0 a, ↓reduceIte, ofLexIdx, consTuple,
                Fin.cases_succ, hdiv, ofLexIdx_lexIdx hn uR]
              exact congrFun (tapeVal_eq (hu a.succ).2) p
          · have hne : ∀ i, r ≠ ts i := fun i h => hr ⟨i, h⟩
            rw [setTuple_other _ _ _ hne]; simp [s1, TMState.setTape, hne 0]
      rw [← hs1Eq]
      refine ⟨(2 * W + 2) + 1 + ((2 * W + 2) + 1 + 0), ?_,
        dtmRuns_seq hinc (dtmRuns_ite heq (dtmRuns_const false w Sp s1 hS))⟩
      have : (k + 1) * (6 * W + 12) = k * (6 * W + 12) + (6 * W + 12) := by rw [Nat.add_mul, Nat.one_mul]
      omega

/-! ## Section 3: Disjoint-Tuple Commutation, Widening, & Empty-Word Guards -/

/-- Commuting `setTuple` across disjoint index maps. -/
theorem setTuple_comm {n k₁ k₂ t : Nat} {ts₁ : Fin k₁ → Fin t} {ts₂ : Fin k₂ → Fin t}
    (hdisj : ∀ i j, ts₁ i ≠ ts₂ j) (s : TMState t) (W : Nat) (u₁ : Tuple n k₁) (u₂ : Tuple n k₂) :
    setTuple (setTuple s W ts₁ u₁) W ts₂ u₂ = setTuple (setTuple s W ts₂ u₂) W ts₁ u₁ := by
  ext
  · rfl
  · next r => rfl
  · next r p =>
    simp only [setTuple]
    cases h1 : (List.finRange k₁).find? (fun i => decide (ts₁ i = r)) with
    | none =>
      cases (List.finRange k₂).find? (fun j => decide (ts₂ j = r)) <;> rfl
    | some i =>
      cases h2 : (List.finRange k₂).find? (fun j => decide (ts₂ j = r)) with
      | none => rfl
      | some j =>
        have hi : ts₁ i = r := of_decide_eq_true (List.find?_some (p := fun a => decide (ts₁ a = r)) h1)
        have hj : ts₂ j = r := of_decide_eq_true (List.find?_some (p := fun a => decide (ts₂ a = r)) h2)
        exact absurd (hi.trans hj.symm) (hdisj i j)

/-- Commuting `eraseTuple` across disjoint `setTuple`. -/
theorem eraseTuple_setTuple_comm {n k₁ k₂ t : Nat} {ts₁ : Fin k₁ → Fin t} {ts₂ : Fin k₂ → Fin t}
    (hdisj : ∀ i j, ts₁ i ≠ ts₂ j) (s : TMState t) (W : Nat) (u₁ : Tuple n k₁) :
    eraseTuple (setTuple s W ts₁ u₁) ts₂ = setTuple (eraseTuple s ts₂) W ts₁ u₁ := by
  ext
  · rfl
  · next r => rfl
  · next r p =>
    simp only [eraseTuple, setTuple]
    cases h1 : (List.finRange k₁).find? (fun i => decide (ts₁ i = r)) with
    | none =>
      cases (List.finRange k₂).find? (fun j => decide (ts₂ j = r)) <;> rfl
    | some i =>
      cases h2 : (List.finRange k₂).find? (fun j => decide (ts₂ j = r)) with
      | none => rfl
      | some j =>
        have hi : ts₁ i = r := of_decide_eq_true (List.find?_some (p := fun a => decide (ts₁ a = r)) h1)
        have hj : ts₂ j = r := of_decide_eq_true (List.find?_some (p := fun a => decide (ts₂ a = r)) h2)
        exact absurd (hi.trans hj.symm) (hdisj i j)

/-- Widens a `t₁`-tape `NTM` to `t₂ ≥ t₁` tapes. -/
def ntmWiden {Q : Type} {t₁ t₂ : Nat} (h : t₁ ≤ t₂) (M : NTM Q t₁) : NTM Q t₂ :=
  ntmLiftTape (fun i : Fin t₁ => ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩) M

/-- Two-sided widening of a state-preserving `NTM`. -/
theorem ntmComputes_widen_keep {Q : Type} {t₁ t₂ : Nat} (h : t₁ ≤ t₂) {M : NTM Q t₁}
    {w : List Bool} {S : Nat} {s : TMState t₂} {b : Bool} (hS : ∀ r, s.workHead r ≤ S)
    (hM : ntmComputes M w S (s.restrict (fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩))
      (s.restrict (fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩)) b) :
    ntmComputes (ntmWiden h M) w S s s b := by
  have hL := ntmComputes_liftTape (f := fun i : Fin t₁ => ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩)
    (fun _ _ he => Fin.ext (by simpa [Fin.ext_iff] using he)) hS hM
  rwa [TMState.update_self_of_restrict rfl] at hL

/-- Guards a `DTM` against the empty word `w = []`. -/
def dtmGuardEmpty {Q : Type} {t : Nat} (bEmpty : Bool) (M : DTM Q t) :=
  dtmSeq (dtmInRight t)
    (dtmIte (dtmInNotEos t) (dtmSeq (dtmRewindIn t) M) (dtmConst t bEmpty))

/-- Exact specification of `dtmGuardEmpty` on `initTMState t`. -/
theorem dtmGuardEmpty_spec {Q : Type} {t : Nat} (bEmpty : Bool) {M : DTM Q t}
    (w : List Bool) (Sp : Nat) (out : Bool)
    (h0 : w.length = 0 → bEmpty = out)
    (hpos : 0 < w.length → ∃ k s', dtmRuns M w Sp k (initTMState t) s' out) :
    ∃ k s', dtmRuns (dtmGuardEmpty bEmpty M) w Sp k (initTMState t) s' out := by
  have hS0 : ∀ j : Fin t, (initTMState t).workHead j ≤ Sp := fun _ => Nat.zero_le _
  cases hw : w with
  | nil =>
    have hbe : bEmpty = out := h0 (by simp [hw]); subst hbe
    have hr := dtmInRight_runs ([] : List Bool) Sp (initTMState t) hS0
    let s1 : TMState t := TMState.mk 1 (initTMState t).workHead (initTMState t).workTape
    have hr' : dtmRuns (dtmInRight t) [] Sp 1 (initTMState t) s1 true := by
      simpa [s1, moveInHead, initTMState] using hr
    have hcond : dtmRuns (dtmInNotEos t) [] Sp 0 s1 s1 false :=
      ⟨(), .halt hS0 (by simp [dtmInNotEos, TMState.withState, s1, readInput])⟩
    exact ⟨_, s1, dtmRuns_seq hr' (dtmRuns_ite hcond (dtmRuns_const bEmpty [] Sp s1 hS0))⟩
  | cons a as =>
    obtain ⟨k, s', hM⟩ := hpos (by simp [hw])
    rw [hw] at hM
    have hr := dtmInRight_runs (a :: as) Sp (initTMState t) hS0
    let s1 : TMState t := TMState.mk 1 (initTMState t).workHead (initTMState t).workTape
    have hr' : dtmRuns (dtmInRight t) (a :: as) Sp 1 (initTMState t) s1 true := by
      simpa [s1, moveInHead, initTMState] using hr
    have hcond : dtmRuns (dtmInNotEos t) (a :: as) Sp 0 s1 s1 true :=
      ⟨(), .halt hS0 (by simp [dtmInNotEos, TMState.withState, s1, readInput])⟩
    have hrew := dtmRewindIn_runs (a :: as) Sp s1 hS0
    exact ⟨_, s', dtmRuns_seq hr' (dtmRuns_ite hcond (dtmRuns_seq hrew hM))⟩

/-- Guards an `NTM` against words of length `≤ 1` (`[]`, `[false]`, `[true]`), handing `w.length ≥ 2`
to `M` at `initTMState t`. -/
def ntmGuardSmall {Q : Type} {t : Nat} (bNil bF bT : Bool) (M : NTM Q t) :=
  ntmSeq (dtmInRight t).toNTM
    (ntmIte (dtmInNotEos t).toNTM
      (ntmIte (dtmReadInBit t).toNTM
        (ntmSeq (dtmInRight t).toNTM
          (ntmIte (dtmInNotEos t).toNTM (ntmSeq (dtmRewindIn t).toNTM M) (dtmConst t bT).toNTM))
        (ntmSeq (dtmInRight t).toNTM
          (ntmIte (dtmInNotEos t).toNTM (ntmSeq (dtmRewindIn t).toNTM M) (dtmConst t bF).toNTM)))
      (dtmConst t bNil).toNTM)

/-- Exact two-sided specification of `ntmGuardSmall` on `initTMState t`. -/
theorem ntmGuardSmall_spec {Q : Type} {t : Nat} (bNil bF bT : Bool) {M : NTM Q t}
    (w : List Bool) (Sp : Nat) (out : Bool)
    (h0 : w = [] → bNil = out) (hF : w = [false] → bF = out) (hT : w = [true] → bT = out)
    (hge2 : 2 ≤ w.length → ∃ s', ntmComputes M w Sp (initTMState t) s' out) :
    ∃ s', ntmComputes (ntmGuardSmall bNil bF bT M) w Sp (initTMState t) s' out := by
  have hS0 : ∀ j : Fin t, (initTMState t).workHead j ≤ Sp := fun _ => Nat.zero_le _
  let s1 : TMState t := TMState.mk 1 (initTMState t).workHead (initTMState t).workTape
  let s2 : TMState t := TMState.mk 2 (initTMState t).workHead (initTMState t).workTape
  have hr1 : dtmRuns (dtmInRight t) w Sp 1 (initTMState t) s1 true := by
    simpa [s1, moveInHead, initTMState] using dtmInRight_runs w Sp (initTMState t) hS0
  cases hw : w with
  | nil =>
    rw [hw] at hr1
    have hc1 : dtmRuns (dtmInNotEos t) [] Sp 0 s1 s1 false :=
      ⟨(), .halt hS0 (by simp [dtmInNotEos, TMState.withState, s1, readInput])⟩
    rw [← h0 hw]
    exact ⟨s1, ntmComputes_seq (dtmRuns_toNTM_computes hr1)
      (ntmComputes_ite (dtmRuns_toNTM_computes hc1)
        (dtmRuns_toNTM_computes (dtmRuns_const bNil [] Sp s1 hS0)))⟩
  | cons a as =>
    rw [hw] at hr1
    have hc1 : dtmRuns (dtmInNotEos t) (a :: as) Sp 0 s1 s1 true :=
      ⟨(), .halt hS0 (by simp [dtmInNotEos, TMState.withState, s1, readInput])⟩
    have hbit : dtmRuns (dtmReadInBit t) (a :: as) Sp 0 s1 s1 a :=
      ⟨(), .halt hS0 (by cases a <;> simp [dtmReadInBit, TMState.withState, s1, readInput])⟩
    have hr2 : dtmRuns (dtmInRight t) (a :: as) Sp 1 s1 s2 true := by
      simpa [s1, s2, moveInHead] using dtmInRight_runs (a :: as) Sp s1 hS0
    cases as with
    | nil =>
      have hc2 : dtmRuns (dtmInNotEos t) [a] Sp 0 s2 s2 false :=
        ⟨(), .halt hS0 (by simp [dtmInNotEos, TMState.withState, s2, readInput])⟩
      cases a with
      | false =>
        rw [← hF hw]
        exact ⟨s2, ntmComputes_seq (dtmRuns_toNTM_computes hr1)
          (ntmComputes_ite (dtmRuns_toNTM_computes hc1)
            (ntmComputes_ite (dtmRuns_toNTM_computes hbit)
              (ntmComputes_seq (dtmRuns_toNTM_computes hr2)
                (ntmComputes_ite (dtmRuns_toNTM_computes hc2)
                  (dtmRuns_toNTM_computes (dtmRuns_const bF [false] Sp s2 hS0))))))⟩
      | true =>
        rw [← hT hw]
        exact ⟨s2, ntmComputes_seq (dtmRuns_toNTM_computes hr1)
          (ntmComputes_ite (dtmRuns_toNTM_computes hc1)
            (ntmComputes_ite (dtmRuns_toNTM_computes hbit)
              (ntmComputes_seq (dtmRuns_toNTM_computes hr2)
                (ntmComputes_ite (dtmRuns_toNTM_computes hc2)
                  (dtmRuns_toNTM_computes (dtmRuns_const bT [true] Sp s2 hS0))))))⟩
    | cons b bs =>
      obtain ⟨s', hM⟩ := hge2 (by simp [hw]); rw [hw] at hM
      have hc2 : dtmRuns (dtmInNotEos t) (a :: b :: bs) Sp 0 s2 s2 true :=
        ⟨(), .halt hS0 (by simp [dtmInNotEos, TMState.withState, s2, readInput])⟩
      have hrew := dtmRewindIn_runs (a :: b :: bs) Sp s2 hS0
      have hbranch : ∀ bv : Bool, ntmComputes
          (ntmSeq (dtmInRight t).toNTM
            (ntmIte (dtmInNotEos t).toNTM (ntmSeq (dtmRewindIn t).toNTM M) (dtmConst t bv).toNTM))
          (a :: b :: bs) Sp s1 s' out := fun bv =>
        ntmComputes_seq (dtmRuns_toNTM_computes hr2)
          (ntmComputes_ite (E := (dtmConst t bv).toNTM) (dtmRuns_toNTM_computes hc2)
            (ntmComputes_seq (dtmRuns_toNTM_computes hrew) hM))
      exact ⟨s', ntmComputes_seq (dtmRuns_toNTM_computes hr1)
        (ntmComputes_ite (dtmRuns_toNTM_computes hc1)
          (ntmComputes_ite (dtmRuns_toNTM_computes hbit)
            (by cases a with | true => exact hbranch bT | false => exact hbranch bF)))⟩

/-- Widens a `t₁`-tape `DTM` to `t₂ ≥ t₁` tapes (leaving extra tapes untouched). -/
def dtmWiden {Q : Type} {t₁ t₂ : Nat} (h : t₁ ≤ t₂) (M : DTM Q t₁) : DTM Q t₂ :=
  dtmLiftTape (fun i : Fin t₁ => ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩) M

/-- Widening a state-preserving `DTM` preserves `s` identically. -/
theorem dtmRuns_widen_keep {Q : Type} {t₁ t₂ : Nat} (h : t₁ ≤ t₂) {M : DTM Q t₁} {w : List Bool}
    {S k : Nat} {s : TMState t₂} {b : Bool} (hS : ∀ r, s.workHead r ≤ S)
    (hM : dtmRuns M w S k (s.restrict (fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩))
      (s.restrict (fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩)) b) :
    dtmRuns (dtmWiden h M) w S k s s b := by
  have hL := dtmRuns_liftTape (f := fun i : Fin t₁ => ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩)
    (fun _ _ he => Fin.ext (by simpa [Fin.ext_iff] using he)) hS hM
  rwa [TMState.update_self_of_restrict rfl] at hL

/-- Searches `(Fin n)^k` in `lexIdx` order for the first `u` where `M` returns `true`. -/
def dtmTupleFind {Q : Type} {t k : Nat} (nTape : Fin t) (ts : Fin k → Fin t) (M : DTM Q t) :=
  dtmSeq (dtmTupleZero nTape ts).2.2
    (dtmSeq (dtmWhile (dtmIte M (dtmConst t false) (dtmNeg (dtmTupleInc nTape ts).2.2)) (dtmConst t true))
      M)

/-- Exact canonical correctness of `dtmTupleFind` (unbounded steps). -/
theorem dtmTupleFind_runs {Q : Type} {t k : Nat} (nTape : Fin t) (ts : Fin k → Fin t)
    (M : DTM Q t) (w : List Bool) (Sp W n : Nat) (s : TMState t) (hn : 0 < n)
    (P : Tuple n k → Bool) (hW : n < 2 ^ W)
    (hneN : ∀ i, nTape ≠ ts i) (hinj : ∀ i j, ts i = ts j → i = j)
    (hS : ∀ r, s.workHead r ≤ Sp) (hSp : W + 1 ≤ Sp)
    (hN0 : s.workHead nTape = 0) (htN : TapeVal (s.workTape nTape) W n)
    (hpre : ∀ i, s.workHead (ts i) = 0 ∧ TapeReady (s.workTape (ts i)) W)
    (hM : ∀ u : Tuple n k, ∃ st, dtmRuns M w Sp st (setTuple s W ts u) (setTuple s W ts u) (P u)) :
    ∃ steps u', P u' = tupleAny n k P ∧
      dtmRuns (dtmTupleFind nTape ts M) w Sp steps s (setTuple s W ts u') (tupleAny n k P) := by
  obtain ⟨stZ, _, hz⟩ := dtmTupleZero_runs nTape ts w Sp W n s hn hneN hinj hS hSp hN0 htN hpre
  let C := dtmIte M (dtmConst t false) (dtmNeg (dtmTupleInc nTape ts).2.2)
  have hloop : ∀ (rem : Nat), rem ≤ n ^ k → 0 < rem →
      (∀ idx < n ^ k - rem, P (ofLexIdx n hn k idx) = false) →
      ∃ stL u', P u' = tupleAny n k P ∧
        dtmRuns (dtmWhile C (dtmConst t true)) w Sp stL
          (setTuple s W ts (ofLexIdx n hn k (n ^ k - rem))) (setTuple s W ts u') false := by
    intro rem; induction rem with
    | zero => intro _ hpos; omega
    | succ r ihr =>
      intro hr _ hprev
      let uCur := ofLexIdx n hn k (n ^ k - (r + 1))
      have hlex_cur : lexIdx uCur = n ^ k - (r + 1) := lexIdx_ofLexIdx hn (by omega)
      obtain ⟨stM, hMu⟩ := hM uCur
      cases hPu : P uCur with
      | true =>
        rw [hPu] at hMu
        have hany : tupleAny n k P = true := (tupleAny_eq_true n k P).mpr ⟨uCur, hPu⟩
        exact ⟨_, uCur, hPu.trans hany.symm,
          dtmRuns_while_stop (dtmRuns_ite hMu (dtmRuns_const false w Sp _ hS))⟩
      | false =>
        rw [hPu] at hMu
        obtain ⟨stI, _, hinc⟩ := dtmTupleInc_runs nTape ts w Sp W n (setTuple s W ts uCur) hn uCur
          hneN hinj hS hSp hN0 (by rw [setTuple_other s W uCur (fun i => hneN i)]; exact htN)
          (fun i => ⟨(hpre i).1, by rw [setTuple_at hinj]; exact valTape_spec (Nat.lt_trans (uCur i).isLt hW)⟩)
        rw [setTuple_setTuple, hlex_cur] at hinc
        have hneg := dtmRuns_neg (s₂ := setTuple s W ts _) hS hinc
        cases r with
        | zero =>
          have hpow : 0 < n ^ k := Nat.pow_pos hn
          have hovf : n ^ k - (0 + 1) + 1 = n ^ k := by omega
          rw [hovf, decide_eq_true rfl, Bool.not_true, Nat.mod_self] at hneg
          have hall : ∀ idx < n ^ k, P (ofLexIdx n hn k idx) = false := fun idx hlt =>
            if heq : idx = n ^ k - 1 then heq ▸ hPu else hprev idx (by omega)
          have hany : tupleAny n k P = false := by
            cases ha : tupleAny n k P with
            | false => rfl
            | true =>
              obtain ⟨u, hu⟩ := (tupleAny_eq_true n k P).mp ha
              have hf := hall (lexIdx u) (lexIdx_lt u)
              rw [ofLexIdx_lexIdx hn u, hu] at hf; cases hf
          exact ⟨_, ofLexIdx n hn k 0, (hall 0 hpow).trans hany.symm,
            dtmRuns_while_stop (dtmRuns_ite hMu hneg)⟩
        | succ r' =>
          have hsub : (n ^ k - (r' + 1 + 1) + 1) % n ^ k = n ^ k - (r' + 1) := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [decide_eq_false (show n ^ k - (r' + 1 + 1) + 1 ≠ n ^ k by omega),
            Bool.not_false, hsub] at hneg
          obtain ⟨stR, u', hP', hrest⟩ := ihr (by omega) (Nat.zero_lt_succ _) (fun idx hlt =>
            if heq : idx = n ^ k - (r' + 1 + 1) then heq ▸ hPu else hprev idx (by omega))
          exact ⟨_, u', hP',
            dtmRuns_while_step (dtmRuns_ite hMu hneg) (dtmRuns_const true w Sp _ hS) hrest⟩
  obtain ⟨stL, u', hP', hL⟩ := hloop (n ^ k) (Nat.le_refl _) (Nat.pow_pos hn) (fun _ h => by omega)
  rw [Nat.sub_self] at hL
  obtain ⟨stM', hMu'⟩ := hM u'; rw [hP'] at hMu'
  exact ⟨_, u', hP', dtmRuns_seq hz (dtmRuns_seq hL hMu')⟩

/-- Runs `dtmTupleFind` and erases `ts`, restoring `s` identically and returning `tupleAny n k P`. -/
def dtmTupleExists {Q : Type} {t k : Nat} (nTape : Fin t) (ts : Fin k → Fin t) (M : DTM Q t) :=
  dtmSaveOut (dtmTupleFind nTape ts M) (dtmTupleErase ts).2.2

/-- Exact canonical correctness of `dtmTupleExists`. -/
theorem dtmTupleExists_runs {Q : Type} {t k : Nat} (nTape : Fin t) (ts : Fin k → Fin t)
    (M : DTM Q t) (w : List Bool) (Sp W n : Nat) (s : TMState t) (hn : 0 < n)
    (P : Tuple n k → Bool) (hW : n < 2 ^ W)
    (hneN : ∀ i, nTape ≠ ts i) (hinj : ∀ i j, ts i = ts j → i = j)
    (hS : ∀ r, s.workHead r ≤ Sp) (hSp : W + 1 ≤ Sp)
    (hN0 : s.workHead nTape = 0) (htN : TapeVal (s.workTape nTape) W n)
    (hblk : ∀ i, s.workHead (ts i) = 0 ∧ s.workTape (ts i) = blankTape)
    (hM : ∀ u : Tuple n k, ∃ st, dtmRuns M w Sp st (setTuple s W ts u) (setTuple s W ts u) (P u)) :
    ∃ steps, dtmRuns (dtmTupleExists nTape ts M) w Sp steps s s (tupleAny n k P) := by
  obtain ⟨_, u', _, hF⟩ := dtmTupleFind_runs nTape ts M w Sp W n s hn P hW hneN hinj hS hSp hN0 htN
    (fun i => ⟨(hblk i).1, (hblk i).2 ▸ tapeBlank_ready blankTape_spec W⟩) hM
  obtain ⟨_, _, hE⟩ := dtmTupleErase_runs ts w Sp W (setTuple s W ts u')
    (fun i j => decide (((u' i).val / 2 ^ j.val) % 2 = 1)) hinj hS hSp
    (fun i => ⟨(hblk i).1, by rw [setTuple_at hinj]; exact (valTape_spec (Nat.lt_trans (u' i).isLt hW)).2⟩)
  rw [eraseTuple_setTuple s W u' (fun i => (hblk i).2)] at hE
  exact ⟨_, dtmRuns_saveOut hS hF hE⟩

end PNP.Imm87DataComplexityUpperBoundsCore
