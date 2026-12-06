/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Bradley11FramePropagationCore

/-!
# Executable IC3/PDR Soundness, Completeness, Termination & Sharpness (Bradley 2011)

This module constructs a fully executable finite-state IC3/PDR model checker (`ic3Run`,
`ic3Decide`, `ic3DecideFin`, `ic3DecideBit`) following Aaron R. Bradley, *SAT-Based Model
Checking without Unrolling* (VMCAI 2011, LNCS 6538, pp. 70–87,
`doi:10.1007/978-3-642-18275-4_7`; see also Een–Mishchenko–Brayton FMCAD 2011 PDR and Bradley
SAT 2012 *Understanding IC3*) and proves three flagship theorems:

1. **Flagship Theorem 1 (`bradley11_ic3_soundness_completeness_termination`):**
   - **Guaranteed Termination (`ic3Run_spec`):** Using the explicit lexicographic progress measure
     `obligMeasure states frames level = totalFrameCard states frames * (frames.length + 1) + level`
     for recursive proof-obligation blocking, `totalFrameCard states frames` for frontier CTI
     elimination, and the Pigeonhole frame-depth bound `states.length + 1` for the outer loop,
     `ic3Run` never exhausts fuel and always halts with either `IC3Result.safe inv` or
     `IC3Result.counterexample π`.
   - **Soundness of `Safe` (`ic3Decide_sound_safe`):** Every `IC3Result.safe inv` output certifies
     a genuine inductive invariant `IndInvBool ts inv` and unconditional `Safe ts`.
   - **Soundness of `Counterexample` (`ic3Decide_sound_counterexample`):** Every
     `IC3Result.counterexample π` output certifies a concrete counterexample trace
     `ValidCounterexample ts π` from `I` to `¬P` and `¬ Safe ts`.
   - **Exact Bidirectional Equivalence (`ic3Decide_isSafe_iff`):**
     `(ic3Decide states hcomp ts).isSafe = true ↔ Safe ts` (equivalently
     `(∃ inv, ic3Decide states hcomp ts = .safe inv) ↔ Safe ts`).
2. **Flagship Theorem 2 (`bradley11_non_inductive_safety_sharpness`):**
   - Constructs the concrete 4-state transition system `nonIndSafeTS` (`I = {0}`, `0 ↔ 1`,
     `2 ↔ 3`, `P = {0, 1, 2}`): `Safe nonIndSafeTS` holds, yet `¬ IsOneInductive nonIndSafeTS`
     (unreachable CTI `2 → 3`), and even the point-blocking clause `¬2` is not globally
     1-inductive (`3 → 2`), whereas `¬2` IS relatively inductive to `F_0 = I`. Executable
     `ic3DecideFin nonIndSafeTS` automatically strengthens `P` to synthesize the strict
     inductive invariant `Inv = {0, 1} ⊊ P`.
   - On the isomorphic 2-bit bitvector system `nonIndSafeBitTS`, `generalizeBitClause` shrinks
     the 2-literal minterm-blocking clause for `(true, false)` to the 1-literal inductive
     invariant `¬b₀`.
3. **Flagship Theorem 3 (`bradley11_concrete_ic3_execution_witnesses`):**
   - Kernel-checked (`rfl`/`decide`) concrete execution traces of `ic3DecideFin` and
     `ic3DecideBit` on: (a) the non-1-inductive 4-state safe system `nonIndSafeTS`, (b) the
     3-step unsafe chain `chainUnsafeTS` returning exact counterexample `[0, 1, 2, 3]`,
     (c) the 5-state recursive-blocking safe system `multiStepBlockSafeTS` (`2 → 3 → 4`), and
     (d) bitvector inductive generalization on `nonIndSafeBitTS`.
-/

namespace PNP.Bradley11IC3SoundnessTerminationTheorem

open PNP.Bradley11RelativeInductiveCore
open PNP.Bradley11FramePropagationCore

/-! ## Section 1: Executable IC3/PDR Core Loop & Outcome Types -/

/-- Result of attempting to block a proof obligation or clear all frontier CTIs. -/
inductive BlockOutcome (S : Type) where
  -- All targeted obligations were blocked, yielding a strengthened frame trace.
  | blocked (frames : List (StatePred S))
  -- A concrete counterexample trace from `I` to `¬P` was extracted.
  | cex (trace : List S)

/-- Final decision produced by the IC3/PDR model checker. -/
inductive IC3Result (S : Type) where
  -- The system is safe, witnessed by a Boolean inductive invariant `inv`.
  | safe (inv : StatePred S)
  -- The system is unsafe, witnessed by a concrete counterexample trace `trace`.
  | counterexample (trace : List S)

/-- Boolean safety summary of an `IC3Result`. -/
def IC3Result.isSafe {S : Type} : IC3Result S → Bool
  | .safe _ => true
  | .counterexample _ => false

/-- Lexicographic progress measure `(totalFrameCard frames, level)` packed into `ℕ` for
recursive proof-obligation blocking. -/
def obligMeasure {S : Type} (states : List S) (frames : List (StatePred S)) (level : ℕ) : ℕ :=
  totalFrameCard states frames * (frames.length + 1) + level

/-- Recursive fuel-bounded proof-obligation blocker implementing Bradley's `recBlockCube`:
either blocks `ob.state` at `ob.level` via `RelInd` strengthening (after recursively blocking any
predecessor in `F_{ob.level - 1}`), or returns a concrete counterexample trace from `I` to `¬P`. -/
def blockObligFuel {S : Type} [DecidableEq S] (states : List S) (ts : FinTS S) :
    ℕ → List (StatePred S) → Oblig S → Option (BlockOutcome S)
  | 0, _, _ => none
  | fuel + 1, frames, ob =>
    if hi : ob.level < frames.length then
      if !(frames[ob.level]'hi) ob.state then
        some (.blocked frames)
      else if ts.init ob.state then
        some (.cex (ob.state :: ob.suffix))
      else if h0 : ob.level = 0 then
        some (.cex (ob.state :: ob.suffix))
      else
        let prevIdx := ob.level - 1
        have hprev : prevIdx < frames.length := by omega
        match findRelPredecessor states ts (frames[prevIdx]'hprev) ob.state with
        | none =>
          some (.blocked (blockStateAt frames ob.level ob.state))
        | some p =>
          let predOb : Oblig S := ⟨p, prevIdx, ob.state :: ob.suffix⟩
          match blockObligFuel states ts fuel frames predOb with
          | none => none
          | some (.cex π) => some (.cex π)
          | some (.blocked frames₁) =>
            blockObligFuel states ts fuel frames₁ ob
    else
      none

/-- Invokes `blockObligFuel` with its exact guaranteed-termination fuel bound
`obligMeasure states frames ob.level + 1`. -/
def blockOblig {S : Type} [DecidableEq S] (states : List S) (ts : FinTS S)
    (frames : List (StatePred S)) (ob : Oblig S) : Option (BlockOutcome S) :=
  blockObligFuel states ts (obligMeasure states frames ob.level + 1) frames ob

/-- Fuel-bounded frontier CTI elimination loop: repeatedly extracts a CTI `(s, s')` at frontier
`F_k` (`k = frames.length - 1`) and blocks it via `blockOblig`, until either `Post T F_k ⊆ P` or
a counterexample trace is found. -/
def blockFrontierFuel {S : Type} [DecidableEq S] (states : List S) (ts : FinTS S) :
    ℕ → List (StatePred S) → Option (BlockOutcome S)
  | 0, _ => none
  | fuel + 1, frames =>
    if hne : 0 < frames.length then
      let k := frames.length - 1
      have hk : k < frames.length := Nat.sub_lt hne Nat.zero_lt_one
      match findCTI states ts (frames[k]'hk) with
      | none => some (.blocked frames)
      | some (s, s') =>
        match blockOblig states ts frames ⟨s, k, [s']⟩ with
        | none => none
        | some (.cex π) => some (.cex π)
        | some (.blocked frames₁) =>
          blockFrontierFuel states ts fuel frames₁
    else
      none

/-- Invokes `blockFrontierFuel` with its exact guaranteed-termination fuel bound
`totalFrameCard states frames + 1`. -/
def blockFrontier {S : Type} [DecidableEq S] (states : List S) (ts : FinTS S)
    (frames : List (StatePred S)) : Option (BlockOutcome S) :=
  blockFrontierFuel states ts (totalFrameCard states frames + 1) frames

/-- Outer IC3/PDR main loop: checks for an inductive fixpoint `F_{i+1} ⊆ F_i`, eliminates all
frontier CTIs, opens a new frame `F_{k+1} = P`, and runs clause propagation. -/
def ic3LoopFuel {S : Type} [DecidableEq S] (states : List S) (ts : FinTS S) :
    ℕ → List (StatePred S) → Option (IC3Result S)
  | 0, _ => none
  | fuel + 1, frames =>
    match findFixpointFrame states frames with
    | some i =>
      if hi : i < frames.length then some (.safe (frames[i]'hi))
      else none
    | none =>
      match blockFrontier states ts frames with
      | none => none
      | some (.cex π) => some (.counterexample π)
      | some (.blocked frames₁) =>
        let frames₂ := propagateClauses states ts (openFrame ts frames₁)
        ic3LoopFuel states ts fuel frames₂

/-- Complete executable IC3/PDR driver (option-wrapped before discharging non-exhaustion):
performs 0-step (`I ⊆ P`) and 1-step (`I ∧ T → P'`) checks, initializes `[I, P]`, and runs
`ic3LoopFuel` with Pigeonhole fuel `states.length + 1`. -/
def ic3Run {S : Type} [DecidableEq S] (states : List S) (ts : FinTS S) :
    Option (IC3Result S) :=
  match states.find? (fun s => ts.init s && !ts.prop s) with
  | some s => some (.counterexample [s])
  | none =>
    match findCTI states ts ts.init with
    | some (s, s') => some (.counterexample [s, s'])
    | none => ic3LoopFuel states ts (states.length + 1) [ts.init, ts.prop]

/-! ## Section 2: Soundness, Completeness & Termination Proofs -/

/-- Postcondition bundled for a successful proof-obligation block `frames ↦ frames'`. -/
structure BlockedPost {S : Type} (ts : FinTS S) (frames frames' : List (StatePred S))
    (ob : Oblig S) : Prop where
  -- Trace length is preserved.
  len_eq : frames'.length = frames.length
  -- All Bradley trace invariants are preserved.
  trace : FrameTrace ts frames'
  -- Every frame shrinks monotonically (`F'_m ⊆ F_m`).
  sub_all : ∀ (m : ℕ) (hm : m < frames.length),
    predSub (frames'[m]'(len_eq.symm ▸ hm)) (frames[m]'hm)
  -- The target state `ob.state` is now excluded at `ob.level`.
  blocked : ∀ (hi : ob.level < frames'.length), (frames'[ob.level]'hi) ob.state = false

/-- Postcondition bundled for a successful frontier CTI elimination `frames ↦ frames'`. -/
structure FrontierPost {S : Type} (ts : FinTS S) (frames frames' : List (StatePred S)) : Prop where
  -- Trace length is preserved.
  len_eq : frames'.length = frames.length
  -- All Bradley trace invariants are preserved.
  trace : FrameTrace ts frames'
  -- Frontier has no outgoing transitions to `¬P` (`Post T F_k ⊆ P`).
  post_safe : ∀ s s' : S,
    (frames'[frames'.length - 1]'(Nat.sub_lt trace.nonempty Nat.zero_lt_one)) s = true →
    ts.trans s s' = true → ts.prop s' = true

/-- **Recursive Proof-Obligation Blocker Specification (`blockObligFuel_spec`):**
Whenever `obligMeasure states frames ob.level < fuel`, `blockObligFuel` terminates without fuel
exhaustion and returns either a valid counterexample or a `BlockedPost` frame trace. -/
theorem blockObligFuel_spec {S : Type} [DecidableEq S] {states : List S}
    (hcomp : CompleteEnum states) {ts : FinTS S} :
    ∀ (fuel : ℕ) (frames : List (StatePred S)) (ob : Oblig S),
      FrameTrace ts frames →
      ValidOblig ts frames ob →
      obligMeasure states frames ob.level < fuel →
      ∃ out : BlockOutcome S,
        blockObligFuel states ts fuel frames ob = some out ∧
        match out with
        | .cex π => ValidCounterexample ts π
        | .blocked frames' => BlockedPost ts frames frames' ob
  | 0, _, _, _, _, hlt => by omega
  | fuel + 1, frames, ob, htr, hv, hlt => by
    have hi : ob.level < frames.length := hv.level_lt
    unfold blockObligFuel
    simp only [hi, ↓reduceDIte]
    cases hmem : (frames[ob.level]'hi) ob.state with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      exact ⟨.blocked frames, rfl, ⟨rfl, htr, fun _ _ => predSub_refl _, fun _ => hmem⟩⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hinit : ts.init ob.state with
      | true =>
        simp only [↓reduceIte]
        exact ⟨.cex (ob.state :: ob.suffix), rfl, validOblig_counterexample_of_init hv hinit⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h0 : ob.level = 0
        · exfalso
          have hEq := htr.init_eq ob.state
          have hmem0 : (frames[0]'htr.nonempty) ob.state = true := by
            cases ob with
            | mk st lvl suf =>
              dsimp only at h0 hmem
              subst h0
              exact hmem
          rw [hEq, hinit] at hmem0
          cases hmem0
        · simp only [h0, ↓reduceDIte]
          have hprev : ob.level - 1 < frames.length := by omega
          have hprevSucc : (ob.level - 1) + 1 = ob.level := by omega
          have hprevSuccLt : (ob.level - 1) + 1 < frames.length := by omega
          cases hpred : findRelPredecessor states ts (frames[ob.level - 1]'hprev) ob.state with
          | none =>
            have hrel : RelInd ts (frames[ob.level - 1]'hprev) (blockPoint ob.state) :=
              findRelPredecessor_none_relInd hcomp hinit hpred
            have htr' : FrameTrace ts (blockStateAt frames ob.level ob.state) := by
              have h1 := frameTrace_blockStateAt htr hprevSuccLt hrel
              simpa [hprevSucc] using h1
            refine ⟨.blocked (blockStateAt frames ob.level ob.state), rfl,
              ⟨strengthenUpTo_length frames ob.level (blockPoint ob.state), htr', ?_, ?_⟩⟩
            · intro m hm
              exact strengthenUpTo_sub frames ob.level (blockPoint ob.state) m hm
            · intro hi'
              unfold blockStateAt at hi' ⊢
              rw [strengthenUpTo_getElem frames ob.level ob.level hi (blockPoint ob.state)]
              simp [predAnd]
          | some p =>
            simp only
            rcases findRelPredecessor_some hpred with ⟨hFp, _, htp⟩
            let predOb : Oblig S := ⟨p, ob.level - 1, ob.state :: ob.suffix⟩
            have hvPred : ValidOblig ts frames predOb := validOblig_predecessor hv htp
            have hltPred : obligMeasure states frames predOb.level < fuel := by
              unfold obligMeasure at hlt ⊢
              change totalFrameCard states frames * (frames.length + 1) + (ob.level - 1) < fuel
              omega
            rcases blockObligFuel_spec hcomp fuel frames predOb htr hvPred hltPred with
              ⟨out₁, hout₁, hspec₁⟩
            rw [hout₁]
            cases out₁ with
            | cex π =>
              exact ⟨.cex π, rfl, hspec₁⟩
            | blocked frames₁ =>
              simp only
              have hlen₁ : frames₁.length = frames.length := hspec₁.len_eq
              have htr₁ : FrameTrace ts frames₁ := hspec₁.trace
              have hprev₁ : ob.level - 1 < frames₁.length := hlen₁.symm ▸ hprev
              have hblk₁ : (frames₁[ob.level - 1]'hprev₁) p = false := hspec₁.blocked hprev₁
              have hcardLt : totalFrameCard states frames₁ < totalFrameCard states frames := by
                refine totalFrameCard_lt_of_witness states hlen₁ ?_ (ob.level - 1) hprev₁ p
                  (hcomp p) hblk₁ hFp
                intro m hm
                exact hspec₁.sub_all m (hlen₁ ▸ hm)
              have hltRetry : obligMeasure states frames₁ ob.level < fuel := by
                unfold obligMeasure at hlt ⊢
                rw [hlen₁]
                have hmul : (totalFrameCard states frames₁ + 1) * (frames.length + 1) ≤
                    totalFrameCard states frames * (frames.length + 1) :=
                  Nat.mul_le_mul_right (frames.length + 1) hcardLt
                rw [Nat.succ_mul] at hmul
                omega
              have hv₁ : ValidOblig ts frames₁ ob := validOblig_of_length_eq hv hlen₁
              rcases blockObligFuel_spec hcomp fuel frames₁ ob htr₁ hv₁ hltRetry with
                ⟨out₂, hout₂, hspec₂⟩
              rw [hout₂]
              cases out₂ with
              | cex π => exact ⟨.cex π, rfl, hspec₂⟩
              | blocked frames₂ =>
                refine ⟨.blocked frames₂, rfl, ⟨hspec₂.len_eq.trans hlen₁, hspec₂.trace, ?_,
                  hspec₂.blocked⟩⟩
                intro m hm
                have hm₁ : m < frames₁.length := hlen₁.symm ▸ hm
                exact predSub_trans (hspec₂.sub_all m hm₁) (hspec₁.sub_all m hm)

/-- Specification of `blockOblig` (guaranteed termination + invariant preservation). -/
theorem blockOblig_spec {S : Type} [DecidableEq S] {states : List S}
    (hcomp : CompleteEnum states) {ts : FinTS S} {frames : List (StatePred S)}
    {ob : Oblig S} (htr : FrameTrace ts frames) (hv : ValidOblig ts frames ob) :
    ∃ out : BlockOutcome S,
      blockOblig states ts frames ob = some out ∧
      match out with
      | .cex π => ValidCounterexample ts π
      | .blocked frames' => BlockedPost ts frames frames' ob :=
  blockObligFuel_spec hcomp (obligMeasure states frames ob.level + 1) frames ob htr hv
    (Nat.lt_succ_self _)

/-- **Frontier Elimination Specification (`blockFrontierFuel_spec`):**
Whenever `totalFrameCard states frames < fuel`, `blockFrontierFuel` terminates and returns
either a valid counterexample or a `FrontierPost` trace with `Post T F_k ⊆ P`. -/
theorem blockFrontierFuel_spec {S : Type} [DecidableEq S] {states : List S}
    (hcomp : CompleteEnum states) {ts : FinTS S} :
    ∀ (fuel : ℕ) (frames : List (StatePred S)),
      FrameTrace ts frames →
      totalFrameCard states frames < fuel →
      ∃ out : BlockOutcome S,
        blockFrontierFuel states ts fuel frames = some out ∧
        match out with
        | .cex π => ValidCounterexample ts π
        | .blocked frames' => FrontierPost ts frames frames'
  | 0, _, _, hlt => by omega
  | fuel + 1, frames, htr, hlt => by
    unfold blockFrontierFuel
    simp only [htr.nonempty, ↓reduceDIte]
    let k := frames.length - 1
    have hk : k < frames.length := Nat.sub_lt htr.nonempty Nat.zero_lt_one
    cases hcti : findCTI states ts (frames[k]'hk) with
    | none =>
      exact ⟨.blocked frames, rfl, ⟨rfl, htr, findCTI_none hcomp hcti⟩⟩
    | some pair =>
      simp only
      rcases pair with ⟨s, s'⟩
      rcases findCTI_some hcti with ⟨hFs, ht, hbad⟩
      have hv : ValidOblig ts frames ⟨s, k, [s']⟩ := validOblig_of_cti hk ht hbad
      rcases blockOblig_spec hcomp htr hv with ⟨out₁, hout₁, hspec₁⟩
      rw [hout₁]
      cases out₁ with
      | cex π => exact ⟨.cex π, rfl, hspec₁⟩
      | blocked frames₁ =>
        simp only
        have hlen₁ : frames₁.length = frames.length := hspec₁.len_eq
        have htr₁ : FrameTrace ts frames₁ := hspec₁.trace
        have hk₁ : k < frames₁.length := hlen₁.symm ▸ hk
        have hblk₁ : (frames₁[k]'hk₁) s = false := hspec₁.blocked hk₁
        have hcardLt : totalFrameCard states frames₁ < totalFrameCard states frames := by
          refine totalFrameCard_lt_of_witness states hlen₁ ?_ k hk₁ s (hcomp s) hblk₁ hFs
          intro m hm
          exact hspec₁.sub_all m (hlen₁ ▸ hm)
        have hlt₁ : totalFrameCard states frames₁ < fuel := by omega
        rcases blockFrontierFuel_spec hcomp fuel frames₁ htr₁ hlt₁ with ⟨out₂, hout₂, hspec₂⟩
        rw [hout₂]
        cases out₂ with
        | cex π => exact ⟨.cex π, rfl, hspec₂⟩
        | blocked frames₂ =>
          exact ⟨.blocked frames₂, rfl, ⟨hspec₂.len_eq.trans hlen₁, hspec₂.trace, hspec₂.post_safe⟩⟩

/-- Specification of `blockFrontier` (guaranteed termination + `Post T F_k ⊆ P`). -/
theorem blockFrontier_spec {S : Type} [DecidableEq S] {states : List S}
    (hcomp : CompleteEnum states) {ts : FinTS S} {frames : List (StatePred S)}
    (htr : FrameTrace ts frames) :
    ∃ out : BlockOutcome S,
      blockFrontier states ts frames = some out ∧
      match out with
      | .cex π => ValidCounterexample ts π
      | .blocked frames' => FrontierPost ts frames frames' :=
  blockFrontierFuel_spec hcomp (totalFrameCard states frames + 1) frames htr (Nat.lt_succ_self _)

/-- **Outer IC3 Loop Specification (`ic3LoopFuel_spec`):**
Whenever `FrameTrace ts frames` and `states.length + 2 - frames.length < fuel`, `ic3LoopFuel`
terminates without fuel exhaustion and produces a certified `IC3Result`. -/
theorem ic3LoopFuel_spec {S : Type} [DecidableEq S] {states : List S}
    (hcomp : CompleteEnum states) {ts : FinTS S} :
    ∀ (fuel : ℕ) (frames : List (StatePred S)),
      FrameTrace ts frames →
      states.length + 2 - frames.length < fuel →
      ∃ res : IC3Result S,
        ic3LoopFuel states ts fuel frames = some res ∧
        match res with
        | .safe inv => IndInvBool ts inv ∧ Safe ts
        | .counterexample π => ValidCounterexample ts π ∧ ¬ Safe ts
  | 0, _, _, hlt => by omega
  | fuel + 1, frames, htr, hlt => by
    unfold ic3LoopFuel
    cases hfix : findFixpointFrame states frames with
    | some i =>
      rcases findFixpointFrame_some hcomp htr hfix with ⟨hi, _, hInv, hSafe⟩
      have hi0 : i < frames.length := Nat.lt_of_succ_lt hi
      simp only [hi0, ↓reduceDIte]
      exact ⟨.safe (frames[i]'hi0), rfl, hInv, hSafe⟩
    | none =>
      have hlenLe : frames.length ≤ states.length + 1 := by
        by_contra hgt
        rcases findFixpointFrame_some_of_pigeonhole hcomp htr (Nat.lt_of_not_ge hgt) with
          ⟨i, hi⟩
        rw [hi] at hfix
        cases hfix
      rcases blockFrontier_spec hcomp htr with ⟨out, hout, hspec⟩
      rw [hout]
      cases out with
      | cex π =>
        exact ⟨.counterexample π, rfl, hspec, validCounterexample_implies_not_safe hspec⟩
      | blocked frames₁ =>
        have hopen : FrameTrace ts (openFrame ts frames₁) :=
          frameTrace_openFrame hspec.trace hspec.post_safe
        have hprop := propagateClauses_preserves hcomp hopen
        let frames₂ := propagateClauses states ts (openFrame ts frames₁)
        have hlen₂ : frames₂.length = frames.length + 1 := by
          have h1 : frames₂.length = (openFrame ts frames₁).length := hprop.1
          rw [openFrame_length, hspec.len_eq] at h1
          exact h1
        have htr₂ : FrameTrace ts frames₂ := hprop.2.1
        have hlt₂ : states.length + 2 - frames₂.length < fuel := by omega
        exact ic3LoopFuel_spec hcomp fuel frames₂ htr₂ hlt₂

/-- Helper: constructing the initial 2-frame trace `[ts.init, ts.prop]` after 0-step and 1-step
safety checks pass. -/
private theorem initFrameTrace {S : Type} {ts : FinTS S}
    (h0 : ∀ s : S, ts.init s = true → ts.prop s = true)
    (h1 : ∀ s s' : S, ts.init s = true → ts.trans s s' = true → ts.prop s' = true) :
    FrameTrace ts [ts.init, ts.prop] where
  nonempty := by simp
  init_eq _ := rfl
  monotone i hi s hs := by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    exact h0 s hs
  safe i hi s hs := by
    simp only [List.length_cons, List.length_nil] at hi
    match i with
    | 0 => exact h0 s hs
    | 1 => exact hs
  step_overapprox i hi s s' hs ht := by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    exact h1 s s' hs ht

/-- **Complete Specification of `ic3Run` (`ic3Run_spec`):**
On any complete enumeration `states`, `ic3Run states ts` ALWAYS terminates (`≠ none`) and
returns a sound safety/unsafety certificate. -/
theorem ic3Run_spec {S : Type} [DecidableEq S] {states : List S}
    (hcomp : CompleteEnum states) (ts : FinTS S) :
    ∃ res : IC3Result S,
      ic3Run states ts = some res ∧
      match res with
      | .safe inv => IndInvBool ts inv ∧ Safe ts
      | .counterexample π => ValidCounterexample ts π ∧ ¬ Safe ts := by
  unfold ic3Run
  cases h0 : states.find? (fun s => ts.init s && !ts.prop s) with
  | some s =>
    have hs := List.find?_some h0
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hs
    have hcex : ValidCounterexample ts [s] := {
      nonempty := List.cons_ne_nil s []
      init_head := hs.1
      valid_path := trivial
      bad_last := hs.2
    }
    exact ⟨.counterexample [s], rfl, hcex, validCounterexample_implies_not_safe hcex⟩
  | none =>
    have hinitSafe : ∀ s : S, ts.init s = true → ts.prop s = true := by
      intro s his
      have hf := List.find?_eq_none.mp h0 s (hcomp s)
      cases hp : ts.prop s with
      | true => rfl
      | false => simp [his, hp] at hf
    cases h1 : findCTI states ts ts.init with
    | some pair =>
      rcases pair with ⟨s, s'⟩
      rcases findCTI_some h1 with ⟨his, ht, hbad⟩
      have hcex : ValidCounterexample ts [s, s'] := {
        nonempty := List.cons_ne_nil s [s']
        init_head := his
        valid_path := ⟨ht, trivial⟩
        bad_last := hbad
      }
      exact ⟨.counterexample [s, s'], rfl, hcex, validCounterexample_implies_not_safe hcex⟩
    | none =>
      have hstepSafe : ∀ s s' : S, ts.init s = true → ts.trans s s' = true → ts.prop s' = true :=
        findCTI_none hcomp h1
      have htr0 : FrameTrace ts [ts.init, ts.prop] := initFrameTrace hinitSafe hstepSafe
      have hlt0 : states.length + 2 - ([ts.init, ts.prop] : List (StatePred S)).length <
          states.length + 1 := by
        simp
      exact ic3LoopFuel_spec hcomp (states.length + 1) [ts.init, ts.prop] htr0 hlt0

/-- `ic3Run` never returns `none` on any complete enumeration. -/
theorem ic3Run_ne_none {S : Type} [DecidableEq S] {states : List S}
    (hcomp : CompleteEnum states) (ts : FinTS S) : ic3Run states ts ≠ none := by
  rcases ic3Run_spec hcomp ts with ⟨res, hres, _⟩
  rw [hres]
  simp

/-- **Total Executable IC3/PDR Model Checker (`ic3Decide`):**
Extracts the guaranteed `IC3Result` from `ic3Run` using its termination proof `ic3Run_ne_none`.
On concrete finite systems, `ic3Run` reduces by pure structural recursion and `ic3Decide`
reduces directly via `rfl`/`decide`. -/
def ic3Decide {S : Type} [DecidableEq S] (states : List S) (hcomp : CompleteEnum states)
    (ts : FinTS S) : IC3Result S :=
  match h : ic3Run states ts with
  | some r => r
  | none => absurd h (ic3Run_ne_none hcomp ts)

/-- Specialized executable IC3/PDR checker over `Fin n`. -/
def ic3DecideFin {n : ℕ} (ts : FinTS (Fin n)) : IC3Result (Fin n) :=
  ic3Decide (List.finRange n) (completeEnum_finRange n) ts

/-- Specialized executable IC3/PDR checker over `m`-bit Boolean vectors `BitState m`. -/
def ic3DecideBit {m : ℕ} (ts : FinTS (BitState m)) : IC3Result (BitState m) :=
  ic3Decide (allBitStates m) (completeEnum_allBitStates m) ts

/-- Soundness of `ic3Decide = .safe inv`: produces a genuine inductive invariant and `Safe ts`. -/
theorem ic3Decide_sound_safe {S : Type} [DecidableEq S] {states : List S}
    (hcomp : CompleteEnum states) {ts : FinTS S} {inv : StatePred S}
    (h : ic3Decide states hcomp ts = .safe inv) : IndInvBool ts inv ∧ Safe ts := by
  rcases ic3Run_spec hcomp ts with ⟨res, hres, hspec⟩
  have hdec : ic3Decide states hcomp ts = res := by
    unfold ic3Decide
    split
    · next r hr => rw [hres] at hr; cases hr; rfl
    · next hnone => exact absurd hnone (ic3Run_ne_none hcomp ts)
  rw [hdec] at h
  subst h
  exact hspec

/-- Soundness of `ic3Decide = .counterexample π`: produces a valid counterexample trace and
`¬ Safe ts`. -/
theorem ic3Decide_sound_counterexample {S : Type} [DecidableEq S] {states : List S}
    (hcomp : CompleteEnum states) {ts : FinTS S} {π : List S}
    (h : ic3Decide states hcomp ts = .counterexample π) :
    ValidCounterexample ts π ∧ ¬ Safe ts := by
  rcases ic3Run_spec hcomp ts with ⟨res, hres, hspec⟩
  have hdec : ic3Decide states hcomp ts = res := by
    unfold ic3Decide
    split
    · next r hr => rw [hres] at hr; cases hr; rfl
    · next hnone => exact absurd hnone (ic3Run_ne_none hcomp ts)
  rw [hdec] at h
  subst h
  exact hspec

/-- Exact bidirectional equivalence between `ic3Decide`'s `Safe` decision and `Safe ts`. -/
theorem ic3Decide_isSafe_iff {S : Type} [DecidableEq S] {states : List S}
    (hcomp : CompleteEnum states) (ts : FinTS S) :
    (ic3Decide states hcomp ts).isSafe = true ↔ Safe ts := by
  cases h : ic3Decide states hcomp ts with
  | safe inv =>
    simp only [IC3Result.isSafe, true_iff]
    exact (ic3Decide_sound_safe hcomp h).2
  | counterexample π =>
    simp only [IC3Result.isSafe, Bool.false_eq_true, false_iff]
    exact (ic3Decide_sound_counterexample hcomp h).2

/-- Existential form of exact bidirectional equivalence for `ic3Decide`. -/
theorem ic3Decide_exists_safe_iff {S : Type} [DecidableEq S] {states : List S}
    (hcomp : CompleteEnum states) (ts : FinTS S) :
    (∃ inv : StatePred S, ic3Decide states hcomp ts = .safe inv) ↔ Safe ts := by
  constructor
  · rintro ⟨inv, h⟩
    exact (ic3Decide_sound_safe hcomp h).2
  · intro hsafe
    cases h : ic3Decide states hcomp ts with
    | safe inv => exact ⟨inv, rfl⟩
    | counterexample π => exact absurd hsafe (ic3Decide_sound_counterexample hcomp h).2

/-- **Flagship Theorem 1 — Executable IC3/PDR Soundness, Completeness & Termination:**
For every finite symbolic transition system `ts` over a completely enumerated state space
`states`:
1. `ic3Run states ts` terminates without fuel exhaustion (`≠ none`),
2. `ic3Decide states hcomp ts = .safe inv` implies `IndInvBool ts inv ∧ Safe ts`,
3. `ic3Decide states hcomp ts = .counterexample π` implies `ValidCounterexample ts π ∧ ¬ Safe ts`,
4. `(∃ inv, ic3Decide states hcomp ts = .safe inv) ↔ Safe ts` and
   `(ic3Decide states hcomp ts).isSafe = true ↔ Safe ts`. -/
theorem bradley11_ic3_soundness_completeness_termination {S : Type} [DecidableEq S]
    (states : List S) (hcomp : CompleteEnum states) (ts : FinTS S) :
    ic3Run states ts ≠ none ∧
    (∀ inv : StatePred S, ic3Decide states hcomp ts = .safe inv →
      IndInvBool ts inv ∧ Safe ts) ∧
    (∀ π : List S, ic3Decide states hcomp ts = .counterexample π →
      ValidCounterexample ts π ∧ ¬ Safe ts) ∧
    ((∃ inv : StatePred S, ic3Decide states hcomp ts = .safe inv) ↔ Safe ts) ∧
    ((ic3Decide states hcomp ts).isSafe = true ↔ Safe ts) :=
  ⟨ic3Run_ne_none hcomp ts,
   fun _ h => ic3Decide_sound_safe hcomp h,
   fun _ h => ic3Decide_sound_counterexample hcomp h,
   ic3Decide_exists_safe_iff hcomp ts,
   ic3Decide_isSafe_iff hcomp ts⟩

/-! ## Section 3: Non-1-Inductive Safety Sharpness & Concrete `rfl`/`decide` Witnesses -/

/-- Concrete 4-state transition system demonstrating non-1-inductive safety:
`I = {0}`, transitions `0 ↔ 1` and `2 ↔ 3`, safety property `P = {0, 1, 2}` (`s ≠ 3`).
State `2` is an unreachable counterexample to induction (`2 → 3`), and even the point-blocking
clause `¬2` is not globally 1-inductive (`3 → 2`), yet `¬2` IS inductive relative to `F_0 = I`. -/
def nonIndSafeTS : FinTS (Fin 4) where
  init s := s == 0
  trans s s' :=
    (s == 0 && s' == 1) || (s == 1 && s' == 0) ||
    (s == 2 && s' == 3) || (s == 3 && s' == 2)
  prop s := s != 3

/-- Concrete 2-bit bitvector system isomorphic to `nonIndSafeTS`:
bit 0 is preserved (`s' 0 = s 0`), bit 1 flips (`s' 1 = !s 1`), initial state is `(false, false)`,
and safety property is `¬(s 0 ∧ s 1)` (excludes `(true, true)`). -/
def nonIndSafeBitTS : FinTS (BitState 2) where
  init s := !s 0 && !s 1
  trans s s' := (s' 0 == s 0) && (s' 1 == !s 1)
  prop s := !(s 0 && s 1)

/-- The unreachable CTI state `(true, false)` in `nonIndSafeBitTS`. -/
def bitCTIState : BitState 2 :=
  fun i => if i = 0 then true else false

/-- Concrete 4-state unsafe chain system: `I = {0}`, transitions `0 → 1 → 2 → 3`, `P = {s | s ≠ 3}`. -/
def chainUnsafeTS : FinTS (Fin 4) where
  init s := s == 0
  trans s s' := (s == 0 && s' == 1) || (s == 1 && s' == 2) || (s == 2 && s' == 3)
  prop s := s != 3

/-- Concrete 5-state safe system requiring multi-step recursive predecessor blocking:
`I = {0}`, reachable cycle `0 ↔ 1`, unreachable bad chain `2 → 3 → 4`, `P = {s | s ≠ 4}`. -/
def multiStepBlockSafeTS : FinTS (Fin 5) where
  init s := s == 0
  trans s s' :=
    (s == 0 && s' == 1) || (s == 1 && s' == 0) ||
    (s == 2 && s' == 3) || (s == 3 && s' == 4)
  prop s := s != 4

/-- Evaluating `ic3DecideFin nonIndSafeTS` returns `.safe inv` with exact truth table
`(true, true, false, false)`. -/
def nonIndSafeInvTable : Bool × Bool × Bool × Bool :=
  match ic3DecideFin nonIndSafeTS with
  | .safe inv => (inv 0, inv 1, inv 2, inv 3)
  | .counterexample _ => (false, false, false, false)

/-- Kernel-checked (`decide`) confirmation that `ic3DecideFin nonIndSafeTS` synthesizes
`Inv = {0, 1}`. -/
theorem nonIndSafe_ic3_table : nonIndSafeInvTable = (true, true, false, false) := by
  decide

/-- Kernel-checked (`decide`) confirmation that `ic3DecideFin nonIndSafeTS` returns `.safe`. -/
theorem nonIndSafe_ic3_isSafe : (ic3DecideFin nonIndSafeTS).isSafe = true := by
  decide

/-- `nonIndSafeTS` is NOT 1-inductive because `2 ∈ P`, `T 2 3`, and `3 ∉ P`. -/
theorem nonIndSafeTS_not_oneInductive : ¬ IsOneInductive nonIndSafeTS := by
  intro h1
  have h2 : nonIndSafeTS.prop 2 = true := by decide
  have ht : nonIndSafeTS.trans 2 3 = true := by decide
  have h3 : nonIndSafeTS.prop 3 = true := h1.step_closed 2 3 h2 ht
  have hf : nonIndSafeTS.prop 3 = false := by decide
  rw [hf] at h3
  cases h3

/-- The blocking clause `blockPoint (2 : Fin 4)` is NOT globally 1-inductive on `nonIndSafeTS`
because `3 ≠ 2` transitions to `2`, demonstrating the necessity of *relative* inductiveness. -/
theorem nonIndSafeTS_block2_not_oneInductive :
    ¬ IndInvBool nonIndSafeTS (blockPoint (2 : Fin 4)) := by
  intro h1
  have h3 : blockPoint (2 : Fin 4) 3 = true := by decide
  have ht : nonIndSafeTS.trans 3 2 = true := by decide
  have h2 : blockPoint (2 : Fin 4) 2 = true := h1.step_closed 3 2 h3 ht
  simp at h2

/-- Yet `blockPoint (2 : Fin 4)` IS inductive relative to `F_0 = nonIndSafeTS.init`. -/
theorem nonIndSafeTS_block2_relInd_F0 :
    RelInd nonIndSafeTS nonIndSafeTS.init (blockPoint (2 : Fin 4)) :=
  (checkRelInd_eq_true_iff (completeEnum_finRange 4) nonIndSafeTS
    nonIndSafeTS.init (blockPoint (2 : Fin 4))).mp (by decide)

/-- **Flagship Theorem 2 — Non-1-Inductive Safety Sharpness (`P` Is Safe Yet Not 1-Inductive):**
On the concrete 4-state system `nonIndSafeTS`:
1. `Safe nonIndSafeTS` holds,
2. `¬ IsOneInductive nonIndSafeTS` (unreachable CTI `2 → 3` defeats naive 1-induction),
3. `¬ IndInvBool nonIndSafeTS (blockPoint 2)` (even the blocking clause `¬2` is not globally
   1-inductive because `3 → 2`),
4. `RelInd nonIndSafeTS nonIndSafeTS.init (blockPoint 2)` (`¬2` IS relatively inductive to `F_0`),
5. `ic3DecideFin nonIndSafeTS` automatically synthesizes a strictly stronger inductive invariant
   `inv ⊊ P` (`inv 2 = false ∧ P 2 = true`) with exact table `(true, true, false, false)`. -/
theorem bradley11_non_inductive_safety_sharpness :
    Safe nonIndSafeTS ∧
    ¬ IsOneInductive nonIndSafeTS ∧
    ¬ IndInvBool nonIndSafeTS (blockPoint (2 : Fin 4)) ∧
    RelInd nonIndSafeTS nonIndSafeTS.init (blockPoint (2 : Fin 4)) ∧
    ∃ inv : StatePred (Fin 4),
      ic3DecideFin nonIndSafeTS = .safe inv ∧
      IndInvBool nonIndSafeTS inv ∧
      predSub inv nonIndSafeTS.prop ∧
      inv 2 = false ∧ nonIndSafeTS.prop 2 = true ∧
      (inv 0, inv 1, inv 2, inv 3) = (true, true, false, false) := by
  have hsafe : Safe nonIndSafeTS :=
    (ic3Decide_isSafe_iff (completeEnum_finRange 4) nonIndSafeTS).mp nonIndSafe_ic3_isSafe
  rcases (ic3Decide_exists_safe_iff (completeEnum_finRange 4) nonIndSafeTS).mpr hsafe with
    ⟨inv, hinv⟩
  have hsound := ic3Decide_sound_safe (completeEnum_finRange 4) hinv
  have htab : (inv 0, inv 1, inv 2, inv 3) = (true, true, false, false) := by
    have h := nonIndSafe_ic3_table
    unfold nonIndSafeInvTable ic3DecideFin at h
    rw [hinv] at h
    exact h
  have hinv2 : inv 2 = false := by
    have := congrArg (fun p => p.2.2.1) htab
    simpa using this
  exact ⟨hsafe, nonIndSafeTS_not_oneInductive, nonIndSafeTS_block2_not_oneInductive,
    nonIndSafeTS_block2_relInd_F0, inv, hinv, hsound.1, hsound.1.safe_sub, hinv2, rfl, htab⟩

/-- Extracts the counterexample trace from an `IC3Result`, or `none` if `.safe`. -/
def IC3Result.getCounterexample {S : Type} : IC3Result S → Option (List S)
  | .safe _ => none
  | .counterexample π => some π

/-- Kernel-checked (`decide`) witness that `ic3DecideFin chainUnsafeTS` extracts the exact 3-step
counterexample trace `[0, 1, 2, 3]`. -/
theorem chainUnsafe_ic3_cex :
    (ic3DecideFin chainUnsafeTS).getCounterexample = some [0, 1, 2, 3] := by
  decide

/-- Concrete trace soundness for `chainUnsafeTS`: `ic3DecideFin` returns
`.counterexample [0, 1, 2, 3]` and `[0, 1, 2, 3]` is a `ValidCounterexample`. -/
theorem chainUnsafe_ic3_exact :
    ic3DecideFin chainUnsafeTS = .counterexample [0, 1, 2, 3] ∧
    ValidCounterexample chainUnsafeTS [0, 1, 2, 3] ∧
    ¬ Safe chainUnsafeTS := by
  have h := chainUnsafe_ic3_cex
  cases hd : ic3DecideFin chainUnsafeTS with
  | safe inv =>
    rw [hd] at h
    cases h
  | counterexample π =>
    rw [hd] at h
    simp only [IC3Result.getCounterexample, Option.some.injEq] at h
    subst h
    have hsound := ic3Decide_sound_counterexample (completeEnum_finRange 4) hd
    exact ⟨rfl, hsound.1, hsound.2⟩

/-- Truth table of the inductive invariant synthesized by `ic3DecideFin multiStepBlockSafeTS`. -/
def multiStepBlockInvTable : Bool × Bool × Bool × Bool × Bool :=
  match ic3DecideFin multiStepBlockSafeTS with
  | .safe inv => (inv 0, inv 1, inv 2, inv 3, inv 4)
  | .counterexample _ => (false, false, false, false, false)

/-- Kernel-checked (`decide`) confirmation that `ic3DecideFin multiStepBlockSafeTS` recursively
blocks the 2-step unreachable CTI chain `2 → 3 → 4` and synthesizes `Inv = {0, 1}`. -/
theorem multiStepBlockSafe_ic3_table :
    (ic3DecideFin multiStepBlockSafeTS).isSafe = true ∧
    multiStepBlockInvTable = (true, true, false, false, false) := by
  constructor <;> decide

/-- Kernel-checked (`decide`) inductive generalization witness on `nonIndSafeBitTS`:
starting from the 2-literal minterm-blocking clause for CTI `(true, false)`, `generalizeBitClause`
drops the redundant second literal to synthesize the 1-literal inductive invariant `[⟨0, false⟩]`
(`¬b₀`). -/
theorem nonIndSafeBitTS_generalize_witness :
    generalizeBitClause nonIndSafeBitTS nonIndSafeBitTS.init
      (blockCubeClause (pointCube bitCTIState)) = [⟨0, false⟩] ∧
    (ic3DecideBit nonIndSafeBitTS).isSafe = true := by
  constructor <;> decide

/-- **Flagship Theorem 3 — Concrete `rfl`/`decide` IC3 Execution Traces:**
Bundles all four kernel-checked concrete IC3 execution witnesses:
1. Non-1-inductive 4-state safe system (`nonIndSafeTS`) synthesizing `Inv = {0, 1} ⊊ P`,
2. 3-step unsafe chain (`chainUnsafeTS`) extracting exact counterexample `[0, 1, 2, 3]`,
3. 5-state recursive-blocking safe system (`multiStepBlockSafeTS`) synthesizing `Inv = {0, 1}`,
4. 2-bit bitvector system (`nonIndSafeBitTS`) generalizing a 2-literal blocking clause to the
   1-literal inductive invariant `[⟨0, false⟩]` (`¬b₀`) and certifying safety via `ic3DecideBit`. -/
theorem bradley11_concrete_ic3_execution_witnesses :
    (nonIndSafeInvTable = (true, true, false, false) ∧ Safe nonIndSafeTS) ∧
    (ic3DecideFin chainUnsafeTS = .counterexample [0, 1, 2, 3] ∧
      ValidCounterexample chainUnsafeTS [0, 1, 2, 3] ∧ ¬ Safe chainUnsafeTS) ∧
    (multiStepBlockInvTable = (true, true, false, false, false) ∧ Safe multiStepBlockSafeTS) ∧
    (generalizeBitClause nonIndSafeBitTS nonIndSafeBitTS.init
      (blockCubeClause (pointCube bitCTIState)) = [⟨0, false⟩] ∧
      Safe nonIndSafeBitTS) :=
  ⟨⟨nonIndSafe_ic3_table,
    (ic3Decide_isSafe_iff (completeEnum_finRange 4) nonIndSafeTS).mp nonIndSafe_ic3_isSafe⟩,
   chainUnsafe_ic3_exact,
   ⟨multiStepBlockSafe_ic3_table.2,
    (ic3Decide_isSafe_iff (completeEnum_finRange 5) multiStepBlockSafeTS).mp
      multiStepBlockSafe_ic3_table.1⟩,
   ⟨nonIndSafeBitTS_generalize_witness.1,
    (ic3Decide_isSafe_iff (completeEnum_allBitStates 2) nonIndSafeBitTS).mp
      nonIndSafeBitTS_generalize_witness.2⟩⟩

end PNP.Bradley11IC3SoundnessTerminationTheorem
