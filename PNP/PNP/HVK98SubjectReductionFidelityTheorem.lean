/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HVK98SessionTypesDualityCore
import PNP.HVK98LinearChannelProcessCore

/-!
# Subject Reduction, Communication Safety, Session Fidelity, & Non-Dual Sharpness (HVK 1998)

This module proves the three flagship theorems of our formalization of Kohei Honda, Vasco T.
Vasconcelos, and Makoto Kubo's ESOP '98 session-types paper (*"Language primitives and type
discipline for structured communication-based programming"*, LNCS 1381, pp. 122–138, 1998,
`doi:10.1007/bfb0053567`):

1. **Flagship Theorem 1 — Structural Congruence & Subject Reduction (Preservation):**
   - Bidirectional preservation of linear session typing under structural congruence
     (`hvk98_structCong_preserves_typing : StructCong P Q → (HasProcType Θ Γ P ↔ HasProcType Θ Γ Q)`).
   - General labeled Subject Reduction & Lockstep Protocol Advancement
     (`hvk98_labeled_subject_reduction`): for every balanced context `Γ`, every labeled step
     `LStep a P Q` advances `Γ` along `CtxStep Γ a Γ'` while preserving `Balanced Γ'` and
     `HasProcType emptyValCtx Γ' Q`.
   - Exact closed-channel Subject Reduction (`hvk98_subject_reduction`,
     `hvk98_subject_reduction_star`): every internal `Step` / `StepStar` reduction — including
     dual endpoint advancement inside `ν(c⁺, c⁻)` — preserves `HasProcType emptyValCtx Γ` with
     the outer context `Γ` completely unchanged.
2. **Flagship Theorem 2 — Communication Safety & Session Fidelity:**
   - **Direct & Contextual Communication Safety** (`hvk98_directError_impossible`,
     `hvk98_communication_safety`): no well-typed process in a balanced context exhibits any
     protocol error (`¬ HasCommError P`: zero send/send, recv/recv, select/select, branch/branch,
     cross-kind clashes, payload-type mismatches, missing branch labels, stuck expressions, or
     aliased endpoint usage).
   - **Multi-Step Reachability Safety** (`hvk98_multi_step_safety`): every state `Q` reachable
     via `P ⟶* Q` from a well-typed balanced process `P` remains strictly error-free
     (`¬ HasCommError Q`).
   - **Session Fidelity / Protocol Trace Conformance** (`hvk98_session_fidelity_trace`): every
     multi-step labeled execution `LStepStar` projects on each channel endpoint `k` to a valid
     protocol transition sequence `STypeStepStar` matching `Γ k` (and its exact dual on `k.dual`),
     and upon reaching termination yields an accepted complete protocol trace (`AcceptsTrace`).
3. **Flagship Theorem 3 — Non-Dual & Non-Linear Sharpness Counterexamples and Verified Protocol
   Witnesses:**
   - **Non-Dual Endpoint Sharpness** (`hvk98_non_dual_sharpness`): pairing `!Nat.end` with
     `!Nat.end` type-checks individually and in an unbalanced context, yet triggers
     `HasCommError` (`DirectError.sendSend`) and is strictly rejected under `res`.
   - **Payload-Type & Missing-Label Sharpness** (`hvk98_payload_and_label_mismatch_sharpness`):
     transmitting `bool` to a `nat` receiver or selecting an unoffered label triggers
     `HasCommError` and is strictly rejected by `HasProcType`.
   - **Non-Linear Channel Aliasing Sharpness** (`hvk98_non_linear_aliasing_sharpness`):
     duplicating endpoint `0⁺` across two parallel senders triggers `DirectError.dupEndpoint`
     and is strictly untypable in every context `Θ, Γ` (even unbalanced ones).
   - **Concrete `rfl`-Verified Arithmetic RPC & Interactive ATM Session Protocols**
     (`hvk98_verified_protocol_witnesses`): full typing derivations, kernel-checked `isDual` and
     `allTraces` witnesses, `rfl`-verified multi-step executions via `runFuel`, and unconditional
     multi-step safety guarantees.

## Prior Art & Scope

Builds directly on `PNP.HVK98SessionTypesDualityCore` and `PNP.HVK98LinearChannelProcessCore`
following Honda (1993), Honda–Vasconcelos–Kubo (1998), Gay–Hole (2005), and Vasconcelos (2012),
alongside prior proof-assistant developments (Thiemann, Rouvoet, `Actris`, `cslib`). All proofs
are strictly choice-free (`[propext, Quot.sound]`). Deadlock freedom across multiple interleaved
restricted sessions (which requires linear-logic / priority typing beyond HVK98) and recursive /
higher-order delegation sessions are outside this module's scope.
-/

namespace PNP.HVK98SubjectReductionFidelityTheorem

open PNP.HVK98SessionTypesDualityCore
open PNP.HVK98LinearChannelProcessCore

/-! ## Section 1: Flagship Theorem 1 — Structural Congruence & Subject Reduction -/

private theorem endWeaken_recover_res_endpoint {o₁ o₂ : Option SType} {S : SType}
    (hs : SplitAt (some S) o₁ o₂) (hend₂ : IsEndOrNone o₂) :
    o₁ = some S ∨ (o₁ = none ∧ some S = some .end) := by
  cases hs with
  | left _ => exact Or.inl rfl
  | bothEnd => exact Or.inl rfl
  | right _ =>
      cases S with
      | «end» => exact Or.inr ⟨rfl, rfl⟩
      | _ => simp [IsEndOrNone] at hend₂

/-- **Structural Congruence Preservation:** Linear session typing is invariant in both directions
under structural congruence (`StructCong P Q → (HasProcType Θ Γ P ↔ HasProcType Θ Γ Q)`). -/
theorem hvk98_structCong_preserves_typing {P Q : Proc} (hc : StructCong P Q) :
    ∀ {Θ : ValCtx} {Γ : SEnv}, HasProcType Θ Γ P ↔ HasProcType Θ Γ Q := by
  induction hc with
  | refl =>
      intro _ _; exact Iff.rfl
  | symm _ ih =>
      intro Θ Γ; exact (@ih Θ Γ).symm
  | trans _ _ ih₁ ih₂ =>
      intro Θ Γ; exact (@ih₁ Θ Γ).trans (@ih₂ Θ Γ)
  | parCong _ _ ihP ihQ =>
      intro Θ Γ
      constructor
      · intro ht
        cases ht with
        | par hs ht₁ ht₂ => exact .par hs ((@ihP Θ _).mp ht₁) ((@ihQ Θ _).mp ht₂)
      · intro ht
        cases ht with
        | par hs ht₁ ht₂ => exact .par hs ((@ihP Θ _).mpr ht₁) ((@ihQ Θ _).mpr ht₂)
  | resCong _ ih =>
      intro Θ Γ
      constructor
      · intro ht
        cases ht with
        | res hp hn hbody => exact .res hp hn ((@ih Θ _).mp hbody)
      · intro ht
        cases ht with
        | res hp hn hbody => exact .res hp hn ((@ih Θ _).mpr hbody)
  | parInactL P =>
      intro Θ Γ
      constructor
      · intro ht
        cases ht with
        | par hs ht₁ ht₂ =>
            cases ht₁ with
            | inact hc₁ =>
                exact hasProcType_endWeaken ht₂ (endWeaken_of_split_completedL hs hc₁)
      · intro ht
        exact .par (split_emptyL Γ) (.inact completed_emptySEnv) ht
  | parInactR P =>
      intro Θ Γ
      constructor
      · intro ht
        cases ht with
        | par hs ht₁ ht₂ =>
            cases ht₂ with
            | inact hc₂ =>
                exact hasProcType_endWeaken ht₁ (endWeaken_of_split_completedR hs hc₂)
      · intro ht
        exact .par (split_emptyR Γ) ht (.inact completed_emptySEnv)
  | parComm P Q =>
      intro Θ Γ
      constructor
      · intro ht
        cases ht with
        | par hs ht₁ ht₂ => exact .par (split_comm hs) ht₂ ht₁
      · intro ht
        cases ht with
        | par hs ht₁ ht₂ => exact .par (split_comm hs) ht₂ ht₁
  | parAssoc P Q R =>
      intro Θ Γ
      constructor
      · intro ht
        cases ht with
        | par hs₁₂ htPQ htR =>
            cases htPQ with
            | par hs₁₁ htP htQ =>
                rcases split_assoc hs₁₂ hs₁₁ with ⟨Γ₂₃, hA, hB⟩
                exact .par hA htP (.par hB htQ htR)
      · intro ht
        cases ht with
        | par hs₁₂ htP htQR =>
            cases htQR with
            | par hs₂₂ htQ htR =>
                rcases split_assoc_symm hs₁₂ hs₂₂ with ⟨Γ₁₂, hA, hB⟩
                exact .par hA (.par hB htP htQ) htR
  | resSwap c₁ c₂ P =>
      intro Θ Γ
      have hdir : ∀ (a b : Channel) {Γ : SEnv},
          HasProcType Θ Γ (.res a (.res b P)) → HasProcType Θ Γ (.res b (.res a P)) := by
        intro a b Γ ht
        by_cases hab : a = b
        · subst hab; exact ht
        · cases ht with
          | @res _ _ _ Sa _ hpa hna hinner =>
              cases hinner with
              | @res _ _ _ Sb _ hpb hnb hbody =>
                  have hneba : b ≠ a := Ne.symm hab
                  have hpb' : IsEndOrNone (Γ (epPos b)) := by
                    simpa [extendDual_ne_chan Γ Sa (show (epPos b).chan ≠ a from hneba)] using hpb
                  have hnb' : IsEndOrNone (Γ (epNeg b)) := by
                    simpa [extendDual_ne_chan Γ Sa (show (epNeg b).chan ≠ a from hneba)] using hnb
                  have hpa' : IsEndOrNone (extendDual Γ b Sb (epPos a)) := by
                    simpa [extendDual_ne_chan Γ Sb (show (epPos a).chan ≠ b from hab)] using hpa
                  have hna' : IsEndOrNone (extendDual Γ b Sb (epNeg a)) := by
                    simpa [extendDual_ne_chan Γ Sb (show (epNeg a).chan ≠ b from hab)] using hna
                  rw [extendDual_comm Γ Sa Sb hab] at hbody
                  exact HasProcType.res hpb' hnb' (HasProcType.res hpa' hna' hbody)
      exact ⟨hdir c₁ c₂, hdir c₂ c₁⟩
  | resInact c =>
      intro Θ Γ
      constructor
      · intro ht
        cases ht with
        | @res _ _ _ S _ hp hn hbody =>
            cases hbody with
            | inact hc =>
                apply HasProcType.inact
                intro k
                by_cases hkc : k.chan = c
                · cases k with
                  | mk c' p =>
                      simp only at hkc; subst hkc
                      cases p
                      · exact hp
                      · exact hn
                · have hck := hc k
                  rwa [extendDual_ne_chan _ S hkc] at hck
      · intro ht
        cases ht with
        | inact hc =>
            exact HasProcType.res (S := .end) (hc (epPos c)) (hc (epNeg c))
              (.inact (completed_extendDual_end hc c))
  | @scopeExtrude c P Q hfr =>
      intro Θ Γ
      constructor
      · intro ht
        cases ht with
        | par hs ht₁ ht₂ =>
            cases ht₁ with
            | @res _ Γ₁ _ S _ hp₁ hn₁ hbody =>
                rcases hasProcType_freeChan_strengthen ht₂ hfr with ⟨hp₂, hn₂, htQ'⟩
                have hp : IsEndOrNone (Γ (epPos c)) := isEndOrNone_of_split hs hp₁ hp₂
                have hn : IsEndOrNone (Γ (epNeg c)) := isEndOrNone_of_split hs hn₁ hn₂
                refine HasProcType.res (S := S) hp hn (.par ?_ hbody htQ')
                intro k
                by_cases hkc : k.chan = c
                · cases k with
                  | mk c' p =>
                      simp only at hkc; subst hkc
                      cases p
                      · simp only [extendDual_pos, removeChan, ↓reduceIte]
                        exact .left S
                      · simp only [extendDual_neg, removeChan, ↓reduceIte]
                        exact .left (dual S)
                · rw [extendDual_ne_chan _ S hkc, extendDual_ne_chan _ S hkc]
                  simp only [removeChan, hkc, ite_false]
                  exact hs k
      · intro ht
        cases ht with
        | @res _ _ _ S _ hp hn hbody =>
            cases hbody with
            | @par _ _ Γ₁ Γ₂ _ _ hs ht₁ ht₂ =>
                rcases hasProcType_freeChan_strengthen ht₂ hfr with ⟨hp₂, hn₂, htQ'⟩
                have hw₁ : EndWeaken Γ₁ (extendDual (removeChan Γ₁ c) c S) := by
                  intro k
                  by_cases hkc : k.chan = c
                  · cases k with
                    | mk c' p =>
                        simp only at hkc; subst c'
                        cases p
                        · simp only [extendDual_pos]
                          have hsp := hs (epPos c)
                          simp only [extendDual_pos] at hsp
                          exact endWeaken_recover_res_endpoint hsp hp₂
                        · simp only [extendDual_neg]
                          have hsn := hs (epNeg c)
                          simp only [extendDual_neg] at hsn
                          exact endWeaken_recover_res_endpoint hsn hn₂
                  · rw [extendDual_ne_chan _ S hkc]
                    simp [removeChan, hkc]
                have htP' : HasProcType Θ (extendDual (removeChan Γ₁ c) c S) P :=
                  hasProcType_endWeaken ht₁ hw₁
                let Γ₁' : SEnv := fun k => if k.chan = c then Γ k else Γ₁ k
                have heqExt : extendDual Γ₁' c S = extendDual (removeChan Γ₁ c) c S := by
                  funext k
                  by_cases hkc : k.chan = c
                  · cases k with
                    | mk c' p =>
                        simp only at hkc; subst hkc
                        cases p <;> simp [extendDual]
                  · rw [extendDual_ne_chan _ S hkc, extendDual_ne_chan _ S hkc]
                    simp [Γ₁', removeChan, hkc]
                have htRes : HasProcType Θ Γ₁' (.res c P) := by
                  refine HasProcType.res (S := S) ?_ ?_ ?_
                  · simpa [Γ₁', epPos] using hp
                  · simpa [Γ₁', epNeg] using hn
                  · rw [heqExt]; exact htP'
                refine .par ?_ htRes htQ'
                intro k
                by_cases hkc : k.chan = c
                · simp only [Γ₁', removeChan, hkc, ↓reduceIte]
                  cases Γ k with
                  | none => exact .none
                  | some S' => exact .left S'
                · have hsk := hs k
                  rw [extendDual_ne_chan _ S hkc] at hsk
                  simpa [Γ₁', removeChan, hkc] using hsk

/-- Helper: lifting a `CtxStep` on the left half of a `Split Γ Γ₁ Γ₂` to the full context `Γ`. -/
private theorem split_ctxStep_left {Γ Γ₁ Γ₂ Γ₁' : SEnv} {a : RedAct}
    (hs : Split Γ Γ₁ Γ₂) (hcs : CtxStep Γ₁ a Γ₁') :
    ∃ Γ', CtxStep Γ a Γ' ∧ Split Γ' Γ₁' Γ₂ := by
  cases hcs with
  | tau =>
      exact ⟨Γ, .tau Γ, hs⟩
  | @comm c p k S₁ S₁' h₁p h₁n hstep =>
      have hne₁ : S₁ ≠ .end := by
        intro h; subst h; exact stypeStep_end_stuck _ _ hstep
      have hne₂ : dual S₁ ≠ .end := dual_ne_end_iff.mpr hne₁
      have hGp : Γ ⟨c, p⟩ = some S₁ := (split_left_active hs h₁p hne₁).1
      have hGn : Γ ⟨c, p.flip⟩ = some (dual S₁) := (split_left_active hs h₁n hne₂).1
      have h2p : Γ₂ ⟨c, p⟩ = none := (split_left_active hs h₁p hne₁).2
      have h2n : Γ₂ ⟨c, p.flip⟩ = none := (split_left_active hs h₁n hne₂).2
      refine ⟨updateSEnv (updateSEnv Γ ⟨c, p⟩ S₁') ⟨c, p.flip⟩ (dual S₁'),
        .comm hGp hGn hstep, ?_⟩
      intro j
      by_cases hjn : j = ⟨c, p.flip⟩
      · subst hjn
        rw [updateSEnv_eq, updateSEnv_eq, h2n]
        exact .left (dual S₁')
      · rw [updateSEnv_ne _ (dual S₁') hjn, updateSEnv_ne _ (dual S₁') hjn]
        by_cases hjp : j = ⟨c, p⟩
        · subst hjp
          rw [updateSEnv_eq, updateSEnv_eq, h2p]
          exact .left S₁'
        · rw [updateSEnv_ne _ S₁' hjp, updateSEnv_ne _ S₁' hjp]
          exact hs j

/-- **Flagship Theorem 1a — Labeled Subject Reduction & Session-Context Advancement:**
For every balanced session typing context `Γ`, every labeled operational step `LStep a P Q`
advances `Γ` to a balanced continuation context `Γ'` via `CtxStep Γ a Γ'` (exact protocol step
for open channels, unchanged `Γ' = Γ` for closed `τ`-steps under `ν(c⁺, c⁻)`) such that
`HasProcType emptyValCtx Γ' Q`. -/
theorem hvk98_labeled_subject_reduction {Γ : SEnv} {a : RedAct} {P Q : Proc}
    (hb : Balanced Γ) (ht : HasProcType emptyValCtx Γ P) (hstep : LStep a P Q) :
    ∃ Γ' : SEnv, CtxStep Γ a Γ' ∧ Balanced Γ' ∧ HasProcType emptyValCtx Γ' Q := by
  induction hstep generalizing Γ with
  | @sendRecv c p e v x T P₁ P₂ hev hvty =>
      cases ht with
      | @par _ _ Γ₁ Γ₂ _ _ hs ht₁ ht₂ =>
          cases ht₁ with
          | @send _ _ _ T₁ S₁ _ _ hk₁ he htP₁ =>
              cases ht₂ with
              | @recv _ _ _ _ _ S₂ _ hk₂ htP₂ =>
                  have hdual : SType.recv T S₂ = dual (.send T₁ S₁) :=
                    split_balanced_dual hb hs hk₁ hk₂
                  simp only [dual, SType.recv.injEq] at hdual
                  rcases hdual with ⟨hT, hS₂⟩
                  subst hT; subst hS₂
                  have hGp : Γ ⟨c, p⟩ = some (.send T S₁) :=
                    (split_left_active hs hk₁ (by intro h; cases h)).1
                  have hGn : Γ ⟨c, p.flip⟩ = some (dual (.send T S₁)) :=
                    (split_right_active hs hk₂ (by intro h; cases h)).1
                  have hcs : CtxStep Γ (.comm c p (.msg T))
                      (updateSEnv (updateSEnv Γ ⟨c, p⟩ S₁) ⟨c, p.flip⟩ (dual S₁)) :=
                    .comm hGp hGn (.send T S₁)
                  have htP₂' : HasProcType emptyValCtx (updateSEnv Γ₂ ⟨c, p.flip⟩ (dual S₁))
                      (substProc x v P₂) :=
                    hasProcType_subst htP₂ hvty
                  have hs' : Split
                      (updateSEnv (updateSEnv Γ ⟨c, p⟩ S₁) ⟨c, p.flip⟩ (dual S₁))
                      (updateSEnv Γ₁ ⟨c, p⟩ S₁) (updateSEnv Γ₂ ⟨c, p.flip⟩ (dual S₁)) :=
                    split_update_dual_pair hs hk₁ (by intro h; cases h) hk₂ (by intro h; cases h)
                  exact ⟨_, hcs, ctxStep_preserves_balanced hb hcs, .par hs' htP₁ htP₂'⟩
  | @selBranch c p l P₁ Q' bsP hlkP =>
      cases ht with
      | @par _ _ Γ₁ Γ₂ _ _ hs ht₁ ht₂ =>
          cases ht₁ with
          | @select _ _ _ bs₁ _ S₁ _ hk₁ hlk₁ htP₁ =>
              cases ht₂ with
              | @branch _ _ _ bs₂ _ hk₂ _ _ hbr =>
                  have hdual : SType.branch bs₂ = dual (.select bs₁) :=
                    split_balanced_dual hb hs hk₁ hk₂
                  simp only [dual, SType.branch.injEq] at hdual
                  subst hdual
                  have hlk₂ : lookupBranch l (dual.dualBranches bs₁) = some (dual S₁) := by
                    rw [lookupBranch_dualBranches, hlk₁]
                    rfl
                  have htQ' : HasProcType emptyValCtx (updateSEnv Γ₂ ⟨c, p.flip⟩ (dual S₁)) Q' :=
                    hbr l (dual S₁) Q' hlk₂ hlkP
                  have hGp : Γ ⟨c, p⟩ = some (.select bs₁) :=
                    (split_left_active hs hk₁ (by intro h; cases h)).1
                  have hGn : Γ ⟨c, p.flip⟩ = some (dual (.select bs₁)) :=
                    (split_right_active hs hk₂ (by intro h; cases h)).1
                  have hcs : CtxStep Γ (.comm c p (.bra l))
                      (updateSEnv (updateSEnv Γ ⟨c, p⟩ S₁) ⟨c, p.flip⟩ (dual S₁)) :=
                    .comm hGp hGn (.select hlk₁)
                  have hs' : Split
                      (updateSEnv (updateSEnv Γ ⟨c, p⟩ S₁) ⟨c, p.flip⟩ (dual S₁))
                      (updateSEnv Γ₁ ⟨c, p⟩ S₁) (updateSEnv Γ₂ ⟨c, p.flip⟩ (dual S₁)) :=
                    split_update_dual_pair hs hk₁ (by intro h; cases h) hk₂ (by intro h; cases h)
                  exact ⟨_, hcs, ctxStep_preserves_balanced hb hcs, .par hs' htP₁ htQ'⟩
  | condTrue _ =>
      cases ht with
      | cond _ htP _ => exact ⟨Γ, .tau Γ, hb, htP⟩
  | condFalse _ =>
      cases ht with
      | cond _ _ htQ => exact ⟨Γ, .tau Γ, hb, htQ⟩
  | parL _ ih =>
      cases ht with
      | @par _ _ Γ₁ Γ₂ _ _ hs ht₁ ht₂ =>
          have hb₁ : Balanced Γ₁ := (balanced_of_split hb hs).1
          rcases ih hb₁ ht₁ with ⟨Γ₁', hcs₁, _, ht₁'⟩
          rcases split_ctxStep_left hs hcs₁ with ⟨Γ', hcs, hs'⟩
          exact ⟨Γ', hcs, ctxStep_preserves_balanced hb hcs, .par hs' ht₁' ht₂⟩
  | @resClose c p k P₁ P₂ _ ih =>
      cases ht with
      | @res _ _ _ S _ hp hn hbody =>
          have hbExt : Balanced (extendDual Γ c S) := balanced_extendDual hb c S
          rcases ih hbExt hbody with ⟨Γ', hcs', _, ht'⟩
          cases hcs' with
          | @comm _ _ _ S₁ S₁' _ _ _ =>
              rw [updateSEnv_dual_extendDual] at ht'
              exact ⟨Γ, .tau Γ, hb, HasProcType.res hp hn ht'⟩
  | @resPass a c P₁ P₂ hne _ ih =>
      cases ht with
      | @res _ _ _ S _ hp hn hbody =>
          have hbExt : Balanced (extendDual Γ c S) := balanced_extendDual hb c S
          rcases ih hbExt hbody with ⟨Γ', hcs', _, ht'⟩
          cases hcs' with
          | tau =>
              exact ⟨Γ, .tau Γ, hb, HasProcType.res hp hn ht'⟩
          | @comm c' p k S₁ S₁' hcp hcn hst =>
              have hcc : c' ≠ c := by
                intro heq; subst heq; exact hne rfl
              have hneP : (Endpoint.mk c' p).chan ≠ c := hcc
              have hneN : (Endpoint.mk c' p.flip).chan ≠ c := hcc
              rw [extendDual_ne_chan _ S hneP] at hcp
              rw [extendDual_ne_chan _ S hneN] at hcn
              let Γ_out : SEnv :=
                updateSEnv (updateSEnv Γ ⟨c', p⟩ S₁') ⟨c', p.flip⟩ (dual S₁')
              have hcs : CtxStep Γ (.comm c' p k) Γ_out := .comm hcp hcn hst
              have hEqExt :
                  updateSEnv (updateSEnv (extendDual Γ c S) ⟨c', p⟩ S₁')
                    ⟨c', p.flip⟩ (dual S₁') = extendDual Γ_out c S := by
                funext j
                by_cases hjc : j.chan = c
                · have hj1 : j ≠ ⟨c', p⟩ := fun h => hcc (by rw [← hjc, h])
                  have hj2 : j ≠ ⟨c', p.flip⟩ := fun h => hcc (by rw [← hjc, h])
                  rw [updateSEnv_ne _ (dual S₁') hj2, updateSEnv_ne _ S₁' hj1]
                  cases j with
                  | mk cj pj =>
                      simp only at hjc; subst hjc
                      cases pj <;> simp [extendDual]
                · rw [extendDual_ne_chan _ S hjc]
                  dsimp only [Γ_out]
                  by_cases hj2 : j = ⟨c', p.flip⟩
                  · subst hj2
                    rw [updateSEnv_eq, updateSEnv_eq]
                  · rw [updateSEnv_ne _ (dual S₁') hj2, updateSEnv_ne _ (dual S₁') hj2]
                    by_cases hj1 : j = ⟨c', p⟩
                    · subst hj1
                      rw [updateSEnv_eq, updateSEnv_eq]
                    · rw [updateSEnv_ne _ S₁' hj1, updateSEnv_ne _ S₁' hj1,
                        extendDual_ne_chan _ S hjc]
              have hp' : IsEndOrNone (Γ_out (epPos c)) := by
                have h1 : epPos c ≠ ⟨c', p⟩ := fun h => hcc (congrArg Endpoint.chan h).symm
                have h2 : epPos c ≠ ⟨c', p.flip⟩ := fun h => hcc (congrArg Endpoint.chan h).symm
                simpa [Γ_out, updateSEnv, h1, h2] using hp
              have hn' : IsEndOrNone (Γ_out (epNeg c)) := by
                have h1 : epNeg c ≠ ⟨c', p⟩ := fun h => hcc (congrArg Endpoint.chan h).symm
                have h2 : epNeg c ≠ ⟨c', p.flip⟩ := fun h => hcc (congrArg Endpoint.chan h).symm
                simpa [Γ_out, updateSEnv, h1, h2] using hn
              rw [hEqExt] at ht'
              exact ⟨Γ_out, hcs, ctxStep_preserves_balanced hb hcs, HasProcType.res hp' hn' ht'⟩
  | struct hsc₁ _ hsc₂ ih =>
      have ht₁ := (hvk98_structCong_preserves_typing hsc₁).mp ht
      rcases ih hb ht₁ with ⟨Γ', hcs, hb', ht₂⟩
      exact ⟨Γ', hcs, hb', (hvk98_structCong_preserves_typing hsc₂).mp ht₂⟩

/-- **Flagship Theorem 1b — Exact Subject Reduction (`Γ ⊢ P → P ⟶ Q → Γ ⊢ Q`):**
Every internal operational step (including synchronized dual-endpoint advancement under
`ν(c⁺, c⁻)`) preserves linear session typing with the exact same outer context `Γ`. -/
theorem hvk98_subject_reduction {Γ : SEnv} {P Q : Proc}
    (hb : Balanced Γ) (ht : HasProcType emptyValCtx Γ P) (hstep : Step P Q) :
    HasProcType emptyValCtx Γ Q := by
  rcases hvk98_labeled_subject_reduction hb ht hstep with ⟨Γ', hcs, _, ht'⟩
  cases hcs
  exact ht'

/-- **Multi-Step Subject Reduction (`Γ ⊢ P → P ⟶* Q → Γ ⊢ Q`):**
Typing is preserved across arbitrarily many internal reduction steps. -/
theorem hvk98_subject_reduction_star {Γ : SEnv} {P Q : Proc}
    (hb : Balanced Γ) (ht : HasProcType emptyValCtx Γ P) (hstar : StepStar P Q) :
    HasProcType emptyValCtx Γ Q := by
  induction hstar with
  | refl => exact ht
  | step hst _ ih => exact ih (hvk98_subject_reduction hb ht hst)

/-- Closed-process Subject Reduction specialization (`emptySEnv`). -/
theorem hvk98_subject_reduction_closed {P Q : Proc}
    (ht : HasProcType emptyValCtx emptySEnv P) (hstar : StepStar P Q) :
    HasProcType emptyValCtx emptySEnv Q :=
  hvk98_subject_reduction_star balanced_emptySEnv ht hstar

/-! ## Section 2: Flagship Theorem 2 — Communication Safety & Session Fidelity -/

/-- **Direct Communication Error Impossibility:** No well-typed process in a balanced context
can exhibit any `DirectError` (all 13 fault classes ruled out by duality, expression typing,
branch coverage, and linear endpoint exclusivity). -/
theorem hvk98_directError_impossible {Γ : SEnv} {P : Proc}
    (hb : Balanced Γ) (ht : HasProcType emptyValCtx Γ P) : ¬ DirectError P := by
  intro herr
  cases herr with
  | sendSend k _ _ _ _ =>
      cases ht with
      | par hs ht₁ ht₂ =>
          cases ht₁ with
          | send hk₁ _ _ =>
              cases ht₂ with
              | send hk₂ _ _ =>
                  have hd := split_balanced_dual hb hs hk₁ hk₂
                  simp [dual] at hd
  | recvRecv k _ _ _ _ _ _ =>
      cases ht with
      | par hs ht₁ ht₂ =>
          cases ht₁ with
          | recv hk₁ _ =>
              cases ht₂ with
              | recv hk₂ _ =>
                  have hd := split_balanced_dual hb hs hk₁ hk₂
                  simp [dual] at hd
  | selectSelect k _ _ _ _ =>
      cases ht with
      | par hs ht₁ ht₂ =>
          cases ht₁ with
          | select hk₁ _ _ =>
              cases ht₂ with
              | select hk₂ _ _ =>
                  have hd := split_balanced_dual hb hs hk₁ hk₂
                  simp [dual] at hd
  | branchBranch k _ _ =>
      cases ht with
      | par hs ht₁ ht₂ =>
          cases ht₁ with
          | branch hk₁ _ _ _ =>
              cases ht₂ with
              | branch hk₂ _ _ _ =>
                  have hd := split_balanced_dual hb hs hk₁ hk₂
                  simp [dual] at hd
  | sendSelect k _ _ _ _ =>
      cases ht with
      | par hs ht₁ ht₂ =>
          cases ht₁ with
          | send hk₁ _ _ =>
              cases ht₂ with
              | select hk₂ _ _ =>
                  have hd := split_balanced_dual hb hs hk₁ hk₂
                  simp [dual] at hd
  | sendBranch k _ _ _ =>
      cases ht with
      | par hs ht₁ ht₂ =>
          cases ht₁ with
          | send hk₁ _ _ =>
              cases ht₂ with
              | branch hk₂ _ _ _ =>
                  have hd := split_balanced_dual hb hs hk₁ hk₂
                  simp [dual] at hd
  | recvSelect k _ _ _ _ _ =>
      cases ht with
      | par hs ht₁ ht₂ =>
          cases ht₁ with
          | recv hk₁ _ =>
              cases ht₂ with
              | select hk₂ _ _ =>
                  have hd := split_balanced_dual hb hs hk₁ hk₂
                  simp [dual] at hd
  | recvBranch k _ _ _ _ =>
      cases ht with
      | par hs ht₁ ht₂ =>
          cases ht₁ with
          | recv hk₁ _ =>
              cases ht₂ with
              | branch hk₂ _ _ _ =>
                  have hd := split_balanced_dual hb hs hk₁ hk₂
                  simp [dual] at hd
  | payloadMismatch hev hne =>
      cases ht with
      | par hs ht₁ ht₂ =>
          cases ht₁ with
          | send hk₁ he _ =>
              cases ht₂ with
              | recv hk₂ _ =>
                  have hd := split_balanced_dual hb hs hk₁ hk₂
                  simp only [dual, SType.recv.injEq] at hd
                  have hty := evalExpr_sound he hev
                  rw [← hd.1] at hty
                  exact hne hty
  | @missingLabel k l P bsP hnone =>
      cases ht with
      | par hs ht₁ ht₂ =>
          cases ht₁ with
          | @select _ _ _ bs₁ _ S₁ _ hk₁ hlk₁ _ =>
              cases ht₂ with
              | @branch _ _ _ bs₂ _ hk₂ _ hex _ =>
                  have hd := split_balanced_dual hb hs hk₁ hk₂
                  simp only [dual, SType.branch.injEq] at hd
                  subst hd
                  have hlk₂ : lookupBranch l (dual.dualBranches bs₁) = some (dual S₁) := by
                    rw [lookupBranch_dualBranches, hlk₁]
                    rfl
                  rcases hex l (dual S₁) hlk₂ with ⟨P', hlkP⟩
                  rw [hnone] at hlkP
                  cases hlkP
  | stuckSendExpr hnone =>
      cases ht with
      | send _ he _ =>
          rcases evalExpr_closed_typed he with ⟨v, hv, _⟩
          rw [hnone] at hv
          cases hv
  | stuckCondExpr hbad =>
      cases ht with
      | cond he _ _ =>
          rcases evalExpr_closed_typed he with ⟨v, hv, hty⟩
          rcases hbad with hnone | ⟨v', hv', hne⟩
          · rw [hnone] at hv; cases hv
          · rw [hv] at hv'
            have heq : v = v' := Option.some.inj hv'
            subst heq
            exact hne hty
  | dupEndpoint hh₁ hh₂ =>
      cases ht with
      | par hs ht₁ ht₂ =>
          rcases hasProcType_headEndpoint_active ht₁ hh₁ with ⟨S₁, hk₁, hne₁⟩
          rcases hasProcType_headEndpoint_active ht₂ hh₂ with ⟨S₂, hk₂, _⟩
          have h2none : _ = none := (split_left_active hs hk₁ hne₁).2
          rw [hk₂] at h2none
          cases h2none

/-- **Flagship Theorem 2a — Communication Safety (`Γ ⊢ P → ¬ HasCommError P`):**
Every well-typed process in a balanced context is completely free of communication errors
under all parallel compositions, channel restrictions, and structural rearrangements. -/
theorem hvk98_communication_safety {Γ : SEnv} {P : Proc}
    (hb : Balanced Γ) (ht : HasProcType emptyValCtx Γ P) : ¬ HasCommError P := by
  intro herr
  induction herr generalizing Γ with
  | direct hd =>
      exact hvk98_directError_impossible hb ht hd
  | parL _ ih =>
      cases ht with
      | par hs ht₁ _ => exact ih (balanced_of_split hb hs).1 ht₁
  | parR _ ih =>
      cases ht with
      | par hs _ ht₂ => exact ih (balanced_of_split hb hs).2 ht₂
  | res _ ih =>
      cases ht with
      | res _ _ hbody => exact ih (balanced_extendDual hb _ _) hbody
  | struct hsc _ ih =>
      exact ih hb ((hvk98_structCong_preserves_typing hsc).mp ht)

/-- **Flagship Theorem 2b — Multi-Step Communication Safety (`P ⟶* Q → ¬ HasCommError Q`):**
Every state reachable from a well-typed process in a balanced context remains strictly
free of communication errors. -/
theorem hvk98_multi_step_safety {Γ : SEnv} {P Q : Proc}
    (hb : Balanced Γ) (ht : HasProcType emptyValCtx Γ P) (hstar : StepStar P Q) :
    ¬ HasCommError Q :=
  hvk98_communication_safety hb (hvk98_subject_reduction_star hb ht hstar)

/-- Multi-step protocol transition sequence `STypeStepStar S tr S'` tracking a trace prefix
`tr : List TraceAction` from session type `S` to continuation `S'`. -/
inductive STypeStepStar : SType → List TraceAction → SType → Prop where
  -- Empty trace leaves the session type unchanged.
  | refl (S : SType) : STypeStepStar S [] S
  -- Prepending one valid protocol step.
  | cons {S S₁ S₂ : SType} {a : TraceAction} {tr : List TraceAction} :
      STypeStep S a S₁ → STypeStepStar S₁ tr S₂ → STypeStepStar S (a :: tr) S₂

/-- Ending a `STypeStepStar` at `.end` yields a complete accepted protocol trace `AcceptsTrace`. -/
theorem stypeStepStar_end_iff_acceptsTrace {S : SType} {tr : List TraceAction} :
    STypeStepStar S tr .end ↔ AcceptsTrace S tr := by
  constructor
  · intro h
    generalize hE : SType.end = S' at h
    induction h with
    | refl => subst hE; exact .nil
    | cons hst _ ih => exact .cons hst (ih hE)
  · intro h
    induction h with
    | nil => exact .refl .end
    | cons hst _ ih => exact .cons hst ih

/-- Duality lifts across multi-step protocol transition sequences. -/
theorem stypeStepStar_dual {S S' : SType} {tr : List TraceAction}
    (h : STypeStepStar S tr S') : STypeStepStar (dual S) (dualTrace tr) (dual S') := by
  induction h with
  | refl => exact .refl _
  | cons hst _ ih => exact .cons (stypeStep_dual hst) ih

/-- Projects a single process reduction label `a : RedAct` onto the observable `TraceAction`
performed by endpoint `k` (if any). -/
def projectEndAction (k : Endpoint) : RedAct → List TraceAction
  | .tau => []
  | .comm c p act =>
      if k = ⟨c, p⟩ then [act.senderTrace]
      else if k = ⟨c, p.flip⟩ then [act.receiverTrace]
      else []

/-- Projects an entire sequence of process reduction labels onto the trace of endpoint `k`. -/
def projectEndTrace (k : Endpoint) : List RedAct → List TraceAction
  | [] => []
  | a :: rest => projectEndAction k a ++ projectEndTrace k rest

/-- Multi-step labeled operational reduction `LStepStar acts P Q` recording the sequence of
reduction actions `acts : List RedAct`. -/
inductive LStepStar : List RedAct → Proc → Proc → Prop where
  -- Zero-step labeled reduction.
  | refl (P : Proc) : LStepStar [] P P
  -- Prepending one labeled operational step.
  | cons {a : RedAct} {acts : List RedAct} {P Q R : Proc} :
      LStep a P Q → LStepStar acts Q R → LStepStar (a :: acts) P R

/-- Helper: single `CtxStep` projects on any endpoint `k` to a 0- or 1-step `STypeStepStar`. -/
private theorem ctxStep_project_endpoint {Γ Γ' : SEnv} {a : RedAct}
    (hcs : CtxStep Γ a Γ') (k : Endpoint) {S : SType} (hk : Γ k = some S) :
    ∃ S', Γ' k = some S' ∧ STypeStepStar S (projectEndAction k a) S' := by
  cases hcs with
  | tau =>
      exact ⟨S, hk, .refl S⟩
  | @comm c p act S₁ S₁' hcp hcn hst =>
      by_cases h1 : k = ⟨c, p⟩
      · subst h1
        rw [hk] at hcp
        have hS : S = S₁ := Option.some.inj hcp
        subst hS
        have hne : (⟨c, p⟩ : Endpoint) ≠ ⟨c, p.flip⟩ := (Endpoint.dual_ne_self ⟨c, p⟩).symm
        refine ⟨S₁', ?_, ?_⟩
        · rw [updateSEnv_ne _ (dual S₁') hne, updateSEnv_eq]
        · simp only [projectEndAction, ↓reduceIte]
          exact .cons hst (.refl S₁')
      · by_cases h2 : k = ⟨c, p.flip⟩
        · subst h2
          rw [hk] at hcn
          have hS : S = dual S₁ := Option.some.inj hcn
          subst hS
          refine ⟨dual S₁', ?_, ?_⟩
          · rw [updateSEnv_eq]
          · simp only [projectEndAction, h1, ↓reduceIte]
            have hstd : STypeStep (dual S₁) act.receiverTrace (dual S₁') := by
              rw [CommAct.receiverTrace_eq_dual]
              exact stypeStep_dual hst
            exact .cons hstd (.refl (dual S₁'))
        · refine ⟨S, ?_, ?_⟩
          · rw [updateSEnv_ne _ (dual S₁') h2, updateSEnv_ne _ S₁' h1, hk]
          · simp only [projectEndAction, h1, h2, ↓reduceIte]
            exact .refl S

private theorem stypeStepStar_append {S₁ S₂ S₃ : SType} {tr₁ tr₂ : List TraceAction}
    (h₁ : STypeStepStar S₁ tr₁ S₂) (h₂ : STypeStepStar S₂ tr₂ S₃) :
    STypeStepStar S₁ (tr₁ ++ tr₂) S₃ := by
  induction h₁ with
  | refl => exact h₂
  | cons hst _ ih => exact .cons hst (ih h₂)

/-- **Flagship Theorem 2c — Session Fidelity (Step-for-Step Protocol Conformance):**
For every balanced context `Γ`, every multi-step labeled execution `LStepStar acts P Q` from
`HasProcType emptyValCtx Γ P` preserves balance and typing (`HasProcType emptyValCtx Γ' Q`),
ensures `¬ HasCommError Q`, and projects on every endpoint `k` with `Γ k = some S` to a valid
protocol transition sequence `STypeStepStar S (projectEndTrace k acts) S'` (with dual trace on
`k.dual`). In particular, if `Q = .inact`, the projected trace is a complete accepted protocol
trace (`AcceptsTrace S (projectEndTrace k acts)`). -/
theorem hvk98_session_fidelity_trace {Γ : SEnv} {acts : List RedAct} {P Q : Proc}
    (hb : Balanced Γ) (ht : HasProcType emptyValCtx Γ P) (hstar : LStepStar acts P Q) :
    ∃ Γ' : SEnv,
      Balanced Γ' ∧
      HasProcType emptyValCtx Γ' Q ∧
      ¬ HasCommError Q ∧
      (∀ k S, Γ k = some S →
        ∃ S', Γ' k = some S' ∧ STypeStepStar S (projectEndTrace k acts) S') ∧
      (Q = .inact → ∀ k S, Γ k = some S → AcceptsTrace S (projectEndTrace k acts)) := by
  induction hstar generalizing Γ with
  | refl P =>
      refine ⟨Γ, hb, ht, hvk98_communication_safety hb ht, ?_, ?_⟩
      · intro k S hk; exact ⟨S, hk, .refl S⟩
      · intro hQ k S hk
        subst hQ
        cases ht with
        | inact hc =>
            have hck := hc k
            rw [hk] at hck
            cases S with
            | «end» => exact .nil
            | _ => simp [IsEndOrNone] at hck
  | @cons a rest P₁ P₂ P₃ hst _ ih =>
      rcases hvk98_labeled_subject_reduction hb ht hst with ⟨Γ₁, hcs, hb₁, ht₁⟩
      rcases ih hb₁ ht₁ with ⟨Γ', hb', ht', hsafe', hproj, hfin⟩
      refine ⟨Γ', hb', ht', hsafe', ?_, ?_⟩
      · intro k S hk
        rcases ctxStep_project_endpoint hcs k hk with ⟨S₁, hk₁, htr₁⟩
        rcases hproj k S₁ hk₁ with ⟨S', hk', htr₂⟩
        exact ⟨S', hk', stypeStepStar_append htr₁ htr₂⟩
      · intro hQ k S hk
        rcases ctxStep_project_endpoint hcs k hk with ⟨S₁, hk₁, htr₁⟩
        have hacc₂ : AcceptsTrace S₁ (projectEndTrace k rest) := hfin hQ k S₁ hk₁
        have htr₂ : STypeStepStar S₁ (projectEndTrace k rest) .end :=
          stypeStepStar_end_iff_acceptsTrace.mpr hacc₂
        exact stypeStepStar_end_iff_acceptsTrace.mp (stypeStepStar_append htr₁ htr₂)

/-! ## Section 3: Flagship Theorem 3 — Sharpness Counterexamples & Protocol Witnesses -/

/-- Singleton linear session context binding endpoint `k` to session type `S`. -/
def singleSEnv (k : Endpoint) (S : SType) : SEnv :=
  updateSEnv emptySEnv k S

/-- Two-endpoint session context binding `k₁ ↦ S₁` and `k₂ ↦ S₂`. -/
def pairSEnv (k₁ : Endpoint) (S₁ : SType) (k₂ : Endpoint) (S₂ : SType) : SEnv :=
  updateSEnv (singleSEnv k₁ S₁) k₂ S₂

/-- Non-dual counterexample process: both polarized endpoints `0⁺` and `0⁻` attempt to send a
natural number simultaneously (`!Nat.end` paired with `!Nat.end`). -/
def nonDualSendSendProc : Proc :=
  .par (.send (epPos 0) (.val (.nat 42)) .inact) (.send (epNeg 0) (.val (.nat 99)) .inact)

/-- Unbalanced context assigning the identical non-dual type `!Nat.end` to both `0⁺` and `0⁻`. -/
def nonDualBadCtx : SEnv :=
  pairSEnv (epPos 0) (.send .nat .end) (epNeg 0) (.send .nat .end)

/-- **Sharpness Counterexample 3a — Non-Dual Endpoint Mismatch (`!Nat.end` vs `!Nat.end`):**
1. Each endpoint types individually against `!Nat.end`.
2. Composing them in the unbalanced context `nonDualBadCtx` type-checks WITHOUT `Balanced`,
   showing `Balanced` is strictly necessary for open-channel communication safety.
3. The composed process immediately exhibits a protocol mismatch error (`HasCommError`).
4. Under channel restriction `res 0`, the linear session type system strictly rejects it in
   every context `Γ`. -/
theorem hvk98_non_dual_sharpness :
    HasProcType emptyValCtx (singleSEnv (epPos 0) (.send .nat .end))
      (.send (epPos 0) (.val (.nat 42)) .inact) ∧
    HasProcType emptyValCtx (singleSEnv (epNeg 0) (.send .nat .end))
      (.send (epNeg 0) (.val (.nat 99)) .inact) ∧
    (¬ Balanced nonDualBadCtx ∧ HasProcType emptyValCtx nonDualBadCtx nonDualSendSendProc) ∧
    HasCommError nonDualSendSendProc ∧
    HasCommError (.res 0 nonDualSendSendProc) ∧
    (∀ Γ : SEnv, ¬ HasProcType emptyValCtx Γ (.res 0 nonDualSendSendProc)) := by
  have ht₁ : HasProcType emptyValCtx (singleSEnv (epPos 0) (.send .nat .end))
      (.send (epPos 0) (.val (.nat 42)) .inact) := by
    refine .send (S := .end) (by simp [singleSEnv, Val.ty]) .val (.inact ?_)
    intro k
    by_cases h : k = epPos 0
    · subst h; simp [singleSEnv, IsEndOrNone]
    · simp [singleSEnv, updateSEnv, h, emptySEnv, IsEndOrNone]
  have ht₂ : HasProcType emptyValCtx (singleSEnv (epNeg 0) (.send .nat .end))
      (.send (epNeg 0) (.val (.nat 99)) .inact) := by
    refine .send (S := .end) (by simp [singleSEnv, Val.ty]) .val (.inact ?_)
    intro k
    by_cases h : k = epNeg 0
    · subst h; simp [singleSEnv, IsEndOrNone]
    · simp [singleSEnv, updateSEnv, h, emptySEnv, IsEndOrNone]
  have hnb : ¬ Balanced nonDualBadCtx := by
    intro hb
    have h1 : nonDualBadCtx (epPos 0) = some (.send .nat .end) := by
      simp [nonDualBadCtx, pairSEnv, singleSEnv, updateSEnv, epPos, epNeg]
    have h2 : nonDualBadCtx (epPos 0).dual = some (.send .nat .end) := by
      simp [nonDualBadCtx, pairSEnv, updateSEnv, epNeg, Endpoint.dual, Polarity.flip]
    have hd := hb (epPos 0) (.send .nat .end) (.send .nat .end) h1 h2
    simp [dual] at hd
  have hsp : Split nonDualBadCtx
      (singleSEnv (epPos 0) (.send .nat .end))
      (singleSEnv (epNeg 0) (.send .nat .end)) := by
    intro k
    by_cases h1 : k = epPos 0
    · subst h1
      simp only [nonDualBadCtx, pairSEnv, singleSEnv, updateSEnv, epPos, epNeg, ↓reduceIte,
        Endpoint.mk.injEq, reduceCtorEq, and_false, emptySEnv]
      exact .left (.send .nat .end)
    · by_cases h2 : k = epNeg 0
      · subst h2
        simp only [nonDualBadCtx, pairSEnv, singleSEnv, updateSEnv, epPos, epNeg, ↓reduceIte,
          Endpoint.mk.injEq, reduceCtorEq, and_false, emptySEnv]
        exact .right (.send .nat .end)
      · simp only [nonDualBadCtx, pairSEnv, singleSEnv, updateSEnv, h1, h2, ↓reduceIte, emptySEnv]
        exact .none
  have herr : HasCommError nonDualSendSendProc :=
    .direct (.sendSend (epPos 0) (.val (.nat 42)) (.val (.nat 99)) .inact .inact)
  refine ⟨ht₁, ht₂, ⟨hnb, .par hsp ht₁ ht₂⟩, herr, .res herr, ?_⟩
  intro Γ ht
  cases ht with
  | @res _ _ _ S _ _ _ hbody =>
      cases hbody with
      | par hs hL hR =>
          cases hL with
          | send hk₁ _ _ =>
              cases hR with
              | send hk₂ _ _ =>
                  have hG₁ := splitAt_left_some (hs (epPos 0)) hk₁
                  have hG₂ := splitAt_left_some (splitAt_comm (hs (epNeg 0))) hk₂
                  simp only [extendDual_pos, Option.some.injEq] at hG₁
                  simp only [extendDual_neg, Option.some.injEq] at hG₂
                  rw [hG₁] at hG₂
                  simp [dual] at hG₂

/-- Payload-type mismatch counterexample: `0⁺` sends `bool true` while `0⁻` expects `nat`. -/
def payloadMismatchProc : Proc :=
  .par (.send (epPos 0) (.val (.bool true)) .inact) (.recv (epNeg 0) 0 .nat .inact)

/-- Missing-branch-label counterexample: `0⁺` selects label `99` while `0⁻` offers only `{0, 1}`. -/
def missingLabelProc : Proc :=
  .par (.select (epPos 0) 99 .inact) (.branch (epNeg 0) [(0, .inact), (1, .inact)])

/-- **Sharpness Counterexample 3b — Payload-Type & Missing-Label Faults:**
Both payload-type mismatches and unoffered branch selections exhibit `HasCommError` and are
strictly rejected under channel restriction `res 0` in every context `Γ`. -/
theorem hvk98_payload_and_label_mismatch_sharpness :
    (HasCommError payloadMismatchProc ∧
     HasCommError (.res 0 payloadMismatchProc) ∧
     ∀ Γ : SEnv, ¬ HasProcType emptyValCtx Γ (.res 0 payloadMismatchProc)) ∧
    (HasCommError missingLabelProc ∧
     HasCommError (.res 0 missingLabelProc) ∧
     ∀ Γ : SEnv, ¬ HasProcType emptyValCtx Γ (.res 0 missingLabelProc)) := by
  have herrP : HasCommError payloadMismatchProc :=
    .direct (.payloadMismatch (v := .bool true) rfl (by decide))
  have herrL : HasCommError missingLabelProc :=
    .direct (.missingLabel (by decide))
  refine ⟨⟨herrP, .res herrP, ?_⟩, ⟨herrL, .res herrL, ?_⟩⟩
  · intro Γ ht
    cases ht with
    | @res _ _ _ S _ _ _ hbody =>
        cases hbody with
        | par hs hL hR =>
            cases hL with
            | send hk₁ he _ =>
                cases hR with
                | recv hk₂ _ =>
                    have hG₁ := splitAt_left_some (hs (epPos 0)) hk₁
                    have hG₂ := splitAt_left_some (splitAt_comm (hs (epNeg 0))) hk₂
                    simp only [extendDual_pos, Option.some.injEq] at hG₁
                    simp only [extendDual_neg, Option.some.injEq] at hG₂
                    rw [hG₁] at hG₂
                    simp only [dual, SType.recv.injEq] at hG₂
                    cases he
                    cases hG₂.1
  · intro Γ ht
    cases ht with
    | @res _ _ _ S _ _ _ hbody =>
        cases hbody with
        | par hs hL hR =>
            cases hL with
            | @select _ _ _ bs₁ _ S₁ _ hk₁ hlk₁ _ =>
                cases hR with
                | @branch _ _ _ bs₂ _ hk₂ _ hex _ =>
                    have hG₁ := splitAt_left_some (hs (epPos 0)) hk₁
                    have hG₂ := splitAt_left_some (splitAt_comm (hs (epNeg 0))) hk₂
                    simp only [extendDual_pos, Option.some.injEq] at hG₁
                    simp only [extendDual_neg, Option.some.injEq] at hG₂
                    rw [hG₁] at hG₂
                    simp only [dual, SType.branch.injEq] at hG₂
                    subst hG₂
                    have hlk₂ : lookupBranch 99 (dual.dualBranches bs₁) = some (dual S₁) := by
                      rw [lookupBranch_dualBranches, hlk₁]; rfl
                    rcases hex 99 (dual S₁) hlk₂ with ⟨P', hlkP⟩
                    simp [lookupBranch] at hlkP

/-- Non-linear channel duplication (aliasing) counterexample: two parallel writers race on the
exact same polarized endpoint `0⁺`. -/
def aliasedEndpointProc : Proc :=
  .par (.send (epPos 0) (.val (.nat 1)) .inact) (.send (epPos 0) (.val (.nat 2)) .inact)

/-- Three-party race pairing two aliased senders on `0⁺` with a single receiver on `0⁻`. -/
def aliasedThreePartyRace : Proc :=
  .res 0 (.par aliasedEndpointProc (.recv (epNeg 0) 0 .nat .inact))

/-- **Sharpness Counterexample 3c — Non-Linear Channel Duplication / Aliasing:**
1. Both writers individually type-check against `0⁺ : !Nat.end`.
2. Composing them in parallel triggers `DirectError.dupEndpoint` (`HasCommError`).
3. Linear context splitting strictly rejects `aliasedEndpointProc` in **every** context `Θ, Γ`
   (even unbalanced ones), as well as the closed 3-party race `aliasedThreePartyRace`. -/
theorem hvk98_non_linear_aliasing_sharpness :
    HasProcType emptyValCtx (singleSEnv (epPos 0) (.send .nat .end))
      (.send (epPos 0) (.val (.nat 1)) .inact) ∧
    HasProcType emptyValCtx (singleSEnv (epPos 0) (.send .nat .end))
      (.send (epPos 0) (.val (.nat 2)) .inact) ∧
    HasCommError aliasedEndpointProc ∧
    HasCommError aliasedThreePartyRace ∧
    (∀ Θ Γ, ¬ HasProcType Θ Γ aliasedEndpointProc) ∧
    (∀ Θ Γ, ¬ HasProcType Θ Γ aliasedThreePartyRace) := by
  have ht₁ : HasProcType emptyValCtx (singleSEnv (epPos 0) (.send .nat .end))
      (.send (epPos 0) (.val (.nat 1)) .inact) := by
    refine .send (S := .end) (by simp [singleSEnv, Val.ty]) .val (.inact ?_)
    intro k
    by_cases h : k = epPos 0
    · subst h; simp [singleSEnv, IsEndOrNone]
    · simp [singleSEnv, updateSEnv, h, emptySEnv, IsEndOrNone]
  have ht₂ : HasProcType emptyValCtx (singleSEnv (epPos 0) (.send .nat .end))
      (.send (epPos 0) (.val (.nat 2)) .inact) := by
    refine .send (S := .end) (by simp [singleSEnv, Val.ty]) .val (.inact ?_)
    intro k
    by_cases h : k = epPos 0
    · subst h; simp [singleSEnv, IsEndOrNone]
    · simp [singleSEnv, updateSEnv, h, emptySEnv, IsEndOrNone]
  have herr : HasCommError aliasedEndpointProc :=
    .direct (.dupEndpoint (k := epPos 0) rfl rfl)
  have huntyp : ∀ Θ Γ, ¬ HasProcType Θ Γ aliasedEndpointProc := by
    intro Θ Γ ht
    cases ht with
    | par hs hL hR =>
        cases hL with
        | send hk₁ _ _ =>
            cases hR with
            | send hk₂ _ _ =>
                have h2none := (split_left_active hs hk₁ (by intro h; cases h)).2
                rw [hk₂] at h2none
                cases h2none
  refine ⟨ht₁, ht₂, herr, .res (.parL herr), huntyp, ?_⟩
  intro Θ Γ ht
  cases ht with
  | res _ _ hbody =>
      cases hbody with
      | par _ hL _ => exact huntyp Θ _ hL

/-- Non-linear (contraction-permitting) session typing discipline: retains exact endpoint duality
at `res` (`c⁺ : S`, `c⁻ : dual S`), but drops linear splitting at `par` (allowing both parallel
branches to alias the same context `Γ`). Used to prove that linearity is strictly required for
communication safety even when duality holds. -/
inductive NonLinearProcType : ValCtx → SEnv → Proc → Prop where
  -- Inactive process is always well-typed under unrestricted weakening.
  | inact {Θ : ValCtx} {Γ : SEnv} :
      NonLinearProcType Θ Γ .inact
  -- Value send advances `k` from `!T.S` to `S`.
  | send {Θ : ValCtx} {Γ : SEnv} {k : Endpoint} {T : BaseTy} {S : SType} {e : Expr} {P : Proc} :
      Γ k = some (.send T S) →
      HasExprType Θ e T →
      NonLinearProcType Θ (updateSEnv Γ k S) P →
      NonLinearProcType Θ Γ (.send k e P)
  -- Typed value receive advances `k` from `?T.S` to `S`.
  | recv {Θ : ValCtx} {Γ : SEnv} {k : Endpoint} {x : Var} {T : BaseTy} {S : SType} {P : Proc} :
      Γ k = some (.recv T S) →
      NonLinearProcType (updateValCtx Θ x T) (updateSEnv Γ k S) P →
      NonLinearProcType Θ Γ (.recv k x T P)
  -- Non-linear parallel composition duplicates (aliases) `Γ` across both branches.
  | par {Θ : ValCtx} {Γ : SEnv} {P Q : Proc} :
      NonLinearProcType Θ Γ P →
      NonLinearProcType Θ Γ Q →
      NonLinearProcType Θ Γ (.par P Q)
  -- Channel restriction still enforces exact duality (`c⁺ : S`, `c⁻ : dual S`).
  | res {Θ : ValCtx} {Γ : SEnv} {c : Channel} {S : SType} {P : Proc} :
      NonLinearProcType Θ (extendDual Γ c S) P →
      NonLinearProcType Θ Γ (.res c P)

/-- **Sharpness Counterexample 3d — Duality Alone Without Linearity Breaks Safety:**
Even with exact dual types (`0⁺ : !Nat.end`, `0⁻ : ?Nat.end`), dropping linear context splitting
makes the 3-party aliased race `aliasedThreePartyRace` typable in `NonLinearProcType` (in
`emptySEnv`), yet it exhibits `HasCommError` and reduces via a race to an orphaned sender state,
whereas linear `HasProcType` rejects it in every context. -/
theorem hvk98_non_linear_contraction_breaks_safety :
    NonLinearProcType emptyValCtx emptySEnv aliasedThreePartyRace ∧
    HasCommError aliasedThreePartyRace ∧
    Step aliasedThreePartyRace
      (.res 0 (.par (.send (epPos 0) (.val (.nat 1)) .inact) (.par .inact .inact))) ∧
    (∀ Θ Γ, ¬ HasProcType Θ Γ aliasedThreePartyRace) := by
  have hnl : NonLinearProcType emptyValCtx emptySEnv aliasedThreePartyRace := by
    refine NonLinearProcType.res (S := .send .nat .end) (.par (.par ?_ ?_) ?_)
    · exact .send (S := .end) (by simp [Val.ty]) .val .inact
    · exact .send (S := .end) (by simp [Val.ty]) .val .inact
    · exact .recv (S := .end) (by simp [dual]) .inact
  have hstep : Step aliasedThreePartyRace
      (.res 0 (.par (.send (epPos 0) (.val (.nat 1)) .inact) (.par .inact .inact))) := by
    refine LStep.resClose (c := 0) (p := .pos) (k := .msg .nat) ?_
    refine LStep.struct (.parAssoc _ _ _) ?_ (.refl _)
    exact LStep.parR (LStep.sendRecv (v := .nat 2) rfl rfl)
  exact ⟨hnl, hvk98_non_linear_aliasing_sharpness.2.2.2.1, hstep,
    hvk98_non_linear_aliasing_sharpness.2.2.2.2.2⟩

/-! ### Concrete Kernel-Verified Session Protocols: Arithmetic RPC & Interactive ATM -/

/-- Arithmetic RPC client session type: select `0` (ADD: `!Nat.!Nat.?Nat.end`) or `1`
(NEG: `!Bool.?Bool.end`). -/
def arithClientType : SType :=
  .select
    [ (0, .send .nat (.send .nat (.recv .nat .end)))
    , (1, .send .bool (.recv .bool .end)) ]

/-- Arithmetic RPC server session type: dual external choice offering ADD (`0`) and NEG (`1`). -/
def arithServerType : SType :=
  .branch
    [ (0, .recv .nat (.recv .nat (.send .nat .end)))
    , (1, .recv .bool (.send .bool .end)) ]

/-- Arithmetic RPC server process on endpoint `0⁻` computing `x + y` on label `0` and `!b` on
label `1`. -/
def arithServerProc : Proc :=
  .branch (epNeg 0)
    [ (0, .recv (epNeg 0) 0 .nat
            (.recv (epNeg 0) 1 .nat
              (.send (epNeg 0) (.add (.var 0) (.var 1)) .inact)))
    , (1, .recv (epNeg 0) 0 .bool
            (.send (epNeg 0) (.not (.var 0)) .inact)) ]

/-- Arithmetic RPC client selecting ADD (`0`), sending `a` and `b` on `0⁺`, receiving the sum,
and reporting it on external observation endpoint `1⁺`. -/
def arithAddClientProc (a b : Nat) : Proc :=
  .select (epPos 0) 0
    (.send (epPos 0) (.val (.nat a))
      (.send (epPos 0) (.val (.nat b))
        (.recv (epPos 0) 2 .nat
          (.send (epPos 1) (.var 2) .inact))))

/-- Closed restricted Arithmetic RPC system for `a + b` exposing the computed result on `1⁺`. -/
def arithAddSystem (a b : Nat) : Proc :=
  .res 0 (.par (arithAddClientProc a b) arithServerProc)

/-- Interactive ATM client session type: send PIN (`!Nat`), then branch on server decision
`0` (`OK`: select `0` DEPOSIT or `1` WITHDRAW receiving remaining balance) vs `1` (`DENY`: end). -/
def atmClientType : SType :=
  .send .nat
    (.branch
      [ (0, .select
              [ (0, .send .nat (.recv .nat .end))
              , (1, .send .nat (.recv .nat .end)) ])
      , (1, .end) ])

/-- Interactive ATM server session type: exact dual of `atmClientType`. -/
def atmServerType : SType :=
  .recv .nat
    (.select
      [ (0, .branch
              [ (0, .recv .nat (.send .nat .end))
              , (1, .recv .nat (.send .nat .end)) ])
      , (1, .end) ])

/-- ATM server holding `balance`, checking `pin == 1234`, and handling DEPOSIT (`0`) or
WITHDRAW (`1`) on `0⁻`. -/
def atmServerProc (balance : Nat) : Proc :=
  .recv (epNeg 0) 0 .nat
    (.cond (.eq (.var 0) (.val (.nat 1234)))
      (.select (epNeg 0) 0
        (.branch (epNeg 0)
          [ (0, .recv (epNeg 0) 1 .nat
                  (.send (epNeg 0) (.add (.val (.nat balance)) (.var 1)) .inact))
          , (1, .recv (epNeg 0) 1 .nat
                  (.send (epNeg 0) (.sub (.val (.nat balance)) (.var 1)) .inact)) ]))
      (.select (epNeg 0) 1 .inact))

/-- ATM client presenting `pin`, attempting to withdraw `amt` on `OK` (`0`), or emitting `0` on
`DENY` (`1`), reporting the final observed balance on endpoint `1⁺`. -/
def atmWithdrawClientProc (pin amt : Nat) : Proc :=
  .send (epPos 0) (.val (.nat pin))
    (.branch (epPos 0)
      [ (0, .select (epPos 0) 1
              (.send (epPos 0) (.val (.nat amt))
                (.recv (epPos 0) 2 .nat
                  (.send (epPos 1) (.var 2) .inact))))
      , (1, .send (epPos 1) (.val (.nat 0)) .inact) ])

/-- Restricted ATM client–server session system reporting the final balance on `1⁺`. -/
def atmWithdrawSystem (pin balance amt : Nat) : Proc :=
  .res 0 (.par (atmWithdrawClientProc pin amt) (atmServerProc balance))

/-- Kernel-checked (`rfl`) duality of the Arithmetic RPC client and server session types. -/
theorem arith_types_isDual_rfl : isDual arithClientType arithServerType = true := rfl

/-- Kernel-checked (`rfl`) duality of the interactive ATM client and server session types. -/
theorem atm_types_isDual_rfl : isDual atmClientType atmServerType = true := rfl

/-- Kernel-checked (`rfl`) complete trace membership for the ADD branch of `arithClientType`. -/
theorem arith_add_trace_valid_rfl :
    validTrace arithClientType [.selAct 0, .sendAct .nat, .sendAct .nat, .recvAct .nat] = true :=
  rfl

/-- Kernel-checked (`rfl`) complete trace membership for the authorized ATM withdrawal path. -/
theorem atm_withdraw_trace_valid_rfl :
    validTrace atmClientType [.sendAct .nat, .braAct 0, .selAct 1, .sendAct .nat, .recvAct .nat] =
      true :=
  rfl

/-- Kernel-checked (`rfl`) execution of `arithAddSystem 17 25` computing `17 + 25 = 42`. -/
theorem arith_add_17_25_exec_rfl :
    runFuel 10 (arithAddSystem 17 25) =
      .res 0 (.par (.send (epPos 1) (.val (.nat 42)) .inact) .inact) :=
  rfl

/-- Kernel-checked (`rfl`) execution of `atmWithdrawSystem 1234 100 35` computing `100 - 35 = 65`. -/
theorem atm_withdraw_ok_exec_rfl :
    runFuel 12 (atmWithdrawSystem 1234 100 35) =
      .res 0 (.par (.send (epPos 1) (.val (.nat 65)) .inact) .inact) :=
  rfl

/-- Kernel-checked (`rfl`) execution of `atmWithdrawSystem 9999 100 35` taking the `DENY` branch
and reporting `0`. -/
theorem atm_withdraw_deny_exec_rfl :
    runFuel 12 (atmWithdrawSystem 9999 100 35) =
      .res 0 (.par (.send (epPos 1) (.val (.nat 0)) .inact) .inact) :=
  rfl

/-- Helper: `singleSEnv (epPos 1) (.send .nat .end)` is balanced (only one endpoint is present). -/
private theorem obsCtx_balanced : Balanced (singleSEnv (epPos 1) (.send .nat .end)) := by
  intro k S₁ S₂ h₁ h₂
  by_cases h : k = epPos 1
  · subst h
    simp [singleSEnv, updateSEnv, emptySEnv, Endpoint.dual, epPos, Polarity.flip] at h₂
  · simp [singleSEnv, updateSEnv, h, emptySEnv] at h₁

/-- Helper: `Completed` for a context updated to `.end` at two distinct endpoints. -/
private theorem completed_two_end {k₁ k₂ : Endpoint} :
    Completed (updateSEnv (updateSEnv emptySEnv k₁ .end) k₂ .end) := by
  intro k
  by_cases h₂ : k = k₂
  · subst h₂; simp [IsEndOrNone]
  · rw [updateSEnv_ne _ .end h₂]
    by_cases h₁ : k = k₁
    · subst h₁; simp [IsEndOrNone]
    · simp [updateSEnv, h₁, emptySEnv, IsEndOrNone]

/-- Formal linear session typing proof for `arithAddSystem a b`. -/
theorem arithAddSystem_typed (a b : Nat) :
    HasProcType emptyValCtx (singleSEnv (epPos 1) (.send .nat .end)) (arithAddSystem a b) := by
  refine HasProcType.res (S := arithClientType)
    (by simp [singleSEnv, updateSEnv, emptySEnv, epPos, IsEndOrNone])
    (by simp [singleSEnv, updateSEnv, emptySEnv, epPos, epNeg, IsEndOrNone]) ?_
  let Γ₁ : SEnv := pairSEnv (epPos 1) (.send .nat .end) (epPos 0) arithClientType
  let Γ₂ : SEnv := singleSEnv (epNeg 0) arithServerType
  have hs : Split (extendDual (singleSEnv (epPos 1) (.send .nat .end)) 0 arithClientType) Γ₁ Γ₂ := by
    intro k
    by_cases h0p : k = epPos 0
    · subst h0p
      simp only [extendDual_pos, Γ₁, Γ₂, pairSEnv, singleSEnv, updateSEnv, epPos, epNeg,
        ↓reduceIte, Endpoint.mk.injEq, reduceCtorEq, and_false, emptySEnv]
      exact .left arithClientType
    · by_cases h0n : k = epNeg 0
      · subst h0n
        simp only [extendDual_neg, Γ₁, Γ₂, pairSEnv, singleSEnv, updateSEnv, epPos, epNeg,
          ↓reduceIte, Endpoint.mk.injEq, reduceCtorEq, and_false, emptySEnv]
        exact .right arithServerType
      · by_cases h1p : k = epPos 1
        · subst h1p
          simp only [extendDual, Γ₁, Γ₂, pairSEnv, singleSEnv, updateSEnv, epPos, epNeg,
            ↓reduceIte, Endpoint.mk.injEq, Nat.one_ne_zero, false_and, emptySEnv]
          exact .left (.send .nat .end)
        · simp only [extendDual, Γ₁, Γ₂, pairSEnv, singleSEnv, updateSEnv, h0p, h0n, h1p,
            ↓reduceIte, emptySEnv]
          exact .none
  refine .par hs ?_ ?_
  · -- Client typing on `Γ₁`
    refine .select (bs := [(0, .send .nat (.send .nat (.recv .nat .end))),
                           (1, .send .bool (.recv .bool .end))])
      (S := .send .nat (.send .nat (.recv .nat .end)))
      (by simp [Γ₁, pairSEnv, arithClientType]) rfl ?_
    refine .send (S := .send .nat (.recv .nat .end)) (by simp [Val.ty]) .val ?_
    refine .send (S := .recv .nat .end) (by simp [Val.ty]) .val ?_
    refine .recv (S := .end) (by simp) ?_
    refine .send (T := .nat) (S := .end)
      (by simp [Γ₁, pairSEnv, singleSEnv, updateSEnv, epPos]) (.var (by simp)) ?_
    apply HasProcType.inact
    intro k
    by_cases h1 : k = epPos 1
    · subst h1; simp [IsEndOrNone]
    · by_cases h0 : k = epPos 0
      · subst h0; simp [updateSEnv, h1, IsEndOrNone]
      · simp [Γ₁, pairSEnv, singleSEnv, updateSEnv, h1, h0, emptySEnv, IsEndOrNone]
  · -- Server typing on `Γ₂`
    refine .branch (bsT := [(0, .recv .nat (.recv .nat (.send .nat .end))),
                            (1, .recv .bool (.send .bool .end))])
      (by simp [Γ₂, singleSEnv, arithServerType]) (by intro h; cases h) ?_ ?_
    · intro l S hlk
      simp only [lookupBranch] at hlk
      split at hlk
      · rename_i h0; subst h0; exact ⟨_, rfl⟩
      · split at hlk
        · rename_i h1; subst h1; exact ⟨_, rfl⟩
        · cases hlk
    · intro l S Pbody hlkT hlkP
      simp only [lookupBranch] at hlkT hlkP
      split at hlkT
      · rename_i h0; subst h0
        simp only [↓reduceIte, Option.some.injEq] at hlkT hlkP
        subst hlkT; subst hlkP
        refine .recv (S := .recv .nat (.send .nat .end)) (by simp)
          (.recv (S := .send .nat .end) (by simp)
            (.send (S := .end) (by simp)
              (.add (.var (by simp [updateValCtx])) (.var (by simp [updateValCtx]))) (.inact ?_)))
        intro k
        by_cases hk : k = epNeg 0
        · subst hk; simp [IsEndOrNone]
        · simp [Γ₂, singleSEnv, updateSEnv, hk, emptySEnv, IsEndOrNone]
      · rename_i hne0
        simp only [hne0, ↓reduceIte] at hlkP
        split at hlkT
        · rename_i h1; subst h1
          simp only [↓reduceIte, Option.some.injEq] at hlkT hlkP
          subst hlkT; subst hlkP
          refine .recv (S := .send .bool .end) (by simp)
            (.send (S := .end) (by simp) (.not (.var (by simp [updateValCtx]))) (.inact ?_))
          intro k
          by_cases hk : k = epNeg 0
          · subst hk; simp [IsEndOrNone]
          · simp [Γ₂, singleSEnv, updateSEnv, hk, emptySEnv, IsEndOrNone]
        · cases hlkT

/-- Formal linear session typing proof for `atmWithdrawSystem pin balance amt`. -/
theorem atmWithdrawSystem_typed (pin balance amt : Nat) :
    HasProcType emptyValCtx (singleSEnv (epPos 1) (.send .nat .end))
      (atmWithdrawSystem pin balance amt) := by
  refine HasProcType.res (S := atmClientType)
    (by simp [singleSEnv, updateSEnv, emptySEnv, epPos, IsEndOrNone])
    (by simp [singleSEnv, updateSEnv, emptySEnv, epPos, epNeg, IsEndOrNone]) ?_
  let Γ₁ : SEnv := pairSEnv (epPos 1) (.send .nat .end) (epPos 0) atmClientType
  let Γ₂ : SEnv := singleSEnv (epNeg 0) atmServerType
  have hs : Split (extendDual (singleSEnv (epPos 1) (.send .nat .end)) 0 atmClientType) Γ₁ Γ₂ := by
    intro k
    by_cases h0p : k = epPos 0
    · subst h0p
      simp only [extendDual_pos, Γ₁, Γ₂, pairSEnv, singleSEnv, updateSEnv, epPos, epNeg,
        ↓reduceIte, Endpoint.mk.injEq, reduceCtorEq, and_false, emptySEnv]
      exact .left atmClientType
    · by_cases h0n : k = epNeg 0
      · subst h0n
        simp only [extendDual_neg, Γ₁, Γ₂, pairSEnv, singleSEnv, updateSEnv, epPos, epNeg,
          ↓reduceIte, Endpoint.mk.injEq, reduceCtorEq, and_false, emptySEnv]
        exact .right atmServerType
      · by_cases h1p : k = epPos 1
        · subst h1p
          simp only [extendDual, Γ₁, Γ₂, pairSEnv, singleSEnv, updateSEnv, epPos, epNeg,
            ↓reduceIte, Endpoint.mk.injEq, Nat.one_ne_zero, false_and, emptySEnv]
          exact .left (.send .nat .end)
        · simp only [extendDual, Γ₁, Γ₂, pairSEnv, singleSEnv, updateSEnv, h0p, h0n, h1p,
            ↓reduceIte, emptySEnv]
          exact .none
  refine .par hs ?_ ?_
  · -- ATM client typing on `Γ₁`
    refine .send
      (S := .branch [(0, .select [(0, .send .nat (.recv .nat .end)),
                                  (1, .send .nat (.recv .nat .end))]),
                     (1, .end)])
      (by simp [Γ₁, pairSEnv, atmClientType, Val.ty]) .val ?_
    refine .branch
      (bsT := [(0, .select [(0, .send .nat (.recv .nat .end)),
                            (1, .send .nat (.recv .nat .end))]),
               (1, .end)])
      (by simp) (by intro h; cases h) ?_ ?_
    · intro l S hlk
      simp only [lookupBranch] at hlk
      split at hlk
      · rename_i h0; subst h0; exact ⟨_, rfl⟩
      · split at hlk
        · rename_i h1; subst h1; exact ⟨_, rfl⟩
        · cases hlk
    · intro l S Pbody hlkT hlkP
      simp only [lookupBranch] at hlkT hlkP
      split at hlkT
      · rename_i h0; subst h0
        simp only [↓reduceIte, Option.some.injEq] at hlkT hlkP
        subst hlkT; subst hlkP
        refine .select
          (bs := [(0, .send .nat (.recv .nat .end)), (1, .send .nat (.recv .nat .end))])
          (S := .send .nat (.recv .nat .end)) (by simp) (by simp [lookupBranch]) ?_
        refine .send (S := .recv .nat .end) (by simp [Val.ty]) .val (.recv (S := .end) (by simp) ?_)
        refine .send (T := .nat) (S := .end)
          (by simp [Γ₁, pairSEnv, singleSEnv, updateSEnv, epPos]) (.var (by simp)) ?_
        apply HasProcType.inact
        intro k
        by_cases h1 : k = epPos 1
        · subst h1; simp [IsEndOrNone]
        · by_cases h0 : k = epPos 0
          · subst h0; simp [updateSEnv, h1, IsEndOrNone]
          · simp [Γ₁, pairSEnv, singleSEnv, updateSEnv, h1, h0, emptySEnv, IsEndOrNone]
      · rename_i hne0
        simp only [hne0, ↓reduceIte] at hlkP
        split at hlkT
        · rename_i h1; subst h1
          simp only [↓reduceIte, Option.some.injEq] at hlkT hlkP
          subst hlkT; subst hlkP
          refine .send (S := .end) (by simp [Γ₁, pairSEnv, singleSEnv, updateSEnv, epPos, Val.ty])
            .val ?_
          apply HasProcType.inact
          intro k
          by_cases h1 : k = epPos 1
          · subst h1; simp [IsEndOrNone]
          · by_cases h0 : k = epPos 0
            · subst h0; simp [updateSEnv, h1, IsEndOrNone]
            · simp [Γ₁, pairSEnv, singleSEnv, updateSEnv, h1, h0, emptySEnv, IsEndOrNone]
        · cases hlkT
  · -- ATM server typing on `Γ₂`
    refine .recv
      (S := .select [(0, .branch [(0, .recv .nat (.send .nat .end)),
                                  (1, .recv .nat (.send .nat .end))]),
                     (1, .end)])
      (by simp [Γ₂, singleSEnv, atmServerType]) ?_
    refine .cond (.eq (T := .nat) (.var (by simp [updateValCtx])) .val) ?_ ?_
    · -- OK branch (`pin == 1234`)
      refine .select
        (bs := [(0, .branch [(0, .recv .nat (.send .nat .end)),
                             (1, .recv .nat (.send .nat .end))]),
                (1, .end)])
        (S := .branch [(0, .recv .nat (.send .nat .end)),
                       (1, .recv .nat (.send .nat .end))])
        (by simp) rfl ?_
      refine .branch (bsT := [(0, .recv .nat (.send .nat .end)),
                              (1, .recv .nat (.send .nat .end))])
        (by simp) (by intro h; cases h) ?_ ?_
      · intro l S hlk
        simp only [lookupBranch] at hlk
        split at hlk
        · rename_i h0; subst h0; exact ⟨_, rfl⟩
        · split at hlk
          · rename_i h1; subst h1; exact ⟨_, rfl⟩
          · cases hlk
      · intro l S Pbody hlkT hlkP
        simp only [lookupBranch] at hlkT hlkP
        split at hlkT
        · rename_i h0; subst h0
          simp only [↓reduceIte, Option.some.injEq] at hlkT hlkP
          subst hlkT; subst hlkP
          refine .recv (S := .send .nat .end) (by simp)
            (.send (S := .end) (by simp)
              (.add .val (.var (by simp [updateValCtx]))) (.inact ?_))
          intro k
          by_cases hk : k = epNeg 0
          · subst hk; simp [IsEndOrNone]
          · simp [Γ₂, singleSEnv, updateSEnv, hk, emptySEnv, IsEndOrNone]
        · rename_i hne0
          simp only [hne0, ↓reduceIte] at hlkP
          split at hlkT
          · rename_i h1; subst h1
            simp only [↓reduceIte, Option.some.injEq] at hlkT hlkP
            subst hlkT; subst hlkP
            refine .recv (S := .send .nat .end) (by simp)
              (.send (S := .end) (by simp)
                (.sub .val (.var (by simp [updateValCtx]))) (.inact ?_))
            intro k
            by_cases hk : k = epNeg 0
            · subst hk; simp [IsEndOrNone]
            · simp [Γ₂, singleSEnv, updateSEnv, hk, emptySEnv, IsEndOrNone]
          · cases hlkT
    · -- DENY branch (`pin != 1234`)
      refine .select
        (bs := [(0, .branch [(0, .recv .nat (.send .nat .end)),
                             (1, .recv .nat (.send .nat .end))]),
                (1, .end)])
        (S := .end) (by simp) (by simp [lookupBranch]) (.inact ?_)
      intro k
      by_cases hk : k = epNeg 0
      · subst hk; simp [IsEndOrNone]
      · simp [Γ₂, singleSEnv, updateSEnv, hk, emptySEnv, IsEndOrNone]

/-- **Flagship Theorem 3 — Sharpness Counterexamples & Kernel-Verified Session Protocols:**
Bundles all three sharpness separations (non-dual endpoints, payload/label mismatch, and
non-linear channel aliasing) together with the typed, communication-safe, `rfl`-verified
Arithmetic RPC (`17 + 25 = 42`) and Interactive ATM (`100 - 35 = 65` on valid PIN, `0` on
denied PIN) protocol executions. -/
theorem hvk98_verified_protocol_witnesses :
    -- 1. Non-dual, payload/label mismatch, and aliasing sharpness
    (HasCommError nonDualSendSendProc ∧
     (∀ Γ, ¬ HasProcType emptyValCtx Γ (.res 0 nonDualSendSendProc)) ∧
     HasCommError payloadMismatchProc ∧
     (∀ Γ, ¬ HasProcType emptyValCtx Γ (.res 0 payloadMismatchProc)) ∧
     HasCommError missingLabelProc ∧
     (∀ Γ, ¬ HasProcType emptyValCtx Γ (.res 0 missingLabelProc)) ∧
     HasCommError aliasedEndpointProc ∧
     (∀ Θ Γ, ¬ HasProcType Θ Γ aliasedEndpointProc)) ∧
    -- 2. Arithmetic RPC witness: typed, safe across all reductions, computes 17 + 25 = 42
    (isDual arithClientType arithServerType = true ∧
     StepStar (arithAddSystem 17 25)
       (.res 0 (.par (.send (epPos 1) (.val (.nat 42)) .inact) .inact)) ∧
     (∀ Q, StepStar (arithAddSystem 17 25) Q → ¬ HasCommError Q)) ∧
    -- 3. Interactive ATM witness: typed, safe across all reductions, authorized & denied paths
    (isDual atmClientType atmServerType = true ∧
     StepStar (atmWithdrawSystem 1234 100 35)
       (.res 0 (.par (.send (epPos 1) (.val (.nat 65)) .inact) .inact)) ∧
     StepStar (atmWithdrawSystem 9999 100 35)
       (.res 0 (.par (.send (epPos 1) (.val (.nat 0)) .inact) .inact)) ∧
     (∀ Q, StepStar (atmWithdrawSystem 1234 100 35) Q → ¬ HasCommError Q) ∧
     (∀ Q, StepStar (atmWithdrawSystem 9999 100 35) Q → ¬ HasCommError Q)) := by
  refine ⟨⟨hvk98_non_dual_sharpness.2.2.2.1,
           hvk98_non_dual_sharpness.2.2.2.2.2,
           hvk98_payload_and_label_mismatch_sharpness.1.1,
           hvk98_payload_and_label_mismatch_sharpness.1.2.2,
           hvk98_payload_and_label_mismatch_sharpness.2.1,
           hvk98_payload_and_label_mismatch_sharpness.2.2.2,
           hvk98_non_linear_aliasing_sharpness.2.2.1,
           hvk98_non_linear_aliasing_sharpness.2.2.2.2.1⟩,
          ⟨arith_types_isDual_rfl,
           arith_add_17_25_exec_rfl ▸ runFuel_sound 10 (arithAddSystem 17 25),
           fun Q hst => hvk98_multi_step_safety obsCtx_balanced (arithAddSystem_typed 17 25) hst⟩,
          ⟨atm_types_isDual_rfl,
           atm_withdraw_ok_exec_rfl ▸ runFuel_sound 12 (atmWithdrawSystem 1234 100 35),
           atm_withdraw_deny_exec_rfl ▸ runFuel_sound 12 (atmWithdrawSystem 9999 100 35),
           fun Q hst =>
             hvk98_multi_step_safety obsCtx_balanced (atmWithdrawSystem_typed 1234 100 35) hst,
           fun Q hst =>
             hvk98_multi_step_safety obsCtx_balanced (atmWithdrawSystem_typed 9999 100 35) hst⟩⟩

end PNP.HVK98SubjectReductionFidelityTheorem
