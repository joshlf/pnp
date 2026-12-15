/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.RS59FiniteAutomataCore
import PNP.Moore56SequentialMachineCore
import PNP.GK12DigraphIntervalCore
import PNP.Brzoz64DoubleReversalMinTheorem
import PNP.GantyGV19CongruenceAutomataCore
import PNP.GantyGV19AtomicityDualityTheorem
import PNP.GantyGV19MooreFixpointIsoTheorem

/-!
# Unified Congruence-Based Automata Minimization Atlas (Ganty–Gutiérrez–Valero 2019)

Cross-module synthesis integrating Ganty, Gutiérrez, and Valero's congruence framework (*MFCS 2019*,
LIPIcs 138:77:1–77:14, `doi:10.4230/LIPIcs.MFCS.2019.77`, `arXiv:1906.06194v2`) with four
existing automata-theory formalizations in this library (with zero direct `Mathlib` imports):

1. **`RS59` Bridge (`PNP.RS59FiniteAutomataCore`):**
   - Establishes exact coincidence between `RS59NFA.reverseNFA A` and `nfaRev (RS59NFA.dfaToNFA A)`,
     linking Rabin–Scott's subset reversal `RS59NFA.reverseDFA A` to `detR` and the `Al ≅ (Ar(N^R))^R`
     duality.
2. **`Moore56` Bridge (`PNP.Moore56SequentialMachineCore`):**
   - Embeds any `RS59DFA` as a `Bool`-output `MooreMach`, proves exact equivalence between
     `MooreMach.IndistK`/`Indist` and `mooreIter D k`/`mooreStatePartition D`, lifts Moore's
     `Fintype.card Q - 1` distinguishability bound to sharpen both `mooreIter` and `langIter`
     stabilization to `Fintype.card Q - 1` steps, and identifies `mooreQuotient` with `mooreDFA`.
3. **`GK12` Bridge (`PNP.GK12DigraphIntervalCore`):**
   - Embeds any `RS59DFA` as a `DetAuto`, proves `(mooreStatePartition D).toSetoid` is a
     `DetAuto.IsCongruence` whose quotient equals `dfaToDetAuto (mooreDFA D)`, and transfers
     strong connectivity and synchronizability to `mooreDFA D` and (under reachability) `minR`.
4. **`Brzoz64` Bridge (`PNP.Brzoz64DoubleReversalMinTheorem`):**
   - Converts cleanly between `RS59NFA`/`RS59DFA` and `FinNFA`/`FinDFA`, proving that
     Brzozowski's `brzozowskiMinimizeNFA` produces a DFA isomorphic to both `minR (nfaLang N)` and
     Ganty–Gutiérrez–Valero's `Det^r((Det^r(N^R))^R)` with identical minimal state counts.
5. **Unified Atlas & Concrete Witnesses:**
   - Synthesizes the entire theorem suite alongside a kernel-checked 4-state-to-2-state witness
     for `Brzoz64.redundantEvenDFA` and cross-references the reachability, empty-block, and
     empty-state refutation witnesses.
-/

set_option autoImplicit false

namespace PNP.GantyGV19CongruenceMinAtlas

open PNP.RS59FiniteAutomataCore
open PNP.Moore56SequentialMachineCore
open PNP.GK12DigraphIntervalCore
open PNP.Brzoz64DoubleReversalMinTheorem
open PNP.GantyGV19CongruenceAutomataCore
open PNP.GantyGV19AtomicityDualityTheorem
open PNP.GantyGV19MooreFixpointIsoTheorem

/-! ## Section 1: Bridge to Rabin–Scott (`RS59FiniteAutomataCore`) -/

section RS59Bridge

variable {Q α : Type}

/-- Exact definitional coincidence between `RS59NFA.reverseNFA A` and `nfaRev (dfaToNFA A)`. -/
theorem rs59_reverseNFA_eq_nfaRev [DecidableEq Q] (A : RS59DFA Q α) :
    RS59NFA.reverseNFA A = nfaRev (RS59NFA.dfaToNFA A) :=
  rfl

/-- Exact definitional coincidence between `RS59NFA.reverseDFA A` and
`RS59NFA.subsetDFA (nfaRev (RS59NFA.dfaToNFA A))`. -/
theorem rs59_reverseDFA_eq_subsetDFA_nfaRev [Fintype Q] [DecidableEq Q] (A : RS59DFA Q α) :
    RS59NFA.reverseDFA A = RS59NFA.subsetDFA (nfaRev (RS59NFA.dfaToNFA A)) :=
  rfl

/-- Rabin–Scott's `RS59NFA.reverseDFA A` recognizes the same language as the congruence
determinization `detR (nfaRev (RS59NFA.dfaToNFA A))`. -/
theorem rs59_reverseDFA_accepts_iff_detR [Fintype Q] [DecidableEq Q] (A : RS59DFA Q α)
    (w : List α) :
    (RS59NFA.reverseDFA A).accepts w ↔
      (detR (nfaRev (RS59NFA.dfaToNFA A))).accepts w := by
  have h1 : (RS59NFA.reverseDFA A).accepts w ↔ A.accepts w.reverse :=
    RS59NFA.reverseDFA_accepts A w
  have h2 : (detR (nfaRev (RS59NFA.dfaToNFA A))).accepts w ↔
      w ∈ nfaLang (nfaRev (RS59NFA.dfaToNFA A)) :=
    lemma4_Hr_accepts _ _ _ (rightAuto_saturates _) w
  have h3 : w ∈ nfaLang (nfaRev (RS59NFA.dfaToNFA A)) ↔ A.accepts w.reverse := by
    rw [nfaLang_nfaRev, mem_revLang, mem_nfaLang, RS59NFA.dfaToNFA_accepts]
  exact h1.trans (h2.trans h3).symm

/-- Bridge from `RS59NFA.reverseNFA` to `reachSubsetDFA` and `detR` isomorphism. -/
noncomputable def rs59_detR_reverseNFA_iso_reachSubsetDFA [Fintype Q] [DecidableEq Q]
    (A : RS59DFA Q α) :
    DFAIso (detR (RS59NFA.reverseNFA A))
      (reachSubsetDFA (nfaRev (RS59NFA.dfaToNFA A))) := by
  rw [rs59_reverseNFA_eq_nfaRev A]
  exact theorem14c_detR_iso_reachSubsetDFA (nfaRev (RS59NFA.dfaToNFA A))

end RS59Bridge

/-! ## Section 2: Bridge to Moore (`Moore56SequentialMachineCore`) -/

section Moore56Bridge

variable {Q α : Type}

/-- Embed any `RS59DFA Q α` as a `Bool`-output Moore machine `⟨D.step, D.accept⟩`. -/
def dfaToMooreMach (D : RS59DFA Q α) : MooreMach Q α Bool where
  step := D.step
  out := D.accept

/-- `MooreMach.run` on `dfaToMooreMach D` equals `RS59DFA.evalFrom D`. -/
@[simp] theorem dfaToMooreMach_run (D : RS59DFA Q α) (q : Q) (w : List α) :
    (dfaToMooreMach D).run q w = D.evalFrom q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (D.step q a)

/-- Length-`k` indistinguishability `IndistK (dfaToMooreMach D) k` coincides exactly with the
`k`-step Moore partition `(mooreIter D k).rel`. -/
theorem moore56_indistK_iff_mooreIter (D : RS59DFA Q α) (k : ℕ) (q₁ q₂ : Q) :
    IndistK (dfaToMooreMach D) k q₁ q₂ ↔ (mooreIter D k).rel q₁ q₂ := by
  rw [mooreIter_rel_iff]
  induction k generalizing q₁ q₂ with
  | zero =>
      simp only [indistK_zero_iff, dfaToMooreMach, Nat.le_zero, List.length_eq_zero_iff]
      exact ⟨fun h w hw => by subst hw; exact h, fun h => h [] rfl⟩
  | succ k ih =>
      rw [indistK_succ_iff]
      constructor
      · rintro ⟨h0, hstep⟩ w hw
        cases w with
        | nil => exact h0
        | cons a w' =>
            simp only [List.length_cons, Nat.add_le_add_iff_right] at hw
            exact (ih _ _).mp (hstep a) w' hw
      · intro h
        refine ⟨h [] (Nat.zero_le _), fun a => (ih _ _).mpr fun w hw => ?_⟩
        exact h (a :: w) (Nat.succ_le_succ hw)

/-- Full indistinguishability `Indist (dfaToMooreMach D)` coincides with `mooreStatePartition D`. -/
theorem moore56_indist_iff_mooreStatePartition [Fintype Q] (D : RS59DFA Q α) (q₁ q₂ : Q) :
    Indist (dfaToMooreMach D) q₁ q₂ ↔ (mooreStatePartition D).rel q₁ q₂ := by
  constructor
  · intro h
    exact (moore56_indistK_iff_mooreIter D (Fintype.card Q) q₁ q₂).mp
      (indist_imp_indistK (dfaToMooreMach D) (Fintype.card Q) h)
  · intro h w
    induction w generalizing q₁ q₂ with
    | nil =>
        have h0 : (mooreIter D 0).rel q₁ q₂ :=
          (SetPartition.refines_iff _ _).mp (mooreIter_refines_of_le D (Nat.zero_le _)) q₁ q₂ h
        have ha : D.accept q₁ = D.accept q₂ :=
          (mooreIter_rel_iff D 0 q₁ q₂).mp h0 [] le_rfl
        simp [dfaToMooreMach, ha]
    | cons a w ih =>
        have hf : (mooreRefinePartition D (mooreStatePartition D)).rel q₁ q₂ := by
          rw [mooreStatePartition_is_fixpoint]; exact h
        obtain ⟨h0, hstep⟩ := (mooreRefinePartition_rel D _ _ _).mp hf
        rw [MooreMach.outTrace_cons, MooreMach.outTrace_cons]
        change D.accept q₁ :: (dfaToMooreMach D).outTrace (D.step q₁ a) w =
          D.accept q₂ :: (dfaToMooreMach D).outTrace (D.step q₂ a) w
        rw [h0, ih _ _ (hstep a)]

/-- **Sharpened Stabilization Bound via `Moore56` (`Fintype.card Q - 1` steps):**
Because any `RS59DFA Q α` is inhabited (`⟨D.start⟩`), `moore56_distinguishability_bound_n_sub_1`
sharpens finite stabilization of both `mooreIter D` and (under `ReachableDFA D`) `langIter`
from `Fintype.card Q` down to `Fintype.card Q - 1` steps. -/
theorem moore56_sharpened_stabilization_n_sub_1 [Fintype Q] (D : RS59DFA Q α) :
    mooreIter D (Fintype.card Q - 1) = mooreStatePartition D ∧
      (ReachableDFA D →
        langIter (dfaLang D) (Fintype.card Q - 1) =
          SetPartition.ofSetoid (rightNerodeSetoid (dfaLang D))) := by
  have hn : 1 ≤ Fintype.card Q := Fintype.card_pos_iff.mpr ⟨D.start⟩
  have hm : mooreIter D (Fintype.card Q - 1) = mooreStatePartition D := by
    apply SetPartition.refines_antisymm
    · rw [SetPartition.refines_iff]
      intro q₁ q₂ h
      rw [← moore56_indistK_iff_mooreIter] at h
      rw [← moore56_indist_iff_mooreStatePartition]
      exact (moore56_distinguishability_bound_n_sub_1 (dfaToMooreMach D) hn q₁ q₂).mp h
    · exact mooreIter_refines_of_le D (Nat.sub_le _ _)
  refine ⟨hm, fun hreach => ?_⟩
  apply SetPartition.refines_antisymm <;> rw [SetPartition.refines_iff] <;> intro u v h
  · rw [← mooreIter_eval_rel_iff, hm] at h
    exact (mooreStatePartition_eval_rel_iff D u v).mp h
  · rw [← mooreStatePartition_eval_rel_iff D] at h
    rw [← mooreIter_eval_rel_iff, hm]
    exact h

/-- `Moore56` equivalence between `QuotientState (dfaToMooreMach D)` and `mooreDFA D` states,
and `IsReduced (mooreQuotient (dfaToMooreMach D))` from `moore56_reduction_theorem`. -/
noncomputable def moore56_quotientState_equiv [Fintype Q] (D : RS59DFA Q α) :
    QuotientState (dfaToMooreMach D) ≃ Quotient (mooreStatePartition D).toSetoid where
  toFun := Quotient.lift (fun q => Quotient.mk _ q) (fun q₁ q₂ h =>
    Quotient.sound ((moore56_indist_iff_mooreStatePartition D q₁ q₂).mp h))
  invFun := Quotient.lift (fun q => Quotient.mk _ q) (fun q₁ q₂ h =>
    Quotient.sound ((moore56_indist_iff_mooreStatePartition D q₁ q₂).mpr h))
  left_inv c := by induction c using Quotient.ind with | _ q => rfl
  right_inv c := by induction c using Quotient.ind with | _ q => rfl

/-- Reduction theorem lift from `Moore56SequentialMachineCore`: `mooreQuotient (dfaToMooreMach D)`
is reduced (`IsReduced`) and has no more states than `D`. -/
theorem moore56_reduction_on_dfa [Fintype Q] (D : RS59DFA Q α) :
    IsReduced (mooreQuotient (dfaToMooreMach D)) ∧
      Fintype.card (Quotient (mooreStatePartition D).toSetoid) ≤ Fintype.card Q := by
  refine ⟨mooreQuotient_isReduced (dfaToMooreMach D), ?_⟩
  rw [← Fintype.card_congr (moore56_quotientState_equiv D)]
  exact card_quotientState_le (dfaToMooreMach D)

end Moore56Bridge

/-! ## Section 3: Bridge to Complete Automata & Digraphs (`GK12DigraphIntervalCore`) -/

section GK12Bridge

variable {Q α : Type}

/-- Project any `RS59DFA Q α` onto a `GK12.DetAuto Q α` by forgetting start/accept states. -/
def dfaToDetAuto (D : RS59DFA Q α) : DetAuto Q α where
  step := D.step

/-- `DetAuto.run` on `dfaToDetAuto D` agrees with `RS59DFA.evalFrom D`. -/
@[simp] theorem dfaToDetAuto_run (D : RS59DFA Q α) (q : Q) (w : List α) :
    (dfaToDetAuto D).run q w = D.evalFrom q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (D.step q a)

/-- `(mooreStatePartition D).toSetoid` is a `DetAuto.IsCongruence` on `dfaToDetAuto D`. -/
theorem gk12_mooreStatePartition_isCongruence [Fintype Q] (D : RS59DFA Q α) :
    (dfaToDetAuto D).IsCongruence (mooreStatePartition D).toSetoid := by
  intro q₁ q₂ a h
  have hf : (mooreRefinePartition D (mooreStatePartition D)).rel q₁ q₂ := by
    rw [mooreStatePartition_is_fixpoint]; exact h
  exact (mooreRefinePartition_rel D _ _ _).mp hf |>.2 a

/-- Exact equality between the GK12 quotient `(dfaToDetAuto D).quotient` by
`mooreStatePartition D` and `dfaToDetAuto (mooreDFA D)`. -/
theorem gk12_quotient_eq_dfaToDetAuto_mooreDFA [Fintype Q] (D : RS59DFA Q α) :
    (dfaToDetAuto D).quotient (mooreStatePartition D).toSetoid
        (gk12_mooreStatePartition_isCongruence D) =
      dfaToDetAuto (mooreDFA D) :=
  rfl

/-- Transfer of `StronglyConnected` and `IsSynchronizable` along any `DFAIso`. -/
theorem dfaiso_preserves_gk12_properties {Q₁ Q₂ : Type}
    {A : RS59DFA Q₁ α} {B : RS59DFA Q₂ α} (φ : DFAIso A B) :
    ((dfaToDetAuto A).StronglyConnected → (dfaToDetAuto B).StronglyConnected) ∧
      ((dfaToDetAuto A).IsSynchronizable → (dfaToDetAuto B).IsSynchronizable) := by
  refine ⟨fun hsc q₁' q₂' => ?_, fun ⟨w, hw⟩ => ⟨w, fun q₁' q₂' => ?_⟩⟩
  · obtain ⟨w, hw⟩ := hsc (φ.toEquiv.symm q₁') (φ.toEquiv.symm q₂')
    rw [dfaToDetAuto_run] at hw
    refine ⟨w, ?_⟩
    rw [dfaToDetAuto_run, ← φ.toEquiv.apply_symm_apply q₁', ← φ.map_evalFrom, hw,
      φ.toEquiv.apply_symm_apply]
  · rw [dfaToDetAuto_run, dfaToDetAuto_run,
      ← φ.toEquiv.apply_symm_apply q₁', ← φ.toEquiv.apply_symm_apply q₂',
      ← φ.map_evalFrom, ← φ.map_evalFrom]
    have hrun := hw (φ.toEquiv.symm q₁') (φ.toEquiv.symm q₂')
    rw [dfaToDetAuto_run, dfaToDetAuto_run] at hrun
    rw [hrun]

/-- Strong connectivity and synchronizability transfer from `D` through `mooreDFA D` and
(when `ReachableDFA D`) onto `minR (dfaLang D)`. -/
theorem gk12_mooreDFA_and_minR_properties [Fintype Q] (D : RS59DFA Q α) :
    ((dfaToDetAuto D).StronglyConnected →
      (dfaToDetAuto (mooreDFA D)).StronglyConnected) ∧
      ((dfaToDetAuto D).IsSynchronizable →
        (dfaToDetAuto (mooreDFA D)).IsSynchronizable) ∧
      (ReachableDFA D → (dfaToDetAuto D).StronglyConnected →
        (dfaToDetAuto (minR (dfaLang D))).StronglyConnected) ∧
      (ReachableDFA D → (dfaToDetAuto D).IsSynchronizable →
        (dfaToDetAuto (minR (dfaLang D))).IsSynchronizable) := by
  have hscM : (dfaToDetAuto D).StronglyConnected →
      (dfaToDetAuto (mooreDFA D)).StronglyConnected := fun h => by
    rw [← gk12_quotient_eq_dfaToDetAuto_mooreDFA D]
    exact DetAuto.stronglyConnected_quotient (dfaToDetAuto D)
      (mooreStatePartition D).toSetoid (gk12_mooreStatePartition_isCongruence D) h
  have hsyncM : (dfaToDetAuto D).IsSynchronizable →
      (dfaToDetAuto (mooreDFA D)).IsSynchronizable := fun h => by
    rw [← gk12_quotient_eq_dfaToDetAuto_mooreDFA D]
    exact DetAuto.isSynchronizable_quotient (dfaToDetAuto D)
      (mooreStatePartition D).toSetoid (gk12_mooreStatePartition_isCongruence D) h
  refine ⟨hscM, hsyncM, fun hr hsc => ?_, fun hr hsync => ?_⟩
  · exact (dfaiso_preserves_gk12_properties (theorem29_mooreDFA_iso_minR D hr)).1 (hscM hsc)
  · exact (dfaiso_preserves_gk12_properties (theorem29_mooreDFA_iso_minR D hr)).2 (hsyncM hsync)

end GK12Bridge

/-! ## Section 4: Bridge to Brzozowski (`Brzoz64DoubleReversalMinTheorem`) -/

section Brzoz64Bridge

variable {Q σ α : Type}

/-- Convert an `RS59NFA Q α` on a finite state space into a `FinNFA α Q`. -/
def rs59NFAToFinNFA [Fintype Q] (N : RS59NFA Q α) : FinNFA α Q where
  step q a := Finset.univ.filter (fun q' => N.step q a q')
  start := Finset.univ.filter (fun q => N.start q)
  accept := Finset.univ.filter (fun q => N.accept q)

/-- Reachability equivalence between `FinNFA.evalFrom {q}` and `RS59NFA.reaches`. -/
theorem rs59NFAToFinNFA_evalFrom_singleton [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α)
    (q q' : Q) (w : List α) :
    q' ∈ (rs59NFAToFinNFA N).evalFrom {q} w ↔ N.reaches q w q' := by
  induction w generalizing q with
  | nil => simp [FinNFA.evalFrom, eq_comm]
  | cons a w ih =>
      rw [FinNFA.evalFrom, FinNFA.mem_evalFrom_iff, RS59NFA.reaches_cons]
      constructor
      · rintro ⟨r, hr, hrest⟩
        simp only [FinNFA.stepSet, Finset.singleton_biUnion, rs59NFAToFinNFA,
          Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact ⟨r, hr, (ih r).mp hrest⟩
      · rintro ⟨r, hr, hrest⟩
        refine ⟨r, ?_, (ih r).mpr hrest⟩
        simp only [FinNFA.stepSet, Finset.singleton_biUnion, rs59NFAToFinNFA,
          Finset.mem_filter, Finset.mem_univ, true_and]
        exact hr

/-- Language preservation for `rs59NFAToFinNFA`: `w ∈ (rs59NFAToFinNFA N).accepts ↔ N.accepts w`. -/
theorem rs59NFAToFinNFA_accepts [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) (w : List α) :
    w ∈ (rs59NFAToFinNFA N).accepts ↔ N.accepts w := by
  rw [FinNFA.mem_accepts_iff]
  unfold RS59NFA.accepts
  constructor
  · rintro ⟨p, hp, q, hq, hreach⟩
    simp only [rs59NFAToFinNFA, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    exact ⟨p, q, hp, (rs59NFAToFinNFA_evalFrom_singleton N p q w).mp hreach, hq⟩
  · rintro ⟨p, q, hp, hreach, hq⟩
    refine ⟨p, ?_, q, ?_, (rs59NFAToFinNFA_evalFrom_singleton N p q w).mpr hreach⟩
    · simp only [rs59NFAToFinNFA, Finset.mem_filter, Finset.mem_univ, true_and]; exact hp
    · simp only [rs59NFAToFinNFA, Finset.mem_filter, Finset.mem_univ, true_and]; exact hq

/-- Convert a `FinDFA α σ` into an `RS59DFA σ α`. -/
def finDFAToRS59DFA (M : FinDFA α σ) : RS59DFA σ α where
  start := M.start
  step := M.step
  accept := M.accept

/-- Convert an `RS59DFA Q α` into a `FinDFA α Q`. -/
def rs59DFAToFinDFA (D : RS59DFA Q α) : FinDFA α Q where
  start := D.start
  step := D.step
  accept := D.accept

/-- State-evaluation agreement between `finDFAToRS59DFA M` and `FinDFA.evalFrom`. -/
@[simp] theorem finDFAToRS59DFA_evalFrom (M : FinDFA α σ) (q : σ) (w : List α) :
    (finDFAToRS59DFA M).evalFrom q w = M.evalFrom q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (M.step q a)

/-- Acceptance agreement between `finDFAToRS59DFA M` and `FinDFA.accepts`. -/
theorem finDFAToRS59DFA_accepts (M : FinDFA α σ) (w : List α) :
    (finDFAToRS59DFA M).accepts w ↔ w ∈ M.accepts := by
  change (finDFAToRS59DFA M).accept ((finDFAToRS59DFA M).evalFrom M.start w) = true ↔
    M.toDFA.acceptsFrom M.start w
  rw [finDFAToRS59DFA_evalFrom]
  rfl

/-- Right-language agreement between `dfaRightLang (finDFAToRS59DFA M)` and `M.acceptsFrom`. -/
theorem finDFAToRS59DFA_rightLang (M : FinDFA α σ) (q : σ) :
    dfaRightLang (finDFAToRS59DFA M) q = (M.acceptsFrom q : Set (List α)) := by
  ext w
  change M.accept ((finDFAToRS59DFA M).evalFrom q w) = true ↔ w ∈ M.toDFA.acceptsFrom q
  rw [finDFAToRS59DFA_evalFrom]
  rfl

/-- **Brzozowski–Ganty Double-Reversal Congruence Bridge:**
For any finite NFA `N : RS59NFA Q α` over a finite alphabet `α`, converting `brzozowskiMinimizeNFA`
back to `RS59DFA` produces a minimal DFA isomorphic both to `minR (nfaLang N)` and to
Ganty–Gutiérrez–Valero's congruence double-reversal DFA `Det^r((Det^r(N^R))^R)`, with
identical minimal state counts. -/
theorem brzoz64_ganty19_double_reversal_bridge [Fintype α] [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) :
    let B := finDFAToRS59DFA (brzozowskiMinimizeNFA (rs59NFAToFinNFA N))
    IsMinimalDFA B ∧
      dfaLang B = nfaLang N ∧
      Nonempty (DFAIso B (minR (nfaLang N))) ∧
      Nonempty (DFAIso B
        (@detR _ _ _ (Classical.decEq _)
          (nfaRev (@RS59NFA.dfaToNFA (Quotient (rightAutoSetoid (nfaRev N))) α
            (Classical.decEq _) (detR (nfaRev N)))))) ∧
      ∀ [Fintype (Quotient (rightNerodeSetoid (nfaLang N)))],
        Fintype.card (BrzozMinState (rs59NFAToFinNFA N)) =
          Fintype.card (Quotient (rightNerodeSetoid (nfaLang N))) := by
  intro B
  obtain ⟨hAcc, hReach, hMN, _⟩ := brzoz64_double_reversal_minimization (rs59NFAToFinNFA N)
  have hLang : dfaLang B = nfaLang N := by
    ext w
    rw [mem_dfaLang, finDFAToRS59DFA_accepts, hAcc, rs59NFAToFinNFA_accepts, mem_nfaLang]
  have hMin : IsMinimalDFA B := by
    refine ⟨fun q => ?_, fun q₁ q₂ h => ?_⟩
    · obtain ⟨w, hw⟩ := hReach q
      exact ⟨w, (finDFAToRS59DFA_evalFrom _ _ _).trans hw⟩
    · apply hMN q₁ q₂
      rw [← finDFAToRS59DFA_rightLang, ← finDFAToRS59DFA_rightLang]
      exact h
  have hIsoMinR : DFAIso B (minR (nfaLang N)) :=
    minimalDFA_iso_minR B (nfaLang N) hMin hLang
  have hIsoCongr := hIsoMinR.trans (double_reversal_congruence_corollary N).symm
  refine ⟨hMin, hLang, ⟨hIsoMinR⟩, ⟨hIsoCongr⟩, ?_⟩
  intro inst
  exact @Fintype.card_congr _ _ _ inst hIsoMinR.toEquiv

end Brzoz64Bridge

/-! ## Section 5: Unified Atlas Theorem & Concrete Witnesses -/

section AtlasAndWitnesses

/-- **Unified Ganty–Gutiérrez–Valero (2019) Congruence Minimization Atlas:**
Bundles all major pillars of the formalization on any reachable finite DFA `D` over a finite
alphabet `α` (`N := RS59NFA.dfaToNFA D`):
1. **Figure 1, `Theorem 16`, `Lemma 21`, `Corollary 31`:** Congruence double-reversal
   `detL (detR N^R)` matches `minL (L(N)^R)`, `detR N` is minimal iff `P_{~^r}` saturates
   every left state language (`Theorem 16`) iff `N^R` is atomic (`Lemma 21`), and
   `detL N ≅ partialAtomaton N` (`Corollary 31`).
2. **`Theorem 27`, `Corollary 28`, `Theorem 29` (plus `Moore56` sharpening):**
   `dfaLeftLangSet D` is a `PartIso` between `mooreIter D n` and `langIter (dfaLang D) n` for
   all `n`, stabilization finishes within `Fintype.card Q - 1` steps, and `mooreDFA D` is minimal
   and isomorphic to `minR (dfaLang D)`.
3. **Cross-file Bridges (`Brzoz64` & `GK12`):** `Brzoz64`'s `brzozowskiMinimizeNFA` coincides
   up to isomorphism with `minR (dfaLang D)` and `detR((detR(N^R))^R)`, and `mooreDFA D`
   preserves strong connectivity and synchronizability. -/
theorem ganty19_congruence_minimization_atlas {Q α : Type} [Fintype α] [Fintype Q]
    [DecidableEq Q] (D : RS59DFA Q α) (hreach : ReachableDFA D) :
    let N := RS59NFA.dfaToNFA D
    (Nonempty (NFAIso (@detL _ _ _ (Classical.decEq _)
        (@RS59NFA.dfaToNFA (Quotient (rightAutoSetoid (nfaRev N))) α
          (Classical.decEq _) (detR (nfaRev N))))
      (minL (nfaLang (nfaRev N))))) ∧
      (IsMinimalDFA (detR N) ↔
        ∀ q : Q, (SetPartition.ofSetoid (rightNerodeSetoid (nfaLang N))).Saturates
          (nfaLeftLang N q)) ∧
      (IsAtomicNFA (nfaRev N) ↔ IsMinimalDFA (detR N)) ∧
      Nonempty (NFAIso (detL N) (partialAtomaton N)) ∧
      (∀ n : ℕ, SetPartition.PartIso (mooreIter D n) (langIter (dfaLang D) n)
        (dfaLeftLangSet D)) ∧
      mooreIter D (Fintype.card Q - 1) = mooreStatePartition D ∧
      langIter (dfaLang D) (Fintype.card Q - 1) =
        SetPartition.ofSetoid (rightNerodeSetoid (dfaLang D)) ∧
      IsMinimalDFA (mooreDFA D) ∧
      Nonempty (DFAIso (mooreDFA D) (minR (dfaLang D))) ∧
      Nonempty (DFAIso (finDFAToRS59DFA (brzozowskiMinimizeNFA (rs59NFAToFinNFA N)))
        (minR (nfaLang N))) ∧
      ((dfaToDetAuto D).StronglyConnected → (dfaToDetAuto (mooreDFA D)).StronglyConnected) ∧
      ((dfaToDetAuto D).IsSynchronizable → (dfaToDetAuto (mooreDFA D)).IsSynchronizable) := by
  intro N
  obtain ⟨hSharp1, hSharp2⟩ := moore56_sharpened_stabilization_n_sub_1 D
  obtain ⟨_, _, hIsoBrz, _, _⟩ := brzoz64_ganty19_double_reversal_bridge N
  obtain ⟨hGK1, hGK2, _, _⟩ := gk12_mooreDFA_and_minR_properties D
  refine ⟨⟨figure1_detL_detR_rev_iso_minL_rev N⟩,
    theorem16_detR_minimal_iff_saturated N,
    lemma21_rev_atomic_iff_detR_minimal N,
    ⟨corollary31_detL_iso_partialAtomaton N⟩,
    (theorem27_moore_fixpoint_iso D hreach).1,
    hSharp1,
    hSharp2 hreach,
    theorem29_mooreDFA_isMinimal D hreach,
    ⟨theorem29_mooreDFA_iso_minR D hreach⟩,
    hIsoBrz,
    hGK1,
    hGK2⟩

/-- Kernel-checked concrete synthesis witness linking `Brzoz64.redundantEvenDFA` (`4 -> 2`
states), computable `mooreAlgFinset`, and `minR`, alongside the reachability-failure (`dUnreach`),
empty-block preimage (`preEmptyDFA`), and `Hl` empty-state-absence witnesses. -/
theorem ganty19_concrete_atlas_witness :
    let R := finDFAToRS59DFA redundantEvenDFA
    ReachableDFA R ∧
      (mooreAlgFinset R 2).card = 2 ∧
      (∀ B ∈ mooreAlgFinset R 2, B.Nonempty) ∧
      brzozowskiMinimizeStateCard redundantEvenDFA = 2 ∧
      Fintype.card (BrzozMinState (rs59NFAToFinNFA (RS59NFA.dfaToNFA R))) = 2 ∧
      ¬ ReachableDFA dUnreach ∧
      ¬ IsMinimalDFA (mooreDFA dUnreach) ∧
      ({q : Fin 2 | preEmptyDFA.accept q = true}).Nonempty ∧
      dfaPreLetter preEmptyDFA () {q : Fin 2 | preEmptyDFA.accept q = true} = ∅ ∧
      NoEmptyState (Hl (leftNerodeSetoid (∅ : Set (List Unit)))
        (leftNerode_isLeftCongruence _) ∅) := by
  intro R
  have hReach : ReachableDFA R := by
    intro q
    fin_cases q
    · exact ⟨[], rfl⟩
    · exact ⟨[false], rfl⟩
    · exact ⟨[false, false], rfl⟩
    · exact ⟨[false, false, false], rfl⟩
  have hBrzCard := witness_brzozowskiMinimize_4_to_2
  have hBrzNFA :
      Fintype.card (BrzozMinState (rs59NFAToFinNFA (RS59NFA.dfaToNFA R))) = 2 := by
    obtain ⟨_, _, ⟨hIsoN⟩, _, _⟩ := brzoz64_ganty19_double_reversal_bridge (RS59NFA.dfaToNFA R)
    have hLang : nfaLang (RS59NFA.dfaToNFA R) = dfaLang R := by
      ext w; exact RS59NFA.dfaToNFA_accepts R w
    have hMinEq : DFAIso (minR (nfaLang (RS59NFA.dfaToNFA R))) (minR (dfaLang R)) :=
      minimalDFA_iso_minR _ (dfaLang R) (minR_isMinimal _) (by
        ext w
        rw [mem_dfaLang, minR, lemma4_Hr_accepts _ _ _ (rightNerode_saturates _) w, hLang])
    obtain ⟨hAcc, hRe, hMN, _⟩ := brzoz64_double_reversal_minimization redundantEvenDFA.toFinNFA
    have hMinBrz : IsMinimalDFA (finDFAToRS59DFA (brzozowskiMinimize redundantEvenDFA)) := by
      refine ⟨fun q => ?_, fun q₁ q₂ h => ?_⟩
      · obtain ⟨w, hw⟩ := hRe q
        exact ⟨w, (finDFAToRS59DFA_evalFrom _ _ _).trans hw⟩
      · apply hMN q₁ q₂
        change (brzozowskiMinimize redundantEvenDFA).acceptsFrom q₁ =
          (brzozowskiMinimize redundantEvenDFA).acceptsFrom q₂
        rw [← finDFAToRS59DFA_rightLang, ← finDFAToRS59DFA_rightLang]
        exact h
    have hLangBrz : dfaLang (finDFAToRS59DFA (brzozowskiMinimize redundantEvenDFA)) = dfaLang R := by
      ext w
      dsimp only [R]
      simp only [mem_dfaLang, finDFAToRS59DFA_accepts]
      rw [brzozowskiMinimize, hAcc, FinDFA.toFinNFA_accepts]
    have hIsoFin : DFAIso (finDFAToRS59DFA (brzozowskiMinimize redundantEvenDFA))
        (minR (dfaLang R)) :=
      minimalDFA_iso_minR _ (dfaLang R) hMinBrz hLangBrz
    have hEquiv := (hIsoN.trans (hMinEq.trans hIsoFin.symm)).toEquiv
    rw [Fintype.card_congr hEquiv, hBrzCard.2.2.1]
  refine ⟨hReach, by decide, fun B hB => mooreAlgFinset_nonempty R 2 B hB,
    hBrzCard.2.1, hBrzNFA, dUnreach_not_reachable,
    dUnreach_mooreDFA_not_minimal_and_card_ne.2.2.1,
    preEmptyDFA_preimage_empty_hazard.1,
    preEmptyDFA_preimage_empty_hazard.2.2.1,
    (remark6_Hl_coDFA_noEmptyState _ _ _).2⟩

end AtlasAndWitnesses

end PNP.GantyGV19CongruenceMinAtlas
