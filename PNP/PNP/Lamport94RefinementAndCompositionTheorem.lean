/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Lamport94ActionStutterCore
import PNP.Lamport94TLAFormulaFairnessCore

/-!
# TLA Refinement, Composition as Conjunction, Non-Stuttering Sharpness, and `SF ⊊ WF` (Lamport 1994)

This module proves the three flagship theorem suites of Leslie Lamport, *"The temporal logic of
actions"*, *ACM Transactions on Programming Languages and Systems* **16**(3):872–923 (May 1994,
`doi:10.1145/177492.177726`, Sections 5–7), together with Abadi & Lamport's composition-as-conjunction
theory (1991, 1995) and concrete executable verification witnesses:

## Flagship Theorems

1. **Flagship Theorem 1 — Refinement as Logical Implication (`lamport94_refinement_as_implication`):**
   - Syntactic state substitution `TLAForm.subst f` with exact semantic pullback (`eval_subst`).
   - Step-simulation refinement mapping `StepRefinement C A f I`, allowing concrete non-stuttering
     steps to refine into abstract stuttering steps (`A.vars (f t) = A.vars (f s)`).
   - Local fairness transfer lemmas (`wf_transfer_of_step_sim`, `sf_transfer_of_step_sim`),
     direct TLA logical implication `C.toForm ⊨ A.toForm.subst f`, identity and transitive
     composability of refinements (`StepRefinement.id`, `StepRefinement.comp`), and existential
     hiding witness elimination (`hiding_refinement_of_stepRefinement`).
2. **Flagship Theorem 2 — Composition as Logical Conjunction & Parallel Verifications:**
   - Open-system conjunction (`lamport94_open_composition_conjunction`): `M₁ ∧ M₂ ⊨ M₁`,
     `M₁ ∧ M₂ ⊨ M₂`, stuttering invariance, and monotonicity under refinement.
   - Exact equivalence with interleaved product transitions:
     - Disjoint private state (`lamport94_disjoint_composition_interleaving_equiv`):
       `□[Step₁]_{Prod.fst} ∧ □[Step₂]_{Prod.snd} ↔ □[Step₁ ∨ Step₂]_{id}`.
     - Shared-interface rely/guarantee composition (`lamport94_composition_interleaving_equiv`):
       `□[A₁ ∨ E₁]_{view₁} ∧ □[A₂ ∨ E₂]_{view₂} ↔ □[A₁ ∨ A₂]_{id}` on `JointState L₁ L₂ G`.
   - **Parallel Verification 1 — Lamport's Hour–Minute Clock (`hrMin_refines_hrClock`):**
     Full safety + liveness (`WF1` + `leadsTo_nat_induction`) refinement of `HrMinClock` (`Fin 12 ×
     Fin 60`) onto `HrClock` (`Fin 12`), where minute ticks `0..58` refine to abstract hour
     stuttering steps.
   - **Parallel Verification 2 — 2-Process Producer–Consumer FIFO Queue (`pc_verified_system`):**
     Conjunction `prodSpec ∧ consSpec` proved equivalent to interleaved `□[prodAct ∨ consAct]_{id}`,
     FIFO conservation invariant via `INV1`, and liveness (`∀ n, ◇(consumed > n)`) via `WF1`.
3. **Flagship Theorem 3 — Non-Stuttering Sharpness, `SF ⊊ WF` Separation, and `decide` Witnesses:**
   - **Non-Stuttering Sharpness (`lamport94_nonstuttering_breaks_refinement`):** Omitting `[·]_f`
     (`StrictBoxAction A := □A`) breaks stuttering invariance (`¬ StutterInv (StrictBoxAction hrNext)`)
     AND breaks refinement of `hrMinTrace` onto `HrClock`.
   - **`SF ⊊ WF` Strict Separation (`lamport94_sf_strictly_stronger_than_wf`):** `SF_f(A) ⊨ WF_f(A)`
     with an explicit 3-state alternating-enablement witness `altBeh` satisfying
     `WF_id(commitAct) ∧ ¬ SF_id(commitAct)`.
   - **Kernel-Checked `decide`/`rfl` Witnesses (`lamport94_decide_witnesses`):** Executable trace
     verifiers checking a 121-state `HrMinClock` trace (passes `[hrNext]_id`, fails strict
     `hrNext`), a 7-state Producer–Consumer FIFO trace, and a 10-step `SF ≠ WF` alternating trace.

## Prior-Art Credit

Credits Leslie Lamport (1994 TOPLAS, `doi:10.1145/177492.177726`; 2002 *Specifying Systems*),
Martín Abadi & Leslie Lamport (TCS 1991, TOPLAS 1995), Stephan Merz (Isabelle/HOL `HOL-TLA`),
and prior Coq/Lean formalizations of TLA refinement and composition.
-/

namespace PNP.Lamport94RefinementAndCompositionTheorem

open PNP.Lamport94ActionStutterCore
open PNP.Lamport94TLAFormulaFairnessCore

universe u v

/-! ## Section 1: Flagship Theorem 1 — Refinement as Logical Implication (Lamport §5–§6) -/

/-- Maps a behavior `σ` over `S₁` pointwise along a refinement mapping `f : S₁ → S₂`. -/
def mapBehavior {S₁ : Type u} {S₂ : Type v} (f : S₁ → S₂) (σ : Behavior S₁) : Behavior S₂ :=
  fun n => f (σ n)

/-- Mapping a behavior commutes with `suffix`. -/
@[simp] theorem mapBehavior_suffix {S₁ : Type u} {S₂ : Type v}
    (f : S₁ → S₂) (σ : Behavior S₁) (k : ℕ) :
    mapBehavior f (suffix σ k) = suffix (mapBehavior f σ) k :=
  rfl

/-- Mapping along `id` is the identity on behaviors. -/
@[simp] theorem mapBehavior_id {S : Type u} (σ : Behavior S) :
    mapBehavior id σ = σ :=
  rfl

/-- Mapping along `g ∘ f` equals composing the behavior maps. -/
@[simp] theorem mapBehavior_comp {S₁ : Type u} {S₂ : Type u} {S₃ : Type u}
    (g : S₂ → S₃) (f : S₁ → S₂) (σ : Behavior S₁) :
    mapBehavior (g ∘ f) σ = mapBehavior g (mapBehavior f σ) :=
  rfl

/-- Syntactic state-mapping substitution `φ[f]` pulling back a `TLAForm S₂` along `f : S₁ → S₂`
(Lamport 1994 §5.1). -/
def substForm {S₁ : Type u} {S₂ : Type u} (f : S₁ → S₂) : TLAForm S₂ → TLAForm S₁
  | .statePred P => .statePred (fun s => P (f s))
  | .boxAction A w => .boxAction (fun s t => A (f s) (f t)) (w ∘ f)
  | .not φ => .not (substForm f φ)
  | .and φ ψ => .and (substForm f φ) (substForm f ψ)
  | .always φ => .always (substForm f φ)

/-- Exact Substitution Lemma: `(substForm f φ).eval σ ↔ φ.eval (mapBehavior f σ)`. -/
theorem eval_substForm {S₁ : Type u} {S₂ : Type u} (f : S₁ → S₂) (φ : TLAForm S₂)
    (σ : Behavior S₁) :
    (substForm f φ).eval σ ↔ φ.eval (mapBehavior f σ) := by
  induction φ generalizing σ with
  | statePred P => rfl
  | boxAction A w =>
    simp only [substForm, TLAForm.eval_boxAction, boxAction_iff, mapBehavior, stutterAction_comp]
  | not ψ ih =>
    simp only [substForm, TLAForm.eval_not, ih]
  | and ψ χ ihψ ihχ =>
    simp only [substForm, TLAForm.eval_and, ihψ, ihχ]
  | always ψ ih =>
    simp only [substForm, TLAForm.eval_always, Always]
    constructor
    · intro h k
      exact (ih (suffix σ k)).mp (h k)
    · intro h k
      exact (ih (suffix σ k)).mpr (h k)

/-- `substForm` preserves TLA entailment: `(φ ⊨ ψ) → (φ[f] ⊨ ψ[f])`. -/
theorem substForm_entails {S₁ : Type u} {S₂ : Type u} (f : S₁ → S₂)
    {φ ψ : TLAForm S₂} (h : TLAEntails φ ψ) :
    TLAEntails (substForm f φ) (substForm f ψ) := by
  intro σ hφ
  rw [eval_substForm] at hφ ⊢
  exact h (mapBehavior f σ) hφ

/-- Local step-simulation transfer lemma for Weak Fairness: if under concrete invariant `□I`,
every concrete `⟨A₁⟩_{v₁}` step maps to an abstract `⟨A₂⟩_w` step AND abstract enabledness
`Enabled ⟨A₂⟩_w (f s)` implies concrete enabledness `Enabled ⟨A₁⟩_{v₁} s`, then `WF_{v₁}(A₁)`
transfers directly to `WF_w(A₂)[f]`. -/
theorem wf_transfer_of_step_sim {S₁ S₂ V₁ V₂ : Type u}
    {I : StatePred S₁} {A₁ : Action S₁} {v₁ : S₁ → V₁}
    {A₂ : Action S₂} {w : S₂ → V₂} (f : S₁ → S₂)
    (hstep : ∀ s t, I s → angleAction A₁ v₁ s t → angleAction A₂ w (f s) (f t))
    (hen : ∀ s, I s → Enabled (angleAction A₂ w) (f s) → Enabled (angleAction A₁ v₁) s)
    {σ : Behavior S₁} (hI : Always (liftPred I) σ) (hWF : (TLAForm.wf A₁ v₁).eval σ) :
    (substForm f (TLAForm.wf A₂ w)).eval σ := by
  rw [eval_substForm, TLAForm.wf_eval_iff_imp]
  rw [TLAForm.wf_eval_iff_imp] at hWF
  intro hEvEn
  rw [evAlways_iff] at hEvEn
  obtain ⟨n, hn⟩ := hEvEn
  have hEvEn₁ : EvAlways (liftPred (Enabled (angleAction A₁ v₁))) σ := by
    rw [evAlways_iff]
    refine ⟨n, fun k hnk => ?_⟩
    have hIk : I (σ k) := by simpa [Always, liftPred, suffix] using hI k
    have hEn2 : Enabled (angleAction A₂ w) (f (σ k)) := by
      simpa [liftPred, suffix, mapBehavior] using hn k hnk
    simpa [liftPred, suffix] using hen (σ k) hIk hEn2
  have hInf₁ := hWF hEvEn₁
  rw [infOften_iff] at hInf₁ ⊢
  intro m
  obtain ⟨k, hmk, hAct₁⟩ := hInf₁ m
  have hIk : I (σ k) := by simpa [Always, liftPred, suffix] using hI k
  have hAct₁' : angleAction A₁ v₁ (σ k) (σ (k + 1)) := by
    simpa [actionStep, suffix, Nat.add_comm] using hAct₁
  have hAct₂ := hstep (σ k) (σ (k + 1)) hIk hAct₁'
  exact ⟨k, hmk, by simpa [actionStep, suffix, mapBehavior, Nat.add_comm] using hAct₂⟩

/-- Local step-simulation transfer lemma for Strong Fairness: under the same invariant-guarded
action simulation and enabledness reflection hypotheses, `SF_{v₁}(A₁)` transfers directly to
`SF_w(A₂)[f]`. -/
theorem sf_transfer_of_step_sim {S₁ S₂ V₁ V₂ : Type u}
    {I : StatePred S₁} {A₁ : Action S₁} {v₁ : S₁ → V₁}
    {A₂ : Action S₂} {w : S₂ → V₂} (f : S₁ → S₂)
    (hstep : ∀ s t, I s → angleAction A₁ v₁ s t → angleAction A₂ w (f s) (f t))
    (hen : ∀ s, I s → Enabled (angleAction A₂ w) (f s) → Enabled (angleAction A₁ v₁) s)
    {σ : Behavior S₁} (hI : Always (liftPred I) σ) (hSF : (TLAForm.sf A₁ v₁).eval σ) :
    (substForm f (TLAForm.sf A₂ w)).eval σ := by
  rw [eval_substForm, TLAForm.sf_eval_iff_imp]
  rw [TLAForm.sf_eval_iff_imp] at hSF
  intro hInfEn
  rw [infOften_iff] at hInfEn
  have hInfEn₁ : InfOften (liftPred (Enabled (angleAction A₁ v₁))) σ := by
    rw [infOften_iff]
    intro n
    obtain ⟨k, hnk, hEn2⟩ := hInfEn n
    have hIk : I (σ k) := by simpa [Always, liftPred, suffix] using hI k
    have hEn2' : Enabled (angleAction A₂ w) (f (σ k)) := by
      simpa [liftPred, suffix, mapBehavior] using hEn2
    exact ⟨k, hnk, by simpa [liftPred, suffix] using hen (σ k) hIk hEn2'⟩
  have hInf₁ := hSF hInfEn₁
  rw [infOften_iff] at hInf₁ ⊢
  intro m
  obtain ⟨k, hmk, hAct₁⟩ := hInf₁ m
  have hIk : I (σ k) := by simpa [Always, liftPred, suffix] using hI k
  have hAct₁' : angleAction A₁ v₁ (σ k) (σ (k + 1)) := by
    simpa [actionStep, suffix, Nat.add_comm] using hAct₁
  have hAct₂ := hstep (σ k) (σ (k + 1)) hIk hAct₁'
  exact ⟨k, hmk, by simpa [actionStep, suffix, mapBehavior, Nat.add_comm] using hAct₂⟩

/-- A TLA step-simulation refinement mapping from concrete specification `C` to abstract
specification `A` along `f : S₁ → S₂` guarded by concrete inductive invariant `I : StatePred S₁`.
Concrete steps `C.next s t` are explicitly allowed to map to abstract stuttering steps
`A.vars (f t) = A.vars (f s)` via `stutterAction A.next A.vars (f s) (f t)`. -/
structure StepRefinement {S₁ S₂ V₁ V₂ : Type u}
    (C : TLASpec S₁ V₁) (A : TLASpec S₂ V₂) (f : S₁ → S₂) (I : StatePred S₁) : Prop where
  -- Initial concrete states satisfy the invariant `I`.
  init_inv : ∀ s, C.init s → I s
  -- Every concrete `[C.next]_{C.vars}` step preserves `I`.
  step_inv : ∀ s t, I s → stutterAction C.next C.vars s t → I t
  -- Every initial concrete state maps to an initial abstract state.
  init_ref : ∀ s, C.init s → A.init (f s)
  -- Under `I`, every `[C.next]_{C.vars}` step refines into `[A.next]_{A.vars}` (allowing stuttering).
  step_ref : ∀ s t, I s → stutterAction C.next C.vars s t →
    stutterAction A.next A.vars (f s) (f t)
  -- Every abstract weak-fairness obligation is entailed by `C`.
  wf_ref : ∀ B ∈ A.weakFair, TLAEntails C.toForm (substForm f (TLAForm.wf B A.vars))
  -- Every abstract strong-fairness obligation is entailed by `C`.
  sf_ref : ∀ B ∈ A.strongFair, TLAEntails C.toForm (substForm f (TLAForm.sf B A.vars))

/-- Identity step refinement: every TLA specification refines itself along `id`. -/
theorem StepRefinement.id {S V : Type u} (spec : TLASpec S V) :
    StepRefinement spec spec id (fun _ => True) where
  init_inv _ _ := trivial
  step_inv _ _ _ _ := trivial
  init_ref _ h := h
  step_ref _ _ _ h := h
  wf_ref B hB σ hσ := by
    rw [eval_substForm, mapBehavior_id]
    exact ((spec.eval_toForm σ).mp hσ).2.2.1 B hB
  sf_ref B hB σ hσ := by
    rw [eval_substForm, mapBehavior_id]
    exact ((spec.eval_toForm σ).mp hσ).2.2.2 B hB

/-- **Flagship Theorem 1 — Refinement as Logical Implication (Lamport 1994 §5):**
Every `StepRefinement C A f I` yields:
1. Direct syntactic TLA logical implication `C.toForm ⊨ A.toForm[f]`,
2. Pointwise behavioral refinement `∀ σ, C.toForm.eval σ → A.toForm.eval (mapBehavior f σ)`, and
3. Concrete invariant certification `C.toForm ⊨ □I`. -/
theorem lamport94_refinement_as_implication {S₁ S₂ V₁ V₂ : Type u}
    {C : TLASpec S₁ V₁} {A : TLASpec S₂ V₂} {f : S₁ → S₂} {I : StatePred S₁}
    (href : StepRefinement C A f I) :
    TLAEntails C.toForm (substForm f A.toForm) ∧
    (∀ σ, C.toForm.eval σ → A.toForm.eval (mapBehavior f σ)) ∧
    TLAEntails C.toForm (.always (.statePred I)) := by
  have hInv : TLAEntails C.toForm (.always (.statePred I)) := by
    intro σ hC
    obtain ⟨hInit, hBox, _, _⟩ := (C.eval_toForm σ).mp hC
    exact inv1 href.step_inv (href.init_inv (σ 0) hInit) hBox
  have hBeh : ∀ σ, C.toForm.eval σ → A.toForm.eval (mapBehavior f σ) := by
    intro σ hC
    obtain ⟨hInit, hBox, _, _⟩ := (C.eval_toForm σ).mp hC
    have hIall : Always (liftPred I) σ := hInv σ hC
    rw [A.eval_toForm]
    refine ⟨href.init_ref (σ 0) hInit, ?_, ?_, ?_⟩
    · rw [boxAction_iff] at hBox ⊢
      intro k
      have hIk : I (σ k) := by simpa [Always, liftPred, suffix] using hIall k
      exact href.step_ref (σ k) (σ (k + 1)) hIk (hBox k)
    · intro B hB
      exact (eval_substForm f (TLAForm.wf B A.vars) σ).mp (href.wf_ref B hB σ hC)
    · intro B hB
      exact (eval_substForm f (TLAForm.sf B A.vars) σ).mp (href.sf_ref B hB σ hC)
  refine ⟨fun σ hC => (eval_substForm f A.toForm σ).mpr (hBeh σ hC), hBeh, hInv⟩

/-- Transitive composition of step refinements: if `C` refines `M` via `(f, I₁)` and `M` refines
`A` via `(g, I₂)`, then `C` refines `A` via `(g ∘ f, fun s => I₁ s ∧ I₂ (f s))`. -/
theorem StepRefinement.comp {S₁ S₂ S₃ V₁ V₂ V₃ : Type u}
    {C : TLASpec S₁ V₁} {M : TLASpec S₂ V₂} {A : TLASpec S₃ V₃}
    {f : S₁ → S₂} {g : S₂ → S₃} {I₁ : StatePred S₁} {I₂ : StatePred S₂}
    (h₁ : StepRefinement C M f I₁) (h₂ : StepRefinement M A g I₂) :
    StepRefinement C A (g ∘ f) (fun s => I₁ s ∧ I₂ (f s)) where
  init_inv s hs := ⟨h₁.init_inv s hs, h₂.init_inv (f s) (h₁.init_ref s hs)⟩
  step_inv s t hI hst :=
    ⟨h₁.step_inv s t hI.1 hst, h₂.step_inv (f s) (f t) hI.2 (h₁.step_ref s t hI.1 hst)⟩
  init_ref s hs := h₂.init_ref (f s) (h₁.init_ref s hs)
  step_ref s t hI hst := h₂.step_ref (f s) (f t) hI.2 (h₁.step_ref s t hI.1 hst)
  wf_ref B hB σ hC := by
    have hM : M.toForm.eval (mapBehavior f σ) :=
      (lamport94_refinement_as_implication h₁).2.1 σ hC
    rw [eval_substForm, mapBehavior_comp]
    exact (eval_substForm g (TLAForm.wf B A.vars) (mapBehavior f σ)).mp (h₂.wf_ref B hB _ hM)
  sf_ref B hB σ hC := by
    have hM : M.toForm.eval (mapBehavior f σ) :=
      (lamport94_refinement_as_implication h₁).2.1 σ hC
    rw [eval_substForm, mapBehavior_comp]
    exact (eval_substForm g (TLAForm.sf B A.vars) (mapBehavior f σ)).mp (h₂.sf_ref B hB _ hM)

/-- Existential hiding consequence of refinement (Lamport §7.2): if a concrete specification on
visible + internal state `S × X` refines an abstract specification `A` on `S` via `Prod.fst`,
then `Hiding C.toForm.eval` implies `A.toForm.eval`. -/
theorem hiding_refinement_of_stepRefinement {S X V₁ V₂ : Type u}
    {C : TLASpec (S × X) V₁} {A : TLASpec S V₂} {I : StatePred (S × X)}
    (href : StepRefinement C A Prod.fst I) :
    ∀ σ : Behavior S, Hiding C.toForm.eval σ → A.toForm.eval σ :=
  fun _ h => hiding_elim (tlaSpec_stutter_invariant A)
    (lamport94_refinement_as_implication href).2.1 h

/-! ## Section 2: Flagship Theorem 2 — Composition as Logical Conjunction (`Spec₁ ∧ Spec₂`) -/

/-- **Flagship Theorem 2a — Open-System Composition as Conjunction (Lamport §7.3, Abadi–Lamport
1995):** Conjoining two TLA specifications `M₁` and `M₂` yields a stuttering-invariant composite
specification entailing both `M₁` and `M₂` and monotone with respect to refinement. -/
theorem lamport94_open_composition_conjunction {S : Type u} (M₁ M₂ : TLAForm S) :
    TLAEntails (.and M₁ M₂) M₁ ∧
    TLAEntails (.and M₁ M₂) M₂ ∧
    StutterInv (TLAForm.and M₁ M₂).eval ∧
    (∀ A₁ A₂ : TLAForm S, TLAEntails M₁ A₁ → TLAEntails M₂ A₂ →
      TLAEntails (.and M₁ M₂) (.and A₁ A₂)) :=
  ⟨fun _ h => h.1,
   fun _ h => h.2,
   tla_stutter_invariant (.and M₁ M₂),
   fun _ _ h₁ h₂ σ h => ⟨h₁ σ h.1, h₂ σ h.2⟩⟩

/-- **Disjoint-State Composition = Interleaving (Lamport §7.3):**
For two components acting on disjoint private state `L₁ × L₂` via `Step₁` (which preserves `L₂`)
and `Step₂` (which preserves `L₁`), the logical conjunction `□[Step₁]_{Prod.fst} ∧ □[Step₂]_{Prod.snd}`
is logically equivalent to the interleaved product transition `□[Step₁ ∨ Step₂]_{id}`! -/
theorem lamport94_disjoint_composition_interleaving_equiv {L₁ L₂ : Type u}
    (A₁ : Action L₁) (A₂ : Action L₂) :
    let Step₁ : Action (L₁ × L₂) := fun s t => A₁ s.1 t.1 ∧ t.2 = s.2
    let Step₂ : Action (L₁ × L₂) := fun s t => A₂ s.2 t.2 ∧ t.1 = s.1
    ∀ σ : Behavior (L₁ × L₂),
      (TLAForm.and (.boxAction Step₁ Prod.fst) (.boxAction Step₂ Prod.snd)).eval σ ↔
      (TLAForm.boxAction (fun s t => Step₁ s t ∨ Step₂ s t) id).eval σ := by
  intro Step₁ Step₂ σ
  simp only [TLAForm.eval_and, TLAForm.eval_boxAction, boxAction_iff, stutterAction, id_eq]
  constructor
  · rintro ⟨h₁, h₂⟩ k
    have s₁ := h₁ k
    have s₂ := h₂ k
    rcases s₁ with ⟨hA₁, h2eq⟩ | h1eq
    · exact Or.inl (Or.inl ⟨hA₁, h2eq⟩)
    · rcases s₂ with ⟨hA₂, _⟩ | h2eq
      · exact Or.inl (Or.inr ⟨hA₂, h1eq⟩)
      · exact Or.inr (Prod.ext h1eq h2eq)
  · intro h
    refine ⟨fun k => ?_, fun k => ?_⟩
    · rcases h k with (⟨hA₁, h2eq⟩ | ⟨_, h1eq⟩) | heq
      · exact Or.inl ⟨hA₁, h2eq⟩
      · exact Or.inr h1eq
      · exact Or.inr (congrArg Prod.fst heq)
    · rcases h k with (⟨_, h2eq⟩ | ⟨hA₂, h1eq⟩) | heq
      · exact Or.inr h2eq
      · exact Or.inl ⟨hA₂, h1eq⟩
      · exact Or.inr (congrArg Prod.snd heq)

/-- Joint state space of two concurrent components with private states `L₁`, `L₂` and a shared
interface `G`. -/
abbrev JointState (L₁ : Type u) (L₂ : Type u) (G : Type u) : Type u := L₁ × L₂ × G

/-- Component 1's visible state tuple `(l₁, g)` on `JointState L₁ L₂ G`. -/
def view₁ {L₁ L₂ G : Type u} (s : JointState L₁ L₂ G) : L₁ × G := (s.1, s.2.2)

/-- Component 2's visible state tuple `(l₂, g)` on `JointState L₁ L₂ G`. -/
def view₂ {L₁ L₂ G : Type u} (s : JointState L₁ L₂ G) : L₂ × G := (s.2.1, s.2.2)

/-- Shared interface projection `g` on `JointState L₁ L₂ G`. -/
def shared {L₁ L₂ G : Type u} (s : JointState L₁ L₂ G) : G := s.2.2

/-- **Flagship Theorem 2b — Shared-Interface Composition = Interleaving (Lamport §7.3,
Abadi–Lamport 1995):**
On `JointState L₁ L₂ G`, given component actions `A₁, A₂` and environment assumptions `E₁, E₂`
such that:
1. Component 1's actions satisfy Component 2's environment assumption (`A₁ → E₂`),
2. Component 2's actions satisfy Component 1's environment assumption (`A₂ → E₁`),
3. Environment assumptions are mutually disjoint (`¬ (E₁ ∧ E₂)`), and
4. Every environment step visibly modifies the shared interface `G` (`E₁ → g' ≠ g`, `E₂ → g' ≠ g`),
the open-system conjunction `□[A₁ ∨ E₁]_{view₁} ∧ □[A₂ ∨ E₂]_{view₂}` is logically equivalent to
the interleaved product transition `□[A₁ ∨ A₂]_{id}`! -/
theorem lamport94_composition_interleaving_equiv {L₁ L₂ G : Type u}
    (A₁ A₂ E₁ E₂ : Action (JointState L₁ L₂ G))
    (hA₁E₂ : ∀ s t, A₁ s t → E₂ s t)
    (hA₂E₁ : ∀ s t, A₂ s t → E₁ s t)
    (hDisj : ∀ s t, ¬ (E₁ s t ∧ E₂ s t))
    (hE₁G : ∀ s t, E₁ s t → shared t ≠ shared s)
    (hE₂G : ∀ s t, E₂ s t → shared t ≠ shared s) :
    ∀ σ : Behavior (JointState L₁ L₂ G),
      (TLAForm.and (.boxAction (fun s t => A₁ s t ∨ E₁ s t) view₁)
                   (.boxAction (fun s t => A₂ s t ∨ E₂ s t) view₂)).eval σ ↔
      (TLAForm.boxAction (fun s t => A₁ s t ∨ A₂ s t) id).eval σ := by
  intro σ
  simp only [TLAForm.eval_and, TLAForm.eval_boxAction, boxAction_iff, stutterAction, id_eq]
  constructor
  · rintro ⟨h₁, h₂⟩ k
    rcases h₁ k with (hA₁ | hE₁) | hv₁
    · exact Or.inl (Or.inl hA₁)
    · rcases h₂ k with (hA₂ | hE₂) | hv₂
      · exact Or.inl (Or.inr hA₂)
      · exact False.elim (hDisj _ _ ⟨hE₁, hE₂⟩)
      · have hg : shared (σ (k + 1)) = shared (σ k) := (Prod.mk.inj hv₂).2
        exact False.elim (hE₁G _ _ hE₁ hg)
    · rcases h₂ k with (hA₂ | hE₂) | hv₂
      · exact Or.inl (Or.inr hA₂)
      · have hg : shared (σ (k + 1)) = shared (σ k) := (Prod.mk.inj hv₁).2
        exact False.elim (hE₂G _ _ hE₂ hg)
      · right
        have h1 : (σ (k + 1)).1 = (σ k).1 := (Prod.mk.inj hv₁).1
        have h2 : (σ (k + 1)).2.1 = (σ k).2.1 := (Prod.mk.inj hv₂).1
        have hg : (σ (k + 1)).2.2 = (σ k).2.2 := (Prod.mk.inj hv₁).2
        exact Prod.ext h1 (Prod.ext h2 hg)
  · intro h
    refine ⟨fun k => ?_, fun k => ?_⟩
    · rcases h k with (hA₁ | hA₂) | heq
      · exact Or.inl (Or.inl hA₁)
      · exact Or.inl (Or.inr (hA₂E₁ _ _ hA₂))
      · exact Or.inr (congrArg view₁ heq)
    · rcases h k with (hA₁ | hA₂) | heq
      · exact Or.inl (Or.inr (hA₁E₂ _ _ hA₁))
      · exact Or.inl (Or.inl hA₂)
      · exact Or.inr (congrArg view₂ heq)

/-! ## Section 3: Parallel Verification 1 — Lamport's Hour–Minute Clock (`HrMinClock ⊨ HrClock`) -/

/-- Hour-clock state: hours `0..11` modulo 12 (`Fin 12`). -/
abbrev HrState : Type := Fin 12

/-- Hour–minute clock state: `(hour, minute)` in `Fin 12 × Fin 60`. -/
abbrev HrMinState : Type := Fin 12 × Fin 60

/-- Refinement mapping projecting an hour–minute state to its hour component. -/
def projHr : HrMinState → HrState := Prod.fst

/-- Abstract hour-clock next-state action: increments hour modulo 12 (`hr' = hr + 1`). -/
def hrNext : Action HrState := fun h h' => h' = h + 1

/-- Concrete hour–minute clock next-state action: increments minute, rolling hour at `59 → 0`. -/
def hrMinNext : Action HrMinState :=
  fun s t =>
    if s.2.val + 1 < 60 then
      t.1 = s.1 ∧ t.2 = s.2 + 1
    else
      t.1 = s.1 + 1 ∧ t.2 = 0

/-- Abstract Hour Clock specification `□[hrNext]_id ∧ WF_id(hrNext)` (Lamport §2–§4). -/
def hrClockSpec : TLASpec HrState HrState where
  init := fun _ => True
  next := hrNext
  vars := id
  weakFair := [hrNext]
  strongFair := []

/-- Concrete Hour–Minute Clock specification `□[hrMinNext]_id ∧ WF_id(hrMinNext)`. -/
def hrMinClockSpec : TLASpec HrMinState HrMinState where
  init := fun _ => True
  next := hrMinNext
  vars := id
  weakFair := [hrMinNext]
  strongFair := []

/-- Auxiliary: `h + 1 ≠ h` in `Fin 12`. -/
theorem hr_add_one_ne (h : HrState) : h + 1 ≠ h := by
  intro heq
  have hval := congrArg Fin.val heq
  have hlt : h.val < 12 := h.isLt
  change (h.val + 1) % 12 = h.val at hval
  omega

/-- Auxiliary: `m + 1 ≠ m` in `Fin 60`. -/
theorem min_add_one_ne (m : Fin 60) : m + 1 ≠ m := by
  intro heq
  have hval := congrArg Fin.val heq
  have hlt : m.val < 60 := m.isLt
  change (m.val + 1) % 60 = m.val at hval
  omega

/-- Every `hrMinNext` transition is strictly non-stuttering on `HrMinState`. -/
theorem hrMinNext_ne {s t : HrMinState} (h : hrMinNext s t) : t ≠ s := by
  intro heq
  rw [heq] at h
  unfold hrMinNext at h
  split_ifs at h with hlt
  · exact min_add_one_ne s.2 h.2.symm
  · exact hr_add_one_ne s.1 h.1.symm

/-- `⟨hrMinNext⟩_id` is enabled in every `HrMinState`. -/
theorem hrMinNext_always_enabled (s : HrMinState) :
    Enabled (angleAction hrMinNext id) s := by
  by_cases hlt : s.2.val + 1 < 60
  · refine ⟨(s.1, s.2 + 1), ?_, ?_⟩
    · simp [hrMinNext, hlt]
    · intro heq
      exact min_add_one_ne s.2 (congrArg Prod.snd heq)
  · refine ⟨(s.1 + 1, 0), ?_, ?_⟩
    · simp [hrMinNext, hlt]
    · intro heq
      exact hr_add_one_ne s.1 (congrArg Prod.fst heq)

/-- Step safety refinement: every `[hrMinNext]_id` step refines to `[hrNext]_id` under `projHr`.
Minute ticks `0..58` refine into abstract **stuttering** steps `projHr t = projHr s`! -/
theorem hrMin_step_refines_hr (s t : HrMinState) (h : stutterAction hrMinNext id s t) :
    stutterAction hrNext id (projHr s) (projHr t) := by
  rcases h with hstep | heq
  · unfold hrMinNext at hstep
    split_ifs at hstep with hlt
    · exact Or.inr hstep.1
    · exact Or.inl hstep.1
  · exact Or.inr (congrArg projHr heq)

/-- Liveness of `HrMinClock` proved using `WF1` + `leadsTo_nat_induction`: starting from any hour
`h`, the clock eventually advances to `h + 1`! -/
theorem hrMin_hour_leadsTo_next (h : HrState) :
    TLAEntails hrMinClockSpec.toForm
      (.leadsTo (.statePred (fun s : HrMinState => s.1 = h))
                (.statePred (fun s : HrMinState => s.1 = h + 1))) := by
  -- Use `tla_leadsTo_nat_induction` on remaining minutes `d = 59 - m.val`.
  let P : ℕ → StatePred HrMinState := fun d s => s.1 = h ∧ 59 - s.2.val = d
  let Q : StatePred HrMinState := fun s => s.1 = h + 1
  have hStep : ∀ d : ℕ, TLAEntails hrMinClockSpec.toForm
      (.leadsTo (.statePred (P d)) (.statePred (fun s => Q s ∨ ∃ d' < d, P d' s))) := by
    intro d σ hSpec
    obtain ⟨_, hBox, hWFs, _⟩ := (hrMinClockSpec.eval_toForm σ).mp hSpec
    have hWF : (TLAForm.wf hrMinNext id).eval σ := hWFs hrMinNext (List.mem_cons_self ..)
    rw [TLAForm.eval_leadsTo]
    refine wf1 (N := hrMinNext) (A := hrMinNext) (f := id) ?_ ?_ ?_ hBox hWF
    · -- `P d ∧ [hrMinNext]_id → P d' ∨ Q' ∨ ∃ d' < d, P d'`
      intro s t hPs hst
      rcases hst with hact | heq
      · right
        unfold hrMinNext at hact
        split_ifs at hact with hlt
        · right
          refine ⟨59 - (s.2 + 1).val, ?_, ?_, by rw [hact.2]⟩
          · have hval : (s.2 + 1).val = s.2.val + 1 := by
              change (s.2.val + 1) % 60 = s.2.val + 1
              exact Nat.mod_eq_of_lt hlt
            have hs2 : s.2.val < 60 := s.2.isLt
            omega
          · exact hact.1.trans hPs.1
        · left
          exact hact.1.trans (congrArg (· + 1) hPs.1)
      · left
        subst heq
        exact hPs
    · -- `P d ∧ ⟨hrMinNext ∧ hrMinNext⟩_id → Q' ∨ ∃ d' < d, P d'`
      intro s t hPs hact
      have hact' : hrMinNext s t := hact.1.1
      unfold hrMinNext at hact'
      split_ifs at hact' with hlt
      · right
        refine ⟨59 - (s.2 + 1).val, ?_, ?_, by rw [hact'.2]⟩
        · have hval : (s.2 + 1).val = s.2.val + 1 := by
            change (s.2.val + 1) % 60 = s.2.val + 1
            exact Nat.mod_eq_of_lt hlt
          have hs2 : s.2.val < 60 := s.2.isLt
          omega
        · exact hact'.1.trans hPs.1
      · left
        exact hact'.1.trans (congrArg (· + 1) hPs.1)
    · intro s _
      exact hrMinNext_always_enabled s
  have hInd := tla_leadsTo_nat_induction hrMinClockSpec.toForm P Q hStep
  intro σ hSpec
  rw [TLAForm.eval_leadsTo]
  intro k hHk
  have hHk' : (σ k).1 = h := by simpa [liftPred, suffix] using hHk
  have hPd : P (59 - (σ k).2.val) (σ k) := ⟨hHk', rfl⟩
  have hL := (TLAForm.eval_leadsTo _ _ σ).mp (hInd (59 - (σ k).2.val) σ hSpec)
  exact hL k (by simpa [liftPred, suffix] using hPd)

/-- **Parallel Verification 1 (`HrMinClock ⊨ HrClock[projHr]`):**
`hrMinClockSpec` is a full `StepRefinement` (both safety AND weak-fairness liveness!) of
`hrClockSpec` along `projHr`, yielding `hrMinClockSpec.toForm ⊨ hrClockSpec.toForm[projHr]`. -/
theorem hrMin_refines_hrClock :
    StepRefinement hrMinClockSpec hrClockSpec projHr (fun _ => True) ∧
    TLAEntails hrMinClockSpec.toForm (substForm projHr hrClockSpec.toForm) := by
  have href : StepRefinement hrMinClockSpec hrClockSpec projHr (fun _ => True) :=
    { init_inv := fun _ _ => trivial
      step_inv := fun _ _ _ _ => trivial
      init_ref := fun _ _ => trivial
      step_ref := fun s t _ h => hrMin_step_refines_hr s t h
      wf_ref := by
        intro B hB σ hSpec
        simp only [hrClockSpec, List.mem_singleton] at hB
        subst hB
        rw [eval_substForm]
        refine wf_of_infOften_step hrNext id ?_
        rw [infOften_iff]
        intro n
        -- From state `σ n` at hour `h = (σ n).1`, `hrMin_hour_leadsTo_next` reaches `h + 1`.
        let h := (σ n).1
        have hLeads := (TLAForm.eval_leadsTo _ _ σ).mp (hrMin_hour_leadsTo_next h σ hSpec)
        obtain ⟨d, hd⟩ := hLeads n (by simp [suffix, h])
        have hd' : (σ (d + n)).1 = h + 1 := by simpa [liftPred, suffix] using hd
        -- Find the earliest index `j ≥ n` where `(σ j).1 ≠ h`; the preceding step is `⟨hrNext⟩_id`!
        classical
        have hex : ∃ j, n ≤ j ∧ (σ j).1 ≠ h :=
          ⟨d + n, Nat.le_add_left n d, by rw [hd']; exact hr_add_one_ne h⟩
        let j := Nat.find hex
        have hj := Nat.find_spec hex
        have hj_gt : n < j := by
          by_contra hle
          have hjeq : Nat.find hex = n := le_antisymm (Nat.le_of_not_gt hle) hj.1
          exact hj.2 (by rw [hjeq])
        have hj1_eq : (σ (j - 1)).1 = h := by
          have hmin := Nat.find_min hex (show j - 1 < j by omega)
          exact Classical.byContradiction fun hne => hmin ⟨by omega, hne⟩
        have hBox := ((hrMinClockSpec.eval_toForm σ).mp hSpec).2.1
        have hstep := hrMin_step_refines_hr (σ (j - 1)) (σ j) (by
          have hsub : (j - 1) + 1 = j := by omega
          rw [← hsub]
          exact (boxAction_iff hrMinNext id σ).mp hBox (j - 1))
        have hhr : hrNext (projHr (σ (j - 1))) (projHr (σ j)) := by
          rcases hstep with hact | heq
          · exact hact
          · exact False.elim (hj.2 (heq.trans hj1_eq))
        refine ⟨j - 1, by omega, ?_⟩
        have hsub : (j - 1) + 1 = j := by omega
        change angleAction hrNext id (projHr (σ (0 + (j - 1)))) (projHr (σ (1 + (j - 1))))
        rw [Nat.zero_add, Nat.add_comm 1 (j - 1), hsub]
        exact ⟨hhr, by change (σ j).1 ≠ (σ (j - 1)).1; rw [hj1_eq]; exact hj.2⟩
      sf_ref := fun _ hB => False.elim (List.not_mem_nil hB) }
  exact ⟨href, (lamport94_refinement_as_implication href).1⟩

/-! ## Section 4: Parallel Verification 2 — 2-Process Producer–Consumer FIFO Queue -/

/-- State of the 2-process Producer–Consumer system: `(produced, consumed, buf)` on
`JointState ℕ ℕ (List ℕ)`. -/
abbrev PCState : Type := JointState ℕ ℕ (List ℕ)

/-- Producer action: appends `produced` to `buf`, increments `produced`, leaves `consumed` fixed. -/
def prodAct : Action PCState :=
  fun s t => t.1 = s.1 + 1 ∧ t.2.1 = s.2.1 ∧ t.2.2 = s.2.2 ++ [s.1]

/-- Consumer action: pops `consumed` from the head of `buf`, increments `consumed`, leaves
`produced` fixed. -/
def consAct : Action PCState :=
  fun s t => t.1 = s.1 ∧ t.2.1 = s.2.1 + 1 ∧ ∃ rest, s.2.2 = s.2.1 :: rest ∧ t.2.2 = rest

/-- Producer's environment assumption on consumer steps: `produced` unchanged, one element popped. -/
def consEnv : Action PCState :=
  fun s t => t.1 = s.1 ∧ ∃ x rest, s.2.2 = x :: rest ∧ t.2.2 = rest

/-- Consumer's environment assumption on producer steps: `consumed` unchanged, one element appended. -/
def prodEnv : Action PCState :=
  fun s t => t.2.1 = s.2.1 ∧ ∃ x, t.2.2 = s.2.2 ++ [x]

/-- Open-system Producer component specification on `(produced, buf)`. -/
def prodSpec : TLAForm PCState :=
  .and (.statePred (fun s => s.1 = 0 ∧ s.2.2 = []))
       (.and (.boxAction (fun s t => prodAct s t ∨ consEnv s t) view₁)
             (.wf prodAct view₁))

/-- Open-system Consumer component specification on `(consumed, buf)`. -/
def consSpec : TLAForm PCState :=
  .and (.statePred (fun s => s.2.1 = 0 ∧ s.2.2 = []))
       (.and (.boxAction (fun s t => consAct s t ∨ prodEnv s t) view₂)
             (.wf consAct view₂))

/-- Interleaved product specification of the 2-process Producer–Consumer system. -/
def pcInterleavedSpec : TLAForm PCState :=
  .and (.statePred (fun s => s.1 = 0 ∧ s.2.1 = 0 ∧ s.2.2 = []))
       (.and (.boxAction (fun s t => prodAct s t ∨ consAct s t) id)
             (.and (.wf prodAct view₁) (.wf consAct view₂)))

/-- FIFO conservation invariant: `produced = consumed + buf.length` and
`buf = [consumed, consumed + 1, ..., produced - 1]`. -/
def pcInv : StatePred PCState :=
  fun s => s.1 = s.2.1 + s.2.2.length ∧ s.2.2 = List.range' s.2.1 s.2.2.length

/-- Composition Equivalence for Producer–Consumer: `prodSpec ∧ consSpec` is logically equivalent
to `pcInterleavedSpec`, proved directly via `lamport94_composition_interleaving_equiv`! -/
theorem pc_composition_equiv (σ : Behavior PCState) :
    (TLAForm.and prodSpec consSpec).eval σ ↔ pcInterleavedSpec.eval σ := by
  have hComp := lamport94_composition_interleaving_equiv prodAct consAct consEnv prodEnv
    (fun s t h => ⟨h.2.1, s.1, h.2.2⟩)
    (fun s t h => ⟨h.1, s.2.1, h.2.2⟩)
    (by
      rintro s t ⟨⟨_, x, rest, hbuf, hbuf'⟩, ⟨_, y, happ⟩⟩
      have hlen1 : t.2.2.length + 1 = s.2.2.length := by rw [hbuf, hbuf']; simp
      have hlen2 : t.2.2.length = s.2.2.length + 1 := by rw [happ]; simp
      omega)
    (by
      rintro s t ⟨_, x, rest, hbuf, hbuf'⟩ hEq
      have hlen : t.2.2.length = s.2.2.length := congrArg List.length hEq
      rw [hbuf, hbuf'] at hlen
      simp at hlen)
    (by
      rintro s t ⟨_, x, happ⟩ hEq
      have hlen : t.2.2.length = s.2.2.length := congrArg List.length hEq
      rw [happ] at hlen
      simp at hlen)
    σ
  simp only [prodSpec, consSpec, pcInterleavedSpec, TLAForm.eval_and, TLAForm.eval_statePred] at hComp ⊢
  constructor
  · rintro ⟨⟨⟨hp0, hb0⟩, hBox₁, hWF₁⟩, ⟨⟨hc0, _⟩, hBox₂, hWF₂⟩⟩
    exact ⟨⟨hp0, hc0, hb0⟩, hComp.mp ⟨hBox₁, hBox₂⟩, hWF₁, hWF₂⟩
  · rintro ⟨⟨hp0, hc0, hb0⟩, hBox, hWF₁, hWF₂⟩
    obtain ⟨hBox₁, hBox₂⟩ := hComp.mpr hBox
    exact ⟨⟨⟨hp0, hb0⟩, hBox₁, hWF₁⟩, ⟨⟨hc0, hb0⟩, hBox₂, hWF₂⟩⟩

/-- Safety verification of Producer–Consumer via `INV1`: `prodSpec ∧ consSpec ⊨ □pcInv`. -/
theorem pc_fifo_invariant :
    TLAEntails (.and prodSpec consSpec) (.always (.statePred pcInv)) := by
  intro σ hPC
  obtain ⟨⟨hp0, hc0, hb0⟩, hBox, _, _⟩ := (pc_composition_equiv σ).mp hPC
  refine inv1 ?_ ?_ hBox
  · intro s t hI hst
    rcases hst with (hProd | hCons) | heq
    · rcases hProd with ⟨hp, hc, hb⟩
      have hlen : t.2.2.length = s.2.2.length + 1 := by rw [hb]; simp
      have hI1 : s.1 = s.2.1 + s.2.2.length := hI.1
      refine ⟨by omega, ?_⟩
      rw [hlen, hb, hc, List.range'_concat, ← hI.2]
      simp [hI1]
    · rcases hCons with ⟨hp, hc, rest, hbuf, hbuf'⟩
      have hlen_s : s.2.2.length = rest.length + 1 := by rw [hbuf]; simp
      have hlen_t : t.2.2.length = rest.length := by rw [hbuf']
      have hI1 : s.1 = s.2.1 + s.2.2.length := hI.1
      refine ⟨by omega, ?_⟩
      have hrange := hI.2
      rw [hlen_s, List.range'_succ, hbuf] at hrange
      have hrest : rest = List.range' (s.2.1 + 1) rest.length := (List.cons.inj hrange).2
      rw [hbuf', hc]
      exact hrest
    · subst heq
      exact hI
  · simp [liftPred, pcInv, hp0, hc0, hb0]

/-- `⟨prodAct⟩_{view₁}` is always enabled in every `PCState`. -/
theorem prodAct_always_enabled (s : PCState) :
    Enabled (angleAction prodAct view₁) s := by
  refine ⟨(s.1 + 1, s.2.1, s.2.2 ++ [s.1]), ⟨rfl, rfl, rfl⟩, ?_⟩
  intro heq
  have hp : s.1 + 1 = s.1 := congrArg Prod.fst heq
  omega

/-- `⟨consAct⟩_{view₂}` is enabled whenever `pcInv s` and `s.2.1 < s.1` (nonempty FIFO buffer). -/
theorem consAct_enabled_of_lt {s : PCState} (hI : pcInv s) (hlt : s.2.1 < s.1) :
    Enabled (angleAction consAct view₂) s := by
  have hpos : 0 < s.2.2.length := by have := hI.1; omega
  cases hlen : s.2.2.length with
  | zero => omega
  | succ m =>
    have hbuf : s.2.2 = s.2.1 :: List.range' (s.2.1 + 1) m := by
      have hr := hI.2
      rw [hlen, List.range'_succ] at hr
      exact hr
    refine ⟨(s.1, s.2.1 + 1, List.range' (s.2.1 + 1) m),
            ⟨rfl, rfl, List.range' (s.2.1 + 1) m, hbuf, rfl⟩, ?_⟩
    intro heq
    have hc : s.2.1 + 1 = s.2.1 := congrArg Prod.fst heq
    omega

/-- Liveness of Producer (`WF1`): for every `k : ℕ`, `(produced = k) ↝ (produced = k + 1)`. -/
theorem pc_producer_leadsTo_succ (k : ℕ) :
    TLAEntails (.and prodSpec consSpec)
      (.leadsTo (.statePred (fun s : PCState => s.1 = k))
                (.statePred (fun s : PCState => s.1 = k + 1))) := by
  intro σ hPC
  obtain ⟨⟨_, hBox₁, hWF₁⟩, _⟩ := hPC
  rw [TLAForm.eval_leadsTo]
  refine wf1 (N := fun s t => prodAct s t ∨ consEnv s t) (A := prodAct) (f := view₁) ?_ ?_ ?_ hBox₁ hWF₁
  · intro s t hsk hst
    rcases hst with (hProd | hEnv) | heq
    · exact Or.inr (hProd.1.trans (congrArg (· + 1) hsk))
    · exact Or.inl (hEnv.1.trans hsk)
    · exact Or.inl ((congrArg Prod.fst heq).trans hsk)
  · intro s t hsk hact
    exact hact.1.2.1.trans (congrArg (· + 1) hsk)
  · intro s _
    exact prodAct_always_enabled s

/-- Compositional liveness of Consumer (`WF1` using ONLY `consSpec`, without referencing
`prodSpec`!): whenever `consumed = k` and `k` is at the head of `buf`, `(consumed = k ∧ ∃ rest,
buf = k :: rest) ↝ (consumed = k + 1)`. -/
theorem pc_consumer_leadsTo_succ (k : ℕ) :
    TLAEntails consSpec
      (.leadsTo (.statePred (fun s : PCState => s.2.1 = k ∧ ∃ rest, s.2.2 = k :: rest))
                (.statePred (fun s : PCState => s.2.1 = k + 1))) := by
  intro σ ⟨_, hBox₂, hWF₂⟩
  rw [TLAForm.eval_leadsTo]
  refine wf1 (N := fun s t => consAct s t ∨ prodEnv s t) (A := consAct) (f := view₂)
    ?_ ?_ ?_ hBox₂ hWF₂
  · intro s t ⟨hck, rest, hbuf⟩ hst
    rcases hst with (hCons | hEnv) | heq
    · exact Or.inr (hCons.2.1.trans (congrArg (· + 1) hck))
    · left
      obtain ⟨x, happ⟩ := hEnv.2
      refine ⟨hEnv.1.trans hck, rest ++ [x], ?_⟩
      rw [happ, hbuf]
      rfl
    · left
      exact ⟨(congrArg Prod.fst heq).trans hck, rest, (congrArg Prod.snd heq).trans hbuf⟩
  · intro s t ⟨hck, _⟩ hact
    exact hact.1.2.2.1.trans (congrArg (· + 1) hck)
  · intro s ⟨hck, rest, hbuf⟩
    refine ⟨(s.1, s.2.1 + 1, rest), ⟨rfl, rfl, rest, by rw [hck, hbuf], rfl⟩, ?_⟩
    intro heq
    have hc : s.2.1 + 1 = s.2.1 := congrArg Prod.fst heq
    omega

/-- **Parallel Verification 2 (`pc_verified_system`):**
The conjunction `prodSpec ∧ consSpec` of the two open-system components:
1. Equals the interleaved product `pcInterleavedSpec`,
2. Preserves the FIFO conservation invariant `□pcInv`, and
3. Satisfies end-to-end liveness: every item `n : ℕ` is eventually produced (`◇(n < produced)`)
   AND eventually consumed (`◇(n < consumed)`). -/
theorem pc_verified_system :
    (∀ σ, (TLAForm.and prodSpec consSpec).eval σ ↔ pcInterleavedSpec.eval σ) ∧
    TLAEntails (.and prodSpec consSpec) (.always (.statePred pcInv)) ∧
    (∀ n : ℕ, TLAEntails (.and prodSpec consSpec)
      (.eventually (.statePred (fun s : PCState => n < s.1 ∧ n < s.2.1)))) := by
  refine ⟨pc_composition_equiv, pc_fifo_invariant, ?_⟩
  intro n σ hPC
  have hInv : Always (liftPred pcInv) σ := pc_fifo_invariant σ hPC
  have hInit : (σ 0).1 = 0 ∧ (σ 0).2.1 = 0 := by
    have h := (pc_composition_equiv σ).mp hPC
    exact ⟨h.1.1, h.1.2.1⟩
  -- Step 1: By induction on `m`, `∃ k, (σ k).1 = m` (so `∃ k, n < (σ k).1`).
  have hProdReaches : ∀ m : ℕ, ∃ k : ℕ, (σ k).1 = m := by
    intro m
    induction m with
    | zero => exact ⟨0, hInit.1⟩
    | succ m ih =>
      obtain ⟨k, hk⟩ := ih
      have hL := (TLAForm.eval_leadsTo _ _ σ).mp (pc_producer_leadsTo_succ m σ hPC)
      obtain ⟨d, hd⟩ := hL k (by simpa [liftPred, suffix] using hk)
      exact ⟨d + k, by simpa [liftPred, suffix] using hd⟩
  -- Monotonicity of `produced` along `σ`.
  have hProdMono : ∀ a b : ℕ, a ≤ b → (σ a).1 ≤ (σ b).1 := by
    intro a b hab
    have hBox := ((pc_composition_equiv σ).mp hPC).2.1
    rw [TLAForm.eval_boxAction, boxAction_iff] at hBox
    have hstep : ∀ j, (σ j).1 ≤ (σ (j + 1)).1 := by
      intro j
      rcases hBox j with (hP | hC) | heq
      · have := hP.1; omega
      · have := hC.1; omega
      · simp only [id_eq] at heq; rw [heq]
    have hdiff : ∀ d, (σ a).1 ≤ (σ (a + d)).1 := by
      intro d
      induction d with
      | zero => exact le_rfl
      | succ d ih => exact le_trans ih (hstep (a + d))
    simpa [Nat.add_sub_cancel' hab] using hdiff (b - a)
  -- Step 2: By induction on `m`, `∃ k, (σ k).2.1 = m` (using `WF1` on `consSpec` directly).
  have hConsReaches : ∀ m : ℕ, ∃ k : ℕ, (σ k).2.1 = m := by
    intro m
    induction m with
    | zero => exact ⟨0, hInit.2⟩
    | succ m ih =>
      obtain ⟨k₁, hk₁⟩ := ih
      obtain ⟨k₂, hk₂⟩ := hProdReaches (m + 1)
      -- Wait at `k = max k₁ k₂`: if `(σ k).2.1 > m` we already passed `m + 1`; else `= m` and `< produced`!
      -- Even cleaner: prove `∀ k, (σ k).2.1 = m → ∃ j ≥ k, (σ j).2.1 = m + 1`!
      have hStepCons : ∃ j ≥ k₁, (σ j).2.1 = m + 1 := by
        by_contra hno
        have hno' : ∀ j, k₁ ≤ j → (σ j).2.1 ≠ m + 1 := fun j hkj heq => hno ⟨j, hkj, heq⟩
        have hBox := ((pc_composition_equiv σ).mp hPC).2.1
        rw [TLAForm.eval_boxAction, boxAction_iff] at hBox
        -- `(σ j).2.1 = m` for all `j ≥ k₁`.
        have hConstC : ∀ j, k₁ ≤ j → (σ j).2.1 = m := by
          intro j hkj
          have hdiff : ∀ d, (σ (k₁ + d)).2.1 = m := by
            intro d
            induction d with
            | zero => simpa using hk₁
            | succ d ihd =>
              rcases hBox (k₁ + d) with (hP | hC) | heq
              · exact hP.2.1.trans ihd
              · exact False.elim (hno' (k₁ + d + 1) (by omega) (hC.2.1.trans (congrArg (· + 1) ihd)))
              · simp only [id_eq] at heq
                rw [← Nat.add_assoc, heq]
                exact ihd
          simpa [Nat.add_sub_cancel' hkj] using hdiff (j - k₁)
        -- For all `j ≥ max k₁ k₂`, `m < (σ j).1` and `(σ j).2.1 = m`, so `⟨consAct⟩_{view₂}` is enabled!
        have hEvEn : EvAlways (liftPred (Enabled (angleAction consAct view₂))) σ := by
          rw [evAlways_iff]
          refine ⟨max k₁ k₂, fun j hj => ?_⟩
          have hIj : pcInv (σ j) := by simpa [Always, liftPred, suffix] using hInv j
          have hCj : (σ j).2.1 = m := hConstC j (le_trans (le_max_left k₁ k₂) hj)
          have hPj : m + 1 ≤ (σ j).1 := by
            rw [← hk₂]
            exact hProdMono k₂ j (le_trans (le_max_right k₁ k₂) hj)
          simpa [liftPred, suffix] using consAct_enabled_of_lt hIj (by omega)
        have hWF₂ := ((pc_composition_equiv σ).mp hPC).2.2.2
        rw [TLAForm.wf_eval_iff_imp] at hWF₂
        have hInf := hWF₂ hEvEn
        rw [infOften_iff] at hInf
        obtain ⟨j, hkj, hact⟩ := hInf k₁
        have hact' : angleAction consAct view₂ (σ j) (σ (j + 1)) := by
          simpa [actionStep, suffix, Nat.add_comm] using hact
        have hCj : (σ j).2.1 = m := hConstC j hkj
        exact hno' (j + 1) (by omega) (hact'.1.2.1.trans (congrArg (· + 1) hCj))
      obtain ⟨j, _, hj⟩ := hStepCons
      exact ⟨j, hj⟩
  obtain ⟨k, hk⟩ := hConsReaches (n + 1)
  have hIk : pcInv (σ k) := by simpa [Always, liftPred, suffix] using hInv k
  have hPk : n < (σ k).1 := by have := hIk.1; omega
  rw [TLAForm.eval_eventually]
  exact ⟨k, by simpa [liftPred, suffix] using And.intro hPk (show n < (σ k).2.1 by omega)⟩

/-! ## Section 5: Flagship Theorem 3 — Non-Stuttering Sharpness & `SF ⊊ WF` + `decide` Witnesses -/

/-- Non-stuttering boxed action `□A` (omitting Lamport's `[·]_f` stuttering bracket). -/
def StrictBoxAction {S : Type u} (A : Action S) : TemporalProp S :=
  Always (actionStep A)

/-- Canonical stutter-free hour-clock behavior: `0, 1, 2, ..., 11, 0, ...`. -/
def hrTrace : Behavior HrState :=
  fun n => ⟨n % 12, Nat.mod_lt n (by decide)⟩

/-- Stuttering-equivalent hour-clock behavior that repeats state `0` at indices `0` and `1`, then
advances identically to `hrTrace`. -/
def hrTraceStutter0 : Behavior HrState :=
  fun n => if n = 0 then 0 else hrTrace (n - 1)

/-- Concrete hour–minute clock behavior advancing by 1 minute per step:
`(0, 0), (0, 1), ..., (0, 59), (1, 0), ...`. -/
def hrMinTrace : Behavior HrMinState :=
  fun n => (⟨(n / 60) % 12, Nat.mod_lt _ (by decide)⟩, ⟨n % 60, Nat.mod_lt _ (by decide)⟩)

/-- `hrTraceStutter0` is a stuttering expansion of (hence stuttering-equivalent to) `hrTrace`. -/
theorem hrTraceStutter0_stutterEquiv : StutterEquiv hrTraceStutter0 hrTrace := by
  refine stutterEquiv_of_stutterExt ⟨fun n => n - 1, ⟨rfl, ?_, ?_⟩, ?_⟩
  · intro n
    cases n with
    | zero => left; rfl
    | succ n => right; rfl
  · intro m
    exact ⟨m + 1, by omega⟩
  · intro n
    cases n with
    | zero =>
      simp [hrTraceStutter0, hrTrace]
    | succ n =>
      simp [hrTraceStutter0]

/-- `hrMinTrace` satisfies the full `hrMinClockSpec` (initial condition, `□[hrMinNext]_id`, and
`WF_id(hrMinNext)`). -/
theorem hrMinTrace_satisfies_spec : hrMinClockSpec.toForm.eval hrMinTrace := by
  rw [hrMinClockSpec.eval_toForm]
  have hStep : ∀ k, hrMinNext (hrMinTrace k) (hrMinTrace (k + 1)) := by
    intro k
    unfold hrMinNext hrMinTrace
    dsimp only
    split_ifs with hlt
    · constructor
      · apply Fin.ext
        have hdiv : (k + 1) / 60 = k / 60 := by omega
        simp [hdiv]
      · apply Fin.ext
        change (k + 1) % 60 = (k % 60 + 1) % 60
        omega
    · have hmod : k % 60 = 59 := by omega
      constructor
      · apply Fin.ext
        have hdiv : (k + 1) / 60 = k / 60 + 1 := by omega
        change ((k + 1) / 60) % 12 = ((k / 60) % 12 + 1) % 12
        rw [hdiv]
        omega
      · apply Fin.ext
        change (k + 1) % 60 = 0
        omega
  refine ⟨trivial, ?_, ?_, fun _ h => False.elim (List.not_mem_nil h)⟩
  · rw [boxAction_iff]
    exact fun k => Or.inl (hStep k)
  · intro A hA
    simp only [hrMinClockSpec, List.mem_singleton] at hA
    subst hA
    refine wf_of_infOften_step hrMinNext id ?_
    rw [infOften_iff]
    intro n
    refine ⟨n, le_rfl, ?_⟩
    change angleAction hrMinNext id (hrMinTrace (0 + n)) (hrMinTrace (1 + n))
    rw [Nat.zero_add, Nat.add_comm 1 n]
    exact ⟨hStep n, hrMinNext_ne (hStep n)⟩

/-- **Flagship Theorem 3a — Non-Stuttering Sharpness (`□A` Breaks Stuttering Invariance &
Refinement, Lamport §2.3 & §5):**
1. Omitting `[·]_f` breaks stuttering invariance: `hrTrace` and `hrTraceStutter0` are
   stuttering-equivalent, `StrictBoxAction hrNext hrTrace` holds, yet
   `¬ StrictBoxAction hrNext hrTraceStutter0` (so `¬ StutterInv (StrictBoxAction hrNext)`).
2. Omitting `[·]_f` breaks refinement of `HrMinClock` onto `HrClock`: `hrMinTrace` satisfies
   `hrMinClockSpec` and its projection `mapBehavior projHr hrMinTrace` satisfies `hrClockSpec`
   (with `[hrNext]_id`), YET `¬ StrictBoxAction hrNext (mapBehavior projHr hrMinTrace)`! -/
theorem lamport94_nonstuttering_breaks_refinement :
    (StutterEquiv hrTraceStutter0 hrTrace ∧
     StrictBoxAction hrNext hrTrace ∧
     ¬ StrictBoxAction hrNext hrTraceStutter0 ∧
     ¬ StutterInv (StrictBoxAction hrNext)) ∧
    (hrMinClockSpec.toForm.eval hrMinTrace ∧
     hrClockSpec.toForm.eval (mapBehavior projHr hrMinTrace) ∧
     ¬ StrictBoxAction hrNext (mapBehavior projHr hrMinTrace)) := by
  have hStrictHr : StrictBoxAction hrNext hrTrace := by
    intro k
    change hrNext (hrTrace (0 + k)) (hrTrace (1 + k))
    rw [Nat.zero_add, Nat.add_comm 1 k]
    apply Fin.ext
    change (k + 1) % 12 = (k % 12 + 1) % 12
    omega
  have hNotStrictStut : ¬ StrictBoxAction hrNext hrTraceStutter0 := by
    intro h
    have h0 : hrNext (hrTraceStutter0 0) (hrTraceStutter0 1) := h 0
    have hval := congrArg Fin.val h0
    simp [hrTraceStutter0, hrTrace] at hval
  have hNotInv : ¬ StutterInv (StrictBoxAction hrNext) := by
    intro hInv
    exact hNotStrictStut ((hInv hrTraceStutter0_stutterEquiv).mpr hStrictHr)
  have hRef : hrClockSpec.toForm.eval (mapBehavior projHr hrMinTrace) :=
    (lamport94_refinement_as_implication hrMin_refines_hrClock.1).2.1
      hrMinTrace hrMinTrace_satisfies_spec
  have hNotStrictRef : ¬ StrictBoxAction hrNext (mapBehavior projHr hrMinTrace) := by
    intro h
    have h0 : hrNext (projHr (hrMinTrace 0)) (projHr (hrMinTrace 1)) := h 0
    have hval := congrArg Fin.val h0
    simp [projHr, hrMinTrace] at hval
  exact ⟨⟨hrTraceStutter0_stutterEquiv, hStrictHr, hNotStrictStut, hNotInv⟩,
         ⟨hrMinTrace_satisfies_spec, hRef, hNotStrictRef⟩⟩

/-- 3-state transition action witnessing `SF ⊊ WF`: transitions `1 → 2` (disabled at `0` and `2`). -/
def commitAct : Action (Fin 3) :=
  fun s t => s = 1 ∧ t = 2

/-- Alternating-enablement behavior `0, 1, 0, 1, ...` on `Fin 3`: `commitAct` is enabled
infinitely often (at odd indices) and disabled infinitely often (at even indices), yet never
executes. -/
def altBeh : Behavior (Fin 3) :=
  fun n => if n % 2 = 0 then 0 else 1

/-- `Enabled ⟨commitAct⟩_id s` holds iff `s = 1`. -/
theorem enabled_commitAct_iff (s : Fin 3) :
    Enabled (angleAction commitAct id) s ↔ s = 1 := by
  constructor
  · rintro ⟨t, ⟨hs, _⟩, _⟩
    exact hs
  · intro hs
    subst hs
    exact ⟨2, ⟨rfl, rfl⟩, by decide⟩

/-- **Flagship Theorem 3b — Strict Fairness Hierarchy `SF ⊊ WF` (Lamport §4.2):**
1. For every state space `S`, action `A`, and observation map `f`, `SF_f(A) ⊨ WF_f(A)`.
2. The inclusion is strict: on `(Fin 3, commitAct, id)`, the alternating-enablement behavior
   `altBeh` satisfies `WF_id(commitAct)` yet violates `SF_id(commitAct)`! -/
theorem lamport94_sf_strictly_stronger_than_wf :
    (∀ {S V : Type u} (A : Action S) (f : S → V), TLAEntails (.sf A f) (.wf A f)) ∧
    ((TLAForm.wf commitAct id).eval altBeh ∧ ¬ (TLAForm.sf commitAct id).eval altBeh) := by
  refine ⟨fun A f => tla_sf_entails_wf A f, ?_, ?_⟩
  · -- `WF_id(commitAct)` holds because `commitAct` is disabled at every even index `2k`.
    rw [TLAForm.wf_eval_iff]
    right
    rw [infOften_iff]
    intro n
    refine ⟨2 * n, by omega, ?_⟩
    change ¬ Enabled (angleAction commitAct id) (altBeh (0 + 2 * n))
    rw [Nat.zero_add, enabled_commitAct_iff]
    have hev : (2 * n) % 2 = 0 := by omega
    simp [altBeh, hev]
  · -- `SF_id(commitAct)` fails: `Enabled ⟨commitAct⟩_id` holds at every odd `2k + 1`,
    -- yet `⟨commitAct⟩_id` NEVER executes along `altBeh`.
    intro hSF
    rw [TLAForm.sf_eval_iff_imp] at hSF
    have hInfEn : InfOften (liftPred (Enabled (angleAction commitAct id))) altBeh := by
      rw [infOften_iff]
      intro n
      refine ⟨2 * n + 1, by omega, ?_⟩
      change Enabled (angleAction commitAct id) (altBeh (0 + (2 * n + 1)))
      rw [Nat.zero_add, enabled_commitAct_iff]
      simp [altBeh]
    have hInfAct := hSF hInfEn
    rw [infOften_iff] at hInfAct
    obtain ⟨k, _, hact⟩ := hInfAct 0
    have h2 : altBeh (k + 1) = 2 := by
      have h' : commitAct (altBeh k) (altBeh (k + 1)) := by
        simpa [actionStep, suffix, Nat.add_comm] using hact.1
      exact h'.2
    unfold altBeh at h2
    split_ifs at h2 <;> exact absurd h2 (by decide)

/-! ## Section 6: Concrete Executable `rfl`/`decide` Trace Witnesses -/

/-- Executable checker verifying consecutive transitions along a finite trace. -/
def checkStepsBool {S : Type} (step : S → S → Bool) : List S → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => step a b && checkStepsBool step (b :: rest)

/-- Executable step checker for `hrMinNext`. -/
def hrMinStepBool (s t : HrMinState) : Bool :=
  if s.2.val + 1 < 60 then
    decide (t.1 = s.1 ∧ t.2 = s.2 + 1)
  else
    decide (t.1 = s.1 + 1 ∧ t.2 = 0)

/-- Executable step checker for strict `hrNext` (no stuttering). -/
def hrStrictStepBool (h h' : HrState) : Bool :=
  decide (h' = h + 1)

/-- Executable step checker for stuttering-bracketed `[hrNext]_id`. -/
def hrStutterStepBool (h h' : HrState) : Bool :=
  decide (h' = h + 1 ∨ h' = h)

/-- Finite prefix of `hrMinTrace` of length `N`. -/
def hrMinPrefix (N : ℕ) : List HrMinState :=
  (List.range N).map hrMinTrace

/-- Executable step checker for the interleaved Producer–Consumer transition `prodAct ∨ consAct`. -/
def pcStepBool (s t : PCState) : Bool :=
  decide (t.1 = s.1 + 1 ∧ t.2.1 = s.2.1 ∧ t.2.2 = s.2.2 ++ [s.1]) ||
  (match s.2.2 with
   | x :: rest => decide (x = s.2.1 ∧ t.1 = s.1 ∧ t.2.1 = s.2.1 + 1 ∧ t.2.2 = rest)
   | [] => false) ||
  decide (t = s)

/-- Executable checker for the Producer–Consumer FIFO conservation invariant `pcInv`. -/
def pcInvBool (s : PCState) : Bool :=
  decide (s.1 = s.2.1 + s.2.2.length ∧ s.2.2 = List.range' s.2.1 s.2.2.length)

/-- Concrete 7-state Producer–Consumer FIFO execution trace producing and consuming items `0, 1, 2`. -/
def pcSampleTrace : List PCState :=
  [ (0, 0, []),
    (1, 0, [0]),
    (2, 0, [0, 1]),
    (2, 1, [1]),
    (3, 1, [1, 2]),
    (3, 2, [2]),
    (3, 3, []) ]

/-- Executable enabledness checker for `⟨commitAct⟩_id` on `Fin 3`. -/
def commitEnabledBool (s : Fin 3) : Bool :=
  decide (s = 1)

/-- Executable step checker for `⟨commitAct⟩_id` on `Fin 3`. -/
def commitStepBool (s t : Fin 3) : Bool :=
  decide (s = 1 ∧ t = 2)

/-- Finite prefix of `altBeh` of length `N`. -/
def altBehPrefix (N : ℕ) : List (Fin 3) :=
  (List.range N).map altBeh

/-- **Kernel-Checked `decide`/`rfl` Witnesses (`lamport94_decide_witnesses`):**
1. The 121-state (2-hour) `HrMinClock` prefix passes `hrMinStepBool`;
2. Its `projHr` projection passes `[hrNext]_id` (`hrStutterStepBool`) yet FAILS strict `hrNext`
   (`hrStrictStepBool`);
3. The 7-state Producer–Consumer trace passes `pcStepBool` and preserves `pcInvBool` at every
   state;
4. The 10-step `altBeh` prefix alternates `commitEnabledBool` (`false, true, false, ...`) while
   executing ZERO `commitStepBool` transitions. -/
theorem lamport94_decide_witnesses :
    checkStepsBool hrMinStepBool (hrMinPrefix 121) = true ∧
    checkStepsBool hrStutterStepBool ((hrMinPrefix 121).map projHr) = true ∧
    checkStepsBool hrStrictStepBool ((hrMinPrefix 121).map projHr) = false ∧
    checkStepsBool pcStepBool pcSampleTrace = true ∧
    pcSampleTrace.all pcInvBool = true ∧
    (altBehPrefix 10).map commitEnabledBool =
      [false, true, false, true, false, true, false, true, false, true] ∧
    checkStepsBool (fun s t => !commitStepBool s t) (altBehPrefix 10) = true := by
  decide

end PNP.Lamport94RefinementAndCompositionTheorem
