import PNP.ImplicationalNaturalDeductionCore

/-!
# Intuitionistic Natural Deduction DAG, Full IPC Frege, and Extended Frege (`NMIPCDAG`, `IPCFrege`, `IPCEF`)

Formalizes the full intuitionistic propositional proof systems over `{var, ⊥, →, ∧, ∨}`:
- `NMIPCDAG`: DAG-like full intuitionistic natural deduction with `leaf`, `(→I)`, `(→E)`,
  `(∧I)`, `(∧EL)`, `(∧ER)`, `(∨IL)`, `(∨IR)`, `(∨E)`, and `(⊥E / EFQ)`, with Kripke soundness,
  assumption-subformula closure (`nmIPCDAG_hyps_sub_formulas`), and linear embedding of `NM_→`.
- `IPCFrege` (`IPC-Frege`): Hilbert-style full intuitionistic Frege calculus over the standard
  9 intuitionistic axiom schemas plus Modus Ponens, with Kripke soundness, `IPC_→ ≤_p IPC-Frege`,
  and linear simulation `ipcFrege_to_nmIPCDAG` (`≤ 11 * π.lines` lines).
- `IPCEF` (`IPC-EF`): Acyclic Extended Intuitionistic Frege with extension definitions `q ↔ ψ`,
  constructive backward elimination `ipcEF_to_ipcFrege` (`≤ 5 * π.lines` lines), Kripke soundness,
  and linear-to-`NMIPCDAG` compilation `ipcEF_to_nmIPCDAG` (`≤ 55 * π.lines` lines).

## Prior-Art Attribution
In `FormalizedFormalLogic/Foundation`
(`Foundation/Propositional/{Entailment/Int,Entailment/Minimal,Hilbert/Basic,Heyting/Semantics}.lean`),
intuitionistic Hilbert entailment and Heyting semantics are developed without proof-line or
proof-size bounds, and `cslib-frontier` (`Logics/Propositional/Frege.lean`) treats classical
Frege proofs. Here we treat quantitative proof-line and symbol-size complexity for `IPC-Frege`,
`IPC-EF`, and DAG-like `NM_IPC` following Hrubeš (*APAL* 2007) and Jeřábek (*APAL* 2009,
*BSL* 2025 `arXiv:2303.15090`).
-/

namespace PNP.IntuitionisticFrege

/-! ## Section 1: Variables and Substitution Agreement for `IPCForm` -/

/-- Variable occurrences in an `IPCForm`. -/
def IPCForm.vars : IPCForm → List Nat
  | .var p => [p]
  | .bot => []
  | .imp α β => α.vars ++ β.vars
  | .conj α β => α.vars ++ β.vars
  | .disj α β => α.vars ++ β.vars

/-- If `σ` fixes every variable occurring in `φ`, then `φ.subst σ = φ`. -/
theorem IPCForm.subst_eq_of_vars {σ : Nat → IPCForm} :
    ∀ φ : IPCForm, (∀ p ∈ φ.vars, σ p = .var p) → φ.subst σ = φ
  | .var p, h => h p List.mem_cons_self
  | .bot, _ => rfl
  | .imp α β, h => by
      dsimp only [IPCForm.subst]
      rw [IPCForm.subst_eq_of_vars α (fun p hp => h p (List.mem_append_left _ hp)),
        IPCForm.subst_eq_of_vars β (fun p hp => h p (List.mem_append_right _ hp))]
  | .conj α β, h => by
      dsimp only [IPCForm.subst]
      rw [IPCForm.subst_eq_of_vars α (fun p hp => h p (List.mem_append_left _ hp)),
        IPCForm.subst_eq_of_vars β (fun p hp => h p (List.mem_append_right _ hp))]
  | .disj α β, h => by
      dsimp only [IPCForm.subst]
      rw [IPCForm.subst_eq_of_vars α (fun p hp => h p (List.mem_append_left _ hp)),
        IPCForm.subst_eq_of_vars β (fun p hp => h p (List.mem_append_right _ hp))]

/-! ## Section 2: Full Intuitionistic Natural Deduction DAG (`NMIPCDAG`) -/

/-- Single step in DAG-like full intuitionistic natural deduction (`NMIPCDAG`). -/
inductive NMIPCStep where
  | leaf (α : IPCForm)
  | impI (u : Nat) (α : IPCForm)
  | impE (u₀ u₁ : Nat)
  | conjI (u₀ u₁ : Nat)
  | conjEL (u : Nat)
  | conjER (u : Nat)
  | disjIL (u : Nat) (β : IPCForm)
  | disjIR (α : IPCForm) (u : Nat)
  | disjE (u₀ u₁ : Nat) (α : IPCForm) (u₂ : Nat) (β : IPCForm)
  | efq (u : Nat) (α : IPCForm)
  deriving DecidableEq, Repr

/-- Node record `(γ_v, A_v)` for `NMIPCDAG`. -/
abbrev NMIPCNode := IPCForm × List IPCForm

/-- Formula and undischarged assumption list produced by an `NMIPCStep` relative to `prev`. -/
def NMIPCStep.node (prev : List NMIPCNode) : NMIPCStep → NMIPCNode
  | .leaf α => (α, [α])
  | .impI u α =>
      let nd := prev.getD u (.bot, [])
      (.imp α nd.1, nd.2.filter (fun θ => decide (θ ≠ α)))
  | .impE u₀ u₁ =>
      let nd₀ := prev.getD u₀ (.bot, [])
      let nd₁ := prev.getD u₁ (.bot, [])
      match nd₀.1 with
      | .imp _ β => (β, nd₀.2 ++ nd₁.2)
      | _ => (.bot, [])
  | .conjI u₀ u₁ =>
      let nd₀ := prev.getD u₀ (.bot, [])
      let nd₁ := prev.getD u₁ (.bot, [])
      (.conj nd₀.1 nd₁.1, nd₀.2 ++ nd₁.2)
  | .conjEL u =>
      let nd := prev.getD u (.bot, [])
      match nd.1 with
      | .conj α _ => (α, nd.2)
      | _ => (.bot, [])
  | .conjER u =>
      let nd := prev.getD u (.bot, [])
      match nd.1 with
      | .conj _ β => (β, nd.2)
      | _ => (.bot, [])
  | .disjIL u β =>
      let nd := prev.getD u (.bot, [])
      (.disj nd.1 β, nd.2)
  | .disjIR α u =>
      let nd := prev.getD u (.bot, [])
      (.disj α nd.1, nd.2)
  | .disjE u₀ u₁ α u₂ β =>
      let nd₀ := prev.getD u₀ (.bot, [])
      let nd₁ := prev.getD u₁ (.bot, [])
      let nd₂ := prev.getD u₂ (.bot, [])
      (nd₁.1, nd₀.2 ++ nd₁.2.filter (fun θ => decide (θ ≠ α)) ++
        nd₂.2.filter (fun θ => decide (θ ≠ β)))
  | .efq u α =>
      let nd := prev.getD u (.bot, [])
      (α, nd.2)

/-- Local validity check for an `NMIPCStep` relative to prior nodes `prev`. -/
def NMIPCStep.isValid (prev : List NMIPCNode) : NMIPCStep → Bool
  | .leaf _ => true
  | .impI u _ => decide (u < prev.length)
  | .impE u₀ u₁ =>
      decide (u₀ < prev.length) && decide (u₁ < prev.length) &&
      match (prev.getD u₀ (.bot, [])).1 with
      | .imp α _ => decide ((prev.getD u₁ (.bot, [])).1 = α)
      | _ => false
  | .conjI u₀ u₁ => decide (u₀ < prev.length) && decide (u₁ < prev.length)
  | .conjEL u =>
      decide (u < prev.length) &&
      match (prev.getD u (.bot, [])).1 with
      | .conj _ _ => true
      | _ => false
  | .conjER u =>
      decide (u < prev.length) &&
      match (prev.getD u (.bot, [])).1 with
      | .conj _ _ => true
      | _ => false
  | .disjIL u _ => decide (u < prev.length)
  | .disjIR _ u => decide (u < prev.length)
  | .disjE u₀ u₁ α u₂ β =>
      decide (u₀ < prev.length) && decide (u₁ < prev.length) && decide (u₂ < prev.length) &&
      decide ((prev.getD u₀ (.bot, [])).1 = .disj α β) &&
      decide ((prev.getD u₁ (.bot, [])).1 = (prev.getD u₂ (.bot, [])).1)
  | .efq u _ =>
      decide (u < prev.length) && decide ((prev.getD u (.bot, [])).1 = .bot)

/-- Accumulate node trace for `NMIPCStep`s. -/
def nmIPCRun (prev : List NMIPCNode) : List NMIPCStep → List NMIPCNode
  | [] => prev
  | s :: ss => nmIPCRun (prev ++ [s.node prev]) ss

/-- Sequential validity check for `NMIPCStep` traces. -/
def nmIPCStepsValid (prev : List NMIPCNode) : List NMIPCStep → Bool
  | [] => true
  | s :: ss => s.isValid prev && nmIPCStepsValid (prev ++ [s.node prev]) ss

/-- Length of `nmIPCRun prev ss`. -/
theorem nmIPCRun_length (prev : List NMIPCNode) (ss : List NMIPCStep) :
    (nmIPCRun prev ss).length = prev.length + ss.length := by
  induction ss generalizing prev with
  | nil => exact (Nat.add_zero _).symm
  | cons s ss ih => rw [nmIPCRun, ih, List.length_append, List.length_singleton, List.length_cons]; omega

/-- Prefix preservation for `nmIPCRun`. -/
theorem nmIPCRun_getD_prefix (prev : List NMIPCNode) (ss : List NMIPCStep) {k : Nat}
    (hk : k < prev.length) :
    (nmIPCRun prev ss).getD k (.bot, []) = prev.getD k (.bot, []) := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih =>
      have hk' : k < (prev ++ [s.node prev]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [nmIPCRun, ih (prev ++ [s.node prev]) hk']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

/-- Append law for `nmIPCRun`. -/
theorem nmIPCRun_append (prev : List NMIPCNode) (s₁ s₂ : List NMIPCStep) :
    nmIPCRun prev (s₁ ++ s₂) = nmIPCRun (nmIPCRun prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, nmIPCRun, ih]

/-- Append law for `nmIPCStepsValid`. -/
theorem nmIPCStepsValid_append (prev : List NMIPCNode) (s₁ s₂ : List NMIPCStep) :
    nmIPCStepsValid prev (s₁ ++ s₂) =
      (nmIPCStepsValid prev s₁ && nmIPCStepsValid (nmIPCRun prev s₁) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp only [List.nil_append, nmIPCStepsValid, nmIPCRun, Bool.true_and]
  | cons s ss ih => simp only [List.cons_append, nmIPCStepsValid, nmIPCRun, ih, Bool.and_assoc]

/-- DAG-like full intuitionistic natural deduction (`NM_IPC`) derivation of `goal` from `Γ`. -/
structure NMIPCDAG (Γ : List IPCForm) (goal : IPCForm) where
  steps : List NMIPCStep
  valid : nmIPCStepsValid [] steps = true
  nonempty : steps ≠ []
  last_form : ((nmIPCRun [] steps).getD (steps.length - 1) (.bot, [])).1 = goal
  last_hyps : ∀ α ∈ ((nmIPCRun [] steps).getD (steps.length - 1) (.bot, [])).2, α ∈ Γ

/-- Line count `|V|` of an `NMIPCDAG` derivation. -/
def NMIPCDAG.lines {Γ : List IPCForm} {goal : IPCForm} (π : NMIPCDAG Γ goal) : Nat :=
  π.steps.length

/-- Every formula in `A_v` already occurs as the conclusion `γ_u` of some earlier node `u ≤ v`. -/
theorem nmIPCRun_hyps_sub_formulas :
    ∀ (steps : List NMIPCStep) (prev : List NMIPCNode),
      (∀ nd ∈ prev, ∀ α ∈ nd.2, ∃ nd' ∈ prev, nd'.1 = α) →
      nmIPCStepsValid prev steps = true →
      ∀ nd ∈ nmIPCRun prev steps, ∀ α ∈ nd.2, ∃ nd' ∈ nmIPCRun prev steps, nd'.1 = α
  | [], prev, hprev, _, nd, hnd, α, hα => hprev nd hnd α hα
  | s :: ss, prev, hprev, hv, nd, hnd, α, hα => by
      rw [nmIPCStepsValid, Bool.and_eq_true] at hv
      refine nmIPCRun_hyps_sub_formulas ss (prev ++ [s.node prev]) ?_ hv.2 nd hnd α hα
      intro nd₁ hnd₁ θ hθ
      rcases List.mem_append.mp hnd₁ with h1 | h2
      · obtain ⟨nd', hnd', rfl⟩ := hprev nd₁ h1 θ hθ
        exact ⟨nd', List.mem_append_left _ hnd', rfl⟩
      · obtain rfl := List.mem_singleton.mp h2
        have hmem_prev : ∀ u, u < prev.length → prev.getD u (.bot, []) ∈ prev := by
          intro u hu
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
          exact List.getElem_mem hu
        cases s with
        | leaf β =>
            dsimp only [NMIPCStep.node] at hθ
            obtain rfl := List.mem_singleton.mp hθ
            exact ⟨(θ, [θ]), List.mem_append_right _ List.mem_cons_self, rfl⟩
        | impI u β =>
            have hu : u < prev.length := of_decide_eq_true hv.1
            dsimp only [NMIPCStep.node] at hθ
            obtain ⟨nd', hnd', rfl⟩ := hprev _ (hmem_prev u hu) θ (List.mem_filter.mp hθ).1
            exact ⟨nd', List.mem_append_left _ hnd', rfl⟩
        | impE u₀ u₁ =>
            have hs := hv.1
            simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            dsimp only [NMIPCStep.node] at hθ
            cases heq : (prev.getD u₀ (.bot, [])).1 with
            | var _ => rw [heq] at hs; cases hs.2
            | bot => rw [heq] at hs; cases hs.2
            | conj _ _ => rw [heq] at hs; cases hs.2
            | disj _ _ => rw [heq] at hs; cases hs.2
            | imp a b =>
                rw [heq] at hθ
                rcases List.mem_append.mp hθ with hL | hR
                · obtain ⟨nd', hnd', rfl⟩ := hprev _ (hmem_prev u₀ hs.1.1) θ hL
                  exact ⟨nd', List.mem_append_left _ hnd', rfl⟩
                · obtain ⟨nd', hnd', rfl⟩ := hprev _ (hmem_prev u₁ hs.1.2) θ hR
                  exact ⟨nd', List.mem_append_left _ hnd', rfl⟩
        | conjI u₀ u₁ =>
            have hs := hv.1
            simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            dsimp only [NMIPCStep.node] at hθ
            rcases List.mem_append.mp hθ with hL | hR
            · obtain ⟨nd', hnd', rfl⟩ := hprev _ (hmem_prev u₀ hs.1) θ hL
              exact ⟨nd', List.mem_append_left _ hnd', rfl⟩
            · obtain ⟨nd', hnd', rfl⟩ := hprev _ (hmem_prev u₁ hs.2) θ hR
              exact ⟨nd', List.mem_append_left _ hnd', rfl⟩
        | conjEL u =>
            have hs := hv.1
            simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            dsimp only [NMIPCStep.node] at hθ
            cases heq : (prev.getD u (.bot, [])).1 with
            | var _ => rw [heq] at hs; cases hs.2
            | bot => rw [heq] at hs; cases hs.2
            | imp _ _ => rw [heq] at hs; cases hs.2
            | disj _ _ => rw [heq] at hs; cases hs.2
            | conj a b =>
                rw [heq] at hθ
                obtain ⟨nd', hnd', rfl⟩ := hprev _ (hmem_prev u hs.1) θ hθ
                exact ⟨nd', List.mem_append_left _ hnd', rfl⟩
        | conjER u =>
            have hs := hv.1
            simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            dsimp only [NMIPCStep.node] at hθ
            cases heq : (prev.getD u (.bot, [])).1 with
            | var _ => rw [heq] at hs; cases hs.2
            | bot => rw [heq] at hs; cases hs.2
            | imp _ _ => rw [heq] at hs; cases hs.2
            | disj _ _ => rw [heq] at hs; cases hs.2
            | conj a b =>
                rw [heq] at hθ
                obtain ⟨nd', hnd', rfl⟩ := hprev _ (hmem_prev u hs.1) θ hθ
                exact ⟨nd', List.mem_append_left _ hnd', rfl⟩
        | disjIL u _ =>
            have hu : u < prev.length := of_decide_eq_true hv.1
            dsimp only [NMIPCStep.node] at hθ
            obtain ⟨nd', hnd', rfl⟩ := hprev _ (hmem_prev u hu) θ hθ
            exact ⟨nd', List.mem_append_left _ hnd', rfl⟩
        | disjIR _ u =>
            have hu : u < prev.length := of_decide_eq_true hv.1
            dsimp only [NMIPCStep.node] at hθ
            obtain ⟨nd', hnd', rfl⟩ := hprev _ (hmem_prev u hu) θ hθ
            exact ⟨nd', List.mem_append_left _ hnd', rfl⟩
        | disjE u₀ u₁ α u₂ β =>
            have hs := hv.1
            simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            dsimp only [NMIPCStep.node] at hθ
            rcases List.mem_append.mp hθ with h01 | h2
            · rcases List.mem_append.mp h01 with h0 | h1
              · obtain ⟨nd', hnd', rfl⟩ := hprev _ (hmem_prev u₀ hs.1.1.1.1) θ h0
                exact ⟨nd', List.mem_append_left _ hnd', rfl⟩
              · obtain ⟨nd', hnd', rfl⟩ :=
                  hprev _ (hmem_prev u₁ hs.1.1.1.2) θ (List.mem_filter.mp h1).1
                exact ⟨nd', List.mem_append_left _ hnd', rfl⟩
            · obtain ⟨nd', hnd', rfl⟩ :=
                hprev _ (hmem_prev u₂ hs.1.1.2) θ (List.mem_filter.mp h2).1
              exact ⟨nd', List.mem_append_left _ hnd', rfl⟩
        | efq u _ =>
            have hs := hv.1
            simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            dsimp only [NMIPCStep.node] at hθ
            obtain ⟨nd', hnd', rfl⟩ := hprev _ (hmem_prev u hs.1) θ hθ
            exact ⟨nd', List.mem_append_left _ hnd', rfl⟩

/-- Single-step Kripke soundness for `NMIPCStep`. -/
theorem NMIPCStep.sound {M : KripkeModel} {prev : List NMIPCNode} {s : NMIPCStep}
    (hs : s.isValid prev = true)
    (hprev : ∀ i < prev.length, ∀ w : M.World,
      (∀ α ∈ (prev.getD i (.bot, [])).2, forces M w α) →
      forces M w (prev.getD i (.bot, [])).1) :
    ∀ w : M.World,
      (∀ α ∈ (s.node prev).2, forces M w α) →
      forces M w (s.node prev).1 := by
  intro w hw
  cases s with
  | leaf α => exact hw α List.mem_cons_self
  | impI u α =>
      have hu : u < prev.length := of_decide_eq_true hs
      dsimp only [NMIPCStep.node] at hw ⊢
      intro v hle hα
      apply hprev u hu v
      intro θ hθ
      by_cases heq : θ = α
      · exact heq ▸ hα
      · have hmem : θ ∈ (prev.getD u (.bot, [])).2.filter (fun x => decide (x ≠ α)) :=
          List.mem_filter.mpr ⟨hθ, decide_eq_true heq⟩
        exact forces_mono M hle θ (hw θ hmem)
  | impE u₀ u₁ =>
      simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      rcases hs with ⟨⟨hu₀, hu₁⟩, hm⟩
      dsimp only [NMIPCStep.node] at hw ⊢
      cases heq : (prev.getD u₀ (.bot, [])).1 with
      | var _ => rw [heq] at hm; cases hm
      | bot => rw [heq] at hm; cases hm
      | conj _ _ => rw [heq] at hm; cases hm
      | disj _ _ => rw [heq] at hm; cases hm
      | imp α β =>
          rw [heq] at hm hw
          dsimp only at hw ⊢
          have hα_eq : (prev.getD u₁ (.bot, [])).1 = α := of_decide_eq_true hm
          have hImp : forces M w (.imp α β) := by
            rw [← heq]; exact hprev u₀ hu₀ w (fun θ hθ => hw θ (List.mem_append_left _ hθ))
          have hAnt : forces M w α := by
            rw [← hα_eq]; exact hprev u₁ hu₁ w (fun θ hθ => hw θ (List.mem_append_right _ hθ))
          exact hImp w (M.le_refl w) hAnt
  | conjI u₀ u₁ =>
      simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      dsimp only [NMIPCStep.node] at hw ⊢
      exact ⟨hprev u₀ hs.1 w (fun θ hθ => hw θ (List.mem_append_left _ hθ)),
        hprev u₁ hs.2 w (fun θ hθ => hw θ (List.mem_append_right _ hθ))⟩
  | conjEL u =>
      simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      dsimp only [NMIPCStep.node] at hw ⊢
      cases heq : (prev.getD u (.bot, [])).1 with
      | var _ => rw [heq] at hs; cases hs.2
      | bot => rw [heq] at hs; cases hs.2
      | imp _ _ => rw [heq] at hs; cases hs.2
      | disj _ _ => rw [heq] at hs; cases hs.2
      | conj α β =>
          rw [heq] at hw
          exact (heq ▸ hprev u hs.1 w hw).1
  | conjER u =>
      simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      dsimp only [NMIPCStep.node] at hw ⊢
      cases heq : (prev.getD u (.bot, [])).1 with
      | var _ => rw [heq] at hs; cases hs.2
      | bot => rw [heq] at hs; cases hs.2
      | imp _ _ => rw [heq] at hs; cases hs.2
      | disj _ _ => rw [heq] at hs; cases hs.2
      | conj α β =>
          rw [heq] at hw
          exact (heq ▸ hprev u hs.1 w hw).2
  | disjIL u β =>
      have hu : u < prev.length := of_decide_eq_true hs
      exact Or.inl (hprev u hu w hw)
  | disjIR α u =>
      have hu : u < prev.length := of_decide_eq_true hs
      exact Or.inr (hprev u hu w hw)
  | disjE u₀ u₁ α u₂ β =>
      simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      rcases hs with ⟨⟨⟨⟨hu₀, hu₁⟩, hu₂⟩, hdisj⟩, hsame⟩
      dsimp only [NMIPCStep.node] at hw ⊢
      have h0 : forces M w (.disj α β) := by
        rw [← hdisj]
        exact hprev u₀ hu₀ w (fun θ hθ => hw θ (List.mem_append_left _ (List.mem_append_left _ hθ)))
      rcases h0 with hα | hβ
      · apply hprev u₁ hu₁ w
        intro θ hθ
        by_cases heq : θ = α
        · exact heq ▸ hα
        · have hm : θ ∈ (prev.getD u₁ (.bot, [])).2.filter (fun x => decide (x ≠ α)) :=
            List.mem_filter.mpr ⟨hθ, decide_eq_true heq⟩
          exact hw θ (List.mem_append_left _ (List.mem_append_right _ hm))
      · rw [hsame]
        apply hprev u₂ hu₂ w
        intro θ hθ
        by_cases heq : θ = β
        · exact heq ▸ hβ
        · have hm : θ ∈ (prev.getD u₂ (.bot, [])).2.filter (fun x => decide (x ≠ β)) :=
            List.mem_filter.mpr ⟨hθ, decide_eq_true heq⟩
          exact hw θ (List.mem_append_right _ hm)
  | efq u α =>
      simp only [NMIPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      have hbot : forces M w .bot := by
        rw [← hs.2]; exact hprev u hs.1 w hw
      exact False.elim hbot

private theorem nmIPCSteps_sound_inv (M : KripkeModel) (steps : List NMIPCStep) :
    ∀ prev : List NMIPCNode,
      nmIPCStepsValid prev steps = true →
      (∀ i < prev.length, ∀ w : M.World,
        (∀ α ∈ (prev.getD i (.bot, [])).2, forces M w α) →
        forces M w (prev.getD i (.bot, [])).1) →
      ∀ i < (nmIPCRun prev steps).length, ∀ w : M.World,
        (∀ α ∈ ((nmIPCRun prev steps).getD i (.bot, [])).2, forces M w α) →
        forces M w ((nmIPCRun prev steps).getD i (.bot, [])).1 := by
  induction steps with
  | nil => intro prev _ hprev; exact hprev
  | cons s ss ih =>
      intro prev hv hprev
      rw [nmIPCStepsValid, Bool.and_eq_true] at hv
      apply ih (prev ++ [s.node prev]) hv.2
      intro k hk w hw
      rw [List.length_append, List.length_singleton] at hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] at hw ⊢
        exact hprev k hlt w hw
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hw ⊢
        exact NMIPCStep.sound hv.1 hprev w hw

/-- **Kripke Soundness of `NMIPCDAG` (`NM_IPC`).** -/
theorem nmIPCDAG_sound {Γ : List IPCForm} {goal : IPCForm} (π : NMIPCDAG Γ goal)
    (M : KripkeModel) (w : M.World) (hΓ : ∀ α ∈ Γ, forces M w α) :
    forces M w goal := by
  have hall := nmIPCSteps_sound_inv M π.steps [] π.valid
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt : π.steps.length - 1 < (nmIPCRun [] π.steps).length := by
    rw [nmIPCRun_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos Nat.one_pos
  have hlast := hall (π.steps.length - 1) hlt w (fun α hα => hΓ α (π.last_hyps α hα))
  rwa [π.last_form] at hlast

/-- **Classical Soundness of `NMIPCDAG`.** -/
theorem nmIPCDAG_classical_sound {Γ : List IPCForm} {goal : IPCForm} (π : NMIPCDAG Γ goal)
    (ρ : Nat → Bool) (hΓ : ∀ α ∈ Γ, α.eval ρ = true) : goal.eval ρ = true := by
  let w0 := KripkeModel.singletonWorld ρ
  rw [← forces_singleton_iff_eval ρ _ w0]
  exact nmIPCDAG_sound π (KripkeModel.singleton ρ) w0
    (fun α hα => (forces_singleton_iff_eval ρ α w0).mpr (hΓ α hα))

/-- Lift an `NMStep` into `NMIPCStep`. -/
def NMStep.toIPC : NMStep → NMIPCStep
  | .leaf α => .leaf α.toIPCForm
  | .impI u α => .impI u α.toIPCForm
  | .impE u₀ u₁ => .impE u₀ u₁

private theorem toIPC_injective {α β : ImpForm} (h : α.toIPCForm = β.toIPCForm) : α = β := by
  induction α generalizing β with
  | var p =>
      cases β with
      | var q => simp only [ImpForm.toIPCForm, IPCForm.var.injEq] at h; rw [h]
      | imp _ _ => simp [ImpForm.toIPCForm] at h
  | imp a b iha ihb =>
      cases β with
      | var _ => simp [ImpForm.toIPCForm] at h
      | imp c d =>
          simp only [ImpForm.toIPCForm, IPCForm.imp.injEq] at h
          rw [iha h.1, ihb h.2]

private theorem nmRun_toIPC_inv :
    ∀ (steps : List NMStep) (prev : List NMNode),
      nmStepsValid prev steps = true →
      nmIPCStepsValid (prev.map (fun nd => (nd.1.toIPCForm, nd.2.map ImpForm.toIPCForm)))
        (steps.map NMStep.toIPC) = true ∧
      nmIPCRun (prev.map (fun nd => (nd.1.toIPCForm, nd.2.map ImpForm.toIPCForm)))
        (steps.map NMStep.toIPC) =
        (nmRun prev steps).map (fun nd => (nd.1.toIPCForm, nd.2.map ImpForm.toIPCForm))
  | [], prev, _ => ⟨rfl, rfl⟩
  | s :: ss, prev, hv => by
      rw [nmStepsValid, Bool.and_eq_true] at hv
      let prevI := prev.map (fun nd => (nd.1.toIPCForm, nd.2.map ImpForm.toIPCForm))
      have hval : s.toIPC.isValid prevI = true := by
        cases s with
        | leaf _ => rfl
        | impI u _ =>
            dsimp only [NMIPCStep.isValid, NMStep.toIPC, prevI]
            rw [List.length_map]; exact hv.1
        | impE u₀ u₁ =>
            have hs := hv.1
            simp only [NMStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            dsimp only [NMIPCStep.isValid, NMStep.toIPC, prevI]
            simp only [List.length_map, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨⟨hs.1.1, hs.1.2⟩, ?_⟩
            have h0 : (prevI.getD u₀ (.bot, [])).1 = (prev.getD u₀ (.var 0, [])).1.toIPCForm := by
              simp only [prevI, List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_getElem hs.1.1, Option.map_some, Option.getD_some]
            have h1 : (prevI.getD u₁ (.bot, [])).1 = (prev.getD u₁ (.var 0, [])).1.toIPCForm := by
              simp only [prevI, List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_getElem hs.1.2, Option.map_some, Option.getD_some]
            cases heq : (prev.getD u₀ (.var 0, [])).1 with
            | var _ => rw [heq] at hs; cases hs.2
            | imp a b =>
                rw [heq] at hs h0
                rw [h0, ImpForm.toIPCForm, h1, of_decide_eq_true hs.2]
                exact decide_eq_true rfl
      have hnode : s.toIPC.node prevI =
          ((s.node prev).1.toIPCForm, (s.node prev).2.map ImpForm.toIPCForm) := by
        cases s with
        | leaf _ => rfl
        | impI u α =>
            have hu : u < prev.length := of_decide_eq_true hv.1
            have huI : (prevI.getD u (.bot, [])) =
                ((prev.getD u (.var 0, [])).1.toIPCForm,
                 (prev.getD u (.var 0, [])).2.map ImpForm.toIPCForm) := by
              simp only [prevI, List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_getElem hu, Option.map_some, Option.getD_some]
            dsimp only [NMIPCStep.node, NMStep.toIPC, NMStep.node]
            rw [huI]
            refine Prod.ext rfl ?_
            dsimp only
            induction (prev.getD u (.var 0, [])).2 with
            | nil => rfl
            | cons x xs ih =>
                by_cases hxa : x = α
                · have hxI : x.toIPCForm = α.toIPCForm := congrArg ImpForm.toIPCForm hxa
                  rw [List.filter_cons, List.map_cons, List.filter_cons]
                  simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
                    ↓reduceIte, hxa]
                  exact ih
                · have hxI : x.toIPCForm ≠ α.toIPCForm := fun h => hxa (toIPC_injective h)
                  rw [List.filter_cons, List.map_cons, List.filter_cons]
                  simp only [ne_eq, hxI, not_false_eq_true, decide_true, ↓reduceIte, hxa,
                    List.map_cons, List.cons.injEq, true_and]
                  exact ih
        | impE u₀ u₁ =>
            have hs := hv.1
            simp only [NMStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            have hu₀ : (prevI.getD u₀ (.bot, [])) =
                ((prev.getD u₀ (.var 0, [])).1.toIPCForm,
                 (prev.getD u₀ (.var 0, [])).2.map ImpForm.toIPCForm) := by
              simp only [prevI, List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_getElem hs.1.1, Option.map_some, Option.getD_some]
            have hu₁ : (prevI.getD u₁ (.bot, [])) =
                ((prev.getD u₁ (.var 0, [])).1.toIPCForm,
                 (prev.getD u₁ (.var 0, [])).2.map ImpForm.toIPCForm) := by
              simp only [prevI, List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_getElem hs.1.2, Option.map_some, Option.getD_some]
            dsimp only [NMIPCStep.node, NMStep.toIPC, NMStep.node]
            rw [hu₀, hu₁]
            cases heq : (prev.getD u₀ (.var 0, [])).1 with
            | var _ => rw [heq] at hs; cases hs.2
            | imp a b => simp [ImpForm.toIPCForm, List.map_append]
      have ih := nmRun_toIPC_inv ss (prev ++ [s.node prev]) hv.2
      rw [List.map_append, List.map_singleton, ← hnode] at ih
      rw [List.map_cons, nmIPCStepsValid, hval, Bool.true_and, nmIPCRun]
      exact ⟨ih.1, by simpa [nmRun, List.map_append] using ih.2⟩

/-- Embed any `NMImpDAG Γ goal` into `NMIPCDAG` preserving exact line count. -/
def nmImpDAG_to_nmIPCDAG {Γ : List ImpForm} {goal : ImpForm} (π : NMImpDAG Γ goal) :
    NMIPCDAG (Γ.map ImpForm.toIPCForm) goal.toIPCForm :=
  let h := nmRun_toIPC_inv π.steps [] π.valid
  { steps := π.steps.map NMStep.toIPC
    valid := h.1
    nonempty := by intro he; apply π.nonempty; exact List.map_eq_nil_iff.mp he
    last_form := by
      have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
      have hlt : π.steps.length - 1 < (nmRun [] π.steps).length := by
        rw [nmRun_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos Nat.one_pos
      have hr : nmIPCRun [] (π.steps.map NMStep.toIPC) =
          (nmRun [] π.steps).map (fun nd => (nd.1.toIPCForm, nd.2.map ImpForm.toIPCForm)) := h.2
      rw [List.length_map, hr, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
      have hf := π.last_form
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hf
      rw [hf]
    last_hyps := by
      intro α hα
      have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
      have hlt : π.steps.length - 1 < (nmRun [] π.steps).length := by
        rw [nmRun_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos Nat.one_pos
      have hr : nmIPCRun [] (π.steps.map NMStep.toIPC) =
          (nmRun [] π.steps).map (fun nd => (nd.1.toIPCForm, nd.2.map ImpForm.toIPCForm)) := h.2
      rw [List.length_map, hr, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some] at hα
      obtain ⟨θ, hθ, rfl⟩ := List.mem_map.mp hα
      apply List.mem_map_of_mem
      apply π.last_hyps
      simpa [List.getD_eq_getElem?_getD, hlt] using hθ }

/-- Exact line-count preservation under `nmImpDAG_to_nmIPCDAG`. -/
theorem nmImpDAG_to_nmIPCDAG_lines {Γ : List ImpForm} {goal : ImpForm} (π : NMImpDAG Γ goal) :
    (nmImpDAG_to_nmIPCDAG π).lines = π.lines := by
  simp [nmImpDAG_to_nmIPCDAG, NMIPCDAG.lines, NMImpDAG.lines]

/-! ## Section 3: Full Intuitionistic Frege (`IPCFrege` = `IPC-Frege`) -/

/-- The 9 standard intuitionistic Hilbert axiom schemas for `{var, ⊥, →, ∧, ∨}`. -/
inductive IPCAxiom where
  | k (α β : IPCForm)
  | s (α β γ : IPCForm)
  | conjI (α β : IPCForm)
  | conjEL (α β : IPCForm)
  | conjER (α β : IPCForm)
  | disjIL (α β : IPCForm)
  | disjIR (α β : IPCForm)
  | disjE (α β γ : IPCForm)
  | efq (α : IPCForm)
  deriving DecidableEq, Repr

/-- Formula denoted by an `IPCAxiom`. -/
def IPCAxiom.formula : IPCAxiom → IPCForm
  | .k α β => .imp α (.imp β α)
  | .s α β γ => .imp (.imp α (.imp β γ)) (.imp (.imp α β) (.imp α γ))
  | .conjI α β => .imp α (.imp β (.conj α β))
  | .conjEL α β => .imp (.conj α β) α
  | .conjER α β => .imp (.conj α β) β
  | .disjIL α β => .imp α (.disj α β)
  | .disjIR α β => .imp β (.disj α β)
  | .disjE α β γ => .imp (.imp α γ) (.imp (.imp β γ) (.imp (.disj α β) γ))
  | .efq α => .imp .bot α

/-- Every `IPCAxiom` is Kripke-valid. -/
theorem IPCAxiom.kripke_valid (a : IPCAxiom) : kripkeValid a.formula := by
  intro M w
  cases a with
  | k α β => intro _ _ hα u hvu _; exact forces_mono M hvu α hα
  | s α β γ =>
      intro _ _ h1 u hvu h2 z huz hα
      exact h1 z (M.le_trans hvu huz) hα z (M.le_refl z) (h2 z huz hα)
  | conjI α β =>
      intro v _ hα u hvu hβ; exact ⟨forces_mono M hvu α hα, hβ⟩
  | conjEL α β => intro _ _ h; exact h.1
  | conjER α β => intro _ _ h; exact h.2
  | disjIL α β => intro _ _ h; exact Or.inl h
  | disjIR α β => intro _ _ h; exact Or.inr h
  | disjE α β γ =>
      intro v _ h1 u hvu h2 z huz hdisj
      rcases hdisj with hα | hβ
      · exact h1 z (M.le_trans hvu huz) hα
      · exact h2 z huz hβ
  | efq α => intro _ _ hbot; exact False.elim hbot

/-- Single line of an `IPCFrege` derivation. -/
inductive IPCFregeStep where
  | hyp (α : IPCForm)
  | ax (a : IPCAxiom)
  | mp (u₀ u₁ : Nat)
  deriving DecidableEq, Repr

/-- Formula derived at an `IPCFregeStep`. -/
def IPCFregeStep.formula (prev : List IPCForm) : IPCFregeStep → IPCForm
  | .hyp α => α
  | .ax a => a.formula
  | .mp u₀ _ =>
      match prev.getD u₀ .bot with
      | .imp _ β => β
      | _ => .bot

/-- Local validity of an `IPCFregeStep` relative to context `Γ` and prior lines `prev`. -/
def IPCFregeStep.isValid (Γ : List IPCForm) (prev : List IPCForm) : IPCFregeStep → Bool
  | .hyp α => decide (α ∈ Γ)
  | .ax _ => true
  | .mp u₀ u₁ =>
      decide (u₀ < prev.length) && decide (u₁ < prev.length) &&
      match prev.getD u₀ .bot with
      | .imp α _ => decide (prev.getD u₁ .bot = α)
      | _ => false

/-- Accumulate derived formulas in an `IPCFrege` proof. -/
def ipcFregeRun (prev : List IPCForm) : List IPCFregeStep → List IPCForm
  | [] => prev
  | s :: ss => ipcFregeRun (prev ++ [s.formula prev]) ss

/-- Sequential validity check for `IPCFregeStep` traces. -/
def ipcFregeStepsValid (Γ : List IPCForm) (prev : List IPCForm) : List IPCFregeStep → Bool
  | [] => true
  | s :: ss => s.isValid Γ prev && ipcFregeStepsValid Γ (prev ++ [s.formula prev]) ss

/-- Length of `ipcFregeRun prev ss`. -/
theorem ipcFregeRun_length (prev : List IPCForm) (ss : List IPCFregeStep) :
    (ipcFregeRun prev ss).length = prev.length + ss.length := by
  induction ss generalizing prev with
  | nil => exact (Nat.add_zero _).symm
  | cons s ss ih => rw [ipcFregeRun, ih, List.length_append, List.length_singleton, List.length_cons]; omega

/-- Append law for `ipcFregeRun`. -/
theorem ipcFregeRun_append (prev : List IPCForm) (s₁ s₂ : List IPCFregeStep) :
    ipcFregeRun prev (s₁ ++ s₂) = ipcFregeRun (ipcFregeRun prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, ipcFregeRun, ih]

/-- Append law for `ipcFregeStepsValid`. -/
theorem ipcFregeStepsValid_append (Γ prev : List IPCForm) (s₁ s₂ : List IPCFregeStep) :
    ipcFregeStepsValid Γ prev (s₁ ++ s₂) =
      (ipcFregeStepsValid Γ prev s₁ && ipcFregeStepsValid Γ (ipcFregeRun prev s₁) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp only [List.nil_append, ipcFregeStepsValid, ipcFregeRun, Bool.true_and]
  | cons s ss ih => simp only [List.cons_append, ipcFregeStepsValid, ipcFregeRun, ih, Bool.and_assoc]

/-- Hilbert-style full intuitionistic Frege derivation (`IPC-Frege`) of `goal` from `Γ`. -/
structure IPCFrege (Γ : List IPCForm) (goal : IPCForm) where
  steps : List IPCFregeStep
  valid : ipcFregeStepsValid Γ [] steps = true
  nonempty : steps ≠ []
  last_form : (ipcFregeRun [] steps).getD (steps.length - 1) .bot = goal

/-- Line count of an `IPCFrege` derivation. -/
def IPCFrege.lines {Γ : List IPCForm} {goal : IPCForm} (π : IPCFrege Γ goal) : Nat :=
  π.steps.length

/-- Total symbol size of an `IPCFrege` derivation. -/
def IPCFrege.symbolSize {Γ : List IPCForm} {goal : IPCForm} (π : IPCFrege Γ goal) : Nat :=
  ((ipcFregeRun [] π.steps).map IPCForm.size).sum

/-- Every `IPCFrege` derivation satisfies `π.lines ≤ π.symbolSize`. -/
theorem IPCFrege.lines_le_symbolSize {Γ : List IPCForm} {goal : IPCForm}
    (π : IPCFrege Γ goal) : π.lines ≤ π.symbolSize := by
  have hlen : (ipcFregeRun [] π.steps).length = π.steps.length := by
    rw [ipcFregeRun_length, List.length_nil, Nat.zero_add]
  have hsum : ∀ xs : List IPCForm, xs.length ≤ (xs.map IPCForm.size).sum := by
    intro xs
    induction xs with
    | nil => exact Nat.le_refl 0
    | cons x xs ih =>
        have hpos := x.size_pos
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        omega
  simpa [IPCFrege.lines, IPCFrege.symbolSize, hlen] using hsum (ipcFregeRun [] π.steps)

private theorem ipcFregeSteps_sound_inv (M : KripkeModel) (w : M.World) (Γ : List IPCForm)
    (hΓ : ∀ α ∈ Γ, forces M w α) (steps : List IPCFregeStep) :
    ∀ prev : List IPCForm,
      ipcFregeStepsValid Γ prev steps = true →
      (∀ i < prev.length, forces M w (prev.getD i .bot)) →
      ∀ i < (ipcFregeRun prev steps).length, forces M w ((ipcFregeRun prev steps).getD i .bot) := by
  induction steps with
  | nil => intro prev _ hprev; exact hprev
  | cons s ss ih =>
      intro prev hv hprev
      rw [ipcFregeStepsValid, Bool.and_eq_true] at hv
      apply ih (prev ++ [s.formula prev]) hv.2
      intro k hk
      rw [List.length_append, List.length_singleton] at hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        exact hprev k hlt
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        cases s with
        | hyp α => exact hΓ α (of_decide_eq_true hv.1)
        | ax a => exact a.kripke_valid M w
        | mp u₀ u₁ =>
            have hs := hv.1
            simp only [IPCFregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            rcases hs with ⟨⟨hu₀, hu₁⟩, hm⟩
            dsimp only [IPCFregeStep.formula]
            cases heq : prev.getD u₀ .bot with
            | var _ => rw [heq] at hm; cases hm
            | bot => rw [heq] at hm; cases hm
            | conj _ _ => rw [heq] at hm; cases hm
            | disj _ _ => rw [heq] at hm; cases hm
            | imp α β =>
                rw [heq] at hm
                have hα_eq : prev.getD u₁ .bot = α := of_decide_eq_true hm
                have h0 := hprev u₀ hu₀; rw [heq] at h0
                have h1 := hprev u₁ hu₁; rw [hα_eq] at h1
                exact h0 w (M.le_refl w) h1

/-- **Kripke Soundness of `IPCFrege` (`IPC-Frege`).** -/
theorem ipcFrege_sound {Γ : List IPCForm} {goal : IPCForm} (π : IPCFrege Γ goal)
    (M : KripkeModel) (w : M.World) (hΓ : ∀ α ∈ Γ, forces M w α) :
    forces M w goal := by
  have hall := ipcFregeSteps_sound_inv M w Γ hΓ π.steps [] π.valid
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt : π.steps.length - 1 < (ipcFregeRun [] π.steps).length := by
    rw [ipcFregeRun_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos Nat.one_pos
  have hlast := hall (π.steps.length - 1) hlt
  rwa [π.last_form] at hlast

/-- **Classical Soundness of `IPCFrege`.** -/
theorem ipcFrege_classical_sound {Γ : List IPCForm} {goal : IPCForm} (π : IPCFrege Γ goal)
    (ρ : Nat → Bool) (hΓ : ∀ α ∈ Γ, α.eval ρ = true) : goal.eval ρ = true := by
  let w0 := KripkeModel.singletonWorld ρ
  rw [← forces_singleton_iff_eval ρ _ w0]
  exact ipcFrege_sound π (KripkeModel.singleton ρ) w0
    (fun α hα => (forces_singleton_iff_eval ρ α w0).mpr (hΓ α hα))

/-- Apply propositional substitution `σ : Nat → IPCForm` to an `IPCAxiom`. -/
def IPCAxiom.subst (σ : Nat → IPCForm) : IPCAxiom → IPCAxiom
  | .k α β => .k (α.subst σ) (β.subst σ)
  | .s α β γ => .s (α.subst σ) (β.subst σ) (γ.subst σ)
  | .conjI α β => .conjI (α.subst σ) (β.subst σ)
  | .conjEL α β => .conjEL (α.subst σ) (β.subst σ)
  | .conjER α β => .conjER (α.subst σ) (β.subst σ)
  | .disjIL α β => .disjIL (α.subst σ) (β.subst σ)
  | .disjIR α β => .disjIR (α.subst σ) (β.subst σ)
  | .disjE α β γ => .disjE (α.subst σ) (β.subst σ) (γ.subst σ)
  | .efq α => .efq (α.subst σ)

/-- Substitution commutes with `IPCAxiom.formula`. -/
theorem IPCAxiom.formula_subst (σ : Nat → IPCForm) (a : IPCAxiom) :
    (a.subst σ).formula = a.formula.subst σ := by
  cases a <;> rfl

/-- Apply propositional substitution `σ : Nat → IPCForm` to an `IPCFregeStep`. -/
def IPCFregeStep.subst (σ : Nat → IPCForm) : IPCFregeStep → IPCFregeStep
  | .hyp α => .hyp (α.subst σ)
  | .ax a => .ax (a.subst σ)
  | .mp u₀ u₁ => .mp u₀ u₁

private theorem ipcFregeRun_subst_inv (σ : Nat → IPCForm) (Γ : List IPCForm) :
    ∀ (steps : List IPCFregeStep) (prev prevS : List IPCForm),
      prevS.length = prev.length →
      (∀ i < prev.length, prevS.getD i .bot = (prev.getD i .bot).subst σ) →
      ipcFregeStepsValid Γ prev steps = true →
      ipcFregeStepsValid (Γ.map (IPCForm.subst σ)) prevS (steps.map (IPCFregeStep.subst σ)) = true ∧
      (ipcFregeRun prevS (steps.map (IPCFregeStep.subst σ))).length = (ipcFregeRun prev steps).length ∧
      (∀ i < (ipcFregeRun prev steps).length,
        (ipcFregeRun prevS (steps.map (IPCFregeStep.subst σ))).getD i .bot =
          ((ipcFregeRun prev steps).getD i .bot).subst σ)
  | [], prev, prevS, hlen, hinv, _ => ⟨rfl, hlen, hinv⟩
  | s :: ss, prev, prevS, hlen, hinv, hv => by
      rw [ipcFregeStepsValid, Bool.and_eq_true] at hv
      have hval : (s.subst σ).isValid (Γ.map (IPCForm.subst σ)) prevS = true := by
        cases s with
        | hyp α => exact decide_eq_true (List.mem_map_of_mem (of_decide_eq_true hv.1))
        | ax _ => rfl
        | mp u₀ u₁ =>
            have hs := hv.1
            simp only [IPCFregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            rcases hs with ⟨⟨hu₀, hu₁⟩, hm⟩
            dsimp only [IPCFregeStep.isValid, IPCFregeStep.subst]
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨⟨hlen ▸ hu₀, hlen ▸ hu₁⟩, ?_⟩
            have h0 := hinv u₀ hu₀
            have h1 := hinv u₁ hu₁
            cases heq : prev.getD u₀ .bot with
            | var _ => rw [heq] at hm; cases hm
            | bot => rw [heq] at hm; cases hm
            | conj _ _ => rw [heq] at hm; cases hm
            | disj _ _ => rw [heq] at hm; cases hm
            | imp a b =>
                rw [heq] at hm h0
                rw [h0, IPCForm.subst, h1, of_decide_eq_true hm]
                exact decide_eq_true rfl
      have hform : (s.subst σ).formula prevS = (s.formula prev).subst σ := by
        cases s with
        | hyp _ => rfl
        | ax a => exact a.formula_subst σ
        | mp u₀ u₁ =>
            have hs := hv.1
            simp only [IPCFregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            have h0 := hinv u₀ hs.1.1
            cases heq : prev.getD u₀ .bot with
            | var _ => rw [heq] at hs; cases hs.2
            | bot => rw [heq] at hs; cases hs.2
            | conj _ _ => rw [heq] at hs; cases hs.2
            | disj _ _ => rw [heq] at hs; cases hs.2
            | imp a b =>
                rw [heq] at h0
                dsimp only [IPCFregeStep.subst, IPCFregeStep.formula]
                rw [heq, h0]; rfl
      have hlen1 : (prevS ++ [(s.subst σ).formula prevS]).length =
          (prev ++ [s.formula prev]).length := by simp [hlen]
      have hinv1 : ∀ i < (prev ++ [s.formula prev]).length,
          (prevS ++ [(s.subst σ).formula prevS]).getD i .bot =
            ((prev ++ [s.formula prev]).getD i .bot).subst σ := by
        intro i hi
        rw [List.length_append, List.length_singleton] at hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · have hltS : i < prevS.length := hlen ▸ hlt
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
            List.getElem?_append_left hltS]
          exact hinv i hlt
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
            List.getElem?_append_right (Nat.le_of_eq hlen), hlen, Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some, hform]
      obtain ⟨hv_rest, hlen_rest, hinv_rest⟩ :=
        ipcFregeRun_subst_inv σ Γ ss (prev ++ [s.formula prev]) (prevS ++ [(s.subst σ).formula prevS])
          hlen1 hinv1 hv.2
      exact ⟨by simp [ipcFregeStepsValid, hval, hv_rest], hlen_rest, hinv_rest⟩

/-- Propositional substitution in `IPCFrege`, preserving exact line count. -/
def IPCFrege.subst (σ : Nat → IPCForm) {Γ : List IPCForm} {goal : IPCForm}
    (π : IPCFrege Γ goal) : IPCFrege (Γ.map (IPCForm.subst σ)) (goal.subst σ) :=
  let h := ipcFregeRun_subst_inv σ Γ π.steps [] [] rfl
    (fun _ h => False.elim (Nat.not_lt_zero _ h)) π.valid
  { steps := π.steps.map (IPCFregeStep.subst σ)
    valid := h.1
    nonempty := by intro he; apply π.nonempty; exact List.map_eq_nil_iff.mp he
    last_form := by
      have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
      have hlt : π.steps.length - 1 < (ipcFregeRun [] π.steps).length := by
        rw [ipcFregeRun_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos Nat.one_pos
      have hlast := h.2.2 (π.steps.length - 1) hlt
      rw [List.length_map, hlast, π.last_form] }

/-- Weakening `Γ` in `IPCFrege` preserves exact `steps` and `lines`. -/
def IPCFrege.weaken {Γ Γ' : List IPCForm} (hsub : ∀ α ∈ Γ, α ∈ Γ') {goal : IPCForm}
    (π : IPCFrege Γ goal) : IPCFrege Γ' goal where
  steps := π.steps
  valid := by
    have hinv : ∀ ss prev, ipcFregeStepsValid Γ prev ss = true →
        ipcFregeStepsValid Γ' prev ss = true := by
      intro ss
      induction ss with
      | nil => intro _ h; exact h
      | cons s ss ih =>
          intro prev hv
          rw [ipcFregeStepsValid, Bool.and_eq_true] at hv ⊢
          refine ⟨?_, ih _ hv.2⟩
          cases s with
          | hyp α => exact decide_eq_true (hsub α (of_decide_eq_true hv.1))
          | ax _ => exact hv.1
          | mp _ _ => exact hv.1
    exact hinv π.steps [] π.valid
  nonempty := π.nonempty
  last_form := π.last_form

/-- Embed `IPCImpStep` into `IPCFregeStep`. -/
def IPCImpStep.toIPCFrege : IPCImpStep → IPCFregeStep
  | .hyp α => .hyp α.toIPCForm
  | .ax (.k α β) => .ax (.k α.toIPCForm β.toIPCForm)
  | .ax (.s α β γ) => .ax (.s α.toIPCForm β.toIPCForm γ.toIPCForm)
  | .mp u₀ u₁ => .mp u₀ u₁

private theorem toIPC_injective_imp {α β : ImpForm} (h : α.toIPCForm = β.toIPCForm) : α = β :=
  toIPC_injective h

private theorem ipcImpRun_toIPCFrege_inv (Γ : List ImpForm) :
    ∀ (steps : List IPCImpStep) (prev : List ImpForm),
      ipcImpStepsValid Γ prev steps = true →
      ipcFregeStepsValid (Γ.map ImpForm.toIPCForm) (prev.map ImpForm.toIPCForm)
        (steps.map IPCImpStep.toIPCFrege) = true ∧
      ipcFregeRun (prev.map ImpForm.toIPCForm) (steps.map IPCImpStep.toIPCFrege) =
        (ipcImpRun prev steps).map ImpForm.toIPCForm
  | [], _, _ => ⟨rfl, rfl⟩
  | s :: ss, prev, hv => by
      rw [ipcImpStepsValid, Bool.and_eq_true] at hv
      let prevI := prev.map ImpForm.toIPCForm
      have hval : s.toIPCFrege.isValid (Γ.map ImpForm.toIPCForm) prevI = true := by
        cases s with
        | hyp α => exact decide_eq_true (List.mem_map_of_mem (of_decide_eq_true hv.1))
        | ax a => cases a <;> rfl
        | mp u₀ u₁ =>
            have hs := hv.1
            simp only [IPCImpStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            dsimp only [IPCFregeStep.isValid, IPCImpStep.toIPCFrege, prevI]
            simp only [List.length_map, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨⟨hs.1.1, hs.1.2⟩, ?_⟩
            have h0 : prevI.getD u₀ .bot = (prev.getD u₀ (.var 0)).toIPCForm := by
              simp only [prevI, List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_getElem hs.1.1, Option.map_some, Option.getD_some]
            have h1 : prevI.getD u₁ .bot = (prev.getD u₁ (.var 0)).toIPCForm := by
              simp only [prevI, List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_getElem hs.1.2, Option.map_some, Option.getD_some]
            cases heq : prev.getD u₀ (.var 0) with
            | var _ => rw [heq] at hs; cases hs.2
            | imp a b =>
                rw [heq] at hs h0
                rw [h0, ImpForm.toIPCForm, h1, of_decide_eq_true hs.2]
                exact decide_eq_true rfl
      have hform : s.toIPCFrege.formula prevI = (s.formula prev).toIPCForm := by
        cases s with
        | hyp _ => rfl
        | ax a => cases a <;> rfl
        | mp u₀ u₁ =>
            have hs := hv.1
            simp only [IPCImpStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            have h0 : prevI.getD u₀ .bot = (prev.getD u₀ (.var 0)).toIPCForm := by
              simp only [prevI, List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_getElem hs.1.1, Option.map_some, Option.getD_some]
            dsimp only [IPCFregeStep.formula, IPCImpStep.toIPCFrege, IPCImpStep.formula]
            rw [h0]
            cases heq : prev.getD u₀ (.var 0) with
            | var _ => rw [heq] at hs; cases hs.2
            | imp a b => rfl
      have ih := ipcImpRun_toIPCFrege_inv Γ ss (prev ++ [s.formula prev]) hv.2
      rw [List.map_append, List.map_singleton, ← hform] at ih
      rw [List.map_cons, ipcFregeStepsValid, hval, Bool.true_and, ipcFregeRun]
      exact ⟨ih.1, by simpa [ipcImpRun, List.map_append] using ih.2⟩

/-- **Polynomial Simulation (`IPC_→ ≤_p IPC-Frege`):**
every `IPCImpFrege Γ goal` derivation embeds into `IPCFrege` with identical line count. -/
def ipcImpFrege_to_ipcFrege {Γ : List ImpForm} {goal : ImpForm} (π : IPCImpFrege Γ goal) :
    IPCFrege (Γ.map ImpForm.toIPCForm) goal.toIPCForm :=
  let h := ipcImpRun_toIPCFrege_inv Γ π.steps [] π.valid
  { steps := π.steps.map IPCImpStep.toIPCFrege
    valid := h.1
    nonempty := by intro he; apply π.nonempty; exact List.map_eq_nil_iff.mp he
    last_form := by
      have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
      have hlt : π.steps.length - 1 < (ipcImpRun [] π.steps).length := by
        rw [ipcImpRun_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos Nat.one_pos
      have hr : ipcFregeRun [] (π.steps.map IPCImpStep.toIPCFrege) =
          (ipcImpRun [] π.steps).map ImpForm.toIPCForm := h.2
      rw [List.length_map, hr, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
      have hf := π.last_form
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hf
      rw [hf] }

/-- Exact line-count preservation under `ipcImpFrege_to_ipcFrege`. -/
theorem ipcImpFrege_to_ipcFrege_lines {Γ : List ImpForm} {goal : ImpForm} (π : IPCImpFrege Γ goal) :
    (ipcImpFrege_to_ipcFrege π).lines = π.lines := by
  simp [ipcImpFrege_to_ipcFrege, IPCFrege.lines, IPCImpFrege.lines]

/-! ## Section 4: Compiling `IPCFrege` to `NMIPCDAG` (`≤ 11 * π.lines` lines) -/

private def ipcAxiomToNMSteps (m : Nat) : IPCAxiom → List NMIPCStep
  | .k α β => [.leaf α, .impI m β, .impI (m + 1) α]
  | .s α β γ =>
      let f₁ := IPCForm.imp α (.imp β γ)
      let f₂ := IPCForm.imp α β
      [.leaf f₁, .leaf f₂, .leaf α,
       .impE m (m + 2), .impE (m + 1) (m + 2), .impE (m + 3) (m + 4),
       .impI (m + 5) α, .impI (m + 6) f₂, .impI (m + 7) f₁]
  | .conjI α β => [.leaf α, .leaf β, .conjI m (m + 1), .impI (m + 2) β, .impI (m + 3) α]
  | .conjEL α β => [.leaf (.conj α β), .conjEL m, .impI (m + 1) (.conj α β)]
  | .conjER α β => [.leaf (.conj α β), .conjER m, .impI (m + 1) (.conj α β)]
  | .disjIL α β => [.leaf α, .disjIL m β, .impI (m + 1) α]
  | .disjIR α β => [.leaf β, .disjIR α m, .impI (m + 1) β]
  | .disjE α β γ =>
      let f₁ := IPCForm.imp α γ
      let f₂ := IPCForm.imp β γ
      let f₃ := IPCForm.disj α β
      [.leaf f₁, .leaf f₂, .leaf f₃, .leaf α, .leaf β,
       .impE m (m + 3), .impE (m + 1) (m + 4),
       .disjE (m + 2) (m + 5) α (m + 6) β,
       .impI (m + 7) f₃, .impI (m + 8) f₂, .impI (m + 9) f₁]
  | .efq α => [.leaf .bot, .efq m α, .impI (m + 1) .bot]

private def ipcFregeStepToNM (m : Nat) (idxMap : List Nat) : IPCFregeStep → List NMIPCStep
  | .hyp α => [.leaf α]
  | .ax a => ipcAxiomToNMSteps m a
  | .mp u₀ u₁ => [.impE (idxMap.getD u₀ 0) (idxMap.getD u₁ 0)]

private def compileIPCFregeToNMRaw (acc : List NMIPCStep) (idxMap : List Nat) :
    List IPCFregeStep → List NMIPCStep × List Nat
  | [] => (acc, idxMap)
  | s :: ss =>
      let acc' := acc ++ ipcFregeStepToNM acc.length idxMap s
      compileIPCFregeToNMRaw acc' (idxMap ++ [acc'.length - 1]) ss

private theorem nmIPCStepsValid_cons_eq (prev : List NMIPCNode) (s : NMIPCStep)
    (ss : List NMIPCStep) :
    nmIPCStepsValid prev (s :: ss) = (s.isValid prev && nmIPCStepsValid (prev ++ [s.node prev]) ss) :=
  rfl

private theorem ipcAxiomToNMSteps_len (m : Nat) (a : IPCAxiom) :
    0 < (ipcAxiomToNMSteps m a).length ∧ (ipcAxiomToNMSteps m a).length ≤ 11 := by
  cases a <;> simp [ipcAxiomToNMSteps]

private theorem ipcAxiomToNMSteps_spec (acc : List NMIPCStep) (hacc : nmIPCStepsValid [] acc = true)
    (a : IPCAxiom) :
    let m := acc.length
    let acc' := acc ++ ipcAxiomToNMSteps m a
    nmIPCStepsValid [] acc' = true ∧
    ((nmIPCRun [] acc').getD (acc'.length - 1) (.bot, [])).1 = a.formula ∧
    ∀ θ ∈ ((nmIPCRun [] acc').getD (acc'.length - 1) (.bot, [])).2, False := by
  intro m acc'
  let p0 := nmIPCRun [] acc
  have hp0 : p0.length = m := by simp [p0, m, nmIPCRun_length]
  cases a with
  | k α β =>
      let p1 := p0 ++ [NMIPCStep.node p0 (.leaf α)]
      let p2 := p1 ++ [NMIPCStep.node p1 (.impI m β)]
      let p3 := p2 ++ [NMIPCStep.node p2 (.impI (m + 1) α)]
      have hp1 : p1.length = m + 1 := by simp [p1, hp0]
      have hp2 : p2.length = m + 2 := by simp [p2, hp1]
      have hn1 : p1.getD m (.bot, []) = (α, [α]) := by
        simp only [p1, List.getD_eq_getElem?_getD, ← hp0, List.getElem?_concat_length,
          Option.getD_some, NMIPCStep.node]
      have hn2 : p2.getD (m + 1) (.bot, []) = (.imp β α, [α].filter (fun θ => decide (θ ≠ β))) := by
        dsimp only [p2]
        rw [List.getD_eq_getElem?_getD, ← hp1, List.getElem?_concat_length, Option.getD_some]
        dsimp only [NMIPCStep.node]; rw [hn1]
      have hv1 : (NMIPCStep.impI m β).isValid p1 = true := by simp [NMIPCStep.isValid, hp1]
      have hv2 : (NMIPCStep.impI (m + 1) α).isValid p2 = true := by simp [NMIPCStep.isValid, hp2]
      have hvalid : nmIPCStepsValid [] acc' = true := by
        rw [show acc' = acc ++ ipcAxiomToNMSteps m (.k α β) from rfl, nmIPCStepsValid_append,
          hacc, Bool.true_and]
        dsimp only [ipcAxiomToNMSteps]
        rw [nmIPCStepsValid_cons_eq, show (NMIPCStep.leaf α).isValid p0 = true from rfl, Bool.true_and]
        rw [nmIPCStepsValid_cons_eq]; change ((NMIPCStep.impI m β).isValid p1 && _) = true; rw [hv1, Bool.true_and]
        rw [nmIPCStepsValid_cons_eq]; change ((NMIPCStep.impI (m + 1) α).isValid p2 && true) = true; rw [hv2]; rfl
      have hrun : nmIPCRun [] acc' = p3 := by
        rw [show acc' = acc ++ ipcAxiomToNMSteps m (.k α β) from rfl, nmIPCRun_append]; rfl
      have hidx : acc'.length - 1 = m + 2 := by simp [acc', ipcAxiomToNMSteps, m]
      have hlast : p3.getD (m + 2) (.bot, []) = NMIPCStep.node p2 (.impI (m + 1) α) := by
        simp only [p3, List.getD_eq_getElem?_getD, ← hp2, List.getElem?_concat_length, Option.getD_some]
      refine ⟨hvalid, ?_, ?_⟩
      · rw [hrun, hidx, hlast]; dsimp only [NMIPCStep.node]; rw [hn2]; rfl
      · intro θ hθ
        rw [hrun, hidx, hlast] at hθ
        dsimp only [NMIPCStep.node] at hθ; rw [hn2] at hθ
        have h1 := List.mem_filter.mp hθ
        have h2 := List.mem_filter.mp h1.1
        exact (of_decide_eq_true h1.2) (List.mem_singleton.mp h2.1)
  | s α β γ =>
      let f₁ := IPCForm.imp α (.imp β γ)
      let f₂ := IPCForm.imp α β
      let p1 := p0 ++ [NMIPCStep.node p0 (.leaf f₁)]
      let p2 := p1 ++ [NMIPCStep.node p1 (.leaf f₂)]
      let p3 := p2 ++ [NMIPCStep.node p2 (.leaf α)]
      let p4 := p3 ++ [NMIPCStep.node p3 (.impE m (m + 2))]
      let p5 := p4 ++ [NMIPCStep.node p4 (.impE (m + 1) (m + 2))]
      let p6 := p5 ++ [NMIPCStep.node p5 (.impE (m + 3) (m + 4))]
      let p7 := p6 ++ [NMIPCStep.node p6 (.impI (m + 5) α)]
      let p8 := p7 ++ [NMIPCStep.node p7 (.impI (m + 6) f₂)]
      let p9 := p8 ++ [NMIPCStep.node p8 (.impI (m + 7) f₁)]
      have hp1 : p1.length = m + 1 := by simp [p1, hp0]
      have hp2 : p2.length = m + 2 := by simp [p2, hp1]
      have hp3 : p3.length = m + 3 := by simp [p3, hp2]
      have hp4 : p4.length = m + 4 := by simp [p4, hp3]
      have hp5 : p5.length = m + 5 := by simp [p5, hp4]
      have hp6 : p6.length = m + 6 := by simp [p6, hp5]
      have hp7 : p7.length = m + 7 := by simp [p7, hp6]
      have hp8 : p8.length = m + 8 := by simp [p8, hp7]
      have hn3_0 : p3.getD m (.bot, []) = (f₁, [f₁]) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hp2 ▸ by omega),
          List.getElem?_append_left (hp1 ▸ Nat.lt_succ_self _), ← List.getD_eq_getElem?_getD]
        simp [p1, List.getD_eq_getElem?_getD, hp0, NMIPCStep.node]
      have hn3_1 : p3.getD (m + 1) (.bot, []) = (f₂, [f₂]) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hp2 ▸ Nat.lt_succ_self _),
          ← List.getD_eq_getElem?_getD]
        simp [p2, List.getD_eq_getElem?_getD, hp1, NMIPCStep.node]
      have hn3_2 : p3.getD (m + 2) (.bot, []) = (α, [α]) := by
        simp [p3, List.getD_eq_getElem?_getD, hp2, NMIPCStep.node]
      have hv3 : (NMIPCStep.impE m (m + 2)).isValid p3 = true := by
        dsimp only [NMIPCStep.isValid]; rw [hp3, hn3_0, hn3_2]; simp [f₁]
      have hnd4 : NMIPCStep.node p3 (.impE m (m + 2)) = (.imp β γ, [f₁, α]) := by
        dsimp only [NMIPCStep.node]; rw [hn3_0, hn3_2]; rfl
      have hn4_1 : p4.getD (m + 1) (.bot, []) = (f₂, [f₂]) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hp3 ▸ by omega),
          ← List.getD_eq_getElem?_getD, hn3_1]
      have hn4_2 : p4.getD (m + 2) (.bot, []) = (α, [α]) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hp3 ▸ by omega),
          ← List.getD_eq_getElem?_getD, hn3_2]
      have hn4_3 : p4.getD (m + 3) (.bot, []) = (.imp β γ, [f₁, α]) := by
        simp only [p4, List.getD_eq_getElem?_getD, ← hp3, List.getElem?_concat_length,
          Option.getD_some, hnd4]
      have hv4 : (NMIPCStep.impE (m + 1) (m + 2)).isValid p4 = true := by
        dsimp only [NMIPCStep.isValid]; rw [hp4, hn4_1, hn4_2]; simp [f₂]
      have hnd5 : NMIPCStep.node p4 (.impE (m + 1) (m + 2)) = (β, [f₂, α]) := by
        dsimp only [NMIPCStep.node]; rw [hn4_1, hn4_2]; rfl
      have hn5_3 : p5.getD (m + 3) (.bot, []) = (.imp β γ, [f₁, α]) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hp4 ▸ by omega),
          ← List.getD_eq_getElem?_getD, hn4_3]
      have hn5_4 : p5.getD (m + 4) (.bot, []) = (β, [f₂, α]) := by
        simp only [p5, List.getD_eq_getElem?_getD, ← hp4, List.getElem?_concat_length,
          Option.getD_some, hnd5]
      have hv5 : (NMIPCStep.impE (m + 3) (m + 4)).isValid p5 = true := by
        dsimp only [NMIPCStep.isValid]; rw [hp5, hn5_3, hn5_4]; simp
      have hnd6 : NMIPCStep.node p5 (.impE (m + 3) (m + 4)) = (γ, [f₁, α, f₂, α]) := by
        dsimp only [NMIPCStep.node]; rw [hn5_3, hn5_4]; rfl
      have hn6_5 : p6.getD (m + 5) (.bot, []) = (γ, [f₁, α, f₂, α]) := by
        simp only [p6, List.getD_eq_getElem?_getD, ← hp5, List.getElem?_concat_length,
          Option.getD_some, hnd6]
      have hv6 : (NMIPCStep.impI (m + 5) α).isValid p6 = true := by simp [NMIPCStep.isValid, hp6]
      have hn7_6 : p7.getD (m + 6) (.bot, []) =
          (.imp α γ, ([f₁, α, f₂, α]).filter (fun θ => decide (θ ≠ α))) := by
        dsimp only [p7]
        rw [List.getD_eq_getElem?_getD, ← hp6, List.getElem?_concat_length, Option.getD_some]
        dsimp only [NMIPCStep.node]; rw [hn6_5]
      have hv7 : (NMIPCStep.impI (m + 6) f₂).isValid p7 = true := by simp [NMIPCStep.isValid, hp7]
      have hn8_7 : p8.getD (m + 7) (.bot, []) =
          (.imp f₂ (.imp α γ),
            (([f₁, α, f₂, α]).filter (fun θ => decide (θ ≠ α))).filter (fun θ => decide (θ ≠ f₂))) := by
        dsimp only [p8]
        rw [List.getD_eq_getElem?_getD, ← hp7, List.getElem?_concat_length, Option.getD_some]
        dsimp only [NMIPCStep.node]; rw [hn7_6]
      have hv8 : (NMIPCStep.impI (m + 7) f₁).isValid p8 = true := by simp [NMIPCStep.isValid, hp8]
      have hnd9 : NMIPCStep.node p8 (.impI (m + 7) f₁) =
          (.imp f₁ (.imp f₂ (.imp α γ)),
            ((([f₁, α, f₂, α]).filter (fun θ => decide (θ ≠ α))).filter
              (fun θ => decide (θ ≠ f₂))).filter (fun θ => decide (θ ≠ f₁))) := by
        dsimp only [NMIPCStep.node]; rw [hn8_7]
      have hvalid : nmIPCStepsValid [] acc' = true := by
        rw [show acc' = acc ++ ipcAxiomToNMSteps m (.s α β γ) from rfl, nmIPCStepsValid_append,
          hacc, Bool.true_and]
        dsimp only [ipcAxiomToNMSteps]
        rw [nmIPCStepsValid_cons_eq, show (NMIPCStep.leaf f₁).isValid p0 = true from rfl, Bool.true_and]
        rw [nmIPCStepsValid_cons_eq, show (NMIPCStep.leaf f₂).isValid p1 = true from rfl, Bool.true_and]
        rw [nmIPCStepsValid_cons_eq, show (NMIPCStep.leaf α).isValid p2 = true from rfl, Bool.true_and]
        rw [nmIPCStepsValid_cons_eq]
        change ((NMIPCStep.impE m (m + 2)).isValid p3 && _) = true; rw [hv3, Bool.true_and]
        rw [nmIPCStepsValid_cons_eq]
        change ((NMIPCStep.impE (m + 1) (m + 2)).isValid p4 && _) = true; rw [hv4, Bool.true_and]
        rw [nmIPCStepsValid_cons_eq]
        change ((NMIPCStep.impE (m + 3) (m + 4)).isValid p5 && _) = true; rw [hv5, Bool.true_and]
        rw [nmIPCStepsValid_cons_eq]
        change ((NMIPCStep.impI (m + 5) α).isValid p6 && _) = true; rw [hv6, Bool.true_and]
        rw [nmIPCStepsValid_cons_eq]
        change ((NMIPCStep.impI (m + 6) f₂).isValid p7 && _) = true; rw [hv7, Bool.true_and]
        rw [nmIPCStepsValid_cons_eq]; change ((NMIPCStep.impI (m + 7) f₁).isValid p8 && true) = true; rw [hv8]; rfl
      have hrun : nmIPCRun [] acc' = p9 := by
        rw [show acc' = acc ++ ipcAxiomToNMSteps m (.s α β γ) from rfl, nmIPCRun_append]; rfl
      have hidx : acc'.length - 1 = m + 8 := by simp [acc', ipcAxiomToNMSteps, m]
      have hlast : p9.getD (m + 8) (.bot, []) = NMIPCStep.node p8 (.impI (m + 7) f₁) := by
        simp only [p9, List.getD_eq_getElem?_getD, ← hp8, List.getElem?_concat_length, Option.getD_some]
      refine ⟨hvalid, ?_, ?_⟩
      · rw [hrun, hidx, hlast, hnd9]; rfl
      · intro θ hθ
        rw [hrun, hidx, hlast, hnd9] at hθ
        have hA := List.mem_filter.mp hθ
        have hB := List.mem_filter.mp hA.1
        have hC := List.mem_filter.mp hB.1
        rcases List.mem_cons.mp hC.1 with rfl | hrest
        · exact (of_decide_eq_true hA.2) rfl
        · rcases List.mem_cons.mp hrest with rfl | hrest2
          · exact (of_decide_eq_true hC.2) rfl
          · rcases List.mem_cons.mp hrest2 with rfl | hrest3
            · exact (of_decide_eq_true hB.2) rfl
            · exact (of_decide_eq_true hC.2) (List.mem_singleton.mp hrest3)
  | conjI α β =>
      let p1 := p0 ++ [NMIPCStep.node p0 (.leaf α)]
      let p2 := p1 ++ [NMIPCStep.node p1 (.leaf β)]
      let p3 := p2 ++ [NMIPCStep.node p2 (.conjI m (m + 1))]
      let p4 := p3 ++ [NMIPCStep.node p3 (.impI (m + 2) β)]
      let p5 := p4 ++ [NMIPCStep.node p4 (.impI (m + 3) α)]
      have hp1 : p1.length = m + 1 := by simp [p1, hp0]
      have hp2 : p2.length = m + 2 := by simp [p2, hp1]
      have hp3 : p3.length = m + 3 := by simp [p3, hp2]
      have hp4 : p4.length = m + 4 := by simp [p4, hp3]
      have hn2_0 : p2.getD m (.bot, []) = (α, [α]) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hp1 ▸ Nat.lt_succ_self _),
          ← List.getD_eq_getElem?_getD]
        simp [p1, List.getD_eq_getElem?_getD, hp0, NMIPCStep.node]
      have hn2_1 : p2.getD (m + 1) (.bot, []) = (β, [β]) := by
        simp [p2, List.getD_eq_getElem?_getD, hp1, NMIPCStep.node]
      have hv2 : (NMIPCStep.conjI m (m + 1)).isValid p2 = true := by simp [NMIPCStep.isValid, hp2]
      have hnd3 : NMIPCStep.node p2 (.conjI m (m + 1)) = (.conj α β, [α, β]) := by
        dsimp only [NMIPCStep.node]; rw [hn2_0, hn2_1]; rfl
      have hn3_2 : p3.getD (m + 2) (.bot, []) = (.conj α β, [α, β]) := by
        simp only [p3, List.getD_eq_getElem?_getD, ← hp2, List.getElem?_concat_length,
          Option.getD_some, hnd3]
      have hv3 : (NMIPCStep.impI (m + 2) β).isValid p3 = true := by simp [NMIPCStep.isValid, hp3]
      have hn4_3 : p4.getD (m + 3) (.bot, []) =
          (.imp β (.conj α β), [α, β].filter (fun θ => decide (θ ≠ β))) := by
        dsimp only [p4]
        rw [List.getD_eq_getElem?_getD, ← hp3, List.getElem?_concat_length, Option.getD_some]
        dsimp only [NMIPCStep.node]; rw [hn3_2]
      have hv4 : (NMIPCStep.impI (m + 3) α).isValid p4 = true := by simp [NMIPCStep.isValid, hp4]
      have hnd5 : NMIPCStep.node p4 (.impI (m + 3) α) =
          (.imp α (.imp β (.conj α β)),
            ([α, β].filter (fun θ => decide (θ ≠ β))).filter (fun θ => decide (θ ≠ α))) := by
        dsimp only [NMIPCStep.node]; rw [hn4_3]
      have hvalid : nmIPCStepsValid [] acc' = true := by
        rw [show acc' = acc ++ ipcAxiomToNMSteps m (.conjI α β) from rfl, nmIPCStepsValid_append,
          hacc, Bool.true_and]
        dsimp only [ipcAxiomToNMSteps]
        rw [nmIPCStepsValid_cons_eq, show (NMIPCStep.leaf α).isValid p0 = true from rfl, Bool.true_and]
        rw [nmIPCStepsValid_cons_eq, show (NMIPCStep.leaf β).isValid p1 = true from rfl, Bool.true_and]
        rw [nmIPCStepsValid_cons_eq]
        change ((NMIPCStep.conjI m (m + 1)).isValid p2 && _) = true; rw [hv2, Bool.true_and]
        rw [nmIPCStepsValid_cons_eq]
        change ((NMIPCStep.impI (m + 2) β).isValid p3 && _) = true; rw [hv3, Bool.true_and]
        rw [nmIPCStepsValid_cons_eq]; change ((NMIPCStep.impI (m + 3) α).isValid p4 && true) = true; rw [hv4]; rfl
      have hrun : nmIPCRun [] acc' = p5 := by
        rw [show acc' = acc ++ ipcAxiomToNMSteps m (.conjI α β) from rfl, nmIPCRun_append]; rfl
      have hidx : acc'.length - 1 = m + 4 := by simp [acc', ipcAxiomToNMSteps, m]
      have hlast : p5.getD (m + 4) (.bot, []) = NMIPCStep.node p4 (.impI (m + 3) α) := by
        simp only [p5, List.getD_eq_getElem?_getD, ← hp4, List.getElem?_concat_length, Option.getD_some]
      refine ⟨hvalid, ?_, ?_⟩
      · rw [hrun, hidx, hlast, hnd5]; rfl
      · intro θ hθ
        rw [hrun, hidx, hlast, hnd5] at hθ
        have h1 := List.mem_filter.mp hθ
        have h2 := List.mem_filter.mp h1.1
        rcases List.mem_cons.mp h2.1 with rfl | hrest
        · exact (of_decide_eq_true h1.2) rfl
        · exact (of_decide_eq_true h2.2) (List.mem_singleton.mp hrest)
  | conjEL α β =>
      let c := IPCForm.conj α β
      let p1 := p0 ++ [NMIPCStep.node p0 (.leaf c)]
      let p2 := p1 ++ [NMIPCStep.node p1 (.conjEL m)]
      let p3 := p2 ++ [NMIPCStep.node p2 (.impI (m + 1) c)]
      have hp1 : p1.length = m + 1 := by simp [p1, hp0]
      have hp2 : p2.length = m + 2 := by simp [p2, hp1]
      have hn1 : p1.getD m (.bot, []) = (c, [c]) := by
        simp only [p1, List.getD_eq_getElem?_getD, ← hp0, List.getElem?_concat_length,
          Option.getD_some, NMIPCStep.node]
      have hv1 : (NMIPCStep.conjEL m).isValid p1 = true := by
        dsimp only [NMIPCStep.isValid]; rw [hp1, hn1]; simp [c]
      have hnd2 : NMIPCStep.node p1 (.conjEL m) = (α, [c]) := by
        dsimp only [NMIPCStep.node]; rw [hn1]
      have hn2 : p2.getD (m + 1) (.bot, []) = (α, [c]) := by
        simp only [p2, List.getD_eq_getElem?_getD, ← hp1, List.getElem?_concat_length,
          Option.getD_some, hnd2]
      have hv2 : (NMIPCStep.impI (m + 1) c).isValid p2 = true := by simp [NMIPCStep.isValid, hp2]
      have hnd3 : NMIPCStep.node p2 (.impI (m + 1) c) =
          (.imp c α, [c].filter (fun θ => decide (θ ≠ c))) := by
        dsimp only [NMIPCStep.node]; rw [hn2]
      have hvalid : nmIPCStepsValid [] acc' = true := by
        rw [show acc' = acc ++ ipcAxiomToNMSteps m (.conjEL α β) from rfl, nmIPCStepsValid_append,
          hacc, Bool.true_and]
        dsimp only [ipcAxiomToNMSteps]
        rw [nmIPCStepsValid_cons_eq, show (NMIPCStep.leaf c).isValid p0 = true from rfl, Bool.true_and]
        rw [nmIPCStepsValid_cons_eq]; change ((NMIPCStep.conjEL m).isValid p1 && _) = true; rw [hv1, Bool.true_and]
        rw [nmIPCStepsValid_cons_eq]; change ((NMIPCStep.impI (m + 1) c).isValid p2 && true) = true; rw [hv2]; rfl
      have hrun : nmIPCRun [] acc' = p3 := by
        rw [show acc' = acc ++ ipcAxiomToNMSteps m (.conjEL α β) from rfl, nmIPCRun_append]; rfl
      have hidx : acc'.length - 1 = m + 2 := by simp [acc', ipcAxiomToNMSteps, m]
      have hlast : p3.getD (m + 2) (.bot, []) = NMIPCStep.node p2 (.impI (m + 1) c) := by
        simp only [p3, List.getD_eq_getElem?_getD, ← hp2, List.getElem?_concat_length, Option.getD_some]
      refine ⟨hvalid, ?_, ?_⟩
      · rw [hrun, hidx, hlast, hnd3]; rfl
      · intro θ hθ
        rw [hrun, hidx, hlast, hnd3] at hθ
        have h1 := List.mem_filter.mp hθ
        exact (of_decide_eq_true h1.2) (List.mem_singleton.mp h1.1)
  | conjER α β =>
      let c := IPCForm.conj α β
      let p1 := p0 ++ [NMIPCStep.node p0 (.leaf c)]
      let p2 := p1 ++ [NMIPCStep.node p1 (.conjER m)]
      let p3 := p2 ++ [NMIPCStep.node p2 (.impI (m + 1) c)]
      have hp1 : p1.length = m + 1 := by simp [p1, hp0]
      have hp2 : p2.length = m + 2 := by simp [p2, hp1]
      have hn1 : p1.getD m (.bot, []) = (c, [c]) := by
        simp only [p1, List.getD_eq_getElem?_getD, ← hp0, List.getElem?_concat_length,
          Option.getD_some, NMIPCStep.node]
      have hv1 : (NMIPCStep.conjER m).isValid p1 = true := by
        dsimp only [NMIPCStep.isValid]; rw [hp1, hn1]; simp [c]
      have hnd2 : NMIPCStep.node p1 (.conjER m) = (β, [c]) := by
        dsimp only [NMIPCStep.node]; rw [hn1]
      have hn2 : p2.getD (m + 1) (.bot, []) = (β, [c]) := by
        simp only [p2, List.getD_eq_getElem?_getD, ← hp1, List.getElem?_concat_length,
          Option.getD_some, hnd2]
      have hv2 : (NMIPCStep.impI (m + 1) c).isValid p2 = true := by simp [NMIPCStep.isValid, hp2]
      have hnd3 : NMIPCStep.node p2 (.impI (m + 1) c) =
          (.imp c β, [c].filter (fun θ => decide (θ ≠ c))) := by
        dsimp only [NMIPCStep.node]; rw [hn2]
      have hvalid : nmIPCStepsValid [] acc' = true := by
        rw [show acc' = acc ++ ipcAxiomToNMSteps m (.conjER α β) from rfl, nmIPCStepsValid_append,
          hacc, Bool.true_and]
        dsimp only [ipcAxiomToNMSteps]
        rw [nmIPCStepsValid_cons_eq, show (NMIPCStep.leaf c).isValid p0 = true from rfl, Bool.true_and]
        rw [nmIPCStepsValid_cons_eq]; change ((NMIPCStep.conjER m).isValid p1 && _) = true; rw [hv1, Bool.true_and]
        rw [nmIPCStepsValid_cons_eq]; change ((NMIPCStep.impI (m + 1) c).isValid p2 && true) = true; rw [hv2]; rfl
      have hrun : nmIPCRun [] acc' = p3 := by
        rw [show acc' = acc ++ ipcAxiomToNMSteps m (.conjER α β) from rfl, nmIPCRun_append]; rfl
      have hidx : acc'.length - 1 = m + 2 := by simp [acc', ipcAxiomToNMSteps, m]
      have hlast : p3.getD (m + 2) (.bot, []) = NMIPCStep.node p2 (.impI (m + 1) c) := by
        simp only [p3, List.getD_eq_getElem?_getD, ← hp2, List.getElem?_concat_length, Option.getD_some]
      refine ⟨hvalid, ?_, ?_⟩
      · rw [hrun, hidx, hlast, hnd3]; rfl
      · intro θ hθ
        rw [hrun, hidx, hlast, hnd3] at hθ
        have h1 := List.mem_filter.mp hθ
        exact (of_decide_eq_true h1.2) (List.mem_singleton.mp h1.1)
  | disjIL α β =>
      let p1 := p0 ++ [NMIPCStep.node p0 (.leaf α)]
      let p2 := p1 ++ [NMIPCStep.node p1 (.disjIL m β)]
      let p3 := p2 ++ [NMIPCStep.node p2 (.impI (m + 1) α)]
      have hp1 : p1.length = m + 1 := by simp [p1, hp0]
      have hp2 : p2.length = m + 2 := by simp [p2, hp1]
      have hn1 : p1.getD m (.bot, []) = (α, [α]) := by
        simp only [p1, List.getD_eq_getElem?_getD, ← hp0, List.getElem?_concat_length,
          Option.getD_some, NMIPCStep.node]
      have hv1 : (NMIPCStep.disjIL m β).isValid p1 = true := by simp [NMIPCStep.isValid, hp1]
      have hn2 : p2.getD (m + 1) (.bot, []) = (.disj α β, [α]) := by
        dsimp only [p2]
        rw [List.getD_eq_getElem?_getD, ← hp1, List.getElem?_concat_length, Option.getD_some]
        dsimp only [NMIPCStep.node]; rw [hn1]
      have hv2 : (NMIPCStep.impI (m + 1) α).isValid p2 = true := by simp [NMIPCStep.isValid, hp2]
      have hnd3 : NMIPCStep.node p2 (.impI (m + 1) α) =
          (.imp α (.disj α β), [α].filter (fun θ => decide (θ ≠ α))) := by
        dsimp only [NMIPCStep.node]; rw [hn2]
      have hvalid : nmIPCStepsValid [] acc' = true := by
        rw [show acc' = acc ++ ipcAxiomToNMSteps m (.disjIL α β) from rfl, nmIPCStepsValid_append,
          hacc, Bool.true_and]
        dsimp only [ipcAxiomToNMSteps]
        rw [nmIPCStepsValid_cons_eq, show (NMIPCStep.leaf α).isValid p0 = true from rfl, Bool.true_and]
        rw [nmIPCStepsValid_cons_eq]; change ((NMIPCStep.disjIL m β).isValid p1 && _) = true; rw [hv1, Bool.true_and]
        rw [nmIPCStepsValid_cons_eq]; change ((NMIPCStep.impI (m + 1) α).isValid p2 && true) = true; rw [hv2]; rfl
      have hrun : nmIPCRun [] acc' = p3 := by
        rw [show acc' = acc ++ ipcAxiomToNMSteps m (.disjIL α β) from rfl, nmIPCRun_append]; rfl
      have hidx : acc'.length - 1 = m + 2 := by simp [acc', ipcAxiomToNMSteps, m]
      have hlast : p3.getD (m + 2) (.bot, []) = NMIPCStep.node p2 (.impI (m + 1) α) := by
        simp only [p3, List.getD_eq_getElem?_getD, ← hp2, List.getElem?_concat_length, Option.getD_some]
      refine ⟨hvalid, ?_, ?_⟩
      · rw [hrun, hidx, hlast, hnd3]; rfl
      · intro θ hθ
        rw [hrun, hidx, hlast, hnd3] at hθ
        have h1 := List.mem_filter.mp hθ
        exact (of_decide_eq_true h1.2) (List.mem_singleton.mp h1.1)
  | disjIR α β =>
      let p1 := p0 ++ [NMIPCStep.node p0 (.leaf β)]
      let p2 := p1 ++ [NMIPCStep.node p1 (.disjIR α m)]
      let p3 := p2 ++ [NMIPCStep.node p2 (.impI (m + 1) β)]
      have hp1 : p1.length = m + 1 := by simp [p1, hp0]
      have hp2 : p2.length = m + 2 := by simp [p2, hp1]
      have hn1 : p1.getD m (.bot, []) = (β, [β]) := by
        simp only [p1, List.getD_eq_getElem?_getD, ← hp0, List.getElem?_concat_length,
          Option.getD_some, NMIPCStep.node]
      have hv1 : (NMIPCStep.disjIR α m).isValid p1 = true := by simp [NMIPCStep.isValid, hp1]
      have hn2 : p2.getD (m + 1) (.bot, []) = (.disj α β, [β]) := by
        dsimp only [p2]
        rw [List.getD_eq_getElem?_getD, ← hp1, List.getElem?_concat_length, Option.getD_some]
        dsimp only [NMIPCStep.node]; rw [hn1]
      have hv2 : (NMIPCStep.impI (m + 1) β).isValid p2 = true := by simp [NMIPCStep.isValid, hp2]
      have hnd3 : NMIPCStep.node p2 (.impI (m + 1) β) =
          (.imp β (.disj α β), [β].filter (fun θ => decide (θ ≠ β))) := by
        dsimp only [NMIPCStep.node]; rw [hn2]
      have hvalid : nmIPCStepsValid [] acc' = true := by
        rw [show acc' = acc ++ ipcAxiomToNMSteps m (.disjIR α β) from rfl, nmIPCStepsValid_append,
          hacc, Bool.true_and]
        dsimp only [ipcAxiomToNMSteps]
        rw [nmIPCStepsValid_cons_eq, show (NMIPCStep.leaf β).isValid p0 = true from rfl, Bool.true_and]
        rw [nmIPCStepsValid_cons_eq]; change ((NMIPCStep.disjIR α m).isValid p1 && _) = true; rw [hv1, Bool.true_and]
        rw [nmIPCStepsValid_cons_eq]; change ((NMIPCStep.impI (m + 1) β).isValid p2 && true) = true; rw [hv2]; rfl
      have hrun : nmIPCRun [] acc' = p3 := by
        rw [show acc' = acc ++ ipcAxiomToNMSteps m (.disjIR α β) from rfl, nmIPCRun_append]; rfl
      have hidx : acc'.length - 1 = m + 2 := by simp [acc', ipcAxiomToNMSteps, m]
      have hlast : p3.getD (m + 2) (.bot, []) = NMIPCStep.node p2 (.impI (m + 1) β) := by
        simp only [p3, List.getD_eq_getElem?_getD, ← hp2, List.getElem?_concat_length, Option.getD_some]
      refine ⟨hvalid, ?_, ?_⟩
      · rw [hrun, hidx, hlast, hnd3]; rfl
      · intro θ hθ
        rw [hrun, hidx, hlast, hnd3] at hθ
        have h1 := List.mem_filter.mp hθ
        exact (of_decide_eq_true h1.2) (List.mem_singleton.mp h1.1)
  | disjE α β γ =>
      let f₁ := IPCForm.imp α γ
      let f₂ := IPCForm.imp β γ
      let f₃ := IPCForm.disj α β
      let p1 := p0 ++ [NMIPCStep.node p0 (.leaf f₁)]
      let p2 := p1 ++ [NMIPCStep.node p1 (.leaf f₂)]
      let p3 := p2 ++ [NMIPCStep.node p2 (.leaf f₃)]
      let p4 := p3 ++ [NMIPCStep.node p3 (.leaf α)]
      let p5 := p4 ++ [NMIPCStep.node p4 (.leaf β)]
      let p6 := p5 ++ [NMIPCStep.node p5 (.impE m (m + 3))]
      let p7 := p6 ++ [NMIPCStep.node p6 (.impE (m + 1) (m + 4))]
      let p8 := p7 ++ [NMIPCStep.node p7 (.disjE (m + 2) (m + 5) α (m + 6) β)]
      let p9 := p8 ++ [NMIPCStep.node p8 (.impI (m + 7) f₃)]
      let p10 := p9 ++ [NMIPCStep.node p9 (.impI (m + 8) f₂)]
      let p11 := p10 ++ [NMIPCStep.node p10 (.impI (m + 9) f₁)]
      have hp1 : p1.length = m + 1 := by simp [p1, hp0]
      have hp2 : p2.length = m + 2 := by simp [p2, hp1]
      have hp3 : p3.length = m + 3 := by simp [p3, hp2]
      have hp4 : p4.length = m + 4 := by simp [p4, hp3]
      have hp5 : p5.length = m + 5 := by simp [p5, hp4]
      have hp6 : p6.length = m + 6 := by simp [p6, hp5]
      have hp7 : p7.length = m + 7 := by simp [p7, hp6]
      have hp8 : p8.length = m + 8 := by simp [p8, hp7]
      have hp9 : p9.length = m + 9 := by simp [p9, hp8]
      have hp10 : p10.length = m + 10 := by simp [p10, hp9]
      have hn5_0 : p5.getD m (.bot, []) = (f₁, [f₁]) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hp4 ▸ by omega),
          List.getElem?_append_left (hp3 ▸ by omega), List.getElem?_append_left (hp2 ▸ by omega),
          List.getElem?_append_left (hp1 ▸ Nat.lt_succ_self _), ← List.getD_eq_getElem?_getD]
        simp [p1, List.getD_eq_getElem?_getD, hp0, NMIPCStep.node]
      have hn5_1 : p5.getD (m + 1) (.bot, []) = (f₂, [f₂]) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hp4 ▸ by omega),
          List.getElem?_append_left (hp3 ▸ by omega), List.getElem?_append_left (hp2 ▸ Nat.lt_succ_self _),
          ← List.getD_eq_getElem?_getD]
        simp [p2, List.getD_eq_getElem?_getD, hp1, NMIPCStep.node]
      have hn5_2 : p5.getD (m + 2) (.bot, []) = (f₃, [f₃]) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hp4 ▸ by omega),
          List.getElem?_append_left (hp3 ▸ Nat.lt_succ_self _), ← List.getD_eq_getElem?_getD]
        simp [p3, List.getD_eq_getElem?_getD, hp2, NMIPCStep.node]
      have hn5_3 : p5.getD (m + 3) (.bot, []) = (α, [α]) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hp4 ▸ Nat.lt_succ_self _),
          ← List.getD_eq_getElem?_getD]
        simp [p4, List.getD_eq_getElem?_getD, hp3, NMIPCStep.node]
      have hn5_4 : p5.getD (m + 4) (.bot, []) = (β, [β]) := by
        simp [p5, List.getD_eq_getElem?_getD, hp4, NMIPCStep.node]
      have hv5 : (NMIPCStep.impE m (m + 3)).isValid p5 = true := by
        dsimp only [NMIPCStep.isValid]; rw [hp5, hn5_0, hn5_3]; simp [f₁]
      have hnd6 : NMIPCStep.node p5 (.impE m (m + 3)) = (γ, [f₁, α]) := by
        dsimp only [NMIPCStep.node]; rw [hn5_0, hn5_3]; rfl
      have hn6_1 : p6.getD (m + 1) (.bot, []) = (f₂, [f₂]) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hp5 ▸ by omega),
          ← List.getD_eq_getElem?_getD, hn5_1]
      have hn6_2 : p6.getD (m + 2) (.bot, []) = (f₃, [f₃]) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hp5 ▸ by omega),
          ← List.getD_eq_getElem?_getD, hn5_2]
      have hn6_4 : p6.getD (m + 4) (.bot, []) = (β, [β]) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hp5 ▸ by omega),
          ← List.getD_eq_getElem?_getD, hn5_4]
      have hn6_5 : p6.getD (m + 5) (.bot, []) = (γ, [f₁, α]) := by
        simp only [p6, List.getD_eq_getElem?_getD, ← hp5, List.getElem?_concat_length,
          Option.getD_some, hnd6]
      have hv6 : (NMIPCStep.impE (m + 1) (m + 4)).isValid p6 = true := by
        dsimp only [NMIPCStep.isValid]; rw [hp6, hn6_1, hn6_4]; simp [f₂]
      have hnd7 : NMIPCStep.node p6 (.impE (m + 1) (m + 4)) = (γ, [f₂, β]) := by
        dsimp only [NMIPCStep.node]; rw [hn6_1, hn6_4]; rfl
      have hn7_2 : p7.getD (m + 2) (.bot, []) = (f₃, [f₃]) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hp6 ▸ by omega),
          ← List.getD_eq_getElem?_getD, hn6_2]
      have hn7_5 : p7.getD (m + 5) (.bot, []) = (γ, [f₁, α]) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hp6 ▸ by omega),
          ← List.getD_eq_getElem?_getD, hn6_5]
      have hn7_6 : p7.getD (m + 6) (.bot, []) = (γ, [f₂, β]) := by
        simp only [p7, List.getD_eq_getElem?_getD, ← hp6, List.getElem?_concat_length,
          Option.getD_some, hnd7]
      have hv7 : (NMIPCStep.disjE (m + 2) (m + 5) α (m + 6) β).isValid p7 = true := by
        dsimp only [NMIPCStep.isValid]; rw [hp7, hn7_2, hn7_5, hn7_6]; simp [f₃]
      have hnd8 : NMIPCStep.node p7 (.disjE (m + 2) (m + 5) α (m + 6) β) =
          (γ, [f₃] ++ ([f₁, α].filter (fun θ => decide (θ ≠ α))) ++
            ([f₂, β].filter (fun θ => decide (θ ≠ β)))) := by
        dsimp only [NMIPCStep.node]; rw [hn7_2, hn7_5, hn7_6]
      have hn8_7 : p8.getD (m + 7) (.bot, []) =
          (γ, [f₃] ++ ([f₁, α].filter (fun θ => decide (θ ≠ α))) ++
            ([f₂, β].filter (fun θ => decide (θ ≠ β)))) := by
        simp only [p8, List.getD_eq_getElem?_getD, ← hp7, List.getElem?_concat_length,
          Option.getD_some, hnd8]
      have hv8 : (NMIPCStep.impI (m + 7) f₃).isValid p8 = true := by simp [NMIPCStep.isValid, hp8]
      have hn9_8 : p9.getD (m + 8) (.bot, []) =
          (.imp f₃ γ, (([f₃] ++ ([f₁, α].filter (fun θ => decide (θ ≠ α))) ++
            ([f₂, β].filter (fun θ => decide (θ ≠ β)))).filter (fun θ => decide (θ ≠ f₃)))) := by
        dsimp only [p9]
        rw [List.getD_eq_getElem?_getD, ← hp8, List.getElem?_concat_length, Option.getD_some]
        dsimp only [NMIPCStep.node]; rw [hn8_7]
      have hv9 : (NMIPCStep.impI (m + 8) f₂).isValid p9 = true := by simp [NMIPCStep.isValid, hp9]
      have hn10_9 : p10.getD (m + 9) (.bot, []) =
          (.imp f₂ (.imp f₃ γ), (((([f₃] ++ ([f₁, α].filter (fun θ => decide (θ ≠ α))) ++
            ([f₂, β].filter (fun θ => decide (θ ≠ β)))).filter (fun θ => decide (θ ≠ f₃))).filter
              (fun θ => decide (θ ≠ f₂))))) := by
        dsimp only [p10]
        rw [List.getD_eq_getElem?_getD, ← hp9, List.getElem?_concat_length, Option.getD_some]
        dsimp only [NMIPCStep.node]; rw [hn9_8]
      have hv10 : (NMIPCStep.impI (m + 9) f₁).isValid p10 = true := by simp [NMIPCStep.isValid, hp10]
      have hnd11 : NMIPCStep.node p10 (.impI (m + 9) f₁) =
          (.imp f₁ (.imp f₂ (.imp f₃ γ)),
            ((((([f₃] ++ ([f₁, α].filter (fun θ => decide (θ ≠ α))) ++
              ([f₂, β].filter (fun θ => decide (θ ≠ β)))).filter (fun θ => decide (θ ≠ f₃))).filter
                (fun θ => decide (θ ≠ f₂))).filter (fun θ => decide (θ ≠ f₁))))) := by
        dsimp only [NMIPCStep.node]; rw [hn10_9]
      have hvalid : nmIPCStepsValid [] acc' = true := by
        rw [show acc' = acc ++ ipcAxiomToNMSteps m (.disjE α β γ) from rfl, nmIPCStepsValid_append,
          hacc, Bool.true_and]
        dsimp only [ipcAxiomToNMSteps]
        rw [nmIPCStepsValid_cons_eq, show (NMIPCStep.leaf f₁).isValid p0 = true from rfl, Bool.true_and]
        rw [nmIPCStepsValid_cons_eq, show (NMIPCStep.leaf f₂).isValid p1 = true from rfl, Bool.true_and]
        rw [nmIPCStepsValid_cons_eq, show (NMIPCStep.leaf f₃).isValid p2 = true from rfl, Bool.true_and]
        rw [nmIPCStepsValid_cons_eq, show (NMIPCStep.leaf α).isValid p3 = true from rfl, Bool.true_and]
        rw [nmIPCStepsValid_cons_eq, show (NMIPCStep.leaf β).isValid p4 = true from rfl, Bool.true_and]
        rw [nmIPCStepsValid_cons_eq]
        change ((NMIPCStep.impE m (m + 3)).isValid p5 && _) = true; rw [hv5, Bool.true_and]
        rw [nmIPCStepsValid_cons_eq]
        change ((NMIPCStep.impE (m + 1) (m + 4)).isValid p6 && _) = true; rw [hv6, Bool.true_and]
        rw [nmIPCStepsValid_cons_eq]
        change ((NMIPCStep.disjE (m + 2) (m + 5) α (m + 6) β).isValid p7 && _) = true
        rw [hv7, Bool.true_and]
        rw [nmIPCStepsValid_cons_eq]
        change ((NMIPCStep.impI (m + 7) f₃).isValid p8 && _) = true; rw [hv8, Bool.true_and]
        rw [nmIPCStepsValid_cons_eq]
        change ((NMIPCStep.impI (m + 8) f₂).isValid p9 && _) = true; rw [hv9, Bool.true_and]
        rw [nmIPCStepsValid_cons_eq]; change ((NMIPCStep.impI (m + 9) f₁).isValid p10 && true) = true; rw [hv10]; rfl
      have hrun : nmIPCRun [] acc' = p11 := by
        rw [show acc' = acc ++ ipcAxiomToNMSteps m (.disjE α β γ) from rfl, nmIPCRun_append]; rfl
      have hidx : acc'.length - 1 = m + 10 := by simp [acc', ipcAxiomToNMSteps, m]
      have hlast : p11.getD (m + 10) (.bot, []) = NMIPCStep.node p10 (.impI (m + 9) f₁) := by
        simp only [p11, List.getD_eq_getElem?_getD, ← hp10, List.getElem?_concat_length, Option.getD_some]
      refine ⟨hvalid, ?_, ?_⟩
      · rw [hrun, hidx, hlast, hnd11]; rfl
      · intro θ hθ
        rw [hrun, hidx, hlast, hnd11] at hθ
        have hA := List.mem_filter.mp hθ
        have hB := List.mem_filter.mp hA.1
        have hC := List.mem_filter.mp hB.1
        rcases List.mem_append.mp hC.1 with h01 | h2
        · rcases List.mem_append.mp h01 with h0 | h1
          · exact (of_decide_eq_true hC.2) (List.mem_singleton.mp h0)
          · have h1' := List.mem_filter.mp h1
            rcases List.mem_cons.mp h1'.1 with rfl | hr
            · exact (of_decide_eq_true hA.2) rfl
            · exact (of_decide_eq_true h1'.2) (List.mem_singleton.mp hr)
        · have h2' := List.mem_filter.mp h2
          rcases List.mem_cons.mp h2'.1 with rfl | hr
          · exact (of_decide_eq_true hB.2) rfl
          · exact (of_decide_eq_true h2'.2) (List.mem_singleton.mp hr)
  | efq α =>
      let p1 := p0 ++ [NMIPCStep.node p0 (.leaf .bot)]
      let p2 := p1 ++ [NMIPCStep.node p1 (.efq m α)]
      let p3 := p2 ++ [NMIPCStep.node p2 (.impI (m + 1) .bot)]
      have hp1 : p1.length = m + 1 := by simp [p1, hp0]
      have hp2 : p2.length = m + 2 := by simp [p2, hp1]
      have hn1 : p1.getD m (.bot, []) = (.bot, [.bot]) := by
        simp only [p1, List.getD_eq_getElem?_getD, ← hp0, List.getElem?_concat_length,
          Option.getD_some, NMIPCStep.node]
      have hv1 : (NMIPCStep.efq m α).isValid p1 = true := by
        dsimp only [NMIPCStep.isValid]; rw [hp1, hn1]; simp
      have hn2 : p2.getD (m + 1) (.bot, []) = (α, [.bot]) := by
        dsimp only [p2]
        rw [List.getD_eq_getElem?_getD, ← hp1, List.getElem?_concat_length, Option.getD_some]
        dsimp only [NMIPCStep.node]; rw [hn1]
      have hv2 : (NMIPCStep.impI (m + 1) .bot).isValid p2 = true := by simp [NMIPCStep.isValid, hp2]
      have hnd3 : NMIPCStep.node p2 (.impI (m + 1) .bot) =
          (.imp .bot α, [.bot].filter (fun θ => decide (θ ≠ .bot))) := by
        dsimp only [NMIPCStep.node]; rw [hn2]
      have hvalid : nmIPCStepsValid [] acc' = true := by
        rw [show acc' = acc ++ ipcAxiomToNMSteps m (.efq α) from rfl, nmIPCStepsValid_append,
          hacc, Bool.true_and]
        dsimp only [ipcAxiomToNMSteps]
        rw [nmIPCStepsValid_cons_eq, show (NMIPCStep.leaf .bot).isValid p0 = true from rfl, Bool.true_and]
        rw [nmIPCStepsValid_cons_eq]
        change ((NMIPCStep.efq m α).isValid p1 && _) = true; rw [hv1, Bool.true_and]
        rw [nmIPCStepsValid_cons_eq]
        change ((NMIPCStep.impI (m + 1) .bot).isValid p2 && true) = true; rw [hv2]; rfl
      have hrun : nmIPCRun [] acc' = p3 := by
        rw [show acc' = acc ++ ipcAxiomToNMSteps m (.efq α) from rfl, nmIPCRun_append]; rfl
      have hidx : acc'.length - 1 = m + 2 := by simp [acc', ipcAxiomToNMSteps, m]
      have hlast : p3.getD (m + 2) (.bot, []) = NMIPCStep.node p2 (.impI (m + 1) .bot) := by
        simp only [p3, List.getD_eq_getElem?_getD, ← hp2, List.getElem?_concat_length, Option.getD_some]
      refine ⟨hvalid, ?_, ?_⟩
      · rw [hrun, hidx, hlast, hnd3]; rfl
      · intro θ hθ
        rw [hrun, hidx, hlast, hnd3] at hθ
        have h1 := List.mem_filter.mp hθ
        exact (of_decide_eq_true h1.2) (List.mem_singleton.mp h1.1)

private theorem compileIPCFregeToNMRaw_spec (Γ : List IPCForm) :
    ∀ (steps : List IPCFregeStep) (prev : List IPCForm) (acc : List NMIPCStep) (idxMap : List Nat),
      ipcFregeStepsValid Γ prev steps = true →
      nmIPCStepsValid [] acc = true →
      idxMap.length = prev.length →
      (∀ i < prev.length,
        idxMap.getD i 0 < acc.length ∧
        ((nmIPCRun [] acc).getD (idxMap.getD i 0) (.bot, [])).1 = prev.getD i .bot ∧
        ∀ θ ∈ ((nmIPCRun [] acc).getD (idxMap.getD i 0) (.bot, [])).2, θ ∈ Γ) →
      let res := compileIPCFregeToNMRaw acc idxMap steps
      res.1.length ≤ acc.length + 11 * steps.length ∧
      (acc ≠ [] → res.1 ≠ []) ∧
      (steps ≠ [] → res.1 ≠ []) ∧
      nmIPCStepsValid [] res.1 = true ∧
      res.2.length = prev.length + steps.length ∧
      (steps ≠ [] → res.2.getD (prev.length + steps.length - 1) 0 = res.1.length - 1) ∧
      (∀ i < prev.length + steps.length,
        res.2.getD i 0 < res.1.length ∧
        ((nmIPCRun [] res.1).getD (res.2.getD i 0) (.bot, [])).1 =
          (ipcFregeRun prev steps).getD i .bot ∧
        ∀ θ ∈ ((nmIPCRun [] res.1).getD (res.2.getD i 0) (.bot, [])).2, θ ∈ Γ)
  | [], prev, acc, idxMap, _, hacc, hlen, hinv => by
      dsimp only [compileIPCFregeToNMRaw, ipcFregeRun]
      refine ⟨by omega, fun h => h, fun h => False.elim (h rfl), hacc, hlen,
        fun h => False.elim (h rfl), fun i hi => hinv i (by simpa using hi)⟩
  | s :: ss, prev, acc, idxMap, hv, hacc, hlen, hinv => by
      rw [ipcFregeStepsValid, Bool.and_eq_true] at hv
      let chunk := ipcFregeStepToNM acc.length idxMap s
      let acc' := acc ++ chunk
      let idxMap' := idxMap ++ [acc'.length - 1]
      have hchunk_b : 0 < chunk.length ∧ chunk.length ≤ 11 := by
        cases s with
        | hyp _ => simp [chunk, ipcFregeStepToNM]
        | ax a => exact ipcAxiomToNMSteps_len acc.length a
        | mp _ _ => simp [chunk, ipcFregeStepToNM]
      have hlen_acc : (nmIPCRun [] acc).length = acc.length := by simp [nmIPCRun_length]
      have hstep :
          nmIPCStepsValid [] acc' = true ∧
          ((nmIPCRun [] acc').getD (acc'.length - 1) (.bot, [])).1 = s.formula prev ∧
          ∀ θ ∈ ((nmIPCRun [] acc').getD (acc'.length - 1) (.bot, [])).2, θ ∈ Γ := by
        cases s with
        | hyp α =>
            have hα : α ∈ Γ := of_decide_eq_true hv.1
            have h1 : nmIPCStepsValid [] (acc ++ [NMIPCStep.leaf α]) = true := by
              rw [nmIPCStepsValid_append, hacc]; rfl
            have hlast : (nmIPCRun [] (acc ++ [.leaf α])).getD acc.length (.bot, []) = (α, [α]) := by
              rw [nmIPCRun_append, List.getD_eq_getElem?_getD, ← hlen_acc]
              simp [nmIPCRun, NMIPCStep.node]
            have hlen1 : (acc ++ [NMIPCStep.leaf α]).length - 1 = acc.length := by simp
            refine ⟨h1, ?_, ?_⟩
            · dsimp only [acc', chunk, ipcFregeStepToNM, IPCFregeStep.formula]
              rw [hlen1, hlast]
            · intro θ hθ
              dsimp only [acc', chunk, ipcFregeStepToNM] at hθ
              rw [hlen1, hlast] at hθ
              exact (List.mem_singleton.mp hθ) ▸ hα
        | ax a =>
            have ha := ipcAxiomToNMSteps_spec acc hacc a
            exact ⟨ha.1, ha.2.1, fun θ hθ => False.elim (ha.2.2 θ hθ)⟩
        | mp u₀ u₁ =>
            have hs := hv.1
            simp only [IPCFregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            rcases hs with ⟨⟨hu₀, hu₁⟩, hm⟩
            have h0 := hinv u₀ hu₀
            have h1 := hinv u₁ hu₁
            set j₀ := idxMap.getD u₀ 0
            set j₁ := idxMap.getD u₁ 0
            have hvalStep : (NMIPCStep.impE j₀ j₁).isValid (nmIPCRun [] acc) = true := by
              simp only [NMIPCStep.isValid, hlen_acc, Bool.and_eq_true, decide_eq_true_eq]
              refine ⟨⟨h0.1, h1.1⟩, ?_⟩
              cases heq : prev.getD u₀ .bot with
              | var _ => rw [heq] at hm; cases hm
              | bot => rw [heq] at hm; cases hm
              | conj _ _ => rw [heq] at hm; cases hm
              | disj _ _ => rw [heq] at hm; cases hm
              | imp a b =>
                  rw [heq] at hm
                  have h0f : ((nmIPCRun [] acc).getD j₀ (.bot, [])).1 = .imp a b := h0.2.1.trans heq
                  have h1f : ((nmIPCRun [] acc).getD j₁ (.bot, [])).1 = a :=
                    h1.2.1.trans (of_decide_eq_true hm)
                  rw [h0f, h1f]
                  exact decide_eq_true rfl
            have hvalid_all : nmIPCStepsValid [] (acc ++ [.impE j₀ j₁]) = true := by
              rw [nmIPCStepsValid_append, hacc]; simpa [nmIPCStepsValid, Bool.and_true] using hvalStep
            have hlast_node : (nmIPCRun [] (acc ++ [.impE j₀ j₁])).getD acc.length (.bot, []) =
                (NMIPCStep.impE j₀ j₁).node (nmIPCRun [] acc) := by
              rw [nmIPCRun_append, List.getD_eq_getElem?_getD, ← hlen_acc]
              simp [nmIPCRun]
            have hlen1 : (acc ++ [NMIPCStep.impE j₀ j₁]).length - 1 = acc.length := by simp
            refine ⟨hvalid_all, ?_, ?_⟩
            · dsimp only [acc', chunk, ipcFregeStepToNM, IPCFregeStep.formula]
              rw [hlen1, hlast_node]
              cases heq : prev.getD u₀ .bot with
              | var _ => rw [heq] at hm; cases hm
              | bot => rw [heq] at hm; cases hm
              | conj _ _ => rw [heq] at hm; cases hm
              | disj _ _ => rw [heq] at hm; cases hm
              | imp a b =>
                  have h0f : ((nmIPCRun [] acc).getD j₀ (.bot, [])).1 = .imp a b := h0.2.1.trans heq
                  dsimp only [NMIPCStep.node]; rw [h0f]
            · intro θ hθ
              dsimp only [acc', chunk, ipcFregeStepToNM] at hθ
              rw [hlen1, hlast_node] at hθ
              cases heq : prev.getD u₀ .bot with
              | var _ => rw [heq] at hm; cases hm
              | bot => rw [heq] at hm; cases hm
              | conj _ _ => rw [heq] at hm; cases hm
              | disj _ _ => rw [heq] at hm; cases hm
              | imp a b =>
                  have h0f : ((nmIPCRun [] acc).getD j₀ (.bot, [])).1 = .imp a b := h0.2.1.trans heq
                  dsimp only [NMIPCStep.node] at hθ; rw [h0f] at hθ
                  rcases List.mem_append.mp hθ with hL | hR
                  · exact h0.2.2 θ hL
                  · exact h1.2.2 θ hR
      rcases hstep with ⟨hacc', hform', hhyps'⟩
      have hlen' : idxMap'.length = (prev ++ [s.formula prev]).length := by simp [idxMap', hlen]
      have hacc'_lt : acc.length < acc'.length := by simp [acc']; omega
      have hinv' : ∀ i < (prev ++ [s.formula prev]).length,
          idxMap'.getD i 0 < acc'.length ∧
          ((nmIPCRun [] acc').getD (idxMap'.getD i 0) (.bot, [])).1 =
            (prev ++ [s.formula prev]).getD i .bot ∧
          ∀ θ ∈ ((nmIPCRun [] acc').getD (idxMap'.getD i 0) (.bot, [])).2, θ ∈ Γ := by
        intro i hi
        rw [List.length_append, List.length_singleton] at hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · have hidx_eq : idxMap'.getD i 0 = idxMap.getD i 0 := by
            simp only [idxMap', List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen ▸ hlt)]
          have h0 := hinv i hlt
          have hpref : (nmIPCRun [] acc').getD (idxMap.getD i 0) (.bot, []) =
              (nmIPCRun [] acc).getD (idxMap.getD i 0) (.bot, []) := by
            dsimp only [acc']
            rw [nmIPCRun_append, nmIPCRun_getD_prefix _ _ (hlen_acc ▸ h0.1)]
          have hprev_eq : (prev ++ [s.formula prev]).getD i .bot = prev.getD i .bot := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          rw [hidx_eq, hpref, hprev_eq]
          exact ⟨by omega, h0.2.1, h0.2.2⟩
        · have hidx_eq : idxMap'.getD prev.length 0 = acc'.length - 1 := by
            simp only [idxMap', List.getD_eq_getElem?_getD, ← hlen,
              List.getElem?_concat_length, Option.getD_some]
          have hprev_eq : (prev ++ [s.formula prev]).getD prev.length .bot = s.formula prev := by
            simp [List.getD_eq_getElem?_getD]
          rw [hidx_eq, hprev_eq]
          exact ⟨by omega, hform', hhyps'⟩
      have ih := compileIPCFregeToNMRaw_spec Γ ss (prev ++ [s.formula prev]) acc' idxMap'
        hv.2 hacc' hlen' hinv'
      dsimp only [compileIPCFregeToNMRaw]
      change (compileIPCFregeToNMRaw acc' idxMap' ss).1.length ≤ acc'.length + 11 * ss.length ∧
        (acc' ≠ [] → (compileIPCFregeToNMRaw acc' idxMap' ss).1 ≠ []) ∧
        (ss ≠ [] → (compileIPCFregeToNMRaw acc' idxMap' ss).1 ≠ []) ∧
        nmIPCStepsValid [] (compileIPCFregeToNMRaw acc' idxMap' ss).1 = true ∧
        (compileIPCFregeToNMRaw acc' idxMap' ss).2.length =
          (prev ++ [s.formula prev]).length + ss.length ∧
        (ss ≠ [] → (compileIPCFregeToNMRaw acc' idxMap' ss).2.getD
          ((prev ++ [s.formula prev]).length + ss.length - 1) 0 =
            (compileIPCFregeToNMRaw acc' idxMap' ss).1.length - 1) ∧
        (∀ i < (prev ++ [s.formula prev]).length + ss.length,
          (compileIPCFregeToNMRaw acc' idxMap' ss).2.getD i 0 <
            (compileIPCFregeToNMRaw acc' idxMap' ss).1.length ∧
          ((nmIPCRun [] (compileIPCFregeToNMRaw acc' idxMap' ss).1).getD
            ((compileIPCFregeToNMRaw acc' idxMap' ss).2.getD i 0) (.bot, [])).1 =
              (ipcFregeRun (prev ++ [s.formula prev]) ss).getD i .bot ∧
          ∀ θ ∈ ((nmIPCRun [] (compileIPCFregeToNMRaw acc' idxMap' ss).1).getD
            ((compileIPCFregeToNMRaw acc' idxMap' ss).2.getD i 0) (.bot, [])).2, θ ∈ Γ) at ih
      rcases ih with ⟨hlen_ss, hne_acc', _, hv_ss, hlen_map, hlast_map, hinv_ss⟩
      have hacc'_ne : acc' ≠ [] := by
        intro heq; rw [heq] at hacc'_lt; simp at hacc'_lt
      refine ⟨?_, fun _ => hne_acc' hacc'_ne, fun _ => hne_acc' hacc'_ne, hv_ss, ?_, ?_, ?_⟩
      · have hstep_len : acc'.length ≤ acc.length + 11 := by
          dsimp only [acc']; rw [List.length_append]; exact Nat.add_le_add_left hchunk_b.2 _
        change (compileIPCFregeToNMRaw acc' idxMap' ss).1.length ≤ acc.length + 11 * (ss.length + 1)
        omega
      · change (compileIPCFregeToNMRaw acc' idxMap' ss).2.length = prev.length + (ss.length + 1)
        rw [hlen_map, List.length_append, List.length_singleton]; omega
      · intro _
        by_cases hnil : ss = []
        · subst hnil
          dsimp only [compileIPCFregeToNMRaw]
          rw [List.length_cons, List.length_nil, Nat.add_zero, Nat.add_succ_sub_one, Nat.add_zero]
          rw [List.getD_eq_getElem?_getD, ← hlen, List.getElem?_concat_length, Option.getD_some]
        · have hsub := hlast_map hnil
          change (compileIPCFregeToNMRaw acc' idxMap' ss).2.getD (prev.length + (ss.length + 1) - 1) 0 =
            (compileIPCFregeToNMRaw acc' idxMap' ss).1.length - 1
          rw [List.length_append, List.length_singleton] at hsub
          rwa [show prev.length + (ss.length + 1) - 1 = prev.length + 1 + ss.length - 1 by omega]
      · intro i hi
        have hi' : i < (prev ++ [s.formula prev]).length + ss.length := by
          rw [List.length_append, List.length_singleton]; rw [List.length_cons] at hi; omega
        exact hinv_ss i hi'

/-- **Linear Simulation (`IPC-Frege ≤_p NMIPCDAG`):**
every `IPCFrege Γ goal` proof with `t` lines translates into an `NMIPCDAG Γ goal` proof with
at most `11 * t` lines. -/
def ipcFrege_to_nmIPCDAG {Γ : List IPCForm} {goal : IPCForm} (π : IPCFrege Γ goal) :
    NMIPCDAG Γ goal :=
  let res := compileIPCFregeToNMRaw [] [] π.steps
  have hspec := compileIPCFregeToNMRaw_spec Γ π.steps [] [] [] π.valid rfl rfl
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlast_idx := hspec.2.2.2.2.2.1 π.nonempty
  have hlast_info := hspec.2.2.2.2.2.2 (π.steps.length - 1) (by simpa using Nat.sub_lt hpos Nat.one_pos)
  { steps := res.1
    valid := hspec.2.2.2.1
    nonempty := hspec.2.2.1 π.nonempty
    last_form := by
      have heq := hlast_info.2.1
      simp only [List.length_nil, Nat.zero_add] at hlast_idx
      rw [hlast_idx] at heq
      rw [heq, π.last_form]
    last_hyps := by
      intro θ hθ
      have heq := hlast_info.2.2 θ
      simp only [List.length_nil, Nat.zero_add] at hlast_idx
      dsimp only [res] at hθ
      rw [← hlast_idx] at hθ
      exact heq hθ }

/-- Line-count bound for `ipcFrege_to_nmIPCDAG`: `lines ≤ 11 * π.lines`. -/
theorem ipcFrege_to_nmIPCDAG_lines_le {Γ : List IPCForm} {goal : IPCForm} (π : IPCFrege Γ goal) :
    (ipcFrege_to_nmIPCDAG π).lines ≤ 11 * π.lines := by
  have hspec := compileIPCFregeToNMRaw_spec Γ π.steps [] [] [] π.valid rfl rfl
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
  simpa [ipcFrege_to_nmIPCDAG, NMIPCDAG.lines, IPCFrege.lines] using hspec.1

/-! ## Section 5: Extended Intuitionistic Frege (`IPCEF` = `IPC-EF`) and Elimination -/

/-- Acyclic extension definition `atom ↔ rhs` in `IPCEF`. -/
structure IPCExtDef where
  atom : Nat
  rhs : IPCForm
  deriving DecidableEq, Repr

/-- Pair of extension axiom formulas `atom → rhs` and `rhs → atom`. -/
def IPCExtDef.axioms (d : IPCExtDef) : List IPCForm :=
  [.imp (.var d.atom) d.rhs, .imp d.rhs (.var d.atom)]

/-- Sequential acyclicity and freshness validity of a list of `IPCExtDef`s relative to `Γ` and `goal`.
For `defs = prev ++ [d]`, `d.atom` does not appear in `Γ`, `goal`, `d.rhs`, or any definition in `prev`
(checked in reverse/elimination order so the head `d` is fresh for the tail `rest`). -/
def ipcExtDefsValidRev (Γ : List IPCForm) (goal : IPCForm) : List IPCExtDef → Bool
  | [] => true
  | d :: rest =>
      decide (d.atom ∉ d.rhs.vars) &&
      decide (d.atom ∉ goal.vars) &&
      !(Γ.any (fun α => decide (d.atom ∈ α.vars))) &&
      !(rest.any (fun e => decide (e.atom = d.atom) || decide (d.atom ∈ e.rhs.vars))) &&
      ipcExtDefsValidRev Γ goal rest

/-- Acyclic Extended Intuitionistic Frege (`IPC-EF`) derivation of `goal` from `Γ`.
Extension definitions are stored in forward introduction order (`defs`), and `defsValid`
checks `ipcExtDefsValidRev Γ goal defs.reverse = true`. -/
structure IPCEF (Γ : List IPCForm) (goal : IPCForm) where
  defs : List IPCExtDef
  defsValid : ipcExtDefsValidRev Γ goal defs.reverse = true
  core : IPCFrege (Γ ++ defs.flatMap IPCExtDef.axioms) goal

/-- Total line count of an `IPCEF` proof (`defs.length + core.lines`). -/
def IPCEF.lines {Γ : List IPCForm} {goal : IPCForm} (π : IPCEF Γ goal) : Nat :=
  π.defs.length + π.core.lines

private def ipcIdSteps (m : Nat) (α : IPCForm) : List IPCFregeStep :=
  [ .ax (.s α (.imp α α) α),
    .ax (.k α (.imp α α)),
    .mp m (m + 1),
    .ax (.k α α),
    .mp (m + 2) (m + 3) ]

private theorem ipcIdSteps_spec (Γ : List IPCForm) (α : IPCForm) :
    ipcFregeStepsValid Γ [] (ipcIdSteps 0 α) = true ∧
    (ipcFregeRun [] (ipcIdSteps 0 α)).getD 4 .bot = .imp α α := by
  dsimp only [ipcIdSteps]
  let fS := IPCAxiom.s α (.imp α α) α
  let fK1 := IPCAxiom.k α (.imp α α)
  let fK2 := IPCAxiom.k α α
  have hv1 : ipcFregeStepsValid Γ [] [.ax fS, .ax fK1, .mp 0 1, .ax fK2, .mp 2 3] = true := by
    simp [ipcFregeStepsValid, IPCFregeStep.isValid, IPCFregeStep.formula, fS, fK1, fK2, IPCAxiom.formula]
  have hf : (ipcFregeRun [] [.ax fS, .ax fK1, .mp 0 1, .ax fK2, .mp 2 3]).getD 4 .bot = .imp α α := by
    simp [ipcFregeRun, IPCFregeStep.formula, fS, fK1, fK2, IPCAxiom.formula]
  exact ⟨hv1, hf⟩

/-- Eliminate a single `IPCFrege` hypothesis `h_id : .imp ψ ψ` by prepending `ipcIdSteps 0 ψ`
and shifting all `.mp` indices by `5`. -/
private def shiftFregeStep (offset : Nat) : IPCFregeStep → IPCFregeStep
  | .hyp α => .hyp α
  | .ax a => .ax a
  | .mp u₀ u₁ => .mp (u₀ + offset) (u₁ + offset)

private theorem shiftFrege_inv (Γ : List IPCForm) (p0 : List IPCForm) :
    ∀ (steps : List IPCFregeStep) (prev : List IPCForm),
      ipcFregeStepsValid Γ prev steps = true →
      ipcFregeStepsValid Γ (p0 ++ prev) (steps.map (shiftFregeStep p0.length)) = true ∧
      ipcFregeRun (p0 ++ prev) (steps.map (shiftFregeStep p0.length)) =
        p0 ++ ipcFregeRun prev steps
  | [], prev, _ => ⟨rfl, rfl⟩
  | s :: ss, prev, hv => by
      rw [ipcFregeStepsValid, Bool.and_eq_true] at hv
      have hval : (shiftFregeStep p0.length s).isValid Γ (p0 ++ prev) = true := by
        cases s with
        | hyp α => exact hv.1
        | ax _ => rfl
        | mp u₀ u₁ =>
            have hs := hv.1
            simp only [IPCFregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            dsimp only [shiftFregeStep, IPCFregeStep.isValid]
            simp only [List.length_append, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            have h0 : (p0 ++ prev).getD (u₀ + p0.length) .bot = prev.getD u₀ .bot := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : p0.length ≤ u₀ + p0.length)]
            have h1 : (p0 ++ prev).getD (u₁ + p0.length) .bot = prev.getD u₁ .bot := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : p0.length ≤ u₁ + p0.length)]
            rw [h0, h1]; exact hs.2
      have hform : (shiftFregeStep p0.length s).formula (p0 ++ prev) = s.formula prev := by
        cases s with
        | hyp _ => rfl
        | ax _ => rfl
        | mp u₀ u₁ =>
            have hs := hv.1
            simp only [IPCFregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            have h0 : (p0 ++ prev).getD (u₀ + p0.length) .bot = prev.getD u₀ .bot := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : p0.length ≤ u₀ + p0.length)]
            dsimp only [shiftFregeStep, IPCFregeStep.formula]; rw [h0]
      have ih := shiftFrege_inv Γ p0 ss (prev ++ [s.formula prev]) hv.2
      have ih1 : ipcFregeStepsValid Γ ((p0 ++ prev) ++ [(shiftFregeStep p0.length s).formula (p0 ++ prev)])
          (ss.map (shiftFregeStep p0.length)) = true := by
        rw [List.append_assoc, hform]; exact ih.1
      have ih2 : ipcFregeRun ((p0 ++ prev) ++ [(shiftFregeStep p0.length s).formula (p0 ++ prev)])
          (ss.map (shiftFregeStep p0.length)) =
          p0 ++ ipcFregeRun (prev ++ [s.formula prev]) ss := by
        rw [List.append_assoc, hform]; exact ih.2
      rw [List.map_cons, ipcFregeStepsValid, hval, Bool.true_and, ipcFregeRun]
      exact ⟨ih1, ih2⟩

/-- Prepend `ipcIdSteps 0 ψ` (`5` lines proving `ψ → ψ`), shift every `.mp` by `+ 5`, and replace every
`.hyp (ψ → ψ)` by `.mp 2 3` (`1` step each, since line `4 = .mp 2 3` proves `ψ → ψ`). -/
private def elimIdHypStep (ψ : IPCForm) : IPCFregeStep → IPCFregeStep
  | .hyp α => if α = .imp ψ ψ then .mp 2 3 else .hyp α
  | .ax a => .ax a
  | .mp u₀ u₁ => .mp (u₀ + 5) (u₁ + 5)

private theorem elimIdHyp_inv (Γ : List IPCForm) (ψ : IPCForm)
    (idRun : List IPCForm) (hidRun : idRun = ipcFregeRun [] (ipcIdSteps 0 ψ)) :
    ∀ (steps : List IPCFregeStep) (prev : List IPCForm),
      ipcFregeStepsValid (.imp ψ ψ :: Γ) prev steps = true →
      ipcFregeStepsValid Γ (idRun ++ prev) (steps.map (elimIdHypStep ψ)) = true ∧
      ipcFregeRun (idRun ++ prev) (steps.map (elimIdHypStep ψ)) =
        idRun ++ ipcFregeRun prev steps := by
  have hid := ipcIdSteps_spec Γ ψ
  have hlen_id : idRun.length = 5 := by rw [hidRun, ipcFregeRun_length]; rfl
  have hid2 : idRun.getD 2 .bot = .imp (.imp ψ (.imp ψ ψ)) (.imp ψ ψ) := by
    rw [hidRun]; simp [ipcIdSteps, ipcFregeRun, IPCFregeStep.formula, IPCAxiom.formula]
  have hid3 : idRun.getD 3 .bot = .imp ψ (.imp ψ ψ) := by
    rw [hidRun]; simp [ipcIdSteps, ipcFregeRun, IPCFregeStep.formula, IPCAxiom.formula]
  intro steps
  induction steps with
  | nil => intro prev _; exact ⟨rfl, rfl⟩
  | cons s ss ih =>
      intro prev hv
      rw [ipcFregeStepsValid, Bool.and_eq_true] at hv
      have hval : (elimIdHypStep ψ s).isValid Γ (idRun ++ prev) = true := by
        cases s with
        | hyp α =>
            dsimp only [elimIdHypStep]
            by_cases heq : α = .imp ψ ψ
            · simp only [heq, ↓reduceIte, IPCFregeStep.isValid, List.length_append, hlen_id,
                Bool.and_eq_true, decide_eq_true_eq]
              have h2 : (idRun ++ prev).getD 2 .bot = .imp (.imp ψ (.imp ψ ψ)) (.imp ψ ψ) := by
                simp only [List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by omega : 2 < idRun.length)]
                exact hid2
              have h3 : (idRun ++ prev).getD 3 .bot = .imp ψ (.imp ψ ψ) := by
                simp only [List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by omega : 3 < idRun.length)]
                exact hid3
              rw [h2, h3]
              exact ⟨⟨by omega, by omega⟩, decide_eq_true rfl⟩
            · simp only [heq, ↓reduceIte, IPCFregeStep.isValid]
              have hm := List.mem_cons.mp (of_decide_eq_true hv.1)
              exact decide_eq_true (hm.resolve_left heq)
        | ax _ => rfl
        | mp u₀ u₁ =>
            have hs := hv.1
            simp only [IPCFregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            dsimp only [elimIdHypStep, IPCFregeStep.isValid]
            simp only [List.length_append, hlen_id, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            have h0 : (idRun ++ prev).getD (u₀ + 5) .bot = prev.getD u₀ .bot := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : idRun.length ≤ u₀ + 5), hlen_id]
            have h1 : (idRun ++ prev).getD (u₁ + 5) .bot = prev.getD u₁ .bot := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : idRun.length ≤ u₁ + 5), hlen_id]
            rw [h0, h1]; exact hs.2
      have hform : (elimIdHypStep ψ s).formula (idRun ++ prev) = s.formula prev := by
        cases s with
        | hyp α =>
            dsimp only [elimIdHypStep]
            by_cases heq : α = .imp ψ ψ
            · simp only [heq, ↓reduceIte, IPCFregeStep.formula]
              have h2 : (idRun ++ prev).getD 2 .bot = .imp (.imp ψ (.imp ψ ψ)) (.imp ψ ψ) := by
                simp only [List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by omega : 2 < idRun.length)]
                exact hid2
              rw [h2]
            · simp only [heq, ↓reduceIte]; rfl
        | ax _ => rfl
        | mp u₀ u₁ =>
            have hs := hv.1
            simp only [IPCFregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            have h0 : (idRun ++ prev).getD (u₀ + 5) .bot = prev.getD u₀ .bot := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : idRun.length ≤ u₀ + 5), hlen_id]
            dsimp only [elimIdHypStep, IPCFregeStep.formula]; rw [h0]
      have ih_rec := ih (prev ++ [s.formula prev]) hv.2
      have ih1 : ipcFregeStepsValid Γ ((idRun ++ prev) ++ [(elimIdHypStep ψ s).formula (idRun ++ prev)])
          (ss.map (elimIdHypStep ψ)) = true := by
        rw [List.append_assoc, hform]; exact ih_rec.1
      have ih2 : ipcFregeRun ((idRun ++ prev) ++ [(elimIdHypStep ψ s).formula (idRun ++ prev)])
          (ss.map (elimIdHypStep ψ)) =
          idRun ++ ipcFregeRun (prev ++ [s.formula prev]) ss := by
        rw [List.append_assoc, hform]; exact ih_rec.2
      rw [List.map_cons, ipcFregeStepsValid, hval, Bool.true_and, ipcFregeRun]
      exact ⟨ih1, ih2⟩

private def dischargeIdHyp {Γ : List IPCForm} {ψ goal : IPCForm}
    (π : IPCFrege (.imp ψ ψ :: Γ) goal) : IPCFrege Γ goal :=
  let idSt := ipcIdSteps 0 ψ
  let idRun := ipcFregeRun [] idSt
  have hid := ipcIdSteps_spec Γ ψ
  have hsh := elimIdHyp_inv Γ ψ idRun rfl π.steps [] π.valid
  { steps := idSt ++ π.steps.map (elimIdHypStep ψ)
    valid := by
      rw [ipcFregeStepsValid_append, hid.1, Bool.true_and]
      exact hsh.1
    nonempty := by intro he; simp [idSt, ipcIdSteps] at he
    last_form := by
      have hlen_id : idRun.length = 5 := by simp [idRun, ipcFregeRun_length, idSt, ipcIdSteps]
      have hrun : ipcFregeRun [] (idSt ++ π.steps.map (elimIdHypStep ψ)) =
          idRun ++ ipcFregeRun [] π.steps := by
        rw [ipcFregeRun_append]; exact hsh.2
      have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
      have hidx : (idSt ++ π.steps.map (elimIdHypStep ψ)).length - 1 = 5 + (π.steps.length - 1) := by
        have hlen_st : idSt.length = 5 := rfl
        rw [List.length_append, hlen_st, List.length_map]; omega
      rw [hrun, hidx, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega : idRun.length ≤ 5 + (π.steps.length - 1)),
        hlen_id, Nat.add_sub_cancel_left]
      exact π.last_form }

private theorem dischargeIdHyp_lines {Γ : List IPCForm} {ψ goal : IPCForm}
    (π : IPCFrege (.imp ψ ψ :: Γ) goal) :
    (dischargeIdHyp π).lines ≤ π.lines + 5 := by
  simp [dischargeIdHyp, IPCFrege.lines, ipcIdSteps, List.length_map]

private theorem subst_ext_eq_of_fresh (d : IPCExtDef) (σ : Nat → IPCForm)
    (hσ : σ = fun p => if p = d.atom then d.rhs else .var p)
    {φ : IPCForm} (hfresh : d.atom ∉ φ.vars) : φ.subst σ = φ := by
  apply IPCForm.subst_eq_of_vars
  intro p hp
  rw [hσ]
  have hne : p ≠ d.atom := fun h => hfresh (h ▸ hp)
  simp [hne]

private def IPCFrege.castGoal {Γ : List IPCForm} {a b : IPCForm} (h : a = b)
    (π : IPCFrege Γ a) : IPCFrege Γ b := h ▸ π

private theorem IPCFrege.lines_castGoal {Γ : List IPCForm} {a b : IPCForm} (h : a = b)
    (π : IPCFrege Γ a) : (π.castGoal h).lines = π.lines := by
  subst h; rfl

private theorem list_map_eq_self {α : Type*} {f : α → α} :
    ∀ (xs : List α), (∀ x ∈ xs, f x = x) → xs.map f = xs
  | [], _ => rfl
  | x :: xs, h =>
      congrArg₂ List.cons (h x List.mem_cons_self)
        (list_map_eq_self xs (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private def elimOneDefWithBound (d : IPCExtDef) (rest : List IPCExtDef)
    {Γ : List IPCForm} {goal : IPCForm}
    (hv : ipcExtDefsValidRev Γ goal (d :: rest) = true)
    (π : IPCFrege (Γ ++ (d :: rest).reverse.flatMap IPCExtDef.axioms) goal) :
    { q : IPCFrege (Γ ++ rest.reverse.flatMap IPCExtDef.axioms) goal // q.lines ≤ π.lines + 5 } := by
  simp only [ipcExtDefsValidRev, Bool.and_eq_true, Bool.not_eq_true',
    List.any_eq_false, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨hdrhs, hdgoal⟩, hdΓ⟩, hdrest⟩, _⟩
  let σ : Nat → IPCForm := fun p => if p = d.atom then d.rhs else .var p
  have hd_rhs : d.rhs.subst σ = d.rhs :=
    subst_ext_eq_of_fresh d σ rfl (by simpa using hdrhs)
  have hd_goal : goal.subst σ = goal :=
    subst_ext_eq_of_fresh d σ rfl (by simpa using hdgoal)
  have hd_Γ : Γ.map (IPCForm.subst σ) = Γ := by
    apply list_map_eq_self
    intro α hα
    exact subst_ext_eq_of_fresh d σ rfl (fun hm => hdΓ α hα hm)
  have hd_rest : (rest.reverse.flatMap IPCExtDef.axioms).map (IPCForm.subst σ) =
      rest.reverse.flatMap IPCExtDef.axioms := by
    apply list_map_eq_self
    intro θ hθ
    rw [List.mem_flatMap] at hθ
    obtain ⟨e, he_rev, hθ_ax⟩ := hθ
    have he : e ∈ rest := List.mem_reverse.mp he_rev
    have hfalse := hdrest e he
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hfalse
    have hne_atom : e.atom ≠ d.atom := hfalse.1
    have hnot_rhs : d.atom ∉ e.rhs.vars := hfalse.2
    rcases List.mem_cons.mp hθ_ax with rfl | hθ_bwd
    · dsimp only [IPCForm.subst]
      rw [show σ e.atom = .var e.atom by simp [σ, hne_atom],
        subst_ext_eq_of_fresh d σ rfl hnot_rhs]
    · obtain rfl := List.mem_singleton.mp hθ_bwd
      dsimp only [IPCForm.subst]
      rw [show σ e.atom = .var e.atom by simp [σ, hne_atom],
        subst_ext_eq_of_fresh d σ rfl hnot_rhs]
  let πσ := π.subst σ
  have hctx_eq : ((Γ ++ (d :: rest).reverse.flatMap IPCExtDef.axioms).map (IPCForm.subst σ)) =
      Γ ++ (rest.reverse.flatMap IPCExtDef.axioms) ++ [.imp d.rhs d.rhs, .imp d.rhs d.rhs] := by
    simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_append, List.map_cons, List.map_nil, hd_Γ, hd_rest,
      IPCExtDef.axioms, IPCForm.subst, σ, ↓reduceIte, hd_rhs, List.append_assoc]
  let π1 : IPCFrege (.imp d.rhs d.rhs :: (Γ ++ rest.reverse.flatMap IPCExtDef.axioms)) goal :=
    (πσ.weaken (fun α hα => by
      rw [hctx_eq] at hα
      rcases List.mem_append.mp hα with hL | hR
      · exact List.mem_cons_of_mem _ hL
      · rcases List.mem_cons.mp hR with rfl | hR2
        · exact List.mem_cons_self
        · rw [List.mem_singleton.mp hR2]; exact List.mem_cons_self)).castGoal hd_goal
  refine ⟨dischargeIdHyp π1, ?_⟩
  have hd := dischargeIdHyp_lines π1
  have h1 : π1.lines = π.lines := by
    dsimp only [π1]
    rw [IPCFrege.lines_castGoal]
    dsimp only [IPCFrege.weaken, IPCFrege.subst, IPCFrege.lines]
    exact List.length_map _
  omega

private def elimRevDefsWithBound :
    ∀ (revDefs : List IPCExtDef) {Γ : List IPCForm} {goal : IPCForm},
      ipcExtDefsValidRev Γ goal revDefs = true →
      (π : IPCFrege (Γ ++ revDefs.reverse.flatMap IPCExtDef.axioms) goal) →
      { q : IPCFrege Γ goal // q.lines ≤ π.lines + 5 * revDefs.length }
  | [], Γ, goal, _, π =>
      ⟨π.weaken (fun α hα => by
          simpa using hα), by
        change π.lines ≤ π.lines + 5 * ([] : List IPCExtDef).length
        omega⟩
  | d :: rest, Γ, goal, hv, π => by
      have hv_rest : ipcExtDefsValidRev Γ goal rest = true :=
        (Bool.and_eq_true _ _ |>.mp hv).2
      let q1 := elimOneDefWithBound d rest hv π
      let q2 := elimRevDefsWithBound rest hv_rest q1.1
      refine ⟨q2.1, ?_⟩
      have h2 := q2.2
      have h1 := q1.2
      rw [List.length_cons]
      omega

private theorem weaken_rev_rev_flatMap (Γ : List IPCForm) (defs : List IPCExtDef) :
    ∀ α ∈ Γ ++ defs.flatMap IPCExtDef.axioms,
      α ∈ Γ ++ defs.reverse.reverse.flatMap IPCExtDef.axioms := by
  intro α hα
  rw [List.reverse_reverse]
  exact hα

/-- **Elimination of Extensions (`IPC-EF` lines → `IPC-Frege` lines):**
every `t`-line `IPCEF Γ goal` proof translates constructively into an `IPCFrege Γ goal` proof
with at most `5 * t` lines (`π.core.lines + 5 * π.defs.length ≤ 5 * π.lines`). -/
def ipcEF_to_ipcFrege {Γ : List IPCForm} {goal : IPCForm} (π : IPCEF Γ goal) :
    IPCFrege Γ goal :=
  (elimRevDefsWithBound π.defs.reverse π.defsValid
    (π.core.weaken (weaken_rev_rev_flatMap Γ π.defs))).1

/-- Line-count bound for `ipcEF_to_ipcFrege`: `lines ≤ 5 * π.lines`. -/
theorem ipcEF_to_ipcFrege_lines_le {Γ : List IPCForm} {goal : IPCForm} (π : IPCEF Γ goal) :
    (ipcEF_to_ipcFrege π).lines ≤ 5 * π.lines := by
  have h := (elimRevDefsWithBound π.defs.reverse π.defsValid
    (π.core.weaken (weaken_rev_rev_flatMap Γ π.defs))).2
  have hlen : π.defs.reverse.length = π.defs.length := List.length_reverse
  have hcore : (π.core.weaken (weaken_rev_rev_flatMap Γ π.defs)).lines = π.core.lines := rfl
  dsimp only [ipcEF_to_ipcFrege, IPCEF.lines]
  omega

/-- Compile any `t`-line `IPCEF Γ goal` proof directly to `NMIPCDAG Γ goal` with `≤ 55 * t` lines. -/
def ipcEF_to_nmIPCDAG {Γ : List IPCForm} {goal : IPCForm} (π : IPCEF Γ goal) :
    NMIPCDAG Γ goal :=
  ipcFrege_to_nmIPCDAG (ipcEF_to_ipcFrege π)

/-- Line-count bound for `ipcEF_to_nmIPCDAG`: `lines ≤ 55 * π.lines`. -/
theorem ipcEF_to_nmIPCDAG_lines_le {Γ : List IPCForm} {goal : IPCForm} (π : IPCEF Γ goal) :
    (ipcEF_to_nmIPCDAG π).lines ≤ 55 * π.lines := by
  have h1 := ipcFrege_to_nmIPCDAG_lines_le (ipcEF_to_ipcFrege π)
  have h2 := ipcEF_to_ipcFrege_lines_le π
  dsimp only [ipcEF_to_nmIPCDAG]
  omega

/-- **Kripke Soundness of `IPCEF` (`IPC-EF`).** -/
theorem ipcEF_sound {Γ : List IPCForm} {goal : IPCForm} (π : IPCEF Γ goal)
    (M : KripkeModel) (w : M.World) (hΓ : ∀ α ∈ Γ, forces M w α) :
    forces M w goal :=
  ipcFrege_sound (ipcEF_to_ipcFrege π) M w hΓ

/-- **Classical Soundness of `IPCEF`.** -/
theorem ipcEF_classical_sound {Γ : List IPCForm} {goal : IPCForm} (π : IPCEF Γ goal)
    (ρ : Nat → Bool) (hΓ : ∀ α ∈ Γ, α.eval ρ = true) : goal.eval ρ = true :=
  ipcFrege_classical_sound (ipcEF_to_ipcFrege π) ρ hΓ

end PNP.IntuitionisticFrege