/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IntuitionisticFregeAndExtCore

/-!
# Classical Propositional Frege (`ClassicalFrege`), Deduction, & Core Combinators

This module defines Hilbert-style classical propositional Frege (`ClassicalFrege` = `IPCAxiom`
plus excluded middle `α ∨ ¬α`), proves its classical soundness, embeds `IPC_→` and `IPC-Frege`,
and builds constructive deduction (`cfDeduction`), cut splicing (`cfCut`), trace embedding
(`cfEmbedAppend`, `cfBuildEnv`), and basic list/conjunction/disjunction combinators with explicit
line-count and formula-size bounds.

## Main Results

1. **Classical Propositional Frege (`ClassicalFrege` = `IPCAxiom` + `LEM`):**
   - `classicalFrege_sound`: classical soundness of `ClassicalFrege`.
   - `ipcFrege_to_classicalFrege` and `ipcImpFrege_to_classicalFrege`: `p`-simulations
     (`IPC_→ ≤_p IPC-Frege ≤_p Classical-Frege`) preserving exact line counts and symbol sizes.

2. **Deduction, Splicing, & Core Combinators:**
   - `cfDeduction`, `cfCut`, `cfEmbedAppend`, `cfBuildEnv`, `cfId`, `cfSyll`, `cfImpConst`,
     `cfLiftImpL`, `cfCurry`, `cfUncurry`, `cfEvalAtTop`, `cfPairImp`, `cfMapConjL`, `cfMapDisjL`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.IntuitionisticFrege

/-! ## Section 1: Classical Frege (`IPCAxiom` + Excluded Middle), Soundness, & Embeddings -/

/-- Axiom schemas for `ClassicalFrege`: all 9 intuitionistic axioms plus excluded middle `α ∨ ¬α`. -/
inductive ClassicalAxiom where
  | ipc (a : IPCAxiom)
  | lem (α : IPCForm)
  deriving DecidableEq, Repr

/-- Formula denoted by a `ClassicalAxiom`. -/
def ClassicalAxiom.formula : ClassicalAxiom → IPCForm
  | .ipc a => a.formula
  | .lem α => .disj α (.imp α .bot)

/-- Every `ClassicalAxiom` is a classical tautology under every Boolean valuation `ρ`. -/
theorem ClassicalAxiom.classical_valid (a : ClassicalAxiom) (ρ : Nat → Bool) :
    a.formula.eval ρ = true := by
  cases a with
  | ipc a =>
      exact (forces_singleton_iff_eval ρ a.formula (KripkeModel.singletonWorld ρ)).mp
        (a.kripke_valid (KripkeModel.singleton ρ) (KripkeModel.singletonWorld ρ))
  | lem α =>
      simp only [ClassicalAxiom.formula, IPCForm.eval]
      cases α.eval ρ <;> rfl

/-- Single line of a `ClassicalFrege` derivation. -/
inductive ClassicalFregeStep where
  | hyp (α : IPCForm)
  | ax (a : ClassicalAxiom)
  | mp (u₀ u₁ : Nat)
  deriving DecidableEq, Repr

/-- Formula derived at a `ClassicalFregeStep` given prior lines `prev`. -/
def ClassicalFregeStep.formula (prev : List IPCForm) : ClassicalFregeStep → IPCForm
  | .hyp α => α
  | .ax a => a.formula
  | .mp u₀ _ =>
      match prev.getD u₀ .bot with
      | .imp _ β => β
      | _ => .bot

/-- Local validity check for a `ClassicalFregeStep` relative to context `Γ` and prior lines `prev`. -/
def ClassicalFregeStep.isValid (Γ : List IPCForm) (prev : List IPCForm) :
    ClassicalFregeStep → Bool
  | .hyp α => decide (α ∈ Γ)
  | .ax _ => true
  | .mp u₀ u₁ =>
      decide (u₀ < prev.length) && decide (u₁ < prev.length) &&
      match prev.getD u₀ .bot with
      | .imp α _ => decide (prev.getD u₁ .bot = α)
      | _ => false

/-- Execute a trace of `ClassicalFregeStep`s starting from `prev`. -/
def cfRun (prev : List IPCForm) : List ClassicalFregeStep → List IPCForm
  | [] => prev
  | s :: ss => cfRun (prev ++ [s.formula prev]) ss

/-- Sequential validity check for a list of `ClassicalFregeStep`s. -/
def cfStepsValid (Γ : List IPCForm) (prev : List IPCForm) : List ClassicalFregeStep → Bool
  | [] => true
  | s :: ss => s.isValid Γ prev && cfStepsValid Γ (prev ++ [s.formula prev]) ss

/-- Length of `cfRun prev ss`. -/
theorem cfRun_length (prev : List IPCForm) (ss : List ClassicalFregeStep) :
    (cfRun prev ss).length = prev.length + ss.length := by
  induction ss generalizing prev with
  | nil => exact (Nat.add_zero _).symm
  | cons s ss ih =>
      rw [cfRun, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- Prefix stability of `cfRun`. -/
theorem cfRun_getD_prefix (prev : List IPCForm) (ss : List ClassicalFregeStep) {k : Nat}
    (hk : k < prev.length) :
    (cfRun prev ss).getD k .bot = prev.getD k .bot := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih =>
      have hk1 : k < (prev ++ [s.formula prev]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [cfRun, ih (prev ++ [s.formula prev]) hk1]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

/-- Append law for `cfRun`. -/
theorem cfRun_append (prev : List IPCForm) (s₁ s₂ : List ClassicalFregeStep) :
    cfRun prev (s₁ ++ s₂) = cfRun (cfRun prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, cfRun, ih]

/-- Append law for `cfStepsValid`. -/
theorem cfStepsValid_append (Γ prev : List IPCForm) (s₁ s₂ : List ClassicalFregeStep) :
    cfStepsValid Γ prev (s₁ ++ s₂) =
      (cfStepsValid Γ prev s₁ && cfStepsValid Γ (cfRun prev s₁) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp only [List.nil_append, cfStepsValid, cfRun, Bool.true_and]
  | cons s ss ih => simp only [List.cons_append, cfStepsValid, cfRun, ih, Bool.and_assoc]

/-- Hilbert-style classical propositional Frege derivation (`Classical-Frege`) of `goal` from `Γ`. -/
structure ClassicalFrege (Γ : List IPCForm) (goal : IPCForm) where
  steps : List ClassicalFregeStep
  valid : cfStepsValid Γ [] steps = true
  nonempty : steps ≠ []
  last_form : (cfRun [] steps).getD (steps.length - 1) .bot = goal

/-- Number of proof lines in a `ClassicalFrege` derivation. -/
def ClassicalFrege.lines {Γ : List IPCForm} {goal : IPCForm} (π : ClassicalFrege Γ goal) : Nat :=
  π.steps.length

/-- Total symbol size of a `ClassicalFrege` derivation. -/
def ClassicalFrege.symbolSize {Γ : List IPCForm} {goal : IPCForm}
    (π : ClassicalFrege Γ goal) : Nat :=
  ((cfRun [] π.steps).map IPCForm.size).sum

/-- Every `ClassicalFrege` proof has positive line count `1 ≤ π.lines`. -/
theorem ClassicalFrege.lines_pos {Γ : List IPCForm} {goal : IPCForm}
    (π : ClassicalFrege Γ goal) : 1 ≤ π.lines :=
  List.length_pos_of_ne_nil π.nonempty

/-- Every `ClassicalFrege` proof satisfies `π.lines ≤ π.symbolSize`. -/
theorem ClassicalFrege.lines_le_symbolSize {Γ : List IPCForm} {goal : IPCForm}
    (π : ClassicalFrege Γ goal) : π.lines ≤ π.symbolSize := by
  have hlen : (cfRun [] π.steps).length = π.steps.length := by
    rw [cfRun_length, List.length_nil, Nat.zero_add]
  have hsum : ∀ xs : List IPCForm, xs.length ≤ (xs.map IPCForm.size).sum := by
    intro xs
    induction xs with
    | nil => exact Nat.le_refl 0
    | cons x xs ih =>
        have hpos := x.size_pos
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        omega
  simpa [ClassicalFrege.lines, ClassicalFrege.symbolSize, hlen] using hsum (cfRun [] π.steps)

/-- Uniform upper bound `π.symbolSize ≤ π.lines * M` from a line-wise formula size bound `M`. -/
theorem ClassicalFrege.symbolSize_le_mul {Γ : List IPCForm} {goal : IPCForm}
    (π : ClassicalFrege Γ goal) (M : Nat)
    (hM : ∀ φ ∈ cfRun [] π.steps, φ.size ≤ M) :
    π.symbolSize ≤ π.lines * M := by
  have hlen : (cfRun [] π.steps).length = π.lines := by
    simp [cfRun_length, ClassicalFrege.lines]
  rw [ClassicalFrege.symbolSize, ← hlen]
  generalize cfRun [] π.steps = xs at hM ⊢
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx := hM x List.mem_cons_self
      have hxs := ih (fun y hy => hM y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega

/-- Cast goal equality on a `ClassicalFrege` derivation preserving `steps`, `lines`, and `symbolSize`. -/
def ClassicalFrege.castGoal {Γ : List IPCForm} {g₁ g₂ : IPCForm} (h : g₁ = g₂)
    (π : ClassicalFrege Γ g₁) : ClassicalFrege Γ g₂ :=
  h ▸ π

/-- Goal-cast leaves line count unchanged. -/
@[simp] theorem ClassicalFrege.lines_castGoal {Γ : List IPCForm} {g₁ g₂ : IPCForm}
    (h : g₁ = g₂) (π : ClassicalFrege Γ g₁) :
    (π.castGoal h).lines = π.lines := by
  subst h; rfl

/-- Goal-cast leaves symbol size unchanged. -/
@[simp] theorem ClassicalFrege.symbolSize_castGoal {Γ : List IPCForm} {g₁ g₂ : IPCForm}
    (h : g₁ = g₂) (π : ClassicalFrege Γ g₁) :
    (π.castGoal h).symbolSize = π.symbolSize := by
  subst h; rfl

/-- Weakening context `Γ ⊆ Γ'` in `ClassicalFrege`, preserving exact trace, `lines`, and `symbolSize`. -/
def ClassicalFrege.weaken {Γ Γ' : List IPCForm} (hsub : ∀ α ∈ Γ, α ∈ Γ') {goal : IPCForm}
    (π : ClassicalFrege Γ goal) : ClassicalFrege Γ' goal where
  steps := π.steps
  valid := by
    have hinv : ∀ ss prev, cfStepsValid Γ prev ss = true →
        cfStepsValid Γ' prev ss = true := by
      intro ss
      induction ss with
      | nil => intro _ h; exact h
      | cons s ss ih =>
          intro prev hv
          rw [cfStepsValid, Bool.and_eq_true] at hv ⊢
          refine ⟨?_, ih _ hv.2⟩
          cases s with
          | hyp α => exact decide_eq_true (hsub α (of_decide_eq_true hv.1))
          | ax _ => exact hv.1
          | mp _ _ => exact hv.1
    exact hinv π.steps [] π.valid
  nonempty := π.nonempty
  last_form := π.last_form

/-- Weakening leaves line count unchanged. -/
@[simp] theorem ClassicalFrege.lines_weaken {Γ Γ' : List IPCForm} (hsub : ∀ α ∈ Γ, α ∈ Γ')
    {goal : IPCForm} (π : ClassicalFrege Γ goal) :
    (π.weaken hsub).lines = π.lines := rfl

/-- Weakening leaves symbol size unchanged. -/
@[simp] theorem ClassicalFrege.symbolSize_weaken {Γ Γ' : List IPCForm} (hsub : ∀ α ∈ Γ, α ∈ Γ')
    {goal : IPCForm} (π : ClassicalFrege Γ goal) :
    (π.weaken hsub).symbolSize = π.symbolSize := rfl

private theorem cfSteps_sound_inv (ρ : Nat → Bool) (Γ : List IPCForm)
    (hΓ : ∀ α ∈ Γ, α.eval ρ = true) (steps : List ClassicalFregeStep) :
    ∀ prev : List IPCForm,
      cfStepsValid Γ prev steps = true →
      (∀ i < prev.length, (prev.getD i .bot).eval ρ = true) →
      ∀ i < (cfRun prev steps).length, ((cfRun prev steps).getD i .bot).eval ρ = true := by
  induction steps with
  | nil => intro prev _ hprev; exact hprev
  | cons s ss ih =>
      intro prev hv hprev
      rw [cfStepsValid, Bool.and_eq_true] at hv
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
        | ax a => exact a.classical_valid ρ
        | mp u₀ u₁ =>
            have hs := hv.1
            simp only [ClassicalFregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            rcases hs with ⟨⟨hu₀, hu₁⟩, hm⟩
            dsimp only [ClassicalFregeStep.formula]
            cases heq : prev.getD u₀ .bot with
            | var _ => rw [heq] at hm; cases hm
            | bot => rw [heq] at hm; cases hm
            | conj _ _ => rw [heq] at hm; cases hm
            | disj _ _ => rw [heq] at hm; cases hm
            | imp α β =>
                rw [heq] at hm
                have hα_eq : prev.getD u₁ .bot = α := of_decide_eq_true hm
                have h0 := hprev u₀ hu₀
                have h1 := hprev u₁ hu₁
                rw [heq] at h0
                rw [hα_eq] at h1
                simp only [IPCForm.eval, Bool.or_eq_true, Bool.not_eq_true'] at h0
                rcases h0 with h0f | h0t
                · rw [h1] at h0f; cases h0f
                · exact h0t

/-- **Classical Soundness of `ClassicalFrege`:** every formula derivable from classically
satisfied assumptions `Γ` evaluates to `true` under `ρ`. -/
theorem classicalFrege_sound {Γ : List IPCForm} {goal : IPCForm} (π : ClassicalFrege Γ goal)
    (ρ : Nat → Bool) (hΓ : ∀ α ∈ Γ, α.eval ρ = true) :
    goal.eval ρ = true := by
  have hall := cfSteps_sound_inv ρ Γ hΓ π.steps [] π.valid
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt : π.steps.length - 1 < (cfRun [] π.steps).length := by
    rw [cfRun_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos Nat.one_pos
  have hlast := hall (π.steps.length - 1) hlt
  rwa [π.last_form] at hlast

/-- Embed an `IPCFregeStep` into `ClassicalFregeStep`. -/
def IPCFregeStep.toClassical : IPCFregeStep → ClassicalFregeStep
  | .hyp α => .hyp α
  | .ax a => .ax (.ipc a)
  | .mp u₀ u₁ => .mp u₀ u₁

private theorem ipcFregeRun_toClassical_inv (Γ : List IPCForm) :
    ∀ (steps : List IPCFregeStep) (prev : List IPCForm),
      ipcFregeStepsValid Γ prev steps = true →
      cfStepsValid Γ prev (steps.map IPCFregeStep.toClassical) = true ∧
      cfRun prev (steps.map IPCFregeStep.toClassical) = ipcFregeRun prev steps
  | [], _, _ => ⟨rfl, rfl⟩
  | s :: ss, prev, hv => by
      rw [ipcFregeStepsValid, Bool.and_eq_true] at hv
      have hval : s.toClassical.isValid Γ prev = true := by
        cases s <;> exact hv.1
      have hform : s.toClassical.formula prev = s.formula prev := by
        cases s with
        | hyp _ => rfl
        | ax _ => rfl
        | mp u₀ u₁ => rfl
      have ih := ipcFregeRun_toClassical_inv Γ ss (prev ++ [s.formula prev]) hv.2
      rw [List.map_cons, cfStepsValid, hval, Bool.true_and, cfRun, hform, ipcFregeRun]
      exact ih

/-- **Polynomial Simulation (`IPC-Frege ≤_p Classical-Frege`):**
every `IPCFrege Γ goal` proof embeds into `ClassicalFrege Γ goal` with identical line count
and identical symbol size. -/
def ipcFrege_to_classicalFrege {Γ : List IPCForm} {goal : IPCForm}
    (π : IPCFrege Γ goal) : ClassicalFrege Γ goal :=
  let h := ipcFregeRun_toClassical_inv Γ π.steps [] π.valid
  { steps := π.steps.map IPCFregeStep.toClassical
    valid := h.1
    nonempty := by intro he; exact π.nonempty (List.map_eq_nil_iff.mp he)
    last_form := by rw [List.length_map, h.2, π.last_form] }

/-- Exact line-count preservation under `ipcFrege_to_classicalFrege`. -/
theorem ipcFrege_to_classicalFrege_lines {Γ : List IPCForm} {goal : IPCForm}
    (π : IPCFrege Γ goal) :
    (ipcFrege_to_classicalFrege π).lines = π.lines := by
  simp [ipcFrege_to_classicalFrege, ClassicalFrege.lines, IPCFrege.lines]

/-- Exact symbol-size preservation under `ipcFrege_to_classicalFrege`. -/
theorem ipcFrege_to_classicalFrege_symbolSize {Γ : List IPCForm} {goal : IPCForm}
    (π : IPCFrege Γ goal) :
    (ipcFrege_to_classicalFrege π).symbolSize = π.symbolSize := by
  have h := ipcFregeRun_toClassical_inv Γ π.steps [] π.valid
  simp [ClassicalFrege.symbolSize, IPCFrege.symbolSize, ipcFrege_to_classicalFrege, h.2]

/-- **Polynomial Simulation (`IPC_→ ≤_p Classical-Frege`):**
every `IPCImpFrege Γ goal` derivation embeds into `ClassicalFrege` with identical line count. -/
def ipcImpFrege_to_classicalFrege {Γ : List ImpForm} {goal : ImpForm}
    (π : IPCImpFrege Γ goal) : ClassicalFrege (Γ.map ImpForm.toIPCForm) goal.toIPCForm :=
  ipcFrege_to_classicalFrege (ipcImpFrege_to_ipcFrege π)

/-- Exact line-count preservation under `ipcImpFrege_to_classicalFrege`. -/
theorem ipcImpFrege_to_classicalFrege_lines {Γ : List ImpForm} {goal : ImpForm}
    (π : IPCImpFrege Γ goal) :
    (ipcImpFrege_to_classicalFrege π).lines = π.lines := by
  simp [ipcImpFrege_to_classicalFrege, ipcFrege_to_classicalFrege_lines,
    ipcImpFrege_to_ipcFrege, IPCFrege.lines, IPCImpFrege.lines]

/-! ## Section 2: `ClassicalFrege` Combinators, Deduction, & Cut Splicing -/

/-- Shift antecedent line indices of a `ClassicalFregeStep` by `offset`. -/
def shiftCFStep (offset : Nat) : ClassicalFregeStep → ClassicalFregeStep
  | .hyp α => .hyp α
  | .ax a => .ax a
  | .mp u₀ u₁ => .mp (u₀ + offset) (u₁ + offset)

/-- Validity and trace-preservation invariant for `shiftCFStep`. -/
theorem shiftCF_inv (Γ : List IPCForm) (p0 : List IPCForm) :
    ∀ (steps : List ClassicalFregeStep) (prev : List IPCForm),
      cfStepsValid Γ prev steps = true →
      cfStepsValid Γ (p0 ++ prev) (steps.map (shiftCFStep p0.length)) = true ∧
      cfRun (p0 ++ prev) (steps.map (shiftCFStep p0.length)) = p0 ++ cfRun prev steps
  | [], prev, _ => ⟨rfl, rfl⟩
  | s :: ss, prev, hv => by
      rw [cfStepsValid, Bool.and_eq_true] at hv
      have hval : (shiftCFStep p0.length s).isValid Γ (p0 ++ prev) = true := by
        cases s with
        | hyp α => exact hv.1
        | ax _ => rfl
        | mp u₀ u₁ =>
            have hs := hv.1
            simp only [ClassicalFregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            dsimp only [shiftCFStep, ClassicalFregeStep.isValid]
            simp only [List.length_append, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            have h0 : (p0 ++ prev).getD (u₀ + p0.length) .bot = prev.getD u₀ .bot := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : p0.length ≤ u₀ + p0.length)]
            have h1 : (p0 ++ prev).getD (u₁ + p0.length) .bot = prev.getD u₁ .bot := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : p0.length ≤ u₁ + p0.length)]
            rw [h0, h1]; exact hs.2
      have hform : (shiftCFStep p0.length s).formula (p0 ++ prev) = s.formula prev := by
        cases s with
        | hyp _ => rfl
        | ax _ => rfl
        | mp u₀ u₁ =>
            have hs := hv.1
            simp only [ClassicalFregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            have h0 : (p0 ++ prev).getD (u₀ + p0.length) .bot = prev.getD u₀ .bot := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : p0.length ≤ u₀ + p0.length)]
            dsimp only [shiftCFStep, ClassicalFregeStep.formula]; rw [h0]
      have ih := shiftCF_inv Γ p0 ss (prev ++ [s.formula prev]) hv.2
      have ih1 : cfStepsValid Γ
          ((p0 ++ prev) ++ [(shiftCFStep p0.length s).formula (p0 ++ prev)])
          (ss.map (shiftCFStep p0.length)) = true := by
        rw [List.append_assoc, hform]; exact ih.1
      have ih2 : cfRun ((p0 ++ prev) ++ [(shiftCFStep p0.length s).formula (p0 ++ prev)])
          (ss.map (shiftCFStep p0.length)) =
          p0 ++ cfRun (prev ++ [s.formula prev]) ss := by
        rw [List.append_assoc, hform]; exact ih.2
      rw [List.map_cons, cfStepsValid, hval, Bool.true_and, cfRun]
      exact ⟨ih1, ih2⟩

/-- One-line axiom derivation in `ClassicalFrege`. -/
def cfAxiom (Γ : List IPCForm) (a : ClassicalAxiom) : ClassicalFrege Γ a.formula where
  steps := [.ax a]
  valid := rfl
  nonempty := by intro h; cases h
  last_form := rfl

/-- One-line hypothesis derivation in `ClassicalFrege`. -/
def cfHyp {Γ : List IPCForm} {α : IPCForm} (h : α ∈ Γ) : ClassicalFrege Γ α where
  steps := [.hyp α]
  valid := by simp [cfStepsValid, ClassicalFregeStep.isValid, h]
  nonempty := by intro h'; cases h'
  last_form := rfl

/-- Modus ponens combinator in `ClassicalFrege`: concatenates `p1` (`α → β`) and `p2` (`α`)
and applies `.mp`, preserving `lines = p1.lines + p2.lines + 1`. -/
def cfMP {Γ : List IPCForm} {α β : IPCForm}
    (p1 : ClassicalFrege Γ (.imp α β)) (p2 : ClassicalFrege Γ α) : ClassicalFrege Γ β :=
  let n₁ := p1.steps.length
  let n₂ := p2.steps.length
  let shifted := p2.steps.map (shiftCFStep n₁)
  let tail : ClassicalFregeStep := .mp (n₁ - 1) (n₁ + n₂ - 1)
  have hpos1 : 0 < n₁ := List.length_pos_of_ne_nil p1.nonempty
  have hpos2 : 0 < n₂ := List.length_pos_of_ne_nil p2.nonempty
  have hrun1_len : (cfRun [] p1.steps).length = n₁ := by
    rw [cfRun_length, List.length_nil, Nat.zero_add]
  have hsh := shiftCF_inv Γ (cfRun [] p1.steps) p2.steps [] p2.valid
  have hsh_len : (cfRun [] p1.steps).length = n₁ := hrun1_len
  have hrun12 : cfRun [] (p1.steps ++ shifted) = cfRun [] p1.steps ++ cfRun [] p2.steps := by
    rw [cfRun_append]
    simpa [shifted, hsh_len] using hsh.2
  have hrun12_len : (cfRun [] (p1.steps ++ shifted)).length = n₁ + n₂ := by
    rw [hrun12, List.length_append, hrun1_len, cfRun_length, List.length_nil, Nat.zero_add]
  have hf1 : (cfRun [] (p1.steps ++ shifted)).getD (n₁ - 1) .bot = .imp α β := by
    rw [hrun12, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [hrun1_len]; omega),
      ← List.getD_eq_getElem?_getD]
    exact p1.last_form
  have hf2 : (cfRun [] (p1.steps ++ shifted)).getD (n₁ + n₂ - 1) .bot = α := by
    have hrun2_len : (cfRun [] p2.steps).length = n₂ := by
      rw [cfRun_length, List.length_nil, Nat.zero_add]
    rw [hrun12, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [hrun1_len]; omega),
      hrun1_len, show n₁ + n₂ - 1 - n₁ = n₂ - 1 from by omega,
      ← List.getD_eq_getElem?_getD]
    exact p2.last_form
  { steps := p1.steps ++ shifted ++ [tail]
    valid := by
      rw [cfStepsValid_append, cfStepsValid_append, p1.valid, Bool.true_and]
      have hv2 : cfStepsValid Γ (cfRun [] p1.steps) shifted = true := by
        simpa [shifted, hsh_len] using hsh.1
      rw [hv2, Bool.true_and]
      simp only [cfStepsValid, Bool.and_true, ClassicalFregeStep.isValid, tail,
        hrun12_len, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [hf1, hf2]
      exact decide_eq_true rfl
    nonempty := by intro h; simp at h
    last_form := by
      have hlen : (p1.steps ++ shifted ++ [tail]).length = n₁ + n₂ + 1 := by
        simp only [List.length_append, List.length_singleton, List.length_map, shifted, n₁, n₂]
      rw [hlen, Nat.add_sub_cancel, cfRun_append, cfRun, cfRun,
        List.getD_eq_getElem?_getD, ← hrun12_len, List.getElem?_concat_length,
        Option.getD_some]
      dsimp only [tail, ClassicalFregeStep.formula]
      rw [hf1] }

/-- Exact line-count law for `cfMP`. -/
@[simp] theorem cfMP_lines {Γ : List IPCForm} {α β : IPCForm}
    (p1 : ClassicalFrege Γ (.imp α β)) (p2 : ClassicalFrege Γ α) :
    (cfMP p1 p2).lines = p1.lines + p2.lines + 1 := by
  simp only [cfMP, ClassicalFrege.lines, List.length_append, List.length_singleton, List.length_map]

/-- Membership characterization of `cfRun [] (cfMP p1 p2).steps`. -/
theorem cfMP_run_mem {Γ : List IPCForm} {α β : IPCForm}
    (p1 : ClassicalFrege Γ (.imp α β)) (p2 : ClassicalFrege Γ α) :
    ∀ φ ∈ cfRun [] (cfMP p1 p2).steps,
      φ ∈ cfRun [] p1.steps ∨ φ ∈ cfRun [] p2.steps ∨ φ = β := by
  intro φ hφ
  dsimp only [cfMP] at hφ
  have hsh := shiftCF_inv Γ (cfRun [] p1.steps) p2.steps [] p2.valid
  have hlen1 : (cfRun [] p1.steps).length = p1.steps.length := by
    rw [cfRun_length, List.length_nil, Nat.zero_add]
  have hrun12 : cfRun [] (p1.steps ++ p2.steps.map (shiftCFStep p1.steps.length)) =
      cfRun [] p1.steps ++ cfRun [] p2.steps := by
    rw [cfRun_append]; simpa [hlen1] using hsh.2
  rw [cfRun_append, cfRun, cfRun, hrun12, List.mem_append, List.mem_append,
    List.mem_singleton] at hφ
  rcases hφ with (h1 | h2) | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · right; right
    rw [h3]
    have hpos1 : 0 < p1.steps.length := List.length_pos_of_ne_nil p1.nonempty
    have hf1 : (cfRun [] p1.steps ++ cfRun [] p2.steps).getD (p1.steps.length - 1) .bot =
        .imp α β := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [hlen1]; omega),
        ← List.getD_eq_getElem?_getD]
      exact p1.last_form
    dsimp only [ClassicalFregeStep.formula]
    rw [hf1]

/-- Identity combinator `α → α` in `ClassicalFrege` (`5` lines). -/
def cfId (Γ : List IPCForm) (α : IPCForm) : ClassicalFrege Γ (.imp α α) :=
  let s1 := cfAxiom Γ (.ipc (.s α (.imp α α) α))
  let k1 := cfAxiom Γ (.ipc (.k α (.imp α α)))
  let k2 := cfAxiom Γ (.ipc (.k α α))
  cfMP (cfMP s1 k1) k2

/-- Exact line count of `cfId`. -/
theorem cfId_lines (Γ : List IPCForm) (α : IPCForm) : (cfId Γ α).lines = 5 := rfl

/-- Formula size bound for `cfId`. -/
theorem cfId_maxSize (Γ : List IPCForm) (α : IPCForm) :
    ∀ φ ∈ cfRun [] (cfId Γ α).steps, φ.size ≤ 9 * α.size + 8 := by
  intro φ hφ
  rcases cfMP_run_mem (cfMP (cfAxiom Γ (.ipc (.s α (.imp α α) α)))
      (cfAxiom Γ (.ipc (.k α (.imp α α))))) (cfAxiom Γ (.ipc (.k α α))) φ hφ with
    h1 | h2 | h3
  · rcases cfMP_run_mem (cfAxiom Γ (.ipc (.s α (.imp α α) α)))
        (cfAxiom Γ (.ipc (.k α (.imp α α)))) φ h1 with h1a | h1b | h1c
    · simp only [cfAxiom, cfRun, List.nil_append, List.mem_singleton, ClassicalFregeStep.formula,
        ClassicalAxiom.formula, IPCAxiom.formula] at h1a
      rw [h1a]; simp [IPCForm.size]; omega
    · simp only [cfAxiom, cfRun, List.nil_append, List.mem_singleton, ClassicalFregeStep.formula,
        ClassicalAxiom.formula, IPCAxiom.formula] at h1b
      rw [h1b]; simp [IPCForm.size]; omega
    · rw [h1c]; simp [IPCForm.size]; omega
  · simp only [cfAxiom, cfRun, List.nil_append, List.mem_singleton, ClassicalFregeStep.formula,
      ClassicalAxiom.formula, IPCAxiom.formula] at h2
    rw [h2]; simp [IPCForm.size]; omega
  · rw [h3]; simp [IPCForm.size]; omega

/-- Syllogism combinator in `ClassicalFrege`: from `α → β` and `β → γ`, derive `α → γ`. -/
def cfSyll {Γ : List IPCForm} {α β γ : IPCForm}
    (p1 : ClassicalFrege Γ (.imp α β)) (p2 : ClassicalFrege Γ (.imp β γ)) :
    ClassicalFrege Γ (.imp α γ) :=
  let s1 := cfAxiom Γ (.ipc (.s α β γ))
  let k1 := cfAxiom Γ (.ipc (.k (.imp β γ) α))
  cfMP (cfMP s1 (cfMP k1 p2)) p1

private def cfDedStep (α : IPCForm) (idxMap : List Nat) (cur : Nat)
    (prev : List IPCForm) : ClassicalFregeStep → List ClassicalFregeStep
  | .hyp β =>
      if β = α then
        [ .ax (.ipc (.s α (.imp α α) α)),
          .ax (.ipc (.k α (.imp α α))),
          .mp cur (cur + 1),
          .ax (.ipc (.k α α)),
          .mp (cur + 2) (cur + 3) ]
      else
        [ .ax (.ipc (.k β α)),
          .hyp β,
          .mp cur (cur + 1) ]
  | .ax a =>
      [ .ax (.ipc (.k a.formula α)),
        .ax a,
        .mp cur (cur + 1) ]
  | .mp u₀ u₁ =>
      let φ := prev.getD u₀ .bot
      match φ with
      | .imp γ δ =>
          [ .ax (.ipc (.s α γ δ)),
            .mp cur (idxMap.getD u₀ 0),
            .mp (cur + 1) (idxMap.getD u₁ 0) ]
      | _ => [ .ax (.ipc (.s α .bot .bot)) ]

private theorem cfDedStep_len (α : IPCForm) (idxMap : List Nat) (cur : Nat)
    (prev : List IPCForm) (s : ClassicalFregeStep) :
    0 < (cfDedStep α idxMap cur prev s).length ∧
    (cfDedStep α idxMap cur prev s).length ≤ 5 := by
  cases s with
  | hyp β =>
      dsimp only [cfDedStep]
      split <;> simp
  | ax _ => simp [cfDedStep]
  | mp u₀ _ =>
      dsimp only [cfDedStep]
      cases prev.getD u₀ .bot <;> simp

private theorem cfDedStep_spec (α : IPCForm) (Γ : List IPCForm) (M : Nat)
    (s : ClassicalFregeStep) (prev : List IPCForm)
    (hs : s.isValid (α :: Γ) prev = true)
    (hprev_M : ∀ θ ∈ prev, θ.size ≤ M)
    (hs_sz : (s.formula prev).size ≤ M)
    (acc : List ClassicalFregeStep) (hacc_v : cfStepsValid Γ [] acc = true)
    (idxMap : List Nat)
    (hidx_spec : ∀ k < prev.length,
      idxMap.getD k 0 < acc.length ∧
      (cfRun [] acc).getD (idxMap.getD k 0) .bot = .imp α (prev.getD k .bot)) :
    let outSteps := cfDedStep α idxMap acc.length prev s
    let acc' := acc ++ outSteps
    cfStepsValid Γ [] acc' = true ∧
    acc'.length - 1 < acc'.length ∧
    (cfRun [] acc').getD (acc'.length - 1) .bot = .imp α (s.formula prev) ∧
    ∀ φ ∈ cfRun (cfRun [] acc) outSteps,
      φ ∈ cfRun [] acc ∨ φ.size ≤ 5 * (α.size + M + 4) := by
  intro outSteps acc'
  let p0 := cfRun [] acc
  have hp0 : p0.length = acc.length := by
    rw [cfRun_length, List.length_nil, Nat.zero_add]
  cases s with
  | hyp β =>
      dsimp only [ClassicalFregeStep.isValid] at hs
      have hmem := List.mem_cons.mp (of_decide_eq_true hs)
      by_cases heq : β = α
      · have hout : outSteps =
            [ .ax (.ipc (.s α (.imp α α) α)),
              .ax (.ipc (.k α (.imp α α))),
              .mp acc.length (acc.length + 1),
              .ax (.ipc (.k α α)),
              .mp (acc.length + 2) (acc.length + 3) ] := by
          simp [outSteps, cfDedStep, heq]
        have hα_sz : α.size ≤ M := by
          simpa [ClassicalFregeStep.formula, heq] using hs_sz
        let fS := IPCAxiom.s α (.imp α α) α
        let fK1 := IPCAxiom.k α (.imp α α)
        let fK2 := IPCAxiom.k α α
        let c := acc.length
        let s0 : ClassicalFregeStep := .ax (.ipc fS)
        let s1 : ClassicalFregeStep := .ax (.ipc fK1)
        let s2 : ClassicalFregeStep := .mp c (c + 1)
        let s3 : ClassicalFregeStep := .ax (.ipc fK2)
        let s4 : ClassicalFregeStep := .mp (c + 2) (c + 3)
        let p1 := p0 ++ [s0.formula p0]
        let p2 := p1 ++ [s1.formula p1]
        let p3 := p2 ++ [s2.formula p2]
        let p4 := p3 ++ [s3.formula p3]
        let p5 := p4 ++ [s4.formula p4]
        have hp1 : p1.length = c + 1 := by simp [p1, hp0, c]
        have hp2 : p2.length = c + 2 := by simp [p2, hp1]
        have hp3 : p3.length = c + 3 := by simp [p3, hp2]
        have hp4 : p4.length = c + 4 := by simp [p4, hp3]
        have hg20 : p2.getD c .bot = fS.formula := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (hp1 ▸ Nat.lt_succ_self _),
            List.getElem?_append_right (hp0 ▸ Nat.le_refl _), hp0, Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]; rfl
        have hg21 : p2.getD (c + 1) .bot = fK1.formula := by
          simp [p2, List.getD_eq_getElem?_getD, hp1, s1, ClassicalFregeStep.formula,
            ClassicalAxiom.formula]
        have hv2 : s2.isValid Γ p2 = true := by
          dsimp only [s2, ClassicalFregeStep.isValid]
          rw [hp2, hg20, hg21]
          simp [fS, fK1, IPCAxiom.formula]
        have hf2 : s2.formula p2 = .imp (.imp α (.imp α α)) (.imp α α) := by
          dsimp only [s2, ClassicalFregeStep.formula]
          rw [hg20]; rfl
        have hg42 : p4.getD (c + 2) .bot = .imp (.imp α (.imp α α)) (.imp α α) := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (hp3 ▸ Nat.lt_succ_self _),
            List.getElem?_append_right (hp2 ▸ Nat.le_refl _), hp2, Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some, hf2]
        have hg43 : p4.getD (c + 3) .bot = fK2.formula := by
          simp [p4, List.getD_eq_getElem?_getD, hp3, s3, ClassicalFregeStep.formula,
            ClassicalAxiom.formula]
        have hv4 : s4.isValid Γ p4 = true := by
          have hc2 : c + 2 < p4.length := by rw [hp4]; omega
          have hc3 : c + 3 < p4.length := by rw [hp4]; omega
          dsimp only [s4, ClassicalFregeStep.isValid]
          rw [hg42, hg43]
          simp [hc2, hc3, fK2, IPCAxiom.formula]
        have hf4 : s4.formula p4 = .imp α α := by
          simp only [s4, ClassicalFregeStep.formula, hg42]
        have hvalid_out : cfStepsValid Γ p0 [s0, s1, s2, s3, s4] = true := by
          simp only [cfStepsValid, Bool.and_eq_true, Bool.and_true]
          exact ⟨rfl, rfl, hv2, rfl, hv4⟩
        have hrun_out : cfRun p0 [s0, s1, s2, s3, s4] = p5 := by
          simp [cfRun, p1, p2, p3, p4, p5]
        have hacc'_eq : acc' = acc ++ [s0, s1, s2, s3, s4] := by
          dsimp only [acc']; rw [hout]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hacc'_eq, cfStepsValid_append, hacc_v, Bool.true_and]
          exact hvalid_out
        · rw [hacc'_eq]; simp [c]
        · rw [hacc'_eq, cfRun_append, show cfRun [] acc = p0 from rfl, hrun_out,
            show (acc ++ [s0, s1, s2, s3, s4]).length - 1 = c + 4 from by simp [c],
            ClassicalFregeStep.formula, heq]
          simp [p5, List.getD_eq_getElem?_getD, hp4, hf4]
        · intro φ hφ
          rw [hout] at hφ
          change φ ∈ cfRun p0 [s0, s1, s2, s3, s4] at hφ
          rw [hrun_out] at hφ
          simp only [p5, p4, p3, p2, p1, List.mem_append, List.mem_singleton] at hφ
          rcases hφ with ((((h0 | h1) | h2) | h3) | h4) | h5
          · exact Or.inl h0
          · right; rw [h1]; dsimp only [s0, ClassicalFregeStep.formula, ClassicalAxiom.formula, fS,
              IPCAxiom.formula]; simp [IPCForm.size]; omega
          · right; rw [h2]; dsimp only [s1, ClassicalFregeStep.formula, ClassicalAxiom.formula, fK1,
              IPCAxiom.formula]; simp [IPCForm.size]; omega
          · right; rw [h3, hf2]; simp [IPCForm.size]; omega
          · right; rw [h4]; dsimp only [s3, ClassicalFregeStep.formula, ClassicalAxiom.formula, fK2,
              IPCAxiom.formula]; simp [IPCForm.size]; omega
          · right; rw [h5, hf4]; simp [IPCForm.size]; omega
      · have hβΓ : β ∈ Γ := hmem.resolve_left heq
        have hout : outSteps =
            [ .ax (.ipc (.k β α)),
              .hyp β,
              .mp acc.length (acc.length + 1) ] := by
          simp [outSteps, cfDedStep, heq]
        let c := acc.length
        let fK := IPCAxiom.k β α
        let s0 : ClassicalFregeStep := .ax (.ipc fK)
        let s1 : ClassicalFregeStep := .hyp β
        let s2 : ClassicalFregeStep := .mp c (c + 1)
        let p1 := p0 ++ [s0.formula p0]
        let p2 := p1 ++ [s1.formula p1]
        let p3 := p2 ++ [s2.formula p2]
        have hp1 : p1.length = c + 1 := by simp [p1, hp0, c]
        have hp2 : p2.length = c + 2 := by simp [p2, hp1]
        have hg20 : p2.getD c .bot = fK.formula := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (hp1 ▸ Nat.lt_succ_self _),
            List.getElem?_append_right (hp0 ▸ Nat.le_refl _), hp0, Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]; rfl
        have hg21 : p2.getD (c + 1) .bot = β := by
          simp [p2, List.getD_eq_getElem?_getD, hp1, s1, ClassicalFregeStep.formula]
        have hv1 : s1.isValid Γ p1 = true := decide_eq_true hβΓ
        have hv2 : s2.isValid Γ p2 = true := by
          dsimp only [s2, ClassicalFregeStep.isValid]
          rw [hp2, hg20, hg21]; simp [fK, IPCAxiom.formula]
        have hf2 : s2.formula p2 = .imp α β := by
          dsimp only [s2, ClassicalFregeStep.formula]; rw [hg20]; rfl
        have hvalid_out : cfStepsValid Γ p0 [s0, s1, s2] = true := by
          simp only [cfStepsValid, Bool.and_eq_true, Bool.and_true]
          exact ⟨rfl, hv1, hv2⟩
        have hrun_out : cfRun p0 [s0, s1, s2] = p3 := by simp [cfRun, p1, p2, p3]
        have hacc'_eq : acc' = acc ++ [s0, s1, s2] := by
          dsimp only [acc']; rw [hout]
        have hβ_sz : β.size ≤ M := hs_sz
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hacc'_eq, cfStepsValid_append, hacc_v, Bool.true_and]
          exact hvalid_out
        · rw [hacc'_eq]; simp [c]
        · rw [hacc'_eq, cfRun_append, show cfRun [] acc = p0 from rfl, hrun_out,
            show (acc ++ [s0, s1, s2]).length - 1 = c + 2 from by simp [c],
            ClassicalFregeStep.formula]
          simp [p3, List.getD_eq_getElem?_getD, hp2, hf2]
        · intro φ hφ
          rw [hout] at hφ
          change φ ∈ cfRun p0 [s0, s1, s2] at hφ
          rw [hrun_out] at hφ
          simp only [p3, p2, p1, List.mem_append, List.mem_singleton] at hφ
          rcases hφ with ((h0 | h1) | h2) | h3
          · exact Or.inl h0
          · right; rw [h1]; dsimp only [s0, ClassicalFregeStep.formula, ClassicalAxiom.formula, fK,
              IPCAxiom.formula]; simp [IPCForm.size]; omega
          · right; rw [h2]; dsimp only [s1, ClassicalFregeStep.formula]; omega
          · right; rw [h3, hf2]; simp [IPCForm.size]; omega
  | ax a =>
      have hout : outSteps =
          [ .ax (.ipc (.k a.formula α)),
            .ax a,
            .mp acc.length (acc.length + 1) ] := rfl
      let c := acc.length
      let fK := IPCAxiom.k a.formula α
      let s0 : ClassicalFregeStep := .ax (.ipc fK)
      let s1 : ClassicalFregeStep := .ax a
      let s2 : ClassicalFregeStep := .mp c (c + 1)
      let p1 := p0 ++ [s0.formula p0]
      let p2 := p1 ++ [s1.formula p1]
      let p3 := p2 ++ [s2.formula p2]
      have hp1 : p1.length = c + 1 := by simp [p1, hp0, c]
      have hp2 : p2.length = c + 2 := by simp [p2, hp1]
      have hg20 : p2.getD c .bot = fK.formula := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (hp1 ▸ Nat.lt_succ_self _),
          List.getElem?_append_right (hp0 ▸ Nat.le_refl _), hp0, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]; rfl
      have hg21 : p2.getD (c + 1) .bot = a.formula := by
        simp [p2, List.getD_eq_getElem?_getD, hp1, s1, ClassicalFregeStep.formula]
      have hv2 : s2.isValid Γ p2 = true := by
        dsimp only [s2, ClassicalFregeStep.isValid]
        rw [hp2, hg20, hg21]; simp [fK, IPCAxiom.formula]
      have hf2 : s2.formula p2 = .imp α a.formula := by
        dsimp only [s2, ClassicalFregeStep.formula]; rw [hg20]; rfl
      have hvalid_out : cfStepsValid Γ p0 [s0, s1, s2] = true := by
        simp only [cfStepsValid, Bool.and_eq_true, Bool.and_true]; exact ⟨rfl, rfl, hv2⟩
      have hrun_out : cfRun p0 [s0, s1, s2] = p3 := by simp [cfRun, p1, p2, p3]
      have hacc'_eq : acc' = acc ++ [s0, s1, s2] := by
        dsimp only [acc']; rw [hout]
      have ha_sz : a.formula.size ≤ M := by
        simpa [ClassicalFregeStep.formula] using hs_sz
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hacc'_eq, cfStepsValid_append, hacc_v, Bool.true_and]
        exact hvalid_out
      · rw [hacc'_eq]; simp [c]
      · rw [hacc'_eq, cfRun_append, show cfRun [] acc = p0 from rfl, hrun_out,
          show (acc ++ [s0, s1, s2]).length - 1 = c + 2 from by simp [c],
          ClassicalFregeStep.formula]
        simp [p3, List.getD_eq_getElem?_getD, hp2, hf2]
      · intro φ hφ
        rw [hout] at hφ
        change φ ∈ cfRun p0 [s0, s1, s2] at hφ
        rw [hrun_out] at hφ
        simp only [p3, p2, p1, List.mem_append, List.mem_singleton] at hφ
        rcases hφ with ((h0 | h1) | h2) | h3
        · exact Or.inl h0
        · right; rw [h1]
          change (IPCAxiom.k a.formula α).formula.size ≤ 5 * (α.size + M + 4)
          simp only [IPCAxiom.formula, IPCForm.size]; omega
        · right; rw [h2]; dsimp only [s1, ClassicalFregeStep.formula]; exact Nat.le_trans ha_sz (by omega)
        · right; rw [h3, hf2]; simp only [IPCForm.size]; omega
  | mp u₀ u₁ =>
      simp only [ClassicalFregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      rcases hs with ⟨⟨hu₀, hu₁⟩, hm⟩
      obtain ⟨hidx0_lt, hidx0_f⟩ := hidx_spec u₀ hu₀
      obtain ⟨hidx1_lt, hidx1_f⟩ := hidx_spec u₁ hu₁
      have hu0_sz : (prev.getD u₀ .bot).size ≤ M := by
        apply hprev_M
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu₀, Option.getD_some]
        exact List.getElem_mem hu₀
      cases heq : prev.getD u₀ .bot with
      | var _ => rw [heq] at hm; cases hm
      | bot => rw [heq] at hm; cases hm
      | conj _ _ => rw [heq] at hm; cases hm
      | disj _ _ => rw [heq] at hm; cases hm
      | imp γ δ =>
          rw [heq] at hm hidx0_f hu0_sz
          have hu1_eq : prev.getD u₁ .bot = γ := of_decide_eq_true hm
          rw [hu1_eq] at hidx1_f
          have hout : outSteps =
              [ .ax (.ipc (.s α γ δ)),
                .mp acc.length (idxMap.getD u₀ 0),
                .mp (acc.length + 1) (idxMap.getD u₁ 0) ] := by
            dsimp only [outSteps, cfDedStep]
            rw [heq]
          let c := acc.length
          let fS := IPCAxiom.s α γ δ
          let s0 : ClassicalFregeStep := .ax (.ipc fS)
          let s1 : ClassicalFregeStep := .mp c (idxMap.getD u₀ 0)
          let s2 : ClassicalFregeStep := .mp (c + 1) (idxMap.getD u₁ 0)
          let p1 := p0 ++ [s0.formula p0]
          let p2 := p1 ++ [s1.formula p1]
          let p3 := p2 ++ [s2.formula p2]
          have hp1 : p1.length = c + 1 := by simp [p1, hp0, c]
          have hp2 : p2.length = c + 2 := by simp [p2, hp1]
          have hg1_0 : p1.getD c .bot = fS.formula := by
            simp [p1, List.getD_eq_getElem?_getD, hp0, c, s0, ClassicalFregeStep.formula,
              ClassicalAxiom.formula]
          have hg1_u0 : p1.getD (idxMap.getD u₀ 0) .bot = .imp α (.imp γ δ) := by
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_append_left (hp0 ▸ hidx0_lt),
              ← List.getD_eq_getElem?_getD]
            exact hidx0_f
          have hv1 : s1.isValid Γ p1 = true := by
            have hc0 : idxMap.getD u₀ 0 < p1.length := by rw [hp1]; dsimp [c]; omega
            have hc1 : c < p1.length := by rw [hp1]; omega
            dsimp only [s1, ClassicalFregeStep.isValid]
            rw [hg1_0, hg1_u0]
            dsimp only [fS, IPCAxiom.formula]
            rw [Bool.and_eq_true, Bool.and_eq_true,
              decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
            exact ⟨⟨hc1, hc0⟩, rfl⟩
          have hf1 : s1.formula p1 = .imp (.imp α γ) (.imp α δ) := by
            dsimp only [s1, ClassicalFregeStep.formula]; rw [hg1_0]; rfl
          have hg2_1 : p2.getD (c + 1) .bot = .imp (.imp α γ) (.imp α δ) := by
            simp [p2, List.getD_eq_getElem?_getD, hp1, hf1]
          have hg2_u1 : p2.getD (idxMap.getD u₁ 0) .bot = .imp α γ := by
            have hlt1 : idxMap.getD u₁ 0 < p1.length := by rw [hp1]; exact Nat.lt_succ_of_lt hidx1_lt
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_append_left hlt1,
              List.getElem?_append_left (hp0 ▸ hidx1_lt),
              ← List.getD_eq_getElem?_getD]
            exact hidx1_f
          have hv2 : s2.isValid Γ p2 = true := by
            have hc1 : c + 1 < p2.length := by rw [hp2]; omega
            have hcu1 : idxMap.getD u₁ 0 < p2.length := by rw [hp2]; dsimp [c]; omega
            dsimp only [s2, ClassicalFregeStep.isValid]
            rw [hg2_1, hg2_u1, Bool.and_eq_true, Bool.and_eq_true,
              decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
            exact ⟨⟨hc1, hcu1⟩, rfl⟩
          have hf2 : s2.formula p2 = .imp α δ := by
            dsimp only [s2, ClassicalFregeStep.formula]; rw [hg2_1]
          have hform_orig : (ClassicalFregeStep.mp u₀ u₁).formula prev = δ := by
            dsimp only [ClassicalFregeStep.formula]; rw [heq]
          have hδ_sz : δ.size ≤ M := by rwa [hform_orig] at hs_sz
          have hγδ_sz : (γ.imp δ).size = 1 + γ.size + δ.size := rfl
          have hvalid_out : cfStepsValid Γ p0 [s0, s1, s2] = true := by
            simp only [cfStepsValid, Bool.and_eq_true, Bool.and_true]; exact ⟨rfl, hv1, hv2⟩
          have hrun_out : cfRun p0 [s0, s1, s2] = p3 := by simp [cfRun, p1, p2, p3]
          have hacc'_eq : acc' = acc ++ [s0, s1, s2] := by
            dsimp only [acc']; rw [hout]
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hacc'_eq, cfStepsValid_append, hacc_v, Bool.true_and]
            exact hvalid_out
          · rw [hacc'_eq]; simp [c]
          · rw [hacc'_eq, cfRun_append, show cfRun [] acc = p0 from rfl, hrun_out,
              show (acc ++ [s0, s1, s2]).length - 1 = c + 2 from by simp [c],
              hform_orig]
            simp [p3, List.getD_eq_getElem?_getD, hp2, hf2]
          · intro φ hφ
            rw [hout] at hφ
            change φ ∈ cfRun p0 [s0, s1, s2] at hφ
            rw [hrun_out] at hφ
            simp only [p3, p2, p1, List.mem_append, List.mem_singleton] at hφ
            rcases hφ with ((h0 | h1) | h2) | h3
            · exact Or.inl h0
            · right; rw [h1]; dsimp only [s0, ClassicalFregeStep.formula, ClassicalAxiom.formula, fS,
                IPCAxiom.formula]
              simp only [IPCForm.size]
              omega
            · right; rw [h2, hf1]; simp only [IPCForm.size]; omega
            · right; rw [h3, hf2]; simp only [IPCForm.size]; omega

private def compileCFDedAux (α : IPCForm) :
    List ClassicalFregeStep → List IPCForm → List ClassicalFregeStep → List Nat →
    List ClassicalFregeStep × List Nat
  | [], _, acc, idxMap => (acc, idxMap)
  | s :: ss, prev, acc, idxMap =>
      let out := cfDedStep α idxMap acc.length prev s
      let acc' := acc ++ out
      compileCFDedAux α ss (prev ++ [s.formula prev]) acc' (idxMap ++ [acc'.length - 1])

/-- Any in-bounds `getD` access belongs to the list. -/
theorem mem_getD_lt {α : Type} (xs : List α) (k : Nat) (d : α) (hk : k < xs.length) :
    xs.getD k d ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact List.getElem_mem hk

private theorem compileCFDedAux_spec (α : IPCForm) (Γ : List IPCForm) :
    ∀ (steps : List ClassicalFregeStep) (prev : List IPCForm)
      (acc : List ClassicalFregeStep) (idxMap : List Nat) (M : Nat),
      cfStepsValid (α :: Γ) prev steps = true →
      cfStepsValid Γ [] acc = true →
      idxMap.length = prev.length →
      (∀ k < prev.length, idxMap.getD k 0 < acc.length ∧
        (cfRun [] acc).getD (idxMap.getD k 0) .bot = .imp α (prev.getD k .bot)) →
      (∀ φ ∈ cfRun prev steps, φ.size ≤ M) →
      (∀ φ ∈ cfRun [] acc, φ.size ≤ 5 * (α.size + M + 4)) →
      let res := compileCFDedAux α steps prev acc idxMap
      cfStepsValid Γ [] res.1 = true ∧
      res.1.length ≤ acc.length + 5 * steps.length ∧
      res.2.length = (prev ++ steps.map (fun _ => IPCForm.bot)).length ∧
      (∀ k < (cfRun prev steps).length,
        res.2.getD k 0 < res.1.length ∧
        (cfRun [] res.1).getD (res.2.getD k 0) .bot = .imp α ((cfRun prev steps).getD k .bot)) ∧
      (∀ φ ∈ cfRun [] res.1, φ.size ≤ 5 * (α.size + M + 4)) := by
  intro steps
  induction steps with
  | nil =>
      intro prev acc idxMap M _ hacc hlen hidx _ hacc_sz
      dsimp only [compileCFDedAux, List.map_nil, List.append_nil, cfRun]
      refine ⟨hacc, by omega, by simpa using hlen, ?_, hacc_sz⟩
      intro k hk; exact hidx k hk
  | cons s ss ih =>
      intro prev acc idxMap M hv hacc hlen hidx hM hacc_sz
      rw [cfStepsValid, Bool.and_eq_true] at hv
      let out := cfDedStep α idxMap acc.length prev s
      let acc' := acc ++ out
      let prev' := prev ++ [s.formula prev]
      let idxMap' := idxMap ++ [acc'.length - 1]
      have hlen_out := cfDedStep_len α idxMap acc.length prev s
      have hacc'_len : acc'.length = acc.length + out.length := List.length_append
      have hprev_M : ∀ φ ∈ prev, φ.size ≤ M := fun φ hφ => by
        apply hM
        rw [cfRun]
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hφ
        have hk' : k < prev'.length := by simp [prev']; omega
        have hlt : k < (cfRun prev' ss).length := by rw [cfRun_length]; omega
        have hpr := cfRun_getD_prefix prev' ss hk'
        have h2 : prev'.getD k .bot = prev[k] := by
          simp [prev', List.getD_eq_getElem?_getD, List.getElem?_append_left hk,
            List.getElem?_eq_getElem hk]
        have hm := mem_getD_lt (cfRun prev' ss) k .bot hlt
        rwa [hpr, h2] at hm
      have hs_sz : (s.formula prev).size ≤ M := by
        apply hM
        rw [cfRun]
        have hk' : prev.length < prev'.length := by simp [prev']
        have hlt : prev.length < (cfRun prev' ss).length := by rw [cfRun_length]; omega
        have heq := cfRun_getD_prefix prev' ss hk'
        have h2 : prev'.getD prev.length .bot = s.formula prev := by
          simp [prev', List.getD_eq_getElem?_getD]
        have hm := mem_getD_lt (cfRun prev' ss) prev.length .bot hlt
        rwa [heq, h2] at hm
      obtain ⟨hacc'_v, hlast_lt, hlast_f, hmem_out⟩ :=
        cfDedStep_spec α Γ M s prev hv.1 hprev_M hs_sz acc hacc idxMap hidx
      have hacc'_sz : ∀ φ ∈ cfRun [] acc', φ.size ≤ 5 * (α.size + M + 4) := by
        intro φ hφ
        rw [show acc' = acc ++ out from rfl, cfRun_append] at hφ
        rcases hmem_out φ hφ with h1 | h2
        · exact hacc_sz φ h1
        · exact h2
      have hidx' : ∀ k < prev'.length, idxMap'.getD k 0 < acc'.length ∧
          (cfRun [] acc').getD (idxMap'.getD k 0) .bot = .imp α (prev'.getD k .bot) := by
        intro k hk
        rw [List.length_append, List.length_singleton] at hk
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
        · have hidx_k : idxMap'.getD k 0 = idxMap.getD k 0 := by
            simp only [idxMap', List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen ▸ hlt)]
          rw [hidx_k]
          have h0 := hidx k hlt
          have hrun_acc : (cfRun [] acc).length = acc.length := by
            rw [cfRun_length, List.length_nil, Nat.zero_add]
          refine ⟨by omega, ?_⟩
          rw [show acc' = acc ++ out from rfl, cfRun_append,
            cfRun_getD_prefix (cfRun [] acc) out (hrun_acc ▸ h0.1)]
          rw [h0.2]
          simp [prev', List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        · have hidx_k : idxMap'.getD prev.length 0 = acc'.length - 1 := by
            simp [idxMap', List.getD_eq_getElem?_getD, hlen]
          rw [hidx_k]
          refine ⟨hlast_lt, ?_⟩
          rw [hlast_f]
          simp [prev', List.getD_eq_getElem?_getD]
      have ih_res := ih prev' acc' idxMap' M hv.2 hacc'_v (by simp [idxMap', prev', hlen])
        hidx' (by simpa [cfRun, prev'] using hM) hacc'_sz
      have hres_eq : compileCFDedAux α (s :: ss) prev acc idxMap =
          compileCFDedAux α ss prev' acc' idxMap' := rfl
      refine ⟨ih_res.1, ?_, ?_, ih_res.2.2.2.1, ih_res.2.2.2.2⟩
      · have h2 := ih_res.2.1
        have hle_out : out.length ≤ 5 := hlen_out.2
        rw [hres_eq, List.length_cons]
        rw [hacc'_len] at h2
        omega
      · simp [prev', List.map_cons, List.length_append] at ih_res ⊢
        exact ih_res.2.2.1

/-- Constructive single-step Deduction Theorem in `ClassicalFrege`:
turns `p : ClassicalFrege (α :: Γ) goal` into `ClassicalFrege Γ (.imp α goal)` with
`lines ≤ 5 * p.lines` and formula size bound `≤ 5 * (α.size + M + 4)`. -/
def cfDeduction {α : IPCForm} {Γ : List IPCForm} {goal : IPCForm}
    (p : ClassicalFrege (α :: Γ) goal) : ClassicalFrege Γ (.imp α goal) :=
  let res := compileCFDedAux α p.steps [] [] []
  have hspec := compileCFDedAux_spec α Γ p.steps [] [] []
    (cfRun [] p.steps |>.foldl (fun m φ => max m φ.size) 0)
    p.valid rfl rfl (fun _ h => False.elim (Nat.not_lt_zero _ h))
    (fun φ hφ => by
      have hfold : ∀ (init : Nat) (xs : List IPCForm),
          (∀ y ∈ xs, y.size ≤ xs.foldl (fun m z => max m z.size) init) ∧
          init ≤ xs.foldl (fun m z => max m z.size) init := by
        intro init xs
        induction xs generalizing init with
        | nil => simp
        | cons x xs ih =>
            obtain ⟨h1, h2⟩ := ih (max init x.size)
            refine ⟨fun y hy => ?_, Nat.le_trans (Nat.le_max_left _ _) h2⟩
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact Nat.le_trans (Nat.le_max_right _ _) h2
            · exact h1 y hy'
      exact (hfold 0 (cfRun [] p.steps)).1 φ hφ)
    (fun _ h => by cases h)
  { steps := res.1
    valid := hspec.1
    nonempty := by
      have hpos : 0 < p.steps.length := List.length_pos_of_ne_nil p.nonempty
      cases hsteps : p.steps with
      | nil => exact absurd hsteps p.nonempty
      | cons s ss =>
          intro he
          have hlt := (hspec.2.2.2.1 (p.steps.length - 1) (by
            rw [cfRun_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos Nat.one_pos)).1
          have hz : res.1.length = 0 := by rw [he]; rfl
          rw [hz] at hlt
          exact Nat.not_lt_zero _ hlt
    last_form := by
      have hpos : 0 < p.steps.length := List.length_pos_of_ne_nil p.nonempty
      have hlt : p.steps.length - 1 < (cfRun [] p.steps).length := by
        rw [cfRun_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos Nat.one_pos
      have hlast_idx : res.2.getD (p.steps.length - 1) 0 = res.1.length - 1 := by
        clear hspec
        have hgen : ∀ (ss : List ClassicalFregeStep) (prev : List IPCForm)
            (acc : List ClassicalFregeStep) (idxMap : List Nat),
            ss ≠ [] →
            idxMap.length = prev.length →
            (compileCFDedAux α ss prev acc idxMap).2.getD (prev.length + ss.length - 1) 0 =
              (compileCFDedAux α ss prev acc idxMap).1.length - 1 := by
          intro ss
          induction ss with
          | nil => intro _ _ _ hne; exact absurd rfl hne
          | cons s ss ih =>
              intro prev acc idxMap _ hlen
              dsimp only [compileCFDedAux]
              cases ss with
              | nil =>
                  dsimp only [compileCFDedAux]
                  simp [List.getD_eq_getElem?_getD, hlen]
              | cons s2 ss2 =>
                  have h := ih (prev ++ [s.formula prev])
                    (acc ++ cfDedStep α idxMap acc.length prev s)
                    (idxMap ++ [(acc ++ cfDedStep α idxMap acc.length prev s).length - 1])
                    (by intro e; cases e) (by simp [hlen])
                  have hlen_eq : (prev ++ [s.formula prev]).length + (s2 :: ss2).length - 1 =
                      prev.length + (s :: s2 :: ss2).length - 1 := by
                    simp; omega
                  rwa [hlen_eq] at h
        simpa using hgen p.steps [] [] [] p.nonempty rfl
      have hf := (hspec.2.2.2.1 (p.steps.length - 1) hlt).2
      rw [hlast_idx, p.last_form] at hf
      exact hf }

/-- Line-count bound for `cfDeduction`: `lines ≤ 5 * p.lines`. -/
theorem cfDeduction_lines_le {α : IPCForm} {Γ : List IPCForm} {goal : IPCForm}
    (p : ClassicalFrege (α :: Γ) goal) :
    (cfDeduction p).lines ≤ 5 * p.lines := by
  have hspec := compileCFDedAux_spec α Γ p.steps [] [] []
    (cfRun [] p.steps |>.foldl (fun m φ => max m φ.size) 0)
    p.valid rfl rfl (fun _ h => False.elim (Nat.not_lt_zero _ h))
    (fun φ hφ => by
      have hfold : ∀ (init : Nat) (xs : List IPCForm),
          (∀ y ∈ xs, y.size ≤ xs.foldl (fun m z => max m z.size) init) ∧
          init ≤ xs.foldl (fun m z => max m z.size) init := by
        intro init xs
        induction xs generalizing init with
        | nil => simp
        | cons x xs ih =>
            obtain ⟨h1, h2⟩ := ih (max init x.size)
            refine ⟨fun y hy => ?_, Nat.le_trans (Nat.le_max_left _ _) h2⟩
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact Nat.le_trans (Nat.le_max_right _ _) h2
            · exact h1 y hy'
      exact (hfold 0 (cfRun [] p.steps)).1 φ hφ)
    (fun _ h => by cases h)
  simpa [cfDeduction, ClassicalFrege.lines] using hspec.2.1

/-- Max formula size bound for `cfDeduction`. -/
theorem cfDeduction_maxSize {α : IPCForm} {Γ : List IPCForm} {goal : IPCForm}
    (p : ClassicalFrege (α :: Γ) goal) (M : Nat)
    (hM : ∀ φ ∈ cfRun [] p.steps, φ.size ≤ M) :
    ∀ φ ∈ cfRun [] (cfDeduction p).steps, φ.size ≤ 5 * (α.size + M + 4) := by
  let M0 := (cfRun [] p.steps).foldl (fun m φ => max m φ.size) 0
  have hM0_le : M0 ≤ M := by
    have hfold : ∀ (init : Nat) (xs : List IPCForm),
        init ≤ M → (∀ y ∈ xs, y.size ≤ M) →
        xs.foldl (fun m z => max m z.size) init ≤ M := by
      intro init xs hi hxs
      induction xs generalizing init with
      | nil => exact hi
      | cons x xs ih =>
          exact ih (max init x.size) (max_le hi (hxs x List.mem_cons_self))
            (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    exact hfold 0 (cfRun [] p.steps) (Nat.zero_le _) hM
  have hspec := compileCFDedAux_spec α Γ p.steps [] [] [] M0 p.valid rfl rfl
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
    (fun φ hφ => by
      have hfold : ∀ (init : Nat) (xs : List IPCForm),
          (∀ y ∈ xs, y.size ≤ xs.foldl (fun m z => max m z.size) init) ∧
          init ≤ xs.foldl (fun m z => max m z.size) init := by
        intro init xs
        induction xs generalizing init with
        | nil => simp
        | cons x xs ih =>
            obtain ⟨h1, h2⟩ := ih (max init x.size)
            refine ⟨fun y hy => ?_, Nat.le_trans (Nat.le_max_left _ _) h2⟩
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact Nat.le_trans (Nat.le_max_right _ _) h2
            · exact h1 y hy'
      exact (hfold 0 (cfRun [] p.steps)).1 φ hφ)
    (fun _ h => by cases h)
  intro φ hφ
  exact Nat.le_trans (hspec.2.2.2.2 φ hφ) (by omega)

/-- Cut elimination / splicing of one derived lemma `p1 : ClassicalFrege Γ α` into
`p2 : ClassicalFrege (α :: Γ) goal`, with `lines ≤ p1.lines + 5 * p2.lines + 1`. -/
def cfCut {Γ : List IPCForm} {α goal : IPCForm}
    (p1 : ClassicalFrege Γ α) (p2 : ClassicalFrege (α :: Γ) goal) :
    ClassicalFrege Γ goal :=
  cfMP (cfDeduction p2) p1

/-- Line-count bound for `cfCut`. -/
theorem cfCut_lines_le {Γ : List IPCForm} {α goal : IPCForm}
    (p1 : ClassicalFrege Γ α) (p2 : ClassicalFrege (α :: Γ) goal) :
    (cfCut p1 p2).lines ≤ p1.lines + 5 * p2.lines + 1 := by
  have hd := cfDeduction_lines_le p2
  dsimp only [cfCut]; rw [cfMP_lines]; omega

/-- Formula-size bound for `cfCut`. -/
theorem cfCut_maxSize {Γ : List IPCForm} {α goal : IPCForm}
    (p1 : ClassicalFrege Γ α) (p2 : ClassicalFrege (α :: Γ) goal) (M₁ M₂ : Nat)
    (hM₁ : ∀ φ ∈ cfRun [] p1.steps, φ.size ≤ M₁)
    (hM₂ : ∀ φ ∈ cfRun [] p2.steps, φ.size ≤ M₂) :
    ∀ φ ∈ cfRun [] (cfCut p1 p2).steps, φ.size ≤ max M₁ (5 * (α.size + M₂ + 4)) := by
  intro φ hφ
  rcases cfMP_run_mem (cfDeduction p2) p1 φ hφ with h1 | h2 | h3
  · exact Nat.le_trans (cfDeduction_maxSize p2 M₂ hM₂ φ h1) (Nat.le_max_right _ _)
  · exact Nat.le_trans (hM₁ φ h2) (Nat.le_max_left _ _)
  · have hg : goal ∈ cfRun [] p2.steps := by
      have hpos : 0 < p2.steps.length := List.length_pos_of_ne_nil p2.nonempty
      have hlt : p2.steps.length - 1 < (cfRun [] p2.steps).length := by
        rw [cfRun_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos Nat.one_pos
      have hm := mem_getD_lt (cfRun [] p2.steps) (p2.steps.length - 1) .bot hlt
      rwa [p2.last_form] at hm
    rw [h3]
    exact Nat.le_trans (hM₂ goal hg) (by omega)

private def lookupEnv (env : List (IPCForm × Nat)) (α : IPCForm) : Option Nat :=
  match env.find? (fun p => decide (p.1 = α)) with
  | some p => some p.2
  | none => none

private theorem lookupEnv_some_spec {env : List (IPCForm × Nat)} {α : IPCForm} {idx : Nat}
    (h : lookupEnv env α = some idx) : (α, idx) ∈ env := by
  dsimp only [lookupEnv] at h
  cases hf : env.find? (fun p => decide (p.1 = α)) with
  | none => rw [hf] at h; cases h
  | some p =>
      rw [hf] at h
      have hidx : p.2 = idx := Option.some.inj h
      have hmem := List.mem_of_find?_eq_some hf
      have heq : p.1 = α := of_decide_eq_true (by simpa using List.find?_some hf)
      have hp : p = (α, idx) := Prod.ext heq hidx
      rwa [← hp]

private theorem lookupEnv_none_not_mem {env : List (IPCForm × Nat)} {α : IPCForm}
    (h : lookupEnv env α = none) : α ∉ env.map Prod.fst := by
  intro hm
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
  dsimp only [lookupEnv] at h
  have hfind : env.find? (fun q => decide (q.1 = p.1)) = none := by
    cases hf : env.find? (fun q => decide (q.1 = p.1)) with
    | none => rfl
    | some _ => rw [hf] at h; cases h
  have hnot := List.find?_eq_none.mp hfind p hp
  simp at hnot

private def cfEmbedStep (env : List (IPCForm × Nat)) (idxMap : List Nat) (cur : Nat) :
    ClassicalFregeStep → List ClassicalFregeStep
  | .hyp α =>
      match lookupEnv env α with
      | some idx =>
          [ .ax (.ipc (.k α α)),
            .mp cur idx,
            .mp (cur + 1) idx ]
      | none => [.hyp α]
  | .ax a => [.ax a]
  | .mp u₀ u₁ => [.mp (idxMap.getD u₀ 0) (idxMap.getD u₁ 0)]

private theorem cfEmbedStep_len (env : List (IPCForm × Nat)) (idxMap : List Nat) (cur : Nat)
    (s : ClassicalFregeStep) :
    0 < (cfEmbedStep env idxMap cur s).length ∧
    (cfEmbedStep env idxMap cur s).length ≤ 3 := by
  cases s with
  | hyp α =>
      dsimp only [cfEmbedStep]
      cases lookupEnv env α <;> simp
  | ax _ => simp [cfEmbedStep]
  | mp _ _ => simp [cfEmbedStep]

private theorem cfEmbedStep_spec (Γ : List IPCForm) (env : List (IPCForm × Nat))
    (s : ClassicalFregeStep) (prev : List IPCForm)
    (hs : s.isValid (env.map Prod.fst ++ Γ) prev = true)
    (acc : List ClassicalFregeStep) (hacc_v : cfStepsValid Γ [] acc = true)
    (henv : ∀ p ∈ env, p.2 < acc.length ∧ (cfRun [] acc).getD p.2 .bot = p.1)
    (idxMap : List Nat) (_hidx_len : idxMap.length = prev.length)
    (hidx_spec : ∀ k < prev.length,
      idxMap.getD k 0 < acc.length ∧
      (cfRun [] acc).getD (idxMap.getD k 0) .bot = prev.getD k .bot) :
    let out := cfEmbedStep env idxMap acc.length s
    let acc' := acc ++ out
    cfStepsValid Γ [] acc' = true ∧
    (cfRun [] acc').getD (acc'.length - 1) .bot = s.formula prev ∧
    ∀ φ ∈ cfRun (cfRun [] acc) out,
      φ ∈ cfRun [] acc ∨ φ.size ≤ 3 * (s.formula prev).size + 2 := by
  intro out acc'
  let p0 := cfRun [] acc
  have hp0 : p0.length = acc.length := by rw [cfRun_length, List.length_nil, Nat.zero_add]
  cases s with
  | hyp α =>
      cases hl : lookupEnv env α with
      | none =>
          have hmem := List.mem_append.mp (of_decide_eq_true hs)
          have hαΓ : α ∈ Γ := hmem.resolve_left (lookupEnv_none_not_mem hl)
          have hv0 : (ClassicalFregeStep.hyp α).isValid Γ p0 = true := decide_eq_true hαΓ
          have hout : out = [.hyp α] := by simp [out, cfEmbedStep, hl]
          have hacc'_eq : acc' = acc ++ [.hyp α] := by dsimp only [acc']; rw [hout]
          refine ⟨?_, ?_, ?_⟩
          · rw [hacc'_eq, cfStepsValid_append, hacc_v, Bool.true_and]
            simp [cfStepsValid, show (ClassicalFregeStep.hyp α).isValid Γ (cfRun [] acc) = true from hv0]
          · rw [hacc'_eq, cfRun_append, show cfRun [] acc = p0 from rfl, cfRun, cfRun,
              show (acc ++ [ClassicalFregeStep.hyp α]).length - 1 = p0.length from by simp [hp0],
              List.getD_eq_getElem?_getD, List.getElem?_concat_length, Option.getD_some]
            rfl
          · intro φ hφ
            rw [hout] at hφ
            change φ ∈ cfRun p0 [.hyp α] at hφ
            rw [cfRun, cfRun, List.mem_append, List.mem_singleton] at hφ
            rcases hφ with h1 | h2
            · exact Or.inl h1
            · right; rw [h2]; dsimp only [ClassicalFregeStep.formula]; omega
      | some idx =>
          obtain ⟨hidx_lt, hidx_f⟩ := henv (α, idx) (lookupEnv_some_spec hl)
          dsimp only at hidx_lt hidx_f
          have hout : out =
              [ .ax (.ipc (.k α α)),
                .mp acc.length idx,
                .mp (acc.length + 1) idx ] := by
            simp [out, cfEmbedStep, hl]
          let c := acc.length
          let fK := IPCAxiom.k α α
          let s0 : ClassicalFregeStep := .ax (.ipc fK)
          let s1 : ClassicalFregeStep := .mp c idx
          let s2 : ClassicalFregeStep := .mp (c + 1) idx
          let p1 := p0 ++ [s0.formula p0]
          let p2 := p1 ++ [s1.formula p1]
          let p3 := p2 ++ [s2.formula p2]
          have hp1 : p1.length = c + 1 := by simp [p1, hp0, c]
          have hp2 : p2.length = c + 2 := by simp [p2, hp1]
          have hg1_0 : p1.getD c .bot = .imp α (.imp α α) := by
            simp [p1, List.getD_eq_getElem?_getD, hp0, c, s0, ClassicalFregeStep.formula,
              ClassicalAxiom.formula, fK, IPCAxiom.formula]
          have hg1_idx : p1.getD idx .bot = α := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hp0 ▸ hidx_lt),
              ← List.getD_eq_getElem?_getD]
            exact hidx_f
          have hv1 : s1.isValid Γ p1 = true := by
            have hidx_p1 : idx < p1.length := by rw [hp1]; dsimp [c]; omega
            have hc_p1 : c < p1.length := by rw [hp1]; omega
            dsimp only [s1, ClassicalFregeStep.isValid]
            rw [hg1_0, hg1_idx]
            simp [hidx_p1, hc_p1]
          have hf1 : s1.formula p1 = .imp α α := by
            dsimp only [s1, ClassicalFregeStep.formula]; rw [hg1_0]
          have hg2_1 : p2.getD (c + 1) .bot = .imp α α := by
            simp [p2, List.getD_eq_getElem?_getD, hp1, hf1]
          have hg2_idx : p2.getD idx .bot = α := by
            have hlt1 : idx < p1.length := by rw [hp1]; exact Nat.lt_succ_of_lt hidx_lt
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_append_left hlt1,
              List.getElem?_append_left (hp0 ▸ hidx_lt),
              ← List.getD_eq_getElem?_getD]
            exact hidx_f
          have hv2 : s2.isValid Γ p2 = true := by
            have hc1 : c + 1 < p2.length := by rw [hp2]; omega
            have hidx_p2 : idx < p2.length := by rw [hp2]; dsimp [c]; omega
            dsimp only [s2, ClassicalFregeStep.isValid]
            rw [hg2_1, hg2_idx]
            simp [hc1, hidx_p2]
          have hf2 : s2.formula p2 = α := by
            dsimp only [s2, ClassicalFregeStep.formula]; rw [hg2_1]
          have hrun_out : cfRun p0 [s0, s1, s2] = p3 := by simp [cfRun, p1, p2, p3]
          have hacc'_eq : acc' = acc ++ [s0, s1, s2] := by
            dsimp only [acc']; rw [hout]
          refine ⟨?_, ?_, ?_⟩
          · rw [hacc'_eq, cfStepsValid_append, hacc_v, Bool.true_and]
            simp only [cfStepsValid, Bool.and_eq_true, Bool.and_true]; exact ⟨rfl, hv1, hv2⟩
          · rw [hacc'_eq, cfRun_append, show cfRun [] acc = p0 from rfl, hrun_out,
              show (acc ++ [s0, s1, s2]).length - 1 = c + 2 from by simp [c],
              ClassicalFregeStep.formula]
            dsimp only [p3]
            rw [List.getD_eq_getElem?_getD, ← hp2, List.getElem?_concat_length, Option.getD_some, hf2]
          · intro φ hφ
            rw [hout] at hφ
            change φ ∈ cfRun p0 [s0, s1, s2] at hφ
            rw [hrun_out] at hφ
            simp only [p3, p2, p1, List.mem_append, List.mem_singleton] at hφ
            rcases hφ with ((h0 | h1) | h2) | h3
            · exact Or.inl h0
            · right; rw [h1]; dsimp only [s0, ClassicalFregeStep.formula, ClassicalAxiom.formula, fK,
                IPCAxiom.formula, ClassicalFregeStep.formula]; simp [IPCForm.size]; omega
            · right; rw [h2, hf1]; dsimp only [ClassicalFregeStep.formula]; simp [IPCForm.size]; omega
            · right; rw [h3, hf2]; dsimp only [ClassicalFregeStep.formula]; omega
  | ax a =>
      have hout : out = [.ax a] := by simp [out, cfEmbedStep]
      have hacc'_eq : acc' = acc ++ [.ax a] := by dsimp only [acc']; rw [hout]
      refine ⟨?_, ?_, ?_⟩
      · rw [hacc'_eq, cfStepsValid_append, hacc_v, Bool.true_and]
        rfl
      · rw [hacc'_eq, cfRun_append, show cfRun [] acc = p0 from rfl, cfRun, cfRun,
          show (acc ++ [ClassicalFregeStep.ax a]).length - 1 = p0.length from by simp [hp0],
          List.getD_eq_getElem?_getD, List.getElem?_concat_length, Option.getD_some]
        rfl
      · intro φ hφ
        rw [hout] at hφ
        change φ ∈ cfRun p0 [.ax a] at hφ
        rw [cfRun, cfRun, List.mem_append, List.mem_singleton] at hφ
        rcases hφ with h1 | h2
        · exact Or.inl h1
        · right; rw [h2]; dsimp only [ClassicalFregeStep.formula]; omega
  | mp u₀ u₁ =>
      simp only [ClassicalFregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      rcases hs with ⟨⟨hu₀, hu₁⟩, hm⟩
      obtain ⟨hidx0_lt, hidx0_f⟩ := hidx_spec u₀ hu₀
      obtain ⟨hidx1_lt, hidx1_f⟩ := hidx_spec u₁ hu₁
      let s' : ClassicalFregeStep := .mp (idxMap.getD u₀ 0) (idxMap.getD u₁ 0)
      have hout : out = [s'] := by simp [out, cfEmbedStep, s']
      have hacc'_eq : acc' = acc ++ [s'] := by dsimp only [acc']; rw [hout]
      have hv' : s'.isValid Γ p0 = true := by
        dsimp only [s', ClassicalFregeStep.isValid]
        rw [hp0, hidx0_f, hidx1_f]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hidx0_lt, hidx1_lt⟩, hm⟩
      have hf' : s'.formula p0 = (ClassicalFregeStep.mp u₀ u₁).formula prev := by
        dsimp only [s', ClassicalFregeStep.formula]; rw [hidx0_f]
      refine ⟨?_, ?_, ?_⟩
      · rw [hacc'_eq, cfStepsValid_append, hacc_v, Bool.true_and]
        simp [cfStepsValid, show s'.isValid Γ (cfRun [] acc) = true from hv']
      · rw [hacc'_eq, cfRun_append, show cfRun [] acc = p0 from rfl, cfRun, cfRun,
          show (acc ++ [s']).length - 1 = p0.length from by simp [hp0],
          List.getD_eq_getElem?_getD, List.getElem?_concat_length, Option.getD_some, hf']
      · intro φ hφ
        rw [hout] at hφ
        change φ ∈ cfRun p0 [s'] at hφ
        rw [cfRun, cfRun, List.mem_append, List.mem_singleton] at hφ
        rcases hφ with h1 | h2
        · exact Or.inl h1
        · right; rw [h2, hf']; omega

private def cfEmbedAux (env : List (IPCForm × Nat)) :
    List ClassicalFregeStep → List IPCForm → List ClassicalFregeStep → List Nat →
    List ClassicalFregeStep × List Nat
  | [], _, acc, idxMap => (acc, idxMap)
  | s :: ss, prev, acc, idxMap =>
      let out := cfEmbedStep env idxMap acc.length s
      let acc' := acc ++ out
      cfEmbedAux env ss (prev ++ [s.formula prev]) acc' (idxMap ++ [acc'.length - 1])

private theorem cfEmbedAux_spec (Γ : List IPCForm) (env : List (IPCForm × Nat)) :
    ∀ (steps : List ClassicalFregeStep) (prev : List IPCForm)
      (acc : List ClassicalFregeStep) (idxMap : List Nat) (M : Nat),
      cfStepsValid (env.map Prod.fst ++ Γ) prev steps = true →
      cfStepsValid Γ [] acc = true →
      (∀ p ∈ env, p.2 < acc.length ∧ (cfRun [] acc).getD p.2 .bot = p.1) →
      idxMap.length = prev.length →
      (∀ k < prev.length, idxMap.getD k 0 < acc.length ∧
        (cfRun [] acc).getD (idxMap.getD k 0) .bot = prev.getD k .bot) →
      (∀ φ ∈ cfRun prev steps, φ.size ≤ M) →
      (∀ φ ∈ cfRun [] acc, φ.size ≤ 3 * M + 2) →
      let res := cfEmbedAux env steps prev acc idxMap
      cfStepsValid Γ [] res.1 = true ∧
      res.1.length ≤ acc.length + 3 * steps.length ∧
      (∀ k < (cfRun prev steps).length,
        res.2.getD k 0 < res.1.length ∧
        (cfRun [] res.1).getD (res.2.getD k 0) .bot = (cfRun prev steps).getD k .bot) ∧
      (∀ φ ∈ cfRun [] res.1, φ.size ≤ 3 * M + 2) := by
  intro steps
  induction steps with
  | nil =>
      intro prev acc idxMap M _ hacc _ hlen hidx _ hacc_sz
      dsimp only [cfEmbedAux, cfRun]
      exact ⟨hacc, by omega, hidx, hacc_sz⟩
  | cons s ss ih =>
      intro prev acc idxMap M hv hacc henv hlen hidx hM hacc_sz
      rw [cfStepsValid, Bool.and_eq_true] at hv
      obtain ⟨hacc'_v, hlast_f, hmem_out⟩ :=
        cfEmbedStep_spec Γ env s prev hv.1 acc hacc henv idxMap hlen hidx
      let out := cfEmbedStep env idxMap acc.length s
      let acc' := acc ++ out
      let prev' := prev ++ [s.formula prev]
      let idxMap' := idxMap ++ [acc'.length - 1]
      have hlen_out := cfEmbedStep_len env idxMap acc.length s
      have hacc'_len : acc'.length = acc.length + out.length := List.length_append
      have hs_sz : (s.formula prev).size ≤ M := by
        apply hM
        rw [cfRun]
        have hk' : prev.length < prev'.length := by simp [prev']
        have hlt : prev.length < (cfRun prev' ss).length := by rw [cfRun_length]; omega
        have heq := cfRun_getD_prefix prev' ss hk'
        have h2 : prev'.getD prev.length .bot = s.formula prev := by
          simp [prev', List.getD_eq_getElem?_getD]
        have hm := mem_getD_lt (cfRun prev' ss) prev.length .bot hlt
        rwa [heq, h2] at hm
      have henv' : ∀ p ∈ env, p.2 < acc'.length ∧ (cfRun [] acc').getD p.2 .bot = p.1 := by
        intro p hp
        obtain ⟨h1, h2⟩ := henv p hp
        have hlen_run : (cfRun [] acc).length = acc.length := by
          rw [cfRun_length, List.length_nil, Nat.zero_add]
        refine ⟨by omega, ?_⟩
        rw [show acc' = acc ++ out from rfl, cfRun_append,
          cfRun_getD_prefix (cfRun [] acc) out (hlen_run ▸ h1)]
        exact h2
      have hidx' : ∀ k < prev'.length, idxMap'.getD k 0 < acc'.length ∧
          (cfRun [] acc').getD (idxMap'.getD k 0) .bot = prev'.getD k .bot := by
        intro k hk
        rw [List.length_append, List.length_singleton] at hk
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
        · have hidx_k : idxMap'.getD k 0 = idxMap.getD k 0 := by
            simp only [idxMap', List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen ▸ hlt)]
          rw [hidx_k]
          have h0 := hidx k hlt
          have hrun_acc : (cfRun [] acc).length = acc.length := by
            rw [cfRun_length, List.length_nil, Nat.zero_add]
          refine ⟨by omega, ?_⟩
          rw [show acc' = acc ++ out from rfl, cfRun_append,
            cfRun_getD_prefix (cfRun [] acc) out (hrun_acc ▸ h0.1), h0.2]
          simp [prev', List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        · have hidx_k : idxMap'.getD prev.length 0 = acc'.length - 1 := by
            simp [idxMap', List.getD_eq_getElem?_getD, hlen]
          rw [hidx_k]
          have hpos_out : 0 < out.length := hlen_out.1
          refine ⟨by rw [hacc'_len]; omega, ?_⟩
          rw [hlast_f]
          simp [prev', List.getD_eq_getElem?_getD]
      have hacc'_sz : ∀ φ ∈ cfRun [] acc', φ.size ≤ 3 * M + 2 := by
        intro φ hφ
        rw [show acc' = acc ++ out from rfl, cfRun_append] at hφ
        rcases hmem_out φ hφ with h1 | h2
        · exact hacc_sz φ h1
        · exact Nat.le_trans h2 (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hs_sz) 2)
      have ih_res := ih prev' acc' idxMap' M hv.2 hacc'_v henv' (by simp [idxMap', prev', hlen])
        hidx' (by simpa [cfRun, prev'] using hM) hacc'_sz
      have hres_eq : cfEmbedAux env (s :: ss) prev acc idxMap =
          cfEmbedAux env ss prev' acc' idxMap' := rfl
      refine ⟨ih_res.1, ?_, ih_res.2.2.1, ih_res.2.2.2⟩
      have h2 := ih_res.2.1
      have hle_out : out.length ≤ 3 := hlen_out.2
      rw [hres_eq, List.length_cons]
      rw [hacc'_len] at h2
      omega

private theorem cfEmbedAux_last_idx (env : List (IPCForm × Nat)) :
    ∀ (ss : List ClassicalFregeStep) (prev : List IPCForm)
      (acc : List ClassicalFregeStep) (idxMap : List Nat),
      ss ≠ [] → idxMap.length = prev.length →
      (cfEmbedAux env ss prev acc idxMap).2.getD (prev.length + ss.length - 1) 0 =
        (cfEmbedAux env ss prev acc idxMap).1.length - 1
  | [], _, _, _, hne, _ => absurd rfl hne
  | s :: [], prev, acc, idxMap, _, hlen => by
      simp [cfEmbedAux, List.getD_eq_getElem?_getD, hlen]
  | s :: s2 :: ss2, prev, acc, idxMap, _, hlen => by
      have h := cfEmbedAux_last_idx env (s2 :: ss2) (prev ++ [s.formula prev])
        (acc ++ cfEmbedStep env idxMap acc.length s)
        (idxMap ++ [(acc ++ cfEmbedStep env idxMap acc.length s).length - 1])
        (by intro e; cases e) (by simp [hlen])
      have hlen_eq : (prev ++ [s.formula prev]).length + (s2 :: ss2).length - 1 =
          prev.length + (s :: s2 :: ss2).length - 1 := by
        simp; omega
      rwa [hlen_eq] at h

private theorem cfEmbedAux_last_idx_eq_end (env : List (IPCForm × Nat))
    (steps : List ClassicalFregeStep) (hne : steps ≠ [])
    (acc : List ClassicalFregeStep) :
    (cfEmbedAux env steps [] acc []).2.getD (steps.length - 1) 0 =
      (cfEmbedAux env steps [] acc []).1.length - 1 := by
  simpa using cfEmbedAux_last_idx env steps [] acc [] hne rfl

/-- Line-wise formula-size bound predicate for `ClassicalFrege` proofs. -/
def cfMaxSizeBound {Γ : List IPCForm} {goal : IPCForm}
    (p : ClassicalFrege Γ goal) (M : Nat) : Prop :=
  ∀ φ ∈ cfRun [] p.steps, φ.size ≤ M

/-- Monotonicity of `cfMaxSizeBound`. -/
theorem cfMaxSizeBound.mono {Γ : List IPCForm} {goal : IPCForm}
    {p : ClassicalFrege Γ goal} {M₁ M₂ : Nat}
    (hle : M₁ ≤ M₂) (h : cfMaxSizeBound p M₁) : cfMaxSizeBound p M₂ :=
  fun φ hφ => Nat.le_trans (h φ hφ) hle

/-- Formula-size bound for `cfAxiom`. -/
theorem cfAxiom_maxSize (Γ : List IPCForm) (a : ClassicalAxiom) {M : Nat}
    (h : a.formula.size ≤ M) : cfMaxSizeBound (cfAxiom Γ a) M := by
  intro φ hφ
  simp only [cfAxiom, cfRun, List.nil_append, List.mem_singleton, ClassicalFregeStep.formula] at hφ
  rwa [hφ]

/-- Formula-size bound for `cfHyp`. -/
theorem cfHyp_maxSize {Γ : List IPCForm} {α : IPCForm} (hmem : α ∈ Γ) {M : Nat}
    (h : α.size ≤ M) : cfMaxSizeBound (cfHyp hmem) M := by
  intro φ hφ
  simp only [cfHyp, cfRun, List.nil_append, List.mem_singleton, ClassicalFregeStep.formula] at hφ
  rwa [hφ]

/-- Formula-size preservation for `cfMP`. -/
theorem cfMP_maxSize {Γ : List IPCForm} {α β : IPCForm}
    {p1 : ClassicalFrege Γ (.imp α β)} {p2 : ClassicalFrege Γ α} {M : Nat}
    (h1 : cfMaxSizeBound p1 M) (h2 : cfMaxSizeBound p2 M) :
    cfMaxSizeBound (cfMP p1 p2) M := by
  intro φ hφ
  rcases cfMP_run_mem p1 p2 φ hφ with ha | hb | hEq
  · exact h1 φ ha
  · exact h2 φ hb
  · have hpos : 0 < p1.steps.length := List.length_pos_of_ne_nil p1.nonempty
    have hlt : p1.steps.length - 1 < (cfRun [] p1.steps).length := by
      rw [cfRun_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos Nat.one_pos
    have hm := mem_getD_lt (cfRun [] p1.steps) (p1.steps.length - 1) .bot hlt
    rw [p1.last_form] at hm
    have hsz := h1 (.imp α β) hm
    simp only [IPCForm.size] at hsz
    rw [hEq]
    omega

/-- Formula-size bound for `cfId`. -/
theorem cfId_maxSize_le (Γ : List IPCForm) (α : IPCForm) {M : Nat}
    (h : 9 * α.size + 8 ≤ M) : cfMaxSizeBound (cfId Γ α) M :=
  cfMaxSizeBound.mono h (cfId_maxSize Γ α)

/-- Line-count law for `cfSyll`. -/
theorem cfSyll_lines {Γ : List IPCForm} {α β γ : IPCForm}
    (p1 : ClassicalFrege Γ (.imp α β)) (p2 : ClassicalFrege Γ (.imp β γ)) :
    (cfSyll p1 p2).lines = p1.lines + p2.lines + 5 := by
  dsimp only [cfSyll, cfAxiom]
  simp only [cfMP, ClassicalFrege.lines, List.length_append, List.length_singleton, List.length_map]
  omega

/-- Formula-size bound for `cfSyll`. -/
theorem cfSyll_maxSize {Γ : List IPCForm} {α β γ : IPCForm}
    {p1 : ClassicalFrege Γ (.imp α β)} {p2 : ClassicalFrege Γ (.imp β γ)} {M : Nat}
    (h1 : cfMaxSizeBound p1 M) (h2 : cfMaxSizeBound p2 M)
    (hs : 3 * α.size + 2 * β.size + 2 * γ.size + 7 ≤ M) :
    cfMaxSizeBound (cfSyll p1 p2) M := by
  dsimp only [cfSyll]
  refine cfMP_maxSize (cfMP_maxSize (cfAxiom_maxSize _ _ ?_) (cfMP_maxSize (cfAxiom_maxSize _ _ ?_) h2)) h1
  · simp [ClassicalAxiom.formula, IPCAxiom.formula, IPCForm.size]; omega
  · simp [ClassicalAxiom.formula, IPCAxiom.formula, IPCForm.size]; omega

/-- Formula-size bound for `cfDeduction`. -/
theorem cfDeduction_maxSize_le {α : IPCForm} {Γ : List IPCForm} {goal : IPCForm}
    {p : ClassicalFrege (α :: Γ) goal} {M N : Nat}
    (hp : cfMaxSizeBound p M) (hN : 5 * (α.size + M + 4) ≤ N) :
    cfMaxSizeBound (cfDeduction p) N :=
  cfMaxSizeBound.mono hN (cfDeduction_maxSize p M hp)

/-- Weakening preserves `cfMaxSizeBound`. -/
theorem cfWeaken_maxSize {Γ Γ' : List IPCForm} (hsub : ∀ α ∈ Γ, α ∈ Γ')
    {goal : IPCForm} {p : ClassicalFrege Γ goal} {M : Nat}
    (hp : cfMaxSizeBound p M) : cfMaxSizeBound (p.weaken hsub) M :=
  hp

/-- Embed a proof `p : ClassicalFrege (env.map Prod.fst ++ Γ) goal` at the end of a valid
prefix trace `acc` realizing every binding in `env`. -/
def cfEmbedAppend {Γ : List IPCForm} {goal : IPCForm}
    (env : List (IPCForm × Nat))
    (acc : List ClassicalFregeStep)
    (hacc : cfStepsValid Γ [] acc = true)
    (henv : ∀ q ∈ env, q.2 < acc.length ∧ (cfRun [] acc).getD q.2 .bot = q.1)
    (M_acc M_p : Nat)
    (hM_acc : ∀ φ ∈ cfRun [] acc, φ.size ≤ M_acc)
    (p : ClassicalFrege (env.map Prod.fst ++ Γ) goal)
    (hM_p : cfMaxSizeBound p M_p) :
    { q : ClassicalFrege Γ goal //
      q.lines ≤ acc.length + 3 * p.lines ∧
      cfMaxSizeBound q (3 * max M_acc M_p + 2) } := by
  have hM_p_le : ∀ φ ∈ cfRun [] p.steps, φ.size ≤ max M_acc M_p := fun φ hφ =>
    Nat.le_trans (hM_p φ hφ) (Nat.le_max_right _ _)
  have hM_acc_le : ∀ φ ∈ cfRun [] acc, φ.size ≤ 3 * max M_acc M_p + 2 := fun φ hφ => by
    have h1 := hM_acc φ hφ
    have h2 : M_acc ≤ max M_acc M_p := Nat.le_max_left _ _
    omega
  have hspec := cfEmbedAux_spec Γ env p.steps [] acc [] (max M_acc M_p)
    p.valid hacc henv rfl (fun _ h => False.elim (Nat.not_lt_zero _ h)) hM_p_le hM_acc_le
  let res := cfEmbedAux env p.steps [] acc []
  have hpos : 0 < p.steps.length := List.length_pos_of_ne_nil p.nonempty
  have hlt : p.steps.length - 1 < (cfRun [] p.steps).length := by
    rw [cfRun_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos Nat.one_pos
  have hlast_idx := cfEmbedAux_last_idx_eq_end env p.steps p.nonempty acc
  have hidx_spec := hspec.2.2.1 (p.steps.length - 1) hlt
  have hres_pos : 0 < res.1.length := by
    have h1 : (cfEmbedAux env p.steps [] acc []).2.getD (p.steps.length - 1) 0 < res.1.length := hidx_spec.1
    omega
  have hne : res.1 ≠ [] := by intro he; rw [he] at hres_pos; exact Nat.not_lt_zero _ hres_pos
  refine ⟨⟨res.1, hspec.1, hne, ?_⟩, ?_, ?_⟩
  · have hf := hidx_spec.2
    rw [hlast_idx, p.last_form] at hf
    exact hf
  · simpa [ClassicalFrege.lines] using hspec.2.1
  · exact hspec.2.2.2

/-- Accumulate valid `ClassicalFrege Γ α` derivations for a list of formulas `hs` onto `acc`,
recording each formula's line index in `env`. -/
def cfBuildEnv {Γ : List IPCForm} (M : Nat) :
    (hs : List IPCForm) →
    (hproofs : ∀ α ∈ hs, { p : ClassicalFrege Γ α // cfMaxSizeBound p M }) →
    (acc : List ClassicalFregeStep) →
    (hacc : cfStepsValid Γ [] acc = true) →
    (hM_acc : ∀ φ ∈ cfRun [] acc, φ.size ≤ M) →
    (env : List (IPCForm × Nat)) →
    (henv : ∀ q ∈ env, q.2 < acc.length ∧ (cfRun [] acc).getD q.2 .bot = q.1) →
    { out : List ClassicalFregeStep × List (IPCForm × Nat) //
      cfStepsValid Γ [] out.1 = true ∧
      (∀ φ ∈ cfRun [] out.1, φ.size ≤ M) ∧
      (∀ q ∈ out.2, q.2 < out.1.length ∧ (cfRun [] out.1).getD q.2 .bot = q.1) ∧
      (∀ α ∈ hs, α ∈ out.2.map Prod.fst) ∧
      ∀ q ∈ env, q ∈ out.2 }
  | [], _, acc, hacc, hM_acc, env, henv =>
      ⟨(acc, env), hacc, hM_acc, henv, fun _ h => False.elim (List.not_mem_nil h), fun _ h => h⟩
  | α :: rest, hproofs, acc, hacc, hM_acc, env, henv => by
      let p := (hproofs α List.mem_cons_self).1
      have hpM := (hproofs α List.mem_cons_self).2
      have hsh := shiftCF_inv Γ (cfRun [] acc) p.steps [] p.valid
      have hlen0 : (cfRun [] acc).length = acc.length := by
        rw [cfRun_length, List.length_nil, Nat.zero_add]
      let acc' := acc ++ p.steps.map (shiftCFStep acc.length)
      have hacc'_v : cfStepsValid Γ [] acc' = true := by
        rw [show acc' = acc ++ p.steps.map (shiftCFStep acc.length) from rfl,
          cfStepsValid_append, hacc, Bool.true_and]
        simpa [hlen0] using hsh.1
      have hrun' : cfRun [] acc' = cfRun [] acc ++ cfRun [] p.steps := by
        rw [show acc' = acc ++ p.steps.map (shiftCFStep acc.length) from rfl, cfRun_append]
        simpa [hlen0] using hsh.2
      have hM_acc' : ∀ φ ∈ cfRun [] acc', φ.size ≤ M := by
        intro φ hφ
        rw [hrun', List.mem_append] at hφ
        exact hφ.elim (hM_acc φ) (hpM φ)
      have hpos : 0 < p.steps.length := List.length_pos_of_ne_nil p.nonempty
      have hlen' : acc'.length = acc.length + p.steps.length := by simp [acc']
      have hlast_lt' : acc'.length - 1 < acc'.length := by omega
      have hlast_f' : (cfRun [] acc').getD (acc'.length - 1) .bot = α := by
        rw [hrun', hlen', show acc.length + p.steps.length - 1 = acc.length + (p.steps.length - 1) from by omega,
          List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen0]; omega),
          hlen0, show acc.length + (p.steps.length - 1) - acc.length = p.steps.length - 1 from by omega,
          ← List.getD_eq_getElem?_getD]
        exact p.last_form
      let env' := (α, acc'.length - 1) :: env
      have henv' : ∀ q ∈ env', q.2 < acc'.length ∧ (cfRun [] acc').getD q.2 .bot = q.1 := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨hlast_lt', hlast_f'⟩
        · obtain ⟨h1, h2⟩ := henv q hq'
          refine ⟨by omega, ?_⟩
          rw [hrun', List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen0 ▸ h1),
            ← List.getD_eq_getElem?_getD]
          exact h2
      have ihRes := cfBuildEnv M rest (fun β hβ => hproofs β (List.mem_cons_of_mem _ hβ))
        acc' hacc'_v hM_acc' env' henv'
      refine ⟨ihRes.1, ihRes.2.1, ihRes.2.2.1, ihRes.2.2.2.1, ?_,
        fun q hq => ihRes.2.2.2.2.2 q (List.mem_cons_of_mem _ hq)⟩
      intro β hβ
      rcases List.mem_cons.mp hβ with rfl | hβ'
      · have hm := ihRes.2.2.2.2.2 (β, acc'.length - 1) List.mem_cons_self
        exact List.mem_map.mpr ⟨(β, acc'.length - 1), hm, rfl⟩
      · exact ihRes.2.2.2.2.1 β hβ'

/-- Tautological top formula `⊥ → ⊥` (`size = 3`). -/
def ipcTop : IPCForm :=
  .imp .bot .bot

/-- Exact size of `ipcTop`. -/
@[simp] theorem ipcTop_size : ipcTop.size = 3 := rfl

/-- Classical evaluation of `ipcTop` is always `true`. -/
@[simp] theorem eval_ipcTop (ρ : Nat → Bool) : ipcTop.eval ρ = true := rfl

/-- Conjunction over a list of `IPCForm` formulas (`[] ↦ ipcTop`, `x :: xs ↦ x ∧ ⋀ xs`). -/
def ipcAndList : List IPCForm → IPCForm
  | [] => ipcTop
  | x :: xs => .conj x (ipcAndList xs)

/-- Disjunction over a list of `IPCForm` formulas (`[] ↦ ⊥`, `x :: xs ↦ x ∨ ⋁ xs`). -/
def ipcOrList : List IPCForm → IPCForm
  | [] => .bot
  | x :: xs => .disj x (ipcOrList xs)

/-- Size bound for `ipcAndList`. -/
theorem ipcAndList_size_le :
    ∀ xs : List IPCForm, (ipcAndList xs).size ≤ (xs.map (fun x => x.size + 1)).sum + 3
  | [] => by simp [ipcAndList, ipcTop_size]
  | x :: xs => by
      have ih := ipcAndList_size_le xs
      simp only [ipcAndList, IPCForm.size, List.map_cons, List.sum_cons]
      omega

/-- Size bound for `ipcOrList`. -/
theorem ipcOrList_size_le :
    ∀ xs : List IPCForm, (ipcOrList xs).size ≤ (xs.map (fun x => x.size + 1)).sum + 1
  | [] => by simp [ipcOrList, IPCForm.size]
  | x :: xs => by
      have ih := ipcOrList_size_le xs
      simp only [ipcOrList, IPCForm.size, List.map_cons, List.sum_cons]
      omega

/-- Classical evaluation of `ipcAndList`. -/
@[simp] theorem eval_ipcAndList (ρ : Nat → Bool) :
    ∀ xs : List IPCForm, (ipcAndList xs).eval ρ = xs.all (IPCForm.eval ρ)
  | [] => rfl
  | x :: xs => by
      simp only [ipcAndList, IPCForm.eval, List.all_cons, eval_ipcAndList ρ xs]

/-- Classical evaluation of `ipcOrList`. -/
@[simp] theorem eval_ipcOrList (ρ : Nat → Bool) :
    ∀ xs : List IPCForm, (ipcOrList xs).eval ρ = xs.any (IPCForm.eval ρ)
  | [] => rfl
  | x :: xs => by
      simp only [ipcOrList, IPCForm.eval, List.any_cons, eval_ipcOrList ρ xs]

/-- Derivation of `ipcTop` in `ClassicalFrege` (`5` lines). -/
def cfTop (Γ : List IPCForm) : ClassicalFrege Γ ipcTop :=
  cfId Γ .bot

/-- Exact line count of `cfTop`. -/
theorem cfTop_lines (Γ : List IPCForm) : (cfTop Γ).lines = 5 := rfl

/-- Formula-size bound for `cfTop`. -/
theorem cfTop_maxSize (Γ : List IPCForm) {M : Nat} (h : 17 ≤ M) :
    cfMaxSizeBound (cfTop Γ) M :=
  cfId_maxSize_le Γ .bot (by simp [IPCForm.size] at h ⊢; omega)

/-- Add an unused antecedent `α` via `K`: turns `Γ ⊢ β` into `Γ ⊢ α → β` in `p.lines + 2` lines. -/
def cfImpConst {Γ : List IPCForm} {β : IPCForm} (α : IPCForm)
    (p : ClassicalFrege Γ β) : ClassicalFrege Γ (.imp α β) :=
  cfMP (cfAxiom Γ (.ipc (.k β α))) p

/-- Exact line count of `cfImpConst`. -/
@[simp] theorem cfImpConst_lines {Γ : List IPCForm} {β : IPCForm} (α : IPCForm)
    (p : ClassicalFrege Γ β) : (cfImpConst α p).lines = p.lines + 2 := by
  dsimp only [cfImpConst, cfAxiom]
  simp only [cfMP, ClassicalFrege.lines, List.length_append, List.length_singleton, List.length_map]
  omega

/-- Formula-size bound for `cfImpConst`. -/
theorem cfImpConst_maxSize {Γ : List IPCForm} {β : IPCForm} (α : IPCForm)
    {p : ClassicalFrege Γ β} {M : Nat} (hp : cfMaxSizeBound p M)
    (h : 2 * β.size + α.size + 3 ≤ M) :
    cfMaxSizeBound (cfImpConst α p) M :=
  cfMP_maxSize
    (cfAxiom_maxSize _ _ (by simp [ClassicalAxiom.formula, IPCAxiom.formula, IPCForm.size]; omega))
    hp

/-- Lift implication `p : Γ ⊢ β → γ` on the right of `α → ·` (`(α → β) → (α → γ)`). -/
def cfLiftImpL {Γ : List IPCForm} (α : IPCForm) {β γ : IPCForm}
    (p : ClassicalFrege Γ (.imp β γ)) :
    ClassicalFrege Γ (.imp (.imp α β) (.imp α γ)) :=
  cfMP (cfAxiom Γ (.ipc (.s α β γ))) (cfImpConst α p)

/-- Exact line count of `cfLiftImpL`. -/
@[simp] theorem cfLiftImpL_lines {Γ : List IPCForm} (α : IPCForm) {β γ : IPCForm}
    (p : ClassicalFrege Γ (.imp β γ)) :
    (cfLiftImpL α p).lines = p.lines + 4 := by
  dsimp only [cfLiftImpL]
  simp [cfMP, cfImpConst, cfAxiom, ClassicalFrege.lines]

/-- Formula-size bound for `cfLiftImpL`. -/
theorem cfLiftImpL_maxSize {Γ : List IPCForm} (α : IPCForm) {β γ : IPCForm}
    {p : ClassicalFrege Γ (.imp β γ)} {M : Nat} (hp : cfMaxSizeBound p M)
    (h : 3 * α.size + 2 * β.size + 2 * γ.size + 7 ≤ M) :
    cfMaxSizeBound (cfLiftImpL α p) M := by
  refine cfMP_maxSize (cfAxiom_maxSize _ _ ?_) (cfImpConst_maxSize α hp ?_)
  · simp [ClassicalAxiom.formula, IPCAxiom.formula, IPCForm.size]; omega
  · simp [IPCForm.size]; omega

/-- Currying combinator `((α ∧ β) → γ) → (α → (β → γ))`. -/
def cfCurry (Γ : List IPCForm) (α β γ : IPCForm) :
    ClassicalFrege Γ (.imp (.imp (.conj α β) γ) (.imp α (.imp β γ))) :=
  let hF : IPCForm := .imp (.conj α β) γ
  let a : ClassicalFrege [β, α, hF] α := cfHyp (by simp)
  let b : ClassicalFrege [β, α, hF] β := cfHyp (by simp)
  let h : ClassicalFrege [β, α, hF] (.imp (.conj α β) γ) := cfHyp (by simp [hF])
  let cI : ClassicalFrege [β, α, hF] (.imp α (.imp β (.conj α β))) :=
    cfAxiom [β, α, hF] (.ipc (.conjI α β))
  let inner : ClassicalFrege [β, α, hF] γ := cfMP h (cfMP (cfMP cI a) b)
  ClassicalFrege.weaken (fun _ hc => False.elim (List.not_mem_nil hc))
    (cfDeduction (cfDeduction (cfDeduction inner)))

/-- Line-count bound for `cfCurry`. -/
theorem cfCurry_lines (Γ : List IPCForm) (α β γ : IPCForm) :
    (cfCurry Γ α β γ).lines ≤ 875 := by
  dsimp only [cfCurry, ClassicalFrege.weaken]
  let hF : IPCForm := .imp (.conj α β) γ
  let inner : ClassicalFrege [β, α, hF] γ :=
    cfMP (cfHyp (show hF ∈ [β, α, hF] by simp))
      (cfMP (cfMP (cfAxiom [β, α, hF] (.ipc (.conjI α β)) :
          ClassicalFrege [β, α, hF] (.imp α (.imp β (.conj α β))))
        (cfHyp (show α ∈ [β, α, hF] by simp)))
        (cfHyp (show β ∈ [β, α, hF] by simp)))
  have h_in : inner.lines = 7 := by
    dsimp only [inner, cfHyp, cfAxiom]
    simp only [cfMP, ClassicalFrege.lines, List.length_append, List.length_singleton, List.length_map]
  have d1 := cfDeduction_lines_le inner
  have d2 := cfDeduction_lines_le (cfDeduction inner)
  have d3 := cfDeduction_lines_le (cfDeduction (cfDeduction inner))
  change (cfDeduction (cfDeduction (cfDeduction inner))).lines ≤ 875
  omega

/-- Formula-size bound for `cfCurry`. -/
theorem cfCurry_maxSize (Γ : List IPCForm) (α β γ : IPCForm) :
    cfMaxSizeBound (cfCurry Γ α β γ) (400 * (α.size + β.size + γ.size + 4)) := by
  dsimp only [cfCurry]
  let hF : IPCForm := .imp (.conj α β) γ
  let M₀ := 2 * α.size + 2 * β.size + γ.size + 5
  have h_in : cfMaxSizeBound
      (cfMP (cfHyp (show hF ∈ [β, α, hF] by simp))
        (cfMP (cfMP (cfAxiom [β, α, hF] (.ipc (.conjI α β)) :
            ClassicalFrege [β, α, hF] (.imp α (.imp β (.conj α β))))
          (cfHyp (show α ∈ [β, α, hF] by simp)))
          (cfHyp (show β ∈ [β, α, hF] by simp)))) M₀ := by
    refine cfMP_maxSize (cfHyp_maxSize _ ?_)
      (cfMP_maxSize (cfMP_maxSize (cfAxiom_maxSize _ _ ?_) (cfHyp_maxSize _ ?_))
        (cfHyp_maxSize _ ?_))
    · simp [hF, IPCForm.size]; omega
    · simp [ClassicalAxiom.formula, IPCAxiom.formula, IPCForm.size]; omega
    · omega
    · omega
  have d1 := cfDeduction_maxSize_le h_in (N := 5 * (β.size + M₀ + 4)) (by omega)
  have d2 := cfDeduction_maxSize_le d1 (N := 5 * (α.size + 5 * (β.size + M₀ + 4) + 4)) (by omega)
  refine cfWeaken_maxSize _ (cfDeduction_maxSize_le d2 ?_)
  simp only [hF, IPCForm.size, M₀]
  omega

/-- Uncurrying combinator `(α → β → γ) → ((α ∧ β) → γ)`. -/
def cfUncurry (Γ : List IPCForm) (α β γ : IPCForm) :
    ClassicalFrege Γ (.imp (.imp α (.imp β γ)) (.imp (.conj α β) γ)) :=
  let pF : IPCForm := .conj α β
  let hF : IPCForm := .imp α (.imp β γ)
  let p : ClassicalFrege [pF, hF] (.conj α β) := cfHyp (by simp [pF])
  let h : ClassicalFrege [pF, hF] (.imp α (.imp β γ)) := cfHyp (by simp [hF])
  let eL : ClassicalFrege [pF, hF] (.imp (.conj α β) α) :=
    cfAxiom [pF, hF] (.ipc (.conjEL α β))
  let eR : ClassicalFrege [pF, hF] (.imp (.conj α β) β) :=
    cfAxiom [pF, hF] (.ipc (.conjER α β))
  ClassicalFrege.weaken (fun _ hc => False.elim (List.not_mem_nil hc))
    (cfDeduction (cfDeduction (cfMP (cfMP h (cfMP eL p)) (cfMP eR p))))

/-- Line-count bound for `cfUncurry`. -/
theorem cfUncurry_lines (Γ : List IPCForm) (α β γ : IPCForm) :
    (cfUncurry Γ α β γ).lines ≤ 225 := by
  dsimp only [cfUncurry, ClassicalFrege.weaken]
  let pF : IPCForm := .conj α β
  let hF : IPCForm := .imp α (.imp β γ)
  let inner : ClassicalFrege [pF, hF] γ :=
    cfMP (cfMP (cfHyp (show hF ∈ [pF, hF] by simp) :
          ClassicalFrege [pF, hF] (.imp α (.imp β γ)))
        (cfMP (cfAxiom [pF, hF] (.ipc (.conjEL α β)) :
            ClassicalFrege [pF, hF] (.imp (.conj α β) α))
          (cfHyp (show pF ∈ [pF, hF] by simp) :
            ClassicalFrege [pF, hF] (.conj α β))))
      (cfMP (cfAxiom [pF, hF] (.ipc (.conjER α β)) :
          ClassicalFrege [pF, hF] (.imp (.conj α β) β))
        (cfHyp (show pF ∈ [pF, hF] by simp) :
          ClassicalFrege [pF, hF] (.conj α β)))
  have h_in : inner.lines = 9 := by
    dsimp only [inner, cfHyp, cfAxiom]
    simp only [cfMP, ClassicalFrege.lines, List.length_append, List.length_singleton, List.length_map]
  have d1 := cfDeduction_lines_le inner
  have d2 := cfDeduction_lines_le (cfDeduction inner)
  change (cfDeduction (cfDeduction inner)).lines ≤ 225
  omega

/-- Formula-size bound for `cfUncurry`. -/
theorem cfUncurry_maxSize (Γ : List IPCForm) (α β γ : IPCForm) :
    cfMaxSizeBound (cfUncurry Γ α β γ) (100 * (α.size + β.size + γ.size + 4)) := by
  dsimp only [cfUncurry]
  let pF : IPCForm := .conj α β
  let hF : IPCForm := .imp α (.imp β γ)
  let M₀ := 2 * α.size + 2 * β.size + γ.size + 5
  have h_in : cfMaxSizeBound
      (cfMP (cfMP (cfHyp (show hF ∈ [pF, hF] by simp) :
            ClassicalFrege [pF, hF] (.imp α (.imp β γ)))
          (cfMP (cfAxiom [pF, hF] (.ipc (.conjEL α β)) :
              ClassicalFrege [pF, hF] (.imp (.conj α β) α))
            (cfHyp (show pF ∈ [pF, hF] by simp) :
              ClassicalFrege [pF, hF] (.conj α β))))
        (cfMP (cfAxiom [pF, hF] (.ipc (.conjER α β)) :
            ClassicalFrege [pF, hF] (.imp (.conj α β) β))
          (cfHyp (show pF ∈ [pF, hF] by simp) :
            ClassicalFrege [pF, hF] (.conj α β)))) M₀ := by
    refine cfMP_maxSize
      (cfMP_maxSize (cfHyp_maxSize _ ?_)
        (cfMP_maxSize (cfAxiom_maxSize _ _ ?_) (cfHyp_maxSize _ ?_)))
      (cfMP_maxSize (cfAxiom_maxSize _ _ ?_) (cfHyp_maxSize _ ?_))
    · simp [hF, IPCForm.size]; omega
    · simp [ClassicalAxiom.formula, IPCAxiom.formula, IPCForm.size]; omega
    · simp [pF, IPCForm.size]; omega
    · simp [ClassicalAxiom.formula, IPCAxiom.formula, IPCForm.size]; omega
    · simp [pF, IPCForm.size]; omega
  have d1 := cfDeduction_maxSize_le h_in (N := 5 * (pF.size + M₀ + 4)) (by omega)
  refine cfWeaken_maxSize _ (cfDeduction_maxSize_le d1 ?_)
  simp only [pF, hF, IPCForm.size, M₀]
  omega

/-- Evaluate at `ipcTop`: `(ipcTop → γ) → γ`. -/
def cfEvalAtTop (Γ : List IPCForm) (γ : IPCForm) :
    ClassicalFrege Γ (.imp (.imp ipcTop γ) γ) :=
  ClassicalFrege.weaken (fun _ hc => False.elim (List.not_mem_nil hc))
    (cfDeduction (cfMP (cfHyp (show IPCForm.imp ipcTop γ ∈ [IPCForm.imp ipcTop γ] by simp))
      (cfTop [IPCForm.imp ipcTop γ])))

/-- Line-count bound for `cfEvalAtTop`. -/
theorem cfEvalAtTop_lines (Γ : List IPCForm) (γ : IPCForm) :
    (cfEvalAtTop Γ γ).lines ≤ 40 := by
  dsimp only [cfEvalAtTop, ClassicalFrege.weaken]
  let hF : IPCForm := .imp ipcTop γ
  let inner := cfMP (cfHyp (show hF ∈ [hF] by simp)) (cfTop [hF])
  have d1 := cfDeduction_lines_le inner
  have h1 : inner.lines = 7 := by
    dsimp only [inner, cfHyp, cfTop, cfId, cfAxiom]
    simp only [cfMP, ClassicalFrege.lines, List.length_append, List.length_singleton, List.length_map]
  change (cfDeduction inner).lines ≤ 40
  omega

/-- Formula-size bound for `cfEvalAtTop`. -/
theorem cfEvalAtTop_maxSize (Γ : List IPCForm) (γ : IPCForm) :
    cfMaxSizeBound (cfEvalAtTop Γ γ) (20 * (γ.size + 7)) := by
  dsimp only [cfEvalAtTop]
  let hF : IPCForm := .imp ipcTop γ
  let M₀ := γ.size + 17
  have h1 : cfMaxSizeBound (cfMP (cfHyp (show hF ∈ [hF] by simp)) (cfTop [hF])) M₀ :=
    cfMP_maxSize (cfHyp_maxSize _ (by simp [hF, IPCForm.size, ipcTop_size, M₀]; omega))
      (cfTop_maxSize _ (by simp only [M₀]; omega))
  refine cfWeaken_maxSize _ (cfDeduction_maxSize_le h1 ?_)
  simp only [hF, IPCForm.size, ipcTop_size, M₀]
  omega

/-- Pair implications `(X → A) → (X → B) → (X → (A ∧ B))`. -/
def cfPairImp (Γ : List IPCForm) (X A B : IPCForm) :
    ClassicalFrege Γ (.imp (.imp X A) (.imp (.imp X B) (.imp X (.conj A B)))) :=
  let x : ClassicalFrege [X, .imp X B, .imp X A] X := cfHyp (by simp)
  let g : ClassicalFrege [X, .imp X B, .imp X A] (.imp X B) := cfHyp (by simp)
  let f : ClassicalFrege [X, .imp X B, .imp X A] (.imp X A) := cfHyp (by simp)
  let cI : ClassicalFrege [X, .imp X B, .imp X A] (.imp A (.imp B (.conj A B))) :=
    cfAxiom [X, .imp X B, .imp X A] (.ipc (.conjI A B))
  ClassicalFrege.weaken (fun _ hc => False.elim (List.not_mem_nil hc))
    (cfDeduction (cfDeduction (cfDeduction (cfMP (cfMP cI (cfMP f x)) (cfMP g x)))))

/-- Line-count bound for `cfPairImp`. -/
theorem cfPairImp_lines (Γ : List IPCForm) (X A B : IPCForm) :
    (cfPairImp Γ X A B).lines ≤ 1125 := by
  dsimp only [cfPairImp, ClassicalFrege.weaken]
  let inner := cfMP (cfMP
      (cfAxiom [X, .imp X B, .imp X A] (.ipc (.conjI A B)) :
        ClassicalFrege [X, .imp X B, .imp X A] (.imp A (.imp B (.conj A B))))
      (cfMP (cfHyp (show IPCForm.imp X A ∈ [X, .imp X B, .imp X A] by simp))
        (cfHyp (show X ∈ [X, .imp X B, .imp X A] by simp))))
    (cfMP (cfHyp (show IPCForm.imp X B ∈ [X, .imp X B, .imp X A] by simp))
      (cfHyp (show X ∈ [X, .imp X B, .imp X A] by simp)))
  have h0 : inner.lines = 9 := by
    dsimp only [inner, cfHyp, cfAxiom]
    simp only [cfMP, ClassicalFrege.lines, List.length_append, List.length_singleton, List.length_map]
  have d1 := cfDeduction_lines_le inner
  have d2 := cfDeduction_lines_le (cfDeduction inner)
  have d3 := cfDeduction_lines_le (cfDeduction (cfDeduction inner))
  change (cfDeduction (cfDeduction (cfDeduction inner))).lines ≤ 1125
  omega

/-- Formula-size bound for `cfPairImp`. -/
theorem cfPairImp_maxSize (Γ : List IPCForm) (X A B : IPCForm) :
    cfMaxSizeBound (cfPairImp Γ X A B) (500 * (X.size + A.size + B.size + 4)) := by
  dsimp only [cfPairImp]
  let M₀ := 2 * X.size + 2 * A.size + 2 * B.size + 6
  have h0 : cfMaxSizeBound
      (cfMP (cfMP
          (cfAxiom [X, .imp X B, .imp X A] (.ipc (.conjI A B)) :
            ClassicalFrege [X, .imp X B, .imp X A] (.imp A (.imp B (.conj A B))))
          (cfMP (cfHyp (show IPCForm.imp X A ∈ [X, .imp X B, .imp X A] by simp))
            (cfHyp (show X ∈ [X, .imp X B, .imp X A] by simp))))
        (cfMP (cfHyp (show IPCForm.imp X B ∈ [X, .imp X B, .imp X A] by simp))
          (cfHyp (show X ∈ [X, .imp X B, .imp X A] by simp)))) M₀ := by
    refine cfMP_maxSize
      (cfMP_maxSize (cfAxiom_maxSize _ _ ?_) (cfMP_maxSize (cfHyp_maxSize _ ?_) (cfHyp_maxSize _ ?_)))
      (cfMP_maxSize (cfHyp_maxSize _ ?_) (cfHyp_maxSize _ ?_))
    · simp [ClassicalAxiom.formula, IPCAxiom.formula, IPCForm.size]; omega
    · simp [IPCForm.size]; omega
    · omega
    · simp [IPCForm.size]; omega
    · omega
  have d1 := cfDeduction_maxSize_le h0 (N := 5 * (X.size + M₀ + 4)) (by omega)
  have d2 := cfDeduction_maxSize_le d1
    (N := 5 * ((IPCForm.imp X B).size + 5 * (X.size + M₀ + 4) + 4)) (by omega)
  refine cfWeaken_maxSize _ (cfDeduction_maxSize_le d2 ?_)
  simp only [IPCForm.size, M₀]
  omega

/-- Left-map on conjunctions `(X → Y) → ((X ∧ A) → (Y ∧ A))`. -/
def cfMapConjL (Γ : List IPCForm) (X Y A : IPCForm) :
    ClassicalFrege Γ (.imp (.imp X Y) (.imp (.conj X A) (.conj Y A))) :=
  let p : ClassicalFrege [.conj X A, .imp X Y] (.conj X A) := cfHyp (by simp)
  let f : ClassicalFrege [.conj X A, .imp X Y] (.imp X Y) := cfHyp (by simp)
  let x := cfMP (cfAxiom [.conj X A, .imp X Y] (.ipc (.conjEL X A)) :
    ClassicalFrege [.conj X A, .imp X Y] (.imp (.conj X A) X)) p
  let a := cfMP (cfAxiom [.conj X A, .imp X Y] (.ipc (.conjER X A)) :
    ClassicalFrege [.conj X A, .imp X Y] (.imp (.conj X A) A)) p
  let cI : ClassicalFrege [.conj X A, .imp X Y] (.imp Y (.imp A (.conj Y A))) :=
    cfAxiom [.conj X A, .imp X Y] (.ipc (.conjI Y A))
  ClassicalFrege.weaken (fun _ hc => False.elim (List.not_mem_nil hc))
    (cfDeduction (cfDeduction (cfMP (cfMP cI (cfMP f x)) a)))

/-- Line-count bound for `cfMapConjL`. -/
theorem cfMapConjL_lines (Γ : List IPCForm) (X Y A : IPCForm) :
    (cfMapConjL Γ X Y A).lines ≤ 275 := by
  dsimp only [cfMapConjL, ClassicalFrege.weaken]
  let inner := cfMP (cfMP
      (cfAxiom [.conj X A, .imp X Y] (.ipc (.conjI Y A)) :
        ClassicalFrege [.conj X A, .imp X Y] (.imp Y (.imp A (.conj Y A))))
      (cfMP (cfHyp (show IPCForm.imp X Y ∈ [.conj X A, .imp X Y] by simp))
        (cfMP (cfAxiom [.conj X A, .imp X Y] (.ipc (.conjEL X A)) :
            ClassicalFrege [.conj X A, .imp X Y] (.imp (.conj X A) X))
          (cfHyp (show IPCForm.conj X A ∈ [.conj X A, .imp X Y] by simp)))))
    (cfMP (cfAxiom [.conj X A, .imp X Y] (.ipc (.conjER X A)) :
        ClassicalFrege [.conj X A, .imp X Y] (.imp (.conj X A) A))
      (cfHyp (show IPCForm.conj X A ∈ [.conj X A, .imp X Y] by simp)))
  have h0 : inner.lines = 11 := by
    dsimp only [inner, cfHyp, cfAxiom]
    simp only [cfMP, ClassicalFrege.lines, List.length_append, List.length_singleton, List.length_map]
  have d1 := cfDeduction_lines_le inner
  have d2 := cfDeduction_lines_le (cfDeduction inner)
  change (cfDeduction (cfDeduction inner)).lines ≤ 275
  omega

/-- Formula-size bound for `cfMapConjL`. -/
theorem cfMapConjL_maxSize (Γ : List IPCForm) (X Y A : IPCForm) :
    cfMaxSizeBound (cfMapConjL Γ X Y A) (150 * (X.size + Y.size + A.size + 4)) := by
  dsimp only [cfMapConjL]
  let M₀ := 2 * X.size + 2 * Y.size + 2 * A.size + 6
  have h0 : cfMaxSizeBound
      (cfMP (cfMP
          (cfAxiom [.conj X A, .imp X Y] (.ipc (.conjI Y A)) :
            ClassicalFrege [.conj X A, .imp X Y] (.imp Y (.imp A (.conj Y A))))
          (cfMP (cfHyp (show IPCForm.imp X Y ∈ [.conj X A, .imp X Y] by simp))
            (cfMP (cfAxiom [.conj X A, .imp X Y] (.ipc (.conjEL X A)) :
                ClassicalFrege [.conj X A, .imp X Y] (.imp (.conj X A) X))
              (cfHyp (show IPCForm.conj X A ∈ [.conj X A, .imp X Y] by simp)))))
        (cfMP (cfAxiom [.conj X A, .imp X Y] (.ipc (.conjER X A)) :
            ClassicalFrege [.conj X A, .imp X Y] (.imp (.conj X A) A))
          (cfHyp (show IPCForm.conj X A ∈ [.conj X A, .imp X Y] by simp)))) M₀ := by
    refine cfMP_maxSize
      (cfMP_maxSize (cfAxiom_maxSize _ _ ?_)
        (cfMP_maxSize (cfHyp_maxSize _ ?_)
          (cfMP_maxSize (cfAxiom_maxSize _ _ ?_) (cfHyp_maxSize _ ?_))))
      (cfMP_maxSize (cfAxiom_maxSize _ _ ?_) (cfHyp_maxSize _ ?_))
    · simp [ClassicalAxiom.formula, IPCAxiom.formula, IPCForm.size]; omega
    · simp [IPCForm.size]; omega
    · simp [ClassicalAxiom.formula, IPCAxiom.formula, IPCForm.size]; omega
    · simp [IPCForm.size]; omega
    · simp [ClassicalAxiom.formula, IPCAxiom.formula, IPCForm.size]; omega
    · simp [IPCForm.size]; omega
  have d1 := cfDeduction_maxSize_le h0 (N := 5 * ((IPCForm.conj X A).size + M₀ + 4)) (by omega)
  refine cfWeaken_maxSize _ (cfDeduction_maxSize_le d1 ?_)
  simp only [IPCForm.size, M₀]
  omega

/-- Left-map on disjunctions `(X → Y) → ((X ∨ C) → (Y ∨ C))`. -/
def cfMapDisjL (Γ : List IPCForm) (X Y C : IPCForm) :
    ClassicalFrege Γ (.imp (.imp X Y) (.imp (.disj X C) (.disj Y C))) :=
  let f : ClassicalFrege [.imp X Y] (.imp X Y) := cfHyp (by simp)
  let iL : ClassicalFrege [.imp X Y] (.imp Y (.disj Y C)) :=
    cfAxiom [.imp X Y] (.ipc (.disjIL Y C))
  let iR : ClassicalFrege [.imp X Y] (.imp C (.disj Y C)) :=
    cfAxiom [.imp X Y] (.ipc (.disjIR Y C))
  let dE : ClassicalFrege [.imp X Y]
      (.imp (.imp X (.disj Y C)) (.imp (.imp C (.disj Y C)) (.imp (.disj X C) (.disj Y C)))) :=
    cfAxiom [.imp X Y] (.ipc (.disjE X C (.disj Y C)))
  ClassicalFrege.weaken (fun _ hc => False.elim (List.not_mem_nil hc))
    (cfDeduction (cfMP (cfMP dE (cfSyll f iL)) iR))

/-- Line-count bound for `cfMapDisjL`. -/
theorem cfMapDisjL_lines (Γ : List IPCForm) (X Y C : IPCForm) :
    (cfMapDisjL Γ X Y C).lines ≤ 60 := by
  dsimp only [cfMapDisjL, ClassicalFrege.weaken]
  let l1 := cfSyll (cfHyp (show IPCForm.imp X Y ∈ [IPCForm.imp X Y] by simp))
    (cfAxiom [.imp X Y] (.ipc (.disjIL Y C)) : ClassicalFrege [.imp X Y] (.imp Y (.disj Y C)))
  have hl1 : l1.lines = 7 := by
    dsimp only [l1, cfSyll, cfHyp, cfAxiom]
    simp only [cfMP, ClassicalFrege.lines, List.length_append, List.length_singleton, List.length_map]
  let inner := cfMP (cfMP
      (cfAxiom [.imp X Y] (.ipc (.disjE X C (.disj Y C))) :
        ClassicalFrege [.imp X Y]
          (.imp (.imp X (.disj Y C)) (.imp (.imp C (.disj Y C)) (.imp (.disj X C) (.disj Y C)))))
      l1)
    (cfAxiom [.imp X Y] (.ipc (.disjIR Y C)) : ClassicalFrege [.imp X Y] (.imp C (.disj Y C)))
  have h_in : inner.lines = 11 := by
    dsimp only [inner, cfAxiom]
    simp only [cfMP, ClassicalFrege.lines, List.length_append, List.length_singleton, List.length_map]
    simp only [ClassicalFrege.lines] at hl1
    omega
  have d1 := cfDeduction_lines_le inner
  change (cfDeduction inner).lines ≤ 60
  omega

/-- Formula-size bound for `cfMapDisjL`. -/
theorem cfMapDisjL_maxSize (Γ : List IPCForm) (X Y C : IPCForm) :
    cfMaxSizeBound (cfMapDisjL Γ X Y C) (50 * (X.size + Y.size + C.size + 4)) := by
  dsimp only [cfMapDisjL]
  let M₀ := 5 * (X.size + Y.size + C.size + 4)
  have hl1 : cfMaxSizeBound
      (cfSyll (cfHyp (show IPCForm.imp X Y ∈ [IPCForm.imp X Y] by simp))
        (cfAxiom [.imp X Y] (.ipc (.disjIL Y C)) :
          ClassicalFrege [.imp X Y] (.imp Y (.disj Y C)))) M₀ := by
    refine cfSyll_maxSize (cfHyp_maxSize _ ?_) (cfAxiom_maxSize _ _ ?_) ?_
    · simp [IPCForm.size]; omega
    · simp [ClassicalAxiom.formula, IPCAxiom.formula, IPCForm.size]; omega
    · simp [IPCForm.size]; omega
  have h0 : cfMaxSizeBound
      (cfMP (cfMP
          (cfAxiom [.imp X Y] (.ipc (.disjE X C (.disj Y C))) :
            ClassicalFrege [.imp X Y]
              (.imp (.imp X (.disj Y C)) (.imp (.imp C (.disj Y C)) (.imp (.disj X C) (.disj Y C)))))
          (cfSyll (cfHyp (show IPCForm.imp X Y ∈ [IPCForm.imp X Y] by simp))
            (cfAxiom [.imp X Y] (.ipc (.disjIL Y C)) :
              ClassicalFrege [.imp X Y] (.imp Y (.disj Y C)))))
        (cfAxiom [.imp X Y] (.ipc (.disjIR Y C)) :
          ClassicalFrege [.imp X Y] (.imp C (.disj Y C)))) M₀ := by
    refine cfMP_maxSize (cfMP_maxSize (cfAxiom_maxSize _ _ ?_) hl1) (cfAxiom_maxSize _ _ ?_)
    · simp [ClassicalAxiom.formula, IPCAxiom.formula, IPCForm.size]; omega
    · simp [ClassicalAxiom.formula, IPCAxiom.formula, IPCForm.size]; omega
  refine cfWeaken_maxSize _ (cfDeduction_maxSize_le h0 ?_)
  simp only [IPCForm.size, M₀]
  omega


end PNP.IntuitionisticFrege
