/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PD01DualContextModalCore

/-!
# Possibility, Lax Logic, Faithful `◇□` Embedding, Strong Monad, & Reduction (Pfenning & Davies 2001)

This module builds on `PNP.PD01DualContextModalCore` to formalize Sections 4–5 and the proof-term
reduction metatheory of Frank Pfenning and Rowan Davies's *A judgmental reconstruction of modal
logic* (*Mathematical Structures in Computer Science* **11**(4):511–540, August 2001,
`doi:10.1017/s0960129501003322`).

## Architecture & Key Results

1. **Possibility and Lax Substitution Principles (`substPoss`, `substLax`):**
   - Exact structural substitution principles for the possibility judgment (`poss_subst`:
     `Δ ; Γ ⊢ E ÷ A` and `Δ ; [A] ⊢ F ÷ C → Δ ; Γ ⊢ ⟨E/x⟩F ÷ C`) and the lax truth judgment
     (`lax_subst`: `Δ ; Γ ⊢ L₁ : A lax` and `Δ ; A :: Γ ⊢ L₂ : C lax → Δ ; Γ ⊢ {L₁/x}L₂ : C lax`).
   - Exact algebraic monad laws: left identity, right identity (`substPoss_right_id`,
     `substLax_right_id`), associativity (`substPoss_assoc`, `substLax_assoc`), and renaming /
     substitution commutation laws.
2. **Faithful Embedding of Propositional Lax Logic (`◯A`) into Intuitionistic `S4` (`◇□A`):**
   - Standalone propositional lax logic (`LaxTy`, `LaxOnlyTerm`, `LaxOnlyExpr`, `HasLaxOnlyTy`,
     `HasLaxOnlyExpr`) with its own weakening and truth substitution principles.
   - The Pfenning–Davies §5.3 modal translation `laxToS4Ty` sending `◯A ↦ ◇□A*`, `(A → B)* = □A* → B*`,
     `(A ∨ B)* = □A* ∨ □B*`, and contexts `Γ ↦ (Γ* ; ·)`.
   - **Forward Soundness (`laxToS4_ty`, `laxToS4_expr`)** and **Forgetful Collapse (`s4ToLax_ty`,
     `s4ToLax_expr`)** with exact left inverse `s4ToLaxTy (laxToS4Ty A) = A`, yielding the
     **Full Two-Way Faithfulness Theorem (`lax_embedding_faithful`)**:
     `(∃ M, Γ ⊢_lax M : A) ↔ (∃ N, Γ* ; · ⊢_S4 N : A*)` and
     `(∃ E, Γ ⊢_lax E : A lax) ↔ (∃ F, Γ* ; · ⊢_S4 F ÷ □A*)`.
3. **Strong Monad Structure of `◯`:**
   - Well-typed proof terms for `return : A → ◯A`, `bind : ◯A → (A → ◯B) → ◯B`,
     `join : ◯◯A → ◯A`, `map : (A → B) → ◯A → ◯B`, and `strength : A × ◯B → ◯(A × B)`
     (`lax_strong_monad_typing`), together with operational monad reduction laws (`MultiStepT`).
4. **Local Soundness (`β`), Local Completeness (`η`), Subject Reduction, & Confluence:**
   - Small-step `β`-reduction (`StepT`, `StepP`, `StepL`) and multi-step closure (`MultiStepT`,
     `MultiStepP`, `MultiStepL`) covering `→`, `×`, `∨`, `□`, `◇`, and `◯`.
   - Local completeness `η`-expansions (`etaArr`, `etaBox`, `etaDia`, `etaLax`) with typing and
     canonical-form round-trip reduction theorems (`local_soundness_and_completeness`).
   - **Subject Reduction / Type Preservation (`subject_reduction_T`, `subject_reduction_P`,
     `subject_reduction_L`, and multi-step versions).**
   - **Confluence / Church–Rosser (`stepT_confluent`, `stepP_confluent`, `stepL_confluent`)**
     proved via Takahashi's parallel reduction (`ParRedT`, `ParRedP`, `ParRedL`) and complete
     development (`devT`, `devP`, `devL`) for all truth-well-scoped (in particular, all
     well-typed) terms.

## Prior Art & Citations

- F. Pfenning and R. Davies, *A judgmental reconstruction of modal logic*, MSCS 11(4):511–540,
  2001, `doi:10.1017/s0960129501003322`.
- M. Fairtlough and M. Mendler, *Propositional lax logic*, Information and Computation
  137(1):1–33, 1997.
- E. Moggi, *Notions of computation and monads*, Information and Computation 93(1):55–92, 1991.
- M. Takahashi, *Parallel reductions in λ-calculus*, Information and Computation 118(1):120–127,
  1995.
- Prior mechanizations of modal and lax lambda calculi include Coq, Agda, and Beluga developments
  by G. A. Kavvos, D. Gratzer, and J. Hu & B. Pientka.
-/

namespace PNP.PD01PossibilityAndLaxCore

open PNP.PD01DualContextModalCore

/-! ## 1. Possibility Substitution (`substPoss`) and Lax Substitution (`substLax`) -/

/-- Structural possibility substitution `⟨E/x⟩F` (Pfenning & Davies §4): eliminates a possibility
derivation `E` into a possibility derivation `F` parameterized by a single truth hypothesis `0`. -/
def substPoss : PossTerm → PossTerm → PossTerm
  | .poss m, F => substTP m F
  | .letdia s e, F => .letdia s (substPoss e F)
  | .letboxP s e, F => .letboxP s (substPoss e (shiftVP F))

/-- Structural lax substitution `{L₁/x}L₂` (Pfenning & Davies §5): eliminates a lax derivation
`L₁` into a lax derivation `L₂` parameterized by a truth hypothesis `0` while preserving outer
truth context `Γ`. -/
def substLax : LaxTerm → LaxTerm → LaxTerm
  | .ret m, L => substTL m L
  | .letval s l, L => .letval s (substLax l (renL id (liftRen (· + 1)) L))
  | .letboxL s l, L => .letboxL s (substLax l (shiftVL L))

/-- **Possibility Substitution Principle (Pfenning & Davies §4):**
if `Δ ; Γ ⊢ E ÷ A` and `Δ ; [A] ⊢ F ÷ C`, then `Δ ; Γ ⊢ ⟨E/x⟩F ÷ C`. -/
theorem poss_subst {Δ Γ : Ctx} {E F : PossTerm} {A C : Ty}
    (hE : HasPoss Δ Γ E A) (hF : HasPoss Δ [A] F C) :
    HasPoss Δ Γ (substPoss E F) C := by
  cases hE with
  | poss hm => exact truth_subst_poss hm hF
  | letdia hs he => exact .letdia hs (poss_subst he hF)
  | letboxP hs he => exact .letboxP hs (poss_subst he (hasPoss_weakenV _ hF))
termination_by sizeOf E

/-- **Lax Substitution Principle (Pfenning & Davies §5):**
if `Δ ; Γ ⊢ L₁ : A lax` and `Δ ; A :: Γ ⊢ L₂ : C lax`, then `Δ ; Γ ⊢ {L₁/x}L₂ : C lax`. -/
theorem lax_subst {Δ Γ : Ctx} {L₁ L₂ : LaxTerm} {A C : Ty}
    (hL₁ : HasLax Δ Γ L₁ A) (hL₂ : HasLax Δ (A :: Γ) L₂ C) :
    HasLax Δ Γ (substLax L₁ L₂) C := by
  cases hL₁ with
  | ret hm => exact truth_subst_lax hm hL₂
  | letval hs hl =>
      refine .letval hs (lax_subst hl ?_)
      refine hasLax_ren hL₂ (renTyped_id _) ?_
      intro x T hx
      cases x with
      | zero => exact hx
      | succ x => exact hx
  | letboxL hs hl => exact .letboxL hs (lax_subst hl (hasLax_weakenV _ hL₂))
termination_by sizeOf L₁

/-- Well-scopedness preservation for `substPoss`. -/
theorem wellScopedP_substPoss {k : Nat} {E F : PossTerm}
    (hE : WellScopedP k E) (hF : WellScopedP 1 F) :
    WellScopedP k (substPoss E F) := by
  cases E with
  | poss m =>
      refine wellScopedP_sub hF validSubClosed_vvar ?_
      intro x hx
      cases x with
      | zero => exact hE
      | succ x => exact (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hx)).elim
  | letdia s e => exact ⟨hE.1, wellScopedP_substPoss hE.2 hF⟩
  | letboxP s e =>
      exact ⟨hE.1, wellScopedP_substPoss hE.2 (wellScopedP_ren hF (fun _ hx => hx))⟩

/-- Well-scopedness preservation for `substLax`. -/
theorem wellScopedL_substLax {k : Nat} {L₁ L₂ : LaxTerm}
    (h₁ : WellScopedL k L₁) (h₂ : WellScopedL (k + 1) L₂) :
    WellScopedL k (substLax L₁ L₂) := by
  cases L₁ with
  | ret m =>
      refine wellScopedL_sub h₂ validSubClosed_vvar ?_
      intro x hx
      cases x with
      | zero => exact h₁
      | succ x => exact Nat.lt_of_succ_lt_succ hx
  | letval s l =>
      refine ⟨h₁.1, wellScopedL_substLax h₁.2 ?_⟩
      refine wellScopedL_ren h₂ ?_
      intro x hx
      cases x with
      | zero => exact Nat.zero_lt_succ _
      | succ x => exact Nat.succ_lt_succ hx
  | letboxL s l =>
      exact ⟨h₁.1, wellScopedL_substLax h₁.2 (wellScopedL_ren h₂ (fun _ hx => hx))⟩

/-- **Right Identity for `substPoss`:** `⟨E/x⟩(poss x) = E`. -/
theorem substPoss_right_id (E : PossTerm) :
    substPoss E (.poss (.tvar 0)) = E := by
  cases E with
  | poss m => rfl
  | letdia s e => simp [substPoss, substPoss_right_id e]
  | letboxP s e => simp [substPoss, shiftVP, renP, renT, substPoss_right_id e]

/-- **Right Identity for `substLax`:** `{L/x}(ret x) = L`. -/
theorem substLax_right_id (L : LaxTerm) :
    substLax L (.ret (.tvar 0)) = L := by
  cases L with
  | ret m => rfl
  | letval s l => simp [substLax, renL, renT, liftRen, substLax_right_id l]
  | letboxL s l => simp [substLax, shiftVL, renL, renT, substLax_right_id l]

/-- Renaming distributes over `substPoss` (preserving truth-depth-1 scope on `F`). -/
theorem renP_substPoss {ρv ρt : Nat → Nat} {E F : PossTerm} (hF : WellScopedP 1 F) :
    renP ρv ρt (substPoss E F) = substPoss (renP ρv ρt E) (renP ρv id F) := by
  cases E with
  | poss m =>
      simp only [substPoss, substTP, renP, renP_subP validSubClosed_vvar, subP_renP]
      refine subP_congr hF (fun _ => rfl) ?_
      intro x hx
      cases x with
      | zero => rfl
      | succ x => exact (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hx)).elim
  | letdia s e =>
      simp only [substPoss, renP]
      rw [renP_substPoss hF]
  | letboxP s e =>
      simp only [substPoss, renP]
      rw [renP_substPoss (F := shiftVP F) (wellScopedP_ren hF (fun _ hx => hx))]
      congr 2
      simp only [shiftVP, renP_comp]
      rfl

/-- Renaming distributes over `substLax`. -/
theorem renL_substLax (ρv ρt : Nat → Nat) (L₁ L₂ : LaxTerm) :
    renL ρv ρt (substLax L₁ L₂) = substLax (renL ρv ρt L₁) (renL ρv (liftRen ρt) L₂) := by
  cases L₁ with
  | ret m =>
      simp only [substLax, substTL, renL, renL_subL validSubClosed_vvar, subL_renL]
      have h : (fun x => renT ρv ρt (consSub m Term.tvar x)) =
          consSub (renT ρv ρt m) Term.tvar ∘ liftRen ρt := by
        funext x; cases x <;> rfl
      rw [h]
      rfl
  | letval s l =>
      simp only [substLax, renL]
      rw [renL_substLax]
      congr 2
      simp only [renL_comp]
      have h : liftRen (liftRen ρt) ∘ liftRen (· + 1) = liftRen (· + 1) ∘ liftRen ρt := by
        funext x
        cases x with
        | zero => rfl
        | succ x => rfl
      rw [h]
      rfl
  | letboxL s l =>
      simp only [substLax, renL]
      rw [renL_substLax]
      congr 2
      simp only [shiftVL, renL_comp]
      rfl

/-- Parallel substitution distributes over `substPoss` for truth-closed validity maps `σv`. -/
theorem subP_substPoss {σv σt : Nat → Term} (hσv : ValidSubClosed σv)
    {E F : PossTerm} (hF : WellScopedP 1 F) :
    subP σv σt (substPoss E F) = substPoss (subP σv σt E) (subP σv Term.tvar F) := by
  cases E with
  | poss m =>
      simp only [substPoss, substTP, subP, subP_comp hσv validSubClosed_vvar,
        subP_comp validSubClosed_vvar hσv]
      refine subP_congr hF (fun u => ?_) ?_
      · exact (subT_id (σv u)).symm
      · intro x hx
        cases x with
        | zero => rfl
        | succ x => exact (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hx)).elim
  | letdia s e =>
      simp only [substPoss, subP]
      rw [subP_substPoss hσv hF]
  | letboxP s e =>
      simp only [substPoss, subP]
      rw [subP_substPoss (validSubClosed_lift hσv) (F := shiftVP F)
        (wellScopedP_ren hF (fun _ hx => hx))]
      congr 2
      simp only [shiftVP, subP_renP, renP_subP hσv]
      rfl

/-- Parallel substitution distributes over `substLax` for truth-closed validity maps `σv`. -/
theorem subL_substLax {σv σt : Nat → Term} (hσv : ValidSubClosed σv) (L₁ L₂ : LaxTerm) :
    subL σv σt (substLax L₁ L₂) = substLax (subL σv σt L₁) (subL σv (liftSubTT σt) L₂) := by
  cases L₁ with
  | ret m =>
      simp only [substLax, substTL, subL, subL_comp hσv validSubClosed_vvar,
        subL_comp validSubClosed_vvar hσv]
      have hv : (fun u => subT Term.vvar Term.tvar (σv u)) = σv := by
        funext u; exact subT_id (σv u)
      have hv2 : (fun u => subT σv Term.tvar (Term.vvar u)) = σv := by
        funext u; rfl
      have ht : (fun x => subT Term.vvar (consSub (subT σv σt m) Term.tvar) (liftSubTT σt x)) =
          (fun x => subT σv σt (consSub m Term.tvar x)) := by
        funext x
        cases x with
        | zero => rfl
        | succ x => exact substTT_shiftTT _ _
      rw [hv, hv2, ht]
  | letval s l =>
      simp only [substLax, subL]
      rw [subL_substLax hσv]
      congr 2
      simp only [subL_renL, renL_subL hσv]
      have hv : (fun u => renT id id (σv u)) = σv := by
        funext u; exact renT_id (σv u)
      have ht : (fun x => renT id (liftRen (· + 1)) (liftSubTT σt x)) =
          liftSubTT (liftSubTT σt) ∘ liftRen (· + 1) := by
        funext x
        cases x with
        | zero => rfl
        | succ x =>
            simp only [liftSubTT, shiftTT, liftRen, Function.comp, renT_comp]
            rfl
      rw [hv, ht]
      rfl
  | letboxL s l =>
      simp only [substLax, subL]
      rw [subL_substLax (validSubClosed_lift hσv)]
      congr 2
      simp only [shiftVL, subL_renL, renL_subL hσv]
      have ht : (fun x => renT (· + 1) id (liftSubTT σt x)) = liftSubTT (liftSubVT σt) := by
        funext x
        cases x with
        | zero => rfl
        | succ x =>
            simp only [liftSubTT, liftSubVT, shiftTT, shiftVT, renT_comp]
            rfl
      rw [ht]
      rfl

/-- **Associativity of `substPoss` (Monad Associativity for `◇`):**
`⟨⟨E/x⟩F / y⟩G = ⟨E/x⟩⟨F/y⟩G`. -/
theorem substPoss_assoc {E F G : PossTerm} (hG : WellScopedP 1 G) :
    substPoss (substPoss E F) G = substPoss E (substPoss F G) := by
  cases E with
  | poss m =>
      simp only [substPoss, substTP]
      rw [subP_substPoss validSubClosed_vvar hG, subP_id]
  | letdia s e =>
      simp only [substPoss]
      rw [substPoss_assoc hG]
  | letboxP s e =>
      simp only [substPoss]
      rw [substPoss_assoc (G := shiftVP G) (wellScopedP_ren hG (fun _ hx => hx))]
      congr 2
      exact (renP_substPoss hG).symm

/-- **Associativity of `substLax` (Monad Associativity for `◯`):**
`{{L₁/x}L₂ / y}L₃ = {L₁/x}{L₂/y}(ren_↑ L₃)`. -/
theorem substLax_assoc (L₁ L₂ L₃ : LaxTerm) :
    substLax (substLax L₁ L₂) L₃ =
      substLax L₁ (substLax L₂ (renL id (liftRen (· + 1)) L₃)) := by
  cases L₁ with
  | ret m =>
      simp only [substLax, substTL]
      rw [subL_substLax validSubClosed_vvar]
      congr 1
      simp only [subL_renL]
      have hv : Term.vvar ∘ id = Term.vvar := rfl
      have ht : liftSubTT (consSub m Term.tvar) ∘ liftRen (· + 1) = Term.tvar := by
        funext x
        cases x <;> rfl
      rw [hv, ht, subL_id]
  | letval s l =>
      simp only [substLax]
      rw [substLax_assoc]
      congr 2
      rw [renL_substLax]
      congr 1
      simp only [renL_comp]
      have h : liftRen (liftRen (· + 1)) ∘ liftRen (· + 1) =
          liftRen (· + 1) ∘ liftRen (· + 1) := by
        funext x
        cases x <;> rfl
      rw [h]
  | letboxL s l =>
      simp only [substLax]
      rw [substLax_assoc]
      congr 2
      simp only [shiftVL]
      rw [renL_substLax (ρv := (· + 1)) (ρt := id)]
      congr 1
      simp only [renL_comp, liftRen_id]
      rfl

/-! ## 2. Faithful Embedding of Propositional Lax Logic (`◯A`) into `IS4` (`◇□A`) -/

/-- Types of standalone Propositional Lax Logic (Fairtlough & Mendler 1997; Pfenning & Davies
2001 §5): propositional intuitionistic connectives plus the single lax modality `◯A`. -/
inductive LaxTy : Type where
  -- Atomic proposition `P_n`.
  | atom (n : Nat)
  -- Falsity `⊥`.
  | bot
  -- Conjunction `A × B`.
  | prod (A B : LaxTy)
  -- Disjunction `A ∨ B`.
  | sum (A B : LaxTy)
  -- Implication `A → B`.
  | arr (A B : LaxTy)
  -- Lax modality `◯A`.
  | lax (A : LaxTy)
  deriving DecidableEq, Repr

/-- Contexts for standalone Propositional Lax Logic. -/
abbrev LaxCtx := List LaxTy

mutual
  /-- Proof terms for the truth judgment `Γ ⊢_lax M : A` of Propositional Lax Logic. -/
  inductive LaxOnlyTerm : Type where
    -- Variable `x`.
    | var (x : Nat)
    -- Lambda abstraction `λ (x : A). M`.
    | lam (A : LaxTy) (body : LaxOnlyTerm)
    -- Application `M N`.
    | app (fn arg : LaxOnlyTerm)
    -- Pair `(M, N)`.
    | pair (a b : LaxOnlyTerm)
    -- First projection.
    | fst (p : LaxOnlyTerm)
    -- Second projection.
    | snd (p : LaxOnlyTerm)
    -- Left injection.
    | inl (B : LaxTy) (m : LaxOnlyTerm)
    -- Right injection.
    | inr (A : LaxTy) (m : LaxOnlyTerm)
    -- Case analysis.
    | case (s l r : LaxOnlyTerm)
    -- Falsity elimination.
    | abort (C : LaxTy) (m : LaxOnlyTerm)
    -- Lax introduction `{E}`.
    | val (e : LaxOnlyExpr)
    deriving DecidableEq, Repr

  /-- Proof expressions for the lax judgment `Γ ⊢_lax E : A lax` of Propositional Lax Logic. -/
  inductive LaxOnlyExpr : Type where
    -- Truth-to-lax coercion.
    | ret (m : LaxOnlyTerm)
    -- Lax elimination `let val x = M in E`.
    | letval (s : LaxOnlyTerm) (e : LaxOnlyExpr)
    deriving DecidableEq, Repr
end

mutual
  /-- Renaming on standalone Lax Logic terms. -/
  def renLaxT (ρ : Nat → Nat) : LaxOnlyTerm → LaxOnlyTerm
    | .var x => .var (ρ x)
    | .lam A b => .lam A (renLaxT (liftRen ρ) b)
    | .app f a => .app (renLaxT ρ f) (renLaxT ρ a)
    | .pair a b => .pair (renLaxT ρ a) (renLaxT ρ b)
    | .fst p => .fst (renLaxT ρ p)
    | .snd p => .snd (renLaxT ρ p)
    | .inl B m => .inl B (renLaxT ρ m)
    | .inr A m => .inr A (renLaxT ρ m)
    | .case s l r => .case (renLaxT ρ s) (renLaxT (liftRen ρ) l) (renLaxT (liftRen ρ) r)
    | .abort C m => .abort C (renLaxT ρ m)
    | .val e => .val (renLaxE ρ e)

  /-- Renaming on standalone Lax Logic expressions. -/
  def renLaxE (ρ : Nat → Nat) : LaxOnlyExpr → LaxOnlyExpr
    | .ret m => .ret (renLaxT ρ m)
    | .letval s e => .letval (renLaxT ρ s) (renLaxE (liftRen ρ) e)
end

/-- Lift a standalone Lax Logic substitution under one binder. -/
def liftLaxSub (σ : Nat → LaxOnlyTerm) : Nat → LaxOnlyTerm
  | 0 => .var 0
  | x + 1 => renLaxT (· + 1) (σ x)

mutual
  /-- Parallel substitution on standalone Lax Logic terms. -/
  def subLaxT (σ : Nat → LaxOnlyTerm) : LaxOnlyTerm → LaxOnlyTerm
    | .var x => σ x
    | .lam A b => .lam A (subLaxT (liftLaxSub σ) b)
    | .app f a => .app (subLaxT σ f) (subLaxT σ a)
    | .pair a b => .pair (subLaxT σ a) (subLaxT σ b)
    | .fst p => .fst (subLaxT σ p)
    | .snd p => .snd (subLaxT σ p)
    | .inl B m => .inl B (subLaxT σ m)
    | .inr A m => .inr A (subLaxT σ m)
    | .case s l r => .case (subLaxT σ s) (subLaxT (liftLaxSub σ) l) (subLaxT (liftLaxSub σ) r)
    | .abort C m => .abort C (subLaxT σ m)
    | .val e => .val (subLaxE σ e)

  /-- Parallel substitution on standalone Lax Logic expressions. -/
  def subLaxE (σ : Nat → LaxOnlyTerm) : LaxOnlyExpr → LaxOnlyExpr
    | .ret m => .ret (subLaxT σ m)
    | .letval s e => .letval (subLaxT σ s) (subLaxE (liftLaxSub σ) e)
end

mutual
  /-- Truth typing judgment `Γ ⊢_lax M : A` for standalone Propositional Lax Logic. -/
  inductive HasLaxOnlyTy : LaxCtx → LaxOnlyTerm → LaxTy → Prop where
    -- Hypothesis rule.
    | var {Γ : LaxCtx} {x : Nat} {A : LaxTy} :
        Γ[x]? = some A → HasLaxOnlyTy Γ (.var x) A
    -- Implication introduction.
    | lam {Γ : LaxCtx} {A B : LaxTy} {b : LaxOnlyTerm} :
        HasLaxOnlyTy (A :: Γ) b B → HasLaxOnlyTy Γ (.lam A b) (.arr A B)
    -- Implication elimination.
    | app {Γ : LaxCtx} {A B : LaxTy} {f a : LaxOnlyTerm} :
        HasLaxOnlyTy Γ f (.arr A B) → HasLaxOnlyTy Γ a A → HasLaxOnlyTy Γ (.app f a) B
    -- Conjunction introduction.
    | pair {Γ : LaxCtx} {A B : LaxTy} {a b : LaxOnlyTerm} :
        HasLaxOnlyTy Γ a A → HasLaxOnlyTy Γ b B → HasLaxOnlyTy Γ (.pair a b) (.prod A B)
    -- Left projection.
    | fst {Γ : LaxCtx} {A B : LaxTy} {p : LaxOnlyTerm} :
        HasLaxOnlyTy Γ p (.prod A B) → HasLaxOnlyTy Γ (.fst p) A
    -- Right projection.
    | snd {Γ : LaxCtx} {A B : LaxTy} {p : LaxOnlyTerm} :
        HasLaxOnlyTy Γ p (.prod A B) → HasLaxOnlyTy Γ (.snd p) B
    -- Left injection.
    | inl {Γ : LaxCtx} {A B : LaxTy} {m : LaxOnlyTerm} :
        HasLaxOnlyTy Γ m A → HasLaxOnlyTy Γ (.inl B m) (.sum A B)
    -- Right injection.
    | inr {Γ : LaxCtx} {A B : LaxTy} {m : LaxOnlyTerm} :
        HasLaxOnlyTy Γ m B → HasLaxOnlyTy Γ (.inr A m) (.sum A B)
    -- Case analysis.
    | case {Γ : LaxCtx} {A B C : LaxTy} {s l r : LaxOnlyTerm} :
        HasLaxOnlyTy Γ s (.sum A B) →
        HasLaxOnlyTy (A :: Γ) l C →
        HasLaxOnlyTy (B :: Γ) r C →
        HasLaxOnlyTy Γ (.case s l r) C
    -- Falsity elimination.
    | abort {Γ : LaxCtx} {C : LaxTy} {m : LaxOnlyTerm} :
        HasLaxOnlyTy Γ m .bot → HasLaxOnlyTy Γ (.abort C m) C
    -- Lax introduction `◯I`.
    | val {Γ : LaxCtx} {A : LaxTy} {e : LaxOnlyExpr} :
        HasLaxOnlyExpr Γ e A → HasLaxOnlyTy Γ (.val e) (.lax A)

  /-- Lax typing judgment `Γ ⊢_lax E : A lax` for standalone Propositional Lax Logic. -/
  inductive HasLaxOnlyExpr : LaxCtx → LaxOnlyExpr → LaxTy → Prop where
    -- Coercion from truth to lax truth.
    | ret {Γ : LaxCtx} {A : LaxTy} {m : LaxOnlyTerm} :
        HasLaxOnlyTy Γ m A → HasLaxOnlyExpr Γ (.ret m) A
    -- Lax elimination `◯E`.
    | letval {Γ : LaxCtx} {A C : LaxTy} {s : LaxOnlyTerm} {e : LaxOnlyExpr} :
        HasLaxOnlyTy Γ s (.lax A) →
        HasLaxOnlyExpr (A :: Γ) e C →
        HasLaxOnlyExpr Γ (.letval s e) C
end

mutual
  /-- Renaming preserves typing in standalone Propositional Lax Logic (truth judgment). -/
  theorem hasLaxOnlyTy_ren {Γ Γ' : LaxCtx} {ρ : Nat → Nat} {M : LaxOnlyTerm} {A : LaxTy}
      (h : HasLaxOnlyTy Γ M A) (hρ : ∀ x B, Γ[x]? = some B → Γ'[ρ x]? = some B) :
      HasLaxOnlyTy Γ' (renLaxT ρ M) A := by
    cases h with
    | var hx => exact .var (hρ _ _ hx)
    | lam hb =>
        refine .lam (hasLaxOnlyTy_ren hb ?_)
        intro x B hx; cases x with | zero => exact hx | succ x => exact hρ x B hx
    | app hf ha => exact .app (hasLaxOnlyTy_ren hf hρ) (hasLaxOnlyTy_ren ha hρ)
    | pair ha hb => exact .pair (hasLaxOnlyTy_ren ha hρ) (hasLaxOnlyTy_ren hb hρ)
    | fst hp => exact .fst (hasLaxOnlyTy_ren hp hρ)
    | snd hp => exact .snd (hasLaxOnlyTy_ren hp hρ)
    | inl hm => exact .inl (hasLaxOnlyTy_ren hm hρ)
    | inr hm => exact .inr (hasLaxOnlyTy_ren hm hρ)
    | case hs hl hr =>
        refine .case (hasLaxOnlyTy_ren hs hρ) (hasLaxOnlyTy_ren hl ?_) (hasLaxOnlyTy_ren hr ?_)
        · intro x B hx; cases x with | zero => exact hx | succ x => exact hρ x B hx
        · intro x B hx; cases x with | zero => exact hx | succ x => exact hρ x B hx
    | abort hm => exact .abort (hasLaxOnlyTy_ren hm hρ)
    | val he => exact .val (hasLaxOnlyExpr_ren he hρ)

  /-- Renaming preserves typing in standalone Propositional Lax Logic (lax judgment). -/
  theorem hasLaxOnlyExpr_ren {Γ Γ' : LaxCtx} {ρ : Nat → Nat} {E : LaxOnlyExpr} {A : LaxTy}
      (h : HasLaxOnlyExpr Γ E A) (hρ : ∀ x B, Γ[x]? = some B → Γ'[ρ x]? = some B) :
      HasLaxOnlyExpr Γ' (renLaxE ρ E) A := by
    cases h with
    | ret hm => exact .ret (hasLaxOnlyTy_ren hm hρ)
    | letval hs he =>
        refine .letval (hasLaxOnlyTy_ren hs hρ) (hasLaxOnlyExpr_ren he ?_)
        intro x B hx; cases x with | zero => exact hx | succ x => exact hρ x B hx
end

mutual
  /-- Parallel substitution preserves typing in standalone Propositional Lax Logic (truth). -/
  theorem hasLaxOnlyTy_sub {Γ Γ' : LaxCtx} {σ : Nat → LaxOnlyTerm} {M : LaxOnlyTerm} {A : LaxTy}
      (h : HasLaxOnlyTy Γ M A) (hσ : ∀ x B, Γ[x]? = some B → HasLaxOnlyTy Γ' (σ x) B) :
      HasLaxOnlyTy Γ' (subLaxT σ M) A := by
    cases h with
    | var hx => exact hσ _ _ hx
    | lam hb =>
        refine .lam (hasLaxOnlyTy_sub hb ?_)
        intro x B hx
        cases x with
        | zero => exact .var hx
        | succ x => exact hasLaxOnlyTy_ren (hσ x B hx) (fun _ _ h => h)
    | app hf ha => exact .app (hasLaxOnlyTy_sub hf hσ) (hasLaxOnlyTy_sub ha hσ)
    | pair ha hb => exact .pair (hasLaxOnlyTy_sub ha hσ) (hasLaxOnlyTy_sub hb hσ)
    | fst hp => exact .fst (hasLaxOnlyTy_sub hp hσ)
    | snd hp => exact .snd (hasLaxOnlyTy_sub hp hσ)
    | inl hm => exact .inl (hasLaxOnlyTy_sub hm hσ)
    | inr hm => exact .inr (hasLaxOnlyTy_sub hm hσ)
    | case hs hl hr =>
        refine .case (hasLaxOnlyTy_sub hs hσ) (hasLaxOnlyTy_sub hl ?_) (hasLaxOnlyTy_sub hr ?_)
        · intro x B hx
          cases x with
          | zero => exact .var hx
          | succ x => exact hasLaxOnlyTy_ren (hσ x B hx) (fun _ _ h => h)
        · intro x B hx
          cases x with
          | zero => exact .var hx
          | succ x => exact hasLaxOnlyTy_ren (hσ x B hx) (fun _ _ h => h)
    | abort hm => exact .abort (hasLaxOnlyTy_sub hm hσ)
    | val he => exact .val (hasLaxOnlyExpr_sub he hσ)

  /-- Parallel substitution preserves typing in standalone Propositional Lax Logic (lax). -/
  theorem hasLaxOnlyExpr_sub {Γ Γ' : LaxCtx} {σ : Nat → LaxOnlyTerm} {E : LaxOnlyExpr} {A : LaxTy}
      (h : HasLaxOnlyExpr Γ E A) (hσ : ∀ x B, Γ[x]? = some B → HasLaxOnlyTy Γ' (σ x) B) :
      HasLaxOnlyExpr Γ' (subLaxE σ E) A := by
    cases h with
    | ret hm => exact .ret (hasLaxOnlyTy_sub hm hσ)
    | letval hs he =>
        refine .letval (hasLaxOnlyTy_sub hs hσ) (hasLaxOnlyExpr_sub he ?_)
        intro x B hx
        cases x with
        | zero => exact .var hx
        | succ x => exact hasLaxOnlyTy_ren (hσ x B hx) (fun _ _ h => h)
end

/-- Single-variable truth substitution for standalone Propositional Lax Logic (truth). -/
theorem hasLaxOnlyTy_subst1 {Γ : LaxCtx} {M N : LaxOnlyTerm} {A C : LaxTy}
    (hM : HasLaxOnlyTy Γ M A) (hN : HasLaxOnlyTy (A :: Γ) N C) :
    HasLaxOnlyTy Γ (subLaxT (fun x => match x with | 0 => M | k + 1 => .var k) N) C := by
  refine hasLaxOnlyTy_sub hN ?_
  intro x B hx
  cases x with
  | zero => cases hx; exact hM
  | succ x => exact .var hx

/-- Single-variable truth substitution for standalone Propositional Lax Logic (lax). -/
theorem hasLaxOnlyExpr_subst1 {Γ : LaxCtx} {M : LaxOnlyTerm} {E : LaxOnlyExpr} {A C : LaxTy}
    (hM : HasLaxOnlyTy Γ M A) (hE : HasLaxOnlyExpr (A :: Γ) E C) :
    HasLaxOnlyExpr Γ (subLaxE (fun x => match x with | 0 => M | k + 1 => .var k) E) C := by
  refine hasLaxOnlyExpr_sub hE ?_
  intro x B hx
  cases x with
  | zero => cases hx; exact hM
  | succ x => exact .var hx

/-- **Pfenning–Davies §5.3 Modal Translation of Lax Types into `IS4`:**
maps `◯A ↦ ◇□A*`, `(A → B)* = □A* → B*`, and `(A ∨ B)* = □A* ∨ □B*`. -/
def laxToS4Ty : LaxTy → Ty
  | .atom n => .atom n
  | .bot => .bot
  | .prod A B => .prod (laxToS4Ty A) (laxToS4Ty B)
  | .sum A B => .sum (.box (laxToS4Ty A)) (.box (laxToS4Ty B))
  | .arr A B => .arr (.box (laxToS4Ty A)) (laxToS4Ty B)
  | .lax A => .dia (.box (laxToS4Ty A))

mutual
  /-- Pfenning–Davies §5.3 translation of Lax Logic proof terms into `IS4` proof terms
  (all lax hypotheses become `IS4` validity hypotheses). -/
  def laxToS4Term : LaxOnlyTerm → Term
    | .var x => .vvar x
    | .lam A b => .lam (.box (laxToS4Ty A)) (.letbox (.tvar 0) (laxToS4Term b))
    | .app f a => .app (laxToS4Term f) (.box (laxToS4Term a))
    | .pair a b => .pair (laxToS4Term a) (laxToS4Term b)
    | .fst p => .fst (laxToS4Term p)
    | .snd p => .snd (laxToS4Term p)
    | .inl B m => .inl (.box (laxToS4Ty B)) (.box (laxToS4Term m))
    | .inr A m => .inr (.box (laxToS4Ty A)) (.box (laxToS4Term m))
    | .case s l r =>
        .case (laxToS4Term s)
          (.letbox (.tvar 0) (laxToS4Term l))
          (.letbox (.tvar 0) (laxToS4Term r))
    | .abort C m => .abort (laxToS4Ty C) (laxToS4Term m)
    | .val e => .dia (laxToS4Expr e)

  /-- Pfenning–Davies §5.3 translation of Lax Logic expressions into `IS4` possibility expressions
  at type `□A*`. -/
  def laxToS4Expr : LaxOnlyExpr → PossTerm
    | .ret m => .poss (.box (laxToS4Term m))
    | .letval s e => .letdia (laxToS4Term s) (.letboxP (.tvar 0) (laxToS4Expr e))
end

mutual
  /-- **Forward Soundness of the Pfenning–Davies `◯A ↦ ◇□A*` Embedding (Truth):**
  `Γ ⊢_lax M : A` implies `Γ* ; · ⊢_S4 M* : A*`. -/
  theorem laxToS4_ty {Γ : LaxCtx} {M : LaxOnlyTerm} {A : LaxTy}
      (h : HasLaxOnlyTy Γ M A) :
      HasTy (Γ.map laxToS4Ty) [] (laxToS4Term M) (laxToS4Ty A) := by
    cases h with
    | var hx =>
        refine .vvar ?_
        simp [hx]
    | lam hb =>
        refine .lam (.letbox (.tvar rfl) ?_)
        exact hasTy_weakenT_nil [_] (laxToS4_ty hb)
    | app hf ha =>
        exact .app (laxToS4_ty hf) (.box (laxToS4_ty ha))
    | pair ha hb => exact .pair (laxToS4_ty ha) (laxToS4_ty hb)
    | fst hp => exact .fst (laxToS4_ty hp)
    | snd hp => exact .snd (laxToS4_ty hp)
    | inl hm => exact .inl (.box (laxToS4_ty hm))
    | inr hm => exact .inr (.box (laxToS4_ty hm))
    | case hs hl hr =>
        exact .case (laxToS4_ty hs)
          (.letbox (.tvar rfl) (hasTy_weakenT_nil [_] (laxToS4_ty hl)))
          (.letbox (.tvar rfl) (hasTy_weakenT_nil [_] (laxToS4_ty hr)))
    | abort hm => exact .abort (laxToS4_ty hm)
    | val he => exact .dia (laxToS4_expr he)

  /-- **Forward Soundness of the Pfenning–Davies `◯A ↦ ◇□A*` Embedding (Lax):**
  `Γ ⊢_lax E : A lax` implies `Γ* ; · ⊢_S4 E* ÷ □A*`. -/
  theorem laxToS4_expr {Γ : LaxCtx} {E : LaxOnlyExpr} {A : LaxTy}
      (h : HasLaxOnlyExpr Γ E A) :
      HasPoss (Γ.map laxToS4Ty) [] (laxToS4Expr E) (.box (laxToS4Ty A)) := by
    cases h with
    | ret hm => exact .poss (.box (laxToS4_ty hm))
    | @letval _ A₀ _ _ _ hs he =>
        refine .letdia (laxToS4_ty hs) (.letboxP (.tvar rfl) ?_)
        have h' := hasPoss_ren (Γ' := [.box (laxToS4Ty A₀)]) (laxToS4_expr he)
          (renTyped_id _) (renTyped_nil id _)
        simpa [renP_id] using h'
end

/-- Forgetful collapse translation from `IS4` (plus lax) types back to standalone Lax Logic types:
`□A ↦ A⁺`, `◇A ↦ ◯A⁺`, `◯A ↦ ◯A⁺`. -/
def s4ToLaxTy : Ty → LaxTy
  | .atom n => .atom n
  | .bot => .bot
  | .prod A B => .prod (s4ToLaxTy A) (s4ToLaxTy B)
  | .sum A B => .sum (s4ToLaxTy A) (s4ToLaxTy B)
  | .arr A B => .arr (s4ToLaxTy A) (s4ToLaxTy B)
  | .box A => s4ToLaxTy A
  | .dia A => .lax (s4ToLaxTy A)
  | .lax A => .lax (s4ToLaxTy A)

/-- The forgetful collapse `s4ToLaxTy` is an exact left inverse to `laxToS4Ty`. -/
theorem s4ToLaxTy_laxToS4Ty (A : LaxTy) : s4ToLaxTy (laxToS4Ty A) = A := by
  induction A with
  | atom _ => rfl
  | bot => rfl
  | prod _ _ ih1 ih2 => simp [laxToS4Ty, s4ToLaxTy, ih1, ih2]
  | sum _ _ ih1 ih2 => simp [laxToS4Ty, s4ToLaxTy, ih1, ih2]
  | arr _ _ ih1 ih2 => simp [laxToS4Ty, s4ToLaxTy, ih1, ih2]
  | lax _ ih => simp [laxToS4Ty, s4ToLaxTy, ih]

mutual
  /-- **Forgetful Collapse Soundness (Truth):** every `IS4` truth derivation collapses to a
  standalone Propositional Lax Logic derivation under any context map `(ιv, ιt)`. -/
  theorem s4ToLax_ty {Δ Γ : Ctx} {M : Term} {A : Ty} (h : HasTy Δ Γ M A) :
      ∀ {Θ : LaxCtx} {ιv ιt : Nat → Nat},
        (∀ u B, Δ[u]? = some B → Θ[ιv u]? = some (s4ToLaxTy B)) →
        (∀ x B, Γ[x]? = some B → Θ[ιt x]? = some (s4ToLaxTy B)) →
        ∃ M', HasLaxOnlyTy Θ M' (s4ToLaxTy A) := by
    cases h with
    | tvar hx =>
        intro Θ ιv ιt _ hιt
        exact ⟨.var _, .var (hιt _ _ hx)⟩
    | vvar hu =>
        intro Θ ιv ιt hιv _
        exact ⟨.var _, .var (hιv _ _ hu)⟩
    | lam hb =>
        intro Θ ιv ιt hιv hιt
        obtain ⟨b', hb'⟩ := s4ToLax_ty hb (Θ := s4ToLaxTy _ :: Θ)
          (ιv := (· + 1) ∘ ιv) (ιt := liftRen ιt)
          (fun u B hu => hιv u B hu)
          (fun x B hx => by
            cases x with
            | zero => exact congrArg (Option.map s4ToLaxTy) hx
            | succ x => exact hιt x B hx)
        exact ⟨.lam _ b', .lam hb'⟩
    | app hf ha =>
        intro Θ ιv ιt hιv hιt
        obtain ⟨f', hf'⟩ := s4ToLax_ty hf hιv hιt
        obtain ⟨a', ha'⟩ := s4ToLax_ty ha hιv hιt
        exact ⟨.app f' a', .app hf' ha'⟩
    | pair ha hb =>
        intro Θ ιv ιt hιv hιt
        obtain ⟨a', ha'⟩ := s4ToLax_ty ha hιv hιt
        obtain ⟨b', hb'⟩ := s4ToLax_ty hb hιv hιt
        exact ⟨.pair a' b', .pair ha' hb'⟩
    | fst hp =>
        intro Θ ιv ιt hιv hιt
        obtain ⟨p', hp'⟩ := s4ToLax_ty hp hιv hιt
        exact ⟨.fst p', .fst hp'⟩
    | snd hp =>
        intro Θ ιv ιt hιv hιt
        obtain ⟨p', hp'⟩ := s4ToLax_ty hp hιv hιt
        exact ⟨.snd p', .snd hp'⟩
    | inl hm =>
        intro Θ ιv ιt hιv hιt
        obtain ⟨m', hm'⟩ := s4ToLax_ty hm hιv hιt
        exact ⟨.inl _ m', .inl hm'⟩
    | inr hm =>
        intro Θ ιv ιt hιv hιt
        obtain ⟨m', hm'⟩ := s4ToLax_ty hm hιv hιt
        exact ⟨.inr _ m', .inr hm'⟩
    | case hs hl hr =>
        intro Θ ιv ιt hιv hιt
        obtain ⟨s', hs'⟩ := s4ToLax_ty hs hιv hιt
        obtain ⟨l', hl'⟩ := s4ToLax_ty hl (Θ := s4ToLaxTy _ :: Θ)
          (ιv := (· + 1) ∘ ιv) (ιt := liftRen ιt)
          (fun u B hu => hιv u B hu)
          (fun x B hx => by
            cases x with
            | zero => exact congrArg (Option.map s4ToLaxTy) hx
            | succ x => exact hιt x B hx)
        obtain ⟨r', hr'⟩ := s4ToLax_ty hr (Θ := s4ToLaxTy _ :: Θ)
          (ιv := (· + 1) ∘ ιv) (ιt := liftRen ιt)
          (fun u B hu => hιv u B hu)
          (fun x B hx => by
            cases x with
            | zero => exact congrArg (Option.map s4ToLaxTy) hx
            | succ x => exact hιt x B hx)
        exact ⟨.case s' l' r', .case hs' hl' hr'⟩
    | abort hm =>
        intro Θ ιv ιt hιv hιt
        obtain ⟨m', hm'⟩ := s4ToLax_ty hm hιv hιt
        exact ⟨.abort _ m', .abort hm'⟩
    | box hm =>
        intro Θ ιv _ hιv _
        exact s4ToLax_ty hm hιv (ιt := id) (fun _ _ hx => by simp at hx)
    | letbox hs hb =>
        intro Θ ιv ιt hιv hιt
        obtain ⟨s', hs'⟩ := s4ToLax_ty hs hιv hιt
        obtain ⟨b', hb'⟩ := s4ToLax_ty hb (Θ := s4ToLaxTy _ :: Θ)
          (ιv := liftRen ιv) (ιt := (· + 1) ∘ ιt)
          (fun u B hu => by
            cases u with
            | zero => exact congrArg (Option.map s4ToLaxTy) hu
            | succ u => exact hιv u B hu)
          (fun x B hx => hιt x B hx)
        exact ⟨_, hasLaxOnlyTy_subst1 hs' hb'⟩
    | dia he =>
        intro Θ ιv ιt hιv hιt
        obtain ⟨e', he'⟩ := s4ToLax_poss he hιv hιt
        exact ⟨.val e', .val he'⟩
    | val hl =>
        intro Θ ιv ιt hιv hιt
        obtain ⟨l', hl'⟩ := s4ToLax_lax hl hιv hιt
        exact ⟨.val l', .val hl'⟩

  /-- **Forgetful Collapse Soundness (Possibility):** every `IS4` possibility derivation collapses
  to a standalone Propositional Lax Logic lax derivation. -/
  theorem s4ToLax_poss {Δ Γ : Ctx} {E : PossTerm} {A : Ty} (h : HasPoss Δ Γ E A) :
      ∀ {Θ : LaxCtx} {ιv ιt : Nat → Nat},
        (∀ u B, Δ[u]? = some B → Θ[ιv u]? = some (s4ToLaxTy B)) →
        (∀ x B, Γ[x]? = some B → Θ[ιt x]? = some (s4ToLaxTy B)) →
        ∃ E', HasLaxOnlyExpr Θ E' (s4ToLaxTy A) := by
    cases h with
    | poss hm =>
        intro Θ ιv ιt hιv hιt
        obtain ⟨m', hm'⟩ := s4ToLax_ty hm hιv hιt
        exact ⟨.ret m', .ret hm'⟩
    | letdia hs he =>
        intro Θ ιv ιt hιv hιt
        obtain ⟨s', hs'⟩ := s4ToLax_ty hs hιv hιt
        obtain ⟨e', he'⟩ := s4ToLax_poss he (Θ := s4ToLaxTy _ :: Θ)
          (ιv := (· + 1) ∘ ιv) (ιt := fun _ => 0)
          (fun u B hu => hιv u B hu)
          (fun x B hx => by
            cases x with
            | zero => exact congrArg (Option.map s4ToLaxTy) hx
            | succ x => simp at hx)
        exact ⟨.letval s' e', .letval hs' he'⟩
    | letboxP hs he =>
        intro Θ ιv ιt hιv hιt
        obtain ⟨s', hs'⟩ := s4ToLax_ty hs hιv hιt
        obtain ⟨e', he'⟩ := s4ToLax_poss he (Θ := s4ToLaxTy _ :: Θ)
          (ιv := liftRen ιv) (ιt := (· + 1) ∘ ιt)
          (fun u B hu => by
            cases u with
            | zero => exact congrArg (Option.map s4ToLaxTy) hu
            | succ u => exact hιv u B hu)
          (fun x B hx => hιt x B hx)
        exact ⟨_, hasLaxOnlyExpr_subst1 hs' he'⟩

  /-- **Forgetful Collapse Soundness (Lax).** -/
  theorem s4ToLax_lax {Δ Γ : Ctx} {L : LaxTerm} {A : Ty} (h : HasLax Δ Γ L A) :
      ∀ {Θ : LaxCtx} {ιv ιt : Nat → Nat},
        (∀ u B, Δ[u]? = some B → Θ[ιv u]? = some (s4ToLaxTy B)) →
        (∀ x B, Γ[x]? = some B → Θ[ιt x]? = some (s4ToLaxTy B)) →
        ∃ L', HasLaxOnlyExpr Θ L' (s4ToLaxTy A) := by
    cases h with
    | ret hm =>
        intro Θ ιv ιt hιv hιt
        obtain ⟨m', hm'⟩ := s4ToLax_ty hm hιv hιt
        exact ⟨.ret m', .ret hm'⟩
    | letval hs hl =>
        intro Θ ιv ιt hιv hιt
        obtain ⟨s', hs'⟩ := s4ToLax_ty hs hιv hιt
        obtain ⟨l', hl'⟩ := s4ToLax_lax hl (Θ := s4ToLaxTy _ :: Θ)
          (ιv := (· + 1) ∘ ιv) (ιt := liftRen ιt)
          (fun u B hu => hιv u B hu)
          (fun x B hx => by
            cases x with
            | zero => exact congrArg (Option.map s4ToLaxTy) hx
            | succ x => exact hιt x B hx)
        exact ⟨.letval s' l', .letval hs' hl'⟩
    | letboxL hs hl =>
        intro Θ ιv ιt hιv hιt
        obtain ⟨s', hs'⟩ := s4ToLax_ty hs hιv hιt
        obtain ⟨l', hl'⟩ := s4ToLax_lax hl (Θ := s4ToLaxTy _ :: Θ)
          (ιv := liftRen ιv) (ιt := (· + 1) ∘ ιt)
          (fun u B hu => by
            cases u with
            | zero => exact congrArg (Option.map s4ToLaxTy) hu
            | succ u => exact hιv u B hu)
          (fun x B hx => hιt x B hx)
        exact ⟨_, hasLaxOnlyExpr_subst1 hs' hl'⟩
end

/-- **Pfenning–Davies §5.3 Faithfulness Theorem (Truth Judgment):**
Propositional Lax Logic `Γ ⊢_lax A` is provable if and only if its `◯A ↦ ◇□A*` translation
`Γ* ; · ⊢_S4 A*` is provable in dual-context intuitionistic `S4`. -/
theorem lax_embedding_faithful_truth (Γ : LaxCtx) (A : LaxTy) :
    (∃ M, HasLaxOnlyTy Γ M A) ↔ (∃ N, HasTy (Γ.map laxToS4Ty) [] N (laxToS4Ty A)) := by
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨laxToS4Term M, laxToS4_ty hM⟩
  · rintro ⟨N, hN⟩
    have hinv : ∀ (u : Nat) (B : Ty), (Γ.map laxToS4Ty)[u]? = some B → Γ[u]? = some (s4ToLaxTy B) := by
      intro u B hu
      simp only [List.getElem?_map] at hu
      cases hΓ : Γ[u]? with
      | none => simp [hΓ] at hu
      | some B₀ =>
          simp only [hΓ, Option.map_some, Option.some.injEq] at hu
          subst hu
          rw [s4ToLaxTy_laxToS4Ty]
    obtain ⟨M, hM⟩ := s4ToLax_ty hN (Θ := Γ) (ιv := id) (ιt := id) hinv
      (fun _ _ hx => by simp at hx)
    rw [s4ToLaxTy_laxToS4Ty] at hM
    exact ⟨M, hM⟩

/-- **Pfenning–Davies §5.3 Faithfulness Theorem (Lax Judgment):**
`Γ ⊢_lax A lax` is provable if and only if `Γ* ; · ⊢_S4 □A* poss` is provable in `IS4`. -/
theorem lax_embedding_faithful_lax (Γ : LaxCtx) (A : LaxTy) :
    (∃ E, HasLaxOnlyExpr Γ E A) ↔
      (∃ F, HasPoss (Γ.map laxToS4Ty) [] F (.box (laxToS4Ty A))) := by
  constructor
  · rintro ⟨E, hE⟩
    exact ⟨laxToS4Expr E, laxToS4_expr hE⟩
  · rintro ⟨F, hF⟩
    have hinv : ∀ (u : Nat) (B : Ty), (Γ.map laxToS4Ty)[u]? = some B → Γ[u]? = some (s4ToLaxTy B) := by
      intro u B hu
      simp only [List.getElem?_map] at hu
      cases hΓ : Γ[u]? with
      | none => simp [hΓ] at hu
      | some B₀ =>
          simp only [hΓ, Option.map_some, Option.some.injEq] at hu
          subst hu
          rw [s4ToLaxTy_laxToS4Ty]
    obtain ⟨E, hE⟩ := s4ToLax_poss hF (Θ := Γ) (ιv := id) (ιt := id) hinv
      (fun _ _ hx => by simp at hx)
    simp only [s4ToLaxTy, s4ToLaxTy_laxToS4Ty] at hE
    exact ⟨E, hE⟩

/-! ## 3. Strong Monad Structure of `◯` (`return`, `bind`, `join`, `map`, `strength`) -/

/-- Strong monad `return : A → ◯A` for the lax modality. -/
def laxReturnTerm (A : Ty) : Term :=
  .lam A (.val (.ret (.tvar 0)))

/-- Strong monad `bind : ◯A → (A → ◯B) → ◯B` for the lax modality. -/
def laxBindTerm (A B : Ty) : Term :=
  .lam (.lax A)
    (.lam (.arr A (.lax B))
      (.val (.letval (.tvar 1)
        (.letval (.app (.tvar 1) (.tvar 0))
          (.ret (.tvar 0))))))

/-- Monad multiplication `join : ◯◯A → ◯A` for the lax modality. -/
def laxJoinTerm (A : Ty) : Term :=
  .lam (.lax (.lax A))
    (.val (.letval (.tvar 0) (.letval (.tvar 0) (.ret (.tvar 0)))))

/-- Functorial action `map : (A → B) → ◯A → ◯B` for the lax modality. -/
def laxMapTerm (A B : Ty) : Term :=
  .lam (.arr A B)
    (.lam (.lax A)
      (.val (.letval (.tvar 0) (.ret (.app (.tvar 2) (.tvar 0))))))

/-- Tensorial strength `strength : A × ◯B → ◯(A × B)` for the lax modality (provable because
`◯E` preserves the outer truth context `Γ`, unlike `◇E`). -/
def laxStrengthTerm (A B : Ty) : Term :=
  .lam (.prod A (.lax B))
    (.val (.letval (.snd (.tvar 0))
      (.ret (.pair (.fst (.tvar 1)) (.tvar 0)))))

/-- **Strong Monad Typing Theorem for `◯` (`lax_strong_monad_typing`):**
`return`, `bind`, `join`, `map`, and `strength` are all well-typed in every dual context `Δ ; Γ`. -/
theorem lax_strong_monad_typing (Δ Γ : Ctx) (A B : Ty) :
    HasTy Δ Γ (laxReturnTerm A) (.arr A (.lax A)) ∧
    HasTy Δ Γ (laxBindTerm A B) (.arr (.lax A) (.arr (.arr A (.lax B)) (.lax B))) ∧
    HasTy Δ Γ (laxJoinTerm A) (.arr (.lax (.lax A)) (.lax A)) ∧
    HasTy Δ Γ (laxMapTerm A B) (.arr (.arr A B) (.arr (.lax A) (.lax B))) ∧
    HasTy Δ Γ (laxStrengthTerm A B) (.arr (.prod A (.lax B)) (.lax (.prod A B))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact .lam (.val (.ret (.tvar rfl)))
  · exact .lam (.lam (.val (.letval (.tvar rfl)
      (.letval (.app (.tvar rfl) (.tvar rfl)) (.ret (.tvar rfl))))))
  · exact .lam (.val (.letval (.tvar rfl) (.letval (.tvar rfl) (.ret (.tvar rfl)))))
  · exact .lam (.lam (.val (.letval (.tvar rfl) (.ret (.app (.tvar rfl) (.tvar rfl))))))
  · exact .lam (.val (.letval (.snd (.tvar rfl)) (.ret (.pair (.fst (.tvar rfl)) (.tvar rfl)))))

/-! ## 4. Small-Step Reduction (`StepT`, `StepP`, `StepL`), Local Soundness & Completeness -/

mutual
  /-- Small-step `β`-reduction on `Term` (local soundness rules for `→`, `×`, `∨`, `□`, plus all
  congruence rules). -/
  inductive StepT : Term → Term → Prop where
    -- `→` local soundness (`β`).
    | app_lam (A : Ty) (body arg : Term) :
        StepT (.app (.lam A body) arg) (substTT arg body)
    -- `×` local soundness (`β₁`).
    | fst_pair (a b : Term) : StepT (.fst (.pair a b)) a
    -- `×` local soundness (`β₂`).
    | snd_pair (a b : Term) : StepT (.snd (.pair a b)) b
    -- `∨` local soundness (`β₁`).
    | case_inl (B : Ty) (m l r : Term) :
        StepT (.case (.inl B m) l r) (substTT m l)
    -- `∨` local soundness (`β₂`).
    | case_inr (A : Ty) (m l r : Term) :
        StepT (.case (.inr A m) l r) (substTT m r)
    -- `□` local soundness (`β`): unboxing a boxed term performs validity substitution.
    | letbox_box (m body : Term) :
        StepT (.letbox (.box m) body) (substVT m body)
    -- Congruence under `lam`.
    | lam_cong {A : Ty} {b b' : Term} : StepT b b' → StepT (.lam A b) (.lam A b')
    -- Congruence in function position of `app`.
    | app_l {f f' a : Term} : StepT f f' → StepT (.app f a) (.app f' a)
    -- Congruence in argument position of `app`.
    | app_r {f a a' : Term} : StepT a a' → StepT (.app f a) (.app f a')
    -- Congruence in left component of `pair`.
    | pair_l {a a' b : Term} : StepT a a' → StepT (.pair a b) (.pair a' b)
    -- Congruence in right component of `pair`.
    | pair_r {a b b' : Term} : StepT b b' → StepT (.pair a b) (.pair a b')
    -- Congruence under `fst`.
    | fst_cong {p p' : Term} : StepT p p' → StepT (.fst p) (.fst p')
    -- Congruence under `snd`.
    | snd_cong {p p' : Term} : StepT p p' → StepT (.snd p) (.snd p')
    -- Congruence under `inl`.
    | inl_cong {B : Ty} {m m' : Term} : StepT m m' → StepT (.inl B m) (.inl B m')
    -- Congruence under `inr`.
    | inr_cong {A : Ty} {m m' : Term} : StepT m m' → StepT (.inr A m) (.inr A m')
    -- Congruence in scrutinee of `case`.
    | case_s {s s' l r : Term} : StepT s s' → StepT (.case s l r) (.case s' l r)
    -- Congruence in left branch of `case`.
    | case_l {s l l' r : Term} : StepT l l' → StepT (.case s l r) (.case s l' r)
    -- Congruence in right branch of `case`.
    | case_r {s l r r' : Term} : StepT r r' → StepT (.case s l r) (.case s l r')
    -- Congruence under `abort`.
    | abort_cong {C : Ty} {m m' : Term} : StepT m m' → StepT (.abort C m) (.abort C m')
    -- Congruence under `box`.
    | box_cong {m m' : Term} : StepT m m' → StepT (.box m) (.box m')
    -- Congruence in scrutinee of `letbox`.
    | letbox_s {s s' b : Term} : StepT s s' → StepT (.letbox s b) (.letbox s' b)
    -- Congruence in body of `letbox`.
    | letbox_b {s b b' : Term} : StepT b b' → StepT (.letbox s b) (.letbox s b')
    -- Congruence under `dia`.
    | dia_cong {e e' : PossTerm} : StepP e e' → StepT (.dia e) (.dia e')
    -- Congruence under `val`.
    | val_cong {l l' : LaxTerm} : StepL l l' → StepT (.val l) (.val l')

  /-- Small-step `β`-reduction on `PossTerm` (local soundness for `◇` and `□` in possibility). -/
  inductive StepP : PossTerm → PossTerm → Prop where
    -- `◇` local soundness (`β`): `let dia x = dia E in F ↦ ⟨E/x⟩F`.
    | letdia_dia (e f : PossTerm) : StepP (.letdia (.dia e) f) (substPoss e f)
    -- `□` local soundness in possibility (`β`).
    | letboxP_box (m : Term) (e : PossTerm) : StepP (.letboxP (.box m) e) (substVP m e)
    -- Congruence under `poss`.
    | poss_cong {m m' : Term} : StepT m m' → StepP (.poss m) (.poss m')
    -- Congruence in scrutinee of `letdia`.
    | letdia_s {s s' : Term} {e : PossTerm} : StepT s s' → StepP (.letdia s e) (.letdia s' e)
    -- Congruence in body of `letdia`.
    | letdia_e {s : Term} {e e' : PossTerm} : StepP e e' → StepP (.letdia s e) (.letdia s e')
    -- Congruence in scrutinee of `letboxP`.
    | letboxP_s {s s' : Term} {e : PossTerm} : StepT s s' → StepP (.letboxP s e) (.letboxP s' e)
    -- Congruence in body of `letboxP`.
    | letboxP_e {s : Term} {e e' : PossTerm} : StepP e e' → StepP (.letboxP s e) (.letboxP s e')

  /-- Small-step `β`-reduction on `LaxTerm` (local soundness for `◯` and `□` in lax truth). -/
  inductive StepL : LaxTerm → LaxTerm → Prop where
    -- `◯` local soundness (`β`): `let val x = val L₁ in L₂ ↦ {L₁/x}L₂`.
    | letval_val (l₁ l₂ : LaxTerm) : StepL (.letval (.val l₁) l₂) (substLax l₁ l₂)
    -- `□` local soundness in lax truth (`β`).
    | letboxL_box (m : Term) (l : LaxTerm) : StepL (.letboxL (.box m) l) (substVL m l)
    -- Congruence under `ret`.
    | ret_cong {m m' : Term} : StepT m m' → StepL (.ret m) (.ret m')
    -- Congruence in scrutinee of `letval`.
    | letval_s {s s' : Term} {l : LaxTerm} : StepT s s' → StepL (.letval s l) (.letval s' l)
    -- Congruence in body of `letval`.
    | letval_l {s : Term} {l l' : LaxTerm} : StepL l l' → StepL (.letval s l) (.letval s l')
    -- Congruence in scrutinee of `letboxL`.
    | letboxL_s {s s' : Term} {l : LaxTerm} : StepT s s' → StepL (.letboxL s l) (.letboxL s' l)
    -- Congruence in body of `letboxL`.
    | letboxL_l {s : Term} {l l' : LaxTerm} : StepL l l' → StepL (.letboxL s l) (.letboxL s l')
end

/-- Reflexive-transitive closure of `StepT`. -/
inductive MultiStepT : Term → Term → Prop where
  -- Zero steps.
  | refl (M : Term) : MultiStepT M M
  -- Prepend one step.
  | step {M₁ M₂ M₃ : Term} : StepT M₁ M₂ → MultiStepT M₂ M₃ → MultiStepT M₁ M₃

/-- Reflexive-transitive closure of `StepP`. -/
inductive MultiStepP : PossTerm → PossTerm → Prop where
  -- Zero steps.
  | refl (E : PossTerm) : MultiStepP E E
  -- Prepend one step.
  | step {E₁ E₂ E₃ : PossTerm} : StepP E₁ E₂ → MultiStepP E₂ E₃ → MultiStepP E₁ E₃

/-- Reflexive-transitive closure of `StepL`. -/
inductive MultiStepL : LaxTerm → LaxTerm → Prop where
  -- Zero steps.
  | refl (L : LaxTerm) : MultiStepL L L
  -- Prepend one step.
  | step {L₁ L₂ L₃ : LaxTerm} : StepL L₁ L₂ → MultiStepL L₂ L₃ → MultiStepL L₁ L₃

/-- Transitivity of `MultiStepT`. -/
theorem MultiStepT.trans {M₁ M₂ M₃ : Term}
    (h₁ : MultiStepT M₁ M₂) (h₂ : MultiStepT M₂ M₃) : MultiStepT M₁ M₃ := by
  induction h₁ with
  | refl => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

/-- Lift a single `StepT` into `MultiStepT`. -/
theorem MultiStepT.single {M₁ M₂ : Term} (h : StepT M₁ M₂) : MultiStepT M₁ M₂ :=
  .step h (.refl _)

/-- Transitivity of `MultiStepP`. -/
theorem MultiStepP.trans {E₁ E₂ E₃ : PossTerm}
    (h₁ : MultiStepP E₁ E₂) (h₂ : MultiStepP E₂ E₃) : MultiStepP E₁ E₃ := by
  induction h₁ with
  | refl => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

/-- Transitivity of `MultiStepL`. -/
theorem MultiStepL.trans {L₁ L₂ L₃ : LaxTerm}
    (h₁ : MultiStepL L₁ L₂) (h₂ : MultiStepL L₂ L₃) : MultiStepL L₁ L₃ := by
  induction h₁ with
  | refl => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

/-- Congruence of `MultiStepT` under `app` (function position). -/
theorem MultiStepT.app_l {f f' a : Term} (h : MultiStepT f f') :
    MultiStepT (.app f a) (.app f' a) := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.app_l hs) ih

/-- Congruence of `MultiStepT` under `app` (argument position). -/
theorem MultiStepT.app_r {f a a' : Term} (h : MultiStepT a a') :
    MultiStepT (.app f a) (.app f a') := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.app_r hs) ih

/-- Congruence of `MultiStepT` under `box`. -/
theorem MultiStepT.box_cong {m m' : Term} (h : MultiStepT m m') :
    MultiStepT (.box m) (.box m') := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.box_cong hs) ih

/-- Congruence of `MultiStepT` under `dia`. -/
theorem MultiStepT.dia_cong {e e' : PossTerm} (h : MultiStepP e e') :
    MultiStepT (.dia e) (.dia e') := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.dia_cong hs) ih

/-- Congruence of `MultiStepT` under `val`. -/
theorem MultiStepT.val_cong {l l' : LaxTerm} (h : MultiStepL l l') :
    MultiStepT (.val l) (.val l') := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.val_cong hs) ih

/-- Congruence of `MultiStepT` under `lam`. -/
theorem MultiStepT.lam_cong {A : Ty} {b b' : Term} (h : MultiStepT b b') :
    MultiStepT (.lam A b) (.lam A b') := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.lam_cong hs) ih

/-- Congruence of `MultiStepT` under `pair` (left). -/
theorem MultiStepT.pair_l {a a' b : Term} (h : MultiStepT a a') :
    MultiStepT (.pair a b) (.pair a' b) := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.pair_l hs) ih

/-- Congruence of `MultiStepT` under `pair` (right). -/
theorem MultiStepT.pair_r {a b b' : Term} (h : MultiStepT b b') :
    MultiStepT (.pair a b) (.pair a b') := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.pair_r hs) ih

/-- Congruence of `MultiStepT` under `fst`. -/
theorem MultiStepT.fst_cong {p p' : Term} (h : MultiStepT p p') :
    MultiStepT (.fst p) (.fst p') := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.fst_cong hs) ih

/-- Congruence of `MultiStepT` under `snd`. -/
theorem MultiStepT.snd_cong {p p' : Term} (h : MultiStepT p p') :
    MultiStepT (.snd p) (.snd p') := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.snd_cong hs) ih

/-- Congruence of `MultiStepT` under `inl`. -/
theorem MultiStepT.inl_cong {B : Ty} {m m' : Term} (h : MultiStepT m m') :
    MultiStepT (.inl B m) (.inl B m') := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.inl_cong hs) ih

/-- Congruence of `MultiStepT` under `inr`. -/
theorem MultiStepT.inr_cong {A : Ty} {m m' : Term} (h : MultiStepT m m') :
    MultiStepT (.inr A m) (.inr A m') := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.inr_cong hs) ih

/-- Congruence of `MultiStepT` under `case`. -/
theorem MultiStepT.case_cong {s s' l l' r r' : Term}
    (hs : MultiStepT s s') (hl : MultiStepT l l') (hr : MultiStepT r r') :
    MultiStepT (.case s l r) (.case s' l' r') := by
  have h1 : MultiStepT (.case s l r) (.case s' l r) := by
    induction hs with
    | refl => exact .refl _
    | step h _ ih => exact .step (.case_s h) ih
  have h2 : MultiStepT (.case s' l r) (.case s' l' r) := by
    clear h1 hs
    induction hl with
    | refl => exact .refl _
    | step h _ ih => exact .step (.case_l h) ih
  have h3 : MultiStepT (.case s' l' r) (.case s' l' r') := by
    clear h1 h2 hs hl
    induction hr with
    | refl => exact .refl _
    | step h _ ih => exact .step (.case_r h) ih
  exact (h1.trans h2).trans h3

/-- Congruence of `MultiStepT` under `abort`. -/
theorem MultiStepT.abort_cong {C : Ty} {m m' : Term} (h : MultiStepT m m') :
    MultiStepT (.abort C m) (.abort C m') := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.abort_cong hs) ih

/-- Congruence of `MultiStepT` under `letbox`. -/
theorem MultiStepT.letbox_cong {s s' b b' : Term}
    (hs : MultiStepT s s') (hb : MultiStepT b b') :
    MultiStepT (.letbox s b) (.letbox s' b') := by
  have h1 : MultiStepT (.letbox s b) (.letbox s' b) := by
    induction hs with
    | refl => exact .refl _
    | step h _ ih => exact .step (.letbox_s h) ih
  have h2 : MultiStepT (.letbox s' b) (.letbox s' b') := by
    clear h1 hs
    induction hb with
    | refl => exact .refl _
    | step h _ ih => exact .step (.letbox_b h) ih
  exact h1.trans h2

/-- Congruence of `MultiStepP` under `poss`. -/
theorem MultiStepP.poss_cong {m m' : Term} (h : MultiStepT m m') :
    MultiStepP (.poss m) (.poss m') := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.poss_cong hs) ih

/-- Congruence of `MultiStepP` under `letdia`. -/
theorem MultiStepP.letdia_cong {s s' : Term} {e e' : PossTerm}
    (hs : MultiStepT s s') (he : MultiStepP e e') :
    MultiStepP (.letdia s e) (.letdia s' e') := by
  have h1 : MultiStepP (.letdia s e) (.letdia s' e) := by
    induction hs with
    | refl => exact .refl _
    | step h _ ih => exact .step (.letdia_s h) ih
  have h2 : MultiStepP (.letdia s' e) (.letdia s' e') := by
    clear h1 hs
    induction he with
    | refl => exact .refl _
    | step h _ ih => exact .step (.letdia_e h) ih
  exact h1.trans h2

/-- Congruence of `MultiStepP` under `letboxP`. -/
theorem MultiStepP.letboxP_cong {s s' : Term} {e e' : PossTerm}
    (hs : MultiStepT s s') (he : MultiStepP e e') :
    MultiStepP (.letboxP s e) (.letboxP s' e') := by
  have h1 : MultiStepP (.letboxP s e) (.letboxP s' e) := by
    induction hs with
    | refl => exact .refl _
    | step h _ ih => exact .step (.letboxP_s h) ih
  have h2 : MultiStepP (.letboxP s' e) (.letboxP s' e') := by
    clear h1 hs
    induction he with
    | refl => exact .refl _
    | step h _ ih => exact .step (.letboxP_e h) ih
  exact h1.trans h2

/-- Congruence of `MultiStepL` under `ret`. -/
theorem MultiStepL.ret_cong {m m' : Term} (h : MultiStepT m m') :
    MultiStepL (.ret m) (.ret m') := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.ret_cong hs) ih

/-- Congruence of `MultiStepL` under `letval`. -/
theorem MultiStepL.letval_cong {s s' : Term} {l l' : LaxTerm}
    (hs : MultiStepT s s') (hl : MultiStepL l l') :
    MultiStepL (.letval s l) (.letval s' l') := by
  have h1 : MultiStepL (.letval s l) (.letval s' l) := by
    induction hs with
    | refl => exact .refl _
    | step h _ ih => exact .step (.letval_s h) ih
  have h2 : MultiStepL (.letval s' l) (.letval s' l') := by
    clear h1 hs
    induction hl with
    | refl => exact .refl _
    | step h _ ih => exact .step (.letval_l h) ih
  exact h1.trans h2

/-- Congruence of `MultiStepL` under `letboxL`. -/
theorem MultiStepL.letboxL_cong {s s' : Term} {l l' : LaxTerm}
    (hs : MultiStepT s s') (hl : MultiStepL l l') :
    MultiStepL (.letboxL s l) (.letboxL s' l') := by
  have h1 : MultiStepL (.letboxL s l) (.letboxL s' l) := by
    induction hs with
    | refl => exact .refl _
    | step h _ ih => exact .step (.letboxL_s h) ih
  have h2 : MultiStepL (.letboxL s' l) (.letboxL s' l') := by
    clear h1 hs
    induction hl with
    | refl => exact .refl _
    | step h _ ih => exact .step (.letboxL_l h) ih
  exact h1.trans h2

/-! ### Local Completeness (`η`-Expansions for `→`, `□`, `◇`, `◯`) -/

/-- `η`-expansion for implication `→`: `M ↦ λ (x : A). (shiftT M) x`. -/
def etaArr (A : Ty) (M : Term) : Term :=
  .lam A (.app (shiftTT M) (.tvar 0))

/-- `η`-expansion for necessity `□`: `M ↦ let box u = M in box u`. -/
def etaBox (M : Term) : Term :=
  .letbox M (.box (.vvar 0))

/-- `η`-expansion for possibility `◇`: `M ↦ dia (let dia x = M in poss x)`. -/
def etaDia (M : Term) : Term :=
  .dia (.letdia M (.poss (.tvar 0)))

/-- `η`-expansion for lax modality `◯`: `M ↦ val (let val x = M in ret x)`. -/
def etaLax (M : Term) : Term :=
  .val (.letval M (.ret (.tvar 0)))

/-- **Local Soundness & Local Completeness Theorem (Pfenning & Davies §§2–5):**
1. Local completeness (`η`): `etaArr`, `etaBox`, `etaDia`, and `etaLax` preserve typing for
   `→`, `□`, `◇`, and `◯`.
2. Local soundness (`β`) & `η`-canonical round-trip: applying `etaBox` to `box M`, `etaDia` to
   `dia E`, `etaLax` to `val L`, or `etaArr` to any argument `N` reduces directly back via
   `StepT`. -/
theorem local_soundness_and_completeness :
    (∀ {Δ Γ : Ctx} {M : Term} {A B : Ty},
      HasTy Δ Γ M (.arr A B) → HasTy Δ Γ (etaArr A M) (.arr A B)) ∧
    (∀ {Δ Γ : Ctx} {M : Term} {A : Ty},
      HasTy Δ Γ M (.box A) → HasTy Δ Γ (etaBox M) (.box A)) ∧
    (∀ {Δ Γ : Ctx} {M : Term} {A : Ty},
      HasTy Δ Γ M (.dia A) → HasTy Δ Γ (etaDia M) (.dia A)) ∧
    (∀ {Δ Γ : Ctx} {M : Term} {A : Ty},
      HasTy Δ Γ M (.lax A) → HasTy Δ Γ (etaLax M) (.lax A)) ∧
    (∀ (A : Ty) (M N : Term), StepT (.app (etaArr A M) N) (.app M N)) ∧
    (∀ (M : Term), StepT (etaBox (.box M)) (.box M)) ∧
    (∀ (E : PossTerm), StepT (etaDia (.dia E)) (.dia E)) ∧
    (∀ (L : LaxTerm), StepT (etaLax (.val L)) (.val L)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Δ Γ M A B hM
    exact .lam (.app (hasTy_weakenT A hM) (.tvar rfl))
  · intro Δ Γ M A hM
    exact .letbox hM (.box (.vvar rfl))
  · intro Δ Γ M A hM
    exact .dia (.letdia hM (.poss (.tvar rfl)))
  · intro Δ Γ M A hM
    exact .val (.letval hM (.ret (.tvar rfl)))
  · intro A M N
    have h := StepT.app_lam A (.app (shiftTT M) (.tvar 0)) N
    have hrew : substTT N (.app (shiftTT M) (.tvar 0)) = .app M N := by
      simp only [substTT, subT, consSub]
      exact congrArg (fun t => Term.app t N) (substTT_shiftTT N M)
    rwa [hrew] at h
  · intro M
    exact StepT.letbox_box M (.box (.vvar 0))
  · intro E
    have h := StepT.dia_cong (StepP.letdia_dia E (.poss (.tvar 0)))
    simpa [etaDia, substPoss_right_id] using h
  · intro L
    have h := StepT.val_cong (StepL.letval_val L (.ret (.tvar 0)))
    simpa [etaLax, substLax_right_id] using h

/-- **Operational Strong-Monad Laws for `◯` (`lax_strong_monad_laws`):**
1. Right unit: `bind (val L) return ↦* val L`.
2. Strength-return law: `strength (M, return N) ↦* val (ret (M, N))`. -/
theorem lax_strong_monad_laws (A B : Ty) (M N : Term) (L : LaxTerm) :
    MultiStepT (.app (.app (laxBindTerm A A) (.val L)) (laxReturnTerm A)) (.val L) ∧
    MultiStepT (.app (laxStrengthTerm A B) (.pair M (.app (laxReturnTerm B) N)))
      (.val (.ret (.pair M N))) := by
  constructor
  · have h1 : StepT (.app (.app (laxBindTerm A A) (.val L)) (laxReturnTerm A))
        (.app (substTT (.val L)
          (.lam (.arr A (.lax A))
            (.val (.letval (.tvar 1)
              (.letval (.app (.tvar 1) (.tvar 0)) (.ret (.tvar 0)))))))
          (laxReturnTerm A)) :=
      .app_l (.app_lam _ _ _)
    have h1' : MultiStepT (.app (.app (laxBindTerm A A) (.val L)) (laxReturnTerm A))
        (.val (.letval (.val L)
          (.letval (.app (laxReturnTerm A) (.tvar 0)) (.ret (.tvar 0))))) := by
      refine .step h1 ?_
      dsimp only [substTT, subT, subL, liftSubTT, consSub]
      refine .step (.app_lam _ _ _) ?_
      have hsub : substTT (laxReturnTerm A)
          (.val (.letval (shiftTT (.val L))
            (.letval (.app (shiftTT (.tvar 0)) (.tvar 0)) (.ret (.tvar 0))))) =
          .val (.letval (.val L)
            (.letval (.app (laxReturnTerm A) (.tvar 0)) (.ret (.tvar 0)))) := by
        simp only [substTT, subT, subL, liftSubTT, laxReturnTerm]
        congr 1
        congr 1
        exact substTT_shiftTT (laxReturnTerm A) (.val L)
      rw [hsub]
      exact .refl _
    have h2 : StepL (.letval (.app (laxReturnTerm A) (.tvar 0)) (.ret (.tvar 0)))
        (.letval (.val (.ret (.tvar 0))) (.ret (.tvar 0))) :=
      .letval_s (.app_lam _ _ _)
    have h3 : StepL (.letval (.val (.ret (.tvar 0))) (.ret (.tvar 0))) (.ret (.tvar 0)) :=
      .letval_val (.ret (.tvar 0)) (.ret (.tvar 0))
    have h4 : MultiStepT
        (.val (.letval (.val L)
          (.letval (.app (laxReturnTerm A) (.tvar 0)) (.ret (.tvar 0)))))
        (.val (.letval (.val L) (.ret (.tvar 0)))) :=
      .val_cong (.letval_cong (.refl _) (.step h2 (.step h3 (.refl _))))
    have h5 : StepT (.val (.letval (.val L) (.ret (.tvar 0)))) (.val L) := by
      have hs := StepT.val_cong (StepL.letval_val L (.ret (.tvar 0)))
      simpa [substLax_right_id] using hs
    exact (h1'.trans h4).trans (.single h5)
  · have h1 : StepT (.app (laxStrengthTerm A B) (.pair M (.app (laxReturnTerm B) N)))
        (.val (.letval (.snd (.pair M (.app (laxReturnTerm B) N)))
          (.ret (.pair (.fst (.pair (shiftTT M) (shiftTT (.app (laxReturnTerm B) N))))
            (.tvar 0))))) :=
      .app_lam _ _ _
    have h2 : MultiStepL
        (.letval (.snd (.pair M (.app (laxReturnTerm B) N)))
          (.ret (.pair (.fst (.pair (shiftTT M) (shiftTT (.app (laxReturnTerm B) N))))
            (.tvar 0))))
        (.letval (.val (.ret N))
          (.ret (.pair (shiftTT M) (.tvar 0)))) := by
      refine .letval_cong ?_ (.ret_cong (.pair_l (.single (.fst_pair _ _))))
      exact .step (.snd_pair _ _) (.single (.app_lam _ _ _))
    have h3 : StepL (.letval (.val (.ret N)) (.ret (.pair (shiftTT M) (.tvar 0))))
        (.ret (.pair M N)) := by
      have hs := StepL.letval_val (.ret N) (.ret (.pair (shiftTT M) (.tvar 0)))
      simpa [substLax, substTL, subL, subT, consSub, substTT_shiftTT] using hs
    exact .step h1 ((MultiStepT.val_cong h2).trans (.single (.val_cong h3)))

/-! ## 5. Subject Reduction (Type Preservation) -/

mutual
  /-- **Subject Reduction (Type Preservation — Truth):** single-step `StepT` preserves `HasTy`. -/
  theorem subject_reduction_T {Δ Γ : Ctx} {M M' : Term} {A : Ty}
      (h : HasTy Δ Γ M A) (hs : StepT M M') : HasTy Δ Γ M' A := by
    cases hs with
    | app_lam _ _ _ =>
        cases h with
        | app hf ha =>
            cases hf with
            | lam hb => exact truth_subst ha hb
    | fst_pair _ _ =>
        cases h with
        | fst hp => cases hp with | pair ha _ => exact ha
    | snd_pair _ _ =>
        cases h with
        | snd hp => cases hp with | pair _ hb => exact hb
    | case_inl _ _ _ _ =>
        cases h with
        | case hs hl _ => cases hs with | inl hm => exact truth_subst hm hl
    | case_inr _ _ _ _ =>
        cases h with
        | case hs _ hr => cases hs with | inr hm => exact truth_subst hm hr
    | letbox_box _ _ =>
        cases h with
        | letbox hs hb => cases hs with | box hm => exact validity_subst hm hb
    | lam_cong hstep =>
        cases h with | lam hb => exact .lam (subject_reduction_T hb hstep)
    | app_l hstep =>
        cases h with | app hf ha => exact .app (subject_reduction_T hf hstep) ha
    | app_r hstep =>
        cases h with | app hf ha => exact .app hf (subject_reduction_T ha hstep)
    | pair_l hstep =>
        cases h with | pair ha hb => exact .pair (subject_reduction_T ha hstep) hb
    | pair_r hstep =>
        cases h with | pair ha hb => exact .pair ha (subject_reduction_T hb hstep)
    | fst_cong hstep =>
        cases h with | fst hp => exact .fst (subject_reduction_T hp hstep)
    | snd_cong hstep =>
        cases h with | snd hp => exact .snd (subject_reduction_T hp hstep)
    | inl_cong hstep =>
        cases h with | inl hm => exact .inl (subject_reduction_T hm hstep)
    | inr_cong hstep =>
        cases h with | inr hm => exact .inr (subject_reduction_T hm hstep)
    | case_s hstep =>
        cases h with | case hs hl hr => exact .case (subject_reduction_T hs hstep) hl hr
    | case_l hstep =>
        cases h with | case hs hl hr => exact .case hs (subject_reduction_T hl hstep) hr
    | case_r hstep =>
        cases h with | case hs hl hr => exact .case hs hl (subject_reduction_T hr hstep)
    | abort_cong hstep =>
        cases h with | abort hm => exact .abort (subject_reduction_T hm hstep)
    | box_cong hstep =>
        cases h with | box hm => exact .box (subject_reduction_T hm hstep)
    | letbox_s hstep =>
        cases h with | letbox hs hb => exact .letbox (subject_reduction_T hs hstep) hb
    | letbox_b hstep =>
        cases h with | letbox hs hb => exact .letbox hs (subject_reduction_T hb hstep)
    | dia_cong hstep =>
        cases h with | dia he => exact .dia (subject_reduction_P he hstep)
    | val_cong hstep =>
        cases h with | val hl => exact .val (subject_reduction_L hl hstep)

  /-- **Subject Reduction (Type Preservation — Possibility):** single-step `StepP` preserves
  `HasPoss`. -/
  theorem subject_reduction_P {Δ Γ : Ctx} {E E' : PossTerm} {A : Ty}
      (h : HasPoss Δ Γ E A) (hs : StepP E E') : HasPoss Δ Γ E' A := by
    cases hs with
    | letdia_dia _ _ =>
        cases h with
        | letdia hs he => cases hs with | dia he₁ => exact poss_subst he₁ he
    | letboxP_box _ _ =>
        cases h with
        | letboxP hs he => cases hs with | box hm => exact validity_subst_poss hm he
    | poss_cong hstep =>
        cases h with | poss hm => exact .poss (subject_reduction_T hm hstep)
    | letdia_s hstep =>
        cases h with | letdia hs he => exact .letdia (subject_reduction_T hs hstep) he
    | letdia_e hstep =>
        cases h with | letdia hs he => exact .letdia hs (subject_reduction_P he hstep)
    | letboxP_s hstep =>
        cases h with | letboxP hs he => exact .letboxP (subject_reduction_T hs hstep) he
    | letboxP_e hstep =>
        cases h with | letboxP hs he => exact .letboxP hs (subject_reduction_P he hstep)

  /-- **Subject Reduction (Type Preservation — Lax Truth):** single-step `StepL` preserves
  `HasLax`. -/
  theorem subject_reduction_L {Δ Γ : Ctx} {L L' : LaxTerm} {A : Ty}
      (h : HasLax Δ Γ L A) (hs : StepL L L') : HasLax Δ Γ L' A := by
    cases hs with
    | letval_val _ _ =>
        cases h with
        | letval hs hl => cases hs with | val hl₁ => exact lax_subst hl₁ hl
    | letboxL_box _ _ =>
        cases h with
        | letboxL hs hl => cases hs with | box hm => exact validity_subst_lax hm hl
    | ret_cong hstep =>
        cases h with | ret hm => exact .ret (subject_reduction_T hm hstep)
    | letval_s hstep =>
        cases h with | letval hs hl => exact .letval (subject_reduction_T hs hstep) hl
    | letval_l hstep =>
        cases h with | letval hs hl => exact .letval hs (subject_reduction_L hl hstep)
    | letboxL_s hstep =>
        cases h with | letboxL hs hl => exact .letboxL (subject_reduction_T hs hstep) hl
    | letboxL_l hstep =>
        cases h with | letboxL hs hl => exact .letboxL hs (subject_reduction_L hl hstep)
end

/-- Multi-step Subject Reduction for `Term`. -/
theorem subject_reduction_multi_T {Δ Γ : Ctx} {M M' : Term} {A : Ty}
    (h : HasTy Δ Γ M A) (hm : MultiStepT M M') : HasTy Δ Γ M' A := by
  induction hm with
  | refl => exact h
  | step hs _ ih => exact ih (subject_reduction_T h hs)

/-- Multi-step Subject Reduction for `PossTerm`. -/
theorem subject_reduction_multi_P {Δ Γ : Ctx} {E E' : PossTerm} {A : Ty}
    (h : HasPoss Δ Γ E A) (hm : MultiStepP E E') : HasPoss Δ Γ E' A := by
  induction hm with
  | refl => exact h
  | step hs _ ih => exact ih (subject_reduction_P h hs)

/-- Multi-step Subject Reduction for `LaxTerm`. -/
theorem subject_reduction_multi_L {Δ Γ : Ctx} {L L' : LaxTerm} {A : Ty}
    (h : HasLax Δ Γ L A) (hm : MultiStepL L L') : HasLax Δ Γ L' A := by
  induction hm with
  | refl => exact h
  | step hs _ ih => exact ih (subject_reduction_L h hs)

/-! ## 6. Confluence via Takahashi's Parallel Reduction & Complete Development -/

mutual
  /-- Parallel reduction `M ⇒ M'` on `Term` (Takahashi 1995). -/
  inductive ParRedT : Term → Term → Prop where
    -- Reflexive truth variable.
    | tvar (x : Nat) : ParRedT (.tvar x) (.tvar x)
    -- Reflexive validity variable.
    | vvar (u : Nat) : ParRedT (.vvar u) (.vvar u)
    -- Congruence under `lam`.
    | lam {A : Ty} {b b' : Term} : ParRedT b b' → ParRedT (.lam A b) (.lam A b')
    -- Congruence under `app`.
    | app {f f' a a' : Term} : ParRedT f f' → ParRedT a a' → ParRedT (.app f a) (.app f' a')
    -- Parallel `→`-`β`.
    | app_lam {A : Ty} {b b' a a' : Term} :
        ParRedT b b' → ParRedT a a' → ParRedT (.app (.lam A b) a) (substTT a' b')
    -- Congruence under `pair`.
    | pair {a a' b b' : Term} : ParRedT a a' → ParRedT b b' → ParRedT (.pair a b) (.pair a' b')
    -- Congruence under `fst`.
    | fst {p p' : Term} : ParRedT p p' → ParRedT (.fst p) (.fst p')
    -- Parallel `×`-`β₁`.
    | fst_pair {a a' b : Term} : ParRedT a a' → ParRedT (.fst (.pair a b)) a'
    -- Congruence under `snd`.
    | snd {p p' : Term} : ParRedT p p' → ParRedT (.snd p) (.snd p')
    -- Parallel `×`-`β₂`.
    | snd_pair {a b b' : Term} : ParRedT b b' → ParRedT (.snd (.pair a b)) b'
    -- Congruence under `inl`.
    | inl {B : Ty} {m m' : Term} : ParRedT m m' → ParRedT (.inl B m) (.inl B m')
    -- Congruence under `inr`.
    | inr {A : Ty} {m m' : Term} : ParRedT m m' → ParRedT (.inr A m) (.inr A m')
    -- Congruence under `case`.
    | case {s s' l l' r r' : Term} :
        ParRedT s s' → ParRedT l l' → ParRedT r r' → ParRedT (.case s l r) (.case s' l' r')
    -- Parallel `∨`-`β₁`.
    | case_inl {B : Ty} {m m' l l' r : Term} :
        ParRedT m m' → ParRedT l l' → ParRedT (.case (.inl B m) l r) (substTT m' l')
    -- Parallel `∨`-`β₂`.
    | case_inr {A : Ty} {m m' l r r' : Term} :
        ParRedT m m' → ParRedT r r' → ParRedT (.case (.inr A m) l r) (substTT m' r')
    -- Congruence under `abort`.
    | abort {C : Ty} {m m' : Term} : ParRedT m m' → ParRedT (.abort C m) (.abort C m')
    -- Congruence under `box`.
    | box {m m' : Term} : ParRedT m m' → ParRedT (.box m) (.box m')
    -- Congruence under `letbox`.
    | letbox {s s' b b' : Term} :
        ParRedT s s' → ParRedT b b' → ParRedT (.letbox s b) (.letbox s' b')
    -- Parallel `□`-`β` (truth).
    | letbox_box {m m' b b' : Term} :
        ParRedT m m' → ParRedT b b' → ParRedT (.letbox (.box m) b) (substVT m' b')
    -- Congruence under `dia`.
    | dia {e e' : PossTerm} : ParRedP e e' → ParRedT (.dia e) (.dia e')
    -- Congruence under `val`.
    | val {l l' : LaxTerm} : ParRedL l l' → ParRedT (.val l) (.val l')

  /-- Parallel reduction `E ⇒ E'` on `PossTerm`. -/
  inductive ParRedP : PossTerm → PossTerm → Prop where
    -- Congruence under `poss`.
    | poss {m m' : Term} : ParRedT m m' → ParRedP (.poss m) (.poss m')
    -- Congruence under `letdia`.
    | letdia {s s' : Term} {e e' : PossTerm} :
        ParRedT s s' → ParRedP e e' → ParRedP (.letdia s e) (.letdia s' e')
    -- Parallel `◇`-`β`.
    | letdia_dia {e e' f f' : PossTerm} :
        ParRedP e e' → ParRedP f f' → ParRedP (.letdia (.dia e) f) (substPoss e' f')
    -- Congruence under `letboxP`.
    | letboxP {s s' : Term} {e e' : PossTerm} :
        ParRedT s s' → ParRedP e e' → ParRedP (.letboxP s e) (.letboxP s' e')
    -- Parallel `□`-`β` (possibility).
    | letboxP_box {m m' : Term} {e e' : PossTerm} :
        ParRedT m m' → ParRedP e e' → ParRedP (.letboxP (.box m) e) (substVP m' e')

  /-- Parallel reduction `L ⇒ L'` on `LaxTerm`. -/
  inductive ParRedL : LaxTerm → LaxTerm → Prop where
    -- Congruence under `ret`.
    | ret {m m' : Term} : ParRedT m m' → ParRedL (.ret m) (.ret m')
    -- Congruence under `letval`.
    | letval {s s' : Term} {l l' : LaxTerm} :
        ParRedT s s' → ParRedL l l' → ParRedL (.letval s l) (.letval s' l')
    -- Parallel `◯`-`β`.
    | letval_val {l₁ l₁' l₂ l₂' : LaxTerm} :
        ParRedL l₁ l₁' → ParRedL l₂ l₂' → ParRedL (.letval (.val l₁) l₂) (substLax l₁' l₂')
    -- Congruence under `letboxL`.
    | letboxL {s s' : Term} {l l' : LaxTerm} :
        ParRedT s s' → ParRedL l l' → ParRedL (.letboxL s l) (.letboxL s' l')
    -- Parallel `□`-`β` (lax).
    | letboxL_box {m m' : Term} {l l' : LaxTerm} :
        ParRedT m m' → ParRedL l l' → ParRedL (.letboxL (.box m) l) (substVL m' l')
end

mutual
  /-- Reflexivity of `ParRedT`. -/
  theorem parRedT_refl (M : Term) : ParRedT M M := by
    cases M with
    | tvar _ => exact .tvar _
    | vvar _ => exact .vvar _
    | lam _ b => exact .lam (parRedT_refl b)
    | app f a => exact .app (parRedT_refl f) (parRedT_refl a)
    | pair a b => exact .pair (parRedT_refl a) (parRedT_refl b)
    | fst p => exact .fst (parRedT_refl p)
    | snd p => exact .snd (parRedT_refl p)
    | inl _ m => exact .inl (parRedT_refl m)
    | inr _ m => exact .inr (parRedT_refl m)
    | case s l r => exact .case (parRedT_refl s) (parRedT_refl l) (parRedT_refl r)
    | abort _ m => exact .abort (parRedT_refl m)
    | box m => exact .box (parRedT_refl m)
    | letbox s b => exact .letbox (parRedT_refl s) (parRedT_refl b)
    | dia e => exact .dia (parRedP_refl e)
    | val l => exact .val (parRedL_refl l)

  /-- Reflexivity of `ParRedP`. -/
  theorem parRedP_refl (E : PossTerm) : ParRedP E E := by
    cases E with
    | poss m => exact .poss (parRedT_refl m)
    | letdia s e => exact .letdia (parRedT_refl s) (parRedP_refl e)
    | letboxP s e => exact .letboxP (parRedT_refl s) (parRedP_refl e)

  /-- Reflexivity of `ParRedL`. -/
  theorem parRedL_refl (L : LaxTerm) : ParRedL L L := by
    cases L with
    | ret m => exact .ret (parRedT_refl m)
    | letval s l => exact .letval (parRedT_refl s) (parRedL_refl l)
    | letboxL s l => exact .letboxL (parRedT_refl s) (parRedL_refl l)
end

mutual
  /-- Every small step `StepT` is a parallel reduction `ParRedT`. -/
  theorem stepT_to_parRedT {M M' : Term} (h : StepT M M') : ParRedT M M' := by
    cases h with
    | app_lam _ b a => exact .app_lam (parRedT_refl b) (parRedT_refl a)
    | fst_pair _ _ => exact .fst_pair (parRedT_refl _)
    | snd_pair _ _ => exact .snd_pair (parRedT_refl _)
    | case_inl _ m l _ => exact .case_inl (parRedT_refl m) (parRedT_refl l)
    | case_inr _ m _ r => exact .case_inr (parRedT_refl m) (parRedT_refl r)
    | letbox_box m b => exact .letbox_box (parRedT_refl m) (parRedT_refl b)
    | lam_cong hs => exact .lam (stepT_to_parRedT hs)
    | app_l hs => exact .app (stepT_to_parRedT hs) (parRedT_refl _)
    | app_r hs => exact .app (parRedT_refl _) (stepT_to_parRedT hs)
    | pair_l hs => exact .pair (stepT_to_parRedT hs) (parRedT_refl _)
    | pair_r hs => exact .pair (parRedT_refl _) (stepT_to_parRedT hs)
    | fst_cong hs => exact .fst (stepT_to_parRedT hs)
    | snd_cong hs => exact .snd (stepT_to_parRedT hs)
    | inl_cong hs => exact .inl (stepT_to_parRedT hs)
    | inr_cong hs => exact .inr (stepT_to_parRedT hs)
    | case_s hs => exact .case (stepT_to_parRedT hs) (parRedT_refl _) (parRedT_refl _)
    | case_l hs => exact .case (parRedT_refl _) (stepT_to_parRedT hs) (parRedT_refl _)
    | case_r hs => exact .case (parRedT_refl _) (parRedT_refl _) (stepT_to_parRedT hs)
    | abort_cong hs => exact .abort (stepT_to_parRedT hs)
    | box_cong hs => exact .box (stepT_to_parRedT hs)
    | letbox_s hs => exact .letbox (stepT_to_parRedT hs) (parRedT_refl _)
    | letbox_b hs => exact .letbox (parRedT_refl _) (stepT_to_parRedT hs)
    | dia_cong hs => exact .dia (stepP_to_parRedP hs)
    | val_cong hs => exact .val (stepL_to_parRedL hs)

  /-- Every small step `StepP` is a parallel reduction `ParRedP`. -/
  theorem stepP_to_parRedP {E E' : PossTerm} (h : StepP E E') : ParRedP E E' := by
    cases h with
    | letdia_dia e f => exact .letdia_dia (parRedP_refl e) (parRedP_refl f)
    | letboxP_box m e => exact .letboxP_box (parRedT_refl m) (parRedP_refl e)
    | poss_cong hs => exact .poss (stepT_to_parRedT hs)
    | letdia_s hs => exact .letdia (stepT_to_parRedT hs) (parRedP_refl _)
    | letdia_e hs => exact .letdia (parRedT_refl _) (stepP_to_parRedP hs)
    | letboxP_s hs => exact .letboxP (stepT_to_parRedT hs) (parRedP_refl _)
    | letboxP_e hs => exact .letboxP (parRedT_refl _) (stepP_to_parRedP hs)

  /-- Every small step `StepL` is a parallel reduction `ParRedL`. -/
  theorem stepL_to_parRedL {L L' : LaxTerm} (h : StepL L L') : ParRedL L L' := by
    cases h with
    | letval_val l₁ l₂ => exact .letval_val (parRedL_refl l₁) (parRedL_refl l₂)
    | letboxL_box m l => exact .letboxL_box (parRedT_refl m) (parRedL_refl l)
    | ret_cong hs => exact .ret (stepT_to_parRedT hs)
    | letval_s hs => exact .letval (stepT_to_parRedT hs) (parRedL_refl _)
    | letval_l hs => exact .letval (parRedT_refl _) (stepL_to_parRedL hs)
    | letboxL_s hs => exact .letboxL (stepT_to_parRedT hs) (parRedL_refl _)
    | letboxL_l hs => exact .letboxL (parRedT_refl _) (stepL_to_parRedL hs)
end

mutual
  /-- Every parallel reduction `ParRedT` decomposes into a `MultiStepT` sequence. -/
  theorem parRedT_to_multiStepT {M M' : Term} (h : ParRedT M M') : MultiStepT M M' := by
    cases h with
    | tvar _ => exact .refl _
    | vvar _ => exact .refl _
    | lam hb => exact .lam_cong (parRedT_to_multiStepT hb)
    | app hf ha =>
        exact (MultiStepT.app_l (parRedT_to_multiStepT hf)).trans
          (MultiStepT.app_r (parRedT_to_multiStepT ha))
    | @app_lam A b b' a a' hb ha =>
        have h1 : MultiStepT (.app (.lam A b) a) (.app (.lam A b') a') :=
          (MultiStepT.app_l (.lam_cong (parRedT_to_multiStepT hb))).trans
            (MultiStepT.app_r (parRedT_to_multiStepT ha))
        exact h1.trans (.single (.app_lam A b' a'))
    | pair ha hb =>
        exact (MultiStepT.pair_l (parRedT_to_multiStepT ha)).trans
          (MultiStepT.pair_r (parRedT_to_multiStepT hb))
    | fst hp => exact .fst_cong (parRedT_to_multiStepT hp)
    | fst_pair ha =>
        exact (MultiStepT.fst_cong (.pair_l (parRedT_to_multiStepT ha))).trans
          (.single (.fst_pair _ _))
    | snd hp => exact .snd_cong (parRedT_to_multiStepT hp)
    | snd_pair hb =>
        exact (MultiStepT.snd_cong (.pair_r (parRedT_to_multiStepT hb))).trans
          (.single (.snd_pair _ _))
    | inl hm => exact .inl_cong (parRedT_to_multiStepT hm)
    | inr hm => exact .inr_cong (parRedT_to_multiStepT hm)
    | case hs hl hr =>
        exact .case_cong (parRedT_to_multiStepT hs) (parRedT_to_multiStepT hl) (parRedT_to_multiStepT hr)
    | @case_inl B m m' l l' r hm hl =>
        have h1 : MultiStepT (.case (.inl B m) l r) (.case (.inl B m') l' r) :=
          MultiStepT.case_cong (.inl_cong (parRedT_to_multiStepT hm))
            (parRedT_to_multiStepT hl) (.refl r)
        exact h1.trans (.single (.case_inl B m' l' r))
    | @case_inr A m m' l r r' hm hr =>
        have h1 : MultiStepT (.case (.inr A m) l r) (.case (.inr A m') l r') :=
          MultiStepT.case_cong (.inr_cong (parRedT_to_multiStepT hm))
            (.refl l) (parRedT_to_multiStepT hr)
        exact h1.trans (.single (.case_inr A m' l r'))
    | abort hm => exact .abort_cong (parRedT_to_multiStepT hm)
    | box hm => exact .box_cong (parRedT_to_multiStepT hm)
    | letbox hs hb => exact .letbox_cong (parRedT_to_multiStepT hs) (parRedT_to_multiStepT hb)
    | letbox_box hm hb =>
        have h1 := MultiStepT.letbox_cong (.box_cong (parRedT_to_multiStepT hm))
          (parRedT_to_multiStepT hb)
        exact h1.trans (.single (.letbox_box _ _))
    | dia he => exact .dia_cong (parRedP_to_multiStepP he)
    | val hl => exact .val_cong (parRedL_to_multiStepL hl)

  /-- Every parallel reduction `ParRedP` decomposes into a `MultiStepP` sequence. -/
  theorem parRedP_to_multiStepP {E E' : PossTerm} (h : ParRedP E E') : MultiStepP E E' := by
    cases h with
    | poss hm => exact .poss_cong (parRedT_to_multiStepT hm)
    | letdia hs he => exact .letdia_cong (parRedT_to_multiStepT hs) (parRedP_to_multiStepP he)
    | letdia_dia he hf =>
        have h1 := MultiStepP.letdia_cong (.dia_cong (parRedP_to_multiStepP he))
          (parRedP_to_multiStepP hf)
        exact h1.trans (.step (.letdia_dia _ _) (.refl _))
    | letboxP hs he => exact .letboxP_cong (parRedT_to_multiStepT hs) (parRedP_to_multiStepP he)
    | letboxP_box hm he =>
        have h1 := MultiStepP.letboxP_cong (.box_cong (parRedT_to_multiStepT hm))
          (parRedP_to_multiStepP he)
        exact h1.trans (.step (.letboxP_box _ _) (.refl _))

  /-- Every parallel reduction `ParRedL` decomposes into a `MultiStepL` sequence. -/
  theorem parRedL_to_multiStepL {L L' : LaxTerm} (h : ParRedL L L') : MultiStepL L L' := by
    cases h with
    | ret hm => exact .ret_cong (parRedT_to_multiStepT hm)
    | letval hs hl => exact .letval_cong (parRedT_to_multiStepT hs) (parRedL_to_multiStepL hl)
    | letval_val h₁ h₂ =>
        have h1 := MultiStepL.letval_cong (.val_cong (parRedL_to_multiStepL h₁))
          (parRedL_to_multiStepL h₂)
        exact h1.trans (.step (.letval_val _ _) (.refl _))
    | letboxL hs hl => exact .letboxL_cong (parRedT_to_multiStepT hs) (parRedL_to_multiStepL hl)
    | letboxL_box hm hl =>
        have h1 := MultiStepL.letboxL_cong (.box_cong (parRedT_to_multiStepT hm))
          (parRedL_to_multiStepL hl)
        exact h1.trans (.step (.letboxL_box _ _) (.refl _))
end

mutual
  /-- Parallel reduction preserves truth-variable well-scopedness on `Term`. -/
  theorem parRedT_wellScoped {k : Nat} {M M' : Term}
      (hws : WellScopedT k M) (h : ParRedT M M') : WellScopedT k M' := by
    cases h with
    | tvar _ => exact hws
    | vvar _ => trivial
    | lam hb => dsimp only [WellScopedT] at hws ⊢; exact parRedT_wellScoped hws hb
    | app hf ha => exact ⟨parRedT_wellScoped hws.1 hf, parRedT_wellScoped hws.2 ha⟩
    | app_lam hb ha =>
        dsimp only [WellScopedT] at hws
        refine wellScopedT_sub (parRedT_wellScoped hws.1 hb) validSubClosed_vvar ?_
        intro x hx
        cases x with
        | zero => exact parRedT_wellScoped hws.2 ha
        | succ x => exact Nat.lt_of_succ_lt_succ hx
    | pair ha hb => exact ⟨parRedT_wellScoped hws.1 ha, parRedT_wellScoped hws.2 hb⟩
    | fst hp => dsimp only [WellScopedT] at hws ⊢; exact parRedT_wellScoped hws hp
    | fst_pair ha => dsimp only [WellScopedT] at hws; exact parRedT_wellScoped hws.1 ha
    | snd hp => dsimp only [WellScopedT] at hws ⊢; exact parRedT_wellScoped hws hp
    | snd_pair hb => dsimp only [WellScopedT] at hws; exact parRedT_wellScoped hws.2 hb
    | inl hm => dsimp only [WellScopedT] at hws ⊢; exact parRedT_wellScoped hws hm
    | inr hm => dsimp only [WellScopedT] at hws ⊢; exact parRedT_wellScoped hws hm
    | case hs hl hr =>
        exact ⟨parRedT_wellScoped hws.1 hs, parRedT_wellScoped hws.2.1 hl,
          parRedT_wellScoped hws.2.2 hr⟩
    | case_inl hm hl =>
        dsimp only [WellScopedT] at hws
        refine wellScopedT_sub (parRedT_wellScoped hws.2.1 hl) validSubClosed_vvar ?_
        intro x hx
        cases x with
        | zero => exact parRedT_wellScoped hws.1 hm
        | succ x => exact Nat.lt_of_succ_lt_succ hx
    | case_inr hm hr =>
        dsimp only [WellScopedT] at hws
        refine wellScopedT_sub (parRedT_wellScoped hws.2.2 hr) validSubClosed_vvar ?_
        intro x hx
        cases x with
        | zero => exact parRedT_wellScoped hws.1 hm
        | succ x => exact Nat.lt_of_succ_lt_succ hx
    | abort hm => dsimp only [WellScopedT] at hws ⊢; exact parRedT_wellScoped hws hm
    | box hm => dsimp only [WellScopedT] at hws ⊢; exact parRedT_wellScoped hws hm
    | letbox hs hb => exact ⟨parRedT_wellScoped hws.1 hs, parRedT_wellScoped hws.2 hb⟩
    | letbox_box hm hb =>
        dsimp only [WellScopedT] at hws
        exact wellScopedT_sub (parRedT_wellScoped hws.2 hb)
          (validSubClosed_cons (parRedT_wellScoped hws.1 hm) validSubClosed_vvar)
          (fun _ hx => hx)
    | dia he => dsimp only [WellScopedT] at hws ⊢; exact parRedP_wellScoped hws he
    | val hl => dsimp only [WellScopedT] at hws ⊢; exact parRedL_wellScoped hws hl

  /-- Parallel reduction preserves truth-variable well-scopedness on `PossTerm`. -/
  theorem parRedP_wellScoped {k : Nat} {E E' : PossTerm}
      (hws : WellScopedP k E) (h : ParRedP E E') : WellScopedP k E' := by
    cases h with
    | poss hm => exact parRedT_wellScoped hws hm
    | letdia hs he => exact ⟨parRedT_wellScoped hws.1 hs, parRedP_wellScoped hws.2 he⟩
    | letdia_dia he hf =>
        exact wellScopedP_substPoss (parRedP_wellScoped hws.1 he) (parRedP_wellScoped hws.2 hf)
    | letboxP hs he => exact ⟨parRedT_wellScoped hws.1 hs, parRedP_wellScoped hws.2 he⟩
    | letboxP_box hm he =>
        exact wellScopedP_sub (parRedP_wellScoped hws.2 he)
          (validSubClosed_cons (parRedT_wellScoped hws.1 hm) validSubClosed_vvar)
          (fun _ hx => hx)

  /-- Parallel reduction preserves truth-variable well-scopedness on `LaxTerm`. -/
  theorem parRedL_wellScoped {k : Nat} {L L' : LaxTerm}
      (hws : WellScopedL k L) (h : ParRedL L L') : WellScopedL k L' := by
    cases h with
    | ret hm => exact parRedT_wellScoped hws hm
    | letval hs hl => exact ⟨parRedT_wellScoped hws.1 hs, parRedL_wellScoped hws.2 hl⟩
    | letval_val h₁ h₂ =>
        exact wellScopedL_substLax (parRedL_wellScoped hws.1 h₁) (parRedL_wellScoped hws.2 h₂)
    | letboxL hs hl => exact ⟨parRedT_wellScoped hws.1 hs, parRedL_wellScoped hws.2 hl⟩
    | letboxL_box hm hl =>
        exact wellScopedL_sub (parRedL_wellScoped hws.2 hl)
          (validSubClosed_cons (parRedT_wellScoped hws.1 hm) validSubClosed_vvar)
          (fun _ hx => hx)
end

/-- Single-step `StepT` preserves truth-variable well-scopedness. -/
theorem stepT_wellScoped {k : Nat} {M M' : Term} (hws : WellScopedT k M) (hs : StepT M M') :
    WellScopedT k M' :=
  parRedT_wellScoped hws (stepT_to_parRedT hs)

/-- Renaming commutes with single truth substitution on `Term`. -/
theorem renT_substTT (ρv ρt : Nat → Nat) (a b : Term) :
    renT ρv ρt (substTT a b) = substTT (renT ρv ρt a) (renT ρv (liftRen ρt) b) := by
  simp only [substTT, renT_subT validSubClosed_vvar, subT_renT]
  have ht : (fun x => renT ρv ρt (consSub a Term.tvar x)) =
      consSub (renT ρv ρt a) Term.tvar ∘ liftRen ρt := by
    funext x; cases x <;> rfl
  rw [ht]; rfl

/-- Renaming commutes with single validity substitution on `Term`. -/
theorem renT_substVT (ρv ρt : Nat → Nat) {m : Term} (hm : WellScopedT 0 m) (b : Term) :
    renT ρv ρt (substVT m b) = substVT (renT ρv id m) (renT (liftRen ρv) ρt b) := by
  simp only [substVT, renT_subT (validSubClosed_cons hm validSubClosed_vvar), subT_renT]
  have hv : (fun u => renT ρv id (consSub m Term.vvar u)) =
      consSub (renT ρv id m) Term.vvar ∘ liftRen ρv := by
    funext u; cases u <;> rfl
  rw [hv]; rfl

/-- Renaming commutes with single validity substitution on `PossTerm`. -/
theorem renP_substVP (ρv ρt : Nat → Nat) {m : Term} (hm : WellScopedT 0 m) (e : PossTerm) :
    renP ρv ρt (substVP m e) = substVP (renT ρv id m) (renP (liftRen ρv) ρt e) := by
  simp only [substVP, renP_subP (validSubClosed_cons hm validSubClosed_vvar), subP_renP]
  have hv : (fun u => renT ρv id (consSub m Term.vvar u)) =
      consSub (renT ρv id m) Term.vvar ∘ liftRen ρv := by
    funext u; cases u <;> rfl
  rw [hv]; rfl

/-- Renaming commutes with single validity substitution on `LaxTerm`. -/
theorem renL_substVL (ρv ρt : Nat → Nat) {m : Term} (hm : WellScopedT 0 m) (l : LaxTerm) :
    renL ρv ρt (substVL m l) = substVL (renT ρv id m) (renL (liftRen ρv) ρt l) := by
  simp only [substVL, renL_subL (validSubClosed_cons hm validSubClosed_vvar), subL_renL]
  have hv : (fun u => renT ρv id (consSub m Term.vvar u)) =
      consSub (renT ρv id m) Term.vvar ∘ liftRen ρv := by
    funext u; cases u <;> rfl
  rw [hv]; rfl

mutual
  /-- Renaming preserves parallel reduction on well-scoped `Term`. -/
  theorem parRedT_ren {k : Nat} {ρv ρt : Nat → Nat} {M M' : Term}
      (hws : WellScopedT k M) (h : ParRedT M M') :
      ParRedT (renT ρv ρt M) (renT ρv ρt M') := by
    cases h with
    | tvar _ => exact .tvar _
    | vvar _ => exact .vvar _
    | lam hb => exact .lam (parRedT_ren hws hb)
    | app hf ha => exact .app (parRedT_ren hws.1 hf) (parRedT_ren hws.2 ha)
    | app_lam hb ha =>
        rw [renT_substTT]
        exact .app_lam (parRedT_ren hws.1 hb) (parRedT_ren hws.2 ha)
    | pair ha hb => exact .pair (parRedT_ren hws.1 ha) (parRedT_ren hws.2 hb)
    | fst hp => exact .fst (parRedT_ren hws hp)
    | fst_pair ha => exact .fst_pair (parRedT_ren hws.1 ha)
    | snd hp => exact .snd (parRedT_ren hws hp)
    | snd_pair hb => exact .snd_pair (parRedT_ren hws.2 hb)
    | inl hm => exact .inl (parRedT_ren hws hm)
    | inr hm => exact .inr (parRedT_ren hws hm)
    | case hs hl hr =>
        exact .case (parRedT_ren hws.1 hs) (parRedT_ren hws.2.1 hl) (parRedT_ren hws.2.2 hr)
    | case_inl hm hl =>
        rw [renT_substTT]
        exact .case_inl (parRedT_ren hws.1 hm) (parRedT_ren hws.2.1 hl)
    | case_inr hm hr =>
        rw [renT_substTT]
        exact .case_inr (parRedT_ren hws.1 hm) (parRedT_ren hws.2.2 hr)
    | abort hm => exact .abort (parRedT_ren hws hm)
    | box hm => exact .box (parRedT_ren hws hm)
    | letbox hs hb => exact .letbox (parRedT_ren hws.1 hs) (parRedT_ren hws.2 hb)
    | letbox_box hm hb =>
        rw [renT_substVT ρv ρt (parRedT_wellScoped hws.1 hm)]
        exact .letbox_box (parRedT_ren hws.1 hm) (parRedT_ren hws.2 hb)
    | dia he => exact .dia (parRedP_ren hws he)
    | val hl => exact .val (parRedL_ren hws hl)

  /-- Renaming preserves parallel reduction on well-scoped `PossTerm`. -/
  theorem parRedP_ren {k : Nat} {ρv ρt : Nat → Nat} {E E' : PossTerm}
      (hws : WellScopedP k E) (h : ParRedP E E') :
      ParRedP (renP ρv ρt E) (renP ρv ρt E') := by
    cases h with
    | poss hm => exact .poss (parRedT_ren hws hm)
    | letdia hs he => exact .letdia (parRedT_ren hws.1 hs) (parRedP_ren hws.2 he)
    | letdia_dia he hf =>
        rw [renP_substPoss (parRedP_wellScoped hws.2 hf)]
        exact .letdia_dia (parRedP_ren hws.1 he) (parRedP_ren hws.2 hf)
    | letboxP hs he => exact .letboxP (parRedT_ren hws.1 hs) (parRedP_ren hws.2 he)
    | letboxP_box hm he =>
        rw [renP_substVP ρv ρt (parRedT_wellScoped hws.1 hm)]
        exact .letboxP_box (parRedT_ren hws.1 hm) (parRedP_ren hws.2 he)

  /-- Renaming preserves parallel reduction on well-scoped `LaxTerm`. -/
  theorem parRedL_ren {k : Nat} {ρv ρt : Nat → Nat} {L L' : LaxTerm}
      (hws : WellScopedL k L) (h : ParRedL L L') :
      ParRedL (renL ρv ρt L) (renL ρv ρt L') := by
    cases h with
    | ret hm => exact .ret (parRedT_ren hws hm)
    | letval hs hl => exact .letval (parRedT_ren hws.1 hs) (parRedL_ren hws.2 hl)
    | letval_val h₁ h₂ =>
        rw [renL_substLax]
        exact .letval_val (parRedL_ren hws.1 h₁) (parRedL_ren hws.2 h₂)
    | letboxL hs hl => exact .letboxL (parRedT_ren hws.1 hs) (parRedL_ren hws.2 hl)
    | letboxL_box hm hl =>
        rw [renL_substVL ρv ρt (parRedT_wellScoped hws.1 hm)]
        exact .letboxL_box (parRedT_ren hws.1 hm) (parRedL_ren hws.2 hl)
end

/-- Pointwise parallel reduction on substitution environments. -/
def ParRedSub (σ σ' : Nat → Term) : Prop :=
  ∀ n, ParRedT (σ n) (σ' n)

/-- Lifting preserves `ParRedSub` under validity binders (for truth-closed validity maps). -/
theorem parRedSub_liftVV {σv σv' : Nat → Term}
    (hws : ValidSubClosed σv) (h : ParRedSub σv σv') :
    ParRedSub (liftSubVV σv) (liftSubVV σv')
  | 0 => .vvar 0
  | u + 1 => parRedT_ren (hws u) (h u)

/-- Lifting preserves `ParRedSub` under validity binders for well-scoped truth maps. -/
theorem parRedSub_liftVT {k : Nat} {σt σt' : Nat → Term}
    (hws : ∀ x, x < k → WellScopedT k (σt x)) (h : ∀ x, x < k → ParRedT (σt x) (σt' x)) :
    ∀ x, x < k → ParRedT (liftSubVT σt x) (liftSubVT σt' x) :=
  fun x hx => parRedT_ren (hws x hx) (h x hx)

/-- Lifting preserves `ParRedSub` under truth binders for well-scoped truth maps. -/
theorem parRedSub_liftTT {k k' : Nat} {σt σt' : Nat → Term}
    (hws : ∀ x, x < k → WellScopedT k' (σt x)) (h : ∀ x, x < k → ParRedT (σt x) (σt' x)) :
    ∀ x, x < k + 1 → ParRedT (liftSubTT σt x) (liftSubTT σt' x)
  | 0, _ => .tvar 0
  | x + 1, hx => parRedT_ren (hws x (Nat.lt_of_succ_lt_succ hx)) (h x (Nat.lt_of_succ_lt_succ hx))

/-- Parallel substitution commutes with single truth substitution on `Term`. -/
theorem subT_substTT {σv σt : Nat → Term} (hσv : ValidSubClosed σv) (a b : Term) :
    subT σv σt (substTT a b) = substTT (subT σv σt a) (subT σv (liftSubTT σt) b) := by
  simp only [substTT, subT_comp hσv validSubClosed_vvar, subT_comp validSubClosed_vvar hσv]
  have hv : (fun u => subT Term.vvar Term.tvar (σv u)) = σv := by
    funext u; exact subT_id (σv u)
  have ht : (fun x => subT Term.vvar (consSub (subT σv σt a) Term.tvar) (liftSubTT σt x)) =
      (fun x => subT σv σt (consSub a Term.tvar x)) := by
    funext x; cases x with | zero => rfl | succ x => exact substTT_shiftTT _ _
  rw [hv, ht]
  rfl

/-- Parallel substitution commutes with single validity substitution on `Term`. -/
theorem subT_substVT {σv σt : Nat → Term} (hσv : ValidSubClosed σv)
    {m : Term} (hm : WellScopedT 0 m) (b : Term) :
    subT σv σt (substVT m b) =
      substVT (subT σv Term.tvar m) (subT (liftSubVV σv) (liftSubVT σt) b) := by
  have hsubm : WellScopedT 0 (subT σv Term.tvar m) :=
    wellScopedT_sub hm hσv (fun _ hx => (Nat.not_lt_zero _ hx).elim)
  simp only [substVT,
    subT_comp hσv (validSubClosed_cons hm validSubClosed_vvar),
    subT_comp (validSubClosed_cons hsubm validSubClosed_vvar) (validSubClosed_lift hσv)]
  have hv : (fun u => subT (consSub (subT σv Term.tvar m) Term.vvar) Term.tvar
      (liftSubVV σv u)) = (fun u => subT σv Term.tvar (consSub m Term.vvar u)) := by
    funext u
    cases u with
    | zero => rfl
    | succ u => exact substVT_shiftVT _ _
  have ht : (fun x => subT (consSub (subT σv Term.tvar m) Term.vvar) Term.tvar
      (liftSubVT σt x)) = σt := by
    funext x; exact substVT_shiftVT _ _
  rw [hv, ht]
  rfl

/-- Parallel substitution commutes with single validity substitution on `PossTerm`. -/
theorem subP_substVP {σv σt : Nat → Term} (hσv : ValidSubClosed σv)
    {m : Term} (hm : WellScopedT 0 m) (e : PossTerm) :
    subP σv σt (substVP m e) =
      substVP (subT σv Term.tvar m) (subP (liftSubVV σv) (liftSubVT σt) e) := by
  have hsubm : WellScopedT 0 (subT σv Term.tvar m) :=
    wellScopedT_sub hm hσv (fun _ hx => (Nat.not_lt_zero _ hx).elim)
  simp only [substVP,
    subP_comp hσv (validSubClosed_cons hm validSubClosed_vvar),
    subP_comp (validSubClosed_cons hsubm validSubClosed_vvar) (validSubClosed_lift hσv)]
  have hv : (fun u => subT (consSub (subT σv Term.tvar m) Term.vvar) Term.tvar
      (liftSubVV σv u)) = (fun u => subT σv Term.tvar (consSub m Term.vvar u)) := by
    funext u
    cases u with
    | zero => rfl
    | succ u => exact substVT_shiftVT _ _
  have ht : (fun x => subT (consSub (subT σv Term.tvar m) Term.vvar) Term.tvar
      (liftSubVT σt x)) = σt := by
    funext x; exact substVT_shiftVT _ _
  rw [hv, ht]
  rfl

/-- Parallel substitution commutes with single validity substitution on `LaxTerm`. -/
theorem subL_substVL {σv σt : Nat → Term} (hσv : ValidSubClosed σv)
    {m : Term} (hm : WellScopedT 0 m) (l : LaxTerm) :
    subL σv σt (substVL m l) =
      substVL (subT σv Term.tvar m) (subL (liftSubVV σv) (liftSubVT σt) l) := by
  have hsubm : WellScopedT 0 (subT σv Term.tvar m) :=
    wellScopedT_sub hm hσv (fun _ hx => (Nat.not_lt_zero _ hx).elim)
  simp only [substVL,
    subL_comp hσv (validSubClosed_cons hm validSubClosed_vvar),
    subL_comp (validSubClosed_cons hsubm validSubClosed_vvar) (validSubClosed_lift hσv)]
  have hv : (fun u => subT (consSub (subT σv Term.tvar m) Term.vvar) Term.tvar
      (liftSubVV σv u)) = (fun u => subT σv Term.tvar (consSub m Term.vvar u)) := by
    funext u
    cases u with
    | zero => rfl
    | succ u => exact substVT_shiftVT _ _
  have ht : (fun x => subT (consSub (subT σv Term.tvar m) Term.vvar) Term.tvar
      (liftSubVT σt x)) = σt := by
    funext x; exact substVT_shiftVT _ _
  rw [hv, ht]
  rfl

mutual
  /-- **Parallel Substitution Lemma (`Term`):** parallel reduction is closed under simultaneous
  parallel reduction of both the term and its validity/truth substitution environments. -/
  theorem parRedT_sub {k k' : Nat} {σv σv' σt σt' : Nat → Term} {M M' : Term}
      (hws : WellScopedT k M) (hσv_ws : ValidSubClosed σv)
      (hσt_ws : ∀ x, x < k → WellScopedT k' (σt x))
      (hσv : ParRedSub σv σv') (hσt : ∀ x, x < k → ParRedT (σt x) (σt' x))
      (h : ParRedT M M') :
      ParRedT (subT σv σt M) (subT σv' σt' M') := by
    have hσv'_ws : ValidSubClosed σv' := fun u => parRedT_wellScoped (hσv_ws u) (hσv u)
    have hlift_ws : ∀ x, x < k + 1 → WellScopedT (k' + 1) (liftSubTT σt x) := by
      intro x hx
      cases x with
      | zero => exact Nat.zero_lt_succ _
      | succ x =>
          exact wellScopedT_ren (hσt_ws x (Nat.lt_of_succ_lt_succ hx))
            (fun _ hy => Nat.succ_lt_succ hy)
    cases h with
    | tvar x => exact hσt x hws
    | vvar u => exact hσv u
    | lam hb =>
        exact .lam (parRedT_sub hws hσv_ws hlift_ws hσv (parRedSub_liftTT hσt_ws hσt) hb)
    | app hf ha =>
        exact .app (parRedT_sub hws.1 hσv_ws hσt_ws hσv hσt hf)
          (parRedT_sub hws.2 hσv_ws hσt_ws hσv hσt ha)
    | app_lam hb ha =>
        rw [subT_substTT hσv'_ws]
        exact .app_lam (parRedT_sub hws.1 hσv_ws hlift_ws hσv (parRedSub_liftTT hσt_ws hσt) hb)
          (parRedT_sub hws.2 hσv_ws hσt_ws hσv hσt ha)
    | pair ha hb =>
        exact .pair (parRedT_sub hws.1 hσv_ws hσt_ws hσv hσt ha)
          (parRedT_sub hws.2 hσv_ws hσt_ws hσv hσt hb)
    | fst hp => exact .fst (parRedT_sub hws hσv_ws hσt_ws hσv hσt hp)
    | fst_pair ha => exact .fst_pair (parRedT_sub hws.1 hσv_ws hσt_ws hσv hσt ha)
    | snd hp => exact .snd (parRedT_sub hws hσv_ws hσt_ws hσv hσt hp)
    | snd_pair hb => exact .snd_pair (parRedT_sub hws.2 hσv_ws hσt_ws hσv hσt hb)
    | inl hm => exact .inl (parRedT_sub hws hσv_ws hσt_ws hσv hσt hm)
    | inr hm => exact .inr (parRedT_sub hws hσv_ws hσt_ws hσv hσt hm)
    | case hs hl hr =>
        exact .case (parRedT_sub hws.1 hσv_ws hσt_ws hσv hσt hs)
          (parRedT_sub hws.2.1 hσv_ws hlift_ws hσv (parRedSub_liftTT hσt_ws hσt) hl)
          (parRedT_sub hws.2.2 hσv_ws hlift_ws hσv (parRedSub_liftTT hσt_ws hσt) hr)
    | case_inl hm hl =>
        rw [subT_substTT hσv'_ws]
        exact .case_inl (parRedT_sub hws.1 hσv_ws hσt_ws hσv hσt hm)
          (parRedT_sub hws.2.1 hσv_ws hlift_ws hσv (parRedSub_liftTT hσt_ws hσt) hl)
    | case_inr hm hr =>
        rw [subT_substTT hσv'_ws]
        exact .case_inr (parRedT_sub hws.1 hσv_ws hσt_ws hσv hσt hm)
          (parRedT_sub hws.2.2 hσv_ws hlift_ws hσv (parRedSub_liftTT hσt_ws hσt) hr)
    | abort hm => exact .abort (parRedT_sub hws hσv_ws hσt_ws hσv hσt hm)
    | box hm =>
        exact .box (parRedT_sub (k' := 0) hws hσv_ws (fun _ hx => (Nat.not_lt_zero _ hx).elim)
          hσv (fun _ hx => (Nat.not_lt_zero _ hx).elim) hm)
    | letbox hs hb =>
        exact .letbox (parRedT_sub hws.1 hσv_ws hσt_ws hσv hσt hs)
          (parRedT_sub hws.2 (validSubClosed_lift hσv_ws)
            (fun x hx => wellScopedT_ren (hσt_ws x hx) (fun _ hy => hy))
            (parRedSub_liftVV hσv_ws hσv)
            (fun x hx => parRedT_ren (hσt_ws x hx) (hσt x hx)) hb)
    | letbox_box hm hb =>
        rw [subT_substVT hσv'_ws (parRedT_wellScoped hws.1 hm)]
        exact .letbox_box
          (parRedT_sub (k' := 0) hws.1 hσv_ws (fun _ hx => (Nat.not_lt_zero _ hx).elim)
            hσv (fun _ hx => (Nat.not_lt_zero _ hx).elim) hm)
          (parRedT_sub hws.2 (validSubClosed_lift hσv_ws)
            (fun x hx => wellScopedT_ren (hσt_ws x hx) (fun _ hy => hy))
            (parRedSub_liftVV hσv_ws hσv)
            (fun x hx => parRedT_ren (hσt_ws x hx) (hσt x hx)) hb)
    | dia he => exact .dia (parRedP_sub hws hσv_ws hσt_ws hσv hσt he)
    | val hl => exact .val (parRedL_sub hws hσv_ws hσt_ws hσv hσt hl)

  /-- **Parallel Substitution Lemma (`PossTerm`).** -/
  theorem parRedP_sub {k k' : Nat} {σv σv' σt σt' : Nat → Term} {E E' : PossTerm}
      (hws : WellScopedP k E) (hσv_ws : ValidSubClosed σv)
      (hσt_ws : ∀ x, x < k → WellScopedT k' (σt x))
      (hσv : ParRedSub σv σv') (hσt : ∀ x, x < k → ParRedT (σt x) (σt' x))
      (h : ParRedP E E') :
      ParRedP (subP σv σt E) (subP σv' σt' E') := by
    have hσv'_ws : ValidSubClosed σv' := fun u => parRedT_wellScoped (hσv_ws u) (hσv u)
    cases h with
    | poss hm => exact .poss (parRedT_sub hws hσv_ws hσt_ws hσv hσt hm)
    | letdia hs he =>
        exact .letdia (parRedT_sub hws.1 hσv_ws hσt_ws hσv hσt hs)
          (parRedP_sub (k' := 1) hws.2 hσv_ws (fun _ hx => hx) hσv (fun x _ => .tvar x) he)
    | letdia_dia he hf =>
        rw [subP_substPoss hσv'_ws (parRedP_wellScoped hws.2 hf)]
        exact .letdia_dia (parRedP_sub hws.1 hσv_ws hσt_ws hσv hσt he)
          (parRedP_sub (k' := 1) hws.2 hσv_ws (fun _ hx => hx) hσv (fun x _ => .tvar x) hf)
    | letboxP hs he =>
        exact .letboxP (parRedT_sub hws.1 hσv_ws hσt_ws hσv hσt hs)
          (parRedP_sub hws.2 (validSubClosed_lift hσv_ws)
            (fun x hx => wellScopedT_ren (hσt_ws x hx) (fun _ hy => hy))
            (parRedSub_liftVV hσv_ws hσv)
            (fun x hx => parRedT_ren (hσt_ws x hx) (hσt x hx)) he)
    | letboxP_box hm he =>
        rw [subP_substVP hσv'_ws (parRedT_wellScoped hws.1 hm)]
        exact .letboxP_box
          (parRedT_sub (k' := 0) hws.1 hσv_ws (fun _ hx => (Nat.not_lt_zero _ hx).elim)
            hσv (fun _ hx => (Nat.not_lt_zero _ hx).elim) hm)
          (parRedP_sub hws.2 (validSubClosed_lift hσv_ws)
            (fun x hx => wellScopedT_ren (hσt_ws x hx) (fun _ hy => hy))
            (parRedSub_liftVV hσv_ws hσv)
            (fun x hx => parRedT_ren (hσt_ws x hx) (hσt x hx)) he)

  /-- **Parallel Substitution Lemma (`LaxTerm`).** -/
  theorem parRedL_sub {k k' : Nat} {σv σv' σt σt' : Nat → Term} {L L' : LaxTerm}
      (hws : WellScopedL k L) (hσv_ws : ValidSubClosed σv)
      (hσt_ws : ∀ x, x < k → WellScopedT k' (σt x))
      (hσv : ParRedSub σv σv') (hσt : ∀ x, x < k → ParRedT (σt x) (σt' x))
      (h : ParRedL L L') :
      ParRedL (subL σv σt L) (subL σv' σt' L') := by
    have hσv'_ws : ValidSubClosed σv' := fun u => parRedT_wellScoped (hσv_ws u) (hσv u)
    have hlift_ws : ∀ x, x < k + 1 → WellScopedT (k' + 1) (liftSubTT σt x) := by
      intro x hx
      cases x with
      | zero => exact Nat.zero_lt_succ _
      | succ x =>
          exact wellScopedT_ren (hσt_ws x (Nat.lt_of_succ_lt_succ hx))
            (fun _ hy => Nat.succ_lt_succ hy)
    cases h with
    | ret hm => exact .ret (parRedT_sub hws hσv_ws hσt_ws hσv hσt hm)
    | letval hs hl =>
        exact .letval (parRedT_sub hws.1 hσv_ws hσt_ws hσv hσt hs)
          (parRedL_sub hws.2 hσv_ws hlift_ws hσv (parRedSub_liftTT hσt_ws hσt) hl)
    | letval_val h₁ h₂ =>
        rw [subL_substLax hσv'_ws]
        exact .letval_val (parRedL_sub hws.1 hσv_ws hσt_ws hσv hσt h₁)
          (parRedL_sub hws.2 hσv_ws hlift_ws hσv (parRedSub_liftTT hσt_ws hσt) h₂)
    | letboxL hs hl =>
        exact .letboxL (parRedT_sub hws.1 hσv_ws hσt_ws hσv hσt hs)
          (parRedL_sub hws.2 (validSubClosed_lift hσv_ws)
            (fun x hx => wellScopedT_ren (hσt_ws x hx) (fun _ hy => hy))
            (parRedSub_liftVV hσv_ws hσv)
            (fun x hx => parRedT_ren (hσt_ws x hx) (hσt x hx)) hl)
    | letboxL_box hm hl =>
        rw [subL_substVL hσv'_ws (parRedT_wellScoped hws.1 hm)]
        exact .letboxL_box
          (parRedT_sub (k' := 0) hws.1 hσv_ws (fun _ hx => (Nat.not_lt_zero _ hx).elim)
            hσv (fun _ hx => (Nat.not_lt_zero _ hx).elim) hm)
          (parRedL_sub hws.2 (validSubClosed_lift hσv_ws)
            (fun x hx => wellScopedT_ren (hσt_ws x hx) (fun _ hy => hy))
            (parRedSub_liftVV hσv_ws hσv)
            (fun x hx => parRedT_ren (hσt_ws x hx) (hσt x hx)) hl)
end

/-- Single truth substitution preserves `ParRedT`. -/
theorem parRedT_substTT {k : Nat} {a a' b b' : Term}
    (ha_ws : WellScopedT k a) (hb_ws : WellScopedT (k + 1) b)
    (ha : ParRedT a a') (hb : ParRedT b b') :
    ParRedT (substTT a b) (substTT a' b') := by
  refine parRedT_sub (k' := k) hb_ws validSubClosed_vvar ?_ (fun u => .vvar u) ?_ hb
  · intro x hx
    cases x with
    | zero => exact ha_ws
    | succ x => exact Nat.lt_of_succ_lt_succ hx
  · intro x hx
    cases x with
    | zero => exact ha
    | succ x => exact .tvar x

/-- Single validity substitution preserves `ParRedT`. -/
theorem parRedT_substVT {k : Nat} {m m' b b' : Term}
    (hm_ws : WellScopedT 0 m) (hb_ws : WellScopedT k b)
    (hm : ParRedT m m') (hb : ParRedT b b') :
    ParRedT (substVT m b) (substVT m' b') := by
  refine parRedT_sub hb_ws (validSubClosed_cons hm_ws validSubClosed_vvar)
    (fun _ hx => hx) ?_ (fun x _ => .tvar x) hb
  intro u
  cases u with
  | zero => exact hm
  | succ u => exact .vvar u

/-- Single validity substitution preserves `ParRedP`. -/
theorem parRedP_substVP {k : Nat} {m m' : Term} {e e' : PossTerm}
    (hm_ws : WellScopedT 0 m) (he_ws : WellScopedP k e)
    (hm : ParRedT m m') (he : ParRedP e e') :
    ParRedP (substVP m e) (substVP m' e') := by
  refine parRedP_sub he_ws (validSubClosed_cons hm_ws validSubClosed_vvar)
    (fun _ hx => hx) ?_ (fun x _ => .tvar x) he
  intro u
  cases u with
  | zero => exact hm
  | succ u => exact .vvar u

/-- Single validity substitution preserves `ParRedL`. -/
theorem parRedL_substVL {k : Nat} {m m' : Term} {l l' : LaxTerm}
    (hm_ws : WellScopedT 0 m) (hl_ws : WellScopedL k l)
    (hm : ParRedT m m') (hl : ParRedL l l') :
    ParRedL (substVL m l) (substVL m' l') := by
  refine parRedL_sub hl_ws (validSubClosed_cons hm_ws validSubClosed_vvar)
    (fun _ hx => hx) ?_ (fun x _ => .tvar x) hl
  intro u
  cases u with
  | zero => exact hm
  | succ u => exact .vvar u

/-- `substPoss` preserves parallel reduction `ParRedP`. -/
theorem parRedP_substPoss {k : Nat} {E E' F F' : PossTerm}
    (hE_ws : WellScopedP k E) (hF_ws : WellScopedP 1 F)
    (hE : ParRedP E E') (hF : ParRedP F F') :
    ParRedP (substPoss E F) (substPoss E' F') := by
  cases hE with
  | poss hm =>
      refine parRedP_sub (k' := k) hF_ws validSubClosed_vvar ?_ (fun u => .vvar u) ?_ hF
      · intro x hx
        cases x with
        | zero => exact hE_ws
        | succ x => exact (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hx)).elim
      · intro x hx
        cases x with
        | zero => exact hm
        | succ x => exact (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hx)).elim
  | letdia hs he =>
      exact .letdia hs (parRedP_substPoss hE_ws.2 hF_ws he hF)
  | letdia_dia he₁ he₂ =>
      have hF'_ws : WellScopedP 1 F' := parRedP_wellScoped hF_ws hF
      rw [substPoss_assoc hF'_ws]
      exact .letdia_dia he₁ (parRedP_substPoss hE_ws.2 hF_ws he₂ hF)
  | letboxP hs he =>
      exact .letboxP hs
        (parRedP_substPoss hE_ws.2 (wellScopedP_ren hF_ws (fun _ hx => hx)) he (parRedP_ren hF_ws hF))
  | @letboxP_box m m' e e' hm he =>
      have hm'_ws : WellScopedT 0 m' := parRedT_wellScoped hE_ws.1 hm
      have hF'_ws : WellScopedP 1 F' := parRedP_wellScoped hF_ws hF
      have hrew : substPoss (substVP m' e') F' = substVP m' (substPoss e' (shiftVP F')) := by
        simp only [substVP]
        rw [subP_substPoss (validSubClosed_cons hm'_ws validSubClosed_vvar)
          (F := shiftVP F') (wellScopedP_ren hF'_ws (fun _ hx => hx))]
        congr 1
        exact (substVP_shiftVP m' F').symm
      rw [hrew]
      exact .letboxP_box hm
        (parRedP_substPoss hE_ws.2 (wellScopedP_ren hF_ws (fun _ hx => hx)) he (parRedP_ren hF_ws hF))

/-- `substLax` preserves parallel reduction `ParRedL`. -/
theorem parRedL_substLax {k : Nat} {L₁ L₁' L₂ L₂' : LaxTerm}
    (h₁_ws : WellScopedL k L₁) (h₂_ws : WellScopedL (k + 1) L₂)
    (h₁ : ParRedL L₁ L₁') (h₂ : ParRedL L₂ L₂') :
    ParRedL (substLax L₁ L₂) (substLax L₁' L₂') := by
  cases h₁ with
  | ret hm =>
      refine parRedL_sub (k' := k) h₂_ws validSubClosed_vvar ?_ (fun u => .vvar u) ?_ h₂
      · intro x hx
        cases x with
        | zero => exact h₁_ws
        | succ x => exact Nat.lt_of_succ_lt_succ hx
      · intro x hx
        cases x with
        | zero => exact hm
        | succ x => exact .tvar x
  | letval hs hl =>
      have h₂_ren_ws : WellScopedL (k + 2) (renL id (liftRen (· + 1)) L₂) := by
        refine wellScopedL_ren h₂_ws ?_
        intro x hx
        cases x with
        | zero => exact Nat.zero_lt_succ _
        | succ x => exact Nat.succ_lt_succ hx
      exact .letval hs (parRedL_substLax h₁_ws.2 h₂_ren_ws hl (parRedL_ren h₂_ws h₂))
  | letval_val hl₁ hl₂ =>
      rw [substLax_assoc]
      have h₂_ren_ws : WellScopedL (k + 2) (renL id (liftRen (· + 1)) L₂) := by
        refine wellScopedL_ren h₂_ws ?_
        intro x hx
        cases x with
        | zero => exact Nat.zero_lt_succ _
        | succ x => exact Nat.succ_lt_succ hx
      exact .letval_val hl₁ (parRedL_substLax h₁_ws.2 h₂_ren_ws hl₂ (parRedL_ren h₂_ws h₂))
  | letboxL hs hl =>
      exact .letboxL hs
        (parRedL_substLax h₁_ws.2 (wellScopedL_ren h₂_ws (fun _ hx => hx)) hl (parRedL_ren h₂_ws h₂))
  | @letboxL_box m m' l l' hm hl =>
      have hm'_ws : WellScopedT 0 m' := parRedT_wellScoped h₁_ws.1 hm
      have hrew : substLax (substVL m' l') L₂' = substVL m' (substLax l' (shiftVL L₂')) := by
        simp only [substVL]
        rw [subL_substLax (validSubClosed_cons hm'_ws validSubClosed_vvar)]
        congr 1
        simp only [liftSubTT_tvar]
        exact (substVL_shiftVL m' L₂').symm
      rw [hrew]
      exact .letboxL_box hm
        (parRedL_substLax h₁_ws.2 (wellScopedL_ren h₂_ws (fun _ hx => hx)) hl (parRedL_ren h₂_ws h₂))

mutual
  /-- Takahashi's complete development function `devT` contracting all redexes in `Term`
  simultaneously. -/
  def devT : Term → Term
    | .tvar x => .tvar x
    | .vvar u => .vvar u
    | .lam A b => .lam A (devT b)
    | .app (.lam _ b) a => substTT (devT a) (devT b)
    | .app f a => .app (devT f) (devT a)
    | .pair a b => .pair (devT a) (devT b)
    | .fst (.pair a _) => devT a
    | .fst p => .fst (devT p)
    | .snd (.pair _ b) => devT b
    | .snd p => .snd (devT p)
    | .inl B m => .inl B (devT m)
    | .inr A m => .inr A (devT m)
    | .case (.inl _ m) l _ => substTT (devT m) (devT l)
    | .case (.inr _ m) _ r => substTT (devT m) (devT r)
    | .case s l r => .case (devT s) (devT l) (devT r)
    | .abort C m => .abort C (devT m)
    | .box m => .box (devT m)
    | .letbox (.box m) b => substVT (devT m) (devT b)
    | .letbox s b => .letbox (devT s) (devT b)
    | .dia e => .dia (devP e)
    | .val l => .val (devL l)

  /-- Takahashi's complete development function `devP` on `PossTerm`. -/
  def devP : PossTerm → PossTerm
    | .poss m => .poss (devT m)
    | .letdia (.dia e) f => substPoss (devP e) (devP f)
    | .letdia s e => .letdia (devT s) (devP e)
    | .letboxP (.box m) e => substVP (devT m) (devP e)
    | .letboxP s e => .letboxP (devT s) (devP e)

  /-- Takahashi's complete development function `devL` on `LaxTerm`. -/
  def devL : LaxTerm → LaxTerm
    | .ret m => .ret (devT m)
    | .letval (.val l₁) l₂ => substLax (devL l₁) (devL l₂)
    | .letval s l => .letval (devT s) (devL l)
    | .letboxL (.box m) l => substVL (devT m) (devL l)
    | .letboxL s l => .letboxL (devT s) (devL l)
end

mutual
  /-- **Takahashi Triangle Property (`Term`):** for every truth-well-scoped `M`,
  `M ⇒ M'` implies `M' ⇒ devT M`. -/
  theorem parRedT_dev {k : Nat} {M M' : Term} (hws : WellScopedT k M) (h : ParRedT M M') :
      ParRedT M' (devT M) := by
    cases h with
    | tvar _ => exact .tvar _
    | vvar _ => exact .vvar _
    | lam hb => exact .lam (parRedT_dev hws hb)
    | @app f f' a a' hf ha =>
        cases f with
        | lam A b =>
            cases hf with
            | lam hb =>
                dsimp only [WellScopedT, devT] at hws ⊢
                exact .app_lam (parRedT_dev hws.1 hb) (parRedT_dev hws.2 ha)
        | _ => exact .app (parRedT_dev hws.1 hf) (parRedT_dev hws.2 ha)
    | app_lam hb ha =>
        dsimp only [WellScopedT, devT] at hws ⊢
        exact parRedT_substTT (parRedT_wellScoped hws.2 ha) (parRedT_wellScoped hws.1 hb)
          (parRedT_dev hws.2 ha) (parRedT_dev hws.1 hb)
    | pair ha hb => exact .pair (parRedT_dev hws.1 ha) (parRedT_dev hws.2 hb)
    | @fst p p' hp =>
        cases p with
        | pair a b =>
            cases hp with
            | pair ha _ =>
                dsimp only [WellScopedT, devT] at hws ⊢
                exact .fst_pair (parRedT_dev hws.1 ha)
        | _ => exact .fst (parRedT_dev (k := k) hws hp)
    | fst_pair ha =>
        dsimp only [WellScopedT, devT] at hws ⊢
        exact parRedT_dev hws.1 ha
    | @snd p p' hp =>
        cases p with
        | pair a b =>
            cases hp with
            | pair _ hb =>
                dsimp only [WellScopedT, devT] at hws ⊢
                exact .snd_pair (parRedT_dev hws.2 hb)
        | _ => exact .snd (parRedT_dev (k := k) hws hp)
    | snd_pair hb =>
        dsimp only [WellScopedT, devT] at hws ⊢
        exact parRedT_dev hws.2 hb
    | inl hm => exact .inl (parRedT_dev hws hm)
    | inr hm => exact .inr (parRedT_dev hws hm)
    | @case s s' l l' r r' hs hl hr =>
        cases s with
        | inl B m =>
            cases hs with
            | inl hm =>
                dsimp only [WellScopedT, devT] at hws ⊢
                exact .case_inl (parRedT_dev hws.1 hm) (parRedT_dev hws.2.1 hl)
        | inr A m =>
            cases hs with
            | inr hm =>
                dsimp only [WellScopedT, devT] at hws ⊢
                exact .case_inr (parRedT_dev hws.1 hm) (parRedT_dev hws.2.2 hr)
        | _ =>
            exact .case (parRedT_dev hws.1 hs) (parRedT_dev hws.2.1 hl) (parRedT_dev hws.2.2 hr)
    | case_inl hm hl =>
        dsimp only [WellScopedT, devT] at hws ⊢
        exact parRedT_substTT (parRedT_wellScoped hws.1 hm) (parRedT_wellScoped hws.2.1 hl)
          (parRedT_dev hws.1 hm) (parRedT_dev hws.2.1 hl)
    | case_inr hm hr =>
        dsimp only [WellScopedT, devT] at hws ⊢
        exact parRedT_substTT (parRedT_wellScoped hws.1 hm) (parRedT_wellScoped hws.2.2 hr)
          (parRedT_dev hws.1 hm) (parRedT_dev hws.2.2 hr)
    | abort hm => exact .abort (parRedT_dev hws hm)
    | box hm => exact .box (parRedT_dev hws hm)
    | @letbox s s' b b' hs hb =>
        cases s with
        | box m =>
            cases hs with
            | box hm =>
                dsimp only [WellScopedT, devT] at hws ⊢
                exact .letbox_box (parRedT_dev hws.1 hm) (parRedT_dev hws.2 hb)
        | _ => exact .letbox (parRedT_dev hws.1 hs) (parRedT_dev hws.2 hb)
    | letbox_box hm hb =>
        dsimp only [WellScopedT, devT] at hws ⊢
        exact parRedT_substVT (parRedT_wellScoped hws.1 hm) (parRedT_wellScoped hws.2 hb)
          (parRedT_dev hws.1 hm) (parRedT_dev hws.2 hb)
    | dia he => exact .dia (parRedP_dev hws he)
    | val hl => exact .val (parRedL_dev hws hl)

  /-- **Takahashi Triangle Property (`PossTerm`).** -/
  theorem parRedP_dev {k : Nat} {E E' : PossTerm} (hws : WellScopedP k E) (h : ParRedP E E') :
      ParRedP E' (devP E) := by
    cases h with
    | poss hm => exact .poss (parRedT_dev hws hm)
    | @letdia s s' e e' hs he =>
        cases s with
        | dia d =>
            cases hs with
            | dia hd =>
                dsimp only [WellScopedP, WellScopedT, devP] at hws ⊢
                exact .letdia_dia (parRedP_dev hws.1 hd) (parRedP_dev hws.2 he)
        | _ => exact .letdia (parRedT_dev hws.1 hs) (parRedP_dev hws.2 he)
    | letdia_dia he hf =>
        dsimp only [WellScopedP, WellScopedT, devP] at hws ⊢
        exact parRedP_substPoss (parRedP_wellScoped hws.1 he) (parRedP_wellScoped hws.2 hf)
          (parRedP_dev hws.1 he) (parRedP_dev hws.2 hf)
    | @letboxP s s' e e' hs he =>
        cases s with
        | box m =>
            cases hs with
            | box hm =>
                dsimp only [WellScopedP, WellScopedT, devP] at hws ⊢
                exact .letboxP_box (parRedT_dev hws.1 hm) (parRedP_dev hws.2 he)
        | _ => exact .letboxP (parRedT_dev hws.1 hs) (parRedP_dev hws.2 he)
    | letboxP_box hm he =>
        dsimp only [WellScopedP, WellScopedT, devP] at hws ⊢
        exact parRedP_substVP (parRedT_wellScoped hws.1 hm) (parRedP_wellScoped hws.2 he)
          (parRedT_dev hws.1 hm) (parRedP_dev hws.2 he)

  /-- **Takahashi Triangle Property (`LaxTerm`).** -/
  theorem parRedL_dev {k : Nat} {L L' : LaxTerm} (hws : WellScopedL k L) (h : ParRedL L L') :
      ParRedL L' (devL L) := by
    cases h with
    | ret hm => exact .ret (parRedT_dev hws hm)
    | @letval s s' l l' hs hl =>
        cases s with
        | val v =>
            cases hs with
            | val hv =>
                dsimp only [WellScopedL, WellScopedT, devL] at hws ⊢
                exact .letval_val (parRedL_dev hws.1 hv) (parRedL_dev hws.2 hl)
        | _ => exact .letval (parRedT_dev hws.1 hs) (parRedL_dev hws.2 hl)
    | letval_val h₁ h₂ =>
        dsimp only [WellScopedL, WellScopedT, devL] at hws ⊢
        exact parRedL_substLax (parRedL_wellScoped hws.1 h₁) (parRedL_wellScoped hws.2 h₂)
          (parRedL_dev hws.1 h₁) (parRedL_dev hws.2 h₂)
    | @letboxL s s' l l' hs hl =>
        cases s with
        | box m =>
            cases hs with
            | box hm =>
                dsimp only [WellScopedL, WellScopedT, devL] at hws ⊢
                exact .letboxL_box (parRedT_dev hws.1 hm) (parRedL_dev hws.2 hl)
        | _ => exact .letboxL (parRedT_dev hws.1 hs) (parRedL_dev hws.2 hl)
    | letboxL_box hm hl =>
        dsimp only [WellScopedL, WellScopedT, devL] at hws ⊢
        exact parRedL_substVL (parRedT_wellScoped hws.1 hm) (parRedL_wellScoped hws.2 hl)
          (parRedT_dev hws.1 hm) (parRedL_dev hws.2 hl)
end

/-- Multi-step parallel reduction on `Term`. -/
inductive MultiParT : Term → Term → Prop where
  -- Zero parallel steps.
  | refl (M : Term) : MultiParT M M
  -- Prepend one parallel step.
  | step {M₁ M₂ M₃ : Term} : ParRedT M₁ M₂ → MultiParT M₂ M₃ → MultiParT M₁ M₃

/-- Multi-step parallel reduction on `PossTerm`. -/
inductive MultiParP : PossTerm → PossTerm → Prop where
  -- Zero parallel steps.
  | refl (E : PossTerm) : MultiParP E E
  -- Prepend one parallel step.
  | step {E₁ E₂ E₃ : PossTerm} : ParRedP E₁ E₂ → MultiParP E₂ E₃ → MultiParP E₁ E₃

/-- Multi-step parallel reduction on `LaxTerm`. -/
inductive MultiParL : LaxTerm → LaxTerm → Prop where
  -- Zero parallel steps.
  | refl (L : LaxTerm) : MultiParL L L
  -- Prepend one parallel step.
  | step {L₁ L₂ L₃ : LaxTerm} : ParRedL L₁ L₂ → MultiParL L₂ L₃ → MultiParL L₁ L₃

/-- Strip lemma for `ParRedT` on truth-well-scoped terms. -/
theorem parRedT_strip {k : Nat} {M M₁ M₂ : Term}
    (hws : WellScopedT k M) (h₁ : ParRedT M M₁) (h₂ : MultiParT M M₂) :
    ∃ M₃, MultiParT M₁ M₃ ∧ ParRedT M₂ M₃ := by
  induction h₂ generalizing M₁ with
  | refl => exact ⟨M₁, .refl _, h₁⟩
  | step hstep _ ih =>
      have hd₁ : ParRedT M₁ (devT _) := parRedT_dev hws h₁
      have hd₂ : ParRedT _ (devT _) := parRedT_dev hws hstep
      obtain ⟨M₃, hM₃₁, hM₃₂⟩ := ih (parRedT_wellScoped hws hstep) hd₂
      exact ⟨M₃, .step hd₁ hM₃₁, hM₃₂⟩

/-- **Confluence (Church–Rosser) of `MultiParT` on truth-well-scoped terms.** -/
theorem multiParT_confluent {k : Nat} {M M₁ M₂ : Term}
    (hws : WellScopedT k M) (h₁ : MultiParT M M₁) (h₂ : MultiParT M M₂) :
    ∃ M₃, MultiParT M₁ M₃ ∧ MultiParT M₂ M₃ := by
  induction h₁ generalizing M₂ with
  | refl => exact ⟨M₂, h₂, .refl _⟩
  | step hstep _ ih =>
      obtain ⟨N, hN₁, hN₂⟩ := parRedT_strip hws hstep h₂
      obtain ⟨M₃, hM₃₁, hM₃₂⟩ := ih (parRedT_wellScoped hws hstep) hN₁
      exact ⟨M₃, hM₃₁, .step hN₂ hM₃₂⟩

/-- Equivalence of `MultiStepT` and `MultiParT`. -/
theorem multiStepT_to_multiParT {M M' : Term} (h : MultiStepT M M') : MultiParT M M' := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (stepT_to_parRedT hs) ih

/-- Equivalence of `MultiParT` and `MultiStepT`. -/
theorem multiParT_to_multiStepT {M M' : Term} (h : MultiParT M M') : MultiStepT M M' := by
  induction h with
  | refl => exact .refl _
  | step hp _ ih => exact (parRedT_to_multiStepT hp).trans ih

/-- **Confluence (Church–Rosser) Theorem for `Term` (`stepT_confluent`):**
every truth-well-scoped term `M` (in particular every well-typed term `Δ ; Γ ⊢ M : A`) has the
Church–Rosser property under `MultiStepT`. -/
theorem stepT_confluent {k : Nat} {M M₁ M₂ : Term}
    (hws : WellScopedT k M) (h₁ : MultiStepT M M₁) (h₂ : MultiStepT M M₂) :
    ∃ M₃, MultiStepT M₁ M₃ ∧ MultiStepT M₂ M₃ := by
  obtain ⟨M₃, h₃₁, h₃₂⟩ :=
    multiParT_confluent hws (multiStepT_to_multiParT h₁) (multiStepT_to_multiParT h₂)
  exact ⟨M₃, multiParT_to_multiStepT h₃₁, multiParT_to_multiStepT h₃₂⟩

/-- **Confluence for Well-Typed Terms (`hasTy_confluent`):** every well-typed `Term` is
confluent under `MultiStepT`. -/
theorem hasTy_confluent {Δ Γ : Ctx} {M M₁ M₂ : Term} {A : Ty}
    (ht : HasTy Δ Γ M A) (h₁ : MultiStepT M M₁) (h₂ : MultiStepT M M₂) :
    ∃ M₃, MultiStepT M₁ M₃ ∧ MultiStepT M₂ M₃ :=
  stepT_confluent (hasTy_wellScoped ht) h₁ h₂

/-- Strip lemma for `ParRedP` on truth-well-scoped possibility expressions. -/
theorem parRedP_strip {k : Nat} {E E₁ E₂ : PossTerm}
    (hws : WellScopedP k E) (h₁ : ParRedP E E₁) (h₂ : MultiParP E E₂) :
    ∃ E₃, MultiParP E₁ E₃ ∧ ParRedP E₂ E₃ := by
  induction h₂ generalizing E₁ with
  | refl => exact ⟨E₁, .refl _, h₁⟩
  | step hstep _ ih =>
      have hd₁ : ParRedP E₁ (devP _) := parRedP_dev hws h₁
      have hd₂ : ParRedP _ (devP _) := parRedP_dev hws hstep
      obtain ⟨E₃, hE₃₁, hE₃₂⟩ := ih (parRedP_wellScoped hws hstep) hd₂
      exact ⟨E₃, .step hd₁ hE₃₁, hE₃₂⟩

/-- **Confluence (Church–Rosser) Theorem for `PossTerm` (`stepP_confluent`).** -/
theorem stepP_confluent {k : Nat} {E E₁ E₂ : PossTerm}
    (hws : WellScopedP k E) (h₁ : MultiStepP E E₁) (h₂ : MultiStepP E E₂) :
    ∃ E₃, MultiStepP E₁ E₃ ∧ MultiStepP E₂ E₃ := by
  have toPar : ∀ {X Y}, MultiStepP X Y → MultiParP X Y := by
    intro X Y h
    induction h with
    | refl => exact .refl _
    | step hs _ ih => exact .step (stepP_to_parRedP hs) ih
  have ofPar : ∀ {X Y}, MultiParP X Y → MultiStepP X Y := by
    intro X Y h
    induction h with
    | refl => exact .refl _
    | step hp _ ih => exact (parRedP_to_multiStepP hp).trans ih
  have mp_conf : ∀ {X Y₁ Y₂}, WellScopedP k X → MultiParP X Y₁ → MultiParP X Y₂ →
      ∃ Y₃, MultiParP Y₁ Y₃ ∧ MultiParP Y₂ Y₃ := by
    intro X Y₁ Y₂ hX hy₁ hy₂
    induction hy₁ generalizing Y₂ with
    | refl => exact ⟨Y₂, hy₂, .refl _⟩
    | step hstep _ ih =>
        obtain ⟨N, hN₁, hN₂⟩ := parRedP_strip hX hstep hy₂
        obtain ⟨Y₃, hY₃₁, hY₃₂⟩ := ih (parRedP_wellScoped hX hstep) hN₁
        exact ⟨Y₃, hY₃₁, .step hN₂ hY₃₂⟩
  obtain ⟨E₃, h₃₁, h₃₂⟩ := mp_conf hws (toPar h₁) (toPar h₂)
  exact ⟨E₃, ofPar h₃₁, ofPar h₃₂⟩

/-- Strip lemma for `ParRedL` on truth-well-scoped lax expressions. -/
theorem parRedL_strip {k : Nat} {L L₁ L₂ : LaxTerm}
    (hws : WellScopedL k L) (h₁ : ParRedL L L₁) (h₂ : MultiParL L L₂) :
    ∃ L₃, MultiParL L₁ L₃ ∧ ParRedL L₂ L₃ := by
  induction h₂ generalizing L₁ with
  | refl => exact ⟨L₁, .refl _, h₁⟩
  | step hstep _ ih =>
      have hd₁ : ParRedL L₁ (devL _) := parRedL_dev hws h₁
      have hd₂ : ParRedL _ (devL _) := parRedL_dev hws hstep
      obtain ⟨L₃, hL₃₁, hL₃₂⟩ := ih (parRedL_wellScoped hws hstep) hd₂
      exact ⟨L₃, .step hd₁ hL₃₁, hL₃₂⟩

/-- **Confluence (Church–Rosser) Theorem for `LaxTerm` (`stepL_confluent`).** -/
theorem stepL_confluent {k : Nat} {L L₁ L₂ : LaxTerm}
    (hws : WellScopedL k L) (h₁ : MultiStepL L L₁) (h₂ : MultiStepL L L₂) :
    ∃ L₃, MultiStepL L₁ L₃ ∧ MultiStepL L₂ L₃ := by
  have toPar : ∀ {X Y}, MultiStepL X Y → MultiParL X Y := by
    intro X Y h
    induction h with
    | refl => exact .refl _
    | step hs _ ih => exact .step (stepL_to_parRedL hs) ih
  have ofPar : ∀ {X Y}, MultiParL X Y → MultiStepL X Y := by
    intro X Y h
    induction h with
    | refl => exact .refl _
    | step hp _ ih => exact (parRedL_to_multiStepL hp).trans ih
  have mp_conf : ∀ {X Y₁ Y₂}, WellScopedL k X → MultiParL X Y₁ → MultiParL X Y₂ →
      ∃ Y₃, MultiParL Y₁ Y₃ ∧ MultiParL Y₂ Y₃ := by
    intro X Y₁ Y₂ hX hy₁ hy₂
    induction hy₁ generalizing Y₂ with
    | refl => exact ⟨Y₂, hy₂, .refl _⟩
    | step hstep _ ih =>
        obtain ⟨N, hN₁, hN₂⟩ := parRedL_strip hX hstep hy₂
        obtain ⟨Y₃, hY₃₁, hY₃₂⟩ := ih (parRedL_wellScoped hX hstep) hN₁
        exact ⟨Y₃, hY₃₁, .step hN₂ hY₃₂⟩
  obtain ⟨L₃, h₃₁, h₃₂⟩ := mp_conf hws (toPar h₁) (toPar h₂)
  exact ⟨L₃, ofPar h₃₁, ofPar h₃₂⟩

end PNP.PD01PossibilityAndLaxCore
