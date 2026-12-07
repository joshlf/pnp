/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Dual-Context Judgmental Intuitionistic S4 Core (Pfenning & Davies 2001)

This module formalizes the core syntax, parallel renaming and substitution infrastructure,
well-scopedness invariants, dual-context typing judgments, structural weakening and substitution
principles, and characteristic `S4` Hilbert-style theorems for Frank Pfenning and Rowan Davies's
judgmental reconstruction of intuitionistic modal logic (*A judgmental reconstruction of modal
logic*, *Mathematical Structures in Computer Science* **11**(4):511–540, August 2001,
`doi:10.1017/s0960129501003322`).

## Architecture & Key Results

1. **Types & Mutual Proof-Term Syntax (`Ty`, `Term`, `PossTerm`, `LaxTerm`):**
   - Types cover atomic propositions (`atom`), falsity (`bot`), negation (`neg`), products
     (`prod`), sums (`sum`), implication (`arr`), necessity (`box`, `□A`), possibility (`dia`,
     `◇A`), and lax truth (`lax`, `◯A`).
   - De Bruijn indexed proof terms separate **validity variables** (`vvar u`, indexing the global
     validity context `Δ`) from **truth variables** (`tvar x`, indexing the local truth context
     `Γ`), alongside mutual expression classes `PossTerm` (for the possibility judgment
     `Δ ; Γ ⊢ E ÷ A`) and `LaxTerm` (for the lax truth judgment `Δ ; Γ ⊢ L : A lax`).
2. **Parallel Renaming, Parallel Substitution, and Well-Scopedness:**
   - Simultaneous validity/truth renaming (`renT`, `renP`, `renL`) and substitution (`subT`,
     `subP`, `subL`) with full identity, composition, and single-variable interaction laws.
   - `WellScopedT` / `WellScopedP` / `WellScopedL` track exact truth-variable depth bounds (in
     particular, every `box M` body has zero free truth variables, `WellScopedT 0 M`), ensuring
     capture-free validity substitution across arbitrary truth binders.
3. **Dual-Context Typing Judgments (`HasTy`, `HasPoss`, `HasLax`):**
   - Mutually inductive typing rules for `Δ ; Γ ⊢ M : A` (truth), `Δ ; Γ ⊢ E ÷ A` (possibility),
     and `Δ ; Γ ⊢ L : A lax` (lax truth), faithfully capturing the three distinct context
     disciplines of Pfenning & Davies (2001): `□I` clears `Γ`; `◇E` clears `Γ` to `[A]`; and `◯E`
     preserves `Γ` as `A :: Γ`.
4. **Structural Principles & `S4` Axioms:**
   - Simultaneous weakening (`hasTy_ren`, `hasTy_weakenV`, `hasTy_weakenT`, `hasTy_weakenT_nil`).
   - **Truth Substitution Principle (`truth_subst`)**:
     `Δ ; Γ ⊢ M : A` and `Δ ; A :: Γ ⊢ N : C` implies `Δ ; Γ ⊢ [M/x]N : C`.
   - **Validity Substitution Principle (`validity_subst`)**:
     `Δ ; · ⊢ M : A` and `A :: Δ ; Γ ⊢ N : C` implies `Δ ; Γ ⊢ ⟦M/u⟧N : C`.
   - Characteristic `S4` axioms and rules proved as explicit well-typed terms:
     - Axiom `K` (`axiomK_ty`): `□(A → B) → □A → □B`,
     - Axiom `T` (`axiomT_ty`): `□A → A`,
     - Axiom `4` (`axiom4_ty`): `□A → □□A`,
     - Necessitation (`necessitation_ty`): `(· ; · ⊢ M : A) → (Δ ; Γ ⊢ box M : □A)`,
     - Modal distribution / functoriality (`boxMap_ty`): `(A → B) → □A → □B` (under validity) and
       `□(A → B) → □A → □B`, plus `□A → ◇A` (`boxToDia_ty`) and `□A × ◇B → ◇(A × B)`
       (`boxStrengthDia_ty`).

## Prior Art & Citations

- F. Pfenning and R. Davies, *A judgmental reconstruction of modal logic*, Mathematical Structures
  in Computer Science 11(4):511–540, 2001, `doi:10.1017/s0960129501003322`.
- R. Davies and F. Pfenning, *A modal analysis of staged computation*, J. ACM 48(3):555–604,
  2001, `doi:10.1145/382780.382785`.
- M. Fairtlough and M. Mendler, *Propositional lax logic*, Information and Computation
  137(1):1–33, 1997.
- G. M. Bierman and V. de Paiva, *On an intuitionistic modal logic*, Studia Logica 65:383–416,
  2000; N. Benton, G. M. Bierman, and V. de Paiva, *Computational types from a logical
  perspective*, JFP 8(2):177–193, 1998.
- Prior interactive-prover mechanizations of modal type theories include developments by G. A.
  Kavvos, D. Gratzer, and J. Hu & B. Pientka (Coq, Agda, and Beluga).
-/

namespace PNP.PD01DualContextModalCore

/-! ## 1. Modal Types and Contexts -/

/-- Types (propositions) of intuitionistic modal logic `IS4` extended with possibility `◇` and
lax modality `◯`. -/
inductive Ty : Type where
  -- Atomic proposition `P_n`.
  | atom (n : Nat)
  -- Falsity `⊥`.
  | bot
  -- Conjunction / product type `A × B`.
  | prod (A B : Ty)
  -- Disjunction / sum type `A ∨ B`.
  | sum (A B : Ty)
  -- Implication / function type `A → B`.
  | arr (A B : Ty)
  -- Necessity modality `□A` (valid truth).
  | box (A : Ty)
  -- Possibility modality `◇A` (possible truth).
  | dia (A : Ty)
  -- Lax modality `◯A` (lax truth).
  | lax (A : Ty)
  deriving DecidableEq, Repr

/-- Intuitionistic negation `¬A`, defined as `A → ⊥`. -/
abbrev Ty.neg (A : Ty) : Ty := .arr A .bot

/-- Typing context (used for both the validity context `Δ` and the truth context `Γ`), indexed
from head `0` outward in standard de Bruijn order. -/
abbrev Ctx := List Ty

/-! ## 2. Mutual Proof-Term Syntax (`Term`, `PossTerm`, `LaxTerm`) -/

mutual
  /-- Proof terms for the truth judgment `Δ ; Γ ⊢ M : A`. -/
  inductive Term : Type where
    -- Local truth hypothesis `x` indexing `Γ`.
    | tvar (x : Nat)
    -- Global validity hypothesis `u` indexing `Δ`.
    | vvar (u : Nat)
    -- Implication introduction `λ (x : A). M`.
    | lam (A : Ty) (body : Term)
    -- Implication elimination `M N`.
    | app (fn arg : Term)
    -- Conjunction introduction `(M, N)`.
    | pair (fst snd : Term)
    -- Left projection `fst M`.
    | fst (pair : Term)
    -- Right projection `snd M`.
    | snd (pair : Term)
    -- Left disjunction injection `inl_B M`.
    | inl (B : Ty) (val : Term)
    -- Right disjunction injection `inr_A M`.
    | inr (A : Ty) (val : Term)
    -- Disjunction elimination `case M of inl x => N₁ | inr y => N₂`.
    | case (scrut left right : Term)
    -- Falsity elimination `abort_C M`.
    | abort (C : Ty) (val : Term)
    -- Necessity introduction `box M` (checked under empty truth context).
    | box (body : Term)
    -- Necessity elimination `let box u = M in N` (binds validity variable `u` in `N`).
    | letbox (scrut body : Term)
    -- Possibility introduction `dia E` (encapsulates a possibility expression `E`).
    | dia (body : PossTerm)
    -- Lax introduction `val L` (encapsulates a lax expression `L`).
    | val (body : LaxTerm)
    deriving DecidableEq, Repr

  /-- Proof expressions for the possibility judgment `Δ ; Γ ⊢ E ÷ A`. -/
  inductive PossTerm : Type where
    -- Coercion from truth to possibility `⟨M⟩`.
    | poss (body : Term)
    -- Possibility elimination `let dia x = M in E` (clears outer `Γ` to `[A]`).
    | letdia (scrut : Term) (body : PossTerm)
    -- Necessity elimination inside possibility `let box u = M in E`.
    | letboxP (scrut : Term) (body : PossTerm)
    deriving DecidableEq, Repr

  /-- Proof expressions for the lax truth judgment `Δ ; Γ ⊢ L : A lax`. -/
  inductive LaxTerm : Type where
    -- Coercion from truth to lax truth `ret M`.
    | ret (body : Term)
    -- Lax elimination `let val x = M in L` (preserves `Γ`, extending it to `A :: Γ`).
    | letval (scrut : Term) (body : LaxTerm)
    -- Necessity elimination inside lax truth `let box u = M in L`.
    | letboxL (scrut : Term) (body : LaxTerm)
    deriving DecidableEq, Repr
end

/-! ## 3. Renaming and Well-Scopedness -/

/-- Lift a de Bruijn variable renaming under one newly bound variable. -/
def liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ρ n + 1

/-- Lifting the identity renaming yields the identity renaming. -/
theorem liftRen_id : liftRen id = id := by
  funext n
  cases n <;> rfl

/-- Lifting distributes over renaming composition. -/
theorem liftRen_comp (ρ₁ ρ₂ : Nat → Nat) :
    liftRen (ρ₁ ∘ ρ₂) = liftRen ρ₁ ∘ liftRen ρ₂ := by
  funext n
  cases n <;> rfl

/-- Pointwise extensionality for `liftRen`. -/
theorem liftRen_congr {ρ₁ ρ₂ : Nat → Nat} (h : ∀ n, ρ₁ n = ρ₂ n) :
    ∀ n, liftRen ρ₁ n = liftRen ρ₂ n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (h n)

mutual
  /-- Simultaneous renaming of validity variables (`ρv`) and truth variables (`ρt`) in a `Term`. -/
  def renT (ρv ρt : Nat → Nat) : Term → Term
    | .tvar x => .tvar (ρt x)
    | .vvar u => .vvar (ρv u)
    | .lam A body => .lam A (renT ρv (liftRen ρt) body)
    | .app f a => .app (renT ρv ρt f) (renT ρv ρt a)
    | .pair a b => .pair (renT ρv ρt a) (renT ρv ρt b)
    | .fst p => .fst (renT ρv ρt p)
    | .snd p => .snd (renT ρv ρt p)
    | .inl B m => .inl B (renT ρv ρt m)
    | .inr A m => .inr A (renT ρv ρt m)
    | .case s l r =>
        .case (renT ρv ρt s) (renT ρv (liftRen ρt) l) (renT ρv (liftRen ρt) r)
    | .abort C m => .abort C (renT ρv ρt m)
    | .box m => .box (renT ρv id m)
    | .letbox s b => .letbox (renT ρv ρt s) (renT (liftRen ρv) ρt b)
    | .dia e => .dia (renP ρv ρt e)
    | .val l => .val (renL ρv ρt l)

  /-- Simultaneous renaming of validity and truth variables in a `PossTerm`. -/
  def renP (ρv ρt : Nat → Nat) : PossTerm → PossTerm
    | .poss m => .poss (renT ρv ρt m)
    | .letdia s e => .letdia (renT ρv ρt s) (renP ρv id e)
    | .letboxP s e => .letboxP (renT ρv ρt s) (renP (liftRen ρv) ρt e)

  /-- Simultaneous renaming of validity and truth variables in a `LaxTerm`. -/
  def renL (ρv ρt : Nat → Nat) : LaxTerm → LaxTerm
    | .ret m => .ret (renT ρv ρt m)
    | .letval s l => .letval (renT ρv ρt s) (renL ρv (liftRen ρt) l)
    | .letboxL s l => .letboxL (renT ρv ρt s) (renL (liftRen ρv) ρt l)
end

/-- Shift all free validity variables of a `Term` up by one. -/
abbrev shiftVT (M : Term) : Term := renT (· + 1) id M

/-- Shift all free truth variables of a `Term` up by one. -/
abbrev shiftTT (M : Term) : Term := renT id (· + 1) M

/-- Shift all free validity variables of a `PossTerm` up by one. -/
abbrev shiftVP (E : PossTerm) : PossTerm := renP (· + 1) id E

/-- Shift all free truth variables of a `PossTerm` up by one. -/
abbrev shiftTP (E : PossTerm) : PossTerm := renP id (· + 1) E

/-- Shift all free validity variables of a `LaxTerm` up by one. -/
abbrev shiftVL (L : LaxTerm) : LaxTerm := renL (· + 1) id L

/-- Shift all free truth variables of a `LaxTerm` up by one. -/
abbrev shiftTL (L : LaxTerm) : LaxTerm := renL id (· + 1) L

mutual
  /-- Truth-variable well-scopedness bound `WellScopedT k M`: every free truth variable in `M`
  is strictly below `k`, and every `box` body has truth-variable depth `0`. -/
  def WellScopedT (k : Nat) : Term → Prop
    | .tvar x => x < k
    | .vvar _ => True
    | .lam _ body => WellScopedT (k + 1) body
    | .app f a => WellScopedT k f ∧ WellScopedT k a
    | .pair a b => WellScopedT k a ∧ WellScopedT k b
    | .fst p => WellScopedT k p
    | .snd p => WellScopedT k p
    | .inl _ m => WellScopedT k m
    | .inr _ m => WellScopedT k m
    | .case s l r => WellScopedT k s ∧ WellScopedT (k + 1) l ∧ WellScopedT (k + 1) r
    | .abort _ m => WellScopedT k m
    | .box m => WellScopedT 0 m
    | .letbox s b => WellScopedT k s ∧ WellScopedT k b
    | .dia e => WellScopedP k e
    | .val l => WellScopedL k l

  /-- Truth-variable well-scopedness bound `WellScopedP k E` for possibility expressions; every
  `letdia` body has truth-variable depth `1`. -/
  def WellScopedP (k : Nat) : PossTerm → Prop
    | .poss m => WellScopedT k m
    | .letdia s e => WellScopedT k s ∧ WellScopedP 1 e
    | .letboxP s e => WellScopedT k s ∧ WellScopedP k e

  /-- Truth-variable well-scopedness bound `WellScopedL k L` for lax expressions. -/
  def WellScopedL (k : Nat) : LaxTerm → Prop
    | .ret m => WellScopedT k m
    | .letval s l => WellScopedT k s ∧ WellScopedL (k + 1) l
    | .letboxL s l => WellScopedT k s ∧ WellScopedL k l
end

mutual
  /-- Renaming congruence on `Term` when renamings agree on all free variables within scope `k`. -/
  theorem renT_congr {k : Nat} {ρv₁ ρv₂ ρt₁ ρt₂ : Nat → Nat} {M : Term}
      (hws : WellScopedT k M) (hv : ∀ u, ρv₁ u = ρv₂ u) (ht : ∀ x, x < k → ρt₁ x = ρt₂ x) :
      renT ρv₁ ρt₁ M = renT ρv₂ ρt₂ M := by
    cases M with
    | tvar x => exact congrArg Term.tvar (ht x hws)
    | vvar u => exact congrArg Term.vvar (hv u)
    | lam A body =>
        apply congrArg (Term.lam A)
        refine renT_congr hws hv ?_
        intro x hx
        cases x with
        | zero => rfl
        | succ x => exact congrArg (· + 1) (ht x (Nat.lt_of_succ_lt_succ hx))
    | app f a =>
        rw [renT, renT, renT_congr hws.1 hv ht, renT_congr hws.2 hv ht]
    | pair a b =>
        rw [renT, renT, renT_congr hws.1 hv ht, renT_congr hws.2 hv ht]
    | fst p => exact congrArg Term.fst (renT_congr hws hv ht)
    | snd p => exact congrArg Term.snd (renT_congr hws hv ht)
    | inl B m => exact congrArg (Term.inl B) (renT_congr hws hv ht)
    | inr A m => exact congrArg (Term.inr A) (renT_congr hws hv ht)
    | case s l r =>
        rw [renT, renT, renT_congr hws.1 hv ht]
        congr 1
        · refine renT_congr hws.2.1 hv ?_
          intro x hx
          cases x with
          | zero => rfl
          | succ x => exact congrArg (· + 1) (ht x (Nat.lt_of_succ_lt_succ hx))
        · refine renT_congr hws.2.2 hv ?_
          intro x hx
          cases x with
          | zero => rfl
          | succ x => exact congrArg (· + 1) (ht x (Nat.lt_of_succ_lt_succ hx))
    | abort C m => exact congrArg (Term.abort C) (renT_congr hws hv ht)
    | box m =>
        exact congrArg Term.box (renT_congr hws hv (fun _ hx => (Nat.not_lt_zero _ hx).elim))
    | letbox s b =>
        rw [renT, renT, renT_congr hws.1 hv ht, renT_congr hws.2 (liftRen_congr hv) ht]
    | dia e => exact congrArg Term.dia (renP_congr hws hv ht)
    | val l => exact congrArg Term.val (renL_congr hws hv ht)

  /-- Renaming congruence on `PossTerm` within truth scope `k`. -/
  theorem renP_congr {k : Nat} {ρv₁ ρv₂ ρt₁ ρt₂ : Nat → Nat} {E : PossTerm}
      (hws : WellScopedP k E) (hv : ∀ u, ρv₁ u = ρv₂ u) (ht : ∀ x, x < k → ρt₁ x = ρt₂ x) :
      renP ρv₁ ρt₁ E = renP ρv₂ ρt₂ E := by
    cases E with
    | poss m => exact congrArg PossTerm.poss (renT_congr hws hv ht)
    | letdia s e =>
        rw [renP, renP, renT_congr hws.1 hv ht, renP_congr hws.2 hv (fun _ _ => rfl)]
    | letboxP s e =>
        rw [renP, renP, renT_congr hws.1 hv ht, renP_congr hws.2 (liftRen_congr hv) ht]

  /-- Renaming congruence on `LaxTerm` within truth scope `k`. -/
  theorem renL_congr {k : Nat} {ρv₁ ρv₂ ρt₁ ρt₂ : Nat → Nat} {L : LaxTerm}
      (hws : WellScopedL k L) (hv : ∀ u, ρv₁ u = ρv₂ u) (ht : ∀ x, x < k → ρt₁ x = ρt₂ x) :
      renL ρv₁ ρt₁ L = renL ρv₂ ρt₂ L := by
    cases L with
    | ret m => exact congrArg LaxTerm.ret (renT_congr hws hv ht)
    | letval s l =>
        rw [renL, renL, renT_congr hws.1 hv ht]
        congr 1
        refine renL_congr hws.2 hv ?_
        intro x hx
        cases x with
        | zero => rfl
        | succ x => exact congrArg (· + 1) (ht x (Nat.lt_of_succ_lt_succ hx))
    | letboxL s l =>
        rw [renL, renL, renT_congr hws.1 hv ht, renL_congr hws.2 (liftRen_congr hv) ht]
end

mutual
  /-- Identity renaming is the identity on `Term`. -/
  theorem renT_id (M : Term) : renT id id M = M := by
    cases M with
    | tvar _ => rfl
    | vvar _ => rfl
    | lam A body => simp [renT, liftRen_id, renT_id body]
    | app f a => simp [renT, renT_id f, renT_id a]
    | pair a b => simp [renT, renT_id a, renT_id b]
    | fst p => simp [renT, renT_id p]
    | snd p => simp [renT, renT_id p]
    | inl B m => simp [renT, renT_id m]
    | inr A m => simp [renT, renT_id m]
    | case s l r => simp [renT, liftRen_id, renT_id s, renT_id l, renT_id r]
    | abort C m => simp [renT, renT_id m]
    | box m => simp [renT, renT_id m]
    | letbox s b => simp [renT, liftRen_id, renT_id s, renT_id b]
    | dia e => simp [renT, renP_id e]
    | val l => simp [renT, renL_id l]

  /-- Identity renaming is the identity on `PossTerm`. -/
  theorem renP_id (E : PossTerm) : renP id id E = E := by
    cases E with
    | poss m => simp [renP, renT_id m]
    | letdia s e => simp [renP, renT_id s, renP_id e]
    | letboxP s e => simp [renP, liftRen_id, renT_id s, renP_id e]

  /-- Identity renaming is the identity on `LaxTerm`. -/
  theorem renL_id (L : LaxTerm) : renL id id L = L := by
    cases L with
    | ret m => simp [renL, renT_id m]
    | letval s l => simp [renL, liftRen_id, renT_id s, renL_id l]
    | letboxL s l => simp [renL, liftRen_id, renT_id s, renL_id l]
end

mutual
  /-- Renaming composition law on `Term`. -/
  theorem renT_comp (ρv₁ ρt₁ ρv₂ ρt₂ : Nat → Nat) (M : Term) :
      renT ρv₁ ρt₁ (renT ρv₂ ρt₂ M) = renT (ρv₁ ∘ ρv₂) (ρt₁ ∘ ρt₂) M := by
    cases M with
    | tvar _ => rfl
    | vvar _ => rfl
    | lam A body => simp [renT, renT_comp, liftRen_comp]
    | app f a => simp [renT, renT_comp]
    | pair a b => simp [renT, renT_comp]
    | fst p => simp [renT, renT_comp]
    | snd p => simp [renT, renT_comp]
    | inl B m => simp [renT, renT_comp]
    | inr A m => simp [renT, renT_comp]
    | case s l r => simp [renT, renT_comp, liftRen_comp]
    | abort C m => simp [renT, renT_comp]
    | box m => simp [renT, renT_comp]
    | letbox s b => simp [renT, renT_comp, liftRen_comp]
    | dia e => simp [renT, renP_comp]
    | val l => simp [renT, renL_comp]

  /-- Renaming composition law on `PossTerm`. -/
  theorem renP_comp (ρv₁ ρt₁ ρv₂ ρt₂ : Nat → Nat) (E : PossTerm) :
      renP ρv₁ ρt₁ (renP ρv₂ ρt₂ E) = renP (ρv₁ ∘ ρv₂) (ρt₁ ∘ ρt₂) E := by
    cases E with
    | poss m => simp [renP, renT_comp]
    | letdia s e => simp [renP, renT_comp, renP_comp]
    | letboxP s e => simp [renP, renT_comp, renP_comp, liftRen_comp]

  /-- Renaming composition law on `LaxTerm`. -/
  theorem renL_comp (ρv₁ ρt₁ ρv₂ ρt₂ : Nat → Nat) (L : LaxTerm) :
      renL ρv₁ ρt₁ (renL ρv₂ ρt₂ L) = renL (ρv₁ ∘ ρv₂) (ρt₁ ∘ ρt₂) L := by
    cases L with
    | ret m => simp [renL, renT_comp]
    | letval s l => simp [renL, renT_comp, renL_comp, liftRen_comp]
    | letboxL s l => simp [renL, renT_comp, renL_comp, liftRen_comp]
end

mutual
  /-- Renaming preserves truth-variable well-scopedness on `Term`. -/
  theorem wellScopedT_ren {k k' : Nat} {ρv ρt : Nat → Nat} {M : Term}
      (hws : WellScopedT k M) (hρ : ∀ x, x < k → ρt x < k') :
      WellScopedT k' (renT ρv ρt M) := by
    cases M with
    | tvar x => exact hρ x hws
    | vvar _ => trivial
    | lam A body =>
        dsimp only [renT, WellScopedT] at hws ⊢
        refine wellScopedT_ren hws ?_
        intro x hx
        cases x with
        | zero => exact Nat.zero_lt_succ _
        | succ x => exact Nat.succ_lt_succ (hρ x (Nat.lt_of_succ_lt_succ hx))
    | app f a => exact ⟨wellScopedT_ren hws.1 hρ, wellScopedT_ren hws.2 hρ⟩
    | pair a b => exact ⟨wellScopedT_ren hws.1 hρ, wellScopedT_ren hws.2 hρ⟩
    | fst p => exact wellScopedT_ren (M := p) hws hρ
    | snd p => exact wellScopedT_ren (M := p) hws hρ
    | inl B m => exact wellScopedT_ren (M := m) hws hρ
    | inr A m => exact wellScopedT_ren (M := m) hws hρ
    | case s l r =>
        dsimp only [renT, WellScopedT] at hws ⊢
        refine ⟨wellScopedT_ren hws.1 hρ, ?_, ?_⟩
        · refine wellScopedT_ren hws.2.1 ?_
          intro x hx
          cases x with
          | zero => exact Nat.zero_lt_succ _
          | succ x => exact Nat.succ_lt_succ (hρ x (Nat.lt_of_succ_lt_succ hx))
        · refine wellScopedT_ren hws.2.2 ?_
          intro x hx
          cases x with
          | zero => exact Nat.zero_lt_succ _
          | succ x => exact Nat.succ_lt_succ (hρ x (Nat.lt_of_succ_lt_succ hx))
    | abort C m => exact wellScopedT_ren (M := m) hws hρ
    | box m =>
        dsimp only [renT, WellScopedT] at hws ⊢
        exact wellScopedT_ren (M := m) hws (fun _ hx => hx)
    | letbox s b => exact ⟨wellScopedT_ren hws.1 hρ, wellScopedT_ren hws.2 hρ⟩
    | dia e => exact wellScopedP_ren (E := e) hws hρ
    | val l => exact wellScopedL_ren (L := l) hws hρ
  termination_by sizeOf M

  /-- Renaming preserves truth-variable well-scopedness on `PossTerm`. -/
  theorem wellScopedP_ren {k k' : Nat} {ρv ρt : Nat → Nat} {E : PossTerm}
      (hws : WellScopedP k E) (hρ : ∀ x, x < k → ρt x < k') :
      WellScopedP k' (renP ρv ρt E) := by
    cases E with
    | poss m => exact wellScopedT_ren (M := m) hws hρ
    | letdia s e =>
        dsimp only [renP, WellScopedP] at hws ⊢
        exact ⟨wellScopedT_ren hws.1 hρ, wellScopedP_ren (E := e) hws.2 (fun _ hx => hx)⟩
    | letboxP s e => exact ⟨wellScopedT_ren hws.1 hρ, wellScopedP_ren hws.2 hρ⟩
  termination_by sizeOf E

  /-- Renaming preserves truth-variable well-scopedness on `LaxTerm`. -/
  theorem wellScopedL_ren {k k' : Nat} {ρv ρt : Nat → Nat} {L : LaxTerm}
      (hws : WellScopedL k L) (hρ : ∀ x, x < k → ρt x < k') :
      WellScopedL k' (renL ρv ρt L) := by
    cases L with
    | ret m => exact wellScopedT_ren (M := m) hws hρ
    | letval s l =>
        dsimp only [renL, WellScopedL] at hws ⊢
        refine ⟨wellScopedT_ren hws.1 hρ, ?_⟩
        refine wellScopedL_ren hws.2 ?_
        intro x hx
        cases x with
        | zero => exact Nat.zero_lt_succ _
        | succ x => exact Nat.succ_lt_succ (hρ x (Nat.lt_of_succ_lt_succ hx))
    | letboxL s l => exact ⟨wellScopedT_ren hws.1 hρ, wellScopedL_ren hws.2 hρ⟩
  termination_by sizeOf L
end

/-- A truth-closed term (`WellScopedT 0 M`) is invariant under any truth renaming. -/
theorem renT_truth_closed {M : Term} (hws : WellScopedT 0 M) (ρv ρt : Nat → Nat) :
    renT ρv ρt M = renT ρv id M :=
  renT_congr hws (fun _ => rfl) (fun _ hx => (Nat.not_lt_zero _ hx).elim)

/-- Shifting truth variables on a truth-closed term is a no-op. -/
theorem shiftTT_truth_closed {M : Term} (hws : WellScopedT 0 M) :
    shiftTT M = M := by
  rw [shiftTT, renT_truth_closed hws, renT_id]

/-- Shifting validity variables preserves truth-closedness. -/
theorem wellScopedT_zero_shiftVT {M : Term} (hws : WellScopedT 0 M) :
    WellScopedT 0 (shiftVT M) :=
  wellScopedT_ren hws (fun _ hx => (Nat.not_lt_zero _ hx).elim)

/-- Truth-scope monotonicity for `WellScopedT`. -/
theorem wellScopedT_mono {k k' : Nat} {M : Term} (hws : WellScopedT k M) (hle : k ≤ k') :
    WellScopedT k' M := by
  have h := wellScopedT_ren (ρv := id) (ρt := id) hws (fun x hx => Nat.lt_of_lt_of_le hx hle)
  simpa [renT_id] using h

/-! ## 4. Parallel Substitution (`subT`, `subP`, `subL`) -/

/-- Lift a validity substitution under one newly bound validity variable. -/
def liftSubVV (σv : Nat → Term) : Nat → Term
  | 0 => .vvar 0
  | u + 1 => shiftVT (σv u)

/-- Lift a truth substitution under one newly bound validity variable. -/
def liftSubVT (σt : Nat → Term) : Nat → Term :=
  fun x => shiftVT (σt x)

/-- Lift a truth substitution under one newly bound truth variable. -/
def liftSubTT (σt : Nat → Term) : Nat → Term
  | 0 => .tvar 0
  | x + 1 => shiftTT (σt x)

/-- Single-variable extension of a substitution environment (`0 ↦ M`, `n + 1 ↦ σ n`). -/
def consSub (M : Term) (σ : Nat → Term) : Nat → Term
  | 0 => M
  | n + 1 => σ n

/-- A validity substitution is truth-closed when every substituted term has zero free truth
variables (`WellScopedT 0`). -/
def ValidSubClosed (σv : Nat → Term) : Prop :=
  ∀ u, WellScopedT 0 (σv u)

/-- The identity validity substitution `.vvar` is truth-closed. -/
theorem validSubClosed_vvar : ValidSubClosed Term.vvar :=
  fun _ => trivial

/-- Extending a truth-closed validity substitution with a truth-closed term remains
truth-closed. -/
theorem validSubClosed_cons {M : Term} {σv : Nat → Term}
    (hM : WellScopedT 0 M) (hσ : ValidSubClosed σv) :
    ValidSubClosed (consSub M σv)
  | 0 => hM
  | u + 1 => hσ u

/-- Lifting a truth-closed validity substitution under a validity binder preserves
truth-closedness. -/
theorem validSubClosed_lift {σv : Nat → Term} (hσ : ValidSubClosed σv) :
    ValidSubClosed (liftSubVV σv)
  | 0 => trivial
  | u + 1 => wellScopedT_zero_shiftVT (hσ u)

mutual
  /-- Simultaneous substitution of validity variables (`σv`) and truth variables (`σt`) in a
  `Term`. -/
  def subT (σv σt : Nat → Term) : Term → Term
    | .tvar x => σt x
    | .vvar u => σv u
    | .lam A body => .lam A (subT σv (liftSubTT σt) body)
    | .app f a => .app (subT σv σt f) (subT σv σt a)
    | .pair a b => .pair (subT σv σt a) (subT σv σt b)
    | .fst p => .fst (subT σv σt p)
    | .snd p => .snd (subT σv σt p)
    | .inl B m => .inl B (subT σv σt m)
    | .inr A m => .inr A (subT σv σt m)
    | .case s l r =>
        .case (subT σv σt s) (subT σv (liftSubTT σt) l) (subT σv (liftSubTT σt) r)
    | .abort C m => .abort C (subT σv σt m)
    | .box m => .box (subT σv Term.tvar m)
    | .letbox s b => .letbox (subT σv σt s) (subT (liftSubVV σv) (liftSubVT σt) b)
    | .dia e => .dia (subP σv σt e)
    | .val l => .val (subL σv σt l)

  /-- Simultaneous substitution in a `PossTerm`. -/
  def subP (σv σt : Nat → Term) : PossTerm → PossTerm
    | .poss m => .poss (subT σv σt m)
    | .letdia s e => .letdia (subT σv σt s) (subP σv Term.tvar e)
    | .letboxP s e => .letboxP (subT σv σt s) (subP (liftSubVV σv) (liftSubVT σt) e)

  /-- Simultaneous substitution in a `LaxTerm`. -/
  def subL (σv σt : Nat → Term) : LaxTerm → LaxTerm
    | .ret m => .ret (subT σv σt m)
    | .letval s l => .letval (subT σv σt s) (subL σv (liftSubTT σt) l)
    | .letboxL s l => .letboxL (subT σv σt s) (subL (liftSubVV σv) (liftSubVT σt) l)
end

/-- Single truth-variable substitution `[M/x]N` on `Term`. -/
abbrev substTT (M N : Term) : Term := subT Term.vvar (consSub M Term.tvar) N

/-- Single validity-variable substitution `⟦M/u⟧N` on `Term`. -/
abbrev substVT (M N : Term) : Term := subT (consSub M Term.vvar) Term.tvar N

/-- Single truth-variable substitution `[M/x]E` on `PossTerm`. -/
abbrev substTP (M : Term) (E : PossTerm) : PossTerm := subP Term.vvar (consSub M Term.tvar) E

/-- Single validity-variable substitution `⟦M/u⟧E` on `PossTerm`. -/
abbrev substVP (M : Term) (E : PossTerm) : PossTerm := subP (consSub M Term.vvar) Term.tvar E

/-- Single truth-variable substitution `[M/x]L` on `LaxTerm`. -/
abbrev substTL (M : Term) (L : LaxTerm) : LaxTerm := subL Term.vvar (consSub M Term.tvar) L

/-- Single validity-variable substitution `⟦M/u⟧L` on `LaxTerm`. -/
abbrev substVL (M : Term) (L : LaxTerm) : LaxTerm := subL (consSub M Term.vvar) Term.tvar L

/-- Lifting `.vvar` yields `.vvar`. -/
theorem liftSubVV_vvar : liftSubVV Term.vvar = Term.vvar := by
  funext u; cases u <;> rfl

/-- Lifting `.tvar` under a validity binder yields `.tvar`. -/
theorem liftSubVT_tvar : liftSubVT Term.tvar = Term.tvar := by
  funext x; rfl

/-- Lifting `.tvar` under a truth binder yields `.tvar`. -/
theorem liftSubTT_tvar : liftSubTT Term.tvar = Term.tvar := by
  funext x; cases x <;> rfl

mutual
  /-- Substitution congruence on `Term` within truth scope `k`. -/
  theorem subT_congr {k : Nat} {σv₁ σv₂ σt₁ σt₂ : Nat → Term} {M : Term}
      (hws : WellScopedT k M) (hv : ∀ u, σv₁ u = σv₂ u) (ht : ∀ x, x < k → σt₁ x = σt₂ x) :
      subT σv₁ σt₁ M = subT σv₂ σt₂ M := by
    cases M with
    | tvar x => exact ht x hws
    | vvar u => exact hv u
    | lam A body =>
        apply congrArg (Term.lam A)
        refine subT_congr hws hv ?_
        intro x hx
        cases x with
        | zero => rfl
        | succ x => exact congrArg shiftTT (ht x (Nat.lt_of_succ_lt_succ hx))
    | app f a =>
        rw [subT, subT, subT_congr hws.1 hv ht, subT_congr hws.2 hv ht]
    | pair a b =>
        rw [subT, subT, subT_congr hws.1 hv ht, subT_congr hws.2 hv ht]
    | fst p => exact congrArg Term.fst (subT_congr hws hv ht)
    | snd p => exact congrArg Term.snd (subT_congr hws hv ht)
    | inl B m => exact congrArg (Term.inl B) (subT_congr hws hv ht)
    | inr A m => exact congrArg (Term.inr A) (subT_congr hws hv ht)
    | case s l r =>
        rw [subT, subT, subT_congr hws.1 hv ht]
        congr 1
        · refine subT_congr hws.2.1 hv ?_
          intro x hx
          cases x with
          | zero => rfl
          | succ x => exact congrArg shiftTT (ht x (Nat.lt_of_succ_lt_succ hx))
        · refine subT_congr hws.2.2 hv ?_
          intro x hx
          cases x with
          | zero => rfl
          | succ x => exact congrArg shiftTT (ht x (Nat.lt_of_succ_lt_succ hx))
    | abort C m => exact congrArg (Term.abort C) (subT_congr hws hv ht)
    | box m =>
        exact congrArg Term.box (subT_congr hws hv (fun _ hx => (Nat.not_lt_zero _ hx).elim))
    | letbox s b =>
        rw [subT, subT, subT_congr hws.1 hv ht]
        congr 1
        refine subT_congr hws.2 ?_ (fun x hx => congrArg shiftVT (ht x hx))
        intro u; cases u with
        | zero => rfl
        | succ u => exact congrArg shiftVT (hv u)
    | dia e => exact congrArg Term.dia (subP_congr hws hv ht)
    | val l => exact congrArg Term.val (subL_congr hws hv ht)

  /-- Substitution congruence on `PossTerm` within truth scope `k`. -/
  theorem subP_congr {k : Nat} {σv₁ σv₂ σt₁ σt₂ : Nat → Term} {E : PossTerm}
      (hws : WellScopedP k E) (hv : ∀ u, σv₁ u = σv₂ u) (ht : ∀ x, x < k → σt₁ x = σt₂ x) :
      subP σv₁ σt₁ E = subP σv₂ σt₂ E := by
    cases E with
    | poss m => exact congrArg PossTerm.poss (subT_congr hws hv ht)
    | letdia s e =>
        rw [subP, subP, subT_congr hws.1 hv ht, subP_congr hws.2 hv (fun _ _ => rfl)]
    | letboxP s e =>
        rw [subP, subP, subT_congr hws.1 hv ht]
        congr 1
        refine subP_congr hws.2 ?_ (fun x hx => congrArg shiftVT (ht x hx))
        intro u; cases u with
        | zero => rfl
        | succ u => exact congrArg shiftVT (hv u)

  /-- Substitution congruence on `LaxTerm` within truth scope `k`. -/
  theorem subL_congr {k : Nat} {σv₁ σv₂ σt₁ σt₂ : Nat → Term} {L : LaxTerm}
      (hws : WellScopedL k L) (hv : ∀ u, σv₁ u = σv₂ u) (ht : ∀ x, x < k → σt₁ x = σt₂ x) :
      subL σv₁ σt₁ L = subL σv₂ σt₂ L := by
    cases L with
    | ret m => exact congrArg LaxTerm.ret (subT_congr hws hv ht)
    | letval s l =>
        rw [subL, subL, subT_congr hws.1 hv ht]
        congr 1
        refine subL_congr hws.2 hv ?_
        intro x hx
        cases x with
        | zero => rfl
        | succ x => exact congrArg shiftTT (ht x (Nat.lt_of_succ_lt_succ hx))
    | letboxL s l =>
        rw [subL, subL, subT_congr hws.1 hv ht]
        congr 1
        refine subL_congr hws.2 ?_ (fun x hx => congrArg shiftVT (ht x hx))
        intro u; cases u with
        | zero => rfl
        | succ u => exact congrArg shiftVT (hv u)
end

mutual
  /-- Identity substitution is the identity on `Term`. -/
  theorem subT_id (M : Term) : subT Term.vvar Term.tvar M = M := by
    cases M with
    | tvar _ => rfl
    | vvar _ => rfl
    | lam A body => simp [subT, liftSubTT_tvar, subT_id body]
    | app f a => simp [subT, subT_id f, subT_id a]
    | pair a b => simp [subT, subT_id a, subT_id b]
    | fst p => simp [subT, subT_id p]
    | snd p => simp [subT, subT_id p]
    | inl B m => simp [subT, subT_id m]
    | inr A m => simp [subT, subT_id m]
    | case s l r => simp [subT, liftSubTT_tvar, subT_id s, subT_id l, subT_id r]
    | abort C m => simp [subT, subT_id m]
    | box m => simp [subT, subT_id m]
    | letbox s b => simp [subT, liftSubVV_vvar, liftSubVT_tvar, subT_id s, subT_id b]
    | dia e => simp [subT, subP_id e]
    | val l => simp [subT, subL_id l]

  /-- Identity substitution is the identity on `PossTerm`. -/
  theorem subP_id (E : PossTerm) : subP Term.vvar Term.tvar E = E := by
    cases E with
    | poss m => simp [subP, subT_id m]
    | letdia s e => simp [subP, subT_id s, subP_id e]
    | letboxP s e => simp [subP, liftSubVV_vvar, liftSubVT_tvar, subT_id s, subP_id e]

  /-- Identity substitution is the identity on `LaxTerm`. -/
  theorem subL_id (L : LaxTerm) : subL Term.vvar Term.tvar L = L := by
    cases L with
    | ret m => simp [subL, subT_id m]
    | letval s l => simp [subL, liftSubTT_tvar, subT_id s, subL_id l]
    | letboxL s l => simp [subL, liftSubVV_vvar, liftSubVT_tvar, subT_id s, subL_id l]
end

/-- A truth-closed term (`WellScopedT 0 M`) ignores the truth-substitution map `σt`. -/
theorem subT_truth_closed {M : Term} (hws : WellScopedT 0 M) (σv σt : Nat → Term) :
    subT σv σt M = subT σv Term.tvar M :=
  subT_congr hws (fun _ => rfl) (fun _ hx => (Nat.not_lt_zero _ hx).elim)

mutual
  /-- Parallel substitution preserves truth-variable well-scopedness on `Term`. -/
  theorem wellScopedT_sub {k k' : Nat} {σv σt : Nat → Term} {M : Term}
      (hws : WellScopedT k M) (hv : ValidSubClosed σv)
      (ht : ∀ x, x < k → WellScopedT k' (σt x)) :
      WellScopedT k' (subT σv σt M) := by
    cases M with
    | tvar x => exact ht x hws
    | vvar u => exact wellScopedT_mono (hv u) (Nat.zero_le k')
    | lam A body =>
        dsimp only [subT, WellScopedT] at hws ⊢
        refine wellScopedT_sub hws hv ?_
        intro x hx
        cases x with
        | zero => exact Nat.zero_lt_succ _
        | succ x =>
            exact wellScopedT_ren (ht x (Nat.lt_of_succ_lt_succ hx))
              (fun y hy => Nat.succ_lt_succ hy)
    | app f a => exact ⟨wellScopedT_sub hws.1 hv ht, wellScopedT_sub hws.2 hv ht⟩
    | pair a b => exact ⟨wellScopedT_sub hws.1 hv ht, wellScopedT_sub hws.2 hv ht⟩
    | fst p => exact wellScopedT_sub (M := p) hws hv ht
    | snd p => exact wellScopedT_sub (M := p) hws hv ht
    | inl B m => exact wellScopedT_sub (M := m) hws hv ht
    | inr A m => exact wellScopedT_sub (M := m) hws hv ht
    | case s l r =>
        dsimp only [subT, WellScopedT] at hws ⊢
        refine ⟨wellScopedT_sub hws.1 hv ht, ?_, ?_⟩
        · refine wellScopedT_sub hws.2.1 hv ?_
          intro x hx
          cases x with
          | zero => exact Nat.zero_lt_succ _
          | succ x =>
              exact wellScopedT_ren (ht x (Nat.lt_of_succ_lt_succ hx))
                (fun y hy => Nat.succ_lt_succ hy)
        · refine wellScopedT_sub hws.2.2 hv ?_
          intro x hx
          cases x with
          | zero => exact Nat.zero_lt_succ _
          | succ x =>
              exact wellScopedT_ren (ht x (Nat.lt_of_succ_lt_succ hx))
                (fun y hy => Nat.succ_lt_succ hy)
    | abort C m => exact wellScopedT_sub (M := m) hws hv ht
    | box m =>
        dsimp only [subT, WellScopedT] at hws ⊢
        exact wellScopedT_sub (M := m) hws hv (fun _ hx => (Nat.not_lt_zero _ hx).elim)
    | letbox s b =>
        refine ⟨wellScopedT_sub hws.1 hv ht, ?_⟩
        exact wellScopedT_sub hws.2 (validSubClosed_lift hv)
          (fun x hx => wellScopedT_ren (ht x hx) (fun y hy => hy))
    | dia e => exact wellScopedP_sub (E := e) hws hv ht
    | val l => exact wellScopedL_sub (L := l) hws hv ht
  termination_by sizeOf M

  /-- Parallel substitution preserves truth-variable well-scopedness on `PossTerm`. -/
  theorem wellScopedP_sub {k k' : Nat} {σv σt : Nat → Term} {E : PossTerm}
      (hws : WellScopedP k E) (hv : ValidSubClosed σv)
      (ht : ∀ x, x < k → WellScopedT k' (σt x)) :
      WellScopedP k' (subP σv σt E) := by
    cases E with
    | poss m => exact wellScopedT_sub (M := m) hws hv ht
    | letdia s e =>
        dsimp only [subP, WellScopedP] at hws ⊢
        exact ⟨wellScopedT_sub hws.1 hv ht, wellScopedP_sub (E := e) hws.2 hv (fun _ hx => hx)⟩
    | letboxP s e =>
        refine ⟨wellScopedT_sub hws.1 hv ht, ?_⟩
        exact wellScopedP_sub hws.2 (validSubClosed_lift hv)
          (fun x hx => wellScopedT_ren (ht x hx) (fun y hy => hy))
  termination_by sizeOf E

  /-- Parallel substitution preserves truth-variable well-scopedness on `LaxTerm`. -/
  theorem wellScopedL_sub {k k' : Nat} {σv σt : Nat → Term} {L : LaxTerm}
      (hws : WellScopedL k L) (hv : ValidSubClosed σv)
      (ht : ∀ x, x < k → WellScopedT k' (σt x)) :
      WellScopedL k' (subL σv σt L) := by
    cases L with
    | ret m => exact wellScopedT_sub (M := m) hws hv ht
    | letval s l =>
        dsimp only [subL, WellScopedL] at hws ⊢
        refine ⟨wellScopedT_sub hws.1 hv ht, ?_⟩
        refine wellScopedL_sub hws.2 hv ?_
        intro x hx
        cases x with
        | zero => exact Nat.zero_lt_succ _
        | succ x =>
            exact wellScopedT_ren (ht x (Nat.lt_of_succ_lt_succ hx))
              (fun y hy => Nat.succ_lt_succ hy)
    | letboxL s l =>
        refine ⟨wellScopedT_sub hws.1 hv ht, ?_⟩
        exact wellScopedL_sub hws.2 (validSubClosed_lift hv)
          (fun x hx => wellScopedT_ren (ht x hx) (fun y hy => hy))
  termination_by sizeOf L
end

/-! ## 5. Renaming-Substitution and Substitution-Composition Laws -/

mutual
  /-- Substitution after renaming on `Term`: `subT σv σt (renT ρv ρt M) = subT (σv ∘ ρv) (σt ∘ ρt) M`. -/
  theorem subT_renT (σv σt : Nat → Term) (ρv ρt : Nat → Nat) (M : Term) :
      subT σv σt (renT ρv ρt M) = subT (σv ∘ ρv) (σt ∘ ρt) M := by
    cases M with
    | tvar _ => rfl
    | vvar _ => rfl
    | lam A body =>
        apply congrArg (Term.lam A)
        rw [subT_renT]
        have h : liftSubTT σt ∘ liftRen ρt = liftSubTT (σt ∘ ρt) := by
          funext x; cases x <;> rfl
        rw [h]
    | app f a => simp [renT, subT, subT_renT]
    | pair a b => simp [renT, subT, subT_renT]
    | fst p => simp [renT, subT, subT_renT]
    | snd p => simp [renT, subT, subT_renT]
    | inl B m => simp [renT, subT, subT_renT]
    | inr A m => simp [renT, subT, subT_renT]
    | case s l r =>
        have h : liftSubTT σt ∘ liftRen ρt = liftSubTT (σt ∘ ρt) := by
          funext x; cases x <;> rfl
        simp [renT, subT, subT_renT, h]
    | abort C m => simp [renT, subT, subT_renT]
    | box m => simp [renT, subT, subT_renT]
    | letbox s b =>
        have hv : liftSubVV σv ∘ liftRen ρv = liftSubVV (σv ∘ ρv) := by
          funext u; cases u <;> rfl
        have ht : liftSubVT σt ∘ ρt = liftSubVT (σt ∘ ρt) := by
          funext x; rfl
        simp [renT, subT, subT_renT, hv, ht]
    | dia e => simp [renT, subT, subP_renP]
    | val l => simp [renT, subT, subL_renL]

  /-- Substitution after renaming on `PossTerm`. -/
  theorem subP_renP (σv σt : Nat → Term) (ρv ρt : Nat → Nat) (E : PossTerm) :
      subP σv σt (renP ρv ρt E) = subP (σv ∘ ρv) (σt ∘ ρt) E := by
    cases E with
    | poss m => simp [renP, subP, subT_renT]
    | letdia s e => simp [renP, subP, subT_renT, subP_renP]
    | letboxP s e =>
        have hv : liftSubVV σv ∘ liftRen ρv = liftSubVV (σv ∘ ρv) := by
          funext u; cases u <;> rfl
        have ht : liftSubVT σt ∘ ρt = liftSubVT (σt ∘ ρt) := by
          funext x; rfl
        simp [renP, subP, subT_renT, subP_renP, hv, ht]

  /-- Substitution after renaming on `LaxTerm`. -/
  theorem subL_renL (σv σt : Nat → Term) (ρv ρt : Nat → Nat) (L : LaxTerm) :
      subL σv σt (renL ρv ρt L) = subL (σv ∘ ρv) (σt ∘ ρt) L := by
    cases L with
    | ret m => simp [renL, subL, subT_renT]
    | letval s l =>
        have h : liftSubTT σt ∘ liftRen ρt = liftSubTT (σt ∘ ρt) := by
          funext x; cases x <;> rfl
        simp [renL, subL, subT_renT, subL_renL, h]
    | letboxL s l =>
        have hv : liftSubVV σv ∘ liftRen ρv = liftSubVV (σv ∘ ρv) := by
          funext u; cases u <;> rfl
        have ht : liftSubVT σt ∘ ρt = liftSubVT (σt ∘ ρt) := by
          funext x; rfl
        simp [renL, subL, subT_renT, subL_renL, hv, ht]
end

mutual
  /-- Renaming after substitution on `Term`, assuming truth-closed validity substitution `σv`. -/
  theorem renT_subT {ρv ρt : Nat → Nat} {σv σt : Nat → Term} (hσv : ValidSubClosed σv) (M : Term) :
      renT ρv ρt (subT σv σt M) =
        subT (fun u => renT ρv id (σv u)) (fun x => renT ρv ρt (σt x)) M := by
    cases M with
    | tvar _ => rfl
    | vvar u => exact renT_truth_closed (hσv u) ρv ρt
    | lam A body =>
        apply congrArg (Term.lam A)
        rw [renT_subT hσv]
        have ht : (fun x => renT ρv (liftRen ρt) (liftSubTT σt x)) =
            liftSubTT (fun x => renT ρv ρt (σt x)) := by
          funext x
          cases x with
          | zero => rfl
          | succ x =>
              simp only [liftSubTT, shiftTT, renT_comp]
              rfl
        rw [ht]
    | app f a => simp [renT, subT, renT_subT hσv]
    | pair a b => simp [renT, subT, renT_subT hσv]
    | fst p => simp [renT, subT, renT_subT hσv]
    | snd p => simp [renT, subT, renT_subT hσv]
    | inl B m => simp [renT, subT, renT_subT hσv]
    | inr A m => simp [renT, subT, renT_subT hσv]
    | case s l r =>
        have ht : (fun x => renT ρv (liftRen ρt) (liftSubTT σt x)) =
            liftSubTT (fun x => renT ρv ρt (σt x)) := by
          funext x
          cases x with
          | zero => rfl
          | succ x =>
              simp only [liftSubTT, shiftTT, renT_comp]
              rfl
        simp [renT, subT, renT_subT hσv, ht]
    | abort C m => simp [renT, subT, renT_subT hσv]
    | box m =>
        apply congrArg Term.box
        rw [renT_subT hσv]
        rfl
    | letbox s b =>
        have hv : (fun u => renT (liftRen ρv) id (liftSubVV σv u)) =
            liftSubVV (fun u => renT ρv id (σv u)) := by
          funext u
          cases u with
          | zero => rfl
          | succ u =>
              simp only [liftSubVV, shiftVT, renT_comp]
              rfl
        have ht : (fun x => renT (liftRen ρv) ρt (liftSubVT σt x)) =
            liftSubVT (fun x => renT ρv ρt (σt x)) := by
          funext x
          simp only [liftSubVT, shiftVT, renT_comp]
          rfl
        simp [renT, subT, renT_subT hσv, renT_subT (validSubClosed_lift hσv), hv, ht]
    | dia e => simp [renT, subT, renP_subP hσv]
    | val l => simp [renT, subT, renL_subL hσv]

  /-- Renaming after substitution on `PossTerm`. -/
  theorem renP_subP {ρv ρt : Nat → Nat} {σv σt : Nat → Term} (hσv : ValidSubClosed σv)
      (E : PossTerm) :
      renP ρv ρt (subP σv σt E) =
        subP (fun u => renT ρv id (σv u)) (fun x => renT ρv ρt (σt x)) E := by
    cases E with
    | poss m => simp [renP, subP, renT_subT hσv]
    | letdia s e =>
        simp only [renP, subP, renT_subT hσv, renP_subP hσv]
        rfl
    | letboxP s e =>
        have hv : (fun u => renT (liftRen ρv) id (liftSubVV σv u)) =
            liftSubVV (fun u => renT ρv id (σv u)) := by
          funext u
          cases u with
          | zero => rfl
          | succ u =>
              simp only [liftSubVV, shiftVT, renT_comp]
              rfl
        have ht : (fun x => renT (liftRen ρv) ρt (liftSubVT σt x)) =
            liftSubVT (fun x => renT ρv ρt (σt x)) := by
          funext x
          simp only [liftSubVT, shiftVT, renT_comp]
          rfl
        simp [renP, subP, renT_subT hσv, renP_subP (validSubClosed_lift hσv), hv, ht]

  /-- Renaming after substitution on `LaxTerm`. -/
  theorem renL_subL {ρv ρt : Nat → Nat} {σv σt : Nat → Term} (hσv : ValidSubClosed σv)
      (L : LaxTerm) :
      renL ρv ρt (subL σv σt L) =
        subL (fun u => renT ρv id (σv u)) (fun x => renT ρv ρt (σt x)) L := by
    cases L with
    | ret m => simp [renL, subL, renT_subT hσv]
    | letval s l =>
        have ht : (fun x => renT ρv (liftRen ρt) (liftSubTT σt x)) =
            liftSubTT (fun x => renT ρv ρt (σt x)) := by
          funext x
          cases x with
          | zero => rfl
          | succ x =>
              simp only [liftSubTT, shiftTT, renT_comp]
              rfl
        simp [renL, subL, renT_subT hσv, renL_subL hσv, ht]
    | letboxL s l =>
        have hv : (fun u => renT (liftRen ρv) id (liftSubVV σv u)) =
            liftSubVV (fun u => renT ρv id (σv u)) := by
          funext u
          cases u with
          | zero => rfl
          | succ u =>
              simp only [liftSubVV, shiftVT, renT_comp]
              rfl
        have ht : (fun x => renT (liftRen ρv) ρt (liftSubVT σt x)) =
            liftSubVT (fun x => renT ρv ρt (σt x)) := by
          funext x
          simp only [liftSubVT, shiftVT, renT_comp]
          rfl
        simp [renL, subL, renT_subT hσv, renL_subL (validSubClosed_lift hσv), hv, ht]
end

mutual
  /-- Parallel substitution composition on `Term`, assuming truth-closed validity substitutions. -/
  theorem subT_comp {τv τt σv σt : Nat → Term}
      (hτv : ValidSubClosed τv) (hσv : ValidSubClosed σv) (M : Term) :
      subT τv τt (subT σv σt M) =
        subT (fun u => subT τv Term.tvar (σv u)) (fun x => subT τv τt (σt x)) M := by
    cases M with
    | tvar _ => rfl
    | vvar u => exact subT_truth_closed (hσv u) τv τt
    | lam A body =>
        apply congrArg (Term.lam A)
        rw [subT_comp hτv hσv]
        have ht : (fun x => subT τv (liftSubTT τt) (liftSubTT σt x)) =
            liftSubTT (fun x => subT τv τt (σt x)) := by
          funext x
          cases x with
          | zero => rfl
          | succ x =>
              simp only [liftSubTT, shiftTT, subT_renT, renT_subT hτv]
              have hv : (fun u => renT id id (τv u)) = τv := by
                funext u; exact renT_id (τv u)
              rw [hv]
              rfl
        rw [ht]
    | app f a => simp [subT, subT_comp hτv hσv]
    | pair a b => simp [subT, subT_comp hτv hσv]
    | fst p => simp [subT, subT_comp hτv hσv]
    | snd p => simp [subT, subT_comp hτv hσv]
    | inl B m => simp [subT, subT_comp hτv hσv]
    | inr A m => simp [subT, subT_comp hτv hσv]
    | case s l r =>
        have ht : (fun x => subT τv (liftSubTT τt) (liftSubTT σt x)) =
            liftSubTT (fun x => subT τv τt (σt x)) := by
          funext x
          cases x with
          | zero => rfl
          | succ x =>
              simp only [liftSubTT, shiftTT, subT_renT, renT_subT hτv]
              have hv : (fun u => renT id id (τv u)) = τv := by
                funext u; exact renT_id (τv u)
              rw [hv]
              rfl
        simp [subT, subT_comp hτv hσv, ht]
    | abort C m => simp [subT, subT_comp hτv hσv]
    | box m =>
        apply congrArg Term.box
        rw [subT_comp hτv hσv]
        rfl
    | letbox s b =>
        have hv : (fun u => subT (liftSubVV τv) Term.tvar (liftSubVV σv u)) =
            liftSubVV (fun u => subT τv Term.tvar (σv u)) := by
          funext u
          cases u with
          | zero => rfl
          | succ u =>
              simp only [liftSubVV, shiftVT, subT_renT, renT_subT hτv]
              rfl
        have ht : (fun x => subT (liftSubVV τv) (liftSubVT τt) (liftSubVT σt x)) =
            liftSubVT (fun x => subT τv τt (σt x)) := by
          funext x
          simp only [liftSubVT, shiftVT, subT_renT, renT_subT hτv]
          rfl
        simp [subT, subT_comp hτv hσv,
          subT_comp (validSubClosed_lift hτv) (validSubClosed_lift hσv), hv, ht]
    | dia e => simp [subT, subP_comp hτv hσv]
    | val l => simp [subT, subL_comp hτv hσv]

  /-- Parallel substitution composition on `PossTerm`. -/
  theorem subP_comp {τv τt σv σt : Nat → Term}
      (hτv : ValidSubClosed τv) (hσv : ValidSubClosed σv) (E : PossTerm) :
      subP τv τt (subP σv σt E) =
        subP (fun u => subT τv Term.tvar (σv u)) (fun x => subT τv τt (σt x)) E := by
    cases E with
    | poss m => simp [subP, subT_comp hτv hσv]
    | letdia s e =>
        simp only [subP, subT_comp hτv hσv, subP_comp hτv hσv]
        rfl
    | letboxP s e =>
        have hv : (fun u => subT (liftSubVV τv) Term.tvar (liftSubVV σv u)) =
            liftSubVV (fun u => subT τv Term.tvar (σv u)) := by
          funext u
          cases u with
          | zero => rfl
          | succ u =>
              simp only [liftSubVV, shiftVT, subT_renT, renT_subT hτv]
              rfl
        have ht : (fun x => subT (liftSubVV τv) (liftSubVT τt) (liftSubVT σt x)) =
            liftSubVT (fun x => subT τv τt (σt x)) := by
          funext x
          simp only [liftSubVT, shiftVT, subT_renT, renT_subT hτv]
          rfl
        simp [subP, subT_comp hτv hσv,
          subP_comp (validSubClosed_lift hτv) (validSubClosed_lift hσv), hv, ht]

  /-- Parallel substitution composition on `LaxTerm`. -/
  theorem subL_comp {τv τt σv σt : Nat → Term}
      (hτv : ValidSubClosed τv) (hσv : ValidSubClosed σv) (L : LaxTerm) :
      subL τv τt (subL σv σt L) =
        subL (fun u => subT τv Term.tvar (σv u)) (fun x => subT τv τt (σt x)) L := by
    cases L with
    | ret m => simp [subL, subT_comp hτv hσv]
    | letval s l =>
        have ht : (fun x => subT τv (liftSubTT τt) (liftSubTT σt x)) =
            liftSubTT (fun x => subT τv τt (σt x)) := by
          funext x
          cases x with
          | zero => rfl
          | succ x =>
              simp only [liftSubTT, shiftTT, subT_renT, renT_subT hτv]
              have hv : (fun u => renT id id (τv u)) = τv := by
                funext u; exact renT_id (τv u)
              rw [hv]
              rfl
        simp [subL, subT_comp hτv hσv, subL_comp hτv hσv, ht]
    | letboxL s l =>
        have hv : (fun u => subT (liftSubVV τv) Term.tvar (liftSubVV σv u)) =
            liftSubVV (fun u => subT τv Term.tvar (σv u)) := by
          funext u
          cases u with
          | zero => rfl
          | succ u =>
              simp only [liftSubVV, shiftVT, subT_renT, renT_subT hτv]
              rfl
        have ht : (fun x => subT (liftSubVV τv) (liftSubVT τt) (liftSubVT σt x)) =
            liftSubVT (fun x => subT τv τt (σt x)) := by
          funext x
          simp only [liftSubVT, shiftVT, subT_renT, renT_subT hτv]
          rfl
        simp [subL, subT_comp hτv hσv,
          subL_comp (validSubClosed_lift hτv) (validSubClosed_lift hσv), hv, ht]
end

/-- Substituting into a truth-shifted term cancels the shift (`[M/x](shiftTT N) = N`). -/
theorem substTT_shiftTT (M N : Term) : substTT M (shiftTT N) = N := by
  simp only [substTT, shiftTT, subT_renT]
  exact subT_id N

/-- Substituting into a validity-shifted term cancels the shift (`⟦M/u⟧(shiftVT N) = N`). -/
theorem substVT_shiftVT (M N : Term) : substVT M (shiftVT N) = N := by
  simp only [substVT, shiftVT, subT_renT]
  exact subT_id N

/-- Substituting into a validity-shifted possibility term cancels the shift. -/
theorem substVP_shiftVP (M : Term) (E : PossTerm) : substVP M (shiftVP E) = E := by
  simp only [substVP, shiftVP, subP_renP]
  exact subP_id E

/-- Substituting into a validity-shifted lax term cancels the shift. -/
theorem substVL_shiftVL (M : Term) (L : LaxTerm) : substVL M (shiftVL L) = L := by
  simp only [substVL, shiftVL, subL_renL]
  exact subL_id L

/-! ## 6. Dual-Context Typing Judgments (`HasTy`, `HasPoss`, `HasLax`) -/

mutual
  /-- Dual-context truth judgment `Δ ; Γ ⊢ M : A` of Pfenning & Davies (2001). -/
  inductive HasTy : Ctx → Ctx → Term → Ty → Prop where
    -- Local truth hypothesis `x : A ∈ Γ`.
    | tvar {Δ Γ : Ctx} {x : Nat} {A : Ty} :
        Γ[x]? = some A → HasTy Δ Γ (.tvar x) A
    -- Global validity hypothesis `u : A ∈ Δ`.
    | vvar {Δ Γ : Ctx} {u : Nat} {A : Ty} :
        Δ[u]? = some A → HasTy Δ Γ (.vvar u) A
    -- Implication introduction `→I`.
    | lam {Δ Γ : Ctx} {A B : Ty} {body : Term} :
        HasTy Δ (A :: Γ) body B → HasTy Δ Γ (.lam A body) (.arr A B)
    -- Implication elimination `→E`.
    | app {Δ Γ : Ctx} {A B : Ty} {f a : Term} :
        HasTy Δ Γ f (.arr A B) → HasTy Δ Γ a A → HasTy Δ Γ (.app f a) B
    -- Product introduction `×I`.
    | pair {Δ Γ : Ctx} {A B : Ty} {a b : Term} :
        HasTy Δ Γ a A → HasTy Δ Γ b B → HasTy Δ Γ (.pair a b) (.prod A B)
    -- Left product elimination `×E₁`.
    | fst {Δ Γ : Ctx} {A B : Ty} {p : Term} :
        HasTy Δ Γ p (.prod A B) → HasTy Δ Γ (.fst p) A
    -- Right product elimination `×E₂`.
    | snd {Δ Γ : Ctx} {A B : Ty} {p : Term} :
        HasTy Δ Γ p (.prod A B) → HasTy Δ Γ (.snd p) B
    -- Left sum introduction `∨I₁`.
    | inl {Δ Γ : Ctx} {A B : Ty} {m : Term} :
        HasTy Δ Γ m A → HasTy Δ Γ (.inl B m) (.sum A B)
    -- Right sum introduction `∨I₂`.
    | inr {Δ Γ : Ctx} {A B : Ty} {m : Term} :
        HasTy Δ Γ m B → HasTy Δ Γ (.inr A m) (.sum A B)
    -- Sum elimination `∨E`.
    | case {Δ Γ : Ctx} {A B C : Ty} {s l r : Term} :
        HasTy Δ Γ s (.sum A B) →
        HasTy Δ (A :: Γ) l C →
        HasTy Δ (B :: Γ) r C →
        HasTy Δ Γ (.case s l r) C
    -- Falsity elimination `⊥E`.
    | abort {Δ Γ : Ctx} {C : Ty} {m : Term} :
        HasTy Δ Γ m .bot → HasTy Δ Γ (.abort C m) C
    -- Necessity introduction `□I`: clears the local truth context `Γ`.
    | box {Δ Γ : Ctx} {A : Ty} {m : Term} :
        HasTy Δ [] m A → HasTy Δ Γ (.box m) (.box A)
    -- Necessity elimination `□E`: binds a global validity hypothesis in `Δ`.
    | letbox {Δ Γ : Ctx} {A C : Ty} {s b : Term} :
        HasTy Δ Γ s (.box A) →
        HasTy (A :: Δ) Γ b C →
        HasTy Δ Γ (.letbox s b) C
    -- Possibility introduction `◇I`.
    | dia {Δ Γ : Ctx} {A : Ty} {e : PossTerm} :
        HasPoss Δ Γ e A → HasTy Δ Γ (.dia e) (.dia A)
    -- Lax introduction `◯I`.
    | val {Δ Γ : Ctx} {A : Ty} {l : LaxTerm} :
        HasLax Δ Γ l A → HasTy Δ Γ (.val l) (.lax A)

  /-- Dual-context possibility judgment `Δ ; Γ ⊢ E ÷ A` (Pfenning & Davies §4). -/
  inductive HasPoss : Ctx → Ctx → PossTerm → Ty → Prop where
    -- Coercion from truth to possibility.
    | poss {Δ Γ : Ctx} {A : Ty} {m : Term} :
        HasTy Δ Γ m A → HasPoss Δ Γ (.poss m) A
    -- Possibility elimination `◇E`: clears outer `Γ` to the singleton truth context `[A]`.
    | letdia {Δ Γ : Ctx} {A C : Ty} {s : Term} {e : PossTerm} :
        HasTy Δ Γ s (.dia A) →
        HasPoss Δ [A] e C →
        HasPoss Δ Γ (.letdia s e) C
    -- Necessity elimination inside the possibility judgment.
    | letboxP {Δ Γ : Ctx} {A C : Ty} {s : Term} {e : PossTerm} :
        HasTy Δ Γ s (.box A) →
        HasPoss (A :: Δ) Γ e C →
        HasPoss Δ Γ (.letboxP s e) C

  /-- Dual-context lax truth judgment `Δ ; Γ ⊢ L : A lax` (Pfenning & Davies §5). -/
  inductive HasLax : Ctx → Ctx → LaxTerm → Ty → Prop where
    -- Coercion from truth to lax truth.
    | ret {Δ Γ : Ctx} {A : Ty} {m : Term} :
        HasTy Δ Γ m A → HasLax Δ Γ (.ret m) A
    -- Lax elimination `◯E`: preserves outer `Γ`, extending it to `A :: Γ`.
    | letval {Δ Γ : Ctx} {A C : Ty} {s : Term} {l : LaxTerm} :
        HasTy Δ Γ s (.lax A) →
        HasLax Δ (A :: Γ) l C →
        HasLax Δ Γ (.letval s l) C
    -- Necessity elimination inside the lax truth judgment.
    | letboxL {Δ Γ : Ctx} {A C : Ty} {s : Term} {l : LaxTerm} :
        HasTy Δ Γ s (.box A) →
        HasLax (A :: Δ) Γ l C →
        HasLax Δ Γ (.letboxL s l) C
end

/-! ## 7. Well-Scopedness of Typed Terms -/

mutual
  /-- Every well-typed `Term` in `Δ ; Γ` is truth-well-scoped at depth `Γ.length`. -/
  theorem hasTy_wellScoped {Δ Γ : Ctx} {M : Term} {A : Ty} (h : HasTy Δ Γ M A) :
      WellScopedT Γ.length M := by
    cases h with
    | @tvar _ _ x _ hx =>
        dsimp only [WellScopedT]
        cases Nat.lt_or_ge x Γ.length with
        | inl hlt => exact hlt
        | inr hge =>
            rw [List.getElem?_eq_none hge] at hx
            cases hx
    | vvar _ => trivial
    | lam h => dsimp only [WellScopedT]; exact hasTy_wellScoped h
    | app hf ha => exact ⟨hasTy_wellScoped hf, hasTy_wellScoped ha⟩
    | pair ha hb => exact ⟨hasTy_wellScoped ha, hasTy_wellScoped hb⟩
    | fst hp => dsimp only [WellScopedT]; exact hasTy_wellScoped hp
    | snd hp => dsimp only [WellScopedT]; exact hasTy_wellScoped hp
    | inl hm => dsimp only [WellScopedT]; exact hasTy_wellScoped hm
    | inr hm => dsimp only [WellScopedT]; exact hasTy_wellScoped hm
    | case hs hl hr => exact ⟨hasTy_wellScoped hs, hasTy_wellScoped hl, hasTy_wellScoped hr⟩
    | abort hm => dsimp only [WellScopedT]; exact hasTy_wellScoped hm
    | box hm => dsimp only [WellScopedT]; exact hasTy_wellScoped hm
    | letbox hs hb => exact ⟨hasTy_wellScoped hs, hasTy_wellScoped hb⟩
    | dia he => dsimp only [WellScopedT]; exact hasPoss_wellScoped he
    | val hl => dsimp only [WellScopedT]; exact hasLax_wellScoped hl

  /-- Every well-typed `PossTerm` in `Δ ; Γ` is truth-well-scoped at depth `Γ.length`. -/
  theorem hasPoss_wellScoped {Δ Γ : Ctx} {E : PossTerm} {A : Ty} (h : HasPoss Δ Γ E A) :
      WellScopedP Γ.length E := by
    cases h with
    | poss hm => dsimp only [WellScopedP]; exact hasTy_wellScoped hm
    | letdia hs he => exact ⟨hasTy_wellScoped hs, hasPoss_wellScoped he⟩
    | letboxP hs he => exact ⟨hasTy_wellScoped hs, hasPoss_wellScoped he⟩

  /-- Every well-typed `LaxTerm` in `Δ ; Γ` is truth-well-scoped at depth `Γ.length`. -/
  theorem hasLax_wellScoped {Δ Γ : Ctx} {L : LaxTerm} {A : Ty} (h : HasLax Δ Γ L A) :
      WellScopedL Γ.length L := by
    cases h with
    | ret hm => dsimp only [WellScopedL]; exact hasTy_wellScoped hm
    | letval hs hl => exact ⟨hasTy_wellScoped hs, hasLax_wellScoped hl⟩
    | letboxL hs hl => exact ⟨hasTy_wellScoped hs, hasLax_wellScoped hl⟩
end

/-! ## 8. Structural Renaming & Weakening -/

/-- A variable renaming `ρ` is well-typed from context `Γ` to `Γ'` when every binding in `Γ`
maps to an identical type in `Γ'`. -/
def RenTyped (ρ : Nat → Nat) (Γ Γ' : Ctx) : Prop :=
  ∀ x A, Γ[x]? = some A → Γ'[ρ x]? = some A

/-- The identity renaming is well-typed on any context. -/
theorem renTyped_id (Γ : Ctx) : RenTyped id Γ Γ :=
  fun _ _ h => h

/-- Lifting a well-typed renaming preserves well-typedness under an extended context `A :: Γ`. -/
theorem renTyped_lift {ρ : Nat → Nat} {Γ Γ' : Ctx} (hρ : RenTyped ρ Γ Γ') (A : Ty) :
    RenTyped (liftRen ρ) (A :: Γ) (A :: Γ') := by
  intro x B hx
  cases x with
  | zero => exact hx
  | succ x => exact hρ x B hx

/-- The shift renaming `(· + 1)` weakens a context `Γ` to `A :: Γ`. -/
theorem renTyped_shift (A : Ty) (Γ : Ctx) : RenTyped (· + 1) Γ (A :: Γ) :=
  fun _ _ h => h

/-- Any renaming maps the empty context `[]` into an arbitrary context `Γ'`. -/
theorem renTyped_nil (ρ : Nat → Nat) (Γ' : Ctx) : RenTyped ρ [] Γ' := by
  intro x _ hx; simp at hx

mutual
  /-- **Simultaneous Renaming / Weakening Principle (Truth):** well-typed validity and truth
  renamings preserve `HasTy`. -/
  theorem hasTy_ren {Δ Δ' Γ Γ' : Ctx} {ρv ρt : Nat → Nat} {M : Term} {A : Ty}
      (h : HasTy Δ Γ M A) (hρv : RenTyped ρv Δ Δ') (hρt : RenTyped ρt Γ Γ') :
      HasTy Δ' Γ' (renT ρv ρt M) A := by
    cases h with
    | tvar hx => exact .tvar (hρt _ _ hx)
    | vvar hu => exact .vvar (hρv _ _ hu)
    | lam h => exact .lam (hasTy_ren h hρv (renTyped_lift hρt _))
    | app hf ha => exact .app (hasTy_ren hf hρv hρt) (hasTy_ren ha hρv hρt)
    | pair ha hb => exact .pair (hasTy_ren ha hρv hρt) (hasTy_ren hb hρv hρt)
    | fst hp => exact .fst (hasTy_ren hp hρv hρt)
    | snd hp => exact .snd (hasTy_ren hp hρv hρt)
    | inl hm => exact .inl (hasTy_ren hm hρv hρt)
    | inr hm => exact .inr (hasTy_ren hm hρv hρt)
    | case hs hl hr =>
        exact .case (hasTy_ren hs hρv hρt)
          (hasTy_ren hl hρv (renTyped_lift hρt _))
          (hasTy_ren hr hρv (renTyped_lift hρt _))
    | abort hm => exact .abort (hasTy_ren hm hρv hρt)
    | box hm => exact .box (hasTy_ren hm hρv (renTyped_id []))
    | letbox hs hb =>
        exact .letbox (hasTy_ren hs hρv hρt) (hasTy_ren hb (renTyped_lift hρv _) hρt)
    | dia he => exact .dia (hasPoss_ren he hρv hρt)
    | val hl => exact .val (hasLax_ren hl hρv hρt)

  /-- **Simultaneous Renaming / Weakening Principle (Possibility).** -/
  theorem hasPoss_ren {Δ Δ' Γ Γ' : Ctx} {ρv ρt : Nat → Nat} {E : PossTerm} {A : Ty}
      (h : HasPoss Δ Γ E A) (hρv : RenTyped ρv Δ Δ') (hρt : RenTyped ρt Γ Γ') :
      HasPoss Δ' Γ' (renP ρv ρt E) A := by
    cases h with
    | poss hm => exact .poss (hasTy_ren hm hρv hρt)
    | letdia hs he =>
        exact .letdia (hasTy_ren hs hρv hρt) (hasPoss_ren he hρv (renTyped_id _))
    | letboxP hs he =>
        exact .letboxP (hasTy_ren hs hρv hρt) (hasPoss_ren he (renTyped_lift hρv _) hρt)

  /-- **Simultaneous Renaming / Weakening Principle (Lax Truth).** -/
  theorem hasLax_ren {Δ Δ' Γ Γ' : Ctx} {ρv ρt : Nat → Nat} {L : LaxTerm} {A : Ty}
      (h : HasLax Δ Γ L A) (hρv : RenTyped ρv Δ Δ') (hρt : RenTyped ρt Γ Γ') :
      HasLax Δ' Γ' (renL ρv ρt L) A := by
    cases h with
    | ret hm => exact .ret (hasTy_ren hm hρv hρt)
    | letval hs hl =>
        exact .letval (hasTy_ren hs hρv hρt) (hasLax_ren hl hρv (renTyped_lift hρt _))
    | letboxL hs hl =>
        exact .letboxL (hasTy_ren hs hρv hρt) (hasLax_ren hl (renTyped_lift hρv _) hρt)
end

/-- Validity weakening: prepend a validity hypothesis `B` to `Δ`. -/
theorem hasTy_weakenV {Δ Γ : Ctx} {M : Term} {A : Ty} (B : Ty) (h : HasTy Δ Γ M A) :
    HasTy (B :: Δ) Γ (shiftVT M) A :=
  hasTy_ren h (renTyped_shift B Δ) (renTyped_id Γ)

/-- Truth weakening: prepend a truth hypothesis `B` to `Γ`. -/
theorem hasTy_weakenT {Δ Γ : Ctx} {M : Term} {A : Ty} (B : Ty) (h : HasTy Δ Γ M A) :
    HasTy Δ (B :: Γ) (shiftTT M) A :=
  hasTy_ren h (renTyped_id Δ) (renTyped_shift B Γ)

/-- Any term typed under empty truth context `Δ ; · ⊢ M : A` is unchanged under arbitrary truth
context weakening `Δ ; Γ ⊢ M : A`. -/
theorem hasTy_weakenT_nil {Δ : Ctx} (Γ : Ctx) {M : Term} {A : Ty} (h : HasTy Δ [] M A) :
    HasTy Δ Γ M A := by
  have h' := hasTy_ren h (renTyped_id Δ) (renTyped_nil id Γ)
  simpa [renT_id] using h'

/-- Validity weakening for possibility expressions. -/
theorem hasPoss_weakenV {Δ Γ : Ctx} {E : PossTerm} {A : Ty} (B : Ty) (h : HasPoss Δ Γ E A) :
    HasPoss (B :: Δ) Γ (shiftVP E) A :=
  hasPoss_ren h (renTyped_shift B Δ) (renTyped_id Γ)

/-- Validity weakening for lax expressions. -/
theorem hasLax_weakenV {Δ Γ : Ctx} {L : LaxTerm} {A : Ty} (B : Ty) (h : HasLax Δ Γ L A) :
    HasLax (B :: Δ) Γ (shiftVL L) A :=
  hasLax_ren h (renTyped_shift B Δ) (renTyped_id Γ)

/-! ## 9. Simultaneous, Truth, and Validity Substitution Principles -/

/-- A validity substitution `σv` is well-typed from `Δ` to `Δ'` when every `u : A ∈ Δ` maps to a
term typed under the empty truth context `Δ' ; · ⊢ σv u : A`. -/
def VSubTyped (σv : Nat → Term) (Δ Δ' : Ctx) : Prop :=
  ∀ u A, Δ[u]? = some A → HasTy Δ' [] (σv u) A

/-- A truth substitution `σt` is well-typed from `Γ` to `(Δ', Γ')` when every `x : A ∈ Γ` maps to
a term typed in `Δ' ; Γ' ⊢ σt x : A`. -/
def TSubTyped (σt : Nat → Term) (Δ' Γ Γ' : Ctx) : Prop :=
  ∀ x A, Γ[x]? = some A → HasTy Δ' Γ' (σt x) A

/-- The identity validity substitution `.vvar` is well-typed. -/
theorem vSubTyped_id (Δ : Ctx) : VSubTyped Term.vvar Δ Δ :=
  fun _ _ hu => .vvar hu

/-- The identity truth substitution `.tvar` is well-typed. -/
theorem tSubTyped_id (Δ Γ : Ctx) : TSubTyped Term.tvar Δ Γ Γ :=
  fun _ _ hx => .tvar hx

/-- Lifting a well-typed validity substitution under a new validity hypothesis `A`. -/
theorem vSubTyped_lift {σv : Nat → Term} {Δ Δ' : Ctx} (hσ : VSubTyped σv Δ Δ') (A : Ty) :
    VSubTyped (liftSubVV σv) (A :: Δ) (A :: Δ') := by
  intro u B hu
  cases u with
  | zero => exact .vvar hu
  | succ u => exact hasTy_weakenV A (hσ u B hu)

/-- Lifting a well-typed truth substitution under a new validity hypothesis `A`. -/
theorem tSubTyped_liftV {σt : Nat → Term} {Δ' Γ Γ' : Ctx} (hσ : TSubTyped σt Δ' Γ Γ') (A : Ty) :
    TSubTyped (liftSubVT σt) (A :: Δ') Γ Γ' :=
  fun x B hx => hasTy_weakenV A (hσ x B hx)

/-- Lifting a well-typed truth substitution under a new truth hypothesis `A`. -/
theorem tSubTyped_liftT {σt : Nat → Term} {Δ' Γ Γ' : Ctx} (hσ : TSubTyped σt Δ' Γ Γ') (A : Ty) :
    TSubTyped (liftSubTT σt) Δ' (A :: Γ) (A :: Γ') := by
  intro x B hx
  cases x with
  | zero => exact .tvar hx
  | succ x => exact hasTy_weakenT A (hσ x B hx)

mutual
  /-- **Simultaneous Substitution Theorem (Truth):** simultaneous validity and truth substitutions
  preserve `HasTy`. -/
  theorem hasTy_sub {Δ Δ' Γ Γ' : Ctx} {σv σt : Nat → Term} {M : Term} {A : Ty}
      (h : HasTy Δ Γ M A) (hσv : VSubTyped σv Δ Δ') (hσt : TSubTyped σt Δ' Γ Γ') :
      HasTy Δ' Γ' (subT σv σt M) A := by
    cases h with
    | tvar hx => exact hσt _ _ hx
    | vvar hu => exact hasTy_weakenT_nil Γ' (hσv _ _ hu)
    | lam h => exact .lam (hasTy_sub h hσv (tSubTyped_liftT hσt _))
    | app hf ha => exact .app (hasTy_sub hf hσv hσt) (hasTy_sub ha hσv hσt)
    | pair ha hb => exact .pair (hasTy_sub ha hσv hσt) (hasTy_sub hb hσv hσt)
    | fst hp => exact .fst (hasTy_sub hp hσv hσt)
    | snd hp => exact .snd (hasTy_sub hp hσv hσt)
    | inl hm => exact .inl (hasTy_sub hm hσv hσt)
    | inr hm => exact .inr (hasTy_sub hm hσv hσt)
    | case hs hl hr =>
        exact .case (hasTy_sub hs hσv hσt)
          (hasTy_sub hl hσv (tSubTyped_liftT hσt _))
          (hasTy_sub hr hσv (tSubTyped_liftT hσt _))
    | abort hm => exact .abort (hasTy_sub hm hσv hσt)
    | box hm => exact .box (hasTy_sub hm hσv (tSubTyped_id Δ' []))
    | letbox hs hb =>
        exact .letbox (hasTy_sub hs hσv hσt)
          (hasTy_sub hb (vSubTyped_lift hσv _) (tSubTyped_liftV hσt _))
    | dia he => exact .dia (hasPoss_sub he hσv hσt)
    | val hl => exact .val (hasLax_sub hl hσv hσt)

  /-- **Simultaneous Substitution Theorem (Possibility).** -/
  theorem hasPoss_sub {Δ Δ' Γ Γ' : Ctx} {σv σt : Nat → Term} {E : PossTerm} {A : Ty}
      (h : HasPoss Δ Γ E A) (hσv : VSubTyped σv Δ Δ') (hσt : TSubTyped σt Δ' Γ Γ') :
      HasPoss Δ' Γ' (subP σv σt E) A := by
    cases h with
    | poss hm => exact .poss (hasTy_sub hm hσv hσt)
    | letdia hs he =>
        exact .letdia (hasTy_sub hs hσv hσt) (hasPoss_sub he hσv (tSubTyped_id Δ' _))
    | letboxP hs he =>
        exact .letboxP (hasTy_sub hs hσv hσt)
          (hasPoss_sub he (vSubTyped_lift hσv _) (tSubTyped_liftV hσt _))

  /-- **Simultaneous Substitution Theorem (Lax Truth).** -/
  theorem hasLax_sub {Δ Δ' Γ Γ' : Ctx} {σv σt : Nat → Term} {L : LaxTerm} {A : Ty}
      (h : HasLax Δ Γ L A) (hσv : VSubTyped σv Δ Δ') (hσt : TSubTyped σt Δ' Γ Γ') :
      HasLax Δ' Γ' (subL σv σt L) A := by
    cases h with
    | ret hm => exact .ret (hasTy_sub hm hσv hσt)
    | letval hs hl =>
        exact .letval (hasTy_sub hs hσv hσt) (hasLax_sub hl hσv (tSubTyped_liftT hσt _))
    | letboxL hs hl =>
        exact .letboxL (hasTy_sub hs hσv hσt)
          (hasLax_sub hl (vSubTyped_lift hσv _) (tSubTyped_liftV hσt _))
end

/-- **Truth Substitution Principle (Pfenning & Davies §2):**
if `Δ ; Γ ⊢ M : A` and `Δ ; A :: Γ ⊢ N : C`, then `Δ ; Γ ⊢ [M/x]N : C`. -/
theorem truth_subst {Δ Γ : Ctx} {M N : Term} {A C : Ty}
    (hM : HasTy Δ Γ M A) (hN : HasTy Δ (A :: Γ) N C) :
    HasTy Δ Γ (substTT M N) C := by
  refine hasTy_sub hN (vSubTyped_id Δ) ?_
  intro x B hx
  cases x with
  | zero => cases hx; exact hM
  | succ x => exact .tvar hx

/-- **Validity Substitution Principle (Pfenning & Davies §3):**
if `Δ ; · ⊢ M : A` and `A :: Δ ; Γ ⊢ N : C`, then `Δ ; Γ ⊢ ⟦M/u⟧N : C`. -/
theorem validity_subst {Δ Γ : Ctx} {M N : Term} {A C : Ty}
    (hM : HasTy Δ [] M A) (hN : HasTy (A :: Δ) Γ N C) :
    HasTy Δ Γ (substVT M N) C := by
  refine hasTy_sub hN ?_ (tSubTyped_id Δ Γ)
  intro u B hu
  cases u with
  | zero => cases hu; exact hM
  | succ u => exact .vvar hu

/-- **Truth Substitution into Possibility (`Δ ; [A] ⊢ E ÷ C`):**
if `Δ ; Γ ⊢ M : A` and `Δ ; [A] ⊢ E ÷ C`, then `Δ ; Γ ⊢ [M/x]E ÷ C`. -/
theorem truth_subst_poss {Δ Γ : Ctx} {M : Term} {E : PossTerm} {A C : Ty}
    (hM : HasTy Δ Γ M A) (hE : HasPoss Δ [A] E C) :
    HasPoss Δ Γ (substTP M E) C := by
  refine hasPoss_sub hE (vSubTyped_id Δ) ?_
  intro x B hx
  cases x with
  | zero => cases hx; exact hM
  | succ x => simp at hx

/-- **Validity Substitution into Possibility:**
if `Δ ; · ⊢ M : A` and `A :: Δ ; Γ ⊢ E ÷ C`, then `Δ ; Γ ⊢ ⟦M/u⟧E ÷ C`. -/
theorem validity_subst_poss {Δ Γ : Ctx} {M : Term} {E : PossTerm} {A C : Ty}
    (hM : HasTy Δ [] M A) (hE : HasPoss (A :: Δ) Γ E C) :
    HasPoss Δ Γ (substVP M E) C := by
  refine hasPoss_sub hE ?_ (tSubTyped_id Δ Γ)
  intro u B hu
  cases u with
  | zero => cases hu; exact hM
  | succ u => exact .vvar hu

/-- **Truth Substitution into Lax Truth:**
if `Δ ; Γ ⊢ M : A` and `Δ ; A :: Γ ⊢ L : C lax`, then `Δ ; Γ ⊢ [M/x]L : C lax`. -/
theorem truth_subst_lax {Δ Γ : Ctx} {M : Term} {L : LaxTerm} {A C : Ty}
    (hM : HasTy Δ Γ M A) (hL : HasLax Δ (A :: Γ) L C) :
    HasLax Δ Γ (substTL M L) C := by
  refine hasLax_sub hL (vSubTyped_id Δ) ?_
  intro x B hx
  cases x with
  | zero => cases hx; exact hM
  | succ x => exact .tvar hx

/-- **Validity Substitution into Lax Truth:**
if `Δ ; · ⊢ M : A` and `A :: Δ ; Γ ⊢ L : C lax`, then `Δ ; Γ ⊢ ⟦M/u⟧L : C lax`. -/
theorem validity_subst_lax {Δ Γ : Ctx} {M : Term} {L : LaxTerm} {A C : Ty}
    (hM : HasTy Δ [] M A) (hL : HasLax (A :: Δ) Γ L C) :
    HasLax Δ Γ (substVL M L) C := by
  refine hasLax_sub hL ?_ (tSubTyped_id Δ Γ)
  intro u B hu
  cases u with
  | zero => cases hu; exact hM
  | succ u => exact .vvar hu

/-! ## 10. Characteristic `S4` Axioms and Derived Rules as Proof Terms -/

/-- Proof term witnessing Axiom `K`: `□(A → B) → □A → □B`. -/
def axiomKTerm (A B : Ty) : Term :=
  .lam (.box (.arr A B))
    (.lam (.box A)
      (.letbox (.tvar 1)
        (.letbox (.tvar 0)
          (.box (.app (.vvar 1) (.vvar 0))))))

/-- **Axiom `K` (`□(A → B) → □A → □B`):** well-typed in every dual context `Δ ; Γ`. -/
theorem axiomK_ty (Δ Γ : Ctx) (A B : Ty) :
    HasTy Δ Γ (axiomKTerm A B) (.arr (.box (.arr A B)) (.arr (.box A) (.box B))) := by
  refine .lam (.lam ?_)
  refine .letbox (.tvar rfl) ?_
  refine .letbox (.tvar rfl) ?_
  exact .box (.app (.vvar rfl) (.vvar rfl))

/-- Proof term witnessing Axiom `T` (reflexivity / counit): `□A → A`. -/
def axiomTTerm (A : Ty) : Term :=
  .lam (.box A) (.letbox (.tvar 0) (.vvar 0))

/-- **Axiom `T` (`□A → A`):** well-typed in every dual context `Δ ; Γ`. -/
theorem axiomT_ty (Δ Γ : Ctx) (A : Ty) :
    HasTy Δ Γ (axiomTTerm A) (.arr (.box A) A) :=
  .lam (.letbox (.tvar rfl) (.vvar rfl))

/-- Proof term witnessing Axiom `4` (transitivity / comultiplication): `□A → □□A`. -/
def axiom4Term (A : Ty) : Term :=
  .lam (.box A) (.letbox (.tvar 0) (.box (.box (.vvar 0))))

/-- **Axiom `4` (`□A → □□A`):** well-typed in every dual context `Δ ; Γ`. -/
theorem axiom4_ty (Δ Γ : Ctx) (A : Ty) :
    HasTy Δ Γ (axiom4Term A) (.arr (.box A) (.box (.box A))) :=
  .lam (.letbox (.tvar rfl) (.box (.box (.vvar rfl))))

/-- **Rule of Necessitation:** every closed proof `· ; · ⊢ M : A` lifts to `Δ ; Γ ⊢ box M : □A`
in any dual context `Δ ; Γ`. -/
theorem necessitation_ty (Δ Γ : Ctx) {M : Term} {A : Ty} (h : HasTy [] [] M A) :
    HasTy Δ Γ (.box M) (.box A) := by
  have h' := hasTy_ren h (renTyped_nil id Δ) (renTyped_id [])
  rw [renT_id] at h'
  exact .box h'

/-- Proof term witnessing `□A → ◇A` (necessity implies possibility). -/
def boxToDiaTerm (A : Ty) : Term :=
  .lam (.box A) (.dia (.letboxP (.tvar 0) (.poss (.vvar 0))))

/-- **Necessity implies Possibility (`□A → ◇A`):** well-typed in every dual context `Δ ; Γ`. -/
theorem boxToDia_ty (Δ Γ : Ctx) (A : Ty) :
    HasTy Δ Γ (boxToDiaTerm A) (.arr (.box A) (.dia A)) :=
  .lam (.dia (.letboxP (.tvar rfl) (.poss (.vvar rfl))))

/-- Proof term witnessing valid strength for possibility: `□A × ◇B → ◇(A × B)`. -/
def boxStrengthDiaTerm (A B : Ty) : Term :=
  .lam (.prod (.box A) (.dia B))
    (.dia (.letboxP (.fst (.tvar 0))
      (.letdia (.snd (.tvar 0))
        (.poss (.pair (.vvar 0) (.tvar 0))))))

/-- **Valid Strength for Possibility (`□A × ◇B → ◇(A × B)`):** unlike local truth `A`, a valid
hypothesis `□A` survives `◇E`'s context clearing, making `□A × ◇B → ◇(A × B)` provable. -/
theorem boxStrengthDia_ty (Δ Γ : Ctx) (A B : Ty) :
    HasTy Δ Γ (boxStrengthDiaTerm A B) (.arr (.prod (.box A) (.dia B)) (.dia (.prod A B))) :=
  .lam (.dia (.letboxP (.fst (.tvar rfl))
    (.letdia (.snd (.tvar rfl))
      (.poss (.pair (.vvar rfl) (.tvar rfl))))))

/-- Proof term witnessing possibility monad return (`A → ◇A`). -/
def diaReturnTerm (A : Ty) : Term :=
  .lam A (.dia (.poss (.tvar 0)))

/-- **Possibility Return (`A → ◇A`):** truth implies possibility. -/
theorem diaReturn_ty (Δ Γ : Ctx) (A : Ty) :
    HasTy Δ Γ (diaReturnTerm A) (.arr A (.dia A)) :=
  .lam (.dia (.poss (.tvar rfl)))

/-- Proof term witnessing possibility `4`-law / join (`◇◇A → ◇A`). -/
def diaJoinTerm (A : Ty) : Term :=
  .lam (.dia (.dia A))
    (.dia (.letdia (.tvar 0) (.letdia (.tvar 0) (.poss (.tvar 0)))))

/-- **Possibility Join (`◇◇A → ◇A`):** well-typed in every dual context `Δ ; Γ`. -/
theorem diaJoin_ty (Δ Γ : Ctx) (A : Ty) :
    HasTy Δ Γ (diaJoinTerm A) (.arr (.dia (.dia A)) (.dia A)) :=
  .lam (.dia (.letdia (.tvar rfl) (.letdia (.tvar rfl) (.poss (.tvar rfl)))))

/-- Proof term witnessing the characteristic `IS4` distribution `□(A → B) → ◇A → ◇B`. -/
def diaKTerm (A B : Ty) : Term :=
  .lam (.box (.arr A B))
    (.lam (.dia A)
      (.dia (.letboxP (.tvar 1)
        (.letdia (.tvar 0)
          (.poss (.app (.vvar 0) (.tvar 0)))))))

/-- **Possibility `K`-distribution (`□(A → B) → ◇A → ◇B`):** well-typed in every dual context. -/
theorem diaK_ty (Δ Γ : Ctx) (A B : Ty) :
    HasTy Δ Γ (diaKTerm A B) (.arr (.box (.arr A B)) (.arr (.dia A) (.dia B))) :=
  .lam (.lam (.dia (.letboxP (.tvar rfl) (.letdia (.tvar rfl) (.poss (.app (.vvar rfl) (.tvar rfl)))))))

/-- **Summary Theorem (`pd01_s4_core_summary`):** packages the dual-context structural principles
(Truth Substitution, Validity Substitution, Necessitation) and the three characteristic `S4`
axioms (`K`, `T`, `4`) into a single theorem. -/
theorem pd01_s4_core_summary :
    (∀ {Δ Γ : Ctx} {M N : Term} {A C : Ty},
      HasTy Δ Γ M A → HasTy Δ (A :: Γ) N C → HasTy Δ Γ (substTT M N) C) ∧
    (∀ {Δ Γ : Ctx} {M N : Term} {A C : Ty},
      HasTy Δ [] M A → HasTy (A :: Δ) Γ N C → HasTy Δ Γ (substVT M N) C) ∧
    (∀ (Δ Γ : Ctx) {M : Term} {A : Ty},
      HasTy [] [] M A → HasTy Δ Γ (.box M) (.box A)) ∧
    (∀ (Δ Γ : Ctx) (A B : Ty),
      HasTy Δ Γ (axiomKTerm A B) (.arr (.box (.arr A B)) (.arr (.box A) (.box B))) ∧
      HasTy Δ Γ (axiomTTerm A) (.arr (.box A) A) ∧
      HasTy Δ Γ (axiom4Term A) (.arr (.box A) (.box (.box A)))) :=
  ⟨fun hM hN => truth_subst hM hN,
   fun hM hN => validity_subst hM hN,
   fun Δ Γ {_ _} h => necessitation_ty Δ Γ h,
   fun Δ Γ A B => ⟨axiomK_ty Δ Γ A B, axiomT_ty Δ Γ A, axiom4_ty Δ Γ A⟩⟩

end PNP.PD01DualContextModalCore
