/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ExtendedAndSubstitutionFregeCore

/-!
# Intuitionistic Implicational Natural Deduction (`NM_→`), Kripke Semantics, & `IPC` Frege Systems

This module builds the constructive (`[propext, Quot.sound]`, `Classical.choice`-free)
syntax, Kripke semantics, proof systems, and polynomial `p`-simulations underlying
the intuitionistic and implicational Frege lower bounds of Hrubeš (*Ann. Pure Appl.
Logic* 146(1):72–90, 2007; *Inf. Process. Lett.* 103(3):83–87, 2007) and Jeřábek
(*Ann. Pure Appl. Logic* 160(1):1–19, 2009; *Bull. Symb. Log.* 31(1), 2025,
`arXiv:2303.15090`).

## Prior-Art Attribution & Disjoint Scope

- `FormalizedFormalLogic/Foundation` formalizes intuitionistic and minimal Hilbert
  entailment (`Foundation/Propositional/Entailment/{Int,Minimal}.lean`), generic
  Hilbert calculi (`Hilbert/Basic.lean`), and Heyting algebraic semantics
  (`Heyting/Semantics.lean`), without proof-line or symbol-size complexity bounds.
- `cslib-frontier` formalizes classical propositional Frege (`Logics/Propositional/Frege.lean`)
  and monotone clique circuit bounds (`Circuit/Monotone/Clique/*`).
- Our scope is orthogonal and quantitative: proof-line and symbol-size complexity of
  DAG-like and tree-like implicational natural deduction (`NM_→`, `NM_→*`),
  full intuitionistic DAG natural deduction (`NM_IPC`), implicational intuitionistic
  Frege (`IPC_→`), and full intuitionistic Frege / Extended Frege (`IPC-Frege`, `IPC-EF`).

## Main Components

1. **Formulas & Finite Kripke Semantics (`ImpForm`, `IPCForm`, `KripkeModel`, `FinKripkeModel`):**
   Pure implicational formulas `{var, →}` and full intuitionistic formulas
   `{var, ⊥, →, ∧, ∨}` with upward-persistent Kripke forcing (`forces_mono`,
   `forcesImp_mono`), classical single-world specialization (`KripkeModel.singleton`),
   and constructive maximal-counterworld extraction (`finKripke_exists_max_not_forces`).
2. **DAG & Tree Natural Deduction (`NMImpDAG`, `NMImpTree`, `NMIPCDAG`):**
   Jeřábek's DAG-like implicational natural deduction (`NM_→`) with polynomial-time
   undischarged assumption tracking `A_v`, tree-like natural deduction (`NM_→*`), and
   full intuitionistic DAG natural deduction (`NM_IPC`), all proved Kripke-sound and
   classically sound.
3. **Intuitionistic Frege & Extended Frege (`IPCImpFrege`, `IPCFrege`, `IPCEF`):**
   Hilbert/Frege systems over `{→}` (`K`, `S`, `MP`) and `{⊥, →, ∧, ∨}` (with
   ex-falso quodlibet and conjunction/disjunction axioms, without excluded middle),
   acyclic extension definitions (`IPCEF`), Kripke soundness (`ipcEF_sound`), and
   polynomial simulations:
   - `IPCImpFrege ≤_p NMImpDAG` (`ipcImpFrege_to_nmImpDAG`, linear lines and size);
   - `NMImpDAG ≤_p IPCImpFrege` (`nmImpDAG_to_ipcImpFrege`, polynomial lines and size);
   - `IPCImpFrege ≤_p NMImpTree` (`ipcImpFrege_to_nmImpTree`, linear lines, quadratic size);
   - `IPCFrege ≤_p NMIPCDAG` (`ipcFrege_to_nmIPCDAG`, `≤ 15 * lines`);
   - `IPCEF` line-count equivalence with `IPCFrege` (`ipcEF_to_ipcFrege_lines`,
     `≤ 6 * totalLines`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.IntuitionisticFrege

open PNP.ExtendedAndSubstitutionFrege

/-! ## Section 1: Pure Implicational (`ImpForm`) and Full Intuitionistic (`IPCForm`) Formulas -/

/-- Pure implicational propositional formulas over `{var, →}` indexed by `Nat`. -/
inductive ImpForm where
  | var (v : Nat)
  | imp (α β : ImpForm)
  deriving DecidableEq, Repr, Inhabited

namespace ImpForm

/-- Syntactic symbol size of an `ImpForm` (`var` has size `1`, `imp` adds `1`). -/
def size : ImpForm → Nat
  | .var _ => 1
  | .imp α β => 1 + α.size + β.size

/-- Every `ImpForm` has positive syntactic size (`1 ≤ φ.size`). -/
theorem size_pos (φ : ImpForm) : 1 ≤ φ.size := by
  cases φ with
  | var _ => exact Nat.le_refl 1
  | imp α β => simp only [size]; omega

/-- Decidable check for whether variable `v` occurs in `φ`. -/
def occursIn (v : Nat) : ImpForm → Bool
  | .var w => decide (v = w)
  | .imp α β => α.occursIn v || β.occursIn v

/-- Strict upper bound on all variable indices occurring in `φ`. -/
def maxVarSucc : ImpForm → Nat
  | .var v => v + 1
  | .imp α β => max α.maxVarSucc β.maxVarSucc

/-- If `v` occurs in `φ`, then `v < φ.maxVarSucc`. -/
theorem lt_maxVarSucc_of_occursIn {φ : ImpForm} {v : Nat} (h : φ.occursIn v = true) :
    v < φ.maxVarSucc := by
  induction φ with
  | var w =>
      have heq : v = w := of_decide_eq_true h
      subst heq
      exact Nat.lt_succ_self v
  | imp α β ih₁ ih₂ =>
      simp only [occursIn, Bool.or_eq_true] at h
      simp only [maxVarSucc]
      rcases h with h₁ | h₂
      · exact Nat.lt_of_lt_of_le (ih₁ h₁) (Nat.le_max_left _ _)
      · exact Nat.lt_of_lt_of_le (ih₂ h₂) (Nat.le_max_right _ _)

/-- Simultaneous propositional substitution `σ : Nat → ImpForm`. -/
def subst (σ : Nat → ImpForm) : ImpForm → ImpForm
  | .var v => σ v
  | .imp α β => .imp (α.subst σ) (β.subst σ)

/-- Substituting `.var` is the identity on `ImpForm`. -/
@[simp] theorem subst_var (φ : ImpForm) : φ.subst .var = φ := by
  induction φ with
  | var _ => rfl
  | imp α β ih₁ ih₂ => simp [subst, ih₁, ih₂]

/-- Substitution depends only on variables occurring in `φ`. -/
theorem subst_congr_occurs {σ₁ σ₂ : Nat → ImpForm} (φ : ImpForm)
    (h : ∀ v, φ.occursIn v = true → σ₁ v = σ₂ v) :
    φ.subst σ₁ = φ.subst σ₂ := by
  induction φ with
  | var w => exact h w (decide_eq_true rfl)
  | imp α β ih₁ ih₂ =>
      simp only [subst]
      congr 1
      · exact ih₁ (fun v hv => h v (by simp [occursIn, hv]))
      · exact ih₂ (fun v hv => h v (by simp [occursIn, hv]))

/-- Substituting for an unused variable `v` leaves `φ` unchanged. -/
theorem subst_single_unused {v : Nat} (ψ : ImpForm) {φ : ImpForm} (h : φ.occursIn v = false) :
    φ.subst (fun w => if w = v then ψ else .var w) = φ := by
  calc
    φ.subst (fun w => if w = v then ψ else .var w) = φ.subst .var :=
      subst_congr_occurs φ (fun w hw => by
        have hne : w ≠ v := fun heq => by subst heq; simp [hw] at h
        simp [hne])
    _ = φ := subst_var φ

/-- Composition of substitutions on `ImpForm`. -/
theorem subst_comp (σ τ : Nat → ImpForm) (φ : ImpForm) :
    (φ.subst σ).subst τ = φ.subst (fun v => (σ v).subst τ) := by
  induction φ with
  | var _ => rfl
  | imp α β ih₁ ih₂ => simp [subst, ih₁, ih₂]

/-- Upper bound on `(φ.subst σ).size` in terms of `φ.size` and max substituted size. -/
theorem size_subst_le (σ : Nat → ImpForm) (φ : ImpForm) (M : Nat) (hM : 1 ≤ M)
    (hbound : ∀ v, φ.occursIn v = true → (σ v).size ≤ M) :
    (φ.subst σ).size ≤ φ.size * M := by
  induction φ with
  | var w => simpa [subst, size] using hbound w (decide_eq_true rfl)
  | imp α β ih₁ ih₂ =>
      have ha := ih₁ (fun v hv => hbound v (by simp [occursIn, hv]))
      have hb := ih₂ (fun v hv => hbound v (by simp [occursIn, hv]))
      simp only [subst, size] at ha hb ⊢
      calc
        1 + (α.subst σ).size + (β.subst σ).size
            ≤ 1 + α.size * M + β.size * M := by omega
        _ ≤ M + α.size * M + β.size * M := by omega
        _ = (1 + α.size + β.size) * M := by
            rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]

/-- Classical Boolean evaluation of an `ImpForm` under valuation `ρ : Nat → Bool`. -/
def eval (ρ : Nat → Bool) : ImpForm → Bool
  | .var v => ρ v
  | .imp α β => (!α.eval ρ) || β.eval ρ

/-- Classical semantic substitution lemma for `ImpForm`. -/
theorem eval_subst (σ : Nat → ImpForm) (φ : ImpForm) (ρ : Nat → Bool) :
    (φ.subst σ).eval ρ = φ.eval (fun v => (σ v).eval ρ) := by
  induction φ with
  | var _ => rfl
  | imp α β ih₁ ih₂ => simp [subst, eval, ih₁, ih₂]

/-- Evaluations agreeing on all variables occurring in `φ` produce identical Boolean values. -/
theorem eval_congr_occurs {ρ₁ ρ₂ : Nat → Bool} (φ : ImpForm)
    (h : ∀ v, φ.occursIn v = true → ρ₁ v = ρ₂ v) :
    φ.eval ρ₁ = φ.eval ρ₂ := by
  induction φ with
  | var w => exact h w (decide_eq_true rfl)
  | imp α β ih₁ ih₂ =>
      simp only [eval, ih₁ (fun v hv => h v (by simp [occursIn, hv])),
        ih₂ (fun v hv => h v (by simp [occursIn, hv]))]

/-- Multi-implication wrapper `Γ.foldr ImpForm.imp goal`. -/
def wrapImp (Γ : List ImpForm) (goal : ImpForm) : ImpForm :=
  Γ.foldr ImpForm.imp goal

/-- Unfolding `wrapImp` on `[]`. -/
@[simp] theorem wrapImp_nil (goal : ImpForm) : wrapImp [] goal = goal := rfl

/-- Unfolding `wrapImp` on `A :: Γ`. -/
@[simp] theorem wrapImp_cons (A : ImpForm) (Γ : List ImpForm) (goal : ImpForm) :
    wrapImp (A :: Γ) goal = A.imp (wrapImp Γ goal) := rfl

/-- Substitution distributes over `wrapImp`. -/
theorem subst_wrapImp (σ : Nat → ImpForm) (Γ : List ImpForm) (goal : ImpForm) :
    (wrapImp Γ goal).subst σ = wrapImp (Γ.map (subst σ)) (goal.subst σ) := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih => simp [wrapImp_cons, subst, ih]

/-- Syntactic size of `wrapImp Γ goal`. -/
theorem size_wrapImp (Γ : List ImpForm) (goal : ImpForm) :
    (wrapImp Γ goal).size = Γ.length + (Γ.map size).sum + goal.size := by
  induction Γ with
  | nil => simp
  | cons A Γ ih =>
      simp only [wrapImp_cons, size, ih, List.length_cons, List.map_cons, List.sum_cons]
      omega

/-- Classical evaluation characterization of `wrapImp Γ goal`. -/
theorem eval_wrapImp (ρ : Nat → Bool) (Γ : List ImpForm) (goal : ImpForm) :
    (wrapImp Γ goal).eval ρ = true ↔
      ((∀ g ∈ Γ, g.eval ρ = true) → goal.eval ρ = true) := by
  induction Γ with
  | nil => simp [wrapImp_nil]
  | cons A Γ ih =>
      simp only [wrapImp_cons, eval, Bool.or_eq_true, Bool.not_eq_true', List.mem_cons]
      rw [ih]
      constructor
      · intro h hall
        rcases h with hA | hrest
        · exfalso
          have := hall A (Or.inl rfl)
          rw [this] at hA
          cases hA
        · exact hrest (fun g hg => hall g (Or.inr hg))
      · intro h
        cases hA : A.eval ρ with
        | false => exact Or.inl rfl
        | true =>
            right
            intro hall'
            exact h (fun g hg => hg.elim (fun he => he ▸ hA) (hall' g))

/-- Total syntactic size of a list of `ImpForm` formulas. -/
def listSize (Γ : List ImpForm) : Nat :=
  (Γ.map size).sum

/-- Embed `ImpForm` into `PNP.ExtendedAndSubstitutionFrege.PForm`. -/
def toPForm : ImpForm → PForm
  | .var v => .var v
  | .imp α β => .imp α.toPForm β.toPForm

/-- `toPForm` preserves classical Boolean evaluation identically. -/
@[simp] theorem eval_toPForm (ρ : Nat → Bool) (φ : ImpForm) :
    φ.toPForm.eval ρ = φ.eval ρ := by
  induction φ with
  | var _ => rfl
  | imp α β ih₁ ih₂ => simp [toPForm, PForm.eval, eval, ih₁, ih₂]

/-- `toPForm` preserves syntactic size identically (`φ.toPForm.formSize = φ.size`). -/
@[simp] theorem formSize_toPForm (φ : ImpForm) : φ.toPForm.formSize = φ.size := by
  induction φ with
  | var _ => rfl
  | imp α β ih₁ ih₂ => simp [toPForm, PForm.formSize, size, ih₁, ih₂]

/-- `toPForm` commutes with `wrapImp`. -/
theorem toPForm_wrapImp (Γ : List ImpForm) (goal : ImpForm) :
    (wrapImp Γ goal).toPForm = PForm.wrapImp (Γ.map toPForm) goal.toPForm := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih => simp [wrapImp_cons, toPForm, PForm.wrapImp_cons, ih]

end ImpForm

/-- Full intuitionistic propositional formulas over `{var, ⊥, →, ∧, ∨}`. -/
inductive IPCForm where
  | var (v : Nat)
  | bot
  | imp (α β : IPCForm)
  | conj (α β : IPCForm)
  | disj (α β : IPCForm)
  deriving DecidableEq, Repr, Inhabited

namespace IPCForm

/-- Intuitionistic negation `¬α := α → ⊥`. -/
def neg (α : IPCForm) : IPCForm :=
  .imp α .bot

/-- Intuitionistic truth `⊤ := ⊥ → ⊥`. -/
def top : IPCForm :=
  .imp .bot .bot

/-- Intuitionistic biconditional `α ↔ β := (α → β) ∧ (β → α)`. -/
def iff (α β : IPCForm) : IPCForm :=
  .conj (.imp α β) (.imp β α)

/-- Syntactic symbol size of an `IPCForm`. -/
def size : IPCForm → Nat
  | .var _ => 1
  | .bot => 1
  | .imp α β => 1 + α.size + β.size
  | .conj α β => 1 + α.size + β.size
  | .disj α β => 1 + α.size + β.size

/-- Every `IPCForm` has positive syntactic size (`1 ≤ φ.size`). -/
theorem size_pos (φ : IPCForm) : 1 ≤ φ.size := by
  cases φ <;> simp only [size] <;> omega

/-- Decidable check for whether variable `v` occurs in `φ`. -/
def occursIn (v : Nat) : IPCForm → Bool
  | .var w => decide (v = w)
  | .bot => false
  | .imp α β => α.occursIn v || β.occursIn v
  | .conj α β => α.occursIn v || β.occursIn v
  | .disj α β => α.occursIn v || β.occursIn v

/-- Strict upper bound on all variable indices occurring in `φ`. -/
def maxVarSucc : IPCForm → Nat
  | .var v => v + 1
  | .bot => 0
  | .imp α β => max α.maxVarSucc β.maxVarSucc
  | .conj α β => max α.maxVarSucc β.maxVarSucc
  | .disj α β => max α.maxVarSucc β.maxVarSucc

/-- If `v` occurs in `φ`, then `v < φ.maxVarSucc`. -/
theorem lt_maxVarSucc_of_occursIn {φ : IPCForm} {v : Nat} (h : φ.occursIn v = true) :
    v < φ.maxVarSucc := by
  induction φ with
  | var w =>
      have heq : v = w := of_decide_eq_true h
      subst heq
      exact Nat.lt_succ_self v
  | bot => cases h
  | imp α β ih₁ ih₂ | conj α β ih₁ ih₂ | disj α β ih₁ ih₂ =>
      simp only [occursIn, Bool.or_eq_true] at h
      simp only [maxVarSucc]
      rcases h with h₁ | h₂
      · exact Nat.lt_of_lt_of_le (ih₁ h₁) (Nat.le_max_left _ _)
      · exact Nat.lt_of_lt_of_le (ih₂ h₂) (Nat.le_max_right _ _)

/-- Simultaneous propositional substitution `σ : Nat → IPCForm`. -/
def subst (σ : Nat → IPCForm) : IPCForm → IPCForm
  | .var v => σ v
  | .bot => .bot
  | .imp α β => .imp (α.subst σ) (β.subst σ)
  | .conj α β => .conj (α.subst σ) (β.subst σ)
  | .disj α β => .disj (α.subst σ) (β.subst σ)

/-- Substituting `.var` is the identity on `IPCForm`. -/
@[simp] theorem subst_var (φ : IPCForm) : φ.subst .var = φ := by
  induction φ with
  | var _ => rfl
  | bot => rfl
  | imp _ _ ih₁ ih₂ | conj _ _ ih₁ ih₂ | disj _ _ ih₁ ih₂ => simp [subst, ih₁, ih₂]

/-- Substitution depends only on variables occurring in `φ`. -/
theorem subst_congr_occurs {σ₁ σ₂ : Nat → IPCForm} (φ : IPCForm)
    (h : ∀ v, φ.occursIn v = true → σ₁ v = σ₂ v) :
    φ.subst σ₁ = φ.subst σ₂ := by
  induction φ with
  | var w => exact h w (decide_eq_true rfl)
  | bot => rfl
  | imp α β ih₁ ih₂ =>
      simp only [subst]; congr 1
      · exact ih₁ (fun v hv => h v (by simp [occursIn, hv]))
      · exact ih₂ (fun v hv => h v (by simp [occursIn, hv]))
  | conj α β ih₁ ih₂ =>
      simp only [subst]; congr 1
      · exact ih₁ (fun v hv => h v (by simp [occursIn, hv]))
      · exact ih₂ (fun v hv => h v (by simp [occursIn, hv]))
  | disj α β ih₁ ih₂ =>
      simp only [subst]; congr 1
      · exact ih₁ (fun v hv => h v (by simp [occursIn, hv]))
      · exact ih₂ (fun v hv => h v (by simp [occursIn, hv]))

/-- Composition of substitutions on `IPCForm`. -/
theorem subst_comp (σ τ : Nat → IPCForm) (φ : IPCForm) :
    (φ.subst σ).subst τ = φ.subst (fun v => (σ v).subst τ) := by
  induction φ with
  | var _ => rfl
  | bot => rfl
  | imp _ _ ih₁ ih₂ | conj _ _ ih₁ ih₂ | disj _ _ ih₁ ih₂ => simp [subst, ih₁, ih₂]

/-- Upper bound on `(φ.subst σ).size`. -/
theorem size_subst_le (σ : Nat → IPCForm) (φ : IPCForm) (M : Nat) (hM : 1 ≤ M)
    (hbound : ∀ v, φ.occursIn v = true → (σ v).size ≤ M) :
    (φ.subst σ).size ≤ φ.size * M := by
  induction φ with
  | var w => simpa [subst, size] using hbound w (decide_eq_true rfl)
  | bot => simpa [subst, size] using hM
  | imp α β ih₁ ih₂ | conj α β ih₁ ih₂ | disj α β ih₁ ih₂ =>
      have ha := ih₁ (fun v hv => hbound v (by simp [occursIn, hv]))
      have hb := ih₂ (fun v hv => hbound v (by simp [occursIn, hv]))
      simp only [subst, size] at ha hb ⊢
      calc
        1 + (α.subst σ).size + (β.subst σ).size
            ≤ 1 + α.size * M + β.size * M := by omega
        _ ≤ M + α.size * M + β.size * M := by omega
        _ = (1 + α.size + β.size) * M := by
            rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]

/-- Classical Boolean evaluation of an `IPCForm`. -/
def eval (ρ : Nat → Bool) : IPCForm → Bool
  | .var v => ρ v
  | .bot => false
  | .imp α β => (!α.eval ρ) || β.eval ρ
  | .conj α β => α.eval ρ && β.eval ρ
  | .disj α β => α.eval ρ || β.eval ρ

/-- Classical semantic substitution lemma for `IPCForm`. -/
theorem eval_subst (σ : Nat → IPCForm) (φ : IPCForm) (ρ : Nat → Bool) :
    (φ.subst σ).eval ρ = φ.eval (fun v => (σ v).eval ρ) := by
  induction φ with
  | var _ => rfl
  | bot => rfl
  | imp _ _ ih₁ ih₂ | conj _ _ ih₁ ih₂ | disj _ _ ih₁ ih₂ => simp [subst, eval, ih₁, ih₂]

/-- Evaluations agreeing on all variables occurring in `φ` give identical Boolean values. -/
theorem eval_congr_occurs {ρ₁ ρ₂ : Nat → Bool} (φ : IPCForm)
    (h : ∀ v, φ.occursIn v = true → ρ₁ v = ρ₂ v) :
    φ.eval ρ₁ = φ.eval ρ₂ := by
  induction φ with
  | var w => exact h w (decide_eq_true rfl)
  | bot => rfl
  | imp α β ih₁ ih₂ =>
      simp only [eval, ih₁ (fun v hv => h v (by simp [occursIn, hv])),
        ih₂ (fun v hv => h v (by simp [occursIn, hv]))]
  | conj α β ih₁ ih₂ =>
      simp only [eval, ih₁ (fun v hv => h v (by simp [occursIn, hv])),
        ih₂ (fun v hv => h v (by simp [occursIn, hv]))]
  | disj α β ih₁ ih₂ =>
      simp only [eval, ih₁ (fun v hv => h v (by simp [occursIn, hv])),
        ih₂ (fun v hv => h v (by simp [occursIn, hv]))]

/-- Multi-implication wrapper `Γ.foldr IPCForm.imp goal`. -/
def wrapImp (Γ : List IPCForm) (goal : IPCForm) : IPCForm :=
  Γ.foldr IPCForm.imp goal

/-- Unfolding `wrapImp` on `[]`. -/
@[simp] theorem wrapImp_nil (goal : IPCForm) : wrapImp [] goal = goal := rfl

/-- Unfolding `wrapImp` on `A :: Γ`. -/
@[simp] theorem wrapImp_cons (A : IPCForm) (Γ : List IPCForm) (goal : IPCForm) :
    wrapImp (A :: Γ) goal = A.imp (wrapImp Γ goal) := rfl

/-- Syntactic size of `wrapImp Γ goal`. -/
theorem size_wrapImp (Γ : List IPCForm) (goal : IPCForm) :
    (wrapImp Γ goal).size = Γ.length + (Γ.map size).sum + goal.size := by
  induction Γ with
  | nil => simp
  | cons A Γ ih =>
      simp only [wrapImp_cons, size, ih, List.length_cons, List.map_cons, List.sum_cons]
      omega

/-- Total syntactic size of a list of `IPCForm` formulas. -/
def listSize (Γ : List IPCForm) : Nat :=
  (Γ.map size).sum

/-- Translate `IPCForm` into classical `PForm` (`∧` via `PForm.and`, `∨` via `PForm.or`). -/
def toPForm : IPCForm → PForm
  | .var v => .var v
  | .bot => .bot
  | .imp α β => .imp α.toPForm β.toPForm
  | .conj α β => PForm.and α.toPForm β.toPForm
  | .disj α β => PForm.or α.toPForm β.toPForm

/-- `toPForm` preserves classical Boolean evaluation identically. -/
@[simp] theorem eval_toPForm (ρ : Nat → Bool) (φ : IPCForm) :
    φ.toPForm.eval ρ = φ.eval ρ := by
  induction φ with
  | var _ => rfl
  | bot => rfl
  | imp _ _ ih₁ ih₂ => simp [toPForm, PForm.eval, eval, ih₁, ih₂]
  | conj _ _ ih₁ ih₂ => simp [toPForm, eval, ih₁, ih₂]
  | disj _ _ ih₁ ih₂ => simp [toPForm, eval, ih₁, ih₂]

/-- Linear upper bound on `φ.toPForm.formSize` (`≤ 5 * φ.size`). -/
theorem formSize_toPForm_le (φ : IPCForm) : φ.toPForm.formSize ≤ 5 * φ.size := by
  induction φ with
  | var _ => simp [toPForm, PForm.formSize, size]
  | bot => simp [toPForm, PForm.formSize, size]
  | imp α β ih₁ ih₂ => simp [toPForm, PForm.formSize, size]; omega
  | conj α β ih₁ ih₂ => simp [toPForm, PForm.formSize_and, size]; omega
  | disj α β ih₁ ih₂ => simp [toPForm, PForm.formSize_or, size]; omega

end IPCForm

/-- Embed pure implicational `ImpForm` into `IPCForm`. -/
def ImpForm.toIPCForm : ImpForm → IPCForm
  | .var v => .var v
  | .imp α β => .imp α.toIPCForm β.toIPCForm

/-- `ImpForm.toIPCForm` preserves syntactic size identically. -/
@[simp] theorem ImpForm.size_toIPCForm (φ : ImpForm) : φ.toIPCForm.size = φ.size := by
  induction φ with
  | var _ => rfl
  | imp _ _ ih₁ ih₂ => simp [toIPCForm, IPCForm.size, ImpForm.size, ih₁, ih₂]

/-- `ImpForm.toIPCForm` preserves `occursIn` identically. -/
@[simp] theorem ImpForm.occursIn_toIPCForm (v : Nat) (φ : ImpForm) :
    φ.toIPCForm.occursIn v = φ.occursIn v := by
  induction φ with
  | var _ => rfl
  | imp _ _ ih₁ ih₂ => simp [toIPCForm, IPCForm.occursIn, ImpForm.occursIn, ih₁, ih₂]

/-- `ImpForm.toIPCForm` preserves `maxVarSucc` identically. -/
@[simp] theorem ImpForm.maxVarSucc_toIPCForm (φ : ImpForm) :
    φ.toIPCForm.maxVarSucc = φ.maxVarSucc := by
  induction φ with
  | var _ => rfl
  | imp _ _ ih₁ ih₂ => simp [toIPCForm, IPCForm.maxVarSucc, ImpForm.maxVarSucc, ih₁, ih₂]

/-- `ImpForm.toIPCForm` commutes with `subst`. -/
theorem ImpForm.toIPCForm_subst (σ : Nat → ImpForm) (φ : ImpForm) :
    (φ.subst σ).toIPCForm = φ.toIPCForm.subst (fun v => (σ v).toIPCForm) := by
  induction φ with
  | var _ => rfl
  | imp _ _ ih₁ ih₂ => simp [ImpForm.subst, toIPCForm, IPCForm.subst, ih₁, ih₂]

/-- `ImpForm.toIPCForm` preserves classical evaluation identically. -/
@[simp] theorem ImpForm.eval_toIPCForm (ρ : Nat → Bool) (φ : ImpForm) :
    φ.toIPCForm.eval ρ = φ.eval ρ := by
  induction φ with
  | var _ => rfl
  | imp _ _ ih₁ ih₂ => simp [toIPCForm, IPCForm.eval, ImpForm.eval, ih₁, ih₂]

/-- `ImpForm.toIPCForm` commutes with `wrapImp`. -/
theorem ImpForm.toIPCForm_wrapImp (Γ : List ImpForm) (goal : ImpForm) :
    (ImpForm.wrapImp Γ goal).toIPCForm =
      IPCForm.wrapImp (Γ.map ImpForm.toIPCForm) goal.toIPCForm := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih => simp [ImpForm.wrapImp_cons, toIPCForm, IPCForm.wrapImp_cons, ih]

/-- `ImpForm.toIPCForm.toPForm` equals `ImpForm.toPForm`. -/
@[simp] theorem ImpForm.toPForm_toIPCForm (φ : ImpForm) :
    φ.toIPCForm.toPForm = φ.toPForm := by
  induction φ with
  | var _ => rfl
  | imp _ _ ih₁ ih₂ => simp [toIPCForm, IPCForm.toPForm, ImpForm.toPForm, ih₁, ih₂]

/-! ## Section 2: Intuitionistic Kripke Frame Semantics -/

/-- General intuitionistic Kripke model `(World, ≤, val)` with upward-persistent valuation. -/
structure KripkeModel where
  World : Type
  le : World → World → Prop
  le_refl : ∀ w : World, le w w
  le_trans : ∀ {u v w : World}, le u v → le v w → le u w
  val : World → Nat → Bool
  val_mono : ∀ {u v : World} {p : Nat}, le u v → val u p = true → val v p = true

/-- Kripke forcing relation `M, w ⊩ φ` for `IPCForm`. -/
def forces (M : KripkeModel) : M.World → IPCForm → Prop
  | w, .var p => M.val w p = true
  | _, .bot => False
  | w, .imp α β => ∀ v : M.World, M.le w v → forces M v α → forces M v β
  | w, .conj α β => forces M w α ∧ forces M w β
  | w, .disj α β => forces M w α ∨ forces M w β

/-- Upward persistence (monotonicity) of `forces` along `M.le`. -/
theorem forces_mono (M : KripkeModel) {u v : M.World} (hle : M.le u v) :
    ∀ φ : IPCForm, forces M u φ → forces M v φ := by
  intro φ
  induction φ generalizing u v with
  | var p => exact M.val_mono hle
  | bot => exact id
  | imp α β _ _ =>
      intro h w hw hα
      exact h w (M.le_trans hle hw) hα
  | conj α β ih₁ ih₂ =>
      intro h
      exact ⟨ih₁ hle h.1, ih₂ hle h.2⟩
  | disj α β ih₁ ih₂ =>
      intro h
      exact h.elim (fun h1 => Or.inl (ih₁ hle h1)) (fun h2 => Or.inr (ih₂ hle h2))

/-- Kripke forcing relation `M, w ⊩ φ` for pure implicational formulas `ImpForm`. -/
def forcesImp (M : KripkeModel) : M.World → ImpForm → Prop
  | w, .var p => M.val w p = true
  | w, .imp α β => ∀ v : M.World, M.le w v → forcesImp M v α → forcesImp M v β

/-- Upward persistence of `forcesImp` along `M.le`. -/
theorem forcesImp_mono (M : KripkeModel) {u v : M.World} (hle : M.le u v)
    (φ : ImpForm) (h : forcesImp M u φ) : forcesImp M v φ := by
  cases φ with
  | var p => exact M.val_mono hle h
  | imp α β =>
      intro w hw hα
      exact h w (M.le_trans hle hw) hα

/-- Equivalence between `forcesImp` and `forces` on `ImpForm.toIPCForm`. -/
theorem forcesImp_iff_forces_toIPCForm (M : KripkeModel) :
    ∀ (w : M.World) (φ : ImpForm), forcesImp M w φ ↔ forces M w φ.toIPCForm
  | _, .var _ => Iff.rfl
  | w, .imp α β => by
      simp only [forcesImp, ImpForm.toIPCForm, forces]
      constructor
      · intro h v hv hα
        exact (forcesImp_iff_forces_toIPCForm M v β).mp
          (h v hv ((forcesImp_iff_forces_toIPCForm M v α).mpr hα))
      · intro h v hv hα
        exact (forcesImp_iff_forces_toIPCForm M v β).mpr
          (h v hv ((forcesImp_iff_forces_toIPCForm M v α).mp hα))

/-- Finite constructive Kripke model over `Fin numWorlds`. -/
structure FinKripkeModel where
  numWorlds : Nat
  pos : 0 < numWorlds
  le : Fin numWorlds → Fin numWorlds → Bool
  le_refl : ∀ w, le w w = true
  le_trans : ∀ {u v w}, le u v = true → le v w = true → le u w = true
  val : Fin numWorlds → Nat → Bool
  val_mono : ∀ {u v : Fin numWorlds} {p : Nat}, le u v = true → val u p = true → val v p = true

/-- Convert a `FinKripkeModel` into a general `KripkeModel`. -/
def FinKripkeModel.toKripkeModel (M : FinKripkeModel) : KripkeModel where
  World := Fin M.numWorlds
  le := fun u v => M.le u v = true
  le_refl := M.le_refl
  le_trans := M.le_trans
  val := M.val
  val_mono := M.val_mono

/-- Single-world Kripke model induced by a classical Boolean valuation `ρ : Nat → Bool`. -/
def KripkeModel.singleton (ρ : Nat → Bool) : KripkeModel where
  World := Unit
  le := fun _ _ => True
  le_refl := fun _ => trivial
  le_trans := fun _ _ => trivial
  val := fun _ p => ρ p
  val_mono := fun _ h => h

/-- Canonical world of `KripkeModel.singleton ρ`. -/
def KripkeModel.singletonWorld (ρ : Nat → Bool) : (KripkeModel.singleton ρ).World := ()

/-- Forcing in `KripkeModel.singleton ρ` coincides with classical Boolean evaluation. -/
theorem forces_singleton_iff_eval (ρ : Nat → Bool) :
    ∀ (φ : IPCForm) (w : (KripkeModel.singleton ρ).World),
      forces (KripkeModel.singleton ρ) w φ ↔ φ.eval ρ = true
  | .var _, _ => Iff.rfl
  | .bot, _ => by simp [forces, IPCForm.eval]
  | .imp α β, w => by
      simp only [forces, IPCForm.eval, Bool.or_eq_true, Bool.not_eq_true']
      constructor
      · intro h
        cases hα : α.eval ρ with
        | false => exact Or.inl rfl
        | true =>
            exact Or.inr ((forces_singleton_iff_eval ρ β w).mp
              (h w ((KripkeModel.singleton ρ).le_refl w)
                ((forces_singleton_iff_eval ρ α w).mpr hα)))
      · intro h v _ hα
        rcases h with hF | hT
        · rw [(forces_singleton_iff_eval ρ α v).mp hα] at hF; cases hF
        · exact (forces_singleton_iff_eval ρ β v).mpr hT
  | .conj α β, w => by
      simp only [forces, IPCForm.eval, Bool.and_eq_true]
      rw [forces_singleton_iff_eval ρ α w, forces_singleton_iff_eval ρ β w]
  | .disj α β, w => by
      simp only [forces, IPCForm.eval, Bool.or_eq_true]
      rw [forces_singleton_iff_eval ρ α w, forces_singleton_iff_eval ρ β w]

/-- Forcing of `ImpForm` in `KripkeModel.singleton ρ` coincides with `ImpForm.eval ρ`. -/
theorem forcesImp_singleton_iff_eval (ρ : Nat → Bool) (w : (KripkeModel.singleton ρ).World)
    (φ : ImpForm) :
    forcesImp (KripkeModel.singleton ρ) w φ ↔ φ.eval ρ = true := by
  rw [forcesImp_iff_forces_toIPCForm, forces_singleton_iff_eval, ImpForm.eval_toIPCForm]

/-- General intuitionistic Kripke validity of an `IPCForm`. -/
def kripkeValid (φ : IPCForm) : Prop :=
  ∀ (M : KripkeModel) (w : M.World), forces M w φ

/-- General intuitionistic Kripke validity of an `ImpForm`. -/
def kripkeValidImp (φ : ImpForm) : Prop :=
  ∀ (M : KripkeModel) (w : M.World), forcesImp M w φ

/-- Finite-frame Kripke validity of an `ImpForm`. -/
def finKripkeValidImp (φ : ImpForm) : Prop :=
  ∀ (M : FinKripkeModel) (w : Fin M.numWorlds), forcesImp M.toKripkeModel w φ

/-- Every Kripke-valid `ImpForm` is finite-frame valid. -/
theorem finKripkeValidImp_of_kripkeValidImp {φ : ImpForm} (h : kripkeValidImp φ) :
    finKripkeValidImp φ :=
  fun M w => h M.toKripkeModel w

/-- Every Kripke-valid `ImpForm` is a classical tautology. -/
theorem classical_valid_of_kripkeValidImp {φ : ImpForm} (h : kripkeValidImp φ)
    (ρ : Nat → Bool) : φ.eval ρ = true :=
  (forcesImp_singleton_iff_eval ρ (KripkeModel.singletonWorld ρ) φ).mp
    (h (KripkeModel.singleton ρ) (KripkeModel.singletonWorld ρ))

private def reachCount (M : FinKripkeModel) (x : Fin M.numWorlds) : Nat :=
  (List.finRange M.numWorlds).countP (fun y => M.le x y)

private theorem countP_le_of_sub {α : Type} (p q : α → Bool) :
    ∀ (xs : List α), (∀ a ∈ xs, p a = true → q a = true) →
      xs.countP p ≤ xs.countP q
  | [], _ => Nat.zero_le _
  | b :: bs, hsub => by
      simp only [List.countP_cons]
      have hb := countP_le_of_sub p q bs (fun c hc => hsub c (List.mem_cons_of_mem _ hc))
      have hbc := hsub b List.mem_cons_self
      cases hp : p b <;> cases hq : q b
      · simp_all
      · simp_all; omega
      · simp_all
      · simp_all

private theorem countP_strict_lt_of_sub {α : Type} (p q : α → Bool) :
    ∀ (xs : List α), (∀ a ∈ xs, p a = true → q a = true) →
      (∃ a ∈ xs, q a = true ∧ p a = false) →
      xs.countP p < xs.countP q
  | [], _, ⟨_, hm, _⟩ => by cases hm
  | a :: xs, hsub, hex => by
      simp only [List.countP_cons]
      by_cases ha_eq : p a = q a
      · have hex' : ∃ b ∈ xs, q b = true ∧ p b = false := by
          obtain ⟨b, hb, hqb, hpb⟩ := hex
          rcases List.mem_cons.mp hb with rfl | hb'
          · rw [ha_eq, hqb] at hpb; cases hpb
          · exact ⟨b, hb', hqb, hpb⟩
        have ih := countP_strict_lt_of_sub p q xs
          (fun b hb => hsub b (List.mem_cons_of_mem _ hb)) hex'
        cases hpa : p a <;> cases hqa : q a <;> simp_all
      · have hpa : p a = false := by
          cases hpa : p a with
          | false => rfl
          | true =>
              have hqa := hsub a List.mem_cons_self hpa
              exact absurd (hpa.trans hqa.symm) ha_eq
        have hqa : q a = true := by
          cases hqa : q a with
          | true => rfl
          | false => exact absurd (hpa.trans hqa.symm) ha_eq
        have hle : xs.countP p ≤ xs.countP q :=
          countP_le_of_sub p q xs (fun c hc => hsub c (List.mem_cons_of_mem _ hc))
        simp [hpa, hqa]
        omega

private theorem finKripke_exists_max_aux (M : FinKripkeModel) (P : Fin M.numWorlds → Prop) :
    ∀ (k : Nat) (x : Fin M.numWorlds), reachCount M x ≤ k → ¬ P x →
      ∃ m : Fin M.numWorlds, M.le x m = true ∧ ¬ P m ∧
        ∀ y : Fin M.numWorlds, M.le m y = true → ¬ P y → M.le y m = true
  | 0, x, hk, hPx => by
      refine ⟨x, M.le_refl x, hPx, fun y hxy hPy => ?_⟩
      exfalso
      have h1 : 1 ≤ reachCount M x := by
        dsimp only [reachCount]
        have hmem : x ∈ List.finRange M.numWorlds := List.mem_finRange x
        have : 0 < (List.finRange M.numWorlds).countP (fun y => M.le x y) := by
          clear hk hxy hPy hPx
          generalize List.finRange M.numWorlds = xs at hmem ⊢
          induction xs with
          | nil => cases hmem
          | cons z zs ih =>
              simp only [List.countP_cons]
              rcases List.mem_cons.mp hmem with rfl | hz
              · simp [M.le_refl x]
              · have := ih hz; omega
        omega
      omega
  | k + 1, x, hk, hPx => by
      by_cases hmax : ∀ y : Fin M.numWorlds, M.le x y = true → ¬ P y → M.le y x = true
      · exact ⟨x, M.le_refl x, hPx, hmax⟩
      · have hnot : ∃ y : Fin M.numWorlds, M.le x y = true ∧ ¬ P y ∧ M.le y x = false := by
          by_contra hnone
          apply hmax
          intro y hxy hPy
          cases hyx : M.le y x with
          | true => rfl
          | false => exact False.elim (hnone ⟨y, hxy, hPy, hyx⟩)
        obtain ⟨y, hxy, hPy, hyx⟩ := hnot
        have hlt : reachCount M y < reachCount M x := by
          apply countP_strict_lt_of_sub (fun z => M.le y z) (fun z => M.le x z)
          · intro z _ hyz
            exact M.le_trans hxy hyz
          · exact ⟨x, List.mem_finRange x, M.le_refl x, hyx⟩
        obtain ⟨m, hym, hPm, hmax_m⟩ :=
          finKripke_exists_max_aux M P k y (by omega) hPy
        exact ⟨m, M.le_trans hxy hym, hPm, hmax_m⟩

/-- In a `FinKripkeModel`, any world falsifying `P` can be extended to a maximal world `m ≥ x`
falsifying `P` (every `y ≥ m` falsifying `P` lies in the same preorder cluster `M.le y m = true`). -/
theorem finKripke_exists_max_not (M : FinKripkeModel) (P : Fin M.numWorlds → Prop)
    (w : Fin M.numWorlds) (hw : ¬ P w) :
    ∃ m : Fin M.numWorlds, M.le w m = true ∧ ¬ P m ∧
      ∀ y : Fin M.numWorlds, M.le m y = true → ¬ P y → M.le y m = true :=
  finKripke_exists_max_aux M P (reachCount M w) w (Nat.le_refl _) hw

/-! ## Section 3: DAG & Tree Implicational Natural Deduction (`NMImpDAG`, `NMImpTree`, `NMIPCDAG`) -/

/-- Single node step of DAG-like implicational natural deduction (`NM_→`). -/
inductive NMStep where
  | leaf (α : ImpForm)
  | impI (u : Nat) (α : ImpForm)
  | impE (u₀ u₁ : Nat)
  deriving DecidableEq, Repr

/-- Node record `(γ_v, A_v)` computed for each step in an `NM_→` derivation. -/
abbrev NMNode := ImpForm × List ImpForm

/-- Formula and undischarged assumption list produced by `NMStep` given prior nodes `prev`. -/
def NMStep.node (prev : List NMNode) : NMStep → NMNode
  | .leaf α => (α, [α])
  | .impI u α =>
      let nd := prev.getD u (.var 0, [])
      (.imp α nd.1, nd.2.filter (fun θ => decide (θ ≠ α)))
  | .impE u₀ u₁ =>
      let nd₀ := prev.getD u₀ (.var 0, [])
      let nd₁ := prev.getD u₁ (.var 0, [])
      match nd₀.1 with
      | .imp _ β => (β, nd₀.2 ++ nd₁.2)
      | _ => (.var 0, [])

/-- Local validity predicate for a single `NMStep` relative to prior nodes `prev`. -/
def NMStep.isValid (prev : List NMNode) : NMStep → Bool
  | .leaf _ => true
  | .impI u _ => decide (u < prev.length)
  | .impE u₀ u₁ =>
      decide (u₀ < prev.length) && decide (u₁ < prev.length) &&
      match (prev.getD u₀ (.var 0, [])).1 with
      | .imp α _ => decide ((prev.getD u₁ (.var 0, [])).1 = α)
      | _ => false

/-- Accumulate the node sequence `(γ_v, A_v)` for a list of `NMStep`s. -/
def nmRun (prev : List NMNode) : List NMStep → List NMNode
  | [] => prev
  | s :: ss => nmRun (prev ++ [s.node prev]) ss

/-- Sequential validity check for a list of `NMStep`s. -/
def nmStepsValid (prev : List NMNode) : List NMStep → Bool
  | [] => true
  | s :: ss => s.isValid prev && nmStepsValid (prev ++ [s.node prev]) ss

/-- Length of `nmRun prev ss` equals `prev.length + ss.length`. -/
theorem nmRun_length (prev : List NMNode) (ss : List NMStep) :
    (nmRun prev ss).length = prev.length + ss.length := by
  induction ss generalizing prev with
  | nil => exact (Nat.add_zero _).symm
  | cons s ss ih =>
      rw [nmRun, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- Prefix preservation for `nmRun`. -/
theorem nmRun_getD_prefix (prev : List NMNode) (ss : List NMStep) {k : Nat}
    (hk : k < prev.length) :
    (nmRun prev ss).getD k (.var 0, []) = prev.getD k (.var 0, []) := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih =>
      have hk' : k < (prev ++ [s.node prev]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [nmRun, ih (prev ++ [s.node prev]) hk']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

/-- Append law for `nmRun`. -/
theorem nmRun_append (prev : List NMNode) (s₁ s₂ : List NMStep) :
    nmRun prev (s₁ ++ s₂) = nmRun (nmRun prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, nmRun, ih]

/-- Append law for `nmStepsValid`. -/
theorem nmStepsValid_append (prev : List NMNode) (s₁ s₂ : List NMStep) :
    nmStepsValid prev (s₁ ++ s₂) =
      (nmStepsValid prev s₁ && nmStepsValid (nmRun prev s₁) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp only [List.nil_append, nmStepsValid, nmRun, Bool.true_and]
  | cons s ss ih => simp only [List.cons_append, nmStepsValid, nmRun, ih, Bool.and_assoc]

/-- DAG-like implicational natural deduction (`NM_→`) derivation of `goal` from `Γ`. -/
structure NMImpDAG (Γ : List ImpForm) (goal : ImpForm) where
  steps : List NMStep
  valid : nmStepsValid [] steps = true
  nonempty : steps ≠ []
  last_form : ((nmRun [] steps).getD (steps.length - 1) (.var 0, [])).1 = goal
  last_hyps : ∀ α ∈ ((nmRun [] steps).getD (steps.length - 1) (.var 0, [])).2, α ∈ Γ

/-- Line count `|V|` of an `NMImpDAG` derivation. -/
def NMImpDAG.lines {Γ : List ImpForm} {goal : ImpForm} (π : NMImpDAG Γ goal) : Nat :=
  π.steps.length

/-- Total symbol size `∑_v |γ_v|` of an `NMImpDAG` derivation. -/
def NMImpDAG.symbolSize {Γ : List ImpForm} {goal : ImpForm} (π : NMImpDAG Γ goal) : Nat :=
  ((nmRun [] π.steps).map (fun nd => nd.1.size)).sum

/-- Every `NMImpDAG` derivation satisfies `π.lines ≤ π.symbolSize`. -/
theorem NMImpDAG.lines_le_symbolSize {Γ : List ImpForm} {goal : ImpForm}
    (π : NMImpDAG Γ goal) : π.lines ≤ π.symbolSize := by
  have hlen : (nmRun [] π.steps).length = π.steps.length := by
    rw [nmRun_length, List.length_nil, Nat.zero_add]
  have hsum : ∀ xs : List NMNode, xs.length ≤ (xs.map (fun nd => nd.1.size)).sum := by
    intro xs
    induction xs with
    | nil => exact Nat.le_refl 0
    | cons x xs ih =>
        have hpos := x.1.size_pos
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        omega
  simpa [NMImpDAG.lines, NMImpDAG.symbolSize, hlen] using hsum (nmRun [] π.steps)

/-- Every formula in `A_v` already occurs as the conclusion `γ_u` of some earlier node `u ≤ v`. -/
theorem nmRun_hyps_sub_formulas :
    ∀ (steps : List NMStep) (prev : List NMNode),
      (∀ nd ∈ prev, ∀ α ∈ nd.2, ∃ nd' ∈ prev, nd'.1 = α) →
      nmStepsValid prev steps = true →
      ∀ nd ∈ nmRun prev steps, ∀ α ∈ nd.2, ∃ nd' ∈ nmRun prev steps, nd'.1 = α
  | [], prev, hprev, _, nd, hnd, α, hα => hprev nd hnd α hα
  | s :: ss, prev, hprev, hv, nd, hnd, α, hα => by
      simp only [nmStepsValid, Bool.and_eq_true] at hv
      refine nmRun_hyps_sub_formulas ss (prev ++ [s.node prev]) ?_ hv.2 nd hnd α hα
      intro nd₁ hnd₁ θ hθ
      rcases List.mem_append.mp hnd₁ with h1 | h2
      · obtain ⟨nd', hnd', rfl⟩ := hprev nd₁ h1 θ hθ
        exact ⟨nd', List.mem_append_left _ hnd', rfl⟩
      · obtain rfl := List.mem_singleton.mp h2
        cases s with
        | leaf β =>
            dsimp only [NMStep.node] at hθ
            obtain rfl := List.mem_singleton.mp hθ
            exact ⟨(θ, [θ]), List.mem_append_right _ List.mem_cons_self, rfl⟩
        | impI u β =>
            dsimp only [NMStep.isValid] at hv
            have hu : u < prev.length := of_decide_eq_true hv.1
            dsimp only [NMStep.node] at hθ
            have hθ' := (List.mem_filter.mp hθ).1
            have hmem : prev.getD u (.var 0, []) ∈ prev := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
              exact List.getElem_mem hu
            obtain ⟨nd', hnd', rfl⟩ := hprev _ hmem θ hθ'
            exact ⟨nd', List.mem_append_left _ hnd', rfl⟩
        | impE u₀ u₁ =>
            simp only [NMStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
            have hu₀ : u₀ < prev.length := hv.1.1.1
            have hu₁ : u₁ < prev.length := hv.1.1.2
            dsimp only [NMStep.node] at hθ
            cases heq : (prev.getD u₀ (.var 0, [])).1 with
            | var _ => rw [heq] at hv; cases hv.1.2
            | imp a b =>
                rw [heq] at hθ
                rcases List.mem_append.mp hθ with hL | hR
                · have hmem : prev.getD u₀ (.var 0, []) ∈ prev := by
                    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu₀,
                      Option.getD_some]
                    exact List.getElem_mem hu₀
                  obtain ⟨nd', hnd', rfl⟩ := hprev _ hmem θ hL
                  exact ⟨nd', List.mem_append_left _ hnd', rfl⟩
                · have hmem : prev.getD u₁ (.var 0, []) ∈ prev := by
                    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu₁,
                      Option.getD_some]
                    exact List.getElem_mem hu₁
                  obtain ⟨nd', hnd', rfl⟩ := hprev _ hmem θ hR
                  exact ⟨nd', List.mem_append_left _ hnd', rfl⟩

/-- Soundness invariant for a single `NMStep` in any Kripke model `M`. -/
theorem NMStep.sound {M : KripkeModel} {prev : List NMNode} {s : NMStep}
    (hs : s.isValid prev = true)
    (hprev : ∀ i < prev.length, ∀ w : M.World,
      (∀ α ∈ (prev.getD i (.var 0, [])).2, forcesImp M w α) →
      forcesImp M w (prev.getD i (.var 0, [])).1) :
    ∀ w : M.World,
      (∀ α ∈ (s.node prev).2, forcesImp M w α) →
      forcesImp M w (s.node prev).1 := by
  intro w hw
  cases s with
  | leaf α =>
      exact hw α List.mem_cons_self
  | impI u α =>
      have hu : u < prev.length := of_decide_eq_true hs
      dsimp only [NMStep.node] at hw ⊢
      intro v hle hα
      apply hprev u hu v
      intro θ hθ
      by_cases heq : θ = α
      · exact heq ▸ hα
      · have hmem : θ ∈ (prev.getD u (.var 0, [])).2.filter (fun x => decide (x ≠ α)) :=
          List.mem_filter.mpr ⟨hθ, decide_eq_true heq⟩
        exact forcesImp_mono M hle θ (hw θ hmem)
  | impE u₀ u₁ =>
      simp only [NMStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      rcases hs with ⟨⟨hu₀, hu₁⟩, hm⟩
      dsimp only [NMStep.node] at hw ⊢
      cases heq : (prev.getD u₀ (.var 0, [])).1 with
      | var _ => rw [heq] at hm; cases hm
      | imp α β =>
          rw [heq] at hm hw
          dsimp only at hw ⊢
          have hα_eq : (prev.getD u₁ (.var 0, [])).1 = α := of_decide_eq_true hm
          have hImp : forcesImp M w (.imp α β) := by
            rw [← heq]
            exact hprev u₀ hu₀ w (fun θ hθ => hw θ (List.mem_append_left _ hθ))
          have hAnt : forcesImp M w α := by
            rw [← hα_eq]
            exact hprev u₁ hu₁ w (fun θ hθ => hw θ (List.mem_append_right _ hθ))
          exact hImp w (M.le_refl w) hAnt

private theorem nmSteps_sound_inv (M : KripkeModel) (steps : List NMStep) :
    ∀ prev : List NMNode,
      nmStepsValid prev steps = true →
      (∀ i < prev.length, ∀ w : M.World,
        (∀ α ∈ (prev.getD i (.var 0, [])).2, forcesImp M w α) →
        forcesImp M w (prev.getD i (.var 0, [])).1) →
      ∀ i < (nmRun prev steps).length, ∀ w : M.World,
        (∀ α ∈ ((nmRun prev steps).getD i (.var 0, [])).2, forcesImp M w α) →
        forcesImp M w ((nmRun prev steps).getD i (.var 0, [])).1 := by
  induction steps with
  | nil => intro prev _ hprev; exact hprev
  | cons s ss ih =>
      intro prev hv hprev
      simp only [nmStepsValid, Bool.and_eq_true] at hv
      apply ih (prev ++ [s.node prev]) hv.2
      intro k hk w hw
      rw [List.length_append, List.length_singleton] at hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] at hw ⊢
        exact hprev k hlt w hw
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hw ⊢
        exact NMStep.sound hv.1 hprev w hw

/-- **Kripke Soundness of `NMImpDAG`:** every `NMImpDAG Γ goal` derivation guarantees
`M, w ⊩ goal` whenever `M, w ⊩ α` for all `α ∈ Γ`. -/
theorem nmImpDAG_sound {Γ : List ImpForm} {goal : ImpForm} (π : NMImpDAG Γ goal)
    (M : KripkeModel) (w : M.World) (hΓ : ∀ α ∈ Γ, forcesImp M w α) :
    forcesImp M w goal := by
  have hall := nmSteps_sound_inv M π.steps [] π.valid (fun _ h => False.elim (Nat.not_lt_zero _ h))
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt : π.steps.length - 1 < (nmRun [] π.steps).length := by
    rw [nmRun_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt hpos Nat.one_pos
  have hlast := hall (π.steps.length - 1) hlt w (fun α hα => hΓ α (π.last_hyps α hα))
  rwa [π.last_form] at hlast

/-- **Classical Soundness of `NMImpDAG`:** every `NMImpDAG Γ goal` is classically sound. -/
theorem nmImpDAG_classical_sound {Γ : List ImpForm} {goal : ImpForm} (π : NMImpDAG Γ goal)
    (ρ : Nat → Bool) (hΓ : ∀ α ∈ Γ, α.eval ρ = true) : goal.eval ρ = true := by
  let w0 := KripkeModel.singletonWorld ρ
  rw [← forcesImp_singleton_iff_eval ρ w0]
  exact nmImpDAG_sound π (KripkeModel.singleton ρ) w0
    (fun α hα => (forcesImp_singleton_iff_eval ρ w0 α).mpr (hΓ α hα))

/-- Apply a propositional substitution `σ : Nat → ImpForm` to an `NMStep`. -/
def NMStep.subst (σ : Nat → ImpForm) : NMStep → NMStep
  | .leaf α => .leaf (α.subst σ)
  | .impI u α => .impI u (α.subst σ)
  | .impE u₀ u₁ => .impE u₀ u₁

private theorem nmRun_subst_inv (σ : Nat → ImpForm) :
    ∀ (steps : List NMStep) (prev prevS : List NMNode),
      prevS.length = prev.length →
      (∀ i < prev.length,
        (prevS.getD i (.var 0, [])).1 = (prev.getD i (.var 0, [])).1.subst σ ∧
        ∀ θ ∈ (prevS.getD i (.var 0, [])).2,
          ∃ θ₀ ∈ (prev.getD i (.var 0, [])).2, θ = θ₀.subst σ) →
      nmStepsValid prev steps = true →
      nmStepsValid prevS (steps.map (NMStep.subst σ)) = true ∧
      (nmRun prevS (steps.map (NMStep.subst σ))).length = (nmRun prev steps).length ∧
      (∀ i < (nmRun prev steps).length,
        ((nmRun prevS (steps.map (NMStep.subst σ))).getD i (.var 0, [])).1 =
          ((nmRun prev steps).getD i (.var 0, [])).1.subst σ ∧
        ∀ θ ∈ ((nmRun prevS (steps.map (NMStep.subst σ))).getD i (.var 0, [])).2,
          ∃ θ₀ ∈ ((nmRun prev steps).getD i (.var 0, [])).2, θ = θ₀.subst σ) := by
  intro steps
  induction steps with
  | nil =>
      intro prev prevS hlen hinv _
      exact ⟨rfl, hlen, hinv⟩
  | cons s ss ih =>
      intro prev prevS hlen hinv hv
      simp only [nmStepsValid, Bool.and_eq_true] at hv
      have hval : (s.subst σ).isValid prevS = true := by
        cases s with
        | leaf _ => rfl
        | impI u _ =>
            dsimp only [NMStep.isValid, NMStep.subst] at hv ⊢
            rw [hlen]; exact hv.1
        | impE u₀ u₁ =>
            simp only [NMStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
            rcases hv.1 with ⟨⟨hu₀, hu₁⟩, hm⟩
            dsimp only [NMStep.isValid, NMStep.subst]
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨⟨hlen ▸ hu₀, hlen ▸ hu₁⟩, ?_⟩
            have h0 := (hinv u₀ hu₀).1
            have h1 := (hinv u₁ hu₁).1
            cases heq : (prev.getD u₀ (.var 0, [])).1 with
            | var _ => rw [heq] at hm; cases hm
            | imp a b =>
                rw [heq] at hm h0
                have ha : (prev.getD u₁ (.var 0, [])).1 = a := of_decide_eq_true hm
                rw [h0, ImpForm.subst, h1, ha]
                exact decide_eq_true rfl
      have hlen1 : (prevS ++ [(s.subst σ).node prevS]).length = (prev ++ [s.node prev]).length := by
        simp [hlen]
      have hinv1 : ∀ i < (prev ++ [s.node prev]).length,
          ((prevS ++ [(s.subst σ).node prevS]).getD i (.var 0, [])).1 =
            ((prev ++ [s.node prev]).getD i (.var 0, [])).1.subst σ ∧
          ∀ θ ∈ ((prevS ++ [(s.subst σ).node prevS]).getD i (.var 0, [])).2,
            ∃ θ₀ ∈ ((prev ++ [s.node prev]).getD i (.var 0, [])).2, θ = θ₀.subst σ := by
        intro i hi
        rw [List.length_append, List.length_singleton] at hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · have hltS : i < prevS.length := hlen ▸ hlt
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
            List.getElem?_append_left hltS]
          exact hinv i hlt
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
            List.getElem?_append_right (Nat.le_of_eq hlen), hlen, Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
          cases s with
          | leaf α =>
              refine ⟨rfl, fun θ hθ => ⟨α, List.mem_cons_self, List.mem_singleton.mp hθ⟩⟩
          | impI u α =>
              have hu : u < prev.length := of_decide_eq_true hv.1
              have h0 := hinv u hu
              refine ⟨by dsimp only [NMStep.subst, NMStep.node]; rw [h0.1]; rfl, fun θ hθ => ?_⟩
              dsimp only [NMStep.subst, NMStep.node] at hθ
              obtain ⟨hmem, hne⟩ := List.mem_filter.mp hθ
              obtain ⟨θ₀, hθ₀, rfl⟩ := h0.2 θ hmem
              refine ⟨θ₀, List.mem_filter.mpr ⟨hθ₀, decide_eq_true ?_⟩, rfl⟩
              intro heq; subst heq; exact (of_decide_eq_true hne) rfl
          | impE u₀ u₁ =>
              simp only [NMStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
              rcases hv.1 with ⟨⟨hu₀, hu₁⟩, hm⟩
              have h0 := hinv u₀ hu₀
              have h1 := hinv u₁ hu₁
              cases heq : (prev.getD u₀ (.var 0, [])).1 with
              | var _ => rw [heq] at hm; cases hm
              | imp a b =>
                  rw [heq] at h0 hm
                  dsimp only [NMStep.subst, NMStep.node]
                  rw [heq, h0.1]
                  refine ⟨rfl, fun θ hθ => ?_⟩
                  rcases List.mem_append.mp hθ with hL | hR
                  · obtain ⟨θ₀, hθ₀, rfl⟩ := h0.2 θ hL
                    exact ⟨θ₀, List.mem_append_left _ hθ₀, rfl⟩
                  · obtain ⟨θ₀, hθ₀, rfl⟩ := h1.2 θ hR
                    exact ⟨θ₀, List.mem_append_right _ hθ₀, rfl⟩
      obtain ⟨hv_rest, hlen_rest, hinv_rest⟩ :=
        ih (prev ++ [s.node prev]) (prevS ++ [(s.subst σ).node prevS]) hlen1 hinv1 hv.2
      exact ⟨by simp [nmStepsValid, hval, hv_rest], hlen_rest, hinv_rest⟩

/-- Substitute `σ` throughout an `NMImpDAG` derivation, preserving exact line count. -/
def NMImpDAG.subst (σ : Nat → ImpForm) {Γ : List ImpForm} {goal : ImpForm}
    (π : NMImpDAG Γ goal) : NMImpDAG (Γ.map (ImpForm.subst σ)) (goal.subst σ) :=
  let h := nmRun_subst_inv σ π.steps [] [] rfl (fun _ h => False.elim (Nat.not_lt_zero _ h)) π.valid
  { steps := π.steps.map (NMStep.subst σ)
    valid := h.1
    nonempty := by intro he; apply π.nonempty; exact List.map_eq_nil_iff.mp he
    last_form := by
      have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
      have hlt : π.steps.length - 1 < (nmRun [] π.steps).length := by
        rw [nmRun_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos Nat.one_pos
      have hlast := (h.2.2 (π.steps.length - 1) hlt).1
      rw [List.length_map, hlast, π.last_form]
    last_hyps := by
      intro α hα
      have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
      have hlt : π.steps.length - 1 < (nmRun [] π.steps).length := by
        rw [nmRun_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos Nat.one_pos
      rw [List.length_map] at hα
      obtain ⟨θ₀, hθ₀, rfl⟩ := (h.2.2 (π.steps.length - 1) hlt).2 α hα
      exact List.mem_map_of_mem (π.last_hyps θ₀ hθ₀) }

/-- Line count is preserved identically by `NMImpDAG.subst`. -/
theorem NMImpDAG.lines_subst (σ : Nat → ImpForm) {Γ : List ImpForm} {goal : ImpForm}
    (π : NMImpDAG Γ goal) : (π.subst σ).lines = π.lines := by
  simp [NMImpDAG.subst, NMImpDAG.lines]

/-- Weakening of hypothesis context in `NMImpDAG` (preserving exact steps and size). -/
def NMImpDAG.weaken {Γ Γ' : List ImpForm} (hsub : ∀ α ∈ Γ, α ∈ Γ') {goal : ImpForm}
    (π : NMImpDAG Γ goal) : NMImpDAG Γ' goal where
  steps := π.steps
  valid := π.valid
  nonempty := π.nonempty
  last_form := π.last_form
  last_hyps := fun α hα => hsub α (π.last_hyps α hα)

/-- Tree-like implicational natural deduction (`NM_→*`). -/
inductive NMImpTree : List ImpForm → ImpForm → Type where
  | hyp (Γ : List ImpForm) (α : ImpForm) (h : α ∈ Γ) : NMImpTree Γ α
  | impI {Γ : List ImpForm} (α : ImpForm) {β : ImpForm} :
      NMImpTree (α :: Γ) β → NMImpTree Γ (.imp α β)
  | impE {Γ : List ImpForm} {α β : ImpForm} :
      NMImpTree Γ (.imp α β) → NMImpTree Γ α → NMImpTree Γ β

/-- Number of nodes (lines) in an `NMImpTree`. -/
def NMImpTree.lines {Γ : List ImpForm} {goal : ImpForm} : NMImpTree Γ goal → Nat
  | .hyp _ _ _ => 1
  | .impI _ d => d.lines + 1
  | .impE d₁ d₂ => d₁.lines + d₂.lines + 1

/-- Total formula symbol size in an `NMImpTree`. -/
def NMImpTree.symbolSize {Γ : List ImpForm} {goal : ImpForm} : NMImpTree Γ goal → Nat
  | .hyp _ α _ => α.size
  | .impI (β := β) α d => d.symbolSize + (ImpForm.imp α β).size
  | .impE (β := β) d₁ d₂ => d₁.symbolSize + d₂.symbolSize + β.size

/-- Every `NMImpTree` has positive line count (`1 ≤ d.lines`). -/
theorem NMImpTree.lines_pos {Γ : List ImpForm} {goal : ImpForm} (d : NMImpTree Γ goal) :
    1 ≤ d.lines := by
  cases d <;> simp only [NMImpTree.lines] <;> omega

/-- Every `NMImpTree` satisfies `d.lines ≤ d.symbolSize`. -/
theorem NMImpTree.lines_le_symbolSize {Γ : List ImpForm} :
    {goal : ImpForm} → (d : NMImpTree Γ goal) → d.lines ≤ d.symbolSize
  | _, .hyp _ α _ => α.size_pos
  | .imp α β, .impI _ d => by
      have ih := d.lines_le_symbolSize
      simp only [NMImpTree.lines, NMImpTree.symbolSize, ImpForm.size]
      omega
  | β, .impE d₁ d₂ => by
      have ih₁ := d₁.lines_le_symbolSize
      have ih₂ := d₂.lines_le_symbolSize
      have hpos := β.size_pos
      simp only [NMImpTree.lines, NMImpTree.symbolSize]
      omega

/-- Monotonic weakening of hypotheses in `NMImpTree` preserving exact `lines` and `symbolSize`. -/
def NMImpTree.weaken {Γ Γ' : List ImpForm} (hsub : ∀ α ∈ Γ, α ∈ Γ') :
    {goal : ImpForm} → NMImpTree Γ goal → NMImpTree Γ' goal
  | _, .hyp _ α h => .hyp Γ' α (hsub α h)
  | _, .impI α d => .impI α (d.weaken (fun x hx =>
      (List.mem_cons.mp hx).elim (fun e => e ▸ List.mem_cons_self)
        (fun h' => List.mem_cons_of_mem _ (hsub x h'))))
  | _, .impE d₁ d₂ => .impE (d₁.weaken hsub) (d₂.weaken hsub)

/-- Weakening preserves `NMImpTree.lines`. -/
theorem NMImpTree.lines_weaken {Γ Γ' : List ImpForm} (hsub : ∀ α ∈ Γ, α ∈ Γ')
    {goal : ImpForm} (d : NMImpTree Γ goal) : (d.weaken hsub).lines = d.lines := by
  induction d generalizing Γ' with
  | hyp _ _ _ => rfl
  | impI _ _ ih => simp [NMImpTree.weaken, NMImpTree.lines, ih]
  | impE _ _ ih₁ ih₂ => simp [NMImpTree.weaken, NMImpTree.lines, ih₁, ih₂]

/-- Weakening preserves `NMImpTree.symbolSize`. -/
theorem NMImpTree.symbolSize_weaken {Γ Γ' : List ImpForm} (hsub : ∀ α ∈ Γ, α ∈ Γ')
    {goal : ImpForm} (d : NMImpTree Γ goal) : (d.weaken hsub).symbolSize = d.symbolSize := by
  induction d generalizing Γ' with
  | hyp _ _ _ => rfl
  | impI _ _ ih => simp [NMImpTree.weaken, NMImpTree.symbolSize, ih]
  | impE _ _ ih₁ ih₂ => simp [NMImpTree.weaken, NMImpTree.symbolSize, ih₁, ih₂]

/-- Propositional substitution in `NMImpTree`. -/
def NMImpTree.subst (σ : Nat → ImpForm) {Γ : List ImpForm} :
    {goal : ImpForm} → NMImpTree Γ goal → NMImpTree (Γ.map (ImpForm.subst σ)) (goal.subst σ)
  | _, .hyp _ α h => .hyp _ (α.subst σ) (List.mem_map_of_mem h)
  | _, .impI α d => .impI (α.subst σ) (d.subst σ)
  | _, .impE d₁ d₂ => .impE (d₁.subst σ) (d₂.subst σ)

/-- Substitution preserves `NMImpTree.lines` identically. -/
theorem NMImpTree.lines_subst (σ : Nat → ImpForm) {Γ : List ImpForm} :
    {goal : ImpForm} → (d : NMImpTree Γ goal) → (d.subst σ).lines = d.lines
  | _, .hyp _ _ _ => rfl
  | _, .impI _ d => by simp [NMImpTree.subst, NMImpTree.lines, d.lines_subst σ]
  | _, .impE d₁ d₂ => by
      have ih₁ := NMImpTree.lines_subst σ d₁
      have ih₂ := NMImpTree.lines_subst σ d₂
      change (NMImpTree.subst σ d₁).lines + (NMImpTree.subst σ d₂).lines + 1 =
        d₁.lines + d₂.lines + 1
      omega

/-- Kripke soundness of `NMImpTree`. -/
theorem nmImpTree_sound {Γ : List ImpForm} {goal : ImpForm} (d : NMImpTree Γ goal)
    (M : KripkeModel) (w : M.World) (hΓ : ∀ α ∈ Γ, forcesImp M w α) :
    forcesImp M w goal := by
  induction d generalizing w with
  | hyp _ α h => exact hΓ α h
  | impI α d ih =>
      intro v hle hα
      apply ih v
      intro θ hθ
      rcases List.mem_cons.mp hθ with rfl | hrest
      · exact hα
      · exact forcesImp_mono M hle θ (hΓ θ hrest)
  | impE d₁ d₂ ih₁ ih₂ =>
      exact ih₁ w hΓ w (M.le_refl w) (ih₂ w hΓ)

/-- Purely data-level compiler from `NMImpTree Γ goal` to an appended `NMStep` trace and root index. -/
private def compileNMImpTreeRaw (prevSteps : List NMStep) {Γ : List ImpForm} :
    {goal : ImpForm} → NMImpTree Γ goal → List NMStep × Nat
  | _, .hyp _ α _ => (prevSteps ++ [.leaf α], prevSteps.length)
  | _, .impI α d =>
      let r1 := compileNMImpTreeRaw prevSteps d
      (r1.1 ++ [.impI r1.2 α], r1.1.length)
  | _, .impE d₁ d₂ =>
      let r1 := compileNMImpTreeRaw prevSteps d₁
      let r2 := compileNMImpTreeRaw r1.1 d₂
      (r2.1 ++ [.impE r1.2 r2.2], r2.1.length)

private theorem compileNMImpTreeRaw_spec {Γ : List ImpForm} :
    {goal : ImpForm} → (d : NMImpTree Γ goal) → (prevSteps : List NMStep) →
      nmStepsValid [] prevSteps = true →
      let r := compileNMImpTreeRaw prevSteps d
      prevSteps.length < r.1.length ∧
      r.2 = r.1.length - 1 ∧
      r.1.length ≤ prevSteps.length + d.lines ∧
      (∃ ext, r.1 = prevSteps ++ ext) ∧
      nmStepsValid [] r.1 = true ∧
      ((nmRun [] r.1).getD r.2 (.var 0, [])).1 = goal ∧
      ∀ θ ∈ ((nmRun [] r.1).getD r.2 (.var 0, [])).2, θ ∈ Γ
  | _, .hyp _ α hmem, prevSteps, hprev => by
      dsimp only [compileNMImpTreeRaw, NMImpTree.lines]
      refine ⟨by simp, by simp, by simp, ⟨[.leaf α], rfl⟩, ?_, ?_, ?_⟩
      · rw [nmStepsValid_append, hprev]; rfl
      · rw [nmRun_append, List.getD_eq_getElem?_getD]
        have hlen : (nmRun [] prevSteps).length = prevSteps.length := by simp [nmRun_length]
        rw [← hlen]; simp [nmRun, NMStep.node]
      · intro θ hθ
        rw [nmRun_append, List.getD_eq_getElem?_getD] at hθ
        have hlen : (nmRun [] prevSteps).length = prevSteps.length := by simp [nmRun_length]
        rw [← hlen] at hθ
        simp only [nmRun, List.getElem?_concat_length, Option.getD_some, NMStep.node] at hθ
        obtain rfl := List.mem_singleton.mp hθ
        exact hmem
  | .imp α β, .impI _ d, prevSteps, hprev => by
      have ih := compileNMImpTreeRaw_spec d prevSteps hprev
      dsimp only [compileNMImpTreeRaw, NMImpTree.lines]
      set r1 := compileNMImpTreeRaw prevSteps d
      rcases ih with ⟨hlt1, hr2, hle1, ⟨ext1, hext1⟩, hv1, hform1, hhyps1⟩
      have hlen1 : (nmRun [] r1.1).length = r1.1.length := by simp [nmRun_length]
      have hidx1 : r1.2 < (nmRun [] r1.1).length := by omega
      have hvalStep : (NMStep.impI r1.2 α).isValid (nmRun [] r1.1) = true := by
        dsimp only [NMStep.isValid]; rw [hlen1]; exact decide_eq_true (by omega)
      refine ⟨by simp; omega, by simp, by simp; omega, ⟨ext1 ++ [.impI r1.2 α], by simp [hext1]⟩, ?_, ?_, ?_⟩
      · rw [nmStepsValid_append, hv1]
        simpa [nmStepsValid, Bool.and_true] using hvalStep
      · rw [nmRun_append, List.getD_eq_getElem?_getD, ← hlen1]
        simp only [nmRun, List.getElem?_concat_length, Option.getD_some, NMStep.node, hform1]
      · intro θ hθ
        rw [nmRun_append, List.getD_eq_getElem?_getD, ← hlen1] at hθ
        simp only [nmRun, List.getElem?_concat_length, Option.getD_some, NMStep.node] at hθ
        obtain ⟨hm, hne⟩ := List.mem_filter.mp hθ
        rcases List.mem_cons.mp (hhyps1 θ hm) with rfl | hrest
        · exact False.elim ((of_decide_eq_true hne) rfl)
        · exact hrest
  | β, .impE d₁ d₂, prevSteps, hprev => by
      dsimp only [compileNMImpTreeRaw, NMImpTree.lines]
      set r1 := compileNMImpTreeRaw prevSteps d₁
      have ih1 := compileNMImpTreeRaw_spec d₁ prevSteps hprev
      change prevSteps.length < r1.1.length ∧
        r1.2 = r1.1.length - 1 ∧
        r1.1.length ≤ prevSteps.length + d₁.lines ∧
        (∃ ext, r1.1 = prevSteps ++ ext) ∧
        nmStepsValid [] r1.1 = true ∧
        ((nmRun [] r1.1).getD r1.2 (.var 0, [])).1 = .imp _ β ∧
        (∀ θ ∈ ((nmRun [] r1.1).getD r1.2 (.var 0, [])).2, θ ∈ Γ) at ih1
      rcases ih1 with ⟨hlt1, hr12, hle1, ⟨ext1, hext1⟩, hv1, hform1, hhyps1⟩
      set r2 := compileNMImpTreeRaw r1.1 d₂
      have ih2 := compileNMImpTreeRaw_spec d₂ r1.1 hv1
      change r1.1.length < r2.1.length ∧
        r2.2 = r2.1.length - 1 ∧
        r2.1.length ≤ r1.1.length + d₂.lines ∧
        (∃ ext, r2.1 = r1.1 ++ ext) ∧
        nmStepsValid [] r2.1 = true ∧
        ((nmRun [] r2.1).getD r2.2 (.var 0, [])).1 = _ ∧
        (∀ θ ∈ ((nmRun [] r2.1).getD r2.2 (.var 0, [])).2, θ ∈ Γ) at ih2
      rcases ih2 with ⟨hlt2, hr22, hle2, ⟨ext2, hext2⟩, hv2, hform2, hhyps2⟩
      have hlen1 : (nmRun [] r1.1).length = r1.1.length := by simp [nmRun_length]
      have hlen2 : (nmRun [] r2.1).length = r2.1.length := by simp [nmRun_length]
      have hidx1_lt : r1.2 < r1.1.length := by omega
      have hidx1_r2 : (nmRun [] r2.1).getD r1.2 (.var 0, []) = (nmRun [] r1.1).getD r1.2 (.var 0, []) := by
        rw [hext2, nmRun_append, nmRun_getD_prefix _ _ (hlen1 ▸ hidx1_lt)]
      have hvalStep : (NMStep.impE r1.2 r2.2).isValid (nmRun [] r2.1) = true := by
        simp only [NMStep.isValid, hlen2, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [hidx1_r2, hform1, hform2]
        exact decide_eq_true rfl
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton]; omega
      · simp only [List.length_append, List.length_singleton]; omega
      · simp only [List.length_append, List.length_singleton]; omega
      · exact ⟨ext1 ++ ext2 ++ [.impE r1.2 r2.2], by rw [hext2, hext1]; simp [List.append_assoc]⟩
      · rw [nmStepsValid_append, hv2]
        simpa [nmStepsValid, Bool.and_true] using hvalStep
      · rw [nmRun_append, List.getD_eq_getElem?_getD, ← hlen2]
        simp only [nmRun, List.getElem?_concat_length, Option.getD_some, NMStep.node, hidx1_r2, hform1]
      · intro θ hθ
        rw [nmRun_append, List.getD_eq_getElem?_getD, ← hlen2] at hθ
        simp only [nmRun, List.getElem?_concat_length, Option.getD_some, NMStep.node, hidx1_r2, hform1] at hθ
        rcases List.mem_append.mp hθ with hL | hR
        · exact hhyps1 θ hL
        · exact hhyps2 θ hR

/-- Embed any `NMImpTree Γ goal` into `NMImpDAG Γ goal` with `lines ≤ d.lines`. -/
def nmImpTree_to_DAG {Γ : List ImpForm} {goal : ImpForm} (d : NMImpTree Γ goal) :
    NMImpDAG Γ goal :=
  let r := compileNMImpTreeRaw [] d
  have hspec := compileNMImpTreeRaw_spec d [] rfl
  { steps := r.1
    valid := hspec.2.2.2.2.1
    nonempty := by
      intro heq
      have hlt := hspec.1
      rw [heq] at hlt
      simp at hlt
    last_form := by rw [← hspec.2.1]; exact hspec.2.2.2.2.2.1
    last_hyps := by rw [← hspec.2.1]; exact hspec.2.2.2.2.2.2 }

/-- Line-count bound when embedding `NMImpTree` into `NMImpDAG`. -/
theorem nmImpTree_to_DAG_lines_le {Γ : List ImpForm} {goal : ImpForm} (d : NMImpTree Γ goal) :
    (nmImpTree_to_DAG d).lines ≤ d.lines := by
  have hspec := compileNMImpTreeRaw_spec d [] rfl
  simpa [nmImpTree_to_DAG, NMImpDAG.lines] using hspec.2.2.1

/-! ## Section 4: Hilbert-Style Implicational Frege (`IPCImpFrege` = `IPC_→`) -/

/-- Axioms of Hilbert-style implicational intuitionistic logic `IPC_→` (`K` and `S`). -/
inductive IPCImpAxiom where
  | k (α β : ImpForm)
  | s (α β γ : ImpForm)
  deriving DecidableEq, Repr

/-- Formula denoted by an `IPCImpAxiom`. -/
def IPCImpAxiom.formula : IPCImpAxiom → ImpForm
  | .k α β => .imp α (.imp β α)
  | .s α β γ => .imp (.imp α (.imp β γ)) (.imp (.imp α β) (.imp α γ))

/-- Every `IPCImpAxiom` is Kripke-valid. -/
theorem IPCImpAxiom.kripke_valid (a : IPCImpAxiom) : kripkeValidImp a.formula := by
  intro M w
  cases a with
  | k α β =>
      intro v _ hα u hvu _
      exact forcesImp_mono M hvu α hα
  | s α β γ =>
      intro v _ h1 u hvu h2 z huz hα
      have hz1 := h1 z (M.le_trans hvu huz) hα
      have hz2 := h2 z huz hα
      exact hz1 z (M.le_refl z) hz2

/-- Single line of a Hilbert-style `IPC_→` derivation. -/
inductive IPCImpStep where
  | hyp (α : ImpForm)
  | ax (a : IPCImpAxiom)
  | mp (u₀ u₁ : Nat)
  deriving DecidableEq, Repr

/-- Formula derived at an `IPCImpStep`. -/
def IPCImpStep.formula (prev : List ImpForm) : IPCImpStep → ImpForm
  | .hyp α => α
  | .ax a => a.formula
  | .mp u₀ _ =>
      match prev.getD u₀ (.var 0) with
      | .imp _ β => β
      | _ => .var 0

/-- Local validity check of an `IPCImpStep` relative to context `Γ` and prior lines `prev`. -/
def IPCImpStep.isValid (Γ : List ImpForm) (prev : List ImpForm) : IPCImpStep → Bool
  | .hyp α => decide (α ∈ Γ)
  | .ax _ => true
  | .mp u₀ u₁ =>
      decide (u₀ < prev.length) && decide (u₁ < prev.length) &&
      match prev.getD u₀ (.var 0) with
      | .imp α _ => decide (prev.getD u₁ (.var 0) = α)
      | _ => false

/-- Accumulate the derived formula list of an `IPCImpStep` trace. -/
def ipcImpRun (prev : List ImpForm) : List IPCImpStep → List ImpForm
  | [] => prev
  | s :: ss => ipcImpRun (prev ++ [s.formula prev]) ss

/-- Sequential validity check for `IPCImpStep` traces. -/
def ipcImpStepsValid (Γ : List ImpForm) (prev : List ImpForm) : List IPCImpStep → Bool
  | [] => true
  | s :: ss => s.isValid Γ prev && ipcImpStepsValid Γ (prev ++ [s.formula prev]) ss

/-- Length of `ipcImpRun prev ss` equals `prev.length + ss.length`. -/
theorem ipcImpRun_length (prev : List ImpForm) (ss : List IPCImpStep) :
    (ipcImpRun prev ss).length = prev.length + ss.length := by
  induction ss generalizing prev with
  | nil => exact (Nat.add_zero _).symm
  | cons s ss ih => rw [ipcImpRun, ih, List.length_append, List.length_singleton, List.length_cons]; omega

/-- Prefix preservation for `ipcImpRun`. -/
theorem ipcImpRun_getD_prefix (prev : List ImpForm) (ss : List IPCImpStep) {k : Nat}
    (hk : k < prev.length) :
    (ipcImpRun prev ss).getD k (.var 0) = prev.getD k (.var 0) := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih =>
      have hk' : k < (prev ++ [s.formula prev]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [ipcImpRun, ih (prev ++ [s.formula prev]) hk']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

/-- Append law for `ipcImpRun`. -/
theorem ipcImpRun_append (prev : List ImpForm) (s₁ s₂ : List IPCImpStep) :
    ipcImpRun prev (s₁ ++ s₂) = ipcImpRun (ipcImpRun prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, ipcImpRun, ih]

/-- Append law for `ipcImpStepsValid`. -/
theorem ipcImpStepsValid_append (Γ prev : List ImpForm) (s₁ s₂ : List IPCImpStep) :
    ipcImpStepsValid Γ prev (s₁ ++ s₂) =
      (ipcImpStepsValid Γ prev s₁ && ipcImpStepsValid Γ (ipcImpRun prev s₁) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp only [List.nil_append, ipcImpStepsValid, ipcImpRun, Bool.true_and]
  | cons s ss ih => simp only [List.cons_append, ipcImpStepsValid, ipcImpRun, ih, Bool.and_assoc]

/-- Hilbert-style `IPC_→` derivation of `goal` from `Γ`. -/
structure IPCImpFrege (Γ : List ImpForm) (goal : ImpForm) where
  steps : List IPCImpStep
  valid : ipcImpStepsValid Γ [] steps = true
  nonempty : steps ≠ []
  last_form : (ipcImpRun [] steps).getD (steps.length - 1) (.var 0) = goal

/-- Line count of an `IPCImpFrege` derivation. -/
def IPCImpFrege.lines {Γ : List ImpForm} {goal : ImpForm} (π : IPCImpFrege Γ goal) : Nat :=
  π.steps.length

/-- Total symbol size of an `IPCImpFrege` derivation. -/
def IPCImpFrege.symbolSize {Γ : List ImpForm} {goal : ImpForm} (π : IPCImpFrege Γ goal) : Nat :=
  ((ipcImpRun [] π.steps).map ImpForm.size).sum

/-- Every `IPCImpFrege` derivation satisfies `π.lines ≤ π.symbolSize`. -/
theorem IPCImpFrege.lines_le_symbolSize {Γ : List ImpForm} {goal : ImpForm}
    (π : IPCImpFrege Γ goal) : π.lines ≤ π.symbolSize := by
  have hlen : (ipcImpRun [] π.steps).length = π.steps.length := by
    rw [ipcImpRun_length, List.length_nil, Nat.zero_add]
  have hsum : ∀ xs : List ImpForm, xs.length ≤ (xs.map ImpForm.size).sum := by
    intro xs
    induction xs with
    | nil => exact Nat.le_refl 0
    | cons x xs ih =>
        have hpos := x.size_pos
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        omega
  simpa [IPCImpFrege.lines, IPCImpFrege.symbolSize, hlen] using hsum (ipcImpRun [] π.steps)

private theorem ipcImpSteps_sound_inv (M : KripkeModel) (w : M.World) (Γ : List ImpForm)
    (hΓ : ∀ α ∈ Γ, forcesImp M w α) (steps : List IPCImpStep) :
    ∀ prev : List ImpForm,
      ipcImpStepsValid Γ prev steps = true →
      (∀ i < prev.length, forcesImp M w (prev.getD i (.var 0))) →
      ∀ i < (ipcImpRun prev steps).length, forcesImp M w ((ipcImpRun prev steps).getD i (.var 0)) := by
  induction steps with
  | nil => intro prev _ hprev; exact hprev
  | cons s ss ih =>
      intro prev hv hprev
      simp only [ipcImpStepsValid, Bool.and_eq_true] at hv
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
            simp only [IPCImpStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            rcases hs with ⟨⟨hu₀, hu₁⟩, hm⟩
            dsimp only [IPCImpStep.formula]
            cases heq : prev.getD u₀ (.var 0) with
            | var _ => rw [heq] at hm; cases hm
            | imp α β =>
                rw [heq] at hm
                have hα_eq : prev.getD u₁ (.var 0) = α := of_decide_eq_true hm
                have h0 := hprev u₀ hu₀
                rw [heq] at h0
                have h1 := hprev u₁ hu₁
                rw [hα_eq] at h1
                exact h0 w (M.le_refl w) h1

/-- **Kripke Soundness of `IPCImpFrege` (`IPC_→`).** -/
theorem ipcImpFrege_sound {Γ : List ImpForm} {goal : ImpForm} (π : IPCImpFrege Γ goal)
    (M : KripkeModel) (w : M.World) (hΓ : ∀ α ∈ Γ, forcesImp M w α) :
    forcesImp M w goal := by
  have hall := ipcImpSteps_sound_inv M w Γ hΓ π.steps [] π.valid
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt : π.steps.length - 1 < (ipcImpRun [] π.steps).length := by
    rw [ipcImpRun_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos Nat.one_pos
  have hlast := hall (π.steps.length - 1) hlt
  rwa [π.last_form] at hlast

/-- **Classical Soundness of `IPCImpFrege`.** -/
theorem ipcImpFrege_classical_sound {Γ : List ImpForm} {goal : ImpForm} (π : IPCImpFrege Γ goal)
    (ρ : Nat → Bool) (hΓ : ∀ α ∈ Γ, α.eval ρ = true) : goal.eval ρ = true := by
  let w0 := KripkeModel.singletonWorld ρ
  rw [← forcesImp_singleton_iff_eval ρ w0]
  exact ipcImpFrege_sound π (KripkeModel.singleton ρ) w0
    (fun α hα => (forcesImp_singleton_iff_eval ρ w0 α).mpr (hΓ α hα))

/-- Apply propositional substitution `σ : Nat → ImpForm` to an `IPCImpAxiom`. -/
def IPCImpAxiom.subst (σ : Nat → ImpForm) : IPCImpAxiom → IPCImpAxiom
  | .k α β => .k (α.subst σ) (β.subst σ)
  | .s α β γ => .s (α.subst σ) (β.subst σ) (γ.subst σ)

/-- Substitution commutes with `IPCImpAxiom.formula`. -/
theorem IPCImpAxiom.formula_subst (σ : Nat → ImpForm) (a : IPCImpAxiom) :
    (a.subst σ).formula = a.formula.subst σ := by
  cases a <;> simp [IPCImpAxiom.subst, IPCImpAxiom.formula, ImpForm.subst]

/-- Apply propositional substitution `σ : Nat → ImpForm` to an `IPCImpStep`. -/
def IPCImpStep.subst (σ : Nat → ImpForm) : IPCImpStep → IPCImpStep
  | .hyp α => .hyp (α.subst σ)
  | .ax a => .ax (a.subst σ)
  | .mp u₀ u₁ => .mp u₀ u₁

private theorem ipcImpRun_subst_inv (σ : Nat → ImpForm) (Γ : List ImpForm) :
    ∀ (steps : List IPCImpStep) (prev prevS : List ImpForm),
      prevS.length = prev.length →
      (∀ i < prev.length, prevS.getD i (.var 0) = (prev.getD i (.var 0)).subst σ) →
      ipcImpStepsValid Γ prev steps = true →
      ipcImpStepsValid (Γ.map (ImpForm.subst σ)) prevS (steps.map (IPCImpStep.subst σ)) = true ∧
      (ipcImpRun prevS (steps.map (IPCImpStep.subst σ))).length = (ipcImpRun prev steps).length ∧
      (∀ i < (ipcImpRun prev steps).length,
        (ipcImpRun prevS (steps.map (IPCImpStep.subst σ))).getD i (.var 0) =
          ((ipcImpRun prev steps).getD i (.var 0)).subst σ) := by
  intro steps
  induction steps with
  | nil => intro prev prevS hlen hinv _; exact ⟨rfl, hlen, hinv⟩
  | cons s ss ih =>
      intro prev prevS hlen hinv hv
      simp only [ipcImpStepsValid, Bool.and_eq_true] at hv
      have hval : (s.subst σ).isValid (Γ.map (ImpForm.subst σ)) prevS = true := by
        cases s with
        | hyp α => exact decide_eq_true (List.mem_map_of_mem (of_decide_eq_true hv.1))
        | ax _ => rfl
        | mp u₀ u₁ =>
            have hs := hv.1
            simp only [IPCImpStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            rcases hs with ⟨⟨hu₀, hu₁⟩, hm⟩
            dsimp only [IPCImpStep.isValid, IPCImpStep.subst]
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨⟨hlen ▸ hu₀, hlen ▸ hu₁⟩, ?_⟩
            have h0 := hinv u₀ hu₀
            have h1 := hinv u₁ hu₁
            cases heq : prev.getD u₀ (.var 0) with
            | var _ => rw [heq] at hm; cases hm
            | imp a b =>
                rw [heq] at hm h0
                have ha : prev.getD u₁ (.var 0) = a := of_decide_eq_true hm
                rw [h0, ImpForm.subst, h1, ha]
                exact decide_eq_true rfl
      have hform : (s.subst σ).formula prevS = (s.formula prev).subst σ := by
        cases s with
        | hyp _ => rfl
        | ax a => exact a.formula_subst σ
        | mp u₀ u₁ =>
            have hs := hv.1
            simp only [IPCImpStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            have h0 := hinv u₀ hs.1.1
            cases heq : prev.getD u₀ (.var 0) with
            | var _ => rw [heq] at hs; cases hs.2
            | imp a b =>
                rw [heq] at h0
                dsimp only [IPCImpStep.subst, IPCImpStep.formula]
                rw [heq, h0]
                rfl
      have hlen1 : (prevS ++ [(s.subst σ).formula prevS]).length =
          (prev ++ [s.formula prev]).length := by simp [hlen]
      have hinv1 : ∀ i < (prev ++ [s.formula prev]).length,
          (prevS ++ [(s.subst σ).formula prevS]).getD i (.var 0) =
            ((prev ++ [s.formula prev]).getD i (.var 0)).subst σ := by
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
        ih (prev ++ [s.formula prev]) (prevS ++ [(s.subst σ).formula prevS]) hlen1 hinv1 hv.2
      exact ⟨by simp [ipcImpStepsValid, hval, hv_rest], hlen_rest, hinv_rest⟩

/-- Propositional substitution in `IPCImpFrege`, preserving exact line count. -/
def IPCImpFrege.subst (σ : Nat → ImpForm) {Γ : List ImpForm} {goal : ImpForm}
    (π : IPCImpFrege Γ goal) : IPCImpFrege (Γ.map (ImpForm.subst σ)) (goal.subst σ) :=
  let h := ipcImpRun_subst_inv σ Γ π.steps [] [] rfl
    (fun _ h => False.elim (Nat.not_lt_zero _ h)) π.valid
  { steps := π.steps.map (IPCImpStep.subst σ)
    valid := h.1
    nonempty := by intro he; apply π.nonempty; exact List.map_eq_nil_iff.mp he
    last_form := by
      have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
      have hlt : π.steps.length - 1 < (ipcImpRun [] π.steps).length := by
        rw [ipcImpRun_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos Nat.one_pos
      have hlast := h.2.2 (π.steps.length - 1) hlt
      rw [List.length_map, hlast, π.last_form] }

/-- Weakening `Γ` in `IPCImpFrege` preserves exact `steps` and `lines`. -/
def IPCImpFrege.weaken {Γ Γ' : List ImpForm} (hsub : ∀ α ∈ Γ, α ∈ Γ') {goal : ImpForm}
    (π : IPCImpFrege Γ goal) : IPCImpFrege Γ' goal where
  steps := π.steps
  valid := by
    have hinv : ∀ ss prev, ipcImpStepsValid Γ prev ss = true →
        ipcImpStepsValid Γ' prev ss = true := by
      intro ss
      induction ss with
      | nil => intro _ h; exact h
      | cons s ss ih =>
          intro prev hv
          simp only [ipcImpStepsValid, Bool.and_eq_true] at hv ⊢
          refine ⟨?_, ih _ hv.2⟩
          cases s with
          | hyp α => exact decide_eq_true (hsub α (of_decide_eq_true hv.1))
          | ax _ => exact hv.1
          | mp _ _ => exact hv.1
    exact hinv π.steps [] π.valid
  nonempty := π.nonempty
  last_form := π.last_form

/-! ## Section 5: Polynomial Simulations (`NM_→ ≡_p IPC_→` and `NM_→*`) -/

private def ipcStepToNMSteps (m : Nat) (idxMap : List Nat) : IPCImpStep → List NMStep
  | .hyp α => [.leaf α]
  | .ax (.k α β) => [.leaf α, .impI m β, .impI (m + 1) α]
  | .ax (.s α β γ) =>
      let f₁ := ImpForm.imp α (.imp β γ)
      let f₂ := ImpForm.imp α β
      [.leaf f₁, .leaf f₂, .leaf α,
       .impE m (m + 2), .impE (m + 1) (m + 2), .impE (m + 3) (m + 4),
       .impI (m + 5) α, .impI (m + 6) f₂, .impI (m + 7) f₁]
  | .mp u₀ u₁ => [.impE (idxMap.getD u₀ 0) (idxMap.getD u₁ 0)]

private def compileHilbToNMRaw (acc : List NMStep) (idxMap : List Nat) :
    List IPCImpStep → List NMStep × List Nat
  | [] => (acc, idxMap)
  | s :: ss =>
      let chunk := ipcStepToNMSteps acc.length idxMap s
      let acc' := acc ++ chunk
      compileHilbToNMRaw acc' (idxMap ++ [acc'.length - 1]) ss

private theorem ipcStepToNMSteps_nonempty (m : Nat) (idxMap : List Nat) (s : IPCImpStep) :
    0 < (ipcStepToNMSteps m idxMap s).length ∧ (ipcStepToNMSteps m idxMap s).length ≤ 9 := by
  cases s with
  | hyp _ => simp [ipcStepToNMSteps]
  | ax a => cases a <;> simp [ipcStepToNMSteps]
  | mp _ _ => simp [ipcStepToNMSteps]

private theorem nmStepsValid_cons_eq (prev : List NMNode) (s : NMStep) (ss : List NMStep) :
    nmStepsValid prev (s :: ss) = (s.isValid prev && nmStepsValid (prev ++ [s.node prev]) ss) := rfl

private theorem compileKStep_spec (acc : List NMStep) (hacc : nmStepsValid [] acc = true)
    (α β : ImpForm) :
    let m := acc.length
    let st := [NMStep.leaf α, .impI m β, .impI (m + 1) α]
    let acc' := acc ++ st
    nmStepsValid [] acc' = true ∧
    ((nmRun [] acc').getD (acc'.length - 1) (.var 0, [])).1 = .imp α (.imp β α) ∧
    ∀ θ ∈ ((nmRun [] acc').getD (acc'.length - 1) (.var 0, [])).2, False := by
  intro m st acc'
  let p0 := nmRun [] acc
  have hp0 : p0.length = m := by simp [p0, m, nmRun_length]
  let p1 := p0 ++ [NMStep.node p0 (.leaf α)]
  let p2 := p1 ++ [NMStep.node p1 (.impI m β)]
  let p3 := p2 ++ [NMStep.node p2 (.impI (m + 1) α)]
  have hp1_l : p1.length = m + 1 := by simp [p1, hp0]
  have hp2_l : p2.length = m + 2 := by simp [p2, hp1_l]
  have hn1 : p1.getD m (.var 0, []) = (α, [α]) := by
    simp [p1, List.getD_eq_getElem?_getD, hp0, NMStep.node]
  have hv1 : (NMStep.impI m β).isValid p1 = true := by
    dsimp only [NMStep.isValid]; rw [hp1_l]; exact decide_eq_true (Nat.lt_succ_self _)
  have hnd2 : NMStep.node p1 (.impI m β) = (.imp β α, [α].filter (fun θ => decide (θ ≠ β))) := by
    dsimp only [NMStep.node]; rw [hn1]
  have hn2 : p2.getD (m + 1) (.var 0, []) = (.imp β α, [α].filter (fun θ => decide (θ ≠ β))) := by
    simp only [p2, List.getD_eq_getElem?_getD, ← hp1_l, List.getElem?_concat_length, Option.getD_some, hnd2]
  have hv2 : (NMStep.impI (m + 1) α).isValid p2 = true := by
    dsimp only [NMStep.isValid]; rw [hp2_l]; exact decide_eq_true (Nat.lt_succ_self _)
  have hnd3 : NMStep.node p2 (.impI (m + 1) α) =
      (.imp α (.imp β α), ([α].filter (fun θ => decide (θ ≠ β))).filter (fun θ => decide (θ ≠ α))) := by
    dsimp only [NMStep.node]; rw [hn2]
  have hvalid : nmStepsValid [] acc' = true := by
    rw [show acc' = acc ++ st from rfl, nmStepsValid_append, hacc, Bool.true_and]
    rw [show st = [NMStep.leaf α, .impI m β, .impI (m + 1) α] from rfl]
    rw [nmStepsValid_cons_eq, show (NMStep.leaf α).isValid p0 = true from rfl, Bool.true_and]
    rw [nmStepsValid_cons_eq, show (NMStep.impI m β).isValid p1 = true from hv1, Bool.true_and]
    rw [nmStepsValid_cons_eq, show (NMStep.impI (m + 1) α).isValid p2 = true from hv2]; rfl
  have hrun : nmRun [] acc' = p3 := by
    rw [show acc' = acc ++ st from rfl, nmRun_append]; rfl
  have hidx : acc'.length - 1 = m + 2 := by simp [acc', st, m]
  have hget : (nmRun [] acc').getD (acc'.length - 1) (.var 0, []) = p3.getD (m + 2) (.var 0, []) := by
    rw [hrun, hidx]
  have hp3_last : p3.getD (m + 2) (.var 0, []) = NMStep.node p2 (.impI (m + 1) α) := by
    simp only [p3, List.getD_eq_getElem?_getD, ← hp2_l, List.getElem?_concat_length, Option.getD_some]
  refine ⟨hvalid, ?_, ?_⟩
  · rw [hget, hp3_last, hnd3]
  · intro θ hθ
    rw [hget, hp3_last, hnd3] at hθ
    have h1 := List.mem_filter.mp hθ
    have h2 := List.mem_filter.mp h1.1
    have heq := List.mem_singleton.mp h2.1
    exact (of_decide_eq_true h1.2) heq

private theorem compileSStep_spec (acc : List NMStep) (hacc : nmStepsValid [] acc = true)
    (α β γ : ImpForm) :
    let m := acc.length
    let f₁ := ImpForm.imp α (.imp β γ)
    let f₂ := ImpForm.imp α β
    let st := [NMStep.leaf f₁, .leaf f₂, .leaf α,
      .impE m (m + 2), .impE (m + 1) (m + 2), .impE (m + 3) (m + 4),
      .impI (m + 5) α, .impI (m + 6) f₂, .impI (m + 7) f₁]
    let acc' := acc ++ st
    nmStepsValid [] acc' = true ∧
    ((nmRun [] acc').getD (acc'.length - 1) (.var 0, [])).1 = .imp f₁ (.imp f₂ (.imp α γ)) ∧
    ∀ θ ∈ ((nmRun [] acc').getD (acc'.length - 1) (.var 0, [])).2, False := by
  intro m f₁ f₂ st acc'
  let p0 := nmRun [] acc
  have hp0 : p0.length = m := by simp [p0, m, nmRun_length]
  let p1 := p0 ++ [NMStep.node p0 (.leaf f₁)]
  let p2 := p1 ++ [NMStep.node p1 (.leaf f₂)]
  let p3 := p2 ++ [NMStep.node p2 (.leaf α)]
  let p4 := p3 ++ [NMStep.node p3 (.impE m (m + 2))]
  let p5 := p4 ++ [NMStep.node p4 (.impE (m + 1) (m + 2))]
  let p6 := p5 ++ [NMStep.node p5 (.impE (m + 3) (m + 4))]
  let p7 := p6 ++ [NMStep.node p6 (.impI (m + 5) α)]
  let p8 := p7 ++ [NMStep.node p7 (.impI (m + 6) f₂)]
  let p9 := p8 ++ [NMStep.node p8 (.impI (m + 7) f₁)]
  have hp1_l : p1.length = m + 1 := by simp [p1, hp0]
  have hp2_l : p2.length = m + 2 := by simp [p2, hp1_l]
  have hp3_l : p3.length = m + 3 := by simp [p3, hp2_l]
  have hp4_l : p4.length = m + 4 := by simp [p4, hp3_l]
  have hp5_l : p5.length = m + 5 := by simp [p5, hp4_l]
  have hp6_l : p6.length = m + 6 := by simp [p6, hp5_l]
  have hp7_l : p7.length = m + 7 := by simp [p7, hp6_l]
  have hp8_l : p8.length = m + 8 := by simp [p8, hp7_l]
  have hn1 : p1.getD m (.var 0, []) = (f₁, [f₁]) := by
    simp [p1, List.getD_eq_getElem?_getD, hp0, NMStep.node]
  have hn2_1 : p2.getD m (.var 0, []) = (f₁, [f₁]) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD, hn1]
  have hn2_2 : p2.getD (m + 1) (.var 0, []) = (f₂, [f₂]) := by
    simp [p2, List.getD_eq_getElem?_getD, hp1_l, NMStep.node]
  have hn3_0 : p3.getD m (.var 0, []) = (f₁, [f₁]) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD, hn2_1]
  have hn3_1 : p3.getD (m + 1) (.var 0, []) = (f₂, [f₂]) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD, hn2_2]
  have hn3_2 : p3.getD (m + 2) (.var 0, []) = (α, [α]) := by
    simp [p3, List.getD_eq_getElem?_getD, hp2_l, NMStep.node]
  have hv3 : (NMStep.impE m (m + 2)).isValid p3 = true := by
    dsimp only [NMStep.isValid]; rw [hp3_l, hn3_0, hn3_2]; simp [f₁]
  have hnd4 : NMStep.node p3 (.impE m (m + 2)) = (.imp β γ, [f₁, α]) := by
    dsimp only [NMStep.node]; rw [hn3_0, hn3_2]; rfl
  have hn4_1 : p4.getD (m + 1) (.var 0, []) = (f₂, [f₂]) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD, hn3_1]
  have hn4_2 : p4.getD (m + 2) (.var 0, []) = (α, [α]) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD, hn3_2]
  have hn4_3 : p4.getD (m + 3) (.var 0, []) = (.imp β γ, [f₁, α]) := by
    simp only [p4, List.getD_eq_getElem?_getD, ← hp3_l, List.getElem?_concat_length, Option.getD_some, hnd4]
  have hv4 : (NMStep.impE (m + 1) (m + 2)).isValid p4 = true := by
    dsimp only [NMStep.isValid]; rw [hp4_l, hn4_1, hn4_2]; simp [f₂]
  have hnd5 : NMStep.node p4 (.impE (m + 1) (m + 2)) = (β, [f₂, α]) := by
    dsimp only [NMStep.node]; rw [hn4_1, hn4_2]; rfl
  have hn5_3 : p5.getD (m + 3) (.var 0, []) = (.imp β γ, [f₁, α]) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD, hn4_3]
  have hn5_4 : p5.getD (m + 4) (.var 0, []) = (β, [f₂, α]) := by
    simp only [p5, List.getD_eq_getElem?_getD, ← hp4_l, List.getElem?_concat_length, Option.getD_some, hnd5]
  have hv5 : (NMStep.impE (m + 3) (m + 4)).isValid p5 = true := by
    dsimp only [NMStep.isValid]; rw [hp5_l, hn5_3, hn5_4]; simp
  have hnd6 : NMStep.node p5 (.impE (m + 3) (m + 4)) = (γ, [f₁, α, f₂, α]) := by
    dsimp only [NMStep.node]; rw [hn5_3, hn5_4]; rfl
  have hn6_5 : p6.getD (m + 5) (.var 0, []) = (γ, [f₁, α, f₂, α]) := by
    simp only [p6, List.getD_eq_getElem?_getD, ← hp5_l, List.getElem?_concat_length, Option.getD_some, hnd6]
  have hv6 : (NMStep.impI (m + 5) α).isValid p6 = true := by
    dsimp only [NMStep.isValid]; rw [hp6_l]; simp
  have hnd7 : NMStep.node p6 (.impI (m + 5) α) =
      (.imp α γ, ([f₁, α, f₂, α]).filter (fun θ => decide (θ ≠ α))) := by
    dsimp only [NMStep.node]; rw [hn6_5]
  have hn7_6 : p7.getD (m + 6) (.var 0, []) =
      (.imp α γ, ([f₁, α, f₂, α]).filter (fun θ => decide (θ ≠ α))) := by
    simp only [p7, List.getD_eq_getElem?_getD, ← hp6_l, List.getElem?_concat_length, Option.getD_some, hnd7]
  have hv7 : (NMStep.impI (m + 6) f₂).isValid p7 = true := by
    dsimp only [NMStep.isValid]; rw [hp7_l]; simp
  have hnd8 : NMStep.node p7 (.impI (m + 6) f₂) =
      (.imp f₂ (.imp α γ),
        (([f₁, α, f₂, α]).filter (fun θ => decide (θ ≠ α))).filter (fun θ => decide (θ ≠ f₂))) := by
    dsimp only [NMStep.node]; rw [hn7_6]
  have hn8_7 : p8.getD (m + 7) (.var 0, []) =
      (.imp f₂ (.imp α γ),
        (([f₁, α, f₂, α]).filter (fun θ => decide (θ ≠ α))).filter (fun θ => decide (θ ≠ f₂))) := by
    simp only [p8, List.getD_eq_getElem?_getD, ← hp7_l, List.getElem?_concat_length, Option.getD_some, hnd8]
  have hv8 : (NMStep.impI (m + 7) f₁).isValid p8 = true := by
    dsimp only [NMStep.isValid]; rw [hp8_l]; simp
  have hnd9 : NMStep.node p8 (.impI (m + 7) f₁) =
      (.imp f₁ (.imp f₂ (.imp α γ)),
        ((([f₁, α, f₂, α]).filter (fun θ => decide (θ ≠ α))).filter
          (fun θ => decide (θ ≠ f₂))).filter (fun θ => decide (θ ≠ f₁))) := by
    dsimp only [NMStep.node]; rw [hn8_7]
  have hvalid : nmStepsValid [] acc' = true := by
    rw [show acc' = acc ++ st from rfl, nmStepsValid_append, hacc, Bool.true_and]
    rw [show st = [NMStep.leaf f₁, .leaf f₂, .leaf α,
      .impE m (m + 2), .impE (m + 1) (m + 2), .impE (m + 3) (m + 4),
      .impI (m + 5) α, .impI (m + 6) f₂, .impI (m + 7) f₁] from rfl]
    rw [nmStepsValid_cons_eq, show (NMStep.leaf f₁).isValid p0 = true from rfl, Bool.true_and]
    rw [nmStepsValid_cons_eq, show (NMStep.leaf f₂).isValid p1 = true from rfl, Bool.true_and]
    rw [nmStepsValid_cons_eq, show (NMStep.leaf α).isValid p2 = true from rfl, Bool.true_and]
    rw [nmStepsValid_cons_eq, show (NMStep.impE m (m + 2)).isValid p3 = true from hv3, Bool.true_and]
    rw [nmStepsValid_cons_eq, show (NMStep.impE (m + 1) (m + 2)).isValid p4 = true from hv4, Bool.true_and]
    rw [nmStepsValid_cons_eq, show (NMStep.impE (m + 3) (m + 4)).isValid p5 = true from hv5, Bool.true_and]
    rw [nmStepsValid_cons_eq, show (NMStep.impI (m + 5) α).isValid p6 = true from hv6, Bool.true_and]
    rw [nmStepsValid_cons_eq, show (NMStep.impI (m + 6) f₂).isValid p7 = true from hv7, Bool.true_and]
    rw [nmStepsValid_cons_eq, show (NMStep.impI (m + 7) f₁).isValid p8 = true from hv8]; rfl
  have hrun : nmRun [] acc' = p9 := by
    rw [show acc' = acc ++ st from rfl, nmRun_append]; rfl
  have hidx : acc'.length - 1 = m + 8 := by simp [acc', st, m]
  have hget : (nmRun [] acc').getD (acc'.length - 1) (.var 0, []) = p9.getD (m + 8) (.var 0, []) := by
    rw [hrun, hidx]
  have hp9_last : p9.getD (m + 8) (.var 0, []) = NMStep.node p8 (.impI (m + 7) f₁) := by
    simp only [p9, List.getD_eq_getElem?_getD, ← hp8_l, List.getElem?_concat_length, Option.getD_some]
  refine ⟨hvalid, ?_, ?_⟩
  · rw [hget, hp9_last, hnd9]
  · intro θ hθ
    rw [hget, hp9_last, hnd9] at hθ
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

private theorem compileHilbToNMRaw_spec (Γ : List ImpForm) :
    ∀ (steps : List IPCImpStep) (prev : List ImpForm) (acc : List NMStep) (idxMap : List Nat),
      ipcImpStepsValid Γ prev steps = true →
      nmStepsValid [] acc = true →
      idxMap.length = prev.length →
      (∀ i < prev.length,
        idxMap.getD i 0 < acc.length ∧
        ((nmRun [] acc).getD (idxMap.getD i 0) (.var 0, [])).1 = prev.getD i (.var 0) ∧
        ∀ θ ∈ ((nmRun [] acc).getD (idxMap.getD i 0) (.var 0, [])).2, θ ∈ Γ) →
      let res := compileHilbToNMRaw acc idxMap steps
      res.1.length ≤ acc.length + 9 * steps.length ∧
      (acc ≠ [] → res.1 ≠ []) ∧
      (steps ≠ [] → res.1 ≠ []) ∧
      nmStepsValid [] res.1 = true ∧
      res.2.length = prev.length + steps.length ∧
      (steps ≠ [] → res.2.getD (prev.length + steps.length - 1) 0 = res.1.length - 1) ∧
      (∀ i < prev.length + steps.length,
        res.2.getD i 0 < res.1.length ∧
        ((nmRun [] res.1).getD (res.2.getD i 0) (.var 0, [])).1 =
          (ipcImpRun prev steps).getD i (.var 0) ∧
        ∀ θ ∈ ((nmRun [] res.1).getD (res.2.getD i 0) (.var 0, [])).2, θ ∈ Γ)
  | [], prev, acc, idxMap, _, hacc, hlen, hinv => by
      dsimp only [compileHilbToNMRaw, ipcImpRun]
      refine ⟨by omega, fun h => h, fun h => False.elim (h rfl), hacc, hlen,
        fun h => False.elim (h rfl), fun i hi => hinv i (by simpa using hi)⟩
  | s :: ss, prev, acc, idxMap, hv, hacc, hlen, hinv => by
      rw [ipcImpStepsValid, Bool.and_eq_true] at hv
      let chunk := ipcStepToNMSteps acc.length idxMap s
      let acc' := acc ++ chunk
      let idxMap' := idxMap ++ [acc'.length - 1]
      have hchunk_b := ipcStepToNMSteps_nonempty acc.length idxMap s
      have hlen_acc : (nmRun [] acc).length = acc.length := by simp [nmRun_length]
      have hstep :
          nmStepsValid [] acc' = true ∧
          ((nmRun [] acc').getD (acc'.length - 1) (.var 0, [])).1 = s.formula prev ∧
          ∀ θ ∈ ((nmRun [] acc').getD (acc'.length - 1) (.var 0, [])).2, θ ∈ Γ := by
        cases s with
        | hyp α =>
            have hα : α ∈ Γ := of_decide_eq_true hv.1
            have h1 : nmStepsValid [] (acc ++ [.leaf α]) = true := by
              rw [nmStepsValid_append, hacc]; rfl
            have hlast : (nmRun [] (acc ++ [.leaf α])).getD acc.length (.var 0, []) = (α, [α]) := by
              rw [nmRun_append, List.getD_eq_getElem?_getD, ← hlen_acc]
              simp [nmRun, NMStep.node]
            have hlen1 : (acc ++ [NMStep.leaf α]).length - 1 = acc.length := by simp
            refine ⟨h1, ?_, ?_⟩
            · dsimp only [acc', chunk, ipcStepToNMSteps, IPCImpStep.formula]
              rw [hlen1, hlast]
            · intro θ hθ
              dsimp only [acc', chunk, ipcStepToNMSteps] at hθ
              rw [hlen1, hlast] at hθ
              exact (List.mem_singleton.mp hθ) ▸ hα
        | ax a =>
            cases a with
            | k α β =>
                have hk := compileKStep_spec acc hacc α β
                exact ⟨hk.1, hk.2.1, fun θ hθ => False.elim (hk.2.2 θ hθ)⟩
            | s α β γ =>
                have hs := compileSStep_spec acc hacc α β γ
                exact ⟨hs.1, hs.2.1, fun θ hθ => False.elim (hs.2.2 θ hθ)⟩
        | mp u₀ u₁ =>
            have hs := hv.1
            simp only [IPCImpStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            rcases hs with ⟨⟨hu₀, hu₁⟩, hm⟩
            have h0 := hinv u₀ hu₀
            have h1 := hinv u₁ hu₁
            set j₀ := idxMap.getD u₀ 0
            set j₁ := idxMap.getD u₁ 0
            have hvalStep : (NMStep.impE j₀ j₁).isValid (nmRun [] acc) = true := by
              simp only [NMStep.isValid, hlen_acc, Bool.and_eq_true, decide_eq_true_eq]
              refine ⟨⟨h0.1, h1.1⟩, ?_⟩
              cases heq : prev.getD u₀ (.var 0) with
              | var _ => rw [heq] at hm; cases hm
              | imp a b =>
                  rw [heq] at hm
                  have h0f : ((nmRun [] acc).getD j₀ (.var 0, [])).1 = .imp a b := h0.2.1.trans heq
                  have h1f : ((nmRun [] acc).getD j₁ (.var 0, [])).1 = a :=
                    h1.2.1.trans (of_decide_eq_true hm)
                  rw [h0f, h1f]
                  exact decide_eq_true rfl
            have hvalid_all : nmStepsValid [] (acc ++ [.impE j₀ j₁]) = true := by
              rw [nmStepsValid_append, hacc]; simpa [nmStepsValid, Bool.and_true] using hvalStep
            have hlast_node : (nmRun [] (acc ++ [.impE j₀ j₁])).getD acc.length (.var 0, []) =
                (NMStep.impE j₀ j₁).node (nmRun [] acc) := by
              rw [nmRun_append, List.getD_eq_getElem?_getD, ← hlen_acc]
              simp [nmRun]
            have hlen1 : (acc ++ [NMStep.impE j₀ j₁]).length - 1 = acc.length := by simp
            refine ⟨hvalid_all, ?_, ?_⟩
            · dsimp only [acc', chunk, ipcStepToNMSteps, IPCImpStep.formula]
              rw [hlen1, hlast_node]
              cases heq : prev.getD u₀ (.var 0) with
              | var _ => rw [heq] at hm; cases hm
              | imp a b =>
                  have h0f : ((nmRun [] acc).getD j₀ (.var 0, [])).1 = .imp a b := h0.2.1.trans heq
                  dsimp only [NMStep.node]; rw [h0f]
            · intro θ hθ
              dsimp only [acc', chunk, ipcStepToNMSteps] at hθ
              rw [hlen1, hlast_node] at hθ
              cases heq : prev.getD u₀ (.var 0) with
              | var _ => rw [heq] at hm; cases hm
              | imp a b =>
                  have h0f : ((nmRun [] acc).getD j₀ (.var 0, [])).1 = .imp a b := h0.2.1.trans heq
                  dsimp only [NMStep.node] at hθ; rw [h0f] at hθ
                  rcases List.mem_append.mp hθ with hL | hR
                  · exact h0.2.2 θ hL
                  · exact h1.2.2 θ hR
      rcases hstep with ⟨hacc', hform', hhyps'⟩
      have hlen' : idxMap'.length = (prev ++ [s.formula prev]).length := by
        simp [idxMap', hlen]
      have hacc'_len : (nmRun [] acc').length = acc'.length := by simp [nmRun_length]
      have hacc'_lt : acc.length < acc'.length := by
        simp [acc', chunk]; omega
      have hinv' : ∀ i < (prev ++ [s.formula prev]).length,
          idxMap'.getD i 0 < acc'.length ∧
          ((nmRun [] acc').getD (idxMap'.getD i 0) (.var 0, [])).1 =
            (prev ++ [s.formula prev]).getD i (.var 0) ∧
          ∀ θ ∈ ((nmRun [] acc').getD (idxMap'.getD i 0) (.var 0, [])).2, θ ∈ Γ := by
        intro i hi
        rw [List.length_append, List.length_singleton] at hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · have hidx_eq : idxMap'.getD i 0 = idxMap.getD i 0 := by
            simp only [idxMap', List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen ▸ hlt)]
          have h0 := hinv i hlt
          have hpref : (nmRun [] acc').getD (idxMap.getD i 0) (.var 0, []) =
              (nmRun [] acc).getD (idxMap.getD i 0) (.var 0, []) := by
            dsimp only [acc']
            rw [nmRun_append, nmRun_getD_prefix _ _ (hlen_acc ▸ h0.1)]
          have hprev_eq : (prev ++ [s.formula prev]).getD i (.var 0) = prev.getD i (.var 0) := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          rw [hidx_eq, hpref, hprev_eq]
          exact ⟨by omega, h0.2.1, h0.2.2⟩
        · have hidx_eq : idxMap'.getD prev.length 0 = acc'.length - 1 := by
            simp only [idxMap', List.getD_eq_getElem?_getD, ← hlen,
              List.getElem?_concat_length, Option.getD_some]
          have hprev_eq : (prev ++ [s.formula prev]).getD prev.length (.var 0) = s.formula prev := by
            simp [List.getD_eq_getElem?_getD]
          rw [hidx_eq, hprev_eq]
          exact ⟨by omega, hform', hhyps'⟩
      have ih := compileHilbToNMRaw_spec Γ ss (prev ++ [s.formula prev]) acc' idxMap'
        hv.2 hacc' hlen' hinv'
      dsimp only [compileHilbToNMRaw]
      change (compileHilbToNMRaw acc' idxMap' ss).1.length ≤ acc'.length + 9 * ss.length ∧
        (acc' ≠ [] → (compileHilbToNMRaw acc' idxMap' ss).1 ≠ []) ∧
        (ss ≠ [] → (compileHilbToNMRaw acc' idxMap' ss).1 ≠ []) ∧
        nmStepsValid [] (compileHilbToNMRaw acc' idxMap' ss).1 = true ∧
        (compileHilbToNMRaw acc' idxMap' ss).2.length =
          (prev ++ [s.formula prev]).length + ss.length ∧
        (ss ≠ [] → (compileHilbToNMRaw acc' idxMap' ss).2.getD
          ((prev ++ [s.formula prev]).length + ss.length - 1) 0 =
            (compileHilbToNMRaw acc' idxMap' ss).1.length - 1) ∧
        (∀ i < (prev ++ [s.formula prev]).length + ss.length,
          (compileHilbToNMRaw acc' idxMap' ss).2.getD i 0 <
            (compileHilbToNMRaw acc' idxMap' ss).1.length ∧
          ((nmRun [] (compileHilbToNMRaw acc' idxMap' ss).1).getD
            ((compileHilbToNMRaw acc' idxMap' ss).2.getD i 0) (.var 0, [])).1 =
              (ipcImpRun (prev ++ [s.formula prev]) ss).getD i (.var 0) ∧
          ∀ θ ∈ ((nmRun [] (compileHilbToNMRaw acc' idxMap' ss).1).getD
            ((compileHilbToNMRaw acc' idxMap' ss).2.getD i 0) (.var 0, [])).2, θ ∈ Γ) at ih
      rcases ih with ⟨hlen_ss, hne_acc', hne_ss, hv_ss, hlen_map, hlast_map, hinv_ss⟩
      have hacc'_ne : acc' ≠ [] := by
        intro heq; rw [heq] at hacc'_lt; simp at hacc'_lt
      refine ⟨?_, fun _ => hne_acc' hacc'_ne, fun _ => hne_acc' hacc'_ne, hv_ss, ?_, ?_, ?_⟩
      · have hstep_len : acc'.length ≤ acc.length + 9 := by
          dsimp only [acc', chunk]
          rw [List.length_append]
          exact Nat.add_le_add_left hchunk_b.2 _
        change (compileHilbToNMRaw acc' idxMap' ss).1.length ≤ acc.length + 9 * (ss.length + 1)
        omega
      · change (compileHilbToNMRaw acc' idxMap' ss).2.length = prev.length + (ss.length + 1)
        rw [hlen_map, List.length_append, List.length_singleton]
        omega
      · intro _
        by_cases hnil : ss = []
        · subst hnil
          dsimp only [compileHilbToNMRaw]
          rw [List.length_cons, List.length_nil, Nat.add_zero, Nat.add_succ_sub_one, Nat.add_zero]
          rw [List.getD_eq_getElem?_getD, ← hlen, List.getElem?_concat_length, Option.getD_some]
        · have hsub := hlast_map hnil
          change (compileHilbToNMRaw acc' idxMap' ss).2.getD (prev.length + (ss.length + 1) - 1) 0 =
            (compileHilbToNMRaw acc' idxMap' ss).1.length - 1
          rw [List.length_append, List.length_singleton] at hsub
          rwa [show prev.length + (ss.length + 1) - 1 = prev.length + 1 + ss.length - 1 by omega]
      · intro i hi
        have hi' : i < (prev ++ [s.formula prev]).length + ss.length := by
          rw [List.length_append, List.length_singleton]
          rw [List.length_cons] at hi
          omega
        exact hinv_ss i hi'

/-- **Polynomial Simulation (`IPC_→ ≤_p NM_→`):**
every Hilbert-style `IPCImpFrege Γ goal` derivation translates into an `NMImpDAG Γ goal`
derivation with at most `9 * π.lines` lines. -/
def ipcImpFrege_to_nmImpDAG {Γ : List ImpForm} {goal : ImpForm} (π : IPCImpFrege Γ goal) :
    NMImpDAG Γ goal :=
  let res := compileHilbToNMRaw [] [] π.steps
  have hspec := compileHilbToNMRaw_spec Γ π.steps [] [] [] π.valid rfl rfl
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

/-- Linear line-count bound for `ipcImpFrege_to_nmImpDAG`: `lines ≤ 9 * π.lines`. -/
theorem ipcImpFrege_to_nmImpDAG_lines_le {Γ : List ImpForm} {goal : ImpForm}
    (π : IPCImpFrege Γ goal) :
    (ipcImpFrege_to_nmImpDAG π).lines ≤ 9 * π.lines := by
  have hspec := compileHilbToNMRaw_spec Γ π.steps [] [] [] π.valid rfl rfl
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
  simpa [ipcImpFrege_to_nmImpDAG, NMImpDAG.lines, IPCImpFrege.lines] using hspec.1

private def ipcStepToNMTree {Γ : List ImpForm} (Δ : List ImpForm) (prev : List ImpForm)
    (s : IPCImpStep) (hs : s.isValid Γ prev = true)
    (hΓ : ∀ α ∈ Γ, α ∈ Δ) (hprev : ∀ i < prev.length, prev.getD i (.var 0) ∈ Δ) :
    { d : NMImpTree Δ (s.formula prev) // d.lines ≤ 10 } :=
  match s with
  | .hyp α =>
      ⟨.hyp Δ α (hΓ α (of_decide_eq_true hs)), by simp [NMImpTree.lines]⟩
  | .ax (.k α β) =>
      ⟨.impI α (.impI β (.hyp (β :: α :: Δ) α (List.mem_cons_of_mem _ List.mem_cons_self))),
        by simp [NMImpTree.lines]⟩
  | .ax (.s α β γ) =>
      let f₁ := ImpForm.imp α (.imp β γ)
      let f₂ := ImpForm.imp α β
      let Δ' := α :: f₂ :: f₁ :: Δ
      let h1 : f₁ ∈ Δ' := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      let h2 : f₂ ∈ Δ' := List.mem_cons_of_mem _ List.mem_cons_self
      let h3 : α ∈ Δ' := List.mem_cons_self
      let d1 : NMImpTree Δ' (.imp β γ) := .impE (.hyp Δ' f₁ h1) (.hyp Δ' α h3)
      let d2 : NMImpTree Δ' β := .impE (.hyp Δ' f₂ h2) (.hyp Δ' α h3)
      let d3 : NMImpTree Δ' γ := .impE d1 d2
      ⟨.impI f₁ (.impI f₂ (.impI α d3)), by show 10 ≤ 10; exact Nat.le_refl 10⟩
  | .mp u₀ u₁ => by
      have hs' := hs
      simp only [IPCImpStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs'
      have hu₀ := hs'.1.1
      have hu₁ := hs'.1.2
      have h0mem : prev.getD u₀ (.var 0) ∈ Δ := hprev u₀ hu₀
      have h1mem : prev.getD u₁ (.var 0) ∈ Δ := hprev u₁ hu₁
      dsimp only [IPCImpStep.formula]
      cases heq : prev.getD u₀ (.var 0) with
      | var _ => rw [heq] at hs'; cases hs'.2
      | imp α β =>
          rw [heq] at hs' h0mem
          have hα : prev.getD u₁ (.var 0) = α := of_decide_eq_true hs'.2
          rw [hα] at h1mem
          exact ⟨.impE (.hyp Δ (.imp α β) h0mem) (.hyp Δ α h1mem), by simp [NMImpTree.lines]⟩

private def NMImpTree.castGoal {Γ : List ImpForm} {a b : ImpForm} (h : a = b)
    (d : NMImpTree Γ a) : NMImpTree Γ b := h ▸ d

private theorem NMImpTree.lines_castGoal {Γ : List ImpForm} {a b : ImpForm} (h : a = b)
    (d : NMImpTree Γ a) : (d.castGoal h).lines = d.lines := by
  subst h; rfl

private def compileHilbToNMTree {Γ : List ImpForm} :
    (steps : List IPCImpStep) → (prev : List ImpForm) →
    (hv : ipcImpStepsValid Γ prev steps = true) → (hne : steps ≠ []) →
    (Δ : List ImpForm) → (hΓ : ∀ α ∈ Γ, α ∈ Δ) →
    (hprev : ∀ i < prev.length, prev.getD i (.var 0) ∈ Δ) →
    { d : NMImpTree Δ ((ipcImpRun prev steps).getD (prev.length + steps.length - 1) (.var 0)) //
      d.lines ≤ 12 * steps.length }
  | [], _, _, hne, _, _, _ => False.elim (hne rfl)
  | [s], prev, hv, _, Δ, hΓ, hprev => by
      rw [ipcImpStepsValid, Bool.and_eq_true] at hv
      have ds := ipcStepToNMTree Δ prev s hv.1 hΓ hprev
      have hgoal : s.formula prev = (ipcImpRun prev [s]).getD (prev.length + [s].length - 1) (.var 0) := by
        simp [ipcImpRun, List.getD_eq_getElem?_getD]
      have hlen1 := ds.2
      exact ⟨ds.1.castGoal hgoal, by
        rw [NMImpTree.lines_castGoal, List.length_singleton, Nat.mul_one]; exact Nat.le_trans hlen1 (by omega)⟩
  | s :: s' :: ss, prev, hv, _, Δ, hΓ, hprev => by
      rw [ipcImpStepsValid, Bool.and_eq_true] at hv
      have ds := ipcStepToNMTree Δ prev s hv.1 hΓ hprev
      let φ := s.formula prev
      have hΓ' : ∀ α ∈ Γ, α ∈ φ :: Δ := fun α h => List.mem_cons_of_mem _ (hΓ α h)
      have hprev' : ∀ i < (prev ++ [φ]).length, (prev ++ [φ]).getD i (.var 0) ∈ φ :: Δ := by
        intro i hi
        rw [List.length_append, List.length_singleton] at hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
          exact List.mem_cons_of_mem _ (hprev i hlt)
        · rw [List.getD_eq_getElem?_getD, List.getElem?_concat_length, Option.getD_some]
          exact List.mem_cons_self
      have rest := compileHilbToNMTree (s' :: ss) (prev ++ [φ]) hv.2 (List.cons_ne_nil _ _)
        (φ :: Δ) hΓ' hprev'
      have hgoal_eq : (ipcImpRun (prev ++ [φ]) (s' :: ss)).getD
          ((prev ++ [φ]).length + (s' :: ss).length - 1) (.var 0) =
          (ipcImpRun prev (s :: s' :: ss)).getD
            (prev.length + (s :: s' :: ss).length - 1) (.var 0) := by
        have hrun : ipcImpRun prev (s :: s' :: ss) = ipcImpRun (prev ++ [φ]) (s' :: ss) := rfl
        have hidx : prev.length + (s :: s' :: ss).length - 1 =
            (prev ++ [φ]).length + (s' :: ss).length - 1 := by
          rw [List.length_append, List.length_singleton, List.length_cons]
          omega
        rw [hrun, hidx]
      let rest' := rest.1.castGoal hgoal_eq
      refine ⟨.impE (.impI φ rest') ds.1, ?_⟩
      have h1 : ds.1.lines ≤ 10 := ds.2
      have h2 : rest'.lines = rest.1.lines := NMImpTree.lines_castGoal hgoal_eq rest.1
      have h3 : rest.1.lines ≤ 12 * (s' :: ss).length := rest.2
      change (rest'.lines + 1) + ds.1.lines + 1 ≤ 12 * ((s' :: ss).length + 1)
      omega

private def ipcImpFrege_to_nmImpTree_with_bound {Γ : List ImpForm} {goal : ImpForm}
    (π : IPCImpFrege Γ goal) :
    { d : NMImpTree Γ goal // d.lines ≤ 12 * π.lines } :=
  let r := compileHilbToNMTree π.steps [] π.valid π.nonempty Γ (fun _ h => h)
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
  have hgoal : (ipcImpRun [] π.steps).getD ([].length + π.steps.length - 1) (.var 0) = goal := by
    rw [List.length_nil, Nat.zero_add]; exact π.last_form
  ⟨r.1.castGoal hgoal, by rw [NMImpTree.lines_castGoal]; exact r.2⟩

/-- **Polynomial Simulation (`IPC_→ ≤_p NM_→*`):**
every Hilbert-style `IPCImpFrege Γ goal` derivation translates into a **tree-like**
`NMImpTree Γ goal` derivation with at most `12 * π.lines` lines. -/
def ipcImpFrege_to_nmImpTree {Γ : List ImpForm} {goal : ImpForm} (π : IPCImpFrege Γ goal) :
    NMImpTree Γ goal :=
  (ipcImpFrege_to_nmImpTree_with_bound π).1

/-- Linear line-count bound for `ipcImpFrege_to_nmImpTree`: `lines ≤ 12 * π.lines`. -/
theorem ipcImpFrege_to_nmImpTree_lines_le {Γ : List ImpForm} {goal : ImpForm}
    (π : IPCImpFrege Γ goal) :
    (ipcImpFrege_to_nmImpTree π).lines ≤ 12 * π.lines :=
  (ipcImpFrege_to_nmImpTree_with_bound π).2

/-! ### `NM_→ ≤_p IPC_→`: Simulating `NMImpDAG` inside `IPCImpFrege` -/

/-- Nested implication `Δ[0] → Δ[1] → ... → γ`. -/
def impChain (Δ : List ImpForm) (γ : ImpForm) : ImpForm :=
  Δ.foldr ImpForm.imp γ

/-- Base case of `impChain` on empty context. -/
@[simp]
theorem impChain_nil (γ : ImpForm) : impChain [] γ = γ := rfl

/-- Cons unfolding of `impChain`. -/
@[simp]
theorem impChain_cons (a : ImpForm) (Δ : List ImpForm) (γ : ImpForm) :
    impChain (a :: Δ) γ = .imp a (impChain Δ γ) := rfl

/-- Associativity of `impChain` across list append. -/
theorem impChain_append (Δ₁ Δ₂ : List ImpForm) (γ : ImpForm) :
    impChain (Δ₁ ++ Δ₂) γ = impChain Δ₁ (impChain Δ₂ γ) := by
  induction Δ₁ with
  | nil => rfl
  | cons a ds ih => simp only [List.cons_append, impChain_cons, ih]

/-- Order-preserving deduplication of `List ImpForm`. -/
def dedupImp : List ImpForm → List ImpForm
  | [] => []
  | x :: xs => if x ∈ xs then dedupImp xs else x :: dedupImp xs

/-- Membership equivalence for `dedupImp`. -/
theorem dedupImp_mem {x : ImpForm} : ∀ {xs : List ImpForm}, x ∈ dedupImp xs ↔ x ∈ xs
  | [] => Iff.rfl
  | y :: ys => by
      dsimp only [dedupImp]
      by_cases hy : y ∈ ys
      · simp only [hy, ↓reduceIte, dedupImp_mem]
        constructor
        · intro h; exact List.mem_cons_of_mem _ h
        · intro h
          rcases List.mem_cons.mp h with rfl | hrest
          · exact hy
          · exact hrest
      · simp only [hy, ↓reduceIte, List.mem_cons, dedupImp_mem]

/-- Deduplicated lists have no duplicate formulas (`Nodup`). -/
theorem dedupImp_nodup : ∀ xs : List ImpForm, (dedupImp xs).Nodup
  | [] => List.nodup_nil
  | y :: ys => by
      dsimp only [dedupImp]
      by_cases hy : y ∈ ys
      · simp only [hy, ↓reduceIte]; exact dedupImp_nodup ys
      · simp only [hy, ↓reduceIte]
        refine List.nodup_cons.mpr ⟨?_, dedupImp_nodup ys⟩
        intro hm; exact hy (dedupImp_mem.mp hm)

private theorem length_le_of_nodup_sub {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
      have hnd' := List.nodup_cons.mp hnd
      have hx_ys : x ∈ ys := hsub x List.mem_cons_self
      have hlen_erase : (ys.erase x).length + 1 = ys.length := by
        have he := List.length_erase_of_mem hx_ys
        have hpos : 0 < ys.length := List.length_pos_of_mem hx_ys
        omega
      have hsub' : ∀ z ∈ xs, z ∈ ys.erase x := by
        intro z hz
        have hne : z ≠ x := fun h => hnd'.1 (h ▸ hz)
        exact (List.mem_erase_of_ne hne).mpr (hsub z (List.mem_cons_of_mem _ hz))
      have ih := length_le_of_nodup_sub xs (ys.erase x) hnd'.2 hsub'
      simp only [List.length_cons]
      omega

private theorem ipcImpStepsValid_cons_eq (Γ : List ImpForm) (prev : List ImpForm)
    (s : IPCImpStep) (ss : List IPCImpStep) :
    ipcImpStepsValid Γ prev (s :: ss) =
      (s.isValid Γ prev && ipcImpStepsValid Γ (prev ++ [s.formula prev]) ss) := rfl

private def emitIdSteps (m : Nat) (α : ImpForm) : List IPCImpStep :=
  [ .ax (.s α (.imp α α) α),
    .ax (.k α (.imp α α)),
    .mp m (m + 1),
    .ax (.k α α),
    .mp (m + 2) (m + 3) ]

private theorem emitIdSteps_spec (Γ : List ImpForm) (acc : List IPCImpStep)
    (hacc : ipcImpStepsValid Γ [] acc = true) (α : ImpForm) :
    let m := acc.length
    let st := emitIdSteps m α
    let acc' := acc ++ st
    st.length = 5 ∧
    ipcImpStepsValid Γ [] acc' = true ∧
    (ipcImpRun [] acc').getD (acc'.length - 1) (.var 0) = .imp α α := by
  intro m st acc'
  let p0 := ipcImpRun [] acc
  have hp0 : p0.length = m := by simp [p0, m, ipcImpRun_length]
  let fS := IPCImpAxiom.s α (.imp α α) α
  let fK1 := IPCImpAxiom.k α (.imp α α)
  let fK2 := IPCImpAxiom.k α α
  let p1 := p0 ++ [fS.formula]
  let p2 := p1 ++ [fK1.formula]
  let p3 := p2 ++ [(IPCImpStep.mp m (m + 1)).formula p2]
  let p4 := p3 ++ [fK2.formula]
  let p5 := p4 ++ [(IPCImpStep.mp (m + 2) (m + 3)).formula p4]
  have hp1_l : p1.length = m + 1 := by simp [p1, hp0]
  have hp2_l : p2.length = m + 2 := by simp [p2, hp1_l]
  have hp3_l : p3.length = m + 3 := by simp [p3, hp2_l]
  have hp4_l : p4.length = m + 4 := by simp [p4, hp3_l]
  have hn0 : p2.getD m (.var 0) = fS.formula := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hp1_l ▸ Nat.lt_succ_self _),
      ← List.getD_eq_getElem?_getD]
    simp [p1, List.getD_eq_getElem?_getD, hp0]
  have hn1 : p2.getD (m + 1) (.var 0) = fK1.formula := by
    simp [p2, List.getD_eq_getElem?_getD, hp1_l]
  have hv2 : (IPCImpStep.mp m (m + 1)).isValid Γ p2 = true := by
    dsimp only [IPCImpStep.isValid]; rw [hp2_l, hn0, hn1]; simp [fS, fK1, IPCImpAxiom.formula]
  have hnd3 : (IPCImpStep.mp m (m + 1)).formula p2 = .imp (.imp α (.imp α α)) (.imp α α) := by
    dsimp only [IPCImpStep.formula]; rw [hn0]; rfl
  have hn2 : p4.getD (m + 2) (.var 0) = .imp (.imp α (.imp α α)) (.imp α α) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hp3_l ▸ Nat.lt_succ_self _),
      ← List.getD_eq_getElem?_getD]
    simp only [p3, List.getD_eq_getElem?_getD, ← hp2_l, List.getElem?_concat_length,
      Option.getD_some, hnd3]
  have hn3 : p4.getD (m + 3) (.var 0) = fK2.formula := by
    simp [p4, List.getD_eq_getElem?_getD, hp3_l]
  have hv4 : (IPCImpStep.mp (m + 2) (m + 3)).isValid Γ p4 = true := by
    dsimp only [IPCImpStep.isValid]; rw [hp4_l, hn2, hn3]; simp [fK2, IPCImpAxiom.formula]
  have hnd5 : (IPCImpStep.mp (m + 2) (m + 3)).formula p4 = .imp α α := by
    dsimp only [IPCImpStep.formula]; rw [hn2]
  refine ⟨rfl, ?_, ?_⟩
  · rw [show acc' = acc ++ st from rfl, ipcImpStepsValid_append, hacc, Bool.true_and]
    rw [show st = [.ax fS, .ax fK1, .mp m (m + 1), .ax fK2, .mp (m + 2) (m + 3)] from rfl]
    rw [ipcImpStepsValid_cons_eq]; dsimp only [IPCImpStep.isValid]; rw [Bool.true_and]
    rw [ipcImpStepsValid_cons_eq]; dsimp only [IPCImpStep.isValid]; rw [Bool.true_and]
    change ((IPCImpStep.mp m (m + 1)).isValid Γ p2 &&
      ipcImpStepsValid Γ p3 [.ax fK2, .mp (m + 2) (m + 3)]) = true
    rw [hv2, Bool.true_and]
    rw [ipcImpStepsValid_cons_eq]; dsimp only [IPCImpStep.isValid]; rw [Bool.true_and]
    change ((IPCImpStep.mp (m + 2) (m + 3)).isValid Γ p4 && true) = true
    rw [hv4]; rfl
  · have hrun : ipcImpRun [] acc' = p5 := by
      rw [show acc' = acc ++ st from rfl, ipcImpRun_append]; rfl
    have hidx : acc'.length - 1 = m + 4 := by simp [acc', st, emitIdSteps, m]
    rw [hrun, hidx]
    simp only [p5, List.getD_eq_getElem?_getD, ← hp4_l, List.getElem?_concat_length,
      Option.getD_some, hnd5]

private def emitBSteps (m : Nat) (α β γ : ImpForm) : List IPCImpStep :=
  let aS := IPCImpAxiom.s α β γ
  [ .ax aS,
    .ax (.k aS.formula (.imp β γ)),
    .mp (m + 1) m,
    .ax (.k (.imp β γ) α),
    .ax (.s (.imp β γ) (.imp α (.imp β γ)) (.imp (.imp α β) (.imp α γ))),
    .mp (m + 4) (m + 2),
    .mp (m + 5) (m + 3) ]

private theorem emitBSteps_spec (Γ : List ImpForm) (acc : List IPCImpStep)
    (hacc : ipcImpStepsValid Γ [] acc = true) (α β γ : ImpForm) :
    let m := acc.length
    let st := emitBSteps m α β γ
    let acc' := acc ++ st
    st.length = 7 ∧
    ipcImpStepsValid Γ [] acc' = true ∧
    (ipcImpRun [] acc').getD (acc'.length - 1) (.var 0) =
      .imp (.imp β γ) (.imp (.imp α β) (.imp α γ)) := by
  intro m st acc'
  let p0 := ipcImpRun [] acc
  have hp0 : p0.length = m := by simp [p0, m, ipcImpRun_length]
  let aS := IPCImpAxiom.s α β γ
  let aK1 := IPCImpAxiom.k aS.formula (.imp β γ)
  let aK2 := IPCImpAxiom.k (.imp β γ) α
  let aS2 := IPCImpAxiom.s (.imp β γ) (.imp α (.imp β γ)) (.imp (.imp α β) (.imp α γ))
  let p1 := p0 ++ [aS.formula]
  let p2 := p1 ++ [aK1.formula]
  let p3 := p2 ++ [(IPCImpStep.mp (m + 1) m).formula p2]
  let p4 := p3 ++ [aK2.formula]
  let p5 := p4 ++ [aS2.formula]
  let p6 := p5 ++ [(IPCImpStep.mp (m + 4) (m + 2)).formula p5]
  let p7 := p6 ++ [(IPCImpStep.mp (m + 5) (m + 3)).formula p6]
  have hp1_l : p1.length = m + 1 := by simp [p1, hp0]
  have hp2_l : p2.length = m + 2 := by simp [p2, hp1_l]
  have hp3_l : p3.length = m + 3 := by simp [p3, hp2_l]
  have hp4_l : p4.length = m + 4 := by simp [p4, hp3_l]
  have hp5_l : p5.length = m + 5 := by simp [p5, hp4_l]
  have hp6_l : p6.length = m + 6 := by simp [p6, hp5_l]
  have hn2_0 : p2.getD m (.var 0) = aS.formula := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hp1_l ▸ Nat.lt_succ_self _),
      ← List.getD_eq_getElem?_getD]
    simp [p1, List.getD_eq_getElem?_getD, hp0]
  have hn2_1 : p2.getD (m + 1) (.var 0) = aK1.formula := by
    simp [p2, List.getD_eq_getElem?_getD, hp1_l]
  have hv2 : (IPCImpStep.mp (m + 1) m).isValid Γ p2 = true := by
    dsimp only [IPCImpStep.isValid]; rw [hp2_l, hn2_1, hn2_0]; simp [aK1, IPCImpAxiom.formula]
  have hnd3 : (IPCImpStep.mp (m + 1) m).formula p2 = .imp (.imp β γ) aS.formula := by
    dsimp only [IPCImpStep.formula]; rw [hn2_1]; rfl
  have hn5_2 : p5.getD (m + 2) (.var 0) = .imp (.imp β γ) aS.formula := by
    have hp4_2 : p4.getD (m + 2) (.var 0) = .imp (.imp β γ) aS.formula := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD]
      simp only [p3, List.getD_eq_getElem?_getD, ← hp2_l, List.getElem?_concat_length,
        Option.getD_some, hnd3]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      ← List.getD_eq_getElem?_getD, hp4_2]
  have hn5_4 : p5.getD (m + 4) (.var 0) = aS2.formula := by
    simp [p5, List.getD_eq_getElem?_getD, hp4_l]
  have hv5 : (IPCImpStep.mp (m + 4) (m + 2)).isValid Γ p5 = true := by
    dsimp only [IPCImpStep.isValid]; rw [hp5_l, hn5_4, hn5_2]
    simp [aS2, aS, IPCImpAxiom.formula]
  have hnd6 : (IPCImpStep.mp (m + 4) (m + 2)).formula p5 =
      .imp (.imp (.imp β γ) (.imp α (.imp β γ)))
           (.imp (.imp β γ) (.imp (.imp α β) (.imp α γ))) := by
    dsimp only [IPCImpStep.formula]; rw [hn5_4]; rfl
  have hn6_3 : p6.getD (m + 3) (.var 0) = aK2.formula := by
    have hp5_3 : p5.getD (m + 3) (.var 0) = aK2.formula := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD]
      simp [p4, List.getD_eq_getElem?_getD, hp3_l]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      ← List.getD_eq_getElem?_getD, hp5_3]
  have hn6_5 : p6.getD (m + 5) (.var 0) =
      .imp (.imp (.imp β γ) (.imp α (.imp β γ)))
           (.imp (.imp β γ) (.imp (.imp α β) (.imp α γ))) := by
    simp only [p6, List.getD_eq_getElem?_getD, ← hp5_l, List.getElem?_concat_length,
      Option.getD_some, hnd6]
  have hv6 : (IPCImpStep.mp (m + 5) (m + 3)).isValid Γ p6 = true := by
    dsimp only [IPCImpStep.isValid]; rw [hp6_l, hn6_5, hn6_3]; simp [aK2, IPCImpAxiom.formula]
  have hnd7 : (IPCImpStep.mp (m + 5) (m + 3)).formula p6 =
      .imp (.imp β γ) (.imp (.imp α β) (.imp α γ)) := by
    dsimp only [IPCImpStep.formula]; rw [hn6_5]
  refine ⟨rfl, ?_, ?_⟩
  · rw [show acc' = acc ++ st from rfl, ipcImpStepsValid_append, hacc, Bool.true_and]
    rw [show st = [.ax aS, .ax aK1, .mp (m + 1) m, .ax aK2, .ax aS2,
      .mp (m + 4) (m + 2), .mp (m + 5) (m + 3)] from rfl]
    rw [ipcImpStepsValid_cons_eq]; dsimp only [IPCImpStep.isValid]; rw [Bool.true_and]
    rw [ipcImpStepsValid_cons_eq]; dsimp only [IPCImpStep.isValid]; rw [Bool.true_and]
    change ((IPCImpStep.mp (m + 1) m).isValid Γ p2 &&
      ipcImpStepsValid Γ p3 [.ax aK2, .ax aS2, .mp (m + 4) (m + 2), .mp (m + 5) (m + 3)]) = true
    rw [hv2, Bool.true_and]
    rw [ipcImpStepsValid_cons_eq]; dsimp only [IPCImpStep.isValid]; rw [Bool.true_and]
    rw [ipcImpStepsValid_cons_eq]; dsimp only [IPCImpStep.isValid]; rw [Bool.true_and]
    change ((IPCImpStep.mp (m + 4) (m + 2)).isValid Γ p5 &&
      ipcImpStepsValid Γ p6 [.mp (m + 5) (m + 3)]) = true
    rw [hv5, Bool.true_and]
    change ((IPCImpStep.mp (m + 5) (m + 3)).isValid Γ p6 && true) = true
    rw [hv6]; rfl
  · have hrun : ipcImpRun [] acc' = p7 := by
      rw [show acc' = acc ++ st from rfl, ipcImpRun_append]; rfl
    have hidx : acc'.length - 1 = m + 6 := by simp [acc', st, emitBSteps, m]
    rw [hrun, hidx]
    simp only [p7, List.getD_eq_getElem?_getD, ← hp6_l, List.getElem?_concat_length,
      Option.getD_some, hnd7]

private def emitPushK (acc : List IPCImpStep) (k : Nat) (φ d : ImpForm) : List IPCImpStep × Nat :=
  let m := acc.length
  (acc ++ [.ax (.k φ d), .mp m k], m + 1)

private theorem emitPushK_spec (Γ : List ImpForm) (acc : List IPCImpStep)
    (hacc : ipcImpStepsValid Γ [] acc = true) {k : Nat} {φ : ImpForm}
    (hk_lt : k < acc.length) (hk_f : (ipcImpRun [] acc).getD k (.var 0) = φ) (d : ImpForm) :
    let res := emitPushK acc k φ d
    res.1.length = acc.length + 2 ∧
    ipcImpStepsValid Γ [] res.1 = true ∧
    res.2 = acc.length + 1 ∧
    (ipcImpRun [] res.1).getD res.2 (.var 0) = .imp d φ := by
  dsimp only [emitPushK]
  set m := acc.length
  let p0 := ipcImpRun [] acc
  have hp0 : p0.length = m := by simp [p0, m, ipcImpRun_length]
  let p1 := p0 ++ [(IPCImpAxiom.k φ d).formula]
  have hp1_l : p1.length = m + 1 := by simp [p1, hp0]
  have hn0 : p1.getD k (.var 0) = φ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hp0 ▸ hk_lt),
      ← List.getD_eq_getElem?_getD, hk_f]
  have hn1 : p1.getD m (.var 0) = .imp φ (.imp d φ) := by
    simp [p1, List.getD_eq_getElem?_getD, hp0, IPCImpAxiom.formula]
  have hv1 : (IPCImpStep.mp m k).isValid Γ p1 = true := by
    dsimp only [IPCImpStep.isValid]; rw [hp1_l, hn1, hn0]
    simp [show m < m + 1 by omega, show k < m + 1 by omega]
  have hnd2 : (IPCImpStep.mp m k).formula p1 = .imp d φ := by
    dsimp only [IPCImpStep.formula]; rw [hn1]
  refine ⟨by simp [m], ?_, rfl, ?_⟩
  · rw [ipcImpStepsValid_append, hacc, Bool.true_and]
    rw [ipcImpStepsValid_cons_eq]; dsimp only [IPCImpStep.isValid]; rw [Bool.true_and]
    change ((IPCImpStep.mp m k).isValid Γ p1 && true) = true
    rw [hv1]; rfl
  · rw [ipcImpRun_append]
    change (p1 ++ [(IPCImpStep.mp m k).formula p1]).getD (m + 1) (.var 0) = .imp d φ
    simp only [List.getD_eq_getElem?_getD, ← hp1_l, List.getElem?_concat_length,
      Option.getD_some, hnd2]

private def emitPushMP (acc : List IPCImpStep) (k₀ k₁ : Nat) : List IPCImpStep × Nat :=
  (acc ++ [.mp k₀ k₁], acc.length)

private theorem emitPushMP_spec (Γ : List ImpForm) (acc : List IPCImpStep)
    (hacc : ipcImpStepsValid Γ [] acc = true) {k₀ k₁ : Nat} {α β : ImpForm}
    (h0_lt : k₀ < acc.length) (h0_f : (ipcImpRun [] acc).getD k₀ (.var 0) = .imp α β)
    (h1_lt : k₁ < acc.length) (h1_f : (ipcImpRun [] acc).getD k₁ (.var 0) = α) :
    let res := emitPushMP acc k₀ k₁
    res.1.length = acc.length + 1 ∧
    ipcImpStepsValid Γ [] res.1 = true ∧
    res.2 = acc.length ∧
    (ipcImpRun [] res.1).getD res.2 (.var 0) = β := by
  dsimp only [emitPushMP]
  let p0 := ipcImpRun [] acc
  have hp0 : p0.length = acc.length := by simp [p0, ipcImpRun_length]
  have hv : (IPCImpStep.mp k₀ k₁).isValid Γ p0 = true := by
    dsimp only [IPCImpStep.isValid]; rw [hp0, h0_f, h1_f]; simp [h0_lt, h1_lt]
  have hnd : (IPCImpStep.mp k₀ k₁).formula p0 = β := by
    dsimp only [IPCImpStep.formula]; rw [h0_f]
  refine ⟨by simp, ?_, rfl, ?_⟩
  · rw [ipcImpStepsValid_append, hacc, Bool.true_and]
    rw [ipcImpStepsValid_cons_eq, show (IPCImpStep.mp k₀ k₁).isValid Γ p0 = true from hv]; rfl
  · rw [ipcImpRun_append]
    change (p0 ++ [(IPCImpStep.mp k₀ k₁).formula p0]).getD acc.length (.var 0) = β
    simp only [List.getD_eq_getElem?_getD, ← hp0, List.getElem?_concat_length,
      Option.getD_some, hnd]

private def emitPrependK (acc : List IPCImpStep) (k : Nat) (φ : ImpForm) :
    List ImpForm → List IPCImpStep × Nat
  | [] => (acc, k)
  | d :: ds =>
      let r1 := emitPrependK acc k φ ds
      emitPushK r1.1 r1.2 (impChain ds φ) d

private theorem emitPrependK_spec (Γ : List ImpForm) (Δ : List ImpForm) :
    ∀ (acc : List IPCImpStep) (k : Nat) (φ : ImpForm),
      ipcImpStepsValid Γ [] acc = true →
      k < acc.length →
      (ipcImpRun [] acc).getD k (.var 0) = φ →
      let res := emitPrependK acc k φ Δ
      res.1.length ≤ acc.length + 2 * Δ.length ∧
      (∃ ext, res.1 = acc ++ ext) ∧
      ipcImpStepsValid Γ [] res.1 = true ∧
      res.2 < res.1.length ∧
      (ipcImpRun [] res.1).getD res.2 (.var 0) = impChain Δ φ := by
  induction Δ with
  | nil =>
      intro acc k φ hacc hk hkf
      dsimp only [emitPrependK]
      exact ⟨by omega, ⟨[], by simp⟩, hacc, hk, hkf⟩
  | cons d ds ih =>
      intro acc k φ hacc hk hkf
      dsimp only [emitPrependK]
      set r1 := emitPrependK acc k φ ds
      have h1 := ih acc k φ hacc hk hkf
      change r1.1.length ≤ acc.length + 2 * ds.length ∧
        (∃ ext, r1.1 = acc ++ ext) ∧
        ipcImpStepsValid Γ [] r1.1 = true ∧
        r1.2 < r1.1.length ∧
        (ipcImpRun [] r1.1).getD r1.2 (.var 0) = impChain ds φ at h1
      rcases h1 with ⟨hlen1, ⟨ext1, hext1⟩, hv1, hr1_lt, hr1_f⟩
      have h2 := emitPushK_spec Γ r1.1 hv1 hr1_lt hr1_f d
      set res := emitPushK r1.1 r1.2 (impChain ds φ) d
      rcases h2 with ⟨hlen2, hv2, hr2_idx, hr2_f⟩
      refine ⟨by rw [hlen2, List.length_cons]; omega,
        ⟨ext1 ++ [.ax (.k (impChain ds φ) d), .mp r1.1.length r1.2], by
          dsimp only [res, emitPushK]; rw [hext1, List.append_assoc]⟩,
        hv2, by rw [hlen2, hr2_idx]; omega, by simpa [impChain_cons] using hr2_f⟩

private def emitLiftMP (acc : List IPCImpStep) (A B : ImpForm) :
    List ImpForm → List IPCImpStep × Nat
  | [] => (acc ++ emitIdSteps acc.length (.imp A B), acc.length + 4)
  | d :: ds =>
      let r1 := emitLiftMP acc A B ds
      let U := impChain ds (.imp A B)
      let V := impChain ds A
      let W := impChain ds B
      let acc1 := r1.1 ++ emitBSteps r1.1.length d U (.imp V W)
      let kB1 := acc1.length - 1
      let r2 := emitPushMP acc1 kB1 r1.2
      let mS := r2.1.length
      let acc2 := r2.1 ++ [.ax (.s d V W)]
      let acc3 := acc2 ++
        emitBSteps acc2.length (.imp d U) (.imp d (.imp V W)) (.imp (.imp d V) (.imp d W))
      let kB2 := acc3.length - 1
      let r3 := emitPushMP acc3 kB2 mS
      emitPushMP r3.1 r3.2 r2.2

private theorem emitLiftMP_spec (Γ : List ImpForm) (A B : ImpForm) :
    ∀ (Δ : List ImpForm) (acc : List IPCImpStep),
      ipcImpStepsValid Γ [] acc = true →
      let res := emitLiftMP acc A B Δ
      res.1.length ≤ acc.length + 18 * Δ.length + 5 ∧
      (∃ ext, res.1 = acc ++ ext) ∧
      ipcImpStepsValid Γ [] res.1 = true ∧
      res.2 < res.1.length ∧
      (ipcImpRun [] res.1).getD res.2 (.var 0) =
        .imp (impChain Δ (.imp A B)) (.imp (impChain Δ A) (impChain Δ B))
  | [], acc, hacc => by
      have hid := emitIdSteps_spec Γ acc hacc (.imp A B)
      dsimp only [emitLiftMP]
      rcases hid with ⟨hlen, hv, hf⟩
      refine ⟨by rw [List.length_append, hlen]; simp, ⟨emitIdSteps acc.length (.imp A B), rfl⟩,
        hv, by rw [List.length_append, hlen]; omega, ?_⟩
      simpa [List.length_append, hlen] using hf
  | d :: ds, acc, hacc => by
      dsimp only [emitLiftMP]
      set r1 := emitLiftMP acc A B ds
      have h1 := emitLiftMP_spec Γ A B ds acc hacc
      change r1.1.length ≤ acc.length + 18 * ds.length + 5 ∧
        (∃ ext, r1.1 = acc ++ ext) ∧
        ipcImpStepsValid Γ [] r1.1 = true ∧
        r1.2 < r1.1.length ∧
        (ipcImpRun [] r1.1).getD r1.2 (.var 0) =
          .imp (impChain ds (.imp A B)) (.imp (impChain ds A) (impChain ds B)) at h1
      rcases h1 with ⟨hlen1, ⟨ext1, hext1⟩, hv1, hr1_lt, hr1_f⟩
      set U := impChain ds (.imp A B)
      set V := impChain ds A
      set W := impChain ds B
      have hB1 := emitBSteps_spec Γ r1.1 hv1 d U (.imp V W)
      set acc1 := r1.1 ++ emitBSteps r1.1.length d U (.imp V W)
      set kB1 := acc1.length - 1
      have hlen_acc1 : acc1.length = r1.1.length + 7 := by rw [List.length_append, hB1.1]
      have hkB1_lt : kB1 < acc1.length := by omega
      have hr1_lt_acc1 : r1.2 < acc1.length := by omega
      have hr1_f_acc1 : (ipcImpRun [] acc1).getD r1.2 (.var 0) = .imp U (.imp V W) := by
        have hlen_run1 : (ipcImpRun [] r1.1).length = r1.1.length := by simp [ipcImpRun_length]
        rw [show acc1 = r1.1 ++ emitBSteps r1.1.length d U (.imp V W) from rfl, ipcImpRun_append,
          ipcImpRun_getD_prefix _ _ (hlen_run1 ▸ hr1_lt), hr1_f]
      have hr2 := emitPushMP_spec Γ acc1 hB1.2.1 hkB1_lt hB1.2.2 hr1_lt_acc1 hr1_f_acc1
      set r2 := emitPushMP acc1 kB1 r1.2
      set mS := r2.1.length
      set acc2 := r2.1 ++ [.ax (.s d V W)]
      have hlen_r2 : r2.1.length = acc1.length + 1 := hr2.1
      have hv_acc2 : ipcImpStepsValid Γ [] acc2 = true := by
        rw [ipcImpStepsValid_append, hr2.2.1]; rfl
      have hmS_lt_acc2 : mS < acc2.length := by simp [acc2, mS]
      have hmS_f_acc2 : (ipcImpRun [] acc2).getD mS (.var 0) = (IPCImpAxiom.s d V W).formula := by
        have hlen_r2_run : (ipcImpRun [] r2.1).length = mS := by simp [mS, ipcImpRun_length]
        simp only [acc2, ipcImpRun_append, List.getD_eq_getElem?_getD, ← hlen_r2_run,
          List.getElem?_concat_length, Option.getD_some, ipcImpRun, IPCImpStep.formula]
      have hB2 := emitBSteps_spec Γ acc2 hv_acc2
        (.imp d U) (.imp d (.imp V W)) (.imp (.imp d V) (.imp d W))
      set acc3 := acc2 ++
        emitBSteps acc2.length (.imp d U) (.imp d (.imp V W)) (.imp (.imp d V) (.imp d W))
      set kB2 := acc3.length - 1
      have hlen_acc3 : acc3.length = acc2.length + 7 := by rw [List.length_append, hB2.1]
      have hkB2_lt : kB2 < acc3.length := by omega
      have hmS_lt_acc3 : mS < acc3.length := by omega
      have hmS_f_acc3 : (ipcImpRun [] acc3).getD mS (.var 0) =
          .imp (.imp d (.imp V W)) (.imp (.imp d V) (.imp d W)) := by
        have hlen_run2 : (ipcImpRun [] acc2).length = acc2.length := by simp [ipcImpRun_length]
        rw [show acc3 = acc2 ++ _ from rfl, ipcImpRun_append,
          ipcImpRun_getD_prefix _ _ (hlen_run2 ▸ hmS_lt_acc2), hmS_f_acc2]
        rfl
      have hr3 := emitPushMP_spec Γ acc3 hB2.2.1 hkB2_lt hB2.2.2 hmS_lt_acc3 hmS_f_acc3
      set r3 := emitPushMP acc3 kB2 mS
      have hr2_lt_r3 : r2.2 < r3.1.length := by
        rw [hr3.1]; simp [acc3, acc2, hlen_acc3, hlen_r2, hr2.2.2.1]; omega
      have hr2_f_r3 : (ipcImpRun [] r3.1).getD r2.2 (.var 0) =
          .imp (.imp d U) (.imp d (.imp V W)) := by
        have hpref1 : (ipcImpRun [] acc2).getD r2.2 (.var 0) =
            (ipcImpRun [] r2.1).getD r2.2 (.var 0) := by
          have hlen_r2_run : (ipcImpRun [] r2.1).length = r2.1.length := by simp [ipcImpRun_length]
          rw [show acc2 = r2.1 ++ _ from rfl, ipcImpRun_append,
            ipcImpRun_getD_prefix _ _ (hlen_r2_run ▸ (by rw [hlen_r2, hr2.2.2.1]; omega))]
        have hpref2 : (ipcImpRun [] acc3).getD r2.2 (.var 0) =
            (ipcImpRun [] acc2).getD r2.2 (.var 0) := by
          have hlen_acc2_run : (ipcImpRun [] acc2).length = acc2.length := by simp [ipcImpRun_length]
          rw [show acc3 = acc2 ++ _ from rfl, ipcImpRun_append,
            ipcImpRun_getD_prefix _ _ (hlen_acc2_run ▸ (by simp [acc2, hlen_r2, hr2.2.2.1]))]
        have hpref3 : (ipcImpRun [] r3.1).getD r2.2 (.var 0) =
            (ipcImpRun [] acc3).getD r2.2 (.var 0) := by
          have hlen_acc3_run : (ipcImpRun [] acc3).length = acc3.length := by simp [ipcImpRun_length]
          rw [show r3.1 = acc3 ++ _ from rfl, ipcImpRun_append,
            ipcImpRun_getD_prefix _ _ (hlen_acc3_run ▸ (by omega))]
        rw [hpref3, hpref2, hpref1, hr2.2.2.2]
      have hr4 := emitPushMP_spec Γ r3.1 hr3.2.1 (by rw [hr3.2.2.1, hr3.1]; omega) hr3.2.2.2
        hr2_lt_r3 hr2_f_r3
      set r4 := emitPushMP r3.1 r3.2 r2.2
      refine ⟨?_, ?_, hr4.2.1, ?_, ?_⟩
      · have hlen_acc2 : acc2.length = r2.1.length + 1 := by simp [acc2]
        rw [hr4.1, hr3.1, hlen_acc3, hlen_acc2, hlen_r2, hlen_acc1, List.length_cons]; omega
      · refine ⟨ext1 ++ emitBSteps r1.1.length d U (.imp V W) ++ [.mp kB1 r1.2] ++
          [.ax (.s d V W)] ++
          emitBSteps acc2.length (.imp d U) (.imp d (.imp V W)) (.imp (.imp d V) (.imp d W)) ++
          [.mp kB2 mS] ++ [.mp r3.2 r2.2], ?_⟩
        simp only [r4, r3, acc3, acc2, r2, acc1, emitPushMP, List.append_assoc, hext1]
      · rw [hr4.1, hr4.2.2.1]; omega
      · simpa [impChain_cons, U, V, W] using hr4.2.2.2

private def emitWrapSuffix (acc : List IPCImpStep) (φ : ImpForm) :
    List ImpForm → List IPCImpStep × Nat
  | [] => (acc ++ emitIdSteps acc.length φ, acc.length + 4)
  | d :: ds =>
      let r1 := emitWrapSuffix acc φ ds
      let P := impChain ds φ
      let acc1 := r1.1 ++ [.ax (.k P d)]
      let kK := acc1.length - 1
      let acc2 := acc1 ++ emitBSteps acc1.length φ P (.imp d P)
      let kB := acc2.length - 1
      let r2 := emitPushMP acc2 kB kK
      emitPushMP r2.1 r2.2 r1.2

private theorem emitWrapSuffix_spec (Γ : List ImpForm) (φ : ImpForm) :
    ∀ (ds : List ImpForm) (acc : List IPCImpStep),
      ipcImpStepsValid Γ [] acc = true →
      let res := emitWrapSuffix acc φ ds
      res.1.length ≤ acc.length + 10 * ds.length + 5 ∧
      (∃ ext, res.1 = acc ++ ext) ∧
      ipcImpStepsValid Γ [] res.1 = true ∧
      res.2 < res.1.length ∧
      (ipcImpRun [] res.1).getD res.2 (.var 0) = .imp φ (impChain ds φ)
  | [], acc, hacc => by
      have hid := emitIdSteps_spec Γ acc hacc φ
      dsimp only [emitWrapSuffix]
      rcases hid with ⟨hlen, hv, hf⟩
      refine ⟨by rw [List.length_append, hlen]; simp, ⟨emitIdSteps acc.length φ, rfl⟩,
        hv, by rw [List.length_append, hlen]; omega, ?_⟩
      simpa [List.length_append, hlen] using hf
  | d :: ds, acc, hacc => by
      dsimp only [emitWrapSuffix]
      set r1 := emitWrapSuffix acc φ ds
      have h1 := emitWrapSuffix_spec Γ φ ds acc hacc
      change r1.1.length ≤ acc.length + 10 * ds.length + 5 ∧
        (∃ ext, r1.1 = acc ++ ext) ∧
        ipcImpStepsValid Γ [] r1.1 = true ∧
        r1.2 < r1.1.length ∧
        (ipcImpRun [] r1.1).getD r1.2 (.var 0) = .imp φ (impChain ds φ) at h1
      rcases h1 with ⟨hlen1, ⟨ext1, hext1⟩, hv1, hr1_lt, hr1_f⟩
      set P := impChain ds φ
      set acc1 := r1.1 ++ [.ax (.k P d)]
      set kK := acc1.length - 1
      have hlen_acc1 : acc1.length = r1.1.length + 1 := by simp [acc1]
      have hv1' : ipcImpStepsValid Γ [] acc1 = true := by
        rw [ipcImpStepsValid_append, hv1]; rfl
      have hkK_lt : kK < acc1.length := by omega
      have hkK_f : (ipcImpRun [] acc1).getD kK (.var 0) = .imp P (.imp d P) := by
        have hlen_r1 : (ipcImpRun [] r1.1).length = r1.1.length := by simp [ipcImpRun_length]
        simp only [acc1, kK, hlen_acc1, Nat.add_sub_cancel, ipcImpRun_append,
          List.getD_eq_getElem?_getD, ← hlen_r1, List.getElem?_concat_length,
          Option.getD_some, ipcImpRun, IPCImpStep.formula, IPCImpAxiom.formula]
      have hB := emitBSteps_spec Γ acc1 hv1' φ P (.imp d P)
      set acc2 := acc1 ++ emitBSteps acc1.length φ P (.imp d P)
      set kB := acc2.length - 1
      have hlen_acc2 : acc2.length = acc1.length + 7 := by rw [List.length_append, hB.1]
      have hkK_lt_2 : kK < acc2.length := by omega
      have hkK_f_2 : (ipcImpRun [] acc2).getD kK (.var 0) = .imp P (.imp d P) := by
        have hlen_a1 : (ipcImpRun [] acc1).length = acc1.length := by simp [ipcImpRun_length]
        rw [show acc2 = acc1 ++ _ from rfl, ipcImpRun_append,
          ipcImpRun_getD_prefix _ _ (hlen_a1 ▸ hkK_lt), hkK_f]
      have hr2 := emitPushMP_spec Γ acc2 hB.2.1 (by rw [hlen_acc2]; omega) hB.2.2 hkK_lt_2 hkK_f_2
      set r2 := emitPushMP acc2 kB kK
      have hr1_lt_r2 : r1.2 < r2.1.length := by rw [hr2.1]; omega
      have hr1_f_r2 : (ipcImpRun [] r2.1).getD r1.2 (.var 0) = .imp φ P := by
        have hpref1 : (ipcImpRun [] acc1).getD r1.2 (.var 0) =
            (ipcImpRun [] r1.1).getD r1.2 (.var 0) := by
          have hlen_r1 : (ipcImpRun [] r1.1).length = r1.1.length := by simp [ipcImpRun_length]
          rw [show acc1 = r1.1 ++ _ from rfl, ipcImpRun_append,
            ipcImpRun_getD_prefix _ _ (hlen_r1 ▸ hr1_lt)]
        have hpref2 : (ipcImpRun [] acc2).getD r1.2 (.var 0) =
            (ipcImpRun [] acc1).getD r1.2 (.var 0) := by
          have hlen_a1 : (ipcImpRun [] acc1).length = acc1.length := by simp [ipcImpRun_length]
          rw [show acc2 = acc1 ++ _ from rfl, ipcImpRun_append,
            ipcImpRun_getD_prefix _ _ (hlen_a1 ▸ (by omega))]
        have hpref3 : (ipcImpRun [] r2.1).getD r1.2 (.var 0) =
            (ipcImpRun [] acc2).getD r1.2 (.var 0) := by
          have hlen_a2 : (ipcImpRun [] acc2).length = acc2.length := by simp [ipcImpRun_length]
          rw [show r2.1 = acc2 ++ _ from rfl, ipcImpRun_append,
            ipcImpRun_getD_prefix _ _ (hlen_a2 ▸ (by rw [hlen_acc2]; omega))]
        rw [hpref3, hpref2, hpref1, hr1_f]
      have hr3 := emitPushMP_spec Γ r2.1 hr2.2.1 (by rw [hr2.1, hr2.2.2.1]; omega) hr2.2.2.2
        hr1_lt_r2 hr1_f_r2
      set r3 := emitPushMP r2.1 r2.2 r1.2
      refine ⟨by rw [hr3.1, hr2.1, hlen_acc2, hlen_acc1, List.length_cons]; omega,
        ⟨ext1 ++ [.ax (.k P d)] ++ emitBSteps acc1.length φ P (.imp d P) ++ [.mp kB kK] ++
          [.mp r2.2 r1.2], by simp only [r3, r2, acc2, acc1, emitPushMP, List.append_assoc, hext1]⟩,
        hr3.2.1, by rw [hr3.1, hr3.2.2.1]; omega, by simpa [impChain_cons, P] using hr3.2.2.2⟩

private def emitEvalInCtx (acc : List IPCImpStep) (θ : ImpForm) :
    List ImpForm → List IPCImpStep × Nat
  | [] => (acc, 0)
  | d :: ds =>
      if d = θ then
        emitWrapSuffix acc θ ds
      else
        let r1 := emitEvalInCtx acc θ ds
        emitPushK r1.1 r1.2 (impChain ds θ) d

private theorem emitEvalInCtx_spec (Γ : List ImpForm) (θ : ImpForm) :
    ∀ (Δ : List ImpForm), θ ∈ Δ → ∀ (acc : List IPCImpStep),
      ipcImpStepsValid Γ [] acc = true →
      let res := emitEvalInCtx acc θ Δ
      res.1.length ≤ acc.length + 10 * Δ.length + 5 ∧
      (∃ ext, res.1 = acc ++ ext) ∧
      ipcImpStepsValid Γ [] res.1 = true ∧
      res.2 < res.1.length ∧
      (ipcImpRun [] res.1).getD res.2 (.var 0) = impChain Δ θ
  | [], hθ, _, _ => False.elim (List.not_mem_nil hθ)
  | d :: ds, hθ, acc, hacc => by
      dsimp only [emitEvalInCtx]
      by_cases heq : d = θ
      · simp only [heq, ↓reduceIte]
        have hw := emitWrapSuffix_spec Γ θ ds acc hacc
        refine ⟨by rw [List.length_cons]; omega, hw.2.1, hw.2.2.1, hw.2.2.2.1, ?_⟩
        exact hw.2.2.2.2
      · simp only [heq, ↓reduceIte]
        have hds : θ ∈ ds := (List.mem_cons.mp hθ).resolve_left (fun hd => heq hd.symm)
        have h1 := emitEvalInCtx_spec Γ θ ds hds acc hacc
        set r1 := emitEvalInCtx acc θ ds
        rcases h1 with ⟨hlen1, ⟨ext1, hext1⟩, hv1, hr1_lt, hr1_f⟩
        have h2 := emitPushK_spec Γ r1.1 hv1 hr1_lt hr1_f d
        refine ⟨by rw [h2.1, List.length_cons]; omega,
          ⟨ext1 ++ [.ax (.k (impChain ds θ) d), .mp r1.1.length r1.2], by
            dsimp only [emitPushK]; rw [hext1, List.append_assoc]⟩,
          h2.2.1, by rw [h2.1, h2.2.2.1]; omega, by simpa [impChain_cons] using h2.2.2.2⟩

private def emitPeelArgs (acc : List IPCImpStep) (k : Nat) (γ : ImpForm) (Δ₂ : List ImpForm) :
    List ImpForm → List IPCImpStep × Nat
  | [] => (acc, k)
  | x :: xs =>
      let r1 := emitEvalInCtx acc x Δ₂
      let r2 := emitLiftMP r1.1 x (impChain xs γ) Δ₂
      let r3 := emitPushMP r2.1 r2.2 k
      let r4 := emitPushMP r3.1 r3.2 r1.2
      emitPeelArgs r4.1 r4.2 γ Δ₂ xs

private theorem emitPeelArgs_spec (Γ : List ImpForm) (γ : ImpForm) (Δ₂ : List ImpForm) :
    ∀ (Δ₁ : List ImpForm), (∀ x ∈ Δ₁, x ∈ Δ₂) → ∀ (acc : List IPCImpStep) (k : Nat),
      ipcImpStepsValid Γ [] acc = true →
      k < acc.length →
      (ipcImpRun [] acc).getD k (.var 0) = impChain Δ₂ (impChain Δ₁ γ) →
      let res := emitPeelArgs acc k γ Δ₂ Δ₁
      res.1.length ≤ acc.length + Δ₁.length * (28 * Δ₂.length + 12) ∧
      (∃ ext, res.1 = acc ++ ext) ∧
      ipcImpStepsValid Γ [] res.1 = true ∧
      res.2 < res.1.length ∧
      (ipcImpRun [] res.1).getD res.2 (.var 0) = impChain Δ₂ γ
  | [], _, acc, k, hacc, hk, hkf => by
      dsimp only [emitPeelArgs]
      exact ⟨by simp, ⟨[], by simp⟩, hacc, hk, hkf⟩
  | x :: xs, hsub, acc, k, hacc, hk, hkf => by
      dsimp only [emitPeelArgs]
      have hx : x ∈ Δ₂ := hsub x List.mem_cons_self
      have h1 := emitEvalInCtx_spec Γ x Δ₂ hx acc hacc
      set r1 := emitEvalInCtx acc x Δ₂
      rcases h1 with ⟨hlen1, ⟨ext1, hext1⟩, hv1, hr1_lt, hr1_f⟩
      have h2 := emitLiftMP_spec Γ x (impChain xs γ) Δ₂ r1.1 hv1
      set r2 := emitLiftMP r1.1 x (impChain xs γ) Δ₂
      rcases h2 with ⟨hlen2, ⟨ext2, hext2⟩, hv2, hr2_lt, hr2_f⟩
      have hk_lt_2 : k < r2.1.length := by
        have : acc.length ≤ r1.1.length := by rw [hext1, List.length_append]; omega
        have : r1.1.length ≤ r2.1.length := by rw [hext2, List.length_append]; omega
        omega
      have hk_f_2 : (ipcImpRun [] r2.1).getD k (.var 0) =
          impChain Δ₂ (.imp x (impChain xs γ)) := by
        have hp1 : (ipcImpRun [] r1.1).getD k (.var 0) =
            (ipcImpRun [] acc).getD k (.var 0) := by
          have hl : (ipcImpRun [] acc).length = acc.length := by simp [ipcImpRun_length]
          rw [hext1, ipcImpRun_append, ipcImpRun_getD_prefix _ _ (hl ▸ hk)]
        have hp2 : (ipcImpRun [] r2.1).getD k (.var 0) =
            (ipcImpRun [] r1.1).getD k (.var 0) := by
          have hl : (ipcImpRun [] r1.1).length = r1.1.length := by simp [ipcImpRun_length]
          rw [hext2, ipcImpRun_append, ipcImpRun_getD_prefix _ _ (hl ▸ (by
            rw [hext1, List.length_append]; omega))]
        rw [hp2, hp1, hkf]; rfl
      have h3 := emitPushMP_spec Γ r2.1 hv2 hr2_lt hr2_f hk_lt_2 hk_f_2
      set r3 := emitPushMP r2.1 r2.2 k
      have hr1_lt_3 : r1.2 < r3.1.length := by
        have : r1.1.length ≤ r2.1.length := by rw [hext2, List.length_append]; omega
        rw [h3.1]; omega
      have hr1_f_3 : (ipcImpRun [] r3.1).getD r1.2 (.var 0) = impChain Δ₂ x := by
        have hp2 : (ipcImpRun [] r2.1).getD r1.2 (.var 0) =
            (ipcImpRun [] r1.1).getD r1.2 (.var 0) := by
          have hl : (ipcImpRun [] r1.1).length = r1.1.length := by simp [ipcImpRun_length]
          rw [hext2, ipcImpRun_append, ipcImpRun_getD_prefix _ _ (hl ▸ hr1_lt)]
        have hp3 : (ipcImpRun [] r3.1).getD r1.2 (.var 0) =
            (ipcImpRun [] r2.1).getD r1.2 (.var 0) := by
          have hl : (ipcImpRun [] r2.1).length = r2.1.length := by simp [ipcImpRun_length]
          rw [show r3.1 = r2.1 ++ _ from rfl, ipcImpRun_append,
            ipcImpRun_getD_prefix _ _ (hl ▸ (by
              have : r1.1.length ≤ r2.1.length := by rw [hext2, List.length_append]; omega
              omega))]
        rw [hp3, hp2, hr1_f]
      have h4 := emitPushMP_spec Γ r3.1 h3.2.1 (by rw [h3.1, h3.2.2.1]; omega) h3.2.2.2
        hr1_lt_3 hr1_f_3
      set r4 := emitPushMP r3.1 r3.2 r1.2
      have hsub' : ∀ z ∈ xs, z ∈ Δ₂ := fun z hz => hsub z (List.mem_cons_of_mem _ hz)
      have hrec := emitPeelArgs_spec Γ γ Δ₂ xs hsub' r4.1 r4.2 h4.2.1
        (by rw [h4.1, h4.2.2.1]; omega) h4.2.2.2
      set res := emitPeelArgs r4.1 r4.2 γ Δ₂ xs
      change res.1.length ≤ r4.1.length + xs.length * (28 * Δ₂.length + 12) ∧
        (∃ ext, res.1 = r4.1 ++ ext) ∧ _ at hrec
      rcases hrec with ⟨hlen_rec, ⟨ext_rec, hext_rec⟩, hv_rec, hk_rec, hf_rec⟩
      refine ⟨?_, ?_, hv_rec, hk_rec, hf_rec⟩
      · have hr4_le : r4.1.length ≤ acc.length + (28 * Δ₂.length + 12) := by
          rw [h4.1, h3.1]; omega
        rw [List.length_cons, Nat.succ_mul]
        omega
      · refine ⟨ext1 ++ ext2 ++ [.mp r2.2 k] ++ [.mp r3.2 r1.2] ++ ext_rec, ?_⟩
        rw [hext_rec]
        simp only [r4, r3, emitPushMP, hext2, hext1, List.append_assoc]

private def emitWeakenChain (acc : List IPCImpStep) (k : Nat) (γ : ImpForm)
    (Δ₁ Δ₂ : List ImpForm) : List IPCImpStep × Nat :=
  let r1 := emitPrependK acc k (impChain Δ₁ γ) Δ₂
  emitPeelArgs r1.1 r1.2 γ Δ₂ Δ₁

private theorem emitWeakenChain_spec (Γ : List ImpForm) (acc : List IPCImpStep)
    (hacc : ipcImpStepsValid Γ [] acc = true) (k : Nat) (γ : ImpForm) (Δ₁ Δ₂ : List ImpForm)
    (hsub : ∀ x ∈ Δ₁, x ∈ Δ₂) (hk : k < acc.length)
    (hkf : (ipcImpRun [] acc).getD k (.var 0) = impChain Δ₁ γ) :
    let res := emitWeakenChain acc k γ Δ₁ Δ₂
    res.1.length ≤ acc.length + 2 * Δ₂.length + Δ₁.length * (28 * Δ₂.length + 12) ∧
    (∃ ext, res.1 = acc ++ ext) ∧
    ipcImpStepsValid Γ [] res.1 = true ∧
    res.2 < res.1.length ∧
    (ipcImpRun [] res.1).getD res.2 (.var 0) = impChain Δ₂ γ := by
  dsimp only [emitWeakenChain]
  have h1 := emitPrependK_spec Γ Δ₂ acc k (impChain Δ₁ γ) hacc hk hkf
  set r1 := emitPrependK acc k (impChain Δ₁ γ) Δ₂
  rcases h1 with ⟨hlen1, ⟨ext1, hext1⟩, hv1, hr1_lt, hr1_f⟩
  have h2 := emitPeelArgs_spec Γ γ Δ₂ Δ₁ hsub r1.1 r1.2 hv1 hr1_lt hr1_f
  rcases h2 with ⟨hlen2, ⟨ext2, hext2⟩, hv2, hr2_lt, hr2_f⟩
  refine ⟨by omega, ⟨ext1 ++ ext2, by rw [hext2, hext1, List.append_assoc]⟩, hv2, hr2_lt, hr2_f⟩

private def compileNMToHilbRaw (Γ : List ImpForm) :
    List NMStep → List NMNode → List IPCImpStep → List Nat → List (List ImpForm) →
    List IPCImpStep × List Nat × List (List ImpForm)
  | [], _, acc, idxMap, ctxMap => (acc, idxMap, ctxMap)
  | s :: ss, prev, acc, idxMap, ctxMap =>
      let nd := s.node prev
      let Δ := dedupImp (nd.2.filter (fun θ => !decide (θ ∈ Γ)))
      let res :=
        match s with
        | .leaf α =>
            if decide (α ∈ Γ) then
              (acc ++ [IPCImpStep.hyp α], acc.length)
            else
              (acc ++ emitIdSteps acc.length α, acc.length + 4)
        | .impI u _ =>
            let Δu := ctxMap.getD u []
            let ku := idxMap.getD u 0
            let γu := (prev.getD u (.var 0, [])).1
            emitWeakenChain acc ku γu Δu (Δ ++ [match s with | .impI _ α => α | _ => .var 0])
        | .impE u₀ u₁ =>
            let Δ₀ := ctxMap.getD u₀ []
            let k₀ := idxMap.getD u₀ 0
            let f₀ := (prev.getD u₀ (.var 0, [])).1
            let Δ₁ := ctxMap.getD u₁ []
            let k₁ := idxMap.getD u₁ 0
            let f₁ := (prev.getD u₁ (.var 0, [])).1
            let w0 := emitWeakenChain acc k₀ f₀ Δ₀ Δ
            let w1 := emitWeakenChain w0.1 k₁ f₁ Δ₁ Δ
            let mpOp := emitLiftMP w1.1 f₁ nd.1 Δ
            let m1 := emitPushMP mpOp.1 mpOp.2 w0.2
            emitPushMP m1.1 m1.2 w1.2
      compileNMToHilbRaw Γ ss (prev ++ [nd]) res.1 (idxMap ++ [res.2]) (ctxMap ++ [Δ])

private theorem compileNMToHilbRaw_spec (Γ : List ImpForm) :
    ∀ (steps : List NMStep) (prev : List NMNode) (acc : List IPCImpStep)
      (idxMap : List Nat) (ctxMap : List (List ImpForm)),
      nmStepsValid prev steps = true →
      (∀ nd ∈ prev, ∀ α ∈ nd.2, ∃ nd' ∈ prev, nd'.1 = α) →
      ipcImpStepsValid Γ [] acc = true →
      idxMap.length = prev.length →
      ctxMap.length = prev.length →
      (∀ i < prev.length,
        let nd := prev.getD i (.var 0, [])
        let Δ := ctxMap.getD i []
        Δ = dedupImp (nd.2.filter (fun θ => !decide (θ ∈ Γ))) ∧
        idxMap.getD i 0 < acc.length ∧
        (ipcImpRun [] acc).getD (idxMap.getD i 0) (.var 0) = impChain Δ nd.1) →
      let total := prev.length + steps.length
      let out := compileNMToHilbRaw Γ steps prev acc idxMap ctxMap
      out.1.length ≤ acc.length + steps.length * (100 * (total + 1) * (total + 1) + 10) ∧
      (acc ≠ [] → out.1 ≠ []) ∧
      (steps ≠ [] → out.1 ≠ []) ∧
      ipcImpStepsValid Γ [] out.1 = true ∧
      out.2.1.length = total ∧
      out.2.2.length = total ∧
      ∀ i < total,
        let nd := (nmRun prev steps).getD i (.var 0, [])
        let Δ := out.2.2.getD i []
        Δ = dedupImp (nd.2.filter (fun θ => !decide (θ ∈ Γ))) ∧
        out.2.1.getD i 0 < out.1.length ∧
        (ipcImpRun [] out.1).getD (out.2.1.getD i 0) (.var 0) = impChain Δ nd.1
  | [], prev, acc, idxMap, ctxMap, _, _, hacc, hlenI, hlenC, hinv => by
      dsimp only [compileNMToHilbRaw, nmRun]
      refine ⟨by simp, fun h => h, fun h => False.elim (h rfl), hacc, hlenI, hlenC,
        fun i hi => hinv i (by simpa using hi)⟩
  | s :: ss, prev, acc, idxMap, ctxMap, hv, hsubF, hacc, hlenI, hlenC, hinv => by
      rw [nmStepsValid, Bool.and_eq_true] at hv
      set nd := s.node prev
      set Δ := dedupImp (nd.2.filter (fun θ => !decide (θ ∈ Γ)))
      have hΔ_len : Δ.length ≤ prev.length + 1 := by
        have hlen_nd : (nd.1 :: prev.map Prod.fst).length = prev.length + 1 := by simp
        rw [← hlen_nd]
        apply length_le_of_nodup_sub Δ (nd.1 :: prev.map Prod.fst) (dedupImp_nodup _)
        intro θ hθ
        have hmem := (List.mem_filter.mp (dedupImp_mem.mp hθ)).1
        cases s with
        | leaf α =>
            dsimp only [nd, NMStep.node] at hmem ⊢
            obtain rfl := List.mem_singleton.mp hmem
            exact List.mem_cons_self
        | impI u α =>
            dsimp only [NMStep.isValid] at hv
            have hu : u < prev.length := of_decide_eq_true hv.1
            dsimp only [nd, NMStep.node] at hmem
            have hm' := (List.mem_filter.mp hmem).1
            have hprev_mem : prev.getD u (.var 0, []) ∈ prev := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
              exact List.getElem_mem hu
            obtain ⟨nd', hnd', rfl⟩ := hsubF _ hprev_mem θ hm'
            exact List.mem_cons_of_mem _ (List.mem_map_of_mem hnd')
        | impE u₀ u₁ =>
            simp only [NMStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
            rcases hv.1 with ⟨⟨hu₀, hu₁⟩, hm⟩
            dsimp only [nd, NMStep.node] at hmem
            cases heq : (prev.getD u₀ (.var 0, [])).1 with
            | var _ => rw [heq] at hm; cases hm
            | imp a b =>
                rw [heq] at hmem
                rcases List.mem_append.mp hmem with hL | hR
                · have hmem₀ : prev.getD u₀ (.var 0, []) ∈ prev := by
                    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu₀,
                      Option.getD_some]
                    exact List.getElem_mem hu₀
                  obtain ⟨nd', hnd', rfl⟩ := hsubF _ hmem₀ θ hL
                  exact List.mem_cons_of_mem _ (List.mem_map_of_mem hnd')
                · have hmem₁ : prev.getD u₁ (.var 0, []) ∈ prev := by
                    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu₁,
                      Option.getD_some]
                    exact List.getElem_mem hu₁
                  obtain ⟨nd', hnd', rfl⟩ := hsubF _ hmem₁ θ hR
                  exact List.mem_cons_of_mem _ (List.mem_map_of_mem hnd')
      have hres :
          let res :=
            match s with
            | .leaf α =>
                if decide (α ∈ Γ) then (acc ++ [IPCImpStep.hyp α], acc.length)
                else (acc ++ emitIdSteps acc.length α, acc.length + 4)
            | .impI u _ =>
                emitWeakenChain acc (idxMap.getD u 0) (prev.getD u (.var 0, [])).1
                  (ctxMap.getD u []) (Δ ++ [match s with | .impI _ α => α | _ => .var 0])
            | .impE u₀ u₁ =>
                let Δ₀ := ctxMap.getD u₀ []
                let k₀ := idxMap.getD u₀ 0
                let f₀ := (prev.getD u₀ (.var 0, [])).1
                let Δ₁ := ctxMap.getD u₁ []
                let k₁ := idxMap.getD u₁ 0
                let f₁ := (prev.getD u₁ (.var 0, [])).1
                let w0 := emitWeakenChain acc k₀ f₀ Δ₀ Δ
                let w1 := emitWeakenChain w0.1 k₁ f₁ Δ₁ Δ
                let mpOp := emitLiftMP w1.1 f₁ nd.1 Δ
                let m1 := emitPushMP mpOp.1 mpOp.2 w0.2
                emitPushMP m1.1 m1.2 w1.2
          res.1.length ≤ acc.length + (100 * (prev.length + ss.length + 2) *
            (prev.length + ss.length + 2) + 10) ∧
          (∃ ext, res.1 = acc ++ ext) ∧
          res.1 ≠ [] ∧
          ipcImpStepsValid Γ [] res.1 = true ∧
          res.2 < res.1.length ∧
          (ipcImpRun [] res.1).getD res.2 (.var 0) = impChain Δ nd.1 := by
        cases s with
        | leaf α =>
            by_cases hα : α ∈ Γ
            · have hpos_α : (decide (α ∈ Γ)) = true := decide_eq_true hα
              have hΔ_nil : Δ = [] := by
                have he : nd.2.filter (fun θ => !decide (θ ∈ Γ)) = [] := by
                  simp [nd, NMStep.node, hpos_α]
                simp [Δ, he, dedupImp]
              have hv_hyp : (IPCImpStep.hyp α).isValid Γ (ipcImpRun [] acc) = true := hpos_α
              have hv1 : ipcImpStepsValid Γ [] (acc ++ [.hyp α]) = true := by
                rw [ipcImpStepsValid_append, hacc, Bool.true_and]
                rw [ipcImpStepsValid_cons_eq, hv_hyp]; rfl
              have hf1 : (ipcImpRun [] (acc ++ [.hyp α])).getD acc.length (.var 0) = α := by
                have hl : (ipcImpRun [] acc).length = acc.length := by simp [ipcImpRun_length]
                rw [ipcImpRun_append]
                simp [List.getD_eq_getElem?_getD, hl, ipcImpRun, IPCImpStep.formula]
              simp only [hpos_α, ↓reduceIte]
              refine ⟨by simp, ⟨[.hyp α], rfl⟩, by simp, hv1, by simp, ?_⟩
              rw [hΔ_nil, impChain_nil, hf1]; rfl
            · have hneg_α : (decide (α ∈ Γ)) = false := decide_eq_false hα
              have hΔ_sing : Δ = [α] := by
                have he : nd.2.filter (fun θ => !decide (θ ∈ Γ)) = [α] := by
                  simp [nd, NMStep.node, hneg_α]
                simp [Δ, he, dedupImp]
              have hid := emitIdSteps_spec Γ acc hacc α
              simp only [hneg_α, Bool.false_eq_true, ↓reduceIte]
              refine ⟨by rw [List.length_append, hid.1]; omega,
                ⟨emitIdSteps acc.length α, rfl⟩,
                by intro he; have h := congrArg List.length he; rw [List.length_append, hid.1] at h; simp at h,
                hid.2.1, by rw [List.length_append, hid.1]; omega, ?_⟩
              rw [hΔ_sing, impChain_cons, impChain_nil]
              simpa [List.length_append, hid.1, nd, NMStep.node] using hid.2.2
        | impI u α =>
            dsimp only [NMStep.isValid] at hv
            have hu : u < prev.length := of_decide_eq_true hv.1
            have hiu := hinv u hu
            set Δu := ctxMap.getD u []
            set ku := idxMap.getD u 0
            set γu := (prev.getD u (.var 0, [])).1
            have hΔu_len : Δu.length ≤ prev.length := by
              rw [← List.length_map (f := Prod.fst)]
              apply length_le_of_nodup_sub Δu (prev.map Prod.fst) (hiu.1 ▸ dedupImp_nodup _)
              intro θ hθ; rw [hiu.1] at hθ
              have hm' := (List.mem_filter.mp (dedupImp_mem.mp hθ)).1
              have hpm : prev.getD u (.var 0, []) ∈ prev := by
                simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
                exact List.getElem_mem hu
              obtain ⟨nd', hnd', rfl⟩ := hsubF _ hpm θ hm'
              exact List.mem_map_of_mem hnd'
            have hsub_u : ∀ x ∈ Δu, x ∈ Δ ++ [α] := by
              intro x hx
              rw [hiu.1] at hx
              have hf := List.mem_filter.mp (dedupImp_mem.mp hx)
              by_cases hxa : x = α
              · exact List.mem_append_right _ (hxa ▸ List.mem_cons_self)
              · apply List.mem_append_left
                apply dedupImp_mem.mpr
                exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hf.1, decide_eq_true hxa⟩, hf.2⟩
            have hw := emitWeakenChain_spec Γ acc hacc ku γu Δu (Δ ++ [α]) hsub_u hiu.2.1 hiu.2.2
            set res := emitWeakenChain acc ku γu Δu (Δ ++ [α])
            rcases hw with ⟨hlen_w, ⟨ext_w, hext_w⟩, hv_w, hk_w, hf_w⟩
            have hne_w : res.1 ≠ [] := by
              intro he; rw [he] at hk_w; exact Nat.not_lt_zero _ hk_w
            have hbound : res.1.length ≤ acc.length + (100 * (prev.length + ss.length + 2) *
                (prev.length + ss.length + 2) + 10) := by
              have h1 : (Δ ++ [α]).length ≤ prev.length + 2 := by simp; omega
              have h2 : Δu.length * (28 * (Δ ++ [α]).length + 12) ≤
                  prev.length * (28 * (prev.length + 2) + 12) :=
                Nat.mul_le_mul hΔu_len (by omega)
              have h3 : prev.length * (28 * (prev.length + 2) + 12) + 2 * (prev.length + 2) ≤
                  100 * (prev.length + ss.length + 2) * (prev.length + ss.length + 2) := by
                nlinarith
              omega
            refine ⟨hbound, ⟨ext_w, hext_w⟩, hne_w, hv_w, hk_w, ?_⟩
            rw [hf_w, impChain_append]; rfl
        | impE u₀ u₁ =>
            simp only [NMStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
            rcases hv.1 with ⟨⟨hu₀, hu₁⟩, hm⟩
            have hi0 := hinv u₀ hu₀
            have hi1 := hinv u₁ hu₁
            set Δ₀ := ctxMap.getD u₀ []
            set k₀ := idxMap.getD u₀ 0
            set f₀ := (prev.getD u₀ (.var 0, [])).1
            set Δ₁ := ctxMap.getD u₁ []
            set k₁ := idxMap.getD u₁ 0
            set f₁ := (prev.getD u₁ (.var 0, [])).1
            have hΔ0_len : Δ₀.length ≤ prev.length := by
              rw [← List.length_map (f := Prod.fst)]
              apply length_le_of_nodup_sub Δ₀ (prev.map Prod.fst) (hi0.1 ▸ dedupImp_nodup _)
              intro θ hθ; rw [hi0.1] at hθ
              have hm' := (List.mem_filter.mp (dedupImp_mem.mp hθ)).1
              have hpm : prev.getD u₀ (.var 0, []) ∈ prev := by
                simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu₀, Option.getD_some]
                exact List.getElem_mem hu₀
              obtain ⟨nd', hnd', rfl⟩ := hsubF _ hpm θ hm'
              exact List.mem_map_of_mem hnd'
            have hΔ1_len : Δ₁.length ≤ prev.length := by
              rw [← List.length_map (f := Prod.fst)]
              apply length_le_of_nodup_sub Δ₁ (prev.map Prod.fst) (hi1.1 ▸ dedupImp_nodup _)
              intro θ hθ; rw [hi1.1] at hθ
              have hm' := (List.mem_filter.mp (dedupImp_mem.mp hθ)).1
              have hpm : prev.getD u₁ (.var 0, []) ∈ prev := by
                simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu₁, Option.getD_some]
                exact List.getElem_mem hu₁
              obtain ⟨nd', hnd', rfl⟩ := hsubF _ hpm θ hm'
              exact List.mem_map_of_mem hnd'
            cases heq : f₀ with
            | var _ => rw [heq] at hm; cases hm
            | imp a b =>
                have ha : f₁ = a := of_decide_eq_true (by rw [heq] at hm; exact hm)
                have hf0 : f₀ = .imp a b := heq
                have heq' : (prev.getD u₀ (.var 0, [])).1 = .imp a b := heq
                have hnd_eq : nd = (b, (prev.getD u₀ (.var 0, [])).2 ++ (prev.getD u₁ (.var 0, [])).2) := by
                  dsimp only [nd, NMStep.node]; rw [heq']
                have hsub0 : ∀ x ∈ Δ₀, x ∈ Δ := by
                  intro x hx; rw [hi0.1] at hx
                  have hf := List.mem_filter.mp (dedupImp_mem.mp hx)
                  apply dedupImp_mem.mpr; apply List.mem_filter.mpr
                  exact ⟨by rw [hnd_eq]; exact List.mem_append_left _ hf.1, hf.2⟩
                have hsub1 : ∀ x ∈ Δ₁, x ∈ Δ := by
                  intro x hx; rw [hi1.1] at hx
                  have hf := List.mem_filter.mp (dedupImp_mem.mp hx)
                  apply dedupImp_mem.mpr; apply List.mem_filter.mpr
                  exact ⟨by rw [hnd_eq]; exact List.mem_append_right _ hf.1, hf.2⟩
                have hw0 := emitWeakenChain_spec Γ acc hacc k₀ f₀ Δ₀ Δ hsub0 hi0.2.1 hi0.2.2
                set w0 := emitWeakenChain acc k₀ f₀ Δ₀ Δ
                rcases hw0 with ⟨hlen_w0, ⟨ext_w0, hext_w0⟩, hv_w0, hk_w0, hf_w0⟩
                have hk1_lt_w0 : k₁ < w0.1.length := by
                  have : acc.length ≤ w0.1.length := by rw [hext_w0, List.length_append]; omega
                  omega
                have hk1_f_w0 : (ipcImpRun [] w0.1).getD k₁ (.var 0) = impChain Δ₁ f₁ := by
                  have hl : (ipcImpRun [] acc).length = acc.length := by simp [ipcImpRun_length]
                  rw [hext_w0, ipcImpRun_append, ipcImpRun_getD_prefix _ _ (hl ▸ hi1.2.1), hi1.2.2]
                have hw1 := emitWeakenChain_spec Γ w0.1 hv_w0 k₁ f₁ Δ₁ Δ hsub1 hk1_lt_w0 hk1_f_w0
                set w1 := emitWeakenChain w0.1 k₁ f₁ Δ₁ Δ
                rcases hw1 with ⟨hlen_w1, ⟨ext_w1, hext_w1⟩, hv_w1, hk_w1, hf_w1⟩
                have hmp := emitLiftMP_spec Γ f₁ nd.1 Δ w1.1 hv_w1
                set mpOp := emitLiftMP w1.1 f₁ nd.1 Δ
                rcases hmp with ⟨hlen_mp, ⟨ext_mp, hext_mp⟩, hv_mp, hk_mp, hf_mp⟩
                have hw0_lt_mp : w0.2 < mpOp.1.length := by
                  have h1 : w0.1.length ≤ w1.1.length := by rw [hext_w1, List.length_append]; omega
                  have h2 : w1.1.length ≤ mpOp.1.length := by rw [hext_mp, List.length_append]; omega
                  omega
                have hw0_f_mp : (ipcImpRun [] mpOp.1).getD w0.2 (.var 0) = impChain Δ (.imp f₁ nd.1) := by
                  have hp1 : (ipcImpRun [] w1.1).getD w0.2 (.var 0) = (ipcImpRun [] w0.1).getD w0.2 (.var 0) := by
                    have hl : (ipcImpRun [] w0.1).length = w0.1.length := by simp [ipcImpRun_length]
                    rw [hext_w1, ipcImpRun_append, ipcImpRun_getD_prefix _ _ (hl ▸ hk_w0)]
                  have hp2 : (ipcImpRun [] mpOp.1).getD w0.2 (.var 0) = (ipcImpRun [] w1.1).getD w0.2 (.var 0) := by
                    have hl : (ipcImpRun [] w1.1).length = w1.1.length := by simp [ipcImpRun_length]
                    have : w0.2 < w1.1.length := by rw [hext_w1, List.length_append]; omega
                    rw [hext_mp, ipcImpRun_append, ipcImpRun_getD_prefix _ _ (hl ▸ this)]
                  rw [hp2, hp1, hf_w0, hf0, ha, hnd_eq]
                have hm1 := emitPushMP_spec Γ mpOp.1 hv_mp hk_mp hf_mp hw0_lt_mp hw0_f_mp
                set m1 := emitPushMP mpOp.1 mpOp.2 w0.2
                have hw1_lt_m1 : w1.2 < m1.1.length := by
                  have : w1.1.length ≤ mpOp.1.length := by rw [hext_mp, List.length_append]; omega
                  rw [hm1.1]; omega
                have hw1_f_m1 : (ipcImpRun [] m1.1).getD w1.2 (.var 0) = impChain Δ f₁ := by
                  have hp1 : (ipcImpRun [] mpOp.1).getD w1.2 (.var 0) = (ipcImpRun [] w1.1).getD w1.2 (.var 0) := by
                    have hl : (ipcImpRun [] w1.1).length = w1.1.length := by simp [ipcImpRun_length]
                    rw [hext_mp, ipcImpRun_append, ipcImpRun_getD_prefix _ _ (hl ▸ hk_w1)]
                  have hp2 : (ipcImpRun [] m1.1).getD w1.2 (.var 0) = (ipcImpRun [] mpOp.1).getD w1.2 (.var 0) := by
                    have hl : (ipcImpRun [] mpOp.1).length = mpOp.1.length := by simp [ipcImpRun_length]
                    have : w1.2 < mpOp.1.length := by rw [hext_mp, List.length_append]; omega
                    rw [show m1.1 = mpOp.1 ++ _ from rfl, ipcImpRun_append,
                      ipcImpRun_getD_prefix _ _ (hl ▸ this)]
                  rw [hp2, hp1, hf_w1]
                have hm2 := emitPushMP_spec Γ m1.1 hm1.2.1 (by rw [hm1.1, hm1.2.2.1]; omega)
                  hm1.2.2.2 hw1_lt_m1 hw1_f_m1
                set m2 := emitPushMP m1.1 m1.2 w1.2
                have hne_m2 : m2.1 ≠ [] := by
                  intro he
                  have hlen := congrArg List.length he
                  rw [hm2.1] at hlen
                  simp at hlen
                have hbound : m2.1.length ≤ acc.length + (100 * (prev.length + ss.length + 2) *
                    (prev.length + ss.length + 2) + 10) := by
                  have hP : 2 * Δ.length + Δ₀.length * (28 * Δ.length + 12) ≤
                      2 * (prev.length + 1) + prev.length * (28 * (prev.length + 1) + 12) :=
                    Nat.add_le_add (by omega) (Nat.mul_le_mul hΔ0_len (by omega))
                  have hQ : 2 * Δ.length + Δ₁.length * (28 * Δ.length + 12) ≤
                      2 * (prev.length + 1) + prev.length * (28 * (prev.length + 1) + 12) :=
                    Nat.add_le_add (by omega) (Nat.mul_le_mul hΔ1_len (by omega))
                  have hR : 18 * Δ.length + 5 ≤ 18 * (prev.length + 1) + 5 := by omega
                  rw [hm2.1, hm1.1]
                  nlinarith
                have hm2_ext : ∃ ext, m2.1 = acc ++ ext := by
                  refine ⟨ext_w0 ++ ext_w1 ++ ext_mp ++ [.mp mpOp.2 w0.2] ++ [.mp m1.2 w1.2], ?_⟩
                  have he1 : m2.1 = m1.1 ++ [.mp m1.2 w1.2] := rfl
                  have he2 : m1.1 = mpOp.1 ++ [.mp mpOp.2 w0.2] := rfl
                  rw [he1, he2, hext_mp, hext_w1, hext_w0]
                  simp only [List.append_assoc]
                change m2.1.length ≤ _ ∧ (∃ ext, m2.1 = acc ++ ext) ∧ m2.1 ≠ [] ∧
                  ipcImpStepsValid Γ [] m2.1 = true ∧ m2.2 < m2.1.length ∧
                  (ipcImpRun [] m2.1).getD m2.2 (.var 0) = impChain Δ nd.1
                exact ⟨hbound, hm2_ext, hne_m2, hm2.2.1, by rw [hm2.1, hm2.2.2.1]; omega, hm2.2.2.2⟩
      rcases hres with ⟨hres_len, ⟨ext_res, hext_res⟩, hres_ne, hres_v, hk'_lt, hk'_f⟩
      set res :=
        match s with
        | .leaf α =>
            if decide (α ∈ Γ) then (acc ++ [IPCImpStep.hyp α], acc.length)
            else (acc ++ emitIdSteps acc.length α, acc.length + 4)
        | .impI u _ =>
            emitWeakenChain acc (idxMap.getD u 0) (prev.getD u (.var 0, [])).1
              (ctxMap.getD u []) (Δ ++ [match s with | .impI _ α => α | _ => .var 0])
        | .impE u₀ u₁ =>
            let Δ₀ := ctxMap.getD u₀ []
            let k₀ := idxMap.getD u₀ 0
            let f₀ := (prev.getD u₀ (.var 0, [])).1
            let Δ₁ := ctxMap.getD u₁ []
            let k₁ := idxMap.getD u₁ 0
            let f₁ := (prev.getD u₁ (.var 0, [])).1
            let w0 := emitWeakenChain acc k₀ f₀ Δ₀ Δ
            let w1 := emitWeakenChain w0.1 k₁ f₁ Δ₁ Δ
            let mpOp := emitLiftMP w1.1 f₁ nd.1 Δ
            let m1 := emitPushMP mpOp.1 mpOp.2 w0.2
            emitPushMP m1.1 m1.2 w1.2
      have hsubF' : ∀ nd₁ ∈ prev ++ [nd], ∀ θ ∈ nd₁.2, ∃ nd' ∈ prev ++ [nd], nd'.1 = θ := by
        intro nd₁ hnd₁ θ hθ
        rcases List.mem_append.mp hnd₁ with h1 | h2
        · obtain ⟨nd', hnd', rfl⟩ := hsubF nd₁ h1 θ hθ
          exact ⟨nd', List.mem_append_left _ hnd', rfl⟩
        · obtain rfl := List.mem_singleton.mp h2
          cases s with
          | leaf β =>
              dsimp only [nd, NMStep.node] at hθ
              obtain rfl := List.mem_singleton.mp hθ
              exact ⟨(θ, [θ]), List.mem_append_right _ List.mem_cons_self, rfl⟩
          | impI u β =>
              dsimp only [NMStep.isValid] at hv
              have hu : u < prev.length := of_decide_eq_true hv.1
              dsimp only [nd, NMStep.node] at hθ
              have hθ' := (List.mem_filter.mp hθ).1
              have hmem : prev.getD u (.var 0, []) ∈ prev := by
                simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
                exact List.getElem_mem hu
              obtain ⟨nd', hnd', rfl⟩ := hsubF _ hmem θ hθ'
              exact ⟨nd', List.mem_append_left _ hnd', rfl⟩
          | impE u₀ u₁ =>
              simp only [NMStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
              rcases hv.1 with ⟨⟨hu₀, hu₁⟩, _⟩
              dsimp only [nd, NMStep.node] at hθ
              cases heq : (prev.getD u₀ (.var 0, [])).1 with
              | var _ => rw [heq] at hv; cases hv.1.2
              | imp a b =>
                  rw [heq] at hθ
                  rcases List.mem_append.mp hθ with hL | hR
                  · have hmem : prev.getD u₀ (.var 0, []) ∈ prev := by
                      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu₀, Option.getD_some]
                      exact List.getElem_mem hu₀
                    obtain ⟨nd', hnd', rfl⟩ := hsubF _ hmem θ hL
                    exact ⟨nd', List.mem_append_left _ hnd', rfl⟩
                  · have hmem : prev.getD u₁ (.var 0, []) ∈ prev := by
                      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu₁, Option.getD_some]
                      exact List.getElem_mem hu₁
                    obtain ⟨nd', hnd', rfl⟩ := hsubF _ hmem θ hR
                    exact ⟨nd', List.mem_append_left _ hnd', rfl⟩
      have hlenI' : (idxMap ++ [res.2]).length = (prev ++ [nd]).length := by simp [hlenI]
      have hlenC' : (ctxMap ++ [Δ]).length = (prev ++ [nd]).length := by simp [hlenC]
      have hinv' : ∀ i < (prev ++ [nd]).length,
          let nd₁ := (prev ++ [nd]).getD i (.var 0, [])
          let Δ₁ := (ctxMap ++ [Δ]).getD i []
          Δ₁ = dedupImp (nd₁.2.filter (fun θ => !decide (θ ∈ Γ))) ∧
          (idxMap ++ [res.2]).getD i 0 < res.1.length ∧
          (ipcImpRun [] res.1).getD ((idxMap ++ [res.2]).getD i 0) (.var 0) = impChain Δ₁ nd₁.1 := by
        intro i hi
        rw [List.length_append, List.length_singleton] at hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · have hprev_i : (prev ++ [nd]).getD i (.var 0, []) = prev.getD i (.var 0, []) := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          have hctx_i : (ctxMap ++ [Δ]).getD i [] = ctxMap.getD i [] := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlenC ▸ hlt)]
          have hidx_i : (idxMap ++ [res.2]).getD i 0 = idxMap.getD i 0 := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlenI ▸ hlt)]
          have hi0 := hinv i hlt
          have hpref : (ipcImpRun [] res.1).getD (idxMap.getD i 0) (.var 0) =
              (ipcImpRun [] acc).getD (idxMap.getD i 0) (.var 0) := by
            have hl : (ipcImpRun [] acc).length = acc.length := by simp [ipcImpRun_length]
            rw [hext_res, ipcImpRun_append, ipcImpRun_getD_prefix _ _ (hl ▸ hi0.2.1)]
          have hlt_res : idxMap.getD i 0 < res.1.length := by
            rw [hext_res, List.length_append]; omega
          rw [hprev_i, hctx_i, hidx_i, hpref]
          exact ⟨hi0.1, hlt_res, hi0.2.2⟩
        · have hprev_i : (prev ++ [nd]).getD prev.length (.var 0, []) = nd := by
            simp [List.getD_eq_getElem?_getD]
          have hctx_i : (ctxMap ++ [Δ]).getD prev.length [] = Δ := by
            simp [List.getD_eq_getElem?_getD, hlenC]
          have hidx_i : (idxMap ++ [res.2]).getD prev.length 0 = res.2 := by
            simp [List.getD_eq_getElem?_getD, hlenI]
          rw [hprev_i, hctx_i, hidx_i]
          exact ⟨rfl, hk'_lt, hk'_f⟩
      have ih := compileNMToHilbRaw_spec Γ ss (prev ++ [nd]) res.1 (idxMap ++ [res.2]) (ctxMap ++ [Δ])
        hv.2 hsubF' hres_v hlenI' hlenC' hinv'
      dsimp only [compileNMToHilbRaw]
      set out := compileNMToHilbRaw Γ ss (prev ++ [nd]) res.1 (idxMap ++ [res.2]) (ctxMap ++ [Δ])
      rcases ih with ⟨hlen_ss, hne_res, _, hv_ss, hlen_out1, hlen_out2, hinv_ss⟩
      have htot : (prev ++ [nd]).length + ss.length = prev.length + (s :: ss).length := by
        rw [List.length_append, List.length_singleton, List.length_cons]; omega
      refine ⟨?_, fun _ => hne_res hres_ne, fun _ => hne_res hres_ne, hv_ss,
        htot ▸ hlen_out1, htot ▸ hlen_out2, fun i hi => hinv_ss i (htot ▸ hi)⟩
      rw [htot] at hlen_ss
      have h1 : res.1.length + ss.length * (100 * (prev.length + (s :: ss).length + 1) *
          (prev.length + (s :: ss).length + 1) + 10) ≤
          acc.length + (s :: ss).length * (100 * (prev.length + (s :: ss).length + 1) *
          (prev.length + (s :: ss).length + 1) + 10) := by
        rw [List.length_cons]
        have heq_t : prev.length + (ss.length + 1) + 1 = prev.length + ss.length + 2 := by omega
        rw [heq_t, Nat.add_mul, Nat.one_mul]
        omega
      exact Nat.le_trans hlen_ss h1

private theorem nmImpDAG_to_ipcImpFrege_wrap_spec {Γ : List ImpForm} {goal : ImpForm}
    (π : NMImpDAG Γ goal) :
    let out := compileNMToHilbRaw Γ π.steps [] [] [] []
    let klast := out.2.1.getD (π.steps.length - 1) 0
    let steps := out.1 ++ emitIdSteps out.1.length goal ++ [.mp (out.1.length + 4) klast]
    ipcImpStepsValid Γ [] steps = true ∧
    (ipcImpRun [] steps).getD (steps.length - 1) (.var 0) = goal := by
  intro out klast steps
  have hspec := compileNMToHilbRaw_spec Γ π.steps [] [] [] [] π.valid
    (fun _ h => False.elim (List.not_mem_nil h)) rfl rfl rfl
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlast_node := hspec.2.2.2.2.2.2 (π.steps.length - 1) (by simpa using Nat.sub_lt hpos Nat.one_pos)
  dsimp only at hlast_node
  have hΔ_nil : (out.2.2.getD (π.steps.length - 1) []) = [] := by
    rw [hlast_node.1]
    have hfilt : ((nmRun [] π.steps).getD (π.steps.length - 1) (.var 0, [])).2.filter
        (fun θ => !decide (θ ∈ Γ)) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro θ hθ
      have hm := List.mem_filter.mp hθ
      simp [decide_eq_true (π.last_hyps θ hm.1)] at hm
    rw [hfilt]; rfl
  have hlt_kl : klast < out.1.length := hlast_node.2.1
  have hkl_goal : (ipcImpRun [] out.1).getD klast (.var 0) = goal := by
    rw [hlast_node.2.2, hΔ_nil, impChain_nil, π.last_form]
  have hid := emitIdSteps_spec Γ out.1 hspec.2.2.2.1 goal
  let acc1 := out.1 ++ emitIdSteps out.1.length goal
  have hlen1 : acc1.length = out.1.length + 5 := by simp [acc1, hid.1]
  have hk_lt1 : out.1.length + 4 < acc1.length := by omega
  have hkl_lt1 : klast < acc1.length := by omega
  have hkl_f1 : (ipcImpRun [] acc1).getD klast (.var 0) = goal := by
    have hl : (ipcImpRun [] out.1).length = out.1.length := by simp [ipcImpRun_length]
    rw [show acc1 = out.1 ++ emitIdSteps out.1.length goal from rfl, ipcImpRun_append,
      ipcImpRun_getD_prefix _ _ (hl ▸ hlt_kl), hkl_goal]
  have hid_f : (ipcImpRun [] acc1).getD (out.1.length + 4) (.var 0) = .imp goal goal := by
    simpa [acc1, hid.1] using hid.2.2
  have hmp := emitPushMP_spec Γ acc1 hid.2.1 hk_lt1 hid_f hkl_lt1 hkl_f1
  have hlen_all : steps.length - 1 = acc1.length := by simp [steps, acc1, hid.1]
  refine ⟨?_, ?_⟩
  · simpa [steps, emitPushMP, acc1, List.append_assoc] using hmp.2.1
  · rw [hlen_all]; simpa [steps, emitPushMP, acc1, List.append_assoc] using hmp.2.2.2

/-- **Polynomial Simulation (`NM_→ ≤_p IPC_→`):**
every DAG-like `NMImpDAG Γ goal` derivation with `t = π.lines` lines translates into a
Hilbert-style `IPCImpFrege Γ goal` derivation with at most
`t * (100 * (t + 1)^2 + 10) + 6` lines. -/
def nmImpDAG_to_ipcImpFrege {Γ : List ImpForm} {goal : ImpForm} (π : NMImpDAG Γ goal) :
    IPCImpFrege Γ goal :=
  let out := compileNMToHilbRaw Γ π.steps [] [] [] []
  let klast := out.2.1.getD (π.steps.length - 1) 0
  have hwrap := nmImpDAG_to_ipcImpFrege_wrap_spec π
  { steps := out.1 ++ emitIdSteps out.1.length goal ++ [.mp (out.1.length + 4) klast]
    valid := hwrap.1
    nonempty := by intro he; simp at he
    last_form := hwrap.2 }

/-- Cubic line-count bound for `nmImpDAG_to_ipcImpFrege`:
`lines ≤ π.lines * (100 * (π.lines + 1)^2 + 10) + 6`. -/
theorem nmImpDAG_to_ipcImpFrege_lines_le {Γ : List ImpForm} {goal : ImpForm}
    (π : NMImpDAG Γ goal) :
    (nmImpDAG_to_ipcImpFrege π).lines ≤
      π.lines * (100 * (π.lines + 1) * (π.lines + 1) + 10) + 6 := by
  have hspec := compileNMToHilbRaw_spec Γ π.steps [] [] [] [] π.valid
    (fun _ h => False.elim (List.not_mem_nil h)) rfl rfl rfl
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
  have h1 := hspec.1
  simp only [List.length_nil, Nat.zero_add] at h1
  dsimp only [nmImpDAG_to_ipcImpFrege, IPCImpFrege.lines, NMImpDAG.lines]
  rw [List.length_append, List.length_append, List.length_singleton,
    (emitIdSteps_spec Γ _ hspec.2.2.2.1 goal).1]
  omega

end PNP.IntuitionisticFrege
