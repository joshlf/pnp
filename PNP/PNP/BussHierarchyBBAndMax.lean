/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 / MIT license; see LICENSE-APACHE and LICENSE-MIT.
-/
import PNP.BussHierarchyWitnessingCore

/-!
# Relativized Bounded Collection (`BBΣⁱ_b(α)`, `BBΠⁱ_b(α)`) and Formal `Σⁱ_b(α)-MAX`

This module establishes bounded collection and `Σⁱ_b(α)` maximization across every level `i ≥ 1`
of the arbitrary-level single-sorted relativized Buss Bounded Arithmetic hierarchy `Sⁱ₂(α)` /
`Tⁱ₂(α)` (continuing to Buss `Contemp. Math.` 106, 1990 conservation and KPT `APAL` 52, 1991
collapses in `PNP.BussHierarchyConservationBB`):

1. **Bounded Collection `Sⁱ₂(α) ⊢ BBΣⁱ_b(α)` (`∀ i ≥ 1`) & `Sⁱ⁺¹₂(α) ⊢ BBΠⁱ_b(α)`:**
   - `s2i_proves_bbSigmaB_i_seq`, `fullS2i_proves_bbSigmaB_i`, `s2i_succ_proves_bbPiB_i_seq`, and
     `fullS2i_succ_proves_bbPiB_i` derive sharply bounded collection inside `Sⁱ₂(α)` via
     `Σⁱ_b(α)-PIND` using `relPadAppendTerm` / `relSeqGetTerm`.
2. **Dual Negation Rules & `Tⁱ₂(α) ⊢ Σⁱ_b(α)-MAX` (`∀ i ≥ 1`):**
   - `lkb_relDualNegK_rules` establishes syntactic introduction/elimination rules for `relDualNegK`
     inside `RelLKBProof mode (i + 1) indLvl`, and `ti2Conserv_proves_relSigmaKb_max` proves the
     `Σⁱ_b(α)` maximization principle inside `Tⁱ₂(α)`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BussHierarchyBBAndMax

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.RelativizedBoundedArithmetic hiding consEnv_succ
open PNP.BoundedArithmeticCollapseCore
open PNP.BoundedArithmeticCollapseWitnessing
open PNP.BoundedArithHierarchyCore
open PNP.RelativizedS22AndT22Calculi
open PNP.BussHierarchyArbitraryLevel
open PNP.BussHierarchyOracleAlgebra
open PNP.BussHierarchyWitnessing

/-! ## Section 0: Substitution, Renaming, and Sequent Helpers for `RelBussForm` -/

/-- Renaming composition for `RelPV1Term`. -/
theorem relPV1Term_rename_rename {a b c : Nat} (r₁ : Fin a → Fin b) (r₂ : Fin b → Fin c) :
    ∀ t : RelPV1Term a, (t.rename r₁).rename r₂ = t.rename (fun i => r₂ (r₁ i))
  | .var _ => rfl
  | .app _ args => congrArg (RelPV1Term.app _) (funext fun i => relPV1Term_rename_rename r₁ r₂ (args i))

private theorem relPV1Term_rename_subst {a b c : Nat} (σ : Fin a → RelPV1Term b) (r : Fin b → Fin c) :
    ∀ t : RelPV1Term a, (t.subst σ).rename r = t.subst (fun i => (σ i).rename r)
  | .var _ => rfl
  | .app _ args => congrArg (RelPV1Term.app _) (funext fun i => relPV1Term_rename_subst σ r (args i))

/-- Substitution-after-renaming composition for `RelPV1Term`. -/
theorem relPV1Term_subst_rename {a b c : Nat} (r : Fin a → Fin b) (σ : Fin b → RelPV1Term c) :
    ∀ t : RelPV1Term a, (t.rename r).subst σ = t.subst (fun i => σ (r i))
  | .var _ => rfl
  | .app _ args => congrArg (RelPV1Term.app _) (funext fun i => relPV1Term_subst_rename r σ (args i))

private theorem relPV1Term_subst_subst {a b c : Nat} (σ₁ : Fin a → RelPV1Term b)
    (σ₂ : Fin b → RelPV1Term c) :
    ∀ t : RelPV1Term a, (t.subst σ₁).subst σ₂ = t.subst (fun i => (σ₁ i).subst σ₂)
  | .var _ => rfl
  | .app _ args => congrArg (RelPV1Term.app _) (funext fun i => relPV1Term_subst_subst σ₁ σ₂ (args i))

/-- Variable-only substitution equals renaming on `RelPV1Term`. -/
theorem relPV1Term_subst_var {a b : Nat} (r : Fin a → Fin b) :
    ∀ t : RelPV1Term a, t.subst (fun i => .var (r i)) = t.rename r
  | .var _ => rfl
  | .app _ args => congrArg (RelPV1Term.app _) (funext fun i => relPV1Term_subst_var r (args i))

private theorem relPV1Term_subst_id {ctx : Nat} :
    ∀ t : RelPV1Term ctx, t.subst RelPV1Term.var = t
  | .var _ => rfl
  | .app _ args => congrArg (RelPV1Term.app _) (funext fun i => relPV1Term_subst_id (args i))

private theorem relPV1Term_rename_id {ctx : Nat} :
    ∀ t : RelPV1Term ctx, t.rename id = t
  | .var _ => rfl
  | .app _ args => congrArg (RelPV1Term.app _) (funext fun i => relPV1Term_rename_id (args i))

/-- Renaming composition for `RelBussForm`. -/
theorem relBussForm_rename_rename {a b c : Nat} (r₁ : Fin a → Fin b)
    (r₂ : Fin b → Fin c) :
    ∀ φ : RelBussForm a, (φ.rename r₁).rename r₂ = φ.rename (fun i => r₂ (r₁ i))
  | .bot => rfl
  | .top => rfl
  | .eq t₁ t₂ => congrArg₂ RelBussForm.eq
      (relPV1Term_rename_rename r₁ r₂ t₁) (relPV1Term_rename_rename r₁ r₂ t₂)
  | .le t₁ t₂ => congrArg₂ RelBussForm.le
      (relPV1Term_rename_rename r₁ r₂ t₁) (relPV1Term_rename_rename r₁ r₂ t₂)
  | .neg φ => congrArg RelBussForm.neg (relBussForm_rename_rename r₁ r₂ φ)
  | .conj φ ψ => congrArg₂ RelBussForm.conj
      (relBussForm_rename_rename r₁ r₂ φ) (relBussForm_rename_rename r₁ r₂ ψ)
  | .disj φ ψ => congrArg₂ RelBussForm.disj
      (relBussForm_rename_rename r₁ r₂ φ) (relBussForm_rename_rename r₁ r₂ ψ)
  | .impl φ ψ => congrArg₂ RelBussForm.impl
      (relBussForm_rename_rename r₁ r₂ φ) (relBussForm_rename_rename r₁ r₂ ψ)
  | .exB t φ => by
      simp only [RelBussForm.rename, relPV1Term_rename_rename r₁ r₂ t]
      rw [relBussForm_rename_rename (liftRen r₁) (liftRen r₂) φ]
      congr 2; funext j; cases j using Fin.cases <;> rfl
  | .allB t φ => by
      simp only [RelBussForm.rename, relPV1Term_rename_rename r₁ r₂ t]
      rw [relBussForm_rename_rename (liftRen r₁) (liftRen r₂) φ]
      congr 2; funext j; cases j using Fin.cases <;> rfl
  | .exSharp t φ => by
      simp only [RelBussForm.rename, relPV1Term_rename_rename r₁ r₂ t]
      rw [relBussForm_rename_rename (liftRen r₁) (liftRen r₂) φ]
      congr 2; funext j; cases j using Fin.cases <;> rfl
  | .allSharp t φ => by
      simp only [RelBussForm.rename, relPV1Term_rename_rename r₁ r₂ t]
      rw [relBussForm_rename_rename (liftRen r₁) (liftRen r₂) φ]
      congr 2; funext j; cases j using Fin.cases <;> rfl

/-- Renaming-after-substitution composition for `RelBussForm`. -/
theorem relBussForm_rename_subst {a b c : Nat} (σ : Fin a → RelPV1Term b) (r : Fin b → Fin c) :
    ∀ φ : RelBussForm a, (φ.subst σ).rename r = φ.subst (fun i => (σ i).rename r)
  | .bot => rfl
  | .top => rfl
  | .eq t₁ t₂ => congrArg₂ RelBussForm.eq
      (relPV1Term_rename_subst σ r t₁) (relPV1Term_rename_subst σ r t₂)
  | .le t₁ t₂ => congrArg₂ RelBussForm.le
      (relPV1Term_rename_subst σ r t₁) (relPV1Term_rename_subst σ r t₂)
  | .neg φ => congrArg RelBussForm.neg (relBussForm_rename_subst σ r φ)
  | .conj φ ψ => congrArg₂ RelBussForm.conj
      (relBussForm_rename_subst σ r φ) (relBussForm_rename_subst σ r ψ)
  | .disj φ ψ => congrArg₂ RelBussForm.disj
      (relBussForm_rename_subst σ r φ) (relBussForm_rename_subst σ r ψ)
  | .impl φ ψ => congrArg₂ RelBussForm.impl
      (relBussForm_rename_subst σ r φ) (relBussForm_rename_subst σ r ψ)
  | .exB t φ => by
      simp only [RelBussForm.subst, RelBussForm.rename, relPV1Term_rename_subst σ r t]
      rw [relBussForm_rename_subst (liftRelSubst σ) (liftRen r) φ]
      congr 2; funext j; cases j using Fin.cases with
      | zero => rfl
      | succ k => simp only [liftRelSubst, liftRen, Fin.cases_succ, relPV1Term_rename_rename]
  | .allB t φ => by
      simp only [RelBussForm.subst, RelBussForm.rename, relPV1Term_rename_subst σ r t]
      rw [relBussForm_rename_subst (liftRelSubst σ) (liftRen r) φ]
      congr 2; funext j; cases j using Fin.cases with
      | zero => rfl
      | succ k => simp only [liftRelSubst, liftRen, Fin.cases_succ, relPV1Term_rename_rename]
  | .exSharp t φ => by
      simp only [RelBussForm.subst, RelBussForm.rename, relPV1Term_rename_subst σ r t]
      rw [relBussForm_rename_subst (liftRelSubst σ) (liftRen r) φ]
      congr 2; funext j; cases j using Fin.cases with
      | zero => rfl
      | succ k => simp only [liftRelSubst, liftRen, Fin.cases_succ, relPV1Term_rename_rename]
  | .allSharp t φ => by
      simp only [RelBussForm.subst, RelBussForm.rename, relPV1Term_rename_subst σ r t]
      rw [relBussForm_rename_subst (liftRelSubst σ) (liftRen r) φ]
      congr 2; funext j; cases j using Fin.cases with
      | zero => rfl
      | succ k => simp only [liftRelSubst, liftRen, Fin.cases_succ, relPV1Term_rename_rename]

/-- Substitution-after-renaming composition for `RelBussForm`. -/
theorem relBussForm_subst_rename {a b c : Nat} (r : Fin a → Fin b) (σ : Fin b → RelPV1Term c) :
    ∀ φ : RelBussForm a, (φ.rename r).subst σ = φ.subst (fun i => σ (r i))
  | .bot => rfl
  | .top => rfl
  | .eq t₁ t₂ => congrArg₂ RelBussForm.eq
      (relPV1Term_subst_rename r σ t₁) (relPV1Term_subst_rename r σ t₂)
  | .le t₁ t₂ => congrArg₂ RelBussForm.le
      (relPV1Term_subst_rename r σ t₁) (relPV1Term_subst_rename r σ t₂)
  | .neg φ => congrArg RelBussForm.neg (relBussForm_subst_rename r σ φ)
  | .conj φ ψ => congrArg₂ RelBussForm.conj
      (relBussForm_subst_rename r σ φ) (relBussForm_subst_rename r σ ψ)
  | .disj φ ψ => congrArg₂ RelBussForm.disj
      (relBussForm_subst_rename r σ φ) (relBussForm_subst_rename r σ ψ)
  | .impl φ ψ => congrArg₂ RelBussForm.impl
      (relBussForm_subst_rename r σ φ) (relBussForm_subst_rename r σ ψ)
  | .exB t φ => by
      simp only [RelBussForm.rename, RelBussForm.subst, relPV1Term_subst_rename r σ t]
      rw [relBussForm_subst_rename (liftRen r) (liftRelSubst σ) φ]
      congr 2; funext j; cases j using Fin.cases <;> rfl
  | .allB t φ => by
      simp only [RelBussForm.rename, RelBussForm.subst, relPV1Term_subst_rename r σ t]
      rw [relBussForm_subst_rename (liftRen r) (liftRelSubst σ) φ]
      congr 2; funext j; cases j using Fin.cases <;> rfl
  | .exSharp t φ => by
      simp only [RelBussForm.rename, RelBussForm.subst, relPV1Term_subst_rename r σ t]
      rw [relBussForm_subst_rename (liftRen r) (liftRelSubst σ) φ]
      congr 2; funext j; cases j using Fin.cases <;> rfl
  | .allSharp t φ => by
      simp only [RelBussForm.rename, RelBussForm.subst, relPV1Term_subst_rename r σ t]
      rw [relBussForm_subst_rename (liftRen r) (liftRelSubst σ) φ]
      congr 2; funext j; cases j using Fin.cases <;> rfl

/-- Substitution composition for `RelBussForm`. -/
theorem relBussForm_subst_subst {a b c : Nat} (σ₁ : Fin a → RelPV1Term b)
    (σ₂ : Fin b → RelPV1Term c) :
    ∀ φ : RelBussForm a, (φ.subst σ₁).subst σ₂ = φ.subst (fun i => (σ₁ i).subst σ₂)
  | .bot => rfl
  | .top => rfl
  | .eq t₁ t₂ => congrArg₂ RelBussForm.eq
      (relPV1Term_subst_subst σ₁ σ₂ t₁) (relPV1Term_subst_subst σ₁ σ₂ t₂)
  | .le t₁ t₂ => congrArg₂ RelBussForm.le
      (relPV1Term_subst_subst σ₁ σ₂ t₁) (relPV1Term_subst_subst σ₁ σ₂ t₂)
  | .neg φ => congrArg RelBussForm.neg (relBussForm_subst_subst σ₁ σ₂ φ)
  | .conj φ ψ => congrArg₂ RelBussForm.conj
      (relBussForm_subst_subst σ₁ σ₂ φ) (relBussForm_subst_subst σ₁ σ₂ ψ)
  | .disj φ ψ => congrArg₂ RelBussForm.disj
      (relBussForm_subst_subst σ₁ σ₂ φ) (relBussForm_subst_subst σ₁ σ₂ ψ)
  | .impl φ ψ => congrArg₂ RelBussForm.impl
      (relBussForm_subst_subst σ₁ σ₂ φ) (relBussForm_subst_subst σ₁ σ₂ ψ)
  | .exB t φ => by
      simp only [RelBussForm.subst, relPV1Term_subst_subst σ₁ σ₂ t]
      rw [relBussForm_subst_subst (liftRelSubst σ₁) (liftRelSubst σ₂) φ]
      congr 2; funext j; cases j using Fin.cases with
      | zero => rfl
      | succ k => simp only [liftRelSubst, Fin.cases_succ, relPV1Term_subst_rename,
          relPV1Term_rename_subst]
  | .allB t φ => by
      simp only [RelBussForm.subst, relPV1Term_subst_subst σ₁ σ₂ t]
      rw [relBussForm_subst_subst (liftRelSubst σ₁) (liftRelSubst σ₂) φ]
      congr 2; funext j; cases j using Fin.cases with
      | zero => rfl
      | succ k => simp only [liftRelSubst, Fin.cases_succ, relPV1Term_subst_rename,
          relPV1Term_rename_subst]
  | .exSharp t φ => by
      simp only [RelBussForm.subst, relPV1Term_subst_subst σ₁ σ₂ t]
      rw [relBussForm_subst_subst (liftRelSubst σ₁) (liftRelSubst σ₂) φ]
      congr 2; funext j; cases j using Fin.cases with
      | zero => rfl
      | succ k => simp only [liftRelSubst, Fin.cases_succ, relPV1Term_subst_rename,
          relPV1Term_rename_subst]
  | .allSharp t φ => by
      simp only [RelBussForm.subst, relPV1Term_subst_subst σ₁ σ₂ t]
      rw [relBussForm_subst_subst (liftRelSubst σ₁) (liftRelSubst σ₂) φ]
      congr 2; funext j; cases j using Fin.cases with
      | zero => rfl
      | succ k => simp only [liftRelSubst, Fin.cases_succ, relPV1Term_subst_rename,
          relPV1Term_rename_subst]

private theorem relBussForm_subst_var {a b : Nat} (r : Fin a → Fin b) :
    ∀ φ : RelBussForm a, φ.subst (fun i => .var (r i)) = φ.rename r
  | .bot => rfl
  | .top => rfl
  | .eq t₁ t₂ => congrArg₂ RelBussForm.eq (relPV1Term_subst_var r t₁) (relPV1Term_subst_var r t₂)
  | .le t₁ t₂ => congrArg₂ RelBussForm.le (relPV1Term_subst_var r t₁) (relPV1Term_subst_var r t₂)
  | .neg φ => congrArg RelBussForm.neg (relBussForm_subst_var r φ)
  | .conj φ ψ => congrArg₂ RelBussForm.conj (relBussForm_subst_var r φ) (relBussForm_subst_var r ψ)
  | .disj φ ψ => congrArg₂ RelBussForm.disj (relBussForm_subst_var r φ) (relBussForm_subst_var r ψ)
  | .impl φ ψ => congrArg₂ RelBussForm.impl (relBussForm_subst_var r φ) (relBussForm_subst_var r ψ)
  | .exB t φ => by
      simp only [RelBussForm.subst, RelBussForm.rename, relPV1Term_subst_var r t]
      congr 1
      have h : liftRelSubst (fun i : Fin a => RelPV1Term.var (r i)) =
          fun i : Fin (a + 1) => RelPV1Term.var (liftRen r i) := by
        funext j; cases j using Fin.cases <;> rfl
      rw [h]; exact relBussForm_subst_var (liftRen r) φ
  | .allB t φ => by
      simp only [RelBussForm.subst, RelBussForm.rename, relPV1Term_subst_var r t]
      congr 1
      have h : liftRelSubst (fun i : Fin a => RelPV1Term.var (r i)) =
          fun i : Fin (a + 1) => RelPV1Term.var (liftRen r i) := by
        funext j; cases j using Fin.cases <;> rfl
      rw [h]; exact relBussForm_subst_var (liftRen r) φ
  | .exSharp t φ => by
      simp only [RelBussForm.subst, RelBussForm.rename, relPV1Term_subst_var r t]
      congr 1
      have h : liftRelSubst (fun i : Fin a => RelPV1Term.var (r i)) =
          fun i : Fin (a + 1) => RelPV1Term.var (liftRen r i) := by
        funext j; cases j using Fin.cases <;> rfl
      rw [h]; exact relBussForm_subst_var (liftRen r) φ
  | .allSharp t φ => by
      simp only [RelBussForm.subst, RelBussForm.rename, relPV1Term_subst_var r t]
      congr 1
      have h : liftRelSubst (fun i : Fin a => RelPV1Term.var (r i)) =
          fun i : Fin (a + 1) => RelPV1Term.var (liftRen r i) := by
        funext j; cases j using Fin.cases <;> rfl
      rw [h]; exact relBussForm_subst_var (liftRen r) φ

private theorem relBussForm_subst_id {ctx : Nat} :
    ∀ φ : RelBussForm ctx, φ.subst RelPV1Term.var = φ
  | .bot => rfl
  | .top => rfl
  | .eq t₁ t₂ => congrArg₂ RelBussForm.eq (relPV1Term_subst_id t₁) (relPV1Term_subst_id t₂)
  | .le t₁ t₂ => congrArg₂ RelBussForm.le (relPV1Term_subst_id t₁) (relPV1Term_subst_id t₂)
  | .neg φ => congrArg RelBussForm.neg (relBussForm_subst_id φ)
  | .conj φ ψ => congrArg₂ RelBussForm.conj (relBussForm_subst_id φ) (relBussForm_subst_id ψ)
  | .disj φ ψ => congrArg₂ RelBussForm.disj (relBussForm_subst_id φ) (relBussForm_subst_id ψ)
  | .impl φ ψ => congrArg₂ RelBussForm.impl (relBussForm_subst_id φ) (relBussForm_subst_id ψ)
  | .exB t φ => by
      simp only [RelBussForm.subst, relPV1Term_subst_id t]
      have h : liftRelSubst (RelPV1Term.var (ctx := ctx)) = RelPV1Term.var := by
        funext j; cases j using Fin.cases <;> rfl
      rw [h, relBussForm_subst_id φ]
  | .allB t φ => by
      simp only [RelBussForm.subst, relPV1Term_subst_id t]
      have h : liftRelSubst (RelPV1Term.var (ctx := ctx)) = RelPV1Term.var := by
        funext j; cases j using Fin.cases <;> rfl
      rw [h, relBussForm_subst_id φ]
  | .exSharp t φ => by
      simp only [RelBussForm.subst, relPV1Term_subst_id t]
      have h : liftRelSubst (RelPV1Term.var (ctx := ctx)) = RelPV1Term.var := by
        funext j; cases j using Fin.cases <;> rfl
      rw [h, relBussForm_subst_id φ]
  | .allSharp t φ => by
      simp only [RelBussForm.subst, relPV1Term_subst_id t]
      have h : liftRelSubst (RelPV1Term.var (ctx := ctx)) = RelPV1Term.var := by
        funext j; cases j using Fin.cases <;> rfl
      rw [h, relBussForm_subst_id φ]

/-- Substituting `.var 0` into a lifted-renamed `RelBussForm` cancels the weakening. -/
theorem relBussForm_substOne_var0_liftRen {ctx : Nat} (φ : RelBussForm (ctx + 1)) :
    (φ.rename (liftRen Fin.succ)).subst (relSubstOne (.var 0)) = φ := by
  rw [relBussForm_subst_rename]
  have hf : (fun j => relSubstOne (RelPV1Term.var (ctx := ctx + 1) 0) (liftRen Fin.succ j)) =
      RelPV1Term.var := by
    funext j; cases j using Fin.cases <;> rfl
  rw [hf, relBussForm_subst_id]

/-- Substituting `u` into `t.rename Fin.succ` returns `t`. -/
theorem relPV1Term_substOne_rename_loc {ctx : Nat} (t u : RelPV1Term ctx) :
    (t.rename Fin.succ).subst (relSubstOne u) = t := by
  rw [relPV1Term_subst_rename]; exact relPV1Term_subst_id t

private theorem relPV1Term_substZeroInPlace_weaken_loc {ctx : Nat} (t : RelPV1Term ctx)
    (d : RelPV1Term (ctx + 1)) :
    (t.rename Fin.succ).subst (relSubstZeroInPlace d) = t.rename Fin.succ := by
  rw [relPV1Term_subst_rename]; exact relPV1Term_subst_var Fin.succ t

/-- `liftRen r 0 = 0`. -/
@[simp] theorem liftRen_zero {a b : Nat} (r : Fin a → Fin b) : liftRen r 0 = 0 := rfl

/-- `liftRen r i.succ = (r i).succ`. -/
@[simp] theorem liftRen_succ {a b : Nat} (r : Fin a → Fin b) (i : Fin a) :
    liftRen r i.succ = (r i).succ := rfl

private theorem relPV1Term_rename_liftRen_succ {a b : Nat} (r : Fin a → Fin b) (t : RelPV1Term a) :
    (t.rename Fin.succ).rename (liftRen r) = (t.rename r).rename Fin.succ := by
  rw [relPV1Term_rename_rename, relPV1Term_rename_rename]; rfl

/-- Lifted substitution commutes with weakening on `RelPV1Term`. -/
theorem relPV1Term_subst_liftRelSubst_rename_succ {a b : Nat}
    (σ : Fin a → RelPV1Term b) (t : RelPV1Term a) :
    (t.rename Fin.succ).subst (liftRelSubst σ) = (t.subst σ).rename Fin.succ := by
  rw [relPV1Term_subst_rename, relPV1Term_rename_subst]; rfl

/-- Substitution leaves `relZeroTerm` invariant. -/
@[simp] theorem relZeroTerm_subst_loc {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂) :
    (relZeroTerm (ctx := c₁)).subst σ = relZeroTerm := by
  simp only [relZeroTerm, RelPV1Term.subst]
  apply congrArg (RelPV1Term.app (liftPureToRel (PV1Func.zero 0))); funext z; exact z.elim0

/-- Substitution leaves `relOneTerm` invariant. -/
@[simp] theorem relOneTerm_subst_loc {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂) :
    (relOneTerm (ctx := c₁)).subst σ = relOneTerm := by
  simp only [relOneTerm, RelPV1Term.subst]
  apply congrArg (RelPV1Term.app _); funext q; cases q using Fin.cases with
  | zero => exact relZeroTerm_subst_loc σ
  | succ z => exact Fin.elim0 z

/-- Renaming leaves `relZeroTerm` invariant. -/
@[simp] theorem relZeroTerm_rename_loc {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) :
    (relZeroTerm (ctx := c₁)).rename r = relZeroTerm := by
  rw [← relPV1Term_subst_var]; exact relZeroTerm_subst_loc _

/-- Renaming leaves `relOneTerm` invariant. -/
@[simp] theorem relOneTerm_rename_loc {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) :
    (relOneTerm (ctx := c₁)).rename r = relOneTerm := by
  rw [← relPV1Term_subst_var]; exact relOneTerm_subst_loc _

/-- Substitution distributes over `relSuccTerm`. -/
@[simp] theorem relSuccTerm_subst_loc {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂)
    (t : RelPV1Term c₁) : (relSuccTerm t).subst σ = relSuccTerm (t.subst σ) := by
  simp only [relSuccTerm, RelPV1Term.subst]

@[simp] private theorem relHalfTerm_subst_loc {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂)
    (t : RelPV1Term c₁) : (relHalfTerm t).subst σ = relHalfTerm (t.subst σ) := by
  simp only [relHalfTerm, RelPV1Term.subst]

@[simp] private theorem relS1Term_subst_loc {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂)
    (t : RelPV1Term c₁) : (relS1Term t).subst σ = relS1Term (t.subst σ) := by
  simp only [relS1Term, RelPV1Term.subst]

/-- Substitution distributes over `relBitLenTerm`. -/
@[simp] theorem relBitLenTerm_subst_loc {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂)
    (t : RelPV1Term c₁) : (relBitLenTerm t).subst σ = relBitLenTerm (t.subst σ) := by
  simp only [relBitLenTerm, RelPV1Term.subst]

@[simp] private theorem relPairTerm_subst_loc {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂)
    (a b : RelPV1Term c₁) :
    (relPairTerm a b).subst σ = relPairTerm (a.subst σ) (b.subst σ) := by
  simp only [relPairTerm, RelPV1Term.subst]
  apply congrArg (RelPV1Term.app _); funext q; cases q using Fin.cases with
  | zero => rfl
  | succ s => rw [Subsingleton.elim s 0]; rfl

@[simp] private theorem relSeqGetTerm_subst_loc {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂)
    (s j : RelPV1Term c₁) :
    (relSeqGetTerm s j).subst σ = relSeqGetTerm (s.subst σ) (j.subst σ) := by
  simp only [relSeqGetTerm, RelPV1Term.subst]
  apply congrArg (RelPV1Term.app _); funext q; cases q using Fin.cases with
  | zero => rfl
  | succ s => rw [Subsingleton.elim s 0]; rfl

@[simp] private theorem relSmashTerm_subst_loc {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂)
    (a b : RelPV1Term c₁) :
    (relSmashTerm a b).subst σ = relSmashTerm (a.subst σ) (b.subst σ) := by
  simp only [relSmashTerm, RelPV1Term.subst]
  apply congrArg (RelPV1Term.app _); funext q; cases q using Fin.cases with
  | zero => rfl
  | succ s => rw [Subsingleton.elim s 0]; rfl

@[simp] private theorem relPadAppendTerm_subst_loc {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂)
    (n arr y : RelPV1Term c₁) :
    (relPadAppendTerm n arr y).subst σ =
      relPadAppendTerm (n.subst σ) (arr.subst σ) (y.subst σ) := by
  simp only [relPadAppendTerm, RelPV1Term.subst]
  apply congrArg (RelPV1Term.app _); funext q; cases q using Fin.cases with
  | zero => rfl
  | succ s => cases s using Fin.cases with
    | zero => rfl
    | succ r => rw [Subsingleton.elim r 0]; rfl

/-- Renaming distributes over `relSuccTerm`. -/
@[simp] theorem relSuccTerm_rename_loc {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (t : RelPV1Term c₁) : (relSuccTerm t).rename r = relSuccTerm (t.rename r) := by
  rw [← relPV1Term_subst_var, relSuccTerm_subst_loc, relPV1Term_subst_var]

@[simp] private theorem relHalfTerm_rename_loc {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (t : RelPV1Term c₁) : (relHalfTerm t).rename r = relHalfTerm (t.rename r) := by
  rw [← relPV1Term_subst_var, relHalfTerm_subst_loc, relPV1Term_subst_var]

/-- Renaming distributes over `relBitLenTerm`. -/
@[simp] theorem relBitLenTerm_rename_loc {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (t : RelPV1Term c₁) : (relBitLenTerm t).rename r = relBitLenTerm (t.rename r) := by
  rw [← relPV1Term_subst_var, relBitLenTerm_subst_loc, relPV1Term_subst_var]

@[simp] private theorem relPairTerm_rename_loc {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (a b : RelPV1Term c₁) :
    (relPairTerm a b).rename r = relPairTerm (a.rename r) (b.rename r) := by
  rw [← relPV1Term_subst_var, relPairTerm_subst_loc, relPV1Term_subst_var, relPV1Term_subst_var]

@[simp] private theorem relSeqGetTerm_rename_loc {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (s j : RelPV1Term c₁) :
    (relSeqGetTerm s j).rename r = relSeqGetTerm (s.rename r) (j.rename r) := by
  rw [← relPV1Term_subst_var, relSeqGetTerm_subst_loc, relPV1Term_subst_var, relPV1Term_subst_var]

@[simp] private theorem relPadAppendTerm_rename_loc {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (n arr y : RelPV1Term c₁) :
    (relPadAppendTerm n arr y).rename r =
      relPadAppendTerm (n.rename r) (arr.rename r) (y.rename r) := by
  rw [← relPV1Term_subst_var, relPadAppendTerm_subst_loc, relPV1Term_subst_var,
    relPV1Term_subst_var, relPV1Term_subst_var]

/-- Empty antecedent/succedent trivially satisfies `AllRelSigmaKb`. -/
theorem allRelSigmaKb_nil_loc (i ctx : Nat) :
    AllRelSigmaKb i ([] : List (RelBussForm ctx)) :=
  fun _ hm => by cases hm

/-- Cons preserves `AllRelSigmaKb`. -/
theorem allRelSigmaKb_cons_loc {i ctx : Nat} {A : RelBussForm ctx}
    {Δ : List (RelBussForm ctx)} (hA : IsRelSigmaKb i A = true) (hΔ : AllRelSigmaKb i Δ) :
    AllRelSigmaKb i (A :: Δ) := fun _ hm => by
  rcases List.mem_cons.mp hm with rfl | hm'; exact hA; exact hΔ _ hm'

/-- `IsRelLowerKb` is invariant under substitution. -/
theorem isRelLowerKb_subst_loc {k c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂)
    {φ : RelBussForm c₁} : IsRelLowerKb k (φ.subst σ) = IsRelLowerKb k φ := by
  cases k with
  | zero => exact isRelSigma0b_subst σ φ
  | succ k => cases k with
    | zero => exact isRelSigma0b_subst σ φ
    | succ m =>
        change (IsRelSigmaKb (m + 1) (φ.subst σ) || IsRelPiKb (m + 1) (φ.subst σ)) =
          (IsRelSigmaKb (m + 1) φ || IsRelPiKb (m + 1) φ)
        rw [isRelSigmaKb_subst, isRelPiKb_subst]

private theorem isRelLowerKb_rename_loc {k c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    {φ : RelBussForm c₁} : IsRelLowerKb k (φ.rename r) = IsRelLowerKb k φ := by
  rw [← relBussForm_subst_var]; exact isRelLowerKb_subst_loc _

private def relLKB_leSuccSelf_loc {mode : IndMode} {fLvl indLvl ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} (hΔ : AllRelSigmaKb fLvl Δ) (t : RelPV1Term ctx) :
    RelLKBProof mode fLvl indLvl Γ (.le t (relSuccTerm t) :: Δ) :=
  relLKB_hierImpl hΔ (.basic (.leOfLePredSucc t t)) (.basicAx (.basic (.leRefl t)) List.mem_cons_self)

/-- Two-premise modus ponens helper for `RelBasicAx`. -/
def relLKB_mpBasicAx2 {mode : IndMode} {fLvl indLvl ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (hΔ : AllRelSigmaKb fLvl Δ) {A B C : RelBussForm ctx}
    (hAx : RelBasicAx ctx (.impl (.conj A B) C))
    (hA : RelLKBProof mode fLvl indLvl Γ (A :: Δ))
    (hB : RelLKBProof mode fLvl indLvl Γ (B :: Δ)) :
    RelLKBProof mode fLvl indLvl Γ (C :: Δ) :=
  relLKB_hierImpl hΔ (.basic hAx) (.conjR hΔ hA hB)

/-- Replace the left-hand side of `a ≤ b` along `a = a'`. -/
def relLKB_leOfEqLeft {mode : IndMode} {fLvl indLvl ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (hΔ : AllRelSigmaKb fLvl Δ) {a a' b : RelPV1Term ctx}
    (heq : RelLKBProof mode fLvl indLvl Γ (.eq a a' :: Δ))
    (hle : RelLKBProof mode fLvl indLvl Γ (.le a b :: Δ)) :
    RelLKBProof mode fLvl indLvl Γ (.le a' b :: Δ) := by
  let ψ : RelBussForm (ctx + 1) := .le (.var 0) (b.rename Fin.succ)
  have hsub : ∀ u : RelPV1Term ctx, ψ.subst (relSubstOne u) = .le u b := fun u => by
    simp only [ψ, RelBussForm.subst, relPV1Term_substOne_rename_loc]; rfl
  have hres := relLKB_cutEqSubstR hΔ a a' ψ (isRelSigmaKb_of_isRelSigma0b fLvl rfl) heq
    (by rw [hsub a]; exact hle)
  rwa [hsub a'] at hres

/-- Replace the right-hand side of `a ≤ b` along `b = b'`. -/
def relLKB_leOfEqRight {mode : IndMode} {fLvl indLvl ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} (hΔ : AllRelSigmaKb fLvl Δ) {a b b' : RelPV1Term ctx}
    (heq : RelLKBProof mode fLvl indLvl Γ (.eq b b' :: Δ))
    (hle : RelLKBProof mode fLvl indLvl Γ (.le a b :: Δ)) :
    RelLKBProof mode fLvl indLvl Γ (.le a b' :: Δ) := by
  let ψ : RelBussForm (ctx + 1) := .le (a.rename Fin.succ) (.var 0)
  have hsub : ∀ u : RelPV1Term ctx, ψ.subst (relSubstOne u) = .le a u := fun u => by
    simp only [ψ, RelBussForm.subst, relPV1Term_substOne_rename_loc]; rfl
  have hres := relLKB_cutEqSubstR hΔ b b' ψ (isRelSigmaKb_of_isRelSigma0b fLvl rfl) heq
    (by rw [hsub b]; exact hle)
  rwa [hsub b'] at hres

/-! ## Section 1: Bounded Collection `Sⁱ₂(α) ⊢ BBΣⁱ_b(α)` (`∀ i ≥ 1`) & `Sⁱ⁺¹₂(α) ⊢ BBΠⁱ_b(α)` -/

/-- Sequence upper bound `smash(s1(tN), tB)` used for `BBΣⁱ_b(α)` sequence codes `w`. -/
def relBBSmashBound {ctx : Nat} (tN tB : RelPV1Term ctx) : RelPV1Term ctx :=
  relSmashTerm (relS1Term tN) tB

@[simp] private theorem relBBSmashBound_subst_loc {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂)
    (a b : RelPV1Term c₁) :
    (relBBSmashBound a b).subst σ = relBBSmashBound (a.subst σ) (b.subst σ) := by
  simp only [relBBSmashBound, relSmashTerm_subst_loc, relS1Term_subst_loc]

@[simp] private theorem relBBSmashBound_rename_loc {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (a b : RelPV1Term c₁) :
    (relBBSmashBound a b).rename r = relBBSmashBound (a.rename r) (b.rename r) := by
  rw [← relPV1Term_subst_var, relBBSmashBound_subst_loc, relPV1Term_subst_var, relPV1Term_subst_var]

/-- Raw value/index substitution into `φ(x, y)` (`.var 0 = y`, `.var 1 = x`, `.var (m + 2) = ρ m`),
mapping `y ↦ y_c`, `x ↦ j_c`, and parameters along `envMap : Fin ctx → Fin c`. -/
def relBBSeqSubstRaw {ctx c : Nat} (y_c j_c : RelPV1Term c) (envMap : Fin ctx → Fin c) :
    Fin (ctx + 2) → RelPV1Term c
  | ⟨0, _⟩ => y_c
  | ⟨1, _⟩ => j_c
  | ⟨m + 2, hm⟩ => .var (envMap ⟨m, by omega⟩)

/-- Sequence-decoding substitution mapping `y ↦ seqGet(pair(pair tB k, arr), j)` and `x ↦ j`. -/
def relBBSeqGenSubst {ctx c : Nat} (tB_c k_c arr_c j_c : RelPV1Term c)
    (envMap : Fin ctx → Fin c) : Fin (ctx + 2) → RelPV1Term c :=
  relBBSeqSubstRaw (relSeqGetTerm (relPairTerm (relPairTerm tB_c k_c) arr_c) j_c) j_c envMap

/-- Sequence-decoding substitution inserting `y := seqGet(pair(pair tB tN, w), x)` and `x := x`
into a two-variable formula `φ(x, y)` inside context `(x, w, ctx)`. -/
def relBBSeqSubst {ctx : Nat} (tN tB : RelPV1Term ctx) : Fin (ctx + 2) → RelPV1Term (ctx + 2) :=
  relBBSeqGenSubst ((tB.rename Fin.succ).rename Fin.succ) ((tN.rename Fin.succ).rename Fin.succ)
    (.var 1) (.var 0) (fun m => m.succ.succ)

private theorem relBussForm_rename_relBBSeqSubstRaw {ctx c₁ c₂ : Nat}
    (y_c j_c : RelPV1Term c₁) (envMap : Fin ctx → Fin c₁) (r : Fin c₁ → Fin c₂)
    (φ : RelBussForm (ctx + 2)) :
    (φ.subst (relBBSeqSubstRaw y_c j_c envMap)).rename r =
      φ.subst (relBBSeqSubstRaw (y_c.rename r) (j_c.rename r) (fun m => r (envMap m))) := by
  rw [relBussForm_rename_subst]
  congr 1; funext idx; rcases idx with ⟨v, hv⟩
  match v with | 0 => rfl | 1 => rfl | _ + 2 => rfl

private theorem relBussForm_subst_relBBSeqSubstRaw {ctx c₁ c₂ : Nat}
    (y_c j_c : RelPV1Term c₁) (envMap : Fin ctx → Fin c₁)
    (σ : Fin c₁ → RelPV1Term c₂) (envMap' : Fin ctx → Fin c₂)
    (hEnv : ∀ m : Fin ctx, σ (envMap m) = .var (envMap' m))
    (φ : RelBussForm (ctx + 2)) :
    (φ.subst (relBBSeqSubstRaw y_c j_c envMap)).subst σ =
      φ.subst (relBBSeqSubstRaw (y_c.subst σ) (j_c.subst σ) envMap') := by
  rw [relBussForm_subst_subst]
  congr 1; funext idx; rcases idx with ⟨v, hv⟩
  match v with
  | 0 => rfl
  | 1 => rfl
  | m + 2 => exact hEnv ⟨m, by omega⟩

private def relLKB_bbSeq_eq {mode : IndMode} {fLvl indLvl ctx c : Nat}
    {Γ Δ : List (RelBussForm c)} (hΔ : AllRelSigmaKb fLvl Δ)
    (φ : RelBussForm (ctx + 2)) (hφ : IsRelSigmaKb fLvl φ = true)
    (y₁ y₂ j₁ j₂ : RelPV1Term c) (envMap : Fin ctx → Fin c)
    (hy : RelLKBProof mode fLvl indLvl Γ (.eq y₁ y₂ :: Δ))
    (hj : RelLKBProof mode fLvl indLvl Γ (.eq j₁ j₂ :: Δ))
    (h : RelLKBProof mode fLvl indLvl Γ (φ.subst (relBBSeqSubstRaw y₁ j₁ envMap) :: Δ)) :
    RelLKBProof mode fLvl indLvl Γ (φ.subst (relBBSeqSubstRaw y₂ j₂ envMap) :: Δ) := by
  let ψy : RelBussForm (c + 1) :=
    φ.subst (relBBSeqSubstRaw (.var 0) (j₁.rename Fin.succ) (fun m => (envMap m).succ))
  have hsubY : ∀ u : RelPV1Term c, ψy.subst (relSubstOne u) =
      φ.subst (relBBSeqSubstRaw u j₁ envMap) := fun u => by
    dsimp only [ψy]
    rw [relBussForm_subst_relBBSeqSubstRaw _ _ _ (relSubstOne u) envMap (fun _ => rfl)]
    congr 1; funext idx; rcases idx with ⟨v, hv⟩
    match v with
    | 0 => rfl
    | 1 => exact relPV1Term_substOne_rename_loc j₁ u
    | _ + 2 => rfl
  have step1 := relLKB_cutEqSubstR hΔ y₁ y₂ ψy (by rw [isRelSigmaKb_subst]; exact hφ) hy
    (by rw [hsubY y₁]; exact h)
  rw [hsubY y₂] at step1
  let ψj : RelBussForm (c + 1) :=
    φ.subst (relBBSeqSubstRaw (y₂.rename Fin.succ) (.var 0) (fun m => (envMap m).succ))
  have hsubJ : ∀ u : RelPV1Term c, ψj.subst (relSubstOne u) =
      φ.subst (relBBSeqSubstRaw y₂ u envMap) := fun u => by
    dsimp only [ψj]
    rw [relBussForm_subst_relBBSeqSubstRaw _ _ _ (relSubstOne u) envMap (fun _ => rfl)]
    congr 1; funext idx; rcases idx with ⟨v, hv⟩
    match v with
    | 0 => exact relPV1Term_substOne_rename_loc y₂ u
    | 1 => rfl
    | _ + 2 => rfl
  have step2 := relLKB_cutEqSubstR hΔ j₁ j₂ ψj (by rw [isRelSigmaKb_subst]; exact hφ) hj
    (by rw [hsubJ j₁]; exact step1)
  rwa [hsubJ j₂] at step2

/-- Bounded collection conclusion formula `∃ w ≤ smash(s1(tN), tB), ∀ x ≤ |tN|, φ(x, w[x])`
for `φ : RelBussForm (ctx + 2)` (`.var 0 = y`, `.var 1 = x`). -/
def relBBCollectionForm {ctx : Nat} (tN tB : RelPV1Term ctx) (φ : RelBussForm (ctx + 2)) :
    RelBussForm ctx :=
  .exB (relBBSmashBound tN tB)
    (.allSharp (tN.rename Fin.succ) (φ.subst (relBBSeqSubst tN tB)))

/-- `relBBCollectionForm tN tB φ` is `IsRelSigmaKb i` whenever `1 ≤ i` and `IsRelSigmaKb i φ`. -/
theorem isRelSigmaKb_relBBCollectionForm {i ctx : Nat} (hi : 1 ≤ i)
    (tN tB : RelPV1Term ctx) {φ : RelBussForm (ctx + 2)} (hφ : IsRelSigmaKb i φ = true) :
    IsRelSigmaKb i (relBBCollectionForm tN tB φ) = true := by
  cases i with
  | zero => omega
  | succ k =>
      dsimp only [relBBCollectionForm]
      rw [isRelSigmaKb_exB_succ_eq, isRelSigmaKb_allSharp_eq, isRelSigmaKb_subst]
      exact hφ

/-- Sequent-form bounded collection `Sⁱ₂(α) ⊢ BBΣⁱ_b(α)` (`∀ i ≥ 1`): from
`∀ x ≤ |tN|, ∃ y ≤ tB, φ(x, y)`, `Sⁱ₂(α)` derives `∃ w ≤ smash(s1 tN, tB), ∀ x ≤ |tN|, φ(x, w[x])`
for every `Σⁱ_b(α)` formula `φ`. -/
def s2i_proves_bbSigmaB_i_seq {i ctx : Nat} (hi : 1 ≤ i) (tN tB : RelPV1Term ctx)
    (φ : RelBussForm (ctx + 2)) (hφ : IsRelSigmaKb i φ = true) :
    S2iProof i [.allSharp tN (.exB (tB.rename Fin.succ) φ)] [relBBCollectionForm tN tB φ] := by
  cases i with
  | zero => omega
  | succ lvl =>
      let tN1 : RelPV1Term (ctx + 1) := tN.rename Fin.succ
      let tB1 : RelPV1Term (ctx + 1) := tB.rename Fin.succ
      let tN2 : RelPV1Term (ctx + 2) := tN1.rename Fin.succ
      let tB2 : RelPV1Term (ctx + 2) := tB1.rename Fin.succ
      let tB3 : RelPV1Term (ctx + 3) := tB2.rename Fin.succ
      let tB4 : RelPV1Term (ctx + 4) := tB3.rename Fin.succ
      let prem : RelBussForm ctx := .allSharp tN (.exB (tB.rename Fin.succ) φ)
      let concl : RelBussForm ctx := relBBCollectionForm tN tB φ
      have hConclSig : IsRelSigmaKb (lvl + 1) concl = true :=
        isRelSigmaKb_relBBCollectionForm (by omega) tN tB hφ
      have hΔc : AllRelSigmaKb (lvl + 1) [concl] :=
        allRelSigmaKb_cons_loc hConclSig (allRelSigmaKb_nil_loc _ _)
      let bodySeq3 : RelBussForm (ctx + 3) :=
        φ.subst (relBBSeqGenSubst tB3 (.var 2) (.var 1) (.var 0) (fun m => m.succ.succ.succ))
      let ψInner : RelBussForm (ctx + 1) :=
        .exB (relBBSmashBound (.var 0) tB1)
          (.conj (.le (relSuccTerm (.var 0)) (relBBSmashBound (.var 1) tB2))
            (.allSharp (.var 1) bodySeq3))
      let θ : RelBussForm (ctx + 1) := .impl (.le (.var 0) tN1) ψInner
      have hψInnerSig : IsRelSigmaKb (lvl + 1) ψInner = true := by
        dsimp only [ψInner, bodySeq3]
        rw [isRelSigmaKb_exB_succ_eq, isRelSigmaKb_conj_eq, Bool.and_eq_true,
          isRelSigmaKb_allSharp_eq, isRelSigmaKb_subst]
        exact ⟨isRelSigmaKb_of_isRelSigma0b (lvl + 1) rfl, hφ⟩
      have hθSig : IsRelSigmaKb (lvl + 1) θ = true := by
        dsimp only [θ]
        rw [isRelSigmaKb_impl_eq, Bool.and_eq_true]
        exact ⟨isRelLowerKb_of_isRelSigma0b (lvl + 1) rfl, hψInnerSig⟩
      have hθSubOne : ∀ u : RelPV1Term ctx,
          θ.subst (relSubstOne u) =
            .impl (.le u tN)
              (.exB (relBBSmashBound u tB)
                (.conj (.le (relSuccTerm (.var 0)) (relBBSmashBound (u.rename Fin.succ) tB1))
                  (.allSharp (u.rename Fin.succ)
                    (φ.subst (relBBSeqGenSubst tB2 ((u.rename Fin.succ).rename Fin.succ)
                      (.var 1) (.var 0) (fun m => m.succ.succ)))))) := by
        intro u
        have htB1_sub : tB1.subst (relSubstOne u) = tB := by
          dsimp only [tB1]; exact relPV1Term_substOne_rename_loc tB u
        have htB2_sub : tB2.subst (liftRelSubst (relSubstOne u)) = tB1 := by
          dsimp only [tB2, tB1]
          rw [relPV1Term_rename_rename, relPV1Term_subst_rename]
          have hf : (fun j : Fin ctx =>
              liftRelSubst (relSubstOne u) (Fin.succ (Fin.succ j))) =
              fun j => .var j.succ := funext fun _ => rfl
          rw [hf, relPV1Term_subst_var]
        have htB3_sub : tB3.subst (liftRelSubst (liftRelSubst (relSubstOne u))) = tB2 := by
          dsimp only [tB3, tB2, tB1]
          rw [relPV1Term_rename_rename, relPV1Term_rename_rename, relPV1Term_subst_rename]
          have hf : (fun j : Fin ctx =>
              liftRelSubst (liftRelSubst (relSubstOne u)) (Fin.succ (Fin.succ (Fin.succ j)))) =
              fun j => RelPV1Term.var j.succ.succ := funext fun _ => rfl
          rw [hf, relPV1Term_subst_var, ← relPV1Term_rename_rename]
        have h0_one : liftRelSubst (relSubstOne u) 0 = RelPV1Term.var 0 := rfl
        have h1_one : liftRelSubst (relSubstOne u) 1 = u.rename Fin.succ := rfl
        simp only [θ, ψInner, bodySeq3, relBBSeqGenSubst, RelBussForm.subst, relBBSmashBound_subst_loc,
          relSubstOne, Fin.cases_zero, tN1, htB1_sub, relPV1Term_substOne_rename_loc, h0_one, h1_one,
          relSuccTerm_subst_loc, RelPV1Term.subst, relZeroTerm_subst_loc]
        refine congrArg₂ RelBussForm.impl rfl (congrArg₂ RelBussForm.exB rfl
          (congrArg₂ RelBussForm.conj (by rw [htB2_sub]) (congrArg₂ RelBussForm.allSharp rfl ?_)))
        rw [relBussForm_subst_relBBSeqSubstRaw _ _ _
          (liftRelSubst (liftRelSubst (relSubstOne u))) (fun m => m.succ.succ) (fun _ => rfl)]
        have h0_two : liftRelSubst (liftRelSubst (relSubstOne u)) 0 = .var 0 := rfl
        have h1_two : liftRelSubst (liftRelSubst (relSubstOne u)) 1 = .var 1 := rfl
        have h2_two : liftRelSubst (liftRelSubst (relSubstOne u)) 2 =
            (u.rename Fin.succ).rename Fin.succ := rfl
        simp only [relSeqGetTerm_subst_loc, relPairTerm_subst_loc, RelPV1Term.subst,
          h0_two, h1_two, h2_two, htB3_sub]
      have hθSubZero : θ.subst (relSubstZeroInPlace (relHalfTerm (.var 0))) =
          .impl (.le (relHalfTerm (.var 0)) tN1)
            (.exB (relBBSmashBound (relHalfTerm (.var 0)) tB1)
              (.conj (.le (relSuccTerm (.var 0))
                  (relBBSmashBound (relHalfTerm (.var 1)) tB2))
                (.allSharp (relHalfTerm (.var 1))
                  (φ.subst (relBBSeqGenSubst tB3 (relHalfTerm (.var 2)) (.var 1) (.var 0)
                    (fun m => m.succ.succ.succ)))))) := by
        have htB1_sub : tB1.subst (relSubstZeroInPlace (relHalfTerm (.var 0))) = tB1 := by
          dsimp only [tB1]; exact relPV1Term_substZeroInPlace_weaken_loc tB _
        have htB2_sub : tB2.subst (liftRelSubst (relSubstZeroInPlace (relHalfTerm (.var 0)))) = tB2 := by
          dsimp only [tB2, tB1]
          rw [relPV1Term_rename_rename, relPV1Term_subst_rename]
          have hf : (fun j : Fin ctx =>
              liftRelSubst (relSubstZeroInPlace (relHalfTerm (RelPV1Term.var (ctx := ctx + 1) 0)))
                (Fin.succ (Fin.succ j))) =
              fun j => .var j.succ.succ := funext fun _ => rfl
          rw [hf, relPV1Term_subst_var, ← relPV1Term_rename_rename]
        have htB3_sub : tB3.subst (liftRelSubst (liftRelSubst
            (relSubstZeroInPlace (relHalfTerm (.var 0))))) = tB3 := by
          dsimp only [tB3, tB2, tB1]
          rw [relPV1Term_rename_rename, relPV1Term_rename_rename, relPV1Term_subst_rename]
          have hf : (fun j : Fin ctx =>
              liftRelSubst (liftRelSubst (relSubstZeroInPlace (relHalfTerm (RelPV1Term.var (ctx := ctx + 1) 0))))
                (Fin.succ (Fin.succ (Fin.succ j)))) =
              fun j => RelPV1Term.var j.succ.succ.succ := funext fun _ => rfl
          rw [hf, relPV1Term_subst_var, ← relPV1Term_rename_rename, ← relPV1Term_rename_rename]
        have h0_one : liftRelSubst (relSubstZeroInPlace (relHalfTerm (RelPV1Term.var (ctx := ctx + 1) 0)))
            0 = .var 0 := rfl
        have h1_one : liftRelSubst (relSubstZeroInPlace (relHalfTerm (RelPV1Term.var (ctx := ctx + 1) 0)))
            1 = relHalfTerm (.var 1) := rfl
        simp only [θ, ψInner, bodySeq3, relBBSeqGenSubst, RelBussForm.subst, relBBSmashBound_subst_loc,
          relSubstZeroInPlace, Fin.cases_zero, tN1, relPV1Term_substZeroInPlace_weaken_loc,
          h0_one, h1_one, relSuccTerm_subst_loc, relHalfTerm_subst_loc, htB1_sub, RelPV1Term.subst]
        refine congrArg₂ RelBussForm.impl rfl (congrArg₂ RelBussForm.exB rfl
          (congrArg₂ RelBussForm.conj (by rw [htB2_sub]) (congrArg₂ RelBussForm.allSharp rfl ?_)))
        rw [relBussForm_subst_relBBSeqSubstRaw _ _ _
          (liftRelSubst (liftRelSubst (relSubstZeroInPlace (relHalfTerm (.var 0)))))
          (fun m => m.succ.succ.succ) (fun _ => rfl)]
        have h0_two : liftRelSubst (liftRelSubst
            (relSubstZeroInPlace (relHalfTerm (RelPV1Term.var (ctx := ctx + 1) 0)))) 0 = .var 0 := rfl
        have h1_two : liftRelSubst (liftRelSubst
            (relSubstZeroInPlace (relHalfTerm (RelPV1Term.var (ctx := ctx + 1) 0)))) 1 = .var 1 := rfl
        have h2_two : liftRelSubst (liftRelSubst
            (relSubstZeroInPlace (relHalfTerm (RelPV1Term.var (ctx := ctx + 1) 0)))) 2 =
            relHalfTerm (.var 2) := rfl
        simp only [relSeqGetTerm_subst_loc, relPairTerm_subst_loc, RelPV1Term.subst,
          h0_two, h1_two, h2_two, relHalfTerm_subst_loc, htB3_sub]
      -- Step 1: Base case `k = 0`: `[prem] ⊢ [θ(0), concl]`.
      have hBase : S2iProof (lvl + 1) [prem] [θ.subst (relSubstOne relZeroTerm), concl] := by
        rw [hθSubOne relZeroTerm]
        apply RelLKBProof.implR (isRelLowerKb_of_isRelSigma0b (lvl + 1) rfl)
        let Γ₀ : List (RelBussForm ctx) := [.le relZeroTerm tN, prem]
        have hEx0 : S2iProof (lvl + 1) Γ₀
            [.exB tB (φ.subst (liftRelSubst (relSubstOne relZeroTerm))), concl] := by
          have hSub : ((RelBussForm.exB (tB.rename Fin.succ) φ).subst (relSubstOne relZeroTerm)) =
              .exB tB (φ.subst (liftRelSubst (relSubstOne relZeroTerm))) := by
            simp only [RelBussForm.subst, relPV1Term_substOne_rename_loc]
          rw [← hSub]
          apply RelLKBProof.weaken
            (Γ₁ := [prem, .le relZeroTerm tN]) (Δ₁ := [_, concl])
            (fun _ hm => by
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rcases List.mem_singleton.mp hm' with rfl; exact List.mem_cons_self)
            (fun _ h => h)
            (allRelSigmaKb_cons_loc (by rw [isRelSigmaKb_subst, isRelSigmaKb_exB_succ_eq]; exact hφ) hΔc)
          dsimp only [prem]
          apply RelLKBProof.allSharpL relZeroTerm
            (allRelSigmaKb_cons_loc (by rw [isRelSigmaKb_subst, isRelSigmaKb_exB_succ_eq]; exact hφ) hΔc)
          · exact .basicAx (.basic (.leZero (relBitLenTerm tN))) List.mem_cons_self
          · exact .ax List.mem_cons_self List.mem_cons_self
              (by rw [isRelSigmaKb_subst, isRelSigmaKb_exB_succ_eq]; exact hφ)
        let goal0 : RelBussForm ctx :=
          .exB (relBBSmashBound relZeroTerm tB)
            (.conj (.le (relSuccTerm (.var 0)) (relBBSmashBound (relZeroTerm.rename Fin.succ) tB1))
              (.allSharp (relZeroTerm.rename Fin.succ)
                (φ.subst (relBBSeqGenSubst tB2 ((relZeroTerm.rename Fin.succ).rename Fin.succ)
                  (.var 1) (.var 0) (fun m => m.succ.succ)))))
        apply RelLKBProof.cut (.exB tB (φ.subst (liftRelSubst (relSubstOne relZeroTerm))))
          (by rw [isRelSigmaKb_exB_succ_eq, isRelSigmaKb_subst]; exact hφ)
          (RelLKBProof.weaken (fun _ h => h) (fun d hd => by
              rcases List.mem_cons.mp hd with rfl | hd'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd'))
            (allRelSigmaKb_cons_loc (by rw [isRelSigmaKb_exB_succ_eq, isRelSigmaKb_subst]; exact hφ) hΔc)
            hEx0)
        apply RelLKBProof.exBL (Nat.succ_le_succ (Nat.zero_le lvl))
        let y0 : RelPV1Term (ctx + 1) := .var 0
        let arr0 : RelPV1Term (ctx + 1) := relPadAppendTerm tB1 relZeroTerm y0
        let Δ₁ : List (RelBussForm (ctx + 1)) := [concl.rename Fin.succ]
        have hΔ₁ : AllRelSigmaKb (lvl + 1) Δ₁ := allRelSigmaKb_map_rename Fin.succ hΔc
        have hSuccLe : S2iProof (lvl + 1)
            (.le y0 tB1 :: (φ.subst (liftRelSubst (relSubstOne relZeroTerm))) ::
              Γ₀.map (·.rename Fin.succ))
            (.le (relSuccTerm arr0) (relBBSmashBound relZeroTerm tB1) :: Δ₁) :=
          relLKB_hierImpl hΔ₁ (.basic (.padAppendZeroLtSmash tB1 y0))
            (.ax List.mem_cons_self List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (lvl + 1) rfl))
        have hArrLe : S2iProof (lvl + 1)
            (.le y0 tB1 :: (φ.subst (liftRelSubst (relSubstOne relZeroTerm))) ::
              Γ₀.map (·.rename Fin.succ))
            (.le arr0 (relBBSmashBound relZeroTerm tB1) :: Δ₁) :=
          relLKB_leTrans hΔ₁ arr0 (relSuccTerm arr0) (relBBSmashBound relZeroTerm tB1)
            (relLKB_leSuccSelf_loc hΔ₁ arr0) hSuccLe
        have hGoal0Ren : goal0.rename Fin.succ =
            .exB (relBBSmashBound relZeroTerm tB1)
              (.conj (.le (relSuccTerm (.var 0)) (relBBSmashBound relZeroTerm tB2))
                (.allSharp relZeroTerm
                  (φ.subst (relBBSeqGenSubst tB3 relZeroTerm (.var 1) (.var 0)
                    (fun m => m.succ.succ.succ))))) := by
          have htB1_ren : tB1.rename (liftRen Fin.succ) = tB2 :=
            relPV1Term_rename_liftRen_succ Fin.succ tB
          have htB2_ren : tB2.rename (liftRen (liftRen Fin.succ)) = tB3 := by
            dsimp only [tB3, tB2]
            rw [relPV1Term_rename_liftRen_succ (liftRen Fin.succ) tB1, htB1_ren]
          simp only [goal0, RelBussForm.rename, relBBSmashBound_rename_loc, relZeroTerm_rename_loc,
            relSuccTerm_rename_loc, RelPV1Term.rename, liftRen_zero, htB1_ren]
          refine congrArg₂ RelBussForm.exB rfl (congrArg₂ RelBussForm.conj rfl
            (congrArg₂ RelBussForm.allSharp rfl ?_))
          dsimp only [relBBSeqGenSubst]
          rw [relBussForm_rename_relBBSeqSubstRaw]
          simp only [relSeqGetTerm_rename_loc, relPairTerm_rename_loc, relZeroTerm_rename_loc,
            RelPV1Term.rename, liftRen_zero, liftRen_succ, htB2_ren]
          rfl
        have hEx0Goal : S2iProof (lvl + 1)
            (.le y0 tB1 :: (φ.subst (liftRelSubst (relSubstOne relZeroTerm))) ::
              Γ₀.map (·.rename Fin.succ))
            [goal0.rename Fin.succ, concl.rename Fin.succ] := by
          rw [hGoal0Ren]
          apply RelLKBProof.exBR arr0 (Nat.succ_le_succ (Nat.zero_le lvl)) hΔ₁ hArrLe
          have hSubArr0 : (RelBussForm.conj
              (.le (relSuccTerm (.var 0)) (relBBSmashBound relZeroTerm tB2))
              (.allSharp relZeroTerm
                (φ.subst (relBBSeqGenSubst tB3 relZeroTerm (.var 1) (.var 0)
                  (fun m => m.succ.succ.succ))))).subst (relSubstOne arr0) =
              .conj (.le (relSuccTerm arr0) (relBBSmashBound relZeroTerm tB1))
                (.allSharp relZeroTerm
                  (φ.subst (relBBSeqGenSubst tB2 relZeroTerm (arr0.rename Fin.succ) (.var 0)
                    (fun m => m.succ.succ)))) := by
            have htB3_sub : tB3.subst (liftRelSubst (relSubstOne arr0)) = tB2 := by
              dsimp only [tB3, tB2, tB1]
              rw [relPV1Term_rename_rename, relPV1Term_subst_rename]
              have hf : (fun j : Fin (ctx + 1) =>
                  liftRelSubst (relSubstOne arr0) (Fin.succ (Fin.succ j))) =
                  fun j => RelPV1Term.var j.succ := funext fun _ => rfl
              rw [hf, relPV1Term_subst_var, ← relPV1Term_rename_rename]
            simp only [RelBussForm.subst, relSuccTerm_subst_loc, relBBSmashBound_subst_loc,
              relZeroTerm_subst_loc, relSubstOne, Fin.cases_zero,
              relPV1Term_substOne_rename_loc, tB2, tB1]
            refine congrArg₂ RelBussForm.conj
              (by rw [← relPV1Term_substOne_rename_loc (tB.rename Fin.succ) arr0]; rfl)
              (congrArg₂ RelBussForm.allSharp rfl ?_)
            dsimp only [relBBSeqGenSubst]
            rw [relBussForm_subst_relBBSeqSubstRaw _ _ _ (liftRelSubst (relSubstOne arr0))
              (fun m => m.succ.succ) (fun _ => rfl)]
            simp only [relSeqGetTerm_subst_loc, relPairTerm_subst_loc, RelPV1Term.subst,
              liftRelSubst, Fin.cases_succ, relSubstOne, Fin.cases_zero, relZeroTerm_subst_loc,
              htB3_sub]
            rfl
          rw [hSubArr0]
          apply RelLKBProof.conjR hΔ₁ hSuccLe
          apply RelLKBProof.allSharpR (by rw [isRelSigmaKb_subst]; exact hφ) hΔ₁
          rw [relZeroTerm_rename_loc]
          let Γ₂ : List (RelBussForm (ctx + 2)) :=
            (.le (.var 0) (relBitLenTerm relZeroTerm) ::
              ((.le y0 tB1 :: (φ.subst (liftRelSubst (relSubstOne relZeroTerm))) ::
                Γ₀.map (·.rename Fin.succ)).map (·.rename Fin.succ)))
          let Δ₂ : List (RelBussForm (ctx + 2)) := Δ₁.map (·.rename Fin.succ)
          have hΔ₂ : AllRelSigmaKb (lvl + 1) Δ₂ := allRelSigmaKb_map_rename Fin.succ hΔ₁
          have hjLe0 : S2iProof (lvl + 1) Γ₂ (.le (.var 0) relZeroTerm :: Δ₂) :=
            relLKB_cutEqSubstR hΔ₂ (relBitLenTerm relZeroTerm) relZeroTerm
              (.le (.var 1) (.var 0)) (isRelSigmaKb_of_isRelSigma0b (lvl + 1) rfl)
              (.basicAx (.basic .bitLenZero) List.mem_cons_self)
              (.ax List.mem_cons_self List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (lvl + 1) rfl))
          have hjEq0 : S2iProof (lvl + 1) Γ₂ (.eq (.var 0) relZeroTerm :: Δ₂) :=
            relLKB_leAntisym hΔ₂ (.var 0) relZeroTerm hjLe0
              (.basicAx (.basic (.leZero (.var 0))) List.mem_cons_self)
          let arr02 : RelPV1Term (ctx + 2) := relPadAppendTerm tB2 relZeroTerm (.var 1)
          have harr2 : arr0.rename Fin.succ = arr02 := by
            simp only [arr0, arr02, relPadAppendTerm_rename_loc, relZeroTerm_rename_loc, tB2, tB1,
              y0, RelPV1Term.rename]
            rfl
          have hGet0 : S2iProof (lvl + 1) Γ₂
              (.eq (relSeqGetTerm (relPairTerm (relPairTerm tB2 relZeroTerm)
                (arr0.rename Fin.succ)) (.var 0)) (.var 1) :: Δ₂) := by
            have hBaseAx : S2iProof (lvl + 1) Γ₂
                (.eq (relSeqGetTerm (relPairTerm (relPairTerm tB2 relZeroTerm) arr02) relZeroTerm)
                  (.var 1) :: Δ₂) :=
              relLKB_hierImpl hΔ₂ (.basic (.seqGetBase tB2 (.var 1)))
                (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
                  (isRelSigmaKb_of_isRelSigma0b (lvl + 1) rfl))
            rw [harr2]
            let ψj : RelBussForm (ctx + 3) :=
              .eq (relSeqGetTerm (relPairTerm (relPairTerm (tB2.rename Fin.succ) relZeroTerm)
                (arr02.rename Fin.succ)) (.var 0)) (.var 2)
            have hsub : ∀ u : RelPV1Term (ctx + 2), ψj.subst (relSubstOne u) =
                .eq (relSeqGetTerm (relPairTerm (relPairTerm tB2 relZeroTerm) arr02) u) (.var 1) :=
              fun u => by
                simp only [ψj, RelBussForm.subst, relSeqGetTerm_subst_loc, relPairTerm_subst_loc,
                  relZeroTerm_subst_loc, relPV1Term_substOne_rename_loc]; rfl
            have hres := relLKB_cutEqSubstR hΔ₂ relZeroTerm (.var 0) ψj
              (isRelSigmaKb_of_isRelSigma0b (lvl + 1) rfl)
              (relLKB_eqSymm hΔ₂ _ _ hjEq0) (by rw [hsub relZeroTerm]; exact hBaseAx)
            rwa [hsub (.var 0)] at hres
          have hφ_eq : (φ.subst (liftRelSubst (relSubstOne relZeroTerm))).rename Fin.succ =
              φ.subst (relBBSeqSubstRaw (.var 1) relZeroTerm (fun m => m.succ.succ)) := by
            rw [relBussForm_rename_subst]
            congr 1; funext idx
            cases idx using Fin.cases with
            | zero => rfl
            | succ idx' =>
                cases idx' using Fin.cases with
                | zero =>
                    simp [liftRelSubst, relSubstOne, relZeroTerm_rename_loc, relBBSeqSubstRaw]
                    rfl
                | succ m => rfl
          have hφ_ax : S2iProof (lvl + 1) Γ₂
              (φ.subst (relBBSeqSubstRaw (.var 1) relZeroTerm (fun m => m.succ.succ)) :: Δ₂) := by
            rw [← hφ_eq]
            exact .ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              List.mem_cons_self (by rw [isRelSigmaKb_rename, isRelSigmaKb_subst]; exact hφ)
          exact relLKB_bbSeq_eq hΔ₂ φ (isRelSigmaKb_mono (Nat.le_refl _) hφ)
            (.var 1) (relSeqGetTerm (relPairTerm (relPairTerm tB2 relZeroTerm)
              (arr0.rename Fin.succ)) (.var 0))
            relZeroTerm (.var 0) (fun m => m.succ.succ)
            (relLKB_eqSymm hΔ₂ _ _ hGet0) (relLKB_eqSymm hΔ₂ _ _ hjEq0) hφ_ax
        exact RelLKBProof.weaken (fun _ h => h) (fun d hd => by
            rcases List.mem_cons.mp hd with rfl | hd'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ hd')
          (allRelSigmaKb_cons_loc (by
            rw [isRelSigmaKb_rename]
            dsimp only [goal0]
            rw [isRelSigmaKb_exB_succ_eq, isRelSigmaKb_conj_eq, Bool.and_eq_true,
              isRelSigmaKb_allSharp_eq, isRelSigmaKb_subst]
            exact ⟨isRelSigmaKb_of_isRelSigma0b (lvl + 1) rfl, hφ⟩) hΔ₁)
          hEx0Goal
      -- Step 2: PIND step (`1 ≤ k`, `θ(half k)` ⇒ `θ(k)`).
      have hStep : S2iProof (lvl + 1)
          (.le relOneTerm (.var 0) :: θ.subst (relSubstZeroInPlace (relHalfTerm (.var 0))) ::
            [prem.rename Fin.succ])
          [θ, concl.rename Fin.succ] := by
        rw [hθSubZero]
        dsimp only [θ]
        apply RelLKBProof.implR (isRelLowerKb_of_isRelSigma0b (lvl + 1) rfl)
        let Δ₁ : List (RelBussForm (ctx + 1)) := [concl.rename Fin.succ]
        have hΔ₁ : AllRelSigmaKb (lvl + 1) Δ₁ := allRelSigmaKb_map_rename Fin.succ hΔc
        let bodyHalf3 : RelBussForm (ctx + 3) :=
          φ.subst (relBBSeqGenSubst tB3 (relHalfTerm (.var 2)) (.var 1) (.var 0)
            (fun m => m.succ.succ.succ))
        let ψHalf : RelBussForm (ctx + 1) :=
          .exB (relBBSmashBound (relHalfTerm (.var 0)) tB1)
            (.conj (.le (relSuccTerm (.var 0)) (relBBSmashBound (relHalfTerm (.var 1)) tB2))
              (.allSharp (relHalfTerm (.var 1)) bodyHalf3))
        have hψHalfSig : IsRelSigmaKb (lvl + 1) ψHalf = true := by
          dsimp only [ψHalf, bodyHalf3]
          rw [isRelSigmaKb_exB_succ_eq, isRelSigmaKb_conj_eq, Bool.and_eq_true,
            isRelSigmaKb_allSharp_eq, isRelSigmaKb_subst]
          exact ⟨isRelSigmaKb_of_isRelSigma0b (lvl + 1) rfl, hφ⟩
        let Γ₁ : List (RelBussForm (ctx + 1)) :=
          [.le (.var 0) tN1, .le relOneTerm (.var 0),
           .impl (.le (relHalfTerm (.var 0)) tN1) ψHalf, prem.rename Fin.succ]
        have hGetHalf : S2iProof (lvl + 1) Γ₁ (ψHalf :: Δ₁) := by
          apply RelLKBProof.weaken
            (Γ₁ := [.impl (.le (relHalfTerm (.var 0)) tN1) ψHalf, .le (.var 0) tN1]) (Δ₁ := ψHalf :: Δ₁)
            (fun _ hm => by
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
              · rcases List.mem_singleton.mp hm' with rfl; exact List.mem_cons_self)
            (fun _ h => h) (allRelSigmaKb_cons_loc hψHalfSig hΔ₁)
          apply RelLKBProof.implL (isRelLowerKb_of_isRelSigma0b (lvl + 1) rfl)
          · exact relLKB_leTrans (allRelSigmaKb_cons_loc hψHalfSig hΔ₁)
              (relHalfTerm (.var 0)) (.var 0) tN1
              (.basicAx (.basic (.halfLe (.var 0))) List.mem_cons_self)
              (.ax List.mem_cons_self List.mem_cons_self
                (isRelSigmaKb_of_isRelSigma0b (lvl + 1) rfl))
          · exact .ax List.mem_cons_self List.mem_cons_self hψHalfSig
        apply RelLKBProof.cut ψHalf hψHalfSig
          (RelLKBProof.weaken (Γ₁ := Γ₁) (Δ₁ := ψHalf :: Δ₁) (Δ₂ := ψHalf :: ψInner :: Δ₁)
            (fun _ h => h) (fun d hd => by
              rcases List.mem_cons.mp hd with rfl | hd'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd'))
            (allRelSigmaKb_cons_loc hψHalfSig hΔ₁) hGetHalf)
        apply RelLKBProof.exBL (Nat.succ_le_succ (Nat.zero_le lvl))
        -- Now in `ctx + 2`: `.var 0 = arr_h`, `.var 1 = k`, `ψInner.rename Fin.succ` in succedent!
        let Δ₂ : List (RelBussForm (ctx + 2)) := (ψInner :: Δ₁).map (·.rename Fin.succ)
        have hΔ₂ : AllRelSigmaKb (lvl + 1) Δ₂ :=
          allRelSigmaKb_map_rename Fin.succ (allRelSigmaKb_cons_loc hψInnerSig hΔ₁)
        let Γ₂a : List (RelBussForm (ctx + 2)) :=
          .le (relSuccTerm (.var 0)) (relBBSmashBound (relHalfTerm (.var 1)) tB2) ::
          .allSharp (relHalfTerm (.var 1)) bodyHalf3 ::
          .le (.var 0) (relBBSmashBound (relHalfTerm (.var 1)) tB2) ::
          Γ₁.map (·.rename Fin.succ)
        -- Instantiate `prem.rename Fin.succ |>.rename Fin.succ` at `x := relBitLenTerm (.var 1)`!
        have hPrem₂ : (prem.rename Fin.succ).rename Fin.succ =
            .allSharp tN2 (.exB tB3 (φ.subst (relBBSeqSubstRaw (.var 0) (.var 1)
              (fun m => m.succ.succ.succ.succ)))) := by
          have htB3_ren : ((tB.rename Fin.succ).rename (liftRen Fin.succ)).rename (liftRen Fin.succ) = tB3 := by
            dsimp only [tB3, tB2, tB1]
            rw [relPV1Term_rename_rename, relPV1Term_rename_rename, relPV1Term_rename_rename,
              relPV1Term_rename_rename]
            rfl
          simp only [prem, RelBussForm.rename, tN2, tN1, htB3_ren]
          refine congrArg₂ RelBussForm.allSharp rfl (congrArg₂ RelBussForm.exB rfl ?_)
          rw [← relBussForm_subst_var]
          rw [relBussForm_subst_rename]
          congr 1; funext idx; rcases idx with ⟨v, hv⟩
          match v with | 0 => rfl | 1 => rfl | _ + 2 => rfl
        have hBitLenKLe : S2iProof (lvl + 1) Γ₂a (.le (relBitLenTerm (.var 1)) (relBitLenTerm tN2) :: Δ₂) :=
          relLKB_hierImpl hΔ₂ (.basic (.bitLenMono (.var 1) tN2))
            (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              List.mem_cons_self))) List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (lvl + 1) rfl))
        let φAtBitLenK : RelBussForm (ctx + 2) :=
          .exB tB2 (φ.subst (relBBSeqSubstRaw (.var 0) (relBitLenTerm (.var 2))
            (fun m => m.succ.succ.succ)))
        have hφBitK_sig : IsRelSigmaKb (lvl + 1) φAtBitLenK = true := by
          dsimp only [φAtBitLenK]; rw [isRelSigmaKb_exB_succ_eq, isRelSigmaKb_subst]; exact hφ
        have hExNew : S2iProof (lvl + 1) Γ₂a (φAtBitLenK :: Δ₂) := by
          have hSubK : (RelBussForm.exB tB3 (φ.subst (relBBSeqSubstRaw (.var 0) (.var 1)
              (fun m => m.succ.succ.succ.succ)))).subst (relSubstOne (relBitLenTerm (.var 1))) =
              φAtBitLenK := by
            simp only [RelBussForm.subst, φAtBitLenK, tB3, relPV1Term_substOne_rename_loc]
            congr 1
            rw [relBussForm_subst_relBBSeqSubstRaw _ _ _
              (liftRelSubst (relSubstOne (relBitLenTerm (.var 1))))
              (fun m => m.succ.succ.succ) (fun _ => rfl)]
            rfl
          apply RelLKBProof.weaken
            (Γ₁ := (prem.rename Fin.succ).rename Fin.succ :: Γ₂a) (Δ₁ := φAtBitLenK :: Δ₂)
            (fun _ hm => by
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    List.mem_cons_self)))))
              · exact hm')
            (fun _ h => h) (allRelSigmaKb_cons_loc hφBitK_sig hΔ₂)
          rw [hPrem₂]
          apply RelLKBProof.allSharpL (relBitLenTerm (.var 1)) (allRelSigmaKb_cons_loc hφBitK_sig hΔ₂)
          · exact RelLKBProof.weaken (Γ₁ := Γ₂a)
              (Δ₁ := .le (relBitLenTerm (.var 1)) (relBitLenTerm tN2) :: Δ₂)
              (Δ₂ := .le (relBitLenTerm (.var 1)) (relBitLenTerm tN2) :: φAtBitLenK :: Δ₂)
              (fun _ h => h)
              (fun d hd => by
                rcases List.mem_cons.mp hd with rfl | hd'
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd'))
              (allRelSigmaKb_cons_loc (isRelSigmaKb_of_isRelSigma0b (lvl + 1) rfl) hΔ₂)
              hBitLenKLe
          · rw [hSubK]; exact .ax List.mem_cons_self List.mem_cons_self hφBitK_sig
        -- Wrap `conjL` on `ψHalf` body and cut `φAtBitLenK`.
        apply RelLKBProof.weaken
          (Γ₁ := .conj (.le (relSuccTerm (.var 0)) (relBBSmashBound (relHalfTerm (.var 1)) tB2))
              (.allSharp (relHalfTerm (.var 1)) bodyHalf3) ::
            .le (.var 0) (relBBSmashBound (relHalfTerm (.var 1)) tB2) ::
            Γ₁.map (·.rename Fin.succ))
          (Δ₁ := Δ₂)
          (fun _ hm => by
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_cons.mp hm' with rfl | hm''
              · simp only [relBBSmashBound_rename_loc, relHalfTerm_rename_loc]
                exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm''))
          (fun _ h => h) hΔ₂
        apply RelLKBProof.conjL
        apply RelLKBProof.cut φAtBitLenK hφBitK_sig
          (RelLKBProof.weaken (fun _ h => h) (fun _ h => h)
            (allRelSigmaKb_cons_loc hφBitK_sig hΔ₂) hExNew)
        apply RelLKBProof.exBL (Nat.succ_le_succ (Nat.zero_le lvl))
        -- Now in `ctx + 3`: `.var 0 = y_new ≤ tB3`, `.var 1 = arr_h`, `.var 2 = k`, `.var (m+3) = ρ m`!
        let Δ₃ : List (RelBussForm (ctx + 3)) := Δ₂.map (·.rename Fin.succ)
        have hΔ₃ : AllRelSigmaKb (lvl + 1) Δ₃ := allRelSigmaKb_map_rename Fin.succ hΔ₂
        let yNew3 : RelPV1Term (ctx + 3) := .var 0
        let arrH3 : RelPV1Term (ctx + 3) := .var 1
        let k3 : RelPV1Term (ctx + 3) := .var 2
        let arrNew3 : RelPV1Term (ctx + 3) := relPadAppendTerm tB3 arrH3 yNew3
        let tB5 : RelPV1Term (ctx + 5) := tB4.rename Fin.succ
        let Γ₃ : List (RelBussForm (ctx + 3)) :=
          .le yNew3 tB3 ::
          (φ.subst (relBBSeqSubstRaw (.var 0) (relBitLenTerm (.var 2))
            (fun m => m.succ.succ.succ))) ::
          Γ₂a.map (·.rename Fin.succ)
        -- Prove `succ arrNew3 ≤ relBBSmashBound k3 tB3` via `padAppendStepLtSmash`!
        have hkGe1_3 : S2iProof (lvl + 1) Γ₃ (.le relOneTerm k3 :: Δ₃) := by
          have hmem : RelBussForm.le relOneTerm k3 ∈ Γ₃ := by
            dsimp only [Γ₃, Γ₂a, Γ₁, k3]
            simp only [List.map_cons, RelBussForm.rename, relOneTerm_rename_loc]
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                List.mem_cons_self)))))
          exact .ax hmem List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (lvl + 1) rfl)
        have hyLeB_3 : S2iProof (lvl + 1) Γ₃ (.le yNew3 tB3 :: Δ₃) :=
          .ax List.mem_cons_self List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (lvl + 1) rfl)
        have hArrHSucc_3 : S2iProof (lvl + 1) Γ₃
            (.le (relSuccTerm arrH3) (relBBSmashBound (relHalfTerm k3) tB3) :: Δ₃) := by
          have hmem : RelBussForm.le (relSuccTerm arrH3)
              (relBBSmashBound (relHalfTerm k3) tB3) ∈ Γ₃ := by
            dsimp only [Γ₃, Γ₂a, arrH3, k3, tB3]
            simp only [List.map_cons, RelBussForm.rename, relSuccTerm_rename_loc,
              relBBSmashBound_rename_loc, relHalfTerm_rename_loc]
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          exact .ax hmem List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (lvl + 1) rfl)
        have hNewSuccLe : S2iProof (lvl + 1) Γ₃
            (.le (relSuccTerm arrNew3) (relBBSmashBound k3 tB3) :: Δ₃) :=
          relLKB_mpBasicAx2 hΔ₃ (.padAppendStepLtSmash tB3 k3 arrH3 yNew3)
            hkGe1_3 (RelLKBProof.conjR hΔ₃ hyLeB_3 hArrHSucc_3)
        have hNewLe : S2iProof (lvl + 1) Γ₃ (.le arrNew3 (relBBSmashBound k3 tB3) :: Δ₃) :=
          relLKB_leTrans hΔ₃ arrNew3 (relSuccTerm arrNew3) (relBBSmashBound k3 tB3)
            (relLKB_leSuccSelf_loc hΔ₃ arrNew3) hNewSuccLe
        -- Expose `(ψInner.rename Fin.succ).rename Fin.succ` at head of `Δ₃`!
        have htB3_r2 : (tB3.rename (liftRen (liftRen Fin.succ))).rename
            (liftRen (liftRen Fin.succ)) = tB5 := by
          dsimp only [tB5, tB4, tB3, tB2, tB1]; simp only [relPV1Term_rename_rename, liftRen_succ]
        have hPsi3 : ((ψInner.rename Fin.succ).rename Fin.succ) =
            .exB (relBBSmashBound k3 tB3)
              (.conj (.le (relSuccTerm (.var 0)) (relBBSmashBound (.var 3) tB4))
                (.allSharp (.var 3)
                  (φ.subst (relBBSeqGenSubst tB5 (.var 4) (.var 1) (.var 0)
                    (fun m => m.succ.succ.succ.succ.succ))))) := by
          have htB1_r2 : (tB1.rename (liftRen Fin.succ)).rename (liftRen Fin.succ) = tB3 := by
            dsimp only [tB3, tB2, tB1]; simp only [relPV1Term_rename_rename, liftRen_succ]
          have htB2_r2 : (tB2.rename (liftRen Fin.succ)).rename (liftRen Fin.succ) = tB4 := by
            dsimp only [tB4, tB3, tB2, tB1]; simp only [relPV1Term_rename_rename, liftRen_succ]
          have h1_r2 : liftRen Fin.succ (liftRen Fin.succ (1 : Fin (ctx + 2))) = 3 := rfl
          have h0_3 : liftRen (liftRen Fin.succ) (liftRen (liftRen Fin.succ)
              (0 : Fin (ctx + 3))) = 0 := rfl
          have h1_3 : liftRen (liftRen Fin.succ) (liftRen (liftRen Fin.succ)
              (1 : Fin (ctx + 3))) = 1 := rfl
          have h2_3 : liftRen (liftRen Fin.succ) (liftRen (liftRen Fin.succ)
              (2 : Fin (ctx + 3))) = 4 := rfl
          simp only [ψInner, bodySeq3, relBBSeqGenSubst, RelBussForm.rename, relBBSmashBound_rename_loc,
            relSuccTerm_rename_loc, RelPV1Term.rename, liftRen_zero, h1_r2, k3,
            htB1_r2, htB2_r2]
          refine congrArg₂ RelBussForm.exB rfl (congrArg₂ RelBussForm.conj rfl
            (congrArg₂ RelBussForm.allSharp rfl ?_))
          rw [relBussForm_rename_relBBSeqSubstRaw, relBussForm_rename_relBBSeqSubstRaw]
          simp only [relSeqGetTerm_rename_loc, relPairTerm_rename_loc, RelPV1Term.rename,
            h0_3, h1_3, h2_3, htB3_r2]
          rfl
        have hPsi3Mem : ((ψInner.rename Fin.succ).rename Fin.succ) ∈ Δ₃ := by
          dsimp only [Δ₃, Δ₂]; simp only [List.map_cons]; exact List.mem_cons_self
        apply RelLKBProof.weaken
          (Δ₁ := ((ψInner.rename Fin.succ).rename Fin.succ) :: Δ₃)
          (fun _ h => h)
          (fun d hd => by
            rcases List.mem_cons.mp hd with rfl | hd'
            · exact hPsi3Mem
            · exact hd')
          (allRelSigmaKb_cons_loc (by rw [isRelSigmaKb_rename, isRelSigmaKb_rename]; exact hψInnerSig) hΔ₃)
        rw [hPsi3]
        apply RelLKBProof.exBR arrNew3 (Nat.succ_le_succ (Nat.zero_le lvl)) hΔ₃ hNewLe
        have hSubArrNew : (RelBussForm.conj
            (.le (relSuccTerm (.var 0)) (relBBSmashBound (.var 3) tB4))
            (.allSharp (.var 3)
              (φ.subst (relBBSeqGenSubst tB5 (.var 4) (.var 1) (.var 0)
                (fun m => m.succ.succ.succ.succ.succ))))).subst (relSubstOne arrNew3) =
            .conj (.le (relSuccTerm arrNew3) (relBBSmashBound k3 tB3))
              (.allSharp k3
                (φ.subst (relBBSeqGenSubst tB4 (.var 3) (arrNew3.rename Fin.succ) (.var 0)
                  (fun m => m.succ.succ.succ.succ)))) := by
          have htB4_sub : tB4.subst (relSubstOne arrNew3) = tB3 :=
            relPV1Term_substOne_rename_loc tB3 arrNew3
          have htB5_sub : tB5.subst (liftRelSubst (relSubstOne arrNew3)) = tB4 := by
            dsimp only [tB5]
            rw [relPV1Term_subst_liftRelSubst_rename_succ, htB4_sub]
          have h0_sub : liftRelSubst (relSubstOne arrNew3) 0 = RelPV1Term.var 0 := rfl
          have h1_sub : liftRelSubst (relSubstOne arrNew3) 1 = arrNew3.rename Fin.succ := rfl
          have h4_sub : liftRelSubst (relSubstOne arrNew3) 4 = .var 3 := rfl
          simp only [RelBussForm.subst, relSuccTerm_subst_loc, relBBSmashBound_subst_loc,
            RelPV1Term.subst, relSubstOne, Fin.cases_zero, liftRelSubst, Fin.cases_succ,
            k3, htB4_sub]
          refine congrArg₂ RelBussForm.conj rfl (congrArg₂ RelBussForm.allSharp rfl ?_)
          dsimp only [relBBSeqGenSubst]
          rw [relBussForm_subst_relBBSeqSubstRaw _ _ _ (liftRelSubst (relSubstOne arrNew3))
            (fun m => m.succ.succ.succ.succ) (fun _ => rfl)]
          simp only [relSeqGetTerm_subst_loc, relPairTerm_subst_loc, RelPV1Term.subst,
            h0_sub, h1_sub, h4_sub, htB5_sub]
        rw [hSubArrNew]
        apply RelLKBProof.conjR hΔ₃ hNewSuccLe
        apply RelLKBProof.allSharpR (by rw [isRelSigmaKb_subst]; exact hφ) hΔ₃
        -- Now in `ctx + 4`: `.var 0 = j ≤ |k4|`, `.var 1 = yNew`, `.var 2 = arrH`, `.var 3 = k`!
        rw [show (k3.rename Fin.succ : RelPV1Term (ctx + 4)) = .var 3 from rfl]
        let Γ₄ : List (RelBussForm (ctx + 4)) :=
          .le (.var 0) (relBitLenTerm (.var 3)) :: Γ₃.map (·.rename Fin.succ)
        let Δ₄ : List (RelBussForm (ctx + 4)) := Δ₃.map (·.rename Fin.succ)
        have hΔ₄ : AllRelSigmaKb (lvl + 1) Δ₄ := allRelSigmaKb_map_rename Fin.succ hΔ₃
        let j4 : RelPV1Term (ctx + 4) := .var 0
        let yNew4 : RelPV1Term (ctx + 4) := .var 1
        let arrH4 : RelPV1Term (ctx + 4) := .var 2
        let k4 : RelPV1Term (ctx + 4) := .var 3
        let arrNew4 : RelPV1Term (ctx + 4) := relPadAppendTerm tB4 arrH4 yNew4
        have harrNew4_eq : arrNew3.rename Fin.succ = arrNew4 := by
          simp only [arrNew3, arrNew4, relPadAppendTerm_rename_loc, tB4, tB3, arrH3, yNew3,
            RelPV1Term.rename]
          rfl
        rw [harrNew4_eq]
        have hkGe1_4 : S2iProof (lvl + 1) Γ₄ (.le relOneTerm k4 :: Δ₄) := by
          have hmem : RelBussForm.le relOneTerm k4 ∈ Γ₄ := by
            dsimp only [Γ₄, Γ₃, Γ₂a, Γ₁, k4]
            simp only [List.map_cons, RelBussForm.rename, relOneTerm_rename_loc]
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ List.mem_cons_self))))))
          exact .ax hmem List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (lvl + 1) rfl)
        have hyLeB_4 : S2iProof (lvl + 1) Γ₄ (.le yNew4 tB4 :: Δ₄) := by
          have hmem : RelBussForm.le yNew4 tB4 ∈ Γ₄ := by
            dsimp only [Γ₄, Γ₃, yNew4, yNew3, tB4]
            simp only [List.map_cons, RelBussForm.rename]
            exact List.mem_cons_of_mem _ List.mem_cons_self
          exact .ax hmem List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (lvl + 1) rfl)
        have hSuccHalfLenEq : S2iProof (lvl + 1) Γ₄
            (.eq (relSuccTerm (relBitLenTerm (relHalfTerm k4))) (relBitLenTerm k4) :: Δ₄) :=
          relLKB_hierImpl hΔ₄ (.basic (.bitLenHalfSucc k4)) hkGe1_4
        have hjLeSuccHalf : S2iProof (lvl + 1) Γ₄
            (.le j4 (relSuccTerm (relBitLenTerm (relHalfTerm k4))) :: Δ₄) :=
          relLKB_leOfEqRight hΔ₄ (relLKB_eqSymm hΔ₄ _ _ hSuccHalfLenEq)
            (.ax List.mem_cons_self List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (lvl + 1) rfl))
        let splitDisj : RelBussForm (ctx + 4) :=
          .disj (.le j4 (relBitLenTerm (relHalfTerm k4)))
            (.eq j4 (relSuccTerm (relBitLenTerm (relHalfTerm k4))))
        let goal4 : RelBussForm (ctx + 4) :=
          φ.subst (relBBSeqGenSubst tB4 (.var 3) arrNew4 (.var 0) (fun m => m.succ.succ.succ.succ))
        have hSplitCut : S2iProof (lvl + 1) Γ₄ (splitDisj :: goal4 :: Δ₄) :=
          RelLKBProof.weaken (fun _ h => h)
            (fun d hd => by
              rcases List.mem_cons.mp hd with rfl | hd'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd'))
            (allRelSigmaKb_cons_loc (isRelSigmaKb_of_isRelSigma0b (lvl + 1) rfl) hΔ₄)
            (relLKB_hierImpl hΔ₄ (.basic (.leSuccIff j4 (relBitLenTerm (relHalfTerm k4)))) hjLeSuccHalf)
        apply RelLKBProof.cut splitDisj (isRelSigmaKb_of_isRelSigma0b (lvl + 1) rfl) hSplitCut
        apply RelLKBProof.disjL (isRelSigmaKb_of_isRelSigma0b (lvl + 1) rfl)
          (isRelSigmaKb_of_isRelSigma0b (lvl + 1) rfl)
        · -- Case A: `j ≤ |half k|` -> reuse `hAllH` via `seqGetStepOld`!
          let ΓA := RelBussForm.le j4 (relBitLenTerm (relHalfTerm k4)) :: Γ₄
          have hΓA_1 : ∀ γ ∈ Γ₄, γ ∈ ΓA := fun _ h => List.mem_cons_of_mem _ h
          have hOldEq : S2iProof (lvl + 1) ΓA
              (.eq (relSeqGetTerm (relPairTerm (relPairTerm tB4 k4) arrNew4) j4)
                (relSeqGetTerm (relPairTerm (relPairTerm tB4 (relHalfTerm k4)) arrH4) j4) :: Δ₄) :=
            relLKB_mpBasicAx2 hΔ₄ (.seqGetStepOld tB4 k4 arrH4 yNew4 j4)
              (RelLKBProof.weaken hΓA_1 (fun _ h => h)
                (allRelSigmaKb_cons_loc (isRelSigmaKb_of_isRelSigma0b (lvl + 1) rfl) hΔ₄) hkGe1_4)
              (.ax List.mem_cons_self List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (lvl + 1) rfl))
          let bodyHalf5 : RelBussForm (ctx + 5) :=
            φ.subst (relBBSeqGenSubst tB5 (relHalfTerm (.var 4)) (.var 3) (.var 0)
              (fun m => m.succ.succ.succ.succ.succ))
          have hBodyHalf5_eq : ((bodyHalf3.rename (liftRen Fin.succ)).rename (liftRen Fin.succ)) =
              bodyHalf5 := by
            dsimp only [bodyHalf3, bodyHalf5, relBBSeqGenSubst]
            rw [relBussForm_rename_relBBSeqSubstRaw, relBussForm_rename_relBBSeqSubstRaw]
            have h0_3 : liftRen Fin.succ (liftRen Fin.succ (0 : Fin (ctx + 3))) = 0 := rfl
            have h1_3 : liftRen Fin.succ (liftRen Fin.succ (1 : Fin (ctx + 3))) = 3 := rfl
            have h2_3 : liftRen Fin.succ (liftRen Fin.succ (2 : Fin (ctx + 3))) = 4 := rfl
            have htB3_h : (tB3.rename (liftRen Fin.succ)).rename (liftRen Fin.succ) = tB5 := by
              dsimp only [tB5, tB4, tB3, tB2, tB1]; simp only [relPV1Term_rename_rename, liftRen_succ]
            simp only [relSeqGetTerm_rename_loc, relPairTerm_rename_loc, relHalfTerm_rename_loc,
              RelPV1Term.rename, h0_3, h1_3, h2_3, htB3_h]
            rfl
          have hSubHalf : bodyHalf5.subst (relSubstOne j4) =
              φ.subst (relBBSeqGenSubst tB4 (relHalfTerm k4) arrH4 j4
                (fun m => m.succ.succ.succ.succ)) := by
            dsimp only [bodyHalf5, relBBSeqGenSubst]
            rw [relBussForm_subst_relBBSeqSubstRaw _ _ _ (relSubstOne j4)
              (fun m => m.succ.succ.succ.succ) (fun _ => rfl)]
            simp only [relSeqGetTerm_subst_loc, relPairTerm_subst_loc, relHalfTerm_subst_loc,
              RelPV1Term.subst, relSubstOne, Fin.cases_succ, tB5, relPV1Term_substOne_rename_loc]
            rfl
          have hAllH_in_ΓA :
              RelBussForm.allSharp (relHalfTerm k4) bodyHalf5 ∈ ΓA := by
            have heq : (((RelBussForm.allSharp (relHalfTerm (.var 1)) bodyHalf3).rename
                Fin.succ).rename Fin.succ) =
                .allSharp (relHalfTerm k4) bodyHalf5 := by
              simp only [RelBussForm.rename, relHalfTerm_rename_loc, hBodyHalf5_eq]; rfl
            rw [← heq]
            dsimp only [ΓA, Γ₄, Γ₃, Γ₂a]
            simp only [List.map_cons]
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
          have hφOld : S2iProof (lvl + 1) ΓA
              (φ.subst (relBBSeqGenSubst tB4 (relHalfTerm k4) arrH4 j4
                (fun m => m.succ.succ.succ.succ)) :: Δ₄) := by
            rw [← hSubHalf]
            have hSubSig : IsRelSigmaKb (lvl + 1) (bodyHalf5.subst (relSubstOne j4)) = true := by
              rw [hSubHalf]; dsimp only [relBBSeqGenSubst]; rw [isRelSigmaKb_subst]; exact hφ
            apply RelLKBProof.weaken
              (Γ₁ := .allSharp (relHalfTerm k4) bodyHalf5 :: ΓA)
              (Δ₁ := bodyHalf5.subst (relSubstOne j4) :: Δ₄)
              (fun _ hm => by
                rcases List.mem_cons.mp hm with rfl | hm'
                · exact hAllH_in_ΓA
                · exact hm')
              (fun _ h => h) (allRelSigmaKb_cons_loc hSubSig hΔ₄)
            apply RelLKBProof.allSharpL j4 (allRelSigmaKb_cons_loc hSubSig hΔ₄)
            · exact .ax List.mem_cons_self List.mem_cons_self
                (isRelSigmaKb_of_isRelSigma0b (lvl + 1) rfl)
            · exact .ax List.mem_cons_self List.mem_cons_self hSubSig
          exact relLKB_bbSeq_eq hΔ₄ φ (isRelSigmaKb_mono (Nat.le_refl _) hφ)
            (relSeqGetTerm (relPairTerm (relPairTerm tB4 (relHalfTerm k4)) arrH4) j4)
            (relSeqGetTerm (relPairTerm (relPairTerm tB4 k4) arrNew4) j4)
            j4 j4 (fun m => m.succ.succ.succ.succ)
            (relLKB_eqSymm hΔ₄ _ _ hOldEq) (.eqRefl j4 List.mem_cons_self) hφOld
        · -- Case B: `j = succ |half k| = |k|` -> `seqGetStepNew`!
          let ΓB := RelBussForm.eq j4 (relSuccTerm (relBitLenTerm (relHalfTerm k4))) :: Γ₄
          have hΓB_1 : ∀ γ ∈ Γ₄, γ ∈ ΓB := fun _ h => List.mem_cons_of_mem _ h
          have hjEqLen : S2iProof (lvl + 1) ΓB (.eq j4 (relBitLenTerm k4) :: Δ₄) :=
            relLKB_eqTrans hΔ₄ j4 (relSuccTerm (relBitLenTerm (relHalfTerm k4))) (relBitLenTerm k4)
              (.ax List.mem_cons_self List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (lvl + 1) rfl))
              (RelLKBProof.weaken hΓB_1 (fun _ h => h)
                (allRelSigmaKb_cons_loc (isRelSigmaKb_of_isRelSigma0b (lvl + 1) rfl) hΔ₄)
                hSuccHalfLenEq)
          have hNewAtLen : S2iProof (lvl + 1) ΓB
              (.eq (relSeqGetTerm (relPairTerm (relPairTerm tB4 k4) arrNew4) (relBitLenTerm k4))
                yNew4 :: Δ₄) :=
            relLKB_mpBasicAx2 hΔ₄ (.seqGetStepNew tB4 k4 arrH4 yNew4)
              (RelLKBProof.weaken hΓB_1 (fun _ h => h)
                (allRelSigmaKb_cons_loc (isRelSigmaKb_of_isRelSigma0b (lvl + 1) rfl) hΔ₄) hkGe1_4)
              (RelLKBProof.weaken hΓB_1 (fun _ h => h)
                (allRelSigmaKb_cons_loc (isRelSigmaKb_of_isRelSigma0b (lvl + 1) rfl) hΔ₄) hyLeB_4)
          have hNewAtJ : S2iProof (lvl + 1) ΓB
              (.eq (relSeqGetTerm (relPairTerm (relPairTerm tB4 k4) arrNew4) j4) yNew4 :: Δ₄) := by
            let ψs : RelBussForm (ctx + 5) :=
              .eq (relSeqGetTerm (relPairTerm (relPairTerm tB5 (.var 4))
                (arrNew4.rename Fin.succ)) (.var 0)) (.var 2)
            have hsub : ∀ u : RelPV1Term (ctx + 4), ψs.subst (relSubstOne u) =
                .eq (relSeqGetTerm (relPairTerm (relPairTerm tB4 k4) arrNew4) u) yNew4 :=
              fun u => by
                simp only [ψs, RelBussForm.subst, relSeqGetTerm_subst_loc, relPairTerm_subst_loc,
                  tB5, relPV1Term_substOne_rename_loc, relSubstOne, Fin.cases_succ]
                rfl
            have hres := relLKB_cutEqSubstR hΔ₄ (relBitLenTerm k4) j4 ψs
              (isRelSigmaKb_of_isRelSigma0b (lvl + 1) rfl)
              (relLKB_eqSymm hΔ₄ _ _ hjEqLen) (by rw [hsub (relBitLenTerm k4)]; exact hNewAtLen)
            rwa [hsub j4] at hres
          have hφAtLen_in_ΓB : φ.subst (relBBSeqSubstRaw yNew4 (relBitLenTerm k4)
              (fun m => m.succ.succ.succ.succ)) ∈ ΓB := by
            have heq : (φ.subst (relBBSeqSubstRaw (.var 0) (relBitLenTerm (.var 2))
                (fun m => m.succ.succ.succ))).rename Fin.succ =
                φ.subst (relBBSeqSubstRaw yNew4 (relBitLenTerm k4)
                  (fun m => m.succ.succ.succ.succ)) := by
              rw [relBussForm_rename_relBBSeqSubstRaw]; rfl
            rw [← heq]
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              List.mem_cons_self))
          have hφAtLen : S2iProof (lvl + 1) ΓB
              (φ.subst (relBBSeqSubstRaw yNew4 (relBitLenTerm k4)
                (fun m => m.succ.succ.succ.succ)) :: Δ₄) :=
            .ax hφAtLen_in_ΓB List.mem_cons_self (by rw [isRelSigmaKb_subst]; exact hφ)
          exact relLKB_bbSeq_eq hΔ₄ φ (isRelSigmaKb_mono (Nat.le_refl _) hφ)
            yNew4 (relSeqGetTerm (relPairTerm (relPairTerm tB4 k4) arrNew4) j4)
            (relBitLenTerm k4) j4 (fun m => m.succ.succ.succ.succ)
            (relLKB_eqSymm hΔ₄ _ _ hNewAtJ) (relLKB_eqSymm hΔ₄ _ _ hjEqLen) hφAtLen
      -- Combine Base + Step via `relLKB_pind_from_pos` and cut `θ(tN)` to finish!
      have hInd : S2iProof (lvl + 1) [prem] [θ.subst (relSubstOne tN), concl] :=
        relLKB_pind_from_pos θ tN hθSig (Nat.le_refl _) hΔc hBase hStep
      apply RelLKBProof.cut (θ.subst (relSubstOne tN)) (by rw [isRelSigmaKb_subst]; exact hθSig)
        (RelLKBProof.weaken (fun _ h => h) (fun d hd => by
          rcases List.mem_cons.mp hd with rfl | hd'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ hd')
          (allRelSigmaKb_cons_loc (by rw [isRelSigmaKb_subst]; exact hθSig) hΔc) hInd)
      rw [hθSubOne tN]
      apply RelLKBProof.implL (isRelLowerKb_of_isRelSigma0b (lvl + 1) rfl)
      · exact .basicAx (.basic (.leRefl tN)) List.mem_cons_self
      · apply RelLKBProof.exBL (Nat.succ_le_succ (Nat.zero_le lvl))
        apply RelLKBProof.weaken
          (Γ₁ := [.conj (.le (relSuccTerm (.var 0)) (relBBSmashBound tN1 tB1))
              (.allSharp tN1
                (φ.subst (relBBSeqGenSubst tB2 (tN1.rename Fin.succ) (.var 1) (.var 0)
                  (fun m => m.succ.succ)))),
            .le (.var 0) ((relBBSmashBound tN tB).rename Fin.succ)])
          (Δ₁ := [concl.rename Fin.succ])
          (fun _ hm => by
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_singleton.mp hm' with rfl; exact List.mem_cons_self)
          (fun _ h => h) (allRelSigmaKb_map_rename Fin.succ hΔc)
        apply RelLKBProof.conjL
        change S2iProof (lvl + 1) _
          [(RelBussForm.exB (relBBSmashBound tN tB)
            (.allSharp tN1 (φ.subst (relBBSeqSubst tN tB)))).rename Fin.succ]
        rw [RelBussForm.rename]
        apply RelLKBProof.exBR (.var 0) (Nat.succ_le_succ (Nat.zero_le lvl)) (allRelSigmaKb_nil_loc _ _)
        · exact .ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (lvl + 1) rfl)
        · have hFinSub : (((RelBussForm.allSharp tN1 (φ.subst (relBBSeqSubst tN tB))).rename
              (liftRen Fin.succ)).subst (relSubstOne (.var 0))) =
              .allSharp tN1 (φ.subst (relBBSeqGenSubst tB2 tN2 (.var 1) (.var 0)
                (fun m => m.succ.succ))) := by
            rw [relBussForm_subst_rename]
            have hf : (fun j : Fin (ctx + 1) =>
                relSubstOne (RelPV1Term.var (ctx := ctx + 1) 0) (liftRen Fin.succ j)) =
                RelPV1Term.var := by
              funext j; cases j using Fin.cases <;> rfl
            rw [hf, relBussForm_subst_id]; rfl
          rw [hFinSub]
          exact .ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
            (by rw [isRelSigmaKb_allSharp_eq, isRelSigmaKb_subst]; exact hφ)

/-- Every `RelLKBProof mode fLvl indLvl Γ Δ` embeds into the unrestricted-cut proof system
`FullRelLKBProof mode indLvl Γ Δ`. -/
def relLKB_to_fullRelLKB {mode : IndMode} {fLvl indLvl : Nat} :
    ∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
      RelLKBProof mode fLvl indLvl Γ Δ → FullRelLKBProof mode indLvl Γ Δ
  | _, _, _, .ax h1 h2 _ => .ax h1 h2
  | _, _, _, .basicAx hax hm => .basicAx hax hm
  | _, _, _, .botL h => .botL h
  | _, _, _, .topR h => .topR h
  | _, _, _, .weaken h1 h2 _ d => .weaken h1 h2 (relLKB_to_fullRelLKB d)
  | _, _, _, .eqRefl t h => .eqRefl t h
  | _, _, _, .eqSubst t₁ t₂ φ _ => .eqSubst t₁ t₂ φ
  | _, _, _, .negL _ d => .negL (relLKB_to_fullRelLKB d)
  | _, _, _, .negR _ d => .negR (relLKB_to_fullRelLKB d)
  | _, _, _, .conjL d => .conjL (relLKB_to_fullRelLKB d)
  | _, _, _, .conjR _ d₁ d₂ => .conjR (relLKB_to_fullRelLKB d₁) (relLKB_to_fullRelLKB d₂)
  | _, _, _, .disjL _ _ d₁ d₂ => .disjL (relLKB_to_fullRelLKB d₁) (relLKB_to_fullRelLKB d₂)
  | _, _, _, .disjR d => .disjR (relLKB_to_fullRelLKB d)
  | _, _, _, .implL _ d₁ d₂ => .implL (relLKB_to_fullRelLKB d₁) (relLKB_to_fullRelLKB d₂)
  | _, _, _, .implR _ d => .implR (relLKB_to_fullRelLKB d)
  | _, _, _, .cut A _ d₁ d₂ => .cut A (relLKB_to_fullRelLKB d₁) (relLKB_to_fullRelLKB d₂)
  | _, _, _, .exBL _ d => .exBL (relLKB_to_fullRelLKB d)
  | _, _, _, .exBR u _ _ d₁ d₂ => .exBR u (relLKB_to_fullRelLKB d₁) (relLKB_to_fullRelLKB d₂)
  | _, _, _, .allBL u _ _ _ d₁ d₂ => .allBL u (relLKB_to_fullRelLKB d₁) (relLKB_to_fullRelLKB d₂)
  | _, _, _, .allBR _ _ _ d => .allBR (relLKB_to_fullRelLKB d)
  | _, _, _, .exSharpL d => .exSharpL (relLKB_to_fullRelLKB d)
  | _, _, _, .exSharpR u _ d₁ d₂ => .exSharpR u (relLKB_to_fullRelLKB d₁) (relLKB_to_fullRelLKB d₂)
  | _, _, _, .allSharpL u _ d₁ d₂ => .allSharpL u (relLKB_to_fullRelLKB d₁) (relLKB_to_fullRelLKB d₂)
  | _, _, _, .allSharpR _ _ d => .allSharpR (relLKB_to_fullRelLKB d)
  | _, _, _, .pind φ t hm hφ _ d₀ ds =>
      .pind φ t hm hφ (relLKB_to_fullRelLKB d₀) (relLKB_to_fullRelLKB ds)
  | _, _, _, .ind φ t hm hφ _ d₀ ds =>
      .ind φ t hm hφ (relLKB_to_fullRelLKB d₀) (relLKB_to_fullRelLKB ds)

/-- Implicational form of bounded collection `Sⁱ₂(α) ⊢ BBΣⁱ_b(α)` (`∀ i ≥ 1`) in `FullS2iProof`:
`Sⁱ₂(α) ⊢ (∀ x ≤ |tN|, ∃ y ≤ tB, φ(x, y)) → ∃ w ≤ smash(s1 tN, tB), ∀ x ≤ |tN|, φ(x, w[x])`. -/
def fullS2i_proves_bbSigmaB_i {i ctx : Nat} (hi : 1 ≤ i) (tN tB : RelPV1Term ctx)
    (φ : RelBussForm (ctx + 2)) (hφ : IsRelSigmaKb i φ = true) :
    FullS2iProof i [] [.impl (.allSharp tN (.exB (tB.rename Fin.succ) φ)) (relBBCollectionForm tN tB φ)] :=
  .implR (relLKB_to_fullRelLKB (s2i_proves_bbSigmaB_i_seq hi tN tB φ hφ))

/-- Sequent-form bounded collection for `Π^b_i(α)` formulas in `S^{i+1}_2(α)` (`∀ i : Nat`):
`S^{i+1}_2(α) ⊢ (∀ x ≤ |tN|, ∃ y ≤ tB, φ(x, y)) ⟹ (∃ w ≤ smash(s1 tN, tB), ∀ x ≤ |tN|, φ(x, w[x]))`. -/
def s2i_succ_proves_bbPiB_i_seq {i ctx : Nat} (tN tB : RelPV1Term ctx)
    (φ : RelBussForm (ctx + 2)) (hφ : IsRelPiKb i φ = true) :
    S2iProof (i + 1) [.allSharp tN (.exB (tB.rename Fin.succ) φ)] [relBBCollectionForm tN tB φ] :=
  s2i_proves_bbSigmaB_i_seq (Nat.succ_pos i) tN tB φ (isRelSigmaKb_succ_of_isRelPiKb i hφ)

/-- Implicational form of `BBΠ^b_i(α)` in `FullS2iProof (i + 1)` (`∀ i : Nat`):
`S^{i+1}_2(α) ⊢ (∀ x ≤ |tN|, ∃ y ≤ tB, φ(x, y)) → ∃ w ≤ smash(s1 tN, tB), ∀ x ≤ |tN|, φ(x, w[x])`
for every `Π^b_i(α)` formula `φ`. -/
def fullS2i_succ_proves_bbPiB_i {i ctx : Nat} (tN tB : RelPV1Term ctx)
    (φ : RelBussForm (ctx + 2)) (hφ : IsRelPiKb i φ = true) :
    FullS2iProof (i + 1) []
      [.impl (.allSharp tN (.exB (tB.rename Fin.succ) φ)) (relBBCollectionForm tN tB φ)] :=
  .implR (relLKB_to_fullRelLKB (s2i_succ_proves_bbPiB_i_seq tN tB φ hφ))

/-! ## Section 2: Dual Negation Rules and Formal `Σⁱ_b(α)-MAX` in `Tⁱ₂(α)` -/

/-- Variable shift `relShift1Ren` dropping index `1` (`Fin.succ 0`) in `(ctx + 2)`, matching the
insertion of a fresh witness/counterexample variable at position `1`. -/
def relShift1Ren {ctx : Nat} : Fin (ctx + 1) → Fin (ctx + 2) :=
  Fin.cases 0 (fun j => j.succ.succ)

private theorem relPV1Term_substOne_lift_relShift1Ren {ctx : Nat} (u : RelPV1Term ctx)
    (t : RelPV1Term (ctx + 1)) :
    (t.rename relShift1Ren).subst (liftRelSubst (relSubstOne u)) = t := by
  rw [relPV1Term_subst_rename]
  have hf : (fun j : Fin (ctx + 1) =>
      liftRelSubst (relSubstOne u) (relShift1Ren j)) = RelPV1Term.var := by
    funext j; cases j using Fin.cases <;> rfl
  rw [hf, relPV1Term_subst_id]

private theorem relBussForm_substOne_lift_relShift1Ren {ctx : Nat} (u : RelPV1Term ctx)
    (φ : RelBussForm (ctx + 1)) :
    (φ.rename relShift1Ren).subst (liftRelSubst (relSubstOne u)) = φ := by
  rw [relBussForm_subst_rename]
  have hf : (fun j : Fin (ctx + 1) =>
      liftRelSubst (relSubstOne u) (relShift1Ren j)) = RelPV1Term.var := by
    funext j; cases j using Fin.cases <;> rfl
  rw [hf, relBussForm_subst_id]

private theorem isRelPiKb_impl_of_isRelLowerKb : ∀ {k ctx : Nat} {A B : RelBussForm ctx},
    IsRelLowerKb k A = true → IsRelPiKb k B = true → IsRelPiKb k (.impl A B) = true
  | 0, _, _, _, hA, hB => by
      rw [isRelPiKb_zero]; simp only [IsRelSigma0b, Bool.and_eq_true]; exact ⟨hA, hB⟩
  | 1, _, _, _, hA, hB => by
      simp only [isRelPiKb_one, IsRelPi1b, Bool.and_eq_true]
      exact ⟨isRelSigma1b_of_isRelSigma0b hA, hB⟩
  | _ + 2, _, _, _, hA, hB => by
      simp only [isRelPiKb_impl_succ2, Bool.and_eq_true]; exact ⟨hA, hB⟩

private def relDualNegK_bot_pair {mode : IndMode} {fLvl indLvl ctx : Nat} (_hf : 1 ≤ fLvl) :
    (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
      RelLKBProof mode fLvl indLvl (.bot :: Γ) Δ →
      RelLKBProof mode fLvl indLvl Γ (relDualNegK .bot :: Δ)) ×
    (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
      RelLKBProof mode fLvl indLvl Γ (.bot :: Δ) →
      RelLKBProof mode fLvl indLvl (relDualNegK .bot :: Γ) Δ) :=
  ⟨fun _ _ => .topR List.mem_cons_self,
   fun hΔ h => .cut .bot (isRelSigmaKb_of_isRelSigma0b fLvl rfl)
     (.weaken (fun _ hg => List.mem_cons_of_mem _ hg) (fun _ hd => hd)
       (allRelSigmaKb_cons_loc (isRelSigmaKb_of_isRelSigma0b fLvl rfl) hΔ) h)
     (.botL List.mem_cons_self)⟩

private def relDualNegK_top_pair {mode : IndMode} {fLvl indLvl ctx : Nat} (_hf : 1 ≤ fLvl) :
    (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
      RelLKBProof mode fLvl indLvl (.top :: Γ) Δ →
      RelLKBProof mode fLvl indLvl Γ (relDualNegK .top :: Δ)) ×
    (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
      RelLKBProof mode fLvl indLvl Γ (.top :: Δ) →
      RelLKBProof mode fLvl indLvl (relDualNegK .top :: Γ) Δ) :=
  ⟨fun hΔ h => .cut .top (isRelSigmaKb_of_isRelSigma0b fLvl rfl)
     (.topR List.mem_cons_self)
     (.weaken (fun _ hg => hg) (fun _ hd => List.mem_cons_of_mem _ hd) hΔ h),
   fun _ _ => .botL List.mem_cons_self⟩

private def relDualNegK_neg_pair {mode : IndMode} {fLvl indLvl ctx : Nat} {ψ : RelBussForm ctx}
    (hψLo : IsRelLowerKb fLvl ψ = true) (hψSig : IsRelSigmaKb fLvl ψ = true)
    (hNegSig : IsRelSigmaKb fLvl (.neg ψ) = true) :
    (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
      RelLKBProof mode fLvl indLvl (.neg ψ :: Γ) Δ →
      RelLKBProof mode fLvl indLvl Γ (relDualNegK (.neg ψ) :: Δ)) ×
    (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
      RelLKBProof mode fLvl indLvl Γ (.neg ψ :: Δ) →
      RelLKBProof mode fLvl indLvl (relDualNegK (.neg ψ) :: Γ) Δ) :=
  ⟨fun hΔ h => .cut (.neg ψ) hNegSig
     (.negR hψLo (.ax List.mem_cons_self List.mem_cons_self hψSig))
     (.weaken (fun _ hg => hg) (fun _ hd => List.mem_cons_of_mem _ hd) hΔ h),
   fun hΔ h => .cut (.neg ψ) hNegSig
     (.weaken (fun _ hg => List.mem_cons_of_mem _ hg) (fun _ hd => hd)
       (allRelSigmaKb_cons_loc hNegSig hΔ) h)
     (.negL hψLo (.ax List.mem_cons_self List.mem_cons_self hψSig))⟩

private def relDualNegK_conj_pair {mode : IndMode} {fLvl indLvl ctx : Nat}
    {A B : RelBussForm ctx} (hAs : IsRelSigmaKb fLvl A = true) (hBs : IsRelSigmaKb fLvl B = true)
    (hdA : IsRelSigmaKb fLvl (relDualNegK A) = true)
    (hdB : IsRelSigmaKb fLvl (relDualNegK B) = true)
    (ihA : (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
        RelLKBProof mode fLvl indLvl (A :: Γ) Δ →
        RelLKBProof mode fLvl indLvl Γ (relDualNegK A :: Δ)) ×
      (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
        RelLKBProof mode fLvl indLvl Γ (A :: Δ) →
        RelLKBProof mode fLvl indLvl (relDualNegK A :: Γ) Δ))
    (ihB : (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
        RelLKBProof mode fLvl indLvl (B :: Γ) Δ →
        RelLKBProof mode fLvl indLvl Γ (relDualNegK B :: Δ)) ×
      (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
        RelLKBProof mode fLvl indLvl Γ (B :: Δ) →
        RelLKBProof mode fLvl indLvl (relDualNegK B :: Γ) Δ)) :
    (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
      RelLKBProof mode fLvl indLvl (.conj A B :: Γ) Δ →
      RelLKBProof mode fLvl indLvl Γ (relDualNegK (.conj A B) :: Δ)) ×
    (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
      RelLKBProof mode fLvl indLvl Γ (.conj A B :: Δ) →
      RelLKBProof mode fLvl indLvl (relDualNegK (.conj A B) :: Γ) Δ) := by
  have hConjS : IsRelSigmaKb fLvl (.conj A B) = true := by
    rw [isRelSigmaKb_conj_eq, Bool.and_eq_true]; exact ⟨hAs, hBs⟩
  refine ⟨fun {Γ Δ} hΔ h => ?_, fun {Γ Δ} hΔ h => ?_⟩
  · apply RelLKBProof.disjR
    apply ihA.1 (allRelSigmaKb_cons_loc hdB hΔ)
    apply ihB.1 hΔ
    exact .cut (.conj A B) hConjS
      (.conjR hΔ (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self hAs)
        (.ax List.mem_cons_self List.mem_cons_self hBs))
      (.weaken (fun _ hg => by
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg')))
        (fun _ hd => hd) hΔ h)
  · apply RelLKBProof.disjL hdA hdB
    · apply ihA.2 hΔ
      exact .cut (.conj A B) hConjS
        (.weaken (fun _ hg => hg) (fun _ hd => by
            rcases List.mem_cons.mp hd with rfl | hd'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd'))
          (allRelSigmaKb_cons_loc hConjS hΔ) h)
        (.conjL (.ax List.mem_cons_self List.mem_cons_self hAs))
    · apply ihB.2 hΔ
      exact .cut (.conj A B) hConjS
        (.weaken (fun _ hg => hg) (fun _ hd => by
            rcases List.mem_cons.mp hd with rfl | hd'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd'))
          (allRelSigmaKb_cons_loc hConjS hΔ) h)
        (.conjL (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self hBs))

private def relDualNegK_disj_pair {mode : IndMode} {fLvl indLvl ctx : Nat}
    {A B : RelBussForm ctx} (hAs : IsRelSigmaKb fLvl A = true) (hBs : IsRelSigmaKb fLvl B = true)
    (ihA : (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
        RelLKBProof mode fLvl indLvl (A :: Γ) Δ →
        RelLKBProof mode fLvl indLvl Γ (relDualNegK A :: Δ)) ×
      (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
        RelLKBProof mode fLvl indLvl Γ (A :: Δ) →
        RelLKBProof mode fLvl indLvl (relDualNegK A :: Γ) Δ))
    (ihB : (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
        RelLKBProof mode fLvl indLvl (B :: Γ) Δ →
        RelLKBProof mode fLvl indLvl Γ (relDualNegK B :: Δ)) ×
      (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
        RelLKBProof mode fLvl indLvl Γ (B :: Δ) →
        RelLKBProof mode fLvl indLvl (relDualNegK B :: Γ) Δ)) :
    (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
      RelLKBProof mode fLvl indLvl (.disj A B :: Γ) Δ →
      RelLKBProof mode fLvl indLvl Γ (relDualNegK (.disj A B) :: Δ)) ×
    (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
      RelLKBProof mode fLvl indLvl Γ (.disj A B :: Δ) →
      RelLKBProof mode fLvl indLvl (relDualNegK (.disj A B) :: Γ) Δ) := by
  have hDisjS : IsRelSigmaKb fLvl (.disj A B) = true := by
    rw [isRelSigmaKb_disj_eq, Bool.and_eq_true]; exact ⟨hAs, hBs⟩
  refine ⟨fun {Γ Δ} hΔ h => ?_, fun {Γ Δ} hΔ h => ?_⟩
  · apply RelLKBProof.conjR hΔ
    · apply ihA.1 hΔ
      exact .cut (.disj A B) hDisjS
        (.disjR (.ax List.mem_cons_self List.mem_cons_self hAs))
        (.weaken (fun _ hg => by
            rcases List.mem_cons.mp hg with rfl | hg'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg'))
          (fun _ hd => hd) hΔ h)
    · apply ihB.1 hΔ
      exact .cut (.disj A B) hDisjS
        (.disjR (.ax List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hBs))
        (.weaken (fun _ hg => by
            rcases List.mem_cons.mp hg with rfl | hg'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg'))
          (fun _ hd => hd) hΔ h)
  · apply RelLKBProof.conjL
    apply ihA.2 hΔ
    have hΔA : AllRelSigmaKb fLvl (A :: Δ) := allRelSigmaKb_cons_loc hAs hΔ
    apply RelLKBProof.weaken
      (Γ₁ := relDualNegK B :: Γ) (Δ₁ := A :: Δ) (fun _ hg => hg) (fun _ hd => hd) hΔA
    apply ihB.2 hΔA
    exact .cut (.disj A B) hDisjS
      (.weaken (fun _ hg => hg) (fun _ hd => by
          rcases List.mem_cons.mp hd with rfl | hd'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd')))
        (allRelSigmaKb_cons_loc hDisjS hΔ) h)
      (.disjL hAs hBs
        (.ax List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hAs)
        (.ax List.mem_cons_self List.mem_cons_self hBs))

private def relDualNegK_impl_pair {mode : IndMode} {fLvl indLvl ctx : Nat}
    {A B : RelBussForm ctx} (hALo : IsRelLowerKb fLvl A = true)
    (hBs : IsRelSigmaKb fLvl B = true)
    (ihB : (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
        RelLKBProof mode fLvl indLvl (B :: Γ) Δ →
        RelLKBProof mode fLvl indLvl Γ (relDualNegK B :: Δ)) ×
      (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
        RelLKBProof mode fLvl indLvl Γ (B :: Δ) →
        RelLKBProof mode fLvl indLvl (relDualNegK B :: Γ) Δ)) :
    (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
      RelLKBProof mode fLvl indLvl (.impl A B :: Γ) Δ →
      RelLKBProof mode fLvl indLvl Γ (relDualNegK (.impl A B) :: Δ)) ×
    (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
      RelLKBProof mode fLvl indLvl Γ (.impl A B :: Δ) →
      RelLKBProof mode fLvl indLvl (relDualNegK (.impl A B) :: Γ) Δ) := by
  have hAs : IsRelSigmaKb fLvl A = true := isRelSigmaKb_of_isRelLowerKb hALo
  have hImplS : IsRelSigmaKb fLvl (.impl A B) = true := by
    rw [isRelSigmaKb_impl_eq, Bool.and_eq_true]; exact ⟨hALo, hBs⟩
  refine ⟨fun {Γ Δ} hΔ h => ?_, fun {Γ Δ} hΔ h => ?_⟩
  · apply RelLKBProof.conjR hΔ
    · exact .cut (.impl A B) hImplS
        (.implR hALo (.ax List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hAs))
        (.weaken (fun _ hg => hg) (fun _ hd => List.mem_cons_of_mem _ hd) hΔ h)
    · apply ihB.1 hΔ
      exact .cut (.impl A B) hImplS
        (.implR hALo (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self hBs))
        (.weaken (fun _ hg => by
            rcases List.mem_cons.mp hg with rfl | hg'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg'))
          (fun _ hd => hd) hΔ h)
  · apply RelLKBProof.conjL
    apply RelLKBProof.weaken
      (Γ₁ := relDualNegK B :: A :: Γ) (Δ₁ := Δ)
      (fun _ hg => by
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp hg' with rfl | hg''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg''))
      (fun _ hd => hd) hΔ
    apply ihB.2 hΔ
    exact .cut (.impl A B) hImplS
      (.weaken (fun _ hg => List.mem_cons_of_mem _ hg)
        (fun _ hd => by
          rcases List.mem_cons.mp hd with rfl | hd'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd'))
        (allRelSigmaKb_cons_loc hImplS hΔ) h)
      (.implL hALo
        (.ax List.mem_cons_self List.mem_cons_self hAs)
        (.ax List.mem_cons_self List.mem_cons_self hBs))

private def relDualNegK_exSharp_pair {mode : IndMode} {fLvl indLvl ctx : Nat}
    (_hf : 1 ≤ fLvl) (t : RelPV1Term ctx) {ψ : RelBussForm (ctx + 1)}
    (hψS : IsRelSigmaKb fLvl ψ = true)
    (hdψS : IsRelSigmaKb fLvl (relDualNegK ψ) = true)
    (ihψ : (∀ {Γ Δ : List (RelBussForm (ctx + 1))}, AllRelSigmaKb fLvl Δ →
        RelLKBProof mode fLvl indLvl (ψ :: Γ) Δ →
        RelLKBProof mode fLvl indLvl Γ (relDualNegK ψ :: Δ)) ×
      (∀ {Γ Δ : List (RelBussForm (ctx + 1))}, AllRelSigmaKb fLvl Δ →
        RelLKBProof mode fLvl indLvl Γ (ψ :: Δ) →
        RelLKBProof mode fLvl indLvl (relDualNegK ψ :: Γ) Δ)) :
    (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
      RelLKBProof mode fLvl indLvl (.exSharp t ψ :: Γ) Δ →
      RelLKBProof mode fLvl indLvl Γ (relDualNegK (.exSharp t ψ) :: Δ)) ×
    (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
      RelLKBProof mode fLvl indLvl Γ (.exSharp t ψ :: Δ) →
      RelLKBProof mode fLvl indLvl (relDualNegK (.exSharp t ψ) :: Γ) Δ) := by
  have hExS : IsRelSigmaKb fLvl (.exSharp t ψ) = true := by
    rw [isRelSigmaKb_exSharp_eq]; exact hψS
  refine ⟨fun {Γ Δ} hΔ h => ?_, fun {Γ Δ} hΔ h => ?_⟩
  · apply RelLKBProof.allSharpR hdψS hΔ
    have hΔ' : AllRelSigmaKb fLvl (Δ.map (·.rename Fin.succ)) :=
      allRelSigmaKb_map_rename Fin.succ hΔ
    apply ihψ.1 hΔ'
    have hRen := relLKB_rename (r := Fin.succ) h
    rw [List.map_cons] at hRen
    exact .cut ((RelBussForm.exSharp t ψ).rename Fin.succ)
      (by rw [isRelSigmaKb_rename]; exact hExS)
      (RelLKBProof.exSharpR (.var 0) hΔ'
        (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
          (isRelSigmaKb_of_isRelSigma0b fLvl rfl))
        (by rw [relBussForm_substOne_var0_liftRen]; exact .ax List.mem_cons_self List.mem_cons_self hψS))
      (.weaken (fun _ hg => by
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg')))
        (fun _ hd => hd) hΔ' hRen)
  · exact .cut (.exSharp t ψ) hExS
      (.weaken (fun _ hg => List.mem_cons_of_mem _ hg) (fun _ hd => hd)
        (allRelSigmaKb_cons_loc hExS hΔ) h)
      (.exSharpL (by
        have hΔ' : AllRelSigmaKb fLvl (Δ.map (·.rename Fin.succ)) :=
          allRelSigmaKb_map_rename Fin.succ hΔ
        apply RelLKBProof.weaken
          (Γ₁ := (RelBussForm.allSharp t (relDualNegK ψ)).rename Fin.succ ::
            .le (.var 0) (relBitLenTerm (t.rename Fin.succ)) :: ψ :: Γ.map (·.rename Fin.succ))
          (Δ₁ := Δ.map (·.rename Fin.succ))
          (fun _ hg => by
            rcases List.mem_cons.mp hg with rfl | hg'
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · rcases List.mem_cons.mp hg' with rfl | hg''
              · exact List.mem_cons_self
              · rcases List.mem_cons.mp hg'' with rfl | hg'''
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · exact List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg''')))
          (fun _ hd => hd) hΔ'
        apply RelLKBProof.allSharpL (.var 0) hΔ'
          (.ax List.mem_cons_self List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b fLvl rfl))
        rw [relBussForm_substOne_var0_liftRen]
        exact ihψ.2 hΔ' (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self hψS)))

private def relDualNegK_allSharp_pair {mode : IndMode} {fLvl indLvl ctx : Nat}
    (_hf : 1 ≤ fLvl) (t : RelPV1Term ctx) {ψ : RelBussForm (ctx + 1)}
    (hψS : IsRelSigmaKb fLvl ψ = true)
    (hdψS : IsRelSigmaKb fLvl (relDualNegK ψ) = true)
    (ihψ : (∀ {Γ Δ : List (RelBussForm (ctx + 1))}, AllRelSigmaKb fLvl Δ →
        RelLKBProof mode fLvl indLvl (ψ :: Γ) Δ →
        RelLKBProof mode fLvl indLvl Γ (relDualNegK ψ :: Δ)) ×
      (∀ {Γ Δ : List (RelBussForm (ctx + 1))}, AllRelSigmaKb fLvl Δ →
        RelLKBProof mode fLvl indLvl Γ (ψ :: Δ) →
        RelLKBProof mode fLvl indLvl (relDualNegK ψ :: Γ) Δ)) :
    (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
      RelLKBProof mode fLvl indLvl (.allSharp t ψ :: Γ) Δ →
      RelLKBProof mode fLvl indLvl Γ (relDualNegK (.allSharp t ψ) :: Δ)) ×
    (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
      RelLKBProof mode fLvl indLvl Γ (.allSharp t ψ :: Δ) →
      RelLKBProof mode fLvl indLvl (relDualNegK (.allSharp t ψ) :: Γ) Δ) := by
  have hAllS : IsRelSigmaKb fLvl (.allSharp t ψ) = true := by
    rw [isRelSigmaKb_allSharp_eq]; exact hψS
  have hExDS : IsRelSigmaKb fLvl (.exSharp t (relDualNegK ψ)) = true := by
    rw [isRelSigmaKb_exSharp_eq]; exact hdψS
  refine ⟨fun {Γ Δ} hΔ h => ?_, fun {Γ Δ} hΔ h => ?_⟩
  · exact .cut (.allSharp t ψ) hAllS
      (RelLKBProof.allSharpR hψS (allRelSigmaKb_cons_loc hExDS hΔ)
        (by
          have hΔ' : AllRelSigmaKb fLvl (Δ.map (·.rename Fin.succ)) :=
            allRelSigmaKb_map_rename Fin.succ hΔ
          have hΔMid : AllRelSigmaKb fLvl
              ((RelBussForm.exSharp t (relDualNegK ψ)).rename Fin.succ :: ψ ::
                Δ.map (·.rename Fin.succ)) :=
            allRelSigmaKb_cons_loc (by rw [isRelSigmaKb_rename]; exact hExDS)
              (allRelSigmaKb_cons_loc hψS hΔ')
          apply RelLKBProof.weaken (Γ₁ := _)
            (Δ₁ := (RelBussForm.exSharp t (relDualNegK ψ)).rename Fin.succ :: ψ ::
              Δ.map (·.rename Fin.succ))
            (fun _ hg => hg)
            (fun _ hd => by
              rcases List.mem_cons.mp hd with rfl | hd'
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rcases List.mem_cons.mp hd' with rfl | hd''
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd''))
            hΔMid
          have hΔEx : AllRelSigmaKb fLvl (ψ :: Δ.map (·.rename Fin.succ)) :=
            allRelSigmaKb_cons_loc hψS hΔ'
          apply RelLKBProof.exSharpR (.var 0) hΔEx
            (.ax List.mem_cons_self List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b fLvl rfl))
          rw [relBussForm_substOne_var0_liftRen]
          exact ihψ.1 hΔEx (.ax List.mem_cons_self List.mem_cons_self hψS)))
      (.weaken (fun _ hg => hg) (fun _ hd => List.mem_cons_of_mem _ hd) hΔ h)
  · exact .cut (.allSharp t ψ) hAllS
      (.weaken (fun _ hg => List.mem_cons_of_mem _ hg) (fun _ hd => hd)
        (allRelSigmaKb_cons_loc hAllS hΔ) h)
      (.weaken
        (Γ₁ := .exSharp t (relDualNegK ψ) :: .allSharp t ψ :: Γ) (Δ₁ := Δ)
        (fun _ hg => by
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hg' with rfl | hg''
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg''))
        (fun _ hd => hd) hΔ
        (.exSharpL (by
          have hΔ' : AllRelSigmaKb fLvl (Δ.map (·.rename Fin.succ)) :=
            allRelSigmaKb_map_rename Fin.succ hΔ
          apply RelLKBProof.weaken
            (Γ₁ := (RelBussForm.allSharp t ψ).rename Fin.succ ::
              .le (.var 0) (relBitLenTerm (t.rename Fin.succ)) :: relDualNegK ψ ::
              Γ.map (·.rename Fin.succ))
            (Δ₁ := Δ.map (·.rename Fin.succ))
            (fun _ hg => by
              rcases List.mem_cons.mp hg with rfl | hg'
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
              · rcases List.mem_cons.mp hg' with rfl | hg''
                · exact List.mem_cons_self
                · rcases List.mem_cons.mp hg'' with rfl | hg'''
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                  · exact List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg''')))
            (fun _ hd => hd) hΔ'
          apply RelLKBProof.allSharpL (.var 0) hΔ'
            (.ax List.mem_cons_self List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b fLvl rfl))
          rw [relBussForm_substOne_var0_liftRen]
          apply RelLKBProof.weaken
            (Γ₁ := relDualNegK ψ :: ψ :: Γ.map (·.rename Fin.succ))
            (Δ₁ := Δ.map (·.rename Fin.succ))
            (fun _ hg => by
              rcases List.mem_cons.mp hg with rfl | hg'
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
              · rcases List.mem_cons.mp hg' with rfl | hg''
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg'')))
            (fun _ hd => hd) hΔ'
          exact ihψ.2 hΔ' (.ax List.mem_cons_self List.mem_cons_self hψS))))

private def relDualNegK_exB_pair {mode : IndMode} {fLvl indLvl ctx : Nat}
    (hf : 2 ≤ fLvl) (t : RelPV1Term ctx) {ψ : RelBussForm (ctx + 1)}
    (hψS : IsRelSigmaKb fLvl ψ = true) (hExS : IsRelSigmaKb fLvl (.exB t ψ) = true)
    (hPiD : IsRelPiKb (fLvl - 1) (relDualNegK ψ) = true)
    (ihψ : (∀ {Γ Δ : List (RelBussForm (ctx + 1))}, AllRelSigmaKb fLvl Δ →
        RelLKBProof mode fLvl indLvl (ψ :: Γ) Δ →
        RelLKBProof mode fLvl indLvl Γ (relDualNegK ψ :: Δ)) ×
      (∀ {Γ Δ : List (RelBussForm (ctx + 1))}, AllRelSigmaKb fLvl Δ →
        RelLKBProof mode fLvl indLvl Γ (ψ :: Δ) →
        RelLKBProof mode fLvl indLvl (relDualNegK ψ :: Γ) Δ)) :
    (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
      RelLKBProof mode fLvl indLvl (.exB t ψ :: Γ) Δ →
      RelLKBProof mode fLvl indLvl Γ (relDualNegK (.exB t ψ) :: Δ)) ×
    (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
      RelLKBProof mode fLvl indLvl Γ (.exB t ψ :: Δ) →
      RelLKBProof mode fLvl indLvl (relDualNegK (.exB t ψ) :: Γ) Δ) := by
  refine ⟨fun {Γ Δ} hΔ h => ?_, fun {Γ Δ} hΔ h => ?_⟩
  · apply RelLKBProof.allBR hf hPiD hΔ
    have hΔ' : AllRelSigmaKb fLvl (Δ.map (·.rename Fin.succ)) :=
      allRelSigmaKb_map_rename Fin.succ hΔ
    apply ihψ.1 hΔ'
    have hRen := relLKB_rename (r := Fin.succ) h
    rw [List.map_cons] at hRen
    exact .cut ((RelBussForm.exB t ψ).rename Fin.succ)
      (by rw [isRelSigmaKb_rename]; exact hExS)
      (RelLKBProof.exBR (.var 0) (by omega) hΔ'
        (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
          (isRelSigmaKb_of_isRelSigma0b fLvl rfl))
        (by rw [relBussForm_substOne_var0_liftRen]; exact .ax List.mem_cons_self List.mem_cons_self hψS))
      (.weaken (fun _ hg => by
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg')))
        (fun _ hd => hd) hΔ' hRen)
  · exact .cut (.exB t ψ) hExS
      (.weaken (fun _ hg => List.mem_cons_of_mem _ hg) (fun _ hd => hd)
        (allRelSigmaKb_cons_loc hExS hΔ) h)
      (.exBL (by omega) (by
        have hΔ' : AllRelSigmaKb fLvl (Δ.map (·.rename Fin.succ)) :=
          allRelSigmaKb_map_rename Fin.succ hΔ
        apply RelLKBProof.weaken
          (Γ₁ := (RelBussForm.allB t (relDualNegK ψ)).rename Fin.succ ::
            .le (.var 0) (t.rename Fin.succ) :: ψ :: Γ.map (·.rename Fin.succ))
          (Δ₁ := Δ.map (·.rename Fin.succ))
          (fun _ hg => by
            rcases List.mem_cons.mp hg with rfl | hg'
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · rcases List.mem_cons.mp hg' with rfl | hg''
              · exact List.mem_cons_self
              · rcases List.mem_cons.mp hg'' with rfl | hg'''
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · exact List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg''')))
          (fun _ hd => hd) hΔ'
        apply RelLKBProof.allBL (.var 0) hf
          (by rw [isRelPiKb_rename]; exact hPiD) hΔ'
          (.ax List.mem_cons_self List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b fLvl rfl))
        rw [relBussForm_substOne_var0_liftRen]
        exact ihψ.2 hΔ' (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self hψS)))

private def relDualNegK_allB_pair {mode : IndMode} {fLvl indLvl ctx : Nat}
    (hf : 2 ≤ fLvl) (t : RelPV1Term ctx) {ψ : RelBussForm (ctx + 1)}
    (hψS : IsRelSigmaKb fLvl ψ = true) (hψPi : IsRelPiKb (fLvl - 1) ψ = true)
    (hAllS : IsRelSigmaKb fLvl (.allB t ψ) = true)
    (hExDS : IsRelSigmaKb fLvl (.exB t (relDualNegK ψ)) = true)
    (hdψS : IsRelSigmaKb fLvl (relDualNegK ψ) = true)
    (ihψ : (∀ {Γ Δ : List (RelBussForm (ctx + 1))}, AllRelSigmaKb fLvl Δ →
        RelLKBProof mode fLvl indLvl (ψ :: Γ) Δ →
        RelLKBProof mode fLvl indLvl Γ (relDualNegK ψ :: Δ)) ×
      (∀ {Γ Δ : List (RelBussForm (ctx + 1))}, AllRelSigmaKb fLvl Δ →
        RelLKBProof mode fLvl indLvl Γ (ψ :: Δ) →
        RelLKBProof mode fLvl indLvl (relDualNegK ψ :: Γ) Δ)) :
    (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
      RelLKBProof mode fLvl indLvl (.allB t ψ :: Γ) Δ →
      RelLKBProof mode fLvl indLvl Γ (relDualNegK (.allB t ψ) :: Δ)) ×
    (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
      RelLKBProof mode fLvl indLvl Γ (.allB t ψ :: Δ) →
      RelLKBProof mode fLvl indLvl (relDualNegK (.allB t ψ) :: Γ) Δ) := by
  refine ⟨fun {Γ Δ} hΔ h => ?_, fun {Γ Δ} hΔ h => ?_⟩
  · exact .cut (.allB t ψ) hAllS
      (RelLKBProof.allBR hf hψPi (allRelSigmaKb_cons_loc hExDS hΔ)
        (by
          have hΔ' : AllRelSigmaKb fLvl (Δ.map (·.rename Fin.succ)) :=
            allRelSigmaKb_map_rename Fin.succ hΔ
          have hΔMid : AllRelSigmaKb fLvl
              ((RelBussForm.exB t (relDualNegK ψ)).rename Fin.succ :: ψ ::
                Δ.map (·.rename Fin.succ)) :=
            allRelSigmaKb_cons_loc (by rw [isRelSigmaKb_rename]; exact hExDS)
              (allRelSigmaKb_cons_loc hψS hΔ')
          apply RelLKBProof.weaken (Γ₁ := _)
            (Δ₁ := (RelBussForm.exB t (relDualNegK ψ)).rename Fin.succ :: ψ ::
              Δ.map (·.rename Fin.succ))
            (fun _ hg => hg)
            (fun _ hd => by
              rcases List.mem_cons.mp hd with rfl | hd'
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rcases List.mem_cons.mp hd' with rfl | hd''
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd''))
            hΔMid
          have hΔEx : AllRelSigmaKb fLvl (ψ :: Δ.map (·.rename Fin.succ)) :=
            allRelSigmaKb_cons_loc hψS hΔ'
          apply RelLKBProof.exBR (.var 0) (by omega) hΔEx
            (.ax List.mem_cons_self List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b fLvl rfl))
          rw [relBussForm_substOne_var0_liftRen]
          exact ihψ.1 hΔEx (.ax List.mem_cons_self List.mem_cons_self hψS)))
      (.weaken (fun _ hg => hg) (fun _ hd => List.mem_cons_of_mem _ hd) hΔ h)
  · exact .cut (.allB t ψ) hAllS
      (.weaken (fun _ hg => List.mem_cons_of_mem _ hg) (fun _ hd => hd)
        (allRelSigmaKb_cons_loc hAllS hΔ) h)
      (.weaken
        (Γ₁ := .exB t (relDualNegK ψ) :: .allB t ψ :: Γ) (Δ₁ := Δ)
        (fun _ hg => by
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hg' with rfl | hg''
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg''))
        (fun _ hd => hd) hΔ
        (.exBL (by omega) (by
          have hΔ' : AllRelSigmaKb fLvl (Δ.map (·.rename Fin.succ)) :=
            allRelSigmaKb_map_rename Fin.succ hΔ
          apply RelLKBProof.weaken
            (Γ₁ := (RelBussForm.allB t ψ).rename Fin.succ ::
              .le (.var 0) (t.rename Fin.succ) :: relDualNegK ψ :: Γ.map (·.rename Fin.succ))
            (Δ₁ := Δ.map (·.rename Fin.succ))
            (fun _ hg => by
              rcases List.mem_cons.mp hg with rfl | hg'
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
              · rcases List.mem_cons.mp hg' with rfl | hg''
                · exact List.mem_cons_self
                · rcases List.mem_cons.mp hg'' with rfl | hg'''
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                  · exact List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg''')))
            (fun _ hd => hd) hΔ'
          apply RelLKBProof.allBL (.var 0) hf (by rw [isRelPiKb_rename]; exact hψPi) hΔ'
            (.ax List.mem_cons_self List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b fLvl rfl))
          rw [relBussForm_substOne_var0_liftRen]
          apply RelLKBProof.weaken
            (Γ₁ := relDualNegK ψ :: ψ :: Γ.map (·.rename Fin.succ))
            (Δ₁ := Δ.map (·.rename Fin.succ))
            (fun _ hg => by
              rcases List.mem_cons.mp hg with rfl | hg'
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
              · rcases List.mem_cons.mp hg' with rfl | hg''
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg'')))
            (fun _ hd => hd) hΔ'
          exact ihψ.2 hΔ' (.ax List.mem_cons_self List.mem_cons_self hψS))))

private def lkb_relDualNegK_rules_s0 {mode : IndMode} {fLvl indLvl : Nat} (hf : 1 ≤ fLvl) :
    ∀ {ctx : Nat} (φ : RelBussForm ctx), IsRelSigma0b φ = true →
      (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
        RelLKBProof mode fLvl indLvl (φ :: Γ) Δ →
        RelLKBProof mode fLvl indLvl Γ (relDualNegK φ :: Δ)) ×
      (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
        RelLKBProof mode fLvl indLvl Γ (φ :: Δ) →
        RelLKBProof mode fLvl indLvl (relDualNegK φ :: Γ) Δ)
  | _, .bot, _ => relDualNegK_bot_pair hf
  | _, .top, _ => relDualNegK_top_pair hf
  | _, .eq _ _, _ => ⟨fun _ h => .negR (isRelLowerKb_of_isRelSigma0b fLvl rfl) h,
      fun _ h => .negL (isRelLowerKb_of_isRelSigma0b fLvl rfl) h⟩
  | _, .le _ _, _ => ⟨fun _ h => .negR (isRelLowerKb_of_isRelSigma0b fLvl rfl) h,
      fun _ h => .negL (isRelLowerKb_of_isRelSigma0b fLvl rfl) h⟩
  | _, .neg ψ, h =>
      relDualNegK_neg_pair (isRelLowerKb_of_isRelSigma0b fLvl h)
        (isRelSigmaKb_of_isRelSigma0b fLvl h) (isRelSigmaKb_of_isRelSigma0b fLvl h)
  | _, .conj A B, h => by
      simp only [IsRelSigma0b, Bool.and_eq_true] at h
      exact relDualNegK_conj_pair (isRelSigmaKb_of_isRelSigma0b fLvl h.1)
        (isRelSigmaKb_of_isRelSigma0b fLvl h.2)
        (isRelSigmaKb_of_isRelSigma0b fLvl
          (by simpa [isRelSigmaKb_zero] using isRelPiKb_relDualNegK (k := 0) h.1))
        (isRelSigmaKb_of_isRelSigma0b fLvl
          (by simpa [isRelSigmaKb_zero] using isRelPiKb_relDualNegK (k := 0) h.2))
        (lkb_relDualNegK_rules_s0 hf A h.1) (lkb_relDualNegK_rules_s0 hf B h.2)
  | _, .disj A B, h => by
      simp only [IsRelSigma0b, Bool.and_eq_true] at h
      exact relDualNegK_disj_pair (isRelSigmaKb_of_isRelSigma0b fLvl h.1)
        (isRelSigmaKb_of_isRelSigma0b fLvl h.2)
        (lkb_relDualNegK_rules_s0 hf A h.1) (lkb_relDualNegK_rules_s0 hf B h.2)
  | _, .impl A B, h => by
      simp only [IsRelSigma0b, Bool.and_eq_true] at h
      exact relDualNegK_impl_pair (isRelLowerKb_of_isRelSigma0b fLvl h.1)
        (isRelSigmaKb_of_isRelSigma0b fLvl h.2) (lkb_relDualNegK_rules_s0 hf B h.2)
  | _, .exB _ _, h => by cases h
  | _, .allB _ _, h => by cases h
  | _, .exSharp t ψ, h =>
      relDualNegK_exSharp_pair hf t (isRelSigmaKb_of_isRelSigma0b fLvl h)
        (isRelSigmaKb_of_isRelSigma0b fLvl
          (by simpa [isRelSigmaKb_zero] using isRelPiKb_relDualNegK (k := 0) h))
        (lkb_relDualNegK_rules_s0 hf ψ h)
  | _, .allSharp t ψ, h =>
      relDualNegK_allSharp_pair hf t (isRelSigmaKb_of_isRelSigma0b fLvl h)
        (isRelSigmaKb_of_isRelSigma0b fLvl
          (by simpa [isRelSigmaKb_zero] using isRelPiKb_relDualNegK (k := 0) h))
        (lkb_relDualNegK_rules_s0 hf ψ h)

private def lkb_relDualNegK_rules_1 {mode : IndMode} {fLvl indLvl : Nat} (hf : 2 ≤ fLvl) :
    ∀ {ctx : Nat} (φ : RelBussForm ctx),
      ((IsRelSigmaKb 1 φ = true →
        (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
          RelLKBProof mode fLvl indLvl (φ :: Γ) Δ →
          RelLKBProof mode fLvl indLvl Γ (relDualNegK φ :: Δ)) ×
        (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
          RelLKBProof mode fLvl indLvl Γ (φ :: Δ) →
          RelLKBProof mode fLvl indLvl (relDualNegK φ :: Γ) Δ)) ×
       (IsRelPiKb 1 φ = true →
        (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
          RelLKBProof mode fLvl indLvl (φ :: Γ) Δ →
          RelLKBProof mode fLvl indLvl Γ (relDualNegK φ :: Δ)) ×
        (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
          RelLKBProof mode fLvl indLvl Γ (φ :: Δ) →
          RelLKBProof mode fLvl indLvl (relDualNegK φ :: Γ) Δ)))
  | _, .bot => ⟨fun _ => relDualNegK_bot_pair (by omega),
      fun _ => relDualNegK_bot_pair (by omega)⟩
  | _, .top => ⟨fun _ => relDualNegK_top_pair (by omega),
      fun _ => relDualNegK_top_pair (by omega)⟩
  | _, .eq _ _ => ⟨fun _ => ⟨fun _ h => .negR (isRelLowerKb_of_isRelSigma0b fLvl rfl) h,
        fun _ h => .negL (isRelLowerKb_of_isRelSigma0b fLvl rfl) h⟩,
      fun _ => ⟨fun _ h => .negR (isRelLowerKb_of_isRelSigma0b fLvl rfl) h,
        fun _ h => .negL (isRelLowerKb_of_isRelSigma0b fLvl rfl) h⟩⟩
  | _, .le _ _ => ⟨fun _ => ⟨fun _ h => .negR (isRelLowerKb_of_isRelSigma0b fLvl rfl) h,
        fun _ h => .negL (isRelLowerKb_of_isRelSigma0b fLvl rfl) h⟩,
      fun _ => ⟨fun _ h => .negR (isRelLowerKb_of_isRelSigma0b fLvl rfl) h,
        fun _ h => .negL (isRelLowerKb_of_isRelSigma0b fLvl rfl) h⟩⟩
  | _, .neg ψ =>
      ⟨fun h => relDualNegK_neg_pair (isRelLowerKb_of_isRelSigma0b fLvl h)
          (isRelSigmaKb_of_isRelSigma0b fLvl h) (isRelSigmaKb_of_isRelSigma0b fLvl h),
       fun h =>
          have hψ1 : IsRelSigmaKb 1 ψ = true := h
          relDualNegK_neg_pair (isRelLowerKb_mono hf (isRelLowerKb_succ_of_isRelSigmaKb hψ1))
            (isRelSigmaKb_mono (by omega) hψ1)
            (isRelSigmaKb_mono hf (isRelSigmaKb_succ_of_isRelPiKb 1 h))⟩
  | _, .conj A B =>
      ⟨fun h => by
          rw [isRelSigmaKb_conj_eq, Bool.and_eq_true] at h
          exact relDualNegK_conj_pair (isRelSigmaKb_mono (by omega) h.1)
            (isRelSigmaKb_mono (by omega) h.2)
            (isRelSigmaKb_mono hf (isRelSigmaKb_succ_of_isRelPiKb 1 (isRelPiKb_relDualNegK h.1)))
            (isRelSigmaKb_mono hf (isRelSigmaKb_succ_of_isRelPiKb 1 (isRelPiKb_relDualNegK h.2)))
            ((lkb_relDualNegK_rules_1 hf A).1 h.1) ((lkb_relDualNegK_rules_1 hf B).1 h.2),
       fun h => by
          rw [isRelPiKb_conj_eq, Bool.and_eq_true] at h
          exact relDualNegK_conj_pair
            (isRelSigmaKb_mono hf (isRelSigmaKb_succ_of_isRelPiKb 1 h.1))
            (isRelSigmaKb_mono hf (isRelSigmaKb_succ_of_isRelPiKb 1 h.2))
            (isRelSigmaKb_mono (by omega) (isRelSigmaKb_relDualNegK h.1))
            (isRelSigmaKb_mono (by omega) (isRelSigmaKb_relDualNegK h.2))
            ((lkb_relDualNegK_rules_1 hf A).2 h.1) ((lkb_relDualNegK_rules_1 hf B).2 h.2)⟩
  | _, .disj A B =>
      ⟨fun h => by
          rw [isRelSigmaKb_disj_eq, Bool.and_eq_true] at h
          exact relDualNegK_disj_pair (isRelSigmaKb_mono (by omega) h.1)
            (isRelSigmaKb_mono (by omega) h.2)
            ((lkb_relDualNegK_rules_1 hf A).1 h.1) ((lkb_relDualNegK_rules_1 hf B).1 h.2),
       fun h => by
          rw [isRelPiKb_disj_eq, Bool.and_eq_true] at h
          exact relDualNegK_disj_pair
            (isRelSigmaKb_mono hf (isRelSigmaKb_succ_of_isRelPiKb 1 h.1))
            (isRelSigmaKb_mono hf (isRelSigmaKb_succ_of_isRelPiKb 1 h.2))
            ((lkb_relDualNegK_rules_1 hf A).2 h.1) ((lkb_relDualNegK_rules_1 hf B).2 h.2)⟩
  | _, .impl A B =>
      ⟨fun h => by
          rw [isRelSigmaKb_impl_eq, Bool.and_eq_true] at h
          exact relDualNegK_impl_pair (isRelLowerKb_mono (by omega) h.1)
            (isRelSigmaKb_mono (by omega) h.2) ((lkb_relDualNegK_rules_1 hf B).1 h.2),
       fun h => by
          simp only [isRelPiKb_one, IsRelPi1b, Bool.and_eq_true] at h
          exact relDualNegK_impl_pair (isRelLowerKb_mono hf (isRelLowerKb_succ_of_isRelSigmaKb h.1))
            (isRelSigmaKb_mono hf (isRelSigmaKb_succ_of_isRelPiKb 1 h.2))
            ((lkb_relDualNegK_rules_1 hf B).2 h.2)⟩
  | _, .exB t ψ =>
      ⟨fun h => by
          rw [isRelSigmaKb_exB_succ_eq] at h
          exact relDualNegK_exB_pair hf t (isRelSigmaKb_mono (by omega) h)
            (isRelSigmaKb_mono hf (by rw [isRelSigmaKb_exB_succ_eq]; exact isRelSigmaKb_succ 1 h))
            (isRelPiKb_mono (by omega) (isRelPiKb_relDualNegK h))
            ((lkb_relDualNegK_rules_1 hf ψ).1 h),
       fun h => by cases h⟩
  | _, .allB t ψ =>
      ⟨(fun h => by cases h),
       fun h => by
          have hψ1 : IsRelPiKb 1 ψ = true := h
          have hExDS : IsRelSigmaKb fLvl (.exB t (relDualNegK ψ)) = true :=
            isRelSigmaKb_mono (by omega) (by
              rw [isRelSigmaKb_exB_succ_eq]
              exact isRelSigmaKb_succ 1 (isRelSigmaKb_relDualNegK hψ1))
          exact relDualNegK_allB_pair hf t
            (isRelSigmaKb_mono hf (isRelSigmaKb_succ_of_isRelPiKb 1 hψ1))
            (isRelPiKb_mono (by omega) hψ1)
            (isRelSigmaKb_mono hf (isRelSigmaKb_succ_of_isRelPiKb 1 h))
            hExDS (isRelSigmaKb_mono (by omega) (isRelSigmaKb_relDualNegK hψ1))
            ((lkb_relDualNegK_rules_1 hf ψ).2 hψ1)⟩
  | _, .exSharp t ψ =>
      ⟨fun h => by
          rw [isRelSigmaKb_exSharp_eq] at h
          exact relDualNegK_exSharp_pair (by omega) t (isRelSigmaKb_mono (by omega) h)
            (isRelSigmaKb_mono hf (isRelSigmaKb_succ_of_isRelPiKb 1 (isRelPiKb_relDualNegK h)))
            ((lkb_relDualNegK_rules_1 hf ψ).1 h),
       fun h => by
          rw [isRelPiKb_exSharp_eq] at h
          exact relDualNegK_exSharp_pair (by omega) t
            (isRelSigmaKb_mono hf (isRelSigmaKb_succ_of_isRelPiKb 1 h))
            (isRelSigmaKb_mono (by omega) (isRelSigmaKb_relDualNegK h))
            ((lkb_relDualNegK_rules_1 hf ψ).2 h)⟩
  | _, .allSharp t ψ =>
      ⟨fun h => by
          rw [isRelSigmaKb_allSharp_eq] at h
          exact relDualNegK_allSharp_pair (by omega) t (isRelSigmaKb_mono (by omega) h)
            (isRelSigmaKb_mono hf (isRelSigmaKb_succ_of_isRelPiKb 1 (isRelPiKb_relDualNegK h)))
            ((lkb_relDualNegK_rules_1 hf ψ).1 h),
       fun h => by
          rw [isRelPiKb_allSharp_eq] at h
          exact relDualNegK_allSharp_pair (by omega) t
            (isRelSigmaKb_mono hf (isRelSigmaKb_succ_of_isRelPiKb 1 h))
            (isRelSigmaKb_mono (by omega) (isRelSigmaKb_relDualNegK h))
            ((lkb_relDualNegK_rules_1 hf ψ).2 h)⟩

private def lkb_relDualNegK_rules_succ2 {mode : IndMode} {fLvl indLvl : Nat}
    (m : Nat) (hk : m + 3 ≤ fLvl)
    (ihPrev : ∀ {c : Nat} (ψ : RelBussForm c),
      ((IsRelSigmaKb (m + 1) ψ = true →
        (∀ {Γ Δ : List (RelBussForm c)}, AllRelSigmaKb fLvl Δ →
          RelLKBProof mode fLvl indLvl (ψ :: Γ) Δ →
          RelLKBProof mode fLvl indLvl Γ (relDualNegK ψ :: Δ)) ×
        (∀ {Γ Δ : List (RelBussForm c)}, AllRelSigmaKb fLvl Δ →
          RelLKBProof mode fLvl indLvl Γ (ψ :: Δ) →
          RelLKBProof mode fLvl indLvl (relDualNegK ψ :: Γ) Δ)) ×
       (IsRelPiKb (m + 1) ψ = true →
        (∀ {Γ Δ : List (RelBussForm c)}, AllRelSigmaKb fLvl Δ →
          RelLKBProof mode fLvl indLvl (ψ :: Γ) Δ →
          RelLKBProof mode fLvl indLvl Γ (relDualNegK ψ :: Δ)) ×
        (∀ {Γ Δ : List (RelBussForm c)}, AllRelSigmaKb fLvl Δ →
          RelLKBProof mode fLvl indLvl Γ (ψ :: Δ) →
          RelLKBProof mode fLvl indLvl (relDualNegK ψ :: Γ) Δ)))) :
    ∀ {ctx : Nat} (φ : RelBussForm ctx),
      ((IsRelSigmaKb (m + 2) φ = true →
        (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
          RelLKBProof mode fLvl indLvl (φ :: Γ) Δ →
          RelLKBProof mode fLvl indLvl Γ (relDualNegK φ :: Δ)) ×
        (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
          RelLKBProof mode fLvl indLvl Γ (φ :: Δ) →
          RelLKBProof mode fLvl indLvl (relDualNegK φ :: Γ) Δ)) ×
       (IsRelPiKb (m + 2) φ = true →
        (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
          RelLKBProof mode fLvl indLvl (φ :: Γ) Δ →
          RelLKBProof mode fLvl indLvl Γ (relDualNegK φ :: Δ)) ×
        (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
          RelLKBProof mode fLvl indLvl Γ (φ :: Δ) →
          RelLKBProof mode fLvl indLvl (relDualNegK φ :: Γ) Δ)))
  | _, .bot => ⟨fun _ => relDualNegK_bot_pair (by omega),
      fun _ => relDualNegK_bot_pair (by omega)⟩
  | _, .top => ⟨fun _ => relDualNegK_top_pair (by omega),
      fun _ => relDualNegK_top_pair (by omega)⟩
  | _, .eq _ _ => ⟨fun _ => ⟨fun _ h => .negR (isRelLowerKb_of_isRelSigma0b fLvl rfl) h,
        fun _ h => .negL (isRelLowerKb_of_isRelSigma0b fLvl rfl) h⟩,
      fun _ => ⟨fun _ h => .negR (isRelLowerKb_of_isRelSigma0b fLvl rfl) h,
        fun _ h => .negL (isRelLowerKb_of_isRelSigma0b fLvl rfl) h⟩⟩
  | _, .le _ _ => ⟨fun _ => ⟨fun _ h => .negR (isRelLowerKb_of_isRelSigma0b fLvl rfl) h,
        fun _ h => .negL (isRelLowerKb_of_isRelSigma0b fLvl rfl) h⟩,
      fun _ => ⟨fun _ h => .negR (isRelLowerKb_of_isRelSigma0b fLvl rfl) h,
        fun _ h => .negL (isRelLowerKb_of_isRelSigma0b fLvl rfl) h⟩⟩
  | _, .neg ψ =>
      ⟨fun h => by
          rw [isRelSigmaKb_neg_succ2] at h
          exact relDualNegK_neg_pair (isRelLowerKb_mono (by omega) h)
            (isRelSigmaKb_mono (by omega) (isRelSigmaKb_of_isRelLowerKb h))
            (isRelSigmaKb_mono (by omega) (isRelSigmaKb_neg_of_isRelLowerKb h)),
       fun h => by
          rw [isRelPiKb_neg_succ2] at h
          exact relDualNegK_neg_pair (isRelLowerKb_mono (by omega) h)
            (isRelSigmaKb_mono (by omega) (isRelSigmaKb_of_isRelLowerKb h))
            (isRelSigmaKb_mono (by omega) (isRelSigmaKb_neg_of_isRelLowerKb h))⟩
  | _, .conj A B =>
      ⟨fun h => by
          rw [isRelSigmaKb_conj_succ2, Bool.and_eq_true] at h
          exact relDualNegK_conj_pair (isRelSigmaKb_mono (by omega) h.1)
            (isRelSigmaKb_mono (by omega) h.2)
            (isRelSigmaKb_mono hk (isRelSigmaKb_succ_of_isRelPiKb (m + 2) (isRelPiKb_relDualNegK h.1)))
            (isRelSigmaKb_mono hk (isRelSigmaKb_succ_of_isRelPiKb (m + 2) (isRelPiKb_relDualNegK h.2)))
            ((lkb_relDualNegK_rules_succ2 m hk ihPrev A).1 h.1)
            ((lkb_relDualNegK_rules_succ2 m hk ihPrev B).1 h.2),
       fun h => by
          rw [isRelPiKb_conj_eq, Bool.and_eq_true] at h
          exact relDualNegK_conj_pair
            (isRelSigmaKb_mono hk (isRelSigmaKb_succ_of_isRelPiKb (m + 2) h.1))
            (isRelSigmaKb_mono hk (isRelSigmaKb_succ_of_isRelPiKb (m + 2) h.2))
            (isRelSigmaKb_mono (by omega) (isRelSigmaKb_relDualNegK h.1))
            (isRelSigmaKb_mono (by omega) (isRelSigmaKb_relDualNegK h.2))
            ((lkb_relDualNegK_rules_succ2 m hk ihPrev A).2 h.1)
            ((lkb_relDualNegK_rules_succ2 m hk ihPrev B).2 h.2)⟩
  | _, .disj A B =>
      ⟨fun h => by
          rw [isRelSigmaKb_disj_succ2, Bool.and_eq_true] at h
          exact relDualNegK_disj_pair (isRelSigmaKb_mono (by omega) h.1)
            (isRelSigmaKb_mono (by omega) h.2)
            ((lkb_relDualNegK_rules_succ2 m hk ihPrev A).1 h.1)
            ((lkb_relDualNegK_rules_succ2 m hk ihPrev B).1 h.2),
       fun h => by
          rw [isRelPiKb_disj_eq, Bool.and_eq_true] at h
          exact relDualNegK_disj_pair
            (isRelSigmaKb_mono hk (isRelSigmaKb_succ_of_isRelPiKb (m + 2) h.1))
            (isRelSigmaKb_mono hk (isRelSigmaKb_succ_of_isRelPiKb (m + 2) h.2))
            ((lkb_relDualNegK_rules_succ2 m hk ihPrev A).2 h.1)
            ((lkb_relDualNegK_rules_succ2 m hk ihPrev B).2 h.2)⟩
  | _, .impl A B =>
      ⟨fun h => by
          rw [isRelSigmaKb_impl_succ2, Bool.and_eq_true] at h
          exact relDualNegK_impl_pair (isRelLowerKb_mono (by omega) h.1)
            (isRelSigmaKb_mono (by omega) h.2) ((lkb_relDualNegK_rules_succ2 m hk ihPrev B).1 h.2),
       fun h => by
          rw [isRelPiKb_impl_succ2, Bool.and_eq_true] at h
          exact relDualNegK_impl_pair (isRelLowerKb_mono (by omega) h.1)
            (isRelSigmaKb_mono hk (isRelSigmaKb_succ_of_isRelPiKb (m + 2) h.2))
            ((lkb_relDualNegK_rules_succ2 m hk ihPrev B).2 h.2)⟩
  | _, .exB t ψ =>
      ⟨fun h => by
          rw [isRelSigmaKb_exB_succ2] at h
          exact relDualNegK_exB_pair (by omega) t (isRelSigmaKb_mono (by omega) h)
            (isRelSigmaKb_mono hk (by rw [isRelSigmaKb_exB_succ2]; exact isRelSigmaKb_succ (m + 2) h))
            (isRelPiKb_mono (by omega) (isRelPiKb_relDualNegK h))
            ((lkb_relDualNegK_rules_succ2 m hk ihPrev ψ).1 h),
       fun h => by
          have hψ1 : IsRelSigmaKb (m + 1) ψ = true := h
          exact relDualNegK_exB_pair (by omega) t (isRelSigmaKb_mono (by omega) hψ1)
            (isRelSigmaKb_mono hk (isRelSigmaKb_succ_of_isRelPiKb (m + 2) h))
            (isRelPiKb_mono (by omega) (isRelPiKb_relDualNegK hψ1)) ((ihPrev ψ).1 hψ1)⟩
  | _, .allB t ψ =>
      ⟨fun h => by
          rw [isRelSigmaKb_allB_succ2] at h
          have hExDS : IsRelSigmaKb fLvl (.exB t (relDualNegK ψ)) = true :=
            isRelSigmaKb_mono (by omega) (by
              rw [isRelSigmaKb_exB_succ_eq]
              exact isRelSigmaKb_mono (by omega) (isRelSigmaKb_relDualNegK h))
          exact relDualNegK_allB_pair (by omega) t
            (isRelSigmaKb_mono (by omega) (isRelSigmaKb_succ_of_isRelPiKb (m + 1) h))
            (isRelPiKb_mono (by omega) h)
            (isRelSigmaKb_mono hk (isRelSigmaKb_succ (m + 2) h))
            hExDS (isRelSigmaKb_mono (by omega) (isRelSigmaKb_relDualNegK h)) ((ihPrev ψ).2 h),
       fun h => by
          rw [isRelPiKb_allB_succ_eq] at h
          have hExDS : IsRelSigmaKb fLvl (.exB t (relDualNegK ψ)) = true :=
            isRelSigmaKb_mono (by omega) (by
              rw [isRelSigmaKb_exB_succ2]
              exact isRelSigmaKb_succ (m + 2) (isRelSigmaKb_relDualNegK h))
          exact relDualNegK_allB_pair (by omega) t
            (isRelSigmaKb_mono hk (isRelSigmaKb_succ_of_isRelPiKb (m + 2) h))
            (isRelPiKb_mono (by omega) h)
            (isRelSigmaKb_mono hk (isRelSigmaKb_succ_of_isRelPiKb (m + 2) h))
            hExDS (isRelSigmaKb_mono (by omega) (isRelSigmaKb_relDualNegK h))
            ((lkb_relDualNegK_rules_succ2 m hk ihPrev ψ).2 h)⟩
  | _, .exSharp t ψ =>
      ⟨fun h => by
          rw [isRelSigmaKb_exSharp_succ2] at h
          exact relDualNegK_exSharp_pair (by omega) t (isRelSigmaKb_mono (by omega) h)
            (isRelSigmaKb_mono hk (isRelSigmaKb_succ_of_isRelPiKb (m + 2) (isRelPiKb_relDualNegK h)))
            ((lkb_relDualNegK_rules_succ2 m hk ihPrev ψ).1 h),
       fun h => by
          rw [isRelPiKb_exSharp_eq] at h
          exact relDualNegK_exSharp_pair (by omega) t
            (isRelSigmaKb_mono hk (isRelSigmaKb_succ_of_isRelPiKb (m + 2) h))
            (isRelSigmaKb_mono (by omega) (isRelSigmaKb_relDualNegK h))
            ((lkb_relDualNegK_rules_succ2 m hk ihPrev ψ).2 h)⟩
  | _, .allSharp t ψ =>
      ⟨fun h => by
          rw [isRelSigmaKb_allSharp_succ2] at h
          exact relDualNegK_allSharp_pair (by omega) t (isRelSigmaKb_mono (by omega) h)
            (isRelSigmaKb_mono hk (isRelSigmaKb_succ_of_isRelPiKb (m + 2) (isRelPiKb_relDualNegK h)))
            ((lkb_relDualNegK_rules_succ2 m hk ihPrev ψ).1 h),
       fun h => by
          rw [isRelPiKb_allSharp_eq] at h
          exact relDualNegK_allSharp_pair (by omega) t
            (isRelSigmaKb_mono hk (isRelSigmaKb_succ_of_isRelPiKb (m + 2) h))
            (isRelSigmaKb_mono (by omega) (isRelSigmaKb_relDualNegK h))
            ((lkb_relDualNegK_rules_succ2 m hk ihPrev ψ).2 h)⟩

private def lkb_relDualNegK_rules_aux {mode : IndMode} {fLvl indLvl : Nat} :
    ∀ (k : Nat), k + 1 ≤ fLvl → ∀ {ctx : Nat} (φ : RelBussForm ctx),
      ((IsRelSigmaKb k φ = true →
        (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
          RelLKBProof mode fLvl indLvl (φ :: Γ) Δ →
          RelLKBProof mode fLvl indLvl Γ (relDualNegK φ :: Δ)) ×
        (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
          RelLKBProof mode fLvl indLvl Γ (φ :: Δ) →
          RelLKBProof mode fLvl indLvl (relDualNegK φ :: Γ) Δ)) ×
       (IsRelPiKb k φ = true →
        (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
          RelLKBProof mode fLvl indLvl (φ :: Γ) Δ →
          RelLKBProof mode fLvl indLvl Γ (relDualNegK φ :: Δ)) ×
        (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb fLvl Δ →
          RelLKBProof mode fLvl indLvl Γ (φ :: Δ) →
          RelLKBProof mode fLvl indLvl (relDualNegK φ :: Γ) Δ)))
  | 0, hk, _, φ =>
      ⟨lkb_relDualNegK_rules_s0 hk φ, lkb_relDualNegK_rules_s0 hk φ⟩
  | 1, hk, _, φ => lkb_relDualNegK_rules_1 hk φ
  | m + 2, hk, _, φ =>
      lkb_relDualNegK_rules_succ2 m hk
        (fun ψ => lkb_relDualNegK_rules_aux (m + 1) (by omega) ψ) φ

/-- Syntactic `RelLKBProof` introduction and elimination rules for `relDualNegK` at anchor
level `fLvl = i + 1` (`1 ≤ i`), valid for every `Σⁱ_b(α)` formula `φ` and arbitrary
induction mode/level. -/
def lkb_relDualNegK_rules {mode : IndMode} {i indLvl : Nat} (_ : 1 ≤ i)
    {ctx : Nat} (φ : RelBussForm ctx) (hφ : IsRelSigmaKb i φ = true) :
    (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb (i + 1) Δ →
      RelLKBProof mode (i + 1) indLvl (φ :: Γ) Δ →
      RelLKBProof mode (i + 1) indLvl Γ (relDualNegK φ :: Δ)) ×
    (∀ {Γ Δ : List (RelBussForm ctx)}, AllRelSigmaKb (i + 1) Δ →
      RelLKBProof mode (i + 1) indLvl Γ (φ :: Δ) →
      RelLKBProof mode (i + 1) indLvl (relDualNegK φ :: Γ) Δ) :=
  (lkb_relDualNegK_rules_aux i (Nat.le_refl _) φ).1 hφ

/-- Maximal-witness formula `relMaxWitnessForm_i t φ` expressing:
`∃ y ≤ t, φ(y) ∧ ∀ z ≤ t, succ y ≤ z → relDualNegK φ(z)` (semantically `¬ φ(z)`). -/
def relMaxWitnessForm_i {ctx : Nat} (t : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) :
    RelBussForm ctx :=
  .exB t (.conj φ (.allB (t.rename Fin.succ)
    (.impl (.le (relSuccTerm (.var 1)) (.var 0)) (relDualNegK (φ.rename relShift1Ren)))))

/-- For EVERY `i ≥ 1` and `φ ∈ Σⁱ_b(α)`, `relMaxWitnessForm_i t φ` belongs to `Σⁱ⁺¹_b(α)`. -/
theorem isRelSigmaKb_relMaxWitnessForm_i {i ctx : Nat} (hi : 1 ≤ i)
    (t : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) (hφ : IsRelSigmaKb i φ = true) :
    IsRelSigmaKb (i + 1) (relMaxWitnessForm_i t φ) = true := by
  cases i with
  | zero => omega
  | succ k =>
      dsimp only [relMaxWitnessForm_i]
      rw [isRelSigmaKb_exB_succ_eq, isRelSigmaKb_conj_eq, isRelSigmaKb_allB_succ2, Bool.and_eq_true]
      refine ⟨isRelSigmaKb_succ (k + 1) hφ,
        isRelPiKb_impl_of_isRelLowerKb (isRelLowerKb_of_isRelSigma0b (k + 1) rfl) ?_⟩
      exact isRelPiKb_relDualNegK (by rw [isRelSigmaKb_rename]; exact hφ)

/-- Standard-model semantics of `relMaxWitnessForm_i t φ` across every oracle `α : Oracle`. -/
theorem relSat_relMaxWitnessForm_i_iff (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (t : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) :
    RelSat α ρ (relMaxWitnessForm_i t φ) ↔
      ∃ y ≤ evalRelTerm α ρ t, RelSat α (consEnv y ρ) φ ∧
        ∀ z ≤ evalRelTerm α ρ t, y < z → ¬ RelSat α (consEnv z ρ) φ := by
  simp only [relMaxWitnessForm_i, RelSat, evalRelTerm_rename, consEnv_succ,
    relSat_relDualNegK_iff, relSat_rename]
  constructor
  · rintro ⟨y, hy, hφy, hmax⟩
    refine ⟨y, hy, hφy, fun z hz hlt hφz => ?_⟩
    have hlt' : evalRelTerm α (consEnv z (consEnv y ρ)) (relSuccTerm (.var 1)) ≤ z := by
      simp only [evalRelTerm_succ, evalRelTerm]; change y + 1 ≤ z; omega
    have hnd := hmax z hz hlt'
    have hce : (fun j => consEnv z (consEnv y ρ) (relShift1Ren j)) = consEnv z ρ := by
      funext j; cases j using Fin.cases <;> rfl
    rw [hce] at hnd; exact hnd hφz
  · rintro ⟨y, hy, hφy, hmax⟩
    refine ⟨y, hy, hφy, fun z hz hle => ?_⟩
    have hlt : y < z := by
      simp only [evalRelTerm_succ, evalRelTerm] at hle; change y + 1 ≤ z at hle; omega
    have hce : (fun j => consEnv z (consEnv y ρ) (relShift1Ren j)) = consEnv z ρ := by
      funext j; cases j using Fin.cases <;> rfl
    rw [hce]; exact hmax z hz hlt

/-- **Formal `Tⁱ₂(α)` Proof of `Σⁱ_b(α)-MAX` (`ti2Conserv_proves_relSigmaKb_max`):**
For EVERY level `i ≥ 1`, every term `t`, and every `Σⁱ_b(α)` formula `φ`, `Ti2ConservProof i`
formally derives `[∃ y ≤ t, φ(y)] ⊢ [relMaxWitnessForm_i t φ]` via linear `Σⁱ_b(α)-IND` on
`θ(k) := ∃ y ≤ t, k ≤ y ∧ φ(y)`. -/
def ti2Conserv_proves_relSigmaKb_max {i ctx : Nat} (hi : 1 ≤ i)
    (t : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) (hφ : IsRelSigmaKb i φ = true) :
    Ti2ConservProof i [.exB t φ] [relMaxWitnessForm_i t φ] := by
  have hMaxSig : IsRelSigmaKb (i + 1) (relMaxWitnessForm_i t φ) = true :=
    isRelSigmaKb_relMaxWitnessForm_i hi t φ hφ
  have hΔM : AllRelSigmaKb (i + 1) [relMaxWitnessForm_i t φ] :=
    allRelSigmaKb_cons_loc hMaxSig (allRelSigmaKb_nil_loc _ _)
  let θ : RelBussForm (ctx + 1) :=
    .exB (t.rename Fin.succ) (.conj (.le (.var 1) (.var 0)) (φ.rename relShift1Ren))
  have hθ_sig : IsRelSigmaKb i θ = true := by
    cases i with
    | zero => omega
    | succ k =>
        dsimp only [θ]
        rw [isRelSigmaKb_exB_succ_eq, isRelSigmaKb_conj_eq, Bool.and_eq_true]
        exact ⟨isRelSigmaKb_of_isRelSigma0b (k + 1) rfl, by rw [isRelSigmaKb_rename]; exact hφ⟩
  have hθ_sub_term : ∀ u : RelPV1Term ctx,
      θ.subst (relSubstOne u) = .exB t (.conj (.le (u.rename Fin.succ) (.var 0)) φ) := by
    intro u
    have hsh : (φ.rename relShift1Ren).subst (liftRelSubst (relSubstOne u)) = φ :=
      relBussForm_substOne_lift_relShift1Ren u φ
    simp only [θ, RelBussForm.subst, RelPV1Term.subst, relPV1Term_substOne_rename_loc, hsh]
    rfl
  have hθ_sub_succ : θ.subst (relSubstZeroInPlace (relSuccTerm (.var 0))) =
      .exB (t.rename Fin.succ)
        (.conj (.le (relSuccTerm (.var 1)) (.var 0)) (φ.rename relShift1Ren)) := by
    have hsh : (φ.rename relShift1Ren).subst (liftRelSubst (relSubstZeroInPlace (relSuccTerm (.var 0)))) =
        φ.rename relShift1Ren := by
      rw [relBussForm_subst_rename]
      have hf : (fun j : Fin (ctx + 1) =>
          liftRelSubst (relSubstZeroInPlace (relSuccTerm (RelPV1Term.var (ctx := ctx + 1) 0)))
            (relShift1Ren j)) = fun j => .var (relShift1Ren j) := by
        funext j; cases j using Fin.cases <;> rfl
      rw [hf, relBussForm_subst_var]
    have ht1 : (t.rename Fin.succ).subst (relSubstZeroInPlace (relSuccTerm (.var 0))) =
        t.rename Fin.succ :=
      relPV1Term_substZeroInPlace_weaken_loc t (relSuccTerm (.var 0))
    simp only [θ, RelBussForm.subst, RelBussForm.exB.injEq, RelBussForm.conj.injEq,
      RelBussForm.le.injEq]
    exact ⟨ht1, ⟨by simp only [RelPV1Term.subst, liftRelSubst, Fin.cases_succ, relSubstZeroInPlace,
      Fin.cases_zero, relSuccTerm_rename_loc]; rfl, rfl⟩, hsh⟩
  -- Base case (`k = 0`): `[∃ y ≤ t, φ(y)] ⊢ [θ(0), relMaxWitnessForm_i t φ]`.
  have hBase : Ti2ConservProof i [.exB t φ]
      [θ.subst (relSubstOne relZeroTerm), relMaxWitnessForm_i t φ] := by
    apply RelLKBProof.exBL (by omega)
    rw [List.map_nil, List.map_cons, List.map_cons, List.map_nil, hθ_sub_term relZeroTerm]
    have hΔ1 : AllRelSigmaKb (i + 1) [(relMaxWitnessForm_i t φ).rename Fin.succ] :=
      allRelSigmaKb_map_rename Fin.succ hΔM
    apply RelLKBProof.exBR (.var 0) (by omega) hΔ1
      (.ax List.mem_cons_self List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl))
    have hbody : ((RelBussForm.conj (.le (relZeroTerm.rename Fin.succ) (.var 0)) φ).rename
        (liftRen Fin.succ)).subst (relSubstOne (.var 0)) = .conj (.le relZeroTerm (.var 0)) φ := by
      rw [relBussForm_substOne_var0_liftRen]
      simp only [RelBussForm.conj.injEq, RelBussForm.le.injEq, true_and, and_true,
        relZeroTerm_rename_loc]
    rw [hbody]
    apply RelLKBProof.conjR hΔ1
      (.basicAx (.basic (.leZero (.var 0))) List.mem_cons_self)
      (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self (isRelSigmaKb_succ i hφ))
  -- Step case (`k → succ k`).
  have hStep : Ti2ConservProof i
      (θ :: .le (relSuccTerm (.var 0)) ((relSuccTerm t).rename Fin.succ) ::
        [RelBussForm.rename Fin.succ (.exB t φ)])
      (θ.subst (relSubstZeroInPlace (relSuccTerm (.var 0))) ::
        [RelBussForm.rename Fin.succ (relMaxWitnessForm_i t φ)]) := by
    apply RelLKBProof.exBL (by omega)
    rw [List.map_cons, List.map_cons, List.map_nil, List.map_cons, List.map_cons, List.map_nil]
    let t2 : RelPV1Term (ctx + 2) := (t.rename Fin.succ).rename Fin.succ
    let φ2 : RelBussForm (ctx + 2) := φ.rename relShift1Ren
    let θSucc2 : RelBussForm (ctx + 2) :=
      (θ.subst (relSubstZeroInPlace (relSuccTerm (.var 0)))).rename Fin.succ
    let max2 : RelBussForm (ctx + 2) :=
      ((relMaxWitnessForm_i t φ).rename Fin.succ).rename Fin.succ
    have hθSucc2_sig : IsRelSigmaKb (i + 1) θSucc2 = true := by
      rw [isRelSigmaKb_rename, isRelSigmaKb_subst]; exact isRelSigmaKb_succ i hθ_sig
    have hMax2_sig : IsRelSigmaKb (i + 1) max2 = true := by
      rw [isRelSigmaKb_rename, isRelSigmaKb_rename]; exact hMaxSig
    have hφ2_sig : IsRelSigmaKb i φ2 = true := by rw [isRelSigmaKb_rename]; exact hφ
    have hθSucc2_eq : θSucc2 = .exB t2
        (.conj (.le (relSuccTerm (.var 2)) (.var 0)) (φ2.rename (liftRen Fin.succ))) := by
      dsimp only [θSucc2, t2, φ2]; rw [hθ_sub_succ]
      simp only [RelBussForm.rename, RelBussForm.exB.injEq, RelBussForm.conj.injEq,
        RelBussForm.le.injEq, true_and, and_true, relSuccTerm_rename_loc, RelPV1Term.rename]
      exact ⟨rfl, rfl⟩
    have hMax2_eq : max2 = .exB t2 (.conj (φ2.rename (liftRen Fin.succ))
        (.allB (t2.rename Fin.succ) (.impl (.le (relSuccTerm (.var 1)) (.var 0))
          (relDualNegK (((φ.rename relShift1Ren).rename (liftRen (liftRen Fin.succ))).rename
            (liftRen (liftRen Fin.succ))))))) := by
      dsimp only [max2, relMaxWitnessForm_i, t2, φ2]
      simp only [RelBussForm.rename, relDualNegK_rename]
      congr 1; congr 1
      simp only [relPV1Term_rename_rename]
      congr 1
    apply RelLKBProof.weaken
      (Γ₁ := [.conj (.le (.var 1) (.var 0)) φ2, .le (.var 0) t2]) (Δ₁ := [θSucc2, max2])
      (fun _ hg => by
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp hg' with rfl | h'; exact List.mem_cons_self; cases h')
      (fun _ hd => hd) (allRelSigmaKb_cons_loc hθSucc2_sig (allRelSigmaKb_cons_loc hMax2_sig
        (allRelSigmaKb_nil_loc _ _)))
    apply RelLKBProof.conjL
    apply RelLKBProof.cut (.disj (.le (.var 0) (.var 1)) (.le (relSuccTerm (.var 1)) (.var 0)))
      (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)
      (.basicAx (.arith (.ltSucc (.var 0) (.var 1))) List.mem_cons_self)
    apply RelLKBProof.disjL (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)
      (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)
    · -- Subcase A: `y ≤ k` and `k ≤ y` ⇒ `y = k`, witness `max2`!
      have hΔ2 : AllRelSigmaKb (i + 1) [θSucc2, max2] :=
        allRelSigmaKb_cons_loc hθSucc2_sig (allRelSigmaKb_cons_loc hMax2_sig (allRelSigmaKb_nil_loc _ _))
      have hEqYK : Ti2ConservProof i
          [.le (.var 0) (.var 1), .le (.var 1) (.var 0), φ2, .le (.var 0) t2]
          (.eq (.var 0) (.var 1) :: [θSucc2, max2]) :=
        relLKB_leAntisym hΔ2 (.var 0) (.var 1)
          (.ax List.mem_cons_self List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl))
          (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
            (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl))
      apply RelLKBProof.cut (.eq (.var 0) (.var 1)) (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl) hEqYK
      have hΔswap : AllRelSigmaKb (i + 1) [max2, θSucc2] :=
        allRelSigmaKb_cons_loc hMax2_sig (allRelSigmaKb_cons_loc hθSucc2_sig (allRelSigmaKb_nil_loc _ _))
      apply RelLKBProof.weaken (Γ₁ := [.eq (.var 0) (.var 1), φ2, .le (.var 0) t2])
        (Δ₁ := [max2, θSucc2])
        (fun _ hg => by
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp hg' with rfl | hg''
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                List.mem_cons_self))
            · rcases List.mem_cons.mp hg'' with rfl | h'
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ List.mem_cons_self)))
              · cases h')
        (fun _ hd => by
          rcases List.mem_cons.mp hd with rfl | hd'
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hd' with rfl | h'; exact List.mem_cons_self; cases h')
        hΔswap
      have hΔθ : AllRelSigmaKb (i + 1) [θSucc2] :=
        allRelSigmaKb_cons_loc hθSucc2_sig (allRelSigmaKb_nil_loc _ _)
      rw [hMax2_eq]
      apply RelLKBProof.exBR (.var 0) (by omega) hΔθ
        (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl))
      have hSubMax : (RelBussForm.conj (φ2.rename (liftRen Fin.succ))
          (.allB (t2.rename Fin.succ) (.impl (.le (relSuccTerm (.var 1)) (.var 0))
            (relDualNegK (((φ.rename relShift1Ren).rename (liftRen (liftRen Fin.succ))).rename
              (liftRen (liftRen Fin.succ))))))).subst (relSubstOne (.var 0)) =
          .conj φ2 (.allB t2 (.impl (.le (relSuccTerm (.var 1)) (.var 0))
            (relDualNegK (φ2.rename relShift1Ren)))) := by
        have h1 : (φ2.rename (liftRen Fin.succ)).subst (relSubstOne (.var 0)) = φ2 :=
          relBussForm_substOne_var0_liftRen φ2
        have h2 : ((((φ.rename relShift1Ren).rename (liftRen (liftRen Fin.succ))).rename
            (liftRen (liftRen Fin.succ)))).subst (liftRelSubst (relSubstOne (.var 0))) =
            φ2.rename relShift1Ren := by
          simp only [φ2, relBussForm_rename_rename, relBussForm_subst_rename]
          have hf : (fun j : Fin (ctx + 1) =>
              liftRelSubst (relSubstOne (RelPV1Term.var (ctx := ctx + 2) 0))
                (liftRen (liftRen Fin.succ) (liftRen (liftRen Fin.succ) (relShift1Ren j)))) =
              fun j => RelPV1Term.var (relShift1Ren (relShift1Ren j)) := by
            funext j; cases j using Fin.cases <;> rfl
          rw [hf, relBussForm_subst_var]
        simp only [RelBussForm.subst, RelBussForm.conj.injEq, RelBussForm.allB.injEq,
          RelBussForm.impl.injEq, RelBussForm.le.injEq, relDualNegK_subst, h1,
          relPV1Term_substOne_rename_loc, h2, true_and, and_true, relSuccTerm_subst_loc,
          RelPV1Term.subst]
        exact ⟨rfl, rfl⟩
      rw [hSubMax]
      apply RelLKBProof.conjR hΔθ
        (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self (isRelSigmaKb_succ i hφ2_sig))
      have hPiBody : IsRelPiKb i (.impl (.le (relSuccTerm (.var 1)) (.var 0))
          (relDualNegK (φ2.rename relShift1Ren))) = true :=
        isRelPiKb_impl_of_isRelLowerKb (isRelLowerKb_of_isRelSigma0b i rfl)
          (isRelPiKb_relDualNegK (by rw [isRelSigmaKb_rename]; exact hφ2_sig))
      apply RelLKBProof.allBR (fLvl := i + 1) (by omega) hPiBody hΔθ
      simp only [List.map_cons, List.map_nil]
      apply RelLKBProof.implR (isRelLowerKb_of_isRelSigma0b (i + 1) rfl)
      have hΔθ3 : AllRelSigmaKb (i + 1) [θSucc2.rename Fin.succ] :=
        allRelSigmaKb_map_rename Fin.succ hΔθ
      apply (lkb_relDualNegK_rules hi (φ2.rename relShift1Ren)
        (by rw [isRelSigmaKb_rename]; exact hφ2_sig)).1 hΔθ3
      apply RelLKBProof.weaken (Γ₁ := [φ2.rename relShift1Ren, .le (relSuccTerm (.var 1)) (.var 0),
          .le (.var 0) (t2.rename Fin.succ), .eq (.var 1) (.var 2)])
        (Δ₁ := [θSucc2.rename Fin.succ])
        (fun _ hg => by
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp hg' with rfl | hg''
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_cons.mp hg'' with rfl | hg'''
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
              · rcases List.mem_cons.mp hg''' with rfl | h'
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ List.mem_cons_self))
                · cases h')
        (fun _ hd => hd) hΔθ3
      have hθ3_ren : θSucc2.rename Fin.succ = .exB (t2.rename Fin.succ)
          (.conj (.le (relSuccTerm (.var 3)) (.var 0))
            ((φ2.rename (liftRen Fin.succ)).rename (liftRen Fin.succ))) := by
        rw [hθSucc2_eq]
        simp only [RelBussForm.rename, RelBussForm.exB.injEq, RelBussForm.conj.injEq,
          RelBussForm.le.injEq, true_and, and_true, relSuccTerm_rename_loc, RelPV1Term.rename]
        exact ⟨rfl, rfl⟩
      rw [hθ3_ren]
      apply RelLKBProof.exBR (.var 0) (by omega) (allRelSigmaKb_nil_loc _ _)
        (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl))
      have hSubθ3 : (RelBussForm.conj (.le (relSuccTerm (.var 3)) (.var 0))
          ((φ2.rename (liftRen Fin.succ)).rename (liftRen Fin.succ))).subst (relSubstOne (.var 0)) =
          .conj (.le (relSuccTerm (.var 2)) (.var 0)) (φ2.rename relShift1Ren) := by
        have hφ3 : ((φ2.rename (liftRen Fin.succ)).rename (liftRen Fin.succ)).subst
            (relSubstOne (.var 0)) = φ2.rename relShift1Ren := by
          rw [relBussForm_rename_rename, relBussForm_subst_rename]
          have hf : (fun j : Fin (ctx + 2) =>
              relSubstOne (RelPV1Term.var (ctx := ctx + 3) 0)
                (liftRen Fin.succ (liftRen Fin.succ j))) =
              fun j => RelPV1Term.var (relShift1Ren j) := by
            funext j; cases j using Fin.cases <;> rfl
          rw [hf, relBussForm_subst_var]
        simp only [RelBussForm.subst, RelBussForm.conj.injEq, RelBussForm.le.injEq,
          true_and, and_true, hφ3, relSuccTerm_subst_loc, RelPV1Term.subst]
        exact ⟨rfl, rfl⟩
      rw [hSubθ3]
      apply RelLKBProof.conjR (allRelSigmaKb_nil_loc _ _)
      · have h2 : (RelBussForm.le (relSuccTerm (.var 0)) (.var 1)).subst
            (relSubstOne (RelPV1Term.var (ctx := ctx + 3) 2)) =
            .le (relSuccTerm (.var 2)) (.var 0) := by
          simp only [RelBussForm.subst, RelBussForm.le.injEq, true_and, and_true,
            relSuccTerm_subst_loc, RelPV1Term.subst]
          exact ⟨rfl, rfl⟩
        rw [← h2]
        exact relLKB_cutEqSubstR (allRelSigmaKb_nil_loc (i + 1) (ctx + 3)) (.var 1) (.var 2)
          (.le (relSuccTerm (.var 0)) (.var 1)) (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)
          (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            List.mem_cons_self))) List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl))
          (by
            have h1 : (RelBussForm.le (relSuccTerm (.var 0)) (.var 1)).subst
                (relSubstOne (RelPV1Term.var (ctx := ctx + 3) 1)) =
                .le (relSuccTerm (.var 1)) (.var 0) := by
              simp only [RelBussForm.subst, RelBussForm.le.injEq, true_and, and_true,
                relSuccTerm_subst_loc, RelPV1Term.subst]
              exact ⟨rfl, rfl⟩
            rw [h1]
            exact .ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
              (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl))
      · exact .ax List.mem_cons_self List.mem_cons_self
          (by rw [isRelSigmaKb_rename]; exact isRelSigmaKb_succ i hφ2_sig)
    · -- Subcase B: `succ k ≤ y`: witness `θSucc2` directly with `y = var 0`!
      have hΔM2 : AllRelSigmaKb (i + 1) [max2] :=
        allRelSigmaKb_cons_loc hMax2_sig (allRelSigmaKb_nil_loc _ _)
      rw [hθSucc2_eq]
      apply RelLKBProof.exBR (.var 0) (by omega) hΔM2
        (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          List.mem_cons_self))) List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl))
      have hSubθ : (RelBussForm.conj (.le (relSuccTerm (.var 2)) (.var 0))
          (φ2.rename (liftRen Fin.succ))).subst (relSubstOne (.var 0)) =
          .conj (.le (relSuccTerm (.var 1)) (.var 0)) φ2 := by
        have hφs : (φ2.rename (liftRen Fin.succ)).subst (relSubstOne (.var 0)) = φ2 :=
          relBussForm_substOne_var0_liftRen φ2
        simp only [RelBussForm.subst, RelBussForm.conj.injEq, RelBussForm.le.injEq,
          true_and, and_true, hφs, relSuccTerm_subst_loc, RelPV1Term.subst]
        exact ⟨rfl, rfl⟩
      rw [hSubθ]
      exact .conjR hΔM2
        (.ax List.mem_cons_self List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl))
        (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          List.mem_cons_self (isRelSigmaKb_succ i hφ2_sig))
  -- Apply linear `Σⁱ_b(α)-IND` up to `relSuccTerm t`!
  have hInd : Ti2ConservProof i [.exB t φ]
      [θ.subst (relSubstOne (relSuccTerm t)), relMaxWitnessForm_i t φ] :=
    RelLKBProof.ind θ (relSuccTerm t) rfl hθ_sig hΔM hBase hStep
  apply RelLKBProof.cut (θ.subst (relSubstOne (relSuccTerm t)))
    (by rw [isRelSigmaKb_subst]; exact isRelSigmaKb_succ i hθ_sig) hInd
  rw [hθ_sub_term (relSuccTerm t)]
  apply RelLKBProof.exBL (by omega)
  rw [List.map_cons, List.map_nil, List.map_cons, List.map_nil]
  have hΔM1 : AllRelSigmaKb (i + 1) [(relMaxWitnessForm_i t φ).rename Fin.succ] :=
    allRelSigmaKb_map_rename Fin.succ hΔM
  apply RelLKBProof.weaken
    (Γ₁ := [.conj (.le ((relSuccTerm t).rename Fin.succ) (.var 0)) φ,
      .le (.var 0) (t.rename Fin.succ)])
    (Δ₁ := [(relMaxWitnessForm_i t φ).rename Fin.succ])
    (fun _ hg => by
      rcases List.mem_cons.mp hg with rfl | hg'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp hg' with rfl | h'; exact List.mem_cons_self; cases h')
    (fun _ hd => hd) hΔM1
  apply RelLKBProof.conjL
  have hsucc_eq : (relSuccTerm t).rename Fin.succ = relSuccTerm (t.rename Fin.succ) :=
    relSuccTerm_rename_loc Fin.succ t
  exact RelLKBProof.cut (.neg (.le (relSuccTerm (t.rename Fin.succ)) (t.rename Fin.succ)))
    (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)
    (.basicAx (.basic (.succNotLeSelf (t.rename Fin.succ))) List.mem_cons_self)
    (.negL (isRelLowerKb_of_isRelSigma0b (i + 1) rfl)
      (relLKB_leTrans hΔM1 (relSuccTerm (t.rename Fin.succ)) (.var 0) (t.rename Fin.succ)
        (by
          rw [← hsucc_eq]
          exact .ax List.mem_cons_self List.mem_cons_self
            (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl))
        (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl))))


end PNP.BussHierarchyBBAndMax
