/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 / MIT license; see LICENSE-APACHE and LICENSE-MIT.
-/
import PNP.BussHierarchyArbitraryLevelCore

/-!
# Arbitrary-Level Relativized Free-Cut Elimination & Low-Level Embeddings (`Sⁱ₂(α)`, `Tⁱ₂(α)`)

This module extends `PNP.BussHierarchyArbitraryLevelCore` with constructive Gentzen–Buss
free-cut elimination across every level `i : Nat` of the relativized bounded arithmetic hierarchy
`Sⁱ₂(α)` (`Σⁱ_b(α)-PIND`) and `Tⁱ₂(α)` (`Σⁱ_b(α)-IND`), together with embeddings from the
published fixed-level calculi `S12AlphaProof`, `T12AlphaProof`, `RelS22AlphaProof`, and
`RelT22AlphaProof`:

1. **Formula Complexity Rank & Unrestricted-Cut Calculi (`FullRelLKBProof`, `FullS2iProof`,
   `FullT2iProof`):**
   - Defines `relFormRank : RelBussForm ctx → Nat` and proves invariance under variable renaming and
     simultaneous term substitution.
   - Defines `FullRelLKBProof mode indLvl Γ Δ` with completely unrestricted `cut` and `eqSubst` over
     arbitrary `RelBussForm` formulas of any quantifier rank while keeping induction restricted to
     `IsRelSigmaKb indLvl`, together with standard-model soundness (`fullRelLKB_sound`,
     `fullS2i_sound`, `fullT2i_sound`).
2. **Height- and Rank-Bounded Derivations & Gentzen–Buss Mix (`BoundedRelLKBProof`):**
   - Defines `BoundedRelLKBProof mode anchorLvl indLvl r h Γ Δ` separating anchored
     (`IsRelSigmaKb anchorLvl`) cuts from free cuts of rank `< r`.
   - Proves height/rank monotonicity, height- and rank-preserving simultaneous substitution
     (`BoundedRelLKBProof.subst`) and renaming (`BoundedRelLKBProof.rename`), cut-free derivation of
     unrestricted equality substitution (`boundedRelLKB_eqSubst_any`), the constructive classical mix
     reduction (`boundedRelLKB_mix`), and rank reduction (`boundedRelLKB_reduce_rank`).
3. **Arbitrary-Level Free-Cut Elimination & Level-1/Level-2 Embeddings:**
   - Proves **`relLKB_free_cut_elim`** (`indLvl ≤ anchorLvl → AllRelSigmaKb anchorLvl Γ →
     AllRelSigmaKb anchorLvl Δ → FullRelLKBProof mode indLvl Γ Δ →
     RelLKBProof mode anchorLvl indLvl Γ Δ`), specializing directly to **`s2i_free_cut_elim`**,
     **`t2i_free_cut_elim`**, and **`ti2Conserv_free_cut_elim`** for every `i : Nat`.
   - Embeds `S12AlphaProof`, `T12AlphaProof`, `RelS22AlphaProof`, and `RelT22AlphaProof` into
     `FullS2iProof`/`FullT2iProof` unconditionally and into free-cut-free `S2iProof`/`T2iProof`
     on `Σ₁ᵇ(α)`/`Σ₂ᵇ(α)` sequents.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BussHierarchyArbitraryLevel

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing hiding evalTermPure
  pairNat fstNat sndNat fstNat_pairNat sndNat_pairNat bitLen_le_self
open PNP.BoundedArithHierarchyCore
open PNP.RelativizedBoundedArithmetic
open PNP.RelativizedS22AndT22Calculi

/-! ## Section 1: Term/Formula Algebra Helpers & `relFormRank` -/

private theorem relPV1Term_rename_rename' {a b c : Nat} (r₁ : Fin a → Fin b) (r₂ : Fin b → Fin c) :
    ∀ t : RelPV1Term a, (t.rename r₁).rename r₂ = t.rename (fun i => r₂ (r₁ i))
  | .var _ => rfl
  | .app _ args => by
      simp only [RelPV1Term.rename]; congr 1; funext j; exact relPV1Term_rename_rename' r₁ r₂ (args j)

private theorem relPV1Term_subst_rename' {a b c : Nat} (r : Fin a → Fin b) (σ : Fin b → RelPV1Term c) :
    ∀ t : RelPV1Term a, (t.rename r).subst σ = t.subst (fun i => σ (r i))
  | .var _ => rfl
  | .app _ args => by
      simp only [RelPV1Term.rename, RelPV1Term.subst]; congr 1; funext j
      exact relPV1Term_subst_rename' r σ (args j)

private theorem relPV1Term_rename_subst' {a b c : Nat} (σ : Fin a → RelPV1Term b) (r : Fin b → Fin c) :
    ∀ t : RelPV1Term a, (t.subst σ).rename r = t.subst (fun i => (σ i).rename r)
  | .var _ => rfl
  | .app _ args => by
      simp only [RelPV1Term.subst, RelPV1Term.rename]; congr 1; funext j
      exact relPV1Term_rename_subst' σ r (args j)

private theorem relPV1Term_subst_var' {a b : Nat} (r : Fin a → Fin b) :
    ∀ t : RelPV1Term a, t.subst (fun i => .var (r i)) = t.rename r
  | .var _ => rfl
  | .app _ args => by
      simp only [RelPV1Term.subst, RelPV1Term.rename]; congr 1; funext j
      exact relPV1Term_subst_var' r (args j)

private theorem relPV1Term_rename_id' {ctx : Nat} : ∀ t : RelPV1Term ctx, t.rename id = t
  | .var _ => rfl
  | .app _ args => by
      simp only [RelPV1Term.rename]; congr 1; funext j; exact relPV1Term_rename_id' (args j)

private theorem relPV1Term_subst_id' {ctx : Nat} (t : RelPV1Term ctx) :
    t.subst RelPV1Term.var = t := by
  have h : (RelPV1Term.var : Fin ctx → RelPV1Term ctx) = fun i => .var (id i) := rfl
  rw [h, relPV1Term_subst_var', relPV1Term_rename_id']

private theorem relPV1Term_substOne_rename' {ctx : Nat} (u t : RelPV1Term ctx) :
    (t.rename Fin.succ).subst (relSubstOne u) = t := by
  rw [relPV1Term_subst_rename']; exact relPV1Term_subst_id' t

private theorem relPV1Term_subst_subst' {a b c : Nat}
    (σ : Fin a → RelPV1Term b) (τ : Fin b → RelPV1Term c) :
    ∀ t : RelPV1Term a, (t.subst σ).subst τ = t.subst (fun i => (σ i).subst τ)
  | .var _ => rfl
  | .app _ args => by
      simp only [RelPV1Term.subst]; congr 1; funext j; exact relPV1Term_subst_subst' σ τ (args j)

private theorem relBussForm_subst_var' {a b : Nat} (r : Fin a → Fin b) :
    ∀ φ : RelBussForm a, φ.subst (fun i => .var (r i)) = φ.rename r
  | .bot | .top => rfl
  | .eq _ _ => by simp [RelBussForm.subst, RelBussForm.rename, relPV1Term_subst_var']
  | .le _ _ => by simp [RelBussForm.subst, RelBussForm.rename, relPV1Term_subst_var']
  | .neg φ => congrArg RelBussForm.neg (relBussForm_subst_var' r φ)
  | .conj φ ψ => congrArg₂ RelBussForm.conj (relBussForm_subst_var' r φ) (relBussForm_subst_var' r ψ)
  | .disj φ ψ => congrArg₂ RelBussForm.disj (relBussForm_subst_var' r φ) (relBussForm_subst_var' r ψ)
  | .impl φ ψ => congrArg₂ RelBussForm.impl (relBussForm_subst_var' r φ) (relBussForm_subst_var' r ψ)
  | .exB _ φ => by
      have hL : liftRelSubst (fun i => (RelPV1Term.var (r i) : RelPV1Term b)) =
          fun i => .var (liftRen r i) := by
        funext i; cases i using Fin.cases <;> rfl
      simp only [RelBussForm.subst, RelBussForm.rename, relPV1Term_subst_var', hL]
      exact congrArg (RelBussForm.exB _) (relBussForm_subst_var' _ φ)
  | .allB _ φ => by
      have hL : liftRelSubst (fun i => (RelPV1Term.var (r i) : RelPV1Term b)) =
          fun i => .var (liftRen r i) := by
        funext i; cases i using Fin.cases <;> rfl
      simp only [RelBussForm.subst, RelBussForm.rename, relPV1Term_subst_var', hL]
      exact congrArg (RelBussForm.allB _) (relBussForm_subst_var' _ φ)
  | .exSharp _ φ => by
      have hL : liftRelSubst (fun i => (RelPV1Term.var (r i) : RelPV1Term b)) =
          fun i => .var (liftRen r i) := by
        funext i; cases i using Fin.cases <;> rfl
      simp only [RelBussForm.subst, RelBussForm.rename, relPV1Term_subst_var', hL]
      exact congrArg (RelBussForm.exSharp _) (relBussForm_subst_var' _ φ)
  | .allSharp _ φ => by
      have hL : liftRelSubst (fun i => (RelPV1Term.var (r i) : RelPV1Term b)) =
          fun i => .var (liftRen r i) := by
        funext i; cases i using Fin.cases <;> rfl
      simp only [RelBussForm.subst, RelBussForm.rename, relPV1Term_subst_var', hL]
      exact congrArg (RelBussForm.allSharp _) (relBussForm_subst_var' _ φ)

private theorem relBussForm_rename_id' {ctx : Nat} : ∀ φ : RelBussForm ctx, φ.rename id = φ
  | .bot | .top => rfl
  | .eq _ _ => by simp [RelBussForm.rename, relPV1Term_rename_id']
  | .le _ _ => by simp [RelBussForm.rename, relPV1Term_rename_id']
  | .neg φ => congrArg RelBussForm.neg (relBussForm_rename_id' φ)
  | .conj φ ψ => congrArg₂ RelBussForm.conj (relBussForm_rename_id' φ) (relBussForm_rename_id' ψ)
  | .disj φ ψ => congrArg₂ RelBussForm.disj (relBussForm_rename_id' φ) (relBussForm_rename_id' ψ)
  | .impl φ ψ => congrArg₂ RelBussForm.impl (relBussForm_rename_id' φ) (relBussForm_rename_id' ψ)
  | .exB _ φ => by
      have hL : liftRen (id : Fin ctx → Fin ctx) = id := by
        funext i; cases i using Fin.cases <;> rfl
      simp only [RelBussForm.rename, relPV1Term_rename_id', hL, relBussForm_rename_id']
  | .allB _ φ => by
      have hL : liftRen (id : Fin ctx → Fin ctx) = id := by
        funext i; cases i using Fin.cases <;> rfl
      simp only [RelBussForm.rename, relPV1Term_rename_id', hL, relBussForm_rename_id']
  | .exSharp _ φ => by
      have hL : liftRen (id : Fin ctx → Fin ctx) = id := by
        funext i; cases i using Fin.cases <;> rfl
      simp only [RelBussForm.rename, relPV1Term_rename_id', hL, relBussForm_rename_id']
  | .allSharp _ φ => by
      have hL : liftRen (id : Fin ctx → Fin ctx) = id := by
        funext i; cases i using Fin.cases <;> rfl
      simp only [RelBussForm.rename, relPV1Term_rename_id', hL, relBussForm_rename_id']

private theorem relBussForm_subst_id' {ctx : Nat} (φ : RelBussForm ctx) :
    φ.subst RelPV1Term.var = φ := by
  have h : (RelPV1Term.var : Fin ctx → RelPV1Term ctx) = fun i => .var (id i) := rfl
  rw [h, relBussForm_subst_var', relBussForm_rename_id']

private theorem relBussForm_subst_rename' {a b c : Nat}
    (r : Fin a → Fin b) (σ : Fin b → RelPV1Term c) :
    ∀ φ : RelBussForm a, (φ.rename r).subst σ = φ.subst (fun i => σ (r i))
  | .bot | .top => rfl
  | .eq _ _ => by simp [RelBussForm.rename, RelBussForm.subst, relPV1Term_subst_rename']
  | .le _ _ => by simp [RelBussForm.rename, RelBussForm.subst, relPV1Term_subst_rename']
  | .neg φ => congrArg RelBussForm.neg (relBussForm_subst_rename' r σ φ)
  | .conj φ ψ => congrArg₂ RelBussForm.conj (relBussForm_subst_rename' r σ φ)
      (relBussForm_subst_rename' r σ ψ)
  | .disj φ ψ => congrArg₂ RelBussForm.disj (relBussForm_subst_rename' r σ φ)
      (relBussForm_subst_rename' r σ ψ)
  | .impl φ ψ => congrArg₂ RelBussForm.impl (relBussForm_subst_rename' r σ φ)
      (relBussForm_subst_rename' r σ ψ)
  | .exB _ φ => by
      have hL : liftRelSubst (fun i => σ (r i)) = fun i => liftRelSubst σ (liftRen r i) := by
        funext i; cases i using Fin.cases <;> rfl
      simp only [RelBussForm.rename, RelBussForm.subst, relPV1Term_subst_rename', hL]
      exact congrArg (RelBussForm.exB _) (relBussForm_subst_rename' _ _ φ)
  | .allB _ φ => by
      have hL : liftRelSubst (fun i => σ (r i)) = fun i => liftRelSubst σ (liftRen r i) := by
        funext i; cases i using Fin.cases <;> rfl
      simp only [RelBussForm.rename, RelBussForm.subst, relPV1Term_subst_rename', hL]
      exact congrArg (RelBussForm.allB _) (relBussForm_subst_rename' _ _ φ)
  | .exSharp _ φ => by
      have hL : liftRelSubst (fun i => σ (r i)) = fun i => liftRelSubst σ (liftRen r i) := by
        funext i; cases i using Fin.cases <;> rfl
      simp only [RelBussForm.rename, RelBussForm.subst, relPV1Term_subst_rename', hL]
      exact congrArg (RelBussForm.exSharp _) (relBussForm_subst_rename' _ _ φ)
  | .allSharp _ φ => by
      have hL : liftRelSubst (fun i => σ (r i)) = fun i => liftRelSubst σ (liftRen r i) := by
        funext i; cases i using Fin.cases <;> rfl
      simp only [RelBussForm.rename, RelBussForm.subst, relPV1Term_subst_rename', hL]
      exact congrArg (RelBussForm.allSharp _) (relBussForm_subst_rename' _ _ φ)

private theorem relBussForm_substOne_rename' {ctx : Nat} (u : RelPV1Term ctx)
    (φ : RelBussForm ctx) : (φ.rename Fin.succ).subst (relSubstOne u) = φ := by
  rw [relBussForm_subst_rename']; exact relBussForm_subst_id' φ

private theorem map_relBussForm_substOne_rename_succ {ctx : Nat} (u : RelPV1Term ctx)
    (L : List (RelBussForm ctx)) :
    (L.map (·.rename Fin.succ)).map (·.subst (relSubstOne u)) = L := by
  induction L with
  | nil => rfl
  | cons φ L' ih => simp only [List.map_cons, relBussForm_substOne_rename', ih]

private theorem relBussForm_rename_subst' {a b c : Nat}
    (σ : Fin a → RelPV1Term b) (r : Fin b → Fin c) :
    ∀ φ : RelBussForm a, (φ.subst σ).rename r = φ.subst (fun i => (σ i).rename r)
  | .bot | .top => rfl
  | .eq _ _ => by simp [RelBussForm.subst, RelBussForm.rename, relPV1Term_rename_subst']
  | .le _ _ => by simp [RelBussForm.subst, RelBussForm.rename, relPV1Term_rename_subst']
  | .neg φ => congrArg RelBussForm.neg (relBussForm_rename_subst' σ r φ)
  | .conj φ ψ => congrArg₂ RelBussForm.conj
      (relBussForm_rename_subst' σ r φ) (relBussForm_rename_subst' σ r ψ)
  | .disj φ ψ => congrArg₂ RelBussForm.disj
      (relBussForm_rename_subst' σ r φ) (relBussForm_rename_subst' σ r ψ)
  | .impl φ ψ => congrArg₂ RelBussForm.impl
      (relBussForm_rename_subst' σ r φ) (relBussForm_rename_subst' σ r ψ)
  | .exB _ φ => by
      have hL : liftRelSubst (fun i => (σ i).rename r) =
          fun i => (liftRelSubst σ i).rename (liftRen r) := by
        funext j; cases j using Fin.cases with
        | zero => rfl
        | succ q => simp [liftRelSubst, liftRen, relPV1Term_rename_rename']
      simp only [RelBussForm.subst, RelBussForm.rename, relPV1Term_rename_subst', hL]
      exact congrArg (RelBussForm.exB _) (relBussForm_rename_subst' _ _ φ)
  | .allB _ φ => by
      have hL : liftRelSubst (fun i => (σ i).rename r) =
          fun i => (liftRelSubst σ i).rename (liftRen r) := by
        funext j; cases j using Fin.cases with
        | zero => rfl
        | succ q => simp [liftRelSubst, liftRen, relPV1Term_rename_rename']
      simp only [RelBussForm.subst, RelBussForm.rename, relPV1Term_rename_subst', hL]
      exact congrArg (RelBussForm.allB _) (relBussForm_rename_subst' _ _ φ)
  | .exSharp _ φ => by
      have hL : liftRelSubst (fun i => (σ i).rename r) =
          fun i => (liftRelSubst σ i).rename (liftRen r) := by
        funext j; cases j using Fin.cases with
        | zero => rfl
        | succ q => simp [liftRelSubst, liftRen, relPV1Term_rename_rename']
      simp only [RelBussForm.subst, RelBussForm.rename, relPV1Term_rename_subst', hL]
      exact congrArg (RelBussForm.exSharp _) (relBussForm_rename_subst' _ _ φ)
  | .allSharp _ φ => by
      have hL : liftRelSubst (fun i => (σ i).rename r) =
          fun i => (liftRelSubst σ i).rename (liftRen r) := by
        funext j; cases j using Fin.cases with
        | zero => rfl
        | succ q => simp [liftRelSubst, liftRen, relPV1Term_rename_rename']
      simp only [RelBussForm.subst, RelBussForm.rename, relPV1Term_rename_subst', hL]
      exact congrArg (RelBussForm.allSharp _) (relBussForm_rename_subst' _ _ φ)

private theorem liftRelSubst_subst' {a b c : Nat}
    (σ : Fin a → RelPV1Term b) (τ : Fin b → RelPV1Term c) :
    ∀ i : Fin (a + 1),
      (liftRelSubst σ i).subst (liftRelSubst τ) = liftRelSubst (fun j => (σ j).subst τ) i := by
  intro i; cases i using Fin.cases with
  | zero => rfl
  | succ j =>
      simp only [liftRelSubst, Fin.cases_succ, relPV1Term_subst_rename', relPV1Term_rename_subst']

private theorem relBussForm_subst_subst' {a b c : Nat}
    (σ : Fin a → RelPV1Term b) (τ : Fin b → RelPV1Term c) :
    ∀ φ : RelBussForm a, (φ.subst σ).subst τ = φ.subst (fun i => (σ i).subst τ)
  | .bot | .top => rfl
  | .eq _ _ => by simp only [RelBussForm.subst, relPV1Term_subst_subst']
  | .le _ _ => by simp only [RelBussForm.subst, relPV1Term_subst_subst']
  | .neg φ => congrArg RelBussForm.neg (relBussForm_subst_subst' σ τ φ)
  | .conj φ ψ => congrArg₂ RelBussForm.conj
      (relBussForm_subst_subst' σ τ φ) (relBussForm_subst_subst' σ τ ψ)
  | .disj φ ψ => congrArg₂ RelBussForm.disj
      (relBussForm_subst_subst' σ τ φ) (relBussForm_subst_subst' σ τ ψ)
  | .impl φ ψ => congrArg₂ RelBussForm.impl
      (relBussForm_subst_subst' σ τ φ) (relBussForm_subst_subst' σ τ ψ)
  | .exB _ φ => by
      simp only [RelBussForm.subst, relPV1Term_subst_subst']
      congr 1
      rw [relBussForm_subst_subst']
      congr 1; funext i; exact liftRelSubst_subst' σ τ i
  | .allB _ φ => by
      simp only [RelBussForm.subst, relPV1Term_subst_subst']
      congr 1
      rw [relBussForm_subst_subst']
      congr 1; funext i; exact liftRelSubst_subst' σ τ i
  | .exSharp _ φ => by
      simp only [RelBussForm.subst, relPV1Term_subst_subst']
      congr 1
      rw [relBussForm_subst_subst']
      congr 1; funext i; exact liftRelSubst_subst' σ τ i
  | .allSharp _ φ => by
      simp only [RelBussForm.subst, relPV1Term_subst_subst']
      congr 1
      rw [relBussForm_subst_subst']
      congr 1; funext i; exact liftRelSubst_subst' σ τ i

private theorem relBussForm_substOne_subst' {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂)
    (u : RelPV1Term c₁) (φ : RelBussForm (c₁ + 1)) :
    (φ.subst (relSubstOne u)).subst σ =
      (φ.subst (liftRelSubst σ)).subst (relSubstOne (u.subst σ)) := by
  exact relBussForm_substOne_subst σ u φ

private theorem map_relBussForm_subst_lift_rename {c₁ c₂ : Nat}
    (σ : Fin c₁ → RelPV1Term c₂) (L : List (RelBussForm c₁)) :
    (L.map (·.rename Fin.succ)).map (·.subst (liftRelSubst σ)) =
      (L.map (·.subst σ)).map (·.rename Fin.succ) := by
  induction L with
  | nil => rfl
  | cons φ L' ih =>
      simp only [List.map_cons, ih]
      congr 1
      rw [relBussForm_subst_rename', relBussForm_rename_subst']
      rfl

/-- Syntactic logical-connective depth rank of `RelBussForm ctx` (`0` for atoms). -/
def relFormRank : ∀ {ctx : Nat}, RelBussForm ctx → Nat
  | _, .bot | _, .top | _, .eq _ _ | _, .le _ _ => 0
  | _, .neg φ => relFormRank φ + 1
  | _, .conj φ ψ | _, .disj φ ψ | _, .impl φ ψ => max (relFormRank φ) (relFormRank ψ) + 1
  | _, .exB _ φ | _, .allB _ φ | _, .exSharp _ φ | _, .allSharp _ φ => relFormRank φ + 1

/-- `relFormRank` is invariant under variable renaming. -/
@[simp] theorem relFormRank_rename : ∀ {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (φ : RelBussForm c₁),
    relFormRank (φ.rename r) = relFormRank φ
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _ => rfl
  | _, _, r, .neg φ => congrArg (· + 1) (relFormRank_rename r φ)
  | _, _, r, .conj φ ψ | _, _, r, .disj φ ψ | _, _, r, .impl φ ψ =>
      congrArg (fun x => x + 1) (congrArg₂ max (relFormRank_rename r φ) (relFormRank_rename r ψ))
  | _, _, r, .exB _ φ | _, _, r, .allB _ φ | _, _, r, .exSharp _ φ | _, _, r, .allSharp _ φ =>
      congrArg (· + 1) (relFormRank_rename (liftRen r) φ)

/-- `relFormRank` is invariant under simultaneous term substitution. -/
@[simp] theorem relFormRank_subst : ∀ {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂)
    (φ : RelBussForm c₁), relFormRank (φ.subst σ) = relFormRank φ
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _ => rfl
  | _, _, σ, .neg φ => congrArg (· + 1) (relFormRank_subst σ φ)
  | _, _, σ, .conj φ ψ | _, _, σ, .disj φ ψ | _, _, σ, .impl φ ψ =>
      congrArg (fun x => x + 1) (congrArg₂ max (relFormRank_subst σ φ) (relFormRank_subst σ ψ))
  | _, _, σ, .exB _ φ | _, _, σ, .allB _ φ | _, _, σ, .exSharp _ φ | _, _, σ, .allSharp _ φ =>
      congrArg (· + 1) (relFormRank_subst (liftRelSubst σ) φ)


/-! ## Section 2: Unrestricted-Cut `FullRelLKBProof` & Height/Rank-Bounded `BoundedRelLKBProof` -/

/-- Unrestricted-cut arbitrary-level relativized Gentzen sequent calculus `FullRelLKBProof mode indLvl Γ Δ`:
allows completely unrestricted `cut` and `eqSubst` over arbitrary `RelBussForm` formulas of any
quantifier rank, while restricting `PIND` (`mode = .pind`) / linear `IND` (`mode = .ind`) formulas
to `IsRelSigmaKb indLvl`. -/
inductive FullRelLKBProof (mode : IndMode) (indLvl : Nat) :
    ∀ {ctx : Nat}, List (RelBussForm ctx) → List (RelBussForm ctx) → Type
  | ax {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {φ : RelBussForm ctx} :
      φ ∈ Γ → φ ∈ Δ → FullRelLKBProof mode indLvl Γ Δ
  | basicAx {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {φ : RelBussForm ctx} :
      RelHierAx ctx φ → φ ∈ Δ → FullRelLKBProof mode indLvl Γ Δ
  | botL {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} :
      .bot ∈ Γ → FullRelLKBProof mode indLvl Γ Δ
  | topR {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} :
      .top ∈ Δ → FullRelLKBProof mode indLvl Γ Δ
  | weaken {ctx : Nat} {Γ₁ Γ₂ Δ₁ Δ₂ : List (RelBussForm ctx)} :
      (∀ γ ∈ Γ₁, γ ∈ Γ₂) → (∀ δ ∈ Δ₁, δ ∈ Δ₂) →
      FullRelLKBProof mode indLvl Γ₁ Δ₁ → FullRelLKBProof mode indLvl Γ₂ Δ₂
  | eqRefl {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} (t : RelPV1Term ctx) :
      .eq t t ∈ Δ → FullRelLKBProof mode indLvl Γ Δ
  | eqSubst {ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
      (t₁ t₂ : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) :
      FullRelLKBProof mode indLvl
        (.eq t₁ t₂ :: φ.subst (relSubstOne t₁) :: Γ) (φ.subst (relSubstOne t₂) :: Δ)
  | negL {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {φ : RelBussForm ctx} :
      FullRelLKBProof mode indLvl Γ (φ :: Δ) → FullRelLKBProof mode indLvl (.neg φ :: Γ) Δ
  | negR {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {φ : RelBussForm ctx} :
      FullRelLKBProof mode indLvl (φ :: Γ) Δ → FullRelLKBProof mode indLvl Γ (.neg φ :: Δ)
  | conjL {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {φ ψ : RelBussForm ctx} :
      FullRelLKBProof mode indLvl (φ :: ψ :: Γ) Δ →
      FullRelLKBProof mode indLvl (.conj φ ψ :: Γ) Δ
  | conjR {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {φ ψ : RelBussForm ctx} :
      FullRelLKBProof mode indLvl Γ (φ :: Δ) →
      FullRelLKBProof mode indLvl Γ (ψ :: Δ) →
      FullRelLKBProof mode indLvl Γ (.conj φ ψ :: Δ)
  | disjL {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {φ ψ : RelBussForm ctx} :
      FullRelLKBProof mode indLvl (φ :: Γ) Δ →
      FullRelLKBProof mode indLvl (ψ :: Γ) Δ →
      FullRelLKBProof mode indLvl (.disj φ ψ :: Γ) Δ
  | disjR {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {φ ψ : RelBussForm ctx} :
      FullRelLKBProof mode indLvl Γ (φ :: ψ :: Δ) →
      FullRelLKBProof mode indLvl Γ (.disj φ ψ :: Δ)
  | implL {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {φ ψ : RelBussForm ctx} :
      FullRelLKBProof mode indLvl Γ (φ :: Δ) →
      FullRelLKBProof mode indLvl (ψ :: Γ) Δ →
      FullRelLKBProof mode indLvl (.impl φ ψ :: Γ) Δ
  | implR {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {φ ψ : RelBussForm ctx} :
      FullRelLKBProof mode indLvl (φ :: Γ) (ψ :: Δ) →
      FullRelLKBProof mode indLvl Γ (.impl φ ψ :: Δ)
  | cut {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} (A : RelBussForm ctx) :
      FullRelLKBProof mode indLvl Γ (A :: Δ) →
      FullRelLKBProof mode indLvl (A :: Γ) Δ →
      FullRelLKBProof mode indLvl Γ Δ
  | exBL {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {t : RelPV1Term ctx}
      {φ : RelBussForm (ctx + 1)} :
      FullRelLKBProof mode indLvl
        (.le (.var 0) (t.rename Fin.succ) :: φ :: Γ.map (·.rename Fin.succ))
        (Δ.map (·.rename Fin.succ)) →
      FullRelLKBProof mode indLvl (.exB t φ :: Γ) Δ
  | exBR {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {t : RelPV1Term ctx}
      {φ : RelBussForm (ctx + 1)} (u : RelPV1Term ctx) :
      FullRelLKBProof mode indLvl Γ (.le u t :: Δ) →
      FullRelLKBProof mode indLvl Γ (φ.subst (relSubstOne u) :: Δ) →
      FullRelLKBProof mode indLvl Γ (.exB t φ :: Δ)
  | allBL {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {t : RelPV1Term ctx}
      {φ : RelBussForm (ctx + 1)} (u : RelPV1Term ctx) :
      FullRelLKBProof mode indLvl Γ (.le u t :: Δ) →
      FullRelLKBProof mode indLvl (φ.subst (relSubstOne u) :: Γ) Δ →
      FullRelLKBProof mode indLvl (.allB t φ :: Γ) Δ
  | allBR {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {t : RelPV1Term ctx}
      {φ : RelBussForm (ctx + 1)} :
      FullRelLKBProof mode indLvl
        (.le (.var 0) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      FullRelLKBProof mode indLvl Γ (.allB t φ :: Δ)
  | exSharpL {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {t : RelPV1Term ctx}
      {φ : RelBussForm (ctx + 1)} :
      FullRelLKBProof mode indLvl
        (.le (.var 0) (relBitLenTerm (t.rename Fin.succ)) :: φ :: Γ.map (·.rename Fin.succ))
        (Δ.map (·.rename Fin.succ)) →
      FullRelLKBProof mode indLvl (.exSharp t φ :: Γ) Δ
  | exSharpR {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {t : RelPV1Term ctx}
      {φ : RelBussForm (ctx + 1)} (u : RelPV1Term ctx) :
      FullRelLKBProof mode indLvl Γ (.le u (relBitLenTerm t) :: Δ) →
      FullRelLKBProof mode indLvl Γ (φ.subst (relSubstOne u) :: Δ) →
      FullRelLKBProof mode indLvl Γ (.exSharp t φ :: Δ)
  | allSharpL {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {t : RelPV1Term ctx}
      {φ : RelBussForm (ctx + 1)} (u : RelPV1Term ctx) :
      FullRelLKBProof mode indLvl Γ (.le u (relBitLenTerm t) :: Δ) →
      FullRelLKBProof mode indLvl (φ.subst (relSubstOne u) :: Γ) Δ →
      FullRelLKBProof mode indLvl (.allSharp t φ :: Γ) Δ
  | allSharpR {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {t : RelPV1Term ctx}
      {φ : RelBussForm (ctx + 1)} :
      FullRelLKBProof mode indLvl
        (.le (.var 0) (relBitLenTerm (t.rename Fin.succ)) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      FullRelLKBProof mode indLvl Γ (.allSharp t φ :: Δ)
  | pind {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} (φ : RelBussForm (ctx + 1))
      (t : RelPV1Term ctx) :
      mode = .pind → IsRelSigmaKb indLvl φ = true →
      FullRelLKBProof mode indLvl Γ (φ.subst (relSubstOne relZeroTerm) :: Δ) →
      FullRelLKBProof mode indLvl
        (φ.subst (relSubstZeroInPlace (relHalfTerm (.var 0))) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      FullRelLKBProof mode indLvl Γ (φ.subst (relSubstOne t) :: Δ)
  | ind {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} (φ : RelBussForm (ctx + 1))
      (t : RelPV1Term ctx) :
      mode = .ind → IsRelSigmaKb indLvl φ = true →
      FullRelLKBProof mode indLvl Γ (φ.subst (relSubstOne relZeroTerm) :: Δ) →
      FullRelLKBProof mode indLvl
        (φ :: .le (relSuccTerm (.var 0)) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
        (φ.subst (relSubstZeroInPlace (relSuccTerm (.var 0))) :: Δ.map (·.rename Fin.succ)) →
      FullRelLKBProof mode indLvl Γ (φ.subst (relSubstOne t) :: Δ)

/-- Unrestricted-cut `Sⁱ₂(α)` sequent calculus (`FullS2iProof i`). -/
abbrev FullS2iProof (i : Nat) {ctx : Nat} (Γ Δ : List (RelBussForm ctx)) : Type :=
  FullRelLKBProof .pind i Γ Δ

/-- Unrestricted-cut `Tⁱ₂(α)` sequent calculus (`FullT2iProof i`). -/
abbrev FullT2iProof (i : Nat) {ctx : Nat} (Γ Δ : List (RelBussForm ctx)) : Type :=
  FullRelLKBProof .ind i Γ Δ

/-- Every free-cut-free `RelLKBProof mode fLvl indLvl` embeds directly into `FullRelLKBProof mode indLvl`. -/
def relLKB_to_fullRelLKB {mode : IndMode} {fLvl indLvl : Nat} :
    ∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
      RelLKBProof mode fLvl indLvl Γ Δ → FullRelLKBProof mode indLvl Γ Δ
  | _, _, _, .ax h1 h2 _ => .ax h1 h2
  | _, _, _, .basicAx hax hm => .basicAx hax hm
  | _, _, _, .botL h => .botL h
  | _, _, _, .topR h => .topR h
  | _, _, _, .weaken h1 h2 _ d => .weaken h1 h2 (relLKB_to_fullRelLKB d)
  | _, _, _, .eqRefl t hm => .eqRefl t hm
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

private theorem allSat_map_rename_succ' (α : Oracle) {ctx : Nat} (y : Nat) {ρ : Fin ctx → Nat}
    {Γ : List (RelBussForm ctx)} (h : AllSat α ρ Γ) :
    AllSat α (consEnv y ρ) (Γ.map (·.rename Fin.succ)) := by
  intro ψ hm; rcases List.mem_map.mp hm with ⟨φ, hφ, rfl⟩
  exact (relSat_rename α Fin.succ (consEnv y ρ) φ).mpr (h φ hφ)

private theorem anySat_map_rename_succ' (α : Oracle) {ctx : Nat} (y : Nat) {ρ : Fin ctx → Nat}
    {Δ : List (RelBussForm ctx)} (h : AnySat α (consEnv y ρ) (Δ.map (·.rename Fin.succ))) :
    AnySat α ρ Δ := by
  rcases h with ⟨ψ, hψ, hs⟩; rcases List.mem_map.mp hψ with ⟨φ, hφ, rfl⟩
  exact ⟨φ, hφ, (relSat_rename α Fin.succ (consEnv y ρ) φ).mp hs⟩

private theorem relSat_em' (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) (φ : RelBussForm ctx) :
    RelSat α ρ φ ∨ ¬ RelSat α ρ φ :=
  Classical.em _

/-- Unconditional standard-model soundness of `FullRelLKBProof` across every oracle `α : Oracle`. -/
theorem fullRelLKB_sound (α : Oracle) {mode : IndMode} {indLvl : Nat}
    {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} (π : FullRelLKBProof mode indLvl Γ Δ) :
    ∀ (ρ : Fin ctx → Nat), AllSat α ρ Γ → AnySat α ρ Δ := by
  induction π with
  | ax h1 h2 => exact fun ρ hΓ => ⟨_, h2, hΓ _ h1⟩
  | basicAx hax hm => exact fun ρ _ => ⟨_, hm, relHierAx_sound α ρ hax⟩
  | botL h => exact fun ρ hΓ => False.elim (hΓ .bot h)
  | topR h => exact fun _ _ => ⟨.top, h, trivial⟩
  | weaken h1 h2 _ ih => exact fun ρ hΓ =>
      let ⟨δ, hδ, hs⟩ := ih ρ (fun γ hm => hΓ γ (h1 γ hm))
      ⟨δ, h2 δ hδ, hs⟩
  | eqRefl t hm => exact fun _ _ => ⟨.eq t t, hm, rfl⟩
  | eqSubst t₁ t₂ φ =>
      intro ρ hΓ
      have heq : evalRelTerm α ρ t₁ = evalRelTerm α ρ t₂ := hΓ (.eq t₁ t₂) List.mem_cons_self
      have hs1 : RelSat α ρ (φ.subst (relSubstOne t₁)) :=
        hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self)
      refine ⟨φ.subst (relSubstOne t₂), List.mem_cons_self, ?_⟩
      rw [relSat_substOne] at hs1 ⊢; rwa [← heq]
  | negL _ ih => exact fun ρ hΓ =>
      let hns : ¬ RelSat α ρ _ := hΓ (.neg _) List.mem_cons_self
      let ⟨δ, hδ, hs⟩ := ih ρ (fun γ hm => hΓ γ (List.mem_cons_of_mem _ hm))
      (List.mem_cons.mp hδ).elim (fun h => False.elim (hns (h ▸ hs))) (fun h' => ⟨δ, h', hs⟩)
  | negR _ ih =>
      intro ρ hΓ
      rcases relSat_em' α ρ _ with hpos | hneg
      · rcases ih ρ (fun γ hm =>
            (List.mem_cons.mp hm).elim (· ▸ hpos) (hΓ γ)) with ⟨δ, hδ, hs⟩
        exact ⟨δ, List.mem_cons_of_mem _ hδ, hs⟩
      · exact ⟨_, List.mem_cons_self, hneg⟩
  | conjL _ ih =>
      intro ρ hΓ
      have hc := hΓ (.conj _ _) List.mem_cons_self
      exact ih ρ (fun γ hm =>
        (List.mem_cons.mp hm).elim (· ▸ hc.1) (fun hm' =>
          (List.mem_cons.mp hm').elim (· ▸ hc.2) (fun hm'' => hΓ γ (List.mem_cons_of_mem _ hm''))))
  | conjR _ _ ih₁ ih₂ =>
      intro ρ hΓ
      rcases ih₁ ρ hΓ with ⟨δ₁, hδ₁, hs₁⟩
      rcases List.mem_cons.mp hδ₁ with rfl | h1'
      · rcases ih₂ ρ hΓ with ⟨δ₂, hδ₂, hs₂⟩
        rcases List.mem_cons.mp hδ₂ with rfl | h2'
        · exact ⟨_, List.mem_cons_self, hs₁, hs₂⟩
        · exact ⟨δ₂, List.mem_cons_of_mem _ h2', hs₂⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ h1', hs₁⟩
  | disjL _ _ ih₁ ih₂ =>
      intro ρ hΓ
      rcases hΓ (.disj _ _) List.mem_cons_self with h1 | h2
      · exact ih₁ ρ (fun γ hm =>
          (List.mem_cons.mp hm).elim (· ▸ h1) (fun hm' => hΓ γ (List.mem_cons_of_mem _ hm')))
      · exact ih₂ ρ (fun γ hm =>
          (List.mem_cons.mp hm).elim (· ▸ h2) (fun hm' => hΓ γ (List.mem_cons_of_mem _ hm')))
  | disjR _ ih =>
      intro ρ hΓ
      rcases ih ρ hΓ with ⟨δ, hδ, hs⟩
      rcases List.mem_cons.mp hδ with rfl | h1
      · exact ⟨_, List.mem_cons_self, Or.inl hs⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact ⟨_, List.mem_cons_self, Or.inr hs⟩
        · exact ⟨δ, List.mem_cons_of_mem _ h2, hs⟩
  | implL _ _ ih₁ ih₂ =>
      intro ρ hΓ
      have himp := hΓ (.impl _ _) List.mem_cons_self
      rcases ih₁ ρ (fun γ hm => hΓ γ (List.mem_cons_of_mem _ hm)) with ⟨δ, hδ, hs⟩
      rcases List.mem_cons.mp hδ with rfl | h'
      · exact ih₂ ρ (fun γ hm =>
          (List.mem_cons.mp hm).elim (· ▸ himp hs) (fun hm' => hΓ γ (List.mem_cons_of_mem _ hm')))
      · exact ⟨δ, h', hs⟩
  | implR _ ih =>
      intro ρ hΓ
      rcases relSat_em' α ρ _ with hpos | hneg
      · rcases ih ρ (fun γ hm =>
            (List.mem_cons.mp hm).elim (· ▸ hpos) (hΓ γ)) with ⟨δ, hδ, hs⟩
        rcases List.mem_cons.mp hδ with rfl | h'
        · exact ⟨_, List.mem_cons_self, fun _ => hs⟩
        · exact ⟨δ, List.mem_cons_of_mem _ h', hs⟩
      · exact ⟨_, List.mem_cons_self, fun h => False.elim (hneg h)⟩
  | cut A _ _ ih₁ ih₂ =>
      intro ρ hΓ
      rcases ih₁ ρ hΓ with ⟨δ, hδ, hs⟩
      rcases List.mem_cons.mp hδ with rfl | h'
      · exact ih₂ ρ (fun γ hm => (List.mem_cons.mp hm).elim (· ▸ hs) (hΓ γ))
      · exact ⟨δ, h', hs⟩
  | @exBL _ _ _ t φ _ ih =>
      intro ρ hΓ
      obtain ⟨y, hy, hsat⟩ := hΓ (.exB t φ) List.mem_cons_self
      have hres := ih (consEnv y ρ) (fun γ hm => by
        rcases List.mem_cons.mp hm with rfl | hm1
        · change y ≤ evalRelTerm α (consEnv y ρ) (t.rename Fin.succ)
          rw [evalRelTerm_weaken]; exact hy
        · rcases List.mem_cons.mp hm1 with rfl | hm2
          · exact hsat
          · exact allSat_map_rename_succ' α y (fun γ' hm' =>
              hΓ γ' (List.mem_cons_of_mem _ hm')) γ hm2)
      exact anySat_map_rename_succ' α y hres
  | exBR u _ _ ih₁ ih₂ =>
      intro ρ hΓ
      rcases ih₁ ρ hΓ with ⟨δ₁, hδ₁, hs₁⟩
      rcases List.mem_cons.mp hδ₁ with rfl | h1'
      · rcases ih₂ ρ hΓ with ⟨δ₂, hδ₂, hs₂⟩
        rcases List.mem_cons.mp hδ₂ with rfl | h2'
        · exact ⟨_, List.mem_cons_self, evalRelTerm α ρ u, hs₁, (relSat_substOne α ρ u _).mp hs₂⟩
        · exact ⟨δ₂, List.mem_cons_of_mem _ h2', hs₂⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ h1', hs₁⟩
  | allBL u _ _ ih₁ ih₂ =>
      intro ρ hΓ
      have hall := hΓ (.allB _ _) List.mem_cons_self
      rcases ih₁ ρ (fun γ hm => hΓ γ (List.mem_cons_of_mem _ hm)) with ⟨δ, hδ, hs⟩
      rcases List.mem_cons.mp hδ with rfl | h'
      · have hsat : RelSat α ρ (RelBussForm.subst (relSubstOne u) _) :=
          (relSat_substOne α ρ u _).mpr (hall _ hs)
        exact ih₂ ρ (fun γ hm =>
          (List.mem_cons.mp hm).elim (· ▸ hsat) (fun hm' => hΓ γ (List.mem_cons_of_mem _ hm')))
      · exact ⟨δ, h', hs⟩
  | @allBR _ _ _ t φ _ ih =>
      intro ρ hΓ
      rcases relSat_em' α ρ (.allB t φ) with hsat | hnsat
      · exact ⟨_, List.mem_cons_self, hsat⟩
      · have hex : ∃ y, y ≤ evalRelTerm α ρ t ∧ ¬ RelSat α (consEnv y ρ) φ := by
          by_contra hno
          apply hnsat; intro y hy; by_contra hn; exact hno ⟨y, hy, hn⟩
        obtain ⟨y, hy, hn⟩ := hex
        have hres := ih (consEnv y ρ) (fun γ hm => by
          rcases List.mem_cons.mp hm with rfl | hm'
          · change y ≤ evalRelTerm α (consEnv y ρ) (t.rename Fin.succ)
            rw [evalRelTerm_weaken]; exact hy
          · exact allSat_map_rename_succ' α y hΓ γ hm')
        rcases hres with ⟨δ, hδ, hs⟩
        rcases List.mem_cons.mp hδ with rfl | h'
        · exact absurd hs hn
        · obtain ⟨δ₀, hδ₀, hs₀⟩ := anySat_map_rename_succ' α y ⟨δ, h', hs⟩
          exact ⟨δ₀, List.mem_cons_of_mem _ hδ₀, hs₀⟩
  | @exSharpL _ _ _ t φ _ ih =>
      intro ρ hΓ
      obtain ⟨y, hy, hsat⟩ := hΓ (.exSharp t φ) List.mem_cons_self
      have hres := ih (consEnv y ρ) (fun γ hm => by
        rcases List.mem_cons.mp hm with rfl | hm1
        · change y ≤ evalRelTerm α (consEnv y ρ) (relBitLenTerm (t.rename Fin.succ))
          rw [evalRelTerm_bitLen, evalRelTerm_weaken]; exact hy
        · rcases List.mem_cons.mp hm1 with rfl | hm2
          · exact hsat
          · exact allSat_map_rename_succ' α y (fun γ' hm' =>
              hΓ γ' (List.mem_cons_of_mem _ hm')) γ hm2)
      exact anySat_map_rename_succ' α y hres
  | @exSharpR _ _ _ t _ u _ _ ih₁ ih₂ =>
      intro ρ hΓ
      rcases ih₁ ρ hΓ with ⟨δ₁, hδ₁, hs₁⟩
      rcases List.mem_cons.mp hδ₁ with rfl | h1'
      · rcases ih₂ ρ hΓ with ⟨δ₂, hδ₂, hs₂⟩
        rcases List.mem_cons.mp hδ₂ with rfl | h2'
        · have hs₁' : evalRelTerm α ρ u ≤ bitLen (evalRelTerm α ρ t) := by
            change evalRelTerm α ρ u ≤ evalRelTerm α ρ (relBitLenTerm t) at hs₁
            rwa [evalRelTerm_bitLen] at hs₁
          exact ⟨_, List.mem_cons_self, evalRelTerm α ρ u, hs₁', (relSat_substOne α ρ u _).mp hs₂⟩
        · exact ⟨δ₂, List.mem_cons_of_mem _ h2', hs₂⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ h1', hs₁⟩
  | @allSharpL _ _ _ t _ u _ _ ih₁ ih₂ =>
      intro ρ hΓ
      have hall := hΓ (.allSharp _ _) List.mem_cons_self
      rcases ih₁ ρ (fun γ hm => hΓ γ (List.mem_cons_of_mem _ hm)) with ⟨δ, hδ, hs⟩
      rcases List.mem_cons.mp hδ with rfl | h'
      · have hs' : evalRelTerm α ρ u ≤ bitLen (evalRelTerm α ρ t) := by
          change evalRelTerm α ρ u ≤ evalRelTerm α ρ (relBitLenTerm t) at hs
          rwa [evalRelTerm_bitLen] at hs
        have hsat : RelSat α ρ (RelBussForm.subst (relSubstOne u) _) :=
          (relSat_substOne α ρ u _).mpr (hall _ hs')
        exact ih₂ ρ (fun γ hm =>
          (List.mem_cons.mp hm).elim (· ▸ hsat) (fun hm' => hΓ γ (List.mem_cons_of_mem _ hm')))
      · exact ⟨δ, h', hs⟩
  | @allSharpR _ _ _ t φ _ ih =>
      intro ρ hΓ
      rcases relSat_em' α ρ (.allSharp t φ) with hsat | hnsat
      · exact ⟨_, List.mem_cons_self, hsat⟩
      · have hex : ∃ y, y ≤ bitLen (evalRelTerm α ρ t) ∧ ¬ RelSat α (consEnv y ρ) φ := by
          by_contra hno
          apply hnsat; intro y hy; by_contra hn; exact hno ⟨y, hy, hn⟩
        obtain ⟨y, hy, hn⟩ := hex
        have hres := ih (consEnv y ρ) (fun γ hm => by
          rcases List.mem_cons.mp hm with rfl | hm'
          · change y ≤ evalRelTerm α (consEnv y ρ) (relBitLenTerm (t.rename Fin.succ))
            rw [evalRelTerm_bitLen, evalRelTerm_weaken]; exact hy
          · exact allSat_map_rename_succ' α y hΓ γ hm')
        rcases hres with ⟨δ, hδ, hs⟩
        rcases List.mem_cons.mp hδ with rfl | h'
        · exact absurd hs hn
        · obtain ⟨δ₀, hδ₀, hs₀⟩ := anySat_map_rename_succ' α y ⟨δ, h', hs⟩
          exact ⟨δ₀, List.mem_cons_of_mem _ hδ₀, hs₀⟩
  | @pind _ Γ Δ φ t _ _ _ _ ih₀ ihs =>
      intro ρ hΓ
      have hind : ∀ n : Nat,
          RelSat α (consEnv n ρ) φ ∨ ∃ δ ∈ Δ, RelSat α ρ δ := by
        intro n
        induction n using Nat.strongRecOn with
        | ind n ih =>
            cases n with
            | zero =>
                rcases ih₀ ρ hΓ with ⟨δ, hδ, hs⟩
                rcases List.mem_cons.mp hδ with rfl | h'
                · exact Or.inl ((relSat_substOne α ρ relZeroTerm φ).mp hs)
                · exact Or.inr ⟨δ, h', hs⟩
            | succ m =>
                rcases ih ((m + 1) / 2) (by omega) with hm | hex
                · have hres := ihs (consEnv (m + 1) ρ) (fun γ hm' => by
                    rcases List.mem_cons.mp hm' with rfl | hm1
                    · exact (relSat_substZeroInPlace α (m + 1) ρ (relHalfTerm (.var 0)) φ).mpr hm
                    · exact allSat_map_rename_succ' α (m + 1) hΓ γ hm1)
                  rcases hres with ⟨δ, hδ, hs⟩
                  rcases List.mem_cons.mp hδ with rfl | h'
                  · exact Or.inl hs
                  · exact Or.inr (anySat_map_rename_succ' α (m + 1) ⟨δ, h', hs⟩)
                · exact Or.inr hex
      rcases hind (evalRelTerm α ρ t) with hp | ⟨δ, hδ, hs⟩
      · exact ⟨_, List.mem_cons_self, (relSat_substOne α ρ t φ).mpr hp⟩
      · exact ⟨δ, List.mem_cons_of_mem _ hδ, hs⟩
  | @ind _ Γ Δ φ t _ _ _ _ ih₀ ihs =>
      intro ρ hΓ
      have hind : ∀ n : Nat, n ≤ evalRelTerm α ρ t →
          RelSat α (consEnv n ρ) φ ∨ ∃ δ ∈ Δ, RelSat α ρ δ := by
        intro n hn
        induction n with
        | zero =>
            rcases ih₀ ρ hΓ with ⟨δ, hδ, hs⟩
            rcases List.mem_cons.mp hδ with rfl | h'
            · exact Or.inl ((relSat_substOne α ρ relZeroTerm φ).mp hs)
            · exact Or.inr ⟨δ, h', hs⟩
        | succ m ih =>
            rcases ih (Nat.le_of_succ_le hn) with hm | hex
            · have hres := ihs (consEnv m ρ) (fun γ hmem => by
                rcases List.mem_cons.mp hmem with rfl | hm1
                · exact hm
                · rcases List.mem_cons.mp hm1 with rfl | hm2
                  · change evalRelTerm α (consEnv m ρ) (relSuccTerm (.var 0)) ≤
                      evalRelTerm α (consEnv m ρ) (t.rename Fin.succ)
                    rw [evalRelTerm_succ, evalRelTerm_weaken]; exact hn
                  · exact allSat_map_rename_succ' α m hΓ γ hm2)
              rcases hres with ⟨δ, hδ, hs⟩
              rcases List.mem_cons.mp hδ with rfl | h'
              · have hs' := (relSat_substZeroInPlace α m ρ (relSuccTerm (.var 0)) φ).mp hs
                rw [evalRelTerm_succ] at hs'; exact Or.inl hs'
              · exact Or.inr (anySat_map_rename_succ' α m ⟨δ, h', hs⟩)
            · exact Or.inr hex
      rcases hind (evalRelTerm α ρ t) (Nat.le_refl _) with hp | ⟨δ, hδ, hs⟩
      · exact ⟨_, List.mem_cons_self, (relSat_substOne α ρ t φ).mpr hp⟩
      · exact ⟨δ, List.mem_cons_of_mem _ hδ, hs⟩

/-- Standard-model soundness of `FullS2iProof i`. -/
theorem fullS2i_sound (α : Oracle) {i ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (π : FullS2iProof i Γ Δ) (ρ : Fin ctx → Nat) (hΓ : AllSat α ρ Γ) : AnySat α ρ Δ :=
  fullRelLKB_sound α π ρ hΓ

/-- Standard-model soundness of `FullT2iProof i`. -/
theorem fullT2i_sound (α : Oracle) {i ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (π : FullT2iProof i Γ Δ) (ρ : Fin ctx → Nat) (hΓ : AllSat α ρ Γ) : AnySat α ρ Δ :=
  fullRelLKB_sound α π ρ hΓ

/-- Constructive rank- and height-bounded Gentzen derivation `BoundedRelLKBProof mode anchorLvl indLvl r h Γ Δ`:
every cut formula `A` is either anchored (`IsRelSigmaKb anchorLvl A = true`) or has `relFormRank A < r`;
`h` bounds derivation height, and `r = 0` denotes a free-cut-free derivation. -/
inductive BoundedRelLKBProof (mode : IndMode) (anchorLvl indLvl : Nat) :
    Nat → Nat → ∀ {ctx : Nat}, List (RelBussForm ctx) → List (RelBussForm ctx) → Type
  | ax {r h ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {φ : RelBussForm ctx} :
      φ ∈ Γ → φ ∈ Δ → BoundedRelLKBProof mode anchorLvl indLvl r h Γ Δ
  | basicAx {r h ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {φ : RelBussForm ctx} :
      RelHierAx ctx φ → φ ∈ Δ → BoundedRelLKBProof mode anchorLvl indLvl r h Γ Δ
  | botL {r h ctx : Nat} {Γ Δ : List (RelBussForm ctx)} :
      .bot ∈ Γ → BoundedRelLKBProof mode anchorLvl indLvl r h Γ Δ
  | topR {r h ctx : Nat} {Γ Δ : List (RelBussForm ctx)} :
      .top ∈ Δ → BoundedRelLKBProof mode anchorLvl indLvl r h Γ Δ
  | weaken {r h ctx : Nat} {Γ₁ Γ₂ Δ₁ Δ₂ : List (RelBussForm ctx)} :
      (∀ γ ∈ Γ₁, γ ∈ Γ₂) → (∀ δ ∈ Δ₁, δ ∈ Δ₂) →
      BoundedRelLKBProof mode anchorLvl indLvl r h Γ₁ Δ₁ →
      BoundedRelLKBProof mode anchorLvl indLvl r (h + 1) Γ₂ Δ₂
  | eqRefl {r h ctx : Nat} {Γ Δ : List (RelBussForm ctx)} (t : RelPV1Term ctx) :
      .eq t t ∈ Δ → BoundedRelLKBProof mode anchorLvl indLvl r h Γ Δ
  | eqSubst {r h ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
      (t₁ t₂ : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) :
      IsRelSigma0b φ = true →
      BoundedRelLKBProof mode anchorLvl indLvl r h
        (.eq t₁ t₂ :: φ.subst (relSubstOne t₁) :: Γ) (φ.subst (relSubstOne t₂) :: Δ)
  | negL {r h ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {φ : RelBussForm ctx} :
      BoundedRelLKBProof mode anchorLvl indLvl r h Γ (φ :: Δ) →
      BoundedRelLKBProof mode anchorLvl indLvl r (h + 1) (.neg φ :: Γ) Δ
  | negR {r h ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {φ : RelBussForm ctx} :
      BoundedRelLKBProof mode anchorLvl indLvl r h (φ :: Γ) Δ →
      BoundedRelLKBProof mode anchorLvl indLvl r (h + 1) Γ (.neg φ :: Δ)
  | conjL {r h ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {φ ψ : RelBussForm ctx} :
      BoundedRelLKBProof mode anchorLvl indLvl r h (φ :: ψ :: Γ) Δ →
      BoundedRelLKBProof mode anchorLvl indLvl r (h + 1) (.conj φ ψ :: Γ) Δ
  | conjR {r h ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {φ ψ : RelBussForm ctx} :
      BoundedRelLKBProof mode anchorLvl indLvl r h Γ (φ :: Δ) →
      BoundedRelLKBProof mode anchorLvl indLvl r h Γ (ψ :: Δ) →
      BoundedRelLKBProof mode anchorLvl indLvl r (h + 1) Γ (.conj φ ψ :: Δ)
  | disjL {r h ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {φ ψ : RelBussForm ctx} :
      BoundedRelLKBProof mode anchorLvl indLvl r h (φ :: Γ) Δ →
      BoundedRelLKBProof mode anchorLvl indLvl r h (ψ :: Γ) Δ →
      BoundedRelLKBProof mode anchorLvl indLvl r (h + 1) (.disj φ ψ :: Γ) Δ
  | disjR {r h ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {φ ψ : RelBussForm ctx} :
      BoundedRelLKBProof mode anchorLvl indLvl r h Γ (φ :: ψ :: Δ) →
      BoundedRelLKBProof mode anchorLvl indLvl r (h + 1) Γ (.disj φ ψ :: Δ)
  | implL {r h ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {φ ψ : RelBussForm ctx} :
      BoundedRelLKBProof mode anchorLvl indLvl r h Γ (φ :: Δ) →
      BoundedRelLKBProof mode anchorLvl indLvl r h (ψ :: Γ) Δ →
      BoundedRelLKBProof mode anchorLvl indLvl r (h + 1) (.impl φ ψ :: Γ) Δ
  | implR {r h ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {φ ψ : RelBussForm ctx} :
      BoundedRelLKBProof mode anchorLvl indLvl r h (φ :: Γ) (ψ :: Δ) →
      BoundedRelLKBProof mode anchorLvl indLvl r (h + 1) Γ (.impl φ ψ :: Δ)
  | cut {r h ctx : Nat} {Γ Δ : List (RelBussForm ctx)} (A : RelBussForm ctx) :
      (IsRelSigmaKb anchorLvl A = true ∨ relFormRank A < r) →
      BoundedRelLKBProof mode anchorLvl indLvl r h Γ (A :: Δ) →
      BoundedRelLKBProof mode anchorLvl indLvl r h (A :: Γ) Δ →
      BoundedRelLKBProof mode anchorLvl indLvl r (h + 1) Γ Δ
  | exBL {r h ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {t : RelPV1Term ctx}
      {φ : RelBussForm (ctx + 1)} :
      BoundedRelLKBProof mode anchorLvl indLvl r h
        (.le (.var 0) (t.rename Fin.succ) :: φ :: Γ.map (·.rename Fin.succ))
        (Δ.map (·.rename Fin.succ)) →
      BoundedRelLKBProof mode anchorLvl indLvl r (h + 1) (.exB t φ :: Γ) Δ
  | exBR {r h ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {t : RelPV1Term ctx}
      {φ : RelBussForm (ctx + 1)} (u : RelPV1Term ctx) :
      BoundedRelLKBProof mode anchorLvl indLvl r h Γ (.le u t :: Δ) →
      BoundedRelLKBProof mode anchorLvl indLvl r h Γ (φ.subst (relSubstOne u) :: Δ) →
      BoundedRelLKBProof mode anchorLvl indLvl r (h + 1) Γ (.exB t φ :: Δ)
  | allBL {r h ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {t : RelPV1Term ctx}
      {φ : RelBussForm (ctx + 1)} (u : RelPV1Term ctx) :
      BoundedRelLKBProof mode anchorLvl indLvl r h Γ (.le u t :: Δ) →
      BoundedRelLKBProof mode anchorLvl indLvl r h (φ.subst (relSubstOne u) :: Γ) Δ →
      BoundedRelLKBProof mode anchorLvl indLvl r (h + 1) (.allB t φ :: Γ) Δ
  | allBR {r h ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {t : RelPV1Term ctx}
      {φ : RelBussForm (ctx + 1)} :
      BoundedRelLKBProof mode anchorLvl indLvl r h
        (.le (.var 0) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      BoundedRelLKBProof mode anchorLvl indLvl r (h + 1) Γ (.allB t φ :: Δ)
  | exSharpL {r h ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {t : RelPV1Term ctx}
      {φ : RelBussForm (ctx + 1)} :
      BoundedRelLKBProof mode anchorLvl indLvl r h
        (.le (.var 0) (relBitLenTerm (t.rename Fin.succ)) :: φ :: Γ.map (·.rename Fin.succ))
        (Δ.map (·.rename Fin.succ)) →
      BoundedRelLKBProof mode anchorLvl indLvl r (h + 1) (.exSharp t φ :: Γ) Δ
  | exSharpR {r h ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {t : RelPV1Term ctx}
      {φ : RelBussForm (ctx + 1)} (u : RelPV1Term ctx) :
      BoundedRelLKBProof mode anchorLvl indLvl r h Γ (.le u (relBitLenTerm t) :: Δ) →
      BoundedRelLKBProof mode anchorLvl indLvl r h Γ (φ.subst (relSubstOne u) :: Δ) →
      BoundedRelLKBProof mode anchorLvl indLvl r (h + 1) Γ (.exSharp t φ :: Δ)
  | allSharpL {r h ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {t : RelPV1Term ctx}
      {φ : RelBussForm (ctx + 1)} (u : RelPV1Term ctx) :
      BoundedRelLKBProof mode anchorLvl indLvl r h Γ (.le u (relBitLenTerm t) :: Δ) →
      BoundedRelLKBProof mode anchorLvl indLvl r h (φ.subst (relSubstOne u) :: Γ) Δ →
      BoundedRelLKBProof mode anchorLvl indLvl r (h + 1) (.allSharp t φ :: Γ) Δ
  | allSharpR {r h ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {t : RelPV1Term ctx}
      {φ : RelBussForm (ctx + 1)} :
      BoundedRelLKBProof mode anchorLvl indLvl r h
        (.le (.var 0) (relBitLenTerm (t.rename Fin.succ)) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      BoundedRelLKBProof mode anchorLvl indLvl r (h + 1) Γ (.allSharp t φ :: Δ)
  | pind {r h ctx : Nat} {Γ Δ : List (RelBussForm ctx)} (φ : RelBussForm (ctx + 1))
      (t : RelPV1Term ctx) :
      mode = .pind → IsRelSigmaKb indLvl φ = true →
      BoundedRelLKBProof mode anchorLvl indLvl r h Γ (φ.subst (relSubstOne relZeroTerm) :: Δ) →
      BoundedRelLKBProof mode anchorLvl indLvl r h
        (φ.subst (relSubstZeroInPlace (relHalfTerm (.var 0))) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      BoundedRelLKBProof mode anchorLvl indLvl r (h + 1) Γ (φ.subst (relSubstOne t) :: Δ)
  | ind {r h ctx : Nat} {Γ Δ : List (RelBussForm ctx)} (φ : RelBussForm (ctx + 1))
      (t : RelPV1Term ctx) :
      mode = .ind → IsRelSigmaKb indLvl φ = true →
      BoundedRelLKBProof mode anchorLvl indLvl r h Γ (φ.subst (relSubstOne relZeroTerm) :: Δ) →
      BoundedRelLKBProof mode anchorLvl indLvl r h
        (φ :: .le (relSuccTerm (.var 0)) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
        (φ.subst (relSubstZeroInPlace (relSuccTerm (.var 0))) :: Δ.map (·.rename Fin.succ)) →
      BoundedRelLKBProof mode anchorLvl indLvl r (h + 1) Γ (φ.subst (relSubstOne t) :: Δ)

private def BoundedRelLKBProof.mono_height_add {mode : IndMode} {anchorLvl indLvl r h ctx : Nat} :
    ∀ (k : Nat) {Γ Δ : List (RelBussForm ctx)},
      BoundedRelLKBProof mode anchorLvl indLvl r h Γ Δ →
      BoundedRelLKBProof mode anchorLvl indLvl r (h + k) Γ Δ
  | 0, _, _, π => π
  | k + 1, _, _, π => .weaken (fun _ h => h) (fun _ h => h) (π.mono_height_add k)

/-- Height monotonicity for `BoundedRelLKBProof`: any proof at height `h` lifts to any `h' ≥ h`. -/
def BoundedRelLKBProof.mono_height {mode : IndMode} {anchorLvl indLvl r h h' ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} (hle : h ≤ h')
    (π : BoundedRelLKBProof mode anchorLvl indLvl r h Γ Δ) :
    BoundedRelLKBProof mode anchorLvl indLvl r h' Γ Δ :=
  (Nat.add_sub_of_le hle) ▸ π.mono_height_add (h' - h)

/-- Rank monotonicity for `BoundedRelLKBProof`: raising the cut-rank bound `r ≤ r'` preserves
height. -/
def BoundedRelLKBProof.mono_rank {mode : IndMode} {anchorLvl indLvl r r' h ctx : Nat}
    (hle : r ≤ r') :
    {Γ Δ : List (RelBussForm ctx)} → BoundedRelLKBProof mode anchorLvl indLvl r h Γ Δ →
    BoundedRelLKBProof mode anchorLvl indLvl r' h Γ Δ
  | _, _, .ax h1 h2 => .ax h1 h2
  | _, _, .basicAx hax hm => .basicAx hax hm
  | _, _, .botL h => .botL h
  | _, _, .topR h => .topR h
  | _, _, .weaken hΓ hΔ d => .weaken hΓ hΔ (d.mono_rank hle)
  | _, _, .eqRefl t hm => .eqRefl t hm
  | _, _, .eqSubst t₁ t₂ φ h0 => .eqSubst t₁ t₂ φ h0
  | _, _, .negL d => .negL (d.mono_rank hle)
  | _, _, .negR d => .negR (d.mono_rank hle)
  | _, _, .conjL d => .conjL (d.mono_rank hle)
  | _, _, .conjR d₁ d₂ => .conjR (d₁.mono_rank hle) (d₂.mono_rank hle)
  | _, _, .disjL d₁ d₂ => .disjL (d₁.mono_rank hle) (d₂.mono_rank hle)
  | _, _, .disjR d => .disjR (d.mono_rank hle)
  | _, _, .implL d₁ d₂ => .implL (d₁.mono_rank hle) (d₂.mono_rank hle)
  | _, _, .implR d => .implR (d.mono_rank hle)
  | _, _, .cut A hA d₁ d₂ =>
      .cut A (hA.elim Or.inl (fun hlt => Or.inr (Nat.lt_of_lt_of_le hlt hle)))
        (d₁.mono_rank hle) (d₂.mono_rank hle)
  | _, _, .exBL d => .exBL (d.mono_rank hle)
  | _, _, .exBR u d₁ d₂ => .exBR u (d₁.mono_rank hle) (d₂.mono_rank hle)
  | _, _, .allBL u d₁ d₂ => .allBL u (d₁.mono_rank hle) (d₂.mono_rank hle)
  | _, _, .allBR d => .allBR (d.mono_rank hle)
  | _, _, .exSharpL d => .exSharpL (d.mono_rank hle)
  | _, _, .exSharpR u d₁ d₂ => .exSharpR u (d₁.mono_rank hle) (d₂.mono_rank hle)
  | _, _, .allSharpL u d₁ d₂ => .allSharpL u (d₁.mono_rank hle) (d₂.mono_rank hle)
  | _, _, .allSharpR d => .allSharpR (d.mono_rank hle)
  | _, _, .pind φ t hm hφ d₀ ds => .pind φ t hm hφ (d₀.mono_rank hle) (ds.mono_rank hle)
  | _, _, .ind φ t hm hφ d₀ ds => .ind φ t hm hφ (d₀.mono_rank hle) (ds.mono_rank hle)

/-- Height- and rank-preserving simultaneous term substitution on `BoundedRelLKBProof`. -/
def BoundedRelLKBProof.subst {mode : IndMode} {anchorLvl indLvl r h : Nat} :
    ∀ {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂) {Γ Δ : List (RelBussForm c₁)},
      BoundedRelLKBProof mode anchorLvl indLvl r h Γ Δ →
      BoundedRelLKBProof mode anchorLvl indLvl r h (Γ.map (·.subst σ)) (Δ.map (·.subst σ))
  | _, _, σ, _, _, .ax h1 h2 => .ax (List.mem_map_of_mem h1) (List.mem_map_of_mem h2)
  | _, _, σ, _, _, .basicAx hax hm => .basicAx (relHierAx_subst σ hax) (List.mem_map_of_mem hm)
  | _, _, σ, _, _, .botL h => .botL (List.mem_map_of_mem h)
  | _, _, σ, _, _, .topR h => .topR (List.mem_map_of_mem h)
  | _, _, σ, _, _, .weaken hΓ hΔ d =>
      .weaken
        (fun γ hγ => let ⟨φ, hφ, heq⟩ := List.mem_map.mp hγ; heq ▸ List.mem_map_of_mem (hΓ φ hφ))
        (fun δ hδ => let ⟨φ, hφ, heq⟩ := List.mem_map.mp hδ; heq ▸ List.mem_map_of_mem (hΔ φ hφ))
        (d.subst σ)
  | _, _, σ, _, _, .eqRefl t hm => .eqRefl (t.subst σ) (List.mem_map_of_mem hm)
  | _, _, σ, _, _, .eqSubst t₁ t₂ φ h0 => by
      simp only [List.map_cons, RelBussForm.subst, relBussForm_substOne_subst']
      exact .eqSubst (t₁.subst σ) (t₂.subst σ) (φ.subst (liftRelSubst σ))
        (by rw [isRelSigma0b_subst]; exact h0)
  | _, _, σ, _, _, .negL d => .negL (d.subst σ)
  | _, _, σ, _, _, .negR d => .negR (d.subst σ)
  | _, _, σ, _, _, .conjL d => .conjL (d.subst σ)
  | _, _, σ, _, _, .conjR d₁ d₂ => .conjR (d₁.subst σ) (d₂.subst σ)
  | _, _, σ, _, _, .disjL d₁ d₂ => .disjL (d₁.subst σ) (d₂.subst σ)
  | _, _, σ, _, _, .disjR d => .disjR (d.subst σ)
  | _, _, σ, _, _, .implL d₁ d₂ => .implL (d₁.subst σ) (d₂.subst σ)
  | _, _, σ, _, _, .implR d => .implR (d.subst σ)
  | _, _, σ, _, _, .cut A hA d₁ d₂ =>
      .cut (A.subst σ) (by simpa only [isRelSigmaKb_subst, relFormRank_subst] using hA)
        (d₁.subst σ) (d₂.subst σ)
  | _, _, σ, _, _, @BoundedRelLKBProof.exBL _ _ _ _ _ _ _ _ t φ d => by
      have d' := d.subst (liftRelSubst σ)
      have ht : (t.rename Fin.succ).subst (liftRelSubst σ) = (t.subst σ).rename Fin.succ := by
        rw [relPV1Term_subst_rename', relPV1Term_rename_subst']; rfl
      simp only [List.map_cons, RelBussForm.subst, RelPV1Term.subst, liftRelSubst, Fin.cases_zero,
        ht, map_relBussForm_subst_lift_rename] at d'
      exact .exBL d'
  | _, _, σ, _, _, .exBR u d₁ d₂ => by
      have d₁' := d₁.subst σ; have d₂' := d₂.subst σ
      simp only [List.map_cons, RelBussForm.subst, relBussForm_substOne_subst'] at d₁' d₂'
      exact .exBR (u.subst σ) d₁' d₂'
  | _, _, σ, _, _, .allBL u d₁ d₂ => by
      have d₁' := d₁.subst σ; have d₂' := d₂.subst σ
      simp only [List.map_cons, RelBussForm.subst, relBussForm_substOne_subst'] at d₁' d₂'
      exact .allBL (u.subst σ) d₁' d₂'
  | _, _, σ, _, _, @BoundedRelLKBProof.allBR _ _ _ _ _ _ _ _ t φ d => by
      have d' := d.subst (liftRelSubst σ)
      have ht : (t.rename Fin.succ).subst (liftRelSubst σ) = (t.subst σ).rename Fin.succ := by
        rw [relPV1Term_subst_rename', relPV1Term_rename_subst']; rfl
      simp only [List.map_cons, RelBussForm.subst, RelPV1Term.subst, liftRelSubst, Fin.cases_zero,
        ht, map_relBussForm_subst_lift_rename] at d'
      exact .allBR d'
  | _, _, σ, _, _, @BoundedRelLKBProof.exSharpL _ _ _ _ _ _ _ _ t φ d => by
      have d' := d.subst (liftRelSubst σ)
      have ht : (relBitLenTerm (t.rename Fin.succ)).subst (liftRelSubst σ) =
          relBitLenTerm ((t.subst σ).rename Fin.succ) := by
        rw [relBitLenTerm_subst, relPV1Term_subst_rename', relPV1Term_rename_subst']; rfl
      simp only [List.map_cons, RelBussForm.subst, RelPV1Term.subst, liftRelSubst, Fin.cases_zero,
        ht, map_relBussForm_subst_lift_rename] at d'
      exact .exSharpL d'
  | _, _, σ, _, _, .exSharpR u d₁ d₂ => by
      have d₁' := d₁.subst σ; have d₂' := d₂.subst σ
      simp only [List.map_cons, RelBussForm.subst, relBitLenTerm_subst,
        relBussForm_substOne_subst'] at d₁' d₂'
      exact .exSharpR (u.subst σ) d₁' d₂'
  | _, _, σ, _, _, .allSharpL u d₁ d₂ => by
      have d₁' := d₁.subst σ; have d₂' := d₂.subst σ
      simp only [List.map_cons, RelBussForm.subst, relBitLenTerm_subst,
        relBussForm_substOne_subst'] at d₁' d₂'
      exact .allSharpL (u.subst σ) d₁' d₂'
  | _, _, σ, _, _, @BoundedRelLKBProof.allSharpR _ _ _ _ _ _ _ _ t φ d => by
      have d' := d.subst (liftRelSubst σ)
      have ht : (relBitLenTerm (t.rename Fin.succ)).subst (liftRelSubst σ) =
          relBitLenTerm ((t.subst σ).rename Fin.succ) := by
        rw [relBitLenTerm_subst, relPV1Term_subst_rename', relPV1Term_rename_subst']; rfl
      simp only [List.map_cons, RelBussForm.subst, RelPV1Term.subst, liftRelSubst, Fin.cases_zero,
        ht, map_relBussForm_subst_lift_rename] at d'
      exact .allSharpR d'
  | _, _, σ, _, _, @BoundedRelLKBProof.pind _ _ _ _ _ _ _ _ φ t hm hφ d₀ ds => by
      have d₀' := d₀.subst σ
      have ds' := ds.subst (liftRelSubst σ)
      simp only [List.map_cons, relBussForm_substOne_subst', relZeroTerm_subst,
        relBussForm_substZeroInPlace_subst, relHalfTerm_subst, map_relBussForm_subst_lift_rename]
        at d₀' ds'
      rw [List.map_cons, relBussForm_substOne_subst']
      exact .pind (φ.subst (liftRelSubst σ)) (t.subst σ) hm
        (by rw [isRelSigmaKb_subst]; exact hφ) d₀' ds'
  | _, _, σ, _, _, @BoundedRelLKBProof.ind _ _ _ _ _ _ _ _ φ t hm hφ d₀ ds => by
      have d₀' := d₀.subst σ
      have ds' := ds.subst (liftRelSubst σ)
      have ht : (t.rename Fin.succ).subst (liftRelSubst σ) = (t.subst σ).rename Fin.succ := by
        rw [relPV1Term_subst_rename', relPV1Term_rename_subst']; rfl
      simp only [List.map_cons, RelBussForm.subst, RelPV1Term.subst, liftRelSubst, Fin.cases_zero,
        relBussForm_substOne_subst', relZeroTerm_subst, relSuccTerm_subst, ht,
        relBussForm_substZeroInPlace_subst, map_relBussForm_subst_lift_rename] at d₀' ds'
      rw [List.map_cons, relBussForm_substOne_subst']
      exact .ind (φ.subst (liftRelSubst σ)) (t.subst σ) hm
        (by rw [isRelSigmaKb_subst]; exact hφ) d₀' ds'

/-- Height- and rank-preserving variable renaming on `BoundedRelLKBProof`. -/
def BoundedRelLKBProof.rename {mode : IndMode} {anchorLvl indLvl r h c₁ c₂ : Nat}
    (ren : Fin c₁ → Fin c₂) {Γ Δ : List (RelBussForm c₁)}
    (π : BoundedRelLKBProof mode anchorLvl indLvl r h Γ Δ) :
    BoundedRelLKBProof mode anchorLvl indLvl r h (Γ.map (·.rename ren)) (Δ.map (·.rename ren)) := by
  have h1 := π.subst (fun i => .var (ren i))
  have hL : ∀ L : List (RelBussForm c₁), L.map (·.subst (fun i => .var (ren i))) = L.map (·.rename ren) :=
    fun L => by
      induction L with
      | nil => rfl
      | cons φ L' ih => simp [List.map_cons, ih, relBussForm_subst_var']
  rwa [hL Γ, hL Δ] at h1

/-- Wrapper packaging a bounded derivation of arbitrary height `h` at rank `r`. -/
abbrev HasRelLKBProofBound (mode : IndMode) (anchorLvl indLvl r : Nat) {ctx : Nat}
    (Γ Δ : List (RelBussForm ctx)) : Type :=
  Σ h : Nat, BoundedRelLKBProof mode anchorLvl indLvl r h Γ Δ

private def BoundedRelLKBProof.eqSymm {mode : IndMode} {anchorLvl indLvl r ctx : Nat}
    (t₁ t₂ : RelPV1Term ctx) :
    HasRelLKBProofBound mode anchorLvl indLvl r [.eq t₁ t₂] [.eq t₂ t₁] := by
  let ψ : RelBussForm (ctx + 1) := .eq (.var 0) (t₁.rename Fin.succ)
  have hsub1 : ψ.subst (relSubstOne t₁) = .eq t₁ t₁ := by
    simp only [ψ, RelBussForm.subst, RelPV1Term.subst, relSubstOne, Fin.cases_zero,
      relPV1Term_substOne_rename']
  have hsub2 : ψ.subst (relSubstOne t₂) = .eq t₂ t₁ := by
    simp only [ψ, RelBussForm.subst, RelPV1Term.subst, relSubstOne, Fin.cases_zero,
      relPV1Term_substOne_rename']
  have hEqSubst : BoundedRelLKBProof mode anchorLvl indLvl r 0
      [.eq t₁ t₂, .eq t₁ t₁] [.eq t₂ t₁] := by
    rw [← hsub1, ← hsub2]
    exact .eqSubst t₁ t₂ ψ rfl
  refine ⟨2, .cut (.eq t₁ t₁) (Or.inl (isRelSigmaKb_of_isRelSigma0b anchorLvl rfl))
    (.eqRefl t₁ List.mem_cons_self) (.weaken
      (fun γ hm => by
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp hm' with rfl | h'
          · exact List.mem_cons_self
          · cases h')
      (fun δ hm => hm) hEqSubst)⟩

/-- Constructive cut-free derivation of unrestricted `eqSubst` for any `RelBussForm` at `r = 0`. -/
def boundedRelLKB_eqSubst_any {mode : IndMode} {anchorLvl indLvl : Nat} :
    ∀ {ctx : Nat} (φ : RelBussForm (ctx + 1)) (t₁ t₂ : RelPV1Term ctx),
      HasRelLKBProofBound mode anchorLvl indLvl 0
        [.eq t₁ t₂, φ.subst (relSubstOne t₁)] [φ.subst (relSubstOne t₂)]
  | _, .bot, _, _ => ⟨0, .botL (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | _, .top, _, _ => ⟨0, .topR List.mem_cons_self⟩
  | _, .eq _ _, t₁, t₂ => ⟨0, .eqSubst t₁ t₂ (.eq _ _) rfl⟩
  | _, .le _ _, t₁, t₂ => ⟨0, .eqSubst t₁ t₂ (.le _ _) rfl⟩
  | _, .neg ψ, t₁, t₂ => by
      obtain ⟨h, d⟩ := boundedRelLKB_eqSubst_any ψ t₂ t₁
      obtain ⟨hs, ds⟩ := BoundedRelLKBProof.eqSymm (mode := mode)
        (anchorLvl := anchorLvl) (indLvl := indLvl) (r := 0) t₁ t₂
      have dSymW : BoundedRelLKBProof mode anchorLvl indLvl 0 (max hs h + 1)
          [ψ.subst (relSubstOne t₂), .eq t₁ t₂] [.eq t₂ t₁, ψ.subst (relSubstOne t₁)] :=
        .weaken
          (fun γ hm => by
            rcases List.mem_cons.mp hm with rfl | h'
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · cases h')
          (fun δ hm => by
            rcases List.mem_cons.mp hm with rfl | h'; exact List.mem_cons_self; cases h')
          (ds.mono_height (Nat.le_max_left _ _))
      have dW : BoundedRelLKBProof mode anchorLvl indLvl 0 (max hs h + 1)
          [.eq t₂ t₁, ψ.subst (relSubstOne t₂), .eq t₁ t₂] [ψ.subst (relSubstOne t₁)] :=
        .weaken (fun γ hm => by
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact List.mem_cons_self
            · rcases List.mem_cons.mp hm' with rfl | hm''
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · cases hm'')
          (fun δ hm => hm) (d.mono_height (Nat.le_max_right _ _))
      have hcut : BoundedRelLKBProof mode anchorLvl indLvl 0 (max hs h + 2)
          [ψ.subst (relSubstOne t₂), .eq t₁ t₂] [ψ.subst (relSubstOne t₁)] :=
        .cut (.eq t₂ t₁) (Or.inl (isRelSigmaKb_of_isRelSigma0b anchorLvl rfl)) dSymW dW
      have hNegL : BoundedRelLKBProof mode anchorLvl indLvl 0 (max hs h + 3)
          [(RelBussForm.neg ψ).subst (relSubstOne t₁), ψ.subst (relSubstOne t₂), .eq t₁ t₂] [] :=
        .negL hcut
      have hPerm : BoundedRelLKBProof mode anchorLvl indLvl 0 (max hs h + 4)
          [ψ.subst (relSubstOne t₂), .eq t₁ t₂, (RelBussForm.neg ψ).subst (relSubstOne t₁)] [] :=
        .weaken
          (fun γ hm => by
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · rcases List.mem_cons.mp hm' with rfl | hm''
              · exact List.mem_cons_self
              · rcases List.mem_cons.mp hm'' with rfl | h'
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · cases h')
          (fun δ hm => hm) hNegL
      exact ⟨max hs h + 5, .negR hPerm⟩
  | _, .conj ψ χ, t₁, t₂ => by
      obtain ⟨h1, d1⟩ := boundedRelLKB_eqSubst_any ψ t₁ t₂
      obtain ⟨h2, d2⟩ := boundedRelLKB_eqSubst_any χ t₁ t₂
      have d1w : BoundedRelLKBProof mode anchorLvl indLvl 0 (max h1 h2 + 1)
          [ψ.subst (relSubstOne t₁), χ.subst (relSubstOne t₁), .eq t₁ t₂]
          [ψ.subst (relSubstOne t₂)] :=
        .weaken (fun γ hm => by
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · rcases List.mem_cons.mp hm' with rfl | h'
              · exact List.mem_cons_self
              · cases h')
          (fun δ hm => hm) (d1.mono_height (Nat.le_max_left _ _))
      have d2w : BoundedRelLKBProof mode anchorLvl indLvl 0 (max h1 h2 + 1)
          [ψ.subst (relSubstOne t₁), χ.subst (relSubstOne t₁), .eq t₁ t₂]
          [χ.subst (relSubstOne t₂)] :=
        .weaken (fun γ hm => by
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · rcases List.mem_cons.mp hm' with rfl | h'
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · cases h')
          (fun δ hm => hm) (d2.mono_height (Nat.le_max_right _ _))
      have dConjL : BoundedRelLKBProof mode anchorLvl indLvl 0 (max h1 h2 + 3)
          [(RelBussForm.conj ψ χ).subst (relSubstOne t₁), .eq t₁ t₂]
          [(RelBussForm.conj ψ χ).subst (relSubstOne t₂)] :=
        .conjL (.conjR d1w d2w)
      exact ⟨max h1 h2 + 4, .weaken
        (fun γ hm => by
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hm' with rfl | h'
            · exact List.mem_cons_self
            · cases h')
        (fun δ hm => hm) dConjL⟩
  | _, .disj ψ χ, t₁, t₂ => by
      obtain ⟨h1, d1⟩ := boundedRelLKB_eqSubst_any ψ t₁ t₂
      obtain ⟨h2, d2⟩ := boundedRelLKB_eqSubst_any χ t₁ t₂
      have d1w : BoundedRelLKBProof mode anchorLvl indLvl 0 (max h1 h2 + 1)
          [ψ.subst (relSubstOne t₁), .eq t₁ t₂]
          [ψ.subst (relSubstOne t₂), χ.subst (relSubstOne t₂)] :=
        .weaken (fun γ hm => by
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_cons.mp hm' with rfl | h'
              · exact List.mem_cons_self
              · cases h')
          (fun δ hm => by
            rcases List.mem_cons.mp hm with rfl | h'; exact List.mem_cons_self; cases h')
          (d1.mono_height (Nat.le_max_left _ _))
      have d2w : BoundedRelLKBProof mode anchorLvl indLvl 0 (max h1 h2 + 1)
          [χ.subst (relSubstOne t₁), .eq t₁ t₂]
          [ψ.subst (relSubstOne t₂), χ.subst (relSubstOne t₂)] :=
        .weaken (fun γ hm => by
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_cons.mp hm' with rfl | h'
              · exact List.mem_cons_self
              · cases h')
          (fun δ hm => by
            rcases List.mem_cons.mp hm with rfl | h'
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · cases h')
          (d2.mono_height (Nat.le_max_right _ _))
      exact ⟨max h1 h2 + 4, .disjR (.weaken
        (fun γ hm => by
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hm' with rfl | h'
            · exact List.mem_cons_self
            · cases h')
        (fun δ hm => hm) (.disjL d1w d2w))⟩
  | _, .impl ψ χ, t₁, t₂ => by
      obtain ⟨h1, d1⟩ := boundedRelLKB_eqSubst_any ψ t₂ t₁
      obtain ⟨h2, d2⟩ := boundedRelLKB_eqSubst_any χ t₁ t₂
      obtain ⟨hs, ds⟩ := BoundedRelLKBProof.eqSymm (mode := mode)
        (anchorLvl := anchorLvl) (indLvl := indLvl) (r := 0) t₁ t₂
      let H := max hs (max h1 h2)
      have dSymW : BoundedRelLKBProof mode anchorLvl indLvl 0 (H + 1)
          [ψ.subst (relSubstOne t₂), .eq t₁ t₂] [.eq t₂ t₁, ψ.subst (relSubstOne t₁)] :=
        .weaken
          (fun γ hm => by
            rcases List.mem_cons.mp hm with rfl | h'; exact List.mem_cons_of_mem _ List.mem_cons_self; cases h')
          (fun δ hm => by
            rcases List.mem_cons.mp hm with rfl | h'; exact List.mem_cons_self; cases h')
          (ds.mono_height (Nat.le_max_left _ _))
      have d1W : BoundedRelLKBProof mode anchorLvl indLvl 0 (H + 1)
          [.eq t₂ t₁, ψ.subst (relSubstOne t₂), .eq t₁ t₂] [ψ.subst (relSubstOne t₁)] :=
        .weaken (fun γ hm => by
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact List.mem_cons_self
            · rcases List.mem_cons.mp hm' with rfl | hm''
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · cases hm'')
          (fun δ hm => hm) (d1.mono_height (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
      have d1' : BoundedRelLKBProof mode anchorLvl indLvl 0 (H + 2)
          [ψ.subst (relSubstOne t₂), .eq t₁ t₂] [ψ.subst (relSubstOne t₁)] :=
        .cut (.eq t₂ t₁) (Or.inl (isRelSigmaKb_of_isRelSigma0b anchorLvl rfl)) dSymW d1W
      have d2' : BoundedRelLKBProof mode anchorLvl indLvl 0 (H + 3)
          [χ.subst (relSubstOne t₁), ψ.subst (relSubstOne t₂), .eq t₁ t₂]
          [χ.subst (relSubstOne t₂)] :=
        .weaken (fun γ hm => by
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · rcases List.mem_cons.mp hm' with rfl | h'
              · exact List.mem_cons_self
              · cases h')
          (fun δ hm => hm)
          (d2.mono_height (Nat.le_trans
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) (Nat.le_add_right _ 2)))
      exact ⟨H + 6, .implR (.weaken
        (fun γ hm => by
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_cons.mp hm' with rfl | hm''
            · exact List.mem_cons_self
            · rcases List.mem_cons.mp hm'' with rfl | h'
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · cases h')
        (fun δ hm => hm)
        (.implL (d1'.weaken (fun _ h => h) (fun δ hm => by
            rcases List.mem_cons.mp hm with rfl | h'; exact List.mem_cons_self; cases h')) d2'))⟩
  | ctx, .exB s ψ, t₁, t₂ => by
      let σSwap : Fin (ctx + 2) → RelPV1Term (ctx + 2) :=
        Fin.cases (.var 1) (Fin.cases (.var 0) (fun k => .var k.succ.succ))
      let σShift : Fin (ctx + 1) → RelPV1Term (ctx + 2) :=
        Fin.cases (.var 0) (fun k => .var k.succ.succ)
      let ψS : RelBussForm (ctx + 2) := ψ.subst σSwap
      have hSubΨ : ∀ u : RelPV1Term ctx,
          ψS.subst (relSubstOne (u.rename Fin.succ)) = ψ.subst (liftRelSubst (relSubstOne u)) := by
        intro u; simp only [ψS, relBussForm_subst_subst']; congr 1
        funext j; cases j using Fin.cases with
        | zero => rfl
        | succ q => cases q using Fin.cases <;> rfl
      let φLe : RelBussForm (ctx + 2) := .le (.var 1) (s.subst σShift)
      have hSubLe : ∀ u : RelPV1Term ctx,
          φLe.subst (relSubstOne (u.rename Fin.succ)) =
            .le (.var 0) ((s.subst (relSubstOne u)).rename Fin.succ) := by
        intro u
        simp only [φLe, RelBussForm.subst, RelPV1Term.subst, relSubstOne, Fin.cases_succ,
          relPV1Term_subst_subst', relPV1Term_rename_subst']
        exact congrArg (fun τ => RelBussForm.le (.var 0) (s.subst τ))
          (funext fun j => by cases j using Fin.cases <;> rfl)
      obtain ⟨hψ, dψ⟩ := boundedRelLKB_eqSubst_any ψS (t₁.rename Fin.succ) (t₂.rename Fin.succ)
      rw [hSubΨ t₁, hSubΨ t₂] at dψ
      have dLe0 : BoundedRelLKBProof mode anchorLvl indLvl 0 0
          [.eq (t₁.rename Fin.succ) (t₂.rename Fin.succ),
            φLe.subst (relSubstOne (t₁.rename Fin.succ))]
          [φLe.subst (relSubstOne (t₂.rename Fin.succ))] :=
        .eqSubst (t₁.rename Fin.succ) (t₂.rename Fin.succ) φLe rfl
      rw [hSubLe t₁, hSubLe t₂] at dLe0
      let ΓL : List (RelBussForm (ctx + 1)) :=
        [.le (.var 0) ((s.subst (relSubstOne t₁)).rename Fin.succ),
         ψ.subst (liftRelSubst (relSubstOne t₁)),
         .eq (t₁.rename Fin.succ) (t₂.rename Fin.succ)]
      have dLeW : BoundedRelLKBProof mode anchorLvl indLvl 0 (hψ + 1) ΓL
          [.le (.var 0) ((s.subst (relSubstOne t₂)).rename Fin.succ)] :=
        .weaken
          (fun γ hm => by
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · rcases List.mem_cons.mp hm' with rfl | h'
              · exact List.mem_cons_self
              · cases h')
          (fun δ hm => hm) (dLe0.mono_height (Nat.zero_le hψ))
      have dψW : BoundedRelLKBProof mode anchorLvl indLvl 0 (hψ + 1) ΓL
          [ψ.subst (liftRelSubst (relSubstOne t₂))] :=
        .weaken
          (fun γ hm => by
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · rcases List.mem_cons.mp hm' with rfl | h'
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · cases h')
          (fun δ hm => hm) dψ
      have dSub : RelBussForm.subst (relSubstOne (.var 0))
          ((ψ.subst (liftRelSubst (relSubstOne t₂))).rename (liftRen Fin.succ)) =
          ψ.subst (liftRelSubst (relSubstOne t₂)) := by
        rw [relBussForm_subst_rename']
        have hf : (fun i : Fin (ctx + 1) => relSubstOne (RelPV1Term.var 0) (liftRen Fin.succ i)) =
            RelPV1Term.var := by funext j; cases j using Fin.cases <;> rfl
        rw [hf, relBussForm_subst_id']
      have dExR : BoundedRelLKBProof mode anchorLvl indLvl 0 (hψ + 2) ΓL
          [((RelBussForm.exB s ψ).subst (relSubstOne t₂)).rename Fin.succ] :=
        .exBR (.var 0)
          (by simpa [RelBussForm.subst, RelBussForm.rename] using dLeW)
          (by simpa [RelBussForm.subst, RelBussForm.rename, dSub] using dψW)
      have dExL : BoundedRelLKBProof mode anchorLvl indLvl 0 (hψ + 4)
          [(RelBussForm.exB s ψ).subst (relSubstOne t₁), .eq t₁ t₂]
          [(RelBussForm.exB s ψ).subst (relSubstOne t₂)] :=
        .exBL (.weaken
          (fun γ hm => by
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact List.mem_cons_self
            · rcases List.mem_cons.mp hm' with rfl | hm''
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rcases List.mem_cons.mp hm'' with rfl | h'
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                · cases h')
          (fun δ hm => hm) dExR)
      exact ⟨hψ + 5, .weaken
        (fun γ hm => by
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hm' with rfl | h'
            · exact List.mem_cons_self
            · cases h')
        (fun δ hm => hm) dExL⟩
  | ctx, .allB s ψ, t₁, t₂ => by
      let σSwap : Fin (ctx + 2) → RelPV1Term (ctx + 2) :=
        Fin.cases (.var 1) (Fin.cases (.var 0) (fun k => .var k.succ.succ))
      let σShift : Fin (ctx + 1) → RelPV1Term (ctx + 2) :=
        Fin.cases (.var 0) (fun k => .var k.succ.succ)
      let ψS : RelBussForm (ctx + 2) := ψ.subst σSwap
      have hSubΨ : ∀ u : RelPV1Term ctx,
          ψS.subst (relSubstOne (u.rename Fin.succ)) = ψ.subst (liftRelSubst (relSubstOne u)) := by
        intro u; simp only [ψS, relBussForm_subst_subst']; congr 1
        funext j; cases j using Fin.cases with
        | zero => rfl
        | succ q => cases q using Fin.cases <;> rfl
      let φLe : RelBussForm (ctx + 2) := .le (.var 1) (s.subst σShift)
      have hSubLe : ∀ u : RelPV1Term ctx,
          φLe.subst (relSubstOne (u.rename Fin.succ)) =
            .le (.var 0) ((s.subst (relSubstOne u)).rename Fin.succ) := by
        intro u
        simp only [φLe, RelBussForm.subst, RelPV1Term.subst, relSubstOne, Fin.cases_succ,
          relPV1Term_subst_subst', relPV1Term_rename_subst']
        exact congrArg (fun τ => RelBussForm.le (.var 0) (s.subst τ))
          (funext fun j => by cases j using Fin.cases <;> rfl)
      obtain ⟨hψ, dψ⟩ := boundedRelLKB_eqSubst_any ψS (t₁.rename Fin.succ) (t₂.rename Fin.succ)
      rw [hSubΨ t₁, hSubΨ t₂] at dψ
      obtain ⟨hs, ds⟩ := BoundedRelLKBProof.eqSymm (mode := mode)
        (anchorLvl := anchorLvl) (indLvl := indLvl) (r := 0)
        (t₁.rename Fin.succ) (t₂.rename Fin.succ)
      let H := max hs hψ
      let Γtail : List (RelBussForm (ctx + 1)) :=
        [.le (.var 0) ((s.subst (relSubstOne t₂)).rename Fin.succ),
         .eq (t₁.rename Fin.succ) (t₂.rename Fin.succ)]
      have dLe0 : BoundedRelLKBProof mode anchorLvl indLvl 0 0
          [.eq (t₂.rename Fin.succ) (t₁.rename Fin.succ),
            φLe.subst (relSubstOne (t₂.rename Fin.succ))]
          [φLe.subst (relSubstOne (t₁.rename Fin.succ))] :=
        .eqSubst (t₂.rename Fin.succ) (t₁.rename Fin.succ) φLe rfl
      rw [hSubLe t₁, hSubLe t₂] at dLe0
      have dLeW : BoundedRelLKBProof mode anchorLvl indLvl 0 (H + 2) Γtail
          [.le (.var 0) ((s.subst (relSubstOne t₁)).rename Fin.succ)] := by
        have hSym : BoundedRelLKBProof mode anchorLvl indLvl 0 (H + 1) Γtail
            [.eq (t₂.rename Fin.succ) (t₁.rename Fin.succ),
             .le (.var 0) ((s.subst (relSubstOne t₁)).rename Fin.succ)] :=
          .weaken
            (fun γ hm => by
              rcases List.mem_cons.mp hm with rfl | h'
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · cases h')
            (fun δ hm => by
              rcases List.mem_cons.mp hm with rfl | h'; exact List.mem_cons_self; cases h')
            (ds.mono_height (Nat.le_max_left _ _))
        have hLe : BoundedRelLKBProof mode anchorLvl indLvl 0 (H + 1)
            (.eq (t₂.rename Fin.succ) (t₁.rename Fin.succ) :: Γtail)
            [.le (.var 0) ((s.subst (relSubstOne t₁)).rename Fin.succ)] :=
          .weaken (fun γ hm => by
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact List.mem_cons_self
              · rcases List.mem_cons.mp hm' with rfl | hm''
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · cases hm'')
            (fun δ hm => hm) (dLe0.mono_height (Nat.zero_le H))
        exact .cut (.eq (t₂.rename Fin.succ) (t₁.rename Fin.succ))
          (Or.inl (isRelSigmaKb_of_isRelSigma0b anchorLvl rfl)) hSym hLe
      have dψW : BoundedRelLKBProof mode anchorLvl indLvl 0 (H + 3)
          (ψ.subst (liftRelSubst (relSubstOne t₁)) :: Γtail)
          [ψ.subst (liftRelSubst (relSubstOne t₂))] :=
        .weaken (fun γ hm => by
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · rcases List.mem_cons.mp hm' with rfl | h'
              · exact List.mem_cons_self
              · cases h')
          (fun δ hm => hm) (dψ.mono_height (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_right _ 2)))
      have dSub : RelBussForm.subst (relSubstOne (.var 0))
          ((ψ.subst (liftRelSubst (relSubstOne t₁))).rename (liftRen Fin.succ)) =
          ψ.subst (liftRelSubst (relSubstOne t₁)) := by
        rw [relBussForm_subst_rename']
        have hf : (fun i : Fin (ctx + 1) => relSubstOne (RelPV1Term.var 0) (liftRen Fin.succ i)) =
            RelPV1Term.var := by funext j; cases j using Fin.cases <;> rfl
        rw [hf, relBussForm_subst_id']
      have dAllPre1 : BoundedRelLKBProof mode anchorLvl indLvl 0 (H + 3) Γtail
          [.le (.var 0) ((s.subst (relSubstOne t₁)).rename Fin.succ),
           ψ.subst (liftRelSubst (relSubstOne t₂))] :=
        .weaken (fun γ hm => hm)
          (fun δ hm => by
            rcases List.mem_cons.mp hm with rfl | h'; exact List.mem_cons_self; cases h')
          dLeW
      have dAllPre2 : BoundedRelLKBProof mode anchorLvl indLvl 0 (H + 3)
          (RelBussForm.subst (relSubstOne (.var 0))
              ((ψ.subst (liftRelSubst (relSubstOne t₁))).rename (liftRen Fin.succ)) :: Γtail)
          [ψ.subst (liftRelSubst (relSubstOne t₂))] := by
        rw [dSub]; exact dψW
      have dAllL : BoundedRelLKBProof mode anchorLvl indLvl 0 (H + 4)
          (((RelBussForm.allB s ψ).subst (relSubstOne t₁)).rename Fin.succ :: Γtail)
          [ψ.subst (liftRelSubst (relSubstOne t₂))] := by
        simpa [RelBussForm.subst, RelBussForm.rename] using .allBL (.var 0) dAllPre1 dAllPre2
      exact ⟨H + 6, .allBR (.weaken
        (fun γ hm => by
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_cons.mp hm' with rfl | hm''
            · exact List.mem_cons_self
            · rcases List.mem_cons.mp hm'' with rfl | h'
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · cases h')
        (fun δ hm => hm) dAllL)⟩
  | ctx, .exSharp s ψ, t₁, t₂ => by
      let σSwap : Fin (ctx + 2) → RelPV1Term (ctx + 2) :=
        Fin.cases (.var 1) (Fin.cases (.var 0) (fun k => .var k.succ.succ))
      let σShift : Fin (ctx + 1) → RelPV1Term (ctx + 2) :=
        Fin.cases (.var 0) (fun k => .var k.succ.succ)
      let ψS : RelBussForm (ctx + 2) := ψ.subst σSwap
      have hSubΨ : ∀ u : RelPV1Term ctx,
          ψS.subst (relSubstOne (u.rename Fin.succ)) = ψ.subst (liftRelSubst (relSubstOne u)) := by
        intro u; simp only [ψS, relBussForm_subst_subst']; congr 1
        funext j; cases j using Fin.cases with
        | zero => rfl
        | succ q => cases q using Fin.cases <;> rfl
      let φLe : RelBussForm (ctx + 2) := .le (.var 1) (relBitLenTerm (s.subst σShift))
      have hSubLe : ∀ u : RelPV1Term ctx,
          φLe.subst (relSubstOne (u.rename Fin.succ)) =
            .le (.var 0) (relBitLenTerm ((s.subst (relSubstOne u)).rename Fin.succ)) := by
        intro u
        simp only [φLe, RelBussForm.subst, RelPV1Term.subst, relSubstOne, Fin.cases_succ,
          relBitLenTerm_subst, relPV1Term_subst_subst', relPV1Term_rename_subst']
        exact congrArg (fun τ => RelBussForm.le (.var 0) (relBitLenTerm (s.subst τ)))
          (funext fun j => by cases j using Fin.cases <;> rfl)
      obtain ⟨hψ, dψ⟩ := boundedRelLKB_eqSubst_any ψS (t₁.rename Fin.succ) (t₂.rename Fin.succ)
      rw [hSubΨ t₁, hSubΨ t₂] at dψ
      have dLe0 : BoundedRelLKBProof mode anchorLvl indLvl 0 0
          [.eq (t₁.rename Fin.succ) (t₂.rename Fin.succ),
            φLe.subst (relSubstOne (t₁.rename Fin.succ))]
          [φLe.subst (relSubstOne (t₂.rename Fin.succ))] :=
        .eqSubst (t₁.rename Fin.succ) (t₂.rename Fin.succ) φLe rfl
      rw [hSubLe t₁, hSubLe t₂] at dLe0
      let ΓL : List (RelBussForm (ctx + 1)) :=
        [.le (.var 0) (relBitLenTerm ((s.subst (relSubstOne t₁)).rename Fin.succ)),
         ψ.subst (liftRelSubst (relSubstOne t₁)),
         .eq (t₁.rename Fin.succ) (t₂.rename Fin.succ)]
      have dLeW : BoundedRelLKBProof mode anchorLvl indLvl 0 (hψ + 1) ΓL
          [.le (.var 0) (relBitLenTerm ((s.subst (relSubstOne t₂)).rename Fin.succ))] :=
        .weaken
          (fun γ hm => by
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · rcases List.mem_cons.mp hm' with rfl | h'
              · exact List.mem_cons_self
              · cases h')
          (fun δ hm => hm) (dLe0.mono_height (Nat.zero_le hψ))
      have dψW : BoundedRelLKBProof mode anchorLvl indLvl 0 (hψ + 1) ΓL
          [ψ.subst (liftRelSubst (relSubstOne t₂))] :=
        .weaken
          (fun γ hm => by
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · rcases List.mem_cons.mp hm' with rfl | h'
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · cases h')
          (fun δ hm => hm) dψ
      have dSub : RelBussForm.subst (relSubstOne (.var 0))
          ((ψ.subst (liftRelSubst (relSubstOne t₂))).rename (liftRen Fin.succ)) =
          ψ.subst (liftRelSubst (relSubstOne t₂)) := by
        rw [relBussForm_subst_rename']
        have hf : (fun i : Fin (ctx + 1) => relSubstOne (RelPV1Term.var 0) (liftRen Fin.succ i)) =
            RelPV1Term.var := by funext j; cases j using Fin.cases <;> rfl
        rw [hf, relBussForm_subst_id']
      have dExR : BoundedRelLKBProof mode anchorLvl indLvl 0 (hψ + 2) ΓL
          [((RelBussForm.exSharp s ψ).subst (relSubstOne t₂)).rename Fin.succ] :=
        .exSharpR (.var 0)
          (by simpa [RelBussForm.subst, RelBussForm.rename, relBitLenTerm] using dLeW)
          (by simpa [RelBussForm.subst, RelBussForm.rename, dSub] using dψW)
      have dExL : BoundedRelLKBProof mode anchorLvl indLvl 0 (hψ + 4)
          [(RelBussForm.exSharp s ψ).subst (relSubstOne t₁), .eq t₁ t₂]
          [(RelBussForm.exSharp s ψ).subst (relSubstOne t₂)] :=
        .exSharpL (.weaken
          (fun γ hm => by
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact List.mem_cons_self
            · rcases List.mem_cons.mp hm' with rfl | hm''
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rcases List.mem_cons.mp hm'' with rfl | h'
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                · cases h')
          (fun δ hm => hm) dExR)
      exact ⟨hψ + 5, .weaken
        (fun γ hm => by
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hm' with rfl | h'
            · exact List.mem_cons_self
            · cases h')
        (fun δ hm => hm) dExL⟩
  | ctx, .allSharp s ψ, t₁, t₂ => by
      let σSwap : Fin (ctx + 2) → RelPV1Term (ctx + 2) :=
        Fin.cases (.var 1) (Fin.cases (.var 0) (fun k => .var k.succ.succ))
      let σShift : Fin (ctx + 1) → RelPV1Term (ctx + 2) :=
        Fin.cases (.var 0) (fun k => .var k.succ.succ)
      let ψS : RelBussForm (ctx + 2) := ψ.subst σSwap
      have hSubΨ : ∀ u : RelPV1Term ctx,
          ψS.subst (relSubstOne (u.rename Fin.succ)) = ψ.subst (liftRelSubst (relSubstOne u)) := by
        intro u; simp only [ψS, relBussForm_subst_subst']; congr 1
        funext j; cases j using Fin.cases with
        | zero => rfl
        | succ q => cases q using Fin.cases <;> rfl
      let φLe : RelBussForm (ctx + 2) := .le (.var 1) (relBitLenTerm (s.subst σShift))
      have hSubLe : ∀ u : RelPV1Term ctx,
          φLe.subst (relSubstOne (u.rename Fin.succ)) =
            .le (.var 0) (relBitLenTerm ((s.subst (relSubstOne u)).rename Fin.succ)) := by
        intro u
        simp only [φLe, RelBussForm.subst, RelPV1Term.subst, relSubstOne, Fin.cases_succ,
          relBitLenTerm_subst, relPV1Term_subst_subst', relPV1Term_rename_subst']
        exact congrArg (fun τ => RelBussForm.le (.var 0) (relBitLenTerm (s.subst τ)))
          (funext fun j => by cases j using Fin.cases <;> rfl)
      obtain ⟨hψ, dψ⟩ := boundedRelLKB_eqSubst_any ψS (t₁.rename Fin.succ) (t₂.rename Fin.succ)
      rw [hSubΨ t₁, hSubΨ t₂] at dψ
      obtain ⟨hs, ds⟩ := BoundedRelLKBProof.eqSymm (mode := mode)
        (anchorLvl := anchorLvl) (indLvl := indLvl) (r := 0)
        (t₁.rename Fin.succ) (t₂.rename Fin.succ)
      let H := max hs hψ
      let Γtail : List (RelBussForm (ctx + 1)) :=
        [.le (.var 0) (relBitLenTerm ((s.subst (relSubstOne t₂)).rename Fin.succ)),
         .eq (t₁.rename Fin.succ) (t₂.rename Fin.succ)]
      have dLe0 : BoundedRelLKBProof mode anchorLvl indLvl 0 0
          [.eq (t₂.rename Fin.succ) (t₁.rename Fin.succ),
            φLe.subst (relSubstOne (t₂.rename Fin.succ))]
          [φLe.subst (relSubstOne (t₁.rename Fin.succ))] :=
        .eqSubst (t₂.rename Fin.succ) (t₁.rename Fin.succ) φLe rfl
      rw [hSubLe t₁, hSubLe t₂] at dLe0
      have dLeW : BoundedRelLKBProof mode anchorLvl indLvl 0 (H + 2) Γtail
          [.le (.var 0) (relBitLenTerm ((s.subst (relSubstOne t₁)).rename Fin.succ))] := by
        have hSym : BoundedRelLKBProof mode anchorLvl indLvl 0 (H + 1) Γtail
            [.eq (t₂.rename Fin.succ) (t₁.rename Fin.succ),
             .le (.var 0) (relBitLenTerm ((s.subst (relSubstOne t₁)).rename Fin.succ))] :=
          .weaken
            (fun γ hm => by
              rcases List.mem_cons.mp hm with rfl | h'
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · cases h')
            (fun δ hm => by
              rcases List.mem_cons.mp hm with rfl | h'; exact List.mem_cons_self; cases h')
            (ds.mono_height (Nat.le_max_left _ _))
        have hLe : BoundedRelLKBProof mode anchorLvl indLvl 0 (H + 1)
            (.eq (t₂.rename Fin.succ) (t₁.rename Fin.succ) :: Γtail)
            [.le (.var 0) (relBitLenTerm ((s.subst (relSubstOne t₁)).rename Fin.succ))] :=
          .weaken (fun γ hm => by
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact List.mem_cons_self
              · rcases List.mem_cons.mp hm' with rfl | hm''
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · cases hm'')
            (fun δ hm => hm) (dLe0.mono_height (Nat.zero_le H))
        exact .cut (.eq (t₂.rename Fin.succ) (t₁.rename Fin.succ))
          (Or.inl (isRelSigmaKb_of_isRelSigma0b anchorLvl rfl)) hSym hLe
      have dψW : BoundedRelLKBProof mode anchorLvl indLvl 0 (H + 3)
          (ψ.subst (liftRelSubst (relSubstOne t₁)) :: Γtail)
          [ψ.subst (liftRelSubst (relSubstOne t₂))] :=
        .weaken (fun γ hm => by
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · rcases List.mem_cons.mp hm' with rfl | h'
              · exact List.mem_cons_self
              · cases h')
          (fun δ hm => hm) (dψ.mono_height (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_right _ 2)))
      have dSub : RelBussForm.subst (relSubstOne (.var 0))
          ((ψ.subst (liftRelSubst (relSubstOne t₁))).rename (liftRen Fin.succ)) =
          ψ.subst (liftRelSubst (relSubstOne t₁)) := by
        rw [relBussForm_subst_rename']
        have hf : (fun i : Fin (ctx + 1) => relSubstOne (RelPV1Term.var 0) (liftRen Fin.succ i)) =
            RelPV1Term.var := by funext j; cases j using Fin.cases <;> rfl
        rw [hf, relBussForm_subst_id']
      have dAllPre1 : BoundedRelLKBProof mode anchorLvl indLvl 0 (H + 3) Γtail
          [.le (.var 0) (relBitLenTerm ((s.subst (relSubstOne t₁)).rename Fin.succ)),
           ψ.subst (liftRelSubst (relSubstOne t₂))] :=
        .weaken (fun γ hm => hm)
          (fun δ hm => by
            rcases List.mem_cons.mp hm with rfl | h'; exact List.mem_cons_self; cases h')
          dLeW
      have dAllPre2 : BoundedRelLKBProof mode anchorLvl indLvl 0 (H + 3)
          (RelBussForm.subst (relSubstOne (.var 0))
              ((ψ.subst (liftRelSubst (relSubstOne t₁))).rename (liftRen Fin.succ)) :: Γtail)
          [ψ.subst (liftRelSubst (relSubstOne t₂))] := by
        rw [dSub]; exact dψW
      have dAllL : BoundedRelLKBProof mode anchorLvl indLvl 0 (H + 4)
          (((RelBussForm.allSharp s ψ).subst (relSubstOne t₁)).rename Fin.succ :: Γtail)
          [ψ.subst (liftRelSubst (relSubstOne t₂))] := by
        simpa [RelBussForm.subst, RelBussForm.rename, relBitLenTerm] using
          .allSharpL (.var 0) dAllPre1 dAllPre2
      exact ⟨H + 6, .allSharpR (.weaken
        (fun γ hm => by
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_cons.mp hm' with rfl | hm''
            · exact List.mem_cons_self
            · rcases List.mem_cons.mp hm'' with rfl | h'
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · cases h')
        (fun δ hm => hm) dAllL)⟩
termination_by _ φ _ _ => relFormRank φ
decreasing_by all_goals (try dsimp); simp [relFormRank, relFormRank_subst]

/-- Every unrestricted `FullRelLKBProof mode indLvl Γ Δ` compiles constructively to a rank- and
height-bounded derivation `BoundedRelLKBProof mode anchorLvl indLvl r h Γ Δ`. -/
def fullRelLKB_to_bounded {mode : IndMode} {anchorLvl indLvl : Nat} :
    ∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
      FullRelLKBProof mode indLvl Γ Δ →
      Σ r : Nat, HasRelLKBProofBound mode anchorLvl indLvl r Γ Δ
  | _, _, _, .ax h1 h2 => ⟨0, 0, .ax h1 h2⟩
  | _, _, _, .basicAx hax hm => ⟨0, 0, .basicAx hax hm⟩
  | _, _, _, .botL h => ⟨0, 0, .botL h⟩
  | _, _, _, .topR h => ⟨0, 0, .topR h⟩
  | _, _, _, .weaken hΓ hΔ d =>
      let ⟨r, h, p⟩ := fullRelLKB_to_bounded d
      ⟨r, h + 1, .weaken hΓ hΔ p⟩
  | _, _, _, .eqRefl t hm => ⟨0, 0, .eqRefl t hm⟩
  | _, _, _, .eqSubst t₁ t₂ φ =>
      let ⟨h, p⟩ := boundedRelLKB_eqSubst_any (mode := mode) (anchorLvl := anchorLvl)
        (indLvl := indLvl) φ t₁ t₂
      ⟨0, h + 1, .weaken
        (fun γ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
          (fun hm' => (List.mem_cons.mp hm').elim (· ▸ List.mem_cons_of_mem _ List.mem_cons_self)
            (fun h' => by cases h')))
        (fun δ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self) (fun h' => by cases h'))
        p⟩
  | _, _, _, .negL d => let ⟨r, h, p⟩ := fullRelLKB_to_bounded d; ⟨r, h + 1, .negL p⟩
  | _, _, _, .negR d => let ⟨r, h, p⟩ := fullRelLKB_to_bounded d; ⟨r, h + 1, .negR p⟩
  | _, _, _, .conjL d => let ⟨r, h, p⟩ := fullRelLKB_to_bounded d; ⟨r, h + 1, .conjL p⟩
  | _, _, _, .conjR d₁ d₂ =>
      let ⟨r₁, h₁, p₁⟩ := fullRelLKB_to_bounded d₁
      let ⟨r₂, h₂, p₂⟩ := fullRelLKB_to_bounded d₂
      ⟨max r₁ r₂, max h₁ h₂ + 1, .conjR
        ((p₁.mono_rank (Nat.le_max_left _ _)).mono_height (Nat.le_max_left _ _))
        ((p₂.mono_rank (Nat.le_max_right _ _)).mono_height (Nat.le_max_right _ _))⟩
  | _, _, _, .disjL d₁ d₂ =>
      let ⟨r₁, h₁, p₁⟩ := fullRelLKB_to_bounded d₁
      let ⟨r₂, h₂, p₂⟩ := fullRelLKB_to_bounded d₂
      ⟨max r₁ r₂, max h₁ h₂ + 1, .disjL
        ((p₁.mono_rank (Nat.le_max_left _ _)).mono_height (Nat.le_max_left _ _))
        ((p₂.mono_rank (Nat.le_max_right _ _)).mono_height (Nat.le_max_right _ _))⟩
  | _, _, _, .disjR d => let ⟨r, h, p⟩ := fullRelLKB_to_bounded d; ⟨r, h + 1, .disjR p⟩
  | _, _, _, .implL d₁ d₂ =>
      let ⟨r₁, h₁, p₁⟩ := fullRelLKB_to_bounded d₁
      let ⟨r₂, h₂, p₂⟩ := fullRelLKB_to_bounded d₂
      ⟨max r₁ r₂, max h₁ h₂ + 1, .implL
        ((p₁.mono_rank (Nat.le_max_left _ _)).mono_height (Nat.le_max_left _ _))
        ((p₂.mono_rank (Nat.le_max_right _ _)).mono_height (Nat.le_max_right _ _))⟩
  | _, _, _, .implR d => let ⟨r, h, p⟩ := fullRelLKB_to_bounded d; ⟨r, h + 1, .implR p⟩
  | _, _, _, .cut A d₁ d₂ =>
      let ⟨r₁, h₁, p₁⟩ := fullRelLKB_to_bounded d₁
      let ⟨r₂, h₂, p₂⟩ := fullRelLKB_to_bounded d₂
      let r := max (max r₁ r₂) (relFormRank A + 1)
      ⟨r, max h₁ h₂ + 1, .cut A
        (Or.inr (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)))
        ((p₁.mono_rank (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))).mono_height
          (Nat.le_max_left _ _))
        ((p₂.mono_rank (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))).mono_height
          (Nat.le_max_right _ _))⟩
  | _, _, _, .exBL d => let ⟨r, h, p⟩ := fullRelLKB_to_bounded d; ⟨r, h + 1, .exBL p⟩
  | _, _, _, .exBR u d₁ d₂ =>
      let ⟨r₁, h₁, p₁⟩ := fullRelLKB_to_bounded d₁
      let ⟨r₂, h₂, p₂⟩ := fullRelLKB_to_bounded d₂
      ⟨max r₁ r₂, max h₁ h₂ + 1, .exBR u
        ((p₁.mono_rank (Nat.le_max_left _ _)).mono_height (Nat.le_max_left _ _))
        ((p₂.mono_rank (Nat.le_max_right _ _)).mono_height (Nat.le_max_right _ _))⟩
  | _, _, _, .allBL u d₁ d₂ =>
      let ⟨r₁, h₁, p₁⟩ := fullRelLKB_to_bounded d₁
      let ⟨r₂, h₂, p₂⟩ := fullRelLKB_to_bounded d₂
      ⟨max r₁ r₂, max h₁ h₂ + 1, .allBL u
        ((p₁.mono_rank (Nat.le_max_left _ _)).mono_height (Nat.le_max_left _ _))
        ((p₂.mono_rank (Nat.le_max_right _ _)).mono_height (Nat.le_max_right _ _))⟩
  | _, _, _, .allBR d => let ⟨r, h, p⟩ := fullRelLKB_to_bounded d; ⟨r, h + 1, .allBR p⟩
  | _, _, _, .exSharpL d => let ⟨r, h, p⟩ := fullRelLKB_to_bounded d; ⟨r, h + 1, .exSharpL p⟩
  | _, _, _, .exSharpR u d₁ d₂ =>
      let ⟨r₁, h₁, p₁⟩ := fullRelLKB_to_bounded d₁
      let ⟨r₂, h₂, p₂⟩ := fullRelLKB_to_bounded d₂
      ⟨max r₁ r₂, max h₁ h₂ + 1, .exSharpR u
        ((p₁.mono_rank (Nat.le_max_left _ _)).mono_height (Nat.le_max_left _ _))
        ((p₂.mono_rank (Nat.le_max_right _ _)).mono_height (Nat.le_max_right _ _))⟩
  | _, _, _, .allSharpL u d₁ d₂ =>
      let ⟨r₁, h₁, p₁⟩ := fullRelLKB_to_bounded d₁
      let ⟨r₂, h₂, p₂⟩ := fullRelLKB_to_bounded d₂
      ⟨max r₁ r₂, max h₁ h₂ + 1, .allSharpL u
        ((p₁.mono_rank (Nat.le_max_left _ _)).mono_height (Nat.le_max_left _ _))
        ((p₂.mono_rank (Nat.le_max_right _ _)).mono_height (Nat.le_max_right _ _))⟩
  | _, _, _, .allSharpR d => let ⟨r, h, p⟩ := fullRelLKB_to_bounded d; ⟨r, h + 1, .allSharpR p⟩
  | _, _, _, .pind φ t hm hφ d₀ ds =>
      let ⟨r₁, h₁, p₁⟩ := fullRelLKB_to_bounded d₀
      let ⟨r₂, h₂, p₂⟩ := fullRelLKB_to_bounded ds
      ⟨max r₁ r₂, max h₁ h₂ + 1, .pind φ t hm hφ
        ((p₁.mono_rank (Nat.le_max_left _ _)).mono_height (Nat.le_max_left _ _))
        ((p₂.mono_rank (Nat.le_max_right _ _)).mono_height (Nat.le_max_right _ _))⟩
  | _, _, _, .ind φ t hm hφ d₀ ds =>
      let ⟨r₁, h₁, p₁⟩ := fullRelLKB_to_bounded d₀
      let ⟨r₂, h₂, p₂⟩ := fullRelLKB_to_bounded ds
      ⟨max r₁ r₂, max h₁ h₂ + 1, .ind φ t hm hφ
        ((p₁.mono_rank (Nat.le_max_left _ _)).mono_height (Nat.le_max_left _ _))
        ((p₂.mono_rank (Nat.le_max_right _ _)).mono_height (Nat.le_max_right _ _))⟩

/-! ## Section 3: Gentzen–Buss Mix & Arbitrary-Level Free-Cut Elimination -/

private def HasRelLKBProofBound.weaken {mode : IndMode} {anchorLvl indLvl r ctx : Nat}
    {Γ₁ Γ₂ Δ₁ Δ₂ : List (RelBussForm ctx)} (hΓ : ∀ γ ∈ Γ₁, γ ∈ Γ₂)
    (hΔ : ∀ δ ∈ Δ₁, δ ∈ Δ₂) (d : HasRelLKBProofBound mode anchorLvl indLvl r Γ₁ Δ₁) :
    HasRelLKBProofBound mode anchorLvl indLvl r Γ₂ Δ₂ :=
  ⟨d.1 + 1, .weaken hΓ hΔ d.2⟩

private def HasRelLKBProofBound.negL {mode : IndMode} {anchorLvl indLvl r ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} {φ : RelBussForm ctx}
    (d : HasRelLKBProofBound mode anchorLvl indLvl r Γ (φ :: Δ)) :
    HasRelLKBProofBound mode anchorLvl indLvl r (.neg φ :: Γ) Δ :=
  ⟨d.1 + 1, .negL d.2⟩

private def HasRelLKBProofBound.negR {mode : IndMode} {anchorLvl indLvl r ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} {φ : RelBussForm ctx}
    (d : HasRelLKBProofBound mode anchorLvl indLvl r (φ :: Γ) Δ) :
    HasRelLKBProofBound mode anchorLvl indLvl r Γ (.neg φ :: Δ) :=
  ⟨d.1 + 1, .negR d.2⟩

private def HasRelLKBProofBound.conjL {mode : IndMode} {anchorLvl indLvl r ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} {φ ψ : RelBussForm ctx}
    (d : HasRelLKBProofBound mode anchorLvl indLvl r (φ :: ψ :: Γ) Δ) :
    HasRelLKBProofBound mode anchorLvl indLvl r (.conj φ ψ :: Γ) Δ :=
  ⟨d.1 + 1, .conjL d.2⟩

private def HasRelLKBProofBound.conjR {mode : IndMode} {anchorLvl indLvl r ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} {φ ψ : RelBussForm ctx}
    (d₁ : HasRelLKBProofBound mode anchorLvl indLvl r Γ (φ :: Δ))
    (d₂ : HasRelLKBProofBound mode anchorLvl indLvl r Γ (ψ :: Δ)) :
    HasRelLKBProofBound mode anchorLvl indLvl r Γ (.conj φ ψ :: Δ) :=
  ⟨max d₁.1 d₂.1 + 1, .conjR (d₁.2.mono_height (Nat.le_max_left _ _))
    (d₂.2.mono_height (Nat.le_max_right _ _))⟩

private def HasRelLKBProofBound.disjL {mode : IndMode} {anchorLvl indLvl r ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} {φ ψ : RelBussForm ctx}
    (d₁ : HasRelLKBProofBound mode anchorLvl indLvl r (φ :: Γ) Δ)
    (d₂ : HasRelLKBProofBound mode anchorLvl indLvl r (ψ :: Γ) Δ) :
    HasRelLKBProofBound mode anchorLvl indLvl r (.disj φ ψ :: Γ) Δ :=
  ⟨max d₁.1 d₂.1 + 1, .disjL (d₁.2.mono_height (Nat.le_max_left _ _))
    (d₂.2.mono_height (Nat.le_max_right _ _))⟩

private def HasRelLKBProofBound.disjR {mode : IndMode} {anchorLvl indLvl r ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} {φ ψ : RelBussForm ctx}
    (d : HasRelLKBProofBound mode anchorLvl indLvl r Γ (φ :: ψ :: Δ)) :
    HasRelLKBProofBound mode anchorLvl indLvl r Γ (.disj φ ψ :: Δ) :=
  ⟨d.1 + 1, .disjR d.2⟩

private def HasRelLKBProofBound.implL {mode : IndMode} {anchorLvl indLvl r ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} {φ ψ : RelBussForm ctx}
    (d₁ : HasRelLKBProofBound mode anchorLvl indLvl r Γ (φ :: Δ))
    (d₂ : HasRelLKBProofBound mode anchorLvl indLvl r (ψ :: Γ) Δ) :
    HasRelLKBProofBound mode anchorLvl indLvl r (.impl φ ψ :: Γ) Δ :=
  ⟨max d₁.1 d₂.1 + 1, .implL (d₁.2.mono_height (Nat.le_max_left _ _))
    (d₂.2.mono_height (Nat.le_max_right _ _))⟩

private def HasRelLKBProofBound.implR {mode : IndMode} {anchorLvl indLvl r ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} {φ ψ : RelBussForm ctx}
    (d : HasRelLKBProofBound mode anchorLvl indLvl r (φ :: Γ) (ψ :: Δ)) :
    HasRelLKBProofBound mode anchorLvl indLvl r Γ (.impl φ ψ :: Δ) :=
  ⟨d.1 + 1, .implR d.2⟩

private def HasRelLKBProofBound.cut {mode : IndMode} {anchorLvl indLvl r ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} (A : RelBussForm ctx)
    (hA : IsRelSigmaKb anchorLvl A = true ∨ relFormRank A < r)
    (d₁ : HasRelLKBProofBound mode anchorLvl indLvl r Γ (A :: Δ))
    (d₂ : HasRelLKBProofBound mode anchorLvl indLvl r (A :: Γ) Δ) :
    HasRelLKBProofBound mode anchorLvl indLvl r Γ Δ :=
  ⟨max d₁.1 d₂.1 + 1, .cut A hA (d₁.2.mono_height (Nat.le_max_left _ _))
    (d₂.2.mono_height (Nat.le_max_right _ _))⟩

private def HasRelLKBProofBound.exBL {mode : IndMode} {anchorLvl indLvl r ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} {t : RelPV1Term ctx} {φ : RelBussForm (ctx + 1)}
    (d : HasRelLKBProofBound mode anchorLvl indLvl r
      (.le (.var 0) (t.rename Fin.succ) :: φ :: Γ.map (·.rename Fin.succ))
      (Δ.map (·.rename Fin.succ))) :
    HasRelLKBProofBound mode anchorLvl indLvl r (.exB t φ :: Γ) Δ :=
  ⟨d.1 + 1, .exBL d.2⟩

private def HasRelLKBProofBound.exBR {mode : IndMode} {anchorLvl indLvl r ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} {t : RelPV1Term ctx} {φ : RelBussForm (ctx + 1)}
    (u : RelPV1Term ctx) (d₁ : HasRelLKBProofBound mode anchorLvl indLvl r Γ (.le u t :: Δ))
    (d₂ : HasRelLKBProofBound mode anchorLvl indLvl r Γ (φ.subst (relSubstOne u) :: Δ)) :
    HasRelLKBProofBound mode anchorLvl indLvl r Γ (.exB t φ :: Δ) :=
  ⟨max d₁.1 d₂.1 + 1, .exBR u (d₁.2.mono_height (Nat.le_max_left _ _))
    (d₂.2.mono_height (Nat.le_max_right _ _))⟩

private def HasRelLKBProofBound.allBL {mode : IndMode} {anchorLvl indLvl r ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} {t : RelPV1Term ctx} {φ : RelBussForm (ctx + 1)}
    (u : RelPV1Term ctx) (d₁ : HasRelLKBProofBound mode anchorLvl indLvl r Γ (.le u t :: Δ))
    (d₂ : HasRelLKBProofBound mode anchorLvl indLvl r (φ.subst (relSubstOne u) :: Γ) Δ) :
    HasRelLKBProofBound mode anchorLvl indLvl r (.allB t φ :: Γ) Δ :=
  ⟨max d₁.1 d₂.1 + 1, .allBL u (d₁.2.mono_height (Nat.le_max_left _ _))
    (d₂.2.mono_height (Nat.le_max_right _ _))⟩

private def HasRelLKBProofBound.allBR {mode : IndMode} {anchorLvl indLvl r ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} {t : RelPV1Term ctx} {φ : RelBussForm (ctx + 1)}
    (d : HasRelLKBProofBound mode anchorLvl indLvl r
      (.le (.var 0) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
      (φ :: Δ.map (·.rename Fin.succ))) :
    HasRelLKBProofBound mode anchorLvl indLvl r Γ (.allB t φ :: Δ) :=
  ⟨d.1 + 1, .allBR d.2⟩

private def HasRelLKBProofBound.exSharpL {mode : IndMode} {anchorLvl indLvl r ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} {t : RelPV1Term ctx} {φ : RelBussForm (ctx + 1)}
    (d : HasRelLKBProofBound mode anchorLvl indLvl r
      (.le (.var 0) (relBitLenTerm (t.rename Fin.succ)) :: φ :: Γ.map (·.rename Fin.succ))
      (Δ.map (·.rename Fin.succ))) :
    HasRelLKBProofBound mode anchorLvl indLvl r (.exSharp t φ :: Γ) Δ :=
  ⟨d.1 + 1, .exSharpL d.2⟩

private def HasRelLKBProofBound.exSharpR {mode : IndMode} {anchorLvl indLvl r ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} {t : RelPV1Term ctx} {φ : RelBussForm (ctx + 1)}
    (u : RelPV1Term ctx)
    (d₁ : HasRelLKBProofBound mode anchorLvl indLvl r Γ (.le u (relBitLenTerm t) :: Δ))
    (d₂ : HasRelLKBProofBound mode anchorLvl indLvl r Γ (φ.subst (relSubstOne u) :: Δ)) :
    HasRelLKBProofBound mode anchorLvl indLvl r Γ (.exSharp t φ :: Δ) :=
  ⟨max d₁.1 d₂.1 + 1, .exSharpR u (d₁.2.mono_height (Nat.le_max_left _ _))
    (d₂.2.mono_height (Nat.le_max_right _ _))⟩

private def HasRelLKBProofBound.allSharpL {mode : IndMode} {anchorLvl indLvl r ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} {t : RelPV1Term ctx} {φ : RelBussForm (ctx + 1)}
    (u : RelPV1Term ctx)
    (d₁ : HasRelLKBProofBound mode anchorLvl indLvl r Γ (.le u (relBitLenTerm t) :: Δ))
    (d₂ : HasRelLKBProofBound mode anchorLvl indLvl r (φ.subst (relSubstOne u) :: Γ) Δ) :
    HasRelLKBProofBound mode anchorLvl indLvl r (.allSharp t φ :: Γ) Δ :=
  ⟨max d₁.1 d₂.1 + 1, .allSharpL u (d₁.2.mono_height (Nat.le_max_left _ _))
    (d₂.2.mono_height (Nat.le_max_right _ _))⟩

private def HasRelLKBProofBound.allSharpR {mode : IndMode} {anchorLvl indLvl r ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} {t : RelPV1Term ctx} {φ : RelBussForm (ctx + 1)}
    (d : HasRelLKBProofBound mode anchorLvl indLvl r
      (.le (.var 0) (relBitLenTerm (t.rename Fin.succ)) :: Γ.map (·.rename Fin.succ))
      (φ :: Δ.map (·.rename Fin.succ))) :
    HasRelLKBProofBound mode anchorLvl indLvl r Γ (.allSharp t φ :: Δ) :=
  ⟨d.1 + 1, .allSharpR d.2⟩

private def HasRelLKBProofBound.pind {mode : IndMode} {anchorLvl indLvl r ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} (φ : RelBussForm (ctx + 1)) (t : RelPV1Term ctx)
    (hm : mode = .pind) (hφ : IsRelSigmaKb indLvl φ = true)
    (d₀ : HasRelLKBProofBound mode anchorLvl indLvl r Γ (φ.subst (relSubstOne relZeroTerm) :: Δ))
    (ds : HasRelLKBProofBound mode anchorLvl indLvl r
      (φ.subst (relSubstZeroInPlace (relHalfTerm (.var 0))) :: Γ.map (·.rename Fin.succ))
      (φ :: Δ.map (·.rename Fin.succ))) :
    HasRelLKBProofBound mode anchorLvl indLvl r Γ (φ.subst (relSubstOne t) :: Δ) :=
  ⟨max d₀.1 ds.1 + 1, .pind φ t hm hφ (d₀.2.mono_height (Nat.le_max_left _ _))
    (ds.2.mono_height (Nat.le_max_right _ _))⟩

private def HasRelLKBProofBound.ind {mode : IndMode} {anchorLvl indLvl r ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} (φ : RelBussForm (ctx + 1)) (t : RelPV1Term ctx)
    (hm : mode = .ind) (hφ : IsRelSigmaKb indLvl φ = true)
    (d₀ : HasRelLKBProofBound mode anchorLvl indLvl r Γ (φ.subst (relSubstOne relZeroTerm) :: Δ))
    (ds : HasRelLKBProofBound mode anchorLvl indLvl r
      (φ :: .le (relSuccTerm (.var 0)) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
      (φ.subst (relSubstZeroInPlace (relSuccTerm (.var 0))) :: Δ.map (·.rename Fin.succ))) :
    HasRelLKBProofBound mode anchorLvl indLvl r Γ (φ.subst (relSubstOne t) :: Δ) :=
  ⟨max d₀.1 ds.1 + 1, .ind φ t hm hφ (d₀.2.mono_height (Nat.le_max_left _ _))
    (ds.2.mono_height (Nat.le_max_right _ _))⟩

private def RelRightReduced (mode : IndMode) (anchorLvl indLvl r : Nat) {ctx : Nat}
    (Γ' Δ' : List (RelBussForm ctx)) : RelBussForm ctx → Type
  | .bot | .top | .eq _ _ | .le _ _ => PEmpty
  | .neg φ => HasRelLKBProofBound mode anchorLvl indLvl r (φ :: Γ') Δ'
  | .conj φ ψ =>
      HasRelLKBProofBound mode anchorLvl indLvl r Γ' (φ :: Δ') ×
        HasRelLKBProofBound mode anchorLvl indLvl r Γ' (ψ :: Δ')
  | .disj φ ψ => HasRelLKBProofBound mode anchorLvl indLvl r Γ' (φ :: ψ :: Δ')
  | .impl φ ψ => HasRelLKBProofBound mode anchorLvl indLvl r (φ :: Γ') (ψ :: Δ')
  | .exB t φ => Σ u : RelPV1Term ctx,
      HasRelLKBProofBound mode anchorLvl indLvl r Γ' (.le u t :: Δ') ×
        HasRelLKBProofBound mode anchorLvl indLvl r Γ' (φ.subst (relSubstOne u) :: Δ')
  | .allB t φ => (u : RelPV1Term ctx) →
      HasRelLKBProofBound mode anchorLvl indLvl r (.le u t :: Γ') (φ.subst (relSubstOne u) :: Δ')
  | .exSharp t φ => Σ u : RelPV1Term ctx,
      HasRelLKBProofBound mode anchorLvl indLvl r Γ' (.le u (relBitLenTerm t) :: Δ') ×
        HasRelLKBProofBound mode anchorLvl indLvl r Γ' (φ.subst (relSubstOne u) :: Δ')
  | .allSharp t φ => (u : RelPV1Term ctx) →
      HasRelLKBProofBound mode anchorLvl indLvl r
        (.le u (relBitLenTerm t) :: Γ') (φ.subst (relSubstOne u) :: Δ')

private abbrev RelMixIH (mode : IndMode) (anchorLvl indLvl r s : Nat) : Type :=
  ∀ {c h₁' h₂' : Nat} {B : RelBussForm c},
    h₁' + h₂' < s → IsRelSigmaKb anchorLvl B = false → relFormRank B = r →
    ∀ {G₁ D₁ G₂ D₂ G' D' : List (RelBussForm c)},
      BoundedRelLKBProof mode anchorLvl indLvl r h₁' G₁ D₁ →
      BoundedRelLKBProof mode anchorLvl indLvl r h₂' G₂ D₂ →
      (∀ γ ∈ G₁, γ ∈ G') → (∀ γ ∈ G₂, γ = B ∨ γ ∈ G') →
      (∀ δ ∈ D₁, δ = B ∨ δ ∈ D') → (∀ δ ∈ D₂, δ ∈ D') →
      HasRelLKBProofBound mode anchorLvl indLvl r G' D'

private theorem rel_mem_rename_of_mem {c₁ c₂ : Nat} (ren : Fin c₁ → Fin c₂)
    {l₁ l₂ : List (RelBussForm c₁)} (h : ∀ x ∈ l₁, x ∈ l₂) :
    ∀ y ∈ l₁.map (·.rename ren), y ∈ l₂.map (·.rename ren) := by
  intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact List.mem_map_of_mem (h x hx)

private theorem rel_mem_rename_or_eq {c₁ c₂ : Nat} (ren : Fin c₁ → Fin c₂) {A : RelBussForm c₁}
    {l₁ l₂ : List (RelBussForm c₁)} (h : ∀ x ∈ l₁, x = A ∨ x ∈ l₂) :
    ∀ y ∈ l₁.map (·.rename ren), y = A.rename ren ∨ y ∈ l₂.map (·.rename ren) := by
  intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact (h x hx).elim (fun h1 => Or.inl (h1 ▸ rfl)) (fun h2 => Or.inr (List.mem_map_of_mem h2))

private theorem rel_lt_add_succ_r (a b : Nat) : a + b < a + (b + 1) :=
  Nat.add_lt_add_left (Nat.lt_succ_self b) a

private theorem rel_lt_add_succ_l (a b : Nat) : a + b < (a + 1) + b :=
  Nat.add_lt_add_right (Nat.lt_succ_self a) b

private theorem rel_mix_sub_cons {α : Type*} {a : α} {L₁ L₂ : List α}
    (h : ∀ x ∈ L₁, x ∈ L₂) : ∀ x ∈ L₁, x ∈ a :: L₂ :=
  fun x hx => .tail _ (h x hx)

private theorem rel_mix_cons_sub {α : Type*} {a : α} {L₁ L₂ : List α}
    (h : ∀ x ∈ a :: L₁, x ∈ L₂) : ∀ x ∈ L₁, x ∈ L₂ :=
  fun x hx => h x (.tail _ hx)

private theorem rel_mix_lift {α : Type*} {a : α} {L₁ L₂ : List α}
    (h : ∀ x ∈ L₁, x ∈ L₂) : ∀ x ∈ a :: L₁, x ∈ a :: L₂
  | _, .head _ => .head _
  | _, .tail _ hx => .tail _ (h _ hx)

private theorem rel_mix_cons_eq {α : Type*} {A a : α} {L₁ L₂ : List α}
    (h : ∀ x ∈ a :: L₁, x = A ∨ x ∈ L₂) : ∀ x ∈ L₁, x = A ∨ x ∈ L₂ :=
  fun x hx => h x (.tail _ hx)

private theorem rel_mix_eq_cons {α : Type*} {A a : α} {L₁ L₂ : List α}
    (h : ∀ x ∈ L₁, x = A ∨ x ∈ L₂) : ∀ x ∈ L₁, x = A ∨ x ∈ a :: L₂ :=
  fun x hx => (h x hx).elim Or.inl (fun m => Or.inr (.tail _ m))

private theorem rel_mix_eq_lift {α : Type*} {A a : α} {L₁ L₂ : List α}
    (h : ∀ x ∈ L₁, x = A ∨ x ∈ L₂) : ∀ x ∈ a :: L₁, x = A ∨ x ∈ a :: L₂
  | _, .head _ => Or.inr (.head _)
  | _, .tail _ hx => (h _ hx).elim Or.inl (fun m => Or.inr (.tail _ m))

private theorem rel_mix_head_mem {α : Type*} {a : α} {L : List α}
    (hmem : a ∈ L) : ∀ x ∈ a :: L, x ∈ L
  | _, .head _ => hmem
  | _, .tail _ hx => hx

private def boundedRelLKB_mix_right {mode : IndMode} {anchorLvl indLvl r h₁ h₂ s ctx : Nat}
    {A : RelBussForm ctx}
    (hSum : h₁ + h₂ < s + 1)
    (hA : IsRelSigmaKb anchorLvl A = false) (hRank : relFormRank A = r)
    {Γ₁ Δ₁ Γ₂ Δ₂ Γ' Δ' : List (RelBussForm ctx)}
    (p₁ : BoundedRelLKBProof mode anchorLvl indLvl r h₁ Γ₁ Δ₁)
    (p₂ : BoundedRelLKBProof mode anchorLvl indLvl r h₂ Γ₂ Δ₂)
    (hΓ₁ : ∀ γ ∈ Γ₁, γ ∈ Γ') (hΓ₂ : ∀ γ ∈ Γ₂, γ = A ∨ γ ∈ Γ')
    (hΔ₁ : ∀ δ ∈ Δ₁, δ = A ∨ δ ∈ Δ') (hΔ₂ : ∀ δ ∈ Δ₂, δ ∈ Δ')
    (hIH : RelMixIH mode anchorLvl indLvl r s)
    (hRight : RelRightReduced mode anchorLvl indLvl r Γ' Δ' A) :
    HasRelLKBProofBound mode anchorLvl indLvl r Γ' Δ' := by
  match p₂ with
  | .ax (φ := φ) h1 h2 =>
      if hEq : φ = A then
        subst hEq
        exact ⟨h₁ + 1, .weaken hΓ₁
          (fun δ hδ => (hΔ₁ δ hδ).elim (fun h => h ▸ hΔ₂ _ h2) id) p₁⟩
      else
        exact ⟨0, .ax ((hΓ₂ _ h1).resolve_left hEq) (hΔ₂ _ h2)⟩
  | .basicAx hax hm => exact ⟨0, .basicAx hax (hΔ₂ _ hm)⟩
  | .botL hbot =>
      have hmem : RelBussForm.bot ∈ Γ' := (hΓ₂ _ hbot).resolve_left (fun hEq => by
        rw [← hEq] at hA
        have hS : IsRelSigmaKb anchorLvl (RelBussForm.bot : RelBussForm ctx) = true :=
          isRelSigmaKb_of_isRelSigma0b anchorLvl (φ := RelBussForm.bot) (by rfl)
        rw [hS] at hA; cases hA)
      exact ⟨0, .botL hmem⟩
  | .topR htop => exact ⟨0, .topR (hΔ₂ _ htop)⟩
  | .weaken hΓs hΔs d₂ =>
      exact hIH (Nat.lt_of_succ_le (Nat.le_of_lt_succ hSum)) hA hRank p₁ d₂ hΓ₁
        (fun γ hγ => hΓ₂ γ (hΓs γ hγ)) hΔ₁ (fun δ hδ => hΔ₂ δ (hΔs δ hδ))
  | .eqRefl t hm => exact ⟨0, .eqRefl t (hΔ₂ _ hm)⟩
  | .eqSubst t₁ t₂ φ h0 =>
      have heq1 : RelBussForm.eq t₁ t₂ ∈ Γ' :=
        (hΓ₂ _ List.mem_cons_self).resolve_left (fun hEq => by
          rw [← hEq] at hA
          have hS : IsRelSigmaKb anchorLvl (RelBussForm.eq t₁ t₂) = true :=
            isRelSigmaKb_of_isRelSigma0b anchorLvl (φ := RelBussForm.eq t₁ t₂) (by rfl)
          rw [hS] at hA; cases hA)
      have heq2 : φ.subst (relSubstOne t₁) ∈ Γ' :=
        (hΓ₂ _ (List.mem_cons_of_mem _ List.mem_cons_self)).resolve_left (fun hEq => by
          have hs0 : IsRelSigma0b (φ.subst (relSubstOne t₁)) = true := by
            rw [isRelSigma0b_subst]; exact h0
          rw [← hEq] at hA
          have hS := isRelSigmaKb_of_isRelSigma0b anchorLvl hs0
          rw [hS] at hA; cases hA)
      exact ⟨1, .weaken
        (fun γ hm => (List.mem_cons.mp hm).elim (· ▸ heq1) (fun hm' =>
          (List.mem_cons.mp hm').elim (· ▸ heq2) (fun h' => by cases h')))
        (fun δ hδ => (List.mem_cons.mp hδ).elim (· ▸ hΔ₂ _ List.mem_cons_self)
          (fun h' => by cases h'))
        (.eqSubst (Γ := []) (Δ := []) t₁ t₂ φ h0)⟩
  | .cut B hB d₂a d₂b =>
      have hlt' : _ := Nat.lt_of_succ_le (Nat.le_of_lt_succ hSum)
      have ha := hIH hlt' hA hRank p₁ d₂a hΓ₁ hΓ₂
        (rel_mix_eq_cons hΔ₁) (rel_mix_lift hΔ₂)
      have hb := hIH hlt' hA hRank p₁ d₂b (rel_mix_sub_cons hΓ₁) (rel_mix_eq_lift hΓ₂)
        hΔ₁ hΔ₂
      exact ha.cut B hB hb
  | .pind φ t hm hφ d₂₀ d₂s =>
      have hlt' : _ := Nat.lt_of_succ_le (Nat.le_of_lt_succ hSum)
      have hA' : IsRelSigmaKb anchorLvl (A.rename Fin.succ) = false := by
        rwa [isRelSigmaKb_rename]
      have hR' : relFormRank (A.rename Fin.succ) = r := by rwa [relFormRank_rename]
      have h0 := hIH hlt' hA hRank p₁ d₂₀ hΓ₁ hΓ₂
        (rel_mix_eq_cons hΔ₁) (rel_mix_lift (rel_mix_cons_sub hΔ₂))
      have hs := hIH hlt' hA' hR' (p₁.rename Fin.succ) d₂s
        (rel_mix_sub_cons (rel_mem_rename_of_mem Fin.succ hΓ₁))
        (rel_mix_eq_lift (rel_mem_rename_or_eq Fin.succ hΓ₂))
        (rel_mix_eq_cons (rel_mem_rename_or_eq Fin.succ hΔ₁))
        (rel_mix_lift (rel_mem_rename_of_mem Fin.succ (rel_mix_cons_sub hΔ₂)))
      exact (h0.pind φ t hm hφ hs).weaken (fun _ h => h)
        (rel_mix_head_mem (hΔ₂ _ List.mem_cons_self))
  | .ind φ t hm hφ d₂₀ d₂s =>
      have hlt' : _ := Nat.lt_of_succ_le (Nat.le_of_lt_succ hSum)
      have hA' : IsRelSigmaKb anchorLvl (A.rename Fin.succ) = false := by
        rwa [isRelSigmaKb_rename]
      have hR' : relFormRank (A.rename Fin.succ) = r := by rwa [relFormRank_rename]
      have h0 := hIH hlt' hA hRank p₁ d₂₀ hΓ₁ hΓ₂
        (rel_mix_eq_cons hΔ₁) (rel_mix_lift (rel_mix_cons_sub hΔ₂))
      have hs := hIH hlt' hA' hR' (p₁.rename Fin.succ) d₂s
        (rel_mix_sub_cons (rel_mix_sub_cons (rel_mem_rename_of_mem Fin.succ hΓ₁)))
        (rel_mix_eq_lift (rel_mix_eq_lift (rel_mem_rename_or_eq Fin.succ hΓ₂)))
        (rel_mix_eq_cons (rel_mem_rename_or_eq Fin.succ hΔ₁))
        (rel_mix_lift (rel_mem_rename_of_mem Fin.succ (rel_mix_cons_sub hΔ₂)))
      exact (h0.ind φ t hm hφ hs).weaken (fun _ h => h)
        (rel_mix_head_mem (hΔ₂ _ List.mem_cons_self))
  | .negL (φ := ψ) d₂ =>
      have hm := hIH (Nat.lt_of_succ_le (Nat.le_of_lt_succ hSum)) hA hRank p₁ d₂ hΓ₁
        (rel_mix_cons_eq hΓ₂) (rel_mix_eq_cons hΔ₁) (rel_mix_lift hΔ₂)
      if hEq : RelBussForm.neg ψ = A then
        cases hEq
        exact hm.cut ψ (Or.inr (by rw [← hRank]; exact Nat.lt_succ_self _)) hRight
      else
        exact hm.negL.weaken (rel_mix_head_mem ((hΓ₂ _ List.mem_cons_self).resolve_left hEq))
          (fun _ h => h)
  | .negR d₂ =>
      have hm := hIH (Nat.lt_of_succ_le (Nat.le_of_lt_succ hSum)) hA hRank p₁ d₂
        (rel_mix_sub_cons hΓ₁) (rel_mix_eq_lift hΓ₂) hΔ₁ (rel_mix_cons_sub hΔ₂)
      exact hm.negR.weaken (fun _ h => h) (rel_mix_head_mem (hΔ₂ _ List.mem_cons_self))
  | .conjL (φ := φ) (ψ := ψ) d₂ =>
      have hm := hIH (Nat.lt_of_succ_le (Nat.le_of_lt_succ hSum)) hA hRank p₁ d₂
        (rel_mix_sub_cons (rel_mix_sub_cons hΓ₁))
        (rel_mix_eq_lift (rel_mix_eq_lift (rel_mix_cons_eq hΓ₂))) hΔ₁ hΔ₂
      if hEq : RelBussForm.conj φ ψ = A then
        cases hEq
        have hltφ : relFormRank φ < r := by
          rw [← hRank]; exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
        have hltψ : relFormRank ψ < r := by
          rw [← hRank]; exact Nat.lt_succ_of_le (Nat.le_max_right _ _)
        have hc1 : HasRelLKBProofBound mode anchorLvl indLvl r (ψ :: Γ') Δ' :=
          (hRight.1.weaken (rel_mix_sub_cons (fun _ h => h)) (fun _ h => h)).cut φ (Or.inr hltφ) hm
        exact hRight.2.cut ψ (Or.inr hltψ) hc1
      else
        exact hm.conjL.weaken (rel_mix_head_mem ((hΓ₂ _ List.mem_cons_self).resolve_left hEq))
          (fun _ h => h)
  | .conjR d₂a d₂b =>
      have hlt' : _ := Nat.lt_of_succ_le (Nat.le_of_lt_succ hSum)
      have ha := hIH hlt' hA hRank p₁ d₂a hΓ₁ hΓ₂
        (rel_mix_eq_cons hΔ₁) (rel_mix_lift (rel_mix_cons_sub hΔ₂))
      have hb := hIH hlt' hA hRank p₁ d₂b hΓ₁ hΓ₂
        (rel_mix_eq_cons hΔ₁) (rel_mix_lift (rel_mix_cons_sub hΔ₂))
      exact (ha.conjR hb).weaken (fun _ h => h) (rel_mix_head_mem (hΔ₂ _ List.mem_cons_self))
  | .disjL (φ := φ) (ψ := ψ) d₂a d₂b =>
      have hlt' : _ := Nat.lt_of_succ_le (Nat.le_of_lt_succ hSum)
      have ha := hIH hlt' hA hRank p₁ d₂a (rel_mix_sub_cons hΓ₁)
        (rel_mix_eq_lift (rel_mix_cons_eq hΓ₂)) hΔ₁ hΔ₂
      have hb := hIH hlt' hA hRank p₁ d₂b (rel_mix_sub_cons hΓ₁)
        (rel_mix_eq_lift (rel_mix_cons_eq hΓ₂)) hΔ₁ hΔ₂
      if hEq : RelBussForm.disj φ ψ = A then
        cases hEq
        have hltφ : relFormRank φ < r := by
          rw [← hRank]; exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
        have hltψ : relFormRank ψ < r := by
          rw [← hRank]; exact Nat.lt_succ_of_le (Nat.le_max_right _ _)
        have hc1 : HasRelLKBProofBound mode anchorLvl indLvl r Γ' (ψ :: Δ') :=
          hRight.cut φ (Or.inr hltφ) (ha.weaken (fun _ h => h) (rel_mix_sub_cons (fun _ h => h)))
        exact hc1.cut ψ (Or.inr hltψ) hb
      else
        exact (ha.disjL hb).weaken
          (rel_mix_head_mem ((hΓ₂ _ List.mem_cons_self).resolve_left hEq)) (fun _ h => h)
  | .disjR d₂ =>
      have hm := hIH (Nat.lt_of_succ_le (Nat.le_of_lt_succ hSum)) hA hRank p₁ d₂ hΓ₁ hΓ₂
        (rel_mix_eq_cons (rel_mix_eq_cons hΔ₁))
        (rel_mix_lift (rel_mix_lift (rel_mix_cons_sub hΔ₂)))
      exact hm.disjR.weaken (fun _ h => h) (rel_mix_head_mem (hΔ₂ _ List.mem_cons_self))
  | .implL (φ := φ) (ψ := ψ) d₂a d₂b =>
      have hlt' : _ := Nat.lt_of_succ_le (Nat.le_of_lt_succ hSum)
      have ha := hIH hlt' hA hRank p₁ d₂a hΓ₁ (rel_mix_cons_eq hΓ₂)
        (rel_mix_eq_cons hΔ₁) (rel_mix_lift hΔ₂)
      have hb := hIH hlt' hA hRank p₁ d₂b (rel_mix_sub_cons hΓ₁)
        (rel_mix_eq_lift (rel_mix_cons_eq hΓ₂)) hΔ₁ hΔ₂
      if hEq : RelBussForm.impl φ ψ = A then
        cases hEq
        have hltφ : relFormRank φ < r := by
          rw [← hRank]; exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
        have hltψ : relFormRank ψ < r := by
          rw [← hRank]; exact Nat.lt_succ_of_le (Nat.le_max_right _ _)
        have hc1 : HasRelLKBProofBound mode anchorLvl indLvl r (φ :: Γ') Δ' :=
          hRight.cut ψ (Or.inr hltψ)
            (hb.weaken (fun _ hm => (List.mem_cons.mp hm).elim (· ▸ .head _) (fun h => .tail _ (.tail _ h)))
              (fun _ h => h))
        exact ha.cut φ (Or.inr hltφ) hc1
      else
        exact (ha.implL hb).weaken
          (rel_mix_head_mem ((hΓ₂ _ List.mem_cons_self).resolve_left hEq)) (fun _ h => h)
  | .implR d₂ =>
      have hm := hIH (Nat.lt_of_succ_le (Nat.le_of_lt_succ hSum)) hA hRank p₁ d₂ (rel_mix_sub_cons hΓ₁)
        (rel_mix_eq_lift hΓ₂) (rel_mix_eq_cons hΔ₁) (rel_mix_lift (rel_mix_cons_sub hΔ₂))
      exact hm.implR.weaken (fun _ h => h) (rel_mix_head_mem (hΔ₂ _ List.mem_cons_self))
  | .exBL (t := t) (φ := φ) d₂ =>
      have hA' : IsRelSigmaKb anchorLvl (A.rename Fin.succ) = false := by
        rwa [isRelSigmaKb_rename]
      have hR' : relFormRank (A.rename Fin.succ) = r := by rwa [relFormRank_rename]
      have hm := hIH (Nat.lt_of_succ_le (Nat.le_of_lt_succ hSum)) hA' hR' (p₁.rename Fin.succ) d₂
        (rel_mix_sub_cons (rel_mix_sub_cons (rel_mem_rename_of_mem Fin.succ hΓ₁)))
        (rel_mix_eq_lift (rel_mix_eq_lift (rel_mem_rename_or_eq Fin.succ (rel_mix_cons_eq hΓ₂))))
        (rel_mem_rename_or_eq Fin.succ hΔ₁)
        (rel_mem_rename_of_mem Fin.succ hΔ₂)
      if hEq : RelBussForm.exB t φ = A then
        cases hEq
        obtain ⟨u, dLe, dφ⟩ := hRight
        have hmSub := hm.2.subst (relSubstOne u)
        simp only [List.map_cons, RelBussForm.subst, RelPV1Term.subst, relSubstOne, Fin.cases_zero,
          relPV1Term_substOne_rename', map_relBussForm_substOne_rename_succ] at hmSub
        have hlt : relFormRank (φ.subst (relSubstOne u)) < r := by
          rw [relFormRank_subst, ← hRank]; exact Nat.lt_succ_self _
        have hCutLe : HasRelLKBProofBound mode anchorLvl indLvl r
            (φ.subst (relSubstOne u) :: Γ') Δ' :=
          (dLe.weaken (rel_mix_sub_cons (fun _ h => h)) (fun _ h => h)).cut (.le u t)
            (Or.inl (isRelSigmaKb_of_isRelSigma0b anchorLvl (φ := .le u t) (by rfl)))
            ⟨hm.1, hmSub⟩
        exact dφ.cut (φ.subst (relSubstOne u)) (Or.inr hlt) hCutLe
      else
        exact hm.exBL.weaken (rel_mix_head_mem ((hΓ₂ _ List.mem_cons_self).resolve_left hEq))
          (fun _ h => h)
  | .exBR u d₂a d₂b =>
      have hlt' : _ := Nat.lt_of_succ_le (Nat.le_of_lt_succ hSum)
      have ha := hIH hlt' hA hRank p₁ d₂a hΓ₁ hΓ₂
        (rel_mix_eq_cons hΔ₁) (rel_mix_lift (rel_mix_cons_sub hΔ₂))
      have hb := hIH hlt' hA hRank p₁ d₂b hΓ₁ hΓ₂
        (rel_mix_eq_cons hΔ₁) (rel_mix_lift (rel_mix_cons_sub hΔ₂))
      exact (ha.exBR u hb).weaken (fun _ h => h) (rel_mix_head_mem (hΔ₂ _ List.mem_cons_self))
  | .allBL (t := t) (φ := φ) u d₂a d₂b =>
      have hlt' : _ := Nat.lt_of_succ_le (Nat.le_of_lt_succ hSum)
      have ha := hIH hlt' hA hRank p₁ d₂a hΓ₁ (rel_mix_cons_eq hΓ₂)
        (rel_mix_eq_cons hΔ₁) (rel_mix_lift hΔ₂)
      have hb := hIH hlt' hA hRank p₁ d₂b (rel_mix_sub_cons hΓ₁)
        (rel_mix_eq_lift (rel_mix_cons_eq hΓ₂)) hΔ₁ hΔ₂
      if hEq : RelBussForm.allB t φ = A then
        cases hEq
        have hRightU := hRight u
        have hlt : relFormRank (φ.subst (relSubstOne u)) < r := by
          rw [relFormRank_subst, ← hRank]; exact Nat.lt_succ_self _
        have hCutLe : HasRelLKBProofBound mode anchorLvl indLvl r
            Γ' (φ.subst (relSubstOne u) :: Δ') :=
          (ha.weaken (fun _ h => h)
            (rel_mix_lift (rel_mix_sub_cons (fun _ h => h)))).cut (.le u t)
            (Or.inl (isRelSigmaKb_of_isRelSigma0b anchorLvl (φ := .le u t) (by rfl))) hRightU
        exact hCutLe.cut (φ.subst (relSubstOne u)) (Or.inr hlt) hb
      else
        exact (ha.allBL u hb).weaken
          (rel_mix_head_mem ((hΓ₂ _ List.mem_cons_self).resolve_left hEq)) (fun _ h => h)
  | .allBR d₂ =>
      have hA' : IsRelSigmaKb anchorLvl (A.rename Fin.succ) = false := by
        rwa [isRelSigmaKb_rename]
      have hR' : relFormRank (A.rename Fin.succ) = r := by rwa [relFormRank_rename]
      have hm := hIH (Nat.lt_of_succ_le (Nat.le_of_lt_succ hSum)) hA' hR' (p₁.rename Fin.succ) d₂
        (rel_mix_sub_cons (rel_mem_rename_of_mem Fin.succ hΓ₁))
        (rel_mix_eq_lift (rel_mem_rename_or_eq Fin.succ hΓ₂))
        (rel_mix_eq_cons (rel_mem_rename_or_eq Fin.succ hΔ₁))
        (rel_mix_lift (rel_mem_rename_of_mem Fin.succ (rel_mix_cons_sub hΔ₂)))
      exact hm.allBR.weaken (fun _ h => h) (rel_mix_head_mem (hΔ₂ _ List.mem_cons_self))
  | .exSharpL (t := t) (φ := φ) d₂ =>
      have hA' : IsRelSigmaKb anchorLvl (A.rename Fin.succ) = false := by
        rwa [isRelSigmaKb_rename]
      have hR' : relFormRank (A.rename Fin.succ) = r := by rwa [relFormRank_rename]
      have hm := hIH (Nat.lt_of_succ_le (Nat.le_of_lt_succ hSum)) hA' hR' (p₁.rename Fin.succ) d₂
        (rel_mix_sub_cons (rel_mix_sub_cons (rel_mem_rename_of_mem Fin.succ hΓ₁)))
        (rel_mix_eq_lift (rel_mix_eq_lift (rel_mem_rename_or_eq Fin.succ (rel_mix_cons_eq hΓ₂))))
        (rel_mem_rename_or_eq Fin.succ hΔ₁)
        (rel_mem_rename_of_mem Fin.succ hΔ₂)
      if hEq : RelBussForm.exSharp t φ = A then
        cases hEq
        obtain ⟨u, dLe, dφ⟩ := hRight
        have hmSub := hm.2.subst (relSubstOne u)
        simp only [List.map_cons, RelBussForm.subst, RelPV1Term.subst, relSubstOne, Fin.cases_zero,
          relBitLenTerm_subst, relPV1Term_substOne_rename', map_relBussForm_substOne_rename_succ] at hmSub
        have hlt : relFormRank (φ.subst (relSubstOne u)) < r := by
          rw [relFormRank_subst, ← hRank]; exact Nat.lt_succ_self _
        have hCutLe : HasRelLKBProofBound mode anchorLvl indLvl r
            (φ.subst (relSubstOne u) :: Γ') Δ' :=
          (dLe.weaken (rel_mix_sub_cons (fun _ h => h)) (fun _ h => h)).cut
            (.le u (relBitLenTerm t))
            (Or.inl (isRelSigmaKb_of_isRelSigma0b anchorLvl
              (φ := .le u (relBitLenTerm t)) (by rfl)))
            ⟨hm.1, hmSub⟩
        exact dφ.cut (φ.subst (relSubstOne u)) (Or.inr hlt) hCutLe
      else
        exact hm.exSharpL.weaken (rel_mix_head_mem ((hΓ₂ _ List.mem_cons_self).resolve_left hEq))
          (fun _ h => h)
  | .exSharpR u d₂a d₂b =>
      have hlt' : _ := Nat.lt_of_succ_le (Nat.le_of_lt_succ hSum)
      have ha := hIH hlt' hA hRank p₁ d₂a hΓ₁ hΓ₂
        (rel_mix_eq_cons hΔ₁) (rel_mix_lift (rel_mix_cons_sub hΔ₂))
      have hb := hIH hlt' hA hRank p₁ d₂b hΓ₁ hΓ₂
        (rel_mix_eq_cons hΔ₁) (rel_mix_lift (rel_mix_cons_sub hΔ₂))
      exact (ha.exSharpR u hb).weaken (fun _ h => h) (rel_mix_head_mem (hΔ₂ _ List.mem_cons_self))
  | .allSharpL (t := t) (φ := φ) u d₂a d₂b =>
      have hlt' : _ := Nat.lt_of_succ_le (Nat.le_of_lt_succ hSum)
      have ha := hIH hlt' hA hRank p₁ d₂a hΓ₁ (rel_mix_cons_eq hΓ₂)
        (rel_mix_eq_cons hΔ₁) (rel_mix_lift hΔ₂)
      have hb := hIH hlt' hA hRank p₁ d₂b (rel_mix_sub_cons hΓ₁)
        (rel_mix_eq_lift (rel_mix_cons_eq hΓ₂)) hΔ₁ hΔ₂
      if hEq : RelBussForm.allSharp t φ = A then
        cases hEq
        have hRightU := hRight u
        have hlt : relFormRank (φ.subst (relSubstOne u)) < r := by
          rw [relFormRank_subst, ← hRank]; exact Nat.lt_succ_self _
        have hCutLe : HasRelLKBProofBound mode anchorLvl indLvl r
            Γ' (φ.subst (relSubstOne u) :: Δ') :=
          (ha.weaken (fun _ h => h)
            (rel_mix_lift (rel_mix_sub_cons (fun _ h => h)))).cut
            (.le u (relBitLenTerm t))
            (Or.inl (isRelSigmaKb_of_isRelSigma0b anchorLvl
              (φ := .le u (relBitLenTerm t)) (by rfl)))
            hRightU
        exact hCutLe.cut (φ.subst (relSubstOne u)) (Or.inr hlt) hb
      else
        exact (ha.allSharpL u hb).weaken
          (rel_mix_head_mem ((hΓ₂ _ List.mem_cons_self).resolve_left hEq)) (fun _ h => h)
  | .allSharpR d₂ =>
      have hA' : IsRelSigmaKb anchorLvl (A.rename Fin.succ) = false := by
        rwa [isRelSigmaKb_rename]
      have hR' : relFormRank (A.rename Fin.succ) = r := by rwa [relFormRank_rename]
      have hm := hIH (Nat.lt_of_succ_le (Nat.le_of_lt_succ hSum)) hA' hR' (p₁.rename Fin.succ) d₂
        (rel_mix_sub_cons (rel_mem_rename_of_mem Fin.succ hΓ₁))
        (rel_mix_eq_lift (rel_mem_rename_or_eq Fin.succ hΓ₂))
        (rel_mix_eq_cons (rel_mem_rename_or_eq Fin.succ hΔ₁))
        (rel_mix_lift (rel_mem_rename_of_mem Fin.succ (rel_mix_cons_sub hΔ₂)))
      exact hm.allSharpR.weaken (fun _ h => h) (rel_mix_head_mem (hΔ₂ _ List.mem_cons_self))

/-- Constructive Gentzen–Buss classical mix elimination for unanchored free cuts of rank `r`
in `BoundedRelLKBProof mode anchorLvl indLvl r`. -/
private def boundedRelLKB_mix {mode : IndMode} {anchorLvl indLvl r : Nat}
    (hInd : indLvl ≤ anchorLvl) :
    ∀ (s : Nat) {ctx h₁ h₂ : Nat} {A : RelBussForm ctx},
      h₁ + h₂ < s → IsRelSigmaKb anchorLvl A = false → relFormRank A = r →
      {Γ₁ Δ₁ Γ₂ Δ₂ Γ' Δ' : List (RelBussForm ctx)} →
      BoundedRelLKBProof mode anchorLvl indLvl r h₁ Γ₁ Δ₁ →
      BoundedRelLKBProof mode anchorLvl indLvl r h₂ Γ₂ Δ₂ →
      (∀ γ ∈ Γ₁, γ ∈ Γ') → (∀ γ ∈ Γ₂, γ = A ∨ γ ∈ Γ') →
      (∀ δ ∈ Δ₁, δ = A ∨ δ ∈ Δ') → (∀ δ ∈ Δ₂, δ ∈ Δ') →
      HasRelLKBProofBound mode anchorLvl indLvl r Γ' Δ'
  | 0, _, _, _, _, hSum, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
      False.elim (Nat.not_lt_zero _ hSum)
  | s + 1, ctx, h₁, h₂, A, hSum, hA, hRank, Γ₁, Δ₁, Γ₂, Δ₂, Γ', Δ', p₁, p₂, hΓ₁, hΓ₂, hΔ₁, hΔ₂ =>
      let hIH : RelMixIH mode anchorLvl indLvl r s := fun hlt =>
        boundedRelLKB_mix hInd s hlt
      match p₁ with
      | .ax (φ := φ) h1 h2 =>
          if hEq : φ = A then
            by
              subst hEq
              exact ⟨h₂ + 1, .weaken
                (fun γ hγ => (hΓ₂ γ hγ).elim (fun h => h ▸ hΓ₁ _ h1) id) hΔ₂ p₂⟩
          else
            ⟨0, .ax (hΓ₁ _ h1) ((hΔ₁ _ h2).resolve_left hEq)⟩
      | .basicAx (φ := φ) hax hm =>
          have hmem : φ ∈ Δ' := (hΔ₁ _ hm).resolve_left (fun hEq => by
            rw [← hEq] at hA
            have hS := isRelSigmaKb_of_isRelSigma0b anchorLvl (relHierAx_isRelSigma0b hax)
            rw [hS] at hA; cases hA)
          ⟨0, .basicAx hax hmem⟩
      | .botL hbot => ⟨0, .botL (hΓ₁ _ hbot)⟩
      | .topR htop =>
          have hmem : RelBussForm.top ∈ Δ' := (hΔ₁ _ htop).resolve_left (fun hEq => by
            rw [← hEq] at hA
            have hS : IsRelSigmaKb anchorLvl (RelBussForm.top : RelBussForm ctx) = true :=
              isRelSigmaKb_of_isRelSigma0b anchorLvl (φ := RelBussForm.top) (by rfl)
            rw [hS] at hA; cases hA)
          ⟨0, .topR hmem⟩
      | .weaken hΓs hΔs d₁ =>
          hIH (by omega) hA hRank d₁ p₂
            (fun γ hγ => hΓ₁ γ (hΓs γ hγ)) hΓ₂ (fun δ hδ => hΔ₁ δ (hΔs δ hδ)) hΔ₂
      | .eqRefl t hm =>
          have hmem : RelBussForm.eq t t ∈ Δ' := (hΔ₁ _ hm).resolve_left (fun hEq => by
            rw [← hEq] at hA
            have hS : IsRelSigmaKb anchorLvl (RelBussForm.eq t t) = true :=
              isRelSigmaKb_of_isRelSigma0b anchorLvl (φ := RelBussForm.eq t t) (by rfl)
            rw [hS] at hA; cases hA)
          ⟨0, .eqRefl t hmem⟩
      | .eqSubst t₁ t₂ φ h0 =>
          have heq1 : RelBussForm.eq t₁ t₂ ∈ Γ' := hΓ₁ _ List.mem_cons_self
          have heq2 : φ.subst (relSubstOne t₁) ∈ Γ' :=
            hΓ₁ _ (List.mem_cons_of_mem _ List.mem_cons_self)
          have hmem : φ.subst (relSubstOne t₂) ∈ Δ' :=
            (hΔ₁ _ List.mem_cons_self).resolve_left (fun hEq => by
              have hs0 : IsRelSigma0b (φ.subst (relSubstOne t₂)) = true := by
                rw [isRelSigma0b_subst]; exact h0
              rw [← hEq] at hA
              have hS := isRelSigmaKb_of_isRelSigma0b anchorLvl hs0
              rw [hS] at hA; cases hA)
          ⟨1, .weaken
            (fun γ hm => (List.mem_cons.mp hm).elim (· ▸ heq1) (fun hm' =>
              (List.mem_cons.mp hm').elim (· ▸ heq2) (fun h' => by cases h')))
            (fun δ hm => (List.mem_cons.mp hm).elim (· ▸ hmem) (fun h' => by cases h'))
            (.eqSubst (Γ := []) (Δ := []) t₁ t₂ φ h0)⟩
      | .negL d₁ =>
          have hm := hIH (by omega) hA hRank d₁ p₂
            (rel_mix_cons_sub hΓ₁) hΓ₂ (rel_mix_eq_lift hΔ₁) (rel_mix_sub_cons hΔ₂)
          hm.negL.weaken (rel_mix_head_mem (hΓ₁ _ List.mem_cons_self)) (fun _ h => h)
      | .negR (φ := φ) d₁ =>
          have hm := hIH (by omega) hA hRank d₁ p₂
            (rel_mix_lift hΓ₁) (rel_mix_eq_cons hΓ₂) (rel_mix_cons_eq hΔ₁) hΔ₂
          if hEq : RelBussForm.neg φ = A then
            by
              cases hEq
              exact boundedRelLKB_mix_right hSum hA hRank (.negR d₁) p₂ hΓ₁ hΓ₂ hΔ₁ hΔ₂ hIH hm
          else
            hm.negR.weaken (fun _ h => h)
              (rel_mix_head_mem ((hΔ₁ _ List.mem_cons_self).resolve_left hEq))
      | .conjL d₁ =>
          have hm := hIH (by omega) hA hRank d₁ p₂
            (rel_mix_lift (rel_mix_lift (rel_mix_cons_sub hΓ₁)))
            (rel_mix_eq_cons (rel_mix_eq_cons hΓ₂)) hΔ₁ hΔ₂
          hm.conjL.weaken (rel_mix_head_mem (hΓ₁ _ List.mem_cons_self)) (fun _ h => h)
      | .conjR (φ := φ) (ψ := ψ) d₁a d₁b =>
          have hlt' : _ := by omega
          have ha := hIH hlt' hA hRank d₁a p₂ hΓ₁ hΓ₂
            (rel_mix_eq_lift (rel_mix_cons_eq hΔ₁)) (rel_mix_sub_cons hΔ₂)
          have hb := hIH hlt' hA hRank d₁b p₂ hΓ₁ hΓ₂
            (rel_mix_eq_lift (rel_mix_cons_eq hΔ₁)) (rel_mix_sub_cons hΔ₂)
          if hEq : RelBussForm.conj φ ψ = A then
            by
              cases hEq
              exact boundedRelLKB_mix_right hSum hA hRank (.conjR d₁a d₁b) p₂
                hΓ₁ hΓ₂ hΔ₁ hΔ₂ hIH ⟨ha, hb⟩
          else
            (ha.conjR hb).weaken (fun _ h => h)
              (rel_mix_head_mem ((hΔ₁ _ List.mem_cons_self).resolve_left hEq))
      | .disjL d₁a d₁b =>
          have hlt' : _ := by omega
          have ha := hIH hlt' hA hRank d₁a p₂
            (rel_mix_lift (rel_mix_cons_sub hΓ₁)) (rel_mix_eq_cons hΓ₂) hΔ₁ hΔ₂
          have hb := hIH hlt' hA hRank d₁b p₂
            (rel_mix_lift (rel_mix_cons_sub hΓ₁)) (rel_mix_eq_cons hΓ₂) hΔ₁ hΔ₂
          (ha.disjL hb).weaken (rel_mix_head_mem (hΓ₁ _ List.mem_cons_self)) (fun _ h => h)
      | .disjR (φ := φ) (ψ := ψ) d₁ =>
          have hm := hIH (by omega) hA hRank d₁ p₂ hΓ₁ hΓ₂
            (rel_mix_eq_lift (rel_mix_eq_lift (rel_mix_cons_eq hΔ₁)))
            (rel_mix_sub_cons (rel_mix_sub_cons hΔ₂))
          if hEq : RelBussForm.disj φ ψ = A then
            by
              cases hEq
              exact boundedRelLKB_mix_right hSum hA hRank (.disjR d₁) p₂ hΓ₁ hΓ₂ hΔ₁ hΔ₂ hIH hm
          else
            hm.disjR.weaken (fun _ h => h)
              (rel_mix_head_mem ((hΔ₁ _ List.mem_cons_self).resolve_left hEq))
      | .implL d₁a d₁b =>
          have hlt' : _ := by omega
          have ha := hIH hlt' hA hRank d₁a p₂
            (rel_mix_cons_sub hΓ₁) hΓ₂ (rel_mix_eq_lift hΔ₁) (rel_mix_sub_cons hΔ₂)
          have hb := hIH hlt' hA hRank d₁b p₂
            (rel_mix_lift (rel_mix_cons_sub hΓ₁)) (rel_mix_eq_cons hΓ₂) hΔ₁ hΔ₂
          (ha.implL hb).weaken (rel_mix_head_mem (hΓ₁ _ List.mem_cons_self)) (fun _ h => h)
      | .implR (φ := φ) (ψ := ψ) d₁ =>
          have hm := hIH (by omega) hA hRank d₁ p₂
            (rel_mix_lift hΓ₁) (rel_mix_eq_cons hΓ₂)
            (rel_mix_eq_lift (rel_mix_cons_eq hΔ₁)) (rel_mix_sub_cons hΔ₂)
          if hEq : RelBussForm.impl φ ψ = A then
            by
              cases hEq
              exact boundedRelLKB_mix_right hSum hA hRank (.implR d₁) p₂ hΓ₁ hΓ₂ hΔ₁ hΔ₂ hIH hm
          else
            hm.implR.weaken (fun _ h => h)
              (rel_mix_head_mem ((hΔ₁ _ List.mem_cons_self).resolve_left hEq))
      | .cut B hB d₁a d₁b =>
          have hlt' : _ := by omega
          have ha := hIH hlt' hA hRank d₁a p₂ hΓ₁ hΓ₂
            (rel_mix_eq_lift hΔ₁) (rel_mix_sub_cons hΔ₂)
          have hb := hIH hlt' hA hRank d₁b p₂
            (rel_mix_lift hΓ₁) (rel_mix_eq_cons hΓ₂) hΔ₁ hΔ₂
          ha.cut B hB hb
      | .exBL d₁ =>
          have hA' : IsRelSigmaKb anchorLvl (A.rename Fin.succ) = false := by
            rwa [isRelSigmaKb_rename]
          have hR' : relFormRank (A.rename Fin.succ) = r := by rwa [relFormRank_rename]
          have hm := hIH (by omega) hA' hR' d₁ (p₂.rename Fin.succ)
            (rel_mix_lift (rel_mix_lift (rel_mem_rename_of_mem Fin.succ (rel_mix_cons_sub hΓ₁))))
            (rel_mix_eq_cons (rel_mix_eq_cons (rel_mem_rename_or_eq Fin.succ hΓ₂)))
            (rel_mem_rename_or_eq Fin.succ hΔ₁)
            (rel_mem_rename_of_mem Fin.succ hΔ₂)
          hm.exBL.weaken (rel_mix_head_mem (hΓ₁ _ List.mem_cons_self)) (fun _ h => h)
      | .exBR (t := t) (φ := φ) u d₁a d₁b =>
          have hlt' : _ := by omega
          have ha := hIH hlt' hA hRank d₁a p₂ hΓ₁ hΓ₂
            (rel_mix_eq_lift (rel_mix_cons_eq hΔ₁)) (rel_mix_sub_cons hΔ₂)
          have hb := hIH hlt' hA hRank d₁b p₂ hΓ₁ hΓ₂
            (rel_mix_eq_lift (rel_mix_cons_eq hΔ₁)) (rel_mix_sub_cons hΔ₂)
          if hEq : RelBussForm.exB t φ = A then
            by
              cases hEq
              exact boundedRelLKB_mix_right hSum hA hRank (.exBR u d₁a d₁b) p₂
                hΓ₁ hΓ₂ hΔ₁ hΔ₂ hIH ⟨u, ha, hb⟩
          else
            (ha.exBR u hb).weaken (fun _ h => h)
              (rel_mix_head_mem ((hΔ₁ _ List.mem_cons_self).resolve_left hEq))
      | .allBL u d₁a d₁b =>
          have hlt' : _ := by omega
          have ha := hIH hlt' hA hRank d₁a p₂
            (rel_mix_cons_sub hΓ₁) hΓ₂ (rel_mix_eq_lift hΔ₁) (rel_mix_sub_cons hΔ₂)
          have hb := hIH hlt' hA hRank d₁b p₂
            (rel_mix_lift (rel_mix_cons_sub hΓ₁)) (rel_mix_eq_cons hΓ₂) hΔ₁ hΔ₂
          (ha.allBL u hb).weaken (rel_mix_head_mem (hΓ₁ _ List.mem_cons_self)) (fun _ h => h)
      | .allBR (t := t) (φ := φ) d₁ =>
          if hEq : RelBussForm.allB t φ = A then
            by
              cases hEq
              refine boundedRelLKB_mix_right hSum hA hRank (.allBR d₁) p₂ hΓ₁ hΓ₂ hΔ₁ hΔ₂ hIH
                (fun u => ?_)
              have d₁Sub := d₁.subst (relSubstOne u)
              simp only [List.map_cons, RelBussForm.subst, RelPV1Term.subst, relSubstOne,
                Fin.cases_zero, relPV1Term_substOne_rename',
                map_relBussForm_substOne_rename_succ] at d₁Sub
              exact hIH (by omega) hA hRank d₁Sub p₂
                (rel_mix_lift hΓ₁) (rel_mix_eq_cons hΓ₂)
                (rel_mix_eq_lift (rel_mix_cons_eq hΔ₁)) (rel_mix_sub_cons hΔ₂)
          else
            have hA' : IsRelSigmaKb anchorLvl (A.rename Fin.succ) = false := by
              rwa [isRelSigmaKb_rename]
            have hR' : relFormRank (A.rename Fin.succ) = r := by rwa [relFormRank_rename]
            have hm := hIH (by omega) hA' hR' d₁
              (p₂.rename Fin.succ)
              (rel_mix_lift (rel_mem_rename_of_mem Fin.succ hΓ₁))
              (rel_mix_eq_cons (rel_mem_rename_or_eq Fin.succ hΓ₂))
              (rel_mix_eq_lift (rel_mem_rename_or_eq Fin.succ (rel_mix_cons_eq hΔ₁)))
              (rel_mix_sub_cons (rel_mem_rename_of_mem Fin.succ hΔ₂))
            hm.allBR.weaken (fun _ h => h)
              (rel_mix_head_mem ((hΔ₁ _ List.mem_cons_self).resolve_left hEq))
      | .exSharpL d₁ =>
          have hA' : IsRelSigmaKb anchorLvl (A.rename Fin.succ) = false := by
            rwa [isRelSigmaKb_rename]
          have hR' : relFormRank (A.rename Fin.succ) = r := by rwa [relFormRank_rename]
          have hm := hIH (by omega) hA' hR' d₁ (p₂.rename Fin.succ)
            (rel_mix_lift (rel_mix_lift (rel_mem_rename_of_mem Fin.succ (rel_mix_cons_sub hΓ₁))))
            (rel_mix_eq_cons (rel_mix_eq_cons (rel_mem_rename_or_eq Fin.succ hΓ₂)))
            (rel_mem_rename_or_eq Fin.succ hΔ₁)
            (rel_mem_rename_of_mem Fin.succ hΔ₂)
          hm.exSharpL.weaken (rel_mix_head_mem (hΓ₁ _ List.mem_cons_self)) (fun _ h => h)
      | .exSharpR (t := t) (φ := φ) u d₁a d₁b =>
          have hlt' : _ := by omega
          have ha := hIH hlt' hA hRank d₁a p₂ hΓ₁ hΓ₂
            (rel_mix_eq_lift (rel_mix_cons_eq hΔ₁)) (rel_mix_sub_cons hΔ₂)
          have hb := hIH hlt' hA hRank d₁b p₂ hΓ₁ hΓ₂
            (rel_mix_eq_lift (rel_mix_cons_eq hΔ₁)) (rel_mix_sub_cons hΔ₂)
          if hEq : RelBussForm.exSharp t φ = A then
            by
              cases hEq
              exact boundedRelLKB_mix_right hSum hA hRank (.exSharpR u d₁a d₁b) p₂
                hΓ₁ hΓ₂ hΔ₁ hΔ₂ hIH ⟨u, ha, hb⟩
          else
            (ha.exSharpR u hb).weaken (fun _ h => h)
              (rel_mix_head_mem ((hΔ₁ _ List.mem_cons_self).resolve_left hEq))
      | .allSharpL u d₁a d₁b =>
          have hlt' : _ := by omega
          have ha := hIH hlt' hA hRank d₁a p₂
            (rel_mix_cons_sub hΓ₁) hΓ₂ (rel_mix_eq_lift hΔ₁) (rel_mix_sub_cons hΔ₂)
          have hb := hIH hlt' hA hRank d₁b p₂
            (rel_mix_lift (rel_mix_cons_sub hΓ₁)) (rel_mix_eq_cons hΓ₂) hΔ₁ hΔ₂
          (ha.allSharpL u hb).weaken (rel_mix_head_mem (hΓ₁ _ List.mem_cons_self)) (fun _ h => h)
      | .allSharpR (t := t) (φ := φ) d₁ =>
          if hEq : RelBussForm.allSharp t φ = A then
            by
              cases hEq
              refine boundedRelLKB_mix_right hSum hA hRank (.allSharpR d₁) p₂
                hΓ₁ hΓ₂ hΔ₁ hΔ₂ hIH (fun u => ?_)
              have d₁Sub := d₁.subst (relSubstOne u)
              simp only [List.map_cons, RelBussForm.subst, RelPV1Term.subst, relSubstOne,
                Fin.cases_zero, relBitLenTerm_subst, relPV1Term_substOne_rename',
                map_relBussForm_substOne_rename_succ] at d₁Sub
              exact hIH (by omega) hA hRank d₁Sub p₂
                (rel_mix_lift hΓ₁) (rel_mix_eq_cons hΓ₂)
                (rel_mix_eq_lift (rel_mix_cons_eq hΔ₁)) (rel_mix_sub_cons hΔ₂)
          else
            have hA' : IsRelSigmaKb anchorLvl (A.rename Fin.succ) = false := by
              rwa [isRelSigmaKb_rename]
            have hR' : relFormRank (A.rename Fin.succ) = r := by rwa [relFormRank_rename]
            have hm := hIH (by omega) hA' hR' d₁
              (p₂.rename Fin.succ)
              (rel_mix_lift (rel_mem_rename_of_mem Fin.succ hΓ₁))
              (rel_mix_eq_cons (rel_mem_rename_or_eq Fin.succ hΓ₂))
              (rel_mix_eq_lift (rel_mem_rename_or_eq Fin.succ (rel_mix_cons_eq hΔ₁)))
              (rel_mix_sub_cons (rel_mem_rename_of_mem Fin.succ hΔ₂))
            hm.allSharpR.weaken (fun _ h => h)
              (rel_mix_head_mem ((hΔ₁ _ List.mem_cons_self).resolve_left hEq))
      | .pind φ t hm hφ d₁₀ d₁s =>
          have hmem : φ.subst (relSubstOne t) ∈ Δ' :=
            (hΔ₁ _ List.mem_cons_self).resolve_left (fun hEq => by
              have hS : IsRelSigmaKb anchorLvl (φ.subst (relSubstOne t)) = true :=
                isRelSigmaKb_mono hInd (by rw [isRelSigmaKb_subst]; exact hφ)
              rw [← hEq] at hA; simp [hS] at hA)
          have hlt' : _ := by omega
          have hA' : IsRelSigmaKb anchorLvl (A.rename Fin.succ) = false := by
            rwa [isRelSigmaKb_rename]
          have hR' : relFormRank (A.rename Fin.succ) = r := by rwa [relFormRank_rename]
          have h0 := hIH hlt' hA hRank d₁₀ p₂ hΓ₁ hΓ₂
            (rel_mix_eq_lift (rel_mix_cons_eq hΔ₁)) (rel_mix_sub_cons hΔ₂)
          have hs := hIH hlt' hA' hR' d₁s (p₂.rename Fin.succ)
            (rel_mix_lift (rel_mem_rename_of_mem Fin.succ hΓ₁))
            (rel_mix_eq_cons (rel_mem_rename_or_eq Fin.succ hΓ₂))
            (rel_mix_eq_lift (rel_mem_rename_or_eq Fin.succ (rel_mix_cons_eq hΔ₁)))
            (rel_mix_sub_cons (rel_mem_rename_of_mem Fin.succ hΔ₂))
          (h0.pind φ t hm hφ hs).weaken (fun _ h => h) (rel_mix_head_mem hmem)
      | .ind φ t hm hφ d₁₀ d₁s =>
          have hmem : φ.subst (relSubstOne t) ∈ Δ' :=
            (hΔ₁ _ List.mem_cons_self).resolve_left (fun hEq => by
              have hS : IsRelSigmaKb anchorLvl (φ.subst (relSubstOne t)) = true :=
                isRelSigmaKb_mono hInd (by rw [isRelSigmaKb_subst]; exact hφ)
              rw [← hEq] at hA; simp [hS] at hA)
          have hlt' : _ := by omega
          have hA' : IsRelSigmaKb anchorLvl (A.rename Fin.succ) = false := by
            rwa [isRelSigmaKb_rename]
          have hR' : relFormRank (A.rename Fin.succ) = r := by rwa [relFormRank_rename]
          have h0 := hIH hlt' hA hRank d₁₀ p₂ hΓ₁ hΓ₂
            (rel_mix_eq_lift (rel_mix_cons_eq hΔ₁)) (rel_mix_sub_cons hΔ₂)
          have hs := hIH hlt' hA' hR' d₁s (p₂.rename Fin.succ)
            (rel_mix_lift (rel_mix_lift (rel_mem_rename_of_mem Fin.succ hΓ₁)))
            (rel_mix_eq_cons (rel_mix_eq_cons (rel_mem_rename_or_eq Fin.succ hΓ₂)))
            (rel_mix_eq_lift (rel_mem_rename_or_eq Fin.succ (rel_mix_cons_eq hΔ₁)))
            (rel_mix_sub_cons (rel_mem_rename_of_mem Fin.succ hΔ₂))
          (h0.ind φ t hm hφ hs).weaken (fun _ h => h) (rel_mix_head_mem hmem)

/-- Free-cut rank reduction step: lowers the strict free-cut rank bound from `r + 1` to `r`
while preserving all anchored `IsRelSigmaKb anchorLvl` cuts and induction complexity `indLvl`. -/
def boundedRelLKB_reduce_rank {mode : IndMode} {anchorLvl indLvl : Nat}
    (hInd : indLvl ≤ anchorLvl) :
    ∀ {r h ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
      BoundedRelLKBProof mode anchorLvl indLvl (r + 1) h Γ Δ →
      HasRelLKBProofBound mode anchorLvl indLvl r Γ Δ
  | _, _, _, _, _, .ax h1 h2 => ⟨0, .ax h1 h2⟩
  | _, _, _, _, _, .basicAx hax hm => ⟨0, .basicAx hax hm⟩
  | _, _, _, _, _, .botL h => ⟨0, .botL h⟩
  | _, _, _, _, _, .topR h => ⟨0, .topR h⟩
  | _, _, _, _, _, .weaken hΓ hΔ d => (boundedRelLKB_reduce_rank hInd d).weaken hΓ hΔ
  | _, _, _, _, _, .eqRefl t h => ⟨0, .eqRefl t h⟩
  | _, _, _, _, _, .eqSubst t₁ t₂ φ h0 => ⟨0, .eqSubst t₁ t₂ φ h0⟩
  | _, _, _, _, _, .negL d => (boundedRelLKB_reduce_rank hInd d).negL
  | _, _, _, _, _, .negR d => (boundedRelLKB_reduce_rank hInd d).negR
  | _, _, _, _, _, .conjL d => (boundedRelLKB_reduce_rank hInd d).conjL
  | _, _, _, _, _, .conjR d₁ d₂ =>
      (boundedRelLKB_reduce_rank hInd d₁).conjR (boundedRelLKB_reduce_rank hInd d₂)
  | _, _, _, _, _, .disjL d₁ d₂ =>
      (boundedRelLKB_reduce_rank hInd d₁).disjL (boundedRelLKB_reduce_rank hInd d₂)
  | _, _, _, _, _, .disjR d => (boundedRelLKB_reduce_rank hInd d).disjR
  | _, _, _, _, _, .implL d₁ d₂ =>
      (boundedRelLKB_reduce_rank hInd d₁).implL (boundedRelLKB_reduce_rank hInd d₂)
  | _, _, _, _, _, .implR d => (boundedRelLKB_reduce_rank hInd d).implR
  | r, _, _, _, _, .cut A hA d₁ d₂ =>
      let ih₁ := boundedRelLKB_reduce_rank hInd d₁
      let ih₂ := boundedRelLKB_reduce_rank hInd d₂
      match hSig : IsRelSigmaKb anchorLvl A with
      | true => ih₁.cut A (Or.inl hSig) ih₂
      | false =>
          let hLt : relFormRank A < r + 1 := hA.resolve_left (fun hBad => by simp [hSig] at hBad)
          if hEq : relFormRank A = r then
            boundedRelLKB_mix hInd (ih₁.1 + ih₂.1 + 1) (Nat.lt_succ_self _) hSig hEq ih₁.2 ih₂.2
              (fun _ h => h) (fun γ hγ => (List.mem_cons.mp hγ).elim Or.inl Or.inr)
              (fun δ hδ => (List.mem_cons.mp hδ).elim Or.inl Or.inr) (fun _ h => h)
          else
            ih₁.cut A (Or.inr (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hLt) hEq)) ih₂
  | _, _, _, _, _, .exBL d => (boundedRelLKB_reduce_rank hInd d).exBL
  | _, _, _, _, _, .exBR u d₁ d₂ =>
      (boundedRelLKB_reduce_rank hInd d₁).exBR u (boundedRelLKB_reduce_rank hInd d₂)
  | _, _, _, _, _, .allBL u d₁ d₂ =>
      (boundedRelLKB_reduce_rank hInd d₁).allBL u (boundedRelLKB_reduce_rank hInd d₂)
  | _, _, _, _, _, .allBR d => (boundedRelLKB_reduce_rank hInd d).allBR
  | _, _, _, _, _, .exSharpL d => (boundedRelLKB_reduce_rank hInd d).exSharpL
  | _, _, _, _, _, .exSharpR u d₁ d₂ =>
      (boundedRelLKB_reduce_rank hInd d₁).exSharpR u (boundedRelLKB_reduce_rank hInd d₂)
  | _, _, _, _, _, .allSharpL u d₁ d₂ =>
      (boundedRelLKB_reduce_rank hInd d₁).allSharpL u (boundedRelLKB_reduce_rank hInd d₂)
  | _, _, _, _, _, .allSharpR d => (boundedRelLKB_reduce_rank hInd d).allSharpR
  | _, _, _, _, _, .pind φ t hm hφ d₀ ds =>
      (boundedRelLKB_reduce_rank hInd d₀).pind φ t hm hφ (boundedRelLKB_reduce_rank hInd ds)
  | _, _, _, _, _, .ind φ t hm hφ d₀ ds =>
      (boundedRelLKB_reduce_rank hInd d₀).ind φ t hm hφ (boundedRelLKB_reduce_rank hInd ds)

/-- Iterated free-cut elimination reducing any `FullRelLKBProof mode indLvl Γ Δ` to a
free-cut-free (`r = 0`) derivation `BoundedRelLKBProof mode anchorLvl indLvl 0 h Γ Δ`. -/
def fullRelLKB_elim_bounded {mode : IndMode} {anchorLvl indLvl : Nat}
    (hInd : indLvl ≤ anchorLvl) {ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (π : FullRelLKBProof mode indLvl Γ Δ) :
    HasRelLKBProofBound mode anchorLvl indLvl 0 Γ Δ :=
  let ⟨r, h, d⟩ := fullRelLKB_to_bounded (anchorLvl := anchorLvl) π
  let rec go : ∀ (r h : Nat), BoundedRelLKBProof mode anchorLvl indLvl r h Γ Δ →
      HasRelLKBProofBound mode anchorLvl indLvl 0 Γ Δ
    | 0, h, d => ⟨h, d⟩
    | r + 1, _, d =>
        let ⟨h', d'⟩ := boundedRelLKB_reduce_rank hInd d
        go r h' d'
  go r h d

private theorem allRelSigmaKb_cons' {i ctx : Nat} {φ : RelBussForm ctx}
    {L : List (RelBussForm ctx)} (ha : IsRelSigmaKb i φ = true) (hL : AllRelSigmaKb i L) :
    AllRelSigmaKb i (φ :: L) := fun γ hm =>
  (List.mem_cons.mp hm).elim (· ▸ ha) (hL γ)

private theorem allRelSigmaKb_tail' {i ctx : Nat} {φ : RelBussForm ctx}
    {L : List (RelBussForm ctx)} (h : AllRelSigmaKb i (φ :: L)) : AllRelSigmaKb i L :=
  fun γ hm => h γ (.tail _ hm)

private theorem isRelSigmaKb_neg_inv {k ctx : Nat} {φ : RelBussForm ctx}
    (h : IsRelSigmaKb k (.neg φ) = true) :
    IsRelLowerKb k φ = true ∧ IsRelSigmaKb k φ = true := by
  have hL : IsRelLowerKb k φ = true := by rwa [← isRelSigmaKb_neg_eq k φ]
  exact ⟨hL, isRelSigmaKb_of_isRelLowerKb hL⟩

private theorem isRelSigmaKb_conj_inv {k ctx : Nat} {φ ψ : RelBussForm ctx}
    (h : IsRelSigmaKb k (.conj φ ψ) = true) :
    IsRelSigmaKb k φ = true ∧ IsRelSigmaKb k ψ = true := by
  rw [isRelSigmaKb_conj_eq, Bool.and_eq_true] at h; exact h

private theorem isRelSigmaKb_disj_inv {k ctx : Nat} {φ ψ : RelBussForm ctx}
    (h : IsRelSigmaKb k (.disj φ ψ) = true) :
    IsRelSigmaKb k φ = true ∧ IsRelSigmaKb k ψ = true := by
  rw [isRelSigmaKb_disj_eq, Bool.and_eq_true] at h; exact h

private theorem isRelSigmaKb_impl_inv {k ctx : Nat} {φ ψ : RelBussForm ctx}
    (h : IsRelSigmaKb k (.impl φ ψ) = true) :
    IsRelLowerKb k φ = true ∧ IsRelSigmaKb k φ = true ∧ IsRelSigmaKb k ψ = true := by
  rw [isRelSigmaKb_impl_eq, Bool.and_eq_true] at h
  exact ⟨h.1, isRelSigmaKb_of_isRelLowerKb h.1, h.2⟩

private theorem isRelSigmaKb_exB_inv : ∀ {k ctx : Nat} {t : RelPV1Term ctx}
    {φ : RelBussForm (ctx + 1)}, IsRelSigmaKb k (.exB t φ) = true →
      1 ≤ k ∧ IsRelSigmaKb k φ = true
  | 0, _, _, _, h => by cases h
  | m + 1, _, t, φ, h => ⟨Nat.succ_pos m, by rwa [← isRelSigmaKb_exB_succ_eq m t φ]⟩

private theorem isRelSigmaKb_allB_inv : ∀ {k ctx : Nat} {t : RelPV1Term ctx}
    {φ : RelBussForm (ctx + 1)}, IsRelSigmaKb k (.allB t φ) = true →
      2 ≤ k ∧ IsRelPiKb (k - 1) φ = true ∧ IsRelSigmaKb k φ = true
  | 0, _, _, _, h => by cases h
  | 1, _, _, _, h => by cases h
  | m + 2, _, t, φ, h =>
      have hp : IsRelPiKb (m + 1) φ = true := by simpa only [isRelSigmaKb_allB_succ2] using h
      ⟨Nat.le_add_left 2 m, hp, isRelSigmaKb_succ_of_isRelPiKb (m + 1) hp⟩

private def boundedRelLKB_freeCutFree_to_relLKB_aux {mode : IndMode} {anchorLvl indLvl : Nat}
    (hInd : indLvl ≤ anchorLvl) :
    ∀ {h ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
      BoundedRelLKBProof mode anchorLvl indLvl 0 h Γ Δ →
      AllRelSigmaKb anchorLvl Γ → AllRelSigmaKb anchorLvl Δ →
      RelLKBProof mode anchorLvl indLvl Γ Δ
  | _, _, _, _, .ax h1 h2 => fun hΓ _ => .ax h1 h2 (hΓ _ h1)
  | _, _, _, _, .basicAx hax hm => fun _ _ => .basicAx hax hm
  | _, _, _, _, .botL h => fun _ _ => .botL h
  | _, _, _, _, .topR h => fun _ _ => .topR h
  | _, _, _, _, .weaken h1 h2 d => fun hΓ hΔ =>
      have hΓ₁ : AllRelSigmaKb anchorLvl _ := fun γ hm => hΓ γ (h1 γ hm)
      have hΔ₁ : AllRelSigmaKb anchorLvl _ := fun δ hm => hΔ δ (h2 δ hm)
      .weaken h1 h2 hΔ₁ (boundedRelLKB_freeCutFree_to_relLKB_aux hInd d hΓ₁ hΔ₁)
  | _, _, _, _, .eqRefl t hm => fun _ _ => .eqRefl t hm
  | _, _, _, _, .eqSubst t₁ t₂ φ h0 => fun _ _ =>
      .eqSubst t₁ t₂ φ (isRelSigmaKb_of_isRelSigma0b anchorLvl h0)
  | _, _, _, _, .negL d => fun hΓ hΔ =>
      have hn := isRelSigmaKb_neg_inv (hΓ _ List.mem_cons_self)
      .negL hn.1 (boundedRelLKB_freeCutFree_to_relLKB_aux hInd d (allRelSigmaKb_tail' hΓ)
        (allRelSigmaKb_cons' hn.2 hΔ))
  | _, _, _, _, .negR d => fun hΓ hΔ =>
      have hn := isRelSigmaKb_neg_inv (hΔ _ List.mem_cons_self)
      .negR hn.1 (boundedRelLKB_freeCutFree_to_relLKB_aux hInd d (allRelSigmaKb_cons' hn.2 hΓ)
        (allRelSigmaKb_tail' hΔ))
  | _, _, _, _, .conjL d => fun hΓ hΔ =>
      have hc := isRelSigmaKb_conj_inv (hΓ _ List.mem_cons_self)
      .conjL (boundedRelLKB_freeCutFree_to_relLKB_aux hInd d
        (allRelSigmaKb_cons' hc.1 (allRelSigmaKb_cons' hc.2 (allRelSigmaKb_tail' hΓ))) hΔ)
  | _, _, _, _, .conjR d₁ d₂ => fun hΓ hΔ =>
      have hc := isRelSigmaKb_conj_inv (hΔ _ List.mem_cons_self)
      have hΔ' := allRelSigmaKb_tail' hΔ
      .conjR hΔ'
        (boundedRelLKB_freeCutFree_to_relLKB_aux hInd d₁ hΓ (allRelSigmaKb_cons' hc.1 hΔ'))
        (boundedRelLKB_freeCutFree_to_relLKB_aux hInd d₂ hΓ (allRelSigmaKb_cons' hc.2 hΔ'))
  | _, _, _, _, .disjL d₁ d₂ => fun hΓ hΔ =>
      have hd := isRelSigmaKb_disj_inv (hΓ _ List.mem_cons_self)
      have hΓ' := allRelSigmaKb_tail' hΓ
      .disjL hd.1 hd.2
        (boundedRelLKB_freeCutFree_to_relLKB_aux hInd d₁ (allRelSigmaKb_cons' hd.1 hΓ') hΔ)
        (boundedRelLKB_freeCutFree_to_relLKB_aux hInd d₂ (allRelSigmaKb_cons' hd.2 hΓ') hΔ)
  | _, _, _, _, .disjR d => fun hΓ hΔ =>
      have hd := isRelSigmaKb_disj_inv (hΔ _ List.mem_cons_self)
      .disjR (boundedRelLKB_freeCutFree_to_relLKB_aux hInd d hΓ
        (allRelSigmaKb_cons' hd.1 (allRelSigmaKb_cons' hd.2 (allRelSigmaKb_tail' hΔ))))
  | _, _, _, _, .implL d₁ d₂ => fun hΓ hΔ =>
      have hi := isRelSigmaKb_impl_inv (hΓ _ List.mem_cons_self)
      have hΓ' := allRelSigmaKb_tail' hΓ
      .implL hi.1
        (boundedRelLKB_freeCutFree_to_relLKB_aux hInd d₁ hΓ' (allRelSigmaKb_cons' hi.2.1 hΔ))
        (boundedRelLKB_freeCutFree_to_relLKB_aux hInd d₂ (allRelSigmaKb_cons' hi.2.2 hΓ') hΔ)
  | _, _, _, _, .implR d => fun hΓ hΔ =>
      have hi := isRelSigmaKb_impl_inv (hΔ _ List.mem_cons_self)
      .implR hi.1 (boundedRelLKB_freeCutFree_to_relLKB_aux hInd d
        (allRelSigmaKb_cons' hi.2.1 hΓ) (allRelSigmaKb_cons' hi.2.2 (allRelSigmaKb_tail' hΔ)))
  | _, _, _, _, .cut A hA d₁ d₂ => fun hΓ hΔ =>
      have hSig : IsRelSigmaKb anchorLvl A = true :=
        hA.elim id (fun hlt => absurd hlt (Nat.not_lt_zero _))
      .cut A hSig
        (boundedRelLKB_freeCutFree_to_relLKB_aux hInd d₁ hΓ (allRelSigmaKb_cons' hSig hΔ))
        (boundedRelLKB_freeCutFree_to_relLKB_aux hInd d₂ (allRelSigmaKb_cons' hSig hΓ) hΔ)
  | _, _, _, _, .exBL d => fun hΓ hΔ =>
      have hex := isRelSigmaKb_exB_inv (hΓ _ List.mem_cons_self)
      have hΓ' := allRelSigmaKb_tail' hΓ
      .exBL hex.1 (boundedRelLKB_freeCutFree_to_relLKB_aux hInd d
        (allRelSigmaKb_cons' (isRelSigmaKb_of_isRelSigma0b anchorLvl (φ := .le _ _) rfl)
          (allRelSigmaKb_cons' hex.2 (allRelSigmaKb_map_rename Fin.succ hΓ')))
        (allRelSigmaKb_map_rename Fin.succ hΔ))
  | _, _, _, _, .exBR u d₁ d₂ => fun hΓ hΔ =>
      have hex := isRelSigmaKb_exB_inv (hΔ _ List.mem_cons_self)
      have hΔ' := allRelSigmaKb_tail' hΔ
      .exBR u hex.1 hΔ'
        (boundedRelLKB_freeCutFree_to_relLKB_aux hInd d₁ hΓ
          (allRelSigmaKb_cons' (isRelSigmaKb_of_isRelSigma0b anchorLvl (φ := .le _ _) rfl) hΔ'))
        (boundedRelLKB_freeCutFree_to_relLKB_aux hInd d₂ hΓ
          (allRelSigmaKb_cons' (by rw [isRelSigmaKb_subst]; exact hex.2) hΔ'))
  | _, _, _, _, .allBL u d₁ d₂ => fun hΓ hΔ =>
      have hall := isRelSigmaKb_allB_inv (hΓ _ List.mem_cons_self)
      have hΓ' := allRelSigmaKb_tail' hΓ
      .allBL u hall.1 hall.2.1 hΔ
        (boundedRelLKB_freeCutFree_to_relLKB_aux hInd d₁ hΓ'
          (allRelSigmaKb_cons' (isRelSigmaKb_of_isRelSigma0b anchorLvl (φ := .le _ _) rfl) hΔ))
        (boundedRelLKB_freeCutFree_to_relLKB_aux hInd d₂
          (allRelSigmaKb_cons' (by rw [isRelSigmaKb_subst]; exact hall.2.2) hΓ') hΔ)
  | _, _, _, _, .allBR d => fun hΓ hΔ =>
      have hall := isRelSigmaKb_allB_inv (hΔ _ List.mem_cons_self)
      have hΔ' := allRelSigmaKb_tail' hΔ
      .allBR hall.1 hall.2.1 hΔ'
        (boundedRelLKB_freeCutFree_to_relLKB_aux hInd d
          (allRelSigmaKb_cons' (isRelSigmaKb_of_isRelSigma0b anchorLvl (φ := .le _ _) rfl)
            (allRelSigmaKb_map_rename Fin.succ hΓ))
          (allRelSigmaKb_cons' hall.2.2 (allRelSigmaKb_map_rename Fin.succ hΔ')))
  | _, _, _, _, .exSharpL d => fun hΓ hΔ =>
      have hφ : IsRelSigmaKb anchorLvl _ = true := by
        simpa [isRelSigmaKb_exSharp_eq] using hΓ _ List.mem_cons_self
      have hΓ' := allRelSigmaKb_tail' hΓ
      .exSharpL (boundedRelLKB_freeCutFree_to_relLKB_aux hInd d
        (allRelSigmaKb_cons' (isRelSigmaKb_of_isRelSigma0b anchorLvl (φ := .le _ _) rfl)
          (allRelSigmaKb_cons' hφ (allRelSigmaKb_map_rename Fin.succ hΓ')))
        (allRelSigmaKb_map_rename Fin.succ hΔ))
  | _, _, _, _, .exSharpR u d₁ d₂ => fun hΓ hΔ =>
      have hφ : IsRelSigmaKb anchorLvl _ = true := by
        simpa [isRelSigmaKb_exSharp_eq] using hΔ _ List.mem_cons_self
      have hΔ' := allRelSigmaKb_tail' hΔ
      .exSharpR u hΔ'
        (boundedRelLKB_freeCutFree_to_relLKB_aux hInd d₁ hΓ
          (allRelSigmaKb_cons' (isRelSigmaKb_of_isRelSigma0b anchorLvl (φ := .le _ _) rfl) hΔ'))
        (boundedRelLKB_freeCutFree_to_relLKB_aux hInd d₂ hΓ
          (allRelSigmaKb_cons' (by rw [isRelSigmaKb_subst]; exact hφ) hΔ'))
  | _, _, _, _, .allSharpL u d₁ d₂ => fun hΓ hΔ =>
      have hφ : IsRelSigmaKb anchorLvl _ = true := by
        simpa [isRelSigmaKb_allSharp_eq] using hΓ _ List.mem_cons_self
      have hΓ' := allRelSigmaKb_tail' hΓ
      .allSharpL u hΔ
        (boundedRelLKB_freeCutFree_to_relLKB_aux hInd d₁ hΓ'
          (allRelSigmaKb_cons' (isRelSigmaKb_of_isRelSigma0b anchorLvl (φ := .le _ _) rfl) hΔ))
        (boundedRelLKB_freeCutFree_to_relLKB_aux hInd d₂
          (allRelSigmaKb_cons' (by rw [isRelSigmaKb_subst]; exact hφ) hΓ') hΔ)
  | _, _, _, _, .allSharpR d => fun hΓ hΔ =>
      have hφ : IsRelSigmaKb anchorLvl _ = true := by
        simpa [isRelSigmaKb_allSharp_eq] using hΔ _ List.mem_cons_self
      have hΔ' := allRelSigmaKb_tail' hΔ
      .allSharpR hφ hΔ' (boundedRelLKB_freeCutFree_to_relLKB_aux hInd d
        (allRelSigmaKb_cons' (isRelSigmaKb_of_isRelSigma0b anchorLvl (φ := .le _ _) rfl)
          (allRelSigmaKb_map_rename Fin.succ hΓ))
        (allRelSigmaKb_cons' hφ (allRelSigmaKb_map_rename Fin.succ hΔ')))
  | _, _, _, _, .pind φ t hm hφ d₀ ds => fun hΓ hΔ =>
      have hφa : IsRelSigmaKb anchorLvl φ = true := isRelSigmaKb_mono hInd hφ
      have hΔ' := allRelSigmaKb_tail' hΔ
      .pind φ t hm hφ hΔ'
        (boundedRelLKB_freeCutFree_to_relLKB_aux hInd d₀ hΓ
          (allRelSigmaKb_cons' (by rw [isRelSigmaKb_subst]; exact hφa) hΔ'))
        (boundedRelLKB_freeCutFree_to_relLKB_aux hInd ds
          (allRelSigmaKb_cons' (by rw [isRelSigmaKb_subst]; exact hφa)
            (allRelSigmaKb_map_rename Fin.succ hΓ))
          (allRelSigmaKb_cons' hφa (allRelSigmaKb_map_rename Fin.succ hΔ')))
  | _, _, _, _, .ind φ t hm hφ d₀ ds => fun hΓ hΔ =>
      have hφa : IsRelSigmaKb anchorLvl φ = true := isRelSigmaKb_mono hInd hφ
      have hΔ' := allRelSigmaKb_tail' hΔ
      .ind φ t hm hφ hΔ'
        (boundedRelLKB_freeCutFree_to_relLKB_aux hInd d₀ hΓ
          (allRelSigmaKb_cons' (by rw [isRelSigmaKb_subst]; exact hφa) hΔ'))
        (boundedRelLKB_freeCutFree_to_relLKB_aux hInd ds
          (allRelSigmaKb_cons' hφa
            (allRelSigmaKb_cons' (isRelSigmaKb_of_isRelSigma0b anchorLvl (φ := .le _ _) rfl)
              (allRelSigmaKb_map_rename Fin.succ hΓ)))
          (allRelSigmaKb_cons' (by rw [isRelSigmaKb_subst]; exact hφa)
            (allRelSigmaKb_map_rename Fin.succ hΔ')))

/-- Compiling a free-cut-free (`r = 0`) bounded derivation of an `AllRelSigmaKb anchorLvl` sequent
into `RelLKBProof mode anchorLvl indLvl Γ Δ`. -/
def boundedRelLKB_freeCutFree_to_relLKB {mode : IndMode} {anchorLvl indLvl : Nat}
    (hInd : indLvl ≤ anchorLvl) {h ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (hΓ : AllRelSigmaKb anchorLvl Γ) (hΔ : AllRelSigmaKb anchorLvl Δ)
    (d : BoundedRelLKBProof mode anchorLvl indLvl 0 h Γ Δ) :
    RelLKBProof mode anchorLvl indLvl Γ Δ :=
  boundedRelLKB_freeCutFree_to_relLKB_aux hInd d hΓ hΔ

/-- **Arbitrary-Level Relativized Gentzen–Buss Free-Cut Elimination (`relLKB_free_cut_elim`):**
Every unrestricted `FullRelLKBProof mode indLvl Γ Δ` of an `AllRelSigmaKb anchorLvl` sequent
with `indLvl ≤ anchorLvl` compiles constructively to a free-cut-free `RelLKBProof mode anchorLvl indLvl Γ Δ`. -/
def relLKB_free_cut_elim {mode : IndMode} {anchorLvl indLvl : Nat}
    (hInd : indLvl ≤ anchorLvl) {ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (hΓ : AllRelSigmaKb anchorLvl Γ) (hΔ : AllRelSigmaKb anchorLvl Δ)
    (π : FullRelLKBProof mode indLvl Γ Δ) :
    RelLKBProof mode anchorLvl indLvl Γ Δ :=
  let ⟨_, d⟩ := fullRelLKB_elim_bounded (anchorLvl := anchorLvl) hInd π
  boundedRelLKB_freeCutFree_to_relLKB hInd hΓ hΔ d

/-- **Free-Cut Elimination for `Sⁱ₂(α)` (`∀ i : Nat`):**
every unrestricted `FullS2iProof i Γ Δ` of a `Σ^b_i(α)` sequent compiles constructively into
free-cut-free `S2iProof i Γ Δ`. -/
def s2i_free_cut_elim {i ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (hΓ : AllRelSigmaKb i Γ) (hΔ : AllRelSigmaKb i Δ)
    (π : FullS2iProof i Γ Δ) : S2iProof i Γ Δ :=
  relLKB_free_cut_elim (Nat.le_refl i) hΓ hΔ π

/-- **Free-Cut Elimination for `Tⁱ₂(α)` (`∀ i : Nat`):**
every unrestricted `FullT2iProof i Γ Δ` of a `Σ^b_i(α)` sequent compiles constructively into
free-cut-free `T2iProof i Γ Δ`. -/
def t2i_free_cut_elim {i ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (hΓ : AllRelSigmaKb i Γ) (hΔ : AllRelSigmaKb i Δ)
    (π : FullT2iProof i Γ Δ) : T2iProof i Γ Δ :=
  relLKB_free_cut_elim (Nat.le_refl i) hΓ hΔ π

/-- **Free-Cut Elimination for `Tⁱ₂(α)` over `Σ^b_{i+1}(α)` sequents (`Ti2ConservProof i`):**
every unrestricted `FullT2iProof i Γ Δ` of a `Σ^b_{i+1}(α)` sequent compiles constructively into
free-cut-free `Ti2ConservProof i Γ Δ`. -/
def ti2Conserv_free_cut_elim {i ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (hΓ : AllRelSigmaKb (i + 1) Γ) (hΔ : AllRelSigmaKb (i + 1) Δ)
    (π : FullT2iProof i Γ Δ) : Ti2ConservProof i Γ Δ :=
  relLKB_free_cut_elim (Nat.le_succ i) hΓ hΔ π

/-! ## Section 4: Embeddings of `S¹₂(α)`, `T¹₂(α)`, `S²₂(α)`, and `T²₂(α)` Calculi -/

/-- Simultaneous term substitution preserving `FullRelLKBProof`. -/
def FullRelLKBProof.subst {mode : IndMode} {indLvl : Nat} :
    ∀ {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂) {Γ Δ : List (RelBussForm c₁)},
      FullRelLKBProof mode indLvl Γ Δ →
      FullRelLKBProof mode indLvl (Γ.map (·.subst σ)) (Δ.map (·.subst σ))
  | _, _, σ, _, _, .ax h1 h2 => .ax (List.mem_map_of_mem h1) (List.mem_map_of_mem h2)
  | _, _, σ, _, _, .basicAx hax hm => .basicAx (relHierAx_subst σ hax) (List.mem_map_of_mem hm)
  | _, _, σ, _, _, .botL h => .botL (List.mem_map_of_mem h)
  | _, _, σ, _, _, .topR h => .topR (List.mem_map_of_mem h)
  | _, _, σ, _, _, .weaken hΓ hΔ d =>
      .weaken
        (fun γ hγ => let ⟨φ, hφ, heq⟩ := List.mem_map.mp hγ; heq ▸ List.mem_map_of_mem (hΓ φ hφ))
        (fun δ hδ => let ⟨φ, hφ, heq⟩ := List.mem_map.mp hδ; heq ▸ List.mem_map_of_mem (hΔ φ hφ))
        (d.subst σ)
  | _, _, σ, _, _, .eqRefl t hm => .eqRefl (t.subst σ) (List.mem_map_of_mem hm)
  | _, _, σ, _, _, .eqSubst t₁ t₂ φ => by
      simp only [List.map_cons, RelBussForm.subst, relBussForm_substOne_subst']
      exact .eqSubst (t₁.subst σ) (t₂.subst σ) (φ.subst (liftRelSubst σ))
  | _, _, σ, _, _, .negL d => .negL (d.subst σ)
  | _, _, σ, _, _, .negR d => .negR (d.subst σ)
  | _, _, σ, _, _, .conjL d => .conjL (d.subst σ)
  | _, _, σ, _, _, .conjR d₁ d₂ => .conjR (d₁.subst σ) (d₂.subst σ)
  | _, _, σ, _, _, .disjL d₁ d₂ => .disjL (d₁.subst σ) (d₂.subst σ)
  | _, _, σ, _, _, .disjR d => .disjR (d.subst σ)
  | _, _, σ, _, _, .implL d₁ d₂ => .implL (d₁.subst σ) (d₂.subst σ)
  | _, _, σ, _, _, .implR d => .implR (d.subst σ)
  | _, _, σ, _, _, .cut A d₁ d₂ => .cut (A.subst σ) (d₁.subst σ) (d₂.subst σ)
  | _, _, σ, _, _, @FullRelLKBProof.exBL _ _ _ _ _ t φ d => by
      have d' := d.subst (liftRelSubst σ)
      have ht : (t.rename Fin.succ).subst (liftRelSubst σ) = (t.subst σ).rename Fin.succ := by
        rw [relPV1Term_subst_rename', relPV1Term_rename_subst']; rfl
      simp only [List.map_cons, RelBussForm.subst, RelPV1Term.subst, liftRelSubst, Fin.cases_zero,
        ht, map_relBussForm_subst_lift_rename] at d'
      exact .exBL d'
  | _, _, σ, _, _, .exBR u d₁ d₂ => by
      have d₁' := d₁.subst σ; have d₂' := d₂.subst σ
      simp only [List.map_cons, RelBussForm.subst, relBussForm_substOne_subst'] at d₁' d₂'
      exact .exBR (u.subst σ) d₁' d₂'
  | _, _, σ, _, _, .allBL u d₁ d₂ => by
      have d₁' := d₁.subst σ; have d₂' := d₂.subst σ
      simp only [List.map_cons, RelBussForm.subst, relBussForm_substOne_subst'] at d₁' d₂'
      exact .allBL (u.subst σ) d₁' d₂'
  | _, _, σ, _, _, @FullRelLKBProof.allBR _ _ _ _ _ t φ d => by
      have d' := d.subst (liftRelSubst σ)
      have ht : (t.rename Fin.succ).subst (liftRelSubst σ) = (t.subst σ).rename Fin.succ := by
        rw [relPV1Term_subst_rename', relPV1Term_rename_subst']; rfl
      simp only [List.map_cons, RelBussForm.subst, RelPV1Term.subst, liftRelSubst, Fin.cases_zero,
        ht, map_relBussForm_subst_lift_rename] at d'
      exact .allBR d'
  | _, _, σ, _, _, @FullRelLKBProof.exSharpL _ _ _ _ _ t φ d => by
      have d' := d.subst (liftRelSubst σ)
      have ht : (relBitLenTerm (t.rename Fin.succ)).subst (liftRelSubst σ) =
          relBitLenTerm ((t.subst σ).rename Fin.succ) := by
        simp only [relBitLenTerm_subst]; congr 1
        rw [relPV1Term_subst_rename', relPV1Term_rename_subst']; rfl
      simp only [List.map_cons, RelBussForm.subst, RelPV1Term.subst, liftRelSubst, Fin.cases_zero,
        ht, map_relBussForm_subst_lift_rename] at d'
      exact .exSharpL d'
  | _, _, σ, _, _, .exSharpR u d₁ d₂ => by
      have d₁' := d₁.subst σ; have d₂' := d₂.subst σ
      simp only [List.map_cons, RelBussForm.subst, relBitLenTerm_subst,
        relBussForm_substOne_subst'] at d₁' d₂'
      exact .exSharpR (u.subst σ) d₁' d₂'
  | _, _, σ, _, _, .allSharpL u d₁ d₂ => by
      have d₁' := d₁.subst σ; have d₂' := d₂.subst σ
      simp only [List.map_cons, RelBussForm.subst, relBitLenTerm_subst,
        relBussForm_substOne_subst'] at d₁' d₂'
      exact .allSharpL (u.subst σ) d₁' d₂'
  | _, _, σ, _, _, @FullRelLKBProof.allSharpR _ _ _ _ _ t φ d => by
      have d' := d.subst (liftRelSubst σ)
      have ht : (relBitLenTerm (t.rename Fin.succ)).subst (liftRelSubst σ) =
          relBitLenTerm ((t.subst σ).rename Fin.succ) := by
        simp only [relBitLenTerm_subst]; congr 1
        rw [relPV1Term_subst_rename', relPV1Term_rename_subst']; rfl
      simp only [List.map_cons, RelBussForm.subst, RelPV1Term.subst, liftRelSubst, Fin.cases_zero,
        ht, map_relBussForm_subst_lift_rename] at d'
      exact .allSharpR d'
  | _, _, σ, _, _, .pind φ t hm hφ d₀ ds => by
      have d₀' := d₀.subst σ
      have ds' := ds.subst (liftRelSubst σ)
      simp only [List.map_cons, relBussForm_substOne_subst', relZeroTerm_subst,
        relBussForm_substZeroInPlace_subst, relHalfTerm_subst, map_relBussForm_subst_lift_rename]
        at d₀' ds'
      rw [List.map_cons, relBussForm_substOne_subst']
      exact .pind (φ.subst (liftRelSubst σ)) (t.subst σ) hm
        (by rw [isRelSigmaKb_subst]; exact hφ) d₀' ds'
  | _, _, σ, _, _, .ind φ t hm hφ d₀ ds => by
      have d₀' := d₀.subst σ
      have ds' := ds.subst (liftRelSubst σ)
      have ht : (t.rename Fin.succ).subst (liftRelSubst σ) = (t.subst σ).rename Fin.succ := by
        rw [relPV1Term_subst_rename', relPV1Term_rename_subst']; rfl
      simp only [List.map_cons, RelBussForm.subst, RelPV1Term.subst, liftRelSubst, Fin.cases_zero,
        relBussForm_substOne_subst', relZeroTerm_subst, relSuccTerm_subst, ht,
        relBussForm_substZeroInPlace_subst, map_relBussForm_subst_lift_rename] at d₀' ds'
      rw [List.map_cons, relBussForm_substOne_subst']
      exact .ind (φ.subst (liftRelSubst σ)) (t.subst σ) hm
        (by rw [isRelSigmaKb_subst]; exact hφ) d₀' ds'

/-- Variable renaming preserving `FullRelLKBProof`. -/
def FullRelLKBProof.rename {mode : IndMode} {indLvl c₁ c₂ : Nat}
    (ren : Fin c₁ → Fin c₂) {Γ Δ : List (RelBussForm c₁)}
    (π : FullRelLKBProof mode indLvl Γ Δ) :
    FullRelLKBProof mode indLvl (Γ.map (·.rename ren)) (Δ.map (·.rename ren)) := by
  have h1 := π.subst (fun i => .var (ren i))
  have hL : ∀ L : List (RelBussForm c₁), L.map (·.subst (fun i => .var (ren i))) = L.map (·.rename ren) :=
    fun L => by
      induction L with
      | nil => rfl
      | cons φ L' ih => simp [List.map_cons, ih, relBussForm_subst_var']
  rwa [hL Γ, hL Δ] at h1

private theorem relZeroTerm_rename' {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) :
    relZeroTerm.rename r = relZeroTerm := by
  simp only [relZeroTerm, RelPV1Term.rename]; congr 1; funext j; exact j.elim0

private def fullRelLKB_eqSymm {mode : IndMode} {indLvl ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} (t₁ t₂ : RelPV1Term ctx)
    (heq : .eq t₁ t₂ ∈ Γ) : FullRelLKBProof mode indLvl Γ (.eq t₂ t₁ :: Δ) := by
  let ψ : RelBussForm (ctx + 1) := .eq (.var 0) (t₁.rename Fin.succ)
  have hsub1 : ψ.subst (relSubstOne t₁) = .eq t₁ t₁ := by
    simp only [ψ, RelBussForm.subst, RelPV1Term.subst, relSubstOne, Fin.cases_zero,
      relPV1Term_substOne_rename']
  have hsub2 : ψ.subst (relSubstOne t₂) = .eq t₂ t₁ := by
    simp only [ψ, RelBussForm.subst, RelPV1Term.subst, relSubstOne, Fin.cases_zero,
      relPV1Term_substOne_rename']
  have hEqSubst : FullRelLKBProof mode indLvl [.eq t₁ t₂, .eq t₁ t₁] [.eq t₂ t₁] := by
    rw [← hsub1, ← hsub2]; exact .eqSubst t₁ t₂ ψ
  exact .cut (.eq t₁ t₁) (.eqRefl t₁ List.mem_cons_self)
    (.weaken (fun γ hm => (List.mem_cons.mp hm).elim (· ▸ .tail _ heq)
        (fun hm' => (List.mem_cons.mp hm').elim (· ▸ List.mem_cons_self) (fun h => by cases h)))
      (fun δ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self) (fun h => by cases h))
      hEqSubst)

private def fullRelLKB_cutEqSubstR {mode : IndMode} {indLvl ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} (t₁ t₂ : RelPV1Term ctx) (φ : RelBussForm (ctx + 1))
    (heq : FullRelLKBProof mode indLvl Γ (.eq t₁ t₂ :: Δ))
    (h1 : FullRelLKBProof mode indLvl Γ (φ.subst (relSubstOne t₁) :: Δ)) :
    FullRelLKBProof mode indLvl Γ (φ.subst (relSubstOne t₂) :: Δ) :=
  .cut (.eq t₁ t₂)
    (.weaken (fun _ h => h) (fun _ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
      (fun hm' => .tail _ (.tail _ hm'))) heq)
    (.cut (φ.subst (relSubstOne t₁))
      (.weaken (fun _ h => h) (fun _ hm => (List.mem_cons.mp hm).elim
        (· ▸ List.mem_cons_self) (fun hm' => .tail _ (.tail _ hm')))
        (.weaken (fun _ h => .tail _ h) (fun _ h => h) h1))
      (.weaken (fun _ hm => (List.mem_cons.mp hm).elim
          (· ▸ .tail _ List.mem_cons_self) (fun hm' => (List.mem_cons.mp hm').elim
            (· ▸ List.mem_cons_self) (fun h => .tail _ (.tail _ h))))
        (fun _ hm => hm) (.eqSubst t₁ t₂ φ)))

private def fullRelLKB_neZeroToOneLe {mode : IndMode} {indLvl ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} (d : RelPV1Term ctx)
    (hne : .neg (.eq d relZeroTerm) ∈ Γ) :
    FullRelLKBProof mode indLvl Γ (.le relOneTerm d :: Δ) := by
  have hneg0 : FullRelLKBProof mode indLvl Γ (.neg (.eq relZeroTerm d) :: Δ) :=
    .negR (.cut (.eq d relZeroTerm) (fullRelLKB_eqSymm relZeroTerm d List.mem_cons_self)
      (.weaken
        (fun _ hm => (List.mem_cons.mp hm).elim (· ▸ .tail _ (.tail _ hne))
          (fun hm' => (List.mem_cons.mp hm').elim (· ▸ .head _)
            (fun h' => False.elim (List.not_mem_nil h'))))
        (fun _ h' => False.elim (List.not_mem_nil h'))
        (.negL (.ax (Γ := [.eq d relZeroTerm]) (Δ := [.eq d relZeroTerm])
          List.mem_cons_self List.mem_cons_self))))
  have hsucc : FullRelLKBProof mode indLvl Γ (.le (relSuccTerm relZeroTerm) d :: Δ) :=
    .cut (.impl (.conj (.le relZeroTerm d) (.neg (.eq relZeroTerm d)))
        (.le (relSuccTerm relZeroTerm) d))
      (.basicAx (.basic (.ltToSuccLe relZeroTerm d)) List.mem_cons_self)
      (.implL
        (.conjR (.basicAx (.basic (.leZero d)) List.mem_cons_self)
          (.weaken (fun _ h => h)
            (fun _ hm => (List.mem_cons.mp hm).elim (· ▸ .head _) (fun h => .tail _ (.tail _ h)))
            hneg0))
        (.ax List.mem_cons_self List.mem_cons_self))
  let ψ : RelBussForm (ctx + 1) := .le (.var 0) (d.rename Fin.succ)
  have hsub : ∀ u : RelPV1Term ctx, ψ.subst (relSubstOne u) = .le u d := fun u => by
    simp only [ψ, RelBussForm.subst, RelPV1Term.subst, relSubstOne, Fin.cases_zero,
      relPV1Term_substOne_rename']
  have hres := fullRelLKB_cutEqSubstR (relSuccTerm relZeroTerm) relOneTerm ψ
    (.basicAx (.basic .succZeroEqOne) List.mem_cons_self)
    (by rw [hsub (relSuccTerm relZeroTerm)]; exact hsucc)
  rwa [hsub relOneTerm] at hres

/-- Derived `PIND` rule in `FullRelLKBProof .pind` from a step premise guarded by `1 ≤ .var 0`. -/
private def fullRelLKB_pind_from_pos {indLvl ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (φ : RelBussForm (ctx + 1)) (t : RelPV1Term ctx)
    (hφ : IsRelSigmaKb indLvl φ = true)
    (d₀ : FullRelLKBProof .pind indLvl Γ (φ.subst (relSubstOne relZeroTerm) :: Δ))
    (ds : FullRelLKBProof .pind indLvl
      (.le relOneTerm (.var 0) :: φ.subst (relSubstZeroInPlace (relHalfTerm (.var 0))) ::
        Γ.map (·.rename Fin.succ))
      (φ :: Δ.map (·.rename Fin.succ))) :
    FullRelLKBProof .pind indLvl Γ (φ.subst (relSubstOne t) :: Δ) := by
  apply FullRelLKBProof.pind φ t rfl hφ d₀
  let Γs := φ.subst (relSubstZeroInPlace (relHalfTerm (.var 0))) :: Γ.map (·.rename Fin.succ)
  apply FullRelLKBProof.cut (.disj (.eq (.var 0) relZeroTerm) (.neg (.eq (.var 0) relZeroTerm)))
  · exact .basicAx (.basic (.eqDec (.var 0) relZeroTerm)) List.mem_cons_self
  · apply FullRelLKBProof.disjL
    · let φL : RelBussForm (ctx + 2) := φ.rename (liftRen Fin.succ)
      have hφLx : φL.subst (relSubstOne (.var 0)) = φ := by
        rw [relBussForm_subst_rename']
        have hf : (fun j : Fin (ctx + 1) => relSubstOne (.var 0) (liftRen Fin.succ j)) =
            RelPV1Term.var := by funext j; cases j using Fin.cases <;> rfl
        rw [hf, relBussForm_subst_id']
      have hsub0 : (φ.subst (relSubstOne relZeroTerm)).rename Fin.succ =
          φL.subst (relSubstOne relZeroTerm) := by
        rw [relBussForm_rename_subst', relBussForm_subst_rename']
        congr 1; funext j; cases j using Fin.cases with
        | zero =>
            simp only [relSubstOne, Fin.cases_zero, liftRen]
            exact relZeroTerm_rename' Fin.succ
        | succ q => rfl
      have dr := FullRelLKBProof.rename Fin.succ d₀
      rw [List.map_cons] at dr
      have d0w : FullRelLKBProof .pind indLvl (.eq (.var 0) relZeroTerm :: Γs)
          (φL.subst (relSubstOne relZeroTerm) :: Δ.map (·.rename Fin.succ)) :=
        .weaken (fun _ hm => .tail _ (.tail _ hm))
          (fun δ hm => (List.mem_cons.mp hm).elim (fun h => by rw [h, hsub0]; exact .head _)
            (fun h => .tail _ h)) dr
      have hsub := fullRelLKB_cutEqSubstR relZeroTerm (.var 0) φL
        (fullRelLKB_eqSymm (.var 0) relZeroTerm List.mem_cons_self) d0w
      rwa [hφLx] at hsub
    · apply FullRelLKBProof.cut (.le relOneTerm (.var 0))
      · exact fullRelLKB_neZeroToOneLe (.var 0) List.mem_cons_self
      · exact .weaken (fun γ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
          (fun h => .tail _ (.tail _ h))) (fun _ h => h) ds

private def relProof_to_fullRelLKB_aux {sys : RelProofSys} {indLvl : Nat}
    (hInd : ∀ {c : Nat} (φ : RelBussForm (c + 1)),
      IsRelSigma1b φ = true → IsRelSigmaKb indLvl φ = true) :
    ∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
      RelProof sys ctx Γ Δ →
      (sys = .s12 → FullS2iProof indLvl Γ Δ) × (sys = .t12 → FullT2iProof indLvl Γ Δ)
  | _, _, _, .ax _ _ _ _ _ h1 h2 => ⟨fun _ => .ax h1 h2, fun _ => .ax h1 h2⟩
  | _, _, _, .botL _ _ _ => ⟨fun _ => .botL List.mem_cons_self, fun _ => .botL List.mem_cons_self⟩
  | _, _, _, .topR _ _ _ => ⟨fun _ => .topR List.mem_cons_self, fun _ => .topR List.mem_cons_self⟩
  | _, _, _, .basicAx _ _ hb _ =>
      ⟨fun _ => .basicAx (.basic hb) List.mem_cons_self,
       fun _ => .basicAx (.basic hb) List.mem_cons_self⟩
  | _, _, _, .weakenL _ _ _ _ d =>
      let ih := relProof_to_fullRelLKB_aux hInd d
      ⟨fun h => .weaken (fun _ hm => .tail _ hm) (fun _ h => h) (ih.1 h),
       fun h => .weaken (fun _ hm => .tail _ hm) (fun _ h => h) (ih.2 h)⟩
  | _, _, _, .weakenR _ _ _ _ d =>
      let ih := relProof_to_fullRelLKB_aux hInd d
      ⟨fun h => .weaken (fun _ h => h) (fun _ hm => .tail _ hm) (ih.1 h),
       fun h => .weaken (fun _ h => h) (fun _ hm => .tail _ hm) (ih.2 h)⟩
  | _, _, _, .exchangeL _ hp d =>
      let ih := relProof_to_fullRelLKB_aux hInd d
      ⟨fun h => .weaken (fun _ hm => hp.mem_iff.mp hm) (fun _ h => h) (ih.1 h),
       fun h => .weaken (fun _ hm => hp.mem_iff.mp hm) (fun _ h => h) (ih.2 h)⟩
  | _, _, _, .exchangeR _ hp d =>
      let ih := relProof_to_fullRelLKB_aux hInd d
      ⟨fun h => .weaken (fun _ h => h) (fun _ hm => hp.mem_iff.mp hm) (ih.1 h),
       fun h => .weaken (fun _ h => h) (fun _ hm => hp.mem_iff.mp hm) (ih.2 h)⟩
  | _, _, _, .contractL _ _ _ d =>
      let ih := relProof_to_fullRelLKB_aux hInd d
      ⟨fun h => .weaken (fun _ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self) id)
          (fun _ h => h) (ih.1 h),
       fun h => .weaken (fun _ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self) id)
          (fun _ h => h) (ih.2 h)⟩
  | _, _, _, .contractR _ _ _ d =>
      let ih := relProof_to_fullRelLKB_aux hInd d
      ⟨fun h => .weaken (fun _ h => h)
          (fun _ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self) id) (ih.1 h),
       fun h => .weaken (fun _ h => h)
          (fun _ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self) id) (ih.2 h)⟩
  | _, _, _, .negL _ _ _ _ d =>
      let ih := relProof_to_fullRelLKB_aux hInd d
      ⟨fun h => .negL (ih.1 h), fun h => .negL (ih.2 h)⟩
  | _, _, _, .negR _ _ _ _ d =>
      let ih := relProof_to_fullRelLKB_aux hInd d
      ⟨fun h => .negR (ih.1 h), fun h => .negR (ih.2 h)⟩
  | _, _, _, .conjL _ _ _ _ d =>
      let ih := relProof_to_fullRelLKB_aux hInd d
      ⟨fun h => .conjL (ih.1 h), fun h => .conjL (ih.2 h)⟩
  | _, _, _, .conjR _ _ _ _ _ d₁ d₂ =>
      let ih₁ := relProof_to_fullRelLKB_aux hInd d₁
      let ih₂ := relProof_to_fullRelLKB_aux hInd d₂
      ⟨fun h => .conjR (ih₁.1 h) (ih₂.1 h), fun h => .conjR (ih₁.2 h) (ih₂.2 h)⟩
  | _, _, _, .disjL _ _ _ _ _ d₁ d₂ =>
      let ih₁ := relProof_to_fullRelLKB_aux hInd d₁
      let ih₂ := relProof_to_fullRelLKB_aux hInd d₂
      ⟨fun h => .disjL (ih₁.1 h) (ih₂.1 h), fun h => .disjL (ih₁.2 h) (ih₂.2 h)⟩
  | _, _, _, .disjR _ _ _ _ _ d =>
      let ih := relProof_to_fullRelLKB_aux hInd d
      ⟨fun h => .disjR (ih.1 h), fun h => .disjR (ih.2 h)⟩
  | _, _, _, .implL _ _ _ _ _ d₁ d₂ =>
      let ih₁ := relProof_to_fullRelLKB_aux hInd d₁
      let ih₂ := relProof_to_fullRelLKB_aux hInd d₂
      ⟨fun h => .implL (ih₁.1 h) (ih₂.1 h), fun h => .implL (ih₁.2 h) (ih₂.2 h)⟩
  | _, _, _, .implR _ _ _ _ _ d =>
      let ih := relProof_to_fullRelLKB_aux hInd d
      ⟨fun h => .implR (ih.1 h), fun h => .implR (ih.2 h)⟩
  | _, _, _, .eqSubst t₁ t₂ φ _ =>
      ⟨fun _ => .eqSubst t₁ t₂ φ, fun _ => .eqSubst t₁ t₂ φ⟩
  | _, _, _, .cut _ _ χ _ d₁ d₂ =>
      let ih₁ := relProof_to_fullRelLKB_aux hInd d₁
      let ih₂ := relProof_to_fullRelLKB_aux hInd d₂
      ⟨fun h => .cut χ (ih₁.1 h) (ih₂.1 h), fun h => .cut χ (ih₁.2 h) (ih₂.2 h)⟩
  | _, _, _, .pind _ _ φ hok t d₀ ds =>
      let ih₀ := relProof_to_fullRelLKB_aux hInd d₀
      let ihs := relProof_to_fullRelLKB_aux hInd ds
      ⟨fun h => by
          rw [h] at hok
          exact fullRelLKB_pind_from_pos φ t (hInd φ hok) (ih₀.1 h) (ihs.1 h),
       fun h => by rw [h] at hok; cases hok⟩
  | _, _, _, .ind _ _ φ hok t d₀ ds =>
      let ih₀ := relProof_to_fullRelLKB_aux hInd d₀
      let ihs := relProof_to_fullRelLKB_aux hInd ds
      ⟨fun h => (by rw [h] at hok; cases hok.1),
       fun h =>
          .ind φ t rfl (hInd φ hok.2) (ih₀.2 h)
            (.weaken (fun γ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
                (fun hm' => .tail _ (.tail _ hm')))
              (fun _ h => h) (ihs.2 h))⟩
  | _, _, _, .exBL _ _ _ _ _ d =>
      let ih := relProof_to_fullRelLKB_aux hInd d
      ⟨fun h => .exBL (ih.1 h), fun h => .exBL (ih.2 h)⟩
  | _, _, _, .exBR _ _ _ u _ _ d₁ d₂ =>
      let ih₁ := relProof_to_fullRelLKB_aux hInd d₁
      let ih₂ := relProof_to_fullRelLKB_aux hInd d₂
      ⟨fun h => .exBR u (ih₁.1 h) (ih₂.1 h), fun h => .exBR u (ih₁.2 h) (ih₂.2 h)⟩
  | _, _, _, .allBR _ _ _ _ _ d =>
      let ih := relProof_to_fullRelLKB_aux hInd d
      ⟨fun h => .allBR (ih.1 h), fun h => .allBR (ih.2 h)⟩
  | _, _, _, .exSharpL _ _ _ _ _ d =>
      let ih := relProof_to_fullRelLKB_aux hInd d
      ⟨fun h => .exSharpL (ih.1 h), fun h => .exSharpL (ih.2 h)⟩
  | _, _, _, .exSharpR _ _ _ u _ _ d₁ d₂ =>
      let ih₁ := relProof_to_fullRelLKB_aux hInd d₁
      let ih₂ := relProof_to_fullRelLKB_aux hInd d₂
      ⟨fun h => .exSharpR u (ih₁.1 h) (ih₂.1 h), fun h => .exSharpR u (ih₁.2 h) (ih₂.2 h)⟩
  | _, _, _, .allSharpL _ _ _ u _ _ d₁ d₂ =>
      let ih₁ := relProof_to_fullRelLKB_aux hInd d₁
      let ih₂ := relProof_to_fullRelLKB_aux hInd d₂
      ⟨fun h => .allSharpL u (ih₁.1 h) (ih₂.1 h), fun h => .allSharpL u (ih₁.2 h) (ih₂.2 h)⟩
  | _, _, _, .allSharpR _ _ _ _ _ d =>
      let ih := relProof_to_fullRelLKB_aux hInd d
      ⟨fun h => .allSharpR (ih.1 h), fun h => .allSharpR (ih.2 h)⟩

/-- Unconditional embedding of `S12AlphaProof ctx Γ Δ` into `FullS2iProof 1 Γ Δ`. -/
def s12Alpha_to_fullS2i {ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (π : S12AlphaProof ctx Γ Δ) : FullS2iProof 1 Γ Δ :=
  (relProof_to_fullRelLKB_aux (indLvl := 1) (fun _ h => h) π).1 rfl

/-- Unconditional embedding of `T12AlphaProof ctx Γ Δ` into `FullT2iProof 1 Γ Δ`. -/
def t12Alpha_to_fullT2i {ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (π : T12AlphaProof ctx Γ Δ) : FullT2iProof 1 Γ Δ :=
  (relProof_to_fullRelLKB_aux (indLvl := 1) (fun _ h => h) π).2 rfl

/-- Embedding of `S12AlphaProof ctx Γ Δ` on any `Σ^b_1(α)` sequent into free-cut-free
`S2iProof 1 Γ Δ`. -/
def s12Alpha_to_s2i_one {ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (hΓ : AllRelSigmaKb 1 Γ) (hΔ : AllRelSigmaKb 1 Δ)
    (π : S12AlphaProof ctx Γ Δ) : S2iProof 1 Γ Δ :=
  s2i_free_cut_elim hΓ hΔ (s12Alpha_to_fullS2i π)

/-- Embedding of `T12AlphaProof ctx Γ Δ` on any `Σ^b_1(α)` sequent into free-cut-free
`T2iProof 1 Γ Δ`. -/
def t12Alpha_to_t2i_one {ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (hΓ : AllRelSigmaKb 1 Γ) (hΔ : AllRelSigmaKb 1 Δ)
    (π : T12AlphaProof ctx Γ Δ) : T2iProof 1 Γ Δ :=
  t2i_free_cut_elim hΓ hΔ (t12Alpha_to_fullT2i π)

private def relHighProof_to_fullRelLKB_aux {sys : RelHighSys} :
    ∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
      RelHighProof sys ctx Γ Δ →
      (sys = .s22 → FullS2iProof 2 Γ Δ) × (sys = .t22 → FullT2iProof 2 Γ Δ)
  | _, _, _, .ax _ _ _ h1 h2 => ⟨fun _ => .ax h1 h2, fun _ => .ax h1 h2⟩
  | _, _, _, .botL _ _ => ⟨fun _ => .botL List.mem_cons_self, fun _ => .botL List.mem_cons_self⟩
  | _, _, _, .topR _ _ => ⟨fun _ => .topR List.mem_cons_self, fun _ => .topR List.mem_cons_self⟩
  | _, _, _, .basicAx _ _ hb =>
      ⟨fun _ => .basicAx (.basic hb) List.mem_cons_self,
       fun _ => .basicAx (.basic hb) List.mem_cons_self⟩
  | _, _, _, .arithAx _ _ ha =>
      ⟨fun _ => .basicAx (.arith ha) List.mem_cons_self,
       fun _ => .basicAx (.arith ha) List.mem_cons_self⟩
  | _, _, _, .weakenL _ _ _ d =>
      let ih := relHighProof_to_fullRelLKB_aux d
      ⟨fun h => .weaken (fun _ hm => .tail _ hm) (fun _ h => h) (ih.1 h),
       fun h => .weaken (fun _ hm => .tail _ hm) (fun _ h => h) (ih.2 h)⟩
  | _, _, _, .weakenR _ _ _ d =>
      let ih := relHighProof_to_fullRelLKB_aux d
      ⟨fun h => .weaken (fun _ h => h) (fun _ hm => .tail _ hm) (ih.1 h),
       fun h => .weaken (fun _ h => h) (fun _ hm => .tail _ hm) (ih.2 h)⟩
  | _, _, _, .exchangeL _ hp d =>
      let ih := relHighProof_to_fullRelLKB_aux d
      ⟨fun h => .weaken (fun _ hm => hp.mem_iff.mp hm) (fun _ h => h) (ih.1 h),
       fun h => .weaken (fun _ hm => hp.mem_iff.mp hm) (fun _ h => h) (ih.2 h)⟩
  | _, _, _, .exchangeR _ hp d =>
      let ih := relHighProof_to_fullRelLKB_aux d
      ⟨fun h => .weaken (fun _ h => h) (fun _ hm => hp.mem_iff.mp hm) (ih.1 h),
       fun h => .weaken (fun _ h => h) (fun _ hm => hp.mem_iff.mp hm) (ih.2 h)⟩
  | _, _, _, .contractL _ _ _ d =>
      let ih := relHighProof_to_fullRelLKB_aux d
      ⟨fun h => .weaken (fun _ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self) id)
          (fun _ h => h) (ih.1 h),
       fun h => .weaken (fun _ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self) id)
          (fun _ h => h) (ih.2 h)⟩
  | _, _, _, .contractR _ _ _ d =>
      let ih := relHighProof_to_fullRelLKB_aux d
      ⟨fun h => .weaken (fun _ h => h)
          (fun _ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self) id) (ih.1 h),
       fun h => .weaken (fun _ h => h)
          (fun _ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self) id) (ih.2 h)⟩
  | _, _, _, .negL _ _ _ _ d =>
      let ih := relHighProof_to_fullRelLKB_aux d
      ⟨fun h => .negL (ih.1 h), fun h => .negL (ih.2 h)⟩
  | _, _, _, .negR _ _ _ _ d =>
      let ih := relHighProof_to_fullRelLKB_aux d
      ⟨fun h => .negR (ih.1 h), fun h => .negR (ih.2 h)⟩
  | _, _, _, .conjL _ _ _ _ d =>
      let ih := relHighProof_to_fullRelLKB_aux d
      ⟨fun h => .conjL (ih.1 h), fun h => .conjL (ih.2 h)⟩
  | _, _, _, .conjR _ _ _ _ d₁ d₂ =>
      let ih₁ := relHighProof_to_fullRelLKB_aux d₁
      let ih₂ := relHighProof_to_fullRelLKB_aux d₂
      ⟨fun h => .conjR (ih₁.1 h) (ih₂.1 h), fun h => .conjR (ih₁.2 h) (ih₂.2 h)⟩
  | _, _, _, .disjL _ _ _ _ d₁ d₂ =>
      let ih₁ := relHighProof_to_fullRelLKB_aux d₁
      let ih₂ := relHighProof_to_fullRelLKB_aux d₂
      ⟨fun h => .disjL (ih₁.1 h) (ih₂.1 h), fun h => .disjL (ih₁.2 h) (ih₂.2 h)⟩
  | _, _, _, .disjR _ _ _ _ d =>
      let ih := relHighProof_to_fullRelLKB_aux d
      ⟨fun h => .disjR (ih.1 h), fun h => .disjR (ih.2 h)⟩
  | _, _, _, .implL _ _ _ _ _ d₁ d₂ =>
      let ih₁ := relHighProof_to_fullRelLKB_aux d₁
      let ih₂ := relHighProof_to_fullRelLKB_aux d₂
      ⟨fun h => .implL (ih₁.1 h) (ih₂.1 h), fun h => .implL (ih₁.2 h) (ih₂.2 h)⟩
  | _, _, _, .implR _ _ _ _ _ d =>
      let ih := relHighProof_to_fullRelLKB_aux d
      ⟨fun h => .implR (ih.1 h), fun h => .implR (ih.2 h)⟩
  | _, _, _, .eqSubst t₁ t₂ φ _ =>
      ⟨fun _ => .eqSubst t₁ t₂ φ, fun _ => .eqSubst t₁ t₂ φ⟩
  | _, _, _, .cut _ _ χ _ d₁ d₂ =>
      let ih₁ := relHighProof_to_fullRelLKB_aux d₁
      let ih₂ := relHighProof_to_fullRelLKB_aux d₂
      ⟨fun h => .cut χ (ih₁.1 h) (ih₂.1 h), fun h => .cut χ (ih₁.2 h) (ih₂.2 h)⟩
  | _, _, _, .pindSigma2b _ _ φ hsys hφ t d₀ ds =>
      let ih₀ := relHighProof_to_fullRelLKB_aux d₀
      let ihs := relHighProof_to_fullRelLKB_aux ds
      ⟨fun h => fullRelLKB_pind_from_pos φ t (isRelSigmaKb_two_of_isRelSigma2b hφ) (ih₀.1 h) (ihs.1 h),
       fun h => by rw [h] at hsys; cases hsys⟩
  | _, _, _, .indSigma2b _ _ φ hsys hφ t d₀ ds =>
      let ih₀ := relHighProof_to_fullRelLKB_aux d₀
      let ihs := relHighProof_to_fullRelLKB_aux ds
      ⟨fun h => (by rw [h] at hsys; cases hsys),
       fun h => .ind φ t rfl (isRelSigmaKb_two_of_isRelSigma2b hφ) (ih₀.2 h)
          (.weaken (fun γ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
              (fun hm' => .tail _ (.tail _ hm')))
            (fun _ h => h) (ihs.2 h))⟩
  | _, _, _, .exBL _ _ _ _ d =>
      let ih := relHighProof_to_fullRelLKB_aux d
      ⟨fun h => .exBL (ih.1 h), fun h => .exBL (ih.2 h)⟩
  | _, _, _, .exBR _ _ _ u _ d₁ d₂ =>
      let ih₁ := relHighProof_to_fullRelLKB_aux d₁
      let ih₂ := relHighProof_to_fullRelLKB_aux d₂
      ⟨fun h => .exBR u (ih₁.1 h) (ih₂.1 h), fun h => .exBR u (ih₁.2 h) (ih₂.2 h)⟩
  | _, _, _, .allBL _ _ _ u _ _ d₁ d₂ =>
      let ih₁ := relHighProof_to_fullRelLKB_aux d₁
      let ih₂ := relHighProof_to_fullRelLKB_aux d₂
      ⟨fun h => .allBL u (ih₁.1 h) (ih₂.1 h), fun h => .allBL u (ih₁.2 h) (ih₂.2 h)⟩
  | _, _, _, .allBR _ _ _ _ d =>
      let ih := relHighProof_to_fullRelLKB_aux d
      ⟨fun h => .allBR (ih.1 h), fun h => .allBR (ih.2 h)⟩
  | _, _, _, .exSharpL _ _ _ _ d =>
      let ih := relHighProof_to_fullRelLKB_aux d
      ⟨fun h => .exSharpL (ih.1 h), fun h => .exSharpL (ih.2 h)⟩
  | _, _, _, .exSharpR _ _ _ u _ d₁ d₂ =>
      let ih₁ := relHighProof_to_fullRelLKB_aux d₁
      let ih₂ := relHighProof_to_fullRelLKB_aux d₂
      ⟨fun h => .exSharpR u (ih₁.1 h) (ih₂.1 h), fun h => .exSharpR u (ih₁.2 h) (ih₂.2 h)⟩
  | _, _, _, .allSharpL _ _ _ u _ d₁ d₂ =>
      let ih₁ := relHighProof_to_fullRelLKB_aux d₁
      let ih₂ := relHighProof_to_fullRelLKB_aux d₂
      ⟨fun h => .allSharpL u (ih₁.1 h) (ih₂.1 h), fun h => .allSharpL u (ih₁.2 h) (ih₂.2 h)⟩
  | _, _, _, .allSharpR _ _ _ _ d =>
      let ih := relHighProof_to_fullRelLKB_aux d
      ⟨fun h => .allSharpR (ih.1 h), fun h => .allSharpR (ih.2 h)⟩

/-- Unconditional embedding of `RelS22AlphaProof ctx Γ Δ` into `FullS2iProof 2 Γ Δ`. -/
def relS22Alpha_to_fullS2i {ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (π : RelS22AlphaProof ctx Γ Δ) : FullS2iProof 2 Γ Δ :=
  (relHighProof_to_fullRelLKB_aux π).1 rfl

/-- Unconditional embedding of `RelT22AlphaProof ctx Γ Δ` into `FullT2iProof 2 Γ Δ`. -/
def relT22Alpha_to_fullT2i {ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (π : RelT22AlphaProof ctx Γ Δ) : FullT2iProof 2 Γ Δ :=
  (relHighProof_to_fullRelLKB_aux π).2 rfl

/-- Embedding of `RelS22AlphaProof ctx Γ Δ` on any `Σ^b_2(α)` sequent into free-cut-free
`S2iProof 2 Γ Δ`. -/
def relS22Alpha_to_s2i_two {ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (hΓ : AllRelSigmaKb 2 Γ) (hΔ : AllRelSigmaKb 2 Δ)
    (π : RelS22AlphaProof ctx Γ Δ) : S2iProof 2 Γ Δ :=
  s2i_free_cut_elim hΓ hΔ (relS22Alpha_to_fullS2i π)

/-- Embedding of `RelT22AlphaProof ctx Γ Δ` on any `Σ^b_2(α)` sequent into free-cut-free
`T2iProof 2 Γ Δ`. -/
def relT22Alpha_to_t2i_two {ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (hΓ : AllRelSigmaKb 2 Γ) (hΔ : AllRelSigmaKb 2 Δ)
    (π : RelT22AlphaProof ctx Γ Δ) : T2iProof 2 Γ Δ :=
  t2i_free_cut_elim hΓ hΔ (relT22Alpha_to_fullT2i π)

end PNP.BussHierarchyArbitraryLevel
