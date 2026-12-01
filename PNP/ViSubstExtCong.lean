/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ViSubstExtCore

/-!
# Full `ViProof` String-Definition Extensionality Congruence (`vi_substStr_extCong`)

Lifts `V0ExtProof` extensionality congruence (`v0Ext_of_strDefExtEqForm`,
`v0Ext_extStrDef_iff_renameStr`) to full two-sorted `ViProof i` proofs (`vi_substStr_extCong`,
`vi_extStrDef_rename_iff`) by mutual induction on quantifier depth returning one-way sequent
pairs (keeping every `ViProof.cut` inside `Σ^B_i ∪ Π^B_i`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SecondOrderPHHierarchy

open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BoundedDepthFregeAndInterpolation
open PNP.SecondOrderBoundedArith
open PNP.HeytingRefutationLattice hiding Word
open PNP.HeytingFPBinaryBridge

/-! ### Section 1: Freshness Bounds, Rank Preservation, and Bound-Variable Invariants -/

/-- Maximum numeric variable index appearing anywhere in a `List SOFormula`. -/
def soListMaxNumVar : List SOFormula → Nat
  | [] => 0
  | φ :: Γ => max φ.maxNumVar (soListMaxNumVar Γ)

/-- Every member of `Γ` has `maxNumVar ≤ soListMaxNumVar Γ`. -/
theorem soListMaxNumVar_mem {Γ : List SOFormula} {φ : SOFormula} (h : φ ∈ Γ) :
    φ.maxNumVar ≤ soListMaxNumVar Γ := by
  induction Γ with
  | nil => cases h
  | cons a t ih =>
      rcases List.mem_cons.mp h with rfl | ht
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih ht) (Nat.le_max_right _ _)

/-- Maximum string variable index appearing anywhere in a `List SOFormula`. -/
def soListMaxStrVar : List SOFormula → Nat
  | [] => 0
  | φ :: Γ => max φ.maxStrVar (soListMaxStrVar Γ)

/-- Every member of `Γ` has `maxStrVar ≤ soListMaxStrVar Γ`. -/
theorem soListMaxStrVar_mem {Γ : List SOFormula} {φ : SOFormula} (h : φ ∈ Γ) :
    φ.maxStrVar ≤ soListMaxStrVar Γ := by
  induction Γ with
  | nil => cases h
  | cons a t ih =>
      rcases List.mem_cons.mp h with rfl | ht
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih ht) (Nat.le_max_right _ _)

/-- Maximum numeric variable index occurring in length terms of a declaration context `L`. -/
def lenCtxMaxNumVar : List (Nat × NumTerm) → Nat
  | [] => 0
  | (_, t) :: L => max t.maxVar (lenCtxMaxNumVar L)

/-- Every entry `p ∈ L` has `p.2.maxVar ≤ lenCtxMaxNumVar L`. -/
theorem lenCtxMaxNumVar_mem {L : List (Nat × NumTerm)} {p : Nat × NumTerm} (h : p ∈ L) :
    p.2.maxVar ≤ lenCtxMaxNumVar L := by
  induction L with
  | nil => cases h
  | cons a t ih =>
      rcases List.mem_cons.mp h with rfl | ht
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih ht) (Nat.le_max_right _ _)

/-- Maximum string variable index occurring in keys or length terms of `L`. -/
def lenCtxMaxStrVar : List (Nat × NumTerm) → Nat
  | [] => 0
  | (X, t) :: L => max (max X (numTermMaxStrVar t)) (lenCtxMaxStrVar L)

/-- Every entry `p ∈ L` has `p.1 ≤ lenCtxMaxStrVar L` and `numTermMaxStrVar p.2 ≤ lenCtxMaxStrVar L`. -/
theorem lenCtxMaxStrVar_mem {L : List (Nat × NumTerm)} {p : Nat × NumTerm} (h : p ∈ L) :
    p.1 ≤ lenCtxMaxStrVar L ∧ numTermMaxStrVar p.2 ≤ lenCtxMaxStrVar L := by
  induction L with
  | nil => cases h
  | cons a t ih =>
      rcases List.mem_cons.mp h with rfl | ht
      · exact ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _),
          Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)⟩
      · exact ⟨Nat.le_trans (ih ht).1 (Nat.le_max_right _ _),
          Nat.le_trans (ih ht).2 (Nat.le_max_right _ _)⟩

/-- A fresh string index `Z > lenCtxMaxStrVar L` does not collide with any declaration in `L`. -/
theorem lenCtx_fresh_of_gt {L : List (Nat × NumTerm)} {Z : Nat} (hZ : lenCtxMaxStrVar L < Z) :
    ∀ p ∈ L, p.1 ≠ Z ∧ p.2.hasStrVar Z = false := fun p hp =>
  have hle := lenCtxMaxStrVar_mem hp
  ⟨by omega, numTerm_hasStrVar_of_gt p.2 (by omega)⟩

/-- Fresh string index `Z > soListMaxStrVar Γ` does not occur free in any formula of `Γ`. -/
theorem soList_fresh_of_gt {Γ : List SOFormula} {Z : Nat} (hZ : soListMaxStrVar Γ < Z) :
    ∀ γ ∈ Γ, γ.hasFreeStrVar Z = false := fun γ hγ =>
  SOFormula.hasFreeStrVar_false_of_hasStrVar_false γ
    (SOFormula.hasStrVar_of_gt γ (by have := soListMaxStrVar_mem hγ; omega))

/-- Prepending a formula satisfying `IsSigmaOrPiB k` preserves `AllSigmaOrPiB k`. -/
theorem allSigmaOrPiB_cons {k : Nat} {φ : SOFormula} {Γ : List SOFormula}
    (hφ : IsSigmaOrPiB k φ = true) (hΓ : AllSigmaOrPiB k Γ = true) :
    AllSigmaOrPiB k (φ :: Γ) = true := by
  dsimp only [AllSigmaOrPiB] at hΓ ⊢
  simp [hφ, hΓ]

/-- Prepending a string-quantifier-free `.s0 b` preserves `AllSigmaOrPiB k`. -/
theorem allSigmaOrPiB_s0 {k : Nat} (b : SigmaB0Form) {Γ : List SOFormula}
    (hΓ : AllSigmaOrPiB k Γ = true) :
    AllSigmaOrPiB k (.s0 b :: Γ) = true :=
  allSigmaOrPiB_cons (by simp [IsSigmaOrPiB]) hΓ

private theorem isSigmaPiB_eq_of_toSOCanonSO_aux (i : Nat) :
    ∀ (φ₁ φ₂ : SOFormula) (eN₁ eS₁ eN₂ eS₂ : Nat → Option Nat),
      toSOCanonSO eN₁ eS₁ φ₁ = toSOCanonSO eN₂ eS₂ φ₂ →
      IsSigmaB i φ₁ = IsSigmaB i φ₂ ∧ IsPiB i φ₁ = IsPiB i φ₂ := by
  induction i with
  | zero =>
      intro φ₁
      induction φ₁ with
      | s0 _ =>
          intro φ₂ eN₁ eS₁ eN₂ eS₂ h
          cases φ₂ <;> first | exact ⟨rfl, rfl⟩ | simp [toSOCanonSO] at h
      | neg ψ₁ ih =>
          intro φ₂ eN₁ eS₁ eN₂ eS₂ h
          cases φ₂ with
          | neg ψ₂ =>
              simp only [toSOCanonSO, SOCanon.neg.injEq] at h
              have ih' := ih ψ₂ eN₁ eS₁ eN₂ eS₂ h
              simp [isSigmaB_neg, isPiB_neg, ih'.1, ih'.2]
          | _ => simp [toSOCanonSO] at h
      | and a₁ b₁ iha ihb =>
          intro φ₂ eN₁ eS₁ eN₂ eS₂ h
          cases φ₂ with
          | and a₂ b₂ =>
              simp only [toSOCanonSO, SOCanon.and.injEq] at h
              have ha := iha a₂ eN₁ eS₁ eN₂ eS₂ h.1
              have hb := ihb b₂ eN₁ eS₁ eN₂ eS₂ h.2
              simp only [isSigmaB_zero, isPiB_zero, hasNoStrQuant] at ha hb ⊢
              rw [ha.1, hb.1]; exact ⟨rfl, rfl⟩
          | _ => simp [toSOCanonSO] at h
      | or a₁ b₁ iha ihb =>
          intro φ₂ eN₁ eS₁ eN₂ eS₂ h
          cases φ₂ with
          | or a₂ b₂ =>
              simp only [toSOCanonSO, SOCanon.or.injEq] at h
              have ha := iha a₂ eN₁ eS₁ eN₂ eS₂ h.1
              have hb := ihb b₂ eN₁ eS₁ eN₂ eS₂ h.2
              simp only [isSigmaB_zero, isPiB_zero, hasNoStrQuant] at ha hb ⊢
              rw [ha.1, hb.1]; exact ⟨rfl, rfl⟩
          | _ => simp [toSOCanonSO] at h
      | imp a₁ b₁ iha ihb =>
          intro φ₂ eN₁ eS₁ eN₂ eS₂ h
          cases φ₂ with
          | imp a₂ b₂ =>
              simp only [toSOCanonSO, SOCanon.imp.injEq] at h
              have ha := iha a₂ eN₁ eS₁ eN₂ eS₂ h.1
              have hb := ihb b₂ eN₁ eS₁ eN₂ eS₂ h.2
              simp only [isSigmaB_zero, isPiB_zero, hasNoStrQuant] at ha hb ⊢
              rw [ha.1, hb.1]; exact ⟨rfl, rfl⟩
          | _ => simp [toSOCanonSO] at h
      | bAll _ _ ψ₁ ih =>
          intro φ₂ eN₁ eS₁ eN₂ eS₂ h
          cases φ₂ with
          | bAll x₂ _ ψ₂ =>
              simp only [toSOCanonSO, SOCanon.bAll.injEq] at h
              have ih' := ih ψ₂ (pushDBEnv _ eN₁) eS₁ (pushDBEnv x₂ eN₂) eS₂ h.2
              simp only [isSigmaB_zero, isPiB_zero, hasNoStrQuant] at ih' ⊢
              exact ih'
          | _ => simp [toSOCanonSO] at h
      | bEx _ _ ψ₁ ih =>
          intro φ₂ eN₁ eS₁ eN₂ eS₂ h
          cases φ₂ with
          | bEx x₂ _ ψ₂ =>
              simp only [toSOCanonSO, SOCanon.bEx.injEq] at h
              have ih' := ih ψ₂ (pushDBEnv _ eN₁) eS₁ (pushDBEnv x₂ eN₂) eS₂ h.2
              simp only [isSigmaB_zero, isPiB_zero, hasNoStrQuant] at ih' ⊢
              exact ih'
          | _ => simp [toSOCanonSO] at h
      | exStr _ _ _ =>
          intro φ₂ eN₁ eS₁ eN₂ eS₂ h
          cases φ₂ <;> first | exact ⟨rfl, rfl⟩ | simp [toSOCanonSO] at h
      | allStr _ _ _ =>
          intro φ₂ eN₁ eS₁ eN₂ eS₂ h
          cases φ₂ <;> first | exact ⟨rfl, rfl⟩ | simp [toSOCanonSO] at h
  | succ k ihk =>
      intro φ₁
      induction φ₁ with
      | s0 _ =>
          intro φ₂ eN₁ eS₁ eN₂ eS₂ h
          cases φ₂ <;> first | exact ⟨rfl, rfl⟩ | simp [toSOCanonSO] at h
      | neg ψ₁ ih =>
          intro φ₂ eN₁ eS₁ eN₂ eS₂ h
          cases φ₂ with
          | neg ψ₂ =>
              simp only [toSOCanonSO, SOCanon.neg.injEq] at h
              have ih' := ih ψ₂ eN₁ eS₁ eN₂ eS₂ h
              simp [isSigmaB_neg, isPiB_neg, ih'.1, ih'.2]
          | _ => simp [toSOCanonSO] at h
      | and a₁ b₁ iha ihb =>
          intro φ₂ eN₁ eS₁ eN₂ eS₂ h
          cases φ₂ with
          | and a₂ b₂ =>
              simp only [toSOCanonSO, SOCanon.and.injEq] at h
              have ha := iha a₂ eN₁ eS₁ eN₂ eS₂ h.1
              have hb := ihb b₂ eN₁ eS₁ eN₂ eS₂ h.2
              simp [ha.1, ha.2, hb.1, hb.2]
          | _ => simp [toSOCanonSO] at h
      | or a₁ b₁ iha ihb =>
          intro φ₂ eN₁ eS₁ eN₂ eS₂ h
          cases φ₂ with
          | or a₂ b₂ =>
              simp only [toSOCanonSO, SOCanon.or.injEq] at h
              have ha := iha a₂ eN₁ eS₁ eN₂ eS₂ h.1
              have hb := ihb b₂ eN₁ eS₁ eN₂ eS₂ h.2
              simp [ha.1, ha.2, hb.1, hb.2]
          | _ => simp [toSOCanonSO] at h
      | imp a₁ b₁ iha ihb =>
          intro φ₂ eN₁ eS₁ eN₂ eS₂ h
          cases φ₂ with
          | imp a₂ b₂ =>
              simp only [toSOCanonSO, SOCanon.imp.injEq] at h
              have ha := iha a₂ eN₁ eS₁ eN₂ eS₂ h.1
              have hb := ihb b₂ eN₁ eS₁ eN₂ eS₂ h.2
              simp [ha.1, ha.2, hb.1, hb.2]
          | _ => simp [toSOCanonSO] at h
      | bAll _ _ ψ₁ ih =>
          intro φ₂ eN₁ eS₁ eN₂ eS₂ h
          cases φ₂ with
          | bAll x₂ _ ψ₂ =>
              simp only [toSOCanonSO, SOCanon.bAll.injEq] at h
              have ih' := ih ψ₂ (pushDBEnv _ eN₁) eS₁ (pushDBEnv x₂ eN₂) eS₂ h.2
              simp [ih'.1, ih'.2]
          | _ => simp [toSOCanonSO] at h
      | bEx _ _ ψ₁ ih =>
          intro φ₂ eN₁ eS₁ eN₂ eS₂ h
          cases φ₂ with
          | bEx x₂ _ ψ₂ =>
              simp only [toSOCanonSO, SOCanon.bEx.injEq] at h
              have ih' := ih ψ₂ (pushDBEnv _ eN₁) eS₁ (pushDBEnv x₂ eN₂) eS₂ h.2
              simp [ih'.1, ih'.2]
          | _ => simp [toSOCanonSO] at h
      | exStr X₁ t₁ ψ₁ ih =>
          intro φ₂ eN₁ eS₁ eN₂ eS₂ h
          cases φ₂ with
          | exStr X₂ t₂ ψ₂ =>
              have hk := (ihk (.exStr X₁ t₁ ψ₁) (.exStr X₂ t₂ ψ₂) eN₁ eS₁ eN₂ eS₂ h).1
              simp only [toSOCanonSO, SOCanon.exStr.injEq] at h
              have ih' := ih ψ₂ eN₁ (pushDBEnv X₁ eS₁) eN₂ (pushDBEnv X₂ eS₂) h.2
              simp [isSigmaB_succ_exStr, isPiB_succ_exStr, ih'.1, hk]
          | _ => simp [toSOCanonSO] at h
      | allStr X₁ t₁ ψ₁ ih =>
          intro φ₂ eN₁ eS₁ eN₂ eS₂ h
          cases φ₂ with
          | allStr X₂ t₂ ψ₂ =>
              have hk := (ihk (.allStr X₁ t₁ ψ₁) (.allStr X₂ t₂ ψ₂) eN₁ eS₁ eN₂ eS₂ h).2
              simp only [toSOCanonSO, SOCanon.allStr.injEq] at h
              have ih' := ih ψ₂ eN₁ (pushDBEnv X₁ eS₁) eN₂ (pushDBEnv X₂ eS₂) h.2
              simp [isSigmaB_succ_allStr, isPiB_succ_allStr, hk, ih'.2]
          | _ => simp [toSOCanonSO] at h

/-- Formulas with identical de-Bruijn canonicalization have identical `IsSigmaB i` and `IsPiB i`
ranks for every level `i`. -/
theorem isSigmaPiB_eq_of_toSOCanonSO (i : Nat) {φ₁ φ₂ : SOFormula}
    {eN₁ eS₁ eN₂ eS₂ : Nat → Option Nat}
    (h : toSOCanonSO eN₁ eS₁ φ₁ = toSOCanonSO eN₂ eS₂ φ₂) :
    IsSigmaB i φ₁ = IsSigmaB i φ₂ ∧ IsPiB i φ₁ = IsPiB i φ₂ :=
  isSigmaPiB_eq_of_toSOCanonSO_aux i φ₁ φ₂ eN₁ eS₁ eN₂ eS₂ h

/-- Canonical equivalence preserves `IsSigmaOrPiB i`. -/
theorem isSigmaOrPiB_eq_of_toSOCanonSO {φ₁ φ₂ : SOFormula} {eN₁ eS₁ eN₂ eS₂ : Nat → Option Nat}
    (h : toSOCanonSO eN₁ eS₁ φ₁ = toSOCanonSO eN₂ eS₂ φ₂) (i : Nat) :
    IsSigmaOrPiB i φ₁ = IsSigmaOrPiB i φ₂ := by
  have hsp := isSigmaPiB_eq_of_toSOCanonSO i h
  simp only [IsSigmaOrPiB, hsp.1, hsp.2]

private theorem isSigmaPiB_substStrRaw_aux (Y : Nat) (F : SigmaB0StrDef) :
    ∀ (i : Nat) (φ : SOFormula),
      IsSigmaB i (φ.substStrRaw Y F) = IsSigmaB i φ ∧
      IsPiB i (φ.substStrRaw Y F) = IsPiB i φ
  | 0, .s0 _ => by simp [SOFormula.substStrRaw, isSigmaB_s0, isPiB_s0]
  | 0, .neg φ => by
      have ih := isSigmaPiB_substStrRaw_aux Y F 0 φ
      simp [SOFormula.substStrRaw, isSigmaB_neg, isPiB_neg, ih.1, ih.2]
  | 0, .and φ ψ | 0, .or φ ψ | 0, .imp φ ψ => by
      have i1 := isSigmaPiB_substStrRaw_aux Y F 0 φ
      have i2 := isSigmaPiB_substStrRaw_aux Y F 0 ψ
      simp only [SOFormula.substStrRaw, isSigmaB_zero, isPiB_zero, hasNoStrQuant] at i1 i2 ⊢
      rw [i1.1, i2.1]; exact ⟨rfl, rfl⟩
  | 0, .bAll _ _ φ | 0, .bEx _ _ φ => by
      have ih := isSigmaPiB_substStrRaw_aux Y F 0 φ
      simp only [SOFormula.substStrRaw, isSigmaB_zero, isPiB_zero, hasNoStrQuant] at ih ⊢
      rw [ih.1]; exact ⟨rfl, rfl⟩
  | 0, .exStr W _ φ | 0, .allStr W _ φ => by
      dsimp only [SOFormula.substStrRaw]
      by_cases hWY : W = Y <;> simp [hWY, isSigmaB_zero, isPiB_zero, hasNoStrQuant]
  | k + 1, .s0 _ => by simp [SOFormula.substStrRaw, isSigmaB_s0, isPiB_s0]
  | k + 1, .neg φ => by
      have ih := isSigmaPiB_substStrRaw_aux Y F (k + 1) φ
      simp [SOFormula.substStrRaw, isSigmaB_neg, isPiB_neg, ih.1, ih.2]
  | k + 1, .and φ ψ | k + 1, .or φ ψ | k + 1, .imp φ ψ => by
      have i1 := isSigmaPiB_substStrRaw_aux Y F (k + 1) φ
      have i2 := isSigmaPiB_substStrRaw_aux Y F (k + 1) ψ
      simp [SOFormula.substStrRaw, i1.1, i1.2, i2.1, i2.2]
  | k + 1, .bAll _ _ φ | k + 1, .bEx _ _ φ => by
      have ih := isSigmaPiB_substStrRaw_aux Y F (k + 1) φ
      simp [SOFormula.substStrRaw, ih.1, ih.2]
  | k + 1, .exStr W t φ => by
      dsimp only [SOFormula.substStrRaw]
      by_cases hWY : W = Y
      · have hex : ∀ (i : Nat) (t₁ t₂ : NumTerm) (ψ : SOFormula),
            IsSigmaB i (.exStr W t₁ ψ) = IsSigmaB i (.exStr W t₂ ψ) := by
          intro i; induction i with
          | zero => intros; simp [isSigmaB_zero, hasNoStrQuant]
          | succ m _ => intros; simp [isSigmaB_succ_exStr]
        simp only [hWY, ↓reduceIte, isSigmaB_succ_exStr, isPiB_succ_exStr]
        refine ⟨trivial, ?_⟩
        rw [← hWY]
        exact hex k _ t φ
      · simp only [hWY, ↓reduceIte, isSigmaB_succ_exStr, isPiB_succ_exStr]
        have i1 := isSigmaPiB_substStrRaw_aux Y F (k + 1) φ
        have i2 := isSigmaPiB_substStrRaw_aux Y F k (.exStr W t φ)
        dsimp only [SOFormula.substStrRaw] at i2
        simp only [hWY, ↓reduceIte] at i2
        exact ⟨i1.1, i2.1⟩
  | k + 1, .allStr W t φ => by
      dsimp only [SOFormula.substStrRaw]
      by_cases hWY : W = Y
      · have hall : ∀ (i : Nat) (t₁ t₂ : NumTerm) (ψ : SOFormula),
            IsPiB i (.allStr W t₁ ψ) = IsPiB i (.allStr W t₂ ψ) := by
          intro i; induction i with
          | zero => intros; simp [isPiB_zero, hasNoStrQuant]
          | succ m _ => intros; simp [isPiB_succ_allStr]
        simp only [hWY, ↓reduceIte, isSigmaB_succ_allStr, isPiB_succ_allStr]
        refine ⟨?_, trivial⟩
        rw [← hWY]
        exact hall k _ t φ
      · simp only [hWY, ↓reduceIte, isSigmaB_succ_allStr, isPiB_succ_allStr]
        have i1 := isSigmaPiB_substStrRaw_aux Y F k (.allStr W t φ)
        have i2 := isSigmaPiB_substStrRaw_aux Y F (k + 1) φ
        dsimp only [SOFormula.substStrRaw] at i1
        simp only [hWY, ↓reduceIte] at i1
        exact ⟨i1.2, i2.2⟩

/-- `SOFormula.substStrRaw` preserves `IsSigmaB i` and `IsPiB i`. -/
theorem isSigmaPiB_substStrRaw (Y : Nat) (F : SigmaB0StrDef)
    (φ : SOFormula) (i : Nat) :
      IsSigmaB i (φ.substStrRaw Y F) = IsSigmaB i φ ∧
      IsPiB i (φ.substStrRaw Y F) = IsPiB i φ :=
  isSigmaPiB_substStrRaw_aux Y F i φ

/-- `SOFormula.substStrRaw` preserves `IsSigmaOrPiB i`. -/
@[simp] theorem isSigmaOrPiB_substStrRaw (Y : Nat) (F : SigmaB0StrDef) (i : Nat) (φ : SOFormula) :
    IsSigmaOrPiB i (φ.substStrRaw Y F) = IsSigmaOrPiB i φ := by
  have h := isSigmaPiB_substStrRaw Y F φ i
  simp only [IsSigmaOrPiB, h.1, h.2]

private theorem b0_boundVarsGe_substNumRaw (x : Nat) (s : NumTerm) (lb : Nat) :
    ∀ φ : SigmaB0Form, φ.boundVarsGe lb → (φ.substNumRaw x s).boundVarsGe lb
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => trivial
  | .neg φ, h => b0_boundVarsGe_substNumRaw x s lb φ h
  | .and φ ψ, ⟨h1, h2⟩ | .or φ ψ, ⟨h1, h2⟩ =>
      ⟨b0_boundVarsGe_substNumRaw x s lb φ h1, b0_boundVarsGe_substNumRaw x s lb ψ h2⟩
  | .bAll y _ φ, ⟨hy, h⟩ | .bEx y _ φ, ⟨hy, h⟩ => by
      dsimp only [SigmaB0Form.substNumRaw]
      by_cases hyx : y = x
      · simp only [hyx, ↓reduceIte, SigmaB0Form.boundVarsGe]; exact ⟨hyx ▸ hy, h⟩
      · simp only [hyx, ↓reduceIte, SigmaB0Form.boundVarsGe]
        exact ⟨hy, b0_boundVarsGe_substNumRaw x s lb φ h⟩

private theorem b0_freshen_le_snd (ren : Nat → Nat) :
    ∀ (φ : SigmaB0Form) (next : Nat), next ≤ (φ.freshen ren next).2
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => Nat.le_refl _
  | .neg φ, next => b0_freshen_le_snd ren φ next
  | .and φ ψ, next | .or φ ψ, next =>
      Nat.le_trans (b0_freshen_le_snd ren φ next) (b0_freshen_le_snd ren ψ _)
  | .bAll _ _ φ, next | .bEx _ _ φ, next =>
      Nat.le_trans (Nat.le_succ next) (b0_freshen_le_snd _ φ (next + 1))

private theorem b0_boundVarsGe_zero : ∀ φ : SigmaB0Form, φ.boundVarsGe 0
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => trivial
  | .neg φ => b0_boundVarsGe_zero φ
  | .and φ ψ | .or φ ψ => ⟨b0_boundVarsGe_zero φ, b0_boundVarsGe_zero ψ⟩
  | .bAll _ _ φ | .bEx _ _ φ => ⟨Nat.zero_le _, b0_boundVarsGe_zero φ⟩

private theorem b0_boundVarsGe_freshen (lb : Nat) :
    ∀ (φ : SigmaB0Form) (ren : Nat → Nat) (next : Nat),
      φ.boundVarsGe lb → φ.maxVar < next → (φ.freshen ren next).1.boundVarsGe lb
  | .eq _ _, _, _, _, _ | .le _ _, _, _, _, _ | .lt _ _, _, _, _, _
  | .mem _ _, _, _, _, _ | .const _, _, _, _, _ => trivial
  | .neg φ, ren, next, h, hm => b0_boundVarsGe_freshen lb φ ren next h hm
  | .and φ ψ, ren, next, ⟨h1, h2⟩, hm | .or φ ψ, ren, next, ⟨h1, h2⟩, hm => by
      dsimp only [SigmaB0Form.maxVar] at hm
      have hge := b0_freshen_le_snd ren φ next
      exact ⟨b0_boundVarsGe_freshen lb φ ren next h1 (by omega),
        b0_boundVarsGe_freshen lb ψ ren _ h2 (by omega)⟩
  | .bAll y _ φ, ren, next, ⟨hy, h⟩, hm | .bEx y _ φ, ren, next, ⟨hy, h⟩, hm => by
      dsimp only [SigmaB0Form.maxVar] at hm
      exact ⟨by omega, b0_boundVarsGe_freshen lb φ _ (next + 1) h (by omega)⟩

private theorem b0_boundVarsGe_substNum (x : Nat) (s : NumTerm) (lb : Nat) (φ : SigmaB0Form)
    (h : φ.boundVarsGe lb) : (φ.substNum x s).boundVarsGe lb :=
  b0_boundVarsGe_substNumRaw x s lb _
    (b0_boundVarsGe_freshen lb φ id _ h (Nat.lt_succ_of_le (Nat.le_max_left _ _)))

/-- `SOFormula.substNumRaw` preserves `boundsGe nN nS` when `nN` is bounded below the fresh
binders. -/
theorem soBoundsGe_substNumRaw (x : Nat) (s : NumTerm) (nN nS : Nat) :
    ∀ φ : SOFormula, φ.boundsGe nN nS → (φ.substNumRaw x s).boundsGe nN nS
  | .s0 φ, h => b0_boundVarsGe_substNum x s nN φ h
  | .neg φ, h => soBoundsGe_substNumRaw x s nN nS φ h
  | .and φ ψ, ⟨h1, h2⟩ | .or φ ψ, ⟨h1, h2⟩ | .imp φ ψ, ⟨h1, h2⟩ =>
      ⟨soBoundsGe_substNumRaw x s nN nS φ h1, soBoundsGe_substNumRaw x s nN nS ψ h2⟩
  | .bAll y _ φ, ⟨hy, h⟩ | .bEx y _ φ, ⟨hy, h⟩ => by
      dsimp only [SOFormula.substNumRaw]
      by_cases hyx : y = x
      · simp only [hyx, ↓reduceIte, SOFormula.boundsGe]; exact ⟨hyx ▸ hy, h⟩
      · simp only [hyx, ↓reduceIte, SOFormula.boundsGe]
        exact ⟨hy, soBoundsGe_substNumRaw x s nN nS φ h⟩
  | .exStr _ _ φ, ⟨hX, h⟩ | .allStr _ _ φ, ⟨hX, h⟩ =>
      ⟨hX, soBoundsGe_substNumRaw x s nN nS φ h⟩

private theorem numTermMapStr_id : ∀ t : NumTerm, numTermMapStr id t = t
  | .var _ | .zero | .one | .len _ => rfl
  | .add a b => by
      dsimp only [numTermMapStr]; rw [numTermMapStr_id a, numTermMapStr_id b]
  | .mul a b => by
      dsimp only [numTermMapStr]; rw [numTermMapStr_id a, numTermMapStr_id b]

private theorem numTerm_mapVar_id : ∀ t : NumTerm, t.mapVar id = t
  | .var _ | .zero | .one | .len _ => rfl
  | .add a b => by
      dsimp only [NumTerm.mapVar]; rw [numTerm_mapVar_id a, numTerm_mapVar_id b]
  | .mul a b => by
      dsimp only [NumTerm.mapVar]; rw [numTerm_mapVar_id a, numTerm_mapVar_id b]

private theorem le_maxStrVar_of_hasNoStrQuant_false (nS : Nat) :
    ∀ φ : SOFormula, φ.boundsGe 0 nS → hasNoStrQuant φ = false → nS ≤ φ.maxStrVar
  | .s0 _, _, h => by simp [hasNoStrQuant] at h
  | .neg φ, hb, h => le_maxStrVar_of_hasNoStrQuant_false nS φ hb h
  | .and φ ψ, ⟨hb1, hb2⟩, h | .or φ ψ, ⟨hb1, hb2⟩, h | .imp φ ψ, ⟨hb1, hb2⟩, h => by
      simp only [hasNoStrQuant, Bool.and_eq_false_iff] at h
      dsimp only [SOFormula.maxStrVar]
      rcases h with h1 | h2
      · exact Nat.le_trans (le_maxStrVar_of_hasNoStrQuant_false nS φ hb1 h1) (Nat.le_max_left _ _)
      · exact Nat.le_trans (le_maxStrVar_of_hasNoStrQuant_false nS ψ hb2 h2) (Nat.le_max_right _ _)
  | .bAll _ _ φ, ⟨_, hb⟩, h | .bEx _ _ φ, ⟨_, hb⟩, h => by
      dsimp only [SOFormula.maxStrVar]
      exact Nat.le_trans (le_maxStrVar_of_hasNoStrQuant_false nS φ hb h) (Nat.le_max_right _ _)
  | .exStr X _ _, ⟨hX, _⟩, _ | .allStr X _ _, ⟨hX, _⟩, _ => by
      dsimp only [SOFormula.maxStrVar]; omega

private theorem soBoundsGe0_freshen (nS : Nat) :
    ∀ (φ : SOFormula) (renN renS : Nat → Nat) (nextN nextS : Nat),
      φ.boundsGe 0 nS →
      (hasNoStrQuant φ = true ∨ nS ≤ nextS) →
      (φ.freshen renN renS nextN nextS).1.boundsGe 0 nS
  | .s0 _, _, _, _, _, _, _ => b0_boundVarsGe_zero _
  | .neg φ, renN, renS, nextN, nextS, hb, hnext =>
      soBoundsGe0_freshen nS φ renN renS nextN nextS hb hnext
  | .and φ ψ, renN, renS, nextN, nextS, ⟨hb1, hb2⟩, hnext
  | .or φ ψ, renN, renS, nextN, nextS, ⟨hb1, hb2⟩, hnext
  | .imp φ ψ, renN, renS, nextN, nextS, ⟨hb1, hb2⟩, hnext => by
      have hn1 : hasNoStrQuant φ = true ∨ nS ≤ nextS := by
        rcases hnext with h | h
        · simp only [hasNoStrQuant, Bool.and_eq_true] at h; exact Or.inl h.1
        · exact Or.inr h
      have hn2 : hasNoStrQuant ψ = true ∨ nS ≤ (φ.freshen renN renS nextN nextS).2.2 := by
        rcases hnext with h | h
        · simp only [hasNoStrQuant, Bool.and_eq_true] at h; exact Or.inl h.2
        · exact Or.inr (Nat.le_trans h (soFreshen_le_snd renN renS φ nextN nextS).2)
      exact ⟨soBoundsGe0_freshen nS φ renN renS nextN nextS hb1 hn1,
        soBoundsGe0_freshen nS ψ renN renS
          (φ.freshen renN renS nextN nextS).2.1
          (φ.freshen renN renS nextN nextS).2.2 hb2 hn2⟩
  | .bAll _ _ φ, renN, renS, nextN, nextS, ⟨_, hb⟩, hnext
  | .bEx _ _ φ, renN, renS, nextN, nextS, ⟨_, hb⟩, hnext =>
      ⟨Nat.zero_le _, soBoundsGe0_freshen nS φ _ renS (nextN + 1) nextS hb hnext⟩
  | .exStr X _ φ, renN, renS, nextN, nextS, ⟨_, hb⟩, hnext
  | .allStr X _ φ, renN, renS, nextN, nextS, ⟨_, hb⟩, hnext => by
      have hns : nS ≤ nextS := hnext.resolve_left (by simp [hasNoStrQuant])
      exact ⟨hns, soBoundsGe0_freshen nS φ renN (updateEnv renS X nextS) nextN (nextS + 1)
        hb (Or.inr (Nat.le_succ_of_le hns))⟩

/-- `SOFormula.substNum` preserves lower bounds `boundsGe 0 nS` on bound string variables. -/
theorem soBoundsGe0_substNum (x : Nat) (s : NumTerm) (nS : Nat) :
    ∀ φ : SOFormula, φ.boundsGe 0 nS → (φ.substNum x s).boundsGe 0 nS
  | .s0 _, _ => b0_boundVarsGe_zero _
  | .neg φ, hb => soBoundsGe0_substNum x s nS φ hb
  | .and φ ψ, ⟨h1, h2⟩ | .or φ ψ, ⟨h1, h2⟩ | .imp φ ψ, ⟨h1, h2⟩ =>
      ⟨soBoundsGe0_substNum x s nS φ h1, soBoundsGe0_substNum x s nS ψ h2⟩
  | .bAll y b φ, ⟨_, hb⟩ | .bEx y b φ, ⟨_, hb⟩ => by
      dsimp only [SOFormula.substNum]
      by_cases hyx : y = x
      · simp only [hyx, ↓reduceIte, SOFormula.boundsGe]; exact ⟨Nat.zero_le _, hb⟩
      · simp only [hyx, ↓reduceIte]
        by_cases hys : y ≤ s.maxVar
        · simp only [hys, ↓reduceIte, SOFormula.boundsGe]
          refine ⟨Nat.zero_le _, soBoundsGe_substNumRaw x s 0 nS _
            (soBoundsGe0_freshen nS φ _ id _ _ hb ?_)⟩
          by_cases hq : hasNoStrQuant φ = true
          · exact Or.inl hq
          · simp only [Bool.not_eq_true] at hq
            have hm := le_maxStrVar_of_hasNoStrQuant_false nS φ hb hq
            exact Or.inr (Nat.le_trans hm (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ _)))
        · simp only [hys, ↓reduceIte, SOFormula.boundsGe]
          exact ⟨Nat.zero_le _, soBoundsGe0_substNum x s nS φ hb⟩
  | .exStr X t φ, ⟨hX, hb⟩ | .allStr X t φ, ⟨hX, hb⟩ => by
      dsimp only [SOFormula.substNum]
      by_cases hXs : s.hasStrVar X = true
      · simp only [hXs, ↓reduceIte, SOFormula.boundsGe]
        refine ⟨by omega, soBoundsGe_substNumRaw x s 0 nS _
          (soBoundsGe0_freshen nS φ id _ _ _ hb (Or.inr (by omega)))⟩
      · simp only [hXs, Bool.false_eq_true, ↓reduceIte, SOFormula.boundsGe]
        exact ⟨hX, soBoundsGe0_substNum x s nS φ hb⟩

/-! ### Section 2: Canonical Equivalence Bridges (`substStr`, `renameStr`, and Binders) -/

private theorem toSOCanonSO_substStrRaw_eq_substStr_nonS0 (Y : Nat) (F : SigmaB0StrDef)
    (φ : SOFormula) (hne : ∀ b, φ ≠ .s0 b)
    (hbv : φ.boundsGe (F.maxVar + 1) (max Y (strDefMaxStrVar F) + 1)) :
    toSOCanonSO (fun _ => none) (fun _ => none) (φ.substStrRaw Y F) =
      toSOCanonSO (fun _ => none) (fun _ => none) (φ.substStr Y F) := by
  let nextN := max φ.maxNumVar F.maxVar + 1
  let nextS := max φ.maxStrVar (max Y (strDefMaxStrVar F)) + 1
  have hsub : φ.substStr Y F = (φ.freshen id id nextN nextS).1.substStrRaw Y F := by
    cases φ with
    | s0 b => exact absurd rfl (hne b)
    | neg _ | and _ _ | or _ _ | imp _ _ | bAll _ _ _ | bEx _ _ _
    | exStr _ _ _ | allStr _ _ _ => rfl
  rw [hsub]
  refine toSOCanonSO_substStrRaw_equiv Y F _ _ (fun _ => none) (fun _ => none)
    (fun _ => none) (fun _ => none) ?_ hbv
    (soBoundsGe_mono (by dsimp [nextN]; omega) (by dsimp [nextS]; omega) _
      (soFreshen_boundsGe φ id id nextN nextS))
    (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩)
  exact (toSOCanonSO_freshen φ id id nextN nextS (fun _ => none) (fun _ => none)
    (fun _ => none) (fun _ => none) (fun _ _ => by dsimp [id, nextN]; omega)
    (fun _ _ => ⟨rfl, fun _ => rfl⟩) (fun _ _ h => by cases h)
    (fun _ _ => by dsimp [id, nextS]; omega) (fun _ _ => ⟨rfl, fun _ => rfl⟩)
    (fun _ _ h => by cases h)).symm

/-- `toSOCanonSO` of a freshened formula under `substStrRaw Y F` agrees with `substStr Y F`. -/
theorem toSOCanonSO_substStrRaw_eq_substStr (Y : Nat) (F : SigmaB0StrDef) (φ : SOFormula)
    (hbv : φ.boundsGe (F.maxVar + 1) (max Y (strDefMaxStrVar F) + 1)) :
    toSOCanonSO (fun _ => none) (fun _ => none) (φ.substStrRaw Y F) =
      toSOCanonSO (fun _ => none) (fun _ => none) (φ.substStr Y F) := by
  cases φ with
  | s0 b => rfl
  | neg _ | and _ _ | or _ _ | imp _ _ | bAll _ _ _ | bEx _ _ _ | exStr _ _ _ | allStr _ _ _ =>
      exact toSOCanonSO_substStrRaw_eq_substStr_nonS0 Y F _ (fun _ h => by cases h) hbv

private theorem toSOCanonSO_freshen_substStrRaw_eq_substStr (Y : Nat) (F : SigmaB0StrDef)
    (ψ : SOFormula) (nN nS : Nat) (hnN : F.maxVar < nN)
    (hnS : max Y (strDefMaxStrVar F) < nS)
    (hleN : ψ.maxNumVar < nN) (hleS : ψ.maxStrVar < nS) :
    toSOCanonSO (fun _ => none) (fun _ => none) ((ψ.freshen id id nN nS).1.substStrRaw Y F) =
      toSOCanonSO (fun _ => none) (fun _ => none) (ψ.substStr Y F) := by
  have hf := toSOCanonSO_freshen ψ id id nN nS (fun _ => none) (fun _ => none)
    (fun _ => none) (fun _ => none) (fun _ _ => by dsimp [id]; omega)
    (fun _ _ => ⟨rfl, fun _ => rfl⟩) (fun _ _ h => by cases h)
    (fun _ _ => by dsimp [id]; omega) (fun _ _ => ⟨rfl, fun _ => rfl⟩)
    (fun _ _ h => by cases h)
  rw [toSOCanonSO_substStrRaw_eq_substStr Y F (ψ.freshen id id nN nS).1
    (soBoundsGe_mono (by omega) (by omega) _ (soFreshen_boundsGe ψ id id nN nS))]
  exact toSOCanonSO_substStr_congr Y F _ _ hf

/-- Canonical equivalence equating `(SOFormula.neg φ).substStr Y F` with `.neg (φ.substStr Y F)`. -/
theorem toSOCanonSO_substStr_neg (Y : Nat) (F : SigmaB0StrDef) (φ : SOFormula) :
    toSOCanonSO (fun _ => none) (fun _ => none) ((SOFormula.neg φ).substStr Y F) =
      toSOCanonSO (fun _ => none) (fun _ => none) (.neg (φ.substStr Y F)) := by
  dsimp only [SOFormula.substStr, SOFormula.freshen, SOFormula.substStrRaw, toSOCanonSO]
  exact congrArg SOCanon.neg (toSOCanonSO_freshen_substStrRaw_eq_substStr Y F φ _ _
    (by dsimp [SOFormula.maxNumVar]; omega) (by dsimp [SOFormula.maxStrVar]; omega)
    (by dsimp [SOFormula.maxNumVar]; omega) (by dsimp [SOFormula.maxStrVar]; omega))

private theorem toSOCanonSO_substStr_bin_aux (Y : Nat) (F : SigmaB0StrDef)
    (φ ψ : SOFormula) (nN nS : Nat)
    (hnN : max (max φ.maxNumVar ψ.maxNumVar) F.maxVar < nN)
    (hnS : max (max φ.maxStrVar ψ.maxStrVar) (max Y (strDefMaxStrVar F)) < nS) :
    let p := φ.freshen id id nN nS
    let q := ψ.freshen id id p.2.1 p.2.2
    toSOCanonSO (fun _ => none) (fun _ => none) (p.1.substStrRaw Y F) =
      toSOCanonSO (fun _ => none) (fun _ => none) (φ.substStr Y F) ∧
    toSOCanonSO (fun _ => none) (fun _ => none) (q.1.substStrRaw Y F) =
      toSOCanonSO (fun _ => none) (fun _ => none) (ψ.substStr Y F) := by
  dsimp only
  have hge := soFreshen_le_snd id id φ nN nS
  exact ⟨toSOCanonSO_freshen_substStrRaw_eq_substStr Y F φ nN nS (by omega) (by omega)
      (by omega) (by omega),
    toSOCanonSO_freshen_substStrRaw_eq_substStr Y F ψ _ _ (by omega) (by omega)
      (by omega) (by omega)⟩

/-- Canonical equivalence distributing `SOFormula.substStr` across `.and`. -/
theorem toSOCanonSO_substStr_and (Y : Nat) (F : SigmaB0StrDef) (φ ψ : SOFormula) :
    toSOCanonSO (fun _ => none) (fun _ => none) ((SOFormula.and φ ψ).substStr Y F) =
      toSOCanonSO (fun _ => none) (fun _ => none) (.and (φ.substStr Y F) (ψ.substStr Y F)) := by
  have h := toSOCanonSO_substStr_bin_aux Y F φ ψ
    (max (SOFormula.and φ ψ).maxNumVar F.maxVar + 1)
    (max (SOFormula.and φ ψ).maxStrVar (max Y (strDefMaxStrVar F)) + 1)
    (by dsimp [SOFormula.maxNumVar]; omega) (by dsimp [SOFormula.maxStrVar]; omega)
  dsimp only [SOFormula.substStr, SOFormula.freshen, SOFormula.substStrRaw, toSOCanonSO]
  exact congrArg₂ SOCanon.and h.1 h.2

/-- Canonical equivalence distributing `SOFormula.substStr` across `.or`. -/
theorem toSOCanonSO_substStr_or (Y : Nat) (F : SigmaB0StrDef) (φ ψ : SOFormula) :
    toSOCanonSO (fun _ => none) (fun _ => none) ((SOFormula.or φ ψ).substStr Y F) =
      toSOCanonSO (fun _ => none) (fun _ => none) (.or (φ.substStr Y F) (ψ.substStr Y F)) := by
  have h := toSOCanonSO_substStr_bin_aux Y F φ ψ
    (max (SOFormula.or φ ψ).maxNumVar F.maxVar + 1)
    (max (SOFormula.or φ ψ).maxStrVar (max Y (strDefMaxStrVar F)) + 1)
    (by dsimp [SOFormula.maxNumVar]; omega) (by dsimp [SOFormula.maxStrVar]; omega)
  dsimp only [SOFormula.substStr, SOFormula.freshen, SOFormula.substStrRaw, toSOCanonSO]
  exact congrArg₂ SOCanon.or h.1 h.2

/-- Canonical equivalence distributing `SOFormula.substStr` across `.imp`. -/
theorem toSOCanonSO_substStr_imp (Y : Nat) (F : SigmaB0StrDef) (φ ψ : SOFormula) :
    toSOCanonSO (fun _ => none) (fun _ => none) ((SOFormula.imp φ ψ).substStr Y F) =
      toSOCanonSO (fun _ => none) (fun _ => none) (.imp (φ.substStr Y F) (ψ.substStr Y F)) := by
  have h := toSOCanonSO_substStr_bin_aux Y F φ ψ
    (max (SOFormula.imp φ ψ).maxNumVar F.maxVar + 1)
    (max (SOFormula.imp φ ψ).maxStrVar (max Y (strDefMaxStrVar F)) + 1)
    (by dsimp [SOFormula.maxNumVar]; omega) (by dsimp [SOFormula.maxStrVar]; omega)
  dsimp only [SOFormula.substStr, SOFormula.freshen, SOFormula.substStrRaw, toSOCanonSO]
  exact congrArg₂ SOCanon.imp h.1 h.2

/-- Canonical equivalence replacing `φ.substStr Y F` with a shared freshened template
`((φ.freshen id id M S).1).substStrRaw Y F`. -/
theorem toSOCanonSO_substStr_template (Y : Nat) (F : SigmaB0StrDef) (φ : SOFormula)
    (M S : Nat) (hM : max φ.maxNumVar F.maxVar < M)
    (hS : max φ.maxStrVar (max Y (strDefMaxStrVar F)) < S) :
    toSOCanonSO (fun _ => none) (fun _ => none) (φ.substStr Y F) =
      toSOCanonSO (fun _ => none) (fun _ => none) ((φ.freshen id id M S).1.substStrRaw Y F) := by
  have hf := toSOCanonSO_freshen φ id id M S (fun _ => none) (fun _ => none)
    (fun _ => none) (fun _ => none) (fun _ _ => by dsimp [id]; omega)
    (fun _ _ => ⟨rfl, fun _ => rfl⟩) (fun _ _ h => by cases h)
    (fun _ _ => by dsimp [id]; omega) (fun _ _ => ⟨rfl, fun _ => rfl⟩)
    (fun _ _ h => by cases h)
  rw [toSOCanonSO_substStrRaw_eq_substStr Y F (φ.freshen id id M S).1
    (soBoundsGe_mono (by omega) (by omega) _ (soFreshen_boundsGe φ id id M S))]
  exact toSOCanonSO_substStr_congr Y F _ _ hf.symm

/-- Canonical equivalence replacing `φ.renameStr W Z` with `((φ.freshen id id M S).1).renameStr W Z`
when bound string variables of `φ` exceed `max W Z`. -/
theorem toSOCanonSO_renameStr_template (W Z : Nat) (φ : SOFormula) (M S : Nat)
    (hM : φ.maxNumVar < M) (hS : max φ.maxStrVar (max W Z) < S)
    (hbv : φ.boundsGe 0 (max W Z + 1)) :
    toSOCanonSO (fun _ => none) (fun _ => none) (φ.renameStr W Z) =
      toSOCanonSO (fun _ => none) (fun _ => none) ((φ.freshen id id M S).1.renameStr W Z) := by
  have hf := toSOCanonSO_freshen φ id id M S (fun _ => none) (fun _ => none)
    (fun _ => none) (fun _ => none) (fun _ _ => by dsimp [id]; omega)
    (fun _ _ => ⟨rfl, fun _ => rfl⟩) (fun _ _ h => by cases h)
    (fun _ _ => by dsimp [id]; omega) (fun _ _ => ⟨rfl, fun _ => rfl⟩)
    (fun _ _ h => by cases h)
  exact toSOCanonSO_renameStr_compat W Z φ (φ.freshen id id M S).1
    (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none) hf.symm
    hbv (soBoundsGe_mono (by omega) (by omega) _
      (soFreshen_boundsGe φ id id M S)) (fun _ _ => ⟨rfl, rfl⟩)

/-- Canonical equivalence opening outer binder `V ↦ Z` through freshened subformula `φ`. -/
theorem toSOCanonSO_renameStr_open_freshen (V Z : Nat) (φ : SOFormula) (M S : Nat)
    (hM : φ.maxNumVar < M) (hS : max φ.maxStrVar (max V Z) < S)
    (hZ : Z = V ∨ φ.hasBoundStrVar Z = false) :
    toSOCanonSO (fun _ => none) (fun _ => none) (φ.renameStr V Z) =
      toSOCanonSO (fun _ => none) (fun _ => none) ((φ.freshen id id M S).1.renameStr V Z) := by
  let χ := (φ.freshen id id M S).1
  have hZχ : χ.hasBoundStrVar Z = false := by
    by_contra htr; simp only [Bool.not_eq_false] at htr
    have hbv := soFreshen_boundsGe φ id id M S
    have aux : ∀ ψ : SOFormula, ψ.boundsGe M S → ψ.hasBoundStrVar Z = true → S ≤ Z := by
      intro ψ; induction ψ with
      | s0 _ => intro _ h; simp [SOFormula.hasBoundStrVar] at h
      | neg _ ih => intro hb h; exact ih hb h
      | and _ _ i1 i2 | or _ _ i1 i2 | imp _ _ i1 i2 =>
          intro ⟨hb1, hb2⟩ h
          simp only [SOFormula.hasBoundStrVar, Bool.or_eq_true] at h
          rcases h with h1 | h2; exact i1 hb1 h1; exact i2 hb2 h2
      | bAll _ _ _ ih | bEx _ _ _ ih => intro ⟨_, hb⟩ h; exact ih hb h
      | exStr W _ _ ih | allStr W _ _ ih =>
          intro ⟨hW, hb⟩ h
          simp only [SOFormula.hasBoundStrVar, Bool.or_eq_true, decide_eq_true_eq] at h
          rcases h with rfl | h1; exact hW; exact ih hb h1
    exact absurd (aux χ hbv htr) (by omega)
  have hf := toSOCanonSO_freshen φ id id M S (fun _ => none) (fun _ => none)
    (pushDBEnv V (fun _ => none)) (pushDBEnv V (fun _ => none))
    (fun _ _ => by dsimp [id]; omega) (fun _ _ => ⟨rfl, fun _ => rfl⟩)
    (fun _ _ h => by cases h)
    (fun X _ => by dsimp [id]; omega)
    (fun X _ => ⟨rfl, fun _ => rfl⟩)
    (fun X _ h => by by_cases hXV : X = V <;> simp [pushDBEnv, hXV] at h; omega)
  rw [toSOCanonSO_renameStr_open0 V Z φ hZ, toSOCanonSO_renameStr_open0 V Z χ (Or.inr hZχ), hf]

/-- Canonical equivalence equating outer instantiation after `substStr` on a bounded quantifier
with `(ψ.substNum x (.var z)).substStr Y F`. -/
theorem toSOCanonSO_bQuant_inst_substStr_aux (Y : Nat) (F : SigmaB0StrDef)
    (x x' nS z : Nat) (ψ : SOFormula) (hFx : F.maxVar < x') (hFz : F.maxVar < z)
    (hx' : x' < z + 1) (hψx' : ψ.maxNumVar < x') (hSn : max Y (strDefMaxStrVar F) < nS)
    (hSψ : ψ.maxStrVar < nS) :
    let ψ' := (ψ.freshen (updateEnv id x x') id (x' + 1) nS).1
    ψ'.maxNumVar < z →
    toSOCanonSO (fun _ => none) (fun _ => none) ((ψ'.substStrRaw Y F).substNum x' (.var z)) =
      toSOCanonSO (fun _ => none) (fun _ => none) ((ψ.substNum x (.var z)).substStr Y F) := by
  intro ψ' hψ'z
  let nextS := max ψ'.maxStrVar (max Y (strDefMaxStrVar F)) + 1
  let χ := (ψ'.freshen id id (z + 1) nextS).1
  have hpush := toSOCanonSO_substStrRaw_substNum_push Y F x' z nextS ψ' hFx hFz hx' hψ'z
    (by dsimp [nextS]; omega)
    (soBoundsGe_mono (by omega) (by omega) _
      (soFreshen_boundsGe ψ (updateEnv id x x') id (x' + 1) nS))
  have hsubEq : χ.substNum x' (.var z) = χ.substNumRaw x' (.var z) :=
    soSubstNum_eq_substNumRaw_of_numBoundsGe x' z χ
      (soNumBoundsGe_of_boundsGe (z + 1) nextS χ (soFreshen_boundsGe ψ' id id (z + 1) nextS)) hx'
  have hχ : toSOCanonSO (pushDBEnv x' (fun _ => none)) (fun _ => none) χ =
      toSOCanonSO (pushDBEnv x' (fun _ => none)) (fun _ => none) ψ' :=
    toSOCanonSO_freshen ψ' id id (z + 1) nextS (pushDBEnv x' (fun _ => none))
      (pushDBEnv x' (fun _ => none)) (fun _ => none) (fun _ => none)
      (fun _ _ => by dsimp [id]; omega) (fun _ _ => ⟨rfl, fun _ => rfl⟩)
      (fun y _ hk => by
        by_cases hy : y = x' <;> simp [pushDBEnv, hy] at hk ⊢; exact Nat.le_of_lt_succ hx')
      (fun _ _ => by dsimp [id, nextS]; omega) (fun _ _ => ⟨rfl, fun _ => rfl⟩)
      (fun _ _ hk => by cases hk)
  have hψ' : toSOCanonSO (pushDBEnv x' (fun _ => none)) (fun _ => none) ψ' =
      toSOCanonSO (pushDBEnv x (fun _ => none)) (fun _ => none) ψ :=
    toSOCanonSO_freshen ψ (updateEnv id x x') id (x' + 1) nS (pushDBEnv x' (fun _ => none))
      (pushDBEnv x (fun _ => none)) (fun _ => none) (fun _ => none)
      (fun y hy => by
        by_cases hyx : y = x
        · subst hyx; simp [updateEnv_same]
        · simp only [updateEnv_ne _ _ hyx, id]; omega)
      (fun y hy => by
        by_cases hyx : y = x
        · subst hyx; simp [updateEnv_same, pushDBEnv]
        · have hyx' : y ≠ x' := by omega
          simp [updateEnv_ne _ _ hyx, id, pushDBEnv, hyx, hyx'])
      (fun y _ hk => by by_cases hy : y = x' <;> simp [pushDBEnv, hy] at hk ⊢)
      (fun _ _ => by dsimp [id]; omega) (fun _ _ => ⟨rfl, fun _ => rfl⟩)
      (fun _ _ hk => by cases hk)
  have hcanZ : toSOCanonSO (fun _ => none) (fun _ => none) (χ.substNumRaw x' (.var z)) =
      toSOCanonSO (fun _ => none) (fun _ => none) (ψ.substNum x (.var z)) := by
    rw [← hsubEq, toSOCanonSO_substNum_open0, hχ, hψ', ← toSOCanonSO_substNum_open0]
  have hbvχ : (χ.substNumRaw x' (.var z)).boundsGe (F.maxVar + 1) (max Y (strDefMaxStrVar F) + 1) :=
    soBoundsGe_substNumRaw x' (.var z) _ _ χ
      (soBoundsGe_mono (by omega) (by omega) _ (soFreshen_boundsGe ψ' id id (z + 1) nextS))
  rw [hpush, toSOCanonSO_substStrRaw_eq_substStr Y F _ hbvχ]
  exact toSOCanonSO_substStr_congr Y F _ _ hcanZ

/-- Canonical equivalence commuting outer numeric instantiation `(ψ.renameStr W U).substNum x (.var z)`
with `(ψ.substNum x (.var z)).renameStr W U` under bound-variable separation `boundsGe 0 (max W U + 1)`. -/
theorem toSOCanonSO_bQuant_inst_renameStr_aux (W U x z : Nat) (ψ : SOFormula)
    (hx : x < z + 1) (hz : ψ.maxNumVar < z) (hbv : ψ.boundsGe 0 (max W U + 1)) :
    toSOCanonSO (fun _ => none) (fun _ => none) ((ψ.renameStr W U).substNum x (.var z)) =
      toSOCanonSO (fun _ => none) (fun _ => none) ((ψ.substNum x (.var z)).renameStr W U) := by
  let nextS := max ψ.maxStrVar (max W U) + 1
  let χ := (ψ.freshen id id (z + 1) nextS).1
  have hpush := toSOCanonSO_renameStr_substNum_push W U x z nextS ψ hx hz (by dsimp [nextS]; omega) hbv
  have hsubEq : χ.substNum x (.var z) = χ.substNumRaw x (.var z) :=
    soSubstNum_eq_substNumRaw_of_numBoundsGe x z χ
      (soNumBoundsGe_of_boundsGe (z + 1) nextS χ (soFreshen_boundsGe ψ id id (z + 1) nextS)) hx
  have hχ : toSOCanonSO (pushDBEnv x (fun _ => none)) (fun _ => none) χ =
      toSOCanonSO (pushDBEnv x (fun _ => none)) (fun _ => none) ψ :=
    toSOCanonSO_freshen ψ id id (z + 1) nextS (pushDBEnv x (fun _ => none))
      (pushDBEnv x (fun _ => none)) (fun _ => none) (fun _ => none)
      (fun _ _ => by dsimp [id]; omega) (fun _ _ => ⟨rfl, fun _ => rfl⟩)
      (fun y _ hk => by
        by_cases hy : y = x <;> simp [pushDBEnv, hy] at hk ⊢; exact Nat.le_of_lt_succ hx)
      (fun _ _ => by dsimp [id, nextS]; omega) (fun _ _ => ⟨rfl, fun _ => rfl⟩)
      (fun _ _ hk => by cases hk)
  have hcanZ : toSOCanonSO (fun _ => none) (fun _ => none) (χ.substNumRaw x (.var z)) =
      toSOCanonSO (fun _ => none) (fun _ => none) (ψ.substNum x (.var z)) := by
    rw [← hsubEq, toSOCanonSO_substNum_open0, hχ, ← toSOCanonSO_substNum_open0]
  rw [hpush]
  exact toSOCanonSO_renameStr_compat W U _ _ (fun _ => none) (fun _ => none) (fun _ => none)
    (fun _ => none) hcanZ
    (soBoundsGe_substNumRaw x (.var z) 0 (max W U + 1) χ
      (soBoundsGe_mono (Nat.zero_le _) (by dsimp [nextS]; omega) _
        (soFreshen_boundsGe ψ id id (z + 1) nextS)))
    (soBoundsGe0_substNum x (.var z) (max W U + 1) ψ hbv) (fun _ _ => ⟨rfl, rfl⟩)

/-- Canonical equivalence opening outer string binder `V` with fresh `Z` after `substStr Y F`. -/
theorem toSOCanonSO_exAllStr_substStr_open_aux (Y : Nat) (F : SigmaB0StrDef)
    (V V' nN Z : Nat) (ψ : SOFormula) (hFn : F.maxVar < nN) (hψnN : ψ.maxNumVar < nN)
    (hV'S : max Y (strDefMaxStrVar F) < V') (hVS : ψ.maxStrVar < V')
    (hV'Z : V' < Z) (hψZ : ψ.maxStrVar < Z) :
    let ψ' := (ψ.freshen id (updateEnv id V V') nN (V' + 1)).1
    ψ'.maxStrVar < Z →
    toSOCanonSO (fun _ => none) (fun _ => none) ((ψ'.substStrRaw Y F).renameStr V' Z) =
      toSOCanonSO (fun _ => none) (fun _ => none) ((ψ.renameStr V Z).substStr Y F) := by
  intro ψ' hψ'Z
  rw [soRenameStr_substStrRaw_comm Y V' Z F (by omega) (by omega) (by omega) ψ',
    toSOCanonSO_substStrRaw_eq_substStr Y F _
      (soBoundsGe_renameStr V' Z (F.maxVar + 1) (max Y (strDefMaxStrVar F) + 1) _
        (soBoundsGe_mono (by omega) (by omega) _
          (soFreshen_boundsGe ψ id (updateEnv id V V') nN (V' + 1))))]
  refine toSOCanonSO_substStr_congr Y F _ _ ?_
  have hZ1 : ψ'.hasBoundStrVar Z = false :=
    SOFormula.hasBoundStrVar_false_of_hasStrVar_false ψ' (SOFormula.hasStrVar_of_gt ψ' hψ'Z)
  have hZ2 : ψ.hasBoundStrVar Z = false :=
    SOFormula.hasBoundStrVar_false_of_hasStrVar_false ψ (SOFormula.hasStrVar_of_gt ψ hψZ)
  have hf := toSOCanonSO_freshen ψ id (updateEnv id V V') nN (V' + 1)
    (fun _ => none) (fun _ => none) (pushDBEnv V' (fun _ => none)) (pushDBEnv V (fun _ => none))
    (fun _ _ => by dsimp [id]; omega) (fun _ _ => ⟨rfl, fun _ => rfl⟩)
    (fun _ _ h => by cases h)
    (fun X _ => by by_cases hXV : X = V <;> simp [updateEnv, hXV, id]; omega)
    (fun X _ => by
      by_cases hXV : X = V
      · subst hXV; simp [updateEnv_same, pushDBEnv]
      · have hXV' : X ≠ V' := by omega
        simp [updateEnv_ne _ _ hXV, id, pushDBEnv, hXV, hXV'])
    (fun X _ h => by by_cases hXV' : X = V' <;> simp [pushDBEnv, hXV'] at h; omega)
  rw [toSOCanonSO_renameStr_open0 V' Z ψ' (Or.inr hZ1), hf,
    ← toSOCanonSO_renameStr_open0 V Z ψ (Or.inr hZ2)]


/-! ### Section 3: `V0ExtProof` Arithmetic Utilities and `strDefExtEqForm` Lifting -/

private theorem numTerm_substNum_unused_eq (x : Nat) (s : NumTerm) :
    ∀ t : NumTerm, numHasNumVar x t = false → t.substNum x s = t
  | .var y, h => by simp only [numHasNumVar, beq_eq_false_iff_ne] at h; simp [NumTerm.substNum, h]
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add a b, h => by
      simp only [numHasNumVar, Bool.or_eq_false_iff] at h
      dsimp only [NumTerm.substNum]
      rw [numTerm_substNum_unused_eq x s a h.1, numTerm_substNum_unused_eq x s b h.2]
  | .mul a b, h => by
      simp only [numHasNumVar, Bool.or_eq_false_iff] at h
      dsimp only [NumTerm.substNum]
      rw [numTerm_substNum_unused_eq x s a h.1, numTerm_substNum_unused_eq x s b h.2]

private theorem toSOCanonNum_substNum_swap (w x : Nat) :
    ∀ (t : NumTerm) (eN1 eN2 eS : Nat → Option Nat),
      numHasNumVar x t = false →
      (∃ k, eN2 w = some k) →
      eN1 x = eN2 w →
      (∀ y, y ≠ w → y ≠ x → eN1 y = eN2 y) →
      toSOCanonNum eN1 eS (t.substNum w (.var x)) = toSOCanonNum eN2 eS t
  | .var y, eN1, eN2, eS, hf, hsome, hxw, hother => by
      simp only [numHasNumVar, beq_eq_false_iff_ne] at hf
      dsimp only [NumTerm.substNum]
      by_cases hyw : y = w
      · subst hyw
        obtain ⟨k, hk⟩ := hsome
        simp [toSOCanonNum, hk, hxw]
      · simp [hyw, toSOCanonNum, hother y hyw hf]
  | .zero, _, _, _, _, _, _, _ | .one, _, _, _, _, _, _, _
  | .len _, _, _, _, _, _, _, _ => rfl
  | .add a b, eN1, eN2, eS, hf, hsome, hxw, hother => by
      simp only [numHasNumVar, Bool.or_eq_false_iff] at hf
      dsimp only [NumTerm.substNum, toSOCanonNum]
      rw [toSOCanonNum_substNum_swap w x a eN1 eN2 eS hf.1 hsome hxw hother,
        toSOCanonNum_substNum_swap w x b eN1 eN2 eS hf.2 hsome hxw hother]
  | .mul a b, eN1, eN2, eS, hf, hsome, hxw, hother => by
      simp only [numHasNumVar, Bool.or_eq_false_iff] at hf
      dsimp only [NumTerm.substNum, toSOCanonNum]
      rw [toSOCanonNum_substNum_swap w x a eN1 eN2 eS hf.1 hsome hxw hother,
        toSOCanonNum_substNum_swap w x b eN1 eN2 eS hf.2 hsome hxw hother]

private theorem b0_substNumRaw_env_swap (w x : Nat) :
    ∀ (ψ : SigmaB0Form) (eN1 eN2 eS : Nat → Option Nat),
      ψ.boundVarsGe (max w x + 1) →
      b0HasFreeNum x ψ = false →
      (∃ k, eN2 w = some k) →
      eN1 x = eN2 w →
      (∀ y, y ≠ w → y ≠ x → eN1 y = eN2 y) →
      toSOCanonB0 eN1 eS (ψ.substNumRaw w (.var x)) = toSOCanonB0 eN2 eS ψ
  | .eq a b, eN1, eN2, eS, _, hf, hsome, hxw, hother
  | .le a b, eN1, eN2, eS, _, hf, hsome, hxw, hother
  | .lt a b, eN1, eN2, eS, _, hf, hsome, hxw, hother => by
      simp only [b0HasFreeNum, Bool.or_eq_false_iff] at hf
      dsimp only [SigmaB0Form.substNumRaw, toSOCanonB0]
      rw [toSOCanonNum_substNum_swap w x a eN1 eN2 eS hf.1 hsome hxw hother,
        toSOCanonNum_substNum_swap w x b eN1 eN2 eS hf.2 hsome hxw hother]
  | .mem t _, eN1, eN2, eS, _, hf, hsome, hxw, hother => by
      dsimp only [SigmaB0Form.substNumRaw, toSOCanonB0]
      rw [toSOCanonNum_substNum_swap w x t eN1 eN2 eS hf hsome hxw hother]
  | .const _, _, _, _, _, _, _, _, _ => rfl
  | .neg ψ, eN1, eN2, eS, hb, hf, hsome, hxw, hother =>
      congrArg SOCanonB0.neg (b0_substNumRaw_env_swap w x ψ eN1 eN2 eS hb hf hsome hxw hother)
  | .and φ ψ, eN1, eN2, eS, ⟨h1, h2⟩, hf, hsome, hxw, hother => by
      simp only [b0HasFreeNum, Bool.or_eq_false_iff] at hf
      dsimp only [SigmaB0Form.substNumRaw, toSOCanonB0]
      rw [b0_substNumRaw_env_swap w x φ eN1 eN2 eS h1 hf.1 hsome hxw hother,
        b0_substNumRaw_env_swap w x ψ eN1 eN2 eS h2 hf.2 hsome hxw hother]
  | .or φ ψ, eN1, eN2, eS, ⟨h1, h2⟩, hf, hsome, hxw, hother => by
      simp only [b0HasFreeNum, Bool.or_eq_false_iff] at hf
      dsimp only [SigmaB0Form.substNumRaw, toSOCanonB0]
      rw [b0_substNumRaw_env_swap w x φ eN1 eN2 eS h1 hf.1 hsome hxw hother,
        b0_substNumRaw_env_swap w x ψ eN1 eN2 eS h2 hf.2 hsome hxw hother]
  | .bAll y b ψ, eN1, eN2, eS, ⟨hy, hbv⟩, hf, hsome, hxw, hother => by
      have hyw : y ≠ w := by omega
      have hyx : y ≠ x := by omega
      simp only [b0HasFreeNum, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        Bool.not_eq_false', beq_iff_eq] at hf
      have hfψ := hf.2.resolve_left hyx
      obtain ⟨k, hk⟩ := hsome
      dsimp only [SigmaB0Form.substNumRaw]
      simp only [hyw, ↓reduceIte, toSOCanonB0]
      refine congrArg₂ SOCanonB0.bAll
        (toSOCanonNum_substNum_swap w x b eN1 eN2 eS hf.1 ⟨k, hk⟩ hxw hother)
        (b0_substNumRaw_env_swap w x ψ (pushDBEnv y eN1) (pushDBEnv y eN2) eS hbv hfψ
          ⟨k + 1, by simp [pushDBEnv, hyw.symm, hk]⟩
          (by simp [pushDBEnv, hyx.symm, hyw.symm, hxw])
          (fun u huw hux => by
            by_cases huy : u = y
            · simp [pushDBEnv, huy]
            · simp [pushDBEnv, huy, hother u huw hux]))
  | .bEx y b ψ, eN1, eN2, eS, ⟨hy, hbv⟩, hf, hsome, hxw, hother => by
      have hyw : y ≠ w := by omega
      have hyx : y ≠ x := by omega
      simp only [b0HasFreeNum, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        Bool.not_eq_false', beq_iff_eq] at hf
      have hfψ := hf.2.resolve_left hyx
      obtain ⟨k, hk⟩ := hsome
      dsimp only [SigmaB0Form.substNumRaw]
      simp only [hyw, ↓reduceIte, toSOCanonB0]
      refine congrArg₂ SOCanonB0.bEx
        (toSOCanonNum_substNum_swap w x b eN1 eN2 eS hf.1 ⟨k, hk⟩ hxw hother)
        (b0_substNumRaw_env_swap w x ψ (pushDBEnv y eN1) (pushDBEnv y eN2) eS hbv hfψ
          ⟨k + 1, by simp [pushDBEnv, hyw.symm, hk]⟩
          (by simp [pushDBEnv, hyx.symm, hyw.symm, hxw])
          (fun u huw hux => by
            by_cases huy : u = y
            · simp [pushDBEnv, huy]
            · simp [pushDBEnv, huy, hother u huw hux]))

/-- Canonical equivalence collapsing `(φ.substNum w (.var x)).substNum x (.var z)` to
`φ.substNum w (.var z)` when `x > φ.maxVar`. -/
theorem b0_substNum_fvar_canon (w x z : Nat) (φ : SigmaB0Form) (hφx : φ.maxVar < x) :
    toSOCanonB0 (fun _ => none) (fun _ => none) ((φ.substNum w (.var x)).substNum x (.var z)) =
      toSOCanonB0 (fun _ => none) (fun _ => none) (φ.substNum w (.var z)) := by
  rw [toSOCanonB0_substNum_open_push x z (φ.substNum w (.var x)),
    toSOCanonB0_substNum_open_push w z φ]
  refine congrArg (openSOCanonB0 z 0) ?_
  let next := max φ.maxVar x + 1
  let φ' := (φ.freshen id next).1
  have hsub : φ.substNum w (.var x) = φ'.substNumRaw w (.var x) := rfl
  have hxφ' : b0HasFreeNum x φ' = false := by
    by_contra htr; simp only [Bool.not_eq_false] at htr
    obtain ⟨u, hle, heq, _⟩ := b0HasFreeNum_freshen φ id next x
      (fun v hv => by dsimp [id, next]; omega) htr
    dsimp [id] at heq; omega
  by_cases hw : w ≤ φ.maxVar
  · have hfr : toSOCanonB0 (pushDBEnv w (fun _ => none)) (fun _ => none) φ' =
        toSOCanonB0 (pushDBEnv w (fun _ => none)) (fun _ => none) φ :=
      toSOCanonB0_freshen φ id next (pushDBEnv w (fun _ => none))
        (pushDBEnv w (fun _ => none)) (fun _ => none)
        (fun y hy => by dsimp [id, next]; omega)
        (fun y hy => by
          by_cases hyw : y = w
          · subst hyw; simp [pushDBEnv, id]
          · simp [pushDBEnv, hyw, id])
        (fun y _ h => by by_cases hyw : y = w <;> simp [pushDBEnv, hyw] at h; omega)
    rw [hsub, b0_substNumRaw_env_swap w x φ' (pushDBEnv x (fun _ => none))
        (pushDBEnv w (fun _ => none)) (fun _ => none)
        (boundVarsGe_mono (by dsimp [next]; omega) _ (SigmaB0Form.freshen_boundVarsGe id φ next))
        hxφ' ⟨0, by simp [pushDBEnv]⟩ (by simp [pushDBEnv])
        (fun y hyw hyx => by simp [pushDBEnv, hyw, hyx]),
      hfr]
  · have hwφ' : b0HasFreeNum w φ' = false := by
      by_contra htr; simp only [Bool.not_eq_false] at htr
      obtain ⟨u, hle, heq, _⟩ := b0HasFreeNum_freshen φ id next w
        (fun v hv => by dsimp [id, next]; omega) htr
      dsimp [id] at heq; omega
    have hxC : toSOCanonB0 (pushDBEnv x (fun _ => none)) (fun _ => none) φ' =
        toSOCanonB0 (fun _ => none) (fun _ => none) φ' :=
      toSOCanonB0_congr_free φ' (pushDBEnv x (fun _ => none)) (fun _ => none) (fun _ => none)
        fun y hy => by
          have hne : y ≠ x := fun heq => by subst heq; simp [hy] at hxφ'
          simp [pushDBEnv, hne]
    have hfr0 : toSOCanonB0 (fun _ => none) (fun _ => none) φ' =
        toSOCanonB0 (fun _ => none) (fun _ => none) φ :=
      toSOCanonB0_freshen φ id next (fun _ => none) (fun _ => none) (fun _ => none)
        (fun y hy => by dsimp [id, next]; omega) (fun _ _ => ⟨rfl, fun _ => rfl⟩)
        (fun _ _ h => by cases h)
    have hwC : toSOCanonB0 (fun _ => none) (fun _ => none) φ =
        toSOCanonB0 (pushDBEnv w (fun _ => none)) (fun _ => none) φ :=
      toSOCanonB0_congr_free φ (fun _ => none) (pushDBEnv w (fun _ => none)) (fun _ => none)
        fun y hy => by
          have hle := b0HasFreeNum_le_maxVar φ y hy
          have hne : y ≠ w := by omega
          simp [pushDBEnv, hne]
    rw [hsub, toSOCanonB0_substNumRaw_unused φ' w (.var x) (pushDBEnv x (fun _ => none))
      (fun _ => none) hwφ', hxC, hfr0, hwC]

/-- Lift `((F₁.bitForm.substNum F₁.bitVar (.var z)).iff ...)` to `substNum x (.var z)` of the
universally quantified body of `strDefExtEqForm F₁ F₂`. -/
def vi_v0Ext_substNum_fvar_iff {i : Nat} {L : List (Nat × NumTerm)}
    (F₁ F₂ : SigmaB0StrDef) (x z : Nat) (hFx : max F₁.maxVar F₂.maxVar < x) :
    ViProof i L
      [.s0 ((F₁.bitForm.substNum F₁.bitVar (.var z)).iff
              (F₂.bitForm.substNum F₂.bitVar (.var z)))]
      [.s0 (((F₁.bitForm.substNum F₁.bitVar (.var x)).iff
               (F₂.bitForm.substNum F₂.bitVar (.var x))).substNum x (.var z))] := by
  refine viOfSOCanon _ _ (by simp [IsSigmaOrPiB]) ?_
  dsimp only [toSOCanonSO]
  refine congrArg SOCanon.s0 ?_
  have h1 := b0_substNum_fvar_canon F₁.bitVar x z F₁.bitForm
    (by dsimp [SigmaB0StrDef.maxVar] at hFx; omega)
  have h2 := b0_substNum_fvar_canon F₂.bitVar x z F₂.bitForm
    (by dsimp [SigmaB0StrDef.maxVar] at hFx; omega)
  rw [toSOCanonB0_substNum_open_push x z] at h1 h2 ⊢
  simp only [SigmaB0Form.iff, SigmaB0Form.imp, toSOCanonB0, openSOCanonB0]
  rw [h1, h2]

/-- Package `hLen` and pointwise `hBit` in `ViProof` into `[.s0 (strDefExtEqForm F₁ F₂)]`. -/
def vi_build_strDefExtEqForm {i : Nat} {L : List (Nat × NumTerm)}
    (F₁ F₂ : SigmaB0StrDef) (Γ₀ : List SOFormula)
    (hΓ₀ : AllSigmaOrPiB (max 1 i) Γ₀ = true)
    (hLen : ViProof i L Γ₀ [.s0 (.eq F₁.lenTerm F₂.lenTerm)])
    (hBit : ∀ s : NumTerm,
      ViProof i L (.s0 (.lt s F₁.lenTerm) :: Γ₀)
        [.s0 ((F₁.bitForm.substNum F₁.bitVar s).iff (F₂.bitForm.substNum F₂.bitVar s))]) :
    ViProof i L Γ₀ [.s0 (strDefExtEqForm F₁ F₂)] := by
  let x := max F₁.maxVar F₂.maxVar + 1
  let ψ := (F₁.bitForm.substNum F₁.bitVar (.var x)).iff
    (F₂.bitForm.substNum F₂.bitVar (.var x))
  let z := max ψ.maxVar (max x (max F₁.lenTerm.maxVar
    (max (lenCtxMaxNumVar L) (soListMaxNumVar Γ₀)))) + 1
  have hBitZ : ViProof i L (.s0 (.lt (.var z) F₁.lenTerm) :: Γ₀) [.s0 (ψ.substNum x (.var z))] :=
    viCut1 _ (by simp [IsSigmaOrPiB]) (hBit (.var z))
      (viStructL (by viMem) (vi_v0Ext_substNum_fvar_iff F₁ F₂ x z (by dsimp [x]; omega)))
  have hAll : ViProof i L Γ₀ [.bAll x F₁.lenTerm (.s0 ψ)] :=
    .bAllR x z F₁.lenTerm (.s0 ψ) hΓ₀ rfl
      ⟨fun p hp => by have := lenCtxMaxNumVar_mem hp; dsimp [z]; omega,
       by dsimp [z]; omega, by dsimp [z, SOFormula.maxNumVar]; omega,
       fun γ hγ => by have := soListMaxNumVar_mem hγ; dsimp [z]; omega,
       fun _ h => absurd h List.not_mem_nil⟩
      hBitZ
  exact .s0LiftR (.and (.eq F₁.lenTerm F₂.lenTerm) (.bAll x F₁.lenTerm ψ))
    (.andR _ _ hLen (.s0LiftR (.bAll x F₁.lenTerm ψ) hAll))

private def v0Ext_b0_iffL₁ (a b : SigmaB0Form) :
    V0ExtProof [a.iff b, a] [b] :=
  .andL₁ (a.imp b) (b.imp a)
    (.orL (.neg a) b (.negL a (.struct (by simp) (by simp) (.ax a)))
      (.struct (by simp) (by simp) (.ax b)))

private def v0Ext_b0_iffL₂ (a b : SigmaB0Form) :
    V0ExtProof [a.iff b, b] [a] :=
  .andL₂ (a.imp b) (b.imp a)
    (.orL (.neg b) a (.negL b (.struct (by simp) (by simp) (.ax b)))
      (.struct (by simp) (by simp) (.ax a)))

private def v0Ext_lt_subst_right (a b₁ b₂ : NumTerm) :
    V0ExtProof [.lt a b₂, .eq b₁ b₂] [.lt a b₁] :=
  .basicArith
    (fun γ h => by
      simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at h
      rcases h with (rfl | rfl) | rfl <;> rfl)
    (fun ρ L hA => by
      have hlt := of_decide_eq_true (hA _ List.mem_cons_self)
      have heq := of_decide_eq_true (hA _ (List.mem_cons_of_mem _ List.mem_cons_self))
      exact ⟨_, List.mem_cons_self, decide_eq_true (by rw [← heq] at hlt; exact hlt)⟩)

private def v0Ext_lt_subst_left (a b₁ b₂ : NumTerm) :
    V0ExtProof [.lt a b₁, .eq b₁ b₂] [.lt a b₂] :=
  .basicArith
    (fun γ h => by
      simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at h
      rcases h with (rfl | rfl) | rfl <;> rfl)
    (fun ρ L hA => by
      have hlt := of_decide_eq_true (hA _ List.mem_cons_self)
      have heq := of_decide_eq_true (hA _ (List.mem_cons_of_mem _ List.mem_cons_self))
      exact ⟨_, List.mem_cons_self, decide_eq_true (by rw [heq] at hlt; exact hlt)⟩)

private def v0Ext_eq_trans (a b c : NumTerm) :
    V0ExtProof [.eq a b, .eq b c] [.eq a c] :=
  .basicArith
    (fun γ h => by
      simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at h
      rcases h with (rfl | rfl) | rfl <;> rfl)
    (fun ρ L hA => by
      have h1 := of_decide_eq_true (hA _ List.mem_cons_self)
      have h2 := of_decide_eq_true (hA _ (List.mem_cons_of_mem _ List.mem_cons_self))
      exact ⟨_, List.mem_cons_self, decide_eq_true (h1.trans h2)⟩)

private def v0Ext_eq_symm (a b : NumTerm) :
    V0ExtProof [.eq a b] [.eq b a] :=
  .basicArith
    (fun γ h => by
      simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at h
      rcases h with rfl | rfl <;> rfl)
    (fun ρ L hA => ⟨_, List.mem_cons_self,
      decide_eq_true (of_decide_eq_true (hA _ List.mem_cons_self)).symm⟩)

private def vi_lt_subst_right {i : Nat} {L : List (Nat × NumTerm)} (a b₁ b₂ : NumTerm) :
    ViProof i L [.s0 (.lt a b₂), .s0 (.eq b₁ b₂)] [.s0 (.lt a b₁)] :=
  viV0Ext (v0Ext_lt_subst_right a b₁ b₂) (by v0mem) (by v0mem)

private def vi_lt_subst_left {i : Nat} {L : List (Nat × NumTerm)} (a b₁ b₂ : NumTerm) :
    ViProof i L [.s0 (.lt a b₁), .s0 (.eq b₁ b₂)] [.s0 (.lt a b₂)] :=
  viV0Ext (v0Ext_lt_subst_left a b₁ b₂) (by v0mem) (by v0mem)

private def vi_eq_trans {i : Nat} {L : List (Nat × NumTerm)} (a b c : NumTerm) :
    ViProof i L [.s0 (.eq a b), .s0 (.eq b c)] [.s0 (.eq a c)] :=
  viV0Ext (v0Ext_eq_trans a b c) (by v0mem) (by v0mem)

private def vi_eq_symm {i : Nat} {L : List (Nat × NumTerm)} (a b : NumTerm) :
    ViProof i L [.s0 (.eq a b)] [.s0 (.eq b a)] :=
  viV0Ext (v0Ext_eq_symm a b) (by v0mem) (by v0mem)

private def vi_substStr_numLen_eq {i : Nat} {L : List (Nat × NumTerm)} {Γ₀ : List SOFormula}
    (Y : Nat) (F₁ F₂ : SigmaB0StrDef) (t : NumTerm)
    (hLen : ViProof i L Γ₀ [.s0 (.eq F₁.lenTerm F₂.lenTerm)]) :
    ViProof i L Γ₀ [.s0 (.eq (t.substStrLen Y F₁.lenTerm) (t.substStrLen Y F₂.lenTerm))] :=
  viCut1 _ (by simp [IsSigmaOrPiB]) hLen
    (viStructL (by viMem)
      (viV0Ext (Γ' := [.s0 (.eq F₁.lenTerm F₂.lenTerm)])
        (Δ' := [.s0 (.eq (t.substStrLen Y F₁.lenTerm) (t.substStrLen Y F₂.lenTerm))])
        (v0Ext_numTerm_substStrLen_eq Y F₁ F₂ t) (by v0mem) (by v0mem)))

private def vi_extLen_numRename_eq {i : Nat} {L : List (Nat × NumTerm)} {Γ₀ : List SOFormula}
    (W U : Nat) (lenT t : NumTerm)
    (hEq : ViProof i L Γ₀ [.s0 (.eq (.len U) lenT)]) :
    ViProof i L Γ₀ [.s0 (.eq (t.substStrLen W lenT) (numTermRenameStr W U t))] :=
  viCut1 _ (by simp [IsSigmaOrPiB]) hEq
    (viStructL (by viMem)
      (viV0Ext (Γ' := [.s0 (.eq (.len U) lenT)])
        (Δ' := [.s0 (.eq (t.substStrLen W lenT) (numTermRenameStr W U t))])
        (v0Ext_numTerm_extLen_rename W U lenT t) (by v0mem) (by v0mem)))

private def vi_b0_iffL₁ {i : Nat} {L : List (Nat × NumTerm)} (a b : SigmaB0Form) :
    ViProof i L [.s0 (a.iff b), .s0 a] [.s0 b] :=
  viV0Ext (v0Ext_b0_iffL₁ a b) (by v0mem) (by v0mem)

private def vi_b0_iffL₂ {i : Nat} {L : List (Nat × NumTerm)} (a b : SigmaB0Form) :
    ViProof i L [.s0 (a.iff b), .s0 b] [.s0 a] :=
  viV0Ext (v0Ext_b0_iffL₂ a b) (by v0mem) (by v0mem)

private def vi_of_strDefExtEqForm {i : Nat} {L : List (Nat × NumTerm)}
    (Y : Nat) (F₁ F₂ : SigmaB0StrDef) (b : SigmaB0Form) :
    ViProof i L [.s0 (strDefExtEqForm F₁ F₂)] [.s0 ((b.substStr Y F₁).iff (b.substStr Y F₂))] :=
  viV0Ext (v0Ext_of_strDefExtEqForm Y F₁ F₂ b) (by v0mem) (by v0mem)

private def vi_extStrDef_iff_renameStr {i : Nat} {L : List (Nat × NumTerm)}
    (W U : Nat) (lenT : NumTerm) (b : SigmaB0Form) :
    ViProof i L [.s0 (.eq (.len U) lenT)]
      [.s0 ((b.substStr W (extStrDef U lenT)).iff (sigmaB0RenameStr W U b))] :=
  viV0Ext (v0Ext_extStrDef_iff_renameStr W U lenT b) (by v0mem) (by v0mem)

/-! ### Section 4: `vi_extCongAndRenameAux` and Public `ViProof` Congruence Theorems -/

private def vi_neg_pair {i : Nat} {L : List (Nat × NumTerm)} {Γ₀ : List SOFormula}
    {a₁ a₂ : SOFormula}
    (ha : ViProof i L (a₁ :: Γ₀) [a₂] × ViProof i L (a₂ :: Γ₀) [a₁]) :
    ViProof i L (.neg a₁ :: Γ₀) [.neg a₂] × ViProof i L (.neg a₂ :: Γ₀) [.neg a₁] :=
  ⟨.negR a₂ (viSwapL (.negL a₁ (viStruct (by viMem) (by viMem) ha.2))),
   .negR a₁ (viSwapL (.negL a₂ (viStruct (by viMem) (by viMem) ha.1)))⟩

private def vi_and_pair {i : Nat} {L : List (Nat × NumTerm)} {Γ₀ : List SOFormula}
    {a₁ a₂ b₁ b₂ : SOFormula}
    (ha : ViProof i L (a₁ :: Γ₀) [a₂] × ViProof i L (a₂ :: Γ₀) [a₁])
    (hb : ViProof i L (b₁ :: Γ₀) [b₂] × ViProof i L (b₂ :: Γ₀) [b₁]) :
    ViProof i L (.and a₁ b₁ :: Γ₀) [.and a₂ b₂] ×
    ViProof i L (.and a₂ b₂ :: Γ₀) [.and a₁ b₁] :=
  ⟨.andL a₁ b₁ (.andR a₂ b₂ (viStructL (by viMem) ha.1) (viStructL (by viMem) hb.1)),
   .andL a₂ b₂ (.andR a₁ b₁ (viStructL (by viMem) ha.2) (viStructL (by viMem) hb.2))⟩

private def vi_or_pair {i : Nat} {L : List (Nat × NumTerm)} {Γ₀ : List SOFormula}
    {a₁ a₂ b₁ b₂ : SOFormula}
    (ha : ViProof i L (a₁ :: Γ₀) [a₂] × ViProof i L (a₂ :: Γ₀) [a₁])
    (hb : ViProof i L (b₁ :: Γ₀) [b₂] × ViProof i L (b₂ :: Γ₀) [b₁]) :
    ViProof i L (.or a₁ b₁ :: Γ₀) [.or a₂ b₂] ×
    ViProof i L (.or a₂ b₂ :: Γ₀) [.or a₁ b₁] :=
  ⟨.orL a₁ b₁ (.orR a₂ b₂ (viStructR (by viMem) ha.1)) (.orR a₂ b₂ (viStructR (by viMem) hb.1)),
   .orL a₂ b₂ (.orR a₁ b₁ (viStructR (by viMem) ha.2)) (.orR a₁ b₁ (viStructR (by viMem) hb.2))⟩

private def vi_imp_pair {i : Nat} {L : List (Nat × NumTerm)} {Γ₀ : List SOFormula}
    {a₁ a₂ b₁ b₂ : SOFormula}
    (ha : ViProof i L (a₁ :: Γ₀) [a₂] × ViProof i L (a₂ :: Γ₀) [a₁])
    (hb : ViProof i L (b₁ :: Γ₀) [b₂] × ViProof i L (b₂ :: Γ₀) [b₁]) :
    ViProof i L (.imp a₁ b₁ :: Γ₀) [.imp a₂ b₂] ×
    ViProof i L (.imp a₂ b₂ :: Γ₀) [.imp a₁ b₁] :=
  ⟨.impR a₂ b₂ (viSwapL (.impL a₁ b₁ (viStructR (by viMem) ha.2) (viStructL (by viMem) hb.1))),
   .impR a₁ b₁ (viSwapL (.impL a₂ b₂ (viStructR (by viMem) ha.1) (viStructL (by viMem) hb.2)))⟩

private def vi_canon_wrap_pair {i : Nat} {L : List (Nat × NumTerm)} {Γ₀ : List SOFormula}
    {A B A' B' : SOFormula}
    (hrankA : IsSigmaOrPiB (max 1 i) A = true)
    (hrankA' : IsSigmaOrPiB (max 1 i) A' = true)
    (hrankB : IsSigmaOrPiB (max 1 i) B = true)
    (hrankB' : IsSigmaOrPiB (max 1 i) B' = true)
    (hcanA : toSOCanonSO (fun _ => none) (fun _ => none) A =
      toSOCanonSO (fun _ => none) (fun _ => none) A')
    (hcanB : toSOCanonSO (fun _ => none) (fun _ => none) B =
      toSOCanonSO (fun _ => none) (fun _ => none) B')
    (p : ViProof i L (A' :: Γ₀) [B'] × ViProof i L (B' :: Γ₀) [A']) :
    ViProof i L (A :: Γ₀) [B] × ViProof i L (B :: Γ₀) [A] :=
  ⟨viRewriteR B' B hrankB' (viStructL (by viMem) (viOfSOCanon B' B hrankB' hcanB.symm))
     (viRewriteL A' A hrankA' (viStructL (by viMem) (viOfSOCanon A A' hrankA hcanA)) p.1),
   viRewriteR A' A hrankA' (viStructL (by viMem) (viOfSOCanon A' A hrankA' hcanA.symm))
     (viRewriteL B' B hrankB' (viStructL (by viMem) (viOfSOCanon B B' hrankB hcanB)) p.2)⟩

private def vi_bAll_step_dir {i : Nat} {L : List (Nat × NumTerm)} {Γ₀ : List SOFormula}
    (x_l x_r z : Nat) (b_l b_r : NumTerm) (ψ_l ψ_r mid_l mid_r : SOFormula)
    (hΓ₀ : AllSigmaOrPiB (max 1 i) Γ₀ = true)
    (hrankL : IsSigmaOrPiB (max 1 i) (.bAll x_l b_l ψ_l) = true)
    (hrankML : IsSigmaOrPiB (max 1 i) mid_l = true)
    (hrankMR : IsSigmaOrPiB (max 1 i) mid_r = true)
    (hfresh : (∀ p ∈ L, p.2.maxVar < z) ∧ b_r.maxVar < z ∧ ψ_r.maxNumVar < z ∧
      (∀ γ ∈ (.bAll x_l b_l ψ_l :: Γ₀), γ.maxNumVar < z) ∧ (∀ δ ∈ ([] : List SOFormula), δ.maxNumVar < z))
    (hEq : ViProof i L Γ₀ [.s0 (.eq b_l b_r)])
    (hBrL : ViProof i L [ψ_l.substNum x_l (.var z)] [mid_l])
    (hMid : ViProof i L (mid_l :: .s0 (.lt (.var z) b_r) :: Γ₀) [mid_r])
    (hBrR : ViProof i L [mid_r] [ψ_r.substNum x_r (.var z)]) :
    ViProof i L (.bAll x_l b_l ψ_l :: Γ₀) [.bAll x_r b_r ψ_r] := by
  refine .bAllR x_r z b_r ψ_r (allSigmaOrPiB_cons hrankL hΓ₀) rfl hfresh ?_
  have hltL : ViProof i L (.s0 (.lt (.var z) b_r) :: .bAll x_l b_l ψ_l :: Γ₀)
      [.s0 (.lt (.var z) b_l)] :=
    viCut1 _ (by simp [IsSigmaOrPiB]) (viStructL (by viMem) hEq)
      (viStructL (by viMem) (vi_lt_subst_right (.var z) b_l b_r))
  refine viCut1 _ (by simp [IsSigmaOrPiB]) hltL ?_
  refine viStructL (by viMem) (.bAllL (Γ := .s0 (.lt (.var z) b_r) :: Γ₀) x_l b_l (.var z) ψ_l ?_)
  exact viCut1 _ hrankML (viStructL (by viMem) hBrL)
    (viCut1 _ hrankMR (viStructL (by viMem) hMid) (viStructL (by viMem) hBrR))

private def vi_bEx_step_dir {i : Nat} {L : List (Nat × NumTerm)} {Γ₀ : List SOFormula}
    (x_l x_r z : Nat) (b_l b_r : NumTerm) (ψ_l ψ_r mid_l mid_r : SOFormula)
    (hΓ₀ : AllSigmaOrPiB (max 1 i) Γ₀ = true)
    (hrankR : IsSigmaOrPiB (max 1 i) (.bEx x_r b_r ψ_r) = true)
    (hrankML : IsSigmaOrPiB (max 1 i) mid_l = true)
    (hrankMR : IsSigmaOrPiB (max 1 i) mid_r = true)
    (hfresh : (∀ p ∈ L, p.2.maxVar < z) ∧ b_l.maxVar < z ∧ ψ_l.maxNumVar < z ∧
      (∀ γ ∈ Γ₀, γ.maxNumVar < z) ∧ (∀ δ ∈ ([.bEx x_r b_r ψ_r] : List SOFormula), δ.maxNumVar < z))
    (hEq : ViProof i L Γ₀ [.s0 (.eq b_l b_r)])
    (hBrL : ViProof i L [ψ_l.substNum x_l (.var z)] [mid_l])
    (hMid : ViProof i L (mid_l :: .s0 (.lt (.var z) b_l) :: Γ₀) [mid_r])
    (hBrR : ViProof i L [mid_r] [ψ_r.substNum x_r (.var z)]) :
    ViProof i L (.bEx x_l b_l ψ_l :: Γ₀) [.bEx x_r b_r ψ_r] := by
  refine .bExL x_l z b_l ψ_l hΓ₀ (allSigmaOrPiB_cons hrankR rfl) hfresh ?_
  have hltR : ViProof i L (.s0 (.lt (.var z) b_l) :: ψ_l.substNum x_l (.var z) :: Γ₀)
      [.s0 (.lt (.var z) b_r)] :=
    viCut1 _ (by simp [IsSigmaOrPiB]) (viStructL (by viMem) hEq)
      (viStructL (by viMem) (vi_lt_subst_left (.var z) b_l b_r))
  refine viCut1 _ (by simp [IsSigmaOrPiB]) hltR ?_
  refine .bExR x_r b_r (.var z) ψ_r ?_
  exact viCut1 _ hrankML (viStructL (by viMem) hBrL)
    (viCut1 _ hrankMR (viStructL (by viMem) hMid) (viStructL (by viMem) hBrR))

private def vi_exStr_step_dir {i : Nat} {L : List (Nat × NumTerm)} {Γ₀ : List SOFormula}
    (V_l V_r Z : Nat) (b_l b_r : NumTerm) (ψ_l ψ_r mid_l mid_r χ_r : SOFormula)
    (hrankML : IsSigmaOrPiB (max 1 i) mid_l = true)
    (hrankMR : IsSigmaOrPiB (max 1 i) mid_r = true)
    (hrankXR : IsSigmaOrPiB (max 1 i) (χ_r.renameStr V_r Z) = true)
    (hrankXSub : IsSigmaOrPiB (max 1 i) (χ_r.substStr V_r (extStrDef Z b_r)) = true)
    (hL_ex : ∀ p ∈ L, p.1 ≠ Z ∧ p.2.hasStrVar Z = false)
    (hZt_l : b_l.hasStrVar Z = false)
    (hZΓ : ∀ γ ∈ Γ₀, γ.hasFreeStrVar Z = false)
    (hZφ_r : (SOFormula.exStr V_r b_r ψ_r).hasFreeStrVar Z = false)
    (hZψ_l : Z = V_l ∨ ψ_l.hasStrVar Z = false)
    (hBrL : ViProof i ((Z, b_l) :: L) [ψ_l.renameStr V_l Z] [mid_l])
    (hMid : ViProof i ((Z, b_l) :: L) (mid_l :: Γ₀) [mid_r])
    (hBrR1 : ViProof i ((Z, b_l) :: L) [mid_r] [χ_r.renameStr V_r Z])
    (hRen : ViProof i ((Z, b_l) :: L)
      (χ_r.renameStr V_r Z :: Γ₀) [χ_r.substStr V_r (extStrDef Z b_r)])
    (hBrR2 : ViProof i ((Z, b_l) :: L)
      [χ_r.substStr V_r (extStrDef Z b_r)] [ψ_r.substStr V_r (extStrDef Z b_r)]) :
    ViProof i L (.exStr V_l b_l ψ_l :: Γ₀) [.exStr V_r b_r ψ_r] := by
  refine .exStrL V_l Z b_l ψ_l hL_ex hZt_l hZΓ
    (fun δ hδ => by rcases List.mem_singleton.mp hδ with rfl; exact hZφ_r) hZψ_l ?_
  refine .exStrR V_r b_r ψ_r (extStrDef Z b_r) rfl ?_
  refine viCut1 _ hrankML (viStructL (by viMem) hBrL) ?_
  refine viCut1 _ hrankMR (viStructL (by viMem) hMid) ?_
  refine viCut1 _ hrankXR (viStructL (by viMem) hBrR1) ?_
  exact viCut1 _ hrankXSub (viStructL (by viMem) hRen) (viStructL (by viMem) hBrR2)

private def vi_allStr_step_dir {i : Nat} {L : List (Nat × NumTerm)} {Γ₀ : List SOFormula}
    (V_l V_r Z : Nat) (b_l b_r : NumTerm) (ψ_l ψ_r mid_l mid_r χ_l : SOFormula)
    (hrankXSub : IsSigmaOrPiB (max 1 i) (χ_l.substStr V_l (extStrDef Z b_l)) = true)
    (hrankXL : IsSigmaOrPiB (max 1 i) (χ_l.renameStr V_l Z) = true)
    (hrankML : IsSigmaOrPiB (max 1 i) mid_l = true)
    (hrankMR : IsSigmaOrPiB (max 1 i) mid_r = true)
    (hL_all : ∀ p ∈ L, p.1 ≠ Z ∧ p.2.hasStrVar Z = false)
    (hZt_r : b_r.hasStrVar Z = false)
    (hZΓ : ∀ γ ∈ Γ₀, γ.hasFreeStrVar Z = false)
    (hZφ_l : (SOFormula.allStr V_l b_l ψ_l).hasFreeStrVar Z = false)
    (hZψ_r : Z = V_r ∨ ψ_r.hasStrVar Z = false)
    (hBrL1 : ViProof i ((Z, b_r) :: L)
      [ψ_l.substStr V_l (extStrDef Z b_l)] [χ_l.substStr V_l (extStrDef Z b_l)])
    (hRen : ViProof i ((Z, b_r) :: L)
      (χ_l.substStr V_l (extStrDef Z b_l) :: Γ₀) [χ_l.renameStr V_l Z])
    (hBrL2 : ViProof i ((Z, b_r) :: L) [χ_l.renameStr V_l Z] [mid_l])
    (hMid : ViProof i ((Z, b_r) :: L) (mid_l :: Γ₀) [mid_r])
    (hBrR : ViProof i ((Z, b_r) :: L) [mid_r] [ψ_r.renameStr V_r Z]) :
    ViProof i L (.allStr V_l b_l ψ_l :: Γ₀) [.allStr V_r b_r ψ_r] := by
  refine .allStrR V_r Z b_r ψ_r hL_all hZt_r
    (fun γ hγ => by
      rcases List.mem_cons.mp hγ with rfl | hΓ
      · exact hZφ_l
      · exact hZΓ γ hΓ)
    (fun _ h => absurd h List.not_mem_nil) hZψ_r ?_
  refine .allStrL V_l b_l ψ_l (extStrDef Z b_l) rfl ?_
  refine viCut1 _ hrankXSub (viStructL (by viMem) hBrL1) ?_
  refine viCut1 _ hrankXL (viStructL (by viMem) hRen) ?_
  refine viCut1 _ hrankML (viStructL (by viMem) hBrL2) ?_
  exact viCut1 _ hrankMR (viStructL (by viMem) hMid) (viStructL (by viMem) hBrR)

private def max4 (a b c d : Nat) : Nat :=
  max (max a b) (max c d)

private def max8 (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : Nat) : Nat :=
  max (max4 a₁ a₂ a₃ a₄) (max4 a₅ a₆ a₇ a₈)

private def max10 (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ : Nat) : Nat :=
  max (max4 a₁ a₂ a₃ a₄) (max (max4 a₅ a₆ a₇ a₈) (max a₉ a₁₀))

private theorem lt_max2_1 {a b : Nat} : a < max a b + 1 :=
  Nat.lt_succ_of_le (Nat.le_max_left a b)

private theorem lt_max2_2 {a b : Nat} : b < max a b + 1 :=
  Nat.lt_succ_of_le (Nat.le_max_right a b)

private theorem lt_max3_1 {a b c : Nat} : a < max a (max b c) + 1 :=
  lt_max2_1

private theorem lt_max3_2 {a b c : Nat} : b < max a (max b c) + 1 :=
  Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_left b c) (Nat.le_max_right _ _))

private theorem lt_max3_3 {a b c : Nat} : c < max a (max b c) + 1 :=
  Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_right b c) (Nat.le_max_right _ _))

private theorem le_max4_1 {a b c d : Nat} : a ≤ max4 a b c d :=
  Nat.le_trans (Nat.le_max_left a b) (Nat.le_max_left _ _)

private theorem le_max4_2 {a b c d : Nat} : b ≤ max4 a b c d :=
  Nat.le_trans (Nat.le_max_right a b) (Nat.le_max_left _ _)

private theorem le_max4_3 {a b c d : Nat} : c ≤ max4 a b c d :=
  Nat.le_trans (Nat.le_max_left c d) (Nat.le_max_right _ _)

private theorem le_max4_4 {a b c d : Nat} : d ≤ max4 a b c d :=
  Nat.le_trans (Nat.le_max_right c d) (Nat.le_max_right _ _)

private theorem max8_lt1 {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : Nat} :
    a₁ < max8 a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ + 1 :=
  Nat.lt_succ_of_le (Nat.le_trans le_max4_1 (Nat.le_max_left _ _))

private theorem max8_lt2 {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : Nat} :
    a₂ < max8 a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ + 1 :=
  Nat.lt_succ_of_le (Nat.le_trans le_max4_2 (Nat.le_max_left _ _))

private theorem max8_lt3 {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : Nat} :
    a₃ < max8 a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ + 1 :=
  Nat.lt_succ_of_le (Nat.le_trans le_max4_3 (Nat.le_max_left _ _))

private theorem max8_lt4 {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : Nat} :
    a₄ < max8 a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ + 1 :=
  Nat.lt_succ_of_le (Nat.le_trans le_max4_4 (Nat.le_max_left _ _))

private theorem max8_lt5 {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : Nat} :
    a₅ < max8 a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ + 1 :=
  Nat.lt_succ_of_le (Nat.le_trans le_max4_1 (Nat.le_max_right _ _))

private theorem max8_lt6 {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : Nat} :
    a₆ < max8 a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ + 1 :=
  Nat.lt_succ_of_le (Nat.le_trans le_max4_2 (Nat.le_max_right _ _))

private theorem max8_lt7 {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : Nat} :
    a₇ < max8 a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ + 1 :=
  Nat.lt_succ_of_le (Nat.le_trans le_max4_3 (Nat.le_max_right _ _))

private theorem max8_lt8 {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : Nat} :
    a₈ < max8 a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ + 1 :=
  Nat.lt_succ_of_le (Nat.le_trans le_max4_4 (Nat.le_max_right _ _))

private theorem max10_lt1 {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ : Nat} :
    a₁ < max10 a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ + 1 :=
  Nat.lt_succ_of_le (Nat.le_trans le_max4_1 (Nat.le_max_left _ _))

private theorem max10_lt2 {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ : Nat} :
    a₂ < max10 a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ + 1 :=
  Nat.lt_succ_of_le (Nat.le_trans le_max4_2 (Nat.le_max_left _ _))

private theorem max10_lt3 {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ : Nat} :
    a₃ < max10 a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ + 1 :=
  Nat.lt_succ_of_le (Nat.le_trans le_max4_3 (Nat.le_max_left _ _))

private theorem max10_lt4 {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ : Nat} :
    a₄ < max10 a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ + 1 :=
  Nat.lt_succ_of_le (Nat.le_trans le_max4_4 (Nat.le_max_left _ _))

private theorem max10_lt5 {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ : Nat} :
    a₅ < max10 a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ + 1 :=
  Nat.lt_succ_of_le (Nat.le_trans (Nat.le_trans le_max4_1 (Nat.le_max_left _ _)) (Nat.le_max_right _ _))

private theorem max10_lt6 {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ : Nat} :
    a₆ < max10 a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ + 1 :=
  Nat.lt_succ_of_le (Nat.le_trans (Nat.le_trans le_max4_2 (Nat.le_max_left _ _)) (Nat.le_max_right _ _))

private theorem max10_lt7 {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ : Nat} :
    a₇ < max10 a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ + 1 :=
  Nat.lt_succ_of_le (Nat.le_trans (Nat.le_trans le_max4_3 (Nat.le_max_left _ _)) (Nat.le_max_right _ _))

private theorem max10_lt8 {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ : Nat} :
    a₈ < max10 a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ + 1 :=
  Nat.lt_succ_of_le (Nat.le_trans (Nat.le_trans le_max4_4 (Nat.le_max_left _ _)) (Nat.le_max_right _ _))

private theorem max10_lt9 {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ : Nat} :
    a₉ < max10 a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ + 1 :=
  Nat.lt_succ_of_le (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _))

private theorem max10_lt10 {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ : Nat} :
    a₁₀ < max10 a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ + 1 :=
  Nat.lt_succ_of_le (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _))

private def vi_substStr_bAll_case {i n : Nat}
    (ihCong : ∀ (Y : Nat) (F₁ F₂ : SigmaB0StrDef) (L : List (Nat × NumTerm)) (Γ₀ : List SOFormula),
      AllSigmaOrPiB (max 1 i) Γ₀ = true →
      ViProof i L Γ₀ [.s0 (.eq F₁.lenTerm F₂.lenTerm)] →
      (∀ s : NumTerm, ViProof i L (.s0 (.lt s F₁.lenTerm) :: Γ₀)
        [.s0 ((F₁.bitForm.substNum F₁.bitVar s).iff (F₂.bitForm.substNum F₂.bitVar s))]) →
      ∀ φ : SOFormula, φ.soQDepth ≤ n → IsSigmaOrPiB (max 1 i) φ = true →
        ViProof i L (φ.substStr Y F₁ :: Γ₀) [φ.substStr Y F₂] ×
        ViProof i L (φ.substStr Y F₂ :: Γ₀) [φ.substStr Y F₁])
    (Y : Nat) (F₁ F₂ : SigmaB0StrDef) (L : List (Nat × NumTerm)) (Γ₀ : List SOFormula)
    (hΓ₀ : AllSigmaOrPiB (max 1 i) Γ₀ = true)
    (hLen : ViProof i L Γ₀ [.s0 (.eq F₁.lenTerm F₂.lenTerm)])
    (hBit : ∀ s : NumTerm, ViProof i L (.s0 (.lt s F₁.lenTerm) :: Γ₀)
      [.s0 ((F₁.bitForm.substNum F₁.bitVar s).iff (F₂.bitForm.substNum F₂.bitVar s))])
    (x : Nat) (b : NumTerm) (ψ : SOFormula)
    (hqd : (SOFormula.bAll x b ψ).soQDepth ≤ n + 1)
    (hrank : IsSigmaOrPiB (max 1 i) (SOFormula.bAll x b ψ) = true) :
    ViProof i L ((SOFormula.bAll x b ψ).substStr Y F₁ :: Γ₀)
      [(SOFormula.bAll x b ψ).substStr Y F₂] ×
    ViProof i L ((SOFormula.bAll x b ψ).substStr Y F₂ :: Γ₀)
      [(SOFormula.bAll x b ψ).substStr Y F₁] := by
  have hψ := isSigmaOrPiB_bAll_elim hrank
  let x₁ := max (SOFormula.bAll x b ψ).maxNumVar F₁.maxVar + 1
  let nS₁ := max (SOFormula.bAll x b ψ).maxStrVar (max Y (strDefMaxStrVar F₁)) + 1
  let ψ₁' := (ψ.freshen (updateEnv id x x₁) id (x₁ + 1) nS₁).1
  let b₁ := b.substStrLen Y F₁.lenTerm
  let ψ₁ := ψ₁'.substStrRaw Y F₁
  let x₂ := max (SOFormula.bAll x b ψ).maxNumVar F₂.maxVar + 1
  let nS₂ := max (SOFormula.bAll x b ψ).maxStrVar (max Y (strDefMaxStrVar F₂)) + 1
  let ψ₂' := (ψ.freshen (updateEnv id x x₂) id (x₂ + 1) nS₂).1
  let b₂ := b.substStrLen Y F₂.lenTerm
  let ψ₂ := ψ₂'.substStrRaw Y F₂
  have hφ1 : (SOFormula.bAll x b ψ).substStr Y F₁ = .bAll x₁ b₁ ψ₁ := by
    dsimp only [SOFormula.substStr, SOFormula.freshen, SOFormula.substStrRaw]
    rw [numTermMapStr_id, numTerm_mapVar_id]; try rfl
  have hφ2 : (SOFormula.bAll x b ψ).substStr Y F₂ = .bAll x₂ b₂ ψ₂ := by
    dsimp only [SOFormula.substStr, SOFormula.freshen, SOFormula.substStrRaw]
    rw [numTermMapStr_id, numTerm_mapVar_id]; try rfl
  let z := max8 (SOFormula.bAll x₁ b₁ ψ₁).maxNumVar (SOFormula.bAll x₂ b₂ ψ₂).maxNumVar
    ψ₁'.maxNumVar ψ₂'.maxNumVar F₁.maxVar F₂.maxVar (lenCtxMaxNumVar L) (soListMaxNumVar Γ₀) + 1
  have hz1 : (SOFormula.bAll x₁ b₁ ψ₁).maxNumVar < z := max8_lt1
  have hz2 : (SOFormula.bAll x₂ b₂ ψ₂).maxNumVar < z := max8_lt2
  have hz3 : ψ₁'.maxNumVar < z := max8_lt3
  have hz4 : ψ₂'.maxNumVar < z := max8_lt4
  have hz5 : F₁.maxVar < z := max8_lt5
  have hz6 : F₂.maxVar < z := max8_lt6
  have hz7 : lenCtxMaxNumVar L < z := max8_lt7
  have hz8 : soListMaxNumVar Γ₀ < z := max8_lt8
  have hx1_lt_z : x₁ < z := Nat.lt_of_le_of_lt (Nat.le_max_left x₁ _) hz1
  have hx2_lt_z : x₂ < z := Nat.lt_of_le_of_lt (Nat.le_max_left x₂ _) hz2
  have hb1_lt_z : b₁.maxVar < z :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right x₁ _)) hz1
  have hb2_lt_z : b₂.maxVar < z :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right x₂ _)) hz2
  have hψ1_lt_z : ψ₁.maxNumVar < z :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right x₁ _)) hz1
  have hψ2_lt_z : ψ₂.maxNumVar < z :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right x₂ _)) hz2
  have hEq12 : ViProof i L Γ₀ [.s0 (.eq b₁ b₂)] :=
    vi_substStr_numLen_eq Y F₁ F₂ b hLen
  have hEq21 : ViProof i L Γ₀ [.s0 (.eq b₂ b₁)] :=
    viCut1 _ (by simp [IsSigmaOrPiB]) hEq12 (viStructL (by viMem) (vi_eq_symm b₁ b₂))
  have hBr1 : toSOCanonSO (fun _ => none) (fun _ => none) (ψ₁.substNum x₁ (.var z)) =
      toSOCanonSO (fun _ => none) (fun _ => none) ((ψ.substNum x (.var z)).substStr Y F₁) :=
    toSOCanonSO_bQuant_inst_substStr_aux Y F₁ x x₁ nS₁ z ψ
      lt_max2_2 hz5 (Nat.lt_succ_of_lt hx1_lt_z)
      (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right x _)) lt_max2_1)
      lt_max2_2 (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) lt_max2_1) hz3
  have hBr2 : toSOCanonSO (fun _ => none) (fun _ => none) (ψ₂.substNum x₂ (.var z)) =
      toSOCanonSO (fun _ => none) (fun _ => none) ((ψ.substNum x (.var z)).substStr Y F₂) :=
    toSOCanonSO_bQuant_inst_substStr_aux Y F₂ x x₂ nS₂ z ψ
      lt_max2_2 hz6 (Nat.lt_succ_of_lt hx2_lt_z)
      (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right x _)) lt_max2_1)
      lt_max2_2 (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) lt_max2_1) hz4
  have hrank1 : IsSigmaOrPiB (max 1 i) (.bAll x₁ b₁ ψ₁) = true := by
    rw [← hφ1]; simp [hrank]
  have hrank2 : IsSigmaOrPiB (max 1 i) (.bAll x₂ b₂ ψ₂) = true := by
    rw [← hφ2]; simp [hrank]
  have hrankM1 : IsSigmaOrPiB (max 1 i) ((ψ.substNum x (.var z)).substStr Y F₁) = true := by
    simp [hψ]
  have hrankM2 : IsSigmaOrPiB (max 1 i) ((ψ.substNum x (.var z)).substStr Y F₂) = true := by
    simp [hψ]
  have hrankΨ1 : IsSigmaOrPiB (max 1 i) (ψ₁.substNum x₁ (.var z)) = true := by
    rw [isSigmaOrPiB_eq_of_toSOCanonSO hBr1 (max 1 i)]; exact hrankM1
  have hrankΨ2 : IsSigmaOrPiB (max 1 i) (ψ₂.substNum x₂ (.var z)) = true := by
    rw [isSigmaOrPiB_eq_of_toSOCanonSO hBr2 (max 1 i)]; exact hrankM2
  have ihF := (ihCong Y F₁ F₂ L (.s0 (.lt (.var z) b₂) :: Γ₀) (allSigmaOrPiB_s0 _ hΓ₀)
    (.weakL _ hLen) (fun s => viStructL (by viMem) (hBit s)) (ψ.substNum x (.var z))
    (by rw [soQDepth_substNum]; simp only [SOFormula.soQDepth] at hqd; omega) (by simp [hψ])).1
  have ihB := (ihCong Y F₁ F₂ L (.s0 (.lt (.var z) b₁) :: Γ₀) (allSigmaOrPiB_s0 _ hΓ₀)
    (.weakL _ hLen) (fun s => viStructL (by viMem) (hBit s)) (ψ.substNum x (.var z))
    (by rw [soQDepth_substNum]; simp only [SOFormula.soQDepth] at hqd; omega) (by simp [hψ])).2
  rw [hφ1, hφ2]
  exact ⟨vi_bAll_step_dir x₁ x₂ z b₁ b₂ ψ₁ ψ₂ _ _ hΓ₀ hrank1 hrankM1 hrankM2
      ⟨fun p hp => Nat.lt_of_le_of_lt (lenCtxMaxNumVar_mem hp) hz7,
       hb2_lt_z, hψ2_lt_z,
       fun γ hγ => by
         rcases List.mem_cons.mp hγ with rfl | hΓ
         · exact hz1
         · exact Nat.lt_of_le_of_lt (soListMaxNumVar_mem hΓ) hz8,
       fun _ h => absurd h List.not_mem_nil⟩
      hEq12 (viOfSOCanon _ _ hrankΨ1 hBr1) ihF (viOfSOCanon _ _ hrankM2 hBr2.symm),
    vi_bAll_step_dir x₂ x₁ z b₂ b₁ ψ₂ ψ₁ _ _ hΓ₀ hrank2 hrankM2 hrankM1
      ⟨fun p hp => Nat.lt_of_le_of_lt (lenCtxMaxNumVar_mem hp) hz7,
       hb1_lt_z, hψ1_lt_z,
       fun γ hγ => by
         rcases List.mem_cons.mp hγ with rfl | hΓ
         · exact hz2
         · exact Nat.lt_of_le_of_lt (soListMaxNumVar_mem hΓ) hz8,
       fun _ h => absurd h List.not_mem_nil⟩
      hEq21 (viOfSOCanon _ _ hrankΨ2 hBr2) ihB (viOfSOCanon _ _ hrankM1 hBr1.symm)⟩

private def vi_substStr_bEx_case {i n : Nat}
    (ihCong : ∀ (Y : Nat) (F₁ F₂ : SigmaB0StrDef) (L : List (Nat × NumTerm)) (Γ₀ : List SOFormula),
      AllSigmaOrPiB (max 1 i) Γ₀ = true →
      ViProof i L Γ₀ [.s0 (.eq F₁.lenTerm F₂.lenTerm)] →
      (∀ s : NumTerm, ViProof i L (.s0 (.lt s F₁.lenTerm) :: Γ₀)
        [.s0 ((F₁.bitForm.substNum F₁.bitVar s).iff (F₂.bitForm.substNum F₂.bitVar s))]) →
      ∀ φ : SOFormula, φ.soQDepth ≤ n → IsSigmaOrPiB (max 1 i) φ = true →
        ViProof i L (φ.substStr Y F₁ :: Γ₀) [φ.substStr Y F₂] ×
        ViProof i L (φ.substStr Y F₂ :: Γ₀) [φ.substStr Y F₁])
    (Y : Nat) (F₁ F₂ : SigmaB0StrDef) (L : List (Nat × NumTerm)) (Γ₀ : List SOFormula)
    (hΓ₀ : AllSigmaOrPiB (max 1 i) Γ₀ = true)
    (hLen : ViProof i L Γ₀ [.s0 (.eq F₁.lenTerm F₂.lenTerm)])
    (hBit : ∀ s : NumTerm, ViProof i L (.s0 (.lt s F₁.lenTerm) :: Γ₀)
      [.s0 ((F₁.bitForm.substNum F₁.bitVar s).iff (F₂.bitForm.substNum F₂.bitVar s))])
    (x : Nat) (b : NumTerm) (ψ : SOFormula)
    (hqd : (SOFormula.bEx x b ψ).soQDepth ≤ n + 1)
    (hrank : IsSigmaOrPiB (max 1 i) (SOFormula.bEx x b ψ) = true) :
    ViProof i L ((SOFormula.bEx x b ψ).substStr Y F₁ :: Γ₀)
      [(SOFormula.bEx x b ψ).substStr Y F₂] ×
    ViProof i L ((SOFormula.bEx x b ψ).substStr Y F₂ :: Γ₀)
      [(SOFormula.bEx x b ψ).substStr Y F₁] := by
  have hψ := isSigmaOrPiB_bEx_elim hrank
  let x₁ := max (SOFormula.bEx x b ψ).maxNumVar F₁.maxVar + 1
  let nS₁ := max (SOFormula.bEx x b ψ).maxStrVar (max Y (strDefMaxStrVar F₁)) + 1
  let ψ₁' := (ψ.freshen (updateEnv id x x₁) id (x₁ + 1) nS₁).1
  let b₁ := b.substStrLen Y F₁.lenTerm
  let ψ₁ := ψ₁'.substStrRaw Y F₁
  let x₂ := max (SOFormula.bEx x b ψ).maxNumVar F₂.maxVar + 1
  let nS₂ := max (SOFormula.bEx x b ψ).maxStrVar (max Y (strDefMaxStrVar F₂)) + 1
  let ψ₂' := (ψ.freshen (updateEnv id x x₂) id (x₂ + 1) nS₂).1
  let b₂ := b.substStrLen Y F₂.lenTerm
  let ψ₂ := ψ₂'.substStrRaw Y F₂
  have hφ1 : (SOFormula.bEx x b ψ).substStr Y F₁ = .bEx x₁ b₁ ψ₁ := by
    dsimp only [SOFormula.substStr, SOFormula.freshen, SOFormula.substStrRaw]
    rw [numTermMapStr_id, numTerm_mapVar_id]; try rfl
  have hφ2 : (SOFormula.bEx x b ψ).substStr Y F₂ = .bEx x₂ b₂ ψ₂ := by
    dsimp only [SOFormula.substStr, SOFormula.freshen, SOFormula.substStrRaw]
    rw [numTermMapStr_id, numTerm_mapVar_id]; try rfl
  let z := max8 (SOFormula.bEx x₁ b₁ ψ₁).maxNumVar (SOFormula.bEx x₂ b₂ ψ₂).maxNumVar
    ψ₁'.maxNumVar ψ₂'.maxNumVar F₁.maxVar F₂.maxVar (lenCtxMaxNumVar L) (soListMaxNumVar Γ₀) + 1
  have hz1 : (SOFormula.bEx x₁ b₁ ψ₁).maxNumVar < z := max8_lt1
  have hz2 : (SOFormula.bEx x₂ b₂ ψ₂).maxNumVar < z := max8_lt2
  have hz3 : ψ₁'.maxNumVar < z := max8_lt3
  have hz4 : ψ₂'.maxNumVar < z := max8_lt4
  have hz5 : F₁.maxVar < z := max8_lt5
  have hz6 : F₂.maxVar < z := max8_lt6
  have hz7 : lenCtxMaxNumVar L < z := max8_lt7
  have hz8 : soListMaxNumVar Γ₀ < z := max8_lt8
  have hx1_lt_z : x₁ < z := Nat.lt_of_le_of_lt (Nat.le_max_left x₁ _) hz1
  have hx2_lt_z : x₂ < z := Nat.lt_of_le_of_lt (Nat.le_max_left x₂ _) hz2
  have hb1_lt_z : b₁.maxVar < z :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right x₁ _)) hz1
  have hb2_lt_z : b₂.maxVar < z :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right x₂ _)) hz2
  have hψ1_lt_z : ψ₁.maxNumVar < z :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right x₁ _)) hz1
  have hψ2_lt_z : ψ₂.maxNumVar < z :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right x₂ _)) hz2
  have hEq12 : ViProof i L Γ₀ [.s0 (.eq b₁ b₂)] :=
    vi_substStr_numLen_eq Y F₁ F₂ b hLen
  have hEq21 : ViProof i L Γ₀ [.s0 (.eq b₂ b₁)] :=
    viCut1 _ (by simp [IsSigmaOrPiB]) hEq12 (viStructL (by viMem) (vi_eq_symm b₁ b₂))
  have hBr1 : toSOCanonSO (fun _ => none) (fun _ => none) (ψ₁.substNum x₁ (.var z)) =
      toSOCanonSO (fun _ => none) (fun _ => none) ((ψ.substNum x (.var z)).substStr Y F₁) :=
    toSOCanonSO_bQuant_inst_substStr_aux Y F₁ x x₁ nS₁ z ψ
      lt_max2_2 hz5 (Nat.lt_succ_of_lt hx1_lt_z)
      (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right x _)) lt_max2_1)
      lt_max2_2 (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) lt_max2_1) hz3
  have hBr2 : toSOCanonSO (fun _ => none) (fun _ => none) (ψ₂.substNum x₂ (.var z)) =
      toSOCanonSO (fun _ => none) (fun _ => none) ((ψ.substNum x (.var z)).substStr Y F₂) :=
    toSOCanonSO_bQuant_inst_substStr_aux Y F₂ x x₂ nS₂ z ψ
      lt_max2_2 hz6 (Nat.lt_succ_of_lt hx2_lt_z)
      (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right x _)) lt_max2_1)
      lt_max2_2 (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) lt_max2_1) hz4
  have hrank1 : IsSigmaOrPiB (max 1 i) (.bEx x₁ b₁ ψ₁) = true := by
    rw [← hφ1]; simp [hrank]
  have hrank2 : IsSigmaOrPiB (max 1 i) (.bEx x₂ b₂ ψ₂) = true := by
    rw [← hφ2]; simp [hrank]
  have hrankM1 : IsSigmaOrPiB (max 1 i) ((ψ.substNum x (.var z)).substStr Y F₁) = true := by
    simp [hψ]
  have hrankM2 : IsSigmaOrPiB (max 1 i) ((ψ.substNum x (.var z)).substStr Y F₂) = true := by
    simp [hψ]
  have hrankΨ1 : IsSigmaOrPiB (max 1 i) (ψ₁.substNum x₁ (.var z)) = true := by
    rw [isSigmaOrPiB_eq_of_toSOCanonSO hBr1 (max 1 i)]; exact hrankM1
  have hrankΨ2 : IsSigmaOrPiB (max 1 i) (ψ₂.substNum x₂ (.var z)) = true := by
    rw [isSigmaOrPiB_eq_of_toSOCanonSO hBr2 (max 1 i)]; exact hrankM2
  have ihF := (ihCong Y F₁ F₂ L (.s0 (.lt (.var z) b₁) :: Γ₀) (allSigmaOrPiB_s0 _ hΓ₀)
    (.weakL _ hLen) (fun s => viStructL (by viMem) (hBit s)) (ψ.substNum x (.var z))
    (by rw [soQDepth_substNum]; simp only [SOFormula.soQDepth] at hqd; omega) (by simp [hψ])).1
  have ihB := (ihCong Y F₁ F₂ L (.s0 (.lt (.var z) b₂) :: Γ₀) (allSigmaOrPiB_s0 _ hΓ₀)
    (.weakL _ hLen) (fun s => viStructL (by viMem) (hBit s)) (ψ.substNum x (.var z))
    (by rw [soQDepth_substNum]; simp only [SOFormula.soQDepth] at hqd; omega) (by simp [hψ])).2
  rw [hφ1, hφ2]
  exact ⟨vi_bEx_step_dir x₁ x₂ z b₁ b₂ ψ₁ ψ₂ _ _ hΓ₀ hrank2 hrankM1 hrankM2
      ⟨fun p hp => Nat.lt_of_le_of_lt (lenCtxMaxNumVar_mem hp) hz7,
       hb1_lt_z, hψ1_lt_z,
       fun γ hγ => Nat.lt_of_le_of_lt (soListMaxNumVar_mem hγ) hz8,
       fun δ hδ => by rcases List.mem_singleton.mp hδ with rfl; exact hz2⟩
      hEq12 (viOfSOCanon _ _ hrankΨ1 hBr1) ihF (viOfSOCanon _ _ hrankM2 hBr2.symm),
    vi_bEx_step_dir x₂ x₁ z b₂ b₁ ψ₂ ψ₁ _ _ hΓ₀ hrank1 hrankM2 hrankM1
      ⟨fun p hp => Nat.lt_of_le_of_lt (lenCtxMaxNumVar_mem hp) hz7,
       hb2_lt_z, hψ2_lt_z,
       fun γ hγ => Nat.lt_of_le_of_lt (soListMaxNumVar_mem hγ) hz8,
       fun δ hδ => by rcases List.mem_singleton.mp hδ with rfl; exact hz1⟩
      hEq21 (viOfSOCanon _ _ hrankΨ2 hBr2) ihB (viOfSOCanon _ _ hrankM1 hBr1.symm)⟩

private def vi_substStr_exStr_case {i n : Nat}
    (ihCong : ∀ (Y : Nat) (F₁ F₂ : SigmaB0StrDef) (L : List (Nat × NumTerm)) (Γ₀ : List SOFormula),
      AllSigmaOrPiB (max 1 i) Γ₀ = true →
      ViProof i L Γ₀ [.s0 (.eq F₁.lenTerm F₂.lenTerm)] →
      (∀ s : NumTerm, ViProof i L (.s0 (.lt s F₁.lenTerm) :: Γ₀)
        [.s0 ((F₁.bitForm.substNum F₁.bitVar s).iff (F₂.bitForm.substNum F₂.bitVar s))]) →
      ∀ φ : SOFormula, φ.soQDepth ≤ n → IsSigmaOrPiB (max 1 i) φ = true →
        ViProof i L (φ.substStr Y F₁ :: Γ₀) [φ.substStr Y F₂] ×
        ViProof i L (φ.substStr Y F₂ :: Γ₀) [φ.substStr Y F₁])
    (ihRen : ∀ (W U : Nat) (lenT : NumTerm) (L : List (Nat × NumTerm)) (Γ₀ : List SOFormula),
      AllSigmaOrPiB (max 1 i) Γ₀ = true →
      ViProof i L Γ₀ [.s0 (.eq (.len U) lenT)] →
      ∀ φ : SOFormula, φ.soQDepth ≤ n → IsSigmaOrPiB (max 1 i) φ = true →
        φ.boundsGe 0 (max W U + 1) →
        ViProof i L (φ.substStr W (extStrDef U lenT) :: Γ₀) [φ.renameStr W U] ×
        ViProof i L (φ.renameStr W U :: Γ₀) [φ.substStr W (extStrDef U lenT)])
    (Y : Nat) (F₁ F₂ : SigmaB0StrDef) (L : List (Nat × NumTerm)) (Γ₀ : List SOFormula)
    (hΓ₀ : AllSigmaOrPiB (max 1 i) Γ₀ = true)
    (hLen : ViProof i L Γ₀ [.s0 (.eq F₁.lenTerm F₂.lenTerm)])
    (hBit : ∀ s : NumTerm, ViProof i L (.s0 (.lt s F₁.lenTerm) :: Γ₀)
      [.s0 ((F₁.bitForm.substNum F₁.bitVar s).iff (F₂.bitForm.substNum F₂.bitVar s))])
    (V : Nat) (t : NumTerm) (ψ : SOFormula)
    (hqd : (SOFormula.exStr V t ψ).soQDepth ≤ n + 1)
    (hrank : IsSigmaOrPiB (max 1 i) (SOFormula.exStr V t ψ) = true) :
    ViProof i L ((SOFormula.exStr V t ψ).substStr Y F₁ :: Γ₀)
      [(SOFormula.exStr V t ψ).substStr Y F₂] ×
    ViProof i L ((SOFormula.exStr V t ψ).substStr Y F₂ :: Γ₀)
      [(SOFormula.exStr V t ψ).substStr Y F₁] := by
  have hψ := isSigmaOrPiB_exStr_elim hrank
  let nN₁ := max (SOFormula.exStr V t ψ).maxNumVar F₁.maxVar + 1
  let V₁ := max (SOFormula.exStr V t ψ).maxStrVar (max Y (strDefMaxStrVar F₁)) + 1
  let ψ₁' := (ψ.freshen id (updateEnv id V V₁) nN₁ (V₁ + 1)).1
  let t₁ := t.substStrLen Y F₁.lenTerm
  let ψ₁ := ψ₁'.substStrRaw Y F₁
  let nN₂ := max (SOFormula.exStr V t ψ).maxNumVar F₂.maxVar + 1
  let V₂ := max (SOFormula.exStr V t ψ).maxStrVar (max Y (strDefMaxStrVar F₂)) + 1
  let ψ₂' := (ψ.freshen id (updateEnv id V V₂) nN₂ (V₂ + 1)).1
  let t₂ := t.substStrLen Y F₂.lenTerm
  let ψ₂ := ψ₂'.substStrRaw Y F₂
  have hφ1 : (SOFormula.exStr V t ψ).substStr Y F₁ = .exStr V₁ t₁ ψ₁ := by
    dsimp only [SOFormula.substStr, SOFormula.freshen, SOFormula.substStrRaw]
    rw [numTermMapStr_id, numTerm_mapVar_id]
    split_ifs with h
    · exact absurd h (Nat.ne_of_gt lt_max3_2)
    · rfl
  have hφ2 : (SOFormula.exStr V t ψ).substStr Y F₂ = .exStr V₂ t₂ ψ₂ := by
    dsimp only [SOFormula.substStr, SOFormula.freshen, SOFormula.substStrRaw]
    rw [numTermMapStr_id, numTerm_mapVar_id]
    split_ifs with h
    · exact absurd h (Nat.ne_of_gt lt_max3_2)
    · rfl
  let Z := max10 (SOFormula.exStr V₁ t₁ ψ₁).maxStrVar (SOFormula.exStr V₂ t₂ ψ₂).maxStrVar
    ψ₁'.maxStrVar ψ₂'.maxStrVar ψ₁.maxStrVar ψ₂.maxStrVar V₁ V₂
    (lenCtxMaxStrVar L) (soListMaxStrVar Γ₀) + 1
  have hZ1 : (SOFormula.exStr V₁ t₁ ψ₁).maxStrVar < Z := max10_lt1
  have hZ2 : (SOFormula.exStr V₂ t₂ ψ₂).maxStrVar < Z := max10_lt2
  have hZ3 : ψ₁'.maxStrVar < Z := max10_lt3
  have hZ4 : ψ₂'.maxStrVar < Z := max10_lt4
  have hZ5 : ψ₁.maxStrVar < Z := max10_lt5
  have hZ6 : ψ₂.maxStrVar < Z := max10_lt6
  have hZ7 : V₁ < Z := max10_lt7
  have hZ8 : V₂ < Z := max10_lt8
  have hZ9 : lenCtxMaxStrVar L < Z := max10_lt9
  have hZ10 : soListMaxStrVar Γ₀ < Z := max10_lt10
  have ht1Z : numTermMaxStrVar t₁ < Z :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right V₁ _)) hZ1
  have ht2Z : numTermMaxStrVar t₂ < Z :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right V₂ _)) hZ2
  let χ₁ := (ψ₁.freshen id id (ψ₁.maxNumVar + 1) (max ψ₁.maxStrVar (max V₁ Z) + 1)).1
  let χ₂ := (ψ₂.freshen id id (ψ₂.maxNumVar + 1) (max ψ₂.maxStrVar (max V₂ Z) + 1)).1
  have hψV₁ : ψ.maxStrVar < V₁ :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right V _)) lt_max2_1
  have hψV₂ : ψ.maxStrVar < V₂ :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right V _)) lt_max2_1
  have hBr1 : toSOCanonSO (fun _ => none) (fun _ => none) (ψ₁.renameStr V₁ Z) =
      toSOCanonSO (fun _ => none) (fun _ => none) ((ψ.renameStr V Z).substStr Y F₁) :=
    toSOCanonSO_exAllStr_substStr_open_aux Y F₁ V V₁ nN₁ Z ψ
      lt_max2_2 (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) lt_max2_1)
      lt_max2_2 hψV₁ hZ7 (Nat.lt_trans hψV₁ hZ7) hZ3
  have hBr2 : toSOCanonSO (fun _ => none) (fun _ => none) (ψ₂.renameStr V₂ Z) =
      toSOCanonSO (fun _ => none) (fun _ => none) ((ψ.renameStr V Z).substStr Y F₂) :=
    toSOCanonSO_exAllStr_substStr_open_aux Y F₂ V V₂ nN₂ Z ψ
      lt_max2_2 (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) lt_max2_1)
      lt_max2_2 hψV₂ hZ8 (Nat.lt_trans hψV₂ hZ8) hZ4
  have hX1Can : toSOCanonSO (fun _ => none) (fun _ => none) ψ₁ =
      toSOCanonSO (fun _ => none) (fun _ => none) χ₁ :=
    (toSOCanonSO_freshen ψ₁ id id _ _ (fun _ => none) (fun _ => none)
      (fun _ => none) (fun _ => none) (fun _ h => Nat.lt_succ_of_le h)
      (fun _ _ => ⟨rfl, fun _ => rfl⟩) (fun _ _ h => by cases h)
      (fun _ h => Nat.lt_succ_of_le (Nat.le_trans h (Nat.le_max_left _ _)))
      (fun _ _ => ⟨rfl, fun _ => rfl⟩) (fun _ _ h => by cases h)).symm
  have hX2Can : toSOCanonSO (fun _ => none) (fun _ => none) ψ₂ =
      toSOCanonSO (fun _ => none) (fun _ => none) χ₂ :=
    (toSOCanonSO_freshen ψ₂ id id _ _ (fun _ => none) (fun _ => none)
      (fun _ => none) (fun _ => none) (fun _ h => Nat.lt_succ_of_le h)
      (fun _ _ => ⟨rfl, fun _ => rfl⟩) (fun _ _ h => by cases h)
      (fun _ h => Nat.lt_succ_of_le (Nat.le_trans h (Nat.le_max_left _ _)))
      (fun _ _ => ⟨rfl, fun _ => rfl⟩) (fun _ _ h => by cases h)).symm
  have hX1Ren : toSOCanonSO (fun _ => none) (fun _ => none) (ψ₁.renameStr V₁ Z) =
      toSOCanonSO (fun _ => none) (fun _ => none) (χ₁.renameStr V₁ Z) :=
    toSOCanonSO_renameStr_open_freshen V₁ Z ψ₁ _ _ (Nat.lt_succ_self _)
      (Nat.lt_succ_self _)
      (Or.inr (SOFormula.hasBoundStrVar_false_of_hasStrVar_false ψ₁
        (SOFormula.hasStrVar_of_gt ψ₁ hZ5)))
  have hX2Ren : toSOCanonSO (fun _ => none) (fun _ => none) (ψ₂.renameStr V₂ Z) =
      toSOCanonSO (fun _ => none) (fun _ => none) (χ₂.renameStr V₂ Z) :=
    toSOCanonSO_renameStr_open_freshen V₂ Z ψ₂ _ _ (Nat.lt_succ_self _)
      (Nat.lt_succ_self _)
      (Or.inr (SOFormula.hasBoundStrVar_false_of_hasStrVar_false ψ₂
        (SOFormula.hasStrVar_of_gt ψ₂ hZ6)))
  have hX1Sub : toSOCanonSO (fun _ => none) (fun _ => none) (χ₁.substStr V₁ (extStrDef Z t₁)) =
      toSOCanonSO (fun _ => none) (fun _ => none) (ψ₁.substStr V₁ (extStrDef Z t₁)) :=
    toSOCanonSO_substStr_congr V₁ (extStrDef Z t₁) _ _ hX1Can.symm
  have hX2Sub : toSOCanonSO (fun _ => none) (fun _ => none) (χ₂.substStr V₂ (extStrDef Z t₂)) =
      toSOCanonSO (fun _ => none) (fun _ => none) (ψ₂.substStr V₂ (extStrDef Z t₂)) :=
    toSOCanonSO_substStr_congr V₂ (extStrDef Z t₂) _ _ hX2Can.symm
  have hrankM1 : IsSigmaOrPiB (max 1 i) ((ψ.renameStr V Z).substStr Y F₁) = true := by
    simp [hψ]
  have hrankM2 : IsSigmaOrPiB (max 1 i) ((ψ.renameStr V Z).substStr Y F₂) = true := by
    simp [hψ]
  have hrankΨ1 : IsSigmaOrPiB (max 1 i) (ψ₁.renameStr V₁ Z) = true := by
    rw [isSigmaOrPiB_eq_of_toSOCanonSO hBr1 (max 1 i)]; exact hrankM1
  have hrankΨ2 : IsSigmaOrPiB (max 1 i) (ψ₂.renameStr V₂ Z) = true := by
    rw [isSigmaOrPiB_eq_of_toSOCanonSO hBr2 (max 1 i)]; exact hrankM2
  have hrankX1R : IsSigmaOrPiB (max 1 i) (χ₁.renameStr V₁ Z) = true := by
    rw [isSigmaOrPiB_eq_of_toSOCanonSO hX1Ren.symm (max 1 i)]; exact hrankΨ1
  have hrankX2R : IsSigmaOrPiB (max 1 i) (χ₂.renameStr V₂ Z) = true := by
    rw [isSigmaOrPiB_eq_of_toSOCanonSO hX2Ren.symm (max 1 i)]; exact hrankΨ2
  have hrankX1 : IsSigmaOrPiB (max 1 i) χ₁ = true := by simpa using hrankX1R
  have hrankX2 : IsSigmaOrPiB (max 1 i) χ₂ = true := by simpa using hrankX2R
  have hrankX1S : IsSigmaOrPiB (max 1 i) (χ₁.substStr V₁ (extStrDef Z t₁)) = true := by
    simpa using hrankX1
  have hrankX2S : IsSigmaOrPiB (max 1 i) (χ₂.substStr V₂ (extStrDef Z t₂)) = true := by
    simpa using hrankX2
  have hLen12F : ViProof i ((Z, t₁) :: L) Γ₀ [.s0 (.eq t₁ t₂)] :=
    vi_substStr_numLen_eq Y F₁ F₂ t (.weakLen (Z, t₁) hLen)
  have hEqZ12 : ViProof i ((Z, t₁) :: L) Γ₀ [.s0 (.eq (.len Z) t₂)] :=
    viCut1 _ (by simp [IsSigmaOrPiB]) (.lenAx Z t₁ List.mem_cons_self)
      (viCut1 _ (by simp [IsSigmaOrPiB]) (viStructL (by viMem) hLen12F)
        (viStructL (by viMem) (vi_eq_trans (.len Z) t₁ t₂)))
  have hLen21B : ViProof i ((Z, t₂) :: L) Γ₀ [.s0 (.eq t₂ t₁)] :=
    viCut1 _ (by simp [IsSigmaOrPiB]) (vi_substStr_numLen_eq Y F₁ F₂ t (.weakLen (Z, t₂) hLen))
      (viStructL (by viMem) (vi_eq_symm t₁ t₂))
  have hEqZ21 : ViProof i ((Z, t₂) :: L) Γ₀ [.s0 (.eq (.len Z) t₁)] :=
    viCut1 _ (by simp [IsSigmaOrPiB]) (.lenAx Z t₂ List.mem_cons_self)
      (viCut1 _ (by simp [IsSigmaOrPiB]) (viStructL (by viMem) hLen21B)
        (viStructL (by viMem) (vi_eq_trans (.len Z) t₂ t₁)))
  have hihF := (ihCong Y F₁ F₂ ((Z, t₁) :: L) Γ₀ hΓ₀ (.weakLen (Z, t₁) hLen)
    (fun s => .weakLen (Z, t₁) (hBit s)) (ψ.renameStr V Z)
    (by rw [soQDepth_renameStr]; simp only [SOFormula.soQDepth] at hqd; omega) (by simp [hψ])).1
  have hihB := (ihCong Y F₁ F₂ ((Z, t₂) :: L) Γ₀ hΓ₀ (.weakLen (Z, t₂) hLen)
    (fun s => .weakLen (Z, t₂) (hBit s)) (ψ.renameStr V Z)
    (by rw [soQDepth_renameStr]; simp only [SOFormula.soQDepth] at hqd; omega) (by simp [hψ])).2
  have hRen2 := (ihRen V₂ Z t₂ ((Z, t₁) :: L) Γ₀ hΓ₀ hEqZ12 χ₂
    (by dsimp [χ₂, ψ₂, ψ₂']; rw [soQDepth_freshen, soQDepth_substStrRaw, soQDepth_freshen];
        simp only [SOFormula.soQDepth] at hqd; omega)
    hrankX2 (soBoundsGe_mono (Nat.zero_le _) (Nat.succ_le_succ (Nat.le_max_right _ _)) _
      (soFreshen_boundsGe ψ₂ id id _ _))).2
  have hRen1 := (ihRen V₁ Z t₁ ((Z, t₂) :: L) Γ₀ hΓ₀ hEqZ21 χ₁
    (by dsimp [χ₁, ψ₁, ψ₁']; rw [soQDepth_freshen, soQDepth_substStrRaw, soQDepth_freshen];
        simp only [SOFormula.soQDepth] at hqd; omega)
    hrankX1 (soBoundsGe_mono (Nat.zero_le _) (Nat.succ_le_succ (Nat.le_max_right _ _)) _
      (soFreshen_boundsGe ψ₁ id id _ _))).2
  rw [hφ1, hφ2]
  exact ⟨vi_exStr_step_dir V₁ V₂ Z t₁ t₂ ψ₁ ψ₂ _ _ χ₂ hrankM1 hrankM2 hrankX2R hrankX2S
      (lenCtx_fresh_of_gt hZ9)
      (numTerm_hasStrVar_of_gt t₁ ht1Z)
      (soList_fresh_of_gt hZ10)
      (SOFormula.hasFreeStrVar_false_of_hasStrVar_false _ (SOFormula.hasStrVar_of_gt _ hZ2))
      (Or.inr (SOFormula.hasStrVar_of_gt ψ₁ hZ5))
      (viOfSOCanon _ _ hrankΨ1 hBr1) hihF (viOfSOCanon _ _ hrankM2 (hBr2.symm.trans hX2Ren))
      hRen2 (viOfSOCanon _ _ hrankX2S hX2Sub),
    vi_exStr_step_dir V₂ V₁ Z t₂ t₁ ψ₂ ψ₁ _ _ χ₁ hrankM2 hrankM1 hrankX1R hrankX1S
      (lenCtx_fresh_of_gt hZ9)
      (numTerm_hasStrVar_of_gt t₂ ht2Z)
      (soList_fresh_of_gt hZ10)
      (SOFormula.hasFreeStrVar_false_of_hasStrVar_false _ (SOFormula.hasStrVar_of_gt _ hZ1))
      (Or.inr (SOFormula.hasStrVar_of_gt ψ₂ hZ6))
      (viOfSOCanon _ _ hrankΨ2 hBr2) hihB (viOfSOCanon _ _ hrankM1 (hBr1.symm.trans hX1Ren))
      hRen1 (viOfSOCanon _ _ hrankX1S hX1Sub)⟩

private def vi_substStr_allStr_case {i n : Nat}
    (ihCong : ∀ (Y : Nat) (F₁ F₂ : SigmaB0StrDef) (L : List (Nat × NumTerm)) (Γ₀ : List SOFormula),
      AllSigmaOrPiB (max 1 i) Γ₀ = true →
      ViProof i L Γ₀ [.s0 (.eq F₁.lenTerm F₂.lenTerm)] →
      (∀ s : NumTerm, ViProof i L (.s0 (.lt s F₁.lenTerm) :: Γ₀)
        [.s0 ((F₁.bitForm.substNum F₁.bitVar s).iff (F₂.bitForm.substNum F₂.bitVar s))]) →
      ∀ φ : SOFormula, φ.soQDepth ≤ n → IsSigmaOrPiB (max 1 i) φ = true →
        ViProof i L (φ.substStr Y F₁ :: Γ₀) [φ.substStr Y F₂] ×
        ViProof i L (φ.substStr Y F₂ :: Γ₀) [φ.substStr Y F₁])
    (ihRen : ∀ (W U : Nat) (lenT : NumTerm) (L : List (Nat × NumTerm)) (Γ₀ : List SOFormula),
      AllSigmaOrPiB (max 1 i) Γ₀ = true →
      ViProof i L Γ₀ [.s0 (.eq (.len U) lenT)] →
      ∀ φ : SOFormula, φ.soQDepth ≤ n → IsSigmaOrPiB (max 1 i) φ = true →
        φ.boundsGe 0 (max W U + 1) →
        ViProof i L (φ.substStr W (extStrDef U lenT) :: Γ₀) [φ.renameStr W U] ×
        ViProof i L (φ.renameStr W U :: Γ₀) [φ.substStr W (extStrDef U lenT)])
    (Y : Nat) (F₁ F₂ : SigmaB0StrDef) (L : List (Nat × NumTerm)) (Γ₀ : List SOFormula)
    (hΓ₀ : AllSigmaOrPiB (max 1 i) Γ₀ = true)
    (hLen : ViProof i L Γ₀ [.s0 (.eq F₁.lenTerm F₂.lenTerm)])
    (hBit : ∀ s : NumTerm, ViProof i L (.s0 (.lt s F₁.lenTerm) :: Γ₀)
      [.s0 ((F₁.bitForm.substNum F₁.bitVar s).iff (F₂.bitForm.substNum F₂.bitVar s))])
    (V : Nat) (t : NumTerm) (ψ : SOFormula)
    (hqd : (SOFormula.allStr V t ψ).soQDepth ≤ n + 1)
    (hrank : IsSigmaOrPiB (max 1 i) (SOFormula.allStr V t ψ) = true) :
    ViProof i L ((SOFormula.allStr V t ψ).substStr Y F₁ :: Γ₀)
      [(SOFormula.allStr V t ψ).substStr Y F₂] ×
    ViProof i L ((SOFormula.allStr V t ψ).substStr Y F₂ :: Γ₀)
      [(SOFormula.allStr V t ψ).substStr Y F₁] := by
  have hψ := isSigmaOrPiB_allStr_elim hrank
  let nN₁ := max (SOFormula.allStr V t ψ).maxNumVar F₁.maxVar + 1
  let V₁ := max (SOFormula.allStr V t ψ).maxStrVar (max Y (strDefMaxStrVar F₁)) + 1
  let ψ₁' := (ψ.freshen id (updateEnv id V V₁) nN₁ (V₁ + 1)).1
  let t₁ := t.substStrLen Y F₁.lenTerm
  let ψ₁ := ψ₁'.substStrRaw Y F₁
  let nN₂ := max (SOFormula.allStr V t ψ).maxNumVar F₂.maxVar + 1
  let V₂ := max (SOFormula.allStr V t ψ).maxStrVar (max Y (strDefMaxStrVar F₂)) + 1
  let ψ₂' := (ψ.freshen id (updateEnv id V V₂) nN₂ (V₂ + 1)).1
  let t₂ := t.substStrLen Y F₂.lenTerm
  let ψ₂ := ψ₂'.substStrRaw Y F₂
  have hφ1 : (SOFormula.allStr V t ψ).substStr Y F₁ = .allStr V₁ t₁ ψ₁ := by
    dsimp only [SOFormula.substStr, SOFormula.freshen, SOFormula.substStrRaw]
    rw [numTermMapStr_id, numTerm_mapVar_id]
    split_ifs with h
    · exact absurd h (Nat.ne_of_gt lt_max3_2)
    · rfl
  have hφ2 : (SOFormula.allStr V t ψ).substStr Y F₂ = .allStr V₂ t₂ ψ₂ := by
    dsimp only [SOFormula.substStr, SOFormula.freshen, SOFormula.substStrRaw]
    rw [numTermMapStr_id, numTerm_mapVar_id]
    split_ifs with h
    · exact absurd h (Nat.ne_of_gt lt_max3_2)
    · rfl
  let Z := max10 (SOFormula.allStr V₁ t₁ ψ₁).maxStrVar (SOFormula.allStr V₂ t₂ ψ₂).maxStrVar
    ψ₁'.maxStrVar ψ₂'.maxStrVar ψ₁.maxStrVar ψ₂.maxStrVar V₁ V₂
    (lenCtxMaxStrVar L) (soListMaxStrVar Γ₀) + 1
  have hZ1 : (SOFormula.allStr V₁ t₁ ψ₁).maxStrVar < Z := max10_lt1
  have hZ2 : (SOFormula.allStr V₂ t₂ ψ₂).maxStrVar < Z := max10_lt2
  have hZ3 : ψ₁'.maxStrVar < Z := max10_lt3
  have hZ4 : ψ₂'.maxStrVar < Z := max10_lt4
  have hZ5 : ψ₁.maxStrVar < Z := max10_lt5
  have hZ6 : ψ₂.maxStrVar < Z := max10_lt6
  have hZ7 : V₁ < Z := max10_lt7
  have hZ8 : V₂ < Z := max10_lt8
  have hZ9 : lenCtxMaxStrVar L < Z := max10_lt9
  have hZ10 : soListMaxStrVar Γ₀ < Z := max10_lt10
  have ht1Z : numTermMaxStrVar t₁ < Z :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right V₁ _)) hZ1
  have ht2Z : numTermMaxStrVar t₂ < Z :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right V₂ _)) hZ2
  have hψV₁ : ψ.maxStrVar < V₁ :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right V _)) lt_max2_1
  have hψV₂ : ψ.maxStrVar < V₂ :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right V _)) lt_max2_1
  let χ₁ := (ψ₁.freshen id id (ψ₁.maxNumVar + 1) (max ψ₁.maxStrVar (max V₁ Z) + 1)).1
  let χ₂ := (ψ₂.freshen id id (ψ₂.maxNumVar + 1) (max ψ₂.maxStrVar (max V₂ Z) + 1)).1
  have hBr1 : toSOCanonSO (fun _ => none) (fun _ => none) (ψ₁.renameStr V₁ Z) =
      toSOCanonSO (fun _ => none) (fun _ => none) ((ψ.renameStr V Z).substStr Y F₁) :=
    toSOCanonSO_exAllStr_substStr_open_aux Y F₁ V V₁ nN₁ Z ψ
      lt_max2_2 (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) lt_max2_1)
      lt_max2_2 hψV₁ hZ7 (Nat.lt_trans hψV₁ hZ7) hZ3
  have hBr2 : toSOCanonSO (fun _ => none) (fun _ => none) (ψ₂.renameStr V₂ Z) =
      toSOCanonSO (fun _ => none) (fun _ => none) ((ψ.renameStr V Z).substStr Y F₂) :=
    toSOCanonSO_exAllStr_substStr_open_aux Y F₂ V V₂ nN₂ Z ψ
      lt_max2_2 (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) lt_max2_1)
      lt_max2_2 hψV₂ hZ8 (Nat.lt_trans hψV₂ hZ8) hZ4
  have hX1Can : toSOCanonSO (fun _ => none) (fun _ => none) ψ₁ =
      toSOCanonSO (fun _ => none) (fun _ => none) χ₁ :=
    (toSOCanonSO_freshen ψ₁ id id _ _ (fun _ => none) (fun _ => none)
      (fun _ => none) (fun _ => none) (fun _ h => Nat.lt_succ_of_le h)
      (fun _ _ => ⟨rfl, fun _ => rfl⟩) (fun _ _ h => by cases h)
      (fun _ h => Nat.lt_succ_of_le (Nat.le_trans h (Nat.le_max_left _ _)))
      (fun _ _ => ⟨rfl, fun _ => rfl⟩) (fun _ _ h => by cases h)).symm
  have hX2Can : toSOCanonSO (fun _ => none) (fun _ => none) ψ₂ =
      toSOCanonSO (fun _ => none) (fun _ => none) χ₂ :=
    (toSOCanonSO_freshen ψ₂ id id _ _ (fun _ => none) (fun _ => none)
      (fun _ => none) (fun _ => none) (fun _ h => Nat.lt_succ_of_le h)
      (fun _ _ => ⟨rfl, fun _ => rfl⟩) (fun _ _ h => by cases h)
      (fun _ h => Nat.lt_succ_of_le (Nat.le_trans h (Nat.le_max_left _ _)))
      (fun _ _ => ⟨rfl, fun _ => rfl⟩) (fun _ _ h => by cases h)).symm
  have hX1Ren : toSOCanonSO (fun _ => none) (fun _ => none) (χ₁.renameStr V₁ Z) =
      toSOCanonSO (fun _ => none) (fun _ => none) (ψ₁.renameStr V₁ Z) :=
    (toSOCanonSO_renameStr_open_freshen V₁ Z ψ₁ _ _ (Nat.lt_succ_self _)
      (Nat.lt_succ_self _)
      (Or.inr (SOFormula.hasBoundStrVar_false_of_hasStrVar_false ψ₁
        (SOFormula.hasStrVar_of_gt ψ₁ hZ5)))).symm
  have hX2Ren : toSOCanonSO (fun _ => none) (fun _ => none) (χ₂.renameStr V₂ Z) =
      toSOCanonSO (fun _ => none) (fun _ => none) (ψ₂.renameStr V₂ Z) :=
    (toSOCanonSO_renameStr_open_freshen V₂ Z ψ₂ _ _ (Nat.lt_succ_self _)
      (Nat.lt_succ_self _)
      (Or.inr (SOFormula.hasBoundStrVar_false_of_hasStrVar_false ψ₂
        (SOFormula.hasStrVar_of_gt ψ₂ hZ6)))).symm
  have hX1Sub : toSOCanonSO (fun _ => none) (fun _ => none) (ψ₁.substStr V₁ (extStrDef Z t₁)) =
      toSOCanonSO (fun _ => none) (fun _ => none) (χ₁.substStr V₁ (extStrDef Z t₁)) :=
    toSOCanonSO_substStr_congr V₁ (extStrDef Z t₁) _ _ hX1Can
  have hX2Sub : toSOCanonSO (fun _ => none) (fun _ => none) (ψ₂.substStr V₂ (extStrDef Z t₂)) =
      toSOCanonSO (fun _ => none) (fun _ => none) (χ₂.substStr V₂ (extStrDef Z t₂)) :=
    toSOCanonSO_substStr_congr V₂ (extStrDef Z t₂) _ _ hX2Can
  have hrankM1 : IsSigmaOrPiB (max 1 i) ((ψ.renameStr V Z).substStr Y F₁) = true := by
    simp [hψ]
  have hrankM2 : IsSigmaOrPiB (max 1 i) ((ψ.renameStr V Z).substStr Y F₂) = true := by
    simp [hψ]
  have hrankΨ1 : IsSigmaOrPiB (max 1 i) (ψ₁.renameStr V₁ Z) = true := by
    rw [isSigmaOrPiB_eq_of_toSOCanonSO hBr1 (max 1 i)]; exact hrankM1
  have hrankΨ2 : IsSigmaOrPiB (max 1 i) (ψ₂.renameStr V₂ Z) = true := by
    rw [isSigmaOrPiB_eq_of_toSOCanonSO hBr2 (max 1 i)]; exact hrankM2
  have hrankX1R : IsSigmaOrPiB (max 1 i) (χ₁.renameStr V₁ Z) = true := by
    rw [isSigmaOrPiB_eq_of_toSOCanonSO hX1Ren (max 1 i)]; exact hrankΨ1
  have hrankX2R : IsSigmaOrPiB (max 1 i) (χ₂.renameStr V₂ Z) = true := by
    rw [isSigmaOrPiB_eq_of_toSOCanonSO hX2Ren (max 1 i)]; exact hrankΨ2
  have hrankX1 : IsSigmaOrPiB (max 1 i) χ₁ = true := by simpa using hrankX1R
  have hrankX2 : IsSigmaOrPiB (max 1 i) χ₂ = true := by simpa using hrankX2R
  have hrankX1S : IsSigmaOrPiB (max 1 i) (χ₁.substStr V₁ (extStrDef Z t₁)) = true := by
    simpa using hrankX1
  have hrankX2S : IsSigmaOrPiB (max 1 i) (χ₂.substStr V₂ (extStrDef Z t₂)) = true := by
    simpa using hrankX2
  have hrankΨ1S : IsSigmaOrPiB (max 1 i) (ψ₁.substStr V₁ (extStrDef Z t₁)) = true := by
    rw [isSigmaOrPiB_eq_of_toSOCanonSO hX1Sub (max 1 i)]; exact hrankX1S
  have hrankΨ2S : IsSigmaOrPiB (max 1 i) (ψ₂.substStr V₂ (extStrDef Z t₂)) = true := by
    rw [isSigmaOrPiB_eq_of_toSOCanonSO hX2Sub (max 1 i)]; exact hrankX2S
  have hLen21F : ViProof i ((Z, t₂) :: L) Γ₀ [.s0 (.eq t₂ t₁)] :=
    viCut1 _ (by simp [IsSigmaOrPiB]) (vi_substStr_numLen_eq Y F₁ F₂ t (.weakLen (Z, t₂) hLen))
      (viStructL (by viMem) (vi_eq_symm t₁ t₂))
  have hEqZ21 : ViProof i ((Z, t₂) :: L) Γ₀ [.s0 (.eq (.len Z) t₁)] :=
    viCut1 _ (by simp [IsSigmaOrPiB]) (.lenAx Z t₂ List.mem_cons_self)
      (viCut1 _ (by simp [IsSigmaOrPiB]) (viStructL (by viMem) hLen21F)
        (viStructL (by viMem) (vi_eq_trans (.len Z) t₂ t₁)))
  have hEqZ12 : ViProof i ((Z, t₁) :: L) Γ₀ [.s0 (.eq (.len Z) t₂)] :=
    viCut1 _ (by simp [IsSigmaOrPiB]) (.lenAx Z t₁ List.mem_cons_self)
      (viCut1 _ (by simp [IsSigmaOrPiB])
        (viStructL (by viMem) (vi_substStr_numLen_eq Y F₁ F₂ t (.weakLen (Z, t₁) hLen)))
        (viStructL (by viMem) (vi_eq_trans (.len Z) t₁ t₂)))
  have hihF := (ihCong Y F₁ F₂ ((Z, t₂) :: L) Γ₀ hΓ₀ (.weakLen (Z, t₂) hLen)
    (fun s => .weakLen (Z, t₂) (hBit s)) (ψ.renameStr V Z)
    (by rw [soQDepth_renameStr]; simp only [SOFormula.soQDepth] at hqd; omega) (by simp [hψ])).1
  have hihB := (ihCong Y F₁ F₂ ((Z, t₁) :: L) Γ₀ hΓ₀ (.weakLen (Z, t₁) hLen)
    (fun s => .weakLen (Z, t₁) (hBit s)) (ψ.renameStr V Z)
    (by rw [soQDepth_renameStr]; simp only [SOFormula.soQDepth] at hqd; omega) (by simp [hψ])).2
  have hRen1 := (ihRen V₁ Z t₁ ((Z, t₂) :: L) Γ₀ hΓ₀ hEqZ21 χ₁
    (by dsimp [χ₁, ψ₁, ψ₁']; rw [soQDepth_freshen, soQDepth_substStrRaw, soQDepth_freshen];
        simp only [SOFormula.soQDepth] at hqd; omega)
    hrankX1 (soBoundsGe_mono (Nat.zero_le _) (Nat.succ_le_succ (Nat.le_max_right _ _)) _
      (soFreshen_boundsGe ψ₁ id id _ _))).1
  have hRen2 := (ihRen V₂ Z t₂ ((Z, t₁) :: L) Γ₀ hΓ₀ hEqZ12 χ₂
    (by dsimp [χ₂, ψ₂, ψ₂']; rw [soQDepth_freshen, soQDepth_substStrRaw, soQDepth_freshen];
        simp only [SOFormula.soQDepth] at hqd; omega)
    hrankX2 (soBoundsGe_mono (Nat.zero_le _) (Nat.succ_le_succ (Nat.le_max_right _ _)) _
      (soFreshen_boundsGe ψ₂ id id _ _))).1
  rw [hφ1, hφ2]
  exact ⟨vi_allStr_step_dir V₁ V₂ Z t₁ t₂ ψ₁ ψ₂ _ _ χ₁ hrankX1S hrankX1R hrankM1 hrankM2
      (lenCtx_fresh_of_gt hZ9)
      (numTerm_hasStrVar_of_gt t₂ ht2Z)
      (soList_fresh_of_gt hZ10)
      (SOFormula.hasFreeStrVar_false_of_hasStrVar_false _ (SOFormula.hasStrVar_of_gt _ hZ1))
      (Or.inr (SOFormula.hasStrVar_of_gt ψ₂ hZ6))
      (viOfSOCanon _ _ hrankΨ1S hX1Sub) hRen1 (viOfSOCanon _ _ hrankX1R (hX1Ren.trans hBr1))
      hihF (viOfSOCanon _ _ hrankM2 hBr2.symm),
    vi_allStr_step_dir V₂ V₁ Z t₂ t₁ ψ₂ ψ₁ _ _ χ₂ hrankX2S hrankX2R hrankM2 hrankM1
      (lenCtx_fresh_of_gt hZ9)
      (numTerm_hasStrVar_of_gt t₁ ht1Z)
      (soList_fresh_of_gt hZ10)
      (SOFormula.hasFreeStrVar_false_of_hasStrVar_false _ (SOFormula.hasStrVar_of_gt _ hZ2))
      (Or.inr (SOFormula.hasStrVar_of_gt ψ₁ hZ5))
      (viOfSOCanon _ _ hrankΨ2S hX2Sub) hRen2 (viOfSOCanon _ _ hrankX2R (hX2Ren.trans hBr2))
      hihB (viOfSOCanon _ _ hrankM1 hBr1.symm)⟩

private def vi_extRename_bAll_case {i n : Nat}
    (ihRen : ∀ (W U : Nat) (lenT : NumTerm) (L : List (Nat × NumTerm)) (Γ₀ : List SOFormula),
      AllSigmaOrPiB (max 1 i) Γ₀ = true →
      ViProof i L Γ₀ [.s0 (.eq (.len U) lenT)] →
      ∀ φ : SOFormula, φ.soQDepth ≤ n → IsSigmaOrPiB (max 1 i) φ = true →
        φ.boundsGe 0 (max W U + 1) →
        ViProof i L (φ.substStr W (extStrDef U lenT) :: Γ₀) [φ.renameStr W U] ×
        ViProof i L (φ.renameStr W U :: Γ₀) [φ.substStr W (extStrDef U lenT)])
    (W U : Nat) (lenT : NumTerm) (L : List (Nat × NumTerm)) (Γ₀ : List SOFormula)
    (hΓ₀ : AllSigmaOrPiB (max 1 i) Γ₀ = true)
    (hEq : ViProof i L Γ₀ [.s0 (.eq (.len U) lenT)])
    (x : Nat) (b : NumTerm) (ψ : SOFormula)
    (hqd : (SOFormula.bAll x b ψ).soQDepth ≤ n + 1)
    (hrank : IsSigmaOrPiB (max 1 i) (SOFormula.bAll x b ψ) = true)
    (hbv : (SOFormula.bAll x b ψ).boundsGe 0 (max W U + 1)) :
    ViProof i L ((SOFormula.bAll x b ψ).substStr W (extStrDef U lenT) :: Γ₀)
      [(SOFormula.bAll x b ψ).renameStr W U] ×
    ViProof i L ((SOFormula.bAll x b ψ).renameStr W U :: Γ₀)
      [(SOFormula.bAll x b ψ).substStr W (extStrDef U lenT)] := by
  have hψ := isSigmaOrPiB_bAll_elim hrank
  let F := extStrDef U lenT
  let x₁ := max (SOFormula.bAll x b ψ).maxNumVar F.maxVar + 1
  let nS₁ := max (SOFormula.bAll x b ψ).maxStrVar (max W (strDefMaxStrVar F)) + 1
  let ψ₁' := (ψ.freshen (updateEnv id x x₁) id (x₁ + 1) nS₁).1
  let b₁ := b.substStrLen W F.lenTerm
  let ψ₁ := ψ₁'.substStrRaw W F
  let b₂ := numTermRenameStr W U b
  let ψ₂ := ψ.renameStr W U
  have hφ1 : (SOFormula.bAll x b ψ).substStr W F = .bAll x₁ b₁ ψ₁ := by
    dsimp only [SOFormula.substStr, SOFormula.freshen, SOFormula.substStrRaw]
    rw [numTermMapStr_id, numTerm_mapVar_id]; try rfl
  have hφ2 : (SOFormula.bAll x b ψ).renameStr W U = .bAll x b₂ ψ₂ := rfl
  let z := max8 (SOFormula.bAll x₁ b₁ ψ₁).maxNumVar (SOFormula.bAll x b₂ ψ₂).maxNumVar
    ψ₁'.maxNumVar ψ.maxNumVar F.maxVar x (lenCtxMaxNumVar L) (soListMaxNumVar Γ₀) + 1
  have hz1 : (SOFormula.bAll x₁ b₁ ψ₁).maxNumVar < z := max8_lt1
  have hz2 : (SOFormula.bAll x b₂ ψ₂).maxNumVar < z := max8_lt2
  have hz3 : ψ₁'.maxNumVar < z := max8_lt3
  have hz4 : ψ.maxNumVar < z := max8_lt4
  have hz5 : F.maxVar < z := max8_lt5
  have hz6 : x < z := max8_lt6
  have hz7 : lenCtxMaxNumVar L < z := max8_lt7
  have hz8 : soListMaxNumVar Γ₀ < z := max8_lt8
  have hx1_lt_z : x₁ < z := Nat.lt_of_le_of_lt (Nat.le_max_left x₁ _) hz1
  have hb1_lt_z : b₁.maxVar < z :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right x₁ _)) hz1
  have hb2_lt_z : b₂.maxVar < z :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right x _)) hz2
  have hψ1_lt_z : ψ₁.maxNumVar < z :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right x₁ _)) hz1
  have hψ2_lt_z : ψ₂.maxNumVar < z :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right x _)) hz2
  have hEq12 : ViProof i L Γ₀ [.s0 (.eq b₁ b₂)] := vi_extLen_numRename_eq W U lenT b hEq
  have hEq21 : ViProof i L Γ₀ [.s0 (.eq b₂ b₁)] :=
    viCut1 _ (by simp [IsSigmaOrPiB]) hEq12 (viStructL (by viMem) (vi_eq_symm b₁ b₂))
  have hBr1 : toSOCanonSO (fun _ => none) (fun _ => none) (ψ₁.substNum x₁ (.var z)) =
      toSOCanonSO (fun _ => none) (fun _ => none) ((ψ.substNum x (.var z)).substStr W F) :=
    toSOCanonSO_bQuant_inst_substStr_aux W F x x₁ nS₁ z ψ
      lt_max2_2 hz5 (Nat.lt_succ_of_lt hx1_lt_z)
      (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right x _)) lt_max2_1)
      lt_max2_2 (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) lt_max2_1) hz3
  have hBr2 : toSOCanonSO (fun _ => none) (fun _ => none) (ψ₂.substNum x (.var z)) =
      toSOCanonSO (fun _ => none) (fun _ => none) ((ψ.substNum x (.var z)).renameStr W U) :=
    toSOCanonSO_bQuant_inst_renameStr_aux W U x z ψ (Nat.lt_succ_of_lt hz6) hz4 hbv.2
  have hrank1 : IsSigmaOrPiB (max 1 i) (.bAll x₁ b₁ ψ₁) = true := by rw [← hφ1]; simpa using hrank
  have hrank2 : IsSigmaOrPiB (max 1 i) (.bAll x b₂ ψ₂) = true := by rw [← hφ2]; simpa using hrank
  have hrankM1 : IsSigmaOrPiB (max 1 i) ((ψ.substNum x (.var z)).substStr W F) = true := by
    simp [hψ]
  have hrankM2 : IsSigmaOrPiB (max 1 i) ((ψ.substNum x (.var z)).renameStr W U) = true := by
    simp [hψ]
  have hrankΨ1 : IsSigmaOrPiB (max 1 i) (ψ₁.substNum x₁ (.var z)) = true := by
    rw [isSigmaOrPiB_eq_of_toSOCanonSO hBr1 (max 1 i)]; exact hrankM1
  have hrankΨ2 : IsSigmaOrPiB (max 1 i) (ψ₂.substNum x (.var z)) = true := by
    rw [isSigmaOrPiB_eq_of_toSOCanonSO hBr2 (max 1 i)]; exact hrankM2
  have hihF := (ihRen W U lenT L (.s0 (.lt (.var z) b₂) :: Γ₀) (allSigmaOrPiB_s0 _ hΓ₀)
    (.weakL _ hEq) (ψ.substNum x (.var z))
    (by rw [soQDepth_substNum]; simp only [SOFormula.soQDepth] at hqd; omega)
    (by simp [hψ]) (soBoundsGe0_substNum x (.var z) (max W U + 1) ψ hbv.2)).1
  have hihB := (ihRen W U lenT L (.s0 (.lt (.var z) b₁) :: Γ₀) (allSigmaOrPiB_s0 _ hΓ₀)
    (.weakL _ hEq) (ψ.substNum x (.var z))
    (by rw [soQDepth_substNum]; simp only [SOFormula.soQDepth] at hqd; omega)
    (by simp [hψ]) (soBoundsGe0_substNum x (.var z) (max W U + 1) ψ hbv.2)).2
  rw [hφ1, hφ2]
  exact ⟨vi_bAll_step_dir x₁ x z b₁ b₂ ψ₁ ψ₂ _ _ hΓ₀ hrank1 hrankM1 hrankM2
      ⟨fun p hp => Nat.lt_of_le_of_lt (lenCtxMaxNumVar_mem hp) hz7,
       hb2_lt_z, hψ2_lt_z,
       fun γ hγ => by
         rcases List.mem_cons.mp hγ with rfl | hΓ
         · exact hz1
         · exact Nat.lt_of_le_of_lt (soListMaxNumVar_mem hΓ) hz8,
       fun _ h => absurd h List.not_mem_nil⟩
      hEq12 (viOfSOCanon _ _ hrankΨ1 hBr1) hihF (viOfSOCanon _ _ hrankM2 hBr2.symm),
    vi_bAll_step_dir x x₁ z b₂ b₁ ψ₂ ψ₁ _ _ hΓ₀ hrank2 hrankM2 hrankM1
      ⟨fun p hp => Nat.lt_of_le_of_lt (lenCtxMaxNumVar_mem hp) hz7,
       hb1_lt_z, hψ1_lt_z,
       fun γ hγ => by
         rcases List.mem_cons.mp hγ with rfl | hΓ
         · exact hz2
         · exact Nat.lt_of_le_of_lt (soListMaxNumVar_mem hΓ) hz8,
       fun _ h => absurd h List.not_mem_nil⟩
      hEq21 (viOfSOCanon _ _ hrankΨ2 hBr2) hihB (viOfSOCanon _ _ hrankM1 hBr1.symm)⟩

private def vi_extRename_bEx_case {i n : Nat}
    (ihRen : ∀ (W U : Nat) (lenT : NumTerm) (L : List (Nat × NumTerm)) (Γ₀ : List SOFormula),
      AllSigmaOrPiB (max 1 i) Γ₀ = true →
      ViProof i L Γ₀ [.s0 (.eq (.len U) lenT)] →
      ∀ φ : SOFormula, φ.soQDepth ≤ n → IsSigmaOrPiB (max 1 i) φ = true →
        φ.boundsGe 0 (max W U + 1) →
        ViProof i L (φ.substStr W (extStrDef U lenT) :: Γ₀) [φ.renameStr W U] ×
        ViProof i L (φ.renameStr W U :: Γ₀) [φ.substStr W (extStrDef U lenT)])
    (W U : Nat) (lenT : NumTerm) (L : List (Nat × NumTerm)) (Γ₀ : List SOFormula)
    (hΓ₀ : AllSigmaOrPiB (max 1 i) Γ₀ = true)
    (hEq : ViProof i L Γ₀ [.s0 (.eq (.len U) lenT)])
    (x : Nat) (b : NumTerm) (ψ : SOFormula)
    (hqd : (SOFormula.bEx x b ψ).soQDepth ≤ n + 1)
    (hrank : IsSigmaOrPiB (max 1 i) (SOFormula.bEx x b ψ) = true)
    (hbv : (SOFormula.bEx x b ψ).boundsGe 0 (max W U + 1)) :
    ViProof i L ((SOFormula.bEx x b ψ).substStr W (extStrDef U lenT) :: Γ₀)
      [(SOFormula.bEx x b ψ).renameStr W U] ×
    ViProof i L ((SOFormula.bEx x b ψ).renameStr W U :: Γ₀)
      [(SOFormula.bEx x b ψ).substStr W (extStrDef U lenT)] := by
  have hψ := isSigmaOrPiB_bEx_elim hrank
  let F := extStrDef U lenT
  let x₁ := max (SOFormula.bEx x b ψ).maxNumVar F.maxVar + 1
  let nS₁ := max (SOFormula.bEx x b ψ).maxStrVar (max W (strDefMaxStrVar F)) + 1
  let ψ₁' := (ψ.freshen (updateEnv id x x₁) id (x₁ + 1) nS₁).1
  let b₁ := b.substStrLen W F.lenTerm
  let ψ₁ := ψ₁'.substStrRaw W F
  let b₂ := numTermRenameStr W U b
  let ψ₂ := ψ.renameStr W U
  have hφ1 : (SOFormula.bEx x b ψ).substStr W F = .bEx x₁ b₁ ψ₁ := by
    dsimp only [SOFormula.substStr, SOFormula.freshen, SOFormula.substStrRaw]
    rw [numTermMapStr_id, numTerm_mapVar_id]; try rfl
  have hφ2 : (SOFormula.bEx x b ψ).renameStr W U = .bEx x b₂ ψ₂ := rfl
  let z := max8 (SOFormula.bEx x₁ b₁ ψ₁).maxNumVar (SOFormula.bEx x b₂ ψ₂).maxNumVar
    ψ₁'.maxNumVar ψ.maxNumVar F.maxVar x (lenCtxMaxNumVar L) (soListMaxNumVar Γ₀) + 1
  have hz1 : (SOFormula.bEx x₁ b₁ ψ₁).maxNumVar < z := max8_lt1
  have hz2 : (SOFormula.bEx x b₂ ψ₂).maxNumVar < z := max8_lt2
  have hz3 : ψ₁'.maxNumVar < z := max8_lt3
  have hz4 : ψ.maxNumVar < z := max8_lt4
  have hz5 : F.maxVar < z := max8_lt5
  have hz6 : x < z := max8_lt6
  have hz7 : lenCtxMaxNumVar L < z := max8_lt7
  have hz8 : soListMaxNumVar Γ₀ < z := max8_lt8
  have hx1_lt_z : x₁ < z := Nat.lt_of_le_of_lt (Nat.le_max_left x₁ _) hz1
  have hb1_lt_z : b₁.maxVar < z :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right x₁ _)) hz1
  have hb2_lt_z : b₂.maxVar < z :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right x _)) hz2
  have hψ1_lt_z : ψ₁.maxNumVar < z :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right x₁ _)) hz1
  have hψ2_lt_z : ψ₂.maxNumVar < z :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right x _)) hz2
  have hEq12 : ViProof i L Γ₀ [.s0 (.eq b₁ b₂)] := vi_extLen_numRename_eq W U lenT b hEq
  have hEq21 : ViProof i L Γ₀ [.s0 (.eq b₂ b₁)] :=
    viCut1 _ (by simp [IsSigmaOrPiB]) hEq12 (viStructL (by viMem) (vi_eq_symm b₁ b₂))
  have hBr1 : toSOCanonSO (fun _ => none) (fun _ => none) (ψ₁.substNum x₁ (.var z)) =
      toSOCanonSO (fun _ => none) (fun _ => none) ((ψ.substNum x (.var z)).substStr W F) :=
    toSOCanonSO_bQuant_inst_substStr_aux W F x x₁ nS₁ z ψ
      lt_max2_2 hz5 (Nat.lt_succ_of_lt hx1_lt_z)
      (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right x _)) lt_max2_1)
      lt_max2_2 (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) lt_max2_1) hz3
  have hBr2 : toSOCanonSO (fun _ => none) (fun _ => none) (ψ₂.substNum x (.var z)) =
      toSOCanonSO (fun _ => none) (fun _ => none) ((ψ.substNum x (.var z)).renameStr W U) :=
    toSOCanonSO_bQuant_inst_renameStr_aux W U x z ψ (Nat.lt_succ_of_lt hz6) hz4 hbv.2
  have hrank1 : IsSigmaOrPiB (max 1 i) (.bEx x₁ b₁ ψ₁) = true := by rw [← hφ1]; simpa using hrank
  have hrank2 : IsSigmaOrPiB (max 1 i) (.bEx x b₂ ψ₂) = true := by rw [← hφ2]; simpa using hrank
  have hrankM1 : IsSigmaOrPiB (max 1 i) ((ψ.substNum x (.var z)).substStr W F) = true := by
    simp [hψ]
  have hrankM2 : IsSigmaOrPiB (max 1 i) ((ψ.substNum x (.var z)).renameStr W U) = true := by
    simp [hψ]
  have hrankΨ1 : IsSigmaOrPiB (max 1 i) (ψ₁.substNum x₁ (.var z)) = true := by
    rw [isSigmaOrPiB_eq_of_toSOCanonSO hBr1 (max 1 i)]; exact hrankM1
  have hrankΨ2 : IsSigmaOrPiB (max 1 i) (ψ₂.substNum x (.var z)) = true := by
    rw [isSigmaOrPiB_eq_of_toSOCanonSO hBr2 (max 1 i)]; exact hrankM2
  have hihF := (ihRen W U lenT L (.s0 (.lt (.var z) b₁) :: Γ₀) (allSigmaOrPiB_s0 _ hΓ₀)
    (.weakL _ hEq) (ψ.substNum x (.var z))
    (by rw [soQDepth_substNum]; simp only [SOFormula.soQDepth] at hqd; omega)
    (by simp [hψ]) (soBoundsGe0_substNum x (.var z) (max W U + 1) ψ hbv.2)).1
  have hihB := (ihRen W U lenT L (.s0 (.lt (.var z) b₂) :: Γ₀) (allSigmaOrPiB_s0 _ hΓ₀)
    (.weakL _ hEq) (ψ.substNum x (.var z))
    (by rw [soQDepth_substNum]; simp only [SOFormula.soQDepth] at hqd; omega)
    (by simp [hψ]) (soBoundsGe0_substNum x (.var z) (max W U + 1) ψ hbv.2)).2
  rw [hφ1, hφ2]
  exact ⟨vi_bEx_step_dir x₁ x z b₁ b₂ ψ₁ ψ₂ _ _ hΓ₀ hrank2 hrankM1 hrankM2
      ⟨fun p hp => Nat.lt_of_le_of_lt (lenCtxMaxNumVar_mem hp) hz7,
       hb1_lt_z, hψ1_lt_z,
       fun γ hγ => Nat.lt_of_le_of_lt (soListMaxNumVar_mem hγ) hz8,
       fun δ hδ => by rcases List.mem_singleton.mp hδ with rfl; exact hz2⟩
      hEq12 (viOfSOCanon _ _ hrankΨ1 hBr1) hihF (viOfSOCanon _ _ hrankM2 hBr2.symm),
    vi_bEx_step_dir x x₁ z b₂ b₁ ψ₂ ψ₁ _ _ hΓ₀ hrank1 hrankM2 hrankM1
      ⟨fun p hp => Nat.lt_of_le_of_lt (lenCtxMaxNumVar_mem hp) hz7,
       hb2_lt_z, hψ2_lt_z,
       fun γ hγ => Nat.lt_of_le_of_lt (soListMaxNumVar_mem hγ) hz8,
       fun δ hδ => by rcases List.mem_singleton.mp hδ with rfl; exact hz1⟩
      hEq21 (viOfSOCanon _ _ hrankΨ2 hBr2) hihB (viOfSOCanon _ _ hrankM1 hBr1.symm)⟩

private def vi_extRename_exStr_case {i n : Nat}
    (ihRen : ∀ (W U : Nat) (lenT : NumTerm) (L : List (Nat × NumTerm)) (Γ₀ : List SOFormula),
      AllSigmaOrPiB (max 1 i) Γ₀ = true →
      ViProof i L Γ₀ [.s0 (.eq (.len U) lenT)] →
      ∀ φ : SOFormula, φ.soQDepth ≤ n → IsSigmaOrPiB (max 1 i) φ = true →
        φ.boundsGe 0 (max W U + 1) →
        ViProof i L (φ.substStr W (extStrDef U lenT) :: Γ₀) [φ.renameStr W U] ×
        ViProof i L (φ.renameStr W U :: Γ₀) [φ.substStr W (extStrDef U lenT)])
    (W U : Nat) (lenT : NumTerm) (L : List (Nat × NumTerm)) (Γ₀ : List SOFormula)
    (hΓ₀ : AllSigmaOrPiB (max 1 i) Γ₀ = true)
    (hEq : ViProof i L Γ₀ [.s0 (.eq (.len U) lenT)])
    (V : Nat) (t : NumTerm) (ψ : SOFormula)
    (hqd : (SOFormula.exStr V t ψ).soQDepth ≤ n + 1)
    (hrank : IsSigmaOrPiB (max 1 i) (SOFormula.exStr V t ψ) = true)
    (hbv : (SOFormula.exStr V t ψ).boundsGe 0 (max W U + 1)) :
    ViProof i L ((SOFormula.exStr V t ψ).substStr W (extStrDef U lenT) :: Γ₀)
      [(SOFormula.exStr V t ψ).renameStr W U] ×
    ViProof i L ((SOFormula.exStr V t ψ).renameStr W U :: Γ₀)
      [(SOFormula.exStr V t ψ).substStr W (extStrDef U lenT)] := by
  have hψ := isSigmaOrPiB_exStr_elim hrank
  have hVW : V ≠ W := by have := hbv.1; omega
  have hVU : V ≠ U := by have := hbv.1; omega
  let F := extStrDef U lenT
  let nN₁ := max (SOFormula.exStr V t ψ).maxNumVar F.maxVar + 1
  let V₁ := max (SOFormula.exStr V t ψ).maxStrVar (max W (strDefMaxStrVar F)) + 1
  let ψ₁' := (ψ.freshen id (updateEnv id V V₁) nN₁ (V₁ + 1)).1
  let t₁ := t.substStrLen W F.lenTerm
  let ψ₁ := ψ₁'.substStrRaw W F
  let t₂ := numTermRenameStr W U t
  let ψ₂ := ψ.renameStr W U
  have hφ1 : (SOFormula.exStr V t ψ).substStr W F = .exStr V₁ t₁ ψ₁ := by
    dsimp only [SOFormula.substStr, SOFormula.freshen, SOFormula.substStrRaw]
    rw [numTermMapStr_id, numTerm_mapVar_id]
    split_ifs with h
    · exact absurd h (Nat.ne_of_gt lt_max3_2)
    · rfl
  have hφ2 : (SOFormula.exStr V t ψ).renameStr W U = .exStr V t₂ ψ₂ := by
    dsimp only [SOFormula.renameStr]; simp only [hVW, ↓reduceIte]; rfl
  let Z := max10 (SOFormula.exStr V₁ t₁ ψ₁).maxStrVar (SOFormula.exStr V t₂ ψ₂).maxStrVar
    ψ₁'.maxStrVar ψ.maxStrVar ψ₁.maxStrVar ψ₂.maxStrVar V₁ (max W U)
    (lenCtxMaxStrVar L) (soListMaxStrVar Γ₀) + 1
  have hZ1 : (SOFormula.exStr V₁ t₁ ψ₁).maxStrVar < Z := max10_lt1
  have hZ2 : (SOFormula.exStr V t₂ ψ₂).maxStrVar < Z := max10_lt2
  have hZ3 : ψ₁'.maxStrVar < Z := max10_lt3
  have hZ4 : ψ.maxStrVar < Z := max10_lt4
  have hZ5 : ψ₁.maxStrVar < Z := max10_lt5
  have hZ6 : ψ₂.maxStrVar < Z := max10_lt6
  have hZ7 : V₁ < Z := max10_lt7
  have hWZ : W < Z := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) max10_lt8
  have hUZ : U < Z := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) max10_lt8
  have hZ9 : lenCtxMaxStrVar L < Z := max10_lt9
  have hZ10 : soListMaxStrVar Γ₀ < Z := max10_lt10
  have ht1Z : numTermMaxStrVar t₁ < Z :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right V₁ _)) hZ1
  have ht2Z : numTermMaxStrVar t₂ < Z :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right V _)) hZ2
  have hψV₁ : ψ.maxStrVar < V₁ :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right V _)) lt_max2_1
  let χ₁ := (ψ₁.freshen id id (ψ₁.maxNumVar + 1) (max ψ₁.maxStrVar (max V₁ Z) + 1)).1
  let χ₂ := (ψ₂.freshen id id (ψ₂.maxNumVar + 1) (max ψ₂.maxStrVar (max V Z) + 1)).1
  have hComm : (ψ.renameStr V Z).renameStr W U = ψ₂.renameStr V Z :=
    soRenameStr_comm W U V Z hVW.symm (Nat.ne_of_lt hWZ) hVU.symm (Nat.ne_of_lt hUZ) ψ
  have hBr1 : toSOCanonSO (fun _ => none) (fun _ => none) (ψ₁.renameStr V₁ Z) =
      toSOCanonSO (fun _ => none) (fun _ => none) ((ψ.renameStr V Z).substStr W F) :=
    toSOCanonSO_exAllStr_substStr_open_aux W F V V₁ nN₁ Z ψ
      lt_max2_2 (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) lt_max2_1)
      lt_max2_2 hψV₁ hZ7 hZ4 hZ3
  have hX1Can : toSOCanonSO (fun _ => none) (fun _ => none) ψ₁ =
      toSOCanonSO (fun _ => none) (fun _ => none) χ₁ :=
    (toSOCanonSO_freshen ψ₁ id id _ _ (fun _ => none) (fun _ => none)
      (fun _ => none) (fun _ => none) (fun _ h => Nat.lt_succ_of_le h)
      (fun _ _ => ⟨rfl, fun _ => rfl⟩) (fun _ _ h => by cases h)
      (fun _ h => Nat.lt_succ_of_le (Nat.le_trans h (Nat.le_max_left _ _)))
      (fun _ _ => ⟨rfl, fun _ => rfl⟩) (fun _ _ h => by cases h)).symm
  have hX2Can : toSOCanonSO (fun _ => none) (fun _ => none) ψ₂ =
      toSOCanonSO (fun _ => none) (fun _ => none) χ₂ :=
    (toSOCanonSO_freshen ψ₂ id id _ _ (fun _ => none) (fun _ => none)
      (fun _ => none) (fun _ => none) (fun _ h => Nat.lt_succ_of_le h)
      (fun _ _ => ⟨rfl, fun _ => rfl⟩) (fun _ _ h => by cases h)
      (fun _ h => Nat.lt_succ_of_le (Nat.le_trans h (Nat.le_max_left _ _)))
      (fun _ _ => ⟨rfl, fun _ => rfl⟩) (fun _ _ h => by cases h)).symm
  have hX1Ren : toSOCanonSO (fun _ => none) (fun _ => none) (ψ₁.renameStr V₁ Z) =
      toSOCanonSO (fun _ => none) (fun _ => none) (χ₁.renameStr V₁ Z) :=
    toSOCanonSO_renameStr_open_freshen V₁ Z ψ₁ _ _ (Nat.lt_succ_self _)
      (Nat.lt_succ_self _)
      (Or.inr (SOFormula.hasBoundStrVar_false_of_hasStrVar_false ψ₁
        (SOFormula.hasStrVar_of_gt ψ₁ hZ5)))
  have hX2Ren : toSOCanonSO (fun _ => none) (fun _ => none) (ψ₂.renameStr V Z) =
      toSOCanonSO (fun _ => none) (fun _ => none) (χ₂.renameStr V Z) :=
    toSOCanonSO_renameStr_open_freshen V Z ψ₂ _ _ (Nat.lt_succ_self _)
      (Nat.lt_succ_self _)
      (Or.inr (SOFormula.hasBoundStrVar_false_of_hasStrVar_false ψ₂
        (SOFormula.hasStrVar_of_gt ψ₂ hZ6)))
  have hX1Sub : toSOCanonSO (fun _ => none) (fun _ => none) (χ₁.substStr V₁ (extStrDef Z t₁)) =
      toSOCanonSO (fun _ => none) (fun _ => none) (ψ₁.substStr V₁ (extStrDef Z t₁)) :=
    toSOCanonSO_substStr_congr V₁ (extStrDef Z t₁) _ _ hX1Can.symm
  have hX2Sub : toSOCanonSO (fun _ => none) (fun _ => none) (χ₂.substStr V (extStrDef Z t₂)) =
      toSOCanonSO (fun _ => none) (fun _ => none) (ψ₂.substStr V (extStrDef Z t₂)) :=
    toSOCanonSO_substStr_congr V (extStrDef Z t₂) _ _ hX2Can.symm
  have hrankM1 : IsSigmaOrPiB (max 1 i) ((ψ.renameStr V Z).substStr W F) = true := by
    simp [hψ]
  have hrankM2 : IsSigmaOrPiB (max 1 i) ((ψ.renameStr V Z).renameStr W U) = true := by
    simp [hψ]
  have hrankΨ1 : IsSigmaOrPiB (max 1 i) (ψ₁.renameStr V₁ Z) = true := by
    rw [isSigmaOrPiB_eq_of_toSOCanonSO hBr1 (max 1 i)]; exact hrankM1
  have hrankΨ2 : IsSigmaOrPiB (max 1 i) (ψ₂.renameStr V Z) = true := by
    rw [← hComm]; exact hrankM2
  have hrankX1R : IsSigmaOrPiB (max 1 i) (χ₁.renameStr V₁ Z) = true := by
    rw [isSigmaOrPiB_eq_of_toSOCanonSO hX1Ren.symm (max 1 i)]; exact hrankΨ1
  have hrankX2R : IsSigmaOrPiB (max 1 i) (χ₂.renameStr V Z) = true := by
    rw [isSigmaOrPiB_eq_of_toSOCanonSO hX2Ren.symm (max 1 i)]; exact hrankΨ2
  have hrankX1 : IsSigmaOrPiB (max 1 i) χ₁ = true := by simpa using hrankX1R
  have hrankX2 : IsSigmaOrPiB (max 1 i) χ₂ = true := by simpa using hrankX2R
  have hrankX1S : IsSigmaOrPiB (max 1 i) (χ₁.substStr V₁ (extStrDef Z t₁)) = true := by
    simpa using hrankX1
  have hrankX2S : IsSigmaOrPiB (max 1 i) (χ₂.substStr V (extStrDef Z t₂)) = true := by
    simpa using hrankX2
  have hEqZ12 : ViProof i ((Z, t₁) :: L) Γ₀ [.s0 (.eq (.len Z) t₂)] :=
    viCut1 _ (by simp [IsSigmaOrPiB]) (.lenAx Z t₁ List.mem_cons_self)
      (viCut1 _ (by simp [IsSigmaOrPiB])
        (viStructL (by viMem) (vi_extLen_numRename_eq W U lenT t (.weakLen (Z, t₁) hEq)))
        (viStructL (by viMem) (vi_eq_trans (.len Z) t₁ t₂)))
  have hLen21B : ViProof i ((Z, t₂) :: L) Γ₀ [.s0 (.eq t₂ t₁)] :=
    viCut1 _ (by simp [IsSigmaOrPiB]) (vi_extLen_numRename_eq W U lenT t (.weakLen (Z, t₂) hEq))
      (viStructL (by viMem) (vi_eq_symm t₁ t₂))
  have hEqZ21 : ViProof i ((Z, t₂) :: L) Γ₀ [.s0 (.eq (.len Z) t₁)] :=
    viCut1 _ (by simp [IsSigmaOrPiB]) (.lenAx Z t₂ List.mem_cons_self)
      (viCut1 _ (by simp [IsSigmaOrPiB]) (viStructL (by viMem) hLen21B)
        (viStructL (by viMem) (vi_eq_trans (.len Z) t₂ t₁)))
  have hihF := (ihRen W U lenT ((Z, t₁) :: L) Γ₀ hΓ₀ (.weakLen (Z, t₁) hEq) (ψ.renameStr V Z)
    (by rw [soQDepth_renameStr]; simp only [SOFormula.soQDepth] at hqd; omega)
    (by simp [hψ]) (soBoundsGe_renameStr V Z 0 (max W U + 1) ψ hbv.2)).1
  have hihB := (ihRen W U lenT ((Z, t₂) :: L) Γ₀ hΓ₀ (.weakLen (Z, t₂) hEq) (ψ.renameStr V Z)
    (by rw [soQDepth_renameStr]; simp only [SOFormula.soQDepth] at hqd; omega)
    (by simp [hψ]) (soBoundsGe_renameStr V Z 0 (max W U + 1) ψ hbv.2)).2
  have hRen2 := (ihRen V Z t₂ ((Z, t₁) :: L) Γ₀ hΓ₀ hEqZ12 χ₂
    (by dsimp [χ₂, ψ₂]; rw [soQDepth_freshen, soQDepth_renameStr];
        simp only [SOFormula.soQDepth] at hqd; omega)
    hrankX2 (soBoundsGe_mono (Nat.zero_le _) (Nat.succ_le_succ (Nat.le_max_right _ _)) _
      (soFreshen_boundsGe ψ₂ id id _ _))).2
  have hRen1 := (ihRen V₁ Z t₁ ((Z, t₂) :: L) Γ₀ hΓ₀ hEqZ21 χ₁
    (by dsimp [χ₁, ψ₁, ψ₁']; rw [soQDepth_freshen, soQDepth_substStrRaw, soQDepth_freshen];
        simp only [SOFormula.soQDepth] at hqd; omega)
    hrankX1 (soBoundsGe_mono (Nat.zero_le _) (Nat.succ_le_succ (Nat.le_max_right _ _)) _
      (soFreshen_boundsGe ψ₁ id id _ _))).2
  rw [hφ1, hφ2]
  exact ⟨vi_exStr_step_dir V₁ V Z t₁ t₂ ψ₁ ψ₂ _ _ χ₂ hrankM1 hrankM2 hrankX2R hrankX2S
      (lenCtx_fresh_of_gt hZ9)
      (numTerm_hasStrVar_of_gt t₁ ht1Z)
      (soList_fresh_of_gt hZ10)
      (SOFormula.hasFreeStrVar_false_of_hasStrVar_false _ (SOFormula.hasStrVar_of_gt _ hZ2))
      (Or.inr (SOFormula.hasStrVar_of_gt ψ₁ hZ5))
      (viOfSOCanon _ _ hrankΨ1 hBr1) hihF
      (by rw [hComm]; exact viOfSOCanon _ _ hrankΨ2 hX2Ren)
      hRen2 (viOfSOCanon _ _ hrankX2S hX2Sub),
    vi_exStr_step_dir V V₁ Z t₂ t₁ ψ₂ ψ₁ _ _ χ₁ hrankM2 hrankM1 hrankX1R hrankX1S
      (lenCtx_fresh_of_gt hZ9)
      (numTerm_hasStrVar_of_gt t₂ ht2Z)
      (soList_fresh_of_gt hZ10)
      (SOFormula.hasFreeStrVar_false_of_hasStrVar_false _ (SOFormula.hasStrVar_of_gt _ hZ1))
      (Or.inr (SOFormula.hasStrVar_of_gt ψ₂ hZ6))
      (by rw [← hComm]; exact .ax _) hihB (viOfSOCanon _ _ hrankM1 (hBr1.symm.trans hX1Ren))
      hRen1 (viOfSOCanon _ _ hrankX1S hX1Sub)⟩

private def vi_extRename_allStr_case {i n : Nat}
    (ihRen : ∀ (W U : Nat) (lenT : NumTerm) (L : List (Nat × NumTerm)) (Γ₀ : List SOFormula),
      AllSigmaOrPiB (max 1 i) Γ₀ = true →
      ViProof i L Γ₀ [.s0 (.eq (.len U) lenT)] →
      ∀ φ : SOFormula, φ.soQDepth ≤ n → IsSigmaOrPiB (max 1 i) φ = true →
        φ.boundsGe 0 (max W U + 1) →
        ViProof i L (φ.substStr W (extStrDef U lenT) :: Γ₀) [φ.renameStr W U] ×
        ViProof i L (φ.renameStr W U :: Γ₀) [φ.substStr W (extStrDef U lenT)])
    (W U : Nat) (lenT : NumTerm) (L : List (Nat × NumTerm)) (Γ₀ : List SOFormula)
    (hΓ₀ : AllSigmaOrPiB (max 1 i) Γ₀ = true)
    (hEq : ViProof i L Γ₀ [.s0 (.eq (.len U) lenT)])
    (V : Nat) (t : NumTerm) (ψ : SOFormula)
    (hqd : (SOFormula.allStr V t ψ).soQDepth ≤ n + 1)
    (hrank : IsSigmaOrPiB (max 1 i) (SOFormula.allStr V t ψ) = true)
    (hbv : (SOFormula.allStr V t ψ).boundsGe 0 (max W U + 1)) :
    ViProof i L ((SOFormula.allStr V t ψ).substStr W (extStrDef U lenT) :: Γ₀)
      [(SOFormula.allStr V t ψ).renameStr W U] ×
    ViProof i L ((SOFormula.allStr V t ψ).renameStr W U :: Γ₀)
      [(SOFormula.allStr V t ψ).substStr W (extStrDef U lenT)] := by
  have hψ := isSigmaOrPiB_allStr_elim hrank
  have hVW : V ≠ W := by have := hbv.1; omega
  have hVU : V ≠ U := by have := hbv.1; omega
  let F := extStrDef U lenT
  let nN₁ := max (SOFormula.allStr V t ψ).maxNumVar F.maxVar + 1
  let V₁ := max (SOFormula.allStr V t ψ).maxStrVar (max W (strDefMaxStrVar F)) + 1
  let ψ₁' := (ψ.freshen id (updateEnv id V V₁) nN₁ (V₁ + 1)).1
  let t₁ := t.substStrLen W F.lenTerm
  let ψ₁ := ψ₁'.substStrRaw W F
  let t₂ := numTermRenameStr W U t
  let ψ₂ := ψ.renameStr W U
  have hφ1 : (SOFormula.allStr V t ψ).substStr W F = .allStr V₁ t₁ ψ₁ := by
    dsimp only [SOFormula.substStr, SOFormula.freshen, SOFormula.substStrRaw]
    rw [numTermMapStr_id, numTerm_mapVar_id]
    split_ifs with h
    · exact absurd h (Nat.ne_of_gt lt_max3_2)
    · rfl
  have hφ2 : (SOFormula.allStr V t ψ).renameStr W U = .allStr V t₂ ψ₂ := by
    dsimp only [SOFormula.renameStr]; simp only [hVW, ↓reduceIte]; rfl
  let Z := max10 (SOFormula.allStr V₁ t₁ ψ₁).maxStrVar (SOFormula.allStr V t₂ ψ₂).maxStrVar
    ψ₁'.maxStrVar ψ.maxStrVar ψ₁.maxStrVar ψ₂.maxStrVar V₁ (max W U)
    (lenCtxMaxStrVar L) (soListMaxStrVar Γ₀) + 1
  have hZ1 : (SOFormula.allStr V₁ t₁ ψ₁).maxStrVar < Z := max10_lt1
  have hZ2 : (SOFormula.allStr V t₂ ψ₂).maxStrVar < Z := max10_lt2
  have hZ3 : ψ₁'.maxStrVar < Z := max10_lt3
  have hZ4 : ψ.maxStrVar < Z := max10_lt4
  have hZ5 : ψ₁.maxStrVar < Z := max10_lt5
  have hZ6 : ψ₂.maxStrVar < Z := max10_lt6
  have hZ7 : V₁ < Z := max10_lt7
  have hWZ : W < Z := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) max10_lt8
  have hUZ : U < Z := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) max10_lt8
  have hZ9 : lenCtxMaxStrVar L < Z := max10_lt9
  have hZ10 : soListMaxStrVar Γ₀ < Z := max10_lt10
  have ht1Z : numTermMaxStrVar t₁ < Z :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right V₁ _)) hZ1
  have ht2Z : numTermMaxStrVar t₂ < Z :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right V _)) hZ2
  have hψV₁ : ψ.maxStrVar < V₁ :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right V _)) lt_max2_1
  let χ₁ := (ψ₁.freshen id id (ψ₁.maxNumVar + 1) (max ψ₁.maxStrVar (max V₁ Z) + 1)).1
  let χ₂ := (ψ₂.freshen id id (ψ₂.maxNumVar + 1) (max ψ₂.maxStrVar (max V Z) + 1)).1
  have hComm : (ψ.renameStr V Z).renameStr W U = ψ₂.renameStr V Z :=
    soRenameStr_comm W U V Z hVW.symm (Nat.ne_of_lt hWZ) hVU.symm (Nat.ne_of_lt hUZ) ψ
  have hBr1 : toSOCanonSO (fun _ => none) (fun _ => none) (ψ₁.renameStr V₁ Z) =
      toSOCanonSO (fun _ => none) (fun _ => none) ((ψ.renameStr V Z).substStr W F) :=
    toSOCanonSO_exAllStr_substStr_open_aux W F V V₁ nN₁ Z ψ
      lt_max2_2 (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) lt_max2_1)
      lt_max2_2 hψV₁ hZ7 hZ4 hZ3
  have hX1Can : toSOCanonSO (fun _ => none) (fun _ => none) ψ₁ =
      toSOCanonSO (fun _ => none) (fun _ => none) χ₁ :=
    (toSOCanonSO_freshen ψ₁ id id _ _ (fun _ => none) (fun _ => none)
      (fun _ => none) (fun _ => none) (fun _ h => Nat.lt_succ_of_le h)
      (fun _ _ => ⟨rfl, fun _ => rfl⟩) (fun _ _ h => by cases h)
      (fun _ h => Nat.lt_succ_of_le (Nat.le_trans h (Nat.le_max_left _ _)))
      (fun _ _ => ⟨rfl, fun _ => rfl⟩) (fun _ _ h => by cases h)).symm
  have hX2Can : toSOCanonSO (fun _ => none) (fun _ => none) ψ₂ =
      toSOCanonSO (fun _ => none) (fun _ => none) χ₂ :=
    (toSOCanonSO_freshen ψ₂ id id _ _ (fun _ => none) (fun _ => none)
      (fun _ => none) (fun _ => none) (fun _ h => Nat.lt_succ_of_le h)
      (fun _ _ => ⟨rfl, fun _ => rfl⟩) (fun _ _ h => by cases h)
      (fun _ h => Nat.lt_succ_of_le (Nat.le_trans h (Nat.le_max_left _ _)))
      (fun _ _ => ⟨rfl, fun _ => rfl⟩) (fun _ _ h => by cases h)).symm
  have hX1Ren : toSOCanonSO (fun _ => none) (fun _ => none) (χ₁.renameStr V₁ Z) =
      toSOCanonSO (fun _ => none) (fun _ => none) (ψ₁.renameStr V₁ Z) :=
    (toSOCanonSO_renameStr_open_freshen V₁ Z ψ₁ _ _ (Nat.lt_succ_self _)
      (Nat.lt_succ_self _)
      (Or.inr (SOFormula.hasBoundStrVar_false_of_hasStrVar_false ψ₁
        (SOFormula.hasStrVar_of_gt ψ₁ hZ5)))).symm
  have hX2Ren : toSOCanonSO (fun _ => none) (fun _ => none) (χ₂.renameStr V Z) =
      toSOCanonSO (fun _ => none) (fun _ => none) (ψ₂.renameStr V Z) :=
    (toSOCanonSO_renameStr_open_freshen V Z ψ₂ _ _ (Nat.lt_succ_self _)
      (Nat.lt_succ_self _)
      (Or.inr (SOFormula.hasBoundStrVar_false_of_hasStrVar_false ψ₂
        (SOFormula.hasStrVar_of_gt ψ₂ hZ6)))).symm
  have hX1Sub : toSOCanonSO (fun _ => none) (fun _ => none) (ψ₁.substStr V₁ (extStrDef Z t₁)) =
      toSOCanonSO (fun _ => none) (fun _ => none) (χ₁.substStr V₁ (extStrDef Z t₁)) :=
    toSOCanonSO_substStr_congr V₁ (extStrDef Z t₁) _ _ hX1Can
  have hX2Sub : toSOCanonSO (fun _ => none) (fun _ => none) (ψ₂.substStr V (extStrDef Z t₂)) =
      toSOCanonSO (fun _ => none) (fun _ => none) (χ₂.substStr V (extStrDef Z t₂)) :=
    toSOCanonSO_substStr_congr V (extStrDef Z t₂) _ _ hX2Can
  have hrankM1 : IsSigmaOrPiB (max 1 i) ((ψ.renameStr V Z).substStr W F) = true := by
    simp [hψ]
  have hrankM2 : IsSigmaOrPiB (max 1 i) ((ψ.renameStr V Z).renameStr W U) = true := by
    simp [hψ]
  have hrankΨ1 : IsSigmaOrPiB (max 1 i) (ψ₁.renameStr V₁ Z) = true := by
    rw [isSigmaOrPiB_eq_of_toSOCanonSO hBr1 (max 1 i)]; exact hrankM1
  have hrankΨ2 : IsSigmaOrPiB (max 1 i) (ψ₂.renameStr V Z) = true := by
    rw [← hComm]; exact hrankM2
  have hrankX1R : IsSigmaOrPiB (max 1 i) (χ₁.renameStr V₁ Z) = true := by
    rw [isSigmaOrPiB_eq_of_toSOCanonSO hX1Ren (max 1 i)]; exact hrankΨ1
  have hrankX2R : IsSigmaOrPiB (max 1 i) (χ₂.renameStr V Z) = true := by
    rw [isSigmaOrPiB_eq_of_toSOCanonSO hX2Ren (max 1 i)]; exact hrankΨ2
  have hrankX1 : IsSigmaOrPiB (max 1 i) χ₁ = true := by simpa using hrankX1R
  have hrankX2 : IsSigmaOrPiB (max 1 i) χ₂ = true := by simpa using hrankX2R
  have hrankX1S : IsSigmaOrPiB (max 1 i) (χ₁.substStr V₁ (extStrDef Z t₁)) = true := by
    simpa using hrankX1
  have hrankX2S : IsSigmaOrPiB (max 1 i) (χ₂.substStr V (extStrDef Z t₂)) = true := by
    simpa using hrankX2
  have hrankΨ1S : IsSigmaOrPiB (max 1 i) (ψ₁.substStr V₁ (extStrDef Z t₁)) = true := by
    rw [isSigmaOrPiB_eq_of_toSOCanonSO hX1Sub (max 1 i)]; exact hrankX1S
  have hrankΨ2S : IsSigmaOrPiB (max 1 i) (ψ₂.substStr V (extStrDef Z t₂)) = true := by
    rw [isSigmaOrPiB_eq_of_toSOCanonSO hX2Sub (max 1 i)]; exact hrankX2S
  have hLen21F : ViProof i ((Z, t₂) :: L) Γ₀ [.s0 (.eq t₂ t₁)] :=
    viCut1 _ (by simp [IsSigmaOrPiB]) (vi_extLen_numRename_eq W U lenT t (.weakLen (Z, t₂) hEq))
      (viStructL (by viMem) (vi_eq_symm t₁ t₂))
  have hEqZ21 : ViProof i ((Z, t₂) :: L) Γ₀ [.s0 (.eq (.len Z) t₁)] :=
    viCut1 _ (by simp [IsSigmaOrPiB]) (.lenAx Z t₂ List.mem_cons_self)
      (viCut1 _ (by simp [IsSigmaOrPiB]) (viStructL (by viMem) hLen21F)
        (viStructL (by viMem) (vi_eq_trans (.len Z) t₂ t₁)))
  have hEqZ12 : ViProof i ((Z, t₁) :: L) Γ₀ [.s0 (.eq (.len Z) t₂)] :=
    viCut1 _ (by simp [IsSigmaOrPiB]) (.lenAx Z t₁ List.mem_cons_self)
      (viCut1 _ (by simp [IsSigmaOrPiB])
        (viStructL (by viMem) (vi_extLen_numRename_eq W U lenT t (.weakLen (Z, t₁) hEq)))
        (viStructL (by viMem) (vi_eq_trans (.len Z) t₁ t₂)))
  have hihF := (ihRen W U lenT ((Z, t₂) :: L) Γ₀ hΓ₀ (.weakLen (Z, t₂) hEq) (ψ.renameStr V Z)
    (by rw [soQDepth_renameStr]; simp only [SOFormula.soQDepth] at hqd; omega)
    (by simp [hψ]) (soBoundsGe_renameStr V Z 0 (max W U + 1) ψ hbv.2)).1
  have hihB := (ihRen W U lenT ((Z, t₁) :: L) Γ₀ hΓ₀ (.weakLen (Z, t₁) hEq) (ψ.renameStr V Z)
    (by rw [soQDepth_renameStr]; simp only [SOFormula.soQDepth] at hqd; omega)
    (by simp [hψ]) (soBoundsGe_renameStr V Z 0 (max W U + 1) ψ hbv.2)).2
  have hRen1 := (ihRen V₁ Z t₁ ((Z, t₂) :: L) Γ₀ hΓ₀ hEqZ21 χ₁
    (by dsimp [χ₁, ψ₁, ψ₁']; rw [soQDepth_freshen, soQDepth_substStrRaw, soQDepth_freshen];
        simp only [SOFormula.soQDepth] at hqd; omega)
    hrankX1 (soBoundsGe_mono (Nat.zero_le _) (Nat.succ_le_succ (Nat.le_max_right _ _)) _
      (soFreshen_boundsGe ψ₁ id id _ _))).1
  have hRen2 := (ihRen V Z t₂ ((Z, t₁) :: L) Γ₀ hΓ₀ hEqZ12 χ₂
    (by dsimp [χ₂, ψ₂]; rw [soQDepth_freshen, soQDepth_renameStr];
        simp only [SOFormula.soQDepth] at hqd; omega)
    hrankX2 (soBoundsGe_mono (Nat.zero_le _) (Nat.succ_le_succ (Nat.le_max_right _ _)) _
      (soFreshen_boundsGe ψ₂ id id _ _))).1
  rw [hφ1, hφ2]
  exact ⟨vi_allStr_step_dir V₁ V Z t₁ t₂ ψ₁ ψ₂ _ _ χ₁ hrankX1S hrankX1R hrankM1 hrankM2
      (lenCtx_fresh_of_gt hZ9)
      (numTerm_hasStrVar_of_gt t₂ ht2Z)
      (soList_fresh_of_gt hZ10)
      (SOFormula.hasFreeStrVar_false_of_hasStrVar_false _ (SOFormula.hasStrVar_of_gt _ hZ1))
      (Or.inr (SOFormula.hasStrVar_of_gt ψ₂ hZ6))
      (viOfSOCanon _ _ hrankΨ1S hX1Sub) hRen1 (viOfSOCanon _ _ hrankX1R (hX1Ren.trans hBr1))
      hihF (by rw [← hComm]; exact .ax _),
    vi_allStr_step_dir V V₁ Z t₂ t₁ ψ₂ ψ₁ _ _ χ₂ hrankX2S hrankX2R hrankM2 hrankM1
      (lenCtx_fresh_of_gt hZ9)
      (numTerm_hasStrVar_of_gt t₁ ht1Z)
      (soList_fresh_of_gt hZ10)
      (SOFormula.hasFreeStrVar_false_of_hasStrVar_false _ (SOFormula.hasStrVar_of_gt _ hZ2))
      (Or.inr (SOFormula.hasStrVar_of_gt ψ₁ hZ5))
      (viOfSOCanon _ _ hrankΨ2S hX2Sub) hRen2
      (by rw [hComm]; exact viOfSOCanon _ _ hrankX2R hX2Ren)
      hihB (viOfSOCanon _ _ hrankM1 hBr1.symm)⟩

private theorem isSigmaOrPiB_of_can {i : Nat} {A A' : SOFormula}
    (hcan : toSOCanonSO (fun _ => none) (fun _ => none) A =
      toSOCanonSO (fun _ => none) (fun _ => none) A')
    (h : IsSigmaOrPiB (max 1 i) A = true) :
    IsSigmaOrPiB (max 1 i) A' = true := by
  rw [← isSigmaOrPiB_eq_of_toSOCanonSO hcan (max 1 i)]; exact h

private def vi_extCongAndRenameAux (i : Nat) : ∀ n : Nat,
    (∀ (Y : Nat) (F₁ F₂ : SigmaB0StrDef) (L : List (Nat × NumTerm)) (Γ₀ : List SOFormula),
      AllSigmaOrPiB (max 1 i) Γ₀ = true →
      ViProof i L Γ₀ [.s0 (.eq F₁.lenTerm F₂.lenTerm)] →
      (∀ s : NumTerm, ViProof i L (.s0 (.lt s F₁.lenTerm) :: Γ₀)
        [.s0 ((F₁.bitForm.substNum F₁.bitVar s).iff (F₂.bitForm.substNum F₂.bitVar s))]) →
      ∀ φ : SOFormula, φ.soQDepth ≤ n → IsSigmaOrPiB (max 1 i) φ = true →
        ViProof i L (φ.substStr Y F₁ :: Γ₀) [φ.substStr Y F₂] ×
        ViProof i L (φ.substStr Y F₂ :: Γ₀) [φ.substStr Y F₁]) ×
    (∀ (W U : Nat) (lenT : NumTerm) (L : List (Nat × NumTerm)) (Γ₀ : List SOFormula),
      AllSigmaOrPiB (max 1 i) Γ₀ = true →
      ViProof i L Γ₀ [.s0 (.eq (.len U) lenT)] →
      ∀ φ : SOFormula, φ.soQDepth ≤ n → IsSigmaOrPiB (max 1 i) φ = true →
        φ.boundsGe 0 (max W U + 1) →
        ViProof i L (φ.substStr W (extStrDef U lenT) :: Γ₀) [φ.renameStr W U] ×
        ViProof i L (φ.renameStr W U :: Γ₀) [φ.substStr W (extStrDef U lenT)])
  | 0 =>
      ⟨fun Y F₁ F₂ L Γ₀ hΓ₀ hLen hBit φ hqd _ => by
        cases φ with
        | s0 b =>
            have hExt := vi_build_strDefExtEqForm F₁ F₂ Γ₀ hΓ₀ hLen hBit
            have hIff : ViProof i L Γ₀ [.s0 ((b.substStr Y F₁).iff (b.substStr Y F₂))] :=
              viCut1 _ (by simp [IsSigmaOrPiB]) hExt
                (viStructL (by viMem) (vi_of_strDefExtEqForm Y F₁ F₂ b))
            exact ⟨viCut1 _ (by simp [IsSigmaOrPiB]) (.weakL _ hIff)
                (viStructL (by viMem) (vi_b0_iffL₁ _ _)),
              viCut1 _ (by simp [IsSigmaOrPiB]) (.weakL _ hIff)
                (viStructL (by viMem) (vi_b0_iffL₂ _ _))⟩
        | neg _ | and _ _ | or _ _ | imp _ _ | bAll _ _ _ | bEx _ _ _
        | exStr _ _ _ | allStr _ _ _ => simp only [SOFormula.soQDepth] at hqd; omega,
       fun W U lenT L Γ₀ _ hEq φ hqd _ _ => by
        cases φ with
        | s0 b =>
            have hIff : ViProof i L Γ₀
                [.s0 ((b.substStr W (extStrDef U lenT)).iff (sigmaB0RenameStr W U b))] :=
              viCut1 _ (by simp [IsSigmaOrPiB]) hEq
                (viStructL (by viMem) (vi_extStrDef_iff_renameStr W U lenT b))
            exact ⟨viCut1 _ (by simp [IsSigmaOrPiB]) (.weakL _ hIff)
                (viStructL (by viMem) (vi_b0_iffL₁ _ _)),
              viCut1 _ (by simp [IsSigmaOrPiB]) (.weakL _ hIff)
                (viStructL (by viMem) (vi_b0_iffL₂ _ _))⟩
        | neg _ | and _ _ | or _ _ | imp _ _ | bAll _ _ _ | bEx _ _ _
        | exStr _ _ _ | allStr _ _ _ => simp only [SOFormula.soQDepth] at hqd; omega⟩
  | n + 1 =>
      let ihCong := (vi_extCongAndRenameAux i n).1
      let ihRen := (vi_extCongAndRenameAux i n).2
      ⟨fun Y F₁ F₂ L Γ₀ hΓ₀ hLen hBit φ hqd hrank => by
        cases φ with
        | s0 b =>
            exact (vi_extCongAndRenameAux i 0).1 Y F₁ F₂ L Γ₀ hΓ₀ hLen hBit (.s0 b)
              (Nat.le_refl _) hrank
        | neg ψ =>
            have hψ : IsSigmaOrPiB (max 1 i) ψ = true := by simpa using hrank
            have p := ihCong Y F₁ F₂ L Γ₀ hΓ₀ hLen hBit ψ
              (by simp only [SOFormula.soQDepth] at hqd; omega) hψ
            exact vi_canon_wrap_pair (by simp [hrank])
              (isSigmaOrPiB_of_can (toSOCanonSO_substStr_neg Y F₁ ψ) (by simp [hrank]))
              (by simp [hrank])
              (isSigmaOrPiB_of_can (toSOCanonSO_substStr_neg Y F₂ ψ) (by simp [hrank]))
              (toSOCanonSO_substStr_neg Y F₁ ψ) (toSOCanonSO_substStr_neg Y F₂ ψ) (vi_neg_pair p)
        | and a b =>
            have ⟨ha, hb⟩ := isSigmaOrPiB_and_elim hrank
            have pa := ihCong Y F₁ F₂ L Γ₀ hΓ₀ hLen hBit a
              (by simp only [SOFormula.soQDepth] at hqd; omega) ha
            have pb := ihCong Y F₁ F₂ L Γ₀ hΓ₀ hLen hBit b
              (by simp only [SOFormula.soQDepth] at hqd; omega) hb
            exact vi_canon_wrap_pair (by simp [hrank])
              (isSigmaOrPiB_of_can (toSOCanonSO_substStr_and Y F₁ a b) (by simp [hrank]))
              (by simp [hrank])
              (isSigmaOrPiB_of_can (toSOCanonSO_substStr_and Y F₂ a b) (by simp [hrank]))
              (toSOCanonSO_substStr_and Y F₁ a b) (toSOCanonSO_substStr_and Y F₂ a b)
              (vi_and_pair pa pb)
        | or a b =>
            have ⟨ha, hb⟩ := isSigmaOrPiB_or_elim hrank
            have pa := ihCong Y F₁ F₂ L Γ₀ hΓ₀ hLen hBit a
              (by simp only [SOFormula.soQDepth] at hqd; omega) ha
            have pb := ihCong Y F₁ F₂ L Γ₀ hΓ₀ hLen hBit b
              (by simp only [SOFormula.soQDepth] at hqd; omega) hb
            exact vi_canon_wrap_pair (by simp [hrank])
              (isSigmaOrPiB_of_can (toSOCanonSO_substStr_or Y F₁ a b) (by simp [hrank]))
              (by simp [hrank])
              (isSigmaOrPiB_of_can (toSOCanonSO_substStr_or Y F₂ a b) (by simp [hrank]))
              (toSOCanonSO_substStr_or Y F₁ a b) (toSOCanonSO_substStr_or Y F₂ a b)
              (vi_or_pair pa pb)
        | imp a b =>
            have ⟨ha, hb⟩ := isSigmaOrPiB_imp_elim hrank
            have pa := ihCong Y F₁ F₂ L Γ₀ hΓ₀ hLen hBit a
              (by simp only [SOFormula.soQDepth] at hqd; omega) ha
            have pb := ihCong Y F₁ F₂ L Γ₀ hΓ₀ hLen hBit b
              (by simp only [SOFormula.soQDepth] at hqd; omega) hb
            exact vi_canon_wrap_pair (by simp [hrank])
              (isSigmaOrPiB_of_can (toSOCanonSO_substStr_imp Y F₁ a b) (by simp [hrank]))
              (by simp [hrank])
              (isSigmaOrPiB_of_can (toSOCanonSO_substStr_imp Y F₂ a b) (by simp [hrank]))
              (toSOCanonSO_substStr_imp Y F₁ a b) (toSOCanonSO_substStr_imp Y F₂ a b)
              (vi_imp_pair pa pb)
        | bAll x b ψ =>
            exact vi_substStr_bAll_case ihCong Y F₁ F₂ L Γ₀ hΓ₀ hLen hBit x b ψ hqd hrank
        | bEx x b ψ =>
            exact vi_substStr_bEx_case ihCong Y F₁ F₂ L Γ₀ hΓ₀ hLen hBit x b ψ hqd hrank
        | exStr V t ψ =>
            exact vi_substStr_exStr_case ihCong ihRen Y F₁ F₂ L Γ₀ hΓ₀ hLen hBit V t ψ hqd hrank
        | allStr V t ψ =>
            exact vi_substStr_allStr_case ihCong ihRen Y F₁ F₂ L Γ₀ hΓ₀ hLen hBit V t ψ hqd hrank,
       fun W U lenT L Γ₀ hΓ₀ hEq φ hqd hrank hbv => by
        cases φ with
        | s0 b =>
            exact (vi_extCongAndRenameAux i 0).2 W U lenT L Γ₀ hΓ₀ hEq (.s0 b)
              (Nat.le_refl _) hrank hbv
        | neg ψ =>
            have hψ : IsSigmaOrPiB (max 1 i) ψ = true := by simpa using hrank
            have p := ihRen W U lenT L Γ₀ hΓ₀ hEq ψ
              (by simp only [SOFormula.soQDepth] at hqd; omega) hψ hbv
            exact vi_canon_wrap_pair (by simp [hrank])
              (isSigmaOrPiB_of_can (toSOCanonSO_substStr_neg W (extStrDef U lenT) ψ) (by simp [hrank]))
              (by simp [hrank]) (by simp [hrank])
              (toSOCanonSO_substStr_neg W (extStrDef U lenT) ψ) rfl (vi_neg_pair p)
        | and a b =>
            have ⟨ha, hb⟩ := isSigmaOrPiB_and_elim hrank
            have pa := ihRen W U lenT L Γ₀ hΓ₀ hEq a
              (by simp only [SOFormula.soQDepth] at hqd; omega) ha hbv.1
            have pb := ihRen W U lenT L Γ₀ hΓ₀ hEq b
              (by simp only [SOFormula.soQDepth] at hqd; omega) hb hbv.2
            exact vi_canon_wrap_pair (by simp [hrank])
              (isSigmaOrPiB_of_can (toSOCanonSO_substStr_and W (extStrDef U lenT) a b) (by simp [hrank]))
              (by simp [hrank]) (by simp [hrank])
              (toSOCanonSO_substStr_and W (extStrDef U lenT) a b) rfl (vi_and_pair pa pb)
        | or a b =>
            have ⟨ha, hb⟩ := isSigmaOrPiB_or_elim hrank
            have pa := ihRen W U lenT L Γ₀ hΓ₀ hEq a
              (by simp only [SOFormula.soQDepth] at hqd; omega) ha hbv.1
            have pb := ihRen W U lenT L Γ₀ hΓ₀ hEq b
              (by simp only [SOFormula.soQDepth] at hqd; omega) hb hbv.2
            exact vi_canon_wrap_pair (by simp [hrank])
              (isSigmaOrPiB_of_can (toSOCanonSO_substStr_or W (extStrDef U lenT) a b) (by simp [hrank]))
              (by simp [hrank]) (by simp [hrank])
              (toSOCanonSO_substStr_or W (extStrDef U lenT) a b) rfl (vi_or_pair pa pb)
        | imp a b =>
            have ⟨ha, hb⟩ := isSigmaOrPiB_imp_elim hrank
            have pa := ihRen W U lenT L Γ₀ hΓ₀ hEq a
              (by simp only [SOFormula.soQDepth] at hqd; omega) ha hbv.1
            have pb := ihRen W U lenT L Γ₀ hΓ₀ hEq b
              (by simp only [SOFormula.soQDepth] at hqd; omega) hb hbv.2
            exact vi_canon_wrap_pair (by simp [hrank])
              (isSigmaOrPiB_of_can (toSOCanonSO_substStr_imp W (extStrDef U lenT) a b) (by simp [hrank]))
              (by simp [hrank]) (by simp [hrank])
              (toSOCanonSO_substStr_imp W (extStrDef U lenT) a b) rfl (vi_imp_pair pa pb)
        | bAll x b ψ =>
            exact vi_extRename_bAll_case ihRen W U lenT L Γ₀ hΓ₀ hEq x b ψ hqd hrank hbv
        | bEx x b ψ =>
            exact vi_extRename_bEx_case ihRen W U lenT L Γ₀ hΓ₀ hEq x b ψ hqd hrank hbv
        | exStr V t ψ =>
            exact vi_extRename_exStr_case ihRen W U lenT L Γ₀ hΓ₀ hEq V t ψ hqd hrank hbv
        | allStr V t ψ =>
            exact vi_extRename_allStr_case ihRen W U lenT L Γ₀ hΓ₀ hEq V t ψ hqd hrank hbv⟩

/-- Full bidirectional `ViProof` extensionality congruence returning the one-way sequent pair
`φ[Y := F₁], Γ₀ ⊢ φ[Y := F₂]` and `φ[Y := F₂], Γ₀ ⊢ φ[Y := F₁]` for any `Σ^B_i ∪ Π^B_i` formula
`φ`. -/
def vi_substStr_extCong_pair {i : Nat} {L : List (Nat × NumTerm)}
    (Y : Nat) (F₁ F₂ : SigmaB0StrDef) (Γ₀ : List SOFormula)
    (hΓ₀ : AllSigmaOrPiB (max 1 i) Γ₀ = true)
    (hLen : ViProof i L Γ₀ [.s0 (.eq F₁.lenTerm F₂.lenTerm)])
    (hBit : ∀ s : NumTerm,
      ViProof i L (.s0 (.lt s F₁.lenTerm) :: Γ₀)
        [.s0 ((F₁.bitForm.substNum F₁.bitVar s).iff (F₂.bitForm.substNum F₂.bitVar s))])
    (φ : SOFormula) (hφ : IsSigmaOrPiB (max 1 i) φ = true) :
    ViProof i L (φ.substStr Y F₁ :: Γ₀) [φ.substStr Y F₂] ×
    ViProof i L (φ.substStr Y F₂ :: Γ₀) [φ.substStr Y F₁] :=
  (vi_extCongAndRenameAux i φ.soQDepth).1 Y F₁ F₂ L Γ₀ hΓ₀ hLen hBit φ (Nat.le_refl _) hφ

/-- Full extensionality congruence for `SigmaB0StrDef` substitution on `Σ^B_i ∪ Π^B_i`
formulas inside `ViProof`: `Γ₀ ⊢ (φ[Y := F₁]) ↔ (φ[Y := F₂])`. -/
def vi_substStr_extCong {i : Nat} {L : List (Nat × NumTerm)}
    (Y : Nat) (F₁ F₂ : SigmaB0StrDef) (Γ₀ : List SOFormula)
    (hΓ₀ : AllSigmaOrPiB (max 1 i) Γ₀ = true)
    (hLen : ViProof i L Γ₀ [.s0 (.eq F₁.lenTerm F₂.lenTerm)])
    (hBit : ∀ s : NumTerm,
      ViProof i L (.s0 (.lt s F₁.lenTerm) :: Γ₀)
        [.s0 ((F₁.bitForm.substNum F₁.bitVar s).iff (F₂.bitForm.substNum F₂.bitVar s))])
    (φ : SOFormula) (hφ : IsSigmaOrPiB (max 1 i) φ = true) :
    ViProof i L Γ₀ [(φ.substStr Y F₁).iff (φ.substStr Y F₂)] :=
  let p := vi_substStr_extCong_pair Y F₁ F₂ Γ₀ hΓ₀ hLen hBit φ hφ
  viIffR _ _ p.1 p.2

/-- Bidirectional `ViProof` equivalence bridging `(φ.substStr W (extStrDef U lenT))` and
`(φ.renameStr W U)` under `len(U) = lenT` when bound string variables avoid `max W U`, returned as a
one-way sequent pair. -/
def vi_extStrDef_rename_pair {i : Nat} {L : List (Nat × NumTerm)}
    (W U : Nat) (lenT : NumTerm) (Γ₀ : List SOFormula)
    (hΓ₀ : AllSigmaOrPiB (max 1 i) Γ₀ = true)
    (hEq : ViProof i L Γ₀ [.s0 (.eq (.len U) lenT)])
    (φ : SOFormula) (hφ : IsSigmaOrPiB (max 1 i) φ = true)
    (hbv : φ.boundsGe 0 (max W U + 1)) :
    ViProof i L (φ.substStr W (extStrDef U lenT) :: Γ₀) [φ.renameStr W U] ×
    ViProof i L (φ.renameStr W U :: Γ₀) [φ.substStr W (extStrDef U lenT)] :=
  (vi_extCongAndRenameAux i φ.soQDepth).2 W U lenT L Γ₀ hΓ₀ hEq φ (Nat.le_refl _) hφ hbv

/-- Bidirectional `ViProof` equivalence `(φ.substStr W (extStrDef U lenT)).iff (φ.renameStr W U)`
under `len(U) = lenT` when bound string variables avoid `max W U` (with freshening handling general
formulas). -/
def vi_extStrDef_rename_iff {i : Nat} {L : List (Nat × NumTerm)}
    (W U : Nat) (lenT : NumTerm) (Γ₀ : List SOFormula)
    (hΓ₀ : AllSigmaOrPiB (max 1 i) Γ₀ = true)
    (hEq : ViProof i L Γ₀ [.s0 (.eq (.len U) lenT)])
    (φ : SOFormula) (hφ : IsSigmaOrPiB (max 1 i) φ = true)
    (hbv : φ.boundsGe 0 (max W U + 1)) :
    ViProof i L Γ₀ [(φ.substStr W (extStrDef U lenT)).iff (φ.renameStr W U)] :=
  let p := vi_extStrDef_rename_pair W U lenT Γ₀ hΓ₀ hEq φ hφ hbv
  viIffR _ _ p.1 p.2

end PNP.SecondOrderPHHierarchy
