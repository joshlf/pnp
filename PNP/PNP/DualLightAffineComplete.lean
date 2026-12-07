/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DualLightAffineSound

/-!
# Dual Light Affine Logic (`DLAL`): Completeness Building Blocks

This module provides the typed combinators and exact reduction semantics for compiling clocked
polynomial-time `BinaryMachine` transducers into Baillot–Terui Dual Light Affine Logic (`DLAL`),
building on `PNP.DualLightAffineLogicCore`, `PNP.DualLightAffineNormalization`, and
`PNP.DualLightAffineSound`:

- Patrick Baillot and Kazushige Terui (*LICS 2004* / *Information & Computation* 207(1):41–62,
  2009), *"Light types for polynomial time computation in lambda calculus"*;
- Jean-Yves Girard (1998), *Light Linear Logic*, Andrea Asperti and Luca Roversi (2002),
  *Intuitionistic Light Affine Logic*, and Yves Lafont (2004), *Soft Linear Logic*.

## Contents
1. **Stratified `ParaVal` Lifting & Normal-Form Preservation:** Multi-step congruence lemmas for
   `DLALSteps`, depth-preserving functoriality `liftParaFun` and `seqPara`, and normal-form
   certificates for `encodeDLALWord` and `paraWordDLAL`.
2. **Closed Polynomial Arithmetic & Word Duplication:** Additive finite selectors (`finValDLAL`,
   `symValDLAL`), linear and `!`-promoted Church numerals (`encodeDLALNat`, `squareNatDLAL`,
   `polyClockDLAL`), and binary-word duplication (`consBitDLAL`, `dupWord7DLAL`).
3. **Three-Stack `BinaryMachine` Kernel (`ConfigDLAL`):** Polymorphic three-stack configurations,
   single-step transition dispatchers `configTransDLAL`, and normal-form bit extraction
   `extractWordConfigDLAL`.
-/

set_option autoImplicit false

namespace PNP.DualLightAffineLogic

open PNP.HeytingRefutationLattice PNP.HeytingFPBinaryBridge

/-! ## Section 1: Multi-Step Reductions, `ParaVal`, & Normal-Form Preservation -/

private theorem congrArg2 {α β γ : Type} (f : α → β → γ) {a₁ a₂ : α} {b₁ b₂ : β}
    (ha : a₁ = a₂) (hb : b₁ = b₂) : f a₁ b₁ = f a₂ b₂ :=
  ha ▸ hb ▸ rfl

/-- Lift a single-step congruence operator to `DLALSteps`. -/
theorem dlalSteps_lift (f : DLALTerm → DLALTerm) (hf : ∀ {x y}, DLALStep x y → DLALStep (f x) (f y))
    {x y : DLALTerm} (h : DLALSteps x y) : DLALSteps (f x) (f y) := by
  induction h with
  | refl => exact .refl _
  | head s _ ih => exact .head (hf s) ih

/-- `DLALSteps` congruence under `lamLin`. -/
theorem dlalSteps_lamLin {A b b'} (h : DLALSteps b b') : DLALSteps (.lamLin A b) (.lamLin A b') :=
  dlalSteps_lift _ .lamLin h

/-- `DLALSteps` congruence in the left child of `appLin`. -/
theorem dlalSteps_appLinL {f f' a} (h : DLALSteps f f') : DLALSteps (.appLin f a) (.appLin f' a) :=
  dlalSteps_lift _ .appLinL h

/-- `DLALSteps` congruence in the right child of `appLin`. -/
theorem dlalSteps_appLinR {f a a'} (h : DLALSteps a a') : DLALSteps (.appLin f a) (.appLin f a') :=
  dlalSteps_lift _ .appLinR h

/-- Combined `DLALSteps` congruence for `appLin`. -/
theorem dlalSteps_appLin {f f' a a'} (hf : DLALSteps f f') (ha : DLALSteps a a') :
    DLALSteps (.appLin f a) (.appLin f' a') :=
  (dlalSteps_appLinL hf).trans (dlalSteps_appLinR ha)

/-- `DLALSteps` congruence under `lamImp`. -/
theorem dlalSteps_lamImp {A b b'} (h : DLALSteps b b') : DLALSteps (.lamImp A b) (.lamImp A b') :=
  dlalSteps_lift _ .lamImp h

/-- `DLALSteps` congruence in the left child of `appImp`. -/
theorem dlalSteps_appImpL {f f' s a} (h : DLALSteps f f') :
    DLALSteps (.appImp f s a) (.appImp f' s a) :=
  dlalSteps_lift _ .appImpL h

/-- `DLALSteps` congruence in the right child of `appImp`. -/
theorem dlalSteps_appImpR {f s a a'} (h : DLALSteps a a') :
    DLALSteps (.appImp f s a) (.appImp f s a') :=
  dlalSteps_lift _ .appImpR h

/-- `DLALSteps` congruence inside a `para` `.inr` argument slot. -/
theorem dlalSteps_paraArg {pre u u' post b} (h : DLALSteps u u') :
    DLALSteps (.para (pre ++ .inr u :: post) b) (.para (pre ++ .inr u' :: post) b) :=
  dlalSteps_lift _ (.paraArg pre post b) h

/-- `DLALSteps` congruence under the `para` body. -/
theorem dlalSteps_paraBody {args b b'} (h : DLALSteps b b') :
    DLALSteps (.para args b) (.para args b') :=
  dlalSteps_lift _ .paraBody h

/-- `DLALSteps` congruence under `tLam`. -/
theorem dlalSteps_tLam {b b'} (h : DLALSteps b b') : DLALSteps (.tLam b) (.tLam b') :=
  dlalSteps_lift _ .tLam h

/-- `DLALSteps` congruence under `tApp`. -/
theorem dlalSteps_tApp {f f' B} (h : DLALSteps f f') : DLALSteps (.tApp f B) (.tApp f' B) :=
  dlalSteps_lift _ .tApp h

/-- Multi-step reduction across an argument list for `paraIterTerm`. -/
theorem dlalSteps_paraIterTerm (d : Nat) {t t' : DLALTerm} (h : DLALSteps t t') :
    DLALSteps (paraIterTerm d t) (paraIterTerm d t') := by
  induction d with
  | zero => exact h
  | succ d ih => exact dlalSteps_paraBody ih

/-- Closed terms (`linScoped 0`) are unchanged by `substLin0`. -/
theorem substLin0_closed {t : DLALTerm} (ht : linScoped 0 t = true) (a : DLALTerm) :
    substLin0 a t = t :=
  substLin_zero ht _

/-- Closed terms (`HasDLALType [] [] t A`) satisfy `linScoped 0 t = true` and `impScoped 0 t = true`. -/
theorem closed_scoped {t : DLALTerm} {A : DLALType} (ht : HasDLALType [] [] t A) :
    linScoped 0 t = true ∧ impScoped 0 t = true :=
  hasDLALType_scoped.1 ht

/-- Composition of `substLin` after `renLin`. -/
theorem substLin_renLin_all :
    (∀ t σ ρ, substLin σ (renLin ρ t) = substLin (fun x => σ (ρ x)) t) ∧
    (∀ as σ ρ, substLinArgs σ (renLinArgs ρ as) = substLinArgs (fun x => σ (ρ x)) as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _; rfl
  · intro A b ih σ ρ
    refine congrArg (DLALTerm.lamLin A) ((ih _ _).trans (substLin_congr_all.1 b _ _ fun x => ?_))
    cases x with | zero => rfl | succ n => simp [liftLinSubst, liftRen]
  · intro _ _ ihf iha σ ρ; simp [renLin, substLin, ihf, iha]
  · intro A b ih σ ρ
    refine congrArg (DLALTerm.lamImp A) ((ih _ _).trans (substLin_congr_all.1 b _ _ fun x => ?_))
    rfl
  · intro _ _ _ ihf _ σ ρ; simp [renLin, substLin, ihf]
  · intro _ _ ihas _ σ ρ; simp [renLin, substLin, ihas]
  · intro _ ih σ ρ
    refine congrArg DLALTerm.tLam ((ih _ _).trans (substLin_congr_all.1 _ _ _ fun _ => rfl))
  · intro _ _ ih σ ρ; simp [renLin, substLin, ih]
  · intro σ ρ; rfl
  · intro _ _ ihas σ ρ; simp [renLinArgs, substLinArgs, ihas]
  · intro _ _ ihu ihas σ ρ; simp [renLinArgs, substLinArgs, ihu, ihas]

/-- Composition law for `renImp` and `renImpArgs`. -/
theorem renImp_comp_all :
    (∀ t ρ₁ ρ₂, renImp ρ₁ (renImp ρ₂ t) = renImp (fun x => ρ₁ (ρ₂ x)) t) ∧
    (∀ as ρ₁ ρ₂, renImpArgs ρ₁ (renImpArgs ρ₂ as) = renImpArgs (fun x => ρ₁ (ρ₂ x)) as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _; rfl
  · intro A b ih ρ₁ ρ₂; exact congrArg (DLALTerm.lamLin A) (ih ρ₁ ρ₂)
  · intro _ _ ihf iha ρ₁ ρ₂; simp [renImp, ihf, iha]
  · intro A b ih ρ₁ ρ₂
    refine congrArg (DLALTerm.lamImp A) ((ih _ _).trans (renImp_congr_all.1 b _ _ fun x => ?_))
    cases x with | zero => rfl | succ n => simp [liftRen]
  · intro _ s _ ihf _ ρ₁ ρ₂
    cases s <;> simp [renImp, ihf]
  · intro _ _ ihas _ ρ₁ ρ₂; simp [renImp, ihas]
  · intro _ ih ρ₁ ρ₂; exact congrArg DLALTerm.tLam (ih ρ₁ ρ₂)
  · intro _ _ ih ρ₁ ρ₂; simp [renImp, ih]
  · intro _ _; rfl
  · intro _ _ ihas ρ₁ ρ₂; simp [renImpArgs, ihas]
  · intro _ _ ihu ihas ρ₁ ρ₂; simp [renImpArgs, ihu, ihas]

/-- `tyRenameTerm` commutes with `renLin`. -/
theorem renLin_tyRenameTerm_all :
    (∀ t ρ ξ, renLin ρ (tyRenameTerm ξ t) = tyRenameTerm ξ (renLin ρ t)) ∧
    (∀ as ρ ξ, renLinArgs ρ (tyRenameTermArgs ξ as) = tyRenameTermArgs ξ (renLinArgs ρ as)) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _; rfl
  · intro _ _ ih ρ ξ; simp [renLin, tyRenameTerm, ih]
  · intro _ _ ihf iha ρ ξ; simp [renLin, tyRenameTerm, ihf, iha]
  · intro _ _ ih ρ ξ; simp [renLin, tyRenameTerm, ih]
  · intro _ _ _ ihf _ ρ ξ; simp [renLin, tyRenameTerm, ihf]
  · intro _ _ ihas _ ρ ξ; simp [renLin, tyRenameTerm, ihas]
  · intro _ ih ρ ξ; simp [renLin, tyRenameTerm, ih]
  · intro _ _ ih ρ ξ; simp [renLin, tyRenameTerm, ih]
  · intro _ _; rfl
  · intro _ _ ihas ρ ξ; simp [renLinArgs, tyRenameTermArgs, ihas]
  · intro _ _ ihu ihas ρ ξ; simp [renLinArgs, tyRenameTermArgs, ihu, ihas]

/-- `renImp` commutes with `renLin`. -/
theorem renLin_renImp_all :
    (∀ t ρ₁ ρ₂, renLin ρ₁ (renImp ρ₂ t) = renImp ρ₂ (renLin ρ₁ t)) ∧
    (∀ as ρ₁ ρ₂, renLinArgs ρ₁ (renImpArgs ρ₂ as) = renImpArgs ρ₂ (renLinArgs ρ₁ as)) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _; rfl
  · intro _ _ ih ρ₁ ρ₂; simp [renLin, renImp, ih]
  · intro _ _ ihf iha ρ₁ ρ₂; simp [renLin, renImp, ihf, iha]
  · intro _ _ ih ρ₁ ρ₂; simp [renLin, renImp, ih]
  · intro _ _ _ ihf _ ρ₁ ρ₂; simp [renLin, renImp, ihf]
  · intro _ _ ihas _ ρ₁ ρ₂; simp [renLin, renImp, ihas]
  · intro _ ih ρ₁ ρ₂; simp [renLin, renImp, ih]
  · intro _ _ ih ρ₁ ρ₂; simp [renLin, renImp, ih]
  · intro _ _; rfl
  · intro _ _ ihas ρ₁ ρ₂; simp [renLinArgs, renImpArgs, ihas]
  · intro _ _ ihu ihas ρ₁ ρ₂; simp [renLinArgs, renImpArgs, ihu, ihas]

/-- `tyRenameTerm` commutes with `renImp`. -/
theorem tyRenameTerm_renImp_all :
    (∀ t ξ ρ, tyRenameTerm ξ (renImp ρ t) = renImp ρ (tyRenameTerm ξ t)) ∧
    (∀ as ξ ρ, tyRenameTermArgs ξ (renImpArgs ρ as) = renImpArgs ρ (tyRenameTermArgs ξ as)) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _; rfl
  · intro _ _ ih ξ ρ; simp [tyRenameTerm, renImp, ih]
  · intro _ _ ihf iha ξ ρ; simp [tyRenameTerm, renImp, ihf, iha]
  · intro _ _ ih ξ ρ; simp [tyRenameTerm, renImp, ih]
  · intro _ _ _ ihf _ ξ ρ; simp [tyRenameTerm, renImp, ihf]
  · intro _ _ ihas _ ξ ρ; simp [tyRenameTerm, renImp, ihas]
  · intro _ ih ξ ρ; simp [tyRenameTerm, renImp, ih]
  · intro _ _ ih ξ ρ; simp [tyRenameTerm, renImp, ih]
  · intro _ _; rfl
  · intro _ _ ihas ξ ρ; simp [tyRenameTermArgs, renImpArgs, ihas]
  · intro _ _ ihu ihas ξ ρ; simp [tyRenameTermArgs, renImpArgs, ihu, ihas]

/-- Composition law for `tyRenameTerm`. -/
theorem tyRenameTerm_comp_all :
    (∀ t ξ₁ ξ₂, tyRenameTerm ξ₁ (tyRenameTerm ξ₂ t) = tyRenameTerm (fun x => ξ₁ (ξ₂ x)) t) ∧
    (∀ as ξ₁ ξ₂, tyRenameTermArgs ξ₁ (tyRenameTermArgs ξ₂ as) =
      tyRenameTermArgs (fun x => ξ₁ (ξ₂ x)) as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _; rfl
  · intro _ _ ih ξ₁ ξ₂; simp [tyRenameTerm, renTy_comp, ih]
  · intro _ _ ihf iha ξ₁ ξ₂; simp [tyRenameTerm, ihf, iha]
  · intro _ _ ih ξ₁ ξ₂; simp [tyRenameTerm, renTy_comp, ih]
  · intro _ _ _ ihf iha ξ₁ ξ₂; simp [tyRenameTerm, ihf, iha]
  · intro _ _ ihas ihb ξ₁ ξ₂; simp [tyRenameTerm, ihas, ihb]
  · intro _ ih ξ₁ ξ₂
    refine congrArg DLALTerm.tLam ((ih _ _).trans (by
      rw [tyRenameTerm_eq_tySubstTerm_all.1, tyRenameTerm_eq_tySubstTerm_all.1]
      refine tySubstTerm_congr_all.1 _ _ _ fun x => ?_
      cases x with
      | zero => rfl
      | succ k => simp [liftTyRen]))
  · intro _ _ ih ξ₁ ξ₂; simp [tyRenameTerm, renTy_comp, ih]
  · intro _ _; rfl
  · intro _ _ ihas ξ₁ ξ₂; simp [tyRenameTermArgs, ihas]
  · intro _ _ ihu ihas ξ₁ ξ₂; simp [tyRenameTermArgs, ihu, ihas]

/-- Canceling `tyShiftTerm` via `tySubstTermTop B`. -/
theorem tySubstTermTop_tyShiftTerm_all :
    (∀ t B, tySubstTermTop B (tyShiftTerm t) = t) ∧
    (∀ as B, tySubstTermArgs (fun | 0 => B | n + 1 => .tvar n) (tyRenameTermArgs Nat.succ as) = as) := by
  have hgen :
      (∀ t (σ : Nat → DLALType) (ξ : Nat → Nat),
        (∀ x, σ (ξ x) = .tvar x) → tySubstTerm σ (tyRenameTerm ξ t) = t) ∧
      (∀ as (σ : Nat → DLALType) (ξ : Nat → Nat),
        (∀ x, σ (ξ x) = .tvar x) → tySubstTermArgs σ (tyRenameTermArgs ξ as) = as) := by
    refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro _ _ _ _; rfl
    · intro A b ih σ ξ h
      have hA : substTy σ (renTy ξ A) = A := by rw [substTy_renTy, substTy_congr h, substTy_id]
      simp [tyRenameTerm, tySubstTerm, hA, ih σ ξ h]
    · intro _ _ ihf iha σ ξ h; simp [tyRenameTerm, tySubstTerm, ihf σ ξ h, iha σ ξ h]
    · intro A b ih σ ξ h
      have hA : substTy σ (renTy ξ A) = A := by rw [substTy_renTy, substTy_congr h, substTy_id]
      simp [tyRenameTerm, tySubstTerm, hA, ih σ ξ h]
    · intro _ _ _ ihf iha σ ξ h; simp [tyRenameTerm, tySubstTerm, ihf σ ξ h, iha σ ξ h]
    · intro _ _ ihas ihb σ ξ h; simp [tyRenameTerm, tySubstTerm, ihas σ ξ h, ihb σ ξ h]
    · intro b ih σ ξ h
      refine congrArg DLALTerm.tLam (ih (liftTySubst σ) (liftTyRen 1 ξ) fun x => ?_)
      cases x with
      | zero => rfl
      | succ n => simp [liftTyRen, liftTySubst, tyShift, renTy, h n]
    · intro f B ih σ ξ h
      have hB : substTy σ (renTy ξ B) = B := by rw [substTy_renTy, substTy_congr h, substTy_id]
      simp [tyRenameTerm, tySubstTerm, hB, ih σ ξ h]
    · intro _ _ _; rfl
    · intro _ _ ihas σ ξ h; simp [tyRenameTermArgs, tySubstTermArgs, ihas σ ξ h]
    · intro _ _ ihu ihas σ ξ h; simp [tyRenameTermArgs, tySubstTermArgs, ihu σ ξ h, ihas σ ξ h]
  refine ⟨fun t B => hgen.1 t _ Nat.succ fun _ => rfl, fun as B => hgen.2 as _ Nat.succ fun _ => rfl⟩

/-- `substLin` commutes with `renImp`. -/
theorem substLin_renImp_all :
    (∀ t σ ρ, substLin (fun x => renImp ρ (σ x)) (renImp ρ t) = renImp ρ (substLin σ t)) ∧
    (∀ as σ ρ, substLinArgs (fun x => renImp ρ (σ x)) (renImpArgs ρ as) = renImpArgs ρ (substLinArgs σ as)) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _; rfl
  · intro A b ih σ ρ
    refine congrArg (DLALTerm.lamLin A) ?_
    calc substLin (liftLinSubst 1 fun x => renImp ρ (σ x)) (renImp ρ b)
        = substLin (fun x => renImp ρ (liftLinSubst 1 σ x)) (renImp ρ b) := by
            refine substLin_congr_all.1 _ _ _ fun x => ?_
            cases x with | zero => rfl | succ n => exact renLin_renImp_all.1 (σ n) Nat.succ ρ
      _ = renImp ρ (substLin (liftLinSubst 1 σ) b) := ih _ _
  · intro _ _ ihf iha σ ρ; simp [substLin, renImp, ihf, iha]
  · intro A b ih σ ρ
    refine congrArg (DLALTerm.lamImp A) ?_
    calc substLin (shiftImpInLinSubst fun x => renImp ρ (σ x)) (renImp (liftRen 1 ρ) b)
        = substLin (fun x => renImp (liftRen 1 ρ) (shiftImpInLinSubst σ x)) (renImp (liftRen 1 ρ) b) := by
            refine substLin_congr_all.1 _ _ _ fun x => ?_
            simp only [shiftImpInLinSubst]
            rw [renImp_comp_all.1, renImp_comp_all.1]
            exact renImp_congr_all.1 (σ x) _ _ fun _ => rfl
      _ = renImp (liftRen 1 ρ) (substLin (shiftImpInLinSubst σ) b) := ih _ _
  · intro _ _ _ ihf _ σ ρ; simp [substLin, renImp, ihf]
  · intro _ _ ihas _ σ ρ; simp [substLin, renImp, ihas]
  · intro b ih σ ρ
    refine congrArg DLALTerm.tLam ?_
    calc substLin (fun x => tyShiftTerm (renImp ρ (σ x))) (renImp ρ b)
        = substLin (fun x => renImp ρ (tyShiftTerm (σ x))) (renImp ρ b) := by
            refine substLin_congr_all.1 _ _ _ fun x => ?_
            exact tyRenameTerm_renImp_all.1 (σ x) Nat.succ ρ
      _ = renImp ρ (substLin (fun x => tyShiftTerm (σ x)) b) := ih _ _
  · intro _ _ ih σ ρ; simp [substLin, renImp, ih]
  · intro _ _; rfl
  · intro _ _ ihas σ ρ; simp [substLinArgs, renImpArgs, ihas]
  · intro _ _ ihu ihas σ ρ; simp [substLinArgs, renImpArgs, ihu, ihas]

/-- `substLin` commutes with `tyRenameTerm`. -/
theorem substLin_tyRenameTerm_all :
    (∀ t σ ξ, substLin (fun x => tyRenameTerm ξ (σ x)) (tyRenameTerm ξ t) = tyRenameTerm ξ (substLin σ t)) ∧
    (∀ as σ ξ, substLinArgs (fun x => tyRenameTerm ξ (σ x)) (tyRenameTermArgs ξ as) =
      tyRenameTermArgs ξ (substLinArgs σ as)) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _; rfl
  · intro A b ih σ ξ
    refine congrArg (DLALTerm.lamLin (renTy ξ A)) ?_
    calc substLin (liftLinSubst 1 fun x => tyRenameTerm ξ (σ x)) (tyRenameTerm ξ b)
        = substLin (fun x => tyRenameTerm ξ (liftLinSubst 1 σ x)) (tyRenameTerm ξ b) := by
            refine substLin_congr_all.1 _ _ _ fun x => ?_
            cases x with
            | zero => rfl
            | succ n =>
                have hlt : ¬ n + 1 < 1 := by omega
                simp only [liftLinSubst, hlt, ↓reduceIte, Nat.add_sub_cancel]
                exact renLin_tyRenameTerm_all.1 (σ n) (· + 1) ξ
      _ = tyRenameTerm ξ (substLin (liftLinSubst 1 σ) b) := ih _ _
  · intro _ _ ihf iha σ ξ; simp [substLin, tyRenameTerm, ihf, iha]
  · intro A b ih σ ξ
    refine congrArg (DLALTerm.lamImp (renTy ξ A)) ?_
    calc substLin (shiftImpInLinSubst fun x => tyRenameTerm ξ (σ x)) (tyRenameTerm ξ b)
        = substLin (fun x => tyRenameTerm ξ (shiftImpInLinSubst σ x)) (tyRenameTerm ξ b) := by
            refine substLin_congr_all.1 _ _ _ fun x => ?_
            exact (tyRenameTerm_renImp_all.1 (σ x) ξ Nat.succ).symm
      _ = tyRenameTerm ξ (substLin (shiftImpInLinSubst σ) b) := ih _ _
  · intro _ _ _ ihf _ σ ξ; simp [substLin, tyRenameTerm, ihf]
  · intro _ _ ihas _ σ ξ; simp [substLin, tyRenameTerm, ihas]
  · intro b ih σ ξ
    refine congrArg DLALTerm.tLam ?_
    calc substLin (fun x => tyShiftTerm (tyRenameTerm ξ (σ x))) (tyRenameTerm (liftTyRen 1 ξ) b)
        = substLin (fun x => tyRenameTerm (liftTyRen 1 ξ) (tyShiftTerm (σ x))) (tyRenameTerm (liftTyRen 1 ξ) b) := by
            refine substLin_congr_all.1 _ _ _ fun x => ?_
            simp only [tyShiftTerm]
            rw [tyRenameTerm_comp_all.1, tyRenameTerm_comp_all.1]
            rw [tyRenameTerm_eq_tySubstTerm_all.1, tyRenameTerm_eq_tySubstTerm_all.1]
            refine tySubstTerm_congr_all.1 (σ x) _ _ fun y => ?_
            simp [liftTyRen]
      _ = tyRenameTerm (liftTyRen 1 ξ) (substLin (fun x => tyShiftTerm (σ x)) b) := ih _ _
  · intro _ _ ih σ ξ; simp [substLin, tyRenameTerm, ih]
  · intro _ _; rfl
  · intro _ _ ihas σ ξ; simp [substLinArgs, tyRenameTermArgs, ihas]
  · intro _ _ ihu ihas σ ξ; simp [substLinArgs, tyRenameTermArgs, ihu, ihas]

/-- Commutation of `renLin` after `substLin`. -/
theorem renLin_substLin_all :
    (∀ t ρ σ, renLin ρ (substLin σ t) = substLin (fun x => renLin ρ (σ x)) t) ∧
    (∀ as ρ σ, renLinArgs ρ (substLinArgs σ as) = substLinArgs (fun x => renLin ρ (σ x)) as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _; rfl
  · intro A b ih ρ σ
    refine congrArg (DLALTerm.lamLin A) ((ih _ _).trans (substLin_congr_all.1 b _ _ fun x => ?_))
    cases x with
    | zero => rfl
    | succ n =>
        have hlt : ¬ n + 1 < 1 := by omega
        simp only [liftLinSubst, hlt, ↓reduceIte, Nat.add_sub_cancel]
        rw [renLin_comp_all.1, renLin_comp_all.1]
        exact renLin_congr_all.1 (σ n) _ _ fun y => by simp [liftRen]
  · intro _ _ ihf iha ρ σ; simp [renLin, substLin, ihf, iha]
  · intro A b ih ρ σ
    refine congrArg (DLALTerm.lamImp A) ((ih _ _).trans (substLin_congr_all.1 b _ _ fun x => ?_))
    exact renLin_renImp_all.1 (σ x) ρ Nat.succ
  · intro _ _ _ ihf _ ρ σ; simp [renLin, substLin, ihf]
  · intro _ _ ihas _ ρ σ; simp [renLin, substLin, ihas]
  · intro b ih ρ σ
    refine congrArg DLALTerm.tLam ((ih _ _).trans (substLin_congr_all.1 b _ _ fun x => ?_))
    exact renLin_tyRenameTerm_all.1 (σ x) ρ Nat.succ
  · intro _ _ ih ρ σ; simp [renLin, substLin, ih]
  · intro _ _; rfl
  · intro _ _ ihas ρ σ; simp [renLinArgs, substLinArgs, ihas]
  · intro _ _ ihu ihas ρ σ; simp [renLinArgs, substLinArgs, ihu, ihas]

/-- Composition of `substLin` after `substLin`. -/
theorem substLin_comp_all :
    (∀ t σ₁ σ₂, substLin σ₁ (substLin σ₂ t) = substLin (fun x => substLin σ₁ (σ₂ x)) t) ∧
    (∀ as σ₁ σ₂, substLinArgs σ₁ (substLinArgs σ₂ as) =
      substLinArgs (fun x => substLin σ₁ (σ₂ x)) as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _; rfl
  · intro A b ih σ₁ σ₂
    refine congrArg (DLALTerm.lamLin A) ((ih _ _).trans (substLin_congr_all.1 b _ _ fun x => ?_))
    cases x with
    | zero => rfl
    | succ n =>
        have hlt : ¬ n + 1 < 1 := by omega
        simp only [liftLinSubst, hlt, ↓reduceIte, Nat.add_sub_cancel]
        rw [substLin_renLin_all.1]
        exact (substLin_congr_all.1 (σ₂ n) _ _ fun _ => rfl).trans (renLin_substLin_all.1 (σ₂ n) (· + 1) σ₁).symm
  · intro _ _ ihf iha σ₁ σ₂; simp [substLin, ihf, iha]
  · intro A b ih σ₁ σ₂
    refine congrArg (DLALTerm.lamImp A) ((ih _ _).trans (substLin_congr_all.1 b _ _ fun x => ?_))
    exact substLin_renImp_all.1 (σ₂ x) σ₁ Nat.succ
  · intro _ _ _ ihf _ σ₁ σ₂; simp [substLin, ihf]
  · intro _ _ ihas _ σ₁ σ₂; simp [substLin, ihas]
  · intro b ih σ₁ σ₂
    refine congrArg DLALTerm.tLam ((ih _ _).trans (substLin_congr_all.1 b _ _ fun x => ?_))
    exact substLin_tyRenameTerm_all.1 (σ₂ x) σ₁ Nat.succ
  · intro _ _ ih σ₁ σ₂; simp [substLin, ih]
  · intro _ _; rfl
  · intro _ _ ihas σ₁ σ₂; simp [substLinArgs, ihas]
  · intro _ _ ihu ihas σ₁ σ₂; simp [substLinArgs, ihu, ihas]

/-- Substituting at index `0` after shifting linear indices up by `1` cancels identically. -/
theorem substLin0_renLin_succ (a b : DLALTerm) :
    substLin0 a (renLin Nat.succ b) = b :=
  (substLin_renLin_all.1 b _ _).trans
    ((substLin_congr_all.1 b _ DLALTerm.var fun _ => rfl).trans (substLin_id_all.1 b))

/-- Adding box layers on `paraIter` associates cleanly. -/
theorem paraIter_add (a b : Nat) (A : DLALType) :
    paraIter a (paraIter b A) = paraIter (a + b) A := by
  induction a with
  | zero => simp [paraIter]
  | succ k ih => simp [paraIter, ih, Nat.succ_add]

/-- Adding box layers on `paraIterTerm` associates cleanly. -/
theorem paraIterTerm_add (a b : Nat) (t : DLALTerm) :
    paraIterTerm a (paraIterTerm b t) = paraIterTerm (a + b) t := by
  induction a with
  | zero => simp [paraIterTerm]
  | succ k ih => simp [paraIterTerm, ih, Nat.succ_add]

/-- Functorial lifting `liftParaFun A B f d : §^d A ⊸ §^d B` for a closed `f : A ⊸ B`. -/
def liftParaFun (A B : DLALType) (f : DLALTerm) : Nat → DLALTerm
  | 0 => f
  | d + 1 =>
      .lamLin (paraIter (d + 1) A)
        (.para [.inr (.var 0)] (.appLin (liftParaFun A B f d) (.var 0)))

/-- `liftParaFun A B f d` has closed type `§^d A ⊸ §^d B`. -/
theorem liftParaFun_hasType {A B : DLALType} {f : DLALTerm}
    (hf : HasDLALType [] [] f (.lolli A B)) :
    ∀ d : Nat, HasDLALType [] [] (liftParaFun A B f d) (.lolli (paraIter d A) (paraIter d B))
  | 0 => hf
  | d + 1 => by
      refine .lamLin (.para (.consLin (.cons (.left _) .nil) (.var rfl) .nil) ?_)
      exact .appLin (.cons (.right _) .nil)
        (HasDLALType.weaken_empty (liftParaFun_hasType hf d)) (.var rfl)

/-- Inductive predicate `ParaVal d P t`: `t` reduces into `d` empty `para` boxes enclosing a closed
(`linScoped 0`) term satisfying `P`. -/
def ParaVal : Nat → (DLALTerm → Prop) → DLALTerm → Prop
  | 0, P, t => ∃ v, DLALSteps t v ∧ linScoped 0 v = true ∧ P v
  | d + 1, P, t => ∃ u, DLALSteps t (.para [] u) ∧ linScoped 0 u = true ∧ ParaVal d P u

/-- Backward closure of `ParaVal` under `DLALSteps`. -/
theorem paraVal_back {d : Nat} {P : DLALTerm → Prop} {t t' : DLALTerm}
    (hs : DLALSteps t t') (h : ParaVal d P t') : ParaVal d P t := by
  cases d with
  | zero => rcases h with ⟨v, hv, hsc, hp⟩; exact ⟨v, hs.trans hv, hsc, hp⟩
  | succ k => rcases h with ⟨u, hu, hsc, hp⟩; exact ⟨u, hs.trans hu, hsc, hp⟩

/-- `ParaVal 0 P t` holds from `linScoped 0 t = true` and `P t`. -/
theorem paraVal_base {P : DLALTerm → Prop} {t : DLALTerm} (hsc : linScoped 0 t = true) (h : P t) :
    ParaVal 0 P t :=
  ⟨t, .refl _, hsc, h⟩

/-- `ParaVal d P (paraIterTerm d t)` holds from `linScoped 0 t = true` and `P t`. -/
theorem paraVal_paraIterTerm {P : DLALTerm → Prop} {t : DLALTerm} (hsc : linScoped 0 t = true)
    (h : P t) : ∀ d : Nat, ParaVal d P (paraIterTerm d t)
  | 0 => paraVal_base hsc h
  | d + 1 => ⟨paraIterTerm d t, .refl _, by
      clear h
      induction d with
      | zero => exact hsc
      | succ k ih => simpa [paraIterTerm, linScoped, linScopedArgs] using ih,
      paraVal_paraIterTerm hsc h d⟩

/-- Flatten nested `ParaVal a (ParaVal b P)` into `ParaVal (a + b) P`. -/
theorem paraVal_flatten (a b : Nat) {P : DLALTerm → Prop} :
    ∀ {t : DLALTerm}, ParaVal a (ParaVal b P) t → ParaVal (a + b) P t := by
  induction a with
  | zero =>
      intro t ⟨v, htv, _, hv⟩
      simpa [Nat.zero_add] using paraVal_back htv hv
  | succ k ih =>
      intro t ⟨u, htu, hsc, hu⟩
      rw [Nat.succ_add]
      exact ⟨u, htu, hsc, ih hu⟩

/-- Extract concrete `DLALSteps t (paraIterTerm d v)` from `ParaVal d P t`. -/
theorem paraVal_elim {P : DLALTerm → Prop} :
    ∀ (d : Nat) {t : DLALTerm}, ParaVal d P t → ∃ v, DLALSteps t (paraIterTerm d v) ∧ P v
  | 0, t, ⟨v, hv, _, hp⟩ => ⟨v, hv, hp⟩
  | d + 1, t, ⟨u, htu, _, hu⟩ => by
      obtain ⟨v, huv, hp⟩ := paraVal_elim d hu
      exact ⟨v, htu.trans (dlalSteps_paraBody huv), hp⟩

private theorem paraMergeLin_zero_zero (u b : DLALTerm) :
    paraMergeLin 0 0 u b = substLin0 u b := by
  dsimp only [paraMergeLin, substLin0]
  refine substLin_congr_all.1 b _ _ fun i => ?_
  cases i with
  | zero =>
      simp only [paraMergeSubst, Nat.lt_irrefl, ↓reduceIte]
      exact (renLin_congr_all.1 u _ id fun _ => rfl).trans (renLin_id_all.1 u)
  | succ n =>
      simp only [paraMergeSubst, Nat.not_lt_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, Nat.add_sub_cancel, Nat.add_zero]

/-- Semantic evaluation theorem for `liftParaFun`: maps `ParaVal d P` to `ParaVal d Q`. -/
theorem liftParaFun_eval {A B : DLALType} {f : DLALTerm}
    (hf : HasDLALType [] [] f (.lolli A B)) {P Q : DLALTerm → Prop}
    (hstep : ∀ u, linScoped 0 u = true → P u → ParaVal 0 Q (.appLin f u)) :
    ∀ (d : Nat) {t : DLALTerm}, ParaVal d P t → ParaVal d Q (.appLin (liftParaFun A B f d) t)
  | 0, t, ⟨u, htu, hscu, hpu⟩ =>
      paraVal_back (dlalSteps_appLinR htu) (hstep u hscu hpu)
  | d + 1, t, ⟨u, htu, hscu, hpu⟩ => by
      have hfd := (closed_scoped (liftParaFun_hasType hf d)).1
      have h1 : DLALSteps (.appLin (liftParaFun A B f (d + 1)) t)
          (.appLin (liftParaFun A B f (d + 1)) (.para [] u)) := dlalSteps_appLinR htu
      have hsub1 : substLin0 (.para [] u) (.para [.inr (.var 0)] (.appLin (liftParaFun A B f d) (.var 0))) =
          .para [.inr (.para [] u)] (.appLin (liftParaFun A B f d) (.var 0)) := rfl
      have h2 : DLALSteps (.appLin (liftParaFun A B f (d + 1)) (.para [] u))
          (.para [.inr (.para [] u)] (.appLin (liftParaFun A B f d) (.var 0))) :=
        hsub1 ▸ .single (.step0 .betaLin)
      have h3 : DLALSteps (.para [.inr (.para [] u)] (.appLin (liftParaFun A B f d) (.var 0)))
          (.para [] (.appLin (liftParaFun A B f d) u)) := by
        have hm := Step0.betaParaPara [] [] u [] (.appLin (liftParaFun A B f d) (.var 0))
        rw [List.nil_append, List.nil_append, List.length_nil, paraMergeLin_zero_zero] at hm
        simp only [substLin0, substLin, substLin_zero hfd] at hm
        exact .single (.step0 hm)
      have hsc_res : linScoped 0 (.appLin (liftParaFun A B f d) u) = true := by
        simp only [linScoped, Bool.and_eq_true]
        exact ⟨hfd, hscu⟩
      exact ⟨.appLin (liftParaFun A B f d) u, (h1.trans h2).trans h3, hsc_res,
        liftParaFun_eval hf hstep d hpu⟩

/-- Stratified modal composition `seqPara A B d : §^d (A ⊸ B) ⊸ §^d A ⊸ §^d B`. -/
def seqPara (A B : DLALType) : Nat → DLALTerm
  | 0 => .lamLin (.lolli A B) (.lamLin A (.appLin (.var 1) (.var 0)))
  | d + 1 =>
      .lamLin (paraIter (d + 1) (.lolli A B)) (.lamLin (paraIter (d + 1) A)
        (.para [.inr (.var 1), .inr (.var 0)]
          (.appLin (.appLin (seqPara A B d) (.var 0)) (.var 1))))

private theorem substLin0_appLin (u f a : DLALTerm) :
    substLin0 u (.appLin f a) = .appLin (substLin0 u f) (substLin0 u a) := rfl

private theorem substLin0_var0 (u : DLALTerm) : substLin0 u (.var 0) = u := rfl

private theorem substLin0_var1 (u : DLALTerm) : substLin0 u (.var 1) = .var 0 := rfl

/-- `seqPara A B d` has closed type `§^d (A ⊸ B) ⊸ §^d A ⊸ §^d B`. -/
theorem seqPara_hasType (A B : DLALType) :
    ∀ d : Nat, HasDLALType [] [] (seqPara A B d)
      (.lolli (paraIter d (.lolli A B)) (.lolli (paraIter d A) (paraIter d B)))
  | 0 => .lamLin (.lamLin (.appLin (.cons (.right A) (.cons (.left (.lolli A B)) .nil))
      (.var rfl) (.var rfl)))
  | d + 1 => by
      refine .lamLin (.lamLin (.para (Bs := [paraIter d (.lolli A B), paraIter d A]) ?_ ?_))
      · exact .consLin (.cons (.right _) (.cons (.left _) .nil)) (.var rfl)
          (.consLin (.cons (.left _) (.cons .none .nil)) (.var rfl) .nil)
      · exact .appLin (.cons (.left _) (.cons (.right _) .nil))
          (.appLin (.cons (.right _) (.cons .none .nil))
            (HasDLALType.weaken_empty (seqPara_hasType A B d)) (.var rfl))
          (.var rfl)

/-- Evaluation of `seqPara` across `ParaVal` levels. -/
theorem seqPara_eval (A B : DLALType) :
    ∀ (d : Nat) {P Q : DLALTerm → Prop} {tf tx : DLALTerm},
      ParaVal d (fun fn => linScoped 0 fn = true ∧ ∀ x, linScoped 0 x = true → P x → ParaVal 0 Q (.appLin fn x)) tf →
      ParaVal d P tx →
      ParaVal d Q (.appLin (.appLin (seqPara A B d) tf) tx)
  | 0, P, Q, tf, tx, ⟨fn, htf, hscf, hfn⟩, ⟨x, htx, hscx, hx⟩ => by
      have h1 : DLALSteps (.appLin (.appLin (seqPara A B 0) tf) tx)
          (.appLin (.appLin (seqPara A B 0) fn) x) :=
        dlalSteps_appLin (dlalSteps_appLinR htf) htx
      have hb1 : DLALSteps (.appLin (.appLin (seqPara A B 0) fn) x)
          (.appLin (.lamLin A (.appLin (renLin Nat.succ fn) (.var 0))) x) :=
        dlalSteps_appLinL (.single (.step0 .betaLin))
      have hsub : substLin0 x (.appLin (renLin Nat.succ fn) (.var 0)) = .appLin fn x := by
        rw [substLin0_appLin, substLin0_renLin_succ, substLin0_var0]
      have hb2 : DLALSteps (.appLin (.lamLin A (.appLin (renLin Nat.succ fn) (.var 0))) x)
          (.appLin fn x) := hsub ▸ .single (.step0 .betaLin)
      exact paraVal_back ((h1.trans hb1).trans hb2) (hfn.2 x hscx hx)
  | d + 1, P, Q, tf, tx, ⟨uf, htf, hscf, huf⟩, ⟨ux, htx, hscx, hux⟩ => by
      have hsd := (closed_scoped (seqPara_hasType A B d)).1
      have hsuf : linScoped 0 (.para [] uf) = true := by simpa [linScoped, linScopedArgs] using hscf
      have h1 : DLALSteps (.appLin (.appLin (seqPara A B (d + 1)) tf) tx)
          (.appLin (.appLin (seqPara A B (d + 1)) (.para [] uf)) (.para [] ux)) :=
        dlalSteps_appLin (dlalSteps_appLinR htf) htx
      have hsub1 : substLin0 (.para [] uf)
          (.lamLin (paraIter (d + 1) A)
            (.para [.inr (.var 1), .inr (.var 0)]
              (.appLin (.appLin (seqPara A B d) (.var 0)) (.var 1)))) =
          .lamLin (paraIter (d + 1) A)
            (.para [.inr (.para [] uf), .inr (.var 0)]
              (.appLin (.appLin (seqPara A B d) (.var 0)) (.var 1))) := rfl
      have hb1 : DLALSteps (.appLin (.appLin (seqPara A B (d + 1)) (.para [] uf)) (.para [] ux))
          (.appLin (.lamLin (paraIter (d + 1) A) (.para [.inr (.para [] uf), .inr (.var 0)]
            (.appLin (.appLin (seqPara A B d) (.var 0)) (.var 1)))) (.para [] ux)) :=
        dlalSteps_appLinL (hsub1 ▸ .single (.step0 .betaLin))
      have hsub2 : substLin0 (.para [] ux)
          (.para [.inr (.para [] uf), .inr (.var 0)]
            (.appLin (.appLin (seqPara A B d) (.var 0)) (.var 1))) =
          .para [.inr (.para [] uf), .inr (.para [] ux)]
            (.appLin (.appLin (seqPara A B d) (.var 0)) (.var 1)) := by
        change DLALTerm.para [.inr (substLin0 (.para [] ux) (.para [] uf)), .inr (.para [] ux)]
            (.appLin (.appLin (seqPara A B d) (.var 0)) (.var 1)) = _
        rw [substLin0_closed hsuf]
      have hb2 : DLALSteps (.appLin (.lamLin (paraIter (d + 1) A) (.para [.inr (.para [] uf), .inr (.var 0)]
            (.appLin (.appLin (seqPara A B d) (.var 0)) (.var 1)))) (.para [] ux))
          (.para [.inr (.para [] uf), .inr (.para [] ux)]
            (.appLin (.appLin (seqPara A B d) (.var 0)) (.var 1))) :=
        hsub2 ▸ .single (.step0 .betaLin)
      have hm1 : DLALSteps (.para [.inr (.para [] uf), .inr (.para [] ux)]
            (.appLin (.appLin (seqPara A B d) (.var 0)) (.var 1)))
          (.para [.inr (.para [] ux)]
            (.appLin (.appLin (seqPara A B d) uf) (.var 0))) := by
        have hm := Step0.betaParaPara [] [] uf [.inr (.para [] ux)]
          (.appLin (.appLin (seqPara A B d) (.var 0)) (.var 1))
        simp only [List.nil_append, List.length_nil, paraMergeLin_zero_zero,
          substLin0_appLin, substLin0_appLin, substLin0_closed hsd, substLin0_var0, substLin0_var1] at hm
        exact .single (.step0 hm)
      have hm2 : DLALSteps (.para [.inr (.para [] ux)]
            (.appLin (.appLin (seqPara A B d) uf) (.var 0)))
          (.para [] (.appLin (.appLin (seqPara A B d) uf) ux)) := by
        have hm := Step0.betaParaPara [] [] ux [] (.appLin (.appLin (seqPara A B d) uf) (.var 0))
        rw [List.nil_append, List.length_nil, paraMergeLin_zero_zero,
          substLin0_appLin, substLin0_appLin, substLin0_closed hsd, substLin0_closed hscf, substLin0_var0] at hm
        exact .single (.step0 hm)
      have hsc_res : linScoped 0 (.appLin (.appLin (seqPara A B d) uf) ux) = true := by
        simp only [linScoped, Bool.and_eq_true]; exact ⟨⟨hsd, hscf⟩, hscx⟩
      exact ⟨.appLin (.appLin (seqPara A B d) uf) ux,
        (((h1.trans hb1).trans hb2).trans hm1).trans hm2, hsc_res,
        seqPara_eval A B d huf hux⟩

private theorem isDLALNormal_buildWordChainDLAL (i n : Nat) :
    IsDLALNormal (buildWordChainDLAL i n) := by
  induction n generalizing i with
  | zero => intro t' hs; cases hs with | step0 h0 => cases h0
  | succ k ih =>
      intro t' hs
      cases hs with
      | step0 h0 => cases h0
      | appLinL hs' => cases hs' with | step0 h0 => cases h0
      | appLinR hs' => exact ih (i + 1) _ hs'

private theorem isDLALNormal_para_of_no_inr :
    ∀ (args : List (Sum Nat DLALTerm)) (b : DLALTerm),
      (∀ u, Sum.inr u ∉ args) → IsDLALNormal b → IsDLALNormal (.para args b) := by
  intro args b hno hb t' hs
  cases hs with
  | step0 h0 =>
      cases h0 with
      | betaParaPara pre argsU bu post _ => exact hno (.para argsU bu) (by simp)
  | paraArg _ => exact hno _ (by simp only [List.mem_append, List.mem_cons]; exact Or.inr (Or.inl rfl))
  | paraBody hs' => exact hb _ hs'

/-- Every canonical Church binary word `encodeDLALWord w` is a `DLAL` normal form. -/
theorem isDLALNormal_encodeDLALWord (w : Word) : IsDLALNormal (encodeDLALWord w) := by
  intro t' hs
  cases hs with
  | step0 h0 => cases h0
  | tLam hs => cases hs with
    | step0 h0 => cases h0
    | lamImp hs => cases hs with
      | step0 h0 => cases h0
      | lamImp hs =>
          refine isDLALNormal_para_of_no_inr _ _ (fun u hu => ?_) (fun t'' hs'' => ?_) _ hs
          · rcases List.mem_map.mp hu with ⟨b, _, hb⟩; cases b <;> cases hb
          · cases hs'' with
            | step0 h0 => cases h0
            | lamLin hs''' => exact isDLALNormal_buildWordChainDLAL 0 w.length _ hs'''

/-- Every `paraWordDLAL d w = paraIterTerm d (encodeDLALWord w)` is a `DLAL` normal form. -/
theorem isDLALNormal_paraWordDLAL (d : Nat) (w : Word) : IsDLALNormal (paraWordDLAL d w) := by
  induction d with
  | zero => exact isDLALNormal_encodeDLALWord w
  | succ k ih => exact isDLALNormal_para_of_no_inr [] _ (fun _ h => by simp at h) ih

/-! ## Section 2: Finite Selectors, Pairs, `!`-Combinators, Polynomial Clocks, & Word Duplicators -/

/-- Wrap nested linear `lamLin` abstractions around `b`. -/
def wrapLinLams : List DLALType → DLALTerm → DLALTerm
  | [], b => b
  | A :: As, b => .lamLin A (wrapLinLams As b)

/-- Fold left-nested linear applications `appLin` over `args`. -/
def appLinArgs : DLALTerm → List DLALTerm → DLALTerm
  | f, [] => f
  | f, a :: as => appLinArgs (.appLin f a) as

/-- Multi-argument linear function type `As[0] ⊸ ... ⊸ C`. -/
def lolliArrows : List DLALType → DLALType → DLALType
  | [], C => C
  | A :: As, C => .lolli A (lolliArrows As C)

/-- Type-level check: `wrapLinLams` preserves typing across `As`. -/
theorem wrapLinLams_hasType {Γ : ImpCtx} :
    ∀ (As : List DLALType) {Δ : LinCtx} {b : DLALTerm} {C : DLALType},
      HasDLALType Γ (As.reverse.map some ++ Δ) b C →
      HasDLALType Γ Δ (wrapLinLams As b) (lolliArrows As C)
  | [], _, _, _, hb => hb
  | A :: As, Δ, b, C, hb =>
      .lamLin (wrapLinLams_hasType As (by simpa [List.reverse_cons, List.append_assoc] using hb))

/-- Typing for `appLinArgs f args` when `f` has `Γ ; Δ` and all `args` are closed (`[] ; []`). -/
theorem appLinArgs_closed_hasType {Γ : ImpCtx} {Δ : LinCtx} {f : DLALTerm} {C : DLALType}
    (args : List DLALTerm) (As : List DLALType)
    (hf : HasDLALType Γ Δ f (lolliArrows As C))
    (hargs : args.length = As.length)
    (htys : ∀ i (hi : i < args.length), HasDLALType [] [] args[i] (As[i]'(hargs ▸ hi))) :
    HasDLALType Γ Δ (appLinArgs f args) C := by
  induction args generalizing f As with
  | nil =>
      cases As with
      | nil => exact hf
      | cons _ _ => simp at hargs
  | cons a rest ih =>
      cases As with
      | nil => simp at hargs
      | cons A As' =>
          have h0 : HasDLALType Γ (List.replicate Δ.length none) a A :=
            HasDLALType.weaken_empty (htys 0 (by simp))
          have hfa : HasDLALType Γ Δ (.appLin f a) (lolliArrows As' C) :=
            .appLin (ctxSplit_none_right Δ) hf h0
          exact ih As' hfa (by simpa using hargs) fun i hi => htys (i + 1) (by simp; omega)

private theorem dlalSteps_appLinArgsL {f f' : DLALTerm} (h : DLALSteps f f') :
    ∀ args, DLALSteps (appLinArgs f args) (appLinArgs f' args)
  | [] => h
  | _a :: rest => dlalSteps_appLinArgsL (dlalSteps_appLinL h) rest

private theorem ite_pos' {P : Prop} [Decidable P] {α : Type _} {a b : α} (h : P) :
    (if P then a else b) = a := by simp [h]

private theorem ite_neg' {P : Prop} [Decidable P] {α : Type _} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by simp [h]

private def revSlot (args : List DLALTerm) (i : Nat) : DLALTerm :=
  if i < args.length then (args[args.length - 1 - i]?).getD (.var 0) else .var (i - args.length)

private theorem substLin_wrapLinLams (As : List DLALType) (σ : Nat → DLALTerm) (body : DLALTerm) :
    substLin σ (wrapLinLams As body) = wrapLinLams As (substLin (liftLinSubst As.length σ) body) := by
  induction As generalizing σ with
  | nil =>
      refine substLin_congr_all.1 body _ _ fun i => ?_
      simp only [List.length_nil, liftLinSubst]
      rw [ite_neg' (Nat.not_lt_zero i), Nat.sub_zero]
      exact ((renLin_congr_all.1 _ _ id fun _ => rfl).trans (renLin_id_all.1 _)).symm
  | cons A As' ih =>
      simp only [wrapLinLams, substLin, ih, List.length_cons]
      refine congrArg (DLALTerm.lamLin A) (congrArg (wrapLinLams As') (substLin_congr_all.1 body _ _ fun x => ?_))
      simp only [liftLinSubst]
      by_cases h1 : x < As'.length
      · have h2 : x < As'.length + 1 := by omega
        rw [ite_pos' h1, ite_pos' h2]
      · rw [ite_neg' h1]
        by_cases h2 : x < As'.length + 1
        · have hx : x = As'.length := by omega
          subst hx
          rw [ite_pos' h2, Nat.sub_self, ite_pos' Nat.zero_lt_one]
          simp [renLin]
        · have hsub : x - As'.length = (x - As'.length - 1) + 1 := by omega
          have hge0 : ¬ x - As'.length - 1 + 1 < 1 := by omega
          have hm : x - As'.length - 1 = x - (As'.length + 1) := by omega
          rw [ite_neg' h2, hsub, ite_neg' hge0, Nat.add_sub_cancel, hm, renLin_comp_all.1]
          exact renLin_congr_all.1 _ _ _ fun _ => by omega

/-- `DLALSteps` multi-step beta for `appLinArgs (wrapLinLams As body) args` when `args` are closed (`linScoped 0`). -/
theorem appLinArgs_wrapLinLams_red :
    ∀ {As : List DLALType} {args : List DLALTerm} (body : DLALTerm),
      args.length = As.length →
      (∀ a ∈ args, linScoped 0 a = true) →
      DLALSteps (appLinArgs (wrapLinLams As body) args) (substLin (revSlot args) body)
  | [], [], body, _, _ => by
      have hcong : body = substLin (revSlot []) body := by
        refine (substLin_id_all.1 body).symm.trans (substLin_congr_all.1 body _ _ fun i => ?_)
        simp [revSlot]
      change DLALSteps body _
      rw [← hcong]
      exact Star.refl body
  | A :: As', a :: rest, body, hlen, hsc => by
      have hlen' : rest.length = As'.length := by simpa using hlen
      have hsa : linScoped 0 a = true := hsc a (by simp)
      have hsub_wrap :
          substLin0 a (wrapLinLams As' body) =
            wrapLinLams As' (substLin (liftLinSubst As'.length (fun | 0 => a | n + 1 => .var n)) body) :=
        substLin_wrapLinLams As' _ body
      have h1 : DLALSteps (appLinArgs (.appLin (.lamLin A (wrapLinLams As' body)) a) rest)
          (appLinArgs (substLin0 a (wrapLinLams As' body)) rest) :=
        dlalSteps_appLinArgsL (.single (.step0 .betaLin)) rest
      have ih := appLinArgs_wrapLinLams_red
        (substLin (liftLinSubst As'.length (fun | 0 => a | n + 1 => .var n)) body)
        hlen' (fun x hx => hsc x (by simp [hx]))
      rw [hsub_wrap] at h1
      refine h1.trans (ih.trans ?_)
      rw [substLin_comp_all.1]
      have hcong :
          substLin (fun i =>
            substLin (revSlot rest) (liftLinSubst As'.length (fun | 0 => a | n + 1 => .var n) i)) body =
            substLin (revSlot (a :: rest)) body := by
        refine substLin_congr_all.1 body _ _ fun i => ?_
        by_cases hi : i < As'.length
        · have hi1 : i < rest.length := hlen' ▸ hi
          have hi2 : i < (a :: rest).length := by simp; omega
          have hidx : (a :: rest).length - 1 - i = (rest.length - 1 - i) + 1 := by simp; omega
          dsimp only [liftLinSubst]
          rw [ite_pos' hi]
          change revSlot rest i = revSlot (a :: rest) i
          dsimp only [revSlot]
          rw [ite_pos' hi1, ite_pos' hi2, hidx, List.getElem?_cons_succ]
        · by_cases heq : i = As'.length
          · subst heq
            have hi2 : As'.length < (a :: rest).length := by simp [hlen']
            have hidx : (a :: rest).length - 1 - As'.length = 0 := by simp [hlen']
            change substLin (revSlot rest) (if As'.length < As'.length then .var As'.length else
              renLin (· + As'.length) (match As'.length - As'.length with | 0 => a | n + 1 => .var n)) =
              revSlot (a :: rest) As'.length
            rw [ite_neg' (Nat.lt_irrefl _), Nat.sub_self]
            change substLin (revSlot rest) (renLin (· + As'.length) a) = revSlot (a :: rest) As'.length
            rw [renLin_zero hsa, substLin_zero hsa]
            simp only [revSlot, ite_pos' hi2, hidx, List.getElem?_cons_zero, Option.getD_some]
          · have hi2 : ¬ i < (a :: rest).length := by simp [hlen']; omega
            have hsub : i - As'.length = (i - As'.length - 1) + 1 := by omega
            have hdiff : ¬ (i - As'.length - 1) + As'.length < rest.length := by omega
            change substLin (revSlot rest) (if i < As'.length then .var i else
              renLin (· + As'.length) (match i - As'.length with | 0 => a | n + 1 => .var n)) =
              revSlot (a :: rest) i
            rw [ite_neg' hi, hsub]
            change revSlot rest ((i - As'.length - 1) + As'.length) = revSlot (a :: rest) i
            dsimp only [revSlot]
            rw [ite_neg' hdiff, ite_neg' hi2]
            exact congrArg DLALTerm.var (by simp [hlen']; omega)
      rw [hcong]
      exact Star.refl _

/-- Linear identity `idDLAL A : A ⊸ A`. -/
def idDLAL (A : DLALType) : DLALTerm := .lamLin A (.var 0)

/-- `idDLAL A` has closed type `A ⊸ A`. -/
theorem idDLAL_hasType (A : DLALType) : HasDLALType [] [] (idDLAL A) (.lolli A A) :=
  .lamLin (.var rfl)

/-- Reduction for `idDLAL A x →* x`. -/
theorem idDLAL_red (A : DLALType) (x : DLALTerm) :
    DLALSteps (.appLin (idDLAL A) x) x :=
  .single (.step0 .betaLin)

/-- `tySubstTerm` preserves `idDLAL A`. -/
theorem tySubstTerm_idDLAL (σ : Nat → DLALType) (A : DLALType) :
    tySubstTerm σ (idDLAL A) = idDLAL (substTy σ A) := rfl

/-- Linear pair constructor `pairDLALTerm A B a b : A ⊗ B` for closed `a : A`, `b : B`. -/
def pairDLALTerm (A B : DLALType) (a b : DLALTerm) : DLALTerm :=
  .tLam (.lamLin (.lolli (tyShift A) (.lolli (tyShift B) (.tvar 0)))
    (.appLin (.appLin (.var 0) (tyShiftTerm a)) (tyShiftTerm b)))

/-- `pairDLALTerm A B a b` has closed type `tensorDLALTy A B` when `a : A` and `b : B` are closed. -/
theorem pairDLALTerm_hasType {A B : DLALType} {a b : DLALTerm}
    (ha : HasDLALType [] [] a A) (hb : HasDLALType [] [] b B) :
    HasDLALType [] [] (pairDLALTerm A B a b) (tensorDLALTy A B) := by
  have ha' : HasDLALType [] [none] (tyShiftTerm a) (tyShift A) :=
    HasDLALType.weaken_empty (by simpa [tyShiftTerm, tyShift] using hasDLALType_tyRename Nat.succ ha)
  have hb' : HasDLALType [] [none] (tyShiftTerm b) (tyShift B) :=
    HasDLALType.weaken_empty (by simpa [tyShiftTerm, tyShift] using hasDLALType_tyRename Nat.succ hb)
  refine .tLam (.lamLin (.appLin (.cons (.left _) .nil)
    (.appLin (.cons (.left _) .nil) (.var rfl) ha') hb'))

/-- Closed-term reduction of `pairDLALTerm A B a b` applied to continuation `k`. -/
theorem pairDLALTerm_red (A B C : DLALType) {a b : DLALTerm} (k : DLALTerm)
    (ha : linScoped 0 a = true) (hb : linScoped 0 b = true) :
    DLALSteps (.appLin (.tApp (pairDLALTerm A B a b) C) k) (.appLin (.appLin k a) b) := by
  have h1 : DLALSteps (.appLin (.tApp (pairDLALTerm A B a b) C) k)
      (.appLin (.lamLin (.lolli A (.lolli B C)) (.appLin (.appLin (.var 0) a) b)) k) := by
    have hta : tySubstTermTop C (tyShiftTerm a) = a := tySubstTermTop_tyShiftTerm_all.1 a C
    have htb : tySubstTermTop C (tyShiftTerm b) = b := tySubstTermTop_tyShiftTerm_all.1 b C
    have hsub :
        tySubstTermTop C
          (.lamLin (.lolli (tyShift A) (.lolli (tyShift B) (.tvar 0)))
            (.appLin (.appLin (.var 0) (tyShiftTerm a)) (tyShiftTerm b))) =
          .lamLin (.lolli A (.lolli B C)) (.appLin (.appLin (.var 0) a) b) := by
      change DLALTerm.lamLin (.lolli (substTyTop C (tyShift A)) (.lolli (substTyTop C (tyShift B)) C))
          (.appLin (.appLin (.var 0) (tySubstTermTop C (tyShiftTerm a)))
            (tySubstTermTop C (tyShiftTerm b))) = _
      rw [substTyTop_tyShift, substTyTop_tyShift, hta, htb]
    exact dlalSteps_appLinL (hsub ▸ .single (.step0 .betaForall))
  have h2 : DLALSteps (.appLin (.lamLin (.lolli A (.lolli B C)) (.appLin (.appLin (.var 0) a) b)) k)
      (.appLin (.appLin k a) b) := by
    have hsub : substLin0 k (.appLin (.appLin (.var 0) a) b) = .appLin (.appLin k a) b := by
      simp only [substLin0, substLin, substLin_zero ha, substLin_zero hb]
    exact hsub ▸ .single (.step0 .betaLin)
  exact h1.trans h2

private def lolliChainDLAL (A : DLALType) : Nat → DLALType
  | 0 => A
  | n + 1 => .lolli A (lolliChainDLAL A n)

private def unwrapForall : DLALType → DLALType
  | .forallTy A => A
  | A => A

private theorem lolliArrows_replicate (A : DLALType) :
    ∀ m : Nat, lolliArrows (List.replicate m A) A = lolliChainDLAL A m
  | 0 => rfl
  | m + 1 => congrArg (DLALType.lolli A) (lolliArrows_replicate A m)

private theorem finDLALTy_eq : ∀ m : Nat, finDLALTy m = .forallTy (lolliChainDLAL (.tvar 0) m) := by
  have h : ∀ m : Nat, unwrapForall (finDLALTy m) = lolliChainDLAL (.tvar 0) m := by
    intro m; induction m with
    | zero => rfl
    | succ k ih => exact congrArg (DLALType.lolli (.tvar 0)) ih
  intro m
  have hfa : finDLALTy m = .forallTy (unwrapForall (finDLALTy m)) := by cases m <;> rfl
  rw [hfa, h m]

private theorem substTyTop_lolliChainDLAL (C A : DLALType) :
    ∀ m : Nat, substTyTop C (lolliChainDLAL A m) = lolliChainDLAL (substTyTop C A) m
  | 0 => rfl
  | m + 1 => congrArg₂ DLALType.lolli rfl (substTyTop_lolliChainDLAL C A m)

private theorem tySubst_finDLALTy (σ : Nat → DLALType) (m : Nat) :
    substTy σ (finDLALTy m) = finDLALTy m := by
  rw [finDLALTy_eq]
  have h : ∀ n : Nat, substTy (liftTySubst σ) (lolliChainDLAL (.tvar 0) n) = lolliChainDLAL (.tvar 0) n := by
    intro n; induction n with
    | zero => rfl
    | succ k ih => exact congrArg₂ DLALType.lolli rfl ih
  exact congrArg DLALType.forallTy (h m)

/-- Canonical closed finite selector `finValDLAL n i : finDLALTy (max 1 n)` for `i < max 1 n`. -/
def finValDLAL (n i : Nat) : DLALTerm :=
  let m := max 1 n
  .tLam (wrapLinLams (List.replicate m (.tvar 0)) (.var (m - 1 - min i (m - 1))))

/-- `finValDLAL n i` has closed type `finDLALTy (max 1 n)`. -/
theorem finValDLAL_hasType (n i : Nat) :
    HasDLALType [] [] (finValDLAL n i) (finDLALTy (max 1 n)) := by
  let m := max 1 n
  have hm : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 n)
  have hidx : m - 1 - min i (m - 1) < m := by omega
  rw [finDLALTy_eq, ← lolliArrows_replicate]
  refine .tLam (wrapLinLams_hasType (List.replicate m (.tvar 0)) (.var ?_))
  simp only [List.map_nil, List.append_nil, List.reverse_replicate, List.map_replicate]
  rw [List.getElem?_replicate]
  dsimp only [m] at hidx ⊢
  rw [ite_pos' hidx]

/-- Closed eliminator `finCaseClosedDLAL n C br : finDLALTy (max 1 n) ⊸ C`. -/
def finCaseClosedDLAL (n : Nat) (C : DLALType) (br : Nat → DLALTerm) : DLALTerm :=
  let m := max 1 n
  .lamLin (finDLALTy m) (appLinArgs (.tApp (.var 0) C) (List.ofFn fun i : Fin m => br i.val))

/-- `finCaseClosedDLAL n C br` has closed type `finDLALTy (max 1 n) ⊸ C` whenever every branch
`br i` (`i < max 1 n`) has closed type `C`. -/
theorem finCaseClosedDLAL_hasType (n : Nat) (C : DLALType) (br : Nat → DLALTerm)
    (hbr : ∀ i < max 1 n, HasDLALType [] [] (br i) C) :
    HasDLALType [] [] (finCaseClosedDLAL n C br) (.lolli (finDLALTy (max 1 n)) C) := by
  let m := max 1 n
  refine .lamLin ?_
  have ht : HasDLALType [] [some (finDLALTy m)] (.tApp (.var 0) C) (lolliArrows (List.replicate m C) C) := by
    have h0 := @HasDLALType.var [] [some (finDLALTy m)] 0 (finDLALTy m) rfl
    rw [finDLALTy_eq] at h0
    have hta := HasDLALType.tApp h0 (B := C)
    rw [substTyTop_lolliChainDLAL] at hta
    change HasDLALType [] [some (.forallTy (lolliChainDLAL (.tvar 0) m))] (.tApp (.var 0) C)
      (lolliChainDLAL C m) at hta
    rw [← finDLALTy_eq, ← lolliArrows_replicate C m] at hta
    exact hta
  refine appLinArgs_closed_hasType (List.ofFn fun i : Fin m => br i.val) (List.replicate m C) ht
    (by simp [m]) fun i hi => ?_
  simp only [List.getElem_ofFn, List.getElem_replicate]
  exact hbr i (by simpa [m] using hi)

private theorem substLin0_appLinArgs_closed (u f : DLALTerm) :
    ∀ as : List DLALTerm,
      (∀ a ∈ as, linScoped 0 a = true) →
      substLin0 u (appLinArgs f as) = appLinArgs (substLin0 u f) as
  | [], _ => rfl
  | x :: xs, h => by
      have hx : linScoped 0 x = true := h x (by simp)
      have hxs : ∀ a ∈ xs, linScoped 0 a = true := fun a ha => h a (by simp [ha])
      simp only [appLinArgs]
      rw [substLin0_appLinArgs_closed u (.appLin f x) xs hxs, substLin0_appLin, substLin0_closed hx]

/-- Closed reduction for `finCaseClosedDLAL n C br (finValDLAL n i) →* br i` when `i < max 1 n`. -/
theorem finCaseClosedDLAL_red (n i : Nat) (C : DLALType) (br : Nat → DLALTerm)
    (hi : i < max 1 n) (hbr : ∀ j < max 1 n, linScoped 0 (br j) = true) :
    DLALSteps (.appLin (finCaseClosedDLAL n C br) (finValDLAL n i)) (br i) := by
  let m := max 1 n
  let args := List.ofFn fun j : Fin m => br j.val
  have hargs_sc : ∀ a ∈ args, linScoped 0 a = true := by
    intro a ha; rcases List.mem_ofFn.mp ha with ⟨j, rfl⟩; exact hbr j.val j.isLt
  have h1 : DLALSteps (.appLin (finCaseClosedDLAL n C br) (finValDLAL n i))
      (appLinArgs (.tApp (finValDLAL n i) C) args) := by
    have hsub : substLin0 (finValDLAL n i) (appLinArgs (.tApp (.var 0) C) args) =
        appLinArgs (.tApp (finValDLAL n i) C) args :=
      substLin0_appLinArgs_closed (finValDLAL n i) (.tApp (.var 0) C) args hargs_sc
    exact hsub ▸ .single (.step0 .betaLin)
  have hsubty :
      tySubstTermTop C (wrapLinLams (List.replicate m (.tvar 0)) (.var (m - 1 - min i (m - 1)))) =
        wrapLinLams (List.replicate m C) (.var (m - 1 - min i (m - 1))) := by
    have hgen : ∀ k : Nat, ∀ σ : Nat → DLALType, σ 0 = C →
        tySubstTerm σ (wrapLinLams (List.replicate k (.tvar 0)) (.var (m - 1 - min i (m - 1)))) =
          wrapLinLams (List.replicate k C) (.var (m - 1 - min i (m - 1))) := by
      intro k σ h0; induction k with
      | zero => rfl
      | succ k ihk => simp [List.replicate_succ, wrapLinLams, tySubstTerm, substTy, h0, ihk]
    exact hgen m _ rfl
  have h2 : DLALSteps (appLinArgs (.tApp (finValDLAL n i) C) args)
      (appLinArgs (wrapLinLams (List.replicate m C) (.var (m - 1 - min i (m - 1)))) args) :=
    dlalSteps_appLinArgsL (hsubty ▸ .single (.step0 .betaForall)) args
  have h3 := @appLinArgs_wrapLinLams_red (List.replicate m C) args (.var (m - 1 - min i (m - 1)))
    (by simp [args, m]) hargs_sc
  have hmin : min i (m - 1) = i := Nat.min_eq_left (by omega)
  have hlt : m - 1 - i < args.length := by simp [args]; omega
  have hltm : m - 1 - min i (m - 1) < args.length := by simp [hmin]; exact hlt
  have hidxm : args.length - 1 - (m - 1 - min i (m - 1)) = i := by simp [args, hmin]; omega
  have hres : substLin (revSlot args) (.var (m - 1 - min i (m - 1))) = br i := by
    change revSlot args (m - 1 - min i (m - 1)) = br i
    simp only [revSlot, ite_pos' hltm, hidxm, args, List.getElem?_ofFn]
    exact by
      by_cases h : i < m
      · simp [h]
      · exact False.elim (h hi)
  exact h1.trans (h2.trans (hres ▸ h3))

/-- Numeric encoding `0, 1, 2` of `BinaryMachine.Symbol` (`none`, `some false`, `some true`). -/
def symToNatDLAL : BinaryMachine.Symbol → Nat
  | none => 0
  | some false => 1
  | some true => 2

/-- Closed `symDLALTy` representation of a tape symbol `BinaryMachine.Symbol`. -/
def symValDLAL (s : BinaryMachine.Symbol) : DLALTerm := finValDLAL 3 (symToNatDLAL s)

/-- `symToNatDLAL s < 3` for every symbol `s`. -/
theorem symToNatDLAL_lt (s : BinaryMachine.Symbol) : symToNatDLAL s < 3 := by
  cases s with | none => decide | some b => cases b <;> decide

/-- `symValDLAL s` has closed type `symDLALTy`. -/
theorem symValDLAL_hasType (s : BinaryMachine.Symbol) : HasDLALType [] [] (symValDLAL s) symDLALTy :=
  finValDLAL_hasType 3 (symToNatDLAL s)

/-- Closed linear introduction for `bangDLALTy A := ∀ β. (A ⇒ β) ⊸ β` from closed `v : A`. -/
def promoteDLAL (A : DLALType) (v : DLALTerm) : DLALTerm :=
  .tLam (.lamLin (.imp (tyShift A) (.tvar 0)) (.appImp (.var 0) none (tyShiftTerm v)))

/-- `promoteDLAL A v` has closed type `bangDLALTy A` when `v` has closed type `A`. -/
theorem promoteDLAL_hasType {A : DLALType} {v : DLALTerm} (hv : HasDLALType [] [] v A) :
    HasDLALType [] [] (promoteDLAL A v) (bangDLALTy A) :=
  .tLam (.lamLin (.appImp (.var rfl)
    (.closed (by simpa [tyShiftTerm, tyShift] using hasDLALType_tyRename Nat.succ hv))))

/-- Open intuitionistic-variable coercion `impVarToBang A : [A] ; [] ⊢ !A`. -/
def impVarToBang (A : DLALType) : DLALTerm :=
  .tLam (.lamLin (.imp (tyShift A) (.tvar 0)) (.appImp (.var 0) (some 0) (.var 0)))

/-- `impVarToBang A` has intuitionistically-open type `[A] ; [] ⊢ !A`. -/
theorem impVarToBang_hasType (A : DLALType) :
    HasDLALType [A] [] (impVarToBang A) (bangDLALTy A) :=
  .tLam (.lamLin (.appImp (.var rfl) (.cap rfl (.var rfl))))

/-- Semantic specification for `!A` (`RepresentsBangDLAL P t`): applying `t [C] k` to any
closed continuation `k` yields `.appImp k none u` for a closed `u` satisfying `P u`. -/
def RepresentsBangDLAL (P : DLALTerm → Prop) (t : DLALTerm) : Prop :=
  ∀ (C : DLALType) (k : DLALTerm), linScoped 0 k = true → impScoped 0 k = true →
    ∃ u, DLALSteps (.appLin (.tApp t C) k) (.appImp k none u) ∧
      linScoped 0 u = true ∧ impScoped 0 u = true ∧ P u

private theorem impScoped_renLin_zero :
    ∀ (t : DLALTerm) (k : Nat) (ρ : Nat → Nat), impScoped k (renLin ρ t) = impScoped k t := by
  refine (dlalTerm_inductWithArgs (P := fun t => ∀ k ρ, impScoped k (renLin ρ t) = impScoped k t)
    (Pargs := fun as => ∀ k ρ, impScopedArgs k (renLinArgs ρ as) = impScopedArgs k as)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).1
  · intro _ _ _; rfl
  · intro _ _ ih k ρ; exact ih k (liftRen 1 ρ)
  · intro _ _ ihf iha k ρ; simp [renLin, impScoped, ihf k ρ, iha k ρ]
  · intro _ _ ih k ρ; exact ih (k + 1) ρ
  · intro _ s _ ihf _ k ρ; simp [renLin, impScoped, ihf k ρ]
  · intro _ _ ihas _ k ρ; simp [renLin, impScoped, ihas k ρ]
  · intro _ ih k ρ; exact ih k ρ
  · intro _ _ ih k ρ; exact ih k ρ
  · intro _ _; rfl
  · intro _ _ ihas k ρ; simp [renLinArgs, impScopedArgs, ihas k ρ]
  · intro _ _ ihu ihas k ρ; simp [renLinArgs, impScopedArgs, ihu k ρ, ihas k ρ]

/-- `promoteDLAL A v` satisfies `RepresentsBangDLAL P` whenever `v` is closed and `P v`. -/
theorem promoteDLAL_spec (A : DLALType) {P : DLALTerm → Prop} {v : DLALTerm}
    (hsc : linScoped 0 v = true) (hisc : impScoped 0 v = true) (hp : P v) :
    RepresentsBangDLAL P (promoteDLAL A v) := by
  intro C k hkl hki
  refine ⟨v, ?_, hsc, hisc, hp⟩
  have hv_sub : tySubstTermTop C (tyShiftTerm v) = v := tySubstTermTop_tyShiftTerm_all.1 v C
  have hsub : tySubstTermTop C (.lamLin (.imp (tyShift A) (.tvar 0)) (.appImp (.var 0) none (tyShiftTerm v))) =
      .lamLin (.imp A C) (.appImp (.var 0) none v) := by
    change DLALTerm.lamLin (.imp (substTyTop C (tyShift A)) C)
      (.appImp (.var 0) none (tySubstTermTop C (tyShiftTerm v))) = _
    rw [substTyTop_tyShift, hv_sub]
  have h1 : DLALSteps (.appLin (.tApp (promoteDLAL A v) C) k)
      (.appLin (.lamLin (.imp A C) (.appImp (.var 0) none v)) k) :=
    dlalSteps_appLinL (hsub ▸ .single (.step0 .betaForall))
  have h2 : DLALSteps (.appLin (.lamLin (.imp A C) (.appImp (.var 0) none v)) k) (.appImp k none v) := by
    change DLALSteps (.appLin (.lamLin (.imp A C) (.appImp (.var 0) none v)) k)
      (substLin0 k (.appImp (.var 0) none v))
    exact .single (.step0 .betaLin)
  exact h1.trans h2

/-- Exponential duplication `dupBang A : !A ⊸ !A ⊗ !A`. -/
def dupBang (A : DLALType) : DLALTerm :=
  .lamLin (bangDLALTy A)
    (.appLin (.tApp (.var 0) (tensorDLALTy (bangDLALTy A) (bangDLALTy A)))
      (.lamImp A (pairDLALTerm (bangDLALTy A) (bangDLALTy A) (impVarToBang A) (impVarToBang A))))

/-- `dupBang A` has closed type `!A ⊸ !A ⊗ !A`. -/
theorem dupBang_hasType (A : DLALType) :
    HasDLALType [] [] (dupBang A) (.lolli (bangDLALTy A) (tensorDLALTy (bangDLALTy A) (bangDLALTy A))) := by
  refine .lamLin ?_
  have h0 : HasDLALType [] [some (bangDLALTy A)] (.tApp (.var 0) (tensorDLALTy (bangDLALTy A) (bangDLALTy A)))
      (.lolli (.imp A (tensorDLALTy (bangDLALTy A) (bangDLALTy A)))
        (tensorDLALTy (bangDLALTy A) (bangDLALTy A))) := by
    have hv := @HasDLALType.var [] [some (bangDLALTy A)] 0 (bangDLALTy A) rfl
    have hta := HasDLALType.tApp hv (B := tensorDLALTy (bangDLALTy A) (bangDLALTy A))
    change HasDLALType [] [some (bangDLALTy A)] (.tApp (.var 0) _)
      (.lolli (.imp (substTyTop _ (tyShift A)) _) _) at hta
    rwa [substTyTop_tyShift] at hta
  refine .appLin (.cons (.left _) .nil) h0 ?_
  refine HasDLALType.weaken_empty (t := .lamImp A
      (pairDLALTerm (bangDLALTy A) (bangDLALTy A) (impVarToBang A) (impVarToBang A))) ?_
  refine .lamImp ?_
  have himp : HasDLALType [tyShift A] [] (tyShiftTerm (impVarToBang A)) (tyShift (bangDLALTy A)) := by
    simpa [tyShiftTerm, tyShift] using hasDLALType_tyRename Nat.succ (impVarToBang_hasType A)
  refine .tLam (.lamLin (.appLin (.cons (.left _) .nil)
    (.appLin (.cons (.left _) .nil) (.var rfl)
      (hasDLALType_weakenLin.1 himp (fun _ _ h => by simp at h)))
    (hasDLALType_weakenLin.1 himp (fun _ _ h => by simp at h))))

/-- Coercion from `!A` to `§ A`: `coerceBangToPara A : !A ⊸ § A`. -/
def coerceBangToPara (A : DLALType) : DLALTerm :=
  .lamLin (bangDLALTy A) (.appLin (.tApp (.var 0) (.para A)) (.lamImp A (.para [.inl 0] (.var 0))))

/-- `coerceBangToPara A` has closed type `!A ⊸ § A`. -/
theorem coerceBangToPara_hasType (A : DLALType) :
    HasDLALType [] [] (coerceBangToPara A) (.lolli (bangDLALTy A) (.para A)) := by
  refine .lamLin ?_
  have h0 : HasDLALType [] [some (bangDLALTy A)] (.tApp (.var 0) (.para A))
      (.lolli (.imp A (.para A)) (.para A)) := by
    have hv := @HasDLALType.var [] [some (bangDLALTy A)] 0 (bangDLALTy A) rfl
    have hta := HasDLALType.tApp hv (B := .para A)
    change HasDLALType [] [some (bangDLALTy A)] (.tApp (.var 0) (.para A))
      (.lolli (.imp (substTyTop (.para A) (tyShift A)) (.para A)) (.para A)) at hta
    rwa [substTyTop_tyShift] at hta
  exact .appLin (.cons (.left _) .nil) h0 (.lamImp (.para (.consImp rfl .nil) (.var rfl)))

/-- Functorial lift across `!`: given `u : [] ; [some B] ⊢ A`, `mapBang A B u : !B ⊸ !A`. -/
def mapBang (A B : DLALType) (u : DLALTerm) : DLALTerm :=
  .lamLin (bangDLALTy B)
    (.tLam (.lamLin (.imp (tyShift A) (.tvar 0))
      (.appLin (.tApp (.var 1) (.tvar 0))
        (.lamImp (tyShift B) (.appImp (.var 0) (some 0) (tyShiftTerm u))))))

/-- `mapBang A B u` has closed type `!B ⊸ !A` when `HasDLALType [] [some B] u A`. -/
theorem mapBang_hasType {A B : DLALType} {u : DLALTerm} (hu : HasDLALType [] [some B] u A) :
    HasDLALType [] [] (mapBang A B u) (.lolli (bangDLALTy B) (bangDLALTy A)) := by
  refine .lamLin (.tLam (.lamLin ?_))
  simp only [List.map_cons, List.map_nil, Option.map_some]
  have hshiftB : tyShift (bangDLALTy B) = bangDLALTy (tyShift B) := by
    simp only [tyShift, renTy, bangDLALTy, liftTyRen]
    refine congrArg DLALType.forallTy (congrArg₂ DLALType.lolli
      (congrArg₂ DLALType.imp ?_ rfl) rfl)
    rw [renTy_comp, renTy_comp]
    exact renTy_congr (fun _ => by simp [liftTyRen]) B
  have hv1 : HasDLALType [] [none, some (tyShift (bangDLALTy B))]
      (.var 1) (bangDLALTy (tyShift B)) := by
    rw [hshiftB]; exact .var rfl
  have hta := HasDLALType.tApp hv1 (B := .tvar 0)
  change HasDLALType [] [none, some (tyShift (bangDLALTy B))] (.tApp (.var 1) (.tvar 0))
      (.lolli (.imp (substTyTop (.tvar 0) (tyShift (tyShift B))) (.tvar 0)) (.tvar 0)) at hta
  rw [substTyTop_tyShift] at hta
  have hu' : HasDLALType [] [some (tyShift B)] (tyShiftTerm u) (tyShift A) := by
    simpa [tyShiftTerm, tyShift] using hasDLALType_tyRename Nat.succ hu
  refine .appLin (.cons (.right _) (.cons (.left _) .nil)) hta (.lamImp ?_)
  exact .appImp (.var rfl) (.cap rfl hu')

private theorem tyRenameTerm_congr_all :
    (∀ t ξ₁ ξ₂, (∀ x, ξ₁ x = ξ₂ x) → tyRenameTerm ξ₁ t = tyRenameTerm ξ₂ t) ∧
    (∀ as ξ₁ ξ₂, (∀ x, ξ₁ x = ξ₂ x) → tyRenameTermArgs ξ₁ as = tyRenameTermArgs ξ₂ as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _; rfl
  · intro A b ih ξ₁ ξ₂ h; simp [tyRenameTerm, renTy_congr h, ih _ _ h]
  · intro _ _ ihf iha ξ₁ ξ₂ h; simp [tyRenameTerm, ihf _ _ h, iha _ _ h]
  · intro A b ih ξ₁ ξ₂ h; simp [tyRenameTerm, renTy_congr h, ih _ _ h]
  · intro _ _ _ ihf iha ξ₁ ξ₂ h; simp [tyRenameTerm, ihf _ _ h, iha _ _ h]
  · intro _ _ ihas ihb ξ₁ ξ₂ h; simp [tyRenameTerm, ihas _ _ h, ihb _ _ h]
  · intro b ih ξ₁ ξ₂ h
    refine congrArg DLALTerm.tLam (ih _ _ fun x => ?_)
    simp only [liftTyRen]; split <;> simp [h]
  · intro _ B ih ξ₁ ξ₂ h; simp [tyRenameTerm, renTy_congr h, ih _ _ h]
  · intro ξ₁ ξ₂ _; rfl
  · intro _ _ ihas ξ₁ ξ₂ h; simp [tyRenameTermArgs, ihas _ _ h]
  · intro _ _ ihu ihas ξ₁ ξ₂ h; simp [tyRenameTermArgs, ihu _ _ h, ihas _ _ h]

/-- Intuitionistic variables scoped strictly below `k` are preserved by `substImp k`. -/
theorem substImp_zero_all :
    (∀ t k s arg, impScoped k t = true → substImp k s arg t = t) ∧
    (∀ as k s arg, impScopedArgs k as = true → (substImpPara k s arg as).1 = as) := by
  have hgen :
      (∀ t k s arg, impScoped k t = true → substImp k s arg t = t) ∧
      (∀ as k s arg, impScopedArgs k as = true →
        (substImpPara k s arg as).1 = as ∧ ∀ i, (substImpPara k s arg as).2 i = .var i) := by
    refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro _ _ _ _ _; rfl
    · intro A b ih k s arg hsc; exact congrArg (DLALTerm.lamLin A) (ih k s arg hsc)
    · intro _ _ ihf iha k s arg hsc
      simp only [impScoped, Bool.and_eq_true] at hsc
      simp [substImp, ihf k s arg hsc.1, iha k s arg hsc.2]
    · intro A b ih k s arg hsc; exact congrArg (DLALTerm.lamImp A) (ih (k + 1) (s.map Nat.succ) arg hsc)
    · intro f src a ihf _ k s arg hsc
      cases src with
      | none =>
          simp only [impScoped, Bool.and_eq_true] at hsc
          simp [substImp, ihf k s arg hsc.1.1]
      | some j =>
          simp only [impScoped, decide_eq_true_eq, Bool.and_eq_true] at hsc
          have hj : j ≠ k := by omega
          simp [substImp, hj, hsc.1.2, ihf k s arg hsc.1.1]
    · intro args b ihas _ k s arg hsc
      simp only [impScoped, Bool.and_eq_true] at hsc
      obtain ⟨h1, h2⟩ := ihas k s arg hsc.1
      change DLALTerm.para (substImpPara k s arg args).1 (substLin (substImpPara k s arg args).2 b) =
        DLALTerm.para args b
      rw [h1]
      exact congrArg (DLALTerm.para args) ((substLin_congr_all.1 b _ DLALTerm.var h2).trans (substLin_id_all.1 b))
    · intro b ih k s arg hsc; exact congrArg DLALTerm.tLam (ih k s (tyShiftTerm arg) hsc)
    · intro f B ih k s arg hsc; exact congrArg (·.tApp B) (ih k s arg hsc)
    · intro _ _ _ _; exact ⟨rfl, fun _ => rfl⟩
    · intro j as ihas k s arg hsc
      simp only [impScopedArgs, decide_eq_true_eq, Bool.and_eq_true] at hsc
      have hj : j ≠ k := by omega
      obtain ⟨h1, h2⟩ := ihas k s arg hsc.2
      dsimp only [substImpPara]
      rw [ite_neg' hj, ite_pos' hsc.1, h1]
      exact ⟨rfl, fun i => by cases i with | zero => rfl | succ n => simp [h2 n, renLin]⟩
    · intro u as ihu ihas k s arg hsc
      simp only [impScopedArgs, Bool.and_eq_true] at hsc
      obtain ⟨h1, h2⟩ := ihas k s arg hsc.2
      dsimp only [substImpPara]
      rw [ihu k s arg hsc.1, h1]
      exact ⟨rfl, fun i => by cases i with | zero => rfl | succ n => simp [h2 n, renLin]⟩
  exact ⟨hgen.1, fun as k s arg h => (hgen.2 as k s arg h).1⟩

/-- `substImp0 s v t = t` whenever `impScoped 0 t = true`. -/
theorem substImp0_closed {t : DLALTerm} (ht : impScoped 0 t = true) (s : Option Nat) (v : DLALTerm) :
    substImp0 s v t = t :=
  substImp_zero_all.1 t 0 s v ht

/-- Closed linear pairing combinator `pairCombinator A B : A ⊸ B ⊸ A ⊗ B`. -/
def pairCombinator (A B : DLALType) : DLALTerm :=
  .lamLin A (.lamLin B (.tLam (.lamLin (.lolli (tyShift A) (.lolli (tyShift B) (.tvar 0)))
    (.appLin (.appLin (.var 0) (.var 2)) (.var 1)))))

/-- `pairCombinator A B` has closed type `A ⊸ B ⊸ A ⊗ B`. -/
theorem pairCombinator_hasType (A B : DLALType) :
    HasDLALType [] [] (pairCombinator A B) (.lolli A (.lolli B (tensorDLALTy A B))) := by
  refine .lamLin (.lamLin (.tLam (.lamLin ?_)))
  simp only [List.map_cons, List.map_nil, Option.map_some]
  exact .appLin (.cons (.left _) (.cons (.right _) (.cons (.left _) .nil)))
    (.appLin (.cons (.left _) (.cons .none (.cons (.right _) .nil))) (.var rfl) (.var rfl)) (.var rfl)

/-- Reduction of `pairCombinator A B a b` to `pairDLALTerm A B a b` for closed `a, b`. -/
theorem pairCombinator_red (A B : DLALType) {a b : DLALTerm}
    (ha : linScoped 0 a = true) (hb : linScoped 0 b = true) :
    DLALSteps (.appLin (.appLin (pairCombinator A B) a) b) (pairDLALTerm A B a b) := by
  have hsha : linScoped 0 (tyShiftTerm a) = true := linScoped_tyRenameTerm.1 a 0 Nat.succ ha
  have hshb : linScoped 0 (tyShiftTerm b) = true := linScoped_tyRenameTerm.1 b 0 Nat.succ hb
  have h1 : DLALSteps (.appLin (.appLin (pairCombinator A B) a) b)
      (.appLin (.lamLin B (.tLam (.lamLin (.lolli (tyShift A) (.lolli (tyShift B) (.tvar 0)))
        (.appLin (.appLin (.var 0) (tyShiftTerm a)) (.var 1))))) b) := by
    have hs : substLin0 a (.lamLin B (.tLam (.lamLin (.lolli (tyShift A) (.lolli (tyShift B) (.tvar 0)))
        (.appLin (.appLin (.var 0) (.var 2)) (.var 1))))) =
        .lamLin B (.tLam (.lamLin (.lolli (tyShift A) (.lolli (tyShift B) (.tvar 0)))
          (.appLin (.appLin (.var 0) (tyShiftTerm a)) (.var 1)))) := by
      change DLALTerm.lamLin B (.tLam (.lamLin (.lolli (tyShift A) (.lolli (tyShift B) (.tvar 0)))
        (.appLin (.appLin (.var 0) (renLin (· + 1) (tyShiftTerm (renLin (· + 1) a)))) (.var 1)))) = _
      rw [renLin_zero ha, renLin_zero hsha]
    exact dlalSteps_appLinL (hs ▸ .single (.step0 .betaLin))
  have h2 : DLALSteps
      (.appLin (.lamLin B (.tLam (.lamLin (.lolli (tyShift A) (.lolli (tyShift B) (.tvar 0)))
        (.appLin (.appLin (.var 0) (tyShiftTerm a)) (.var 1))))) b)
      (pairDLALTerm A B a b) := by
    have hs : substLin0 b (.tLam (.lamLin (.lolli (tyShift A) (.lolli (tyShift B) (.tvar 0)))
        (.appLin (.appLin (.var 0) (tyShiftTerm a)) (.var 1)))) = pairDLALTerm A B a b := by
      change DLALTerm.tLam (.lamLin (.lolli (tyShift A) (.lolli (tyShift B) (.tvar 0)))
        (.appLin (.appLin (.var 0)
          (substLin (liftLinSubst 1 (fun x => tyShiftTerm (match x with | 0 => b | n + 1 => .var n)))
            (tyShiftTerm a)))
          (renLin (· + 1) (tyShiftTerm b)))) = _
      rw [renLin_zero hshb, substLin_zero hsha]
      rfl
    exact hs ▸ .single (.step0 .betaLin)
  exact h1.trans h2

/-- Reduction of `dupBang A` on any term realizing `RepresentsBangDLAL P x`. -/
theorem dupBang_red (A : DLALType) {P : DLALTerm → Prop} {x : DLALTerm}
    (hx : RepresentsBangDLAL P x) :
    ∃ v, DLALSteps (.appLin (dupBang A) x) (pairDLALTerm (bangDLALTy A) (bangDLALTy A)
      (promoteDLAL A v) (promoteDLAL A v)) ∧
      linScoped 0 v = true ∧ impScoped 0 v = true ∧ P v := by
  let T := tensorDLALTy (bangDLALTy A) (bangDLALTy A)
  let k := DLALTerm.lamImp A (pairDLALTerm (bangDLALTy A) (bangDLALTy A) (impVarToBang A) (impVarToBang A))
  have hkl : linScoped 0 k = true := by
    simp [k, linScoped, pairDLALTerm, impVarToBang, tyShiftTerm, tyRenameTerm]
  have hki : impScoped 0 k = true := by
    simp [k, impScoped, pairDLALTerm, impVarToBang, tyShiftTerm, tyRenameTerm]
  obtain ⟨v, hxv, hv_l, hv_i, hv_p⟩ := hx T k hkl hki
  have hb1 : DLALSteps (.appLin (dupBang A) x) (.appLin (.tApp x T) k) := by
    change DLALSteps (.appLin (dupBang A) x) (substLin0 x (.appLin (.tApp (.var 0) T) k))
    have hs : substLin0 x (.appLin (.tApp (.var 0) T) k) = .appLin (.tApp x T) k := by
      simp only [substLin0, substLin, substLin_zero hkl]
    exact hs ▸ .single (.step0 .betaLin)
  have hb2 : DLALSteps (.appImp k none v)
      (pairDLALTerm (bangDLALTy A) (bangDLALTy A) (promoteDLAL A v) (promoteDLAL A v)) := by
    have hi_sh : substImp 0 none (tyShiftTerm v) (tyShiftTerm (impVarToBang A)) =
        tyShiftTerm (promoteDLAL A v) := by
      simp only [impVarToBang, promoteDLAL, tyShiftTerm, tyRenameTerm, substImp, substLin0, substLin]
      refine congrArg DLALTerm.tLam (congrArg (DLALTerm.lamLin _)
        (congrArg (fun z => DLALTerm.appImp (.var 0) none z) ?_))
      rw [tyRenameTerm_comp_all.1, tyRenameTerm_comp_all.1]
      exact tyRenameTerm_congr_all.1 v _ _ fun x => by simp [liftTyRen]
    have hs : substImp0 none v (pairDLALTerm (bangDLALTy A) (bangDLALTy A) (impVarToBang A) (impVarToBang A)) =
        pairDLALTerm (bangDLALTy A) (bangDLALTy A) (promoteDLAL A v) (promoteDLAL A v) := by
      change DLALTerm.tLam (.lamLin _ (.appLin (.appLin (.var 0)
          (substImp 0 none (tyShiftTerm v) (tyShiftTerm (impVarToBang A))))
          (substImp 0 none (tyShiftTerm v) (tyShiftTerm (impVarToBang A))))) = _
      rw [hi_sh]
      rfl
    exact hs ▸ .single (.step0 .betaImp)
  exact ⟨v, hb1.trans (hxv.trans hb2), hv_l, hv_i, hv_p⟩

/-- Reduction of `coerceBangToPara A` on any term realizing `RepresentsBangDLAL P x`. -/
theorem coerceBangToPara_red (A : DLALType) {P : DLALTerm → Prop} {x : DLALTerm}
    (hx : RepresentsBangDLAL P x) :
    ParaVal 1 P (.appLin (coerceBangToPara A) x) := by
  let k := DLALTerm.lamImp A (.para [.inl 0] (.var 0))
  have hkl : linScoped 0 k = true := rfl
  have hki : impScoped 0 k = true := rfl
  obtain ⟨v, hxv, hv_l, _, hv_p⟩ := hx (.para A) k hkl hki
  have hb1 : DLALSteps (.appLin (coerceBangToPara A) x) (.appLin (.tApp x (.para A)) k) :=
    .single (.step0 .betaLin)
  have hb2 : DLALSteps (.appImp k none v) (.para [] v) := by
    have hs : substImp0 none v (.para [.inl 0] (.var 0)) = .para [] v := rfl
    exact hs ▸ .single (.step0 .betaImp)
  exact ⟨v, hb1.trans (hxv.trans hb2), hv_l, ⟨v, .refl _, hv_l, hv_p⟩⟩

/-- Semantic specification for `mapBang A B u` applied to a `RepresentsBangDLAL P x`. -/
theorem mapBang_red (A B : DLALType) {u : DLALTerm} (hu_l : linScoped 1 u = true) (hu_i : impScoped 0 u = true)
    {P Q : DLALTerm → Prop}
    (hstep : ∀ v, linScoped 0 v = true → impScoped 0 v = true → P v →
      ∃ w, DLALSteps (substLin0 v u) w ∧ linScoped 0 w = true ∧ impScoped 0 w = true ∧ Q w)
    {x : DLALTerm} (hx_l : linScoped 0 x = true) (hx : RepresentsBangDLAL P x) :
    RepresentsBangDLAL Q (.appLin (mapBang A B u) x) := by
  intro C k hkl hki
  have hx_sh_l : linScoped 0 (tyShiftTerm x) = true := linScoped_tyRenameTerm.1 x 0 Nat.succ hx_l
  have hb1 : DLALSteps (.appLin (mapBang A B u) x)
      (.tLam (.lamLin (.imp (tyShift A) (.tvar 0))
        (.appLin (.tApp (tyShiftTerm x) (.tvar 0))
          (.lamImp (tyShift B) (.appImp (.var 0) (some 0) (tyShiftTerm u)))))) := by
    have hs : substLin0 x
        (.tLam (.lamLin (.imp (tyShift A) (.tvar 0))
          (.appLin (.tApp (.var 1) (.tvar 0))
            (.lamImp (tyShift B) (.appImp (.var 0) (some 0) (tyShiftTerm u)))))) =
        .tLam (.lamLin (.imp (tyShift A) (.tvar 0))
          (.appLin (.tApp (tyShiftTerm x) (.tvar 0))
            (.lamImp (tyShift B) (.appImp (.var 0) (some 0) (tyShiftTerm u))))) := by
      change DLALTerm.tLam (.lamLin (.imp (tyShift A) (.tvar 0))
        (.appLin (.tApp (renLin (· + 1) (tyShiftTerm x)) (.tvar 0))
          (.lamImp (tyShift B) (.appImp (.var 0) (some 0) (tyShiftTerm u))))) = _
      rw [renLin_zero hx_sh_l]
    exact hs ▸ .single (.step0 .betaLin)
  have hb2 : DLALSteps
      (.tApp (.tLam (.lamLin (.imp (tyShift A) (.tvar 0))
        (.appLin (.tApp (tyShiftTerm x) (.tvar 0))
          (.lamImp (tyShift B) (.appImp (.var 0) (some 0) (tyShiftTerm u)))))) C)
      (.lamLin (.imp A C)
        (.appLin (.tApp x C) (.lamImp B (.appImp (.var 0) (some 0) u)))) := by
    have hs : tySubstTermTop C (.lamLin (.imp (tyShift A) (.tvar 0))
        (.appLin (.tApp (tyShiftTerm x) (.tvar 0))
          (.lamImp (tyShift B) (.appImp (.var 0) (some 0) (tyShiftTerm u))))) =
        .lamLin (.imp A C)
          (.appLin (.tApp x C) (.lamImp B (.appImp (.var 0) (some 0) u))) := by
      change DLALTerm.lamLin (.imp (substTyTop C (tyShift A)) C)
        (.appLin (.tApp (tySubstTermTop C (tyShiftTerm x)) C)
          (.lamImp (substTyTop C (tyShift B))
            (.appImp (.var 0) (some 0) (tySubstTermTop C (tyShiftTerm u))))) = _
      rw [substTyTop_tyShift, substTyTop_tyShift,
        tySubstTermTop_tyShiftTerm_all.1 x C, tySubstTermTop_tyShiftTerm_all.1 u C]
    exact hs ▸ .single (.step0 .betaForall)
  let k' := DLALTerm.lamImp B (.appImp k (some 0) u)
  have hkl' : linScoped 0 k' = true := by
    simp only [k', linScoped, Bool.and_eq_true]
    exact ⟨hkl, hu_l⟩
  have hki' : impScoped 0 k' = true := by
    simp only [k', impScoped, decide_eq_true_eq, Bool.and_eq_true]
    exact ⟨⟨impScoped_mono k (Nat.zero_le 1) hki, Nat.zero_lt_one⟩, hu_i⟩
  have hb3 : DLALSteps (.appLin (.lamLin (.imp A C)
      (.appLin (.tApp x C) (.lamImp B (.appImp (.var 0) (some 0) u)))) k)
      (.appLin (.tApp x C) k') := by
    have hs : substLin0 k (.appLin (.tApp x C) (.lamImp B (.appImp (.var 0) (some 0) u))) =
        .appLin (.tApp x C) k' := by
      change DLALTerm.appLin (.tApp (substLin0 k x) C)
        (.lamImp B (.appImp (renImp Nat.succ k) (some 0) u)) = _
      rw [substLin0_closed hx_l, renImp_zero hki]
    exact hs ▸ .single (.step0 .betaLin)
  obtain ⟨v, hxv, hv_l, hv_i, hv_p⟩ := hx C k' hkl' hki'
  have hb4 : DLALSteps (.appImp k' none v) (.appImp k none (substLin0 v u)) := by
    have hs : substImp0 none v (.appImp k (some 0) u) = .appImp k none (substLin0 v u) := by
      change DLALTerm.appImp (substImp0 none v k) none (substLin0 v u) = _
      rw [substImp0_closed hki]
    exact hs ▸ .single (.step0 .betaImp)
  obtain ⟨w, hvw, hw_l, hw_i, hw_q⟩ := hstep v hv_l hv_i hv_p
  refine ⟨w, (dlalSteps_appLinL (dlalSteps_tApp hb1) |>.trans (dlalSteps_appLinL hb2)).trans
    (hb3.trans (hxv.trans (hb4.trans (dlalSteps_appImpR hvw)))), hw_l, hw_i, hw_q⟩

/-- Discarding combinator `discardBang A R : !A ⊸ R ⊸ R`. -/
def discardBang (A R : DLALType) : DLALTerm :=
  .lamLin (bangDLALTy A) (.appLin (.tApp (.var 0) (.lolli R R)) (.lamImp A (idDLAL R)))

/-- `discardBang A R` has closed type `!A ⊸ R ⊸ R`. -/
theorem discardBang_hasType (A R : DLALType) :
    HasDLALType [] [] (discardBang A R) (.lolli (bangDLALTy A) (.lolli R R)) := by
  refine .lamLin ?_
  have hv := @HasDLALType.var [] [some (bangDLALTy A)] 0 (bangDLALTy A) rfl
  have hta := HasDLALType.tApp hv (B := .lolli R R)
  change HasDLALType [] [some (bangDLALTy A)] (.tApp (.var 0) (.lolli R R))
    (.lolli (.imp (substTyTop (.lolli R R) (tyShift A)) (.lolli R R)) (.lolli R R)) at hta
  rw [substTyTop_tyShift] at hta
  exact .appLin (.cons (.left _) .nil) hta (.lamImp (HasDLALType.weaken_empty (idDLAL_hasType R)))

/-- Reduction of `discardBang A R x r` to `r` for any `x` satisfying `RepresentsBangDLAL P x`. -/
theorem discardBang_red (A R : DLALType) {P : DLALTerm → Prop} {x : DLALTerm}
    (hx : RepresentsBangDLAL P x) (r : DLALTerm) :
    DLALSteps (.appLin (.appLin (discardBang A R) x) r) r := by
  let k := DLALTerm.lamImp A (idDLAL R)
  have hkl : linScoped 0 k = true := rfl
  have hki : impScoped 0 k = true := rfl
  obtain ⟨v, hxv, _, _, _⟩ := hx (.lolli R R) k hkl hki
  have hb1 : DLALSteps (.appLin (discardBang A R) x) (.appLin (.tApp x (.lolli R R)) k) := by
    have hs : substLin0 x (.appLin (.tApp (.var 0) (.lolli R R)) k) =
        .appLin (.tApp x (.lolli R R)) k := rfl
    exact hs ▸ .single (.step0 .betaLin)
  have hb2 : DLALSteps (.appImp k none v) (idDLAL R) := by
    have hs : substImp0 none v (idDLAL R) = idDLAL R := rfl
    exact hs ▸ .single (.step0 .betaImp)
  exact ((dlalSteps_appLinL (hb1.trans (hxv.trans hb2))).trans (idDLAL_red R r))


/-! ## Section 2B: `NatDLAL 1`, Polynomial Clocks, and `WordDLAL` Constructors -/

/-- Closed encoding of `n : Nat` at `NatDLAL 1 = ∀ α. (α ⊸ α) ⇒ §(α ⊸ α)`. -/
def encodeDLALNat (n : Nat) : DLALTerm :=
  let F0 : DLALType := .lolli (.tvar 0) (.tvar 0)
  .tLam (.lamImp F0 (.para (List.replicate n (.inl 0)) (.lamLin (.tvar 0) (buildWordChainDLAL 0 n))))

private theorem hasDLALArgs_replicate_inl0 (A : DLALType) :
    ∀ n : Nat, HasDLALArgs [A] [] (List.replicate n (.inl 0)) (List.replicate n A)
  | 0 => .nil
  | n + 1 => .consImp rfl (hasDLALArgs_replicate_inl0 A n)

private theorem buildWordChainDLAL_hasType_loc (A : DLALType) :
    ∀ (i n : Nat),
      HasDLALType [] (some A :: (List.replicate i none ++ List.replicate n (some (.lolli A A))))
        (buildWordChainDLAL i n) A
  | _, 0 => .var rfl
  | i, n + 1 => by
      let F := DLALType.lolli A A
      let Δ₁ : LinCtx := none :: (List.replicate i none ++ some F :: List.replicate n none)
      let Δ₂ : LinCtx := some A :: (List.replicate (i + 1) none ++ List.replicate n (some F))
      have hsp_mid : CtxSplit (List.replicate i none ++ some F :: List.replicate n none)
          (List.replicate (i + 1) none ++ List.replicate n (some F))
          (List.replicate i none ++ List.replicate (n + 1) (some F)) := by
        rw [List.replicate_add i 1, List.append_assoc]
        refine CtxSplit.append ?_ (.cons (.left F) ?_)
        · simpa [List.length_replicate] using ctxSplit_none_left (List.replicate i none)
        · simpa [List.length_replicate] using ctxSplit_none_left (List.replicate n (some F))
      have hsp : CtxSplit Δ₁ Δ₂
          (some A :: (List.replicate i none ++ List.replicate (n + 1) (some F))) :=
        .cons (.right A) hsp_mid
      have hvar : Δ₁[i + 1]? = some (some F) := by
        let L : LinCtx := List.replicate (i + 1) none ++ some F :: List.replicate n none
        have hL : Δ₁ = L := by
          dsimp [Δ₁, L]
          rw [Nat.add_comm, List.replicate_add]
          rfl
        rw [hL]
        simp [L]
      exact .appLin hsp (.var hvar) (buildWordChainDLAL_hasType_loc A (i + 1) n)

/-- `encodeDLALNat n` has closed type `NatDLAL 1`. -/
theorem encodeDLALNat_hasType (n : Nat) :
    HasDLALType [] [] (encodeDLALNat n) (NatDLAL 1) := by
  let F0 : DLALType := .lolli (.tvar 0) (.tvar 0)
  refine .tLam (.lamImp (.para (Bs := List.replicate n F0) (hasDLALArgs_replicate_inl0 F0 n) ?_))
  refine .lamLin ?_
  have hbw := buildWordChainDLAL_hasType_loc (.tvar 0) 0 n
  simpa [List.map_replicate, F0] using hbw

/-- `encodeDLALNat n` is always `DLALStep`-normal. -/
theorem isDLALNormal_encodeDLALNat (n : Nat) : IsDLALNormal (encodeDLALNat n) := by
  intro t' hs
  cases hs with
  | step0 h0 => cases h0
  | tLam hs => cases hs with
    | step0 h0 => cases h0
    | lamImp hs =>
        refine isDLALNormal_para_of_no_inr _ _ (fun u hu => ?_) (fun t'' hs'' => ?_) _ hs
        · rcases List.mem_replicate.mp hu with ⟨_, hmem⟩; cases hmem
        · cases hs'' with
          | step0 h0 => cases h0
          | lamLin hs''' => exact isDLALNormal_buildWordChainDLAL 0 n _ hs'''

/-- `encodeDLALNat n` is closed (`linScoped 0` and `impScoped 0`). -/
theorem scoped_encodeDLALNat (n : Nat) :
    linScoped 0 (encodeDLALNat n) = true ∧ impScoped 0 (encodeDLALNat n) = true :=
  closed_scoped (encodeDLALNat_hasType n)

/-- Chain with an arbitrary leaf term: `f_{i+1} (f_{i+2} ... (f_{i+n} tail))`. -/
def buildWordChainWithTail (tail : DLALTerm) (i : Nat) : Nat → DLALTerm
  | 0 => tail
  | n + 1 => .appLin (.var (i + 1)) (buildWordChainWithTail tail (i + 1) n)

private theorem buildWordChainWithTail_var0 (i n : Nat) :
    buildWordChainWithTail (.var 0) i n = buildWordChainDLAL i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => exact congrArg (DLALTerm.appLin (.var (i + 1))) (ih (i + 1))

private theorem dlalSteps_buildWordChainWithTail {tail tail' : DLALTerm} (h : DLALSteps tail tail')
    (i : Nat) : ∀ n : Nat, DLALSteps (buildWordChainWithTail tail i n) (buildWordChainWithTail tail' i n)
  | 0 => h
  | n + 1 => dlalSteps_appLinR (dlalSteps_buildWordChainWithTail h (i + 1) n)

private theorem buildWordChainWithTail_append (m n : Nat) :
    ∀ (i : Nat), buildWordChainWithTail (buildWordChainDLAL (i + m) n) i m = buildWordChainDLAL i (m + n) := by
  induction m with
  | zero => intro i; simp [buildWordChainWithTail]
  | succ m ih =>
      intro i
      have h1 : i + (m + 1) = (i + 1) + m := by omega
      rw [Nat.succ_add]
      change DLALTerm.appLin (.var (i + 1)) (buildWordChainWithTail (buildWordChainDLAL (i + (m + 1)) n) (i + 1) m) =
        DLALTerm.appLin (.var (i + 1)) (buildWordChainDLAL (i + 1) (m + n))
      rw [h1, ih (i + 1)]

private theorem substLin_buildWordChainDLAL (σ : Nat → DLALTerm) (tail : DLALTerm) :
    ∀ (i j n : Nat),
      σ 0 = tail → (∀ k < n, σ (i + k + 1) = .var (j + k + 1)) →
      substLin σ (buildWordChainDLAL i n) = buildWordChainWithTail tail j n
  | _, _, 0, h0, _ => by simp [buildWordChainDLAL, substLin, buildWordChainWithTail, h0]
  | i, j, n + 1, h0, hrest => by
      simp only [buildWordChainDLAL, substLin, buildWordChainWithTail]
      have hfst : σ (i + 1) = .var (j + 1) := hrest 0 (Nat.zero_lt_succ n)
      have ih := substLin_buildWordChainDLAL σ tail (i + 1) (j + 1) n h0 fun k hk => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrest (k + 1) (Nat.succ_lt_succ hk)
      rw [hfst, ih]

private theorem substLin_buildWordChainWithTail (σ : Nat → DLALTerm) (tail : DLALTerm) :
    ∀ (i n : Nat), (∀ k < n, σ (i + k + 1) = .var (i + k + 1)) →
      substLin σ (buildWordChainWithTail tail i n) = buildWordChainWithTail (substLin σ tail) i n
  | _, 0, _ => rfl
  | i, n + 1, hfix => by
      simp only [buildWordChainWithTail, substLin]
      have hfst : σ (i + 1) = .var (i + 1) := hfix 0 (Nat.zero_lt_succ n)
      have ih := substLin_buildWordChainWithTail σ tail (i + 1) n fun k hk => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hfix (k + 1) (Nat.succ_lt_succ hk)
      rw [hfst, ih]

private theorem tySubstTerm_buildWordChainDLAL (σ : Nat → DLALType) (i : Nat) :
    ∀ n : Nat, tySubstTerm σ (buildWordChainDLAL i n) = buildWordChainDLAL i n
  | 0 => rfl
  | n + 1 => congrArg (DLALTerm.appLin (.var (i + 1))) (tySubstTerm_buildWordChainDLAL σ (i + 1) n)

private theorem tyRenameTerm_buildWordChainDLAL (ξ : Nat → Nat) (i : Nat) :
    ∀ n : Nat, tyRenameTerm ξ (buildWordChainDLAL i n) = buildWordChainDLAL i n
  | 0 => rfl
  | n + 1 => congrArg (DLALTerm.appLin (.var (i + 1))) (tyRenameTerm_buildWordChainDLAL ξ (i + 1) n)

private theorem tySubstTermArgs_inl (σ : Nat → DLALType) (f : Bool → Nat) (w : Word) :
    tySubstTermArgs σ (w.map fun b => Sum.inl (f b)) = w.map fun b => Sum.inl (f b) := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [tySubstTermArgs, ih]

private theorem tyRenameTermArgs_inl (ξ : Nat → Nat) (f : Bool → Nat) (w : Word) :
    tyRenameTermArgs ξ (w.map fun b => Sum.inl (f b)) = w.map fun b => Sum.inl (f b) := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [tyRenameTermArgs, ih]

private theorem tySubstTermArgs_replicate_inl0 (σ : Nat → DLALType) :
    ∀ n : Nat, tySubstTermArgs σ (List.replicate n (.inl 0)) = List.replicate n (.inl 0)
  | 0 => rfl
  | n + 1 => congrArg (Sum.inl 0 :: ·) (tySubstTermArgs_replicate_inl0 σ n)

private theorem tyRenameTermArgs_replicate_inl0 (ξ : Nat → Nat) :
    ∀ n : Nat, tyRenameTermArgs ξ (List.replicate n (.inl 0)) = List.replicate n (.inl 0)
  | 0 => rfl
  | n + 1 => congrArg (Sum.inl 0 :: ·) (tyRenameTermArgs_replicate_inl0 ξ n)

/-- `tyRenameTerm ξ (encodeDLALNat n) = encodeDLALNat n` for any type renaming `ξ`. -/
theorem tyRenameTerm_encodeDLALNat (ξ : Nat → Nat) (n : Nat) :
    tyRenameTerm ξ (encodeDLALNat n) = encodeDLALNat n := by
  simp only [encodeDLALNat, tyRenameTerm, renTy, liftTyRen, Nat.zero_lt_one, ↓reduceIte,
    tyRenameTermArgs_replicate_inl0, tyRenameTerm_buildWordChainDLAL]

/-- `tyRenameTerm ξ (encodeDLALWord w) = encodeDLALWord w` for any type renaming `ξ`. -/
theorem tyRenameTerm_encodeDLALWord (ξ : Nat → Nat) (w : Word) :
    tyRenameTerm ξ (encodeDLALWord w) = encodeDLALWord w := by
  have heq : (w.map fun b => if b then (Sum.inl 0 : Sum Nat DLALTerm) else .inl 1) =
      w.map fun b => Sum.inl (cond b 0 1) := by
    refine List.map_congr_left fun b _ => ?_; cases b <;> rfl
  have hmap : tyRenameTermArgs (liftTyRen 1 ξ) (w.map fun b => if b then (Sum.inl 0 : Sum Nat DLALTerm) else .inl 1) =
      w.map fun b => if b then Sum.inl 0 else Sum.inl 1 := by
    rw [heq, tyRenameTermArgs_inl]
  simp only [encodeDLALWord, tyRenameTerm, renTy, liftTyRen, Nat.zero_lt_one, ↓reduceIte,
    hmap, tyRenameTerm_buildWordChainDLAL]

private theorem substImpPara_inlArgs_var0 (k dst : Nat) :
    ∀ args : List (Sum Nat DLALTerm),
      (∀ e ∈ args, ∃ j : Nat, e = .inl j) →
      (substImpPara k (some dst) (.var 0) args).1 =
        args.map (fun
          | .inl j => .inl (if j = k then dst else if j < k then j else j - 1)
          | .inr u => .inr u) ∧
      ∀ i, (substImpPara k (some dst) (.var 0) args).2 i = .var i
  | [], _ => ⟨rfl, fun _ => rfl⟩
  | e :: as, hall => by
      obtain ⟨j, rfl⟩ := hall e (by simp)
      obtain ⟨h1, h2⟩ := substImpPara_inlArgs_var0 k dst as fun x hx => hall x (by simp [hx])
      by_cases hjk : j = k
      · subst hjk
        refine ⟨by simp only [substImpPara, ↓reduceIte, List.map_cons, h1], fun i => ?_⟩
        simp only [substImpPara, ↓reduceIte]
        cases i with
        | zero => rfl
        | succ n => simp [h2 n, renLin]
      · refine ⟨by simp only [substImpPara, ite_neg' hjk, List.map_cons, h1], fun i => ?_⟩
        simp only [substImpPara, ite_neg' hjk]
        cases i with
        | zero => rfl
        | succ n => simp [h2 n, renLin]

/-- Iterated linear application `appChainDLAL f n x := f (f ... (f x))`. -/
def appChainDLAL (f : DLALTerm) : Nat → DLALTerm → DLALTerm
  | 0, x => x
  | n + 1, x => .appLin f (appChainDLAL f n x)

private theorem dlalSteps_appChainDLAL {f : DLALTerm} :
    ∀ (n : Nat) {x x' : DLALTerm}, DLALSteps x x' → DLALSteps (appChainDLAL f n x) (appChainDLAL f n x')
  | 0, _, _, hx => hx
  | n + 1, _, _, hx => dlalSteps_appLinR (dlalSteps_appChainDLAL n hx)

private theorem substLin_buildWordChainDLAL_const (σ : Nat → DLALTerm) (x f : DLALTerm) :
    ∀ (i n : Nat), σ 0 = x → (∀ k < n, σ (i + k + 1) = f) →
      substLin σ (buildWordChainDLAL i n) = appChainDLAL f n x
  | _, 0, h0, _ => by simp [buildWordChainDLAL, substLin, appChainDLAL, h0]
  | i, n + 1, h0, hrest => by
      simp only [buildWordChainDLAL, substLin, appChainDLAL]
      have hfst : σ (i + 1) = f := hrest 0 (Nat.zero_lt_succ n)
      have ih := substLin_buildWordChainDLAL_const σ x f (i + 1) n h0 fun k hk => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrest (k + 1) (Nat.succ_lt_succ hk)
      rw [hfst, ih]

private theorem substImpPara_none_replicate_inl0 (f : DLALTerm) :
    ∀ n : Nat,
      (substImpPara 0 none f (List.replicate n (.inl 0))).1 = [] ∧
      ∀ i, (substImpPara 0 none f (List.replicate n (.inl 0))).2 i =
        if i < n then f else .var (i - n)
  | 0 => ⟨rfl, fun _ => rfl⟩
  | n + 1 => by
      obtain ⟨h1, h2⟩ := substImpPara_none_replicate_inl0 f n
      refine ⟨by simp only [List.replicate_succ, substImpPara, ↓reduceIte, h1], fun i => ?_⟩
      simp only [List.replicate_succ, substImpPara, ↓reduceIte]
      cases i with
      | zero => simp
      | succ m =>
          have hm := h2 m
          by_cases hmn : m < n
          · have hlt : m + 1 < n + 1 := Nat.succ_lt_succ hmn
            simp only [hm, ite_pos' hmn, ite_pos' hlt]
          · have hge : ¬ m + 1 < n + 1 := by omega
            simp only [hm, ite_neg' hmn, ite_neg' hge]
            exact congrArg DLALTerm.var (by omega)

/-- Closed `DLAL` reduction for `encodeDLALNat n [C] none step` to
`.para [] (.lamLin C (appChainDLAL step n (.var 0)))`. -/
theorem encodeDLALNat_red_closed (n : Nat) (C : DLALType) {step : DLALTerm}
    (hs_l : linScoped 0 step = true) :
    DLALSteps (.appImp (.tApp (encodeDLALNat n) C) none step)
      (.para [] (.lamLin C (appChainDLAL step n (.var 0)))) := by
  have hb1 : DLALSteps (.tApp (encodeDLALNat n) C)
      (.lamImp (.lolli C C) (.para (List.replicate n (.inl 0)) (.lamLin C (buildWordChainDLAL 0 n)))) := by
    have hs : tySubstTermTop C
        (.lamImp (.lolli (.tvar 0) (.tvar 0))
          (.para (List.replicate n (.inl 0)) (.lamLin (.tvar 0) (buildWordChainDLAL 0 n)))) =
        .lamImp (.lolli C C) (.para (List.replicate n (.inl 0)) (.lamLin C (buildWordChainDLAL 0 n))) := by
      change DLALTerm.lamImp (.lolli C C)
        (.para (tySubstTermArgs _ (List.replicate n (.inl 0)))
          (.lamLin C (tySubstTerm _ (buildWordChainDLAL 0 n)))) = _
      rw [tySubstTermArgs_replicate_inl0, tySubstTerm_buildWordChainDLAL]
    exact hs ▸ .single (.step0 .betaForall)
  obtain ⟨h1, h2⟩ := substImpPara_none_replicate_inl0 step n
  have hb2 : DLALSteps (.appImp (.lamImp (.lolli C C)
      (.para (List.replicate n (.inl 0)) (.lamLin C (buildWordChainDLAL 0 n)))) none step)
      (.para [] (.lamLin C (appChainDLAL step n (.var 0)))) := by
    have hs : substImp0 none step (.para (List.replicate n (.inl 0)) (.lamLin C (buildWordChainDLAL 0 n))) =
        .para [] (.lamLin C (appChainDLAL step n (.var 0))) := by
      change DLALTerm.para (substImpPara 0 none step (List.replicate n (.inl 0))).1
        (.lamLin C (substLin (liftLinSubst 1 (substImpPara 0 none step (List.replicate n (.inl 0))).2)
          (buildWordChainDLAL 0 n))) = _
      rw [h1]
      refine congrArg (DLALTerm.para []) (congrArg (DLALTerm.lamLin C) ?_)
      refine substLin_buildWordChainDLAL_const _ (.var 0) step 0 n rfl fun k hk => ?_
      have hlt : ¬ 0 + k + 1 < 1 := by omega
      have hsub : 0 + k + 1 - 1 = k := by omega
      simp only [liftLinSubst, ite_neg' hlt, hsub, h2 k, ite_pos' hk, renLin_zero hs_l]
    exact hs ▸ .single (.step0 .betaImp)
  exact (dlalSteps_appImpL hb1).trans hb2

/-- Monotonicity of `ParaVal d` in the semantic postcondition `P`. -/
theorem paraVal_mono {d : Nat} {P Q : DLALTerm → Prop} {t : DLALTerm}
    (hPQ : ∀ u, linScoped 0 u = true → P u → Q u) (ht : ParaVal d P t) : ParaVal d Q t := by
  induction d generalizing t with
  | zero =>
      obtain ⟨v, htv, hsc, hp⟩ := ht
      exact ⟨v, htv, hsc, hPQ v hsc hp⟩
  | succ k ih =>
      obtain ⟨u, htu, hsc, hu⟩ := ht
      exact ⟨u, htu, hsc, ih hu⟩

/-- Equivalence between `ParaVal d (· = u) t` and `DLALSteps t (paraIterTerm d u)` for closed `u`. -/
theorem paraVal_eq_iff_paraIter {d : Nat} {u t : DLALTerm} (hu : linScoped 0 u = true) :
    ParaVal d (fun x => x = u) t ↔ DLALSteps t (paraIterTerm d u) := by
  constructor
  · intro hp
    induction d generalizing t with
    | zero =>
        obtain ⟨x, htx, _, rfl⟩ := hp
        exact htx
    | succ d ih =>
        obtain ⟨v, htv, _, hv⟩ := hp
        exact htv.trans (dlalSteps_paraBody (ih hv))
  · intro h
    exact paraVal_back h (paraVal_paraIterTerm hu (P := fun x => x = u) rfl d)

/-- Transport `liftParaFun A B f d` directly across `DLALSteps t (paraIterTerm d u)` when `f u →* paraIterTerm k v`. -/
theorem liftParaFun_paraIter {A B : DLALType} {f : DLALTerm}
    (hf : HasDLALType [] [] f (.lolli A B)) {u v : DLALTerm} (hu : linScoped 0 u = true)
    (hv : linScoped 0 v = true) {d k : Nat} {t : DLALTerm}
    (ht : DLALSteps t (paraIterTerm d u))
    (hstep : DLALSteps (.appLin f u) (paraIterTerm k v)) :
    DLALSteps (.appLin (liftParaFun A B f d) t) (paraIterTerm (d + k) v) := by
  have hp : ParaVal d (fun x => x = u) t := (paraVal_eq_iff_paraIter hu).2 ht
  have h1 : ParaVal d (fun y => ParaVal k (fun z => z = v) y) (.appLin (liftParaFun A B f d) t) := by
    refine liftParaFun_eval hf (P := fun x => x = u) (Q := fun y => ParaVal k (fun z => z = v) y)
      (fun x hsc_x hx => ?_) d hp
    rw [hx]
    have hsc : linScoped 0 (.appLin f u) = true := by
      simp [linScoped, (closed_scoped hf).1, hu]
    exact paraVal_base hsc ((paraVal_eq_iff_paraIter hv).2 hstep)
  exact (paraVal_eq_iff_paraIter hv).1 (paraVal_flatten d k h1)

/-- Transport `seqPara A B d` across `DLALSteps tf (paraIterTerm d f)` and `DLALSteps tx (paraIterTerm d x)`
when `f x →* paraIterTerm k y`. -/
theorem seqPara_paraIter {A B : DLALType} {d k : Nat} {f tf x tx y : DLALTerm}
    (hf_l : linScoped 0 f = true) (hx_l : linScoped 0 x = true) (hy_l : linScoped 0 y = true)
    (htf : DLALSteps tf (paraIterTerm d f)) (htx : DLALSteps tx (paraIterTerm d x))
    (hstep : DLALSteps (.appLin f x) (paraIterTerm k y)) :
    DLALSteps (.appLin (.appLin (seqPara A B d) tf) tx) (paraIterTerm (d + k) y) := by
  let Qfn : DLALTerm → Prop := fun u => linScoped 0 u = true ∧ ∀ z, linScoped 0 z = true → z = x →
    ParaVal 0 (fun w => ParaVal k (fun r => r = y) w) (.appLin u z)
  have hp_f : ParaVal d Qfn tf := by
    refine paraVal_back htf (paraVal_mono (P := fun u => u = f) (fun u _ hu => ?_)
      (paraVal_paraIterTerm hf_l (P := fun u => u = f) rfl d))
    rw [hu]
    refine ⟨hf_l, fun z _ hzx => ?_⟩
    rw [hzx]
    have hsc : linScoped 0 (.appLin f x) = true := by simp [linScoped, hf_l, hx_l]
    exact paraVal_base hsc ((paraVal_eq_iff_paraIter hy_l).2 hstep)
  have hp_x : ParaVal d (fun z => z = x) tx := (paraVal_eq_iff_paraIter hx_l).2 htx
  have h1 := seqPara_eval A B d hp_f hp_x
  exact (paraVal_eq_iff_paraIter hy_l).1 (paraVal_flatten d k h1)

/-- Closed `DLAL` successor `succNatDLAL : NatDLAL 1 ⊸ NatDLAL 1`. -/
def succNatDLAL : DLALTerm :=
  let F0 : DLALType := .lolli (.tvar 0) (.tvar 0)
  .lamLin (NatDLAL 1) (.tLam (.lamImp F0
    (.para [.inl 0, .inr (.appImp (.tApp (.var 0) (.tvar 0)) (some 0) (.var 0))]
      (.lamLin (.tvar 0) (.appLin (.var 1) (.appLin (.var 2) (.var 0)))))))

/-- `succNatDLAL` has closed type `NatDLAL 1 ⊸ NatDLAL 1`. -/
theorem succNatDLAL_hasType :
    HasDLALType [] [] succNatDLAL (.lolli (NatDLAL 1) (NatDLAL 1)) := by
  let F0 : DLALType := .lolli (.tvar 0) (.tvar 0)
  refine .lamLin (.tLam (.lamImp (.para (Bs := [F0, F0]) ?_ ?_)))
  · refine .consImp rfl (.consLin (.cons (.left _) .nil) ?_ .nil)
    have hv := @HasDLALType.var [F0] [some (NatDLAL 1)] 0 (NatDLAL 1) rfl
    have hta := HasDLALType.tApp hv (B := .tvar 0)
    change HasDLALType [F0] [some (NatDLAL 1)] (.tApp (.var 0) (.tvar 0))
      (.imp (substTyTop (.tvar 0) F0) (.para (substTyTop (.tvar 0) F0))) at hta
    have hF0 : substTyTop (.tvar 0) F0 = F0 := rfl
    rw [hF0] at hta
    exact .appImp hta (.cap rfl (.var rfl))
  · refine .lamLin (.appLin (.cons (.right _) (.cons (.left _) (.cons (.right _) .nil)))
      (.var rfl) (.appLin (.cons (.right _) (.cons .none (.cons (.left _) .nil))) (.var rfl) (.var rfl)))

/-- Reduction `succNatDLAL (encodeDLALNat n) →* encodeDLALNat (n + 1)`. -/
theorem succNatDLAL_red (n : Nat) :
    DLALSteps (.appLin succNatDLAL (encodeDLALNat n)) (encodeDLALNat (n + 1)) := by
  have hb1 : DLALSteps (.appLin succNatDLAL (encodeDLALNat n))
      (.tLam (.lamImp (.lolli (.tvar 0) (.tvar 0))
        (.para [.inl 0, .inr (.appImp (.tApp (encodeDLALNat n) (.tvar 0)) (some 0) (.var 0))]
          (.lamLin (.tvar 0) (.appLin (.var 1) (.appLin (.var 2) (.var 0))))))) := by
    have hs : substLin0 (encodeDLALNat n)
        (.tLam (.lamImp (.lolli (.tvar 0) (.tvar 0))
          (.para [.inl 0, .inr (.appImp (.tApp (.var 0) (.tvar 0)) (some 0) (.var 0))]
            (.lamLin (.tvar 0) (.appLin (.var 1) (.appLin (.var 2) (.var 0))))))) =
        .tLam (.lamImp (.lolli (.tvar 0) (.tvar 0))
          (.para [.inl 0, .inr (.appImp (.tApp (encodeDLALNat n) (.tvar 0)) (some 0) (.var 0))]
            (.lamLin (.tvar 0) (.appLin (.var 1) (.appLin (.var 2) (.var 0)))))) := by
      have hsh : tyShiftTerm (encodeDLALNat n) = encodeDLALNat n := tyRenameTerm_encodeDLALNat Nat.succ n
      have hsh_i := (scoped_encodeDLALNat n).2
      change DLALTerm.tLam (.lamImp (.lolli (.tvar 0) (.tvar 0))
        (.para [.inl 0, .inr (.appImp (.tApp (renImp Nat.succ (tyShiftTerm (encodeDLALNat n))) (.tvar 0))
          (some 0) (.var 0))]
          (.lamLin (.tvar 0) (.appLin (.var 1) (.appLin (.var 2) (.var 0)))))) = _
      rw [hsh, renImp_zero hsh_i]
    exact hs ▸ .single (.step0 .betaLin)
  have hb_arg : DLALSteps (.appImp (.tApp (encodeDLALNat n) (.tvar 0)) (some 0) (.var 0))
      (.para (List.replicate n (.inl 0)) (.lamLin (.tvar 0) (buildWordChainDLAL 0 n))) := by
    have hta : DLALSteps (.tApp (encodeDLALNat n) (.tvar 0))
        (.lamImp (.lolli (.tvar 0) (.tvar 0))
          (.para (List.replicate n (.inl 0)) (.lamLin (.tvar 0) (buildWordChainDLAL 0 n)))) := by
      have hs : tySubstTermTop (.tvar 0)
          (.lamImp (.lolli (.tvar 0) (.tvar 0))
            (.para (List.replicate n (.inl 0)) (.lamLin (.tvar 0) (buildWordChainDLAL 0 n)))) =
          .lamImp (.lolli (.tvar 0) (.tvar 0))
            (.para (List.replicate n (.inl 0)) (.lamLin (.tvar 0) (buildWordChainDLAL 0 n))) := by
        change DLALTerm.lamImp (.lolli (.tvar 0) (.tvar 0))
          (.para (tySubstTermArgs _ (List.replicate n (.inl 0)))
            (.lamLin (.tvar 0) (tySubstTerm _ (buildWordChainDLAL 0 n)))) = _
        rw [tySubstTermArgs_replicate_inl0, tySubstTerm_buildWordChainDLAL]
      exact hs ▸ .single (.step0 .betaForall)
    obtain ⟨h1, h2⟩ := substImpPara_inlArgs_var0 0 0 (List.replicate n (.inl 0)) fun e he => by
      rcases List.mem_replicate.1 he with ⟨_, rfl⟩; exact ⟨0, rfl⟩
    have h1' : (List.replicate n (.inl 0 : Sum Nat DLALTerm)).map (fun
        | Sum.inl j => Sum.inl (if j = 0 then 0 else if j < 0 then j else j - 1)
        | Sum.inr u => Sum.inr u) = List.replicate n (.inl 0) := by
      induction n with
      | zero => rfl
      | succ _ _ => simp [List.replicate_succ]
    have hs2 : substImp0 (some 0) (.var 0)
        (.para (List.replicate n (.inl 0)) (.lamLin (.tvar 0) (buildWordChainDLAL 0 n))) =
        .para (List.replicate n (.inl 0)) (.lamLin (.tvar 0) (buildWordChainDLAL 0 n)) := by
      change DLALTerm.para (substImpPara 0 (some 0) (.var 0) (List.replicate n (.inl 0))).1
        (substLin (substImpPara 0 (some 0) (.var 0) (List.replicate n (.inl 0))).2
          (.lamLin (.tvar 0) (buildWordChainDLAL 0 n))) = _
      rw [h1, h1', (substLin_congr_all.1 _ _ DLALTerm.var h2).trans (substLin_id_all.1 _)]
    have hb2 : DLALSteps (.appImp (.lamImp (.lolli (.tvar 0) (.tvar 0))
        (.para (List.replicate n (.inl 0)) (.lamLin (.tvar 0) (buildWordChainDLAL 0 n)))) (some 0) (.var 0))
        (substImp0 (some 0) (.var 0)
          (.para (List.replicate n (.inl 0)) (.lamLin (.tvar 0) (buildWordChainDLAL 0 n)))) :=
      .single (.step0 .betaImp)
    rw [hs2] at hb2
    exact (dlalSteps_appImpL hta).trans hb2
  have hb_merge : DLALSteps
      (.para [.inl 0, .inr (.para (List.replicate n (.inl 0)) (.lamLin (.tvar 0) (buildWordChainDLAL 0 n)))]
        (.lamLin (.tvar 0) (.appLin (.var 1) (.appLin (.var 2) (.var 0)))))
      (.para (List.replicate (n + 1) (.inl 0)) (.lamLin (.tvar 0) (buildWordChainDLAL 0 (n + 1)))) := by
    have hm := DLALStep.step0 (Step0.betaParaPara [.inl 0] (List.replicate n (.inl 0))
      (.lamLin (.tvar 0) (buildWordChainDLAL 0 n)) []
      (.lamLin (.tvar 0) (.appLin (.var 1) (.appLin (.var 2) (.var 0)))))
    simp only [List.length_singleton, List.append_nil, List.singleton_append] at hm
    rw [← List.replicate_succ] at hm
    have hbody : paraMergeLin 1 (List.replicate n (Sum.inl 0 : Sum Nat DLALTerm)).length
        (.lamLin (.tvar 0) (buildWordChainDLAL 0 n))
        (.lamLin (.tvar 0) (.appLin (.var 1) (.appLin (.var 2) (.var 0)))) =
        .lamLin (.tvar 0) (.appLin (.var 1)
          (.appLin (.lamLin (.tvar 0) (renLin (liftRen 1 (· + 2)) (buildWordChainDLAL 0 n))) (.var 0))) := by
      change DLALTerm.lamLin (.tvar 0) (.appLin (.var 1)
        (.appLin (renLin (· + 1) (renLin (· + 1) (.lamLin (.tvar 0) (buildWordChainDLAL 0 n)))) (.var 0))) = _
      rw [renLin_comp_all.1]
      rfl
    rw [hbody] at hm
    have hfin : substLin0 (.var 0) (renLin (liftRen 1 (· + 2)) (buildWordChainDLAL 0 n)) =
        buildWordChainDLAL 1 n := by
      dsimp only [substLin0]
      rw [substLin_renLin_all.1, ← buildWordChainWithTail_var0 1 n]
      refine substLin_buildWordChainDLAL _ (.var 0) 0 1 n rfl fun k _ => by
        simp [liftRen]; omega
    exact (Star.single hm).trans (dlalSteps_paraBody (dlalSteps_lamLin (dlalSteps_appLinR
      (hfin ▸ Star.single (.step0 .betaLin)))))
  exact hb1.trans (dlalSteps_tLam (dlalSteps_lamImp
    ((dlalSteps_paraArg (pre := [.inl 0]) (post := []) hb_arg).trans hb_merge)))

private theorem encodeDLALNat_red_imp0 (n : Nat) :
    DLALSteps (.appImp (.tApp (encodeDLALNat n) (.tvar 0)) (some 0) (.var 0))
      (.para (List.replicate n (.inl 0)) (.lamLin (.tvar 0) (buildWordChainDLAL 0 n))) := by
  have hta : DLALSteps (.tApp (encodeDLALNat n) (.tvar 0))
      (.lamImp (.lolli (.tvar 0) (.tvar 0))
        (.para (List.replicate n (.inl 0)) (.lamLin (.tvar 0) (buildWordChainDLAL 0 n)))) := by
    have hs : tySubstTermTop (.tvar 0)
        (.lamImp (.lolli (.tvar 0) (.tvar 0))
          (.para (List.replicate n (.inl 0)) (.lamLin (.tvar 0) (buildWordChainDLAL 0 n)))) =
        .lamImp (.lolli (.tvar 0) (.tvar 0))
          (.para (List.replicate n (.inl 0)) (.lamLin (.tvar 0) (buildWordChainDLAL 0 n))) := by
      change DLALTerm.lamImp (.lolli (.tvar 0) (.tvar 0))
        (.para (tySubstTermArgs _ (List.replicate n (.inl 0)))
          (.lamLin (.tvar 0) (tySubstTerm _ (buildWordChainDLAL 0 n)))) = _
      rw [tySubstTermArgs_replicate_inl0, tySubstTerm_buildWordChainDLAL]
    exact hs ▸ .single (.step0 .betaForall)
  obtain ⟨h1, h2⟩ := substImpPara_inlArgs_var0 0 0 (List.replicate n (.inl 0)) fun e he => by
    rcases List.mem_replicate.1 he with ⟨_, rfl⟩; exact ⟨0, rfl⟩
  have h1' : (List.replicate n (.inl 0 : Sum Nat DLALTerm)).map (fun
      | Sum.inl j => Sum.inl (if j = 0 then 0 else if j < 0 then j else j - 1)
      | Sum.inr u => Sum.inr u) = List.replicate n (.inl 0) := by
    induction n with
    | zero => rfl
    | succ _ _ => simp [List.replicate_succ]
  have hs2 : substImp0 (some 0) (.var 0)
      (.para (List.replicate n (.inl 0)) (.lamLin (.tvar 0) (buildWordChainDLAL 0 n))) =
      .para (List.replicate n (.inl 0)) (.lamLin (.tvar 0) (buildWordChainDLAL 0 n)) := by
    change DLALTerm.para (substImpPara 0 (some 0) (.var 0) (List.replicate n (.inl 0))).1
      (substLin (substImpPara 0 (some 0) (.var 0) (List.replicate n (.inl 0))).2
        (.lamLin (.tvar 0) (buildWordChainDLAL 0 n))) = _
    rw [h1, h1', (substLin_congr_all.1 _ _ DLALTerm.var h2).trans (substLin_id_all.1 _)]
  have hb2 : DLALSteps (.appImp (.lamImp (.lolli (.tvar 0) (.tvar 0))
      (.para (List.replicate n (.inl 0)) (.lamLin (.tvar 0) (buildWordChainDLAL 0 n)))) (some 0) (.var 0))
      (substImp0 (some 0) (.var 0)
        (.para (List.replicate n (.inl 0)) (.lamLin (.tvar 0) (buildWordChainDLAL 0 n)))) :=
    .single (.step0 .betaImp)
  rw [hs2] at hb2
  exact (dlalSteps_appImpL hta).trans hb2

/-- Closed `DLAL` Church addition `addNatDLAL : NatDLAL 1 ⊸ NatDLAL 1 ⊸ NatDLAL 1`. -/
def addNatDLAL : DLALTerm :=
  let N1 := NatDLAL 1
  let F0 := DLALType.lolli (.tvar 0) (.tvar 0)
  .lamLin N1 (.lamLin N1 (.tLam (.lamImp F0
    (.para [.inr (.appImp (.tApp (.var 1) (.tvar 0)) (some 0) (.var 0)),
            .inr (.appImp (.tApp (.var 0) (.tvar 0)) (some 0) (.var 0))]
      (.lamLin (.tvar 0) (.appLin (.var 1) (.appLin (.var 2) (.var 0))))))))

/-- `addNatDLAL` has closed type `NatDLAL 1 ⊸ NatDLAL 1 ⊸ NatDLAL 1`. -/
theorem addNatDLAL_hasType :
    HasDLALType [] [] addNatDLAL (.lolli (NatDLAL 1) (.lolli (NatDLAL 1) (NatDLAL 1))) := by
  let N1 := NatDLAL 1
  let F0 : DLALType := .lolli (.tvar 0) (.tvar 0)
  have htyN1 : tyShift N1 = N1 := rfl
  refine .lamLin (.lamLin (.tLam (.lamImp (.para (Bs := [F0, F0]) ?_ ?_))))
  · rw [List.map_cons, List.map_cons, List.map_nil, Option.map_some, htyN1]
    have ht1 : HasDLALType [F0] [some N1, none]
        (.appImp (.tApp (.var 0) (.tvar 0)) (some 0) (.var 0)) (.para F0) := by
      have hv := @HasDLALType.var [F0] [some N1, none] 0 N1 rfl
      have hta := HasDLALType.tApp hv (B := .tvar 0)
      change HasDLALType [F0] [some N1, none] (.tApp (.var 0) (.tvar 0)) (.imp F0 (.para F0)) at hta
      exact .appImp hta (.cap rfl (.var rfl))
    have ht2 : HasDLALType [F0] [none, some N1]
        (.appImp (.tApp (.var 1) (.tvar 0)) (some 0) (.var 0)) (.para F0) := by
      have hv := @HasDLALType.var [F0] [none, some N1] 1 N1 rfl
      have hta := HasDLALType.tApp hv (B := .tvar 0)
      change HasDLALType [F0] [none, some N1] (.tApp (.var 1) (.tvar 0)) (.imp F0 (.para F0)) at hta
      exact .appImp hta (.cap rfl (.var rfl))
    exact .consLin (.cons (.right N1) (.cons (.left N1) .nil)) ht2
      (.consLin (.cons (.left N1) (.cons .none .nil)) ht1 .nil)
  · refine .lamLin (.appLin (.cons (.right _) (.cons (.left _) (.cons (.right _) .nil)))
      (.var rfl) (.appLin (.cons (.right _) (.cons .none (.cons (.left _) .nil))) (.var rfl) (.var rfl)))

/-- Reduction `addNatDLAL (encodeDLALNat m) (encodeDLALNat n) →* encodeDLALNat (m + n)`. -/
theorem addNatDLAL_red (m n : Nat) :
    DLALSteps (.appLin (.appLin addNatDLAL (encodeDLALNat m)) (encodeDLALNat n))
      (encodeDLALNat (m + n)) := by
  let N1 := NatDLAL 1
  let F0 : DLALType := .lolli (.tvar 0) (.tvar 0)
  have hm_l := (scoped_encodeDLALNat m).1
  have hm_i := (scoped_encodeDLALNat m).2
  have hn_i := (scoped_encodeDLALNat n).2
  have hb1 : DLALSteps (.appLin (.appLin addNatDLAL (encodeDLALNat m)) (encodeDLALNat n))
      (.tLam (.lamImp F0
        (.para [.inr (.appImp (.tApp (encodeDLALNat m) (.tvar 0)) (some 0) (.var 0)),
                .inr (.appImp (.tApp (encodeDLALNat n) (.tvar 0)) (some 0) (.var 0))]
          (.lamLin (.tvar 0) (.appLin (.var 1) (.appLin (.var 2) (.var 0))))))) := by
    have hs1 : substLin0 (encodeDLALNat m)
        (.lamLin N1 (.tLam (.lamImp F0
          (.para [.inr (.appImp (.tApp (.var 1) (.tvar 0)) (some 0) (.var 0)),
                  .inr (.appImp (.tApp (.var 0) (.tvar 0)) (some 0) (.var 0))]
            (.lamLin (.tvar 0) (.appLin (.var 1) (.appLin (.var 2) (.var 0)))))))) =
        .lamLin N1 (.tLam (.lamImp F0
          (.para [.inr (.appImp (.tApp (encodeDLALNat m) (.tvar 0)) (some 0) (.var 0)),
                  .inr (.appImp (.tApp (.var 0) (.tvar 0)) (some 0) (.var 0))]
            (.lamLin (.tvar 0) (.appLin (.var 1) (.appLin (.var 2) (.var 0))))))) := by
      change DLALTerm.lamLin N1 (.tLam (.lamImp F0
        (.para [.inr (.appImp (.tApp (renImp Nat.succ (tyShiftTerm (renLin (· + 1) (encodeDLALNat m)))) (.tvar 0))
                  (some 0) (.var 0)),
                .inr (.appImp (.tApp (.var 0) (.tvar 0)) (some 0) (.var 0))]
          (.lamLin (.tvar 0) (.appLin (.var 1) (.appLin (.var 2) (.var 0))))))) = _
      dsimp only [tyShiftTerm]
      rw [renLin_zero hm_l, tyRenameTerm_encodeDLALNat Nat.succ m, renImp_zero hm_i]
    have h1_raw : DLALSteps (.appLin (.appLin addNatDLAL (encodeDLALNat m)) (encodeDLALNat n))
        (.appLin (substLin0 (encodeDLALNat m) (.lamLin N1 (.tLam (.lamImp F0
          (.para [.inr (.appImp (.tApp (.var 1) (.tvar 0)) (some 0) (.var 0)),
                  .inr (.appImp (.tApp (.var 0) (.tvar 0)) (some 0) (.var 0))]
            (.lamLin (.tvar 0) (.appLin (.var 1) (.appLin (.var 2) (.var 0)))))))))
          (encodeDLALNat n)) := dlalSteps_appLinL (Star.single (.step0 .betaLin))
    rw [hs1] at h1_raw
    let b2 := DLALTerm.tLam (.lamImp F0
      (.para [.inr (.appImp (.tApp (encodeDLALNat m) (.tvar 0)) (some 0) (.var 0)),
              .inr (.appImp (.tApp (.var 0) (.tvar 0)) (some 0) (.var 0))]
        (.lamLin (.tvar 0) (.appLin (.var 1) (.appLin (.var 2) (.var 0))))))
    have hs2 : substLin0 (encodeDLALNat n) b2 =
        .tLam (.lamImp F0
          (.para [.inr (.appImp (.tApp (encodeDLALNat m) (.tvar 0)) (some 0) (.var 0)),
                  .inr (.appImp (.tApp (encodeDLALNat n) (.tvar 0)) (some 0) (.var 0))]
            (.lamLin (.tvar 0) (.appLin (.var 1) (.appLin (.var 2) (.var 0)))))) := by
      change DLALTerm.tLam (.lamImp F0
        (.para [.inr (.appImp (.tApp (substLin _ (encodeDLALNat m))
                  (.tvar 0)) (some 0) (.var 0)),
                .inr (.appImp (.tApp (renImp Nat.succ (tyShiftTerm (encodeDLALNat n))) (.tvar 0)) (some 0) (.var 0))]
          (.lamLin (.tvar 0) (.appLin (.var 1) (.appLin (.var 2) (.var 0)))))) = _
      dsimp only [tyShiftTerm]
      rw [substLin_zero hm_l, tyRenameTerm_encodeDLALNat Nat.succ n, renImp_zero hn_i]
    have h2_raw : DLALSteps (.appLin (.lamLin N1 b2) (encodeDLALNat n))
        (substLin0 (encodeDLALNat n) b2) :=
      Star.single (.step0 .betaLin)
    rw [hs2] at h2_raw
    exact h1_raw.trans h2_raw
  let pm := DLALTerm.para (List.replicate m (.inl 0)) (.lamLin (.tvar 0) (buildWordChainDLAL 0 m))
  let pn := DLALTerm.para (List.replicate n (.inl 0)) (.lamLin (.tvar 0) (buildWordChainDLAL 0 n))
  have hb_args : DLALSteps
      (.para [.inr (.appImp (.tApp (encodeDLALNat m) (.tvar 0)) (some 0) (.var 0)),
              .inr (.appImp (.tApp (encodeDLALNat n) (.tvar 0)) (some 0) (.var 0))]
        (.lamLin (.tvar 0) (.appLin (.var 1) (.appLin (.var 2) (.var 0)))))
      (.para [.inr pm, .inr pn]
        (.lamLin (.tvar 0) (.appLin (.var 1) (.appLin (.var 2) (.var 0))))) :=
    (dlalSteps_paraArg (pre := []) (post := [.inr (.appImp (.tApp (encodeDLALNat n) (.tvar 0)) (some 0) (.var 0))])
      (encodeDLALNat_red_imp0 m)).trans
      (dlalSteps_paraArg (pre := [.inr pm]) (post := []) (encodeDLALNat_red_imp0 n))
  have hb_m1 : DLALSteps
      (.para [.inr pm, .inr pn]
        (.lamLin (.tvar 0) (.appLin (.var 1) (.appLin (.var 2) (.var 0)))))
      (.para (List.replicate m (.inl 0) ++ [.inr pn])
        (.lamLin (.tvar 0) (buildWordChainWithTail (.appLin (.var (m + 1)) (.var 0)) 0 m))) := by
    have hm := DLALStep.step0 (Step0.betaParaPara [] (List.replicate m (.inl 0))
      (.lamLin (.tvar 0) (buildWordChainDLAL 0 m)) [.inr pn]
      (.lamLin (.tvar 0) (.appLin (.var 1) (.appLin (.var 2) (.var 0)))))
    simp only [List.length_nil, List.nil_append, List.length_replicate] at hm
    have hbody : paraMergeLin 0 m
        (.lamLin (.tvar 0) (buildWordChainDLAL 0 m))
        (.lamLin (.tvar 0) (.appLin (.var 1) (.appLin (.var 2) (.var 0)))) =
        .lamLin (.tvar 0) (.appLin
          (.lamLin (.tvar 0) (renLin (liftRen 1 (· + 1)) (buildWordChainDLAL 0 m)))
          (.appLin (.var (m + 1)) (.var 0))) := by
      change DLALTerm.lamLin (.tvar 0) (.appLin
        (renLin (· + 1) (paraMergeSubst 0 m (.lamLin (.tvar 0) (buildWordChainDLAL 0 m)) 0))
        (.appLin (renLin (· + 1) (paraMergeSubst 0 m (.lamLin (.tvar 0) (buildWordChainDLAL 0 m)) 1)) (.var 0))) = _
      simp only [paraMergeSubst, Nat.lt_irrefl, ↓reduceIte, renLin, Nat.sub_self, Nat.zero_add]
      rw [renLin_comp_all.1]
      exact congrArg (DLALTerm.lamLin (.tvar 0))
        (congrArg (fun f => DLALTerm.appLin f (.appLin (.var (m + 1)) (.var 0)))
        (congrArg (DLALTerm.lamLin (.tvar 0)) (renLin_congr_all.1 _ _ _ fun x => by
          cases x with | zero => rfl | succ k => simp [liftRen])))
    rw [hbody] at hm
    have hfin : substLin0 (.appLin (.var (m + 1)) (.var 0))
        (renLin (liftRen 1 (· + 1)) (buildWordChainDLAL 0 m)) =
        buildWordChainWithTail (.appLin (.var (m + 1)) (.var 0)) 0 m := by
      dsimp only [substLin0]
      rw [substLin_renLin_all.1]
      refine substLin_buildWordChainDLAL _ (.appLin (.var (m + 1)) (.var 0)) 0 0 m rfl fun k _ => by
        simp [liftRen]
    exact (Star.single hm).trans (dlalSteps_paraBody (dlalSteps_lamLin
      (hfin ▸ Star.single (.step0 .betaLin))))
  have hb_m2 : DLALSteps
      (.para (List.replicate m (.inl 0) ++ [.inr pn])
        (.lamLin (.tvar 0) (buildWordChainWithTail (.appLin (.var (m + 1)) (.var 0)) 0 m)))
      (.para (List.replicate (m + n) (.inl 0)) (.lamLin (.tvar 0) (buildWordChainDLAL 0 (m + n)))) := by
    have hm := DLALStep.step0 (Step0.betaParaPara (List.replicate m (.inl 0)) (List.replicate n (.inl 0))
      (.lamLin (.tvar 0) (buildWordChainDLAL 0 n)) []
      (.lamLin (.tvar 0) (buildWordChainWithTail (.appLin (.var (m + 1)) (.var 0)) 0 m)))
    simp only [List.length_replicate, List.append_nil, ← List.replicate_add] at hm
    have hbody : paraMergeLin m n
        (.lamLin (.tvar 0) (buildWordChainDLAL 0 n))
        (.lamLin (.tvar 0) (buildWordChainWithTail (.appLin (.var (m + 1)) (.var 0)) 0 m)) =
        .lamLin (.tvar 0) (buildWordChainWithTail
          (.appLin (.lamLin (.tvar 0) (renLin (liftRen 1 (· + (m + 1))) (buildWordChainDLAL 0 n))) (.var 0))
          0 m) := by
      change DLALTerm.lamLin (.tvar 0)
        (substLin (liftLinSubst 1 (paraMergeSubst m n (.lamLin (.tvar 0) (buildWordChainDLAL 0 n))))
          (buildWordChainWithTail (.appLin (.var (m + 1)) (.var 0)) 0 m)) = _
      rw [substLin_buildWordChainWithTail _ (.appLin (.var (m + 1)) (.var 0)) 0 m fun k hk => by
        rw [Nat.zero_add]
        simp only [liftLinSubst, paraMergeSubst, ite_neg' (by omega : ¬ (k + 1 < 1)),
          show k + 1 - 1 = k by omega, ite_pos' hk, renLin]]
      refine congrArg (DLALTerm.lamLin (.tvar 0)) (congrArg (fun tail => buildWordChainWithTail tail 0 m) ?_)
      simp only [substLin, liftLinSubst, ite_neg' (by omega : ¬ (m + 1 < 1)),
        show m + 1 - 1 = m by omega, ite_pos' Nat.zero_lt_one, paraMergeSubst,
        ite_neg' (Nat.lt_irrefl m), ↓reduceIte, renLin_comp_all.1]
      exact congrArg (fun f => DLALTerm.appLin f (.var 0))
        (congrArg (DLALTerm.lamLin (.tvar 0)) (renLin_congr_all.1 _ _ _ fun x => by
          cases x with | zero => rfl | succ k => simp [liftRen]; omega))
    rw [hbody] at hm
    have hfin : substLin0 (.var 0) (renLin (liftRen 1 (· + (m + 1))) (buildWordChainDLAL 0 n)) =
        buildWordChainDLAL (0 + m) n := by
      dsimp only [substLin0]
      rw [substLin_renLin_all.1, ← buildWordChainWithTail_var0 (0 + m) n]
      refine substLin_buildWordChainDLAL _ (.var 0) 0 (0 + m) n rfl fun k _ => by
        simp [liftRen]; omega
    have hstep_tail_raw := dlalSteps_paraBody (args := List.replicate (m + n) (.inl 0))
      (dlalSteps_lamLin (A := .tvar 0)
        (dlalSteps_buildWordChainWithTail (Star.single (DLALStep.step0 (Step0.betaLin (A := .tvar 0)
          (b := renLin (liftRen 1 (· + (m + 1))) (buildWordChainDLAL 0 n)) (a := .var 0)))) 0 m))
    rw [hfin, buildWordChainWithTail_append m n 0] at hstep_tail_raw
    exact (Star.single hm).trans hstep_tail_raw
  exact hb1.trans (dlalSteps_tLam (dlalSteps_lamImp (hb_args.trans (hb_m1.trans hb_m2))))

/-- Constant addition combinator `addConstNatDLAL c : NatDLAL 1 ⊸ NatDLAL 1`. -/
def addConstNatDLAL (c : Nat) : DLALTerm :=
  .appLin addNatDLAL (encodeDLALNat c)

/-- `addConstNatDLAL c` has closed type `NatDLAL 1 ⊸ NatDLAL 1`. -/
theorem addConstNatDLAL_hasType (c : Nat) :
    HasDLALType [] [] (addConstNatDLAL c) (.lolli (NatDLAL 1) (NatDLAL 1)) :=
  .appLin .nil addNatDLAL_hasType (encodeDLALNat_hasType c)

/-- Reduction `addConstNatDLAL c (encodeDLALNat n) →* encodeDLALNat (n + c)`. -/
theorem addConstNatDLAL_red (c n : Nat) :
    DLALSteps (.appLin (addConstNatDLAL c) (encodeDLALNat n)) (encodeDLALNat (n + c)) := by
  rw [Nat.add_comm n c]
  exact addNatDLAL_red c n

private theorem substLin_appChainDLAL (σ : Nat → DLALTerm) {f : DLALTerm}
    (hf : linScoped 0 f = true) (x : DLALTerm) :
    ∀ n : Nat, substLin σ (appChainDLAL f n x) = appChainDLAL f n (substLin σ x)
  | 0 => rfl
  | n + 1 => by
      simp only [appChainDLAL, substLin]
      rw [substLin_zero hf, substLin_appChainDLAL σ hf x n]

/-- Closed `DLAL` constant multiplication `mulConstNatDLAL c : NatDLAL 1 ⊸ §(NatDLAL 1)`. -/
def mulConstNatDLAL (c : Nat) : DLALTerm :=
  let N1 := NatDLAL 1
  .lamLin N1 (.para [.inr (.appImp (.tApp (.var 0) N1) none (addConstNatDLAL c))]
    (.appLin (.var 0) (encodeDLALNat 0)))

/-- `mulConstNatDLAL c` has closed type `NatDLAL 1 ⊸ §(NatDLAL 1)`. -/
theorem mulConstNatDLAL_hasType (c : Nat) :
    HasDLALType [] [] (mulConstNatDLAL c) (.lolli (NatDLAL 1) (.para (NatDLAL 1))) := by
  let N1 := NatDLAL 1
  refine .lamLin (.para (Bs := [.lolli N1 N1]) (.consLin (.cons (.left N1) .nil) ?_ .nil) ?_)
  · have hv := @HasDLALType.var [] [some N1] 0 N1 rfl
    have hta := HasDLALType.tApp hv (B := N1)
    change HasDLALType [] [some N1] (.tApp (.var 0) N1) (.imp (substTyTop N1 (.lolli (.tvar 0) (.tvar 0)))
      (.para (substTyTop N1 (.lolli (.tvar 0) (.tvar 0))))) at hta
    have hty : substTyTop N1 (.lolli (.tvar 0) (.tvar 0)) = .lolli N1 N1 := rfl
    rw [hty] at hta
    exact .appImp hta (.closed (addConstNatDLAL_hasType c))
  · exact .appLin (.cons (.left _) .nil) (.var rfl) (HasDLALType.weaken_empty (encodeDLALNat_hasType 0))

/-- Reduction `mulConstNatDLAL c (encodeDLALNat n) →* .para [] (encodeDLALNat (c * n))`. -/
theorem mulConstNatDLAL_red (c n : Nat) :
    DLALSteps (.appLin (mulConstNatDLAL c) (encodeDLALNat n)) (.para [] (encodeDLALNat (c * n))) := by
  let N1 := NatDLAL 1
  have hca_l := (closed_scoped (addConstNatDLAL_hasType c)).1
  have hc0_l := (scoped_encodeDLALNat 0).1
  have hb1 : DLALSteps (.appLin (mulConstNatDLAL c) (encodeDLALNat n))
      (.para [.inr (.appImp (.tApp (encodeDLALNat n) N1) none (addConstNatDLAL c))]
        (.appLin (.var 0) (encodeDLALNat 0))) := by
    have hs : substLin0 (encodeDLALNat n)
        (.para [.inr (.appImp (.tApp (.var 0) N1) none (addConstNatDLAL c))]
          (.appLin (.var 0) (encodeDLALNat 0))) =
        .para [.inr (.appImp (.tApp (encodeDLALNat n) N1) none (addConstNatDLAL c))]
          (.appLin (.var 0) (encodeDLALNat 0)) := rfl
    exact hs ▸ .single (.step0 .betaLin)
  have hb2 := dlalSteps_paraArg (pre := []) (post := []) (b := .appLin (.var 0) (encodeDLALNat 0))
    (encodeDLALNat_red_closed n N1 hca_l)
  have hb3 : DLALSteps (.para [.inr (.para [] (.lamLin N1 (appChainDLAL (addConstNatDLAL c) n (.var 0))))]
        (.appLin (.var 0) (encodeDLALNat 0)))
      (.para [] (.appLin (.lamLin N1 (appChainDLAL (addConstNatDLAL c) n (.var 0))) (encodeDLALNat 0))) := by
    have hm := DLALStep.step0 (Step0.betaParaPara [] []
      (.lamLin N1 (appChainDLAL (addConstNatDLAL c) n (.var 0))) [] (.appLin (.var 0) (encodeDLALNat 0)))
    simp only [List.length_nil, List.nil_append, paraMergeLin_zero_zero, substLin0_appLin,
      substLin0_var0, substLin0_closed hc0_l] at hm
    exact .single hm
  have hb4 : DLALSteps (.appLin (.lamLin N1 (appChainDLAL (addConstNatDLAL c) n (.var 0))) (encodeDLALNat 0))
      (appChainDLAL (addConstNatDLAL c) n (encodeDLALNat 0)) := by
    have hs : substLin0 (encodeDLALNat 0) (appChainDLAL (addConstNatDLAL c) n (.var 0)) =
        appChainDLAL (addConstNatDLAL c) n (encodeDLALNat 0) :=
      substLin_appChainDLAL _ hca_l (.var 0) n
    exact hs ▸ .single (.step0 .betaLin)
  have hchain : ∀ i : Nat, DLALSteps (appChainDLAL (addConstNatDLAL c) i (encodeDLALNat 0))
      (encodeDLALNat (c * i)) := by
    intro i
    induction i with
    | zero => simp [appChainDLAL]; exact .refl _
    | succ k ih =>
        rw [Nat.mul_succ]
        exact (dlalSteps_appLinR (f := addConstNatDLAL c) ih).trans (addConstNatDLAL_red c (c * k))
  exact (hb1.trans (hb2.trans hb3)).trans (dlalSteps_paraBody (hb4.trans (hchain n)))

/-- Inner tensor-elimination body for `quadStepDLAL : !NatDLAL 1 ⊗ §NatDLAL 1 ⊸ !NatDLAL 1 ⊗ §NatDLAL 1`. -/
private def quadStepInner : DLALTerm :=
  let N1 := NatDLAL 1
  let BN1 := bangDLALTy N1
  let PN1 := DLALType.para N1
  let B := tensorDLALTy BN1 PN1
  .lamLin BN1 (.lamLin PN1
    (.appLin (.tApp (.appLin (dupBang N1) (.var 1)) B)
      (.lamLin BN1 (.lamLin BN1
        (.appLin (.appLin (pairCombinator BN1 PN1)
          (.appLin (mapBang N1 N1 (.appLin succNatDLAL (.appLin succNatDLAL (.var 0)))) (.var 1)))
          (.appLin (.appLin (seqPara N1 N1 1)
            (.appLin (liftParaFun N1 (.lolli N1 N1) addNatDLAL 1) (.appLin (coerceBangToPara N1) (.var 0))))
            (.var 2)))))))

/-- Degree-squaring step combinator `quadStepDLAL : !NatDLAL 1 ⊗ §NatDLAL 1 ⊸ !NatDLAL 1 ⊗ §NatDLAL 1`. -/
def quadStepDLAL : DLALTerm :=
  let N1 := NatDLAL 1
  let B := tensorDLALTy (bangDLALTy N1) (.para N1)
  .lamLin B (.appLin (.tApp (.var 0) B) quadStepInner)

private theorem tyShift_natDLAL1 : tyShift (NatDLAL 1) = NatDLAL 1 := rfl

private theorem tyShift_bang_natDLAL1 : tyShift (bangDLALTy (NatDLAL 1)) = bangDLALTy (NatDLAL 1) := rfl

private theorem tyShift_tensor_natPair :
    tyShift (tensorDLALTy (bangDLALTy (NatDLAL 1)) (.para (NatDLAL 1))) =
      tensorDLALTy (bangDLALTy (NatDLAL 1)) (.para (NatDLAL 1)) := rfl

private theorem tyShift_para_natDLAL1 : tyShift (.para (NatDLAL 1)) = .para (NatDLAL 1) := rfl

private theorem substLin_appLin_eq (σ : Nat → DLALTerm) (f a : DLALTerm) :
    substLin σ (.appLin f a) = .appLin (substLin σ f) (substLin σ a) := rfl

private theorem substLin_lamLin_eq (σ : Nat → DLALTerm) (A : DLALType) (b : DLALTerm) :
    substLin σ (.lamLin A b) = .lamLin A (substLin (liftLinSubst 1 σ) b) := rfl

private theorem substLin_tApp_eq (σ : Nat → DLALTerm) (f : DLALTerm) (B : DLALType) :
    substLin σ (.tApp f B) = .tApp (substLin σ f) B := rfl

private theorem quadStepInner_hasType :
    HasDLALType [] [] quadStepInner
      (.lolli (bangDLALTy (NatDLAL 1))
        (.lolli (.para (NatDLAL 1)) (tensorDLALTy (bangDLALTy (NatDLAL 1)) (.para (NatDLAL 1))))) := by
  let N1 := NatDLAL 1
  let BN1 := bangDLALTy N1
  let PN1 := DLALType.para N1
  let B := tensorDLALTy BN1 PN1
  refine .lamLin (.lamLin ?_)
  have hdup := HasDLALType.weaken_empty (Γ := []) (Δ := [none, none]) (dupBang_hasType N1)
  have hda := HasDLALType.appLin (.cons .none (.cons (.right _) .nil)) hdup
    (@HasDLALType.var [] [none, some BN1] 1 BN1 rfl)
  have hta1 := HasDLALType.tApp hda (B := B)
  change HasDLALType [] [none, some BN1] (.tApp (.appLin (dupBang N1) (.var 1)) B)
    (.lolli (.lolli (substTyTop B (tyShift BN1)) (.lolli (substTyTop B (tyShift BN1)) B)) B) at hta1
  rw [substTyTop_tyShift] at hta1
  refine .appLin (.cons (.right _) (.cons (.left _) .nil)) hta1 (.lamLin (.lamLin ?_))
  have hmap_u : HasDLALType [] [some N1] (.appLin succNatDLAL (.appLin succNatDLAL (.var 0))) N1 :=
    .appLin (.cons (.right N1) .nil) (HasDLALType.weaken_empty succNatDLAL_hasType)
      (.appLin (.cons (.right N1) .nil) (HasDLALType.weaken_empty succNatDLAL_hasType) (.var rfl))
  have hcomp1 : HasDLALType [] [none, some BN1, none, none]
      (.appLin (mapBang N1 N1 (.appLin succNatDLAL (.appLin succNatDLAL (.var 0)))) (.var 1)) BN1 :=
    .appLin (.cons .none (.cons (.right BN1) (.cons .none (.cons .none .nil))))
      (HasDLALType.weaken_empty (mapBang_hasType hmap_u)) (.var rfl)
  have hcb : HasDLALType [] [some BN1, none, none, none]
      (.appLin (coerceBangToPara N1) (.var 0)) PN1 :=
    .appLin (.cons (.right BN1) (.cons .none (.cons .none (.cons .none .nil))))
      (HasDLALType.weaken_empty (coerceBangToPara_hasType N1)) (.var rfl)
  have hadd1 : HasDLALType [] [some BN1, none, none, none]
      (.appLin (liftParaFun N1 (.lolli N1 N1) addNatDLAL 1) (.appLin (coerceBangToPara N1) (.var 0)))
      (.para (.lolli N1 N1)) :=
    .appLin (.cons (.right BN1) (.cons .none (.cons .none (.cons .none .nil))))
      (HasDLALType.weaken_empty (liftParaFun_hasType addNatDLAL_hasType 1)) hcb
  have hseq := HasDLALType.weaken_empty (Γ := []) (Δ := [none, none, none, none]) (seqPara_hasType N1 N1 1)
  have hcomp2 : HasDLALType [] [some BN1, none, some PN1, none]
      (.appLin (.appLin (seqPara N1 N1 1)
        (.appLin (liftParaFun N1 (.lolli N1 N1) addNatDLAL 1) (.appLin (coerceBangToPara N1) (.var 0))))
        (.var 2)) PN1 :=
    .appLin (.cons (.left _) (.cons .none (.cons (.right _) (.cons .none .nil))))
      (.appLin (.cons (.right _) (.cons .none (.cons .none (.cons .none .nil)))) hseq hadd1)
      (.var rfl)
  have hpair := HasDLALType.weaken_empty (Γ := []) (Δ := [none, none, none, none]) (pairCombinator_hasType BN1 PN1)
  exact .appLin (.cons (.right _) (.cons (.left _) (.cons (.right _) (.cons .none .nil))))
    (.appLin (.cons .none (.cons (.right _) (.cons .none (.cons .none .nil)))) hpair hcomp1)
    hcomp2

/-- `quadStepDLAL` has closed type `!NatDLAL 1 ⊗ §NatDLAL 1 ⊸ !NatDLAL 1 ⊗ §NatDLAL 1`. -/
theorem quadStepDLAL_hasType :
    HasDLALType [] [] quadStepDLAL
      (.lolli (tensorDLALTy (bangDLALTy (NatDLAL 1)) (.para (NatDLAL 1)))
        (tensorDLALTy (bangDLALTy (NatDLAL 1)) (.para (NatDLAL 1)))) := by
  let N1 := NatDLAL 1
  let BN1 := bangDLALTy N1
  let PN1 := DLALType.para N1
  let B := tensorDLALTy BN1 PN1
  refine .lamLin ?_
  have hv0 := @HasDLALType.var [] [some B] 0 B rfl
  have hta0 := HasDLALType.tApp hv0 (B := B)
  change HasDLALType [] [some B] (.tApp (.var 0) B)
    (.lolli (.lolli (substTyTop B (tyShift BN1)) (.lolli (substTyTop B (tyShift PN1)) B)) B) at hta0
  rw [substTyTop_tyShift, substTyTop_tyShift] at hta0
  exact .appLin (.cons (.left _) .nil) hta0 (HasDLALType.weaken_empty quadStepInner_hasType)

/-- Base pair `quadBaseDLAL : !NatDLAL 1 ⊗ §NatDLAL 1` encoding `(3, 1)`. -/
def quadBaseDLAL : DLALTerm :=
  let N1 := NatDLAL 1
  pairDLALTerm (bangDLALTy N1) (.para N1) (promoteDLAL N1 (encodeDLALNat 3)) (.para [] (encodeDLALNat 1))

/-- `quadBaseDLAL` has closed type `!NatDLAL 1 ⊗ §NatDLAL 1`. -/
theorem quadBaseDLAL_hasType :
    HasDLALType [] [] quadBaseDLAL (tensorDLALTy (bangDLALTy (NatDLAL 1)) (.para (NatDLAL 1))) :=
  pairDLALTerm_hasType (promoteDLAL_hasType (encodeDLALNat_hasType 3))
    (.para .nil (encodeDLALNat_hasType 1))

/-- Projection `quadProjDLAL : !NatDLAL 1 ⊗ §NatDLAL 1 ⊸ §NatDLAL 1`. -/
def quadProjDLAL : DLALTerm :=
  let N1 := NatDLAL 1
  let BN1 := bangDLALTy N1
  let PN1 := DLALType.para N1
  let B := tensorDLALTy BN1 PN1
  .lamLin B (.appLin (.tApp (.var 0) PN1)
    (.lamLin BN1 (.lamLin PN1 (.appLin (.appLin (discardBang N1 PN1) (.var 1)) (.var 0)))))

/-- `quadProjDLAL` has closed type `!NatDLAL 1 ⊗ §NatDLAL 1 ⊸ §NatDLAL 1`. -/
theorem quadProjDLAL_hasType :
    HasDLALType [] [] quadProjDLAL
      (.lolli (tensorDLALTy (bangDLALTy (NatDLAL 1)) (.para (NatDLAL 1))) (.para (NatDLAL 1))) := by
  let N1 := NatDLAL 1
  let BN1 := bangDLALTy N1
  let PN1 := DLALType.para N1
  let B := tensorDLALTy BN1 PN1
  refine .lamLin ?_
  have hv := @HasDLALType.var [] [some B] 0 B rfl
  have hta := HasDLALType.tApp hv (B := PN1)
  change HasDLALType [] [some B] (.tApp (.var 0) PN1)
    (.lolli (.lolli (substTyTop PN1 (tyShift BN1)) (.lolli (substTyTop PN1 (tyShift PN1)) PN1)) PN1) at hta
  rw [substTyTop_tyShift, substTyTop_tyShift] at hta
  refine .appLin (.cons (.left _) .nil) hta (.lamLin (.lamLin ?_))
  exact .appLin (.cons (.right _) (.cons (.left _) (.cons .none .nil)))
    (.appLin (.cons .none (.cons (.right _) (.cons .none .nil)))
      (HasDLALType.weaken_empty (Γ := []) (Δ := [none, none, none]) (discardBang_hasType N1 PN1))
      (@HasDLALType.var [] [none, some BN1, none] 1 BN1 rfl))
    (@HasDLALType.var [] [some PN1, none, none] 0 PN1 rfl)

/-- Quadratic successor combinator `quadSuccNatDLAL : NatDLAL 1 ⊸ §^2 (NatDLAL 1)` mapping `n ↦ (n + 1)^2`. -/
def quadSuccNatDLAL : DLALTerm :=
  let N1 := NatDLAL 1
  let B := tensorDLALTy (bangDLALTy N1) (.para N1)
  .lamLin N1 (.para [.inr (.appImp (.tApp (.var 0) B) none quadStepDLAL)]
    (.appLin quadProjDLAL (.appLin (.var 0) quadBaseDLAL)))

/-- `quadSuccNatDLAL` has closed type `NatDLAL 1 ⊸ §^2 (NatDLAL 1)`. -/
theorem quadSuccNatDLAL_hasType :
    HasDLALType [] [] quadSuccNatDLAL (.lolli (NatDLAL 1) (paraIter 2 (NatDLAL 1))) := by
  let N1 := NatDLAL 1
  let B := tensorDLALTy (bangDLALTy N1) (.para N1)
  refine .lamLin (.para (Bs := [.lolli B B]) (.consLin (.cons (.left N1) .nil) ?_ .nil) ?_)
  · have hv := @HasDLALType.var [] [some N1] 0 N1 rfl
    have hta := HasDLALType.tApp hv (B := B)
    change HasDLALType [] [some N1] (.tApp (.var 0) B) (.imp (.lolli B B) (.para (.lolli B B))) at hta
    exact .appImp hta (.closed quadStepDLAL_hasType)
  · exact .appLin (.cons (.right _) .nil) (HasDLALType.weaken_empty quadProjDLAL_hasType)
      (.appLin (.cons (.left _) .nil) (.var rfl) (HasDLALType.weaken_empty quadBaseDLAL_hasType))

private def QuadChainInv (i : Nat) (t : DLALTerm) : Prop :=
  ∃ a b, DLALSteps t (pairDLALTerm (bangDLALTy (NatDLAL 1)) (.para (NatDLAL 1)) a b) ∧
    HasDLALType [] [] a (bangDLALTy (NatDLAL 1)) ∧
    RepresentsBangDLAL (fun u => u = encodeDLALNat (2 * i + 3)) a ∧
    HasDLALType [] [] b (.para (NatDLAL 1)) ∧
    DLALSteps b (.para [] (encodeDLALNat ((i + 1) * (i + 1))))

private theorem quadStepDLAL_inv {i : Nat} {t : DLALTerm} (ht : QuadChainInv i t) :
    QuadChainInv (i + 1) (.appLin quadStepDLAL t) := by
  let N1 := NatDLAL 1
  let BN1 := bangDLALTy N1
  let PN1 := DLALType.para N1
  let B := tensorDLALTy BN1 PN1
  obtain ⟨a, b, htab, ha_ty, ha_rep, hb_ty, hb_red⟩ := ht
  have ha_l := (closed_scoped ha_ty).1
  have hb_l := (closed_scoped hb_ty).1
  have hb_i := (closed_scoped hb_ty).2
  have hb1 : DLALSteps (.appLin quadStepDLAL t) (.appLin quadStepDLAL (pairDLALTerm BN1 PN1 a b)) :=
    dlalSteps_appLinR htab
  let inner := DLALTerm.lamLin BN1 (.lamLin PN1
    (.appLin (.tApp (.appLin (dupBang N1) (.var 1)) B)
      (.lamLin BN1 (.lamLin BN1
        (.appLin (.appLin (pairCombinator BN1 PN1)
          (.appLin (mapBang N1 N1 (.appLin succNatDLAL (.appLin succNatDLAL (.var 0)))) (.var 1)))
          (.appLin (.appLin (seqPara N1 N1 1)
            (.appLin (liftParaFun N1 (.lolli N1 N1) addNatDLAL 1) (.appLin (coerceBangToPara N1) (.var 0))))
            (.var 2)))))))
  have hmap_u : HasDLALType [] [some N1] (.appLin succNatDLAL (.appLin succNatDLAL (.var 0))) N1 :=
    .appLin (.cons (.right N1) .nil) (HasDLALType.weaken_empty succNatDLAL_hasType)
      (.appLin (.cons (.right N1) .nil) (HasDLALType.weaken_empty succNatDLAL_hasType) (.var rfl))
  have hcomp1 : HasDLALType [] [none, some BN1, none, none]
      (.appLin (mapBang N1 N1 (.appLin succNatDLAL (.appLin succNatDLAL (.var 0)))) (.var 1)) BN1 :=
    .appLin (.cons .none (.cons (.right BN1) (.cons .none (.cons .none .nil))))
      (HasDLALType.weaken_empty (mapBang_hasType hmap_u)) (.var rfl)
  have hcb : HasDLALType [] [some BN1, none, none, none]
      (.appLin (coerceBangToPara N1) (.var 0)) PN1 :=
    .appLin (.cons (.right BN1) (.cons .none (.cons .none (.cons .none .nil))))
      (HasDLALType.weaken_empty (coerceBangToPara_hasType N1)) (.var rfl)
  have hadd1 : HasDLALType [] [some BN1, none, none, none]
      (.appLin (liftParaFun N1 (.lolli N1 N1) addNatDLAL 1) (.appLin (coerceBangToPara N1) (.var 0)))
      (.para (.lolli N1 N1)) :=
    .appLin (.cons (.right BN1) (.cons .none (.cons .none (.cons .none .nil))))
      (HasDLALType.weaken_empty (liftParaFun_hasType addNatDLAL_hasType 1)) hcb
  have hseq := HasDLALType.weaken_empty (Γ := []) (Δ := [none, none, none, none]) (seqPara_hasType N1 N1 1)
  have hcomp2 : HasDLALType [] [some BN1, none, some PN1, none]
      (.appLin (.appLin (seqPara N1 N1 1)
        (.appLin (liftParaFun N1 (.lolli N1 N1) addNatDLAL 1) (.appLin (coerceBangToPara N1) (.var 0))))
        (.var 2)) PN1 :=
    .appLin (.cons (.left _) (.cons .none (.cons (.right _) (.cons .none .nil))))
      (.appLin (.cons (.right _) (.cons .none (.cons .none (.cons .none .nil)))) hseq hadd1)
      (.var rfl)
  have hpair := HasDLALType.weaken_empty (Γ := []) (Δ := [none, none, none, none]) (pairCombinator_hasType BN1 PN1)
  have hinner_ty : HasDLALType [] [] inner (.lolli BN1 (.lolli PN1 B)) := by
    refine .lamLin (.lamLin ?_)
    have hdup := HasDLALType.weaken_empty (Γ := []) (Δ := [none, none]) (dupBang_hasType N1)
    have hda := HasDLALType.appLin (.cons .none (.cons (.right _) .nil)) hdup
      (@HasDLALType.var [] [none, some BN1] 1 BN1 rfl)
    have hta1 := HasDLALType.tApp hda (B := B)
    change HasDLALType [] [none, some BN1] (.tApp (.appLin (dupBang N1) (.var 1)) B)
      (.lolli (.lolli (substTyTop B (tyShift BN1)) (.lolli (substTyTop B (tyShift BN1)) B)) B) at hta1
    rw [substTyTop_tyShift] at hta1
    refine .appLin (.cons (.right _) (.cons (.left _) .nil)) hta1 (.lamLin (.lamLin ?_))
    exact .appLin (.cons (.right _) (.cons (.left _) (.cons (.right _) (.cons .none .nil))))
      (.appLin (.cons .none (.cons (.right _) (.cons .none (.cons .none .nil)))) hpair hcomp1)
      hcomp2
  have hinner_l : linScoped 0 inner = true := (closed_scoped hinner_ty).1
  have hb2 : DLALSteps (.appLin quadStepDLAL (pairDLALTerm BN1 PN1 a b))
      (.appLin (.appLin inner a) b) := by
    have hs : substLin0 (pairDLALTerm BN1 PN1 a b) (.appLin (.tApp (.var 0) B) inner) =
        .appLin (.tApp (pairDLALTerm BN1 PN1 a b) B) inner := by
      change DLALTerm.appLin (.tApp (substLin0 (pairDLALTerm BN1 PN1 a b) (.var 0)) B)
        (substLin0 (pairDLALTerm BN1 PN1 a b) inner) = _
      rw [substLin0_closed hinner_l]; rfl
    have hst : DLALSteps (.appLin quadStepDLAL (pairDLALTerm BN1 PN1 a b))
        (substLin0 (pairDLALTerm BN1 PN1 a b) (.appLin (.tApp (.var 0) B) inner)) :=
      Star.single (.step0 .betaLin)
    rw [hs] at hst
    exact hst.trans (pairDLALTerm_red BN1 PN1 B inner ha_l hb_l)
  have hdup_cl := (closed_scoped (dupBang_hasType N1)).1
  have hmb_ty := mapBang_hasType hmap_u
  have hmb_cl := (closed_scoped hmb_ty).1
  have hseq_cl := (closed_scoped (seqPara_hasType N1 N1 1)).1
  have hlif_cl := (closed_scoped (liftParaFun_hasType addNatDLAL_hasType 1)).1
  have hcb_cl := (closed_scoped (coerceBangToPara_hasType N1)).1
  have hpc_cl := (closed_scoped (pairCombinator_hasType BN1 PN1)).1
  let k2 := DLALTerm.lamLin BN1 (.lamLin BN1
    (.appLin (.appLin (pairCombinator BN1 PN1)
      (.appLin (mapBang N1 N1 (.appLin succNatDLAL (.appLin succNatDLAL (.var 0)))) (.var 1)))
      (.appLin (.appLin (seqPara N1 N1 1)
        (.appLin (liftParaFun N1 (.lolli N1 N1) addNatDLAL 1) (.appLin (coerceBangToPara N1) (.var 0))))
        b)))
  have hinner_red1 : DLALSteps (.appLin (.appLin inner a) b)
      (.appLin (.tApp (.appLin (dupBang N1) a) B) k2) := by
    let k2body := DLALTerm.lamLin BN1 (.lamLin BN1
      (.appLin (.appLin (pairCombinator BN1 PN1)
        (.appLin (mapBang N1 N1 (.appLin succNatDLAL (.appLin succNatDLAL (.var 0)))) (.var 1)))
        (.appLin (.appLin (seqPara N1 N1 1)
          (.appLin (liftParaFun N1 (.lolli N1 N1) addNatDLAL 1) (.appLin (coerceBangToPara N1) (.var 0))))
          (.var 2))))
    have hs1 : substLin0 a (.lamLin PN1 (.appLin (.tApp (.appLin (dupBang N1) (.var 1)) B) k2body)) =
        .lamLin PN1 (.appLin (.tApp (.appLin (dupBang N1) a) B) k2body) := by
      dsimp only [substLin0]
      rw [substLin_lamLin_eq, substLin_appLin_eq, substLin_tApp_eq, substLin_appLin_eq,
        substLin_zero hdup_cl]
      dsimp only [k2body]
      rw [substLin_lamLin_eq, substLin_lamLin_eq]
      repeat rw [substLin_appLin_eq]
      rw [substLin_zero hpc_cl, substLin_zero hmb_cl, substLin_zero hseq_cl,
        substLin_zero hlif_cl, substLin_zero hcb_cl]
      simp [substLin, liftLinSubst, renLin, renLin_zero ha_l]; rfl
    have h1_raw : DLALSteps (.appLin (.appLin inner a) b)
        (.appLin (substLin0 a (.lamLin PN1 (.appLin (.tApp (.appLin (dupBang N1) (.var 1)) B) k2body))) b) :=
      dlalSteps_appLinL (Star.single (.step0 .betaLin))
    rw [hs1] at h1_raw
    have hs2 : substLin0 b (.appLin (.tApp (.appLin (dupBang N1) a) B) k2body) =
        .appLin (.tApp (.appLin (dupBang N1) a) B) k2 := by
      dsimp only [substLin0]
      rw [substLin_appLin_eq, substLin_tApp_eq, substLin_appLin_eq, substLin_zero hdup_cl, substLin_zero ha_l]
      dsimp only [k2body, k2]
      rw [substLin_lamLin_eq, substLin_lamLin_eq]
      repeat rw [substLin_appLin_eq]
      rw [substLin_zero hpc_cl, substLin_zero hmb_cl, substLin_zero hseq_cl,
        substLin_zero hlif_cl, substLin_zero hcb_cl]
      simp only [substLin, liftLinSubst, Nat.reduceLT, Nat.reduceSub, ↓reduceIte, renLin]
      rw [renLin_zero hb_l, renLin_zero hb_l]
    have h2_raw : DLALSteps (.appLin (.lamLin PN1 (.appLin (.tApp (.appLin (dupBang N1) a) B) k2body)) b)
        (substLin0 b (.appLin (.tApp (.appLin (dupBang N1) a) B) k2body)) :=
      Star.single (.step0 .betaLin)
    rw [hs2] at h2_raw
    exact h1_raw.trans h2_raw
  obtain ⟨va, hva_red, hva_l, hva_i, rfl⟩ := dupBang_red N1 ha_rep
  let pva := promoteDLAL N1 (encodeDLALNat (2 * i + 3))
  have hpva_ty : HasDLALType [] [] pva BN1 := promoteDLAL_hasType (encodeDLALNat_hasType (2 * i + 3))
  have hpva_l := (closed_scoped hpva_ty).1
  let comp1 := DLALTerm.appLin (mapBang N1 N1 (.appLin succNatDLAL (.appLin succNatDLAL (.var 0)))) pva
  let comp2 := DLALTerm.appLin (.appLin (seqPara N1 N1 1)
    (.appLin (liftParaFun N1 (.lolli N1 N1) addNatDLAL 1) (.appLin (coerceBangToPara N1) pva))) b
  have hk2_app : DLALSteps (.appLin (.tApp (.appLin (dupBang N1) a) B) k2)
      (.appLin (.appLin k2 pva) pva) :=
    (dlalSteps_appLinL (dlalSteps_tApp hva_red)).trans
      (pairDLALTerm_red BN1 BN1 B k2 hpva_l hpva_l)
  have hk2_beta : DLALSteps (.appLin (.appLin k2 pva) pva)
      (.appLin (.appLin (pairCombinator BN1 PN1) comp1) comp2) := by
    have hs1 : substLin0 pva
        (.lamLin BN1
          (.appLin (.appLin (pairCombinator BN1 PN1)
            (.appLin (mapBang N1 N1 (.appLin succNatDLAL (.appLin succNatDLAL (.var 0)))) (.var 1)))
            (.appLin (.appLin (seqPara N1 N1 1)
              (.appLin (liftParaFun N1 (.lolli N1 N1) addNatDLAL 1) (.appLin (coerceBangToPara N1) (.var 0))))
              b))) =
        .lamLin BN1
          (.appLin (.appLin (pairCombinator BN1 PN1)
            (.appLin (mapBang N1 N1 (.appLin succNatDLAL (.appLin succNatDLAL (.var 0)))) pva))
            (.appLin (.appLin (seqPara N1 N1 1)
              (.appLin (liftParaFun N1 (.lolli N1 N1) addNatDLAL 1) (.appLin (coerceBangToPara N1) (.var 0))))
              b)) := by
      dsimp only [substLin0]
      rw [substLin_lamLin_eq]
      repeat rw [substLin_appLin_eq]
      rw [substLin_zero hpc_cl, substLin_zero hmb_cl, substLin_zero hseq_cl,
        substLin_zero hlif_cl, substLin_zero hcb_cl, substLin_zero hb_l]
      simp only [substLin, liftLinSubst, ite_pos' Nat.zero_lt_one, ite_neg' (Nat.lt_irrefl 1),
        Nat.sub_self, renLin_zero hpva_l]
      rfl
    have h1_raw : DLALSteps (.appLin (.appLin k2 pva) pva)
        (.appLin (substLin0 pva (.lamLin BN1
          (.appLin (.appLin (pairCombinator BN1 PN1)
            (.appLin (mapBang N1 N1 (.appLin succNatDLAL (.appLin succNatDLAL (.var 0)))) (.var 1)))
            (.appLin (.appLin (seqPara N1 N1 1)
              (.appLin (liftParaFun N1 (.lolli N1 N1) addNatDLAL 1) (.appLin (coerceBangToPara N1) (.var 0))))
              b)))) pva) :=
      dlalSteps_appLinL (Star.single (.step0 .betaLin))
    rw [hs1] at h1_raw
    have hs2 : substLin0 pva
        (.appLin (.appLin (pairCombinator BN1 PN1) comp1)
          (.appLin (.appLin (seqPara N1 N1 1)
            (.appLin (liftParaFun N1 (.lolli N1 N1) addNatDLAL 1) (.appLin (coerceBangToPara N1) (.var 0))))
            b)) =
        .appLin (.appLin (pairCombinator BN1 PN1) comp1) comp2 := by
      dsimp only [substLin0, comp1, comp2]
      repeat rw [substLin_appLin_eq]
      rw [substLin_zero hpc_cl, substLin_zero hmb_cl, substLin_zero hpva_l,
        substLin_zero hseq_cl, substLin_zero hlif_cl, substLin_zero hcb_cl, substLin_zero hb_l]
      rfl
    have h2_raw : DLALSteps (.appLin (.lamLin BN1 (.appLin (.appLin (pairCombinator BN1 PN1) comp1)
        (.appLin (.appLin (seqPara N1 N1 1)
          (.appLin (liftParaFun N1 (.lolli N1 N1) addNatDLAL 1) (.appLin (coerceBangToPara N1) (.var 0))))
          b))) pva)
        (substLin0 pva (.appLin (.appLin (pairCombinator BN1 PN1) comp1)
          (.appLin (.appLin (seqPara N1 N1 1)
            (.appLin (liftParaFun N1 (.lolli N1 N1) addNatDLAL 1) (.appLin (coerceBangToPara N1) (.var 0))))
            b))) :=
      Star.single (.step0 .betaLin)
    rw [hs2] at h2_raw
    exact h1_raw.trans h2_raw
  have hcomp1_ty : HasDLALType [] [] comp1 BN1 := .appLin .nil hmb_ty hpva_ty
  have hcomp2_ty : HasDLALType [] [] comp2 PN1 :=
    .appLin .nil (.appLin .nil (seqPara_hasType N1 N1 1)
      (.appLin .nil (liftParaFun_hasType addNatDLAL_hasType 1)
        (.appLin .nil (coerceBangToPara_hasType N1) hpva_ty))) hb_ty
  have hcomp1_rep : RepresentsBangDLAL (fun u => u = encodeDLALNat (2 * (i + 1) + 3)) comp1 := by
    have hmap_u_l : linScoped 1 (.appLin succNatDLAL (.appLin succNatDLAL (.var 0))) = true :=
      (hasDLALType_scoped.1 hmap_u).1
    have hmap_u_i : impScoped 0 (.appLin succNatDLAL (.appLin succNatDLAL (.var 0))) = true :=
      (hasDLALType_scoped.1 hmap_u).2
    have hstep_u : ∀ v, linScoped 0 v = true → impScoped 0 v = true →
        v = encodeDLALNat (2 * i + 3) →
        ∃ w, DLALSteps (substLin0 v (.appLin succNatDLAL (.appLin succNatDLAL (.var 0)))) w ∧
          linScoped 0 w = true ∧ impScoped 0 w = true ∧ w = encodeDLALNat (2 * (i + 1) + 3) := by
      intro v _ _ hv
      subst hv
      have hsuc_l := (closed_scoped succNatDLAL_hasType).1
      have hsub : substLin0 (encodeDLALNat (2 * i + 3)) (.appLin succNatDLAL (.appLin succNatDLAL (.var 0))) =
          .appLin succNatDLAL (.appLin succNatDLAL (encodeDLALNat (2 * i + 3))) := by
        change DLALTerm.appLin (substLin0 _ succNatDLAL)
          (.appLin (substLin0 _ succNatDLAL) (encodeDLALNat (2 * i + 3))) = _
        rw [substLin0_closed hsuc_l]
      have hred : DLALSteps (.appLin succNatDLAL (.appLin succNatDLAL (encodeDLALNat (2 * i + 3))))
          (encodeDLALNat (2 * (i + 1) + 3)) := by
        rw [show 2 * (i + 1) + 3 = (2 * i + 3 + 1) + 1 by omega]
        exact (dlalSteps_appLinR (succNatDLAL_red (2 * i + 3))).trans (succNatDLAL_red (2 * i + 3 + 1))
      exact ⟨encodeDLALNat (2 * (i + 1) + 3), hsub ▸ hred, (scoped_encodeDLALNat _).1,
        (scoped_encodeDLALNat _).2, rfl⟩
    exact mapBang_red N1 N1 hmap_u_l hmap_u_i hstep_u hpva_l
      (promoteDLAL_spec N1 (scoped_encodeDLALNat _).1 (scoped_encodeDLALNat _).2 rfl)
  have hcomp2_red : DLALSteps comp2 (.para [] (encodeDLALNat ((i + 1 + 1) * (i + 1 + 1)))) := by
    have hcb_pv : ParaVal 1 (fun u => u = encodeDLALNat (2 * i + 3)) (.appLin (coerceBangToPara N1) pva) :=
      coerceBangToPara_red N1 (promoteDLAL_spec N1 (scoped_encodeDLALNat _).1 (scoped_encodeDLALNat _).2 rfl)
    have hcb_red : DLALSteps (.appLin (coerceBangToPara N1) pva) (.para [] (encodeDLALNat (2 * i + 3))) :=
      (paraVal_eq_iff_paraIter (scoped_encodeDLALNat (2 * i + 3)).1).1 hcb_pv
    let fn := DLALTerm.appLin addNatDLAL (encodeDLALNat (2 * i + 3))
    have hfn_l : linScoped 0 fn = true :=
      (closed_scoped (.appLin .nil addNatDLAL_hasType (encodeDLALNat_hasType (2 * i + 3)))).1
    have hadd1_red : DLALSteps (.appLin (liftParaFun N1 (.lolli N1 N1) addNatDLAL 1)
        (.appLin (coerceBangToPara N1) pva)) (paraIterTerm 1 fn) := by
      simpa using liftParaFun_paraIter (d := 1) (k := 0) addNatDLAL_hasType
        (scoped_encodeDLALNat (2 * i + 3)).1 hfn_l hcb_red (.refl _)
    have hsum : (2 * i + 3) + (i + 1) * (i + 1) = (i + 1 + 1) * (i + 1 + 1) := by
      simp only [Nat.two_mul, show (3 : Nat) = 1 + 1 + 1 from rfl,
        Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.add_assoc]
      ac_rfl
    have hstep_add : DLALSteps (.appLin fn (encodeDLALNat ((i + 1) * (i + 1))))
        (paraIterTerm 0 (encodeDLALNat ((i + 1 + 1) * (i + 1 + 1)))) :=
      hsum ▸ addNatDLAL_red (2 * i + 3) ((i + 1) * (i + 1))
    simpa [paraIterTerm] using seqPara_paraIter (d := 1) (k := 0) hfn_l (scoped_encodeDLALNat _).1
      (scoped_encodeDLALNat _).1 hadd1_red hb_red hstep_add
  have hpair_red := pairCombinator_red BN1 PN1 (closed_scoped hcomp1_ty).1 (closed_scoped hcomp2_ty).1
  exact ⟨comp1, comp2,
    hb1.trans (hb2.trans (hinner_red1.trans (hk2_app.trans (hk2_beta.trans hpair_red)))),
    hcomp1_ty, hcomp1_rep, hcomp2_ty, hcomp2_red⟩

/-- Reduction `quadSuccNatDLAL (encodeDLALNat n) →* paraIterTerm 2 (encodeDLALNat ((n + 1) * (n + 1)))`. -/
theorem quadSuccNatDLAL_red (n : Nat) :
    DLALSteps (.appLin quadSuccNatDLAL (encodeDLALNat n))
      (paraIterTerm 2 (encodeDLALNat ((n + 1) * (n + 1)))) := by
  let N1 := NatDLAL 1
  let BN1 := bangDLALTy N1
  let PN1 := DLALType.para N1
  let B := tensorDLALTy BN1 PN1
  have hqs_l := (closed_scoped quadStepDLAL_hasType).1
  have hqp_l := (closed_scoped quadProjDLAL_hasType).1
  have hqb_l := (closed_scoped quadBaseDLAL_hasType).1
  have hb1 : DLALSteps (.appLin quadSuccNatDLAL (encodeDLALNat n))
      (.para [.inr (.appImp (.tApp (encodeDLALNat n) B) none quadStepDLAL)]
        (.appLin quadProjDLAL (.appLin (.var 0) quadBaseDLAL))) := by
    have hs : substLin0 (encodeDLALNat n)
        (.para [.inr (.appImp (.tApp (.var 0) B) none quadStepDLAL)]
          (.appLin quadProjDLAL (.appLin (.var 0) quadBaseDLAL))) =
        .para [.inr (.appImp (.tApp (encodeDLALNat n) B) none quadStepDLAL)]
          (.appLin quadProjDLAL (.appLin (.var 0) quadBaseDLAL)) := rfl
    exact hs ▸ .single (.step0 .betaLin)
  have hb2 := dlalSteps_paraArg (pre := []) (post := [])
    (b := .appLin quadProjDLAL (.appLin (.var 0) quadBaseDLAL))
    (encodeDLALNat_red_closed n B hqs_l)
  have hb3 : DLALSteps (.para [.inr (.para [] (.lamLin B (appChainDLAL quadStepDLAL n (.var 0))))]
        (.appLin quadProjDLAL (.appLin (.var 0) quadBaseDLAL)))
      (.para [] (.appLin quadProjDLAL (.appLin (.lamLin B (appChainDLAL quadStepDLAL n (.var 0))) quadBaseDLAL))) := by
    have hm := DLALStep.step0 (Step0.betaParaPara [] []
      (.lamLin B (appChainDLAL quadStepDLAL n (.var 0))) []
      (.appLin quadProjDLAL (.appLin (.var 0) quadBaseDLAL)))
    simp only [List.length_nil, List.nil_append, paraMergeLin_zero_zero, substLin0_appLin,
      substLin0_var0, substLin0_closed hqp_l, substLin0_closed hqb_l] at hm
    exact .single hm
  have hb4 : DLALSteps (.appLin (.lamLin B (appChainDLAL quadStepDLAL n (.var 0))) quadBaseDLAL)
      (appChainDLAL quadStepDLAL n quadBaseDLAL) := by
    have hs : substLin0 quadBaseDLAL (appChainDLAL quadStepDLAL n (.var 0)) =
        appChainDLAL quadStepDLAL n quadBaseDLAL :=
      substLin_appChainDLAL _ hqs_l (.var 0) n
    exact hs ▸ .single (.step0 .betaLin)
  have hbase_inv : QuadChainInv 0 quadBaseDLAL :=
    ⟨promoteDLAL N1 (encodeDLALNat 3), .para [] (encodeDLALNat 1), .refl _,
      promoteDLAL_hasType (encodeDLALNat_hasType 3),
      promoteDLAL_spec N1 (scoped_encodeDLALNat 3).1 (scoped_encodeDLALNat 3).2 rfl,
      .para .nil (encodeDLALNat_hasType 1), .refl _⟩
  have hchain : ∀ i : Nat, QuadChainInv i (appChainDLAL quadStepDLAL i quadBaseDLAL) := by
    intro i
    induction i with
    | zero => exact hbase_inv
    | succ k ih => exact quadStepDLAL_inv ih
  obtain ⟨an, bn, h_pair, han_ty, han_rep, hbn_ty, hbn_red⟩ := hchain n
  have han_l := (closed_scoped han_ty).1
  have hbn_l := (closed_scoped hbn_ty).1
  have hproj_red : DLALSteps (.appLin quadProjDLAL (appChainDLAL quadStepDLAL n quadBaseDLAL)) bn := by
    have hp1 := dlalSteps_appLinR (f := quadProjDLAL) h_pair
    let k_proj := DLALTerm.lamLin BN1 (.lamLin PN1 (.appLin (.appLin (discardBang N1 PN1) (.var 1)) (.var 0)))
    have hk_ty : HasDLALType [] [] k_proj (.lolli BN1 (.lolli PN1 PN1)) :=
      .lamLin (.lamLin (.appLin (.cons (.right _) (.cons (.left _) .nil))
        (.appLin (.cons .none (.cons (.right _) .nil))
          (HasDLALType.weaken_empty (discardBang_hasType N1 PN1)) (.var rfl))
        (.var rfl)))
    have hk_proj_l : linScoped 0 k_proj = true := (closed_scoped hk_ty).1
    have hdis_l := (closed_scoped (discardBang_hasType N1 PN1)).1
    have hp2 : DLALSteps (.appLin quadProjDLAL (pairDLALTerm BN1 PN1 an bn))
        (.appLin (.appLin k_proj an) bn) := by
      have hs : substLin0 (pairDLALTerm BN1 PN1 an bn) (.appLin (.tApp (.var 0) PN1) k_proj) =
          .appLin (.tApp (pairDLALTerm BN1 PN1 an bn) PN1) k_proj := by
        change DLALTerm.appLin (.tApp (pairDLALTerm BN1 PN1 an bn) PN1)
          (substLin0 (pairDLALTerm BN1 PN1 an bn) k_proj) = _
        rw [substLin0_closed hk_proj_l]
      have hst : DLALSteps (.appLin quadProjDLAL (pairDLALTerm BN1 PN1 an bn))
          (substLin0 (pairDLALTerm BN1 PN1 an bn) (.appLin (.tApp (.var 0) PN1) k_proj)) :=
        Star.single (.step0 .betaLin)
      rw [hs] at hst
      exact hst.trans (pairDLALTerm_red BN1 PN1 PN1 k_proj han_l hbn_l)
    have hp3 : DLALSteps (.appLin (.appLin k_proj an) bn)
        (.appLin (.appLin (discardBang N1 PN1) an) bn) := by
      have hs1 : substLin0 an (.lamLin PN1 (.appLin (.appLin (discardBang N1 PN1) (.var 1)) (.var 0))) =
          .lamLin PN1 (.appLin (.appLin (discardBang N1 PN1) an) (.var 0)) := by
        change DLALTerm.lamLin PN1 (.appLin (.appLin (substLin (liftLinSubst 1 _) (discardBang N1 PN1))
          (renLin (· + 1) an)) (.var 0)) = _
        rw [substLin_zero hdis_l, renLin_zero han_l]
      have h1_raw : DLALSteps (.appLin (.appLin k_proj an) bn)
          (.appLin (substLin0 an (.lamLin PN1 (.appLin (.appLin (discardBang N1 PN1) (.var 1)) (.var 0)))) bn) :=
        dlalSteps_appLinL (Star.single (.step0 .betaLin))
      rw [hs1] at h1_raw
      have hs2 : substLin0 bn (.appLin (.appLin (discardBang N1 PN1) an) (.var 0)) =
          .appLin (.appLin (discardBang N1 PN1) an) bn := by
        change DLALTerm.appLin (.appLin (substLin0 bn (discardBang N1 PN1)) (substLin0 bn an)) bn = _
        rw [substLin0_closed hdis_l, substLin0_closed han_l]
      have h2_raw : DLALSteps (.appLin (.lamLin PN1 (.appLin (.appLin (discardBang N1 PN1) an) (.var 0))) bn)
          (substLin0 bn (.appLin (.appLin (discardBang N1 PN1) an) (.var 0))) :=
        Star.single (.step0 .betaLin)
      rw [hs2] at h2_raw
      exact h1_raw.trans h2_raw
    exact hp1.trans (hp2.trans (hp3.trans (discardBang_red N1 PN1 han_rep bn)))
  exact (hb1.trans (hb2.trans hb3)).trans
    (dlalSteps_paraBody ((dlalSteps_appLinR hb4).trans (hproj_red.trans hbn_red)))


/-! ## Section 2C: Polynomial Clocks (`polyClockBaseDLAL`), `consBitDLAL`, and Depth Raisers -/

/-- Iterated quadratic growth function `pow2iter d x` (`0 ↦ x`, `d + 1 ↦ (pow2iter d x + 1)^2`),
satisfying `x ^ d ≤ pow2iter d x` for all `x ≥ 1`. -/
def pow2iter : Nat → Nat → Nat
  | 0, x => x
  | d + 1, x => (pow2iter d x + 1) * (pow2iter d x + 1)

/-- Monotonicity lower bound `x ≤ pow2iter d x`. -/
theorem id_le_pow2iter (d x : Nat) : x ≤ pow2iter d x := by
  induction d with
  | zero => exact Nat.le_refl x
  | succ k ih =>
      have h1 : x ≤ pow2iter k x + 1 := Nat.le_trans ih (Nat.le_succ _)
      have hpos : 1 ≤ pow2iter k x + 1 := Nat.succ_le_succ (Nat.zero_le _)
      exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ hpos)

/-- Polynomial dominance `x ^ d ≤ pow2iter d x` whenever `1 ≤ x`. -/
theorem pow_le_pow2iter (d x : Nat) (hx : 1 ≤ x) : x ^ d ≤ pow2iter d x := by
  induction d with
  | zero => simp [pow2iter]; exact hx
  | succ k ih =>
      have h1 : x ≤ pow2iter k x + 1 := Nat.le_trans (id_le_pow2iter k x) (Nat.le_succ _)
      have h2 : x ^ k ≤ pow2iter k x + 1 := Nat.le_trans ih (Nat.le_succ _)
      simpa [Nat.pow_succ, pow2iter] using Nat.mul_le_mul h2 h1

/-- Iterated quadratic clock chain `polyClockChainDLAL d : NatDLAL 1 ⊸ §^{2d} (NatDLAL 1)`. -/
def polyClockChainDLAL : Nat → DLALTerm
  | 0 => idDLAL (NatDLAL 1)
  | d + 1 =>
      .lamLin (NatDLAL 1)
        (.appLin (liftParaFun (NatDLAL 1) (paraIter 2 (NatDLAL 1)) quadSuccNatDLAL (2 * d))
          (.appLin (polyClockChainDLAL d) (.var 0)))

/-- `polyClockChainDLAL d` has closed type `NatDLAL 1 ⊸ §^{2d} (NatDLAL 1)`. -/
theorem polyClockChainDLAL_hasType :
    ∀ d : Nat, HasDLALType [] [] (polyClockChainDLAL d) (.lolli (NatDLAL 1) (paraIter (2 * d) (NatDLAL 1)))
  | 0 => idDLAL_hasType (NatDLAL 1)
  | d + 1 => by
      refine .lamLin ?_
      have h1 := HasDLALType.appLin (.cons (.right _) .nil)
        (HasDLALType.weaken_empty (Γ := []) (Δ := [none]) (polyClockChainDLAL_hasType d))
        (@HasDLALType.var [] [some (NatDLAL 1)] 0 (NatDLAL 1) rfl)
      have h2 := HasDLALType.appLin (.cons (.right _) .nil)
        (HasDLALType.weaken_empty (Γ := []) (Δ := [none])
          (liftParaFun_hasType quadSuccNatDLAL_hasType (2 * d))) h1
      change HasDLALType [] [some (NatDLAL 1)] _ (paraIter (2 * d) (paraIter 2 (NatDLAL 1))) at h2
      rwa [paraIter_add, show 2 * d + 2 = 2 * (d + 1) by omega] at h2

/-- Reduction `polyClockChainDLAL d (encodeDLALNat x) →* paraIterTerm (2 * d) (encodeDLALNat (pow2iter d x))`. -/
theorem polyClockChainDLAL_red :
    ∀ (d x : Nat),
      DLALSteps (.appLin (polyClockChainDLAL d) (encodeDLALNat x))
        (paraIterTerm (2 * d) (encodeDLALNat (pow2iter d x)))
  | 0, x => idDLAL_red (NatDLAL 1) (encodeDLALNat x)
  | d + 1, x => by
      let N1 := NatDLAL 1
      let lf := liftParaFun N1 (paraIter 2 N1) quadSuccNatDLAL (2 * d)
      have hlf_l := (closed_scoped (liftParaFun_hasType quadSuccNatDLAL_hasType (2 * d))).1
      have hpc_l := (closed_scoped (polyClockChainDLAL_hasType d)).1
      have hb1 : DLALSteps (.appLin (polyClockChainDLAL (d + 1)) (encodeDLALNat x))
          (.appLin lf (.appLin (polyClockChainDLAL d) (encodeDLALNat x))) := by
        have hs : substLin0 (encodeDLALNat x) (.appLin lf (.appLin (polyClockChainDLAL d) (.var 0))) =
            .appLin lf (.appLin (polyClockChainDLAL d) (encodeDLALNat x)) := by
          dsimp only [substLin0]
          rw [substLin_appLin_eq, substLin_appLin_eq, substLin_zero hlf_l, substLin_zero hpc_l]
          rfl
        have hraw : DLALSteps (.appLin (polyClockChainDLAL (d + 1)) (encodeDLALNat x))
            (substLin0 (encodeDLALNat x) (.appLin lf (.appLin (polyClockChainDLAL d) (.var 0)))) :=
          Star.single (.step0 .betaLin)
        rw [hs] at hraw
        exact hraw
      have hstep := liftParaFun_paraIter (d := 2 * d) (k := 2) quadSuccNatDLAL_hasType
        (scoped_encodeDLALNat (pow2iter d x)).1 (scoped_encodeDLALNat (pow2iter (d + 1) x)).1
        (polyClockChainDLAL_red d x) (quadSuccNatDLAL_red (pow2iter d x))
      rw [show 2 * d + 2 = 2 * (d + 1) by omega] at hstep
      exact hb1.trans hstep

private theorem map_wordArgs_id1 (w : Word) :
    (w.map fun b => if b then (Sum.inl 0 : Sum Nat DLALTerm) else Sum.inl 1).map
      (fun
        | Sum.inl j => Sum.inl (if j = 1 then 1 else if j < 1 then j else j - 1)
        | Sum.inr u => Sum.inr u) =
    w.map fun b => if b then (Sum.inl 0 : Sum Nat DLALTerm) else Sum.inl 1 := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      cases b
      · simp only [List.map_cons, ih]; rfl
      · simp only [List.map_cons, ih]; rfl

private theorem map_wordArgs_rep0 (w : Word) :
    (w.map fun b => if b then (Sum.inl 0 : Sum Nat DLALTerm) else Sum.inl 1).map
      (fun
        | Sum.inl j => Sum.inl (if j = 0 then 0 else if j < 0 then j else j - 1)
        | Sum.inr u => Sum.inr u) =
    List.replicate w.length (Sum.inl 0) := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      cases b
      · simp only [List.map_cons, List.length_cons, List.replicate_succ, ih]; rfl
      · simp only [List.map_cons, List.length_cons, List.replicate_succ, ih]; rfl

private theorem map_wordArgs_shift12 (w : Word) :
    (w.map fun b => if b then (Sum.inl 0 : Sum Nat DLALTerm) else Sum.inl 1).map
      (fun
        | Sum.inl j => Sum.inl (if j = 1 then 2 else if j < 1 then j else j - 1)
        | Sum.inr u => Sum.inr u) =
    w.map fun b => if b then (Sum.inl 0 : Sum Nat DLALTerm) else Sum.inl 2 := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      cases b
      · simp only [List.map_cons, ih]; rfl
      · simp only [List.map_cons, ih]; rfl

private theorem map_wordArgs_shift21 (w : Word) :
    (w.map fun b => if b then (Sum.inl 0 : Sum Nat DLALTerm) else Sum.inl 2).map
      (fun
        | Sum.inl j => Sum.inl (if j = 0 then 0 else if j < 0 then j else j - 1)
        | Sum.inr u => Sum.inr u) =
    w.map fun b => if b then (Sum.inl 0 : Sum Nat DLALTerm) else Sum.inl 1 := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      cases b
      · simp only [List.map_cons, ih]; rfl
      · simp only [List.map_cons, ih]; rfl

/-- Closed word-length projection `wordLenDLAL : WordDLAL ⊸ NatDLAL 1`. -/
def wordLenDLAL : DLALTerm :=
  let F0 : DLALType := .lolli (.tvar 0) (.tvar 0)
  .lamLin WordDLAL (.tLam (.lamImp F0
    (.para [.inr (.appImp (.appImp (.tApp (.var 0) (.tvar 0)) (some 0) (.var 0)) (some 0) (.var 0))]
      (.var 0))))

/-- `wordLenDLAL` has closed type `WordDLAL ⊸ NatDLAL 1`. -/
theorem wordLenDLAL_hasType :
    HasDLALType [] [] wordLenDLAL (.lolli WordDLAL (NatDLAL 1)) := by
  let F0 : DLALType := .lolli (.tvar 0) (.tvar 0)
  refine .lamLin (.tLam (.lamImp (.para (Bs := [F0]) ?_ (.var rfl))))
  refine .consLin (.cons (.left _) .nil) ?_ .nil
  have hv := @HasDLALType.var [F0] [some WordDLAL] 0 WordDLAL rfl
  have hta := HasDLALType.tApp hv (B := .tvar 0)
  change HasDLALType [F0] [some WordDLAL] (.tApp (.var 0) (.tvar 0))
    (.imp F0 (.imp F0 (.para F0))) at hta
  exact .appImp (.appImp hta (.cap rfl (.var rfl))) (.cap rfl (.var rfl))

/-- Reduction `wordLenDLAL (encodeDLALWord w) →* encodeDLALNat w.length`. -/
theorem wordLenDLAL_red (w : Word) :
    DLALSteps (.appLin wordLenDLAL (encodeDLALWord w)) (encodeDLALNat w.length) := by
  let F0 : DLALType := .lolli (.tvar 0) (.tvar 0)
  have hw_l := (closed_scoped (encodeDLALWord_hasType w)).1
  have hw_i := (closed_scoped (encodeDLALWord_hasType w)).2
  have hb1 : DLALSteps (.appLin wordLenDLAL (encodeDLALWord w))
      (.tLam (.lamImp F0
        (.para [.inr (.appImp (.appImp (.tApp (encodeDLALWord w) (.tvar 0)) (some 0) (.var 0)) (some 0) (.var 0))]
          (.var 0)))) := by
    have hs : substLin0 (encodeDLALWord w)
        (.tLam (.lamImp F0
          (.para [.inr (.appImp (.appImp (.tApp (.var 0) (.tvar 0)) (some 0) (.var 0)) (some 0) (.var 0))]
            (.var 0)))) =
        .tLam (.lamImp F0
          (.para [.inr (.appImp (.appImp (.tApp (encodeDLALWord w) (.tvar 0)) (some 0) (.var 0)) (some 0) (.var 0))]
            (.var 0))) := by
      change DLALTerm.tLam (.lamImp F0
        (.para [.inr (.appImp (.appImp (.tApp (renImp Nat.succ (tyShiftTerm (encodeDLALWord w))) (.tvar 0))
          (some 0) (.var 0)) (some 0) (.var 0))] (.var 0))) = _
      dsimp only [tyShiftTerm]
      rw [tyRenameTerm_encodeDLALWord Nat.succ w, renImp_zero hw_i]
    have hraw : DLALSteps (.appLin wordLenDLAL (encodeDLALWord w))
        (substLin0 (encodeDLALWord w) (.tLam (.lamImp F0
          (.para [.inr (.appImp (.appImp (.tApp (.var 0) (.tvar 0)) (some 0) (.var 0)) (some 0) (.var 0))]
            (.var 0))))) :=
      Star.single (.step0 .betaLin)
    rw [hs] at hraw
    exact hraw
  let argsW : List (Sum Nat DLALTerm) := w.map fun b => if b then .inl 0 else .inl 1
  have hall_w : ∀ e ∈ argsW, ∃ j : Nat, e = .inl j := by
    intro e he
    rcases List.mem_map.1 he with ⟨b, _, rfl⟩
    cases b <;> [exact ⟨1, rfl⟩; exact ⟨0, rfl⟩]
  have hta : DLALSteps (.tApp (encodeDLALWord w) (.tvar 0))
      (.lamImp F0 (.lamImp F0 (.para argsW (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length))))) := by
    have hs : tySubstTermTop (.tvar 0)
        (.lamImp F0 (.lamImp F0 (.para argsW (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length))))) =
        .lamImp F0 (.lamImp F0 (.para argsW (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length)))) := by
      have heq : argsW = w.map fun b => Sum.inl (cond b 0 1) := by
        refine List.map_congr_left fun b _ => ?_; cases b <;> rfl
      change DLALTerm.lamImp F0 (.lamImp F0
        (.para (tySubstTermArgs _ argsW) (.lamLin (.tvar 0) (tySubstTerm _ (buildWordChainDLAL 0 w.length))))) = _
      rw [heq, tySubstTermArgs_inl, tySubstTerm_buildWordChainDLAL]
    have hraw : DLALSteps (.tApp (encodeDLALWord w) (.tvar 0))
        (tySubstTermTop (.tvar 0) (.lamImp F0 (.lamImp F0
          (.para argsW (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length)))))) :=
      Star.single (.step0 .betaForall)
    rw [hs] at hraw
    exact hraw
  have hi1 : DLALSteps
      (.appImp (.lamImp F0 (.lamImp F0 (.para argsW (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length)))))
        (some 0) (.var 0))
      (.lamImp F0 (.para argsW (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length)))) := by
    obtain ⟨h1, h2⟩ := substImpPara_inlArgs_var0 1 1 argsW hall_w
    have h1' : argsW.map (fun
        | Sum.inl j => Sum.inl (if j = 1 then 1 else if j < 1 then j else j - 1)
        | Sum.inr u => Sum.inr u) = argsW := map_wordArgs_id1 w
    have hs : substImp0 (some 0) (.var 0)
        (.lamImp F0 (.para argsW (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length)))) =
        .lamImp F0 (.para argsW (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length))) := by
      change DLALTerm.lamImp F0 (.para (substImpPara 1 (some 1) (.var 0) argsW).1
        (substLin (substImpPara 1 (some 1) (.var 0) argsW).2 (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length)))) = _
      rw [h1, h1', (substLin_congr_all.1 _ _ DLALTerm.var h2).trans (substLin_id_all.1 _)]
    have hraw : DLALSteps
        (.appImp (.lamImp F0 (.lamImp F0 (.para argsW (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length)))))
        (some 0) (.var 0))
        (substImp0 (some 0) (.var 0)
          (.lamImp F0 (.para argsW (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length))))) :=
      Star.single (.step0 .betaImp)
    rw [hs] at hraw
    exact hraw
  have hi2 : DLALSteps
      (.appImp (.lamImp F0 (.para argsW (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length)))) (some 0) (.var 0))
      (.para (List.replicate w.length (.inl 0)) (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length))) := by
    obtain ⟨h1, h2⟩ := substImpPara_inlArgs_var0 0 0 argsW hall_w
    have h1' : argsW.map (fun
        | Sum.inl j => Sum.inl (if j = 0 then 0 else if j < 0 then j else j - 1)
        | Sum.inr u => Sum.inr u) = List.replicate w.length (.inl 0) := map_wordArgs_rep0 w
    have hs : substImp0 (some 0) (.var 0)
        (.para argsW (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length))) =
        .para (List.replicate w.length (.inl 0)) (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length)) := by
      change DLALTerm.para (substImpPara 0 (some 0) (.var 0) argsW).1
        (substLin (substImpPara 0 (some 0) (.var 0) argsW).2 (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length))) = _
      rw [h1, h1', (substLin_congr_all.1 _ _ DLALTerm.var h2).trans (substLin_id_all.1 _)]
    have hraw : DLALSteps
        (.appImp (.lamImp F0 (.para argsW (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length)))) (some 0) (.var 0))
        (substImp0 (some 0) (.var 0) (.para argsW (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length)))) :=
      Star.single (.step0 .betaImp)
    rw [hs] at hraw
    exact hraw
  have hmerge : DLALSteps
      (.para [.inr (.para (List.replicate w.length (.inl 0)) (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length)))]
        (.var 0))
      (.para (List.replicate w.length (.inl 0)) (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length))) := by
    have hm := DLALStep.step0 (Step0.betaParaPara [] (List.replicate w.length (.inl 0))
      (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length)) [] (.var 0))
    simp only [List.length_nil, List.nil_append, List.append_nil, paraMergeLin, substLin,
      paraMergeSubst, Nat.lt_irrefl, ↓reduceIte, renLin_id_all.1,
      show renLin (· + 0) = renLin id by rfl] at hm
    exact Star.single hm
  exact hb1.trans (dlalSteps_tLam (dlalSteps_lamImp
    ((dlalSteps_paraArg (pre := []) (post := []) ((dlalSteps_appImpL hi1).trans hi2
      |> fun h => (dlalSteps_appImpL (dlalSteps_appImpL hta)).trans h)).trans hmerge)))

/-- Closed successor of word length `wordLenPlusOneDLAL : WordDLAL ⊸ NatDLAL 1`. -/
def wordLenPlusOneDLAL : DLALTerm :=
  .lamLin WordDLAL (.appLin succNatDLAL (.appLin wordLenDLAL (.var 0)))

/-- `wordLenPlusOneDLAL` has closed type `WordDLAL ⊸ NatDLAL 1`. -/
theorem wordLenPlusOneDLAL_hasType :
    HasDLALType [] [] wordLenPlusOneDLAL (.lolli WordDLAL (NatDLAL 1)) :=
  .lamLin (.appLin (.cons (.right _) .nil) (HasDLALType.weaken_empty succNatDLAL_hasType)
    (.appLin (.cons (.right _) .nil) (HasDLALType.weaken_empty wordLenDLAL_hasType) (.var rfl)))

/-- Reduction `wordLenPlusOneDLAL (encodeDLALWord w) →* encodeDLALNat (w.length + 1)`. -/
theorem wordLenPlusOneDLAL_red (w : Word) :
    DLALSteps (.appLin wordLenPlusOneDLAL (encodeDLALWord w)) (encodeDLALNat (w.length + 1)) := by
  have hsuc_l := (closed_scoped succNatDLAL_hasType).1
  have hwl_l := (closed_scoped wordLenDLAL_hasType).1
  have hs : substLin0 (encodeDLALWord w) (.appLin succNatDLAL (.appLin wordLenDLAL (.var 0))) =
      .appLin succNatDLAL (.appLin wordLenDLAL (encodeDLALWord w)) := by
    dsimp only [substLin0]
    rw [substLin_appLin_eq, substLin_appLin_eq, substLin_zero hsuc_l, substLin_zero hwl_l]
    rfl
  have hb1 : DLALSteps (.appLin wordLenPlusOneDLAL (encodeDLALWord w))
      (substLin0 (encodeDLALWord w) (.appLin succNatDLAL (.appLin wordLenDLAL (.var 0)))) :=
    Star.single (.step0 .betaLin)
  rw [hs] at hb1
  exact hb1.trans ((dlalSteps_appLinR (wordLenDLAL_red w)).trans (succNatDLAL_red w.length))

/-- Closed linear polynomial clock `polyClockBaseDLAL c d : WordDLAL ⊸ §^{2d + 1} (NatDLAL 1)`. -/
def polyClockBaseDLAL (c d : Nat) : DLALTerm :=
  .lamLin WordDLAL
    (.appLin (liftParaFun (NatDLAL 1) (.para (NatDLAL 1)) (mulConstNatDLAL c) (2 * d))
      (.appLin (polyClockChainDLAL d) (.appLin wordLenPlusOneDLAL (.var 0))))

/-- `polyClockBaseDLAL c d` has closed type `WordDLAL ⊸ §^{2d + 1} (NatDLAL 1)`. -/
theorem polyClockBaseDLAL_hasType (c d : Nat) :
    HasDLALType [] [] (polyClockBaseDLAL c d) (.lolli WordDLAL (paraIter (2 * d + 1) (NatDLAL 1))) := by
  refine .lamLin ?_
  have h1 := HasDLALType.appLin (.cons (.right _) .nil)
    (HasDLALType.weaken_empty (Γ := []) (Δ := [none]) wordLenPlusOneDLAL_hasType)
    (@HasDLALType.var [] [some WordDLAL] 0 WordDLAL rfl)
  have h2 := HasDLALType.appLin (.cons (.right _) .nil)
    (HasDLALType.weaken_empty (Γ := []) (Δ := [none]) (polyClockChainDLAL_hasType d)) h1
  have h3 := HasDLALType.appLin (.cons (.right _) .nil)
    (HasDLALType.weaken_empty (Γ := []) (Δ := [none])
      (liftParaFun_hasType (mulConstNatDLAL_hasType c) (2 * d))) h2
  change HasDLALType [] [some WordDLAL] _ (paraIter (2 * d) (paraIter 1 (NatDLAL 1))) at h3
  rwa [paraIter_add] at h3

/-- `polyClockBaseDLAL c d (encodeDLALWord w)` dominates `c * (w.length + 1)^d` and reduces
to `paraIterTerm (2 * d + 1) (encodeDLALNat (c * pow2iter d (w.length + 1)))`. -/
theorem polyClockBaseDLAL_red (c d : Nat) (w : Word) :
    c * (w.length + 1) ^ d ≤ c * pow2iter d (w.length + 1) ∧
    DLALSteps (.appLin (polyClockBaseDLAL c d) (encodeDLALWord w))
      (paraIterTerm (2 * d + 1) (encodeDLALNat (c * pow2iter d (w.length + 1)))) := by
  refine ⟨Nat.mul_le_mul_left c (pow_le_pow2iter d (w.length + 1) (Nat.succ_le_succ (Nat.zero_le _))), ?_⟩
  let lf := liftParaFun (NatDLAL 1) (.para (NatDLAL 1)) (mulConstNatDLAL c) (2 * d)
  have hlf_l := (closed_scoped (liftParaFun_hasType (mulConstNatDLAL_hasType c) (2 * d))).1
  have hpc_l := (closed_scoped (polyClockChainDLAL_hasType d)).1
  have hw1_l := (closed_scoped wordLenPlusOneDLAL_hasType).1
  have hs : substLin0 (encodeDLALWord w)
      (.appLin lf (.appLin (polyClockChainDLAL d) (.appLin wordLenPlusOneDLAL (.var 0)))) =
      .appLin lf (.appLin (polyClockChainDLAL d) (.appLin wordLenPlusOneDLAL (encodeDLALWord w))) := by
    dsimp only [substLin0]
    repeat rw [substLin_appLin_eq]
    rw [substLin_zero hlf_l, substLin_zero hpc_l, substLin_zero hw1_l]
    rfl
  have hb1 : DLALSteps (.appLin (polyClockBaseDLAL c d) (encodeDLALWord w))
      (substLin0 (encodeDLALWord w)
        (.appLin lf (.appLin (polyClockChainDLAL d) (.appLin wordLenPlusOneDLAL (.var 0))))) :=
    Star.single (.step0 .betaLin)
  rw [hs] at hb1
  have harg : DLALSteps (.appLin (polyClockChainDLAL d) (.appLin wordLenPlusOneDLAL (encodeDLALWord w)))
      (paraIterTerm (2 * d) (encodeDLALNat (pow2iter d (w.length + 1)))) :=
    (dlalSteps_appLinR (wordLenPlusOneDLAL_red w)).trans (polyClockChainDLAL_red d (w.length + 1))
  exact hb1.trans (liftParaFun_paraIter (d := 2 * d) (k := 1) (mulConstNatDLAL_hasType c)
    (scoped_encodeDLALNat (pow2iter d (w.length + 1))).1
    (scoped_encodeDLALNat (c * pow2iter d (w.length + 1))).1
    harg (mulConstNatDLAL_red c (pow2iter d (w.length + 1))))

/-- Closed `DLAL` bit-cons combinator `consBitDLAL b : WordDLAL ⊸ WordDLAL`. -/
def consBitDLAL (b : Bool) : DLALTerm :=
  let F0 : DLALType := .lolli (.tvar 0) (.tvar 0)
  .lamLin WordDLAL (.tLam (.lamImp F0 (.lamImp F0
    (.para [.inl (cond b 0 1),
            .inr (.appImp (.appImp (.tApp (.var 0) (.tvar 0)) (some 1) (.var 0)) (some 0) (.var 0))]
      (.lamLin (.tvar 0) (.appLin (.var 1) (.appLin (.var 2) (.var 0))))))))

/-- `consBitDLAL b` has closed type `WordDLAL ⊸ WordDLAL`. -/
theorem consBitDLAL_hasType (b : Bool) :
    HasDLALType [] [] (consBitDLAL b) (.lolli WordDLAL WordDLAL) := by
  let F0 : DLALType := .lolli (.tvar 0) (.tvar 0)
  refine .lamLin (.tLam (.lamImp (.lamImp (.para (Bs := [F0, F0]) ?_ ?_))))
  · refine .consImp (by cases b <;> rfl) (.consLin (.cons (.left _) .nil) ?_ .nil)
    have hv := @HasDLALType.var [F0, F0] [some WordDLAL] 0 WordDLAL rfl
    have hta := HasDLALType.tApp hv (B := .tvar 0)
    change HasDLALType [F0, F0] [some WordDLAL] (.tApp (.var 0) (.tvar 0))
      (.imp F0 (.imp F0 (.para F0))) at hta
    exact .appImp (.appImp hta (.cap rfl (.var rfl))) (.cap rfl (.var rfl))
  · refine .lamLin (.appLin (.cons (.right _) (.cons (.left _) (.cons (.right _) .nil)))
      (.var rfl) (.appLin (.cons (.right _) (.cons .none (.cons (.left _) .nil))) (.var rfl) (.var rfl)))

/-- Reduction `consBitDLAL b (encodeDLALWord w) →* encodeDLALWord (b :: w)`. -/
theorem consBitDLAL_red (b : Bool) (w : Word) :
    DLALSteps (.appLin (consBitDLAL b) (encodeDLALWord w)) (encodeDLALWord (b :: w)) := by
  let F0 : DLALType := .lolli (.tvar 0) (.tvar 0)
  have hw_i := (closed_scoped (encodeDLALWord_hasType w)).2
  have hb1 : DLALSteps (.appLin (consBitDLAL b) (encodeDLALWord w))
      (.tLam (.lamImp F0 (.lamImp F0
        (.para [.inl (cond b 0 1),
                .inr (.appImp (.appImp (.tApp (encodeDLALWord w) (.tvar 0)) (some 1) (.var 0)) (some 0) (.var 0))]
          (.lamLin (.tvar 0) (.appLin (.var 1) (.appLin (.var 2) (.var 0)))))))) := by
    have hs : substLin0 (encodeDLALWord w)
        (.tLam (.lamImp F0 (.lamImp F0
          (.para [.inl (cond b 0 1),
                  .inr (.appImp (.appImp (.tApp (.var 0) (.tvar 0)) (some 1) (.var 0)) (some 0) (.var 0))]
            (.lamLin (.tvar 0) (.appLin (.var 1) (.appLin (.var 2) (.var 0)))))))) =
        .tLam (.lamImp F0 (.lamImp F0
          (.para [.inl (cond b 0 1),
                  .inr (.appImp (.appImp (.tApp (encodeDLALWord w) (.tvar 0)) (some 1) (.var 0)) (some 0) (.var 0))]
            (.lamLin (.tvar 0) (.appLin (.var 1) (.appLin (.var 2) (.var 0))))))) := by
      change DLALTerm.tLam (.lamImp F0 (.lamImp F0
        (.para [.inl (cond b 0 1),
                .inr (.appImp (.appImp (.tApp (renImp Nat.succ (renImp Nat.succ (tyShiftTerm (encodeDLALWord w))))
                  (.tvar 0)) (some 1) (.var 0)) (some 0) (.var 0))]
          (.lamLin (.tvar 0) (.appLin (.var 1) (.appLin (.var 2) (.var 0))))))) = _
      dsimp only [tyShiftTerm]
      rw [tyRenameTerm_encodeDLALWord Nat.succ w, renImp_zero hw_i, renImp_zero hw_i]
    have hraw : DLALSteps (.appLin (consBitDLAL b) (encodeDLALWord w))
        (substLin0 (encodeDLALWord w) (.tLam (.lamImp F0 (.lamImp F0
          (.para [.inl (cond b 0 1),
                  .inr (.appImp (.appImp (.tApp (.var 0) (.tvar 0)) (some 1) (.var 0)) (some 0) (.var 0))]
            (.lamLin (.tvar 0) (.appLin (.var 1) (.appLin (.var 2) (.var 0))))))))) :=
      Star.single (.step0 .betaLin)
    rw [hs] at hraw
    exact hraw
  let argsW : List (Sum Nat DLALTerm) := w.map fun b => if b then .inl 0 else .inl 1
  have hall_w : ∀ e ∈ argsW, ∃ j : Nat, e = .inl j := by
    intro e he
    rcases List.mem_map.1 he with ⟨c, _, rfl⟩
    cases c <;> [exact ⟨1, rfl⟩; exact ⟨0, rfl⟩]
  have hta : DLALSteps (.tApp (encodeDLALWord w) (.tvar 0))
      (.lamImp F0 (.lamImp F0 (.para argsW (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length))))) := by
    have heq : argsW = w.map fun c => Sum.inl (cond c 0 1) := by
      refine List.map_congr_left fun c _ => ?_; cases c <;> rfl
    have hs : tySubstTermTop (.tvar 0)
        (.lamImp F0 (.lamImp F0 (.para argsW (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length))))) =
        .lamImp F0 (.lamImp F0 (.para argsW (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length)))) := by
      change DLALTerm.lamImp F0 (.lamImp F0
        (.para (tySubstTermArgs _ argsW) (.lamLin (.tvar 0) (tySubstTerm _ (buildWordChainDLAL 0 w.length))))) = _
      rw [heq, tySubstTermArgs_inl, tySubstTerm_buildWordChainDLAL]
    have hraw : DLALSteps (.tApp (encodeDLALWord w) (.tvar 0))
        (tySubstTermTop (.tvar 0) (.lamImp F0 (.lamImp F0
          (.para argsW (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length)))))) :=
      Star.single (.step0 .betaForall)
    rw [hs] at hraw
    exact hraw
  let argsW1 : List (Sum Nat DLALTerm) := w.map fun c => if c then .inl 0 else .inl 2
  have hi1 : DLALSteps
      (.appImp (.lamImp F0 (.lamImp F0 (.para argsW (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length)))))
        (some 1) (.var 0))
      (.lamImp F0 (.para argsW1 (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length)))) := by
    obtain ⟨h1, h2⟩ := substImpPara_inlArgs_var0 1 2 argsW hall_w
    have h1' : argsW.map (fun
        | Sum.inl j => Sum.inl (if j = 1 then 2 else if j < 1 then j else j - 1)
        | Sum.inr u => Sum.inr u) = argsW1 := map_wordArgs_shift12 w
    have hs : substImp0 (some 1) (.var 0)
        (.lamImp F0 (.para argsW (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length)))) =
        .lamImp F0 (.para argsW1 (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length))) := by
      change DLALTerm.lamImp F0 (.para (substImpPara 1 (some 2) (.var 0) argsW).1
        (substLin (substImpPara 1 (some 2) (.var 0) argsW).2 (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length)))) = _
      rw [h1, h1', (substLin_congr_all.1 _ _ DLALTerm.var h2).trans (substLin_id_all.1 _)]
    have hraw : DLALSteps
        (.appImp (.lamImp F0 (.lamImp F0 (.para argsW (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length)))))
          (some 1) (.var 0))
        (substImp0 (some 1) (.var 0)
          (.lamImp F0 (.para argsW (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length))))) :=
      Star.single (.step0 .betaImp)
    rw [hs] at hraw
    exact hraw
  have hall_w1 : ∀ e ∈ argsW1, ∃ j : Nat, e = .inl j := by
    intro e he
    rcases List.mem_map.1 he with ⟨c, _, rfl⟩
    cases c <;> [exact ⟨2, rfl⟩; exact ⟨0, rfl⟩]
  have hi2 : DLALSteps
      (.appImp (.lamImp F0 (.para argsW1 (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length)))) (some 0) (.var 0))
      (.para argsW (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length))) := by
    obtain ⟨h1, h2⟩ := substImpPara_inlArgs_var0 0 0 argsW1 hall_w1
    have h1' : argsW1.map (fun
        | Sum.inl j => Sum.inl (if j = 0 then 0 else if j < 0 then j else j - 1)
        | Sum.inr u => Sum.inr u) = argsW := map_wordArgs_shift21 w
    have hs : substImp0 (some 0) (.var 0)
        (.para argsW1 (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length))) =
        .para argsW (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length)) := by
      change DLALTerm.para (substImpPara 0 (some 0) (.var 0) argsW1).1
        (substLin (substImpPara 0 (some 0) (.var 0) argsW1).2 (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length))) = _
      rw [h1, h1', (substLin_congr_all.1 _ _ DLALTerm.var h2).trans (substLin_id_all.1 _)]
    have hraw : DLALSteps
        (.appImp (.lamImp F0 (.para argsW1 (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length)))) (some 0) (.var 0))
        (substImp0 (some 0) (.var 0) (.para argsW1 (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length)))) :=
      Star.single (.step0 .betaImp)
    rw [hs] at hraw
    exact hraw
  have hb_merge : DLALSteps
      (.para [.inl (cond b 0 1), .inr (.para argsW (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length)))]
        (.lamLin (.tvar 0) (.appLin (.var 1) (.appLin (.var 2) (.var 0)))))
      (.para (.inl (cond b 0 1) :: argsW) (.lamLin (.tvar 0) (buildWordChainDLAL 0 (w.length + 1)))) := by
    have hm := DLALStep.step0 (Step0.betaParaPara [.inl (cond b 0 1)] argsW
      (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length)) []
      (.lamLin (.tvar 0) (.appLin (.var 1) (.appLin (.var 2) (.var 0)))))
    simp only [List.length_singleton, List.append_nil, List.singleton_append] at hm
    have hbody : paraMergeLin 1 argsW.length
        (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length))
        (.lamLin (.tvar 0) (.appLin (.var 1) (.appLin (.var 2) (.var 0)))) =
        .lamLin (.tvar 0) (.appLin (.var 1)
          (.appLin (.lamLin (.tvar 0) (renLin (liftRen 1 (· + 2)) (buildWordChainDLAL 0 w.length))) (.var 0))) := by
      change DLALTerm.lamLin (.tvar 0) (.appLin (.var 1)
        (.appLin (renLin (· + 1) (renLin (· + 1) (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length)))) (.var 0))) = _
      rw [renLin_comp_all.1]
      rfl
    rw [hbody] at hm
    have hfin : substLin0 (.var 0) (renLin (liftRen 1 (· + 2)) (buildWordChainDLAL 0 w.length)) =
        buildWordChainDLAL 1 w.length := by
      dsimp only [substLin0]
      rw [substLin_renLin_all.1, ← buildWordChainWithTail_var0 1 w.length]
      refine substLin_buildWordChainDLAL _ (.var 0) 0 1 w.length rfl fun k _ => by
        simp [liftRen]; omega
    have hst := (Star.single hm).trans (dlalSteps_paraBody (dlalSteps_lamLin (dlalSteps_appLinR
      (Star.single (DLALStep.step0 (Step0.betaLin (A := .tvar 0)
        (b := renLin (liftRen 1 (· + 2)) (buildWordChainDLAL 0 w.length)) (a := .var 0)))))))
    rw [hfin] at hst
    exact hst
  have hbit : (Sum.inl (cond b 0 1) : Sum Nat DLALTerm) :: argsW =
      (b :: w).map fun c => if c then .inl 0 else .inl 1 := by
    cases b <;> rfl
  rw [hbit] at hb_merge
  exact hb1.trans (dlalSteps_tLam (dlalSteps_lamImp (dlalSteps_lamImp
    ((dlalSteps_paraArg (pre := [.inl (cond b 0 1)]) (post := [])
      ((dlalSteps_appImpL (dlalSteps_appImpL hta)).trans ((dlalSteps_appImpL hi1).trans hi2))).trans
      hb_merge))))

/-- Iterated linear bit application `appWordChainDLAL f0 f1 w x` folding `w` from outer to inner. -/
def appWordChainDLAL (f0 f1 : DLALTerm) : Word → DLALTerm → DLALTerm
  | [], x => x
  | b :: bs, x => .appLin (cond b f1 f0) (appWordChainDLAL f0 f1 bs x)

private theorem dlalSteps_appWordChainDLAL {f0 f1 : DLALTerm} :
    ∀ (w : Word) {x x' : DLALTerm}, DLALSteps x x' →
      DLALSteps (appWordChainDLAL f0 f1 w x) (appWordChainDLAL f0 f1 w x')
  | [], _, _, hx => hx
  | _ :: bs, _, _, hx => dlalSteps_appLinR (dlalSteps_appWordChainDLAL bs hx)

private theorem substImpPara_word_none {f0 f1 : DLALTerm}
    (h0 : linScoped 0 f0 = true) (h1 : linScoped 0 f1 = true) :
    ∀ w : Word,
      let args := w.map fun b => if b then (Sum.inl 0 : Sum Nat DLALTerm) else .inl 1
      let r1 := substImpPara 1 none f0 args
      let r2 := substImpPara 0 none f1 r1.1
      r2.1 = [] ∧
      (∀ i < w.length, substLin r2.2 (r1.2 i) =
        match w[i]? with | some true => f1 | _ => f0)
  | [] => by dsimp; exact ⟨rfl, fun _ h => by cases h⟩
  | b :: bs => by
      have ih := substImpPara_word_none h0 h1 bs
      cases b with
      | false =>
          refine ⟨ih.1, fun i hi => ?_⟩
          · cases i with
            | zero => simp [substImpPara, substLin_zero h0]
            | succ j => exact ih.2 j (Nat.succ_lt_succ_iff.1 hi)
      | true =>
          refine ⟨ih.1, fun i hi => ?_⟩
          · cases i with
            | zero => simp [substImpPara, substLin]
            | succ j =>
                change substLin _ (renLin Nat.succ _) = _
                rw [substLin_renLin_all.1]
                exact ih.2 j (Nat.succ_lt_succ_iff.1 hi)

private theorem substLin_buildWordChain_word (σ : Nat → DLALTerm) (f0 f1 : DLALTerm) :
    ∀ (i : Nat) (w : Word), σ 0 = .var 0 →
      (∀ k < w.length, σ (i + k + 1) = match w[k]? with | some true => f1 | _ => f0) →
      substLin σ (buildWordChainDLAL i w.length) = appWordChainDLAL f0 f1 w (.var 0)
  | _, [], h0, _ => by simp [buildWordChainDLAL, substLin, appWordChainDLAL, h0]
  | i, b :: bs, h0, hrest => by
      simp only [List.length_cons, buildWordChainDLAL, substLin, appWordChainDLAL]
      have hfst : σ (i + 1) = cond b f1 f0 := by
        cases b <;> simpa using hrest 0 (Nat.zero_lt_succ bs.length)
      have ih := substLin_buildWordChain_word σ f0 f1 (i + 1) bs h0 fun k hk => by
        have hk' := hrest (k + 1) (Nat.succ_lt_succ hk)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hk'
      rw [hfst, ih]

/-- Closed `DLAL` reduction for `encodeDLALWord w [C] none f0 none f1` to
`.para [] (.lamLin C (appWordChainDLAL f0 f1 w (.var 0)))`. -/
theorem encodeDLALWord_red_closed (w : Word) (C : DLALType) {f0 f1 : DLALTerm}
    (h0 : linScoped 0 f0 = true) (h1 : linScoped 0 f1 = true) :
    DLALSteps (.appImp (.appImp (.tApp (encodeDLALWord w) C) none f0) none f1)
      (.para [] (.lamLin C (appWordChainDLAL f0 f1 w (.var 0)))) := by
  let argsW : List (Sum Nat DLALTerm) := w.map fun b => if b then .inl 0 else .inl 1
  have hta : DLALSteps (.tApp (encodeDLALWord w) C)
      (.lamImp (.lolli C C) (.lamImp (.lolli C C)
        (.para argsW (.lamLin C (buildWordChainDLAL 0 w.length))))) := by
    have heq : argsW = w.map fun b => Sum.inl (cond b 0 1) := by
      refine List.map_congr_left fun b _ => ?_; cases b <;> rfl
    have hs : tySubstTermTop C
        (.lamImp (.lolli (.tvar 0) (.tvar 0)) (.lamImp (.lolli (.tvar 0) (.tvar 0))
          (.para argsW (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length))))) =
        .lamImp (.lolli C C) (.lamImp (.lolli C C)
          (.para argsW (.lamLin C (buildWordChainDLAL 0 w.length)))) := by
      change DLALTerm.lamImp (.lolli C C) (.lamImp (.lolli C C)
        (.para (tySubstTermArgs _ argsW) (.lamLin C (tySubstTerm _ (buildWordChainDLAL 0 w.length))))) = _
      rw [heq, tySubstTermArgs_inl, tySubstTerm_buildWordChainDLAL]
    have hraw : DLALSteps (.tApp (encodeDLALWord w) C)
        (tySubstTermTop C (.lamImp (.lolli (.tvar 0) (.tvar 0)) (.lamImp (.lolli (.tvar 0) (.tvar 0))
          (.para argsW (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length)))))) :=
      Star.single (.step0 .betaForall)
    rw [hs] at hraw
    exact hraw
  have hb1 : DLALSteps
      (.appImp (.lamImp (.lolli C C) (.lamImp (.lolli C C)
        (.para argsW (.lamLin C (buildWordChainDLAL 0 w.length))))) none f0)
      (.lamImp (.lolli C C)
        (.para (substImpPara 1 none f0 argsW).1
          (.lamLin C (substLin (liftLinSubst 1 (substImpPara 1 none f0 argsW).2)
            (buildWordChainDLAL 0 w.length))))) :=
    Star.single (.step0 .betaImp)
  obtain ⟨hr2, hslots⟩ := substImpPara_word_none h0 h1 w
  let r1 := substImpPara 1 none f0 argsW
  let r2 := substImpPara 0 none f1 r1.1
  have hb2 : DLALSteps
      (.appImp (.lamImp (.lolli C C)
        (.para r1.1 (.lamLin C (substLin (liftLinSubst 1 r1.2) (buildWordChainDLAL 0 w.length)))))
        none f1)
      (.para [] (.lamLin C (appWordChainDLAL f0 f1 w (.var 0)))) := by
    have hs : substImp0 none f1
        (.para r1.1 (.lamLin C (substLin (liftLinSubst 1 r1.2) (buildWordChainDLAL 0 w.length)))) =
        .para [] (.lamLin C (appWordChainDLAL f0 f1 w (.var 0))) := by
      change DLALTerm.para r2.1 (.lamLin C
        (substLin (liftLinSubst 1 r2.2) (substLin (liftLinSubst 1 r1.2) (buildWordChainDLAL 0 w.length)))) = _
      rw [hr2, substLin_comp_all.1]
      refine congrArg (DLALTerm.para []) (congrArg (DLALTerm.lamLin C) ?_)
      refine substLin_buildWordChain_word _ f0 f1 0 w rfl fun k hk => ?_
      have hk' : 0 + k + 1 = k + 1 := Nat.zero_add _ ▸ rfl
      rw [hk']
      change substLin (liftLinSubst 1 r2.2) (renLin Nat.succ (r1.2 k)) = _
      rw [substLin_renLin_all.1]
      have hfn : (fun x => liftLinSubst 1 r2.2 x.succ) = fun x => renLin Nat.succ (r2.2 x) :=
        funext fun _ => rfl
      rw [hfn, ← renLin_substLin_all.1, hslots k hk]
      cases hwk : w[k]? with
      | none => simp [renLin_zero h0]
      | some bt => cases bt <;> [exact renLin_zero h0 _; exact renLin_zero h1 _]
    have hraw : DLALSteps
        (.appImp (.lamImp (.lolli C C)
          (.para r1.1 (.lamLin C (substLin (liftLinSubst 1 r1.2) (buildWordChainDLAL 0 w.length)))))
          none f1)
        (substImp0 none f1
          (.para r1.1 (.lamLin C (substLin (liftLinSubst 1 r1.2) (buildWordChainDLAL 0 w.length))))) :=
      Star.single (.step0 .betaImp)
    rw [hs] at hraw
    exact hraw
  exact (dlalSteps_appImpL ((dlalSteps_appImpL hta).trans hb1)).trans hb2

/-- Closed `DLAL` word depth-raiser `wordToParaWordDLAL : WordDLAL ⊸ §WordDLAL`. -/
def wordToParaWordDLAL : DLALTerm :=
  .lamLin WordDLAL
    (.para [.inr (.appImp (.appImp (.tApp (.var 0) WordDLAL)
      none (consBitDLAL false)) none (consBitDLAL true))]
      (.appLin (.var 0) (encodeDLALWord [])))

/-- `wordToParaWordDLAL` has closed type `WordDLAL ⊸ §WordDLAL`. -/
theorem wordToParaWordDLAL_hasType :
    HasDLALType [] [] wordToParaWordDLAL (.lolli WordDLAL (.para WordDLAL)) := by
  refine .lamLin (.para (Bs := [.lolli WordDLAL WordDLAL]) (.consLin (.cons (.left _) .nil) ?_ .nil) ?_)
  · have hv := @HasDLALType.var [] [some WordDLAL] 0 WordDLAL rfl
    have hta := HasDLALType.tApp hv (B := WordDLAL)
    change HasDLALType [] [some WordDLAL] (.tApp (.var 0) WordDLAL)
      (.imp (.lolli WordDLAL WordDLAL) (.imp (.lolli WordDLAL WordDLAL) (.para (.lolli WordDLAL WordDLAL)))) at hta
    exact .appImp (.appImp hta (.closed (consBitDLAL_hasType false))) (.closed (consBitDLAL_hasType true))
  · exact .appLin (.cons (.left _) .nil) (.var rfl) (HasDLALType.weaken_empty (encodeDLALWord_hasType []))

/-- Reduction `wordToParaWordDLAL (encodeDLALWord w) →* .para [] (encodeDLALWord w)`. -/
theorem wordToParaWordDLAL_red (w : Word) :
    DLALSteps (.appLin wordToParaWordDLAL (encodeDLALWord w)) (.para [] (encodeDLALWord w)) := by
  have hc0_l := (closed_scoped (consBitDLAL_hasType false)).1
  have hc1_l := (closed_scoped (consBitDLAL_hasType true)).1
  have he_l := (closed_scoped (encodeDLALWord_hasType [])).1
  have hb1 : DLALSteps (.appLin wordToParaWordDLAL (encodeDLALWord w))
      (.para [.inr (.appImp (.appImp (.tApp (encodeDLALWord w) WordDLAL)
        none (consBitDLAL false)) none (consBitDLAL true))]
        (.appLin (.var 0) (encodeDLALWord []))) := by
    have hs : substLin0 (encodeDLALWord w)
        (.para [.inr (.appImp (.appImp (.tApp (.var 0) WordDLAL)
          none (consBitDLAL false)) none (consBitDLAL true))]
          (.appLin (.var 0) (encodeDLALWord []))) =
        .para [.inr (.appImp (.appImp (.tApp (encodeDLALWord w) WordDLAL)
          none (consBitDLAL false)) none (consBitDLAL true))]
          (.appLin (.var 0) (encodeDLALWord [])) := rfl
    exact hs ▸ Star.single (.step0 .betaLin)
  have hb2 := dlalSteps_paraArg (pre := []) (post := []) (b := .appLin (.var 0) (encodeDLALWord []))
    (encodeDLALWord_red_closed w WordDLAL hc0_l hc1_l)
  have hb3 : DLALSteps
      (.para [.inr (.para [] (.lamLin WordDLAL
        (appWordChainDLAL (consBitDLAL false) (consBitDLAL true) w (.var 0))))]
        (.appLin (.var 0) (encodeDLALWord [])))
      (.para [] (.appLin (.lamLin WordDLAL
        (appWordChainDLAL (consBitDLAL false) (consBitDLAL true) w (.var 0))) (encodeDLALWord []))) := by
    have hm := DLALStep.step0 (Step0.betaParaPara [] []
      (.lamLin WordDLAL (appWordChainDLAL (consBitDLAL false) (consBitDLAL true) w (.var 0))) []
      (.appLin (.var 0) (encodeDLALWord [])))
    simp only [List.length_nil, List.nil_append, paraMergeLin_zero_zero, substLin0_appLin,
      substLin0_var0, substLin0_closed he_l] at hm
    exact Star.single hm
  have hsub_chain : ∀ bs : Word,
      substLin0 (encodeDLALWord []) (appWordChainDLAL (consBitDLAL false) (consBitDLAL true) bs (.var 0)) =
      appWordChainDLAL (consBitDLAL false) (consBitDLAL true) bs (encodeDLALWord []) := by
    intro bs
    induction bs with
    | nil => rfl
    | cons b bs ih =>
        dsimp only [appWordChainDLAL]
        cases b with
        | false =>
            change DLALTerm.appLin (substLin0 (encodeDLALWord []) (consBitDLAL false))
              (substLin0 (encodeDLALWord []) (appWordChainDLAL (consBitDLAL false) (consBitDLAL true) bs (.var 0))) = _
            rw [substLin0_closed hc0_l, ih]; rfl
        | true =>
            change DLALTerm.appLin (substLin0 (encodeDLALWord []) (consBitDLAL true))
              (substLin0 (encodeDLALWord []) (appWordChainDLAL (consBitDLAL false) (consBitDLAL true) bs (.var 0))) = _
            rw [substLin0_closed hc1_l, ih]; rfl
  have hb4 : DLALSteps
      (.appLin (.lamLin WordDLAL (appWordChainDLAL (consBitDLAL false) (consBitDLAL true) w (.var 0)))
        (encodeDLALWord []))
      (appWordChainDLAL (consBitDLAL false) (consBitDLAL true) w (encodeDLALWord [])) := by
    have hraw : DLALSteps
        (.appLin (.lamLin WordDLAL (appWordChainDLAL (consBitDLAL false) (consBitDLAL true) w (.var 0)))
          (encodeDLALWord []))
        (substLin0 (encodeDLALWord [])
          (appWordChainDLAL (consBitDLAL false) (consBitDLAL true) w (.var 0))) :=
      Star.single (.step0 .betaLin)
    rw [hsub_chain w] at hraw
    exact hraw
  have hfold : ∀ bs : Word,
      DLALSteps (appWordChainDLAL (consBitDLAL false) (consBitDLAL true) bs (encodeDLALWord []))
        (encodeDLALWord bs) := by
    intro bs
    induction bs with
    | nil => exact .refl _
    | cons b bs ih =>
        dsimp only [appWordChainDLAL]
        cases b <;> exact (dlalSteps_appLinR ih).trans (consBitDLAL_red _ bs)
  exact (hb1.trans (hb2.trans hb3)).trans (dlalSteps_paraBody (hb4.trans (hfold w)))

/-- Multi-level word modal depth raiser `raiseWordParaDLAL a k : §^a WordDLAL ⊸ §^{a + k} WordDLAL`. -/
def raiseWordParaDLAL (a : Nat) : Nat → DLALTerm
  | 0 => idDLAL (paraIter a WordDLAL)
  | k + 1 =>
      .lamLin (paraIter a WordDLAL)
        (.appLin (liftParaFun WordDLAL (.para WordDLAL) wordToParaWordDLAL (a + k))
          (.appLin (raiseWordParaDLAL a k) (.var 0)))

/-- `raiseWordParaDLAL a k` has closed type `§^a WordDLAL ⊸ §^{a + k} WordDLAL`. -/
theorem raiseWordParaDLAL_hasType (a : Nat) :
    ∀ k : Nat, HasDLALType [] [] (raiseWordParaDLAL a k) (.lolli (paraIter a WordDLAL) (paraIter (a + k) WordDLAL))
  | 0 => idDLAL_hasType (paraIter a WordDLAL)
  | k + 1 => by
      refine .lamLin ?_
      have h1 := HasDLALType.appLin (.cons (.right _) .nil)
        (HasDLALType.weaken_empty (Γ := []) (Δ := [none]) (raiseWordParaDLAL_hasType a k))
        (@HasDLALType.var [] [some (paraIter a WordDLAL)] 0 (paraIter a WordDLAL) rfl)
      have h2 := HasDLALType.appLin (.cons (.right _) .nil)
        (HasDLALType.weaken_empty (Γ := []) (Δ := [none])
          (liftParaFun_hasType wordToParaWordDLAL_hasType (a + k))) h1
      change HasDLALType [] [some (paraIter a WordDLAL)] _ (paraIter (a + k) (paraIter 1 WordDLAL)) at h2
      rwa [paraIter_add, Nat.add_assoc] at h2

/-- `raiseWordParaDLAL a k` preserves `paraWordDLAL` while raising modal depth by `k`. -/
theorem raiseWordParaDLAL_red (a : Nat) :
    ∀ (k : Nat) (w : Word) {t : DLALTerm},
      DLALSteps t (paraIterTerm a (encodeDLALWord w)) →
      DLALSteps (.appLin (raiseWordParaDLAL a k) t) (paraIterTerm (a + k) (encodeDLALWord w))
  | 0, _, _, ht => (idDLAL_red _ _).trans ht
  | k + 1, w, t, ht => by
      let lf := liftParaFun WordDLAL (.para WordDLAL) wordToParaWordDLAL (a + k)
      have hlf_l := (closed_scoped (liftParaFun_hasType wordToParaWordDLAL_hasType (a + k))).1
      have hrw_l := (closed_scoped (raiseWordParaDLAL_hasType a k)).1
      have hw_l := (closed_scoped (encodeDLALWord_hasType w)).1
      have hsub : substLin0 t (.appLin lf (.appLin (raiseWordParaDLAL a k) (.var 0))) =
          .appLin lf (.appLin (raiseWordParaDLAL a k) t) := by
        dsimp only [substLin0]
        rw [substLin_appLin_eq, substLin_appLin_eq, substLin_zero hlf_l, substLin_zero hrw_l]
        rfl
      have hb1 : DLALSteps (.appLin (raiseWordParaDLAL a (k + 1)) t)
          (substLin0 t (.appLin lf (.appLin (raiseWordParaDLAL a k) (.var 0)))) :=
        Star.single (.step0 .betaLin)
      rw [hsub] at hb1
      have ih := raiseWordParaDLAL_red a k w ht
      have h2 := liftParaFun_paraIter (d := a + k) (k := 1) wordToParaWordDLAL_hasType
        hw_l hw_l ih (wordToParaWordDLAL_red w)
      rw [Nat.add_assoc] at h2
      exact hb1.trans h2

end PNP.DualLightAffineLogic
