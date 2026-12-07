/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.DualLightAffineComplete
import PNP.SoftLinearLogicComplete

/-!
# Dual Light Affine Logic (`DLAL`): Three-Stack Kernel & Clean Output Extractor

This module constructs the cell-conserving three-stack `BinaryMachine` simulation kernel and clean
word extractor for Dual Light Affine Logic (`DLAL`, Baillot & Terui 2009), bridging
`PNP.DualLightAffineComplete` to `PNP.DualLightAffineFPEquiv`:

1. **Three-Stack Continuation Configurations (`ConfigDLAL`, `TapeAccDLAL`, `unpop3DLAL`):**
   Replaces `LLL`'s exponential `!`-modality with `DLAL`'s intuitionistic arrow `⇒`:
   `ConfigDLAL Q := ∀ α β. (SymDLAL ⊸ α ⊸ α) ⇒ §(ContDLAL Q α β) ⊸ §β`, using linear
   Church 3-tuples `TapeAccDLAL α` for cell-conserving unpop/repush without primitive pairs.
2. **Seven-Action Transition Combinator (`applyConfigActionDLAL`, `configTransDLAL`):**
   Affine head-symbol / state dispatchers preserving `RepresentsConfigDLAL` across single steps.
3. **Initialization, Clock/Word Folding, and Direct Word Extraction (`initRightPaddedConfigDLAL`,
   `clockToConfigFnDLAL`, `wordToConfigFnDLAL`, `extractWordConfigDLAL`):**
   Depth-uniform combinators enabling `bmProgramDLAL` in `PNP.DualLightAffineFPEquiv`, including
   direct `WordDLAL`-instantiated output extraction to `paraWordDLAL` normal form.
-/

set_option autoImplicit false

namespace PNP.DualLightAffineLogic

open PNP.BinaryMachine
open PNP.SoftLinearLogic

/-! ## Section 1: Substitution, Type-Substitution, Masking, and Stack Helpers -/

private theorem congrArg2K {α β γ : Type} (f : α → β → γ) {a₁ a₂ : α} {b₁ b₂ : β}
    (ha : a₁ = a₂) (hb : b₁ = b₂) : f a₁ b₁ = f a₂ b₂ :=
  ha ▸ hb ▸ rfl

private theorem substLin_appLin_eq (σ : Nat → DLALTerm) (f a : DLALTerm) :
    substLin σ (.appLin f a) = .appLin (substLin σ f) (substLin σ a) := rfl

private theorem substLin_lamLin_eq (σ : Nat → DLALTerm) (A : DLALType) (b : DLALTerm) :
    substLin σ (.lamLin A b) = .lamLin A (substLin (liftLinSubst 1 σ) b) := rfl

private theorem substLin_appImp_eq (σ : Nat → DLALTerm) (f : DLALTerm) (s : Option Nat) (a : DLALTerm) :
    substLin σ (.appImp f s a) = .appImp (substLin σ f) s a := rfl

private theorem substLin_tLam_eq (σ : Nat → DLALTerm) (b : DLALTerm) :
    substLin σ (.tLam b) = .tLam (substLin (fun x => tyShiftTerm (σ x)) b) := rfl

private theorem substLin_tApp_eq (σ : Nat → DLALTerm) (f : DLALTerm) (B : DLALType) :
    substLin σ (.tApp f B) = .tApp (substLin σ f) B := rfl

private theorem substLin0_appLin (a f u : DLALTerm) :
    substLin0 a (.appLin f u) = .appLin (substLin0 a f) (substLin0 a u) := rfl

private theorem substLin0_var0 (a : DLALTerm) : substLin0 a (.var 0) = a := rfl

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

private theorem linScoped_appLinArgs (k : Nat) (f : DLALTerm) (args : List DLALTerm) :
    linScoped k (appLinArgs f args) = (linScoped k f && args.all (linScoped k)) := by
  induction args generalizing f with
  | nil => simp [appLinArgs]
  | cons a rest ih =>
      simp only [appLinArgs, ih, linScoped, List.all_cons, Bool.and_assoc]

private theorem linScoped_ge0 {t : DLALTerm} (h : linScoped 0 t = true) (k : Nat) :
    linScoped k t = true :=
  linScoped_mono t (Nat.zero_le k) h

private theorem impScoped_appLinArgs (k : Nat) (f : DLALTerm) (args : List DLALTerm) :
    impScoped k (appLinArgs f args) = (impScoped k f && args.all (impScoped k)) := by
  induction args generalizing f with
  | nil => simp [appLinArgs]
  | cons a rest ih =>
      simp only [appLinArgs, ih, impScoped, List.all_cons, Bool.and_assoc]

private theorem linScoped_wrapLinLams :
    ∀ (k : Nat) (As : List DLALType) (b : DLALTerm),
      linScoped k (wrapLinLams As b) = linScoped (k + As.length) b
  | _, [], _ => rfl
  | k, _ :: As, b => by
      simp only [wrapLinLams, linScoped, List.length_cons]
      rw [linScoped_wrapLinLams (k + 1) As b]
      congr 1; omega

private theorem impScoped_wrapLinLams (k : Nat) :
    ∀ (As : List DLALType) (b : DLALTerm),
      impScoped k (wrapLinLams As b) = impScoped k b
  | [], _ => rfl
  | _ :: As, b => by simp [wrapLinLams, impScoped, impScoped_wrapLinLams k As b]

private theorem substLin_appLinArgs (σ : Nat → DLALTerm) (f : DLALTerm) (args : List DLALTerm) :
    substLin σ (appLinArgs f args) = appLinArgs (substLin σ f) (args.map (substLin σ)) := by
  induction args generalizing f with
  | nil => rfl
  | cons a rest ih => exact ih (.appLin f a)

private theorem substImp_appLinArgs (k : Nat) (s : Option Nat) (arg f : DLALTerm)
    (args : List DLALTerm) :
    substImp k s arg (appLinArgs f args) =
      appLinArgs (substImp k s arg f) (args.map (substImp k s arg)) := by
  induction args generalizing f with
  | nil => rfl
  | cons a rest ih => exact ih (.appLin f a)

private theorem tySubstTerm_appLinArgs (σ : Nat → DLALType) (f : DLALTerm) (args : List DLALTerm) :
    tySubstTerm σ (appLinArgs f args) = appLinArgs (tySubstTerm σ f) (args.map (tySubstTerm σ)) := by
  induction args generalizing f with
  | nil => rfl
  | cons a rest ih => exact ih (.appLin f a)

private theorem tySubstTerm_wrapLinLams (σ : Nat → DLALType) (As : List DLALType) (b : DLALTerm) :
    tySubstTerm σ (wrapLinLams As b) = wrapLinLams (As.map (substTy σ)) (tySubstTerm σ b) := by
  induction As with
  | nil => rfl
  | cons A rest ih => simp [wrapLinLams, tySubstTerm, ih]

private def revSlotK (args : List DLALTerm) (i : Nat) : DLALTerm :=
  if i < args.length then (args[args.length - 1 - i]?).getD (.var 0) else .var (i - args.length)

private theorem substLin_wrapLinLamsK (As : List DLALType) (σ : Nat → DLALTerm) (body : DLALTerm) :
    substLin σ (wrapLinLams As body) = wrapLinLams As (substLin (liftLinSubst As.length σ) body) := by
  induction As generalizing σ with
  | nil =>
      refine substLin_congr_all.1 body _ _ fun i => ?_
      simp only [List.length_nil, liftLinSubst, Nat.add_zero]
      exact ((renLin_congr_all.1 (σ i) _ id fun _ => rfl).trans (renLin_id_all.1 (σ i))).symm
  | cons A rest ih =>
      simp only [wrapLinLams, substLin_lamLin_eq, List.length_cons]
      refine congrArg (DLALTerm.lamLin A) ((ih (liftLinSubst 1 σ)).trans ?_)
      refine congrArg (wrapLinLams rest) (substLin_congr_all.1 body _ _ fun i => ?_)
      by_cases h1 : i < rest.length
      · have h2 : i < rest.length + 1 := by omega
        simp [liftLinSubst, h1, h2]
      · by_cases h2 : i < rest.length + 1
        · have heq : i = rest.length := by omega
          subst heq
          simp [liftLinSubst, renLin]
        · have hne : ¬ (i - rest.length < 1) := by omega
          simp only [liftLinSubst, h1, h2, hne, ↓reduceIte]
          rw [renLin_comp_all.1]
          refine renLin_congr_all.1 _ _ _ fun x => by omega

private theorem dlalSteps_appLinArgsL {f f' : DLALTerm} (h : DLALSteps f f') :
    ∀ args : List DLALTerm, DLALSteps (appLinArgs f args) (appLinArgs f' args)
  | [] => h
  | _a :: rest => dlalSteps_appLinArgsL (dlalSteps_appLinL h) rest

private theorem appLinArgs_wrapLinLams_redK :
    ∀ {As : List DLALType} {args : List DLALTerm} (body : DLALTerm),
      args.length = As.length →
      (∀ a ∈ args, linScoped 0 a = true) →
      DLALSteps (appLinArgs (wrapLinLams As body) args) (substLin (revSlotK args) body)
  | [], [], body, _, _ => by
      have hcong : body = substLin (revSlotK []) body := by
        refine (substLin_id_all.1 body).symm.trans (substLin_congr_all.1 body _ _ fun i => ?_)
        simp [revSlotK]
      change DLALSteps body _
      rw [← hcong]
      exact Star.refl body
  | A :: As', a :: rest, body, hlen, hsc => by
      have hlen' : rest.length = As'.length := by simpa using hlen
      have hsa : linScoped 0 a = true := hsc a (by simp)
      have hsub_wrap :
          substLin0 a (wrapLinLams As' body) =
            wrapLinLams As' (substLin (liftLinSubst As'.length (fun | 0 => a | n + 1 => .var n)) body) :=
        substLin_wrapLinLamsK As' _ body
      have hbeta : DLALSteps (.appLin (wrapLinLams (A :: As') body) a) (substLin0 a (wrapLinLams As' body)) :=
        Star.single (.step0 .betaLin)
      rw [hsub_wrap] at hbeta
      have hrest := appLinArgs_wrapLinLams_redK (As := As') (args := rest)
        (substLin (liftLinSubst As'.length (fun | 0 => a | n + 1 => .var n)) body)
        hlen' (fun x hx => hsc x (by simp [hx]))
      have hcomp :
          substLin (revSlotK rest)
            (substLin (liftLinSubst As'.length (fun | 0 => a | n + 1 => .var n)) body) =
          substLin (revSlotK (a :: rest)) body := by
        rw [substLin_comp_all.1]
        refine substLin_congr_all.1 body _ _ fun i => ?_
        by_cases hlt : i < rest.length
        · have hlt' : i < As'.length := by omega
          have hlt2 : i < (a :: rest).length := by rw [List.length_cons]; omega
          simp only [liftLinSubst, hlt', ↓reduceIte, substLin, revSlotK, hlt, hlt2]
          rw [show (a :: rest).length - 1 - i = (rest.length - 1 - i) + 1 by rw [List.length_cons]; omega,
            List.getElem?_cons_succ]
        · by_cases heq : i = As'.length
          · subst heq
            simp only [liftLinSubst, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self]
            rw [substLin_renLin_all.1, substLin_zero hsa, revSlotK]
            have hlt2 : As'.length < (a :: rest).length := by rw [List.length_cons, hlen']; omega
            have hidx : (a :: rest).length - 1 - As'.length = 0 := by rw [List.length_cons, hlen']; omega
            simp only [hlt2, ↓reduceIte, hidx, List.getElem?_cons_zero, Option.getD_some]
          · have hgt : ¬ (i < As'.length) := by omega
            have hgt_succ : ¬ (i < As'.length + 1) := by omega
            have hge2 : ¬ (i < (a :: rest).length) := by rw [List.length_cons, hlen']; exact hgt_succ
            simp only [liftLinSubst, hgt, ↓reduceIte]
            cases hk : i - As'.length with
            | zero => exact absurd (by omega : i = As'.length) heq
            | succ k =>
                have hge1 : ¬ (k + As'.length < rest.length) := by rw [hlen']; omega
                simp only [renLin, substLin, revSlotK, hge1, ↓reduceIte, hge2]
                congr 1; rw [List.length_cons, hlen']; omega
      rw [hcomp] at hrest
      exact (dlalSteps_appLinArgsL hbeta rest).trans hrest

private theorem dlalSteps_appLinArgs_cong {f : DLALTerm} :
    ∀ (args₁ args₂ : List DLALTerm),
      List.Forall₂ DLALSteps args₁ args₂ →
      DLALSteps (appLinArgs f args₁) (appLinArgs f args₂)
  | [], [], .nil => Star.refl f
  | _a :: r₁, _b :: r₂, .cons hab hrest =>
      (dlalSteps_appLinArgsL (dlalSteps_appLinR hab) r₁).trans
        (dlalSteps_appLinArgs_cong r₁ r₂ hrest)

private theorem substTy_lift_tyShift (σ : Nat → DLALType) (A : DLALType) :
    substTy (liftTySubst σ) (tyShift A) = tyShift (substTy σ A) := by
  dsimp only [tyShift]
  rw [substTy_renTy, renTy_substTy]
  rfl

private theorem substTy_substTop_tyShift (σ : Nat → DLALType)
    (hS : ∀ k, σ (k + 1) = .tvar k) (A : DLALType) :
    substTy σ (tyShift A) = A := by
  dsimp only [tyShift]
  rw [substTy_renTy]
  exact (substTy_congr hS A).trans (substTy_id A)

private theorem tySubstTerm_tyRenameTerm_eq_tyRenameTerm_all :
    (∀ (t : DLALTerm) (σ : Nat → DLALType) (ξ η : Nat → Nat),
      (∀ x, σ (ξ x) = .tvar (η x)) → tySubstTerm σ (tyRenameTerm ξ t) = tyRenameTerm η t) ∧
    (∀ (as : List (Sum Nat DLALTerm)) (σ : Nat → DLALType) (ξ η : Nat → Nat),
      (∀ x, σ (ξ x) = .tvar (η x)) → tySubstTermArgs σ (tyRenameTermArgs ξ as) = tyRenameTermArgs η as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _ _; rfl
  · intro A b ih σ ξ η h
    have hA : substTy σ (renTy ξ A) = renTy η A := by
      rw [substTy_renTy, substTy_congr h, ← renTy_eq_substTy]
    simp [tyRenameTerm, tySubstTerm, hA, ih σ ξ η h]
  · intro _ _ ihf iha σ ξ η h; simp [tyRenameTerm, tySubstTerm, ihf σ ξ η h, iha σ ξ η h]
  · intro A b ih σ ξ η h
    have hA : substTy σ (renTy ξ A) = renTy η A := by
      rw [substTy_renTy, substTy_congr h, ← renTy_eq_substTy]
    simp [tyRenameTerm, tySubstTerm, hA, ih σ ξ η h]
  · intro _ _ _ ihf iha σ ξ η h; simp [tyRenameTerm, tySubstTerm, ihf σ ξ η h, iha σ ξ η h]
  · intro _ _ ihas ihb σ ξ η h; simp [tyRenameTerm, tySubstTerm, ihas σ ξ η h, ihb σ ξ η h]
  · intro b ih σ ξ η h
    refine congrArg DLALTerm.tLam (ih (liftTySubst σ) (liftTyRen 1 ξ) (liftTyRen 1 η) fun x => ?_)
    cases x with
    | zero => rfl
    | succ n => simp [liftTyRen, liftTySubst, tyShift, renTy, h n]
  · intro f B ih σ ξ η h
    have hB : substTy σ (renTy ξ B) = renTy η B := by
      rw [substTy_renTy, substTy_congr h, ← renTy_eq_substTy]
    simp [tyRenameTerm, tySubstTerm, hB, ih σ ξ η h]
  · intro _ _ _ _; rfl
  · intro _ _ ihas σ ξ η h; simp [tyRenameTermArgs, tySubstTermArgs, ihas σ ξ η h]
  · intro _ _ ihu ihas σ ξ η h; simp [tyRenameTermArgs, tySubstTermArgs, ihu σ ξ η h, ihas σ ξ η h]

private theorem tySubstTerm_lift1_doubleShift (A : DLALType) (t : DLALTerm) :
    tySubstTerm (liftTySubst (fun | 0 => A | n + 1 => .tvar n)) (tyShiftTerm (tyShiftTerm t)) =
      tyShiftTerm t := by
  dsimp only [tyShiftTerm]
  rw [tyRenameTerm_comp_all.1]
  exact tySubstTerm_tyRenameTerm_eq_tyRenameTerm_all.1 t _ _ Nat.succ fun x => rfl

private theorem tyShift_symDLALTy : tyShift symDLALTy = symDLALTy := by
  dsimp only [tyShift]
  rw [renTy_eq_substTy]
  exact substTy_symDLALTy _

private theorem tySubstTerm_finValDLAL (σ : Nat → DLALType) (n i : Nat) :
    tySubstTerm σ (finValDLAL n i) = finValDLAL n i := by
  dsimp only [finValDLAL]
  rw [tySubstTerm, tySubstTerm_wrapLinLams]
  have hrep : (List.replicate (max 1 n) (DLALType.tvar 0)).map (substTy (liftTySubst σ)) =
      List.replicate (max 1 n) (.tvar 0) := by
    induction max 1 n with
    | zero => rfl
    | succ m ih => exact congrArg (.tvar 0 :: ·) ih
  rw [hrep]; rfl

private theorem tySubstTerm_symValDLAL (σ : Nat → DLALType) (s : BinaryMachine.Symbol) :
    tySubstTerm σ (symValDLAL s) = symValDLAL s :=
  tySubstTerm_finValDLAL σ 3 (symToNatDLAL s)

private theorem tySubstTerm_finCaseClosedDLAL (σ : Nat → DLALType) (n : Nat) (C : DLALType)
    (br : Nat → DLALTerm) :
    tySubstTerm σ (finCaseClosedDLAL n C br) =
      finCaseClosedDLAL n (substTy σ C) (fun i => tySubstTerm σ (br i)) := by
  dsimp only [finCaseClosedDLAL]
  simp only [tySubstTerm, substTy_finDLALTy, tySubstTerm_appLinArgs]
  congr 2
  rw [List.map_ofFn]
  rfl

private def maskLinCtx : LinCtx → (Nat → Bool) → LinCtx
  | [], _ => []
  | o :: rest, m => (if m 0 then o else none) :: maskLinCtx rest (fun i => m (i + 1))

private theorem maskLinCtx_length (Δ : LinCtx) (m : Nat → Bool) :
    (maskLinCtx Δ m).length = Δ.length := by
  induction Δ generalizing m with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ (ih _)

private theorem maskLinCtx_allTrue : ∀ Δ : LinCtx, maskLinCtx Δ (fun _ => true) = Δ
  | [] => rfl
  | _ :: rest => congrArg (_ :: ·) (maskLinCtx_allTrue rest)

private theorem ctxSplit_mask :
    ∀ (Δ : LinCtx) (m₁ m₂ m : Nat → Bool),
      (∀ i < Δ.length, m₁ i = true → m₂ i = false) →
      (∀ i < Δ.length, (m₁ i || m₂ i) = m i) →
      CtxSplit (maskLinCtx Δ m₁) (maskLinCtx Δ m₂) (maskLinCtx Δ m)
  | [], _, _, _, _, _ => .nil
  | o :: rest, m₁, m₂, m, hdisj, hunion => by
      have hm₁ : ∀ i < rest.length, m₁ (i + 1) = true → m₂ (i + 1) = false :=
        fun i hi => hdisj (i + 1) (Nat.succ_lt_succ hi)
      have hm₂ : ∀ i < rest.length, (m₁ (i + 1) || m₂ (i + 1)) = m (i + 1) :=
        fun i hi => hunion (i + 1) (Nat.succ_lt_succ hi)
      have ih := ctxSplit_mask rest (fun i => m₁ (i + 1)) (fun i => m₂ (i + 1)) (fun i => m (i + 1)) hm₁ hm₂
      have h0d := hdisj 0 (Nat.zero_lt_succ _)
      have h0u := hunion 0 (Nat.zero_lt_succ _)
      cases o with
      | none =>
          simp only [maskLinCtx, ite_self] at ih ⊢
          exact .cons .none ih
      | some A =>
          cases hb1 : m₁ 0 <;> cases hb2 : m₂ 0 <;> simp only [hb1, hb2] at h0d h0u
          · simp only [maskLinCtx, hb1, hb2, ← h0u]; exact .cons .none ih
          · simp only [maskLinCtx, hb1, hb2, ← h0u]; exact .cons (.right A) ih
          · simp only [maskLinCtx, hb1, hb2, ← h0u]; exact .cons (.left A) ih
          · exact absurd (h0d trivial) (by simp)

private theorem linWeaken_mask_mono :
    ∀ (Δ : LinCtx) (m₁ m₂ : Nat → Bool),
      (∀ i < Δ.length, m₁ i = true → m₂ i = true) →
      LinWeaken (maskLinCtx Δ m₁) (maskLinCtx Δ m₂)
  | [], _, _, _ => fun _ _ h => h
  | o :: rest, m₁, m₂, hmono => by
      have ih := linWeaken_mask_mono rest (fun i => m₁ (i + 1)) (fun i => m₂ (i + 1))
        fun i hi => hmono (i + 1) (Nat.succ_lt_succ hi)
      intro i T hi
      cases i with
      | zero =>
          simp only [maskLinCtx, List.getElem?_cons_zero, Option.some.injEq] at hi ⊢
          cases o with
          | none => simp at hi
          | some A =>
              cases hm1 : m₁ 0
              · simp [hm1] at hi
              · have hm2 : m₂ 0 = true := hmono 0 (Nat.zero_lt_succ _) hm1
                simp [hm1] at hi; simp [hm2, hi]
      | succ j =>
          simp only [maskLinCtx, List.getElem?_cons_succ] at hi ⊢
          exact ih j T hi

private theorem hasDLALType_mask_var (Γ : ImpCtx) :
    ∀ (Δ : LinCtx) (m : Nat → Bool) (i : Nat) (C : DLALType),
      Δ[i]? = some (some C) → m i = true →
      HasDLALType Γ (maskLinCtx Δ m) (.var i) C
  | [], _, _, _, hg, _ => by simp at hg
  | o :: rest, m, 0, C, hg, hm => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
      subst hg
      refine .var ?_
      simp [maskLinCtx, hm]
  | _ :: rest, m, i + 1, C, hg, hm => by
      simp only [List.getElem?_cons_succ] at hg
      have hih := hasDLALType_mask_var Γ rest (fun j => m (j + 1)) i C hg hm
      cases hih with | var h => exact .var h

private theorem ctxSplit_mask_len (Δ : LinCtx) (n : Nat) (hn : Δ.length = n)
    (m₁ m₂ m : Nat → Bool)
    (hdisj : ∀ i < n, m₁ i = true → m₂ i = false)
    (hunion : ∀ i < n, (m₁ i || m₂ i) = m i) :
    CtxSplit (maskLinCtx Δ m₁) (maskLinCtx Δ m₂) (maskLinCtx Δ m) :=
  ctxSplit_mask Δ m₁ m₂ m (hn ▸ hdisj) (hn ▸ hunion)

private theorem linWeaken_mask_mono_len (Δ : LinCtx) (n : Nat) (hn : Δ.length = n)
    (m₁ m₂ : Nat → Bool) (hmono : ∀ i < n, m₁ i = true → m₂ i = true) :
    LinWeaken (maskLinCtx Δ m₁) (maskLinCtx Δ m₂) :=
  linWeaken_mask_mono Δ m₁ m₂ (hn ▸ hmono)

private theorem hasDLALType_mask_closed {Γ : ImpCtx} {Δ : LinCtx} {t : DLALTerm} {A : DLALType}
    (ht : HasDLALType [] [] t A) :
    HasDLALType Γ (maskLinCtx Δ (fun _ => false)) t A := by
  have h1 : HasDLALType Γ [] t A := by
    simpa [renImp_id_all.1] using hasDLALType_renImp.1 ht (Γ' := Γ) (ρ := id)
      (fun _ _ h => by simp at h)
  have hw : LinWeaken [] (maskLinCtx Δ (fun _ => false)) := fun i _ h => by simp at h
  exact hasDLALType_weakenLin.1 h1 hw

/-! ## Section 2: Three-Stack Types & Cell/Acc/Unpop Combinators -/

/-- Decode a symbol index in `{0, 1, 2}` back into `BinaryMachine.Symbol`. -/
def natToSymDLAL : Nat → BinaryMachine.Symbol
  | 0 => none
  | 1 => some false
  | _ => some true

/-- Round-trip property `natToSymDLAL (symToNatDLAL s) = s`. -/
theorem natToSymDLAL_symToNatDLAL (s : BinaryMachine.Symbol) :
    natToSymDLAL (symToNatDLAL s) = s := by
  cases s with | none => rfl | some b => cases b <;> rfl

/-- Step-function type `SymDLAL ⊸ A ⊸ A` stored inside a polymorphic stack cell. -/
def StepFnTyDLAL (A : DLALType) : DLALType :=
  .lolli symDLALTy (.lolli A A)

private theorem substTy_stepFnTyDLAL (σ : Nat → DLALType) (A : DLALType) :
    substTy σ (StepFnTyDLAL A) = StepFnTyDLAL (substTy σ A) := by
  simp [StepFnTyDLAL, substTy, substTy_symDLALTy]

/-- Church-encoded linear 3-tuple accumulator `TapeAccDLAL A` returned when unpopping a stack cell:
`∀ α. ((SymDLAL ⊸ ↑A ⊸ ↑A) ⊸ SymDLAL ⊸ (↑A ⊸ ↑A) ⊸ α) ⊸ α`. -/
def TapeAccDLAL (A : DLALType) : DLALType :=
  .forallTy (.lolli (.lolli (StepFnTyDLAL (tyShift A))
    (.lolli symDLALTy (.lolli (.lolli (tyShift A) (tyShift A)) (.tvar 0)))) (.tvar 0))

private theorem substTy_tapeAccDLAL (σ : Nat → DLALType) (A : DLALType) :
    substTy σ (TapeAccDLAL A) = TapeAccDLAL (substTy σ A) := by
  simp only [TapeAccDLAL, substTy, substTy_stepFnTyDLAL, substTy_symDLALTy,
    substTy_lift_tyShift]
  rfl

/-- Five-argument configuration continuation type `ContDLAL Q A B`:
`(A ⊸ A) ⊸ (A ⊸ A) ⊸ (A ⊸ A) ⊸ SymDLAL ⊸ FinDLAL (max 1 Q) ⊸ B`. -/
def ContDLAL (Q : Nat) (A B : DLALType) : DLALType :=
  .lolli (.lolli A A) (.lolli (.lolli A A) (.lolli (.lolli A A)
    (.lolli symDLALTy (.lolli (finDLALTy (max 1 Q)) B))))

private theorem substTy_contDLAL (σ : Nat → DLALType) (Q : Nat) (A B : DLALType) :
    substTy σ (ContDLAL Q A B) = ContDLAL Q (substTy σ A) (substTy σ B) := by
  simp [ContDLAL, substTy, substTy_symDLALTy, substTy_finDLALTy]

/-- Polymorphic three-stack `DLAL` machine configuration type `ConfigDLAL Q`:
`∀ α β. (SymDLAL ⊸ α ⊸ α) ⇒ §(ContDLAL Q α β) ⊸ §β`. -/
def ConfigDLAL (Q : Nat) : DLALType :=
  .forallTy (.forallTy (.imp (StepFnTyDLAL (.tvar 1))
    (.lolli (.para (ContDLAL Q (.tvar 1) (.tvar 0))) (.para (.tvar 0)))))

private theorem substTy_configDLAL (σ : Nat → DLALType) (Q : Nat) :
    substTy σ (ConfigDLAL Q) = ConfigDLAL Q := by
  simp [ConfigDLAL, substTy, substTy_stepFnTyDLAL, substTy_contDLAL, liftTySubst, tyShift, renTy]

/-- Ten-argument transition action type receiving unpopped `(L, R, Out)` triples and `ContDLAL Q A B`. -/
def ActionFnTyDLAL (Q : Nat) (A B : DLALType) : DLALType :=
  lolliArrows [StepFnTyDLAL A, symDLALTy, .lolli A A, StepFnTyDLAL A, symDLALTy, .lolli A A,
    StepFnTyDLAL A, symDLALTy, .lolli A A, ContDLAL Q A B] B

private theorem substTy_actionFnTyDLAL (σ : Nat → DLALType) (Q : Nat) (A B : DLALType) :
    substTy σ (ActionFnTyDLAL Q A B) = ActionFnTyDLAL Q (substTy σ A) (substTy σ B) := by
  simp [ActionFnTyDLAL, lolliArrows, substTy, substTy_stepFnTyDLAL, substTy_symDLALTy, substTy_contDLAL]

/-- Semantic invariant `RepresentsStackDLAL P xs t` asserting that `t : A ⊸ A` folds stack
`xs : List BinaryMachine.Symbol` (top-first) across step combinators satisfying `P`. -/
def RepresentsStackDLAL (P : DLALTerm → Prop) (xs : List BinaryMachine.Symbol) (t : DLALTerm) : Prop :=
  linScoped 0 t = true ∧ impScoped 0 t = true ∧
  ∀ (Inv : List BinaryMachine.Symbol → DLALTerm → Prop),
    (∀ f s ys u, P f → linScoped 0 f = true → impScoped 0 f = true → Inv ys u →
      Inv (s :: ys) (.appLin (.appLin f (symValDLAL s)) u)) →
    ∀ u, linScoped 0 u = true → impScoped 0 u = true →
      Inv [] u → ∃ v, Inv xs v ∧ DLALSteps (.appLin t u) v

private theorem representsStackDLAL_back {P : DLALTerm → Prop} {xs : List BinaryMachine.Symbol}
    {t t' : DLALTerm} (hl : linScoped 0 t = true) (hi : impScoped 0 t = true)
    (hr : DLALSteps t t') (h : RepresentsStackDLAL P xs t') :
    RepresentsStackDLAL P xs t := by
  refine ⟨hl, hi, fun Inv hstep u hul hui hu => ?_⟩
  obtain ⟨v, hv, htv⟩ := h.2.2 Inv hstep u hul hui hu
  exact ⟨v, hv, (dlalSteps_appLinL hr).trans htv⟩

private theorem representsStackDLAL_nil (P : DLALTerm → Prop) (A : DLALType) :
    RepresentsStackDLAL P [] (idDLAL A) := by
  refine ⟨(closed_scoped (idDLAL_hasType A)).1, (closed_scoped (idDLAL_hasType A)).2,
    fun Inv _ u _ _ hu => ⟨u, hu, idDLAL_red A u⟩⟩

/-- Closed `DLAL` stack-cell push combinator `pushCellDLAL A : StepFnTyDLAL A ⊸ SymDLAL ⊸ (A ⊸ A) ⊸ (A ⊸ A)`. -/
def pushCellDLAL (A : DLALType) : DLALTerm :=
  .lamLin (StepFnTyDLAL A) (.lamLin symDLALTy (.lamLin (.lolli A A) (.lamLin A
    (.appLin (.appLin (.var 3) (.var 2)) (.appLin (.var 1) (.var 0))))))

/-- `pushCellDLAL A` has closed type `StepFnTyDLAL A ⊸ SymDLAL ⊸ (A ⊸ A) ⊸ (A ⊸ A)`. -/
theorem pushCellDLAL_hasType (A : DLALType) :
    HasDLALType [] [] (pushCellDLAL A)
      (.lolli (StepFnTyDLAL A) (.lolli symDLALTy (.lolli (.lolli A A) (.lolli A A)))) := by
  let Δ₄ : LinCtx := [some A, some (.lolli A A), some symDLALTy, some (StepFnTyDLAL A)]
  refine .lamLin (.lamLin (.lamLin (.lamLin ?_)))
  change HasDLALType [] Δ₄ _ A
  have hv := fun i C (hg : Δ₄[i]? = some (some C)) =>
    hasDLALType_mask_var [] Δ₄ (· == i) i C hg (by simp)
  have hL := HasDLALType.appLin
    (ctxSplit_mask_len Δ₄ 4 rfl (· == 3) (· == 2) (fun i => (i == 3) || (i == 2)) (by decide) (fun _ _ => rfl))
    (hv 3 _ rfl) (hv 2 _ rfl)
  have hR := HasDLALType.appLin
    (ctxSplit_mask_len Δ₄ 4 rfl (· == 1) (· == 0) (fun i => (i == 1) || (i == 0)) (by decide) (fun _ _ => rfl))
    (hv 1 _ rfl) (hv 0 _ rfl)
  have hAll := HasDLALType.appLin
    (ctxSplit_mask_len Δ₄ 4 rfl (fun i => (i == 3) || (i == 2)) (fun i => (i == 1) || (i == 0))
      (fun _ => true) (by decide) (by decide)) hL hR
  rwa [maskLinCtx_allTrue Δ₄] at hAll

private theorem tySubstTerm_pushCellDLAL (σ : Nat → DLALType) (A : DLALType) :
    tySubstTerm σ (pushCellDLAL A) = pushCellDLAL (substTy σ A) := by
  simp [pushCellDLAL, tySubstTerm, substTy_stepFnTyDLAL, substTy_symDLALTy, substTy]

private theorem pushCellDLAL_red (A : DLALType) {f s stk u : DLALTerm}
    (hf : linScoped 0 f = true) (hs : linScoped 0 s = true)
    (hstk : linScoped 0 stk = true) (hu : linScoped 0 u = true) :
    DLALSteps (.appLin (appLinArgs (pushCellDLAL A) [f, s, stk]) u)
      (.appLin (.appLin f s) (.appLin stk u)) := by
  have hred := appLinArgs_wrapLinLams_redK (As := [StepFnTyDLAL A, symDLALTy, .lolli A A, A])
    (args := [f, s, stk, u]) (.appLin (.appLin (.var 3) (.var 2)) (.appLin (.var 1) (.var 0)))
    rfl (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption)
  have hsub : substLin (revSlotK [f, s, stk, u])
      (.appLin (.appLin (.var 3) (.var 2)) (.appLin (.var 1) (.var 0))) =
      .appLin (.appLin f s) (.appLin stk u) := rfl
  rw [hsub] at hred
  exact hred

private theorem pushCellDLAL_representsStack_cons (A : DLALType) {P : DLALTerm → Prop}
    {f s stk : DLALTerm} {s₀ : BinaryMachine.Symbol} {xs : List BinaryMachine.Symbol}
    (hf_l : linScoped 0 f = true) (hf_i : impScoped 0 f = true) (hf : P f)
    (hs_l : linScoped 0 s = true) (hs_i : impScoped 0 s = true) (hs : DLALSteps s (symValDLAL s₀))
    (hstk : RepresentsStackDLAL P xs stk) :
    RepresentsStackDLAL P (s₀ :: xs) (appLinArgs (pushCellDLAL A) [f, s, stk]) := by
  refine ⟨?_, ?_, fun Inv hstep u hul hui hu => ?_⟩
  · simp only [linScoped_appLinArgs, List.all_cons, List.all_nil,
      (closed_scoped (pushCellDLAL_hasType A)).1, hf_l, hs_l, hstk.1, Bool.and_self]
  · simp only [impScoped_appLinArgs, List.all_cons, List.all_nil,
      (closed_scoped (pushCellDLAL_hasType A)).2, hf_i, hs_i, hstk.2.1, Bool.and_self]
  · obtain ⟨v, hv, htv⟩ := hstk.2.2 Inv hstep u hul hui hu
    refine ⟨.appLin (.appLin f (symValDLAL s₀)) v, hstep f s₀ xs v hf hf_l hf_i hv, ?_⟩
    exact (pushCellDLAL_red A hf_l hs_l hstk.1 hul).trans
      (dlalSteps_appLin (dlalSteps_appLinR hs) htv)

/-- Closed `DLAL` identity step combinator `idStepDLAL A : StepFnTyDLAL A` ignoring the symbol. -/
def idStepDLAL (A : DLALType) : DLALTerm :=
  .lamLin symDLALTy (idDLAL A)

/-- `idStepDLAL A` has closed type `StepFnTyDLAL A`. -/
theorem idStepDLAL_hasType (A : DLALType) :
    HasDLALType [] [] (idStepDLAL A) (StepFnTyDLAL A) :=
  .lamLin (hasDLALType_weakenLin.1 (idDLAL_hasType A) (fun _ _ h => by simp at h))

private theorem tySubstTerm_idStepDLAL (σ : Nat → DLALType) (A : DLALType) :
    tySubstTerm σ (idStepDLAL A) = idStepDLAL (substTy σ A) := by
  simp [idStepDLAL, tySubstTerm, substTy_symDLALTy, tySubstTerm_idDLAL]

private theorem idStepDLAL_red (A : DLALType) (s x : DLALTerm) :
    DLALSteps (.appLin (.appLin (idStepDLAL A) s) x) x := by
  have hid_l := (closed_scoped (idDLAL_hasType A)).1
  have h1 : DLALSteps (.appLin (.appLin (idStepDLAL A) s) x) (.appLin (idDLAL A) x) := by
    have hs : substLin0 s (idDLAL A) = idDLAL A := substLin0_closed hid_l s
    exact dlalSteps_appLinL (hs ▸ Star.single (.step0 .betaLin))
  exact h1.trans (idDLAL_red A x)

private theorem pushCellDLAL_representsStack_noop (A : DLALType) {P : DLALTerm → Prop}
    {ys : List BinaryMachine.Symbol} {f s stk : DLALTerm}
    (hf_l : linScoped 0 f = true) (hf_i : impScoped 0 f = true) (hf : DLALSteps f (idStepDLAL A))
    (hs_l : linScoped 0 s = true) (hs_i : impScoped 0 s = true)
    (hstk : RepresentsStackDLAL P ys stk) :
    RepresentsStackDLAL P ys (appLinArgs (pushCellDLAL A) [f, s, stk]) := by
  refine ⟨?_, ?_, fun Inv hstep u hul hui hu => ?_⟩
  · simp only [linScoped_appLinArgs, List.all_cons, List.all_nil,
      (closed_scoped (pushCellDLAL_hasType A)).1, hf_l, hs_l, hstk.1, Bool.and_self]
  · simp only [impScoped_appLinArgs, List.all_cons, List.all_nil,
      (closed_scoped (pushCellDLAL_hasType A)).2, hf_i, hs_i, hstk.2.1, Bool.and_self]
  · obtain ⟨v, hv, htv⟩ := hstk.2.2 Inv hstep u hul hui hu
    refine ⟨v, hv, ?_⟩
    exact (pushCellDLAL_red A hf_l hs_l hstk.1 hul).trans
      ((dlalSteps_appLin (dlalSteps_appLinL hf) htv).trans (idStepDLAL_red A s v))

/-- Closed `DLAL` linear 3-tuple constructor
`mkTapeAccCombDLAL A : StepFnTyDLAL A ⊸ SymDLAL ⊸ (A ⊸ A) ⊸ TapeAccDLAL A`. -/
def mkTapeAccCombDLAL (A : DLALType) : DLALTerm :=
  let Kty := DLALType.lolli (StepFnTyDLAL (tyShift A))
    (.lolli symDLALTy (.lolli (.lolli (tyShift A) (tyShift A)) (.tvar 0)))
  .lamLin (StepFnTyDLAL A) (.lamLin symDLALTy (.lamLin (.lolli A A)
    (.tLam (.lamLin Kty (.appLin (.appLin (.appLin (.var 0) (.var 3)) (.var 2)) (.var 1))))))

/-- `mkTapeAccCombDLAL A` has closed type
`StepFnTyDLAL A ⊸ SymDLAL ⊸ (A ⊸ A) ⊸ TapeAccDLAL A`. -/
theorem mkTapeAccCombDLAL_hasType (A : DLALType) :
    HasDLALType [] [] (mkTapeAccCombDLAL A)
      (.lolli (StepFnTyDLAL A) (.lolli symDLALTy (.lolli (.lolli A A) (TapeAccDLAL A)))) := by
  let Kty := DLALType.lolli (StepFnTyDLAL (tyShift A))
    (.lolli symDLALTy (.lolli (.lolli (tyShift A) (tyShift A)) (.tvar 0)))
  let Δ₄ : LinCtx :=
    [some Kty, some (.lolli (tyShift A) (tyShift A)), some symDLALTy, some (StepFnTyDLAL (tyShift A))]
  refine .lamLin (.lamLin (.lamLin (.tLam (.lamLin ?_))))
  have hsh : List.map (Option.map tyShift)
      [some (.lolli A A), some symDLALTy, some (StepFnTyDLAL A)] =
      [some (.lolli (tyShift A) (tyShift A)), some symDLALTy, some (StepFnTyDLAL (tyShift A))] := by
    simp only [List.map_cons, List.map_nil, Option.map_some, tyShift, renTy,
      show renTy Nat.succ symDLALTy = symDLALTy from tyShift_symDLALTy]
    rfl
  change HasDLALType [] (some Kty :: List.map (Option.map tyShift)
    [some (.lolli A A), some symDLALTy, some (StepFnTyDLAL A)]) _ (.tvar 0)
  rw [hsh]
  change HasDLALType [] Δ₄ _ (.tvar 0)
  have hv := fun i C (hg : Δ₄[i]? = some (some C)) =>
    hasDLALType_mask_var [] Δ₄ (· == i) i C hg (by simp)
  have h1 := HasDLALType.appLin
    (ctxSplit_mask_len Δ₄ 4 rfl (· == 0) (· == 3) (fun i => (i == 0) || (i == 3))
      (by decide) (fun _ _ => rfl)) (hv 0 _ rfl) (hv 3 _ rfl)
  have h2 := HasDLALType.appLin
    (ctxSplit_mask_len Δ₄ 4 rfl (fun i => (i == 0) || (i == 3)) (· == 2)
      (fun i => ((i == 0) || (i == 3)) || (i == 2)) (by decide) (fun _ _ => rfl)) h1 (hv 2 _ rfl)
  have h3 := HasDLALType.appLin
    (ctxSplit_mask_len Δ₄ 4 rfl (fun i => ((i == 0) || (i == 3)) || (i == 2)) (· == 1)
      (fun _ => true) (by decide) (by decide)) h2 (hv 1 _ rfl)
  rwa [maskLinCtx_allTrue Δ₄] at h3

private theorem tySubstTerm_mkTapeAccCombDLAL (σ : Nat → DLALType) (A : DLALType) :
    tySubstTerm σ (mkTapeAccCombDLAL A) = mkTapeAccCombDLAL (substTy σ A) := by
  simp only [mkTapeAccCombDLAL, tySubstTerm, substTy_stepFnTyDLAL, substTy_symDLALTy, substTy,
    substTy_lift_tyShift]
  rfl

private theorem mkTapeAccCombDLAL_red (A C : DLALType) {f s stk k : DLALTerm}
    (hf : linScoped 0 f = true) (hs : linScoped 0 s = true) (hstk : linScoped 0 stk = true) :
    DLALSteps (.appLin (.tApp (appLinArgs (mkTapeAccCombDLAL A) [f, s, stk]) C) k)
      (appLinArgs k [f, s, stk]) := by
  let Kty := DLALType.lolli (StepFnTyDLAL (tyShift A))
    (.lolli symDLALTy (.lolli (.lolli (tyShift A) (tyShift A)) (.tvar 0)))
  have hf_sh : linScoped 0 (tyShiftTerm f) = true := by
    simpa [tyShiftTerm] using linScoped_tyRenameTerm.1 f 0 Nat.succ hf
  have hs_sh : linScoped 0 (tyShiftTerm s) = true := by
    simpa [tyShiftTerm] using linScoped_tyRenameTerm.1 s 0 Nat.succ hs
  have hstk_sh : linScoped 0 (tyShiftTerm stk) = true := by
    simpa [tyShiftTerm] using linScoped_tyRenameTerm.1 stk 0 Nat.succ hstk
  have h1 := appLinArgs_wrapLinLams_redK
    (As := [StepFnTyDLAL A, symDLALTy, .lolli A A]) (args := [f, s, stk])
    (.tLam (.lamLin Kty (.appLin (.appLin (.appLin (.var 0) (.var 3)) (.var 2)) (.var 1))))
    rfl (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> assumption)
  have hsub1 :
      substLin (revSlotK [f, s, stk])
        (.tLam (.lamLin Kty (.appLin (.appLin (.appLin (.var 0) (.var 3)) (.var 2)) (.var 1)))) =
      .tLam (.lamLin Kty
        (.appLin (.appLin (.appLin (.var 0) (tyShiftTerm f)) (tyShiftTerm s)) (tyShiftTerm stk))) := by
    have hrv2 : renLin (· + 1) (tyShiftTerm (revSlotK [f, s, stk] 2)) = tyShiftTerm f := by
      change renLin (· + 1) (tyShiftTerm f) = _; exact renLin_zero hf_sh _
    have hrv1 : renLin (· + 1) (tyShiftTerm (revSlotK [f, s, stk] 1)) = tyShiftTerm s := by
      change renLin (· + 1) (tyShiftTerm s) = _; exact renLin_zero hs_sh _
    have hrv0 : renLin (· + 1) (tyShiftTerm (revSlotK [f, s, stk] 0)) = tyShiftTerm stk := by
      change renLin (· + 1) (tyShiftTerm stk) = _; exact renLin_zero hstk_sh _
    change DLALTerm.tLam (.lamLin Kty (.appLin (.appLin (.appLin (.var 0)
      (renLin (· + 1) (tyShiftTerm (revSlotK [f, s, stk] 2))))
      (renLin (· + 1) (tyShiftTerm (revSlotK [f, s, stk] 1))))
      (renLin (· + 1) (tyShiftTerm (revSlotK [f, s, stk] 0))))) = _
    rw [hrv2, hrv1, hrv0]
  rw [hsub1] at h1
  have h2 : DLALSteps
      (.tApp (.tLam (.lamLin Kty
        (.appLin (.appLin (.appLin (.var 0) (tyShiftTerm f)) (tyShiftTerm s)) (tyShiftTerm stk)))) C)
      (.lamLin (substTy (fun | 0 => C | n + 1 => .tvar n) Kty)
        (.appLin (.appLin (.appLin (.var 0) f) s) stk)) := by
    have hsub2 : tySubstTermTop C (.lamLin Kty
        (.appLin (.appLin (.appLin (.var 0) (tyShiftTerm f)) (tyShiftTerm s)) (tyShiftTerm stk))) =
        .lamLin (substTy (fun | 0 => C | n + 1 => .tvar n) Kty)
          (.appLin (.appLin (.appLin (.var 0) f) s) stk) := by
      change DLALTerm.lamLin (substTy (fun | 0 => C | n + 1 => .tvar n) Kty)
        (.appLin (.appLin (.appLin (.var 0) (tySubstTermTop C (tyShiftTerm f)))
          (tySubstTermTop C (tyShiftTerm s))) (tySubstTermTop C (tyShiftTerm stk))) = _
      rw [tySubstTermTop_tyShiftTerm_all.1 f C, tySubstTermTop_tyShiftTerm_all.1 s C,
        tySubstTermTop_tyShiftTerm_all.1 stk C]
    exact hsub2 ▸ Star.single (.step0 .betaForall)
  have h3 : DLALSteps
      (.appLin (.lamLin (substTy (fun | 0 => C | n + 1 => .tvar n) Kty)
        (.appLin (.appLin (.appLin (.var 0) f) s) stk)) k)
      (appLinArgs k [f, s, stk]) := by
    have hsub3 : substLin0 k (.appLin (.appLin (.appLin (.var 0) f) s) stk) =
        appLinArgs k [f, s, stk] := by
      simp only [substLin0, substLin_appLin_eq, substLin_zero hf, substLin_zero hs,
        substLin_zero hstk]
      rfl
    exact hsub3 ▸ Star.single (.step0 .betaLin)
  exact ((dlalSteps_appLinL ((dlalSteps_tApp h1).trans h2)).trans h3)

/-- Closed `DLAL` initial stack-pop seed `popSeedDLAL A : TapeAccDLAL A`. -/
def popSeedDLAL (A : DLALType) : DLALTerm :=
  appLinArgs (mkTapeAccCombDLAL A) [idStepDLAL A, symValDLAL none, idDLAL A]

/-- `popSeedDLAL A` has closed type `TapeAccDLAL A`. -/
theorem popSeedDLAL_hasType (A : DLALType) :
    HasDLALType [] [] (popSeedDLAL A) (TapeAccDLAL A) :=
  appLinArgs_closed_hasType (Γ := []) (Δ := []) (C := TapeAccDLAL A)
    [idStepDLAL A, symValDLAL none, idDLAL A] [StepFnTyDLAL A, symDLALTy, .lolli A A]
    (mkTapeAccCombDLAL_hasType A) rfl fun i hi => by
      match i with
      | 0 => exact idStepDLAL_hasType A
      | 1 => exact symValDLAL_hasType none
      | 2 => exact idDLAL_hasType A

private theorem tySubstTerm_popSeedDLAL (σ : Nat → DLALType) (A : DLALType) :
    tySubstTerm σ (popSeedDLAL A) = popSeedDLAL (substTy σ A) := by
  simp [popSeedDLAL, tySubstTerm_appLinArgs, tySubstTerm_mkTapeAccCombDLAL, tySubstTerm_idStepDLAL,
    tySubstTerm_symValDLAL, tySubstTerm_idDLAL]

private theorem popSeedDLAL_red (A C : DLALType) (k : DLALTerm) :
    DLALSteps (.appLin (.tApp (popSeedDLAL A) C) k)
      (appLinArgs k [idStepDLAL A, symValDLAL none, idDLAL A]) :=
  mkTapeAccCombDLAL_red A C
    (closed_scoped (idStepDLAL_hasType A)).1
    (closed_scoped (symValDLAL_hasType none)).1
    (closed_scoped (idDLAL_hasType A)).1

/-- Closed `DLAL` pop-lifting step combinator
`liftStepDLAL A : StepFnTyDLAL A ⊸ StepFnTyDLAL (TapeAccDLAL A)`. -/
def liftStepDLAL (A : DLALType) : DLALTerm :=
  .lamLin (StepFnTyDLAL A) (.lamLin symDLALTy (.lamLin (TapeAccDLAL A)
    (.appLin (.tApp (.var 0) (TapeAccDLAL A))
      (.lamLin (StepFnTyDLAL A) (.lamLin symDLALTy (.lamLin (.lolli A A)
        (appLinArgs (mkTapeAccCombDLAL A)
          [.var 5, .var 4, appLinArgs (pushCellDLAL A) [.var 2, .var 1, .var 0]])))))))

/-- `liftStepDLAL A` has closed type `StepFnTyDLAL A ⊸ StepFnTyDLAL (TapeAccDLAL A)`. -/
theorem liftStepDLAL_hasType (A : DLALType) :
    HasDLALType [] [] (liftStepDLAL A) (.lolli (StepFnTyDLAL A) (StepFnTyDLAL (TapeAccDLAL A))) := by
  let Δ₃ : LinCtx := [some (TapeAccDLAL A), some symDLALTy, some (StepFnTyDLAL A)]
  let Δ₆ : LinCtx := [some (.lolli A A), some symDLALTy, some (StepFnTyDLAL A),
    none, some symDLALTy, some (StepFnTyDLAL A)]
  refine .lamLin (.lamLin (.lamLin ?_))
  have hv3 := fun i C (hg : Δ₃[i]? = some (some C)) =>
    hasDLALType_mask_var [] Δ₃ (· == i) i C hg (by simp)
  have hacc : HasDLALType [] (maskLinCtx Δ₃ (· == 0)) (.tApp (.var 0) (TapeAccDLAL A))
      (.lolli (.lolli (StepFnTyDLAL A) (.lolli symDLALTy (.lolli (.lolli A A) (TapeAccDLAL A))))
        (TapeAccDLAL A)) := by
    have hta := HasDLALType.tApp (hv3 0 _ rfl) (B := TapeAccDLAL A)
    have hty : substTyTop (TapeAccDLAL A)
        (.lolli (.lolli (StepFnTyDLAL (tyShift A))
          (.lolli symDLALTy (.lolli (.lolli (tyShift A) (tyShift A)) (.tvar 0)))) (.tvar 0)) =
        .lolli (.lolli (StepFnTyDLAL A) (.lolli symDLALTy (.lolli (.lolli A A) (TapeAccDLAL A))))
          (TapeAccDLAL A) := by
      simp only [substTyTop, substTy, substTy_stepFnTyDLAL, substTy_symDLALTy]
      rw [substTy_substTop_tyShift _ (fun _ => rfl)]
    rwa [hty] at hta
  have hk_ty : HasDLALType [] (maskLinCtx Δ₃ (fun i => (i == 2) || (i == 1)))
      (.lamLin (StepFnTyDLAL A) (.lamLin symDLALTy (.lamLin (.lolli A A)
        (appLinArgs (mkTapeAccCombDLAL A)
          [.var 5, .var 4, appLinArgs (pushCellDLAL A) [.var 2, .var 1, .var 0]]))))
      (.lolli (StepFnTyDLAL A) (.lolli symDLALTy (.lolli (.lolli A A) (TapeAccDLAL A)))) := by
    refine .lamLin (.lamLin (.lamLin ?_))
    change HasDLALType [] Δ₆ _ (TapeAccDLAL A)
    have hv6 := fun i C (hg : Δ₆[i]? = some (some C)) =>
      hasDLALType_mask_var [] Δ₆ (· == i) i C hg (by simp)
    have hpc0 : HasDLALType [] (maskLinCtx Δ₆ (fun _ => false)) (pushCellDLAL A) _ :=
      hasDLALType_mask_closed (pushCellDLAL_hasType A)
    have hpc1 := HasDLALType.appLin
      (ctxSplit_mask_len Δ₆ 6 rfl (fun _ => false) (· == 2) (· == 2) (by decide) (by decide))
      hpc0 (hv6 2 _ rfl)
    have hpc2 := HasDLALType.appLin
      (ctxSplit_mask_len Δ₆ 6 rfl (· == 2) (· == 1) (fun i => (i == 2) || (i == 1))
        (by decide) (fun _ _ => rfl)) hpc1 (hv6 1 _ rfl)
    have hpc3 := HasDLALType.appLin
      (ctxSplit_mask_len Δ₆ 6 rfl (fun i => (i == 2) || (i == 1)) (· == 0)
        (fun i => ((i == 2) || (i == 1)) || (i == 0)) (by decide) (fun _ _ => rfl))
      hpc2 (hv6 0 _ rfl)
    have hmk0 : HasDLALType [] (maskLinCtx Δ₆ (fun _ => false)) (mkTapeAccCombDLAL A) _ :=
      hasDLALType_mask_closed (mkTapeAccCombDLAL_hasType A)
    have hmk1 := HasDLALType.appLin
      (ctxSplit_mask_len Δ₆ 6 rfl (fun _ => false) (· == 5) (· == 5) (by decide) (by decide))
      hmk0 (hv6 5 _ rfl)
    have hmk2 := HasDLALType.appLin
      (ctxSplit_mask_len Δ₆ 6 rfl (· == 5) (· == 4) (fun i => (i == 5) || (i == 4))
        (by decide) (fun _ _ => rfl)) hmk1 (hv6 4 _ rfl)
    have hmk3 := HasDLALType.appLin
      (ctxSplit_mask_len Δ₆ 6 rfl (fun i => (i == 5) || (i == 4))
        (fun i => ((i == 2) || (i == 1)) || (i == 0)) (fun i => i != 3) (by decide) (by decide))
      hmk2 hpc3
    have h6 := hasDLALType_weakenLin.1 hmk3
      (linWeaken_mask_mono_len Δ₆ 6 rfl _ (fun _ => true) (by decide))
    rwa [maskLinCtx_allTrue Δ₆] at h6
  have hAll := HasDLALType.appLin
    (ctxSplit_mask_len Δ₃ 3 rfl (· == 0) (fun i => (i == 2) || (i == 1)) (fun _ => true)
      (by decide) (by decide)) hacc hk_ty
  rwa [maskLinCtx_allTrue Δ₃] at hAll

private theorem tySubstTerm_liftStepDLAL (σ : Nat → DLALType) (A : DLALType) :
    tySubstTerm σ (liftStepDLAL A) = liftStepDLAL (substTy σ A) := by
  simp only [liftStepDLAL, tySubstTerm, tySubstTerm_appLinArgs, tySubstTerm_mkTapeAccCombDLAL,
    substTy_stepFnTyDLAL, substTy_symDLALTy, substTy_tapeAccDLAL, substTy]
  rfl

/-- Semantic invariant for an unpopped triple `(fTop, sTop, tailStk)` produced by `unpopOneDLAL`. -/
abbrev IsPoppedTripleDLAL (A : DLALType) (P : DLALTerm → Prop)
    (xs : List BinaryMachine.Symbol) (fTop sTop tailStk : DLALTerm) : Prop :=
  linScoped 0 fTop = true ∧ impScoped 0 fTop = true ∧
  linScoped 0 sTop = true ∧ impScoped 0 sTop = true ∧
  match xs with
  | [] => DLALSteps fTop (idStepDLAL A) ∧ DLALSteps sTop (symValDLAL none) ∧
      RepresentsStackDLAL P [] tailStk
  | s₀ :: rest => P fTop ∧ DLALSteps sTop (symValDLAL s₀) ∧
      RepresentsStackDLAL P rest tailStk

private abbrev PoppedPairDLAL (A : DLALType) (P : DLALTerm → Prop)
    (ys : List BinaryMachine.Symbol) (acc : DLALTerm) : Prop :=
  linScoped 0 acc = true ∧ impScoped 0 acc = true ∧
  ∃ f s tail, IsPoppedTripleDLAL A P ys f s tail ∧
    ∀ (C : DLALType) (k : DLALTerm), linScoped 0 k = true →
      DLALSteps (.appLin (.tApp acc C) k) (appLinArgs k [f, s, tail])

private theorem repush_representsStackDLAL (A : DLALType) {P : DLALTerm → Prop}
    {xs : List BinaryMachine.Symbol} {fTop sTop tailStk : DLALTerm}
    (h : IsPoppedTripleDLAL A P xs fTop sTop tailStk) :
    RepresentsStackDLAL P xs (appLinArgs (pushCellDLAL A) [fTop, sTop, tailStk]) := by
  rcases h with ⟨hf_l, hf_i, hs_l, hs_i, hrest⟩
  cases xs with
  | nil => exact pushCellDLAL_representsStack_noop A hf_l hf_i hrest.1 hs_l hs_i hrest.2.2
  | cons _ _ => exact pushCellDLAL_representsStack_cons A hf_l hf_i hrest.1 hs_l hs_i hrest.2.1 hrest.2.2

private theorem push_with_freedDLAL (A : DLALType) {P : DLALTerm → Prop}
    {xs ys : List BinaryMachine.Symbol} {s : BinaryMachine.Symbol}
    {fTop sTop tailStk target : DLALTerm}
    (h : IsPoppedTripleDLAL A P xs fTop sTop tailStk)
    (htgt : RepresentsStackDLAL P ys target) :
    RepresentsStackDLAL P (match xs with | [] => ys | _ :: _ => s :: ys)
      (appLinArgs (pushCellDLAL A) [fTop, symValDLAL s, target]) := by
  rcases h with ⟨hf_l, hf_i, _, _, hrest⟩
  have hs_l := (closed_scoped (symValDLAL_hasType s)).1
  have hs_i := (closed_scoped (symValDLAL_hasType s)).2
  cases xs with
  | nil => exact pushCellDLAL_representsStack_noop A hf_l hf_i hrest.1 hs_l hs_i htgt
  | cons _ _ => exact pushCellDLAL_representsStack_cons A hf_l hf_i hrest.1 hs_l hs_i (.refl _) htgt

private theorem push_with_freed_symDLAL (A : DLALType) {P : DLALTerm → Prop}
    {xs ys : List BinaryMachine.Symbol} {fTop sTop tailStk target : DLALTerm}
    (h : IsPoppedTripleDLAL A P xs fTop sTop tailStk)
    (htgt : RepresentsStackDLAL P ys target) :
    RepresentsStackDLAL P (match xs with | [] => ys | s₀ :: _ => s₀ :: ys)
      (appLinArgs (pushCellDLAL A) [fTop, sTop, target]) := by
  rcases h with ⟨hf_l, hf_i, hs_l, hs_i, hrest⟩
  cases xs with
  | nil => exact pushCellDLAL_representsStack_noop A hf_l hf_i hrest.1 hs_l hs_i htgt
  | cons _ _ => exact pushCellDLAL_representsStack_cons A hf_l hf_i hrest.1 hs_l hs_i hrest.2.1 htgt

private theorem liftStepDLAL_preserves_poppedPair (A : DLALType) {P : DLALTerm → Prop}
    (ys : List BinaryMachine.Symbol) {f acc : DLALTerm} (s : BinaryMachine.Symbol)
    (hf_l : linScoped 0 f = true) (hf_i : impScoped 0 f = true) (hf : P f)
    (hacc : PoppedPairDLAL A P ys acc) :
    ∃ acc', PoppedPairDLAL A P (s :: ys) acc' ∧
      DLALSteps (.appLin (.appLin (.appLin (liftStepDLAL A) f) (symValDLAL s)) acc) acc' := by
  rcases hacc with ⟨hacc_l, hacc_i, fPrev, sPrev, tailPrev, hspec, hacc_red⟩
  have hs_l := (closed_scoped (symValDLAL_hasType s)).1
  have hs_i := (closed_scoped (symValDLAL_hasType s)).2
  have hmk_l := (closed_scoped (mkTapeAccCombDLAL_hasType A)).1
  have hmk_i := (closed_scoped (mkTapeAccCombDLAL_hasType A)).2
  have hpc_l := (closed_scoped (pushCellDLAL_hasType A)).1
  have hpc_i := (closed_scoped (pushCellDLAL_hasType A)).2
  let k3 := DLALTerm.lamLin (StepFnTyDLAL A) (.lamLin symDLALTy (.lamLin (.lolli A A)
    (appLinArgs (mkTapeAccCombDLAL A)
      [f, symValDLAL s, appLinArgs (pushCellDLAL A) [.var 2, .var 1, .var 0]])))
  have hk3_l : linScoped 0 k3 = true := by
    simp [k3, linScoped, linScoped_appLinArgs, linScoped_ge0 hmk_l, linScoped_ge0 hf_l,
      linScoped_ge0 hs_l, linScoped_ge0 hpc_l]
  have hred1 : DLALSteps (.appLin (.appLin (.appLin (liftStepDLAL A) f) (symValDLAL s)) acc)
      (.appLin (.tApp acc (TapeAccDLAL A)) k3) := by
    have h1 := appLinArgs_wrapLinLams_redK
      (As := [StepFnTyDLAL A, symDLALTy, TapeAccDLAL A]) (args := [f, symValDLAL s, acc])
      (.appLin (.tApp (.var 0) (TapeAccDLAL A))
        (.lamLin (StepFnTyDLAL A) (.lamLin symDLALTy (.lamLin (.lolli A A)
          (appLinArgs (mkTapeAccCombDLAL A)
            [.var 5, .var 4, appLinArgs (pushCellDLAL A) [.var 2, .var 1, .var 0]])))))
      rfl (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
    have hsub1 : substLin (revSlotK [f, symValDLAL s, acc])
        (.appLin (.tApp (.var 0) (TapeAccDLAL A))
          (.lamLin (StepFnTyDLAL A) (.lamLin symDLALTy (.lamLin (.lolli A A)
            (appLinArgs (mkTapeAccCombDLAL A)
              [.var 5, .var 4, appLinArgs (pushCellDLAL A) [.var 2, .var 1, .var 0]]))))) =
        .appLin (.tApp acc (TapeAccDLAL A)) k3 := by
      have hv5 : substLin (liftLinSubst 1 (liftLinSubst 1 (liftLinSubst 1
          (revSlotK [f, symValDLAL s, acc])))) (.var 5) = f := by
        simp [substLin, liftLinSubst, revSlotK, renLin_zero hf_l]
      have hv4 : substLin (liftLinSubst 1 (liftLinSubst 1 (liftLinSubst 1
          (revSlotK [f, symValDLAL s, acc])))) (.var 4) = symValDLAL s := by
        simp [substLin, liftLinSubst, revSlotK, renLin_zero hs_l]
      have hv0 : substLin (revSlotK [f, symValDLAL s, acc]) (.var 0) = acc := rfl
      simp only [k3, substLin_appLin_eq, substLin_tApp_eq, substLin_lamLin_eq, substLin_appLinArgs,
        List.map_cons, List.map_nil, substLin_zero hmk_l, substLin_zero hpc_l, hv5, hv4, hv0]
      rfl
    rw [hsub1] at h1
    exact h1
  have hred2 : DLALSteps (.appLin (.tApp acc (TapeAccDLAL A)) k3)
      (appLinArgs k3 [fPrev, sPrev, tailPrev]) :=
    hacc_red (TapeAccDLAL A) k3 hk3_l
  have hre := repush_representsStackDLAL A hspec
  let acc' := appLinArgs (mkTapeAccCombDLAL A)
    [f, symValDLAL s, appLinArgs (pushCellDLAL A) [fPrev, sPrev, tailPrev]]
  have hred3 : DLALSteps (appLinArgs k3 [fPrev, sPrev, tailPrev]) acc' := by
    rcases hspec with ⟨hfp_l, _, hsp_l, _, hrest⟩
    have htp_l : linScoped 0 tailPrev = true := by
      cases ys with
      | nil => exact hrest.2.2.1
      | cons _ _ => exact hrest.2.2.1
    have h1 := appLinArgs_wrapLinLams_redK
      (As := [StepFnTyDLAL A, symDLALTy, .lolli A A]) (args := [fPrev, sPrev, tailPrev])
      (appLinArgs (mkTapeAccCombDLAL A)
        [f, symValDLAL s, appLinArgs (pushCellDLAL A) [.var 2, .var 1, .var 0]])
      rfl (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact hfp_l
        · exact hsp_l
        · exact htp_l)
    have hsub : substLin (revSlotK [fPrev, sPrev, tailPrev])
        (appLinArgs (mkTapeAccCombDLAL A)
          [f, symValDLAL s, appLinArgs (pushCellDLAL A) [.var 2, .var 1, .var 0]]) = acc' := by
      simp only [acc', substLin_appLinArgs, List.map_cons, List.map_nil, substLin_zero hmk_l,
        substLin_zero hf_l, substLin_zero hs_l, substLin_zero hpc_l, substLin, revSlotK]
      rfl
    rw [hsub] at h1
    exact h1
  refine ⟨acc', ⟨?_, ?_, f, symValDLAL s, appLinArgs (pushCellDLAL A) [fPrev, sPrev, tailPrev],
      ⟨hf_l, hf_i, hs_l, hs_i, hf, .refl _, hre⟩, fun C k _ => ?_⟩,
    (hred1.trans hred2).trans hred3⟩
  · simp only [acc', linScoped_appLinArgs, List.all_cons, List.all_nil, hmk_l, hf_l, hs_l, hre.1,
      Bool.and_self]
  · simp only [acc', impScoped_appLinArgs, List.all_cons, List.all_nil, hmk_i, hf_i, hs_i, hre.2.1,
      Bool.and_self]
  · exact mkTapeAccCombDLAL_red A C hf_l hs_l hre.1

private theorem representsStackDLAL_unpop (A : DLALType) {P : DLALTerm → Prop}
    {xs : List BinaryMachine.Symbol} {stk : DLALTerm}
    (hstk : RepresentsStackDLAL
      (fun u => ∃ g, P g ∧ linScoped 0 g = true ∧ impScoped 0 g = true ∧ u = .appLin (liftStepDLAL A) g)
      xs stk) :
    ∃ acc, PoppedPairDLAL A P xs acc ∧ DLALSteps (.appLin stk (popSeedDLAL A)) acc := by
  let Inv : List BinaryMachine.Symbol → DLALTerm → Prop := fun ys t =>
    ∃ acc, PoppedPairDLAL A P ys acc ∧ DLALSteps t acc
  have hstep : ∀ u s ys v,
      (∃ g, P g ∧ linScoped 0 g = true ∧ impScoped 0 g = true ∧ u = .appLin (liftStepDLAL A) g) →
      linScoped 0 u = true → impScoped 0 u = true → Inv ys v →
      Inv (s :: ys) (.appLin (.appLin u (symValDLAL s)) v) := by
    rintro u s ys v ⟨g, hg, hgl, hgi, rfl⟩ _ _ ⟨acc, hacc, hv⟩
    obtain ⟨acc', hacc', hstep'⟩ := liftStepDLAL_preserves_poppedPair A ys s hgl hgi hg hacc
    exact ⟨acc', hacc', (dlalSteps_appLinR hv).trans hstep'⟩
  have hbase : Inv [] (popSeedDLAL A) := by
    refine ⟨popSeedDLAL A, ⟨(closed_scoped (popSeedDLAL_hasType A)).1,
      (closed_scoped (popSeedDLAL_hasType A)).2, idStepDLAL A, symValDLAL none, idDLAL A,
      ⟨(closed_scoped (idStepDLAL_hasType A)).1, (closed_scoped (idStepDLAL_hasType A)).2,
       (closed_scoped (symValDLAL_hasType none)).1, (closed_scoped (symValDLAL_hasType none)).2,
       .refl _, .refl _, representsStackDLAL_nil P A⟩,
      fun C k _ => popSeedDLAL_red A C k⟩, .refl _⟩
  obtain ⟨v, ⟨acc, hacc, hv⟩, htv⟩ := hstk.2.2 Inv hstep (popSeedDLAL A)
    (closed_scoped (popSeedDLAL_hasType A)).1 (closed_scoped (popSeedDLAL_hasType A)).2 hbase
  exact ⟨acc, hacc, htv.trans hv⟩

/-- Single-stack unpop combinator `unpopOneDLAL A C`: passes `(fTop, sTop, tailStk)` from
`stk (popSeedDLAL A)` to continuation `k`. -/
def unpopOneDLAL (A C : DLALType) : DLALTerm :=
  .lamLin (.lolli (TapeAccDLAL A) (TapeAccDLAL A))
    (.lamLin (.lolli (StepFnTyDLAL A) (.lolli symDLALTy (.lolli (.lolli A A) C)))
      (.appLin (.tApp (.appLin (.var 1) (popSeedDLAL A)) C) (.var 0)))

/-- `unpopOneDLAL A C` has closed type
`(TapeAccDLAL A ⊸ TapeAccDLAL A) ⊸ (StepFnTyDLAL A ⊸ SymDLAL ⊸ (A ⊸ A) ⊸ C) ⊸ C`. -/
theorem unpopOneDLAL_hasType (A C : DLALType) :
    HasDLALType [] [] (unpopOneDLAL A C)
      (.lolli (.lolli (TapeAccDLAL A) (TapeAccDLAL A))
        (.lolli (.lolli (StepFnTyDLAL A) (.lolli symDLALTy (.lolli (.lolli A A) C))) C)) := by
  let Kty := DLALType.lolli (StepFnTyDLAL A) (.lolli symDLALTy (.lolli (.lolli A A) C))
  let Δ₂ : LinCtx := [some Kty, some (.lolli (TapeAccDLAL A) (TapeAccDLAL A))]
  refine .lamLin (.lamLin ?_)
  change HasDLALType [] Δ₂ _ C
  have hv := fun i C' (hg : Δ₂[i]? = some (some C')) =>
    hasDLALType_mask_var [] Δ₂ (· == i) i C' hg (by simp)
  have hps : HasDLALType [] (maskLinCtx Δ₂ (fun _ => false)) (popSeedDLAL A) (TapeAccDLAL A) :=
    hasDLALType_mask_closed (popSeedDLAL_hasType A)
  have h1 := HasDLALType.appLin
    (ctxSplit_mask_len Δ₂ 2 rfl (· == 1) (fun _ => false) (· == 1) (by decide) (by decide))
    (hv 1 _ rfl) hps
  have hta := HasDLALType.tApp h1 (B := C)
  have hty : substTyTop C
      (.lolli (.lolli (StepFnTyDLAL (tyShift A))
        (.lolli symDLALTy (.lolli (.lolli (tyShift A) (tyShift A)) (.tvar 0)))) (.tvar 0)) =
      .lolli Kty C := by
    simp only [Kty, substTyTop, substTy, substTy_stepFnTyDLAL, substTy_symDLALTy]
    rw [substTy_substTop_tyShift _ (fun _ => rfl)]
  rw [hty] at hta
  have hAll := HasDLALType.appLin
    (ctxSplit_mask_len Δ₂ 2 rfl (· == 1) (· == 0) (fun _ => true) (by decide) (by decide))
    hta (hv 0 _ rfl)
  rwa [maskLinCtx_allTrue Δ₂] at hAll

private theorem tySubstTerm_unpopOneDLAL (σ : Nat → DLALType) (A C : DLALType) :
    tySubstTerm σ (unpopOneDLAL A C) = unpopOneDLAL (substTy σ A) (substTy σ C) := by
  simp only [unpopOneDLAL, tySubstTerm, tySubstTerm_popSeedDLAL, substTy_tapeAccDLAL,
    substTy_stepFnTyDLAL, substTy_symDLALTy, substTy]

private theorem unpopOneDLAL_spec (A C : DLALType) {P : DLALTerm → Prop}
    {xs : List BinaryMachine.Symbol} {stk k : DLALTerm}
    (hk_l : linScoped 0 k = true)
    (hstk : RepresentsStackDLAL
      (fun u => ∃ g, P g ∧ linScoped 0 g = true ∧ impScoped 0 g = true ∧ u = .appLin (liftStepDLAL A) g)
      xs stk) :
    ∃ fTop sTop tailStk, IsPoppedTripleDLAL A P xs fTop sTop tailStk ∧
      DLALSteps (appLinArgs (unpopOneDLAL A C) [stk, k]) (appLinArgs k [fTop, sTop, tailStk]) := by
  have hps_l := (closed_scoped (popSeedDLAL_hasType A)).1
  obtain ⟨acc, ⟨_, _, fTop, sTop, tailStk, hspec, hacc_red⟩, hstk_red⟩ :=
    representsStackDLAL_unpop A hstk
  have h1 := appLinArgs_wrapLinLams_redK
    (As := [.lolli (TapeAccDLAL A) (TapeAccDLAL A),
      .lolli (StepFnTyDLAL A) (.lolli symDLALTy (.lolli (.lolli A A) C))])
    (args := [stk, k]) (.appLin (.tApp (.appLin (.var 1) (popSeedDLAL A)) C) (.var 0))
    rfl (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hstk.1
      · exact hk_l)
  have hsub1 : substLin (revSlotK [stk, k])
      (.appLin (.tApp (.appLin (.var 1) (popSeedDLAL A)) C) (.var 0)) =
      .appLin (.tApp (.appLin stk (popSeedDLAL A)) C) k := by
    simp only [substLin, substLin_zero hps_l, revSlotK]
    rfl
  rw [hsub1] at h1
  refine ⟨fTop, sTop, tailStk, hspec, ?_⟩
  exact (h1.trans (dlalSteps_appLinL (dlalSteps_tApp hstk_red))).trans (hacc_red C k hk_l)

private def applyConfigActionBody (Q : Nat) (A _B : DLALType) (s : BinaryMachine.Symbol) :
    ConfigAction Q → DLALTerm
  | .write s' q' _ =>
      let reL := appLinArgs (pushCellDLAL A) [.var 9, .var 8, .var 7]
      let reR := appLinArgs (pushCellDLAL A) [.var 6, .var 5, .var 4]
      let reO := appLinArgs (pushCellDLAL A) [.var 3, .var 2, .var 1]
      appLinArgs (.var 0) [reL, reR, reO, symValDLAL s', finValDLAL Q q']
  | .moveLeft q' _ =>
      let reR := appLinArgs (pushCellDLAL A) [.var 6, .var 5, .var 4]
      let reO := appLinArgs (pushCellDLAL A) [.var 3, .var 2, .var 1]
      appLinArgs (.var 0) [.var 7, appLinArgs (pushCellDLAL A) [.var 9, symValDLAL s, reR],
        reO, .var 8, finValDLAL Q q']
  | .moveRight q' _ =>
      let reL := appLinArgs (pushCellDLAL A) [.var 9, .var 8, .var 7]
      let reO := appLinArgs (pushCellDLAL A) [.var 3, .var 2, .var 1]
      appLinArgs (.var 0) [appLinArgs (pushCellDLAL A) [.var 6, symValDLAL s, reL], .var 4,
        reO, .var 5, finValDLAL Q q']
  | .pushInput b q' _ =>
      let reR := appLinArgs (pushCellDLAL A) [.var 6, .var 5, .var 4]
      let reO := appLinArgs (pushCellDLAL A) [.var 3, .var 2, .var 1]
      appLinArgs (.var 0) [.var 7, appLinArgs (pushCellDLAL A) [.var 9, symValDLAL s, reR],
        reO, symValDLAL (some b), finValDLAL Q q']
  | .sweep sOut q' _ =>
      let reL := appLinArgs (pushCellDLAL A) [.var 9, .var 8, .var 7]
      let reO := appLinArgs (pushCellDLAL A) [.var 3, .var 2, .var 1]
      appLinArgs (.var 0) [reL, .var 4,
        appLinArgs (pushCellDLAL A) [.var 6, symValDLAL sOut, reO], .var 5, finValDLAL Q q']
  | .clearLeft q' _ =>
      let reR := appLinArgs (pushCellDLAL A) [.var 6, .var 5, .var 4]
      let reO := appLinArgs (pushCellDLAL A) [.var 3, .var 2, .var 1]
      appLinArgs (.var 0) [.var 7, appLinArgs (pushCellDLAL A) [.var 9, symValDLAL none, reR],
        reO, symValDLAL s, finValDLAL Q q']
  | .revOut q' _ =>
      let reL := appLinArgs (pushCellDLAL A) [.var 9, .var 8, .var 7]
      let reR := appLinArgs (pushCellDLAL A) [.var 6, .var 5, .var 4]
      appLinArgs (.var 0) [appLinArgs (pushCellDLAL A) [.var 3, .var 2, reL], reR, .var 1,
        symValDLAL s, finValDLAL Q q']

/-- Closed `DLAL` action combinator `applyConfigActionDLAL Q A B s act : ActionFnTyDLAL Q A B`
implementing `act` given the statically known head symbol `s`. -/
def applyConfigActionDLAL (Q : Nat) (A B : DLALType) (s : BinaryMachine.Symbol)
    (act : ConfigAction Q) : DLALTerm :=
  wrapLinLams [StepFnTyDLAL A, symDLALTy, .lolli A A, StepFnTyDLAL A, symDLALTy, .lolli A A,
    StepFnTyDLAL A, symDLALTy, .lolli A A, ContDLAL Q A B] (applyConfigActionBody Q A B s act)

/-- `applyConfigActionDLAL Q A B s act` has closed type `ActionFnTyDLAL Q A B`. -/
theorem applyConfigActionDLAL_hasType (Q : Nat) (A B : DLALType) (s : BinaryMachine.Symbol)
    (act : ConfigAction Q) :
    HasDLALType [] [] (applyConfigActionDLAL Q A B s act) (ActionFnTyDLAL Q A B) := by
  let Δ₁₀ : LinCtx := [some (ContDLAL Q A B), some (.lolli A A), some symDLALTy, some (StepFnTyDLAL A),
    some (.lolli A A), some symDLALTy, some (StepFnTyDLAL A), some (.lolli A A), some symDLALTy,
    some (StepFnTyDLAL A)]
  have h10 : Δ₁₀.length = 10 := rfl
  have hv := fun i C (hg : Δ₁₀[i]? = some (some C)) =>
    hasDLALType_mask_var [] Δ₁₀ (· == i) i C hg (by simp)
  have hst : ∀ (m₁ m₂ : Nat → Bool) {u v : DLALTerm} {X Y : DLALType},
      (∀ i < 10, m₁ i = true → m₂ i = false) →
      HasDLALType [] (maskLinCtx Δ₁₀ m₁) u (.lolli X Y) →
      HasDLALType [] (maskLinCtx Δ₁₀ m₂) v X →
      HasDLALType [] (maskLinCtx Δ₁₀ (fun i => m₁ i || m₂ i)) (.appLin u v) Y :=
    fun m₁ m₂ _ _ _ _ hd hu hv' =>
      .appLin (ctxSplit_mask_len Δ₁₀ 10 h10 m₁ m₂ _ hd (fun _ _ => rfl)) hu hv'
  have hpush : ∀ (m₁ m₂ m₃ : Nat → Bool) {u v w : DLALTerm},
      (∀ i < 10, m₁ i = true → m₂ i = false) →
      (∀ i < 10, (m₁ i || m₂ i) = true → m₃ i = false) →
      HasDLALType [] (maskLinCtx Δ₁₀ m₁) u (StepFnTyDLAL A) →
      HasDLALType [] (maskLinCtx Δ₁₀ m₂) v symDLALTy →
      HasDLALType [] (maskLinCtx Δ₁₀ m₃) w (.lolli A A) →
      HasDLALType [] (maskLinCtx Δ₁₀ (fun i => (m₁ i || m₂ i) || m₃ i))
        (appLinArgs (pushCellDLAL A) [u, v, w]) (.lolli A A) := by
    intro m₁ m₂ m₃ u v w h12 h123 hu hv' hw
    have h0 : HasDLALType [] (maskLinCtx Δ₁₀ (fun _ => false)) (pushCellDLAL A) _ :=
      hasDLALType_mask_closed (pushCellDLAL_hasType A)
    have ha1 := hst _ _ (fun _ _ h => by cases h) h0 hu
    simp only [Bool.false_or] at ha1
    exact hst _ _ h123 (hst _ _ h12 ha1 hv') hw
  have hsym : ∀ u : BinaryMachine.Symbol,
      HasDLALType [] (maskLinCtx Δ₁₀ (fun _ => false)) (symValDLAL u) symDLALTy := fun u =>
    hasDLALType_mask_closed (symValDLAL_hasType u)
  have hfin : ∀ q',
      HasDLALType [] (maskLinCtx Δ₁₀ (fun _ => false)) (finValDLAL Q q') (finDLALTy (max 1 Q)) :=
    fun q' => hasDLALType_mask_closed (finValDLAL_hasType Q q')
  have hk_app : ∀ (mL mR mO mH : Nat → Bool) {tL tR tO tH tQ : DLALTerm},
      (∀ i < 10, (i == 0) = true → mL i = false) →
      (∀ i < 10, (i == 0 || mL i) = true → mR i = false) →
      (∀ i < 10, ((i == 0 || mL i) || mR i) = true → mO i = false) →
      (∀ i < 10, (((i == 0 || mL i) || mR i) || mO i) = true → mH i = false) →
      HasDLALType [] (maskLinCtx Δ₁₀ mL) tL (.lolli A A) →
      HasDLALType [] (maskLinCtx Δ₁₀ mR) tR (.lolli A A) →
      HasDLALType [] (maskLinCtx Δ₁₀ mO) tO (.lolli A A) →
      HasDLALType [] (maskLinCtx Δ₁₀ mH) tH symDLALTy →
      HasDLALType [] (maskLinCtx Δ₁₀ (fun _ => false)) tQ (finDLALTy (max 1 Q)) →
      HasDLALType [] (maskLinCtx Δ₁₀ (fun i => (((i == 0 || mL i) || mR i) || mO i) || mH i))
        (appLinArgs (.var 0) [tL, tR, tO, tH, tQ]) B := by
    intro mL mR mO mH _ _ _ _ _ d1 d2 d3 d4 hL hR hO hH hQ
    have ha1 := hst _ _ d1 (hv 0 _ rfl) hL
    have ha2 := hst _ _ d2 ha1 hR
    have ha3 := hst _ _ d3 ha2 hO
    have ha4 := hst _ _ d4 ha3 hH
    have ha5 := hst _ _ (fun _ _ _ => rfl) ha4 hQ
    simpa only [appLinArgs, Bool.or_false] using ha5
  have hreL := hpush (· == 9) (· == 8) (· == 7) (by decide) (by decide)
    (hv 9 _ rfl) (hv 8 _ rfl) (hv 7 _ rfl)
  have hreR := hpush (· == 6) (· == 5) (· == 4) (by decide) (by decide)
    (hv 6 _ rfl) (hv 5 _ rfl) (hv 4 _ rfl)
  have hreO := hpush (· == 3) (· == 2) (· == 1) (by decide) (by decide)
    (hv 3 _ rfl) (hv 2 _ rfl) (hv 1 _ rfl)
  refine wrapLinLams_hasType [StepFnTyDLAL A, symDLALTy, .lolli A A, StepFnTyDLAL A, symDLALTy,
    .lolli A A, StepFnTyDLAL A, symDLALTy, .lolli A A, ContDLAL Q A B] ?_
  change HasDLALType [] Δ₁₀ _ B
  have hfin_done : ∀ (m : Nat → Bool) {t : DLALTerm},
      HasDLALType [] (maskLinCtx Δ₁₀ m) t B → HasDLALType [] Δ₁₀ t B := fun m _ ht => by
    have hw := hasDLALType_weakenLin.1 ht (linWeaken_mask_mono_len Δ₁₀ 10 h10 m (fun _ => true)
      (by intro _ _ _; rfl))
    rwa [maskLinCtx_allTrue Δ₁₀] at hw
  cases act with
  | write s' q' _ =>
      exact hfin_done _ (hk_app _ _ _ (fun _ => false) (by decide) (by decide) (by decide)
        (by decide) hreL hreR hreO (hsym s') (hfin q'))
  | moveLeft q' _ =>
      have hR' := hpush (· == 9) (fun _ => false) (fun i => (i == 6 || i == 5) || i == 4)
        (by decide) (by decide) (hv 9 _ rfl) (hsym s) hreR
      exact hfin_done _ (hk_app _ _ _ (· == 8) (by decide) (by decide) (by decide) (by decide)
        (hv 7 _ rfl) hR' hreO (hv 8 _ rfl) (hfin q'))
  | moveRight q' _ =>
      have hL' := hpush (· == 6) (fun _ => false) (fun i => (i == 9 || i == 8) || i == 7)
        (by decide) (by decide) (hv 6 _ rfl) (hsym s) hreL
      exact hfin_done _ (hk_app _ _ _ (· == 5) (by decide) (by decide) (by decide) (by decide)
        hL' (hv 4 _ rfl) hreO (hv 5 _ rfl) (hfin q'))
  | pushInput b q' _ =>
      have hR' := hpush (· == 9) (fun _ => false) (fun i => (i == 6 || i == 5) || i == 4)
        (by decide) (by decide) (hv 9 _ rfl) (hsym s) hreR
      exact hfin_done _ (hk_app _ _ _ (fun _ => false) (by decide) (by decide) (by decide)
        (by decide) (hv 7 _ rfl) hR' hreO (hsym (some b)) (hfin q'))
  | sweep sOut q' _ =>
      have hO' := hpush (· == 6) (fun _ => false) (fun i => (i == 3 || i == 2) || i == 1)
        (by decide) (by decide) (hv 6 _ rfl) (hsym sOut) hreO
      exact hfin_done _ (hk_app _ _ _ (· == 5) (by decide) (by decide) (by decide) (by decide)
        hreL (hv 4 _ rfl) hO' (hv 5 _ rfl) (hfin q'))
  | clearLeft q' _ =>
      have hR' := hpush (· == 9) (fun _ => false) (fun i => (i == 6 || i == 5) || i == 4)
        (by decide) (by decide) (hv 9 _ rfl) (hsym none) hreR
      exact hfin_done _ (hk_app _ _ _ (fun _ => false) (by decide) (by decide) (by decide)
        (by decide) (hv 7 _ rfl) hR' hreO (hsym s) (hfin q'))
  | revOut q' _ =>
      have hL' := hpush (· == 3) (· == 2) (fun i => (i == 9 || i == 8) || i == 7)
        (by decide) (by decide) (hv 3 _ rfl) (hv 2 _ rfl) hreL
      exact hfin_done _ (hk_app _ _ _ (fun _ => false) (by decide) (by decide) (by decide)
        (by decide) hL' hreR (hv 1 _ rfl) (hsym s) (hfin q'))

private theorem tySubstTerm_applyConfigActionDLAL (σ : Nat → DLALType) (Q : Nat) (A B : DLALType)
    (s : BinaryMachine.Symbol) (act : ConfigAction Q) :
    tySubstTerm σ (applyConfigActionDLAL Q A B s act) =
      applyConfigActionDLAL Q (substTy σ A) (substTy σ B) s act := by
  cases act <;> simp [applyConfigActionDLAL, applyConfigActionBody, tySubstTerm_wrapLinLams,
    StepFnTyDLAL, ContDLAL, substTy, substTy_symDLALTy, substTy_finDLALTy,
    tySubstTerm_appLinArgs, tySubstTerm, tySubstTerm_pushCellDLAL, tySubstTerm_symValDLAL,
    tySubstTerm_finValDLAL]

private theorem applyConfigActionDLAL_spec (A B : DLALType) {P : DLALTerm → Prop}
    {Q : Nat} {s : BinaryMachine.Symbol} {act : ConfigAction Q}
    {q : Nat} {L R Out : List BinaryMachine.Symbol}
    {fL sL tl fR sR tr fO sO tO K : DLALTerm}
    (hL : IsPoppedTripleDLAL A P L fL sL tl)
    (hR : IsPoppedTripleDLAL A P R fR sR tr)
    (hO : IsPoppedTripleDLAL A P Out fO sO tO)
    (hK_l : linScoped 0 K = true) :
    let res := evalConfigAction s act (q, L, s, R, Out)
    ∃ tL' tR' tO' tH',
      RepresentsStackDLAL P res.2.1 tL' ∧
      RepresentsStackDLAL P res.2.2.2.1 tR' ∧
      RepresentsStackDLAL P res.2.2.2.2 tO' ∧
      linScoped 0 tH' = true ∧ impScoped 0 tH' = true ∧
      DLALSteps tH' (symValDLAL res.2.2.1) ∧
      DLALSteps
        (appLinArgs (applyConfigActionDLAL Q A B s act) [fL, sL, tl, fR, sR, tr, fO, sO, tO, K])
        (appLinArgs K [tL', tR', tO', tH', finValDLAL Q res.1]) := by
  have hpc_l := (closed_scoped (pushCellDLAL_hasType A)).1
  have hL_sc := hL.2.2.2.2
  have hR_sc := hR.2.2.2.2
  have hO_sc := hO.2.2.2.2
  have htl_l : linScoped 0 tl = true := by cases L <;> exact hL_sc.2.2.1
  have htr_l : linScoped 0 tr = true := by cases R <;> exact hR_sc.2.2.1
  have hto_l : linScoped 0 tO = true := by cases Out <;> exact hO_sc.2.2.1
  have hall_sc : ∀ x ∈ [fL, sL, tl, fR, sR, tr, fO, sO, tO, K], linScoped 0 x = true := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hL.1
    · exact hL.2.2.1
    · exact htl_l
    · exact hR.1
    · exact hR.2.2.1
    · exact htr_l
    · exact hO.1
    · exact hO.2.2.1
    · exact hto_l
    · exact hK_l
  have hreL := repush_representsStackDLAL A hL
  have hreR := repush_representsStackDLAL A hR
  have hreO := repush_representsStackDLAL A hO
  let As10 := [StepFnTyDLAL A, symDLALTy, .lolli A A, StepFnTyDLAL A, symDLALTy, .lolli A A,
    StepFnTyDLAL A, symDLALTy, .lolli A A, ContDLAL Q A B]
  let args10 := [fL, sL, tl, fR, sR, tr, fO, sO, tO, K]
  cases act with
  | write s' q' hq' =>
      have hs'_l := (closed_scoped (symValDLAL_hasType s')).1
      have hs'_i := (closed_scoped (symValDLAL_hasType s')).2
      have hq'_l := (closed_scoped (finValDLAL_hasType Q q')).1
      have hred := appLinArgs_wrapLinLams_redK (As := As10) (args := args10)
        (applyConfigActionBody Q A B s (.write s' q' hq')) rfl hall_sc
      have hsub : substLin (revSlotK args10)
          (applyConfigActionBody Q A B s (.write s' q' hq')) =
          appLinArgs K [appLinArgs (pushCellDLAL A) [fL, sL, tl],
            appLinArgs (pushCellDLAL A) [fR, sR, tr],
            appLinArgs (pushCellDLAL A) [fO, sO, tO], symValDLAL s', finValDLAL Q q'] := by
        simp only [applyConfigActionBody, substLin_appLinArgs, List.map_cons, List.map_nil,
          substLin_zero hpc_l, substLin_zero hs'_l, substLin_zero hq'_l, substLin, revSlotK]
        rfl
      rw [hsub] at hred
      exact ⟨_, _, _, symValDLAL s', hreL, hreR, hreO, hs'_l, hs'_i, .refl _, hred⟩
  | moveLeft q' hq' =>
      have hs_l := (closed_scoped (symValDLAL_hasType s)).1
      have hq'_l := (closed_scoped (finValDLAL_hasType Q q')).1
      have hred := appLinArgs_wrapLinLams_redK (As := As10) (args := args10)
        (applyConfigActionBody Q A B s (.moveLeft q' hq')) rfl hall_sc
      have hsub : substLin (revSlotK args10)
          (applyConfigActionBody Q A B s (.moveLeft q' hq')) =
          appLinArgs K [tl, appLinArgs (pushCellDLAL A) [fL, symValDLAL s,
            appLinArgs (pushCellDLAL A) [fR, sR, tr]],
            appLinArgs (pushCellDLAL A) [fO, sO, tO], sL, finValDLAL Q q'] := by
        simp only [applyConfigActionBody, substLin_appLinArgs, List.map_cons, List.map_nil,
          substLin_zero hpc_l, substLin_zero hs_l, substLin_zero hq'_l, substLin, revSlotK]
        rfl
      rw [hsub] at hred
      have hpR := push_with_freedDLAL A (s := s) hL hreR
      cases L with
      | nil => exact ⟨tl, _, _, sL, hL_sc.2.2, hpR, hreO, hL.2.2.1, hL.2.2.2.1, hL_sc.2.1, hred⟩
      | cons _ _ => exact ⟨tl, _, _, sL, hL_sc.2.2, hpR, hreO, hL.2.2.1, hL.2.2.2.1, hL_sc.2.1, hred⟩
  | moveRight q' hq' =>
      have hs_l := (closed_scoped (symValDLAL_hasType s)).1
      have hq'_l := (closed_scoped (finValDLAL_hasType Q q')).1
      have hred := appLinArgs_wrapLinLams_redK (As := As10) (args := args10)
        (applyConfigActionBody Q A B s (.moveRight q' hq')) rfl hall_sc
      have hsub : substLin (revSlotK args10)
          (applyConfigActionBody Q A B s (.moveRight q' hq')) =
          appLinArgs K [appLinArgs (pushCellDLAL A) [fR, symValDLAL s,
            appLinArgs (pushCellDLAL A) [fL, sL, tl]], tr,
            appLinArgs (pushCellDLAL A) [fO, sO, tO], sR, finValDLAL Q q'] := by
        simp only [applyConfigActionBody, substLin_appLinArgs, List.map_cons, List.map_nil,
          substLin_zero hpc_l, substLin_zero hs_l, substLin_zero hq'_l, substLin, revSlotK]
        rfl
      rw [hsub] at hred
      have hpL := push_with_freedDLAL A (s := s) hR hreL
      cases R with
      | nil => exact ⟨_, tr, _, sR, hpL, hR_sc.2.2, hreO, hR.2.2.1, hR.2.2.2.1, hR_sc.2.1, hred⟩
      | cons _ _ => exact ⟨_, tr, _, sR, hpL, hR_sc.2.2, hreO, hR.2.2.1, hR.2.2.2.1, hR_sc.2.1, hred⟩
  | pushInput b q' hq' =>
      have hs_l := (closed_scoped (symValDLAL_hasType s)).1
      have hb_l := (closed_scoped (symValDLAL_hasType (some b))).1
      have hb_i := (closed_scoped (symValDLAL_hasType (some b))).2
      have hq'_l := (closed_scoped (finValDLAL_hasType Q q')).1
      have hred := appLinArgs_wrapLinLams_redK (As := As10) (args := args10)
        (applyConfigActionBody Q A B s (.pushInput b q' hq')) rfl hall_sc
      have hsub : substLin (revSlotK args10)
          (applyConfigActionBody Q A B s (.pushInput b q' hq')) =
          appLinArgs K [tl, appLinArgs (pushCellDLAL A) [fL, symValDLAL s,
            appLinArgs (pushCellDLAL A) [fR, sR, tr]],
            appLinArgs (pushCellDLAL A) [fO, sO, tO], symValDLAL (some b), finValDLAL Q q'] := by
        simp only [applyConfigActionBody, substLin_appLinArgs, List.map_cons, List.map_nil,
          substLin_zero hpc_l, substLin_zero hs_l, substLin_zero hb_l, substLin_zero hq'_l,
          substLin, revSlotK]
        rfl
      rw [hsub] at hred
      have hpR := push_with_freedDLAL A (s := s) hL hreR
      cases L with
      | nil => exact ⟨tl, _, _, symValDLAL (some b), hL_sc.2.2, hpR, hreO, hb_l, hb_i, .refl _, hred⟩
      | cons _ _ => exact ⟨tl, _, _, symValDLAL (some b), hL_sc.2.2, hpR, hreO, hb_l, hb_i, .refl _, hred⟩
  | sweep sOut q' hq' =>
      have hso_l := (closed_scoped (symValDLAL_hasType sOut)).1
      have hq'_l := (closed_scoped (finValDLAL_hasType Q q')).1
      have hred := appLinArgs_wrapLinLams_redK (As := As10) (args := args10)
        (applyConfigActionBody Q A B s (.sweep sOut q' hq')) rfl hall_sc
      have hsub : substLin (revSlotK args10)
          (applyConfigActionBody Q A B s (.sweep sOut q' hq')) =
          appLinArgs K [appLinArgs (pushCellDLAL A) [fL, sL, tl], tr,
            appLinArgs (pushCellDLAL A) [fR, symValDLAL sOut,
              appLinArgs (pushCellDLAL A) [fO, sO, tO]], sR, finValDLAL Q q'] := by
        simp only [applyConfigActionBody, substLin_appLinArgs, List.map_cons, List.map_nil,
          substLin_zero hpc_l, substLin_zero hso_l, substLin_zero hq'_l, substLin, revSlotK]
        rfl
      rw [hsub] at hred
      have hpO := push_with_freedDLAL A (s := sOut) hR hreO
      cases R with
      | nil => exact ⟨_, tr, _, sR, hreL, hR_sc.2.2, hpO, hR.2.2.1, hR.2.2.2.1, hR_sc.2.1, hred⟩
      | cons _ _ => exact ⟨_, tr, _, sR, hreL, hR_sc.2.2, hpO, hR.2.2.1, hR.2.2.2.1, hR_sc.2.1, hred⟩
  | clearLeft q' hq' =>
      have hs_l := (closed_scoped (symValDLAL_hasType s)).1
      have hs_i := (closed_scoped (symValDLAL_hasType s)).2
      have hn_l := (closed_scoped (symValDLAL_hasType none)).1
      have hq'_l := (closed_scoped (finValDLAL_hasType Q q')).1
      have hred := appLinArgs_wrapLinLams_redK (As := As10) (args := args10)
        (applyConfigActionBody Q A B s (.clearLeft q' hq')) rfl hall_sc
      have hsub : substLin (revSlotK args10)
          (applyConfigActionBody Q A B s (.clearLeft q' hq')) =
          appLinArgs K [tl, appLinArgs (pushCellDLAL A) [fL, symValDLAL none,
            appLinArgs (pushCellDLAL A) [fR, sR, tr]],
            appLinArgs (pushCellDLAL A) [fO, sO, tO], symValDLAL s, finValDLAL Q q'] := by
        simp only [applyConfigActionBody, substLin_appLinArgs, List.map_cons, List.map_nil,
          substLin_zero hpc_l, substLin_zero hs_l, substLin_zero hn_l, substLin_zero hq'_l,
          substLin, revSlotK]
        rfl
      rw [hsub] at hred
      have hpR := push_with_freedDLAL A (s := none) hL hreR
      cases L with
      | nil => exact ⟨tl, _, _, symValDLAL s, hL_sc.2.2, hpR, hreO, hs_l, hs_i, .refl _, hred⟩
      | cons _ _ => exact ⟨tl, _, _, symValDLAL s, hL_sc.2.2, hpR, hreO, hs_l, hs_i, .refl _, hred⟩
  | revOut q' hq' =>
      have hs_l := (closed_scoped (symValDLAL_hasType s)).1
      have hs_i := (closed_scoped (symValDLAL_hasType s)).2
      have hq'_l := (closed_scoped (finValDLAL_hasType Q q')).1
      have hred := appLinArgs_wrapLinLams_redK (As := As10) (args := args10)
        (applyConfigActionBody Q A B s (.revOut q' hq')) rfl hall_sc
      have hsub : substLin (revSlotK args10)
          (applyConfigActionBody Q A B s (.revOut q' hq')) =
          appLinArgs K [appLinArgs (pushCellDLAL A) [fO, sO,
            appLinArgs (pushCellDLAL A) [fL, sL, tl]],
            appLinArgs (pushCellDLAL A) [fR, sR, tr], tO, symValDLAL s, finValDLAL Q q'] := by
        simp only [applyConfigActionBody, substLin_appLinArgs, List.map_cons, List.map_nil,
          substLin_zero hpc_l, substLin_zero hs_l, substLin_zero hq'_l, substLin, revSlotK]
        rfl
      rw [hsub] at hred
      have hpL := push_with_freed_symDLAL A hO hreL
      cases Out with
      | nil => exact ⟨_, _, tO, symValDLAL s, hpL, hreR, hO_sc.2.2, hs_l, hs_i, .refl _, hred⟩
      | cons _ _ => exact ⟨_, _, tO, symValDLAL s, hpL, hreR, hO_sc.2.2, hs_l, hs_i, .refl _, hred⟩

/-- Three-stack unpop combinator `unpop3DLAL Q A B`: unpops `(L, R, Out)` in sequence and passes
all three head triples plus continuation `K` to `actFn`. -/
def unpop3DLAL (Q : Nat) (A B : DLALType) : DLALTerm :=
  let T := DLALType.lolli (TapeAccDLAL A) (TapeAccDLAL A)
  let Act := ActionFnTyDLAL Q A B
  let Kty := ContDLAL Q A B
  let S3 := [StepFnTyDLAL A, symDLALTy, .lolli A A]
  wrapLinLams [T, T, T, Act, Kty]
    (appLinArgs (unpopOneDLAL A B)
      [.var 4,
       wrapLinLams S3
         (appLinArgs (unpopOneDLAL A B)
           [.var 6,
            wrapLinLams S3
              (appLinArgs (unpopOneDLAL A B)
                [.var 8,
                 wrapLinLams S3
                   (appLinArgs (.var 10)
                     [.var 8, .var 7, .var 6, .var 5, .var 4, .var 3, .var 2, .var 1, .var 0,
                      .var 9])])])])

/-- `unpop3DLAL Q A B` has closed type
`(TapeAccDLAL A ⊸ TapeAccDLAL A) ⊸ ... ⊸ ActionFnTyDLAL Q A B ⊸ ContDLAL Q A B ⊸ B`. -/
theorem unpop3DLAL_hasType (Q : Nat) (A B : DLALType) :
    HasDLALType [] [] (unpop3DLAL Q A B)
      (lolliArrows [.lolli (TapeAccDLAL A) (TapeAccDLAL A),
        .lolli (TapeAccDLAL A) (TapeAccDLAL A),
        .lolli (TapeAccDLAL A) (TapeAccDLAL A), ActionFnTyDLAL Q A B, ContDLAL Q A B] B) := by
  let T := DLALType.lolli (TapeAccDLAL A) (TapeAccDLAL A)
  let Act := ActionFnTyDLAL Q A B
  let Kty := ContDLAL Q A B
  let S3 := [StepFnTyDLAL A, symDLALTy, .lolli A A]
  let Δ₅ : LinCtx := [some Kty, some Act, some T, some T, some T]
  let Δ₈ : LinCtx := [some (.lolli A A), some symDLALTy, some (StepFnTyDLAL A),
    some Kty, some Act, some T, some T, none]
  let Δ₁₁ : LinCtx := [some (.lolli A A), some symDLALTy, some (StepFnTyDLAL A),
    some (.lolli A A), some symDLALTy, some (StepFnTyDLAL A),
    some Kty, some Act, some T, none, none]
  let Δ₁₄ : LinCtx := [some (.lolli A A), some symDLALTy, some (StepFnTyDLAL A),
    some (.lolli A A), some symDLALTy, some (StepFnTyDLAL A),
    some (.lolli A A), some symDLALTy, some (StepFnTyDLAL A),
    some Kty, some Act, none, none, none]
  refine wrapLinLams_hasType [T, T, T, Act, Kty] ?_
  change HasDLALType [] Δ₅ _ B
  have hv5 := fun i C (hg : Δ₅[i]? = some (some C)) =>
    hasDLALType_mask_var [] Δ₅ (· == i) i C hg (by simp)
  have hv8 := fun i C (hg : Δ₈[i]? = some (some C)) =>
    hasDLALType_mask_var [] Δ₈ (· == i) i C hg (by simp)
  have hv11 := fun i C (hg : Δ₁₁[i]? = some (some C)) =>
    hasDLALType_mask_var [] Δ₁₁ (· == i) i C hg (by simp)
  have hv14 := fun i C (hg : Δ₁₄[i]? = some (some C)) =>
    hasDLALType_mask_var [] Δ₁₄ (· == i) i C hg (by simp)
  have hcont3 : HasDLALType [] (maskLinCtx Δ₁₁ (fun i => i < 8))
      (wrapLinLams S3 (appLinArgs (.var 10)
        [.var 8, .var 7, .var 6, .var 5, .var 4, .var 3, .var 2, .var 1, .var 0, .var 9]))
      (lolliArrows S3 B) := by
    refine wrapLinLams_hasType S3 ?_
    change HasDLALType [] Δ₁₄ _ B
    have hstep14 : ∀ (m₁ m₂ : Nat → Bool) {u v : DLALTerm} {X Y : DLALType},
        (∀ i < 14, m₁ i = true → m₂ i = false) →
        HasDLALType [] (maskLinCtx Δ₁₄ m₁) u (.lolli X Y) →
        HasDLALType [] (maskLinCtx Δ₁₄ m₂) v X →
        HasDLALType [] (maskLinCtx Δ₁₄ (fun i => m₁ i || m₂ i)) (.appLin u v) Y :=
      fun m₁ m₂ _ _ _ _ hd hu hv' =>
        .appLin (ctxSplit_mask_len Δ₁₄ 14 rfl m₁ m₂ _ hd (fun _ _ => rfl)) hu hv'
    have s1 := hstep14 (· == 10) (· == 8) (by decide) (hv14 10 _ rfl) (hv14 8 _ rfl)
    have s2 := hstep14 _ (· == 7) (by decide) s1 (hv14 7 _ rfl)
    have s3 := hstep14 _ (· == 6) (by decide) s2 (hv14 6 _ rfl)
    have s4 := hstep14 _ (· == 5) (by decide) s3 (hv14 5 _ rfl)
    have s5 := hstep14 _ (· == 4) (by decide) s4 (hv14 4 _ rfl)
    have s6 := hstep14 _ (· == 3) (by decide) s5 (hv14 3 _ rfl)
    have s7 := hstep14 _ (· == 2) (by decide) s6 (hv14 2 _ rfl)
    have s8 := hstep14 _ (· == 1) (by decide) s7 (hv14 1 _ rfl)
    have s9 := hstep14 _ (· == 0) (by decide) s8 (hv14 0 _ rfl)
    have s10 := hstep14 _ (· == 9) (by decide) s9 (hv14 9 _ rfl)
    simpa only [appLinArgs] using hasDLALType_weakenLin.1 s10
      (linWeaken_mask_mono_len Δ₁₄ 14 rfl _ (fun _ => true) (by decide))
      |> fun h => (maskLinCtx_allTrue Δ₁₄) ▸ h
  have hu3 := HasDLALType.appLin
    (ctxSplit_mask_len Δ₁₁ 11 rfl (fun _ => false) (· == 8) (· == 8) (by decide) (by decide))
    (hasDLALType_mask_closed (unpopOneDLAL_hasType A B)) (hv11 8 _ rfl)
  have hu3b := HasDLALType.appLin
    (ctxSplit_mask_len Δ₁₁ 11 rfl (· == 8) (fun i => i < 8) (fun i => i < 9) (by decide) (by decide))
    hu3 hcont3
  have hcont2 : HasDLALType [] (maskLinCtx Δ₈ (fun i => i < 6))
      (wrapLinLams S3 (appLinArgs (unpopOneDLAL A B) [.var 8,
        wrapLinLams S3 (appLinArgs (.var 10)
          [.var 8, .var 7, .var 6, .var 5, .var 4, .var 3, .var 2, .var 1, .var 0, .var 9])]))
      (lolliArrows S3 B) := by
    refine wrapLinLams_hasType S3 ?_
    exact hu3b
  have hu2 := HasDLALType.appLin
    (ctxSplit_mask_len Δ₈ 8 rfl (fun _ => false) (· == 6) (· == 6) (by decide) (by decide))
    (hasDLALType_mask_closed (unpopOneDLAL_hasType A B)) (hv8 6 _ rfl)
  have hu2b := HasDLALType.appLin
    (ctxSplit_mask_len Δ₈ 8 rfl (· == 6) (fun i => i < 6) (fun i => i < 7) (by decide) (by decide))
    hu2 hcont2
  have hcont1 : HasDLALType [] (maskLinCtx Δ₅ (fun i => i < 4))
      (wrapLinLams S3 (appLinArgs (unpopOneDLAL A B) [.var 6,
        wrapLinLams S3 (appLinArgs (unpopOneDLAL A B) [.var 8,
          wrapLinLams S3 (appLinArgs (.var 10)
            [.var 8, .var 7, .var 6, .var 5, .var 4, .var 3, .var 2, .var 1, .var 0, .var 9])])]))
      (lolliArrows S3 B) := by
    refine wrapLinLams_hasType S3 ?_
    exact hu2b
  have hu1 := HasDLALType.appLin
    (ctxSplit_mask_len Δ₅ 5 rfl (fun _ => false) (· == 4) (· == 4) (by decide) (by decide))
    (hasDLALType_mask_closed (unpopOneDLAL_hasType A B)) (hv5 4 _ rfl)
  have hu1b := HasDLALType.appLin
    (ctxSplit_mask_len Δ₅ 5 rfl (· == 4) (fun i => i < 4) (fun _ => true) (by decide) (by decide))
    hu1 hcont1
  rwa [maskLinCtx_allTrue Δ₅] at hu1b

private theorem tySubstTerm_unpop3DLAL (σ : Nat → DLALType) (Q : Nat) (A B : DLALType) :
    tySubstTerm σ (unpop3DLAL Q A B) = unpop3DLAL Q (substTy σ A) (substTy σ B) := by
  simp only [unpop3DLAL, tySubstTerm_wrapLinLams, tySubstTerm_appLinArgs, tySubstTerm_unpopOneDLAL,
    tySubstTerm, List.map_cons, List.map_nil, substTy_tapeAccDLAL, substTy_actionFnTyDLAL,
    substTy_contDLAL, substTy_stepFnTyDLAL, substTy_symDLALTy, substTy]

private theorem unpop3DLAL_spec (Q : Nat) (A B : DLALType) {P : DLALTerm → Prop}
    {L R Out : List BinaryMachine.Symbol} {tL tR tO actFn K : DLALTerm}
    (htL : RepresentsStackDLAL
      (fun u => ∃ g, P g ∧ linScoped 0 g = true ∧ impScoped 0 g = true ∧ u = .appLin (liftStepDLAL A) g)
      L tL)
    (htR : RepresentsStackDLAL
      (fun u => ∃ g, P g ∧ linScoped 0 g = true ∧ impScoped 0 g = true ∧ u = .appLin (liftStepDLAL A) g)
      R tR)
    (htO : RepresentsStackDLAL
      (fun u => ∃ g, P g ∧ linScoped 0 g = true ∧ impScoped 0 g = true ∧ u = .appLin (liftStepDLAL A) g)
      Out tO)
    (hact_l : linScoped 0 actFn = true) (hK_l : linScoped 0 K = true) :
    ∃ fL sL tl fR sR tr fO sO tO',
      IsPoppedTripleDLAL A P L fL sL tl ∧
      IsPoppedTripleDLAL A P R fR sR tr ∧
      IsPoppedTripleDLAL A P Out fO sO tO' ∧
      DLALSteps (appLinArgs (unpop3DLAL Q A B) [tL, tR, tO, actFn, K])
        (appLinArgs actFn [fL, sL, tl, fR, sR, tr, fO, sO, tO', K]) := by
  let T := DLALType.lolli (TapeAccDLAL A) (TapeAccDLAL A)
  let S3 := [StepFnTyDLAL A, symDLALTy, .lolli A A]
  have hu1_l := (closed_scoped (unpopOneDLAL_hasType A B)).1
  let k3 := wrapLinLams S3 (appLinArgs (unpopOneDLAL A B)
    [tO, wrapLinLams S3 (appLinArgs actFn
      [.var 8, .var 7, .var 6, .var 5, .var 4, .var 3, .var 2, .var 1, .var 0, K])])
  let k2 := wrapLinLams S3 (appLinArgs (unpopOneDLAL A B)
    [tR, wrapLinLams S3 (appLinArgs (unpopOneDLAL A B)
      [tO, wrapLinLams S3 (appLinArgs actFn
        [.var 8, .var 7, .var 6, .var 5, .var 4, .var 3, .var 2, .var 1, .var 0, K])])])
  let hlenS3 : S3.length = 3 := rfl
  have hk2_l : linScoped 0 k2 = true := by
    simp [k2, linScoped, linScoped_wrapLinLams, linScoped_appLinArgs, hlenS3,
      linScoped_ge0 hu1_l, linScoped_ge0 htR.1, linScoped_ge0 htO.1,
      linScoped_ge0 hact_l, linScoped_ge0 hK_l]
  have hred0 : DLALSteps (appLinArgs (unpop3DLAL Q A B) [tL, tR, tO, actFn, K])
      (appLinArgs (unpopOneDLAL A B) [tL, k2]) := by
    let body5 := appLinArgs (unpopOneDLAL A B)
      [.var 4,
       wrapLinLams S3
         (appLinArgs (unpopOneDLAL A B)
           [.var 6,
            wrapLinLams S3
              (appLinArgs (unpopOneDLAL A B)
                [.var 8,
                 wrapLinLams S3
                   (appLinArgs (.var 10)
                     [.var 8, .var 7, .var 6, .var 5, .var 4, .var 3, .var 2, .var 1, .var 0,
                      .var 9])])])]
    have h1 := appLinArgs_wrapLinLams_redK
      (As := [T, T, T, ActionFnTyDLAL Q A B, ContDLAL Q A B]) (args := [tL, tR, tO, actFn, K])
      body5 rfl (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact htL.1
        · exact htR.1
        · exact htO.1
        · exact hact_l
        · exact hK_l)
    have hsub0 : substLin (revSlotK [tL, tR, tO, actFn, K]) body5 =
        appLinArgs (unpopOneDLAL A B) [tL, k2] := by
      simp only [body5, k2, substLin_appLinArgs, List.map_cons, List.map_nil, substLin_zero hu1_l,
        substLin_wrapLinLamsK, hlenS3]
      have h_tl : substLin (revSlotK [tL, tR, tO, actFn, K]) (.var 4) = tL := by
        simp [substLin, revSlotK]
      have h_tr : substLin (liftLinSubst 3 (revSlotK [tL, tR, tO, actFn, K])) (.var 6) = tR := by
        simp [substLin, liftLinSubst, revSlotK, renLin_zero htR.1]
      have h_to : substLin (liftLinSubst 3 (liftLinSubst 3 (revSlotK [tL, tR, tO, actFn, K]))) (.var 8) = tO := by
        simp [substLin, liftLinSubst, revSlotK, renLin_zero htO.1]
      have h_act : substLin (liftLinSubst 3 (liftLinSubst 3 (liftLinSubst 3
          (revSlotK [tL, tR, tO, actFn, K])))) (.var 10) = actFn := by
        simp [substLin, liftLinSubst, revSlotK, renLin_zero hact_l]
      have h_k : substLin (liftLinSubst 3 (liftLinSubst 3 (liftLinSubst 3
          (revSlotK [tL, tR, tO, actFn, K])))) (.var 9) = K := by
        simp [substLin, liftLinSubst, revSlotK, renLin_zero hK_l]
      rw [h_tl, h_tr, h_to, h_act, h_k]
      simp only [substLin, liftLinSubst]
      rfl
    rw [hsub0] at h1
    exact h1
  obtain ⟨fL, sL, tl, hfL, hstep1⟩ := unpopOneDLAL_spec A B hk2_l htL
  have htl_l : linScoped 0 tl = true := by cases L <;> exact hfL.2.2.2.2.2.2.1
  have hk3_spec_l : linScoped 0 (wrapLinLams S3 (appLinArgs (unpopOneDLAL A B)
      [tO, wrapLinLams S3 (appLinArgs actFn
        [fL, sL, tl, .var 5, .var 4, .var 3, .var 2, .var 1, .var 0, K])])) = true := by
    simp [linScoped, linScoped_wrapLinLams, linScoped_appLinArgs, hlenS3,
      linScoped_ge0 hu1_l, linScoped_ge0 htO.1, linScoped_ge0 hact_l,
      linScoped_ge0 hfL.1, linScoped_ge0 hfL.2.2.1, linScoped_ge0 htl_l, linScoped_ge0 hK_l]
  have hred1 : DLALSteps (appLinArgs k2 [fL, sL, tl])
      (appLinArgs (unpopOneDLAL A B) [tR,
        wrapLinLams S3 (appLinArgs (unpopOneDLAL A B)
          [tO, wrapLinLams S3 (appLinArgs actFn
            [fL, sL, tl, .var 5, .var 4, .var 3, .var 2, .var 1, .var 0, K])])]) := by
    let body2 := appLinArgs (unpopOneDLAL A B) [tR, k3]
    have h1 : DLALSteps (appLinArgs k2 [fL, sL, tl]) (substLin (revSlotK [fL, sL, tl]) body2) :=
      appLinArgs_wrapLinLams_redK (As := S3) (args := [fL, sL, tl]) body2 rfl (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> [exact hfL.1; exact hfL.2.2.1; exact htl_l])
    have hsub1 : substLin (revSlotK [fL, sL, tl]) body2 =
        appLinArgs (unpopOneDLAL A B) [tR,
          wrapLinLams S3 (appLinArgs (unpopOneDLAL A B)
            [tO, wrapLinLams S3 (appLinArgs actFn
              [fL, sL, tl, .var 5, .var 4, .var 3, .var 2, .var 1, .var 0, K])])] := by
      simp only [body2, k3, substLin_appLinArgs, List.map_cons, List.map_nil, substLin_zero hu1_l,
        substLin_zero htR.1, substLin_zero htO.1, substLin_zero hact_l, substLin_zero hK_l,
        substLin_wrapLinLamsK, hlenS3]
      have hf8 : substLin (liftLinSubst 3 (liftLinSubst 3 (revSlotK [fL, sL, tl]))) (.var 8) = fL := by
        simp [substLin, liftLinSubst, revSlotK, renLin_zero hfL.1]
      have hf7 : substLin (liftLinSubst 3 (liftLinSubst 3 (revSlotK [fL, sL, tl]))) (.var 7) = sL := by
        simp [substLin, liftLinSubst, revSlotK, renLin_zero hfL.2.2.1]
      have hf6 : substLin (liftLinSubst 3 (liftLinSubst 3 (revSlotK [fL, sL, tl]))) (.var 6) = tl := by
        simp [substLin, liftLinSubst, revSlotK, renLin_zero htl_l]
      rw [hf8, hf7, hf6]
      simp only [substLin, liftLinSubst]
      rfl
    rw [hsub1] at h1
    exact h1
  obtain ⟨fR, sR, tr, hfR, hstep2⟩ := unpopOneDLAL_spec A B hk3_spec_l htR
  have htr_l : linScoped 0 tr = true := by cases R <;> exact hfR.2.2.2.2.2.2.1
  have hk4_l : linScoped 0 (wrapLinLams S3 (appLinArgs actFn
      [fL, sL, tl, fR, sR, tr, .var 2, .var 1, .var 0, K])) = true := by
    simp [linScoped, linScoped_wrapLinLams, linScoped_appLinArgs, hlenS3,
      linScoped_ge0 hact_l, linScoped_ge0 hfL.1, linScoped_ge0 hfL.2.2.1, linScoped_ge0 htl_l,
      linScoped_ge0 hfR.1, linScoped_ge0 hfR.2.2.1, linScoped_ge0 htr_l, linScoped_ge0 hK_l]
  have hred2 : DLALSteps
      (appLinArgs (wrapLinLams S3 (appLinArgs (unpopOneDLAL A B)
        [tO, wrapLinLams S3 (appLinArgs actFn
          [fL, sL, tl, .var 5, .var 4, .var 3, .var 2, .var 1, .var 0, K])])) [fR, sR, tr])
      (appLinArgs (unpopOneDLAL A B)
        [tO, wrapLinLams S3 (appLinArgs actFn
          [fL, sL, tl, fR, sR, tr, .var 2, .var 1, .var 0, K])]) := by
    let body2' := appLinArgs (unpopOneDLAL A B)
      [tO, wrapLinLams S3 (appLinArgs actFn
        [fL, sL, tl, .var 5, .var 4, .var 3, .var 2, .var 1, .var 0, K])]
    have h1 : DLALSteps (appLinArgs (wrapLinLams S3 body2') [fR, sR, tr])
        (substLin (revSlotK [fR, sR, tr]) body2') :=
      appLinArgs_wrapLinLams_redK (As := S3) (args := [fR, sR, tr]) body2' rfl (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> [exact hfR.1; exact hfR.2.2.1; exact htr_l])
    have hsub2 : substLin (revSlotK [fR, sR, tr]) body2' =
        appLinArgs (unpopOneDLAL A B)
          [tO, wrapLinLams S3 (appLinArgs actFn
            [fL, sL, tl, fR, sR, tr, .var 2, .var 1, .var 0, K])] := by
      simp only [body2', substLin_appLinArgs, List.map_cons, List.map_nil, substLin_zero hu1_l,
        substLin_zero htO.1, substLin_zero hact_l, substLin_zero hfL.1, substLin_zero hfL.2.2.1,
        substLin_zero htl_l, substLin_zero hK_l, substLin_wrapLinLamsK, hlenS3]
      have hf5 : substLin (liftLinSubst 3 (revSlotK [fR, sR, tr])) (.var 5) = fR := by
        simp [substLin, liftLinSubst, revSlotK, renLin_zero hfR.1]
      have hf4 : substLin (liftLinSubst 3 (revSlotK [fR, sR, tr])) (.var 4) = sR := by
        simp [substLin, liftLinSubst, revSlotK, renLin_zero hfR.2.2.1]
      have hf3 : substLin (liftLinSubst 3 (revSlotK [fR, sR, tr])) (.var 3) = tr := by
        simp [substLin, liftLinSubst, revSlotK, renLin_zero htr_l]
      rw [hf5, hf4, hf3]
      simp only [substLin, liftLinSubst]
      rfl
    rw [hsub2] at h1
    exact h1
  obtain ⟨fO, sO, tO', hfO, hstep3⟩ := unpopOneDLAL_spec A B hk4_l htO
  have hto_l : linScoped 0 tO' = true := by cases Out <;> exact hfO.2.2.2.2.2.2.1
  have hred3 : DLALSteps
      (appLinArgs (wrapLinLams S3 (appLinArgs actFn
        [fL, sL, tl, fR, sR, tr, .var 2, .var 1, .var 0, K])) [fO, sO, tO'])
      (appLinArgs actFn [fL, sL, tl, fR, sR, tr, fO, sO, tO', K]) := by
    let body3 := appLinArgs actFn [fL, sL, tl, fR, sR, tr, .var 2, .var 1, .var 0, K]
    have h1 : DLALSteps (appLinArgs (wrapLinLams S3 body3) [fO, sO, tO'])
        (substLin (revSlotK [fO, sO, tO']) body3) :=
      appLinArgs_wrapLinLams_redK (As := S3) (args := [fO, sO, tO']) body3 rfl (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> [exact hfO.1; exact hfO.2.2.1; exact hto_l])
    have hsub3 : substLin (revSlotK [fO, sO, tO']) body3 =
        appLinArgs actFn [fL, sL, tl, fR, sR, tr, fO, sO, tO', K] := by
      simp only [body3, substLin_appLinArgs, List.map_cons, List.map_nil, substLin_zero hact_l,
        substLin_zero hfL.1, substLin_zero hfL.2.2.1, substLin_zero htl_l,
        substLin_zero hfR.1, substLin_zero hfR.2.2.1, substLin_zero htr_l, substLin_zero hK_l]
      have hfO2 : substLin (revSlotK [fO, sO, tO']) (.var 2) = fO := by simp [substLin, revSlotK]
      have hfO1 : substLin (revSlotK [fO, sO, tO']) (.var 1) = sO := by simp [substLin, revSlotK]
      have hfO0 : substLin (revSlotK [fO, sO, tO']) (.var 0) = tO' := by simp [substLin, revSlotK]
      rw [hfO2, hfO1, hfO0]
    rw [hsub3] at h1
    exact h1
  exact ⟨fL, sL, tl, fR, sR, tr, fO, sO, tO', hfL, hfR, hfO,
    (((hred0.trans hstep1).trans hred1).trans hstep2).trans ((hred2.trans hstep3).trans hred3)⟩

/-! ## Section 3: Configuration Dispatch, Iteration, & Direct Word Extraction -/

/-- Pure single-step transition semantics `evalConfigStep trans st` on a 3-stack configuration. -/
def evalConfigStep {Q : Nat} (trans : Nat → BinaryMachine.Symbol → ConfigAction Q)
    (st : ConfigState) : ConfigState :=
  let ⟨q, _, h, _, _⟩ := st
  evalConfigAction h (trans q h) st

private theorem evalConfigAction_fst_lt {Q : Nat} (s : BinaryMachine.Symbol)
    (act : ConfigAction Q) (st : ConfigState) :
    (evalConfigAction s act st).1 < max 1 Q := by
  rcases st with ⟨q, L, h, R, Out⟩
  cases act with
  | write _ _ hq' => exact hq'
  | moveLeft _ hq' => cases L <;> exact hq'
  | moveRight _ hq' => cases R <;> exact hq'
  | pushInput _ _ hq' => cases L <;> exact hq'
  | sweep _ _ hq' => cases R <;> exact hq'
  | clearLeft _ hq' => cases L <;> exact hq'
  | revOut _ hq' => cases Out <;> exact hq'

/-- Pure output bit-word extraction `extractConfigBits st`, concatenating `some b` bits across
`(L, R, Out)`. -/
def extractConfigBits (st : ConfigState) : Word :=
  st.2.1.filterMap id ++ st.2.2.2.1.filterMap id ++ st.2.2.2.2.filterMap id

private theorem tyShift_natDLAL : tyShift (NatDLAL 1) = NatDLAL 1 := by
  simp [NatDLAL, tyShift, renTy, liftTyRen]

private theorem tyShift_wordDLAL : tyShift WordDLAL = WordDLAL := by
  simp [WordDLAL, tyShift, renTy, liftTyRen]

private theorem substTy_wordDLAL (σ : Nat → DLALType) :
    substTy σ WordDLAL = WordDLAL := by
  simp [WordDLAL, substTy, liftTySubst]

private theorem impScoped_tyRenameTerm_all :
    (∀ t ξ k, impScoped k (tyRenameTerm ξ t) = impScoped k t) ∧
    (∀ as ξ k, impScopedArgs k (tyRenameTermArgs ξ as) = impScopedArgs k as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _; rfl
  · intro _ _ ih ξ k; simp [tyRenameTerm, impScoped, ih]
  · intro _ _ ihf iha ξ k; simp [tyRenameTerm, impScoped, ihf, iha]
  · intro _ _ ih ξ k; simp [tyRenameTerm, impScoped, ih]
  · intro _ s _ ihf iha ξ k
    cases s <;> simp [tyRenameTerm, impScoped, ihf, iha]
  · intro _ _ ihas ihb ξ k; simp [tyRenameTerm, impScoped, ihas, ihb]
  · intro _ ih ξ k; simp [tyRenameTerm, impScoped, ih]
  · intro _ _ ih ξ k; simp [tyRenameTerm, impScoped, ih]
  · intro _ _; rfl
  · intro _ _ ihas ξ k; simp [tyRenameTermArgs, impScopedArgs, ihas]
  · intro _ _ ihu ihas ξ k; simp [tyRenameTermArgs, impScopedArgs, ihu, ihas]

private theorem substLin_appChainDLAL (u f : DLALTerm) (hf : linScoped 0 f = true) (b : DLALTerm) :
    ∀ n : Nat, substLin0 u (appChainDLAL f n b) = appChainDLAL f n (substLin0 u b)
  | 0 => rfl
  | n + 1 => by
      simp only [appChainDLAL]
      change DLALTerm.appLin (substLin0 u f) (substLin0 u (appChainDLAL f n b)) =
        .appLin f (appChainDLAL f n (substLin0 u b))
      rw [substLin0_closed hf, substLin_appChainDLAL u f hf b n]

private theorem pushCellDLAL_appChain_representsStack (A : DLALType) {P : DLALTerm → Prop}
    {g : DLALTerm} (hg_l : linScoped 0 g = true) (hg_i : impScoped 0 g = true) (hg_P : P g) :
    ∀ pad : Nat,
      RepresentsStackDLAL P (List.replicate pad none)
        (appChainDLAL (.appLin (.appLin (pushCellDLAL A) g) (symValDLAL none)) pad (idDLAL A))
  | 0 => representsStackDLAL_nil P A
  | k + 1 => by
      rw [List.replicate_succ]
      exact pushCellDLAL_representsStack_cons A hg_l hg_i hg_P
        (closed_scoped (symValDLAL_hasType none)).1
        (closed_scoped (symValDLAL_hasType none)).2 (.refl _)
        (pushCellDLAL_appChain_representsStack A hg_l hg_i hg_P k)

/-- Closed `DLAL` two-stage transition dispatcher
`dispatchTransDLAL Q A B trans : FinDLAL (max 1 Q) ⊸ SymDLAL ⊸ ActionFnTyDLAL Q A B`,
selecting `applyConfigActionDLAL Q A B s (trans q s)`. -/
def dispatchTransDLAL (Q : Nat) (A B : DLALType)
    (trans : Nat → BinaryMachine.Symbol → ConfigAction Q) : DLALTerm :=
  finCaseClosedDLAL Q (.lolli symDLALTy (ActionFnTyDLAL Q A B))
    (fun q => finCaseClosedDLAL 3 (ActionFnTyDLAL Q A B)
      (fun i => applyConfigActionDLAL Q A B (natToSymDLAL i) (trans q (natToSymDLAL i))))

/-- `dispatchTransDLAL Q A B trans` has closed linear type
`FinDLAL (max 1 Q) ⊸ SymDLAL ⊸ ActionFnTyDLAL Q A B`. -/
theorem dispatchTransDLAL_hasType (Q : Nat) (A B : DLALType)
    (trans : Nat → BinaryMachine.Symbol → ConfigAction Q) :
    HasDLALType [] [] (dispatchTransDLAL Q A B trans)
      (.lolli (finDLALTy (max 1 Q)) (.lolli symDLALTy (ActionFnTyDLAL Q A B))) :=
  finCaseClosedDLAL_hasType Q (.lolli symDLALTy (ActionFnTyDLAL Q A B)) _ fun q _ =>
    finCaseClosedDLAL_hasType 3 (ActionFnTyDLAL Q A B) _ fun i _ =>
      applyConfigActionDLAL_hasType Q A B (natToSymDLAL i) (trans q (natToSymDLAL i))

private theorem tySubstTerm_dispatchTransDLAL (σ : Nat → DLALType) (Q : Nat) (A B : DLALType)
    (trans : Nat → BinaryMachine.Symbol → ConfigAction Q) :
    tySubstTerm σ (dispatchTransDLAL Q A B trans) =
      dispatchTransDLAL Q (substTy σ A) (substTy σ B) trans := by
  simp only [dispatchTransDLAL, tySubstTerm_finCaseClosedDLAL, substTy, substTy_symDLALTy,
    substTy_actionFnTyDLAL, tySubstTerm_applyConfigActionDLAL]

private theorem dispatchTransDLAL_spec (Q : Nat) (A B : DLALType)
    (trans : Nat → BinaryMachine.Symbol → ConfigAction Q) {q : Nat} (hq : q < max 1 Q)
    (s : BinaryMachine.Symbol) {qTerm sTerm : DLALTerm}
    (hq_red : DLALSteps qTerm (finValDLAL Q q)) (hs_red : DLALSteps sTerm (symValDLAL s)) :
    DLALSteps (.appLin (.appLin (dispatchTransDLAL Q A B trans) qTerm) sTerm)
      (applyConfigActionDLAL Q A B s (trans q s)) := by
  have hbr_sc : ∀ q' < max 1 Q, linScoped 0 (finCaseClosedDLAL 3 (ActionFnTyDLAL Q A B)
      (fun i => applyConfigActionDLAL Q A B (natToSymDLAL i)
        (trans q' (natToSymDLAL i)))) = true := by
    intro q' _
    exact (closed_scoped (finCaseClosedDLAL_hasType 3 (ActionFnTyDLAL Q A B) _ fun i _ =>
      applyConfigActionDLAL_hasType Q A B (natToSymDLAL i) (trans q' (natToSymDLAL i)))).1
  have h1 : DLALSteps (.appLin (.appLin (dispatchTransDLAL Q A B trans) qTerm) sTerm)
      (.appLin (finCaseClosedDLAL 3 (ActionFnTyDLAL Q A B)
        (fun i => applyConfigActionDLAL Q A B (natToSymDLAL i)
          (trans q (natToSymDLAL i)))) sTerm) :=
    dlalSteps_appLinL ((dlalSteps_appLinR hq_red).trans
      (finCaseClosedDLAL_red Q q (.lolli symDLALTy (ActionFnTyDLAL Q A B)) _ hq hbr_sc))
  have hact_sc : ∀ i < max 1 3, linScoped 0 (applyConfigActionDLAL Q A B (natToSymDLAL i)
      (trans q (natToSymDLAL i))) = true := by
    intro i _
    exact (closed_scoped
      (applyConfigActionDLAL_hasType Q A B (natToSymDLAL i) (trans q (natToSymDLAL i)))).1
  have h2 : DLALSteps (.appLin (finCaseClosedDLAL 3 (ActionFnTyDLAL Q A B)
        (fun i => applyConfigActionDLAL Q A B (natToSymDLAL i)
          (trans q (natToSymDLAL i)))) sTerm)
      (applyConfigActionDLAL Q A B (natToSymDLAL (symToNatDLAL s))
        (trans q (natToSymDLAL (symToNatDLAL s)))) :=
    (dlalSteps_appLinR hs_red).trans
      (finCaseClosedDLAL_red 3 (symToNatDLAL s) (ActionFnTyDLAL Q A B) _
        (by simpa using symToNatDLAL_lt s) hact_sc)
  rw [natToSymDLAL_symToNatDLAL] at h2
  exact h1.trans h2

/-- Semantic correctness invariant `RepresentsConfigDLAL Q st cfg`: `cfg` is scoped at depth `0`,
control state satisfies `st.1 < max 1 Q`, and instantiating `cfg` at any `(A, B)`, scoped step
combinator `g` satisfying `P`, and `§(ContDLAL Q A B)` box `kBox →* .para [] kBody` collapses
to `.para [] r` satisfying `Res r` whenever `kBody` maps valid `(L, R, Out, head, q)` components
into `Res`. -/
def RepresentsConfigDLAL (Q : Nat) (st : ConfigState) (cfg : DLALTerm) : Prop :=
  st.1 < max 1 Q ∧
  linScoped 0 cfg = true ∧ impScoped 0 cfg = true ∧
  ∀ (A B : DLALType) (P : DLALTerm → Prop) (Res : DLALTerm → Prop)
    {g kBox kBody : DLALTerm},
    linScoped 0 g = true → impScoped 0 g = true → P g →
    DLALSteps kBox (.para [] kBody) →
    linScoped 0 kBody = true → impScoped 0 kBody = true →
    (∀ tL tR tO tH tQ,
      RepresentsStackDLAL P st.2.1 tL →
      RepresentsStackDLAL P st.2.2.2.1 tR →
      RepresentsStackDLAL P st.2.2.2.2 tO →
      linScoped 0 tH = true → impScoped 0 tH = true → DLALSteps tH (symValDLAL st.2.2.1) →
      linScoped 0 tQ = true → impScoped 0 tQ = true → DLALSteps tQ (finValDLAL Q st.1) →
      ∃ v, DLALSteps (appLinArgs kBody [tL, tR, tO, tH, tQ]) v ∧ Res v) →
    ∃ r, DLALSteps (.appLin (.appImp (.tApp (.tApp cfg A) B) none g) kBox) (.para [] r) ∧
      Res r

/-- Backward closure of `RepresentsConfigDLAL` along `DLALSteps`. -/
theorem representsConfigDLAL_back {Q : Nat} {st : ConfigState} {cfg cfg' : DLALTerm}
    (hl : linScoped 0 cfg = true) (hi : impScoped 0 cfg = true)
    (hr : DLALSteps cfg cfg') (h : RepresentsConfigDLAL Q st cfg') :
    RepresentsConfigDLAL Q st cfg := by
  refine ⟨h.1, hl, hi, fun A B P Res {g kBox kBody} hg_l hg_i hP hkBox hk_l hk_i hk => ?_⟩
  obtain ⟨r, hr', hRes⟩ := h.2.2.2 A B P Res hg_l hg_i hP hkBox hk_l hk_i hk
  exact ⟨r, (dlalSteps_appLinL (dlalSteps_appImpL (dlalSteps_tApp (dlalSteps_tApp hr)))).trans hr',
    hRes⟩

/-- Modal depth-`d` representation of a 3-stack configuration state `st`. -/
abbrev RepresentsConfigParaDLAL (d Q : Nat) (st : ConfigState) (t : DLALTerm) : Prop :=
  ParaVal d (RepresentsConfigDLAL Q st) t

/-- Semantic invariant for depth-`0` configuration endomorphisms `fn : ConfigDLAL Q ⊸ ConfigDLAL Q`
realizing a pure transition `step : ConfigState → ConfigState`. -/
def ConfigFnSemDLAL (Q : Nat) (step : ConfigState → ConfigState) (fn : DLALTerm) : Prop :=
  linScoped 0 fn = true ∧ impScoped 0 fn = true ∧
  ∀ st cfg, RepresentsConfigDLAL Q st cfg →
    RepresentsConfigDLAL Q (step st) (.appLin fn cfg)

/-- Modal depth-`d` semantic invariant `ParaVal d (ConfigFnSemDLAL Q step) t`. -/
abbrev ConfigFnParaSemDLAL (d Q : Nat) (step : ConfigState → ConfigState) (t : DLALTerm) : Prop :=
  ParaVal d (ConfigFnSemDLAL Q step) t

/-- Continuation transformer body `mkContBodyDLAL Q A B trans` inside `configTransDLAL`,
receiving an outer continuation `K : ContDLAL Q A B` at linear index `0` and producing
`ContDLAL Q (TapeAccDLAL A) B`. -/
def mkContBodyDLAL (Q : Nat) (A B : DLALType)
    (trans : Nat → BinaryMachine.Symbol → ConfigAction Q) : DLALTerm :=
  let T := DLALType.lolli (TapeAccDLAL A) (TapeAccDLAL A)
  wrapLinLams [T, T, T, symDLALTy, finDLALTy (max 1 Q)]
    (appLinArgs (unpop3DLAL Q A B)
      [.var 4, .var 3, .var 2,
       .appLin (.appLin (dispatchTransDLAL Q A B trans) (.var 0)) (.var 1),
       .var 5])

private theorem tySubstTerm_mkContBodyDLAL (σ : Nat → DLALType) (Q : Nat) (A B : DLALType)
    (trans : Nat → BinaryMachine.Symbol → ConfigAction Q) :
    tySubstTerm σ (mkContBodyDLAL Q A B trans) =
      mkContBodyDLAL Q (substTy σ A) (substTy σ B) trans := by
  simp only [mkContBodyDLAL, tySubstTerm_wrapLinLams, tySubstTerm_appLinArgs,
    tySubstTerm_unpop3DLAL, tySubstTerm_dispatchTransDLAL, tySubstTerm,
    List.map_cons, List.map_nil, substTy_tapeAccDLAL, substTy_symDLALTy,
    substTy_finDLALTy, substTy]

private theorem mkContBodyDLAL_hasType (Q : Nat) (A B : DLALType)
    (trans : Nat → BinaryMachine.Symbol → ConfigAction Q) :
    HasDLALType [] [some (ContDLAL Q A B)] (mkContBodyDLAL Q A B trans)
      (ContDLAL Q (TapeAccDLAL A) B) := by
  let T := DLALType.lolli (TapeAccDLAL A) (TapeAccDLAL A)
  let Δ₆ : LinCtx := [some (finDLALTy (max 1 Q)), some symDLALTy, some T, some T, some T,
    some (ContDLAL Q A B)]
  have hlen : Δ₆.length = 6 := rfl
  refine .lamLin (.lamLin (.lamLin (.lamLin (.lamLin ?_))))
  change HasDLALType [] Δ₆ _ B
  have hv := fun i (hi : i < 6) =>
    hasDLALType_mask_var ([] : ImpCtx) Δ₆ (· == i) i
      (match i with
      | 0 => finDLALTy (max 1 Q) | 1 => symDLALTy
      | 2 | 3 | 4 => T | _ => ContDLAL Q A B)
      (by rcases i with _ | _ | _ | _ | _ | _ | n <;> first | rfl | omega)
      (by simp)
  have hsp : ∀ (m₁ m₂ : Nat → Bool) {u v : DLALTerm} {X Y : DLALType},
      (∀ i < 6, m₁ i = true → m₂ i = false) →
      HasDLALType [] (maskLinCtx Δ₆ m₁) u (.lolli X Y) →
      HasDLALType [] (maskLinCtx Δ₆ m₂) v X →
      HasDLALType [] (maskLinCtx Δ₆ (fun i => m₁ i || m₂ i)) (.appLin u v) Y :=
    fun m₁ m₂ _ _ _ _ hd hu hv' =>
      .appLin (ctxSplit_mask_len Δ₆ 6 hlen m₁ m₂ (fun i => m₁ i || m₂ i) hd (fun _ _ => rfl)) hu hv'
  have hu0 : HasDLALType [] (maskLinCtx Δ₆ (fun _ => false)) (unpop3DLAL Q A B)
      (lolliArrows [T, T, T, ActionFnTyDLAL Q A B, ContDLAL Q A B] B) :=
    hasDLALType_mask_closed (unpop3DLAL_hasType Q A B)
  have hdisp : HasDLALType [] (maskLinCtx Δ₆ (fun _ => false)) (dispatchTransDLAL Q A B trans)
      (.lolli (finDLALTy (max 1 Q)) (.lolli symDLALTy (ActionFnTyDLAL Q A B))) :=
    hasDLALType_mask_closed (dispatchTransDLAL_hasType Q A B trans)
  have ha0 : HasDLALType [] (maskLinCtx Δ₆ (fun i => false || i == 0))
      (.appLin (dispatchTransDLAL Q A B trans) (.var 0))
      (.lolli symDLALTy (ActionFnTyDLAL Q A B)) :=
    hsp _ _ (by decide) hdisp (hv 0 (by decide))
  have ha01 := hsp _ _ (by decide) ha0 (hv 1 (by decide))
  have hu1 := hsp _ _ (by decide) hu0 (hv 4 (by decide))
  have hu2 := hsp _ _ (by decide) hu1 (hv 3 (by decide))
  have hu3 := hsp _ _ (by decide) hu2 (hv 2 (by decide))
  have hu4 := hsp _ _ (by decide) hu3 ha01
  have hu5 := hsp _ _ (by decide) hu4 (hv 5 (by decide))
  have hw := hasDLALType_weakenLin.1 hu5
    (linWeaken_mask_mono_len Δ₆ 6 hlen _ (fun _ => true) (fun _ _ _ => rfl))
  rwa [maskLinCtx_allTrue] at hw

/-- Closed `DLAL` single-step configuration transformer
`configTransDLAL Q trans : ConfigDLAL Q ⊸ ConfigDLAL Q` applying `trans q s` cell-conserving
to any 3-stack configuration. -/
def configTransDLAL (Q : Nat) (trans : Nat → BinaryMachine.Symbol → ConfigAction Q) : DLALTerm :=
  let A := DLALType.tvar 1
  let B := DLALType.tvar 0
  .lamLin (ConfigDLAL Q) (.tLam (.tLam
    (.lamImp (StepFnTyDLAL A) (.lamLin (.para (ContDLAL Q A B))
      (.appLin
        (.appImp (.tApp (.tApp (.var 1) (TapeAccDLAL A)) B) (some 0)
          (.appLin (liftStepDLAL A) (.var 0)))
        (.para [.inr (.var 0)] (mkContBodyDLAL Q A B trans)))))))

/-- `configTransDLAL Q trans` has closed linear type `ConfigDLAL Q ⊸ ConfigDLAL Q`. -/
theorem configTransDLAL_hasType (Q : Nat) (trans : Nat → BinaryMachine.Symbol → ConfigAction Q) :
    HasDLALType [] [] (configTransDLAL Q trans) (.lolli (ConfigDLAL Q) (ConfigDLAL Q)) := by
  let A := DLALType.tvar 1
  let B := DLALType.tvar 0
  refine .lamLin (.tLam (.tLam ?_))
  have hctx : [some (ConfigDLAL Q)].map (Option.map tyShift) = [some (ConfigDLAL Q)] := by
    simp [tyShift, substTy_configDLAL, renTy_eq_substTy]
  rw [hctx, hctx]
  refine .lamImp (.lamLin ?_)
  have hcfg : HasDLALType [StepFnTyDLAL A] [none, some (ConfigDLAL Q)]
      (.tApp (.tApp (.var 1) (TapeAccDLAL A)) B)
      (.imp (StepFnTyDLAL (TapeAccDLAL A)) (.lolli (.para (ContDLAL Q (TapeAccDLAL A) B))
        (.para B))) := by
    have hv1 : HasDLALType [StepFnTyDLAL A] [none, some (ConfigDLAL Q)] (.var 1) (ConfigDLAL Q) :=
      .var rfl
    have hta := HasDLALType.tApp hv1 (B := TapeAccDLAL A)
    have hty1 : substTyTop (TapeAccDLAL A) (.forallTy (.imp (StepFnTyDLAL (.tvar 1))
          (.lolli (.para (ContDLAL Q (.tvar 1) (.tvar 0))) (.para (.tvar 0))))) =
        .forallTy (.imp (StepFnTyDLAL (tyShift (TapeAccDLAL A)))
          (.lolli (.para (ContDLAL Q (tyShift (TapeAccDLAL A)) (.tvar 0))) (.para (.tvar 0)))) := by
      simp only [substTyTop, substTy, liftTySubst, substTy_stepFnTyDLAL, substTy_contDLAL]
    rw [hty1] at hta
    have htb := HasDLALType.tApp hta (B := B)
    have hsh : substTy (fun | 0 => B | k + 1 => .tvar k) (tyShift (TapeAccDLAL A)) =
        TapeAccDLAL A :=
      substTy_substTop_tyShift _ (fun _ => rfl) _
    have hty2 : substTyTop B (.imp (StepFnTyDLAL (tyShift (TapeAccDLAL A)))
          (.lolli (.para (ContDLAL Q (tyShift (TapeAccDLAL A)) (.tvar 0))) (.para (.tvar 0)))) =
        .imp (StepFnTyDLAL (TapeAccDLAL A))
          (.lolli (.para (ContDLAL Q (TapeAccDLAL A) B)) (.para B)) := by
      change DLALType.imp (substTy (fun | 0 => B | k + 1 => .tvar k)
          (StepFnTyDLAL (tyShift (TapeAccDLAL A))))
        (.lolli (.para (substTy (fun | 0 => B | k + 1 => .tvar k)
            (ContDLAL Q (tyShift (TapeAccDLAL A)) (.tvar 0))))
          (.para (substTy (fun | 0 => B | k + 1 => .tvar k) (.tvar 0)))) = _
      rw [substTy_stepFnTyDLAL, substTy_contDLAL, hsh]
      rfl
    rwa [hty2] at htb
  have hlift : HasDLALType [] [some (StepFnTyDLAL A)] (.appLin (liftStepDLAL A) (.var 0))
      (StepFnTyDLAL (TapeAccDLAL A)) :=
    .appLin (.cons (.right _) .nil)
      (HasDLALType.weaken_empty (liftStepDLAL_hasType A)) (.var rfl)
  have himp : HasDLALType [StepFnTyDLAL A] [none, some (ConfigDLAL Q)]
      (.appImp (.tApp (.tApp (.var 1) (TapeAccDLAL A)) B) (some 0)
        (.appLin (liftStepDLAL A) (.var 0)))
      (.lolli (.para (ContDLAL Q (TapeAccDLAL A) B)) (.para B)) :=
    .appImp hcfg (.cap rfl hlift)
  have hpara : HasDLALType [StepFnTyDLAL A] [some (.para (ContDLAL Q A B)), none]
      (.para [.inr (.var 0)] (mkContBodyDLAL Q A B trans))
      (.para (ContDLAL Q (TapeAccDLAL A) B)) :=
    .para (.consLin (.cons (.left _) (.cons .none .nil)) (.var rfl) .nil)
      (mkContBodyDLAL_hasType Q A B trans)
  exact .appLin (.cons (.right _) (.cons (.left _) .nil)) himp hpara

/-- Semantic preservation of `configTransDLAL Q trans`: preserves `RepresentsConfigDLAL Q` while
stepping `st ↦ evalConfigStep trans st`. -/
theorem configTransDLAL_spec {Q : Nat} (trans : Nat → BinaryMachine.Symbol → ConfigAction Q)
    {st : ConfigState} {cfg : DLALTerm} (hcfg : RepresentsConfigDLAL Q st cfg) :
    RepresentsConfigDLAL Q (evalConfigStep trans st)
      (.appLin (configTransDLAL Q trans) cfg) := by
  have hct_sc := closed_scoped (configTransDLAL_hasType Q trans)
  have hcfg_l := hcfg.2.1
  have hcfg_i := hcfg.2.2.1
  have hfst : (evalConfigStep trans st).1 < max 1 Q := by
    dsimp only [evalConfigStep]
    exact evalConfigAction_fst_lt st.2.2.1 (trans st.1 st.2.2.1) st
  refine ⟨hfst, by simp [linScoped, hct_sc.1, hcfg_l], by simp [impScoped, hct_sc.2, hcfg_i],
    fun A B P Res {g kBox kBody} hg_l hg_i hP hkBox hk_l hk_i hk => ?_⟩
  let σ1 : Nat → DLALType := liftTySubst (fun | 0 => A | n + 1 => .tvar n)
  let σ2 : Nat → DLALType := fun | 0 => B | n + 1 => .tvar n
  have hsh_i : impScoped 0 (tyShiftTerm (tyShiftTerm cfg)) = true := by
    simpa [tyShiftTerm, impScoped_tyRenameTerm_all.1] using hcfg_i
  let rhs1 := DLALTerm.tLam (.tLam (.lamImp (StepFnTyDLAL (.tvar 1))
    (.lamLin (.para (ContDLAL Q (.tvar 1) (.tvar 0)))
      (.appLin
        (.appImp (.tApp (.tApp (tyShiftTerm (tyShiftTerm cfg)) (TapeAccDLAL (.tvar 1))) (.tvar 0))
          (some 0) (.appLin (liftStepDLAL (.tvar 1)) (.var 0)))
        (.para [.inr (.var 0)] (mkContBodyDLAL Q (.tvar 1) (.tvar 0) trans))))))
  have hb1 : DLALSteps (.appLin (configTransDLAL Q trans) cfg) rhs1 := by
    have hsh_l : linScoped 0 (tyShiftTerm (tyShiftTerm cfg)) = true := by
      simpa [tyShiftTerm] using
        linScoped_tyRenameTerm.1 _ 0 Nat.succ (linScoped_tyRenameTerm.1 _ 0 Nat.succ hcfg_l)
    have hsub1 : substLin0 cfg (.tLam (.tLam (.lamImp (StepFnTyDLAL (.tvar 1))
        (.lamLin (.para (ContDLAL Q (.tvar 1) (.tvar 0)))
          (.appLin
            (.appImp (.tApp (.tApp (.var 1) (TapeAccDLAL (.tvar 1))) (.tvar 0))
              (some 0) (.appLin (liftStepDLAL (.tvar 1)) (.var 0)))
            (.para [.inr (.var 0)] (mkContBodyDLAL Q (.tvar 1) (.tvar 0) trans))))))) =
        rhs1 := by
      simp only [substLin0, substLin, liftLinSubst, shiftImpInLinSubst, substLinArgs,
        Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, renLin_zero hsh_l, renImp_zero hsh_i]
      rfl
    exact hsub1 ▸ .single (.step0 .betaLin)
  let rhs2 := DLALTerm.tLam (.lamImp (StepFnTyDLAL (tyShift A))
    (.lamLin (.para (ContDLAL Q (tyShift A) (.tvar 0)))
      (.appLin
        (.appImp (.tApp (.tApp (tyShiftTerm cfg) (TapeAccDLAL (tyShift A))) (.tvar 0))
          (some 0) (.appLin (liftStepDLAL (tyShift A)) (.var 0)))
        (.para [.inr (.var 0)] (mkContBodyDLAL Q (tyShift A) (.tvar 0) trans)))))
  have hb2 : DLALSteps (.tApp (.appLin (configTransDLAL Q trans) cfg) A) rhs2 := by
    have hstep := dlalSteps_tApp hb1 (B := A)
    have hsh2 : ∀ (σ : Nat → DLALType), (∀ k, σ (k + 1) = .tvar k) →
        tySubstTerm (liftTySubst σ) (tyShiftTerm (tyShiftTerm cfg)) = tyShiftTerm cfg := by
      intro σ hS
      have hc : tySubstTerm (liftTySubst σ) (tyShiftTerm (tyShiftTerm cfg)) =
          tySubstTerm (liftTySubst (fun | 0 => σ 0 | k + 1 => .tvar k))
            (tyShiftTerm (tyShiftTerm cfg)) :=
        tySubstTerm_congr_all.1 _ _ _ fun x => by
          cases x with
          | zero => rfl
          | succ k =>
              cases k with
              | zero => rfl
              | succ m => dsimp [liftTySubst]; simp [hS m]
      exact hc.trans (tySubstTerm_lift1_doubleShift (σ 0) cfg)
    have hsub2 : tySubstTermTop A (.tLam (.lamImp (StepFnTyDLAL (.tvar 1))
        (.lamLin (.para (ContDLAL Q (.tvar 1) (.tvar 0)))
          (.appLin
            (.appImp (.tApp (.tApp (tyShiftTerm (tyShiftTerm cfg)) (TapeAccDLAL (.tvar 1))) (.tvar 0))
              (some 0) (.appLin (liftStepDLAL (.tvar 1)) (.var 0)))
            (.para [.inr (.var 0)] (mkContBodyDLAL Q (.tvar 1) (.tvar 0) trans)))))) = rhs2 := by
      dsimp only [tySubstTermTop, rhs2]
      simp only [tySubstTerm, tySubstTermArgs, substTy, substTy_stepFnTyDLAL, substTy_contDLAL,
        substTy_tapeAccDLAL, tySubstTerm_liftStepDLAL, tySubstTerm_mkContBodyDLAL]
      rw [hsh2 _ (fun _ => rfl)]
      rfl
    exact hstep.trans (hsub2 ▸ .single (.step0 .betaForall))
  let rhs3 := DLALTerm.lamImp (StepFnTyDLAL A) (.lamLin (.para (ContDLAL Q A B))
    (.appLin
      (.appImp (.tApp (.tApp cfg (TapeAccDLAL A)) B) (some 0)
        (.appLin (liftStepDLAL A) (.var 0)))
      (.para [.inr (.var 0)] (mkContBodyDLAL Q A B trans))))
  have hb3 : DLALSteps (.tApp (.tApp (.appLin (configTransDLAL Q trans) cfg) A) B) rhs3 := by
    have hstep := dlalSteps_tApp hb2 (B := B)
    have hshCfg : tySubstTermTop B (tyShiftTerm cfg) = cfg :=
      tySubstTermTop_tyShiftTerm_all.1 cfg B
    have hshA : ∀ (σ : Nat → DLALType), (∀ k, σ (k + 1) = .tvar k) →
        substTy σ (tyShift A) = A :=
      fun σ hS => substTy_substTop_tyShift σ hS A
    have hsub3 : tySubstTermTop B (.lamImp (StepFnTyDLAL (tyShift A))
        (.lamLin (.para (ContDLAL Q (tyShift A) (.tvar 0)))
          (.appLin
            (.appImp (.tApp (.tApp (tyShiftTerm cfg) (TapeAccDLAL (tyShift A))) (.tvar 0))
              (some 0) (.appLin (liftStepDLAL (tyShift A)) (.var 0)))
            (.para [.inr (.var 0)] (mkContBodyDLAL Q (tyShift A) (.tvar 0) trans))))) = rhs3 := by
      dsimp only [tySubstTermTop, rhs3]
      simp only [tySubstTerm, tySubstTermArgs, substTy, substTy_stepFnTyDLAL, substTy_contDLAL,
        substTy_tapeAccDLAL, tySubstTerm_liftStepDLAL, tySubstTerm_mkContBodyDLAL]
      rw [hshA _ (fun _ => rfl)]
      change DLALTerm.lamImp (StepFnTyDLAL A) (.lamLin (.para (ContDLAL Q A B))
        (.appLin
          (.appImp (.tApp (.tApp (tySubstTermTop B (tyShiftTerm cfg)) (TapeAccDLAL A)) B)
            (some 0) (.appLin (liftStepDLAL A) (.var 0)))
          (.para [.inr (.var 0)] (mkContBodyDLAL Q A B trans)))) = _
      rw [hshCfg]
    exact hstep.trans (hsub3 ▸ .single (.step0 .betaForall))
  let rhs4 := DLALTerm.lamLin (.para (ContDLAL Q A B))
    (.appLin
      (.appImp (.tApp (.tApp cfg (TapeAccDLAL A)) B) none (.appLin (liftStepDLAL A) g))
      (.para [.inr (.var 0)] (mkContBodyDLAL Q A B trans)))
  have hb4 : DLALSteps (.appImp (.tApp (.tApp (.appLin (configTransDLAL Q trans) cfg) A) B) none g)
      rhs4 := by
    have hstep := dlalSteps_appImpL hb3 (s := none) (a := g)
    have hlift_l := (closed_scoped (liftStepDLAL_hasType A)).1
    have hmk_i : impScoped 0 (mkContBodyDLAL Q A B trans) = true :=
      (hasDLALType_scoped.1 (mkContBodyDLAL_hasType Q A B trans)).2
    have hpar_i : impScoped 0 (.para [.inr (.var 0)] (mkContBodyDLAL Q A B trans)) = true := by
      simp [impScoped, impScopedArgs, hmk_i]
    have hsub4 : substImp0 none g (.lamLin (.para (ContDLAL Q A B))
        (.appLin
          (.appImp (.tApp (.tApp cfg (TapeAccDLAL A)) B) (some 0)
            (.appLin (liftStepDLAL A) (.var 0)))
          (.para [.inr (.var 0)] (mkContBodyDLAL Q A B trans)))) = rhs4 := by
      change DLALTerm.lamLin (.para (ContDLAL Q A B))
        (.appLin
          (substImp0 none g (.appImp (.tApp (.tApp cfg (TapeAccDLAL A)) B) (some 0)
            (.appLin (liftStepDLAL A) (.var 0))))
          (substImp0 none g (.para [.inr (.var 0)] (mkContBodyDLAL Q A B trans)))) = rhs4
      rw [substImp0_closed hpar_i]
      simp only [rhs4, substImp0, substImp, ↓reduceIte, substImp_zero_all.1 _ 0 none g hcfg_i,
        substLin0, substLin, substLin_zero hlift_l]
    exact hstep.trans (hsub4 ▸ .single (.step0 .betaImp))
  let rhs5 := DLALTerm.appLin
    (.appImp (.tApp (.tApp cfg (TapeAccDLAL A)) B) none (.appLin (liftStepDLAL A) g))
    (.para [.inr kBox] (mkContBodyDLAL Q A B trans))
  have hb5 : DLALSteps
      (.appLin (.appImp (.tApp (.tApp (.appLin (configTransDLAL Q trans) cfg) A) B) none g) kBox)
      rhs5 := by
    have hstep := dlalSteps_appLinL hb4 (a := kBox)
    have hsub5 : substLin0 kBox (.appLin
        (.appImp (.tApp (.tApp cfg (TapeAccDLAL A)) B) none (.appLin (liftStepDLAL A) g))
        (.para [.inr (.var 0)] (mkContBodyDLAL Q A B trans))) = rhs5 := by
      simp only [rhs5, substLin0, substLin, substLinArgs, substLin_zero hcfg_l]
    exact hstep.trans (hsub5 ▸ .single (.step0 .betaLin))
  -- Apply `hcfg` at `(TapeAccDLAL A, B)` with continuation `.para [.inr kBox] (mkContBodyDLAL ...)`.
  let P' : DLALTerm → Prop :=
    fun u => ∃ g₀, P g₀ ∧ linScoped 0 g₀ = true ∧ impScoped 0 g₀ = true ∧
      u = .appLin (liftStepDLAL A) g₀
  let Res' : DLALTerm → Prop := fun u => ∃ v, DLALSteps u v ∧ Res v
  let g' := DLALTerm.appLin (liftStepDLAL A) g
  let kBox' := DLALTerm.para [.inr kBox] (mkContBodyDLAL Q A B trans)
  let kBody' := substLin0 kBody (mkContBodyDLAL Q A B trans)
  let T := DLALType.lolli (TapeAccDLAL A) (TapeAccDLAL A)
  let S5 := [T, T, T, symDLALTy, finDLALTy (max 1 Q)]
  have hu3_sc := closed_scoped (unpop3DLAL_hasType Q A B)
  have hdi_sc := closed_scoped (dispatchTransDLAL_hasType Q A B trans)
  have hkBody'_eq : kBody' = wrapLinLams S5
      (appLinArgs (unpop3DLAL Q A B)
        [.var 4, .var 3, .var 2,
         .appLin (.appLin (dispatchTransDLAL Q A B trans) (.var 0)) (.var 1),
         kBody]) := by
    dsimp only [kBody', substLin0, mkContBodyDLAL]
    simp only [substLin_wrapLinLamsK, substLin_appLinArgs, substLin_appLin_eq,
      List.map_cons, List.map_nil, substLin_zero hu3_sc.1, substLin_zero hdi_sc.1,
      List.length_cons, List.length_nil]
    have hvar5 : ∀ (σ : Nat → DLALTerm), σ 0 = kBody →
        substLin (liftLinSubst 5 σ) (.var 5) = kBody := fun σ h0 => by
      simp [substLin, liftLinSubst, h0, renLin_zero hk_l]
    have hvar4 : ∀ (σ : Nat → DLALTerm), substLin (liftLinSubst 5 σ) (.var 4) = .var 4 :=
      fun _ => rfl
    have hvar3 : ∀ (σ : Nat → DLALTerm), substLin (liftLinSubst 5 σ) (.var 3) = .var 3 :=
      fun _ => rfl
    have hvar2 : ∀ (σ : Nat → DLALTerm), substLin (liftLinSubst 5 σ) (.var 2) = .var 2 :=
      fun _ => rfl
    have hvar1 : ∀ (σ : Nat → DLALTerm), substLin (liftLinSubst 5 σ) (.var 1) = .var 1 :=
      fun _ => rfl
    have hvar0 : ∀ (σ : Nat → DLALTerm), substLin (liftLinSubst 5 σ) (.var 0) = .var 0 :=
      fun _ => rfl
    rw [hvar5 _ rfl, hvar4 _, hvar3 _, hvar2 _, hvar1 _, hvar0 _]
  have hg'_l : linScoped 0 g' = true := by
    simp [g', linScoped, (closed_scoped (liftStepDLAL_hasType A)).1, hg_l]
  have hg'_i : impScoped 0 g' = true := by
    simp [g', impScoped, (closed_scoped (liftStepDLAL_hasType A)).2, hg_i]
  have hP' : P' g' := ⟨g, hP, hg_l, hg_i, rfl⟩
  have hkBox' : DLALSteps kBox' (.para [] kBody') := by
    have h1 := dlalSteps_paraArg (pre := []) (post := []) (b := mkContBodyDLAL Q A B trans) hkBox
    have hm := DLALStep.step0 (Step0.betaParaPara [] [] kBody [] (mkContBodyDLAL Q A B trans))
    rw [List.nil_append, List.nil_append, List.length_nil, paraMergeLin_zero_zero] at hm
    exact h1.trans (.single hm)
  have hmk_sc := hasDLALType_scoped.1 (mkContBodyDLAL_hasType Q A B trans)
  have hk'_l : linScoped 0 kBody' = true :=
    linScoped_substLin.1 (mkContBodyDLAL Q A B trans) 1 0 (fun | 0 => kBody | n + 1 => .var n)
      (fun x hx => by
        cases x with
        | zero => exact hk_l
        | succ _ => omega)
      hmk_sc.1
  have hk'_i : impScoped 0 kBody' = true := by
    rw [hkBody'_eq, impScoped_wrapLinLams, impScoped_appLinArgs]
    simp [hu3_sc.2, hdi_sc.2, impScoped, hk_i]
  have hk' : ∀ tL tR tO tH tQ,
      RepresentsStackDLAL P' st.2.1 tL →
      RepresentsStackDLAL P' st.2.2.2.1 tR →
      RepresentsStackDLAL P' st.2.2.2.2 tO →
      linScoped 0 tH = true → impScoped 0 tH = true → DLALSteps tH (symValDLAL st.2.2.1) →
      linScoped 0 tQ = true → impScoped 0 tQ = true → DLALSteps tQ (finValDLAL Q st.1) →
      ∃ v, DLALSteps (appLinArgs kBody' [tL, tR, tO, tH, tQ]) v ∧ Res' v := by
    intro tL tR tO tH tQ htL htR htO htH_l htH_i htH_r htQ_l htQ_i htQ_r
    let actTerm := DLALTerm.appLin (.appLin (dispatchTransDLAL Q A B trans) tQ) tH
    have hact_l : linScoped 0 actTerm = true := by
      simp [actTerm, linScoped, hdi_sc.1, htQ_l, htH_l]
    have hred1 : DLALSteps (appLinArgs kBody' [tL, tR, tO, tH, tQ])
        (appLinArgs (unpop3DLAL Q A B) [tL, tR, tO, actTerm, kBody]) := by
      rw [hkBody'_eq]
      have h1 := appLinArgs_wrapLinLams_redK (As := S5) (args := [tL, tR, tO, tH, tQ])
        (appLinArgs (unpop3DLAL Q A B)
          [.var 4, .var 3, .var 2,
           .appLin (.appLin (dispatchTransDLAL Q A B trans) (.var 0)) (.var 1),
           kBody])
        rfl (by
          intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;>
            [exact htL.1; exact htR.1; exact htO.1; exact htH_l; exact htQ_l])
      have hsub : substLin (revSlotK [tL, tR, tO, tH, tQ])
          (appLinArgs (unpop3DLAL Q A B)
            [.var 4, .var 3, .var 2,
             .appLin (.appLin (dispatchTransDLAL Q A B trans) (.var 0)) (.var 1),
             kBody]) =
          appLinArgs (unpop3DLAL Q A B) [tL, tR, tO, actTerm, kBody] := by
        simp only [substLin_appLinArgs, List.map_cons, List.map_nil, substLin_zero hu3_sc.1,
          substLin_zero hdi_sc.1, substLin_zero hk_l, substLin, revSlotK]
        rfl
      rw [hsub] at h1
      exact h1
    obtain ⟨fL, sL, tl, fR, sR, tr, fO, sO, tO', hfL, hfR, hfO, hred2⟩ :=
      unpop3DLAL_spec Q A B htL htR htO hact_l hk_l
    have hred3 : DLALSteps (appLinArgs actTerm [fL, sL, tl, fR, sR, tr, fO, sO, tO', kBody])
        (appLinArgs (applyConfigActionDLAL Q A B st.2.2.1 (trans st.1 st.2.2.1))
          [fL, sL, tl, fR, sR, tr, fO, sO, tO', kBody]) :=
      dlalSteps_appLinArgsL
        (dispatchTransDLAL_spec Q A B trans hcfg.1 st.2.2.1 htQ_r htH_r) _
    obtain ⟨tL', tR', tO'', tH', htL', htR', htO', htH'_l, htH'_i, htH'_r, hred4⟩ :=
      applyConfigActionDLAL_spec A B hfL hfR hfO hk_l (q := st.1)
    have hres_q := evalConfigAction_fst_lt st.2.2.1 (trans st.1 st.2.2.1) st
    have hfq_sc := closed_scoped (finValDLAL_hasType Q
      (evalConfigAction st.2.2.1 (trans st.1 st.2.2.1) st).1)
    obtain ⟨v, hred5, hv_res⟩ := hk tL' tR' tO'' tH'
      (finValDLAL Q (evalConfigAction st.2.2.1 (trans st.1 st.2.2.1) st).1)
      htL' htR' htO' htH'_l htH'_i htH'_r hfq_sc.1 hfq_sc.2 (.refl _)
    exact ⟨appLinArgs (unpop3DLAL Q A B) [tL, tR, tO, actTerm, kBody], hred1,
      v, ((hred2.trans hred3).trans hred4).trans hred5, hv_res⟩
  obtain ⟨r₀, hrun, v, hrv, hRes⟩ :=
    hcfg.2.2.2 (TapeAccDLAL A) B P' Res' hg'_l hg'_i hP' hkBox' hk'_l hk'_i hk'
  exact ⟨v, (hb5.trans hrun).trans (dlalSteps_paraBody hrv), hRes⟩

/-- Closed `DLAL` right-padded configuration initializer
`initRightPaddedConfigDLAL Q : NatDLAL 1 ⊸ ConfigDLAL Q`, constructing
`(0, [], none, List.replicate pad none, [])` from `pad : NatDLAL 1`. -/
def initRightPaddedConfigDLAL (Q : Nat) : DLALTerm :=
  let A := DLALType.tvar 1
  let B := DLALType.tvar 0
  let stepR := DLALTerm.appLin (.appLin (pushCellDLAL A) (.var 0)) (symValDLAL none)
  .lamLin (NatDLAL 1) (.tLam (.tLam
    (.lamImp (StepFnTyDLAL A) (.lamLin (.para (ContDLAL Q A B))
      (.para [.inr (.var 0), .inr (.appImp (.tApp (.var 1) (.lolli A A)) (some 0) stepR)]
        (.appLin (.appLin (.appLin (.appLin (.appLin (.var 0) (idDLAL A))
          (.appLin (.var 1) (idDLAL A))) (idDLAL A)) (symValDLAL none))
          (finValDLAL Q 0)))))))

/-- `initRightPaddedConfigDLAL Q` has closed linear type `NatDLAL 1 ⊸ ConfigDLAL Q`. -/
theorem initRightPaddedConfigDLAL_hasType (Q : Nat) :
    HasDLALType [] [] (initRightPaddedConfigDLAL Q) (.lolli (NatDLAL 1) (ConfigDLAL Q)) := by
  let A := DLALType.tvar 1
  let B := DLALType.tvar 0
  let γ := DLALType.lolli A A
  refine .lamLin (.tLam (.tLam ?_))
  have hctx : [some (NatDLAL 1)].map (Option.map tyShift) = [some (NatDLAL 1)] := by
    simp [tyShift_natDLAL]
  rw [hctx, hctx]
  refine .lamImp (.lamLin ?_)
  have hclk : HasDLALType [StepFnTyDLAL A] [none, some (NatDLAL 1)]
      (.tApp (.var 1) γ) (.imp (.lolli γ γ) (.para (.lolli γ γ))) := by
    have hv1 : HasDLALType [StepFnTyDLAL A] [none, some (NatDLAL 1)] (.var 1) (NatDLAL 1) :=
      .var rfl
    have hta := HasDLALType.tApp hv1 (B := γ)
    exact hta
  have hstepR : HasDLALType [] [some (StepFnTyDLAL A)]
      (.appLin (.appLin (pushCellDLAL A) (.var 0)) (symValDLAL none)) (.lolli γ γ) :=
    .appLin (.cons (.left _) .nil)
      (.appLin (.cons (.right _) .nil)
        (HasDLALType.weaken_empty (pushCellDLAL_hasType A)) (.var rfl))
      (HasDLALType.weaken_empty (symValDLAL_hasType none))
  have hrstep : HasDLALType [StepFnTyDLAL A] [none, some (NatDLAL 1)]
      (.appImp (.tApp (.var 1) γ) (some 0)
        (.appLin (.appLin (pushCellDLAL A) (.var 0)) (symValDLAL none)))
      (.para (.lolli γ γ)) :=
    .appImp hclk (.cap rfl hstepR)
  have hargs : HasDLALArgs [StepFnTyDLAL A] [some (.para (ContDLAL Q A B)), some (NatDLAL 1)]
      [.inr (.var 0),
       .inr (.appImp (.tApp (.var 1) γ) (some 0)
         (.appLin (.appLin (pushCellDLAL A) (.var 0)) (symValDLAL none)))]
      [ContDLAL Q A B, .lolli γ γ] :=
    .consLin (.cons (.left _) (.cons (.right _) .nil)) (.var rfl)
      (.consLin (.cons .none (.cons (.left _) .nil)) hrstep .nil)
  refine .para hargs ?_
  have h0 : HasDLALType [] [some (ContDLAL Q A B), none] (.appLin (.var 0) (idDLAL A))
      (.lolli γ (.lolli γ (.lolli symDLALTy (.lolli (finDLALTy (max 1 Q)) B)))) :=
    .appLin (.cons (.left _) (.cons .none .nil)) (.var rfl)
      (HasDLALType.weaken_empty (idDLAL_hasType A))
  have h1 : HasDLALType [] [none, some (.lolli γ γ)] (.appLin (.var 1) (idDLAL A)) γ :=
    .appLin (.cons .none (.cons (.left _) .nil)) (.var rfl)
      (HasDLALType.weaken_empty (idDLAL_hasType A))
  have h01 : HasDLALType [] [some (ContDLAL Q A B), some (.lolli γ γ)]
      (.appLin (.appLin (.var 0) (idDLAL A)) (.appLin (.var 1) (idDLAL A)))
      (.lolli γ (.lolli symDLALTy (.lolli (finDLALTy (max 1 Q)) B))) :=
    .appLin (.cons (.left _) (.cons (.right _) .nil)) h0 h1
  have h02 : HasDLALType [] [some (ContDLAL Q A B), some (.lolli γ γ)]
      (.appLin (.appLin (.appLin (.var 0) (idDLAL A)) (.appLin (.var 1) (idDLAL A))) (idDLAL A))
      (.lolli symDLALTy (.lolli (finDLALTy (max 1 Q)) B)) :=
    .appLin (.cons (.left _) (.cons (.left _) .nil)) h01
      (HasDLALType.weaken_empty (idDLAL_hasType A))
  have h03 : HasDLALType [] [some (ContDLAL Q A B), some (.lolli γ γ)]
      (.appLin (.appLin (.appLin (.appLin (.var 0) (idDLAL A))
        (.appLin (.var 1) (idDLAL A))) (idDLAL A)) (symValDLAL none))
      (.lolli (finDLALTy (max 1 Q)) B) :=
    .appLin (.cons (.left _) (.cons (.left _) .nil)) h02
      (HasDLALType.weaken_empty (symValDLAL_hasType none))
  exact .appLin (.cons (.left _) (.cons (.left _) .nil)) h03
    (HasDLALType.weaken_empty (finValDLAL_hasType Q 0))

/-- Semantic preservation of `initRightPaddedConfigDLAL Q`: given `clk →* encodeDLALNat pad`,
produces a configuration representing `(0, [], none, List.replicate pad none, [])`. -/
theorem initRightPaddedConfigDLAL_spec {Q pad : Nat} {clk : DLALTerm}
    (hclk_l : linScoped 0 clk = true) (hclk_i : impScoped 0 clk = true)
    (hclk : DLALSteps clk (encodeDLALNat pad)) :
    RepresentsConfigDLAL Q (0, [], none, List.replicate pad none, [])
      (.appLin (initRightPaddedConfigDLAL Q) clk) := by
  have hi_sc := closed_scoped (initRightPaddedConfigDLAL_hasType Q)
  refine ⟨by omega, by simp [linScoped, hi_sc.1, hclk_l],
    by simp [impScoped, hi_sc.2, hclk_i],
    fun A B P Res {g kBox kBody} hg_l hg_i hP hkBox hk_l hk_i hk => ?_⟩
  have hsh_l : linScoped 0 (tyShiftTerm (tyShiftTerm clk)) = true := by
    simpa [tyShiftTerm] using
      linScoped_tyRenameTerm.1 _ 0 Nat.succ (linScoped_tyRenameTerm.1 _ 0 Nat.succ hclk_l)
  have hsh_i : impScoped 0 (tyShiftTerm (tyShiftTerm clk)) = true := by
    simpa [tyShiftTerm, impScoped_tyRenameTerm_all.1] using hclk_i
  have hsy_l := (closed_scoped (symValDLAL_hasType none)).1
  have hsy_i := (closed_scoped (symValDLAL_hasType none)).2
  have hq0_l := (closed_scoped (finValDLAL_hasType Q 0)).1
  let rhs1 := DLALTerm.tLam (.tLam (.lamImp (StepFnTyDLAL (.tvar 1))
    (.lamLin (.para (ContDLAL Q (.tvar 1) (.tvar 0)))
      (.para [.inr (.var 0), .inr (.appImp (.tApp (tyShiftTerm (tyShiftTerm clk))
        (.lolli (.tvar 1) (.tvar 1))) (some 0)
        (.appLin (.appLin (pushCellDLAL (.tvar 1)) (.var 0)) (symValDLAL none)))]
        (.appLin (.appLin (.appLin (.appLin (.appLin (.var 0) (idDLAL (.tvar 1)))
          (.appLin (.var 1) (idDLAL (.tvar 1)))) (idDLAL (.tvar 1))) (symValDLAL none))
          (finValDLAL Q 0))))))
  have hb1 : DLALSteps (.appLin (initRightPaddedConfigDLAL Q) clk) rhs1 := by
    have hsub1 : substLin0 clk (.tLam (.tLam (.lamImp (StepFnTyDLAL (.tvar 1))
        (.lamLin (.para (ContDLAL Q (.tvar 1) (.tvar 0)))
          (.para [.inr (.var 0), .inr (.appImp (.tApp (.var 1) (.lolli (.tvar 1) (.tvar 1)))
            (some 0) (.appLin (.appLin (pushCellDLAL (.tvar 1)) (.var 0)) (symValDLAL none)))]
            (.appLin (.appLin (.appLin (.appLin (.appLin (.var 0) (idDLAL (.tvar 1)))
              (.appLin (.var 1) (idDLAL (.tvar 1)))) (idDLAL (.tvar 1))) (symValDLAL none))
              (finValDLAL Q 0))))))) = rhs1 := by
      simp only [substLin0, substLin, liftLinSubst, shiftImpInLinSubst, substLinArgs,
        Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, renLin_zero hsh_l, renImp_zero hsh_i]
      rfl
    exact hsub1 ▸ .single (.step0 .betaLin)
  let rhs2 := DLALTerm.tLam (.lamImp (StepFnTyDLAL (tyShift A))
    (.lamLin (.para (ContDLAL Q (tyShift A) (.tvar 0)))
      (.para [.inr (.var 0), .inr (.appImp (.tApp (tyShiftTerm clk)
        (.lolli (tyShift A) (tyShift A))) (some 0)
        (.appLin (.appLin (pushCellDLAL (tyShift A)) (.var 0)) (symValDLAL none)))]
        (.appLin (.appLin (.appLin (.appLin (.appLin (.var 0) (idDLAL (tyShift A)))
          (.appLin (.var 1) (idDLAL (tyShift A)))) (idDLAL (tyShift A))) (symValDLAL none))
          (finValDLAL Q 0)))))
  have hb2 : DLALSteps (.tApp (.appLin (initRightPaddedConfigDLAL Q) clk) A) rhs2 := by
    have hstep := dlalSteps_tApp hb1 (B := A)
    have hsh2 : ∀ (σ : Nat → DLALType), (∀ k, σ (k + 1) = .tvar k) →
        tySubstTerm (liftTySubst σ) (tyShiftTerm (tyShiftTerm clk)) = tyShiftTerm clk := by
      intro σ hS
      have hc : tySubstTerm (liftTySubst σ) (tyShiftTerm (tyShiftTerm clk)) =
          tySubstTerm (liftTySubst (fun | 0 => σ 0 | k + 1 => .tvar k))
            (tyShiftTerm (tyShiftTerm clk)) :=
        tySubstTerm_congr_all.1 _ _ _ fun x => by
          cases x with
          | zero => rfl
          | succ k =>
              cases k with
              | zero => rfl
              | succ m => dsimp [liftTySubst]; simp [hS m]
      exact hc.trans (tySubstTerm_lift1_doubleShift (σ 0) clk)
    have hsub2 : tySubstTermTop A (.tLam (.lamImp (StepFnTyDLAL (.tvar 1))
        (.lamLin (.para (ContDLAL Q (.tvar 1) (.tvar 0)))
          (.para [.inr (.var 0), .inr (.appImp (.tApp (tyShiftTerm (tyShiftTerm clk))
            (.lolli (.tvar 1) (.tvar 1))) (some 0)
            (.appLin (.appLin (pushCellDLAL (.tvar 1)) (.var 0)) (symValDLAL none)))]
            (.appLin (.appLin (.appLin (.appLin (.appLin (.var 0) (idDLAL (.tvar 1)))
              (.appLin (.var 1) (idDLAL (.tvar 1)))) (idDLAL (.tvar 1))) (symValDLAL none))
              (finValDLAL Q 0)))))) = rhs2 := by
      dsimp only [tySubstTermTop, rhs2]
      simp only [tySubstTerm, tySubstTermArgs, substTy, substTy_stepFnTyDLAL, substTy_contDLAL,
        tySubstTerm_pushCellDLAL, tySubstTerm_symValDLAL, tySubstTerm_idDLAL,
        tySubstTerm_finValDLAL]
      rw [hsh2 _ (fun _ => rfl)]
      rfl
    exact hstep.trans (hsub2 ▸ .single (.step0 .betaForall))
  let rhs3 := DLALTerm.lamImp (StepFnTyDLAL A) (.lamLin (.para (ContDLAL Q A B))
    (.para [.inr (.var 0), .inr (.appImp (.tApp clk (.lolli A A)) (some 0)
      (.appLin (.appLin (pushCellDLAL A) (.var 0)) (symValDLAL none)))]
      (.appLin (.appLin (.appLin (.appLin (.appLin (.var 0) (idDLAL A))
        (.appLin (.var 1) (idDLAL A))) (idDLAL A)) (symValDLAL none)) (finValDLAL Q 0))))
  have hb3 : DLALSteps (.tApp (.tApp (.appLin (initRightPaddedConfigDLAL Q) clk) A) B) rhs3 := by
    have hstep := dlalSteps_tApp hb2 (B := B)
    have hshA : ∀ (σ : Nat → DLALType), (∀ k, σ (k + 1) = .tvar k) →
        substTy σ (tyShift A) = A :=
      fun σ hS => substTy_substTop_tyShift σ hS A
    have hshClk : tySubstTermTop B (tyShiftTerm clk) = clk :=
      tySubstTermTop_tyShiftTerm_all.1 clk B
    have hsub3 : tySubstTermTop B (.lamImp (StepFnTyDLAL (tyShift A))
        (.lamLin (.para (ContDLAL Q (tyShift A) (.tvar 0)))
          (.para [.inr (.var 0), .inr (.appImp (.tApp (tyShiftTerm clk)
            (.lolli (tyShift A) (tyShift A))) (some 0)
            (.appLin (.appLin (pushCellDLAL (tyShift A)) (.var 0)) (symValDLAL none)))]
            (.appLin (.appLin (.appLin (.appLin (.appLin (.var 0) (idDLAL (tyShift A)))
              (.appLin (.var 1) (idDLAL (tyShift A)))) (idDLAL (tyShift A))) (symValDLAL none))
              (finValDLAL Q 0))))) = rhs3 := by
      dsimp only [tySubstTermTop, rhs3]
      simp only [tySubstTerm, tySubstTermArgs, substTy, substTy_stepFnTyDLAL, substTy_contDLAL,
        tySubstTerm_pushCellDLAL, tySubstTerm_symValDLAL, tySubstTerm_idDLAL,
        tySubstTerm_finValDLAL]
      rw [hshA _ (fun _ => rfl)]
      change DLALTerm.lamImp (StepFnTyDLAL A) (.lamLin (.para (ContDLAL Q A B))
        (.para [.inr (.var 0), .inr (.appImp (.tApp (tySubstTermTop B (tyShiftTerm clk)) (.lolli A A))
          (some 0) (.appLin (.appLin (pushCellDLAL A) (.var 0)) (symValDLAL none)))]
          (.appLin (.appLin (.appLin (.appLin (.appLin (.var 0) (idDLAL A))
            (.appLin (.var 1) (idDLAL A))) (idDLAL A)) (symValDLAL none)) (finValDLAL Q 0)))) = _
      rw [hshClk]
    exact hstep.trans (hsub3 ▸ .single (.step0 .betaForall))
  let stepR := DLALTerm.appLin (.appLin (pushCellDLAL A) g) (symValDLAL none)
  have hpcA_l := (closed_scoped (pushCellDLAL_hasType A)).1
  have hidA_l := (closed_scoped (idDLAL_hasType A)).1
  let rhs4 := DLALTerm.lamLin (.para (ContDLAL Q A B))
    (.para [.inr (.var 0), .inr (.appImp (.tApp clk (.lolli A A)) none stepR)]
      (.appLin (.appLin (.appLin (.appLin (.appLin (.var 0) (idDLAL A))
        (.appLin (.var 1) (idDLAL A))) (idDLAL A)) (symValDLAL none)) (finValDLAL Q 0)))
  have hb4 : DLALSteps
      (.appImp (.tApp (.tApp (.appLin (initRightPaddedConfigDLAL Q) clk) A) B) none g) rhs4 := by
    have hstep := dlalSteps_appImpL hb3 (s := none) (a := g)
    have hsub4 : substImp0 none g (.lamLin (.para (ContDLAL Q A B))
        (.para [.inr (.var 0), .inr (.appImp (.tApp clk (.lolli A A)) (some 0)
          (.appLin (.appLin (pushCellDLAL A) (.var 0)) (symValDLAL none)))]
          (.appLin (.appLin (.appLin (.appLin (.appLin (.var 0) (idDLAL A))
            (.appLin (.var 1) (idDLAL A))) (idDLAL A)) (symValDLAL none))
            (finValDLAL Q 0)))) = rhs4 := by
      simp only [rhs4, substImp0, substImp, substImpPara, ↓reduceIte,
        substImp_zero_all.1 _ 0 none g hclk_i, substLin0, substLin, substLin_zero hpcA_l,
        substLin_zero hsy_l, substLin_zero hidA_l, substLin_zero hq0_l, renLin]
      rfl
    exact hstep.trans (hsub4 ▸ .single (.step0 .betaImp))
  let rhs5 := DLALTerm.para [.inr kBox, .inr (.appImp (.tApp clk (.lolli A A)) none stepR)]
    (.appLin (.appLin (.appLin (.appLin (.appLin (.var 0) (idDLAL A))
      (.appLin (.var 1) (idDLAL A))) (idDLAL A)) (symValDLAL none)) (finValDLAL Q 0))
  have hb5 : DLALSteps
      (.appLin (.appImp (.tApp (.tApp (.appLin (initRightPaddedConfigDLAL Q) clk) A) B) none g) kBox)
      rhs5 := by
    have hstep := dlalSteps_appLinL hb4 (a := kBox)
    have hsub5 : substLin0 kBox (.para [.inr (.var 0), .inr (.appImp (.tApp clk (.lolli A A))
        none stepR)]
        (.appLin (.appLin (.appLin (.appLin (.appLin (.var 0) (idDLAL A))
          (.appLin (.var 1) (idDLAL A))) (idDLAL A)) (symValDLAL none)) (finValDLAL Q 0))) =
        rhs5 := by
      simp only [rhs5, substLin0, substLin, substLinArgs, substLin_zero hclk_l]
    exact hstep.trans (hsub5 ▸ .single (.step0 .betaLin))
  have hstepR_l : linScoped 0 stepR = true := by simp [stepR, linScoped, hpcA_l, hg_l, hsy_l]
  let fnR := DLALTerm.lamLin (.lolli A A) (appChainDLAL stepR pad (.var 0))
  have hpar1 : DLALSteps
      (.para [.inr kBox, .inr (.appImp (.tApp clk (.lolli A A)) none stepR)]
        (.appLin (.appLin (.appLin (.appLin (.appLin (.var 0) (idDLAL A))
          (.appLin (.var 1) (idDLAL A))) (idDLAL A)) (symValDLAL none)) (finValDLAL Q 0)))
      (.para [.inr (.para [] kBody), .inr (.para [] fnR)]
        (.appLin (.appLin (.appLin (.appLin (.appLin (.var 0) (idDLAL A))
          (.appLin (.var 1) (idDLAL A))) (idDLAL A)) (symValDLAL none)) (finValDLAL Q 0))) := by
    have ha1 := dlalSteps_paraArg (pre := [])
      (post := [.inr (.appImp (.tApp clk (.lolli A A)) none stepR)])
      (b := .appLin (.appLin (.appLin (.appLin (.appLin (.var 0) (idDLAL A))
        (.appLin (.var 1) (idDLAL A))) (idDLAL A)) (symValDLAL none)) (finValDLAL Q 0)) hkBox
    have ha2 := dlalSteps_paraArg (pre := [.inr (.para [] kBody)]) (post := [])
      (b := .appLin (.appLin (.appLin (.appLin (.appLin (.var 0) (idDLAL A))
        (.appLin (.var 1) (idDLAL A))) (idDLAL A)) (symValDLAL none)) (finValDLAL Q 0))
      ((dlalSteps_appImpL (dlalSteps_tApp hclk)).trans
        (encodeDLALNat_red_closed pad (.lolli A A) hstepR_l))
    exact ha1.trans ha2
  have hidA_l := (closed_scoped (idDLAL_hasType A)).1
  have hpar2 : DLALSteps
      (.para [.inr (.para [] kBody), .inr (.para [] fnR)]
        (.appLin (.appLin (.appLin (.appLin (.appLin (.var 0) (idDLAL A))
          (.appLin (.var 1) (idDLAL A))) (idDLAL A)) (symValDLAL none)) (finValDLAL Q 0)))
      (.para [] (appLinArgs kBody
        [idDLAL A, .appLin fnR (idDLAL A), idDLAL A, symValDLAL none, finValDLAL Q 0])) := by
    have hm1 := DLALStep.step0 (Step0.betaParaPara [] [] kBody [.inr (.para [] fnR)]
      (.appLin (.appLin (.appLin (.appLin (.appLin (.var 0) (idDLAL A))
        (.appLin (.var 1) (idDLAL A))) (idDLAL A)) (symValDLAL none)) (finValDLAL Q 0)))
    have hpm1 : paraMergeLin 0 0 kBody
        (.appLin (.appLin (.appLin (.appLin (.appLin (.var 0) (idDLAL A))
          (.appLin (.var 1) (idDLAL A))) (idDLAL A)) (symValDLAL none)) (finValDLAL Q 0)) =
        .appLin (.appLin (.appLin (.appLin (.appLin kBody (idDLAL A))
          (.appLin (.var 0) (idDLAL A))) (idDLAL A)) (symValDLAL none)) (finValDLAL Q 0) := by
      rw [paraMergeLin_zero_zero]
      simp only [substLin0, substLin, substLin_zero hidA_l, substLin_zero hsy_l, substLin_zero hq0_l]
    rw [List.nil_append, List.nil_append, List.length_nil, hpm1] at hm1
    have hm2 := DLALStep.step0 (Step0.betaParaPara [] [] fnR []
      (.appLin (.appLin (.appLin (.appLin (.appLin kBody (idDLAL A))
        (.appLin (.var 0) (idDLAL A))) (idDLAL A)) (symValDLAL none)) (finValDLAL Q 0)))
    have hpm2 : paraMergeLin 0 0 fnR
        (.appLin (.appLin (.appLin (.appLin (.appLin kBody (idDLAL A))
          (.appLin (.var 0) (idDLAL A))) (idDLAL A)) (symValDLAL none)) (finValDLAL Q 0)) =
        appLinArgs kBody
          [idDLAL A, .appLin fnR (idDLAL A), idDLAL A, symValDLAL none, finValDLAL Q 0] := by
      rw [paraMergeLin_zero_zero]
      dsimp only [appLinArgs]
      simp only [substLin0, substLin, substLin_zero hk_l, substLin_zero hidA_l,
        substLin_zero hsy_l, substLin_zero hq0_l]
    rw [List.nil_append, List.nil_append, List.length_nil, hpm2] at hm2
    exact (Star.single hm1).trans (Star.single hm2)
  let tR := appChainDLAL stepR pad (idDLAL A)
  have htR_red : DLALSteps (.appLin fnR (idDLAL A)) tR := by
    have hs : substLin0 (idDLAL A) (appChainDLAL stepR pad (.var 0)) = tR :=
      substLin_appChainDLAL (idDLAL A) stepR hstepR_l (.var 0) pad
    exact hs ▸ .single (.step0 .betaLin)
  have htR_rep : RepresentsStackDLAL P (List.replicate pad none) tR :=
    pushCellDLAL_appChain_representsStack A hg_l hg_i hP pad
  obtain ⟨v, hv, hRes⟩ := hk (idDLAL A) tR (idDLAL A) (symValDLAL none) (finValDLAL Q 0)
    (representsStackDLAL_nil P A) htR_rep (representsStackDLAL_nil P A)
    hsy_l hsy_i (.refl _) hq0_l (closed_scoped (finValDLAL_hasType Q 0)).2 (.refl _)
  have hbody_red : DLALSteps
      (.para [] (appLinArgs kBody
        [idDLAL A, .appLin fnR (idDLAL A), idDLAL A, symValDLAL none, finValDLAL Q 0]))
      (.para [] v) := by
    have harg : DLALSteps
        (appLinArgs kBody
          [idDLAL A, .appLin fnR (idDLAL A), idDLAL A, symValDLAL none, finValDLAL Q 0])
        (appLinArgs kBody [idDLAL A, tR, idDLAL A, symValDLAL none, finValDLAL Q 0]) :=
      dlalSteps_appLinL (dlalSteps_appLinL (dlalSteps_appLinL (dlalSteps_appLinR htR_red)))
    exact dlalSteps_paraBody (harg.trans hv)
  exact ⟨v, ((hb5.trans hpar1).trans hpar2).trans hbody_red, hRes⟩

/-- Closed linear endomorphism composition combinator
`composeEndoDLAL C f : (C ⊸ C) ⊸ (C ⊸ C)` computing `g ↦ f ∘ g`. -/
def composeEndoDLAL (C : DLALType) (f : DLALTerm) : DLALTerm :=
  .lamLin (.lolli C C) (.lamLin C (.appLin f (.appLin (.var 1) (.var 0))))

/-- `composeEndoDLAL C f` has closed linear type `(C ⊸ C) ⊸ (C ⊸ C)`. -/
theorem composeEndoDLAL_hasType {C : DLALType} {f : DLALTerm}
    (hf : HasDLALType [] [] f (.lolli C C)) :
    HasDLALType [] [] (composeEndoDLAL C f) (.lolli (.lolli C C) (.lolli C C)) :=
  .lamLin (.lamLin (.appLin (.cons (.right _) (.cons (.right _) .nil))
    (HasDLALType.weaken_empty hf)
    (.appLin (.cons (.right _) (.cons (.left _) .nil)) (.var rfl) (.var rfl))))

private theorem composeEndoDLAL_red {C : DLALType} {f g x : DLALTerm}
    (hf_l : linScoped 0 f = true) (hg_l : linScoped 0 g = true) :
    DLALSteps (.appLin (.appLin (composeEndoDLAL C f) g) x) (.appLin f (.appLin g x)) := by
  have hsub1 : substLin0 g (.lamLin C (.appLin f (.appLin (.var 1) (.var 0)))) =
      .lamLin C (.appLin f (.appLin g (.var 0))) := by
    simp only [substLin0, substLin, liftLinSubst, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self,
      substLin_zero hf_l, renLin_zero hg_l]
    rfl
  have hb1 : DLALSteps (.appLin (.appLin (composeEndoDLAL C f) g) x)
      (.appLin (.lamLin C (.appLin f (.appLin g (.var 0)))) x) :=
    dlalSteps_appLinL (hsub1 ▸ .single (.step0 .betaLin))
  have hsub2 : substLin0 x (.appLin f (.appLin g (.var 0))) = .appLin f (.appLin g x) := by
    simp only [substLin0, substLin, substLin_zero hf_l, substLin_zero hg_l]
  exact hb1.trans (hsub2 ▸ .single (.step0 .betaLin))

/-- Closed `DLAL` clocked configuration iterator
`clockToConfigFnDLAL Q trans : NatDLAL 1 ⊸ §(ConfigDLAL Q ⊸ ConfigDLAL Q)` iterating
`configTransDLAL Q trans` for `n` steps inside one `§` box. -/
def clockToConfigFnDLAL (Q : Nat)
    (trans : Nat → BinaryMachine.Symbol → ConfigAction Q) : DLALTerm :=
  let C := ConfigDLAL Q
  let stepE := composeEndoDLAL C (configTransDLAL Q trans)
  .lamLin (NatDLAL 1)
    (.para [.inr (.appImp (.tApp (.var 0) (.lolli C C)) none stepE)]
      (.appLin (.var 0) (idDLAL C)))

/-- `clockToConfigFnDLAL Q trans` has closed type
`NatDLAL 1 ⊸ §(ConfigDLAL Q ⊸ ConfigDLAL Q)`. -/
theorem clockToConfigFnDLAL_hasType (Q : Nat)
    (trans : Nat → BinaryMachine.Symbol → ConfigAction Q) :
    HasDLALType [] [] (clockToConfigFnDLAL Q trans)
      (.lolli (NatDLAL 1) (.para (.lolli (ConfigDLAL Q) (ConfigDLAL Q)))) := by
  let C := ConfigDLAL Q
  let stepE := composeEndoDLAL C (configTransDLAL Q trans)
  have hstepE := composeEndoDLAL_hasType (configTransDLAL_hasType Q trans)
  have h_tapp : HasDLALType [] [some (NatDLAL 1)] (.tApp (.var 0) (.lolli C C))
      (.imp (.lolli (.lolli C C) (.lolli C C)) (.para (.lolli (.lolli C C) (.lolli C C)))) := by
    have hv := @HasDLALType.var [] [some (NatDLAL 1)] 0 (NatDLAL 1) rfl
    exact HasDLALType.tApp hv (B := .lolli C C)
  have h_app : HasDLALType [] [some (NatDLAL 1)]
      (.appImp (.tApp (.var 0) (.lolli C C)) none stepE)
      (.para (.lolli (.lolli C C) (.lolli C C))) :=
    .appImp h_tapp (.closed hstepE)
  exact .lamLin (.para (.consLin (.cons (.left _) .nil) h_app .nil)
    (.appLin (.cons (.left _) .nil) (.var rfl) (HasDLALType.weaken_empty (idDLAL_hasType C))))

/-- Semantic preservation of `clockToConfigFnDLAL Q trans`: on `clk →* encodeDLALNat n`,
yields `ConfigFnParaSemDLAL 1 Q (Nat.iterate (evalConfigStep trans) n)`. -/
theorem clockToConfigFnDLAL_spec {Q n : Nat}
    (trans : Nat → BinaryMachine.Symbol → ConfigAction Q) {clk : DLALTerm}
    (hclk : DLALSteps clk (encodeDLALNat n)) :
    ConfigFnParaSemDLAL 1 Q (Nat.iterate (evalConfigStep trans) n)
      (.appLin (clockToConfigFnDLAL Q trans) clk) := by
  let C := ConfigDLAL Q
  let stepE := composeEndoDLAL C (configTransDLAL Q trans)
  have hct_ty := configTransDLAL_hasType Q trans
  have hct_sc := closed_scoped hct_ty
  have hstepE_ty := composeEndoDLAL_hasType hct_ty
  have hstepE_sc : linScoped 0 stepE = true ∧ impScoped 0 stepE = true :=
    closed_scoped hstepE_ty
  have hid_ty := idDLAL_hasType C
  have hid_sc : linScoped 0 (idDLAL C) = true ∧ impScoped 0 (idDLAL C) = true :=
    closed_scoped hid_ty
  have hsub1 : substLin0 clk (.para [.inr (.appImp (.tApp (.var 0) (.lolli C C)) none stepE)]
      (.appLin (.var 0) (idDLAL C))) =
      .para [.inr (.appImp (.tApp clk (.lolli C C)) none stepE)] (.appLin (.var 0) (idDLAL C)) := by
    simp only [substLin0, substLin, substLinArgs]
  have hb1 : DLALSteps (.appLin (clockToConfigFnDLAL Q trans) clk)
      (.para [.inr (.appImp (.tApp clk (.lolli C C)) none stepE)] (.appLin (.var 0) (idDLAL C))) :=
    hsub1 ▸ .single (.step0 .betaLin)
  let fnBody := DLALTerm.lamLin (.lolli C C) (appChainDLAL stepE n (.var 0))
  have hb2 : DLALSteps
      (.para [.inr (.appImp (.tApp clk (.lolli C C)) none stepE)] (.appLin (.var 0) (idDLAL C)))
      (.para [.inr (.para [] fnBody)] (.appLin (.var 0) (idDLAL C))) :=
    dlalSteps_paraArg (pre := []) (post := []) (b := .appLin (.var 0) (idDLAL C))
      ((dlalSteps_appImpL (dlalSteps_tApp hclk)).trans
        (encodeDLALNat_red_closed n (.lolli C C) hstepE_sc.1))
  have hb3 : DLALSteps (.para [.inr (.para [] fnBody)] (.appLin (.var 0) (idDLAL C)))
      (.para [] (.appLin fnBody (idDLAL C))) := by
    have hm := DLALStep.step0 (Step0.betaParaPara [] [] fnBody [] (.appLin (.var 0) (idDLAL C)))
    rw [List.nil_append, List.nil_append, List.length_nil, paraMergeLin_zero_zero] at hm
    have hpm : substLin0 fnBody (.appLin (.var 0) (idDLAL C)) = .appLin fnBody (idDLAL C) := by
      simp only [substLin0, substLin, substLin_zero hid_sc.1]
    exact hpm ▸ .single hm
  have hb4 : DLALSteps (.appLin fnBody (idDLAL C)) (appChainDLAL stepE n (idDLAL C)) := by
    have hs : substLin0 (idDLAL C) (appChainDLAL stepE n (.var 0)) =
        appChainDLAL stepE n (idDLAL C) :=
      substLin_appChainDLAL (idDLAL C) stepE hstepE_sc.1 (.var 0) n
    exact hs ▸ .single (.step0 .betaLin)
  have hsem : ∀ k : Nat, ConfigFnSemDLAL Q (Nat.iterate (evalConfigStep trans) k)
      (appChainDLAL stepE k (idDLAL C)) := by
    intro k
    induction k with
    | zero =>
        refine ⟨hid_sc.1, hid_sc.2, fun st cfg hcfg => ?_⟩
        exact representsConfigDLAL_back
          (by simp [appChainDLAL, linScoped, idDLAL, hcfg.2.1])
          (by simp [appChainDLAL, impScoped, idDLAL, hcfg.2.2.1])
          (idDLAL_red C cfg) hcfg
    | succ k ih =>
        refine ⟨by simp [appChainDLAL, linScoped, hstepE_sc.1, ih.1],
          by simp [appChainDLAL, impScoped, hstepE_sc.2, ih.2.1], fun st cfg hcfg => ?_⟩
        rw [Function.iterate_succ_apply']
        have hstep1 := configTransDLAL_spec trans (ih.2.2 st cfg hcfg)
        have hred1 := composeEndoDLAL_red (C := C) (f := configTransDLAL Q trans)
          (g := appChainDLAL stepE k (idDLAL C)) (x := cfg) hct_sc.1 ih.1
        exact representsConfigDLAL_back
          (by simp [appChainDLAL, linScoped, hstepE_sc.1, ih.1, hcfg.2.1])
          (by simp [appChainDLAL, impScoped, hstepE_sc.2, ih.2.1, hcfg.2.2.1])
          hred1 hstep1
  have hsem_n := hsem n
  exact paraVal_back ((hb1.trans (hb2.trans hb3)).trans (dlalSteps_paraBody hb4))
    (paraVal_paraIterTerm hsem_n.1 hsem_n 1)

/-- Closed `DLAL` binary-word configuration folder
`wordToConfigFnDLAL Q f0 f1 : WordDLAL ⊸ §(ConfigDLAL Q ⊸ ConfigDLAL Q)` folding two
endomorphisms `f0, f1 : ConfigDLAL Q ⊸ ConfigDLAL Q` across a Church word. -/
def wordToConfigFnDLAL (Q : Nat) (f0 f1 : DLALTerm) : DLALTerm :=
  let C := ConfigDLAL Q
  let E0 := composeEndoDLAL C f0
  let E1 := composeEndoDLAL C f1
  .lamLin WordDLAL
    (.para [.inr (.appImp (.appImp (.tApp (.var 0) (.lolli C C)) none E0) none E1)]
      (.appLin (.var 0) (idDLAL C)))

/-- `wordToConfigFnDLAL Q f0 f1` has closed type
`WordDLAL ⊸ §(ConfigDLAL Q ⊸ ConfigDLAL Q)`. -/
theorem wordToConfigFnDLAL_hasType {Q : Nat} {f0 f1 : DLALTerm}
    (hf0 : HasDLALType [] [] f0 (.lolli (ConfigDLAL Q) (ConfigDLAL Q)))
    (hf1 : HasDLALType [] [] f1 (.lolli (ConfigDLAL Q) (ConfigDLAL Q))) :
    HasDLALType [] [] (wordToConfigFnDLAL Q f0 f1)
      (.lolli WordDLAL (.para (.lolli (ConfigDLAL Q) (ConfigDLAL Q)))) := by
  let C := ConfigDLAL Q
  let E0 := composeEndoDLAL C f0
  let E1 := composeEndoDLAL C f1
  have hE0 := composeEndoDLAL_hasType hf0
  have hE1 := composeEndoDLAL_hasType hf1
  have h_tapp : HasDLALType [] [some WordDLAL] (.tApp (.var 0) (.lolli C C))
      (.imp (.lolli (.lolli C C) (.lolli C C))
        (.imp (.lolli (.lolli C C) (.lolli C C)) (.para (.lolli (.lolli C C) (.lolli C C))))) := by
    have hv := @HasDLALType.var [] [some WordDLAL] 0 WordDLAL rfl
    exact HasDLALType.tApp hv (B := .lolli C C)
  have h_app : HasDLALType [] [some WordDLAL]
      (.appImp (.appImp (.tApp (.var 0) (.lolli C C)) none E0) none E1)
      (.para (.lolli (.lolli C C) (.lolli C C))) :=
    .appImp (.appImp h_tapp (.closed hE0)) (.closed hE1)
  exact .lamLin (.para (.consLin (.cons (.left _) .nil) h_app .nil)
    (.appLin (.cons (.left _) .nil) (.var rfl) (HasDLALType.weaken_empty (idDLAL_hasType C))))

private theorem substLin_appWordChainDLAL (u f0 f1 : DLALTerm)
    (hf0 : linScoped 0 f0 = true) (hf1 : linScoped 0 f1 = true) (b : DLALTerm) :
    ∀ w : Word, substLin0 u (appWordChainDLAL f0 f1 w b) = appWordChainDLAL f0 f1 w (substLin0 u b)
  | [] => rfl
  | bit :: bs => by
      cases bit with
      | false =>
          change DLALTerm.appLin (substLin0 u f0) (substLin0 u (appWordChainDLAL f0 f1 bs b)) =
            .appLin f0 (appWordChainDLAL f0 f1 bs (substLin0 u b))
          rw [substLin0_closed hf0, substLin_appWordChainDLAL u f0 f1 hf0 hf1 b bs]
      | true =>
          change DLALTerm.appLin (substLin0 u f1) (substLin0 u (appWordChainDLAL f0 f1 bs b)) =
            .appLin f1 (appWordChainDLAL f0 f1 bs (substLin0 u b))
          rw [substLin0_closed hf1, substLin_appWordChainDLAL u f0 f1 hf0 hf1 b bs]

/-- Semantic preservation of `wordToConfigFnDLAL Q f0 f1`: given `tw →* encodeDLALWord w`,
folds `step0` and `step1` via `List.foldr` over the bits of `w`. -/
theorem wordToConfigFnDLAL_spec {Q : Nat} {f0 f1 : DLALTerm}
    {step0 step1 : ConfigState → ConfigState}
    (hf0 : HasDLALType [] [] f0 (.lolli (ConfigDLAL Q) (ConfigDLAL Q)))
    (hf1 : HasDLALType [] [] f1 (.lolli (ConfigDLAL Q) (ConfigDLAL Q)))
    (hf0_spec : ∀ st cfg, RepresentsConfigDLAL Q st cfg →
      RepresentsConfigDLAL Q (step0 st) (.appLin f0 cfg))
    (hf1_spec : ∀ st cfg, RepresentsConfigDLAL Q st cfg →
      RepresentsConfigDLAL Q (step1 st) (.appLin f1 cfg))
    {w : Word} {tw : DLALTerm} (htw : DLALSteps tw (encodeDLALWord w)) :
    ConfigFnParaSemDLAL 1 Q (fun st => w.foldr (fun b s => cond b (step1 s) (step0 s)) st)
      (.appLin (wordToConfigFnDLAL Q f0 f1) tw) := by
  let C := ConfigDLAL Q
  let E0 := composeEndoDLAL C f0
  let E1 := composeEndoDLAL C f1
  have hf0_sc := closed_scoped hf0
  have hf1_sc := closed_scoped hf1
  have hE0_sc : linScoped 0 E0 = true ∧ impScoped 0 E0 = true :=
    closed_scoped (composeEndoDLAL_hasType hf0)
  have hE1_sc : linScoped 0 E1 = true ∧ impScoped 0 E1 = true :=
    closed_scoped (composeEndoDLAL_hasType hf1)
  have hid_sc : linScoped 0 (idDLAL C) = true ∧ impScoped 0 (idDLAL C) = true :=
    closed_scoped (idDLAL_hasType C)
  have hsub1 : substLin0 tw
      (.para [.inr (.appImp (.appImp (.tApp (.var 0) (.lolli C C)) none E0) none E1)]
        (.appLin (.var 0) (idDLAL C))) =
      .para [.inr (.appImp (.appImp (.tApp tw (.lolli C C)) none E0) none E1)]
        (.appLin (.var 0) (idDLAL C)) := by
    simp only [substLin0, substLin, substLinArgs]
  have hb1 : DLALSteps (.appLin (wordToConfigFnDLAL Q f0 f1) tw)
      (.para [.inr (.appImp (.appImp (.tApp tw (.lolli C C)) none E0) none E1)]
        (.appLin (.var 0) (idDLAL C))) :=
    hsub1 ▸ .single (.step0 .betaLin)
  let fnBody := DLALTerm.lamLin (.lolli C C) (appWordChainDLAL E0 E1 w (.var 0))
  have hb2 : DLALSteps
      (.para [.inr (.appImp (.appImp (.tApp tw (.lolli C C)) none E0) none E1)]
        (.appLin (.var 0) (idDLAL C)))
      (.para [.inr (.para [] fnBody)] (.appLin (.var 0) (idDLAL C))) :=
    dlalSteps_paraArg (pre := []) (post := []) (b := .appLin (.var 0) (idDLAL C))
      ((dlalSteps_appImpL (dlalSteps_appImpL (dlalSteps_tApp htw))).trans
        (encodeDLALWord_red_closed w (.lolli C C) hE0_sc.1 hE1_sc.1))
  have hb3 : DLALSteps (.para [.inr (.para [] fnBody)] (.appLin (.var 0) (idDLAL C)))
      (.para [] (.appLin fnBody (idDLAL C))) := by
    have hm := DLALStep.step0 (Step0.betaParaPara [] [] fnBody [] (.appLin (.var 0) (idDLAL C)))
    rw [List.nil_append, List.nil_append, List.length_nil, paraMergeLin_zero_zero] at hm
    have hpm : substLin0 fnBody (.appLin (.var 0) (idDLAL C)) = .appLin fnBody (idDLAL C) := by
      simp only [substLin0, substLin, substLin_zero hid_sc.1]
    exact hpm ▸ .single hm
  have hb4 : DLALSteps (.appLin fnBody (idDLAL C)) (appWordChainDLAL E0 E1 w (idDLAL C)) := by
    have hs : substLin0 (idDLAL C) (appWordChainDLAL E0 E1 w (.var 0)) =
        appWordChainDLAL E0 E1 w (idDLAL C) :=
      substLin_appWordChainDLAL (idDLAL C) E0 E1 hE0_sc.1 hE1_sc.1 (.var 0) w
    exact hs ▸ .single (.step0 .betaLin)
  have hsem : ∀ xs : Word,
      ConfigFnSemDLAL Q (fun st => xs.foldr (fun b s => cond b (step1 s) (step0 s)) st)
        (appWordChainDLAL E0 E1 xs (idDLAL C)) := by
    intro xs
    induction xs with
    | nil =>
        refine ⟨hid_sc.1, hid_sc.2, fun st cfg hcfg => ?_⟩
        exact representsConfigDLAL_back
          (by simp [appWordChainDLAL, linScoped, idDLAL, hcfg.2.1])
          (by simp [appWordChainDLAL, impScoped, idDLAL, hcfg.2.2.1])
          (idDLAL_red C cfg) hcfg
    | cons bit bs ih =>
        cases bit with
        | false =>
            refine ⟨by simp [appWordChainDLAL, linScoped, hE0_sc.1, ih.1],
              by simp [appWordChainDLAL, impScoped, hE0_sc.2, ih.2.1], fun st cfg hcfg => ?_⟩
            have hstep1 := hf0_spec _ _ (ih.2.2 st cfg hcfg)
            have hred1 : DLALSteps (.appLin (.appLin E0 (appWordChainDLAL E0 E1 bs (idDLAL C))) cfg)
                (.appLin f0 (.appLin (appWordChainDLAL E0 E1 bs (idDLAL C)) cfg)) :=
              composeEndoDLAL_red (C := C) (f := f0)
                (g := appWordChainDLAL E0 E1 bs (idDLAL C)) (x := cfg) hf0_sc.1 ih.1
            simpa [List.foldr_cons, appWordChainDLAL] using representsConfigDLAL_back
              (by simp [linScoped, hE0_sc.1, ih.1, hcfg.2.1])
              (by simp [impScoped, hE0_sc.2, ih.2.1, hcfg.2.2.1])
              hred1 hstep1
        | true =>
            refine ⟨by simp [appWordChainDLAL, linScoped, hE1_sc.1, ih.1],
              by simp [appWordChainDLAL, impScoped, hE1_sc.2, ih.2.1], fun st cfg hcfg => ?_⟩
            have hstep1 := hf1_spec _ _ (ih.2.2 st cfg hcfg)
            have hred1 : DLALSteps (.appLin (.appLin E1 (appWordChainDLAL E0 E1 bs (idDLAL C))) cfg)
                (.appLin f1 (.appLin (appWordChainDLAL E0 E1 bs (idDLAL C)) cfg)) :=
              composeEndoDLAL_red (C := C) (f := f1)
                (g := appWordChainDLAL E0 E1 bs (idDLAL C)) (x := cfg) hf1_sc.1 ih.1
            simpa [List.foldr_cons, appWordChainDLAL] using representsConfigDLAL_back
              (by simp [linScoped, hE1_sc.1, ih.1, hcfg.2.1])
              (by simp [impScoped, hE1_sc.2, ih.2.1, hcfg.2.2.1])
              hred1 hstep1
  have hsem_w := hsem w
  exact paraVal_back ((hb1.trans (hb2.trans hb3)).trans (dlalSteps_paraBody hb4))
    (paraVal_paraIterTerm hsem_w.1 hsem_w 1)

/-- Semantic transport for `seqPara (ConfigDLAL Q) (ConfigDLAL Q) d`: applies a `§^d`-lifted
configuration endomorphism realizing `step` to a `§^d`-lifted configuration representing `st`. -/
theorem seqConfigParaDLAL_eval {Q d : Nat} {step : ConfigState → ConfigState} {st : ConfigState}
    {fnTerm cfgTerm : DLALTerm}
    (hfn : ConfigFnParaSemDLAL d Q step fnTerm) (hcfg : RepresentsConfigParaDLAL d Q st cfgTerm) :
    RepresentsConfigParaDLAL d Q (step st)
      (.appLin (.appLin (seqPara (ConfigDLAL Q) (ConfigDLAL Q) d) fnTerm) cfgTerm) := by
  have hfn' : ParaVal d (fun fn => linScoped 0 fn = true ∧
      ∀ x, linScoped 0 x = true → RepresentsConfigDLAL Q st x →
        ParaVal 0 (RepresentsConfigDLAL Q (step st)) (.appLin fn x)) fnTerm := by
    refine paraVal_mono (fun fn _ h => ⟨h.1, fun x hxl hx => ?_⟩) hfn
    exact paraVal_base (by simp [linScoped, h.1, hxl]) (h.2.2 st x hx)
  exact seqPara_eval (ConfigDLAL Q) (ConfigDLAL Q) d hfn' hcfg

/-- Lift `configTransDLAL Q trans` directly over `§^d (ConfigDLAL Q)` via `liftParaFun`. -/
theorem liftParaFun_configTransDLAL {Q d : Nat}
    (trans : Nat → BinaryMachine.Symbol → ConfigAction Q) {st : ConfigState} {t : DLALTerm}
    (ht : RepresentsConfigParaDLAL d Q st t) :
    RepresentsConfigParaDLAL d Q (evalConfigStep trans st)
      (.appLin (liftParaFun (ConfigDLAL Q) (ConfigDLAL Q) (configTransDLAL Q trans) d) t) := by
  have hct_l := (closed_scoped (configTransDLAL_hasType Q trans)).1
  exact liftParaFun_eval (configTransDLAL_hasType Q trans)
    (fun u hu_l hu => paraVal_base (by simp [linScoped, hct_l, hu_l]) (configTransDLAL_spec trans hu))
    d ht

/-- Closed `DLAL` depth-`1` numeral raiser `raiseNatPara1DLAL : NatDLAL 1 ⊸ §(NatDLAL 1)`
iterating `succNatDLAL` from `encodeDLALNat 0`. -/
def raiseNatPara1DLAL : DLALTerm :=
  .lamLin (NatDLAL 1)
    (.para [.inr (.appImp (.tApp (.var 0) (NatDLAL 1)) none succNatDLAL)]
      (.appLin (.var 0) (encodeDLALNat 0)))

/-- `raiseNatPara1DLAL` has closed type `NatDLAL 1 ⊸ §(NatDLAL 1)`. -/
theorem raiseNatPara1DLAL_hasType :
    HasDLALType [] [] raiseNatPara1DLAL (.lolli (NatDLAL 1) (.para (NatDLAL 1))) := by
  have hta : HasDLALType [] [some (NatDLAL 1)] (.tApp (.var 0) (NatDLAL 1))
      (.imp (.lolli (NatDLAL 1) (NatDLAL 1)) (.para (.lolli (NatDLAL 1) (NatDLAL 1)))) := by
    have hv : HasDLALType [] [some (NatDLAL 1)] (.var 0) (NatDLAL 1) := .var rfl
    exact HasDLALType.tApp hv (B := NatDLAL 1)
  exact .lamLin (.para (.consLin (.cons (.left _) .nil) (.appImp hta (.closed succNatDLAL_hasType)) .nil)
    (.appLin (.cons (.left _) .nil) (.var rfl) (HasDLALType.weaken_empty (encodeDLALNat_hasType 0))))

/-- Exact reduction `raiseNatPara1DLAL (encodeDLALNat n) →* paraIterTerm 1 (encodeDLALNat n)`. -/
theorem raiseNatPara1DLAL_red (n : Nat) :
    DLALSteps (.appLin raiseNatPara1DLAL (encodeDLALNat n)) (paraIterTerm 1 (encodeDLALNat n)) := by
  have hsuc_l := (closed_scoped succNatDLAL_hasType).1
  have hz_l := (scoped_encodeDLALNat 0).1
  have hsub1 : substLin0 (encodeDLALNat n)
      (.para [.inr (.appImp (.tApp (.var 0) (NatDLAL 1)) none succNatDLAL)]
        (.appLin (.var 0) (encodeDLALNat 0))) =
      .para [.inr (.appImp (.tApp (encodeDLALNat n) (NatDLAL 1)) none succNatDLAL)]
        (.appLin (.var 0) (encodeDLALNat 0)) := by
    simp only [substLin0, substLin, substLinArgs]
  have hb1 : DLALSteps (.appLin raiseNatPara1DLAL (encodeDLALNat n))
      (.para [.inr (.appImp (.tApp (encodeDLALNat n) (NatDLAL 1)) none succNatDLAL)]
        (.appLin (.var 0) (encodeDLALNat 0))) :=
    hsub1 ▸ .single (.step0 .betaLin)
  let fn := DLALTerm.lamLin (NatDLAL 1) (appChainDLAL succNatDLAL n (.var 0))
  have hb2 : DLALSteps
      (.para [.inr (.appImp (.tApp (encodeDLALNat n) (NatDLAL 1)) none succNatDLAL)]
        (.appLin (.var 0) (encodeDLALNat 0)))
      (.para [.inr (.para [] fn)] (.appLin (.var 0) (encodeDLALNat 0))) :=
    dlalSteps_paraArg (pre := []) (post := []) (b := .appLin (.var 0) (encodeDLALNat 0))
      (encodeDLALNat_red_closed n (NatDLAL 1) hsuc_l)
  have hb3 : DLALSteps (.para [.inr (.para [] fn)] (.appLin (.var 0) (encodeDLALNat 0)))
      (.para [] (.appLin fn (encodeDLALNat 0))) := by
    have hm := DLALStep.step0 (Step0.betaParaPara [] [] fn [] (.appLin (.var 0) (encodeDLALNat 0)))
    rw [List.nil_append, List.nil_append, List.length_nil, paraMergeLin_zero_zero] at hm
    have hpm : substLin0 fn (.appLin (.var 0) (encodeDLALNat 0)) = .appLin fn (encodeDLALNat 0) := by
      simp only [substLin0, substLin, substLin_zero hz_l]
    exact hpm ▸ .single hm
  have hb4 : DLALSteps (.appLin fn (encodeDLALNat 0))
      (appChainDLAL succNatDLAL n (encodeDLALNat 0)) := by
    have hs : substLin0 (encodeDLALNat 0) (appChainDLAL succNatDLAL n (.var 0)) =
        appChainDLAL succNatDLAL n (encodeDLALNat 0) :=
      substLin_appChainDLAL (encodeDLALNat 0) succNatDLAL hsuc_l (.var 0) n
    exact hs ▸ .single (.step0 .betaLin)
  have hchain : ∀ k : Nat,
      DLALSteps (appChainDLAL succNatDLAL k (encodeDLALNat 0)) (encodeDLALNat k) := by
    intro k
    induction k with
    | zero => exact .refl _
    | succ k ih => exact (dlalSteps_appLinR ih).trans (succNatDLAL_red k)
  exact ((hb1.trans (hb2.trans hb3)).trans (dlalSteps_paraBody (hb4.trans (hchain n))))

/-- Closed `DLAL` depth raiser `raiseNatParaDLAL a k : §^a (NatDLAL 1) ⊸ §^{a + k} (NatDLAL 1)`. -/
def raiseNatParaDLAL (a : Nat) : Nat → DLALTerm
  | 0 => idDLAL (paraIter a (NatDLAL 1))
  | k + 1 =>
      .lamLin (paraIter a (NatDLAL 1))
        (.appLin (liftParaFun (NatDLAL 1) (.para (NatDLAL 1)) raiseNatPara1DLAL (a + k))
          (.appLin (raiseNatParaDLAL a k) (.var 0)))

/-- `raiseNatParaDLAL a k` has closed linear type `§^a (NatDLAL 1) ⊸ §^{a + k} (NatDLAL 1)`. -/
theorem raiseNatParaDLAL_hasType (a : Nat) :
    ∀ k : Nat, HasDLALType [] [] (raiseNatParaDLAL a k)
      (.lolli (paraIter a (NatDLAL 1)) (paraIter (a + k) (NatDLAL 1)))
  | 0 => idDLAL_hasType _
  | k + 1 => by
      refine .lamLin ?_
      have h1 := HasDLALType.appLin (.cons (.right _) .nil)
        (HasDLALType.weaken_empty (Γ := []) (Δ := [none]) (raiseNatParaDLAL_hasType a k))
        (@HasDLALType.var [] [some (paraIter a (NatDLAL 1))] 0 (paraIter a (NatDLAL 1)) rfl)
      have h2 := HasDLALType.appLin (.cons (.right _) .nil)
        (HasDLALType.weaken_empty (Γ := []) (Δ := [none])
          (liftParaFun_hasType raiseNatPara1DLAL_hasType (a + k))) h1
      change HasDLALType [] [some (paraIter a (NatDLAL 1))] _
        (paraIter (a + k) (paraIter 1 (NatDLAL 1))) at h2
      rwa [paraIter_add, Nat.add_assoc] at h2

/-- `raiseNatParaDLAL a k` preserves `encodeDLALNat n` while raising modal depth by `k`. -/
theorem raiseNatParaDLAL_red (a : Nat) :
    ∀ (k n : Nat) {t : DLALTerm},
      DLALSteps t (paraIterTerm a (encodeDLALNat n)) →
      DLALSteps (.appLin (raiseNatParaDLAL a k) t) (paraIterTerm (a + k) (encodeDLALNat n))
  | 0, _, _, ht => (idDLAL_red _ _).trans ht
  | k + 1, n, t, ht => by
      let lf := liftParaFun (NatDLAL 1) (.para (NatDLAL 1)) raiseNatPara1DLAL (a + k)
      have hlf_l := (closed_scoped (liftParaFun_hasType raiseNatPara1DLAL_hasType (a + k))).1
      have hrw_l := (closed_scoped (raiseNatParaDLAL_hasType a k)).1
      have hn_l := (scoped_encodeDLALNat n).1
      have hsub : substLin0 t (.appLin lf (.appLin (raiseNatParaDLAL a k) (.var 0))) =
          .appLin lf (.appLin (raiseNatParaDLAL a k) t) := by
        dsimp only [substLin0]
        rw [substLin_appLin_eq, substLin_appLin_eq, substLin_zero hlf_l, substLin_zero hrw_l]
        rfl
      have hb1 : DLALSteps (.appLin (raiseNatParaDLAL a (k + 1)) t)
          (substLin0 t (.appLin lf (.appLin (raiseNatParaDLAL a k) (.var 0)))) :=
        Star.single (.step0 .betaLin)
      rw [hsub] at hb1
      have ih := raiseNatParaDLAL_red a k n ht
      have h2 := liftParaFun_paraIter (d := a + k) (k := 1) raiseNatPara1DLAL_hasType
        hn_l hn_l ih (raiseNatPara1DLAL_red n)
      rw [Nat.add_assoc] at h2
      exact hb1.trans h2

/-- Closed `DLAL` cell-bit prepender `consBitCellDLAL : StepFnTyDLAL WordDLAL`, dispatching
on `SymDLAL` to prepend `some b` bits onto `WordDLAL` and skip `none`. -/
def consBitCellDLAL : DLALTerm :=
  finCaseClosedDLAL 3 (.lolli WordDLAL WordDLAL) fun i =>
    if i = 0 then idDLAL WordDLAL else if i = 1 then consBitDLAL false else consBitDLAL true

/-- `consBitCellDLAL` has closed type `StepFnTyDLAL WordDLAL`. -/
theorem consBitCellDLAL_hasType :
    HasDLALType [] [] consBitCellDLAL (StepFnTyDLAL WordDLAL) :=
  finCaseClosedDLAL_hasType 3 (.lolli WordDLAL WordDLAL) _ fun i _ => by
    split_ifs
    · exact idDLAL_hasType WordDLAL
    · exact consBitDLAL_hasType false
    · exact consBitDLAL_hasType true

private theorem consBitCellDLAL_red (s : BinaryMachine.Symbol) (w : Word) {sTerm wTerm : DLALTerm}
    (hs : DLALSteps sTerm (symValDLAL s)) (hw : DLALSteps wTerm (encodeDLALWord w)) :
    DLALSteps (.appLin (.appLin consBitCellDLAL sTerm) wTerm)
      (encodeDLALWord (s.toList ++ w)) := by
  have hbr_sc : ∀ i < max 1 3, linScoped 0 (if i = 0 then idDLAL WordDLAL
      else if i = 1 then consBitDLAL false else consBitDLAL true) = true := by
    intro i _
    split_ifs
    · exact (closed_scoped (idDLAL_hasType WordDLAL)).1
    · exact (closed_scoped (consBitDLAL_hasType false)).1
    · exact (closed_scoped (consBitDLAL_hasType true)).1
  have hr1 : DLALSteps (.appLin consBitCellDLAL sTerm)
      (if symToNatDLAL s = 0 then idDLAL WordDLAL
        else if symToNatDLAL s = 1 then consBitDLAL false else consBitDLAL true) :=
    (dlalSteps_appLinR hs).trans
      (finCaseClosedDLAL_red 3 (symToNatDLAL s) (.lolli WordDLAL WordDLAL) _
        (by simpa using symToNatDLAL_lt s) hbr_sc)
  cases s with
  | none =>
      exact (dlalSteps_appLinL hr1).trans ((idDLAL_red WordDLAL wTerm).trans hw)
  | some b =>
      cases b with
      | false =>
          exact (dlalSteps_appLinL hr1).trans
            ((dlalSteps_appLinR hw).trans (consBitDLAL_red false w))
      | true =>
          exact (dlalSteps_appLinL hr1).trans
            ((dlalSteps_appLinR hw).trans (consBitDLAL_red true w))

private theorem representsStackDLAL_consBitCell {xs : Word} {stk : DLALTerm}
    {ss : List BinaryMachine.Symbol}
    (hstk : RepresentsStackDLAL (fun f => f = consBitCellDLAL) ss stk) :
    DLALSteps (.appLin stk (encodeDLALWord xs)) (encodeDLALWord (ss.filterMap id ++ xs)) := by
  let Inv : List BinaryMachine.Symbol → DLALTerm → Prop :=
    fun ys u => DLALSteps u (encodeDLALWord (ys.filterMap id ++ xs))
  have hstep : ∀ f s ys u, f = consBitCellDLAL → linScoped 0 f = true → impScoped 0 f = true →
      Inv ys u → Inv (s :: ys) (.appLin (.appLin f (symValDLAL s)) u) := by
    intro f s ys u hf _ _ hu
    subst hf
    have heq : (s :: ys).filterMap id ++ xs = s.toList ++ (ys.filterMap id ++ xs) := by
      cases s <;> simp
    dsimp only [Inv]
    rw [heq]
    exact consBitCellDLAL_red s (ys.filterMap id ++ xs) (.refl _) hu
  have hw_sc := closed_scoped (encodeDLALWord_hasType xs)
  obtain ⟨v, hv, htv⟩ := hstk.2.2 Inv hstep (encodeDLALWord xs) hw_sc.1 hw_sc.2 (.refl _)
  exact htv.trans hv

/-- Closed `DLAL` extraction continuation
`extractContDLAL Q : ContDLAL Q WordDLAL WordDLAL` evaluating `tL (tR (tO (encodeDLALWord [])))`
while affinely dropping head symbol and state. -/
def extractContDLAL (Q : Nat) : DLALTerm :=
  let W := DLALType.lolli WordDLAL WordDLAL
  wrapLinLams [W, W, W, symDLALTy, finDLALTy (max 1 Q)]
    (.appLin (.var 4) (.appLin (.var 3) (.appLin (.var 2) (encodeDLALWord []))))

/-- `extractContDLAL Q` has closed type `ContDLAL Q WordDLAL WordDLAL`. -/
theorem extractContDLAL_hasType (Q : Nat) :
    HasDLALType [] [] (extractContDLAL Q) (ContDLAL Q WordDLAL WordDLAL) := by
  let W := DLALType.lolli WordDLAL WordDLAL
  let Δ₅ : LinCtx := [some (finDLALTy (max 1 Q)), some symDLALTy, some W, some W, some W]
  have hlen : Δ₅.length = 5 := rfl
  refine .lamLin (.lamLin (.lamLin (.lamLin (.lamLin ?_))))
  change HasDLALType [] Δ₅ _ WordDLAL
  have hv := fun i (hi : i < 5) =>
    hasDLALType_mask_var ([] : ImpCtx) Δ₅ (· == i) i
      (match i with | 0 => finDLALTy (max 1 Q) | 1 => symDLALTy | _ => W)
      (by rcases i with _ | _ | _ | _ | _ | n <;> first | rfl | omega)
      (by simp)
  have hsp : ∀ (m₁ m₂ : Nat → Bool) {u v : DLALTerm} {X Y : DLALType},
      (∀ i < 5, m₁ i = true → m₂ i = false) →
      HasDLALType [] (maskLinCtx Δ₅ m₁) u (.lolli X Y) →
      HasDLALType [] (maskLinCtx Δ₅ m₂) v X →
      HasDLALType [] (maskLinCtx Δ₅ (fun i => m₁ i || m₂ i)) (.appLin u v) Y :=
    fun m₁ m₂ _ _ _ _ hd hu hv' =>
      .appLin (ctxSplit_mask_len Δ₅ 5 hlen m₁ m₂ (fun i => m₁ i || m₂ i) hd (fun _ _ => rfl)) hu hv'
  have hnil : HasDLALType [] (maskLinCtx Δ₅ (fun _ => false)) (encodeDLALWord []) WordDLAL :=
    hasDLALType_mask_closed (encodeDLALWord_hasType [])
  have h2 := hsp _ _ (by decide) (hv 2 (by decide)) hnil
  have h3 := hsp _ _ (by decide) (hv 3 (by decide)) h2
  have h4 := hsp _ _ (by decide) (hv 4 (by decide)) h3
  have hw := hasDLALType_weakenLin.1 h4
    (linWeaken_mask_mono_len Δ₅ 5 hlen _ (fun _ => true) (fun _ _ _ => rfl))
  rwa [maskLinCtx_allTrue] at hw

/-- Closed `DLAL` configuration extractor
`extractWordConfigDLAL Q : ConfigDLAL Q ⊸ §WordDLAL` evaluating to normal form
`paraWordDLAL 1 (extractConfigBits st)`. -/
def extractWordConfigDLAL (Q : Nat) : DLALTerm :=
  .lamLin (ConfigDLAL Q)
    (.appLin (.appImp (.tApp (.tApp (.var 0) WordDLAL) WordDLAL) none consBitCellDLAL)
      (.para [] (extractContDLAL Q)))

/-- `extractWordConfigDLAL Q` has closed linear type `ConfigDLAL Q ⊸ §WordDLAL`. -/
theorem extractWordConfigDLAL_hasType (Q : Nat) :
    HasDLALType [] [] (extractWordConfigDLAL Q) (.lolli (ConfigDLAL Q) (.para WordDLAL)) := by
  refine .lamLin ?_
  have hcfg : HasDLALType [] [some (ConfigDLAL Q)] (.tApp (.tApp (.var 0) WordDLAL) WordDLAL)
      (.imp (StepFnTyDLAL WordDLAL) (.lolli (.para (ContDLAL Q WordDLAL WordDLAL))
        (.para WordDLAL))) := by
    have hv := @HasDLALType.var [] [some (ConfigDLAL Q)] 0 (ConfigDLAL Q) rfl
    have hta := HasDLALType.tApp hv (B := WordDLAL)
    have hty1 : substTyTop WordDLAL (.forallTy (.imp (StepFnTyDLAL (.tvar 1))
          (.lolli (.para (ContDLAL Q (.tvar 1) (.tvar 0))) (.para (.tvar 0))))) =
        .forallTy (.imp (StepFnTyDLAL WordDLAL)
          (.lolli (.para (ContDLAL Q WordDLAL (.tvar 0))) (.para (.tvar 0)))) := by
      simp only [substTyTop, substTy, liftTySubst, substTy_stepFnTyDLAL, substTy_contDLAL,
        tyShift_wordDLAL]
    rw [hty1] at hta
    have htb := HasDLALType.tApp hta (B := WordDLAL)
    have hty2 : substTyTop WordDLAL (.imp (StepFnTyDLAL WordDLAL)
          (.lolli (.para (ContDLAL Q WordDLAL (.tvar 0))) (.para (.tvar 0)))) =
        .imp (StepFnTyDLAL WordDLAL)
          (.lolli (.para (ContDLAL Q WordDLAL WordDLAL)) (.para WordDLAL)) := by
      change DLALType.imp (substTy (fun | 0 => WordDLAL | k + 1 => .tvar k)
          (StepFnTyDLAL WordDLAL))
        (.lolli (.para (substTy (fun | 0 => WordDLAL | k + 1 => .tvar k)
            (ContDLAL Q WordDLAL (.tvar 0))))
          (.para (substTy (fun | 0 => WordDLAL | k + 1 => .tvar k) (.tvar 0)))) = _
      simp only [substTy_stepFnTyDLAL, substTy_contDLAL, substTy_wordDLAL, substTy]
    rwa [hty2] at htb
  have hcb := HasDLALType.appImp hcfg (.closed consBitCellDLAL_hasType)
  exact .appLin (.cons (.left _) .nil) hcb
    (HasDLALType.weaken_empty (.para .nil (extractContDLAL_hasType Q)))

/-- Exact extraction theorem `extractWordConfigDLAL Q cfg →* paraWordDLAL 1 (extractConfigBits st)`
when `RepresentsConfigDLAL Q st cfg`. -/
theorem extractWordConfigDLAL_spec {Q : Nat} {st : ConfigState} {cfg : DLALTerm}
    (hcfg : RepresentsConfigDLAL Q st cfg) :
    DLALSteps (.appLin (extractWordConfigDLAL Q) cfg)
      (paraWordDLAL 1 (extractConfigBits st)) := by
  have hcb_sc := closed_scoped consBitCellDLAL_hasType
  have hek_sc := closed_scoped (extractContDLAL_hasType Q)
  have hsub1 : substLin0 cfg
      (.appLin (.appImp (.tApp (.tApp (.var 0) WordDLAL) WordDLAL) none consBitCellDLAL)
        (.para [] (extractContDLAL Q))) =
      .appLin (.appImp (.tApp (.tApp cfg WordDLAL) WordDLAL) none consBitCellDLAL)
        (.para [] (extractContDLAL Q)) := by
    simp only [substLin0, substLin, substLinArgs]
  have hb1 : DLALSteps (.appLin (extractWordConfigDLAL Q) cfg)
      (.appLin (.appImp (.tApp (.tApp cfg WordDLAL) WordDLAL) none consBitCellDLAL)
        (.para [] (extractContDLAL Q))) :=
    hsub1 ▸ .single (.step0 .betaLin)
  let W := DLALType.lolli WordDLAL WordDLAL
  let S5 := [W, W, W, symDLALTy, finDLALTy (max 1 Q)]
  have hw0_sc := closed_scoped (encodeDLALWord_hasType [])
  obtain ⟨r, hr, hres⟩ := hcfg.2.2.2 WordDLAL WordDLAL (fun f => f = consBitCellDLAL)
    (fun v => v = encodeDLALWord (extractConfigBits st))
    (g := consBitCellDLAL) (kBox := .para [] (extractContDLAL Q)) (kBody := extractContDLAL Q)
    hcb_sc.1 hcb_sc.2 rfl (.refl _) hek_sc.1 hek_sc.2
    (fun tL tR tO tH tQ htL htR htO htH_l _ _ htQ_l _ _ => by
      have h1 := appLinArgs_wrapLinLams_redK (As := S5) (args := [tL, tR, tO, tH, tQ])
        (.appLin (.var 4) (.appLin (.var 3) (.appLin (.var 2) (encodeDLALWord [])))) rfl
        (by
          intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;>
            [exact htL.1; exact htR.1; exact htO.1; exact htH_l; exact htQ_l])
      have hsub : substLin (revSlotK [tL, tR, tO, tH, tQ])
          (.appLin (.var 4) (.appLin (.var 3) (.appLin (.var 2) (encodeDLALWord [])))) =
          .appLin tL (.appLin tR (.appLin tO (encodeDLALWord []))) := by
        simp only [substLin, substLin_zero hw0_sc.1, revSlotK]
        rfl
      rw [hsub] at h1
      have hO := representsStackDLAL_consBitCell (xs := []) htO
      rw [List.append_nil] at hO
      have hR := representsStackDLAL_consBitCell (xs := st.2.2.2.2.filterMap id) htR
      have hL := representsStackDLAL_consBitCell
        (xs := st.2.2.2.1.filterMap id ++ st.2.2.2.2.filterMap id) htL
      have hall : DLALSteps (.appLin tL (.appLin tR (.appLin tO (encodeDLALWord []))))
          (encodeDLALWord (extractConfigBits st)) := by
        have hstep1 := dlalSteps_appLinR (f := tR) hO
        have hstep2 := dlalSteps_appLinR (f := tL) (hstep1.trans hR)
        simpa [extractConfigBits, List.append_assoc] using hstep2.trans hL
      exact ⟨encodeDLALWord (extractConfigBits st), h1.trans hall, rfl⟩)
  rw [hres] at hr
  exact hb1.trans hr

/-- Lifted normal-form extraction: if `RepresentsConfigParaDLAL d Q st t`, then
`liftParaFun (ConfigDLAL Q) (.para WordDLAL) (extractWordConfigDLAL Q) d t →*
paraWordDLAL (d + 1) (extractConfigBits st)`. -/
theorem extractWordConfigDLAL_para_red {d Q : Nat} {st : ConfigState} {t : DLALTerm}
    (ht : RepresentsConfigParaDLAL d Q st t) :
    DLALSteps (.appLin (liftParaFun (ConfigDLAL Q) (.para WordDLAL) (extractWordConfigDLAL Q) d) t)
      (paraWordDLAL (d + 1) (extractConfigBits st)) := by
  have hw_l := (closed_scoped (encodeDLALWord_hasType (extractConfigBits st))).1
  have hl := liftParaFun_eval (extractWordConfigDLAL_hasType Q)
    (P := RepresentsConfigDLAL Q st)
    (Q := ParaVal 1 (fun v => v = encodeDLALWord (extractConfigBits st)))
    (fun cfg hcfg_l hcfg => by
      have hext_l := (closed_scoped (extractWordConfigDLAL_hasType Q)).1
      exact paraVal_base (by simp [linScoped, hext_l, hcfg_l])
        (paraVal_back (extractWordConfigDLAL_spec hcfg)
          (by
            change ParaVal 1 (fun v => v = encodeDLALWord (extractConfigBits st))
              (paraIterTerm 1 (encodeDLALWord (extractConfigBits st)))
            exact paraVal_paraIterTerm
              (P := fun v => v = encodeDLALWord (extractConfigBits st)) hw_l rfl 1)))
    d ht
  obtain ⟨v, hred, hv⟩ := paraVal_elim (d + 1) (paraVal_flatten d 1 hl)
  subst hv
  exact hred

end PNP.DualLightAffineLogic

