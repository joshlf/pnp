/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ViSOCanonAlphaCore

/-!
# `ViProof` String-Definition Extensionality Congruence (`vi_substStr_extCong`)

Proves full constructive extensionality congruence for capture-free `SigmaB0StrDef` substitution in
`V0ExtProof` (`v0Ext_of_strDefExtEqForm`, `v0Ext_extStrDef_iff_renameStr`) and `ViProof`
(`vi_substStr_extCong`), enabling witness substitution without rank blowup.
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

/-! ### Section 1D: String-Definition Extensionality Congruence (`vi_substStr_extCong`) -/

/-- Canonical `Σ^B_0` string definition equating to existing string variable `Z` coerced to
declared length `lenT`. -/
def extStrDef (Z : Nat) (lenT : NumTerm) : SigmaB0StrDef :=
  ⟨lenT, 0, .mem (.var 0) Z⟩

/-- Single `Σ^B_0` formula asserting extensional equality between `F₁` and `F₂` (equal lengths
and pointwise bitwise equivalence below `F₁.lenTerm`). -/
def strDefExtEqForm (F₁ F₂ : SigmaB0StrDef) : SigmaB0Form :=
  let x := max F₁.maxVar F₂.maxVar + 1
  .and (.eq F₁.lenTerm F₂.lenTerm)
    (.bAll x F₁.lenTerm
      (.iff (F₁.bitForm.substNum F₁.bitVar (.var x))
            (F₂.bitForm.substNum F₂.bitVar (.var x))))

private theorem sameArithShapeEnv_symm_b0 :
    ∀ {φ₁ φ₂ : SigmaB0Form} {s₁ s₂ : Nat → NumTerm},
      SameArithShapeEnv [] s₁ s₂ φ₁ φ₂ → SameArithShapeEnv [] s₂ s₁ φ₂ φ₁ := by
  intro φ₁
  induction φ₁ with
  | eq _ _ | le _ _ | lt _ _ =>
      intro φ₂ _ _ h; cases φ₂ <;> (dsimp only [SameArithShapeEnv] at h ⊢; try exact False.elim h)
      exact fun ρ L hA => (h ρ L hA).symm
  | mem _ _ =>
      intro φ₂ _ _ h; cases φ₂ <;> (dsimp only [SameArithShapeEnv] at h ⊢; try exact False.elim h)
      exact ⟨h.1.symm, fun ρ L hA => (h.2 ρ L hA).symm⟩
  | const _ =>
      intro φ₂ _ _ h; cases φ₂ <;> (dsimp only [SameArithShapeEnv] at h ⊢; try exact False.elim h)
      exact h.symm
  | neg _ ih =>
      intro φ₂ _ _ h; cases φ₂ <;> (dsimp only [SameArithShapeEnv] at h ⊢; try exact False.elim h)
      exact ih h
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      intro φ₂ _ _ h; cases φ₂ <;> (dsimp only [SameArithShapeEnv] at h ⊢; try exact False.elim h)
      exact ⟨ih1 h.1, ih2 h.2⟩
  | bAll _ _ _ ih | bEx _ _ _ ih =>
      intro φ₂ _ _ h; cases φ₂ <;> (dsimp only [SameArithShapeEnv] at h ⊢; try exact False.elim h)
      exact ⟨fun ρ L hA => (h.1 ρ L hA).symm, fun t => ih (h.2 t)⟩

private theorem sameArithShapeEnv_congr_b0 :
    ∀ {φ₁ φ₂ : SigmaB0Form} {s₁ s₁' s₂ s₂' : Nat → NumTerm},
      (∀ x ≤ φ₁.maxVar, ∀ ρ L, (s₁ x).evalLen ρ L = (s₁' x).evalLen ρ L) →
      (∀ x ≤ φ₂.maxVar, ∀ ρ L, (s₂ x).evalLen ρ L = (s₂' x).evalLen ρ L) →
      SameArithShapeEnv [] s₁ s₂ φ₁ φ₂ → SameArithShapeEnv [] s₁' s₂' φ₁ φ₂ := by
  intro φ₁
  induction φ₁ with
  | eq a₁ b₁ | le a₁ b₁ | lt a₁ b₁ =>
      intro φ₂ s₁ s₁' s₂ s₂' h1 h2 h
      cases φ₂ <;> (dsimp only [SameArithShapeEnv] at h ⊢; try exact False.elim h)
      rename_i a₂ b₂
      intro ρ L hA
      have ha1 := SecondOrderPSpaceExpArith.evalLen_congr _ _ L a₁
        fun x hx => h1 x (Nat.le_trans hx (Nat.le_max_left _ _)) ρ L
      have hb1 := SecondOrderPSpaceExpArith.evalLen_congr _ _ L b₁
        fun x hx => h1 x (Nat.le_trans hx (Nat.le_max_right _ _)) ρ L
      have ha2 := SecondOrderPSpaceExpArith.evalLen_congr _ _ L a₂
        fun x hx => h2 x (Nat.le_trans hx (Nat.le_max_left _ _)) ρ L
      have hb2 := SecondOrderPSpaceExpArith.evalLen_congr _ _ L b₂
        fun x hx => h2 x (Nat.le_trans hx (Nat.le_max_right _ _)) ρ L
      dsimp only [evalSub] at ha1 hb1 ha2 hb2 ⊢
      rw [← ha1, ← hb1, ← ha2, ← hb2]; exact h ρ L hA
  | mem t₁ _ =>
      intro φ₂ s₁ s₁' s₂ s₂' h1 h2 h
      cases φ₂ <;> (dsimp only [SameArithShapeEnv] at h ⊢; try exact False.elim h)
      refine ⟨h.1, fun ρ L hA => ?_⟩
      dsimp only [evalSub]
      rw [← SecondOrderPSpaceExpArith.evalLen_congr _ _ L t₁ (fun x hx => h1 x hx ρ L),
        ← SecondOrderPSpaceExpArith.evalLen_congr _ _ L _ (fun x hx => h2 x hx ρ L)]
      exact h.2 ρ L hA
  | const _ =>
      intro φ₂ _ _ _ _ _ _ h
      cases φ₂ <;> (dsimp only [SameArithShapeEnv] at h ⊢; try exact False.elim h)
      exact h
  | neg _ ih =>
      intro φ₂ s₁ s₁' s₂ s₂' h1 h2 h
      cases φ₂ <;> (dsimp only [SameArithShapeEnv] at h ⊢; try exact False.elim h)
      exact ih h1 h2 h
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      intro φ₂ s₁ s₁' s₂ s₂' h1 h2 h
      cases φ₂ <;> (dsimp only [SameArithShapeEnv] at h ⊢; try exact False.elim h)
      exact ⟨ih1 (fun x hx => h1 x (Nat.le_trans hx (Nat.le_max_left _ _)))
          (fun x hx => h2 x (Nat.le_trans hx (Nat.le_max_left _ _))) h.1,
        ih2 (fun x hx => h1 x (Nat.le_trans hx (Nat.le_max_right _ _)))
          (fun x hx => h2 x (Nat.le_trans hx (Nat.le_max_right _ _))) h.2⟩
  | bAll x₁ b₁ _ ih | bEx x₁ b₁ _ ih =>
      intro φ₂ s₁ s₁' s₂ s₂' h1 h2 h
      cases φ₂ <;> (dsimp only [SameArithShapeEnv] at h ⊢; try exact False.elim h)
      rename_i x₂ b₂ φ₂
      refine ⟨fun ρ L hA => ?_, fun t => ih ?_ ?_ (h.2 t)⟩
      · dsimp only [evalSub]
        rw [← SecondOrderPSpaceExpArith.evalLen_congr _ _ L b₁ (fun x hx =>
              h1 x (Nat.le_trans hx (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))) ρ L),
          ← SecondOrderPSpaceExpArith.evalLen_congr _ _ L b₂ (fun x hx =>
              h2 x (Nat.le_trans hx (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))) ρ L)]
        exact h.1 ρ L hA
      · intro x hx ρ L
        by_cases hxx : x = x₁
        · subst hxx; simp
        · rw [updateEnv_ne _ _ hxx, updateEnv_ne _ _ hxx]
          exact h1 x (Nat.le_trans hx (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) ρ L
      · intro x hx ρ L
        by_cases hxx : x = x₂
        · subst hxx; simp
        · rw [updateEnv_ne _ _ hxx, updateEnv_ne _ _ hxx]
          exact h2 x (Nat.le_trans hx (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) ρ L

private theorem sameArithShapeEnv_freshen_left_b0 :
    ∀ (φ₁ φ₂ : SigmaB0Form) (ren : Nat → Nat) (next : Nat) (s₁ s₂ : Nat → NumTerm),
      (∀ x ≤ φ₁.maxVar, ren x < next) →
      SameArithShapeEnv [] (fun x => s₁ (ren x)) s₂ φ₁ φ₂ →
      SameArithShapeEnv [] s₁ s₂ (φ₁.freshen ren next).1 φ₂ := by
  intro φ₁
  induction φ₁ with
  | eq a₁ b₁ | le a₁ b₁ | lt a₁ b₁ =>
      intro φ₂ ren _ s₁ s₂ _ h
      cases φ₂ <;>
        (dsimp only [SigmaB0Form.freshen, SameArithShapeEnv, evalSub] at h ⊢; try exact False.elim h)
      intro ρ L hA
      rw [NumTerm.evalLen_mapVar ren _ _ L a₁ (fun _ _ => rfl),
        NumTerm.evalLen_mapVar ren _ _ L b₁ (fun _ _ => rfl)]
      exact h ρ L hA
  | mem t₁ _ =>
      intro φ₂ ren _ s₁ s₂ _ h
      cases φ₂ <;>
        (dsimp only [SigmaB0Form.freshen, SameArithShapeEnv, evalSub] at h ⊢; try exact False.elim h)
      refine ⟨h.1, fun ρ L hA => ?_⟩
      rw [NumTerm.evalLen_mapVar ren _ _ L t₁ (fun _ _ => rfl)]; exact h.2 ρ L hA
  | const _ =>
      intro φ₂ _ _ _ _ _ h
      cases φ₂ <;> (dsimp only [SigmaB0Form.freshen, SameArithShapeEnv] at h ⊢; try exact False.elim h)
      exact h
  | neg _ ih =>
      intro φ₂ ren next s₁ s₂ hlt h
      cases φ₂ <;> (dsimp only [SigmaB0Form.freshen, SameArithShapeEnv] at h ⊢; try exact False.elim h)
      exact ih _ ren next s₁ s₂ hlt h
  | and φ₁ _ ih1 ih2 | or φ₁ _ ih1 ih2 =>
      intro φ₂ ren next s₁ s₂ hlt h
      cases φ₂ <;> (dsimp only [SigmaB0Form.freshen, SameArithShapeEnv] at h ⊢; try exact False.elim h)
      exact ⟨ih1 _ ren next s₁ s₂ (fun x hx => hlt x (Nat.le_trans hx (Nat.le_max_left _ _))) h.1,
        ih2 _ ren (φ₁.freshen ren next).2 s₁ s₂
          (fun x hx => Nat.lt_of_lt_of_le (hlt x (Nat.le_trans hx (Nat.le_max_right _ _)))
            (φ₁.freshen_le_snd ren next)) h.2⟩
  | bAll x₁ b₁ _ ih | bEx x₁ b₁ _ ih =>
      intro φ₂ ren next s₁ s₂ hlt h
      cases φ₂ <;> (dsimp only [SigmaB0Form.freshen, SameArithShapeEnv] at h ⊢; try exact False.elim h)
      rename_i x₂ b₂ φ₂
      refine ⟨fun ρ L hA => ?_, fun t => ih φ₂ (updateEnv ren x₁ next) (next + 1)
        (updateEnv s₁ next t) (updateEnv s₂ x₂ t) ?_
        (sameArithShapeEnv_congr_b0 ?_ (fun _ _ _ _ => rfl) (h.2 t))⟩
      · dsimp only [evalSub]; rw [NumTerm.evalLen_mapVar ren _ _ L b₁ (fun _ _ => rfl)]; exact h.1 ρ L hA
      · intro y hy
        by_cases hyx : y = x₁
        · subst hyx; rw [updateEnv_same]; exact Nat.lt_succ_self next
        · rw [updateEnv_ne _ _ hyx]
          exact Nat.lt_succ_of_lt (hlt y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _)
            (Nat.le_max_right _ _))))
      · intro y hy ρ L
        by_cases hyx : y = x₁
        · subst hyx; simp
        · have hne : ren y ≠ next := Nat.ne_of_lt (hlt y
            (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
          simp [updateEnv, hyx, hne]

private theorem sameArithShapeEnv_substNumRaw_left_gen (x : Nat) (s r : NumTerm) :
    ∀ (φ₁ φ₂ : SigmaB0Form) (s₁ s₂ : Nat → NumTerm),
      φ₁.boundVarsGe (s.maxVar + 1) →
      (∀ ρ L, evalSub s₁ ρ L s = r.evalLen ρ L) →
      SameArithShapeEnv [] (updateEnv s₁ x r) s₂ φ₁ φ₂ →
      SameArithShapeEnv [] s₁ s₂ (φ₁.substNumRaw x s) φ₂ := by
  intro φ₁
  induction φ₁ with
  | eq a₁ b₁ | le a₁ b₁ | lt a₁ b₁ =>
      intro φ₂ s₁ s₂ _ heval h
      cases φ₂ <;>
        (dsimp only [SigmaB0Form.substNumRaw, SameArithShapeEnv, evalSub] at h ⊢; try exact False.elim h)
      intro ρ L _
      have hupd : (fun y => (updateEnv s₁ x r y).evalLen ρ L) =
          updateEnv (fun y => (s₁ y).evalLen ρ L) x
            (s.evalLen (fun y => (s₁ y).evalLen ρ L) L) := by
        funext y
        by_cases hy : y = x
        · subst hy
          have hs := heval ρ L
          dsimp only [evalSub] at hs
          simp [updateEnv, hs]
        · simp [updateEnv, hy]
      have hrw := h ρ L (fun _ hm => by cases hm)
      rw [NumTerm.evalLen_substNum, NumTerm.evalLen_substNum, ← hupd]
      exact hrw
  | mem t₁ _ =>
      intro φ₂ s₁ s₂ _ heval h
      cases φ₂ <;>
        (dsimp only [SigmaB0Form.substNumRaw, SameArithShapeEnv, evalSub] at h ⊢; try exact False.elim h)
      refine ⟨h.1, fun ρ L _ => ?_⟩
      have hupd : (fun y => (updateEnv s₁ x r y).evalLen ρ L) =
          updateEnv (fun y => (s₁ y).evalLen ρ L) x
            (s.evalLen (fun y => (s₁ y).evalLen ρ L) L) := by
        funext y
        by_cases hy : y = x
        · subst hy
          have hs := heval ρ L
          dsimp only [evalSub] at hs
          simp [updateEnv, hs]
        · simp [updateEnv, hy]
      have hrw := h.2 ρ L (fun _ hm => by cases hm)
      rw [NumTerm.evalLen_substNum, ← hupd]
      exact hrw
  | const _ =>
      intro φ₂ _ _ _ _ h
      cases φ₂ <;> (dsimp only [SigmaB0Form.substNumRaw, SameArithShapeEnv] at h ⊢; try exact False.elim h)
      exact h
  | neg _ ih =>
      intro φ₂ s₁ s₂ hbv heval h
      cases φ₂ <;> (dsimp only [SigmaB0Form.substNumRaw, SameArithShapeEnv] at h ⊢; try exact False.elim h)
      exact ih _ s₁ s₂ hbv heval h
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      intro φ₂ s₁ s₂ hbv heval h
      cases φ₂ <;> (dsimp only [SigmaB0Form.substNumRaw, SameArithShapeEnv] at h ⊢; try exact False.elim h)
      exact ⟨ih1 _ s₁ s₂ hbv.1 heval h.1, ih2 _ s₁ s₂ hbv.2 heval h.2⟩
  | bAll y₁ b₁ _ ih | bEx y₁ b₁ _ ih =>
      intro φ₂ s₁ s₂ hbv heval h
      cases φ₂ <;> (dsimp only [SigmaB0Form.substNumRaw, SameArithShapeEnv] at h ⊢; try exact False.elim h)
      rename_i y₂ b₂ φ₂
      have hbEq : ∀ ρ L, evalSub s₁ ρ L (b₁.substNum x s) = evalSub (updateEnv s₁ x r) ρ L b₁ := by
        intro ρ L
        have hupd : (fun y => (updateEnv s₁ x r y).evalLen ρ L) =
            updateEnv (fun y => (s₁ y).evalLen ρ L) x
              (s.evalLen (fun y => (s₁ y).evalLen ρ L) L) := by
          funext y
          by_cases hy : y = x
          · subst hy
            have hs := heval ρ L
            dsimp only [evalSub] at hs
            simp [updateEnv, hs]
          · simp [updateEnv, hy]
        dsimp only [evalSub]; rw [NumTerm.evalLen_substNum, ← hupd]
      by_cases hyx : y₁ = x
      · subst hyx; simp only [↓reduceIte]
        refine ⟨fun ρ L hA => by rw [hbEq]; exact h.1 ρ L hA, fun t => ?_⟩
        exact sameArithShapeEnv_congr_b0
          (fun z _ ρ L => by by_cases hz : z = y₁ <;> simp [updateEnv, hz])
          (fun _ _ _ _ => rfl) (h.2 t)
      · simp only [hyx, ↓reduceIte]
        have hy₁_gt : s.maxVar < y₁ := by have := hbv.1; omega
        refine ⟨fun ρ L hA => by rw [hbEq]; exact h.1 ρ L hA, fun t => ?_⟩
        refine ih φ₂ (updateEnv s₁ y₁ t) (updateEnv s₂ y₂ t) hbv.2 ?_ ?_
        · intro ρ L
          have hcongr : evalSub (updateEnv s₁ y₁ t) ρ L s = evalSub s₁ ρ L s :=
            SecondOrderPSpaceExpArith.evalLen_congr _ _ L s fun z hz => by
              have hne : z ≠ y₁ := Nat.ne_of_lt (Nat.lt_of_le_of_lt hz hy₁_gt)
              simp [updateEnv, hne]
          rw [hcongr, heval ρ L]
        · exact sameArithShapeEnv_congr_b0
            (fun z _ ρ L => by
              by_cases hzy : z = y₁
              · subst hzy; simp [updateEnv, hyx]
              · by_cases hzx : z = x <;> simp [updateEnv, hzy, hzx, Ne.symm hyx])
            (fun _ _ _ _ => rfl) (h.2 t)

private theorem sameArithShapeEnv_substNum_left_gen (x : Nat) (s r : NumTerm)
    (φ₁ φ₂ : SigmaB0Form) (s₁ s₂ : Nat → NumTerm)
    (heval : ∀ ρ L, evalSub s₁ ρ L s = r.evalLen ρ L)
    (h : SameArithShapeEnv [] (updateEnv s₁ x r) s₂ φ₁ φ₂) :
    SameArithShapeEnv [] s₁ s₂ (φ₁.substNum x s) φ₂ := by
  dsimp only [SigmaB0Form.substNum]
  let next := max φ₁.maxVar s.maxVar + 1
  have hbv : (φ₁.freshen id next).1.boundVarsGe (s.maxVar + 1) :=
    boundVarsGe_mono (by dsimp only [next]; omega) _ (φ₁.freshen_boundVarsGe id next)
  exact sameArithShapeEnv_substNumRaw_left_gen x s r (φ₁.freshen id next).1 φ₂ s₁ s₂ hbv heval
    (sameArithShapeEnv_freshen_left_b0 φ₁ φ₂ id next (updateEnv s₁ x r) s₂
      (fun y hy => by dsimp only [id, next]; omega) h)

private theorem sameArithShapeEnv_bitSubstVar (F : SigmaB0StrDef) (x : Nat) (s : NumTerm)
    (hx : F.maxVar < x) :
    SameArithShapeEnv [] (updateEnv NumTerm.var x s) NumTerm.var
      (F.bitForm.substNum F.bitVar (.var x)) (F.bitForm.substNum F.bitVar s) := by
  refine sameArithShapeEnv_substNum_left_gen F.bitVar (.var x) s F.bitForm _ _ _
    (fun ρ L => by simp [evalSub, NumTerm.evalLen, updateEnv_same]) ?_
  refine sameArithShapeEnv_symm_b0 (sameArithShapeEnv_substNum_left F.bitVar s F.bitForm F.bitForm _ ?_)
  refine sameArithShapeEnv_self [] F.bitForm _ _ fun y hy ρ L _ => ?_
  by_cases hyb : y = F.bitVar
  · subst hyb; simp [updateEnv_same]
  · have hyx : y ≠ x := by dsimp [SigmaB0StrDef.maxVar] at hx; omega
    simp [updateEnv_ne _ _ hyb, updateEnv_ne _ _ hyx]

/-- `V0ExtProof` lifting extensional equivalence `strDefExtEqForm F₁ F₂` to any `Σ^B_0` formula
substitution `(φ.substStr Y F₁).iff (φ.substStr Y F₂)`. -/
def v0Ext_of_strDefExtEqForm (Y : Nat) (F₁ F₂ : SigmaB0StrDef) (φ : SigmaB0Form) :
    V0ExtProof [strDefExtEqForm F₁ F₂] [(φ.substStr Y F₁).iff (φ.substStr Y F₂)] := by
  let x := max F₁.maxVar F₂.maxVar + 1
  let ψ := (F₁.bitForm.substNum F₁.bitVar (.var x)).iff (F₂.bitForm.substNum F₂.bitVar (.var x))
  have hLen : V0ExtProof [strDefExtEqForm F₁ F₂] [.eq F₁.lenTerm F₂.lenTerm] :=
    .andL₁ (.eq F₁.lenTerm F₂.lenTerm) (.bAll x F₁.lenTerm ψ) (.ax (.eq F₁.lenTerm F₂.lenTerm))
  have hBit : ∀ s : NumTerm, V0ExtProof [.lt s F₁.lenTerm, strDefExtEqForm F₁ F₂]
      [(F₁.bitForm.substNum F₁.bitVar s).iff (F₂.bitForm.substNum F₂.bitVar s)] := by
    intro s
    have h1 : V0ExtProof [.lt s F₁.lenTerm, .bAll x F₁.lenTerm ψ] [ψ.substNum x s] :=
      .bAllL x F₁.lenTerm s ψ (.ax (ψ.substNum x s))
    have h1b : V0ExtProof [.bAll x F₁.lenTerm ψ, .lt s F₁.lenTerm, strDefExtEqForm F₁ F₂]
        [ψ.substNum x s] :=
      v0W h1 (by v0mem) (fun _ h => h)
    have hLHS : V0ExtProof [.lt s F₁.lenTerm, strDefExtEqForm F₁ F₂] [.bAll x F₁.lenTerm ψ] :=
      v0W (.andL₂ (.eq F₁.lenTerm F₂.lenTerm) (.bAll x F₁.lenTerm ψ) (.ax (.bAll x F₁.lenTerm ψ)))
        (by v0mem) (fun _ h => h)
    have h2 : V0ExtProof [.lt s F₁.lenTerm, strDefExtEqForm F₁ F₂] [ψ.substNum x s] :=
      v0Cut1 (.bAll x F₁.lenTerm ψ) hLHS h1b
    have hm1 := sameArithShapeEnv_bitSubstVar F₁ x s (by dsimp [x]; omega)
    have hm2 := sameArithShapeEnv_bitSubstVar F₂ x s (by dsimp [x]; omega)
    have hShape : SameArithShapeEnv [] NumTerm.var NumTerm.var (ψ.substNum x s)
        ((F₁.bitForm.substNum F₁.bitVar s).iff (F₂.bitForm.substNum F₂.bitVar s)) := by
      refine sameArithShapeEnv_substNum_left x s ψ
        ((F₁.bitForm.substNum F₁.bitVar s).iff (F₂.bitForm.substNum F₂.bitVar s)) NumTerm.var ?_
      dsimp only [ψ, SigmaB0Form.iff, SigmaB0Form.imp]
      exact ⟨⟨hm1, hm2⟩, ⟨hm2, hm1⟩⟩
    exact v0Cut1 (ψ.substNum x s) h2
      (v0W (v0ShapeEq _ _ hShape).1 (by v0mem) (fun _ h => h))
  exact v0Ext_substStr_extCong Y F₁ F₂ [strDefExtEqForm F₁ F₂] hLen hBit φ

private theorem numTerm_substStrLen_len (W U : Nat) :
    ∀ t : NumTerm, t.substStrLen W (.len U) = numTermRenameStr W U t
  | .var _ | .zero | .one => rfl
  | .len Z => by
      dsimp only [NumTerm.substStrLen, numTermRenameStr]
      by_cases h : Z = W <;> simp [h]
  | .add a b => by
      dsimp only [NumTerm.substStrLen, numTermRenameStr]
      rw [numTerm_substStrLen_len W U a, numTerm_substStrLen_len W U b]
  | .mul a b => by
      dsimp only [NumTerm.substStrLen, numTermRenameStr]
      rw [numTerm_substStrLen_len W U a, numTerm_substStrLen_len W U b]

private theorem b0_mem_extStrDefLen_substNum (U : Nat) (t : NumTerm) :
    (SigmaB0Form.mem (.var 0) U).substNum 0 t = .mem t U := by
  dsimp only [SigmaB0Form.substNum]
  simp [SigmaB0Form.freshen, NumTerm.mapVar, SigmaB0Form.substNumRaw, NumTerm.substNum]

private theorem numTerm_substStrLen_len_substNumVar (W U x z : Nat) :
    ∀ t : NumTerm, (t.substStrLen W (.len U)).substNum x (.var z) =
      (t.substNum x (.var z)).substStrLen W (.len U)
  | .var y => by
      by_cases h : y = x <;> simp [NumTerm.substStrLen, NumTerm.substNum, h]
  | .zero | .one => rfl
  | .len Z => by
      dsimp only [NumTerm.substStrLen, NumTerm.substNum]
      by_cases h : Z = W <;> simp [h, NumTerm.substNum, NumTerm.substStrLen]
  | .add a b => by
      simp only [NumTerm.substStrLen, NumTerm.substNum,
        numTerm_substStrLen_len_substNumVar W U x z a,
        numTerm_substStrLen_len_substNumVar W U x z b]
  | .mul a b => by
      simp only [NumTerm.substStrLen, NumTerm.substNum,
        numTerm_substStrLen_len_substNumVar W U x z a,
        numTerm_substStrLen_len_substNumVar W U x z b]

private theorem toSOCanonNum_renameStr_compat (W U : Nat) :
    ∀ (t₁ t₂ : NumTerm) (envN₁ envN₂ : Nat → Option Nat),
      toSOCanonNum envN₁ (fun _ => none) t₁ = toSOCanonNum envN₂ (fun _ => none) t₂ →
      toSOCanonNum envN₁ (fun _ => none) (numTermRenameStr W U t₁) =
        toSOCanonNum envN₂ (fun _ => none) (numTermRenameStr W U t₂)
  | .var x, t₂, eN1, eN2, h => by
      cases t₂ with
      | var y =>
          dsimp only [toSOCanonNum] at h
          cases h1 : eN1 x <;> cases h2 : eN2 y <;> simp only [h1, h2] at h
          · cases h; simp [numTermRenameStr, toSOCanonNum, h1, h2]
          · cases h
          · cases h
          · cases h; simp [numTermRenameStr, toSOCanonNum, h1, h2]
      | _ =>
          dsimp only [toSOCanonNum] at h
          cases h1 : eN1 x <;> simp [h1] at h
  | .zero, t₂, _, eN2, h => by
      cases t₂ with
      | zero => rfl
      | var y => dsimp only [toSOCanonNum] at h; cases h2 : eN2 y <;> simp [h2] at h
      | _ => cases h
  | .one, t₂, _, eN2, h => by
      cases t₂ with
      | one => rfl
      | var y => dsimp only [toSOCanonNum] at h; cases h2 : eN2 y <;> simp [h2] at h
      | _ => cases h
  | .len Z, t₂, _, eN2, h => by
      cases t₂ with
      | len Z₂ =>
          dsimp only [toSOCanonNum] at h
          simp only [SOCanonNum.sfvar.injEq] at h; subst h; rfl
      | var y => dsimp only [toSOCanonNum] at h; cases h2 : eN2 y <;> simp [h2] at h
      | _ => cases h
  | .add a₁ b₁, t₂, eN1, eN2, h => by
      cases t₂ with
      | add a₂ b₂ =>
          dsimp only [toSOCanonNum] at h
          simp only [SOCanonNum.add.injEq] at h
          simp only [numTermRenameStr, toSOCanonNum]
          rw [toSOCanonNum_renameStr_compat W U a₁ a₂ eN1 eN2 h.1,
            toSOCanonNum_renameStr_compat W U b₁ b₂ eN1 eN2 h.2]
      | var y => dsimp only [toSOCanonNum] at h; cases h2 : eN2 y <;> simp [h2] at h
      | _ => cases h
  | .mul a₁ b₁, t₂, eN1, eN2, h => by
      cases t₂ with
      | mul a₂ b₂ =>
          dsimp only [toSOCanonNum] at h
          simp only [SOCanonNum.mul.injEq] at h
          simp only [numTermRenameStr, toSOCanonNum]
          rw [toSOCanonNum_renameStr_compat W U a₁ a₂ eN1 eN2 h.1,
            toSOCanonNum_renameStr_compat W U b₁ b₂ eN1 eN2 h.2]
      | var y => dsimp only [toSOCanonNum] at h; cases h2 : eN2 y <;> simp [h2] at h
      | _ => cases h

private theorem toSOCanonB0_extLen_substStrRaw (W U : Nat) :
    ∀ (φ₁ φ₂ : SigmaB0Form) (envN₁ envN₂ : Nat → Option Nat),
      toSOCanonB0 envN₁ (fun _ => none) φ₁ = toSOCanonB0 envN₂ (fun _ => none) φ₂ →
      toSOCanonB0 envN₁ (fun _ => none) (φ₁.substStrRaw W (extStrDef U (.len U))) =
        toSOCanonB0 envN₂ (fun _ => none) (φ₂.substStrRaw W (extStrDef U (.len U))) := by
  intro φ₁
  induction φ₁ with
  | eq a₁ b₁ =>
      intro φ₂ eN1 eN2 h
      cases φ₂ <;> simp only [toSOCanonB0] at h <;> try contradiction
      rename_i a₂ b₂; simp only [SOCanonB0.eq.injEq] at h
      simp only [SigmaB0Form.substStrRaw, extStrDef, numTerm_substStrLen_len, toSOCanonB0,
        SOCanonB0.eq.injEq]
      exact ⟨toSOCanonNum_renameStr_compat W U a₁ a₂ eN1 eN2 h.1,
        toSOCanonNum_renameStr_compat W U b₁ b₂ eN1 eN2 h.2⟩
  | le a₁ b₁ =>
      intro φ₂ eN1 eN2 h
      cases φ₂ <;> simp only [toSOCanonB0] at h <;> try contradiction
      rename_i a₂ b₂; simp only [SOCanonB0.le.injEq] at h
      simp only [SigmaB0Form.substStrRaw, extStrDef, numTerm_substStrLen_len, toSOCanonB0,
        SOCanonB0.le.injEq]
      exact ⟨toSOCanonNum_renameStr_compat W U a₁ a₂ eN1 eN2 h.1,
        toSOCanonNum_renameStr_compat W U b₁ b₂ eN1 eN2 h.2⟩
  | lt a₁ b₁ =>
      intro φ₂ eN1 eN2 h
      cases φ₂ <;> simp only [toSOCanonB0] at h <;> try contradiction
      rename_i a₂ b₂; simp only [SOCanonB0.lt.injEq] at h
      simp only [SigmaB0Form.substStrRaw, extStrDef, numTerm_substStrLen_len, toSOCanonB0,
        SOCanonB0.lt.injEq]
      exact ⟨toSOCanonNum_renameStr_compat W U a₁ a₂ eN1 eN2 h.1,
        toSOCanonNum_renameStr_compat W U b₁ b₂ eN1 eN2 h.2⟩
  | mem t₁ Z₁ =>
      intro φ₂ eN1 eN2 h
      cases φ₂ <;> simp only [toSOCanonB0] at h <;> try contradiction
      rename_i t₂ Z₂; simp only [SOCanonB0.mem.injEq] at h
      rcases h with ⟨ht, _, rfl⟩
      have ht' := toSOCanonNum_renameStr_compat W U t₁ t₂ eN1 eN2 ht
      dsimp only [SigmaB0Form.substStrRaw, extStrDef]
      rw [numTerm_substStrLen_len, numTerm_substStrLen_len]
      by_cases hZW : Z₁ = W
      · simp only [hZW, ↓reduceIte, b0_mem_extStrDefLen_substNum, toSOCanonB0, toSOCanonNum, ht']
      · simp only [hZW, ↓reduceIte, toSOCanonB0, ht']
  | const c₁ =>
      intro φ₂ _ _ h; cases φ₂ <;> simp only [toSOCanonB0] at h <;> try contradiction
      simp only [SOCanonB0.const.injEq] at h; subst h; rfl
  | neg _ ih =>
      intro φ₂ eN1 eN2 h; cases φ₂ <;> simp only [toSOCanonB0] at h <;> try contradiction
      simp only [SOCanonB0.neg.injEq] at h
      exact congrArg SOCanonB0.neg (ih _ eN1 eN2 h)
  | and _ _ ih1 ih2 =>
      intro φ₂ eN1 eN2 h; cases φ₂ <;> simp only [toSOCanonB0] at h <;> try contradiction
      simp only [SOCanonB0.and.injEq] at h
      exact congrArg₂ SOCanonB0.and (ih1 _ eN1 eN2 h.1) (ih2 _ eN1 eN2 h.2)
  | or _ _ ih1 ih2 =>
      intro φ₂ eN1 eN2 h; cases φ₂ <;> simp only [toSOCanonB0] at h <;> try contradiction
      simp only [SOCanonB0.or.injEq] at h
      exact congrArg₂ SOCanonB0.or (ih1 _ eN1 eN2 h.1) (ih2 _ eN1 eN2 h.2)
  | bAll x₁ b₁ _ ih =>
      intro φ₂ eN1 eN2 h; cases φ₂ <;> simp only [toSOCanonB0] at h <;> try contradiction
      rename_i x₂ b₂ φ₂; simp only [SOCanonB0.bAll.injEq] at h
      dsimp only [SigmaB0Form.substStrRaw, extStrDef, toSOCanonB0]
      rw [numTerm_substStrLen_len, numTerm_substStrLen_len]
      exact congrArg₂ SOCanonB0.bAll (toSOCanonNum_renameStr_compat W U b₁ b₂ eN1 eN2 h.1)
        (ih φ₂ (pushDBEnv x₁ eN1) (pushDBEnv x₂ eN2) h.2)
  | bEx x₁ b₁ _ ih =>
      intro φ₂ eN1 eN2 h; cases φ₂ <;> simp only [toSOCanonB0] at h <;> try contradiction
      rename_i x₂ b₂ φ₂; simp only [SOCanonB0.bEx.injEq] at h
      dsimp only [SigmaB0Form.substStrRaw, extStrDef, toSOCanonB0]
      rw [numTerm_substStrLen_len, numTerm_substStrLen_len]
      exact congrArg₂ SOCanonB0.bEx (toSOCanonNum_renameStr_compat W U b₁ b₂ eN1 eN2 h.1)
        (ih φ₂ (pushDBEnv x₁ eN1) (pushDBEnv x₂ eN2) h.2)

private theorem toSOCanonB0_renameStr_compat (W U : Nat) :
    ∀ (φ₁ φ₂ : SigmaB0Form) (envN₁ envN₂ : Nat → Option Nat),
      toSOCanonB0 envN₁ (fun _ => none) φ₁ = toSOCanonB0 envN₂ (fun _ => none) φ₂ →
      toSOCanonB0 envN₁ (fun _ => none) (sigmaB0RenameStr W U φ₁) =
        toSOCanonB0 envN₂ (fun _ => none) (sigmaB0RenameStr W U φ₂) := by
  intro φ₁
  induction φ₁ with
  | eq _ _ =>
      intro φ₂ eN1 eN2 h; cases φ₂ <;> simp only [toSOCanonB0] at h <;> try contradiction
      simp only [SOCanonB0.eq.injEq] at h; simp only [sigmaB0RenameStr, toSOCanonB0]
      exact congrArg₂ SOCanonB0.eq (toSOCanonNum_renameStr_compat W U _ _ eN1 eN2 h.1)
        (toSOCanonNum_renameStr_compat W U _ _ eN1 eN2 h.2)
  | le _ _ =>
      intro φ₂ eN1 eN2 h; cases φ₂ <;> simp only [toSOCanonB0] at h <;> try contradiction
      simp only [SOCanonB0.le.injEq] at h; simp only [sigmaB0RenameStr, toSOCanonB0]
      exact congrArg₂ SOCanonB0.le (toSOCanonNum_renameStr_compat W U _ _ eN1 eN2 h.1)
        (toSOCanonNum_renameStr_compat W U _ _ eN1 eN2 h.2)
  | lt _ _ =>
      intro φ₂ eN1 eN2 h; cases φ₂ <;> simp only [toSOCanonB0] at h <;> try contradiction
      simp only [SOCanonB0.lt.injEq] at h; simp only [sigmaB0RenameStr, toSOCanonB0]
      exact congrArg₂ SOCanonB0.lt (toSOCanonNum_renameStr_compat W U _ _ eN1 eN2 h.1)
        (toSOCanonNum_renameStr_compat W U _ _ eN1 eN2 h.2)
  | mem _ _ =>
      intro φ₂ eN1 eN2 h; cases φ₂ <;> simp only [toSOCanonB0] at h <;> try contradiction
      simp only [SOCanonB0.mem.injEq] at h; rcases h with ⟨ht, _, rfl⟩
      simp only [sigmaB0RenameStr, toSOCanonB0]
      exact congrArg (fun a => SOCanonB0.mem a none _)
        (toSOCanonNum_renameStr_compat W U _ _ eN1 eN2 ht)
  | const _ =>
      intro φ₂ _ _ h; cases φ₂ <;> simp only [toSOCanonB0] at h <;> try contradiction
      simp only [SOCanonB0.const.injEq] at h; subst h; rfl
  | neg _ ih =>
      intro φ₂ eN1 eN2 h; cases φ₂ <;> simp only [toSOCanonB0] at h <;> try contradiction
      simp only [SOCanonB0.neg.injEq] at h
      exact congrArg SOCanonB0.neg (ih _ eN1 eN2 h)
  | and _ _ ih1 ih2 =>
      intro φ₂ eN1 eN2 h; cases φ₂ <;> simp only [toSOCanonB0] at h <;> try contradiction
      simp only [SOCanonB0.and.injEq] at h
      exact congrArg₂ SOCanonB0.and (ih1 _ eN1 eN2 h.1) (ih2 _ eN1 eN2 h.2)
  | or _ _ ih1 ih2 =>
      intro φ₂ eN1 eN2 h; cases φ₂ <;> simp only [toSOCanonB0] at h <;> try contradiction
      simp only [SOCanonB0.or.injEq] at h
      exact congrArg₂ SOCanonB0.or (ih1 _ eN1 eN2 h.1) (ih2 _ eN1 eN2 h.2)
  | bAll x₁ _ _ ih =>
      intro φ₂ eN1 eN2 h; cases φ₂ <;> simp only [toSOCanonB0] at h <;> try contradiction
      rename_i x₂ _ _; simp only [SOCanonB0.bAll.injEq] at h
      simp only [sigmaB0RenameStr, toSOCanonB0]
      exact congrArg₂ SOCanonB0.bAll (toSOCanonNum_renameStr_compat W U _ _ eN1 eN2 h.1)
        (ih _ (pushDBEnv x₁ eN1) (pushDBEnv x₂ eN2) h.2)
  | bEx x₁ _ _ ih =>
      intro φ₂ eN1 eN2 h; cases φ₂ <;> simp only [toSOCanonB0] at h <;> try contradiction
      rename_i x₂ _ _; simp only [SOCanonB0.bEx.injEq] at h
      simp only [sigmaB0RenameStr, toSOCanonB0]
      exact congrArg₂ SOCanonB0.bEx (toSOCanonNum_renameStr_compat W U _ _ eN1 eN2 h.1)
        (ih _ (pushDBEnv x₁ eN1) (pushDBEnv x₂ eN2) h.2)

private theorem b0_substStrRaw_extLen_substNumRaw (W U x z : Nat) :
    ∀ φ : SigmaB0Form,
      (φ.substStrRaw W (extStrDef U (.len U))).substNumRaw x (.var z) =
        (φ.substNumRaw x (.var z)).substStrRaw W (extStrDef U (.len U))
  | .eq a b => by
      simp only [SigmaB0Form.substStrRaw, extStrDef, SigmaB0Form.substNumRaw,
        numTerm_substStrLen_len_substNumVar]
  | .le a b => by
      simp only [SigmaB0Form.substStrRaw, extStrDef, SigmaB0Form.substNumRaw,
        numTerm_substStrLen_len_substNumVar]
  | .lt a b => by
      simp only [SigmaB0Form.substStrRaw, extStrDef, SigmaB0Form.substNumRaw,
        numTerm_substStrLen_len_substNumVar]
  | .mem t Z => by
      dsimp only [SigmaB0Form.substStrRaw, extStrDef, SigmaB0Form.substNumRaw]
      by_cases hZW : Z = W
      · simp only [hZW, ↓reduceIte, SigmaB0Form.substNumRaw,
          b0_mem_extStrDefLen_substNum, numTerm_substStrLen_len_substNumVar]
        rfl
      · simp only [hZW, ↓reduceIte, SigmaB0Form.substNumRaw, numTerm_substStrLen_len_substNumVar]
  | .const _ => rfl
  | .neg φ => congrArg SigmaB0Form.neg (b0_substStrRaw_extLen_substNumRaw W U x z φ)
  | .and φ ψ => by
      dsimp only [SigmaB0Form.substStrRaw, SigmaB0Form.substNumRaw]
      rw [b0_substStrRaw_extLen_substNumRaw W U x z φ,
        b0_substStrRaw_extLen_substNumRaw W U x z ψ]
  | .or φ ψ => by
      dsimp only [SigmaB0Form.substStrRaw, SigmaB0Form.substNumRaw]
      rw [b0_substStrRaw_extLen_substNumRaw W U x z φ,
        b0_substStrRaw_extLen_substNumRaw W U x z ψ]
  | .bAll y b φ => by
      dsimp only [SigmaB0Form.substStrRaw, SigmaB0Form.substNumRaw]
      by_cases hyx : y = x
      · simp only [hyx, ↓reduceIte, SigmaB0Form.substStrRaw, extStrDef,
          numTerm_substStrLen_len_substNumVar]
      · simp only [hyx, ↓reduceIte, SigmaB0Form.substStrRaw,
          b0_substStrRaw_extLen_substNumRaw W U x z φ]
        dsimp only [extStrDef]
        rw [numTerm_substStrLen_len_substNumVar]
  | .bEx y b φ => by
      dsimp only [SigmaB0Form.substStrRaw, SigmaB0Form.substNumRaw]
      by_cases hyx : y = x
      · simp only [hyx, ↓reduceIte, SigmaB0Form.substStrRaw, extStrDef,
          numTerm_substStrLen_len_substNumVar]
      · simp only [hyx, ↓reduceIte, SigmaB0Form.substStrRaw,
          b0_substStrRaw_extLen_substNumRaw W U x z φ]
        dsimp only [extStrDef]
        rw [numTerm_substStrLen_len_substNumVar]

private theorem b0_freshen_canon_push (x z : Nat) (φ : SigmaB0Form) (hz : φ.maxVar < z)
    (hx : x < z + 1) :
    toSOCanonB0 (pushDBEnv x (fun _ => none)) (fun _ => none) (φ.freshen id (z + 1)).1 =
      toSOCanonB0 (pushDBEnv x (fun _ => none)) (fun _ => none) φ := by
  refine toSOCanonB0_freshen φ id (z + 1) (pushDBEnv x (fun _ => none))
    (pushDBEnv x (fun _ => none)) (fun _ => none)
    (fun y hy => by dsimp only [id]; omega)
    (fun y _ => ⟨rfl, fun _ => rfl⟩)
    (fun y k hk => by
      by_cases hyx : y = x
      · subst hyx; exact hx
      · simp [pushDBEnv, hyx] at hk)

private theorem b0SubstNumRaw_extLen_iff_substNum (W U x z : Nat) (φ : SigmaB0Form)
    (hb : φ.boundVarsGe (z + 1)) :
    toSOCanonB0 (fun _ => none) (fun _ => none)
        ((φ.substStrRaw W (extStrDef U (.len U))).substNum x (.var z)) =
      toSOCanonB0 (fun _ => none) (fun _ => none)
        ((φ.substNumRaw x (.var z)).substStrRaw W (extStrDef U (.len U))) := by
  have hbv' : (φ.substStrRaw W (extStrDef U (.len U))).boundVarsGe (z + 1) := by
    induction φ with
    | eq _ _ | le _ _ | lt _ _ | const _ => exact True.intro
    | mem t Z => by_cases h : Z = W <;> simp [SigmaB0Form.substStrRaw, h, SigmaB0Form.boundVarsGe,
        extStrDef, b0_mem_extStrDefLen_substNum]
    | neg _ ih => exact ih hb
    | and _ _ ih1 ih2 | or _ _ ih1 ih2 => exact ⟨ih1 hb.1, ih2 hb.2⟩
    | bAll _ _ _ ih | bEx _ _ _ ih => exact ⟨hb.1, ih hb.2⟩
  rw [toSOCanonB0_substNum_open_push, ← toSOCanonB0_substNumRaw_open_push x z _ hbv',
    b0_substStrRaw_extLen_substNumRaw]

private theorem b0_substNumRaw_renameStr_canon (W U x z : Nat) (φ : SigmaB0Form)
    (hb : φ.boundVarsGe (z + 1)) :
    toSOCanonB0 (fun _ => none) (fun _ => none) ((sigmaB0RenameStr W U φ).substNum x (.var z)) =
      toSOCanonB0 (fun _ => none) (fun _ => none)
        (sigmaB0RenameStr W U (φ.substNumRaw x (.var z))) := by
  have hbv' : (sigmaB0RenameStr W U φ).boundVarsGe (z + 1) := by
    induction φ with
    | eq _ _ | le _ _ | lt _ _ | mem _ _ | const _ => exact True.intro
    | neg _ ih => exact ih hb
    | and _ _ ih1 ih2 | or _ _ ih1 ih2 => exact ⟨ih1 hb.1, ih2 hb.2⟩
    | bAll _ _ _ ih | bEx _ _ _ ih => exact ⟨hb.1, ih hb.2⟩
  have hcomm : ∀ a : SigmaB0Form,
      (sigmaB0RenameStr W U a).substNumRaw x (.var z) =
        sigmaB0RenameStr W U (a.substNumRaw x (.var z)) := by
    intro a; induction a with
    | eq _ _ | le _ _ | lt _ _ | mem _ _ =>
        simp only [sigmaB0RenameStr, SigmaB0Form.substNumRaw]
        have ht : ∀ t : NumTerm,
            (numTermRenameStr W U t).substNum x (.var z) =
              numTermRenameStr W U (t.substNum x (.var z)) := by
          intro t; induction t with
          | var y => by_cases h : y = x <;> simp [numTermRenameStr, NumTerm.substNum, h]
          | zero | one | len _ => rfl
          | add _ _ ih1 ih2 => simp [numTermRenameStr, NumTerm.substNum, ih1, ih2]
          | mul _ _ ih1 ih2 => simp [numTermRenameStr, NumTerm.substNum, ih1, ih2]
        simp only [ht]
    | const _ => rfl
    | neg _ ih => simp [sigmaB0RenameStr, SigmaB0Form.substNumRaw, ih]
    | and _ _ ih1 ih2 => simp [sigmaB0RenameStr, SigmaB0Form.substNumRaw, ih1, ih2]
    | or _ _ ih1 ih2 => simp [sigmaB0RenameStr, SigmaB0Form.substNumRaw, ih1, ih2]
    | bAll y b _ ih | bEx y b _ ih =>
        dsimp only [sigmaB0RenameStr, SigmaB0Form.substNumRaw]
        have ht : (numTermRenameStr W U b).substNum x (.var z) =
            numTermRenameStr W U (b.substNum x (.var z)) := by
          induction b with
          | var v => by_cases h : v = x <;> simp [numTermRenameStr, NumTerm.substNum, h]
          | zero | one | len _ => rfl
          | add _ _ ih1 ih2 => simp [numTermRenameStr, NumTerm.substNum, ih1, ih2]
          | mul _ _ ih1 ih2 => simp [numTermRenameStr, NumTerm.substNum, ih1, ih2]
        by_cases hyx : y = x <;> simp [hyx, sigmaB0RenameStr, ht, ih]
  rw [toSOCanonB0_substNum_open_push, ← toSOCanonB0_substNumRaw_open_push x z _ hbv', hcomm]

private def v0Ext_of_b0Canon {φ₁ φ₂ : SigmaB0Form}
    (h : toSOCanonB0 (fun _ => none) (fun _ => none) φ₁ =
      toSOCanonB0 (fun _ => none) (fun _ => none) φ₂) :
    V0ExtProof [φ₁] [φ₂] :=
  (v0ShapeEq φ₁ φ₂ (b0Canon_eq_implies_sameArithShape φ₁ φ₂ (fun _ => none) (fun _ => none)
    NumTerm.var NumTerm.var h (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ hm => by simp at hm))).1

private def b0Depth : SigmaB0Form → Nat
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => 0
  | .neg φ => 1 + b0Depth φ
  | .and φ ψ | .or φ ψ => 1 + max (b0Depth φ) (b0Depth ψ)
  | .bAll _ _ φ | .bEx _ _ φ => 1 + b0Depth φ

private theorem b0_substNumRaw_depth (x : Nat) (s : NumTerm) :
    ∀ a : SigmaB0Form, b0Depth (a.substNumRaw x s) = b0Depth a
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => rfl
  | .neg a => congrArg (1 + ·) (b0_substNumRaw_depth x s a)
  | .and a b | .or a b => by
      dsimp only [SigmaB0Form.substNumRaw, b0Depth]
      rw [b0_substNumRaw_depth x s a, b0_substNumRaw_depth x s b]
  | .bAll y _ a | .bEx y _ a => by
      dsimp only [SigmaB0Form.substNumRaw, b0Depth]
      by_cases hy : y = x <;> simp [hy, b0_substNumRaw_depth x s a]

private theorem b0_freshen_depth (ren : Nat → Nat) :
    ∀ (a : SigmaB0Form) (m : Nat), b0Depth (a.freshen ren m).1 = b0Depth a
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => rfl
  | .neg a, m => congrArg (1 + ·) (b0_freshen_depth ren a m)
  | .and a b, m | .or a b, m => by
      dsimp only [SigmaB0Form.freshen, b0Depth]
      rw [b0_freshen_depth ren a m, b0_freshen_depth ren b _]
  | .bAll x _ a, m | .bEx x _ a, m =>
      congrArg (1 + ·) (b0_freshen_depth (updateEnv ren x m) a (m + 1))

private def v0Ext_extStrDefLen_raw (W U : Nat) :
    ∀ (n : Nat) (φ : SigmaB0Form), b0Depth φ ≤ n →
      V0ExtProof [φ.substStrRaw W (extStrDef U (.len U))] [sigmaB0RenameStr W U φ] ×
      V0ExtProof [sigmaB0RenameStr W U φ] [φ.substStrRaw W (extStrDef U (.len U))]
  | 0, φ, hqd => by
      cases φ with
      | eq _ _ | le _ _ | lt _ _ =>
          simp only [SigmaB0Form.substStrRaw, extStrDef, sigmaB0RenameStr, numTerm_substStrLen_len]
          exact ⟨.ax _, .ax _⟩
      | mem t Z =>
          dsimp only [SigmaB0Form.substStrRaw, extStrDef, sigmaB0RenameStr]
          rw [numTerm_substStrLen_len]
          by_cases hZW : Z = W
          · simp only [hZW, ↓reduceIte, b0_mem_extStrDefLen_substNum]
            exact ⟨.andL₂ _ _ (.ax _),
              .andR _ _ (.basicMemLtLen (numTermRenameStr W U t) U) (.ax _)⟩
          · simp only [hZW, ↓reduceIte]; exact ⟨.ax _, .ax _⟩
      | const _ => exact ⟨.ax _, .ax _⟩
      | neg _ | and _ _ | or _ _ | bAll _ _ _ | bEx _ _ _ =>
          dsimp only [b0Depth] at hqd; omega
  | n + 1, φ, hqd => by
      let stepBody (x z : Nat) (ψ : SigmaB0Form) (hq : b0Depth ψ ≤ n)
          (hz : ψ.maxVar < z) (hxz : x < z) :
          V0ExtProof [(ψ.substStrRaw W (extStrDef U (.len U))).substNum x (.var z)]
            [(sigmaB0RenameStr W U ψ).substNum x (.var z)] ×
          V0ExtProof [(sigmaB0RenameStr W U ψ).substNum x (.var z)]
            [(ψ.substStrRaw W (extStrDef U (.len U))).substNum x (.var z)] :=
        let ψ' := (ψ.freshen id (z + 1)).1
        have hqd' : b0Depth (ψ'.substNumRaw x (.var z)) ≤ n := by
          rw [b0_substNumRaw_depth, b0_freshen_depth]; exact hq
        have ih := v0Ext_extStrDefLen_raw W U n (ψ'.substNumRaw x (.var z)) hqd'
        have hbv' : ψ'.boundVarsGe (z + 1) := SigmaB0Form.freshen_boundVarsGe id ψ (z + 1)
        have hpush := b0_freshen_canon_push x z ψ hz (Nat.lt_succ_of_lt hxz)
        have hcan1 : toSOCanonB0 (fun _ => none) (fun _ => none)
              ((ψ.substStrRaw W (extStrDef U (.len U))).substNum x (.var z)) =
            toSOCanonB0 (fun _ => none) (fun _ => none)
              ((ψ'.substNumRaw x (.var z)).substStrRaw W (extStrDef U (.len U))) := by
          have hsub := toSOCanonB0_extLen_substStrRaw W U ψ ψ'
            (pushDBEnv x (fun _ => none)) (pushDBEnv x (fun _ => none)) hpush.symm
          have hA := b0SubstNumRaw_extLen_iff_substNum W U x z ψ' hbv'
          rw [toSOCanonB0_substNum_open_push, congrArg (openSOCanonB0 z 0) hsub,
            ← toSOCanonB0_substNum_open_push, hA]
        have hcan2 : toSOCanonB0 (fun _ => none) (fun _ => none)
              (sigmaB0RenameStr W U (ψ'.substNumRaw x (.var z))) =
            toSOCanonB0 (fun _ => none) (fun _ => none)
              ((sigmaB0RenameStr W U ψ).substNum x (.var z)) := by
          have hsub := toSOCanonB0_renameStr_compat W U ψ' ψ
            (pushDBEnv x (fun _ => none)) (pushDBEnv x (fun _ => none)) hpush
          have hA := b0_substNumRaw_renameStr_canon W U x z ψ' hbv'
          rw [← hA, toSOCanonB0_substNum_open_push, congrArg (openSOCanonB0 z 0) hsub,
            ← toSOCanonB0_substNum_open_push]
        ⟨v0Cut1 _ (v0Ext_of_b0Canon hcan1)
           (v0W (v0Cut1 _ ih.1 (v0W (v0Ext_of_b0Canon hcan2) (by v0mem) (fun _ h => h)))
             (by v0mem) (fun _ h => h)),
         v0Cut1 _ (v0Ext_of_b0Canon hcan2.symm)
           (v0W (v0Cut1 _ ih.2 (v0W (v0Ext_of_b0Canon hcan1.symm) (by v0mem) (fun _ h => h)))
             (by v0mem) (fun _ h => h))⟩
      cases hφ : φ with
      | eq _ _ | le _ _ | lt _ _ | mem _ _ | const _ =>
          rw [← hφ]; exact v0Ext_extStrDefLen_raw W U 0 φ (by rw [hφ]; exact Nat.le_refl _)
      | neg ψ =>
          rw [hφ] at hqd
          have ih := v0Ext_extStrDefLen_raw W U n ψ (by dsimp [b0Depth] at hqd; omega)
          exact ⟨.negR _ (v0W (.negL _ ih.2) (by v0mem) (fun _ h => h)),
            .negR _ (v0W (.negL _ ih.1) (by v0mem) (fun _ h => h))⟩
      | and ψ₁ ψ₂ =>
          rw [hφ] at hqd
          have ih1 := v0Ext_extStrDefLen_raw W U n ψ₁ (by dsimp [b0Depth] at hqd; omega)
          have ih2 := v0Ext_extStrDefLen_raw W U n ψ₂ (by dsimp [b0Depth] at hqd; omega)
          exact ⟨.andR _ _ (.andL₁ _ _ ih1.1) (.andL₂ _ _ ih2.1),
            .andR _ _ (.andL₁ _ _ ih1.2) (.andL₂ _ _ ih2.2)⟩
      | or ψ₁ ψ₂ =>
          rw [hφ] at hqd
          have ih1 := v0Ext_extStrDefLen_raw W U n ψ₁ (by dsimp [b0Depth] at hqd; omega)
          have ih2 := v0Ext_extStrDefLen_raw W U n ψ₂ (by dsimp [b0Depth] at hqd; omega)
          exact ⟨.orL _ _ (.orR₁ _ _ ih1.1) (.orR₂ _ _ ih2.1),
            .orL _ _ (.orR₁ _ _ ih1.2) (.orR₂ _ _ ih2.2)⟩
      | bAll x b ψ =>
          rw [hφ] at hqd
          dsimp only [SigmaB0Form.substStrRaw, sigmaB0RenameStr, extStrDef]
          rw [numTerm_substStrLen_len]
          let b' := numTermRenameStr W U b
          let z := max (ψ.substStrRaw W (extStrDef U (.len U))).maxVar
            (max (sigmaB0RenameStr W U ψ).maxVar (max ψ.maxVar (max b'.maxVar x))) + 1
          have hsub := stepBody x z ψ (by dsimp [b0Depth] at hqd; omega)
            (by dsimp [z]; omega) (by dsimp [z]; omega)
          exact
            ⟨.bAllR x z b' (sigmaB0RenameStr W U ψ)
              ⟨by dsimp [z, b']; omega, by dsimp [z]; omega,
               fun γ hγ => by
                 rcases List.mem_singleton.mp hγ with rfl
                 dsimp only [SigmaB0Form.maxVar, z, b', extStrDef]; omega,
               (fun _ h => nomatch h)⟩
              (.bAllL x b' (.var z) (ψ.substStrRaw W (extStrDef U (.len U))) hsub.1),
             .bAllR x z b' (ψ.substStrRaw W (extStrDef U (.len U)))
              ⟨by dsimp [z, b']; omega, by dsimp [z]; omega,
               fun γ hγ => by
                 rcases List.mem_singleton.mp hγ with rfl
                 dsimp only [SigmaB0Form.maxVar, z, b', extStrDef]; omega,
               (fun _ h => nomatch h)⟩
              (.bAllL x b' (.var z) (sigmaB0RenameStr W U ψ) hsub.2)⟩
      | bEx x b ψ =>
          rw [hφ] at hqd
          dsimp only [SigmaB0Form.substStrRaw, sigmaB0RenameStr, extStrDef]
          rw [numTerm_substStrLen_len]
          let b' := numTermRenameStr W U b
          let z := max (ψ.substStrRaw W (extStrDef U (.len U))).maxVar
            (max (sigmaB0RenameStr W U ψ).maxVar (max ψ.maxVar (max b'.maxVar x))) + 1
          have hsub := stepBody x z ψ (by dsimp [b0Depth] at hqd; omega)
            (by dsimp [z]; omega) (by dsimp [z]; omega)
          exact
            ⟨.bExL x z b' (ψ.substStrRaw W (extStrDef U (.len U)))
              ⟨by dsimp [z, b']; omega, by dsimp [z]; omega, (fun _ h => nomatch h),
               fun δ hδ => by
                 rcases List.mem_singleton.mp hδ with rfl
                 dsimp only [SigmaB0Form.maxVar, z, b', extStrDef]; omega⟩
              (.bExR x b' (.var z) (sigmaB0RenameStr W U ψ) hsub.1),
             .bExL x z b' (sigmaB0RenameStr W U ψ)
              ⟨by dsimp [z, b']; omega, by dsimp [z]; omega, (fun _ h => nomatch h),
               fun δ hδ => by
                 rcases List.mem_singleton.mp hδ with rfl
                 dsimp only [SigmaB0Form.maxVar, z, b', extStrDef]; omega⟩
              (.bExR x b' (.var z) (ψ.substStrRaw W (extStrDef U (.len U))) hsub.2)⟩

private def v0IffL₁_b0 (a b : SigmaB0Form) :
    V0ExtProof [a.iff b, a] [b] :=
  buildV0ExtTT (v0EnvOf [a, b]) 2 [.iff (.atom 0) (.atom 1), .atom 0] [.atom 1] rfl

private def v0IffL₂_b0 (a b : SigmaB0Form) :
    V0ExtProof [a.iff b, b] [a] :=
  buildV0ExtTT (v0EnvOf [a, b]) 2 [.iff (.atom 0) (.atom 1), .atom 1] [.atom 0] rfl

/-- `V0ExtProof` showing `(φ.substStr W (extStrDef U lenT)).iff (sigmaB0RenameStr W U φ)` under
`len(U) = lenT`. -/
def v0Ext_extStrDef_iff_renameStr (W U : Nat) (lenT : NumTerm) (φ : SigmaB0Form) :
    V0ExtProof [.eq (.len U) lenT]
      [(φ.substStr W (extStrDef U lenT)).iff (sigmaB0RenameStr W U φ)] := by
  let F₁ := extStrDef U lenT
  let F₂ := extStrDef U (.len U)
  have hLen : V0ExtProof [.eq (.len U) lenT] [.eq F₁.lenTerm F₂.lenTerm] :=
    .basicArith (fun γ h => by
        rcases List.mem_append.mp h with h1 | h2
        · rcases List.mem_singleton.mp h1 with rfl; rfl
        · rcases List.mem_singleton.mp h2 with rfl; rfl)
      fun ρ L hA => ⟨_, List.mem_cons_self, by
        have heq := of_decide_eq_true (hA _ List.mem_cons_self)
        exact decide_eq_true heq.symm⟩
  have hBit : ∀ s : NumTerm, V0ExtProof [.lt s F₁.lenTerm, .eq (.len U) lenT]
      [(F₁.bitForm.substNum F₁.bitVar s).iff (F₂.bitForm.substNum F₂.bitVar s)] := fun s =>
    v0IffR _ _ (v0W (.ax _) (by v0mem) (by v0mem)) (v0W (.ax _) (by v0mem) (by v0mem))
  have hExt := v0Ext_substStr_extCong W F₁ F₂ [.eq (.len U) lenT] hLen hBit φ
  let next := max φ.maxVar F₂.maxVar + 1
  have hF2 : φ.substStr W F₂ = (φ.freshen id next).1.substStrRaw W F₂ := rfl
  have hRaw := v0Ext_extStrDefLen_raw W U (b0Depth (φ.freshen id next).1) (φ.freshen id next).1
    (Nat.le_refl _)
  have hCanRen :
      toSOCanonB0 (fun _ => none) (fun _ => none) (sigmaB0RenameStr W U (φ.freshen id next).1) =
        toSOCanonB0 (fun _ => none) (fun _ => none) (sigmaB0RenameStr W U φ) := by
    refine toSOCanonB0_renameStr_compat W U (φ.freshen id next).1 φ (fun _ => none) (fun _ => none) ?_
    exact toSOCanonB0_freshen φ id next (fun _ => none) (fun _ => none) (fun _ => none)
      (fun y hy => by dsimp only [id, next]; omega) (fun _ _ => ⟨rfl, fun _ => rfl⟩)
      (fun _ _ h => by cases h)
  have hRenF : V0ExtProof [sigmaB0RenameStr W U (φ.freshen id next).1] [sigmaB0RenameStr W U φ] ×
      V0ExtProof [sigmaB0RenameStr W U φ] [sigmaB0RenameStr W U (φ.freshen id next).1] :=
    ⟨v0Ext_of_b0Canon hCanRen, v0Ext_of_b0Canon hCanRen.symm⟩
  have hMid1 : V0ExtProof [φ.substStr W F₂] [sigmaB0RenameStr W U φ] := by
    rw [hF2]; exact v0Cut1 _ hRaw.1 (v0W hRenF.1 (by v0mem) (fun _ h => h))
  have hMid2 : V0ExtProof [sigmaB0RenameStr W U φ] [φ.substStr W F₂] := by
    rw [hF2]; exact v0Cut1 _ hRenF.2 (v0W hRaw.2 (by v0mem) (fun _ h => h))
  refine v0IffR _ _ ?_ ?_
  · exact v0Cut1 _ (v0W hExt (by v0mem) (fun _ h => h))
      (v0Cut1 (φ.substStr W F₂)
        (v0W (v0IffL₁_b0 (φ.substStr W F₁) (φ.substStr W F₂)) (by v0mem) (fun _ h => h))
        (v0W hMid1 (by v0mem) (fun _ h => h)))
  · exact v0Cut1 (φ.substStr W F₂) (v0W hMid2 (by v0mem) (by v0mem))
      (v0Cut1 _ (v0W hExt (by v0mem) (fun _ h => h))
        (v0W (v0IffL₂_b0 (φ.substStr W F₁) (φ.substStr W F₂)) (by v0mem) (fun _ h => h)))

/-! ### Section 1C: `toSOCanon` Bridges for `substStrRaw`, `substStr`, and `renameStr` -/

/-- De-Bruijn lift on `SOCanonNum` when pushing one outer numeric binder. -/
private def liftDBNum : SOCanonNum → SOCanonNum
  | .nbvar k => .nbvar (k + 1)
  | .nfvar x => .nfvar x
  | .sfvar X => .sfvar X
  | .sbvar k => .sbvar k
  | .zero => .zero
  | .one => .one
  | .add a b => .add (liftDBNum a) (liftDBNum b)
  | .mul a b => .mul (liftDBNum a) (liftDBNum b)

private theorem toSOCanonNum_push_lt {t : NumTerm} {next : Nat}
    (ht : t.maxVar < next) (envN envS : Nat → Option Nat) :
    toSOCanonNum (pushDBEnv next envN) envS t = liftDBNum (toSOCanonNum envN envS t) := by
  induction t with
  | var y =>
      dsimp only [NumTerm.maxVar] at ht
      have hne : y ≠ next := by omega
      dsimp only [toSOCanonNum, pushDBEnv]
      simp only [hne, ↓reduceIte]
      cases envN y <;> rfl
  | zero | one => rfl
  | len Z => dsimp only [toSOCanonNum]; cases envS Z <;> rfl
  | add a b iha ihb =>
      dsimp only [NumTerm.maxVar] at ht
      dsimp only [toSOCanonNum, liftDBNum]
      rw [iha (by omega), ihb (by omega)]
  | mul a b iha ihb =>
      dsimp only [NumTerm.maxVar] at ht
      dsimp only [toSOCanonNum, liftDBNum]
      rw [iha (by omega), ihb (by omega)]

private theorem toSOCanonB0_freshen_gt_maxVar :
    ∀ (φ : SigmaB0Form) (ren : Nat → Nat) (next : Nat)
      (envN envN' envS : Nat → Option Nat),
      (∀ y ≤ φ.maxVar, ren y < next) →
      (∀ y ≤ φ.maxVar, envN (ren y) = envN' y) →
      (∀ y ≤ φ.maxVar, envN' y = none → ren y = y) →
      toSOCanonB0 envN envS (φ.freshen ren next).1 = toSOCanonB0 envN' envS φ
  | .eq a b, ren, _, envN, envN', envS, _, hE, hN
  | .le a b, ren, _, envN, envN', envS, _, hE, hN
  | .lt a b, ren, _, envN, envN', envS, _, hE, hN => by
      dsimp only [SigmaB0Form.freshen, toSOCanonB0]
      have ha := toSOCanonNum_mapVar_congr ren a envN envN' envS
        (fun y hy => ⟨hE y (by dsimp [SigmaB0Form.maxVar]; omega),
          hN y (by dsimp [SigmaB0Form.maxVar]; omega)⟩)
      have hb := toSOCanonNum_mapVar_congr ren b envN envN' envS
        (fun y hy => ⟨hE y (by dsimp [SigmaB0Form.maxVar]; omega),
          hN y (by dsimp [SigmaB0Form.maxVar]; omega)⟩)
      rw [ha, hb]
  | .mem t X, ren, _, envN, envN', envS, _, hE, hN => by
      dsimp only [SigmaB0Form.freshen, toSOCanonB0]
      rw [toSOCanonNum_mapVar_congr ren t envN envN' envS (fun y hy => ⟨hE y hy, hN y hy⟩)]
  | .const _, _, _, _, _, _, _, _, _ => rfl
  | .neg φ, ren, next, envN, envN', envS, hlt, hE, hN =>
      congrArg SOCanonB0.neg (toSOCanonB0_freshen_gt_maxVar φ ren next envN envN' envS hlt hE hN)
  | .and φ ψ, ren, next, envN, envN', envS, hlt, hE, hN
  | .or φ ψ, ren, next, envN, envN', envS, hlt, hE, hN => by
      dsimp only [SigmaB0Form.freshen, toSOCanonB0]
      have h1 := toSOCanonB0_freshen_gt_maxVar φ ren next envN envN' envS
        (fun y hy => hlt y (Nat.le_trans hy (Nat.le_max_left _ _)))
        (fun y hy => hE y (Nat.le_trans hy (Nat.le_max_left _ _)))
        (fun y hy => hN y (Nat.le_trans hy (Nat.le_max_left _ _)))
      have h2 := toSOCanonB0_freshen_gt_maxVar ψ ren (φ.freshen ren next).2 envN envN' envS
        (fun y hy => Nat.lt_of_lt_of_le (hlt y (Nat.le_trans hy (Nat.le_max_right _ _)))
          (φ.freshen_le_snd ren next))
        (fun y hy => hE y (Nat.le_trans hy (Nat.le_max_right _ _)))
        (fun y hy => hN y (Nat.le_trans hy (Nat.le_max_right _ _)))
      rw [h1, h2]
  | .bAll x b φ, ren, next, envN, envN', envS, hlt, hE, hN
  | .bEx x b φ, ren, next, envN, envN', envS, hlt, hE, hN => by
      dsimp only [SigmaB0Form.freshen, toSOCanonB0]
      have hb := toSOCanonNum_mapVar_congr ren b envN envN' envS
        (fun y hy => ⟨hE y (by dsimp [SigmaB0Form.maxVar]; omega),
          hN y (by dsimp [SigmaB0Form.maxVar]; omega)⟩)
      have hφ := toSOCanonB0_freshen_gt_maxVar φ (updateEnv ren x next) (next + 1)
        (pushDBEnv next envN) (pushDBEnv x envN') envS
        (fun y hy => by
          by_cases hyx : y = x
          · subst hyx; rw [updateEnv_same]; exact Nat.lt_succ_self next
          · rw [updateEnv_ne _ _ hyx]
            exact Nat.lt_succ_of_lt (hlt y (by dsimp [SigmaB0Form.maxVar]; omega)))
        (fun y hy => by
          by_cases hyx : y = x
          · subst hyx; simp [updateEnv_same, pushDBEnv]
          · rw [updateEnv_ne _ _ hyx]
            have hne : ren y ≠ next := Nat.ne_of_lt (hlt y (by dsimp [SigmaB0Form.maxVar]; omega))
            simp only [pushDBEnv, hne, hyx, ↓reduceIte]
            rw [hE y (by dsimp [SigmaB0Form.maxVar]; omega)])
        (fun y hy hn => by
          by_cases hyx : y = x
          · subst hyx; simp [pushDBEnv] at hn
          · rw [updateEnv_ne _ _ hyx]
            simp only [pushDBEnv, hyx, ↓reduceIte] at hn
            have hn' : envN' y = none := by cases h0 : envN' y <;> simp [h0] at hn; rfl
            exact hN y (by dsimp [SigmaB0Form.maxVar]; omega) hn')
      rw [hb, hφ]
where
  toSOCanonNum_mapVar_congr (ren : Nat → Nat) :
      ∀ (t : NumTerm) (envN envN' envS : Nat → Option Nat),
        (∀ y ≤ t.maxVar, envN (ren y) = envN' y ∧ (envN' y = none → ren y = y)) →
        toSOCanonNum envN envS (t.mapVar ren) = toSOCanonNum envN' envS t
    | .var y, envN, envN', _, h => by
        dsimp only [NumTerm.mapVar, toSOCanonNum]
        have ⟨hE, hN⟩ := h y (Nat.le_refl _)
        rw [hE]
        cases h2 : envN' y with
        | none => simp [hN h2]
        | some _ => rfl
    | .zero, _, _, _, _ | .one, _, _, _, _ => rfl
    | .len _, _, _, _, _ => rfl
    | .add a b, envN, envN', envS, h => by
        dsimp only [NumTerm.mapVar, toSOCanonNum]
        rw [toSOCanonNum_mapVar_congr ren a envN envN' envS
            (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))),
          toSOCanonNum_mapVar_congr ren b envN envN' envS
            (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))]
    | .mul a b, envN, envN', envS, h => by
        dsimp only [NumTerm.mapVar, toSOCanonNum]
        rw [toSOCanonNum_mapVar_congr ren a envN envN' envS
            (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))),
          toSOCanonNum_mapVar_congr ren b envN envN' envS
            (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))]

private theorem toSOCanonB0_freshen_substNumRaw_congr :
    ∀ (φ : SigmaB0Form) (x : Nat) (t₁ t₂ : NumTerm) (ren₁ ren₂ : Nat → Nat) (next₁ next₂ : Nat)
      (envN₁ envN₂ envS₁ envS₂ : Nat → Option Nat),
      toSOCanonNum envN₁ envS₁ t₁ = toSOCanonNum envN₂ envS₂ t₂ →
      t₁.maxVar < next₁ →
      t₂.maxVar < next₂ →
      x < next₁ →
      x < next₂ →
      (∀ y ≤ φ.maxVar, ren₁ y < next₁ ∧ ren₂ y < next₂) →
      (∀ y ≤ φ.maxVar,
        (envN₁ (ren₁ y) = none ∧ envN₂ (ren₂ y) = none ∧ ren₁ y = y ∧ ren₂ y = y) ∨
        (∃ k, envN₁ (ren₁ y) = some k ∧ envN₂ (ren₂ y) = some k ∧ ren₁ y ≠ x ∧ ren₂ y ≠ x)) →
      (∀ Z ≤ sigmaB0MaxStrVar φ, envS₁ Z = envS₂ Z) →
      toSOCanonB0 envN₁ envS₁ (((φ.freshen ren₁ next₁).1).substNumRaw x t₁) =
        toSOCanonB0 envN₂ envS₂ (((φ.freshen ren₂ next₂).1).substNumRaw x t₂) := by
  have hterm : ∀ (t : NumTerm) (x : Nat) (t₁ t₂ : NumTerm) (ren₁ ren₂ : Nat → Nat)
      (envN₁ envN₂ envS₁ envS₂ : Nat → Option Nat),
      toSOCanonNum envN₁ envS₁ t₁ = toSOCanonNum envN₂ envS₂ t₂ →
      (∀ y ≤ t.maxVar,
        (envN₁ (ren₁ y) = none ∧ envN₂ (ren₂ y) = none ∧ ren₁ y = y ∧ ren₂ y = y) ∨
        (∃ k, envN₁ (ren₁ y) = some k ∧ envN₂ (ren₂ y) = some k ∧ ren₁ y ≠ x ∧ ren₂ y ≠ x)) →
      (∀ Z ≤ numTermMaxStrVar t, envS₁ Z = envS₂ Z) →
      toSOCanonNum envN₁ envS₁ ((t.mapVar ren₁).substNum x t₁) =
        toSOCanonNum envN₂ envS₂ ((t.mapVar ren₂).substNum x t₂) := by
    intro t; induction t with
    | var y =>
        intro x t₁ t₂ ren₁ ren₂ envN₁ envN₂ envS₁ envS₂ ht hY _
        dsimp only [NumTerm.mapVar, NumTerm.substNum]
        rcases hY y (Nat.le_refl _) with ⟨hn1, hn2, hr1, hr2⟩ | ⟨k, hs1, hs2, hne1, hne2⟩
        · rw [hr1, hr2]; rw [hr1] at hn1; rw [hr2] at hn2
          by_cases hyx : y = x
          · simp [hyx, ht]
          · simp [hyx, toSOCanonNum, hn1, hn2]
        · simp [hne1, hne2, toSOCanonNum, hs1, hs2]
    | zero | one => intro _ _ _ _ _ _ _ _ _ _ _ _; rfl
    | len Z =>
        intro _ _ _ _ _ _ _ envS₁ envS₂ _ _ hS
        have hZ := hS Z (by dsimp [numTermMaxStrVar]; omega)
        simp [NumTerm.mapVar, NumTerm.substNum, toSOCanonNum, hZ]
    | add a b iha ihb =>
        intro x t₁ t₂ ren₁ ren₂ envN₁ envN₂ envS₁ envS₂ ht hY hS
        dsimp only [NumTerm.mapVar, NumTerm.substNum, toSOCanonNum]
        rw [iha x t₁ t₂ ren₁ ren₂ envN₁ envN₂ envS₁ envS₂ ht
            (fun y hy => hY y (Nat.le_trans hy (Nat.le_max_left _ _)))
            (fun Z hZ => hS Z (Nat.le_trans hZ (Nat.le_max_left _ _))),
          ihb x t₁ t₂ ren₁ ren₂ envN₁ envN₂ envS₁ envS₂ ht
            (fun y hy => hY y (Nat.le_trans hy (Nat.le_max_right _ _)))
            (fun Z hZ => hS Z (Nat.le_trans hZ (Nat.le_max_right _ _)))]
    | mul a b iha ihb =>
        intro x t₁ t₂ ren₁ ren₂ envN₁ envN₂ envS₁ envS₂ ht hY hS
        dsimp only [NumTerm.mapVar, NumTerm.substNum, toSOCanonNum]
        rw [iha x t₁ t₂ ren₁ ren₂ envN₁ envN₂ envS₁ envS₂ ht
            (fun y hy => hY y (Nat.le_trans hy (Nat.le_max_left _ _)))
            (fun Z hZ => hS Z (Nat.le_trans hZ (Nat.le_max_left _ _))),
          ihb x t₁ t₂ ren₁ ren₂ envN₁ envN₂ envS₁ envS₂ ht
            (fun y hy => hY y (Nat.le_trans hy (Nat.le_max_right _ _)))
            (fun Z hZ => hS Z (Nat.le_trans hZ (Nat.le_max_right _ _)))]
  intro φ; induction φ with
  | eq a b | le a b | lt a b =>
      intro x t₁ t₂ ren₁ ren₂ _ _ envN₁ envN₂ envS₁ envS₂ ht _ _ _ _ _ hY hS
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substNumRaw, toSOCanonB0]
      have ha := hterm a x t₁ t₂ ren₁ ren₂ envN₁ envN₂ envS₁ envS₂ ht
        (fun y hy => hY y (by dsimp [SigmaB0Form.maxVar]; omega))
        (fun Z hZ => hS Z (by dsimp [sigmaB0MaxStrVar]; omega))
      have hb := hterm b x t₁ t₂ ren₁ ren₂ envN₁ envN₂ envS₁ envS₂ ht
        (fun y hy => hY y (by dsimp [SigmaB0Form.maxVar]; omega))
        (fun Z hZ => hS Z (by dsimp [sigmaB0MaxStrVar]; omega))
      rw [ha, hb]
  | mem t Z =>
      intro x t₁ t₂ ren₁ ren₂ _ _ envN₁ envN₂ envS₁ envS₂ ht _ _ _ _ _ hY hS
      have hZ := hS Z (by dsimp [sigmaB0MaxStrVar]; omega)
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substNumRaw, toSOCanonB0]
      rw [hZ, hterm t x t₁ t₂ ren₁ ren₂ envN₁ envN₂ envS₁ envS₂ ht hY
        (fun Z' hZ' => hS Z' (by dsimp [sigmaB0MaxStrVar]; omega))]
  | const _ => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; rfl
  | neg φ ih =>
      intro x t₁ t₂ ren₁ ren₂ n₁ n₂ eN1 eN2 eS1 eS2 ht h1 h2 hx1 hx2 hlt hY hS
      exact congrArg SOCanonB0.neg (ih x t₁ t₂ ren₁ ren₂ n₁ n₂ eN1 eN2 eS1 eS2 ht h1 h2 hx1 hx2 hlt hY hS)
  | and φ ψ ih1 ih2 | or φ ψ ih1 ih2 =>
      intro x t₁ t₂ ren₁ ren₂ n₁ n₂ eN1 eN2 eS1 eS2 ht h1 h2 hx1 hx2 hlt hY hS
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substNumRaw, toSOCanonB0]
      have hL := ih1 x t₁ t₂ ren₁ ren₂ n₁ n₂ eN1 eN2 eS1 eS2 ht h1 h2 hx1 hx2
        (fun y hy => hlt y (Nat.le_trans hy (Nat.le_max_left _ _)))
        (fun y hy => hY y (Nat.le_trans hy (Nat.le_max_left _ _)))
        (fun Z hZ => hS Z (Nat.le_trans hZ (Nat.le_max_left _ _)))
      have hn1 := φ.freshen_le_snd ren₁ n₁
      have hn2 := φ.freshen_le_snd ren₂ n₂
      have hR := ih2 x t₁ t₂ ren₁ ren₂ (φ.freshen ren₁ n₁).2 (φ.freshen ren₂ n₂).2
        eN1 eN2 eS1 eS2 ht (Nat.lt_of_lt_of_le h1 hn1) (Nat.lt_of_lt_of_le h2 hn2)
        (Nat.lt_of_lt_of_le hx1 hn1) (Nat.lt_of_lt_of_le hx2 hn2)
        (fun y hy => let hh := hlt y (Nat.le_trans hy (Nat.le_max_right _ _))
          ⟨Nat.lt_of_lt_of_le hh.1 hn1, Nat.lt_of_lt_of_le hh.2 hn2⟩)
        (fun y hy => hY y (Nat.le_trans hy (Nat.le_max_right _ _)))
        (fun Z hZ => hS Z (Nat.le_trans hZ (Nat.le_max_right _ _)))
      rw [hL, hR]
  | bAll y b φ ih | bEx y b φ ih =>
      intro x t₁ t₂ ren₁ ren₂ n₁ n₂ eN1 eN2 eS1 eS2 ht h1 h2 hx1 hx2 hlt hY hS
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substNumRaw]
      have hn1x : n₁ ≠ x := by omega
      have hn2x : n₂ ≠ x := by omega
      simp only [hn1x, hn2x, ↓reduceIte, toSOCanonB0]
      have hb := hterm b x t₁ t₂ ren₁ ren₂ eN1 eN2 eS1 eS2 ht
        (fun u hu => hY u (by dsimp [SigmaB0Form.maxVar]; omega))
        (fun Z hZ => hS Z (by dsimp [sigmaB0MaxStrVar]; omega))
      have ht' : toSOCanonNum (pushDBEnv n₁ eN1) eS1 t₁ =
          toSOCanonNum (pushDBEnv n₂ eN2) eS2 t₂ := by
        rw [toSOCanonNum_push_lt h1, toSOCanonNum_push_lt h2, ht]
      have hφ := ih x t₁ t₂ (updateEnv ren₁ y n₁) (updateEnv ren₂ y n₂) (n₁ + 1) (n₂ + 1)
        (pushDBEnv n₁ eN1) (pushDBEnv n₂ eN2) eS1 eS2 ht'
        (Nat.lt_succ_of_lt h1) (Nat.lt_succ_of_lt h2)
        (Nat.lt_succ_of_lt hx1) (Nat.lt_succ_of_lt hx2)
        (fun u hu => by
          by_cases huy : u = y
          · subst huy; simp [updateEnv_same]
          · rw [updateEnv_ne _ _ huy, updateEnv_ne _ _ huy]
            have hh := hlt u (by dsimp [SigmaB0Form.maxVar]; omega)
            exact ⟨Nat.lt_succ_of_lt hh.1, Nat.lt_succ_of_lt hh.2⟩)
        (fun u hu => by
          by_cases huy : u = y
          · subst huy; right; refine ⟨0, by simp [updateEnv_same, pushDBEnv],
              by simp [updateEnv_same, pushDBEnv], by simp [updateEnv_same, hn1x],
              by simp [updateEnv_same, hn2x]⟩
          · rw [updateEnv_ne _ _ huy, updateEnv_ne _ _ huy]
            have hh := hlt u (by dsimp [SigmaB0Form.maxVar]; omega)
            have hne1 : ren₁ u ≠ n₁ := Nat.ne_of_lt hh.1
            have hne2 : ren₂ u ≠ n₂ := Nat.ne_of_lt hh.2
            rcases hY u (by dsimp [SigmaB0Form.maxVar]; omega) with
              ⟨hn1, hn2, hr1, hr2⟩ | ⟨k, hs1, hs2, hkx1, hkx2⟩
            · rw [hr1] at hn1 hne1; rw [hr2] at hn2 hne2
              left; simp [pushDBEnv, hne1, hne2, hn1, hn2, hr1, hr2]
            · right; refine ⟨k + 1, ?_, ?_, hkx1, hkx2⟩ <;>
                simp [pushDBEnv, hne1, hne2, hs1, hs2])
        (fun Z hZ => hS Z (by dsimp [sigmaB0MaxStrVar]; omega))
      rw [hb, hφ]

private theorem toSOCanonNum_substStrLen_compat (Y : Nat) (lenT : NumTerm) :
    ∀ (t₁ t₂ : NumTerm) (envN₁ envN₂ envS₁ envS₂ : Nat → Option Nat),
      toSOCanonNum envN₁ envS₁ t₁ = toSOCanonNum envN₂ envS₂ t₂ →
      (∀ y ≤ lenT.maxVar, envN₁ y = none ∧ envN₂ y = none) →
      (∀ Z ≤ max Y (numTermMaxStrVar lenT), envS₁ Z = none ∧ envS₂ Z = none) →
      toSOCanonNum envN₁ envS₁ (t₁.substStrLen Y lenT) =
        toSOCanonNum envN₂ envS₂ (t₂.substStrLen Y lenT)
  | .var x, t₂, eN1, eN2, _, eS2, h, _, _ => by
      cases t₂ with
      | var y =>
          dsimp only [toSOCanonNum] at h
          cases h1 : eN1 x <;> cases h2 : eN2 y <;> simp only [h1, h2] at h
          · cases h; simp [NumTerm.substStrLen, toSOCanonNum, h1, h2]
          · cases h
          · cases h
          · cases h; simp [NumTerm.substStrLen, toSOCanonNum, h1, h2]
      | len Z =>
          dsimp only [toSOCanonNum] at h
          cases h1 : eN1 x <;> cases h2 : eS2 Z <;> simp [h1, h2] at h
      | _ => dsimp only [toSOCanonNum] at h; cases h1 : eN1 x <;> simp [h1] at h
  | .zero, t₂, _, eN2, _, eS2, h, _, _ => by
      cases t₂ with
      | zero => rfl
      | var y => dsimp only [toSOCanonNum] at h; cases h2 : eN2 y <;> simp [h2] at h
      | len Z => dsimp only [toSOCanonNum] at h; cases h2 : eS2 Z <;> simp [h2] at h
      | _ => cases h
  | .one, t₂, _, eN2, _, eS2, h, _, _ => by
      cases t₂ with
      | one => rfl
      | var y => dsimp only [toSOCanonNum] at h; cases h2 : eN2 y <;> simp [h2] at h
      | len Z => dsimp only [toSOCanonNum] at h; cases h2 : eS2 Z <;> simp [h2] at h
      | _ => cases h
  | .len Z₁, t₂, eN1, eN2, eS1, eS2, h, hN, hS => by
      cases t₂ with
      | len Z₂ =>
          dsimp only [toSOCanonNum] at h
          cases h1 : eS1 Z₁ <;> cases h2 : eS2 Z₂ <;> simp only [h1, h2] at h
          · cases h
            dsimp only [NumTerm.substStrLen]
            by_cases hZ : Z₁ = Y
            · simp only [hZ, ↓reduceIte]
              have c1 := toSOCanonNum_congr_envN lenT eN1 (fun _ => none) eS1
                (fun y hy => (hN y (numHasNumVar_le_maxVar lenT y hy)).1)
              have c2 := toSOCanonNum_congr_envN lenT eN2 (fun _ => none) eS2
                (fun y hy => (hN y (numHasNumVar_le_maxVar lenT y hy)).2)
              have d1 := toSOCanonNum_congr_envS lenT (fun _ => none) eS1 (fun _ => none)
                (fun Z hZ' => (hS Z (Nat.le_trans (numHasStrVar_le_max lenT Z hZ')
                  (Nat.le_max_right _ _))).1)
              have d2 := toSOCanonNum_congr_envS lenT (fun _ => none) eS2 (fun _ => none)
                (fun Z hZ' => (hS Z (Nat.le_trans (numHasStrVar_le_max lenT Z hZ')
                  (Nat.le_max_right _ _))).2)
              rw [c1, d1, c2, d2]
            · simp [hZ, toSOCanonNum, h1, h2]
          · cases h
          · cases h
          · cases h
            have hZ1 : Z₁ ≠ Y := fun heq => by subst heq; simp [(hS Z₁ (Nat.le_max_left _ _)).1] at h1
            have hZ2 : Z₂ ≠ Y := fun heq => by subst heq; simp [(hS Z₂ (Nat.le_max_left _ _)).2] at h2
            simp [NumTerm.substStrLen, hZ1, hZ2, toSOCanonNum, h1, h2]
      | var y => dsimp only [toSOCanonNum] at h; cases h1 : eS1 Z₁ <;> cases h2 : eN2 y <;> simp [h1, h2] at h
      | _ => dsimp only [toSOCanonNum] at h; cases h1 : eS1 Z₁ <;> simp [h1] at h
  | .add a₁ b₁, t₂, eN1, eN2, eS1, eS2, h, hN, hS => by
      cases t₂ with
      | add a₂ b₂ =>
          dsimp only [toSOCanonNum] at h
          simp only [SOCanonNum.add.injEq] at h
          dsimp only [NumTerm.substStrLen, toSOCanonNum]
          rw [toSOCanonNum_substStrLen_compat Y lenT a₁ a₂ eN1 eN2 eS1 eS2 h.1 hN hS,
            toSOCanonNum_substStrLen_compat Y lenT b₁ b₂ eN1 eN2 eS1 eS2 h.2 hN hS]
      | var y => dsimp only [toSOCanonNum] at h; cases h2 : eN2 y <;> simp [h2] at h
      | len Z => dsimp only [toSOCanonNum] at h; cases h2 : eS2 Z <;> simp [h2] at h
      | _ => cases h
  | .mul a₁ b₁, t₂, eN1, eN2, eS1, eS2, h, hN, hS => by
      cases t₂ with
      | mul a₂ b₂ =>
          dsimp only [toSOCanonNum] at h
          simp only [SOCanonNum.mul.injEq] at h
          dsimp only [NumTerm.substStrLen, toSOCanonNum]
          rw [toSOCanonNum_substStrLen_compat Y lenT a₁ a₂ eN1 eN2 eS1 eS2 h.1 hN hS,
            toSOCanonNum_substStrLen_compat Y lenT b₁ b₂ eN1 eN2 eS1 eS2 h.2 hN hS]
      | var y => dsimp only [toSOCanonNum] at h; cases h2 : eN2 y <;> simp [h2] at h
      | len Z => dsimp only [toSOCanonNum] at h; cases h2 : eS2 Z <;> simp [h2] at h
      | _ => cases h

private theorem toSOCanonB0_substStrRaw_equiv (Y : Nat) (F : SigmaB0StrDef) :
    ∀ (φ₁ φ₂ : SigmaB0Form) (envN₁ envN₂ envS₁ envS₂ : Nat → Option Nat),
      toSOCanonB0 envN₁ envS₁ φ₁ = toSOCanonB0 envN₂ envS₂ φ₂ →
      φ₁.boundVarsGe (F.maxVar + 1) →
      φ₂.boundVarsGe (F.maxVar + 1) →
      (∀ y ≤ F.maxVar, envN₁ y = none ∧ envN₂ y = none) →
      (∀ Z ≤ max Y (strDefMaxStrVar F), envS₁ Z = none ∧ envS₂ Z = none) →
      toSOCanonB0 envN₁ envS₁ (φ₁.substStrRaw Y F) =
        toSOCanonB0 envN₂ envS₂ (φ₂.substStrRaw Y F)
  | .eq a₁ b₁, φ₂, eN1, eN2, eS1, eS2, h, _, _, hN, hS => by
      cases φ₂ with
      | eq a₂ b₂ =>
          dsimp only [toSOCanonB0] at h; simp only [SOCanonB0.eq.injEq] at h
          dsimp only [SigmaB0Form.substStrRaw, toSOCanonB0]
          have hN' : ∀ y ≤ F.lenTerm.maxVar, eN1 y = none ∧ eN2 y = none :=
            fun y hy => hN y (by dsimp [SigmaB0StrDef.maxVar]; omega)
          have hS' : ∀ Z ≤ max Y (numTermMaxStrVar F.lenTerm), eS1 Z = none ∧ eS2 Z = none :=
            fun Z hZ => hS Z (by dsimp [strDefMaxStrVar]; omega)
          rw [toSOCanonNum_substStrLen_compat Y F.lenTerm a₁ a₂ eN1 eN2 eS1 eS2 h.1 hN' hS',
            toSOCanonNum_substStrLen_compat Y F.lenTerm b₁ b₂ eN1 eN2 eS1 eS2 h.2 hN' hS']
      | mem _ Z => dsimp only [toSOCanonB0] at h; cases h2 : eS2 Z <;> simp only [h2] at h <;> cases h
      | _ => simp only [toSOCanonB0] at h; cases h
  | .le a₁ b₁, φ₂, eN1, eN2, eS1, eS2, h, _, _, hN, hS => by
      cases φ₂ with
      | le a₂ b₂ =>
          dsimp only [toSOCanonB0] at h; simp only [SOCanonB0.le.injEq] at h
          dsimp only [SigmaB0Form.substStrRaw, toSOCanonB0]
          have hN' : ∀ y ≤ F.lenTerm.maxVar, eN1 y = none ∧ eN2 y = none :=
            fun y hy => hN y (by dsimp [SigmaB0StrDef.maxVar]; omega)
          have hS' : ∀ Z ≤ max Y (numTermMaxStrVar F.lenTerm), eS1 Z = none ∧ eS2 Z = none :=
            fun Z hZ => hS Z (by dsimp [strDefMaxStrVar]; omega)
          rw [toSOCanonNum_substStrLen_compat Y F.lenTerm a₁ a₂ eN1 eN2 eS1 eS2 h.1 hN' hS',
            toSOCanonNum_substStrLen_compat Y F.lenTerm b₁ b₂ eN1 eN2 eS1 eS2 h.2 hN' hS']
      | mem _ Z => dsimp only [toSOCanonB0] at h; cases h2 : eS2 Z <;> simp only [h2] at h <;> cases h
      | _ => simp only [toSOCanonB0] at h; cases h
  | .lt a₁ b₁, φ₂, eN1, eN2, eS1, eS2, h, _, _, hN, hS => by
      cases φ₂ with
      | lt a₂ b₂ =>
          dsimp only [toSOCanonB0] at h; simp only [SOCanonB0.lt.injEq] at h
          dsimp only [SigmaB0Form.substStrRaw, toSOCanonB0]
          have hN' : ∀ y ≤ F.lenTerm.maxVar, eN1 y = none ∧ eN2 y = none :=
            fun y hy => hN y (by dsimp [SigmaB0StrDef.maxVar]; omega)
          have hS' : ∀ Z ≤ max Y (numTermMaxStrVar F.lenTerm), eS1 Z = none ∧ eS2 Z = none :=
            fun Z hZ => hS Z (by dsimp [strDefMaxStrVar]; omega)
          rw [toSOCanonNum_substStrLen_compat Y F.lenTerm a₁ a₂ eN1 eN2 eS1 eS2 h.1 hN' hS',
            toSOCanonNum_substStrLen_compat Y F.lenTerm b₁ b₂ eN1 eN2 eS1 eS2 h.2 hN' hS']
      | mem _ Z => dsimp only [toSOCanonB0] at h; cases h2 : eS2 Z <;> simp only [h2] at h <;> cases h
      | _ => simp only [toSOCanonB0] at h; cases h
  | .mem t₁ Z₁, φ₂, eN1, eN2, eS1, eS2, h, _, _, hN, hS => by
      cases φ₂ with
      | mem t₂ Z₂ =>
          dsimp only [toSOCanonB0] at h
          have hNlen : ∀ y ≤ F.lenTerm.maxVar, eN1 y = none ∧ eN2 y = none :=
            fun y hy => hN y (by dsimp [SigmaB0StrDef.maxVar]; omega)
          have hSlen : ∀ Z ≤ max Y (numTermMaxStrVar F.lenTerm), eS1 Z = none ∧ eS2 Z = none :=
            fun Z hZ => hS Z (by dsimp [strDefMaxStrVar]; omega)
          dsimp only [SigmaB0Form.substStrRaw]
          cases h1 : eS1 Z₁ <;> cases h2 : eS2 Z₂ <;> simp only [h1, h2] at h
          · simp only [SOCanonB0.mem.injEq] at h
            rcases h with ⟨ht, _, rfl⟩
            have ht' := toSOCanonNum_substStrLen_compat Y F.lenTerm t₁ t₂ eN1 eN2 eS1 eS2 ht hNlen hSlen
            by_cases hZY : Z₁ = Y
            · simp only [hZY, ↓reduceIte, toSOCanonB0]
              congr 1
              · have d1 := toSOCanonNum_congr_envN F.lenTerm eN1 (fun _ => none) eS1
                  (fun y hy => (hNlen y (numHasNumVar_le_maxVar F.lenTerm y hy)).1)
                have d2 := toSOCanonNum_congr_envN F.lenTerm eN2 (fun _ => none) eS2
                  (fun y hy => (hNlen y (numHasNumVar_le_maxVar F.lenTerm y hy)).2)
                have d3 := toSOCanonNum_congr_envS F.lenTerm (fun _ => none) eS1 (fun _ => none)
                  (fun Z hZ => (hSlen Z (Nat.le_trans (numHasStrVar_le_max F.lenTerm Z hZ)
                    (Nat.le_max_right _ _))).1)
                have d4 := toSOCanonNum_congr_envS F.lenTerm (fun _ => none) eS2 (fun _ => none)
                  (fun Z hZ => (hSlen Z (Nat.le_trans (numHasStrVar_le_max F.lenTerm Z hZ)
                    (Nat.le_max_right _ _))).2)
                rw [ht', d1, d3, d2, d4]
              · simp only [SigmaB0Form.substNum]
                let s₁ := t₁.substStrLen Y F.lenTerm
                let s₂ := t₂.substStrLen Y F.lenTerm
                let n₁ := max F.bitForm.maxVar s₁.maxVar + 1
                let n₂ := max F.bitForm.maxVar s₂.maxVar + 1
                by_cases hbf : F.bitVar ≤ F.bitForm.maxVar
                · refine toSOCanonB0_freshen_substNumRaw_congr F.bitForm F.bitVar s₁ s₂ id id n₁ n₂
                    eN1 eN2 eS1 eS2 ht' (by dsimp [n₁]; omega) (by dsimp [n₂]; omega)
                    (by dsimp [n₁]; omega) (by dsimp [n₂]; omega)
                    (fun y hy => ⟨by dsimp [n₁]; omega, by dsimp [n₂]; omega⟩)
                    (fun y hy => by
                      have hny := hN y (by dsimp [SigmaB0StrDef.maxVar]; omega)
                      left; exact ⟨hny.1, hny.2, rfl, rfl⟩)
                    (fun Z hZ => by
                      have hh := hS Z (by dsimp [strDefMaxStrVar]; omega)
                      rw [hh.1, hh.2])
                · have hun1 : b0HasFreeNum F.bitVar (F.bitForm.freshen id n₁).1 = false := by
                    by_contra htr
                    simp only [Bool.not_eq_false] at htr
                    obtain ⟨u, hle, heq, _⟩ := b0HasFreeNum_freshen F.bitForm id n₁ F.bitVar
                      (fun y hy => by dsimp [id, n₁]; omega) htr
                    dsimp [id] at heq; omega
                  have hun2 : b0HasFreeNum F.bitVar (F.bitForm.freshen id n₂).1 = false := by
                    by_contra htr
                    simp only [Bool.not_eq_false] at htr
                    obtain ⟨u, hle, heq, _⟩ := b0HasFreeNum_freshen F.bitForm id n₂ F.bitVar
                      (fun y hy => by dsimp [id, n₂]; omega) htr
                    dsimp [id] at heq; omega
                  rw [toSOCanonB0_substNumRaw_unused _ F.bitVar s₁ eN1 eS1 hun1,
                    toSOCanonB0_substNumRaw_unused _ F.bitVar s₂ eN2 eS2 hun2,
                    toSOCanonB0_freshen_gt_maxVar F.bitForm id n₁ eN1 eN1 eS1
                      (fun y hy => by dsimp [id, n₁]; omega) (fun _ _ => rfl) (fun _ _ _ => rfl),
                    toSOCanonB0_freshen_gt_maxVar F.bitForm id n₂ eN2 eN2 eS2
                      (fun y hy => by dsimp [id, n₂]; omega) (fun _ _ => rfl) (fun _ _ _ => rfl)]
                  have hNbf : ∀ y, b0HasFreeNum y F.bitForm = true → eN1 y = eN2 y := fun y hy => by
                    have hle := b0HasFreeNum_le_maxVar F.bitForm y hy
                    have hny := hN y (by dsimp [SigmaB0StrDef.maxVar]; omega)
                    rw [hny.1, hny.2]
                  have hSbf : ∀ Z, b0HasStrVar Z F.bitForm = true → eS1 Z = eS2 Z := fun Z hZ => by
                    have hle := b0HasStrVar_le_max F.bitForm Z hZ
                    have hsz := hS Z (by dsimp [strDefMaxStrVar]; omega)
                    rw [hsz.1, hsz.2]
                  rw [toSOCanonB0_congr_free F.bitForm eN1 eN2 eS1 hNbf,
                    toSOCanonB0_congr_envS F.bitForm eN2 eS1 eS2 hSbf]
            · simp [hZY, toSOCanonB0, h1, h2, ht']
          · simp only [SOCanonB0.mem.injEq] at h; cases h.2.1
          · simp only [SOCanonB0.mem.injEq] at h; cases h.2.1
          · simp only [SOCanonB0.mem.injEq] at h
            rcases h with ⟨ht, hopt, _⟩
            have ht' := toSOCanonNum_substStrLen_compat Y F.lenTerm t₁ t₂ eN1 eN2 eS1 eS2 ht hNlen hSlen
            have hZ1 : Z₁ ≠ Y := fun heq => by
              subst heq; simp [(hS Z₁ (Nat.le_max_left _ _)).1] at h1
            have hZ2 : Z₂ ≠ Y := fun heq => by
              subst heq; simp [(hS Z₂ (Nat.le_max_left _ _)).2] at h2
            simp [hZ1, hZ2, toSOCanonB0, h1, h2, hopt, ht']
      | _ => dsimp only [toSOCanonB0] at h; cases h1 : eS1 Z₁ <;> simp only [h1] at h <;> cases h
  | .const _, φ₂, _, _, _, eS2, h, _, _, _, _ => by
      cases φ₂ with
      | const _ => dsimp only [toSOCanonB0] at h; cases h; rfl
      | mem _ Z => dsimp only [toSOCanonB0] at h; cases h2 : eS2 Z <;> simp only [h2] at h <;> cases h
      | _ => simp only [toSOCanonB0] at h; cases h
  | .neg _, φ₂, eN1, eN2, eS1, eS2, h, hbv1, hbv2, hN, hS => by
      cases φ₂ with
      | neg _ =>
          dsimp only [toSOCanonB0] at h; simp only [SOCanonB0.neg.injEq] at h
          exact congrArg SOCanonB0.neg
            (toSOCanonB0_substStrRaw_equiv Y F _ _ eN1 eN2 eS1 eS2 h hbv1 hbv2 hN hS)
      | mem _ Z => dsimp only [toSOCanonB0] at h; cases h2 : eS2 Z <;> simp only [h2] at h <;> cases h
      | _ => simp only [toSOCanonB0] at h; cases h
  | .and _ _, φ₂, eN1, eN2, eS1, eS2, h, hbv1, hbv2, hN, hS => by
      cases φ₂ with
      | and _ _ =>
          dsimp only [toSOCanonB0] at h; simp only [SOCanonB0.and.injEq] at h
          exact congrArg₂ SOCanonB0.and
            (toSOCanonB0_substStrRaw_equiv Y F _ _ eN1 eN2 eS1 eS2 h.1 hbv1.1 hbv2.1 hN hS)
            (toSOCanonB0_substStrRaw_equiv Y F _ _ eN1 eN2 eS1 eS2 h.2 hbv1.2 hbv2.2 hN hS)
      | mem _ Z => dsimp only [toSOCanonB0] at h; cases h2 : eS2 Z <;> simp only [h2] at h <;> cases h
      | _ => simp only [toSOCanonB0] at h; cases h
  | .or _ _, φ₂, eN1, eN2, eS1, eS2, h, hbv1, hbv2, hN, hS => by
      cases φ₂ with
      | or _ _ =>
          dsimp only [toSOCanonB0] at h; simp only [SOCanonB0.or.injEq] at h
          exact congrArg₂ SOCanonB0.or
            (toSOCanonB0_substStrRaw_equiv Y F _ _ eN1 eN2 eS1 eS2 h.1 hbv1.1 hbv2.1 hN hS)
            (toSOCanonB0_substStrRaw_equiv Y F _ _ eN1 eN2 eS1 eS2 h.2 hbv1.2 hbv2.2 hN hS)
      | mem _ Z => dsimp only [toSOCanonB0] at h; cases h2 : eS2 Z <;> simp only [h2] at h <;> cases h
      | _ => simp only [toSOCanonB0] at h; cases h
  | .bAll x₁ b₁ _, φ₂, eN1, eN2, eS1, eS2, h, hbv1, hbv2, hN, hS => by
      cases φ₂ with
      | bAll x₂ b₂ _ =>
          dsimp only [toSOCanonB0] at h; simp only [SOCanonB0.bAll.injEq] at h
          have hNlen : ∀ y ≤ F.lenTerm.maxVar, eN1 y = none ∧ eN2 y = none :=
            fun y hy => hN y (by dsimp [SigmaB0StrDef.maxVar]; omega)
          have hSlen : ∀ Z ≤ max Y (numTermMaxStrVar F.lenTerm), eS1 Z = none ∧ eS2 Z = none :=
            fun Z hZ => hS Z (by dsimp [strDefMaxStrVar]; omega)
          dsimp only [SigmaB0Form.substStrRaw, toSOCanonB0]
          refine congrArg₂ SOCanonB0.bAll
            (toSOCanonNum_substStrLen_compat Y F.lenTerm b₁ b₂ eN1 eN2 eS1 eS2 h.1 hNlen hSlen)
            (toSOCanonB0_substStrRaw_equiv Y F _ _ (pushDBEnv x₁ eN1) (pushDBEnv x₂ eN2) eS1 eS2
              h.2 hbv1.2 hbv2.2 ?_ hS)
          intro y hy
          have hx1 : y ≠ x₁ := by have := hbv1.1; omega
          have hx2 : y ≠ x₂ := by have := hbv2.1; omega
          have hny := hN y hy
          simp [pushDBEnv, hx1, hx2, hny.1, hny.2]
      | mem _ Z => dsimp only [toSOCanonB0] at h; cases h2 : eS2 Z <;> simp only [h2] at h <;> cases h
      | _ => simp only [toSOCanonB0] at h; cases h
  | .bEx x₁ b₁ _, φ₂, eN1, eN2, eS1, eS2, h, hbv1, hbv2, hN, hS => by
      cases φ₂ with
      | bEx x₂ b₂ _ =>
          dsimp only [toSOCanonB0] at h; simp only [SOCanonB0.bEx.injEq] at h
          have hNlen : ∀ y ≤ F.lenTerm.maxVar, eN1 y = none ∧ eN2 y = none :=
            fun y hy => hN y (by dsimp [SigmaB0StrDef.maxVar]; omega)
          have hSlen : ∀ Z ≤ max Y (numTermMaxStrVar F.lenTerm), eS1 Z = none ∧ eS2 Z = none :=
            fun Z hZ => hS Z (by dsimp [strDefMaxStrVar]; omega)
          dsimp only [SigmaB0Form.substStrRaw, toSOCanonB0]
          refine congrArg₂ SOCanonB0.bEx
            (toSOCanonNum_substStrLen_compat Y F.lenTerm b₁ b₂ eN1 eN2 eS1 eS2 h.1 hNlen hSlen)
            (toSOCanonB0_substStrRaw_equiv Y F _ _ (pushDBEnv x₁ eN1) (pushDBEnv x₂ eN2) eS1 eS2
              h.2 hbv1.2 hbv2.2 ?_ hS)
          intro y hy
          have hx1 : y ≠ x₁ := by have := hbv1.1; omega
          have hx2 : y ≠ x₂ := by have := hbv2.1; omega
          have hny := hN y hy
          simp [pushDBEnv, hx1, hx2, hny.1, hny.2]
      | mem _ Z => dsimp only [toSOCanonB0] at h; cases h2 : eS2 Z <;> simp only [h2] at h <;> cases h
      | _ => simp only [toSOCanonB0] at h; cases h

private theorem toSOCanonB0_substStr_compat (Y : Nat) (F : SigmaB0StrDef)
    (φ₁ φ₂ : SigmaB0Form) (envN₁ envN₂ envS₁ envS₂ : Nat → Option Nat)
    (h : toSOCanonB0 envN₁ envS₁ φ₁ = toSOCanonB0 envN₂ envS₂ φ₂)
    (hN : ∀ y ≤ F.maxVar, envN₁ y = none ∧ envN₂ y = none)
    (hS : ∀ Z ≤ max Y (strDefMaxStrVar F), envS₁ Z = none ∧ envS₂ Z = none) :
    toSOCanonB0 envN₁ envS₁ (φ₁.substStr Y F) = toSOCanonB0 envN₂ envS₂ (φ₂.substStr Y F) := by
  dsimp only [SigmaB0Form.substStr]
  let n₁ := max φ₁.maxVar F.maxVar + 1
  let n₂ := max φ₂.maxVar F.maxVar + 1
  have h1 := toSOCanonB0_freshen_gt_maxVar φ₁ id n₁ envN₁ envN₁ envS₁
    (fun y hy => by dsimp [id, n₁]; omega) (fun _ _ => rfl) (fun _ _ _ => rfl)
  have h2 := toSOCanonB0_freshen_gt_maxVar φ₂ id n₂ envN₂ envN₂ envS₂
    (fun y hy => by dsimp [id, n₂]; omega) (fun _ _ => rfl) (fun _ _ _ => rfl)
  exact toSOCanonB0_substStrRaw_equiv Y F _ _ envN₁ envN₂ envS₁ envS₂ (by rw [h1, h2, h])
    (boundVarsGe_mono (by dsimp [n₁]; omega) _ (SigmaB0Form.freshen_boundVarsGe id φ₁ n₁))
    (boundVarsGe_mono (by dsimp [n₂]; omega) _ (SigmaB0Form.freshen_boundVarsGe id φ₂ n₂)) hN hS

/-- Canonical `toSOCanonSO` equivalence for `SOFormula.substStrRaw` on formulas with fresh bound
variables. -/
theorem toSOCanonSO_substStrRaw_equiv (Y : Nat) (F : SigmaB0StrDef) :
    ∀ (φ₁ φ₂ : SOFormula) (envN₁ envN₂ envS₁ envS₂ : Nat → Option Nat),
      toSOCanonSO envN₁ envS₁ φ₁ = toSOCanonSO envN₂ envS₂ φ₂ →
      φ₁.boundsGe (F.maxVar + 1) (max Y (strDefMaxStrVar F) + 1) →
      φ₂.boundsGe (F.maxVar + 1) (max Y (strDefMaxStrVar F) + 1) →
      (∀ y ≤ F.maxVar, envN₁ y = none ∧ envN₂ y = none) →
      (∀ Z ≤ max Y (strDefMaxStrVar F), envS₁ Z = none ∧ envS₂ Z = none) →
      toSOCanonSO envN₁ envS₁ (φ₁.substStrRaw Y F) =
        toSOCanonSO envN₂ envS₂ (φ₂.substStrRaw Y F)
  | .s0 b₁, φ₂, eN1, eN2, eS1, eS2, h, _hb1, _hb2, hN, hS => by
      cases φ₂ with
      | s0 b₂ =>
          dsimp only [toSOCanonSO] at h; simp only [SOCanon.s0.injEq] at h
          exact congrArg SOCanon.s0 (toSOCanonB0_substStr_compat Y F b₁ b₂ eN1 eN2 eS1 eS2 h hN hS)
      | _ => simp only [toSOCanonSO] at h; cases h
  | .neg _, φ₂, eN1, eN2, eS1, eS2, h, hb1, hb2, hN, hS => by
      cases φ₂ <;> simp only [toSOCanonSO] at h <;> try contradiction
      simp only [SOCanon.neg.injEq] at h
      exact congrArg SOCanon.neg
        (toSOCanonSO_substStrRaw_equiv Y F _ _ eN1 eN2 eS1 eS2 h hb1 hb2 hN hS)
  | .and _ _, φ₂, eN1, eN2, eS1, eS2, h, hb1, hb2, hN, hS => by
      cases φ₂ <;> simp only [toSOCanonSO] at h <;> try contradiction
      simp only [SOCanon.and.injEq] at h
      exact congrArg₂ SOCanon.and
        (toSOCanonSO_substStrRaw_equiv Y F _ _ eN1 eN2 eS1 eS2 h.1 hb1.1 hb2.1 hN hS)
        (toSOCanonSO_substStrRaw_equiv Y F _ _ eN1 eN2 eS1 eS2 h.2 hb1.2 hb2.2 hN hS)
  | .or _ _, φ₂, eN1, eN2, eS1, eS2, h, hb1, hb2, hN, hS => by
      cases φ₂ <;> simp only [toSOCanonSO] at h <;> try contradiction
      simp only [SOCanon.or.injEq] at h
      exact congrArg₂ SOCanon.or
        (toSOCanonSO_substStrRaw_equiv Y F _ _ eN1 eN2 eS1 eS2 h.1 hb1.1 hb2.1 hN hS)
        (toSOCanonSO_substStrRaw_equiv Y F _ _ eN1 eN2 eS1 eS2 h.2 hb1.2 hb2.2 hN hS)
  | .imp _ _, φ₂, eN1, eN2, eS1, eS2, h, hb1, hb2, hN, hS => by
      cases φ₂ <;> simp only [toSOCanonSO] at h <;> try contradiction
      simp only [SOCanon.imp.injEq] at h
      exact congrArg₂ SOCanon.imp
        (toSOCanonSO_substStrRaw_equiv Y F _ _ eN1 eN2 eS1 eS2 h.1 hb1.1 hb2.1 hN hS)
        (toSOCanonSO_substStrRaw_equiv Y F _ _ eN1 eN2 eS1 eS2 h.2 hb1.2 hb2.2 hN hS)
  | .bAll x₁ b₁ _, φ₂, eN1, eN2, eS1, eS2, h, hb1, hb2, hN, hS => by
      cases φ₂ <;> simp only [toSOCanonSO] at h <;> try contradiction
      rename_i x₂ b₂ _; simp only [SOCanon.bAll.injEq] at h
      have hNlen : ∀ y ≤ F.lenTerm.maxVar, eN1 y = none ∧ eN2 y = none :=
        fun y hy => hN y (by dsimp [SigmaB0StrDef.maxVar]; omega)
      have hSlen : ∀ Z ≤ max Y (numTermMaxStrVar F.lenTerm), eS1 Z = none ∧ eS2 Z = none :=
        fun Z hZ => hS Z (by dsimp [strDefMaxStrVar]; omega)
      dsimp only [SOFormula.substStrRaw, toSOCanonSO]
      refine congrArg₂ SOCanon.bAll
        (toSOCanonNum_substStrLen_compat Y F.lenTerm b₁ b₂ eN1 eN2 eS1 eS2 h.1 hNlen hSlen)
        (toSOCanonSO_substStrRaw_equiv Y F _ _ (pushDBEnv x₁ eN1) (pushDBEnv x₂ eN2) eS1 eS2
          h.2 hb1.2 hb2.2 ?_ hS)
      intro y hy
      have hx1 : y ≠ x₁ := by have := hb1.1; omega
      have hx2 : y ≠ x₂ := by have := hb2.1; omega
      simp [pushDBEnv, hx1, hx2, (hN y hy).1, (hN y hy).2]
  | .bEx x₁ b₁ _, φ₂, eN1, eN2, eS1, eS2, h, hb1, hb2, hN, hS => by
      cases φ₂ <;> simp only [toSOCanonSO] at h <;> try contradiction
      rename_i x₂ b₂ _; simp only [SOCanon.bEx.injEq] at h
      have hNlen : ∀ y ≤ F.lenTerm.maxVar, eN1 y = none ∧ eN2 y = none :=
        fun y hy => hN y (by dsimp [SigmaB0StrDef.maxVar]; omega)
      have hSlen : ∀ Z ≤ max Y (numTermMaxStrVar F.lenTerm), eS1 Z = none ∧ eS2 Z = none :=
        fun Z hZ => hS Z (by dsimp [strDefMaxStrVar]; omega)
      dsimp only [SOFormula.substStrRaw, toSOCanonSO]
      refine congrArg₂ SOCanon.bEx
        (toSOCanonNum_substStrLen_compat Y F.lenTerm b₁ b₂ eN1 eN2 eS1 eS2 h.1 hNlen hSlen)
        (toSOCanonSO_substStrRaw_equiv Y F _ _ (pushDBEnv x₁ eN1) (pushDBEnv x₂ eN2) eS1 eS2
          h.2 hb1.2 hb2.2 ?_ hS)
      intro y hy
      have hx1 : y ≠ x₁ := by have := hb1.1; omega
      have hx2 : y ≠ x₂ := by have := hb2.1; omega
      simp [pushDBEnv, hx1, hx2, (hN y hy).1, (hN y hy).2]
  | .exStr W₁ t₁ _, φ₂, eN1, eN2, eS1, eS2, h, hb1, hb2, hN, hS => by
      cases φ₂ <;> simp only [toSOCanonSO] at h <;> try contradiction
      rename_i W₂ t₂ _; simp only [SOCanon.exStr.injEq] at h
      have hW1 : W₁ ≠ Y := by have := hb1.1; omega
      have hW2 : W₂ ≠ Y := by have := hb2.1; omega
      have hNlen : ∀ y ≤ F.lenTerm.maxVar, eN1 y = none ∧ eN2 y = none :=
        fun y hy => hN y (by dsimp [SigmaB0StrDef.maxVar]; omega)
      have hSlen : ∀ Z ≤ max Y (numTermMaxStrVar F.lenTerm), eS1 Z = none ∧ eS2 Z = none :=
        fun Z hZ => hS Z (by dsimp [strDefMaxStrVar]; omega)
      simp only [SOFormula.substStrRaw, hW1, hW2, ↓reduceIte, toSOCanonSO]
      refine congrArg₂ SOCanon.exStr
        (toSOCanonNum_substStrLen_compat Y F.lenTerm t₁ t₂ eN1 eN2 eS1 eS2 h.1 hNlen hSlen)
        (toSOCanonSO_substStrRaw_equiv Y F _ _ eN1 eN2 (pushDBEnv W₁ eS1) (pushDBEnv W₂ eS2)
          h.2 hb1.2 hb2.2 hN ?_)
      intro Z hZ
      have hZW1 : Z ≠ W₁ := by have := hb1.1; omega
      have hZW2 : Z ≠ W₂ := by have := hb2.1; omega
      simp [pushDBEnv, hZW1, hZW2, (hS Z hZ).1, (hS Z hZ).2]
  | .allStr W₁ t₁ _, φ₂, eN1, eN2, eS1, eS2, h, hb1, hb2, hN, hS => by
      cases φ₂ <;> simp only [toSOCanonSO] at h <;> try contradiction
      rename_i W₂ t₂ _; simp only [SOCanon.allStr.injEq] at h
      have hW1 : W₁ ≠ Y := by have := hb1.1; omega
      have hW2 : W₂ ≠ Y := by have := hb2.1; omega
      have hNlen : ∀ y ≤ F.lenTerm.maxVar, eN1 y = none ∧ eN2 y = none :=
        fun y hy => hN y (by dsimp [SigmaB0StrDef.maxVar]; omega)
      have hSlen : ∀ Z ≤ max Y (numTermMaxStrVar F.lenTerm), eS1 Z = none ∧ eS2 Z = none :=
        fun Z hZ => hS Z (by dsimp [strDefMaxStrVar]; omega)
      simp only [SOFormula.substStrRaw, hW1, hW2, ↓reduceIte, toSOCanonSO]
      refine congrArg₂ SOCanon.allStr
        (toSOCanonNum_substStrLen_compat Y F.lenTerm t₁ t₂ eN1 eN2 eS1 eS2 h.1 hNlen hSlen)
        (toSOCanonSO_substStrRaw_equiv Y F _ _ eN1 eN2 (pushDBEnv W₁ eS1) (pushDBEnv W₂ eS2)
          h.2 hb1.2 hb2.2 hN ?_)
      intro Z hZ
      have hZW1 : Z ≠ W₁ := by have := hb1.1; omega
      have hZW2 : Z ≠ W₂ := by have := hb2.1; omega
      simp [pushDBEnv, hZW1, hZW2, (hS Z hZ).1, (hS Z hZ).2]

/-- Canonicalization `toSOCanonSO` is a congruence for capture-free `SOFormula.substStr`. -/
theorem toSOCanonSO_substStr_congr (Y : Nat) (F : SigmaB0StrDef) (φ₁ φ₂ : SOFormula)
    (h : toSOCanonSO (fun _ => none) (fun _ => none) φ₁ =
      toSOCanonSO (fun _ => none) (fun _ => none) φ₂) :
    toSOCanonSO (fun _ => none) (fun _ => none) (φ₁.substStr Y F) =
      toSOCanonSO (fun _ => none) (fun _ => none) (φ₂.substStr Y F) := by
  cases φ₁ with
  | s0 b₁ =>
      cases φ₂ <;> simp only [toSOCanonSO] at h <;> try contradiction
      rename_i b₂; simp only [SOCanon.s0.injEq] at h
      exact congrArg SOCanon.s0 (toSOCanonB0_substStr_compat Y F b₁ b₂ _ _ _ _ h
        (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩))
  | neg _ | and _ _ | or _ _ | imp _ _ | bAll _ _ _ | bEx _ _ _ | exStr _ _ _ | allStr _ _ _ =>
      cases φ₂ <;> simp only [toSOCanonSO] at h <;> try contradiction
      all_goals
        dsimp only [SOFormula.substStr]
        refine toSOCanonSO_substStrRaw_equiv Y F _ _ _ _ _ _ ?_
          (soBoundsGe_mono (by omega) (by omega) _ (soFreshen_boundsGe _ id id _ _))
          (soBoundsGe_mono (by omega) (by omega) _ (soFreshen_boundsGe _ id id _ _))
          (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩)
        rw [toSOCanonSO_freshen _ id id _ _ _ _ _ _ (fun _ _ => by dsimp [id]; omega)
            (fun _ _ => ⟨rfl, fun _ => rfl⟩) (fun _ _ h0 => by cases h0)
            (fun _ _ => by dsimp [id]; omega) (fun _ _ => ⟨rfl, fun _ => rfl⟩)
            (fun _ _ h0 => by cases h0),
          toSOCanonSO_freshen _ id id _ _ _ _ _ _ (fun _ _ => by dsimp [id]; omega)
            (fun _ _ => ⟨rfl, fun _ => rfl⟩) (fun _ _ h0 => by cases h0)
            (fun _ _ => by dsimp [id]; omega) (fun _ _ => ⟨rfl, fun _ => rfl⟩)
            (fun _ _ h0 => by cases h0)]
        simpa only [toSOCanonSO] using h

/-! ### Section 1D: `ViProof` Structural Congruence, Extensionality (`vi_substStr_extCong`), & `extStrDef` Renaming -/

/-- `V0ExtProof` arithmetic evaluation congruence for `NumTerm.substStrLen`. -/
private theorem evalLen_substStrLen_congr (Y : Nat) (l₁ l₂ : NumTerm) (ρ L : Nat → Nat)
    (h : l₁.evalLen ρ L = l₂.evalLen ρ L) :
    ∀ t : NumTerm, (t.substStrLen Y l₁).evalLen ρ L = (t.substStrLen Y l₂).evalLen ρ L
  | .var _ | .zero | .one => rfl
  | .len Z => by dsimp only [NumTerm.substStrLen]; by_cases hZ : Z = Y <;> simp [hZ, h]
  | .add a b => by
      dsimp only [NumTerm.substStrLen, NumTerm.evalLen]
      rw [evalLen_substStrLen_congr Y l₁ l₂ ρ L h a, evalLen_substStrLen_congr Y l₁ l₂ ρ L h b]
  | .mul a b => by
      dsimp only [NumTerm.substStrLen, NumTerm.evalLen]
      rw [evalLen_substStrLen_congr Y l₁ l₂ ρ L h a, evalLen_substStrLen_congr Y l₁ l₂ ρ L h b]

/-- `V0ExtProof` length equality congruence across `NumTerm.substStrLen`. -/
def v0Ext_numTerm_substStrLen_eq (Y : Nat) (F G : SigmaB0StrDef) (t : NumTerm) :
    V0ExtProof [.eq F.lenTerm G.lenTerm] [.eq (t.substStrLen Y F.lenTerm) (t.substStrLen Y G.lenTerm)] :=
  .basicArith
    (fun γ h => by
      simp only [List.mem_append, List.mem_singleton] at h
      rcases h with rfl | rfl <;> rfl)
    (fun ρ L hA => ⟨_, List.mem_cons_self, by
      have heq := of_decide_eq_true (hA _ List.mem_cons_self)
      exact decide_eq_true (evalLen_substStrLen_congr Y F.lenTerm G.lenTerm ρ L heq t)⟩)

private theorem evalLen_extLen_rename (W U : Nat) (lenT : NumTerm) (ρ L : Nat → Nat)
    (h : L U = lenT.evalLen ρ L) :
    ∀ t : NumTerm, (t.substStrLen W lenT).evalLen ρ L = (numTermRenameStr W U t).evalLen ρ L
  | .var _ | .zero | .one => rfl
  | .len Z => by
      dsimp only [NumTerm.substStrLen, numTermRenameStr]
      by_cases hZ : Z = W <;> simp [hZ, NumTerm.evalLen, h]
  | .add a b => by
      dsimp only [NumTerm.substStrLen, numTermRenameStr, NumTerm.evalLen]
      rw [evalLen_extLen_rename W U lenT ρ L h a, evalLen_extLen_rename W U lenT ρ L h b]
  | .mul a b => by
      dsimp only [NumTerm.substStrLen, numTermRenameStr, NumTerm.evalLen]
      rw [evalLen_extLen_rename W U lenT ρ L h a, evalLen_extLen_rename W U lenT ρ L h b]

/-- `V0ExtProof` bridging `t.substStrLen W lenT` and `numTermRenameStr W U t` under `len(U) = lenT`. -/
def v0Ext_numTerm_extLen_rename (W U : Nat) (lenT t : NumTerm) :
    V0ExtProof [.eq (.len U) lenT] [.eq (t.substStrLen W lenT) (numTermRenameStr W U t)] :=
  .basicArith
    (fun γ h => by
      simp only [List.mem_append, List.mem_singleton] at h
      rcases h with rfl | rfl <;> rfl)
    (fun ρ L hA => ⟨_, List.mem_cons_self, by
      have heq := of_decide_eq_true (hA _ List.mem_cons_self)
      exact decide_eq_true (evalLen_extLen_rename W U lenT ρ L heq t)⟩)

private theorem numTermRenameStr_mapVar_comm (W Z : Nat) (ren : Nat → Nat) :
    ∀ t : NumTerm, numTermRenameStr W Z (t.mapVar ren) = (numTermRenameStr W Z t).mapVar ren
  | .var _ | .zero | .one => rfl
  | .len U => by by_cases h : U = W <;> simp [numTermRenameStr, NumTerm.mapVar, h]
  | .add a b => by
      dsimp only [NumTerm.mapVar, numTermRenameStr]
      rw [numTermRenameStr_mapVar_comm W Z ren a, numTermRenameStr_mapVar_comm W Z ren b]
  | .mul a b => by
      dsimp only [NumTerm.mapVar, numTermRenameStr]
      rw [numTermRenameStr_mapVar_comm W Z ren a, numTermRenameStr_mapVar_comm W Z ren b]

private theorem sigmaB0RenameStr_freshen_comm (W Z : Nat) (ren : Nat → Nat) :
    ∀ (φ : SigmaB0Form) (m : Nat),
      sigmaB0RenameStr W Z (φ.freshen ren m).1 = ((sigmaB0RenameStr W Z φ).freshen ren m).1 ∧
      (φ.freshen ren m).2 = ((sigmaB0RenameStr W Z φ).freshen ren m).2
  | .eq a b, m | .le a b, m | .lt a b, m => by
      simp [SigmaB0Form.freshen, sigmaB0RenameStr, numTermRenameStr_mapVar_comm]
  | .mem t U, m => by
      dsimp only [SigmaB0Form.freshen, sigmaB0RenameStr]
      by_cases h : U = W <;> simp [h, SigmaB0Form.freshen, numTermRenameStr_mapVar_comm]
  | .const _, _ => ⟨rfl, rfl⟩
  | .neg φ, m => by
      dsimp only [SigmaB0Form.freshen, sigmaB0RenameStr]
      have h1 := sigmaB0RenameStr_freshen_comm W Z ren φ m
      exact ⟨congrArg SigmaB0Form.neg h1.1, h1.2⟩
  | .and φ ψ, m | .or φ ψ, m => by
      dsimp only [SigmaB0Form.freshen, sigmaB0RenameStr]
      have h1 := sigmaB0RenameStr_freshen_comm W Z ren φ m
      have h2 := sigmaB0RenameStr_freshen_comm W Z ren ψ (φ.freshen ren m).2
      rw [h2.1, h2.2, h1.1, h1.2]; exact ⟨rfl, rfl⟩
  | .bAll x b φ, m | .bEx x b φ, m => by
      dsimp only [SigmaB0Form.freshen, sigmaB0RenameStr]
      have h1 := sigmaB0RenameStr_freshen_comm W Z (updateEnv ren x m) φ (m + 1)
      rw [numTermRenameStr_mapVar_comm, h1.1, h1.2]; exact ⟨rfl, rfl⟩

private theorem numTermRenameStr_substNum_comm (W Z x : Nat) (s : NumTerm) :
    ∀ t : NumTerm,
      numTermRenameStr W Z (t.substNum x s) = (numTermRenameStr W Z t).substNum x (numTermRenameStr W Z s)
  | .var y => by by_cases h : y = x <;> simp [numTermRenameStr, NumTerm.substNum, h]
  | .zero | .one => rfl
  | .len U => by by_cases h : U = W <;> simp [numTermRenameStr, NumTerm.substNum, h]
  | .add a b => by
      dsimp only [NumTerm.substNum, numTermRenameStr]
      rw [numTermRenameStr_substNum_comm W Z x s a, numTermRenameStr_substNum_comm W Z x s b]
  | .mul a b => by
      dsimp only [NumTerm.substNum, numTermRenameStr]
      rw [numTermRenameStr_substNum_comm W Z x s a, numTermRenameStr_substNum_comm W Z x s b]

private theorem sigmaB0RenameStr_substNumRaw_comm (W Z x : Nat) (s : NumTerm) :
    ∀ φ : SigmaB0Form,
      sigmaB0RenameStr W Z (φ.substNumRaw x s) =
        (sigmaB0RenameStr W Z φ).substNumRaw x (numTermRenameStr W Z s)
  | .eq a b | .le a b | .lt a b => by
      simp [sigmaB0RenameStr, SigmaB0Form.substNumRaw, numTermRenameStr_substNum_comm]
  | .mem t U => by
      dsimp only [SigmaB0Form.substNumRaw, sigmaB0RenameStr]
      by_cases h : U = W <;> simp [h, SigmaB0Form.substNumRaw, numTermRenameStr_substNum_comm]
  | .const _ => rfl
  | .neg φ => congrArg SigmaB0Form.neg (sigmaB0RenameStr_substNumRaw_comm W Z x s φ)
  | .and φ ψ | .or φ ψ => by
      dsimp only [SigmaB0Form.substNumRaw, sigmaB0RenameStr]
      rw [sigmaB0RenameStr_substNumRaw_comm W Z x s φ,
        sigmaB0RenameStr_substNumRaw_comm W Z x s ψ]
  | .bAll y b φ | .bEx y b φ => by
      dsimp only [SigmaB0Form.substNumRaw, sigmaB0RenameStr]
      by_cases h : y = x <;>
        simp [h, sigmaB0RenameStr, numTermRenameStr_substNum_comm,
          sigmaB0RenameStr_substNumRaw_comm W Z x s φ]

/-- Renaming a string variable in a `NumTerm` preserves `maxVar`. -/
theorem numTermRenameStr_maxVar (W Z : Nat) :
    ∀ t : NumTerm, (numTermRenameStr W Z t).maxVar = t.maxVar
  | .var _ | .zero | .one => rfl
  | .len U => by by_cases h : U = W <;> simp [numTermRenameStr, NumTerm.maxVar, h]
  | .add a b | .mul a b => by
      dsimp only [numTermRenameStr, NumTerm.maxVar]
      rw [numTermRenameStr_maxVar W Z a, numTermRenameStr_maxVar W Z b]

/-- Renaming a string variable in a `SigmaB0Form` preserves `maxVar`. -/
theorem sigmaB0RenameStr_maxVar (W Z : Nat) :
    ∀ φ : SigmaB0Form, (sigmaB0RenameStr W Z φ).maxVar = φ.maxVar
  | .eq a b | .le a b | .lt a b => by
      simp [sigmaB0RenameStr, SigmaB0Form.maxVar, numTermRenameStr_maxVar]
  | .mem t U => by
      dsimp only [sigmaB0RenameStr]
      by_cases h : U = W <;> simp [h, SigmaB0Form.maxVar, numTermRenameStr_maxVar]
  | .const _ => rfl
  | .neg φ => sigmaB0RenameStr_maxVar W Z φ
  | .and φ ψ | .or φ ψ => by
      dsimp only [sigmaB0RenameStr, SigmaB0Form.maxVar]
      rw [sigmaB0RenameStr_maxVar W Z φ, sigmaB0RenameStr_maxVar W Z ψ]
  | .bAll _ b φ | .bEx _ b φ => by
      dsimp only [sigmaB0RenameStr, SigmaB0Form.maxVar]
      rw [numTermRenameStr_maxVar, sigmaB0RenameStr_maxVar W Z φ]

private theorem sigmaB0RenameStr_substNum_comm (W Z x : Nat) (s : NumTerm) (φ : SigmaB0Form) :
    sigmaB0RenameStr W Z (φ.substNum x s) =
      (sigmaB0RenameStr W Z φ).substNum x (numTermRenameStr W Z s) := by
  dsimp only [SigmaB0Form.substNum]
  rw [sigmaB0RenameStr_maxVar, numTermRenameStr_maxVar,
    sigmaB0RenameStr_substNumRaw_comm, (sigmaB0RenameStr_freshen_comm W Z id φ _).1]

/-- Renaming unused string variable `W` in a `NumTerm` is the identity. -/
theorem numTermRenameStr_unused (W Z : Nat) :
    ∀ t : NumTerm, t.hasStrVar W = false → numTermRenameStr W Z t = t
  | .var _, _ | .zero, _ | .one, _ => rfl
  | .len U, h => by
      simp only [NumTerm.hasStrVar, decide_eq_false_iff_not] at h
      simp [numTermRenameStr, h]
  | .add a b, h | .mul a b, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [numTermRenameStr]
      rw [numTermRenameStr_unused W Z a h.1, numTermRenameStr_unused W Z b h.2]

private theorem sigmaB0RenameStr_unused (W Z : Nat) :
    ∀ φ : SigmaB0Form, φ.hasStrVar W = false → sigmaB0RenameStr W Z φ = φ
  | .eq a b, h | .le a b, h | .lt a b, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [sigmaB0RenameStr]
      rw [numTermRenameStr_unused W Z a h.1, numTermRenameStr_unused W Z b h.2]
  | .mem t U, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      simp [sigmaB0RenameStr, h.2, numTermRenameStr_unused W Z t h.1]
  | .const _, _ => rfl
  | .neg φ, h => congrArg SigmaB0Form.neg (sigmaB0RenameStr_unused W Z φ h)
  | .and φ ψ, h | .or φ ψ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [sigmaB0RenameStr]
      rw [sigmaB0RenameStr_unused W Z φ h.1, sigmaB0RenameStr_unused W Z ψ h.2]
  | .bAll x b φ, h | .bEx x b φ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [sigmaB0RenameStr]
      rw [numTermRenameStr_unused W Z b h.1, sigmaB0RenameStr_unused W Z φ h.2]

private theorem numTermRenameStr_substStrLen_comm (Y W Z : Nat) (lenT : NumTerm)
    (hWY : W ≠ Y) (hZY : Z ≠ Y) (hlenW : lenT.hasStrVar W = false) :
    ∀ t : NumTerm,
      numTermRenameStr W Z (t.substStrLen Y lenT) = (numTermRenameStr W Z t).substStrLen Y lenT
  | .var _ | .zero | .one => rfl
  | .len U => by
      dsimp only [NumTerm.substStrLen, numTermRenameStr]
      by_cases hUY : U = Y
      · simp [hUY, hWY.symm, numTermRenameStr_unused W Z lenT hlenW]
      · by_cases hUW : U = W
        · simp [hUY, hUW, hWY, hZY, numTermRenameStr, NumTerm.substStrLen]
        · simp [hUY, hUW, numTermRenameStr, NumTerm.substStrLen]
  | .add a b => by
      dsimp only [NumTerm.substStrLen, numTermRenameStr]
      rw [numTermRenameStr_substStrLen_comm Y W Z lenT hWY hZY hlenW a,
        numTermRenameStr_substStrLen_comm Y W Z lenT hWY hZY hlenW b]
  | .mul a b => by
      dsimp only [NumTerm.substStrLen, numTermRenameStr]
      rw [numTermRenameStr_substStrLen_comm Y W Z lenT hWY hZY hlenW a,
        numTermRenameStr_substStrLen_comm Y W Z lenT hWY hZY hlenW b]

private theorem sigmaB0RenameStr_substStrRaw_comm (Y W Z : Nat) (F : SigmaB0StrDef)
    (hWY : W ≠ Y) (hZY : Z ≠ Y) (hF : strDefMaxStrVar F < W) :
    ∀ φ : SigmaB0Form,
      sigmaB0RenameStr W Z (φ.substStrRaw Y F) = (sigmaB0RenameStr W Z φ).substStrRaw Y F
  | .eq a b | .le a b | .lt a b => by
      dsimp only [strDefMaxStrVar] at hF
      have hlenW : F.lenTerm.hasStrVar W = false := numTerm_hasStrVar_of_gt F.lenTerm (by omega)
      simp only [sigmaB0RenameStr, SigmaB0Form.substStrRaw,
        numTermRenameStr_substStrLen_comm Y W Z F.lenTerm hWY hZY hlenW]
  | .mem t U => by
      dsimp only [strDefMaxStrVar] at hF
      have hlenW : F.lenTerm.hasStrVar W = false := numTerm_hasStrVar_of_gt F.lenTerm (by omega)
      have hbitW : F.bitForm.hasStrVar W = false := sigmaB0_hasStrVar_of_gt F.bitForm (by omega)
      dsimp only [SigmaB0Form.substStrRaw, sigmaB0RenameStr]
      by_cases hUY : U = Y
      · simp only [hUY, ↓reduceIte, hWY.symm, sigmaB0RenameStr, SigmaB0Form.substStrRaw,
          numTermRenameStr_substStrLen_comm Y W Z F.lenTerm hWY hZY hlenW,
          numTermRenameStr_unused W Z F.lenTerm hlenW,
          sigmaB0RenameStr_substNum_comm,
          sigmaB0RenameStr_unused W Z F.bitForm hbitW]
      · by_cases hUW : U = W
        · simp only [hUY, hUW, hWY, hZY, ↓reduceIte, sigmaB0RenameStr, SigmaB0Form.substStrRaw,
            numTermRenameStr_substStrLen_comm Y W Z F.lenTerm hWY hZY hlenW]
        · simp only [hUY, hUW, ↓reduceIte, sigmaB0RenameStr, SigmaB0Form.substStrRaw,
            numTermRenameStr_substStrLen_comm Y W Z F.lenTerm hWY hZY hlenW]
  | .const _ => rfl
  | .neg φ => congrArg SigmaB0Form.neg (sigmaB0RenameStr_substStrRaw_comm Y W Z F hWY hZY hF φ)
  | .and φ ψ | .or φ ψ => by
      dsimp only [SigmaB0Form.substStrRaw, sigmaB0RenameStr]
      rw [sigmaB0RenameStr_substStrRaw_comm Y W Z F hWY hZY hF φ,
        sigmaB0RenameStr_substStrRaw_comm Y W Z F hWY hZY hF ψ]
  | .bAll x b φ | .bEx x b φ => by
      dsimp only [strDefMaxStrVar] at hF
      have hlenW : F.lenTerm.hasStrVar W = false := numTerm_hasStrVar_of_gt F.lenTerm (by omega)
      dsimp only [SigmaB0Form.substStrRaw, sigmaB0RenameStr]
      rw [numTermRenameStr_substStrLen_comm Y W Z F.lenTerm hWY hZY hlenW,
        sigmaB0RenameStr_substStrRaw_comm Y W Z F hWY hZY hF φ]

private theorem sigmaB0RenameStr_substStr_comm (Y W Z : Nat) (F : SigmaB0StrDef)
    (hWY : W ≠ Y) (hZY : Z ≠ Y) (hF : strDefMaxStrVar F < W) (φ : SigmaB0Form) :
    sigmaB0RenameStr W Z (φ.substStr Y F) = (sigmaB0RenameStr W Z φ).substStr Y F := by
  dsimp only [SigmaB0Form.substStr]
  rw [sigmaB0RenameStr_maxVar, sigmaB0RenameStr_substStrRaw_comm Y W Z F hWY hZY hF,
    (sigmaB0RenameStr_freshen_comm W Z id φ _).1]

/-- Renaming `W ↦ Z` commutes with `SOFormula.substStrRaw Y F` when `W, Z ≠ Y` and `W` is fresh
in `F`. -/
theorem soRenameStr_substStrRaw_comm (Y W Z : Nat) (F : SigmaB0StrDef)
    (hWY : W ≠ Y) (hZY : Z ≠ Y) (hF : strDefMaxStrVar F < W) :
    ∀ φ : SOFormula,
      (φ.substStrRaw Y F).renameStr W Z = (φ.renameStr W Z).substStrRaw Y F
  | .s0 φ => congrArg SOFormula.s0 (sigmaB0RenameStr_substStr_comm Y W Z F hWY hZY hF φ)
  | .neg φ => congrArg SOFormula.neg (soRenameStr_substStrRaw_comm Y W Z F hWY hZY hF φ)
  | .and φ ψ => by
      dsimp only [SOFormula.substStrRaw, SOFormula.renameStr]
      rw [soRenameStr_substStrRaw_comm Y W Z F hWY hZY hF φ,
        soRenameStr_substStrRaw_comm Y W Z F hWY hZY hF ψ]
  | .or φ ψ => by
      dsimp only [SOFormula.substStrRaw, SOFormula.renameStr]
      rw [soRenameStr_substStrRaw_comm Y W Z F hWY hZY hF φ,
        soRenameStr_substStrRaw_comm Y W Z F hWY hZY hF ψ]
  | .imp φ ψ => by
      dsimp only [SOFormula.substStrRaw, SOFormula.renameStr]
      rw [soRenameStr_substStrRaw_comm Y W Z F hWY hZY hF φ,
        soRenameStr_substStrRaw_comm Y W Z F hWY hZY hF ψ]
  | .bAll x b φ => by
      dsimp only [strDefMaxStrVar] at hF
      have hlenW : F.lenTerm.hasStrVar W = false := numTerm_hasStrVar_of_gt F.lenTerm (by omega)
      dsimp only [SOFormula.substStrRaw, SOFormula.renameStr]
      rw [numTermRenameStr_substStrLen_comm Y W Z F.lenTerm hWY hZY hlenW,
        soRenameStr_substStrRaw_comm Y W Z F hWY hZY hF φ]
  | .bEx x b φ => by
      dsimp only [strDefMaxStrVar] at hF
      have hlenW : F.lenTerm.hasStrVar W = false := numTerm_hasStrVar_of_gt F.lenTerm (by omega)
      dsimp only [SOFormula.substStrRaw, SOFormula.renameStr]
      rw [numTermRenameStr_substStrLen_comm Y W Z F.lenTerm hWY hZY hlenW,
        soRenameStr_substStrRaw_comm Y W Z F hWY hZY hF φ]
  | .exStr V t φ => by
      dsimp only [strDefMaxStrVar] at hF
      have hlenW : F.lenTerm.hasStrVar W = false := numTerm_hasStrVar_of_gt F.lenTerm (by omega)
      dsimp only [SOFormula.substStrRaw, SOFormula.renameStr]
      rw [numTermRenameStr_substStrLen_comm Y W Z F.lenTerm hWY hZY hlenW]
      by_cases hVY : V = Y
      · subst hVY
        have hVW : V ≠ W := hWY.symm
        simp only [↓reduceIte, hVW, SOFormula.renameStr, SOFormula.substStrRaw]
      · by_cases hVW : V = W
        · subst hVW
          simp only [hVY, hZY, ↓reduceIte, SOFormula.renameStr, SOFormula.substStrRaw]
        · simp only [hVY, hVW, ↓reduceIte, SOFormula.renameStr, SOFormula.substStrRaw,
            soRenameStr_substStrRaw_comm Y W Z F hWY hZY hF φ]
  | .allStr V t φ => by
      dsimp only [strDefMaxStrVar] at hF
      have hlenW : F.lenTerm.hasStrVar W = false := numTerm_hasStrVar_of_gt F.lenTerm (by omega)
      dsimp only [SOFormula.substStrRaw, SOFormula.renameStr]
      rw [numTermRenameStr_substStrLen_comm Y W Z F.lenTerm hWY hZY hlenW]
      by_cases hVY : V = Y
      · subst hVY
        have hVW : V ≠ W := hWY.symm
        simp only [↓reduceIte, hVW, SOFormula.renameStr, SOFormula.substStrRaw]
      · by_cases hVW : V = W
        · subst hVW
          simp only [hVY, hZY, ↓reduceIte, SOFormula.renameStr, SOFormula.substStrRaw]
        · simp only [hVY, hVW, ↓reduceIte, SOFormula.renameStr, SOFormula.substStrRaw,
            soRenameStr_substStrRaw_comm Y W Z F hWY hZY hF φ]

private theorem numTermRenameStr_comm (W U V Z : Nat)
    (hWV : W ≠ V) (hWZ : W ≠ Z) (hUV : U ≠ V) (hUZ : U ≠ Z) :
    ∀ t : NumTerm,
      numTermRenameStr W U (numTermRenameStr V Z t) = numTermRenameStr V Z (numTermRenameStr W U t)
  | .var _ | .zero | .one => rfl
  | .len X => by
      by_cases hXV : X = V <;> by_cases hXW : X = W <;>
        simp [numTermRenameStr, hXV, hXW, hWV, hWV.symm, hWZ, hWZ.symm, hUV, hUV.symm, hUZ, hUZ.symm]
  | .add a b => by
      dsimp only [numTermRenameStr]
      rw [numTermRenameStr_comm W U V Z hWV hWZ hUV hUZ a,
        numTermRenameStr_comm W U V Z hWV hWZ hUV hUZ b]
  | .mul a b => by
      dsimp only [numTermRenameStr]
      rw [numTermRenameStr_comm W U V Z hWV hWZ hUV hUZ a,
        numTermRenameStr_comm W U V Z hWV hWZ hUV hUZ b]

private theorem sigmaB0RenameStr_comm (W U V Z : Nat)
    (hWV : W ≠ V) (hWZ : W ≠ Z) (hUV : U ≠ V) (hUZ : U ≠ Z) :
    ∀ φ : SigmaB0Form,
      sigmaB0RenameStr W U (sigmaB0RenameStr V Z φ) = sigmaB0RenameStr V Z (sigmaB0RenameStr W U φ)
  | .eq a b | .le a b | .lt a b => by
      simp [sigmaB0RenameStr, numTermRenameStr_comm W U V Z hWV hWZ hUV hUZ]
  | .mem t X => by
      by_cases hXV : X = V <;> by_cases hXW : X = W <;>
        simp [sigmaB0RenameStr, hXV, hXW, hWV, hWV.symm, hWZ, hWZ.symm, hUV, hUV.symm,
          hUZ, hUZ.symm, numTermRenameStr_comm W U V Z hWV hWZ hUV hUZ]
  | .const _ => rfl
  | .neg φ => congrArg SigmaB0Form.neg (sigmaB0RenameStr_comm W U V Z hWV hWZ hUV hUZ φ)
  | .and φ ψ | .or φ ψ => by
      dsimp only [sigmaB0RenameStr]
      rw [sigmaB0RenameStr_comm W U V Z hWV hWZ hUV hUZ φ,
        sigmaB0RenameStr_comm W U V Z hWV hWZ hUV hUZ ψ]
  | .bAll x b φ | .bEx x b φ => by
      dsimp only [sigmaB0RenameStr]
      rw [numTermRenameStr_comm W U V Z hWV hWZ hUV hUZ b,
        sigmaB0RenameStr_comm W U V Z hWV hWZ hUV hUZ φ]

/-- Disjoint string-variable renamings `W ↦ U` and `V ↦ Z` commute on `SOFormula`. -/
theorem soRenameStr_comm (W U V Z : Nat)
    (hWV : W ≠ V) (hWZ : W ≠ Z) (hUV : U ≠ V) (hUZ : U ≠ Z) :
    ∀ φ : SOFormula,
      (φ.renameStr V Z).renameStr W U = (φ.renameStr W U).renameStr V Z
  | .s0 φ => congrArg SOFormula.s0 (sigmaB0RenameStr_comm W U V Z hWV hWZ hUV hUZ φ)
  | .neg φ => congrArg SOFormula.neg (soRenameStr_comm W U V Z hWV hWZ hUV hUZ φ)
  | .and φ ψ => by
      dsimp only [SOFormula.renameStr]
      rw [soRenameStr_comm W U V Z hWV hWZ hUV hUZ φ,
        soRenameStr_comm W U V Z hWV hWZ hUV hUZ ψ]
  | .or φ ψ => by
      dsimp only [SOFormula.renameStr]
      rw [soRenameStr_comm W U V Z hWV hWZ hUV hUZ φ,
        soRenameStr_comm W U V Z hWV hWZ hUV hUZ ψ]
  | .imp φ ψ => by
      dsimp only [SOFormula.renameStr]
      rw [soRenameStr_comm W U V Z hWV hWZ hUV hUZ φ,
        soRenameStr_comm W U V Z hWV hWZ hUV hUZ ψ]
  | .bAll x b φ => by
      dsimp only [SOFormula.renameStr]
      rw [numTermRenameStr_comm W U V Z hWV hWZ hUV hUZ b,
        soRenameStr_comm W U V Z hWV hWZ hUV hUZ φ]
  | .bEx x b φ => by
      dsimp only [SOFormula.renameStr]
      rw [numTermRenameStr_comm W U V Z hWV hWZ hUV hUZ b,
        soRenameStr_comm W U V Z hWV hWZ hUV hUZ φ]
  | .exStr X t φ => by
      dsimp only [SOFormula.renameStr]
      rw [numTermRenameStr_comm W U V Z hWV hWZ hUV hUZ t]
      by_cases hXV : X = V
      · subst hXV
        simp only [↓reduceIte, hWV.symm, SOFormula.renameStr]
      · by_cases hXW : X = W
        · subst hXW
          simp only [hXV, ↓reduceIte, SOFormula.renameStr]
        · simp only [hXV, hXW, ↓reduceIte, SOFormula.renameStr,
            soRenameStr_comm W U V Z hWV hWZ hUV hUZ φ]
  | .allStr X t φ => by
      dsimp only [SOFormula.renameStr]
      rw [numTermRenameStr_comm W U V Z hWV hWZ hUV hUZ t]
      by_cases hXV : X = V
      · subst hXV
        simp only [↓reduceIte, hWV.symm, SOFormula.renameStr]
      · by_cases hXW : X = W
        · subst hXW
          simp only [hXV, ↓reduceIte, SOFormula.renameStr]
        · simp only [hXV, hXW, ↓reduceIte, SOFormula.renameStr,
            soRenameStr_comm W U V Z hWV hWZ hUV hUZ φ]

private theorem b0_boundVarsGe_renameStr (W Z lb : Nat) :
    ∀ φ : SigmaB0Form, φ.boundVarsGe lb → (sigmaB0RenameStr W Z φ).boundVarsGe lb
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => trivial
  | .neg φ, h => b0_boundVarsGe_renameStr W Z lb φ h
  | .and φ ψ, ⟨h1, h2⟩ | .or φ ψ, ⟨h1, h2⟩ =>
      ⟨b0_boundVarsGe_renameStr W Z lb φ h1, b0_boundVarsGe_renameStr W Z lb ψ h2⟩
  | .bAll _ _ φ, ⟨hx, h⟩ | .bEx _ _ φ, ⟨hx, h⟩ =>
      ⟨hx, b0_boundVarsGe_renameStr W Z lb φ h⟩

/-- `SOFormula.renameStr` preserves bound-variable lower bounds `boundsGe nN nS`. -/
theorem soBoundsGe_renameStr (W Z nN nS : Nat) :
    ∀ φ : SOFormula, φ.boundsGe nN nS → (φ.renameStr W Z).boundsGe nN nS
  | .s0 φ, h => b0_boundVarsGe_renameStr W Z nN φ h
  | .neg φ, h => soBoundsGe_renameStr W Z nN nS φ h
  | .and φ ψ, ⟨h1, h2⟩ | .or φ ψ, ⟨h1, h2⟩ | .imp φ ψ, ⟨h1, h2⟩ =>
      ⟨soBoundsGe_renameStr W Z nN nS φ h1, soBoundsGe_renameStr W Z nN nS ψ h2⟩
  | .bAll _ _ φ, ⟨hx, h⟩ | .bEx _ _ φ, ⟨hx, h⟩ =>
      ⟨hx, soBoundsGe_renameStr W Z nN nS φ h⟩
  | .exStr X _ φ, ⟨hX, h⟩ | .allStr X _ φ, ⟨hX, h⟩ => by
      dsimp only [SOFormula.renameStr, SOFormula.boundsGe]
      by_cases hXW : X = W
      · simp only [hXW, ↓reduceIte, SOFormula.boundsGe]; exact ⟨hXW ▸ hX, h⟩
      · simp only [hXW, ↓reduceIte, SOFormula.boundsGe]
        exact ⟨hX, soBoundsGe_renameStr W Z nN nS φ h⟩

/-- Predicate asserting all numeric quantifiers in `SOFormula` bind indices `≥ lb`. -/
def soNumBoundsGe (lb : Nat) : SOFormula → Prop
  | .s0 _ => True
  | .neg φ => soNumBoundsGe lb φ
  | .and φ ψ | .or φ ψ | .imp φ ψ => soNumBoundsGe lb φ ∧ soNumBoundsGe lb ψ
  | .bAll x _ φ | .bEx x _ φ => lb ≤ x ∧ soNumBoundsGe lb φ
  | .exStr _ _ φ | .allStr _ _ φ => soNumBoundsGe lb φ

/-- Extract `soNumBoundsGe nN` from `SOFormula.boundsGe nN nS`. -/
theorem soNumBoundsGe_of_boundsGe (nN nS : Nat) :
    ∀ φ : SOFormula, φ.boundsGe nN nS → soNumBoundsGe nN φ
  | .s0 _, _ => True.intro
  | .neg φ, h => soNumBoundsGe_of_boundsGe nN nS φ h
  | .and φ ψ, ⟨h1, h2⟩ | .or φ ψ, ⟨h1, h2⟩ | .imp φ ψ, ⟨h1, h2⟩ =>
      ⟨soNumBoundsGe_of_boundsGe nN nS φ h1, soNumBoundsGe_of_boundsGe nN nS ψ h2⟩
  | .bAll _ _ φ, ⟨hx, h⟩ | .bEx _ _ φ, ⟨hx, h⟩ => ⟨hx, soNumBoundsGe_of_boundsGe nN nS φ h⟩
  | .exStr _ _ φ, ⟨_, h⟩ | .allStr _ _ φ, ⟨_, h⟩ => soNumBoundsGe_of_boundsGe nN nS φ h

/-- `SOFormula.substStrRaw` preserves numeric binder lower bounds `soNumBoundsGe lb`. -/
theorem soNumBoundsGe_substStrRaw (Y : Nat) (F : SigmaB0StrDef) (lb : Nat) :
    ∀ φ : SOFormula, soNumBoundsGe lb φ → soNumBoundsGe lb (φ.substStrRaw Y F)
  | .s0 _, _ => True.intro
  | .neg φ, h => soNumBoundsGe_substStrRaw Y F lb φ h
  | .and φ ψ, ⟨h1, h2⟩ | .or φ ψ, ⟨h1, h2⟩ | .imp φ ψ, ⟨h1, h2⟩ =>
      ⟨soNumBoundsGe_substStrRaw Y F lb φ h1, soNumBoundsGe_substStrRaw Y F lb ψ h2⟩
  | .bAll _ _ φ, ⟨hx, h⟩ | .bEx _ _ φ, ⟨hx, h⟩ => ⟨hx, soNumBoundsGe_substStrRaw Y F lb φ h⟩
  | .exStr W _ φ, h | .allStr W _ φ, h => by
      dsimp only [SOFormula.substStrRaw]
      by_cases hWY : W = Y
      · simp only [hWY, ↓reduceIte, soNumBoundsGe]; exact h
      · simp only [hWY, ↓reduceIte, soNumBoundsGe]; exact soNumBoundsGe_substStrRaw Y F lb φ h

/-- When numeric bound variables satisfy `soNumBoundsGe (z + 1)` and `x < z + 1`, capture-free
`substNum` agrees with raw `substNumRaw`. -/
theorem soSubstNum_eq_substNumRaw_of_numBoundsGe (x z : Nat) :
    ∀ φ : SOFormula, soNumBoundsGe (z + 1) φ → x < z + 1 →
      φ.substNum x (.var z) = φ.substNumRaw x (.var z)
  | .s0 _, _, _ => rfl
  | .neg φ, h, hx => congrArg SOFormula.neg (soSubstNum_eq_substNumRaw_of_numBoundsGe x z φ h hx)
  | .and φ ψ, ⟨h1, h2⟩, hx => by
      dsimp only [SOFormula.substNum, SOFormula.substNumRaw]
      rw [soSubstNum_eq_substNumRaw_of_numBoundsGe x z φ h1 hx,
        soSubstNum_eq_substNumRaw_of_numBoundsGe x z ψ h2 hx]
  | .or φ ψ, ⟨h1, h2⟩, hx => by
      dsimp only [SOFormula.substNum, SOFormula.substNumRaw]
      rw [soSubstNum_eq_substNumRaw_of_numBoundsGe x z φ h1 hx,
        soSubstNum_eq_substNumRaw_of_numBoundsGe x z ψ h2 hx]
  | .imp φ ψ, ⟨h1, h2⟩, hx => by
      dsimp only [SOFormula.substNum, SOFormula.substNumRaw]
      rw [soSubstNum_eq_substNumRaw_of_numBoundsGe x z φ h1 hx,
        soSubstNum_eq_substNumRaw_of_numBoundsGe x z ψ h2 hx]
  | .bAll y b φ, ⟨hy, h⟩, hx => by
      dsimp only [SOFormula.substNum, SOFormula.substNumRaw]
      have hyx : y ≠ x := by omega
      have hnot : ¬ y ≤ (NumTerm.var z).maxVar := by dsimp [NumTerm.maxVar]; omega
      simp [hyx, hnot, soSubstNum_eq_substNumRaw_of_numBoundsGe x z φ h hx]
  | .bEx y b φ, ⟨hy, h⟩, hx => by
      dsimp only [SOFormula.substNum, SOFormula.substNumRaw]
      have hyx : y ≠ x := by omega
      have hnot : ¬ y ≤ (NumTerm.var z).maxVar := by dsimp [NumTerm.maxVar]; omega
      simp [hyx, hnot, soSubstNum_eq_substNumRaw_of_numBoundsGe x z φ h hx]
  | .exStr W t φ, h, hx => by
      dsimp only [SOFormula.substNum, SOFormula.substNumRaw]
      have hnot : (NumTerm.var z).hasStrVar W = false := rfl
      simp [hnot, soSubstNum_eq_substNumRaw_of_numBoundsGe x z φ h hx]
  | .allStr W t φ, h, hx => by
      dsimp only [SOFormula.substNum, SOFormula.substNumRaw]
      have hnot : (NumTerm.var z).hasStrVar W = false := rfl
      simp [hnot, soSubstNum_eq_substNumRaw_of_numBoundsGe x z φ h hx]

private theorem numTerm_substStrLen_substNumVar (Y : Nat) (lenT : NumTerm) (x z : Nat)
    (hx : lenT.maxVar < x) :
    ∀ t : NumTerm, (t.substStrLen Y lenT).substNum x (.var z) =
      (t.substNum x (.var z)).substStrLen Y lenT
  | .var y => by by_cases h : y = x <;> simp [NumTerm.substStrLen, NumTerm.substNum, h]
  | .zero | .one => rfl
  | .len Z => by
      dsimp only [NumTerm.substStrLen, NumTerm.substNum]
      by_cases hZY : Z = Y
      · subst hZY
        have hunused : numHasNumVar x lenT = false := by
          by_contra htr
          simp only [Bool.not_eq_false] at htr
          have hle := numHasNumVar_le_maxVar lenT x htr
          omega
        have hfix : ∀ u : NumTerm, numHasNumVar x u = false → u.substNum x (.var z) = u := by
          intro u; induction u with
          | var w => intro h; simp only [numHasNumVar, beq_eq_false_iff_ne] at h; simp [NumTerm.substNum, h]
          | zero | one | len _ => intro _; rfl
          | add a b ia ib =>
              intro h; simp only [numHasNumVar, Bool.or_eq_false_iff] at h
              dsimp only [NumTerm.substNum]; rw [ia h.1, ib h.2]
          | mul a b ia ib =>
              intro h; simp only [numHasNumVar, Bool.or_eq_false_iff] at h
              dsimp only [NumTerm.substNum]; rw [ia h.1, ib h.2]
        simp [hfix lenT hunused]
      · simp [hZY, NumTerm.substNum, NumTerm.substStrLen]
  | .add a b => by
      dsimp only [NumTerm.substStrLen, NumTerm.substNum]
      rw [numTerm_substStrLen_substNumVar Y lenT x z hx a,
        numTerm_substStrLen_substNumVar Y lenT x z hx b]
  | .mul a b => by
      dsimp only [NumTerm.substStrLen, NumTerm.substNum]
      rw [numTerm_substStrLen_substNumVar Y lenT x z hx a,
        numTerm_substStrLen_substNumVar Y lenT x z hx b]

private def canonSubstNumFVar (x z : Nat) : SOCanonNum → SOCanonNum
  | .nfvar y => if y = x then .nfvar z else .nfvar y
  | .add a b => .add (canonSubstNumFVar x z a) (canonSubstNumFVar x z b)
  | .mul a b => .mul (canonSubstNumFVar x z a) (canonSubstNumFVar x z b)
  | t => t

private def canonSubstB0FVar (x z : Nat) : SOCanonB0 → SOCanonB0
  | .eq a b => .eq (canonSubstNumFVar x z a) (canonSubstNumFVar x z b)
  | .le a b => .le (canonSubstNumFVar x z a) (canonSubstNumFVar x z b)
  | .lt a b => .lt (canonSubstNumFVar x z a) (canonSubstNumFVar x z b)
  | .mem t ob k => .mem (canonSubstNumFVar x z t) ob k
  | .const b => .const b
  | .neg φ => .neg (canonSubstB0FVar x z φ)
  | .and φ ψ => .and (canonSubstB0FVar x z φ) (canonSubstB0FVar x z ψ)
  | .or φ ψ => .or (canonSubstB0FVar x z φ) (canonSubstB0FVar x z ψ)
  | .bAll b φ => .bAll (canonSubstNumFVar x z b) (canonSubstB0FVar x z φ)
  | .bEx b φ => .bEx (canonSubstNumFVar x z b) (canonSubstB0FVar x z φ)

private theorem canonSubstNumFVar_noop {x z : Nat} {envN envS : Nat → Option Nat} :
    ∀ t : NumTerm,
      (numHasNumVar x t = false ∨ envN x ≠ none) →
      canonSubstNumFVar x z (toSOCanonNum envN envS t) = toSOCanonNum envN envS t
  | .var y, h => by
      dsimp only [toSOCanonNum]
      cases h1 : envN y with
      | some k => rfl
      | none =>
          dsimp only [canonSubstNumFVar]
          by_cases hyx : y = x
          · subst hyx
            rcases h with hno | hne
            · simp [numHasNumVar] at hno
            · exact absurd h1 hne
          · simp [hyx]
  | .zero, _ | .one, _ => rfl
  | .len Z, _ => by dsimp only [toSOCanonNum]; cases envS Z <;> rfl
  | .add a b, h => by
      dsimp only [toSOCanonNum, canonSubstNumFVar]
      have ha : numHasNumVar x a = false ∨ envN x ≠ none :=
        h.imp (fun hh => by simp only [numHasNumVar, Bool.or_eq_false_iff] at hh; exact hh.1) id
      have hb : numHasNumVar x b = false ∨ envN x ≠ none :=
        h.imp (fun hh => by simp only [numHasNumVar, Bool.or_eq_false_iff] at hh; exact hh.2) id
      rw [canonSubstNumFVar_noop a ha, canonSubstNumFVar_noop b hb]
  | .mul a b, h => by
      dsimp only [toSOCanonNum, canonSubstNumFVar]
      have ha : numHasNumVar x a = false ∨ envN x ≠ none :=
        h.imp (fun hh => by simp only [numHasNumVar, Bool.or_eq_false_iff] at hh; exact hh.1) id
      have hb : numHasNumVar x b = false ∨ envN x ≠ none :=
        h.imp (fun hh => by simp only [numHasNumVar, Bool.or_eq_false_iff] at hh; exact hh.2) id
      rw [canonSubstNumFVar_noop a ha, canonSubstNumFVar_noop b hb]

private theorem canonSubstB0FVar_noop {x z : Nat} :
    ∀ (φ : SigmaB0Form) (envN envS : Nat → Option Nat),
      (b0HasFreeNum x φ = false ∨ envN x ≠ none) →
      canonSubstB0FVar x z (toSOCanonB0 envN envS φ) = toSOCanonB0 envN envS φ
  | .eq a b, eN, eS, h | .le a b, eN, eS, h | .lt a b, eN, eS, h => by
      dsimp only [toSOCanonB0, canonSubstB0FVar]
      have ha : numHasNumVar x a = false ∨ eN x ≠ none :=
        h.imp (fun hh => by simp only [b0HasFreeNum, Bool.or_eq_false_iff] at hh; exact hh.1) id
      have hb : numHasNumVar x b = false ∨ eN x ≠ none :=
        h.imp (fun hh => by simp only [b0HasFreeNum, Bool.or_eq_false_iff] at hh; exact hh.2) id
      rw [canonSubstNumFVar_noop a ha, canonSubstNumFVar_noop b hb]
  | .mem t Z, eN, eS, h => by
      dsimp only [toSOCanonB0]
      have ht : numHasNumVar x t = false ∨ eN x ≠ none :=
        h.imp (fun hh => by simp only [b0HasFreeNum] at hh; exact hh) id
      cases eS Z <;> simp only [canonSubstB0FVar, canonSubstNumFVar_noop t ht]
  | .const _, _, _, _ => rfl
  | .neg φ, eN, eS, h => congrArg SOCanonB0.neg (canonSubstB0FVar_noop φ eN eS h)
  | .and φ ψ, eN, eS, h | .or φ ψ, eN, eS, h => by
      dsimp only [toSOCanonB0, canonSubstB0FVar]
      have h1 : b0HasFreeNum x φ = false ∨ eN x ≠ none :=
        h.imp (fun hh => by simp only [b0HasFreeNum, Bool.or_eq_false_iff] at hh; exact hh.1) id
      have h2 : b0HasFreeNum x ψ = false ∨ eN x ≠ none :=
        h.imp (fun hh => by simp only [b0HasFreeNum, Bool.or_eq_false_iff] at hh; exact hh.2) id
      rw [canonSubstB0FVar_noop φ eN eS h1, canonSubstB0FVar_noop ψ eN eS h2]
  | .bAll y b φ, eN, eS, h | .bEx y b φ, eN, eS, h => by
      dsimp only [toSOCanonB0, canonSubstB0FVar]
      have hb : numHasNumVar x b = false ∨ eN x ≠ none :=
        h.imp (fun hh => by simp only [b0HasFreeNum, Bool.or_eq_false_iff] at hh; exact hh.1) id
      have hφ : b0HasFreeNum x φ = false ∨ pushDBEnv y eN x ≠ none := by
        by_cases hyx : y = x
        · subst hyx; right; simp [pushDBEnv]
        · rcases h with hh | hh
          · simp only [b0HasFreeNum, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
              Bool.not_eq_false', beq_iff_eq] at hh
            left; exact hh.2.resolve_left hyx
          · right; simp [pushDBEnv, Ne.symm hyx, hh]
      rw [canonSubstNumFVar_noop b hb, canonSubstB0FVar_noop φ (pushDBEnv y eN) eS hφ]

private theorem toSOCanonNum_substNumVar_fvar (x z : Nat) (envN envS : Nat → Option Nat)
    (hx : envN x = none) (hz : envN z = none) :
    ∀ t : NumTerm,
      toSOCanonNum envN envS (t.substNum x (.var z)) =
        canonSubstNumFVar x z (toSOCanonNum envN envS t)
  | .var y => by
      dsimp only [NumTerm.substNum, toSOCanonNum]
      by_cases hyx : y = x
      · subst hyx; simp [hx, hz, toSOCanonNum, canonSubstNumFVar]
      · cases h1 : envN y <;> simp [hyx, h1, toSOCanonNum, canonSubstNumFVar]
  | .zero | .one => rfl
  | .len Z => by dsimp only [NumTerm.substNum, toSOCanonNum]; cases envS Z <;> rfl
  | .add a b => by
      dsimp only [NumTerm.substNum, toSOCanonNum, canonSubstNumFVar]
      rw [toSOCanonNum_substNumVar_fvar x z envN envS hx hz a,
        toSOCanonNum_substNumVar_fvar x z envN envS hx hz b]
  | .mul a b => by
      dsimp only [NumTerm.substNum, toSOCanonNum, canonSubstNumFVar]
      rw [toSOCanonNum_substNumVar_fvar x z envN envS hx hz a,
        toSOCanonNum_substNumVar_fvar x z envN envS hx hz b]

private theorem toSOCanonB0_substNumRaw_fvar (x z : Nat) :
    ∀ (φ : SigmaB0Form) (envN envS : Nat → Option Nat),
      φ.boundVarsGe (max x z + 1) → envN x = none → envN z = none →
      toSOCanonB0 envN envS (φ.substNumRaw x (.var z)) =
        canonSubstB0FVar x z (toSOCanonB0 envN envS φ)
  | .eq a b, eN, eS, _, hx, hz | .le a b, eN, eS, _, hx, hz | .lt a b, eN, eS, _, hx, hz => by
      dsimp only [SigmaB0Form.substNumRaw, toSOCanonB0, canonSubstB0FVar]
      rw [toSOCanonNum_substNumVar_fvar x z eN eS hx hz a,
        toSOCanonNum_substNumVar_fvar x z eN eS hx hz b]
  | .mem t Z, eN, eS, _, hx, hz => by
      dsimp only [SigmaB0Form.substNumRaw, toSOCanonB0]
      cases eS Z <;> simp only [canonSubstB0FVar, toSOCanonNum_substNumVar_fvar x z eN eS hx hz t]
  | .const _, _, _, _, _, _ => rfl
  | .neg φ, eN, eS, hbv, hx, hz =>
      congrArg SOCanonB0.neg (toSOCanonB0_substNumRaw_fvar x z φ eN eS hbv hx hz)
  | .and φ ψ, eN, eS, ⟨h1, h2⟩, hx, hz | .or φ ψ, eN, eS, ⟨h1, h2⟩, hx, hz => by
      dsimp only [SigmaB0Form.substNumRaw, toSOCanonB0, canonSubstB0FVar]
      rw [toSOCanonB0_substNumRaw_fvar x z φ eN eS h1 hx hz,
        toSOCanonB0_substNumRaw_fvar x z ψ eN eS h2 hx hz]
  | .bAll y b φ, eN, eS, ⟨hy, hbd⟩, hx, hz | .bEx y b φ, eN, eS, ⟨hy, hbd⟩, hx, hz => by
      have hyx : y ≠ x := by omega
      have hyz : y ≠ z := by omega
      dsimp only [SigmaB0Form.substNumRaw, toSOCanonB0, canonSubstB0FVar]
      simp only [hyx, ↓reduceIte, toSOCanonB0, canonSubstB0FVar]
      rw [toSOCanonNum_substNumVar_fvar x z eN eS hx hz b]
      congr 1
      refine toSOCanonB0_substNumRaw_fvar x z φ (pushDBEnv y eN) eS hbd ?_ ?_ <;>
        simp [pushDBEnv, hyx.symm, hyz.symm, hx, hz]

private theorem restrictDBEnv_congr_b0 (φ : SigmaB0Form) (M : Nat) (hM : φ.maxVar < M)
    (envN envS : Nat → Option Nat) :
    toSOCanonB0 (restrictDBEnv M envN) envS φ = toSOCanonB0 envN envS φ :=
  toSOCanonB0_congr_free φ (restrictDBEnv M envN) envN envS fun y hy => by
    have hle := b0HasFreeNum_le_maxVar φ y hy
    simp [restrictDBEnv, Nat.lt_of_le_of_lt hle hM]

private theorem numHasNumVar_substNum_gen (x : Nat) (s : NumTerm) :
    ∀ (t : NumTerm) (y : Nat), numHasNumVar y (t.substNum x s) = true →
      numHasNumVar y s = true ∨ (y ≠ x ∧ numHasNumVar y t = true)
  | .var u, y, h => by
      dsimp only [NumTerm.substNum] at h
      by_cases hux : u = x
      · simp only [hux, ↓reduceIte] at h; exact Or.inl h
      · simp only [hux, ↓reduceIte, numHasNumVar, beq_iff_eq] at h
        subst h; exact Or.inr ⟨hux, by simp [numHasNumVar]⟩
  | .add a b, y, h | .mul a b, y, h => by
      simp only [NumTerm.substNum, numHasNumVar, Bool.or_eq_true] at h
      rcases h with h | h
      · exact (numHasNumVar_substNum_gen x s a y h).imp id fun ⟨hne, ha⟩ =>
          ⟨hne, by simp [numHasNumVar, ha]⟩
      · exact (numHasNumVar_substNum_gen x s b y h).imp id fun ⟨hne, hb⟩ =>
          ⟨hne, by simp [numHasNumVar, hb]⟩

private theorem b0HasFreeNum_substNumRaw_gen (x : Nat) (s : NumTerm) :
    ∀ (φ : SigmaB0Form) (y : Nat), b0HasFreeNum y (φ.substNumRaw x s) = true →
      numHasNumVar y s = true ∨ (y ≠ x ∧ b0HasFreeNum y φ = true)
  | .eq a b, y, h | .le a b, y, h | .lt a b, y, h => by
      simp only [SigmaB0Form.substNumRaw, b0HasFreeNum, Bool.or_eq_true] at h
      rcases h with h | h
      · exact (numHasNumVar_substNum_gen x s a y h).imp id fun ⟨hne, ha⟩ =>
          ⟨hne, by simp [b0HasFreeNum, ha]⟩
      · exact (numHasNumVar_substNum_gen x s b y h).imp id fun ⟨hne, hb⟩ =>
          ⟨hne, by simp [b0HasFreeNum, hb]⟩
  | .mem t _, y, h => by
      simp only [SigmaB0Form.substNumRaw, b0HasFreeNum] at h
      exact (numHasNumVar_substNum_gen x s t y h).imp id fun ⟨hne, ht⟩ =>
        ⟨hne, by simp [b0HasFreeNum, ht]⟩
  | .neg φ, y, h => b0HasFreeNum_substNumRaw_gen x s φ y h
  | .and φ ψ, y, h | .or φ ψ, y, h => by
      simp only [SigmaB0Form.substNumRaw, b0HasFreeNum, Bool.or_eq_true] at h
      rcases h with h | h
      · exact (b0HasFreeNum_substNumRaw_gen x s φ y h).imp id fun ⟨hne, h1⟩ =>
          ⟨hne, by simp [b0HasFreeNum, h1]⟩
      · exact (b0HasFreeNum_substNumRaw_gen x s ψ y h).imp id fun ⟨hne, h2⟩ =>
          ⟨hne, by simp [b0HasFreeNum, h2]⟩
  | .bAll w b φ, y, h | .bEx w b φ, y, h => by
      by_cases hwx : w = x <;> simp only [SigmaB0Form.substNumRaw, hwx, ↓reduceIte,
        b0HasFreeNum, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
      · rcases h with h | ⟨hne, hφ⟩
        · exact (numHasNumVar_substNum_gen x s b y h).imp id fun ⟨hyx, hb⟩ =>
            ⟨hyx, by simp [b0HasFreeNum, hb]⟩
        · rw [hwx]
          exact Or.inr ⟨hne.symm, by simp [b0HasFreeNum, hne, hφ]⟩
      · rcases h with h | ⟨hne, hφ⟩
        · exact (numHasNumVar_substNum_gen x s b y h).imp id fun ⟨hyx, hb⟩ =>
            ⟨hyx, by simp [b0HasFreeNum, hb]⟩
        · exact (b0HasFreeNum_substNumRaw_gen x s φ y hφ).imp id fun ⟨hyx, hφ'⟩ =>
            ⟨hyx, by simp [b0HasFreeNum, hne, hφ']⟩

private theorem toSOCanonB0_substNum_fvar (x z : Nat) (φ : SigmaB0Form)
    (envN envS : Nat → Option Nat) (hx : envN x = none) (hz : envN z = none) :
    toSOCanonB0 envN envS (φ.substNum x (.var z)) =
      canonSubstB0FVar x z (toSOCanonB0 envN envS φ) := by
  let M := max φ.maxVar (max x z) + 1
  let eN := restrictDBEnv M envN
  have hfree : ∀ y, b0HasFreeNum y (φ.substNum x (.var z)) = true → y < M := by
    intro y hy
    dsimp only [SigmaB0Form.substNum] at hy
    set next := max φ.maxVar (NumTerm.var z).maxVar + 1
    rcases (b0HasFreeNum_substNumRaw_gen x (.var z) _ y hy) with hz' | ⟨_, hf⟩
    · simp only [numHasNumVar, beq_iff_eq] at hz'; subst hz'; dsimp [M]; omega
    · obtain ⟨u, hle, rfl, _⟩ := b0HasFreeNum_freshen φ id next y
        (fun w hw => by dsimp [id, next]; omega) hf
      dsimp [id, M]; omega
  have hEq1 : toSOCanonB0 envN envS (φ.substNum x (.var z)) =
      toSOCanonB0 eN envS (φ.substNum x (.var z)) :=
    (toSOCanonB0_congr_free _ eN envN envS fun y hy => by
      simp [eN, restrictDBEnv, hfree y hy]).symm
  have hEq2 : toSOCanonB0 eN envS (φ.freshen id M).1 = toSOCanonB0 eN envS φ :=
    toSOCanonB0_freshen_gt_maxVar φ id M eN eN envS (fun y hy => by dsimp [id, M]; omega)
      (fun _ _ => rfl) (fun _ _ _ => rfl)
  by_cases hxf : x ≤ φ.maxVar
  · have hEq3 : toSOCanonB0 eN envS (φ.substNum x (.var z)) =
        toSOCanonB0 eN envS ((φ.freshen id M).1.substNumRaw x (.var z)) := by
      dsimp only [SigmaB0Form.substNum]
      set n₁ := max φ.maxVar (NumTerm.var z).maxVar + 1
      refine toSOCanonB0_freshen_substNumRaw_congr φ x (.var z) (.var z) id id n₁ M eN eN envS envS
        rfl (by dsimp [n₁, NumTerm.maxVar]; omega) (by dsimp [M, NumTerm.maxVar]; omega)
        (by dsimp [n₁, NumTerm.maxVar]; omega) (by dsimp [M]; omega)
        (fun y hy => ⟨by dsimp [n₁]; omega, by dsimp [M]; omega⟩)
        (fun y _ => by
          by_cases hyx : y = x
          · subst hyx; left; simp [eN, restrictDBEnv, hx]
          · cases h1 : eN y with
            | none => left; exact ⟨h1, h1, rfl, rfl⟩
            | some k => right; exact ⟨k, h1, h1, hyx, hyx⟩)
        (fun _ _ => rfl)
    have hEq4 : toSOCanonB0 eN envS ((φ.freshen id M).1.substNumRaw x (.var z)) =
        canonSubstB0FVar x z (toSOCanonB0 eN envS (φ.freshen id M).1) :=
      toSOCanonB0_substNumRaw_fvar x z (φ.freshen id M).1 eN envS
        (boundVarsGe_mono (by dsimp [M]; omega) _ (SigmaB0Form.freshen_boundVarsGe id φ M))
        (by simp [eN, restrictDBEnv, hx]) (by simp [eN, restrictDBEnv, hz])
    rw [hEq1, hEq3, hEq4, hEq2, restrictDBEnv_congr_b0 φ M (by dsimp [M]; omega) envN envS]
  · have hun1 : b0HasFreeNum x φ = false := by
      by_contra htr
      simp only [Bool.not_eq_false] at htr
      exact hxf (b0HasFreeNum_le_maxVar φ x htr)
    have hun2 : b0HasFreeNum x (φ.freshen id (max φ.maxVar (NumTerm.var z).maxVar + 1)).1 = false := by
      by_contra htr
      simp only [Bool.not_eq_false] at htr
      set next := max φ.maxVar (NumTerm.var z).maxVar + 1
      obtain ⟨u, hle, heq, _⟩ := b0HasFreeNum_freshen φ id next x
        (fun w hw => by dsimp [id, next]; omega) htr
      dsimp [id] at heq; omega
    have hEq3 : toSOCanonB0 eN envS (φ.substNum x (.var z)) = toSOCanonB0 eN envS φ := by
      dsimp only [SigmaB0Form.substNum]
      set next := max φ.maxVar (NumTerm.var z).maxVar + 1
      rw [toSOCanonB0_substNumRaw_unused _ x (.var z) eN envS hun2]
      exact toSOCanonB0_freshen_gt_maxVar φ id next eN eN envS
        (fun w hw => by dsimp [id, next]; omega) (fun _ _ => rfl) (fun _ _ _ => rfl)
    rw [hEq1, hEq3, restrictDBEnv_congr_b0 φ M (by dsimp [M]; omega) envN envS,
      canonSubstB0FVar_noop φ envN envS (Or.inl hun1)]

private theorem b0_substNumRaw_unused_id (x : Nat) (s : NumTerm) :
    ∀ φ : SigmaB0Form, φ.boundVarsGe (x + 1) → b0HasFreeNum x φ = false →
      φ.substNumRaw x s = φ := by
  have hterm : ∀ t : NumTerm, numHasNumVar x t = false → t.substNum x s = t := by
    intro t; induction t with
    | var y => intro h; simp only [numHasNumVar, beq_eq_false_iff_ne] at h; simp [NumTerm.substNum, h]
    | zero | one | len _ => intro _; rfl
    | add a b ia ib =>
        intro h; simp only [numHasNumVar, Bool.or_eq_false_iff] at h
        dsimp only [NumTerm.substNum]; rw [ia h.1, ib h.2]
    | mul a b ia ib =>
        intro h; simp only [numHasNumVar, Bool.or_eq_false_iff] at h
        dsimp only [NumTerm.substNum]; rw [ia h.1, ib h.2]
  intro φ; induction φ with
  | eq a b | le a b | lt a b =>
      intro _ h; simp only [b0HasFreeNum, Bool.or_eq_false_iff] at h
      dsimp only [SigmaB0Form.substNumRaw]; rw [hterm a h.1, hterm b h.2]
  | mem t _ => intro _ h; dsimp only [SigmaB0Form.substNumRaw]; rw [hterm t h]
  | const _ => intro _ _; rfl
  | neg _ ih => intro hbv h; exact congrArg SigmaB0Form.neg (ih hbv h)
  | and _ _ i1 i2 | or _ _ i1 i2 =>
      intro ⟨hb1, hb2⟩ h; simp only [b0HasFreeNum, Bool.or_eq_false_iff] at h
      dsimp only [SigmaB0Form.substNumRaw]; rw [i1 hb1 h.1, i2 hb2 h.2]
  | bAll y b _ ih | bEx y b _ ih =>
      intro ⟨hy, hb⟩ h
      have hyx : y ≠ x := by omega
      simp only [b0HasFreeNum, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        Bool.not_eq_false', beq_iff_eq] at h
      dsimp only [SigmaB0Form.substNumRaw]
      simp only [hyx, ↓reduceIte, hterm b h.1, ih hb (h.2.resolve_left hyx)]

private theorem numTerm_substNum_maxVar (x : Nat) (s : NumTerm) :
    ∀ t : NumTerm, (t.substNum x s).maxVar ≤ max t.maxVar s.maxVar
  | .var y => by
      dsimp only [NumTerm.substNum]
      by_cases h : y = x <;> simp [h, NumTerm.maxVar]
  | .zero | .one | .len _ => by simp [NumTerm.substNum, NumTerm.maxVar]
  | .add a b => by
      have ha := numTerm_substNum_maxVar x s a
      have hb := numTerm_substNum_maxVar x s b
      dsimp only [NumTerm.substNum, NumTerm.maxVar]; omega
  | .mul a b => by
      have ha := numTerm_substNum_maxVar x s a
      have hb := numTerm_substNum_maxVar x s b
      dsimp only [NumTerm.substNum, NumTerm.maxVar]; omega

private theorem b0HasFreeNum_substNum_has (x : Nat) (s : NumTerm) (φ : SigmaB0Form) (y : Nat)
    (hy : b0HasFreeNum y (φ.substNum x s) = true) :
    numHasNumVar y s = true ∨ (y ≠ x ∧ b0HasFreeNum y φ = true) := by
  dsimp only [SigmaB0Form.substNum] at hy
  set next := max φ.maxVar s.maxVar + 1
  rcases b0HasFreeNum_substNumRaw_gen x s (φ.freshen id next).1 y hy with hs | ⟨hne, hf⟩
  · exact Or.inl hs
  · obtain ⟨u, _, rfl, hu⟩ := b0HasFreeNum_freshen φ id next y
      (fun w hw => by dsimp [id, next]; omega) hf
    exact Or.inr ⟨hne, hu⟩

private theorem b0HasFreeNum_substNum_le (x : Nat) (s : NumTerm) (φ : SigmaB0Form) (y : Nat)
    (hy : b0HasFreeNum y (φ.substNum x s) = true) :
    y ≤ max φ.maxVar s.maxVar := by
  rcases b0HasFreeNum_substNum_has x s φ y hy with hs | ⟨_, hf⟩
  · exact Nat.le_trans (numHasNumVar_le_maxVar s y hs) (Nat.le_max_right _ _)
  · exact Nat.le_trans (b0HasFreeNum_le_maxVar φ y hf) (Nat.le_max_left _ _)

private theorem b0_substNumRaw_comm_unused (w x : Nat) (s t : NumTerm) :
    ∀ φ : SigmaB0Form, φ.boundVarsGe (x + 1) → b0HasFreeNum x φ = false →
      (φ.substNumRaw w s).substNumRaw x t = φ.substNumRaw w (s.substNum x t) := by
  have hterm : ∀ u : NumTerm, numHasNumVar x u = false →
      (u.substNum w s).substNum x t = u.substNum w (s.substNum x t) := by
    intro u; induction u with
    | var y =>
        intro h; simp only [numHasNumVar, beq_eq_false_iff_ne] at h
        by_cases hyw : y = w <;> simp [NumTerm.substNum, hyw, h]
    | zero | one | len _ => intro _; rfl
    | add a b ia ib =>
        intro h; simp only [numHasNumVar, Bool.or_eq_false_iff] at h
        dsimp only [NumTerm.substNum]; rw [ia h.1, ib h.2]
    | mul a b ia ib =>
        intro h; simp only [numHasNumVar, Bool.or_eq_false_iff] at h
        dsimp only [NumTerm.substNum]; rw [ia h.1, ib h.2]
  intro φ; induction φ with
  | eq a b | le a b | lt a b =>
      intro _ h; simp only [b0HasFreeNum, Bool.or_eq_false_iff] at h
      dsimp only [SigmaB0Form.substNumRaw]; rw [hterm a h.1, hterm b h.2]
  | mem u _ => intro _ h; dsimp only [SigmaB0Form.substNumRaw]; rw [hterm u h]
  | const _ => intro _ _; rfl
  | neg _ ih => intro hbv h; exact congrArg SigmaB0Form.neg (ih hbv h)
  | and _ _ i1 i2 | or _ _ i1 i2 =>
      intro ⟨hb1, hb2⟩ h; simp only [b0HasFreeNum, Bool.or_eq_false_iff] at h
      dsimp only [SigmaB0Form.substNumRaw]; rw [i1 hb1 h.1, i2 hb2 h.2]
  | bAll y b ψ ih | bEx y b ψ ih =>
      intro ⟨hy, hb⟩ h
      have hyx : y ≠ x := by omega
      simp only [b0HasFreeNum, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        Bool.not_eq_false', beq_iff_eq] at h
      have hfψ := h.2.resolve_left hyx
      dsimp only [SigmaB0Form.substNumRaw]
      by_cases hyw : y = w
      · have hwx : w ≠ x := by omega
        simp only [hyw, hwx, ↓reduceIte, SigmaB0Form.substNumRaw, hterm b h.1,
          b0_substNumRaw_unused_id x t ψ (boundVarsGe_mono (Nat.le_refl _) _ hb) hfψ]
      · simp only [hyw, ↓reduceIte, hyx, SigmaB0Form.substNumRaw, hterm b h.1, ih hb hfψ]

private theorem b0_substNumRaw_boundsGe_shift (w : Nat) (s : NumTerm) (lb : Nat) :
    ∀ φ : SigmaB0Form, φ.boundVarsGe lb → (φ.substNumRaw w s).boundVarsGe lb
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => trivial
  | .neg φ, h => b0_substNumRaw_boundsGe_shift w s lb φ h
  | .and φ ψ, ⟨h1, h2⟩ | .or φ ψ, ⟨h1, h2⟩ =>
      ⟨b0_substNumRaw_boundsGe_shift w s lb φ h1, b0_substNumRaw_boundsGe_shift w s lb ψ h2⟩
  | .bAll y _ φ, ⟨hy, h⟩ | .bEx y _ φ, ⟨hy, h⟩ => by
      dsimp only [SigmaB0Form.substNumRaw, SigmaB0Form.boundVarsGe]
      by_cases hyw : y = w
      · simp only [hyw, ↓reduceIte, SigmaB0Form.boundVarsGe]; exact ⟨hyw ▸ hy, h⟩
      · simp only [hyw, ↓reduceIte, SigmaB0Form.boundVarsGe]
        exact ⟨hy, b0_substNumRaw_boundsGe_shift w s lb φ h⟩

private theorem toSOCanonB0_substNum_fvar_comm (x z w : Nat) (s : NumTerm) (φ : SigmaB0Form)
    (envN envS : Nat → Option Nat) (hφx : φ.maxVar < x) (hφz : φ.maxVar < z)
    (hx : envN x = none) (hz : envN z = none) (hw : φ.maxVar < w ∨ envN w = none) :
    canonSubstB0FVar x z (toSOCanonB0 envN envS (φ.substNum w s)) =
      toSOCanonB0 envN envS (φ.substNum w (s.substNum x (.var z))) := by
  by_cases hwf : w ≤ φ.maxVar
  · have hew : envN w = none := hw.resolve_left (by omega)
    let M := max φ.maxVar (max s.maxVar (max x z)) + 1
    let eN := restrictDBEnv M envN
    have hs'_lt : (s.substNum x (.var z)).maxVar < M := by
      have hle := numTerm_substNum_maxVar x (.var z) s
      dsimp only [NumTerm.maxVar] at hle
      dsimp only [M]; omega
    have hfree1 : ∀ y, b0HasFreeNum y (φ.substNum w s) = true → y < M := fun y hy =>
      Nat.lt_of_le_of_lt (b0HasFreeNum_substNum_le w s φ y hy) (by dsimp [M]; omega)
    have hfree2 : ∀ y, b0HasFreeNum y (φ.substNum w (s.substNum x (.var z))) = true → y < M :=
      fun y hy =>
        have hlt := b0HasFreeNum_substNum_le w (s.substNum x (.var z)) φ y hy
        by omega
    have hEqL1 : toSOCanonB0 envN envS (φ.substNum w s) = toSOCanonB0 eN envS (φ.substNum w s) :=
      (toSOCanonB0_congr_free _ eN envN envS fun y hy => by
        simp [eN, restrictDBEnv, hfree1 y hy]).symm
    have hEqR1 : toSOCanonB0 envN envS (φ.substNum w (s.substNum x (.var z))) =
        toSOCanonB0 eN envS (φ.substNum w (s.substNum x (.var z))) :=
      (toSOCanonB0_congr_free _ eN envN envS fun y hy => by
        simp [eN, restrictDBEnv, hfree2 y hy]).symm
    have hEqL2 : toSOCanonB0 eN envS (φ.substNum w s) =
        toSOCanonB0 eN envS ((φ.freshen id M).1.substNumRaw w s) := by
      dsimp only [SigmaB0Form.substNum]
      set n₁ := max φ.maxVar s.maxVar + 1
      refine toSOCanonB0_freshen_substNumRaw_congr φ w s s id id n₁ M eN eN envS envS
        rfl (by dsimp [n₁]; omega) (by dsimp [M]; omega)
        (by dsimp [n₁]; omega) (by dsimp [M]; omega)
        (fun y _ => ⟨by dsimp [n₁]; omega, by dsimp [M]; omega⟩)
        (fun y _ => by
          by_cases hyw : y = w
          · subst hyw; left; simp [eN, restrictDBEnv, hew]
          · cases h1 : eN y with
            | none => left; exact ⟨h1, h1, rfl, rfl⟩
            | some k => right; exact ⟨k, h1, h1, hyw, hyw⟩)
        (fun _ _ => rfl)
    have hEqR2 : toSOCanonB0 eN envS (φ.substNum w (s.substNum x (.var z))) =
        toSOCanonB0 eN envS ((φ.freshen id M).1.substNumRaw w (s.substNum x (.var z))) := by
      dsimp only [SigmaB0Form.substNum]
      set n₂ := max φ.maxVar (s.substNum x (.var z)).maxVar + 1
      refine toSOCanonB0_freshen_substNumRaw_congr φ w (s.substNum x (.var z)) (s.substNum x (.var z))
        id id n₂ M eN eN envS envS
        rfl (by dsimp [n₂]; omega) hs'_lt (by dsimp [n₂]; omega) (by dsimp [M]; omega)
        (fun y _ => ⟨by dsimp [n₂]; omega, by dsimp [M]; omega⟩)
        (fun y _ => by
          by_cases hyw : y = w
          · subst hyw; left; simp [eN, restrictDBEnv, hew]
          · cases h1 : eN y with
            | none => left; exact ⟨h1, h1, rfl, rfl⟩
            | some k => right; exact ⟨k, h1, h1, hyw, hyw⟩)
        (fun _ _ => rfl)
    have hun' : b0HasFreeNum x (φ.freshen id M).1 = false := by
      by_contra htr; simp only [Bool.not_eq_false] at htr
      obtain ⟨u, _, heq, _⟩ := b0HasFreeNum_freshen φ id M x
        (fun v hv => by dsimp [id, M]; omega) htr
      dsimp [id] at heq; omega
    have hbv' : ((φ.freshen id M).1.substNumRaw w s).boundVarsGe (max x z + 1) :=
      b0_substNumRaw_boundsGe_shift w s (max x z + 1) _
        (boundVarsGe_mono (by dsimp [M]; omega) _ (SigmaB0Form.freshen_boundVarsGe id φ M))
    have hcomm := b0_substNumRaw_comm_unused w x s (.var z) (φ.freshen id M).1
      (boundVarsGe_mono (by dsimp [M]; omega) _ (SigmaB0Form.freshen_boundVarsGe id φ M)) hun'
    have hfvar := toSOCanonB0_substNumRaw_fvar x z ((φ.freshen id M).1.substNumRaw w s) eN envS
      hbv' (by simp [eN, restrictDBEnv, hx]) (by simp [eN, restrictDBEnv, hz])
    rw [hEqL1, hEqL2, ← hfvar, hcomm, ← hEqR2, ← hEqR1]
  · have hun : b0HasFreeNum w φ = false := by
      by_contra htr; simp only [Bool.not_eq_false] at htr
      exact hwf (b0HasFreeNum_le_maxVar φ w htr)
    have hun_x : b0HasFreeNum x φ = false := by
      by_contra htr; simp only [Bool.not_eq_false] at htr
      exact absurd (b0HasFreeNum_le_maxVar φ x htr) (by omega)
    have hunused : ∀ t : NumTerm, toSOCanonB0 envN envS (φ.substNum w t) = toSOCanonB0 envN envS φ := by
      intro t
      let M1 := max φ.maxVar t.maxVar + 1
      let eN1 := restrictDBEnv M1 envN
      have hun' : b0HasFreeNum w (φ.freshen id M1).1 = false := by
        by_contra htr; simp only [Bool.not_eq_false] at htr
        obtain ⟨u, _, heq, _⟩ := b0HasFreeNum_freshen φ id M1 w
          (fun v hv => by dsimp [id, M1]; omega) htr
        dsimp [id] at heq; omega
      have hfree1 : ∀ y, b0HasFreeNum y (φ.substNum w t) = true → y < M1 := fun y hy =>
        Nat.lt_of_le_of_lt (b0HasFreeNum_substNum_le w t φ y hy) (by dsimp [M1]; omega)
      have hA : toSOCanonB0 envN envS (φ.substNum w t) = toSOCanonB0 eN1 envS (φ.substNum w t) :=
        (toSOCanonB0_congr_free _ eN1 envN envS fun y hy => by
          simp [eN1, restrictDBEnv, hfree1 y hy]).symm
      have hB : toSOCanonB0 eN1 envS (φ.substNum w t) = toSOCanonB0 eN1 envS φ := by
        dsimp only [SigmaB0Form.substNum]
        rw [toSOCanonB0_substNumRaw_unused _ w t eN1 envS hun']
        exact toSOCanonB0_freshen_gt_maxVar φ id M1 eN1 eN1 envS
          (fun v hv => by dsimp [id, M1]; omega) (fun _ _ => rfl) (fun _ _ _ => rfl)
      rw [hA, hB, restrictDBEnv_congr_b0 φ M1 (by dsimp [M1]; omega) envN envS]
    rw [hunused s, hunused (s.substNum x (.var z)), canonSubstB0FVar_noop φ envN envS (Or.inl hun_x)]

private theorem toSOCanonB0_substStrRaw_substNumRaw_fvar (Y : Nat) (F : SigmaB0StrDef)
    (x z : Nat) (hFx : F.maxVar < x) (hFz : F.maxVar < z) :
    ∀ (φ : SigmaB0Form) (envN envS : Nat → Option Nat),
      φ.boundVarsGe (max F.maxVar (max x z) + 1) →
      (∀ y ≤ F.maxVar, envN y = none) →
      envN x = none →
      envN z = none →
      (∀ Z ≤ max Y (strDefMaxStrVar F), envS Z = none) →
      toSOCanonB0 envN envS ((φ.substStrRaw Y F).substNum x (.var z)) =
        toSOCanonB0 envN envS ((φ.substNumRaw x (.var z)).substStrRaw Y F)
  | .eq a b, eN, eS, _, _, hx, hz, _ | .le a b, eN, eS, _, _, hx, hz, _
  | .lt a b, eN, eS, _, _, hx, hz, _ => by
      have hlen : F.lenTerm.maxVar < x := by dsimp [SigmaB0StrDef.maxVar] at hFx; omega
      simp only [SigmaB0Form.substStrRaw, SigmaB0Form.substNumRaw, toSOCanonB0]
      rw [toSOCanonB0_substNum_fvar x z _ eN eS hx hz]
      simp only [toSOCanonB0, canonSubstB0FVar, ← toSOCanonNum_substNumVar_fvar x z eN eS hx hz,
        numTerm_substStrLen_substNumVar Y F.lenTerm x z hlen]
  | .mem t Z, eN, eS, _, hN, hx, hz, hS => by
      have hlen : F.lenTerm.maxVar < x := by dsimp [SigmaB0StrDef.maxVar] at hFx; omega
      have hbfx : F.bitForm.maxVar < x := by dsimp [SigmaB0StrDef.maxVar] at hFx; omega
      have hbfz : F.bitForm.maxVar < z := by dsimp [SigmaB0StrDef.maxVar] at hFz; omega
      have hbw : F.bitForm.maxVar < F.bitVar ∨ eN F.bitVar = none := by
        by_cases hle : F.bitVar ≤ F.bitForm.maxVar
        · right; exact hN F.bitVar (by dsimp [SigmaB0StrDef.maxVar]; omega)
        · left; omega
      by_cases hZY : Z = Y
      · rw [hZY]
        dsimp only [SigmaB0Form.substStrRaw, SigmaB0Form.substNumRaw]
        simp only [↓reduceIte, SigmaB0Form.substStrRaw]
        rw [toSOCanonB0_substNum_fvar x z _ eN eS hx hz]
        dsimp only [toSOCanonB0, canonSubstB0FVar]
        have hlen_fix : F.lenTerm.substNum x (.var z) = F.lenTerm := by
          have hun : numHasNumVar x F.lenTerm = false := by
            by_contra htr; simp only [Bool.not_eq_false] at htr
            exact absurd (numHasNumVar_le_maxVar F.lenTerm x htr) (by omega)
          have : ∀ u, numHasNumVar x u = false → u.substNum x (.var z) = u := by
            intro u; induction u with
            | var w => intro h; simp only [numHasNumVar, beq_eq_false_iff_ne] at h; simp [NumTerm.substNum, h]
            | zero | one | len _ => intro _; rfl
            | add a b ia ib =>
                intro h; simp only [numHasNumVar, Bool.or_eq_false_iff] at h
                dsimp only [NumTerm.substNum]; rw [ia h.1, ib h.2]
            | mul a b ia ib =>
                intro h; simp only [numHasNumVar, Bool.or_eq_false_iff] at h
                dsimp only [NumTerm.substNum]; rw [ia h.1, ib h.2]
          exact this F.lenTerm hun
        have hc_len : canonSubstNumFVar x z (toSOCanonNum eN eS F.lenTerm) =
            toSOCanonNum eN eS F.lenTerm := by
          rw [← toSOCanonNum_substNumVar_fvar x z eN eS hx hz F.lenTerm, hlen_fix]
        congr 1
        · rw [← toSOCanonNum_substNumVar_fvar x z eN eS hx hz,
            numTerm_substStrLen_substNumVar Y F.lenTerm x z hlen, hc_len]
        · rw [toSOCanonB0_substNum_fvar_comm x z F.bitVar (t.substStrLen Y F.lenTerm) F.bitForm
            eN eS hbfx hbfz hx hz hbw,
            numTerm_substStrLen_substNumVar Y F.lenTerm x z hlen]
      · dsimp only [SigmaB0Form.substStrRaw, SigmaB0Form.substNumRaw]
        simp only [hZY, ↓reduceIte, SigmaB0Form.substStrRaw]
        rw [toSOCanonB0_substNum_fvar x z _ eN eS hx hz]
        dsimp only [toSOCanonB0]
        cases eS Z <;> simp [canonSubstB0FVar, ← toSOCanonNum_substNumVar_fvar x z eN eS hx hz,
          numTerm_substStrLen_substNumVar Y F.lenTerm x z hlen]
  | .const _, _, _, _, _, _, _, _ => rfl
  | .neg φ, eN, eS, hbv, hN, hx, hz, hS => by
      rw [toSOCanonB0_substNum_fvar x z _ eN eS hx hz]
      dsimp only [SigmaB0Form.substStrRaw, SigmaB0Form.substNumRaw, toSOCanonB0, canonSubstB0FVar]
      have ih := toSOCanonB0_substStrRaw_substNumRaw_fvar Y F x z hFx hFz φ eN eS hbv hN hx hz hS
      rw [toSOCanonB0_substNum_fvar x z _ eN eS hx hz] at ih
      exact congrArg SOCanonB0.neg ih
  | .and φ ψ, eN, eS, ⟨h1, h2⟩, hN, hx, hz, hS => by
      rw [toSOCanonB0_substNum_fvar x z _ eN eS hx hz]
      dsimp only [SigmaB0Form.substStrRaw, SigmaB0Form.substNumRaw, toSOCanonB0, canonSubstB0FVar]
      have ih1 := toSOCanonB0_substStrRaw_substNumRaw_fvar Y F x z hFx hFz φ eN eS h1 hN hx hz hS
      have ih2 := toSOCanonB0_substStrRaw_substNumRaw_fvar Y F x z hFx hFz ψ eN eS h2 hN hx hz hS
      rw [toSOCanonB0_substNum_fvar x z _ eN eS hx hz] at ih1 ih2
      exact congrArg₂ SOCanonB0.and ih1 ih2
  | .or φ ψ, eN, eS, ⟨h1, h2⟩, hN, hx, hz, hS => by
      rw [toSOCanonB0_substNum_fvar x z _ eN eS hx hz]
      dsimp only [SigmaB0Form.substStrRaw, SigmaB0Form.substNumRaw, toSOCanonB0, canonSubstB0FVar]
      have ih1 := toSOCanonB0_substStrRaw_substNumRaw_fvar Y F x z hFx hFz φ eN eS h1 hN hx hz hS
      have ih2 := toSOCanonB0_substStrRaw_substNumRaw_fvar Y F x z hFx hFz ψ eN eS h2 hN hx hz hS
      rw [toSOCanonB0_substNum_fvar x z _ eN eS hx hz] at ih1 ih2
      exact congrArg₂ SOCanonB0.or ih1 ih2
  | .bAll y b φ, eN, eS, ⟨hy, hbd⟩, hN, hx, hz, hS => by
      have hlen : F.lenTerm.maxVar < x := by dsimp [SigmaB0StrDef.maxVar] at hFx; omega
      have hyx : y ≠ x := by omega
      have hyz : y ≠ z := by omega
      have hFy : ∀ u ≤ F.maxVar, pushDBEnv y eN u = none := fun u hu => by
        have huy : u ≠ y := by omega
        simp [pushDBEnv, huy, hN u hu]
      rw [toSOCanonB0_substNum_fvar x z _ eN eS hx hz]
      dsimp only [SigmaB0Form.substStrRaw, SigmaB0Form.substNumRaw]
      simp only [hyx, ↓reduceIte, SigmaB0Form.substStrRaw, toSOCanonB0, canonSubstB0FVar]
      have ih := toSOCanonB0_substStrRaw_substNumRaw_fvar Y F x z hFx hFz φ (pushDBEnv y eN) eS
        hbd hFy (by simp [pushDBEnv, hyx.symm, hx]) (by simp [pushDBEnv, hyz.symm, hz]) hS
      rw [toSOCanonB0_substNum_fvar x z _ (pushDBEnv y eN) eS
        (by simp [pushDBEnv, hyx.symm, hx]) (by simp [pushDBEnv, hyz.symm, hz])] at ih
      rw [← toSOCanonNum_substNumVar_fvar x z eN eS hx hz,
        numTerm_substStrLen_substNumVar Y F.lenTerm x z hlen, ih]
  | .bEx y b φ, eN, eS, ⟨hy, hbd⟩, hN, hx, hz, hS => by
      have hlen : F.lenTerm.maxVar < x := by dsimp [SigmaB0StrDef.maxVar] at hFx; omega
      have hyx : y ≠ x := by omega
      have hyz : y ≠ z := by omega
      have hFy : ∀ u ≤ F.maxVar, pushDBEnv y eN u = none := fun u hu => by
        have huy : u ≠ y := by omega
        simp [pushDBEnv, huy, hN u hu]
      rw [toSOCanonB0_substNum_fvar x z _ eN eS hx hz]
      dsimp only [SigmaB0Form.substStrRaw, SigmaB0Form.substNumRaw]
      simp only [hyx, ↓reduceIte, SigmaB0Form.substStrRaw, toSOCanonB0, canonSubstB0FVar]
      have ih := toSOCanonB0_substStrRaw_substNumRaw_fvar Y F x z hFx hFz φ (pushDBEnv y eN) eS
        hbd hFy (by simp [pushDBEnv, hyx.symm, hx]) (by simp [pushDBEnv, hyz.symm, hz]) hS
      rw [toSOCanonB0_substNum_fvar x z _ (pushDBEnv y eN) eS
        (by simp [pushDBEnv, hyx.symm, hx]) (by simp [pushDBEnv, hyz.symm, hz])] at ih
      rw [← toSOCanonNum_substNumVar_fvar x z eN eS hx hz,
        numTerm_substStrLen_substNumVar Y F.lenTerm x z hlen, ih]

/-- Upper bound on `NumTerm.maxVar` after `substStrLen`. -/
theorem numTerm_substStrLen_maxVar (Y : Nat) (lenT : NumTerm) :
    ∀ t : NumTerm, (t.substStrLen Y lenT).maxVar ≤ max t.maxVar lenT.maxVar
  | .var _ | .zero | .one => by simp [NumTerm.substStrLen, NumTerm.maxVar]
  | .len Z => by
      dsimp only [NumTerm.substStrLen]
      by_cases hZY : Z = Y <;> simp [hZY, NumTerm.maxVar]
  | .add a b | .mul a b => by
      have ha := numTerm_substStrLen_maxVar Y lenT a
      have hb := numTerm_substStrLen_maxVar Y lenT b
      dsimp only [NumTerm.substStrLen, NumTerm.maxVar]; omega

private theorem numHasNumVar_substStrLen_le (Y : Nat) (lenT : NumTerm) :
    ∀ (t : NumTerm) (y : Nat), numHasNumVar y (t.substStrLen Y lenT) = true →
      y ≤ lenT.maxVar ∨ numHasNumVar y t = true
  | .var w, y, h => Or.inr h
  | .len Z, y, h => by
      dsimp only [NumTerm.substStrLen] at h
      by_cases hZY : Z = Y
      · simp only [hZY, ↓reduceIte] at h
        exact Or.inl (numHasNumVar_le_maxVar lenT y h)
      · simp [hZY, numHasNumVar] at h
  | .add a b, y, h | .mul a b, y, h => by
      simp only [NumTerm.substStrLen, numHasNumVar, Bool.or_eq_true] at h
      rcases h with h | h
      · exact (numHasNumVar_substStrLen_le Y lenT a y h).imp id fun hh => by simp [numHasNumVar, hh]
      · exact (numHasNumVar_substStrLen_le Y lenT b y h).imp id fun hh => by simp [numHasNumVar, hh]

private theorem b0HasFreeNum_substStrRaw_le (Y : Nat) (F : SigmaB0StrDef) :
    ∀ (φ : SigmaB0Form) (y : Nat), b0HasFreeNum y (φ.substStrRaw Y F) = true →
      y ≤ F.maxVar ∨ b0HasFreeNum y φ = true
  | .eq a b, y, h | .le a b, y, h | .lt a b, y, h => by
      simp only [SigmaB0Form.substStrRaw, b0HasFreeNum, Bool.or_eq_true] at h
      rcases h with h | h
      · exact (numHasNumVar_substStrLen_le Y F.lenTerm a y h).imp
          (fun hle => by dsimp [SigmaB0StrDef.maxVar]; omega) (fun hh => by simp [b0HasFreeNum, hh])
      · exact (numHasNumVar_substStrLen_le Y F.lenTerm b y h).imp
          (fun hle => by dsimp [SigmaB0StrDef.maxVar]; omega) (fun hh => by simp [b0HasFreeNum, hh])
  | .mem t Z, y, h => by
      dsimp only [SigmaB0Form.substStrRaw] at h
      by_cases hZY : Z = Y
      · simp only [hZY, ↓reduceIte, b0HasFreeNum, Bool.or_eq_true] at h
        rcases h with (h | h) | h
        · exact (numHasNumVar_substStrLen_le Y F.lenTerm t y h).imp
            (fun hle => by dsimp [SigmaB0StrDef.maxVar]; omega) (fun hh => by simp [b0HasFreeNum, hh])
        · left; dsimp [SigmaB0StrDef.maxVar]
          exact Nat.le_trans (numHasNumVar_le_maxVar F.lenTerm y h) (Nat.le_max_left _ _)
        · rcases b0HasFreeNum_substNum_has F.bitVar (t.substStrLen Y F.lenTerm) F.bitForm y h with hs | ⟨_, hf⟩
          · exact (numHasNumVar_substStrLen_le Y F.lenTerm t y hs).imp
              (fun hle => by dsimp [SigmaB0StrDef.maxVar]; omega) (fun hh => by simp [b0HasFreeNum, hh])
          · have hbf := b0HasFreeNum_le_maxVar F.bitForm y hf
            left; dsimp [SigmaB0StrDef.maxVar]; omega
      · simp only [hZY, ↓reduceIte, b0HasFreeNum] at h
        exact (numHasNumVar_substStrLen_le Y F.lenTerm t y h).imp
          (fun hle => by dsimp [SigmaB0StrDef.maxVar]; omega) (fun hh => by simp [b0HasFreeNum, hh])
  | .neg φ, y, h => b0HasFreeNum_substStrRaw_le Y F φ y h
  | .and φ ψ, y, h | .or φ ψ, y, h => by
      simp only [SigmaB0Form.substStrRaw, b0HasFreeNum, Bool.or_eq_true] at h
      rcases h with h | h
      · exact (b0HasFreeNum_substStrRaw_le Y F φ y h).imp id fun hh => by simp [b0HasFreeNum, hh]
      · exact (b0HasFreeNum_substStrRaw_le Y F ψ y h).imp id fun hh => by simp [b0HasFreeNum, hh]
  | .bAll w b φ, y, h | .bEx w b φ, y, h => by
      simp only [SigmaB0Form.substStrRaw, b0HasFreeNum, Bool.or_eq_true, Bool.and_eq_true,
        Bool.not_eq_true', beq_eq_false_iff_ne] at h
      rcases h with h | ⟨hne, hφ⟩
      · exact (numHasNumVar_substStrLen_le Y F.lenTerm b y h).imp
          (fun hle => by dsimp [SigmaB0StrDef.maxVar]; omega) (fun hh => by simp [b0HasFreeNum, hh])
      · exact (b0HasFreeNum_substStrRaw_le Y F φ y hφ).imp id fun hh => by
          simp [b0HasFreeNum, hne, hh]

private theorem b0HasFreeNum_substStrRaw_bound (Y : Nat) (F : SigmaB0StrDef) :
    ∀ (φ : SigmaB0Form) (y : Nat), b0HasFreeNum y (φ.substStrRaw Y F) = true →
      y ≤ max F.maxVar φ.maxVar
  | .eq a b, y, h | .le a b, y, h | .lt a b, y, h => by
      simp only [SigmaB0Form.substStrRaw, b0HasFreeNum, Bool.or_eq_true] at h
      dsimp only [SigmaB0Form.maxVar, SigmaB0StrDef.maxVar]
      rcases h with h | h
      · have := numHasNumVar_substStrLen_le Y F.lenTerm a y h
        rcases this with h1 | h1
        · omega
        · have := numHasNumVar_le_maxVar a y h1; omega
      · have := numHasNumVar_substStrLen_le Y F.lenTerm b y h
        rcases this with h1 | h1
        · omega
        · have := numHasNumVar_le_maxVar b y h1; omega
  | .mem t Z, y, h => by
      dsimp only [SigmaB0Form.substStrRaw] at h
      dsimp only [SigmaB0Form.maxVar, SigmaB0StrDef.maxVar]
      by_cases hZY : Z = Y
      · simp only [hZY, ↓reduceIte, b0HasFreeNum, Bool.or_eq_true] at h
        rcases h with (h | h) | h
        · rcases numHasNumVar_substStrLen_le Y F.lenTerm t y h with h1 | h1
          · omega
          · have := numHasNumVar_le_maxVar t y h1; omega
        · have := numHasNumVar_le_maxVar F.lenTerm y h; omega
        · have hle := b0HasFreeNum_substNum_le F.bitVar (t.substStrLen Y F.lenTerm) F.bitForm y h
          have ht := numTerm_substStrLen_maxVar Y F.lenTerm t
          omega
      · simp only [hZY, ↓reduceIte, b0HasFreeNum] at h
        rcases numHasNumVar_substStrLen_le Y F.lenTerm t y h with h1 | h1
        · omega
        · have := numHasNumVar_le_maxVar t y h1; omega
  | .neg φ, y, h => b0HasFreeNum_substStrRaw_bound Y F φ y h
  | .and φ ψ, y, h | .or φ ψ, y, h => by
      simp only [SigmaB0Form.substStrRaw, b0HasFreeNum, Bool.or_eq_true] at h
      dsimp only [SigmaB0Form.maxVar]
      rcases h with h | h
      · have := b0HasFreeNum_substStrRaw_bound Y F φ y h; omega
      · have := b0HasFreeNum_substStrRaw_bound Y F ψ y h; omega
  | .bAll w b φ, y, h | .bEx w b φ, y, h => by
      simp only [SigmaB0Form.substStrRaw, b0HasFreeNum, Bool.or_eq_true, Bool.and_eq_true] at h
      dsimp only [SigmaB0Form.maxVar]
      rcases h with h | ⟨_, hφ⟩
      · rcases numHasNumVar_substStrLen_le Y F.lenTerm b y h with h1 | h1
        · dsimp only [SigmaB0StrDef.maxVar]; omega
        · have := numHasNumVar_le_maxVar b y h1; omega
      · have := b0HasFreeNum_substStrRaw_bound Y F φ y hφ; omega

private theorem b0HasFreeNum_substStr_le (Y : Nat) (F : SigmaB0StrDef) (φ : SigmaB0Form)
    (y : Nat) (hy : b0HasFreeNum y (φ.substStr Y F) = true) :
    y ≤ F.maxVar ∨ b0HasFreeNum y φ = true := by
  dsimp only [SigmaB0Form.substStr] at hy
  set next := max φ.maxVar F.maxVar + 1
  rcases b0HasFreeNum_substStrRaw_le Y F (φ.freshen id next).1 y hy with hF | hf
  · exact Or.inl hF
  · obtain ⟨u, _, rfl, hu⟩ := b0HasFreeNum_freshen φ id next y
      (fun v hv => by dsimp [id, next]; omega) hf
    exact Or.inr hu

private theorem b0HasFreeNum_substStr_bound (Y : Nat) (F : SigmaB0StrDef) (φ : SigmaB0Form)
    (y : Nat) (hy : b0HasFreeNum y (φ.substStr Y F) = true) :
    y ≤ max F.maxVar φ.maxVar :=
  (b0HasFreeNum_substStr_le Y F φ y hy).elim
    (fun h => Nat.le_trans h (Nat.le_max_left _ _))
    (fun h => Nat.le_trans (b0HasFreeNum_le_maxVar φ y h) (Nat.le_max_right _ _))

private theorem toSOCanonB0_substStr_substNum_comm (Y : Nat) (F : SigmaB0StrDef) (x z : Nat)
    (hFx : F.maxVar < x) (hFz : F.maxVar < z)
    (envN envS : Nat → Option Nat)
    (hN : ∀ y ≤ F.maxVar, envN y = none) (hx : envN x = none) (hz : envN z = none)
    (hS : ∀ Z ≤ max Y (strDefMaxStrVar F), envS Z = none) (b : SigmaB0Form) :
    toSOCanonB0 envN envS ((b.substStr Y F).substNum x (.var z)) =
      toSOCanonB0 envN envS ((b.substNum x (.var z)).substStr Y F) := by
  let M := max b.maxVar (max F.maxVar (max x z)) + 1
  let eN := restrictDBEnv M envN
  let b' := (b.freshen id M).1
  have h1 : toSOCanonB0 eN envS (b.substStr Y F) = toSOCanonB0 eN envS (b'.substStrRaw Y F) := by
    dsimp only [SigmaB0Form.substStr]
    set n₁ := max b.maxVar F.maxVar + 1
    refine toSOCanonB0_substStrRaw_equiv Y F _ b' eN eN envS envS ?_
      (boundVarsGe_mono (by dsimp [n₁]; omega) _ (SigmaB0Form.freshen_boundVarsGe id b n₁))
      (boundVarsGe_mono (by dsimp [M]; omega) _ (SigmaB0Form.freshen_boundVarsGe id b M))
      (fun y hy => ⟨by simp [eN, restrictDBEnv, show y < M by omega, hN y hy],
        by simp [eN, restrictDBEnv, show y < M by omega, hN y hy]⟩)
      (fun Z hZ => ⟨(hS Z hZ), (hS Z hZ)⟩)
    rw [toSOCanonB0_freshen_gt_maxVar b id n₁ eN eN envS (fun y hy => by dsimp [id, n₁]; omega)
      (fun _ _ => rfl) (fun _ _ _ => rfl),
      toSOCanonB0_freshen_gt_maxVar b id M eN eN envS (fun y hy => by dsimp [id, M]; omega)
      (fun _ _ => rfl) (fun _ _ _ => rfl)]
  have hfreeL : ∀ y, b0HasFreeNum y ((b.substStr Y F).substNum x (.var z)) = true → y < M := by
    intro y hy
    rcases b0HasFreeNum_substNum_has x (.var z) (b.substStr Y F) y hy with hs | ⟨_, hu⟩
    · simp only [numHasNumVar, beq_iff_eq] at hs; subst hs; dsimp [M]; omega
    · have := b0HasFreeNum_substStr_bound Y F b y hu; dsimp [M]; omega
  have hfreeR : ∀ y, b0HasFreeNum y ((b.substNum x (.var z)).substStr Y F) = true → y < M := by
    intro y hy
    rcases b0HasFreeNum_substStr_le Y F (b.substNum x (.var z)) y hy with hF | hf
    · dsimp [M]; omega
    · rcases b0HasFreeNum_substNum_has x (.var z) b y hf with hs | ⟨_, hb⟩
      · simp only [numHasNumVar, beq_iff_eq] at hs; subst hs; dsimp [M]; omega
      · have := b0HasFreeNum_le_maxVar b y hb; dsimp [M]; omega
  have hEqL : toSOCanonB0 envN envS ((b.substStr Y F).substNum x (.var z)) =
      toSOCanonB0 eN envS ((b'.substStrRaw Y F).substNum x (.var z)) := by
    rw [(toSOCanonB0_congr_free _ eN envN envS fun y hy => by
        simp [eN, restrictDBEnv, hfreeL y hy]).symm,
      toSOCanonB0_substNum_fvar x z _ eN envS (by simp [eN, restrictDBEnv, hx])
        (by simp [eN, restrictDBEnv, hz]),
      h1, ← toSOCanonB0_substNum_fvar x z _ eN envS (by simp [eN, restrictDBEnv, hx])
        (by simp [eN, restrictDBEnv, hz])]
  have hR1 : toSOCanonB0 eN envS (b.substNum x (.var z)) =
      toSOCanonB0 eN envS (b'.substNumRaw x (.var z)) := by
    rw [toSOCanonB0_substNum_fvar x z b eN envS (by simp [eN, restrictDBEnv, hx])
        (by simp [eN, restrictDBEnv, hz]),
      ← toSOCanonB0_freshen_gt_maxVar b id M eN eN envS (fun y hy => by dsimp [id, M]; omega)
        (fun _ _ => rfl) (fun _ _ _ => rfl),
      ← toSOCanonB0_substNumRaw_fvar x z b' eN envS
        (boundVarsGe_mono (by dsimp [M]; omega) _ (SigmaB0Form.freshen_boundVarsGe id b M))
        (by simp [eN, restrictDBEnv, hx]) (by simp [eN, restrictDBEnv, hz])]
  have hEqR : toSOCanonB0 envN envS ((b.substNum x (.var z)).substStr Y F) =
      toSOCanonB0 eN envS ((b'.substNumRaw x (.var z)).substStrRaw Y F) := by
    rw [(toSOCanonB0_congr_free _ eN envN envS fun y hy => by
      simp [eN, restrictDBEnv, hfreeR y hy]).symm]
    dsimp only [SigmaB0Form.substStr]
    set nR := max (b.substNum x (.var z)).maxVar F.maxVar + 1
    refine toSOCanonB0_substStrRaw_equiv Y F _ (b'.substNumRaw x (.var z)) eN eN envS envS ?_
      (boundVarsGe_mono (by dsimp [nR]; omega) _
        (SigmaB0Form.freshen_boundVarsGe id (b.substNum x (.var z)) nR))
      (b0_substNumRaw_boundsGe_shift x (.var z) (F.maxVar + 1) b'
        (boundVarsGe_mono (by dsimp [M]; omega) _ (SigmaB0Form.freshen_boundVarsGe id b M)))
      (fun y hy => ⟨by simp [eN, restrictDBEnv, show y < M by omega, hN y hy],
        by simp [eN, restrictDBEnv, show y < M by omega, hN y hy]⟩)
      (fun Z hZ => ⟨hS Z hZ, hS Z hZ⟩)
    rw [toSOCanonB0_freshen_gt_maxVar (b.substNum x (.var z)) id nR eN eN envS
        (fun y hy => by dsimp [id, nR]; omega) (fun _ _ => rfl) (fun _ _ _ => rfl)]
    exact hR1
  rw [hEqL, hEqR]
  exact toSOCanonB0_substStrRaw_substNumRaw_fvar Y F x z hFx hFz b' eN envS
    (boundVarsGe_mono (by dsimp [M]; omega) _ (SigmaB0Form.freshen_boundVarsGe id b M))
    (fun y hy => by simp [eN, restrictDBEnv, show y < M by omega, hN y hy])
    (by simp [eN, restrictDBEnv, hx]) (by simp [eN, restrictDBEnv, hz]) hS

private theorem toSOCanonSO_substStrRaw_substNumRaw_comm (Y : Nat) (F : SigmaB0StrDef)
    (x z : Nat) (hFx : F.maxVar < x) (hFz : F.maxVar < z) :
    ∀ (φ : SOFormula) (envN envS : Nat → Option Nat),
      φ.boundsGe (max F.maxVar (max x z) + 1) (max Y (strDefMaxStrVar F) + 1) →
      (∀ y ≤ F.maxVar, envN y = none) →
      envN x = none →
      envN z = none →
      (∀ Z ≤ max Y (strDefMaxStrVar F), envS Z = none) →
      toSOCanonSO envN envS ((φ.substStrRaw Y F).substNumRaw x (.var z)) =
        toSOCanonSO envN envS ((φ.substNumRaw x (.var z)).substStrRaw Y F)
  | .s0 b, eN, eS, _, hN, hx, hz, hS =>
      congrArg SOCanon.s0 (toSOCanonB0_substStr_substNum_comm Y F x z hFx hFz eN eS hN hx hz hS b)
  | .neg φ, eN, eS, hbv, hN, hx, hz, hS =>
      congrArg SOCanon.neg
        (toSOCanonSO_substStrRaw_substNumRaw_comm Y F x z hFx hFz φ eN eS hbv hN hx hz hS)
  | .and φ ψ, eN, eS, ⟨h1, h2⟩, hN, hx, hz, hS => by
      dsimp only [SOFormula.substStrRaw, SOFormula.substNumRaw, toSOCanonSO]
      rw [toSOCanonSO_substStrRaw_substNumRaw_comm Y F x z hFx hFz φ eN eS h1 hN hx hz hS,
        toSOCanonSO_substStrRaw_substNumRaw_comm Y F x z hFx hFz ψ eN eS h2 hN hx hz hS]
  | .or φ ψ, eN, eS, ⟨h1, h2⟩, hN, hx, hz, hS => by
      dsimp only [SOFormula.substStrRaw, SOFormula.substNumRaw, toSOCanonSO]
      rw [toSOCanonSO_substStrRaw_substNumRaw_comm Y F x z hFx hFz φ eN eS h1 hN hx hz hS,
        toSOCanonSO_substStrRaw_substNumRaw_comm Y F x z hFx hFz ψ eN eS h2 hN hx hz hS]
  | .imp φ ψ, eN, eS, ⟨h1, h2⟩, hN, hx, hz, hS => by
      dsimp only [SOFormula.substStrRaw, SOFormula.substNumRaw, toSOCanonSO]
      rw [toSOCanonSO_substStrRaw_substNumRaw_comm Y F x z hFx hFz φ eN eS h1 hN hx hz hS,
        toSOCanonSO_substStrRaw_substNumRaw_comm Y F x z hFx hFz ψ eN eS h2 hN hx hz hS]
  | .bAll y b φ, eN, eS, ⟨hy, h⟩, hN, hx, hz, hS => by
      have hlen : F.lenTerm.maxVar < x := by dsimp [SigmaB0StrDef.maxVar] at hFx; omega
      have hyx : y ≠ x := by omega
      have hyz : y ≠ z := by omega
      have hFy : ∀ u ≤ F.maxVar, pushDBEnv y eN u = none := fun u hu => by
        have huy : u ≠ y := by omega
        simp [pushDBEnv, huy, hN u hu]
      dsimp only [SOFormula.substStrRaw, SOFormula.substNumRaw]
      simp only [hyx, ↓reduceIte, SOFormula.substStrRaw, toSOCanonSO]
      rw [numTerm_substStrLen_substNumVar Y F.lenTerm x z hlen,
        toSOCanonSO_substStrRaw_substNumRaw_comm Y F x z hFx hFz φ (pushDBEnv y eN) eS h hFy
          (by simp [pushDBEnv, hyx.symm, hx]) (by simp [pushDBEnv, hyz.symm, hz]) hS]
  | .bEx y b φ, eN, eS, ⟨hy, h⟩, hN, hx, hz, hS => by
      have hlen : F.lenTerm.maxVar < x := by dsimp [SigmaB0StrDef.maxVar] at hFx; omega
      have hyx : y ≠ x := by omega
      have hyz : y ≠ z := by omega
      have hFy : ∀ u ≤ F.maxVar, pushDBEnv y eN u = none := fun u hu => by
        have huy : u ≠ y := by omega
        simp [pushDBEnv, huy, hN u hu]
      dsimp only [SOFormula.substStrRaw, SOFormula.substNumRaw]
      simp only [hyx, ↓reduceIte, SOFormula.substStrRaw, toSOCanonSO]
      rw [numTerm_substStrLen_substNumVar Y F.lenTerm x z hlen,
        toSOCanonSO_substStrRaw_substNumRaw_comm Y F x z hFx hFz φ (pushDBEnv y eN) eS h hFy
          (by simp [pushDBEnv, hyx.symm, hx]) (by simp [pushDBEnv, hyz.symm, hz]) hS]
  | .exStr W t φ, eN, eS, ⟨hW, h⟩, hN, hx, hz, hS => by
      have hlen : F.lenTerm.maxVar < x := by dsimp [SigmaB0StrDef.maxVar] at hFx; omega
      have hWY : W ≠ Y := by omega
      have hWS : ∀ Z ≤ max Y (strDefMaxStrVar F), pushDBEnv W eS Z = none := fun Z hZ => by
        have hZW : Z ≠ W := by omega
        simp [pushDBEnv, hZW, hS Z hZ]
      dsimp only [SOFormula.substStrRaw, SOFormula.substNumRaw]
      simp only [hWY, ↓reduceIte, SOFormula.substNumRaw, SOFormula.substStrRaw, toSOCanonSO]
      rw [numTerm_substStrLen_substNumVar Y F.lenTerm x z hlen,
        toSOCanonSO_substStrRaw_substNumRaw_comm Y F x z hFx hFz φ eN (pushDBEnv W eS) h hN hx hz hWS]
  | .allStr W t φ, eN, eS, ⟨hW, h⟩, hN, hx, hz, hS => by
      have hlen : F.lenTerm.maxVar < x := by dsimp [SigmaB0StrDef.maxVar] at hFx; omega
      have hWY : W ≠ Y := by omega
      have hWS : ∀ Z ≤ max Y (strDefMaxStrVar F), pushDBEnv W eS Z = none := fun Z hZ => by
        have hZW : Z ≠ W := by omega
        simp [pushDBEnv, hZW, hS Z hZ]
      dsimp only [SOFormula.substStrRaw, SOFormula.substNumRaw]
      simp only [hWY, ↓reduceIte, SOFormula.substNumRaw, SOFormula.substStrRaw, toSOCanonSO]
      rw [numTerm_substStrLen_substNumVar Y F.lenTerm x z hlen,
        toSOCanonSO_substStrRaw_substNumRaw_comm Y F x z hFx hFz φ eN (pushDBEnv W eS) h hN hx hz hWS]

/-- Canonical `toSOCanonSO` push commuting outer `.substNum x (.var z)` inside `.substStrRaw Y F`
after bound-variable freshening. -/
theorem toSOCanonSO_substStrRaw_substNum_push (Y : Nat) (F : SigmaB0StrDef)
    (x z nextS : Nat) (ψ : SOFormula) (hFx : F.maxVar < x) (hFz : F.maxVar < z)
    (hx : x < z + 1) (hz : ψ.maxNumVar < z)
    (hnextS : max ψ.maxStrVar (max Y (strDefMaxStrVar F)) < nextS)
    (hbvψ : ψ.boundsGe (F.maxVar + 1) (max Y (strDefMaxStrVar F) + 1)) :
    toSOCanonSO (fun _ => none) (fun _ => none) ((ψ.substStrRaw Y F).substNum x (.var z)) =
      toSOCanonSO (fun _ => none) (fun _ => none)
        ((((ψ.freshen id id (z + 1) nextS).1).substNumRaw x (.var z)).substStrRaw Y F) := by
  let ψ' := (ψ.freshen id id (z + 1) nextS).1
  have hnb : soNumBoundsGe (z + 1) (ψ'.substStrRaw Y F) :=
    soNumBoundsGe_substStrRaw Y F (z + 1) _
      (soNumBoundsGe_of_boundsGe (z + 1) nextS ψ' (soFreshen_boundsGe ψ id id (z + 1) nextS))
  have hsubEq : (ψ'.substStrRaw Y F).substNum x (.var z) =
      (ψ'.substStrRaw Y F).substNumRaw x (.var z) :=
    soSubstNum_eq_substNumRaw_of_numBoundsGe x z _ hnb hx
  have hpush : toSOCanonSO (pushDBEnv x (fun _ => none)) (fun _ => none) ψ =
      toSOCanonSO (pushDBEnv x (fun _ => none)) (fun _ => none) ψ' := by
    refine (toSOCanonSO_freshen ψ id id (z + 1) nextS
      (pushDBEnv x (fun _ => none)) (pushDBEnv x (fun _ => none)) (fun _ => none) (fun _ => none)
      (fun y hy => by dsimp [id]; omega) (fun _ _ => ⟨rfl, fun _ => rfl⟩)
      (fun y k hk => by by_cases hyx : y = x <;> simp [pushDBEnv, hyx] at hk ⊢; exact Nat.le_of_lt_succ hx)
      (fun X hX => by dsimp [id]; omega) (fun _ _ => ⟨rfl, fun _ => rfl⟩)
      (fun _ _ hk => by cases hk)).symm
  have hsub : toSOCanonSO (pushDBEnv x (fun _ => none)) (fun _ => none) (ψ.substStrRaw Y F) =
      toSOCanonSO (pushDBEnv x (fun _ => none)) (fun _ => none) (ψ'.substStrRaw Y F) := by
    refine toSOCanonSO_substStrRaw_equiv Y F ψ ψ'
      (pushDBEnv x (fun _ => none)) (pushDBEnv x (fun _ => none)) (fun _ => none) (fun _ => none)
      hpush hbvψ
      (soBoundsGe_mono (by omega) (by omega) _ (soFreshen_boundsGe ψ id id (z + 1) nextS))
      (fun y hy => by
        have hne : y ≠ x := by omega
        have hp : pushDBEnv x (fun _ => none) y = none := by simp [pushDBEnv, hne, hne.symm]
        exact ⟨hp, hp⟩)
      (fun _ _ => ⟨rfl, rfl⟩)
  rw [toSOCanonSO_substNum_open0, hsub, ← toSOCanonSO_substNum_open0, hsubEq]
  exact toSOCanonSO_substStrRaw_substNumRaw_comm Y F x z hFx hFz ψ' _ _
    (soBoundsGe_mono (by omega) (by omega) _ (soFreshen_boundsGe ψ id id (z + 1) nextS))
    (fun _ _ => rfl) rfl rfl (fun _ _ => rfl)

private theorem toSOCanonNum_renameStr_compat_envS (W U : Nat) :
    ∀ (t₁ t₂ : NumTerm) (envN₁ envN₂ envS₁ envS₂ : Nat → Option Nat),
      toSOCanonNum envN₁ envS₁ t₁ = toSOCanonNum envN₂ envS₂ t₂ →
      (∀ Z ≤ max W U, envS₁ Z = none ∧ envS₂ Z = none) →
      toSOCanonNum envN₁ envS₁ (numTermRenameStr W U t₁) =
        toSOCanonNum envN₂ envS₂ (numTermRenameStr W U t₂)
  | .var x, t₂, eN1, eN2, _, eS2, h, _ => by
      cases t₂ with
      | var y =>
          dsimp only [toSOCanonNum] at h
          cases h1 : eN1 x <;> cases h2 : eN2 y <;> simp only [h1, h2] at h <;>
            try (cases h; done)
          · cases h; simp [numTermRenameStr, toSOCanonNum, h1, h2]
          · cases h; simp [numTermRenameStr, toSOCanonNum, h1, h2]
      | len Z => dsimp only [toSOCanonNum] at h; cases h1 : eN1 x <;> cases h2 : eS2 Z <;> simp [h1, h2] at h
      | _ => dsimp only [toSOCanonNum] at h; cases h1 : eN1 x <;> simp [h1] at h
  | .zero, t₂, _, eN2, _, eS2, h, _ => by
      cases t₂ with
      | zero => rfl
      | var y => dsimp only [toSOCanonNum] at h; cases h2 : eN2 y <;> simp [h2] at h
      | len Z => dsimp only [toSOCanonNum] at h; cases h2 : eS2 Z <;> simp [h2] at h
      | _ => cases h
  | .one, t₂, _, eN2, _, eS2, h, _ => by
      cases t₂ with
      | one => rfl
      | var y => dsimp only [toSOCanonNum] at h; cases h2 : eN2 y <;> simp [h2] at h
      | len Z => dsimp only [toSOCanonNum] at h; cases h2 : eS2 Z <;> simp [h2] at h
      | _ => cases h
  | .len Z₁, t₂, _, eN2, eS1, eS2, h, hS => by
      cases t₂ with
      | len Z₂ =>
          dsimp only [toSOCanonNum] at h
          cases h1 : eS1 Z₁ <;> cases h2 : eS2 Z₂ <;> simp only [h1, h2] at h <;>
            try (cases h; done)
          · cases h; dsimp only [numTermRenameStr]
            by_cases hZW : Z₁ = W
            · subst hZW
              simp [(hS U (Nat.le_max_right _ _)).1, (hS U (Nat.le_max_right _ _)).2, toSOCanonNum]
            · simp [hZW, toSOCanonNum, h1, h2]
          · cases h
            have h1W : Z₁ ≠ W := fun heq => by subst heq; simp [(hS Z₁ (Nat.le_max_left _ _)).1] at h1
            have h2W : Z₂ ≠ W := fun heq => by subst heq; simp [(hS Z₂ (Nat.le_max_left _ _)).2] at h2
            simp [numTermRenameStr, h1W, h2W, toSOCanonNum, h1, h2]
      | var y => dsimp only [toSOCanonNum] at h; cases h1 : eS1 Z₁ <;> cases h2 : eN2 y <;> simp [h1, h2] at h
      | _ => dsimp only [toSOCanonNum] at h; cases h1 : eS1 Z₁ <;> simp [h1] at h
  | .add a₁ b₁, t₂, eN1, eN2, eS1, eS2, h, hS => by
      cases t₂ with
      | add a₂ b₂ =>
          dsimp only [toSOCanonNum] at h; simp only [SOCanonNum.add.injEq] at h
          dsimp only [numTermRenameStr, toSOCanonNum]
          rw [toSOCanonNum_renameStr_compat_envS W U a₁ a₂ eN1 eN2 eS1 eS2 h.1 hS,
            toSOCanonNum_renameStr_compat_envS W U b₁ b₂ eN1 eN2 eS1 eS2 h.2 hS]
      | var y => dsimp only [toSOCanonNum] at h; cases h2 : eN2 y <;> simp [h2] at h
      | len Z => dsimp only [toSOCanonNum] at h; cases h2 : eS2 Z <;> simp [h2] at h
      | _ => cases h
  | .mul a₁ b₁, t₂, eN1, eN2, eS1, eS2, h, hS => by
      cases t₂ with
      | mul a₂ b₂ =>
          dsimp only [toSOCanonNum] at h; simp only [SOCanonNum.mul.injEq] at h
          dsimp only [numTermRenameStr, toSOCanonNum]
          rw [toSOCanonNum_renameStr_compat_envS W U a₁ a₂ eN1 eN2 eS1 eS2 h.1 hS,
            toSOCanonNum_renameStr_compat_envS W U b₁ b₂ eN1 eN2 eS1 eS2 h.2 hS]
      | var y => dsimp only [toSOCanonNum] at h; cases h2 : eN2 y <;> simp [h2] at h
      | len Z => dsimp only [toSOCanonNum] at h; cases h2 : eS2 Z <;> simp [h2] at h
      | _ => cases h

private theorem toSOCanonB0_renameStr_compat_envS (W U : Nat) :
    ∀ (φ₁ φ₂ : SigmaB0Form) (envN₁ envN₂ envS₁ envS₂ : Nat → Option Nat),
      toSOCanonB0 envN₁ envS₁ φ₁ = toSOCanonB0 envN₂ envS₂ φ₂ →
      (∀ Z ≤ max W U, envS₁ Z = none ∧ envS₂ Z = none) →
      toSOCanonB0 envN₁ envS₁ (sigmaB0RenameStr W U φ₁) =
        toSOCanonB0 envN₂ envS₂ (sigmaB0RenameStr W U φ₂)
  | .eq a₁ b₁, φ₂, eN1, eN2, eS1, eS2, h, hS => by
      cases φ₂ with
      | eq a₂ b₂ =>
          dsimp only [toSOCanonB0] at h; simp only [SOCanonB0.eq.injEq] at h
          dsimp only [sigmaB0RenameStr, toSOCanonB0]
          rw [toSOCanonNum_renameStr_compat_envS W U a₁ a₂ eN1 eN2 eS1 eS2 h.1 hS,
            toSOCanonNum_renameStr_compat_envS W U b₁ b₂ eN1 eN2 eS1 eS2 h.2 hS]
      | mem _ Z => dsimp only [toSOCanonB0] at h; cases h2 : eS2 Z <;> simp [h2] at h
      | _ => simp only [toSOCanonB0] at h; cases h
  | .le a₁ b₁, φ₂, eN1, eN2, eS1, eS2, h, hS => by
      cases φ₂ with
      | le a₂ b₂ =>
          dsimp only [toSOCanonB0] at h; simp only [SOCanonB0.le.injEq] at h
          dsimp only [sigmaB0RenameStr, toSOCanonB0]
          rw [toSOCanonNum_renameStr_compat_envS W U a₁ a₂ eN1 eN2 eS1 eS2 h.1 hS,
            toSOCanonNum_renameStr_compat_envS W U b₁ b₂ eN1 eN2 eS1 eS2 h.2 hS]
      | mem _ Z => dsimp only [toSOCanonB0] at h; cases h2 : eS2 Z <;> simp [h2] at h
      | _ => simp only [toSOCanonB0] at h; cases h
  | .lt a₁ b₁, φ₂, eN1, eN2, eS1, eS2, h, hS => by
      cases φ₂ with
      | lt a₂ b₂ =>
          dsimp only [toSOCanonB0] at h; simp only [SOCanonB0.lt.injEq] at h
          dsimp only [sigmaB0RenameStr, toSOCanonB0]
          rw [toSOCanonNum_renameStr_compat_envS W U a₁ a₂ eN1 eN2 eS1 eS2 h.1 hS,
            toSOCanonNum_renameStr_compat_envS W U b₁ b₂ eN1 eN2 eS1 eS2 h.2 hS]
      | mem _ Z => dsimp only [toSOCanonB0] at h; cases h2 : eS2 Z <;> simp [h2] at h
      | _ => simp only [toSOCanonB0] at h; cases h
  | .mem t₁ Z₁, φ₂, eN1, eN2, eS1, eS2, h, hS => by
      cases φ₂ with
      | mem t₂ Z₂ =>
          dsimp only [toSOCanonB0] at h
          cases h1 : eS1 Z₁ <;> cases h2 : eS2 Z₂ <;> simp only [h1, h2] at h
          · simp only [SOCanonB0.mem.injEq] at h
            rcases h with ⟨ht, _, rfl⟩
            have ht' := toSOCanonNum_renameStr_compat_envS W U t₁ t₂ eN1 eN2 eS1 eS2 ht hS
            dsimp only [sigmaB0RenameStr]
            by_cases hZW : Z₁ = W
            · subst hZW
              simp [(hS U (Nat.le_max_right _ _)).1, (hS U (Nat.le_max_right _ _)).2,
                toSOCanonB0, ht']
            · simp [hZW, toSOCanonB0, h1, h2, ht']
          · simp only [SOCanonB0.mem.injEq] at h; cases h.2.1
          · simp only [SOCanonB0.mem.injEq] at h; cases h.2.1
          · simp only [SOCanonB0.mem.injEq] at h
            rcases h with ⟨ht, hopt, _⟩
            have ht' := toSOCanonNum_renameStr_compat_envS W U t₁ t₂ eN1 eN2 eS1 eS2 ht hS
            have h1W : Z₁ ≠ W := fun heq => by subst heq; simp [(hS Z₁ (Nat.le_max_left _ _)).1] at h1
            have h2W : Z₂ ≠ W := fun heq => by subst heq; simp [(hS Z₂ (Nat.le_max_left _ _)).2] at h2
            simp [sigmaB0RenameStr, h1W, h2W, toSOCanonB0, h1, h2, hopt, ht']
      | _ => dsimp only [toSOCanonB0] at h; cases h1 : eS1 Z₁ <;> simp only [h1] at h <;> cases h
  | .const _, φ₂, _, _, _, eS2, h, _ => by
      cases φ₂ with
      | const _ => dsimp only [toSOCanonB0] at h; cases h; rfl
      | mem _ Z => dsimp only [toSOCanonB0] at h; cases h2 : eS2 Z <;> simp [h2] at h
      | _ => simp only [toSOCanonB0] at h; cases h
  | .neg _, φ₂, eN1, eN2, eS1, eS2, h, hS => by
      cases φ₂ with
      | neg _ =>
          dsimp only [toSOCanonB0] at h; simp only [SOCanonB0.neg.injEq] at h
          exact congrArg SOCanonB0.neg (toSOCanonB0_renameStr_compat_envS W U _ _ eN1 eN2 eS1 eS2 h hS)
      | mem _ Z => dsimp only [toSOCanonB0] at h; cases h2 : eS2 Z <;> simp [h2] at h
      | _ => simp only [toSOCanonB0] at h; cases h
  | .and _ _, φ₂, eN1, eN2, eS1, eS2, h, hS => by
      cases φ₂ with
      | and _ _ =>
          dsimp only [toSOCanonB0] at h; simp only [SOCanonB0.and.injEq] at h
          exact congrArg₂ SOCanonB0.and
            (toSOCanonB0_renameStr_compat_envS W U _ _ eN1 eN2 eS1 eS2 h.1 hS)
            (toSOCanonB0_renameStr_compat_envS W U _ _ eN1 eN2 eS1 eS2 h.2 hS)
      | mem _ Z => dsimp only [toSOCanonB0] at h; cases h2 : eS2 Z <;> simp [h2] at h
      | _ => simp only [toSOCanonB0] at h; cases h
  | .or _ _, φ₂, eN1, eN2, eS1, eS2, h, hS => by
      cases φ₂ with
      | or _ _ =>
          dsimp only [toSOCanonB0] at h; simp only [SOCanonB0.or.injEq] at h
          exact congrArg₂ SOCanonB0.or
            (toSOCanonB0_renameStr_compat_envS W U _ _ eN1 eN2 eS1 eS2 h.1 hS)
            (toSOCanonB0_renameStr_compat_envS W U _ _ eN1 eN2 eS1 eS2 h.2 hS)
      | mem _ Z => dsimp only [toSOCanonB0] at h; cases h2 : eS2 Z <;> simp [h2] at h
      | _ => simp only [toSOCanonB0] at h; cases h
  | .bAll x₁ b₁ _, φ₂, eN1, eN2, eS1, eS2, h, hS => by
      cases φ₂ with
      | bAll x₂ b₂ _ =>
          dsimp only [toSOCanonB0] at h; simp only [SOCanonB0.bAll.injEq] at h
          dsimp only [sigmaB0RenameStr, toSOCanonB0]
          exact congrArg₂ SOCanonB0.bAll
            (toSOCanonNum_renameStr_compat_envS W U b₁ b₂ eN1 eN2 eS1 eS2 h.1 hS)
            (toSOCanonB0_renameStr_compat_envS W U _ _ (pushDBEnv x₁ eN1) (pushDBEnv x₂ eN2) eS1 eS2 h.2 hS)
      | mem _ Z => dsimp only [toSOCanonB0] at h; cases h2 : eS2 Z <;> simp [h2] at h
      | _ => simp only [toSOCanonB0] at h; cases h
  | .bEx x₁ b₁ _, φ₂, eN1, eN2, eS1, eS2, h, hS => by
      cases φ₂ with
      | bEx x₂ b₂ _ =>
          dsimp only [toSOCanonB0] at h; simp only [SOCanonB0.bEx.injEq] at h
          dsimp only [sigmaB0RenameStr, toSOCanonB0]
          exact congrArg₂ SOCanonB0.bEx
            (toSOCanonNum_renameStr_compat_envS W U b₁ b₂ eN1 eN2 eS1 eS2 h.1 hS)
            (toSOCanonB0_renameStr_compat_envS W U _ _ (pushDBEnv x₁ eN1) (pushDBEnv x₂ eN2) eS1 eS2 h.2 hS)
      | mem _ Z => dsimp only [toSOCanonB0] at h; cases h2 : eS2 Z <;> simp [h2] at h
      | _ => simp only [toSOCanonB0] at h; cases h

/-- `toSOCanonSO` congruence for `SOFormula.renameStr` on formulas whose bound string variables exceed
`max W U`. -/
theorem toSOCanonSO_renameStr_compat (W U : Nat) :
    ∀ (φ₁ φ₂ : SOFormula) (envN₁ envN₂ envS₁ envS₂ : Nat → Option Nat),
      toSOCanonSO envN₁ envS₁ φ₁ = toSOCanonSO envN₂ envS₂ φ₂ →
      φ₁.boundsGe 0 (max W U + 1) →
      φ₂.boundsGe 0 (max W U + 1) →
      (∀ Z ≤ max W U, envS₁ Z = none ∧ envS₂ Z = none) →
      toSOCanonSO envN₁ envS₁ (φ₁.renameStr W U) = toSOCanonSO envN₂ envS₂ (φ₂.renameStr W U)
  | .s0 b₁, φ₂, eN1, eN2, eS1, eS2, h, _, _, hS => by
      cases φ₂ with
      | s0 b₂ =>
          dsimp only [toSOCanonSO] at h; simp only [SOCanon.s0.injEq] at h
          exact congrArg SOCanon.s0 (toSOCanonB0_renameStr_compat_envS W U b₁ b₂ eN1 eN2 eS1 eS2 h hS)
      | _ => simp only [toSOCanonSO] at h; cases h
  | .neg _, φ₂, eN1, eN2, eS1, eS2, h, hb1, hb2, hS => by
      cases φ₂ with
      | neg _ =>
          dsimp only [toSOCanonSO] at h; simp only [SOCanon.neg.injEq] at h
          exact congrArg SOCanon.neg
            (toSOCanonSO_renameStr_compat W U _ _ eN1 eN2 eS1 eS2 h hb1 hb2 hS)
      | _ => simp only [toSOCanonSO] at h; cases h
  | .and _ _, φ₂, eN1, eN2, eS1, eS2, h, hb1, hb2, hS => by
      cases φ₂ with
      | and _ _ =>
          dsimp only [toSOCanonSO] at h; simp only [SOCanon.and.injEq] at h
          exact congrArg₂ SOCanon.and
            (toSOCanonSO_renameStr_compat W U _ _ eN1 eN2 eS1 eS2 h.1 hb1.1 hb2.1 hS)
            (toSOCanonSO_renameStr_compat W U _ _ eN1 eN2 eS1 eS2 h.2 hb1.2 hb2.2 hS)
      | _ => simp only [toSOCanonSO] at h; cases h
  | .or _ _, φ₂, eN1, eN2, eS1, eS2, h, hb1, hb2, hS => by
      cases φ₂ with
      | or _ _ =>
          dsimp only [toSOCanonSO] at h; simp only [SOCanon.or.injEq] at h
          exact congrArg₂ SOCanon.or
            (toSOCanonSO_renameStr_compat W U _ _ eN1 eN2 eS1 eS2 h.1 hb1.1 hb2.1 hS)
            (toSOCanonSO_renameStr_compat W U _ _ eN1 eN2 eS1 eS2 h.2 hb1.2 hb2.2 hS)
      | _ => simp only [toSOCanonSO] at h; cases h
  | .imp _ _, φ₂, eN1, eN2, eS1, eS2, h, hb1, hb2, hS => by
      cases φ₂ with
      | imp _ _ =>
          dsimp only [toSOCanonSO] at h; simp only [SOCanon.imp.injEq] at h
          exact congrArg₂ SOCanon.imp
            (toSOCanonSO_renameStr_compat W U _ _ eN1 eN2 eS1 eS2 h.1 hb1.1 hb2.1 hS)
            (toSOCanonSO_renameStr_compat W U _ _ eN1 eN2 eS1 eS2 h.2 hb1.2 hb2.2 hS)
      | _ => simp only [toSOCanonSO] at h; cases h
  | .bAll x₁ b₁ _, φ₂, eN1, eN2, eS1, eS2, h, hb1, hb2, hS => by
      cases φ₂ with
      | bAll x₂ b₂ _ =>
          dsimp only [toSOCanonSO] at h; simp only [SOCanon.bAll.injEq] at h
          dsimp only [SOFormula.renameStr, toSOCanonSO]
          exact congrArg₂ SOCanon.bAll
            (toSOCanonNum_renameStr_compat_envS W U b₁ b₂ eN1 eN2 eS1 eS2 h.1 hS)
            (toSOCanonSO_renameStr_compat W U _ _ (pushDBEnv x₁ eN1) (pushDBEnv x₂ eN2) eS1 eS2
              h.2 hb1.2 hb2.2 hS)
      | _ => simp only [toSOCanonSO] at h; cases h
  | .bEx x₁ b₁ _, φ₂, eN1, eN2, eS1, eS2, h, hb1, hb2, hS => by
      cases φ₂ with
      | bEx x₂ b₂ _ =>
          dsimp only [toSOCanonSO] at h; simp only [SOCanon.bEx.injEq] at h
          dsimp only [SOFormula.renameStr, toSOCanonSO]
          exact congrArg₂ SOCanon.bEx
            (toSOCanonNum_renameStr_compat_envS W U b₁ b₂ eN1 eN2 eS1 eS2 h.1 hS)
            (toSOCanonSO_renameStr_compat W U _ _ (pushDBEnv x₁ eN1) (pushDBEnv x₂ eN2) eS1 eS2
              h.2 hb1.2 hb2.2 hS)
      | _ => simp only [toSOCanonSO] at h; cases h
  | .exStr V₁ t₁ _, φ₂, eN1, eN2, eS1, eS2, h, hb1, hb2, hS => by
      cases φ₂ with
      | exStr V₂ t₂ _ =>
          dsimp only [toSOCanonSO] at h; simp only [SOCanon.exStr.injEq] at h
          have h1 : V₁ ≠ W := by have := hb1.1; omega
          have h2 : V₂ ≠ W := by have := hb2.1; omega
          simp only [SOFormula.renameStr, h1, h2, ↓reduceIte, toSOCanonSO]
          refine congrArg₂ SOCanon.exStr
            (toSOCanonNum_renameStr_compat_envS W U t₁ t₂ eN1 eN2 eS1 eS2 h.1 hS)
            (toSOCanonSO_renameStr_compat W U _ _ eN1 eN2 (pushDBEnv V₁ eS1) (pushDBEnv V₂ eS2)
              h.2 hb1.2 hb2.2 ?_)
          intro Z hZ
          have hZ1 : Z ≠ V₁ := by have := hb1.1; omega
          have hZ2 : Z ≠ V₂ := by have := hb2.1; omega
          simp [pushDBEnv, hZ1, hZ2, (hS Z hZ).1, (hS Z hZ).2]
      | _ => simp only [toSOCanonSO] at h; cases h
  | .allStr V₁ t₁ _, φ₂, eN1, eN2, eS1, eS2, h, hb1, hb2, hS => by
      cases φ₂ with
      | allStr V₂ t₂ _ =>
          dsimp only [toSOCanonSO] at h; simp only [SOCanon.allStr.injEq] at h
          have h1 : V₁ ≠ W := by have := hb1.1; omega
          have h2 : V₂ ≠ W := by have := hb2.1; omega
          simp only [SOFormula.renameStr, h1, h2, ↓reduceIte, toSOCanonSO]
          refine congrArg₂ SOCanon.allStr
            (toSOCanonNum_renameStr_compat_envS W U t₁ t₂ eN1 eN2 eS1 eS2 h.1 hS)
            (toSOCanonSO_renameStr_compat W U _ _ eN1 eN2 (pushDBEnv V₁ eS1) (pushDBEnv V₂ eS2)
              h.2 hb1.2 hb2.2 ?_)
          intro Z hZ
          have hZ1 : Z ≠ V₁ := by have := hb1.1; omega
          have hZ2 : Z ≠ V₂ := by have := hb2.1; omega
          simp [pushDBEnv, hZ1, hZ2, (hS Z hZ).1, (hS Z hZ).2]
      | _ => simp only [toSOCanonSO] at h; cases h

private theorem soRenameStr_substNumRaw_comm (W U x z : Nat) :
    ∀ φ : SOFormula, φ.boundsGe (x + 1) 0 →
      (φ.substNumRaw x (.var z)).renameStr W U = (φ.renameStr W U).substNumRaw x (.var z)
  | .s0 b, _ => congrArg SOFormula.s0 (sigmaB0RenameStr_substNum_comm W U x (.var z) b)
  | .neg φ, h => congrArg SOFormula.neg (soRenameStr_substNumRaw_comm W U x z φ h)
  | .and φ ψ, ⟨h1, h2⟩ => by
      dsimp only [SOFormula.substNumRaw, SOFormula.renameStr]
      rw [soRenameStr_substNumRaw_comm W U x z φ h1, soRenameStr_substNumRaw_comm W U x z ψ h2]
  | .or φ ψ, ⟨h1, h2⟩ => by
      dsimp only [SOFormula.substNumRaw, SOFormula.renameStr]
      rw [soRenameStr_substNumRaw_comm W U x z φ h1, soRenameStr_substNumRaw_comm W U x z ψ h2]
  | .imp φ ψ, ⟨h1, h2⟩ => by
      dsimp only [SOFormula.substNumRaw, SOFormula.renameStr]
      rw [soRenameStr_substNumRaw_comm W U x z φ h1, soRenameStr_substNumRaw_comm W U x z ψ h2]
  | .bAll y b φ, ⟨hy, h⟩ => by
      have hyx : y ≠ x := by omega
      dsimp only [SOFormula.substNumRaw, SOFormula.renameStr]
      simp only [hyx, ↓reduceIte, SOFormula.renameStr, SOFormula.substNumRaw]
      rw [numTermRenameStr_substNum_comm, soRenameStr_substNumRaw_comm W U x z φ h]
      rfl
  | .bEx y b φ, ⟨hy, h⟩ => by
      have hyx : y ≠ x := by omega
      dsimp only [SOFormula.substNumRaw, SOFormula.renameStr]
      simp only [hyx, ↓reduceIte, SOFormula.renameStr, SOFormula.substNumRaw]
      rw [numTermRenameStr_substNum_comm, soRenameStr_substNumRaw_comm W U x z φ h]
      rfl
  | .exStr V t φ, ⟨_, h⟩ => by
      have hvar : numTermRenameStr W U (.var z) = .var z := rfl
      dsimp only [SOFormula.substNumRaw, SOFormula.renameStr]
      by_cases hVW : V = W <;>
        simp [hVW, numTermRenameStr_substNum_comm, hvar, soRenameStr_substNumRaw_comm W U x z φ h]
  | .allStr V t φ, ⟨_, h⟩ => by
      have hvar : numTermRenameStr W U (.var z) = .var z := rfl
      dsimp only [SOFormula.substNumRaw, SOFormula.renameStr]
      by_cases hVW : V = W <;>
        simp [hVW, numTermRenameStr_substNum_comm, hvar, soRenameStr_substNumRaw_comm W U x z φ h]

/-- Canonical `toSOCanonSO` push commuting outer `.substNum x (.var z)` inside `.renameStr W U`
after bound-variable freshening. -/
theorem toSOCanonSO_renameStr_substNum_push (W U x z nextS : Nat) (ψ : SOFormula)
    (hx : x < z + 1) (hz : ψ.maxNumVar < z) (hnextS : max ψ.maxStrVar (max W U) < nextS)
    (hbvψ : ψ.boundsGe 0 (max W U + 1)) :
    toSOCanonSO (fun _ => none) (fun _ => none) ((ψ.renameStr W U).substNum x (.var z)) =
      toSOCanonSO (fun _ => none) (fun _ => none)
        ((((ψ.freshen id id (z + 1) nextS).1).substNumRaw x (.var z)).renameStr W U) := by
  let ψ' := (ψ.freshen id id (z + 1) nextS).1
  have hnb : soNumBoundsGe (z + 1) (ψ'.renameStr W U) := by
    have hbv := soBoundsGe_renameStr W U (z + 1) nextS ψ'
      (soFreshen_boundsGe ψ id id (z + 1) nextS)
    exact soNumBoundsGe_of_boundsGe (z + 1) nextS _ hbv
  have hsubEq : (ψ'.renameStr W U).substNum x (.var z) =
      (ψ'.renameStr W U).substNumRaw x (.var z) :=
    soSubstNum_eq_substNumRaw_of_numBoundsGe x z _ hnb hx
  have hpush : toSOCanonSO (pushDBEnv x (fun _ => none)) (fun _ => none) ψ =
      toSOCanonSO (pushDBEnv x (fun _ => none)) (fun _ => none) ψ' := by
    refine (toSOCanonSO_freshen ψ id id (z + 1) nextS
      (pushDBEnv x (fun _ => none)) (pushDBEnv x (fun _ => none)) (fun _ => none) (fun _ => none)
      (fun y hy => by dsimp [id]; omega) (fun _ _ => ⟨rfl, fun _ => rfl⟩)
      (fun y k hk => by by_cases hyx : y = x <;> simp [pushDBEnv, hyx] at hk ⊢; exact Nat.le_of_lt_succ hx)
      (fun X hX => by dsimp [id]; omega) (fun _ _ => ⟨rfl, fun _ => rfl⟩)
      (fun _ _ hk => by cases hk)).symm
  have hren : toSOCanonSO (pushDBEnv x (fun _ => none)) (fun _ => none) (ψ.renameStr W U) =
      toSOCanonSO (pushDBEnv x (fun _ => none)) (fun _ => none) (ψ'.renameStr W U) :=
    toSOCanonSO_renameStr_compat W U ψ ψ'
      (pushDBEnv x (fun _ => none)) (pushDBEnv x (fun _ => none)) (fun _ => none) (fun _ => none)
      hpush hbvψ (soBoundsGe_mono (by omega) (by omega) _ (soFreshen_boundsGe ψ id id (z + 1) nextS))
      (fun _ _ => ⟨rfl, rfl⟩)
  rw [toSOCanonSO_substNum_open0, hren, ← toSOCanonSO_substNum_open0, hsubEq,
    ← soRenameStr_substNumRaw_comm W U x z ψ'
      (soBoundsGe_mono (by omega) (by omega) _ (soFreshen_boundsGe ψ id id (z + 1) nextS))]

end PNP.SecondOrderPHHierarchy
