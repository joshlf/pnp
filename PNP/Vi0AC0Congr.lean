/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Vi0AC0VarMap

/-!
# `V⁰` Alpha-Congruence & Variable Adaptation (`adaptH0Vars`)

Constructs the capture-avoiding `HVal0` variable-adaptation engine `adaptH0Vars` /
`adaptH0VarsCore`, binder-range invariants, and free-variable bounding lemmas needed to transport
`checkH0` witnesses across arbitrary `FormulaRel`-equivalent `SOFormula`s:

1. **`SameStrBinders` & `SameNumShape`**:
   - Structural shape congruences on `SOFormula` modulo bound variable renaming.
2. **`adaptH0VarsCore` / `adaptH0Vars` & Freshness Specs**:
   - Capture-avoiding binder renaming, `adaptH0VarsCore_congr_shape_right`,
     `HVal0.usedFreeNumVar`, and `HVal0.usedFreeStrVar` bounds.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SecondOrderPHHierarchy

open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BoundedDepthFregeAndInterpolation
open PNP.SecondOrderBoundedArith

/-! ## Section 1: Unified Formula-Congruence Witness Adaptation (`SameStrBinders`, `adaptH0Vars`) -/

/-- Structural agreement of two `SOFormula`s above atomic `Σ^B_0` subformulas, allowing
    differing bound variable names in quantifiers. -/
def SameStrBinders : SOFormula → SOFormula → Prop
  | .s0 _, .s0 _ => True
  | .neg φ₁, .neg φ₂ => SameStrBinders φ₁ φ₂
  | .and a₁ b₁, .and a₂ b₂ | .or a₁ b₁, .or a₂ b₂ | .imp a₁ b₁, .imp a₂ b₂ =>
      SameStrBinders a₁ a₂ ∧ SameStrBinders b₁ b₂
  | .bAll _ _ ψ₁, .bAll _ _ ψ₂ | .bEx _ _ ψ₁, .bEx _ _ ψ₂ => SameStrBinders ψ₁ ψ₂
  | .exStr _ _ ψ₁, .exStr _ _ ψ₂ | .allStr _ _ ψ₁, .allStr _ _ ψ₂ => SameStrBinders ψ₁ ψ₂
  | _, _ => False

/-- Reflexivity of `SameStrBinders`. -/
theorem sameStrBinders_refl : ∀ φ : SOFormula, SameStrBinders φ φ
  | .s0 _ => trivial
  | .neg φ => sameStrBinders_refl φ
  | .and a b | .or a b | .imp a b => ⟨sameStrBinders_refl a, sameStrBinders_refl b⟩
  | .bAll _ _ ψ | .bEx _ _ ψ | .exStr _ _ ψ | .allStr _ _ ψ => sameStrBinders_refl ψ

/-- Symmetry of `SameStrBinders`. -/
theorem sameStrBinders_symm :
    ∀ {φ₁ φ₂ : SOFormula}, SameStrBinders φ₁ φ₂ → SameStrBinders φ₂ φ₁
  | .s0 _, .s0 _, _ => trivial
  | .neg φ₁, .neg φ₂, h => sameStrBinders_symm (φ₁ := φ₁) (φ₂ := φ₂) h
  | .and _ _, .and _ _, h | .or _ _, .or _ _, h | .imp _ _, .imp _ _, h =>
      ⟨sameStrBinders_symm h.1, sameStrBinders_symm h.2⟩
  | .bAll _ _ ψ₁, .bAll _ _ ψ₂, h | .bEx _ _ ψ₁, .bEx _ _ ψ₂, h |
    .exStr _ _ ψ₁, .exStr _ _ ψ₂, h | .allStr _ _ ψ₁, .allStr _ _ ψ₂, h =>
      sameStrBinders_symm (φ₁ := ψ₁) (φ₂ := ψ₂) h

/-- Transitivity of `SameStrBinders`. -/
theorem sameStrBinders_trans :
    ∀ {φ₁ φ₂ φ₃ : SOFormula},
      SameStrBinders φ₁ φ₂ → SameStrBinders φ₂ φ₃ → SameStrBinders φ₁ φ₃
  | .s0 _, .s0 _, .s0 _, _, _ => trivial
  | .neg φ₁, .neg φ₂, .neg φ₃, h1, h2 =>
      sameStrBinders_trans (φ₁ := φ₁) (φ₂ := φ₂) (φ₃ := φ₃) h1 h2
  | .and _ _, .and _ _, .and _ _, h1, h2 | .or _ _, .or _ _, .or _ _, h1, h2 |
    .imp _ _, .imp _ _, .imp _ _, h1, h2 =>
      ⟨sameStrBinders_trans h1.1 h2.1, sameStrBinders_trans h1.2 h2.2⟩
  | .bAll _ _ ψ₁, .bAll _ _ ψ₂, .bAll _ _ ψ₃, h1, h2 |
    .bEx _ _ ψ₁, .bEx _ _ ψ₂, .bEx _ _ ψ₃, h1, h2 |
    .exStr _ _ ψ₁, .exStr _ _ ψ₂, .exStr _ _ ψ₃, h1, h2 |
    .allStr _ _ ψ₁, .allStr _ _ ψ₂, .allStr _ _ ψ₃, h1, h2 =>
      sameStrBinders_trans (φ₁ := ψ₁) (φ₂ := ψ₂) (φ₃ := ψ₃) h1 h2

private theorem sameStrBinders_freshen_left (renN renS : Nat → Nat) (nextN nextS : Nat) :
    ∀ φ : SOFormula, SameStrBinders (φ.freshen renN renS nextN nextS).1 φ
  | .s0 _ => trivial
  | .neg φ => sameStrBinders_freshen_left renN renS nextN nextS φ
  | .and a b | .or a b | .imp a b =>
      ⟨sameStrBinders_freshen_left renN renS nextN nextS a,
       sameStrBinders_freshen_left renN renS
         (a.freshen renN renS nextN nextS).2.1
         (a.freshen renN renS nextN nextS).2.2 b⟩
  | .bAll x _ ψ | .bEx x _ ψ =>
      sameStrBinders_freshen_left (updateEnv renN x nextN) renS (nextN + 1) nextS ψ
  | .exStr X _ ψ | .allStr X _ ψ =>
      sameStrBinders_freshen_left renN (updateEnv renS X nextS) nextN (nextS + 1) ψ

private theorem sameStrBinders_substNumRaw_left (x : Nat) (s : NumTerm) :
    ∀ φ : SOFormula, SameStrBinders (φ.substNumRaw x s) φ
  | .s0 _ => trivial
  | .neg φ => sameStrBinders_substNumRaw_left x s φ
  | .and a b | .or a b | .imp a b =>
      ⟨sameStrBinders_substNumRaw_left x s a, sameStrBinders_substNumRaw_left x s b⟩
  | .bAll y _ ψ | .bEx y _ ψ => by
      dsimp only [SOFormula.substNumRaw]
      split
      · exact sameStrBinders_refl ψ
      · exact sameStrBinders_substNumRaw_left x s ψ
  | .exStr _ _ ψ | .allStr _ _ ψ => sameStrBinders_substNumRaw_left x s ψ

private theorem sameStrBinders_substNum_left (x : Nat) (s : NumTerm) :
    ∀ φ : SOFormula, SameStrBinders (φ.substNum x s) φ
  | .s0 _ => trivial
  | .neg φ => sameStrBinders_substNum_left x s φ
  | .and a b | .or a b | .imp a b =>
      ⟨sameStrBinders_substNum_left x s a, sameStrBinders_substNum_left x s b⟩
  | .bAll y _ ψ | .bEx y _ ψ => by
      dsimp only [SOFormula.substNum]
      split
      · exact sameStrBinders_refl ψ
      · split
        · dsimp only [SameStrBinders]
          exact sameStrBinders_trans
            (sameStrBinders_substNumRaw_left x s _)
            (sameStrBinders_freshen_left _ _ _ _ ψ)
        · exact sameStrBinders_substNum_left x s ψ
  | .exStr X _ ψ | .allStr X _ ψ => by
      dsimp only [SOFormula.substNum]
      split
      · dsimp only [SameStrBinders]
        exact sameStrBinders_trans
          (sameStrBinders_substNumRaw_left x s _)
          (sameStrBinders_freshen_left _ _ _ _ ψ)
      · exact sameStrBinders_substNum_left x s ψ

private theorem sameStrBinders_substNum_var_congr (x₁ x₂ : Nat) (t₁ t₂ : NumTerm)
    {φ₁ φ₂ : SOFormula} (h : SameStrBinders φ₁ φ₂) :
    SameStrBinders (φ₁.substNum x₁ t₁) (φ₂.substNum x₂ t₂) :=
  sameStrBinders_trans (sameStrBinders_substNum_left x₁ t₁ φ₁)
    (sameStrBinders_trans h (sameStrBinders_symm (sameStrBinders_substNum_left x₂ t₂ φ₂)))

/-- Number of first-order `HVal0` numeric binders (`letNum`, `letMin`, `lamBAll`) allocated
    inside `h`. -/
def HVal0.numBinders : HVal0 → Nat
  | .unit => 0
  | .pair ha hb => ha.numBinders + hb.numBinders
  | .num _ r => r.numBinders
  | .str _ r => r.numBinders
  | .ite _ ha hb => ha.numBinders + hb.numBinders
  | .letNum _ _ body => body.numBinders + 1
  | .letMin _ _ _ body => body.numBinders + 1
  | .letStr _ _ body => body.numBinders
  | .lamBAll _ body => body.numBinders + 1

private theorem sameStrBinders_hasNoStrQuant {φ₁ φ₂ : SOFormula}
    (h : SameStrBinders φ₁ φ₂) : hasNoStrQuant φ₁ = hasNoStrQuant φ₂ := by
  induction φ₁ generalizing φ₂ with
  | s0 _ => cases φ₂ <;> first | rfl | exact False.elim h
  | neg a₁ ih => cases φ₂ with
    | neg a₂ => exact ih (φ₂ := a₂) h
    | _ => exact False.elim h
  | and a₁ b₁ iha ihb => cases φ₂ with
    | and a₂ b₂ => dsimp only [hasNoStrQuant]; rw [iha h.1, ihb h.2]
    | _ => exact False.elim h
  | or a₁ b₁ iha ihb => cases φ₂ with
    | or a₂ b₂ => dsimp only [hasNoStrQuant]; rw [iha h.1, ihb h.2]
    | _ => exact False.elim h
  | imp a₁ b₁ iha ihb => cases φ₂ with
    | imp a₂ b₂ => dsimp only [hasNoStrQuant]; rw [iha h.1, ihb h.2]
    | _ => exact False.elim h
  | bAll _ _ ψ₁ ih => cases φ₂ with
    | bAll _ _ ψ₂ => exact ih (φ₂ := ψ₂) h
    | _ => exact False.elim h
  | bEx _ _ ψ₁ ih => cases φ₂ with
    | bEx _ _ ψ₂ => exact ih (φ₂ := ψ₂) h
    | _ => exact False.elim h
  | exStr _ _ _ => cases φ₂ <;> first | rfl | exact False.elim h
  | allStr _ _ _ => cases φ₂ <;> first | rfl | exact False.elim h

private theorem numTermHasVar_le_maxVar' {x : Nat} :
    ∀ {t : NumTerm}, numTermHasVar x t = true → x ≤ t.maxVar
  | .var y, h => by
      simp only [numTermHasVar, decide_eq_true_eq] at h; subst h; simp [NumTerm.maxVar]
  | .add a b, h | .mul a b, h => by
      simp only [numTermHasVar, Bool.or_eq_true] at h
      rcases h with ha | hb
      · exact Nat.le_trans (numTermHasVar_le_maxVar' ha) (Nat.le_max_left _ _)
      · exact Nat.le_trans (numTermHasVar_le_maxVar' hb) (Nat.le_max_right _ _)

private theorem astDepth_substNumRaw' (x : Nat) (s : NumTerm) :
    ∀ φ : SOFormula, (φ.substNumRaw x s).astDepth = φ.astDepth
  | .s0 _ => rfl
  | .neg φ => congrArg (· + 1) (astDepth_substNumRaw' x s φ)
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      dsimp only [SOFormula.substNumRaw, SOFormula.astDepth]
      rw [astDepth_substNumRaw' x s φ, astDepth_substNumRaw' x s ψ]
  | .bAll y _ φ | .bEx y _ φ => by
      dsimp only [SOFormula.substNumRaw]
      split <;> simp [SOFormula.astDepth, astDepth_substNumRaw' x s φ]
  | .exStr _ _ φ | .allStr _ _ φ => by
      dsimp only [SOFormula.substNumRaw, SOFormula.astDepth]
      rw [astDepth_substNumRaw' x s φ]

/-- Numeric variables free in `HVal0` expressions along active non-`Σ^B_0` paths of `φ`. -/
def HVal0.usedFreeNumVar (φ : SOFormula) (u : Nat) (h : HVal0) : Bool :=
  if hasNoStrQuant φ then false
  else match h with
  | HVal0.unit => false
  | HVal0.ite c a b => c.hasFreeNumVar u || a.usedFreeNumVar φ u || b.usedFreeNumVar φ u
  | HVal0.letNum x n body => n.hasFreeNumVar u || (decide (u ≠ x) && body.usedFreeNumVar φ u)
  | HVal0.letMin x t cond body =>
      numTermHasVar u t || (decide (u ≠ x) && (cond.hasFreeNumVar u || body.usedFreeNumVar φ u))
  | HVal0.letStr _ g body => g.hasFreeNumVar u || body.usedFreeNumVar φ u
  | HVal0.pair ha hb =>
      match φ with
      | .neg ψ => (HVal0.pair ha hb).usedFreeNumVar ψ u
      | .and a b | .or a b | .imp a b => ha.usedFreeNumVar a u || hb.usedFreeNumVar b u
      | _ => false
  | HVal0.num n r =>
      match φ with
      | .neg ψ => (HVal0.num n r).usedFreeNumVar ψ u
      | .bAll x _ ψ | .bEx x _ ψ =>
          n.hasFreeNumVar u || r.usedFreeNumVar (ψ.substNum x (.var (ψ.maxNumVar + 1))) u
      | _ => false
  | HVal0.str g r =>
      match φ with
      | .neg ψ => (HVal0.str g r).usedFreeNumVar ψ u
      | .exStr _ _ ψ | .allStr _ _ ψ => g.hasFreeNumVar u || r.usedFreeNumVar ψ u
      | _ => false
  | HVal0.lamBAll z body =>
      match φ with
      | .neg ψ => (HVal0.lamBAll z body).usedFreeNumVar ψ u
      | .bAll x _ ψ | .bEx x _ ψ =>
          decide (u ≠ z) && body.usedFreeNumVar (ψ.substNum x (.var (ψ.maxNumVar + 1))) u
      | _ => false
termination_by (φ.astDepth, sizeOf h)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; decreasing_tactic)
    | (apply Prod.Lex.left; simp [SOFormula.astDepth, astDepth_substNum', astDepth_substNumRaw']; try omega)

private theorem usedFreeNumVar_congr_shape :
    ∀ {φ₁ φ₂ : SOFormula} (u : Nat) (h : HVal0),
      SameStrBinders φ₁ φ₂ → h.usedFreeNumVar φ₁ u = h.usedFreeNumVar φ₂ u
  | φ₁, φ₂, u, h, hs => by
      rw [HVal0.usedFreeNumVar.eq_def, HVal0.usedFreeNumVar.eq_def φ₂ u h]
      rw [sameStrBinders_hasNoStrQuant hs]
      split
      · rfl
      · cases h with
        | unit => rfl
        | ite c a b =>
            dsimp only
            rw [usedFreeNumVar_congr_shape u a hs, usedFreeNumVar_congr_shape u b hs]
        | letNum x n body => dsimp only; rw [usedFreeNumVar_congr_shape u body hs]
        | letMin x t cond body => dsimp only; rw [usedFreeNumVar_congr_shape u body hs]
        | letStr Z g body => dsimp only; rw [usedFreeNumVar_congr_shape u body hs]
        | pair ha hb =>
            cases φ₁ <;> cases φ₂ <;> first | (exact False.elim hs) | rfl | skip
            · dsimp only; exact usedFreeNumVar_congr_shape u (HVal0.pair ha hb) hs
            all_goals
              dsimp only
              rw [usedFreeNumVar_congr_shape u ha hs.1, usedFreeNumVar_congr_shape u hb hs.2]
        | num n r =>
            cases φ₁ <;> cases φ₂ <;> first | (exact False.elim hs) | rfl | skip
            · dsimp only; exact usedFreeNumVar_congr_shape u (HVal0.num n r) hs
            all_goals
              dsimp only
              exact congrArg (n.hasFreeNumVar u || ·)
                (usedFreeNumVar_congr_shape u r (sameStrBinders_substNum_var_congr _ _ _ _ hs))
        | str g r =>
            cases φ₁ <;> cases φ₂ <;> first | (exact False.elim hs) | rfl | skip
            · dsimp only; exact usedFreeNumVar_congr_shape u (HVal0.str g r) hs
            all_goals
              dsimp only
              exact congrArg (g.hasFreeNumVar u || ·) (usedFreeNumVar_congr_shape u r hs)
        | lamBAll z body =>
            cases φ₁ <;> cases φ₂ <;> first | (exact False.elim hs) | rfl | skip
            · dsimp only; exact usedFreeNumVar_congr_shape u (HVal0.lamBAll z body) hs
            all_goals
              dsimp only
              exact congrArg (decide (u ≠ z) && ·)
                (usedFreeNumVar_congr_shape u body (sameStrBinders_substNum_var_congr _ _ _ _ hs))
termination_by φ₁ _ _ h _ => (φ₁.astDepth, sizeOf h)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; decreasing_tactic)
    | (apply Prod.Lex.left; simp_all [SOFormula.astDepth, astDepth_substNum', astDepth_substNumRaw']; try omega)

/-- Every used free numeric variable of `h` under `φ` is bounded by `h.maxVar`. -/
theorem usedFreeNumVar_le_maxVar :
    ∀ {φ : SOFormula} {u : Nat} {h : HVal0},
      h.usedFreeNumVar φ u = true → u ≤ h.maxVar
  | φ, u, h, hu => by
      rw [HVal0.usedFreeNumVar.eq_def] at hu
      split at hu
      · cases hu
      · cases h with
        | unit => cases hu
        | ite c a b =>
            dsimp only [HVal0.maxVar]
            rcases Bool.or_eq_true _ _ |>.mp hu with hc | hb
            · rcases Bool.or_eq_true _ _ |>.mp hc with hc | ha
              · exact Nat.le_trans (symBool0_hasFreeNumVar_le_maxVar c hc) (Nat.le_max_left _ _)
              · exact Nat.le_trans (usedFreeNumVar_le_maxVar ha)
                  (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
            · exact Nat.le_trans (usedFreeNumVar_le_maxVar hb)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        | letNum x n body =>
            dsimp only [HVal0.maxVar]
            rcases Bool.or_eq_true _ _ |>.mp hu with hn | hb
            · exact Nat.le_trans (symNum0_hasFreeNumVar_le_maxVar n hn)
                (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
            · exact Nat.le_trans (usedFreeNumVar_le_maxVar (Bool.and_eq_true _ _ |>.mp hb).2)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        | letMin x t cond body =>
            dsimp only [HVal0.maxVar]
            rcases Bool.or_eq_true _ _ |>.mp hu with ht | hb
            · exact Nat.le_trans (numTermHasVar_le_maxVar' ht)
                (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
            · rcases Bool.or_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hb).2 with hc | hbody
              · exact Nat.le_trans (symBool0_hasFreeNumVar_le_maxVar cond hc)
                  (Nat.le_trans (Nat.le_max_left _ _)
                    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
              · exact Nat.le_trans (usedFreeNumVar_le_maxVar hbody)
                  (Nat.le_trans (Nat.le_max_right _ _)
                    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
        | letStr Z g body =>
            dsimp only [HVal0.maxVar]
            rcases Bool.or_eq_true _ _ |>.mp hu with hg | hbody
            · exact Nat.le_trans (symStr0_hasFreeNumVar_le_maxVar g hg) (Nat.le_max_left _ _)
            · exact Nat.le_trans (usedFreeNumVar_le_maxVar hbody) (Nat.le_max_right _ _)
        | pair ha hb =>
            cases φ <;> first | (cases hu) | skip
            · exact usedFreeNumVar_le_maxVar hu
            all_goals
              dsimp only [HVal0.maxVar]
              rcases Bool.or_eq_true _ _ |>.mp hu with h1 | h2
              · exact Nat.le_trans (usedFreeNumVar_le_maxVar h1) (Nat.le_max_left _ _)
              · exact Nat.le_trans (usedFreeNumVar_le_maxVar h2) (Nat.le_max_right _ _)
        | num n r =>
            cases φ <;> first | (cases hu) | skip
            · exact usedFreeNumVar_le_maxVar hu
            all_goals
              dsimp only [HVal0.maxVar]
              rcases Bool.or_eq_true _ _ |>.mp hu with hn | hr
              · exact Nat.le_trans (symNum0_hasFreeNumVar_le_maxVar n hn) (Nat.le_max_left _ _)
              · exact Nat.le_trans (usedFreeNumVar_le_maxVar hr) (Nat.le_max_right _ _)
        | str g r =>
            cases φ <;> first | (cases hu) | skip
            · exact usedFreeNumVar_le_maxVar hu
            all_goals
              dsimp only [HVal0.maxVar]
              rcases Bool.or_eq_true _ _ |>.mp hu with hg | hr
              · exact Nat.le_trans (symStr0_hasFreeNumVar_le_maxVar g hg) (Nat.le_max_left _ _)
              · exact Nat.le_trans (usedFreeNumVar_le_maxVar hr) (Nat.le_max_right _ _)
        | lamBAll z body =>
            cases φ <;> first | (cases hu) | skip
            · exact usedFreeNumVar_le_maxVar hu
            all_goals
              dsimp only [HVal0.maxVar]
              exact Nat.le_trans (usedFreeNumVar_le_maxVar (Bool.and_eq_true _ _ |>.mp hu).2)
                (Nat.le_max_right _ _)
termination_by φ _ h _ => (φ.astDepth, sizeOf h)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; decreasing_tactic)
    | (apply Prod.Lex.left; simp_all [SOFormula.astDepth, astDepth_substNum', astDepth_substNumRaw']; try omega)

/-- Thread variable-renaming adaptation of an `HVal0` witness from `φ₁` to `φ₂`, returning
    `(h', symN', freshS')` with fresh `HVal0` binders in `[freshN, freshN + h.numBinders)`,
    fresh symbolic `letNum`/`letMin` binders in `[symN, symN')`, and fresh `letStr` binders
    in `[freshS, freshS')`. -/
def adaptH0VarsCore (φ₁ φ₂ : SOFormula) (renN renS : Nat → Nat)
    (freshN symN freshS : Nat) (h : HVal0) : HVal0 × Nat × Nat :=
  if hasNoStrQuant φ₁ then (.unit, symN, freshS)
  else match h with
  | HVal0.unit => (.unit, symN, freshS)
  | HVal0.ite c a b =>
      let pc := c.mapVars renN renS symN freshS
      let ra := adaptH0VarsCore φ₁ φ₂ renN renS freshN pc.2.1 pc.2.2 a
      let rb := adaptH0VarsCore φ₁ φ₂ renN renS (freshN + a.numBinders) ra.2.1 ra.2.2 b
      (.ite pc.1 ra.1 rb.1, rb.2.1, rb.2.2)
  | HVal0.letNum x n body =>
      let pn := n.mapVars renN renS symN freshS
      let x' := freshN + body.numBinders
      let rb := adaptH0VarsCore φ₁ φ₂ (updateEnv renN x x') renS freshN pn.2.1 pn.2.2 body
      (.letNum x' pn.1 rb.1, rb.2.1, rb.2.2)
  | HVal0.letMin x t cond body =>
      let t' := numTermMapStr renS (t.mapVar renN)
      let x' := freshN + body.numBinders
      let pc := cond.mapVars (updateEnv renN x x') renS symN freshS
      let rb := adaptH0VarsCore φ₁ φ₂ (updateEnv renN x x') renS freshN pc.2.1 pc.2.2 body
      (.letMin x' t' pc.1 rb.1, rb.2.1, rb.2.2)
  | HVal0.letStr Z g body =>
      let pg := g.mapVars renN renS symN freshS
      let Z' := pg.2.2
      let rb := adaptH0VarsCore φ₁ φ₂ renN (updateEnv renS Z Z') freshN pg.2.1 (Z' + 1) body
      (.letStr Z' pg.1 rb.1, rb.2.1, rb.2.2)
  | HVal0.pair ha hb =>
      match φ₁, φ₂ with
      | .neg ψ₁, .neg ψ₂ => adaptH0VarsCore ψ₁ ψ₂ renN renS freshN symN freshS (.pair ha hb)
      | .and a₁ b₁, .and a₂ b₂ | .or a₁ b₁, .or a₂ b₂ | .imp a₁ b₁, .imp a₂ b₂ =>
          let ra := adaptH0VarsCore a₁ a₂ renN renS freshN symN freshS ha
          let rb := adaptH0VarsCore b₁ b₂ renN renS (freshN + ha.numBinders) ra.2.1 ra.2.2 hb
          (.pair ra.1 rb.1, rb.2.1, rb.2.2)
      | _, _ => (.unit, symN, freshS)
  | HVal0.num n r =>
      match φ₁, φ₂ with
      | .neg ψ₁, .neg ψ₂ => adaptH0VarsCore ψ₁ ψ₂ renN renS freshN symN freshS (.num n r)
      | .bAll x₁ _ ψ₁, .bAll x₂ _ ψ₂ | .bEx x₁ _ ψ₁, .bEx x₂ _ ψ₂ =>
          let pn := n.mapVars renN renS symN freshS
          let v₁ := max x₁ (max ψ₁.maxNumVar r.maxVar) + 1
          let v₂ := max x₂ (max ψ₂.maxNumVar (max freshN symN)) + 1
          let rr := adaptH0VarsCore (ψ₁.substNum x₁ (.var v₁)) (ψ₂.substNum x₂ (.var v₂))
            renN renS freshN pn.2.1 pn.2.2 r
          (.num pn.1 rr.1, rr.2.1, rr.2.2)
      | _, _ => (.unit, symN, freshS)
  | HVal0.str g r =>
      match φ₁, φ₂ with
      | .neg ψ₁, .neg ψ₂ => adaptH0VarsCore ψ₁ ψ₂ renN renS freshN symN freshS (.str g r)
      | .exStr X₁ _ ψ₁, .exStr X₂ _ ψ₂ | .allStr X₁ _ ψ₁, .allStr X₂ _ ψ₂ =>
          let Z' := freshS
          let pg := g.mapVars renN renS symN (Z' + 1)
          let renS' : Nat → Nat := fun W =>
            if W = X₁ then X₂ else if renS W = X₂ then Z' else renS W
          let rr := adaptH0VarsCore ψ₁ ψ₂ renN renS' freshN pg.2.1 pg.2.2 r
          (.letStr Z' (copyStr0 X₂) (.str pg.1 rr.1), rr.2.1, rr.2.2)
      | _, _ => (.unit, symN, freshS)
  | HVal0.lamBAll z body =>
      match φ₁, φ₂ with
      | .neg ψ₁, .neg ψ₂ => adaptH0VarsCore ψ₁ ψ₂ renN renS freshN symN freshS (.lamBAll z body)
      | .bAll x₁ _ ψ₁, .bAll x₂ _ ψ₂ | .bEx x₁ _ ψ₁, .bEx x₂ _ ψ₂ =>
          let z' := freshN + body.numBinders
          let rb := adaptH0VarsCore (ψ₁.substNum x₁ (.var z)) (ψ₂.substNum x₂ (.var z'))
            (updateEnv renN z z') renS freshN symN freshS body
          (.lamBAll z' rb.1, rb.2.1, rb.2.2)
      | _, _ => (.unit, symN, freshS)
termination_by (φ₁.astDepth, sizeOf h)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; decreasing_tactic)
    | (apply Prod.Lex.left; simp [SOFormula.astDepth, astDepth_substNum']; try omega)

/-- Adapt an `HVal0` witness from `φ₁` to `φ₂` under numeric/string variable maps `renN`/`renS`
    and fresh-variable watermarks `(freshN, symN, freshS)`. -/
def adaptH0Vars (φ₁ φ₂ : SOFormula) (renN renS : Nat → Nat)
    (freshN symN freshS : Nat) (h : HVal0) : HVal0 :=
  (adaptH0VarsCore φ₁ φ₂ renN renS freshN symN freshS h).1

/-- Decidable check for whether numeric variable `y` occurs as a bound `bAll`/`bEx` quantifier
    variable in `φ`. -/
def SOFormula.hasBoundNumVar (y : Nat) : SOFormula → Bool
  | .s0 _ => false
  | .neg φ => φ.hasBoundNumVar y
  | .and a b | .or a b | .imp a b => a.hasBoundNumVar y || b.hasBoundNumVar y
  | .bAll z _ ψ | .bEx z _ ψ => decide (z = y) || ψ.hasBoundNumVar y
  | .exStr _ _ ψ | .allStr _ _ ψ => ψ.hasBoundNumVar y

private theorem soFreshen_nextN_ge (renN renS : Nat → Nat) (nextS : Nat) :
    ∀ (φ : SOFormula) (nextN : Nat), nextN ≤ (φ.freshen renN renS nextN nextS).2.1
  | .s0 φ, nextN => by
      dsimp only [SOFormula.freshen]
      exact (sigmaB0MapStr renS φ).freshen_le_snd renN nextN
  | .neg φ, nextN => soFreshen_nextN_ge renN renS nextS φ nextN
  | .and a b, nextN | .or a b, nextN | .imp a b, nextN => by
      dsimp only [SOFormula.freshen]
      exact Nat.le_trans (soFreshen_nextN_ge renN renS nextS a nextN)
        (soFreshen_nextN_ge renN renS (a.freshen renN renS nextN nextS).2.2 b _)
  | .bAll x _ ψ, nextN | .bEx x _ ψ, nextN => by
      dsimp only [SOFormula.freshen]
      exact Nat.le_trans (Nat.le_succ _)
        (soFreshen_nextN_ge (updateEnv renN x nextN) renS nextS ψ (nextN + 1))
  | .exStr X _ ψ, nextN | .allStr X _ ψ, nextN => by
      dsimp only [SOFormula.freshen]
      exact soFreshen_nextN_ge renN (updateEnv renS X nextS) (nextS + 1) ψ nextN

private theorem soHasBoundNumVar_freshen_lt (y : Nat) :
    ∀ (φ : SOFormula) (renN renS : Nat → Nat) (nextN nextS : Nat),
      y < nextN → (φ.freshen renN renS nextN nextS).1.hasBoundNumVar y = false
  | .s0 _, _, _, _, _, _ => rfl
  | .neg φ, renN, renS, nextN, nextS, h => soHasBoundNumVar_freshen_lt y φ renN renS nextN nextS h
  | .and a b, renN, renS, nextN, nextS, h | .or a b, renN, renS, nextN, nextS, h |
    .imp a b, renN, renS, nextN, nextS, h => by
      dsimp only [SOFormula.freshen, SOFormula.hasBoundNumVar]
      have hge := soFreshen_nextN_ge renN renS nextS a nextN
      simp only [Bool.or_eq_false_iff]
      exact ⟨soHasBoundNumVar_freshen_lt y a renN renS nextN nextS h,
        soHasBoundNumVar_freshen_lt y b renN renS (a.freshen renN renS nextN nextS).2.1
          (a.freshen renN renS nextN nextS).2.2 (Nat.lt_of_lt_of_le h hge)⟩
  | .bAll x _ ψ, renN, renS, nextN, nextS, h | .bEx x _ ψ, renN, renS, nextN, nextS, h => by
      dsimp only [SOFormula.freshen, SOFormula.hasBoundNumVar]
      have hne : decide (nextN = y) = false := decide_eq_false (by omega)
      rw [hne, soHasBoundNumVar_freshen_lt y ψ (updateEnv renN x nextN) renS (nextN + 1) nextS (by omega)]
      rfl
  | .exStr X _ ψ, renN, renS, nextN, nextS, h | .allStr X _ ψ, renN, renS, nextN, nextS, h => by
      dsimp only [SOFormula.freshen, SOFormula.hasBoundNumVar]
      exact soHasBoundNumVar_freshen_lt y ψ renN (updateEnv renS X nextS) nextN (nextS + 1) h

private theorem soHasBoundNumVar_substNumRaw (y x : Nat) (s : NumTerm) :
    ∀ φ : SOFormula, (φ.substNumRaw x s).hasBoundNumVar y = φ.hasBoundNumVar y
  | .s0 _ => rfl
  | .neg φ => soHasBoundNumVar_substNumRaw y x s φ
  | .and a b | .or a b | .imp a b => by
      dsimp only [SOFormula.substNumRaw, SOFormula.hasBoundNumVar]
      rw [soHasBoundNumVar_substNumRaw y x s a, soHasBoundNumVar_substNumRaw y x s b]
  | .bAll z _ ψ | .bEx z _ ψ => by
      dsimp only [SOFormula.substNumRaw, SOFormula.hasBoundNumVar]
      split
      · rfl
      · rw [soHasBoundNumVar_substNumRaw y x s ψ]
  | .exStr _ _ ψ | .allStr _ _ ψ => soHasBoundNumVar_substNumRaw y x s ψ

private theorem soHasBoundNumVar_le_maxNumVar {y : Nat} {φ : SOFormula}
    (h : φ.hasBoundNumVar y = true) : y ≤ φ.maxNumVar := by
  induction φ with
  | s0 _ => cases h
  | neg φ ih => exact ih h
  | and a b iha ihb | or a b iha ihb | imp a b iha ihb =>
      dsimp only [SOFormula.hasBoundNumVar, SOFormula.maxNumVar] at h ⊢
      rcases Bool.or_eq_true _ _ |>.mp h with ha | hb
      · exact Nat.le_trans (iha ha) (Nat.le_max_left _ _)
      · exact Nat.le_trans (ihb hb) (Nat.le_max_right _ _)
  | bAll z _ ψ ih | bEx z _ ψ ih =>
      dsimp only [SOFormula.hasBoundNumVar, SOFormula.maxNumVar] at h ⊢
      rcases Bool.or_eq_true _ _ |>.mp h with hz | hψ
      · simp only [decide_eq_true_eq] at hz; subst hz; exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hψ) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | exStr _ _ ψ ih | allStr _ _ ψ ih =>
      dsimp only [SOFormula.hasBoundNumVar, SOFormula.maxNumVar] at h ⊢
      exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

private theorem soHasBoundNumVar_substNum_gt (y₀ x v : Nat) :
    ∀ φ : SOFormula,
      (∀ w ≤ y₀, φ.hasBoundNumVar w = false) →
      ∀ w ≤ y₀, (φ.substNum x (.var v)).hasBoundNumVar w = false
  | .s0 _, _, _, _ => rfl
  | .neg φ, h, w, hw => soHasBoundNumVar_substNum_gt y₀ x v φ h w hw
  | .and a b, h, w, hw | .or a b, h, w, hw | .imp a b, h, w, hw => by
      dsimp only [SOFormula.substNum, SOFormula.hasBoundNumVar]
      simp only [Bool.or_eq_false_iff]
      exact ⟨soHasBoundNumVar_substNum_gt y₀ x v a (fun u hu => by
          have := h u hu; simp only [SOFormula.hasBoundNumVar, Bool.or_eq_false_iff] at this; exact this.1) w hw,
        soHasBoundNumVar_substNum_gt y₀ x v b (fun u hu => by
          have := h u hu; simp only [SOFormula.hasBoundNumVar, Bool.or_eq_false_iff] at this; exact this.2) w hw⟩
  | .bAll z b ψ, h, w, hw | .bEx z b ψ, h, w, hw => by
      have hzw : z ≠ w := by
        intro heq; subst heq
        have hfalse := h z hw
        simp [SOFormula.hasBoundNumVar] at hfalse
      have hz_gt : y₀ < z := by
        by_contra hle
        have := h z (Nat.not_lt.mp hle)
        simp [SOFormula.hasBoundNumVar] at this
      have hψ : ∀ u ≤ y₀, ψ.hasBoundNumVar u = false := fun u hu => by
        have := h u hu
        simp only [SOFormula.hasBoundNumVar, Bool.or_eq_false_iff] at this
        exact this.2
      dsimp only [SOFormula.substNum]
      by_cases hxz : z = x
      · subst hxz
        simp only [↓reduceIte, SOFormula.hasBoundNumVar, decide_eq_false hzw, Bool.false_or]
        exact hψ w hw
      · simp only [hxz, ↓reduceIte]
        split
        · dsimp only [SOFormula.hasBoundNumVar]
          rw [decide_eq_false (by omega), Bool.false_or, soHasBoundNumVar_substNumRaw]
          exact soHasBoundNumVar_freshen_lt w ψ _ id _ _ (by omega)
        · dsimp only [SOFormula.hasBoundNumVar]
          rw [decide_eq_false hzw, Bool.false_or]
          exact soHasBoundNumVar_substNum_gt y₀ x v ψ hψ w hw
  | .exStr X t ψ, h, w, hw | .allStr X t ψ, h, w, hw => by
      have hs : NumTerm.hasStrVar X (.var v) = false := rfl
      simp only [SOFormula.substNum, hs, Bool.false_eq_true, ↓reduceIte, SOFormula.hasBoundNumVar]
      exact soHasBoundNumVar_substNum_gt y₀ x v ψ h w hw

/-- Commutativity of string-variable and numeric-variable remapping on `NumTerm`. -/
theorem numTermMapStr_mapVar_comm (renS renN : Nat → Nat) :
    ∀ t : NumTerm, numTermMapStr renS (t.mapVar renN) = (numTermMapStr renS t).mapVar renN
  | .var _ | .zero | .one | .len _ => rfl
  | .add a b | .mul a b => by
      dsimp only [NumTerm.mapVar, numTermMapStr]
      rw [numTermMapStr_mapVar_comm renS renN a, numTermMapStr_mapVar_comm renS renN b]

private theorem numTermMapStr_comp (rs₁ rs₂ : Nat → Nat) :
    ∀ t : NumTerm, numTermMapStr rs₁ (numTermMapStr rs₂ t) = numTermMapStr (rs₁ ∘ rs₂) t
  | .var _ | .zero | .one | .len _ => rfl
  | .add a b | .mul a b => by
      dsimp only [numTermMapStr]
      rw [numTermMapStr_comp rs₁ rs₂ a, numTermMapStr_comp rs₁ rs₂ b]

private theorem numTermMapStr_substNum_var (rs : Nat → Nat) (x v : Nat) :
    ∀ t : NumTerm, numTermMapStr rs (t.substNum x (.var v)) = (numTermMapStr rs t).substNum x (.var v)
  | .var _ => by dsimp only [numTermMapStr, NumTerm.substNum]; split <;> rfl
  | .zero | .one | .len _ => rfl
  | .add a b | .mul a b => by
      dsimp only [NumTerm.substNum, numTermMapStr]
      rw [numTermMapStr_substNum_var rs x v a, numTermMapStr_substNum_var rs x v b]

private theorem sigmaB0MapStr_comp (rs₁ rs₂ : Nat → Nat) :
    ∀ p : SigmaB0Form, sigmaB0MapStr rs₁ (sigmaB0MapStr rs₂ p) = sigmaB0MapStr (rs₁ ∘ rs₂) p
  | .eq a b | .le a b | .lt a b => by
      dsimp only [sigmaB0MapStr]; rw [numTermMapStr_comp, numTermMapStr_comp]
  | .mem t _ => by dsimp only [sigmaB0MapStr]; rw [numTermMapStr_comp]; rfl
  | .const _ => rfl
  | .neg p => by dsimp only [sigmaB0MapStr]; rw [sigmaB0MapStr_comp rs₁ rs₂ p]
  | .and p q | .or p q => by
      dsimp only [sigmaB0MapStr]; rw [sigmaB0MapStr_comp rs₁ rs₂ p, sigmaB0MapStr_comp rs₁ rs₂ q]
  | .bAll _ b p | .bEx _ b p => by
      dsimp only [sigmaB0MapStr]; rw [numTermMapStr_comp, sigmaB0MapStr_comp rs₁ rs₂ p]

private theorem sigmaB0MapStr_freshen (rs rn : Nat → Nat) :
    ∀ (p : SigmaB0Form) (next : Nat),
      (p.freshen rn next).2 = ((sigmaB0MapStr rs p).freshen rn next).2 ∧
      sigmaB0MapStr rs (p.freshen rn next).1 = ((sigmaB0MapStr rs p).freshen rn next).1
  | .eq a b, _ | .le a b, _ | .lt a b, _ => by
      dsimp only [SigmaB0Form.freshen, sigmaB0MapStr]
      exact ⟨rfl, by rw [numTermMapStr_mapVar_comm, numTermMapStr_mapVar_comm]⟩
  | .mem t _, _ => by
      dsimp only [SigmaB0Form.freshen, sigmaB0MapStr]
      exact ⟨rfl, by rw [numTermMapStr_mapVar_comm]⟩
  | .const _, _ => ⟨rfl, rfl⟩
  | .neg p, next => by
      have ih := sigmaB0MapStr_freshen rs rn p next
      dsimp only [SigmaB0Form.freshen, sigmaB0MapStr]
      exact ⟨ih.1, congrArg SigmaB0Form.neg ih.2⟩
  | .and p q, next => by
      have ihp := sigmaB0MapStr_freshen rs rn p next
      have ihq := sigmaB0MapStr_freshen rs rn q (p.freshen rn next).2
      dsimp only [SigmaB0Form.freshen, sigmaB0MapStr]
      rw [ihp.1]
      exact ⟨by rw [← ihp.1]; exact ihq.1, congrArg₂ SigmaB0Form.and ihp.2 (by rw [← ihp.1]; exact ihq.2)⟩
  | .or p q, next => by
      have ihp := sigmaB0MapStr_freshen rs rn p next
      have ihq := sigmaB0MapStr_freshen rs rn q (p.freshen rn next).2
      dsimp only [SigmaB0Form.freshen, sigmaB0MapStr]
      rw [ihp.1]
      exact ⟨by rw [← ihp.1]; exact ihq.1, congrArg₂ SigmaB0Form.or ihp.2 (by rw [← ihp.1]; exact ihq.2)⟩
  | .bAll y b p, next => by
      have ih := sigmaB0MapStr_freshen rs (updateEnv rn y next) p (next + 1)
      dsimp only [SigmaB0Form.freshen, sigmaB0MapStr]
      exact ⟨ih.1, congrArg₂ (SigmaB0Form.bAll next) (numTermMapStr_mapVar_comm rs rn b) ih.2⟩
  | .bEx y b p, next => by
      have ih := sigmaB0MapStr_freshen rs (updateEnv rn y next) p (next + 1)
      dsimp only [SigmaB0Form.freshen, sigmaB0MapStr]
      exact ⟨ih.1, congrArg₂ (SigmaB0Form.bEx next) (numTermMapStr_mapVar_comm rs rn b) ih.2⟩

private theorem sigmaB0MapStr_substNumRaw_var (rs : Nat → Nat) (x v : Nat) :
    ∀ p : SigmaB0Form, sigmaB0MapStr rs (p.substNumRaw x (.var v)) = (sigmaB0MapStr rs p).substNumRaw x (.var v)
  | .eq a b | .le a b | .lt a b => by
      dsimp only [SigmaB0Form.substNumRaw, sigmaB0MapStr]
      rw [numTermMapStr_substNum_var, numTermMapStr_substNum_var]
  | .mem t _ => by
      dsimp only [SigmaB0Form.substNumRaw, sigmaB0MapStr]
      rw [numTermMapStr_substNum_var]
  | .const _ => rfl
  | .neg p => by
      dsimp only [SigmaB0Form.substNumRaw, sigmaB0MapStr]
      rw [sigmaB0MapStr_substNumRaw_var rs x v p]
  | .and p q | .or p q => by
      dsimp only [SigmaB0Form.substNumRaw, sigmaB0MapStr]
      rw [sigmaB0MapStr_substNumRaw_var rs x v p, sigmaB0MapStr_substNumRaw_var rs x v q]
  | .bAll y b p | .bEx y b p => by
      dsimp only [SigmaB0Form.substNumRaw, sigmaB0MapStr]
      split
      · rw [numTermMapStr_substNum_var]
      · rw [numTermMapStr_substNum_var, sigmaB0MapStr_substNumRaw_var rs x v p]

private theorem sigmaB0MapStr_substNum_var (rs : Nat → Nat) (x v : Nat) (p : SigmaB0Form) :
    sigmaB0MapStr rs (p.substNum x (.var v)) = (sigmaB0MapStr rs p).substNum x (.var v) := by
  dsimp only [SigmaB0Form.substNum]
  rw [sigmaB0MapStr_substNumRaw_var, (sigmaB0MapStr_freshen rs id p (max p.maxVar (NumTerm.var v).maxVar + 1)).2,
    sigmaB0MapStr_maxVar]

/-- Strict monotonicity of bound numeric variables across an `SOFormula`. -/
def SOFormula.strictMonotoneBounds : SOFormula → Prop
  | .s0 _ => True
  | .neg φ => φ.strictMonotoneBounds
  | .and a b | .or a b | .imp a b => a.strictMonotoneBounds ∧ b.strictMonotoneBounds
  | .bAll y _ ψ | .bEx y _ ψ => (∀ w ≤ y, ψ.hasBoundNumVar w = false) ∧ ψ.strictMonotoneBounds
  | .exStr _ _ ψ | .allStr _ _ ψ => ψ.strictMonotoneBounds

private theorem soStrictMonotone_freshen (renN renS : Nat → Nat) :
    ∀ (φ : SOFormula) (nextN nextS : Nat),
      (φ.freshen renN renS nextN nextS).1.strictMonotoneBounds
  | .s0 _, _, _ => trivial
  | .neg φ, nextN, nextS => soStrictMonotone_freshen renN renS φ nextN nextS
  | .and a b, nextN, nextS | .or a b, nextN, nextS | .imp a b, nextN, nextS =>
      ⟨soStrictMonotone_freshen renN renS a nextN nextS,
       soStrictMonotone_freshen renN renS b _ _⟩
  | .bAll x _ ψ, nextN, nextS | .bEx x _ ψ, nextN, nextS =>
      ⟨fun w hw => soHasBoundNumVar_freshen_lt w ψ (updateEnv renN x nextN) renS (nextN + 1) nextS (by omega),
       soStrictMonotone_freshen (updateEnv renN x nextN) renS ψ (nextN + 1) nextS⟩
  | .exStr X _ ψ, nextN, nextS | .allStr X _ ψ, nextN, nextS =>
      soStrictMonotone_freshen renN (updateEnv renS X nextS) ψ nextN (nextS + 1)

private theorem soStrictMonotone_substNumRaw (x : Nat) (s : NumTerm) (φ : SOFormula)
    (h : φ.strictMonotoneBounds) : (φ.substNumRaw x s).strictMonotoneBounds := by
  induction φ with
  | s0 _ => trivial
  | neg _ ih => exact ih h
  | and _ _ iha ihb | or _ _ iha ihb | imp _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | bAll _ _ _ ih | bEx _ _ _ ih =>
      dsimp only [SOFormula.substNumRaw]
      split
      · exact h
      · exact ⟨fun w hw => by rw [soHasBoundNumVar_substNumRaw]; exact h.1 w hw, ih h.2⟩
  | exStr _ _ _ ih | allStr _ _ _ ih => exact ih h

private theorem soStrictMonotone_substNum_var (x v : Nat) (φ : SOFormula)
    (h : φ.strictMonotoneBounds) : (φ.substNum x (.var v)).strictMonotoneBounds := by
  induction φ with
  | s0 _ => trivial
  | neg _ ih => exact ih h
  | and _ _ iha ihb | or _ _ iha ihb | imp _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | bAll z _ ψ ih | bEx z _ ψ ih =>
      dsimp only [SOFormula.substNum]
      by_cases hxz : z = x
      · subst hxz; simp only [↓reduceIte]; exact h
      · simp only [hxz, ↓reduceIte]
        split
        · exact ⟨fun w hw => by
              rw [soHasBoundNumVar_substNumRaw]
              exact soHasBoundNumVar_freshen_lt w ψ _ id _ _ (by omega),
            soStrictMonotone_substNumRaw x (.var v) _ (soStrictMonotone_freshen _ id ψ _ _)⟩
        · exact ⟨fun w hw => soHasBoundNumVar_substNum_gt z x v ψ h.1 w hw, ih h.2⟩
  | exStr X _ _ ih | allStr X _ _ ih =>
      have hs : NumTerm.hasStrVar X (.var v) = false := rfl
      simp only [SOFormula.substNum, hs, Bool.false_eq_true, ↓reduceIte]
      exact ih h

/-- String-skeleton and `maxStrVar` agreement ignoring numeric binder names. -/
def SameStrSkeleton : SOFormula → SOFormula → Prop
  | .s0 p₁, .s0 p₂ =>
      ∀ rs : Nat → Nat, sigmaB0MaxStrVar (sigmaB0MapStr rs p₁) =
        sigmaB0MaxStrVar (sigmaB0MapStr rs p₂)
  | .neg a₁, .neg a₂ => SameStrSkeleton a₁ a₂
  | .and a₁ b₁, .and a₂ b₂ | .or a₁ b₁, .or a₂ b₂ | .imp a₁ b₁, .imp a₂ b₂ =>
      SameStrSkeleton a₁ a₂ ∧ SameStrSkeleton b₁ b₂
  | .bAll _ b₁ ψ₁, .bAll _ b₂ ψ₂ | .bEx _ b₁ ψ₁, .bEx _ b₂ ψ₂ =>
      (∀ rs : Nat → Nat, numTermMaxStrVar (numTermMapStr rs b₁) =
        numTermMaxStrVar (numTermMapStr rs b₂)) ∧
      SameStrSkeleton ψ₁ ψ₂
  | .exStr X₁ t₁ ψ₁, .exStr X₂ t₂ ψ₂ | .allStr X₁ t₁ ψ₁, .allStr X₂ t₂ ψ₂ =>
      X₁ = X₂ ∧
      (∀ rs : Nat → Nat, numTermMaxStrVar (numTermMapStr rs t₁) =
        numTermMaxStrVar (numTermMapStr rs t₂)) ∧
      SameStrSkeleton ψ₁ ψ₂
  | _, _ => False

private theorem sameStrSkeleton_maxStrVar (φ₁ φ₂ : SOFormula) (h : SameStrSkeleton φ₁ φ₂) :
    φ₁.maxStrVar = φ₂.maxStrVar := by
  induction φ₁ generalizing φ₂ with
  | s0 _ => cases φ₂ with
    | s0 _ => exact by simpa [SOFormula.maxStrVar, sigmaB0MapStr_id] using h id
    | _ => exact False.elim h
  | neg _ ih => cases φ₂ with | neg ψ₂ => exact ih ψ₂ h | _ => exact False.elim h
  | and _ _ iha ihb => cases φ₂ with | and _ _ => exact congrArg₂ max (iha _ h.1) (ihb _ h.2) | _ => exact False.elim h
  | or _ _ iha ihb => cases φ₂ with | or _ _ => exact congrArg₂ max (iha _ h.1) (ihb _ h.2) | _ => exact False.elim h
  | imp _ _ iha ihb => cases φ₂ with | imp _ _ => exact congrArg₂ max (iha _ h.1) (ihb _ h.2) | _ => exact False.elim h
  | bAll _ b₁ _ ih =>
      cases φ₂ with
      | bAll _ b₂ _ =>
          exact congrArg₂ max (by simpa [numTermMapStr_id] using h.1 id) (ih _ h.2)
      | _ => exact False.elim h
  | bEx _ b₁ _ ih =>
      cases φ₂ with
      | bEx _ b₂ _ =>
          exact congrArg₂ max (by simpa [numTermMapStr_id] using h.1 id) (ih _ h.2)
      | _ => exact False.elim h
  | exStr _ t₁ _ ih =>
      cases φ₂ with
      | exStr _ t₂ _ =>
          exact congrArg₂ max h.1 (congrArg₂ max (by simpa [numTermMapStr_id] using h.2.1 id) (ih _ h.2.2))
      | _ => exact False.elim h
  | allStr _ t₁ _ ih =>
      cases φ₂ with
      | allStr _ t₂ _ =>
          exact congrArg₂ max h.1 (congrArg₂ max (by simpa [numTermMapStr_id] using h.2.1 id) (ih _ h.2.2))
      | _ => exact False.elim h

private theorem sameStrSkeleton_freshen_lockstep {φ₁ φ₂ : SOFormula}
    (renN₁ renN₂ renS : Nat → Nat) (nextN₁ nextN₂ nextS : Nat) (h : SameStrSkeleton φ₁ φ₂) :
    (φ₁.freshen renN₁ renS nextN₁ nextS).2.2 = (φ₂.freshen renN₂ renS nextN₂ nextS).2.2 ∧
    SameStrSkeleton (φ₁.freshen renN₁ renS nextN₁ nextS).1
      (φ₂.freshen renN₂ renS nextN₂ nextS).1 := by
  induction φ₁ generalizing φ₂ renN₁ renN₂ renS nextN₁ nextN₂ nextS with
  | s0 _ =>
      cases φ₂ with
      | s0 _ =>
          dsimp only [SOFormula.freshen, SameStrSkeleton]
          refine ⟨rfl, fun rs => ?_⟩
          rw [(sigmaB0MapStr_freshen rs renN₁ (sigmaB0MapStr renS _) nextN₁).2,
            (sigmaB0MapStr_freshen rs renN₂ (sigmaB0MapStr renS _) nextN₂).2,
            sigmaB0MaxStrVar_freshen, sigmaB0MaxStrVar_freshen, sigmaB0MapStr_comp, sigmaB0MapStr_comp]
          exact h (rs ∘ renS)
      | _ => exact False.elim h
  | neg _ ih => cases φ₂ with | neg _ => exact ih renN₁ renN₂ renS nextN₁ nextN₂ nextS h | _ => exact False.elim h
  | and a₁ _ iha ihb | or a₁ _ iha ihb | imp a₁ _ iha ihb =>
      cases φ₂ <;> first | exact False.elim h | (
        rename_i a₂ _
        dsimp only [SOFormula.freshen, SameStrSkeleton]
        have ha := iha renN₁ renN₂ renS nextN₁ nextN₂ nextS h.1
        have hb := ihb renN₁ renN₂ renS (a₁.freshen renN₁ renS nextN₁ nextS).2.1
          (a₂.freshen renN₂ renS nextN₂ nextS).2.1 (a₁.freshen renN₁ renS nextN₁ nextS).2.2 h.2
        rw [ha.1] at hb ⊢; exact ⟨hb.1, ⟨ha.2, hb.2⟩⟩)
  | bAll x₁ _ _ ih | bEx x₁ _ _ ih =>
      cases φ₂ <;> first | exact False.elim h | (
        rename_i x₂ _ _
        dsimp only [SOFormula.freshen, SameStrSkeleton]
        have hψ := ih (updateEnv renN₁ x₁ nextN₁) (updateEnv renN₂ x₂ nextN₂)
          renS (nextN₁ + 1) (nextN₂ + 1) nextS h.2
        refine ⟨hψ.1, fun rs => ?_, hψ.2⟩
        rw [numTermMapStr_mapVar_comm, numTermMapStr_mapVar_comm, numTermMaxStrVar_mapVar,
          numTermMaxStrVar_mapVar, numTermMapStr_comp, numTermMapStr_comp]
        exact h.1 (rs ∘ renS))
  | exStr X₁ _ _ ih | allStr X₁ _ _ ih =>
      cases φ₂ <;> first | exact False.elim h | (
        dsimp only [SOFormula.freshen, SameStrSkeleton]
        have hX : X₁ = _ := h.1; subst hX
        have hψ := ih renN₁ renN₂ (updateEnv renS X₁ nextS) nextN₁ nextN₂ (nextS + 1) h.2.2
        refine ⟨hψ.1, rfl, fun rs => ?_, hψ.2⟩
        rw [numTermMapStr_mapVar_comm, numTermMapStr_mapVar_comm, numTermMaxStrVar_mapVar,
          numTermMaxStrVar_mapVar, numTermMapStr_comp, numTermMapStr_comp]
        exact h.2.1 (rs ∘ renS))

private theorem sameStrSkeleton_substNumRaw_var (x₁ x₂ v₁ v₂ : Nat) {φ₁ φ₂ : SOFormula}
    (h : SameStrSkeleton φ₁ φ₂) (hx1 : φ₁.hasBoundNumVar x₁ = false) (hx2 : φ₂.hasBoundNumVar x₂ = false) :
    SameStrSkeleton (φ₁.substNumRaw x₁ (.var v₁)) (φ₂.substNumRaw x₂ (.var v₂)) := by
  induction φ₁ generalizing φ₂ with
  | s0 _ =>
      cases φ₂ with
      | s0 _ =>
          intro rs
          rw [sigmaB0MapStr_substNum_var, sigmaB0MapStr_substNum_var,
            sigmaB0MaxStrVar_substNum_var, sigmaB0MaxStrVar_substNum_var]
          exact h rs
      | _ => exact False.elim h
  | neg _ ih => cases φ₂ with | neg _ => exact ih h hx1 hx2 | _ => exact False.elim h
  | and _ _ iha ihb | or _ _ iha ihb | imp _ _ iha ihb =>
      cases φ₂ <;> first | exact False.elim h | (
        simp only [SOFormula.hasBoundNumVar, Bool.or_eq_false_iff] at hx1 hx2
        exact ⟨iha h.1 hx1.1 hx2.1, ihb h.2 hx1.2 hx2.2⟩)
  | bAll _ _ _ ih | bEx _ _ _ ih =>
      cases φ₂ <;> first | exact False.elim h | (
        simp only [SOFormula.hasBoundNumVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hx1 hx2
        dsimp only [SOFormula.substNumRaw]; simp only [hx1.1, hx2.1, ↓reduceIte, SameStrSkeleton]
        refine ⟨fun rs => ?_, ih h.2 hx1.2 hx2.2⟩
        rw [numTermMapStr_substNum_var, numTermMapStr_substNum_var,
          numTermMaxStrVar_substNum_var, numTermMaxStrVar_substNum_var]
        exact h.1 rs)
  | exStr _ _ _ ih | allStr _ _ _ ih =>
      cases φ₂ <;> first | exact False.elim h | (
        dsimp only [SOFormula.substNumRaw, SameStrSkeleton]
        refine ⟨h.1, fun rs => ?_, ih h.2.2 hx1 hx2⟩
        rw [numTermMapStr_substNum_var, numTermMapStr_substNum_var,
          numTermMaxStrVar_substNum_var, numTermMaxStrVar_substNum_var]
        exact h.2.1 rs)

private theorem sameStrSkeleton_noCollide_bin {B x₁ x₂ v₁ v₂ : Nat} {a₁ b₁ a₂ b₂ : SOFormula}
    (iha : SameStrSkeleton a₁ a₂ → a₁.hasBoundNumVar x₁ = false → a₂.hasBoundNumVar x₂ = false →
      (∀ w < B, a₁.hasBoundNumVar w = false) → (∀ w < B, a₂.hasBoundNumVar w = false) →
      ((a₁.maxNumVar < v₁ ∧ a₂.maxNumVar < v₂) ∨
        ((∀ w ≤ v₁, a₁.hasBoundNumVar w = false) ∧ (∀ w ≤ v₂, a₂.hasBoundNumVar w = false))) →
      SameStrSkeleton (a₁.substNum x₁ (.var v₁)) (a₂.substNum x₂ (.var v₂)))
    (ihb : SameStrSkeleton b₁ b₂ → b₁.hasBoundNumVar x₁ = false → b₂.hasBoundNumVar x₂ = false →
      (∀ w < B, b₁.hasBoundNumVar w = false) → (∀ w < B, b₂.hasBoundNumVar w = false) →
      ((b₁.maxNumVar < v₁ ∧ b₂.maxNumVar < v₂) ∨
        ((∀ w ≤ v₁, b₁.hasBoundNumVar w = false) ∧ (∀ w ≤ v₂, b₂.hasBoundNumVar w = false))) →
      SameStrSkeleton (b₁.substNum x₁ (.var v₁)) (b₂.substNum x₂ (.var v₂)))
    (h : SameStrSkeleton a₁ a₂ ∧ SameStrSkeleton b₁ b₂)
    (hx1 : (a₁.hasBoundNumVar x₁ || b₁.hasBoundNumVar x₁) = false)
    (hx2 : (a₂.hasBoundNumVar x₂ || b₂.hasBoundNumVar x₂) = false)
    (hb1 : ∀ w < B, (a₁.hasBoundNumVar w || b₁.hasBoundNumVar w) = false)
    (hb2 : ∀ w < B, (a₂.hasBoundNumVar w || b₂.hasBoundNumVar w) = false)
    (hmode : (max a₁.maxNumVar b₁.maxNumVar < v₁ ∧ max a₂.maxNumVar b₂.maxNumVar < v₂) ∨
      ((∀ w ≤ v₁, (a₁.hasBoundNumVar w || b₁.hasBoundNumVar w) = false) ∧
       (∀ w ≤ v₂, (a₂.hasBoundNumVar w || b₂.hasBoundNumVar w) = false))) :
    SameStrSkeleton (a₁.substNum x₁ (.var v₁)) (a₂.substNum x₂ (.var v₂)) ∧
    SameStrSkeleton (b₁.substNum x₁ (.var v₁)) (b₂.substNum x₂ (.var v₂)) := by
  simp only [Bool.or_eq_false_iff] at hx1 hx2
  exact ⟨iha h.1 hx1.1 hx2.1 (fun w hw => (Bool.or_eq_false_iff.mp (hb1 w hw)).1)
      (fun w hw => (Bool.or_eq_false_iff.mp (hb2 w hw)).1)
      (hmode.imp (fun hm => ⟨by omega, by omega⟩)
        (fun hm => ⟨fun w hw => (Bool.or_eq_false_iff.mp (hm.1 w hw)).1,
          fun w hw => (Bool.or_eq_false_iff.mp (hm.2 w hw)).1⟩)),
    ihb h.2 hx1.2 hx2.2 (fun w hw => (Bool.or_eq_false_iff.mp (hb1 w hw)).2)
      (fun w hw => (Bool.or_eq_false_iff.mp (hb2 w hw)).2)
      (hmode.imp (fun hm => ⟨by omega, by omega⟩)
        (fun hm => ⟨fun w hw => (Bool.or_eq_false_iff.mp (hm.1 w hw)).2,
          fun w hw => (Bool.or_eq_false_iff.mp (hm.2 w hw)).2⟩))⟩

private theorem sameStrSkeleton_substNum_var_noCollide (B x₁ x₂ v₁ v₂ : Nat) {φ₁ φ₂ : SOFormula}
    (h : SameStrSkeleton φ₁ φ₂)
    (hx1 : φ₁.hasBoundNumVar x₁ = false) (hx2 : φ₂.hasBoundNumVar x₂ = false)
    (hb1 : ∀ w < B, φ₁.hasBoundNumVar w = false) (hb2 : ∀ w < B, φ₂.hasBoundNumVar w = false)
    (hmode : (φ₁.maxNumVar < v₁ ∧ φ₂.maxNumVar < v₂) ∨
      ((∀ w ≤ v₁, φ₁.hasBoundNumVar w = false) ∧ (∀ w ≤ v₂, φ₂.hasBoundNumVar w = false))) :
    SameStrSkeleton (φ₁.substNum x₁ (.var v₁)) (φ₂.substNum x₂ (.var v₂)) := by
  induction φ₁ generalizing φ₂ with
  | s0 _ =>
      cases φ₂ with
      | s0 _ =>
          intro rs
          rw [sigmaB0MapStr_substNum_var, sigmaB0MapStr_substNum_var,
            sigmaB0MaxStrVar_substNum_var, sigmaB0MaxStrVar_substNum_var]
          exact h rs
      | _ => exact False.elim h
  | neg _ ih => cases φ₂ with | neg _ => exact ih h hx1 hx2 hb1 hb2 hmode | _ => exact False.elim h
  | and _ _ iha ihb | or _ _ iha ihb | imp _ _ iha ihb =>
      cases φ₂ <;> first | exact False.elim h |
        exact sameStrSkeleton_noCollide_bin iha ihb h hx1 hx2 hb1 hb2 hmode
  | bAll y₁ b₁ ψ₁ ih | bEx y₁ b₁ ψ₁ ih =>
      cases φ₂ <;> first | exact False.elim h | (
        rename_i y₂ b₂ ψ₂
        simp only [SOFormula.hasBoundNumVar, Bool.or_eq_false_iff,
          decide_eq_false_iff_not] at hx1 hx2
        dsimp only [SOFormula.substNum]; simp only [hx1.1, hx2.1, ↓reduceIte]
        have hb_fn : ∀ rs, numTermMaxStrVar (numTermMapStr rs (b₁.substNum x₁ (.var v₁))) =
            numTermMaxStrVar (numTermMapStr rs (b₂.substNum x₂ (.var v₂))) := fun rs => by
          rw [numTermMapStr_substNum_var, numTermMapStr_substNum_var,
            numTermMaxStrVar_substNum_var, numTermMaxStrVar_substNum_var]
          exact h.1 rs
        rcases hmode with ⟨hm1, hm2⟩ | ⟨hgt1, hgt2⟩
        · dsimp only [SOFormula.maxNumVar, NumTerm.maxVar] at hm1 hm2
          have hy1 : y₁ ≤ (NumTerm.var v₁).maxVar := by dsimp only [NumTerm.maxVar]; omega
          have hy2 : y₂ ≤ (NumTerm.var v₂).maxVar := by dsimp only [NumTerm.maxVar]; omega
          simp only [hy1, hy2, ↓reduceIte, numTermMaxStrVar, Nat.max_zero, SameStrSkeleton]
          have hf := sameStrSkeleton_freshen_lockstep
            (updateEnv id y₁ (max ψ₁.maxNumVar (max x₁ (max y₁ (NumTerm.var v₁).maxVar)) + 1))
            (updateEnv id y₂ (max ψ₂.maxNumVar (max x₂ (max y₂ (NumTerm.var v₂).maxVar)) + 1))
            id (max ψ₁.maxNumVar (max x₁ (max y₁ (NumTerm.var v₁).maxVar)) + 1 + 1)
            (max ψ₂.maxNumVar (max x₂ (max y₂ (NumTerm.var v₂).maxVar)) + 1 + 1)
            (ψ₁.maxStrVar + 1) h.2
          rw [sameStrSkeleton_maxStrVar _ _ h.2] at hf ⊢
          exact ⟨hb_fn, sameStrSkeleton_substNumRaw_var x₁ x₂ v₁ v₂ hf.2
            (soHasBoundNumVar_freshen_lt x₁ ψ₁ _ id _ _ (by dsimp only [NumTerm.maxVar]; omega))
            (soHasBoundNumVar_freshen_lt x₂ ψ₂ _ id _ _ (by dsimp only [NumTerm.maxVar]; omega))⟩
        · have hy1 : ¬(y₁ ≤ (NumTerm.var v₁).maxVar) := fun hy => by
            have := hgt1 y₁ hy; simp [SOFormula.hasBoundNumVar] at this
          have hy2 : ¬(y₂ ≤ (NumTerm.var v₂).maxVar) := fun hy => by
            have := hgt2 y₂ hy; simp [SOFormula.hasBoundNumVar] at this
          simp only [hy1, hy2, ↓reduceIte, numTermMaxStrVar, Nat.max_zero, SameStrSkeleton]
          exact ⟨hb_fn, ih h.2 hx1.2 hx2.2
            (fun w hw => (Bool.or_eq_false_iff.mp (hb1 w hw)).2)
            (fun w hw => (Bool.or_eq_false_iff.mp (hb2 w hw)).2)
            (Or.inr ⟨fun w hw => (Bool.or_eq_false_iff.mp (hgt1 w hw)).2,
              fun w hw => (Bool.or_eq_false_iff.mp (hgt2 w hw)).2⟩)⟩)
  | exStr X₁ _ _ ih | allStr X₁ _ _ ih =>
      cases φ₂ <;> first | exact False.elim h | (
        rename_i X₂ _ _
        have hs1 : NumTerm.hasStrVar X₁ (.var v₁) = false := rfl
        have hs2 : NumTerm.hasStrVar X₂ (.var v₂) = false := rfl
        simp only [SOFormula.substNum, hs1, hs2, Bool.false_eq_true, ↓reduceIte, SameStrSkeleton]
        refine ⟨h.1, fun rs => ?_, ih h.2.2 hx1 hx2 hb1 hb2
          (hmode.imp (fun hm => ⟨by dsimp only [SOFormula.maxNumVar] at hm; omega,
            by dsimp only [SOFormula.maxNumVar] at hm; omega⟩) id)⟩
        rw [numTermMapStr_substNum_var, numTermMapStr_substNum_var,
          numTermMaxStrVar_substNum_var, numTermMaxStrVar_substNum_var]
        exact h.2.1 rs)

/-- Alpha-equivalence above numeric threshold `B`: either identical quantifier structure up to
    `maxStrVar`, or strictly monotone `≥ B` binders matching on string skeleton. -/
def SameNumShape (B : Nat) : SOFormula → SOFormula → Prop
  | .s0 p₁, .s0 p₂ =>
      ∀ rs : Nat → Nat, sigmaB0MaxStrVar (sigmaB0MapStr rs p₁) =
        sigmaB0MaxStrVar (sigmaB0MapStr rs p₂)
  | .neg a₁, .neg a₂ => SameNumShape B a₁ a₂
  | .and a₁ b₁, .and a₂ b₂ | .or a₁ b₁, .or a₂ b₂ | .imp a₁ b₁, .imp a₂ b₂ =>
      SameNumShape B a₁ a₂ ∧ SameNumShape B b₁ b₂
  | .bAll y₁ b₁ ψ₁, .bAll y₂ b₂ ψ₂ | .bEx y₁ b₁ ψ₁, .bEx y₂ b₂ ψ₂ =>
      (∀ rs : Nat → Nat, numTermMaxStrVar (numTermMapStr rs b₁) =
        numTermMaxStrVar (numTermMapStr rs b₂)) ∧
      ((y₁ = y₂ ∧ ψ₁ = ψ₂) ∨
        ((∀ w < B, (SOFormula.bAll y₁ b₁ ψ₁).hasBoundNumVar w = false) ∧
         (∀ w < B, (SOFormula.bAll y₂ b₂ ψ₂).hasBoundNumVar w = false) ∧
         (SOFormula.bAll y₁ b₁ ψ₁).strictMonotoneBounds ∧
         (SOFormula.bAll y₂ b₂ ψ₂).strictMonotoneBounds ∧
         SameStrSkeleton ψ₁ ψ₂))
  | .exStr X₁ t₁ ψ₁, .exStr X₂ t₂ ψ₂ | .allStr X₁ t₁ ψ₁, .allStr X₂ t₂ ψ₂ =>
      X₁ = X₂ ∧
      (∀ rs : Nat → Nat, numTermMaxStrVar (numTermMapStr rs t₁) =
        numTermMaxStrVar (numTermMapStr rs t₂)) ∧
      SameNumShape B ψ₁ ψ₂
  | _, _ => False

/-- Reflexivity of `SameNumShape` at any threshold `B`. -/
theorem sameNumShape_refl (B : Nat) : ∀ φ : SOFormula, SameNumShape B φ φ
  | .s0 _ => fun _ => rfl
  | .neg φ => sameNumShape_refl B φ
  | .and a b | .or a b | .imp a b => ⟨sameNumShape_refl B a, sameNumShape_refl B b⟩
  | .bAll _ _ _ | .bEx _ _ _ => ⟨fun _ => rfl, Or.inl ⟨rfl, rfl⟩⟩
  | .exStr _ _ ψ | .allStr _ _ ψ => ⟨rfl, fun _ => rfl, sameNumShape_refl B ψ⟩

/-- Monotonicity of `SameNumShape` under shrinking threshold `B' ≤ B`. -/
theorem sameNumShape_mono {B B' : Nat} (hB : B' ≤ B) {φ₁ φ₂ : SOFormula}
    (h : SameNumShape B φ₁ φ₂) : SameNumShape B' φ₁ φ₂ := by
  induction φ₁ generalizing φ₂ with
  | s0 _ => cases φ₂ with | s0 _ => exact h | _ => exact False.elim h
  | neg _ ih => cases φ₂ with | neg _ => exact ih h | _ => exact False.elim h
  | and _ _ iha ihb | or _ _ iha ihb | imp _ _ iha ihb =>
      cases φ₂ <;> first | exact False.elim h | exact ⟨iha h.1, ihb h.2⟩
  | bAll _ _ _ | bEx _ _ _ =>
      cases φ₂ <;> first | exact False.elim h |
        exact ⟨h.1, h.2.imp id (fun hr => ⟨fun w hw => hr.1 w (by omega),
          fun w hw => hr.2.1 w (by omega), hr.2.2⟩)⟩
  | exStr _ _ _ ih | allStr _ _ _ ih =>
      cases φ₂ <;> first | exact False.elim h | exact ⟨h.1, h.2.1, ih h.2.2⟩

private theorem sameNumShape_of_freshened {B : Nat} {φ₁ φ₂ : SOFormula}
    (hb1 : ∀ w < B, φ₁.hasBoundNumVar w = false) (hb2 : ∀ w < B, φ₂.hasBoundNumVar w = false)
    (sm1 : φ₁.strictMonotoneBounds) (sm2 : φ₂.strictMonotoneBounds)
    (hs : SameStrSkeleton φ₁ φ₂) : SameNumShape B φ₁ φ₂ := by
  induction φ₁ generalizing φ₂ with
  | s0 _ => cases φ₂ with | s0 _ => exact hs | _ => exact False.elim hs
  | neg _ ih => cases φ₂ with | neg _ => exact ih hb1 hb2 sm1 sm2 hs | _ => exact False.elim hs
  | and _ _ iha ihb | or _ _ iha ihb | imp _ _ iha ihb =>
      cases φ₂ <;> first | exact False.elim hs | exact ⟨
        iha (fun w hw => (Bool.or_eq_false_iff.mp (hb1 w hw)).1)
          (fun w hw => (Bool.or_eq_false_iff.mp (hb2 w hw)).1) sm1.1 sm2.1 hs.1,
        ihb (fun w hw => (Bool.or_eq_false_iff.mp (hb1 w hw)).2)
          (fun w hw => (Bool.or_eq_false_iff.mp (hb2 w hw)).2) sm1.2 sm2.2 hs.2⟩
  | bAll _ _ _ | bEx _ _ _ =>
      cases φ₂ <;> first | exact False.elim hs | exact ⟨hs.1, Or.inr ⟨hb1, hb2, sm1, sm2, hs.2⟩⟩
  | exStr _ _ _ ih | allStr _ _ _ ih =>
      cases φ₂ <;> first | exact False.elim hs | exact ⟨hs.1, hs.2.1, ih hb1 hb2 sm1 sm2 hs.2.2⟩

private theorem sameStrSkeleton_refl : ∀ φ : SOFormula, SameStrSkeleton φ φ
  | .s0 _ => fun _ => rfl
  | .neg φ => sameStrSkeleton_refl φ
  | .and a b | .or a b | .imp a b => ⟨sameStrSkeleton_refl a, sameStrSkeleton_refl b⟩
  | .bAll _ _ ψ | .bEx _ _ ψ => ⟨fun _ => rfl, sameStrSkeleton_refl ψ⟩
  | .exStr _ _ ψ | .allStr _ _ ψ => ⟨rfl, fun _ => rfl, sameStrSkeleton_refl ψ⟩

private theorem sameNumShape_substNum_same (B x v₁ v₂ : Nat) :
    ∀ (φ : SOFormula), B ≤ v₁ → B ≤ v₂ → φ.maxNumVar < v₁ → φ.maxNumVar < v₂ →
      SameNumShape B (φ.substNum x (.var v₁)) (φ.substNum x (.var v₂))
  | .s0 _, _, _, _, _ => by
      intro rs
      rw [sigmaB0MapStr_substNum_var, sigmaB0MapStr_substNum_var,
        sigmaB0MaxStrVar_substNum_var, sigmaB0MaxStrVar_substNum_var]
  | .neg φ, hv1, hv2, hm1, hm2 => sameNumShape_substNum_same B x v₁ v₂ φ hv1 hv2 hm1 hm2
  | .and a b, hv1, hv2, hm1, hm2 | .or a b, hv1, hv2, hm1, hm2 |
    .imp a b, hv1, hv2, hm1, hm2 => by
      dsimp only [SOFormula.maxNumVar] at hm1 hm2
      exact ⟨sameNumShape_substNum_same B x v₁ v₂ a hv1 hv2 (by omega) (by omega),
        sameNumShape_substNum_same B x v₁ v₂ b hv1 hv2 (by omega) (by omega)⟩
  | .bAll y b ψ, hv1, hv2, hm1, hm2 | .bEx y b ψ, hv1, hv2, hm1, hm2 => by
      dsimp only [SOFormula.maxNumVar] at hm1 hm2
      dsimp only [SOFormula.substNum]
      have hb_fn : ∀ rs, numTermMaxStrVar (numTermMapStr rs (b.substNum x (.var v₁))) =
          numTermMaxStrVar (numTermMapStr rs (b.substNum x (.var v₂))) := fun rs => by
        rw [numTermMapStr_substNum_var, numTermMapStr_substNum_var,
          numTermMaxStrVar_substNum_var, numTermMaxStrVar_substNum_var]
      by_cases hyx : y = x
      · simp only [hyx, ↓reduceIte, SameNumShape]
        exact ⟨hb_fn, Or.inl ⟨trivial, trivial⟩⟩
      · have hy1 : y ≤ (NumTerm.var v₁).maxVar := by dsimp only [NumTerm.maxVar]; omega
        have hy2 : y ≤ (NumTerm.var v₂).maxVar := by dsimp only [NumTerm.maxVar]; omega
        simp only [hyx, hy1, hy2, ↓reduceIte, numTermMaxStrVar, Nat.max_zero]
        have hf := sameStrSkeleton_freshen_lockstep
          (updateEnv id y (max ψ.maxNumVar (max x (max y (NumTerm.var v₁).maxVar)) + 1))
          (updateEnv id y (max ψ.maxNumVar (max x (max y (NumTerm.var v₂).maxVar)) + 1))
          id (max ψ.maxNumVar (max x (max y (NumTerm.var v₁).maxVar)) + 1 + 1)
          (max ψ.maxNumVar (max x (max y (NumTerm.var v₂).maxVar)) + 1 + 1)
          (ψ.maxStrVar + 1) (sameStrSkeleton_refl ψ)
        refine ⟨hb_fn, Or.inr ⟨?_, ?_, ?_, ?_, ?_⟩⟩
        · intro w hw
          dsimp only [SOFormula.hasBoundNumVar, NumTerm.maxVar] at hw ⊢
          rw [decide_eq_false (by omega), Bool.false_or, soHasBoundNumVar_substNumRaw]
          exact soHasBoundNumVar_freshen_lt w ψ _ id _ _ (by omega)
        · intro w hw
          dsimp only [SOFormula.hasBoundNumVar, NumTerm.maxVar] at hw ⊢
          rw [decide_eq_false (by omega), Bool.false_or, soHasBoundNumVar_substNumRaw]
          exact soHasBoundNumVar_freshen_lt w ψ _ id _ _ (by omega)
        · exact ⟨fun w hw => by
              rw [soHasBoundNumVar_substNumRaw]
              exact soHasBoundNumVar_freshen_lt w ψ _ id _ _ (by omega),
            soStrictMonotone_substNumRaw x (.var v₁) _ (soStrictMonotone_freshen _ id ψ _ _)⟩
        · exact ⟨fun w hw => by
              rw [soHasBoundNumVar_substNumRaw]
              exact soHasBoundNumVar_freshen_lt w ψ _ id _ _ (by omega),
            soStrictMonotone_substNumRaw x (.var v₂) _ (soStrictMonotone_freshen _ id ψ _ _)⟩
        · exact sameStrSkeleton_substNumRaw_var x x v₁ v₂ hf.2
            (soHasBoundNumVar_freshen_lt x ψ _ id _ _ (by dsimp only [NumTerm.maxVar]; omega))
            (soHasBoundNumVar_freshen_lt x ψ _ id _ _ (by dsimp only [NumTerm.maxVar]; omega))
  | .exStr X t ψ, hv1, hv2, hm1, hm2 | .allStr X t ψ, hv1, hv2, hm1, hm2 => by
      dsimp only [SOFormula.maxNumVar] at hm1 hm2
      have hs1 : NumTerm.hasStrVar X (.var v₁) = false := rfl
      have hs2 : NumTerm.hasStrVar X (.var v₂) = false := rfl
      simp only [SOFormula.substNum, hs1, hs2, Bool.false_eq_true, ↓reduceIte, SameNumShape]
      refine ⟨trivial, fun rs => by
        rw [numTermMapStr_substNum_var, numTermMapStr_substNum_var,
          numTermMaxStrVar_substNum_var, numTermMaxStrVar_substNum_var],
        sameNumShape_substNum_same B x v₁ v₂ ψ hv1 hv2 (by omega) (by omega)⟩

/-- Substituting fresh variables above `B` into quantifier bodies preserves `SameNumShape B`. -/
theorem sameNumShape_bQuant_substNum_var {B_outer B_rec x₁ x₂ v₁ v₂ : Nat}
    {b₁ b₂ : NumTerm} {ψ₁ ψ₂ : SOFormula} (isAll : Bool)
    (hB : B_rec ≤ B_outer)
    (h : SameNumShape B_outer
      (if isAll then .bAll x₁ b₁ ψ₁ else .bEx x₁ b₁ ψ₁)
      (if isAll then .bAll x₂ b₂ ψ₂ else .bEx x₂ b₂ ψ₂))
    (hBv1 : B_rec ≤ v₁) (hBv2 : B_rec ≤ v₂)
    (hmode : (v₁ = v₂ ∧ v₁ < B_outer) ∨ (ψ₁.maxNumVar < v₁ ∧ ψ₂.maxNumVar < v₂)) :
    SameNumShape B_rec (ψ₁.substNum x₁ (.var v₁)) (ψ₂.substNum x₂ (.var v₂)) := by
  have hshape : (∀ rs, numTermMaxStrVar (numTermMapStr rs b₁) =
        numTermMaxStrVar (numTermMapStr rs b₂)) ∧
      ((x₁ = x₂ ∧ ψ₁ = ψ₂) ∨
        ((∀ w < B_outer, (SOFormula.bAll x₁ b₁ ψ₁).hasBoundNumVar w = false) ∧
         (∀ w < B_outer, (SOFormula.bAll x₂ b₂ ψ₂).hasBoundNumVar w = false) ∧
         (SOFormula.bAll x₁ b₁ ψ₁).strictMonotoneBounds ∧
         (SOFormula.bAll x₂ b₂ ψ₂).strictMonotoneBounds ∧
         SameStrSkeleton ψ₁ ψ₂)) := by
    cases isAll <;> simpa [SameNumShape] using h
  rcases hshape.2 with ⟨rfl, rfl⟩ | ⟨hb1, hb2, sm1, sm2, hs⟩
  · rcases hmode with ⟨rfl, _⟩ | ⟨hm1, hm2⟩
    · exact sameNumShape_refl B_rec _
    · exact sameNumShape_substNum_same B_rec x₁ v₁ v₂ ψ₁ hBv1 hBv2 hm1 hm2
  · have hx1_gt : B_outer ≤ x₁ := by
      by_contra hlt
      have := hb1 x₁ (Nat.not_le.mp hlt)
      simp [SOFormula.hasBoundNumVar] at this
    have hx2_gt : B_outer ≤ x₂ := by
      by_contra hlt
      have := hb2 x₂ (Nat.not_le.mp hlt)
      simp [SOFormula.hasBoundNumVar] at this
    have hb1' : ∀ w < B_rec, ψ₁.hasBoundNumVar w = false := fun w hw =>
      (Bool.or_eq_false_iff.mp (hb1 w (by omega))).2
    have hb2' : ∀ w < B_rec, ψ₂.hasBoundNumVar w = false := fun w hw =>
      (Bool.or_eq_false_iff.mp (hb2 w (by omega))).2
    have hno1 : ∀ w ≤ x₁, ψ₁.hasBoundNumVar w = false := sm1.1
    have hno2 : ∀ w ≤ x₂, ψ₂.hasBoundNumVar w = false := sm2.1
    have hsm1' : (ψ₁.substNum x₁ (.var v₁)).strictMonotoneBounds :=
      soStrictMonotone_substNum_var x₁ v₁ ψ₁ sm1.2
    have hsm2' : (ψ₂.substNum x₂ (.var v₂)).strictMonotoneBounds :=
      soStrictMonotone_substNum_var x₂ v₂ ψ₂ sm2.2
    have hb1_sub : ∀ w < B_rec, (ψ₁.substNum x₁ (.var v₁)).hasBoundNumVar w = false :=
      fun w hw => soHasBoundNumVar_substNum_gt x₁ x₁ v₁ ψ₁ hno1 w (by omega)
    have hb2_sub : ∀ w < B_rec, (ψ₂.substNum x₂ (.var v₂)).hasBoundNumVar w = false :=
      fun w hw => soHasBoundNumVar_substNum_gt x₂ x₂ v₂ ψ₂ hno2 w (by omega)
    have hskel_mode : (ψ₁.maxNumVar < v₁ ∧ ψ₂.maxNumVar < v₂) ∨
        ((∀ w ≤ v₁, ψ₁.hasBoundNumVar w = false) ∧ (∀ w ≤ v₂, ψ₂.hasBoundNumVar w = false)) := by
      rcases hmode with ⟨rfl, hvlt⟩ | hm
      · exact Or.inr ⟨fun w hw => hno1 w (by omega), fun w hw => hno2 w (by omega)⟩
      · exact Or.inl hm
    exact sameNumShape_of_freshened hb1_sub hb2_sub hsm1' hsm2'
      (sameStrSkeleton_substNum_var_noCollide B_rec x₁ x₂ v₁ v₂ hs
        (hno1 x₁ le_rfl) (hno2 x₂ le_rfl) hb1' hb2' hskel_mode)


/-- Watermark monotonicity for `adaptH0VarsCore`: output numeric and string watermarks
    never decrease below `symN` and `freshS`. -/
theorem adaptH0VarsCore_snd_ge :
    ∀ (φ₁ φ₂ : SOFormula) (renN renS : Nat → Nat) (freshN symN freshS : Nat) (h : HVal0),
      symN ≤ (adaptH0VarsCore φ₁ φ₂ renN renS freshN symN freshS h).2.1 ∧
      freshS ≤ (adaptH0VarsCore φ₁ φ₂ renN renS freshN symN freshS h).2.2
  | φ₁, φ₂, renN, renS, freshN, symN, freshS, h => by
      rw [adaptH0VarsCore.eq_def]
      split
      · exact ⟨le_rfl, le_rfl⟩
      · cases h with
        | unit => exact ⟨le_rfl, le_rfl⟩
        | ite c a b =>
            dsimp only
            have hc := symBool0_mapVars_snd_ge c renN renS symN freshS
            have ha := adaptH0VarsCore_snd_ge φ₁ φ₂ renN renS freshN
              (c.mapVars renN renS symN freshS).2.1 (c.mapVars renN renS symN freshS).2.2 a
            have hb := adaptH0VarsCore_snd_ge φ₁ φ₂ renN renS (freshN + a.numBinders)
              (adaptH0VarsCore φ₁ φ₂ renN renS freshN
                (c.mapVars renN renS symN freshS).2.1 (c.mapVars renN renS symN freshS).2.2 a).2.1
              (adaptH0VarsCore φ₁ φ₂ renN renS freshN
                (c.mapVars renN renS symN freshS).2.1 (c.mapVars renN renS symN freshS).2.2 a).2.2 b
            omega
        | letNum x n body =>
            dsimp only
            have hn := symNum0_mapVars_snd_ge n renN renS symN freshS
            have hb := adaptH0VarsCore_snd_ge φ₁ φ₂ (updateEnv renN x (freshN + body.numBinders))
              renS freshN (n.mapVars renN renS symN freshS).2.1 (n.mapVars renN renS symN freshS).2.2 body
            omega
        | letMin x t cond body =>
            dsimp only
            have hc := symBool0_mapVars_snd_ge cond (updateEnv renN x (freshN + body.numBinders))
              renS symN freshS
            have hb := adaptH0VarsCore_snd_ge φ₁ φ₂ (updateEnv renN x (freshN + body.numBinders))
              renS freshN (cond.mapVars (updateEnv renN x (freshN + body.numBinders)) renS symN freshS).2.1
              (cond.mapVars (updateEnv renN x (freshN + body.numBinders)) renS symN freshS).2.2 body
            omega
        | letStr Z g body =>
            dsimp only
            have hg := symStr0_mapVars_snd_ge g renN renS symN freshS
            have hb := adaptH0VarsCore_snd_ge φ₁ φ₂ renN
              (updateEnv renS Z (g.mapVars renN renS symN freshS).2.2) freshN
              (g.mapVars renN renS symN freshS).2.1 ((g.mapVars renN renS symN freshS).2.2 + 1) body
            omega
        | pair ha hb =>
            cases φ₁ <;> cases φ₂ <;> first | exact ⟨le_rfl, le_rfl⟩ | skip
            · dsimp only; exact adaptH0VarsCore_snd_ge _ _ renN renS freshN symN freshS (HVal0.pair ha hb)
            all_goals dsimp only; exact ⟨
              Nat.le_trans (adaptH0VarsCore_snd_ge _ _ _ _ _ _ _ ha).1 (adaptH0VarsCore_snd_ge _ _ _ _ _ _ _ hb).1,
              Nat.le_trans (adaptH0VarsCore_snd_ge _ _ _ _ _ _ _ ha).2 (adaptH0VarsCore_snd_ge _ _ _ _ _ _ _ hb).2⟩
        | num n r =>
            cases φ₁ <;> cases φ₂ <;> first | exact ⟨le_rfl, le_rfl⟩ | skip
            · dsimp only; exact adaptH0VarsCore_snd_ge _ _ renN renS freshN symN freshS (HVal0.num n r)
            all_goals dsimp only; exact ⟨
              Nat.le_trans (symNum0_mapVars_snd_ge n renN renS symN freshS).1
                (adaptH0VarsCore_snd_ge _ _ _ _ _ _ _ r).1,
              Nat.le_trans (symNum0_mapVars_snd_ge n renN renS symN freshS).2
                (adaptH0VarsCore_snd_ge _ _ _ _ _ _ _ r).2⟩
        | str g r =>
            cases φ₁ <;> cases φ₂ <;> first | exact ⟨le_rfl, le_rfl⟩ | skip
            · dsimp only; exact adaptH0VarsCore_snd_ge _ _ renN renS freshN symN freshS (HVal0.str g r)
            all_goals dsimp only; exact ⟨
              Nat.le_trans (symStr0_mapVars_snd_ge g renN renS symN (freshS + 1)).1
                (adaptH0VarsCore_snd_ge _ _ _ _ _ _ _ r).1,
              Nat.le_trans (Nat.le_succ _) (Nat.le_trans (symStr0_mapVars_snd_ge g renN renS symN (freshS + 1)).2
                (adaptH0VarsCore_snd_ge _ _ _ _ _ _ _ r).2)⟩
        | lamBAll z body =>
            cases φ₁ <;> cases φ₂ <;> first | exact ⟨le_rfl, le_rfl⟩ | skip
            · dsimp only; exact adaptH0VarsCore_snd_ge _ _ renN renS freshN symN freshS (HVal0.lamBAll z body)
            all_goals (
              dsimp only
              exact adaptH0VarsCore_snd_ge _ _ (updateEnv renN z (freshN + body.numBinders))
                renS freshN symN freshS body)
termination_by φ₁ _ _ _ _ _ _ h => (φ₁.astDepth, sizeOf h)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; decreasing_tactic)
    | (apply Prod.Lex.left; simp_all [SOFormula.astDepth, astDepth_substNum']; try omega)

private theorem mono_add_left (f a b : Nat) :
    (if a = 0 then 0 else f + a) ≤ (if a + b = 0 then 0 else f + (a + b)) := by
  by_cases ha0 : a = 0
  · simp [ha0]
  · by_cases hb0 : b = 0 <;> simp [ha0, hb0]

private theorem mono_add_right (f a b : Nat) :
    (if b = 0 then 0 else f + a + b) ≤ (if a + b = 0 then 0 else f + (a + b)) := by
  by_cases hb0 : b = 0
  · simp [hb0]
  · by_cases ha0 : a = 0 <;> (simp [ha0, hb0]; try omega)

private theorem mono_succ (f b : Nat) :
    (if b = 0 then 0 else f + b) ≤ (if b + 1 = 0 then 0 else f + (b + 1)) := by
  by_cases hb0 : b = 0 <;> simp [hb0, Nat.add_eq_zero_iff]

/-- Numeric binder bound for `HVal0`: `0` if no `letNum`/`letMin`/`lamBAll` binders exist, else
    `1 + max` binder. -/
def HVal0.binderBound : HVal0 → Nat
  | .unit => 0
  | .pair a b | .ite _ a b => max a.binderBound b.binderBound
  | .num _ r | .str _ r => r.binderBound
  | .letNum x _ body | .letMin x _ _ body | .lamBAll x body => max (x + 1) body.binderBound
  | .letStr _ _ body => body.binderBound

/-- Every `hasBinderNumVar` variable of `h` lies strictly below `h.binderBound`. -/
theorem hVal0_hasBinderNumVar_lt_binderBound {u : Nat} :
    ∀ {h : HVal0}, h.hasBinderNumVar u = true → u < h.binderBound
  | .pair a b, h => by
      simp only [HVal0.hasBinderNumVar, Bool.or_eq_true] at h
      rcases h with ha | hb
      · exact Nat.lt_of_lt_of_le (hVal0_hasBinderNumVar_lt_binderBound ha) (Nat.le_max_left _ _)
      · exact Nat.lt_of_lt_of_le (hVal0_hasBinderNumVar_lt_binderBound hb) (Nat.le_max_right _ _)
  | .ite _ a b, h => by
      simp only [HVal0.hasBinderNumVar, Bool.or_eq_true] at h
      rcases h with ha | hb
      · exact Nat.lt_of_lt_of_le (hVal0_hasBinderNumVar_lt_binderBound ha) (Nat.le_max_left _ _)
      · exact Nat.lt_of_lt_of_le (hVal0_hasBinderNumVar_lt_binderBound hb) (Nat.le_max_right _ _)
  | .num _ r, h | .str _ r, h => hVal0_hasBinderNumVar_lt_binderBound (h := r) h
  | .letNum x _ body, h | .letMin x _ _ body, h | .lamBAll x body, h => by
      simp only [HVal0.hasBinderNumVar, Bool.or_eq_true, decide_eq_true_eq] at h
      dsimp only [HVal0.binderBound]
      rcases h with rfl | hb
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
      · exact Nat.lt_of_lt_of_le (hVal0_hasBinderNumVar_lt_binderBound hb) (Nat.le_max_right _ _)
  | .letStr _ _ body, h => hVal0_hasBinderNumVar_lt_binderBound (h := body) h

/-- Conversely, if every binder of `h` lies in `[freshN, bound)` (`u < bound`), `h.binderBound ≤ bound`. -/
theorem hVal0_binderBound_le {bound : Nat} :
    ∀ {h : HVal0}, (∀ u, h.hasBinderNumVar u = true → u < bound) → h.binderBound ≤ bound
  | .unit, _ => Nat.zero_le _
  | .pair a b, h | .ite _ a b, h =>
      max_le
        (hVal0_binderBound_le fun u hu => h u (by simp [HVal0.hasBinderNumVar, hu]))
        (hVal0_binderBound_le fun u hu => h u (by simp [HVal0.hasBinderNumVar, hu]))
  | .num _ r, h | .str _ r, h =>
      hVal0_binderBound_le (h := r) fun u hu => h u (by simpa [HVal0.hasBinderNumVar] using hu)
  | .letNum x _ body, h | .letMin x _ _ body, h | .lamBAll x body, h =>
      max_le
        (h x (by simp [HVal0.hasBinderNumVar]))
        (hVal0_binderBound_le (h := body) fun u hu => h u (by simp [HVal0.hasBinderNumVar, hu]))
  | .letStr _ _ body, h =>
      hVal0_binderBound_le (h := body) fun u hu => h u (by simpa [HVal0.hasBinderNumVar] using hu)

/-- All `HVal0` numeric binders emitted by `adaptH0VarsCore` lie in `[freshN, freshN + h.numBinders)`. -/
theorem adaptH0VarsCore_binderNum_range :
    ∀ (φ₁ φ₂ : SOFormula) (renN renS : Nat → Nat) (freshN symN freshS : Nat) (h : HVal0),
      ∀ u, (adaptH0VarsCore φ₁ φ₂ renN renS freshN symN freshS h).1.hasBinderNumVar u = true →
      freshN ≤ u ∧ u < freshN + h.numBinders
  | φ₁, φ₂, renN, renS, freshN, symN, freshS, h => by
      intro u hu
      rw [adaptH0VarsCore.eq_def] at hu
      split at hu
      · cases hu
      · cases h with
        | unit => cases hu
        | ite c a b =>
            simp only [HVal0.hasBinderNumVar, Bool.or_eq_true] at hu
            dsimp only [HVal0.numBinders]
            rcases hu with ha | hb
            · have := adaptH0VarsCore_binderNum_range φ₁ φ₂ renN renS freshN
                (c.mapVars renN renS symN freshS).2.1 (c.mapVars renN renS symN freshS).2.2 a u ha
              omega
            · have := adaptH0VarsCore_binderNum_range φ₁ φ₂ renN renS (freshN + a.numBinders) _ _ b u hb
              omega
        | letNum x n body =>
            simp only [HVal0.hasBinderNumVar, Bool.or_eq_true, decide_eq_true_eq] at hu
            dsimp only [HVal0.numBinders]
            rcases hu with rfl | hb
            · omega
            · have := adaptH0VarsCore_binderNum_range φ₁ φ₂
                (updateEnv renN x (freshN + body.numBinders)) renS freshN
                (n.mapVars renN renS symN freshS).2.1 (n.mapVars renN renS symN freshS).2.2 body u hb
              omega
        | letMin x t cond body =>
            simp only [HVal0.hasBinderNumVar, Bool.or_eq_true, decide_eq_true_eq] at hu
            dsimp only [HVal0.numBinders]
            rcases hu with rfl | hb
            · omega
            · have := adaptH0VarsCore_binderNum_range φ₁ φ₂
                (updateEnv renN x (freshN + body.numBinders)) renS freshN
                (cond.mapVars (updateEnv renN x (freshN + body.numBinders)) renS symN freshS).2.1
                (cond.mapVars (updateEnv renN x (freshN + body.numBinders)) renS symN freshS).2.2
                body u hb
              omega
        | letStr Z g body =>
            dsimp only [HVal0.numBinders]
            exact adaptH0VarsCore_binderNum_range φ₁ φ₂ renN
              (updateEnv renS Z (g.mapVars renN renS symN freshS).2.2) freshN
              (g.mapVars renN renS symN freshS).2.1 ((g.mapVars renN renS symN freshS).2.2 + 1)
              body u hu
        | pair ha hb =>
            cases φ₁ <;> cases φ₂ <;> first | (cases hu) | skip
            · exact adaptH0VarsCore_binderNum_range _ _ renN renS freshN symN freshS
                (HVal0.pair ha hb) u hu
            all_goals
              simp only [HVal0.hasBinderNumVar, Bool.or_eq_true] at hu
              dsimp only [HVal0.numBinders]
              rcases hu with h1 | h2
              · have := adaptH0VarsCore_binderNum_range _ _ renN renS freshN symN freshS ha u h1
                omega
              · have := adaptH0VarsCore_binderNum_range _ _ renN renS (freshN + ha.numBinders) _ _ hb u h2
                omega
        | num n r =>
            cases φ₁ <;> cases φ₂ <;> first | (cases hu) | skip
            · exact adaptH0VarsCore_binderNum_range _ _ renN renS freshN symN freshS
                (HVal0.num n r) u hu
            all_goals
              exact adaptH0VarsCore_binderNum_range _ _ renN renS freshN
                (n.mapVars renN renS symN freshS).2.1 (n.mapVars renN renS symN freshS).2.2 r u hu
        | str g r =>
            cases φ₁ <;> cases φ₂ <;> first | (cases hu) | skip
            · exact adaptH0VarsCore_binderNum_range _ _ renN renS freshN symN freshS
                (HVal0.str g r) u hu
            all_goals
              exact adaptH0VarsCore_binderNum_range _ _ renN _ freshN _ _ r u hu
        | lamBAll z body =>
            cases φ₁ <;> cases φ₂ <;> first | (cases hu) | skip
            · exact adaptH0VarsCore_binderNum_range _ _ renN renS freshN symN freshS
                (HVal0.lamBAll z body) u hu
            all_goals
              simp only [HVal0.hasBinderNumVar, Bool.or_eq_true, decide_eq_true_eq] at hu
              dsimp only [HVal0.numBinders]
              rcases hu with rfl | hb
              · omega
              · have := adaptH0VarsCore_binderNum_range _ _
                  (updateEnv renN z (freshN + body.numBinders)) renS freshN symN freshS body u hb
                omega
termination_by φ₁ _ _ _ _ _ _ h => (φ₁.astDepth, sizeOf h)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; decreasing_tactic)
    | (apply Prod.Lex.left; simp_all [SOFormula.astDepth, astDepth_substNum']; try omega)

/-- Every `adaptH0VarsCore` output satisfies `HVal0.wfLam`. -/
theorem adaptH0VarsCore_wfLam :
    ∀ (φ₁ φ₂ : SOFormula) (renN renS : Nat → Nat) (freshN symN freshS : Nat) (h : HVal0),
      (adaptH0VarsCore φ₁ φ₂ renN renS freshN symN freshS h).1.wfLam
  | φ₁, φ₂, renN, renS, freshN, symN, freshS, h => by
      rw [adaptH0VarsCore.eq_def]
      split
      · trivial
      · cases h with
        | unit => trivial
        | ite c a b =>
            exact ⟨adaptH0VarsCore_wfLam φ₁ φ₂ renN renS freshN
                (c.mapVars renN renS symN freshS).2.1 (c.mapVars renN renS symN freshS).2.2 a,
              adaptH0VarsCore_wfLam φ₁ φ₂ renN renS (freshN + a.numBinders) _ _ b⟩
        | letNum x n body =>
            exact adaptH0VarsCore_wfLam φ₁ φ₂ (updateEnv renN x (freshN + body.numBinders)) renS
              freshN (n.mapVars renN renS symN freshS).2.1 (n.mapVars renN renS symN freshS).2.2 body
        | letMin x t cond body =>
            exact adaptH0VarsCore_wfLam φ₁ φ₂ (updateEnv renN x (freshN + body.numBinders)) renS
              freshN (cond.mapVars (updateEnv renN x (freshN + body.numBinders)) renS symN freshS).2.1
              (cond.mapVars (updateEnv renN x (freshN + body.numBinders)) renS symN freshS).2.2 body
        | letStr Z g body =>
            exact adaptH0VarsCore_wfLam φ₁ φ₂ renN
              (updateEnv renS Z (g.mapVars renN renS symN freshS).2.2) freshN
              (g.mapVars renN renS symN freshS).2.1 ((g.mapVars renN renS symN freshS).2.2 + 1) body
        | pair ha hb =>
            cases φ₁ <;> cases φ₂ <;> first | trivial | skip
            · exact adaptH0VarsCore_wfLam _ _ renN renS freshN symN freshS (HVal0.pair ha hb)
            all_goals
              exact ⟨adaptH0VarsCore_wfLam _ _ renN renS freshN symN freshS ha,
                adaptH0VarsCore_wfLam _ _ renN renS (freshN + ha.numBinders) _ _ hb⟩
        | num n r =>
            cases φ₁ <;> cases φ₂ <;> first | trivial | skip
            · exact adaptH0VarsCore_wfLam _ _ renN renS freshN symN freshS (HVal0.num n r)
            all_goals
              exact adaptH0VarsCore_wfLam _ _ renN renS freshN
                (n.mapVars renN renS symN freshS).2.1 (n.mapVars renN renS symN freshS).2.2 r
        | str g r =>
            cases φ₁ <;> cases φ₂ <;> first | trivial | skip
            · exact adaptH0VarsCore_wfLam _ _ renN renS freshN symN freshS (HVal0.str g r)
            all_goals
              exact adaptH0VarsCore_wfLam _ _ renN _ freshN _ _ r
        | lamBAll z body =>
            cases φ₁ <;> cases φ₂ <;> first | trivial | skip
            · exact adaptH0VarsCore_wfLam _ _ renN renS freshN symN freshS (HVal0.lamBAll z body)
            all_goals
              refine ⟨fun u hu => (adaptH0VarsCore_binderNum_range _ _
                (updateEnv renN z (freshN + body.numBinders)) renS freshN symN freshS body u hu).2, ?_⟩
              exact adaptH0VarsCore_wfLam _ _ (updateEnv renN z (freshN + body.numBinders))
                renS freshN symN freshS body
termination_by φ₁ _ _ _ _ _ _ h => (φ₁.astDepth, sizeOf h)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; decreasing_tactic)
    | (apply Prod.Lex.left; simp_all [SOFormula.astDepth, astDepth_substNum']; try omega)

/-- Right-formula alpha-equivalence congruence for `adaptH0VarsCore` above threshold `B`. -/
theorem adaptH0VarsCore_congr_shape_right :
    ∀ (φ₁ φ₂ φ₂' : SOFormula) (renN renS : Nat → Nat)
      (freshN symN freshS : Nat) (h : HVal0),
      ∀ (B : Nat),
      freshN + h.numBinders ≤ symN →
      B ≤ symN →
      (∀ u, (adaptH0VarsCore φ₁ φ₂ renN renS freshN symN freshS h).1.hasBinderNumVar u = true → u < B) →
      SameNumShape B φ₂ φ₂' →
      adaptH0VarsCore φ₁ φ₂ renN renS freshN symN freshS h =
        adaptH0VarsCore φ₁ φ₂' renN renS freshN symN freshS h
  | φ₁, φ₂, φ₂', renN, renS, freshN, symN, freshS, h => by
      intro B hsym hBsym hbnd hs
      rw [adaptH0VarsCore.eq_def, adaptH0VarsCore.eq_def φ₁ φ₂']
      split
      · rfl
      · rename_i hnq
        cases h with
        | unit => rfl
        | ite c a b =>
            have hlt : ∀ u,
                (adaptH0VarsCore φ₁ φ₂ renN renS freshN symN freshS (.ite c a b)).1.hasBinderNumVar u = true →
                u < B := hbnd
            rw [adaptH0VarsCore.eq_def] at hlt
            simp only [hnq, Bool.false_eq_true, ↓reduceIte, HVal0.hasBinderNumVar, Bool.or_eq_true] at hlt
            dsimp only [HVal0.numBinders] at hsym ⊢
            have hc := symBool0_mapVars_snd_ge c renN renS symN freshS
            have ha := adaptH0VarsCore_congr_shape_right φ₁ φ₂ φ₂' renN renS freshN
              (c.mapVars renN renS symN freshS).2.1 (c.mapVars renN renS symN freshS).2.2 a B
              (by omega) (by omega) (fun u hu => hlt u (Or.inl hu)) hs
            have hga := (adaptH0VarsCore_snd_ge φ₁ φ₂ renN renS freshN
              (c.mapVars renN renS symN freshS).2.1 (c.mapVars renN renS symN freshS).2.2 a).1
            have hb := adaptH0VarsCore_congr_shape_right φ₁ φ₂ φ₂' renN renS (freshN + a.numBinders)
              (adaptH0VarsCore φ₁ φ₂ renN renS freshN
                (c.mapVars renN renS symN freshS).2.1 (c.mapVars renN renS symN freshS).2.2 a).2.1
              (adaptH0VarsCore φ₁ φ₂ renN renS freshN
                (c.mapVars renN renS symN freshS).2.1 (c.mapVars renN renS symN freshS).2.2 a).2.2 b B
              (by omega) (by omega) (fun u hu => hlt u (Or.inr hu)) hs
            rw [ha] at hb ⊢
            rw [hb]
        | letNum x n body =>
            have hlt := hbnd
            rw [adaptH0VarsCore.eq_def] at hlt
            simp only [hnq, Bool.false_eq_true, ↓reduceIte, HVal0.hasBinderNumVar, Bool.or_eq_true] at hlt
            dsimp only [HVal0.numBinders] at hsym ⊢
            have hn := (symNum0_mapVars_snd_ge n renN renS symN freshS).1
            rw [adaptH0VarsCore_congr_shape_right φ₁ φ₂ φ₂'
              (updateEnv renN x (freshN + body.numBinders)) renS freshN
              (n.mapVars renN renS symN freshS).2.1 (n.mapVars renN renS symN freshS).2.2 body B
              (by omega) (by omega) (fun u hu => hlt u (Or.inr hu)) hs]
        | letMin x t cond body =>
            have hlt := hbnd
            rw [adaptH0VarsCore.eq_def] at hlt
            simp only [hnq, Bool.false_eq_true, ↓reduceIte, HVal0.hasBinderNumVar, Bool.or_eq_true] at hlt
            dsimp only [HVal0.numBinders] at hsym ⊢
            have hc := (symBool0_mapVars_snd_ge cond
              (updateEnv renN x (freshN + body.numBinders)) renS symN freshS).1
            rw [adaptH0VarsCore_congr_shape_right φ₁ φ₂ φ₂'
              (updateEnv renN x (freshN + body.numBinders)) renS freshN
              (cond.mapVars (updateEnv renN x (freshN + body.numBinders)) renS symN freshS).2.1
              (cond.mapVars (updateEnv renN x (freshN + body.numBinders)) renS symN freshS).2.2
              body B (by omega) (by omega) (fun u hu => hlt u (Or.inr hu)) hs]
        | letStr Z g body =>
            have hlt := hbnd
            rw [adaptH0VarsCore.eq_def] at hlt
            simp only [hnq, Bool.false_eq_true, ↓reduceIte, HVal0.hasBinderNumVar] at hlt
            dsimp only [HVal0.numBinders] at hsym ⊢
            have hg := (symStr0_mapVars_snd_ge g renN renS symN freshS).1
            rw [adaptH0VarsCore_congr_shape_right φ₁ φ₂ φ₂' renN
              (updateEnv renS Z (g.mapVars renN renS symN freshS).2.2) freshN
              (g.mapVars renN renS symN freshS).2.1 ((g.mapVars renN renS symN freshS).2.2 + 1) body B
              (by omega) (by omega) hlt hs]
        | pair ha hb =>
            have hlt := hbnd
            rw [adaptH0VarsCore.eq_def] at hlt
            simp only [hnq, Bool.false_eq_true, ↓reduceIte] at hlt
            dsimp only [HVal0.numBinders] at hsym; dsimp only
            cases φ₁ with
            | neg ψ₁ =>
                cases φ₂ <;> cases φ₂' <;>
                  first
                  | exact False.elim hs
                  | rfl
                  | exact adaptH0VarsCore_congr_shape_right ψ₁ _ _ renN renS freshN symN freshS
                      (HVal0.pair ha hb) B hsym hBsym (by simpa using hlt) hs
            | and a₁ b₁ =>
                cases φ₂ with
                | and a₂ b₂ => cases φ₂' with
                  | and a₂' b₂' =>
                      simp only [HVal0.hasBinderNumVar, Bool.or_eq_true] at hlt
                      dsimp only
                      have iha := adaptH0VarsCore_congr_shape_right a₁ a₂ a₂' renN renS freshN symN freshS
                        ha B (by omega) hBsym (fun u hu => hlt u (Or.inl hu)) hs.1
                      have hga := (adaptH0VarsCore_snd_ge a₁ a₂ renN renS freshN symN freshS ha).1
                      have ihb := adaptH0VarsCore_congr_shape_right b₁ b₂ b₂' renN renS (freshN + ha.numBinders)
                        (adaptH0VarsCore a₁ a₂ renN renS freshN symN freshS ha).2.1
                        (adaptH0VarsCore a₁ a₂ renN renS freshN symN freshS ha).2.2 hb B
                        (by omega) (by omega) (fun u hu => hlt u (Or.inr hu)) hs.2
                      rw [iha] at ihb ⊢
                      rw [ihb]
                  | _ => exact False.elim hs
                | _ => cases φ₂' <;> dsimp only [SameNumShape] at hs ⊢
            | or a₁ b₁ =>
                cases φ₂ with
                | or a₂ b₂ => cases φ₂' with
                  | or a₂' b₂' =>
                      simp only [HVal0.hasBinderNumVar, Bool.or_eq_true] at hlt
                      dsimp only
                      have iha := adaptH0VarsCore_congr_shape_right a₁ a₂ a₂' renN renS freshN symN freshS
                        ha B (by omega) hBsym (fun u hu => hlt u (Or.inl hu)) hs.1
                      have hga := (adaptH0VarsCore_snd_ge a₁ a₂ renN renS freshN symN freshS ha).1
                      have ihb := adaptH0VarsCore_congr_shape_right b₁ b₂ b₂' renN renS (freshN + ha.numBinders)
                        (adaptH0VarsCore a₁ a₂ renN renS freshN symN freshS ha).2.1
                        (adaptH0VarsCore a₁ a₂ renN renS freshN symN freshS ha).2.2 hb B
                        (by omega) (by omega) (fun u hu => hlt u (Or.inr hu)) hs.2
                      rw [iha] at ihb ⊢
                      rw [ihb]
                  | _ => exact False.elim hs
                | _ => cases φ₂' <;> dsimp only [SameNumShape] at hs ⊢
            | imp a₁ b₁ =>
                cases φ₂ with
                | imp a₂ b₂ => cases φ₂' with
                  | imp a₂' b₂' =>
                      simp only [HVal0.hasBinderNumVar, Bool.or_eq_true] at hlt
                      dsimp only
                      have iha := adaptH0VarsCore_congr_shape_right a₁ a₂ a₂' renN renS freshN symN freshS
                        ha B (by omega) hBsym (fun u hu => hlt u (Or.inl hu)) hs.1
                      have hga := (adaptH0VarsCore_snd_ge a₁ a₂ renN renS freshN symN freshS ha).1
                      have ihb := adaptH0VarsCore_congr_shape_right b₁ b₂ b₂' renN renS (freshN + ha.numBinders)
                        (adaptH0VarsCore a₁ a₂ renN renS freshN symN freshS ha).2.1
                        (adaptH0VarsCore a₁ a₂ renN renS freshN symN freshS ha).2.2 hb B
                        (by omega) (by omega) (fun u hu => hlt u (Or.inr hu)) hs.2
                      rw [iha] at ihb ⊢
                      rw [ihb]
                  | _ => exact False.elim hs
                | _ => cases φ₂' <;> dsimp only [SameNumShape] at hs ⊢
            | _ => dsimp only; try rfl
        | num n r =>
            have hlt := hbnd
            rw [adaptH0VarsCore.eq_def] at hlt
            simp only [hnq, Bool.false_eq_true, ↓reduceIte] at hlt
            dsimp only [HVal0.numBinders] at hsym; dsimp only
            cases φ₁ with
            | neg ψ₁ =>
                cases φ₂ <;> cases φ₂' <;>
                  first
                  | exact False.elim hs
                  | rfl
                  | exact adaptH0VarsCore_congr_shape_right ψ₁ _ _ renN renS freshN symN freshS
                      (HVal0.num n r) B hsym hBsym (by simpa using hlt) hs
            | bAll x₁ _ ψ₁ =>
                cases φ₂ <;> cases φ₂' <;>
                  first | exact False.elim hs | rfl | (
                    rename_i x₂ _ ψ₂ x₂' _ ψ₂'
                    dsimp only [HVal0.hasBinderNumVar] at hlt
                    dsimp only
                    have hn := (symNum0_mapVars_snd_ge n renN renS symN freshS).1
                    have hB1 : B ≤ max x₂ (max ψ₂.maxNumVar (max freshN symN)) + 1 := by omega
                    have hB2 : B ≤ max x₂' (max ψ₂'.maxNumVar (max freshN symN)) + 1 := by omega
                    rw [adaptH0VarsCore_congr_shape_right
                      (ψ₁.substNum x₁ (.var (max x₁ (max ψ₁.maxNumVar r.maxVar) + 1))) _ _
                      renN renS freshN _ _ r B (by omega) (by omega) hlt
                      (sameNumShape_bQuant_substNum_var true le_rfl hs hB1 hB2 (Or.inr ⟨by omega, by omega⟩))])
            | bEx x₁ _ ψ₁ =>
                cases φ₂ <;> cases φ₂' <;>
                  first | exact False.elim hs | rfl | (
                    rename_i x₂ _ ψ₂ x₂' _ ψ₂'
                    dsimp only [HVal0.hasBinderNumVar] at hlt
                    dsimp only
                    have hn := (symNum0_mapVars_snd_ge n renN renS symN freshS).1
                    have hB1 : B ≤ max x₂ (max ψ₂.maxNumVar (max freshN symN)) + 1 := by omega
                    have hB2 : B ≤ max x₂' (max ψ₂'.maxNumVar (max freshN symN)) + 1 := by omega
                    rw [adaptH0VarsCore_congr_shape_right
                      (ψ₁.substNum x₁ (.var (max x₁ (max ψ₁.maxNumVar r.maxVar) + 1))) _ _
                      renN renS freshN _ _ r B (by omega) (by omega) hlt
                      (sameNumShape_bQuant_substNum_var false le_rfl hs hB1 hB2 (Or.inr ⟨by omega, by omega⟩))])
            | _ => dsimp only; try rfl
        | str g r =>
            have hlt := hbnd
            rw [adaptH0VarsCore.eq_def] at hlt
            simp only [hnq, Bool.false_eq_true, ↓reduceIte] at hlt
            dsimp only [HVal0.numBinders] at hsym; dsimp only
            cases φ₁ with
            | neg ψ₁ =>
                cases φ₂ <;> cases φ₂' <;>
                  first
                  | exact False.elim hs
                  | rfl
                  | exact adaptH0VarsCore_congr_shape_right ψ₁ _ _ renN renS freshN symN freshS
                      (HVal0.str g r) B hsym hBsym (by simpa using hlt) hs
            | exStr X₁ _ ψ₁ =>
                cases φ₂ <;> cases φ₂' <;>
                  first | exact False.elim hs | rfl | (
                    rename_i X₂ _ ψ₂ X₂' _ ψ₂'
                    dsimp only [HVal0.hasBinderNumVar] at hlt
                    dsimp only [SameNumShape] at hs
                    dsimp only
                    rcases hs with ⟨hX, _, hs2⟩
                    subst hX
                    have hg := (symStr0_mapVars_snd_ge g renN renS symN (freshS + 1)).1
                    rw [adaptH0VarsCore_congr_shape_right ψ₁ ψ₂ ψ₂' renN _ freshN _ _ r B
                      (by omega) (by omega) hlt hs2])
            | allStr X₁ _ ψ₁ =>
                cases φ₂ <;> cases φ₂' <;>
                  first | exact False.elim hs | rfl | (
                    rename_i X₂ _ ψ₂ X₂' _ ψ₂'
                    dsimp only [HVal0.hasBinderNumVar] at hlt
                    dsimp only [SameNumShape] at hs
                    dsimp only
                    rcases hs with ⟨hX, _, hs2⟩
                    subst hX
                    have hg := (symStr0_mapVars_snd_ge g renN renS symN (freshS + 1)).1
                    rw [adaptH0VarsCore_congr_shape_right ψ₁ ψ₂ ψ₂' renN _ freshN _ _ r B
                      (by omega) (by omega) hlt hs2])
            | _ => dsimp only; try rfl
        | lamBAll z body =>
            have hlt := hbnd
            rw [adaptH0VarsCore.eq_def] at hlt
            simp only [hnq, Bool.false_eq_true, ↓reduceIte] at hlt
            dsimp only [HVal0.numBinders] at hsym; dsimp only
            cases φ₁ with
            | neg ψ₁ =>
                cases φ₂ <;> cases φ₂' <;>
                  first
                  | exact False.elim hs
                  | rfl
                  | exact adaptH0VarsCore_congr_shape_right ψ₁ _ _ renN renS freshN symN freshS
                      (HVal0.lamBAll z body) B hsym hBsym (by simpa using hlt) hs
            | bAll x₁ _ ψ₁ =>
                cases φ₂ <;> cases φ₂' <;>
                  first | exact False.elim hs | rfl | (
                    rename_i x₂ _ ψ₂ x₂' _ ψ₂'
                    simp only [HVal0.hasBinderNumVar, Bool.or_eq_true, decide_eq_true_eq] at hlt
                    dsimp only
                    have hzB : freshN + body.numBinders < B := hlt _ (Or.inl rfl)
                    have hb_sub : ∀ u, (adaptH0VarsCore (ψ₁.substNum x₁ (.var z))
                        (ψ₂.substNum x₂ (.var (freshN + body.numBinders)))
                        (updateEnv renN z (freshN + body.numBinders)) renS freshN symN freshS
                        body).1.hasBinderNumVar u = true →
                        u < freshN + body.numBinders :=
                      fun u hu => (adaptH0VarsCore_binderNum_range _ _ _ _ _ _ _ body u hu).2
                    rw [adaptH0VarsCore_congr_shape_right (ψ₁.substNum x₁ (.var z))
                      (ψ₂.substNum x₂ (.var (freshN + body.numBinders)))
                      (ψ₂'.substNum x₂' (.var (freshN + body.numBinders)))
                      (updateEnv renN z (freshN + body.numBinders)) renS freshN symN freshS body
                      (freshN + body.numBinders) (by omega) (by omega) hb_sub
                      (sameNumShape_bQuant_substNum_var true (by omega) hs le_rfl le_rfl (Or.inl ⟨rfl, hzB⟩))])
            | bEx x₁ _ ψ₁ =>
                cases φ₂ <;> cases φ₂' <;>
                  first | exact False.elim hs | rfl | (
                    rename_i x₂ _ ψ₂ x₂' _ ψ₂'
                    simp only [HVal0.hasBinderNumVar, Bool.or_eq_true, decide_eq_true_eq] at hlt
                    dsimp only
                    have hzB : freshN + body.numBinders < B := hlt _ (Or.inl rfl)
                    have hb_sub : ∀ u, (adaptH0VarsCore (ψ₁.substNum x₁ (.var z))
                        (ψ₂.substNum x₂ (.var (freshN + body.numBinders)))
                        (updateEnv renN z (freshN + body.numBinders)) renS freshN symN freshS
                        body).1.hasBinderNumVar u = true →
                        u < freshN + body.numBinders :=
                      fun u hu => (adaptH0VarsCore_binderNum_range _ _ _ _ _ _ _ body u hu).2
                    rw [adaptH0VarsCore_congr_shape_right (ψ₁.substNum x₁ (.var z))
                      (ψ₂.substNum x₂ (.var (freshN + body.numBinders)))
                      (ψ₂'.substNum x₂' (.var (freshN + body.numBinders)))
                      (updateEnv renN z (freshN + body.numBinders)) renS freshN symN freshS body
                      (freshN + body.numBinders) (by omega) (by omega) hb_sub
                      (sameNumShape_bQuant_substNum_var false (by omega) hs le_rfl le_rfl (Or.inl ⟨rfl, hzB⟩))])
            | _ => dsimp only; try rfl
termination_by φ₁ _ _ _ _ _ _ _ h => (φ₁.astDepth, sizeOf h)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; decreasing_tactic)
    | (apply Prod.Lex.left; simp_all [SOFormula.astDepth, astDepth_substNum']; try omega)

/-- Check whether numeric variable `u` occurs free inside `HVal0`. -/
def HVal0.hasFreeNumVar (u : Nat) : HVal0 → Bool
  | .unit => false
  | .pair a b => a.hasFreeNumVar u || b.hasFreeNumVar u
  | .num n r => n.hasFreeNumVar u || r.hasFreeNumVar u
  | .str s r => s.hasFreeNumVar u || r.hasFreeNumVar u
  | .ite c a b => c.hasFreeNumVar u || a.hasFreeNumVar u || b.hasFreeNumVar u
  | .letNum x n body => n.hasFreeNumVar u || (if x = u then false else body.hasFreeNumVar u)
  | .letMin x t cond body =>
      numTermHasVar u t || (if x = u then false else (cond.hasFreeNumVar u || body.hasFreeNumVar u))
  | .letStr _ g body => g.hasFreeNumVar u || body.hasFreeNumVar u
  | .lamBAll z body => if z = u then false else body.hasFreeNumVar u

/-- Any free numeric variable of `h : HVal0` is bounded by `h.maxVar`. -/
theorem hVal0_hasFreeNumVar_le_maxVar {u : Nat} :
    ∀ {h : HVal0}, h.hasFreeNumVar u = true → u ≤ h.maxVar
  | .pair a b, h => by
      simp only [HVal0.hasFreeNumVar, Bool.or_eq_true] at h
      rcases h with ha | hb
      · exact Nat.le_trans (hVal0_hasFreeNumVar_le_maxVar ha) (Nat.le_max_left _ _)
      · exact Nat.le_trans (hVal0_hasFreeNumVar_le_maxVar hb) (Nat.le_max_right _ _)
  | .num n r, h => by
      simp only [HVal0.hasFreeNumVar, Bool.or_eq_true] at h
      rcases h with hn | hr
      · exact Nat.le_trans (symNum0_hasFreeNumVar_le_maxVar n hn) (Nat.le_max_left _ _)
      · exact Nat.le_trans (hVal0_hasFreeNumVar_le_maxVar hr) (Nat.le_max_right _ _)
  | .str s r, h => by
      simp only [HVal0.hasFreeNumVar, Bool.or_eq_true] at h
      rcases h with hs | hr
      · exact Nat.le_trans (symStr0_hasFreeNumVar_le_maxVar s hs) (Nat.le_max_left _ _)
      · exact Nat.le_trans (hVal0_hasFreeNumVar_le_maxVar hr) (Nat.le_max_right _ _)
  | .ite c a b, h => by
      simp only [HVal0.hasFreeNumVar, Bool.or_eq_true] at h
      rcases h with (hc | ha) | hb
      · exact Nat.le_trans (symBool0_hasFreeNumVar_le_maxVar c hc) (Nat.le_max_left _ _)
      · exact Nat.le_trans (hVal0_hasFreeNumVar_le_maxVar ha)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · exact Nat.le_trans (hVal0_hasFreeNumVar_le_maxVar hb)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | .letNum x n body, h => by
      simp only [HVal0.hasFreeNumVar, Bool.or_eq_true] at h
      dsimp only [HVal0.maxVar]
      rcases h with hn | hb
      · exact Nat.le_trans (symNum0_hasFreeNumVar_le_maxVar n hn)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · by_cases hxu : x = u
        · simp [hxu] at hb
        · simp only [hxu, ↓reduceIte] at hb
          exact Nat.le_trans (hVal0_hasFreeNumVar_le_maxVar hb)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | .letMin x t cond body, h => by
      simp only [HVal0.hasFreeNumVar, Bool.or_eq_true] at h
      dsimp only [HVal0.maxVar]
      rcases h with ht | hcb
      · exact Nat.le_trans (numTermHasVar_le_maxVar' ht)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · by_cases hxu : x = u
        · simp [hxu] at hcb
        · simp only [hxu, ↓reduceIte, Bool.or_eq_true] at hcb
          rcases hcb with hc | hb
          · exact Nat.le_trans (symBool0_hasFreeNumVar_le_maxVar cond hc)
              (Nat.le_trans (Nat.le_max_left _ _)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
          · exact Nat.le_trans (hVal0_hasFreeNumVar_le_maxVar hb)
              (Nat.le_trans (Nat.le_max_right _ _)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  | .letStr _ g body, h => by
      simp only [HVal0.hasFreeNumVar, Bool.or_eq_true] at h
      rcases h with hg | hb
      · exact Nat.le_trans (symStr0_hasFreeNumVar_le_maxVar g hg) (Nat.le_max_left _ _)
      · exact Nat.le_trans (hVal0_hasFreeNumVar_le_maxVar hb) (Nat.le_max_right _ _)
  | .lamBAll z body, h => by
      dsimp only [HVal0.hasFreeNumVar, HVal0.maxVar] at h ⊢
      by_cases hzu : z = u
      · simp [hzu] at h
      · simp only [hzu, ↓reduceIte] at h
        exact Nat.le_trans (hVal0_hasFreeNumVar_le_maxVar h) (Nat.le_max_right _ _)

private theorem numTerm_hasStrVar_le_maxStrVar {W : Nat} :
    ∀ {t : NumTerm}, t.hasStrVar W = true → W ≤ numTermMaxStrVar t
  | .len Z, h => by simp only [NumTerm.hasStrVar, decide_eq_true_eq] at h; subst h; exact le_rfl
  | .add a b, h | .mul a b, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_true] at h
      rcases h with ha | hb
      · exact Nat.le_trans (numTerm_hasStrVar_le_maxStrVar ha) (Nat.le_max_left _ _)
      · exact Nat.le_trans (numTerm_hasStrVar_le_maxStrVar hb) (Nat.le_max_right _ _)

private theorem sigmaB0_hasStrVar_le_maxStrVar {W : Nat} :
    ∀ {φ : SigmaB0Form}, φ.hasStrVar W = true → W ≤ sigmaB0MaxStrVar φ
  | .eq a b, h | .le a b, h | .lt a b, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_true] at h
      rcases h with ha | hb
      · exact Nat.le_trans (numTerm_hasStrVar_le_maxStrVar ha) (Nat.le_max_left _ _)
      · exact Nat.le_trans (numTerm_hasStrVar_le_maxStrVar hb) (Nat.le_max_right _ _)
  | .mem t Z, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with ht | rfl
      · exact Nat.le_trans (numTerm_hasStrVar_le_maxStrVar ht) (Nat.le_max_left _ _)
      · exact Nat.le_max_right _ _
  | .neg φ, h => sigmaB0_hasStrVar_le_maxStrVar (φ := φ) h
  | .and φ ψ, h | .or φ ψ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact Nat.le_trans (sigmaB0_hasStrVar_le_maxStrVar h1) (Nat.le_max_left _ _)
      · exact Nat.le_trans (sigmaB0_hasStrVar_le_maxStrVar h2) (Nat.le_max_right _ _)
  | .bAll _ b φ, h | .bEx _ b φ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_true] at h
      rcases h with hb | hφ
      · exact Nat.le_trans (numTerm_hasStrVar_le_maxStrVar hb) (Nat.le_max_left _ _)
      · exact Nat.le_trans (sigmaB0_hasStrVar_le_maxStrVar hφ) (Nat.le_max_right _ _)

mutual
private theorem symNum0_hasFreeStrVar_le_maxStrVar (W : Nat) :
    ∀ (e : SymNum0), e.hasFreeStrVar W = true → W ≤ e.maxStrVar
  | .term t, h => numTerm_hasStrVar_le_maxStrVar h
  | .ite c a b, h => by
      simp only [SymNum0.hasFreeStrVar, Bool.or_eq_true] at h
      rcases h with (hc | ha) | hb
      · exact Nat.le_trans (symBool0_hasFreeStrVar_le_maxStrVar W c hc) (Nat.le_max_left _ _)
      · exact Nat.le_trans (symNum0_hasFreeStrVar_le_maxStrVar W a ha)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · exact Nat.le_trans (symNum0_hasFreeStrVar_le_maxStrVar W b hb)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | .letNum _ n body, h => by
      simp only [SymNum0.hasFreeStrVar, Bool.or_eq_true] at h
      rcases h with hn | hb
      · exact Nat.le_trans (symNum0_hasFreeStrVar_le_maxStrVar W n hn) (Nat.le_max_left _ _)
      · exact Nat.le_trans (symNum0_hasFreeStrVar_le_maxStrVar W body hb) (Nat.le_max_right _ _)
  | .letMin _ t cond body, h => by
      simp only [SymNum0.hasFreeStrVar, Bool.or_eq_true] at h
      rcases h with (ht | hc) | hb
      · exact Nat.le_trans (numTerm_hasStrVar_le_maxStrVar ht) (Nat.le_max_left _ _)
      · exact Nat.le_trans (symBool0_hasFreeStrVar_le_maxStrVar W cond hc)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · exact Nat.le_trans (symNum0_hasFreeStrVar_le_maxStrVar W body hb)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | .letStr Z g body, h => by
      simp only [SymNum0.hasFreeStrVar, Bool.or_eq_true] at h
      rcases h with hg | hb
      · exact Nat.le_trans (symStr0_hasFreeStrVar_le_maxStrVar W g hg)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · by_cases hZW : Z = W
        · simp [hZW] at hb
        · simp only [hZW, ↓reduceIte] at hb
          exact Nat.le_trans (symNum0_hasFreeStrVar_le_maxStrVar W body hb)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

private theorem symStr0_hasFreeStrVar_le_maxStrVar (W : Nat) :
    ∀ (e : SymStr0), e.hasFreeStrVar W = true → W ≤ e.maxStrVar
  | .ofDef F, h => by
      simp only [SymStr0.hasFreeStrVar, Bool.or_eq_true] at h
      rcases h with hl | hb
      · exact Nat.le_trans (numTerm_hasStrVar_le_maxStrVar hl) (Nat.le_max_left _ _)
      · exact Nat.le_trans (sigmaB0_hasStrVar_le_maxStrVar hb) (Nat.le_max_right _ _)
  | .ite c a b, h => by
      simp only [SymStr0.hasFreeStrVar, Bool.or_eq_true] at h
      rcases h with (hc | ha) | hb
      · exact Nat.le_trans (symBool0_hasFreeStrVar_le_maxStrVar W c hc) (Nat.le_max_left _ _)
      · exact Nat.le_trans (symStr0_hasFreeStrVar_le_maxStrVar W a ha)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · exact Nat.le_trans (symStr0_hasFreeStrVar_le_maxStrVar W b hb)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | .letNum _ n body, h => by
      simp only [SymStr0.hasFreeStrVar, Bool.or_eq_true] at h
      rcases h with hn | hb
      · exact Nat.le_trans (symNum0_hasFreeStrVar_le_maxStrVar W n hn) (Nat.le_max_left _ _)
      · exact Nat.le_trans (symStr0_hasFreeStrVar_le_maxStrVar W body hb) (Nat.le_max_right _ _)
  | .letMin _ t cond body, h => by
      simp only [SymStr0.hasFreeStrVar, Bool.or_eq_true] at h
      rcases h with (ht | hc) | hb
      · exact Nat.le_trans (numTerm_hasStrVar_le_maxStrVar ht) (Nat.le_max_left _ _)
      · exact Nat.le_trans (symBool0_hasFreeStrVar_le_maxStrVar W cond hc)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · exact Nat.le_trans (symStr0_hasFreeStrVar_le_maxStrVar W body hb)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | .letStr Z g body, h => by
      simp only [SymStr0.hasFreeStrVar, Bool.or_eq_true] at h
      rcases h with hg | hb
      · exact Nat.le_trans (symStr0_hasFreeStrVar_le_maxStrVar W g hg)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · by_cases hZW : Z = W
        · simp [hZW] at hb
        · simp only [hZW, ↓reduceIte] at hb
          exact Nat.le_trans (symStr0_hasFreeStrVar_le_maxStrVar W body hb)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

private theorem symBool0_hasFreeStrVar_le_maxStrVar (W : Nat) :
    ∀ (e : SymBool0), e.hasFreeStrVar W = true → W ≤ e.maxStrVar
  | .form φ, h => sigmaB0_hasStrVar_le_maxStrVar h
  | .not a, h => symBool0_hasFreeStrVar_le_maxStrVar W a h
  | .and a b, h | .or a b, h => by
      simp only [SymBool0.hasFreeStrVar, Bool.or_eq_true] at h
      rcases h with ha | hb
      · exact Nat.le_trans (symBool0_hasFreeStrVar_le_maxStrVar W a ha) (Nat.le_max_left _ _)
      · exact Nat.le_trans (symBool0_hasFreeStrVar_le_maxStrVar W b hb) (Nat.le_max_right _ _)
  | .bAll _ b body, h | .bEx _ b body, h => by
      simp only [SymBool0.hasFreeStrVar, Bool.or_eq_true] at h
      rcases h with hb | hbd
      · exact Nat.le_trans (numTerm_hasStrVar_le_maxStrVar hb) (Nat.le_max_left _ _)
      · exact Nat.le_trans (symBool0_hasFreeStrVar_le_maxStrVar W body hbd) (Nat.le_max_right _ _)
  | .ltNum a b, h => by
      simp only [SymBool0.hasFreeStrVar, Bool.or_eq_true] at h
      rcases h with ha | hb
      · exact Nat.le_trans (symNum0_hasFreeStrVar_le_maxStrVar W a ha) (Nat.le_max_left _ _)
      · exact Nat.le_trans (symNum0_hasFreeStrVar_le_maxStrVar W b hb) (Nat.le_max_right _ _)
  | .lenEq g t, h => by
      simp only [SymBool0.hasFreeStrVar, Bool.or_eq_true] at h
      rcases h with hg | ht
      · exact Nat.le_trans (symStr0_hasFreeStrVar_le_maxStrVar W g hg) (Nat.le_max_left _ _)
      · exact Nat.le_trans (numTerm_hasStrVar_le_maxStrVar ht) (Nat.le_max_right _ _)
  | .letNum _ n body, h => by
      simp only [SymBool0.hasFreeStrVar, Bool.or_eq_true] at h
      rcases h with hn | hb
      · exact Nat.le_trans (symNum0_hasFreeStrVar_le_maxStrVar W n hn) (Nat.le_max_left _ _)
      · exact Nat.le_trans (symBool0_hasFreeStrVar_le_maxStrVar W body hb) (Nat.le_max_right _ _)
  | .letMin _ t cond body, h => by
      simp only [SymBool0.hasFreeStrVar, Bool.or_eq_true] at h
      rcases h with (ht | hc) | hb
      · exact Nat.le_trans (numTerm_hasStrVar_le_maxStrVar ht) (Nat.le_max_left _ _)
      · exact Nat.le_trans (symBool0_hasFreeStrVar_le_maxStrVar W cond hc)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · exact Nat.le_trans (symBool0_hasFreeStrVar_le_maxStrVar W body hb)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | .letStr Z g body, h => by
      simp only [SymBool0.hasFreeStrVar, Bool.or_eq_true] at h
      rcases h with hg | hb
      · exact Nat.le_trans (symStr0_hasFreeStrVar_le_maxStrVar W g hg)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · by_cases hZW : Z = W
        · simp [hZW] at hb
        · simp only [hZW, ↓reduceIte] at hb
          exact Nat.le_trans (symBool0_hasFreeStrVar_le_maxStrVar W body hb)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
end

/-- Any free string variable of `h : HVal0` is bounded by `h.maxStrVar`. -/
theorem hVal0_hasFreeStrVar_le_maxStrVar {W : Nat} :
    ∀ {h : HVal0}, h.hasFreeStrVar W = true → W ≤ h.maxStrVar
  | .unit, h => by cases h
  | .pair a b, h => by
      simp only [HVal0.hasFreeStrVar, Bool.or_eq_true] at h
      rcases h with ha | hb
      · exact Nat.le_trans (hVal0_hasFreeStrVar_le_maxStrVar ha) (Nat.le_max_left _ _)
      · exact Nat.le_trans (hVal0_hasFreeStrVar_le_maxStrVar hb) (Nat.le_max_right _ _)
  | .num n r, h => by
      simp only [HVal0.hasFreeStrVar, Bool.or_eq_true] at h
      rcases h with hn | hr
      · exact Nat.le_trans (symNum0_hasFreeStrVar_le_maxStrVar W n hn) (Nat.le_max_left _ _)
      · exact Nat.le_trans (hVal0_hasFreeStrVar_le_maxStrVar hr) (Nat.le_max_right _ _)
  | .str s r, h => by
      simp only [HVal0.hasFreeStrVar, Bool.or_eq_true] at h
      rcases h with hs | hr
      · exact Nat.le_trans (symStr0_hasFreeStrVar_le_maxStrVar W s hs) (Nat.le_max_left _ _)
      · exact Nat.le_trans (hVal0_hasFreeStrVar_le_maxStrVar hr) (Nat.le_max_right _ _)
  | .ite c a b, h => by
      simp only [HVal0.hasFreeStrVar, Bool.or_eq_true] at h
      rcases h with (hc | ha) | hb
      · exact Nat.le_trans (symBool0_hasFreeStrVar_le_maxStrVar W c hc) (Nat.le_max_left _ _)
      · exact Nat.le_trans (hVal0_hasFreeStrVar_le_maxStrVar ha)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · exact Nat.le_trans (hVal0_hasFreeStrVar_le_maxStrVar hb)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | .letNum _ n body, h => by
      simp only [HVal0.hasFreeStrVar, Bool.or_eq_true] at h
      rcases h with hn | hb
      · exact Nat.le_trans (symNum0_hasFreeStrVar_le_maxStrVar W n hn) (Nat.le_max_left _ _)
      · exact Nat.le_trans (hVal0_hasFreeStrVar_le_maxStrVar hb) (Nat.le_max_right _ _)
  | .letMin _ t cond body, h => by
      simp only [HVal0.hasFreeStrVar, Bool.or_eq_true] at h
      rcases h with (ht | hc) | hb
      · exact Nat.le_trans (numTerm_hasStrVar_le_maxStrVar ht) (Nat.le_max_left _ _)
      · exact Nat.le_trans (symBool0_hasFreeStrVar_le_maxStrVar W cond hc)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · exact Nat.le_trans (hVal0_hasFreeStrVar_le_maxStrVar hb)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | .letStr Z g body, h => by
      simp only [HVal0.hasFreeStrVar, Bool.or_eq_true] at h
      rcases h with hg | hb
      · exact Nat.le_trans (symStr0_hasFreeStrVar_le_maxStrVar W g hg)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · by_cases hZW : Z = W
        · simp [hZW] at hb
        · simp only [hZW, ↓reduceIte] at hb
          exact Nat.le_trans (hVal0_hasFreeStrVar_le_maxStrVar hb)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | .lamBAll _ body, h => hVal0_hasFreeStrVar_le_maxStrVar (h := body) h

/-- All `letStr` binders emitted by `adaptH0VarsCore` lie in `[freshS, res.2.2)` and
    `adaptH0VarsCore` preserves `distinctLetStr = true`. -/
theorem adaptH0VarsCore_binderStr_spec :
    ∀ (φ₁ φ₂ : SOFormula) (renN renS : Nat → Nat) (freshN symN freshS : Nat) (h : HVal0),
      (adaptH0VarsCore φ₁ φ₂ renN renS freshN symN freshS h).1.distinctLetStr = true ∧
      ∀ W, (adaptH0VarsCore φ₁ φ₂ renN renS freshN symN freshS h).1.hasBinderStrVar W = true →
        freshS ≤ W ∧ W < (adaptH0VarsCore φ₁ φ₂ renN renS freshN symN freshS h).2.2
  | φ₁, φ₂, renN, renS, freshN, symN, freshS, h => by
      rw [adaptH0VarsCore.eq_def]
      split
      · exact ⟨rfl, fun _ hw => by cases hw⟩
      · cases h with
        | unit => exact ⟨rfl, fun _ hw => by cases hw⟩
        | ite c a b =>
            dsimp only [HVal0.distinctLetStr, HVal0.hasBinderStrVar]
            set pc := c.mapVars renN renS symN freshS
            set ra := adaptH0VarsCore φ₁ φ₂ renN renS freshN pc.2.1 pc.2.2 a
            set rb := adaptH0VarsCore φ₁ φ₂ renN renS (freshN + a.numBinders) ra.2.1 ra.2.2 b
            have hc := symBool0_mapVars_letStr_spec c renN renS symN freshS
            have ha := adaptH0VarsCore_binderStr_spec φ₁ φ₂ renN renS freshN pc.2.1 pc.2.2 a
            have hb := adaptH0VarsCore_binderStr_spec φ₁ φ₂ renN renS (freshN + a.numBinders)
              ra.2.1 ra.2.2 b
            have gc := symBool0_mapVars_snd_ge c renN renS symN freshS
            have ga := adaptH0VarsCore_snd_ge φ₁ φ₂ renN renS freshN pc.2.1 pc.2.2 a
            have gb := adaptH0VarsCore_snd_ge φ₁ φ₂ renN renS (freshN + a.numBinders) ra.2.1 ra.2.2 b
            refine ⟨by simp [pc, ra, rb, hc.1, ha.1, hb.1], fun W hW => ?_⟩
            simp only [Bool.or_eq_true] at hW
            rcases hW with (h1 | h2) | h3
            · have := hc.2 W h1; try dsimp only [pc, ra, rb] at *; omega
            · have := ha.2 W h2; try dsimp only [pc, ra, rb] at *; omega
            · have := hb.2 W h3; try dsimp only [pc, ra, rb] at *; omega
        | letNum x n body =>
            dsimp only [HVal0.distinctLetStr, HVal0.hasBinderStrVar]
            set pn := n.mapVars renN renS symN freshS
            set rb := adaptH0VarsCore φ₁ φ₂ (updateEnv renN x (freshN + body.numBinders))
              renS freshN pn.2.1 pn.2.2 body
            have hn := symNum0_mapVars_letStr_spec n renN renS symN freshS
            have hb := adaptH0VarsCore_binderStr_spec φ₁ φ₂
              (updateEnv renN x (freshN + body.numBinders)) renS freshN pn.2.1 pn.2.2 body
            have gn := symNum0_mapVars_snd_ge n renN renS symN freshS
            have gb := adaptH0VarsCore_snd_ge φ₁ φ₂
              (updateEnv renN x (freshN + body.numBinders)) renS freshN pn.2.1 pn.2.2 body
            refine ⟨by simp [pn, rb, hn.1, hb.1], fun W hW => ?_⟩
            simp only [Bool.or_eq_true] at hW
            rcases hW with h1 | h2
            · have := hn.2 W h1; try dsimp only [pn, rb] at *; omega
            · have := hb.2 W h2; try dsimp only [pn, rb] at *; omega
        | letMin x t cond body =>
            dsimp only [HVal0.distinctLetStr, HVal0.hasBinderStrVar]
            set pc := cond.mapVars (updateEnv renN x (freshN + body.numBinders)) renS symN freshS
            set rb := adaptH0VarsCore φ₁ φ₂ (updateEnv renN x (freshN + body.numBinders))
              renS freshN pc.2.1 pc.2.2 body
            have hc := symBool0_mapVars_letStr_spec cond
              (updateEnv renN x (freshN + body.numBinders)) renS symN freshS
            have hb := adaptH0VarsCore_binderStr_spec φ₁ φ₂
              (updateEnv renN x (freshN + body.numBinders)) renS freshN pc.2.1 pc.2.2 body
            have gc := symBool0_mapVars_snd_ge cond
              (updateEnv renN x (freshN + body.numBinders)) renS symN freshS
            have gb := adaptH0VarsCore_snd_ge φ₁ φ₂
              (updateEnv renN x (freshN + body.numBinders)) renS freshN pc.2.1 pc.2.2 body
            refine ⟨by simp [pc, rb, hc.1, hb.1], fun W hW => ?_⟩
            simp only [Bool.or_eq_true] at hW
            rcases hW with h1 | h2
            · have := hc.2 W h1; try dsimp only [pc, rb] at *; omega
            · have := hb.2 W h2; try dsimp only [pc, rb] at *; omega
        | letStr Z g body =>
            dsimp only [HVal0.distinctLetStr, HVal0.hasBinderStrVar]
            set pg := g.mapVars renN renS symN freshS
            set Z' := pg.2.2
            set rb := adaptH0VarsCore φ₁ φ₂ renN (updateEnv renS Z Z') freshN pg.2.1 (Z' + 1) body
            have hg := symStr0_mapVars_letStr_spec g renN renS symN freshS
            have hb := adaptH0VarsCore_binderStr_spec φ₁ φ₂ renN (updateEnv renS Z Z')
              freshN pg.2.1 (Z' + 1) body
            have gg := symStr0_mapVars_snd_ge g renN renS symN freshS
            have gb := adaptH0VarsCore_snd_ge φ₁ φ₂ renN (updateEnv renS Z Z')
              freshN pg.2.1 (Z' + 1) body
            have hnb : rb.1.hasBinderStrVar Z' = false := by
              cases hq : rb.1.hasBinderStrVar Z'
              · rfl
              · have := hb.2 Z' hq; try dsimp only [Z', pg, rb] at *; omega
            refine ⟨by simp [pg, rb, hnb, hg.1, hb.1], fun W hW => ?_⟩
            simp only [Bool.or_eq_true, decide_eq_true_eq] at hW
            rcases hW with (rfl | h1) | h2
            · try dsimp only [Z', pg, rb] at *; omega
            · have := hg.2 W h1; try dsimp only [Z', pg, rb] at *; omega
            · have := hb.2 W h2; try dsimp only [Z', pg, rb] at *; omega
        | pair ha hb =>
            cases φ₁ <;> cases φ₂ <;> first | exact ⟨rfl, fun _ hw => by cases hw⟩ | skip
            · exact adaptH0VarsCore_binderStr_spec _ _ renN renS freshN symN freshS (HVal0.pair ha hb)
            all_goals
              rename_i a₁ b₁ _ a₂ b₂
              dsimp only [HVal0.distinctLetStr, HVal0.hasBinderStrVar]
              set ra := adaptH0VarsCore a₁ a₂ renN renS freshN symN freshS ha
              set rb := adaptH0VarsCore b₁ b₂ renN renS (freshN + ha.numBinders) ra.2.1 ra.2.2 hb
              have h1 := adaptH0VarsCore_binderStr_spec a₁ a₂ renN renS freshN symN freshS ha
              have h2 := adaptH0VarsCore_binderStr_spec b₁ b₂ renN renS (freshN + ha.numBinders) ra.2.1 ra.2.2 hb
              have g1 := adaptH0VarsCore_snd_ge a₁ a₂ renN renS freshN symN freshS ha
              have g2 := adaptH0VarsCore_snd_ge b₁ b₂ renN renS (freshN + ha.numBinders) ra.2.1 ra.2.2 hb
              refine ⟨by simp [ra, rb, h1.1, h2.1], fun W hW => ?_⟩
              simp only [Bool.or_eq_true] at hW
              rcases hW with ha' | hb'
              · have := h1.2 W ha'; try dsimp only [ra, rb] at *; omega
              · have := h2.2 W hb'; try dsimp only [ra, rb] at *; omega
        | num n r =>
            cases φ₁ <;> cases φ₂ <;> first | exact ⟨rfl, fun _ hw => by cases hw⟩ | skip
            · exact adaptH0VarsCore_binderStr_spec _ _ renN renS freshN symN freshS (HVal0.num n r)
            all_goals
              rename_i x₁ _ ψ₁ _ x₂ _ ψ₂
              dsimp only [HVal0.distinctLetStr, HVal0.hasBinderStrVar]
              set pn := n.mapVars renN renS symN freshS
              let φ₁' := ψ₁.substNum x₁ (.var (max x₁ (max ψ₁.maxNumVar r.maxVar) + 1))
              let φ₂' := ψ₂.substNum x₂ (.var (max x₂ (max ψ₂.maxNumVar (max freshN symN)) + 1))
              set rr := adaptH0VarsCore φ₁' φ₂' renN renS freshN pn.2.1 pn.2.2 r
              have hn := symNum0_mapVars_letStr_spec n renN renS symN freshS
              have hr := adaptH0VarsCore_binderStr_spec φ₁' φ₂' renN renS freshN pn.2.1 pn.2.2 r
              have gn := symNum0_mapVars_snd_ge n renN renS symN freshS
              have gr := adaptH0VarsCore_snd_ge φ₁' φ₂' renN renS freshN pn.2.1 pn.2.2 r
              refine ⟨by simp [pn, rr, hn.1, hr.1], fun W hW => ?_⟩
              simp only [Bool.or_eq_true] at hW
              rcases hW with h1 | h2
              · have := hn.2 W h1; try dsimp only [pn, rr] at *; omega
              · have := hr.2 W h2; try dsimp only [pn, rr] at *; omega
        | str g r =>
            cases φ₁ <;> cases φ₂ <;> first | exact ⟨rfl, fun _ hw => by cases hw⟩ | skip
            · exact adaptH0VarsCore_binderStr_spec _ _ renN renS freshN symN freshS (HVal0.str g r)
            all_goals
              rename_i X₁ _ ψ₁ _ X₂ _ ψ₂
              dsimp only [HVal0.distinctLetStr, HVal0.hasBinderStrVar, copyStr0,
                SymStr0.distinctLetStr, SymStr0.hasLetStrBinder]
              set Z' := freshS
              set pg := g.mapVars renN renS symN (Z' + 1)
              let renS' : Nat → Nat := fun W =>
                if W = X₁ then X₂ else if renS W = X₂ then Z' else renS W
              set rr := adaptH0VarsCore ψ₁ ψ₂ renN renS' freshN pg.2.1 pg.2.2 r
              have hg := symStr0_mapVars_letStr_spec g renN renS symN (Z' + 1)
              have hr := adaptH0VarsCore_binderStr_spec ψ₁ ψ₂ renN renS' freshN pg.2.1 pg.2.2 r
              have gg := symStr0_mapVars_snd_ge g renN renS symN (Z' + 1)
              have gr := adaptH0VarsCore_snd_ge ψ₁ ψ₂ renN renS' freshN pg.2.1 pg.2.2 r
              have hng : pg.1.hasLetStrBinder Z' = false := by
                cases hq : pg.1.hasLetStrBinder Z'
                · rfl
                · have := hg.2 Z' hq; try dsimp only [Z', pg] at *; omega
              have hnr : rr.1.hasBinderStrVar Z' = false := by
                cases hq : rr.1.hasBinderStrVar Z'
                · rfl
                · have := hr.2 Z' hq; try dsimp only [Z', pg, rr] at *; omega
              refine ⟨by simp [Z', pg, rr, hng, hnr, hg.1, hr.1], fun W hW => ?_⟩
              simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.false_eq_true, false_or, or_false] at hW
              rcases hW with rfl | h1 | h2
              · try dsimp only [Z', pg, rr] at *; omega
              · have := hg.2 W h1; try dsimp only [Z', pg, rr] at *; omega
              · have := hr.2 W h2; try dsimp only [Z', pg, rr] at *; omega
        | lamBAll z body =>
            cases φ₁ <;> cases φ₂ <;> first | exact ⟨rfl, fun _ hw => by cases hw⟩ | skip
            · exact adaptH0VarsCore_binderStr_spec _ _ renN renS freshN symN freshS (HVal0.lamBAll z body)
            all_goals
              dsimp only [HVal0.distinctLetStr, HVal0.hasBinderStrVar]
              exact adaptH0VarsCore_binderStr_spec _ _
                (updateEnv renN z (freshN + body.numBinders)) renS freshN symN freshS body
termination_by φ₁ _ _ _ _ _ _ h => (φ₁.astDepth, sizeOf h)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; decreasing_tactic)
    | (apply Prod.Lex.left; simp [SOFormula.astDepth, astDepth_substNum']; try omega)

private theorem numTerm_hasVar_mapVar_le_local (t : NumTerm) (renN : Nat → Nat) (u : Nat)
    (hu : numTermHasVar u t = true) : renN u ≤ (t.mapVar renN).maxVar := by
  induction t with
  | var y =>
      simp only [numTermHasVar, decide_eq_true_eq] at hu
      subst hu; simp [NumTerm.mapVar, NumTerm.maxVar]
  | zero | one | len _ => simp [numTermHasVar] at hu
  | add a b iha ihb | mul a b iha ihb =>
      simp only [numTermHasVar, Bool.or_eq_true] at hu
      dsimp only [NumTerm.mapVar, NumTerm.maxVar]
      rcases hu with ha | hb
      · exact Nat.le_trans (iha ha) (Nat.le_max_left _ _)
      · exact Nat.le_trans (ihb hb) (Nat.le_max_right _ _)

/-- Replacing the substituted variable in a quantifier body does not change
    `HVal0.usedFreeNumVar`. -/
theorem usedFreeNumVar_substNum_var_irrel (x₁ x₂ v₁ v₂ u : Nat) (ψ : SOFormula) (r : HVal0)
    (h : r.usedFreeNumVar (ψ.substNum x₁ (.var v₁)) u = true) :
    r.usedFreeNumVar (ψ.substNum x₂ (.var v₂)) u = true := by
  rw [usedFreeNumVar_congr_shape u r (sameStrBinders_substNum_var_congr x₂ x₁ _ _ (sameStrBinders_refl ψ))]
  exact h

/-- Every used free numeric variable `u` in `h` under `φ₁` has `renN u ≤ h'.maxVar` when
    `SameStrBinders φ₁ φ₂`. -/
theorem adaptH0VarsCore_usedFreeNumVar_le :
    ∀ (φ₁ φ₂ : SOFormula) (renN renS : Nat → Nat) (freshN symN freshS : Nat) (h : HVal0),
      ∀ (u : Nat),
      SameStrBinders φ₁ φ₂ →
      h.usedFreeNumVar φ₁ u = true →
      renN u ≤ (adaptH0VarsCore φ₁ φ₂ renN renS freshN symN freshS h).1.maxVar
  | φ₁, φ₂, renN, renS, freshN, symN, freshS, h => by
      intro u hsame hu
      rw [HVal0.usedFreeNumVar.eq_def] at hu
      rw [adaptH0VarsCore.eq_def]
      split
      · rename_i hnq; simp [hnq] at hu
      · rename_i hnq; simp only [hnq, Bool.false_eq_true, ↓reduceIte] at hu
        cases h with
        | unit => cases hu
        | ite c a b =>
            simp only [Bool.or_eq_true] at hu
            dsimp only [HVal0.maxVar]
            rcases hu with (hc | ha) | hb
            · exact Nat.le_trans (symBool0_mapVars_free_le u c renN renS symN freshS hc)
                (Nat.le_max_left _ _)
            · exact Nat.le_trans (adaptH0VarsCore_usedFreeNumVar_le φ₁ φ₂ renN renS freshN
                  (c.mapVars renN renS symN freshS).2.1 (c.mapVars renN renS symN freshS).2.2
                  a u hsame ha)
                (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
            · exact Nat.le_trans (adaptH0VarsCore_usedFreeNumVar_le φ₁ φ₂ renN renS
                  (freshN + a.numBinders) _ _ b u hsame hb)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        | letNum x n body =>
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hu
            dsimp only [HVal0.maxVar]
            rcases hu with hn | ⟨hne, hb⟩
            · exact Nat.le_trans (symNum0_mapVars_free_le u n renN renS symN freshS hn)
                (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
            · have ih := adaptH0VarsCore_usedFreeNumVar_le φ₁ φ₂
                (updateEnv renN x (freshN + body.numBinders)) renS freshN
                (n.mapVars renN renS symN freshS).2.1 (n.mapVars renN renS symN freshS).2.2
                body u hsame hb
              simp only [updateEnv, hne, ↓reduceIte] at ih
              exact Nat.le_trans ih (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        | letMin x t cond body =>
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hu
            dsimp only [HVal0.maxVar]
            rcases hu with ht | ⟨hne, hcb⟩
            · have hle := numTerm_hasVar_mapVar_le_local (numTermMapStr renS t) renN u
                (by rwa [numTermHasVar_numTermMapStr'])
              rw [← numTermMapStr_mapVar_comm] at hle
              exact Nat.le_trans hle (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
            · rcases hcb with hc | hb
              · have ih := symBool0_mapVars_free_le u cond
                  (updateEnv renN x (freshN + body.numBinders)) renS symN freshS hc
                simp only [updateEnv, hne, ↓reduceIte] at ih
                exact Nat.le_trans ih (Nat.le_trans (Nat.le_max_left _ _)
                  (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
              · have ih := adaptH0VarsCore_usedFreeNumVar_le φ₁ φ₂
                  (updateEnv renN x (freshN + body.numBinders)) renS freshN
                  (cond.mapVars (updateEnv renN x (freshN + body.numBinders)) renS symN freshS).2.1
                  (cond.mapVars (updateEnv renN x (freshN + body.numBinders)) renS symN freshS).2.2
                  body u hsame hb
                simp only [updateEnv, hne, ↓reduceIte] at ih
                exact Nat.le_trans ih (Nat.le_trans (Nat.le_max_right _ _)
                  (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
        | letStr Z g body =>
            simp only [Bool.or_eq_true] at hu
            dsimp only [HVal0.maxVar]
            rcases hu with hg | hb
            · exact Nat.le_trans (symStr0_mapVars_free_le u g renN renS symN freshS hg)
                (Nat.le_max_left _ _)
            · exact Nat.le_trans (adaptH0VarsCore_usedFreeNumVar_le φ₁ φ₂ renN
                  (updateEnv renS Z (g.mapVars renN renS symN freshS).2.2) freshN
                  (g.mapVars renN renS symN freshS).2.1
                  ((g.mapVars renN renS symN freshS).2.2 + 1) body u hsame hb)
                (Nat.le_max_right _ _)
        | pair ha hb =>
            cases φ₁ <;> cases φ₂ <;> first | (exact False.elim hsame) | (cases hu) | skip
            · exact adaptH0VarsCore_usedFreeNumVar_le _ _ renN renS freshN symN freshS
                (HVal0.pair ha hb) u hsame hu
            all_goals
              simp only [Bool.or_eq_true] at hu
              dsimp only [HVal0.maxVar]
              rcases hu with h1 | h2
              · exact Nat.le_trans (adaptH0VarsCore_usedFreeNumVar_le _ _ renN renS freshN symN freshS
                    ha u hsame.1 h1) (Nat.le_max_left _ _)
              · exact Nat.le_trans (adaptH0VarsCore_usedFreeNumVar_le _ _ renN renS
                    (freshN + ha.numBinders) _ _ hb u hsame.2 h2) (Nat.le_max_right _ _)
        | num n r =>
            cases φ₁ <;> cases φ₂ <;> first | (exact False.elim hsame) | (cases hu) | skip
            · exact adaptH0VarsCore_usedFreeNumVar_le _ _ renN renS freshN symN freshS
                (HVal0.num n r) u hsame hu
            all_goals
              rename_i x₁ _ ψ₁ x₂ _ ψ₂
              simp only [Bool.or_eq_true] at hu
              dsimp only [HVal0.maxVar]
              rcases hu with hn | hr
              · exact Nat.le_trans (symNum0_mapVars_free_le u n renN renS symN freshS hn)
                  (Nat.le_max_left _ _)
              · exact Nat.le_trans (adaptH0VarsCore_usedFreeNumVar_le
                    (ψ₁.substNum x₁ (.var (max x₁ (max ψ₁.maxNumVar r.maxVar) + 1)))
                    (ψ₂.substNum x₂ (.var (max x₂ (max ψ₂.maxNumVar (max freshN symN)) + 1)))
                    renN renS freshN (n.mapVars renN renS symN freshS).2.1
                    (n.mapVars renN renS symN freshS).2.2
                    r u (sameStrBinders_substNum_var_congr _ _ _ _ hsame)
                    (usedFreeNumVar_substNum_var_irrel x₁ x₁ (ψ₁.maxNumVar + 1)
                      (max x₁ (max ψ₁.maxNumVar r.maxVar) + 1) u ψ₁ r hr))
                  (Nat.le_max_right _ _)
        | str g r =>
            cases φ₁ <;> cases φ₂ <;> first | (exact False.elim hsame) | (cases hu) | skip
            · exact adaptH0VarsCore_usedFreeNumVar_le _ _ renN renS freshN symN freshS
                (HVal0.str g r) u hsame hu
            all_goals
              rename_i X₁ t₁ ψ₁ X₂ t₂ ψ₂
              simp only [Bool.or_eq_true] at hu
              dsimp only [HVal0.maxVar]
              rcases hu with hg | hr
              · exact Nat.le_trans (symStr0_mapVars_free_le u g renN renS symN (freshS + 1) hg)
                  (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
              · exact Nat.le_trans (adaptH0VarsCore_usedFreeNumVar_le ψ₁ ψ₂ renN _ freshN _ _
                    r u hsame hr)
                  (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        | lamBAll z body =>
            cases φ₁ <;> cases φ₂ <;> first | (exact False.elim hsame) | (cases hu) | skip
            · exact adaptH0VarsCore_usedFreeNumVar_le _ _ renN renS freshN symN freshS
                (HVal0.lamBAll z body) u hsame hu
            all_goals
              rename_i x₁ _ ψ₁ x₂ _ ψ₂
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
              dsimp only [HVal0.maxVar]
              have ih := adaptH0VarsCore_usedFreeNumVar_le
                (ψ₁.substNum x₁ (.var z))
                (ψ₂.substNum x₂ (.var (freshN + body.numBinders)))
                (updateEnv renN z (freshN + body.numBinders)) renS freshN symN freshS
                body u (sameStrBinders_substNum_var_congr _ _ _ _ hsame)
                (usedFreeNumVar_substNum_var_irrel x₁ x₁ (ψ₁.maxNumVar + 1) z u ψ₁ body hu.2)
              simp only [updateEnv, hu.1, ↓reduceIte] at ih
              exact Nat.le_trans ih (Nat.le_max_right _ _)
termination_by φ₁ _ _ _ _ _ _ h => (φ₁.astDepth, sizeOf h)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; decreasing_tactic)
    | (apply Prod.Lex.left; simp_all [SOFormula.astDepth, astDepth_substNum']; try omega)

/-- String variables free in `HVal0` expressions along active non-`Σ^B_0` paths of `φ`. -/
def HVal0.usedFreeStrVar (φ : SOFormula) (W : Nat) (h : HVal0) : Bool :=
  if hasNoStrQuant φ then false
  else match h with
  | HVal0.unit => false
  | HVal0.ite c a b => c.hasFreeStrVar W || a.usedFreeStrVar φ W || b.usedFreeStrVar φ W
  | HVal0.letNum _ n body => n.hasFreeStrVar W || body.usedFreeStrVar φ W
  | HVal0.letMin _ t cond body =>
      t.hasStrVar W || cond.hasFreeStrVar W || body.usedFreeStrVar φ W
  | HVal0.letStr Z g body => g.hasFreeStrVar W || (decide (W ≠ Z) && body.usedFreeStrVar φ W)
  | HVal0.pair ha hb =>
      match φ with
      | .neg ψ => (HVal0.pair ha hb).usedFreeStrVar ψ W
      | .and a b | .or a b | .imp a b => ha.usedFreeStrVar a W || hb.usedFreeStrVar b W
      | _ => false
  | HVal0.num n r =>
      match φ with
      | .neg ψ => (HVal0.num n r).usedFreeStrVar ψ W
      | .bAll x _ ψ | .bEx x _ ψ =>
          let v := max x (max ψ.maxNumVar r.maxVar) + 1
          n.hasFreeStrVar W || r.usedFreeStrVar (ψ.substNum x (.var v)) W
      | _ => false
  | HVal0.str g r =>
      match φ with
      | .neg ψ => (HVal0.str g r).usedFreeStrVar ψ W
      | .exStr X _ ψ | .allStr X _ ψ =>
          g.hasFreeStrVar W || (decide (W ≠ X) && r.usedFreeStrVar ψ W)
      | _ => false
  | HVal0.lamBAll z body =>
      match φ with
      | .neg ψ => (HVal0.lamBAll z body).usedFreeStrVar ψ W
      | .bAll x _ ψ | .bEx x _ ψ => body.usedFreeStrVar (ψ.substNum x (.var z)) W
      | _ => false
termination_by (φ.astDepth, sizeOf h)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; decreasing_tactic)
    | (apply Prod.Lex.left; simp [SOFormula.astDepth, astDepth_substNum']; try omega)

/-- Any used free string variable of `h` under `φ` is bounded by `h.maxStrVar`. -/
theorem usedFreeStrVar_le_maxStrVar (W : Nat) :
    ∀ (φ : SOFormula) (h : HVal0), h.usedFreeStrVar φ W = true → W ≤ h.maxStrVar
  | φ, h, hu => by
      rw [HVal0.usedFreeStrVar.eq_def] at hu
      split at hu
      · cases hu
      · cases h with
        | unit => cases hu
        | ite c a b =>
            simp only [Bool.or_eq_true] at hu
            dsimp only [HVal0.maxStrVar]
            rcases hu with (hc | ha) | hb
            · exact Nat.le_trans (symBool0_hasFreeStrVar_le_maxStrVar W c hc) (Nat.le_max_left _ _)
            · exact Nat.le_trans (usedFreeStrVar_le_maxStrVar W φ a ha)
                (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
            · exact Nat.le_trans (usedFreeStrVar_le_maxStrVar W φ b hb)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        | letNum _ n body =>
            simp only [Bool.or_eq_true] at hu
            dsimp only [HVal0.maxStrVar]
            rcases hu with hn | hb
            · exact Nat.le_trans (symNum0_hasFreeStrVar_le_maxStrVar W n hn) (Nat.le_max_left _ _)
            · exact Nat.le_trans (usedFreeStrVar_le_maxStrVar W φ body hb) (Nat.le_max_right _ _)
        | letMin _ t cond body =>
            simp only [Bool.or_eq_true] at hu
            dsimp only [HVal0.maxStrVar]
            rcases hu with (ht | hc) | hb
            · exact Nat.le_trans (numTerm_hasStrVar_le_maxStrVar ht) (Nat.le_max_left _ _)
            · exact Nat.le_trans (symBool0_hasFreeStrVar_le_maxStrVar W cond hc)
                (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
            · exact Nat.le_trans (usedFreeStrVar_le_maxStrVar W φ body hb)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        | letStr _ g body =>
            simp only [Bool.or_eq_true, Bool.and_eq_true] at hu
            dsimp only [HVal0.maxStrVar]
            rcases hu with hg | ⟨_, hb⟩
            · exact Nat.le_trans (symStr0_hasFreeStrVar_le_maxStrVar W g hg)
                (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
            · exact Nat.le_trans (usedFreeStrVar_le_maxStrVar W φ body hb)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        | pair ha hb =>
            cases φ <;> try cases hu
            · exact usedFreeStrVar_le_maxStrVar W _ (HVal0.pair ha hb) hu
            all_goals
              simp only [Bool.or_eq_true] at hu
              dsimp only [HVal0.maxStrVar]
              rcases hu with h1 | h2
              · exact Nat.le_trans (usedFreeStrVar_le_maxStrVar W _ ha h1) (Nat.le_max_left _ _)
              · exact Nat.le_trans (usedFreeStrVar_le_maxStrVar W _ hb h2) (Nat.le_max_right _ _)
        | num n r =>
            cases φ <;> try cases hu
            · exact usedFreeStrVar_le_maxStrVar W _ (HVal0.num n r) hu
            all_goals
              simp only [Bool.or_eq_true] at hu
              dsimp only [HVal0.maxStrVar]
              rcases hu with hn | hr
              · exact Nat.le_trans (symNum0_hasFreeStrVar_le_maxStrVar W n hn) (Nat.le_max_left _ _)
              · exact Nat.le_trans (usedFreeStrVar_le_maxStrVar W _ r hr) (Nat.le_max_right _ _)
        | str g r =>
            cases φ <;> try cases hu
            · exact usedFreeStrVar_le_maxStrVar W _ (HVal0.str g r) hu
            all_goals
              simp only [Bool.or_eq_true, Bool.and_eq_true] at hu
              dsimp only [HVal0.maxStrVar]
              rcases hu with hg | ⟨_, hr⟩
              · exact Nat.le_trans (symStr0_hasFreeStrVar_le_maxStrVar W g hg) (Nat.le_max_left _ _)
              · exact Nat.le_trans (usedFreeStrVar_le_maxStrVar W _ r hr) (Nat.le_max_right _ _)
        | lamBAll z body =>
            cases φ <;> try cases hu
            · exact usedFreeStrVar_le_maxStrVar W _ (HVal0.lamBAll z body) hu
            all_goals
              exact usedFreeStrVar_le_maxStrVar W _ body hu
termination_by φ h _ => (φ.astDepth, sizeOf h)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; decreasing_tactic)
    | (apply Prod.Lex.left; simp_all [SOFormula.astDepth, astDepth_substNum']; try omega)

/-- Formula relation implies agreement of quantifier shapes above `Σ^B_0` leaves. -/
theorem formulaRel_sameStrBinders {ρ₁ ρ₂ : Nat → Nat} {σ₁ σ₂ : Nat → Word}
    {φ₁ φ₂ : SOFormula} (h : FormulaRel ρ₁ ρ₂ σ₁ σ₂ φ₁ φ₂) : SameStrBinders φ₁ φ₂ := by
  induction φ₁ generalizing ρ₁ ρ₂ σ₁ σ₂ φ₂ with
  | s0 _ => cases φ₂ with | s0 _ => trivial | _ => exact False.elim h
  | neg _ ih => cases φ₂ with | neg _ => exact ih h | _ => exact False.elim h
  | and _ _ iha ihb | or _ _ iha ihb | imp _ _ iha ihb =>
      cases φ₂ <;> first | exact False.elim h | exact ⟨iha h.1, ihb h.2⟩
  | bAll _ _ _ ih | bEx _ _ _ ih =>
      cases φ₂ <;> first | exact False.elim h | exact ih (h.2 0)
  | exStr _ _ _ ih | allStr _ _ _ ih =>
      cases φ₂ <;> first | exact False.elim h | exact ih (h.2 [])

/-- Left-child bound for `SOFormula.strCap` inside binary connectives. -/
theorem soStrCap_bin_left (a b : SOFormula) :
    a.strCap ≤ max a.maxStrVar b.maxStrVar + 2 * (a.bAllCount + b.bAllCount) *
      (a.strQuantCount + b.strQuantCount) := by
  dsimp only [SOFormula.strCap]
  have h1 : a.maxStrVar ≤ max a.maxStrVar b.maxStrVar := Nat.le_max_left _ _
  have h2 : 2 * a.bAllCount * a.strQuantCount ≤
      2 * (a.bAllCount + b.bAllCount) * (a.strQuantCount + b.strQuantCount) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  omega

/-- Right-child bound for `SOFormula.strCap` inside binary connectives. -/
theorem soStrCap_bin_right (a b : SOFormula) :
    b.strCap ≤ max a.maxStrVar b.maxStrVar + 2 * (a.bAllCount + b.bAllCount) *
      (a.strQuantCount + b.strQuantCount) := by
  dsimp only [SOFormula.strCap]
  have h1 : b.maxStrVar ≤ max a.maxStrVar b.maxStrVar := Nat.le_max_right _ _
  have h2 : 2 * b.bAllCount * b.strQuantCount ≤
      2 * (a.bAllCount + b.bAllCount) * (a.strQuantCount + b.strQuantCount) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)) (Nat.le_add_left _ _)
  omega

/-- Body bound for `SOFormula.strCap` inside `exStr`. -/
theorem soStrCap_exStr_child (X : Nat) (t : NumTerm) (ψ : SOFormula) :
    ψ.strCap ≤ (SOFormula.exStr X t ψ).strCap := by
  dsimp only [SOFormula.strCap, SOFormula.maxStrVar, SOFormula.bAllCount, SOFormula.strQuantCount]
  have h1 : ψ.maxStrVar ≤ max X (max (numTermMaxStrVar t) ψ.maxStrVar) :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have h2 : 2 * ψ.bAllCount * ψ.strQuantCount ≤ 2 * ψ.bAllCount * (ψ.strQuantCount + 1) :=
    Nat.mul_le_mul_left _ (Nat.le_succ _)
  omega

/-- Body bound for `SOFormula.strCap` inside `allStr`. -/
theorem soStrCap_allStr_child (X : Nat) (t : NumTerm) (ψ : SOFormula) :
    ψ.strCap ≤ (SOFormula.allStr X t ψ).strCap := by
  dsimp only [SOFormula.strCap, SOFormula.maxStrVar, SOFormula.bAllCount, SOFormula.strQuantCount]
  have h1 : ψ.maxStrVar ≤ max X (max (numTermMaxStrVar t) ψ.maxStrVar) :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have h2 : 2 * ψ.bAllCount * ψ.strQuantCount ≤ 2 * ψ.bAllCount * (ψ.strQuantCount + 1) :=
    Nat.mul_le_mul_left _ (Nat.le_succ _)
  omega

/-- Eliminates `hasAnyNumVar u = false` on a `bAll` formula. -/
theorem soHasAnyNumVar_bAll_elim {u x : Nat} {b : NumTerm} {ψ : SOFormula}
    (h : (SOFormula.bAll x b ψ).hasAnyNumVar u = false) :
    u ≠ x ∧ numTermHasVar u b = false ∧ ψ.hasAnyNumVar u = false := by
  simp only [SOFormula.hasAnyNumVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
  exact ⟨Ne.symm h.1.1, h.1.2, h.2⟩

/-- Eliminates `hasAnyNumVar u = false` on a `bEx` formula. -/
theorem soHasAnyNumVar_bEx_elim {u x : Nat} {b : NumTerm} {ψ : SOFormula}
    (h : (SOFormula.bEx x b ψ).hasAnyNumVar u = false) :
    u ≠ x ∧ numTermHasVar u b = false ∧ ψ.hasAnyNumVar u = false := by
  simp only [SOFormula.hasAnyNumVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
  exact ⟨Ne.symm h.1.1, h.1.2, h.2⟩

/-- Bounds `HVal0.binderBound` by `h.maxVar + 1`. -/
theorem hVal0_binderBound_le_maxVar_succ (h : HVal0) : h.binderBound ≤ h.maxVar + 1 :=
  hVal0_binderBound_le fun _ hu => Nat.lt_succ_of_le (hVal0_hasBinderNumVar_le_maxVar hu)

/-- Base `checkH0` agreement when `φ₁` has no string quantifiers (`hasNoStrQuant φ₁ = true`). -/
theorem checkH0_noStr_eq (pol : Bool) {φ₁ φ₂ : SOFormula} {ρ₁ ρ₂ : Nat → Nat}
    {σ₁ σ₂ : Nat → Word} (hns : hasNoStrQuant φ₁ = true) (hrel : FormulaRel ρ₁ ρ₂ σ₁ σ₂ φ₁ φ₂) :
    evalSymBool0 ρ₁ σ₁ (if pol then .form φ₁.toSigmaB0 else .not (.form φ₁.toSigmaB0)) =
      evalSymBool0 ρ₂ σ₂ (if pol then .form φ₂.toSigmaB0 else .not (.form φ₂.toSigmaB0)) := by
  have hns2 : hasNoStrQuant φ₂ = true := (formulaRel_hasNoStrQuant hrel).symm.trans hns
  have hev := formulaRel_evalSOBool hrel
  cases pol <;>
    simp only [↓reduceIte, Bool.false_eq_true, evalSymBool0,
      satSigmaB0_toSigmaB0 φ₁ ρ₁ σ₁ hns, satSigmaB0_toSigmaB0 φ₂ ρ₂ σ₂ hns2, hev]

/-- Simultaneous fresh-variable substitution `FormulaRel` transport for both sides. -/
theorem formulaRel_substNum_var_both {x₁ x₂ v₁ v₂ m : Nat}
    {ψ₁ ψ₂ : SOFormula} {ρ₁ ρ₂ : Nat → Nat} {σ₁ σ₂ : Nat → Word}
    (hv₁ : ψ₁.maxNumVar < v₁) (hv₂ : ψ₂.maxNumVar < v₂)
    (hb : FormulaRel (updateEnv ρ₁ x₁ m) (updateEnv ρ₂ x₂ m) σ₁ σ₂ ψ₁ ψ₂) :
    FormulaRel (updateEnv ρ₁ v₁ m) (updateEnv ρ₂ v₂ m) σ₁ σ₂
      (ψ₁.substNum x₁ (.var v₁)) (ψ₂.substNum x₂ (.var v₂)) := by
  have h1 := formulaRel_substNum_left x₁ (.var v₁) ψ₁ (updateEnv ρ₁ v₁ m) σ₁
  simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same] at h1
  have hbL := formulaRel_updateNum_unused_left v₁ m
    (soHasFreeNumVar_false_of_hasAnyNumVar_false ψ₁ (soHasAnyNumVar_of_gt ψ₁ hv₁)) hb
  have hcomm1 : updateEnv (updateEnv ρ₁ x₁ m) v₁ m = updateEnv (updateEnv ρ₁ v₁ m) x₁ m := by
    funext y
    by_cases hy1 : y = x₁ <;> by_cases hy2 : y = v₁ <;> simp [updateEnv, hy1, hy2]
  rw [hcomm1] at hbL
  have h12 := formulaRel_trans h1 hbL
  have h2 := formulaRel_substNum_right x₂ (.var v₂) ψ₂ (updateEnv ρ₂ v₂ m) σ₂
  simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same] at h2
  have h12R := formulaRel_updateNum_unused_right v₂ m
    (soHasFreeNumVar_false_of_hasAnyNumVar_false ψ₂ (soHasAnyNumVar_of_gt ψ₂ hv₂)) h12
  have hcomm2 : updateEnv (updateEnv ρ₂ x₂ m) v₂ m = updateEnv (updateEnv ρ₂ v₂ m) x₂ m := by
    funext y
    by_cases hy1 : y = x₂ <;> by_cases hy2 : y = v₂ <;> simp [updateEnv, hy1, hy2]
  rw [hcomm2] at h12R
  exact formulaRel_trans h12R h2

end PNP.SecondOrderPHHierarchy
