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
  | .neg φ₁, .neg φ₂, .neg φ₃, h1, h2 => sameStrBinders_trans (φ₁ := φ₁) (φ₂ := φ₂) (φ₃ := φ₃) h1 h2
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
  | s0 _ | exStr _ _ _ | allStr _ _ _ => cases φ₂ <;> first | rfl | exact False.elim h
  | neg _ ih => cases φ₂ with | neg ψ₂ => exact ih (φ₂ := ψ₂) h | _ => exact False.elim h
  | bAll _ _ _ ih => cases φ₂ with | bAll _ _ ψ₂ => exact ih (φ₂ := ψ₂) h | _ => exact False.elim h
  | bEx _ _ _ ih => cases φ₂ with | bEx _ _ ψ₂ => exact ih (φ₂ := ψ₂) h | _ => exact False.elim h
  | and _ _ iha ihb | or _ _ iha ihb | imp _ _ iha ihb =>
      cases φ₂ <;> first | exact False.elim h | (dsimp only [hasNoStrQuant]; rw [iha h.1, ihb h.2])

private theorem le_maxL {a b c : Nat} (h : a ≤ b) : a ≤ max b c := Nat.le_trans h (Nat.le_max_left _ _)
private theorem le_maxR {a b c : Nat} (h : a ≤ c) : a ≤ max b c := Nat.le_trans h (Nat.le_max_right _ _)
private theorem le_maxRL {a b c d : Nat} (h : a ≤ c) : a ≤ max b (max c d) := le_maxR (le_maxL h)
private theorem le_maxRR {a b c d : Nat} (h : a ≤ d) : a ≤ max b (max c d) := le_maxR (le_maxR h)
private theorem borL {a b : Bool} (h : (a || b) = false) : a = false := (Bool.or_eq_false_iff.mp h).1
private theorem borR {a b : Bool} (h : (a || b) = false) : b = false := (Bool.or_eq_false_iff.mp h).2
private theorem if_ne_true {a b : Nat} {c : Bool} (h : (if a = b then false else c) = true) : c = true := by
  split at h
  · cases h
  · exact h
private theorem or2_max {a b c : Nat} {p q : Bool} (h : (p || q) = true)
    (f : p = true → a ≤ b) (g : q = true → a ≤ c) : a ≤ max b c := by
  rcases (Bool.or_eq_true _ _).mp h with h1 | h2
  · exact le_maxL (f h1)
  · exact le_maxR (g h2)
private theorem or3_max {a b c d : Nat} {p q r : Bool} (h : (p || q || r) = true)
    (f1 : p = true → a ≤ b) (f2 : q = true → a ≤ c) (f3 : r = true → a ≤ d) : a ≤ max b (max c d) := by
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | h3
  · exact le_maxL (f1 h1)
  · exact le_maxRL (f2 h2)
  · exact le_maxRR (f3 h3)
private theorem updateEnv_ne_le {f : Nat → Nat} {x v u m : Nat} (hne : u ≠ x)
    (h : updateEnv f x v u ≤ m) : f u ≤ m := by
  dsimp only [updateEnv] at h; split at h <;> first | exact absurd ‹_› hne | exact h
private theorem str_fresh_false {f : Nat → Bool} {a b s : Nat}
    (hl : ∀ W, f W = true → b ≤ W ∧ W < s) (hlt : a < b) : f a = false := by
  cases hq : f a with | false => rfl | true => exact absurd (hl a hq).1 (Nat.not_le_of_gt hlt)

local macro "cf2r" x:ident h:ident : tactic => `(tactic| (cases $x:ident <;> first | exact False.elim $h:ident | rfl))
local macro "cf2" x:ident h:ident t:tacticSeq : tactic =>
  `(tactic| (cases $x:ident <;> first | exact False.elim $h:ident | ($t)))
local macro "borAt" f:ident h:ident : tactic => `(tactic| simp only [$f:ident, Bool.or_eq_true] at $h:ident)
local macro "borOr" h:ident : tactic => `(tactic| simp only [Bool.or_eq_true] at $h:ident)
local macro "hN_neg" hN:ident : tactic => `(tactic| (simp only [SOFormula.astDepth] at $hN:ident; omega))
local macro "hN_c" c:ident hN:ident : tactic =>
  `(tactic| (simp only [SOFormula.astDepth, $c:ident] at $hN:ident ⊢; omega))

private theorem numTermHasVar_le_maxVar' {x : Nat} :
    ∀ {t : NumTerm}, numTermHasVar x t = true → x ≤ t.maxVar
  | .var y, h => by simp only [numTermHasVar, decide_eq_true_eq] at h; subst h; simp [NumTerm.maxVar]
  | .add a b, h | .mul a b, h => by
      simp only [numTermHasVar, Bool.or_eq_true] at h
      rcases h with ha | hb
      · exact le_maxL (numTermHasVar_le_maxVar' ha)
      · exact le_maxR (numTermHasVar_le_maxVar' hb)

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

private theorem hval0_sizeOf_pos (h : HVal0) : 0 < sizeOf h := by
  cases h <;> simp only [HVal0.unit.sizeOf_spec, HVal0.pair.sizeOf_spec, HVal0.num.sizeOf_spec,
    HVal0.str.sizeOf_spec, HVal0.ite.sizeOf_spec, HVal0.letNum.sizeOf_spec,
    HVal0.letMin.sizeOf_spec, HVal0.letStr.sizeOf_spec, HVal0.lamBAll.sizeOf_spec] <;> omega

private theorem and2_eq_true {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by rw [ha, hb]; rfl
private theorem and3_eq_true {a b c : Bool} (ha : a = true) (hb : b = true) (hc : c = true) :
    (a && b && c) = true := by rw [ha, hb, hc]; rfl

private theorem bnum_pair {f n1 n2 u : Nat} {h1 h2 : Bool} (hh : (h1 || h2) = true)
    (p1 : h1 = true → f ≤ u ∧ u < f + n1) (p2 : h2 = true → f + n1 ≤ u ∧ u < f + n1 + n2) :
    f ≤ u ∧ u < f + (n1 + n2) := by
  rcases (Bool.or_eq_true _ _).mp hh with ha | hb
  · exact ⟨(p1 ha).1, Nat.lt_of_lt_of_le (p1 ha).2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩
  · exact ⟨Nat.le_trans (Nat.le_add_right _ _) (p2 hb).1,
      Nat.lt_of_lt_of_le (p2 hb).2 (Nat.le_of_eq (Nat.add_assoc _ _ _))⟩

private theorem bnum_bind {f n u : Nat} {hb : Bool} (hh : (decide (f + n = u) || hb) = true)
    (p : hb = true → f ≤ u ∧ u < f + n) : f ≤ u ∧ u < f + (n + 1) := by
  rcases (Bool.or_eq_true _ _).mp hh with h1 | h2
  · have h1 := of_decide_eq_true h1; subst h1; exact ⟨Nat.le_add_right _ _, Nat.lt_succ_self _⟩
  · exact ⟨(p h2).1, Nat.lt_succ_of_lt (p h2).2⟩

private theorem bstr_join {f s1 s2 W : Nat} {h1 h2 : Bool} (hh : (h1 || h2) = true)
    (hs1 : f ≤ s1) (hs2 : s1 ≤ s2)
    (p1 : h1 = true → f ≤ W ∧ W < s1) (p2 : h2 = true → s1 ≤ W ∧ W < s2) :
    f ≤ W ∧ W < s2 := by
  rcases (Bool.or_eq_true _ _).mp hh with ha | hb
  · exact ⟨(p1 ha).1, Nat.lt_of_lt_of_le (p1 ha).2 hs2⟩
  · exact ⟨Nat.le_trans hs1 (p2 hb).1, (p2 hb).2⟩

private abbrev sNum1 (x : Nat) (ψ : SOFormula) (r : HVal0) : SOFormula :=
  ψ.substNum x (.var (max x (max ψ.maxNumVar r.maxVar) + 1))

private abbrev sNum2 (x : Nat) (ψ : SOFormula) (freshN symN : Nat) : SOFormula :=
  ψ.substNum x (.var (max x (max ψ.maxNumVar (max freshN symN)) + 1))

private theorem usedFreeNumVar_congr_shape_aux :
    ∀ (N : Nat) {φ₁ φ₂ : SOFormula} {u : Nat} {h : HVal0},
      φ₁.astDepth + sizeOf h ≤ N →
      SameStrBinders φ₁ φ₂ → h.usedFreeNumVar φ₁ u = h.usedFreeNumVar φ₂ u
  | 0, _, _, _, h, hN, _ => by have := hval0_sizeOf_pos h; omega
  | N + 1, φ₁, φ₂, u, h, hN, hs => by
      rw [HVal0.usedFreeNumVar.eq_def, HVal0.usedFreeNumVar.eq_def (φ := φ₂)]
      by_cases hnq : hasNoStrQuant φ₁ = true
      · simp only [hnq, (sameStrBinders_hasNoStrQuant hs).symm.trans hnq, ↓reduceIte]
      · have hnq1 : hasNoStrQuant φ₁ = false := Bool.eq_false_iff.mpr hnq
        simp only [hnq1, (sameStrBinders_hasNoStrQuant hs).symm.trans hnq1, Bool.false_eq_true, ↓reduceIte]
        cases h with
        | unit => rfl
        | ite c a b =>
            dsimp only; simp only [HVal0.ite.sizeOf_spec] at hN
            rw [usedFreeNumVar_congr_shape_aux N (by omega) hs, usedFreeNumVar_congr_shape_aux N (by omega) hs]
        | letNum x n body =>
            dsimp only; simp only [HVal0.letNum.sizeOf_spec] at hN
            rw [usedFreeNumVar_congr_shape_aux N (by omega) hs]
        | letMin x t cond body =>
            dsimp only; simp only [HVal0.letMin.sizeOf_spec] at hN
            rw [usedFreeNumVar_congr_shape_aux N (by omega) hs]
        | letStr Z g body =>
            dsimp only; simp only [HVal0.letStr.sizeOf_spec] at hN
            rw [usedFreeNumVar_congr_shape_aux N (by omega) hs]
        | pair ha hb =>
            dsimp only
            cases φ₁ with
            | neg ψ₁ => cf2 φ₂ hs (exact usedFreeNumVar_congr_shape_aux N (by hN_neg hN) hs)
            | and a₁ b₁ | or a₁ b₁ | imp a₁ b₁ =>
                cf2 φ₂ hs (
                  simp only [HVal0.pair.sizeOf_spec, SOFormula.astDepth] at hN
                  exact congrArg₂ (· || ·) (usedFreeNumVar_congr_shape_aux N (by omega) hs.1)
                    (usedFreeNumVar_congr_shape_aux N (by omega) hs.2))
            | _ => cf2r φ₂ hs
        | num n r =>
            dsimp only
            cases φ₁ with
            | neg ψ₁ => cf2 φ₂ hs (exact usedFreeNumVar_congr_shape_aux N (by hN_neg hN) hs)
            | bAll x₁ _ ψ₁ | bEx x₁ _ ψ₁ =>
                cf2 φ₂ hs (
                  simp only [HVal0.num.sizeOf_spec, SOFormula.astDepth] at hN
                  exact congrArg (n.hasFreeNumVar u || ·) (usedFreeNumVar_congr_shape_aux N
                    (by rw [astDepth_substNum']; omega) (sameStrBinders_substNum_var_congr _ _ _ _ hs)))
            | _ => cf2r φ₂ hs
        | str g r =>
            dsimp only
            cases φ₁ with
            | neg ψ₁ => cf2 φ₂ hs (exact usedFreeNumVar_congr_shape_aux N (by hN_neg hN) hs)
            | exStr _ _ ψ₁ | allStr _ _ ψ₁ =>
                cf2 φ₂ hs (
                  simp only [HVal0.str.sizeOf_spec, SOFormula.astDepth] at hN
                  exact congrArg (g.hasFreeNumVar u || ·) (usedFreeNumVar_congr_shape_aux N (by omega) hs))
            | _ => cf2r φ₂ hs
        | lamBAll z body =>
            dsimp only
            cases φ₁ with
            | neg ψ₁ => cf2 φ₂ hs (exact usedFreeNumVar_congr_shape_aux N (by hN_neg hN) hs)
            | bAll x₁ _ ψ₁ | bEx x₁ _ ψ₁ =>
                cf2 φ₂ hs (
                  simp only [HVal0.lamBAll.sizeOf_spec, SOFormula.astDepth] at hN
                  exact congrArg (decide (u ≠ z) && ·) (usedFreeNumVar_congr_shape_aux N
                    (by rw [astDepth_substNum']; omega) (sameStrBinders_substNum_var_congr _ _ _ _ hs)))
            | _ => cf2r φ₂ hs

private theorem usedFreeNumVar_congr_shape :
    ∀ {φ₁ φ₂ : SOFormula} (u : Nat) (h : HVal0),
      SameStrBinders φ₁ φ₂ → h.usedFreeNumVar φ₁ u = h.usedFreeNumVar φ₂ u
  | φ₁, _, _, h, hs => usedFreeNumVar_congr_shape_aux (φ₁.astDepth + sizeOf h) le_rfl hs

private theorem usedFreeNumVar_le_maxVar_aux :
    ∀ (N : Nat) {φ : SOFormula} {u : Nat} {h : HVal0},
      φ.astDepth + sizeOf h ≤ N → h.usedFreeNumVar φ u = true → u ≤ h.maxVar
  | 0, _, _, h, hN, _ => by have := hval0_sizeOf_pos h; omega
  | N + 1, φ, u, h, hN, hu => by
      rw [HVal0.usedFreeNumVar.eq_def] at hu
      by_cases hnq : hasNoStrQuant φ = true
      · simp only [hnq, ↓reduceIte] at hu; cases hu
      · simp only [Bool.eq_false_iff.mpr hnq, Bool.false_eq_true, ↓reduceIte] at hu
        cases h with
        | unit => cases hu
        | ite c a b =>
            dsimp only [HVal0.maxVar]; simp only [HVal0.ite.sizeOf_spec] at hN
            exact or3_max hu (symBool0_hasFreeNumVar_le_maxVar c)
              (usedFreeNumVar_le_maxVar_aux N (h := a) (by omega))
              (usedFreeNumVar_le_maxVar_aux N (h := b) (by omega))
        | letNum _ n body =>
            dsimp only [HVal0.maxVar]; simp only [HVal0.letNum.sizeOf_spec] at hN
            exact le_maxR (or2_max hu (symNum0_hasFreeNumVar_le_maxVar n)
              fun h => usedFreeNumVar_le_maxVar_aux N (by omega) (Bool.and_eq_true _ _ |>.mp h).2)
        | letMin _ t cond body =>
            dsimp only [HVal0.maxVar]; simp only [HVal0.letMin.sizeOf_spec] at hN
            simp only [Bool.or_eq_true, Bool.and_eq_true] at hu
            rcases hu with ht | ⟨_, hc | hb⟩
            · exact le_maxRL (numTermHasVar_le_maxVar' ht)
            · exact le_maxR (le_maxRL (symBool0_hasFreeNumVar_le_maxVar cond hc))
            · exact le_maxR (le_maxRR (usedFreeNumVar_le_maxVar_aux N (by omega) hb))
        | letStr _ g body =>
            dsimp only [HVal0.maxVar]; simp only [HVal0.letStr.sizeOf_spec] at hN
            exact or2_max hu (symStr0_hasFreeNumVar_le_maxVar g)
              (usedFreeNumVar_le_maxVar_aux N (h := body) (by omega))
        | pair ha hb =>
            dsimp only [HVal0.maxVar]
            cases φ with
            | neg ψ => exact usedFreeNumVar_le_maxVar_aux N (by hN_neg hN) hu
            | and a b | or a b | imp a b =>
                simp only [HVal0.pair.sizeOf_spec, SOFormula.astDepth] at hN
                exact or2_max hu (usedFreeNumVar_le_maxVar_aux N (h := ha) (by omega))
                  (usedFreeNumVar_le_maxVar_aux N (h := hb) (by omega))
            | _ => cases hu
        | num n r =>
            dsimp only [HVal0.maxVar]
            cases φ with
            | neg ψ => exact usedFreeNumVar_le_maxVar_aux N (by hN_neg hN) hu
            | bAll x _ ψ | bEx x _ ψ =>
                simp only [HVal0.num.sizeOf_spec, SOFormula.astDepth] at hN
                exact or2_max hu (symNum0_hasFreeNumVar_le_maxVar n)
                  fun hr => usedFreeNumVar_le_maxVar_aux N (by rw [astDepth_substNum']; omega) hr
            | _ => cases hu
        | str g r =>
            dsimp only [HVal0.maxVar]
            cases φ with
            | neg ψ => exact usedFreeNumVar_le_maxVar_aux N (by hN_neg hN) hu
            | exStr _ _ ψ | allStr _ _ ψ =>
                simp only [HVal0.str.sizeOf_spec, SOFormula.astDepth] at hN
                exact or2_max hu (symStr0_hasFreeNumVar_le_maxVar g)
                  (usedFreeNumVar_le_maxVar_aux N (h := r) (by omega))
            | _ => cases hu
        | lamBAll z body =>
            dsimp only [HVal0.maxVar]
            cases φ with
            | neg ψ => exact usedFreeNumVar_le_maxVar_aux N (by hN_neg hN) hu
            | bAll x _ ψ | bEx x _ ψ =>
                simp only [HVal0.lamBAll.sizeOf_spec, SOFormula.astDepth] at hN
                have hd : (ψ.substNum x (.var (ψ.maxNumVar + 1))).astDepth + sizeOf body ≤ N := by
                  rw [astDepth_substNum']; omega
                exact le_maxR (usedFreeNumVar_le_maxVar_aux N hd (Bool.and_eq_true _ _ |>.mp hu).2)
            | _ => cases hu

/-- Every used free numeric variable of `h` under `φ` is bounded by `h.maxVar`. -/
theorem usedFreeNumVar_le_maxVar :
    ∀ {φ : SOFormula} {u : Nat} {h : HVal0},
      h.usedFreeNumVar φ u = true → u ≤ h.maxVar
  | φ, _, h, hu => usedFreeNumVar_le_maxVar_aux (φ.astDepth + sizeOf h) le_rfl hu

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

private abbrev BndLt (φ₁ φ₂ : SOFormula) (renN renS : Nat → Nat)
    (freshN symN freshS : Nat) (h : HVal0) (B : Nat) : Prop :=
  ∀ u, (adaptH0VarsCore φ₁ φ₂ renN renS freshN symN freshS h).1.hasBinderNumVar u = true → u < B

local macro "unfoldAC" h:ident : tactic =>
  `(tactic| (rw [adaptH0VarsCore.eq_def]; simp only [$h:ident, Bool.false_eq_true, ↓reduceIte]))

local macro "unfoldAC2" h:ident : tactic => `(tactic| (
  rw [adaptH0VarsCore.eq_def, adaptH0VarsCore.eq_def]
  try simp only [$h:ident, Bool.false_eq_true, ↓reduceIte]))

local macro "unfoldACAt" h:ident loc:ident : tactic => `(tactic| (
  try dsimp only [BndLt] at $loc:ident
  rw [adaptH0VarsCore.eq_def] at $loc:ident
  simp only [$h:ident, Bool.false_eq_true, ↓reduceIte] at $loc:ident))

local macro "prepCR" hnq:ident hlt:ident hsym:ident hN:ident c:ident : tactic => `(tactic| (
  unfoldACAt $hnq:ident $hlt:ident
  borAt HVal0.hasBinderNumVar $hlt:ident
  dsimp only [HVal0.numBinders] at $hsym:ident
  simp only [$c:ident] at $hN:ident
  unfoldAC2 $hnq:ident))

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
      exact or2_max h iha ihb
  | bAll z _ ψ ih | bEx z _ ψ ih =>
      dsimp only [SOFormula.hasBoundNumVar, SOFormula.maxNumVar] at h ⊢
      rcases Bool.or_eq_true _ _ |>.mp h with hz | hψ
      · simp only [decide_eq_true_eq] at hz; subst hz; exact Nat.le_max_left _ _
      · exact le_maxR (le_maxR (ih hψ))
  | exStr _ _ ψ ih | allStr _ _ ψ ih =>
      dsimp only [SOFormula.hasBoundNumVar, SOFormula.maxNumVar] at h ⊢
      exact le_maxR (ih h)

private theorem soHasBoundNumVar_substNum_gt (y₀ x v : Nat) :
    ∀ φ : SOFormula,
      (∀ w ≤ y₀, φ.hasBoundNumVar w = false) →
      ∀ w ≤ y₀, (φ.substNum x (.var v)).hasBoundNumVar w = false
  | .s0 _, _, _, _ => rfl
  | .neg φ, h, w, hw => soHasBoundNumVar_substNum_gt y₀ x v φ h w hw
  | .and a b, h, w, hw | .or a b, h, w, hw | .imp a b, h, w, hw => by
      dsimp only [SOFormula.substNum, SOFormula.hasBoundNumVar]; simp only [Bool.or_eq_false_iff]
      exact ⟨soHasBoundNumVar_substNum_gt y₀ x v a (fun u hu => borL (h u hu)) w hw,
        soHasBoundNumVar_substNum_gt y₀ x v b (fun u hu => borR (h u hu)) w hw⟩
  | .bAll z _ ψ, h, w, hw | .bEx z _ ψ, h, w, hw => by
      have hz : y₀ < z := Nat.lt_of_not_le fun hle => by have := h z hle; simp [SOFormula.hasBoundNumVar] at this
      have hψ : ∀ u ≤ y₀, ψ.hasBoundNumVar u = false := fun u hu => borR (h u hu)
      dsimp only [SOFormula.substNum]
      by_cases hxz : z = x
      · subst hxz
        simp only [↓reduceIte, SOFormula.hasBoundNumVar, decide_eq_false (by omega : z ≠ w), Bool.false_or]
        exact hψ w hw
      · simp only [hxz, ↓reduceIte]
        split <;> dsimp only [SOFormula.hasBoundNumVar]
        · rw [decide_eq_false (by omega), Bool.false_or, soHasBoundNumVar_substNumRaw]
          exact soHasBoundNumVar_freshen_lt w ψ _ id _ _ (by omega)
        · rw [decide_eq_false (by omega), Bool.false_or]
          exact soHasBoundNumVar_substNum_gt y₀ x v ψ hψ w hw
  | .exStr X _ ψ, h, w, hw | .allStr X _ ψ, h, w, hw => by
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
      rw [← ihp.1]; exact ⟨ihq.1, congrArg₂ SigmaB0Form.and ihp.2 ihq.2⟩
  | .or p q, next => by
      have ihp := sigmaB0MapStr_freshen rs rn p next
      have ihq := sigmaB0MapStr_freshen rs rn q (p.freshen rn next).2
      dsimp only [SigmaB0Form.freshen, sigmaB0MapStr]
      rw [← ihp.1]; exact ⟨ihq.1, congrArg₂ SigmaB0Form.or ihp.2 ihq.2⟩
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

private theorem ntms_sub (rs : Nat → Nat) (x v : Nat) (b : NumTerm) :
    numTermMaxStrVar (numTermMapStr rs (b.substNum x (.var v))) = numTermMaxStrVar (numTermMapStr rs b) := by
  rw [numTermMapStr_substNum_var, numTermMaxStrVar_substNum_var]

private theorem ntms_map (rs rn : Nat → Nat) (t : NumTerm) :
    numTermMaxStrVar (numTermMapStr rs (t.mapVar rn)) = numTermMaxStrVar (numTermMapStr rs t) := by
  rw [numTermMapStr_mapVar_comm, numTermMaxStrVar_mapVar]

private theorem sbms_sub (rs : Nat → Nat) (x v : Nat) (p : SigmaB0Form) :
    sigmaB0MaxStrVar (sigmaB0MapStr rs (p.substNum x (.var v))) = sigmaB0MaxStrVar (sigmaB0MapStr rs p) := by
  rw [sigmaB0MapStr_substNum_var, sigmaB0MaxStrVar_substNum_var]

private theorem sub_freshen_hb {w x v m s : Nat} {ψ : SOFormula} {rn : Nat → Nat} (hw : w < m) :
    (SOFormula.substNumRaw x (.var v) (ψ.freshen rn id m s).1).hasBoundNumVar w = false := by
  rw [soHasBoundNumVar_substNumRaw]; exact soHasBoundNumVar_freshen_lt w ψ rn id m s hw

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
        · exact ⟨fun _ hw => sub_freshen_hb (by omega),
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
  | s0 _ => cf2 φ₂ h (exact by simpa [SOFormula.maxStrVar, sigmaB0MapStr_id] using h id)
  | neg _ ih => cases φ₂ with | neg ψ₂ => exact ih ψ₂ h | _ => exact False.elim h
  | and _ _ iha ihb | or _ _ iha ihb | imp _ _ iha ihb =>
      cf2 φ₂ h (exact congrArg₂ max (iha _ h.1) (ihb _ h.2))
  | bAll _ _ _ ih | bEx _ _ _ ih =>
      cf2 φ₂ h (exact congrArg₂ max (by simpa [numTermMapStr_id] using h.1 id) (ih _ h.2))
  | exStr _ _ _ ih | allStr _ _ _ ih =>
      cf2 φ₂ h (exact congrArg₂ max h.1 (congrArg₂ max (by simpa [numTermMapStr_id] using h.2.1 id) (ih _ h.2.2)))

private theorem sameStrSkeleton_freshen_lockstep {φ₁ φ₂ : SOFormula}
    (renN₁ renN₂ renS : Nat → Nat) (nextN₁ nextN₂ nextS : Nat) (h : SameStrSkeleton φ₁ φ₂) :
    (φ₁.freshen renN₁ renS nextN₁ nextS).2.2 = (φ₂.freshen renN₂ renS nextN₂ nextS).2.2 ∧
    SameStrSkeleton (φ₁.freshen renN₁ renS nextN₁ nextS).1
      (φ₂.freshen renN₂ renS nextN₂ nextS).1 := by
  induction φ₁ generalizing φ₂ renN₁ renN₂ renS nextN₁ nextN₂ nextS with
  | s0 _ =>
      cf2 φ₂ h (
        dsimp only [SOFormula.freshen, SameStrSkeleton]
        refine ⟨rfl, fun rs => ?_⟩
        rw [(sigmaB0MapStr_freshen rs renN₁ (sigmaB0MapStr renS _) nextN₁).2,
          (sigmaB0MapStr_freshen rs renN₂ (sigmaB0MapStr renS _) nextN₂).2,
          sigmaB0MaxStrVar_freshen, sigmaB0MaxStrVar_freshen, sigmaB0MapStr_comp, sigmaB0MapStr_comp]
        exact h (rs ∘ renS))
  | neg _ ih => cf2 φ₂ h (exact ih renN₁ renN₂ renS nextN₁ nextN₂ nextS h)
  | and a₁ _ iha ihb | or a₁ _ iha ihb | imp a₁ _ iha ihb =>
      cf2 φ₂ h (
        rename_i a₂ _; dsimp only [SOFormula.freshen, SameStrSkeleton]
        have ha := iha renN₁ renN₂ renS nextN₁ nextN₂ nextS h.1
        have hb := ihb renN₁ renN₂ renS (a₁.freshen renN₁ renS nextN₁ nextS).2.1
          (a₂.freshen renN₂ renS nextN₂ nextS).2.1 (a₁.freshen renN₁ renS nextN₁ nextS).2.2 h.2
        rw [ha.1] at hb ⊢; exact ⟨hb.1, ⟨ha.2, hb.2⟩⟩)
  | bAll x₁ _ _ ih | bEx x₁ _ _ ih =>
      cf2 φ₂ h (
        rename_i x₂ _ _; dsimp only [SOFormula.freshen, SameStrSkeleton]
        have hψ := ih (updateEnv renN₁ x₁ nextN₁) (updateEnv renN₂ x₂ nextN₂)
          renS (nextN₁ + 1) (nextN₂ + 1) nextS h.2
        exact ⟨hψ.1,
          fun rs => by
            rw [ntms_map, ntms_map, numTermMapStr_comp, numTermMapStr_comp]; exact h.1 (rs ∘ renS),
          hψ.2⟩)
  | exStr X₁ _ _ ih | allStr X₁ _ _ ih =>
      cf2 φ₂ h (
        dsimp only [SOFormula.freshen, SameStrSkeleton]
        have hX : X₁ = _ := h.1; subst hX
        have hψ := ih renN₁ renN₂ (updateEnv renS X₁ nextS) nextN₁ nextN₂ (nextS + 1) h.2.2
        exact ⟨hψ.1, rfl,
          fun rs => by
            rw [ntms_map, ntms_map, numTermMapStr_comp, numTermMapStr_comp]; exact h.2.1 (rs ∘ renS),
          hψ.2⟩)

private theorem sameStrSkeleton_substNumRaw_var (x₁ x₂ v₁ v₂ : Nat) {φ₁ φ₂ : SOFormula}
    (h : SameStrSkeleton φ₁ φ₂) (hx1 : φ₁.hasBoundNumVar x₁ = false) (hx2 : φ₂.hasBoundNumVar x₂ = false) :
    SameStrSkeleton (φ₁.substNumRaw x₁ (.var v₁)) (φ₂.substNumRaw x₂ (.var v₂)) := by
  induction φ₁ generalizing φ₂ with
  | s0 _ => cf2 φ₂ h (intro rs; rw [sbms_sub, sbms_sub]; exact h rs)
  | neg _ ih => cf2 φ₂ h (exact ih h hx1 hx2)
  | and _ _ iha ihb | or _ _ iha ihb | imp _ _ iha ihb =>
      cf2 φ₂ h (
        simp only [SOFormula.hasBoundNumVar, Bool.or_eq_false_iff] at hx1 hx2
        exact ⟨iha h.1 hx1.1 hx2.1, ihb h.2 hx1.2 hx2.2⟩)
  | bAll _ _ _ ih | bEx _ _ _ ih =>
      cf2 φ₂ h (
        simp only [SOFormula.hasBoundNumVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hx1 hx2
        dsimp only [SOFormula.substNumRaw]; simp only [hx1.1, hx2.1, ↓reduceIte, SameStrSkeleton]
        exact ⟨fun rs => by rw [ntms_sub, ntms_sub]; exact h.1 rs, ih h.2 hx1.2 hx2.2⟩)
  | exStr _ _ _ ih | allStr _ _ _ ih =>
      cf2 φ₂ h (
        dsimp only [SOFormula.substNumRaw, SameStrSkeleton]
        exact ⟨h.1, fun rs => by rw [ntms_sub, ntms_sub]; exact h.2.1 rs, ih h.2.2 hx1 hx2⟩)

private abbrev NoCollideOK (B x₁ x₂ v₁ v₂ : Nat) (φ₁ φ₂ : SOFormula) : Prop :=
  SameStrSkeleton φ₁ φ₂ → φ₁.hasBoundNumVar x₁ = false → φ₂.hasBoundNumVar x₂ = false →
  (∀ w < B, φ₁.hasBoundNumVar w = false) → (∀ w < B, φ₂.hasBoundNumVar w = false) →
  ((φ₁.maxNumVar < v₁ ∧ φ₂.maxNumVar < v₂) ∨
    ((∀ w ≤ v₁, φ₁.hasBoundNumVar w = false) ∧ (∀ w ≤ v₂, φ₂.hasBoundNumVar w = false))) →
  SameStrSkeleton (φ₁.substNum x₁ (.var v₁)) (φ₂.substNum x₂ (.var v₂))

private theorem sameStrSkeleton_substNum_var_noCollide (B x₁ x₂ v₁ v₂ : Nat) {φ₁ φ₂ : SOFormula} :
    NoCollideOK B x₁ x₂ v₁ v₂ φ₁ φ₂ := fun h hx1 hx2 hb1 hb2 hmode => by
  induction φ₁ generalizing φ₂ with
  | s0 _ => cf2 φ₂ h (intro rs; rw [sbms_sub, sbms_sub]; exact h rs)
  | neg _ ih => cf2 φ₂ h (exact ih h hx1 hx2 hb1 hb2 hmode)
  | and _ _ iha ihb | or _ _ iha ihb | imp _ _ iha ihb =>
      cf2 φ₂ h (
        simp only [SOFormula.hasBoundNumVar, Bool.or_eq_false_iff] at hx1 hx2
        exact ⟨iha h.1 hx1.1 hx2.1 (fun w hw => borL (hb1 w hw)) (fun w hw => borL (hb2 w hw))
            (hmode.imp (fun hm => by dsimp only [SOFormula.maxNumVar] at hm; exact ⟨by omega, by omega⟩)
              (fun hm => ⟨fun w hw => borL (hm.1 w hw), fun w hw => borL (hm.2 w hw)⟩)),
          ihb h.2 hx1.2 hx2.2 (fun w hw => borR (hb1 w hw)) (fun w hw => borR (hb2 w hw))
            (hmode.imp (fun hm => by dsimp only [SOFormula.maxNumVar] at hm; exact ⟨by omega, by omega⟩)
              (fun hm => ⟨fun w hw => borR (hm.1 w hw), fun w hw => borR (hm.2 w hw)⟩))⟩)
  | bAll y₁ b₁ ψ₁ ih | bEx y₁ b₁ ψ₁ ih =>
      cf2 φ₂ h (
        rename_i y₂ b₂ ψ₂
        simp only [SOFormula.hasBoundNumVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hx1 hx2
        dsimp only [SOFormula.substNum, NumTerm.maxVar]; simp only [hx1.1, hx2.1, ↓reduceIte]
        have hb_fn : ∀ rs, numTermMaxStrVar (numTermMapStr rs (b₁.substNum x₁ (.var v₁))) =
            numTermMaxStrVar (numTermMapStr rs (b₂.substNum x₂ (.var v₂))) :=
          fun rs => by rw [ntms_sub, ntms_sub]; exact h.1 rs
        rcases hmode with ⟨hm1, hm2⟩ | ⟨hgt1, hgt2⟩
        · dsimp only [SOFormula.maxNumVar] at hm1 hm2
          have hy1 : y₁ ≤ v₁ := by omega
          have hy2 : y₂ ≤ v₂ := by omega
          simp only [hy1, hy2, ↓reduceIte, numTermMaxStrVar, Nat.max_zero, SameStrSkeleton]
          let m₁ := max ψ₁.maxNumVar (max x₁ (max y₁ v₁)) + 1
          let m₂ := max ψ₂.maxNumVar (max x₂ (max y₂ v₂)) + 1
          have hf := sameStrSkeleton_freshen_lockstep (updateEnv id y₁ m₁) (updateEnv id y₂ m₂)
            id (m₁ + 1) (m₂ + 1) (ψ₁.maxStrVar + 1) h.2
          rw [sameStrSkeleton_maxStrVar _ _ h.2] at hf ⊢
          exact ⟨hb_fn, sameStrSkeleton_substNumRaw_var x₁ x₂ v₁ v₂ hf.2
            (soHasBoundNumVar_freshen_lt x₁ ψ₁ _ id _ _ (by omega))
            (soHasBoundNumVar_freshen_lt x₂ ψ₂ _ id _ _ (by omega))⟩
        · have hy1 : ¬(y₁ ≤ v₁) := fun hy => by have := hgt1 y₁ hy; simp [SOFormula.hasBoundNumVar] at this
          have hy2 : ¬(y₂ ≤ v₂) := fun hy => by have := hgt2 y₂ hy; simp [SOFormula.hasBoundNumVar] at this
          simp only [hy1, hy2, ↓reduceIte, numTermMaxStrVar, Nat.max_zero, SameStrSkeleton]
          exact ⟨hb_fn, ih h.2 hx1.2 hx2.2 (fun w hw => borR (hb1 w hw)) (fun w hw => borR (hb2 w hw))
            (Or.inr ⟨fun w hw => borR (hgt1 w hw), fun w hw => borR (hgt2 w hw)⟩)⟩)
  | exStr X₁ _ _ ih | allStr X₁ _ _ ih =>
      cf2 φ₂ h (
        rename_i X₂ _ _
        have hs1 : NumTerm.hasStrVar X₁ (.var v₁) = false := rfl
        have hs2 : NumTerm.hasStrVar X₂ (.var v₂) = false := rfl
        simp only [SOFormula.substNum, hs1, hs2, Bool.false_eq_true, ↓reduceIte, SameStrSkeleton]
        exact ⟨h.1, fun rs => by rw [ntms_sub, ntms_sub]; exact h.2.1 rs, ih h.2.2 hx1 hx2 hb1 hb2
          (hmode.imp (fun hm => by dsimp only [SOFormula.maxNumVar] at hm; exact ⟨by omega, by omega⟩) id)⟩)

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
        iha (fun w hw => borL (hb1 w hw)) (fun w hw => borL (hb2 w hw)) sm1.1 sm2.1 hs.1,
        ihb (fun w hw => borR (hb1 w hw)) (fun w hw => borR (hb2 w hw)) sm1.2 sm2.2 hs.2⟩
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
  | .s0 _, _, _, _, _ => fun rs => by rw [sbms_sub, sbms_sub]
  | .neg φ, hv1, hv2, hm1, hm2 => sameNumShape_substNum_same B x v₁ v₂ φ hv1 hv2 hm1 hm2
  | .and a b, hv1, hv2, hm1, hm2 | .or a b, hv1, hv2, hm1, hm2 |
    .imp a b, hv1, hv2, hm1, hm2 => by
      dsimp only [SOFormula.maxNumVar] at hm1 hm2
      exact ⟨sameNumShape_substNum_same B x v₁ v₂ a hv1 hv2 (by omega) (by omega),
        sameNumShape_substNum_same B x v₁ v₂ b hv1 hv2 (by omega) (by omega)⟩
  | .bAll y b ψ, hv1, hv2, hm1, hm2 | .bEx y b ψ, hv1, hv2, hm1, hm2 => by
      dsimp only [SOFormula.maxNumVar] at hm1 hm2; dsimp only [SOFormula.substNum, NumTerm.maxVar]
      have hb_fn : ∀ rs, numTermMaxStrVar (numTermMapStr rs (b.substNum x (.var v₁))) =
          numTermMaxStrVar (numTermMapStr rs (b.substNum x (.var v₂))) :=
        fun rs => by rw [ntms_sub, ntms_sub]
      by_cases hyx : y = x
      · simp only [hyx, ↓reduceIte, SameNumShape]; exact ⟨hb_fn, Or.inl ⟨trivial, trivial⟩⟩
      · have hy1 : y ≤ v₁ := by omega
        have hy2 : y ≤ v₂ := by omega
        simp only [hyx, hy1, hy2, ↓reduceIte, numTermMaxStrVar, Nat.max_zero]
        let m₁ := max ψ.maxNumVar (max x (max y v₁)) + 1
        let m₂ := max ψ.maxNumVar (max x (max y v₂)) + 1
        have hf := sameStrSkeleton_freshen_lockstep (updateEnv id y m₁) (updateEnv id y m₂)
          id (m₁ + 1) (m₂ + 1) (ψ.maxStrVar + 1) (sameStrSkeleton_refl ψ)
        refine ⟨hb_fn, Or.inr ⟨?_, ?_,
          ⟨fun _ hw => sub_freshen_hb (by omega),
           soStrictMonotone_substNumRaw x (.var v₁) _ (soStrictMonotone_freshen _ id ψ _ _)⟩,
          ⟨fun _ hw => sub_freshen_hb (by omega),
           soStrictMonotone_substNumRaw x (.var v₂) _ (soStrictMonotone_freshen _ id ψ _ _)⟩,
          sameStrSkeleton_substNumRaw_var x x v₁ v₂ hf.2
            (soHasBoundNumVar_freshen_lt x ψ _ id _ _ (by omega))
            (soHasBoundNumVar_freshen_lt x ψ _ id _ _ (by omega))⟩⟩
        · intro w hw; dsimp only [SOFormula.hasBoundNumVar, NumTerm.maxVar] at hw ⊢
          rw [decide_eq_false (by omega), Bool.false_or]; exact sub_freshen_hb (by omega)
        · intro w hw; dsimp only [SOFormula.hasBoundNumVar, NumTerm.maxVar] at hw ⊢
          rw [decide_eq_false (by omega), Bool.false_or]; exact sub_freshen_hb (by omega)
  | .exStr X t ψ, hv1, hv2, hm1, hm2 | .allStr X t ψ, hv1, hv2, hm1, hm2 => by
      dsimp only [SOFormula.maxNumVar] at hm1 hm2
      have hs1 : NumTerm.hasStrVar X (.var v₁) = false := rfl
      have hs2 : NumTerm.hasStrVar X (.var v₂) = false := rfl
      simp only [SOFormula.substNum, hs1, hs2, Bool.false_eq_true, ↓reduceIte, SameNumShape]
      exact ⟨trivial, fun rs => by rw [ntms_sub, ntms_sub],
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
      by_contra hlt; have := hb1 x₁ (Nat.not_le.mp hlt); simp [SOFormula.hasBoundNumVar] at this
    have hx2_gt : B_outer ≤ x₂ := by
      by_contra hlt; have := hb2 x₂ (Nat.not_le.mp hlt); simp [SOFormula.hasBoundNumVar] at this
    have hb1' : ∀ w < B_rec, ψ₁.hasBoundNumVar w = false := fun w hw => borR (hb1 w (by omega))
    have hb2' : ∀ w < B_rec, ψ₂.hasBoundNumVar w = false := fun w hw => borR (hb2 w (by omega))
    have hno1 : ∀ w ≤ x₁, ψ₁.hasBoundNumVar w = false := sm1.1
    have hno2 : ∀ w ≤ x₂, ψ₂.hasBoundNumVar w = false := sm2.1
    have hsm1' := soStrictMonotone_substNum_var x₁ v₁ ψ₁ sm1.2
    have hsm2' := soStrictMonotone_substNum_var x₂ v₂ ψ₂ sm2.2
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


private abbrev CoreSpec (freshN symN freshS : Nat) (h : HVal0) (res : HVal0 × Nat × Nat) : Prop :=
  (symN ≤ res.2.1 ∧ freshS ≤ res.2.2) ∧
  (∀ u, res.1.hasBinderNumVar u = true → freshN ≤ u ∧ u < freshN + h.numBinders) ∧
  res.1.wfLam ∧
  (res.1.distinctLetStr = true ∧ ∀ W, res.1.hasBinderStrVar W = true → freshS ≤ W ∧ W < res.2.2)

private theorem coreSpec_unit {f sN sS : Nat} {h : HVal0} : CoreSpec f sN sS h (.unit, sN, sS) :=
  ⟨⟨le_rfl, le_rfl⟩, (fun _ hu => by cases hu), trivial, rfl, (fun _ hw => by cases hw)⟩

local macro "cUnit" x:ident t:tacticSeq : tactic => `(tactic| (cases $x:ident <;> first | exact coreSpec_unit | ($t)))
local macro "cUnitR" x:ident : tactic => `(tactic| (cases $x:ident <;> exact coreSpec_unit))

private theorem adaptH0VarsCore_spec_aux :
    ∀ (N : Nat) (φ₁ : SOFormula) {φ₂ : SOFormula} (renN renS : Nat → Nat)
      (freshN symN freshS : Nat) (h : HVal0),
      φ₁.astDepth + sizeOf h ≤ N →
      CoreSpec freshN symN freshS h (adaptH0VarsCore φ₁ φ₂ renN renS freshN symN freshS h)
  | 0, _, _, _, _, _, _, _, h, _ => by have := hval0_sizeOf_pos h; omega
  | N + 1, φ₁, φ₂, renN, renS, freshN, symN, freshS, h, hN => by
      by_cases hnq : hasNoStrQuant φ₁ = true
      · rw [adaptH0VarsCore.eq_def]; simp only [hnq, ↓reduceIte]; exact coreSpec_unit
      · have hnq1 : hasNoStrQuant φ₁ = false := Bool.eq_false_iff.mpr hnq
        cases h with
        | unit => unfoldAC hnq1; exact coreSpec_unit
        | ite c a b =>
            unfoldAC hnq1; simp only [HVal0.ite.sizeOf_spec] at hN
            let pc := c.mapVars renN renS symN freshS
            let ra := adaptH0VarsCore φ₁ φ₂ renN renS freshN pc.2.1 pc.2.2 a
            have gc := symBool0_mapVars_snd_ge c renN renS symN freshS
            have hc := symBool0_mapVars_letStr_spec c renN renS symN freshS
            have ia := adaptH0VarsCore_spec_aux N φ₁ (φ₂ := φ₂) renN renS freshN pc.2.1 pc.2.2 a (by omega)
            have ib := adaptH0VarsCore_spec_aux N φ₁ (φ₂ := φ₂) renN renS
              (freshN + a.numBinders) ra.2.1 ra.2.2 b (by omega)
            exact ⟨⟨Nat.le_trans gc.1 (Nat.le_trans ia.1.1 ib.1.1), Nat.le_trans gc.2 (Nat.le_trans ia.1.2 ib.1.2)⟩,
              fun u hu => bnum_pair hu (ia.2.1 u) (ib.2.1 u), ⟨ia.2.2.1, ib.2.2.1⟩,
              ⟨and3_eq_true hc.1 ia.2.2.2.1 ib.2.2.2.1,
               fun W hW => bstr_join hW (Nat.le_trans gc.2 ia.1.2) ib.1.2
                 (fun h12 => bstr_join h12 gc.2 ia.1.2 (hc.2 W) (ia.2.2.2.2 W)) (ib.2.2.2.2 W)⟩⟩
        | letNum x n body =>
            unfoldAC hnq1; simp only [HVal0.letNum.sizeOf_spec] at hN
            let pn := n.mapVars renN renS symN freshS
            have gn := symNum0_mapVars_snd_ge n renN renS symN freshS
            have hn := symNum0_mapVars_letStr_spec n renN renS symN freshS
            have ib := adaptH0VarsCore_spec_aux N φ₁ (φ₂ := φ₂) (updateEnv renN x (freshN + body.numBinders))
              renS freshN pn.2.1 pn.2.2 body (by omega)
            exact ⟨⟨Nat.le_trans gn.1 ib.1.1, Nat.le_trans gn.2 ib.1.2⟩,
              fun u hu => by dsimp only [HVal0.hasBinderNumVar] at hu; exact bnum_bind hu (ib.2.1 u),
              ib.2.2.1, ⟨and2_eq_true hn.1 ib.2.2.2.1, fun W hW => bstr_join hW gn.2 ib.1.2 (hn.2 W) (ib.2.2.2.2 W)⟩⟩
        | letMin x t cond body =>
            unfoldAC hnq1; simp only [HVal0.letMin.sizeOf_spec] at hN
            let ren' := updateEnv renN x (freshN + body.numBinders)
            let pc := cond.mapVars ren' renS symN freshS
            have gc := symBool0_mapVars_snd_ge cond ren' renS symN freshS
            have hc := symBool0_mapVars_letStr_spec cond ren' renS symN freshS
            have ib := adaptH0VarsCore_spec_aux N φ₁ (φ₂ := φ₂) ren' renS freshN pc.2.1 pc.2.2 body (by omega)
            exact ⟨⟨Nat.le_trans gc.1 ib.1.1, Nat.le_trans gc.2 ib.1.2⟩,
              fun u hu => by dsimp only [HVal0.hasBinderNumVar] at hu; exact bnum_bind hu (ib.2.1 u),
              ib.2.2.1, ⟨and2_eq_true hc.1 ib.2.2.2.1, fun W hW => bstr_join hW gc.2 ib.1.2 (hc.2 W) (ib.2.2.2.2 W)⟩⟩
        | letStr Z g body =>
            unfoldAC hnq1; simp only [HVal0.letStr.sizeOf_spec] at hN
            let pg := g.mapVars renN renS symN freshS; let Z' := pg.2.2
            let rb := adaptH0VarsCore φ₁ φ₂ renN (updateEnv renS Z Z') freshN pg.2.1 (Z' + 1) body
            have gg := symStr0_mapVars_snd_ge g renN renS symN freshS
            have hg := symStr0_mapVars_letStr_spec g renN renS symN freshS
            have ib := adaptH0VarsCore_spec_aux N φ₁ (φ₂ := φ₂) renN (updateEnv renS Z Z')
              freshN pg.2.1 (Z' + 1) body (by omega)
            have hnb := str_fresh_false (f := fun W => rb.1.hasBinderStrVar W) ib.2.2.2.2 (Nat.lt_succ_self _)
            exact ⟨⟨Nat.le_trans gg.1 ib.1.1, Nat.le_trans (Nat.le_trans gg.2 (Nat.le_succ _)) ib.1.2⟩,
              ib.2.1, ib.2.2.1, ⟨and3_eq_true (hnb ▸ rfl) hg.1 ib.2.2.2.1,
               fun W hW => bstr_join hW (Nat.le_trans gg.2 (Nat.le_succ _)) ib.1.2
                 (fun h1 => by
                   rcases (Bool.or_eq_true _ _).mp h1 with he | h1
                   · exact ⟨of_decide_eq_true he ▸ gg.2, of_decide_eq_true he ▸ Nat.lt_succ_self _⟩
                   · exact ⟨(hg.2 W h1).1, Nat.lt_succ_of_lt (hg.2 W h1).2⟩)
                 (ib.2.2.2.2 W)⟩⟩
        | pair ha hb =>
            unfoldAC hnq1; simp only [HVal0.pair.sizeOf_spec] at hN
            have pair_ok (a₁ b₁ : SOFormula) {a₂ b₂ : SOFormula} (da : a₁.astDepth + sizeOf ha ≤ N)
                (db : b₁.astDepth + sizeOf hb ≤ N) :
                CoreSpec freshN symN freshS (.pair ha hb)
                  (let ra := adaptH0VarsCore a₁ a₂ renN renS freshN symN freshS ha
                   let rb := adaptH0VarsCore b₁ b₂ renN renS (freshN + ha.numBinders) ra.2.1 ra.2.2 hb
                   (.pair ra.1 rb.1, rb.2.1, rb.2.2)) := by
              let ra := adaptH0VarsCore a₁ a₂ renN renS freshN symN freshS ha
              have i1 := adaptH0VarsCore_spec_aux N a₁ (φ₂ := a₂) renN renS freshN symN freshS ha da
              have i2 := adaptH0VarsCore_spec_aux N b₁ (φ₂ := b₂) renN renS (freshN + ha.numBinders) ra.2.1 ra.2.2 hb db
              exact ⟨⟨Nat.le_trans i1.1.1 i2.1.1, Nat.le_trans i1.1.2 i2.1.2⟩,
                fun u hu => bnum_pair hu (i1.2.1 u) (i2.2.1 u), ⟨i1.2.2.1, i2.2.2.1⟩,
                ⟨and2_eq_true i1.2.2.2.1 i2.2.2.2.1,
                 fun W hW => bstr_join hW i1.1.2 i2.1.2 (i1.2.2.2.2 W) (i2.2.2.2.2 W)⟩⟩
            cases φ₁ with
            | neg ψ₁ => cUnit φ₂ (
                exact adaptH0VarsCore_spec_aux N ψ₁ renN renS freshN symN freshS
                  (.pair ha hb) (by hN_c HVal0.pair.sizeOf_spec hN))
            | and a₁ b₁ | or a₁ b₁ | imp a₁ b₁ =>
                cUnit φ₂ (simp only [SOFormula.astDepth] at hN; exact pair_ok a₁ b₁ (by omega) (by omega))
            | _ => cUnitR φ₂
        | num n r =>
            unfoldAC hnq1; simp only [HVal0.num.sizeOf_spec] at hN
            let pn := n.mapVars renN renS symN freshS
            have gn := symNum0_mapVars_snd_ge n renN renS symN freshS
            have hn := symNum0_mapVars_letStr_spec n renN renS symN freshS
            have num_ok (x₁ : Nat) (ψ₁ : SOFormula) {x₂ : Nat} {ψ₂ : SOFormula} (dψ : ψ₁.astDepth + sizeOf r ≤ N) :
                CoreSpec freshN symN freshS (.num n r)
                  (let rr := adaptH0VarsCore (sNum1 x₁ ψ₁ r) (sNum2 x₂ ψ₂ freshN symN) renN renS freshN pn.2.1 pn.2.2 r
                   (.num pn.1 rr.1, rr.2.1, rr.2.2)) := by
              have hd : (sNum1 x₁ ψ₁ r).astDepth + sizeOf r ≤ N := by rw [sNum1, astDepth_substNum']; omega
              have ir := adaptH0VarsCore_spec_aux N (sNum1 x₁ ψ₁ r) (φ₂ := sNum2 x₂ ψ₂ freshN symN)
                renN renS freshN pn.2.1 pn.2.2 r hd
              exact ⟨⟨Nat.le_trans gn.1 ir.1.1, Nat.le_trans gn.2 ir.1.2⟩, ir.2.1, ir.2.2.1,
                ⟨and2_eq_true hn.1 ir.2.2.2.1, fun W hW => bstr_join hW gn.2 ir.1.2 (hn.2 W) (ir.2.2.2.2 W)⟩⟩
            cases φ₁ with
            | neg ψ₁ => cUnit φ₂ (
                exact adaptH0VarsCore_spec_aux N ψ₁ renN renS freshN symN freshS
                  (.num n r) (by hN_c HVal0.num.sizeOf_spec hN))
            | bAll x₁ _ ψ₁ | bEx x₁ _ ψ₁ =>
                cUnit φ₂ (simp only [SOFormula.astDepth] at hN; exact num_ok x₁ ψ₁ (by omega))
            | _ => cUnitR φ₂
        | str g r =>
            unfoldAC hnq1; simp only [HVal0.str.sizeOf_spec] at hN
            let Z' := freshS; let pg := g.mapVars renN renS symN (Z' + 1)
            have gg : symN ≤ pg.2.1 ∧ Z' + 1 ≤ pg.2.2 := symStr0_mapVars_snd_ge g renN renS symN (Z' + 1)
            have hg := symStr0_mapVars_letStr_spec g renN renS symN (Z' + 1)
            have hng := str_fresh_false (f := fun W => pg.1.hasLetStrBinder W) hg.2 (Nat.lt_succ_self _)
            have str_ok (X₁ : Nat) (ψ₁ : SOFormula) {X₂ : Nat} {ψ₂ : SOFormula} (dψ : ψ₁.astDepth + sizeOf r ≤ N) :
                CoreSpec freshN symN freshS (.str g r)
                  (let renS' : Nat → Nat := fun W => if W = X₁ then X₂ else if renS W = X₂ then Z' else renS W
                   let rr := adaptH0VarsCore ψ₁ ψ₂ renN renS' freshN pg.2.1 pg.2.2 r
                   (.letStr Z' (copyStr0 X₂) (.str pg.1 rr.1), rr.2.1, rr.2.2)) := by
              let renS' : Nat → Nat := fun W => if W = X₁ then X₂ else if renS W = X₂ then Z' else renS W
              let rr := adaptH0VarsCore ψ₁ ψ₂ renN renS' freshN pg.2.1 pg.2.2 r
              have ir := adaptH0VarsCore_spec_aux N ψ₁ (φ₂ := ψ₂) renN renS' freshN pg.2.1 pg.2.2 r dψ
              have hnr := str_fresh_false (f := fun W => rr.1.hasBinderStrVar W) ir.2.2.2.2
                (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) gg.2)
              refine ⟨⟨Nat.le_trans gg.1 ir.1.1, Nat.le_trans (Nat.le_succ _) (Nat.le_trans gg.2 ir.1.2)⟩,
                ir.2.1, ir.2.2.1,
                ⟨by dsimp only [HVal0.distinctLetStr, HVal0.hasBinderStrVar, copyStr0,
                      SymStr0.distinctLetStr, SymStr0.hasLetStrBinder]
                    rw [hng, hnr, hg.1, ir.2.2.2.1]; rfl,
                 fun W hW => by
                   simp only [HVal0.hasBinderStrVar, copyStr0, SymStr0.hasLetStrBinder,
                     Bool.or_eq_true, decide_eq_true_eq, Bool.false_eq_true, false_or, or_false] at hW
                   rcases hW with rfl | h1 | h2
                   · exact ⟨le_rfl, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans gg.2 ir.1.2)⟩
                   · have h1' := hg.2 W h1
                     exact ⟨Nat.le_trans (Nat.le_succ _) h1'.1, Nat.lt_of_lt_of_le h1'.2 ir.1.2⟩
                   · have h2' := ir.2.2.2.2 W h2
                     exact ⟨Nat.le_trans (Nat.le_trans (Nat.le_succ _) gg.2) h2'.1, h2'.2⟩⟩⟩
            cases φ₁ with
            | neg ψ₁ => cUnit φ₂ (
                exact adaptH0VarsCore_spec_aux N ψ₁ renN renS freshN symN freshS
                  (.str g r) (by hN_c HVal0.str.sizeOf_spec hN))
            | exStr X₁ _ ψ₁ | allStr X₁ _ ψ₁ =>
                cUnit φ₂ (simp only [SOFormula.astDepth] at hN; exact str_ok X₁ ψ₁ (by omega))
            | _ => cUnitR φ₂
        | lamBAll z body =>
            unfoldAC hnq1; simp only [HVal0.lamBAll.sizeOf_spec] at hN
            let z' := freshN + body.numBinders
            have lam_ok (x₁ : Nat) (ψ₁ : SOFormula) {x₂ : Nat} {ψ₂ : SOFormula}
                (dψ : ψ₁.astDepth + sizeOf body ≤ N) :
                CoreSpec freshN symN freshS (.lamBAll z body)
                  (let rb := adaptH0VarsCore (ψ₁.substNum x₁ (.var z)) (ψ₂.substNum x₂ (.var z'))
                     (updateEnv renN z z') renS freshN symN freshS body
                   (.lamBAll z' rb.1, rb.2.1, rb.2.2)) := by
              have hd : (ψ₁.substNum x₁ (.var z)).astDepth + sizeOf body ≤ N := by rw [astDepth_substNum']; omega
              have ib := adaptH0VarsCore_spec_aux N (ψ₁.substNum x₁ (.var z))
                (φ₂ := ψ₂.substNum x₂ (.var z')) (updateEnv renN z z') renS freshN symN freshS body hd
              exact ⟨ib.1, fun u hu => by dsimp only [HVal0.hasBinderNumVar] at hu; exact bnum_bind hu (ib.2.1 u),
                ⟨fun u hu => (ib.2.1 u hu).2, ib.2.2.1⟩, ib.2.2.2⟩
            cases φ₁ with
            | neg ψ₁ => cUnit φ₂ (
                exact adaptH0VarsCore_spec_aux N ψ₁ renN renS freshN symN freshS
                  (.lamBAll z body) (by hN_c HVal0.lamBAll.sizeOf_spec hN))
            | bAll x₁ _ ψ₁ | bEx x₁ _ ψ₁ =>
                cUnit φ₂ (simp only [SOFormula.astDepth] at hN; exact lam_ok x₁ ψ₁ (by omega))
            | _ => cUnitR φ₂

/-- Watermark monotonicity for `adaptH0VarsCore`: output numeric and string watermarks
    never decrease below `symN` and `freshS`. -/
theorem adaptH0VarsCore_snd_ge :
    ∀ (φ₁ φ₂ : SOFormula) (renN renS : Nat → Nat) (freshN symN freshS : Nat) (h : HVal0),
      symN ≤ (adaptH0VarsCore φ₁ φ₂ renN renS freshN symN freshS h).2.1 ∧
      freshS ≤ (adaptH0VarsCore φ₁ φ₂ renN renS freshN symN freshS h).2.2
  | φ₁, _, renN, renS, freshN, symN, freshS, h =>
      (adaptH0VarsCore_spec_aux (φ₁.astDepth + sizeOf h) φ₁ renN renS freshN symN freshS h le_rfl).1

/-- All `HVal0` numeric binders emitted by `adaptH0VarsCore` lie in `[freshN, freshN + h.numBinders)`. -/
theorem adaptH0VarsCore_binderNum_range :
    ∀ (φ₁ φ₂ : SOFormula) (renN renS : Nat → Nat) (freshN symN freshS : Nat) (h : HVal0),
      ∀ u, (adaptH0VarsCore φ₁ φ₂ renN renS freshN symN freshS h).1.hasBinderNumVar u = true →
      freshN ≤ u ∧ u < freshN + h.numBinders
  | φ₁, _, renN, renS, freshN, symN, freshS, h, u, hu =>
      (adaptH0VarsCore_spec_aux (φ₁.astDepth + sizeOf h) φ₁ renN renS freshN symN freshS h le_rfl).2.1 u hu

/-- Every `adaptH0VarsCore` output satisfies `HVal0.wfLam`. -/
theorem adaptH0VarsCore_wfLam :
    ∀ (φ₁ φ₂ : SOFormula) (renN renS : Nat → Nat) (freshN symN freshS : Nat) (h : HVal0),
      (adaptH0VarsCore φ₁ φ₂ renN renS freshN symN freshS h).1.wfLam
  | φ₁, _, renN, renS, freshN, symN, freshS, h =>
      (adaptH0VarsCore_spec_aux (φ₁.astDepth + sizeOf h) φ₁ renN renS freshN symN freshS h le_rfl).2.2.1

/-- All `letStr` binders emitted by `adaptH0VarsCore` lie in `[freshS, res.2.2)` and
    `adaptH0VarsCore` preserves `distinctLetStr = true`. -/
theorem adaptH0VarsCore_binderStr_spec :
    ∀ (φ₁ φ₂ : SOFormula) (renN renS : Nat → Nat) (freshN symN freshS : Nat) (h : HVal0),
      (adaptH0VarsCore φ₁ φ₂ renN renS freshN symN freshS h).1.distinctLetStr = true ∧
      ∀ W, (adaptH0VarsCore φ₁ φ₂ renN renS freshN symN freshS h).1.hasBinderStrVar W = true →
        freshS ≤ W ∧ W < (adaptH0VarsCore φ₁ φ₂ renN renS freshN symN freshS h).2.2
  | φ₁, _, renN, renS, freshN, symN, freshS, h =>
      (adaptH0VarsCore_spec_aux (φ₁.astDepth + sizeOf h) φ₁ renN renS freshN symN freshS h le_rfl).2.2.2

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
  | .pair _ _, h | .ite _ _ _, h =>
      or2_max h hVal0_hasBinderNumVar_lt_binderBound hVal0_hasBinderNumVar_lt_binderBound
  | .num _ r, h | .str _ r, h => hVal0_hasBinderNumVar_lt_binderBound (h := r) h
  | .letNum _ _ _, h | .letMin _ _ _ _, h | .lamBAll _ _, h =>
      or2_max h (fun he => Nat.succ_le_succ (Nat.le_of_eq (of_decide_eq_true he).symm))
        hVal0_hasBinderNumVar_lt_binderBound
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

private def negArm {α : Type} (d : α) (f : SOFormula → α) : SOFormula → α
  | .neg ψ => f ψ
  | _ => d

private def binArm (k : Nat) {α : Type} (d : α) (f : SOFormula → SOFormula → α) : SOFormula → α
  | .and a b => if k = 0 then f a b else d
  | .or a b => if k = 1 then f a b else d
  | .imp a b => if k = 2 then f a b else d
  | _ => d

private def bqArm (b : Bool) {α : Type} (d : α) (f : Nat → NumTerm → SOFormula → α) : SOFormula → α
  | .bAll x t ψ => cond b (f x t ψ) d
  | .bEx x t ψ => cond b d (f x t ψ)
  | _ => d

private def sqArm (b : Bool) {α : Type} (d : α) (f : Nat → NumTerm → SOFormula → α) : SOFormula → α
  | .exStr X t ψ => cond b (f X t ψ) d
  | .allStr X t ψ => cond b d (f X t ψ)
  | _ => d

local macro "acCase" h:ident : term => `(fun φ => by unfoldAC $h:ident; cases φ <;> rfl)

private theorem congr_neg_step {ψ₁ φ₂ φ₂' : SOFormula} {renN renS : Nat → Nat}
    {freshN symN freshS B : Nat} {h : HVal0} (hs : SameNumShape B φ₂ φ₂')
    (heq : ∀ φ, adaptH0VarsCore (.neg ψ₁) φ renN renS freshN symN freshS h =
      negArm (.unit, symN, freshS) (fun ψ₂ => adaptH0VarsCore ψ₁ ψ₂ renN renS freshN symN freshS h) φ)
    (hbnd : BndLt (.neg ψ₁) φ₂ renN renS freshN symN freshS h B)
    (ih : ∀ ψ₂ ψ₂', SameNumShape B ψ₂ ψ₂' → BndLt ψ₁ ψ₂ renN renS freshN symN freshS h B →
      adaptH0VarsCore ψ₁ ψ₂ renN renS freshN symN freshS h =
        adaptH0VarsCore ψ₁ ψ₂' renN renS freshN symN freshS h) :
    adaptH0VarsCore (.neg ψ₁) φ₂ renN renS freshN symN freshS h =
      adaptH0VarsCore (.neg ψ₁) φ₂' renN renS freshN symN freshS h := by
  dsimp only [BndLt] at hbnd; rw [heq] at hbnd; rw [heq, heq]
  cases φ₂ <;> cases φ₂' <;> first | exact False.elim hs | rfl |
    (dsimp only [negArm] at hbnd; exact ih _ _ hs hbnd)

private theorem congr_bin_step {B freshN symN freshS : Nat} {φ₁' φ₂ φ₂' : SOFormula}
    {renN renS : Nat → Nat} {h : HVal0} (k : Nat) (f : SOFormula → SOFormula → HVal0 × Nat × Nat)
    (hs : SameNumShape B φ₂ φ₂')
    (heq : ∀ φ, adaptH0VarsCore φ₁' φ renN renS freshN symN freshS h = binArm k (.unit, symN, freshS) f φ)
    (hbnd : BndLt φ₁' φ₂ renN renS freshN symN freshS h B)
    (hf : ∀ a₂ b₂ a₂' b₂', (∀ u, (f a₂ b₂).1.hasBinderNumVar u = true → u < B) →
      SameNumShape B a₂ a₂' → SameNumShape B b₂ b₂' → f a₂ b₂ = f a₂' b₂') :
    adaptH0VarsCore φ₁' φ₂ renN renS freshN symN freshS h =
      adaptH0VarsCore φ₁' φ₂' renN renS freshN symN freshS h := by
  dsimp only [BndLt] at hbnd; rw [heq] at hbnd; rw [heq, heq]
  cases φ₂ <;> cases φ₂' <;> first | exact False.elim hs | rfl |
    (simp only [binArm] at hbnd ⊢; split
     · rename_i hk; simp only [hk, ↓reduceIte] at hbnd; exact hf _ _ _ _ hbnd hs.1 hs.2
     · rfl)

private theorem congr_bq_step {B freshN symN freshS : Nat} {φ₁' φ₂ φ₂' : SOFormula}
    {renN renS : Nat → Nat} {h : HVal0} (b : Bool) (f : Nat → NumTerm → SOFormula → HVal0 × Nat × Nat)
    (hs : SameNumShape B φ₂ φ₂')
    (heq : ∀ φ, adaptH0VarsCore φ₁' φ renN renS freshN symN freshS h = bqArm b (.unit, symN, freshS) f φ)
    (hbnd : BndLt φ₁' φ₂ renN renS freshN symN freshS h B)
    (hf : ∀ x₂ t₂ ψ₂ x₂' t₂' ψ₂', (∀ u, (f x₂ t₂ ψ₂).1.hasBinderNumVar u = true → u < B) →
      SameNumShape B (.bAll x₂ t₂ ψ₂) (.bAll x₂' t₂' ψ₂') → f x₂ t₂ ψ₂ = f x₂' t₂' ψ₂') :
    adaptH0VarsCore φ₁' φ₂ renN renS freshN symN freshS h =
      adaptH0VarsCore φ₁' φ₂' renN renS freshN symN freshS h := by
  dsimp only [BndLt] at hbnd; rw [heq] at hbnd; rw [heq, heq]
  cases b <;> cases φ₂ <;> cases φ₂' <;> first | exact False.elim hs | rfl |
    (simp only [bqArm, cond] at hbnd; exact hf _ _ _ _ _ _ hbnd hs)

private theorem congr_sq_step {B freshN symN freshS : Nat} {φ₁' φ₂ φ₂' : SOFormula}
    {renN renS : Nat → Nat} {h : HVal0} (b : Bool) (f : Nat → NumTerm → SOFormula → HVal0 × Nat × Nat)
    (hs : SameNumShape B φ₂ φ₂')
    (heq : ∀ φ, adaptH0VarsCore φ₁' φ renN renS freshN symN freshS h = sqArm b (.unit, symN, freshS) f φ)
    (hbnd : BndLt φ₁' φ₂ renN renS freshN symN freshS h B)
    (hf : ∀ X₂ t₂ ψ₂ X₂' t₂' ψ₂', (∀ u, (f X₂ t₂ ψ₂).1.hasBinderNumVar u = true → u < B) →
      X₂ = X₂' → SameNumShape B ψ₂ ψ₂' → f X₂ t₂ ψ₂ = f X₂' t₂' ψ₂') :
    adaptH0VarsCore φ₁' φ₂ renN renS freshN symN freshS h =
      adaptH0VarsCore φ₁' φ₂' renN renS freshN symN freshS h := by
  dsimp only [BndLt] at hbnd; rw [heq] at hbnd; rw [heq, heq]
  cases b <;> cases φ₂ <;> cases φ₂' <;> first | exact False.elim hs | rfl |
    (simp only [sqArm, cond] at hbnd; exact hf _ _ _ _ _ _ hbnd hs.1 hs.2.2)

local macro "congrNeg" rec:ident N:ident ψ₁:ident renN:ident renS:ident freshN:ident symN:ident freshS:ident
    hs:ident hnq1:ident hbnd:ident hN:ident hsym:ident hBsym:ident c:ident h:term : tactic =>
  `(tactic| exact congr_neg_step $hs:ident (acCase $hnq1:ident) $hbnd:ident
    (fun _ _ hψ hlt => $rec:ident $N:ident $ψ₁:ident $renN:ident $renS:ident
      $freshN:ident $symN:ident $freshS:ident $h (by hN_c $c:ident $hN:ident) $hsym:ident $hBsym:ident hlt hψ))

private theorem adaptH0VarsCore_congr_shape_right_aux :
    ∀ (N : Nat) (φ₁ : SOFormula) {φ₂ φ₂' : SOFormula} (renN renS : Nat → Nat)
      (freshN symN freshS : Nat) (h : HVal0) {B : Nat},
      φ₁.astDepth + sizeOf h ≤ N → freshN + h.numBinders ≤ symN → B ≤ symN →
      BndLt φ₁ φ₂ renN renS freshN symN freshS h B →
      SameNumShape B φ₂ φ₂' →
      adaptH0VarsCore φ₁ φ₂ renN renS freshN symN freshS h =
        adaptH0VarsCore φ₁ φ₂' renN renS freshN symN freshS h
  | 0, _, _, _, _, _, _, _, _, h, _, hN, _, _, _, _ => by have := hval0_sizeOf_pos h; omega
  | N + 1, φ₁, φ₂, φ₂', renN, renS, freshN, symN, freshS, h, B, hN, hsym, hBsym, hbnd, hs => by
      by_cases hnq : hasNoStrQuant φ₁ = true
      · rw [adaptH0VarsCore.eq_def, adaptH0VarsCore.eq_def]; simp only [hnq, ↓reduceIte]
      · have hnq1 : hasNoStrQuant φ₁ = false := Bool.eq_false_iff.mpr hnq
        cases h with
        | unit => unfoldAC2 hnq1
        | ite c a b =>
            have hlt := hbnd; prepCR hnq1 hlt hsym hN HVal0.ite.sizeOf_spec
            let pc := c.mapVars renN renS symN freshS
            have hc : symN ≤ pc.2.1 := (symBool0_mapVars_snd_ge c renN renS symN freshS).1
            have ha := adaptH0VarsCore_congr_shape_right_aux N φ₁ renN renS freshN pc.2.1 pc.2.2 a
              (by omega) (by omega) (by omega) (fun u hu => hlt u (Or.inl hu)) hs
            let ra := adaptH0VarsCore φ₁ φ₂ renN renS freshN pc.2.1 pc.2.2 a
            have hga : pc.2.1 ≤ ra.2.1 := (adaptH0VarsCore_snd_ge φ₁ φ₂ renN renS freshN pc.2.1 pc.2.2 a).1
            have hb := adaptH0VarsCore_congr_shape_right_aux N φ₁ renN renS (freshN + a.numBinders)
              ra.2.1 ra.2.2 b (by omega) (by omega) (by omega) (fun u hu => hlt u (Or.inr hu)) hs
            dsimp only [ra] at hb; rw [ha] at hb ⊢; rw [hb]
        | letNum x n body =>
            have hlt := hbnd; prepCR hnq1 hlt hsym hN HVal0.letNum.sizeOf_spec
            let pn := n.mapVars renN renS symN freshS
            have hn : symN ≤ pn.2.1 := (symNum0_mapVars_snd_ge n renN renS symN freshS).1
            rw [adaptH0VarsCore_congr_shape_right_aux N φ₁ (updateEnv renN x (freshN + body.numBinders))
              renS freshN pn.2.1 pn.2.2 body (by omega) (by omega) (by omega) (fun u hu => hlt u (Or.inr hu)) hs]
        | letMin x t cond body =>
            have hlt := hbnd; prepCR hnq1 hlt hsym hN HVal0.letMin.sizeOf_spec
            let ren' := updateEnv renN x (freshN + body.numBinders)
            let pc := cond.mapVars ren' renS symN freshS
            have hc : symN ≤ pc.2.1 := (symBool0_mapVars_snd_ge cond ren' renS symN freshS).1
            rw [adaptH0VarsCore_congr_shape_right_aux N φ₁ ren' renS freshN pc.2.1 pc.2.2 body
              (by omega) (by omega) (by omega) (fun u hu => hlt u (Or.inr hu)) hs]
        | letStr Z g body =>
            have hlt := hbnd; unfoldACAt hnq1 hlt; dsimp only [HVal0.hasBinderNumVar] at hlt
            dsimp only [HVal0.numBinders] at hsym; simp only [HVal0.letStr.sizeOf_spec] at hN; unfoldAC2 hnq1
            let pg := g.mapVars renN renS symN freshS
            have hg : symN ≤ pg.2.1 := (symStr0_mapVars_snd_ge g renN renS symN freshS).1
            rw [adaptH0VarsCore_congr_shape_right_aux N φ₁ renN (updateEnv renS Z pg.2.2) freshN
              pg.2.1 (pg.2.2 + 1) body (by omega) (by omega) (by omega) hlt hs]
        | pair ha hb =>
            dsimp only [HVal0.numBinders] at hsym; simp only [HVal0.pair.sizeOf_spec] at hN
            let pairBody (a₁ b₁ a₂ b₂ : SOFormula) :=
              let ra := adaptH0VarsCore a₁ a₂ renN renS freshN symN freshS ha
              let rb := adaptH0VarsCore b₁ b₂ renN renS (freshN + ha.numBinders) ra.2.1 ra.2.2 hb
              (HVal0.pair ra.1 rb.1, rb.2.1, rb.2.2)
            cases φ₁ with
            | neg ψ₁ => congrNeg adaptH0VarsCore_congr_shape_right_aux N ψ₁ renN renS freshN symN freshS
                hs hnq1 hbnd hN hsym hBsym HVal0.pair.sizeOf_spec (.pair ha hb)
            | and a₁ b₁ | or a₁ b₁ | imp a₁ b₁ =>
                simp only [SOFormula.astDepth] at hN
                have step (k : Nat) (φ₁' : SOFormula)
                    (heq : ∀ φ, adaptH0VarsCore φ₁' φ renN renS freshN symN freshS (.pair ha hb) =
                      binArm k (.unit, symN, freshS) (pairBody a₁ b₁) φ)
                    (hlt' : BndLt φ₁' φ₂ renN renS freshN symN freshS (.pair ha hb) B) :=
                  congr_bin_step k _ hs heq hlt' fun a₂ b₂ a₂' b₂' hbu ha2 hb2 => by
                    dsimp only [pairBody, HVal0.hasBinderNumVar] at hbu ⊢; borOr hbu
                    let ra := adaptH0VarsCore a₁ a₂ renN renS freshN symN freshS ha
                    have iha := adaptH0VarsCore_congr_shape_right_aux N a₁ renN renS freshN symN freshS
                      ha (by omega) (by omega) hBsym (fun u hu => hbu u (Or.inl hu)) ha2
                    have hga : symN ≤ ra.2.1 := (adaptH0VarsCore_snd_ge a₁ a₂ renN renS freshN symN freshS ha).1
                    have ihb := adaptH0VarsCore_congr_shape_right_aux N b₁ renN renS
                      (freshN + ha.numBinders) ra.2.1 ra.2.2 hb (by omega) (by omega) (by omega)
                      (fun u hu => hbu u (Or.inr hu)) hb2
                    dsimp only [ra] at ihb; rw [iha] at ihb ⊢; rw [ihb]
                first
                | exact step 0 (.and a₁ b₁) (acCase hnq1) hbnd
                | exact step 1 (.or a₁ b₁) (acCase hnq1) hbnd
                | exact step 2 (.imp a₁ b₁) (acCase hnq1) hbnd
            | _ => unfoldAC2 hnq1
        | num n r =>
            dsimp only [HVal0.numBinders] at hsym; simp only [HVal0.num.sizeOf_spec] at hN
            have hn := (symNum0_mapVars_snd_ge n renN renS symN freshS).1
            let numBody (x₁ : Nat) (ψ₁ : SOFormula) (x₂ : Nat) (_ : NumTerm) (ψ₂ : SOFormula) :=
              let pn := n.mapVars renN renS symN freshS
              let rr := adaptH0VarsCore (sNum1 x₁ ψ₁ r) (sNum2 x₂ ψ₂ freshN symN) renN renS freshN pn.2.1 pn.2.2 r
              (HVal0.num pn.1 rr.1, rr.2.1, rr.2.2)
            cases φ₁ with
            | neg ψ₁ => congrNeg adaptH0VarsCore_congr_shape_right_aux N ψ₁ renN renS freshN symN freshS
                hs hnq1 hbnd hN hsym hBsym HVal0.num.sizeOf_spec (.num n r)
            | bAll x₁ t₁ ψ₁ | bEx x₁ t₁ ψ₁ =>
                simp only [SOFormula.astDepth] at hN
                have step (b : Bool) (φ₁' : SOFormula)
                    (heq : ∀ φ, adaptH0VarsCore φ₁' φ renN renS freshN symN freshS (.num n r) =
                      bqArm b (.unit, symN, freshS) (numBody x₁ ψ₁) φ)
                    (hlt' : BndLt φ₁' φ₂ renN renS freshN symN freshS (.num n r) B) :=
                  congr_bq_step b _ hs heq hlt' fun x₂ _ ψ₂ x₂' _ ψ₂' hbu hsb => by
                    dsimp only [numBody, HVal0.hasBinderNumVar] at hbu ⊢
                    have hd : (sNum1 x₁ ψ₁ r).astDepth + sizeOf r ≤ N := by rw [sNum1, astDepth_substNum']; omega
                    rw [adaptH0VarsCore_congr_shape_right_aux N (sNum1 x₁ ψ₁ r)
                      (φ₂ := sNum2 x₂ ψ₂ freshN symN) (φ₂' := sNum2 x₂' ψ₂' freshN symN)
                      renN renS freshN _ _ r hd (by omega) (by omega) hbu
                      (sameNumShape_bQuant_substNum_var true le_rfl hsb (by omega) (by omega)
                        (Or.inr ⟨by omega, by omega⟩))]
                first
                | exact step true (.bAll x₁ t₁ ψ₁) (acCase hnq1) hbnd
                | exact step false (.bEx x₁ t₁ ψ₁) (acCase hnq1) hbnd
            | _ => unfoldAC2 hnq1
        | str g r =>
            dsimp only [HVal0.numBinders] at hsym; simp only [HVal0.str.sizeOf_spec] at hN
            have hg := (symStr0_mapVars_snd_ge g renN renS symN (freshS + 1)).1
            let strBody (X₁ : Nat) (ψ₁ : SOFormula) (X₂ : Nat) (_ : NumTerm) (ψ₂ : SOFormula) :=
              let Z' := freshS; let pg := g.mapVars renN renS symN (Z' + 1)
              let renS' : Nat → Nat := fun W => if W = X₁ then X₂ else if renS W = X₂ then Z' else renS W
              let rr := adaptH0VarsCore ψ₁ ψ₂ renN renS' freshN pg.2.1 pg.2.2 r
              (HVal0.letStr Z' (copyStr0 X₂) (.str pg.1 rr.1), rr.2.1, rr.2.2)
            cases φ₁ with
            | neg ψ₁ => congrNeg adaptH0VarsCore_congr_shape_right_aux N ψ₁ renN renS freshN symN freshS
                hs hnq1 hbnd hN hsym hBsym HVal0.str.sizeOf_spec (.str g r)
            | exStr X₁ t₁ ψ₁ | allStr X₁ t₁ ψ₁ =>
                simp only [SOFormula.astDepth] at hN
                have step (b : Bool) (φ₁' : SOFormula)
                    (heq : ∀ φ, adaptH0VarsCore φ₁' φ renN renS freshN symN freshS (.str g r) =
                      sqArm b (.unit, symN, freshS) (strBody X₁ ψ₁) φ)
                    (hlt' : BndLt φ₁' φ₂ renN renS freshN symN freshS (.str g r) B) :=
                  congr_sq_step b _ hs heq hlt' fun X₂ _ ψ₂ X₂' _ ψ₂' hbu hX hψ => by
                    subst hX; dsimp only [strBody, HVal0.hasBinderNumVar] at hbu ⊢
                    rw [adaptH0VarsCore_congr_shape_right_aux N ψ₁ renN _ freshN _ _ r
                      (by omega) (by omega) (by omega) hbu hψ]
                first
                | exact step true (.exStr X₁ t₁ ψ₁) (acCase hnq1) hbnd
                | exact step false (.allStr X₁ t₁ ψ₁) (acCase hnq1) hbnd
            | _ => unfoldAC2 hnq1
        | lamBAll z body =>
            dsimp only [HVal0.numBinders] at hsym; simp only [HVal0.lamBAll.sizeOf_spec] at hN
            let z' := freshN + body.numBinders
            let lamBody (x₁ : Nat) (ψ₁ : SOFormula) (x₂ : Nat) (_ : NumTerm) (ψ₂ : SOFormula) :=
              let rb := adaptH0VarsCore (ψ₁.substNum x₁ (.var z)) (ψ₂.substNum x₂ (.var z'))
                (updateEnv renN z z') renS freshN symN freshS body
              (HVal0.lamBAll z' rb.1, rb.2.1, rb.2.2)
            cases φ₁ with
            | neg ψ₁ => congrNeg adaptH0VarsCore_congr_shape_right_aux N ψ₁ renN renS freshN symN freshS
                hs hnq1 hbnd hN hsym hBsym HVal0.lamBAll.sizeOf_spec (.lamBAll z body)
            | bAll x₁ t₁ ψ₁ | bEx x₁ t₁ ψ₁ =>
                simp only [SOFormula.astDepth] at hN
                have step (b : Bool) (φ₁' : SOFormula)
                    (heq : ∀ φ, adaptH0VarsCore φ₁' φ renN renS freshN symN freshS (.lamBAll z body) =
                      bqArm b (.unit, symN, freshS) (lamBody x₁ ψ₁) φ)
                    (hlt' : BndLt φ₁' φ₂ renN renS freshN symN freshS (.lamBAll z body) B) :=
                  congr_bq_step b _ hs heq hlt' fun x₂ _ ψ₂ x₂' _ ψ₂' hbu hsb => by
                    dsimp only [lamBody] at hbu ⊢
                    simp only [HVal0.hasBinderNumVar, Bool.or_eq_true, decide_eq_true_eq] at hbu
                    have hzB : z' < B := hbu _ (Or.inl rfl)
                    have hb_sub : BndLt (ψ₁.substNum x₁ (.var z)) (ψ₂.substNum x₂ (.var z'))
                        (updateEnv renN z z') renS freshN symN freshS body z' :=
                      fun _ hu => (adaptH0VarsCore_binderNum_range _ _ _ _ _ _ _ body _ hu).2
                    have hd : (ψ₁.substNum x₁ (.var z)).astDepth + sizeOf body ≤ N := by
                      rw [astDepth_substNum']; omega
                    rw [adaptH0VarsCore_congr_shape_right_aux N (ψ₁.substNum x₁ (.var z))
                      (updateEnv renN z z') renS freshN symN freshS body
                      hd (by omega) (by omega) hb_sub
                      (sameNumShape_bQuant_substNum_var true (by omega) hsb le_rfl le_rfl (Or.inl ⟨rfl, hzB⟩))]
                first
                | exact step true (.bAll x₁ t₁ ψ₁) (acCase hnq1) hbnd
                | exact step false (.bEx x₁ t₁ ψ₁) (acCase hnq1) hbnd
            | _ => unfoldAC2 hnq1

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
  | φ₁, _, _, renN, renS, freshN, symN, freshS, h, _, hsym, hBsym, hbnd, hs =>
      adaptH0VarsCore_congr_shape_right_aux (φ₁.astDepth + sizeOf h) φ₁
        renN renS freshN symN freshS h le_rfl hsym hBsym hbnd hs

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
  | .pair _ _, h => or2_max h hVal0_hasFreeNumVar_le_maxVar hVal0_hasFreeNumVar_le_maxVar
  | .num n _, h => or2_max h (symNum0_hasFreeNumVar_le_maxVar n) hVal0_hasFreeNumVar_le_maxVar
  | .str s _, h => or2_max h (symStr0_hasFreeNumVar_le_maxVar s) hVal0_hasFreeNumVar_le_maxVar
  | .ite c _ _, h =>
      or3_max h (symBool0_hasFreeNumVar_le_maxVar c) hVal0_hasFreeNumVar_le_maxVar hVal0_hasFreeNumVar_le_maxVar
  | .letNum _ n _, h =>
      le_maxR (or2_max h (symNum0_hasFreeNumVar_le_maxVar n) fun hb => hVal0_hasFreeNumVar_le_maxVar (if_ne_true hb))
  | .letMin _ _ cond _, h =>
      le_maxR (or2_max h numTermHasVar_le_maxVar'
        fun hcb => or2_max (if_ne_true hcb) (symBool0_hasFreeNumVar_le_maxVar cond) hVal0_hasFreeNumVar_le_maxVar)
  | .letStr _ g _, h => or2_max h (symStr0_hasFreeNumVar_le_maxVar g) hVal0_hasFreeNumVar_le_maxVar
  | .lamBAll _ _, h => le_maxR (hVal0_hasFreeNumVar_le_maxVar (if_ne_true h))

private theorem numTerm_hasStrVar_le_maxStrVar {W : Nat} :
    ∀ {t : NumTerm}, t.hasStrVar W = true → W ≤ numTermMaxStrVar t
  | .len Z, h => by simp only [NumTerm.hasStrVar, decide_eq_true_eq] at h; subst h; exact le_rfl
  | .add _ _, h | .mul _ _, h => or2_max h numTerm_hasStrVar_le_maxStrVar numTerm_hasStrVar_le_maxStrVar

private theorem sigmaB0_hasStrVar_le_maxStrVar {W : Nat} :
    ∀ {φ : SigmaB0Form}, φ.hasStrVar W = true → W ≤ sigmaB0MaxStrVar φ
  | .eq _ _, h | .le _ _, h | .lt _ _, h => or2_max h numTerm_hasStrVar_le_maxStrVar numTerm_hasStrVar_le_maxStrVar
  | .mem t Z, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with ht | rfl
      · exact le_maxL (numTerm_hasStrVar_le_maxStrVar ht)
      · exact Nat.le_max_right _ _
  | .neg φ, h => sigmaB0_hasStrVar_le_maxStrVar (φ := φ) h
  | .and _ _, h | .or _ _, h => or2_max h sigmaB0_hasStrVar_le_maxStrVar sigmaB0_hasStrVar_le_maxStrVar
  | .bAll _ _ _, h | .bEx _ _ _, h => or2_max h numTerm_hasStrVar_le_maxStrVar sigmaB0_hasStrVar_le_maxStrVar

mutual
private theorem symNum0_hasFreeStrVar_le_maxStrVar {W : Nat} :
    ∀ (e : SymNum0), e.hasFreeStrVar W = true → W ≤ e.maxStrVar
  | .term _, h => numTerm_hasStrVar_le_maxStrVar h
  | .ite c a b, h =>
      or3_max h (symBool0_hasFreeStrVar_le_maxStrVar c)
        (symNum0_hasFreeStrVar_le_maxStrVar a) (symNum0_hasFreeStrVar_le_maxStrVar b)
  | .letNum _ n body, h => or2_max h (symNum0_hasFreeStrVar_le_maxStrVar n) (symNum0_hasFreeStrVar_le_maxStrVar body)
  | .letMin _ _ cond body, h =>
      or3_max h numTerm_hasStrVar_le_maxStrVar
        (symBool0_hasFreeStrVar_le_maxStrVar cond) (symNum0_hasFreeStrVar_le_maxStrVar body)
  | .letStr _ g body, h =>
      le_maxR (or2_max h (symStr0_hasFreeStrVar_le_maxStrVar g)
        fun hb => symNum0_hasFreeStrVar_le_maxStrVar body (if_ne_true hb))

private theorem symStr0_hasFreeStrVar_le_maxStrVar {W : Nat} :
    ∀ (e : SymStr0), e.hasFreeStrVar W = true → W ≤ e.maxStrVar
  | .ofDef _, h => or2_max h numTerm_hasStrVar_le_maxStrVar sigmaB0_hasStrVar_le_maxStrVar
  | .ite c a b, h =>
      or3_max h (symBool0_hasFreeStrVar_le_maxStrVar c)
        (symStr0_hasFreeStrVar_le_maxStrVar a) (symStr0_hasFreeStrVar_le_maxStrVar b)
  | .letNum _ n body, h => or2_max h (symNum0_hasFreeStrVar_le_maxStrVar n) (symStr0_hasFreeStrVar_le_maxStrVar body)
  | .letMin _ _ cond body, h =>
      or3_max h numTerm_hasStrVar_le_maxStrVar
        (symBool0_hasFreeStrVar_le_maxStrVar cond) (symStr0_hasFreeStrVar_le_maxStrVar body)
  | .letStr _ g body, h =>
      le_maxR (or2_max h (symStr0_hasFreeStrVar_le_maxStrVar g)
        fun hb => symStr0_hasFreeStrVar_le_maxStrVar body (if_ne_true hb))

private theorem symBool0_hasFreeStrVar_le_maxStrVar {W : Nat} :
    ∀ (e : SymBool0), e.hasFreeStrVar W = true → W ≤ e.maxStrVar
  | .form _, h => sigmaB0_hasStrVar_le_maxStrVar h
  | .not a, h => symBool0_hasFreeStrVar_le_maxStrVar a h
  | .and a b, h | .or a b, h =>
      or2_max h (symBool0_hasFreeStrVar_le_maxStrVar a) (symBool0_hasFreeStrVar_le_maxStrVar b)
  | .bAll _ _ body, h | .bEx _ _ body, h =>
      or2_max h numTerm_hasStrVar_le_maxStrVar (symBool0_hasFreeStrVar_le_maxStrVar body)
  | .ltNum a b, h => or2_max h (symNum0_hasFreeStrVar_le_maxStrVar a) (symNum0_hasFreeStrVar_le_maxStrVar b)
  | .lenEq g _, h => or2_max h (symStr0_hasFreeStrVar_le_maxStrVar g) numTerm_hasStrVar_le_maxStrVar
  | .letNum _ n body, h => or2_max h (symNum0_hasFreeStrVar_le_maxStrVar n) (symBool0_hasFreeStrVar_le_maxStrVar body)
  | .letMin _ _ cond body, h =>
      or3_max h numTerm_hasStrVar_le_maxStrVar
        (symBool0_hasFreeStrVar_le_maxStrVar cond) (symBool0_hasFreeStrVar_le_maxStrVar body)
  | .letStr _ g body, h =>
      le_maxR (or2_max h (symStr0_hasFreeStrVar_le_maxStrVar g)
        fun hb => symBool0_hasFreeStrVar_le_maxStrVar body (if_ne_true hb))
end

/-- Any free string variable of `h : HVal0` is bounded by `h.maxStrVar`. -/
theorem hVal0_hasFreeStrVar_le_maxStrVar {W : Nat} :
    ∀ {h : HVal0}, h.hasFreeStrVar W = true → W ≤ h.maxStrVar
  | .unit, h => by cases h
  | .pair _ _, h => or2_max h hVal0_hasFreeStrVar_le_maxStrVar hVal0_hasFreeStrVar_le_maxStrVar
  | .num n _, h => or2_max h (symNum0_hasFreeStrVar_le_maxStrVar n) hVal0_hasFreeStrVar_le_maxStrVar
  | .str s _, h => or2_max h (symStr0_hasFreeStrVar_le_maxStrVar s) hVal0_hasFreeStrVar_le_maxStrVar
  | .ite c _ _, h =>
      or3_max h (symBool0_hasFreeStrVar_le_maxStrVar c)
        hVal0_hasFreeStrVar_le_maxStrVar hVal0_hasFreeStrVar_le_maxStrVar
  | .letNum _ n _, h => or2_max h (symNum0_hasFreeStrVar_le_maxStrVar n) hVal0_hasFreeStrVar_le_maxStrVar
  | .letMin _ _ cond _, h =>
      or3_max h numTerm_hasStrVar_le_maxStrVar
        (symBool0_hasFreeStrVar_le_maxStrVar cond) hVal0_hasFreeStrVar_le_maxStrVar
  | .letStr _ g _, h =>
      le_maxR (or2_max h (symStr0_hasFreeStrVar_le_maxStrVar g)
        fun hb => hVal0_hasFreeStrVar_le_maxStrVar (if_ne_true hb))
  | .lamBAll _ body, h => hVal0_hasFreeStrVar_le_maxStrVar (h := body) h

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

local macro "ufnNeg" rec:ident N:ident ψ₁:ident φ₂:ident renN:ident renS:ident freshN:ident symN:ident freshS:ident
    hsame:ident hN:ident hu:ident h:term : tactic =>
  `(tactic| cf2 $φ₂:ident $hsame:ident
    (exact $rec:ident $N:ident $ψ₁:ident $renN:ident $renS:ident $freshN:ident $symN:ident $freshS:ident
      $h (by hN_neg $hN:ident) $hsame:ident $hu:ident))

private theorem adaptH0VarsCore_usedFreeNumVar_le_aux :
    ∀ (N : Nat) (φ₁ : SOFormula) {φ₂ : SOFormula} (renN renS : Nat → Nat)
      (freshN symN freshS : Nat) (h : HVal0) {u : Nat},
      φ₁.astDepth + sizeOf h ≤ N →
      SameStrBinders φ₁ φ₂ →
      h.usedFreeNumVar φ₁ u = true →
      renN u ≤ (adaptH0VarsCore φ₁ φ₂ renN renS freshN symN freshS h).1.maxVar
  | 0, _, _, _, _, _, _, _, h, _, hN, _, _ => by have := hval0_sizeOf_pos h; omega
  | N + 1, φ₁, φ₂, renN, renS, freshN, symN, freshS, h, u, hN, hsame, hu => by
      rw [HVal0.usedFreeNumVar.eq_def] at hu
      by_cases hnq : hasNoStrQuant φ₁ = true
      · simp only [hnq, ↓reduceIte] at hu; cases hu
      · have hnq1 : hasNoStrQuant φ₁ = false := Bool.eq_false_iff.mpr hnq
        simp only [hnq1, Bool.false_eq_true, ↓reduceIte] at hu; unfoldAC hnq1
        cases h with
        | unit => cases hu
        | ite c a b =>
            simp only [HVal0.ite.sizeOf_spec, Bool.or_eq_true] at hN hu; dsimp only [HVal0.maxVar]
            rcases hu with (hc | ha) | hb
            · exact le_maxL (symBool0_mapVars_free_le u c renN renS symN freshS hc)
            · exact le_maxRL (adaptH0VarsCore_usedFreeNumVar_le_aux N φ₁ renN renS freshN _ _ a (by omega) hsame ha)
            · exact le_maxRR (adaptH0VarsCore_usedFreeNumVar_le_aux N φ₁ renN renS
                (freshN + a.numBinders) _ _ b (by omega) hsame hb)
        | letNum x n body =>
            simp only [HVal0.letNum.sizeOf_spec, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hN hu
            dsimp only [HVal0.maxVar]
            rcases hu with hn | ⟨hne, hb⟩
            · exact le_maxRL (symNum0_mapVars_free_le u n renN renS symN freshS hn)
            · let pn := n.mapVars renN renS symN freshS
              exact le_maxRR (updateEnv_ne_le hne (adaptH0VarsCore_usedFreeNumVar_le_aux N φ₁ (φ₂ := φ₂)
                (updateEnv renN x (freshN + body.numBinders)) renS freshN pn.2.1 pn.2.2 body (by omega) hsame hb))
        | letMin x t cond body =>
            simp only [HVal0.letMin.sizeOf_spec, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hN hu
            dsimp only [HVal0.maxVar]; let ren' := updateEnv renN x (freshN + body.numBinders)
            rcases hu with ht | ⟨hne, hc | hb⟩
            · have hle := numTerm_hasVar_mapVar_le_local (numTermMapStr renS t) renN u
                (by rwa [numTermHasVar_numTermMapStr'])
              rw [← numTermMapStr_mapVar_comm] at hle; exact le_maxRL hle
            · exact le_maxRR (le_maxL (updateEnv_ne_le hne (symBool0_mapVars_free_le u cond ren' renS symN freshS hc)))
            · let pc := cond.mapVars ren' renS symN freshS
              exact le_maxRR (le_maxR (updateEnv_ne_le hne (adaptH0VarsCore_usedFreeNumVar_le_aux N φ₁ (φ₂ := φ₂)
                ren' renS freshN pc.2.1 pc.2.2 body (by omega) hsame hb)))
        | letStr Z g body =>
            simp only [HVal0.letStr.sizeOf_spec, Bool.or_eq_true] at hN hu; dsimp only [HVal0.maxVar]
            rcases hu with hg | hb
            · exact le_maxL (symStr0_mapVars_free_le u g renN renS symN freshS hg)
            · exact le_maxR (adaptH0VarsCore_usedFreeNumVar_le_aux N φ₁ renN
                (updateEnv renS Z (g.mapVars renN renS symN freshS).2.2) freshN _ _ body (by omega) hsame hb)
        | pair ha hb =>
            cases φ₁ with
            | neg ψ₁ => ufnNeg adaptH0VarsCore_usedFreeNumVar_le_aux N ψ₁ φ₂ renN renS freshN symN freshS
                hsame hN hu (.pair ha hb)
            | and a₁ b₁ | or a₁ b₁ | imp a₁ b₁ =>
                cf2 φ₂ hsame (
                  simp only [HVal0.pair.sizeOf_spec, SOFormula.astDepth, Bool.or_eq_true] at hN hu
                  dsimp only [HVal0.maxVar]
                  rcases hu with h1 | h2
                  · exact le_maxL (adaptH0VarsCore_usedFreeNumVar_le_aux N a₁ renN renS freshN symN freshS
                      ha (by omega) hsame.1 h1)
                  · exact le_maxR (adaptH0VarsCore_usedFreeNumVar_le_aux N b₁ renN renS
                      (freshN + ha.numBinders) _ _ hb (by omega) hsame.2 h2))
            | _ => cases hu
        | num n r =>
            cases φ₁ with
            | neg ψ₁ => ufnNeg adaptH0VarsCore_usedFreeNumVar_le_aux N ψ₁ φ₂ renN renS freshN symN freshS
                hsame hN hu (.num n r)
            | bAll x₁ _ ψ₁ | bEx x₁ _ ψ₁ =>
                cf2 φ₂ hsame (
                  simp only [HVal0.num.sizeOf_spec, SOFormula.astDepth, Bool.or_eq_true] at hN hu
                  dsimp only [HVal0.maxVar]
                  rcases hu with hn | hr
                  · exact le_maxL (symNum0_mapVars_free_le u n renN renS symN freshS hn)
                  · have hd : (sNum1 x₁ ψ₁ r).astDepth + sizeOf r ≤ N := by rw [astDepth_substNum']; omega
                    exact le_maxR (adaptH0VarsCore_usedFreeNumVar_le_aux N _ renN renS freshN _ _ r hd
                        (sameStrBinders_substNum_var_congr _ _ _ _ hsame)
                        (usedFreeNumVar_substNum_var_irrel x₁ x₁ (ψ₁.maxNumVar + 1) _ u ψ₁ r hr)))
            | _ => cases hu
        | str g r =>
            cases φ₁ with
            | neg ψ₁ => ufnNeg adaptH0VarsCore_usedFreeNumVar_le_aux N ψ₁ φ₂ renN renS freshN symN freshS
                hsame hN hu (.str g r)
            | exStr X₁ _ ψ₁ | allStr X₁ _ ψ₁ =>
                cf2 φ₂ hsame (
                  simp only [HVal0.str.sizeOf_spec, SOFormula.astDepth, Bool.or_eq_true] at hN hu
                  dsimp only [HVal0.maxVar]
                  rcases hu with hg | hr
                  · exact le_maxRL (symStr0_mapVars_free_le u g renN renS symN (freshS + 1) hg)
                  · exact le_maxRR (adaptH0VarsCore_usedFreeNumVar_le_aux N ψ₁ renN _ freshN _ _
                        r (by omega) hsame hr))
            | _ => cases hu
        | lamBAll z body =>
            cases φ₁ with
            | neg ψ₁ => ufnNeg adaptH0VarsCore_usedFreeNumVar_le_aux N ψ₁ φ₂ renN renS freshN symN freshS
                hsame hN hu (.lamBAll z body)
            | bAll x₁ _ ψ₁ | bEx x₁ _ ψ₁ =>
                cases φ₂ with
                | bAll x₂ _ ψ₂ | bEx x₂ _ ψ₂ =>
                    first | exact False.elim hsame | (
                      simp only [HVal0.lamBAll.sizeOf_spec, SOFormula.astDepth, Bool.and_eq_true,
                        decide_eq_true_eq] at hN hu; dsimp only [HVal0.maxVar]
                      have hd : (ψ₁.substNum x₁ (.var z)).astDepth + sizeOf body ≤ N := by
                        rw [astDepth_substNum']; omega
                      exact le_maxR (updateEnv_ne_le hu.1
                        (adaptH0VarsCore_usedFreeNumVar_le_aux N (ψ₁.substNum x₁ (.var z))
                        (φ₂ := ψ₂.substNum x₂ (.var (freshN + body.numBinders)))
                        (updateEnv renN z (freshN + body.numBinders)) renS freshN symN freshS body hd
                        (sameStrBinders_substNum_var_congr _ _ _ _ hsame)
                        (usedFreeNumVar_substNum_var_irrel x₁ x₁ (ψ₁.maxNumVar + 1) z u ψ₁ body hu.2))))
                | _ => exact False.elim hsame
            | _ => cases hu

/-- Every used free numeric variable `u` in `h` under `φ₁` has `renN u ≤ h'.maxVar` when
    `SameStrBinders φ₁ φ₂`. -/
theorem adaptH0VarsCore_usedFreeNumVar_le :
    ∀ (φ₁ φ₂ : SOFormula) (renN renS : Nat → Nat) (freshN symN freshS : Nat) (h : HVal0),
      ∀ (u : Nat),
      SameStrBinders φ₁ φ₂ →
      h.usedFreeNumVar φ₁ u = true →
      renN u ≤ (adaptH0VarsCore φ₁ φ₂ renN renS freshN symN freshS h).1.maxVar
  | φ₁, _, renN, renS, freshN, symN, freshS, h, _, hsame, hu =>
      adaptH0VarsCore_usedFreeNumVar_le_aux (φ₁.astDepth + sizeOf h) φ₁
        renN renS freshN symN freshS h le_rfl hsame hu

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

private theorem usedFreeStrVar_le_maxStrVar_aux :
    ∀ {W : Nat} (N : Nat) {φ : SOFormula} {h : HVal0},
      φ.astDepth + sizeOf h ≤ N → h.usedFreeStrVar φ W = true → W ≤ h.maxStrVar
  | _, 0, _, h, hN, _ => by have := hval0_sizeOf_pos h; omega
  | W, N + 1, φ, h, hN, hu => by
      rw [HVal0.usedFreeStrVar.eq_def] at hu
      by_cases hnq : hasNoStrQuant φ = true
      · simp only [hnq, ↓reduceIte] at hu; cases hu
      · simp only [Bool.eq_false_iff.mpr hnq, Bool.false_eq_true, ↓reduceIte] at hu
        cases h with
        | unit => cases hu
        | ite c a b =>
            dsimp only [HVal0.maxStrVar]; simp only [HVal0.ite.sizeOf_spec] at hN
            exact or3_max hu (symBool0_hasFreeStrVar_le_maxStrVar c)
              (usedFreeStrVar_le_maxStrVar_aux N (h := a) (by omega))
              (usedFreeStrVar_le_maxStrVar_aux N (h := b) (by omega))
        | letNum _ n body =>
            dsimp only [HVal0.maxStrVar]; simp only [HVal0.letNum.sizeOf_spec] at hN
            exact or2_max hu (symNum0_hasFreeStrVar_le_maxStrVar n)
              (usedFreeStrVar_le_maxStrVar_aux N (h := body) (by omega))
        | letMin _ t cond body =>
            dsimp only [HVal0.maxStrVar]; simp only [HVal0.letMin.sizeOf_spec] at hN
            exact or3_max hu numTerm_hasStrVar_le_maxStrVar
              (symBool0_hasFreeStrVar_le_maxStrVar cond)
              (usedFreeStrVar_le_maxStrVar_aux N (h := body) (by omega))
        | letStr _ g body =>
            dsimp only [HVal0.maxStrVar]; simp only [HVal0.letStr.sizeOf_spec] at hN
            exact le_maxR (or2_max hu (symStr0_hasFreeStrVar_le_maxStrVar g)
              fun h => usedFreeStrVar_le_maxStrVar_aux N (by omega) (Bool.and_eq_true _ _ |>.mp h).2)
        | pair ha hb =>
            dsimp only [HVal0.maxStrVar]
            cases φ with
            | neg ψ => exact usedFreeStrVar_le_maxStrVar_aux N (by hN_neg hN) hu
            | and a b | or a b | imp a b =>
                simp only [HVal0.pair.sizeOf_spec, SOFormula.astDepth] at hN
                exact or2_max hu (usedFreeStrVar_le_maxStrVar_aux N (h := ha) (by omega))
                  (usedFreeStrVar_le_maxStrVar_aux N (h := hb) (by omega))
            | _ => cases hu
        | num n r =>
            dsimp only [HVal0.maxStrVar]
            cases φ with
            | neg ψ => exact usedFreeStrVar_le_maxStrVar_aux N (by hN_neg hN) hu
            | bAll x _ ψ | bEx x _ ψ =>
                simp only [HVal0.num.sizeOf_spec, SOFormula.astDepth] at hN
                exact or2_max hu (symNum0_hasFreeStrVar_le_maxStrVar n)
                  fun hr => usedFreeStrVar_le_maxStrVar_aux N (by rw [astDepth_substNum']; omega) hr
            | _ => cases hu
        | str g r =>
            dsimp only [HVal0.maxStrVar]
            cases φ with
            | neg ψ => exact usedFreeStrVar_le_maxStrVar_aux N (by hN_neg hN) hu
            | exStr _ _ ψ | allStr _ _ ψ =>
                simp only [HVal0.str.sizeOf_spec, SOFormula.astDepth] at hN
                exact or2_max hu (symStr0_hasFreeStrVar_le_maxStrVar g)
                  fun h => usedFreeStrVar_le_maxStrVar_aux N (by omega) (Bool.and_eq_true _ _ |>.mp h).2
            | _ => cases hu
        | lamBAll z body =>
            cases φ with
            | neg ψ => exact usedFreeStrVar_le_maxStrVar_aux N (by hN_neg hN) hu
            | bAll x _ ψ | bEx x _ ψ =>
                simp only [HVal0.lamBAll.sizeOf_spec, SOFormula.astDepth] at hN
                have hd : (ψ.substNum x (.var z)).astDepth + sizeOf body ≤ N := by rw [astDepth_substNum']; omega
                exact usedFreeStrVar_le_maxStrVar_aux N (h := body) hd hu
            | _ => cases hu

/-- Any used free string variable of `h` under `φ` is bounded by `h.maxStrVar`. -/
theorem usedFreeStrVar_le_maxStrVar (W : Nat) :
    ∀ (φ : SOFormula) (h : HVal0), h.usedFreeStrVar φ W = true → W ≤ h.maxStrVar
  | φ, h, hu => usedFreeStrVar_le_maxStrVar_aux (φ.astDepth + sizeOf h) le_rfl hu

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
  have := le_maxL (a := a.maxStrVar) (c := b.maxStrVar) le_rfl
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.le_add_right a.bAllCount b.bAllCount))
    (Nat.le_add_right a.strQuantCount b.strQuantCount)
  omega

/-- Right-child bound for `SOFormula.strCap` inside binary connectives. -/
theorem soStrCap_bin_right (a b : SOFormula) :
    b.strCap ≤ max a.maxStrVar b.maxStrVar + 2 * (a.bAllCount + b.bAllCount) *
      (a.strQuantCount + b.strQuantCount) := by
  dsimp only [SOFormula.strCap]
  have := le_maxR (a := b.maxStrVar) (b := a.maxStrVar) le_rfl
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.le_add_left b.bAllCount a.bAllCount))
    (Nat.le_add_left b.strQuantCount a.strQuantCount)
  omega

private theorem soStrCap_str_aux {X : Nat} {t : NumTerm} {ψ : SOFormula} :
    ψ.strCap ≤ max X (max (numTermMaxStrVar t) ψ.maxStrVar) + 2 * ψ.bAllCount * (ψ.strQuantCount + 1) := by
  dsimp only [SOFormula.strCap]
  have := le_maxRR (a := ψ.maxStrVar) (b := X) (c := numTermMaxStrVar t) le_rfl
  have := Nat.mul_le_mul_left (2 * ψ.bAllCount) (Nat.le_add_right ψ.strQuantCount 1)
  omega

/-- Body bound for `SOFormula.strCap` inside `exStr`. -/
theorem soStrCap_exStr_child (X : Nat) (t : NumTerm) (ψ : SOFormula) :
    ψ.strCap ≤ (SOFormula.exStr X t ψ).strCap := soStrCap_str_aux

/-- Body bound for `SOFormula.strCap` inside `allStr`. -/
theorem soStrCap_allStr_child (X : Nat) (t : NumTerm) (ψ : SOFormula) :
    ψ.strCap ≤ (SOFormula.allStr X t ψ).strCap := soStrCap_str_aux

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
  have comm (x v : Nat) (ρ : Nat → Nat) :
      updateEnv (updateEnv ρ x m) v m = updateEnv (updateEnv ρ v m) x m :=
    funext fun y => by by_cases h1 : y = x <;> by_cases h2 : y = v <;> simp [updateEnv, h1, h2]
  have h1 := formulaRel_substNum_left x₁ (.var v₁) ψ₁ (updateEnv ρ₁ v₁ m) σ₁
  have h2 := formulaRel_substNum_right x₂ (.var v₂) ψ₂ (updateEnv ρ₂ v₂ m) σ₂
  simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same] at h1 h2
  have hbL := formulaRel_updateNum_unused_left v₁ m
    (soHasFreeNumVar_false_of_hasAnyNumVar_false ψ₁ (soHasAnyNumVar_of_gt ψ₁ hv₁)) hb
  rw [comm] at hbL
  have h12R := formulaRel_updateNum_unused_right v₂ m
    (soHasFreeNumVar_false_of_hasAnyNumVar_false ψ₂ (soHasAnyNumVar_of_gt ψ₂ hv₂)) (formulaRel_trans h1 hbL)
  rw [comm] at h12R
  exact formulaRel_trans h12R h2

end PNP.SecondOrderPHHierarchy
