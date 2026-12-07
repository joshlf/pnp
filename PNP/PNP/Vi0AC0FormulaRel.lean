/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Vi0AC0SymCore

/-!
# `V⁰` Substitution Stability, `FormulaRel` Equivalence, & `adaptH0Map`

Establishes free/bound variable stability, structural semantic equivalence `FormulaRel`,
symbolic `Sym*`/`HVal0` environment and string-map congruences, and the `adaptH0Map` string-binder
adapter on top of `PNP.Vi0AC0SymCore`:

1. **Section 1 — Free/Bound Variable Stability & `FormulaRel`**:
   - Proves `soHasFreeNumVar_substNum`, `soHasAnyNumVar_substNum_var`, and `FormulaRel`
     invariance under numeric/string substitution and variable freshening.
2. **Section 2 — Symbolic String Mapping & `adaptH0Map`**:
   - Defines `copyStr0`, `Sym*.mapStr0`, `distinctLetStr`, and `adaptH0Map` with exact semantic
     preservation lemmas (`evalSym*_mapStr0`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SecondOrderPHHierarchy

open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BoundedDepthFregeAndInterpolation
open PNP.SecondOrderBoundedArith

/-! ## Section 1: Free-Variable Substitution Stability & Alpha-Congruence -/

/-- Free numeric variable occurrence after numeric substitution in a `NumTerm`. -/
theorem numTermHasVar_substNum (u x : Nat) (s : NumTerm) :
    ∀ t : NumTerm,
      numTermHasVar u (t.substNum x s) =
        ((if u = x then false else numTermHasVar u t) || (numTermHasVar x t && numTermHasVar u s))
  | .var y => by
      dsimp only [NumTerm.substNum, numTermHasVar]
      by_cases hyx : y = x
      · subst hyx; by_cases huy : y = u <;> simp [numTermHasVar, huy]
      · simp only [hyx, ↓reduceIte, numTermHasVar]
        by_cases huy : y = u
        · by_cases hux : u = x
          · subst huy; exact absurd hux hyx
          · simp [huy, hux]
        · by_cases hux : u = x <;> simp [huy, hux, hyx]
  | .zero | .one | .len _ => by simp [NumTerm.substNum, numTermHasVar]
  | .add a b | .mul a b => by
      simp only [NumTerm.substNum, numTermHasVar, numTermHasVar_substNum u x s a,
        numTermHasVar_substNum u x s b]
      by_cases hux : u = x
      · subst hux
        simp only [↓reduceIte, Bool.false_or]
        cases numTermHasVar u a <;> cases numTermHasVar u b <;> cases numTermHasVar u s <;> rfl
      · simp only [hux, ↓reduceIte]
        cases numTermHasVar u a <;> cases numTermHasVar u b <;>
          cases numTermHasVar x a <;> cases numTermHasVar x b <;> cases numTermHasVar u s <;> rfl

/-- String variable occurrence after numeric substitution in a `NumTerm`. -/
theorem numTerm_hasStrVar_substNum (Z x : Nat) (s : NumTerm) :
    ∀ t : NumTerm,
      (t.substNum x s).hasStrVar Z = (t.hasStrVar Z || (numTermHasVar x t && s.hasStrVar Z))
  | .var y => by
      dsimp only [NumTerm.substNum, NumTerm.hasStrVar, numTermHasVar]
      by_cases hyx : y = x <;> simp [hyx, NumTerm.hasStrVar]
  | .zero | .one | .len _ => by simp [NumTerm.substNum, NumTerm.hasStrVar, numTermHasVar]
  | .add a b | .mul a b => by
      simp only [NumTerm.substNum, NumTerm.hasStrVar, numTermHasVar,
        numTerm_hasStrVar_substNum Z x s a, numTerm_hasStrVar_substNum Z x s b]
      cases a.hasStrVar Z <;> cases b.hasStrVar Z <;> cases numTermHasVar x a <;>
        cases numTermHasVar x b <;> cases s.hasStrVar Z <;> rfl

private theorem numTermHasVar_le_maxVar {x : Nat} :
    ∀ {t : NumTerm}, numTermHasVar x t = true → x ≤ t.maxVar
  | .var y, h => by simp only [numTermHasVar, decide_eq_true_eq] at h; subst h; exact le_refl _
  | .add a b, h | .mul a b, h => by
      simp only [numTermHasVar, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact Nat.le_trans (numTermHasVar_le_maxVar h1) (Nat.le_max_left _ _)
      · exact Nat.le_trans (numTermHasVar_le_maxVar h2) (Nat.le_max_right _ _)

private theorem sigmaB0HasFreeNumVar_le_maxVar {x : Nat} :
    ∀ (φ : SigmaB0Form), sigmaB0HasFreeNumVar x φ = true → x ≤ φ.maxVar
  | .eq a b, h | .le a b, h | .lt a b, h => by
      simp only [sigmaB0HasFreeNumVar, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact Nat.le_trans (numTermHasVar_le_maxVar h1) (Nat.le_max_left _ _)
      · exact Nat.le_trans (numTermHasVar_le_maxVar h2) (Nat.le_max_right _ _)
  | .mem t _, h => numTermHasVar_le_maxVar h
  | .neg φ, h => sigmaB0HasFreeNumVar_le_maxVar φ h
  | .and φ ψ, h | .or φ ψ, h => by
      simp only [sigmaB0HasFreeNumVar, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact Nat.le_trans (sigmaB0HasFreeNumVar_le_maxVar φ h1) (Nat.le_max_left _ _)
      · exact Nat.le_trans (sigmaB0HasFreeNumVar_le_maxVar ψ h2) (Nat.le_max_right _ _)
  | .bAll y b φ, h | .bEx y b φ, h => by
      simp only [sigmaB0HasFreeNumVar, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact Nat.le_trans (numTermHasVar_le_maxVar h1)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · split_ifs at h2
        exact Nat.le_trans (sigmaB0HasFreeNumVar_le_maxVar φ h2)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

private theorem soHasFreeNumVar_le_maxNumVar {x : Nat} :
    ∀ (φ : SOFormula), soHasFreeNumVar x φ = true → x ≤ φ.maxNumVar
  | .s0 φ, h => sigmaB0HasFreeNumVar_le_maxVar φ h
  | .neg φ, h => soHasFreeNumVar_le_maxNumVar φ h
  | .and φ ψ, h | .or φ ψ, h | .imp φ ψ, h => by
      simp only [soHasFreeNumVar, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact Nat.le_trans (soHasFreeNumVar_le_maxNumVar φ h1) (Nat.le_max_left _ _)
      · exact Nat.le_trans (soHasFreeNumVar_le_maxNumVar ψ h2) (Nat.le_max_right _ _)
  | .bAll y b φ, h | .bEx y b φ, h => by
      simp only [soHasFreeNumVar, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact Nat.le_trans (numTermHasVar_le_maxVar h1)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · split_ifs at h2
        exact Nat.le_trans (soHasFreeNumVar_le_maxNumVar φ h2)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | .exStr _ t φ, h | .allStr _ t φ, h => by
      simp only [soHasFreeNumVar, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact Nat.le_trans (numTermHasVar_le_maxVar h1) (Nat.le_max_left _ _)
      · exact Nat.le_trans (soHasFreeNumVar_le_maxNumVar φ h2) (Nat.le_max_right _ _)

private theorem numTermHasVar_mapVar (v : Nat) (ren : Nat → Nat) :
    ∀ t : NumTerm,
      numTermHasVar v (t.mapVar ren) = true ↔
        ∃ u ≤ t.maxVar, ren u = v ∧ numTermHasVar u t = true
  | .var y => by
      simp only [NumTerm.mapVar, numTermHasVar, decide_eq_true_eq, NumTerm.maxVar]
      constructor
      · intro h; exact ⟨y, le_refl _, h, rfl⟩
      · rintro ⟨u, hu, heq, rfl⟩; exact heq
  | .zero | .one | .len _ => by simp [NumTerm.mapVar, numTermHasVar]
  | .add a b | .mul a b => by
      simp only [NumTerm.mapVar, numTermHasVar, Bool.or_eq_true, NumTerm.maxVar,
        numTermHasVar_mapVar v ren a, numTermHasVar_mapVar v ren b]
      constructor
      · rintro (⟨u, hu, h1, h2⟩ | ⟨u, hu, h1, h2⟩)
        · exact ⟨u, Nat.le_trans hu (Nat.le_max_left _ _), h1, Or.inl h2⟩
        · exact ⟨u, Nat.le_trans hu (Nat.le_max_right _ _), h1, Or.inr h2⟩
      · rintro ⟨u, _, heq, h1 | h2⟩
        · exact Or.inl ⟨u, numTermHasVar_le_maxVar h1, heq, h1⟩
        · exact Or.inr ⟨u, numTermHasVar_le_maxVar h2, heq, h2⟩

private theorem sigmaB0HasFreeNumVar_freshen :
    ∀ (φ : SigmaB0Form) (ren : Nat → Nat) (next v : Nat),
      (∀ a ≤ φ.maxVar, ren a < next) →
      (sigmaB0HasFreeNumVar v (φ.freshen ren next).1 = true ↔
        ∃ u ≤ φ.maxVar, ren u = v ∧ sigmaB0HasFreeNumVar u φ = true)
  | .eq a b, ren, next, v, hlt | .le a b, ren, next, v, hlt | .lt a b, ren, next, v, hlt => by
      simp only [SigmaB0Form.freshen, sigmaB0HasFreeNumVar, Bool.or_eq_true, SigmaB0Form.maxVar,
        numTermHasVar_mapVar]
      constructor
      · rintro (⟨u, hu, heq, h1⟩ | ⟨u, hu, heq, h2⟩)
        · exact ⟨u, Nat.le_trans hu (Nat.le_max_left _ _), heq, Or.inl h1⟩
        · exact ⟨u, Nat.le_trans hu (Nat.le_max_right _ _), heq, Or.inr h2⟩
      · rintro ⟨u, _, heq, h1 | h2⟩
        · exact Or.inl ⟨u, numTermHasVar_le_maxVar h1, heq, h1⟩
        · exact Or.inr ⟨u, numTermHasVar_le_maxVar h2, heq, h2⟩
  | .mem t _, ren, next, v, _ => by
      simpa [SigmaB0Form.freshen, sigmaB0HasFreeNumVar, SigmaB0Form.maxVar] using
        numTermHasVar_mapVar v ren t
  | .const _, _, _, _, _ => by simp [SigmaB0Form.freshen, sigmaB0HasFreeNumVar]
  | .neg φ, ren, next, v, hlt => sigmaB0HasFreeNumVar_freshen φ ren next v hlt
  | .and φ ψ, ren, next, v, hlt | .or φ ψ, ren, next, v, hlt => by
      have hlt1 : ∀ a ≤ φ.maxVar, ren a < next :=
        fun a ha => hlt a (Nat.le_trans ha (Nat.le_max_left _ _))
      have hge := SigmaB0Form.freshen_le_snd ren φ next
      have hlt2 : ∀ a ≤ ψ.maxVar, ren a < (φ.freshen ren next).2 :=
        fun a ha => Nat.lt_of_lt_of_le (hlt a (Nat.le_trans ha (Nat.le_max_right _ _))) hge
      simp only [SigmaB0Form.freshen, sigmaB0HasFreeNumVar, Bool.or_eq_true,
        sigmaB0HasFreeNumVar_freshen φ ren next v hlt1,
        sigmaB0HasFreeNumVar_freshen ψ ren (φ.freshen ren next).2 v hlt2]
      constructor
      · rintro (⟨u, hu, heq, h1⟩ | ⟨u, hu, heq, h2⟩)
        · exact ⟨u, Nat.le_trans hu (Nat.le_max_left _ _), heq, Or.inl h1⟩
        · exact ⟨u, Nat.le_trans hu (Nat.le_max_right _ _), heq, Or.inr h2⟩
      · rintro ⟨u, _, heq, h1 | h2⟩
        · exact Or.inl ⟨u, sigmaB0HasFreeNumVar_le_maxVar φ h1, heq, h1⟩
        · exact Or.inr ⟨u, sigmaB0HasFreeNumVar_le_maxVar ψ h2, heq, h2⟩
  | .bAll x b φ, ren, next, v, hlt | .bEx x b φ, ren, next, v, hlt => by
      have hltB : ∀ a ≤ φ.maxVar, updateEnv ren x next a < next + 1 := by
        intro a ha
        by_cases hax : a = x
        · subst hax; simp [updateEnv]
        · simp only [updateEnv, hax, ↓reduceIte]
          exact Nat.lt_succ_of_lt (hlt a (Nat.le_trans ha
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
      simp only [SigmaB0Form.freshen, sigmaB0HasFreeNumVar, Bool.or_eq_true,
        numTermHasVar_mapVar]
      constructor
      · rintro (⟨u, hu, heq, h1⟩ | h2)
        · exact ⟨u, Nat.le_trans hu (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)),
            heq, Or.inl h1⟩
        · split_ifs at h2 with hnv
          have ih := (sigmaB0HasFreeNumVar_freshen φ (updateEnv ren x next) (next + 1) v hltB).mp h2
          rcases ih with ⟨u, hu, heq, hφ⟩
          by_cases hux : u = x
          · subst hux; rw [updateEnv_same] at heq; exact absurd heq hnv
          · simp only [updateEnv, hux, ↓reduceIte] at heq
            exact ⟨u, Nat.le_trans hu (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)),
              heq, Or.inr (by simp [Ne.symm hux, hφ])⟩
      · rintro ⟨u, _, heq, h1 | h2⟩
        · exact Or.inl ⟨u, numTermHasVar_le_maxVar h1, heq, h1⟩
        · by_cases hux : u = x
          · subst hux; simp at h2
          · simp only [Ne.symm hux, ↓reduceIte] at h2
            right
            have hvne : next ≠ v := by
              rw [← heq]
              exact Nat.ne_of_gt (hlt u (Nat.le_trans (sigmaB0HasFreeNumVar_le_maxVar φ h2)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
            simp only [hvne, ↓reduceIte]
            refine (sigmaB0HasFreeNumVar_freshen φ (updateEnv ren x next) (next + 1) v hltB).mpr ?_
            exact ⟨u, sigmaB0HasFreeNumVar_le_maxVar φ h2, by simp [updateEnv, hux, heq], h2⟩

private theorem sigmaB0HasFreeNumVar_substNumRaw (u x : Nat) (s : NumTerm) :
    ∀ φ : SigmaB0Form, φ.boundVarsGe (s.maxVar + 1) →
      sigmaB0HasFreeNumVar u (φ.substNumRaw x s) =
        ((if u = x then false else sigmaB0HasFreeNumVar u φ) ||
          (sigmaB0HasFreeNumVar x φ && numTermHasVar u s))
  | .eq a b, _ | .le a b, _ | .lt a b, _ => by
      simp only [SigmaB0Form.substNumRaw, sigmaB0HasFreeNumVar,
        numTermHasVar_substNum u x s a, numTermHasVar_substNum u x s b]
      by_cases hux : u = x
      · subst hux; simp only [↓reduceIte]
        cases numTermHasVar u a <;> cases numTermHasVar u b <;> cases numTermHasVar u s <;> rfl
      · simp only [hux, ↓reduceIte]
        cases numTermHasVar u a <;> cases numTermHasVar u b <;>
          cases numTermHasVar x a <;> cases numTermHasVar x b <;> cases numTermHasVar u s <;> rfl
  | .mem t _, _ => by
      simp only [SigmaB0Form.substNumRaw, sigmaB0HasFreeNumVar, numTermHasVar_substNum u x s t]
  | .const _, _ => by simp [SigmaB0Form.substNumRaw, sigmaB0HasFreeNumVar]
  | .neg φ, h => sigmaB0HasFreeNumVar_substNumRaw u x s φ h
  | .and φ ψ, ⟨h1, h2⟩ | .or φ ψ, ⟨h1, h2⟩ => by
      simp only [SigmaB0Form.substNumRaw, sigmaB0HasFreeNumVar,
        sigmaB0HasFreeNumVar_substNumRaw u x s φ h1, sigmaB0HasFreeNumVar_substNumRaw u x s ψ h2]
      by_cases hux : u = x
      · subst hux; simp only [↓reduceIte]
        cases sigmaB0HasFreeNumVar u φ <;> cases sigmaB0HasFreeNumVar u ψ <;>
          cases numTermHasVar u s <;> rfl
      · simp only [hux, ↓reduceIte]
        cases sigmaB0HasFreeNumVar u φ <;> cases sigmaB0HasFreeNumVar u ψ <;>
          cases sigmaB0HasFreeNumVar x φ <;> cases sigmaB0HasFreeNumVar x ψ <;>
          cases numTermHasVar u s <;> rfl
  | .bAll y b φ, ⟨hy, hφ⟩ | .bEx y b φ, ⟨hy, hφ⟩ => by
      have hys : numTermHasVar y s = false := by
        cases h : numTermHasVar y s with
        | false => rfl
        | true => exact absurd (numTermHasVar_le_maxVar h) (by omega)
      by_cases hyx : y = x
      · subst hyx
        simp only [SigmaB0Form.substNumRaw, ↓reduceIte, sigmaB0HasFreeNumVar,
          numTermHasVar_substNum u y s b]
        by_cases huy : u = y
        · subst huy; simp [hys]
        · have hyu : y ≠ u := Ne.symm huy
          simp only [huy, hyu, ↓reduceIte]
          cases numTermHasVar u b <;> cases numTermHasVar y b <;> cases numTermHasVar u s <;>
            cases sigmaB0HasFreeNumVar u φ <;> rfl
      · simp only [SigmaB0Form.substNumRaw, sigmaB0HasFreeNumVar, hyx, ↓reduceIte,
          numTermHasVar_substNum u x s b, sigmaB0HasFreeNumVar_substNumRaw u x s φ hφ]
        by_cases huy : u = y
        · subst huy
          have hux : u ≠ x := hyx
          simp only [hux, ↓reduceIte, hys, Bool.and_false, Bool.or_false]
        · have hyu : y ≠ u := Ne.symm huy
          simp only [hyu, ↓reduceIte]
          by_cases hux : u = x
          · subst hux; simp only [↓reduceIte]
            cases numTermHasVar u b <;> cases sigmaB0HasFreeNumVar u φ <;>
              cases numTermHasVar u s <;> rfl
          · simp only [hux, ↓reduceIte]
            cases numTermHasVar u b <;> cases numTermHasVar x b <;>
              cases sigmaB0HasFreeNumVar u φ <;> cases sigmaB0HasFreeNumVar x φ <;>
              cases numTermHasVar u s <;> rfl

private theorem sigmaB0HasFreeNumVar_substNum (u x : Nat) (s : NumTerm) (φ : SigmaB0Form) :
    sigmaB0HasFreeNumVar u (φ.substNum x s) =
      ((if u = x then false else sigmaB0HasFreeNumVar u φ) ||
        (sigmaB0HasFreeNumVar x φ && numTermHasVar u s)) := by
  dsimp only [SigmaB0Form.substNum]
  let next := max φ.maxVar s.maxVar + 1
  have hbv : (φ.freshen id next).1.boundVarsGe (s.maxVar + 1) :=
    boundVarsGe_mono (by dsimp only [next]; omega) _ (φ.freshen_boundVarsGe id next)
  rw [sigmaB0HasFreeNumVar_substNumRaw u x s _ hbv]
  have hf1 : ∀ v, sigmaB0HasFreeNumVar v (φ.freshen id next).1 = sigmaB0HasFreeNumVar v φ := by
    intro v
    apply Bool.eq_iff_iff.mpr
    rw [sigmaB0HasFreeNumVar_freshen φ id next v (fun a ha => by dsimp only [id, next]; omega)]
    constructor
    · rintro ⟨w, _, rfl, hw⟩; exact hw
    · intro hv; exact ⟨v, sigmaB0HasFreeNumVar_le_maxVar φ hv, rfl, hv⟩
  rw [hf1 u, hf1 x]

private theorem numTermHasVar_numTermMapStr (u : Nat) (renS : Nat → Nat) :
    ∀ t : NumTerm, numTermHasVar u (numTermMapStr renS t) = numTermHasVar u t
  | .var _ | .zero | .one | .len _ => rfl
  | .add a b | .mul a b => by
      simp only [numTermMapStr, numTermHasVar, numTermHasVar_numTermMapStr u renS a,
        numTermHasVar_numTermMapStr u renS b]

private theorem sigmaB0HasFreeNumVar_sigmaB0MapStr (u : Nat) (renS : Nat → Nat) :
    ∀ φ : SigmaB0Form, sigmaB0HasFreeNumVar u (sigmaB0MapStr renS φ) = sigmaB0HasFreeNumVar u φ
  | .eq a b | .le a b | .lt a b => by
      simp only [sigmaB0MapStr, sigmaB0HasFreeNumVar, numTermHasVar_numTermMapStr]
  | .mem t _ => numTermHasVar_numTermMapStr u renS t
  | .const _ => rfl
  | .neg φ => sigmaB0HasFreeNumVar_sigmaB0MapStr u renS φ
  | .and φ ψ | .or φ ψ => by
      simp only [sigmaB0MapStr, sigmaB0HasFreeNumVar, sigmaB0HasFreeNumVar_sigmaB0MapStr]
  | .bAll _ b φ | .bEx _ b φ => by
      simp only [sigmaB0MapStr, sigmaB0HasFreeNumVar, numTermHasVar_numTermMapStr,
        sigmaB0HasFreeNumVar_sigmaB0MapStr]

private def soBoundsGe (lbN lbS : Nat) : SOFormula → Prop
  | .s0 φ => φ.boundVarsGe lbN
  | .neg φ => soBoundsGe lbN lbS φ
  | .and φ ψ | .or φ ψ | .imp φ ψ => soBoundsGe lbN lbS φ ∧ soBoundsGe lbN lbS ψ
  | .bAll x _ φ | .bEx x _ φ => lbN ≤ x ∧ soBoundsGe lbN lbS φ
  | .exStr X _ φ | .allStr X _ φ => lbS ≤ X ∧ soBoundsGe lbN lbS φ

private theorem soBoundsGe_mono {n₁ n₂ s₁ s₂ : Nat} (hn : n₁ ≤ n₂) (hs : s₁ ≤ s₂) :
    ∀ φ : SOFormula, soBoundsGe n₂ s₂ φ → soBoundsGe n₁ s₁ φ
  | .s0 φ, h => boundVarsGe_mono hn φ h
  | .neg φ, h => soBoundsGe_mono hn hs φ h
  | .and φ ψ, ⟨h1, h2⟩ | .or φ ψ, ⟨h1, h2⟩ | .imp φ ψ, ⟨h1, h2⟩ =>
      ⟨soBoundsGe_mono hn hs φ h1, soBoundsGe_mono hn hs ψ h2⟩
  | .bAll _ _ φ, ⟨hx, h⟩ | .bEx _ _ φ, ⟨hx, h⟩ =>
      ⟨Nat.le_trans hn hx, soBoundsGe_mono hn hs φ h⟩
  | .exStr _ _ φ, ⟨hX, h⟩ | .allStr _ _ φ, ⟨hX, h⟩ =>
      ⟨Nat.le_trans hs hX, soBoundsGe_mono hn hs φ h⟩

private theorem soFreshen_spec :
    ∀ (φ : SOFormula) (renN renS : Nat → Nat) (nextN nextS : Nat),
      nextN ≤ (φ.freshen renN renS nextN nextS).2.1 ∧
      nextS ≤ (φ.freshen renN renS nextN nextS).2.2 ∧
      soBoundsGe nextN nextS (φ.freshen renN renS nextN nextS).1
  | .s0 φ, renN, renS, nextN, nextS =>
      ⟨SigmaB0Form.freshen_le_snd renN (sigmaB0MapStr renS φ) nextN,
       Nat.le_refl nextS,
       SigmaB0Form.freshen_boundVarsGe renN (sigmaB0MapStr renS φ) nextN⟩
  | .neg φ, renN, renS, nextN, nextS => soFreshen_spec φ renN renS nextN nextS
  | .and φ ψ, renN, renS, nextN, nextS
  | .or φ ψ, renN, renS, nextN, nextS
  | .imp φ ψ, renN, renS, nextN, nextS => by
      have h1 := soFreshen_spec φ renN renS nextN nextS
      let p₁ := φ.freshen renN renS nextN nextS
      have h2 := soFreshen_spec ψ renN renS p₁.2.1 p₁.2.2
      exact ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2.1 h2.2.1,
        h1.2.2, soBoundsGe_mono h1.1 h1.2.1 _ h2.2.2⟩
  | .bAll x _ φ, renN, renS, nextN, nextS
  | .bEx x _ φ, renN, renS, nextN, nextS => by
      have h := soFreshen_spec φ (updateEnv renN x nextN) renS (nextN + 1) nextS
      exact ⟨Nat.le_trans (Nat.le_succ nextN) h.1, h.2.1,
        Nat.le_refl nextN, soBoundsGe_mono (Nat.le_succ nextN) (Nat.le_refl nextS) _ h.2.2⟩
  | .exStr X _ φ, renN, renS, nextN, nextS
  | .allStr X _ φ, renN, renS, nextN, nextS => by
      have h := soFreshen_spec φ renN (updateEnv renS X nextS) nextN (nextS + 1)
      exact ⟨h.1, Nat.le_trans (Nat.le_succ nextS) h.2.1,
        Nat.le_refl nextS, soBoundsGe_mono (Nat.le_refl nextN) (Nat.le_succ nextS) _ h.2.2⟩

private theorem soHasFreeNumVar_freshen :
    ∀ (φ : SOFormula) (renN renS : Nat → Nat) (nextN nextS v : Nat),
      (∀ a ≤ φ.maxNumVar, renN a < nextN) →
      (soHasFreeNumVar v (φ.freshen renN renS nextN nextS).1 = true ↔
        ∃ u ≤ φ.maxNumVar, renN u = v ∧ soHasFreeNumVar u φ = true)
  | .s0 φ, renN, renS, nextN, _, v, hlt => by
      dsimp only [SOFormula.freshen, soHasFreeNumVar, SOFormula.maxNumVar]
      rw [sigmaB0HasFreeNumVar_freshen (sigmaB0MapStr renS φ) renN nextN v
        (fun a ha => hlt a (by rwa [sigmaB0MapStr_maxVar] at ha))]
      simp only [sigmaB0MapStr_maxVar, sigmaB0HasFreeNumVar_sigmaB0MapStr]
  | .neg φ, renN, renS, nextN, nextS, v, hlt =>
      soHasFreeNumVar_freshen φ renN renS nextN nextS v hlt
  | .and φ ψ, renN, renS, nextN, nextS, v, hlt
  | .or φ ψ, renN, renS, nextN, nextS, v, hlt
  | .imp φ ψ, renN, renS, nextN, nextS, v, hlt => by
      have hsp := soFreshen_spec φ renN renS nextN nextS
      have hlt1 : ∀ a ≤ φ.maxNumVar, renN a < nextN :=
        fun a ha => hlt a (Nat.le_trans ha (Nat.le_max_left _ _))
      have hlt2 : ∀ a ≤ ψ.maxNumVar, renN a < (φ.freshen renN renS nextN nextS).2.1 :=
        fun a ha => Nat.lt_of_lt_of_le (hlt a (Nat.le_trans ha (Nat.le_max_right _ _))) hsp.1
      simp only [SOFormula.freshen, soHasFreeNumVar, Bool.or_eq_true,
        soHasFreeNumVar_freshen φ renN renS nextN nextS v hlt1,
        soHasFreeNumVar_freshen ψ renN renS _ _ v hlt2]
      constructor
      · rintro (⟨u, hu, heq, h1⟩ | ⟨u, hu, heq, h2⟩)
        · exact ⟨u, Nat.le_trans hu (Nat.le_max_left _ _), heq, Or.inl h1⟩
        · exact ⟨u, Nat.le_trans hu (Nat.le_max_right _ _), heq, Or.inr h2⟩
      · rintro ⟨u, _, heq, h1 | h2⟩
        · exact Or.inl ⟨u, soHasFreeNumVar_le_maxNumVar φ h1, heq, h1⟩
        · exact Or.inr ⟨u, soHasFreeNumVar_le_maxNumVar ψ h2, heq, h2⟩
  | .bAll x b φ, renN, renS, nextN, nextS, v, hlt
  | .bEx x b φ, renN, renS, nextN, nextS, v, hlt => by
      have hltB : ∀ a ≤ φ.maxNumVar, updateEnv renN x nextN a < nextN + 1 := by
        intro a ha
        by_cases hax : a = x
        · subst hax; simp [updateEnv]
        · simp only [updateEnv, hax, ↓reduceIte]
          exact Nat.lt_succ_of_lt (hlt a (Nat.le_trans ha
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
      simp only [SOFormula.freshen, soHasFreeNumVar, Bool.or_eq_true, numTermHasVar_mapVar,
        numTermHasVar_numTermMapStr, numTermMapStr_maxVar]
      constructor
      · rintro (⟨u, hu, heq, h1⟩ | h2)
        · exact ⟨u, Nat.le_trans hu (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)),
            heq, Or.inl h1⟩
        · split_ifs at h2 with hnv
          rcases (soHasFreeNumVar_freshen φ (updateEnv renN x nextN) renS (nextN + 1) nextS v hltB).mp h2
            with ⟨u, hu, heq, hφ⟩
          by_cases hux : u = x
          · subst hux; rw [updateEnv_same] at heq; exact absurd heq hnv
          · simp only [updateEnv, hux, ↓reduceIte] at heq
            exact ⟨u, Nat.le_trans hu (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)),
              heq, Or.inr (by simp [Ne.symm hux, hφ])⟩
      · rintro ⟨u, _, heq, h1 | h2⟩
        · exact Or.inl ⟨u, numTermHasVar_le_maxVar h1, heq, h1⟩
        · by_cases hux : u = x
          · subst hux; simp at h2
          · simp only [Ne.symm hux, ↓reduceIte] at h2
            right
            have hvne : nextN ≠ v := by
              rw [← heq]
              exact Nat.ne_of_gt (hlt u (Nat.le_trans (soHasFreeNumVar_le_maxNumVar φ h2)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
            simp only [hvne, ↓reduceIte]
            exact (soHasFreeNumVar_freshen φ (updateEnv renN x nextN) renS (nextN + 1) nextS v hltB).mpr
              ⟨u, soHasFreeNumVar_le_maxNumVar φ h2, by simp [updateEnv, hux, heq], h2⟩
  | .exStr X t φ, renN, renS, nextN, nextS, v, hlt
  | .allStr X t φ, renN, renS, nextN, nextS, v, hlt => by
      have hltφ : ∀ a ≤ φ.maxNumVar, renN a < nextN :=
        fun a ha => hlt a (Nat.le_trans ha (Nat.le_max_right _ _))
      simp only [SOFormula.freshen, soHasFreeNumVar, Bool.or_eq_true, numTermHasVar_mapVar,
        numTermHasVar_numTermMapStr, numTermMapStr_maxVar,
        soHasFreeNumVar_freshen φ renN (updateEnv renS X nextS) nextN (nextS + 1) v hltφ]
      constructor
      · rintro (⟨u, hu, heq, h1⟩ | ⟨u, hu, heq, h2⟩)
        · exact ⟨u, Nat.le_trans hu (Nat.le_max_left _ _), heq, Or.inl h1⟩
        · exact ⟨u, Nat.le_trans hu (Nat.le_max_right _ _), heq, Or.inr h2⟩
      · rintro ⟨u, _, heq, h1 | h2⟩
        · exact Or.inl ⟨u, numTermHasVar_le_maxVar h1, heq, h1⟩
        · exact Or.inr ⟨u, soHasFreeNumVar_le_maxNumVar φ h2, heq, h2⟩

private theorem soHasFreeNumVar_substNumRaw (u x : Nat) (s : NumTerm) :
    ∀ φ : SOFormula, soBoundsGe (s.maxVar + 1) 0 φ →
      soHasFreeNumVar u (φ.substNumRaw x s) =
        ((if u = x then false else soHasFreeNumVar u φ) || (soHasFreeNumVar x φ && numTermHasVar u s))
  | .s0 φ, _ => sigmaB0HasFreeNumVar_substNum u x s φ
  | .neg φ, h => soHasFreeNumVar_substNumRaw u x s φ h
  | .and φ ψ, ⟨h1, h2⟩ | .or φ ψ, ⟨h1, h2⟩ | .imp φ ψ, ⟨h1, h2⟩ => by
      simp only [SOFormula.substNumRaw, soHasFreeNumVar,
        soHasFreeNumVar_substNumRaw u x s φ h1, soHasFreeNumVar_substNumRaw u x s ψ h2]
      by_cases hux : u = x
      · subst hux; simp only [↓reduceIte]
        cases soHasFreeNumVar u φ <;> cases soHasFreeNumVar u ψ <;> cases numTermHasVar u s <;> rfl
      · simp only [hux, ↓reduceIte]
        cases soHasFreeNumVar u φ <;> cases soHasFreeNumVar u ψ <;>
          cases soHasFreeNumVar x φ <;> cases soHasFreeNumVar x ψ <;> cases numTermHasVar u s <;> rfl
  | .bAll y b φ, ⟨hy, hφ⟩ | .bEx y b φ, ⟨hy, hφ⟩ => by
      have hys : numTermHasVar y s = false := by
        cases h : numTermHasVar y s with
        | false => rfl
        | true => exact absurd (numTermHasVar_le_maxVar h) (by omega)
      by_cases hyx : y = x
      · subst hyx
        simp only [SOFormula.substNumRaw, ↓reduceIte, soHasFreeNumVar, numTermHasVar_substNum u y s b]
        by_cases huy : u = y
        · subst huy; simp [hys]
        · have hyu : y ≠ u := Ne.symm huy
          simp only [huy, hyu, ↓reduceIte]
          cases numTermHasVar u b <;> cases numTermHasVar y b <;> cases numTermHasVar u s <;>
            cases soHasFreeNumVar u φ <;> rfl
      · simp only [SOFormula.substNumRaw, soHasFreeNumVar, hyx, ↓reduceIte,
          numTermHasVar_substNum u x s b, soHasFreeNumVar_substNumRaw u x s φ hφ]
        by_cases huy : u = y
        · subst huy
          have hux : u ≠ x := hyx
          simp only [hux, ↓reduceIte, hys, Bool.and_false, Bool.or_false]
        · have hyu : y ≠ u := Ne.symm huy
          simp only [hyu, ↓reduceIte]
          by_cases hux : u = x
          · subst hux; simp only [↓reduceIte]
            cases numTermHasVar u b <;> cases soHasFreeNumVar u φ <;> cases numTermHasVar u s <;> rfl
          · simp only [hux, ↓reduceIte]
            cases numTermHasVar u b <;> cases numTermHasVar x b <;>
              cases soHasFreeNumVar u φ <;> cases soHasFreeNumVar x φ <;> cases numTermHasVar u s <;> rfl
  | .exStr _ t φ, ⟨_, hφ⟩ | .allStr _ t φ, ⟨_, hφ⟩ => by
      simp only [SOFormula.substNumRaw, soHasFreeNumVar, numTermHasVar_substNum u x s t,
        soHasFreeNumVar_substNumRaw u x s φ hφ]
      by_cases hux : u = x
      · subst hux; simp only [↓reduceIte]
        cases numTermHasVar u t <;> cases soHasFreeNumVar u φ <;> cases numTermHasVar u s <;> rfl
      · simp only [hux, ↓reduceIte]
        cases numTermHasVar u t <;> cases soHasFreeNumVar u φ <;>
          cases numTermHasVar x t <;> cases soHasFreeNumVar x φ <;> cases numTermHasVar u s <;> rfl

/-- Substituting a term for `x` only introduces `u` freely if `u` was already free or in `s`. -/
theorem soHasFreeNumVar_substNum (u x : Nat) (s : NumTerm) :
    ∀ φ : SOFormula,
      soHasFreeNumVar u (φ.substNum x s) =
        ((if u = x then false else soHasFreeNumVar u φ) || (soHasFreeNumVar x φ && numTermHasVar u s))
  | .s0 φ => sigmaB0HasFreeNumVar_substNum u x s φ
  | .neg φ => soHasFreeNumVar_substNum u x s φ
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      simp only [SOFormula.substNum, soHasFreeNumVar,
        soHasFreeNumVar_substNum u x s φ, soHasFreeNumVar_substNum u x s ψ]
      by_cases hux : u = x
      · subst hux; simp only [↓reduceIte]
        cases soHasFreeNumVar u φ <;> cases soHasFreeNumVar u ψ <;> cases numTermHasVar u s <;> rfl
      · simp only [hux, ↓reduceIte]
        cases soHasFreeNumVar u φ <;> cases soHasFreeNumVar u ψ <;>
          cases soHasFreeNumVar x φ <;> cases soHasFreeNumVar x ψ <;> cases numTermHasVar u s <;> rfl
  | .bAll y b φ | .bEx y b φ => by
      dsimp only [SOFormula.substNum]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, soHasFreeNumVar, numTermHasVar_substNum u y s b]
        by_cases huy : u = y
        · subst huy; simp only [↓reduceIte, Bool.false_and, Bool.or_false]
        · have hyu : y ≠ u := Ne.symm huy
          simp only [huy, hyu, ↓reduceIte]
          cases numTermHasVar u b <;> cases numTermHasVar y b <;> cases numTermHasVar u s <;>
            cases soHasFreeNumVar u φ <;> rfl
      · by_cases hys : y ≤ s.maxVar
        · simp only [hyx, hys, ↓reduceIte]
          set nextN := max φ.maxNumVar (max x (max y s.maxVar)) + 1
          set nextS := max φ.maxStrVar (numTermMaxStrVar s) + 1
          have hsp := (soFreshen_spec φ (updateEnv id y nextN) id (nextN + 1) nextS).2.2
          have hbg := soBoundsGe_mono (n₁ := s.maxVar + 1) (s₁ := 0) (by omega) (by omega) _ hsp
          simp only [soHasFreeNumVar, numTermHasVar_substNum u x s b,
            soHasFreeNumVar_substNumRaw u x s _ hbg]
          have hf : ∀ v, v ≠ nextN →
              soHasFreeNumVar v (φ.freshen (updateEnv id y nextN) id (nextN + 1) nextS).1 =
                (if v = y then false else soHasFreeNumVar v φ) := by
            intro v hvn
            apply Bool.eq_iff_iff.mpr
            rw [soHasFreeNumVar_freshen φ (updateEnv id y nextN) id (nextN + 1) nextS v
              (fun a ha => by by_cases hay : a = y <;> simp [updateEnv, hay, nextN]; omega)]
            constructor
            · rintro ⟨w, _, heq, hw⟩
              by_cases hwy : w = y
              · subst hwy; rw [updateEnv_same] at heq; exact absurd heq.symm hvn
              · simp only [updateEnv, hwy, ↓reduceIte, id] at heq
                subst heq; simp [hwy, hw]
            · intro h
              by_cases hvy : v = y
              · subst hvy; simp at h
              · simp only [hvy, ↓reduceIte] at h
                exact ⟨v, soHasFreeNumVar_le_maxNumVar φ h, by simp [updateEnv, hvy], h⟩
          have hxn : x ≠ nextN := by dsimp only [nextN]; omega
          have hxy : x ≠ y := Ne.symm hyx
          by_cases hun : u = nextN
          · subst hun
            have hus : numTermHasVar nextN s = false := by
              cases h : numTermHasVar nextN s with
              | false => rfl | true => exact absurd (numTermHasVar_le_maxVar h) (by dsimp only [nextN]; omega)
            have huφ : soHasFreeNumVar nextN φ = false := by
              cases h : soHasFreeNumVar nextN φ with
              | false => rfl | true => exact absurd (soHasFreeNumVar_le_maxNumVar φ h) (by dsimp only [nextN]; omega)
            have hnx : nextN ≠ x := by dsimp only [nextN]; omega
            have hyn : y ≠ nextN := by dsimp only [nextN]; omega
            simp only [soHasFreeNumVar, numTermHasVar_substNum nextN x s b, hus, huφ, hnx, hyn,
              ↓reduceIte, Bool.and_false, Bool.or_false]
          · simp only [soHasFreeNumVar, numTermHasVar_substNum u x s b,
              soHasFreeNumVar_substNumRaw u x s _ hbg, hf u hun, hf x hxn, hxy, Ne.symm hun, ↓reduceIte]
            by_cases huy : u = y
            · subst huy; simp only [↓reduceIte]
              by_cases hus : numTermHasVar u s = true
              · have hux : u ≠ x := hyx
                cases numTermHasVar u b <;> cases numTermHasVar x b <;>
                  cases soHasFreeNumVar u φ <;> cases soHasFreeNumVar x φ <;> simp [hus, hux, hyx]
              · simp only [Bool.not_eq_true] at hus
                cases numTermHasVar u b <;> cases numTermHasVar x b <;>
                  cases soHasFreeNumVar u φ <;> cases soHasFreeNumVar x φ <;> simp [hus, hyx]
            · have hyu : y ≠ u := Ne.symm huy
              simp only [huy, hyu, ↓reduceIte]
              by_cases hux : u = x
              · subst hux; simp only [hyx, ↓reduceIte]
                cases numTermHasVar u b <;> cases soHasFreeNumVar u φ <;> cases numTermHasVar u s <;> rfl
              · simp only [hux, hyx, ↓reduceIte]
                cases numTermHasVar u b <;> cases numTermHasVar x b <;>
                  cases soHasFreeNumVar u φ <;> cases soHasFreeNumVar x φ <;> cases numTermHasVar u s <;> rfl
        · simp only [hyx, hys, ↓reduceIte]
          have hys' : numTermHasVar y s = false := by
            cases h : numTermHasVar y s with
            | false => rfl | true => exact absurd (numTermHasVar_le_maxVar h) (by omega)
          simp only [soHasFreeNumVar, numTermHasVar_substNum u x s b, soHasFreeNumVar_substNum u x s φ]
          by_cases huy : u = y
          · subst huy
            have hux : u ≠ x := hyx
            simp only [hux, ↓reduceIte, hys', Bool.and_false, Bool.or_false]
          · have hyu : y ≠ u := Ne.symm huy
            simp only [hyu, hyx, ↓reduceIte]
            by_cases hux : u = x
            · subst hux; simp only [↓reduceIte]
              cases numTermHasVar u b <;> cases soHasFreeNumVar u φ <;> cases numTermHasVar u s <;> rfl
            · simp only [hux, ↓reduceIte]
              cases numTermHasVar u b <;> cases numTermHasVar x b <;>
                cases soHasFreeNumVar u φ <;> cases soHasFreeNumVar x φ <;> cases numTermHasVar u s <;> rfl
  | .exStr X t φ | .allStr X t φ => by
      dsimp only [SOFormula.substNum]
      by_cases hXs : s.hasStrVar X = true
      · simp only [hXs, ↓reduceIte]
        set nextN := max φ.maxNumVar (max x s.maxVar) + 1
        set nextS := max φ.maxStrVar (max X (numTermMaxStrVar s)) + 1
        have hsp := (soFreshen_spec φ id (updateEnv id X nextS) nextN (nextS + 1)).2.2
        have hbg := soBoundsGe_mono (n₁ := s.maxVar + 1) (s₁ := 0) (by omega) (by omega) _ hsp
        simp only [soHasFreeNumVar, numTermHasVar_substNum u x s t,
          soHasFreeNumVar_substNumRaw u x s _ hbg]
        have hf : ∀ v, v ≠ nextN →
            soHasFreeNumVar v (φ.freshen id (updateEnv id X nextS) nextN (nextS + 1)).1 =
              soHasFreeNumVar v φ := by
          intro v hvn
          apply Bool.eq_iff_iff.mpr
          rw [soHasFreeNumVar_freshen φ id (updateEnv id X nextS) nextN (nextS + 1) v
            (fun a ha => by dsimp only [id, nextN]; omega)]
          exact ⟨fun ⟨w, _, heq, hw⟩ => by dsimp only [id] at heq; subst heq; exact hw,
            fun hv => ⟨v, soHasFreeNumVar_le_maxNumVar φ hv, rfl, hv⟩⟩
        have hxn : x ≠ nextN := by dsimp only [nextN]; omega
        rw [hf x hxn]
        by_cases hun : u = nextN
        · have hus : numTermHasVar u s = false := by
            cases h : numTermHasVar u s with
            | false => rfl | true => exact absurd (numTermHasVar_le_maxVar h) (by dsimp only [nextN] at hun; omega)
          have huφ : soHasFreeNumVar u φ = false := by
            cases h : soHasFreeNumVar u φ with
            | false => rfl
            | true => exact absurd (soHasFreeNumVar_le_maxNumVar φ h) (by dsimp only [nextN] at hun; omega)
          have huf : soHasFreeNumVar u (φ.freshen id (updateEnv id X nextS) nextN (nextS + 1)).1 = false := by
            cases h : soHasFreeNumVar u (φ.freshen id (updateEnv id X nextS) nextN (nextS + 1)).1 with
            | false => rfl
            | true =>
                rcases (soHasFreeNumVar_freshen φ id (updateEnv id X nextS) nextN (nextS + 1) u
                  (fun a ha => by dsimp only [id, nextN]; omega)).mp h with ⟨w, hw, heq, _⟩
                dsimp only [id] at heq; rw [heq, hun] at hw
                exact absurd hw (by dsimp only [nextN]; omega)
          have hux : u ≠ x := by dsimp only [nextN] at hun; omega
          simp only [hux, ↓reduceIte, hus, huφ, huf, Bool.and_false, Bool.or_false, Bool.false_or]
        · rw [hf u hun]
          by_cases hux : u = x
          · subst hux; simp only [↓reduceIte]
            cases numTermHasVar u t <;> cases soHasFreeNumVar u φ <;> cases numTermHasVar u s <;> rfl
          · simp only [hux, ↓reduceIte]
            cases numTermHasVar u t <;> cases soHasFreeNumVar u φ <;>
              cases numTermHasVar x t <;> cases soHasFreeNumVar x φ <;> cases numTermHasVar u s <;> rfl
      · have hXsF : s.hasStrVar X = false := Bool.eq_false_iff.mpr hXs
        simp only [hXsF, Bool.false_eq_true, ↓reduceIte, soHasFreeNumVar,
          numTermHasVar_substNum u x s t, soHasFreeNumVar_substNum u x s φ]
        by_cases hux : u = x
        · subst hux; simp only [↓reduceIte]
          cases numTermHasVar u t <;> cases soHasFreeNumVar u φ <;> cases numTermHasVar u s <;> rfl
        · simp only [hux, ↓reduceIte]
          cases numTermHasVar u t <;> cases soHasFreeNumVar u φ <;>
            cases numTermHasVar x t <;> cases soHasFreeNumVar x φ <;> cases numTermHasVar u s <;> rfl

/-- Symbolic copy of a string variable `Z` as a `SigmaB0StrDef`-backed `SymStr0`. -/
def copyStr0 (Z : Nat) : SymStr0 :=
  .ofDef { lenTerm := .len Z, bitVar := 0, bitForm := .mem (.var 0) Z }

/-- Evaluating `copyStr0 Z` returns `σ Z` identically. -/
theorem evalSymStr0_copyStr0 (Z : Nat) (ρ : Nat → Nat) (σ : Nat → Word) :
    evalSymStr0 ρ σ (copyStr0 Z) = σ Z := by
  dsimp only [copyStr0, evalSymStr0]
  apply List.ext_getElem
  · rw [SigmaB0StrDef.eval_length]; rfl
  · intro i hi1 hi2
    have hlk (w : Word) (hj : i < w.length) : w[i] = OracleCircuit.lookup w i := by
      simp [OracleCircuit.lookup, hj]
    rw [hlk _ hi1, hlk _ hi2, SigmaB0StrDef.eval_lookup]
    rw [SigmaB0StrDef.eval_length] at hi1
    have hlt : decide (i < NumTerm.eval ρ σ (.len Z)) = true := decide_eq_true hi1
    dsimp only [satSigmaB0]
    rw [hlt, Bool.true_and]
    simp [NumTerm.eval, NumTerm.evalLen, updateEnv_same, OracleCircuit.lookup, hi2]

/-- `NumTerm.eval` depends only on variables up to `t.maxVar` and `numTermMaxStrVar t`. -/
theorem numTerm_eval_congr_envs (t : NumTerm) (ρ₁ ρ₂ : Nat → Nat) (σ₁ σ₂ : Nat → Word)
    (hρ : ∀ y ≤ t.maxVar, ρ₁ y = ρ₂ y) (hσ : ∀ Z ≤ numTermMaxStrVar t, σ₁ Z = σ₂ Z) :
    t.eval ρ₁ σ₁ = t.eval ρ₂ σ₂ := by
  induction t with
  | var y => exact hρ y (by simp [NumTerm.maxVar])
  | zero | one => rfl
  | len Z =>
      dsimp only [NumTerm.eval, NumTerm.evalLen]
      rw [hσ Z (by simp [numTermMaxStrVar])]
  | add a b iha ihb =>
      dsimp only [NumTerm.maxVar, numTermMaxStrVar] at hρ hσ
      dsimp only [NumTerm.eval] at iha ihb
      dsimp only [NumTerm.eval, NumTerm.evalLen]
      rw [iha (fun y hy => hρ y (by omega)) (fun Z hZ => hσ Z (by omega)),
        ihb (fun y hy => hρ y (by omega)) (fun Z hZ => hσ Z (by omega))]
  | mul a b iha ihb =>
      dsimp only [NumTerm.maxVar, numTermMaxStrVar] at hρ hσ
      dsimp only [NumTerm.eval] at iha ihb
      dsimp only [NumTerm.eval, NumTerm.evalLen]
      rw [iha (fun y hy => hρ y (by omega)) (fun Z hZ => hσ Z (by omega)),
        ihb (fun y hy => hρ y (by omega)) (fun Z hZ => hσ Z (by omega))]

/-- `satSigmaB0` depends only on variables up to `φ.maxVar` and `sigmaB0MaxStrVar φ`. -/
theorem satSigmaB0_congr_envs :
    ∀ (φ : SigmaB0Form) (ρ₁ ρ₂ : Nat → Nat) (σ₁ σ₂ : Nat → Word),
      (∀ y ≤ φ.maxVar, ρ₁ y = ρ₂ y) →
      (∀ Z ≤ sigmaB0MaxStrVar φ, σ₁ Z = σ₂ Z) →
      satSigmaB0 ρ₁ σ₁ φ = satSigmaB0 ρ₂ σ₂ φ
  | .eq a b, ρ₁, ρ₂, σ₁, σ₂, hρ, hσ => by
      dsimp only [SigmaB0Form.maxVar, sigmaB0MaxStrVar] at hρ hσ
      dsimp only [satSigmaB0]
      rw [numTerm_eval_congr_envs a ρ₁ ρ₂ σ₁ σ₂ (fun y hy => hρ y (by omega)) (fun Z hZ => hσ Z (by omega)),
        numTerm_eval_congr_envs b ρ₁ ρ₂ σ₁ σ₂ (fun y hy => hρ y (by omega)) (fun Z hZ => hσ Z (by omega))]
  | .le a b, ρ₁, ρ₂, σ₁, σ₂, hρ, hσ => by
      dsimp only [SigmaB0Form.maxVar, sigmaB0MaxStrVar] at hρ hσ
      dsimp only [satSigmaB0]
      rw [numTerm_eval_congr_envs a ρ₁ ρ₂ σ₁ σ₂ (fun y hy => hρ y (by omega)) (fun Z hZ => hσ Z (by omega)),
        numTerm_eval_congr_envs b ρ₁ ρ₂ σ₁ σ₂ (fun y hy => hρ y (by omega)) (fun Z hZ => hσ Z (by omega))]
  | .lt a b, ρ₁, ρ₂, σ₁, σ₂, hρ, hσ => by
      dsimp only [SigmaB0Form.maxVar, sigmaB0MaxStrVar] at hρ hσ
      dsimp only [satSigmaB0]
      rw [numTerm_eval_congr_envs a ρ₁ ρ₂ σ₁ σ₂ (fun y hy => hρ y (by omega)) (fun Z hZ => hσ Z (by omega)),
        numTerm_eval_congr_envs b ρ₁ ρ₂ σ₁ σ₂ (fun y hy => hρ y (by omega)) (fun Z hZ => hσ Z (by omega))]
  | .mem t Z, ρ₁, ρ₂, σ₁, σ₂, hρ, hσ => by
      dsimp only [SigmaB0Form.maxVar, sigmaB0MaxStrVar] at hρ hσ
      dsimp only [satSigmaB0]
      rw [numTerm_eval_congr_envs t ρ₁ ρ₂ σ₁ σ₂ (fun y hy => hρ y (by omega)) (fun Z' hZ' => hσ Z' (by omega)),
        hσ Z (by omega)]
  | .const _, _, _, _, _, _, _ => rfl
  | .neg φ, ρ₁, ρ₂, σ₁, σ₂, hρ, hσ =>
      congrArg (!·) (satSigmaB0_congr_envs φ ρ₁ ρ₂ σ₁ σ₂ hρ hσ)
  | .and φ ψ, ρ₁, ρ₂, σ₁, σ₂, hρ, hσ => by
      dsimp only [SigmaB0Form.maxVar, sigmaB0MaxStrVar] at hρ hσ
      dsimp only [satSigmaB0]
      rw [satSigmaB0_congr_envs φ ρ₁ ρ₂ σ₁ σ₂ (fun y hy => hρ y (by omega)) (fun Z hZ => hσ Z (by omega)),
        satSigmaB0_congr_envs ψ ρ₁ ρ₂ σ₁ σ₂ (fun y hy => hρ y (by omega)) (fun Z hZ => hσ Z (by omega))]
  | .or φ ψ, ρ₁, ρ₂, σ₁, σ₂, hρ, hσ => by
      dsimp only [SigmaB0Form.maxVar, sigmaB0MaxStrVar] at hρ hσ
      dsimp only [satSigmaB0]
      rw [satSigmaB0_congr_envs φ ρ₁ ρ₂ σ₁ σ₂ (fun y hy => hρ y (by omega)) (fun Z hZ => hσ Z (by omega)),
        satSigmaB0_congr_envs ψ ρ₁ ρ₂ σ₁ σ₂ (fun y hy => hρ y (by omega)) (fun Z hZ => hσ Z (by omega))]
  | .bAll x b φ, ρ₁, ρ₂, σ₁, σ₂, hρ, hσ => by
      dsimp only [SigmaB0Form.maxVar, sigmaB0MaxStrVar] at hρ hσ
      dsimp only [satSigmaB0]
      rw [numTerm_eval_congr_envs b ρ₁ ρ₂ σ₁ σ₂ (fun y hy => hρ y (by omega)) (fun Z hZ => hσ Z (by omega))]
      congr 1; funext k
      exact satSigmaB0_congr_envs φ (updateEnv ρ₁ x k) (updateEnv ρ₂ x k) σ₁ σ₂
        (fun y hy => by by_cases hyx : y = x <;> simp [updateEnv, hyx]; exact hρ y (by omega))
        (fun Z hZ => hσ Z (by omega))
  | .bEx x b φ, ρ₁, ρ₂, σ₁, σ₂, hρ, hσ => by
      dsimp only [SigmaB0Form.maxVar, sigmaB0MaxStrVar] at hρ hσ
      dsimp only [satSigmaB0]
      rw [numTerm_eval_congr_envs b ρ₁ ρ₂ σ₁ σ₂ (fun y hy => hρ y (by omega)) (fun Z hZ => hσ Z (by omega))]
      congr 1; funext k
      exact satSigmaB0_congr_envs φ (updateEnv ρ₁ x k) (updateEnv ρ₂ x k) σ₁ σ₂
        (fun y hy => by by_cases hyx : y = x <;> simp [updateEnv, hyx]; exact hρ y (by omega))
        (fun Z hZ => hσ Z (by omega))

private theorem strDef_eval_congr_envs (F : SigmaB0StrDef) (ρ₁ ρ₂ : Nat → Nat) (σ₁ σ₂ : Nat → Word)
    (hρ : ∀ y ≤ F.maxVar, ρ₁ y = ρ₂ y) (hσ : ∀ Z ≤ strDefMaxStrVar F, σ₁ Z = σ₂ Z) :
    F.eval ρ₁ σ₁ = F.eval ρ₂ σ₂ := by
  dsimp only [SigmaB0StrDef.maxVar, strDefMaxStrVar] at hρ hσ
  have hlen : F.lenTerm.eval ρ₁ σ₁ = F.lenTerm.eval ρ₂ σ₂ :=
    numTerm_eval_congr_envs F.lenTerm ρ₁ ρ₂ σ₁ σ₂
      (fun y hy => hρ y (by omega)) (fun Z hZ => hσ Z (by omega))
  apply List.ext_getElem
  · rw [SigmaB0StrDef.eval_length, SigmaB0StrDef.eval_length, hlen]
  · intro i hi1 hi2
    have hlk (w : Word) (hj : i < w.length) : w[i] = OracleCircuit.lookup w i := by
      simp [OracleCircuit.lookup, hj]
    rw [hlk _ hi1, hlk _ hi2, SigmaB0StrDef.eval_lookup, SigmaB0StrDef.eval_lookup]
    rw [SigmaB0StrDef.eval_length] at hi1 hi2
    simp only [hi1, hi2, decide_true, Bool.true_and]

    refine congrArg (true && ·) ?_
    exact satSigmaB0_congr_envs F.bitForm (updateEnv ρ₁ F.bitVar i) (updateEnv ρ₂ F.bitVar i) σ₁ σ₂
      (fun y hy => by by_cases hyb : y = F.bitVar <;> simp [updateEnv, hyb]; exact hρ y (by omega))
      (fun Z hZ => hσ Z (by omega))

mutual
/-- Maximum string variable index appearing in `SymNum0`. -/
def SymNum0.maxStrVar : SymNum0 → Nat
  | .term t => numTermMaxStrVar t
  | .ite c a b => max c.maxStrVar (max a.maxStrVar b.maxStrVar)
  | .letNum _ n body => max n.maxStrVar body.maxStrVar
  | .letMin _ t cond body => max (numTermMaxStrVar t) (max cond.maxStrVar body.maxStrVar)
  | .letStr Z g body => max Z (max g.maxStrVar body.maxStrVar)

/-- Maximum string variable index appearing in `SymStr0`. -/
def SymStr0.maxStrVar : SymStr0 → Nat
  | .ofDef F => strDefMaxStrVar F
  | .ite c a b => max c.maxStrVar (max a.maxStrVar b.maxStrVar)
  | .letNum _ n body => max n.maxStrVar body.maxStrVar
  | .letMin _ t cond body => max (numTermMaxStrVar t) (max cond.maxStrVar body.maxStrVar)
  | .letStr Z g body => max Z (max g.maxStrVar body.maxStrVar)

/-- Maximum string variable index appearing in `SymBool0`. -/
def SymBool0.maxStrVar : SymBool0 → Nat
  | .form φ => sigmaB0MaxStrVar φ
  | .not a => a.maxStrVar
  | .and a b | .or a b => max a.maxStrVar b.maxStrVar
  | .bAll _ b body | .bEx _ b body => max (numTermMaxStrVar b) body.maxStrVar
  | .ltNum a b => max a.maxStrVar b.maxStrVar
  | .lenEq g t => max g.maxStrVar (numTermMaxStrVar t)
  | .letNum _ n body => max n.maxStrVar body.maxStrVar
  | .letMin _ t cond body => max (numTermMaxStrVar t) (max cond.maxStrVar body.maxStrVar)
  | .letStr Z g body => max Z (max g.maxStrVar body.maxStrVar)
end

/-- Maximum string variable index appearing in `HVal0`. -/
def HVal0.maxStrVar : HVal0 → Nat
  | .unit => 0
  | .pair a b => max a.maxStrVar b.maxStrVar
  | .num n r => max n.maxStrVar r.maxStrVar
  | .str s r => max s.maxStrVar r.maxStrVar
  | .ite c a b => max c.maxStrVar (max a.maxStrVar b.maxStrVar)
  | .letNum _ n body => max n.maxStrVar body.maxStrVar
  | .letMin _ t cond body => max (numTermMaxStrVar t) (max cond.maxStrVar body.maxStrVar)
  | .letStr Z g body => max Z (max g.maxStrVar body.maxStrVar)
  | .lamBAll _ body => body.maxStrVar

mutual
/-- `evalSymNum0` depends only on variables up to `e.maxVar` and `e.maxStrVar`. -/
theorem evalSymNum0_congr_envs :
    ∀ (e : SymNum0) (ρ₁ ρ₂ : Nat → Nat) (σ₁ σ₂ : Nat → Word),
      (∀ y ≤ e.maxVar, ρ₁ y = ρ₂ y) →
      (∀ Z ≤ e.maxStrVar, σ₁ Z = σ₂ Z) →
      evalSymNum0 ρ₁ σ₁ e = evalSymNum0 ρ₂ σ₂ e
  | .term t, ρ₁, ρ₂, σ₁, σ₂, hρ, hσ =>
      numTerm_eval_congr_envs t ρ₁ ρ₂ σ₁ σ₂ hρ hσ
  | .ite c a b, ρ₁, ρ₂, σ₁, σ₂, hρ, hσ => by
      dsimp only [SymNum0.maxVar, SymNum0.maxStrVar] at hρ hσ
      dsimp only [evalSymNum0]
      rw [evalSymBool0_congr_envs c ρ₁ ρ₂ σ₁ σ₂ (fun y hy => hρ y (by omega)) (fun Z hZ => hσ Z (by omega)),
        evalSymNum0_congr_envs a ρ₁ ρ₂ σ₁ σ₂ (fun y hy => hρ y (by omega)) (fun Z hZ => hσ Z (by omega)),
        evalSymNum0_congr_envs b ρ₁ ρ₂ σ₁ σ₂ (fun y hy => hρ y (by omega)) (fun Z hZ => hσ Z (by omega))]
  | .letNum x n body, ρ₁, ρ₂, σ₁, σ₂, hρ, hσ => by
      dsimp only [SymNum0.maxVar, SymNum0.maxStrVar] at hρ hσ
      dsimp only [evalSymNum0]
      rw [evalSymNum0_congr_envs n ρ₁ ρ₂ σ₁ σ₂ (fun y hy => hρ y (by omega)) (fun Z hZ => hσ Z (by omega))]
      exact evalSymNum0_congr_envs body (updateEnv ρ₁ x _) (updateEnv ρ₂ x _) σ₁ σ₂
        (fun y hy => by by_cases hyx : y = x <;> simp [updateEnv, hyx]; exact hρ y (by omega))
        (fun Z hZ => hσ Z (by omega))
  | .letMin x t cond body, ρ₁, ρ₂, σ₁, σ₂, hρ, hσ => by
      dsimp only [SymNum0.maxVar, SymNum0.maxStrVar] at hρ hσ
      dsimp only [evalSymNum0]
      have ht : t.eval ρ₁ σ₁ = t.eval ρ₂ σ₂ :=
        numTerm_eval_congr_envs t ρ₁ ρ₂ σ₁ σ₂ (fun y hy => hρ y (by omega)) (fun Z hZ => hσ Z (by omega))
      have hc : (fun u => evalSymBool0 (updateEnv ρ₁ x u) σ₁ cond) =
          (fun u => evalSymBool0 (updateEnv ρ₂ x u) σ₂ cond) := by
        funext u
        exact evalSymBool0_congr_envs cond (updateEnv ρ₁ x u) (updateEnv ρ₂ x u) σ₁ σ₂
          (fun y hy => by by_cases hyx : y = x <;> simp [updateEnv, hyx]; exact hρ y (by omega))
          (fun Z hZ => hσ Z (by omega))
      rw [ht, hc]
      exact evalSymNum0_congr_envs body (updateEnv ρ₁ x _) (updateEnv ρ₂ x _) σ₁ σ₂
        (fun y hy => by by_cases hyx : y = x <;> simp [updateEnv, hyx]; exact hρ y (by omega))
        (fun Z hZ => hσ Z (by omega))
  | .letStr Z g body, ρ₁, ρ₂, σ₁, σ₂, hρ, hσ => by
      dsimp only [SymNum0.maxVar, SymNum0.maxStrVar] at hρ hσ
      dsimp only [evalSymNum0]
      rw [evalSymStr0_congr_envs g ρ₁ ρ₂ σ₁ σ₂ (fun y hy => hρ y (by omega)) (fun W hW => hσ W (by omega))]
      exact evalSymNum0_congr_envs body ρ₁ ρ₂ (updateEnv σ₁ Z _) (updateEnv σ₂ Z _)
        (fun y hy => hρ y (by omega))
        (fun W hW => by by_cases hWZ : W = Z <;> simp [updateEnv, hWZ]; exact hσ W (by omega))

/-- `evalSymStr0` depends only on variables up to `e.maxVar` and `e.maxStrVar`. -/
theorem evalSymStr0_congr_envs :
    ∀ (e : SymStr0) (ρ₁ ρ₂ : Nat → Nat) (σ₁ σ₂ : Nat → Word),
      (∀ y ≤ e.maxVar, ρ₁ y = ρ₂ y) →
      (∀ Z ≤ e.maxStrVar, σ₁ Z = σ₂ Z) →
      evalSymStr0 ρ₁ σ₁ e = evalSymStr0 ρ₂ σ₂ e
  | .ofDef F, ρ₁, ρ₂, σ₁, σ₂, hρ, hσ =>
      strDef_eval_congr_envs F ρ₁ ρ₂ σ₁ σ₂ hρ hσ
  | .ite c a b, ρ₁, ρ₂, σ₁, σ₂, hρ, hσ => by
      dsimp only [SymStr0.maxVar, SymStr0.maxStrVar] at hρ hσ
      dsimp only [evalSymStr0]
      rw [evalSymBool0_congr_envs c ρ₁ ρ₂ σ₁ σ₂ (fun y hy => hρ y (by omega)) (fun Z hZ => hσ Z (by omega)),
        evalSymStr0_congr_envs a ρ₁ ρ₂ σ₁ σ₂ (fun y hy => hρ y (by omega)) (fun Z hZ => hσ Z (by omega)),
        evalSymStr0_congr_envs b ρ₁ ρ₂ σ₁ σ₂ (fun y hy => hρ y (by omega)) (fun Z hZ => hσ Z (by omega))]
  | .letNum x n body, ρ₁, ρ₂, σ₁, σ₂, hρ, hσ => by
      dsimp only [SymStr0.maxVar, SymStr0.maxStrVar] at hρ hσ
      dsimp only [evalSymStr0]
      rw [evalSymNum0_congr_envs n ρ₁ ρ₂ σ₁ σ₂ (fun y hy => hρ y (by omega)) (fun Z hZ => hσ Z (by omega))]
      exact evalSymStr0_congr_envs body (updateEnv ρ₁ x _) (updateEnv ρ₂ x _) σ₁ σ₂
        (fun y hy => by by_cases hyx : y = x <;> simp [updateEnv, hyx]; exact hρ y (by omega))
        (fun Z hZ => hσ Z (by omega))
  | .letMin x t cond body, ρ₁, ρ₂, σ₁, σ₂, hρ, hσ => by
      dsimp only [SymStr0.maxVar, SymStr0.maxStrVar] at hρ hσ
      dsimp only [evalSymStr0]
      have ht : t.eval ρ₁ σ₁ = t.eval ρ₂ σ₂ :=
        numTerm_eval_congr_envs t ρ₁ ρ₂ σ₁ σ₂ (fun y hy => hρ y (by omega)) (fun Z hZ => hσ Z (by omega))
      have hc : (fun u => evalSymBool0 (updateEnv ρ₁ x u) σ₁ cond) =
          (fun u => evalSymBool0 (updateEnv ρ₂ x u) σ₂ cond) := by
        funext u
        exact evalSymBool0_congr_envs cond (updateEnv ρ₁ x u) (updateEnv ρ₂ x u) σ₁ σ₂
          (fun y hy => by by_cases hyx : y = x <;> simp [updateEnv, hyx]; exact hρ y (by omega))
          (fun Z hZ => hσ Z (by omega))
      rw [ht, hc]
      exact evalSymStr0_congr_envs body (updateEnv ρ₁ x _) (updateEnv ρ₂ x _) σ₁ σ₂
        (fun y hy => by by_cases hyx : y = x <;> simp [updateEnv, hyx]; exact hρ y (by omega))
        (fun Z hZ => hσ Z (by omega))
  | .letStr Z g body, ρ₁, ρ₂, σ₁, σ₂, hρ, hσ => by
      dsimp only [SymStr0.maxVar, SymStr0.maxStrVar] at hρ hσ
      dsimp only [evalSymStr0]
      rw [evalSymStr0_congr_envs g ρ₁ ρ₂ σ₁ σ₂ (fun y hy => hρ y (by omega)) (fun W hW => hσ W (by omega))]
      exact evalSymStr0_congr_envs body ρ₁ ρ₂ (updateEnv σ₁ Z _) (updateEnv σ₂ Z _)
        (fun y hy => hρ y (by omega))
        (fun W hW => by by_cases hWZ : W = Z <;> simp [updateEnv, hWZ]; exact hσ W (by omega))

/-- `evalSymBool0` depends only on variables up to `e.maxVar` and `e.maxStrVar`. -/
theorem evalSymBool0_congr_envs :
    ∀ (e : SymBool0) (ρ₁ ρ₂ : Nat → Nat) (σ₁ σ₂ : Nat → Word),
      (∀ y ≤ e.maxVar, ρ₁ y = ρ₂ y) →
      (∀ Z ≤ e.maxStrVar, σ₁ Z = σ₂ Z) →
      evalSymBool0 ρ₁ σ₁ e = evalSymBool0 ρ₂ σ₂ e
  | .form φ, ρ₁, ρ₂, σ₁, σ₂, hρ, hσ =>
      satSigmaB0_congr_envs φ ρ₁ ρ₂ σ₁ σ₂ hρ hσ
  | .not a, ρ₁, ρ₂, σ₁, σ₂, hρ, hσ =>
      congrArg (!·) (evalSymBool0_congr_envs a ρ₁ ρ₂ σ₁ σ₂ hρ hσ)
  | .and a b, ρ₁, ρ₂, σ₁, σ₂, hρ, hσ => by
      dsimp only [SymBool0.maxVar, SymBool0.maxStrVar] at hρ hσ
      dsimp only [evalSymBool0]
      rw [evalSymBool0_congr_envs a ρ₁ ρ₂ σ₁ σ₂ (fun y hy => hρ y (by omega)) (fun Z hZ => hσ Z (by omega)),
        evalSymBool0_congr_envs b ρ₁ ρ₂ σ₁ σ₂ (fun y hy => hρ y (by omega)) (fun Z hZ => hσ Z (by omega))]
  | .or a b, ρ₁, ρ₂, σ₁, σ₂, hρ, hσ => by
      dsimp only [SymBool0.maxVar, SymBool0.maxStrVar] at hρ hσ
      dsimp only [evalSymBool0]
      rw [evalSymBool0_congr_envs a ρ₁ ρ₂ σ₁ σ₂ (fun y hy => hρ y (by omega)) (fun Z hZ => hσ Z (by omega)),
        evalSymBool0_congr_envs b ρ₁ ρ₂ σ₁ σ₂ (fun y hy => hρ y (by omega)) (fun Z hZ => hσ Z (by omega))]
  | .bAll x b body, ρ₁, ρ₂, σ₁, σ₂, hρ, hσ => by
      dsimp only [SymBool0.maxVar, SymBool0.maxStrVar] at hρ hσ
      dsimp only [evalSymBool0]
      rw [numTerm_eval_congr_envs b ρ₁ ρ₂ σ₁ σ₂ (fun y hy => hρ y (by omega)) (fun Z hZ => hσ Z (by omega))]
      congr 1; funext m
      exact evalSymBool0_congr_envs body (updateEnv ρ₁ x m) (updateEnv ρ₂ x m) σ₁ σ₂
        (fun y hy => by by_cases hyx : y = x <;> simp [updateEnv, hyx]; exact hρ y (by omega))
        (fun Z hZ => hσ Z (by omega))
  | .bEx x b body, ρ₁, ρ₂, σ₁, σ₂, hρ, hσ => by
      dsimp only [SymBool0.maxVar, SymBool0.maxStrVar] at hρ hσ
      dsimp only [evalSymBool0]
      rw [numTerm_eval_congr_envs b ρ₁ ρ₂ σ₁ σ₂ (fun y hy => hρ y (by omega)) (fun Z hZ => hσ Z (by omega))]
      congr 1; funext m
      exact evalSymBool0_congr_envs body (updateEnv ρ₁ x m) (updateEnv ρ₂ x m) σ₁ σ₂
        (fun y hy => by by_cases hyx : y = x <;> simp [updateEnv, hyx]; exact hρ y (by omega))
        (fun Z hZ => hσ Z (by omega))
  | .ltNum a b, ρ₁, ρ₂, σ₁, σ₂, hρ, hσ => by
      dsimp only [SymBool0.maxVar, SymBool0.maxStrVar] at hρ hσ
      dsimp only [evalSymBool0]
      rw [evalSymNum0_congr_envs a ρ₁ ρ₂ σ₁ σ₂ (fun y hy => hρ y (by omega)) (fun Z hZ => hσ Z (by omega)),
        evalSymNum0_congr_envs b ρ₁ ρ₂ σ₁ σ₂ (fun y hy => hρ y (by omega)) (fun Z hZ => hσ Z (by omega))]
  | .lenEq g t, ρ₁, ρ₂, σ₁, σ₂, hρ, hσ => by
      dsimp only [SymBool0.maxVar, SymBool0.maxStrVar] at hρ hσ
      dsimp only [evalSymBool0]
      rw [evalSymStr0_congr_envs g ρ₁ ρ₂ σ₁ σ₂ (fun y hy => hρ y (by omega)) (fun Z hZ => hσ Z (by omega)),
        numTerm_eval_congr_envs t ρ₁ ρ₂ σ₁ σ₂ (fun y hy => hρ y (by omega)) (fun Z hZ => hσ Z (by omega))]
  | .letNum x n body, ρ₁, ρ₂, σ₁, σ₂, hρ, hσ => by
      dsimp only [SymBool0.maxVar, SymBool0.maxStrVar] at hρ hσ
      dsimp only [evalSymBool0]
      rw [evalSymNum0_congr_envs n ρ₁ ρ₂ σ₁ σ₂ (fun y hy => hρ y (by omega)) (fun Z hZ => hσ Z (by omega))]
      exact evalSymBool0_congr_envs body (updateEnv ρ₁ x _) (updateEnv ρ₂ x _) σ₁ σ₂
        (fun y hy => by by_cases hyx : y = x <;> simp [updateEnv, hyx]; exact hρ y (by omega))
        (fun Z hZ => hσ Z (by omega))
  | .letMin x t cond body, ρ₁, ρ₂, σ₁, σ₂, hρ, hσ => by
      dsimp only [SymBool0.maxVar, SymBool0.maxStrVar] at hρ hσ
      dsimp only [evalSymBool0]
      have ht : t.eval ρ₁ σ₁ = t.eval ρ₂ σ₂ :=
        numTerm_eval_congr_envs t ρ₁ ρ₂ σ₁ σ₂ (fun y hy => hρ y (by omega)) (fun Z hZ => hσ Z (by omega))
      have hc : (fun u => evalSymBool0 (updateEnv ρ₁ x u) σ₁ cond) =
          (fun u => evalSymBool0 (updateEnv ρ₂ x u) σ₂ cond) := by
        funext u
        exact evalSymBool0_congr_envs cond (updateEnv ρ₁ x u) (updateEnv ρ₂ x u) σ₁ σ₂
          (fun y hy => by by_cases hyx : y = x <;> simp [updateEnv, hyx]; exact hρ y (by omega))
          (fun Z hZ => hσ Z (by omega))
      rw [ht, hc]
      exact evalSymBool0_congr_envs body (updateEnv ρ₁ x _) (updateEnv ρ₂ x _) σ₁ σ₂
        (fun y hy => by by_cases hyx : y = x <;> simp [updateEnv, hyx]; exact hρ y (by omega))
        (fun Z hZ => hσ Z (by omega))
  | .letStr Z g body, ρ₁, ρ₂, σ₁, σ₂, hρ, hσ => by
      dsimp only [SymBool0.maxVar, SymBool0.maxStrVar] at hρ hσ
      dsimp only [evalSymBool0]
      rw [evalSymStr0_congr_envs g ρ₁ ρ₂ σ₁ σ₂ (fun y hy => hρ y (by omega)) (fun W hW => hσ W (by omega))]
      exact evalSymBool0_congr_envs body ρ₁ ρ₂ (updateEnv σ₁ Z _) (updateEnv σ₂ Z _)
        (fun y hy => hρ y (by omega))
        (fun W hW => by by_cases hWZ : W = Z <;> simp [updateEnv, hWZ]; exact hσ W (by omega))
end

mutual
/-- Check whether string variable `W` appears as a `letStr` binder inside `SymNum0`. -/
def SymNum0.hasLetStrBinder (W : Nat) : SymNum0 → Bool
  | .term _ => false
  | .ite c a b => c.hasLetStrBinder W || a.hasLetStrBinder W || b.hasLetStrBinder W
  | .letNum _ n body => n.hasLetStrBinder W || body.hasLetStrBinder W
  | .letMin _ _ cond body => cond.hasLetStrBinder W || body.hasLetStrBinder W
  | .letStr Z g body => decide (Z = W) || g.hasLetStrBinder W || body.hasLetStrBinder W

/-- Check whether string variable `W` appears as a `letStr` binder inside `SymStr0`. -/
def SymStr0.hasLetStrBinder (W : Nat) : SymStr0 → Bool
  | .ofDef _ => false
  | .ite c a b => c.hasLetStrBinder W || a.hasLetStrBinder W || b.hasLetStrBinder W
  | .letNum _ n body => n.hasLetStrBinder W || body.hasLetStrBinder W
  | .letMin _ _ cond body => cond.hasLetStrBinder W || body.hasLetStrBinder W
  | .letStr Z g body => decide (Z = W) || g.hasLetStrBinder W || body.hasLetStrBinder W

/-- Check whether string variable `W` appears as a `letStr` binder inside `SymBool0`. -/
def SymBool0.hasLetStrBinder (W : Nat) : SymBool0 → Bool
  | .form _ => false
  | .not a => a.hasLetStrBinder W
  | .and a b | .or a b => a.hasLetStrBinder W || b.hasLetStrBinder W
  | .bAll _ _ body | .bEx _ _ body => body.hasLetStrBinder W
  | .ltNum a b => a.hasLetStrBinder W || b.hasLetStrBinder W
  | .lenEq g _ => g.hasLetStrBinder W
  | .letNum _ n body => n.hasLetStrBinder W || body.hasLetStrBinder W
  | .letMin _ _ cond body => cond.hasLetStrBinder W || body.hasLetStrBinder W
  | .letStr Z g body => decide (Z = W) || g.hasLetStrBinder W || body.hasLetStrBinder W
end

mutual
/-- Any variable above `e.maxStrVar` is not a `letStr` binder in `SymNum0`. -/
theorem symNum0_hasLetStrBinder_of_gt : ∀ (e : SymNum0) {W : Nat},
    e.maxStrVar < W → e.hasLetStrBinder W = false
  | .term _, _, _ => rfl
  | .ite c a b, W, h => by
      dsimp only [SymNum0.maxStrVar] at h
      simp only [SymNum0.hasLetStrBinder, Bool.or_eq_false_iff]
      exact ⟨⟨symBool0_hasLetStrBinder_of_gt c (by omega), symNum0_hasLetStrBinder_of_gt a (by omega)⟩,
        symNum0_hasLetStrBinder_of_gt b (by omega)⟩
  | .letNum _ n body, W, h => by
      dsimp only [SymNum0.maxStrVar] at h
      simp only [SymNum0.hasLetStrBinder, Bool.or_eq_false_iff]
      exact ⟨symNum0_hasLetStrBinder_of_gt n (by omega), symNum0_hasLetStrBinder_of_gt body (by omega)⟩
  | .letMin _ _ cond body, W, h => by
      dsimp only [SymNum0.maxStrVar] at h
      simp only [SymNum0.hasLetStrBinder, Bool.or_eq_false_iff]
      exact ⟨symBool0_hasLetStrBinder_of_gt cond (by omega), symNum0_hasLetStrBinder_of_gt body (by omega)⟩
  | .letStr Z g body, W, h => by
      dsimp only [SymNum0.maxStrVar] at h
      simp only [SymNum0.hasLetStrBinder, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨⟨by omega, symStr0_hasLetStrBinder_of_gt g (by omega)⟩,
        symNum0_hasLetStrBinder_of_gt body (by omega)⟩

/-- Any variable above `e.maxStrVar` is not a `letStr` binder in `SymStr0`. -/
theorem symStr0_hasLetStrBinder_of_gt : ∀ (e : SymStr0) {W : Nat},
    e.maxStrVar < W → e.hasLetStrBinder W = false
  | .ofDef _, _, _ => rfl
  | .ite c a b, W, h => by
      dsimp only [SymStr0.maxStrVar] at h
      simp only [SymStr0.hasLetStrBinder, Bool.or_eq_false_iff]
      exact ⟨⟨symBool0_hasLetStrBinder_of_gt c (by omega), symStr0_hasLetStrBinder_of_gt a (by omega)⟩,
        symStr0_hasLetStrBinder_of_gt b (by omega)⟩
  | .letNum _ n body, W, h => by
      dsimp only [SymStr0.maxStrVar] at h
      simp only [SymStr0.hasLetStrBinder, Bool.or_eq_false_iff]
      exact ⟨symNum0_hasLetStrBinder_of_gt n (by omega), symStr0_hasLetStrBinder_of_gt body (by omega)⟩
  | .letMin _ _ cond body, W, h => by
      dsimp only [SymStr0.maxStrVar] at h
      simp only [SymStr0.hasLetStrBinder, Bool.or_eq_false_iff]
      exact ⟨symBool0_hasLetStrBinder_of_gt cond (by omega), symStr0_hasLetStrBinder_of_gt body (by omega)⟩
  | .letStr Z g body, W, h => by
      dsimp only [SymStr0.maxStrVar] at h
      simp only [SymStr0.hasLetStrBinder, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨⟨by omega, symStr0_hasLetStrBinder_of_gt g (by omega)⟩,
        symStr0_hasLetStrBinder_of_gt body (by omega)⟩

/-- Any variable above `e.maxStrVar` is not a `letStr` binder in `SymBool0`. -/
theorem symBool0_hasLetStrBinder_of_gt : ∀ (e : SymBool0) {W : Nat},
    e.maxStrVar < W → e.hasLetStrBinder W = false
  | .form _, _, _ => rfl
  | .not a, W, h => symBool0_hasLetStrBinder_of_gt a h
  | .and a b, W, h | .or a b, W, h => by
      dsimp only [SymBool0.maxStrVar] at h
      simp only [SymBool0.hasLetStrBinder, Bool.or_eq_false_iff]
      exact ⟨symBool0_hasLetStrBinder_of_gt a (by omega), symBool0_hasLetStrBinder_of_gt b (by omega)⟩
  | .bAll _ _ body, W, h | .bEx _ _ body, W, h => by
      dsimp only [SymBool0.maxStrVar] at h
      exact symBool0_hasLetStrBinder_of_gt body (by omega)
  | .ltNum a b, W, h => by
      dsimp only [SymBool0.maxStrVar] at h
      simp only [SymBool0.hasLetStrBinder, Bool.or_eq_false_iff]
      exact ⟨symNum0_hasLetStrBinder_of_gt a (by omega), symNum0_hasLetStrBinder_of_gt b (by omega)⟩
  | .lenEq g _, W, h => by
      dsimp only [SymBool0.maxStrVar] at h
      exact symStr0_hasLetStrBinder_of_gt g (by omega)
  | .letNum _ n body, W, h => by
      dsimp only [SymBool0.maxStrVar] at h
      simp only [SymBool0.hasLetStrBinder, Bool.or_eq_false_iff]
      exact ⟨symNum0_hasLetStrBinder_of_gt n (by omega), symBool0_hasLetStrBinder_of_gt body (by omega)⟩
  | .letMin _ _ cond body, W, h => by
      dsimp only [SymBool0.maxStrVar] at h
      simp only [SymBool0.hasLetStrBinder, Bool.or_eq_false_iff]
      exact ⟨symBool0_hasLetStrBinder_of_gt cond (by omega), symBool0_hasLetStrBinder_of_gt body (by omega)⟩
  | .letStr Z g body, W, h => by
      dsimp only [SymBool0.maxStrVar] at h
      simp only [SymBool0.hasLetStrBinder, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨⟨by omega, symStr0_hasLetStrBinder_of_gt g (by omega)⟩,
        symBool0_hasLetStrBinder_of_gt body (by omega)⟩
end

/-- Variables above `t.maxVar` do not occur in `NumTerm`. -/
theorem numTermHasVar_of_gt {u : Nat} (t : NumTerm) (h : t.maxVar < u) :
    numTermHasVar u t = false := by
  by_contra ht
  have ht' : numTermHasVar u t = true := Bool.eq_true_of_not_eq_false ht
  exact absurd (numTermHasVar_le_maxVar ht') (Nat.not_le.mpr h)

/-- Semantic checker whether numeric variable `u` occurs anywhere (free or bound) in `SigmaB0Form`. -/
def sigmaB0HasAnyNumVar (u : Nat) : SigmaB0Form → Bool
  | .eq a b | .le a b | .lt a b => numTermHasVar u a || numTermHasVar u b
  | .mem t _ => numTermHasVar u t
  | .const _ => false
  | .neg φ => sigmaB0HasAnyNumVar u φ
  | .and φ ψ | .or φ ψ => sigmaB0HasAnyNumVar u φ || sigmaB0HasAnyNumVar u ψ
  | .bAll x b φ | .bEx x b φ => decide (x = u) || numTermHasVar u b || sigmaB0HasAnyNumVar u φ

private theorem sigmaB0HasAnyNumVar_of_gt {u : Nat} :
    ∀ (φ : SigmaB0Form), φ.maxVar < u → sigmaB0HasAnyNumVar u φ = false
  | .eq a b, h | .le a b, h | .lt a b, h => by
      dsimp only [SigmaB0Form.maxVar] at h
      simp only [sigmaB0HasAnyNumVar, Bool.or_eq_false_iff]
      exact ⟨numTermHasVar_of_gt a (by omega), numTermHasVar_of_gt b (by omega)⟩
  | .mem t _, h => by
      dsimp only [SigmaB0Form.maxVar] at h
      exact numTermHasVar_of_gt t (by omega)
  | .const _, _ => rfl
  | .neg φ, h => sigmaB0HasAnyNumVar_of_gt φ h
  | .and φ ψ, h | .or φ ψ, h => by
      dsimp only [SigmaB0Form.maxVar] at h
      simp only [sigmaB0HasAnyNumVar, Bool.or_eq_false_iff]
      exact ⟨sigmaB0HasAnyNumVar_of_gt φ (by omega), sigmaB0HasAnyNumVar_of_gt ψ (by omega)⟩
  | .bAll _ b φ, h | .bEx _ b φ, h => by
      dsimp only [SigmaB0Form.maxVar] at h
      simp only [sigmaB0HasAnyNumVar, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨⟨by omega, numTermHasVar_of_gt b (by omega)⟩, sigmaB0HasAnyNumVar_of_gt φ (by omega)⟩

/-- Renaming variables avoids `u` in `NumTerm` when no mapped variable hits `u`. -/
theorem numTermHasVar_mapVar_of_has (t : NumTerm) (ren : Nat → Nat) (u : Nat)
    (h : ∀ y, numTermHasVar y t = true → ren y ≠ u) :
    numTermHasVar u (t.mapVar ren) = false := by
  induction t with
  | var y =>
      have hy := h y (by simp [numTermHasVar])
      simpa [NumTerm.mapVar, numTermHasVar] using hy
  | zero | one | len _ => rfl
  | add a b iha ihb | mul a b iha ihb =>
      simp only [NumTerm.mapVar, numTermHasVar, Bool.or_eq_false_iff]
      exact ⟨iha fun y hy => h y (by simp [numTermHasVar, hy]),
        ihb fun y hy => h y (by simp [numTermHasVar, hy])⟩

private theorem sigmaB0HasAnyNumVar_freshen {u : Nat} :
    ∀ (φ : SigmaB0Form) (ren : Nat → Nat) (next : Nat),
      u < next → (∀ a, sigmaB0HasAnyNumVar a φ = true → ren a ≠ u) →
      sigmaB0HasAnyNumVar u (φ.freshen ren next).1 = false
  | .eq a b, ren, next, _, hr | .le a b, ren, next, _, hr | .lt a b, ren, next, _, hr => by
      simp only [SigmaB0Form.freshen, sigmaB0HasAnyNumVar, Bool.or_eq_false_iff]
      exact ⟨numTermHasVar_mapVar_of_has a ren u (fun y hy => hr y (by simp [sigmaB0HasAnyNumVar, hy])),
        numTermHasVar_mapVar_of_has b ren u (fun y hy => hr y (by simp [sigmaB0HasAnyNumVar, hy]))⟩
  | .mem t _, ren, next, _, hr =>
      numTermHasVar_mapVar_of_has t ren u (fun y hy => hr y hy)
  | .const _, _, _, _, _ => rfl
  | .neg φ, ren, next, hun, hr => sigmaB0HasAnyNumVar_freshen φ ren next hun hr
  | .and φ ψ, ren, next, hun, hr | .or φ ψ, ren, next, hun, hr => by
      have h1 := sigmaB0HasAnyNumVar_freshen φ ren next hun
        (fun a ha => hr a (by simp [sigmaB0HasAnyNumVar, ha]))
      have hge := SigmaB0Form.freshen_le_snd ren φ next
      have h2 := sigmaB0HasAnyNumVar_freshen ψ ren (φ.freshen ren next).2 (by omega)
        (fun a ha => hr a (by simp [sigmaB0HasAnyNumVar, ha]))
      simp only [SigmaB0Form.freshen, sigmaB0HasAnyNumVar, Bool.or_eq_false_iff]
      exact ⟨h1, h2⟩
  | .bAll x b φ, ren, next, hun, hr | .bEx x b φ, ren, next, hun, hr => by
      simp only [SigmaB0Form.freshen, sigmaB0HasAnyNumVar, Bool.or_eq_false_iff,
        decide_eq_false_iff_not]
      refine ⟨⟨by omega, numTermHasVar_mapVar_of_has b ren u
        (fun y hy => hr y (by simp [sigmaB0HasAnyNumVar, hy]))⟩, ?_⟩
      exact sigmaB0HasAnyNumVar_freshen φ (updateEnv ren x next) (next + 1) (by omega)
        (fun a ha => by
          by_cases hax : a = x
          · subst hax; simp [updateEnv]; omega
          · simp [updateEnv, hax]; exact hr a (by simp [sigmaB0HasAnyNumVar, ha]))

private theorem sigmaB0HasAnyNumVar_substNumRaw {u x w : Nat} (huw : u ≠ w) :
    ∀ φ : SigmaB0Form, sigmaB0HasAnyNumVar u φ = false → sigmaB0HasAnyNumVar u (φ.substNumRaw x (.var w)) = false
  | .eq a b, h | .le a b, h | .lt a b, h => by
      simp only [sigmaB0HasAnyNumVar, Bool.or_eq_false_iff] at h
      simp only [SigmaB0Form.substNumRaw, sigmaB0HasAnyNumVar, Bool.or_eq_false_iff]
      exact ⟨by
          rw [numTermHasVar_substNum u x (.var w) a, h.1]
          simp [numTermHasVar, huw.symm],
        by
          rw [numTermHasVar_substNum u x (.var w) b, h.2]
          simp [numTermHasVar, huw.symm]⟩
  | .mem t _, h => by
      dsimp only [sigmaB0HasAnyNumVar] at h
      simp only [SigmaB0Form.substNumRaw, sigmaB0HasAnyNumVar]
      rw [numTermHasVar_substNum u x (.var w) t, h]
      simp [numTermHasVar, huw.symm]
  | .const _, _ => rfl
  | .neg φ, h => sigmaB0HasAnyNumVar_substNumRaw huw φ h
  | .and φ ψ, h | .or φ ψ, h => by
      simp only [sigmaB0HasAnyNumVar, Bool.or_eq_false_iff] at h
      simp only [SigmaB0Form.substNumRaw, sigmaB0HasAnyNumVar, Bool.or_eq_false_iff]
      exact ⟨sigmaB0HasAnyNumVar_substNumRaw huw φ h.1, sigmaB0HasAnyNumVar_substNumRaw huw ψ h.2⟩
  | .bAll y b φ, h | .bEx y b φ, h => by
      simp only [sigmaB0HasAnyNumVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      dsimp only [SigmaB0Form.substNumRaw]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, sigmaB0HasAnyNumVar, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        refine ⟨⟨h.1.1, ?_⟩, h.2⟩
        rw [numTermHasVar_substNum u y (.var w) b, h.1.2]
        simp [numTermHasVar, huw.symm]
      · simp only [hyx, ↓reduceIte, sigmaB0HasAnyNumVar, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        refine ⟨⟨h.1.1, ?_⟩, sigmaB0HasAnyNumVar_substNumRaw huw φ h.2⟩
        rw [numTermHasVar_substNum u x (.var w) b, h.1.2]
        simp [numTermHasVar, huw.symm]

private theorem sigmaB0HasAnyNumVar_substNum_var {u x w : Nat} (huw : u < w)
    (φ : SigmaB0Form) (h : sigmaB0HasAnyNumVar u φ = false) :
    sigmaB0HasAnyNumVar u (φ.substNum x (.var w)) = false := by
  dsimp only [SigmaB0Form.substNum]
  refine sigmaB0HasAnyNumVar_substNumRaw (Nat.ne_of_lt huw) _ ?_
  exact sigmaB0HasAnyNumVar_freshen φ id _ (by simp [NumTerm.maxVar]; omega)
    (fun a ha hau => by dsimp only [id] at hau; subst hau; rw [h] at ha; cases ha)

/-- Check whether numeric variable `u` occurs anywhere (free or bound) in `SOFormula`. -/
def SOFormula.hasAnyNumVar (u : Nat) : SOFormula → Bool
  | .s0 φ => sigmaB0HasAnyNumVar u φ
  | .neg φ => φ.hasAnyNumVar u
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.hasAnyNumVar u || ψ.hasAnyNumVar u
  | .bAll x b φ | .bEx x b φ => decide (x = u) || numTermHasVar u b || φ.hasAnyNumVar u
  | .exStr _ t φ | .allStr _ t φ => numTermHasVar u t || φ.hasAnyNumVar u

/-- Absence of any numeric occurrence implies absence of free occurrence in `SOFormula`. -/
theorem soHasFreeNumVar_false_of_hasAnyNumVar_false {u : Nat} :
    ∀ φ : SOFormula, φ.hasAnyNumVar u = false → soHasFreeNumVar u φ = false
  | .s0 φ, h => by
      induction φ with
      | eq a b | le a b | lt a b =>
          simp only [SOFormula.hasAnyNumVar, sigmaB0HasAnyNumVar, Bool.or_eq_false_iff] at h
          simp [soHasFreeNumVar, sigmaB0HasFreeNumVar, h.1, h.2]
      | mem t _ => exact h
      | const _ => rfl
      | neg φ ih => exact ih h
      | and φ ψ ih1 ih2 | or φ ψ ih1 ih2 =>
          simp only [SOFormula.hasAnyNumVar, sigmaB0HasAnyNumVar, Bool.or_eq_false_iff] at h
          simp only [soHasFreeNumVar, sigmaB0HasFreeNumVar, Bool.or_eq_false_iff] at ih1 ih2 ⊢
          exact ⟨ih1 h.1, ih2 h.2⟩
      | bAll x b φ ih | bEx x b φ ih =>
          simp only [SOFormula.hasAnyNumVar, sigmaB0HasAnyNumVar, Bool.or_eq_false_iff,
            decide_eq_false_iff_not] at h
          simp only [soHasFreeNumVar, sigmaB0HasFreeNumVar, Bool.or_eq_false_iff] at ih ⊢
          refine ⟨h.1.2, ?_⟩
          split_ifs
          · rfl
          · exact ih h.2
  | .neg φ, h => soHasFreeNumVar_false_of_hasAnyNumVar_false φ h
  | .and φ ψ, h | .or φ ψ, h | .imp φ ψ, h => by
      simp only [SOFormula.hasAnyNumVar, Bool.or_eq_false_iff] at h
      simp only [soHasFreeNumVar, Bool.or_eq_false_iff]
      exact ⟨soHasFreeNumVar_false_of_hasAnyNumVar_false φ h.1,
        soHasFreeNumVar_false_of_hasAnyNumVar_false ψ h.2⟩
  | .bAll x b φ, h | .bEx x b φ, h => by
      simp only [SOFormula.hasAnyNumVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      simp only [soHasFreeNumVar, Bool.or_eq_false_iff]
      refine ⟨h.1.2, ?_⟩
      split_ifs
      · rfl
      · exact soHasFreeNumVar_false_of_hasAnyNumVar_false φ h.2
  | .exStr _ t φ, h | .allStr _ t φ, h => by
      simp only [SOFormula.hasAnyNumVar, Bool.or_eq_false_iff] at h
      simp only [soHasFreeNumVar, Bool.or_eq_false_iff]
      exact ⟨h.1, soHasFreeNumVar_false_of_hasAnyNumVar_false φ h.2⟩

private theorem sigmaB0HasAnyNumVar_mapStr (renS : Nat → Nat) (u : Nat) :
    ∀ φ : SigmaB0Form, sigmaB0HasAnyNumVar u (sigmaB0MapStr renS φ) = sigmaB0HasAnyNumVar u φ
  | .eq a b | .le a b | .lt a b => by
      dsimp only [sigmaB0MapStr, sigmaB0HasAnyNumVar]
      rw [numTermHasVar_numTermMapStr u renS a, numTermHasVar_numTermMapStr u renS b]
  | .mem t _ => numTermHasVar_numTermMapStr u renS t
  | .const _ => rfl
  | .neg φ => sigmaB0HasAnyNumVar_mapStr renS u φ
  | .and φ ψ | .or φ ψ => by
      dsimp only [sigmaB0MapStr, sigmaB0HasAnyNumVar]
      rw [sigmaB0HasAnyNumVar_mapStr renS u φ, sigmaB0HasAnyNumVar_mapStr renS u ψ]
  | .bAll x b φ | .bEx x b φ => by
      dsimp only [sigmaB0MapStr, sigmaB0HasAnyNumVar]
      rw [numTermHasVar_numTermMapStr u renS b, sigmaB0HasAnyNumVar_mapStr renS u φ]

/-- Variables above `φ.maxNumVar` do not occur anywhere in `SOFormula`. -/
theorem soHasAnyNumVar_of_gt {u : Nat} :
    ∀ φ : SOFormula, φ.maxNumVar < u → φ.hasAnyNumVar u = false
  | .s0 φ, h => sigmaB0HasAnyNumVar_of_gt φ h
  | .neg φ, h => soHasAnyNumVar_of_gt φ h
  | .and φ ψ, h | .or φ ψ, h | .imp φ ψ, h => by
      dsimp only [SOFormula.maxNumVar] at h
      simp only [SOFormula.hasAnyNumVar, Bool.or_eq_false_iff]
      exact ⟨soHasAnyNumVar_of_gt φ (by omega), soHasAnyNumVar_of_gt ψ (by omega)⟩
  | .bAll _ b φ, h | .bEx _ b φ, h => by
      dsimp only [SOFormula.maxNumVar] at h
      simp only [SOFormula.hasAnyNumVar, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨⟨by omega, numTermHasVar_of_gt b (by omega)⟩, soHasAnyNumVar_of_gt φ (by omega)⟩
  | .exStr _ t φ, h | .allStr _ t φ, h => by
      dsimp only [SOFormula.maxNumVar] at h
      simp only [SOFormula.hasAnyNumVar, Bool.or_eq_false_iff]
      exact ⟨numTermHasVar_of_gt t (by omega), soHasAnyNumVar_of_gt φ (by omega)⟩

private theorem soHasAnyNumVar_freshen {u : Nat} :
    ∀ (φ : SOFormula) (renN renS : Nat → Nat) (nextN nextS : Nat),
      u < nextN → (∀ a, φ.hasAnyNumVar a = true → renN a ≠ u) →
      (φ.freshen renN renS nextN nextS).1.hasAnyNumVar u = false
  | .s0 φ, renN, renS, nextN, _, hun, hr => by
      dsimp only [SOFormula.freshen, SOFormula.hasAnyNumVar]
      exact sigmaB0HasAnyNumVar_freshen (sigmaB0MapStr renS φ) renN nextN hun
        (fun a ha => hr a (by
          dsimp only [SOFormula.hasAnyNumVar]; rw [← sigmaB0HasAnyNumVar_mapStr renS a φ]; exact ha))
  | .neg φ, renN, renS, nextN, nextS, hun, hr =>
      soHasAnyNumVar_freshen φ renN renS nextN nextS hun hr
  | .and φ ψ, renN, renS, nextN, nextS, hun, hr |
    .or φ ψ, renN, renS, nextN, nextS, hun, hr |
    .imp φ ψ, renN, renS, nextN, nextS, hun, hr => by
      have h1 := soHasAnyNumVar_freshen φ renN renS nextN nextS hun
        (fun a ha => hr a (by simp [SOFormula.hasAnyNumVar, ha]))
      have hsp := (soFreshen_spec φ renN renS nextN nextS).1
      have h2 := soHasAnyNumVar_freshen ψ renN renS
        (φ.freshen renN renS nextN nextS).2.1 (φ.freshen renN renS nextN nextS).2.2
        (by omega) (fun a ha => hr a (by simp [SOFormula.hasAnyNumVar, ha]))
      simp only [SOFormula.freshen, SOFormula.hasAnyNumVar, Bool.or_eq_false_iff]
      exact ⟨h1, h2⟩
  | .bAll x b φ, renN, renS, nextN, nextS, hun, hr |
    .bEx x b φ, renN, renS, nextN, nextS, hun, hr => by
      simp only [SOFormula.freshen, SOFormula.hasAnyNumVar, Bool.or_eq_false_iff,
        decide_eq_false_iff_not]
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · exact numTermHasVar_mapVar_of_has (numTermMapStr renS b) renN u
          (fun y hy => hr y (by
            rw [numTermHasVar_numTermMapStr] at hy; simp [SOFormula.hasAnyNumVar, hy]))
      · exact soHasAnyNumVar_freshen φ (updateEnv renN x nextN) renS (nextN + 1) nextS
          (by omega) (fun a ha => by
            by_cases hax : a = x
            · subst hax; simp [updateEnv]; omega
            · simp [updateEnv, hax]; exact hr a (by simp [SOFormula.hasAnyNumVar, ha]))
  | .exStr X t φ, renN, renS, nextN, nextS, hun, hr |
    .allStr X t φ, renN, renS, nextN, nextS, hun, hr => by
      simp only [SOFormula.freshen, SOFormula.hasAnyNumVar, Bool.or_eq_false_iff]
      refine ⟨?_, ?_⟩
      · exact numTermHasVar_mapVar_of_has (numTermMapStr renS t) renN u
          (fun y hy => hr y (by
            rw [numTermHasVar_numTermMapStr] at hy; simp [SOFormula.hasAnyNumVar, hy]))
      · exact soHasAnyNumVar_freshen φ renN (updateEnv renS X nextS) nextN (nextS + 1)
          hun (fun a ha => hr a (by simp [SOFormula.hasAnyNumVar, ha]))

private theorem soHasAnyNumVar_substNumRaw {u x w : Nat} (huw : u < w) :
    ∀ φ : SOFormula, φ.hasAnyNumVar u = false → (φ.substNumRaw x (.var w)).hasAnyNumVar u = false
  | .s0 φ, h => sigmaB0HasAnyNumVar_substNum_var huw φ h
  | .neg φ, h => soHasAnyNumVar_substNumRaw huw φ h
  | .and φ ψ, h | .or φ ψ, h | .imp φ ψ, h => by
      simp only [SOFormula.hasAnyNumVar, Bool.or_eq_false_iff] at h
      simp only [SOFormula.substNumRaw, SOFormula.hasAnyNumVar, Bool.or_eq_false_iff]
      exact ⟨soHasAnyNumVar_substNumRaw huw φ h.1, soHasAnyNumVar_substNumRaw huw ψ h.2⟩
  | .bAll y b φ, h | .bEx y b φ, h => by
      simp only [SOFormula.hasAnyNumVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      dsimp only [SOFormula.substNumRaw]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, SOFormula.hasAnyNumVar, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        refine ⟨⟨h.1.1, ?_⟩, h.2⟩
        rw [numTermHasVar_substNum u y (.var w) b, h.1.2]
        simp [numTermHasVar, (Nat.ne_of_lt huw).symm]
      · simp only [hyx, ↓reduceIte, SOFormula.hasAnyNumVar, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        refine ⟨⟨h.1.1, ?_⟩, soHasAnyNumVar_substNumRaw huw φ h.2⟩
        rw [numTermHasVar_substNum u x (.var w) b, h.1.2]
        simp [numTermHasVar, (Nat.ne_of_lt huw).symm]
  | .exStr _ t φ, h | .allStr _ t φ, h => by
      simp only [SOFormula.hasAnyNumVar, Bool.or_eq_false_iff] at h
      simp only [SOFormula.substNumRaw, SOFormula.hasAnyNumVar, Bool.or_eq_false_iff]
      refine ⟨?_, soHasAnyNumVar_substNumRaw huw φ h.2⟩
      rw [numTermHasVar_substNum u x (.var w) t, h.1]
      simp [numTermHasVar, (Nat.ne_of_lt huw).symm]

/-- Variables strictly below `w` remain absent after `substNum x (.var w)` in `SOFormula`. -/
theorem soHasAnyNumVar_substNum_var {u x w : Nat} (huw : u < w) :
    ∀ φ : SOFormula, φ.hasAnyNumVar u = false → (φ.substNum x (.var w)).hasAnyNumVar u = false
  | .s0 φ, h => sigmaB0HasAnyNumVar_substNum_var huw φ h
  | .neg φ, h => soHasAnyNumVar_substNum_var huw φ h
  | .and φ ψ, h | .or φ ψ, h | .imp φ ψ, h => by
      simp only [SOFormula.hasAnyNumVar, Bool.or_eq_false_iff] at h
      simp only [SOFormula.substNum, SOFormula.hasAnyNumVar, Bool.or_eq_false_iff]
      exact ⟨soHasAnyNumVar_substNum_var huw φ h.1, soHasAnyNumVar_substNum_var huw ψ h.2⟩
  | .bAll y b φ, h | .bEx y b φ, h => by
      simp only [SOFormula.hasAnyNumVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      dsimp only [SOFormula.substNum]
      have hsubb : numTermHasVar u (b.substNum x (.var w)) = false := by
        rw [numTermHasVar_substNum u x (.var w) b, h.1.2]
        simp [numTermHasVar, (Nat.ne_of_lt huw).symm]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, SOFormula.hasAnyNumVar, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        exact ⟨⟨h.1.1, hsubb⟩, h.2⟩
      · by_cases hyw : y ≤ (NumTerm.var w).maxVar
        · simp only [hyx, hyw, ↓reduceIte, SOFormula.hasAnyNumVar, Bool.or_eq_false_iff,
            decide_eq_false_iff_not]
          have hnw : u < max φ.maxNumVar (max x (max y (NumTerm.var w).maxVar)) + 1 := by
            simp only [NumTerm.maxVar] at hyw ⊢; omega
          refine ⟨⟨by omega, hsubb⟩, soHasAnyNumVar_substNumRaw huw _ ?_⟩
          exact soHasAnyNumVar_freshen φ (updateEnv id y _) id _ _ (by omega)
            (fun a ha => by
              by_cases hay : a = y
              · subst hay; simp [updateEnv]; omega
              · simp [updateEnv, hay]; intro hau; subst hau; rw [h.2] at ha; cases ha)
        · simp only [hyx, hyw, ↓reduceIte, SOFormula.hasAnyNumVar, Bool.or_eq_false_iff,
            decide_eq_false_iff_not]
          exact ⟨⟨h.1.1, hsubb⟩, soHasAnyNumVar_substNum_var huw φ h.2⟩
  | .exStr X t φ, h | .allStr X t φ, h => by
      simp only [SOFormula.hasAnyNumVar, Bool.or_eq_false_iff] at h
      dsimp only [SOFormula.substNum]
      have hXs : NumTerm.hasStrVar X (.var w) = false := rfl
      simp only [hXs, Bool.false_eq_true, ↓reduceIte, SOFormula.hasAnyNumVar, Bool.or_eq_false_iff]
      refine ⟨?_, soHasAnyNumVar_substNum_var huw φ h.2⟩
      rw [numTermHasVar_substNum u x (.var w) t, h.1]
      simp [numTermHasVar, (Nat.ne_of_lt huw).symm]

/-- Check whether `u` appears as a `letNum`, `letMin`, or `lamBAll` binder in `HVal0`. -/
def HVal0.hasBinderNumVar (u : Nat) : HVal0 → Bool
  | .unit => false
  | .pair a b => a.hasBinderNumVar u || b.hasBinderNumVar u
  | .num _ r | .str _ r => r.hasBinderNumVar u
  | .ite _ a b => a.hasBinderNumVar u || b.hasBinderNumVar u
  | .letNum x _ body => decide (x = u) || body.hasBinderNumVar u
  | .letMin x _ _ body => decide (x = u) || body.hasBinderNumVar u
  | .letStr _ _ body => body.hasBinderNumVar u
  | .lamBAll z body => decide (z = u) || body.hasBinderNumVar u

/-- Every numeric binder of `HVal0` is bounded by `h.maxVar`. -/
theorem hVal0_hasBinderNumVar_le_maxVar :
    ∀ {h : HVal0} {u : Nat}, h.hasBinderNumVar u = true → u ≤ h.maxVar
  | .pair a b, u, h => by
      simp only [HVal0.hasBinderNumVar, Bool.or_eq_true] at h
      rcases h with ha | hb
      · exact Nat.le_trans (hVal0_hasBinderNumVar_le_maxVar ha) (Nat.le_max_left _ _)
      · exact Nat.le_trans (hVal0_hasBinderNumVar_le_maxVar hb) (Nat.le_max_right _ _)
  | .num n r, u, h => by
      dsimp only [HVal0.maxVar]
      exact Nat.le_trans (hVal0_hasBinderNumVar_le_maxVar (h := r) h) (Nat.le_max_right n.maxVar r.maxVar)
  | .str s r, u, h => by
      dsimp only [HVal0.maxVar]
      exact Nat.le_trans (hVal0_hasBinderNumVar_le_maxVar (h := r) h) (Nat.le_max_right s.maxVar r.maxVar)
  | .ite c a b, u, h => by
      simp only [HVal0.hasBinderNumVar, Bool.or_eq_true] at h
      rcases h with ha | hb
      · exact Nat.le_trans (hVal0_hasBinderNumVar_le_maxVar ha)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · exact Nat.le_trans (hVal0_hasBinderNumVar_le_maxVar hb)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | .letNum x _ body, u, h => by
      simp only [HVal0.hasBinderNumVar, Bool.or_eq_true, decide_eq_true_eq] at h
      dsimp only [HVal0.maxVar]
      rcases h with rfl | hb
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (hVal0_hasBinderNumVar_le_maxVar hb)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | .letMin x _ _ body, u, h => by
      simp only [HVal0.hasBinderNumVar, Bool.or_eq_true, decide_eq_true_eq] at h
      dsimp only [HVal0.maxVar]
      rcases h with rfl | hb
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (hVal0_hasBinderNumVar_le_maxVar hb)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  | .letStr _ g body, u, h => by
      dsimp only [HVal0.maxVar]
      exact Nat.le_trans (hVal0_hasBinderNumVar_le_maxVar (h := body) h) (Nat.le_max_right g.maxVar body.maxVar)
  | .lamBAll z body, u, h => by
      simp only [HVal0.hasBinderNumVar, Bool.or_eq_true, decide_eq_true_eq] at h
      dsimp only [HVal0.maxVar]
      rcases h with rfl | hb
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (hVal0_hasBinderNumVar_le_maxVar hb) (Nat.le_max_right _ _)

/-- Check whether `W` appears as a `letStr` binder anywhere inside `HVal0` or its subexpressions. -/
def HVal0.hasBinderStrVar (W : Nat) : HVal0 → Bool
  | .unit => false
  | .pair a b => a.hasBinderStrVar W || b.hasBinderStrVar W
  | .num n r => n.hasLetStrBinder W || r.hasBinderStrVar W
  | .str s r => s.hasLetStrBinder W || r.hasBinderStrVar W
  | .ite c a b => c.hasLetStrBinder W || a.hasBinderStrVar W || b.hasBinderStrVar W
  | .letNum _ n body => n.hasLetStrBinder W || body.hasBinderStrVar W
  | .letMin _ _ cond body => cond.hasLetStrBinder W || body.hasBinderStrVar W
  | .letStr Z g body => decide (Z = W) || g.hasLetStrBinder W || body.hasBinderStrVar W
  | .lamBAll _ body => body.hasBinderStrVar W

/-- Structural well-formedness condition requiring every `lamBAll z body` binder in `HVal0`
to strictly exceed all numeric binders inside `body`. -/
def HVal0.wfLam : HVal0 → Prop
  | .unit => True
  | .pair a b => a.wfLam ∧ b.wfLam
  | .num _ r | .str _ r => r.wfLam
  | .ite _ a b => a.wfLam ∧ b.wfLam
  | .letNum _ _ body | .letMin _ _ _ body | .letStr _ _ body => body.wfLam
  | .lamBAll z body => (∀ u, body.hasBinderNumVar u = true → u < z) ∧ body.wfLam

/-- Compatibility of `HVal0` binders with `SOFormula`: no numeric/string binder in `h` occurs in
`φ`, and every `lamBAll` binder in `h` strictly exceeds its body's `maxVar`. -/
def HBindersSafe (φ : SOFormula) (h : HVal0) : Prop :=
  (∀ u, h.hasBinderNumVar u = true → φ.hasAnyNumVar u = false) ∧
  (∀ W, h.hasBinderStrVar W = true → φ.hasStrVar W = false) ∧
  h.wfLam

/-- Any `HVal0` whose binders exceed formula maxima and satisfies `wfLam` is `HBindersSafe`. -/
theorem hBindersSafe_of_gt {φ : SOFormula} {h : HVal0}
    (hN : ∀ u, h.hasBinderNumVar u = true → φ.maxNumVar < u)
    (hS : ∀ W, h.hasBinderStrVar W = true → φ.maxStrVar < W)
    (hwf : h.wfLam) : HBindersSafe φ h :=
  ⟨fun u hu => soHasAnyNumVar_of_gt φ (hN u hu),
   fun W hW => SOFormula.hasStrVar_of_gt φ (hS W hW),
   hwf⟩

/-- Structural semantic equivalence relation between two `SOFormula`s under pairs of
environments `(ρ₁, σ₁)` and `(ρ₂, σ₂)`. -/
def FormulaRel (ρ₁ ρ₂ : Nat → Nat) (σ₁ σ₂ : Nat → Word) : SOFormula → SOFormula → Prop
  | .s0 p₁, .s0 p₂ => satSigmaB0 ρ₁ σ₁ p₁ = satSigmaB0 ρ₂ σ₂ p₂
  | .neg φ₁, .neg φ₂ => FormulaRel ρ₁ ρ₂ σ₁ σ₂ φ₁ φ₂
  | .and φ₁ ψ₁, .and φ₂ ψ₂ =>
      FormulaRel ρ₁ ρ₂ σ₁ σ₂ φ₁ φ₂ ∧ FormulaRel ρ₁ ρ₂ σ₁ σ₂ ψ₁ ψ₂
  | .or φ₁ ψ₁, .or φ₂ ψ₂ =>
      FormulaRel ρ₁ ρ₂ σ₁ σ₂ φ₁ φ₂ ∧ FormulaRel ρ₁ ρ₂ σ₁ σ₂ ψ₁ ψ₂
  | .imp φ₁ ψ₁, .imp φ₂ ψ₂ =>
      FormulaRel ρ₁ ρ₂ σ₁ σ₂ φ₁ φ₂ ∧ FormulaRel ρ₁ ρ₂ σ₁ σ₂ ψ₁ ψ₂
  | .bAll x₁ b₁ ψ₁, .bAll x₂ b₂ ψ₂ =>
      b₁.eval ρ₁ σ₁ = b₂.eval ρ₂ σ₂ ∧
      ∀ m : Nat, FormulaRel (updateEnv ρ₁ x₁ m) (updateEnv ρ₂ x₂ m) σ₁ σ₂ ψ₁ ψ₂
  | .bEx x₁ b₁ ψ₁, .bEx x₂ b₂ ψ₂ =>
      b₁.eval ρ₁ σ₁ = b₂.eval ρ₂ σ₂ ∧
      ∀ m : Nat, FormulaRel (updateEnv ρ₁ x₁ m) (updateEnv ρ₂ x₂ m) σ₁ σ₂ ψ₁ ψ₂
  | .exStr X₁ t₁ ψ₁, .exStr X₂ t₂ ψ₂ =>
      t₁.eval ρ₁ σ₁ = t₂.eval ρ₂ σ₂ ∧
      ∀ w : Word, FormulaRel ρ₁ ρ₂ (updateEnv σ₁ X₁ w) (updateEnv σ₂ X₂ w) ψ₁ ψ₂
  | .allStr X₁ t₁ ψ₁, .allStr X₂ t₂ ψ₂ =>
      t₁.eval ρ₁ σ₁ = t₂.eval ρ₂ σ₂ ∧
      ∀ w : Word, FormulaRel ρ₁ ρ₂ (updateEnv σ₁ X₁ w) (updateEnv σ₂ X₂ w) ψ₁ ψ₂
  | _, _ => False

/-- `FormulaRel`-equivalent formulas agree on `hasNoStrQuant`. -/
theorem formulaRel_hasNoStrQuant {ρ₁ ρ₂ : Nat → Nat} {σ₁ σ₂ : Nat → Word} :
    ∀ {φ₁ φ₂ : SOFormula}, FormulaRel ρ₁ ρ₂ σ₁ σ₂ φ₁ φ₂ →
      hasNoStrQuant φ₁ = hasNoStrQuant φ₂
  | .s0 _, .s0 _, _ => rfl
  | .neg φ₁, .neg φ₂, h => formulaRel_hasNoStrQuant (φ₁ := φ₁) (φ₂ := φ₂) h
  | .and _ _, .and _ _, h => by
      dsimp only [hasNoStrQuant]; rw [formulaRel_hasNoStrQuant h.1, formulaRel_hasNoStrQuant h.2]
  | .or _ _, .or _ _, h => by
      dsimp only [hasNoStrQuant]; rw [formulaRel_hasNoStrQuant h.1, formulaRel_hasNoStrQuant h.2]
  | .imp _ _, .imp _ _, h => by
      dsimp only [hasNoStrQuant]; rw [formulaRel_hasNoStrQuant h.1, formulaRel_hasNoStrQuant h.2]
  | .bAll _ _ ψ₁, .bAll _ _ ψ₂, h => formulaRel_hasNoStrQuant (φ₁ := ψ₁) (φ₂ := ψ₂) (h.2 0)
  | .bEx _ _ ψ₁, .bEx _ _ ψ₂, h => formulaRel_hasNoStrQuant (φ₁ := ψ₁) (φ₂ := ψ₂) (h.2 0)
  | .exStr _ _ _, .exStr _ _ _, _ => rfl
  | .allStr _ _ _, .allStr _ _ _, _ => rfl
termination_by φ₁ _ _ => sizeOf φ₁

/-- `FormulaRel`-equivalent formulas have equal `astDepth`. -/
theorem formulaRel_astDepth {ρ₁ ρ₂ : Nat → Nat} {σ₁ σ₂ : Nat → Word} :
    ∀ {φ₁ φ₂ : SOFormula}, FormulaRel ρ₁ ρ₂ σ₁ σ₂ φ₁ φ₂ → φ₁.astDepth = φ₂.astDepth
  | .s0 _, .s0 _, _ => rfl
  | .neg φ₁, .neg φ₂, h => congrArg (· + 1) (formulaRel_astDepth (φ₁ := φ₁) (φ₂ := φ₂) h)
  | .and a₁ b₁, .and a₂ b₂, h => by
      dsimp only [SOFormula.astDepth]
      rw [formulaRel_astDepth (φ₁ := a₁) (φ₂ := a₂) h.1, formulaRel_astDepth (φ₁ := b₁) (φ₂ := b₂) h.2]
  | .or a₁ b₁, .or a₂ b₂, h => by
      dsimp only [SOFormula.astDepth]
      rw [formulaRel_astDepth (φ₁ := a₁) (φ₂ := a₂) h.1, formulaRel_astDepth (φ₁ := b₁) (φ₂ := b₂) h.2]
  | .imp a₁ b₁, .imp a₂ b₂, h => by
      dsimp only [SOFormula.astDepth]
      rw [formulaRel_astDepth (φ₁ := a₁) (φ₂ := a₂) h.1, formulaRel_astDepth (φ₁ := b₁) (φ₂ := b₂) h.2]
  | .bAll _ _ ψ₁, .bAll _ _ ψ₂, h => congrArg (· + 1) (formulaRel_astDepth (φ₁ := ψ₁) (φ₂ := ψ₂) (h.2 0))
  | .bEx _ _ ψ₁, .bEx _ _ ψ₂, h => congrArg (· + 1) (formulaRel_astDepth (φ₁ := ψ₁) (φ₂ := ψ₂) (h.2 0))
  | .exStr _ _ ψ₁, .exStr _ _ ψ₂, h => congrArg (· + 1) (formulaRel_astDepth (φ₁ := ψ₁) (φ₂ := ψ₂) (h.2 []))
  | .allStr _ _ ψ₁, .allStr _ _ ψ₂, h => congrArg (· + 1) (formulaRel_astDepth (φ₁ := ψ₁) (φ₂ := ψ₂) (h.2 []))

termination_by φ₁ _ _ => sizeOf φ₁

/-- `FormulaRel`-equivalent formulas have equal `evalSOBool` truth values. -/
theorem formulaRel_evalSOBool {ρ₁ ρ₂ : Nat → Nat} {σ₁ σ₂ : Nat → Word} :
    ∀ {φ₁ φ₂ : SOFormula}, FormulaRel ρ₁ ρ₂ σ₁ σ₂ φ₁ φ₂ →
      evalSOBool ρ₁ σ₁ φ₁ = evalSOBool ρ₂ σ₂ φ₂
  | .s0 _, .s0 _, h => h
  | .neg _, .neg _, h => congrArg (!·) (formulaRel_evalSOBool h)
  | .and _ _, .and _ _, h => by
      dsimp only [evalSOBool]; rw [formulaRel_evalSOBool h.1, formulaRel_evalSOBool h.2]
  | .or _ _, .or _ _, h => by
      dsimp only [evalSOBool]; rw [formulaRel_evalSOBool h.1, formulaRel_evalSOBool h.2]
  | .imp _ _, .imp _ _, h => by
      dsimp only [evalSOBool]; rw [formulaRel_evalSOBool h.1, formulaRel_evalSOBool h.2]
  | .bAll _ _ ψ₁, .bAll _ _ ψ₂, h => by
      dsimp only [evalSOBool]
      rw [h.1]; congr 1; funext m; exact formulaRel_evalSOBool (φ₁ := ψ₁) (φ₂ := ψ₂) (h.2 m)
  | .bEx _ _ ψ₁, .bEx _ _ ψ₂, h => by
      dsimp only [evalSOBool]
      rw [h.1]; congr 1; funext m; exact formulaRel_evalSOBool (φ₁ := ψ₁) (φ₂ := ψ₂) (h.2 m)
  | .exStr _ _ ψ₁, .exStr _ _ ψ₂, h => by
      dsimp only [evalSOBool]
      rw [h.1]; congr 1; funext w; exact formulaRel_evalSOBool (φ₁ := ψ₁) (φ₂ := ψ₂) (h.2 w)
  | .allStr _ _ ψ₁, .allStr _ _ ψ₂, h => by
      dsimp only [evalSOBool]
      rw [h.1]; congr 1; funext w; exact formulaRel_evalSOBool (φ₁ := ψ₁) (φ₂ := ψ₂) (h.2 w)
termination_by φ₁ _ _ => sizeOf φ₁

/-- Reflexivity of `FormulaRel`. -/
theorem formulaRel_refl (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ φ : SOFormula, FormulaRel ρ ρ σ σ φ φ
  | .s0 _ => rfl
  | .neg φ => formulaRel_refl ρ σ φ
  | .and φ ψ | .or φ ψ | .imp φ ψ => ⟨formulaRel_refl ρ σ φ, formulaRel_refl ρ σ ψ⟩
  | .bAll x _ φ | .bEx x _ φ => ⟨rfl, fun m => formulaRel_refl (updateEnv ρ x m) σ φ⟩
  | .exStr X _ φ | .allStr X _ φ => ⟨rfl, fun w => formulaRel_refl ρ (updateEnv σ X w) φ⟩

/-- Symmetry of `FormulaRel`. -/
theorem formulaRel_symm :
    ∀ {ρ₁ ρ₂ : Nat → Nat} {σ₁ σ₂ : Nat → Word} {φ₁ φ₂ : SOFormula},
      FormulaRel ρ₁ ρ₂ σ₁ σ₂ φ₁ φ₂ → FormulaRel ρ₂ ρ₁ σ₂ σ₁ φ₂ φ₁
  | _, _, _, _, .s0 _, .s0 _, h => h.symm
  | _, _, _, _, .neg φ₁, .neg φ₂, h => formulaRel_symm (φ₁ := φ₁) (φ₂ := φ₂) h
  | _, _, _, _, .and _ _, .and _ _, h | _, _, _, _, .or _ _, .or _ _, h |
    _, _, _, _, .imp _ _, .imp _ _, h => ⟨formulaRel_symm h.1, formulaRel_symm h.2⟩
  | _, _, _, _, .bAll _ _ _, .bAll _ _ _, h | _, _, _, _, .bEx _ _ _, .bEx _ _ _, h =>
      ⟨h.1.symm, fun m => formulaRel_symm (h.2 m)⟩
  | _, _, _, _, .exStr _ _ _, .exStr _ _ _, h | _, _, _, _, .allStr _ _ _, .allStr _ _ _, h =>
      ⟨h.1.symm, fun w => formulaRel_symm (h.2 w)⟩
termination_by _ _ _ _ φ₁ _ _ => sizeOf φ₁

/-- Transitivity of `FormulaRel`. -/
theorem formulaRel_trans :
    ∀ {ρ₁ ρ₂ ρ₃ : Nat → Nat} {σ₁ σ₂ σ₃ : Nat → Word} {φ₁ φ₂ φ₃ : SOFormula},
      FormulaRel ρ₁ ρ₂ σ₁ σ₂ φ₁ φ₂ →
      FormulaRel ρ₂ ρ₃ σ₂ σ₃ φ₂ φ₃ →
      FormulaRel ρ₁ ρ₃ σ₁ σ₃ φ₁ φ₃
  | _, _, _, _, _, _, .s0 _, .s0 _, .s0 _, h1, h2 => h1.trans h2
  | _, _, _, _, _, _, .neg φ₁, .neg φ₂, .neg φ₃, h1, h2 =>
      formulaRel_trans (φ₁ := φ₁) (φ₂ := φ₂) (φ₃ := φ₃) h1 h2
  | _, _, _, _, _, _, .and _ _, .and _ _, .and _ _, h1, h2 |
    _, _, _, _, _, _, .or _ _, .or _ _, .or _ _, h1, h2 |
    _, _, _, _, _, _, .imp _ _, .imp _ _, .imp _ _, h1, h2 =>
      ⟨formulaRel_trans h1.1 h2.1, formulaRel_trans h1.2 h2.2⟩
  | _, _, _, _, _, _, .bAll _ _ _, .bAll _ _ _, .bAll _ _ _, h1, h2 |
    _, _, _, _, _, _, .bEx _ _ _, .bEx _ _ _, .bEx _ _ _, h1, h2 =>
      ⟨h1.1.trans h2.1, fun m => formulaRel_trans (h1.2 m) (h2.2 m)⟩
  | _, _, _, _, _, _, .exStr _ _ _, .exStr _ _ _, .exStr _ _ _, h1, h2 |
    _, _, _, _, _, _, .allStr _ _ _, .allStr _ _ _, .allStr _ _ _, h1, h2 =>
      ⟨h1.1.trans h2.1, fun w => formulaRel_trans (h1.2 w) (h2.2 w)⟩
termination_by _ _ _ _ _ _ φ₁ _ _ _ _ => sizeOf φ₁

/-- Updating an unused numeric variable preserves `NumTerm.eval`. -/
theorem numTerm_eval_update_unused (u val : Nat) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ t : NumTerm, numTermHasVar u t = false → t.eval (updateEnv ρ u val) σ = t.eval ρ σ
  | .var y, h => by
      simp only [numTermHasVar, decide_eq_false_iff_not] at h
      simp [NumTerm.eval, NumTerm.evalLen, updateEnv, h]
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add a b, h => by
      simp only [numTermHasVar, Bool.or_eq_false_iff] at h
      have ha := numTerm_eval_update_unused u val ρ σ a h.1
      have hb := numTerm_eval_update_unused u val ρ σ b h.2
      dsimp only [NumTerm.eval, NumTerm.evalLen] at ha hb ⊢
      omega
  | .mul a b, h => by
      simp only [numTermHasVar, Bool.or_eq_false_iff] at h
      have ha := numTerm_eval_update_unused u val ρ σ a h.1
      have hb := numTerm_eval_update_unused u val ρ σ b h.2
      dsimp only [NumTerm.eval, NumTerm.evalLen] at ha hb ⊢
      rw [ha, hb]

/-- Updating an unused numeric variable preserves `satSigmaB0`. -/
theorem satSigmaB0_updateNum_unused' (u val : Nat) :
    ∀ (φ : SigmaB0Form) (ρ : Nat → Nat) (σ : Nat → Word),
      sigmaB0HasFreeNumVar u φ = false → satSigmaB0 (updateEnv ρ u val) σ φ = satSigmaB0 ρ σ φ
  | .eq a b, ρ, σ, h | .le a b, ρ, σ, h | .lt a b, ρ, σ, h => by
      simp only [sigmaB0HasFreeNumVar, Bool.or_eq_false_iff] at h
      dsimp only [satSigmaB0]
      rw [numTerm_eval_update_unused u val ρ σ a h.1, numTerm_eval_update_unused u val ρ σ b h.2]
  | .mem t _, ρ, σ, h => by
      dsimp only [satSigmaB0]
      rw [numTerm_eval_update_unused u val ρ σ t h]
  | .const _, _, _, _ => rfl
  | .neg φ, ρ, σ, h => congrArg (!·) (satSigmaB0_updateNum_unused' u val φ ρ σ h)
  | .and φ ψ, ρ, σ, h => by
      simp only [sigmaB0HasFreeNumVar, Bool.or_eq_false_iff] at h
      dsimp only [satSigmaB0]
      rw [satSigmaB0_updateNum_unused' u val φ ρ σ h.1, satSigmaB0_updateNum_unused' u val ψ ρ σ h.2]
  | .or φ ψ, ρ, σ, h => by
      simp only [sigmaB0HasFreeNumVar, Bool.or_eq_false_iff] at h
      dsimp only [satSigmaB0]
      rw [satSigmaB0_updateNum_unused' u val φ ρ σ h.1, satSigmaB0_updateNum_unused' u val ψ ρ σ h.2]
  | .bAll y b φ, ρ, σ, h | .bEx y b φ, ρ, σ, h => by
      simp only [sigmaB0HasFreeNumVar, Bool.or_eq_false_iff] at h
      dsimp only [satSigmaB0]
      rw [numTerm_eval_update_unused u val ρ σ b h.1]
      congr 1; funext m
      by_cases huy : y = u
      · subst huy; simp only [SecondOrderPSpaceExpArith.updateEnv_idem]
      · rw [SecondOrderPSpaceExpArith.updateEnv_comm ρ val m (Ne.symm huy)]
        have hf : sigmaB0HasFreeNumVar u φ = false := by simpa [huy] using h.2
        exact satSigmaB0_updateNum_unused' u val φ (updateEnv ρ y m) σ hf

/-- Updating an unused free numeric variable on the left preserves `FormulaRel`. -/
theorem formulaRel_updateNum_unused_left (u val : Nat) :
    ∀ {ρ₁ ρ₂ : Nat → Nat} {σ₁ σ₂ : Nat → Word} {φ₁ φ₂ : SOFormula},
      soHasFreeNumVar u φ₁ = false →
      FormulaRel ρ₁ ρ₂ σ₁ σ₂ φ₁ φ₂ →
      FormulaRel (updateEnv ρ₁ u val) ρ₂ σ₁ σ₂ φ₁ φ₂
  | ρ₁, ρ₂, σ₁, σ₂, .s0 p₁, .s0 p₂, hfree, h => by
      dsimp only [FormulaRel, evalSOBool] at h ⊢
      exact (satSigmaB0_updateNum_unused' u val p₁ ρ₁ σ₁ hfree).trans h
  | ρ₁, ρ₂, σ₁, σ₂, .neg φ₁, .neg φ₂, hfree, h =>
      formulaRel_updateNum_unused_left u val (φ₁ := φ₁) (φ₂ := φ₂) hfree h
  | ρ₁, ρ₂, σ₁, σ₂, .and φ₁ ψ₁, .and φ₂ ψ₂, hfree, h |
    ρ₁, ρ₂, σ₁, σ₂, .or φ₁ ψ₁, .or φ₂ ψ₂, hfree, h |
    ρ₁, ρ₂, σ₁, σ₂, .imp φ₁ ψ₁, .imp φ₂ ψ₂, hfree, h => by
      simp only [soHasFreeNumVar, Bool.or_eq_false_iff] at hfree
      exact ⟨formulaRel_updateNum_unused_left u val hfree.1 h.1,
        formulaRel_updateNum_unused_left u val hfree.2 h.2⟩
  | ρ₁, ρ₂, σ₁, σ₂, .bAll x₁ b₁ ψ₁, .bAll x₂ b₂ ψ₂, hfree, h |
    ρ₁, ρ₂, σ₁, σ₂, .bEx x₁ b₁ ψ₁, .bEx x₂ b₂ ψ₂, hfree, h => by
      simp only [soHasFreeNumVar, Bool.or_eq_false_iff] at hfree
      refine ⟨(numTerm_eval_update_unused u val ρ₁ σ₁ b₁ hfree.1).trans h.1, fun m => ?_⟩
      by_cases hux : u = x₁
      · subst hux
        simpa only [SecondOrderPSpaceExpArith.updateEnv_idem] using h.2 m
      · rw [SecondOrderPSpaceExpArith.updateEnv_comm ρ₁ val m hux]
        have hfψ : soHasFreeNumVar u ψ₁ = false := by
          have h2 := hfree.2
          simp only [Ne.symm hux, ↓reduceIte] at h2
          exact h2
        exact formulaRel_updateNum_unused_left u val hfψ (h.2 m)
  | ρ₁, ρ₂, σ₁, σ₂, .exStr X₁ t₁ ψ₁, .exStr X₂ t₂ ψ₂, hfree, h |
    ρ₁, ρ₂, σ₁, σ₂, .allStr X₁ t₁ ψ₁, .allStr X₂ t₂ ψ₂, hfree, h => by
      simp only [soHasFreeNumVar, Bool.or_eq_false_iff] at hfree
      exact ⟨(numTerm_eval_update_unused u val ρ₁ σ₁ t₁ hfree.1).trans h.1,
        fun w => formulaRel_updateNum_unused_left u val hfree.2 (h.2 w)⟩
termination_by _ _ _ _ φ₁ _ _ _ => sizeOf φ₁

/-- Updating an unused free numeric variable on the right preserves `FormulaRel`. -/
theorem formulaRel_updateNum_unused_right (u val : Nat)
    {ρ₁ ρ₂ : Nat → Nat} {σ₁ σ₂ : Nat → Word} {φ₁ φ₂ : SOFormula}
    (hfree : soHasFreeNumVar u φ₂ = false)
    (h : FormulaRel ρ₁ ρ₂ σ₁ σ₂ φ₁ φ₂) :
    FormulaRel ρ₁ (updateEnv ρ₂ u val) σ₁ σ₂ φ₁ φ₂ :=
  formulaRel_symm (formulaRel_updateNum_unused_left u val hfree (formulaRel_symm h))

/-- Updating an unused free string variable on the left preserves `FormulaRel`. -/
theorem formulaRel_updateStr_unused_left (W : Nat) (w : Word) :
    ∀ {ρ₁ ρ₂ : Nat → Nat} {σ₁ σ₂ : Nat → Word} {φ₁ φ₂ : SOFormula},
      φ₁.hasFreeStrVar W = false →
      FormulaRel ρ₁ ρ₂ σ₁ σ₂ φ₁ φ₂ →
      FormulaRel ρ₁ ρ₂ (updateEnv σ₁ W w) σ₂ φ₁ φ₂
  | ρ₁, ρ₂, σ₁, σ₂, .s0 p₁, .s0 p₂, hfree, h => by
      have hu := Bool.eq_iff_iff.mpr (satSO_updateStr_unused W w (.s0 p₁) ρ₁ σ₁ hfree)
      exact hu.trans h
  | ρ₁, ρ₂, σ₁, σ₂, .neg φ₁, .neg φ₂, hfree, h =>
      formulaRel_updateStr_unused_left W w (φ₁ := φ₁) (φ₂ := φ₂) hfree h
  | ρ₁, ρ₂, σ₁, σ₂, .and φ₁ ψ₁, .and φ₂ ψ₂, hfree, h |
    ρ₁, ρ₂, σ₁, σ₂, .or φ₁ ψ₁, .or φ₂ ψ₂, hfree, h |
    ρ₁, ρ₂, σ₁, σ₂, .imp φ₁ ψ₁, .imp φ₂ ψ₂, hfree, h => by
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_false_iff] at hfree
      exact ⟨formulaRel_updateStr_unused_left W w hfree.1 h.1,
        formulaRel_updateStr_unused_left W w hfree.2 h.2⟩
  | ρ₁, ρ₂, σ₁, σ₂, .bAll x₁ b₁ ψ₁, .bAll x₂ b₂ ψ₂, hfree, h |
    ρ₁, ρ₂, σ₁, σ₂, .bEx x₁ b₁ ψ₁, .bEx x₂ b₂ ψ₂, hfree, h => by
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_false_iff] at hfree
      exact ⟨(SecondOrderPSpaceExpArith.eval_updateStr_unused W w ρ₁ σ₁ b₁ hfree.1).trans h.1,
        fun m => formulaRel_updateStr_unused_left W w hfree.2 (h.2 m)⟩
  | ρ₁, ρ₂, σ₁, σ₂, .exStr X₁ t₁ ψ₁, .exStr X₂ t₂ ψ₂, hfree, h |
    ρ₁, ρ₂, σ₁, σ₂, .allStr X₁ t₁ ψ₁, .allStr X₂ t₂ ψ₂, hfree, h => by
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_false_iff] at hfree
      refine ⟨(SecondOrderPSpaceExpArith.eval_updateStr_unused W w ρ₁ σ₁ t₁ hfree.1).trans h.1, fun w' => ?_⟩
      by_cases hWX : W = X₁
      · subst hWX
        simpa only [SecondOrderPSpaceExpArith.updateEnv_idem] using h.2 w'
      · rw [SecondOrderPSpaceExpArith.updateEnv_comm σ₁ w w' hWX]
        have hfψ : ψ₁.hasFreeStrVar W = false := by
          have h2 := hfree.2
          simp only [Ne.symm hWX, ↓reduceIte] at h2
          exact h2
        exact formulaRel_updateStr_unused_left W w hfψ (h.2 w')
termination_by _ _ _ _ φ₁ _ _ _ => sizeOf φ₁

/-- Updating an unused free string variable on the right preserves `FormulaRel`. -/
theorem formulaRel_updateStr_unused_right (W : Nat) (w : Word)
    {ρ₁ ρ₂ : Nat → Nat} {σ₁ σ₂ : Nat → Word} {φ₁ φ₂ : SOFormula}
    (hfree : φ₂.hasFreeStrVar W = false)
    (h : FormulaRel ρ₁ ρ₂ σ₁ σ₂ φ₁ φ₂) :
    FormulaRel ρ₁ ρ₂ σ₁ (updateEnv σ₂ W w) φ₁ φ₂ :=
  formulaRel_symm (formulaRel_updateStr_unused_left W w hfree (formulaRel_symm h))

private theorem numTerm_eval_mapVar_mapStr (b : NumTerm) (renN renS : Nat → Nat)
    (ρ₁ ρ₂ : Nat → Nat) (σ₁ σ₂ : Nat → Word)
    (hN : ∀ y ≤ b.maxVar, ρ₁ (renN y) = ρ₂ y)
    (hS : ∀ Z ≤ numTermMaxStrVar b, σ₁ (renS Z) = σ₂ Z) :
    ((numTermMapStr renS b).mapVar renN).eval ρ₁ σ₁ = b.eval ρ₂ σ₂ := by
  induction b with
  | var y => exact hN y (by simp [NumTerm.maxVar])
  | zero | one => rfl
  | len Z =>
      dsimp only [numTermMapStr, NumTerm.mapVar, NumTerm.eval, NumTerm.evalLen]
      rw [hS Z (by simp [numTermMaxStrVar])]
  | add a c iha ihc =>
      dsimp only [NumTerm.maxVar, numTermMaxStrVar] at hN hS
      dsimp only [NumTerm.eval] at iha ihc
      dsimp only [numTermMapStr, NumTerm.mapVar, NumTerm.eval, NumTerm.evalLen]
      rw [iha (fun y hy => hN y (by omega)) (fun Z hZ => hS Z (by omega)),
        ihc (fun y hy => hN y (by omega)) (fun Z hZ => hS Z (by omega))]
  | mul a c iha ihc =>
      dsimp only [NumTerm.maxVar, numTermMaxStrVar] at hN hS
      dsimp only [NumTerm.eval] at iha ihc
      dsimp only [numTermMapStr, NumTerm.mapVar, NumTerm.eval, NumTerm.evalLen]
      rw [iha (fun y hy => hN y (by omega)) (fun Z hZ => hS Z (by omega)),
        ihc (fun y hy => hN y (by omega)) (fun Z hZ => hS Z (by omega))]

private theorem sigmaB0_freshen_mapStr_eval (φ : SigmaB0Form) (renN renS : Nat → Nat) (nextN : Nat)
    (ρ₁ ρ₂ : Nat → Nat) (σ₁ σ₂ : Nat → Word)
    (hNlt : ∀ y ≤ φ.maxVar, renN y < nextN)
    (hN : ∀ y ≤ φ.maxVar, ρ₁ (renN y) = ρ₂ y)
    (hS : ∀ Z ≤ sigmaB0MaxStrVar φ, σ₁ (renS Z) = σ₂ Z) :
    satSigmaB0 ρ₁ σ₁ ((sigmaB0MapStr renS φ).freshen renN nextN).1 = satSigmaB0 ρ₂ σ₂ φ := by
  have hf := satSigmaB0_freshen σ₁ (sigmaB0MapStr renS φ) renN ρ₂ ρ₁ nextN
    (fun y hy => hNlt y (by rwa [sigmaB0MapStr_maxVar] at hy))
    (fun y hy => hN y (by rwa [sigmaB0MapStr_maxVar] at hy))
  exact hf.trans (satSigmaB0_mapStr renS σ₂ σ₁ φ ρ₂ hS)

private theorem formulaRel_freshen_left :
    ∀ (φ : SOFormula) (renN renS : Nat → Nat) (nextN nextS : Nat)
      (ρ₁ ρ₂ : Nat → Nat) (σ₁ σ₂ : Nat → Word),
      (∀ y ≤ φ.maxNumVar, renN y < nextN) →
      (∀ Z ≤ φ.maxStrVar, renS Z < nextS) →
      (∀ y ≤ φ.maxNumVar, ρ₁ (renN y) = ρ₂ y) →
      (∀ Z ≤ φ.maxStrVar, σ₁ (renS Z) = σ₂ Z) →
      FormulaRel ρ₁ ρ₂ σ₁ σ₂ (φ.freshen renN renS nextN nextS).1 φ
  | .s0 φ, renN, renS, nextN, _, ρ₁, ρ₂, σ₁, σ₂, hNlt, _, hN, hS =>
      sigmaB0_freshen_mapStr_eval φ renN renS nextN ρ₁ ρ₂ σ₁ σ₂ hNlt hN hS
  | .neg φ, renN, renS, nextN, nextS, ρ₁, ρ₂, σ₁, σ₂, hNlt, hSlt, hN, hS =>
      formulaRel_freshen_left φ renN renS nextN nextS ρ₁ ρ₂ σ₁ σ₂ hNlt hSlt hN hS
  | .and φ ψ, renN, renS, nextN, nextS, ρ₁, ρ₂, σ₁, σ₂, hNlt, hSlt, hN, hS |
    .or φ ψ, renN, renS, nextN, nextS, ρ₁, ρ₂, σ₁, σ₂, hNlt, hSlt, hN, hS |
    .imp φ ψ, renN, renS, nextN, nextS, ρ₁, ρ₂, σ₁, σ₂, hNlt, hSlt, hN, hS => by
      dsimp only [SOFormula.maxNumVar, SOFormula.maxStrVar] at hNlt hSlt hN hS
      have hsp := soFreshen_spec φ renN renS nextN nextS
      exact ⟨formulaRel_freshen_left φ renN renS nextN nextS ρ₁ ρ₂ σ₁ σ₂
          (fun y hy => hNlt y (by omega)) (fun Z hZ => hSlt Z (by omega))
          (fun y hy => hN y (by omega)) (fun Z hZ => hS Z (by omega)),
        formulaRel_freshen_left ψ renN renS _ _ ρ₁ ρ₂ σ₁ σ₂
          (fun y hy => Nat.lt_of_lt_of_le (hNlt y (by omega)) hsp.1)
          (fun Z hZ => Nat.lt_of_lt_of_le (hSlt Z (by omega)) hsp.2.1)
          (fun y hy => hN y (by omega)) (fun Z hZ => hS Z (by omega))⟩
  | .bAll x b ψ, renN, renS, nextN, nextS, ρ₁, ρ₂, σ₁, σ₂, hNlt, hSlt, hN, hS |
    .bEx x b ψ, renN, renS, nextN, nextS, ρ₁, ρ₂, σ₁, σ₂, hNlt, hSlt, hN, hS => by
      dsimp only [SOFormula.maxNumVar, SOFormula.maxStrVar] at hNlt hSlt hN hS
      refine ⟨numTerm_eval_mapVar_mapStr b renN renS ρ₁ ρ₂ σ₁ σ₂
        (fun y hy => hN y (by omega)) (fun Z hZ => hS Z (by omega)), fun m => ?_⟩
      refine formulaRel_freshen_left ψ (updateEnv renN x nextN) renS (nextN + 1) nextS
        (updateEnv ρ₁ nextN m) (updateEnv ρ₂ x m) σ₁ σ₂ ?_ ?_ ?_ ?_
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; simp [updateEnv]
        · have hlt := hNlt y (by omega); simp [updateEnv, hyx]; omega
      · intro Z hZ; exact hSlt Z (by omega)
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; simp [updateEnv]
        · have hne : renN y ≠ nextN := Nat.ne_of_lt (hNlt y (by omega))
          simp [updateEnv, hyx, hne]; exact hN y (by omega)
      · intro Z hZ; exact hS Z (by omega)
  | .exStr X t ψ, renN, renS, nextN, nextS, ρ₁, ρ₂, σ₁, σ₂, hNlt, hSlt, hN, hS |
    .allStr X t ψ, renN, renS, nextN, nextS, ρ₁, ρ₂, σ₁, σ₂, hNlt, hSlt, hN, hS => by
      dsimp only [SOFormula.maxNumVar, SOFormula.maxStrVar] at hNlt hSlt hN hS
      refine ⟨numTerm_eval_mapVar_mapStr t renN renS ρ₁ ρ₂ σ₁ σ₂
        (fun y hy => hN y (by omega)) (fun Z hZ => hS Z (by omega)), fun w => ?_⟩
      refine formulaRel_freshen_left ψ renN (updateEnv renS X nextS) nextN (nextS + 1)
        ρ₁ ρ₂ (updateEnv σ₁ nextS w) (updateEnv σ₂ X w) ?_ ?_ ?_ ?_
      · intro y hy; exact hNlt y (by omega)
      · intro Z hZ
        by_cases hZX : Z = X
        · subst hZX; simp [updateEnv]
        · have hlt := hSlt Z (by omega); simp [updateEnv, hZX]; omega
      · intro y hy; exact hN y (by omega)
      · intro Z hZ
        by_cases hZX : Z = X
        · subst hZX; simp [updateEnv]
        · have hne : renS Z ≠ nextS := Nat.ne_of_lt (hSlt Z (by omega))
          simp [updateEnv, hZX, hne]; exact hS Z (by omega)

/-- Substitution lemma for `NumTerm.eval`. -/
theorem numTerm_eval_substNum (x : Nat) (s : NumTerm) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ t : NumTerm, (t.substNum x s).eval ρ σ = t.eval (updateEnv ρ x (s.eval ρ σ)) σ
  | .var y => by
      dsimp only [NumTerm.substNum]
      by_cases hyx : y = x
      · subst hyx; simp [NumTerm.eval, NumTerm.evalLen, updateEnv]
      · simp [NumTerm.eval, NumTerm.evalLen, updateEnv, hyx]
  | .zero | .one | .len _ => rfl
  | .add a b => by
      have ha := numTerm_eval_substNum x s ρ σ a
      have hb := numTerm_eval_substNum x s ρ σ b
      dsimp only [NumTerm.eval] at ha hb
      dsimp only [NumTerm.substNum, NumTerm.eval, NumTerm.evalLen]
      rw [ha, hb]
  | .mul a b => by
      have ha := numTerm_eval_substNum x s ρ σ a
      have hb := numTerm_eval_substNum x s ρ σ b
      dsimp only [NumTerm.eval] at ha hb
      dsimp only [NumTerm.substNum, NumTerm.eval, NumTerm.evalLen]
      rw [ha, hb]

private theorem formulaRel_substNumRaw_left (x : Nat) (s : NumTerm) :
    ∀ (φ : SOFormula) (ρ : Nat → Nat) (σ : Nat → Word),
      soBoundsGe (s.maxVar + 1) (numTermMaxStrVar s + 1) φ →
      FormulaRel ρ (updateEnv ρ x (s.eval ρ σ)) σ σ (φ.substNumRaw x s) φ
  | .s0 φ, ρ, σ, _ => by simpa only [SOFormula.substNumRaw, FormulaRel] using satSigmaB0_substNum x s φ ρ σ
  | .neg φ, ρ, σ, h => formulaRel_substNumRaw_left x s φ ρ σ h
  | .and φ ψ, ρ, σ, ⟨h1, h2⟩ | .or φ ψ, ρ, σ, ⟨h1, h2⟩ | .imp φ ψ, ρ, σ, ⟨h1, h2⟩ =>
      ⟨formulaRel_substNumRaw_left x s φ ρ σ h1, formulaRel_substNumRaw_left x s ψ ρ σ h2⟩
  | .bAll y b φ, ρ, σ, ⟨hy, hφ⟩ | .bEx y b φ, ρ, σ, ⟨hy, hφ⟩ => by
      dsimp only [SOFormula.substNumRaw, FormulaRel]
      refine ⟨numTerm_eval_substNum x s ρ σ b, fun m => ?_⟩
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, SecondOrderPSpaceExpArith.updateEnv_idem]
        exact formulaRel_refl (updateEnv ρ y m) σ φ
      · simp only [hyx, ↓reduceIte]
        have hs : s.eval (updateEnv ρ y m) σ = s.eval ρ σ :=
          numTerm_eval_update_unused y m ρ σ s (numTermHasVar_of_gt s (by omega))
        rw [← SecondOrderPSpaceExpArith.updateEnv_comm ρ m (s.eval ρ σ) hyx, ← hs]
        exact formulaRel_substNumRaw_left x s φ (updateEnv ρ y m) σ hφ
  | .exStr X t φ, ρ, σ, ⟨hX, hφ⟩ | .allStr X t φ, ρ, σ, ⟨hX, hφ⟩ => by
      dsimp only [SOFormula.substNumRaw, FormulaRel]
      refine ⟨numTerm_eval_substNum x s ρ σ t, fun w => ?_⟩
      have hs : s.eval ρ (updateEnv σ X w) = s.eval ρ σ :=
        SecondOrderPSpaceExpArith.eval_updateStr_unused X w ρ σ s (numTerm_hasStrVar_of_gt s (by omega))
      rw [← hs]
      exact formulaRel_substNumRaw_left x s φ ρ (updateEnv σ X w) hφ

/-- Numeric substitution yields a `FormulaRel`-equivalent formula on the left. -/
theorem formulaRel_substNum_left (x : Nat) (s : NumTerm) (φ : SOFormula)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    FormulaRel ρ (updateEnv ρ x (s.eval ρ σ)) σ σ (φ.substNum x s) φ := by
  cases φ with
  | s0 p => exact satSigmaB0_substNum x s p ρ σ
  | neg ψ =>
      dsimp only [SOFormula.substNum]
      exact formulaRel_substNum_left x s ψ ρ σ
  | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ =>
      dsimp only [SOFormula.substNum]
      exact ⟨formulaRel_substNum_left x s ψ₁ ρ σ, formulaRel_substNum_left x s ψ₂ ρ σ⟩
  | bAll y b ψ | bEx y b ψ =>
      dsimp only [SOFormula.substNum]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, FormulaRel]
        refine ⟨numTerm_eval_substNum y s ρ σ b, fun m => ?_⟩
        simp only [SecondOrderPSpaceExpArith.updateEnv_idem]
        exact formulaRel_refl (updateEnv ρ y m) σ ψ
      · by_cases hys : y ≤ s.maxVar
        · simp only [hyx, hys, ↓reduceIte, FormulaRel]
          refine ⟨numTerm_eval_substNum x s ρ σ b, fun m => ?_⟩
          set nextN := max ψ.maxNumVar (max x (max y s.maxVar)) + 1
          set nextS := max ψ.maxStrVar (numTermMaxStrVar s) + 1
          have hsp := (soFreshen_spec ψ (updateEnv id y nextN) id (nextN + 1) nextS).2.2
          have hbg := soBoundsGe_mono (n₁ := s.maxVar + 1) (s₁ := numTermMaxStrVar s + 1)
            (by omega) (by omega) _ hsp
          have h1 := formulaRel_substNumRaw_left x s _ (updateEnv ρ nextN m) σ hbg
          have hs : s.eval (updateEnv ρ nextN m) σ = s.eval ρ σ :=
            numTerm_eval_update_unused nextN m ρ σ s (numTermHasVar_of_gt s (by dsimp only [nextN]; omega))
          rw [hs] at h1
          have h2 : FormulaRel (updateEnv (updateEnv ρ nextN m) x (s.eval ρ σ))
              (updateEnv (updateEnv ρ x (s.eval ρ σ)) y m) σ σ
              (ψ.freshen (updateEnv id y nextN) id (nextN + 1) nextS).1 ψ := by
            refine formulaRel_freshen_left ψ (updateEnv id y nextN) id (nextN + 1) nextS
              (updateEnv (updateEnv ρ nextN m) x (s.eval ρ σ))
              (updateEnv (updateEnv ρ x (s.eval ρ σ)) y m) σ σ ?_ ?_ ?_ (fun _ _ => rfl)
            · intro z hz
              have hnx : nextN ≠ x := by dsimp only [nextN]; omega
              by_cases hzy : z = y
              · subst hzy; simp [updateEnv, hnx]
              · simp [updateEnv, hzy]; dsimp only [nextN]; omega
            · intro Z hZ; dsimp only [id, nextS]; omega
            · intro z hz
              have hnx : nextN ≠ x := by dsimp only [nextN]; omega
              by_cases hzy : z = y
              · subst hzy; simp [updateEnv, Ne.symm hyx, hnx]
              · have hzn : z ≠ nextN := by dsimp only [nextN]; omega
                have hnx : nextN ≠ x := by dsimp only [nextN]; omega
                by_cases hzx : z = x
                · subst hzx; simp [updateEnv, hzy, hnx]
                · simp [updateEnv, hzy, hzn, hzx]
          exact formulaRel_trans h1 h2
        · simp only [hyx, hys, ↓reduceIte, FormulaRel]
          refine ⟨numTerm_eval_substNum x s ρ σ b, fun m => ?_⟩
          have hy' : s.maxVar < y := Nat.lt_of_not_ge hys
          have hs : s.eval (updateEnv ρ y m) σ = s.eval ρ σ :=
            numTerm_eval_update_unused y m ρ σ s (numTermHasVar_of_gt s hy')
          rw [← SecondOrderPSpaceExpArith.updateEnv_comm ρ m (s.eval ρ σ) hyx, ← hs]
          exact formulaRel_substNum_left x s ψ (updateEnv ρ y m) σ
  | exStr X t ψ | allStr X t ψ =>
      dsimp only [SOFormula.substNum]
      by_cases hXs : s.hasStrVar X = true
      · simp only [hXs, ↓reduceIte, FormulaRel]
        refine ⟨numTerm_eval_substNum x s ρ σ t, fun w => ?_⟩
        set nextN := max ψ.maxNumVar (max x s.maxVar) + 1
        set nextS := max ψ.maxStrVar (max X (numTermMaxStrVar s)) + 1
        have hsp := (soFreshen_spec ψ id (updateEnv id X nextS) nextN (nextS + 1)).2.2
        have hbg := soBoundsGe_mono (n₁ := s.maxVar + 1) (s₁ := numTermMaxStrVar s + 1)
          (by omega) (by omega) _ hsp
        have h1 := formulaRel_substNumRaw_left x s _ ρ (updateEnv σ nextS w) hbg
        have hs : s.eval ρ (updateEnv σ nextS w) = s.eval ρ σ :=
          SecondOrderPSpaceExpArith.eval_updateStr_unused nextS w ρ σ s
            (numTerm_hasStrVar_of_gt s (by dsimp only [nextS]; omega))
        rw [hs] at h1
        have h2 : FormulaRel (updateEnv ρ x (s.eval ρ σ)) (updateEnv ρ x (s.eval ρ σ))
            (updateEnv σ nextS w) (updateEnv σ X w)
            (ψ.freshen id (updateEnv id X nextS) nextN (nextS + 1)).1 ψ := by
          refine formulaRel_freshen_left ψ id (updateEnv id X nextS) nextN (nextS + 1)
            (updateEnv ρ x (s.eval ρ σ)) (updateEnv ρ x (s.eval ρ σ))
            (updateEnv σ nextS w) (updateEnv σ X w) ?_ ?_ (fun _ _ => rfl) ?_
          · intro z hz; dsimp only [id, nextN]; omega
          · intro Z hZ
            by_cases hZX : Z = X
            · subst hZX; simp [updateEnv]
            · simp [updateEnv, hZX]; dsimp only [nextS]; omega
          · intro Z hZ
            by_cases hZX : Z = X
            · subst hZX; simp [updateEnv]
            · have hZn : Z ≠ nextS := by dsimp only [nextS]; omega
              simp [updateEnv, hZX, hZn]
        exact formulaRel_trans h1 h2
      · have hXsF : s.hasStrVar X = false := Bool.eq_false_iff.mpr hXs
        simp only [hXsF, Bool.false_eq_true, ↓reduceIte, FormulaRel]
        refine ⟨numTerm_eval_substNum x s ρ σ t, fun w => ?_⟩
        have hs : s.eval ρ (updateEnv σ X w) = s.eval ρ σ :=
          SecondOrderPSpaceExpArith.eval_updateStr_unused X w ρ σ s hXsF
        rw [← hs]
        exact formulaRel_substNum_left x s ψ ρ (updateEnv σ X w)

/-- Numeric substitution yields a `FormulaRel`-equivalent formula on the right. -/
theorem formulaRel_substNum_right (x : Nat) (s : NumTerm) (φ : SOFormula)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    FormulaRel (updateEnv ρ x (s.eval ρ σ)) ρ σ σ φ (φ.substNum x s) :=
  formulaRel_symm (formulaRel_substNum_left x s φ ρ σ)

/-- String renaming preserves `FormulaRel` on the left. -/
theorem formulaRel_renameStr_left (Y Z : Nat) :
    ∀ (φ : SOFormula) (ρ : Nat → Nat) (σ : Nat → Word),
      (Z = Y ∨ φ.hasBoundStrVar Z = false) →
      FormulaRel ρ ρ σ (updateEnv σ Y (σ Z)) (φ.renameStr Y Z) φ
  | .s0 φ, ρ, σ, _ => satSigmaB0_renameStr Y Z σ φ ρ
  | .neg φ, ρ, σ, h => formulaRel_renameStr_left Y Z φ ρ σ h
  | .and φ ψ, ρ, σ, h | .or φ ψ, ρ, σ, h | .imp φ ψ, ρ, σ, h => by
      have h1 : Z = Y ∨ φ.hasBoundStrVar Z = false := h.imp id (fun hh => by
        simp only [SOFormula.hasBoundStrVar, Bool.or_eq_false_iff] at hh; exact hh.1)
      have h2 : Z = Y ∨ ψ.hasBoundStrVar Z = false := h.imp id (fun hh => by
        simp only [SOFormula.hasBoundStrVar, Bool.or_eq_false_iff] at hh; exact hh.2)
      exact ⟨formulaRel_renameStr_left Y Z φ ρ σ h1, formulaRel_renameStr_left Y Z ψ ρ σ h2⟩
  | .bAll x b φ, ρ, σ, h | .bEx x b φ, ρ, σ, h =>
      ⟨numTerm_eval_renameStr Y Z ρ σ b, fun m => formulaRel_renameStr_left Y Z φ (updateEnv ρ x m) σ h⟩
  | .exStr W t φ, ρ, σ, h | .allStr W t φ, ρ, σ, h => by
      dsimp only [SOFormula.renameStr, FormulaRel]
      refine ⟨numTerm_eval_renameStr Y Z ρ σ t, fun w => ?_⟩
      by_cases hWY : W = Y
      · subst hWY
        simp only [↓reduceIte, SecondOrderPSpaceExpArith.updateEnv_idem]
        exact formulaRel_refl ρ (updateEnv σ W w) φ
      · simp only [hWY, ↓reduceIte]
        have hZW : Z ≠ W := by
          rcases h with rfl | hb
          · exact Ne.symm hWY
          · simp only [SOFormula.hasBoundStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hb
            exact Ne.symm hb.1
        have hφ : Z = Y ∨ φ.hasBoundStrVar Z = false := h.imp id (fun hh => by
          simp only [SOFormula.hasBoundStrVar, Bool.or_eq_false_iff] at hh; exact hh.2)
        have heq : updateEnv σ W w Z = σ Z := updateEnv_ne σ w hZW
        rw [← SecondOrderPSpaceExpArith.updateEnv_comm σ w (σ Z) hWY, ← heq]
        exact formulaRel_renameStr_left Y Z φ ρ (updateEnv σ W w) hφ

private theorem formulaRel_substStrRaw_left (Y : Nat) (F : SigmaB0StrDef) :
    ∀ (φ : SOFormula) (ρ : Nat → Nat) (σ : Nat → Word),
      soBoundsGe (F.maxVar + 1) (max Y (strDefMaxStrVar F) + 1) φ →
      FormulaRel ρ ρ σ (updateEnv σ Y (F.eval ρ σ)) (φ.substStrRaw Y F) φ
  | .s0 φ, ρ, σ, _ => satSigmaB0_substStr Y F φ ρ σ
  | .neg φ, ρ, σ, h => formulaRel_substStrRaw_left Y F φ ρ σ h
  | .and φ ψ, ρ, σ, ⟨h1, h2⟩ | .or φ ψ, ρ, σ, ⟨h1, h2⟩ | .imp φ ψ, ρ, σ, ⟨h1, h2⟩ =>
      ⟨formulaRel_substStrRaw_left Y F φ ρ σ h1, formulaRel_substStrRaw_left Y F ψ ρ σ h2⟩
  | .bAll x b φ, ρ, σ, ⟨hx, hφ⟩ | .bEx x b φ, ρ, σ, ⟨hx, hφ⟩ => by
      dsimp only [SOFormula.substStrRaw, FormulaRel]
      have hlen : (b.substStrLen Y F.lenTerm).eval ρ σ = b.eval ρ (updateEnv σ Y (F.eval ρ σ)) := by
        dsimp only [NumTerm.eval]
        rw [SecondOrderPSpaceExpArith.lens_update, SigmaB0StrDef.eval_length]
        induction b with
        | var _ | zero | one => rfl
        | len Z =>
            dsimp only [NumTerm.substStrLen, NumTerm.evalLen, updateEnv]
            by_cases h : Z = Y <;> simp [h, NumTerm.eval, NumTerm.evalLen]
        | add a c iha ihc => dsimp only [NumTerm.substStrLen, NumTerm.evalLen]; rw [iha, ihc]
        | mul a c iha ihc => dsimp only [NumTerm.substStrLen, NumTerm.evalLen]; rw [iha, ihc]
      refine ⟨hlen, fun m => ?_⟩
      have hF : F.eval (updateEnv ρ x m) σ = F.eval ρ σ :=
        strDef_eval_congr_envs F (updateEnv ρ x m) ρ σ σ
          (fun y hy => updateEnv_ne _ _ (by omega)) (fun _ _ => rfl)
      rw [← hF]
      exact formulaRel_substStrRaw_left Y F φ (updateEnv ρ x m) σ hφ
  | .exStr W t φ, ρ, σ, ⟨hW, hφ⟩ | .allStr W t φ, ρ, σ, ⟨hW, hφ⟩ => by
      dsimp only [SOFormula.substStrRaw, FormulaRel]
      have hlen : (t.substStrLen Y F.lenTerm).eval ρ σ = t.eval ρ (updateEnv σ Y (F.eval ρ σ)) := by
        dsimp only [NumTerm.eval]
        rw [SecondOrderPSpaceExpArith.lens_update, SigmaB0StrDef.eval_length]
        induction t with
        | var _ | zero | one => rfl
        | len Z =>
            dsimp only [NumTerm.substStrLen, NumTerm.evalLen, updateEnv]
            by_cases h : Z = Y <;> simp [h, NumTerm.eval, NumTerm.evalLen]
        | add a c iha ihc => dsimp only [NumTerm.substStrLen, NumTerm.evalLen]; rw [iha, ihc]
        | mul a c iha ihc => dsimp only [NumTerm.substStrLen, NumTerm.evalLen]; rw [iha, ihc]
      have hWY : W ≠ Y := by omega
      simp only [hWY, ↓reduceIte]
      refine ⟨hlen, fun w => ?_⟩
      have hF : F.eval ρ (updateEnv σ W w) = F.eval ρ σ :=
        strDef_eval_congr_envs F ρ ρ (updateEnv σ W w) σ
          (fun _ _ => rfl) (fun Z hZ => updateEnv_ne _ _ (by omega))
      rw [← hF, ← SecondOrderPSpaceExpArith.updateEnv_comm σ w (F.eval ρ (updateEnv σ W w)) hWY]
      exact formulaRel_substStrRaw_left Y F φ ρ (updateEnv σ W w) hφ

/-- String comprehension substitution preserves `FormulaRel` on the left. -/
theorem formulaRel_substStr_left (Y : Nat) (F : SigmaB0StrDef) (φ : SOFormula)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    FormulaRel ρ ρ σ (updateEnv σ Y (F.eval ρ σ)) (φ.substStr Y F) φ := by
  cases φ with
  | s0 p => exact satSigmaB0_substStr Y F p ρ σ
  | neg ψ | and _ _ | or _ _ | imp _ _ | bAll _ _ _ | bEx _ _ _ | exStr _ _ _ | allStr _ _ _ =>
      dsimp only [SOFormula.substStr]
      set φ₀ : SOFormula := _
      set nextN := max φ₀.maxNumVar F.maxVar + 1
      set nextS := max φ₀.maxStrVar (max Y (strDefMaxStrVar F)) + 1
      have hsp := (soFreshen_spec φ₀ id id nextN nextS).2.2
      have hbg := soBoundsGe_mono (n₁ := F.maxVar + 1) (s₁ := max Y (strDefMaxStrVar F) + 1)
        (by omega) (by omega) _ hsp
      have h1 := formulaRel_substStrRaw_left Y F _ ρ σ hbg
      have h2 : FormulaRel ρ ρ (updateEnv σ Y (F.eval ρ σ)) (updateEnv σ Y (F.eval ρ σ))
          (φ₀.freshen id id nextN nextS).1 φ₀ :=
        formulaRel_freshen_left φ₀ id id nextN nextS ρ ρ
          (updateEnv σ Y (F.eval ρ σ)) (updateEnv σ Y (F.eval ρ σ))
          (fun y hy => by dsimp only [id, nextN]; omega)
          (fun Z hZ => by dsimp only [id, nextS]; omega)
          (fun _ _ => rfl) (fun _ _ => rfl)
      exact formulaRel_trans h1 h2

/-- Semantics of `.bAll v b (sub.renameVar0 z v)` under fresh `v`. -/
theorem evalSymBool0_bAll_renameVar0 (z v : Nat) (b : NumTerm) (sub : SymBool0)
    (_hzv : z < v) (hsub : sub.maxVar < v) (ρ : Nat → Nat) (σ : Nat → Word) :
    evalSymBool0 ρ σ (.bAll v b (sub.renameVar0 z v)) = true ↔
      ∀ m < b.eval ρ σ, evalSymBool0 (updateEnv ρ z m) σ sub = true := by
  dsimp only [evalSymBool0]
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h m hm
    have hm' := h m hm
    rw [evalSymBool0_renameVar0 sub z v hsub (updateEnv ρ v m) σ] at hm'
    simp only [updateEnv_same] at hm'
    rw [evalSymBool0_congr_envs sub (updateEnv (updateEnv ρ v m) z m) (updateEnv ρ z m) σ σ
      (fun y hy => by
        have hyv : y ≠ v := Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hsub)
        by_cases hyz : y = z <;> simp [updateEnv, hyz, hyv])
      (fun _ _ => rfl)] at hm'
    exact hm'
  · intro h m hm
    rw [evalSymBool0_renameVar0 sub z v hsub (updateEnv ρ v m) σ]
    simp only [updateEnv_same]
    rw [evalSymBool0_congr_envs sub (updateEnv (updateEnv ρ v m) z m) (updateEnv ρ z m) σ σ
      (fun y hy => by
        have hyv : y ≠ v := Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hsub)
        by_cases hyz : y = z <;> simp [updateEnv, hyz, hyv])
      (fun _ _ => rfl)]
    exact h m hm

mutual
/-- Check whether string variable `W` occurs free inside `SymNum0`. -/
def SymNum0.hasFreeStrVar (W : Nat) : SymNum0 → Bool
  | .term t => t.hasStrVar W
  | .ite c a b => c.hasFreeStrVar W || a.hasFreeStrVar W || b.hasFreeStrVar W
  | .letNum _ n body => n.hasFreeStrVar W || body.hasFreeStrVar W
  | .letMin _ t cond body => t.hasStrVar W || cond.hasFreeStrVar W || body.hasFreeStrVar W
  | .letStr Z g body => g.hasFreeStrVar W || (if Z = W then false else body.hasFreeStrVar W)

/-- Check whether string variable `W` occurs free inside `SymStr0`. -/
def SymStr0.hasFreeStrVar (W : Nat) : SymStr0 → Bool
  | .ofDef F => F.lenTerm.hasStrVar W || F.bitForm.hasStrVar W
  | .ite c a b => c.hasFreeStrVar W || a.hasFreeStrVar W || b.hasFreeStrVar W
  | .letNum _ n body => n.hasFreeStrVar W || body.hasFreeStrVar W
  | .letMin _ t cond body => t.hasStrVar W || cond.hasFreeStrVar W || body.hasFreeStrVar W
  | .letStr Z g body => g.hasFreeStrVar W || (if Z = W then false else body.hasFreeStrVar W)

/-- Check whether string variable `W` occurs free inside `SymBool0`. -/
def SymBool0.hasFreeStrVar (W : Nat) : SymBool0 → Bool
  | .form φ => φ.hasStrVar W
  | .not a => a.hasFreeStrVar W
  | .and a b | .or a b => a.hasFreeStrVar W || b.hasFreeStrVar W
  | .bAll _ b body | .bEx _ b body => b.hasStrVar W || body.hasFreeStrVar W
  | .ltNum a b => a.hasFreeStrVar W || b.hasFreeStrVar W
  | .lenEq g t => g.hasFreeStrVar W || t.hasStrVar W
  | .letNum _ n body => n.hasFreeStrVar W || body.hasFreeStrVar W
  | .letMin _ t cond body => t.hasStrVar W || cond.hasFreeStrVar W || body.hasFreeStrVar W
  | .letStr Z g body => g.hasFreeStrVar W || (if Z = W then false else body.hasFreeStrVar W)
end

/-- Check whether string variable `W` occurs free inside `HVal0`. -/
def HVal0.hasFreeStrVar (W : Nat) : HVal0 → Bool
  | .unit => false
  | .pair a b => a.hasFreeStrVar W || b.hasFreeStrVar W
  | .num n r => n.hasFreeStrVar W || r.hasFreeStrVar W
  | .str s r => s.hasFreeStrVar W || r.hasFreeStrVar W
  | .ite c a b => c.hasFreeStrVar W || a.hasFreeStrVar W || b.hasFreeStrVar W
  | .letNum _ n body => n.hasFreeStrVar W || body.hasFreeStrVar W
  | .letMin _ t cond body => t.hasStrVar W || cond.hasFreeStrVar W || body.hasFreeStrVar W
  | .letStr Z g body => g.hasFreeStrVar W || (if Z = W then false else body.hasFreeStrVar W)
  | .lamBAll _ body => body.hasFreeStrVar W

private theorem numTerm_eval_congr_str_free (t : NumTerm) (ρ : Nat → Nat) (σ₁ σ₂ : Nat → Word)
    (hσ : ∀ W, t.hasStrVar W = true → σ₁ W = σ₂ W) :
    t.eval ρ σ₁ = t.eval ρ σ₂ := by
  induction t with
  | var _ | zero | one => rfl
  | len W =>
      dsimp only [NumTerm.eval, NumTerm.evalLen]
      rw [hσ W (by simp [NumTerm.hasStrVar])]
  | add a b iha ihb | mul a b iha ihb =>
      dsimp only [NumTerm.eval] at iha ihb
      dsimp only [NumTerm.eval, NumTerm.evalLen]
      rw [iha (fun W hW => hσ W (by simp [NumTerm.hasStrVar, hW])),
        ihb (fun W hW => hσ W (by simp [NumTerm.hasStrVar, hW]))]

private theorem satSigmaB0_congr_str_free :
    ∀ (φ : SigmaB0Form) (ρ : Nat → Nat) (σ₁ σ₂ : Nat → Word),
      (∀ W, φ.hasStrVar W = true → σ₁ W = σ₂ W) →
      satSigmaB0 ρ σ₁ φ = satSigmaB0 ρ σ₂ φ
  | .eq a b, ρ, σ₁, σ₂, hσ | .le a b, ρ, σ₁, σ₂, hσ | .lt a b, ρ, σ₁, σ₂, hσ => by
      dsimp only [satSigmaB0]
      rw [numTerm_eval_congr_str_free a ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SigmaB0Form.hasStrVar, hW])),
        numTerm_eval_congr_str_free b ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SigmaB0Form.hasStrVar, hW]))]
  | .mem t W, ρ, σ₁, σ₂, hσ => by
      dsimp only [satSigmaB0]
      rw [numTerm_eval_congr_str_free t ρ σ₁ σ₂ (fun Z hZ => hσ Z (by simp [SigmaB0Form.hasStrVar, hZ])),
        hσ W (by simp [SigmaB0Form.hasStrVar])]
  | .const _, _, _, _, _ => rfl
  | .neg φ, ρ, σ₁, σ₂, hσ => congrArg (!·) (satSigmaB0_congr_str_free φ ρ σ₁ σ₂ hσ)
  | .and φ ψ, ρ, σ₁, σ₂, hσ => by
      dsimp only [satSigmaB0]
      rw [satSigmaB0_congr_str_free φ ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SigmaB0Form.hasStrVar, hW])),
        satSigmaB0_congr_str_free ψ ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SigmaB0Form.hasStrVar, hW]))]
  | .or φ ψ, ρ, σ₁, σ₂, hσ => by
      dsimp only [satSigmaB0]
      rw [satSigmaB0_congr_str_free φ ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SigmaB0Form.hasStrVar, hW])),
        satSigmaB0_congr_str_free ψ ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SigmaB0Form.hasStrVar, hW]))]
  | .bAll x b φ, ρ, σ₁, σ₂, hσ | .bEx x b φ, ρ, σ₁, σ₂, hσ => by
      dsimp only [satSigmaB0]
      rw [numTerm_eval_congr_str_free b ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SigmaB0Form.hasStrVar, hW]))]
      congr 1; funext m
      exact satSigmaB0_congr_str_free φ (updateEnv ρ x m) σ₁ σ₂
        (fun W hW => hσ W (by simp [SigmaB0Form.hasStrVar, hW]))

private theorem strDef_eval_congr_str_free (F : SigmaB0StrDef) (ρ : Nat → Nat) (σ₁ σ₂ : Nat → Word)
    (hσ : ∀ W, (F.lenTerm.hasStrVar W || F.bitForm.hasStrVar W) = true → σ₁ W = σ₂ W) :
    F.eval ρ σ₁ = F.eval ρ σ₂ := by
  have hlen : F.lenTerm.eval ρ σ₁ = F.lenTerm.eval ρ σ₂ :=
    numTerm_eval_congr_str_free F.lenTerm ρ σ₁ σ₂ (fun W hW => hσ W (by simp [hW]))
  apply List.ext_getElem
  · rw [SigmaB0StrDef.eval_length, SigmaB0StrDef.eval_length, hlen]
  · intro i hi1 hi2
    have hlk (w : Word) (hj : i < w.length) : w[i] = OracleCircuit.lookup w i := by
      simp [OracleCircuit.lookup, hj]
    rw [hlk _ hi1, hlk _ hi2, SigmaB0StrDef.eval_lookup, SigmaB0StrDef.eval_lookup]
    rw [SigmaB0StrDef.eval_length] at hi1 hi2
    simp only [hi1, hi2, decide_true, Bool.true_and]

    refine congrArg (true && ·) ?_
    exact satSigmaB0_congr_str_free F.bitForm (updateEnv ρ F.bitVar i) σ₁ σ₂
      (fun W hW => hσ W (by simp [hW]))

mutual
/-- `evalSymNum0` depends only on free string variables of `e`. -/
theorem evalSymNum0_congr_free :
    ∀ (e : SymNum0) (ρ : Nat → Nat) (σ₁ σ₂ : Nat → Word),
      (∀ W, e.hasFreeStrVar W = true → σ₁ W = σ₂ W) →
      evalSymNum0 ρ σ₁ e = evalSymNum0 ρ σ₂ e
  | .term t, ρ, σ₁, σ₂, hσ => numTerm_eval_congr_str_free t ρ σ₁ σ₂ hσ
  | .ite c a b, ρ, σ₁, σ₂, hσ => by
      dsimp only [evalSymNum0]
      rw [evalSymBool0_congr_free c ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SymNum0.hasFreeStrVar, hW])),
        evalSymNum0_congr_free a ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SymNum0.hasFreeStrVar, hW])),
        evalSymNum0_congr_free b ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SymNum0.hasFreeStrVar, hW]))]
  | .letNum x n body, ρ, σ₁, σ₂, hσ => by
      dsimp only [evalSymNum0]
      rw [evalSymNum0_congr_free n ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SymNum0.hasFreeStrVar, hW]))]
      exact evalSymNum0_congr_free body (updateEnv ρ x _) σ₁ σ₂
        (fun W hW => hσ W (by simp [SymNum0.hasFreeStrVar, hW]))
  | .letMin x t cond body, ρ, σ₁, σ₂, hσ => by
      dsimp only [evalSymNum0]
      rw [numTerm_eval_congr_str_free t ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SymNum0.hasFreeStrVar, hW]))]
      have hc : (fun u => evalSymBool0 (updateEnv ρ x u) σ₁ cond) =
          (fun u => evalSymBool0 (updateEnv ρ x u) σ₂ cond) := by
        funext u
        exact evalSymBool0_congr_free cond (updateEnv ρ x u) σ₁ σ₂
          (fun W hW => hσ W (by simp [SymNum0.hasFreeStrVar, hW]))
      rw [hc]
      exact evalSymNum0_congr_free body (updateEnv ρ x _) σ₁ σ₂
        (fun W hW => hσ W (by simp [SymNum0.hasFreeStrVar, hW]))
  | .letStr Z g body, ρ, σ₁, σ₂, hσ => by
      dsimp only [evalSymNum0]
      rw [evalSymStr0_congr_free g ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SymNum0.hasFreeStrVar, hW]))]
      exact evalSymNum0_congr_free body ρ (updateEnv σ₁ Z _) (updateEnv σ₂ Z _)
        (fun W hW => by
          by_cases hWZ : W = Z
          · subst hWZ; simp [updateEnv]
          · simp only [updateEnv, hWZ, ↓reduceIte]
            exact hσ W (by simp [SymNum0.hasFreeStrVar, Ne.symm hWZ, hW]))

/-- `evalSymStr0` depends only on free string variables of `e`. -/
theorem evalSymStr0_congr_free :
    ∀ (e : SymStr0) (ρ : Nat → Nat) (σ₁ σ₂ : Nat → Word),
      (∀ W, e.hasFreeStrVar W = true → σ₁ W = σ₂ W) →
      evalSymStr0 ρ σ₁ e = evalSymStr0 ρ σ₂ e
  | .ofDef F, ρ, σ₁, σ₂, hσ => strDef_eval_congr_str_free F ρ σ₁ σ₂ hσ
  | .ite c a b, ρ, σ₁, σ₂, hσ => by
      dsimp only [evalSymStr0]
      rw [evalSymBool0_congr_free c ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SymStr0.hasFreeStrVar, hW])),
        evalSymStr0_congr_free a ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SymStr0.hasFreeStrVar, hW])),
        evalSymStr0_congr_free b ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SymStr0.hasFreeStrVar, hW]))]
  | .letNum x n body, ρ, σ₁, σ₂, hσ => by
      dsimp only [evalSymStr0]
      rw [evalSymNum0_congr_free n ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SymStr0.hasFreeStrVar, hW]))]
      exact evalSymStr0_congr_free body (updateEnv ρ x _) σ₁ σ₂
        (fun W hW => hσ W (by simp [SymStr0.hasFreeStrVar, hW]))
  | .letMin x t cond body, ρ, σ₁, σ₂, hσ => by
      dsimp only [evalSymStr0]
      rw [numTerm_eval_congr_str_free t ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SymStr0.hasFreeStrVar, hW]))]
      have hc : (fun u => evalSymBool0 (updateEnv ρ x u) σ₁ cond) =
          (fun u => evalSymBool0 (updateEnv ρ x u) σ₂ cond) := by
        funext u
        exact evalSymBool0_congr_free cond (updateEnv ρ x u) σ₁ σ₂
          (fun W hW => hσ W (by simp [SymStr0.hasFreeStrVar, hW]))
      rw [hc]
      exact evalSymStr0_congr_free body (updateEnv ρ x _) σ₁ σ₂
        (fun W hW => hσ W (by simp [SymStr0.hasFreeStrVar, hW]))
  | .letStr Z g body, ρ, σ₁, σ₂, hσ => by
      dsimp only [evalSymStr0]
      rw [evalSymStr0_congr_free g ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SymStr0.hasFreeStrVar, hW]))]
      exact evalSymStr0_congr_free body ρ (updateEnv σ₁ Z _) (updateEnv σ₂ Z _)
        (fun W hW => by
          by_cases hWZ : W = Z
          · subst hWZ; simp [updateEnv]
          · simp only [updateEnv, hWZ, ↓reduceIte]
            exact hσ W (by simp [SymStr0.hasFreeStrVar, Ne.symm hWZ, hW]))

/-- `evalSymBool0` depends only on free string variables of `e`. -/
theorem evalSymBool0_congr_free :
    ∀ (e : SymBool0) (ρ : Nat → Nat) (σ₁ σ₂ : Nat → Word),
      (∀ W, e.hasFreeStrVar W = true → σ₁ W = σ₂ W) →
      evalSymBool0 ρ σ₁ e = evalSymBool0 ρ σ₂ e
  | .form φ, ρ, σ₁, σ₂, hσ => satSigmaB0_congr_str_free φ ρ σ₁ σ₂ hσ
  | .not a, ρ, σ₁, σ₂, hσ => congrArg (!·) (evalSymBool0_congr_free a ρ σ₁ σ₂ hσ)
  | .and a b, ρ, σ₁, σ₂, hσ => by
      dsimp only [evalSymBool0]
      rw [evalSymBool0_congr_free a ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SymBool0.hasFreeStrVar, hW])),
        evalSymBool0_congr_free b ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SymBool0.hasFreeStrVar, hW]))]
  | .or a b, ρ, σ₁, σ₂, hσ => by
      dsimp only [evalSymBool0]
      rw [evalSymBool0_congr_free a ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SymBool0.hasFreeStrVar, hW])),
        evalSymBool0_congr_free b ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SymBool0.hasFreeStrVar, hW]))]
  | .bAll x b body, ρ, σ₁, σ₂, hσ | .bEx x b body, ρ, σ₁, σ₂, hσ => by
      dsimp only [evalSymBool0]
      rw [numTerm_eval_congr_str_free b ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SymBool0.hasFreeStrVar, hW]))]
      congr 1; funext m
      exact evalSymBool0_congr_free body (updateEnv ρ x m) σ₁ σ₂
        (fun W hW => hσ W (by simp [SymBool0.hasFreeStrVar, hW]))
  | .ltNum a b, ρ, σ₁, σ₂, hσ => by
      dsimp only [evalSymBool0]
      rw [evalSymNum0_congr_free a ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SymBool0.hasFreeStrVar, hW])),
        evalSymNum0_congr_free b ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SymBool0.hasFreeStrVar, hW]))]
  | .lenEq g t, ρ, σ₁, σ₂, hσ => by
      dsimp only [evalSymBool0]
      rw [evalSymStr0_congr_free g ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SymBool0.hasFreeStrVar, hW])),
        numTerm_eval_congr_str_free t ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SymBool0.hasFreeStrVar, hW]))]
  | .letNum x n body, ρ, σ₁, σ₂, hσ => by
      dsimp only [evalSymBool0]
      rw [evalSymNum0_congr_free n ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SymBool0.hasFreeStrVar, hW]))]
      exact evalSymBool0_congr_free body (updateEnv ρ x _) σ₁ σ₂
        (fun W hW => hσ W (by simp [SymBool0.hasFreeStrVar, hW]))
  | .letMin x t cond body, ρ, σ₁, σ₂, hσ => by
      dsimp only [evalSymBool0]
      rw [numTerm_eval_congr_str_free t ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SymBool0.hasFreeStrVar, hW]))]
      have hc : (fun u => evalSymBool0 (updateEnv ρ x u) σ₁ cond) =
          (fun u => evalSymBool0 (updateEnv ρ x u) σ₂ cond) := by
        funext u
        exact evalSymBool0_congr_free cond (updateEnv ρ x u) σ₁ σ₂
          (fun W hW => hσ W (by simp [SymBool0.hasFreeStrVar, hW]))
      rw [hc]
      exact evalSymBool0_congr_free body (updateEnv ρ x _) σ₁ σ₂
        (fun W hW => hσ W (by simp [SymBool0.hasFreeStrVar, hW]))
  | .letStr Z g body, ρ, σ₁, σ₂, hσ => by
      dsimp only [evalSymBool0]
      rw [evalSymStr0_congr_free g ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SymBool0.hasFreeStrVar, hW]))]
      exact evalSymBool0_congr_free body ρ (updateEnv σ₁ Z _) (updateEnv σ₂ Z _)
        (fun W hW => by
          by_cases hWZ : W = Z
          · subst hWZ; simp [updateEnv]
          · simp only [updateEnv, hWZ, ↓reduceIte]
            exact hσ W (by simp [SymBool0.hasFreeStrVar, Ne.symm hWZ, hW]))
end

mutual
/-- Total string-variable renaming `renS` (avoiding `letStr` capture via `updateEnv renS Z Z`)
inside `SymNum0`. -/
def SymNum0.mapStr0 (renS : Nat → Nat) : SymNum0 → SymNum0
  | .term t => .term (numTermMapStr renS t)
  | .ite c a b => .ite (c.mapStr0 renS) (a.mapStr0 renS) (b.mapStr0 renS)
  | .letNum x n body => .letNum x (n.mapStr0 renS) (body.mapStr0 renS)
  | .letMin x t cond body => .letMin x (numTermMapStr renS t) (cond.mapStr0 renS) (body.mapStr0 renS)
  | .letStr Z g body => .letStr Z (g.mapStr0 renS) (body.mapStr0 (updateEnv renS Z Z))

/-- Total string-variable renaming `renS` inside `SymStr0`. -/
def SymStr0.mapStr0 (renS : Nat → Nat) : SymStr0 → SymStr0
  | .ofDef F =>
      .ofDef { lenTerm := numTermMapStr renS F.lenTerm,
               bitVar := F.bitVar,
               bitForm := sigmaB0MapStr renS F.bitForm }
  | .ite c a b => .ite (c.mapStr0 renS) (a.mapStr0 renS) (b.mapStr0 renS)
  | .letNum x n body => .letNum x (n.mapStr0 renS) (body.mapStr0 renS)
  | .letMin x t cond body => .letMin x (numTermMapStr renS t) (cond.mapStr0 renS) (body.mapStr0 renS)
  | .letStr Z g body => .letStr Z (g.mapStr0 renS) (body.mapStr0 (updateEnv renS Z Z))

/-- Total string-variable renaming `renS` inside `SymBool0`. -/
def SymBool0.mapStr0 (renS : Nat → Nat) : SymBool0 → SymBool0
  | .form φ => .form (sigmaB0MapStr renS φ)
  | .not a => .not (a.mapStr0 renS)
  | .and a b => .and (a.mapStr0 renS) (b.mapStr0 renS)
  | .or a b => .or (a.mapStr0 renS) (b.mapStr0 renS)
  | .bAll x b body => .bAll x (numTermMapStr renS b) (body.mapStr0 renS)
  | .bEx x b body => .bEx x (numTermMapStr renS b) (body.mapStr0 renS)
  | .ltNum a b => .ltNum (a.mapStr0 renS) (b.mapStr0 renS)
  | .lenEq g t => .lenEq (g.mapStr0 renS) (numTermMapStr renS t)
  | .letNum x n body => .letNum x (n.mapStr0 renS) (body.mapStr0 renS)
  | .letMin x t cond body => .letMin x (numTermMapStr renS t) (cond.mapStr0 renS) (body.mapStr0 renS)
  | .letStr Z g body => .letStr Z (g.mapStr0 renS) (body.mapStr0 (updateEnv renS Z Z))
end

mutual
/-- `SymNum0.mapStr0` preserves `maxVar`. -/
theorem symNum0_mapStr0_maxVar (renS : Nat → Nat) :
    ∀ e : SymNum0, (e.mapStr0 renS).maxVar = e.maxVar
  | .term t => numTermMapStr_maxVar renS t
  | .ite c a b => by
      dsimp only [SymNum0.mapStr0, SymNum0.maxVar]
      rw [symBool0_mapStr0_maxVar renS c, symNum0_mapStr0_maxVar renS a, symNum0_mapStr0_maxVar renS b]
  | .letNum _ n body => by
      dsimp only [SymNum0.mapStr0, SymNum0.maxVar]
      rw [symNum0_mapStr0_maxVar renS n, symNum0_mapStr0_maxVar renS body]
  | .letMin _ t cond body => by
      dsimp only [SymNum0.mapStr0, SymNum0.maxVar]
      rw [numTermMapStr_maxVar renS t, symBool0_mapStr0_maxVar renS cond, symNum0_mapStr0_maxVar renS body]
  | .letStr Z g body => by
      dsimp only [SymNum0.mapStr0, SymNum0.maxVar]
      rw [symStr0_mapStr0_maxVar renS g, symNum0_mapStr0_maxVar (updateEnv renS Z Z) body]

/-- `SymStr0.mapStr0` preserves `maxVar`. -/
theorem symStr0_mapStr0_maxVar (renS : Nat → Nat) :
    ∀ e : SymStr0, (e.mapStr0 renS).maxVar = e.maxVar
  | .ofDef F => by
      dsimp only [SymStr0.mapStr0, SymStr0.maxVar, SigmaB0StrDef.maxVar]
      rw [numTermMapStr_maxVar renS F.lenTerm, sigmaB0MapStr_maxVar renS F.bitForm]
  | .ite c a b => by
      dsimp only [SymStr0.mapStr0, SymStr0.maxVar]
      rw [symBool0_mapStr0_maxVar renS c, symStr0_mapStr0_maxVar renS a, symStr0_mapStr0_maxVar renS b]
  | .letNum _ n body => by
      dsimp only [SymStr0.mapStr0, SymStr0.maxVar]
      rw [symNum0_mapStr0_maxVar renS n, symStr0_mapStr0_maxVar renS body]
  | .letMin _ t cond body => by
      dsimp only [SymStr0.mapStr0, SymStr0.maxVar]
      rw [numTermMapStr_maxVar renS t, symBool0_mapStr0_maxVar renS cond, symStr0_mapStr0_maxVar renS body]
  | .letStr Z g body => by
      dsimp only [SymStr0.mapStr0, SymStr0.maxVar]
      rw [symStr0_mapStr0_maxVar renS g, symStr0_mapStr0_maxVar (updateEnv renS Z Z) body]

/-- `SymBool0.mapStr0` preserves `maxVar`. -/
theorem symBool0_mapStr0_maxVar (renS : Nat → Nat) :
    ∀ e : SymBool0, (e.mapStr0 renS).maxVar = e.maxVar
  | .form φ => sigmaB0MapStr_maxVar renS φ
  | .not a => symBool0_mapStr0_maxVar renS a
  | .and a b | .or a b => by
      dsimp only [SymBool0.mapStr0, SymBool0.maxVar]
      rw [symBool0_mapStr0_maxVar renS a, symBool0_mapStr0_maxVar renS b]
  | .bAll _ b body | .bEx _ b body => by
      dsimp only [SymBool0.mapStr0, SymBool0.maxVar]
      rw [numTermMapStr_maxVar renS b, symBool0_mapStr0_maxVar renS body]
  | .ltNum a b => by
      dsimp only [SymBool0.mapStr0, SymBool0.maxVar]
      rw [symNum0_mapStr0_maxVar renS a, symNum0_mapStr0_maxVar renS b]
  | .lenEq g t => by
      dsimp only [SymBool0.mapStr0, SymBool0.maxVar]
      rw [symStr0_mapStr0_maxVar renS g, numTermMapStr_maxVar renS t]
  | .letNum _ n body => by
      dsimp only [SymBool0.mapStr0, SymBool0.maxVar]
      rw [symNum0_mapStr0_maxVar renS n, symBool0_mapStr0_maxVar renS body]
  | .letMin _ t cond body => by
      dsimp only [SymBool0.mapStr0, SymBool0.maxVar]
      rw [numTermMapStr_maxVar renS t, symBool0_mapStr0_maxVar renS cond, symBool0_mapStr0_maxVar renS body]
  | .letStr Z g body => by
      dsimp only [SymBool0.mapStr0, SymBool0.maxVar]
      rw [symStr0_mapStr0_maxVar renS g, symBool0_mapStr0_maxVar (updateEnv renS Z Z) body]
end

mutual
/-- Require every `letStr Z g body` binder inside `SymNum0` not to reappear as a nested binder in `body`. -/
def SymNum0.distinctLetStr : SymNum0 → Bool
  | .term _ => true
  | .ite c a b => c.distinctLetStr && a.distinctLetStr && b.distinctLetStr
  | .letNum _ n body => n.distinctLetStr && body.distinctLetStr
  | .letMin _ _ cond body => cond.distinctLetStr && body.distinctLetStr
  | .letStr Z g body => !body.hasLetStrBinder Z && g.distinctLetStr && body.distinctLetStr

/-- Require every `letStr Z g body` binder inside `SymStr0` not to reappear as a nested binder in `body`. -/
def SymStr0.distinctLetStr : SymStr0 → Bool
  | .ofDef _ => true
  | .ite c a b => c.distinctLetStr && a.distinctLetStr && b.distinctLetStr
  | .letNum _ n body => n.distinctLetStr && body.distinctLetStr
  | .letMin _ _ cond body => cond.distinctLetStr && body.distinctLetStr
  | .letStr Z g body => !body.hasLetStrBinder Z && g.distinctLetStr && body.distinctLetStr

/-- Require every `letStr Z g body` binder inside `SymBool0` not to reappear as a nested binder in `body`. -/
def SymBool0.distinctLetStr : SymBool0 → Bool
  | .form _ => true
  | .not a => a.distinctLetStr
  | .and a b | .or a b => a.distinctLetStr && b.distinctLetStr
  | .bAll _ _ body | .bEx _ _ body => body.distinctLetStr
  | .ltNum a b => a.distinctLetStr && b.distinctLetStr
  | .lenEq g _ => g.distinctLetStr
  | .letNum _ n body => n.distinctLetStr && body.distinctLetStr
  | .letMin _ _ cond body => cond.distinctLetStr && body.distinctLetStr
  | .letStr Z g body => !body.hasLetStrBinder Z && g.distinctLetStr && body.distinctLetStr
end

/-- Mapping free string variables preserves `NumTerm.eval`. -/
theorem numTerm_eval_mapStr_free (t : NumTerm) (renS : Nat → Nat)
    (ρ : Nat → Nat) (σ₁ σ₂ : Nat → Word)
    (hσ : ∀ W, t.hasStrVar W = true → σ₁ W = σ₂ (renS W)) :
    (numTermMapStr renS t).eval ρ σ₂ = t.eval ρ σ₁ := by
  induction t with
  | var _ | zero | one => rfl
  | len W =>
      dsimp only [numTermMapStr, NumTerm.eval, NumTerm.evalLen]
      rw [hσ W (by simp [NumTerm.hasStrVar])]
  | add a b iha ihb | mul a b iha ihb =>
      dsimp only [NumTerm.eval] at iha ihb
      dsimp only [numTermMapStr, NumTerm.eval, NumTerm.evalLen]
      rw [iha (fun W hW => hσ W (by simp [NumTerm.hasStrVar, hW])),
        ihb (fun W hW => hσ W (by simp [NumTerm.hasStrVar, hW]))]

/-- Mapping free string variables preserves `satSigmaB0`. -/
theorem satSigmaB0_mapStr_free :
    ∀ (φ : SigmaB0Form) (renS : Nat → Nat) (ρ : Nat → Nat) (σ₁ σ₂ : Nat → Word),
      (∀ W, φ.hasStrVar W = true → σ₁ W = σ₂ (renS W)) →
      satSigmaB0 ρ σ₂ (sigmaB0MapStr renS φ) = satSigmaB0 ρ σ₁ φ
  | .eq a b, renS, ρ, σ₁, σ₂, hσ | .le a b, renS, ρ, σ₁, σ₂, hσ | .lt a b, renS, ρ, σ₁, σ₂, hσ => by
      dsimp only [sigmaB0MapStr, satSigmaB0]
      rw [numTerm_eval_mapStr_free a renS ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SigmaB0Form.hasStrVar, hW])),
        numTerm_eval_mapStr_free b renS ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SigmaB0Form.hasStrVar, hW]))]
  | .mem t W, renS, ρ, σ₁, σ₂, hσ => by
      dsimp only [sigmaB0MapStr, satSigmaB0]
      rw [numTerm_eval_mapStr_free t renS ρ σ₁ σ₂ (fun Z hZ => hσ Z (by simp [SigmaB0Form.hasStrVar, hZ])),
        hσ W (by simp [SigmaB0Form.hasStrVar])]
  | .const _, _, _, _, _, _ => rfl
  | .neg φ, renS, ρ, σ₁, σ₂, hσ => congrArg (!·) (satSigmaB0_mapStr_free φ renS ρ σ₁ σ₂ hσ)
  | .and φ ψ, renS, ρ, σ₁, σ₂, hσ => by
      dsimp only [sigmaB0MapStr, satSigmaB0]
      rw [satSigmaB0_mapStr_free φ renS ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SigmaB0Form.hasStrVar, hW])),
        satSigmaB0_mapStr_free ψ renS ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SigmaB0Form.hasStrVar, hW]))]
  | .or φ ψ, renS, ρ, σ₁, σ₂, hσ => by
      dsimp only [sigmaB0MapStr, satSigmaB0]
      rw [satSigmaB0_mapStr_free φ renS ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SigmaB0Form.hasStrVar, hW])),
        satSigmaB0_mapStr_free ψ renS ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SigmaB0Form.hasStrVar, hW]))]
  | .bAll x b φ, renS, ρ, σ₁, σ₂, hσ | .bEx x b φ, renS, ρ, σ₁, σ₂, hσ => by
      dsimp only [sigmaB0MapStr, satSigmaB0]
      rw [numTerm_eval_mapStr_free b renS ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SigmaB0Form.hasStrVar, hW]))]
      congr 1; funext m
      exact satSigmaB0_mapStr_free φ renS (updateEnv ρ x m) σ₁ σ₂
        (fun W hW => hσ W (by simp [SigmaB0Form.hasStrVar, hW]))

/-- Mapping free string variables preserves `SigmaB0StrDef.eval`. -/
theorem strDef_eval_mapStr_free (F : SigmaB0StrDef) (renS : Nat → Nat)
    (ρ : Nat → Nat) (σ₁ σ₂ : Nat → Word)
    (hσ : ∀ W, (F.lenTerm.hasStrVar W || F.bitForm.hasStrVar W) = true → σ₁ W = σ₂ (renS W)) :
    SigmaB0StrDef.eval ρ σ₂
      { lenTerm := numTermMapStr renS F.lenTerm,
        bitVar := F.bitVar,
        bitForm := sigmaB0MapStr renS F.bitForm } = F.eval ρ σ₁ := by
  have hlen : (numTermMapStr renS F.lenTerm).eval ρ σ₂ = F.lenTerm.eval ρ σ₁ :=
    numTerm_eval_mapStr_free F.lenTerm renS ρ σ₁ σ₂ (fun W hW => hσ W (by simp [hW]))
  apply List.ext_getElem
  · rw [SigmaB0StrDef.eval_length, SigmaB0StrDef.eval_length, hlen]
  · intro i hi1 hi2
    have hlk (w : Word) (hj : i < w.length) : w[i] = OracleCircuit.lookup w i := by
      simp [OracleCircuit.lookup, hj]
    rw [hlk _ hi1, hlk _ hi2, SigmaB0StrDef.eval_lookup, SigmaB0StrDef.eval_lookup]
    rw [SigmaB0StrDef.eval_length] at hi1 hi2
    simp only [hi1, hi2, decide_true, Bool.true_and]

    refine congrArg (true && ·) ?_
    exact satSigmaB0_mapStr_free F.bitForm renS (updateEnv ρ F.bitVar i) σ₁ σ₂
      (fun W hW => hσ W (by simp [hW]))

mutual
/-- String variable mapping preserves `evalSymNum0` under `distinctLetStr` non-capture. -/
theorem evalSymNum0_mapStr0 :
    ∀ (e : SymNum0) (renS : Nat → Nat) (ρ : Nat → Nat) (σ₁ σ₂ : Nat → Word),
      e.distinctLetStr = true →
      (∀ Z W, e.hasLetStrBinder Z = true → e.hasFreeStrVar W = true → renS W ≠ Z) →
      (∀ W, e.hasFreeStrVar W = true → σ₁ W = σ₂ (renS W)) →
      evalSymNum0 ρ σ₂ (e.mapStr0 renS) = evalSymNum0 ρ σ₁ e
  | .term t, renS, ρ, σ₁, σ₂, _, _, hσ => numTerm_eval_mapStr_free t renS ρ σ₁ σ₂ hσ
  | .ite c a b, renS, ρ, σ₁, σ₂, hdt, hno, hσ => by
      simp only [SymNum0.distinctLetStr, Bool.and_eq_true] at hdt
      dsimp only [SymNum0.mapStr0, evalSymNum0]
      rw [evalSymBool0_mapStr0 c renS ρ σ₁ σ₂ hdt.1.1
          (fun Z W hZ hW => hno Z W (by simp [SymNum0.hasLetStrBinder, hZ]) (by simp [SymNum0.hasFreeStrVar, hW]))
          (fun W hW => hσ W (by simp [SymNum0.hasFreeStrVar, hW])),
        evalSymNum0_mapStr0 a renS ρ σ₁ σ₂ hdt.1.2
          (fun Z W hZ hW => hno Z W (by simp [SymNum0.hasLetStrBinder, hZ]) (by simp [SymNum0.hasFreeStrVar, hW]))
          (fun W hW => hσ W (by simp [SymNum0.hasFreeStrVar, hW])),
        evalSymNum0_mapStr0 b renS ρ σ₁ σ₂ hdt.2
          (fun Z W hZ hW => hno Z W (by simp [SymNum0.hasLetStrBinder, hZ]) (by simp [SymNum0.hasFreeStrVar, hW]))
          (fun W hW => hσ W (by simp [SymNum0.hasFreeStrVar, hW]))]
  | .letNum x n body, renS, ρ, σ₁, σ₂, hdt, hno, hσ => by
      simp only [SymNum0.distinctLetStr, Bool.and_eq_true] at hdt
      dsimp only [SymNum0.mapStr0, evalSymNum0]
      rw [evalSymNum0_mapStr0 n renS ρ σ₁ σ₂ hdt.1
          (fun Z W hZ hW => hno Z W (by simp [SymNum0.hasLetStrBinder, hZ]) (by simp [SymNum0.hasFreeStrVar, hW]))
          (fun W hW => hσ W (by simp [SymNum0.hasFreeStrVar, hW]))]
      exact evalSymNum0_mapStr0 body renS (updateEnv ρ x _) σ₁ σ₂ hdt.2
        (fun Z W hZ hW => hno Z W (by simp [SymNum0.hasLetStrBinder, hZ]) (by simp [SymNum0.hasFreeStrVar, hW]))
        (fun W hW => hσ W (by simp [SymNum0.hasFreeStrVar, hW]))
  | .letMin x t cond body, renS, ρ, σ₁, σ₂, hdt, hno, hσ => by
      simp only [SymNum0.distinctLetStr, Bool.and_eq_true] at hdt
      dsimp only [SymNum0.mapStr0, evalSymNum0]
      rw [numTerm_eval_mapStr_free t renS ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SymNum0.hasFreeStrVar, hW]))]
      have hc : (fun u => evalSymBool0 (updateEnv ρ x u) σ₂ (cond.mapStr0 renS)) =
          (fun u => evalSymBool0 (updateEnv ρ x u) σ₁ cond) := by
        funext u
        exact evalSymBool0_mapStr0 cond renS (updateEnv ρ x u) σ₁ σ₂ hdt.1
          (fun Z W hZ hW => hno Z W (by simp [SymNum0.hasLetStrBinder, hZ]) (by simp [SymNum0.hasFreeStrVar, hW]))
          (fun W hW => hσ W (by simp [SymNum0.hasFreeStrVar, hW]))
      rw [hc]
      exact evalSymNum0_mapStr0 body renS (updateEnv ρ x _) σ₁ σ₂ hdt.2
        (fun Z W hZ hW => hno Z W (by simp [SymNum0.hasLetStrBinder, hZ]) (by simp [SymNum0.hasFreeStrVar, hW]))
        (fun W hW => hσ W (by simp [SymNum0.hasFreeStrVar, hW]))
  | .letStr Z g body, renS, ρ, σ₁, σ₂, hdt, hno, hσ => by
      simp only [SymNum0.distinctLetStr, Bool.and_eq_true, Bool.not_eq_true'] at hdt
      dsimp only [SymNum0.mapStr0, evalSymNum0]
      rw [evalSymStr0_mapStr0 g renS ρ σ₁ σ₂ hdt.1.2
          (fun Z' W hZ' hW => hno Z' W (by simp [SymNum0.hasLetStrBinder, hZ']) (by simp [SymNum0.hasFreeStrVar, hW]))
          (fun W hW => hσ W (by simp [SymNum0.hasFreeStrVar, hW]))]
      refine evalSymNum0_mapStr0 body (updateEnv renS Z Z) ρ (updateEnv σ₁ Z _) (updateEnv σ₂ Z _) hdt.2 ?_ ?_
      · intro Z' W hZ' hW
        have hZZ' : Z ≠ Z' := by intro heq; subst heq; rw [hdt.1.1] at hZ'; cases hZ'
        by_cases hWZ : W = Z
        · subst hWZ; simpa [updateEnv] using hZZ'
        · simp only [updateEnv, hWZ, ↓reduceIte]
          exact hno Z' W (by simp [SymNum0.hasLetStrBinder, hZ']) (by simp [SymNum0.hasFreeStrVar, Ne.symm hWZ, hW])
      · intro W hW
        by_cases hWZ : W = Z
        · subst hWZ; simp [updateEnv]
        · have hne : renS W ≠ Z := hno Z W (by simp [SymNum0.hasLetStrBinder])
            (by simp [SymNum0.hasFreeStrVar, Ne.symm hWZ, hW])
          simp only [updateEnv, hWZ, hne, ↓reduceIte]
          exact hσ W (by simp [SymNum0.hasFreeStrVar, Ne.symm hWZ, hW])

/-- String variable mapping preserves `evalSymStr0` under `distinctLetStr` non-capture. -/
theorem evalSymStr0_mapStr0 :
    ∀ (e : SymStr0) (renS : Nat → Nat) (ρ : Nat → Nat) (σ₁ σ₂ : Nat → Word),
      e.distinctLetStr = true →
      (∀ Z W, e.hasLetStrBinder Z = true → e.hasFreeStrVar W = true → renS W ≠ Z) →
      (∀ W, e.hasFreeStrVar W = true → σ₁ W = σ₂ (renS W)) →
      evalSymStr0 ρ σ₂ (e.mapStr0 renS) = evalSymStr0 ρ σ₁ e
  | .ofDef F, renS, ρ, σ₁, σ₂, _, _, hσ => strDef_eval_mapStr_free F renS ρ σ₁ σ₂ hσ
  | .ite c a b, renS, ρ, σ₁, σ₂, hdt, hno, hσ => by
      simp only [SymStr0.distinctLetStr, Bool.and_eq_true] at hdt
      dsimp only [SymStr0.mapStr0, evalSymStr0]
      rw [evalSymBool0_mapStr0 c renS ρ σ₁ σ₂ hdt.1.1
          (fun Z W hZ hW => hno Z W (by simp [SymStr0.hasLetStrBinder, hZ]) (by simp [SymStr0.hasFreeStrVar, hW]))
          (fun W hW => hσ W (by simp [SymStr0.hasFreeStrVar, hW])),
        evalSymStr0_mapStr0 a renS ρ σ₁ σ₂ hdt.1.2
          (fun Z W hZ hW => hno Z W (by simp [SymStr0.hasLetStrBinder, hZ]) (by simp [SymStr0.hasFreeStrVar, hW]))
          (fun W hW => hσ W (by simp [SymStr0.hasFreeStrVar, hW])),
        evalSymStr0_mapStr0 b renS ρ σ₁ σ₂ hdt.2
          (fun Z W hZ hW => hno Z W (by simp [SymStr0.hasLetStrBinder, hZ]) (by simp [SymStr0.hasFreeStrVar, hW]))
          (fun W hW => hσ W (by simp [SymStr0.hasFreeStrVar, hW]))]
  | .letNum x n body, renS, ρ, σ₁, σ₂, hdt, hno, hσ => by
      simp only [SymStr0.distinctLetStr, Bool.and_eq_true] at hdt
      dsimp only [SymStr0.mapStr0, evalSymStr0]
      rw [evalSymNum0_mapStr0 n renS ρ σ₁ σ₂ hdt.1
          (fun Z W hZ hW => hno Z W (by simp [SymStr0.hasLetStrBinder, hZ]) (by simp [SymStr0.hasFreeStrVar, hW]))
          (fun W hW => hσ W (by simp [SymStr0.hasFreeStrVar, hW]))]
      exact evalSymStr0_mapStr0 body renS (updateEnv ρ x _) σ₁ σ₂ hdt.2
        (fun Z W hZ hW => hno Z W (by simp [SymStr0.hasLetStrBinder, hZ]) (by simp [SymStr0.hasFreeStrVar, hW]))
        (fun W hW => hσ W (by simp [SymStr0.hasFreeStrVar, hW]))
  | .letMin x t cond body, renS, ρ, σ₁, σ₂, hdt, hno, hσ => by
      simp only [SymStr0.distinctLetStr, Bool.and_eq_true] at hdt
      dsimp only [SymStr0.mapStr0, evalSymStr0]
      rw [numTerm_eval_mapStr_free t renS ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SymStr0.hasFreeStrVar, hW]))]
      have hc : (fun u => evalSymBool0 (updateEnv ρ x u) σ₂ (cond.mapStr0 renS)) =
          (fun u => evalSymBool0 (updateEnv ρ x u) σ₁ cond) := by
        funext u
        exact evalSymBool0_mapStr0 cond renS (updateEnv ρ x u) σ₁ σ₂ hdt.1
          (fun Z W hZ hW => hno Z W (by simp [SymStr0.hasLetStrBinder, hZ]) (by simp [SymStr0.hasFreeStrVar, hW]))
          (fun W hW => hσ W (by simp [SymStr0.hasFreeStrVar, hW]))
      rw [hc]
      exact evalSymStr0_mapStr0 body renS (updateEnv ρ x _) σ₁ σ₂ hdt.2
        (fun Z W hZ hW => hno Z W (by simp [SymStr0.hasLetStrBinder, hZ]) (by simp [SymStr0.hasFreeStrVar, hW]))
        (fun W hW => hσ W (by simp [SymStr0.hasFreeStrVar, hW]))
  | .letStr Z g body, renS, ρ, σ₁, σ₂, hdt, hno, hσ => by
      simp only [SymStr0.distinctLetStr, Bool.and_eq_true, Bool.not_eq_true'] at hdt
      dsimp only [SymStr0.mapStr0, evalSymStr0]
      rw [evalSymStr0_mapStr0 g renS ρ σ₁ σ₂ hdt.1.2
          (fun Z' W hZ' hW => hno Z' W (by simp [SymStr0.hasLetStrBinder, hZ']) (by simp [SymStr0.hasFreeStrVar, hW]))
          (fun W hW => hσ W (by simp [SymStr0.hasFreeStrVar, hW]))]
      refine evalSymStr0_mapStr0 body (updateEnv renS Z Z) ρ (updateEnv σ₁ Z _) (updateEnv σ₂ Z _) hdt.2 ?_ ?_
      · intro Z' W hZ' hW
        have hZZ' : Z ≠ Z' := by intro heq; subst heq; rw [hdt.1.1] at hZ'; cases hZ'
        by_cases hWZ : W = Z
        · subst hWZ; simpa [updateEnv] using hZZ'
        · simp only [updateEnv, hWZ, ↓reduceIte]
          exact hno Z' W (by simp [SymStr0.hasLetStrBinder, hZ']) (by simp [SymStr0.hasFreeStrVar, Ne.symm hWZ, hW])
      · intro W hW
        by_cases hWZ : W = Z
        · subst hWZ; simp [updateEnv]
        · have hne : renS W ≠ Z := hno Z W (by simp [SymStr0.hasLetStrBinder])
            (by simp [SymStr0.hasFreeStrVar, Ne.symm hWZ, hW])
          simp only [updateEnv, hWZ, hne, ↓reduceIte]
          exact hσ W (by simp [SymStr0.hasFreeStrVar, Ne.symm hWZ, hW])

/-- String variable mapping preserves `evalSymBool0` under `distinctLetStr` non-capture. -/
theorem evalSymBool0_mapStr0 :
    ∀ (e : SymBool0) (renS : Nat → Nat) (ρ : Nat → Nat) (σ₁ σ₂ : Nat → Word),
      e.distinctLetStr = true →
      (∀ Z W, e.hasLetStrBinder Z = true → e.hasFreeStrVar W = true → renS W ≠ Z) →
      (∀ W, e.hasFreeStrVar W = true → σ₁ W = σ₂ (renS W)) →
      evalSymBool0 ρ σ₂ (e.mapStr0 renS) = evalSymBool0 ρ σ₁ e
  | .form φ, renS, ρ, σ₁, σ₂, _, _, hσ => satSigmaB0_mapStr_free φ renS ρ σ₁ σ₂ hσ
  | .not a, renS, ρ, σ₁, σ₂, hdt, hno, hσ =>
      congrArg (!·) (evalSymBool0_mapStr0 a renS ρ σ₁ σ₂ hdt hno hσ)
  | .and a b, renS, ρ, σ₁, σ₂, hdt, hno, hσ => by
      simp only [SymBool0.distinctLetStr, Bool.and_eq_true] at hdt
      dsimp only [SymBool0.mapStr0, evalSymBool0]
      rw [evalSymBool0_mapStr0 a renS ρ σ₁ σ₂ hdt.1
          (fun Z W hZ hW => hno Z W (by simp [SymBool0.hasLetStrBinder, hZ]) (by simp [SymBool0.hasFreeStrVar, hW]))
          (fun W hW => hσ W (by simp [SymBool0.hasFreeStrVar, hW])),
        evalSymBool0_mapStr0 b renS ρ σ₁ σ₂ hdt.2
          (fun Z W hZ hW => hno Z W (by simp [SymBool0.hasLetStrBinder, hZ]) (by simp [SymBool0.hasFreeStrVar, hW]))
          (fun W hW => hσ W (by simp [SymBool0.hasFreeStrVar, hW]))]
  | .or a b, renS, ρ, σ₁, σ₂, hdt, hno, hσ => by
      simp only [SymBool0.distinctLetStr, Bool.and_eq_true] at hdt
      dsimp only [SymBool0.mapStr0, evalSymBool0]
      rw [evalSymBool0_mapStr0 a renS ρ σ₁ σ₂ hdt.1
          (fun Z W hZ hW => hno Z W (by simp [SymBool0.hasLetStrBinder, hZ]) (by simp [SymBool0.hasFreeStrVar, hW]))
          (fun W hW => hσ W (by simp [SymBool0.hasFreeStrVar, hW])),
        evalSymBool0_mapStr0 b renS ρ σ₁ σ₂ hdt.2
          (fun Z W hZ hW => hno Z W (by simp [SymBool0.hasLetStrBinder, hZ]) (by simp [SymBool0.hasFreeStrVar, hW]))
          (fun W hW => hσ W (by simp [SymBool0.hasFreeStrVar, hW]))]
  | .bAll x b body, renS, ρ, σ₁, σ₂, hdt, hno, hσ | .bEx x b body, renS, ρ, σ₁, σ₂, hdt, hno, hσ => by
      dsimp only [SymBool0.mapStr0, evalSymBool0]
      rw [numTerm_eval_mapStr_free b renS ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SymBool0.hasFreeStrVar, hW]))]
      congr 1; funext m
      exact evalSymBool0_mapStr0 body renS (updateEnv ρ x m) σ₁ σ₂ hdt
        (fun Z W hZ hW => hno Z W hZ (by simp [SymBool0.hasFreeStrVar, hW]))
        (fun W hW => hσ W (by simp [SymBool0.hasFreeStrVar, hW]))
  | .ltNum a b, renS, ρ, σ₁, σ₂, hdt, hno, hσ => by
      simp only [SymBool0.distinctLetStr, Bool.and_eq_true] at hdt
      dsimp only [SymBool0.mapStr0, evalSymBool0]
      rw [evalSymNum0_mapStr0 a renS ρ σ₁ σ₂ hdt.1
          (fun Z W hZ hW => hno Z W (by simp [SymBool0.hasLetStrBinder, hZ]) (by simp [SymBool0.hasFreeStrVar, hW]))
          (fun W hW => hσ W (by simp [SymBool0.hasFreeStrVar, hW])),
        evalSymNum0_mapStr0 b renS ρ σ₁ σ₂ hdt.2
          (fun Z W hZ hW => hno Z W (by simp [SymBool0.hasLetStrBinder, hZ]) (by simp [SymBool0.hasFreeStrVar, hW]))
          (fun W hW => hσ W (by simp [SymBool0.hasFreeStrVar, hW]))]
  | .lenEq g t, renS, ρ, σ₁, σ₂, hdt, hno, hσ => by
      dsimp only [SymBool0.mapStr0, evalSymBool0]
      rw [evalSymStr0_mapStr0 g renS ρ σ₁ σ₂ hdt
          (fun Z W hZ hW => hno Z W hZ (by simp [SymBool0.hasFreeStrVar, hW]))
          (fun W hW => hσ W (by simp [SymBool0.hasFreeStrVar, hW])),
        numTerm_eval_mapStr_free t renS ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SymBool0.hasFreeStrVar, hW]))]
  | .letNum x n body, renS, ρ, σ₁, σ₂, hdt, hno, hσ => by
      simp only [SymBool0.distinctLetStr, Bool.and_eq_true] at hdt
      dsimp only [SymBool0.mapStr0, evalSymBool0]
      rw [evalSymNum0_mapStr0 n renS ρ σ₁ σ₂ hdt.1
          (fun Z W hZ hW => hno Z W (by simp [SymBool0.hasLetStrBinder, hZ]) (by simp [SymBool0.hasFreeStrVar, hW]))
          (fun W hW => hσ W (by simp [SymBool0.hasFreeStrVar, hW]))]
      exact evalSymBool0_mapStr0 body renS (updateEnv ρ x _) σ₁ σ₂ hdt.2
        (fun Z W hZ hW => hno Z W (by simp [SymBool0.hasLetStrBinder, hZ]) (by simp [SymBool0.hasFreeStrVar, hW]))
        (fun W hW => hσ W (by simp [SymBool0.hasFreeStrVar, hW]))
  | .letMin x t cond body, renS, ρ, σ₁, σ₂, hdt, hno, hσ => by
      simp only [SymBool0.distinctLetStr, Bool.and_eq_true] at hdt
      dsimp only [SymBool0.mapStr0, evalSymBool0]
      rw [numTerm_eval_mapStr_free t renS ρ σ₁ σ₂ (fun W hW => hσ W (by simp [SymBool0.hasFreeStrVar, hW]))]
      have hc : (fun u => evalSymBool0 (updateEnv ρ x u) σ₂ (cond.mapStr0 renS)) =
          (fun u => evalSymBool0 (updateEnv ρ x u) σ₁ cond) := by
        funext u
        exact evalSymBool0_mapStr0 cond renS (updateEnv ρ x u) σ₁ σ₂ hdt.1
          (fun Z W hZ hW => hno Z W (by simp [SymBool0.hasLetStrBinder, hZ]) (by simp [SymBool0.hasFreeStrVar, hW]))
          (fun W hW => hσ W (by simp [SymBool0.hasFreeStrVar, hW]))
      rw [hc]
      exact evalSymBool0_mapStr0 body renS (updateEnv ρ x _) σ₁ σ₂ hdt.2
        (fun Z W hZ hW => hno Z W (by simp [SymBool0.hasLetStrBinder, hZ]) (by simp [SymBool0.hasFreeStrVar, hW]))
        (fun W hW => hσ W (by simp [SymBool0.hasFreeStrVar, hW]))
  | .letStr Z g body, renS, ρ, σ₁, σ₂, hdt, hno, hσ => by
      simp only [SymBool0.distinctLetStr, Bool.and_eq_true, Bool.not_eq_true'] at hdt
      dsimp only [SymBool0.mapStr0, evalSymBool0]
      rw [evalSymStr0_mapStr0 g renS ρ σ₁ σ₂ hdt.1.2
          (fun Z' W hZ' hW => hno Z' W (by simp [SymBool0.hasLetStrBinder, hZ']) (by simp [SymBool0.hasFreeStrVar, hW]))
          (fun W hW => hσ W (by simp [SymBool0.hasFreeStrVar, hW]))]
      refine evalSymBool0_mapStr0 body (updateEnv renS Z Z) ρ (updateEnv σ₁ Z _) (updateEnv σ₂ Z _) hdt.2 ?_ ?_
      · intro Z' W hZ' hW
        have hZZ' : Z ≠ Z' := by intro heq; subst heq; rw [hdt.1.1] at hZ'; cases hZ'
        by_cases hWZ : W = Z
        · subst hWZ; simpa [updateEnv] using hZZ'
        · simp only [updateEnv, hWZ, ↓reduceIte]
          exact hno Z' W (by simp [SymBool0.hasLetStrBinder, hZ']) (by simp [SymBool0.hasFreeStrVar, Ne.symm hWZ, hW])
      · intro W hW
        by_cases hWZ : W = Z
        · subst hWZ; simp [updateEnv]
        · have hne : renS W ≠ Z := hno Z W (by simp [SymBool0.hasLetStrBinder])
            (by simp [SymBool0.hasFreeStrVar, Ne.symm hWZ, hW])
          simp only [updateEnv, hWZ, hne, ↓reduceIte]
          exact hσ W (by simp [SymBool0.hasFreeStrVar, Ne.symm hWZ, hW])
end

/-- Require every `letStr` binder inside `HVal0` and its embedded expressions to be distinct from
nested `letStr` binders. -/
def HVal0.distinctLetStr : HVal0 → Bool
  | .unit => true
  | .pair a b => a.distinctLetStr && b.distinctLetStr
  | .num n r => n.distinctLetStr && r.distinctLetStr
  | .str s r => s.distinctLetStr && r.distinctLetStr
  | .ite c a b => c.distinctLetStr && a.distinctLetStr && b.distinctLetStr
  | .letNum _ n body => n.distinctLetStr && body.distinctLetStr
  | .letMin _ _ cond body => cond.distinctLetStr && body.distinctLetStr
  | .letStr Z g body => !body.hasBinderStrVar Z && g.distinctLetStr && body.distinctLetStr
  | .lamBAll _ body => body.distinctLetStr

/-- Adapt `h : HVal0` from `(φ₁, renS)` to `φ₂`, saving outer target string binders with fresh
`letStr` bindings `≥ freshS`. -/
def adaptH0Map (φ₁ φ₂ : SOFormula) (renS : Nat → Nat) (freshS : Nat) (h : HVal0) : HVal0 :=
  if hasNoStrQuant φ₁ then h
  else
    match h with
    | .ite c a b =>
        .ite (c.mapStr0 renS) (adaptH0Map φ₁ φ₂ renS freshS a) (adaptH0Map φ₁ φ₂ renS freshS b)
    | .letNum x n body =>
        .letNum x (n.mapStr0 renS) (adaptH0Map φ₁ φ₂ renS freshS body)
    | .letMin x t cond body =>
        .letMin x (numTermMapStr renS t) (cond.mapStr0 renS) (adaptH0Map φ₁ φ₂ renS freshS body)
    | .letStr Z g body =>
        .letStr Z (g.mapStr0 renS) (adaptH0Map φ₁ φ₂ (updateEnv renS Z Z) freshS body)
    | _ =>
        match φ₁, φ₂ with
        | .neg ψ₁, .neg ψ₂ => adaptH0Map ψ₁ ψ₂ renS freshS h
        | .and a₁ b₁, .and a₂ b₂ | .or a₁ b₁, .or a₂ b₂ | .imp a₁ b₁, .imp a₂ b₂ =>
            match h with
            | .pair ha hb =>
                .pair (adaptH0Map a₁ a₂ renS freshS ha) (adaptH0Map b₁ b₂ renS freshS hb)
            | _ => h
        | .bAll _ _ ψ₁, .bAll _ _ ψ₂ =>
            match h with
            | .num n r => .num (n.mapStr0 renS) (adaptH0Map ψ₁ ψ₂ renS freshS r)
            | .lamBAll z body => .lamBAll z (adaptH0Map ψ₁ ψ₂ renS freshS body)
            | _ => h
        | .bEx _ _ ψ₁, .bEx _ _ ψ₂ =>
            match h with
            | .num n r => .num (n.mapStr0 renS) (adaptH0Map ψ₁ ψ₂ renS freshS r)
            | .lamBAll z body => .lamBAll z (adaptH0Map ψ₁ ψ₂ renS freshS body)
            | _ => h
        | .exStr X₁ _ ψ₁, .exStr X₂ _ ψ₂ | .allStr X₁ _ ψ₁, .allStr X₂ _ ψ₂ =>
            match h with
            | .str g r =>
                let renS' : Nat → Nat := fun W =>
                  if W = X₁ then X₂ else if renS W = X₂ then freshS else renS W
                .letStr freshS (copyStr0 X₂)
                  (.str (g.mapStr0 renS) (adaptH0Map ψ₁ ψ₂ renS' (freshS + 1) r))
            | _ => h
        | _, _ => h
termination_by (φ₂.astDepth, sizeOf h)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; decreasing_tactic)
    | (apply Prod.Lex.left; simp [SOFormula.astDepth]; try omega)


end PNP.SecondOrderPHHierarchy
