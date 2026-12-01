/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Vi0AC0Congr

/-!
# `V⁰` Alpha-Congruence Transport & Structural `HVal0` Eliminators

Completes the general `checkH0` alpha-congruence transport theorem (`checkH0_congr_vars`) on top
of `PNP.Vi0AC0Congr`, and builds the structural `HVal0` eliminators needed for constructive `V⁰`
Herbrand witnessing:

1. **Section 1 — General `checkH0` Alpha-Congruence (`checkH0_congr_vars`)**:
   - Proves `checkH0_congr_vars_rec` and `checkH0_congr_vars` for arbitrary `FormulaRel`-equivalent
     `SOFormula`s and variable maps `renN`/`renS` with capture-avoiding `adaptH0Vars`.
2. **Section 2 — Structural `HVal0` Eliminators & Wrapper Lifting (`elimPair0`, `elimNum0`, `elimStr0`,
   `elimLamBAllSubst`, `liftHVal0Wrappers`)**:
   - Pushes top-level `ite`/`letNum`/`letMin`/`letStr` conditionals and local bindings down into
     pair, numeric, string, and bounded-universal `HVal0` witnesses with `checkH0` preservation.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SecondOrderPHHierarchy

open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BoundedDepthFregeAndInterpolation
open PNP.SecondOrderBoundedArith

/-! ## Section 1: General `checkH0` Alpha-Congruence (`checkH0_congr_vars`) -/

private theorem numTerm_eval_mapVar_free_local (t : NumTerm) (renN : Nat → Nat)
    (ρ₁ ρ₂ : Nat → Nat) (σ : Nat → Word)
    (hρ : ∀ y, numTermHasVar y t = true → ρ₂ (renN y) = ρ₁ y) :
    (t.mapVar renN).eval ρ₂ σ = t.eval ρ₁ σ := by
  induction t with
  | var y => exact hρ y (by simp [numTermHasVar])
  | zero | one | len _ => rfl
  | add a b iha ihb =>
      dsimp only [NumTerm.mapVar, NumTerm.eval, NumTerm.evalLen]
      change (a.mapVar renN).eval ρ₂ σ + (b.mapVar renN).eval ρ₂ σ =
        a.eval ρ₁ σ + b.eval ρ₁ σ
      rw [iha (fun y hy => hρ y (by simp [numTermHasVar, hy])),
        ihb (fun y hy => hρ y (by simp [numTermHasVar, hy]))]
  | mul a b iha ihb =>
      dsimp only [NumTerm.mapVar, NumTerm.eval, NumTerm.evalLen]
      change (a.mapVar renN).eval ρ₂ σ * (b.mapVar renN).eval ρ₂ σ =
        a.eval ρ₁ σ * b.eval ρ₁ σ
      rw [iha (fun y hy => hρ y (by simp [numTermHasVar, hy])),
        ihb (fun y hy => hρ y (by simp [numTermHasVar, hy]))]

/-- Evaluating `checkH0 pol (.neg ψ) h` agrees with `checkH0 (!pol) ψ h` for every `HVal0`. -/
theorem checkH0_neg_eval (pol : Bool) (ψ : SOFormula) (h : HVal0) (ρ : Nat → Nat) (σ : Nat → Word) :
    evalSymBool0 ρ σ (checkH0 pol (.neg ψ) h) = evalSymBool0 ρ σ (checkH0 (!pol) ψ h) := by
  by_cases hns : hasNoStrQuant ψ = true
  · rw [checkH0.eq_def, checkH0.eq_def]
    cases pol <;>
      simp only [hasNoStrQuant, hns, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        evalSymBool0, SOFormula.toSigmaB0, satSigmaB0, Bool.not_not]
  · have hnsf : hasNoStrQuant ψ = false := Bool.eq_false_iff.mpr hns
    induction h generalizing ρ σ with
    | ite c a b iha ihb =>
        rw [checkH0.eq_def, checkH0.eq_def]
        simp only [hasNoStrQuant, hnsf, Bool.false_eq_true, ↓reduceIte, evalSymBool0, iha, ihb]
    | letNum x n body ih =>
        rw [checkH0.eq_def, checkH0.eq_def]
        simp only [hasNoStrQuant, hnsf, soHasFreeNumVar, Bool.false_eq_true, ↓reduceIte]
        by_cases hx : soHasFreeNumVar x ψ = true
        · simp [hx]
        · simp [hx, evalSymBool0, ih]
    | letMin x t cond body ih =>
        rw [checkH0.eq_def, checkH0.eq_def]
        simp only [hasNoStrQuant, hnsf, soHasFreeNumVar, Bool.false_eq_true, ↓reduceIte]
        by_cases hx : soHasFreeNumVar x ψ = true
        · simp [hx]
        · simp [hx, evalSymBool0, ih]
    | letStr Z g body ih =>
        rw [checkH0.eq_def, checkH0.eq_def]
        simp only [hasNoStrQuant, hnsf, SOFormula.hasFreeStrVar, Bool.false_eq_true, ↓reduceIte]
        by_cases hZ : ψ.hasFreeStrVar Z = true
        · simp [hZ]
        · simp [hZ, evalSymBool0, ih]
    | unit | pair _ _ | num _ _ | str _ _ | lamBAll _ _ =>
        conv_lhs => rw [checkH0.eq_def]
        simp [hasNoStrQuant, hnsf]

private theorem adaptH0VarsCore_neg_eq (ψ₁ ψ₂ : SOFormula) (renN renS : Nat → Nat)
    (freshN symN freshS : Nat) (h : HVal0) :
    adaptH0VarsCore (.neg ψ₁) (.neg ψ₂) renN renS freshN symN freshS h =
      adaptH0VarsCore ψ₁ ψ₂ renN renS freshN symN freshS h := by
  induction h generalizing renN renS freshN symN freshS with
  | ite c a b iha ihb =>
      by_cases hns : hasNoStrQuant ψ₁ = true
      · rw [adaptH0VarsCore.eq_def, adaptH0VarsCore.eq_def]
        simp [hasNoStrQuant, hns]
      · have hnsf : hasNoStrQuant ψ₁ = false := Bool.eq_false_iff.mpr hns
        rw [adaptH0VarsCore.eq_def, adaptH0VarsCore.eq_def]
        simp only [hasNoStrQuant, hnsf, Bool.false_eq_true, ↓reduceIte]
        set pc := c.mapVars renN renS symN freshS
        rw [iha renN renS freshN pc.2.1 pc.2.2]
        rw [ihb renN renS (freshN + a.numBinders)
          (adaptH0VarsCore ψ₁ ψ₂ renN renS freshN pc.2.1 pc.2.2 a).2.1
          (adaptH0VarsCore ψ₁ ψ₂ renN renS freshN pc.2.1 pc.2.2 a).2.2]
  | letNum x n body ih =>
      by_cases hns : hasNoStrQuant ψ₁ = true
      · rw [adaptH0VarsCore.eq_def, adaptH0VarsCore.eq_def]
        simp [hasNoStrQuant, hns]
      · have hnsf : hasNoStrQuant ψ₁ = false := Bool.eq_false_iff.mpr hns
        rw [adaptH0VarsCore.eq_def, adaptH0VarsCore.eq_def]
        simp only [hasNoStrQuant, hnsf, Bool.false_eq_true, ↓reduceIte]
        rw [ih]
  | letMin x t cond body ih =>
      by_cases hns : hasNoStrQuant ψ₁ = true
      · rw [adaptH0VarsCore.eq_def, adaptH0VarsCore.eq_def]
        simp [hasNoStrQuant, hns]
      · have hnsf : hasNoStrQuant ψ₁ = false := Bool.eq_false_iff.mpr hns
        rw [adaptH0VarsCore.eq_def, adaptH0VarsCore.eq_def]
        simp only [hasNoStrQuant, hnsf, Bool.false_eq_true, ↓reduceIte]
        rw [ih]
  | letStr Z g body ih =>
      by_cases hns : hasNoStrQuant ψ₁ = true
      · rw [adaptH0VarsCore.eq_def, adaptH0VarsCore.eq_def]
        simp [hasNoStrQuant, hns]
      · have hnsf : hasNoStrQuant ψ₁ = false := Bool.eq_false_iff.mpr hns
        rw [adaptH0VarsCore.eq_def, adaptH0VarsCore.eq_def]
        simp only [hasNoStrQuant, hnsf, Bool.false_eq_true, ↓reduceIte]
        rw [ih]
  | unit =>
      rw [adaptH0VarsCore.eq_def, adaptH0VarsCore.eq_def]
      by_cases hns : hasNoStrQuant ψ₁ = true
      · simp [hasNoStrQuant, hns]
      · simp [hasNoStrQuant, hns]
  | pair _ _ | num _ _ | str _ _ | lamBAll _ _ =>
      by_cases hns : hasNoStrQuant ψ₁ = true
      · rw [adaptH0VarsCore.eq_def, adaptH0VarsCore.eq_def]
        simp [hasNoStrQuant, hns]
      · have hnsf : hasNoStrQuant ψ₁ = false := Bool.eq_false_iff.mpr hns
        conv_lhs => rw [adaptH0VarsCore.eq_def]
        simp [hasNoStrQuant, hnsf]

private theorem usedFreeNumVar_neg (ψ : SOFormula) (u : Nat) (h : HVal0) :
    h.usedFreeNumVar (.neg ψ) u = h.usedFreeNumVar ψ u := by
  induction h with
  | ite _ _ _ iha ihb =>
      rw [HVal0.usedFreeNumVar.eq_def, HVal0.usedFreeNumVar.eq_def]
      by_cases hns : hasNoStrQuant ψ = true
      · simp [hasNoStrQuant, hns]
      · simp [hasNoStrQuant, hns, iha, ihb]
  | letNum _ _ _ ih | letMin _ _ _ _ ih | letStr _ _ _ ih =>
      rw [HVal0.usedFreeNumVar.eq_def, HVal0.usedFreeNumVar.eq_def]
      by_cases hns : hasNoStrQuant ψ = true
      · simp [hasNoStrQuant, hns]
      · simp [hasNoStrQuant, hns, ih]
  | unit =>
      rw [HVal0.usedFreeNumVar.eq_def, HVal0.usedFreeNumVar.eq_def]
      by_cases hns : hasNoStrQuant ψ = true
      · simp [hasNoStrQuant, hns]
      · simp [hasNoStrQuant, hns]
  | pair _ _ | num _ _ | str _ _ | lamBAll _ _ =>
      conv_lhs => rw [HVal0.usedFreeNumVar.eq_def]
      by_cases hns : hasNoStrQuant ψ = true
      · rw [HVal0.usedFreeNumVar.eq_def]; simp [hasNoStrQuant, hns]
      · simp [hasNoStrQuant, hns]

private theorem usedFreeStrVar_neg (ψ : SOFormula) (W : Nat) (h : HVal0) :
    h.usedFreeStrVar (.neg ψ) W = h.usedFreeStrVar ψ W := by
  induction h with
  | ite _ _ _ iha ihb =>
      rw [HVal0.usedFreeStrVar.eq_def, HVal0.usedFreeStrVar.eq_def]
      by_cases hns : hasNoStrQuant ψ = true
      · simp [hasNoStrQuant, hns]
      · simp [hasNoStrQuant, hns, iha, ihb]
  | letNum _ _ _ ih | letMin _ _ _ _ ih | letStr _ _ _ ih =>
      rw [HVal0.usedFreeStrVar.eq_def, HVal0.usedFreeStrVar.eq_def]
      by_cases hns : hasNoStrQuant ψ = true
      · simp [hasNoStrQuant, hns]
      · simp [hasNoStrQuant, hns, ih]
  | unit =>
      rw [HVal0.usedFreeStrVar.eq_def, HVal0.usedFreeStrVar.eq_def]
      by_cases hns : hasNoStrQuant ψ = true
      · simp [hasNoStrQuant, hns]
      · simp [hasNoStrQuant, hns]
  | pair _ _ | num _ _ | str _ _ | lamBAll _ _ =>
      conv_lhs => rw [HVal0.usedFreeStrVar.eq_def]
      by_cases hns : hasNoStrQuant ψ = true
      · rw [HVal0.usedFreeStrVar.eq_def]; simp [hasNoStrQuant, hns]
      · simp [hasNoStrQuant, hns]

private theorem checkH0_congr_vars_rec :
    ∀ (d s : Nat) (pol : Bool) (φ₁ φ₂ : SOFormula) (h : HVal0)
      (renN renS : Nat → Nat) (freshN symN freshS : Nat)
      (ρ₁ ρ₂ : Nat → Nat) (σ₁ σ₂ : Nat → Word),
      φ₁.astDepth ≤ d → sizeOf h ≤ s →
      FormulaRel ρ₁ ρ₂ σ₁ σ₂ φ₁ φ₂ →
      freshN + h.numBinders ≤ symN →
      (∀ u, (adaptH0VarsCore φ₁ φ₂ renN renS freshN symN freshS h).1.hasBinderNumVar u = true →
        φ₂.hasAnyNumVar u = false) →
      φ₂.strCap < freshS →
      (∀ y ≤ h.maxVar, renN y < symN) →
      (∀ u, h.usedFreeNumVar φ₁ u = true →
        ¬ (freshN ≤ renN u ∧ renN u < freshN + h.numBinders) ∧ ρ₂ (renN u) = ρ₁ u) →
      (∀ W, h.usedFreeStrVar φ₁ W = true → renS W < freshS ∧ σ₂ (renS W) = σ₁ W) →
      evalSymBool0 ρ₁ σ₁ (checkH0 pol φ₁ h) = true →
      evalSymBool0 ρ₂ σ₂
        (checkH0 pol φ₂ (adaptH0VarsCore φ₁ φ₂ renN renS freshN symN freshS h).1) = true := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ihd =>
      intro s
      induction s using Nat.strongRecOn with
      | ind s ihs =>
          intro pol φ₁ φ₂ h renN renS freshN symN freshS ρ₁ ρ₂ σ₁ σ₂
            hd hs hrel hsym hbnd hcap hNlt hρ hσ hev
          by_cases hns : hasNoStrQuant φ₁ = true
          · have hns2 : hasNoStrQuant φ₂ = true := (formulaRel_hasNoStrQuant hrel).symm.trans hns
            rw [checkH0.eq_def] at hev
            rw [checkH0.eq_def, adaptH0VarsCore.eq_def]
            simp only [hns, hns2, ↓reduceIte] at hev ⊢
            rw [← checkH0_noStr_eq pol hns hrel]
            exact hev
          · have hnsf1 : hasNoStrQuant φ₁ = false := Bool.eq_false_iff.mpr hns
            have hnsf2 : hasNoStrQuant φ₂ = false := by
              rw [← formulaRel_hasNoStrQuant hrel]; exact hnsf1
            by_cases hneg : ∃ ψ₁, φ₁ = .neg ψ₁
            · rcases hneg with ⟨ψ₁, rfl⟩
              cases φ₂ with
              | neg ψ₂ =>
                  dsimp only [FormulaRel] at hrel
                  rw [checkH0_neg_eval] at hev ⊢
                  rw [adaptH0VarsCore_neg_eq] at hbnd ⊢
                  exact ihd ψ₁.astDepth (by dsimp only [SOFormula.astDepth] at hd; omega)
                    (sizeOf h) (!pol) ψ₁ ψ₂ h renN renS freshN symN freshS
                    ρ₁ ρ₂ σ₁ σ₂ (le_refl _) (le_refl _) hrel hsym hbnd hcap hNlt
                    (fun u hu => hρ u (by rwa [usedFreeNumVar_neg]))
                    (fun W hW => hσ W (by rwa [usedFreeStrVar_neg])) hev
              | _ => exact False.elim hrel
            · rw [checkH0.eq_def] at hev
              rw [checkH0.eq_def, adaptH0VarsCore.eq_def]
              simp only [hnsf1, hnsf2, Bool.false_eq_true, ↓reduceIte] at hev ⊢
              cases h with
            | ite c a b =>
                dsimp only
                set pc := c.mapVars renN renS symN freshS
                set ra := adaptH0VarsCore φ₁ φ₂ renN renS freshN pc.2.1 pc.2.2 a
                set rb := adaptH0VarsCore φ₁ φ₂ renN renS (freshN + a.numBinders) ra.2.1 ra.2.2 b
                have gc1 : symN ≤ pc.2.1 := (symBool0_mapVars_snd_ge c renN renS symN freshS).1
                have gc2 : freshS ≤ pc.2.2 := (symBool0_mapVars_snd_ge c renN renS symN freshS).2
                have ga1 : pc.2.1 ≤ ra.2.1 :=
                  (adaptH0VarsCore_snd_ge φ₁ φ₂ renN renS freshN pc.2.1 pc.2.2 a).1
                have ga2 : pc.2.2 ≤ ra.2.2 :=
                  (adaptH0VarsCore_snd_ge φ₁ φ₂ renN renS freshN pc.2.1 pc.2.2 a).2
                have hbnd_full := hbnd
                rw [adaptH0VarsCore.eq_def] at hbnd_full
                simp only [hnsf1, Bool.false_eq_true, ↓reduceIte, HVal0.hasBinderNumVar,
                  Bool.or_eq_true] at hbnd_full
                have hc : evalSymBool0 ρ₂ σ₂ pc.1 = evalSymBool0 ρ₁ σ₁ c := by
                  refine symBool0_mapVars_eval c renN renS symN freshS ρ₁ ρ₂ σ₁ σ₂
                    (fun y hy => hNlt y (Nat.le_trans hy (Nat.le_max_left _ _)))
                    (fun y hy => (hρ y (by rw [HVal0.usedFreeNumVar.eq_def]; simp [hnsf1, hy])).2)
                    (fun W hW => hσ W (by rw [HVal0.usedFreeStrVar.eq_def]; simp [hnsf1, hW]))
                simp only [evalSymBool0, Bool.or_eq_true, Bool.and_eq_true,
                  Bool.not_eq_true'] at hev ⊢
                rw [hc]
                rcases hev with ⟨hct, ha⟩ | ⟨hcf, hb⟩
                · refine Or.inl ⟨hct, ihs (sizeOf a) (by simp only [HVal0.ite.sizeOf_spec] at hs; omega)
                    pol φ₁ φ₂ a renN renS freshN pc.2.1 pc.2.2 ρ₁ ρ₂ σ₁ σ₂ hd (le_refl _) hrel
                    (by dsimp only [HVal0.numBinders] at hsym; omega)
                    (fun u hu => hbnd_full u (Or.inl hu)) (by omega)
                    (fun y hy => Nat.lt_of_lt_of_le (hNlt y (Nat.le_trans hy
                      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))) gc1)
                    (fun u hu => by
                      have := hρ u (by rw [HVal0.usedFreeNumVar.eq_def]; simp [hnsf1, hu])
                      dsimp only [HVal0.numBinders] at this
                      exact ⟨fun ⟨h1, h2⟩ => this.1 ⟨h1, by omega⟩, this.2⟩)
                    (fun W hW => by
                      have := hσ W (by rw [HVal0.usedFreeStrVar.eq_def]; simp [hnsf1, hW])
                      exact ⟨Nat.lt_of_lt_of_le this.1 gc2, this.2⟩) ha⟩
                · refine Or.inr ⟨hcf, ihs (sizeOf b) (by simp only [HVal0.ite.sizeOf_spec] at hs; omega)
                    pol φ₁ φ₂ b renN renS (freshN + a.numBinders) ra.2.1 ra.2.2 ρ₁ ρ₂ σ₁ σ₂
                    hd (le_refl _) hrel (by dsimp only [HVal0.numBinders] at hsym; omega)
                    (fun u hu => hbnd_full u (Or.inr hu)) (by omega)
                    (fun y hy => Nat.lt_of_lt_of_le (hNlt y (Nat.le_trans hy
                      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
                      (Nat.le_trans gc1 ga1))
                    (fun u hu => by
                      have := hρ u (by rw [HVal0.usedFreeNumVar.eq_def]; simp [hnsf1, hu])
                      dsimp only [HVal0.numBinders] at this
                      exact ⟨fun ⟨h1, h2⟩ => this.1 ⟨by omega, by omega⟩, this.2⟩)
                    (fun W hW => by
                      have := hσ W (by rw [HVal0.usedFreeStrVar.eq_def]; simp [hnsf1, hW])
                      exact ⟨by omega, this.2⟩) hb⟩
            | letNum x n body =>
                dsimp only
                by_cases hx1 : soHasFreeNumVar x φ₁ = true
                · simp [hx1, evalSymBool0, satSigmaB0] at hev
                · have hx1f : soHasFreeNumVar x φ₁ = false := Bool.eq_false_iff.mpr hx1
                  simp only [hx1f, Bool.false_eq_true, ↓reduceIte, evalSymBool0] at hev
                  set pn := n.mapVars renN renS symN freshS
                  set x' := freshN + body.numBinders
                  have gn1 : symN ≤ pn.2.1 := (symNum0_mapVars_snd_ge n renN renS symN freshS).1
                  have gn2 : freshS ≤ pn.2.2 := (symNum0_mapVars_snd_ge n renN renS symN freshS).2
                  have hbnd_full := hbnd
                  rw [adaptH0VarsCore.eq_def] at hbnd_full
                  simp only [hnsf1, Bool.false_eq_true, ↓reduceIte, HVal0.hasBinderNumVar,
                    Bool.or_eq_true, decide_eq_true_eq] at hbnd_full
                  have hx2a : φ₂.hasAnyNumVar x' = false := hbnd_full x' (Or.inl rfl)
                  have hx2f : soHasFreeNumVar x' φ₂ = false :=
                    soHasFreeNumVar_false_of_hasAnyNumVar_false _ hx2a
                  simp only [hx2f, Bool.false_eq_true, ↓reduceIte, evalSymBool0]
                  have hn : evalSymNum0 ρ₂ σ₂ pn.1 = evalSymNum0 ρ₁ σ₁ n := by
                    refine symNum0_mapVars_eval n renN renS symN freshS ρ₁ ρ₂ σ₁ σ₂
                      (fun y hy => hNlt y (Nat.le_trans hy
                        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))
                      (fun y hy => (hρ y (by rw [HVal0.usedFreeNumVar.eq_def]; simp [hnsf1, hy])).2)
                      (fun W hW => hσ W (by rw [HVal0.usedFreeStrVar.eq_def]; simp [hnsf1, hW]))
                  rw [hn]
                  have hrel' : FormulaRel (updateEnv ρ₁ x (evalSymNum0 ρ₁ σ₁ n))
                      (updateEnv ρ₂ x' (evalSymNum0 ρ₁ σ₁ n)) σ₁ σ₂ φ₁ φ₂ :=
                    formulaRel_updateNum_unused_right x' _ hx2f
                      (formulaRel_updateNum_unused_left x _ hx1f hrel)
                  exact ihs (sizeOf body) (by simp only [HVal0.letNum.sizeOf_spec] at hs; omega)
                    pol φ₁ φ₂ body (updateEnv renN x x') renS freshN pn.2.1 pn.2.2
                    (updateEnv ρ₁ x (evalSymNum0 ρ₁ σ₁ n)) (updateEnv ρ₂ x' (evalSymNum0 ρ₁ σ₁ n))
                    σ₁ σ₂ hd (le_refl _) hrel'
                    (by dsimp only [HVal0.numBinders] at hsym; omega)
                    (fun u hu => hbnd_full u (Or.inr hu)) (by omega)
                    (fun y hy => by
                      by_cases hyx : y = x
                      · subst hyx; simp only [updateEnv_same]
                        dsimp only [HVal0.numBinders] at hsym; omega
                      · simp only [updateEnv, hyx, ↓reduceIte]
                        exact Nat.lt_of_lt_of_le (hNlt y (Nat.le_trans hy
                          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))) gn1)
                    (fun u hu => by
                      by_cases hux : u = x
                      · subst hux; simp only [updateEnv_same]
                        exact ⟨fun ⟨_, h2⟩ => by omega, trivial⟩
                      · have := hρ u (by rw [HVal0.usedFreeNumVar.eq_def]; simp [hnsf1, hux, hu])
                        dsimp only [HVal0.numBinders] at this
                        have hne : renN u ≠ x' := fun heq => this.1 ⟨by omega, by omega⟩
                        simp only [updateEnv, hux, hne, ↓reduceIte]
                        exact ⟨fun ⟨h1, h2⟩ => this.1 ⟨h1, by omega⟩, this.2⟩)
                    (fun W hW => by
                      have := hσ W (by rw [HVal0.usedFreeStrVar.eq_def]; simp [hnsf1, hW])
                      exact ⟨Nat.lt_of_lt_of_le this.1 gn2, this.2⟩) hev
            | letMin x t cond body =>
                dsimp only
                by_cases hx1 : soHasFreeNumVar x φ₁ = true
                · simp [hx1, evalSymBool0, satSigmaB0] at hev
                · have hx1f : soHasFreeNumVar x φ₁ = false := Bool.eq_false_iff.mpr hx1
                  simp only [hx1f, Bool.false_eq_true, ↓reduceIte, evalSymBool0] at hev
                  set t' := numTermMapStr renS (t.mapVar renN)
                  set x' := freshN + body.numBinders
                  set pc := cond.mapVars (updateEnv renN x x') renS symN freshS
                  have gc1 : symN ≤ pc.2.1 :=
                    (symBool0_mapVars_snd_ge cond (updateEnv renN x x') renS symN freshS).1
                  have gc2 : freshS ≤ pc.2.2 :=
                    (symBool0_mapVars_snd_ge cond (updateEnv renN x x') renS symN freshS).2
                  have hbnd_full := hbnd
                  rw [adaptH0VarsCore.eq_def] at hbnd_full
                  simp only [hnsf1, Bool.false_eq_true, ↓reduceIte, HVal0.hasBinderNumVar,
                    Bool.or_eq_true, decide_eq_true_eq] at hbnd_full
                  have hx2a : φ₂.hasAnyNumVar x' = false := hbnd_full x' (Or.inl rfl)
                  have hx2f : soHasFreeNumVar x' φ₂ = false :=
                    soHasFreeNumVar_false_of_hasAnyNumVar_false _ hx2a
                  simp only [hx2f, Bool.false_eq_true, ↓reduceIte, evalSymBool0]
                  have ht1 := numTerm_eval_mapVar_free_local (numTermMapStr renS t) renN ρ₁ ρ₂ σ₂
                    (fun y hy => by
                      rw [numTermHasVar_numTermMapStr'] at hy
                      exact (hρ y (by rw [HVal0.usedFreeNumVar.eq_def]; simp [hnsf1, hy])).2)
                  have ht2 := numTerm_eval_mapStr_free t renS ρ₁ σ₁ σ₂
                    (fun W hW => (hσ W (by rw [HVal0.usedFreeStrVar.eq_def]; simp [hnsf1, hW])).2.symm)
                  have hteq : t'.eval ρ₂ σ₂ = t.eval ρ₁ σ₁ := by
                    dsimp only [t']; rw [numTermMapStr_mapVar_comm]; exact ht1.trans ht2
                  have hceq : (fun k => evalSymBool0 (updateEnv ρ₂ x' k) σ₂ pc.1) =
                      (fun k => evalSymBool0 (updateEnv ρ₁ x k) σ₁ cond) := by
                    funext k
                    refine symBool0_mapVars_eval cond (updateEnv renN x x') renS symN freshS
                      (updateEnv ρ₁ x k) (updateEnv ρ₂ x' k) σ₁ σ₂
                      (fun y hy => by
                        by_cases hyx : y = x
                        · subst hyx; simp only [updateEnv_same]
                          dsimp only [HVal0.numBinders] at hsym; omega
                        · simp only [updateEnv, hyx, ↓reduceIte]
                          exact hNlt y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _)
                            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))))
                      (fun y hy => by
                        by_cases hyx : y = x
                        · subst hyx; simp [updateEnv]
                        · have := hρ y (by rw [HVal0.usedFreeNumVar.eq_def]; simp [hnsf1, hyx, hy])
                          dsimp only [HVal0.numBinders] at this
                          have hne : renN y ≠ x' := fun heq => this.1 ⟨by omega, by omega⟩
                          simp only [updateEnv, hyx, hne, ↓reduceIte]
                          exact this.2)
                      (fun W hW => hσ W (by rw [HVal0.usedFreeStrVar.eq_def]; simp [hnsf1, hW]))
                  rw [hteq, hceq]
                  have hrel' : FormulaRel (updateEnv ρ₁ x (firstIdx0 (t.eval ρ₁ σ₁)
                        (fun k => evalSymBool0 (updateEnv ρ₁ x k) σ₁ cond)))
                      (updateEnv ρ₂ x' (firstIdx0 (t.eval ρ₁ σ₁)
                        (fun k => evalSymBool0 (updateEnv ρ₁ x k) σ₁ cond))) σ₁ σ₂ φ₁ φ₂ :=
                    formulaRel_updateNum_unused_right x' _ hx2f
                      (formulaRel_updateNum_unused_left x _ hx1f hrel)
                  exact ihs (sizeOf body) (by simp only [HVal0.letMin.sizeOf_spec] at hs; omega)
                    pol φ₁ φ₂ body (updateEnv renN x x') renS freshN pc.2.1 pc.2.2 _ _ σ₁ σ₂
                    hd (le_refl _) hrel' (by dsimp only [HVal0.numBinders] at hsym; omega)
                    (fun u hu => hbnd_full u (Or.inr hu)) (by omega)
                    (fun y hy => by
                      by_cases hyx : y = x
                      · subst hyx; simp only [updateEnv_same]
                        dsimp only [HVal0.numBinders] at hsym; omega
                      · simp only [updateEnv, hyx, ↓reduceIte]
                        exact Nat.lt_of_lt_of_le (hNlt y (Nat.le_trans hy (Nat.le_trans
                          (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _)
                            (Nat.le_max_right _ _))))) gc1)
                    (fun u hu => by
                      by_cases hux : u = x
                      · subst hux; simp only [updateEnv_same]
                        exact ⟨fun ⟨_, h2⟩ => by omega, trivial⟩
                      · have := hρ u (by rw [HVal0.usedFreeNumVar.eq_def]; simp [hnsf1, hux, hu])
                        dsimp only [HVal0.numBinders] at this
                        have hne : renN u ≠ x' := fun heq => this.1 ⟨by omega, by omega⟩
                        simp only [updateEnv, hux, hne, ↓reduceIte]
                        exact ⟨fun ⟨h1, h2⟩ => this.1 ⟨h1, by omega⟩, this.2⟩)
                    (fun W hW => by
                      have := hσ W (by rw [HVal0.usedFreeStrVar.eq_def]; simp [hnsf1, hW])
                      exact ⟨Nat.lt_of_lt_of_le this.1 gc2, this.2⟩) hev
            | letStr Z g body =>
                dsimp only
                by_cases hZ1 : φ₁.hasFreeStrVar Z = true
                · simp [hZ1, evalSymBool0, satSigmaB0] at hev
                · have hZ1f : φ₁.hasFreeStrVar Z = false := Bool.eq_false_iff.mpr hZ1
                  simp only [hZ1f, Bool.false_eq_true, ↓reduceIte, evalSymBool0] at hev
                  set pg := g.mapVars renN renS symN freshS
                  set Z' := pg.2.2
                  have gg1 : symN ≤ pg.2.1 := (symStr0_mapVars_snd_ge g renN renS symN freshS).1
                  have gg2 : freshS ≤ pg.2.2 := (symStr0_mapVars_snd_ge g renN renS symN freshS).2
                  have hbnd_full := hbnd
                  rw [adaptH0VarsCore.eq_def] at hbnd_full
                  simp only [hnsf1, Bool.false_eq_true, ↓reduceIte] at hbnd_full
                  have hZ2f : φ₂.hasFreeStrVar Z' = false := by
                    apply SOFormula.hasFreeStrVar_false_of_hasStrVar_false
                    exact SOFormula.hasStrVar_of_gt φ₂
                      (Nat.lt_of_le_of_lt (soMaxStrVar_le_strCap φ₂) (by omega))
                  simp only [hZ2f, Bool.false_eq_true, ↓reduceIte, evalSymBool0]
                  have hg : evalSymStr0 ρ₂ σ₂ pg.1 = evalSymStr0 ρ₁ σ₁ g := by
                    refine symStr0_mapVars_eval g renN renS symN freshS ρ₁ ρ₂ σ₁ σ₂
                      (fun y hy => hNlt y (Nat.le_trans hy (Nat.le_max_left _ _)))
                      (fun y hy => (hρ y (by rw [HVal0.usedFreeNumVar.eq_def]; simp [hnsf1, hy])).2)
                      (fun W hW => hσ W (by rw [HVal0.usedFreeStrVar.eq_def]; simp [hnsf1, hW]))
                  rw [hg]
                  have hrel' : FormulaRel ρ₁ ρ₂ (updateEnv σ₁ Z (evalSymStr0 ρ₁ σ₁ g))
                      (updateEnv σ₂ Z' (evalSymStr0 ρ₁ σ₁ g)) φ₁ φ₂ :=
                    formulaRel_updateStr_unused_right Z' _ hZ2f
                      (formulaRel_updateStr_unused_left Z _ hZ1f hrel)
                  exact ihs (sizeOf body) (by simp only [HVal0.letStr.sizeOf_spec] at hs; omega)
                    pol φ₁ φ₂ body renN (updateEnv renS Z Z') freshN pg.2.1 (Z' + 1)
                    ρ₁ ρ₂ _ _ hd (le_refl _) hrel'
                    (by dsimp only [HVal0.numBinders] at hsym; omega) hbnd_full (by omega)
                    (fun y hy => Nat.lt_of_lt_of_le (hNlt y (Nat.le_trans hy (Nat.le_max_right _ _))) gg1)
                    (fun u hu => hρ u (by rw [HVal0.usedFreeNumVar.eq_def]; simp [hnsf1, hu]))
                    (fun W hW => by
                      by_cases hWZ : W = Z
                      · subst hWZ; simp only [updateEnv_same]
                        exact ⟨Nat.lt_succ_self _, trivial⟩
                      · have := hσ W (by rw [HVal0.usedFreeStrVar.eq_def]; simp [hnsf1, hWZ, hW])
                        have hne : renS W ≠ Z' := by omega
                        simp only [updateEnv, hWZ, hne, ↓reduceIte]
                        exact ⟨by omega, this.2⟩) hev
            | unit =>
                cases φ₁ with
                | neg ψ₁ => exact False.elim (hneg ⟨ψ₁, rfl⟩)
                | _ => cases pol <;> simp [evalSymBool0, satSigmaB0] at hev
            | pair ha hb =>
                cases φ₁ with
                | neg ψ₁ => exact False.elim (hneg ⟨ψ₁, rfl⟩)
                | and a₁ b₁ =>
                    cases φ₂ with
                    | and a₂ b₂ =>
                        dsimp only [FormulaRel] at hrel
                        dsimp only
                        set ra := adaptH0VarsCore a₁ a₂ renN renS freshN symN freshS ha
                        set rb := adaptH0VarsCore b₁ b₂ renN renS (freshN + ha.numBinders) ra.2.1 ra.2.2 hb
                        have ga1 : symN ≤ ra.2.1 :=
                          (adaptH0VarsCore_snd_ge a₁ a₂ renN renS freshN symN freshS ha).1
                        have ga2 : freshS ≤ ra.2.2 :=
                          (adaptH0VarsCore_snd_ge a₁ a₂ renN renS freshN symN freshS ha).2
                        have hbnd_full := hbnd
                        rw [adaptH0VarsCore.eq_def] at hbnd_full
                        simp only [hnsf1, Bool.false_eq_true, ↓reduceIte, HVal0.hasBinderNumVar,
                          Bool.or_eq_true] at hbnd_full
                        have hba : ∀ u, ra.1.hasBinderNumVar u = true → a₂.hasAnyNumVar u = false := by
                          intro u hu
                          have hu' := hbnd_full u (Or.inl hu)
                          simp only [SOFormula.hasAnyNumVar, Bool.or_eq_false_iff] at hu'; exact hu'.1
                        have hbb : ∀ u, rb.1.hasBinderNumVar u = true → b₂.hasAnyNumVar u = false := by
                          intro u hu
                          have hu' := hbnd_full u (Or.inr hu)
                          simp only [SOFormula.hasAnyNumVar, Bool.or_eq_false_iff] at hu'; exact hu'.2
                        have hca : a₂.strCap < freshS :=
                          Nat.lt_of_le_of_lt (soStrCap_bin_left a₂ b₂) hcap
                        have hcb : b₂.strCap < ra.2.2 :=
                          Nat.lt_of_le_of_lt (soStrCap_bin_right a₂ b₂) (Nat.lt_of_lt_of_le hcap ga2)
                        have iha := fun he => ihd a₁.astDepth (by dsimp only [SOFormula.astDepth] at hd; omega)
                          (sizeOf ha) pol a₁ a₂ ha renN renS freshN symN freshS ρ₁ ρ₂ σ₁ σ₂
                          (le_refl _) (le_refl _) hrel.1 (by dsimp only [HVal0.numBinders] at hsym; omega)
                          hba hca (fun y hy => hNlt y (Nat.le_trans hy (Nat.le_max_left _ _)))
                          (fun u hu => by
                            have := hρ u (by rw [HVal0.usedFreeNumVar.eq_def]; simp [hnsf1, hu])
                            dsimp only [HVal0.numBinders] at this
                            exact ⟨fun ⟨h1, h2⟩ => this.1 ⟨h1, by omega⟩, this.2⟩)
                          (fun W hW => hσ W (by rw [HVal0.usedFreeStrVar.eq_def]; simp [hnsf1, hW])) he
                        have ihb := fun he => ihd b₁.astDepth (by dsimp only [SOFormula.astDepth] at hd; omega)
                          (sizeOf hb) pol b₁ b₂ hb renN renS (freshN + ha.numBinders) ra.2.1 ra.2.2
                          ρ₁ ρ₂ σ₁ σ₂ (le_refl _) (le_refl _) hrel.2
                          (by dsimp only [HVal0.numBinders] at hsym; omega) hbb hcb
                          (fun y hy => Nat.lt_of_lt_of_le (hNlt y (Nat.le_trans hy (Nat.le_max_right _ _)))
                            ga1)
                          (fun u hu => by
                            have := hρ u (by rw [HVal0.usedFreeNumVar.eq_def]; simp [hnsf1, hu])
                            dsimp only [HVal0.numBinders] at this
                            exact ⟨fun ⟨h1, h2⟩ => this.1 ⟨by omega, by omega⟩, this.2⟩)
                          (fun W hW => by
                            have := hσ W (by rw [HVal0.usedFreeStrVar.eq_def]; simp [hnsf1, hW])
                            exact ⟨by omega, this.2⟩) he
                        cases pol <;> simp only [evalSymBool0, Bool.and_eq_true, Bool.or_eq_true] at hev ⊢
                        · exact hev.imp iha ihb
                        · exact ⟨iha hev.1, ihb hev.2⟩
                    | _ => exact False.elim hrel
                | or a₁ b₁ =>
                    cases φ₂ with
                    | or a₂ b₂ =>
                        dsimp only [FormulaRel] at hrel
                        dsimp only
                        set ra := adaptH0VarsCore a₁ a₂ renN renS freshN symN freshS ha
                        set rb := adaptH0VarsCore b₁ b₂ renN renS (freshN + ha.numBinders) ra.2.1 ra.2.2 hb
                        have ga1 : symN ≤ ra.2.1 :=
                          (adaptH0VarsCore_snd_ge a₁ a₂ renN renS freshN symN freshS ha).1
                        have ga2 : freshS ≤ ra.2.2 :=
                          (adaptH0VarsCore_snd_ge a₁ a₂ renN renS freshN symN freshS ha).2
                        have hbnd_full := hbnd
                        rw [adaptH0VarsCore.eq_def] at hbnd_full
                        simp only [hnsf1, Bool.false_eq_true, ↓reduceIte, HVal0.hasBinderNumVar,
                          Bool.or_eq_true] at hbnd_full
                        have hba : ∀ u, ra.1.hasBinderNumVar u = true → a₂.hasAnyNumVar u = false := by
                          intro u hu
                          have hu' := hbnd_full u (Or.inl hu)
                          simp only [SOFormula.hasAnyNumVar, Bool.or_eq_false_iff] at hu'; exact hu'.1
                        have hbb : ∀ u, rb.1.hasBinderNumVar u = true → b₂.hasAnyNumVar u = false := by
                          intro u hu
                          have hu' := hbnd_full u (Or.inr hu)
                          simp only [SOFormula.hasAnyNumVar, Bool.or_eq_false_iff] at hu'; exact hu'.2
                        have hca : a₂.strCap < freshS :=
                          Nat.lt_of_le_of_lt (soStrCap_bin_left a₂ b₂) hcap
                        have hcb : b₂.strCap < ra.2.2 :=
                          Nat.lt_of_le_of_lt (soStrCap_bin_right a₂ b₂) (Nat.lt_of_lt_of_le hcap ga2)
                        have iha := fun he => ihd a₁.astDepth (by dsimp only [SOFormula.astDepth] at hd; omega)
                          (sizeOf ha) pol a₁ a₂ ha renN renS freshN symN freshS ρ₁ ρ₂ σ₁ σ₂
                          (le_refl _) (le_refl _) hrel.1 (by dsimp only [HVal0.numBinders] at hsym; omega)
                          hba hca (fun y hy => hNlt y (Nat.le_trans hy (Nat.le_max_left _ _)))
                          (fun u hu => by
                            have := hρ u (by rw [HVal0.usedFreeNumVar.eq_def]; simp [hnsf1, hu])
                            dsimp only [HVal0.numBinders] at this
                            exact ⟨fun ⟨h1, h2⟩ => this.1 ⟨h1, by omega⟩, this.2⟩)
                          (fun W hW => hσ W (by rw [HVal0.usedFreeStrVar.eq_def]; simp [hnsf1, hW])) he
                        have ihb := fun he => ihd b₁.astDepth (by dsimp only [SOFormula.astDepth] at hd; omega)
                          (sizeOf hb) pol b₁ b₂ hb renN renS (freshN + ha.numBinders) ra.2.1 ra.2.2
                          ρ₁ ρ₂ σ₁ σ₂ (le_refl _) (le_refl _) hrel.2
                          (by dsimp only [HVal0.numBinders] at hsym; omega) hbb hcb
                          (fun y hy => Nat.lt_of_lt_of_le (hNlt y (Nat.le_trans hy (Nat.le_max_right _ _)))
                            ga1)
                          (fun u hu => by
                            have := hρ u (by rw [HVal0.usedFreeNumVar.eq_def]; simp [hnsf1, hu])
                            dsimp only [HVal0.numBinders] at this
                            exact ⟨fun ⟨h1, h2⟩ => this.1 ⟨by omega, by omega⟩, this.2⟩)
                          (fun W hW => by
                            have := hσ W (by rw [HVal0.usedFreeStrVar.eq_def]; simp [hnsf1, hW])
                            exact ⟨by omega, this.2⟩) he
                        cases pol <;> simp only [evalSymBool0, Bool.and_eq_true, Bool.or_eq_true] at hev ⊢
                        · exact ⟨iha hev.1, ihb hev.2⟩
                        · exact hev.imp iha ihb
                    | _ => exact False.elim hrel
                | imp a₁ b₁ =>
                    cases φ₂ with
                    | imp a₂ b₂ =>
                        dsimp only [FormulaRel] at hrel
                        dsimp only
                        set ra := adaptH0VarsCore a₁ a₂ renN renS freshN symN freshS ha
                        set rb := adaptH0VarsCore b₁ b₂ renN renS (freshN + ha.numBinders) ra.2.1 ra.2.2 hb
                        have ga1 : symN ≤ ra.2.1 :=
                          (adaptH0VarsCore_snd_ge a₁ a₂ renN renS freshN symN freshS ha).1
                        have ga2 : freshS ≤ ra.2.2 :=
                          (adaptH0VarsCore_snd_ge a₁ a₂ renN renS freshN symN freshS ha).2
                        have hbnd_full := hbnd
                        rw [adaptH0VarsCore.eq_def] at hbnd_full
                        simp only [hnsf1, Bool.false_eq_true, ↓reduceIte, HVal0.hasBinderNumVar,
                          Bool.or_eq_true] at hbnd_full
                        have hba : ∀ u, ra.1.hasBinderNumVar u = true → a₂.hasAnyNumVar u = false := by
                          intro u hu
                          have hu' := hbnd_full u (Or.inl hu)
                          simp only [SOFormula.hasAnyNumVar, Bool.or_eq_false_iff] at hu'; exact hu'.1
                        have hbb : ∀ u, rb.1.hasBinderNumVar u = true → b₂.hasAnyNumVar u = false := by
                          intro u hu
                          have hu' := hbnd_full u (Or.inr hu)
                          simp only [SOFormula.hasAnyNumVar, Bool.or_eq_false_iff] at hu'; exact hu'.2
                        have hca : a₂.strCap < freshS :=
                          Nat.lt_of_le_of_lt (soStrCap_bin_left a₂ b₂) hcap
                        have hcb : b₂.strCap < ra.2.2 :=
                          Nat.lt_of_le_of_lt (soStrCap_bin_right a₂ b₂) (Nat.lt_of_lt_of_le hcap ga2)
                        have iha := fun p he => ihd a₁.astDepth
                          (by dsimp only [SOFormula.astDepth] at hd; omega)
                          (sizeOf ha) p a₁ a₂ ha renN renS freshN symN freshS ρ₁ ρ₂ σ₁ σ₂
                          (le_refl _) (le_refl _) hrel.1 (by dsimp only [HVal0.numBinders] at hsym; omega)
                          hba hca (fun y hy => hNlt y (Nat.le_trans hy (Nat.le_max_left _ _)))
                          (fun u hu => by
                            have := hρ u (by rw [HVal0.usedFreeNumVar.eq_def]; simp [hnsf1, hu])
                            dsimp only [HVal0.numBinders] at this
                            exact ⟨fun ⟨h1, h2⟩ => this.1 ⟨h1, by omega⟩, this.2⟩)
                          (fun W hW => hσ W (by rw [HVal0.usedFreeStrVar.eq_def]; simp [hnsf1, hW])) he
                        have ihb := fun p he => ihd b₁.astDepth
                          (by dsimp only [SOFormula.astDepth] at hd; omega)
                          (sizeOf hb) p b₁ b₂ hb renN renS (freshN + ha.numBinders) ra.2.1 ra.2.2
                          ρ₁ ρ₂ σ₁ σ₂ (le_refl _) (le_refl _) hrel.2
                          (by dsimp only [HVal0.numBinders] at hsym; omega) hbb hcb
                          (fun y hy => Nat.lt_of_lt_of_le (hNlt y (Nat.le_trans hy (Nat.le_max_right _ _)))
                            ga1)
                          (fun u hu => by
                            have := hρ u (by rw [HVal0.usedFreeNumVar.eq_def]; simp [hnsf1, hu])
                            dsimp only [HVal0.numBinders] at this
                            exact ⟨fun ⟨h1, h2⟩ => this.1 ⟨by omega, by omega⟩, this.2⟩)
                          (fun W hW => by
                            have := hσ W (by rw [HVal0.usedFreeStrVar.eq_def]; simp [hnsf1, hW])
                            exact ⟨by omega, this.2⟩) he
                        cases pol <;> simp only [evalSymBool0, Bool.and_eq_true, Bool.or_eq_true] at hev ⊢
                        · exact ⟨iha true hev.1, ihb false hev.2⟩
                        · exact hev.imp (iha false) (ihb true)
                    | _ => exact False.elim hrel
                | _ => cases pol <;> simp [evalSymBool0, satSigmaB0] at hev
            | num n r =>
                cases φ₁ with
                | neg ψ₁ => exact False.elim (hneg ⟨ψ₁, rfl⟩)
                | bAll x₁ b₁ ψ₁ =>
                    cases φ₂ with
                    | bAll x₂ b₂ ψ₂ =>
                        cases pol with
                        | true => simp [evalSymBool0, satSigmaB0] at hev
                        | false =>
                            dsimp only [FormulaRel] at hrel
                            dsimp only
                            set pn := n.mapVars renN renS symN freshS
                            set v₁ := max x₁ (max ψ₁.maxNumVar r.maxVar) + 1
                            set v₂ := max x₂ (max ψ₂.maxNumVar (max freshN symN)) + 1
                            set φ₁' := ψ₁.substNum x₁ (.var v₁)
                            set φ₂' := ψ₂.substNum x₂ (.var v₂)
                            set rr := adaptH0VarsCore φ₁' φ₂' renN renS freshN pn.2.1 pn.2.2 r
                            set vChk := max x₂ (max ψ₂.maxNumVar rr.1.maxVar) + 1
                            set φ₂Chk := ψ₂.substNum x₂ (.var vChk)
                            have gn1 : symN ≤ pn.2.1 := (symNum0_mapVars_snd_ge n renN renS symN freshS).1
                            have gn2 : freshS ≤ pn.2.2 := (symNum0_mapVars_snd_ge n renN renS symN freshS).2
                            have hbnd_full := hbnd
                            rw [adaptH0VarsCore.eq_def] at hbnd_full
                            simp only [hnsf1, Bool.false_eq_true, ↓reduceIte,
                              HVal0.hasBinderNumVar] at hbnd_full
                            have hrr_range := adaptH0VarsCore_binderNum_range φ₁' φ₂' renN renS
                              freshN pn.2.1 pn.2.2 r
                            have hB_le : rr.1.binderBound ≤ freshN + r.numBinders :=
                              hVal0_binderBound_le fun u hu => (hrr_range u hu).2
                            dsimp only [HVal0.numBinders] at hsym
                            have hshape : SameNumShape rr.1.binderBound φ₂' φ₂Chk :=
                              sameNumShape_bQuant_substNum_var true le_rfl
                                (sameNumShape_refl rr.1.binderBound (.bAll x₂ b₂ ψ₂))
                                (by omega)
                                (Nat.le_trans (hVal0_binderBound_le_maxVar_succ rr.1) (by omega))
                                (Or.inr ⟨by omega, by omega⟩)
                            have hcongr := adaptH0VarsCore_congr_shape_right φ₁' φ₂' φ₂Chk
                              renN renS freshN pn.2.1 pn.2.2 r rr.1.binderBound
                              (by omega) (by omega)
                              (fun u hu => hVal0_hasBinderNumVar_lt_binderBound hu) hshape
                            have heq_rr : (adaptH0VarsCore φ₁' φ₂Chk renN renS freshN pn.2.1 pn.2.2 r).1 = rr.1 :=
                              congrArg Prod.fst hcongr.symm
                            have hn_eval : evalSymNum0 ρ₂ σ₂ pn.1 = evalSymNum0 ρ₁ σ₁ n :=
                              symNum0_mapVars_eval n renN renS symN freshS ρ₁ ρ₂ σ₁ σ₂
                                (fun y hy => hNlt y (Nat.le_trans hy (Nat.le_max_left _ _)))
                                (fun y hy => (hρ y (by rw [HVal0.usedFreeNumVar.eq_def]; simp [hnsf1, hy])).2)
                                (fun W hW => hσ W (by rw [HVal0.usedFreeStrVar.eq_def]; simp [hnsf1, hW]))
                            simp only [evalSymBool0, Bool.and_eq_true, decide_eq_true_eq] at hev ⊢
                            rw [hn_eval]
                            refine ⟨by dsimp only [evalSymNum0]; rw [← hrel.1]; exact hev.1, ?_⟩
                            have hrel_chk : FormulaRel
                                (updateEnv ρ₁ v₁ (evalSymNum0 ρ₁ σ₁ n))
                                (updateEnv ρ₂ vChk (evalSymNum0 ρ₁ σ₁ n)) σ₁ σ₂ φ₁' φ₂Chk :=
                              formulaRel_substNum_var_both (by omega) (by omega) (hrel.2 (evalSymNum0 ρ₁ σ₁ n))
                            have hbnd_chk : ∀ u, (adaptH0VarsCore φ₁' φ₂Chk renN renS freshN
                                pn.2.1 pn.2.2 r).1.hasBinderNumVar u = true →
                                φ₂Chk.hasAnyNumVar u = false := by
                              intro u hu
                              rw [heq_rr] at hu
                              have hu_bnd : u < vChk :=
                                Nat.lt_of_le_of_lt (hVal0_hasBinderNumVar_le_maxVar hu) (by omega)
                              have hu_bAll := hbnd_full u (by dsimp only [rr] at hu; exact hu)
                              exact soHasAnyNumVar_substNum_var hu_bnd ψ₂
                                (soHasAnyNumVar_bAll_elim hu_bAll).2.2
                            have hcap' : φ₂Chk.strCap < pn.2.2 :=
                              Nat.lt_of_le_of_lt
                                (Nat.le_trans (soStrCap_substNum_var_child_le x₂ vChk ψ₂)
                                  (by dsimp only [SOFormula.strCap, SOFormula.maxStrVar,
                                        SOFormula.bAllCount, SOFormula.strQuantCount]; omega))
                                (Nat.lt_of_lt_of_le hcap gn2)
                            have hNlt' : ∀ y ≤ r.maxVar, renN y < pn.2.1 := fun y hy =>
                              Nat.lt_of_lt_of_le (hNlt y (Nat.le_trans hy (Nat.le_max_right _ _))) gn1
                            have hsame_sub : SameStrBinders φ₁' φ₂' :=
                              formulaRel_sameStrBinders (formulaRel_substNum_var_both
                                (by omega) (by omega) (hrel.2 (evalSymNum0 ρ₁ σ₁ n)))
                            have hρ' : ∀ u, r.usedFreeNumVar φ₁' u = true →
                                ¬ (freshN ≤ renN u ∧ renN u < freshN + r.numBinders) ∧
                                  updateEnv ρ₂ vChk (evalSymNum0 ρ₁ σ₁ n) (renN u) =
                                    updateEnv ρ₁ v₁ (evalSymNum0 ρ₁ σ₁ n) u := by
                              intro u hu
                              have hu_max : u ≤ r.maxVar :=
                                usedFreeNumVar_le_maxVar (φ := φ₁') hu
                              have hu_orig : r.usedFreeNumVar
                                  (ψ₁.substNum x₁ (.var (ψ₁.maxNumVar + 1))) u = true :=
                                usedFreeNumVar_substNum_var_irrel x₁ x₁ v₁ (ψ₁.maxNumVar + 1) u ψ₁ r hu
                              have horig := hρ u (by
                                rw [HVal0.usedFreeNumVar.eq_def]
                                simp only [hnsf1, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
                                exact Or.inr hu_orig)
                              have hren_le : renN u ≤ rr.1.maxVar :=
                                adaptH0VarsCore_usedFreeNumVar_le φ₁' φ₂' renN renS freshN
                                  pn.2.1 pn.2.2 r u hsame_sub hu
                              have hne1 : u ≠ v₁ := Nat.ne_of_lt (by omega)
                              have hne2 : renN u ≠ vChk := Nat.ne_of_lt (by omega)
                              simp only [updateEnv, hne1, hne2, ↓reduceIte]
                              exact horig
                            have hσ' : ∀ W, r.usedFreeStrVar φ₁' W = true →
                                renS W < pn.2.2 ∧ σ₂ (renS W) = σ₁ W := by
                              intro W hW
                              have := hσ W (by
                                rw [HVal0.usedFreeStrVar.eq_def]
                                simp only [hnsf1, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
                                exact Or.inr hW)
                              exact ⟨Nat.lt_of_lt_of_le this.1 gn2, this.2⟩
                            rw [← heq_rr]
                            exact ihd φ₁'.astDepth
                              (by simp only [φ₁', astDepth_substNum']; dsimp only [SOFormula.astDepth] at hd; omega)
                              (sizeOf r) false φ₁' φ₂Chk r renN renS freshN pn.2.1 pn.2.2
                              (updateEnv ρ₁ v₁ (evalSymNum0 ρ₁ σ₁ n))
                              (updateEnv ρ₂ vChk (evalSymNum0 ρ₁ σ₁ n)) σ₁ σ₂
                              (le_refl _) (le_refl _) hrel_chk (by omega) hbnd_chk hcap' hNlt' hρ' hσ' hev.2
                    | _ => exact False.elim hrel
                | bEx x₁ b₁ ψ₁ =>
                    cases φ₂ with
                    | bEx x₂ b₂ ψ₂ =>
                        cases pol with
                        | false => simp [evalSymBool0, satSigmaB0] at hev
                        | true =>
                            dsimp only [FormulaRel] at hrel
                            dsimp only
                            set pn := n.mapVars renN renS symN freshS
                            set v₁ := max x₁ (max ψ₁.maxNumVar r.maxVar) + 1
                            set v₂ := max x₂ (max ψ₂.maxNumVar (max freshN symN)) + 1
                            set φ₁' := ψ₁.substNum x₁ (.var v₁)
                            set φ₂' := ψ₂.substNum x₂ (.var v₂)
                            set rr := adaptH0VarsCore φ₁' φ₂' renN renS freshN pn.2.1 pn.2.2 r
                            set vChk := max x₂ (max ψ₂.maxNumVar rr.1.maxVar) + 1
                            set φ₂Chk := ψ₂.substNum x₂ (.var vChk)
                            have gn1 : symN ≤ pn.2.1 := (symNum0_mapVars_snd_ge n renN renS symN freshS).1
                            have gn2 : freshS ≤ pn.2.2 := (symNum0_mapVars_snd_ge n renN renS symN freshS).2
                            have hbnd_full := hbnd
                            rw [adaptH0VarsCore.eq_def] at hbnd_full
                            simp only [hnsf1, Bool.false_eq_true, ↓reduceIte,
                              HVal0.hasBinderNumVar] at hbnd_full
                            have hrr_range := adaptH0VarsCore_binderNum_range φ₁' φ₂' renN renS
                              freshN pn.2.1 pn.2.2 r
                            have hB_le : rr.1.binderBound ≤ freshN + r.numBinders :=
                              hVal0_binderBound_le fun u hu => (hrr_range u hu).2
                            dsimp only [HVal0.numBinders] at hsym
                            have hshape : SameNumShape rr.1.binderBound φ₂' φ₂Chk :=
                              sameNumShape_bQuant_substNum_var false le_rfl
                                (sameNumShape_refl rr.1.binderBound (.bEx x₂ b₂ ψ₂))
                                (by omega)
                                (Nat.le_trans (hVal0_binderBound_le_maxVar_succ rr.1) (by omega))
                                (Or.inr ⟨by omega, by omega⟩)
                            have hcongr := adaptH0VarsCore_congr_shape_right φ₁' φ₂' φ₂Chk
                              renN renS freshN pn.2.1 pn.2.2 r rr.1.binderBound
                              (by omega) (by omega)
                              (fun u hu => hVal0_hasBinderNumVar_lt_binderBound hu) hshape
                            have heq_rr : (adaptH0VarsCore φ₁' φ₂Chk renN renS freshN pn.2.1 pn.2.2 r).1 = rr.1 :=
                              congrArg Prod.fst hcongr.symm
                            have hn_eval : evalSymNum0 ρ₂ σ₂ pn.1 = evalSymNum0 ρ₁ σ₁ n :=
                              symNum0_mapVars_eval n renN renS symN freshS ρ₁ ρ₂ σ₁ σ₂
                                (fun y hy => hNlt y (Nat.le_trans hy (Nat.le_max_left _ _)))
                                (fun y hy => (hρ y (by rw [HVal0.usedFreeNumVar.eq_def]; simp [hnsf1, hy])).2)
                                (fun W hW => hσ W (by rw [HVal0.usedFreeStrVar.eq_def]; simp [hnsf1, hW]))
                            simp only [evalSymBool0, Bool.and_eq_true, decide_eq_true_eq] at hev ⊢
                            rw [hn_eval]
                            refine ⟨by dsimp only [evalSymNum0]; rw [← hrel.1]; exact hev.1, ?_⟩
                            have hrel_chk : FormulaRel
                                (updateEnv ρ₁ v₁ (evalSymNum0 ρ₁ σ₁ n))
                                (updateEnv ρ₂ vChk (evalSymNum0 ρ₁ σ₁ n)) σ₁ σ₂ φ₁' φ₂Chk :=
                              formulaRel_substNum_var_both (by omega) (by omega) (hrel.2 (evalSymNum0 ρ₁ σ₁ n))
                            have hbnd_chk : ∀ u, (adaptH0VarsCore φ₁' φ₂Chk renN renS freshN
                                pn.2.1 pn.2.2 r).1.hasBinderNumVar u = true →
                                φ₂Chk.hasAnyNumVar u = false := by
                              intro u hu
                              rw [heq_rr] at hu
                              have hu_bnd : u < vChk :=
                                Nat.lt_of_le_of_lt (hVal0_hasBinderNumVar_le_maxVar hu) (by omega)
                              have hu_bEx := hbnd_full u (by dsimp only [rr] at hu; exact hu)
                              exact soHasAnyNumVar_substNum_var hu_bnd ψ₂
                                (soHasAnyNumVar_bEx_elim hu_bEx).2.2
                            have hcap' : φ₂Chk.strCap < pn.2.2 :=
                              Nat.lt_of_le_of_lt
                                (Nat.le_trans (soStrCap_substNum_var_child_le x₂ vChk ψ₂)
                                  (by dsimp only [SOFormula.strCap, SOFormula.maxStrVar,
                                        SOFormula.bAllCount, SOFormula.strQuantCount]; omega))
                                (Nat.lt_of_lt_of_le hcap gn2)
                            have hNlt' : ∀ y ≤ r.maxVar, renN y < pn.2.1 := fun y hy =>
                              Nat.lt_of_lt_of_le (hNlt y (Nat.le_trans hy (Nat.le_max_right _ _))) gn1
                            have hsame_sub : SameStrBinders φ₁' φ₂' :=
                              formulaRel_sameStrBinders (formulaRel_substNum_var_both
                                (by omega) (by omega) (hrel.2 (evalSymNum0 ρ₁ σ₁ n)))
                            have hρ' : ∀ u, r.usedFreeNumVar φ₁' u = true →
                                ¬ (freshN ≤ renN u ∧ renN u < freshN + r.numBinders) ∧
                                  updateEnv ρ₂ vChk (evalSymNum0 ρ₁ σ₁ n) (renN u) =
                                    updateEnv ρ₁ v₁ (evalSymNum0 ρ₁ σ₁ n) u := by
                              intro u hu
                              have hu_max : u ≤ r.maxVar :=
                                usedFreeNumVar_le_maxVar (φ := φ₁') hu
                              have hu_orig : r.usedFreeNumVar
                                  (ψ₁.substNum x₁ (.var (ψ₁.maxNumVar + 1))) u = true :=
                                usedFreeNumVar_substNum_var_irrel x₁ x₁ v₁ (ψ₁.maxNumVar + 1) u ψ₁ r hu
                              have horig := hρ u (by
                                rw [HVal0.usedFreeNumVar.eq_def]
                                simp only [hnsf1, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
                                exact Or.inr hu_orig)
                              have hren_le : renN u ≤ rr.1.maxVar :=
                                adaptH0VarsCore_usedFreeNumVar_le φ₁' φ₂' renN renS freshN
                                  pn.2.1 pn.2.2 r u hsame_sub hu
                              have hne1 : u ≠ v₁ := Nat.ne_of_lt (by omega)
                              have hne2 : renN u ≠ vChk := Nat.ne_of_lt (by omega)
                              simp only [updateEnv, hne1, hne2, ↓reduceIte]
                              exact horig
                            have hσ' : ∀ W, r.usedFreeStrVar φ₁' W = true →
                                renS W < pn.2.2 ∧ σ₂ (renS W) = σ₁ W := by
                              intro W hW
                              have := hσ W (by
                                rw [HVal0.usedFreeStrVar.eq_def]
                                simp only [hnsf1, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
                                exact Or.inr hW)
                              exact ⟨Nat.lt_of_lt_of_le this.1 gn2, this.2⟩
                            rw [← heq_rr]
                            exact ihd φ₁'.astDepth
                              (by simp only [φ₁', astDepth_substNum']; dsimp only [SOFormula.astDepth] at hd; omega)
                              (sizeOf r) true φ₁' φ₂Chk r renN renS freshN pn.2.1 pn.2.2
                              (updateEnv ρ₁ v₁ (evalSymNum0 ρ₁ σ₁ n))
                              (updateEnv ρ₂ vChk (evalSymNum0 ρ₁ σ₁ n)) σ₁ σ₂
                              (le_refl _) (le_refl _) hrel_chk (by omega) hbnd_chk hcap' hNlt' hρ' hσ' hev.2
                    | _ => exact False.elim hrel
                | _ => cases pol <;> simp [evalSymBool0, satSigmaB0] at hev
            | str g r =>
                cases φ₁ with
                | neg ψ₁ => exact False.elim (hneg ⟨ψ₁, rfl⟩)
                | exStr X₁ t₁ ψ₁ =>
                    cases φ₂ with
                    | exStr X₂ t₂ ψ₂ =>
                        cases pol with
                        | false => simp [evalSymBool0, satSigmaB0] at hev
                        | true =>
                            dsimp only [FormulaRel] at hrel
                            dsimp only
                            set Z' := freshS
                            set pg := g.mapVars renN renS symN (Z' + 1)
                            let renS' : Nat → Nat := fun W =>
                              if W = X₁ then X₂ else if renS W = X₂ then Z' else renS W
                            have gg1 : symN ≤ pg.2.1 :=
                              (symStr0_mapVars_snd_ge g renN renS symN (Z' + 1)).1
                            have gg2 : Z' + 1 ≤ pg.2.2 :=
                              (symStr0_mapVars_snd_ge g renN renS symN (Z' + 1)).2
                            have hbnd_full := hbnd
                            rw [adaptH0VarsCore.eq_def] at hbnd_full
                            simp only [hnsf1, Bool.false_eq_true, ↓reduceIte,
                              HVal0.hasBinderNumVar] at hbnd_full
                            have hZ2f : (SOFormula.exStr X₂ t₂ ψ₂).hasFreeStrVar Z' = false := by
                              apply SOFormula.hasFreeStrVar_false_of_hasStrVar_false
                              exact SOFormula.hasStrVar_of_gt _
                                (Nat.lt_of_le_of_lt (soMaxStrVar_le_strCap _) hcap)
                            have hX2_lt : X₂ < Z' := by
                              have h1 : X₂ ≤ (SOFormula.exStr X₂ t₂ ψ₂).maxStrVar := by
                                dsimp only [SOFormula.maxStrVar]; omega
                              exact Nat.lt_of_le_of_lt (Nat.le_trans h1 (soMaxStrVar_le_strCap _)) hcap
                            have hg_eval : evalSymStr0 ρ₂ (updateEnv σ₂ Z' (σ₂ X₂)) pg.1 =
                                evalSymStr0 ρ₁ σ₁ g :=
                              symStr0_mapVars_eval g renN renS symN (Z' + 1)
                                ρ₁ ρ₂ σ₁ (updateEnv σ₂ Z' (σ₂ X₂))
                                (fun y hy => hNlt y (Nat.le_trans hy (Nat.le_max_left _ _)))
                                (fun y hy => (hρ y (by rw [HVal0.usedFreeNumVar.eq_def]; simp [hnsf1, hy])).2)
                                (fun W hW => by
                                  have hW' := hσ W (by rw [HVal0.usedFreeStrVar.eq_def]; simp [hnsf1, hW])
                                  have hne : renS W ≠ Z' := Nat.ne_of_lt hW'.1
                                  simp only [updateEnv, hne, ↓reduceIte]
                                  exact ⟨by omega, hW'.2⟩)
                            have ht2_eval : t₂.eval ρ₂ (updateEnv σ₂ Z' (σ₂ X₂)) = t₁.eval ρ₁ σ₁ := by
                              have ht2_unused := SecondOrderPSpaceExpArith.eval_updateStr_unused Z'
                                (σ₂ X₂) ρ₂ σ₂ t₂ (numTerm_hasStrVar_of_gt t₂ (by
                                  have h1 : numTermMaxStrVar t₂ ≤ (SOFormula.exStr X₂ t₂ ψ₂).maxStrVar := by
                                    dsimp only [SOFormula.maxStrVar]; omega
                                  exact Nat.lt_of_le_of_lt (Nat.le_trans h1 (soMaxStrVar_le_strCap _)) hcap))
                              exact ht2_unused.trans hrel.1.symm
                            rw [checkH0.eq_def]
                            simp only [hasNoStrQuant, hnsf2, hZ2f, Bool.false_eq_true, ↓reduceIte,
                              evalSymBool0, Bool.and_eq_true, decide_eq_true_eq,
                              evalSymStr0_copyStr0] at hev ⊢
                            rw [hg_eval, ht2_eval]
                            refine ⟨hev.1, ?_⟩
                            set wg := evalSymStr0 ρ₁ σ₁ g
                            set σ₂' := updateEnv (updateEnv σ₂ Z' (σ₂ X₂)) X₂ wg
                            have hψ_unused : ψ₂.hasFreeStrVar Z' = false := by
                              apply SOFormula.hasFreeStrVar_false_of_hasStrVar_false
                              exact SOFormula.hasStrVar_of_gt ψ₂ (by
                                have h1 : ψ₂.maxStrVar ≤ (SOFormula.exStr X₂ t₂ ψ₂).maxStrVar := by
                                  dsimp only [SOFormula.maxStrVar]; omega
                                exact Nat.lt_of_le_of_lt (Nat.le_trans h1 (soMaxStrVar_le_strCap _)) hcap)
                            have hrel' : FormulaRel ρ₁ ρ₂ (updateEnv σ₁ X₁ wg) σ₂' ψ₁ ψ₂ := by
                              have hcomm : σ₂' = updateEnv (updateEnv σ₂ X₂ wg) Z' (σ₂ X₂) := by
                                funext W
                                by_cases hWX : W = X₂
                                · simp [σ₂', updateEnv, hWX, Nat.ne_of_lt hX2_lt]
                                · by_cases hWZ : W = Z'
                                  · simp [σ₂', updateEnv, hWX, hWZ, Ne.symm (Nat.ne_of_lt hX2_lt)]
                                  · simp [σ₂', updateEnv, hWX, hWZ]
                              rw [hcomm]
                              exact formulaRel_updateStr_unused_right Z' (σ₂ X₂) hψ_unused (hrel.2 wg)
                            have hcap' : ψ₂.strCap < pg.2.2 :=
                              Nat.lt_of_le_of_lt (soStrCap_exStr_child X₂ t₂ ψ₂)
                                (Nat.lt_of_lt_of_le hcap (by omega))
                            have hNlt' : ∀ y ≤ r.maxVar, renN y < pg.2.1 := fun y hy =>
                              Nat.lt_of_lt_of_le (hNlt y (Nat.le_trans hy (Nat.le_max_right _ _))) gg1
                            have hρ' : ∀ u, r.usedFreeNumVar ψ₁ u = true →
                                ¬ (freshN ≤ renN u ∧ renN u < freshN + r.numBinders) ∧
                                  ρ₂ (renN u) = ρ₁ u := fun u hu =>
                              hρ u (by rw [HVal0.usedFreeNumVar.eq_def]; simp [hnsf1, hu])
                            have hσ' : ∀ W, r.usedFreeStrVar ψ₁ W = true →
                                renS' W < pg.2.2 ∧ σ₂' (renS' W) = updateEnv σ₁ X₁ wg W := by
                              intro W hW
                              by_cases hWX : W = X₁
                              · subst hWX; simp only [renS', ↓reduceIte]
                                exact ⟨by omega, by simp [σ₂']⟩
                              · have hW' := hσ W (by
                                  rw [HVal0.usedFreeStrVar.eq_def]; simp [hnsf1, hWX, hW])
                                by_cases hrX2 : renS W = X₂
                                · simp only [renS', hWX, hrX2, ↓reduceIte, σ₂', updateEnv,
                                    Ne.symm (Nat.ne_of_lt hX2_lt)]
                                  exact ⟨by omega, by rw [← hrX2]; exact hW'.2⟩
                                · have hneZ : renS W ≠ Z' := Nat.ne_of_lt hW'.1
                                  simp only [renS', hWX, hrX2, ↓reduceIte, σ₂', updateEnv, hneZ]
                                  exact ⟨by omega, hW'.2⟩
                            exact ihd ψ₁.astDepth (by dsimp only [SOFormula.astDepth] at hd; omega)
                              (sizeOf r) true ψ₁ ψ₂ r renN renS' freshN pg.2.1 pg.2.2
                              ρ₁ ρ₂ (updateEnv σ₁ X₁ wg) σ₂' (le_refl _) (le_refl _) hrel'
                              (by dsimp only [HVal0.numBinders] at hsym; omega)
                              (fun u hu => by
                                have h := hbnd_full u hu
                                simp only [SOFormula.hasAnyNumVar, Bool.or_eq_false_iff] at h
                                exact h.2)
                              hcap' hNlt' hρ' hσ' hev.2
                    | _ => exact False.elim hrel
                | allStr X₁ t₁ ψ₁ =>
                    cases φ₂ with
                    | allStr X₂ t₂ ψ₂ =>
                        cases pol with
                        | true => simp [evalSymBool0, satSigmaB0] at hev
                        | false =>
                            dsimp only [FormulaRel] at hrel
                            dsimp only
                            set Z' := freshS
                            set pg := g.mapVars renN renS symN (Z' + 1)
                            let renS' : Nat → Nat := fun W =>
                              if W = X₁ then X₂ else if renS W = X₂ then Z' else renS W
                            have gg1 : symN ≤ pg.2.1 :=
                              (symStr0_mapVars_snd_ge g renN renS symN (Z' + 1)).1
                            have gg2 : Z' + 1 ≤ pg.2.2 :=
                              (symStr0_mapVars_snd_ge g renN renS symN (Z' + 1)).2
                            have hbnd_full := hbnd
                            rw [adaptH0VarsCore.eq_def] at hbnd_full
                            simp only [hnsf1, Bool.false_eq_true, ↓reduceIte,
                              HVal0.hasBinderNumVar] at hbnd_full
                            have hZ2f : (SOFormula.allStr X₂ t₂ ψ₂).hasFreeStrVar Z' = false := by
                              apply SOFormula.hasFreeStrVar_false_of_hasStrVar_false
                              exact SOFormula.hasStrVar_of_gt _
                                (Nat.lt_of_le_of_lt (soMaxStrVar_le_strCap _) hcap)
                            have hX2_lt : X₂ < Z' := by
                              have h1 : X₂ ≤ (SOFormula.allStr X₂ t₂ ψ₂).maxStrVar := by
                                dsimp only [SOFormula.maxStrVar]; omega
                              exact Nat.lt_of_le_of_lt (Nat.le_trans h1 (soMaxStrVar_le_strCap _)) hcap
                            have hg_eval : evalSymStr0 ρ₂ (updateEnv σ₂ Z' (σ₂ X₂)) pg.1 =
                                evalSymStr0 ρ₁ σ₁ g :=
                              symStr0_mapVars_eval g renN renS symN (Z' + 1)
                                ρ₁ ρ₂ σ₁ (updateEnv σ₂ Z' (σ₂ X₂))
                                (fun y hy => hNlt y (Nat.le_trans hy (Nat.le_max_left _ _)))
                                (fun y hy => (hρ y (by rw [HVal0.usedFreeNumVar.eq_def]; simp [hnsf1, hy])).2)
                                (fun W hW => by
                                  have hW' := hσ W (by rw [HVal0.usedFreeStrVar.eq_def]; simp [hnsf1, hW])
                                  have hne : renS W ≠ Z' := Nat.ne_of_lt hW'.1
                                  simp only [updateEnv, hne, ↓reduceIte]
                                  exact ⟨by omega, hW'.2⟩)
                            have ht2_eval : t₂.eval ρ₂ (updateEnv σ₂ Z' (σ₂ X₂)) = t₁.eval ρ₁ σ₁ := by
                              have ht2_unused := SecondOrderPSpaceExpArith.eval_updateStr_unused Z'
                                (σ₂ X₂) ρ₂ σ₂ t₂ (numTerm_hasStrVar_of_gt t₂ (by
                                  have h1 : numTermMaxStrVar t₂ ≤ (SOFormula.allStr X₂ t₂ ψ₂).maxStrVar := by
                                    dsimp only [SOFormula.maxStrVar]; omega
                                  exact Nat.lt_of_le_of_lt (Nat.le_trans h1 (soMaxStrVar_le_strCap _)) hcap))
                              exact ht2_unused.trans hrel.1.symm
                            rw [checkH0.eq_def]
                            simp only [hasNoStrQuant, hnsf2, hZ2f, Bool.false_eq_true, ↓reduceIte,
                              evalSymBool0, Bool.and_eq_true, decide_eq_true_eq,
                              evalSymStr0_copyStr0] at hev ⊢
                            rw [hg_eval, ht2_eval]
                            refine ⟨hev.1, ?_⟩
                            set wg := evalSymStr0 ρ₁ σ₁ g
                            set σ₂' := updateEnv (updateEnv σ₂ Z' (σ₂ X₂)) X₂ wg
                            have hψ_unused : ψ₂.hasFreeStrVar Z' = false := by
                              apply SOFormula.hasFreeStrVar_false_of_hasStrVar_false
                              exact SOFormula.hasStrVar_of_gt ψ₂ (by
                                have h1 : ψ₂.maxStrVar ≤ (SOFormula.allStr X₂ t₂ ψ₂).maxStrVar := by
                                  dsimp only [SOFormula.maxStrVar]; omega
                                exact Nat.lt_of_le_of_lt (Nat.le_trans h1 (soMaxStrVar_le_strCap _)) hcap)
                            have hrel' : FormulaRel ρ₁ ρ₂ (updateEnv σ₁ X₁ wg) σ₂' ψ₁ ψ₂ := by
                              have hcomm : σ₂' = updateEnv (updateEnv σ₂ X₂ wg) Z' (σ₂ X₂) := by
                                funext W
                                by_cases hWX : W = X₂
                                · simp [σ₂', updateEnv, hWX, Nat.ne_of_lt hX2_lt]
                                · by_cases hWZ : W = Z'
                                  · simp [σ₂', updateEnv, hWX, hWZ, Ne.symm (Nat.ne_of_lt hX2_lt)]
                                  · simp [σ₂', updateEnv, hWX, hWZ]
                              rw [hcomm]
                              exact formulaRel_updateStr_unused_right Z' (σ₂ X₂) hψ_unused (hrel.2 wg)
                            have hcap' : ψ₂.strCap < pg.2.2 :=
                              Nat.lt_of_le_of_lt (soStrCap_allStr_child X₂ t₂ ψ₂)
                                (Nat.lt_of_lt_of_le hcap (by omega))
                            have hNlt' : ∀ y ≤ r.maxVar, renN y < pg.2.1 := fun y hy =>
                              Nat.lt_of_lt_of_le (hNlt y (Nat.le_trans hy (Nat.le_max_right _ _))) gg1
                            have hρ' : ∀ u, r.usedFreeNumVar ψ₁ u = true →
                                ¬ (freshN ≤ renN u ∧ renN u < freshN + r.numBinders) ∧
                                  ρ₂ (renN u) = ρ₁ u := fun u hu =>
                              hρ u (by rw [HVal0.usedFreeNumVar.eq_def]; simp [hnsf1, hu])
                            have hσ' : ∀ W, r.usedFreeStrVar ψ₁ W = true →
                                renS' W < pg.2.2 ∧ σ₂' (renS' W) = updateEnv σ₁ X₁ wg W := by
                              intro W hW
                              by_cases hWX : W = X₁
                              · subst hWX; simp only [renS', ↓reduceIte]
                                exact ⟨by omega, by simp [σ₂']⟩
                              · have hW' := hσ W (by
                                  rw [HVal0.usedFreeStrVar.eq_def]; simp [hnsf1, hWX, hW])
                                by_cases hrX2 : renS W = X₂
                                · simp only [renS', hWX, hrX2, ↓reduceIte, σ₂', updateEnv,
                                    Ne.symm (Nat.ne_of_lt hX2_lt)]
                                  exact ⟨by omega, by rw [← hrX2]; exact hW'.2⟩
                                · have hneZ : renS W ≠ Z' := Nat.ne_of_lt hW'.1
                                  simp only [renS', hWX, hrX2, ↓reduceIte, σ₂', updateEnv, hneZ]
                                  exact ⟨by omega, hW'.2⟩
                            exact ihd ψ₁.astDepth (by dsimp only [SOFormula.astDepth] at hd; omega)
                              (sizeOf r) false ψ₁ ψ₂ r renN renS' freshN pg.2.1 pg.2.2
                              ρ₁ ρ₂ (updateEnv σ₁ X₁ wg) σ₂' (le_refl _) (le_refl _) hrel'
                              (by dsimp only [HVal0.numBinders] at hsym; omega)
                              (fun u hu => by
                                have h := hbnd_full u hu
                                simp only [SOFormula.hasAnyNumVar, Bool.or_eq_false_iff] at h
                                exact h.2)
                              hcap' hNlt' hρ' hσ' hev.2
                    | _ => exact False.elim hrel
                | _ => cases pol <;> simp [evalSymBool0, satSigmaB0] at hev
            | lamBAll z body =>
                cases φ₁ with
                | neg ψ₁ => exact False.elim (hneg ⟨ψ₁, rfl⟩)
                | bAll x₁ b₁ ψ₁ =>
                    cases φ₂ with
                    | bAll x₂ b₂ ψ₂ =>
                        cases pol with
                        | false => simp [evalSymBool0, satSigmaB0] at hev
                        | true =>
                            dsimp only [FormulaRel] at hrel
                            dsimp only at hev ⊢
                            by_cases hguard1 : ((soHasFreeNumVar z ψ₁ && decide (z ≠ x₁)) ||
                                numTermHasVar z b₁) = true
                            · rw [hguard1] at hev
                              simp [evalSymBool0, satSigmaB0] at hev
                            · have hguard1f : ((soHasFreeNumVar z ψ₁ && decide (z ≠ x₁)) ||
                                  numTermHasVar z b₁) = false := Bool.eq_false_iff.mpr hguard1
                              simp only [hguard1f, Bool.false_eq_true, ↓reduceIte] at hev
                              set z' := freshN + body.numBinders
                              set φ₁' := ψ₁.substNum x₁ (.var z)
                              set φ₂' := ψ₂.substNum x₂ (.var z')
                              set rb := adaptH0VarsCore φ₁' φ₂' (updateEnv renN z z') renS
                                freshN symN freshS body
                              have hbnd_full := hbnd
                              rw [adaptH0VarsCore.eq_def] at hbnd_full
                              simp only [hnsf1, Bool.false_eq_true, ↓reduceIte, HVal0.hasBinderNumVar,
                                Bool.or_eq_true, decide_eq_true_eq] at hbnd_full
                              have hz'a : (SOFormula.bAll x₂ b₂ ψ₂).hasAnyNumVar z' = false :=
                                hbnd_full z' (Or.inl rfl)
                              have hz'e := soHasAnyNumVar_bAll_elim hz'a
                              have hψ₂z' : soHasFreeNumVar z' ψ₂ = false :=
                                soHasFreeNumVar_false_of_hasAnyNumVar_false _ hz'e.2.2
                              have hguard2f : ((soHasFreeNumVar z' ψ₂ && decide (z' ≠ x₂)) ||
                                  numTermHasVar z' b₂) = false := by
                                simp [hψ₂z', hz'e.2.1]
                              simp only [hguard2f, Bool.false_eq_true, ↓reduceIte]
                              set sub₁ := checkH0 true φ₁' body
                              set sub₂ := checkH0 true φ₂' rb.1
                              set v₁ := max z (max x₁ (max ψ₁.maxNumVar (max b₁.maxVar sub₁.maxVar))) + 1
                              set v₂ := max z' (max x₂ (max ψ₂.maxNumVar (max b₂.maxVar sub₂.maxVar))) + 1
                              rw [evalSymBool0_bAll_renameVar0 z v₁ b₁ sub₁ (by omega) (by omega)] at hev
                              rw [evalSymBool0_bAll_renameVar0 z' v₂ b₂ sub₂ (by omega) (by omega)]
                              intro m hm
                              have hm1 : m < b₁.eval ρ₁ σ₁ := by rw [hrel.1]; exact hm
                              have hev_m := hev m hm1
                              have hz1_free : soHasFreeNumVar z ψ₁ = false ∨ z = x₁ := by
                                simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff,
                                  decide_eq_false_iff_not, not_not] at hguard1f
                                exact hguard1f.1
                              have hrel' : FormulaRel (updateEnv ρ₁ z m) (updateEnv ρ₂ z' m) σ₁ σ₂
                                  φ₁' φ₂' := by
                                have hb := hrel.2 m
                                have h1 := formulaRel_substNum_left x₁ (.var z) ψ₁ (updateEnv ρ₁ z m) σ₁
                                simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same] at h1
                                have hbL : FormulaRel (updateEnv (updateEnv ρ₁ z m) x₁ m)
                                    (updateEnv ρ₂ x₂ m) σ₁ σ₂ ψ₁ ψ₂ := by
                                  rcases hz1_free with hz1f | rfl
                                  · have hL := formulaRel_updateNum_unused_left z m hz1f hb
                                    by_cases hzx : z = x₁
                                    · subst hzx
                                      simp only [SecondOrderPSpaceExpArith.updateEnv_idem]; exact hb
                                    · have hcomm : updateEnv (updateEnv ρ₁ x₁ m) z m =
                                          updateEnv (updateEnv ρ₁ z m) x₁ m := by
                                        funext y
                                        by_cases hy1 : y = x₁ <;> by_cases hy2 : y = z <;>
                                          simp [updateEnv, hy1, hy2]
                                      rwa [hcomm] at hL
                                  · simp only [SecondOrderPSpaceExpArith.updateEnv_idem]; exact hb
                                have h12 := formulaRel_trans h1 hbL
                                have h2 := formulaRel_substNum_right x₂ (.var z') ψ₂ (updateEnv ρ₂ z' m) σ₂
                                simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same] at h2
                                have h12R := formulaRel_updateNum_unused_right z' m hψ₂z' h12
                                have hcomm : updateEnv (updateEnv ρ₂ x₂ m) z' m =
                                    updateEnv (updateEnv ρ₂ z' m) x₂ m := by
                                  funext y
                                  by_cases hy1 : y = x₂ <;> by_cases hy2 : y = z' <;>
                                    simp [updateEnv, hy1, hy2]
                                rw [hcomm] at h12R
                                exact formulaRel_trans h12R h2
                              have hrb_range := adaptH0VarsCore_binderNum_range φ₁' φ₂'
                                (updateEnv renN z z') renS freshN symN freshS body
                              have hbnd_rec : ∀ u, rb.1.hasBinderNumVar u = true →
                                  φ₂'.hasAnyNumVar u = false := by
                                intro u hu
                                have hu_lt : u < z' := (hrb_range u hu).2
                                have hu_ψ := (soHasAnyNumVar_bAll_elim (hbnd_full u (Or.inr hu))).2.2
                                exact soHasAnyNumVar_substNum_var hu_lt ψ₂ hu_ψ
                              have hcap' : φ₂'.strCap < freshS :=
                                Nat.lt_of_le_of_lt
                                  (Nat.le_trans (soStrCap_substNum_var_child_le x₂ z' ψ₂)
                                    (by dsimp only [SOFormula.strCap, SOFormula.maxStrVar,
                                          SOFormula.bAllCount, SOFormula.strQuantCount]; omega))
                                  hcap
                              have hNlt' : ∀ y ≤ body.maxVar, updateEnv renN z z' y < symN := by
                                intro y hy
                                dsimp only [HVal0.numBinders] at hsym
                                by_cases hyz : y = z
                                · subst hyz; simp only [updateEnv_same]; omega
                                · simp only [updateEnv, hyz, ↓reduceIte]
                                  exact hNlt y (Nat.le_trans hy (Nat.le_max_right _ _))
                              have hρ' : ∀ u, body.usedFreeNumVar φ₁' u = true →
                                  ¬ (freshN ≤ updateEnv renN z z' u ∧
                                      updateEnv renN z z' u < freshN + body.numBinders) ∧
                                    updateEnv ρ₂ z' m (updateEnv renN z z' u) =
                                      updateEnv ρ₁ z m u := by
                                intro u hu
                                by_cases huz : u = z
                                · subst huz; simp only [updateEnv_same]
                                  exact ⟨fun ⟨_, h2⟩ => by omega, trivial⟩
                                · have hu_orig : body.usedFreeNumVar
                                      (ψ₁.substNum x₁ (.var (ψ₁.maxNumVar + 1))) u = true :=
                                    usedFreeNumVar_substNum_var_irrel x₁ x₁ z (ψ₁.maxNumVar + 1) u ψ₁ body hu
                                  have horig := hρ u (by
                                    rw [HVal0.usedFreeNumVar.eq_def]
                                    simp [hnsf1, huz, hu_orig])
                                  dsimp only [HVal0.numBinders] at horig
                                  have hne : renN u ≠ z' := fun heq => horig.1 ⟨by omega, by omega⟩
                                  simp only [updateEnv, huz, hne, ↓reduceIte]
                                  exact ⟨fun ⟨h1, h2⟩ => horig.1 ⟨h1, by omega⟩, horig.2⟩
                              have hσ' : ∀ W, body.usedFreeStrVar φ₁' W = true →
                                  renS W < freshS ∧ σ₂ (renS W) = σ₁ W := by
                                intro W hW
                                dsimp only [φ₁'] at hW
                                exact hσ W (by rw [HVal0.usedFreeStrVar.eq_def]; simp [hnsf1, hW])
                              exact ihd φ₁'.astDepth
                                (by simp only [φ₁', astDepth_substNum']; dsimp only [SOFormula.astDepth] at hd; omega)
                                (sizeOf body) true φ₁' φ₂' body (updateEnv renN z z') renS freshN symN freshS
                                (updateEnv ρ₁ z m) (updateEnv ρ₂ z' m) σ₁ σ₂
                                (le_refl _) (le_refl _) hrel'
                                (by dsimp only [HVal0.numBinders] at hsym; omega)
                                hbnd_rec hcap' hNlt' hρ' hσ' hev_m
                    | _ => exact False.elim hrel
                | bEx x₁ b₁ ψ₁ =>
                    cases φ₂ with
                    | bEx x₂ b₂ ψ₂ =>
                        cases pol with
                        | true => simp [evalSymBool0, satSigmaB0] at hev
                        | false =>
                            dsimp only [FormulaRel] at hrel
                            dsimp only at hev ⊢
                            by_cases hguard1 : ((soHasFreeNumVar z ψ₁ && decide (z ≠ x₁)) ||
                                numTermHasVar z b₁) = true
                            · rw [hguard1] at hev
                              simp [evalSymBool0, satSigmaB0] at hev
                            · have hguard1f : ((soHasFreeNumVar z ψ₁ && decide (z ≠ x₁)) ||
                                  numTermHasVar z b₁) = false := Bool.eq_false_iff.mpr hguard1
                              simp only [hguard1f, Bool.false_eq_true, ↓reduceIte] at hev
                              set z' := freshN + body.numBinders
                              set φ₁' := ψ₁.substNum x₁ (.var z)
                              set φ₂' := ψ₂.substNum x₂ (.var z')
                              set rb := adaptH0VarsCore φ₁' φ₂' (updateEnv renN z z') renS
                                freshN symN freshS body
                              have hbnd_full := hbnd
                              rw [adaptH0VarsCore.eq_def] at hbnd_full
                              simp only [hnsf1, Bool.false_eq_true, ↓reduceIte, HVal0.hasBinderNumVar,
                                Bool.or_eq_true, decide_eq_true_eq] at hbnd_full
                              have hz'a : (SOFormula.bEx x₂ b₂ ψ₂).hasAnyNumVar z' = false :=
                                hbnd_full z' (Or.inl rfl)
                              have hz'e := soHasAnyNumVar_bEx_elim hz'a
                              have hψ₂z' : soHasFreeNumVar z' ψ₂ = false :=
                                soHasFreeNumVar_false_of_hasAnyNumVar_false _ hz'e.2.2
                              have hguard2f : ((soHasFreeNumVar z' ψ₂ && decide (z' ≠ x₂)) ||
                                  numTermHasVar z' b₂) = false := by
                                simp [hψ₂z', hz'e.2.1]
                              simp only [hguard2f, Bool.false_eq_true, ↓reduceIte]
                              set sub₁ := checkH0 false φ₁' body
                              set sub₂ := checkH0 false φ₂' rb.1
                              set v₁ := max z (max x₁ (max ψ₁.maxNumVar (max b₁.maxVar sub₁.maxVar))) + 1
                              set v₂ := max z' (max x₂ (max ψ₂.maxNumVar (max b₂.maxVar sub₂.maxVar))) + 1
                              rw [evalSymBool0_bAll_renameVar0 z v₁ b₁ sub₁ (by omega) (by omega)] at hev
                              rw [evalSymBool0_bAll_renameVar0 z' v₂ b₂ sub₂ (by omega) (by omega)]
                              intro m hm
                              have hm1 : m < b₁.eval ρ₁ σ₁ := by rw [hrel.1]; exact hm
                              have hev_m := hev m hm1
                              have hz1_free : soHasFreeNumVar z ψ₁ = false ∨ z = x₁ := by
                                simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff,
                                  decide_eq_false_iff_not, not_not] at hguard1f
                                exact hguard1f.1
                              have hrel' : FormulaRel (updateEnv ρ₁ z m) (updateEnv ρ₂ z' m) σ₁ σ₂
                                  φ₁' φ₂' := by
                                have hb := hrel.2 m
                                have h1 := formulaRel_substNum_left x₁ (.var z) ψ₁ (updateEnv ρ₁ z m) σ₁
                                simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same] at h1
                                have hbL : FormulaRel (updateEnv (updateEnv ρ₁ z m) x₁ m)
                                    (updateEnv ρ₂ x₂ m) σ₁ σ₂ ψ₁ ψ₂ := by
                                  rcases hz1_free with hz1f | rfl
                                  · have hL := formulaRel_updateNum_unused_left z m hz1f hb
                                    by_cases hzx : z = x₁
                                    · subst hzx
                                      simp only [SecondOrderPSpaceExpArith.updateEnv_idem]; exact hb
                                    · have hcomm : updateEnv (updateEnv ρ₁ x₁ m) z m =
                                          updateEnv (updateEnv ρ₁ z m) x₁ m := by
                                        funext y
                                        by_cases hy1 : y = x₁ <;> by_cases hy2 : y = z <;>
                                          simp [updateEnv, hy1, hy2]
                                      rwa [hcomm] at hL
                                  · simp only [SecondOrderPSpaceExpArith.updateEnv_idem]; exact hb
                                have h12 := formulaRel_trans h1 hbL
                                have h2 := formulaRel_substNum_right x₂ (.var z') ψ₂ (updateEnv ρ₂ z' m) σ₂
                                simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same] at h2
                                have h12R := formulaRel_updateNum_unused_right z' m hψ₂z' h12
                                have hcomm : updateEnv (updateEnv ρ₂ x₂ m) z' m =
                                    updateEnv (updateEnv ρ₂ z' m) x₂ m := by
                                  funext y
                                  by_cases hy1 : y = x₂ <;> by_cases hy2 : y = z' <;>
                                    simp [updateEnv, hy1, hy2]
                                rw [hcomm] at h12R
                                exact formulaRel_trans h12R h2
                              have hrb_range := adaptH0VarsCore_binderNum_range φ₁' φ₂'
                                (updateEnv renN z z') renS freshN symN freshS body
                              have hbnd_rec : ∀ u, rb.1.hasBinderNumVar u = true →
                                  φ₂'.hasAnyNumVar u = false := by
                                intro u hu
                                have hu_lt : u < z' := (hrb_range u hu).2
                                have hu_ψ := (soHasAnyNumVar_bEx_elim (hbnd_full u (Or.inr hu))).2.2
                                exact soHasAnyNumVar_substNum_var hu_lt ψ₂ hu_ψ
                              have hcap' : φ₂'.strCap < freshS :=
                                Nat.lt_of_le_of_lt
                                  (Nat.le_trans (soStrCap_substNum_var_child_le x₂ z' ψ₂)
                                    (by dsimp only [SOFormula.strCap, SOFormula.maxStrVar,
                                          SOFormula.bAllCount, SOFormula.strQuantCount]; omega))
                                  hcap
                              have hNlt' : ∀ y ≤ body.maxVar, updateEnv renN z z' y < symN := by
                                intro y hy
                                dsimp only [HVal0.numBinders] at hsym
                                by_cases hyz : y = z
                                · subst hyz; simp only [updateEnv_same]; omega
                                · simp only [updateEnv, hyz, ↓reduceIte]
                                  exact hNlt y (Nat.le_trans hy (Nat.le_max_right _ _))
                              have hρ' : ∀ u, body.usedFreeNumVar φ₁' u = true →
                                  ¬ (freshN ≤ updateEnv renN z z' u ∧
                                      updateEnv renN z z' u < freshN + body.numBinders) ∧
                                    updateEnv ρ₂ z' m (updateEnv renN z z' u) =
                                      updateEnv ρ₁ z m u := by
                                intro u hu
                                by_cases huz : u = z
                                · subst huz; simp only [updateEnv_same]
                                  exact ⟨fun ⟨_, h2⟩ => by omega, trivial⟩
                                · have hu_orig : body.usedFreeNumVar
                                      (ψ₁.substNum x₁ (.var (ψ₁.maxNumVar + 1))) u = true :=
                                    usedFreeNumVar_substNum_var_irrel x₁ x₁ z (ψ₁.maxNumVar + 1) u ψ₁ body hu
                                  have horig := hρ u (by
                                    rw [HVal0.usedFreeNumVar.eq_def]
                                    simp [hnsf1, huz, hu_orig])
                                  dsimp only [HVal0.numBinders] at horig
                                  have hne : renN u ≠ z' := fun heq => horig.1 ⟨by omega, by omega⟩
                                  simp only [updateEnv, huz, hne, ↓reduceIte]
                                  exact ⟨fun ⟨h1, h2⟩ => horig.1 ⟨h1, by omega⟩, horig.2⟩
                              have hσ' : ∀ W, body.usedFreeStrVar φ₁' W = true →
                                  renS W < freshS ∧ σ₂ (renS W) = σ₁ W := by
                                intro W hW
                                dsimp only [φ₁'] at hW
                                exact hσ W (by rw [HVal0.usedFreeStrVar.eq_def]; simp [hnsf1, hW])
                              exact ihd φ₁'.astDepth
                                (by simp only [φ₁', astDepth_substNum']; dsimp only [SOFormula.astDepth] at hd; omega)
                                (sizeOf body) false φ₁' φ₂' body (updateEnv renN z z') renS freshN symN freshS
                                (updateEnv ρ₁ z m) (updateEnv ρ₂ z' m) σ₁ σ₂
                                (le_refl _) (le_refl _) hrel'
                                (by dsimp only [HVal0.numBinders] at hsym; omega)
                                hbnd_rec hcap' hNlt' hρ' hσ' hev_m
                    | _ => exact False.elim hrel
                | _ => cases pol <;> simp [evalSymBool0, satSigmaB0] at hev

/-- Top-level capture-avoiding `checkH0` transfer across `FormulaRel` and variable maps
    `renN`/`renS` with fresh watermarks above `φ₂.maxNumVar`, `φ₂.strCap`, and `h.maxVar`. -/
theorem checkH0_congr_vars (pol : Bool) (φ₁ φ₂ : SOFormula) (h : HVal0)
    (renN renS : Nat → Nat) (freshN symN freshS : Nat)
    (ρ₁ ρ₂ : Nat → Nat) (σ₁ σ₂ : Nat → Word)
    (hrel : FormulaRel ρ₁ ρ₂ σ₁ σ₂ φ₁ φ₂)
    (hN_fresh : φ₂.maxNumVar < freshN)
    (hN_sym : freshN + h.numBinders ≤ symN)
    (hS_cap : φ₂.strCap < freshS)
    (hNlt : ∀ y ≤ h.maxVar, renN y < symN)
    (hρ : ∀ u, h.usedFreeNumVar φ₁ u = true →
      ¬ (freshN ≤ renN u ∧ renN u < freshN + h.numBinders) ∧ ρ₂ (renN u) = ρ₁ u)
    (hσ : ∀ W, h.usedFreeStrVar φ₁ W = true → renS W < freshS ∧ σ₂ (renS W) = σ₁ W) :
    evalSymBool0 ρ₁ σ₁ (checkH0 pol φ₁ h) = true →
      evalSymBool0 ρ₂ σ₂ (checkH0 pol φ₂ (adaptH0Vars φ₁ φ₂ renN renS freshN symN freshS h)) = true :=
  checkH0_congr_vars_rec φ₁.astDepth (sizeOf h) pol φ₁ φ₂ h renN renS freshN symN freshS
    ρ₁ ρ₂ σ₁ σ₂ (le_refl _) (le_refl _) hrel hN_sym
    (fun u hu => soHasAnyNumVar_of_gt φ₂ (Nat.lt_of_lt_of_le hN_fresh
      (adaptH0VarsCore_binderNum_range φ₁ φ₂ renN renS freshN symN freshS h u hu).1))
    hS_cap hNlt hρ hσ

/-! ## Section 2: Structural `HVal0` Eliminators (`elimPair0`, `elimNum0`, `liftHVal0Wrappers`) -/

/-- When `hasNoStrQuant φ = true`, `checkH0 pol φ h` ignores `h`. -/
theorem checkH0_eq_of_hasNoStrQuant {pol : Bool} {φ : SOFormula} (hns : hasNoStrQuant φ = true)
    (h₁ h₂ : HVal0) : checkH0 pol φ h₁ = checkH0 pol φ h₂ := by
  rw [checkH0.eq_def, checkH0.eq_def]; simp [hns]

/-- Updating a non-free numeric variable does not change `checkH0` when `hasNoStrQuant φ = true`. -/
theorem checkH0_updateNum_unused {pol : Bool} {φ : SOFormula} (x v : Nat)
    (hns : hasNoStrQuant φ = true) (hfree : soHasFreeNumVar x φ = false)
    (h : HVal0) (ρ : Nat → Nat) (σ : Nat → Word) :
    evalSymBool0 (updateEnv ρ x v) σ (checkH0 pol φ h) =
      evalSymBool0 ρ σ (checkH0 pol φ h) := by
  rw [checkH0.eq_def]
  simp only [hns, ↓reduceIte]
  have hs : evalSOBool (updateEnv ρ x v) σ φ = evalSOBool ρ σ φ :=
    formulaRel_evalSOBool (formulaRel_updateNum_unused_left x v hfree (formulaRel_refl ρ σ φ))
  cases pol <;>
    simp only [Bool.false_eq_true, ↓reduceIte, evalSymBool0,
      satSigmaB0_toSigmaB0 φ (updateEnv ρ x v) σ hns,
      satSigmaB0_toSigmaB0 φ ρ σ hns, hs]

/-- Updating a non-free string variable does not change `checkH0` when `hasNoStrQuant φ = true`. -/
theorem checkH0_updateStr_unused {pol : Bool} {φ : SOFormula} (Z : Nat) (w : Word)
    (hns : hasNoStrQuant φ = true) (hfree : φ.hasFreeStrVar Z = false)
    (h : HVal0) (ρ : Nat → Nat) (σ : Nat → Word) :
    evalSymBool0 ρ (updateEnv σ Z w) (checkH0 pol φ h) =
      evalSymBool0 ρ σ (checkH0 pol φ h) := by
  rw [checkH0.eq_def]
  simp only [hns, ↓reduceIte]
  have hs := evalSOBool_updateStr_unused Z w φ ρ σ hfree
  cases pol <;>
    simp only [Bool.false_eq_true, ↓reduceIte, evalSymBool0,
      satSigmaB0_toSigmaB0 φ ρ (updateEnv σ Z w) hns,
      satSigmaB0_toSigmaB0 φ ρ σ hns, hs]

/-- Updating a numeric variable strictly above `e.maxVar` preserves `evalSymNum0`. -/
theorem evalSymNum0_updateNum_unused_max (u val : Nat) (e : SymNum0)
    (ρ : Nat → Nat) (σ : Nat → Word) (hu : e.maxVar < u) :
    evalSymNum0 (updateEnv ρ u val) σ e = evalSymNum0 ρ σ e :=
  evalSymNum0_congr_envs e _ ρ σ σ
    (fun _ hy => updateEnv_ne ρ val (Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hu)))
    (fun _ _ => rfl)

/-- Updating a numeric variable strictly above `e.maxVar` preserves `evalSymStr0`. -/
theorem evalSymStr0_updateNum_unused_max (u val : Nat) (e : SymStr0)
    (ρ : Nat → Nat) (σ : Nat → Word) (hu : e.maxVar < u) :
    evalSymStr0 (updateEnv ρ u val) σ e = evalSymStr0 ρ σ e :=
  evalSymStr0_congr_envs e _ ρ σ σ
    (fun _ hy => updateEnv_ne ρ val (Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hu)))
    (fun _ _ => rfl)

/-- Updating a numeric variable strictly above `e.maxVar` preserves `evalSymBool0`. -/
theorem evalSymBool0_updateNum_unused_max (u val : Nat) (e : SymBool0)
    (ρ : Nat → Nat) (σ : Nat → Word) (hu : e.maxVar < u) :
    evalSymBool0 (updateEnv ρ u val) σ e = evalSymBool0 ρ σ e :=
  evalSymBool0_congr_envs e _ ρ σ σ
    (fun _ hy => updateEnv_ne ρ val (Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hu)))
    (fun _ _ => rfl)

/-- Updating a string variable strictly above `e.maxStrVar` preserves `evalSymNum0`. -/
theorem evalSymNum0_updateStr_unused_max (Z : Nat) (w : Word) (e : SymNum0)
    (ρ : Nat → Nat) (σ : Nat → Word) (hZ : e.maxStrVar < Z) :
    evalSymNum0 ρ (updateEnv σ Z w) e = evalSymNum0 ρ σ e :=
  evalSymNum0_congr_envs e ρ ρ _ σ (fun _ _ => rfl)
    (fun _ hW => updateEnv_ne σ w (Nat.ne_of_lt (Nat.lt_of_le_of_lt hW hZ)))

/-- Updating a string variable strictly above `e.maxStrVar` preserves `evalSymStr0`. -/
theorem evalSymStr0_updateStr_unused_max (Z : Nat) (w : Word) (e : SymStr0)
    (ρ : Nat → Nat) (σ : Nat → Word) (hZ : e.maxStrVar < Z) :
    evalSymStr0 ρ (updateEnv σ Z w) e = evalSymStr0 ρ σ e :=
  evalSymStr0_congr_envs e ρ ρ _ σ (fun _ _ => rfl)
    (fun _ hW => updateEnv_ne σ w (Nat.ne_of_lt (Nat.lt_of_le_of_lt hW hZ)))

/-- Updating a string variable strictly above `e.maxStrVar` preserves `evalSymBool0`. -/
theorem evalSymBool0_updateStr_unused_max (Z : Nat) (w : Word) (e : SymBool0)
    (ρ : Nat → Nat) (σ : Nat → Word) (hZ : e.maxStrVar < Z) :
    evalSymBool0 ρ (updateEnv σ Z w) e = evalSymBool0 ρ σ e :=
  evalSymBool0_congr_envs e ρ ρ _ σ (fun _ _ => rfl)
    (fun _ hW => updateEnv_ne σ w (Nat.ne_of_lt (Nat.lt_of_le_of_lt hW hZ)))

private theorem numTermHasVar_le_maxVar_loc {x : Nat} :
    ∀ {t : NumTerm}, numTermHasVar x t = true → x ≤ t.maxVar
  | .var y, h => by simp only [numTermHasVar, decide_eq_true_eq] at h; subst h; exact le_rfl
  | .add a b, h | .mul a b, h => by
      simp only [numTermHasVar, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact Nat.le_trans (numTermHasVar_le_maxVar_loc h1) (Nat.le_max_left _ _)
      · exact Nat.le_trans (numTermHasVar_le_maxVar_loc h2) (Nat.le_max_right _ _)

private theorem sigmaB0HasFreeNumVar_le_maxVar_loc {x : Nat} :
    ∀ (φ : SigmaB0Form), sigmaB0HasFreeNumVar x φ = true → x ≤ φ.maxVar
  | .eq a b, h | .le a b, h | .lt a b, h => by
      simp only [sigmaB0HasFreeNumVar, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact Nat.le_trans (numTermHasVar_le_maxVar_loc h1) (Nat.le_max_left _ _)
      · exact Nat.le_trans (numTermHasVar_le_maxVar_loc h2) (Nat.le_max_right _ _)
  | .mem t _, h => numTermHasVar_le_maxVar_loc h
  | .neg φ, h => sigmaB0HasFreeNumVar_le_maxVar_loc φ h
  | .and φ ψ, h | .or φ ψ, h => by
      simp only [sigmaB0HasFreeNumVar, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact Nat.le_trans (sigmaB0HasFreeNumVar_le_maxVar_loc φ h1) (Nat.le_max_left _ _)
      · exact Nat.le_trans (sigmaB0HasFreeNumVar_le_maxVar_loc ψ h2) (Nat.le_max_right _ _)
  | .bAll y b φ, h | .bEx y b φ, h => by
      simp only [sigmaB0HasFreeNumVar, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact Nat.le_trans (numTermHasVar_le_maxVar_loc h1)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · by_cases hy : y = x
        · simp [hy] at h2
        · simp only [hy, ↓reduceIte] at h2
          exact Nat.le_trans (sigmaB0HasFreeNumVar_le_maxVar_loc φ h2)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

private theorem numTermHasStrVar_le_maxStrVar_loc {Z : Nat} :
    ∀ {t : NumTerm}, t.hasStrVar Z = true → Z ≤ numTermMaxStrVar t
  | .len W, h => by simp only [NumTerm.hasStrVar, decide_eq_true_eq] at h; subst h; exact le_rfl
  | .add a b, h | .mul a b, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact Nat.le_trans (numTermHasStrVar_le_maxStrVar_loc h1) (Nat.le_max_left _ _)
      · exact Nat.le_trans (numTermHasStrVar_le_maxStrVar_loc h2) (Nat.le_max_right _ _)

private theorem sigmaB0HasStrVar_le_maxStrVar_loc {Z : Nat} :
    ∀ (p : SigmaB0Form), p.hasStrVar Z = true → Z ≤ sigmaB0MaxStrVar p
  | .eq a b, h | .le a b, h | .lt a b, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact Nat.le_trans (numTermHasStrVar_le_maxStrVar_loc h1) (Nat.le_max_left _ _)
      · exact Nat.le_trans (numTermHasStrVar_le_maxStrVar_loc h2) (Nat.le_max_right _ _)
  | .mem t W, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with ht | rfl
      · exact Nat.le_trans (numTermHasStrVar_le_maxStrVar_loc ht) (Nat.le_max_left _ _)
      · exact Nat.le_max_right _ _
  | .neg a, h => sigmaB0HasStrVar_le_maxStrVar_loc a h
  | .and a b, h | .or a b, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact Nat.le_trans (sigmaB0HasStrVar_le_maxStrVar_loc a h1) (Nat.le_max_left _ _)
      · exact Nat.le_trans (sigmaB0HasStrVar_le_maxStrVar_loc b h2) (Nat.le_max_right _ _)
  | .bAll _ b a, h | .bEx _ b a, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact Nat.le_trans (numTermHasStrVar_le_maxStrVar_loc h1) (Nat.le_max_left _ _)
      · exact Nat.le_trans (sigmaB0HasStrVar_le_maxStrVar_loc a h2) (Nat.le_max_right _ _)

private theorem soHasFreeStrVar_le_maxStrVar_loc {Z : Nat} :
    ∀ (φ : SOFormula), φ.hasFreeStrVar Z = true → Z ≤ φ.maxStrVar
  | .s0 p, h => sigmaB0HasStrVar_le_maxStrVar_loc p h
  | .neg φ, h => soHasFreeStrVar_le_maxStrVar_loc φ h
  | .and a b, h | .or a b, h | .imp a b, h => by
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact Nat.le_trans (soHasFreeStrVar_le_maxStrVar_loc a h1) (Nat.le_max_left _ _)
      · exact Nat.le_trans (soHasFreeStrVar_le_maxStrVar_loc b h2) (Nat.le_max_right _ _)
  | .bAll _ b φ, h | .bEx _ b φ, h => by
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact Nat.le_trans (numTermHasStrVar_le_maxStrVar_loc h1) (Nat.le_max_left _ _)
      · exact Nat.le_trans (soHasFreeStrVar_le_maxStrVar_loc φ h2) (Nat.le_max_right _ _)
  | .exStr W t φ, h | .allStr W t φ, h => by
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_true] at h
      dsimp only [SOFormula.maxStrVar]
      rcases h with h1 | h2
      · exact Nat.le_trans (numTermHasStrVar_le_maxStrVar_loc h1)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · by_cases hWZ : W = Z
        · simp [hWZ] at h2
        · simp only [hWZ, ↓reduceIte] at h2
          exact Nat.le_trans (soHasFreeStrVar_le_maxStrVar_loc φ h2)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

private theorem numTermHasStrVar_mapVar (Z : Nat) (renN : Nat → Nat) :
    ∀ t : NumTerm, (t.mapVar renN).hasStrVar Z = t.hasStrVar Z
  | .var _ | .zero | .one | .len _ => rfl
  | .add a b | .mul a b => by
      dsimp only [NumTerm.mapVar, NumTerm.hasStrVar]
      rw [numTermHasStrVar_mapVar Z renN a, numTermHasStrVar_mapVar Z renN b]

private theorem numTermHasStrVar_substNum_var (Z x v : Nat) :
    ∀ t : NumTerm, (t.substNum x (.var v)).hasStrVar Z = t.hasStrVar Z
  | .var y => by dsimp only [NumTerm.substNum]; split_ifs <;> rfl
  | .zero | .one | .len _ => rfl
  | .add a b | .mul a b => by
      dsimp only [NumTerm.substNum, NumTerm.hasStrVar]
      rw [numTermHasStrVar_substNum_var Z x v a, numTermHasStrVar_substNum_var Z x v b]

private theorem numTermHasStrVar_mapStr (Z : Nat) (renS : Nat → Nat) :
    ∀ t : NumTerm,
      ((numTermMapStr renS t).hasStrVar Z = true ↔
        ∃ W ≤ numTermMaxStrVar t, renS W = Z ∧ t.hasStrVar W = true)
  | .var _ | .zero | .one => by
      simp only [numTermMapStr, NumTerm.hasStrVar, Bool.false_eq_true, false_iff, not_exists,
        not_and, Bool.not_eq_true]
      intro _ _ _ h; cases h
  | .len U => by
      simp only [numTermMapStr, NumTerm.hasStrVar, numTermMaxStrVar, decide_eq_true_eq]
      constructor
      · intro h; exact ⟨U, le_rfl, h, rfl⟩
      · rintro ⟨W, _, rfl, rfl⟩; rfl
  | .add a b | .mul a b => by
      simp only [numTermMapStr, NumTerm.hasStrVar, Bool.or_eq_true, numTermMaxStrVar,
        numTermHasStrVar_mapStr Z renS a, numTermHasStrVar_mapStr Z renS b]
      constructor
      · rintro (⟨W, hW, heq, h1⟩ | ⟨W, hW, heq, h2⟩)
        · exact ⟨W, Nat.le_trans hW (Nat.le_max_left _ _), heq, Or.inl h1⟩
        · exact ⟨W, Nat.le_trans hW (Nat.le_max_right _ _), heq, Or.inr h2⟩
      · rintro ⟨W, _, heq, h1 | h2⟩
        · exact Or.inl ⟨W, numTermHasStrVar_le_maxStrVar_loc h1, heq, h1⟩
        · exact Or.inr ⟨W, numTermHasStrVar_le_maxStrVar_loc h2, heq, h2⟩

private theorem sigmaB0HasStrVar_mapStr (Z : Nat) (renS : Nat → Nat) :
    ∀ p : SigmaB0Form,
      ((sigmaB0MapStr renS p).hasStrVar Z = true ↔
        ∃ W ≤ sigmaB0MaxStrVar p, renS W = Z ∧ p.hasStrVar W = true)
  | .const _ => by simp [sigmaB0MapStr, SigmaB0Form.hasStrVar]
  | .eq a b | .le a b | .lt a b => by
      simp only [sigmaB0MapStr, SigmaB0Form.hasStrVar, Bool.or_eq_true, sigmaB0MaxStrVar,
        numTermHasStrVar_mapStr Z renS a, numTermHasStrVar_mapStr Z renS b]
      constructor
      · rintro (⟨W, hW, heq, h1⟩ | ⟨W, hW, heq, h2⟩)
        · exact ⟨W, Nat.le_trans hW (Nat.le_max_left _ _), heq, Or.inl h1⟩
        · exact ⟨W, Nat.le_trans hW (Nat.le_max_right _ _), heq, Or.inr h2⟩
      · rintro ⟨W, _, heq, h1 | h2⟩
        · exact Or.inl ⟨W, numTermHasStrVar_le_maxStrVar_loc h1, heq, h1⟩
        · exact Or.inr ⟨W, numTermHasStrVar_le_maxStrVar_loc h2, heq, h2⟩
  | .mem t U => by
      simp only [sigmaB0MapStr, SigmaB0Form.hasStrVar, Bool.or_eq_true, decide_eq_true_eq,
        sigmaB0MaxStrVar, numTermHasStrVar_mapStr Z renS t]
      constructor
      · rintro (⟨W, hW, heq, h1⟩ | heq)
        · exact ⟨W, Nat.le_trans hW (Nat.le_max_left _ _), heq, Or.inl h1⟩
        · exact ⟨U, Nat.le_max_right _ _, heq, Or.inr rfl⟩
      · rintro ⟨W, _, heq, h1 | rfl⟩
        · exact Or.inl ⟨W, numTermHasStrVar_le_maxStrVar_loc h1, heq, h1⟩
        · exact Or.inr heq
  | .neg a => sigmaB0HasStrVar_mapStr Z renS a
  | .and a b | .or a b => by
      simp only [sigmaB0MapStr, SigmaB0Form.hasStrVar, Bool.or_eq_true, sigmaB0MaxStrVar,
        sigmaB0HasStrVar_mapStr Z renS a, sigmaB0HasStrVar_mapStr Z renS b]
      constructor
      · rintro (⟨W, hW, heq, h1⟩ | ⟨W, hW, heq, h2⟩)
        · exact ⟨W, Nat.le_trans hW (Nat.le_max_left _ _), heq, Or.inl h1⟩
        · exact ⟨W, Nat.le_trans hW (Nat.le_max_right _ _), heq, Or.inr h2⟩
      · rintro ⟨W, _, heq, h1 | h2⟩
        · exact Or.inl ⟨W, sigmaB0HasStrVar_le_maxStrVar_loc a h1, heq, h1⟩
        · exact Or.inr ⟨W, sigmaB0HasStrVar_le_maxStrVar_loc b h2, heq, h2⟩
  | .bAll _ b a | .bEx _ b a => by
      simp only [sigmaB0MapStr, SigmaB0Form.hasStrVar, Bool.or_eq_true, sigmaB0MaxStrVar,
        numTermHasStrVar_mapStr Z renS b, sigmaB0HasStrVar_mapStr Z renS a]
      constructor
      · rintro (⟨W, hW, heq, h1⟩ | ⟨W, hW, heq, h2⟩)
        · exact ⟨W, Nat.le_trans hW (Nat.le_max_left _ _), heq, Or.inl h1⟩
        · exact ⟨W, Nat.le_trans hW (Nat.le_max_right _ _), heq, Or.inr h2⟩
      · rintro ⟨W, _, heq, h1 | h2⟩
        · exact Or.inl ⟨W, numTermHasStrVar_le_maxStrVar_loc h1, heq, h1⟩
        · exact Or.inr ⟨W, sigmaB0HasStrVar_le_maxStrVar_loc a h2, heq, h2⟩

private theorem sigmaB0HasStrVar_freshen (Z : Nat) (renN : Nat → Nat) (next : Nat) :
    ∀ p : SigmaB0Form, (p.freshen renN next).1.hasStrVar Z = p.hasStrVar Z
  | .const _ => rfl
  | .eq a b | .le a b | .lt a b => by
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.hasStrVar]
      rw [numTermHasStrVar_mapVar, numTermHasStrVar_mapVar]
  | .mem t _ => by
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.hasStrVar]; rw [numTermHasStrVar_mapVar]
  | .neg a => sigmaB0HasStrVar_freshen Z renN next a
  | .and a b | .or a b => by
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.hasStrVar]
      rw [sigmaB0HasStrVar_freshen Z renN next a,
        sigmaB0HasStrVar_freshen Z renN (a.freshen renN next).2 b]
  | .bAll y b p | .bEx y b p => by
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.hasStrVar]
      rw [numTermHasStrVar_mapVar, sigmaB0HasStrVar_freshen Z (updateEnv renN y next) (next + 1) p]

private theorem sigmaB0HasStrVar_substNumRaw_var (Z x v : Nat) :
    ∀ p : SigmaB0Form, (p.substNumRaw x (.var v)).hasStrVar Z = p.hasStrVar Z
  | .const _ => rfl
  | .eq a b | .le a b | .lt a b => by
      dsimp only [SigmaB0Form.substNumRaw, SigmaB0Form.hasStrVar]
      rw [numTermHasStrVar_substNum_var, numTermHasStrVar_substNum_var]
  | .mem t _ => by
      dsimp only [SigmaB0Form.substNumRaw, SigmaB0Form.hasStrVar]; rw [numTermHasStrVar_substNum_var]
  | .neg a => sigmaB0HasStrVar_substNumRaw_var Z x v a
  | .and a b | .or a b => by
      dsimp only [SigmaB0Form.substNumRaw, SigmaB0Form.hasStrVar]
      rw [sigmaB0HasStrVar_substNumRaw_var Z x v a, sigmaB0HasStrVar_substNumRaw_var Z x v b]
  | .bAll y b p | .bEx y b p => by
      dsimp only [SigmaB0Form.substNumRaw]
      split_ifs
      · dsimp only [SigmaB0Form.hasStrVar]; rw [numTermHasStrVar_substNum_var]
      · dsimp only [SigmaB0Form.hasStrVar]
        rw [numTermHasStrVar_substNum_var, sigmaB0HasStrVar_substNumRaw_var Z x v p]

private theorem sigmaB0HasStrVar_substNum_var (Z x v : Nat) (p : SigmaB0Form) :
    (p.substNum x (.var v)).hasStrVar Z = p.hasStrVar Z := by
  dsimp only [SigmaB0Form.substNum]
  rw [sigmaB0HasStrVar_substNumRaw_var, sigmaB0HasStrVar_freshen]

private theorem soFreshen_le_snd_snd :
    ∀ (φ : SOFormula) (renN renS : Nat → Nat) (nextN nextS : Nat),
      nextS ≤ (φ.freshen renN renS nextN nextS).2.2
  | .s0 _, _, _, _, _ => by dsimp only [SOFormula.freshen]; exact le_rfl
  | .bAll x _ φ, renN, renS, nextN, nextS | .bEx x _ φ, renN, renS, nextN, nextS =>
      soFreshen_le_snd_snd φ (updateEnv renN x nextN) renS (nextN + 1) nextS
  | .neg φ, renN, renS, nextN, nextS => soFreshen_le_snd_snd φ renN renS nextN nextS
  | .and a b, renN, renS, nextN, nextS | .or a b, renN, renS, nextN, nextS
  | .imp a b, renN, renS, nextN, nextS =>
      Nat.le_trans (soFreshen_le_snd_snd a renN renS nextN nextS)
        (soFreshen_le_snd_snd b renN renS _ _)
  | .exStr W _ φ, renN, renS, nextN, nextS | .allStr W _ φ, renN, renS, nextN, nextS =>
      Nat.le_trans (Nat.le_succ _)
        (soFreshen_le_snd_snd φ renN (updateEnv renS W nextS) nextN (nextS + 1))

private theorem soHasFreeStrVar_freshen :
    ∀ (φ : SOFormula) (renN renS : Nat → Nat) (nextN nextS Z : Nat),
      (∀ W ≤ φ.maxStrVar, renS W < nextS) →
      ((φ.freshen renN renS nextN nextS).1.hasFreeStrVar Z = true ↔
        ∃ W ≤ φ.maxStrVar, renS W = Z ∧ φ.hasFreeStrVar W = true)
  | .s0 p, _, renS, _, _, Z, _ => by
      dsimp only [SOFormula.freshen, SOFormula.hasFreeStrVar, SOFormula.maxStrVar]
      rw [sigmaB0HasStrVar_freshen, sigmaB0HasStrVar_mapStr]
  | .neg φ, renN, renS, nextN, nextS, Z, hlt =>
      soHasFreeStrVar_freshen φ renN renS nextN nextS Z hlt
  | .and a b, renN, renS, nextN, nextS, Z, hlt
  | .or a b, renN, renS, nextN, nextS, Z, hlt
  | .imp a b, renN, renS, nextN, nextS, Z, hlt => by
      have hge := soFreshen_le_snd_snd a renN renS nextN nextS
      have hlt1 : ∀ W ≤ a.maxStrVar, renS W < nextS :=
        fun W hW => hlt W (Nat.le_trans hW (Nat.le_max_left _ _))
      have hlt2 : ∀ W ≤ b.maxStrVar, renS W < (a.freshen renN renS nextN nextS).2.2 :=
        fun W hW => Nat.lt_of_lt_of_le (hlt W (Nat.le_trans hW (Nat.le_max_right _ _))) hge
      simp only [SOFormula.freshen, SOFormula.hasFreeStrVar, Bool.or_eq_true,
        soHasFreeStrVar_freshen a renN renS nextN nextS Z hlt1,
        soHasFreeStrVar_freshen b renN renS _ _ Z hlt2]
      constructor
      · rintro (⟨W, hW, heq, h1⟩ | ⟨W, hW, heq, h2⟩)
        · exact ⟨W, Nat.le_trans hW (Nat.le_max_left _ _), heq, Or.inl h1⟩
        · exact ⟨W, Nat.le_trans hW (Nat.le_max_right _ _), heq, Or.inr h2⟩
      · rintro ⟨W, _, heq, h1 | h2⟩
        · exact Or.inl ⟨W, soHasFreeStrVar_le_maxStrVar_loc a h1, heq, h1⟩
        · exact Or.inr ⟨W, soHasFreeStrVar_le_maxStrVar_loc b h2, heq, h2⟩
  | .bAll _ b φ, renN, renS, nextN, nextS, Z, hlt
  | .bEx _ b φ, renN, renS, nextN, nextS, Z, hlt => by
      have hltφ : ∀ W ≤ φ.maxStrVar, renS W < nextS :=
        fun W hW => hlt W (Nat.le_trans hW (Nat.le_max_right _ _))
      simp only [SOFormula.freshen, SOFormula.hasFreeStrVar, Bool.or_eq_true,
        numTermHasStrVar_mapVar, numTermHasStrVar_mapStr,
        soHasFreeStrVar_freshen φ _ renS _ nextS Z hltφ]
      constructor
      · rintro (⟨W, hW, heq, h1⟩ | ⟨W, hW, heq, h2⟩)
        · exact ⟨W, Nat.le_trans hW (Nat.le_max_left _ _), heq, Or.inl h1⟩
        · exact ⟨W, Nat.le_trans hW (Nat.le_max_right _ _), heq, Or.inr h2⟩
      · rintro ⟨W, _, heq, h1 | h2⟩
        · exact Or.inl ⟨W, numTermHasStrVar_le_maxStrVar_loc h1, heq, h1⟩
        · exact Or.inr ⟨W, soHasFreeStrVar_le_maxStrVar_loc φ h2, heq, h2⟩
  | .exStr X t φ, renN, renS, nextN, nextS, Z, hlt
  | .allStr X t φ, renN, renS, nextN, nextS, Z, hlt => by
      have hltφ : ∀ W ≤ φ.maxStrVar, updateEnv renS X nextS W < nextS + 1 := by
        intro W hW
        by_cases hWX : W = X
        · subst hWX; simp [updateEnv]
        · simp only [updateEnv, hWX, ↓reduceIte]
          exact Nat.lt_succ_of_lt (hlt W (Nat.le_trans hW
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
      simp only [SOFormula.freshen, SOFormula.hasFreeStrVar, Bool.or_eq_true,
        numTermHasStrVar_mapVar, numTermHasStrVar_mapStr]
      constructor
      · rintro (⟨W, hW, heq, h1⟩ | h2)
        · exact ⟨W, Nat.le_trans hW (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)),
            heq, Or.inl h1⟩
        · split_ifs at h2 with hnv
          have ih := (soHasFreeStrVar_freshen φ renN (updateEnv renS X nextS) nextN (nextS + 1) Z hltφ).mp h2
          rcases ih with ⟨W, hW, heq, hφ⟩
          by_cases hWX : W = X
          · subst hWX; rw [updateEnv_same] at heq; exact absurd heq hnv
          · simp only [updateEnv, hWX, ↓reduceIte] at heq
            exact ⟨W, Nat.le_trans hW (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)),
              heq, Or.inr (by simp [Ne.symm hWX, hφ])⟩
      · rintro ⟨W, _, heq, h1 | h2⟩
        · exact Or.inl ⟨W, numTermHasStrVar_le_maxStrVar_loc h1, heq, h1⟩
        · by_cases hWX : W = X
          · subst hWX; simp at h2
          · simp only [Ne.symm hWX, ↓reduceIte] at h2
            right
            have hne : nextS ≠ Z := by
              rw [← heq]
              exact Nat.ne_of_gt (hlt W (Nat.le_trans (soHasFreeStrVar_le_maxStrVar_loc φ h2)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
            simp only [hne, ↓reduceIte]
            exact (soHasFreeStrVar_freshen φ renN (updateEnv renS X nextS) nextN (nextS + 1) Z hltφ).mpr
              ⟨W, soHasFreeStrVar_le_maxStrVar_loc φ h2, by simp [updateEnv, hWX, heq], h2⟩

private theorem soHasFreeStrVar_freshen_id (Z : Nat) (renN : Nat → Nat) (nextN nextS : Nat)
    (φ : SOFormula) (hlt : φ.maxStrVar < nextS) :
    (φ.freshen renN id nextN nextS).1.hasFreeStrVar Z = φ.hasFreeStrVar Z := by
  apply Bool.eq_iff_iff.mpr
  rw [soHasFreeStrVar_freshen φ renN id nextN nextS Z (fun W hW => Nat.lt_of_le_of_lt hW hlt)]
  constructor
  · rintro ⟨W, _, rfl, h⟩; exact h
  · intro h; exact ⟨Z, soHasFreeStrVar_le_maxStrVar_loc φ h, rfl, h⟩

private theorem soHasFreeStrVar_substNumRaw_var (Z x v : Nat) :
    ∀ φ : SOFormula, (φ.substNumRaw x (.var v)).hasFreeStrVar Z = φ.hasFreeStrVar Z
  | .s0 p => sigmaB0HasStrVar_substNum_var Z x v p
  | .neg φ => soHasFreeStrVar_substNumRaw_var Z x v φ
  | .and a b | .or a b | .imp a b => by
      dsimp only [SOFormula.substNumRaw, SOFormula.hasFreeStrVar]
      rw [soHasFreeStrVar_substNumRaw_var Z x v a, soHasFreeStrVar_substNumRaw_var Z x v b]
  | .bAll _ b φ | .bEx _ b φ => by
      dsimp only [SOFormula.substNumRaw, SOFormula.hasFreeStrVar]
      rw [numTermHasStrVar_substNum_var]
      split_ifs <;> simp [soHasFreeStrVar_substNumRaw_var Z x v φ]
  | .exStr _ t φ | .allStr _ t φ => by
      dsimp only [SOFormula.substNumRaw, SOFormula.hasFreeStrVar]
      rw [numTermHasStrVar_substNum_var, soHasFreeStrVar_substNumRaw_var Z x v φ]

/-- Substituting a numeric variable preserves free string variable occurrences. -/
theorem soHasFreeStrVar_substNum_var (Z x v : Nat) :
    ∀ φ : SOFormula, (φ.substNum x (.var v)).hasFreeStrVar Z = φ.hasFreeStrVar Z
  | .s0 p => sigmaB0HasStrVar_substNum_var Z x v p
  | .neg φ => soHasFreeStrVar_substNum_var Z x v φ
  | .and a b | .or a b | .imp a b => by
      dsimp only [SOFormula.substNum, SOFormula.hasFreeStrVar]
      rw [soHasFreeStrVar_substNum_var Z x v a, soHasFreeStrVar_substNum_var Z x v b]
  | .bAll y b φ | .bEx y b φ => by
      dsimp only [SOFormula.substNum]
      split_ifs
      · dsimp only [SOFormula.hasFreeStrVar]; rw [numTermHasStrVar_substNum_var]
      · dsimp only [SOFormula.hasFreeStrVar]
        rw [numTermHasStrVar_substNum_var, soHasFreeStrVar_substNumRaw_var,
          soHasFreeStrVar_freshen_id Z _ _ _ φ (by dsimp only [numTermMaxStrVar]; omega)]
      · dsimp only [SOFormula.hasFreeStrVar]
        rw [numTermHasStrVar_substNum_var, soHasFreeStrVar_substNum_var Z x v φ]
  | .exStr W t φ | .allStr W t φ => by
      have hnv : NumTerm.hasStrVar W (.var v) = false := rfl
      dsimp only [SOFormula.substNum]
      rw [hnv]; simp only [Bool.false_eq_true, ↓reduceIte, SOFormula.hasFreeStrVar]
      rw [numTermHasStrVar_substNum_var, soHasFreeStrVar_substNum_var Z x v φ]

/-! ### Freshness, Substitution Transport, and Structural Eliminators -/

private theorem checkH0_adaptSubstNumVar_aux (pol : Bool) (x v₁ v₂ m : Nat) (ψ : SOFormula)
    (r : HVal0) (ρ : Nat → Nat) (σ : Nat → Word)
    (hv₁ : ψ.maxNumVar < v₁) (hv₂ : ψ.maxNumVar < v₂)
    (hne : v₂ = v₁ ∨ r.usedFreeNumVar (ψ.substNum x (.var v₁)) v₂ = false)
    (hcheck : evalSymBool0 (updateEnv ρ v₁ m) σ
      (checkH0 pol (ψ.substNum x (.var v₁)) r) = true) :
    let φ₁ := ψ.substNum x (.var v₁)
    let φ₂ := ψ.substNum x (.var v₂)
    let freshN := max v₂ (max φ₂.maxNumVar r.maxVar) + 1
    let symN := freshN + r.numBinders
    let freshS := max φ₂.strCap r.maxStrVar + 1
    evalSymBool0 (updateEnv ρ v₂ m) σ
      (checkH0 pol φ₂ (adaptH0Vars φ₁ φ₂ (updateEnv id v₁ v₂) id freshN symN freshS r)) = true := by
  intro φ₁ φ₂ freshN symN freshS
  have hrel : FormulaRel (updateEnv ρ v₁ m) (updateEnv ρ v₂ m) σ σ φ₁ φ₂ :=
    formulaRel_substNum_var_both hv₁ hv₂ (formulaRel_refl (updateEnv ρ x m) σ ψ)
  refine checkH0_congr_vars pol φ₁ φ₂ r (updateEnv id v₁ v₂) id freshN symN freshS
    (updateEnv ρ v₁ m) (updateEnv ρ v₂ m) σ σ hrel
    (by dsimp only [freshN]; omega) (by dsimp only [symN]; exact le_refl _)
    (by dsimp only [freshS]; omega) ?_ ?_ ?_ hcheck
  · intro y hy
    by_cases hyv : y = v₁
    · subst hyv; simp only [updateEnv_same]; dsimp only [symN, freshN]; omega
    · simp only [updateEnv, hyv, ↓reduceIte, id]; dsimp only [symN, freshN]; omega
  · intro u hu
    have hle : u ≤ r.maxVar := usedFreeNumVar_le_maxVar hu
    by_cases huv1 : u = v₁
    · subst huv1
      simp only [updateEnv_same]
      exact ⟨fun ⟨h1, _⟩ => by dsimp only [freshN] at h1; omega, trivial⟩
    · simp only [updateEnv, huv1, ↓reduceIte, id]
      have huv2 : u ≠ v₂ := by
        intro hEq; subst hEq
        rcases hne with rfl | hfalse
        · exact huv1 rfl
        · rw [hfalse] at hu; cases hu
      simp only [updateEnv, huv1, huv2, ↓reduceIte]
      exact ⟨fun ⟨h1, _⟩ => by dsimp only [freshN] at h1; omega, trivial⟩
  · intro W hW
    have hle : W ≤ r.maxStrVar := usedFreeStrVar_le_maxStrVar W φ₁ r hW
    exact ⟨by dsimp only [freshS, id]; omega, rfl⟩

/-- Adapt a `checkH0` witness from `ψ.substNum x (.var v₁)` at `(updateEnv ρ v₁ m, σ)` to
    `ψ.substNum x (.var v₂)` at `(updateEnv ρ v₂ m, σ)` when `v₂` is fresh for `ψ` and unused by `r`. -/
def adaptSubstNumVar (x v₁ v₂ : Nat) (ψ : SOFormula) (r : HVal0) : HVal0 :=
  let φ₁ := ψ.substNum x (.var v₁)
  let φ₂ := ψ.substNum x (.var v₂)
  let freshN := max v₂ (max φ₂.maxNumVar r.maxVar) + 1
  let symN := freshN + r.numBinders
  let freshS := max φ₂.strCap r.maxStrVar + 1
  adaptH0Vars φ₁ φ₂ (updateEnv id v₁ v₂) id freshN symN freshS r

/-- Soundness of `adaptSubstNumVar`. -/
theorem checkH0_adaptSubstNumVar (pol : Bool) (x v₁ v₂ m : Nat) (ψ : SOFormula)
    (r : HVal0) (ρ : Nat → Nat) (σ : Nat → Word)
    (hv₁ : ψ.maxNumVar < v₁) (hv₂ : ψ.maxNumVar < v₂)
    (hne : v₂ = v₁ ∨ r.usedFreeNumVar (ψ.substNum x (.var v₁)) v₂ = false)
    (hcheck : evalSymBool0 (updateEnv ρ v₁ m) σ
      (checkH0 pol (ψ.substNum x (.var v₁)) r) = true) :
    evalSymBool0 (updateEnv ρ v₂ m) σ
      (checkH0 pol (ψ.substNum x (.var v₂)) (adaptSubstNumVar x v₁ v₂ ψ r)) = true :=
  checkH0_adaptSubstNumVar_aux pol x v₁ v₂ m ψ r ρ σ hv₁ hv₂ hne hcheck

/-- Adapt a `checkH0` witness from `ψ.substNum x (.var v₁)` at `(updateEnv ρ v₁ m, σ)` to
    `ψ.substNum x (.var z)` at `(updateEnv (updateEnv ρ z' (ρ z)) z m, σ)`, saving `ρ z` in `z'`. -/
def adaptSubstNumVarSave (x v₁ z z' : Nat) (ψ : SOFormula) (r : HVal0) : HVal0 :=
  let φ₁ := ψ.substNum x (.var v₁)
  let φ₂ := ψ.substNum x (.var z)
  let freshN := max z' (max φ₂.maxNumVar r.maxVar) + 1
  let symN := freshN + r.numBinders
  let freshS := max φ₂.strCap r.maxStrVar + 1
  adaptH0Vars φ₁ φ₂ (fun u => if u = v₁ then z else if u = z then z' else u) id
    freshN symN freshS r

/-- Soundness of `adaptSubstNumVarSave`. -/
theorem checkH0_adaptSubstNumVarSave (pol : Bool) (x v₁ z z' m : Nat) (ψ : SOFormula)
    (r : HVal0) (ρ : Nat → Nat) (σ : Nat → Word)
    (hv₁ : ψ.maxNumVar < v₁) (hz : ψ.maxNumVar < z)
    (hzz' : z < z') (hrz' : r.maxVar < z')
    (hcheck : evalSymBool0 (updateEnv ρ v₁ m) σ
      (checkH0 pol (ψ.substNum x (.var v₁)) r) = true) :
    evalSymBool0 (updateEnv (updateEnv ρ z' (ρ z)) z m) σ
      (checkH0 pol (ψ.substNum x (.var z)) (adaptSubstNumVarSave x v₁ z z' ψ r)) = true := by
  dsimp only [adaptSubstNumVarSave]
  set φ₁ := ψ.substNum x (.var v₁)
  set φ₂ := ψ.substNum x (.var z)
  set freshN := max z' (max φ₂.maxNumVar r.maxVar) + 1
  set symN := freshN + r.numBinders
  set freshS := max φ₂.strCap r.maxStrVar + 1
  set renN : Nat → Nat := fun u => if u = v₁ then z else if u = z then z' else u
  have hrel : FormulaRel (updateEnv ρ v₁ m) (updateEnv (updateEnv ρ z' (ρ z)) z m) σ σ φ₁ φ₂ := by
    have hmid : FormulaRel (updateEnv ρ x m) (updateEnv (updateEnv ρ z' (ρ z)) x m) σ σ ψ ψ := by
      by_cases hxz' : x = z'
      · rw [hxz']
        have heq : updateEnv (updateEnv ρ z' (ρ z)) z' m = updateEnv ρ z' m := by
          funext u; by_cases hu : u = z' <;> simp [updateEnv, hu]
        rw [heq]; exact formulaRel_refl (updateEnv ρ z' m) σ ψ
      · have hz'free : soHasFreeNumVar z' ψ = false :=
          soHasFreeNumVar_false_of_hasAnyNumVar_false ψ (soHasAnyNumVar_of_gt ψ (Nat.lt_trans hz hzz'))
        have hc : updateEnv (updateEnv ρ z' (ρ z)) x m =
            updateEnv (updateEnv ρ x m) z' (ρ z) := by
          funext u
          by_cases h2 : u = z'
          · rw [h2]; simp [updateEnv, Ne.symm hxz']
          by_cases h1 : u = x
          · rw [h1]; simp [updateEnv, hxz']
          · simp [updateEnv, h1, h2]
        rw [hc]
        exact formulaRel_updateNum_unused_right z' (ρ z) hz'free
          (formulaRel_refl (updateEnv ρ x m) σ ψ)
    exact formulaRel_substNum_var_both hv₁ hz hmid
  refine checkH0_congr_vars pol φ₁ φ₂ r renN id freshN symN freshS
    (updateEnv ρ v₁ m) (updateEnv (updateEnv ρ z' (ρ z)) z m) σ σ hrel
    (by dsimp only [freshN]; omega) (by dsimp only [symN]; exact le_refl _)
    (by dsimp only [freshS]; omega) ?_ ?_ ?_ hcheck
  · intro y hy
    dsimp only [renN]
    split_ifs <;> dsimp only [symN, freshN] <;> omega
  · intro u hu
    have hle : u ≤ r.maxVar := usedFreeNumVar_le_maxVar hu
    dsimp only [renN]
    by_cases huv1 : u = v₁
    · refine ⟨fun ⟨h1, _⟩ => by simp only [huv1, ↓reduceIte] at h1; dsimp only [freshN] at h1; omega,
        by simp [huv1, updateEnv]⟩
    · by_cases huz : u = z
      · have hzv1 : z ≠ v₁ := fun h => huv1 (huz.trans h)
        have hne1 : z' ≠ z := Nat.ne_of_gt hzz'
        refine ⟨fun ⟨h1, _⟩ => by
          rw [huz] at h1; simp only [hzv1, ↓reduceIte] at h1; dsimp only [freshN] at h1; omega,
          by rw [huz]; simp [hzv1, hne1, updateEnv]⟩
      · have huz' : u ≠ z' := Nat.ne_of_lt (Nat.lt_of_le_of_lt hle hrz')
        refine ⟨fun ⟨h1, _⟩ => by
          simp only [huv1, huz, ↓reduceIte] at h1; dsimp only [freshN] at h1; omega,
          by simp [huv1, huz, huz', updateEnv]⟩
  · intro W hW
    have hle : W ≤ r.maxStrVar := usedFreeStrVar_le_maxStrVar W φ₁ r hW
    exact ⟨by dsimp only [freshS, id]; omega, rfl⟩

/-- Adapt an arbitrary `checkH0` witness for `γ` from `(ρ, σ)` to
    `(updateEnv (updateEnv ρ z' (ρ z)) z m, σ)` when `z, z'` are not free in `γ` and `h.maxVar < z'`. -/
def adaptInputNumSave (γ : SOFormula) (z z' : Nat) (h : HVal0) : HVal0 :=
  let freshN := max z' (max γ.maxNumVar h.maxVar) + 1
  let symN := freshN + h.numBinders
  let freshS := max γ.strCap h.maxStrVar + 1
  adaptH0Vars γ γ (updateEnv id z z') id freshN symN freshS h

/-- Soundness of `adaptInputNumSave`. -/
theorem checkH0_adaptInputNumSave (pol : Bool) (γ : SOFormula) (z z' m : Nat) (h : HVal0)
    (ρ : Nat → Nat) (σ : Nat → Word)
    (hz : soHasFreeNumVar z γ = false) (hz' : soHasFreeNumVar z' γ = false)
    (hzz' : z ≠ z') (hhz' : h.maxVar < z')
    (hcheck : evalSymBool0 ρ σ (checkH0 pol γ h) = true) :
    evalSymBool0 (updateEnv (updateEnv ρ z' (ρ z)) z m) σ
      (checkH0 pol γ (adaptInputNumSave γ z z' h)) = true := by
  dsimp only [adaptInputNumSave]
  set freshN := max z' (max γ.maxNumVar h.maxVar) + 1
  set symN := freshN + h.numBinders
  set freshS := max γ.strCap h.maxStrVar + 1
  have hrel : FormulaRel ρ (updateEnv (updateEnv ρ z' (ρ z)) z m) σ σ γ γ :=
    formulaRel_updateNum_unused_right z m hz
      (formulaRel_updateNum_unused_right z' (ρ z) hz' (formulaRel_refl ρ σ γ))
  refine checkH0_congr_vars pol γ γ h (updateEnv id z z') id freshN symN freshS
    ρ (updateEnv (updateEnv ρ z' (ρ z)) z m) σ σ hrel
    (by dsimp only [freshN]; omega) (by dsimp only [symN]; exact le_refl _)
    (by dsimp only [freshS]; omega) ?_ ?_ ?_ hcheck
  · intro y hy
    by_cases hyz : y = z
    · simp only [updateEnv, hyz, ↓reduceIte]; dsimp only [symN, freshN]; omega
    · simp only [updateEnv, hyz, ↓reduceIte, id]; dsimp only [symN, freshN]; omega
  · intro u hu
    have hle : u ≤ h.maxVar := usedFreeNumVar_le_maxVar hu
    by_cases huz : u = z
    · refine ⟨fun ⟨h1, _⟩ => by
        simp only [updateEnv, huz, ↓reduceIte] at h1; dsimp only [freshN] at h1; omega,
        by simp [updateEnv, huz, Ne.symm hzz']⟩
    · have huz' : u ≠ z' := Nat.ne_of_lt (Nat.lt_of_le_of_lt hle hhz')
      refine ⟨fun ⟨h1, _⟩ => by
        simp only [updateEnv, huz, ↓reduceIte, id] at h1; dsimp only [freshN] at h1; omega,
        by simp [updateEnv, huz, huz', id]⟩
  · intro W hW
    have hle : W ≤ h.maxStrVar := usedFreeStrVar_le_maxStrVar W γ h hW
    exact ⟨by dsimp only [freshS, id]; omega, rfl⟩

/-- Adapt an arbitrary `checkH0` witness for `γ` from `(ρ, σ)` to
    `(ρ, updateEnv (updateEnv σ Z' (σ Z)) Z w)` when `Z, Z'` are not free in `γ` and `h.maxStrVar < Z'`. -/
def adaptInputStrSave (γ : SOFormula) (Z Z' : Nat) (h : HVal0) : HVal0 :=
  let freshN := max γ.maxNumVar h.maxVar + 1
  let symN := freshN + h.numBinders
  let freshS := max (Z' + 1) (max γ.strCap h.maxStrVar + 1)
  adaptH0Vars γ γ id (updateEnv id Z Z') freshN symN freshS h

/-- Soundness of `adaptInputStrSave`. -/
theorem checkH0_adaptInputStrSave (pol : Bool) (γ : SOFormula) (Z Z' : Nat) (w : Word) (h : HVal0)
    (ρ : Nat → Nat) (σ : Nat → Word)
    (hZ : γ.hasFreeStrVar Z = false) (hZ' : γ.hasFreeStrVar Z' = false)
    (hZZ' : Z ≠ Z') (hhZ' : h.maxStrVar < Z')
    (hcheck : evalSymBool0 ρ σ (checkH0 pol γ h) = true) :
    evalSymBool0 ρ (updateEnv (updateEnv σ Z' (σ Z)) Z w)
      (checkH0 pol γ (adaptInputStrSave γ Z Z' h)) = true := by
  dsimp only [adaptInputStrSave]
  set freshN := max γ.maxNumVar h.maxVar + 1
  set symN := freshN + h.numBinders
  set freshS := max (Z' + 1) (max γ.strCap h.maxStrVar + 1)
  have hrel : FormulaRel ρ ρ σ (updateEnv (updateEnv σ Z' (σ Z)) Z w) γ γ :=
    formulaRel_updateStr_unused_right Z w hZ
      (formulaRel_updateStr_unused_right Z' (σ Z) hZ' (formulaRel_refl ρ σ γ))
  refine checkH0_congr_vars pol γ γ h id (updateEnv id Z Z') freshN symN freshS
    ρ ρ σ (updateEnv (updateEnv σ Z' (σ Z)) Z w) hrel
    (by dsimp only [freshN]; omega) (by dsimp only [symN]; exact le_refl _)
    (by dsimp only [freshS]; omega)
    (fun y hy => by dsimp only [id, symN, freshN]; omega)
    (fun u hu => by
      have hle : u ≤ h.maxVar := usedFreeNumVar_le_maxVar hu
      exact ⟨fun ⟨h1, _⟩ => by dsimp only [id, freshN] at h1; omega, rfl⟩)
    (fun W hW => by
      have hle : W ≤ h.maxStrVar := usedFreeStrVar_le_maxStrVar W γ h hW
      by_cases hWZ : W = Z
      · exact ⟨by simp only [updateEnv, hWZ, ↓reduceIte]; dsimp only [freshS]; omega,
          by simp [updateEnv, hWZ, Ne.symm hZZ']⟩
      · have hWZ' : W ≠ Z' := Nat.ne_of_lt (Nat.lt_of_le_of_lt hle hhZ')
        exact ⟨by simp only [updateEnv, hWZ, ↓reduceIte, id]; dsimp only [freshS]; omega,
          by simp [updateEnv, hWZ, hWZ', id]⟩)
    hcheck

/-- Adapt a `checkH0` witness for `φ` at `(ρ, updateEnv σ Y w)` to `φ.renameStr Y Z` at
    `(ρ, updateEnv (updateEnv σ Z' (σ Z)) Z w)` (`Z = Y ∨ φ.hasStrVar Z = false`, `Z' > ...`). -/
def adaptRenameStrSave (φ : SOFormula) (Y Z Z' : Nat) (h : HVal0) : HVal0 :=
  let φ₂ := φ.renameStr Y Z
  let freshN := max φ₂.maxNumVar h.maxVar + 1
  let symN := freshN + h.numBinders
  let freshS := max (max Z Z' + 1) (max φ₂.strCap h.maxStrVar + 1)
  adaptH0Vars φ φ₂ id (fun W => if W = Y then Z else if W = Z then Z' else W)
    freshN symN freshS h

/-- Soundness of `adaptRenameStrSave`. -/
theorem checkH0_adaptRenameStrSave (pol : Bool) (φ : SOFormula) (Y Z Z' : Nat) (w : Word) (h : HVal0)
    (ρ : Nat → Nat) (σ : Nat → Word)
    (hZφ : Z = Y ∨ φ.hasStrVar Z = false)
    (hZ'φ : φ.hasFreeStrVar Z' = false)
    (hYZ' : Y ≠ Z') (hZZ' : Z ≠ Z') (hhZ' : h.maxStrVar < Z')
    (hcheck : evalSymBool0 ρ (updateEnv σ Y w) (checkH0 pol φ h) = true) :
    evalSymBool0 ρ (updateEnv (updateEnv σ Z' (σ Z)) Z w)
      (checkH0 pol (φ.renameStr Y Z) (adaptRenameStrSave φ Y Z Z' h)) = true := by
  dsimp only [adaptRenameStrSave]
  set φ₂ := φ.renameStr Y Z
  set freshN := max φ₂.maxNumVar h.maxVar + 1
  set symN := freshN + h.numBinders
  set freshS := max (max Z Z' + 1) (max φ₂.strCap h.maxStrVar + 1)
  set renS : Nat → Nat := fun W => if W = Y then Z else if W = Z then Z' else W
  have hZb : Z = Y ∨ φ.hasBoundStrVar Z = false :=
    hZφ.imp id (SOFormula.hasBoundStrVar_false_of_hasStrVar_false φ)
  have hrel : FormulaRel ρ ρ (updateEnv σ Y w) (updateEnv (updateEnv σ Z' (σ Z)) Z w) φ φ₂ := by
    have hr := formulaRel_renameStr_left Y Z φ ρ (updateEnv (updateEnv σ Z' (σ Z)) Z w) hZb
    simp only [updateEnv_same] at hr
    refine formulaRel_symm (formulaRel_trans hr ?_)
    rcases hZφ with rfl | hnoZ
    · have heq : updateEnv (updateEnv (updateEnv σ Z' (σ Z)) Z w) Z w =
          updateEnv (updateEnv σ Z' (σ Z)) Z w := by
        funext u; by_cases hu : u = Z <;> simp [updateEnv, hu]
      rw [heq]
      have hc : updateEnv (updateEnv σ Z' (σ Z)) Z w =
          updateEnv (updateEnv σ Z w) Z' (σ Z) := by
        funext W
        by_cases h2 : W = Z'
        · rw [h2]; simp [updateEnv, Ne.symm hZZ']
        · by_cases h1 : W = Z
          · rw [h1]; simp [updateEnv, hZZ']
          · simp [updateEnv, h1, h2]
      rw [hc]
      exact formulaRel_updateStr_unused_left Z' (σ Z) hZ'φ (formulaRel_refl ρ (updateEnv σ Z w) φ)
    · by_cases hZY' : Z = Y
      · subst hZY'
        have heq : updateEnv (updateEnv (updateEnv σ Z' (σ Z)) Z w) Z w =
            updateEnv (updateEnv σ Z' (σ Z)) Z w := by
          funext u; by_cases hu : u = Z <;> simp [updateEnv, hu]
        rw [heq]
        have hc : updateEnv (updateEnv σ Z' (σ Z)) Z w =
            updateEnv (updateEnv σ Z w) Z' (σ Z) := by
          funext W
          by_cases h2 : W = Z'
          · rw [h2]; simp [updateEnv, Ne.symm hZZ']
          · by_cases h1 : W = Z
            · rw [h1]; simp [updateEnv, hZZ']
            · simp [updateEnv, h1, h2]
        rw [hc]
        exact formulaRel_updateStr_unused_left Z' (σ Z) hZ'φ (formulaRel_refl ρ (updateEnv σ Z w) φ)
      · have hfz : φ.hasFreeStrVar Z = false := SOFormula.hasFreeStrVar_false_of_hasStrVar_false φ hnoZ
        have hc : updateEnv (updateEnv (updateEnv σ Z' (σ Z)) Z w) Y w =
            updateEnv (updateEnv (updateEnv σ Y w) Z w) Z' (σ Z) := by
          funext W
          by_cases h3 : W = Z'
          · rw [h3]; simp [updateEnv, Ne.symm hYZ', Ne.symm hZZ']
          · by_cases h1 : W = Y
            · rw [h1]; simp [updateEnv, hZY', hYZ']
            · by_cases h2 : W = Z
              · rw [h2]; simp [updateEnv, Ne.symm hZY', hZZ']
              · simp [updateEnv, h1, h2, h3]
        rw [hc]
        exact formulaRel_updateStr_unused_left Z' (σ Z) hZ'φ
          (formulaRel_updateStr_unused_left Z w hfz (formulaRel_refl ρ (updateEnv σ Y w) φ))
  refine checkH0_congr_vars pol φ φ₂ h id renS freshN symN freshS
    ρ ρ (updateEnv σ Y w) (updateEnv (updateEnv σ Z' (σ Z)) Z w) hrel
    (by dsimp only [freshN]; omega) (by dsimp only [symN]; exact le_refl _)
    (by dsimp only [freshS]; omega)
    (fun y hy => by dsimp only [id, symN, freshN]; omega)
    (fun u hu => by
      have hle : u ≤ h.maxVar := usedFreeNumVar_le_maxVar hu
      exact ⟨fun ⟨h1, _⟩ => by dsimp only [id, freshN] at h1; omega, rfl⟩)
    (fun W hW => by
      have hle : W ≤ h.maxStrVar := usedFreeStrVar_le_maxStrVar W φ h hW
      dsimp only [renS]
      by_cases hWY : W = Y
      · exact ⟨by rw [hWY]; simp only [↓reduceIte]; dsimp only [freshS]; omega,
          by rw [hWY]; simp [updateEnv]⟩
      · by_cases hWZ : W = Z
        · have hZY : Z ≠ Y := fun h => hWY (hWZ.trans h)
          exact ⟨by rw [hWZ]; simp only [hZY, ↓reduceIte]; dsimp only [freshS]; omega,
            by rw [hWZ]; simp [hZY, Ne.symm hZZ', updateEnv]⟩
        · have hWZ' : W ≠ Z' := Nat.ne_of_lt (Nat.lt_of_le_of_lt hle hhZ')
          exact ⟨by simp only [hWY, hWZ, ↓reduceIte]; dsimp only [freshS]; omega,
            by simp [hWY, hWZ, hWZ', updateEnv]⟩)
    hcheck

private theorem hasNoStrQuant_substNum_eq (x : Nat) (s : NumTerm) (ψ : SOFormula) :
    hasNoStrQuant (ψ.substNum x s) = hasNoStrQuant ψ :=
  formulaRel_hasNoStrQuant (formulaRel_substNum_left x s ψ (fun _ => 0) (fun _ => []))

/-- Substitute an arbitrary `NumTerm` `s` for `x` inside a `.lamBAll z body` witness (`bAllL` / `bExR`). -/
def elimLamBAllSubst (x : Nat) (s : NumTerm) (ψ : SOFormula) : HVal0 → HVal0
  | .lamBAll z body =>
      let φ₁ := ψ.substNum x (.var z)
      let φ₂ := ψ.substNum x s
      let z' := max φ₂.maxNumVar (max s.maxVar body.maxVar) + 1
      let freshN := max z' φ₂.maxNumVar + 1
      let symN := freshN + body.numBinders
      let freshS := max φ₂.strCap body.maxStrVar + 1
      .letNum z' (.term s) (adaptH0Vars φ₁ φ₂ (updateEnv id z z') id freshN symN freshS body)
  | _ => .unit

/-- Soundness of `elimLamBAllSubst` for both `(true, .bAll x b ψ)` and `(false, .bEx x b ψ)`. -/
theorem checkH0_elimLamBAllSubst (pol : Bool) (x : Nat) (b s : NumTerm) (ψ : SOFormula)
    (h : HVal0) (ρ : Nat → Nat) (σ : Nat → Word)
    (hns : hasNoStrQuant (if pol then .bAll x b ψ else .bEx x b ψ) = false)
    (hnot : ∀ c p q, h ≠ .ite c p q) (hln : ∀ y n body, h ≠ .letNum y n body)
    (hlm : ∀ y t c body, h ≠ .letMin y t c body) (hls : ∀ Z g body, h ≠ .letStr Z g body)
    (hlt : s.eval ρ σ < b.eval ρ σ)
    (hcheck : evalSymBool0 ρ σ (checkH0 pol (if pol then .bAll x b ψ else .bEx x b ψ) h) = true) :
    evalSymBool0 ρ σ (checkH0 pol (ψ.substNum x s) (elimLamBAllSubst x s ψ h)) = true := by
  have hnsψ_base : hasNoStrQuant ψ = false := by cases pol <;> exact hns
  have hnsψ : hasNoStrQuant (ψ.substNum x s) = false := by
    rw [hasNoStrQuant_substNum_eq]; exact hnsψ_base
  have hguard_body : ∀ {z : Nat} {body : HVal0},
      evalSymBool0 ρ σ (checkH0 pol (if pol then .bAll x b ψ else .bEx x b ψ) (.lamBAll z body)) = true →
      ((soHasFreeNumVar z ψ && decide (z ≠ x)) || numTermHasVar z b) = false := by
    intro z body hc
    cases hb : (soHasFreeNumVar z ψ && decide (z ≠ x)) || numTermHasVar z b
    · rfl
    · cases pol with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hc
          rw [checkH0.eq_def] at hc
          simp only [hnsψ_base, hasNoStrQuant, Bool.false_eq_true, ↓reduceIte] at hc
          rw [hb] at hc
          simp [evalSymBool0, satSigmaB0] at hc
      | true =>
          simp only [↓reduceIte] at hc
          rw [checkH0.eq_def] at hc
          simp only [hnsψ_base, hasNoStrQuant, Bool.false_eq_true, ↓reduceIte] at hc
          rw [hb] at hc
          simp [evalSymBool0, satSigmaB0] at hc
  cases h with
  | ite c p q => exact absurd rfl (hnot c p q)
  | letNum y n body => exact absurd rfl (hln y n body)
  | letMin y t c body => exact absurd rfl (hlm y t c body)
  | letStr Z g body => exact absurd rfl (hls Z g body)
  | unit | pair _ _ | num _ _ | str _ _ =>
      cases pol <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at hns hcheck;
         rw [checkH0.eq_def] at hcheck;
         simp [hns, evalSymBool0, satSigmaB0] at hcheck)
  | lamBAll z body =>
      have hguard := hguard_body hcheck
      have hz_free : z = x ∨ soHasFreeNumVar z ψ = false := by
        simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hguard
        tauto
      have hm_ev : evalSymBool0 (updateEnv ρ z (s.eval ρ σ)) σ
          (checkH0 pol (ψ.substNum x (.var z)) body) = true := by
        cases pol
        · simp only [Bool.false_eq_true, ↓reduceIte] at hns hcheck
          rw [checkH0.eq_def] at hcheck
          simp only [hns, Bool.false_eq_true, ↓reduceIte, hguard] at hcheck
          set sub := checkH0 false (ψ.substNum x (.var z)) body
          set v := max z (max x (max ψ.maxNumVar (max b.maxVar sub.maxVar))) + 1
          rw [evalSymBool0_bAll_renameVar0 z v b sub (by omega) (by omega)] at hcheck
          exact hcheck (s.eval ρ σ) hlt
        · simp only [↓reduceIte] at hns hcheck
          rw [checkH0.eq_def] at hcheck
          simp only [hns, Bool.false_eq_true, ↓reduceIte, hguard] at hcheck
          set sub := checkH0 true (ψ.substNum x (.var z)) body
          set v := max z (max x (max ψ.maxNumVar (max b.maxVar sub.maxVar))) + 1
          rw [evalSymBool0_bAll_renameVar0 z v b sub (by omega) (by omega)] at hcheck
          exact hcheck (s.eval ρ σ) hlt
      dsimp only [elimLamBAllSubst]
      set φ₁ := ψ.substNum x (.var z)
      set φ₂ := ψ.substNum x s
      set z' := max φ₂.maxNumVar (max s.maxVar body.maxVar) + 1
      set freshN := max z' φ₂.maxNumVar + 1
      set symN := freshN + body.numBinders
      set freshS := max φ₂.strCap body.maxStrVar + 1
      have hz'free : soHasFreeNumVar z' φ₂ = false :=
        soHasFreeNumVar_false_of_hasAnyNumVar_false φ₂ (soHasAnyNumVar_of_gt φ₂ (by omega))
      rw [checkH0.eq_def]
      simp only [hnsψ, hz'free, Bool.false_eq_true, ↓reduceIte, evalSymBool0]
      have hseval : evalSymNum0 ρ σ (.term s) = s.eval ρ σ := rfl
      rw [hseval]
      have hrel : FormulaRel (updateEnv ρ z (s.eval ρ σ)) (updateEnv ρ z' (s.eval ρ σ)) σ σ φ₁ φ₂ := by
        have h1 := formulaRel_substNum_left x (.var z) ψ (updateEnv ρ z (s.eval ρ σ)) σ
        simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same] at h1
        have h2 : FormulaRel (updateEnv (updateEnv ρ z (s.eval ρ σ)) x (s.eval ρ σ))
            (updateEnv ρ x (s.eval ρ σ)) σ σ ψ ψ := by
          rcases hz_free with rfl | hzψ
          · rw [SecondOrderPSpaceExpArith.updateEnv_idem]; exact formulaRel_refl _ σ ψ
          · by_cases hzx : z = x
            · subst hzx; rw [SecondOrderPSpaceExpArith.updateEnv_idem]; exact formulaRel_refl _ σ ψ
            · rw [SecondOrderPSpaceExpArith.updateEnv_comm ρ (s.eval ρ σ) (s.eval ρ σ) hzx]
              exact formulaRel_updateNum_unused_left z (s.eval ρ σ) hzψ (formulaRel_refl _ σ ψ)
        have h3 := formulaRel_substNum_right x s ψ ρ σ
        have h13 := formulaRel_trans h1 (formulaRel_trans h2 h3)
        exact formulaRel_updateNum_unused_right z' (s.eval ρ σ) hz'free h13
      refine checkH0_congr_vars pol φ₁ φ₂ body (updateEnv id z z') id freshN symN freshS
        (updateEnv ρ z (s.eval ρ σ)) (updateEnv ρ z' (s.eval ρ σ)) σ σ hrel
        (by dsimp only [freshN]; omega) (by dsimp only [symN]; exact le_refl _)
        (by dsimp only [freshS]; omega) ?_ ?_ ?_ hm_ev
      · intro y hy
        by_cases hyz : y = z
        · subst hyz; simp only [updateEnv_same]; dsimp only [symN, freshN]; omega
        · simp only [updateEnv, hyz, ↓reduceIte, id]; dsimp only [symN, freshN]; omega
      · intro u hu
        have hle : u ≤ body.maxVar := usedFreeNumVar_le_maxVar hu
        by_cases huz : u = z
        · refine ⟨fun ⟨h1, _⟩ => by
            simp only [updateEnv, huz, ↓reduceIte] at h1; dsimp only [freshN] at h1; omega,
            by simp [updateEnv, huz]⟩
        · have huz' : u ≠ z' := Nat.ne_of_lt (Nat.lt_of_le_of_lt hle (by dsimp only [z']; omega))
          refine ⟨fun ⟨h1, _⟩ => by
            simp only [updateEnv, huz, ↓reduceIte, id] at h1; dsimp only [freshN] at h1; omega,
            by simp [updateEnv, huz, huz', id]⟩
      · intro W hW
        have hle : W ≤ body.maxStrVar := usedFreeStrVar_le_maxStrVar W φ₁ body hW
        exact ⟨by dsimp only [freshS, id]; omega, rfl⟩

/-- Wrap a witness `r` for `ψ.substNum x s` into a `.num (.term s) ...` witness for
    `.bEx x b ψ` (`pol = true`) or `.bAll x b ψ` (`pol = false`). -/
def wrapNumSubstTerm (x : Nat) (s : NumTerm) (ψ : SOFormula) (r : HVal0) : HVal0 :=
  let φ₁ := ψ.substNum x s
  let freshN := max φ₁.maxNumVar (max x (max ψ.maxNumVar r.maxVar)) + 1
  let symN := freshN + r.numBinders
  let freshS := max φ₁.strCap (max (ψ.maxStrVar + 2 * (ψ.bAllCount + 1) * ψ.strQuantCount) r.maxStrVar) + 1
  let r₀ := adaptH0Vars φ₁ (ψ.substNum x (.var symN)) id id freshN symN freshS r
  .num (.term s) (.letNum symN (.term (.var 0)) r₀)

/-- Soundness of `wrapNumSubstTerm`. -/
theorem checkH0_wrapNumSubstTerm (pol : Bool) (x : Nat) (b s : NumTerm) (ψ : SOFormula) (r : HVal0)
    (ρ : Nat → Nat) (σ : Nat → Word)
    (hnsψ : hasNoStrQuant ψ = false)
    (hlt : s.eval ρ σ < b.eval ρ σ)
    (hcheck : evalSymBool0 ρ σ (checkH0 pol (ψ.substNum x s) r) = true) :
    evalSymBool0 ρ σ (checkH0 pol (if pol then .bEx x b ψ else .bAll x b ψ)
      (wrapNumSubstTerm x s ψ r)) = true := by
  have hnsOuter : hasNoStrQuant (if pol then SOFormula.bEx x b ψ else SOFormula.bAll x b ψ) = false := by
    cases pol <;> exact hnsψ
  dsimp only [wrapNumSubstTerm]
  set φ₁ := ψ.substNum x s
  set freshN := max φ₁.maxNumVar (max x (max ψ.maxNumVar r.maxVar)) + 1
  set symN := freshN + r.numBinders
  set freshS := max φ₁.strCap (max (ψ.maxStrVar + 2 * (ψ.bAllCount + 1) * ψ.strQuantCount) r.maxStrVar) + 1
  set r₀ := adaptH0Vars φ₁ (ψ.substNum x (.var symN)) id id freshN symN freshS r
  set r' := HVal0.letNum symN (.term (.var 0)) r₀
  set v := max x (max ψ.maxNumVar r'.maxVar) + 1
  have hr'_ge : symN ≤ r'.maxVar := by dsimp only [r', HVal0.maxVar]; omega
  have hv_sym : symN < v := by omega
  have hsym_gtψ : ψ.maxNumVar < symN := by dsimp only [symN, freshN]; omega
  have hv_gtψ : ψ.maxNumVar < v := Nat.lt_trans hsym_gtψ hv_sym
  have hr₀_eq : r₀ = adaptH0Vars φ₁ (ψ.substNum x (.var v)) id id freshN symN freshS r := by
    dsimp only [r₀, adaptH0Vars]
    exact congrArg Prod.fst
      (adaptH0VarsCore_congr_shape_right φ₁ (ψ.substNum x (.var symN)) (ψ.substNum x (.var v))
        id id freshN symN freshS r symN (le_refl _) (le_refl _)
        (fun u hu => (adaptH0VarsCore_binderNum_range φ₁ (ψ.substNum x (.var symN))
          id id freshN symN freshS r u hu).2)
        (sameNumShape_bQuant_substNum_var true (le_refl symN)
          (sameNumShape_refl symN (.bAll x (.var 0) ψ)) (le_refl symN) (le_of_lt hv_sym)
          (Or.inr ⟨hsym_gtψ, hv_gtψ⟩)))
  set φ₂ := ψ.substNum x (.var v)
  have hnsφ₂ : hasNoStrQuant φ₂ = false := by
    dsimp only [φ₂]; rw [hasNoStrQuant_substNum_eq]; exact hnsψ
  have hsym_free : soHasFreeNumVar symN φ₂ = false :=
    soHasFreeNumVar_false_of_hasAnyNumVar_false φ₂
      (soHasAnyNumVar_substNum_var hv_sym ψ (soHasAnyNumVar_of_gt ψ hsym_gtψ))
  have hcheck_body : evalSymBool0 (updateEnv (updateEnv ρ v (s.eval ρ σ)) symN (ρ 0)) σ
      (checkH0 pol φ₂ r₀) = true := by
    have hr₀_eval : r₀ = (adaptH0VarsCore φ₁ φ₂ id id freshN symN freshS r).1 := hr₀_eq
    rw [hr₀_eval]
    set ρ₂ := updateEnv (updateEnv ρ v (s.eval ρ σ)) symN (ρ 0)
    have hrel : FormulaRel ρ ρ₂ σ σ φ₁ φ₂ := by
      have h1 := formulaRel_substNum_left x s ψ ρ σ
      have h2 := formulaRel_substNum_right x (.var v) ψ ρ₂ σ
      have hvv : NumTerm.eval ρ₂ σ (.var v) = s.eval ρ σ := by
        dsimp only [NumTerm.eval, NumTerm.evalLen, ρ₂]
        have hne : v ≠ symN := Nat.ne_of_gt hv_sym
        simp [updateEnv, hne]
      rw [hvv] at h2
      have hv_f : soHasFreeNumVar v ψ = false :=
        soHasFreeNumVar_false_of_hasAnyNumVar_false ψ (soHasAnyNumVar_of_gt ψ hv_gtψ)
      have hsym_f : soHasFreeNumVar symN ψ = false :=
        soHasFreeNumVar_false_of_hasAnyNumVar_false ψ (soHasAnyNumVar_of_gt ψ hsym_gtψ)
      have hmid : FormulaRel (updateEnv ρ x (s.eval ρ σ)) (updateEnv ρ₂ x (s.eval ρ σ)) σ σ ψ ψ := by
        have hsym_ne_x : symN ≠ x := by dsimp only [symN, freshN]; omega
        have hv_ne_x : v ≠ x := by dsimp only [v]; omega
        have hsym_ne_v : symN ≠ v := Nat.ne_of_lt hv_sym
        have hv_ne_sym : v ≠ symN := Nat.ne_of_gt hv_sym
        have hc : updateEnv ρ₂ x (s.eval ρ σ) =
            updateEnv (updateEnv (updateEnv ρ x (s.eval ρ σ)) v (s.eval ρ σ)) symN (ρ 0) := by
          funext y
          by_cases h1 : y = symN
          · rw [h1]; simp [ρ₂, updateEnv, hsym_ne_v, hsym_ne_x]
          · by_cases h2 : y = v
            · rw [h2]; simp [ρ₂, updateEnv, hv_ne_sym, hv_ne_x]
            · by_cases h3 : y = x
              · rw [h3]; simp [ρ₂, updateEnv, hsym_ne_x.symm, hv_ne_x.symm]
              · simp [ρ₂, updateEnv, h1, h2, h3]
        rw [hc]
        exact formulaRel_updateNum_unused_right symN (ρ 0) hsym_f
          (formulaRel_updateNum_unused_right v (s.eval ρ σ) hv_f
            (formulaRel_refl (updateEnv ρ x (s.eval ρ σ)) σ ψ))
      exact formulaRel_trans h1 (formulaRel_trans hmid h2)
    refine checkH0_congr_vars_rec φ₁.astDepth (sizeOf r) pol φ₁ φ₂ r id id freshN symN freshS
      ρ ρ₂ σ σ (le_refl _) (le_refl _) hrel (le_refl _) ?_ ?_ ?_ ?_ ?_ hcheck
    · intro u hu
      have hrng := adaptH0VarsCore_binderNum_range φ₁ φ₂ id id freshN symN freshS r u hu
      have hu_lt_v : u < v := Nat.lt_of_lt_of_le hrng.2 (Nat.le_of_lt hv_sym)
      exact soHasAnyNumVar_substNum_var hu_lt_v ψ
        (soHasAnyNumVar_of_gt ψ (Nat.lt_of_lt_of_le (by dsimp only [freshN]; omega) hrng.1))
    · exact Nat.lt_of_le_of_lt (soStrCap_substNum_var_child_le x v ψ) (by dsimp only [freshS]; omega)
    · intro y hy; dsimp only [id, symN, freshN]; omega
    · intro u hu
      have hle : u ≤ r.maxVar := usedFreeNumVar_le_maxVar hu
      dsimp only [id, ρ₂]
      have hus : u ≠ symN := by dsimp only [symN, freshN]; omega
      have huv : u ≠ v := by omega
      exact ⟨fun ⟨h1, _⟩ => by dsimp only [freshN] at h1; omega, by simp [updateEnv, hus, huv]⟩
    · intro W hW
      have hle : W ≤ r.maxStrVar := usedFreeStrVar_le_maxStrVar W φ₁ r hW
      exact ⟨by dsimp only [freshS, id]; omega, rfl⟩
  cases pol with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [checkH0.eq_def]
      simp only [hnsψ, hasNoStrQuant, Bool.false_eq_true, ↓reduceIte, evalSymBool0,
        Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hlt, ?_⟩
      change evalSymBool0 (updateEnv ρ v (s.eval ρ σ)) σ
        (checkH0 false φ₂ (.letNum symN (.term (.var 0)) r₀)) = true
      rw [checkH0.eq_def]
      simp only [hnsφ₂, hsym_free, Bool.false_eq_true, ↓reduceIte, evalSymBool0]
      exact hcheck_body
  | true =>
      simp only [↓reduceIte]
      rw [checkH0.eq_def]
      simp only [hnsψ, hasNoStrQuant, Bool.false_eq_true, ↓reduceIte, evalSymBool0,
        Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hlt, ?_⟩
      change evalSymBool0 (updateEnv ρ v (s.eval ρ σ)) σ
        (checkH0 true φ₂ (.letNum symN (.term (.var 0)) r₀)) = true
      rw [checkH0.eq_def]
      simp only [hnsφ₂, hsym_free, Bool.false_eq_true, ↓reduceIte, evalSymBool0]
      exact hcheck_body

/-- Wrap a witness `r` for `φ.renameStr Y Z` into a `.str (copyStr0 Z) ...` witness for
    `.exStr Y t φ` (`pol = true`) or `.allStr Y t φ` (`pol = false`). -/
def wrapRenameStr (Y Z : Nat) (t : NumTerm) (φ : SOFormula) (r : HVal0) : HVal0 :=
  let freshN := max φ.maxNumVar r.maxVar + 1
  let symN := freshN + r.numBinders
  let Y' := max (max φ.strCap (numTermMaxStrVar t)) (max r.maxStrVar (max Y Z)) + 1
  let freshS := Y' + 1
  .letStr Y' (copyStr0 Y)
    (.str (copyStr0 Z) (adaptH0Vars (φ.renameStr Y Z) φ id (updateEnv id Y Y') freshN symN freshS r))

/-- Soundness of `wrapRenameStr`. -/
theorem checkH0_wrapRenameStr (pol : Bool) (Y Z : Nat) (t : NumTerm) (φ : SOFormula) (r : HVal0)
    (ρ : Nat → Nat) (σ : Nat → Word)
    (hZlen : (σ Z).length = t.eval ρ σ)
    (hZφ : Z = Y ∨ φ.hasBoundStrVar Z = false)
    (hcheck : evalSymBool0 ρ σ (checkH0 pol (φ.renameStr Y Z) r) = true) :
    evalSymBool0 ρ σ (checkH0 pol (if pol then .exStr Y t φ else .allStr Y t φ)
      (wrapRenameStr Y Z t φ r)) = true := by
  dsimp only [wrapRenameStr]
  set freshN := max φ.maxNumVar r.maxVar + 1
  set symN := freshN + r.numBinders
  set Y' := max (max φ.strCap (numTermMaxStrVar t)) (max r.maxStrVar (max Y Z)) + 1
  set freshS := Y' + 1
  have hY'φ : φ.hasFreeStrVar Y' = false :=
    SOFormula.hasFreeStrVar_false_of_hasStrVar_false φ
      (SOFormula.hasStrVar_of_gt φ (Nat.lt_of_le_of_lt (soMaxStrVar_le_strCap φ) (by dsimp only [Y']; omega)))
  have hY't : t.hasStrVar Y' = false := numTerm_hasStrVar_of_gt t (by dsimp only [Y']; omega)
  have hYY' : Y ≠ Y' := by dsimp only [Y']; omega
  have hZY' : Z ≠ Y' := by dsimp only [Y']; omega
  set σ₁ := updateEnv σ Y' (σ Y)
  set σ₂ := updateEnv σ₁ Y (σ Z)
  have hRel : FormulaRel ρ ρ σ σ₂ (φ.renameStr Y Z) φ := by
    have h1 := formulaRel_renameStr_left Y Z φ ρ σ hZφ
    have h2 := formulaRel_updateStr_unused_right Y' (σ Y) hY'φ h1
    have hcomm : updateEnv (updateEnv σ Y (σ Z)) Y' (σ Y) = σ₂ := by
      funext W
      by_cases hWY : W = Y
      · rw [hWY]; simp [σ₂, σ₁, updateEnv, hYY']
      · by_cases hWY' : W = Y'
        · rw [hWY']; simp [σ₂, σ₁, updateEnv, Ne.symm hYY']
        · simp [σ₂, σ₁, updateEnv, hWY, hWY']
    rwa [hcomm] at h2
  have had : evalSymBool0 ρ σ₂
      (checkH0 pol φ (adaptH0Vars (φ.renameStr Y Z) φ id (updateEnv id Y Y') freshN symN freshS r)) = true := by
    refine checkH0_congr_vars pol (φ.renameStr Y Z) φ r id (updateEnv id Y Y') freshN symN freshS
      ρ ρ σ σ₂ hRel
      (by dsimp only [freshN]; omega) (by dsimp only [symN]; exact le_refl _)
      (by dsimp only [freshS]; omega)
      (fun y hy => by dsimp only [id, symN, freshN]; omega)
      (fun u hu => by
        have hle : u ≤ r.maxVar := usedFreeNumVar_le_maxVar hu
        exact ⟨fun ⟨h1, _⟩ => by dsimp only [id, freshN] at h1; omega, rfl⟩)
      (fun W hW => by
        have hle : W ≤ r.maxStrVar := usedFreeStrVar_le_maxStrVar W (φ.renameStr Y Z) r hW
        by_cases hWY : W = Y
        · exact ⟨by rw [hWY]; simp only [updateEnv_same]; dsimp only [freshS]; omega,
            by rw [hWY]; simp [σ₂, σ₁, updateEnv, Ne.symm hYY']⟩
        · have hWY' : W ≠ Y' := by dsimp only [Y']; omega
          exact ⟨by simp only [updateEnv, hWY, ↓reduceIte, id]; dsimp only [freshS]; omega,
            by simp [σ₂, σ₁, updateEnv, hWY, hWY']⟩)
      hcheck
  have hcopyZ1 : evalSymStr0 ρ σ₁ (copyStr0 Z) = σ Z := by
    rw [evalSymStr0_copyStr0]; exact updateEnv_ne σ (σ Y) hZY'
  have hFreeFalse : (SOFormula.allStr Y t φ).hasFreeStrVar Y' = false := by
    simp [SOFormula.hasFreeStrVar, hY't, hY'φ]
  have hFreeTrue : (SOFormula.exStr Y t φ).hasFreeStrVar Y' = false := by
    simp [SOFormula.hasFreeStrVar, hY't, hY'φ]
  cases pol with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [checkH0.eq_def]
      simp only [hasNoStrQuant, hFreeFalse, Bool.false_eq_true, ↓reduceIte, evalSymBool0]
      rw [evalSymStr0_copyStr0]
      rw [checkH0.eq_def]
      simp only [hasNoStrQuant, Bool.false_eq_true, ↓reduceIte, evalSymBool0, Bool.and_eq_true,
        decide_eq_true_eq]
      change (evalSymStr0 ρ σ₁ (copyStr0 Z)).length = t.eval ρ σ₁ ∧
        evalSymBool0 ρ (updateEnv σ₁ Y (evalSymStr0 ρ σ₁ (copyStr0 Z))) _ = true
      rw [hcopyZ1, SecondOrderPSpaceExpArith.eval_updateStr_unused Y' (σ Y) ρ σ t hY't]
      exact ⟨hZlen, had⟩
  | true =>
      simp only [↓reduceIte]
      rw [checkH0.eq_def]
      simp only [hasNoStrQuant, hFreeTrue, Bool.false_eq_true, ↓reduceIte, evalSymBool0]
      rw [evalSymStr0_copyStr0]
      rw [checkH0.eq_def]
      simp only [hasNoStrQuant, Bool.false_eq_true, ↓reduceIte, evalSymBool0, Bool.and_eq_true,
        decide_eq_true_eq]
      change (evalSymStr0 ρ σ₁ (copyStr0 Z)).length = t.eval ρ σ₁ ∧
        evalSymBool0 ρ (updateEnv σ₁ Y (evalSymStr0 ρ σ₁ (copyStr0 Z))) _ = true
      rw [hcopyZ1, SecondOrderPSpaceExpArith.eval_updateStr_unused Y' (σ Y) ρ σ t hY't]
      exact ⟨hZlen, had⟩

/-- Wrap a witness `r` for `φ.substStr Y F` into a `.str (.ofDef F) ...` witness for
    `.exStr Y t φ` (`pol = true`) or `.allStr Y t φ` (`pol = false`). -/
def wrapSubstStr (Y : Nat) (t : NumTerm) (φ : SOFormula) (F : SigmaB0StrDef) (r : HVal0) : HVal0 :=
  let freshN := max φ.maxNumVar r.maxVar + 1
  let symN := freshN + r.numBinders
  let Y' := max (max φ.strCap (numTermMaxStrVar t)) (max r.maxStrVar (max Y (strDefMaxStrVar F))) + 1
  let freshS := Y' + 1
  .letStr Y' (copyStr0 Y)
    (.str (.ofDef F) (adaptH0Vars (φ.substStr Y F) φ id (updateEnv id Y Y') freshN symN freshS r))

/-- Soundness of `wrapSubstStr`. -/
theorem checkH0_wrapSubstStr (pol : Bool) (Y : Nat) (t : NumTerm) (φ : SOFormula)
    (F : SigmaB0StrDef) (r : HVal0) (ρ : Nat → Nat) (σ : Nat → Word)
    (hlen : F.lenTerm = t)
    (hcheck : evalSymBool0 ρ σ (checkH0 pol (φ.substStr Y F) r) = true) :
    evalSymBool0 ρ σ (checkH0 pol (if pol then .exStr Y t φ else .allStr Y t φ)
      (wrapSubstStr Y t φ F r)) = true := by
  dsimp only [wrapSubstStr]
  set freshN := max φ.maxNumVar r.maxVar + 1
  set symN := freshN + r.numBinders
  set Y' := max (max φ.strCap (numTermMaxStrVar t)) (max r.maxStrVar (max Y (strDefMaxStrVar F))) + 1
  set freshS := Y' + 1
  have hY'φ : φ.hasFreeStrVar Y' = false :=
    SOFormula.hasFreeStrVar_false_of_hasStrVar_false φ
      (SOFormula.hasStrVar_of_gt φ (Nat.lt_of_le_of_lt (soMaxStrVar_le_strCap φ) (by dsimp only [Y']; omega)))
  have hY't : t.hasStrVar Y' = false := numTerm_hasStrVar_of_gt t (by dsimp only [Y']; omega)
  have hYY' : Y ≠ Y' := by dsimp only [Y']; omega
  set σ₁ := updateEnv σ Y' (σ Y)
  set σ₂ := updateEnv σ₁ Y (F.eval ρ σ)
  have hF_eval : F.eval ρ σ₁ = F.eval ρ σ := by
    have hs := evalSymStr0_updateStr_unused_max Y' (σ Y) (.ofDef F) ρ σ
      (by dsimp only [SymStr0.maxStrVar, Y']; omega)
    exact hs
  have hRel : FormulaRel ρ ρ σ σ₂ (φ.substStr Y F) φ := by
    have h1 := formulaRel_substStr_left Y F φ ρ σ
    have h2 := formulaRel_updateStr_unused_right Y' (σ Y) hY'φ h1
    have hcomm : updateEnv (updateEnv σ Y (F.eval ρ σ)) Y' (σ Y) = σ₂ := by
      funext W
      by_cases hWY : W = Y
      · rw [hWY]; simp [σ₂, σ₁, updateEnv, hYY']
      · by_cases hWY' : W = Y'
        · rw [hWY']; simp [σ₂, σ₁, updateEnv, Ne.symm hYY']
        · simp [σ₂, σ₁, updateEnv, hWY, hWY']
    rwa [hcomm] at h2
  have had : evalSymBool0 ρ σ₂
      (checkH0 pol φ (adaptH0Vars (φ.substStr Y F) φ id (updateEnv id Y Y') freshN symN freshS r)) = true := by
    refine checkH0_congr_vars pol (φ.substStr Y F) φ r id (updateEnv id Y Y') freshN symN freshS
      ρ ρ σ σ₂ hRel
      (by dsimp only [freshN]; omega) (by dsimp only [symN]; exact le_refl _)
      (by dsimp only [freshS]; omega)
      (fun y hy => by dsimp only [id, symN, freshN]; omega)
      (fun u hu => by
        have hle : u ≤ r.maxVar := usedFreeNumVar_le_maxVar hu
        exact ⟨fun ⟨h1, _⟩ => by dsimp only [id, freshN] at h1; omega, rfl⟩)
      (fun W hW => by
        have hle : W ≤ r.maxStrVar := usedFreeStrVar_le_maxStrVar W (φ.substStr Y F) r hW
        by_cases hWY : W = Y
        · exact ⟨by rw [hWY]; simp only [updateEnv_same]; dsimp only [freshS]; omega,
            by rw [hWY]; simp [σ₂, σ₁, updateEnv, Ne.symm hYY']⟩
        · have hWY' : W ≠ Y' := by dsimp only [Y']; omega
          exact ⟨by simp only [updateEnv, hWY, ↓reduceIte, id]; dsimp only [freshS]; omega,
            by simp [σ₂, σ₁, updateEnv, hWY, hWY']⟩)
      hcheck
  have hFreeFalse : (SOFormula.allStr Y t φ).hasFreeStrVar Y' = false := by
    simp [SOFormula.hasFreeStrVar, hY't, hY'φ]
  have hFreeTrue : (SOFormula.exStr Y t φ).hasFreeStrVar Y' = false := by
    simp [SOFormula.hasFreeStrVar, hY't, hY'φ]
  cases pol with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [checkH0.eq_def]
      simp only [hasNoStrQuant, hFreeFalse, Bool.false_eq_true, ↓reduceIte, evalSymBool0]
      rw [evalSymStr0_copyStr0]
      rw [checkH0.eq_def]
      simp only [hasNoStrQuant, Bool.false_eq_true, ↓reduceIte, evalSymBool0, Bool.and_eq_true,
        decide_eq_true_eq]
      change (F.eval ρ σ₁).length = t.eval ρ σ₁ ∧ evalSymBool0 ρ (updateEnv σ₁ Y (F.eval ρ σ₁)) _ = true
      rw [hF_eval, SecondOrderPSpaceExpArith.eval_updateStr_unused Y' (σ Y) ρ σ t hY't]
      exact ⟨by rw [SigmaB0StrDef.eval_length, hlen], had⟩
  | true =>
      simp only [↓reduceIte]
      rw [checkH0.eq_def]
      simp only [hasNoStrQuant, hFreeTrue, Bool.false_eq_true, ↓reduceIte, evalSymBool0]
      rw [evalSymStr0_copyStr0]
      rw [checkH0.eq_def]
      simp only [hasNoStrQuant, Bool.false_eq_true, ↓reduceIte, evalSymBool0, Bool.and_eq_true,
        decide_eq_true_eq]
      change (F.eval ρ σ₁).length = t.eval ρ σ₁ ∧ evalSymBool0 ρ (updateEnv σ₁ Y (F.eval ρ σ₁)) _ = true
      rw [hF_eval, SecondOrderPSpaceExpArith.eval_updateStr_unused Y' (σ Y) ρ σ t hY't]
      exact ⟨by rw [SigmaB0StrDef.eval_length, hlen], had⟩

/-- Extract the pair components of a non-wrapper `HVal0.pair ha hb`. -/
def elimPair0 : HVal0 → HVal0 × HVal0
  | .pair a b => (a, b)
  | _ => (.unit, .unit)

/-- Verification lemma for `elimPair0` on `(true, .and a b)`. -/
theorem checkH0_elimPair0_and_true {a b : SOFormula} {h : HVal0} {ρ : Nat → Nat} {σ : Nat → Word}
    (hns : hasNoStrQuant (.and a b) = false) (hnot : ∀ c p q, h ≠ .ite c p q)
    (hln : ∀ x n body, h ≠ .letNum x n body) (hlm : ∀ x t c body, h ≠ .letMin x t c body)
    (hls : ∀ Z g body, h ≠ .letStr Z g body)
    (hcheck : evalSymBool0 ρ σ (checkH0 true (.and a b) h) = true) :
    evalSymBool0 ρ σ (checkH0 true a (elimPair0 h).1) = true ∧
    evalSymBool0 ρ σ (checkH0 true b (elimPair0 h).2) = true := by
  rw [checkH0.eq_def] at hcheck
  simp only [hns, Bool.false_eq_true, ↓reduceIte] at hcheck
  cases h with
  | pair ha hb =>
      simp only [evalSymBool0, Bool.and_eq_true] at hcheck; exact hcheck
  | ite c p q => exact absurd rfl (hnot c p q)
  | letNum x n body => exact absurd rfl (hln x n body)
  | letMin x t c body => exact absurd rfl (hlm x t c body)
  | letStr Z g body => exact absurd rfl (hls Z g body)
  | unit | num _ _ | str _ _ | lamBAll _ _ => simp [evalSymBool0, satSigmaB0] at hcheck

/-- Verification lemma for `elimPair0` on `(false, .and a b)`. -/
theorem checkH0_elimPair0_and_false {a b : SOFormula} {h : HVal0} {ρ : Nat → Nat} {σ : Nat → Word}
    (hns : hasNoStrQuant (.and a b) = false) (hnot : ∀ c p q, h ≠ .ite c p q)
    (hln : ∀ x n body, h ≠ .letNum x n body) (hlm : ∀ x t c body, h ≠ .letMin x t c body)
    (hls : ∀ Z g body, h ≠ .letStr Z g body)
    (hcheck : evalSymBool0 ρ σ (checkH0 false (.and a b) h) = true) :
    evalSymBool0 ρ σ (checkH0 false a (elimPair0 h).1) = true ∨
    evalSymBool0 ρ σ (checkH0 false b (elimPair0 h).2) = true := by
  rw [checkH0.eq_def] at hcheck
  simp only [hns, Bool.false_eq_true, ↓reduceIte] at hcheck
  cases h with
  | pair ha hb =>
      simp only [evalSymBool0, Bool.or_eq_true] at hcheck; exact hcheck
  | ite c p q => exact absurd rfl (hnot c p q)
  | letNum x n body => exact absurd rfl (hln x n body)
  | letMin x t c body => exact absurd rfl (hlm x t c body)
  | letStr Z g body => exact absurd rfl (hls Z g body)
  | unit | num _ _ | str _ _ | lamBAll _ _ => simp [evalSymBool0, satSigmaB0] at hcheck

/-- Verification lemma for `elimPair0` on `(true, .or a b)`. -/
theorem checkH0_elimPair0_or_true {a b : SOFormula} {h : HVal0} {ρ : Nat → Nat} {σ : Nat → Word}
    (hns : hasNoStrQuant (.or a b) = false) (hnot : ∀ c p q, h ≠ .ite c p q)
    (hln : ∀ x n body, h ≠ .letNum x n body) (hlm : ∀ x t c body, h ≠ .letMin x t c body)
    (hls : ∀ Z g body, h ≠ .letStr Z g body)
    (hcheck : evalSymBool0 ρ σ (checkH0 true (.or a b) h) = true) :
    evalSymBool0 ρ σ (checkH0 true a (elimPair0 h).1) = true ∨
    evalSymBool0 ρ σ (checkH0 true b (elimPair0 h).2) = true := by
  rw [checkH0.eq_def] at hcheck
  simp only [hns, Bool.false_eq_true, ↓reduceIte] at hcheck
  cases h with
  | pair ha hb =>
      simp only [evalSymBool0, Bool.or_eq_true] at hcheck; exact hcheck
  | ite c p q => exact absurd rfl (hnot c p q)
  | letNum x n body => exact absurd rfl (hln x n body)
  | letMin x t c body => exact absurd rfl (hlm x t c body)
  | letStr Z g body => exact absurd rfl (hls Z g body)
  | unit | num _ _ | str _ _ | lamBAll _ _ => simp [evalSymBool0, satSigmaB0] at hcheck

/-- Verification lemma for `elimPair0` on `(false, .or a b)`. -/
theorem checkH0_elimPair0_or_false {a b : SOFormula} {h : HVal0} {ρ : Nat → Nat} {σ : Nat → Word}
    (hns : hasNoStrQuant (.or a b) = false) (hnot : ∀ c p q, h ≠ .ite c p q)
    (hln : ∀ x n body, h ≠ .letNum x n body) (hlm : ∀ x t c body, h ≠ .letMin x t c body)
    (hls : ∀ Z g body, h ≠ .letStr Z g body)
    (hcheck : evalSymBool0 ρ σ (checkH0 false (.or a b) h) = true) :
    evalSymBool0 ρ σ (checkH0 false a (elimPair0 h).1) = true ∧
    evalSymBool0 ρ σ (checkH0 false b (elimPair0 h).2) = true := by
  rw [checkH0.eq_def] at hcheck
  simp only [hns, Bool.false_eq_true, ↓reduceIte] at hcheck
  cases h with
  | pair ha hb =>
      simp only [evalSymBool0, Bool.and_eq_true] at hcheck; exact hcheck
  | ite c p q => exact absurd rfl (hnot c p q)
  | letNum x n body => exact absurd rfl (hln x n body)
  | letMin x t c body => exact absurd rfl (hlm x t c body)
  | letStr Z g body => exact absurd rfl (hls Z g body)
  | unit | num _ _ | str _ _ | lamBAll _ _ => simp [evalSymBool0, satSigmaB0] at hcheck

/-- Verification lemma for `elimPair0` on `(true, .imp a b)`. -/
theorem checkH0_elimPair0_imp_true {a b : SOFormula} {h : HVal0} {ρ : Nat → Nat} {σ : Nat → Word}
    (hns : hasNoStrQuant (.imp a b) = false) (hnot : ∀ c p q, h ≠ .ite c p q)
    (hln : ∀ x n body, h ≠ .letNum x n body) (hlm : ∀ x t c body, h ≠ .letMin x t c body)
    (hls : ∀ Z g body, h ≠ .letStr Z g body)
    (hcheck : evalSymBool0 ρ σ (checkH0 true (.imp a b) h) = true) :
    evalSymBool0 ρ σ (checkH0 false a (elimPair0 h).1) = true ∨
    evalSymBool0 ρ σ (checkH0 true b (elimPair0 h).2) = true := by
  rw [checkH0.eq_def] at hcheck
  simp only [hns, Bool.false_eq_true, ↓reduceIte] at hcheck
  cases h with
  | pair ha hb =>
      simp only [evalSymBool0, Bool.or_eq_true] at hcheck; exact hcheck
  | ite c p q => exact absurd rfl (hnot c p q)
  | letNum x n body => exact absurd rfl (hln x n body)
  | letMin x t c body => exact absurd rfl (hlm x t c body)
  | letStr Z g body => exact absurd rfl (hls Z g body)
  | unit | num _ _ | str _ _ | lamBAll _ _ => simp [evalSymBool0, satSigmaB0] at hcheck

/-- Verification lemma for `elimPair0` on `(false, .imp a b)`. -/
theorem checkH0_elimPair0_imp_false {a b : SOFormula} {h : HVal0} {ρ : Nat → Nat} {σ : Nat → Word}
    (hns : hasNoStrQuant (.imp a b) = false) (hnot : ∀ c p q, h ≠ .ite c p q)
    (hln : ∀ x n body, h ≠ .letNum x n body) (hlm : ∀ x t c body, h ≠ .letMin x t c body)
    (hls : ∀ Z g body, h ≠ .letStr Z g body)
    (hcheck : evalSymBool0 ρ σ (checkH0 false (.imp a b) h) = true) :
    evalSymBool0 ρ σ (checkH0 true a (elimPair0 h).1) = true ∧
    evalSymBool0 ρ σ (checkH0 false b (elimPair0 h).2) = true := by
  rw [checkH0.eq_def] at hcheck
  simp only [hns, Bool.false_eq_true, ↓reduceIte] at hcheck
  cases h with
  | pair ha hb =>
      simp only [evalSymBool0, Bool.and_eq_true] at hcheck; exact hcheck
  | ite c p q => exact absurd rfl (hnot c p q)
  | letNum x n body => exact absurd rfl (hln x n body)
  | letMin x t c body => exact absurd rfl (hlm x t c body)
  | letStr Z g body => exact absurd rfl (hls Z g body)
  | unit | num _ _ | str _ _ | lamBAll _ _ => simp [evalSymBool0, satSigmaB0] at hcheck

/-- Extract the witness term `n` and continuation `r` from a non-wrapper `HVal0.num n r`. -/
def elimNum0 : HVal0 → SymNum0 × HVal0
  | .num n r => (n, r)
  | _ => (.term .zero, .unit)

/-- Verification lemma for `elimNum0` on `(true, .bEx x b ψ)` and `(false, .bAll x b ψ)`. -/
theorem checkH0_elimNum0 {pol : Bool} {x : Nat} {b : NumTerm} {ψ : SOFormula} {h : HVal0}
    {ρ : Nat → Nat} {σ : Nat → Word}
    (hns : hasNoStrQuant (if pol then .bEx x b ψ else .bAll x b ψ) = false)
    (hnot : ∀ c p q, h ≠ .ite c p q) (hln : ∀ y n body, h ≠ .letNum y n body)
    (hlm : ∀ y t c body, h ≠ .letMin y t c body) (hls : ∀ Z g body, h ≠ .letStr Z g body)
    (hcheck : evalSymBool0 ρ σ (checkH0 pol (if pol then .bEx x b ψ else .bAll x b ψ) h) = true) :
    let (n, r) := elimNum0 h
    let v := max x (max ψ.maxNumVar r.maxVar) + 1
    evalSymNum0 ρ σ n < b.eval ρ σ ∧
    evalSymBool0 (updateEnv ρ v (evalSymNum0 ρ σ n)) σ
      (checkH0 pol (ψ.substNum x (.var v)) r) = true := by
  cases pol with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hns hcheck ⊢
      rw [checkH0.eq_def] at hcheck
      simp only [hns, Bool.false_eq_true, ↓reduceIte] at hcheck
      cases h with
      | num n r =>
          dsimp only [elimNum0]
          simp only [evalSymBool0, Bool.and_eq_true, decide_eq_true_eq] at hcheck
          exact hcheck
      | ite c p q => exact absurd rfl (hnot c p q)
      | letNum y n body => exact absurd rfl (hln y n body)
      | letMin y t c body => exact absurd rfl (hlm y t c body)
      | letStr Z g body => exact absurd rfl (hls Z g body)
      | unit | pair _ _ | str _ _ | lamBAll _ _ => simp [evalSymBool0, satSigmaB0] at hcheck
  | true =>
      simp only [↓reduceIte] at hns hcheck ⊢
      rw [checkH0.eq_def] at hcheck
      simp only [hns, Bool.false_eq_true, ↓reduceIte] at hcheck
      cases h with
      | num n r =>
          dsimp only [elimNum0]
          simp only [evalSymBool0, Bool.and_eq_true, decide_eq_true_eq] at hcheck
          exact hcheck
      | ite c p q => exact absurd rfl (hnot c p q)
      | letNum y n body => exact absurd rfl (hln y n body)
      | letMin y t c body => exact absurd rfl (hlm y t c body)
      | letStr Z g body => exact absurd rfl (hls Z g body)
      | unit | pair _ _ | str _ _ | lamBAll _ _ => simp [evalSymBool0, satSigmaB0] at hcheck

/-- Extract the string witness `g` and continuation `r` from a non-wrapper `HVal0.str g r`. -/
def elimStr0 : HVal0 → SymStr0 × HVal0
  | .str g r => (g, r)
  | _ => (copyStr0 0, .unit)

/-- Verification lemma for `elimStr0` on `(true, .exStr Y t ψ)` and `(false, .allStr Y t ψ)`. -/
theorem checkH0_elimStr0 {pol : Bool} {Y : Nat} {t : NumTerm} {ψ : SOFormula} {h : HVal0}
    {ρ : Nat → Nat} {σ : Nat → Word}
    (hnot : ∀ c p q, h ≠ .ite c p q) (hln : ∀ y n body, h ≠ .letNum y n body)
    (hlm : ∀ y t c body, h ≠ .letMin y t c body) (hls : ∀ Z g body, h ≠ .letStr Z g body)
    (hcheck : evalSymBool0 ρ σ (checkH0 pol (if pol then .exStr Y t ψ else .allStr Y t ψ) h) = true) :
    let (g, r) := elimStr0 h
    (evalSymStr0 ρ σ g).length = t.eval ρ σ ∧
    evalSymBool0 ρ (updateEnv σ Y (evalSymStr0 ρ σ g)) (checkH0 pol ψ r) = true := by
  cases pol with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hcheck ⊢
      rw [checkH0.eq_def] at hcheck
      simp only [hasNoStrQuant, Bool.false_eq_true, ↓reduceIte] at hcheck
      cases h with
      | str g r =>
          dsimp only [elimStr0]
          simp only [evalSymBool0, Bool.and_eq_true, decide_eq_true_eq] at hcheck
          exact hcheck
      | ite c p q => exact absurd rfl (hnot c p q)
      | letNum y n body => exact absurd rfl (hln y n body)
      | letMin y t c body => exact absurd rfl (hlm y t c body)
      | letStr Z g body => exact absurd rfl (hls Z g body)
      | unit | pair _ _ | num _ _ | lamBAll _ _ => simp [evalSymBool0, satSigmaB0] at hcheck
  | true =>
      simp only [↓reduceIte] at hcheck ⊢
      rw [checkH0.eq_def] at hcheck
      simp only [hasNoStrQuant, Bool.false_eq_true, ↓reduceIte] at hcheck
      cases h with
      | str g r =>
          dsimp only [elimStr0]
          simp only [evalSymBool0, Bool.and_eq_true, decide_eq_true_eq] at hcheck
          exact hcheck
      | ite c p q => exact absurd rfl (hnot c p q)
      | letNum y n body => exact absurd rfl (hln y n body)
      | letMin y t c body => exact absurd rfl (hlm y t c body)
      | letStr Z g body => exact absurd rfl (hls Z g body)
      | unit | pair _ _ | num _ _ | lamBAll _ _ => simp [evalSymBool0, satSigmaB0] at hcheck

/-- Peel outer `ite`, `letNum`, `letMin`, and `letStr` wrappers off a witness tree and re-wrap
    every output tree in a fixed-length vector returned by `leaf`. -/
def liftHVal0WrappersCore (k : Nat) (leaf : HVal0 → List HVal0) : HVal0 → List HVal0
  | .ite c a b =>
      List.zipWith (HVal0.ite c) (liftHVal0WrappersCore k leaf a) (liftHVal0WrappersCore k leaf b)
  | .letNum x n body => (liftHVal0WrappersCore k leaf body).map (HVal0.letNum x n)
  | .letMin x t cond body => (liftHVal0WrappersCore k leaf body).map (HVal0.letMin x t cond)
  | .letStr Z g body => (liftHVal0WrappersCore k leaf body).map (HVal0.letStr Z g)
  | h => leaf h

private theorem liftHVal0WrappersCore_length (k : Nat) (leaf : HVal0 → List HVal0)
    (hleaf : ∀ h, (leaf h).length = k) :
    ∀ h : HVal0, (liftHVal0WrappersCore k leaf h).length = k
  | .ite c a b => by
      dsimp only [liftHVal0WrappersCore]
      rw [List.length_zipWith, liftHVal0WrappersCore_length k leaf hleaf a,
        liftHVal0WrappersCore_length k leaf hleaf b, Nat.min_self]
  | .letNum x n body => by
      dsimp only [liftHVal0WrappersCore]
      rw [List.length_map, liftHVal0WrappersCore_length k leaf hleaf body]
  | .letMin x t cond body => by
      dsimp only [liftHVal0WrappersCore]
      rw [List.length_map, liftHVal0WrappersCore_length k leaf hleaf body]
  | .letStr Z g body => by
      dsimp only [liftHVal0WrappersCore]
      rw [List.length_map, liftHVal0WrappersCore_length k leaf hleaf body]
  | .unit => hleaf .unit
  | .pair a b => hleaf (.pair a b)
  | .num n r => hleaf (.num n r)
  | .str g r => hleaf (.str g r)
  | .lamBAll z body => hleaf (.lamBAll z body)

private theorem list_exists_disj_map {α : Type _} (f : α → α) (P : α → Prop)
    {xs : List α} (hf : ∀ x, P (f x) ↔ P x) :
    (∃ x ∈ xs.map f, P x) ↔ ∃ x ∈ xs, P x := by
  constructor
  · rintro ⟨_, hx, hP⟩
    obtain ⟨x, hmem, rfl⟩ := List.mem_map.mp hx
    exact ⟨x, hmem, (hf x).mp hP⟩
  · rintro ⟨x, hmem, hP⟩
    exact ⟨f x, List.mem_map_of_mem hmem, (hf x).mpr hP⟩

private theorem checkH0_zip_exists {ts : List (Bool × SOFormula)} {ws₁ ws₂ : List HVal0}
    (hlen : ws₁.length = ws₂.length) (c : SymBool0) (ρ : Nat → Nat) (σ : Nat → Word) :
    (∃ p ∈ ts.zip (List.zipWith (HVal0.ite c) ws₁ ws₂),
      evalSymBool0 ρ σ (checkH0 p.1.1 p.1.2 p.2) = true) ↔
    ((evalSymBool0 ρ σ c = true ∧
        ∃ p ∈ ts.zip ws₁, evalSymBool0 ρ σ (checkH0 p.1.1 p.1.2 p.2) = true) ∨
      (evalSymBool0 ρ σ c = false ∧
        ∃ p ∈ ts.zip ws₂, evalSymBool0 ρ σ (checkH0 p.1.1 p.1.2 p.2) = true)) := by
  induction ts generalizing ws₁ ws₂ with
  | nil => simp
  | cons t ts ih =>
      cases ws₁ with
      | nil => cases ws₂ with | nil => simp | cons _ _ => simp at hlen
      | cons w₁ ws₁ =>
          cases ws₂ with
          | nil => simp at hlen
          | cons w₂ ws₂ =>
              have hlen' : ws₁.length = ws₂.length := Nat.succ.inj hlen
              simp only [List.zipWith_cons_cons, List.zip_cons_cons, List.mem_cons,
                exists_eq_or_imp, ih hlen']
              have hite : evalSymBool0 ρ σ (checkH0 t.1 t.2 (HVal0.ite c w₁ w₂)) = true ↔
                  (evalSymBool0 ρ σ c = true ∧ evalSymBool0 ρ σ (checkH0 t.1 t.2 w₁) = true) ∨
                  (evalSymBool0 ρ σ c = false ∧ evalSymBool0 ρ σ (checkH0 t.1 t.2 w₂) = true) := by
                by_cases hns : hasNoStrQuant t.2 = true
                · rw [checkH0.eq_def, checkH0.eq_def, checkH0.eq_def]
                  simp only [hns, ↓reduceIte]
                  cases evalSymBool0 ρ σ c <;> try simp
                · have hnsf : hasNoStrQuant t.2 = false := Bool.eq_false_iff.mpr hns
                  rw [checkH0.eq_def]
                  simp only [hnsf, Bool.false_eq_true, ↓reduceIte, evalSymBool0, Bool.or_eq_true,
                    Bool.and_eq_true, Bool.not_eq_true']
              rw [hite]
              cases hc : evalSymBool0 ρ σ c <;> try simp

private theorem checkH0_map_letNum_exists {ts : List (Bool × SOFormula)} {ws : List HVal0}
    (x : Nat) (n : SymNum0) (ρ : Nat → Nat) (σ : Nat → Word)
    (hx : ∀ t ∈ ts, soHasFreeNumVar x t.2 = false) :
    (∃ p ∈ ts.zip (ws.map (HVal0.letNum x n)),
      evalSymBool0 ρ σ (checkH0 p.1.1 p.1.2 p.2) = true) ↔
    (∃ p ∈ ts.zip ws, evalSymBool0 (updateEnv ρ x (evalSymNum0 ρ σ n)) σ
      (checkH0 p.1.1 p.1.2 p.2) = true) := by
  induction ts generalizing ws with
  | nil => simp
  | cons t ts ih =>
      cases ws with
      | nil => simp
      | cons w ws =>
          have hxt : soHasFreeNumVar x t.2 = false := hx t List.mem_cons_self
          have ih' := ih (ws := ws) (fun u hu => hx u (List.mem_cons_of_mem _ hu))
          simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, exists_eq_or_imp, ih']
          have heq : evalSymBool0 ρ σ (checkH0 t.1 t.2 (.letNum x n w)) =
              evalSymBool0 (updateEnv ρ x (evalSymNum0 ρ σ n)) σ (checkH0 t.1 t.2 w) := by
            by_cases hns : hasNoStrQuant t.2 = true
            · rw [checkH0_eq_of_hasNoStrQuant hns (.letNum x n w) w]
              exact checkH0_updateNum_unused x (evalSymNum0 ρ σ n) hns hxt w ρ σ |>.symm
            · have hnsf : hasNoStrQuant t.2 = false := Bool.eq_false_iff.mpr hns
              rw [checkH0.eq_def]
              simp only [hnsf, hxt, Bool.false_eq_true, ↓reduceIte, evalSymBool0]
          rw [heq]

private theorem checkH0_map_letMin_exists {ts : List (Bool × SOFormula)} {ws : List HVal0}
    (x : Nat) (t : NumTerm) (cond : SymBool0) (ρ : Nat → Nat) (σ : Nat → Word)
    (hx : ∀ u ∈ ts, soHasFreeNumVar x u.2 = false) :
    (∃ p ∈ ts.zip (ws.map (HVal0.letMin x t cond)),
      evalSymBool0 ρ σ (checkH0 p.1.1 p.1.2 p.2) = true) ↔
    (∃ p ∈ ts.zip ws, evalSymBool0
      (updateEnv ρ x (firstIdx0 (t.eval ρ σ) fun k => evalSymBool0 (updateEnv ρ x k) σ cond)) σ
      (checkH0 p.1.1 p.1.2 p.2) = true) := by
  induction ts generalizing ws with
  | nil => simp
  | cons u ts ih =>
      cases ws with
      | nil => simp
      | cons w ws =>
          have hxu : soHasFreeNumVar x u.2 = false := hx u List.mem_cons_self
          have ih' := ih (ws := ws) (fun a ha => hx a (List.mem_cons_of_mem _ ha))
          simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, exists_eq_or_imp, ih']
          have heq : evalSymBool0 ρ σ (checkH0 u.1 u.2 (.letMin x t cond w)) =
              evalSymBool0
                (updateEnv ρ x (firstIdx0 (t.eval ρ σ) fun k => evalSymBool0 (updateEnv ρ x k) σ cond))
                σ (checkH0 u.1 u.2 w) := by
            by_cases hns : hasNoStrQuant u.2 = true
            · rw [checkH0_eq_of_hasNoStrQuant hns (.letMin x t cond w) w]
              exact checkH0_updateNum_unused x _ hns hxu w ρ σ |>.symm
            · have hnsf : hasNoStrQuant u.2 = false := Bool.eq_false_iff.mpr hns
              rw [checkH0.eq_def]
              simp only [hnsf, hxu, Bool.false_eq_true, ↓reduceIte, evalSymBool0]
          rw [heq]

private theorem checkH0_map_letStr_exists {ts : List (Bool × SOFormula)} {ws : List HVal0}
    (Z : Nat) (g : SymStr0) (ρ : Nat → Nat) (σ : Nat → Word)
    (hZ : ∀ u ∈ ts, u.2.hasFreeStrVar Z = false) :
    (∃ p ∈ ts.zip (ws.map (HVal0.letStr Z g)),
      evalSymBool0 ρ σ (checkH0 p.1.1 p.1.2 p.2) = true) ↔
    (∃ p ∈ ts.zip ws, evalSymBool0 ρ (updateEnv σ Z (evalSymStr0 ρ σ g))
      (checkH0 p.1.1 p.1.2 p.2) = true) := by
  induction ts generalizing ws with
  | nil => simp
  | cons u ts ih =>
      cases ws with
      | nil => simp
      | cons w ws =>
          have hZu : u.2.hasFreeStrVar Z = false := hZ u List.mem_cons_self
          have ih' := ih (ws := ws) (fun a ha => hZ a (List.mem_cons_of_mem _ ha))
          simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, exists_eq_or_imp, ih']
          have heq : evalSymBool0 ρ σ (checkH0 u.1 u.2 (.letStr Z g w)) =
              evalSymBool0 ρ (updateEnv σ Z (evalSymStr0 ρ σ g)) (checkH0 u.1 u.2 w) := by
            by_cases hns : hasNoStrQuant u.2 = true
            · rw [checkH0_eq_of_hasNoStrQuant hns (.letStr Z g w) w]
              exact checkH0_updateStr_unused Z (evalSymStr0 ρ σ g) hns hZu w ρ σ |>.symm
            · have hnsf : hasNoStrQuant u.2 = false := Bool.eq_false_iff.mpr hns
              rw [checkH0.eq_def]
              simp only [hnsf, hZu, Bool.false_eq_true, ↓reduceIte, evalSymBool0]
          rw [heq]

private theorem liftHVal0WrappersCore_sound (pol₀ : Bool) (φ₀ : SOFormula) (freshN freshS : Nat)
    (ts : List (Bool × SOFormula)) (Inv : (Nat → Nat) → (Nat → Word) → Prop)
    (leaf : HVal0 → List HVal0)
    (hns₀ : hasNoStrQuant φ₀ = false)
    (htN : ∀ t ∈ ts, ∀ x, freshN ≤ x → soHasFreeNumVar x t.2 = false)
    (htS : ∀ t ∈ ts, ∀ Z, freshS ≤ Z → t.2.hasFreeStrVar Z = false)
    (hφN : ∀ x, freshN ≤ x → soHasFreeNumVar x φ₀ = false)
    (hφS : ∀ Z, freshS ≤ Z → φ₀.hasFreeStrVar Z = false)
    (hInvN : ∀ ρ σ x v, freshN ≤ x → Inv ρ σ → Inv (updateEnv ρ x v) σ)
    (hInvS : ∀ ρ σ Z w, freshS ≤ Z → Inv ρ σ → Inv ρ (updateEnv σ Z w))
    (hleaf_len : ∀ h, (leaf h).length = ts.length)
    (hleaf_ok : ∀ ρ σ h, Inv ρ σ →
      (∀ c p q, h ≠ .ite c p q) → (∀ y n body, h ≠ .letNum y n body) →
      (∀ y t c body, h ≠ .letMin y t c body) → (∀ Z g body, h ≠ .letStr Z g body) →
      evalSymBool0 ρ σ (checkH0 pol₀ φ₀ h) = true →
      ∃ p ∈ ts.zip (leaf h), evalSymBool0 ρ σ (checkH0 p.1.1 p.1.2 p.2) = true) :
    ∀ (h : HVal0) (ρ : Nat → Nat) (σ : Nat → Word),
      (∀ u, h.hasBinderNumVar u = true → freshN ≤ u) →
      (∀ W, h.hasBinderStrVar W = true → freshS ≤ W) →
      Inv ρ σ → evalSymBool0 ρ σ (checkH0 pol₀ φ₀ h) = true →
      ∃ p ∈ ts.zip (liftHVal0WrappersCore ts.length leaf h),
        evalSymBool0 ρ σ (checkH0 p.1.1 p.1.2 p.2) = true
  | .ite c a b, ρ, σ, hbN, hbS, hInv, hcheck => by
      have hbNa : ∀ u, a.hasBinderNumVar u = true → freshN ≤ u := fun u hu =>
        hbN u (by simp [HVal0.hasBinderNumVar, hu])
      have hbNb : ∀ u, b.hasBinderNumVar u = true → freshN ≤ u := fun u hu =>
        hbN u (by simp [HVal0.hasBinderNumVar, hu])
      have hbSa : ∀ W, a.hasBinderStrVar W = true → freshS ≤ W := fun W hW =>
        hbS W (by simp [HVal0.hasBinderStrVar, hW])
      have hbSb : ∀ W, b.hasBinderStrVar W = true → freshS ≤ W := fun W hW =>
        hbS W (by simp [HVal0.hasBinderStrVar, hW])
      rw [checkH0.eq_def] at hcheck
      simp only [hns₀, Bool.false_eq_true, ↓reduceIte, evalSymBool0, Bool.or_eq_true,
        Bool.and_eq_true, Bool.not_eq_true'] at hcheck
      dsimp only [liftHVal0WrappersCore]
      rw [checkH0_zip_exists
        ((liftHVal0WrappersCore_length ts.length leaf hleaf_len a).trans
          (liftHVal0WrappersCore_length ts.length leaf hleaf_len b).symm) c ρ σ]
      rcases hcheck with ⟨hc, ha⟩ | ⟨hc, hb⟩
      · exact Or.inl ⟨hc, liftHVal0WrappersCore_sound pol₀ φ₀ freshN freshS ts Inv leaf
          hns₀ htN htS hφN hφS hInvN hInvS hleaf_len hleaf_ok a ρ σ hbNa hbSa hInv ha⟩
      · exact Or.inr ⟨hc, liftHVal0WrappersCore_sound pol₀ φ₀ freshN freshS ts Inv leaf
          hns₀ htN htS hφN hφS hInvN hInvS hleaf_len hleaf_ok b ρ σ hbNb hbSb hInv hb⟩
  | .letNum x n body, ρ, σ, hbN, hbS, hInv, hcheck => by
      have hx : freshN ≤ x := hbN x (by simp [HVal0.hasBinderNumVar])
      have hbNb : ∀ u, body.hasBinderNumVar u = true → freshN ≤ u := fun u hu =>
        hbN u (by simp [HVal0.hasBinderNumVar, hu])
      have hbSb : ∀ W, body.hasBinderStrVar W = true → freshS ≤ W := fun W hW =>
        hbS W (by simp [HVal0.hasBinderStrVar, hW])
      have hxφ : soHasFreeNumVar x φ₀ = false := hφN x hx
      rw [checkH0.eq_def] at hcheck
      simp only [hns₀, hxφ, Bool.false_eq_true, ↓reduceIte, evalSymBool0] at hcheck
      dsimp only [liftHVal0WrappersCore]
      rw [checkH0_map_letNum_exists x n ρ σ (fun t ht => htN t ht x hx)]
      exact liftHVal0WrappersCore_sound pol₀ φ₀ freshN freshS ts Inv leaf
        hns₀ htN htS hφN hφS hInvN hInvS hleaf_len hleaf_ok body _ σ hbNb hbSb
        (hInvN ρ σ x _ hx hInv) hcheck
  | .letMin x t cond body, ρ, σ, hbN, hbS, hInv, hcheck => by
      have hx : freshN ≤ x := hbN x (by simp [HVal0.hasBinderNumVar])
      have hbNb : ∀ u, body.hasBinderNumVar u = true → freshN ≤ u := fun u hu =>
        hbN u (by simp [HVal0.hasBinderNumVar, hu])
      have hbSb : ∀ W, body.hasBinderStrVar W = true → freshS ≤ W := fun W hW =>
        hbS W (by simp [HVal0.hasBinderStrVar, hW])
      have hxφ : soHasFreeNumVar x φ₀ = false := hφN x hx
      rw [checkH0.eq_def] at hcheck
      simp only [hns₀, hxφ, Bool.false_eq_true, ↓reduceIte, evalSymBool0] at hcheck
      dsimp only [liftHVal0WrappersCore]
      rw [checkH0_map_letMin_exists x t cond ρ σ (fun u hu => htN u hu x hx)]
      exact liftHVal0WrappersCore_sound pol₀ φ₀ freshN freshS ts Inv leaf
        hns₀ htN htS hφN hφS hInvN hInvS hleaf_len hleaf_ok body _ σ hbNb hbSb
        (hInvN ρ σ x _ hx hInv) hcheck
  | .letStr Z g body, ρ, σ, hbN, hbS, hInv, hcheck => by
      have hZ : freshS ≤ Z := hbS Z (by simp [HVal0.hasBinderStrVar])
      have hbNb : ∀ u, body.hasBinderNumVar u = true → freshN ≤ u := fun u hu =>
        hbN u (by simp [HVal0.hasBinderNumVar, hu])
      have hbSb : ∀ W, body.hasBinderStrVar W = true → freshS ≤ W := fun W hW =>
        hbS W (by simp [HVal0.hasBinderStrVar, hW])
      have hZφ : φ₀.hasFreeStrVar Z = false := hφS Z hZ
      rw [checkH0.eq_def] at hcheck
      simp only [hns₀, hZφ, Bool.false_eq_true, ↓reduceIte, evalSymBool0] at hcheck
      dsimp only [liftHVal0WrappersCore]
      rw [checkH0_map_letStr_exists Z g ρ σ (fun u hu => htS u hu Z hZ)]
      exact liftHVal0WrappersCore_sound pol₀ φ₀ freshN freshS ts Inv leaf
        hns₀ htN htS hφN hφS hInvN hInvS hleaf_len hleaf_ok body ρ _ hbNb hbSb
        (hInvS ρ σ Z _ hZ hInv) hcheck
  | .unit, ρ, σ, _, _, hInv, hcheck =>
      hleaf_ok ρ σ .unit hInv (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) hcheck
  | .pair a b, ρ, σ, _, _, hInv, hcheck =>
      hleaf_ok ρ σ (.pair a b) hInv (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) hcheck
  | .num n r, ρ, σ, _, _, hInv, hcheck =>
      hleaf_ok ρ σ (.num n r) hInv (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) hcheck
  | .str g r, ρ, σ, _, _, hInv, hcheck =>
      hleaf_ok ρ σ (.str g r) hInv (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) hcheck
  | .lamBAll z body, ρ, σ, _, _, hInv, hcheck =>
      hleaf_ok ρ σ (.lamBAll z body) hInv (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) hcheck

/-- Full capture-avoiding `HVal0` wrapper lifter: adapts `h` above `(freshN, freshS)` and
    pushes outer `ite`/`letNum`/`letMin`/`letStr` around a fixed-length output vector `leaf hLeaf`. -/
def liftHVal0Wrappers (φ₀ : SOFormula) (freshN freshS k : Nat)
    (leaf : HVal0 → List HVal0) (h : HVal0) : List HVal0 :=
  let symN := freshN + h.numBinders
  let h' := adaptH0Vars φ₀ φ₀ id id freshN symN freshS h
  liftHVal0WrappersCore k leaf h'

/-- Exact length preservation for `liftHVal0Wrappers`. -/
theorem liftHVal0Wrappers_length (φ₀ : SOFormula) (freshN freshS k : Nat)
    (leaf : HVal0 → List HVal0) (hleaf : ∀ h, (leaf h).length = k) (h : HVal0) :
    (liftHVal0Wrappers φ₀ freshN freshS k leaf h).length = k :=
  liftHVal0WrappersCore_length k leaf hleaf _

/-- Soundness of `liftHVal0Wrappers` under fresh `(freshN, freshS)` invariant `Inv`. -/
theorem checkH0_liftHVal0Wrappers (pol₀ : Bool) (φ₀ : SOFormula) (freshN freshS : Nat)
    (ts : List (Bool × SOFormula)) (Inv : (Nat → Nat) → (Nat → Word) → Prop)
    (leaf : HVal0 → List HVal0)
    (hns₀ : hasNoStrQuant φ₀ = false)
    (hφ_num : φ₀.maxNumVar < freshN) (hφ_cap : φ₀.strCap < freshS)
    (htN : ∀ t ∈ ts, ∀ x, freshN ≤ x → soHasFreeNumVar x t.2 = false)
    (htS : ∀ t ∈ ts, ∀ Z, freshS ≤ Z → t.2.hasFreeStrVar Z = false)
    (hInvN : ∀ ρ σ x v, freshN ≤ x → Inv ρ σ → Inv (updateEnv ρ x v) σ)
    (hInvS : ∀ ρ σ Z w, freshS ≤ Z → Inv ρ σ → Inv ρ (updateEnv σ Z w))
    (hleaf_len : ∀ h, (leaf h).length = ts.length)
    (hleaf_ok : ∀ ρ σ h, Inv ρ σ →
      (∀ c p q, h ≠ .ite c p q) → (∀ y n body, h ≠ .letNum y n body) →
      (∀ y t c body, h ≠ .letMin y t c body) → (∀ Z g body, h ≠ .letStr Z g body) →
      evalSymBool0 ρ σ (checkH0 pol₀ φ₀ h) = true →
      ∃ p ∈ ts.zip (leaf h), evalSymBool0 ρ σ (checkH0 p.1.1 p.1.2 p.2) = true)
    (h : HVal0) (ρ : Nat → Nat) (σ : Nat → Word)
    (hh_num : h.maxVar < freshN) (hh_cap : h.maxStrVar < freshS)
    (hInv : Inv ρ σ) (hcheck : evalSymBool0 ρ σ (checkH0 pol₀ φ₀ h) = true) :
    ∃ p ∈ ts.zip (liftHVal0Wrappers φ₀ freshN freshS ts.length leaf h),
      evalSymBool0 ρ σ (checkH0 p.1.1 p.1.2 p.2) = true := by
  dsimp only [liftHVal0Wrappers]
  set symN := freshN + h.numBinders
  set h' := adaptH0Vars φ₀ φ₀ id id freshN symN freshS h
  have hcheck' : evalSymBool0 ρ σ (checkH0 pol₀ φ₀ h') = true := by
    refine checkH0_congr_vars pol₀ φ₀ φ₀ h id id freshN symN freshS ρ ρ σ σ
      (formulaRel_refl ρ σ φ₀) hφ_num (le_refl _) hφ_cap
      (fun y hy => by dsimp only [id, symN]; omega)
      (fun u hu => by
        have hle := usedFreeNumVar_le_maxVar hu
        exact ⟨fun ⟨h1, _⟩ => by dsimp only [id] at h1; omega, rfl⟩)
      (fun W hW => by
        have hle := usedFreeStrVar_le_maxStrVar W φ₀ h hW
        exact ⟨by dsimp only [id]; omega, rfl⟩)
      hcheck
  refine liftHVal0WrappersCore_sound pol₀ φ₀ freshN freshS ts Inv leaf
    hns₀ htN htS
    (fun x hx => soHasFreeNumVar_false_of_hasAnyNumVar_false φ₀
      (soHasAnyNumVar_of_gt φ₀ (Nat.lt_of_lt_of_le hφ_num hx)))
    (fun Z hZ => SOFormula.hasFreeStrVar_false_of_hasStrVar_false φ₀
      (SOFormula.hasStrVar_of_gt φ₀ (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (soMaxStrVar_le_strCap φ₀) hφ_cap) hZ)))
    hInvN hInvS hleaf_len hleaf_ok h' ρ σ
    (fun u hu => (adaptH0VarsCore_binderNum_range φ₀ φ₀ id id freshN symN freshS h u hu).1)
    (fun W hW => (adaptH0VarsCore_binderStr_spec φ₀ φ₀ id id freshN symN freshS h).2 W hW |>.1)
    hInv hcheck'

end PNP.SecondOrderPHHierarchy
