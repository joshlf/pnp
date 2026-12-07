/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RSUVBoundedArithEquiv

/-!
# Forward Level-1 RSUV Proof Compiler (`V¹ → S¹₂`)

This module defines the full two-sorted `V¹` sequent calculus (`V1SOProof`) on `SOForm` sequents
(extending `CookNguyenV1Proof` with `Σ^B_0`-comprehension, `Δ^B_1` base truths, Gentzen `LK`
rules, and first-sort `Σ^B_1` number induction `indSigma11b`), proves its constructive
choice-free standard-model soundness (`v1SO_sound`), and constructs the forward Level-1 RSUV proof
compiler (`v1_to_s12_rsuv`) into `FullS12ProofAx S12RsuvAx`.

## Main Results

- `maxNumVarSO`, `maxStrVarSO`, `hasFreeStrSO`, `hasBoundStrSO`, `noCaptureSubstSO`,
  `renameFreeStrSO`, and `substNumSO`: capture-safe renaming and first-sort term substitution on
  two-sorted `SOForm` formulas with exact `SOSat` and `rsuvToSingle` congruence lemmas.
- `s12Rsuv_env_congr`: proves `S12Iff Γ₀ (rsuvToSingle B₁ φ) (rsuvToSingle B₂ φ)` whenever two
  RSUV bindings `B₁, B₂` agree on all variables of `φ` under `Σ₀ᵇ` assumptions `Γ₀`.
- `V1BaseEntry`, `V1SOProof`, `evalSOForm`, `evalSOForm_iff_soSat`, and `v1SO_sound`: two-sorted
  `V¹` sequent calculus and its choice-free standard-model soundness.
- `v1_to_s12_rsuv`: compiles every `V1SOProof Γ Δ` derivation into a single-sorted `S¹₂`
  derivation `FullS12ProofAx S12RsuvAx (Γ.map (rsuvToSingle B)) (Δ.map (rsuvToSingle B))`,
  translating `Σ^B_0`-comprehension via `packSigma0bTerm` and `Σ^B_1-IND` via `s12Rsuv_lind`.
-/

namespace PNP.RSUVIsomorphism

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderPSpaceExpArith
open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.S12FreeCutElimination

/-! ## Section 1: Full Two-Sorted `V¹` Calculus (`V1SOProof`) & Bidirectional `V¹ ≃ S¹₂` Compiler -/

/-- Maximum number variable occurring (free or bound) anywhere in an `SOForm`. -/
def maxNumVarSO : SOForm → Nat
  | .s0 φ => φ.maxVar
  | .and φ ψ | .or φ ψ => max (maxNumVarSO φ) (maxNumVarSO ψ)
  | .bAll x b φ | .bEx x b φ => max x (max b.maxVar (maxNumVarSO φ))
  | .exStr _ t φ | .allStr _ t φ => max t.maxVar (maxNumVarSO φ)

/-- Maximum string variable occurring in a `NumTerm`. -/
def maxStrVarTerm : NumTerm → Nat
  | .var _ | .zero | .one => 0
  | .len X => X
  | .add t₁ t₂ | .mul t₁ t₂ => max (maxStrVarTerm t₁) (maxStrVarTerm t₂)

/-- Maximum string variable occurring in a `SigmaB0Form`. -/
def maxStrVarS0 : SigmaB0Form → Nat
  | .eq t₁ t₂ | .le t₁ t₂ | .lt t₁ t₂ => max (maxStrVarTerm t₁) (maxStrVarTerm t₂)
  | .mem t X => max (maxStrVarTerm t) X
  | .const _ => 0
  | .neg φ => maxStrVarS0 φ
  | .and φ ψ | .or φ ψ => max (maxStrVarS0 φ) (maxStrVarS0 ψ)
  | .bAll _ b φ | .bEx _ b φ => max (maxStrVarTerm b) (maxStrVarS0 φ)

/-- Maximum string variable occurring (free or bound) anywhere in an `SOForm`. -/
def maxStrVarSO : SOForm → Nat
  | .s0 φ => maxStrVarS0 φ
  | .and φ ψ | .or φ ψ => max (maxStrVarSO φ) (maxStrVarSO ψ)
  | .bAll _ b φ | .bEx _ b φ => max (maxStrVarTerm b) (maxStrVarSO φ)
  | .exStr X t φ | .allStr X t φ => max X (max (maxStrVarTerm t) (maxStrVarSO φ))

/-- Decidable check whether string variable `Y` has a free occurrence in an `SOForm`. -/
def hasFreeStrSO (Y : Nat) : SOForm → Bool
  | .s0 φ => φ.hasStrVar Y
  | .and φ ψ | .or φ ψ => hasFreeStrSO Y φ || hasFreeStrSO Y ψ
  | .bAll _ b φ | .bEx _ b φ => b.hasStrVar Y || hasFreeStrSO Y φ
  | .exStr X t φ | .allStr X t φ => t.hasStrVar Y || (if X = Y then false else hasFreeStrSO Y φ)

/-- Decidable check whether string variable `Z` occurs as a bound string quantifier in an `SOForm`. -/
def hasBoundStrSO (Z : Nat) : SOForm → Bool
  | .s0 _ => false
  | .and φ ψ | .or φ ψ => hasBoundStrSO Z φ || hasBoundStrSO Z ψ
  | .bAll _ _ φ | .bEx _ _ φ => hasBoundStrSO Z φ
  | .exStr X _ φ | .allStr X _ φ => decide (X = Z) || hasBoundStrSO Z φ

/-- Decidable check whether first-sort number variable `z` occurs in a `NumTerm`. -/
def hasNumVarTerm (z : Nat) : NumTerm → Bool
  | .var x => decide (x = z)
  | .zero | .one | .len _ => false
  | .add t₁ t₂ | .mul t₁ t₂ => hasNumVarTerm z t₁ || hasNumVarTerm z t₂

/-- Exact capture-avoidance predicate for `substNumSO x s φ`: no bound number variable `z ≠ x`
or bound string variable `X` of `φ` occurs in `s`. -/
def noCaptureSubstSO (x : Nat) (s : NumTerm) : SOForm → Bool
  | .s0 _ => true
  | .and φ ψ | .or φ ψ => noCaptureSubstSO x s φ && noCaptureSubstSO x s ψ
  | .bAll z _ φ | .bEx z _ φ =>
      if z = x then true else !hasNumVarTerm z s && noCaptureSubstSO x s φ
  | .exStr X _ φ | .allStr X _ φ => !s.hasStrVar X && noCaptureSubstSO x s φ

private theorem hasNumVarTerm_false_of_gt {t : NumTerm} {z : Nat} (h : t.maxVar < z) :
    hasNumVarTerm z t = false := by
  induction t with
  | var x => dsimp [NumTerm.maxVar] at h; exact decide_eq_false (Nat.ne_of_lt h)
  | zero | one | len _ => rfl
  | add _ _ ih1 ih2 | mul _ _ ih1 ih2 =>
      dsimp [NumTerm.maxVar] at h; dsimp [hasNumVarTerm]
      rw [ih1 (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h),
        ih2 (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h)]; rfl

private theorem eval_update_unused_num {z : Nat} (v : Nat) (ρ : Nat → Nat) (σ : Nat → List Bool)
    {t : NumTerm} (h : hasNumVarTerm z t = false) :
    t.eval (updateEnv ρ z v) σ = t.eval ρ σ := by
  induction t with
  | var x =>
      dsimp [hasNumVarTerm] at h; dsimp only [NumTerm.eval, NumTerm.evalLen]
      exact updateEnv_ne _ _ (decide_eq_false_iff_not.mp h)
  | zero | one | len _ => rfl
  | add _ _ ih1 ih2 =>
      simp only [hasNumVarTerm, Bool.or_eq_false_iff] at h
      exact congrArg₂ (· + ·) (ih1 h.1) (ih2 h.2)
  | mul _ _ ih1 ih2 =>
      simp only [hasNumVarTerm, Bool.or_eq_false_iff] at h
      exact congrArg₂ (· * ·) (ih1 h.1) (ih2 h.2)

/-- `noCaptureSubstSO x .zero φ = true` holds unconditionally for all `x, φ`. -/
theorem noCaptureSubstSO_zero (x : Nat) : ∀ φ : SOForm, noCaptureSubstSO x .zero φ = true
  | .s0 _ => rfl
  | .and φ ψ | .or φ ψ => by
      dsimp only [noCaptureSubstSO]; rw [noCaptureSubstSO_zero x φ, noCaptureSubstSO_zero x ψ]; rfl
  | .bAll z _ φ | .bEx z _ φ => by
      dsimp only [noCaptureSubstSO]; rcases Decidable.em (z = x) with h | h <;>
        simp [h, hasNumVarTerm, noCaptureSubstSO_zero x φ]
  | .exStr _ _ φ | .allStr _ _ φ => by
      dsimp only [noCaptureSubstSO, NumTerm.hasStrVar]; rw [noCaptureSubstSO_zero x φ]; rfl

/-- Any number variable `y > maxNumVarSO φ` is never captured when substituting `.var y` or
`.add (.var y) .one` for `x` into `φ`. -/
theorem noCaptureSubstSO_of_gt {x y : Nat} {s : NumTerm} {φ : SOForm}
    (hs_num : ∀ z, hasNumVarTerm z s = true → z = y)
    (hs_str : ∀ X, s.hasStrVar X = false)
    (hy : maxNumVarSO φ < y) : noCaptureSubstSO x s φ = true := by
  induction φ with
  | s0 _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      dsimp [maxNumVarSO] at hy; dsimp only [noCaptureSubstSO]
      rw [ih1 (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hy),
        ih2 (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hy)]; rfl
  | bAll z _ _ ih | bEx z _ _ ih =>
      dsimp [maxNumVarSO] at hy; dsimp only [noCaptureSubstSO]
      have hzy : z ≠ y := Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hy)
      have hz_f : hasNumVarTerm z s = false := by
        cases h : hasNumVarTerm z s with
        | false => rfl
        | true => exact False.elim (hzy (hs_num z h))
      have hr := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hy
      rcases Decidable.em (z = x) with h | h <;>
        simp [h, hz_f, ih (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hr)]
  | exStr X _ _ ih | allStr X _ _ ih =>
      dsimp [maxNumVarSO] at hy; dsimp only [noCaptureSubstSO]
      rw [hs_str X, ih (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hy)]; rfl

private theorem numTerm_hasStr_false_of_gt {t : NumTerm} {Y : Nat} (h : maxStrVarTerm t < Y) :
    t.hasStrVar Y = false := by
  induction t with
  | var _ | zero | one => rfl
  | len X => dsimp [maxStrVarTerm] at h; exact decide_eq_false (Nat.ne_of_lt h)
  | add _ _ ih1 ih2 | mul _ _ ih1 ih2 =>
      dsimp [maxStrVarTerm] at h; dsimp [NumTerm.hasStrVar]
      rw [ih1 (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h),
        ih2 (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h)]; rfl

private theorem sigmaB0_hasStr_false_of_gt {φ : SigmaB0Form} {Y : Nat} (h : maxStrVarS0 φ < Y) :
    φ.hasStrVar Y = false := by
  induction φ with
  | eq _ _ | le _ _ | lt _ _ =>
      dsimp [maxStrVarS0] at h; dsimp [SigmaB0Form.hasStrVar]
      rw [numTerm_hasStr_false_of_gt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h),
        numTerm_hasStr_false_of_gt (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h)]; rfl
  | mem _ X =>
      dsimp [maxStrVarS0] at h; dsimp [SigmaB0Form.hasStrVar]
      rw [decide_eq_false (Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h)),
        numTerm_hasStr_false_of_gt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h)]; rfl
  | const _ => rfl
  | neg _ ih => exact ih h
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      dsimp [maxStrVarS0] at h; dsimp [SigmaB0Form.hasStrVar]
      rw [ih1 (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h),
        ih2 (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h)]; rfl
  | bAll _ _ _ ih | bEx _ _ _ ih =>
      dsimp [maxStrVarS0] at h; dsimp [SigmaB0Form.hasStrVar]
      rw [numTerm_hasStr_false_of_gt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h),
        ih (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h)]; rfl

/-- Any `Y > maxStrVarSO φ` is neither free nor bound in `φ`. -/
theorem soForm_freshStr_of_gt {φ : SOForm} {Y : Nat} (h : maxStrVarSO φ < Y) :
    hasFreeStrSO Y φ = false ∧ hasBoundStrSO Y φ = false := by
  induction φ with
  | s0 θ => exact ⟨sigmaB0_hasStr_false_of_gt h, rfl⟩
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      dsimp [maxStrVarSO] at h
      obtain ⟨f1, b1⟩ := ih1 (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h)
      obtain ⟨f2, b2⟩ := ih2 (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h)
      simp [hasFreeStrSO, hasBoundStrSO, f1, f2, b1, b2]
  | bAll _ _ _ ih | bEx _ _ _ ih =>
      dsimp [maxStrVarSO] at h
      obtain ⟨f1, b1⟩ := ih (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h)
      simp [hasFreeStrSO, hasBoundStrSO,
        numTerm_hasStr_false_of_gt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h), f1, b1]
  | exStr X _ _ ih | allStr X _ _ ih =>
      dsimp [maxStrVarSO] at h
      have hXY : X ≠ Y := Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h)
      have hr := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h
      obtain ⟨f1, b1⟩ := ih (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hr)
      simp [hasFreeStrSO, hasBoundStrSO, hXY,
        numTerm_hasStr_false_of_gt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hr), f1, b1]

/-- Updating an unused free string variable leaves `SOSat` invariant. -/
theorem soSat_updateStr_unused {Y : Nat} (w : List Bool) {φ : SOForm} (hY : hasFreeStrSO Y φ = false) :
    ∀ (ρ : Nat → Nat) (σ : Nat → List Bool), SOSat ρ (updateEnv σ Y w) φ ↔ SOSat ρ σ φ := by
  induction φ with
  | s0 θ => intro ρ σ; dsimp only [SOSat]; rw [satSigmaB0_updateStr_unused Y w σ θ ρ hY]
  | and _ _ ih1 ih2 =>
      simp only [hasFreeStrSO, Bool.or_eq_false_iff] at hY
      intro ρ σ; exact and_congr (ih1 hY.1 ρ σ) (ih2 hY.2 ρ σ)
  | or _ _ ih1 ih2 =>
      simp only [hasFreeStrSO, Bool.or_eq_false_iff] at hY
      intro ρ σ; exact or_congr (ih1 hY.1 ρ σ) (ih2 hY.2 ρ σ)
  | bAll x b _ ih =>
      simp only [hasFreeStrSO, Bool.or_eq_false_iff] at hY
      intro ρ σ; dsimp only [SOSat]; rw [eval_updateStr_unused Y w ρ σ b hY.1]
      exact forall_congr' fun i => imp_congr_right fun _ => ih hY.2 (updateEnv ρ x i) σ
  | bEx x b _ ih =>
      simp only [hasFreeStrSO, Bool.or_eq_false_iff] at hY
      intro ρ σ; dsimp only [SOSat]; rw [eval_updateStr_unused Y w ρ σ b hY.1]
      exact exists_congr fun i => and_congr_right fun _ => ih hY.2 (updateEnv ρ x i) σ
  | exStr X t _ ih =>
      simp only [hasFreeStrSO, Bool.or_eq_false_iff] at hY
      intro ρ σ; dsimp only [SOSat]; rw [eval_updateStr_unused Y w ρ σ t hY.1]
      refine exists_congr fun u => and_congr_right fun _ => ?_
      rcases Decidable.em (X = Y) with hXY | hXY
      · subst hXY; rw [updateEnv_idem]
      · simp only [hXY, ↓reduceIte] at hY
        rw [updateEnv_comm _ w u (Ne.symm hXY)]; exact ih hY.2 ρ (updateEnv σ X u)
  | allStr X t _ ih =>
      simp only [hasFreeStrSO, Bool.or_eq_false_iff] at hY
      intro ρ σ; dsimp only [SOSat]; rw [eval_updateStr_unused Y w ρ σ t hY.1]
      refine forall_congr' fun u => imp_congr_right fun _ => ?_
      rcases Decidable.em (X = Y) with hXY | hXY
      · subst hXY; rw [updateEnv_idem]
      · simp only [hXY, ↓reduceIte] at hY
        rw [updateEnv_comm _ w u (Ne.symm hXY)]; exact ih hY.2 ρ (updateEnv σ X u)

/-- Updating a number variable `y > maxNumVarSO φ` leaves `SOSat` invariant. -/
theorem soSat_updateNum_fresh {y : Nat} (v : Nat) {φ : SOForm} (hy : maxNumVarSO φ < y) :
    ∀ (ρ : Nat → Nat) (σ : Nat → List Bool), SOSat (updateEnv ρ y v) σ φ ↔ SOSat ρ σ φ := by
  induction φ with
  | s0 θ => intro ρ σ; dsimp only [SOSat]; rw [sat_update_fresh y v ρ σ θ hy]
  | and _ _ ih1 ih2 =>
      dsimp [maxNumVarSO] at hy; intro ρ σ
      exact and_congr (ih1 (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hy) ρ σ)
        (ih2 (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hy) ρ σ)
  | or _ _ ih1 ih2 =>
      dsimp [maxNumVarSO] at hy; intro ρ σ
      exact or_congr (ih1 (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hy) ρ σ)
        (ih2 (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hy) ρ σ)
  | bAll x b _ ih =>
      dsimp [maxNumVarSO] at hy; intro ρ σ
      have hxy : x ≠ y := Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hy)
      have hr := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hy
      dsimp only [SOSat]; rw [eval_update_fresh y v ρ σ b (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hr)]
      refine forall_congr' fun i => imp_congr_right fun _ => ?_
      rw [updateEnv_comm _ v i hxy.symm]
      exact ih (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hr) (updateEnv ρ x i) σ
  | bEx x b _ ih =>
      dsimp [maxNumVarSO] at hy; intro ρ σ
      have hxy : x ≠ y := Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hy)
      have hr := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hy
      dsimp only [SOSat]; rw [eval_update_fresh y v ρ σ b (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hr)]
      refine exists_congr fun i => and_congr_right fun _ => ?_
      rw [updateEnv_comm _ v i hxy.symm]
      exact ih (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hr) (updateEnv ρ x i) σ
  | exStr X t _ ih =>
      dsimp [maxNumVarSO] at hy; intro ρ σ
      dsimp only [SOSat]; rw [eval_update_fresh y v ρ σ t (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hy)]
      exact exists_congr fun u => and_congr_right fun _ =>
        ih (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hy) ρ (updateEnv σ X u)
  | allStr X t _ ih =>
      dsimp [maxNumVarSO] at hy; intro ρ σ
      dsimp only [SOSat]; rw [eval_update_fresh y v ρ σ t (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hy)]
      exact forall_congr' fun u => imp_congr_right fun _ =>
        ih (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hy) ρ (updateEnv σ X u)

/-- Replace string variable `Y` with `Z` inside a `NumTerm`. -/
def renameStrTerm (Y Z : Nat) : NumTerm → NumTerm
  | .var x => .var x
  | .zero => .zero
  | .one => .one
  | .len X => .len (if X = Y then Z else X)
  | .add t₁ t₂ => .add (renameStrTerm Y Z t₁) (renameStrTerm Y Z t₂)
  | .mul t₁ t₂ => .mul (renameStrTerm Y Z t₁) (renameStrTerm Y Z t₂)

private theorem eval_renameStrTerm (Y Z : Nat) (ρ : Nat → Nat) (σ : Nat → List Bool) :
    ∀ t : NumTerm, (renameStrTerm Y Z t).eval ρ σ = t.eval ρ (updateEnv σ Y (σ Z))
  | .var _ | .zero | .one => rfl
  | .len X => by
      dsimp only [renameStrTerm, NumTerm.eval, NumTerm.evalLen, updateEnv]
      rcases Decidable.em (X = Y) with h | h <;> simp only [h, ↓reduceIte]
  | .add t₁ t₂ => congrArg₂ (· + ·) (eval_renameStrTerm Y Z ρ σ t₁) (eval_renameStrTerm Y Z ρ σ t₂)
  | .mul t₁ t₂ => congrArg₂ (· * ·) (eval_renameStrTerm Y Z ρ σ t₁) (eval_renameStrTerm Y Z ρ σ t₂)

private theorem rsuvCarrier_renameStrTerm {ctx : Nat} (B : RSUVBind ctx) (Y Z : Nat) :
    ∀ t : NumTerm, rsuvCarrier B (renameStrTerm Y Z t) = rsuvCarrier (setStrBind B Y (B.strC Z)) t
  | .var _ | .zero | .one => rfl
  | .len X => by
      dsimp only [renameStrTerm, rsuvCarrier, setStrBind]
      rcases Decidable.em (X = Y) with h | h <;> simp only [h, ↓reduceIte]
  | .add t₁ t₂ =>
      congrArg₂ concatOnesTerm (rsuvCarrier_renameStrTerm B Y Z t₁) (rsuvCarrier_renameStrTerm B Y Z t₂)
  | .mul t₁ t₂ =>
      congrArg₂ halfSmashTerm (rsuvCarrier_renameStrTerm B Y Z t₁) (rsuvCarrier_renameStrTerm B Y Z t₂)

/-- Replace string variable `Y` with `Z` inside a `SigmaB0Form`. -/
def renameStrS0 (Y Z : Nat) : SigmaB0Form → SigmaB0Form
  | .eq t₁ t₂ => .eq (renameStrTerm Y Z t₁) (renameStrTerm Y Z t₂)
  | .le t₁ t₂ => .le (renameStrTerm Y Z t₁) (renameStrTerm Y Z t₂)
  | .lt t₁ t₂ => .lt (renameStrTerm Y Z t₁) (renameStrTerm Y Z t₂)
  | .mem t X => .mem (renameStrTerm Y Z t) (if X = Y then Z else X)
  | .const b => .const b
  | .neg φ => .neg (renameStrS0 Y Z φ)
  | .and φ ψ => .and (renameStrS0 Y Z φ) (renameStrS0 Y Z ψ)
  | .or φ ψ => .or (renameStrS0 Y Z φ) (renameStrS0 Y Z ψ)
  | .bAll x b φ => .bAll x (renameStrTerm Y Z b) (renameStrS0 Y Z φ)
  | .bEx x b φ => .bEx x (renameStrTerm Y Z b) (renameStrS0 Y Z φ)

private theorem satSigmaB0_renameStrS0 (Y Z : Nat) (φ : SigmaB0Form) :
    ∀ (ρ : Nat → Nat) (σ : Nat → List Bool),
      satSigmaB0 ρ σ (renameStrS0 Y Z φ) = satSigmaB0 ρ (updateEnv σ Y (σ Z)) φ := by
  induction φ with
  | eq _ _ | le _ _ | lt _ _ => intro ρ σ; simp only [renameStrS0, satSigmaB0, eval_renameStrTerm]
  | mem t X =>
      intro ρ σ; dsimp only [renameStrS0, satSigmaB0, updateEnv]; rw [eval_renameStrTerm]
      rcases Decidable.em (X = Y) with h | h <;> simp only [h, ↓reduceIte]
  | const _ => intro _ _; rfl
  | neg _ ih => intro ρ σ; exact congrArg Bool.not (ih ρ σ)
  | and _ _ ih1 ih2 => intro ρ σ; exact congrArg₂ Bool.and (ih1 ρ σ) (ih2 ρ σ)
  | or _ _ ih1 ih2 => intro ρ σ; exact congrArg₂ Bool.or (ih1 ρ σ) (ih2 ρ σ)
  | bAll x _ _ ih | bEx x _ _ ih =>
      intro ρ σ; dsimp only [renameStrS0, satSigmaB0]; rw [eval_renameStrTerm]
      congr 1; funext i; exact ih (updateEnv ρ x i) σ

private theorem rsuvToSingle0_renameStrS0 (Y Z : Nat) (φ : SigmaB0Form) :
    ∀ {ctx : Nat} (B : RSUVBind ctx),
      rsuvToSingle0 B (renameStrS0 Y Z φ) = rsuvToSingle0 (setStrBind B Y (B.strC Z)) φ := by
  induction φ with
  | eq _ _ | le _ _ | lt _ _ =>
      intro ctx B; simp only [renameStrS0, rsuvToSingle0, rsuvCarrier_renameStrTerm]
  | mem t X =>
      intro ctx B; dsimp only [renameStrS0, rsuvToSingle0]; rw [rsuvCarrier_renameStrTerm]
      dsimp only [setStrBind]
      rcases Decidable.em (X = Y) with h | h <;> simp only [h, ↓reduceIte]
  | const b => intro _ _; cases b <;> rfl
  | neg _ ih => intro ctx B; exact congrArg BussForm.neg (ih B)
  | and _ _ ih1 ih2 => intro ctx B; exact congrArg₂ BussForm.conj (ih1 B) (ih2 B)
  | or _ _ ih1 ih2 => intro ctx B; exact congrArg₂ BussForm.disj (ih1 B) (ih2 B)
  | bAll x b _ ih =>
      intro ctx B; dsimp only [renameStrS0, rsuvToSingle0]; rw [rsuvCarrier_renameStrTerm]
      let cb := rsuvCarrier (setStrBind B Y (B.strC Z)) b
      have hb_eq : (setStrBind B Y (B.strC Z)).pushNum x cb =
          setStrBind (B.pushNum x cb) Y ((B.pushNum x cb).strC Z) := by
        cases B with | mk nC sC =>
        dsimp only [setStrBind, RSUVBind.pushNum]; congr 1; funext W
        rcases Decidable.em (W = Y) with h | h <;> simp only [h, ↓reduceIte]
      rw [ih (B.pushNum x cb), hb_eq]
  | bEx x b _ ih =>
      intro ctx B; dsimp only [renameStrS0, rsuvToSingle0]; rw [rsuvCarrier_renameStrTerm]
      let cb := rsuvCarrier (setStrBind B Y (B.strC Z)) b
      have hb_eq : (setStrBind B Y (B.strC Z)).pushNum x cb =
          setStrBind (B.pushNum x cb) Y ((B.pushNum x cb).strC Z) := by
        cases B with | mk nC sC =>
        dsimp only [setStrBind, RSUVBind.pushNum]; congr 1; funext W
        rcases Decidable.em (W = Y) with h | h <;> simp only [h, ↓reduceIte]
      rw [ih (B.pushNum x cb), hb_eq]

/-- Replace free occurrences of string variable `Y` with `Z` inside an `SOForm`. -/
def renameFreeStrSO (Y Z : Nat) : SOForm → SOForm
  | .s0 φ => .s0 (renameStrS0 Y Z φ)
  | .and φ ψ => .and (renameFreeStrSO Y Z φ) (renameFreeStrSO Y Z ψ)
  | .or φ ψ => .or (renameFreeStrSO Y Z φ) (renameFreeStrSO Y Z ψ)
  | .bAll x b φ => .bAll x (renameStrTerm Y Z b) (renameFreeStrSO Y Z φ)
  | .bEx x b φ => .bEx x (renameStrTerm Y Z b) (renameFreeStrSO Y Z φ)
  | .exStr X t φ => .exStr X (renameStrTerm Y Z t) (if X = Y then φ else renameFreeStrSO Y Z φ)
  | .allStr X t φ => .allStr X (renameStrTerm Y Z t) (if X = Y then φ else renameFreeStrSO Y Z φ)

/-- Semantic evaluation of `renameFreeStrSO Y Z φ` when `hasBoundStrSO Z φ = false`. -/
theorem soSat_renameFreeStrSO {Y Z : Nat} {φ : SOForm} (hZ : hasBoundStrSO Z φ = false) :
    ∀ (ρ : Nat → Nat) (σ : Nat → List Bool),
      SOSat ρ σ (renameFreeStrSO Y Z φ) ↔ SOSat ρ (updateEnv σ Y (σ Z)) φ := by
  induction φ with
  | s0 _ => intro ρ σ; dsimp only [renameFreeStrSO, SOSat]; rw [satSigmaB0_renameStrS0]
  | and _ _ ih1 ih2 =>
      simp only [hasBoundStrSO, Bool.or_eq_false_iff] at hZ
      intro ρ σ; exact and_congr (ih1 hZ.1 ρ σ) (ih2 hZ.2 ρ σ)
  | or _ _ ih1 ih2 =>
      simp only [hasBoundStrSO, Bool.or_eq_false_iff] at hZ
      intro ρ σ; exact or_congr (ih1 hZ.1 ρ σ) (ih2 hZ.2 ρ σ)
  | bAll x _ _ ih =>
      intro ρ σ; dsimp only [renameFreeStrSO, SOSat]; rw [eval_renameStrTerm]
      exact forall_congr' fun i => imp_congr_right fun _ => ih hZ (updateEnv ρ x i) σ
  | bEx x _ _ ih =>
      intro ρ σ; dsimp only [renameFreeStrSO, SOSat]; rw [eval_renameStrTerm]
      exact exists_congr fun i => and_congr_right fun _ => ih hZ (updateEnv ρ x i) σ
  | exStr X _ _ ih =>
      simp only [hasBoundStrSO, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hZ
      intro ρ σ; dsimp only [renameFreeStrSO, SOSat]; rw [eval_renameStrTerm]
      refine exists_congr fun u => and_congr_right fun _ => ?_
      rcases Decidable.em (X = Y) with hXY | hXY
      · subst hXY; simp only [↓reduceIte, updateEnv_idem]
      · simp only [hXY, ↓reduceIte]
        rw [ih hZ.2 ρ (updateEnv σ X u), updateEnv_ne _ _ (Ne.symm hZ.1),
          updateEnv_comm _ u (σ Z) hXY]
  | allStr X _ _ ih =>
      simp only [hasBoundStrSO, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hZ
      intro ρ σ; dsimp only [renameFreeStrSO, SOSat]; rw [eval_renameStrTerm]
      refine forall_congr' fun u => imp_congr_right fun _ => ?_
      rcases Decidable.em (X = Y) with hXY | hXY
      · subst hXY; simp only [↓reduceIte, updateEnv_idem]
      · simp only [hXY, ↓reduceIte]
        rw [ih hZ.2 ρ (updateEnv σ X u), updateEnv_ne _ _ (Ne.symm hZ.1),
          updateEnv_comm _ u (σ Z) hXY]

private theorem rsuvToSingle_renameFreeStrSO {Y Z : Nat} {φ : SOForm} (hZ : hasBoundStrSO Z φ = false) :
    ∀ {ctx : Nat} (B : RSUVBind ctx),
      rsuvToSingle B (renameFreeStrSO Y Z φ) = rsuvToSingle (setStrBind B Y (B.strC Z)) φ := by
  induction φ with
  | s0 θ => intro ctx B; exact rsuvToSingle0_renameStrS0 Y Z θ B
  | and _ _ ih1 ih2 =>
      simp only [hasBoundStrSO, Bool.or_eq_false_iff] at hZ
      intro ctx B; exact congrArg₂ BussForm.conj (ih1 hZ.1 B) (ih2 hZ.2 B)
  | or _ _ ih1 ih2 =>
      simp only [hasBoundStrSO, Bool.or_eq_false_iff] at hZ
      intro ctx B; exact congrArg₂ BussForm.disj (ih1 hZ.1 B) (ih2 hZ.2 B)
  | bAll x b _ ih =>
      intro ctx B; dsimp only [renameFreeStrSO, rsuvToSingle]; rw [rsuvCarrier_renameStrTerm]
      let cb := rsuvCarrier (setStrBind B Y (B.strC Z)) b
      have hb_eq : (setStrBind B Y (B.strC Z)).pushNum x cb =
          setStrBind (B.pushNum x cb) Y ((B.pushNum x cb).strC Z) := by
        cases B with | mk nC sC =>
        dsimp only [setStrBind, RSUVBind.pushNum]; congr 1; funext W
        rcases Decidable.em (W = Y) with h | h <;> simp only [h, ↓reduceIte]
      rw [ih hZ (B.pushNum x cb), hb_eq]
  | bEx x b _ ih =>
      intro ctx B; dsimp only [renameFreeStrSO, rsuvToSingle]; rw [rsuvCarrier_renameStrTerm]
      let cb := rsuvCarrier (setStrBind B Y (B.strC Z)) b
      have hb_eq : (setStrBind B Y (B.strC Z)).pushNum x cb =
          setStrBind (B.pushNum x cb) Y ((B.pushNum x cb).strC Z) := by
        cases B with | mk nC sC =>
        dsimp only [setStrBind, RSUVBind.pushNum]; congr 1; funext W
        rcases Decidable.em (W = Y) with h | h <;> simp only [h, ↓reduceIte]
      rw [ih hZ (B.pushNum x cb), hb_eq]
  | exStr X t φ ih =>
      simp only [hasBoundStrSO, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hZ
      intro ctx B; dsimp only [renameFreeStrSO, rsuvToSingle]; rw [rsuvCarrier_renameStrTerm]
      rcases Decidable.em (X = Y) with hXY | hXY
      · subst hXY; simp only [↓reduceIte]
        have hb_id : (setStrBind B X (B.strC Z)).pushStr X = B.pushStr X := by
          cases B with | mk nC sC =>
          dsimp only [setStrBind, RSUVBind.pushStr]; congr 1; funext W
          rcases Decidable.em (W = X) with h | h <;> simp only [h, ↓reduceIte]
        rw [hb_id]
      · simp only [hXY, ↓reduceIte]
        have hb_comm : (setStrBind B Y (B.strC Z)).pushStr X =
            setStrBind (B.pushStr X) Y ((B.pushStr X).strC Z) := by
          cases B with | mk nC sC =>
          dsimp only [setStrBind, RSUVBind.pushStr]; congr 1; funext W
          rcases Decidable.em (W = X) with rfl | hWX
          · simp only [↓reduceIte, hXY]
          · simp only [hWX, ↓reduceIte]
            rcases Decidable.em (W = Y) with rfl | hWY
            · simp only [↓reduceIte, Ne.symm hZ.1]
            · simp only [hWY, ↓reduceIte]
        rw [ih hZ.2 (B.pushStr X), hb_comm]
  | allStr X t φ ih =>
      simp only [hasBoundStrSO, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hZ
      intro ctx B; dsimp only [renameFreeStrSO, rsuvToSingle]; rw [rsuvCarrier_renameStrTerm]
      rcases Decidable.em (X = Y) with hXY | hXY
      · subst hXY; simp only [↓reduceIte]
        have hb_id : (setStrBind B X (B.strC Z)).pushStr X = B.pushStr X := by
          cases B with | mk nC sC =>
          dsimp only [setStrBind, RSUVBind.pushStr]; congr 1; funext W
          rcases Decidable.em (W = X) with h | h <;> simp only [h, ↓reduceIte]
        rw [hb_id]
      · simp only [hXY, ↓reduceIte]
        have hb_comm : (setStrBind B Y (B.strC Z)).pushStr X =
            setStrBind (B.pushStr X) Y ((B.pushStr X).strC Z) := by
          cases B with | mk nC sC =>
          dsimp only [setStrBind, RSUVBind.pushStr]; congr 1; funext W
          rcases Decidable.em (W = X) with rfl | hWX
          · simp only [↓reduceIte, hXY]
          · simp only [hWX, ↓reduceIte]
            rcases Decidable.em (W = Y) with rfl | hWY
            · simp only [↓reduceIte, Ne.symm hZ.1]
            · simp only [hWY, ↓reduceIte]
        rw [ih hZ.2 (B.pushStr X), hb_comm]

/-- Substitute `s : NumTerm` for free occurrences of number variable `x` inside an `SOForm`
(delegating `.s0 φ` to capture-free `φ.substNum x s`). -/
def substNumSO (x : Nat) (s : NumTerm) : SOForm → SOForm
  | .s0 φ => .s0 (φ.substNum x s)
  | .and φ ψ => .and (substNumSO x s φ) (substNumSO x s ψ)
  | .or φ ψ => .or (substNumSO x s φ) (substNumSO x s ψ)
  | .bAll y b φ => .bAll y (b.substNum x s) (if y = x then φ else substNumSO x s φ)
  | .bEx y b φ => .bEx y (b.substNum x s) (if y = x then φ else substNumSO x s φ)
  | .exStr X t φ => .exStr X (t.substNum x s) (substNumSO x s φ)
  | .allStr X t φ => .allStr X (t.substNum x s) (substNumSO x s φ)

/-- `substNumSO` preserves `IsSigma11b`. -/
@[simp] theorem isSigma11b_substNumSO (x : Nat) (s : NumTerm) :
    ∀ φ : SOForm, IsSigma11b (substNumSO x s φ) = IsSigma11b φ
  | .s0 _ | .allStr _ _ _ => rfl
  | .and φ ψ | .or φ ψ => by
      dsimp only [substNumSO, IsSigma11b]
      rw [isSigma11b_substNumSO x s φ, isSigma11b_substNumSO x s ψ]
  | .bAll y _ φ | .bEx y _ φ => by
      dsimp only [substNumSO, IsSigma11b]
      rcases Decidable.em (y = x) with h | h <;> simp only [h, ↓reduceIte, isSigma11b_substNumSO]
  | .exStr _ _ φ => isSigma11b_substNumSO x s φ

private theorem eval_substNum (x : Nat) (s t : NumTerm) (ρ : Nat → Nat) (σ : Nat → List Bool) :
    (t.substNum x s).eval ρ σ = t.eval (updateEnv ρ x (s.eval ρ σ)) σ :=
  NumTerm.evalLen_substNum x s ρ (fun X => (σ X).length) t

/-- Exact semantic evaluation of `substNumSO x s φ` whenever `noCaptureSubstSO x s φ = true`. -/
theorem soSat_substNumSO {x : Nat} {s : NumTerm} {φ : SOForm}
    (hcap : noCaptureSubstSO x s φ = true) :
    ∀ (ρ : Nat → Nat) (σ : Nat → List Bool),
      SOSat ρ σ (substNumSO x s φ) ↔ SOSat (updateEnv ρ x (s.eval ρ σ)) σ φ := by
  induction φ with
  | s0 _ => intro ρ σ; dsimp only [substNumSO, SOSat]; rw [satSigmaB0_substNum]
  | and _ _ ih1 ih2 =>
      simp only [noCaptureSubstSO, Bool.and_eq_true] at hcap
      intro ρ σ; exact and_congr (ih1 hcap.1 ρ σ) (ih2 hcap.2 ρ σ)
  | or _ _ ih1 ih2 =>
      simp only [noCaptureSubstSO, Bool.and_eq_true] at hcap
      intro ρ σ; exact or_congr (ih1 hcap.1 ρ σ) (ih2 hcap.2 ρ σ)
  | bAll y _ _ ih =>
      intro ρ σ; dsimp only [substNumSO, SOSat]; rw [eval_substNum]
      rcases Decidable.em (y = x) with rfl | hyx
      · simp only [↓reduceIte]; exact forall_congr' fun i => imp_congr_right fun _ => by rw [updateEnv_idem]
      · simp only [noCaptureSubstSO, hyx, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hcap
        simp only [hyx, ↓reduceIte]
        refine forall_congr' fun i => imp_congr_right fun _ => ?_
        rw [ih hcap.2 (updateEnv ρ y i) σ, eval_update_unused_num i ρ σ hcap.1,
          updateEnv_comm _ i (s.eval ρ σ) hyx]
  | bEx y _ _ ih =>
      intro ρ σ; dsimp only [substNumSO, SOSat]; rw [eval_substNum]
      rcases Decidable.em (y = x) with rfl | hyx
      · simp only [↓reduceIte]; exact exists_congr fun i => and_congr_right fun _ => by rw [updateEnv_idem]
      · simp only [noCaptureSubstSO, hyx, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hcap
        simp only [hyx, ↓reduceIte]
        refine exists_congr fun i => and_congr_right fun _ => ?_
        rw [ih hcap.2 (updateEnv ρ y i) σ, eval_update_unused_num i ρ σ hcap.1,
          updateEnv_comm _ i (s.eval ρ σ) hyx]
  | exStr X _ _ ih =>
      simp only [noCaptureSubstSO, Bool.and_eq_true, Bool.not_eq_true'] at hcap
      intro ρ σ; dsimp only [substNumSO, SOSat]; rw [eval_substNum]
      refine exists_congr fun u => and_congr_right fun _ => ?_
      rw [ih hcap.2 ρ (updateEnv σ X u), eval_updateStr_unused X u ρ σ s hcap.1]
  | allStr X _ _ ih =>
      simp only [noCaptureSubstSO, Bool.and_eq_true, Bool.not_eq_true'] at hcap
      intro ρ σ; dsimp only [substNumSO, SOSat]; rw [eval_substNum]
      refine forall_congr' fun u => imp_congr_right fun _ => ?_
      rw [ih hcap.2 ρ (updateEnv σ X u), eval_updateStr_unused X u ρ σ s hcap.1]

private theorem rsuvCarrier_substNum_eq {ctx : Nat} (B : RSUVBind ctx) (x : Nat) (s : NumTerm) :
    ∀ t : NumTerm, rsuvCarrier B (t.substNum x s) = rsuvCarrier (setNumBind B x (rsuvCarrier B s)) t
  | .var y => by
      dsimp only [NumTerm.substNum, rsuvCarrier, setNumBind]
      rcases Decidable.em (y = x) with rfl | h
      · simp only [↓reduceIte]
      · simp only [h, ↓reduceIte]; rfl
  | .zero | .one | .len _ => rfl
  | .add t₁ t₂ =>
      congrArg₂ concatOnesTerm (rsuvCarrier_substNum_eq B x s t₁) (rsuvCarrier_substNum_eq B x s t₂)
  | .mul t₁ t₂ =>
      congrArg₂ halfSmashTerm (rsuvCarrier_substNum_eq B x s t₁) (rsuvCarrier_substNum_eq B x s t₂)

/-! ### `S12Iff` Environment Congruence on `rsuvToSingle` (`s12Rsuv_env_congr`) -/

private theorem numTerm_eval_congr {t : NumTerm} {ρ₁ ρ₂ : Nat → Nat} {σ₁ σ₂ : Nat → List Bool}
    (hn : ∀ z ≤ t.maxVar, ρ₁ z = ρ₂ z) (hs : ∀ Z, t.hasStrVar Z = true → σ₁ Z = σ₂ Z) :
    t.eval ρ₁ σ₁ = t.eval ρ₂ σ₂ := by
  induction t with
  | var x => exact hn x (Nat.le_refl x)
  | zero | one => rfl
  | len X => exact congrArg List.length (hs X (decide_eq_true rfl))
  | add _ _ ih1 ih2 =>
      dsimp [NumTerm.maxVar] at hn; dsimp [NumTerm.hasStrVar] at hs
      exact congrArg₂ (· + ·)
        (ih1 (fun z hz => hn z (Nat.le_trans hz (Nat.le_max_left _ _)))
          (fun Z hZ => hs Z (Bool.or_eq_true _ _ |>.mpr (Or.inl hZ))))
        (ih2 (fun z hz => hn z (Nat.le_trans hz (Nat.le_max_right _ _)))
          (fun Z hZ => hs Z (Bool.or_eq_true _ _ |>.mpr (Or.inr hZ))))
  | mul _ _ ih1 ih2 =>
      dsimp [NumTerm.maxVar] at hn; dsimp [NumTerm.hasStrVar] at hs
      exact congrArg₂ (· * ·)
        (ih1 (fun z hz => hn z (Nat.le_trans hz (Nat.le_max_left _ _)))
          (fun Z hZ => hs Z (Bool.or_eq_true _ _ |>.mpr (Or.inl hZ))))
        (ih2 (fun z hz => hn z (Nat.le_trans hz (Nat.le_max_right _ _)))
          (fun Z hZ => hs Z (Bool.or_eq_true _ _ |>.mpr (Or.inr hZ))))

private theorem satSigmaB0_env_congr {φ : SigmaB0Form} {ρ₁ ρ₂ : Nat → Nat} {σ₁ σ₂ : Nat → List Bool}
    (hn : ∀ z ≤ φ.maxVar, ρ₁ z = ρ₂ z) (hs : ∀ Z, φ.hasStrVar Z = true → σ₁ Z = σ₂ Z) :
    satSigmaB0 ρ₁ σ₁ φ = satSigmaB0 ρ₂ σ₂ φ := by
  induction φ generalizing ρ₁ ρ₂ with
  | eq t₁ t₂ | le t₁ t₂ | lt t₁ t₂ =>
      dsimp [SigmaB0Form.maxVar] at hn; dsimp [SigmaB0Form.hasStrVar] at hs; dsimp only [satSigmaB0]
      rw [numTerm_eval_congr (fun z hz => hn z (Nat.le_trans hz (Nat.le_max_left _ _)))
          (fun Z hZ => hs Z (Bool.or_eq_true _ _ |>.mpr (Or.inl hZ))),
        numTerm_eval_congr (fun z hz => hn z (Nat.le_trans hz (Nat.le_max_right _ _)))
          (fun Z hZ => hs Z (Bool.or_eq_true _ _ |>.mpr (Or.inr hZ)))]
  | mem t X =>
      dsimp [SigmaB0Form.hasStrVar] at hs; dsimp only [satSigmaB0]
      rw [numTerm_eval_congr hn (fun Z hZ => hs Z (Bool.or_eq_true _ _ |>.mpr (Or.inl hZ))),
        hs X (Bool.or_eq_true _ _ |>.mpr (Or.inr (decide_eq_true rfl)))]
  | const _ => rfl
  | neg _ ih => exact congrArg Bool.not (ih hn hs)
  | and _ _ ih1 ih2 =>
      dsimp [SigmaB0Form.maxVar] at hn; dsimp [SigmaB0Form.hasStrVar] at hs
      exact congrArg₂ Bool.and
        (ih1 (fun z hz => hn z (Nat.le_trans hz (Nat.le_max_left _ _)))
          (fun Z hZ => hs Z (Bool.or_eq_true _ _ |>.mpr (Or.inl hZ))))
        (ih2 (fun z hz => hn z (Nat.le_trans hz (Nat.le_max_right _ _)))
          (fun Z hZ => hs Z (Bool.or_eq_true _ _ |>.mpr (Or.inr hZ))))
  | or _ _ ih1 ih2 =>
      dsimp [SigmaB0Form.maxVar] at hn; dsimp [SigmaB0Form.hasStrVar] at hs
      exact congrArg₂ Bool.or
        (ih1 (fun z hz => hn z (Nat.le_trans hz (Nat.le_max_left _ _)))
          (fun Z hZ => hs Z (Bool.or_eq_true _ _ |>.mpr (Or.inl hZ))))
        (ih2 (fun z hz => hn z (Nat.le_trans hz (Nat.le_max_right _ _)))
          (fun Z hZ => hs Z (Bool.or_eq_true _ _ |>.mpr (Or.inr hZ))))
  | bAll x _ _ ih | bEx x _ _ ih =>
      dsimp [SigmaB0Form.maxVar] at hn; dsimp [SigmaB0Form.hasStrVar] at hs; dsimp only [satSigmaB0]
      rw [numTerm_eval_congr
        (fun z hz => hn z (Nat.le_trans hz (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))
        (fun Z hZ => hs Z (Bool.or_eq_true _ _ |>.mpr (Or.inl hZ)))]
      congr 1; funext i
      refine ih (fun z hz => ?_) (fun Z hZ => hs Z (Bool.or_eq_true _ _ |>.mpr (Or.inr hZ)))
      rcases Decidable.em (z = x) with rfl | hzx
      · rw [updateEnv_same, updateEnv_same]
      · rw [updateEnv_ne _ _ hzx, updateEnv_ne _ _ hzx]
        exact hn z (Nat.le_trans hz (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))

private theorem s12_quant_congr_step {ctx : Nat} {Γ₀ : List (BussForm ctx)}
    (hΓ₀ : ∀ g ∈ Γ₀, IsSigma0b g = true) (isEx isSharp : Bool)
    (b₁ b₂ : PV1Term false ctx) (G₁ G₂ F₁ F₂ : BussForm (ctx + 1))
    (hb : ∀ env : Fin ctx → Nat, (∀ g ∈ Γ₀, evalSigma0b env g = true) →
      (if isSharp then bitLen (evalTermPure env b₁) = bitLen (evalTermPure env b₂)
       else evalTermPure env b₁ = evalTermPure env b₂))
    (hG₁ : IsSigma0b G₁ = true) (hG₂ : IsSigma0b G₂ = true)
    (hG_eq : ∀ ρ' : Fin (ctx + 1) → Nat,
      (∀ g ∈ Γ₀, evalSigma0b (fun i => ρ' i.succ) g = true) →
      (if isSharp then ρ' 0 ≤ bitLen (evalTermPure (fun i => ρ' i.succ) b₁)
       else ρ' 0 ≤ evalTermPure (fun i => ρ' i.succ) b₁) →
      (evalSigma0b ρ' G₁ = true ↔ evalSigma0b ρ' G₂ = true))
    (hF : S12Iff (G₁ :: (if isSharp then .le (.var 0) (bitLenTerm (b₁.rename Fin.succ))
                         else .le (.var 0) (b₁.rename Fin.succ)) :: Γ₀.map (·.rename Fin.succ)) F₁ F₂) :
    S12Iff Γ₀
      (if isEx then (if isSharp then .exSharp b₁ (.conj G₁ F₁) else .exB b₁ (.conj G₁ F₁))
       else (if isSharp then .allSharp b₁ (.impl G₁ F₁) else .allB b₁ (.impl G₁ F₁)))
      (if isEx then (if isSharp then .exSharp b₂ (.conj G₂ F₂) else .exB b₂ (.conj G₂ F₂))
       else (if isSharp then .allSharp b₂ (.impl G₂ F₂) else .allB b₂ (.impl G₂ F₂))) := by
  let bd₁ : BussForm (ctx + 1) :=
    if isSharp then .le (.var 0) (bitLenTerm (b₁.rename Fin.succ)) else .le (.var 0) (b₁.rename Fin.succ)
  let bd₂ : BussForm (ctx + 1) :=
    if isSharp then .le (.var 0) (bitLenTerm (b₂.rename Fin.succ)) else .le (.var 0) (b₂.rename Fin.succ)
  have hbd_s0 : ∀ b : PV1Term false ctx,
      IsSigma0b (if isSharp then .le (.var 0) (bitLenTerm (b.rename Fin.succ))
                 else .le (.var 0) (b.rename Fin.succ)) = true := fun _ => by cases isSharp <;> rfl
  have hΓ_bd1 : ∀ g ∈ bd₁ :: Γ₀.map (·.rename Fin.succ), IsSigma0b g = true := fun g mg => by
    rcases List.mem_cons.mp mg with rfl | m'
    · exact hbd_s0 b₁
    · obtain ⟨γ, mγ, rfl⟩ := List.mem_map.mp m'; rw [isSigma0b_rename]; exact hΓ₀ γ mγ
  have hΓ_bd2 : ∀ g ∈ bd₂ :: Γ₀.map (·.rename Fin.succ), IsSigma0b g = true := fun g mg => by
    rcases List.mem_cons.mp mg with rfl | m'
    · exact hbd_s0 b₂
    · obtain ⟨γ, mγ, rfl⟩ := List.mem_map.mp m'; rw [isSigma0b_rename]; exact hΓ₀ γ mγ
  have hbd_12 : FullS12ProofAx S12RsuvAx (bd₁ :: Γ₀.map (·.rename Fin.succ)) [bd₂] :=
    s12Rsuv_s0_1 hΓ_bd1 (hbd_s0 b₂) fun ρ' hall => by
      let env : Fin ctx → Nat := fun i => ρ' i.succ
      have hr : ρ' = consEnv (ρ' 0) env := by funext i; cases i using Fin.cases <;> rfl
      have hΓ_ev : ∀ g ∈ Γ₀, evalSigma0b env g = true := fun g mg => by
        have hm := hall (g.rename Fin.succ) (List.mem_cons_of_mem _ (List.mem_map_of_mem mg))
        rwa [hr, evalSigma0b_rename] at hm
      have hb_ev := hb env hΓ_ev; have h1 := hall bd₁ List.mem_cons_self
      cases isSharp
      · dsimp only [bd₁, bd₂] at h1 ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hb_ev h1 ⊢
        rw [evalSigma0b, decide_eq_true_eq] at h1 ⊢; rw [hr] at h1 ⊢
        rw [evalTermPure_rename_succ] at h1 ⊢; rwa [← hb_ev]
      · dsimp only [bd₁, bd₂] at h1 ⊢; simp only [↓reduceIte] at hb_ev h1 ⊢
        rw [evalSigma0b, decide_eq_true_eq] at h1 ⊢; rw [hr] at h1 ⊢
        rw [evalTermPure_bitLenTerm, evalTermPure_rename_succ] at h1 ⊢; rwa [← hb_ev]
  have hbd_21 : FullS12ProofAx S12RsuvAx (bd₂ :: Γ₀.map (·.rename Fin.succ)) [bd₁] :=
    s12Rsuv_s0_1 hΓ_bd2 (hbd_s0 b₁) fun ρ' hall => by
      let env : Fin ctx → Nat := fun i => ρ' i.succ
      have hr : ρ' = consEnv (ρ' 0) env := by funext i; cases i using Fin.cases <;> rfl
      have hΓ_ev : ∀ g ∈ Γ₀, evalSigma0b env g = true := fun g mg => by
        have hm := hall (g.rename Fin.succ) (List.mem_cons_of_mem _ (List.mem_map_of_mem mg))
        rwa [hr, evalSigma0b_rename] at hm
      have hb_ev := hb env hΓ_ev; have h2 := hall bd₂ List.mem_cons_self
      cases isSharp
      · dsimp only [bd₁, bd₂] at h2 ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hb_ev h2 ⊢
        rw [evalSigma0b, decide_eq_true_eq] at h2 ⊢; rw [hr] at h2 ⊢
        rw [evalTermPure_rename_succ] at h2 ⊢; rwa [hb_ev]
      · dsimp only [bd₁, bd₂] at h2 ⊢; simp only [↓reduceIte] at hb_ev h2 ⊢
        rw [evalSigma0b, decide_eq_true_eq] at h2 ⊢; rw [hr] at h2 ⊢
        rw [evalTermPure_bitLenTerm, evalTermPure_rename_succ] at h2 ⊢; rwa [hb_ev]
  have hG_iff : S12Iff (bd₁ :: Γ₀.map (·.rename Fin.succ)) G₁ G₂ :=
    S12Iff.ofSigma0b hΓ_bd1 hG₁ hG₂ fun ρ' hall => by
      rw [← evalSigma0b_iff_sat _ hG₁, ← evalSigma0b_iff_sat _ hG₂]
      have hr : ρ' = consEnv (ρ' 0) (fun i => ρ' i.succ) := by funext i; cases i using Fin.cases <;> rfl
      apply hG_eq ρ' (fun g mg => by
        have hm := hall (g.rename Fin.succ) (List.mem_cons_of_mem _ (List.mem_map_of_mem mg))
        rwa [hr, evalSigma0b_rename] at hm)
      have h1 := hall bd₁ List.mem_cons_self
      cases isSharp
      · dsimp only [bd₁] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        rw [evalSigma0b, decide_eq_true_eq, hr, evalTermPure_rename_succ] at h1; exact h1
      · dsimp only [bd₁] at h1; simp only [↓reduceIte] at h1 ⊢
        rw [evalSigma0b, decide_eq_true_eq, hr, evalTermPure_bitLenTerm, evalTermPure_rename_succ] at h1; exact h1
  have hid : ∀ M : BussForm (ctx + 1), (M.rename (liftRen Fin.succ)).subst (substOne (.var 0)) = M := fun M => by
    rw [bussForm_subst_rename]
    exact (congrArg (fun σ => M.subst σ) (funext fun j => by cases j using Fin.cases <;> rfl)).trans
      (bussForm_subst_var M)
  have hCF_12 : FullS12ProofAx S12RsuvAx (G₁ :: F₁ :: bd₁ :: Γ₀.map (·.rename Fin.succ)) [.conj G₂ F₂] :=
    .conjR (.weaken (fun g mg => by
        rcases List.mem_cons.mp mg with rfl | m1
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m1)) (fun _ m => m) hG_iff.1)
      (.weaken (fun g mg => by
          rcases List.mem_cons.mp mg with rfl | m1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp m1 with rfl | m2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m2)) (fun _ m => m) hF.1)
  have hCF_21 : FullS12ProofAx S12RsuvAx (G₂ :: F₂ :: bd₂ :: Γ₀.map (·.rename Fin.succ)) [.conj G₁ F₁] := by
    refine fullS12_cut1L bd₁ (.weaken (fun g mg => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mg))
      (fun _ m => m) hbd_21) ?_
    refine fullS12_cut1L G₁ (.weaken (fun g mg => by
        rcases List.mem_cons.mp mg with rfl | m1
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp m1 with rfl | m2
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m2))))
      (fun _ m => m) hG_iff.2) ?_
    exact .conjR (.ax List.mem_cons_self List.mem_cons_self)
      (.weaken (fun g mg => by
          rcases List.mem_cons.mp mg with rfl | m1
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          · rcases List.mem_cons.mp m1 with rfl | m2
            · exact List.mem_cons_self
            · rcases List.mem_cons.mp m2 with rfl | m3
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m3))))) (fun _ m => m) hF.2)
  have hall_12 : ∀ Q : BussForm ctx,
      (∀ Γa Δa, FullS12ProofAx S12RsuvAx Γa
          (.le (.var 0) (if isSharp then bitLenTerm (b₁.rename Fin.succ) else b₁.rename Fin.succ) :: Δa) →
        FullS12ProofAx S12RsuvAx
          (((BussForm.impl G₁ F₁).rename (liftRen Fin.succ)).subst (substOne (.var 0)) :: Γa) Δa →
        FullS12ProofAx S12RsuvAx (Q.rename Fin.succ :: Γa) Δa) →
      FullS12ProofAx S12RsuvAx (bd₂ :: G₂ :: Q.rename Fin.succ :: Γ₀.map (·.rename Fin.succ)) [F₂] :=
    fun Q mkAllL => by
      refine fullS12_cut1L bd₁ (.weaken (fun g mg => by
          rcases List.mem_cons.mp mg with rfl | m1
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m1)))
        (fun _ m => m) hbd_21) ?_
      refine fullS12_cut1L G₁ (.weaken (fun g mg => by
          rcases List.mem_cons.mp mg with rfl | m1
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_cons.mp m1 with rfl | m2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m2))))
        (fun _ m => m) hG_iff.2) ?_
      refine .weaken (fun g mg => by
          rcases List.mem_cons.mp mg with rfl | m1
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          · rcases List.mem_cons.mp m1 with rfl | m2
            · exact List.mem_cons_self
            · rcases List.mem_cons.mp m2 with rfl | m3
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rcases List.mem_cons.mp m3 with rfl | m4
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                · rcases List.mem_cons.mp m4 with rfl | m5
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m5))))) (fun _ m => m)
        (mkAllL _ _ (by
          have ha : FullS12ProofAx S12RsuvAx (G₁ :: bd₁ :: bd₂ :: G₂ :: Γ₀.map (·.rename Fin.succ)) [bd₁, F₂] :=
            .ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
          cases isSharp <;> simpa [bd₁] using ha) ?_)
      rw [hid]
      exact .implL (.ax List.mem_cons_self List.mem_cons_self)
        (.weaken (fun g mg => by
            rcases List.mem_cons.mp mg with rfl | m1
            · exact List.mem_cons_self
            · rcases List.mem_cons.mp m1 with rfl | m2
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rcases List.mem_cons.mp m2 with rfl | m3
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m3))))) (fun _ m => m) hF.1)
  have hall_21 : ∀ Q : BussForm ctx,
      (∀ Γa Δa, FullS12ProofAx S12RsuvAx Γa
          (.le (.var 0) (if isSharp then bitLenTerm (b₂.rename Fin.succ) else b₂.rename Fin.succ) :: Δa) →
        FullS12ProofAx S12RsuvAx
          (((BussForm.impl G₂ F₂).rename (liftRen Fin.succ)).subst (substOne (.var 0)) :: Γa) Δa →
        FullS12ProofAx S12RsuvAx (Q.rename Fin.succ :: Γa) Δa) →
      FullS12ProofAx S12RsuvAx (bd₁ :: G₁ :: Q.rename Fin.succ :: Γ₀.map (·.rename Fin.succ)) [F₁] :=
    fun Q mkAllL => by
      refine .weaken (fun g mg => by
          rcases List.mem_cons.mp mg with rfl | m1
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_cons.mp m1 with rfl | m2
            · exact List.mem_cons_self
            · rcases List.mem_cons.mp m2 with rfl | m3
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m3))) (fun _ m => m)
        (mkAllL _ _ (by
          have hb' : FullS12ProofAx S12RsuvAx (bd₁ :: G₁ :: Γ₀.map (·.rename Fin.succ)) [bd₂, F₁] :=
            .weaken (fun g mg => by
                rcases List.mem_cons.mp mg with rfl | m1
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m1))
              (fun d md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
                (fun m => False.elim (List.not_mem_nil m))) hbd_12
          cases isSharp <;> simpa [bd₂] using hb') ?_)
      rw [hid]
      exact .implL (.weaken (fun g mg => by
            rcases List.mem_cons.mp mg with rfl | m1
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_cons.mp m1 with rfl | m2
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m2))
          (fun d md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
            (fun m => False.elim (List.not_mem_nil m))) hG_iff.1)
        (.weaken (fun g mg => by
            rcases List.mem_cons.mp mg with rfl | m1
            · exact List.mem_cons_self
            · rcases List.mem_cons.mp m1 with rfl | m2
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
              · rcases List.mem_cons.mp m2 with rfl | m3
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m3)))
          (fun _ m => m) hF.2)
  have hw_sw : ∀ {A B : BussForm (ctx + 1)} {L : List (BussForm (ctx + 1))},
      ∀ g ∈ B :: A :: L, g ∈ A :: B :: L := fun g mg => by
    rcases List.mem_cons.mp mg with rfl | m1
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp m1 with rfl | m2
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m2)
  have hw2 : ∀ {X : BussForm (ctx + 1)}, ∀ d, d ∈ [X, X] → d ∈ [X] := fun _ md =>
    (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self) fun m' =>
      (List.mem_cons.mp m').elim (· ▸ List.mem_cons_self) fun m'' => False.elim (List.not_mem_nil m'')
  cases isEx <;> cases isSharp <;>
    simp only [bd₁, bd₂, ↓reduceIte, Bool.false_eq_true] at hbd_12 hbd_21 hCF_12 hCF_21 hall_12 hall_21 ⊢
  · exact ⟨.allBR (.implR (.weaken hw_sw (fun _ m => m)
        (hall_12 (.allB b₁ (.impl G₁ F₁)) fun _ _ => FullS12ProofAx.allBL (.var 0)))),
      .allBR (.implR (.weaken hw_sw (fun _ m => m)
        (hall_21 (.allB b₂ (.impl G₂ F₂)) fun _ _ => FullS12ProofAx.allBL (.var 0))))⟩
  · exact ⟨.allSharpR (.implR (.weaken hw_sw (fun _ m => m)
        (hall_12 (.allSharp b₁ (.impl G₁ F₁)) fun _ _ => FullS12ProofAx.allSharpL (.var 0)))),
      .allSharpR (.implR (.weaken hw_sw (fun _ m => m)
        (hall_21 (.allSharp b₂ (.impl G₂ F₂)) fun _ _ => FullS12ProofAx.allSharpL (.var 0))))⟩
  · constructor
    · refine .exBL (.weaken hw_sw (fun _ m => m) (.conjL (.weaken (fun _ m => m) hw2
        (FullS12ProofAx.exBR (.var 0) (fullS12_wknR1 (.weaken (fun g mg => by
            rcases List.mem_cons.mp mg with rfl | m1
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m1)))
          (fun _ m => m) hbd_12)) ?_))))
      rw [hid]; exact fullS12_wknR1 hCF_12
    · refine .exBL (.weaken hw_sw (fun _ m => m) (.conjL (.weaken (fun _ m => m) hw2
        (FullS12ProofAx.exBR (.var 0) (fullS12_wknR1 (.weaken (fun g mg => by
            rcases List.mem_cons.mp mg with rfl | m1
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m1)))
          (fun _ m => m) hbd_21)) ?_))))
      rw [hid]; exact fullS12_wknR1 hCF_21
  · constructor
    · refine .exSharpL (.weaken hw_sw (fun _ m => m) (.conjL (.weaken (fun _ m => m) hw2
        (FullS12ProofAx.exSharpR (.var 0) (fullS12_wknR1 (.weaken (fun g mg => by
            rcases List.mem_cons.mp mg with rfl | m1
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m1)))
          (fun _ m => m) hbd_12)) ?_))))
      rw [hid]; exact fullS12_wknR1 hCF_12
    · refine .exSharpL (.weaken hw_sw (fun _ m => m) (.conjL (.weaken (fun _ m => m) hw2
        (FullS12ProofAx.exSharpR (.var 0) (fullS12_wknR1 (.weaken (fun g mg => by
            rcases List.mem_cons.mp mg with rfl | m1
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m1)))
          (fun _ m => m) hbd_21)) ?_))))
      rw [hid]; exact fullS12_wknR1 hCF_21

private theorem S12Iff.weaken {ctx : Nat} {Γ₁ Γ₂ : List (BussForm ctx)} {A B : BussForm ctx}
    (h : ∀ g ∈ Γ₁, g ∈ Γ₂) (e : S12Iff Γ₁ A B) : S12Iff Γ₂ A B :=
  ⟨.weaken (fun g mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
      (fun m => List.mem_cons_of_mem _ (h g m))) (fun _ m => m) e.1,
   .weaken (fun g mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
      (fun m => List.mem_cons_of_mem _ (h g m))) (fun _ m => m) e.2⟩

/-- **Environment Congruence of `rsuvToSingle` in `S¹₂` (`s12Rsuv_env_congr`):**
Whenever two RSUV bindings `B₁, B₂ : RSUVBind ctx` agree on all number variables `≤ maxNumVarSO φ`
and all free string variables of `φ` under `Σ₀ᵇ` hypotheses `Γ₀`, `FullS12ProofAx S12RsuvAx`
proves `rsuvToSingle B₁ φ ⊣⊢ rsuvToSingle B₂ φ`. -/
theorem s12Rsuv_env_congr (φ : SOForm) :
    ∀ {ctx : Nat} {Γ₀ : List (BussForm ctx)} (_ : ∀ g ∈ Γ₀, IsSigma0b g = true)
      (B₁ B₂ : RSUVBind ctx),
      (∀ env : Fin ctx → Nat, (∀ g ∈ Γ₀, evalSigma0b env g = true) →
        (∀ z ≤ maxNumVarSO φ, B₁.toNumEnv env z = B₂.toNumEnv env z) ∧
        (∀ Z, hasFreeStrSO Z φ = true → B₁.toStrEnv env Z = B₂.toStrEnv env Z)) →
      S12Iff Γ₀ (rsuvToSingle B₁ φ) (rsuvToSingle B₂ φ) := by
  induction φ with
  | s0 θ =>
      intro ctx Γ₀ hΓ₀ B₁ B₂ hEq
      refine S12Iff.ofSigma0b hΓ₀ (isSigma0b_rsuvToSingle0 B₁ θ) (isSigma0b_rsuvToSingle0 B₂ θ)
        fun env hall => ?_
      obtain ⟨hn, hs⟩ := hEq env hall
      rw [rsuvToSingle_sat_iff, rsuvToSingle_sat_iff]; dsimp only [SOSat]; rw [satSigmaB0_env_congr hn hs]
  | and _ _ ih1 ih2 =>
      intro ctx Γ₀ hΓ₀ B₁ B₂ hEq; dsimp [maxNumVarSO, hasFreeStrSO] at hEq
      exact S12Iff.conj
        (ih1 hΓ₀ B₁ B₂ fun env hall => ⟨fun z hz => (hEq env hall).1 z (Nat.le_trans hz (Nat.le_max_left _ _)),
          fun Z hZ => (hEq env hall).2 Z (Bool.or_eq_true _ _ |>.mpr (Or.inl hZ))⟩)
        (ih2 hΓ₀ B₁ B₂ fun env hall => ⟨fun z hz => (hEq env hall).1 z (Nat.le_trans hz (Nat.le_max_right _ _)),
          fun Z hZ => (hEq env hall).2 Z (Bool.or_eq_true _ _ |>.mpr (Or.inr hZ))⟩)
  | or _ _ ih1 ih2 =>
      intro ctx Γ₀ hΓ₀ B₁ B₂ hEq; dsimp [maxNumVarSO, hasFreeStrSO] at hEq
      exact S12Iff.disj
        (ih1 hΓ₀ B₁ B₂ fun env hall => ⟨fun z hz => (hEq env hall).1 z (Nat.le_trans hz (Nat.le_max_left _ _)),
          fun Z hZ => (hEq env hall).2 Z (Bool.or_eq_true _ _ |>.mpr (Or.inl hZ))⟩)
        (ih2 hΓ₀ B₁ B₂ fun env hall => ⟨fun z hz => (hEq env hall).1 z (Nat.le_trans hz (Nat.le_max_right _ _)),
          fun Z hZ => (hEq env hall).2 Z (Bool.or_eq_true _ _ |>.mpr (Or.inr hZ))⟩)
  | bAll x b _ ih =>
      intro ctx Γ₀ hΓ₀ B₁ B₂ hEq; dsimp [maxNumVarSO, hasFreeStrSO] at hEq
      let cb₁ := rsuvCarrier B₁ b; let cb₂ := rsuvCarrier B₂ b
      have hcb : ∀ env : Fin ctx → Nat, (∀ g ∈ Γ₀, evalSigma0b env g = true) →
          bitLen (evalTermPure env cb₁) = bitLen (evalTermPure env cb₂) := fun env hall => by
        obtain ⟨hn, hs⟩ := hEq env hall; rw [bitLen_eval_rsuvCarrier, bitLen_eval_rsuvCarrier]
        exact numTerm_eval_congr
          (fun z hz => hn z (Nat.le_trans hz (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))
          (fun Z hZ => hs Z (Bool.or_eq_true _ _ |>.mpr (Or.inl hZ)))
      exact s12_quant_congr_step hΓ₀ false true cb₁ cb₂ _ _ _ _ hcb rfl rfl
        (fun ρ' hall _ => by
          have hr : ρ' = consEnv (ρ' 0) (fun i => ρ' i.succ) := by funext i; cases i using Fin.cases <;> rfl
          simp only [evalSigma0b, decide_eq_true_eq, evalTermPure_rsuvSuccTerm, evalTermPure_bitLenTerm]
          rw [hr, evalTermPure_rename_succ, evalTermPure_rename_succ, hcb _ hall])
        (ih (fun g mg => by
            rcases List.mem_cons.mp mg with rfl | m1
            · rfl
            · rcases List.mem_cons.mp m1 with rfl | m2
              · rfl
              · obtain ⟨γ, mγ, rfl⟩ := List.mem_map.mp m2; rw [isSigma0b_rename]; exact hΓ₀ γ mγ)
          (B₁.pushNum x cb₁) (B₂.pushNum x cb₂) fun ρ' hall => by
          let j := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
          have hr : ρ' = consEnv j env := by funext i; cases i using Fin.cases <;> rfl
          have hΓ_ev : ∀ g ∈ Γ₀, evalSigma0b env g = true := fun g mg => by
            have hm := hall (g.rename Fin.succ)
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem mg)))
            rwa [hr, evalSigma0b_rename] at hm
          have hj1 : j ≤ bitLen (evalTermPure env cb₁) := by
            have hm := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
            simp only [↓reduceIte, evalSigma0b, decide_eq_true_eq] at hm
            rwa [hr, evalTermPure_bitLenTerm, evalTermPure_rename_succ] at hm
          have hj2 : j ≤ bitLen (evalTermPure env cb₂) := hcb env hΓ_ev ▸ hj1
          rw [hr, (B₁.pushNum_envs env x j cb₁ hj1).1, (B₁.pushNum_envs env x j cb₁ hj1).2,
            (B₂.pushNum_envs env x j cb₂ hj2).1, (B₂.pushNum_envs env x j cb₂ hj2).2]
          obtain ⟨hn, hs⟩ := hEq env hΓ_ev
          exact ⟨fun z hz => by
              rcases Decidable.em (z = x) with rfl | hzx
              · rw [updateEnv_same, updateEnv_same]
              · rw [updateEnv_ne _ _ hzx, updateEnv_ne _ _ hzx]
                exact hn z (Nat.le_trans hz (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))),
            fun Z hZ => hs Z (Bool.or_eq_true _ _ |>.mpr (Or.inr hZ))⟩)
  | bEx x b _ ih =>
      intro ctx Γ₀ hΓ₀ B₁ B₂ hEq; dsimp [maxNumVarSO, hasFreeStrSO] at hEq
      let cb₁ := rsuvCarrier B₁ b; let cb₂ := rsuvCarrier B₂ b
      have hcb : ∀ env : Fin ctx → Nat, (∀ g ∈ Γ₀, evalSigma0b env g = true) →
          bitLen (evalTermPure env cb₁) = bitLen (evalTermPure env cb₂) := fun env hall => by
        obtain ⟨hn, hs⟩ := hEq env hall; rw [bitLen_eval_rsuvCarrier, bitLen_eval_rsuvCarrier]
        exact numTerm_eval_congr
          (fun z hz => hn z (Nat.le_trans hz (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))
          (fun Z hZ => hs Z (Bool.or_eq_true _ _ |>.mpr (Or.inl hZ)))
      exact s12_quant_congr_step hΓ₀ true true cb₁ cb₂ _ _ _ _ hcb rfl rfl
        (fun ρ' hall _ => by
          have hr : ρ' = consEnv (ρ' 0) (fun i => ρ' i.succ) := by funext i; cases i using Fin.cases <;> rfl
          simp only [evalSigma0b, decide_eq_true_eq, evalTermPure_rsuvSuccTerm, evalTermPure_bitLenTerm]
          rw [hr, evalTermPure_rename_succ, evalTermPure_rename_succ, hcb _ hall])
        (ih (fun g mg => by
            rcases List.mem_cons.mp mg with rfl | m1
            · rfl
            · rcases List.mem_cons.mp m1 with rfl | m2
              · rfl
              · obtain ⟨γ, mγ, rfl⟩ := List.mem_map.mp m2; rw [isSigma0b_rename]; exact hΓ₀ γ mγ)
          (B₁.pushNum x cb₁) (B₂.pushNum x cb₂) fun ρ' hall => by
          let j := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
          have hr : ρ' = consEnv j env := by funext i; cases i using Fin.cases <;> rfl
          have hΓ_ev : ∀ g ∈ Γ₀, evalSigma0b env g = true := fun g mg => by
            have hm := hall (g.rename Fin.succ)
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem mg)))
            rwa [hr, evalSigma0b_rename] at hm
          have hj1 : j ≤ bitLen (evalTermPure env cb₁) := by
            have hm := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
            simp only [↓reduceIte, evalSigma0b, decide_eq_true_eq] at hm
            rwa [hr, evalTermPure_bitLenTerm, evalTermPure_rename_succ] at hm
          have hj2 : j ≤ bitLen (evalTermPure env cb₂) := hcb env hΓ_ev ▸ hj1
          rw [hr, (B₁.pushNum_envs env x j cb₁ hj1).1, (B₁.pushNum_envs env x j cb₁ hj1).2,
            (B₂.pushNum_envs env x j cb₂ hj2).1, (B₂.pushNum_envs env x j cb₂ hj2).2]
          obtain ⟨hn, hs⟩ := hEq env hΓ_ev
          exact ⟨fun z hz => by
              rcases Decidable.em (z = x) with rfl | hzx
              · rw [updateEnv_same, updateEnv_same]
              · rw [updateEnv_ne _ _ hzx, updateEnv_ne _ _ hzx]
                exact hn z (Nat.le_trans hz (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))),
            fun Z hZ => hs Z (Bool.or_eq_true _ _ |>.mpr (Or.inr hZ))⟩)
  | exStr X t _ ih =>
      intro ctx Γ₀ hΓ₀ B₁ B₂ hEq; dsimp [maxNumVarSO, hasFreeStrSO] at hEq
      let ct₁ := rsuvCarrier B₁ t; let ct₂ := rsuvCarrier B₂ t
      have hct : ∀ env : Fin ctx → Nat, (∀ g ∈ Γ₀, evalSigma0b env g = true) →
          bitLen (evalTermPure env ct₁) = bitLen (evalTermPure env ct₂) := fun env hall => by
        obtain ⟨hn, hs⟩ := hEq env hall; rw [bitLen_eval_rsuvCarrier, bitLen_eval_rsuvCarrier]
        exact numTerm_eval_congr (fun z hz => hn z (Nat.le_trans hz (Nat.le_max_left _ _)))
          (fun Z hZ => hs Z (Bool.or_eq_true _ _ |>.mpr (Or.inl hZ)))
      exact s12_quant_congr_step hΓ₀ true false
        (rsuvSmashTerm twoPV1Term (s1Term ct₁)) (rsuvSmashTerm twoPV1Term (s1Term ct₂)) _ _ _ _
        (fun env hall => by
          have h1 : bitLen (evalTermPure env (s1Term ct₁)) = bitLen (evalTermPure env ct₁) + 1 := bitLen_s1 _
          have h2 : bitLen (evalTermPure env (s1Term ct₂)) = bitLen (evalTermPure env ct₂) + 1 := bitLen_s1 _
          simp only [↓reduceIte, Bool.false_eq_true, evalTermPure_rsuvSmashTerm]
          unfold smash; rw [h1, h2, hct env hall])
        rfl rfl
        (fun ρ' hall _ => by
          have hr : ρ' = consEnv (ρ' 0) (fun i => ρ' i.succ) := by funext i; cases i using Fin.cases <;> rfl
          simp only [evalSigma0b, Bool.and_eq_true, decide_eq_true_eq, evalTermPure_bitLenTerm]
          rw [hr, evalTermPure_rename_succ, evalTermPure_rename_succ, hct _ hall])
        (ih (fun g mg => by
            rcases List.mem_cons.mp mg with rfl | m1
            · rfl
            · rcases List.mem_cons.mp m1 with rfl | m2
              · rfl
              · obtain ⟨γ, mγ, rfl⟩ := List.mem_map.mp m2; rw [isSigma0b_rename]; exact hΓ₀ γ mγ)
          (B₁.pushStr X) (B₂.pushStr X) fun ρ' hall => by
          let y := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
          have hr : ρ' = consEnv y env := by funext i; cases i using Fin.cases <;> rfl
          have hΓ_ev : ∀ g ∈ Γ₀, evalSigma0b env g = true := fun g mg => by
            have hm := hall (g.rename Fin.succ)
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem mg)))
            rwa [hr, evalSigma0b_rename] at hm
          rw [hr, (B₁.pushStr_envs env X y).1, (B₁.pushStr_envs env X y).2,
            (B₂.pushStr_envs env X y).1, (B₂.pushStr_envs env X y).2]
          obtain ⟨hn, hs⟩ := hEq env hΓ_ev
          exact ⟨fun z hz => hn z (Nat.le_trans hz (Nat.le_max_right _ _)),
            fun Z hZ => by
              rcases Decidable.em (Z = X) with rfl | hZX
              · rw [updateEnv_same, updateEnv_same]
              · rw [updateEnv_ne _ _ hZX, updateEnv_ne _ _ hZX]
                exact hs Z (Bool.or_eq_true _ _ |>.mpr (Or.inr (by simpa [Ne.symm hZX] using hZ)))⟩)
  | allStr X t _ ih =>
      intro ctx Γ₀ hΓ₀ B₁ B₂ hEq; dsimp [maxNumVarSO, hasFreeStrSO] at hEq
      let ct₁ := rsuvCarrier B₁ t; let ct₂ := rsuvCarrier B₂ t
      have hct : ∀ env : Fin ctx → Nat, (∀ g ∈ Γ₀, evalSigma0b env g = true) →
          bitLen (evalTermPure env ct₁) = bitLen (evalTermPure env ct₂) := fun env hall => by
        obtain ⟨hn, hs⟩ := hEq env hall; rw [bitLen_eval_rsuvCarrier, bitLen_eval_rsuvCarrier]
        exact numTerm_eval_congr (fun z hz => hn z (Nat.le_trans hz (Nat.le_max_left _ _)))
          (fun Z hZ => hs Z (Bool.or_eq_true _ _ |>.mpr (Or.inl hZ)))
      exact s12_quant_congr_step hΓ₀ false false
        (rsuvSmashTerm twoPV1Term (s1Term ct₁)) (rsuvSmashTerm twoPV1Term (s1Term ct₂)) _ _ _ _
        (fun env hall => by
          have h1 : bitLen (evalTermPure env (s1Term ct₁)) = bitLen (evalTermPure env ct₁) + 1 := bitLen_s1 _
          have h2 : bitLen (evalTermPure env (s1Term ct₂)) = bitLen (evalTermPure env ct₂) + 1 := bitLen_s1 _
          simp only [↓reduceIte, Bool.false_eq_true, evalTermPure_rsuvSmashTerm]
          unfold smash; rw [h1, h2, hct env hall])
        rfl rfl
        (fun ρ' hall _ => by
          have hr : ρ' = consEnv (ρ' 0) (fun i => ρ' i.succ) := by funext i; cases i using Fin.cases <;> rfl
          simp only [evalSigma0b, Bool.and_eq_true, decide_eq_true_eq, evalTermPure_bitLenTerm]
          rw [hr, evalTermPure_rename_succ, evalTermPure_rename_succ, hct _ hall])
        (ih (fun g mg => by
            rcases List.mem_cons.mp mg with rfl | m1
            · rfl
            · rcases List.mem_cons.mp m1 with rfl | m2
              · rfl
              · obtain ⟨γ, mγ, rfl⟩ := List.mem_map.mp m2; rw [isSigma0b_rename]; exact hΓ₀ γ mγ)
          (B₁.pushStr X) (B₂.pushStr X) fun ρ' hall => by
          let y := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
          have hr : ρ' = consEnv y env := by funext i; cases i using Fin.cases <;> rfl
          have hΓ_ev : ∀ g ∈ Γ₀, evalSigma0b env g = true := fun g mg => by
            have hm := hall (g.rename Fin.succ)
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem mg)))
            rwa [hr, evalSigma0b_rename] at hm
          rw [hr, (B₁.pushStr_envs env X y).1, (B₁.pushStr_envs env X y).2,
            (B₂.pushStr_envs env X y).1, (B₂.pushStr_envs env X y).2]
          obtain ⟨hn, hs⟩ := hEq env hΓ_ev
          exact ⟨fun z hz => hn z (Nat.le_trans hz (Nat.le_max_right _ _)),
            fun Z hZ => by
              rcases Decidable.em (Z = X) with rfl | hZX
              · rw [updateEnv_same, updateEnv_same]
              · rw [updateEnv_ne _ _ hZX, updateEnv_ne _ _ hZX]
                exact hs Z (Bool.or_eq_true _ _ |>.mpr (Or.inr (by simpa [Ne.symm hZX] using hZ)))⟩)

private theorem s12Rsuv_substNumSO_iff {x : Nat} {s : NumTerm} {φ : SOForm}
    (hcap : noCaptureSubstSO x s φ = true) :
    ∀ {ctx : Nat} (B : RSUVBind ctx),
      S12Iff [] (rsuvToSingle B (substNumSO x s φ)) (rsuvToSingle (setNumBind B x (rsuvCarrier B s)) φ) := by
  induction φ with
  | s0 θ =>
      intro ctx B
      refine S12Iff.ofSigma0b (fun _ m => False.elim (List.not_mem_nil m))
        (isSigma0b_rsuvToSingle0 _ _) (isSigma0b_rsuvToSingle0 _ _) fun env _ => ?_
      rw [rsuvToSingle_sat_iff, rsuvToSingle_sat_iff, (setNumBind_envs B x _ env).1,
        (setNumBind_envs B x _ env).2, bitLen_eval_rsuvCarrier]
      dsimp only [substNumSO, SOSat]; rw [satSigmaB0_substNum]
  | and _ _ ih1 ih2 =>
      simp only [noCaptureSubstSO, Bool.and_eq_true] at hcap
      intro ctx B; exact S12Iff.conj (ih1 hcap.1 B) (ih2 hcap.2 B)
  | or _ _ ih1 ih2 =>
      simp only [noCaptureSubstSO, Bool.and_eq_true] at hcap
      intro ctx B; exact S12Iff.disj (ih1 hcap.1 B) (ih2 hcap.2 B)
  | bAll y b _ ih =>
      intro ctx B; dsimp only [substNumSO, rsuvToSingle]; rw [rsuvCarrier_substNum_eq]
      let cb := rsuvCarrier (setNumBind B x (rsuvCarrier B s)) b
      rcases Decidable.em (y = x) with rfl | hyx
      · simp only [↓reduceIte]
        exact s12_quant_congr_step (fun _ m => False.elim (List.not_mem_nil m)) false true cb cb _ _ _ _
          (fun _ _ => rfl) rfl rfl (fun _ _ _ => Iff.rfl)
          (s12Rsuv_env_congr _ (fun g mg => by
              rcases List.mem_cons.mp mg with rfl | m1
              · rfl
              · rcases List.mem_cons.mp m1 with rfl | m2
                · rfl
                · exact False.elim (List.not_mem_nil m2))
            _ _ fun ρ' hall => by
            let j := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
            have hr : ρ' = consEnv j env := by funext i; cases i using Fin.cases <;> rfl
            have hj : j ≤ bitLen (evalTermPure env cb) := by
              have hm := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
              simp only [↓reduceIte, evalSigma0b, decide_eq_true_eq] at hm
              rwa [hr, evalTermPure_bitLenTerm, evalTermPure_rename_succ] at hm
            rw [hr, (B.pushNum_envs env y j cb hj).1, (B.pushNum_envs env y j cb hj).2,
              ((setNumBind B y (rsuvCarrier B s)).pushNum_envs env y j cb hj).1,
              ((setNumBind B y (rsuvCarrier B s)).pushNum_envs env y j cb hj).2,
              (setNumBind_envs B y _ env).1, (setNumBind_envs B y _ env).2, updateEnv_idem]
            exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
      · simp only [noCaptureSubstSO, hyx, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hcap
        simp only [hyx, ↓reduceIte]
        exact s12_quant_congr_step (fun _ m => False.elim (List.not_mem_nil m)) false true cb cb _ _ _ _
          (fun _ _ => rfl) rfl rfl (fun _ _ _ => Iff.rfl)
          (S12Iff.trans (S12Iff.weaken (fun _ m => False.elim (List.not_mem_nil m)) (ih hcap.2 (B.pushNum y cb)))
            (s12Rsuv_env_congr _ (fun g mg => by
                rcases List.mem_cons.mp mg with rfl | m1
                · rfl
                · rcases List.mem_cons.mp m1 with rfl | m2
                  · rfl
                  · exact False.elim (List.not_mem_nil m2))
              _ _ fun ρ' hall => by
              let j := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
              have hr : ρ' = consEnv j env := by funext i; cases i using Fin.cases <;> rfl
              have hj : j ≤ bitLen (evalTermPure env cb) := by
                have hm := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
                simp only [↓reduceIte, evalSigma0b, decide_eq_true_eq] at hm
                rwa [hr, evalTermPure_bitLenTerm, evalTermPure_rename_succ] at hm
              rw [(setNumBind_envs _ x _ ρ').1, (setNumBind_envs _ x _ ρ').2, hr,
                (B.pushNum_envs env y j cb hj).1, (B.pushNum_envs env y j cb hj).2,
                ((setNumBind B x (rsuvCarrier B s)).pushNum_envs env y j cb hj).1,
                ((setNumBind B x (rsuvCarrier B s)).pushNum_envs env y j cb hj).2,
                bitLen_eval_rsuvCarrier, (B.pushNum_envs env y j cb hj).1, (B.pushNum_envs env y j cb hj).2,
                eval_update_unused_num j _ _ hcap.1, (setNumBind_envs B x _ env).1,
                (setNumBind_envs B x _ env).2, bitLen_eval_rsuvCarrier, updateEnv_comm _ j _ hyx]
              exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩))
  | bEx y b _ ih =>
      intro ctx B; dsimp only [substNumSO, rsuvToSingle]; rw [rsuvCarrier_substNum_eq]
      let cb := rsuvCarrier (setNumBind B x (rsuvCarrier B s)) b
      rcases Decidable.em (y = x) with rfl | hyx
      · simp only [↓reduceIte]
        exact s12_quant_congr_step (fun _ m => False.elim (List.not_mem_nil m)) true true cb cb _ _ _ _
          (fun _ _ => rfl) rfl rfl (fun _ _ _ => Iff.rfl)
          (s12Rsuv_env_congr _ (fun g mg => by
              rcases List.mem_cons.mp mg with rfl | m1
              · rfl
              · rcases List.mem_cons.mp m1 with rfl | m2
                · rfl
                · exact False.elim (List.not_mem_nil m2))
            _ _ fun ρ' hall => by
            let j := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
            have hr : ρ' = consEnv j env := by funext i; cases i using Fin.cases <;> rfl
            have hj : j ≤ bitLen (evalTermPure env cb) := by
              have hm := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
              simp only [↓reduceIte, evalSigma0b, decide_eq_true_eq] at hm
              rwa [hr, evalTermPure_bitLenTerm, evalTermPure_rename_succ] at hm
            rw [hr, (B.pushNum_envs env y j cb hj).1, (B.pushNum_envs env y j cb hj).2,
              ((setNumBind B y (rsuvCarrier B s)).pushNum_envs env y j cb hj).1,
              ((setNumBind B y (rsuvCarrier B s)).pushNum_envs env y j cb hj).2,
              (setNumBind_envs B y _ env).1, (setNumBind_envs B y _ env).2, updateEnv_idem]
            exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
      · simp only [noCaptureSubstSO, hyx, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hcap
        simp only [hyx, ↓reduceIte]
        exact s12_quant_congr_step (fun _ m => False.elim (List.not_mem_nil m)) true true cb cb _ _ _ _
          (fun _ _ => rfl) rfl rfl (fun _ _ _ => Iff.rfl)
          (S12Iff.trans (S12Iff.weaken (fun _ m => False.elim (List.not_mem_nil m)) (ih hcap.2 (B.pushNum y cb)))
            (s12Rsuv_env_congr _ (fun g mg => by
                rcases List.mem_cons.mp mg with rfl | m1
                · rfl
                · rcases List.mem_cons.mp m1 with rfl | m2
                  · rfl
                  · exact False.elim (List.not_mem_nil m2))
              _ _ fun ρ' hall => by
              let j := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
              have hr : ρ' = consEnv j env := by funext i; cases i using Fin.cases <;> rfl
              have hj : j ≤ bitLen (evalTermPure env cb) := by
                have hm := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
                simp only [↓reduceIte, evalSigma0b, decide_eq_true_eq] at hm
                rwa [hr, evalTermPure_bitLenTerm, evalTermPure_rename_succ] at hm
              rw [(setNumBind_envs _ x _ ρ').1, (setNumBind_envs _ x _ ρ').2, hr,
                (B.pushNum_envs env y j cb hj).1, (B.pushNum_envs env y j cb hj).2,
                ((setNumBind B x (rsuvCarrier B s)).pushNum_envs env y j cb hj).1,
                ((setNumBind B x (rsuvCarrier B s)).pushNum_envs env y j cb hj).2,
                bitLen_eval_rsuvCarrier, (B.pushNum_envs env y j cb hj).1, (B.pushNum_envs env y j cb hj).2,
                eval_update_unused_num j _ _ hcap.1, (setNumBind_envs B x _ env).1,
                (setNumBind_envs B x _ env).2, bitLen_eval_rsuvCarrier, updateEnv_comm _ j _ hyx]
              exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩))
  | exStr X t _ ih =>
      simp only [noCaptureSubstSO, Bool.and_eq_true, Bool.not_eq_true'] at hcap
      intro ctx B; dsimp only [substNumSO, rsuvToSingle]; rw [rsuvCarrier_substNum_eq]
      let ct := rsuvCarrier (setNumBind B x (rsuvCarrier B s)) t
      exact s12_quant_congr_step (fun _ m => False.elim (List.not_mem_nil m)) true false
        (rsuvSmashTerm twoPV1Term (s1Term ct)) (rsuvSmashTerm twoPV1Term (s1Term ct)) _ _ _ _
        (fun _ _ => rfl) rfl rfl (fun _ _ _ => Iff.rfl)
        (S12Iff.trans (S12Iff.weaken (fun _ m => False.elim (List.not_mem_nil m)) (ih hcap.2 (B.pushStr X)))
          (s12Rsuv_env_congr _ (fun g mg => by
              rcases List.mem_cons.mp mg with rfl | m1
              · rfl
              · rcases List.mem_cons.mp m1 with rfl | m2
                · rfl
                · exact False.elim (List.not_mem_nil m2))
            _ _ fun ρ' _ => by
            let y := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
            have hr : ρ' = consEnv y env := by funext i; cases i using Fin.cases <;> rfl
            rw [(setNumBind_envs _ x _ ρ').1, (setNumBind_envs _ x _ ρ').2, hr,
              (B.pushStr_envs env X y).1, (B.pushStr_envs env X y).2,
              ((setNumBind B x (rsuvCarrier B s)).pushStr_envs env X y).1,
              ((setNumBind B x (rsuvCarrier B s)).pushStr_envs env X y).2,
              bitLen_eval_rsuvCarrier, (B.pushStr_envs env X y).1, (B.pushStr_envs env X y).2,
              eval_updateStr_unused X _ _ _ s hcap.1,
              (setNumBind_envs B x _ env).1, (setNumBind_envs B x _ env).2, bitLen_eval_rsuvCarrier]
            exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩))
  | allStr X t _ ih =>
      simp only [noCaptureSubstSO, Bool.and_eq_true, Bool.not_eq_true'] at hcap
      intro ctx B; dsimp only [substNumSO, rsuvToSingle]; rw [rsuvCarrier_substNum_eq]
      let ct := rsuvCarrier (setNumBind B x (rsuvCarrier B s)) t
      exact s12_quant_congr_step (fun _ m => False.elim (List.not_mem_nil m)) false false
        (rsuvSmashTerm twoPV1Term (s1Term ct)) (rsuvSmashTerm twoPV1Term (s1Term ct)) _ _ _ _
        (fun _ _ => rfl) rfl rfl (fun _ _ _ => Iff.rfl)
        (S12Iff.trans (S12Iff.weaken (fun _ m => False.elim (List.not_mem_nil m)) (ih hcap.2 (B.pushStr X)))
          (s12Rsuv_env_congr _ (fun g mg => by
              rcases List.mem_cons.mp mg with rfl | m1
              · rfl
              · rcases List.mem_cons.mp m1 with rfl | m2
                · rfl
                · exact False.elim (List.not_mem_nil m2))
            _ _ fun ρ' _ => by
            let y := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
            have hr : ρ' = consEnv y env := by funext i; cases i using Fin.cases <;> rfl
            rw [(setNumBind_envs _ x _ ρ').1, (setNumBind_envs _ x _ ρ').2, hr,
              (B.pushStr_envs env X y).1, (B.pushStr_envs env X y).2,
              ((setNumBind B x (rsuvCarrier B s)).pushStr_envs env X y).1,
              ((setNumBind B x (rsuvCarrier B s)).pushStr_envs env X y).2,
              bitLen_eval_rsuvCarrier, (B.pushStr_envs env X y).1, (B.pushStr_envs env X y).2,
              eval_updateStr_unused X _ _ _ s hcap.1,
              (setNumBind_envs B x _ env).1, (setNumBind_envs B x _ env).2, bitLen_eval_rsuvCarrier]
            exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩))

/-! ### `V1BaseEntry`, `V1SOProof`, Choice-Free Soundness, and `v1_to_s12_rsuv` -/

/-- Base `Δ^B_1` (`Σ^B_0` or `RSUV`-translated `Σ₀ᵇ`) formula entry for `V1SOProof.baseValid`. -/
inductive V1BaseEntry where
  | s0 (φ : SigmaB0Form)
  | rsuvS0 {c : Nat} (pol : Bool) (sMap : Fin c → Nat) (nBase sBase : Nat) (φ : BussForm c)
      (hpos : 0 < nBase) (hsMap : ∀ i : Fin c, sMap i < sBase) (hs0 : IsSigma0b φ = true)

/-- Interpret a `V1BaseEntry` as an `SOForm`. -/
def V1BaseEntry.toSO : V1BaseEntry → SOForm
  | .s0 φ => .s0 φ
  | .rsuvS0 pol sMap nBase sBase φ _ _ _ => rsuvBussAux pol sMap nBase sBase φ

/-- Every `V1BaseEntry.toSO` belongs to `Σ¹_1` (`IsSigma11b = true`). -/
@[simp] theorem V1BaseEntry.isSigma11b : ∀ e : V1BaseEntry, IsSigma11b e.toSO = true
  | .s0 _ => rfl
  | .rsuvS0 pol sMap nBase sBase φ _ _ hs0 =>
      isSigma0b_imp_isSigma11b_rsuvBussAux φ pol sMap nBase sBase hs0

/-- Single-sorted `Σ₀ᵇ` `BussForm` counterpart of a `V1BaseEntry` under `B : RSUVBind ctx`. -/
def V1BaseEntry.toBuss {ctx : Nat} (B : RSUVBind ctx) : V1BaseEntry → BussForm ctx
  | .s0 φ => rsuvToSingle0 B φ
  | .rsuvS0 pol sMap _ _ φ _ _ _ =>
      let σ : Fin _ → PV1Term false ctx := fun i => stripSentinelTerm (B.strC (sMap i))
      if pol then φ.subst σ else .neg (φ.subst σ)

private theorem V1BaseEntry.isSigma0b_toBuss {ctx : Nat} (B : RSUVBind ctx) :
    ∀ e : V1BaseEntry, IsSigma0b (e.toBuss B) = true
  | .s0 φ => isSigma0b_rsuvToSingle0 B φ
  | .rsuvS0 pol _ _ _ _ _ _ hs0 => by
      dsimp only [V1BaseEntry.toBuss]; cases pol <;> simp [IsSigma0b, isSigma0b_subst, hs0]

private theorem V1BaseEntry.s12_iff_toBuss {ctx : Nat} (B : RSUVBind ctx) :
    ∀ e : V1BaseEntry, S12Iff [] (rsuvToSingle B e.toSO) (e.toBuss B)
  | .s0 φ => S12Iff.refl (rsuvToSingle0 B φ)
  | .rsuvS0 pol sMap nBase sBase φ hpos hsMap hs0 =>
      s12_rsuvBussAux_sigma0b_iff φ hs0 (fun _ m => False.elim (List.not_mem_nil m))
        B pol sMap nBase sBase (fun i => stripSentinelTerm (B.strC (sMap i))) hpos hsMap
        (fun env _ _ => (evalTermPure_stripSentinelTerm_any env _).symm)

/-- Full two-sorted `V¹` sequent calculus on `SOForm` sequents, extending `CookNguyenV1Proof`
with `Σ^B_0`-comprehension (`compR`), `Δ^B_1` base truths (`baseValid`), Gentzen `LK` rules, and
first-sort `Σ^B_1` number induction (`indSigma11b`). -/
inductive V1SOProof : List SOForm → List SOForm → Prop where
  | ax {Γ Δ : List SOForm} {φ : SOForm} : φ ∈ Γ → φ ∈ Δ → V1SOProof Γ Δ
  | weaken {Γ₁ Γ₂ Δ₁ Δ₂ : List SOForm} :
      (∀ γ ∈ Γ₁, γ ∈ Γ₂) → (∀ δ ∈ Δ₁, δ ∈ Δ₂) → V1SOProof Γ₁ Δ₁ → V1SOProof Γ₂ Δ₂
  | cut {Γ Δ : List SOForm} (A : SOForm) :
      V1SOProof Γ (A :: Δ) → V1SOProof (A :: Γ) Δ → V1SOProof Γ Δ
  | ofCookNguyen {Γ : List SigmaB0Form} {Δ : List Sig11} :
      CookNguyenV1Proof Γ Δ → V1SOProof (Γ.map .s0) (Δ.map Sig11.toSO)
  | baseValid (Γe Δe : List V1BaseEntry)
      (hvalid : ∀ (ρ : Nat → Nat) (σ : Nat → List Bool),
        (∀ g ∈ Γe, SOSat ρ σ g.toSO) → ∃ d ∈ Δe, SOSat ρ σ d.toSO) :
      V1SOProof (Γe.map V1BaseEntry.toSO) (Δe.map V1BaseEntry.toSO)
  | compR {Γ Δ : List SOForm} (Y i : Nat) (t : NumTerm) (θ : SigmaB0Form)
      (htY : t.hasStrVar Y = false) (hθY : θ.hasStrVar Y = false) (hi : t.maxVar < i) :
      V1SOProof Γ (.exStr Y t (.s0 (.bAll i t (.iff (.mem (.var i) Y) θ))) :: Δ)
  | andL {Γ Δ : List SOForm} {φ ψ : SOForm} :
      V1SOProof (φ :: ψ :: Γ) Δ → V1SOProof (.and φ ψ :: Γ) Δ
  | andR {Γ Δ : List SOForm} {φ ψ : SOForm} :
      V1SOProof Γ (φ :: Δ) → V1SOProof Γ (ψ :: Δ) → V1SOProof Γ (.and φ ψ :: Δ)
  | orL {Γ Δ : List SOForm} {φ ψ : SOForm} :
      V1SOProof (φ :: Γ) Δ → V1SOProof (ψ :: Γ) Δ → V1SOProof (.or φ ψ :: Γ) Δ
  | orR {Γ Δ : List SOForm} {φ ψ : SOForm} :
      V1SOProof Γ (φ :: ψ :: Δ) → V1SOProof Γ (.or φ ψ :: Δ)
  | bExL {Γ Δ : List SOForm} {x : Nat} (y : Nat) {b : NumTerm} {φ : SOForm}
      (hy : b.maxVar < y ∧ maxNumVarSO φ < y ∧
        (∀ γ ∈ Γ, maxNumVarSO γ < y) ∧ (∀ δ ∈ Δ, maxNumVarSO δ < y)) :
      V1SOProof (.s0 (.lt (.var y) b) :: substNumSO x (.var y) φ :: Γ) Δ →
      V1SOProof (.bEx x b φ :: Γ) Δ
  | bExR {Γ Δ : List SOForm} {x : Nat} {b : NumTerm} (s : NumTerm) {φ : SOForm}
      (hcap : noCaptureSubstSO x s φ = true) :
      V1SOProof Γ (.s0 (.lt s b) :: Δ) → V1SOProof Γ (substNumSO x s φ :: Δ) →
      V1SOProof Γ (.bEx x b φ :: Δ)
  | bAllL {Γ Δ : List SOForm} {x : Nat} {b : NumTerm} (s : NumTerm) {φ : SOForm}
      (hcap : noCaptureSubstSO x s φ = true) :
      V1SOProof Γ (.s0 (.lt s b) :: Δ) → V1SOProof (substNumSO x s φ :: Γ) Δ →
      V1SOProof (.bAll x b φ :: Γ) Δ
  | bAllR {Γ Δ : List SOForm} {x : Nat} (y : Nat) {b : NumTerm} {φ : SOForm}
      (hy : b.maxVar < y ∧ maxNumVarSO φ < y ∧
        (∀ γ ∈ Γ, maxNumVarSO γ < y) ∧ (∀ δ ∈ Δ, maxNumVarSO δ < y)) :
      V1SOProof (.s0 (.lt (.var y) b) :: Γ) (substNumSO x (.var y) φ :: Δ) →
      V1SOProof Γ (.bAll x b φ :: Δ)
  | exStrL {Γ Δ : List SOForm} {Y : Nat} (Z : Nat) {t : NumTerm} {φ : SOForm}
      (hZ : t.hasStrVar Z = false ∧ hasBoundStrSO Z φ = false ∧
        (Z ≠ Y → hasFreeStrSO Z φ = false) ∧
        (∀ γ ∈ Γ, hasFreeStrSO Z γ = false) ∧ (∀ δ ∈ Δ, hasFreeStrSO Z δ = false)) :
      V1SOProof (.s0 (.eq (.len Z) t) :: renameFreeStrSO Y Z φ :: Γ) Δ →
      V1SOProof (.exStr Y t φ :: Γ) Δ
  | exStrR {Γ Δ : List SOForm} {Y : Nat} (Z : Nat) {t : NumTerm} {φ : SOForm}
      (hZ : hasBoundStrSO Z φ = false) :
      V1SOProof Γ (.s0 (.eq (.len Z) t) :: Δ) →
      V1SOProof Γ (renameFreeStrSO Y Z φ :: Δ) → V1SOProof Γ (.exStr Y t φ :: Δ)
  | allStrL {Γ Δ : List SOForm} {Y : Nat} (Z : Nat) {t : NumTerm} {φ : SOForm}
      (hZ : hasBoundStrSO Z φ = false) :
      V1SOProof Γ (.s0 (.eq (.len Z) t) :: Δ) →
      V1SOProof (renameFreeStrSO Y Z φ :: Γ) Δ → V1SOProof (.allStr Y t φ :: Γ) Δ
  | allStrR {Γ Δ : List SOForm} {Y : Nat} (Z : Nat) {t : NumTerm} {φ : SOForm}
      (hZ : t.hasStrVar Z = false ∧ hasBoundStrSO Z φ = false ∧
        (Z ≠ Y → hasFreeStrSO Z φ = false) ∧
        (∀ γ ∈ Γ, hasFreeStrSO Z γ = false) ∧ (∀ δ ∈ Δ, hasFreeStrSO Z δ = false)) :
      V1SOProof (.s0 (.eq (.len Z) t) :: Γ) (renameFreeStrSO Y Z φ :: Δ) →
      V1SOProof Γ (.allStr Y t φ :: Δ)
  | indSigma11b {Γ Δ : List SOForm} (x y : Nat) (t : NumTerm) (φ : SOForm)
      (hφ : IsSigma11b φ = true) (hcap : noCaptureSubstSO x t φ = true)
      (hy : maxNumVarSO φ < y ∧ (∀ γ ∈ Γ, maxNumVarSO γ < y) ∧ (∀ δ ∈ Δ, maxNumVarSO δ < y)) :
      V1SOProof Γ (substNumSO x .zero φ :: Δ) →
      V1SOProof (substNumSO x (.var y) φ :: Γ) (substNumSO x (.add (.var y) .one) φ :: Δ) →
      V1SOProof Γ (substNumSO x t φ :: Δ)

/-- Substituting a fresh variable `y > maxNumVarSO φ` into `φ` never captures bound variables. -/
theorem noCaptureSubstSO_var_of_gt {x y : Nat} {φ : SOForm} (hy : maxNumVarSO φ < y) :
    noCaptureSubstSO x (.var y) φ = true :=
  noCaptureSubstSO_of_gt (fun _ h => (decide_eq_true_eq.mp h).symm) (fun _ => rfl) hy

/-- Substituting `.add (.var y) .one` for fresh `y > maxNumVarSO φ` never captures bound variables. -/
theorem noCaptureSubstSO_add1_of_gt {x y : Nat} {φ : SOForm} (hy : maxNumVarSO φ < y) :
    noCaptureSubstSO x (.add (.var y) .one) φ = true :=
  noCaptureSubstSO_of_gt
    (fun _ h => by
      dsimp [hasNumVarTerm] at h; rw [Bool.or_false, decide_eq_true_eq] at h; exact h.symm)
    (fun _ => rfl) hy

private def wordsOfLen : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (wordsOfLen n).map (false :: ·) ++ (wordsOfLen n).map (true :: ·)

private theorem mem_wordsOfLen_iff {n : Nat} {w : List Bool} : w ∈ wordsOfLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero => cases w <;> simp [wordsOfLen]
  | succ n ih =>
      cases w with
      | nil =>
          dsimp only [wordsOfLen]; rw [List.mem_append, List.mem_map, List.mem_map]
          exact ⟨fun h => h.elim (fun ⟨_, _, e⟩ => by cases e)
            (fun ⟨_, _, e⟩ => by cases e), Nat.noConfusion⟩
      | cons b bs =>
          dsimp only [wordsOfLen, List.length]; rw [List.mem_append, List.mem_map, List.mem_map]
          cases b
          · exact ⟨fun h => h.elim (fun ⟨_, hu, e⟩ => by cases e; exact congrArg Nat.succ (ih.mp hu))
              (fun ⟨_, _, e⟩ => Bool.noConfusion (List.cons.inj e).1),
              fun h => Or.inl ⟨bs, ih.mpr (Nat.succ.inj h), rfl⟩⟩
          · exact ⟨fun h => h.elim (fun ⟨_, _, e⟩ => Bool.noConfusion (List.cons.inj e).1)
              (fun ⟨_, hu, e⟩ => by cases e; exact congrArg Nat.succ (ih.mp hu)),
              fun h => Or.inr ⟨bs, ih.mpr (Nat.succ.inj h), rfl⟩⟩

/-- Computable Boolean evaluator for arbitrary `SOForm` formulas over finite words (`[propext, Quot.sound]`). -/
def evalSOForm (ρ : Nat → Nat) (σ : Nat → List Bool) : SOForm → Bool
  | .s0 φ => satSigmaB0 ρ σ φ
  | .and φ ψ => evalSOForm ρ σ φ && evalSOForm ρ σ ψ
  | .or φ ψ => evalSOForm ρ σ φ || evalSOForm ρ σ ψ
  | .bAll x b φ => (List.range (b.eval ρ σ)).all fun j => evalSOForm (updateEnv ρ x j) σ φ
  | .bEx x b φ => (List.range (b.eval ρ σ)).any fun j => evalSOForm (updateEnv ρ x j) σ φ
  | .exStr X t φ => (wordsOfLen (t.eval ρ σ)).any fun w => evalSOForm ρ (updateEnv σ X w) φ
  | .allStr X t φ => (wordsOfLen (t.eval ρ σ)).all fun w => evalSOForm ρ (updateEnv σ X w) φ

/-- Exact equivalence `evalSOForm ρ σ φ = true ↔ SOSat ρ σ φ` (`100%` choice-free). -/
theorem evalSOForm_iff_soSat (φ : SOForm) :
    ∀ (ρ : Nat → Nat) (σ : Nat → List Bool), evalSOForm ρ σ φ = true ↔ SOSat ρ σ φ := by
  induction φ with
  | s0 _ => intro _ _; exact Iff.rfl
  | and _ _ ih1 ih2 => intro ρ σ; dsimp only [evalSOForm, SOSat]; rw [Bool.and_eq_true, ih1, ih2]
  | or _ _ ih1 ih2 => intro ρ σ; dsimp only [evalSOForm, SOSat]; rw [Bool.or_eq_true, ih1, ih2]
  | bAll x b _ ih =>
      intro ρ σ; dsimp only [evalSOForm, SOSat]; rw [List.all_eq_true]
      exact forall_congr' fun j => imp_congr List.mem_range (ih (updateEnv ρ x j) σ)
  | bEx x b _ ih =>
      intro ρ σ; dsimp only [evalSOForm, SOSat]; rw [List.any_eq_true]
      exact exists_congr fun j => and_congr List.mem_range (ih (updateEnv ρ x j) σ)
  | exStr X t _ ih =>
      intro ρ σ; dsimp only [evalSOForm, SOSat]; rw [List.any_eq_true]
      exact exists_congr fun w => and_congr mem_wordsOfLen_iff (ih ρ (updateEnv σ X w))
  | allStr X t _ ih =>
      intro ρ σ; dsimp only [evalSOForm, SOSat]; rw [List.all_eq_true]
      exact forall_congr' fun w => imp_congr mem_wordsOfLen_iff (ih ρ (updateEnv σ X w))

/-- **Standard-Model Soundness of `V1SOProof` (`[propext, Quot.sound]`):**
Every `V1SOProof Γ Δ` derivation is constructively sound over standard finite binary words. -/
theorem v1SO_sound {Γ Δ : List SOForm} (π : V1SOProof Γ Δ) :
    ∀ (ρ : Nat → Nat) (σ : Nat → List Bool), (∀ γ ∈ Γ, SOSat ρ σ γ) → ∃ δ ∈ Δ, SOSat ρ σ δ := by
  induction π with
  | ax h1 h2 => exact fun _ _ hΓ => ⟨_, h2, hΓ _ h1⟩
  | weaken hΓ hΔ _ ih =>
      exact fun ρ σ h => let ⟨δ, mδ, hs⟩ := ih ρ σ (fun γ m => h γ (hΓ γ m)); ⟨δ, hΔ δ mδ, hs⟩
  | cut _ _ _ ih1 ih2 =>
      intro ρ σ hΓ; obtain ⟨d, md, hs⟩ := ih1 ρ σ hΓ
      exact (List.mem_cons.mp md).elim
        (fun e => ih2 ρ σ fun g mg => (List.mem_cons.mp mg).elim (· ▸ e ▸ hs) (hΓ g))
        (fun m' => ⟨d, m', hs⟩)
  | ofCookNguyen q =>
      intro ρ σ hΓ
      obtain ⟨δ, mδ, hs⟩ := v12_sound q ρ σ fun γ mγ => hΓ (.s0 γ) (List.mem_map_of_mem mγ)
      exact ⟨δ.toSO, List.mem_map_of_mem mδ, hs⟩
  | baseValid _ _ hvalid =>
      intro ρ σ hΓ
      obtain ⟨d, md, hs⟩ := hvalid ρ σ fun g mg => hΓ g.toSO (List.mem_map_of_mem mg)
      exact ⟨d.toSO, List.mem_map_of_mem md, hs⟩
  | compR Y i t θ htY hθY _ =>
      intro ρ σ _
      let w := tab (t.eval ρ σ) (fun j => satSigmaB0 (updateEnv ρ i j) σ θ)
      refine ⟨_, List.mem_cons_self, w, tab_length _ _, ?_⟩
      dsimp only [SOSat, satSigmaB0]; rw [eval_updateStr_unused Y w ρ σ t htY, List.all_eq_true]
      intro j hj; have hj_lt := List.mem_range.mp hj
      rw [satSigmaB0_iff, beq_iff_eq, satSigmaB0_updateStr_unused Y w σ θ _ hθY]
      dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen]
      rw [updateEnv_same, updateEnv_same, lookup_tab, decide_eq_true hj_lt, Bool.true_and]
  | andL _ ih =>
      intro ρ σ hΓ; obtain ⟨h1, h2⟩ := hΓ _ List.mem_cons_self
      exact ih ρ σ fun g mg => (List.mem_cons.mp mg).elim (· ▸ h1) fun m1 =>
        (List.mem_cons.mp m1).elim (· ▸ h2) fun m2 => hΓ g (List.mem_cons_of_mem _ m2)
  | andR _ _ ih1 ih2 =>
      intro ρ σ hΓ; obtain ⟨d1, m1, s1⟩ := ih1 ρ σ hΓ
      rcases List.mem_cons.mp m1 with rfl | r1
      · obtain ⟨d2, m2, s2⟩ := ih2 ρ σ hΓ
        exact (List.mem_cons.mp m2).elim (fun e => ⟨_, List.mem_cons_self, ⟨s1, e ▸ s2⟩⟩)
          (fun r2 => ⟨d2, List.mem_cons_of_mem _ r2, s2⟩)
      · exact ⟨d1, List.mem_cons_of_mem _ r1, s1⟩
  | orL _ _ ih1 ih2 =>
      intro ρ σ hΓ; rcases hΓ _ List.mem_cons_self with h1 | h2
      · exact ih1 ρ σ fun g mg => (List.mem_cons.mp mg).elim (· ▸ h1) (fun m => hΓ g (List.mem_cons_of_mem _ m))
      · exact ih2 ρ σ fun g mg => (List.mem_cons.mp mg).elim (· ▸ h2) (fun m => hΓ g (List.mem_cons_of_mem _ m))
  | orR _ ih =>
      intro ρ σ hΓ; obtain ⟨d, md, hs⟩ := ih ρ σ hΓ
      rcases List.mem_cons.mp md with rfl | m1
      · exact ⟨_, List.mem_cons_self, Or.inl hs⟩
      · exact (List.mem_cons.mp m1).elim (fun e => ⟨_, List.mem_cons_self, Or.inr (e ▸ hs)⟩)
          (fun m2 => ⟨d, List.mem_cons_of_mem _ m2, hs⟩)
  | @bExL _ _ x y b φ hy _ ih =>
      intro ρ σ hΓ; obtain ⟨j, hj, hφ⟩ := hΓ _ List.mem_cons_self
      have hcap_y : noCaptureSubstSO x (.var y) φ = true := noCaptureSubstSO_var_of_gt hy.2.1
      obtain ⟨d, md, hs⟩ := ih (updateEnv ρ y j) σ fun g mg => by
        rcases List.mem_cons.mp mg with rfl | m1
        · dsimp only [SOSat, satSigmaB0]; rw [decide_eq_true_eq,
            eval_update_fresh y j ρ σ b hy.1]; simpa [NumTerm.eval, NumTerm.evalLen, updateEnv_same] using hj
        · rcases List.mem_cons.mp m1 with rfl | m2
          · rw [soSat_substNumSO hcap_y]; dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_same]
            rcases Decidable.em (x = y) with rfl | hxy
            · rwa [updateEnv_idem]
            · rw [updateEnv_comm _ j j (Ne.symm hxy)]; exact (soSat_updateNum_fresh j hy.2.1 _ σ).mpr hφ
          · exact (soSat_updateNum_fresh j (hy.2.2.1 g m2) ρ σ).mpr (hΓ g (List.mem_cons_of_mem _ m2))
      exact ⟨d, md, (soSat_updateNum_fresh j (hy.2.2.2 d md) ρ σ).mp hs⟩
  | bExR s hcap _ _ ih1 ih2 =>
      intro ρ σ hΓ; obtain ⟨d1, m1, s1⟩ := ih1 ρ σ hΓ
      rcases List.mem_cons.mp m1 with rfl | r1
      · obtain ⟨d2, m2, s2⟩ := ih2 ρ σ hΓ
        rcases List.mem_cons.mp m2 with rfl | r2
        · exact ⟨_, List.mem_cons_self, s.eval ρ σ,
            by simpa [SOSat, satSigmaB0, decide_eq_true_eq] using s1,
            (soSat_substNumSO hcap ρ σ).mp s2⟩
        · exact ⟨d2, List.mem_cons_of_mem _ r2, s2⟩
      · exact ⟨d1, List.mem_cons_of_mem _ r1, s1⟩
  | @bAllL _ _ _ b s _ hcap _ _ ih1 ih2 =>
      intro ρ σ hΓ; have hall := hΓ _ List.mem_cons_self
      obtain ⟨d1, m1, s1⟩ := ih1 ρ σ fun g mg => hΓ g (List.mem_cons_of_mem _ mg)
      rcases List.mem_cons.mp m1 with rfl | r1
      · have hlt : s.eval ρ σ < b.eval ρ σ := by
          dsimp only [SOSat, satSigmaB0] at s1; exact decide_eq_true_eq.mp s1
        have hsub := (soSat_substNumSO hcap ρ σ).mpr (hall (s.eval ρ σ) hlt)
        exact ih2 ρ σ fun g mg => (List.mem_cons.mp mg).elim (· ▸ hsub)
          (fun m => hΓ g (List.mem_cons_of_mem _ m))
      · exact ⟨d1, r1, s1⟩
  | @bAllR _ _ x y b φ hy _ ih =>
      intro ρ σ hΓ; cases hb : evalSOForm ρ σ (.bAll x b φ) with
      | true => exact ⟨_, List.mem_cons_self, (evalSOForm_iff_soSat _ ρ σ).mp hb⟩
      | false =>
          have hcap_y : noCaptureSubstSO x (.var y) φ = true := noCaptureSubstSO_var_of_gt hy.2.1
          dsimp only [evalSOForm] at hb; rw [list_all_eq_false_iff] at hb
          obtain ⟨j, hjr, hjn⟩ := hb; have hj := List.mem_range.mp hjr
          obtain ⟨d, md, hs⟩ := ih (updateEnv ρ y j) σ fun g mg =>
            (List.mem_cons.mp mg).elim
              (fun e => e ▸ by
                dsimp only [SOSat, satSigmaB0]
                rw [decide_eq_true_eq, eval_update_fresh y j ρ σ b hy.1]
                simpa [NumTerm.eval, NumTerm.evalLen, updateEnv_same] using hj)
              (fun m => (soSat_updateNum_fresh j (hy.2.2.1 g m) ρ σ).mpr (hΓ g m))
          rcases List.mem_cons.mp md with rfl | r1
          · rw [soSat_substNumSO hcap_y] at hs
            dsimp only [NumTerm.eval, NumTerm.evalLen] at hs; rw [updateEnv_same] at hs
            have hφ' : SOSat (updateEnv ρ x j) σ φ := by
              rcases Decidable.em (x = y) with rfl | hxy
              · rwa [updateEnv_idem] at hs
              · rw [updateEnv_comm _ j j (Ne.symm hxy)] at hs
                exact (soSat_updateNum_fresh j hy.2.1 _ σ).mp hs
            exact Bool.noConfusion (hjn ▸ (evalSOForm_iff_soSat φ _ σ).mpr hφ')
          · exact ⟨d, List.mem_cons_of_mem _ r1, (soSat_updateNum_fresh j (hy.2.2.2 d r1) ρ σ).mp hs⟩
  | @exStrL _ _ Y Z t φ hZ _ ih =>
      intro ρ σ hΓ; obtain ⟨w, hw, hφ⟩ := hΓ _ List.mem_cons_self
      obtain ⟨d, md, hs⟩ := ih ρ (updateEnv σ Z w) fun g mg => by
        rcases List.mem_cons.mp mg with rfl | m1
        · dsimp only [SOSat, satSigmaB0]; rw [decide_eq_true_eq, eval_updateStr_unused Z w ρ σ t hZ.1]
          simpa [NumTerm.eval, NumTerm.evalLen, updateEnv_same] using hw
        · rcases List.mem_cons.mp m1 with rfl | m2
          · rw [soSat_renameFreeStrSO hZ.2.1, updateEnv_same]
            rcases Decidable.em (Z = Y) with rfl | hZY
            · rwa [updateEnv_idem]
            · rw [updateEnv_comm _ w w hZY]
              exact (soSat_updateStr_unused w (hZ.2.2.1 hZY) ρ _).mpr hφ
          · exact (soSat_updateStr_unused w (hZ.2.2.2.1 g m2) ρ σ).mpr (hΓ g (List.mem_cons_of_mem _ m2))
      exact ⟨d, md, (soSat_updateStr_unused w (hZ.2.2.2.2 d md) ρ σ).mp hs⟩
  | @exStrR _ _ _ Z t _ hZ _ _ ih1 ih2 =>
      intro ρ σ hΓ; obtain ⟨d1, m1, s1⟩ := ih1 ρ σ hΓ
      rcases List.mem_cons.mp m1 with rfl | r1
      · obtain ⟨d2, m2, s2⟩ := ih2 ρ σ hΓ
        rcases List.mem_cons.mp m2 with rfl | r2
        · exact ⟨_, List.mem_cons_self, σ Z,
            by dsimp only [SOSat, satSigmaB0] at s1; exact decide_eq_true_eq.mp s1,
            (soSat_renameFreeStrSO hZ ρ σ).mp s2⟩
        · exact ⟨d2, List.mem_cons_of_mem _ r2, s2⟩
      · exact ⟨d1, List.mem_cons_of_mem _ r1, s1⟩
  | @allStrL _ _ _ Z t _ hZ _ _ ih1 ih2 =>
      intro ρ σ hΓ; have hall := hΓ _ List.mem_cons_self
      obtain ⟨d1, m1, s1⟩ := ih1 ρ σ fun g mg => hΓ g (List.mem_cons_of_mem _ mg)
      rcases List.mem_cons.mp m1 with rfl | r1
      · have hlen : (σ Z).length = t.eval ρ σ := by
          dsimp only [SOSat, satSigmaB0] at s1; exact decide_eq_true_eq.mp s1
        have hsub := (soSat_renameFreeStrSO hZ ρ σ).mpr (hall (σ Z) hlen)
        exact ih2 ρ σ fun g mg => (List.mem_cons.mp mg).elim (· ▸ hsub)
          (fun m => hΓ g (List.mem_cons_of_mem _ m))
      · exact ⟨d1, r1, s1⟩
  | @allStrR _ _ Y Z t φ hZ _ ih =>
      intro ρ σ hΓ; cases hb : evalSOForm ρ σ (.allStr Y t φ) with
      | true => exact ⟨_, List.mem_cons_self, (evalSOForm_iff_soSat _ ρ σ).mp hb⟩
      | false =>
          dsimp only [evalSOForm] at hb; rw [list_all_eq_false_iff] at hb
          obtain ⟨w, hwr, hwn⟩ := hb; have hw := mem_wordsOfLen_iff.mp hwr
          obtain ⟨d, md, hs⟩ := ih ρ (updateEnv σ Z w) fun g mg =>
            (List.mem_cons.mp mg).elim
              (fun e => e ▸ by
                dsimp only [SOSat, satSigmaB0]
                rw [decide_eq_true_eq, eval_updateStr_unused Z w ρ σ t hZ.1]
                simpa [NumTerm.eval, NumTerm.evalLen, updateEnv_same] using hw)
              (fun m => (soSat_updateStr_unused w (hZ.2.2.2.1 g m) ρ σ).mpr (hΓ g m))
          rcases List.mem_cons.mp md with rfl | r1
          · rw [soSat_renameFreeStrSO hZ.2.1, updateEnv_same] at hs
            have hφ' : SOSat ρ (updateEnv σ Y w) φ := by
              rcases Decidable.em (Z = Y) with rfl | hZY
              · rwa [updateEnv_idem] at hs
              · rw [updateEnv_comm _ w w hZY] at hs
                exact (soSat_updateStr_unused w (hZ.2.2.1 hZY) ρ _).mp hs
            exact Bool.noConfusion (hwn ▸ (evalSOForm_iff_soSat φ ρ _).mpr hφ')
          · exact ⟨d, List.mem_cons_of_mem _ r1, (soSat_updateStr_unused w (hZ.2.2.2.2 d r1) ρ σ).mp hs⟩
  | @indSigma11b _ Δ' x y t φ _ hcap hy _ _ ih0 ihs =>
      intro ρ σ hΓ
      have hc0 : noCaptureSubstSO x .zero φ = true := noCaptureSubstSO_zero x φ
      have hcy : noCaptureSubstSO x (.var y) φ = true := noCaptureSubstSO_var_of_gt hy.1
      have hcy1 : noCaptureSubstSO x (.add (.var y) .one) φ = true := noCaptureSubstSO_add1_of_gt hy.1
      have hct : noCaptureSubstSO x t φ = true := hcap
      have hrec : ∀ k : Nat, SOSat (updateEnv ρ x k) σ φ ∨ ∃ δ ∈ Δ', SOSat ρ σ δ := fun k => by
        induction k with
        | zero =>
            obtain ⟨d, md, hs⟩ := ih0 ρ σ hΓ
            exact (List.mem_cons.mp md).elim
              (fun e => Or.inl ((soSat_substNumSO hc0 ρ σ).mp (e ▸ hs)))
              (fun r1 => Or.inr ⟨d, r1, hs⟩)
        | succ k ihk =>
            rcases ihk with hprev | hside
            · have hy_sub : SOSat (updateEnv ρ y k) σ (substNumSO x (.var y) φ) := by
                rw [soSat_substNumSO hcy]; dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_same]
                rcases Decidable.em (x = y) with rfl | hxy
                · rw [updateEnv_idem]; exact hprev
                · rw [updateEnv_comm _ k k (Ne.symm hxy)]; exact (soSat_updateNum_fresh k hy.1 _ σ).mpr hprev
              obtain ⟨d, md, hs⟩ := ihs (updateEnv ρ y k) σ fun g mg =>
                (List.mem_cons.mp mg).elim (· ▸ hy_sub)
                  (fun m => (soSat_updateNum_fresh k (hy.2.1 g m) ρ σ).mpr (hΓ g m))
              rcases List.mem_cons.mp md with rfl | r1
              · rw [soSat_substNumSO hcy1] at hs
                have hev : (NumTerm.add (.var y) .one).eval (updateEnv ρ y k) σ = k + 1 := by
                  dsimp [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_same]
                rw [hev] at hs; left
                rcases Decidable.em (x = y) with rfl | hxy
                · rwa [updateEnv_idem] at hs
                · rw [updateEnv_comm _ k (k + 1) (Ne.symm hxy)] at hs
                  exact (soSat_updateNum_fresh k hy.1 _ σ).mp hs
              · exact Or.inr ⟨d, r1, (soSat_updateNum_fresh k (hy.2.2 d r1) ρ σ).mp hs⟩
            · exact Or.inr hside
      rcases hrec (t.eval ρ σ) with hfin | ⟨δ, mδ, hs⟩
      · exact ⟨_, List.mem_cons_self, (soSat_substNumSO hct ρ σ).mpr hfin⟩
      · exact ⟨δ, List.mem_cons_of_mem _ mδ, hs⟩

private theorem fullS12_mapL_iff {ctx : Nat} {Γ₀ : List (BussForm ctx)} {α : Type*}
    (f₁ f₂ : α → BussForm ctx) :
    ∀ (Γ : List α) {Γ' Δ : List (BussForm ctx)},
      (∀ g ∈ Γ₀, g ∈ Γ') → (∀ a ∈ Γ, S12Iff Γ₀ (f₁ a) (f₂ a)) →
      FullS12ProofAx S12RsuvAx (Γ.map f₂ ++ Γ') Δ → FullS12ProofAx S12RsuvAx (Γ.map f₁ ++ Γ') Δ
  | [], _, _, _, _, p => p
  | a :: Γ, Γ', _, hsub, hiff, p => by
      dsimp only [List.map, List.cons_append] at p ⊢
      have p_in : FullS12ProofAx S12RsuvAx (Γ.map f₂ ++ (f₂ a :: Γ')) _ :=
        .weaken (fun g mg => by
            rcases List.mem_cons.mp mg with rfl | m'
            · exact List.mem_append_right _ List.mem_cons_self
            · rcases List.mem_append.mp m' with mL | mR
              · exact List.mem_append_left _ mL
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ mR)) (fun _ m => m) p
      have p_rec := fullS12_mapL_iff f₁ f₂ Γ
        (fun g mg => List.mem_cons_of_mem _ (hsub g mg))
        (fun x mx => hiff x (List.mem_cons_of_mem _ mx)) p_in
      exact .cut (f₂ a)
        (.weaken (fun g mg => by
            rcases List.mem_cons.mp mg with rfl | m'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_append_right _ (hsub g m')))
          (fun d md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
            (fun m' => False.elim (List.not_mem_nil m'))) (hiff a List.mem_cons_self).1)
        (.weaken (fun g mg => by
            rcases List.mem_append.mp mg with mL | mR
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ mL))
            · rcases List.mem_cons.mp mR with rfl | mR'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ mR')))
          (fun _ m => m) p_rec)

private theorem fullS12_mapR_iff {ctx : Nat} {Γ₀ : List (BussForm ctx)} {α : Type*}
    (f₁ f₂ : α → BussForm ctx) :
    ∀ (Δ : List α) {Γ Δ' : List (BussForm ctx)},
      (∀ g ∈ Γ₀, g ∈ Γ) → (∀ a ∈ Δ, S12Iff Γ₀ (f₁ a) (f₂ a)) →
      FullS12ProofAx S12RsuvAx Γ (Δ.map f₁ ++ Δ') → FullS12ProofAx S12RsuvAx Γ (Δ.map f₂ ++ Δ')
  | [], _, _, _, _, p => p
  | a :: Δ, Γ, Δ', hsub, hiff, p => by
      dsimp only [List.map, List.cons_append] at p ⊢
      have p_mid : FullS12ProofAx S12RsuvAx Γ (f₂ a :: (Δ.map f₁ ++ Δ')) :=
        .cut (f₁ a)
          (.weaken (fun _ m => m) (fun d md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
              (fun m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))) p)
          (.weaken (fun g mg => by
              rcases List.mem_cons.mp mg with rfl | m'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (hsub g m'))
            (fun d md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
              (fun m' => False.elim (List.not_mem_nil m'))) (hiff a List.mem_cons_self).1)
      have p_cut : FullS12ProofAx S12RsuvAx Γ (Δ.map f₁ ++ (f₂ a :: Δ')) :=
        .weaken (fun _ m => m) (fun d md => by
            rcases List.mem_cons.mp md with rfl | m'
            · exact List.mem_append_right _ List.mem_cons_self
            · rcases List.mem_append.mp m' with mL | mR
              · exact List.mem_append_left _ mL
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ mR)) p_mid
      exact .weaken (fun _ m => m) (fun d md => by
          rcases List.mem_append.mp md with mL | mR
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ mL)
          · rcases List.mem_cons.mp mR with rfl | mR'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_append_right _ mR'))
        (fullS12_mapR_iff f₁ f₂ Δ hsub (fun x mx => hiff x (List.mem_cons_of_mem _ mx)) p_cut)

private theorem rsuvBind_rename_envs {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (B : RSUVBind c₁) (env : Fin c₂ → Nat) :
    (B.rename r).toNumEnv env = B.toNumEnv (fun i => env (r i)) ∧
    (B.rename r).toStrEnv env = B.toStrEnv (fun i => env (r i)) :=
  ⟨funext fun z => by dsimp only [RSUVBind.toNumEnv, RSUVBind.rename]; unfold evalTermPure; rw [evalTerm_rename],
   funext fun Z => by dsimp only [RSUVBind.toStrEnv, RSUVBind.rename]; unfold evalTermPure; rw [evalTerm_rename]⟩

private theorem rsuvBind_subst_envs {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (B : RSUVBind c₁) (env : Fin c₂ → Nat) :
    (B.subst σ).toNumEnv env = B.toNumEnv (fun i => evalTermPure env (σ i)) ∧
    (B.subst σ).toStrEnv env = B.toStrEnv (fun i => evalTermPure env (σ i)) :=
  ⟨funext fun z => by dsimp only [RSUVBind.toNumEnv, RSUVBind.subst]; unfold evalTermPure; rw [evalTerm_subst],
   funext fun Z => by dsimp only [RSUVBind.toStrEnv, RSUVBind.subst]; unfold evalTermPure; rw [evalTerm_subst]⟩

private theorem copyStrCodeTerm_spec {ctx : Nat} (B : RSUVBind ctx) (Z : Nat) (t : NumTerm) :
    let ct := rsuvCarrier B t
    let cz := B.strC Z
    let u := packSigma0bTerm ct
      (.conj (.le (rsuvSuccTerm (.var 0)) (bitLenTerm (halfTerm (cz.rename Fin.succ))))
        (.eq (bitTestTerm (cz.rename Fin.succ) (.var 0)) oneTerm))
    ∀ env : Fin ctx → Nat,
      1 ≤ evalTermPure env u ∧
      bitLen (evalTermPure env u / 2) = bitLen (evalTermPure env ct) ∧
      ((B.toStrEnv env Z).length = t.eval (B.toNumEnv env) (B.toStrEnv env) →
        decodeWordRSUV (evalTermPure env u) = B.toStrEnv env Z) := by
  intro ct cz u env
  have hs0 : IsSigma0b (.conj (.le (rsuvSuccTerm (.var 0)) (bitLenTerm (halfTerm (cz.rename Fin.succ))))
      (.eq (bitTestTerm (cz.rename Fin.succ) (.var 0)) oneTerm)) = true := rfl
  have hpk := evalTermPure_packSigma0bTerm env ct _ hs0
  refine ⟨by change 1 ≤ evalTermPure env (packSigma0bTerm ct _); rw [hpk]; exact encodeStrNat_pos _ _,
          by change bitLen (evalTermPure env (packSigma0bTerm ct _) / 2) = _; rw [hpk, bitLen_half_encodeStrNat],
          fun hlen => ?_⟩
  change decodeWordRSUV (evalTermPure env (packSigma0bTerm ct _)) = decodeWordRSUV (evalTermPure env cz)
  rw [hpk]; unfold decodeWordRSUV; rw [bitLen_half_encodeStrNat]
  have hcz_len : bitLen (evalTermPure env cz / 2) = bitLen (evalTermPure env ct) := by
    rw [bitLen_eval_rsuvCarrier]; exact (length_decodeWordRSUV _).symm.trans hlen
  rw [hcz_len]; refine tab_congr (bitLen (evalTermPure env ct)) _ _ fun j hj => ?_
  rw [testBit_encodeStrNat_lt _ hj]; dsimp only [evalSigma0b]
  have h1 : evalTermPure (consEnv j env) oneTerm = 1 := rfl
  have hh : evalTermPure (consEnv j env) (halfTerm (cz.rename Fin.succ)) = evalTermPure env cz / 2 := by
    change evalTermPure (consEnv j env) (cz.rename Fin.succ) / 2 = _
    rw [evalTermPure_rename_succ]
  have hv0 : evalTermPure (consEnv j env) (.var 0) = j := rfl
  rw [h1, evalTermPure_rsuvSuccTerm, evalTermPure_bitLenTerm, hh, hcz_len, hv0,
    decide_eq_true (Nat.succ_le_of_lt hj), Bool.true_and]
  have hiff := bitTestTerm_eq_one_iff_testBit (consEnv j env) (cz.rename Fin.succ) (.var 0)
  rw [evalTermPure_rename_succ, hv0] at hiff
  cases htb : (evalTermPure env cz).testBit j with
  | false => rw [htb] at hiff; exact decide_eq_false fun e => Bool.noConfusion (hiff.mp e)
  | true => rw [htb] at hiff; exact decide_eq_true (hiff.mpr rfl)

/-- **Forward Level-1 RSUV Proof Compiler (`v1_to_s12_rsuv`, `[propext, Quot.sound]`):**
Every two-sorted `V1SOProof Γ Δ` derivation compiles constructively to a single-sorted `S¹₂`
derivation `FullS12ProofAx S12RsuvAx (Γ.map (rsuvToSingle B)) (Δ.map (rsuvToSingle B))` for any
RSUV variable binding `B : RSUVBind ctx`. -/
theorem v1_to_s12_rsuv {Γ Δ : List SOForm} (π : V1SOProof Γ Δ) :
    ∀ {ctx : Nat} (B : RSUVBind ctx),
      FullS12ProofAx S12RsuvAx (Γ.map (rsuvToSingle B)) (Δ.map (rsuvToSingle B)) := by
  induction π with
  | ax h1 h2 => intro ctx B; exact .ax (List.mem_map_of_mem h1) (List.mem_map_of_mem h2)
  | weaken hΓ hΔ _ ih =>
      intro ctx B
      exact .weaken
        (fun g mg => let ⟨γ, mγ, e⟩ := List.mem_map.mp mg; e ▸ List.mem_map_of_mem (hΓ γ mγ))
        (fun d md => let ⟨δ, mδ, e⟩ := List.mem_map.mp md; e ▸ List.mem_map_of_mem (hΔ δ mδ))
        (ih B)
  | cut A _ _ ih1 ih2 => intro ctx B; exact .cut (rsuvToSingle B A) (ih1 B) (ih2 B)
  | ofCookNguyen q =>
      intro ctx B
      rw [List.map_map, List.map_map]
      exact cookNguyenV1_to_s12_rsuv q B
  | baseValid Γe Δe hvalid =>
      intro ctx B
      have hp_buss : FullS12ProofAx S12RsuvAx (Γe.map (·.toBuss B)) (Δe.map (·.toBuss B)) :=
        s12Rsuv_sigma0b_valid
          (fun g mg => let ⟨e, _, eq⟩ := List.mem_map.mp mg; eq ▸ e.isSigma0b_toBuss B)
          (fun d md => let ⟨e, _, eq⟩ := List.mem_map.mp md; eq ▸ e.isSigma0b_toBuss B)
          fun env hall => by
            obtain ⟨d, md, hs⟩ := hvalid (B.toNumEnv env) (B.toStrEnv env) fun e me => by
              have hm := hall (e.toBuss B) (List.mem_map_of_mem me)
              have hs_iff := (e.s12_iff_toBuss B).sat_iff (fun _ m => False.elim (List.not_mem_nil m)) env
                (fun _ m => False.elim (List.not_mem_nil m))
              exact (rsuvToSingle_sat_iff B env e.toSO).mp
                (hs_iff.mpr ((evalSigma0b_iff_sat env (e.isSigma0b_toBuss B)).mp hm))
            refine ⟨d.toBuss B, List.mem_map_of_mem md, (evalSigma0b_iff_sat env (d.isSigma0b_toBuss B)).mpr ?_⟩
            exact ((d.s12_iff_toBuss B).sat_iff (fun _ m => False.elim (List.not_mem_nil m)) env
              (fun _ m => False.elim (List.not_mem_nil m))).mp ((rsuvToSingle_sat_iff B env d.toSO).mpr hs)
      have hp1 : FullS12ProofAx S12RsuvAx (Γe.map (fun e => rsuvToSingle B e.toSO) ++ [])
          (Δe.map (·.toBuss B)) :=
        fullS12_mapL_iff (Γ₀ := []) (fun e => rsuvToSingle B e.toSO) (·.toBuss B) Γe
          (fun _ m => False.elim (List.not_mem_nil m)) (fun e _ => e.s12_iff_toBuss B)
          (by rw [List.append_nil]; exact hp_buss)
      rw [List.append_nil] at hp1
      have hp2 := fullS12_mapR_iff (Γ₀ := []) (Δ' := []) (·.toBuss B) (fun e => rsuvToSingle B e.toSO) Δe
        (fun _ m => False.elim (List.not_mem_nil m)) (fun e _ => (e.s12_iff_toBuss B).symm)
        (by rw [List.append_nil]; exact hp1)
      rw [List.append_nil] at hp2
      rw [List.map_map, List.map_map]; exact hp2
  | compR Y i t θ htY hθY _ =>
      intro ctx B; dsimp only [List.map, rsuvToSingle]
      let ct := rsuvCarrier B t; let φ_bit := rsuvToSingle0 (B.pushNum i ct) θ
      let u := packSigma0bTerm ct φ_bit
      let bodyY : BussForm (ctx + 1) :=
        .conj (.conj (.le oneTerm (.var 0))
            (.eq (bitLenTerm (halfTerm (.var 0))) (bitLenTerm (ct.rename Fin.succ))))
          (rsuvToSingle0 (B.pushStr Y) (.bAll i t (.iff (.mem (.var i) Y) θ)))
      have hbd : FullS12ProofAx S12RsuvAx [] [.le u (rsuvSmashTerm twoPV1Term (s1Term ct))] :=
        s12Rsuv_s0_1 (fun _ m => False.elim (List.not_mem_nil m)) rfl fun env _ => by
          have hpk := evalTermPure_packSigma0bTerm env ct φ_bit (isSigma0b_rsuvToSingle0 _ _)
          rw [evalSigma0b, decide_eq_true_eq, evalTermPure_rsuvSmashTerm]
          have hpos : 1 ≤ evalTermPure env u := by
            change 1 ≤ evalTermPure env (packSigma0bTerm ct φ_bit); rw [hpk]; exact encodeStrNat_pos _ _
          rw [← encodeWordRSUV_decodeWordRSUV hpos]
          exact encodeWordRSUV_le_smash_two_s1 (decodeWordRSUV (evalTermPure env u)) (evalTermPure env ct)
            (by rw [length_decodeWordRSUV]; change bitLen (evalTermPure env (packSigma0bTerm ct φ_bit) / 2) = _
                rw [hpk, bitLen_half_encodeStrNat])
      have hbody : FullS12ProofAx S12RsuvAx [] [bodyY.subst (substOne u)] := by
        have hs0 : IsSigma0b (bodyY.subst (substOne u)) = true := by
          rw [isSigma0b_subst]; dsimp only [bodyY, IsSigma0b]; rw [isSigma0b_rsuvToSingle0]; rfl
        refine s12Rsuv_s0_1 (fun _ m => False.elim (List.not_mem_nil m)) hs0 fun env _ => ?_
        apply (evalSigma0b_iff_sat env hs0).mpr; rw [sat_subst]
        have hcons : (fun k => evalTermPure env (substOne u k)) = consEnv (evalTermPure env u) env := by
          funext k; cases k using Fin.cases <;> rfl
        rw [hcons]
        have hpk := evalTermPure_packSigma0bTerm env ct φ_bit (isSigma0b_rsuvToSingle0 _ _)
        have hpos : 1 ≤ evalTermPure env u := by
          change 1 ≤ evalTermPure env (packSigma0bTerm ct φ_bit); rw [hpk]; exact encodeStrNat_pos _ _
        have hlen : bitLen (evalTermPure env u / 2) = bitLen (evalTermPure env ct) := by
          change bitLen (evalTermPure env (packSigma0bTerm ct φ_bit) / 2) = _; rw [hpk, bitLen_half_encodeStrNat]
        refine ⟨⟨hpos, ?_⟩, ?_⟩
        · have hh : evalTermPure (consEnv (evalTermPure env u) env) (halfTerm (.var 0)) =
              evalTermPure env u / 2 := rfl
          dsimp only [Sat]; rw [evalTermPure_bitLenTerm, hh, evalTermPure_bitLenTerm, evalTermPure_rename_succ]
          exact hlen
        · rw [rsuvToSingle0_sat_iff, (B.pushStr_envs env Y (evalTermPure env u)).1,
            (B.pushStr_envs env Y (evalTermPure env u)).2]
          dsimp only [satSigmaB0]; rw [List.all_eq_true, eval_updateStr_unused Y _ _ _ t htY,
            ← bitLen_eval_rsuvCarrier B env t]
          intro j hj; have hj_lt := List.mem_range.mp hj
          rw [satSigmaB0_iff, beq_iff_eq, satSigmaB0_updateStr_unused Y _ _ θ _ hθY]
          dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen]
          rw [updateEnv_same, updateEnv_same, lookup_decodeWordRSUV, hlen, decide_eq_true hj_lt, Bool.true_and]
          change (evalTermPure env (packSigma0bTerm ct φ_bit)).testBit j = _
          rw [hpk, testBit_encodeStrNat_lt _ hj_lt,
            Bool.eq_iff_iff, evalSigma0b_iff_sat _ (isSigma0b_rsuvToSingle0 _ _),
            rsuvToSingle0_sat_iff,
            (B.pushNum_envs env i j ct (Nat.le_of_lt hj_lt)).1,
            (B.pushNum_envs env i j ct (Nat.le_of_lt hj_lt)).2]
      exact .weaken (fun _ m => False.elim (List.not_mem_nil m))
        (fun d md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
          (fun m' => False.elim (List.not_mem_nil m')))
        (FullS12ProofAx.exBR u hbd hbody)
  | andL _ ih => intro ctx B; exact .conjL (ih B)
  | andR _ _ ih1 ih2 => intro ctx B; exact .conjR (ih1 B) (ih2 B)
  | orL _ _ ih1 ih2 => intro ctx B; exact .disjL (ih1 B) (ih2 B)
  | orR _ ih => intro ctx B; exact .disjR (ih B)
  | @bExL Γ' Δ' x y b φ hy _ ih =>
      intro ctx B; dsimp only [List.map, rsuvToSingle]
      let cb := rsuvCarrier B b; let Bx := B.pushNum x cb; let By := B.pushNum y cb
      let G_lt : BussForm (ctx + 1) := .le (rsuvSuccTerm (.var 0)) (bitLenTerm (cb.rename Fin.succ))
      let bd : BussForm (ctx + 1) := .le (.var 0) (bitLenTerm (cb.rename Fin.succ))
      let Γ₀ : List (BussForm (ctx + 1)) := [G_lt, bd]
      have hΓ₀ : ∀ g ∈ Γ₀, IsSigma0b g = true := fun g mg => by
        rcases List.mem_cons.mp mg with rfl | m1
        · rfl
        · rcases List.mem_cons.mp m1 with rfl | m2
          · rfl
          · exact False.elim (List.not_mem_nil m2)
      have hp := ih By; dsimp only [List.map] at hp
      have hlt_pf : FullS12ProofAx S12RsuvAx Γ₀ [rsuvToSingle By (.s0 (.lt (.var y) b))] :=
        s12Rsuv_s0_1 hΓ₀ (isSigma0b_rsuvToSingle0 _ _) fun ρ' hall => by
          let j := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
          have hr : ρ' = consEnv j env := by funext i; cases i using Fin.cases <;> rfl
          have hlt := hall G_lt List.mem_cons_self
          dsimp only [G_lt, evalSigma0b] at hlt
          rw [decide_eq_true_eq, hr, evalTermPure_rsuvSuccTerm,
            evalTermPure_bitLenTerm, evalTermPure_rename_succ] at hlt
          have hj_le := Nat.le_of_lt hlt
          apply (evalSigma0b_iff_sat ρ' (isSigma0b_rsuvToSingle0 _ _)).mpr
          rw [rsuvToSingle0_sat_iff, hr, (B.pushNum_envs env y j cb hj_le).1,
            (B.pushNum_envs env y j cb hj_le).2]
          dsimp only [satSigmaB0]; rw [decide_eq_true_eq, eval_update_fresh y j _ _ b hy.1]
          rw [bitLen_eval_rsuvCarrier] at hlt
          change updateEnv (B.toNumEnv env) y j y < b.eval (B.toNumEnv env) (B.toStrEnv env)
          rw [updateEnv_same]; exact hlt
      have henv_eq : ∀ ψ : SOForm, maxNumVarSO ψ < y →
          S12Iff Γ₀ (rsuvToSingle (B.rename Fin.succ) ψ) (rsuvToSingle By ψ) := fun ψ hψy =>
        s12Rsuv_env_congr ψ hΓ₀ (B.rename Fin.succ) By fun ρ' hall => by
          let j := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
          have hr : ρ' = consEnv j env := by funext i; cases i using Fin.cases <;> rfl
          have hcons_s : (fun i : Fin ctx => consEnv j env i.succ) = env := funext fun _ => rfl
          have hj_le : j ≤ bitLen (evalTermPure env cb) := by
            have hm := hall bd (List.mem_cons_of_mem _ List.mem_cons_self)
            dsimp only [bd, evalSigma0b] at hm
            rw [decide_eq_true_eq, hr, evalTermPure_bitLenTerm, evalTermPure_rename_succ] at hm; exact hm
          rw [hr, (rsuvBind_rename_envs Fin.succ B (consEnv j env)).1,
            (rsuvBind_rename_envs Fin.succ B (consEnv j env)).2, hcons_s,
            (B.pushNum_envs env y j cb hj_le).1, (B.pushNum_envs env y j cb hj_le).2]
          exact ⟨fun z hz => (updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_of_le_of_lt hz hψy))).symm, fun _ _ => rfl⟩
      have hφ_iff : S12Iff Γ₀ (rsuvToSingle Bx φ) (rsuvToSingle By (substNumSO x (.var y) φ)) :=
        S12Iff.trans
          (s12Rsuv_env_congr φ hΓ₀ Bx (setNumBind By x (rsuvCarrier By (.var y))) fun ρ' hall => by
            let j := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
            have hr : ρ' = consEnv j env := by funext i; cases i using Fin.cases <;> rfl
            have hj_le : j ≤ bitLen (evalTermPure env cb) := by
              have hm := hall bd (List.mem_cons_of_mem _ List.mem_cons_self)
              dsimp only [bd, evalSigma0b] at hm
              rw [decide_eq_true_eq, hr, evalTermPure_bitLenTerm, evalTermPure_rename_succ] at hm; exact hm
            rw [hr, (setNumBind_envs By x _ (consEnv j env)).1, (setNumBind_envs By x _ (consEnv j env)).2,
              bitLen_eval_rsuvCarrier, (B.pushNum_envs env x j cb hj_le).1, (B.pushNum_envs env x j cb hj_le).2,
              (B.pushNum_envs env y j cb hj_le).1, (B.pushNum_envs env y j cb hj_le).2]
            change (∀ z ≤ maxNumVarSO φ, updateEnv (B.toNumEnv env) x j z =
              updateEnv (updateEnv (B.toNumEnv env) y j) x (updateEnv (B.toNumEnv env) y j y) z) ∧ _
            rw [updateEnv_same]
            exact ⟨fun z hz => by
                rcases Decidable.em (z = x) with rfl | hzx
                · rw [updateEnv_same, updateEnv_same]
                · rw [updateEnv_ne _ _ hzx, updateEnv_ne _ _ hzx,
                    updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_of_le_of_lt hz hy.2.1))],
              fun _ _ => rfl⟩)
          (S12Iff.weaken (fun _ m => False.elim (List.not_mem_nil m))
            (s12Rsuv_substNumSO_iff (noCaptureSubstSO_var_of_gt hy.2.1) By).symm)
      have hp_sub : FullS12ProofAx S12RsuvAx (Γ'.map (rsuvToSingle By) ++ (rsuvToSingle Bx φ :: Γ₀))
          (Δ'.map (rsuvToSingle By)) :=
        fullS12_cut1L (rsuvToSingle By (substNumSO x (.var y) φ))
          (.weaken (fun g mg => (List.mem_cons.mp mg).elim
              (fun e => e ▸ List.mem_append_right _ List.mem_cons_self)
              (fun m => List.mem_append_right _ (List.mem_cons_of_mem _ m)))
            (fun _ m => m) hφ_iff.1)
          (fullS12_cut1L (rsuvToSingle By (.s0 (.lt (.var y) b)))
            (.weaken (fun _ mg => List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ mg)))
              (fun _ m => m) hlt_pf)
            (.weaken (fun g mg => by
                rcases List.mem_cons.mp mg with rfl | m1
                · exact List.mem_cons_self
                · rcases List.mem_cons.mp m1 with rfl | m2
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ m2)))
              (fun _ m => m) hp))
      have hp_L := fullS12_mapL_iff (Γ₀ := Γ₀)
        (fun γ => rsuvToSingle (B.rename Fin.succ) γ) (fun γ => rsuvToSingle By γ) Γ'
        (fun _ mg => List.mem_cons_of_mem _ mg) (fun γ mγ => henv_eq γ (hy.2.2.1 γ mγ)) hp_sub
      have hp_R := fullS12_mapR_iff (Γ₀ := Γ₀) (Δ' := [])
        (fun δ => rsuvToSingle By δ) (fun δ => rsuvToSingle (B.rename Fin.succ) δ) Δ'
        (fun _ mg => List.mem_append_right _ (List.mem_cons_of_mem _ mg))
        (fun δ mδ => (henv_eq δ (hy.2.2.2 δ mδ)).symm) (by rw [List.append_nil]; exact hp_L)
      rw [List.append_nil] at hp_R
      have hmap_Γ : (Γ'.map (rsuvToSingle B)).map (·.rename Fin.succ) =
          Γ'.map (rsuvToSingle (B.rename Fin.succ)) := by
        rw [List.map_map]; exact List.map_congr_left fun _ _ => rsuvToSingle_rename _ _ _
      have hmap_Δ : (Δ'.map (rsuvToSingle B)).map (·.rename Fin.succ) =
          Δ'.map (rsuvToSingle (B.rename Fin.succ)) := by
        rw [List.map_map]; exact List.map_congr_left fun _ _ => rsuvToSingle_rename _ _ _
      refine .exSharpL (.weaken (fun g mg => by
          rcases List.mem_cons.mp mg with rfl | m1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp m1 with rfl | m2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m2)) (fun _ m => m) (.conjL ?_))
      rw [hmap_Γ, hmap_Δ]
      exact .weaken (fun g mg => by
          rcases List.mem_append.mp mg with mL | mR
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mL))
          · rcases List.mem_cons.mp mR with rfl | m1
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_cons.mp m1 with rfl | m2
              · exact List.mem_cons_self
              · rcases List.mem_cons.mp m2 with rfl | m3
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                · exact False.elim (List.not_mem_nil m3)) (fun _ m => m) hp_R
  | @bExR Γ' Δ' x b s φ hcap _ _ ih1 ih2 =>
      intro ctx B; dsimp only [List.map, rsuvToSingle]
      let cb := rsuvCarrier B b; let cs := rsuvCarrier B s; let u := bitLenTerm cs
      have h1 := ih1 B; have h2 := ih2 B; dsimp only [List.map] at h1 h2
      let s0_lt := rsuvToSingle0 B (.lt s b)
      have hs0_lt : IsSigma0b s0_lt = true := isSigma0b_rsuvToSingle0 B _
      have hlt_bd : FullS12ProofAx S12RsuvAx [s0_lt] [.le u (bitLenTerm cb)] :=
        s12Rsuv_s0_1 (fun g mg => (List.mem_cons.mp mg).elim (· ▸ hs0_lt)
            (fun m => False.elim (List.not_mem_nil m))) rfl fun env hall => by
          have h := (rsuvToSingle0_sat_iff B env (.lt s b)).mp
            ((evalSigma0b_iff_sat env hs0_lt).mp (hall _ List.mem_cons_self))
          dsimp only [satSigmaB0] at h; rw [decide_eq_true_eq] at h
          rw [evalSigma0b, decide_eq_true_eq, evalTermPure_bitLenTerm, evalTermPure_bitLenTerm,
            bitLen_eval_rsuvCarrier, bitLen_eval_rsuvCarrier]
          exact Nat.le_of_lt h
      have hlt_G : FullS12ProofAx S12RsuvAx [s0_lt]
          [(BussForm.le (rsuvSuccTerm (.var 0)) (bitLenTerm (cb.rename Fin.succ))).subst (substOne u)] :=
        s12Rsuv_s0_1 (fun g mg => (List.mem_cons.mp mg).elim (· ▸ hs0_lt)
            (fun m => False.elim (List.not_mem_nil m))) rfl fun env hall => by
          have h := (rsuvToSingle0_sat_iff B env (.lt s b)).mp
            ((evalSigma0b_iff_sat env hs0_lt).mp (hall _ List.mem_cons_self))
          dsimp only [satSigmaB0] at h; rw [decide_eq_true_eq] at h
          apply (evalSigma0b_iff_sat env (by rw [isSigma0b_subst]; rfl)).mpr; rw [sat_subst]
          have hcons : (fun k => evalTermPure env (substOne u k)) = consEnv (evalTermPure env u) env := by
            funext k; cases k using Fin.cases <;> rfl
          dsimp only [Sat]; rw [hcons, evalTermPure_rsuvSuccTerm, evalTermPure_bitLenTerm, evalTermPure_bitLenTerm,
            evalTermPure_rename_succ, bitLen_eval_rsuvCarrier, bitLen_eval_rsuvCarrier]
          exact h
      have hsub_iff : S12Iff [s0_lt] (rsuvToSingle B (substNumSO x s φ))
          ((rsuvToSingle (B.pushNum x cb) φ).subst (substOne u)) := by
        rw [rsuvToSingle_subst]
        refine S12Iff.trans
          (S12Iff.weaken (fun _ m => False.elim (List.not_mem_nil m)) (s12Rsuv_substNumSO_iff hcap B))
          (s12Rsuv_env_congr φ (fun g mg => (List.mem_cons.mp mg).elim (· ▸ hs0_lt)
              (fun m => False.elim (List.not_mem_nil m)))
            (setNumBind B x cs) ((B.pushNum x cb).subst (substOne u)) fun env hall => ?_)
        have h := (rsuvToSingle0_sat_iff B env (.lt s b)).mp
          ((evalSigma0b_iff_sat env hs0_lt).mp (hall _ List.mem_cons_self))
        dsimp only [satSigmaB0] at h; rw [decide_eq_true_eq] at h
        have hle : evalTermPure env u ≤ bitLen (evalTermPure env cb) := by
          rw [evalTermPure_bitLenTerm, bitLen_eval_rsuvCarrier, bitLen_eval_rsuvCarrier]; exact Nat.le_of_lt h
        have hcons : (fun k => evalTermPure env (substOne u k)) = consEnv (evalTermPure env u) env := by
          funext k; cases k using Fin.cases <;> rfl
        rw [(rsuvBind_subst_envs (substOne u) (B.pushNum x cb) env).1,
          (rsuvBind_subst_envs (substOne u) (B.pushNum x cb) env).2, hcons,
          (B.pushNum_envs env x (evalTermPure env u) cb hle).1,
          (B.pushNum_envs env x (evalTermPure env u) cb hle).2,
          (setNumBind_envs B x cs env).1, (setNumBind_envs B x cs env).2, evalTermPure_bitLenTerm]
        exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      refine .cut s0_lt (.weaken (fun _ m => m) (fun d md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
          (fun m' => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m'))) h1) ?_
      refine .cut (rsuvToSingle B (substNumSO x s φ))
        (.weaken (fun _ m => List.mem_cons_of_mem _ m) (fun d md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
          (fun m' => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m'))) h2) ?_
      refine FullS12ProofAx.exSharpR u
        (.weaken (fun g mg => (List.mem_cons.mp mg).elim
            (fun e => e ▸ List.mem_cons_of_mem _ List.mem_cons_self)
            (fun m => False.elim (List.not_mem_nil m)))
          (fun d md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
            (fun m => False.elim (List.not_mem_nil m))) hlt_bd) ?_
      dsimp only [BussForm.subst]
      exact .conjR
        (.weaken (fun g mg => (List.mem_cons.mp mg).elim
            (fun e => e ▸ List.mem_cons_of_mem _ List.mem_cons_self)
            (fun m => False.elim (List.not_mem_nil m)))
          (fun d md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
            (fun m => False.elim (List.not_mem_nil m))) hlt_G)
        (.weaken (fun g mg => by
            rcases List.mem_cons.mp mg with rfl | m1
            · exact List.mem_cons_self
            · rcases List.mem_cons.mp m1 with rfl | m2
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · exact False.elim (List.not_mem_nil m2))
          (fun d md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
            (fun m => False.elim (List.not_mem_nil m))) hsub_iff.1)
  | @bAllL Γ' Δ' x b s φ hcap _ _ ih1 ih2 =>
      intro ctx B; dsimp only [List.map, rsuvToSingle]
      let cb := rsuvCarrier B b; let cs := rsuvCarrier B s; let u := bitLenTerm cs
      have h1 := ih1 B; have h2 := ih2 B; dsimp only [List.map] at h1 h2
      let s0_lt := rsuvToSingle0 B (.lt s b)
      have hs0_lt : IsSigma0b s0_lt = true := isSigma0b_rsuvToSingle0 B _
      have hlt_bd : FullS12ProofAx S12RsuvAx [s0_lt] [.le u (bitLenTerm cb)] :=
        s12Rsuv_s0_1 (fun g mg => (List.mem_cons.mp mg).elim (· ▸ hs0_lt)
            (fun m => False.elim (List.not_mem_nil m))) rfl fun env hall => by
          have h := (rsuvToSingle0_sat_iff B env (.lt s b)).mp
            ((evalSigma0b_iff_sat env hs0_lt).mp (hall _ List.mem_cons_self))
          dsimp only [satSigmaB0] at h; rw [decide_eq_true_eq] at h
          rw [evalSigma0b, decide_eq_true_eq, evalTermPure_bitLenTerm, evalTermPure_bitLenTerm,
            bitLen_eval_rsuvCarrier, bitLen_eval_rsuvCarrier]
          exact Nat.le_of_lt h
      have hlt_G : FullS12ProofAx S12RsuvAx [s0_lt]
          [(BussForm.le (rsuvSuccTerm (.var 0)) (bitLenTerm (cb.rename Fin.succ))).subst (substOne u)] :=
        s12Rsuv_s0_1 (fun g mg => (List.mem_cons.mp mg).elim (· ▸ hs0_lt)
            (fun m => False.elim (List.not_mem_nil m))) rfl fun env hall => by
          have h := (rsuvToSingle0_sat_iff B env (.lt s b)).mp
            ((evalSigma0b_iff_sat env hs0_lt).mp (hall _ List.mem_cons_self))
          dsimp only [satSigmaB0] at h; rw [decide_eq_true_eq] at h
          apply (evalSigma0b_iff_sat env (by rw [isSigma0b_subst]; rfl)).mpr; rw [sat_subst]
          have hcons : (fun k => evalTermPure env (substOne u k)) = consEnv (evalTermPure env u) env := by
            funext k; cases k using Fin.cases <;> rfl
          dsimp only [Sat]; rw [hcons, evalTermPure_rsuvSuccTerm, evalTermPure_bitLenTerm, evalTermPure_bitLenTerm,
            evalTermPure_rename_succ, bitLen_eval_rsuvCarrier, bitLen_eval_rsuvCarrier]
          exact h
      have hsub_iff : S12Iff [s0_lt] (rsuvToSingle B (substNumSO x s φ))
          ((rsuvToSingle (B.pushNum x cb) φ).subst (substOne u)) := by
        rw [rsuvToSingle_subst]
        refine S12Iff.trans
          (S12Iff.weaken (fun _ m => False.elim (List.not_mem_nil m)) (s12Rsuv_substNumSO_iff hcap B))
          (s12Rsuv_env_congr φ (fun g mg => (List.mem_cons.mp mg).elim (· ▸ hs0_lt)
              (fun m => False.elim (List.not_mem_nil m)))
            (setNumBind B x cs) ((B.pushNum x cb).subst (substOne u)) fun env hall => ?_)
        have h := (rsuvToSingle0_sat_iff B env (.lt s b)).mp
          ((evalSigma0b_iff_sat env hs0_lt).mp (hall _ List.mem_cons_self))
        dsimp only [satSigmaB0] at h; rw [decide_eq_true_eq] at h
        have hle : evalTermPure env u ≤ bitLen (evalTermPure env cb) := by
          rw [evalTermPure_bitLenTerm, bitLen_eval_rsuvCarrier, bitLen_eval_rsuvCarrier]; exact Nat.le_of_lt h
        have hcons : (fun k => evalTermPure env (substOne u k)) = consEnv (evalTermPure env u) env := by
          funext k; cases k using Fin.cases <;> rfl
        rw [(rsuvBind_subst_envs (substOne u) (B.pushNum x cb) env).1,
          (rsuvBind_subst_envs (substOne u) (B.pushNum x cb) env).2, hcons,
          (B.pushNum_envs env x (evalTermPure env u) cb hle).1,
          (B.pushNum_envs env x (evalTermPure env u) cb hle).2,
          (setNumBind_envs B x cs env).1, (setNumBind_envs B x cs env).2, evalTermPure_bitLenTerm]
        exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      refine .cut s0_lt (.weaken (fun _ m => List.mem_cons_of_mem _ m) (fun _ m => m) h1) ?_
      have hlt_bd_w : FullS12ProofAx S12RsuvAx (s0_lt :: Γ'.map (rsuvToSingle B))
          (.le u (bitLenTerm cb) :: Δ'.map (rsuvToSingle B)) :=
        .weaken (fun g mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
            (fun m => False.elim (List.not_mem_nil m)))
          (fun d md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
            (fun m => False.elim (List.not_mem_nil m))) hlt_bd
      refine .weaken (fun g mg => by
          rcases List.mem_cons.mp mg with rfl | m1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp m1 with rfl | m2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m2)) (fun _ m => m)
        (FullS12ProofAx.allSharpL u hlt_bd_w ?_)
      dsimp only [BussForm.subst]
      refine .implL
        (.weaken (fun g mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
            (fun m => False.elim (List.not_mem_nil m)))
          (fun d md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
            (fun m => False.elim (List.not_mem_nil m))) hlt_G) ?_
      exact fullS12_cut1L (rsuvToSingle B (substNumSO x s φ))
        (.weaken (fun g mg => by
            rcases List.mem_cons.mp mg with rfl | m1
            · exact List.mem_cons_self
            · rcases List.mem_cons.mp m1 with rfl | m2
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · exact False.elim (List.not_mem_nil m2)) (fun _ m => m) hsub_iff.2)
        (.weaken (fun g mg => by
            rcases List.mem_cons.mp mg with rfl | m1
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m1)))
          (fun _ m => m) h2)
  | @bAllR Γ' Δ' x y b φ hy _ ih =>
      intro ctx B; dsimp only [List.map, rsuvToSingle]
      let cb := rsuvCarrier B b; let Bx := B.pushNum x cb; let By := B.pushNum y cb
      let G_lt : BussForm (ctx + 1) := .le (rsuvSuccTerm (.var 0)) (bitLenTerm (cb.rename Fin.succ))
      let bd : BussForm (ctx + 1) := .le (.var 0) (bitLenTerm (cb.rename Fin.succ))
      let Γ₀ : List (BussForm (ctx + 1)) := [G_lt, bd]
      have hΓ₀ : ∀ g ∈ Γ₀, IsSigma0b g = true := fun g mg => by
        rcases List.mem_cons.mp mg with rfl | m1
        · rfl
        · rcases List.mem_cons.mp m1 with rfl | m2
          · rfl
          · exact False.elim (List.not_mem_nil m2)
      have hp := ih By; dsimp only [List.map] at hp
      have hlt_pf : FullS12ProofAx S12RsuvAx Γ₀ [rsuvToSingle By (.s0 (.lt (.var y) b))] :=
        s12Rsuv_s0_1 hΓ₀ (isSigma0b_rsuvToSingle0 _ _) fun ρ' hall => by
          let j := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
          have hr : ρ' = consEnv j env := by funext i; cases i using Fin.cases <;> rfl
          have hlt := hall G_lt List.mem_cons_self
          dsimp only [G_lt, evalSigma0b] at hlt
          rw [decide_eq_true_eq, hr, evalTermPure_rsuvSuccTerm,
            evalTermPure_bitLenTerm, evalTermPure_rename_succ] at hlt
          have hj_le := Nat.le_of_lt hlt
          apply (evalSigma0b_iff_sat ρ' (isSigma0b_rsuvToSingle0 _ _)).mpr
          rw [rsuvToSingle0_sat_iff, hr, (B.pushNum_envs env y j cb hj_le).1,
            (B.pushNum_envs env y j cb hj_le).2]
          dsimp only [satSigmaB0]; rw [decide_eq_true_eq, eval_update_fresh y j _ _ b hy.1]
          rw [bitLen_eval_rsuvCarrier] at hlt
          change updateEnv (B.toNumEnv env) y j y < b.eval (B.toNumEnv env) (B.toStrEnv env)
          rw [updateEnv_same]; exact hlt
      have henv_eq : ∀ ψ : SOForm, maxNumVarSO ψ < y →
          S12Iff Γ₀ (rsuvToSingle (B.rename Fin.succ) ψ) (rsuvToSingle By ψ) := fun ψ hψy =>
        s12Rsuv_env_congr ψ hΓ₀ (B.rename Fin.succ) By fun ρ' hall => by
          let j := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
          have hr : ρ' = consEnv j env := by funext i; cases i using Fin.cases <;> rfl
          have hcons_s : (fun i : Fin ctx => consEnv j env i.succ) = env := funext fun _ => rfl
          have hj_le : j ≤ bitLen (evalTermPure env cb) := by
            have hm := hall bd (List.mem_cons_of_mem _ List.mem_cons_self)
            dsimp only [bd, evalSigma0b] at hm
            rw [decide_eq_true_eq, hr, evalTermPure_bitLenTerm, evalTermPure_rename_succ] at hm; exact hm
          rw [hr, (rsuvBind_rename_envs Fin.succ B (consEnv j env)).1,
            (rsuvBind_rename_envs Fin.succ B (consEnv j env)).2, hcons_s,
            (B.pushNum_envs env y j cb hj_le).1, (B.pushNum_envs env y j cb hj_le).2]
          exact ⟨fun z hz => (updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_of_le_of_lt hz hψy))).symm, fun _ _ => rfl⟩
      have hφ_iff : S12Iff Γ₀ (rsuvToSingle By (substNumSO x (.var y) φ)) (rsuvToSingle Bx φ) :=
        S12Iff.trans
          (S12Iff.weaken (fun _ m => False.elim (List.not_mem_nil m))
            (s12Rsuv_substNumSO_iff (noCaptureSubstSO_var_of_gt hy.2.1) By))
          (s12Rsuv_env_congr φ hΓ₀ (setNumBind By x (rsuvCarrier By (.var y))) Bx fun ρ' hall => by
            let j := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
            have hr : ρ' = consEnv j env := by funext i; cases i using Fin.cases <;> rfl
            have hj_le : j ≤ bitLen (evalTermPure env cb) := by
              have hm := hall bd (List.mem_cons_of_mem _ List.mem_cons_self)
              dsimp only [bd, evalSigma0b] at hm
              rw [decide_eq_true_eq, hr, evalTermPure_bitLenTerm, evalTermPure_rename_succ] at hm; exact hm
            rw [hr, (setNumBind_envs By x _ (consEnv j env)).1, (setNumBind_envs By x _ (consEnv j env)).2,
              bitLen_eval_rsuvCarrier, (B.pushNum_envs env x j cb hj_le).1, (B.pushNum_envs env x j cb hj_le).2,
              (B.pushNum_envs env y j cb hj_le).1, (B.pushNum_envs env y j cb hj_le).2]
            change (∀ z ≤ maxNumVarSO φ, updateEnv (updateEnv (B.toNumEnv env) y j) x
              (updateEnv (B.toNumEnv env) y j y) z = updateEnv (B.toNumEnv env) x j z) ∧ _
            rw [updateEnv_same]
            exact ⟨fun z hz => by
                rcases Decidable.em (z = x) with rfl | hzx
                · rw [updateEnv_same, updateEnv_same]
                · rw [updateEnv_ne _ _ hzx, updateEnv_ne _ _ hzx,
                    updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_of_le_of_lt hz hy.2.1))],
              fun _ _ => rfl⟩)
      have hp_L := fullS12_mapL_iff (Γ₀ := Γ₀)
        (fun γ => rsuvToSingle (B.rename Fin.succ) γ) (fun γ => rsuvToSingle By γ) Γ'
        (fun _ m => m) (fun γ mγ => henv_eq γ (hy.2.2.1 γ mγ))
        (fullS12_cut1L (rsuvToSingle By (.s0 (.lt (.var y) b)))
          (.weaken (fun _ mg => List.mem_append_right _ mg) (fun _ m => m) hlt_pf)
          (.weaken (fun g mg => by
              rcases List.mem_cons.mp mg with rfl | m1
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_append_left _ m1)) (fun _ m => m) hp))
      have hp_cut : FullS12ProofAx S12RsuvAx (Γ'.map (rsuvToSingle (B.rename Fin.succ)) ++ Γ₀)
          (rsuvToSingle Bx φ :: Δ'.map (rsuvToSingle By)) :=
        .cut (rsuvToSingle By (substNumSO x (.var y) φ))
          (.weaken (fun _ m => m) (fun d md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
              (fun m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))) hp_L)
          (.weaken (fun g mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
              (fun m => List.mem_cons_of_mem _ (List.mem_append_right _ m)))
            (fun d md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
              (fun m => False.elim (List.not_mem_nil m))) hφ_iff.1)
      have hp_R := fullS12_mapR_iff (Γ₀ := Γ₀) (Δ' := [rsuvToSingle Bx φ])
        (fun δ => rsuvToSingle By δ) (fun δ => rsuvToSingle (B.rename Fin.succ) δ) Δ'
        (fun _ mg => List.mem_append_right _ mg)
        (fun δ mδ => (henv_eq δ (hy.2.2.2 δ mδ)).symm)
        (.weaken (fun _ m => m) (fun d md => by
            rcases List.mem_cons.mp md with rfl | m1
            · exact List.mem_append_right _ List.mem_cons_self
            · exact List.mem_append_left _ m1) hp_cut)
      have hmap_Γ : (Γ'.map (rsuvToSingle B)).map (·.rename Fin.succ) =
          Γ'.map (rsuvToSingle (B.rename Fin.succ)) := by
        rw [List.map_map]; exact List.map_congr_left fun _ _ => rsuvToSingle_rename _ _ _
      have hmap_Δ : (Δ'.map (rsuvToSingle B)).map (·.rename Fin.succ) =
          Δ'.map (rsuvToSingle (B.rename Fin.succ)) := by
        rw [List.map_map]; exact List.map_congr_left fun _ _ => rsuvToSingle_rename _ _ _
      refine .allSharpR (.implR ?_)
      rw [hmap_Γ, hmap_Δ]
      exact .weaken (fun g mg => by
          rcases List.mem_append.mp mg with mL | mR
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mL)
          · rcases List.mem_cons.mp mR with rfl | m1
            · exact List.mem_cons_self
            · rcases List.mem_cons.mp m1 with rfl | m2
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · exact False.elim (List.not_mem_nil m2))
        (fun d md => by
          rcases List.mem_append.mp md with mL | mR
          · exact List.mem_cons_of_mem _ mL
          · exact (List.mem_cons.mp mR).elim (· ▸ List.mem_cons_self)
              (fun m => False.elim (List.not_mem_nil m))) hp_R
  | @exStrL Γ' Δ' Y Z t φ hZ _ ih =>
      intro ctx B; dsimp only [List.map, rsuvToSingle]
      let ct := rsuvCarrier B t; let BY := B.pushStr Y; let BZ := B.pushStr Z
      let guardY : BussForm (ctx + 1) :=
        .conj (.le oneTerm (.var 0))
          (.eq (bitLenTerm (halfTerm (.var 0))) (bitLenTerm (ct.rename Fin.succ)))
      let bd : BussForm (ctx + 1) := .le (.var 0) ((rsuvSmashTerm twoPV1Term (s1Term ct)).rename Fin.succ)
      let Γ₀ : List (BussForm (ctx + 1)) := [guardY, bd]
      have hΓ₀ : ∀ g ∈ Γ₀, IsSigma0b g = true := fun g mg => by
        rcases List.mem_cons.mp mg with rfl | m1
        · rfl
        · rcases List.mem_cons.mp m1 with rfl | m2
          · rfl
          · exact False.elim (List.not_mem_nil m2)
      have hp := ih BZ; dsimp only [List.map] at hp
      have heq_pf : FullS12ProofAx S12RsuvAx Γ₀ [rsuvToSingle BZ (.s0 (.eq (.len Z) t))] :=
        s12Rsuv_s0_1 hΓ₀ (isSigma0b_rsuvToSingle0 _ _) fun ρ' hall => by
          let y := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
          have hr : ρ' = consEnv y env := by funext i; cases i using Fin.cases <;> rfl
          have hgy := hall guardY List.mem_cons_self
          dsimp only [guardY, evalSigma0b] at hgy; rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hgy
          have hlen := hgy.2; have hh : evalTermPure (consEnv y env) (halfTerm (.var 0)) = y / 2 := rfl
          rw [hr, evalTermPure_bitLenTerm, hh, evalTermPure_bitLenTerm, evalTermPure_rename_succ,
            bitLen_eval_rsuvCarrier] at hlen
          apply (evalSigma0b_iff_sat ρ' (isSigma0b_rsuvToSingle0 _ _)).mpr
          rw [rsuvToSingle0_sat_iff, hr, (B.pushStr_envs env Z y).1, (B.pushStr_envs env Z y).2]
          dsimp only [satSigmaB0]; rw [decide_eq_true_eq, eval_updateStr_unused Z _ _ _ t hZ.1]
          change (updateEnv (B.toStrEnv env) Z (decodeWordRSUV y) Z).length =
            t.eval (B.toNumEnv env) (B.toStrEnv env)
          rw [updateEnv_same, length_decodeWordRSUV]; exact hlen
      have henv_eq : ∀ ψ : SOForm, hasFreeStrSO Z ψ = false →
          S12Iff Γ₀ (rsuvToSingle (B.rename Fin.succ) ψ) (rsuvToSingle BZ ψ) := fun ψ hψZ =>
        s12Rsuv_env_congr ψ hΓ₀ (B.rename Fin.succ) BZ fun ρ' _ => by
          let y := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
          have hr : ρ' = consEnv y env := by funext i; cases i using Fin.cases <;> rfl
          have hcons_s : (fun i : Fin ctx => consEnv y env i.succ) = env := funext fun _ => rfl
          rw [hr, (rsuvBind_rename_envs Fin.succ B (consEnv y env)).1,
            (rsuvBind_rename_envs Fin.succ B (consEnv y env)).2, hcons_s,
            (B.pushStr_envs env Z y).1, (B.pushStr_envs env Z y).2]
          exact ⟨fun _ _ => rfl, fun W hW => by
            have hne : W ≠ Z := fun e => by subst e; rw [hψZ] at hW; exact Bool.noConfusion hW
            exact (updateEnv_ne _ _ hne).symm⟩
      have hφ_iff : S12Iff Γ₀ (rsuvToSingle BY φ) (rsuvToSingle BZ (renameFreeStrSO Y Z φ)) := by
        rw [rsuvToSingle_renameFreeStrSO hZ.2.1 BZ]
        refine s12Rsuv_env_congr φ hΓ₀ BY (setStrBind BZ Y (BZ.strC Z)) fun ρ' _ => ?_
        let y := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
        have hr : ρ' = consEnv y env := by funext i; cases i using Fin.cases <;> rfl
        rw [hr, (setStrBind_envs BZ Y (BZ.strC Z) (consEnv y env)).1,
          (setStrBind_envs BZ Y (BZ.strC Z) (consEnv y env)).2,
          (B.pushStr_envs env Y y).1, (B.pushStr_envs env Y y).2,
          (B.pushStr_envs env Z y).1, (B.pushStr_envs env Z y).2]
        have hcz : decodeWordRSUV (evalTermPure (consEnv y env) (BZ.strC Z)) = decodeWordRSUV y := by
          dsimp only [BZ, RSUVBind.pushStr]; simp only [↓reduceIte]; rfl
        rw [hcz]
        exact ⟨fun _ _ => rfl, fun W hW => by
          rcases Decidable.em (W = Y) with rfl | hWY
          · rw [updateEnv_same, updateEnv_same]
          · rw [updateEnv_ne _ _ hWY, updateEnv_ne _ _ hWY]
            rcases Decidable.em (W = Z) with rfl | hWZ
            · exact False.elim (Bool.noConfusion (hW.symm.trans (hZ.2.2.1 hWY)))
            · rw [updateEnv_ne _ _ hWZ]⟩
      have hp_sub : FullS12ProofAx S12RsuvAx (Γ'.map (rsuvToSingle BZ) ++ (rsuvToSingle BY φ :: Γ₀))
          (Δ'.map (rsuvToSingle BZ)) :=
        fullS12_cut1L (rsuvToSingle BZ (renameFreeStrSO Y Z φ))
          (.weaken (fun g mg => (List.mem_cons.mp mg).elim
              (fun e => e ▸ List.mem_append_right _ List.mem_cons_self)
              (fun m => List.mem_append_right _ (List.mem_cons_of_mem _ m)))
            (fun _ m => m) hφ_iff.1)
          (fullS12_cut1L (rsuvToSingle BZ (.s0 (.eq (.len Z) t)))
            (.weaken (fun _ mg => List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ mg)))
              (fun _ m => m) heq_pf)
            (.weaken (fun g mg => by
                rcases List.mem_cons.mp mg with rfl | m1
                · exact List.mem_cons_self
                · rcases List.mem_cons.mp m1 with rfl | m2
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ m2)))
              (fun _ m => m) hp))
      have hp_L := fullS12_mapL_iff (Γ₀ := Γ₀)
        (fun γ => rsuvToSingle (B.rename Fin.succ) γ) (fun γ => rsuvToSingle BZ γ) Γ'
        (fun _ mg => List.mem_cons_of_mem _ mg) (fun γ mγ => henv_eq γ (hZ.2.2.2.1 γ mγ)) hp_sub
      have hp_R := fullS12_mapR_iff (Γ₀ := Γ₀) (Δ' := [])
        (fun δ => rsuvToSingle BZ δ) (fun δ => rsuvToSingle (B.rename Fin.succ) δ) Δ'
        (fun _ mg => List.mem_append_right _ (List.mem_cons_of_mem _ mg))
        (fun δ mδ => (henv_eq δ (hZ.2.2.2.2 δ mδ)).symm) (by rw [List.append_nil]; exact hp_L)
      rw [List.append_nil] at hp_R
      have hmap_Γ : (Γ'.map (rsuvToSingle B)).map (·.rename Fin.succ) =
          Γ'.map (rsuvToSingle (B.rename Fin.succ)) := by
        rw [List.map_map]; exact List.map_congr_left fun _ _ => rsuvToSingle_rename _ _ _
      have hmap_Δ : (Δ'.map (rsuvToSingle B)).map (·.rename Fin.succ) =
          Δ'.map (rsuvToSingle (B.rename Fin.succ)) := by
        rw [List.map_map]; exact List.map_congr_left fun _ _ => rsuvToSingle_rename _ _ _
      refine .exBL (.weaken (fun g mg => by
          rcases List.mem_cons.mp mg with rfl | m1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp m1 with rfl | m2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m2)) (fun _ m => m) (.conjL ?_))
      rw [hmap_Γ, hmap_Δ]
      exact .weaken (fun g mg => by
          rcases List.mem_append.mp mg with mL | mR
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mL))
          · rcases List.mem_cons.mp mR with rfl | m1
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_cons.mp m1 with rfl | m2
              · exact List.mem_cons_self
              · rcases List.mem_cons.mp m2 with rfl | m3
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                · exact False.elim (List.not_mem_nil m3)) (fun _ m => m) hp_R
  | @exStrR Γ' Δ' Y Z t φ hZ _ _ ih1 ih2 =>
      intro ctx B; dsimp only [List.map, rsuvToSingle]
      let ct := rsuvCarrier B t; let cz := B.strC Z
      let u := packSigma0bTerm ct
        (.conj (.le (rsuvSuccTerm (.var 0)) (bitLenTerm (halfTerm (cz.rename Fin.succ))))
          (.eq (bitTestTerm (cz.rename Fin.succ) (.var 0)) oneTerm))
      have h1 := ih1 B; have h2 := ih2 B; dsimp only [List.map] at h1 h2
      let s0_eq := rsuvToSingle0 B (.eq (.len Z) t)
      have hs0_eq : IsSigma0b s0_eq = true := isSigma0b_rsuvToSingle0 B _
      have hbd : FullS12ProofAx S12RsuvAx [] [.le u (rsuvSmashTerm twoPV1Term (s1Term ct))] :=
        s12Rsuv_s0_1 (fun _ m => False.elim (List.not_mem_nil m)) rfl fun env _ => by
          obtain ⟨hpos, hlen, _⟩ := copyStrCodeTerm_spec B Z t env
          rw [evalSigma0b, decide_eq_true_eq, evalTermPure_rsuvSmashTerm, ← encodeWordRSUV_decodeWordRSUV hpos]
          exact encodeWordRSUV_le_smash_two_s1 _ _ (by rw [length_decodeWordRSUV]; exact hlen)
      have hG : FullS12ProofAx S12RsuvAx []
          [(BussForm.conj (.le oneTerm (.var 0))
              (.eq (bitLenTerm (halfTerm (.var 0))) (bitLenTerm (ct.rename Fin.succ)))).subst (substOne u)] := by
        have hs0_G : IsSigma0b ((BussForm.conj (.le oneTerm (.var 0))
            (.eq (bitLenTerm (halfTerm (.var 0))) (bitLenTerm (ct.rename Fin.succ)))).subst (substOne u)) = true := by
          rw [isSigma0b_subst]; rfl
        refine s12Rsuv_s0_1 (fun _ m => False.elim (List.not_mem_nil m)) hs0_G fun env _ => ?_
        obtain ⟨hpos, hlen, _⟩ := copyStrCodeTerm_spec B Z t env
        apply (evalSigma0b_iff_sat env hs0_G).mpr; rw [sat_subst]
        have hcons : (fun k => evalTermPure env (substOne u k)) = consEnv (evalTermPure env u) env := by
          funext k; cases k using Fin.cases <;> rfl
        rw [hcons]; refine ⟨hpos, ?_⟩
        have hh : evalTermPure (consEnv (evalTermPure env u) env) (halfTerm (.var 0)) =
            evalTermPure env u / 2 := rfl
        dsimp only [Sat]; rw [evalTermPure_bitLenTerm, hh, evalTermPure_bitLenTerm, evalTermPure_rename_succ]
        exact hlen
      have hsub_iff : S12Iff [s0_eq] (rsuvToSingle B (renameFreeStrSO Y Z φ))
          ((rsuvToSingle (B.pushStr Y) φ).subst (substOne u)) := by
        rw [rsuvToSingle_renameFreeStrSO hZ B, rsuvToSingle_subst]
        refine s12Rsuv_env_congr φ (fun g mg => (List.mem_cons.mp mg).elim (· ▸ hs0_eq)
            (fun m => False.elim (List.not_mem_nil m)))
          (setStrBind B Y cz) ((B.pushStr Y).subst (substOne u)) fun env hall => ?_
        have h := (rsuvToSingle0_sat_iff B env (.eq (.len Z) t)).mp
          ((evalSigma0b_iff_sat env hs0_eq).mp (hall _ List.mem_cons_self))
        dsimp only [satSigmaB0] at h; rw [decide_eq_true_eq] at h
        change (B.toStrEnv env Z).length = t.eval (B.toNumEnv env) (B.toStrEnv env) at h
        obtain ⟨_, _, hdec⟩ := copyStrCodeTerm_spec B Z t env
        have hcons : (fun k => evalTermPure env (substOne u k)) = consEnv (evalTermPure env u) env := by
          funext k; cases k using Fin.cases <;> rfl
        rw [(rsuvBind_subst_envs (substOne u) (B.pushStr Y) env).1,
          (rsuvBind_subst_envs (substOne u) (B.pushStr Y) env).2, hcons,
          (B.pushStr_envs env Y (evalTermPure env u)).1, (B.pushStr_envs env Y (evalTermPure env u)).2,
          (setStrBind_envs B Y cz env).1, (setStrBind_envs B Y cz env).2]
        exact ⟨fun _ _ => rfl, fun W _ => by
          rcases Decidable.em (W = Y) with rfl | hWY
          · rw [updateEnv_same, updateEnv_same, hdec h]; rfl
          · rw [updateEnv_ne _ _ hWY, updateEnv_ne _ _ hWY]⟩
      refine .cut s0_eq (.weaken (fun _ m => m) (fun d md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
          (fun m' => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m'))) h1) ?_
      refine .cut (rsuvToSingle B (renameFreeStrSO Y Z φ))
        (.weaken (fun _ m => List.mem_cons_of_mem _ m) (fun d md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
          (fun m' => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m'))) h2) ?_
      refine FullS12ProofAx.exBR u
        (.weaken (fun _ m => False.elim (List.not_mem_nil m))
          (fun d md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
            (fun m => False.elim (List.not_mem_nil m))) hbd) ?_
      dsimp only [BussForm.subst]
      exact .conjR
        (.weaken (fun _ m => False.elim (List.not_mem_nil m))
          (fun d md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
            (fun m => False.elim (List.not_mem_nil m))) hG)
        (.weaken (fun g mg => by
            rcases List.mem_cons.mp mg with rfl | m1
            · exact List.mem_cons_self
            · rcases List.mem_cons.mp m1 with rfl | m2
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · exact False.elim (List.not_mem_nil m2))
          (fun d md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
            (fun m => False.elim (List.not_mem_nil m))) hsub_iff.1)
  | @allStrL Γ' Δ' Y Z t φ hZ _ _ ih1 ih2 =>
      intro ctx B; dsimp only [List.map, rsuvToSingle]
      let ct := rsuvCarrier B t; let cz := B.strC Z
      let u := packSigma0bTerm ct
        (.conj (.le (rsuvSuccTerm (.var 0)) (bitLenTerm (halfTerm (cz.rename Fin.succ))))
          (.eq (bitTestTerm (cz.rename Fin.succ) (.var 0)) oneTerm))
      have h1 := ih1 B; have h2 := ih2 B; dsimp only [List.map] at h1 h2
      let s0_eq := rsuvToSingle0 B (.eq (.len Z) t)
      have hs0_eq : IsSigma0b s0_eq = true := isSigma0b_rsuvToSingle0 B _
      have hbd : FullS12ProofAx S12RsuvAx [] [.le u (rsuvSmashTerm twoPV1Term (s1Term ct))] :=
        s12Rsuv_s0_1 (fun _ m => False.elim (List.not_mem_nil m)) rfl fun env _ => by
          obtain ⟨hpos, hlen, _⟩ := copyStrCodeTerm_spec B Z t env
          rw [evalSigma0b, decide_eq_true_eq, evalTermPure_rsuvSmashTerm, ← encodeWordRSUV_decodeWordRSUV hpos]
          exact encodeWordRSUV_le_smash_two_s1 _ _ (by rw [length_decodeWordRSUV]; exact hlen)
      have hG : FullS12ProofAx S12RsuvAx []
          [(BussForm.conj (.le oneTerm (.var 0))
              (.eq (bitLenTerm (halfTerm (.var 0))) (bitLenTerm (ct.rename Fin.succ)))).subst (substOne u)] := by
        have hs0_G : IsSigma0b ((BussForm.conj (.le oneTerm (.var 0))
            (.eq (bitLenTerm (halfTerm (.var 0))) (bitLenTerm (ct.rename Fin.succ)))).subst (substOne u)) = true := by
          rw [isSigma0b_subst]; rfl
        refine s12Rsuv_s0_1 (fun _ m => False.elim (List.not_mem_nil m)) hs0_G fun env _ => ?_
        obtain ⟨hpos, hlen, _⟩ := copyStrCodeTerm_spec B Z t env
        apply (evalSigma0b_iff_sat env hs0_G).mpr; rw [sat_subst]
        have hcons : (fun k => evalTermPure env (substOne u k)) = consEnv (evalTermPure env u) env := by
          funext k; cases k using Fin.cases <;> rfl
        rw [hcons]; refine ⟨hpos, ?_⟩
        have hh : evalTermPure (consEnv (evalTermPure env u) env) (halfTerm (.var 0)) =
            evalTermPure env u / 2 := rfl
        dsimp only [Sat]; rw [evalTermPure_bitLenTerm, hh, evalTermPure_bitLenTerm, evalTermPure_rename_succ]
        exact hlen
      have hsub_iff : S12Iff [s0_eq] (rsuvToSingle B (renameFreeStrSO Y Z φ))
          ((rsuvToSingle (B.pushStr Y) φ).subst (substOne u)) := by
        rw [rsuvToSingle_renameFreeStrSO hZ B, rsuvToSingle_subst]
        refine s12Rsuv_env_congr φ (fun g mg => (List.mem_cons.mp mg).elim (· ▸ hs0_eq)
            (fun m => False.elim (List.not_mem_nil m)))
          (setStrBind B Y cz) ((B.pushStr Y).subst (substOne u)) fun env hall => ?_
        have h := (rsuvToSingle0_sat_iff B env (.eq (.len Z) t)).mp
          ((evalSigma0b_iff_sat env hs0_eq).mp (hall _ List.mem_cons_self))
        dsimp only [satSigmaB0] at h; rw [decide_eq_true_eq] at h
        change (B.toStrEnv env Z).length = t.eval (B.toNumEnv env) (B.toStrEnv env) at h
        obtain ⟨_, _, hdec⟩ := copyStrCodeTerm_spec B Z t env
        have hcons : (fun k => evalTermPure env (substOne u k)) = consEnv (evalTermPure env u) env := by
          funext k; cases k using Fin.cases <;> rfl
        rw [(rsuvBind_subst_envs (substOne u) (B.pushStr Y) env).1,
          (rsuvBind_subst_envs (substOne u) (B.pushStr Y) env).2, hcons,
          (B.pushStr_envs env Y (evalTermPure env u)).1, (B.pushStr_envs env Y (evalTermPure env u)).2,
          (setStrBind_envs B Y cz env).1, (setStrBind_envs B Y cz env).2]
        exact ⟨fun _ _ => rfl, fun W _ => by
          rcases Decidable.em (W = Y) with rfl | hWY
          · rw [updateEnv_same, updateEnv_same, hdec h]; rfl
          · rw [updateEnv_ne _ _ hWY, updateEnv_ne _ _ hWY]⟩
      refine .cut s0_eq (.weaken (fun _ m => List.mem_cons_of_mem _ m) (fun _ m => m) h1) ?_
      have hbd_w : FullS12ProofAx S12RsuvAx (s0_eq :: Γ'.map (rsuvToSingle B))
          (.le u (rsuvSmashTerm twoPV1Term (s1Term ct)) :: Δ'.map (rsuvToSingle B)) :=
        .weaken (fun _ m => False.elim (List.not_mem_nil m))
          (fun d md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
            (fun m => False.elim (List.not_mem_nil m))) hbd
      refine .weaken (fun g mg => by
          rcases List.mem_cons.mp mg with rfl | m1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp m1 with rfl | m2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m2)) (fun _ m => m)
        (FullS12ProofAx.allBL u hbd_w ?_)
      dsimp only [BussForm.subst]
      refine .implL
        (.weaken (fun _ m => False.elim (List.not_mem_nil m))
          (fun d md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
            (fun m => False.elim (List.not_mem_nil m))) hG) ?_
      exact fullS12_cut1L (rsuvToSingle B (renameFreeStrSO Y Z φ))
        (.weaken (fun g mg => by
            rcases List.mem_cons.mp mg with rfl | m1
            · exact List.mem_cons_self
            · rcases List.mem_cons.mp m1 with rfl | m2
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · exact False.elim (List.not_mem_nil m2)) (fun _ m => m) hsub_iff.2)
        (.weaken (fun g mg => by
            rcases List.mem_cons.mp mg with rfl | m1
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m1)))
          (fun _ m => m) h2)
  | @allStrR Γ' Δ' Y Z t φ hZ _ ih =>
      intro ctx B; dsimp only [List.map, rsuvToSingle]
      let ct := rsuvCarrier B t; let BY := B.pushStr Y; let BZ := B.pushStr Z
      let guardY : BussForm (ctx + 1) :=
        .conj (.le oneTerm (.var 0))
          (.eq (bitLenTerm (halfTerm (.var 0))) (bitLenTerm (ct.rename Fin.succ)))
      let bd : BussForm (ctx + 1) := .le (.var 0) ((rsuvSmashTerm twoPV1Term (s1Term ct)).rename Fin.succ)
      let Γ₀ : List (BussForm (ctx + 1)) := [guardY, bd]
      have hΓ₀ : ∀ g ∈ Γ₀, IsSigma0b g = true := fun g mg => by
        rcases List.mem_cons.mp mg with rfl | m1
        · rfl
        · rcases List.mem_cons.mp m1 with rfl | m2
          · rfl
          · exact False.elim (List.not_mem_nil m2)
      have hp := ih BZ; dsimp only [List.map] at hp
      have heq_pf : FullS12ProofAx S12RsuvAx Γ₀ [rsuvToSingle BZ (.s0 (.eq (.len Z) t))] :=
        s12Rsuv_s0_1 hΓ₀ (isSigma0b_rsuvToSingle0 _ _) fun ρ' hall => by
          let y := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
          have hr : ρ' = consEnv y env := by funext i; cases i using Fin.cases <;> rfl
          have hgy := hall guardY List.mem_cons_self
          dsimp only [guardY, evalSigma0b] at hgy; rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hgy
          have hlen := hgy.2; have hh : evalTermPure (consEnv y env) (halfTerm (.var 0)) = y / 2 := rfl
          rw [hr, evalTermPure_bitLenTerm, hh, evalTermPure_bitLenTerm, evalTermPure_rename_succ,
            bitLen_eval_rsuvCarrier] at hlen
          apply (evalSigma0b_iff_sat ρ' (isSigma0b_rsuvToSingle0 _ _)).mpr
          rw [rsuvToSingle0_sat_iff, hr, (B.pushStr_envs env Z y).1, (B.pushStr_envs env Z y).2]
          dsimp only [satSigmaB0]; rw [decide_eq_true_eq, eval_updateStr_unused Z _ _ _ t hZ.1]
          change (updateEnv (B.toStrEnv env) Z (decodeWordRSUV y) Z).length =
            t.eval (B.toNumEnv env) (B.toStrEnv env)
          rw [updateEnv_same, length_decodeWordRSUV]; exact hlen
      have henv_eq : ∀ ψ : SOForm, hasFreeStrSO Z ψ = false →
          S12Iff Γ₀ (rsuvToSingle (B.rename Fin.succ) ψ) (rsuvToSingle BZ ψ) := fun ψ hψZ =>
        s12Rsuv_env_congr ψ hΓ₀ (B.rename Fin.succ) BZ fun ρ' _ => by
          let y := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
          have hr : ρ' = consEnv y env := by funext i; cases i using Fin.cases <;> rfl
          have hcons_s : (fun i : Fin ctx => consEnv y env i.succ) = env := funext fun _ => rfl
          rw [hr, (rsuvBind_rename_envs Fin.succ B (consEnv y env)).1,
            (rsuvBind_rename_envs Fin.succ B (consEnv y env)).2, hcons_s,
            (B.pushStr_envs env Z y).1, (B.pushStr_envs env Z y).2]
          exact ⟨fun _ _ => rfl, fun W hW => by
            have hne : W ≠ Z := fun e => by subst e; rw [hψZ] at hW; exact Bool.noConfusion hW
            exact (updateEnv_ne _ _ hne).symm⟩
      have hφ_iff : S12Iff Γ₀ (rsuvToSingle BZ (renameFreeStrSO Y Z φ)) (rsuvToSingle BY φ) := by
        rw [rsuvToSingle_renameFreeStrSO hZ.2.1 BZ]
        refine s12Rsuv_env_congr φ hΓ₀ (setStrBind BZ Y (BZ.strC Z)) BY fun ρ' _ => ?_
        let y := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
        have hr : ρ' = consEnv y env := by funext i; cases i using Fin.cases <;> rfl
        rw [hr, (setStrBind_envs BZ Y (BZ.strC Z) (consEnv y env)).1,
          (setStrBind_envs BZ Y (BZ.strC Z) (consEnv y env)).2,
          (B.pushStr_envs env Y y).1, (B.pushStr_envs env Y y).2,
          (B.pushStr_envs env Z y).1, (B.pushStr_envs env Z y).2]
        have hcz : decodeWordRSUV (evalTermPure (consEnv y env) (BZ.strC Z)) = decodeWordRSUV y := by
          dsimp only [BZ, RSUVBind.pushStr]; simp only [↓reduceIte]; rfl
        rw [hcz]
        exact ⟨fun _ _ => rfl, fun W hW => by
          rcases Decidable.em (W = Y) with rfl | hWY
          · rw [updateEnv_same, updateEnv_same]
          · rw [updateEnv_ne _ _ hWY, updateEnv_ne _ _ hWY]
            rcases Decidable.em (W = Z) with rfl | hWZ
            · exact False.elim (Bool.noConfusion (hW.symm.trans (hZ.2.2.1 hWY)))
            · rw [updateEnv_ne _ _ hWZ]⟩
      have hp_L := fullS12_mapL_iff (Γ₀ := Γ₀)
        (fun γ => rsuvToSingle (B.rename Fin.succ) γ) (fun γ => rsuvToSingle BZ γ) Γ'
        (fun _ m => m) (fun γ mγ => henv_eq γ (hZ.2.2.2.1 γ mγ))
        (fullS12_cut1L (rsuvToSingle BZ (.s0 (.eq (.len Z) t)))
          (.weaken (fun _ mg => List.mem_append_right _ mg) (fun _ m => m) heq_pf)
          (.weaken (fun g mg => by
              rcases List.mem_cons.mp mg with rfl | m1
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_append_left _ m1)) (fun _ m => m) hp))
      have hp_cut : FullS12ProofAx S12RsuvAx (Γ'.map (rsuvToSingle (B.rename Fin.succ)) ++ Γ₀)
          (rsuvToSingle BY φ :: Δ'.map (rsuvToSingle BZ)) :=
        .cut (rsuvToSingle BZ (renameFreeStrSO Y Z φ))
          (.weaken (fun _ m => m) (fun d md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
              (fun m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))) hp_L)
          (.weaken (fun g mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
              (fun m => List.mem_cons_of_mem _ (List.mem_append_right _ m)))
            (fun d md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
              (fun m => False.elim (List.not_mem_nil m))) hφ_iff.1)
      have hp_R := fullS12_mapR_iff (Γ₀ := Γ₀) (Δ' := [rsuvToSingle BY φ])
        (fun δ => rsuvToSingle BZ δ) (fun δ => rsuvToSingle (B.rename Fin.succ) δ) Δ'
        (fun _ mg => List.mem_append_right _ mg)
        (fun δ mδ => (henv_eq δ (hZ.2.2.2.2 δ mδ)).symm)
        (.weaken (fun _ m => m) (fun d md => by
            rcases List.mem_cons.mp md with rfl | m1
            · exact List.mem_append_right _ List.mem_cons_self
            · exact List.mem_append_left _ m1) hp_cut)
      have hmap_Γ : (Γ'.map (rsuvToSingle B)).map (·.rename Fin.succ) =
          Γ'.map (rsuvToSingle (B.rename Fin.succ)) := by
        rw [List.map_map]; exact List.map_congr_left fun _ _ => rsuvToSingle_rename _ _ _
      have hmap_Δ : (Δ'.map (rsuvToSingle B)).map (·.rename Fin.succ) =
          Δ'.map (rsuvToSingle (B.rename Fin.succ)) := by
        rw [List.map_map]; exact List.map_congr_left fun _ _ => rsuvToSingle_rename _ _ _
      refine .allBR (.implR ?_)
      rw [hmap_Γ, hmap_Δ]
      exact .weaken (fun g mg => by
          rcases List.mem_append.mp mg with mL | mR
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mL)
          · rcases List.mem_cons.mp mR with rfl | m1
            · exact List.mem_cons_self
            · rcases List.mem_cons.mp m1 with rfl | m2
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · exact False.elim (List.not_mem_nil m2))
        (fun d md => by
          rcases List.mem_append.mp md with mL | mR
          · exact List.mem_cons_of_mem _ mL
          · exact (List.mem_cons.mp mR).elim (· ▸ List.mem_cons_self)
              (fun m => False.elim (List.not_mem_nil m))) hp_R
  | @indSigma11b Γ' Δ' x y t φ hφ hcap hy _ _ ih0 ihs =>
      intro ctx B; dsimp only [List.map]
      have hc0 : noCaptureSubstSO x .zero φ = true := noCaptureSubstSO_zero x φ
      have hcy : noCaptureSubstSO x (.var y) φ = true := noCaptureSubstSO_var_of_gt hy.1
      have hcy1 : noCaptureSubstSO x (.add (.var y) .one) φ = true := noCaptureSubstSO_add1_of_gt hy.1
      have hct : noCaptureSubstSO x t φ = true := hcap
      let ct := rsuvCarrier B t
      let cs := s1Term ct
      let B_ind : RSUVBind (ctx + 1) :=
        setNumBind (B.rename Fin.succ) x (shlCarrierTerm (cs.rename Fin.succ) (.var 0))
      let Ψ_buss : BussForm (ctx + 1) :=
        .impl (.le (.var 0) (bitLenTerm (ct.rename Fin.succ))) (rsuvToSingle B_ind φ)
      have hΨ_s1 : IsSigma1b Ψ_buss = true := by
        dsimp only [Ψ_buss, IsSigma1b, IsSigma0b]; rw [Bool.true_and]
        exact isSigma1b_rsuvToSingle B_ind φ hφ
      have hmap_Γ : (Γ'.map (rsuvToSingle B)).map (·.rename Fin.succ) =
          Γ'.map (rsuvToSingle (B.rename Fin.succ)) := by
        rw [List.map_map]; exact List.map_congr_left fun _ _ => rsuvToSingle_rename _ _ _
      have hmap_Δ : (Δ'.map (rsuvToSingle B)).map (·.rename Fin.succ) =
          Δ'.map (rsuvToSingle (B.rename Fin.succ)) := by
        rw [List.map_map]; exact List.map_congr_left fun _ _ => rsuvToSingle_rename _ _ _
      have hbase_pf : FullS12ProofAx S12RsuvAx (Γ'.map (rsuvToSingle B))
          (Ψ_buss.subst (substOne zeroTerm) :: Δ'.map (rsuvToSingle B)) := by
        dsimp only [Ψ_buss, BussForm.subst]; rw [rsuvToSingle_subst]
        refine .implR (.weaken (fun _ m => List.mem_cons_of_mem _ m) (fun _ m => m) ?_)
        have h0 := ih0 B; dsimp only [List.map] at h0
        have hiff0 : S12Iff [] (rsuvToSingle B (substNumSO x .zero φ))
            (rsuvToSingle (B_ind.subst (substOne zeroTerm)) φ) :=
          S12Iff.trans (s12Rsuv_substNumSO_iff hc0 B)
            (s12Rsuv_env_congr φ (fun _ m => False.elim (List.not_mem_nil m)) _ _ fun env _ => by
              have hcons : (fun k => evalTermPure env (substOne zeroTerm k)) = consEnv 0 env := by
                funext k; cases k using Fin.cases <;> rfl
              have hcons_s : (fun i : Fin ctx => consEnv 0 env i.succ) = env := funext fun _ => rfl
              rw [(setNumBind_envs B x _ env).1, (setNumBind_envs B x _ env).2,
                (rsuvBind_subst_envs (substOne zeroTerm) B_ind env).1,
                (rsuvBind_subst_envs (substOne zeroTerm) B_ind env).2, hcons,
                (setNumBind_envs (B.rename Fin.succ) x _ (consEnv 0 env)).1,
                (setNumBind_envs (B.rename Fin.succ) x _ (consEnv 0 env)).2,
                (rsuvBind_rename_envs Fin.succ B (consEnv 0 env)).1,
                (rsuvBind_rename_envs Fin.succ B (consEnv 0 env)).2, hcons_s,
                bitLen_evalTermPure_shlCarrierTerm, bitLen_eval_rsuvCarrier]
              have hv0 : evalTermPure (consEnv 0 env) (.var 0) = 0 := rfl
              rw [hv0, Nat.zero_min]; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
        exact .cut (rsuvToSingle B (substNumSO x .zero φ))
          (.weaken (fun _ m => m) (fun d md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
              (fun m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))) h0)
          (.weaken (fun g mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
              (fun m => False.elim (List.not_mem_nil m)))
            (fun d md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
              (fun m => False.elim (List.not_mem_nil m))) hiff0.1)
      have hstep_pf : FullS12ProofAx S12RsuvAx
          (Ψ_buss :: (Γ'.map (rsuvToSingle B)).map (·.rename Fin.succ))
          (Ψ_buss.subst (substZeroInPlace (rsuvSuccTerm (.var 0))) ::
            (Δ'.map (rsuvToSingle B)).map (·.rename Fin.succ)) := by
        dsimp only [Ψ_buss, BussForm.subst]
        have hbd_sub : (PV1Term.rename Fin.succ ct).subst (substZeroInPlace (rsuvSuccTerm (.var 0))) =
            ct.rename Fin.succ := by
          rw [pv1Term_subst_rename]; exact pv1Term_subst_of_rename Fin.succ ct
        rw [bitLenTerm_subst, hbd_sub, PV1Term.subst, rsuvToSingle_subst]
        have hzv0 : substZeroInPlace (rsuvSuccTerm (.var (b := false) (0 : Fin (ctx + 1)))) 0 =
            rsuvSuccTerm (.var 0) := rfl
        rw [hzv0]
        let G_succ : BussForm (ctx + 1) := .le (rsuvSuccTerm (.var 0)) (bitLenTerm (ct.rename Fin.succ))
        refine .implR (.weaken (fun g mg => by
            rcases List.mem_cons.mp mg with rfl | m1
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_cons.mp m1 with rfl | m2
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m2)) (fun _ m => m) ?_)
        have hle_m : FullS12ProofAx S12RsuvAx [G_succ] [.le (.var 0) (bitLenTerm (ct.rename Fin.succ))] :=
          s12Rsuv_s0_1 (fun g mg => (List.mem_cons.mp mg).elim (· ▸ rfl)
              (fun m => False.elim (List.not_mem_nil m))) rfl fun ρ' hall => by
            have h := hall G_succ List.mem_cons_self
            dsimp only [G_succ, evalSigma0b] at h; rw [decide_eq_true_eq, evalTermPure_rsuvSuccTerm] at h
            rw [evalSigma0b, decide_eq_true_eq]; exact Nat.le_of_lt h
        refine .implL
          (.weaken (fun g mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
              (fun m => False.elim (List.not_mem_nil m)))
            (fun d md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
              (fun m => False.elim (List.not_mem_nil m))) hle_m) ?_
        -- Now we have `rsuvToSingle B_ind φ :: G_succ :: Γ_ren ⊢ rsuvToSingle (B_ind.subst ...) φ :: Δ_ren`
        let B_step : RSUVBind (ctx + 1) :=
          setNumBind (B.rename Fin.succ) y (shlCarrierTerm (cs.rename Fin.succ) (.var 0))
        have hs_inst := ihs B_step; dsimp only [List.map] at hs_inst
        have hΓ₀_s : ∀ g ∈ [G_succ], IsSigma0b g = true := fun g mg =>
          (List.mem_cons.mp mg).elim (· ▸ rfl) (fun m => False.elim (List.not_mem_nil m))
        have henv_y : ∀ ψ : SOForm, maxNumVarSO ψ < y →
            S12Iff [G_succ] (rsuvToSingle (B.rename Fin.succ) ψ) (rsuvToSingle B_step ψ) := fun ψ hψy =>
          s12Rsuv_env_congr ψ hΓ₀_s (B.rename Fin.succ) B_step fun ρ' _ => by
            rw [(setNumBind_envs (B.rename Fin.succ) y _ ρ').1, (setNumBind_envs (B.rename Fin.succ) y _ ρ').2]
            exact ⟨fun z hz => (updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_of_le_of_lt hz hψy))).symm, fun _ _ => rfl⟩
        have hφ_in : S12Iff [G_succ] (rsuvToSingle B_ind φ) (rsuvToSingle B_step (substNumSO x (.var y) φ)) :=
          S12Iff.trans
            (s12Rsuv_env_congr φ hΓ₀_s B_ind (setNumBind B_step x (rsuvCarrier B_step (.var y))) fun ρ' hall => by
              let m := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
              have hr : ρ' = consEnv m env := by funext i; cases i using Fin.cases <;> rfl
              have hm_lt : m < bitLen (evalTermPure env ct) := by
                have h := hall G_succ List.mem_cons_self
                dsimp only [G_succ, evalSigma0b] at h
                rw [decide_eq_true_eq, hr, evalTermPure_rsuvSuccTerm,
                  evalTermPure_bitLenTerm, evalTermPure_rename_succ] at h; exact h
              rw [(setNumBind_envs B_step x _ ρ').1, (setNumBind_envs B_step x _ ρ').2,
                (setNumBind_envs (B.rename Fin.succ) x _ ρ').1, (setNumBind_envs (B.rename Fin.succ) x _ ρ').2,
                (setNumBind_envs (B.rename Fin.succ) y _ ρ').1, (setNumBind_envs (B.rename Fin.succ) y _ ρ').2,
                bitLen_eval_rsuvCarrier]
              dsimp only [NumTerm.eval, NumTerm.evalLen]
              rw [(setNumBind_envs (B.rename Fin.succ) y _ ρ').1, updateEnv_same]
              exact ⟨fun z hz => by
                  rcases Decidable.em (z = x) with rfl | hzx
                  · rw [updateEnv_same, updateEnv_same]
                  · rw [updateEnv_ne _ _ hzx, updateEnv_ne _ _ hzx,
                      updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_of_le_of_lt hz hy.1))],
                fun _ _ => rfl⟩)
            (let e := (s12Rsuv_substNumSO_iff hcy B_step).symm
             ⟨.weaken (fun g mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
                (fun m => False.elim (List.not_mem_nil m))) (fun _ m => m) e.1,
              .weaken (fun g mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
                (fun m => False.elim (List.not_mem_nil m))) (fun _ m => m) e.2⟩)
        have hφ_out : S12Iff [G_succ] (rsuvToSingle B_step (substNumSO x (.add (.var y) .one) φ))
            (rsuvToSingle (B_ind.subst (substZeroInPlace (rsuvSuccTerm (.var 0)))) φ) :=
          S12Iff.trans
            (let e := s12Rsuv_substNumSO_iff hcy1 B_step
             ⟨.weaken (fun g mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
                (fun m => False.elim (List.not_mem_nil m))) (fun _ m => m) e.1,
              .weaken (fun g mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
                (fun m => False.elim (List.not_mem_nil m))) (fun _ m => m) e.2⟩)
            (s12Rsuv_env_congr φ hΓ₀_s (setNumBind B_step x (rsuvCarrier B_step (.add (.var y) .one)))
              (B_ind.subst (substZeroInPlace (rsuvSuccTerm (.var 0)))) fun ρ' hall => by
              let m := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
              have hr : ρ' = consEnv m env := by funext i; cases i using Fin.cases <;> rfl
              have hcons_s : (fun i : Fin ctx => consEnv m env i.succ) = env := funext fun _ => rfl
              have hcons_s1 : (fun i : Fin ctx => consEnv (m + 1) env i.succ) = env := funext fun _ => rfl
              have hm_lt : m < bitLen (evalTermPure env ct) := by
                have h := hall G_succ List.mem_cons_self
                dsimp only [G_succ, evalSigma0b] at h
                rw [decide_eq_true_eq, hr, evalTermPure_rsuvSuccTerm,
                  evalTermPure_bitLenTerm, evalTermPure_rename_succ] at h; exact h
              have hsub_env : (fun k => evalTermPure ρ' (substZeroInPlace (rsuvSuccTerm (.var 0)) k)) =
                  consEnv (m + 1) env := by
                funext k; cases k using Fin.cases with
                | zero => change evalTermPure ρ' (rsuvSuccTerm (.var 0)) = _; rw [evalTermPure_rsuvSuccTerm, hr]; rfl
                | succ j => rw [hr]; rfl
              have hcs_len : bitLen (evalTermPure env cs) = bitLen (evalTermPure env ct) + 1 := bitLen_s1 _
              rw [(setNumBind_envs B_step x _ ρ').1, (setNumBind_envs B_step x _ ρ').2,
                (rsuvBind_subst_envs _ B_ind ρ').1, (rsuvBind_subst_envs _ B_ind ρ').2, hsub_env,
                (setNumBind_envs (B.rename Fin.succ) x _ (consEnv (m + 1) env)).1,
                (setNumBind_envs (B.rename Fin.succ) x _ (consEnv (m + 1) env)).2,
                (setNumBind_envs (B.rename Fin.succ) y _ ρ').1, (setNumBind_envs (B.rename Fin.succ) y _ ρ').2,
                (rsuvBind_rename_envs Fin.succ B (consEnv (m + 1) env)).1,
                (rsuvBind_rename_envs Fin.succ B (consEnv (m + 1) env)).2, hcons_s1,
                hr, (rsuvBind_rename_envs Fin.succ B (consEnv m env)).1,
                (rsuvBind_rename_envs Fin.succ B (consEnv m env)).2, hcons_s]
              have hlhs_val :
                  bitLen (evalTermPure (consEnv m env) (rsuvCarrier B_step (.add (.var y) .one))) = m + 1 := by
                rw [bitLen_eval_rsuvCarrier]; dsimp only [NumTerm.eval, NumTerm.evalLen]
                rw [(setNumBind_envs (B.rename Fin.succ) y _ (consEnv m env)).1, updateEnv_same,
                  bitLen_evalTermPure_shlCarrierTerm, evalTermPure_rename_succ, hcs_len]
                change min m (bitLen (evalTermPure env ct) + 1) + 1 = m + 1
                rw [Nat.min_eq_left (by omega)]
              have hrhs_val : bitLen (evalTermPure (consEnv (m + 1) env)
                  (shlCarrierTerm (cs.rename Fin.succ) (.var 0))) = m + 1 := by
                rw [bitLen_evalTermPure_shlCarrierTerm, evalTermPure_rename_succ, hcs_len]
                change min (m + 1) (bitLen (evalTermPure env ct) + 1) = m + 1
                rw [Nat.min_eq_left (by omega)]
              rw [hlhs_val, hrhs_val]
              exact ⟨fun z hz => by
                  rcases Decidable.em (z = x) with rfl | hzx
                  · rw [updateEnv_same, updateEnv_same]
                  · rw [updateEnv_ne _ _ hzx, updateEnv_ne _ _ hzx,
                      updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_of_le_of_lt hz hy.1))],
                fun _ _ => rfl⟩)
        have hp_L := fullS12_mapL_iff (Γ₀ := [G_succ])
          (fun γ => rsuvToSingle (B.rename Fin.succ) γ) (fun γ => rsuvToSingle B_step γ) Γ'
          (fun g mg => List.mem_cons_of_mem _ mg) (fun γ mγ => henv_y γ (hy.2.1 γ mγ))
          (.weaken (fun g mg => by
              rcases List.mem_cons.mp mg with rfl | m1
              · exact List.mem_append_right _ List.mem_cons_self
              · exact List.mem_append_left _ m1) (fun _ m => m) hs_inst)
        have hp_cut : FullS12ProofAx S12RsuvAx
            (Γ'.map (rsuvToSingle (B.rename Fin.succ)) ++
              [rsuvToSingle B_step (substNumSO x (.var y) φ), G_succ])
            (rsuvToSingle (B_ind.subst (substZeroInPlace (rsuvSuccTerm (.var 0)))) φ ::
              Δ'.map (rsuvToSingle B_step)) :=
          .cut (rsuvToSingle B_step (substNumSO x (.add (.var y) .one) φ))
            (.weaken (fun _ m => m) (fun d md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
                (fun m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))) hp_L)
            (.weaken (fun g mg => by
                rcases List.mem_cons.mp mg with rfl | m1
                · exact List.mem_cons_self
                · rcases List.mem_cons.mp m1 with rfl | m2
                  · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
                  · exact False.elim (List.not_mem_nil m2))
              (fun d md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
                (fun m => False.elim (List.not_mem_nil m))) hφ_out.1)
        have hp_R := fullS12_mapR_iff (Γ₀ := [G_succ])
          (Δ' := [rsuvToSingle (B_ind.subst (substZeroInPlace (rsuvSuccTerm (.var 0)))) φ])
          (fun δ => rsuvToSingle B_step δ) (fun δ => rsuvToSingle (B.rename Fin.succ) δ) Δ'
          (fun g mg => List.mem_append_right _ (List.mem_cons_of_mem _ mg))
          (fun δ mδ => (henv_y δ (hy.2.2 δ mδ)).symm)
          (.weaken (fun _ m => m) (fun d md => by
              rcases List.mem_cons.mp md with rfl | m1
              · exact List.mem_append_right _ List.mem_cons_self
              · exact List.mem_append_left _ m1) hp_cut)
        rw [hmap_Γ, hmap_Δ]
        exact fullS12_cut1L (rsuvToSingle B_step (substNumSO x (.var y) φ))
          (.weaken (fun g mg => by
              rcases List.mem_cons.mp mg with rfl | m1
              · exact List.mem_cons_self
              · rcases List.mem_cons.mp m1 with rfl | m2
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · exact False.elim (List.not_mem_nil m2)) (fun _ m => m) hφ_in.1)
          (.weaken (fun g mg => by
              rcases List.mem_append.mp mg with mL | mR
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mL))
              · rcases List.mem_cons.mp mR with rfl | m1
                · exact List.mem_cons_self
                · rcases List.mem_cons.mp m1 with rfl | m2
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                  · exact False.elim (List.not_mem_nil m2))
            (fun d md => by
              rcases List.mem_append.mp md with mL | mR
              · exact List.mem_cons_of_mem _ mL
              · exact (List.mem_cons.mp mR).elim (· ▸ List.mem_cons_self)
                  (fun m => False.elim (List.not_mem_nil m))) hp_R)
      have hlind := s12Rsuv_lind Ψ_buss ct hΨ_s1 hbase_pf hstep_pf
      dsimp only [Ψ_buss, BussForm.subst] at hlind
      have hct_id : (ct.rename Fin.succ).subst (substOne (bitLenTerm ct)) = ct := by
        rw [pv1Term_subst_rename]; exact pv1Term_subst_var ct
      have hv0_ct : substOne (bitLenTerm ct) 0 = bitLenTerm ct := rfl
      rw [PV1Term.subst, hv0_ct, bitLenTerm_subst, hct_id, rsuvToSingle_subst] at hlind
      have hrefl_ct : FullS12ProofAx S12RsuvAx [] [.le (bitLenTerm ct) (bitLenTerm ct)] :=
        s12Rsuv_s0_1 (fun _ m => False.elim (List.not_mem_nil m)) rfl fun _ _ => by
          rw [evalSigma0b, decide_eq_true_eq]
      have hiff_fin : S12Iff [] (rsuvToSingle (B_ind.subst (substOne (bitLenTerm ct))) φ)
          (rsuvToSingle B (substNumSO x t φ)) :=
        S12Iff.trans
          (s12Rsuv_env_congr φ (fun _ m => False.elim (List.not_mem_nil m)) _
            (setNumBind B x ct) fun env _ => by
            have hcons : (fun k => evalTermPure env (substOne (bitLenTerm ct) k)) =
                consEnv (bitLen (evalTermPure env ct)) env := by
              funext k; cases k using Fin.cases with
              | zero => exact evalTermPure_bitLenTerm env ct
              | succ _ => rfl
            have hcons_s : (fun i : Fin ctx => consEnv (bitLen (evalTermPure env ct)) env i.succ) = env :=
              funext fun _ => rfl
            have hcs_len : bitLen (evalTermPure env cs) = bitLen (evalTermPure env ct) + 1 := bitLen_s1 _
            rw [(rsuvBind_subst_envs (substOne (bitLenTerm ct)) B_ind env).1,
              (rsuvBind_subst_envs (substOne (bitLenTerm ct)) B_ind env).2, hcons,
              (setNumBind_envs (B.rename Fin.succ) x _ _).1, (setNumBind_envs (B.rename Fin.succ) x _ _).2,
              (rsuvBind_rename_envs Fin.succ B _).1, (rsuvBind_rename_envs Fin.succ B _).2, hcons_s,
              (setNumBind_envs B x ct env).1, (setNumBind_envs B x ct env).2,
              bitLen_evalTermPure_shlCarrierTerm, evalTermPure_rename_succ, hcs_len]
            change (∀ z ≤ maxNumVarSO φ,
                updateEnv (B.toNumEnv env) x
                  (min (bitLen (evalTermPure env ct)) (bitLen (evalTermPure env ct) + 1)) z = _) ∧ _
            rw [Nat.min_eq_left (Nat.le_succ _)]
            exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
          (s12Rsuv_substNumSO_iff hct B).symm
      exact .cut (.impl (.le (bitLenTerm ct) (bitLenTerm ct))
          (rsuvToSingle (B_ind.subst (substOne (bitLenTerm ct))) φ))
        (.weaken (fun _ m => m) (fun d md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
            (fun m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))) hlind)
        (.implL (.weaken (fun _ m => False.elim (List.not_mem_nil m))
            (fun d md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
              (fun m => False.elim (List.not_mem_nil m))) hrefl_ct)
          (.cut (rsuvToSingle B (substNumSO x t φ))
            (.weaken (fun g mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
                (fun m => False.elim (List.not_mem_nil m)))
              (fun d md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
                (fun m => False.elim (List.not_mem_nil m))) hiff_fin.1)
            (.ax List.mem_cons_self List.mem_cons_self)))

end PNP.RSUVIsomorphism
