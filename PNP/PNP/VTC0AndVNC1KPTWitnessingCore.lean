/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 / MIT license as described in the file LICENSE.
-/
import PNP.PichCircuitLBFormulasCore
import PNP.PichCircuitLBTTFormulas
import PNP.SecondOrderBoundedArithCalculi
import PNP.SecondOrderBoundedArithWitnessing
import PNP.SecondOrderBoundedArithWitnessingV1
import PNP.SecondOrderBoundedArithInclusions
import PNP.SecondOrderBoundedArithCarrySave
import PNP.SecondOrderBoundedArithHierarchy
import PNP.NaturalProofsBarrier
import PNP.Depth3TC0AndPRFFrontier

/-!
# Generalized `V⁰`, `VTC⁰`, & `VNC¹` Witnessing Core (`PNP.VTC0AndVNC1KPTWitnessingCore`)

This core module develops generalized contextual and unary-packed witnessing (`soProof_elimGamma`,
`soProof_renameBExStr`, `encodeUnaryPrefix2`, `soProof_packed2_witnessing_in_{ac0,tc0,nc1,bm_fp}`),
wire remapping, prefix restriction, multiplexing, and composition for `AC02Formula`, `TC0Circuit`,
and `NC1Formula`, faithful compilations `ac02ToNC1` and `ac02ToTC0`, and uniform `ClassWitnessable`,
`InClassLang`, `InUniform* → InBM_P`, and `BoolCircuitDAG` bridges feeding `VTC0AndVNC1KPTWitnessing`.
-/

namespace PNP.VTC0AndVNC1KPTWitnessing

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith
open PNP.ThresholdAndNaturalProofsFrontier hiding Word
open PNP.Depth3TC0AndPRFFrontier hiding Word
open PNP.ConstructiveKarpLipton hiding Word emptyOracle
open PNP.NaturalProofsBarrier (TruthTableProperty UsefulAgainstBitSize LargeDensity ConstructiveProperty)
open PNP.AC02FregeWRPBarrier (AC02Formula)

/-! ## Section 1: Context Elimination & Unary-Prefix Multi-Input Packing -/

private theorem satSigmaB0_imp_true {ρ : Nat → Nat} {σ : Nat → Word} {φ ψ : SigmaB0Form} :
    satSigmaB0 ρ σ (φ.imp ψ) = true ↔
      (satSigmaB0 ρ σ φ = true → satSigmaB0 ρ σ ψ = true) := by
  rw [satSigmaB0_imp]
  cases satSigmaB0 ρ σ φ <;> cases satSigmaB0 ρ σ ψ <;> simp

private theorem numTerm_eval_updateStr_unused_loc (Z : Nat) (w : Word) (ρ : Nat → Nat)
    (σ : Nat → Word) :
    ∀ t : NumTerm, t.hasStrVar Z = false → t.eval ρ (updateEnv σ Z w) = t.eval ρ σ
  | .zero, _ | .one, _ | .var _, _ => rfl
  | .len X, h => by
      have hne : X ≠ Z := by
        dsimp only [NumTerm.hasStrVar] at h
        exact decide_eq_false_iff_not.mp h
      dsimp only [NumTerm.eval, NumTerm.evalLen]
      rw [updateEnv_ne (hne := hne)]
  | .add t₁ t₂, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      have h1 := numTerm_eval_updateStr_unused_loc Z w ρ σ t₁ h.1
      have h2 := numTerm_eval_updateStr_unused_loc Z w ρ σ t₂ h.2
      dsimp only [NumTerm.eval, NumTerm.evalLen] at h1 h2 ⊢
      rw [h1, h2]
  | .mul t₁ t₂, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      have h1 := numTerm_eval_updateStr_unused_loc Z w ρ σ t₁ h.1
      have h2 := numTerm_eval_updateStr_unused_loc Z w ρ σ t₂ h.2
      dsimp only [NumTerm.eval, NumTerm.evalLen] at h1 h2 ⊢
      rw [h1, h2]

private theorem satSigmaB0_updateStr_unused_loc (Z : Nat) (w : Word) (σ : Nat → Word) :
    ∀ (φ : SigmaB0Form) (ρ : Nat → Nat), φ.hasStrVar Z = false →
      satSigmaB0 ρ (updateEnv σ Z w) φ = satSigmaB0 ρ σ φ
  | .eq t₁ t₂, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [satSigmaB0]
      rw [numTerm_eval_updateStr_unused_loc Z w ρ σ t₁ h.1,
        numTerm_eval_updateStr_unused_loc Z w ρ σ t₂ h.2]
  | .le t₁ t₂, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [satSigmaB0]
      rw [numTerm_eval_updateStr_unused_loc Z w ρ σ t₁ h.1,
        numTerm_eval_updateStr_unused_loc Z w ρ σ t₂ h.2]
  | .lt t₁ t₂, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [satSigmaB0]
      rw [numTerm_eval_updateStr_unused_loc Z w ρ σ t₁ h.1,
        numTerm_eval_updateStr_unused_loc Z w ρ σ t₂ h.2]
  | .mem t X, ρ, h => by
      have h' : t.hasStrVar Z = false ∧ X ≠ Z := by
        simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
        exact h
      dsimp only [satSigmaB0]
      rw [numTerm_eval_updateStr_unused_loc Z w ρ σ t h'.1, updateEnv_ne (hne := h'.2)]
  | .const _, _, _ => rfl
  | .neg φ, ρ, h => by
      dsimp only [satSigmaB0]; exact congrArg (!·) (satSigmaB0_updateStr_unused_loc Z w σ φ ρ h)
  | .and φ ψ, ρ, h | .or φ ψ, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [satSigmaB0]
      rw [satSigmaB0_updateStr_unused_loc Z w σ φ ρ h.1,
        satSigmaB0_updateStr_unused_loc Z w σ ψ ρ h.2]
  | .bAll x b φ, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [satSigmaB0]
      rw [numTerm_eval_updateStr_unused_loc Z w ρ σ b h.1]
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.mem_range]
      exact ⟨fun ha k hk => satSigmaB0_updateStr_unused_loc Z w σ φ (updateEnv ρ x k) h.2 ▸ ha k hk,
        fun ha k hk => (satSigmaB0_updateStr_unused_loc Z w σ φ (updateEnv ρ x k) h.2).symm ▸ ha k hk⟩
  | .bEx x b φ, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [satSigmaB0]
      rw [numTerm_eval_updateStr_unused_loc Z w ρ σ b h.1]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_range]
      exact ⟨fun ⟨k, hk, hsat⟩ =>
          ⟨k, hk, satSigmaB0_updateStr_unused_loc Z w σ φ (updateEnv ρ x k) h.2 ▸ hsat⟩,
        fun ⟨k, hk, hsat⟩ =>
          ⟨k, hk, (satSigmaB0_updateStr_unused_loc Z w σ φ (updateEnv ρ x k) h.2).symm ▸ hsat⟩⟩

/-- Monotone polynomial upper bound `t.evalLen ρ L ≤ B ^ t.polyExp` for any numeric bound `B ≥ 2`
exceeding all numeric and string-length variables. -/
theorem numTerm_evalLen_le_pow_bound :
    ∀ (t : NumTerm) (B : Nat) (_hB : 2 ≤ B) (ρ L : Nat → Nat),
      (∀ x, ρ x ≤ B) → (∀ U, L U ≤ B) → t.evalLen ρ L ≤ B ^ t.polyExp
  | .zero, _, _, _, _, _, _ => by
      dsimp only [NumTerm.evalLen, NumTerm.polyExp]; exact Nat.zero_le _
  | .one, B, hB, _, _, _, _ => by
      dsimp only [NumTerm.evalLen, NumTerm.polyExp]; rw [Nat.pow_one]; omega
  | .var x, _, _, ρ, _, hρ, _ => by
      dsimp only [NumTerm.evalLen, NumTerm.polyExp]; rw [Nat.pow_one]; exact hρ x
  | .len U, _, _, _, L, _, hL => by
      dsimp only [NumTerm.evalLen, NumTerm.polyExp]; rw [Nat.pow_one]; exact hL U
  | .add t₁ t₂, B, hB, ρ, L, hρ, hL => by
      have h1 := numTerm_evalLen_le_pow_bound t₁ B hB ρ L hρ hL
      have h2 := numTerm_evalLen_le_pow_bound t₂ B hB ρ L hρ hL
      let m := max t₁.polyExp t₂.polyExp
      have hm1 : B ^ t₁.polyExp ≤ B ^ m := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have hm2 : B ^ t₂.polyExp ≤ B ^ m := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      dsimp only [NumTerm.evalLen, NumTerm.polyExp]
      calc t₁.evalLen ρ L + t₂.evalLen ρ L ≤ 2 * B ^ m := by omega
        _ ≤ B * B ^ m := Nat.mul_le_mul_right _ hB
        _ = B ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  | .mul t₁ t₂, B, hB, ρ, L, hρ, hL => by
      have h1 := numTerm_evalLen_le_pow_bound t₁ B hB ρ L hρ hL
      have h2 := numTerm_evalLen_le_pow_bound t₂ B hB ρ L hρ hL
      dsimp only [NumTerm.evalLen, NumTerm.polyExp]
      rw [Nat.pow_add]
      exact Nat.mul_le_mul h1 h2

private theorem numTerm_renameStr_unused (Y Z : Nat) :
    ∀ t : NumTerm, t.hasStrVar Y = false → numTermRenameStr Y Z t = t
  | .zero, _ | .one, _ | .var _, _ => rfl
  | .len X, h => by
      have hne : X ≠ Y := by
        dsimp only [NumTerm.hasStrVar] at h
        exact decide_eq_false_iff_not.mp h
      dsimp only [numTermRenameStr]; simp [hne]
  | .add t₁ t₂, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [numTermRenameStr]
      rw [numTerm_renameStr_unused Y Z t₁ h.1, numTerm_renameStr_unused Y Z t₂ h.2]
  | .mul t₁ t₂, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [numTermRenameStr]
      rw [numTerm_renameStr_unused Y Z t₁ h.1, numTerm_renameStr_unused Y Z t₂ h.2]

private theorem sigmaB0RenameStr_unused (Y Z : Nat) :
    ∀ φ : SigmaB0Form, φ.hasStrVar Y = false → sigmaB0RenameStr Y Z φ = φ
  | .eq t₁ t₂, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [sigmaB0RenameStr]
      rw [numTerm_renameStr_unused Y Z t₁ h.1, numTerm_renameStr_unused Y Z t₂ h.2]
  | .le t₁ t₂, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [sigmaB0RenameStr]
      rw [numTerm_renameStr_unused Y Z t₁ h.1, numTerm_renameStr_unused Y Z t₂ h.2]
  | .lt t₁ t₂, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [sigmaB0RenameStr]
      rw [numTerm_renameStr_unused Y Z t₁ h.1, numTerm_renameStr_unused Y Z t₂ h.2]
  | .mem t X, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      dsimp only [sigmaB0RenameStr]
      rw [numTerm_renameStr_unused Y Z t h.1]
      simp [h.2]
  | .const _, _ => rfl
  | .neg φ, h => by
      dsimp only [sigmaB0RenameStr]; rw [sigmaB0RenameStr_unused Y Z φ h]
  | .and φ ψ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [sigmaB0RenameStr]
      rw [sigmaB0RenameStr_unused Y Z φ h.1, sigmaB0RenameStr_unused Y Z ψ h.2]
  | .or φ ψ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [sigmaB0RenameStr]
      rw [sigmaB0RenameStr_unused Y Z φ h.1, sigmaB0RenameStr_unused Y Z ψ h.2]
  | .bAll x b φ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [sigmaB0RenameStr]
      rw [numTerm_renameStr_unused Y Z b h.1, sigmaB0RenameStr_unused Y Z φ h.2]
  | .bEx x b φ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [sigmaB0RenameStr]
      rw [numTerm_renameStr_unused Y Z b h.1, sigmaB0RenameStr_unused Y Z φ h.2]

private theorem numTerm_renameStr_comp (Y Z W : Nat) :
    ∀ t : NumTerm, (Z = Y ∨ t.hasStrVar Z = false) →
      numTermRenameStr Z W (numTermRenameStr Y Z t) = numTermRenameStr Y W t
  | .zero, _ | .one, _ | .var _, _ => rfl
  | .len X, h => by
      have h' : Z = Y ∨ X ≠ Z := by
        rcases h with rfl | h0
        · exact Or.inl rfl
        · exact Or.inr (by dsimp only [NumTerm.hasStrVar] at h0; exact decide_eq_false_iff_not.mp h0)
      dsimp only [numTermRenameStr]
      rcases h' with rfl | hXZ
      · by_cases hXY : X = Z <;> simp [hXY]
      · by_cases hXY : X = Y <;> simp [hXY, hXZ]
  | .add t₁ t₂, h => by
      have h1 : Z = Y ∨ t₁.hasStrVar Z = false := by
        rcases h with rfl | h0; exact Or.inl rfl
        exact Or.inr (Bool.or_eq_false_iff.mp h0).1
      have h2 : Z = Y ∨ t₂.hasStrVar Z = false := by
        rcases h with rfl | h0; exact Or.inl rfl
        exact Or.inr (Bool.or_eq_false_iff.mp h0).2
      dsimp only [numTermRenameStr]
      rw [numTerm_renameStr_comp Y Z W t₁ h1, numTerm_renameStr_comp Y Z W t₂ h2]
  | .mul t₁ t₂, h => by
      have h1 : Z = Y ∨ t₁.hasStrVar Z = false := by
        rcases h with rfl | h0; exact Or.inl rfl
        exact Or.inr (Bool.or_eq_false_iff.mp h0).1
      have h2 : Z = Y ∨ t₂.hasStrVar Z = false := by
        rcases h with rfl | h0; exact Or.inl rfl
        exact Or.inr (Bool.or_eq_false_iff.mp h0).2
      dsimp only [numTermRenameStr]
      rw [numTerm_renameStr_comp Y Z W t₁ h1, numTerm_renameStr_comp Y Z W t₂ h2]

private theorem sigmaB0RenameStr_comp (Y Z W : Nat) :
    ∀ φ : SigmaB0Form, (Z = Y ∨ φ.hasStrVar Z = false) →
      sigmaB0RenameStr Z W (sigmaB0RenameStr Y Z φ) = sigmaB0RenameStr Y W φ
  | .eq t₁ t₂, h => by
      rcases h with rfl | h0
      · rw [sigmaB0RenameStr_self]
      · simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h0
        dsimp only [sigmaB0RenameStr]
        rw [numTerm_renameStr_comp Y Z W t₁ (Or.inr h0.1),
          numTerm_renameStr_comp Y Z W t₂ (Or.inr h0.2)]
  | .le t₁ t₂, h => by
      rcases h with rfl | h0
      · rw [sigmaB0RenameStr_self]
      · simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h0
        dsimp only [sigmaB0RenameStr]
        rw [numTerm_renameStr_comp Y Z W t₁ (Or.inr h0.1),
          numTerm_renameStr_comp Y Z W t₂ (Or.inr h0.2)]
  | .lt t₁ t₂, h => by
      rcases h with rfl | h0
      · rw [sigmaB0RenameStr_self]
      · simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h0
        dsimp only [sigmaB0RenameStr]
        rw [numTerm_renameStr_comp Y Z W t₁ (Or.inr h0.1),
          numTerm_renameStr_comp Y Z W t₂ (Or.inr h0.2)]
  | .mem t X, h => by
      rcases h with rfl | h0
      · rw [sigmaB0RenameStr_self]
      · simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h0
        dsimp only [sigmaB0RenameStr]
        rw [numTerm_renameStr_comp Y Z W t (Or.inr h0.1)]
        by_cases hXY : X = Y <;> simp [hXY, h0.2]
  | .const _, _ => rfl
  | .neg φ, h => by
      dsimp only [sigmaB0RenameStr]; rw [sigmaB0RenameStr_comp Y Z W φ h]
  | .and φ ψ, h => by
      rcases h with rfl | h0
      · rw [sigmaB0RenameStr_self]
      · simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h0
        dsimp only [sigmaB0RenameStr]
        rw [sigmaB0RenameStr_comp Y Z W φ (Or.inr h0.1),
          sigmaB0RenameStr_comp Y Z W ψ (Or.inr h0.2)]
  | .or φ ψ, h => by
      rcases h with rfl | h0
      · rw [sigmaB0RenameStr_self]
      · simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h0
        dsimp only [sigmaB0RenameStr]
        rw [sigmaB0RenameStr_comp Y Z W φ (Or.inr h0.1),
          sigmaB0RenameStr_comp Y Z W ψ (Or.inr h0.2)]
  | .bAll x b φ, h => by
      rcases h with rfl | h0
      · rw [sigmaB0RenameStr_self]
      · simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h0
        dsimp only [sigmaB0RenameStr]
        rw [numTerm_renameStr_comp Y Z W b (Or.inr h0.1),
          sigmaB0RenameStr_comp Y Z W φ (Or.inr h0.2)]
  | .bEx x b φ, h => by
      rcases h with rfl | h0
      · rw [sigmaB0RenameStr_self]
      · simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h0
        dsimp only [sigmaB0RenameStr]
        rw [numTerm_renameStr_comp Y Z W b (Or.inr h0.1),
          sigmaB0RenameStr_comp Y Z W φ (Or.inr h0.2)]

private theorem sigmaB0RenameStr_imp (Y Z : Nat) (ψ φ : SigmaB0Form) :
    sigmaB0RenameStr Y Z (ψ.imp φ) =
      (sigmaB0RenameStr Y Z ψ).imp (sigmaB0RenameStr Y Z φ) := rfl

/-- Syntactic antecedent elimination step inside `SecondOrderProof T`: folds a `Y`-free `Σ^B_0`
hypothesis `ψ` from `Γ` into the existential body as `ψ.imp φ`. -/
def soProof_elimHead {T : BoundArithTheory} {L : List (Nat × NumTerm)}
    {Γ : List SigmaB0Form} {Y : Nat} {t : NumTerm} {φ ψ : SigmaB0Form}
    (hψY : ψ.hasStrVar Y = false)
    (π : SecondOrderProof T L (ψ :: Γ) [.bExStr Y t φ]) :
    SecondOrderProof T L Γ [.bExStr Y t (ψ.imp φ)] := by
  let Z := max (max (max Y (lenCtxMaxStrVar L)) (max (numTermMaxStrVar t) (listMaxStrVar Γ)))
    (max (sigmaB0MaxStrVar φ) (sigmaB0MaxStrVar ψ)) + 1
  have hZL : ∀ p ∈ L, p.1 ≠ Z ∧ p.2.hasStrVar Z = false :=
    lenCtx_fresh_of_gt L (by dsimp only [Z]; omega)
  have hZt : t.hasStrVar Z = false := numTerm_hasStrVar_of_gt t (by dsimp only [Z]; omega)
  have hZΓ : ∀ γ ∈ Γ, γ.hasStrVar Z = false := list_hasStrVar_of_gt Γ (by dsimp only [Z]; omega)
  have hZψ : ψ.hasStrVar Z = false := sigmaB0_hasStrVar_of_gt ψ (by dsimp only [Z]; omega)
  have hZφ : φ.hasStrVar Z = false := sigmaB0_hasStrVar_of_gt φ (by dsimp only [Z]; omega)
  have hZimp : (ψ.imp φ).hasStrVar Z = false := by
    simp only [SigmaB0Form.imp, SigmaB0Form.hasStrVar, hZψ, hZφ]; rfl
  let xB := t.maxVar + 1
  let dummyBody := SigmaB0Form.bAll xB t (.iff (.mem (.var xB) Z) (.const false))
  have hcompZ : SecondOrderProof T L (.neg ψ :: Γ)
      [.bExStr Z t dummyBody, .bExStr Y t (ψ.imp φ)] :=
    .comp Z t (.const false) xB (by dsimp only [xB]; omega) hZt rfl
  have hfalse : SecondOrderProof T L (.neg ψ :: Γ) [.bExStr Y t (ψ.imp φ)] := by
    refine .cutSigmaB1 Z Z t dummyBody hZL hZt ?_ ?_ (Or.inl rfl) hcompZ ?_
    · intro γ hγ
      rcases List.mem_cons.mp hγ with rfl | hr
      · exact hZψ
      · exact hZΓ γ hr
    · intro δ hδ
      rw [List.mem_singleton.mp hδ]
      simp only [SigmaB1Form.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨⟨by dsimp only [Z]; omega, hZt⟩, hZimp⟩
    · refine .exStrRename Y Z t (ψ.imp φ) List.mem_cons_self ?_
      rw [sigmaB0RenameStr_imp, sigmaB0RenameStr_unused Y Z ψ hψY]
      exact soV0ExtSingle (v0W (V0ExtProof.orR₁ (.neg ψ) (sigmaB0RenameStr Y Z φ) (.ax (.neg ψ)))
        (by v0mem) (by v0mem))
  have hEM : SecondOrderProof T L Γ [.s0 (.neg ψ), .s0 ψ] := by
    have h0 := soWeakenL (T := T) (L := L) Γ (.ofV0Ext (.negR ψ (.ax ψ)))
    rwa [List.append_nil] at h0
  have hsplit : SecondOrderProof T L Γ [.s0 ψ, .bExStr Y t (ψ.imp φ)] := by
    refine .cutSigmaB0 (.neg ψ) ?_ (.weakR (.s0 ψ) hfalse)
    let p := SecondOrderProof.weakR (.bExStr Y t (ψ.imp φ)) hEM
    exact .exchR (Δ₁ := [.s0 (.neg ψ)]) (.bExStr Y t (ψ.imp φ)) (.s0 ψ)
      (.exchR (Δ₁ := []) (.bExStr Y t (ψ.imp φ)) (.s0 (.neg ψ)) p)
  have htrue : SecondOrderProof T L (ψ :: Γ) [.bExStr Y t (ψ.imp φ)] := by
    refine .cutSigmaB1 Y Z t φ hZL hZt ?_ ?_ (Or.inr hZφ)
      (.exchR (Δ₁ := []) (.bExStr Y t (ψ.imp φ)) (.bExStr Y t φ)
        (.weakR (.bExStr Y t (ψ.imp φ)) π)) ?_
    · intro γ hγ
      rcases List.mem_cons.mp hγ with rfl | hr
      · exact hZψ
      · exact hZΓ γ hr
    · intro δ hδ
      rw [List.mem_singleton.mp hδ]
      simp only [SigmaB1Form.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨⟨by dsimp only [Z]; omega, hZt⟩, hZimp⟩
    · refine .exStrRename Y Z t (ψ.imp φ) List.mem_cons_self ?_
      rw [sigmaB0RenameStr_imp, sigmaB0RenameStr_unused Y Z ψ hψY]
      exact soV0ExtSingle
        (v0W (V0ExtProof.orR₂ (.neg ψ) (sigmaB0RenameStr Y Z φ) (.ax (sigmaB0RenameStr Y Z φ)))
          (by v0mem) (by v0mem))
  exact .cutSigmaB0 ψ hsplit htrue

/-- Recursive elimination of an arbitrary `Y`-free `Σ^B_0` antecedent list `Γ` inside
`SecondOrderProof T`, folding all hypotheses via nested implication `foldImp Γ φ`. -/
def foldImp (Γ : List SigmaB0Form) (φ : SigmaB0Form) : SigmaB0Form :=
  match Γ with
  | [] => φ
  | γ :: Γ => foldImp Γ (γ.imp φ)

/-- Semantic evaluation of `foldImp Γ φ` equals `(∀ γ ∈ Γ, sat γ = true) → sat φ = true`. -/
theorem sat_foldImp_iff (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (Γ : List SigmaB0Form) (φ : SigmaB0Form),
      satSigmaB0 ρ σ (foldImp Γ φ) = true ↔
        ((∀ γ ∈ Γ, satSigmaB0 ρ σ γ = true) → satSigmaB0 ρ σ φ = true)
  | [], φ => by simp [foldImp]
  | γ :: Γ, φ => by
      dsimp only [foldImp]
      rw [sat_foldImp_iff ρ σ Γ (γ.imp φ), satSigmaB0_imp_true]
      constructor
      · intro h hall
        exact h (fun δ hδ => hall δ (List.mem_cons_of_mem _ hδ)) (hall γ List.mem_cons_self)
      · intro h hrest hγ
        exact h fun δ hδ => by
          rcases List.mem_cons.mp hδ with rfl | hr
          · exact hγ
          · exact hrest δ hr

/-- Eliminates all `Y`-free hypotheses `Γ` from `SecondOrderProof T L Γ [.bExStr Y t φ]` into
`SecondOrderProof T L [] [.bExStr Y t (foldImp Γ φ)]`. -/
def soProof_elimGamma {T : BoundArithTheory} {L : List (Nat × NumTerm)}
    {Y : Nat} {t : NumTerm} {φ : SigmaB0Form} :
    ∀ Γ : List SigmaB0Form,
      (∀ γ ∈ Γ, γ.hasStrVar Y = false) →
      SecondOrderProof T L Γ [.bExStr Y t φ] →
      SecondOrderProof T L [] [.bExStr Y t (foldImp Γ φ)]
  | [], _, π => π
  | γ :: Γ, hΓ, π =>
      soProof_elimGamma Γ (fun δ hδ => hΓ δ (List.mem_cons_of_mem _ hδ))
        (soProof_elimHead (hΓ γ List.mem_cons_self) π)

private theorem numTermMaxStrVar_renameStr (Y Z : Nat) :
    ∀ t : NumTerm, numTermMaxStrVar (numTermRenameStr Y Z t) ≤ max Z (numTermMaxStrVar t)
  | .zero | .one | .var _ => by simp [numTermRenameStr, numTermMaxStrVar]
  | .len X => by
      dsimp only [numTermRenameStr, numTermMaxStrVar]
      split_ifs <;> omega
  | .add t₁ t₂ | .mul t₁ t₂ => by
      have h1 := numTermMaxStrVar_renameStr Y Z t₁
      have h2 := numTermMaxStrVar_renameStr Y Z t₂
      dsimp only [numTermRenameStr, numTermMaxStrVar]; omega

private theorem sigmaB0MaxStrVar_renameStr (Y Z : Nat) :
    ∀ φ : SigmaB0Form, sigmaB0MaxStrVar (sigmaB0RenameStr Y Z φ) ≤ max Z (sigmaB0MaxStrVar φ)
  | .eq t₁ t₂ | .le t₁ t₂ | .lt t₁ t₂ => by
      have h1 := numTermMaxStrVar_renameStr Y Z t₁
      have h2 := numTermMaxStrVar_renameStr Y Z t₂
      dsimp only [sigmaB0RenameStr, sigmaB0MaxStrVar]; omega
  | .mem t X => by
      have h1 := numTermMaxStrVar_renameStr Y Z t
      dsimp only [sigmaB0RenameStr, sigmaB0MaxStrVar]
      split_ifs <;> omega
  | .const _ => by simp [sigmaB0RenameStr, sigmaB0MaxStrVar]
  | .neg φ => sigmaB0MaxStrVar_renameStr Y Z φ
  | .and φ ψ | .or φ ψ => by
      have h1 := sigmaB0MaxStrVar_renameStr Y Z φ
      have h2 := sigmaB0MaxStrVar_renameStr Y Z ψ
      dsimp only [sigmaB0RenameStr, sigmaB0MaxStrVar]; omega
  | .bAll _ b φ | .bEx _ b φ => by
      have h1 := numTermMaxStrVar_renameStr Y Z b
      have h2 := sigmaB0MaxStrVar_renameStr Y Z φ
      dsimp only [sigmaB0RenameStr, sigmaB0MaxStrVar]; omega

/-- α-renames existential string binder `Y` to `Z` inside `SecondOrderProof T L Γ [.bExStr Y t φ]`
whenever `Z = Y ∨ φ.hasStrVar Z = false`. -/
def soProof_renameBExStr {T : BoundArithTheory} {L : List (Nat × NumTerm)}
    {Γ : List SigmaB0Form} {Y Z : Nat} {t : NumTerm} {φ : SigmaB0Form}
    (hZφ : Z = Y ∨ φ.hasStrVar Z = false)
    (π : SecondOrderProof T L Γ [.bExStr Y t φ]) :
    SecondOrderProof T L Γ [.bExStr Z t (sigmaB0RenameStr Y Z φ)] := by
  let W := max (max (max Y Z) (lenCtxMaxStrVar L))
    (max (max (numTermMaxStrVar t) (listMaxStrVar Γ)) (sigmaB0MaxStrVar φ)) + 1
  have hWL : ∀ p ∈ L, p.1 ≠ W ∧ p.2.hasStrVar W = false :=
    lenCtx_fresh_of_gt L (by dsimp only [W]; omega)
  have hWt : t.hasStrVar W = false := numTerm_hasStrVar_of_gt t (by dsimp only [W]; omega)
  have hWΓ : ∀ γ ∈ Γ, γ.hasStrVar W = false := list_hasStrVar_of_gt Γ (by dsimp only [W]; omega)
  have hWφ : φ.hasStrVar W = false := sigmaB0_hasStrVar_of_gt φ (by dsimp only [W]; omega)
  have hWren : (sigmaB0RenameStr Y Z φ).hasStrVar W = false := by
    refine sigmaB0_hasStrVar_of_gt _ ?_
    have hm := sigmaB0MaxStrVar_renameStr Y Z φ
    dsimp only [W] at *; omega
  refine .cutSigmaB1 Y W t φ hWL hWt hWΓ ?_ (Or.inr hWφ)
    (.exchR (Δ₁ := []) (.bExStr Z t (sigmaB0RenameStr Y Z φ)) (.bExStr Y t φ)
      (.weakR (.bExStr Z t (sigmaB0RenameStr Y Z φ)) π)) ?_
  · intro δ hδ
    rw [List.mem_singleton.mp hδ]
    simp only [SigmaB1Form.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨⟨by dsimp only [W]; omega, hWt⟩, hWren⟩
  · refine .exStrRename Z W t (sigmaB0RenameStr Y Z φ) List.mem_cons_self ?_
    rw [sigmaB0RenameStr_comp Y Z W φ hZφ]
    exact soV0ExtSingle (v0W (V0ExtProof.ax (sigmaB0RenameStr Y W φ)) (by v0mem) (by v0mem))

/-- Two-parameter unary-prefix packing `1^n 0 1^s 0 payload` of total length
`n + 1 + s + 1 + payload.length`. -/
def encodeUnaryPrefix2 (n s : Nat) (payload : Word) : Word :=
  List.replicate n true ++ [false] ++ List.replicate s true ++ [false] ++ payload

/-- Exact length of `encodeUnaryPrefix2 n s payload`. -/
@[simp] theorem encodeUnaryPrefix2_length (n s : Nat) (payload : Word) :
    (encodeUnaryPrefix2 n s payload).length = n + 1 + s + 1 + payload.length := by
  simp [encodeUnaryPrefix2]; omega

/-- Bit lookup characterization of `encodeUnaryPrefix2 n s payload`. -/
theorem encodeUnaryPrefix2_lookup (n s : Nat) (payload : Word) (i : Nat) :
    OracleCircuit.lookup (encodeUnaryPrefix2 n s payload) i =
      if i < n then true
      else if i = n then false
      else if i < n + 1 + s then true
      else if i = n + 1 + s then false
      else OracleCircuit.lookup payload (i - (n + 1 + s + 1)) := by
  dsimp only [encodeUnaryPrefix2, OracleCircuit.lookup]
  split_ifs with h1 h2 h3 h4
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)]
    simp [h1]
  · subst h2
    rw [List.getElem?_append_left (by simp), List.getElem?_append_left (by simp),
      List.getElem?_append_left (by simp), List.getElem?_append_right (by simp)]
    simp only [List.length_replicate, Nat.sub_self]
    rfl
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append, List.length_replicate, List.length_singleton,
      List.getElem?_replicate, show i - (n + 1) < s by omega, ↓reduceIte]
    rfl
  · subst h4
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append, List.length_replicate, List.length_singleton,
      show n + 1 + s - (n + 1 + s) = 0 by omega]
    rfl
  · rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append, List.length_replicate, List.length_singleton]

/-- Pure `Σ^B_0` formula recognizing the unique unary boundary split `(vN, vS)` inside
`X₀ = 1^{vN} 0 1^{vS} 0 payload`. -/
def isUnarySplit2Form (vN vS : Nat) (vBase : Nat := 20) : SigmaB0Form :=
  let vJ := vBase
  let b1 := .add (.var vN) .one
  let b2 := .add b1 (.var vS)
  .and (.lt b2 (.len 0))
    (.and (.neg (.mem (.var vN) 0))
      (.and (.bAll vJ (.var vN) (.mem (.var vJ) 0))
        (.and (.neg (.mem b2 0))
          (.bAll vJ (.var vS) (.mem (.add b1 (.var vJ)) 0)))))

/-- Exact semantic correctness of `isUnarySplit2Form`: on `X₀ = encodeUnaryPrefix2 n s payload`,
`isUnarySplit2Form vN vS` holds iff `ρ vN = n ∧ ρ vS = s`. -/
theorem sat_isUnarySplit2Form_iff (vN vS vBase : Nat) (h1 : vN ≠ vBase) (_h2 : vS ≠ vBase)
    (n s : Nat) (payload : Word) (ρ : Nat → Nat) :
    satSigmaB0 ρ (singleStr (encodeUnaryPrefix2 n s payload)) (isUnarySplit2Form vN vS vBase) = true ↔
      ρ vN = n ∧ ρ vS = s := by
  dsimp only [isUnarySplit2Form, satSigmaB0, NumTerm.eval, NumTerm.evalLen, singleStr]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true,
    List.mem_range, ite_true]
  constructor
  · rintro ⟨hlt, hn0, hall1, hm0, hall2⟩
    have hn_eq : ρ vN = n := by
      rcases Nat.lt_trichotomy (ρ vN) n with hltN | rfl | hgtN
      · have hlk := encodeUnaryPrefix2_lookup n s payload (ρ vN)
        simp only [hltN, ↓reduceIte] at hlk
        rw [hn0] at hlk; cases hlk
      · rfl
      · have hmem := hall1 n hgtN
        rw [updateEnv_same] at hmem
        have hlk := encodeUnaryPrefix2_lookup n s payload n
        simp only [Nat.lt_irrefl, ↓reduceIte] at hlk
        rw [hmem] at hlk; cases hlk
    subst hn_eq
    refine ⟨rfl, ?_⟩
    rcases Nat.lt_trichotomy (ρ vS) s with hltS | rfl | hgtS
    · have hlk := encodeUnaryPrefix2_lookup (ρ vN) s payload (ρ vN + 1 + ρ vS)
      simp only [show ¬(ρ vN + 1 + ρ vS < ρ vN) by omega,
        show ¬(ρ vN + 1 + ρ vS = ρ vN) by omega,
        show ρ vN + 1 + ρ vS < ρ vN + 1 + s by omega, ↓reduceIte] at hlk
      rw [hm0] at hlk; cases hlk
    · rfl
    · have hmem := hall2 s hgtS
      rw [updateEnv_ne (hne := h1), updateEnv_same] at hmem
      have hlk := encodeUnaryPrefix2_lookup (ρ vN) s payload (ρ vN + 1 + s)
      simp only [show ¬(ρ vN + 1 + s < ρ vN) by omega,
        show ¬(ρ vN + 1 + s = ρ vN) by omega,
        show ¬(ρ vN + 1 + s < ρ vN + 1 + s) by omega, ↓reduceIte] at hlk
      rw [hmem] at hlk; cases hlk
  · rintro ⟨rfl, rfl⟩
    refine ⟨by simp; omega, ?_, fun k hk => ?_, ?_, fun k hk => ?_⟩
    · have hlk := encodeUnaryPrefix2_lookup (ρ vN) (ρ vS) payload (ρ vN)
      simp only [Nat.lt_irrefl, ↓reduceIte] at hlk; exact hlk
    · rw [updateEnv_same]
      have hlk := encodeUnaryPrefix2_lookup (ρ vN) (ρ vS) payload k
      simp only [hk, ↓reduceIte] at hlk; exact hlk
    · have hlk := encodeUnaryPrefix2_lookup (ρ vN) (ρ vS) payload (ρ vN + 1 + ρ vS)
      simp only [show ¬(ρ vN + 1 + ρ vS < ρ vN) by omega,
        show ¬(ρ vN + 1 + ρ vS = ρ vN) by omega,
        Nat.lt_irrefl, ↓reduceIte] at hlk; exact hlk
    · rw [updateEnv_ne (hne := h1), updateEnv_same]
      have hlk := encodeUnaryPrefix2_lookup (ρ vN) (ρ vS) payload (ρ vN + 1 + k)
      simp only [show ¬(ρ vN + 1 + k < ρ vN) by omega,
        show ¬(ρ vN + 1 + k = ρ vN) by omega,
        show ρ vN + 1 + k < ρ vN + 1 + ρ vS by omega, ↓reduceIte] at hlk
      exact hlk

/-- Uniform black-box witnessing over unary-prefix packed `(n, s, payload)` inputs in `V⁰ → AC⁰`. -/
theorem soProof_packed2_witnessing_in_ac0 (lenTerm : NumTerm) (φ : SigmaB0Form)
    (π : V0CalcProof [] [] [.bExStr 1 lenTerm φ]) :
    ∃ G : Word → Word,
      AC0Witnessable G (fun n => lenTerm.evalLen (fun _ => 0) (singleLen n)) ∧
      ∀ (n s : Nat) (payload : Word),
        satSigmaB0 (fun _ => 0)
          (updateEnv (singleStr (encodeUnaryPrefix2 n s payload)) 1
            (G (encodeUnaryPrefix2 n s payload))) φ = true := by
  obtain ⟨G, hAC0, hsat⟩ := v0Calc_sigmaB1_witnessing_in_ac0 lenTerm φ π
  exact ⟨G, hAC0, fun n s payload => hsat (encodeUnaryPrefix2 n s payload)⟩

/-- Uniform black-box witnessing over unary-prefix packed `(n, s, payload)` inputs in `VTC⁰ → TC⁰`. -/
theorem soProof_packed2_witnessing_in_tc0 (lenTerm : NumTerm) (φ : SigmaB0Form)
    (π : VTC0Proof [] [] [.bExStr 1 lenTerm φ]) :
    ∃ G : Word → Word,
      TC0Witnessable G (fun n => lenTerm.evalLen (fun _ => 0) (singleLen n)) ∧
      ∀ (n s : Nat) (payload : Word),
        satSigmaB0 (fun _ => 0)
          (updateEnv (singleStr (encodeUnaryPrefix2 n s payload)) 1
            (G (encodeUnaryPrefix2 n s payload))) φ = true := by
  obtain ⟨G, hTC0, hsat⟩ := vtc0_sigmaB1_witnessing_in_tc0 lenTerm φ π
  exact ⟨G, hTC0, fun n s payload => hsat (encodeUnaryPrefix2 n s payload)⟩

/-- Uniform black-box witnessing over unary-prefix packed `(n, s, payload)` inputs in `VNC¹ → NC¹`. -/
theorem soProof_packed2_witnessing_in_nc1 (lenTerm : NumTerm) (φ : SigmaB0Form)
    (π : VNC1Proof [] [] [.bExStr 1 lenTerm φ]) :
    ∃ G : Word → Word,
      NC1Witnessable G (fun n => lenTerm.evalLen (fun _ => 0) (singleLen n)) ∧
      ∀ (n s : Nat) (payload : Word),
        satSigmaB0 (fun _ => 0)
          (updateEnv (singleStr (encodeUnaryPrefix2 n s payload)) 1
            (G (encodeUnaryPrefix2 n s payload))) φ = true := by
  obtain ⟨G, hNC1, hsat⟩ := vnc1_sigmaB1_witnessing_in_nc1 lenTerm φ π
  exact ⟨G, hNC1, fun n s payload => hsat (encodeUnaryPrefix2 n s payload)⟩

/-- Uniform black-box witnessing over unary-prefix packed `(n, s, payload)` inputs in `V¹ → FP`. -/
theorem soProof_packed2_witnessing_in_bm_fp (lenTerm : NumTerm) (φ : SigmaB0Form)
    (π : V1Proof [] [] [.bExStr 1 lenTerm φ]) :
    ∃ G : Word → Word,
      InBM_FP G ∧
      (∀ x : Word, (G x).length = lenTerm.eval (fun _ => 0) (singleStr x)) ∧
      ∀ (n s : Nat) (payload : Word),
        satSigmaB0 (fun _ => 0)
          (updateEnv (singleStr (encodeUnaryPrefix2 n s payload)) 1
            (G (encodeUnaryPrefix2 n s payload))) φ = true := by
  obtain ⟨G, hFP, hlen, hsat⟩ := v1_sigmaB1_witnessing_in_bm_fp lenTerm φ π
  exact ⟨G, hFP, hlen, fun n s payload => hsat (encodeUnaryPrefix2 n s payload)⟩

/-! ## Section 2: Wire Remapping, Constant Restriction, Multiplexing, & Composition -/

mutual
  /-- Substitutes constants or remapped input variables for every input wire of an `AC02Formula`. -/
  def substAC02 {N M : Nat} (w : Fin N → Bool ⊕ Fin M) : AC02Formula N → AC02Formula M
    | .var v => match w v with | .inl b => .const b | .inr j => .var j
    | .const b => .const b
    | .neg φ => .neg (substAC02 w φ)
    | .andList fs => .andList (substAC02List w fs)
    | .orList fs => .orList (substAC02List w fs)
    | .xorList fs => .xorList (substAC02List w fs)

  /-- Elementwise wire substitution on a list of `AC02Formula` subformulas. -/
  def substAC02List {N M : Nat} (w : Fin N → Bool ⊕ Fin M) :
      List (AC02Formula N) → List (AC02Formula M)
    | [] => []
    | f :: fs => substAC02 w f :: substAC02List w fs
end

mutual
  /-- `substAC02` preserves `hasNoXor` identically. -/
  theorem substAC02_hasNoXor {N M : Nat} (w : Fin N → Bool ⊕ Fin M) :
      ∀ φ : AC02Formula N, (substAC02 w φ).hasNoXor = φ.hasNoXor
    | .var v => by dsimp only [substAC02]; cases w v <;> rfl
    | .const _ => rfl
    | .neg φ => substAC02_hasNoXor w φ
    | .andList fs | .orList fs => substAC02List_hasNoXor w fs
    | .xorList _ => rfl

  private theorem substAC02List_hasNoXor {N M : Nat} (w : Fin N → Bool ⊕ Fin M) :
      ∀ fs : List (AC02Formula N),
        AC02Formula.hasNoXor.allNoXor (substAC02List w fs) = AC02Formula.hasNoXor.allNoXor fs
    | [] => rfl
    | f :: fs => by
        dsimp only [substAC02List, AC02Formula.hasNoXor.allNoXor]
        rw [substAC02_hasNoXor w f, substAC02List_hasNoXor w fs]
end

mutual
  /-- `substAC02` never increases formula depth. -/
  theorem substAC02_depth_le {N M : Nat} (w : Fin N → Bool ⊕ Fin M) :
      ∀ φ : AC02Formula N, (substAC02 w φ).depth ≤ φ.depth
    | .var v => by dsimp only [substAC02]; cases w v <;> exact le_rfl
    | .const _ => le_rfl
    | .neg φ => substAC02_depth_le w φ
    | .andList fs | .orList fs | .xorList fs => by
        dsimp only [substAC02, AC02Formula.depth]
        exact Nat.add_le_add_left (substAC02List_depth_le w fs) 1

  private theorem substAC02List_depth_le {N M : Nat} (w : Fin N → Bool ⊕ Fin M) :
      ∀ fs : List (AC02Formula N),
        AC02Formula.depth.maxDepth (substAC02List w fs) ≤ AC02Formula.depth.maxDepth fs
    | [] => le_rfl
    | f :: fs => by
        dsimp only [substAC02List, AC02Formula.depth.maxDepth]
        exact Nat.max_le.mpr
          ⟨Nat.le_trans (substAC02_depth_le w f) (Nat.le_max_left _ _),
           Nat.le_trans (substAC02List_depth_le w fs) (Nat.le_max_right _ _)⟩
end

mutual
  /-- `substAC02` preserves formula symbol size identically. -/
  theorem substAC02_size {N M : Nat} (w : Fin N → Bool ⊕ Fin M) :
      ∀ φ : AC02Formula N, (substAC02 w φ).size = φ.size
    | .var v => by dsimp only [substAC02]; cases w v <;> rfl
    | .const _ => rfl
    | .neg φ => by dsimp only [substAC02, AC02Formula.size]; rw [substAC02_size w φ]
    | .andList fs | .orList fs | .xorList fs => by
        dsimp only [substAC02, AC02Formula.size]; rw [substAC02List_size w fs]

  private theorem substAC02List_size {N M : Nat} (w : Fin N → Bool ⊕ Fin M) :
      ∀ fs : List (AC02Formula N),
        AC02Formula.size.sumSize (substAC02List w fs) = AC02Formula.size.sumSize fs
    | [] => rfl
    | f :: fs => by
        dsimp only [substAC02List, AC02Formula.size.sumSize]
        rw [substAC02_size w f, substAC02List_size w fs]
end

mutual
  /-- Semantic correctness of `substAC02`: agrees with evaluating `φ` on the induced assignment. -/
  theorem substAC02_eval {N M : Nat} (w : Fin N → Bool ⊕ Fin M) (a : Fin M → Bool) :
      ∀ φ : AC02Formula N,
        (substAC02 w φ).eval a =
          φ.eval (fun v => match w v with | .inl b => b | .inr j => a j)
    | .var v => by
        dsimp only [substAC02]
        cases h : w v <;> simp [AC02Formula.eval, h]
    | .const _ => rfl
    | .neg φ => by
        dsimp only [substAC02, AC02Formula.eval]; rw [substAC02_eval w a φ]
    | .andList fs => substAC02List_evalAnd w a fs
    | .orList fs => substAC02List_evalOr w a fs
    | .xorList fs => substAC02List_evalXor w a fs

  private theorem substAC02List_evalAnd {N M : Nat} (w : Fin N → Bool ⊕ Fin M) (a : Fin M → Bool) :
      ∀ fs : List (AC02Formula N),
        AC02Formula.eval.evalAnd a (substAC02List w fs) =
          AC02Formula.eval.evalAnd
            (fun v => match w v with | .inl b => b | .inr j => a j) fs
    | [] => rfl
    | f :: fs => by
        dsimp only [substAC02List, AC02Formula.eval.evalAnd]
        rw [substAC02_eval w a f, substAC02List_evalAnd w a fs]

  private theorem substAC02List_evalOr {N M : Nat} (w : Fin N → Bool ⊕ Fin M) (a : Fin M → Bool) :
      ∀ fs : List (AC02Formula N),
        AC02Formula.eval.evalOr a (substAC02List w fs) =
          AC02Formula.eval.evalOr
            (fun v => match w v with | .inl b => b | .inr j => a j) fs
    | [] => rfl
    | f :: fs => by
        dsimp only [substAC02List, AC02Formula.eval.evalOr]
        rw [substAC02_eval w a f, substAC02List_evalOr w a fs]

  private theorem substAC02List_evalXor {N M : Nat} (w : Fin N → Bool ⊕ Fin M) (a : Fin M → Bool) :
      ∀ fs : List (AC02Formula N),
        AC02Formula.eval.evalXor a (substAC02List w fs) =
          AC02Formula.eval.evalXor
            (fun v => match w v with | .inl b => b | .inr j => a j) fs
    | [] => rfl
    | f :: fs => by
        dsimp only [substAC02List, AC02Formula.eval.evalXor]
        rw [substAC02_eval w a f, substAC02List_evalXor w a fs]
end

/-- Prefix-constant restriction on `AC02Formula (k + m)`: hardwires the first `k` input bits to
`z` and shifts remaining input wires to `0..m-1`. -/
def restrictAC02Prefix (k m : Nat) (z : Word) (φ : AC02Formula (k + m)) : AC02Formula m :=
  substAC02 (fun v =>
    if h : v.val < k then .inl (OracleCircuit.lookup z v.val)
    else .inr ⟨v.val - k, by omega⟩) φ

/-- Exact semantic agreement for `restrictAC02Prefix` on `z ++ x` when `z.length = k`. -/
theorem restrictAC02Prefix_eval (k m : Nat) (z x : Word) (hz : z.length = k)
    (φ : AC02Formula (k + m)) :
    (restrictAC02Prefix k m z φ).eval (wordAssignment x) = φ.eval (wordAssignment (z ++ x)) := by
  dsimp only [restrictAC02Prefix]
  rw [substAC02_eval]
  congr 1
  funext v
  dsimp only [wordAssignment, OracleCircuit.lookup]
  split_ifs with hv
  · rw [List.getElem?_append_left (by omega)]
  · rw [List.getElem?_append_right (by omega), hz]

/-- Constant-depth XOR-free multiplexer `(cond ∧ t) ∨ (¬cond ∧ e)` over `AC02Formula n`. -/
def ac02Mux {n : Nat} (cond t e : AC02Formula n) : AC02Formula n :=
  .orList [.andList [cond, t], .andList [.neg cond, e]]

/-- `ac02Mux` preserves `hasNoXor`. -/
theorem ac02Mux_hasNoXor {n : Nat} (cond t e : AC02Formula n) :
    (ac02Mux cond t e).hasNoXor = (cond.hasNoXor && t.hasNoXor && e.hasNoXor) := by
  dsimp only [ac02Mux, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor]
  cases cond.hasNoXor <;> cases t.hasNoXor <;> cases e.hasNoXor <;> rfl

/-- Depth bound for `ac02Mux`: adds at most `2` alternation levels. -/
theorem ac02Mux_depth_le {n : Nat} (cond t e : AC02Formula n) :
    (ac02Mux cond t e).depth ≤ max cond.depth (max t.depth e.depth) + 2 := by
  dsimp only [ac02Mux, AC02Formula.depth, AC02Formula.depth.maxDepth]
  omega

/-- Size bound for `ac02Mux`. -/
theorem ac02Mux_size {n : Nat} (cond t e : AC02Formula n) :
    (ac02Mux cond t e).size = 2 * cond.size + t.size + e.size + 4 := by
  simp only [ac02Mux, AC02Formula.size, AC02Formula.size.sumSize]
  omega

/-- Semantic correctness of `ac02Mux`. -/
theorem ac02Mux_eval {n : Nat} (a : Fin n → Bool) (cond t e : AC02Formula n) :
    (ac02Mux cond t e).eval a = if cond.eval a then t.eval a else e.eval a := by
  dsimp only [ac02Mux, AC02Formula.eval, AC02Formula.eval.evalOr, AC02Formula.eval.evalAnd]
  cases cond.eval a <;> cases t.eval a <;> cases e.eval a <;> rfl

mutual
  /-- Substitutes subformulas `gs v : AC02Formula M` for each input variable `v : Fin N`. -/
  def composeAC02 {N M : Nat} (gs : Fin N → AC02Formula M) : AC02Formula N → AC02Formula M
    | .var v => gs v
    | .const b => .const b
    | .neg φ => .neg (composeAC02 gs φ)
    | .andList fs => .andList (composeAC02List gs fs)
    | .orList fs => .orList (composeAC02List gs fs)
    | .xorList fs => .xorList (composeAC02List gs fs)

  /-- Elementwise formula composition on subformula lists. -/
  def composeAC02List {N M : Nat} (gs : Fin N → AC02Formula M) :
      List (AC02Formula N) → List (AC02Formula M)
    | [] => []
    | f :: fs => composeAC02 gs f :: composeAC02List gs fs
end

mutual
  /-- `composeAC02` preserves `hasNoXor` when both outer and inner formulas are XOR-free. -/
  theorem composeAC02_hasNoXor {N M : Nat} (gs : Fin N → AC02Formula M)
      (hgs : ∀ v, (gs v).hasNoXor = true) :
      ∀ φ : AC02Formula N, φ.hasNoXor = true → (composeAC02 gs φ).hasNoXor = true
    | .var v, _ => hgs v
    | .const _, _ => rfl
    | .neg φ, h => composeAC02_hasNoXor gs hgs φ h
    | .andList fs, h | .orList fs, h => composeAC02List_hasNoXor gs hgs fs h
    | .xorList _, h => by cases h

  private theorem composeAC02List_hasNoXor {N M : Nat} (gs : Fin N → AC02Formula M)
      (hgs : ∀ v, (gs v).hasNoXor = true) :
      ∀ fs : List (AC02Formula N),
        AC02Formula.hasNoXor.allNoXor fs = true →
        AC02Formula.hasNoXor.allNoXor (composeAC02List gs fs) = true
    | [], _ => rfl
    | f :: fs, h => by
        simp only [composeAC02List, AC02Formula.hasNoXor.allNoXor, Bool.and_eq_true] at h ⊢
        exact ⟨composeAC02_hasNoXor gs hgs f h.1, composeAC02List_hasNoXor gs hgs fs h.2⟩
end

mutual
  /-- Depth bound for `composeAC02`: adds at most `D` to `φ.depth`. -/
  theorem composeAC02_depth_le {N M : Nat} (gs : Fin N → AC02Formula M) (D : Nat)
      (hD : ∀ v, (gs v).depth ≤ D) :
      ∀ φ : AC02Formula N, (composeAC02 gs φ).depth ≤ φ.depth + D
    | .var v => by simpa [composeAC02, AC02Formula.depth] using hD v
    | .const _ => Nat.zero_le _
    | .neg φ => composeAC02_depth_le gs D hD φ
    | .andList fs | .orList fs | .xorList fs => by
        dsimp only [composeAC02, AC02Formula.depth]
        have h := composeAC02List_depth_le gs D hD fs
        omega

  private theorem composeAC02List_depth_le {N M : Nat} (gs : Fin N → AC02Formula M) (D : Nat)
      (hD : ∀ v, (gs v).depth ≤ D) :
      ∀ fs : List (AC02Formula N),
        AC02Formula.depth.maxDepth (composeAC02List gs fs) ≤ AC02Formula.depth.maxDepth fs + D
    | [] => Nat.zero_le _
    | f :: fs => by
        dsimp only [composeAC02List, AC02Formula.depth.maxDepth]
        have h1 := composeAC02_depth_le gs D hD f
        have h2 := composeAC02List_depth_le gs D hD fs
        omega
end

mutual
  /-- Size bound for `composeAC02`: bounded by `φ.size * S` whenever each `gs v` has `1 ≤ size ≤ S`. -/
  theorem composeAC02_size_le {N M : Nat} (gs : Fin N → AC02Formula M) (S : Nat)
      (hS_pos : 1 ≤ S) (hS : ∀ v, (gs v).size ≤ S) :
      ∀ φ : AC02Formula N, (composeAC02 gs φ).size ≤ φ.size * S
    | .var v => by dsimp only [composeAC02, AC02Formula.size]; rw [Nat.one_mul]; exact hS v
    | .const _ => by dsimp only [composeAC02, AC02Formula.size]; rw [Nat.one_mul]; exact hS_pos
    | .neg φ => by
        have ih := composeAC02_size_le gs S hS_pos hS φ
        dsimp only [composeAC02, AC02Formula.size]
        rw [Nat.add_mul, Nat.one_mul]; omega
    | .andList fs | .orList fs | .xorList fs => by
        have ih := composeAC02List_size_le gs S hS_pos hS fs
        dsimp only [composeAC02, AC02Formula.size]
        rw [Nat.add_mul, Nat.one_mul]; omega

  private theorem composeAC02List_size_le {N M : Nat} (gs : Fin N → AC02Formula M) (S : Nat)
      (hS_pos : 1 ≤ S) (hS : ∀ v, (gs v).size ≤ S) :
      ∀ fs : List (AC02Formula N),
        AC02Formula.size.sumSize (composeAC02List gs fs) ≤ AC02Formula.size.sumSize fs * S
    | [] => by simp [composeAC02List, AC02Formula.size.sumSize]
    | f :: fs => by
        have h1 := composeAC02_size_le gs S hS_pos hS f
        have h2 := composeAC02List_size_le gs S hS_pos hS fs
        dsimp only [composeAC02List, AC02Formula.size.sumSize]
        rw [Nat.add_mul]; omega
end

mutual
  /-- Semantic evaluation of `composeAC02`: `(composeAC02 gs φ).eval a = φ.eval (fun v => (gs v).eval a)`. -/
  theorem composeAC02_eval {N M : Nat} (gs : Fin N → AC02Formula M) (a : Fin M → Bool) :
      ∀ φ : AC02Formula N, (composeAC02 gs φ).eval a = φ.eval (fun v => (gs v).eval a)
    | .var _ | .const _ => rfl
    | .neg φ => by dsimp only [composeAC02, AC02Formula.eval]; rw [composeAC02_eval gs a φ]
    | .andList fs => composeAC02List_evalAnd gs a fs
    | .orList fs => composeAC02List_evalOr gs a fs
    | .xorList fs => composeAC02List_evalXor gs a fs

  private theorem composeAC02List_evalAnd {N M : Nat} (gs : Fin N → AC02Formula M)
      (a : Fin M → Bool) :
      ∀ fs : List (AC02Formula N),
        AC02Formula.eval.evalAnd a (composeAC02List gs fs) =
          AC02Formula.eval.evalAnd (fun v => (gs v).eval a) fs
    | [] => rfl
    | f :: fs => by
        dsimp only [composeAC02List, AC02Formula.eval.evalAnd]
        rw [composeAC02_eval gs a f, composeAC02List_evalAnd gs a fs]

  private theorem composeAC02List_evalOr {N M : Nat} (gs : Fin N → AC02Formula M)
      (a : Fin M → Bool) :
      ∀ fs : List (AC02Formula N),
        AC02Formula.eval.evalOr a (composeAC02List gs fs) =
          AC02Formula.eval.evalOr (fun v => (gs v).eval a) fs
    | [] => rfl
    | f :: fs => by
        dsimp only [composeAC02List, AC02Formula.eval.evalOr]
        rw [composeAC02_eval gs a f, composeAC02List_evalOr gs a fs]

  private theorem composeAC02List_evalXor {N M : Nat} (gs : Fin N → AC02Formula M)
      (a : Fin M → Bool) :
      ∀ fs : List (AC02Formula N),
        AC02Formula.eval.evalXor a (composeAC02List gs fs) =
          AC02Formula.eval.evalXor (fun v => (gs v).eval a) fs
    | [] => rfl
    | f :: fs => by
        dsimp only [composeAC02List, AC02Formula.eval.evalXor]
        rw [composeAC02_eval gs a f, composeAC02List_evalXor gs a fs]
end

/-- Remaps input indices inside a single `TC0GateOp` using `w : Nat → Bool ⊕ Nat`. -/
def substTC0Gate (w : Nat → Bool ⊕ Nat) : TC0GateOp → TC0GateOp
  | .input idx => match w idx with | .inl b => .const b | .inr j => .input j
  | g => g

/-- Input-wire substitution on a `TC0Circuit` preserving internal gate topology, depth, and weights. -/
def substTC0 (C : TC0Circuit) (M : Nat) (w : Nat → Bool ⊕ Nat) : TC0Circuit where
  varCount := M
  gates := C.gates.map (substTC0Gate w)
  output := C.output

private theorem tc0GateDepth_subst (ds : List Nat) (w : Nat → Bool ⊕ Nat) (g : TC0GateOp) :
    tc0GateDepth ds (substTC0Gate w g) = tc0GateDepth ds g := by
  cases g with
  | const _ => rfl
  | input idx => dsimp only [substTC0Gate]; cases w idx <;> rfl
  | neg _ | maj _ | ltf _ _ _ => rfl

private theorem tc0Depths_subst (w : Nat → Bool ⊕ Nat) :
    ∀ gs : List TC0GateOp, tc0Depths (gs.map (substTC0Gate w)) = tc0Depths gs := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
      simp only [List.map_append, List.map_cons, List.map_nil]
      dsimp only [tc0Depths] at ih ⊢
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil, ih, tc0GateDepth_subst]

private theorem tc0GateOp_valid_subst (w : Nat → Bool ⊕ Nat) {N M p : Nat}
    (hw : ∀ idx < N, match w idx with | .inl _ => True | .inr j => j < M)
    (g : TC0GateOp) (hg : g.valid N p = true) :
    (substTC0Gate w g).valid M p = true := by
  cases g with
  | const _ => rfl
  | input idx =>
      have hlt : idx < N := decide_eq_true_eq.mp hg
      have h := hw idx hlt
      dsimp only [substTC0Gate]
      cases hwi : w idx with
      | inl _ => rfl
      | inr j => rw [hwi] at h; exact decide_eq_true h
  | neg _ | maj _ | ltf _ _ _ => exact hg

/-- `substTC0` preserves well-formedness whenever remapped input wires stay `< M`. -/
theorem substTC0_wellFormed (C : TC0Circuit) (M : Nat) (w : Nat → Bool ⊕ Nat)
    (hC : C.WellFormed)
    (hw : ∀ idx < C.varCount, match w idx with | .inl _ => True | .inr j => j < M) :
    (substTC0 C M w).WellFormed := by
  refine ⟨by simpa [substTC0] using hC.1, fun ⟨i, hi⟩ => ?_⟩
  have hi' : i < C.gates.length := by simpa [substTC0] using hi
  simp only [substTC0, List.getElem_map]
  exact tc0GateOp_valid_subst w hw (C.gates[i]'hi') (hC.2 ⟨i, hi'⟩)

/-- `substTC0` preserves `depth` identically. -/
theorem substTC0_depth (C : TC0Circuit) (M : Nat) (w : Nat → Bool ⊕ Nat) :
    (substTC0 C M w).depth = C.depth := by
  dsimp only [TC0Circuit.depth, substTC0]
  rw [tc0Depths_subst]

/-- `substTC0` preserves `maxAbsWeight` identically. -/
theorem substTC0_maxAbsWeight (C : TC0Circuit) (M : Nat) (w : Nat → Bool ⊕ Nat) :
    (substTC0 C M w).maxAbsWeight = C.maxAbsWeight := by
  dsimp only [TC0Circuit.maxAbsWeight, substTC0]
  suffices h : ∀ (gs : List TC0GateOp) (init : Nat),
      (gs.map (substTC0Gate w)).foldl
        (fun acc g => match g with | .ltf _ ws _ => max acc (ws.foldl (fun m v => max m v.natAbs) 0) | _ => acc)
        init =
      gs.foldl
        (fun acc g => match g with | .ltf _ ws _ => max acc (ws.foldl (fun m v => max m v.natAbs) 0) | _ => acc)
        init from h C.gates 0
  intro gs
  induction gs with
  | nil => intro _; rfl
  | cons g gs ih =>
      intro init
      cases g with
      | const _ | neg _ | maj _ | ltf _ _ _ =>
          dsimp only [List.map_cons, List.foldl_cons, substTC0Gate]
          exact ih _
      | input idx =>
          cases hw : w idx with
          | inl b =>
              have hg : substTC0Gate w (.input idx) = .const b := by simp [substTC0Gate, hw]
              rw [List.map_cons, hg, List.foldl_cons, List.foldl_cons]
              exact ih init
          | inr j =>
              have hg : substTC0Gate w (.input idx) = .input j := by simp [substTC0Gate, hw]
              rw [List.map_cons, hg, List.foldl_cons, List.foldl_cons]
              exact ih init

private theorem ltfWireSum_eq_of_agree (p₁ p₂ : List Bool) (srcs : List Nat) (ws : List Int)
    (h : ∀ s ∈ srcs, OracleCircuit.lookup p₁ s = OracleCircuit.lookup p₂ s) :
    ltfWireSum p₁ srcs ws = ltfWireSum p₂ srcs ws := by
  dsimp only [ltfWireSum]
  suffices hgen : ∀ (ss : List Nat) (vs : List Int) (init : Int),
      (∀ s ∈ ss, OracleCircuit.lookup p₁ s = OracleCircuit.lookup p₂ s) →
      (ss.zip vs).foldl (fun acc a => acc + if OracleCircuit.lookup p₁ a.1 = true then a.2 else 0) init =
      (ss.zip vs).foldl (fun acc a => acc + if OracleCircuit.lookup p₂ a.1 = true then a.2 else 0) init from
    hgen srcs ws 0 h
  intro ss
  induction ss with
  | nil => intro vs init _; rfl
  | cons s ss ih =>
      intro vs init hss
      cases vs with
      | nil => simp [List.zip_nil_right]
      | cons v vs =>
          simp only [List.zip_cons_cons, List.foldl_cons]
          rw [hss s List.mem_cons_self]
          exact ih vs _ fun r hr => hss r (List.mem_cons_of_mem _ hr)

private theorem tc0GateOp_eval_subst (w : Nat → Bool ⊕ Nat) {N : Nat} (x z : Word)
    (hx : ∀ idx < N, OracleCircuit.lookup x idx =
      match w idx with | .inl b => b | .inr j => OracleCircuit.lookup z j)
    (g : TC0GateOp) (hg : ∀ idx, g = .input idx → idx < N) (prev : List Bool) :
    (substTC0Gate w g).eval z prev = g.eval x prev := by
  cases g with
  | const _ | neg _ | maj _ | ltf _ _ _ => rfl
  | input idx =>
      have hidx := hx idx (hg idx rfl)
      dsimp only [substTC0Gate, TC0GateOp.eval]
      rw [hidx]
      cases w idx <;> rfl

private theorem tc0EvalGates_subst (w : Nat → Bool ⊕ Nat) {N : Nat} (x z : Word)
    (hx : ∀ idx < N, OracleCircuit.lookup x idx =
      match w idx with | .inl b => b | .inr j => OracleCircuit.lookup z j) :
    ∀ (gs : List TC0GateOp) (prev : List Bool),
      (∀ g ∈ gs, ∀ idx, g = .input idx → idx < N) →
      tc0EvalGates z (gs.map (substTC0Gate w)) prev = tc0EvalGates x gs prev
  | [], prev, _ => rfl
  | g :: gs, prev, hgs => by
      dsimp only [tc0EvalGates]
      rw [List.map_cons, List.foldl_cons, List.foldl_cons]
      rw [tc0GateOp_eval_subst w x z hx g (hgs g List.mem_cons_self) prev]
      exact tc0EvalGates_subst w x z hx gs _ fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')

/-- Semantic evaluation of `substTC0`: `C` evaluated on the remapped input word `x`. -/
theorem substTC0_eval (C : TC0Circuit) (M : Nat) (w : Nat → Bool ⊕ Nat)
    (hC : C.WellFormed) (x z : Word)
    (hx : ∀ idx < C.varCount, OracleCircuit.lookup x idx =
      match w idx with | .inl b => b | .inr j => OracleCircuit.lookup z j) :
    (substTC0 C M w).eval z = C.eval x := by
  dsimp only [TC0Circuit.eval, substTC0]
  have hgs : ∀ g ∈ C.gates, ∀ idx, g = .input idx → idx < C.varCount := by
    intro g hg idx hidx
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hg
    have hv := hC.2 ⟨i, hi⟩
    rw [hget, hidx] at hv
    exact decide_eq_true_eq.mp hv
  rw [tc0EvalGates_subst w x z hx C.gates [] hgs]

/-- Prefix-constant restriction on `TC0Circuit`: hardwires inputs `< k` to `z` and shifts `≥ k`. -/
def restrictTC0Prefix (k : Nat) (z : Word) (C : TC0Circuit) : TC0Circuit :=
  substTC0 C (C.varCount - k)
    (fun idx => if idx < k then .inl (OracleCircuit.lookup z idx) else .inr (idx - k))

/-- Well-formedness preservation for `restrictTC0Prefix`. -/
theorem restrictTC0Prefix_wellFormed (k : Nat) (z : Word) (C : TC0Circuit) (hC : C.WellFormed) :
    (restrictTC0Prefix k z C).WellFormed :=
  substTC0_wellFormed C (C.varCount - k) _ hC fun idx hidx => by
    split_ifs with hk
    · trivial
    · omega

/-- Exact semantic agreement of `restrictTC0Prefix` on `z ++ x` when `z.length = k`. -/
theorem restrictTC0Prefix_eval (k : Nat) (z x : Word) (hz : z.length = k)
    (C : TC0Circuit) (hC : C.WellFormed) :
    (restrictTC0Prefix k z C).eval x = C.eval (z ++ x) := by
  refine substTC0_eval C (C.varCount - k) _ hC (z ++ x) x fun idx _ => ?_
  dsimp only [OracleCircuit.lookup]
  split_ifs with hlt
  · rw [List.getElem?_append_left (by omega)]
  · rw [List.getElem?_append_right (by omega), hz]

/-- Shifts all internal gate wire references of a `TC0GateOp` upward by `off`. -/
def shiftTC0Gate (off : Nat) : TC0GateOp → TC0GateOp
  | .const b => .const b
  | .input idx => .input idx
  | .neg s => .neg (s + off)
  | .maj srcs => .maj (srcs.map (· + off))
  | .ltf srcs ws th => .ltf (srcs.map (· + off)) ws th

private theorem tc0GateOp_valid_shift {vc i : Nat} (off : Nat) (g : TC0GateOp)
    (hg : g.valid vc i = true) : (shiftTC0Gate off g).valid vc (off + i) = true := by
  cases g with
  | const _ | input _ => exact hg
  | neg s =>
      dsimp only [shiftTC0Gate, TC0GateOp.valid] at hg ⊢
      exact decide_eq_true (by have := decide_eq_true_eq.mp hg; omega)
  | maj srcs =>
      simp only [shiftTC0Gate, TC0GateOp.valid, List.all_eq_true, List.mem_map,
        decide_eq_true_eq] at hg ⊢
      rintro _ ⟨s, hs, rfl⟩
      have := hg s hs; omega
  | ltf srcs ws th =>
      simp only [shiftTC0Gate, TC0GateOp.valid, Bool.and_eq_true, List.all_eq_true,
        List.mem_map, decide_eq_true_eq] at hg ⊢
      refine ⟨by simpa using hg.1, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      have := hg.2 s hs; omega

private theorem filter_map_add_lookup (base res : Word) (off : Nat) (hoff : base.length = off) :
    ∀ srcs : List Nat, (∀ s ∈ srcs, s < res.length) →
      ((srcs.map (· + off)).filter (OracleCircuit.lookup (base ++ res))).length =
        (srcs.filter (OracleCircuit.lookup res)).length
  | [], _ => rfl
  | s :: srcs, hs => by
      have hsr : s < res.length := hs s List.mem_cons_self
      have hlk : OracleCircuit.lookup (base ++ res) (s + off) = OracleCircuit.lookup res s := by
        dsimp only [OracleCircuit.lookup]
        rw [List.getElem?_append_right (by omega), hoff, Nat.add_sub_cancel]
      have ih := filter_map_add_lookup base res off hoff srcs (fun r hr => hs r (List.mem_cons_of_mem _ hr))
      rw [List.map_cons, List.filter_cons, List.filter_cons, hlk]
      cases OracleCircuit.lookup res s <;> simp [ih]

private theorem ltfWireSum_map_add_lookup (base res : Word) (off : Nat) (hoff : base.length = off) :
    ∀ (srcs : List Nat) (ws : List Int), (∀ s ∈ srcs, s < res.length) →
      ltfWireSum (base ++ res) (srcs.map (· + off)) ws = ltfWireSum res srcs ws := by
  intro srcs ws h
  dsimp only [ltfWireSum]
  suffices hgen : ∀ (ss : List Nat) (vs : List Int) (init : Int),
      (∀ s ∈ ss, s < res.length) →
      ((ss.map (· + off)).zip vs).foldl
          (fun acc a => acc + if OracleCircuit.lookup (base ++ res) a.1 = true then a.2 else 0) init =
        (ss.zip vs).foldl
          (fun acc a => acc + if OracleCircuit.lookup res a.1 = true then a.2 else 0) init from
    hgen srcs ws 0 h
  intro ss
  induction ss with
  | nil => intro vs init _; rfl
  | cons s ss ih =>
      intro vs init hs
      cases vs with
      | nil => simp [List.zip_nil_right]
      | cons v vs =>
          have hsr : s < res.length := hs s List.mem_cons_self
          have hlk : OracleCircuit.lookup (base ++ res) (s + off) = OracleCircuit.lookup res s := by
            dsimp only [OracleCircuit.lookup]
            rw [List.getElem?_append_right (by omega), hoff, Nat.add_sub_cancel]
          simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
          rw [hlk]
          exact ih vs _ fun r hr => hs r (List.mem_cons_of_mem _ hr)

private theorem tc0GateOp_eval_shift (x base res : Word) (off : Nat) (hoff : base.length = off)
    {vc : Nat} (g : TC0GateOp) (hg : g.valid vc res.length = true) :
    (shiftTC0Gate off g).eval x (base ++ res) = g.eval x res := by
  cases g with
  | const _ | input _ => rfl
  | neg s =>
      have hs : s < res.length := decide_eq_true_eq.mp hg
      dsimp only [shiftTC0Gate, TC0GateOp.eval, OracleCircuit.lookup]
      rw [List.getElem?_append_right (by omega), hoff, Nat.add_sub_cancel]
  | maj srcs =>
      simp only [TC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hg
      dsimp only [shiftTC0Gate, TC0GateOp.eval]
      rw [List.length_map, filter_map_add_lookup base res off hoff srcs hg]
  | ltf srcs ws th =>
      simp only [TC0GateOp.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hg
      dsimp only [shiftTC0Gate, TC0GateOp.eval]
      rw [ltfWireSum_map_add_lookup base res off hoff srcs ws hg.2]

private theorem tc0EvalGates_length_loc (x : Word) (gs : List TC0GateOp) (prev : List Bool) :
    (tc0EvalGates x gs prev).length = prev.length + gs.length := by
  induction gs generalizing prev with
  | nil => simp [tc0EvalGates]
  | cons g gs ih =>
      simp only [tc0EvalGates, List.foldl_cons] at ih ⊢
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem tc0Depths_length_loc (gs : List TC0GateOp) :
    (tc0Depths gs).length = gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
      simp only [tc0Depths, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.length_append, List.length_singleton] at ih ⊢
      rw [ih]

private theorem tc0EvalGates_shift_block (x base : Word) {vc : Nat} :
    ∀ gs : List TC0GateOp,
      (∀ i : Fin gs.length, (gs[i.val]).valid vc i.val = true) →
      tc0EvalGates x (gs.map (shiftTC0Gate base.length)) base = base ++ tc0EvalGates x gs [] := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil => intro _; simp [tc0EvalGates]
  | append_singleton gs g ih =>
      intro hval
      have hval_gs : ∀ i : Fin gs.length, (gs[i.val]).valid vc i.val = true := fun ⟨i, hi⟩ => by
        have h := hval ⟨i, by simp; omega⟩
        simpa [List.getElem_append_left hi] using h
      have hval_g : g.valid vc gs.length = true := by
        have h := hval ⟨gs.length, by simp⟩
        simpa using h
      have hlen : (tc0EvalGates x gs []).length = gs.length := by
        rw [tc0EvalGates_length_loc]; simp
      simp only [List.map_append, List.map_cons, List.map_nil]
      dsimp only [tc0EvalGates]
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      change tc0EvalGates x (gs.map (shiftTC0Gate base.length)) base ++
          [(shiftTC0Gate base.length g).eval x (tc0EvalGates x (gs.map (shiftTC0Gate base.length)) base)] =
        base ++ (tc0EvalGates x gs [] ++ [g.eval x (tc0EvalGates x gs [])])
      rw [ih hval_gs, List.append_assoc,
        tc0GateOp_eval_shift x base (tc0EvalGates x gs []) base.length rfl g (hlen ▸ hval_g)]

private theorem tc0GateDepth_shift_fold (ds0 ds : List Nat) (off : Nat) (hoff : ds0.length = off) :
    ∀ (l : List Nat) (init : Nat), (∀ s ∈ l, s < ds.length) →
      (l.map (· + off)).foldl (fun acc u => max acc ((ds0 ++ ds).getD u 0)) init =
        l.foldl (fun acc s => max acc (ds.getD s 0)) init
  | [], _, _ => rfl
  | s :: l, init, hl => by
      have hs : s < ds.length := hl s List.mem_cons_self
      have heq : (ds0 ++ ds).getD (s + off) 0 = ds.getD s 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hoff,
          Nat.add_sub_cancel, ← List.getD_eq_getElem?_getD]
      rw [List.map_cons, List.foldl_cons, List.foldl_cons, heq]
      exact tc0GateDepth_shift_fold ds0 ds off hoff l _ fun r hr => hl r (List.mem_cons_of_mem _ hr)

private theorem tc0GateDepth_shift_block (ds0 ds : List Nat) (off : Nat) (hoff : ds0.length = off)
    {vc : Nat} (g : TC0GateOp) (hg : g.valid vc ds.length = true) :
    tc0GateDepth (ds0 ++ ds) (shiftTC0Gate off g) = tc0GateDepth ds g := by
  cases g with
  | const _ | input _ => rfl
  | neg s =>
      have hs : s < ds.length := decide_eq_true_eq.mp hg
      dsimp only [shiftTC0Gate, tc0GateDepth]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hoff,
        Nat.add_sub_cancel, ← List.getD_eq_getElem?_getD]
  | maj srcs =>
      simp only [TC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hg
      dsimp only [shiftTC0Gate, tc0GateDepth]
      congr 1
      exact tc0GateDepth_shift_fold ds0 ds off hoff srcs 0 hg
  | ltf srcs ws th =>
      simp only [TC0GateOp.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hg
      dsimp only [shiftTC0Gate, tc0GateDepth]
      congr 1
      exact tc0GateDepth_shift_fold ds0 ds off hoff srcs 0 hg.2

private theorem tc0Depths_shift_block (gs0 : List TC0GateOp) {vc : Nat} :
    ∀ gs : List TC0GateOp,
      (∀ i : Fin gs.length, (gs[i.val]).valid vc i.val = true) →
      tc0Depths (gs0 ++ gs.map (shiftTC0Gate gs0.length)) = tc0Depths gs0 ++ tc0Depths gs := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil => intro _; simp [tc0Depths]
  | append_singleton gs g ih =>
      intro hval
      have hval_gs : ∀ i : Fin gs.length, (gs[i.val]).valid vc i.val = true := fun ⟨i, hi⟩ => by
        have h := hval ⟨i, by simp; omega⟩
        simpa [List.getElem_append_left hi] using h
      have hval_g : g.valid vc gs.length = true := by
        have h := hval ⟨gs.length, by simp⟩
        simpa using h
      have hlen0 : (tc0Depths gs0).length = gs0.length := tc0Depths_length_loc gs0
      have hlen : (tc0Depths gs).length = gs.length := tc0Depths_length_loc gs
      have hL : tc0Depths (gs0 ++ (gs ++ [g]).map (shiftTC0Gate gs0.length)) =
          tc0Depths (gs0 ++ gs.map (shiftTC0Gate gs0.length)) ++
            [tc0GateDepth (tc0Depths (gs0 ++ gs.map (shiftTC0Gate gs0.length)))
              (shiftTC0Gate gs0.length g)] := by
        simp only [List.map_append, List.map_cons, List.map_nil, ← List.append_assoc]
        dsimp only [tc0Depths]
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hR : tc0Depths (gs ++ [g]) = tc0Depths gs ++ [tc0GateDepth (tc0Depths gs) g] := by
        dsimp only [tc0Depths]
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hL, hR, ih hval_gs, List.append_assoc,
        tc0GateDepth_shift_block (tc0Depths gs0) (tc0Depths gs) gs0.length hlen0 g (hlen ▸ hval_g)]

private theorem foldl_max_le_of_mem {D : Nat} :
    ∀ (l : List Nat) (init : Nat), init ≤ D → (∀ x ∈ l, x ≤ D) → l.foldl max init ≤ D
  | [], _, hi, _ => hi
  | x :: l, init, hi, hl =>
      foldl_max_le_of_mem l (max init x) (Nat.max_le.mpr ⟨hi, hl x List.mem_cons_self⟩)
        fun y hy => hl y (List.mem_cons_of_mem _ hy)

private theorem mem_le_foldl_max :
    ∀ (l : List Nat) (init x : Nat), x ∈ l → x ≤ l.foldl max init
  | [], _, _, h => by cases h
  | a :: l, init, x, hx => by
      rcases List.mem_cons.mp hx with rfl | hr
      · suffices hmono : ∀ (r : List Nat) (m : Nat), m ≤ r.foldl max m from
          Nat.le_trans (Nat.le_max_right _ _) (hmono l (max init x))
        intro r; induction r with
        | nil => intro _; exact le_rfl
        | cons b r ih =>
            intro m
            exact Nat.le_trans (Nat.le_max_left m b) (ih (max m b))
      · exact mem_le_foldl_max l (max init a) x hr

private theorem foldl_max_init_le (l : List Nat) (init₁ init₂ : Nat) (h : init₁ ≤ init₂) :
    l.foldl max init₁ ≤ l.foldl max init₂ := by
  induction l generalizing init₁ init₂ with
  | nil => exact h
  | cons a l ih =>
      exact ih _ _ (Nat.max_le.mpr ⟨Nat.le_trans h (Nat.le_max_left _ _), Nat.le_max_right _ _⟩)

private theorem tc0Depths_mem_le_depth (gs : List TC0GateOp) {d : Nat} (hd : d ∈ tc0Depths gs) :
    d ≤ (tc0Depths gs).foldl max 0 := mem_le_foldl_max (tc0Depths gs) 0 d hd

private def gateAbsWeight : TC0GateOp → Nat
  | .ltf _ ws _ => ws.foldl (fun m w => max m w.natAbs) 0
  | _ => 0

private theorem tc0MaxAbsWeight_eq_foldl (C : TC0Circuit) :
    C.maxAbsWeight = C.gates.foldl (fun acc g => max acc (gateAbsWeight g)) 0 := by
  dsimp only [TC0Circuit.maxAbsWeight]
  suffices h : ∀ (gs : List TC0GateOp) (init : Nat),
      gs.foldl
          (fun acc g => match g with | .ltf _ ws _ => max acc (ws.foldl (fun m v => max m v.natAbs) 0) | _ => acc)
          init =
        gs.foldl (fun acc g => max acc (gateAbsWeight g)) init from h C.gates 0
  intro gs
  induction gs with
  | nil => intro _; rfl
  | cons g gs ih =>
      intro init
      dsimp only [List.foldl_cons]
      have hstep :
          (match g with | .ltf _ ws _ => max init (ws.foldl (fun m v => max m v.natAbs) 0) | _ => init) =
            max init (gateAbsWeight g) := by
        cases g <;> simp [gateAbsWeight]
      rw [hstep, ih]

private theorem tc0MaxAbsWeight_le_iff (gs : List TC0GateOp) (W : Nat) :
    gs.foldl (fun acc g => max acc (gateAbsWeight g)) 0 ≤ W ↔
      ∀ g ∈ gs, gateAbsWeight g ≤ W := by
  suffices h : ∀ (l : List TC0GateOp) (init : Nat),
      l.foldl (fun acc g => max acc (gateAbsWeight g)) init ≤ W ↔
        init ≤ W ∧ ∀ g ∈ l, gateAbsWeight g ≤ W by
    simpa [Nat.zero_le] using h gs 0
  intro l; induction l with
  | nil => intro init; simp
  | cons a l ih =>
      intro init
      dsimp only [List.foldl_cons]
      rw [ih (max init (gateAbsWeight a)), Nat.max_le]
      constructor
      · rintro ⟨⟨hi, ha⟩, hr⟩
        refine ⟨hi, fun g hg => ?_⟩
        rcases List.mem_cons.mp hg with rfl | hmem
        · exact ha
        · exact hr g hmem
      · rintro ⟨hi, hall⟩
        exact ⟨⟨hi, hall a List.mem_cons_self⟩, fun g hg => hall g (List.mem_cons_of_mem _ hg)⟩

private def concatTC0Step (acc : List TC0GateOp × List Nat) (C : TC0Circuit) :
    List TC0GateOp × List Nat :=
  let off := acc.1.length
  (acc.1 ++ C.gates.map (shiftTC0Gate off), acc.2 ++ [off + C.output])

/-- Concatenates a list of well-formed `n`-input `TC0Circuit`s into one parallel gate list plus
their respective output wire indices, preserving depth and absolute weight bounds. -/
def concatTC0 (cs : List TC0Circuit) : List TC0GateOp × List Nat :=
  cs.foldl concatTC0Step ([], [])

/-- Specification of `concatTC0`: preserves well-formedness, depth, weight, size sum, and every
component's semantic output wire value. -/
theorem concatTC0_spec (n : Nat) (cs : List TC0Circuit)
    (hwf : ∀ C ∈ cs, C.WellFormed) (hvc : ∀ C ∈ cs, C.varCount = n) :
    let res := concatTC0 cs
    res.2.length = cs.length ∧
    (∀ i : Fin res.1.length, (res.1[i.val]).valid n i.val = true) ∧
    (∀ o ∈ res.2, o < res.1.length) ∧
    (tc0Depths res.1).foldl max 0 ≤ (cs.map TC0Circuit.depth).foldl max 0 ∧
    res.1.foldl (fun acc g => max acc (gateAbsWeight g)) 0 ≤
      (cs.map TC0Circuit.maxAbsWeight).foldl max 0 ∧
    res.1.length = (cs.map (fun C => C.gates.length)).foldl (· + ·) 0 ∧
    (∀ (x : Word) (j : Nat), j < cs.length →
      OracleCircuit.lookup (tc0EvalGates x res.1 []) (res.2.getD j 0) =
        (cs.getD j { varCount := 0, gates := [], output := 0 }).eval x) := by
  dsimp only
  induction cs using List.reverseRecOn with
  | nil =>
      refine ⟨rfl, fun i => False.elim (Nat.not_lt_zero i.1 i.2),
        fun _ h => False.elim (List.not_mem_nil h), le_rfl, le_rfl, rfl,
        fun _ _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | append_singleton cs C ih =>
      have hwf_cs : ∀ C' ∈ cs, C'.WellFormed := fun C' h => hwf C' (List.mem_append_left _ h)
      have hvc_cs : ∀ C' ∈ cs, C'.varCount = n := fun C' h => hvc C' (List.mem_append_left _ h)
      have hC_wf : C.WellFormed := hwf C (List.mem_append_right _ List.mem_cons_self)
      have hC_vc : C.varCount = n := hvc C (List.mem_append_right _ List.mem_cons_self)
      obtain ⟨ih_len, ih_val, ih_out, ih_dep, ih_wt, ih_sz, ih_ev⟩ := ih hwf_cs hvc_cs
      have hstep : concatTC0 (cs ++ [C]) =
          ((concatTC0 cs).1 ++ C.gates.map (shiftTC0Gate (concatTC0 cs).1.length),
            (concatTC0 cs).2 ++ [(concatTC0 cs).1.length + C.output]) := by
        dsimp only [concatTC0]
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        rfl
      simp only [hstep]
      refine ⟨by simp [ih_len], fun ⟨i, hi⟩ => ?_, fun o ho => ?_, ?_, ?_, ?_, fun x j hj => ?_⟩
      · rw [hstep] at hi
        dsimp only at hi
        rw [List.length_append, List.length_map] at hi
        rcases Nat.lt_or_ge i (concatTC0 cs).1.length with hlt | hge
        · rw [List.getElem_append_left hlt]
          exact ih_val ⟨i, hlt⟩
        · have hk : i - (concatTC0 cs).1.length < C.gates.length := by omega
          rw [List.getElem_append_right hge, List.getElem_map]
          have hsh := tc0GateOp_valid_shift (concatTC0 cs).1.length (C.gates[i - (concatTC0 cs).1.length]'hk)
            (hC_vc ▸ hC_wf.2 ⟨i - (concatTC0 cs).1.length, hk⟩)
          rwa [show (concatTC0 cs).1.length + (i - (concatTC0 cs).1.length) = i by omega] at hsh
      · rcases List.mem_append.mp ho with h1 | h2
        · rw [List.length_append]
          exact Nat.lt_of_lt_of_le (ih_out o h1) (Nat.le_add_right _ _)
        · rw [List.mem_singleton.mp h2, List.length_append, List.length_map]
          exact Nat.add_lt_add_left hC_wf.1 _
      · have htd := tc0Depths_shift_block (concatTC0 cs).1 C.gates (vc := C.varCount) hC_wf.2
        rw [htd, List.foldl_append]
        simp only [List.map_append, List.map_cons, List.map_nil, List.foldl_append,
          List.foldl_cons, List.foldl_nil]
        refine foldl_max_le_of_mem (tc0Depths C.gates) _ ?_ ?_
        · exact Nat.le_trans ih_dep (Nat.le_max_left _ _)
        · intro d hd
          exact Nat.le_trans (tc0Depths_mem_le_depth C.gates hd) (Nat.le_max_right _ _)
      · rw [tc0MaxAbsWeight_le_iff]
        simp only [List.map_append, List.map_cons, List.map_nil, List.foldl_append,
          List.foldl_cons, List.foldl_nil]
        intro g hg
        rcases List.mem_append.mp hg with h1 | h2
        · have hw1 := (tc0MaxAbsWeight_le_iff (concatTC0 cs).1 _).mp ih_wt g h1
          exact Nat.le_trans hw1 (Nat.le_max_left _ _)
        · obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp h2
          have hgw : gateAbsWeight (shiftTC0Gate (concatTC0 cs).1.length g0) = gateAbsWeight g0 := by
            cases g0 <;> rfl
          rw [hgw]
          have hw2 : gateAbsWeight g0 ≤ C.maxAbsWeight :=
            (tc0MaxAbsWeight_le_iff C.gates C.maxAbsWeight).mp (by
              rw [tc0MaxAbsWeight_eq_foldl]) g0 hg0
          exact Nat.le_trans hw2 (Nat.le_max_right _ _)
      · simp only [List.length_append, List.length_map, List.map_append, List.map_cons,
          List.map_nil, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [ih_sz]
      · have hev_all : tc0EvalGates x ((concatTC0 cs).1 ++ C.gates.map (shiftTC0Gate (concatTC0 cs).1.length)) [] =
            tc0EvalGates x (concatTC0 cs).1 [] ++ tc0EvalGates x C.gates [] := by
          change List.foldl _ [] ((concatTC0 cs).1 ++ C.gates.map (shiftTC0Gate (concatTC0 cs).1.length)) = _
          rw [List.foldl_append]
          change tc0EvalGates x (C.gates.map (shiftTC0Gate (concatTC0 cs).1.length))
            (tc0EvalGates x (concatTC0 cs).1 []) = _
          have hlen_c : (concatTC0 cs).1.length = (tc0EvalGates x (concatTC0 cs).1 []).length := by
            rw [tc0EvalGates_length_loc, List.length_nil, Nat.zero_add]
          rw [hlen_c]
          exact tc0EvalGates_shift_block x (tc0EvalGates x (concatTC0 cs).1 []) C.gates hC_wf.2
        rw [hev_all]
        simp only [List.length_append, List.length_singleton] at hj
        rcases Nat.lt_or_ge j cs.length with hjc | hje
        · have hj2 : j < (concatTC0 cs).2.length := ih_len ▸ hjc
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hj2,
            ← List.getD_eq_getElem?_getD]
          have hmem_o : (concatTC0 cs).2.getD j 0 ∈ (concatTC0 cs).2 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2, Option.getD_some]
            exact List.getElem_mem _
          have holt : (concatTC0 cs).2.getD j 0 < (tc0EvalGates x (concatTC0 cs).1 []).length := by
            rw [tc0EvalGates_length_loc, List.length_nil, Nat.zero_add]
            exact ih_out _ hmem_o
          dsimp only [OracleCircuit.lookup]
          rw [List.getElem?_append_left holt]
          have hcs_get : (cs ++ [C]).getD j { varCount := 0, gates := [], output := 0 } =
              cs.getD j { varCount := 0, gates := [], output := 0 } := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hjc, ← List.getD_eq_getElem?_getD]
          rw [hcs_get]
          exact ih_ev x j hjc
        · have hj_eq : j = cs.length := by omega
          subst hj_eq
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ih_len,
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
          have hlen_a : (tc0EvalGates x (concatTC0 cs).1 []).length = (concatTC0 cs).1.length := by
            rw [tc0EvalGates_length_loc]; simp
          dsimp only [OracleCircuit.lookup, TC0Circuit.eval]
          rw [List.getElem?_append_right (by omega), hlen_a, Nat.add_sub_cancel_left]

/-- Remaps input indices of `C₂` through a list of component output wire indices `outs` at offset `off`. -/
def remapTC0Gate (n : Nat) (outs : List Nat) (off : Nat) : TC0GateOp → TC0GateOp
  | .const b => .const b
  | .input idx =>
      if idx < n then .input idx
      else match outs[idx - n]? with
        | some o => .maj [o]
        | none => .const false
  | .neg s => .neg (s + off)
  | .maj srcs => .maj (srcs.map (· + off))
  | .ltf srcs ws th => .ltf (srcs.map (· + off)) ws th

/-- Composes an outer `(n + cs.length)`-input circuit `C₂` with a parallel list `cs` of
`n`-input `TC0Circuit`s. -/
def composeTC0 (C₂ : TC0Circuit) (n : Nat) (cs : List TC0Circuit) : TC0Circuit :=
  let pre := concatTC0 cs
  { varCount := n
    gates := pre.1 ++ C₂.gates.map (remapTC0Gate n pre.2 pre.1.length)
    output := pre.1.length + C₂.output }

private theorem foldl_add_le_of_all {α : Type} (f : α → Nat) (M : Nat) :
    ∀ l : List α, (∀ a ∈ l, f a ≤ M) → (l.map f).foldl (· + ·) 0 ≤ l.length * M := by
  suffices h : ∀ (l : List α) (init : Nat), (∀ a ∈ l, f a ≤ M) →
      (l.map f).foldl (· + ·) init ≤ init + l.length * M by
    intro l hl; simpa using h l 0 hl
  intro l; induction l with
  | nil => intro init _; simp
  | cons a l ih =>
      intro init hl
      have ha : f a ≤ M := hl a List.mem_cons_self
      have ih' := ih (init + f a) fun b hb => hl b (List.mem_cons_of_mem _ hb)
      simp only [List.map_cons, List.foldl_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

private theorem tc0GateOp_valid_remap {n i : Nat} {outs : List Nat} {off : Nat}
    (houts : ∀ o ∈ outs, o < off) (g : TC0GateOp) (hg : g.valid (n + outs.length) i = true) :
    (remapTC0Gate n outs off g).valid n (off + i) = true := by
  cases g with
  | const _ => rfl
  | input idx =>
      dsimp only [remapTC0Gate]
      split_ifs with hlt
      · exact decide_eq_true hlt
      · cases ho : outs[idx - n]? with
        | none => rfl
        | some o =>
            have hmem : o ∈ outs := List.mem_of_getElem? ho
            have holt := houts o hmem
            simp only [TC0GateOp.valid, List.all_eq_true, List.mem_singleton, decide_eq_true_eq]
            rintro _ rfl; omega
  | neg s =>
      have hs := decide_eq_true_eq.mp hg
      exact decide_eq_true (by omega)
  | maj srcs =>
      simp only [remapTC0Gate, TC0GateOp.valid, List.all_eq_true, List.mem_map,
        decide_eq_true_eq] at hg ⊢
      rintro _ ⟨s, hs, rfl⟩; have := hg s hs; omega
  | ltf srcs ws th =>
      simp only [remapTC0Gate, TC0GateOp.valid, Bool.and_eq_true, List.all_eq_true,
        List.mem_map, decide_eq_true_eq] at hg ⊢
      refine ⟨by simpa using hg.1, ?_⟩
      rintro _ ⟨s, hs, rfl⟩; have := hg.2 s hs; omega

private theorem tc0Depths_append_prefix (gs₁ : List TC0GateOp) :
    ∀ gs₂ : List TC0GateOp, ∃ sfx, tc0Depths (gs₁ ++ gs₂) = tc0Depths gs₁ ++ sfx := by
  intro gs₂
  induction gs₂ using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton gs g ih =>
      obtain ⟨sfx, hsfx⟩ := ih
      refine ⟨sfx ++ [tc0GateDepth (tc0Depths (gs₁ ++ gs)) g], ?_⟩
      rw [← List.append_assoc]
      dsimp only [tc0Depths] at hsfx ⊢
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hsfx, List.append_assoc]

private theorem tc0GateOp_eval_remap (x : Word) (base res : Word) {n : Nat}
    {outs : List Nat}
    (houts : ∀ o ∈ outs, o < base.length) (x₂ : Word)
    (hx₂ : ∀ idx < n + outs.length, OracleCircuit.lookup x₂ idx =
      if idx < n then OracleCircuit.lookup x idx
      else match outs[idx - n]? with | some o => OracleCircuit.lookup base o | none => false)
    (g : TC0GateOp) (hg : g.valid (n + outs.length) res.length = true) :
    (remapTC0Gate n outs base.length g).eval x (base ++ res) = g.eval x₂ res := by
  cases g with
  | const _ => rfl
  | input idx =>
      have hidx : idx < n + outs.length := decide_eq_true_eq.mp hg
      rw [TC0GateOp.eval, hx₂ idx hidx]
      dsimp only [remapTC0Gate]
      split_ifs with hlt
      · rfl
      · cases ho : outs[idx - n]? with
        | none => rfl
        | some o =>
            have holt := houts o (List.mem_of_getElem? ho)
            have hlk : OracleCircuit.lookup (base ++ res) o = OracleCircuit.lookup base o := by
              dsimp only [OracleCircuit.lookup]; rw [List.getElem?_append_left holt]
            cases hob : OracleCircuit.lookup base o <;>
              simp [TC0GateOp.eval, hlk, hob]
  | neg s =>
      have hs := decide_eq_true_eq.mp hg
      dsimp only [remapTC0Gate, TC0GateOp.eval, OracleCircuit.lookup]
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]
  | maj srcs =>
      simp only [TC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hg
      dsimp only [remapTC0Gate, TC0GateOp.eval]
      rw [List.length_map, filter_map_add_lookup base res base.length rfl srcs hg]
  | ltf srcs ws th =>
      simp only [TC0GateOp.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hg
      dsimp only [remapTC0Gate, TC0GateOp.eval]
      rw [ltfWireSum_map_add_lookup base res base.length rfl srcs ws hg.2]

/-- Correctness, depth, weight, and size bounds for `composeTC0`: depth is bounded by
`d₁ + 1 + d₂`, size by `cs.length * S₁ + S₂`, and weight by `max W₁ W₂`. -/
theorem composeTC0_spec (C₂ : TC0Circuit) (n : Nat) (cs : List TC0Circuit)
    (d₁ W₁ S₁ d₂ W₂ S₂ : Nat)
    (hC₂_wf : C₂.WellFormed) (hC₂_vc : C₂.varCount = n + cs.length)
    (hC₂_dep : C₂.depth ≤ d₂) (hC₂_sz : C₂.gates.length ≤ S₂) (hC₂_wt : C₂.maxAbsWeight ≤ W₂)
    (hcs_wf : ∀ C ∈ cs, C.WellFormed) (hcs_vc : ∀ C ∈ cs, C.varCount = n)
    (hcs_dep : ∀ C ∈ cs, C.depth ≤ d₁) (hcs_sz : ∀ C ∈ cs, C.gates.length ≤ S₁)
    (hcs_wt : ∀ C ∈ cs, C.maxAbsWeight ≤ W₁) :
    let comp := composeTC0 C₂ n cs
    comp.WellFormed ∧
    comp.varCount = n ∧
    comp.depth ≤ d₁ + 1 + d₂ ∧
    comp.gates.length ≤ cs.length * S₁ + S₂ ∧
    comp.maxAbsWeight ≤ max W₁ W₂ ∧
    ∀ x : Word, x.length = n → comp.eval x = C₂.eval (x ++ cs.map (·.eval x)) := by
  dsimp only [composeTC0]
  obtain ⟨hlen_o, hval1, hout1, hdep1, hwt1, hsz1, hev1⟩ := concatTC0_spec n cs hcs_wf hcs_vc
  set pre := concatTC0 cs
  have hvc2' : C₂.varCount = n + pre.2.length := hC₂_vc.trans (congrArg (n + ·) hlen_o.symm)
  have hwf_comp : (TC0Circuit.mk n
      (pre.1 ++ C₂.gates.map (remapTC0Gate n pre.2 pre.1.length))
      (pre.1.length + C₂.output)).WellFormed := by
    refine ⟨by simp; exact hC₂_wf.1, fun ⟨i, hi⟩ => ?_⟩
    simp only [List.length_append, List.length_map] at hi
    rcases Nat.lt_or_ge i pre.1.length with hlt | hge
    · rw [List.getElem_append_left hlt]; exact hval1 ⟨i, hlt⟩
    · have hk : i - pre.1.length < C₂.gates.length := by omega
      rw [List.getElem_append_right hge, List.getElem_map]
      have hvr := tc0GateOp_valid_remap hout1 (C₂.gates[i - pre.1.length]'hk)
        (hvc2' ▸ hC₂_wf.2 ⟨i - pre.1.length, hk⟩)
      rwa [show pre.1.length + (i - pre.1.length) = i by omega] at hvr
  have hdep1_le : (tc0Depths pre.1).foldl max 0 ≤ d₁ :=
    Nat.le_trans hdep1 (foldl_max_le_of_mem _ 0 (Nat.zero_le _) fun d hd => by
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hd; exact hcs_dep C hC)
  have hwt1_le : pre.1.foldl (fun acc g => max acc (gateAbsWeight g)) 0 ≤ W₁ :=
    Nat.le_trans hwt1 (foldl_max_le_of_mem _ 0 (Nat.zero_le _) fun w hw => by
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hw; exact hcs_wt C hC)
  have hdep_comp : (composeTC0 C₂ n cs).depth ≤ d₁ + 1 + d₂ := by
    dsimp only [TC0Circuit.depth, composeTC0]
    have hpref : ∀ gs : List TC0GateOp,
        (∀ i : Fin gs.length, (gs[i.val]).valid (n + pre.2.length) i.val = true) →
        (tc0Depths (pre.1 ++ gs.map (remapTC0Gate n pre.2 pre.1.length))).length =
          pre.1.length + gs.length ∧
        ∀ j : Nat, j < gs.length →
          (tc0Depths (pre.1 ++ gs.map (remapTC0Gate n pre.2 pre.1.length))).getD
            (pre.1.length + j) 0 ≤ d₁ + 1 + (tc0Depths gs).getD j 0 := by
      intro gs
      induction gs using List.reverseRecOn with
      | nil => intro _; simp [tc0Depths_length_loc]
      | append_singleton gs g ih =>
          intro hval
          have hval_gs : ∀ i : Fin gs.length, (gs[i.val]).valid (n + pre.2.length) i.val = true :=
            fun ⟨i, hi⟩ => by simpa [List.getElem_append_left hi] using hval ⟨i, by simp; omega⟩
          have hval_g : g.valid (n + pre.2.length) gs.length = true := by
            simpa using hval ⟨gs.length, by simp⟩
          obtain ⟨ih_l, ih_d⟩ := ih hval_gs
          simp only [List.map_append, List.map_cons, List.map_nil, ← List.append_assoc]
          have hlast : ∀ (l : List TC0GateOp) (x : TC0GateOp),
              tc0Depths (l ++ [x]) = tc0Depths l ++ [tc0GateDepth (tc0Depths l) x] := fun _ _ => by
            dsimp only [tc0Depths]; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hL2 := hlast (pre.1 ++ gs.map (remapTC0Gate n pre.2 pre.1.length))
            (remapTC0Gate n pre.2 pre.1.length g)
          have hR2 := hlast gs g
          simp only [hL2, hR2]
          refine ⟨by simp [ih_l]; omega, fun j hj => ?_⟩
          simp only [List.length_append, List.length_singleton] at hj
          rcases Nat.lt_or_ge j gs.length with hjlt | hjeq
          · have hj1 : pre.1.length + j <
                (tc0Depths (pre.1 ++ gs.map (remapTC0Gate n pre.2 pre.1.length))).length := by
              rw [ih_l]; omega
            have hj2 : j < (tc0Depths gs).length := by rw [tc0Depths_length_loc]; exact hjlt
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_append_left hj1, List.getElem?_append_left hj2,
              ← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD]
            exact ih_d j hjlt
          · have hje : j = gs.length := by omega
            subst hje
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [ih_l]), ih_l,
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by rw [tc0Depths_length_loc]),
              tc0Depths_length_loc, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            set dsL := tc0Depths (pre.1 ++ gs.map (remapTC0Gate n pre.2 pre.1.length))
            have hds1 : ∀ u < pre.1.length, dsL.getD u 0 ≤ d₁ := fun u hu => by
              obtain ⟨sfx, hsfx⟩ := tc0Depths_append_prefix pre.1
                (gs.map (remapTC0Gate n pre.2 pre.1.length))
              have hlen1 : (tc0Depths pre.1).length = pre.1.length := tc0Depths_length_loc pre.1
              have hpre_u : dsL.getD u 0 = (tc0Depths pre.1).getD u 0 := by
                dsimp only [dsL]; rw [hsfx]
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen1]; exact hu),
                  ← List.getD_eq_getElem?_getD]
              rw [hpre_u, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen1 ▸ hu),
                Option.getD_some]
              exact Nat.le_trans (tc0Depths_mem_le_depth pre.1 (List.getElem_mem _)) hdep1_le
            cases g with
            | const _ => simp [tc0GateDepth, remapTC0Gate]
            | input idx =>
                dsimp only [remapTC0Gate]
                split_ifs with hlt
                · simp [tc0GateDepth]
                · cases ho : pre.2[idx - n]? with
                  | none => simp [tc0GateDepth]
                  | some o =>
                      have holt := hout1 o (List.mem_of_getElem? ho)
                      have hdo := hds1 o holt
                      simp only [tc0GateDepth, List.foldl_cons, List.foldl_nil]
                      omega
            | neg s =>
                have hs : s < gs.length := decide_eq_true_eq.mp hval_g
                have hds := ih_d s hs
                dsimp only [remapTC0Gate, tc0GateDepth]
                rw [Nat.add_comm s pre.1.length]
                omega
            | maj srcs =>
                have hsrcs : ∀ s ∈ srcs, s < gs.length := by
                  simp only [TC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hval_g
                  exact hval_g
                dsimp only [remapTC0Gate, tc0GateDepth]
                have hfold : ∀ (l : List Nat) (a b : Nat),
                    a ≤ d₁ + 1 + b → (∀ s ∈ l, s < gs.length) →
                    (l.map (· + pre.1.length)).foldl (fun acc u => max acc (dsL.getD u 0)) a ≤
                      d₁ + 1 + l.foldl (fun acc s => max acc ((tc0Depths gs).getD s 0)) b := by
                  intro l; induction l with
                  | nil => intro a b hab _; exact hab
                  | cons s l ihf =>
                      intro a b hab hl
                      have hs := ih_d s (hl s List.mem_cons_self)
                      rw [List.map_cons, List.foldl_cons, List.foldl_cons, Nat.add_comm s pre.1.length]
                      exact ihf _ _ (by omega) fun r hr => hl r (List.mem_cons_of_mem _ hr)
                have hres := hfold srcs 0 0 (Nat.zero_le _) hsrcs
                omega
            | ltf srcs ws th =>
                have hsrcs : ∀ s ∈ srcs, s < gs.length := by
                  simp only [TC0GateOp.valid, Bool.and_eq_true, List.all_eq_true,
                    decide_eq_true_eq] at hval_g
                  exact hval_g.2
                dsimp only [remapTC0Gate, tc0GateDepth]
                have hfold : ∀ (l : List Nat) (a b : Nat),
                    a ≤ d₁ + 1 + b → (∀ s ∈ l, s < gs.length) →
                    (l.map (· + pre.1.length)).foldl (fun acc u => max acc (dsL.getD u 0)) a ≤
                      d₁ + 1 + l.foldl (fun acc s => max acc ((tc0Depths gs).getD s 0)) b := by
                  intro l; induction l with
                  | nil => intro a b hab _; exact hab
                  | cons s l ihf =>
                      intro a b hab hl
                      have hs := ih_d s (hl s List.mem_cons_self)
                      rw [List.map_cons, List.foldl_cons, List.foldl_cons, Nat.add_comm s pre.1.length]
                      exact ihf _ _ (by omega) fun r hr => hl r (List.mem_cons_of_mem _ hr)
                have hres := hfold srcs 0 0 (Nat.zero_le _) hsrcs
                omega
    have hvalid2 : ∀ i : Fin C₂.gates.length, (C₂.gates[i.val]).valid (n + pre.2.length) i.val = true :=
      fun i => hvc2' ▸ hC₂_wf.2 i
    obtain ⟨hlen_f, hget_f⟩ := hpref C₂.gates hvalid2
    obtain ⟨sfx, hsfx⟩ := tc0Depths_append_prefix pre.1 (C₂.gates.map (remapTC0Gate n pre.2 pre.1.length))
    refine foldl_max_le_of_mem _ 0 (Nat.zero_le _) fun d hd => ?_
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hd
    have hidx' : idx < pre.1.length + C₂.gates.length := hlen_f ▸ hidx
    rcases Nat.lt_or_ge idx pre.1.length with hlt | hge
    · have hlen1 : (tc0Depths pre.1).length = pre.1.length := tc0Depths_length_loc pre.1
      let dsAll := tc0Depths (pre.1 ++ C₂.gates.map (remapTC0Gate n pre.2 pre.1.length))
      let ds1 := tc0Depths pre.1
      have hds_eq : dsAll[idx]'hidx = ds1[idx]'(hlen1 ▸ hlt) := by
        dsimp only [dsAll, ds1]
        simp_rw [hsfx] at hidx ⊢
        exact List.getElem_append_left (hlen1 ▸ hlt)
      rw [hds_eq]
      exact Nat.le_trans (Nat.le_trans (tc0Depths_mem_le_depth pre.1 (List.getElem_mem _)) hdep1_le)
        (by omega)
    · have hlt2 : idx - pre.1.length < C₂.gates.length := by omega
      have hlen2 : (tc0Depths C₂.gates).length = C₂.gates.length := tc0Depths_length_loc C₂.gates
      let ds2 := tc0Depths C₂.gates
      have hgd := hget_f (idx - pre.1.length) hlt2
      rw [show pre.1.length + (idx - pre.1.length) = idx by omega] at hgd
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some] at hgd
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen2 ▸ hlt2), Option.getD_some] at hgd
      have hd2 : ds2[idx - pre.1.length]'(hlen2 ▸ hlt2) ≤ d₂ :=
        Nat.le_trans (tc0Depths_mem_le_depth C₂.gates (List.getElem_mem _)) hC₂_dep
      dsimp only [ds2] at hd2
      exact Nat.le_trans hgd (Nat.add_le_add_left hd2 _)
  have hsz_comp : (composeTC0 C₂ n cs).gates.length ≤ cs.length * S₁ + S₂ := by
    dsimp only [composeTC0]
    rw [List.length_append, List.length_map, hsz1]
    have hsum1 := foldl_add_le_of_all (fun C => C.gates.length) S₁ cs hcs_sz
    omega
  have hwt_comp : (composeTC0 C₂ n cs).maxAbsWeight ≤ max W₁ W₂ := by
    rw [tc0MaxAbsWeight_eq_foldl]
    dsimp only [composeTC0]
    rw [tc0MaxAbsWeight_le_iff]
    intro g hg
    rcases List.mem_append.mp hg with h1 | h2
    · exact Nat.le_trans ((tc0MaxAbsWeight_le_iff pre.1 _).mp hwt1_le g h1) (Nat.le_max_left _ _)
    · obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp h2
      have hgw : gateAbsWeight (remapTC0Gate n pre.2 pre.1.length g0) ≤ gateAbsWeight g0 := by
        cases g0 with
        | const _ | neg _ | maj _ => exact le_rfl
        | input idx =>
            dsimp only [remapTC0Gate]
            split_ifs
            · exact le_rfl
            · cases pre.2[idx - n]? <;> exact le_rfl
        | ltf _ _ _ => exact le_rfl
      have hgw2 : gateAbsWeight g0 ≤ W₂ :=
        Nat.le_trans ((tc0MaxAbsWeight_le_iff C₂.gates C₂.maxAbsWeight).mp (by
          rw [tc0MaxAbsWeight_eq_foldl]) g0 hg0) hC₂_wt
      exact Nat.le_trans (Nat.le_trans hgw hgw2) (Nat.le_max_right _ _)
  refine ⟨hwf_comp, rfl, hdep_comp, hsz_comp, hwt_comp, fun x hx => ?_⟩
  dsimp only [TC0Circuit.eval, composeTC0]
  have hsplit_ev :
      tc0EvalGates x (pre.1 ++ C₂.gates.map (remapTC0Gate n pre.2 pre.1.length)) [] =
        tc0EvalGates x (C₂.gates.map (remapTC0Gate n pre.2 pre.1.length)) (tc0EvalGates x pre.1 []) := by
    dsimp only [tc0EvalGates]; rw [List.foldl_append]
  rw [hsplit_ev]
  have hev_full : ∀ gs : List TC0GateOp,
      (∀ i : Fin gs.length, (gs[i.val]).valid (n + pre.2.length) i.val = true) →
      tc0EvalGates x (gs.map (remapTC0Gate n pre.2 pre.1.length)) (tc0EvalGates x pre.1 []) =
        tc0EvalGates x pre.1 [] ++ tc0EvalGates (x ++ cs.map (·.eval x)) gs [] := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil => intro _; simp [tc0EvalGates]
    | append_singleton gs g ih =>
        intro hval
        have hval_gs : ∀ i : Fin gs.length, (gs[i.val]).valid (n + pre.2.length) i.val = true :=
          fun ⟨i, hi⟩ => by simpa [List.getElem_append_left hi] using hval ⟨i, by simp; omega⟩
        have hval_g : g.valid (n + pre.2.length) gs.length = true := by
          simpa using hval ⟨gs.length, by simp⟩
        have hlen_base : (tc0EvalGates x pre.1 []).length = pre.1.length := by
          rw [tc0EvalGates_length_loc]; simp
        have hlen_res : (tc0EvalGates (x ++ cs.map (·.eval x)) gs []).length = gs.length := by
          rw [tc0EvalGates_length_loc]; simp
        simp only [List.map_append, List.map_cons, List.map_nil]
        dsimp only [tc0EvalGates]
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
        change tc0EvalGates x (gs.map (remapTC0Gate n pre.2 pre.1.length)) (tc0EvalGates x pre.1 []) ++
            [(remapTC0Gate n pre.2 pre.1.length g).eval x
              (tc0EvalGates x (gs.map (remapTC0Gate n pre.2 pre.1.length)) (tc0EvalGates x pre.1 []))] =
          tc0EvalGates x pre.1 [] ++ (tc0EvalGates (x ++ cs.map (·.eval x)) gs [] ++
            [g.eval (x ++ cs.map (·.eval x)) (tc0EvalGates (x ++ cs.map (·.eval x)) gs [])])
        rw [ih hval_gs, List.append_assoc]
        refine congrArg
          (fun b => tc0EvalGates x pre.1 [] ++ (tc0EvalGates (x ++ cs.map (·.eval x)) gs [] ++ [b]))
          ?_
        have houts' : ∀ o ∈ pre.2, o < (tc0EvalGates x pre.1 []).length := fun o ho => by
          rw [hlen_base]; exact hout1 o ho
        have hx₂ : ∀ idx < n + pre.2.length,
            OracleCircuit.lookup (x ++ cs.map (·.eval x)) idx =
              if idx < n then OracleCircuit.lookup x idx
              else match pre.2[idx - n]? with
                | some o => OracleCircuit.lookup (tc0EvalGates x pre.1 []) o
                | none => false := by
          intro idx hidx
          dsimp only [OracleCircuit.lookup]
          split_ifs with hlt
          · rw [List.getElem?_append_left (by omega)]
          · have hjl : idx - n < cs.length := by omega
            have hj2 : idx - n < pre.2.length := hlen_o ▸ hjl
            rw [List.getElem?_eq_getElem hj2]
            have hget_o : pre.2[idx - n]'hj2 = pre.2.getD (idx - n) 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2, Option.getD_some]
            rw [hget_o]
            dsimp only [OracleCircuit.lookup]
            have he1 := hev1 x (idx - n) hjl
            dsimp only [OracleCircuit.lookup] at he1
            rw [he1, List.getElem?_append_right (by omega), hx, List.getElem?_map,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl, Option.getD_some,
              Option.map_some, Option.getD_some]
        have hgr := tc0GateOp_eval_remap x (tc0EvalGates x pre.1 [])
          (tc0EvalGates (x ++ cs.map (·.eval x)) gs []) houts' (x ++ cs.map (·.eval x)) hx₂ g
          (hlen_res ▸ hval_g)
        rw [hlen_base] at hgr
        exact hgr
  rw [hev_full C₂.gates (fun i => hvc2' ▸ hC₂_wf.2 i)]
  have hlen_base : (tc0EvalGates x pre.1 []).length = pre.1.length := by
    rw [tc0EvalGates_length_loc]; simp
  dsimp only [OracleCircuit.lookup]
  rw [List.getElem?_append_right (by omega), hlen_base, Nat.add_sub_cancel_left]
  rfl

/-- Threshold multiplexer `(cond ∧ C₁) ∨ (¬cond ∧ C₂)` on `n`-input `TC0Circuit`s. -/
def tc0Mux (n : Nat) (cond C₁ C₂ : TC0Circuit) : TC0Circuit :=
  let pre := concatTC0 [cond, C₁, C₂]
  let oc := pre.2.getD 0 0
  let o1 := pre.2.getD 1 0
  let o2 := pre.2.getD 2 0
  let m := pre.1.length
  { varCount := n
    gates := pre.1 ++ [.neg oc, .ltf [oc, o1] [1, 1] 2, .ltf [m, o2] [1, 1] 2,
      .ltf [m + 1, m + 2] [1, 1] 1]
    output := m + 3 }

/-- Exact specification of `tc0Mux`: preserves well-formedness, increases depth by at most `2`,
bounds size and weight, and computes `if cond.eval x then C₁.eval x else C₂.eval x`. -/
theorem tc0Mux_spec (n : Nat) (cond C₁ C₂ : TC0Circuit) (d W S : Nat)
    (hc_wf : cond.WellFormed) (h1_wf : C₁.WellFormed) (h2_wf : C₂.WellFormed)
    (hc_vc : cond.varCount = n) (h1_vc : C₁.varCount = n) (h2_vc : C₂.varCount = n)
    (hdep : cond.depth ≤ d ∧ C₁.depth ≤ d ∧ C₂.depth ≤ d)
    (hsz : cond.gates.length ≤ S ∧ C₁.gates.length ≤ S ∧ C₂.gates.length ≤ S)
    (hwt : cond.maxAbsWeight ≤ W ∧ C₁.maxAbsWeight ≤ W ∧ C₂.maxAbsWeight ≤ W) :
    let mux := tc0Mux n cond C₁ C₂
    mux.WellFormed ∧
    mux.varCount = n ∧
    mux.depth ≤ d + 2 ∧
    mux.gates.length ≤ 3 * S + 4 ∧
    mux.maxAbsWeight ≤ max 1 W ∧
    ∀ x : Word, mux.eval x = if cond.eval x then C₁.eval x else C₂.eval x := by
  let cs := [cond, C₁, C₂]
  have hwf_cs : ∀ C ∈ cs, C.WellFormed := fun C hC => by
    simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl <;> assumption
  have hvc_cs : ∀ C ∈ cs, C.varCount = n := fun C hC => by
    simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl <;> assumption
  obtain ⟨hlen_o, hval, hout, hdep_p, hwt_p, hsz_p, hev_p⟩ := concatTC0_spec n cs hwf_cs hvc_cs
  set pre := concatTC0 cs
  set m := pre.1.length
  set oc := pre.2.getD 0 0
  set o1 := pre.2.getD 1 0
  set o2 := pre.2.getD 2 0
  have hlen_o3 : pre.2.length = 3 := hlen_o.trans (by simp [cs])
  have hoc : oc < m := hout oc (by
    dsimp only [oc]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact List.getElem_mem _)
  have ho1 : o1 < m := hout o1 (by
    dsimp only [o1]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact List.getElem_mem _)
  have ho2 : o2 < m := hout o2 (by
    dsimp only [o2]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact List.getElem_mem _)
  let tail : List TC0GateOp :=
    [.neg oc, .ltf [oc, o1] [1, 1] 2, .ltf [m, o2] [1, 1] 2, .ltf [m + 1, m + 2] [1, 1] 1]
  have hwf_m : (TC0Circuit.mk n (pre.1 ++ tail) (m + 3)).WellFormed := by
    refine ⟨by simp [m, tail], fun ⟨i, hi⟩ => ?_⟩
    have hi0 : i < (pre.1 ++ tail).length := hi
    simp only [tail, List.length_append, List.length_cons, List.length_nil] at hi0
    rcases Nat.lt_or_ge i m with hlt | hge
    · rw [List.getElem_append_left hlt]; exact hval ⟨i, hlt⟩
    · have hk : i - m < 4 := by omega
      rw [List.getElem_append_right hge]
      have htail_val : ∀ (k : Nat) (hk : k < 4), (tail[k]'hk).valid n (m + k) = true := by
        intro k hk'
        match k, hk' with
        | 0, _ => simp [tail, TC0GateOp.valid]; omega
        | 1, _ => simp [tail, TC0GateOp.valid]; omega
        | 2, _ => simp [tail, TC0GateOp.valid]; omega
        | 3, _ => simp [tail, TC0GateOp.valid]
      have htk := htail_val (i - m) hk
      rwa [show m + (i - m) = i by omega] at htk
  have hdep_pre : (tc0Depths pre.1).foldl max 0 ≤ d :=
    Nat.le_trans hdep_p (foldl_max_le_of_mem _ 0 (Nat.zero_le _) fun x hx => by
      simp only [cs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> [exact hdep.1; exact hdep.2.1; exact hdep.2.2])
  have hdep_m : (tc0Mux n cond C₁ C₂).depth ≤ d + 2 := by
    dsimp only [TC0Circuit.depth, tc0Mux]
    change (tc0Depths (pre.1 ++ tail)).foldl max 0 ≤ d + 2
    have hlast : ∀ (l : List TC0GateOp) (x : TC0GateOp),
        tc0Depths (l ++ [x]) = tc0Depths l ++ [tc0GateDepth (tc0Depths l) x] := fun _ _ => by
      dsimp only [tc0Depths]; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    let d0 := tc0Depths pre.1
    have hd0_len : d0.length = m := tc0Depths_length_loc pre.1
    have hd0_mem : ∀ u < m, d0.getD u 0 ≤ d := fun u hu => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hd0_len ▸ hu), Option.getD_some]
      exact Nat.le_trans (tc0Depths_mem_le_depth pre.1 (List.getElem_mem _)) hdep_pre
    have g0 := hlast pre.1 (.neg oc)
    let gs1 := pre.1 ++ [.neg oc]
    have g1 := hlast gs1 (.ltf [oc, o1] [1, 1] 2)
    let gs2 := gs1 ++ [.ltf [oc, o1] [1, 1] 2]
    have g2 := hlast gs2 (.ltf [m, o2] [1, 1] 2)
    let gs3 := gs2 ++ [.ltf [m, o2] [1, 1] 2]
    have g3 := hlast gs3 (.ltf [m + 1, m + 2] [1, 1] 1)
    have hassoc : pre.1 ++ tail = gs3 ++ [.ltf [m + 1, m + 2] [1, 1] 1] := by
      simp [gs3, gs2, gs1, tail, List.append_assoc]
    rw [hassoc, g3, g2, g1, g0]
    have d_neg : tc0GateDepth d0 (.neg oc) ≤ d := by
      dsimp only [tc0GateDepth]; exact hd0_mem oc hoc
    have d_a1 : tc0GateDepth (d0 ++ [tc0GateDepth d0 (.neg oc)]) (.ltf [oc, o1] [1, 1] 2) ≤ d + 1 := by
      let ds1 := d0 ++ [tc0GateDepth d0 (.neg oc)]
      have h1_oc : ds1.getD oc 0 = d0.getD oc 0 := by
        dsimp only [ds1]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
      have h1_o1 : ds1.getD o1 0 = d0.getD o1 0 := by
        dsimp only [ds1]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
      change 1 + ([oc, o1].foldl (fun acc s => max acc (ds1.getD s 0)) 0) ≤ d + 1
      rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, h1_oc, h1_o1]
      have := hd0_mem oc hoc; have := hd0_mem o1 ho1; omega
    have d_a2 : tc0GateDepth (d0 ++ [tc0GateDepth d0 (.neg oc)] ++
        [tc0GateDepth (d0 ++ [tc0GateDepth d0 (.neg oc)]) (.ltf [oc, o1] [1, 1] 2)])
        (.ltf [m, o2] [1, 1] 2) ≤ d + 1 := by
      let ds2 := d0 ++ [tc0GateDepth d0 (.neg oc)] ++
        [tc0GateDepth (d0 ++ [tc0GateDepth d0 (.neg oc)]) (.ltf [oc, o1] [1, 1] 2)]
      have hm_eq : ds2.getD m 0 = tc0GateDepth d0 (.neg oc) := by
        dsimp only [ds2]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hd0_len]),
          List.getElem?_append_right (by simp [hd0_len]), hd0_len, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
      have ho2_eq : ds2.getD o2 0 = d0.getD o2 0 := by
        dsimp only [ds2]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hd0_len]; omega),
          List.getElem?_append_left (by simp [hd0_len]; omega), ← List.getD_eq_getElem?_getD]
      change 1 + ([m, o2].foldl (fun acc s => max acc (ds2.getD s 0)) 0) ≤ d + 1
      rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, hm_eq, ho2_eq]
      have := hd0_mem o2 ho2; omega
    refine foldl_max_le_of_mem _ 0 (Nat.zero_le _) fun v hv => ?_
    simp only [List.mem_append, List.mem_singleton] at hv
    rcases hv with (((h1 | rfl) | rfl) | rfl) | rfl
    · exact Nat.le_trans (tc0Depths_mem_le_depth pre.1 h1) (by omega)
    · exact Nat.le_trans d_neg (by omega)
    · exact Nat.le_trans d_a1 (by omega)
    · exact Nat.le_trans d_a2 (by omega)
    · set ds3 := d0 ++ [tc0GateDepth d0 (.neg oc)] ++
        [tc0GateDepth (d0 ++ [tc0GateDepth d0 (.neg oc)]) (.ltf [oc, o1] [1, 1] 2)] ++
        [tc0GateDepth (d0 ++ [tc0GateDepth d0 (.neg oc)] ++
          [tc0GateDepth (d0 ++ [tc0GateDepth d0 (.neg oc)]) (.ltf [oc, o1] [1, 1] 2)])
          (.ltf [m, o2] [1, 1] 2)]
      have h1 : ds3.getD (m + 1) 0 =
          tc0GateDepth (d0 ++ [tc0GateDepth d0 (.neg oc)]) (.ltf [oc, o1] [1, 1] 2) := by
        dsimp only [ds3]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hd0_len]),
          List.getElem?_append_right (by simp [hd0_len]), List.length_append,
          List.length_singleton, hd0_len, show m + 1 - (m + 1) = 0 by omega,
          List.getElem?_cons_zero, Option.getD_some]
      have h2 : ds3.getD (m + 2) 0 = tc0GateDepth (d0 ++ [tc0GateDepth d0 (.neg oc)] ++
          [tc0GateDepth (d0 ++ [tc0GateDepth d0 (.neg oc)]) (.ltf [oc, o1] [1, 1] 2)])
          (.ltf [m, o2] [1, 1] 2) := by
        dsimp only [ds3]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hd0_len]),
          List.length_append, List.length_append, List.length_singleton, List.length_singleton,
          hd0_len, show m + 2 - (m + 1 + 1) = 0 by omega, List.getElem?_cons_zero, Option.getD_some]
      change 1 + ([m + 1, m + 2].foldl (fun acc s => max acc (ds3.getD s 0)) 0) ≤ d + 2
      rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, h1, h2]
      omega
  have hsz_m : (tc0Mux n cond C₁ C₂).gates.length ≤ 3 * S + 4 := by
    dsimp only [tc0Mux]
    rw [List.length_append]
    simp only [List.length_cons, List.length_nil]
    change m + 4 ≤ 3 * S + 4
    rw [hsz_p]
    have hsum : ([cond, C₁, C₂].map (fun C => C.gates.length)).foldl (· + ·) 0 =
        cond.gates.length + C₁.gates.length + C₂.gates.length := by
      simp [Nat.add_assoc]
    change (cs.map (fun C => C.gates.length)).foldl (· + ·) 0 + 4 ≤ 3 * S + 4
    rw [show cs = [cond, C₁, C₂] from rfl, hsum]
    omega
  have hwt_m : (tc0Mux n cond C₁ C₂).maxAbsWeight ≤ max 1 W := by
    rw [tc0MaxAbsWeight_eq_foldl]
    dsimp only [tc0Mux]
    rw [tc0MaxAbsWeight_le_iff]
    intro g hg
    rcases List.mem_append.mp hg with h1 | h2
    · have hwt_pre : pre.1.foldl (fun acc g => max acc (gateAbsWeight g)) 0 ≤ W :=
        Nat.le_trans hwt_p (foldl_max_le_of_mem _ 0 (Nat.zero_le _) fun w hw => by
          simp only [cs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hw
          rcases hw with rfl | rfl | rfl <;> [exact hwt.1; exact hwt.2.1; exact hwt.2.2])
      exact Nat.le_trans ((tc0MaxAbsWeight_le_iff pre.1 _).mp hwt_pre g h1) (Nat.le_max_right _ _)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl | rfl | rfl <;> simp [gateAbsWeight]
  refine ⟨hwf_m, rfl, hdep_m, hsz_m, hwt_m, fun x => ?_⟩
  dsimp only [TC0Circuit.eval, tc0Mux, tc0EvalGates]
  rw [List.foldl_append]
  set base := tc0EvalGates x pre.1 []
  have hbase_len : base.length = m := by dsimp only [base]; rw [tc0EvalGates_length_loc]; simp [m]
  have hbc : OracleCircuit.lookup base oc = cond.eval x := by simpa [base, oc, cs] using hev_p x 0 (by simp [cs])
  have hb1 : OracleCircuit.lookup base o1 = C₁.eval x := by simpa [base, o1, cs] using hev_p x 1 (by simp [cs])
  have hb2 : OracleCircuit.lookup base o2 = C₂.eval x := by simpa [base, o2, cs] using hev_p x 2 (by simp [cs])
  have hstep : ∀ (acc : Word) (g : TC0GateOp),
      List.foldl (fun acc g => acc ++ [g.eval x acc]) acc [g] = acc ++ [g.eval x acc] := fun _ _ => rfl
  rw [show ([.neg oc, .ltf [oc, o1] [1, 1] 2, .ltf [m, o2] [1, 1] 2, .ltf [m + 1, m + 2] [1, 1] 1] :
      List TC0GateOp) =
      ([.neg oc] ++ [.ltf [oc, o1] [1, 1] 2] ++ [.ltf [m, o2] [1, 1] 2] ++
        [.ltf [m + 1, m + 2] [1, 1] 1]) by rfl]
  rw [List.foldl_append, List.foldl_append, List.foldl_append, hstep, hstep, hstep, hstep]
  set v0 := (TC0GateOp.neg oc).eval x base
  set b1 := base ++ [v0]
  set v1 := (TC0GateOp.ltf [oc, o1] [1, 1] 2).eval x b1
  set b2 := b1 ++ [v1]
  set v2 := (TC0GateOp.ltf [m, o2] [1, 1] 2).eval x b2
  set b3 := b2 ++ [v2]
  set v3 := (TC0GateOp.ltf [m + 1, m + 2] [1, 1] 1).eval x b3
  have hv0 : v0 = !(cond.eval x) := by dsimp only [v0, TC0GateOp.eval]; rw [hbc]
  have hlk_b1 : ∀ u < m, OracleCircuit.lookup b1 u = OracleCircuit.lookup base u := fun u hu => by
    dsimp only [OracleCircuit.lookup, b1]; rw [List.getElem?_append_left (hbase_len ▸ hu)]
  have hv1 : v1 = (cond.eval x && C₁.eval x) := by
    dsimp only [v1, TC0GateOp.eval, ltfWireSum, intSum]
    simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil,
      hlk_b1 oc hoc, hlk_b1 o1 ho1, hbc, hb1]
    cases cond.eval x <;> cases C₁.eval x <;> decide
  have hlk_b2_m : OracleCircuit.lookup b2 m = v0 := by
    dsimp only [OracleCircuit.lookup, b2, b1]
    rw [List.getElem?_append_left (by simp [hbase_len]), List.getElem?_append_right (by omega),
      hbase_len, Nat.sub_self]; rfl
  have hlk_b2_o2 : OracleCircuit.lookup b2 o2 = C₂.eval x := by
    dsimp only [OracleCircuit.lookup, b2, b1]
    rw [List.getElem?_append_left (by simp [hbase_len]; omega),
      List.getElem?_append_left (hbase_len ▸ ho2)]; exact hb2
  have hv2 : v2 = (!(cond.eval x) && C₂.eval x) := by
    dsimp only [v2, TC0GateOp.eval, ltfWireSum, intSum]
    simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil,
      hlk_b2_m, hlk_b2_o2, hv0]
    cases cond.eval x <;> cases C₂.eval x <;> decide
  have hlk_b3_1 : OracleCircuit.lookup b3 (m + 1) = v1 := by
    dsimp only [OracleCircuit.lookup, b3, b2, b1]
    rw [List.getElem?_append_left (by simp [hbase_len]),
      List.getElem?_append_right (by simp [hbase_len]), List.length_append, List.length_singleton,
      hbase_len, show m + 1 - (m + 1) = 0 by omega]; rfl
  have hlk_b3_2 : OracleCircuit.lookup b3 (m + 2) = v2 := by
    dsimp only [OracleCircuit.lookup, b3, b2, b1]
    rw [List.getElem?_append_right (by simp [hbase_len]), List.length_append, List.length_append,
      List.length_singleton, List.length_singleton, hbase_len,
      show m + 2 - (m + 1 + 1) = 0 by omega]; rfl
  have hv3 : v3 = if cond.eval x then C₁.eval x else C₂.eval x := by
    dsimp only [v3, TC0GateOp.eval, ltfWireSum, intSum]
    simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil,
      hlk_b3_1, hlk_b3_2, hv1, hv2]
    cases cond.eval x <;> cases C₁.eval x <;> cases C₂.eval x <;> decide
  have hfin : OracleCircuit.lookup (b3 ++ [v3]) (m + 3) = v3 := by
    dsimp only [OracleCircuit.lookup, b3, b2, b1]
    rw [List.getElem?_append_right (by simp [hbase_len]), List.length_append, List.length_append,
      List.length_append, List.length_singleton, List.length_singleton, List.length_singleton,
      hbase_len, show m + 3 - (m + 1 + 1 + 1) = 0 by omega]; rfl
  exact hfin.trans hv3

/-- `oracleCircuitToBoolDAG C` evaluates identically to `evalPure C` on every `OracleCircuit.Circuit`,
even when `.oracle` gates are present (since `emptyOracle _ = false = BoolGateOp.const0`). -/
theorem oracleCircuitToBoolDAG_eval_any (C : OracleCircuit.Circuit) (hC : C.WellFormed) (x : Word) :
    (oracleCircuitToBoolDAG C).eval x = evalPure C x := by
  have hmap : ∀ (gs : List OracleCircuit.Gate) (acc : Word),
      evalBoolGates x (gs.map oracleGateToBool) acc =
        OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle x gs acc := by
    intro gs
    induction gs with
    | nil => intro _; rfl
    | cons g gs ih =>
        intro acc
        have hstep : (oracleGateToBool g).eval x acc =
            g.eval ConstructiveKarpLipton.emptyOracle x acc := by
          cases g <;> rfl
        simp only [List.map_cons, evalBoolGates, OracleCircuit.evalGates, hstep]
        exact ih _
  have hlen : (OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle x C.gates []).length =
      C.gates.length := by
    suffices h : ∀ (gs : List OracleCircuit.Gate) (acc : Word),
        (OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle x gs acc).length =
          acc.length + gs.length from by
      simpa using h C.gates []
    intro gs
    induction gs with
    | nil => intro acc; rfl
    | cons g gs ih =>
        intro acc
        dsimp only [OracleCircuit.evalGates]
        rw [ih, List.length_append, List.length_singleton, List.length_cons]
        omega
  have hlt := hC.1
  dsimp only [oracleCircuitToBoolDAG, BoolCircuitDAG.eval, BoolCircuitDAG.evalTrace,
    evalPure, OracleCircuit.evaluate]
  rw [evalBoolGates_append, hmap C.gates []]
  dsimp only [evalBoolGates, BoolGateOp.eval]
  simp only [List.length_append, List.length_map, List.length_singleton, Nat.add_sub_cancel]
  dsimp only [OracleCircuit.lookup]
  rw [List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some, Bool.and_self]

private theorem oracleGates_length_le_encodeGates :
    ∀ gs : List OracleCircuit.Gate, gs.length ≤ (OracleCircuit.encodeGates gs).length
  | [] => Nat.zero_le _
  | g :: gs => by
      have h1 : 1 ≤ (OracleCircuit.encodeGate g).length := by
        cases g <;> simp [OracleCircuit.encodeGate, OracleCircuit.unary]
      have h2 := oracleGates_length_le_encodeGates gs
      dsimp only [OracleCircuit.encodeGates] at h2 ⊢
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      omega

/-- Every well-formed `OracleCircuit.Circuit` has at most `(OracleCircuit.encode C).length` gates. -/
theorem oracleCircuit_gates_length_le_encode (C : OracleCircuit.Circuit) :
    C.gates.length ≤ (OracleCircuit.encode C).length := by
  have h := oracleGates_length_le_encodeGates C.gates
  dsimp only [OracleCircuit.encode]
  simp only [List.length_append]
  omega

/-- Compiles a `TC0Circuit` into a `BoolCircuitDAG` via `tc0ToOracleCircuit`. -/
def tc0CircuitToBoolDAG (C : TC0Circuit) : BoolCircuitDAG :=
  oracleCircuitToBoolDAG (tc0ToOracleCircuit C)

/-- Exact compilation specification for `tc0CircuitToBoolDAG`. -/
theorem tc0CircuitToBoolDAG_spec (C : TC0Circuit) (hC : C.WellFormed) :
    (tc0CircuitToBoolDAG C).WellFormed ∧
    (tc0CircuitToBoolDAG C).varCount = C.varCount ∧
    (tc0CircuitToBoolDAG C).gates.length ≤
      tc0CompiledBitBound C.varCount (tc0WireCount C) C.maxAbsWeight + 1 ∧
    ∀ x : Word, (tc0CircuitToBoolDAG C).eval x = C.eval x := by
  obtain ⟨hwf, hvc, henc, hev⟩ := tc0ToOracleCircuit_spec C hC
  have hdag_wf := oracleCircuitToBoolDAG_wellFormed (tc0ToOracleCircuit C) hwf
  have hdag_sz : (tc0CircuitToBoolDAG C).gates.length = (tc0ToOracleCircuit C).gates.length + 1 :=
    oracleCircuitToBoolDAG_size (tc0ToOracleCircuit C)
  have hG : (tc0ToOracleCircuit C).gates.length ≤
      tc0CompiledBitBound C.varCount (tc0WireCount C) C.maxAbsWeight :=
    Nat.le_trans (oracleCircuit_gates_length_le_encode (tc0ToOracleCircuit C)) henc
  exact ⟨hdag_wf, hvc, by omega, fun x =>
    (oracleCircuitToBoolDAG_eval_any _ hwf x).trans (hev x)⟩

/-- Input-wire substitution on an `NC1Formula` using `w : Nat → Bool ⊕ Nat`. -/
def substNC1 (w : Nat → Bool ⊕ Nat) : NC1Formula → NC1Formula
  | .const b => .const b
  | .input idx => match w idx with | .inl b => .const b | .inr j => .input j
  | .neg f => .neg (substNC1 w f)
  | .and f₁ f₂ => .and (substNC1 w f₁) (substNC1 w f₂)
  | .or f₁ f₂ => .or (substNC1 w f₁) (substNC1 w f₂)

/-- `substNC1` preserves `WellFormed M` whenever remapped wires lie `< M`. -/
theorem substNC1_wellFormed (w : Nat → Bool ⊕ Nat) {N M : Nat}
    (hw : ∀ idx < N, match w idx with | .inl _ => True | .inr j => j < M) :
    ∀ f : NC1Formula, f.WellFormed N → (substNC1 w f).WellFormed M
  | .const _, _ => rfl
  | .input idx, h => by
      have hidx : idx < N := decide_eq_true_eq.mp h
      have h' := hw idx hidx
      dsimp only [substNC1, NC1Formula.WellFormed, NC1Formula.valid]
      cases hwi : w idx with
      | inl _ => rfl
      | inr j => rw [hwi] at h'; exact decide_eq_true h'
  | .neg f, h => substNC1_wellFormed w hw f h
  | .and f₁ f₂, h | .or f₁ f₂, h => by
      dsimp only [substNC1, NC1Formula.WellFormed, NC1Formula.valid] at h ⊢
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨substNC1_wellFormed w hw f₁ h.1, substNC1_wellFormed w hw f₂ h.2⟩

/-- `substNC1` never increases `NC1Formula.depth`. -/
theorem substNC1_depth_le (w : Nat → Bool ⊕ Nat) :
    ∀ f : NC1Formula, (substNC1 w f).depth ≤ f.depth
  | .const _ => le_rfl
  | .input idx => by dsimp only [substNC1]; cases w idx <;> exact le_rfl
  | .neg f => substNC1_depth_le w f
  | .and f₁ f₂ | .or f₁ f₂ => by
      dsimp only [substNC1, NC1Formula.depth]
      exact Nat.add_le_add_left
        (Nat.max_le.mpr ⟨Nat.le_trans (substNC1_depth_le w f₁) (Nat.le_max_left _ _),
          Nat.le_trans (substNC1_depth_le w f₂) (Nat.le_max_right _ _)⟩) 1

/-- `substNC1` preserves `NC1Formula.size` identically. -/
theorem substNC1_size (w : Nat → Bool ⊕ Nat) :
    ∀ f : NC1Formula, (substNC1 w f).size = f.size
  | .const _ => rfl
  | .input idx => by dsimp only [substNC1]; cases w idx <;> rfl
  | .neg f => by dsimp only [substNC1, NC1Formula.size]; rw [substNC1_size w f]
  | .and f₁ f₂ | .or f₁ f₂ => by
      dsimp only [substNC1, NC1Formula.size]; rw [substNC1_size w f₁, substNC1_size w f₂]

/-- Semantic correctness of `substNC1` against remapped input word `x`. -/
theorem substNC1_eval (w : Nat → Bool ⊕ Nat) {N : Nat} (x z : Word)
    (hx : ∀ idx < N, OracleCircuit.lookup x idx =
      match w idx with | .inl b => b | .inr j => OracleCircuit.lookup z j) :
    ∀ f : NC1Formula, f.WellFormed N → (substNC1 w f).eval z = f.eval x
  | .const _, _ => rfl
  | .input idx, h => by
      have hidx : idx < N := decide_eq_true_eq.mp h
      have h' := hx idx hidx
      dsimp only [substNC1, NC1Formula.eval]
      rw [h']
      cases w idx <;> rfl
  | .neg f, h => by
      dsimp only [substNC1, NC1Formula.eval]; rw [substNC1_eval w x z hx f h]
  | .and f₁ f₂, h | .or f₁ f₂, h => by
      dsimp only [NC1Formula.WellFormed, NC1Formula.valid] at h
      simp only [Bool.and_eq_true] at h
      dsimp only [substNC1, NC1Formula.eval]
      rw [substNC1_eval w x z hx f₁ h.1, substNC1_eval w x z hx f₂ h.2]

/-- Prefix-constant restriction on `NC1Formula`: hardwires inputs `< k` to `z` and shifts `≥ k`. -/
def restrictNC1Prefix (k : Nat) (z : Word) (f : NC1Formula) : NC1Formula :=
  substNC1 (fun idx => if idx < k then .inl (OracleCircuit.lookup z idx) else .inr (idx - k)) f

/-- Well-formedness preservation for `restrictNC1Prefix`. -/
theorem restrictNC1Prefix_wellFormed (k N : Nat) (z : Word) (f : NC1Formula) (hf : f.WellFormed N) :
    (restrictNC1Prefix k z f).WellFormed (N - k) :=
  substNC1_wellFormed _ (fun idx hidx => by split_ifs <;> [trivial; omega]) f hf

/-- Exact semantic agreement for `restrictNC1Prefix` on `z ++ x` when `z.length = k`. -/
theorem restrictNC1Prefix_eval (k N : Nat) (z x : Word) (hz : z.length = k) (f : NC1Formula)
    (hf : f.WellFormed N) :
    (restrictNC1Prefix k z f).eval x = f.eval (z ++ x) := by
  refine substNC1_eval _ (z ++ x) x (fun idx _ => ?_) f hf
  dsimp only [OracleCircuit.lookup]
  split_ifs with hlt
  · rw [List.getElem?_append_left (by omega)]
  · rw [List.getElem?_append_right (by omega), hz]

/-- Fan-in-2 multiplexer `(cond ∧ t) ∨ (¬cond ∧ e)` over `NC1Formula`. -/
def nc1Mux (cond t e : NC1Formula) : NC1Formula :=
  .or (.and cond t) (.and (.neg cond) e)

/-- `nc1Mux` preserves `WellFormed n`. -/
theorem nc1Mux_wellFormed {n : Nat} {cond t e : NC1Formula}
    (hc : cond.WellFormed n) (ht : t.WellFormed n) (he : e.WellFormed n) :
    (nc1Mux cond t e).WellFormed n := by
  simp only [nc1Mux, NC1Formula.WellFormed, NC1Formula.valid, Bool.and_eq_true] at hc ht he ⊢
  exact ⟨⟨hc, ht⟩, ⟨hc, he⟩⟩

/-- Depth bound for `nc1Mux`: adds at most `2`. -/
theorem nc1Mux_depth_le (cond t e : NC1Formula) :
    (nc1Mux cond t e).depth ≤ max cond.depth (max t.depth e.depth) + 2 := by
  dsimp only [nc1Mux, NC1Formula.depth]; omega

/-- Size bound for `nc1Mux`. -/
theorem nc1Mux_size (cond t e : NC1Formula) :
    (nc1Mux cond t e).size = 2 * cond.size + t.size + e.size + 4 := by
  dsimp only [nc1Mux, NC1Formula.size]; omega

/-- Semantic correctness of `nc1Mux`. -/
theorem nc1Mux_eval (x : Word) (cond t e : NC1Formula) :
    (nc1Mux cond t e).eval x = if cond.eval x then t.eval x else e.eval x := by
  dsimp only [nc1Mux, NC1Formula.eval]
  cases cond.eval x <;> cases t.eval x <;> cases e.eval x <;> rfl

/-- Substitutes `NC1Formula`s `gs idx` for each input wire `.input idx` of `f`. -/
def composeNC1 (gs : Nat → NC1Formula) : NC1Formula → NC1Formula
  | .const b => .const b
  | .input idx => gs idx
  | .neg f => .neg (composeNC1 gs f)
  | .and f₁ f₂ => .and (composeNC1 gs f₁) (composeNC1 gs f₂)
  | .or f₁ f₂ => .or (composeNC1 gs f₁) (composeNC1 gs f₂)

/-- `composeNC1` preserves well-formedness. -/
theorem composeNC1_wellFormed (gs : Nat → NC1Formula) {N M : Nat}
    (hgs : ∀ idx < N, (gs idx).WellFormed M) :
    ∀ f : NC1Formula, f.WellFormed N → (composeNC1 gs f).WellFormed M
  | .const _, _ => rfl
  | .input idx, h => hgs idx (decide_eq_true_eq.mp h)
  | .neg f, h => composeNC1_wellFormed gs hgs f h
  | .and f₁ f₂, h | .or f₁ f₂, h => by
      dsimp only [composeNC1, NC1Formula.WellFormed, NC1Formula.valid] at h ⊢
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨composeNC1_wellFormed gs hgs f₁ h.1, composeNC1_wellFormed gs hgs f₂ h.2⟩

/-- Depth bound for `composeNC1`: bounded by `f.depth + D`. -/
theorem composeNC1_depth_le (gs : Nat → NC1Formula) (N D : Nat)
    (hD : ∀ idx < N, (gs idx).depth ≤ D) :
    ∀ f : NC1Formula, f.WellFormed N → (composeNC1 gs f).depth ≤ f.depth + D
  | .const _, _ => Nat.zero_le _
  | .input idx, h =>
      Nat.le_trans (hD idx (decide_eq_true_eq.mp h)) (Nat.le_add_left _ _)
  | .neg f, h => composeNC1_depth_le gs N D hD f h
  | .and f₁ f₂, h | .or f₁ f₂, h => by
      dsimp only [NC1Formula.WellFormed, NC1Formula.valid] at h
      simp only [Bool.and_eq_true] at h
      have h1 := composeNC1_depth_le gs N D hD f₁ h.1
      have h2 := composeNC1_depth_le gs N D hD f₂ h.2
      dsimp only [composeNC1, NC1Formula.depth]; omega

/-- Size bound for `composeNC1`: bounded by `f.size * S` whenever `1 ≤ S`. -/
theorem composeNC1_size_le (gs : Nat → NC1Formula) (N S : Nat)
    (hS_pos : 1 ≤ S) (hS : ∀ idx < N, (gs idx).size ≤ S) :
    ∀ f : NC1Formula, f.WellFormed N → (composeNC1 gs f).size ≤ f.size * S
  | .const _, _ => by dsimp only [composeNC1, NC1Formula.size]; rw [Nat.one_mul]; exact hS_pos
  | .input idx, h => by
      dsimp only [composeNC1, NC1Formula.size]; rw [Nat.one_mul]; exact hS idx (decide_eq_true_eq.mp h)
  | .neg f, h => by
      have ih := composeNC1_size_le gs N S hS_pos hS f h
      dsimp only [composeNC1, NC1Formula.size]; rw [Nat.add_mul, Nat.one_mul]; omega
  | .and f₁ f₂, h | .or f₁ f₂, h => by
      dsimp only [NC1Formula.WellFormed, NC1Formula.valid] at h
      simp only [Bool.and_eq_true] at h
      have h1 := composeNC1_size_le gs N S hS_pos hS f₁ h.1
      have h2 := composeNC1_size_le gs N S hS_pos hS f₂ h.2
      dsimp only [composeNC1, NC1Formula.size]
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega

/-- Semantic correctness of `composeNC1`. -/
theorem composeNC1_eval (gs : Nat → NC1Formula) {N : Nat} (x z : Word)
    (hx : ∀ idx < N, OracleCircuit.lookup x idx = (gs idx).eval z) :
    ∀ f : NC1Formula, f.WellFormed N → (composeNC1 gs f).eval z = f.eval x
  | .const _, _ => rfl
  | .input idx, h => (hx idx (decide_eq_true_eq.mp h)).symm
  | .neg f, h => by dsimp only [composeNC1, NC1Formula.eval]; rw [composeNC1_eval gs x z hx f h]
  | .and f₁ f₂, h | .or f₁ f₂, h => by
      dsimp only [NC1Formula.WellFormed, NC1Formula.valid] at h
      simp only [Bool.and_eq_true] at h
      dsimp only [composeNC1, NC1Formula.eval]
      rw [composeNC1_eval gs x z hx f₁ h.1, composeNC1_eval gs x z hx f₂ h.2]

private def nc1PairStep (isAnd : Bool) : List NC1Formula → List NC1Formula
  | [] => []
  | [f] => [f]
  | f₁ :: f₂ :: rest =>
      (if isAnd then .and f₁ f₂ else .or f₁ f₂) :: nc1PairStep isAnd rest

private def nc1PairFold (isAnd : Bool) (fs : List NC1Formula) : NC1Formula :=
  (Nat.iterate (nc1PairStep isAnd) (Nat.log 2 fs.length + 1) fs).headD (.const isAnd)

private def sumNC1Size : List NC1Formula → Nat
  | [] => 0
  | f :: fs => f.size + sumNC1Size fs

private def maxNC1Depth : List NC1Formula → Nat
  | [] => 0
  | f :: fs => max f.depth (maxNC1Depth fs)

private theorem nc1PairStep_len (b : Bool) :
    ∀ l : List NC1Formula, 2 * (nc1PairStep b l).length ≤ l.length + 1
  | [] => by simp [nc1PairStep]
  | [_] => by simp [nc1PairStep]
  | f₁ :: f₂ :: rest => by
      have ih := nc1PairStep_len b rest
      dsimp only [nc1PairStep, List.length_cons] at ih ⊢; omega

private theorem nc1PairStep_len_pos (b : Bool) :
    ∀ l : List NC1Formula, l ≠ [] → nc1PairStep b l ≠ []
  | [], h => False.elim (h rfl)
  | [_], _ => by simp [nc1PairStep]
  | _ :: _ :: _, _ => by simp [nc1PairStep]

private theorem nc1PairStep_potential (b : Bool) :
    ∀ l : List NC1Formula, sumNC1Size (nc1PairStep b l) + (nc1PairStep b l).length ≤
      sumNC1Size l + l.length
  | [] => le_rfl
  | [_] => le_rfl
  | f₁ :: f₂ :: rest => by
      have ih := nc1PairStep_potential b rest
      dsimp only [nc1PairStep, sumNC1Size, List.length_cons] at ih ⊢
      cases b <;> simp [NC1Formula.size] <;> omega

private theorem nc1PairStep_depth (b : Bool) :
    ∀ l : List NC1Formula, maxNC1Depth (nc1PairStep b l) ≤ maxNC1Depth l + 1
  | [] => Nat.zero_le _
  | [f] => by simp [nc1PairStep, maxNC1Depth]
  | f₁ :: f₂ :: rest => by
      have ih := nc1PairStep_depth b rest
      dsimp only [nc1PairStep, maxNC1Depth] at ih ⊢
      cases b <;> simp [NC1Formula.depth] <;> omega

private theorem nc1PairStep_valid (b : Bool) (n : Nat) :
    ∀ l : List NC1Formula, (∀ f ∈ l, f.WellFormed n) → ∀ f ∈ nc1PairStep b l, f.WellFormed n
  | [], _, _, h => by cases h
  | [f], hl, g, hg => by rw [List.mem_singleton.mp hg]; exact hl f List.mem_cons_self
  | f₁ :: f₂ :: rest, hl, g, hg => by
      rcases List.mem_cons.mp hg with rfl | hrest
      · have h1 := hl f₁ List.mem_cons_self
        have h2 := hl f₂ (List.mem_cons_of_mem _ List.mem_cons_self)
        dsimp only [NC1Formula.WellFormed] at h1 h2
        cases b <;> simp [NC1Formula.WellFormed, NC1Formula.valid, h1, h2]
      · exact nc1PairStep_valid b n rest
          (fun x hx => hl x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))) _ hrest

private theorem nc1PairStep_eval (b : Bool) (x : Word) :
    ∀ l : List NC1Formula,
      (if b then (nc1PairStep b l).all (·.eval x) else (nc1PairStep b l).any (·.eval x)) =
        (if b then l.all (·.eval x) else l.any (·.eval x))
  | [] => rfl
  | [f] => by simp [nc1PairStep]
  | f₁ :: f₂ :: rest => by
      have ih := nc1PairStep_eval b x rest
      dsimp only [nc1PairStep] at ih ⊢
      cases b
      · simp only [ite_false, Bool.false_eq_true, List.any_cons, NC1Formula.eval, Bool.or_assoc] at ih ⊢
        rw [ih]
      · simp only [ite_true, List.all_cons, NC1Formula.eval, Bool.and_assoc] at ih ⊢
        rw [ih]

private theorem iterate_nc1PairStep_spec (b : Bool) (n : Nat) :
    ∀ (m : Nat) (l : List NC1Formula), l.length ≤ 2 ^ m → (∀ f ∈ l, f.WellFormed n) →
      (Nat.iterate (nc1PairStep b) m l).length ≤ 1 ∧
      (∀ f ∈ Nat.iterate (nc1PairStep b) m l, f.WellFormed n) ∧
      sumNC1Size (Nat.iterate (nc1PairStep b) m l) + (Nat.iterate (nc1PairStep b) m l).length ≤
        sumNC1Size l + l.length ∧
      maxNC1Depth (Nat.iterate (nc1PairStep b) m l) ≤ maxNC1Depth l + m ∧
      (∀ x : Word,
        (if b then (Nat.iterate (nc1PairStep b) m l).all (·.eval x)
          else (Nat.iterate (nc1PairStep b) m l).any (·.eval x)) =
        (if b then l.all (·.eval x) else l.any (·.eval x)))
  | 0, l, hl_len, hl_wf => by
      rw [Nat.pow_zero] at hl_len
      exact ⟨hl_len, hl_wf, le_rfl, Nat.le_add_right _ _, fun _ => rfl⟩
  | m + 1, l, hl_len, hl_wf => by
      have hl' : (nc1PairStep b l).length ≤ 2 ^ m := by
        have hstep := nc1PairStep_len b l
        rw [Nat.pow_succ, Nat.mul_comm] at hl_len
        omega
      have hwf' : ∀ f ∈ nc1PairStep b l, f.WellFormed n := nc1PairStep_valid b n l hl_wf
      obtain ⟨ih_len, ih_wf, ih_pot, ih_dep, ih_ev⟩ :=
        iterate_nc1PairStep_spec b n m (nc1PairStep b l) hl' hwf'
      exact ⟨ih_len, ih_wf,
        Nat.le_trans ih_pot (nc1PairStep_potential b l),
        Nat.le_trans ih_dep (by have := nc1PairStep_depth b l; omega),
        fun x => (ih_ev x).trans (nc1PairStep_eval b x l)⟩

mutual
  /-- Compiles any `AC02Formula n` (treating `.xorList` as `.const false`) into a balanced-tree
  `NC1Formula` with logarithmic depth blowup and linear size blowup `≤ 2 * φ.size`. -/
  def ac02ToNC1 {n : Nat} : AC02Formula n → NC1Formula
    | .var v => .input v.val
    | .const b => .const b
    | .neg φ => .neg (ac02ToNC1 φ)
    | .andList fs => nc1PairFold true (ac02ToNC1List fs)
    | .orList fs => nc1PairFold false (ac02ToNC1List fs)
    | .xorList _ => .const false

  /-- Elementwise compilation of `AC02Formula n` lists into `NC1Formula` lists. -/
  def ac02ToNC1List {n : Nat} : List (AC02Formula n) → List NC1Formula
    | [] => []
    | f :: fs => ac02ToNC1 f :: ac02ToNC1List fs
end

private theorem ac02ToNC1List_eq_map {n : Nat} :
    ∀ fs : List (AC02Formula n), ac02ToNC1List fs = fs.map ac02ToNC1
  | [] => rfl
  | f :: fs => by simp [ac02ToNC1List, ac02ToNC1List_eq_map fs]

private theorem sumSize_ac02_ge_len {n : Nat} :
    ∀ fs : List (AC02Formula n), fs.length ≤ AC02Formula.size.sumSize fs
  | [] => Nat.zero_le _
  | f :: fs => by
      have hpos : 1 ≤ f.size := by
        cases f <;> simp [AC02Formula.size]
      have ih := sumSize_ac02_ge_len fs
      simp only [List.length_cons, AC02Formula.size.sumSize]; omega

private theorem mem_sumSize_ac02 {n : Nat} :
    ∀ (fs : List (AC02Formula n)) (f : AC02Formula n),
      f ∈ fs → f.size ≤ AC02Formula.size.sumSize fs
  | [], _, h => by cases h
  | a :: fs, f, h => by
      rcases List.mem_cons.mp h with rfl | hr
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (mem_sumSize_ac02 fs f hr) (Nat.le_add_left _ _)

private theorem eval_andList_eq_all {n : Nat} (a : Fin n → Bool) :
    ∀ fs : List (AC02Formula n), AC02Formula.eval.evalAnd a fs = fs.all (AC02Formula.eval a)
  | [] => rfl
  | f :: fs => by simp [AC02Formula.eval.evalAnd, eval_andList_eq_all a fs]

private theorem eval_orList_eq_any {n : Nat} (a : Fin n → Bool) :
    ∀ fs : List (AC02Formula n), AC02Formula.eval.evalOr a fs = fs.any (AC02Formula.eval a)
  | [] => rfl
  | f :: fs => by simp [AC02Formula.eval.evalOr, eval_orList_eq_any a fs]

private theorem nc1PairFold_ac02_spec (n : Nat) (isAnd : Bool) (fs : List (AC02Formula n))
    (ih : ∀ f ∈ fs,
      (ac02ToNC1 f).WellFormed n ∧
      (ac02ToNC1 f).depth ≤ f.depth * (Nat.log 2 f.size + 1) ∧
      (ac02ToNC1 f).size + 1 ≤ 2 * f.size ∧
      (f.hasNoXor = true → ∀ x : Word, (ac02ToNC1 f).eval x = f.eval (wordAssignment x))) :
    let root := nc1PairFold isAnd (ac02ToNC1List fs)
    root.WellFormed n ∧
    root.depth ≤ (1 + AC02Formula.depth.maxDepth fs) *
      (Nat.log 2 (1 + AC02Formula.size.sumSize fs) + 1) ∧
    root.size + 1 ≤ 2 * (1 + AC02Formula.size.sumSize fs) ∧
    (AC02Formula.hasNoXor.allNoXor fs = true → ∀ x : Word,
      root.eval x =
        if isAnd then AC02Formula.eval.evalAnd (wordAssignment x) fs
        else AC02Formula.eval.evalOr (wordAssignment x) fs) := by
  rw [ac02ToNC1List_eq_map]
  let l := fs.map ac02ToNC1
  let m := Nat.log 2 l.length + 1
  have hpow : l.length ≤ 2 ^ m := Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) l.length)
  have hwf_l : ∀ g ∈ l, g.WellFormed n := by
    intro g hg; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg; exact (ih f hf).1
  obtain ⟨hlen_it, hwf_it, hpot_it, hdep_it, hev_it⟩ :=
    iterate_nc1PairStep_spec isAnd n m l hpow hwf_l
  set out := Nat.iterate (nc1PairStep isAnd) m l
  have hlen_fs : l.length ≤ 1 + AC02Formula.size.sumSize fs := by
    dsimp only [l]; rw [List.length_map]; exact Nat.le_trans (sumSize_ac02_ge_len fs) (by omega)
  have hm_le : m ≤ Nat.log 2 (1 + AC02Formula.size.sumSize fs) + 1 :=
    Nat.add_le_add_right (Nat.log_mono_right hlen_fs) 1
  have hsum_l : sumNC1Size l + l.length ≤ 2 * AC02Formula.size.sumSize fs := by
    dsimp only [l]; clear hlen_it hwf_it hpot_it hdep_it hev_it hpow hwf_l out hlen_fs hm_le
    induction fs with
    | nil => rfl
    | cons f fs ihfs =>
        have hf3 := (ih f List.mem_cons_self).2.2.1
        have hrest := ihfs (fun g hg => ih g (List.mem_cons_of_mem _ hg))
        simp only [List.map_cons, List.length_cons, sumNC1Size, AC02Formula.size.sumSize]
        omega
  have hmaxd_l : maxNC1Depth l ≤ AC02Formula.depth.maxDepth fs *
      (Nat.log 2 (1 + AC02Formula.size.sumSize fs) + 1) := by
    have hmem_d : ∀ (gs : List (AC02Formula n)) (g : AC02Formula n),
        g ∈ gs → g.depth ≤ AC02Formula.depth.maxDepth gs := by
      intro gs g hg
      induction gs with
      | nil => cases hg
      | cons a gs ihgs =>
          rcases List.mem_cons.mp hg with rfl | hr
          · exact Nat.le_max_left _ _
          · exact Nat.le_trans (ihgs hr) (Nat.le_max_right _ _)
    dsimp only [l]
    have hd_step : ∀ (g : AC02Formula n), g ∈ fs →
        (ac02ToNC1 g).depth ≤ AC02Formula.depth.maxDepth fs *
          (Nat.log 2 (1 + AC02Formula.size.sumSize fs) + 1) := fun g hg => by
      have hg_spec := (ih g hg).2.1
      have hgd : g.depth ≤ AC02Formula.depth.maxDepth fs := hmem_d fs g hg
      have hgs : g.size ≤ 1 + AC02Formula.size.sumSize fs :=
        Nat.le_trans (mem_sumSize_ac02 fs g hg) (by omega)
      exact Nat.le_trans hg_spec (Nat.mul_le_mul hgd (Nat.add_le_add_right (Nat.log_mono_right hgs) 1))
    let D := AC02Formula.depth.maxDepth fs * (Nat.log 2 (1 + AC02Formula.size.sumSize fs) + 1)
    have hmax_gen : ∀ (gs : List (AC02Formula n)),
        (∀ g ∈ gs, (ac02ToNC1 g).depth ≤ D) → maxNC1Depth (gs.map ac02ToNC1) ≤ D := by
      intro gs hgs
      induction gs with
      | nil => exact Nat.zero_le _
      | cons f gs ihgs =>
          simp only [List.map_cons, maxNC1Depth]
          exact Nat.max_le.mpr
            ⟨hgs f List.mem_cons_self, ihgs (fun g hg => hgs g (List.mem_cons_of_mem _ hg))⟩
    exact hmax_gen fs hd_step
  have hfold : nc1PairFold isAnd l = out.headD (.const isAnd) := rfl
  refine ⟨?_, ?_, ?_, fun hnox x => ?_⟩
  · cases hout : out with
    | nil => rw [hfold, hout]; rfl
    | cons r rs =>
        rw [hfold, hout]
        exact hwf_it r (hout ▸ List.mem_cons_self)
  · cases hout : out with
    | nil =>
        rw [hfold, hout]
        exact Nat.zero_le _
    | cons r rs =>
        rw [hfold, hout, List.headD_cons]
        have hr_le : r.depth ≤ maxNC1Depth out := by rw [hout]; exact Nat.le_max_left _ _
        have hfin : maxNC1Depth out ≤
            AC02Formula.depth.maxDepth fs * (Nat.log 2 (1 + AC02Formula.size.sumSize fs) + 1) +
              (Nat.log 2 (1 + AC02Formula.size.sumSize fs) + 1) :=
          Nat.le_trans hdep_it (Nat.add_le_add hmaxd_l hm_le)
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        exact Nat.le_trans hr_le hfin
  · cases hout : out with
    | nil =>
        rw [hfold, hout, List.headD_nil]
        simp only [NC1Formula.size]; omega
    | cons r rs =>
        rw [hfold, hout, List.headD_cons]
        have hr_le : r.size + 1 ≤ sumNC1Size out + out.length := by
          rw [hout]; simp only [sumNC1Size, List.length_cons]; omega
        exact Nat.le_trans hr_le (Nat.le_trans hpot_it (Nat.le_trans hsum_l (by omega)))
  · cases hout : out with
    | nil =>
        have hempty : l = [] := by
          by_contra hne
          have hne_it : ∀ k (xs : List NC1Formula),
              xs ≠ [] → Nat.iterate (nc1PairStep isAnd) k xs ≠ [] := fun k => by
            induction k with
            | zero => intro xs hxs; exact hxs
            | succ k ihk => intro xs hxs; exact ihk (nc1PairStep isAnd xs) (nc1PairStep_len_pos isAnd xs hxs)
          exact hne_it m l hne (hout ▸ rfl)
        have hfs : fs = [] := by
          cases fs with | nil => rfl | cons _ _ => simp [l] at hempty
        subst hfs; cases isAnd <;> rfl
    | cons r rs =>
        have hrs : rs = [] := by
          have : (r :: rs).length ≤ 1 := hout ▸ hlen_it
          cases rs with | nil => rfl | cons _ _ => simp at this
        subst hrs
        rw [hfold, hout, List.headD_cons]
        have hev0 := hev_it x
        rw [show out = [r] from hout] at hev0
        have heq_lists : ∀ (gs : List (AC02Formula n)),
            (∀ f ∈ gs, (ac02ToNC1 f).eval x = f.eval (wordAssignment x)) →
            (if isAnd then (gs.map ac02ToNC1).all (·.eval x)
              else (gs.map ac02ToNC1).any (·.eval x)) =
            (if isAnd then AC02Formula.eval.evalAnd (wordAssignment x) gs
              else AC02Formula.eval.evalOr (wordAssignment x) gs) := by
          intro gs hgs
          induction gs with
          | nil => cases isAnd <;> rfl
          | cons a gs ihgs =>
              have ha := hgs a List.mem_cons_self
              have htail := ihgs (fun g hg => hgs g (List.mem_cons_of_mem _ hg))
              cases isAnd
              · simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.any_cons,
                  AC02Formula.eval.evalOr] at htail ⊢
                rw [ha, htail]
              · simp only [↓reduceIte, List.map_cons, List.all_cons,
                  AC02Formula.eval.evalAnd] at htail ⊢
                rw [ha, htail]
        have hall_no : ∀ (gs : List (AC02Formula n)),
            AC02Formula.hasNoXor.allNoXor gs = true → ∀ f ∈ gs, f.hasNoXor = true := by
          intro gs hgs f hf
          induction gs with
          | nil => cases hf
          | cons a gs ihgs =>
              simp only [AC02Formula.hasNoXor.allNoXor, Bool.and_eq_true] at hgs
              rcases List.mem_cons.mp hf with rfl | hr
              · exact hgs.1
              · exact ihgs hgs.2 hr
        have heval_fs : ∀ f ∈ fs, (ac02ToNC1 f).eval x = f.eval (wordAssignment x) :=
          fun f hf => (ih f hf).2.2.2 (hall_no fs hnox f hf) x
        have hlist_eq := heq_lists fs heval_fs
        cases isAnd
        · simp only [Bool.false_eq_true, ↓reduceIte, List.any_cons, List.any_nil,
            Bool.or_false] at hev0
          simp only [Bool.false_eq_true, ↓reduceIte] at hlist_eq
          exact hev0.trans hlist_eq
        · simp only [↓reduceIte, List.all_cons, List.all_nil, Bool.and_true] at hev0
          simp only [↓reduceIte] at hlist_eq
          exact hev0.trans hlist_eq

mutual
  private theorem ac02ToNC1_spec_core (n : Nat) :
      ∀ φ : AC02Formula n,
        (ac02ToNC1 φ).WellFormed n ∧
        (ac02ToNC1 φ).depth ≤ φ.depth * (Nat.log 2 φ.size + 1) ∧
        (ac02ToNC1 φ).size + 1 ≤ 2 * φ.size ∧
        (φ.hasNoXor = true → ∀ x : Word, (ac02ToNC1 φ).eval x = φ.eval (wordAssignment x))
    | .var v =>
        ⟨decide_eq_true v.isLt, Nat.zero_le _, by simp [ac02ToNC1, NC1Formula.size, AC02Formula.size],
          fun _ x => by simp [ac02ToNC1, NC1Formula.eval, AC02Formula.eval, wordAssignment]⟩
    | .const b =>
        ⟨rfl, Nat.zero_le _, by simp [ac02ToNC1, NC1Formula.size, AC02Formula.size],
          fun _ _ => rfl⟩
    | .neg f => by
        obtain ⟨hwf, hdep, hsz, hev⟩ := ac02ToNC1_spec_core n f
        have hlog : Nat.log 2 f.size ≤ Nat.log 2 (1 + f.size) := Nat.log_mono_right (by omega)
        refine ⟨hwf, ?_,
          by simp [ac02ToNC1, NC1Formula.size, AC02Formula.size]; omega,
          fun hnox x => by simp [ac02ToNC1, NC1Formula.eval, AC02Formula.eval, hev hnox x]⟩
        dsimp only [ac02ToNC1, NC1Formula.depth, AC02Formula.depth, AC02Formula.size]
        exact Nat.le_trans hdep (Nat.mul_le_mul_left _ (by omega))
    | .andList fs => by
        simpa [ac02ToNC1, AC02Formula.eval, AC02Formula.depth, AC02Formula.size,
          AC02Formula.hasNoXor] using nc1PairFold_ac02_spec n true fs (ac02ToNC1_spec_all n fs)
    | .orList fs => by
        simpa [ac02ToNC1, AC02Formula.eval, AC02Formula.depth, AC02Formula.size,
          AC02Formula.hasNoXor] using nc1PairFold_ac02_spec n false fs (ac02ToNC1_spec_all n fs)
    | .xorList fs => by
        refine ⟨rfl, Nat.zero_le _, ?_, fun h => by cases h⟩
        simp [ac02ToNC1, NC1Formula.size, AC02Formula.size]

  private theorem ac02ToNC1_spec_all (n : Nat) :
      ∀ (fs : List (AC02Formula n)) (f : AC02Formula n), f ∈ fs →
        (ac02ToNC1 f).WellFormed n ∧
        (ac02ToNC1 f).depth ≤ f.depth * (Nat.log 2 f.size + 1) ∧
        (ac02ToNC1 f).size + 1 ≤ 2 * f.size ∧
        (f.hasNoXor = true → ∀ x : Word, (ac02ToNC1 f).eval x = f.eval (wordAssignment x))
    | [], _, h => by cases h
    | a :: fs, f, h => by
        rcases List.mem_cons.mp h with hfa | hr
        · rw [hfa]; exact ac02ToNC1_spec_core n a
        · exact ac02ToNC1_spec_all n fs f hr
end

/-- Specification of `ac02ToNC1`: preserves input bound, depth `O(d log s)`, size `≤ 2s`, and semantics. -/
theorem ac02ToNC1_spec {n : Nat} (φ : AC02Formula n) (hnox : φ.hasNoXor = true) :
    (ac02ToNC1 φ).WellFormed n ∧
    (ac02ToNC1 φ).depth ≤ φ.depth * (Nat.log 2 φ.size + 1) ∧
    (ac02ToNC1 φ).size ≤ 2 * φ.size ∧
    ∀ x : Word, (ac02ToNC1 φ).eval x = φ.eval (wordAssignment x) := by
  obtain ⟨hwf, hdep, hsz, hev⟩ := ac02ToNC1_spec_core n φ
  exact ⟨hwf, hdep, Nat.le_trans (Nat.le_succ _) hsz, hev hnox⟩

mutual
  /-- Compiles any `AC02Formula n` (treating `.xorList` as `.const false`) into a unit-weight
  `TC0Circuit` with `depth ≤ φ.depth`, `gates.length ≤ φ.size`, and `maxAbsWeight ≤ 1`. -/
  def ac02ToTC0 {n : Nat} : AC02Formula n → TC0Circuit
    | .var v => { varCount := n, gates := [.input v.val], output := 0 }
    | .const b => { varCount := n, gates := [.const b], output := 0 }
    | .neg φ =>
        let C := ac02ToTC0 φ
        { varCount := n, gates := C.gates ++ [.neg C.output], output := C.gates.length }
    | .andList fs =>
        let pre := concatTC0 (ac02ToTC0List fs)
        let k := pre.2.length
        { varCount := n
          gates := pre.1 ++ [.ltf pre.2 (List.replicate k (1 : Int)) (Int.ofNat k)]
          output := pre.1.length }
    | .orList fs =>
        let pre := concatTC0 (ac02ToTC0List fs)
        let k := pre.2.length
        { varCount := n
          gates := pre.1 ++ [.ltf pre.2 (List.replicate k (1 : Int)) 1]
          output := pre.1.length }
    | .xorList _ => { varCount := n, gates := [.const false], output := 0 }

  /-- Elementwise compilation of `AC02Formula n` lists into `TC0Circuit` lists. -/
  def ac02ToTC0List {n : Nat} : List (AC02Formula n) → List TC0Circuit
    | [] => []
    | f :: fs => ac02ToTC0 f :: ac02ToTC0List fs
end

private theorem ac02ToTC0List_eq_map {n : Nat} :
    ∀ fs : List (AC02Formula n), ac02ToTC0List fs = fs.map ac02ToTC0
  | [] => rfl
  | f :: fs => by simp [ac02ToTC0List, ac02ToTC0List_eq_map fs]

private theorem ltfWireSum_replicate_one (base : Word) :
    ∀ os : List Nat,
      ltfWireSum base os (List.replicate os.length (1 : Int)) =
        Int.ofNat (os.filter (OracleCircuit.lookup base)).length := by
  intro os
  dsimp only [ltfWireSum, intSum]
  suffices hgen : ∀ (l : List Nat) (init : Int),
      (l.zip (List.replicate l.length (1 : Int))).foldl
          (fun acc a => acc + if OracleCircuit.lookup base a.1 = true then a.2 else 0) init =
        init + Int.ofNat (l.filter (OracleCircuit.lookup base)).length from by
    simpa using hgen os 0
  intro l
  induction l with
  | nil => intro init; simp
  | cons o l ih =>
      intro init
      simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons, List.foldl_cons,
        List.filter_cons]
      rw [ih]
      cases OracleCircuit.lookup base o
      · simp
      · simp; omega

private theorem filter_length_eq_iff_all {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length = l.length ↔ l.all p = true
  | [] => by simp
  | a :: l => by
      have ih := filter_length_eq_iff_all p l
      have hle := List.length_filter_le p l
      cases hp : p a
      · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.length_cons,
          List.all_cons, Bool.false_and]
        constructor
        · intro heq; omega
        · intro h; cases h
      · simp only [List.filter_cons, hp, ↓reduceIte, List.length_cons, List.all_cons, Bool.true_and]
        constructor
        · intro heq; exact ih.mp (by omega)
        · intro ha; have := ih.mpr ha; omega

private theorem filter_length_pos_iff_any {α : Type} (p : α → Bool) :
    ∀ l : List α, 1 ≤ (l.filter p).length ↔ l.any p = true
  | [] => by simp
  | a :: l => by
      have ih := filter_length_pos_iff_any p l
      cases hp : p a
      · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.any_cons, Bool.false_or]
        exact ih
      · simp only [List.filter_cons, hp, ↓reduceIte, List.length_cons, List.any_cons, Bool.true_or]
        exact ⟨fun _ => trivial, fun _ => by omega⟩

private theorem foldl_natAbs_replicate_one :
    ∀ (k init : Nat),
      (List.replicate k (1 : Int)).foldl (fun m v => max m v.natAbs) init ≤ max init 1
  | 0, init => Nat.le_max_left _ _
  | k + 1, init => by
      simp only [List.replicate_succ, List.foldl_cons]
      have ih := foldl_natAbs_replicate_one k (max init (1 : Int).natAbs)
      have h1 : (1 : Int).natAbs = 1 := rfl
      rw [h1] at ih
      exact Nat.le_trans ih (by omega)

private theorem ac02ToTC0_list_spec (n : Nat) (isAnd : Bool) (fs : List (AC02Formula n))
    (ih : ∀ f ∈ fs,
      (ac02ToTC0 f).WellFormed ∧
      (ac02ToTC0 f).varCount = n ∧
      (ac02ToTC0 f).depth ≤ f.depth ∧
      (ac02ToTC0 f).gates.length ≤ f.size ∧
      (ac02ToTC0 f).maxAbsWeight ≤ 1 ∧
      (f.hasNoXor = true → ∀ x : Word, (ac02ToTC0 f).eval x = f.eval (wordAssignment x))) :
    let pre := concatTC0 (ac02ToTC0List fs)
    let k := pre.2.length
    let th : Int := if isAnd then Int.ofNat k else 1
    let C : TC0Circuit :=
      { varCount := n
        gates := pre.1 ++ [.ltf pre.2 (List.replicate k (1 : Int)) th]
        output := pre.1.length }
    C.WellFormed ∧
    C.varCount = n ∧
    C.depth ≤ 1 + AC02Formula.depth.maxDepth fs ∧
    C.gates.length ≤ 1 + AC02Formula.size.sumSize fs ∧
    C.maxAbsWeight ≤ 1 ∧
    (AC02Formula.hasNoXor.allNoXor fs = true → ∀ x : Word,
      C.eval x =
        if isAnd then AC02Formula.eval.evalAnd (wordAssignment x) fs
        else AC02Formula.eval.evalOr (wordAssignment x) fs) := by
  dsimp only
  set cs := ac02ToTC0List fs
  have hcs_map : cs = fs.map ac02ToTC0 := ac02ToTC0List_eq_map fs
  have hwf_cs : ∀ C ∈ cs, C.WellFormed := fun C hC => by
    rw [hcs_map] at hC; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hC; exact (ih f hf).1
  have hvc_cs : ∀ C ∈ cs, C.varCount = n := fun C hC => by
    rw [hcs_map] at hC; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hC; exact (ih f hf).2.1
  obtain ⟨hlen_o, hval, hout, hdep_p, hwt_p, hsz_p, hev_p⟩ := concatTC0_spec n cs hwf_cs hvc_cs
  set pre := concatTC0 cs
  set k := pre.2.length
  set th : Int := if isAnd then Int.ofNat k else 1
  set gLast : TC0GateOp := .ltf pre.2 (List.replicate k (1 : Int)) th
  have hdep_pre : (tc0Depths pre.1).foldl max 0 ≤ AC02Formula.depth.maxDepth fs := by
    refine Nat.le_trans hdep_p (foldl_max_le_of_mem _ 0 (Nat.zero_le _) fun d hd => ?_)
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hd
    rw [hcs_map] at hC
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hC
    have hmd : ∀ (gs : List (AC02Formula n)) (g : AC02Formula n),
        g ∈ gs → g.depth ≤ AC02Formula.depth.maxDepth gs := by
      intro gs g hg
      induction gs with
      | nil => cases hg
      | cons a gs ihgs =>
          rcases List.mem_cons.mp hg with rfl | hr
          · exact Nat.le_max_left _ _
          · exact Nat.le_trans (ihgs hr) (Nat.le_max_right _ _)
    exact Nat.le_trans (ih f hf).2.2.1 (hmd fs f hf)
  have hsz_pre : pre.1.length ≤ AC02Formula.size.sumSize fs := by
    rw [hsz_p, hcs_map]
    suffices hsum : ∀ (gs : List (AC02Formula n)) (init : Nat),
        (∀ g ∈ gs, (ac02ToTC0 g).gates.length ≤ g.size) →
        ((gs.map ac02ToTC0).map (fun C => C.gates.length)).foldl (· + ·) init ≤
          init + AC02Formula.size.sumSize gs from by
      simpa using hsum fs 0 (fun f hf => (ih f hf).2.2.2.1)
    intro gs
    induction gs with
    | nil => intro init _; simp [AC02Formula.size.sumSize]
    | cons a gs ihgs =>
        intro init hgs
        have ha := hgs a List.mem_cons_self
        have htail := ihgs (init + (ac02ToTC0 a).gates.length)
          (fun g hg => hgs g (List.mem_cons_of_mem _ hg))
        simp only [List.map_cons, List.foldl_cons, AC02Formula.size.sumSize]
        omega
  have hwt_pre : pre.1.foldl (fun acc g => max acc (gateAbsWeight g)) 0 ≤ 1 := by
    refine Nat.le_trans hwt_p (foldl_max_le_of_mem _ 0 (Nat.zero_le _) fun w hw => ?_)
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hw
    rw [hcs_map] at hC
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hC
    exact (ih f hf).2.2.2.2.1
  refine ⟨?_, rfl, ?_, ?_, ?_, fun hnox x => ?_⟩
  · refine ⟨by simp, fun ⟨i, hi⟩ => ?_⟩
    have hi0 : i < (pre.1 ++ [gLast]).length := hi
    simp only [List.length_append, List.length_singleton] at hi0
    rcases Nat.lt_or_ge i pre.1.length with hlt | hge
    · rw [List.getElem_append_left hlt]; exact hval ⟨i, hlt⟩
    · have hi_eq : i = pre.1.length := by omega
      dsimp only
      rw [List.getElem_append_right hge, List.getElem_singleton, hi_eq]
      simp only [gLast, TC0GateOp.valid, List.length_replicate, Bool.and_eq_true,
        List.all_eq_true, decide_eq_true_eq]
      exact ⟨rfl, fun o ho => hout o ho⟩
  · dsimp only [TC0Circuit.depth]
    have hlast : tc0Depths (pre.1 ++ [gLast]) = tc0Depths pre.1 ++ [tc0GateDepth (tc0Depths pre.1) gLast] := by
      dsimp only [tc0Depths]; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hlast]
    refine foldl_max_le_of_mem _ 0 (Nat.zero_le _) fun d hd => ?_
    rcases List.mem_append.mp hd with h1 | h2
    · exact Nat.le_trans (tc0Depths_mem_le_depth pre.1 h1) (by omega)
    · rw [List.mem_singleton.mp h2]
      dsimp only [gLast, tc0GateDepth]
      have hfold_d : ∀ (l : List Nat) (init : Nat),
          init ≤ AC02Formula.depth.maxDepth fs →
          (∀ o ∈ l, o < pre.1.length) →
          l.foldl (fun acc s => max acc ((tc0Depths pre.1).getD s 0)) init ≤
            AC02Formula.depth.maxDepth fs := by
        intro l
        induction l with
        | nil => intro init hi _; exact hi
        | cons o l ihl =>
            intro init hi hl
            have ho := hl o List.mem_cons_self
            have hlen1 : (tc0Depths pre.1).length = pre.1.length := tc0Depths_length_loc pre.1
            have hdo : (tc0Depths pre.1).getD o 0 ≤ AC02Formula.depth.maxDepth fs := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen1 ▸ ho), Option.getD_some]
              exact Nat.le_trans (tc0Depths_mem_le_depth pre.1 (List.getElem_mem _)) hdep_pre
            exact ihl _ (Nat.max_le.mpr ⟨hi, hdo⟩) fun r hr => hl r (List.mem_cons_of_mem _ hr)
      have := hfold_d pre.2 0 (Nat.zero_le _) hout
      omega
  · simp only [List.length_append, List.length_singleton]; omega
  · rw [tc0MaxAbsWeight_eq_foldl]
    dsimp only
    rw [tc0MaxAbsWeight_le_iff]
    intro g hg
    rcases List.mem_append.mp hg with h1 | h2
    · exact (tc0MaxAbsWeight_le_iff pre.1 1).mp hwt_pre g h1
    · rw [List.mem_singleton.mp h2]
      dsimp only [gLast, gateAbsWeight]
      exact foldl_natAbs_replicate_one k 0
  · dsimp only [TC0Circuit.eval, tc0EvalGates]
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    set base := tc0EvalGates x pre.1 []
    have hbase_len : base.length = pre.1.length := by
      dsimp only [base]; rw [tc0EvalGates_length_loc]; simp
    have hlk_out : OracleCircuit.lookup (base ++ [gLast.eval x base]) pre.1.length =
        gLast.eval x base := by
      dsimp only [OracleCircuit.lookup]
      rw [List.getElem?_append_right (by omega), hbase_len, Nat.sub_self]
      rfl
    change OracleCircuit.lookup (base ++ [gLast.eval x base]) pre.1.length = _
    rw [hlk_out]
    dsimp only [gLast, TC0GateOp.eval]
    rw [show k = pre.2.length from rfl, ltfWireSum_replicate_one base pre.2]
    have hlen_f : pre.2.length = fs.length := by
      change k = fs.length; rw [hlen_o, hcs_map, List.length_map]
    have hall_no : ∀ (gs : List (AC02Formula n)),
        AC02Formula.hasNoXor.allNoXor gs = true → ∀ f ∈ gs, f.hasNoXor = true := by
      intro gs hgs f hf
      induction gs with
      | nil => cases hf
      | cons a gs ihgs =>
          simp only [AC02Formula.hasNoXor.allNoXor, Bool.and_eq_true] at hgs
          rcases List.mem_cons.mp hf with rfl | hr
          · exact hgs.1
          · exact ihgs hgs.2 hr
    have hbit_eq : ∀ j (hj : j < fs.length),
        OracleCircuit.lookup base (pre.2[j]'(hlen_f ▸ hj)) = (fs[j]'hj).eval (wordAssignment x) := by
      intro j hj
      have hjc : j < cs.length := by rw [hcs_map, List.length_map]; exact hj
      have he := hev_p x j hjc
      have hget1 : pre.2.getD j 0 = pre.2[j]'(hlen_f ▸ hj) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen_f ▸ hj), Option.getD_some]
      have hget2 : cs.getD j { varCount := 0, gates := [], output := 0 } = ac02ToTC0 (fs[j]'hj) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjc, Option.getD_some]
        simp [hcs_map]
      rw [hget1, hget2] at he
      exact he.trans ((ih (fs[j]'hj) (List.getElem_mem hj)).2.2.2.2.2
        (hall_no fs hnox _ (List.getElem_mem hj)) x)
    have hflt_len : (pre.2.filter (OracleCircuit.lookup base)).length =
        (fs.filter (fun f => f.eval (wordAssignment x))).length := by
      suffices h : ∀ (l₁ : List Nat) (l₂ : List (AC02Formula n)),
          (hl : l₁.length = l₂.length) →
          (∀ j (hj : j < l₂.length), OracleCircuit.lookup base (l₁[j]'(hl ▸ hj)) =
            (l₂[j]'hj).eval (wordAssignment x)) →
          (l₁.filter (OracleCircuit.lookup base)).length =
            (l₂.filter (fun f => f.eval (wordAssignment x))).length from
        h pre.2 fs hlen_f hbit_eq
      intro l₁
      induction l₁ with
      | nil =>
          intro l₂ hl _
          cases l₂ with
          | nil => rfl
          | cons _ _ => simp at hl
      | cons o l₁ ih1 =>
          intro l₂ hl hpt
          cases l₂ with
          | nil => simp at hl
          | cons f l₂ =>
              have h0 := hpt 0 (Nat.zero_lt_succ _)
              simp only [List.getElem_cons_zero] at h0
              have htail := ih1 l₂ (by simp at hl; exact hl) fun j hj => by
                have := hpt (j + 1) (Nat.succ_lt_succ hj)
                simpa using this
              simp only [List.filter_cons, h0]
              cases f.eval (wordAssignment x) <;> simp [htail]
    have hle_len : (fs.filter (fun f => f.eval (wordAssignment x))).length ≤ fs.length :=
      List.length_filter_le _ _
    cases isAnd
    · simp only [th, Bool.false_eq_true, ↓reduceIte, hflt_len]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, eval_orList_eq_any]
      constructor
      · intro hge
        have h1 : 1 ≤ (fs.filter (fun f => f.eval (wordAssignment x))).length :=
          Int.ofNat_le.mp hge
        exact (filter_length_pos_iff_any (fun f => f.eval (wordAssignment x)) fs).mp h1
      · intro hany
        have h1 := (filter_length_pos_iff_any (fun f => f.eval (wordAssignment x)) fs).mpr hany
        exact Int.ofNat_le.mpr h1
    · have hk_f : k = fs.length := hlen_f
      simp only [th, ↓reduceIte, hflt_len, hk_f]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, eval_andList_eq_all]
      constructor
      · intro hge
        have hgeN : fs.length ≤ (fs.filter (fun f => f.eval (wordAssignment x))).length :=
          Int.ofNat_le.mp hge
        have heq : (fs.filter (fun f => f.eval (wordAssignment x))).length = fs.length := by omega
        exact (filter_length_eq_iff_all (fun f => f.eval (wordAssignment x)) fs).mp heq
      · intro hall
        have heq := (filter_length_eq_iff_all (fun f => f.eval (wordAssignment x)) fs).mpr hall
        exact Int.ofNat_le.mpr (Nat.le_of_eq heq.symm)

mutual
  private theorem ac02ToTC0_spec_core (n : Nat) :
      ∀ φ : AC02Formula n,
        (ac02ToTC0 φ).WellFormed ∧
        (ac02ToTC0 φ).varCount = n ∧
        (ac02ToTC0 φ).depth ≤ φ.depth ∧
        (ac02ToTC0 φ).gates.length ≤ φ.size ∧
        (ac02ToTC0 φ).maxAbsWeight ≤ 1 ∧
        (φ.hasNoXor = true → ∀ x : Word, (ac02ToTC0 φ).eval x = φ.eval (wordAssignment x))
    | .var v =>
        ⟨⟨Nat.zero_lt_one, fun ⟨i, hi⟩ => by
            have hi0 : i = 0 := by simp [ac02ToTC0] at hi; omega
            subst hi0; exact decide_eq_true v.isLt⟩,
         rfl, Nat.zero_le _, by simp [ac02ToTC0, AC02Formula.size],
         by simp [ac02ToTC0, TC0Circuit.maxAbsWeight],
         fun _ x => by simp [ac02ToTC0, TC0Circuit.eval, tc0EvalGates, TC0GateOp.eval,
           OracleCircuit.lookup, AC02Formula.eval, wordAssignment]⟩
    | .const b =>
        ⟨⟨Nat.zero_lt_one, fun ⟨i, hi⟩ => by
            have hi0 : i = 0 := by simp [ac02ToTC0] at hi; omega
            subst hi0; rfl⟩,
         rfl, Nat.zero_le _, by simp [ac02ToTC0, AC02Formula.size],
         by simp [ac02ToTC0, TC0Circuit.maxAbsWeight],
         fun _ x => by simp [ac02ToTC0, TC0Circuit.eval, tc0EvalGates, TC0GateOp.eval,
           OracleCircuit.lookup, AC02Formula.eval]⟩
    | .neg f => by
        obtain ⟨hwf, hvc, hdep, hsz, hwt, hev⟩ := ac02ToTC0_spec_core n f
        dsimp only [ac02ToTC0]
        set C := ac02ToTC0 f
        refine ⟨?_, rfl, ?_, ?_, ?_, fun hnox x => ?_⟩
        · refine ⟨by simp, fun ⟨i, hi⟩ => ?_⟩
          have hi0 : i < (C.gates ++ [TC0GateOp.neg C.output]).length := hi
          simp only [List.length_append, List.length_singleton] at hi0
          rcases Nat.lt_or_ge i C.gates.length with hlt | hge
          · rw [List.getElem_append_left hlt]; exact hvc ▸ hwf.2 ⟨i, hlt⟩
          · have hi_eq : i = C.gates.length := by omega
            dsimp only
            rw [List.getElem_append_right hge, List.getElem_singleton, hi_eq]
            exact decide_eq_true hwf.1
        · dsimp only [TC0Circuit.depth, AC02Formula.depth]
          have hlast : tc0Depths (C.gates ++ [TC0GateOp.neg C.output]) =
              tc0Depths C.gates ++ [(tc0Depths C.gates).getD C.output 0] := by
            dsimp only [tc0Depths]; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
          rw [hlast]
          refine foldl_max_le_of_mem _ 0 (Nat.zero_le _) fun d hd => ?_
          rcases List.mem_append.mp hd with h1 | h2
          · exact Nat.le_trans (tc0Depths_mem_le_depth C.gates h1) hdep
          · rw [List.mem_singleton.mp h2]
            have hlen1 : (tc0Depths C.gates).length = C.gates.length := tc0Depths_length_loc C.gates
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen1 ▸ hwf.1), Option.getD_some]
            exact Nat.le_trans (tc0Depths_mem_le_depth C.gates (List.getElem_mem _)) hdep
        · simp only [List.length_append, List.length_singleton, AC02Formula.size]; omega
        · rw [tc0MaxAbsWeight_eq_foldl]; dsimp only
          rw [tc0MaxAbsWeight_le_iff]
          intro g hg
          rcases List.mem_append.mp hg with h1 | h2
          · exact Nat.le_trans ((tc0MaxAbsWeight_le_iff C.gates C.maxAbsWeight).mp (by
              rw [tc0MaxAbsWeight_eq_foldl]) g h1) hwt
          · rw [List.mem_singleton.mp h2]; exact Nat.zero_le _
        · dsimp only [TC0Circuit.eval]
          have hsp : tc0EvalGates x (C.gates ++ [TC0GateOp.neg C.output]) [] =
              tc0EvalGates x C.gates [] ++
                [(TC0GateOp.neg C.output).eval x (tc0EvalGates x C.gates [])] := by
            dsimp only [tc0EvalGates]; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [hsp]
          have hlen_e : (tc0EvalGates x C.gates []).length = C.gates.length := by
            rw [tc0EvalGates_length_loc]; simp
          dsimp only [OracleCircuit.lookup, TC0GateOp.eval]
          rw [List.getElem?_append_right (by omega), hlen_e, Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
          have he := hev hnox x
          dsimp only [TC0Circuit.eval, OracleCircuit.lookup] at he
          rw [he]; rfl
    | .andList fs => by
        simpa [ac02ToTC0, AC02Formula.eval, AC02Formula.depth, AC02Formula.size,
          AC02Formula.hasNoXor] using ac02ToTC0_list_spec n true fs (ac02ToTC0_spec_all n fs)
    | .orList fs => by
        simpa [ac02ToTC0, AC02Formula.eval, AC02Formula.depth, AC02Formula.size,
          AC02Formula.hasNoXor] using ac02ToTC0_list_spec n false fs (ac02ToTC0_spec_all n fs)
    | .xorList fs =>
        ⟨⟨Nat.zero_lt_one, fun ⟨i, hi⟩ => by
            have hi0 : i = 0 := by simp [ac02ToTC0] at hi; omega
            subst hi0; rfl⟩,
         rfl, Nat.zero_le _, by simp [ac02ToTC0, AC02Formula.size],
         by simp [ac02ToTC0, TC0Circuit.maxAbsWeight],
         fun h => by cases h⟩

  private theorem ac02ToTC0_spec_all (n : Nat) :
      ∀ (fs : List (AC02Formula n)) (f : AC02Formula n), f ∈ fs →
        (ac02ToTC0 f).WellFormed ∧
        (ac02ToTC0 f).varCount = n ∧
        (ac02ToTC0 f).depth ≤ f.depth ∧
        (ac02ToTC0 f).gates.length ≤ f.size ∧
        (ac02ToTC0 f).maxAbsWeight ≤ 1 ∧
        (f.hasNoXor = true → ∀ x : Word, (ac02ToTC0 f).eval x = f.eval (wordAssignment x))
    | [], _, h => by cases h
    | a :: fs, f, h => by
        rcases List.mem_cons.mp h with hfa | hr
        · rw [hfa]; exact ac02ToTC0_spec_core n a
        · exact ac02ToTC0_spec_all n fs f hr
end

/-- Specification of `ac02ToTC0`: preserves input bound, depth `≤ d`, size `≤ s`, weight `≤ 1`, and semantics. -/
theorem ac02ToTC0_spec {n : Nat} (φ : AC02Formula n) (hnox : φ.hasNoXor = true) :
    (ac02ToTC0 φ).WellFormed ∧
    (ac02ToTC0 φ).varCount = n ∧
    (ac02ToTC0 φ).depth ≤ φ.depth ∧
    (ac02ToTC0 φ).gates.length ≤ φ.size ∧
    (ac02ToTC0 φ).maxAbsWeight ≤ 1 ∧
    ∀ x : Word, (ac02ToTC0 φ).eval x = φ.eval (wordAssignment x) := by
  obtain ⟨hwf, hvc, hdep, hsz, hwt, hev⟩ := ac02ToTC0_spec_core n φ
  exact ⟨hwf, hvc, hdep, hsz, hwt, hev hnox⟩

/-- Every `InAC0NoXor` language lies in `InTC0` (via `ac02ToTC0`). -/
theorem inAC0NoXor_to_inTC0 {L : Word → Bool} (hL : InAC0NoXor L) : InTC0 L := by
  obtain ⟨d, k, F, hnox, hdep, hsz, hev⟩ := hL
  refine ⟨d, 1, k, fun n => ac02ToTC0 (F n), fun n => (ac02ToTC0_spec (F n) (hnox n)).1,
    fun n => (ac02ToTC0_spec (F n) (hnox n)).2.1,
    fun n => Nat.le_trans (ac02ToTC0_spec (F n) (hnox n)).2.2.1 (hdep n),
    fun n => by simpa using Nat.le_trans (ac02ToTC0_spec (F n) (hnox n)).2.2.2.1 (hsz n),
    fun n => by
      dsimp only
      have h1 : 1 ≤ (n + 2) ^ k := Nat.one_le_pow k (n + 2) (by omega)
      have hw := (ac02ToTC0_spec (F n) (hnox n)).2.2.2.2.1
      rw [Nat.one_mul]; exact Nat.le_trans hw h1,
    fun n x hx => by
      have hxlen : x.length = n := (ConstructiveKarpLipton.mem_wordsOfLen_iff n x).mp hx
      exact ((ac02ToTC0_spec (F n) (hnox n)).2.2.2.2.2 x).trans (hev n x hxlen)⟩

private theorem nat_log2_mul_le (a b : Nat) :
    Nat.log 2 (a * b) ≤ Nat.log 2 a + Nat.log 2 b + 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
      have h2 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) b
      have hprod : a * b < 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by
        rw [show Nat.log 2 a + Nat.log 2 b + 2 = (Nat.log 2 a + 1) + (Nat.log 2 b + 1) by omega,
          Nat.pow_add]
        exact Nat.mul_lt_mul'' h1 h2
      have hle : 2 ^ Nat.log 2 (a * b) ≤ a * b := Nat.pow_log_le_self 2 (Nat.mul_ne_zero ha hb)
      have hlt : 2 ^ Nat.log 2 (a * b) < 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) :=
        Nat.lt_of_le_of_lt hle hprod
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
      omega

private theorem nat_log2_pow_le (a : Nat) :
    ∀ k : Nat, Nat.log 2 (a ^ k) ≤ k * (Nat.log 2 a + 1)
  | 0 => by simp
  | k + 1 => by
      rw [Nat.pow_succ]
      have h1 := nat_log2_mul_le (a ^ k) a
      have ih := nat_log2_pow_le a k
      rw [Nat.add_mul, Nat.one_mul]
      omega

private theorem nat_log_two_le_log2 (m : Nat) : Nat.log 2 m ≤ Nat.log2 m := by
  by_cases hm : m = 0
  · subst hm; simp
  · exact (Nat.le_log2 hm).mpr (Nat.pow_log_le_self 2 hm)

/-- Every `InAC0NoXor` language lies in `InNC1` (via `ac02ToNC1`). -/
theorem inAC0NoXor_to_inNC1 {L : Word → Bool} (hL : InAC0NoXor L) : InNC1 L := by
  obtain ⟨d, k, F, hnox, hdep, hsz, hev⟩ := hL
  refine ⟨d * k, d * (k + 1), 2, k, fun n => ac02ToNC1 (F n),
    fun n => (ac02ToNC1_spec (F n) (hnox n)).1,
    fun n => ?_,
    fun n => Nat.le_trans (ac02ToNC1_spec (F n) (hnox n)).2.2.1 (Nat.mul_le_mul_left 2 (hsz n)),
    fun n x hx => ((ac02ToNC1_spec (F n) (hnox n)).2.2.2 x).trans
      (hev n x ((ConstructiveKarpLipton.mem_wordsOfLen_iff n x).mp hx))⟩
  have hlog_sz : Nat.log 2 (F n).size ≤ k * (Nat.log2 (n + 2) + 1) :=
    Nat.le_trans (Nat.log_mono_right (hsz n))
      (Nat.le_trans (nat_log2_pow_le (n + 2) k)
        (Nat.mul_le_mul_left k (Nat.add_le_add_right (nat_log_two_le_log2 (n + 2)) 1)))
  have hdep_le := (ac02ToNC1_spec (F n) (hnox n)).2.1
  calc (ac02ToNC1 (F n)).depth
    _ ≤ (F n).depth * (Nat.log 2 (F n).size + 1) := hdep_le
    _ ≤ d * (k * (Nat.log2 (n + 2) + 1) + 1) :=
        Nat.mul_le_mul (hdep n) (Nat.add_le_add_right hlog_sz 1)
    _ = d * k * Nat.log2 (n + 2) + d * (k + 1) := by
        simp only [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]; omega

/-- Unified function-class witnessing predicate indexed by `BoundArithTheory`. -/
def ClassWitnessable : BoundArithTheory → (Word → Word) → (Nat → Nat) → Prop
  | .v0, G, lenFn => AC0Witnessable G lenFn
  | .vtc0, G, lenFn => TC0Witnessable G lenFn
  | .vnc1, G, lenFn => NC1Witnessable G lenFn
  | .v1, G, lenFn => InBM_FP G ∧ ∀ x : Word, (G x).length = lenFn x.length

/-- Unified language-class membership predicate indexed by `BoundArithTheory`. -/
def InClassLang : BoundArithTheory → (Word → Bool) → Prop
  | .v0, L => InAC0NoXor L
  | .vtc0, L => InTC0 L
  | .vnc1, L => InNC1 L
  | .v1, L => InBM_P L

/-- Uniform `Σ^B_1`-witnessing dispatcher across all four second-order theories `V⁰, VTC⁰, VNC¹, V¹`. -/
theorem soProof_sigmaB1_witnessing (T : BoundArithTheory)
    (lenTerm : NumTerm) (φ : SigmaB0Form)
    (hpf : SecondOrderProof T [] [] [.bExStr 1 lenTerm φ]) :
    ∃ G : Word → Word,
      ClassWitnessable T G (fun n => lenTerm.evalLen (fun _ => 0) (singleLen n)) ∧
      ∀ x : Word, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) φ = true := by
  cases T with
  | v0 => exact v0Calc_sigmaB1_witnessing_in_ac0 lenTerm φ hpf
  | vtc0 => exact vtc0_sigmaB1_witnessing_in_tc0 lenTerm φ hpf
  | vnc1 => exact vnc1_sigmaB1_witnessing_in_nc1 lenTerm φ hpf
  | v1 =>
      obtain ⟨G, hbm, hlen, hsat⟩ := v1_sigmaB1_witnessing_in_bm_fp lenTerm φ hpf
      refine ⟨G, ⟨hbm, fun x => ?_⟩, hsat⟩
      have heq : (fun U => (singleStr x U).length) = singleLen x.length := by
        funext U; cases U <;> rfl
      simpa [NumTerm.eval, heq] using hlen x

/-- Every `V⁰`-provably-defined (`InUniformAC0`) language is polynomial-time decidable (`InBM_P`). -/
theorem inUniformAC0_to_inBM_P {L : Word → Bool} (h : InUniformAC0 L) : InBM_P L := by
  rcases h.2 with ⟨lenTerm, outTerm, φ, h1, h2, h3, h4, ⟨π⟩, hcorr⟩
  exact v1_provablyDefinesLang_to_inBM_P
    ⟨lenTerm, outTerm, φ, h1, h2, h3, h4, ⟨v0Calc_to_theory .v1 π⟩, hcorr⟩

/-- Every `VTC⁰`-provably-defined (`InUniformTC0`) language is polynomial-time decidable (`InBM_P`). -/
theorem inUniformTC0_to_inBM_P {L : Word → Bool} (h : InUniformTC0 L) : InBM_P L := by
  rcases h.2 with ⟨lenTerm, outTerm, φ, h1, h2, h3, h4, ⟨π⟩, hcorr⟩
  exact v1_provablyDefinesLang_to_inBM_P
    ⟨lenTerm, outTerm, φ, h1, h2, h3, h4, ⟨vnc1_to_v1 (vtc0_to_vnc1 π)⟩, hcorr⟩

/-- Every `VNC¹`-provably-defined (`InUniformNC1`) language is polynomial-time decidable (`InBM_P`). -/
theorem inUniformNC1_to_inBM_P {L : Word → Bool} (h : InUniformNC1 L) : InBM_P L := by
  rcases h.2 with ⟨lenTerm, outTerm, φ, h1, h2, h3, h4, ⟨π⟩, hcorr⟩
  exact v1_provablyDefinesLang_to_inBM_P
    ⟨lenTerm, outTerm, φ, h1, h2, h3, h4, ⟨vnc1_to_v1 π⟩, hcorr⟩

/-- Every `InTC0Wires` language admits polynomial-size `BoolCircuitDAG` circuits. -/
theorem inTC0Wires_to_boolDAG {L : Word → Bool} (hL : InTC0Wires L) :
    ∃ c k : Nat, ∀ n : Nat, ∃ D : BoolCircuitDAG,
      D.WellFormed ∧ D.varCount = n ∧ D.gates.length ≤ c * (n + 2) ^ k ∧
      ∀ x : Word, x.length = n → D.eval x = L x := by
  obtain ⟨c, k, hfam⟩ := inTC0Wires_implies_inPPoly hL
  refine ⟨c + 1, k, fun n => ?_⟩
  obtain ⟨C, henc, hwf, hvc, hev⟩ := hfam n
  have hdag_wf := oracleCircuitToBoolDAG_wellFormed C hwf
  have hdag_sz : (oracleCircuitToBoolDAG C).gates.length = C.gates.length + 1 :=
    oracleCircuitToBoolDAG_size C
  have hpow : (n + 1) ^ k ≤ (n + 2) ^ k := Nat.pow_le_pow_left (by omega) k
  have hG : C.gates.length ≤ c * (n + 2) ^ k :=
    Nat.le_trans (oracleCircuit_gates_length_le_encode C)
      (Nat.le_trans henc (Nat.mul_le_mul_left c hpow))
  have h1 : 1 ≤ (n + 2) ^ k := Nat.one_le_pow k (n + 2) (by omega)
  refine ⟨oracleCircuitToBoolDAG C, hdag_wf, hvc, ?_, fun x hx =>
    (oracleCircuitToBoolDAG_eval_any C hwf x).trans (hev x hx)⟩
  rw [hdag_sz, Nat.add_mul, Nat.one_mul]
  omega

/-- Every `InNC1` language admits polynomial-size `BoolCircuitDAG` circuits. -/
theorem inNC1_to_boolDAG {L : Word → Bool} (hL : InNC1 L) :
    ∃ c k : Nat, ∀ n : Nat, ∃ D : BoolCircuitDAG,
      D.WellFormed ∧ D.varCount = n ∧ D.gates.length ≤ c * (n + 2) ^ k ∧
      ∀ x : Word, x.length = n → D.eval x = L x := by
  obtain ⟨_cD, _dD, A, k, F, hwf, _hdep, hsz, hev⟩ := hL
  refine ⟨A, k, fun n => ?_⟩
  obtain ⟨hdag_wf, hdag_vc, hdag_sz, hdag_ev⟩ := nc1FormulaToBoolDAG_spec n (F n) (hwf n)
  exact ⟨nc1FormulaToBoolDAG n (F n), hdag_wf, hdag_vc, Nat.le_trans hdag_sz (hsz n),
    fun x hx => (hdag_ev x).trans (hev n x ((ConstructiveKarpLipton.mem_wordsOfLen_iff n x).mpr hx))⟩

end PNP.VTC0AndVNC1KPTWitnessing




