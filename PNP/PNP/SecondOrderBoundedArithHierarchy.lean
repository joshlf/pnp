/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 / MIT license as described in the file LICENSE.
-/
import PNP.SecondOrderBoundedArithWitnessingV1

/-!
# Cook–Nguyen Bounded Reverse Mathematics Hierarchy (`V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹` ↔ `AC⁰ ⊊ TC⁰ ⊆ NC¹ ⊆ P`)

This module completes the mechanization of Cook and Nguyen's *Logical Foundations of Proof
Complexity* (2010, Chapters V–IX) second-order bounded reverse mathematics hierarchy atop
`PNP.SecondOrderBoundedArithWitnessingV1`:

1. **Converse `BinaryMachine` `FP` & `P` Definability in `V¹` (`Section 3`):**
   Proves bounded-quantifier DAG induction (`v1_dag_from_ind`) from `Σ^B_1-IND` and `Σ^B_0-COMP`,
   encodes any clocked `BinaryMachine.Program` execution (`T = c * (|X₀| + 1)^d`) as a one-hot
   `(T + 2)`-row tableau (`bmDagNode`, `bmDag_sat_spec`), and establishes `bm_fp_definable_in_v1`,
   `bm_decider_definable_in_v1`, and the exact characterization
   `inBM_P_iff_provablyDefinesLang_v1 : InBM_P L ↔ ProvablyDefinesLang .v1 L`.
2. **Unconditional Separation `V⁰ ⊊ VTC⁰`, Complexity Hierarchy, & Collapses (`Section 4`):**
   Proves `v0_cannot_prove_parity_calc`, `v0_strictly_below_vtc0` (`V⁰ ⊊ VTC⁰`),
   `parity_in_uniform_tc0`, `ac0_strictly_below_tc0_sub_nc1_sub_p` (`AC⁰ ⊊ TC⁰ ⊆ NC¹ ⊆ P`),
   the reverse-mathematics collapse theorems `vtc0_eq_v1_implies_p_eq_tc0`,
   `vnc1_eq_v1_implies_p_eq_nc1`, `vtc0_eq_vnc1_implies_nc1_eq_tc0`, `vnc1_to_vtc0_of_bfv`,
   `vtc0_proves_bfv_implies_nc1_eq_tc0`, and the master synthesis
   `cook_nguyen_bounded_reverse_math_synthesis`.
-/

namespace PNP.SecondOrderBoundedArith

open PNP.ParisWilkieAC0FregeIndependence
open PNP.ThresholdAndNaturalProofsFrontier hiding Word
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice hiding Word

/-! ## Section 3: Converse `BinaryMachine` `FP` & `P` Definability in `V¹` (`FP/P → V¹`) -/

/-- Bounded-quantifier DAG node formula whose string queries to the inductively constructed witness
`Y` are guarded to strictly earlier indices (`t < iVar`), plus unguarded reads of input `X₀`. -/
private inductive DagForm : Type where
  | const (b : Bool)
  | eq (t₁ t₂ : NumTerm)
  | le (t₁ t₂ : NumTerm)
  | lt (t₁ t₂ : NumTerm)
  | memX0 (t : NumTerm)
  | memPrev (t : NumTerm)
  | neg (φ : DagForm)
  | and (φ ψ : DagForm)
  | or (φ ψ : DagForm)
  | bAll (x : Nat) (b : NumTerm) (φ : DagForm)
  | bEx (x : Nat) (b : NumTerm) (φ : DagForm)

private def DagForm.maxVar : DagForm → Nat
  | .const _ => 0
  | .eq t₁ t₂ | .le t₁ t₂ | .lt t₁ t₂ => max t₁.maxVar t₂.maxVar
  | .memX0 t | .memPrev t => t.maxVar
  | .neg φ => φ.maxVar
  | .and φ ψ | .or φ ψ => max φ.maxVar ψ.maxVar
  | .bAll x b φ | .bEx x b φ => max x (max b.maxVar φ.maxVar)

private def DagForm.hasStrVarZeroOnly : DagForm → Bool
  | .const _ => true
  | .eq t₁ t₂ | .le t₁ t₂ | .lt t₁ t₂ =>
      (numTermMaxStrVar t₁ == 0) && (numTermMaxStrVar t₂ == 0)
  | .memX0 t | .memPrev t => numTermMaxStrVar t == 0
  | .neg φ => φ.hasStrVarZeroOnly
  | .and φ ψ | .or φ ψ => φ.hasStrVarZeroOnly && ψ.hasStrVarZeroOnly
  | .bAll _ b φ | .bEx _ b φ => (numTermMaxStrVar b == 0) && φ.hasStrVarZeroOnly

private def DagForm.noBind (v : Nat) : DagForm → Bool
  | .const _ | .eq _ _ | .le _ _ | .lt _ _ | .memX0 _ | .memPrev _ => true
  | .neg φ => φ.noBind v
  | .and φ ψ | .or φ ψ => φ.noBind v && ψ.noBind v
  | .bAll x _ φ | .bEx x _ φ => (x != v) && φ.noBind v

private theorem dagForm_noBind_of_gt {v : Nat} :
    ∀ φ : DagForm, φ.maxVar < v → φ.noBind v = true
  | .const _, _ | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .memX0 _, _ | .memPrev _, _ => rfl
  | .neg φ, h => dagForm_noBind_of_gt φ h
  | .and φ ψ, h | .or φ ψ, h => by
      simp only [DagForm.maxVar, Nat.max_lt] at h
      simp only [DagForm.noBind, dagForm_noBind_of_gt φ h.1, dagForm_noBind_of_gt ψ h.2]; rfl
  | .bAll x _ φ, h | .bEx x _ φ, h => by
      simp only [DagForm.maxVar, Nat.max_lt] at h
      simp [DagForm.noBind, Nat.ne_of_lt h.1, dagForm_noBind_of_gt φ h.2.2]

private def DagForm.substVar (x y : Nat) : DagForm → DagForm
  | .const b => .const b
  | .eq t₁ t₂ => .eq (t₁.substNum x (.var y)) (t₂.substNum x (.var y))
  | .le t₁ t₂ => .le (t₁.substNum x (.var y)) (t₂.substNum x (.var y))
  | .lt t₁ t₂ => .lt (t₁.substNum x (.var y)) (t₂.substNum x (.var y))
  | .memX0 t => .memX0 (t.substNum x (.var y))
  | .memPrev t => .memPrev (t.substNum x (.var y))
  | .neg φ => .neg (φ.substVar x y)
  | .and φ ψ => .and (φ.substVar x y) (ψ.substVar x y)
  | .or φ ψ => .or (φ.substVar x y) (ψ.substVar x y)
  | .bAll z b φ => .bAll z (b.substNum x (.var y)) (if z = x then φ else φ.substVar x y)
  | .bEx z b φ => .bEx z (b.substNum x (.var y)) (if z = x then φ else φ.substVar x y)

private theorem dagForm_noBind_substVar (x y v : Nat) :
    ∀ φ : DagForm, φ.noBind v = true → (φ.substVar x y).noBind v = true
  | .const _, _ | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .memX0 _, _ | .memPrev _, _ => rfl
  | .neg φ, h => dagForm_noBind_substVar x y v φ h
  | .and φ ψ, h | .or φ ψ, h => by
      simp only [DagForm.noBind, Bool.and_eq_true] at h
      simp only [DagForm.substVar, DagForm.noBind, dagForm_noBind_substVar x y v φ h.1,
        dagForm_noBind_substVar x y v ψ h.2]; rfl
  | .bAll z b φ, h | .bEx z b φ, h => by
      simp only [DagForm.noBind, Bool.and_eq_true] at h
      dsimp only [DagForm.substVar, DagForm.noBind]
      split_ifs
      · simp [h.1, h.2]
      · simp [h.1, dagForm_noBind_substVar x y v φ h.2]

private def DagForm.size : DagForm → Nat
  | .const _ | .eq _ _ | .le _ _ | .lt _ _ | .memX0 _ | .memPrev _ => 1
  | .neg φ => 1 + φ.size
  | .and φ ψ | .or φ ψ => 1 + φ.size + ψ.size
  | .bAll _ _ φ | .bEx _ _ φ => 1 + φ.size

private theorem dagForm_size_substVar (x y : Nat) :
    ∀ φ : DagForm, (φ.substVar x y).size = φ.size
  | .const _ | .eq _ _ | .le _ _ | .lt _ _ | .memX0 _ | .memPrev _ => rfl
  | .neg φ => congrArg (1 + ·) (dagForm_size_substVar x y φ)
  | .and φ ψ | .or φ ψ => by
      dsimp only [DagForm.substVar, DagForm.size]
      rw [dagForm_size_substVar x y φ, dagForm_size_substVar x y ψ]
  | .bAll z _ φ | .bEx z _ φ => by
      dsimp only [DagForm.substVar, DagForm.size]
      split_ifs
      · rfl
      · exact congrArg (1 + ·) (dagForm_size_substVar x y φ)

private def DagForm.toSigmaB0 (Y : Nat) (iTerm : NumTerm) : DagForm → SigmaB0Form
  | .const b => .const b
  | .eq t₁ t₂ => .eq t₁ t₂
  | .le t₁ t₂ => .le t₁ t₂
  | .lt t₁ t₂ => .lt t₁ t₂
  | .memX0 t => .mem t 0
  | .memPrev t => .and (.lt t iTerm) (.mem t Y)
  | .neg φ => .neg (φ.toSigmaB0 Y iTerm)
  | .and φ ψ => .and (φ.toSigmaB0 Y iTerm) (ψ.toSigmaB0 Y iTerm)
  | .or φ ψ => .or (φ.toSigmaB0 Y iTerm) (ψ.toSigmaB0 Y iTerm)
  | .bAll x b φ => .bAll x b (φ.toSigmaB0 Y iTerm)
  | .bEx x b φ => .bEx x b (φ.toSigmaB0 Y iTerm)

private theorem dagForm_maxVar_le_toSigmaB0 (U : Nat) (iTerm : NumTerm) :
    ∀ φ : DagForm, φ.maxVar ≤ (φ.toSigmaB0 U iTerm).maxVar
  | .const _ => Nat.zero_le _
  | .eq _ _ | .le _ _ | .lt _ _ | .memX0 _ => Nat.le_refl _
  | .memPrev _ => by simp only [DagForm.maxVar, DagForm.toSigmaB0, SigmaB0Form.maxVar]; omega
  | .neg φ => dagForm_maxVar_le_toSigmaB0 U iTerm φ
  | .and φ ψ | .or φ ψ => by
      have h1 := dagForm_maxVar_le_toSigmaB0 U iTerm φ
      have h2 := dagForm_maxVar_le_toSigmaB0 U iTerm ψ
      simp only [DagForm.maxVar, DagForm.toSigmaB0, SigmaB0Form.maxVar]; omega
  | .bAll _ _ φ | .bEx _ _ φ => by
      have h1 := dagForm_maxVar_le_toSigmaB0 U iTerm φ
      simp only [DagForm.maxVar, DagForm.toSigmaB0, SigmaB0Form.maxVar]; omega

private theorem numTerm_hasStrVar_of_maxZero (t : NumTerm) (ht : numTermMaxStrVar t = 0)
    {U : Nat} (hU : U ≠ 0) : t.hasStrVar U = false := by
  induction t with
  | zero | one | var _ => rfl
  | len V =>
      dsimp only [numTermMaxStrVar] at ht
      dsimp only [NumTerm.hasStrVar]; subst ht; exact decide_eq_false (Ne.symm hU)
  | add t₁ t₂ ih₁ ih₂ | mul t₁ t₂ ih₁ ih₂ =>
      dsimp only [numTermMaxStrVar] at ht
      dsimp only [NumTerm.hasStrVar]
      rw [ih₁ (by omega), ih₂ (by omega)]; rfl

private theorem dagForm_toSigmaB0_hasStrVar (Y U : Nat) (iTerm : NumTerm)
    (hi : iTerm.hasStrVar U = false) (hUY : U ≠ Y) (hU0 : U ≠ 0) :
    ∀ φ : DagForm, φ.hasStrVarZeroOnly = true → (φ.toSigmaB0 Y iTerm).hasStrVar U = false
  | .const _, _ => rfl
  | .eq t₁ t₂, h | .le t₁ t₂, h | .lt t₁ t₂, h => by
      simp only [DagForm.hasStrVarZeroOnly, Bool.and_eq_true, beq_iff_eq] at h
      simp only [DagForm.toSigmaB0, SigmaB0Form.hasStrVar,
        numTerm_hasStrVar_of_maxZero t₁ h.1 hU0, numTerm_hasStrVar_of_maxZero t₂ h.2 hU0]; rfl
  | .memX0 t, h => by
      simp only [DagForm.hasStrVarZeroOnly, beq_iff_eq] at h
      simp only [DagForm.toSigmaB0, SigmaB0Form.hasStrVar,
        numTerm_hasStrVar_of_maxZero t h hU0, decide_eq_false (Ne.symm hU0)]; rfl
  | .memPrev t, h => by
      simp only [DagForm.hasStrVarZeroOnly, beq_iff_eq] at h
      simp only [DagForm.toSigmaB0, SigmaB0Form.hasStrVar, hi,
        numTerm_hasStrVar_of_maxZero t h hU0, decide_eq_false (Ne.symm hUY)]; rfl
  | .neg φ, h => dagForm_toSigmaB0_hasStrVar Y U iTerm hi hUY hU0 φ h
  | .and φ ψ, h | .or φ ψ, h => by
      simp only [DagForm.hasStrVarZeroOnly, Bool.and_eq_true] at h
      simp only [DagForm.toSigmaB0, SigmaB0Form.hasStrVar,
        dagForm_toSigmaB0_hasStrVar Y U iTerm hi hUY hU0 φ h.1,
        dagForm_toSigmaB0_hasStrVar Y U iTerm hi hUY hU0 ψ h.2]; rfl
  | .bAll _ b φ, h | .bEx _ b φ, h => by
      simp only [DagForm.hasStrVarZeroOnly, Bool.and_eq_true, beq_iff_eq] at h
      simp only [DagForm.toSigmaB0, SigmaB0Form.hasStrVar,
        numTerm_hasStrVar_of_maxZero b h.1 hU0,
        dagForm_toSigmaB0_hasStrVar Y U iTerm hi hUY hU0 φ h.2]; rfl

private theorem dagForm_toSigmaB0_renameStr (Y Z : Nat) (iTerm : NumTerm)
    (hi : iTerm.hasStrVar Y = false) (hY0 : Y ≠ 0) :
    ∀ φ : DagForm, φ.hasStrVarZeroOnly = true →
      sigmaB0RenameStr Y Z (φ.toSigmaB0 Y iTerm) = φ.toSigmaB0 Z iTerm
  | .const _, _ => rfl
  | .eq t₁ t₂, h | .le t₁ t₂, h | .lt t₁ t₂, h => by
      simp only [DagForm.hasStrVarZeroOnly, Bool.and_eq_true, beq_iff_eq] at h
      simp only [DagForm.toSigmaB0, sigmaB0RenameStr,
        numTermRenameStr_unused Y Z t₁ (numTerm_hasStrVar_of_maxZero t₁ h.1 hY0),
        numTermRenameStr_unused Y Z t₂ (numTerm_hasStrVar_of_maxZero t₂ h.2 hY0)]
  | .memX0 t, h => by
      simp only [DagForm.hasStrVarZeroOnly, beq_iff_eq] at h
      simp only [DagForm.toSigmaB0, sigmaB0RenameStr,
        numTermRenameStr_unused Y Z t (numTerm_hasStrVar_of_maxZero t h hY0),
        Ne.symm hY0, ↓reduceIte]
  | .memPrev t, h => by
      simp only [DagForm.hasStrVarZeroOnly, beq_iff_eq] at h
      simp only [DagForm.toSigmaB0, sigmaB0RenameStr,
        numTermRenameStr_unused Y Z t (numTerm_hasStrVar_of_maxZero t h hY0),
        numTermRenameStr_unused Y Z iTerm hi, ↓reduceIte]
  | .neg φ, h => congrArg SigmaB0Form.neg (dagForm_toSigmaB0_renameStr Y Z iTerm hi hY0 φ h)
  | .and φ ψ, h => by
      simp only [DagForm.hasStrVarZeroOnly, Bool.and_eq_true] at h
      exact congrArg₂ SigmaB0Form.and
        (dagForm_toSigmaB0_renameStr Y Z iTerm hi hY0 φ h.1)
        (dagForm_toSigmaB0_renameStr Y Z iTerm hi hY0 ψ h.2)
  | .or φ ψ, h => by
      simp only [DagForm.hasStrVarZeroOnly, Bool.and_eq_true] at h
      exact congrArg₂ SigmaB0Form.or
        (dagForm_toSigmaB0_renameStr Y Z iTerm hi hY0 φ h.1)
        (dagForm_toSigmaB0_renameStr Y Z iTerm hi hY0 ψ h.2)
  | .bAll _ b φ, h | .bEx _ b φ, h => by
      simp only [DagForm.hasStrVarZeroOnly, Bool.and_eq_true, beq_iff_eq] at h
      simp only [DagForm.toSigmaB0, sigmaB0RenameStr,
        numTermRenameStr_unused Y Z b (numTerm_hasStrVar_of_maxZero b h.1 hY0),
        dagForm_toSigmaB0_renameStr Y Z iTerm hi hY0 φ h.2]

private theorem dagForm_toSigmaB0_maxVar (Y₁ Y₂ : Nat) (iTerm : NumTerm) :
    ∀ φ : DagForm, (φ.toSigmaB0 Y₁ iTerm).maxVar = (φ.toSigmaB0 Y₂ iTerm).maxVar
  | .const _ | .eq _ _ | .le _ _ | .lt _ _ | .memX0 _ | .memPrev _ => rfl
  | .neg φ => dagForm_toSigmaB0_maxVar Y₁ Y₂ iTerm φ
  | .and φ ψ | .or φ ψ =>
      congrArg₂ max (dagForm_toSigmaB0_maxVar Y₁ Y₂ iTerm φ) (dagForm_toSigmaB0_maxVar Y₁ Y₂ iTerm ψ)
  | .bAll x b φ | .bEx x b φ =>
      congrArg (max x) (congrArg (max b.maxVar) (dagForm_toSigmaB0_maxVar Y₁ Y₂ iTerm φ))

private theorem evalSub_add (s : Nat → NumTerm) (ρ L : Nat → Nat) (a b : NumTerm) :
    evalSub s ρ L (.add a b) = evalSub s ρ L a + evalSub s ρ L b := rfl

private theorem evalSub_mul (s : Nat → NumTerm) (ρ L : Nat → Nat) (a b : NumTerm) :
    evalSub s ρ L (.mul a b) = evalSub s ρ L a * evalSub s ρ L b := rfl

private theorem evalSub_eq_of_vars (sa sb : Nat → NumTerm) (ρ L : Nat → Nat) (t : NumTerm)
    (haw : ∀ w, evalSub sa ρ L (.var w) = evalSub sb ρ L (.var w)) :
    evalSub sa ρ L t = evalSub sb ρ L t := by
  induction t with
  | zero | one | len _ => rfl
  | var w => exact haw w
  | add a b ia ib => rw [evalSub_add, evalSub_add, ia, ib]
  | mul a b ia ib => rw [evalSub_mul, evalSub_mul, ia, ib]

private theorem evalSub_substNum_var (x y : Nat) (sub₁ sub₂ : Nat → NumTerm)
    (ρ L : Nat → Nat) (t : NumTerm)
    (hsub : ∀ z, evalSub sub₁ ρ L (.var z) = evalSub sub₂ ρ L ((NumTerm.var z).substNum x (.var y))) :
    evalSub sub₁ ρ L t = evalSub sub₂ ρ L (t.substNum x (.var y)) := by
  induction t with
  | zero | one | len _ => rfl
  | var z => exact hsub z
  | add t₁ t₂ ih₁ ih₂ =>
      dsimp only [NumTerm.substNum]; rw [evalSub_add, evalSub_add, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ =>
      dsimp only [NumTerm.substNum]; rw [evalSub_mul, evalSub_mul, ih₁, ih₂]

private theorem dagForm_self_shape (Y v₁ v₂ : Nat) :
    ∀ ψ : DagForm, ψ.noBind v₁ = true → ψ.noBind v₂ = true →
      ∀ (sa sb : Nat → NumTerm),
        (∀ ρ L w, evalSub sa ρ L (.var w) = evalSub sb ρ L (.var w)) →
        (∀ ρ L, evalSub sa ρ L (.var v₁) = evalSub sb ρ L (.var v₂)) →
        SameArithShapeEnv [] sa sb (ψ.toSigmaB0 Y (.var v₁)) (ψ.toSigmaB0 Y (.var v₂))
  | .const _, _, _, _, _, _, _ => rfl
  | .eq t₁ t₂, _, _, sa, sb, haw, _ | .le t₁ t₂, _, _, sa, sb, haw, _
  | .lt t₁ t₂, _, _, sa, sb, haw, _ => fun ρ L _ => by
      rw [evalSub_eq_of_vars sa sb ρ L t₁ (haw ρ L), evalSub_eq_of_vars sa sb ρ L t₂ (haw ρ L)]
  | .memX0 t, _, _, sa, sb, haw, _ => ⟨rfl, fun ρ L _ => evalSub_eq_of_vars sa sb ρ L t (haw ρ L)⟩
  | .memPrev t, _, _, sa, sb, haw, hai =>
      ⟨fun ρ L _ => by rw [evalSub_eq_of_vars sa sb ρ L t (haw ρ L), hai ρ L],
       ⟨rfl, fun ρ L _ => evalSub_eq_of_vars sa sb ρ L t (haw ρ L)⟩⟩
  | .neg ψ, h1, h2, sa, sb, haw, hai => dagForm_self_shape Y v₁ v₂ ψ h1 h2 sa sb haw hai
  | .and ψ₁ ψ₂, h1, h2, sa, sb, haw, hai | .or ψ₁ ψ₂, h1, h2, sa, sb, haw, hai => by
      simp only [DagForm.noBind, Bool.and_eq_true] at h1 h2
      exact ⟨dagForm_self_shape Y v₁ v₂ ψ₁ h1.1 h2.1 sa sb haw hai,
        dagForm_self_shape Y v₁ v₂ ψ₂ h1.2 h2.2 sa sb haw hai⟩
  | .bAll u bu ψ, h1, h2, sa, sb, haw, hai | .bEx u bu ψ, h1, h2, sa, sb, haw, hai => by
      simp only [DagForm.noBind, Bool.and_eq_true, bne_iff_ne, ne_eq] at h1 h2
      refine ⟨fun ρ L _ => evalSub_eq_of_vars sa sb ρ L bu (haw ρ L),
       fun su => dagForm_self_shape Y v₁ v₂ ψ h1.2 h2.2 (updateEnv sa u su) (updateEnv sb u su)
        (fun ρ L w => by
          by_cases hwu : w = u
          · subst hwu; simp [evalSub, NumTerm.evalLen, updateEnv_same]
          · have h := haw ρ L w
            simpa [evalSub, NumTerm.evalLen, updateEnv_ne _ _ hwu] using h)
        (fun ρ L => by
          have h := hai ρ L
          simpa [evalSub, NumTerm.evalLen, updateEnv_ne _ _ (Ne.symm h1.1),
            updateEnv_ne _ _ (Ne.symm h2.1)] using h)⟩

private theorem dagForm_substVar_shape (Y x y v₁ v₂ : Nat)
    (sub₁ sub₂ : Nat → NumTerm)
    (hsub : ∀ ρ L z, evalSub sub₁ ρ L (.var z) = evalSub sub₂ ρ L ((NumTerm.var z).substNum x (.var y)))
    (hi : ∀ ρ L, evalSub sub₁ ρ L (.var v₁) = evalSub sub₂ ρ L (.var v₂)) :
    ∀ φ : DagForm, φ.noBind y = true → φ.noBind v₁ = true → φ.noBind v₂ = true →
      SameArithShapeEnv [] sub₁ sub₂ (φ.toSigmaB0 Y (.var v₁)) ((φ.substVar x y).toSigmaB0 Y (.var v₂))
  | .const _, _, _, _ => rfl
  | .eq t₁ t₂, _, _, _ | .le t₁ t₂, _, _, _ | .lt t₁ t₂, _, _, _ => fun ρ L _ => by
      rw [evalSub_substNum_var x y sub₁ sub₂ ρ L t₁ (hsub ρ L),
        evalSub_substNum_var x y sub₁ sub₂ ρ L t₂ (hsub ρ L)]
  | .memX0 t, _, _, _ => ⟨rfl, fun ρ L _ => evalSub_substNum_var x y sub₁ sub₂ ρ L t (hsub ρ L)⟩
  | .memPrev t, _, _, _ =>
      ⟨fun ρ L _ => by rw [evalSub_substNum_var x y sub₁ sub₂ ρ L t (hsub ρ L), hi ρ L],
       ⟨rfl, fun ρ L _ => evalSub_substNum_var x y sub₁ sub₂ ρ L t (hsub ρ L)⟩⟩
  | .neg φ, hy, h1, h2 => dagForm_substVar_shape Y x y v₁ v₂ sub₁ sub₂ hsub hi φ hy h1 h2
  | .and φ ψ, hy, h1, h2 | .or φ ψ, hy, h1, h2 => by
      simp only [DagForm.noBind, Bool.and_eq_true] at hy h1 h2
      exact ⟨dagForm_substVar_shape Y x y v₁ v₂ sub₁ sub₂ hsub hi φ hy.1 h1.1 h2.1,
        dagForm_substVar_shape Y x y v₁ v₂ sub₁ sub₂ hsub hi ψ hy.2 h1.2 h2.2⟩
  | .bAll z b φ, hy, h1, h2 | .bEx z b φ, hy, h1, h2 => by
      simp only [DagForm.noBind, Bool.and_eq_true, bne_iff_ne, ne_eq] at hy h1 h2
      refine ⟨fun ρ L _ => evalSub_substNum_var x y sub₁ sub₂ ρ L b (hsub ρ L), fun s => ?_⟩
      by_cases hzx : z = x
      · subst hzx; simp only [↓reduceIte]
        exact dagForm_self_shape Y v₁ v₂ φ h1.2 h2.2 (updateEnv sub₁ z s) (updateEnv sub₂ z s)
          (fun ρ L w => by
            by_cases hwz : w = z
            · subst hwz; simp [evalSub, NumTerm.evalLen, updateEnv_same]
            · have h := hsub ρ L w
              simpa [evalSub, NumTerm.evalLen, NumTerm.substNum, hwz, updateEnv_ne _ _ hwz] using h)
          (fun ρ L => by
            have h := hi ρ L
            simpa [evalSub, NumTerm.evalLen, updateEnv_ne _ _ (Ne.symm h1.1),
              updateEnv_ne _ _ (Ne.symm h2.1)] using h)
      · simp only [hzx, ↓reduceIte]
        refine dagForm_substVar_shape Y x y v₁ v₂ (updateEnv sub₁ z s) (updateEnv sub₂ z s)
          (fun ρ L w => ?_) (fun ρ L => ?_) φ hy.2 h1.2 h2.2
        · by_cases hwz : w = z
          · subst hwz
            simp [evalSub, NumTerm.evalLen, NumTerm.substNum, hzx, updateEnv_same]
          · have h := hsub ρ L w
            by_cases hwx : w = x
            · subst hwx
              simpa [evalSub, NumTerm.evalLen, NumTerm.substNum, updateEnv_ne _ _ hwz,
                updateEnv_ne _ _ (Ne.symm hy.1)] using h
            · simpa [evalSub, NumTerm.evalLen, NumTerm.substNum, hwx, updateEnv_ne _ _ hwz] using h
        · have h := hi ρ L
          simpa [evalSub, NumTerm.evalLen, updateEnv_ne _ _ (Ne.symm h1.1),
            updateEnv_ne _ _ (Ne.symm h2.1)] using h

private def v0BAllIffCong {Γ : List SigmaB0Form} (x : Nat) (b : NumTerm) (φ₁ φ₂ : SigmaB0Form)
    (m₁ m₂ : Nat → SigmaB0Form)
    (hs₁ : ∀ z, max b.maxVar (max (max φ₁.maxVar φ₂.maxVar) (listMaxVar Γ)) < z →
      SameArithShapeEnv [] (updateEnv NumTerm.var x (.var z)) NumTerm.var φ₁ (m₁ z))
    (hs₂ : ∀ z, max b.maxVar (max (max φ₁.maxVar φ₂.maxVar) (listMaxVar Γ)) < z →
      SameArithShapeEnv [] (updateEnv NumTerm.var x (.var z)) NumTerm.var φ₂ (m₂ z))
    (hiff : ∀ z, max b.maxVar (max (max φ₁.maxVar φ₂.maxVar) (listMaxVar Γ)) < z →
      V0ExtProof (.lt (.var z) b :: Γ) [(m₁ z).iff (m₂ z)]) :
    V0ExtProof Γ [(SigmaB0Form.bAll x b φ₁).iff (.bAll x b φ₂)] := by
  refine .andR _ _ (v0ImpR _ _ ?_) (v0ImpR _ _ ?_)
  · refine v0BAllIntro x b φ₂ m₂
      (fun z hz => hs₂ z (by simp only [Nat.max_lt, SigmaB0Form.maxVar, listMaxVar] at hz; omega))
      (fun z hz => by
        have hz' : max b.maxVar (max (max φ₁.maxVar φ₂.maxVar) (listMaxVar Γ)) < z := by
          simp only [Nat.max_lt, SigmaB0Form.maxVar, listMaxVar] at hz; omega
        exact v0W (v0BAllUse (Γ := .lt (.var z) b :: Γ) x b (.var z) φ₁ (m₁ z) (hs₁ z hz')
            (v0W (.ax (.lt (.var z) b)) (by v0mem) (by v0mem))
            (v0Cut1 ((m₁ z).iff (m₂ z)) (v0W (hiff z hz') (by v0mem) (by v0mem))
              (v0W (buildV0ExtTT (v0EnvOf [m₁ z, m₂ z]) 2
                [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0mem) (by v0mem))))
          (by v0mem) (fun _ h => h))
  · refine v0BAllIntro x b φ₁ m₁
      (fun z hz => hs₁ z (by simp only [Nat.max_lt, SigmaB0Form.maxVar, listMaxVar] at hz; omega))
      (fun z hz => by
        have hz' : max b.maxVar (max (max φ₁.maxVar φ₂.maxVar) (listMaxVar Γ)) < z := by
          simp only [Nat.max_lt, SigmaB0Form.maxVar, listMaxVar] at hz; omega
        exact v0W (v0BAllUse (Γ := .lt (.var z) b :: Γ) x b (.var z) φ₂ (m₂ z) (hs₂ z hz')
            (v0W (.ax (.lt (.var z) b)) (by v0mem) (by v0mem))
            (v0Cut1 ((m₁ z).iff (m₂ z)) (v0W (hiff z hz') (by v0mem) (by v0mem))
              (v0W (buildV0ExtTT (v0EnvOf [m₁ z, m₂ z]) 2
                [.atom 1, .iff (.atom 0) (.atom 1)] [.atom 0] rfl) (by v0mem) (by v0mem))))
          (by v0mem) (fun _ h => h))

private def v0_dag_congr (W Z x i : Nat) (Γ : List SigmaB0Form)
    (hix : .lt (.var i) (.add (.var x) .one) ∈ Γ)
    (hAgree : ∀ t : NumTerm, V0ExtProof (.lt t (.var x) :: Γ) [(SigmaB0Form.mem t W).iff (.mem t Z)]) :
    ∀ φ : DagForm, φ.noBind i = true →
      V0ExtProof Γ [(φ.toSigmaB0 W (.var i)).iff (φ.toSigmaB0 Z (.var i))]
  | .const _, _ | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .memX0 _, _ =>
      v0W (buildV0ExtTT (v0EnvOf [_]) 1 [] [.iff (.atom 0) (.atom 0)] rfl) (by v0mem) (by v0mem)
  | .memPrev t, _ =>
      v0CaseSplit (.lt t (.var i))
        (v0Cut1 (.lt t (.var x))
          (v0Arith2 (.lt t (.var i)) (.lt (.var i) (.add (.var x) .one)) (.lt t (.var x))
            rfl rfl rfl (fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
            (by simp) (by simp [hix]) (by simp))
          (v0Cut1 ((SigmaB0Form.mem t W).iff (.mem t Z))
            (v0W (hAgree t) (by v0mem) (by v0mem))
            (v0W (buildV0ExtTT (v0EnvOf [.lt t (.var i), .mem t W, .mem t Z]) 3
              [.iff (.atom 1) (.atom 2)]
              [.iff (.and (.atom 0) (.atom 1)) (.and (.atom 0) (.atom 2))] rfl)
              (by v0mem) (by v0mem))))
        (v0W (buildV0ExtTT (v0EnvOf [.lt t (.var i), .mem t W, .mem t Z]) 3
          [.neg (.atom 0)]
          [.iff (.and (.atom 0) (.atom 1)) (.and (.atom 0) (.atom 2))] rfl)
          (by v0mem) (by v0mem))
  | .neg φ, hi =>
      v0Cut1 _ (v0_dag_congr W Z x i Γ hix hAgree φ hi)
        (v0W (buildV0ExtTT (v0EnvOf [φ.toSigmaB0 W (.var i), φ.toSigmaB0 Z (.var i)]) 2
          [.iff (.atom 0) (.atom 1)] [.iff (.neg (.atom 0)) (.neg (.atom 1))] rfl)
          (by v0mem) (by v0mem))
  | .and φ ψ, hi => by
      simp only [DagForm.noBind, Bool.and_eq_true] at hi
      exact v0Cut1 _ (v0_dag_congr W Z x i Γ hix hAgree φ hi.1)
        (v0Cut1 _ (v0W (v0_dag_congr W Z x i Γ hix hAgree ψ hi.2) (by v0mem) (by v0mem))
          (v0W (buildV0ExtTT (v0EnvOf [φ.toSigmaB0 W (.var i), φ.toSigmaB0 Z (.var i),
              ψ.toSigmaB0 W (.var i), ψ.toSigmaB0 Z (.var i)]) 4
            [.iff (.atom 0) (.atom 1), .iff (.atom 2) (.atom 3)]
            [.iff (.and (.atom 0) (.atom 2)) (.and (.atom 1) (.atom 3))] rfl)
            (by v0mem) (by v0mem)))
  | .or φ ψ, hi => by
      simp only [DagForm.noBind, Bool.and_eq_true] at hi
      exact v0Cut1 _ (v0_dag_congr W Z x i Γ hix hAgree φ hi.1)
        (v0Cut1 _ (v0W (v0_dag_congr W Z x i Γ hix hAgree ψ hi.2) (by v0mem) (by v0mem))
          (v0W (buildV0ExtTT (v0EnvOf [φ.toSigmaB0 W (.var i), φ.toSigmaB0 Z (.var i),
              ψ.toSigmaB0 W (.var i), ψ.toSigmaB0 Z (.var i)]) 4
            [.iff (.atom 0) (.atom 1), .iff (.atom 2) (.atom 3)]
            [.iff (.or (.atom 0) (.atom 2)) (.or (.atom 1) (.atom 3))] rfl)
            (by v0mem) (by v0mem)))
  | .bAll v b φ, hi => by
      simp only [DagForm.noBind, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
      refine v0BAllIffCong v b (φ.toSigmaB0 W (.var i)) (φ.toSigmaB0 Z (.var i))
        (fun z => (φ.substVar v z).toSigmaB0 W (.var i))
        (fun z => (φ.substVar v z).toSigmaB0 Z (.var i))
        (fun z hz => dagForm_substVar_shape W v z i i (updateEnv NumTerm.var v (.var z)) NumTerm.var
          (fun ρ L w => by
            by_cases hw : w = v
            · subst hw; simp [evalSub, NumTerm.substNum, updateEnv_same]
            · simp [evalSub, NumTerm.substNum, hw])
          (fun ρ L => by simp [evalSub, updateEnv_ne _ _ (Ne.symm hi.1)])
          φ (dagForm_noBind_of_gt φ (by have := dagForm_maxVar_le_toSigmaB0 W (.var i) φ; omega)) hi.2 hi.2)
        (fun z hz => dagForm_substVar_shape Z v z i i (updateEnv NumTerm.var v (.var z)) NumTerm.var
          (fun ρ L w => by
            by_cases hw : w = v
            · subst hw; simp [evalSub, NumTerm.substNum, updateEnv_same]
            · simp [evalSub, NumTerm.substNum, hw])
          (fun ρ L => by simp [evalSub, updateEnv_ne _ _ (Ne.symm hi.1)])
          φ (dagForm_noBind_of_gt φ (by have := dagForm_maxVar_le_toSigmaB0 Z (.var i) φ; omega)) hi.2 hi.2)
        (fun z _ => v0_dag_congr W Z x i (.lt (.var z) b :: Γ) (List.mem_cons_of_mem _ hix)
          (fun t => v0W (hAgree t) (by v0mem) (by v0mem))
          (φ.substVar v z) (dagForm_noBind_substVar v z i φ hi.2))
  | .bEx v b φ, hi => by
      simp only [DagForm.noBind, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
      refine v0BExIffCong v b (φ.toSigmaB0 W (.var i)) (φ.toSigmaB0 Z (.var i))
        (fun z => (φ.substVar v z).toSigmaB0 W (.var i))
        (fun z => (φ.substVar v z).toSigmaB0 Z (.var i))
        (fun z hz => dagForm_substVar_shape W v z i i (updateEnv NumTerm.var v (.var z)) NumTerm.var
          (fun ρ L w => by
            by_cases hw : w = v
            · subst hw; simp [evalSub, NumTerm.substNum, updateEnv_same]
            · simp [evalSub, NumTerm.substNum, hw])
          (fun ρ L => by simp [evalSub, updateEnv_ne _ _ (Ne.symm hi.1)])
          φ (dagForm_noBind_of_gt φ (by have := dagForm_maxVar_le_toSigmaB0 W (.var i) φ; omega)) hi.2 hi.2)
        (fun z hz => dagForm_substVar_shape Z v z i i (updateEnv NumTerm.var v (.var z)) NumTerm.var
          (fun ρ L w => by
            by_cases hw : w = v
            · subst hw; simp [evalSub, NumTerm.substNum, updateEnv_same]
            · simp [evalSub, NumTerm.substNum, hw])
          (fun ρ L => by simp [evalSub, updateEnv_ne _ _ (Ne.symm hi.1)])
          φ (dagForm_noBind_of_gt φ (by have := dagForm_maxVar_le_toSigmaB0 Z (.var i) φ; omega)) hi.2 hi.2)
        (fun z _ => v0_dag_congr W Z x i (.lt (.var z) b :: Γ) (List.mem_cons_of_mem _ hix)
          (fun t => v0W (hAgree t) (by v0mem) (by v0mem))
          (φ.substVar v z) (dagForm_noBind_substVar v z i φ hi.2))
termination_by φ => φ.size
decreasing_by all_goals (try simp only [DagForm.size, dagForm_size_substVar]; omega)

private def dagAxiomForm (nTerm : NumTerm) (iVar : Nat) (node : DagForm) (Y : Nat) : SigmaB0Form :=
  .bAll iVar nTerm (.iff (.mem (.var iVar) Y) (node.toSigmaB0 Y (.var iVar)))

private def v1_dag_from_ind (nTerm : NumTerm) (iVar : Nat) (node : DagForm)
    (hn0 : numTermMaxStrVar nTerm = 0) (hn_fresh : nTerm.maxVar < iVar)
    (hnode0 : node.hasStrVarZeroOnly = true) (hnoI : node.noBind iVar = true) :
    V1Proof [] [] [.bExStr 1 nTerm (dagAxiomForm nTerm iVar node 1)] := by
  let Z := 2
  let W := 3
  have h1n : nTerm.hasStrVar 1 = false := numTerm_hasStrVar_of_maxZero nTerm hn0 (by omega)
  have h2n : nTerm.hasStrVar Z = false := numTerm_hasStrVar_of_maxZero nTerm hn0 (by omega)
  have h3n : nTerm.hasStrVar W = false := numTerm_hasStrVar_of_maxZero nTerm hn0 (by omega)
  let mkPref (U : Nat) (bTerm : NumTerm) : SigmaB0Form :=
    .bAll iVar bTerm (.iff (.mem (.var iVar) U) (node.toSigmaB0 U (.var iVar)))
  let x := max iVar (max nTerm.maxVar (node.toSigmaB0 0 (.var iVar)).maxVar) + 1
  let φ : SigmaB0Form := mkPref 1 (.var x)
  have hRenPref : ∀ U : Nat, sigmaB0RenameStr 1 U φ = mkPref U (.var x) := fun U => by
    dsimp only [φ, mkPref, sigmaB0RenameStr, numTermRenameStr, SigmaB0Form.iff, SigmaB0Form.imp]
    rw [dagForm_toSigmaB0_renameStr 1 U (.var iVar) rfl (by omega) node hnode0]; simp
  have hPrefShape : ∀ (U : Nat) (t : NumTerm),
      SameArithShapeEnv [] (updateEnv NumTerm.var x t) NumTerm.var (mkPref U (.var x)) (mkPref U t) :=
    fun U t =>
      ⟨fun _ _ _ => by simp, fun si => by
        have hnode : (node.toSigmaB0 U (.var iVar)).maxVar < x := by
          rw [dagForm_toSigmaB0_maxVar U 0 (.var iVar)]; dsimp only [x]; omega
        have hi : iVar < x := by dsimp only [x]; omega
        have hmem : SameArithShapeEnv [] (updateEnv (updateEnv NumTerm.var x t) iVar si)
            (updateEnv NumTerm.var iVar si) (.mem (.var iVar) U) (.mem (.var iVar) U) :=
          ⟨rfl, fun _ _ _ => by simp⟩
        have hnd : SameArithShapeEnv [] (updateEnv (updateEnv NumTerm.var x t) iVar si)
            (updateEnv NumTerm.var iVar si) (node.toSigmaB0 U (.var iVar)) (node.toSigmaB0 U (.var iVar)) :=
          sameArithShapeEnv_self [] _ _ _ fun y hy _ _ _ => by
            by_cases hyi : y = iVar
            · subst hyi; simp [updateEnv]
            · rw [updateEnv_ne _ _ hyi, updateEnv_ne _ _ hyi, updateEnv_ne _ _ (by omega : y ≠ x)]
        exact ⟨⟨hmem, hnd⟩, ⟨hnd, hmem⟩⟩⟩
  have hNodeAtShape : ∀ (U i : Nat), node.maxVar < i →
      SameArithShapeEnv [] (updateEnv NumTerm.var iVar (.var i)) NumTerm.var
        (node.toSigmaB0 U (.var iVar)) ((node.substVar iVar i).toSigmaB0 U (.var i)) :=
    fun U i hi =>
      dagForm_substVar_shape U iVar i iVar i (updateEnv NumTerm.var iVar (.var i)) NumTerm.var
        (fun ρ L w => by
          by_cases hw : w = iVar
          · subst hw; simp [evalSub, NumTerm.substNum, updateEnv_same]
          · simp [evalSub, NumTerm.substNum, hw])
        (fun ρ L => by simp [evalSub, updateEnv_same])
        node (dagForm_noBind_of_gt node hi) hnoI (dagForm_noBind_of_gt node hi)
  have hφ_has3 : φ.hasStrVar W = false := by
    dsimp only [φ, mkPref, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
    have h := dagForm_toSigmaB0_hasStrVar 1 W (.var iVar) rfl (by omega) (by omega) node hnode0
    simp [h, W]
  have hInd : V1Proof [] [] [.bExStr 1 nTerm (φ.substNum x nTerm)] := by
    refine .indSigmaB1 rfl x nTerm nTerm 1 Z φ
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      (by dsimp only [x]; omega) (by dsimp only [x]; omega)
      (fun _ h => by cases h) h2n h2n (fun _ h => by cases h) (fun _ h => by cases h)
      (Or.inr (by
        dsimp only [φ, mkPref, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
        have h := dagForm_toSigmaB0_hasStrVar 1 Z (.var iVar) rfl (by omega) (by omega) node hnode0
        simp [h, Z]))
      h1n ?_ ?_
    · let j0 := nTerm.maxVar + 1
      refine .cutSigmaB1 W W nTerm (.bAll j0 nTerm (.iff (.mem (.var j0) W) (.const false)))
        (fun _ h => by cases h) h3n (fun _ h => by cases h)
        (fun δ hδ => by
          rcases List.mem_singleton.mp hδ with rfl
          have hsub := sigmaB0Form_hasStrVar_substNum W x .zero φ hφ_has3 rfl
          simp [SigmaB1Form.hasStrVar, h3n, hsub, W])
        (Or.inl rfl)
        (.comp W nTerm (.const false) j0 (by dsimp only [j0]; omega) h3n rfl) ?_
      refine .exStrRename 1 W nTerm (φ.substNum x .zero) List.mem_cons_self ?_
      rw [sigmaB0RenameStr_substNum, hRenPref W]
      dsimp only [numTermRenameStr]
      refine soV0ExtSingle (v0Cut1 (mkPref W .zero) ?_
        (v0W (v0SubstShape x .zero (mkPref W (.var x)) (mkPref W .zero) (hPrefShape W .zero)).2
          (by v0mem) (by v0mem)))
      exact v0BAllIntro iVar .zero _ (fun i => .iff (.mem (.var i) W) ((node.substVar iVar i).toSigmaB0 W (.var i)))
        (fun i hi => by
          have hni : node.maxVar < i := by
            have hle := dagForm_maxVar_le_toSigmaB0 W (.var iVar) node
            simp only [SigmaB0Form.maxVar, SigmaB0Form.iff, SigmaB0Form.imp, Nat.max_lt] at hi; omega
          exact ⟨⟨⟨rfl, fun _ _ _ => by simp⟩, hNodeAtShape W i hni⟩,
            ⟨hNodeAtShape W i hni, ⟨rfl, fun _ _ _ => by simp⟩⟩⟩)
        (fun i _ => v0W (v0ArithFalse (.lt (.var i) .zero) rfl fun _ _ => by
          simp [satArithAtom, NumTerm.evalLen]) (by v0mem) (by v0mem))
    · rw [hRenPref Z]
      have hix : iVar ≠ x := by dsimp only [x]; omega
      let ψW : SigmaB0Form :=
        .or (.and (.lt (.var iVar) (.var x)) (.mem (.var iVar) Z))
            (.and (.eq (.var iVar) (.var x)) (node.toSigmaB0 Z (.var iVar)))
      have hW_ψW : ψW.hasStrVar W = false := by
        dsimp only [ψW, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
        have h := dagForm_toSigmaB0_hasStrVar Z W (.var iVar) rfl (by omega) (by omega) node hnode0
        simp [h, Z, W]
      let defW : SigmaB0Form := .bAll iVar nTerm (.iff (.mem (.var iVar) W) ψW)
      refine .cutSigmaB1 W W nTerm defW
        (fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact ⟨by omega, h3n⟩)
        h3n
        (fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | h1
          · simp [SigmaB0Form.hasStrVar, NumTerm.hasStrVar, h3n]
          · rcases List.mem_singleton.mp h1 with rfl
            dsimp only [mkPref, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
            have h := dagForm_toSigmaB0_hasStrVar Z W (.var iVar) rfl (by omega) (by omega) node hnode0
            simp [h, Z, W])
        (fun δ hδ => by
          rcases List.mem_singleton.mp hδ with rfl
          have hsub := sigmaB0Form_hasStrVar_substNum W x (.add (.var x) .one) φ hφ_has3 rfl
          simp [SigmaB1Form.hasStrVar, h3n, hsub, W])
        (Or.inl rfl) (.comp W nTerm ψW iVar hn_fresh h3n hW_ψW) ?_
      rw [sigmaB0RenameStr_self]
      refine .exStrRename 1 W nTerm (φ.substNum x (.add (.var x) .one)) List.mem_cons_self ?_
      rw [sigmaB0RenameStr_substNum, hRenPref W]
      dsimp only [numTermRenameStr]
      let Γs : List SigmaB0Form := [defW, .lt (.var x) nTerm, mkPref Z (.var x)]
      refine soV0ExtSingle (v0Cut1 (mkPref W (.add (.var x) .one)) ?_
        (v0W (v0SubstShape x (.add (.var x) .one) (mkPref W (.var x))
          (mkPref W (.add (.var x) .one)) (hPrefShape W (.add (.var x) .one))).2
          (by v0mem) (by v0mem)))
      have hDefT : ∀ t : NumTerm,
          V0ExtProof (.lt t nTerm :: Γs)
            [(SigmaB0Form.mem t W).iff (.or (.and (.lt t (.var x)) (.mem t Z))
              (.and (.eq t (.var x)) ((node.toSigmaB0 Z (.var iVar)).substNum iVar t)))] := fun t =>
        v0W (Γ := defW :: [.lt t nTerm])
          (v0BAllUse iVar nTerm t (.iff (.mem (.var iVar) W) ψW)
            (.iff (.mem t W) (.or (.and (.lt t (.var x)) (.mem t Z))
              (.and (.eq t (.var x)) ((node.toSigmaB0 Z (.var iVar)).substNum iVar t))))
            (by
              have hlt : SameArithShapeEnv [] (updateEnv NumTerm.var iVar t) NumTerm.var
                  (.lt (.var iVar) (.var x)) (.lt t (.var x)) := fun _ _ _ => by
                simp [updateEnv_ne _ _ (Ne.symm hix)]
              have heq : SameArithShapeEnv [] (updateEnv NumTerm.var iVar t) NumTerm.var
                  (.eq (.var iVar) (.var x)) (.eq t (.var x)) := fun _ _ _ => by
                simp [updateEnv_ne _ _ (Ne.symm hix)]
              have hnd := sameArithShapeEnv_to_substNum iVar t (node.toSigmaB0 Z (.var iVar))
              exact ⟨⟨⟨rfl, fun _ _ _ => by simp⟩, ⟨⟨hlt, ⟨rfl, fun _ _ _ => by simp⟩⟩, ⟨heq, hnd⟩⟩⟩,
                ⟨⟨⟨hlt, ⟨rfl, fun _ _ _ => by simp⟩⟩, ⟨heq, hnd⟩⟩, ⟨rfl, fun _ _ _ => by simp⟩⟩⟩)
            (v0W (.ax (.lt t nTerm)) (by v0mem) (by v0mem))
            (v0W (.ax _) (by v0mem) (by v0mem)))
          (by dsimp only [Γs]; v0mem) (fun _ h => h)
      have hAgreeT : ∀ t : NumTerm,
          V0ExtProof (.lt t (.var x) :: Γs) [(SigmaB0Form.mem t W).iff (.mem t Z)] := fun t =>
        v0Cut1 (.lt t nTerm)
          (v0Arith2 (.lt t (.var x)) (.lt (.var x) nTerm) (.lt t nTerm)
            rfl rfl rfl (fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
            (by simp) (by dsimp only [Γs]; simp) (by simp))
          (v0Cut1 _ (v0W (hDefT t) (by dsimp only [Γs]; v0mem) (by v0mem))
            (v0Cut1 (.neg (.eq t (.var x)))
              (.negR _ (v0ArithBot2 (.lt t (.var x)) (.eq t (.var x)) rfl rfl fun ρ L h1 h2 => by
                dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega))
              (v0W (buildV0ExtTT (v0EnvOf [.mem t W, .lt t (.var x), .mem t Z, .eq t (.var x),
                  (node.toSigmaB0 Z (.var iVar)).substNum iVar t]) 5
                [.iff (.atom 0) (.or (.and (.atom 1) (.atom 2)) (.and (.atom 3) (.atom 4))),
                 .atom 1, .neg (.atom 3)] [.iff (.atom 0) (.atom 2)] rfl)
                (by dsimp only [Γs]; v0mem) (by v0mem))))
      refine v0BAllIntro iVar (.add (.var x) .one) _
        (fun i => .iff (.mem (.var i) W) ((node.substVar iVar i).toSigmaB0 W (.var i)))
        (fun i hi => by
          have hni : node.maxVar < i := by
            have hle := dagForm_maxVar_le_toSigmaB0 W (.var iVar) node
            simp only [SigmaB0Form.maxVar, SigmaB0Form.iff, SigmaB0Form.imp, Nat.max_lt] at hi; omega
          exact ⟨⟨⟨rfl, fun _ _ _ => by simp⟩, hNodeAtShape W i hni⟩,
            ⟨hNodeAtShape W i hni, ⟨rfl, fun _ _ _ => by simp⟩⟩⟩)
        (fun i hi => by
          have hni : node.maxVar < i := by
            have hle := dagForm_maxVar_le_toSigmaB0 W (.var iVar) node
            simp only [SigmaB0Form.maxVar, SigmaB0Form.iff, SigmaB0Form.imp, Nat.max_lt] at hi; omega
          have hNodeCong : V0ExtProof (.lt (.var i) (.add (.var x) .one) :: Γs)
              [((node.substVar iVar i).toSigmaB0 W (.var i)).iff
               ((node.substVar iVar i).toSigmaB0 Z (.var i))] :=
            v0_dag_congr W Z x i _ List.mem_cons_self
              (fun t => v0W (hAgreeT t) (by v0mem) (by v0mem))
              (node.substVar iVar i)
              (dagForm_noBind_substVar iVar i i node (dagForm_noBind_of_gt node hni))
          have hWZ : V0ExtProof (.lt (.var i) (.add (.var x) .one) :: Γs)
              [(SigmaB0Form.mem (.var i) W).iff ((node.substVar iVar i).toSigmaB0 Z (.var i))] := by
            refine v0CaseSplit (.lt (.var i) (.var x)) ?_ ?_
            · have hZ : V0ExtProof (.lt (.var i) (.var x) :: .lt (.var i) (.add (.var x) .one) :: Γs)
                  [(SigmaB0Form.mem (.var i) Z).iff ((node.substVar iVar i).toSigmaB0 Z (.var i))] :=
                v0W (Γ := mkPref Z (.var x) :: [.lt (.var i) (.var x)])
                  (v0BAllUse iVar (.var x) (.var i)
                    (.iff (.mem (.var iVar) Z) (node.toSigmaB0 Z (.var iVar)))
                    (.iff (.mem (.var i) Z) ((node.substVar iVar i).toSigmaB0 Z (.var i)))
                    ⟨⟨⟨rfl, fun _ _ _ => by simp⟩, hNodeAtShape Z i hni⟩,
                     ⟨hNodeAtShape Z i hni, ⟨rfl, fun _ _ _ => by simp⟩⟩⟩
                    (v0W (.ax (.lt (.var i) (.var x))) (by v0mem) (by v0mem))
                    (v0W (.ax _) (by v0mem) (by v0mem)))
                  (by dsimp only [Γs]; v0mem) (fun _ h => h)
              exact v0Cut1 ((SigmaB0Form.mem (.var i) W).iff (.mem (.var i) Z))
                (v0W (hAgreeT (.var i)) (by v0mem) (by v0mem))
                (v0Cut1 ((SigmaB0Form.mem (.var i) Z).iff ((node.substVar iVar i).toSigmaB0 Z (.var i)))
                  (v0W hZ (by v0mem) (by v0mem))
                  (v0W (v0IffTrans (.mem (.var i) W) (.mem (.var i) Z)
                      ((node.substVar iVar i).toSigmaB0 Z (.var i)))
                    (by v0mem) (by v0mem)))
            · have hieq : V0ExtProof (.neg (.lt (.var i) (.var x)) :: .lt (.var i) (.add (.var x) .one) :: Γs)
                  [.eq (.var i) (.var x)] :=
                v0ArithOr (.lt (.var i) (.var x)) (.le (.var x) (.var i)) rfl rfl
                  (fun ρ L => by
                    by_cases h : ρ i < ρ x
                    · exact Or.inl (by simp [satArithAtom, NumTerm.evalLen, h])
                    · exact Or.inr (by simp [satArithAtom, NumTerm.evalLen, show ρ x ≤ ρ i by omega]))
                  (v0W (buildV0ExtTT (v0EnvOf [.lt (.var i) (.var x)]) 1 [.atom 0, .neg (.atom 0)] [] rfl)
                    (by v0mem) (by v0mem))
                  (v0Arith2 (.le (.var x) (.var i)) (.lt (.var i) (.add (.var x) .one)) (.eq (.var i) (.var x))
                    rfl rfl rfl (fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
                    (by simp) (by simp) (by simp))
              have hin : V0ExtProof (.neg (.lt (.var i) (.var x)) :: .lt (.var i) (.add (.var x) .one) :: Γs)
                  [.lt (.var i) nTerm] :=
                v0Cut1 (.eq (.var i) (.var x)) hieq
                  (v0Arith2 (.eq (.var i) (.var x)) (.lt (.var x) nTerm) (.lt (.var i) nTerm)
                    rfl rfl rfl (fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
                    (by simp) (by dsimp only [Γs]; simp) (by simp))
              have hDefI : V0ExtProof (.lt (.var i) nTerm :: Γs)
                  [(SigmaB0Form.mem (.var i) W).iff (.or (.and (.lt (.var i) (.var x)) (.mem (.var i) Z))
                    (.and (.eq (.var i) (.var x)) ((node.substVar iVar i).toSigmaB0 Z (.var i))))] :=
                v0W (Γ := defW :: [.lt (.var i) nTerm])
                  (v0BAllUse iVar nTerm (.var i) (.iff (.mem (.var iVar) W) ψW)
                    (.iff (.mem (.var i) W) (.or (.and (.lt (.var i) (.var x)) (.mem (.var i) Z))
                      (.and (.eq (.var i) (.var x)) ((node.substVar iVar i).toSigmaB0 Z (.var i)))))
                    (by
                      have hlt : SameArithShapeEnv [] (updateEnv NumTerm.var iVar (.var i)) NumTerm.var
                          (.lt (.var iVar) (.var x)) (.lt (.var i) (.var x)) := fun _ _ _ => by
                        simp [updateEnv_ne _ _ (Ne.symm hix)]
                      have heq : SameArithShapeEnv [] (updateEnv NumTerm.var iVar (.var i)) NumTerm.var
                          (.eq (.var iVar) (.var x)) (.eq (.var i) (.var x)) := fun _ _ _ => by
                        simp [updateEnv_ne _ _ (Ne.symm hix)]
                      exact ⟨⟨⟨rfl, fun _ _ _ => by simp⟩,
                        ⟨⟨hlt, ⟨rfl, fun _ _ _ => by simp⟩⟩, ⟨heq, hNodeAtShape Z i hni⟩⟩⟩,
                        ⟨⟨⟨hlt, ⟨rfl, fun _ _ _ => by simp⟩⟩, ⟨heq, hNodeAtShape Z i hni⟩⟩,
                        ⟨rfl, fun _ _ _ => by simp⟩⟩⟩)
                    (v0W (.ax (.lt (.var i) nTerm)) (by v0mem) (by v0mem))
                    (v0W (.ax _) (by v0mem) (by v0mem)))
                  (by dsimp only [Γs]; v0mem) (fun _ h => h)
              exact v0Cut1 _ hin
                (v0Cut1 _ (v0W hDefI (by v0mem) (by v0mem))
                  (v0Cut1 _ (v0W hieq (by v0mem) (by v0mem))
                    (v0W (buildV0ExtTT (v0EnvOf [.mem (.var i) W, .lt (.var i) (.var x),
                        .mem (.var i) Z, .eq (.var i) (.var x),
                        (node.substVar iVar i).toSigmaB0 Z (.var i)]) 5
                      [.iff (.atom 0) (.or (.and (.atom 1) (.atom 2)) (.and (.atom 3) (.atom 4))),
                       .neg (.atom 1), .atom 3] [.iff (.atom 0) (.atom 4)] rfl)
                      (by v0mem) (by v0mem))))
          exact v0Cut1 ((SigmaB0Form.mem (.var i) W).iff ((node.substVar iVar i).toSigmaB0 Z (.var i))) hWZ
            (v0Cut1 (((node.substVar iVar i).toSigmaB0 W (.var i)).iff
                ((node.substVar iVar i).toSigmaB0 Z (.var i)))
              (v0W hNodeCong (fun _ h => List.mem_cons_of_mem _ h) (by v0mem))
              (v0W (buildV0ExtTT (v0EnvOf [.mem (.var i) W,
                  (node.substVar iVar i).toSigmaB0 Z (.var i),
                  (node.substVar iVar i).toSigmaB0 W (.var i)]) 3
                [.iff (.atom 0) (.atom 1), .iff (.atom 2) (.atom 1)] [.iff (.atom 0) (.atom 2)] rfl)
                (by v0mem) (by v0mem))))
  refine .cutSigmaB1 1 Z nTerm (φ.substNum x nTerm)
    (fun _ h => by cases h) h2n (fun _ h => by cases h)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      have h := dagForm_toSigmaB0_hasStrVar 1 Z (.var iVar) rfl (by omega) (by omega) node hnode0
      simp [SigmaB1Form.hasStrVar, dagAxiomForm, SigmaB0Form.iff, SigmaB0Form.imp,
        SigmaB0Form.hasStrVar, NumTerm.hasStrVar, h2n, h, Z])
    (Or.inr (by
      have hφ2 : φ.hasStrVar Z = false := by
        dsimp only [φ, mkPref, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
        have h := dagForm_toSigmaB0_hasStrVar 1 Z (.var iVar) rfl (by omega) (by omega) node hnode0
        simp [h, Z]
      exact sigmaB0Form_hasStrVar_substNum Z x nTerm φ hφ2 h2n))
    (soLiftSingleton [] [] [.bExStr 1 nTerm (dagAxiomForm nTerm iVar node 1)] hInd) ?_
  refine .exStrRename 1 Z nTerm (dagAxiomForm nTerm iVar node 1) List.mem_cons_self ?_
  rw [sigmaB0RenameStr_substNum, hRenPref Z, numTermRenameStr_unused 1 Z nTerm h1n]
  have hRenAx : sigmaB0RenameStr 1 Z (dagAxiomForm nTerm iVar node 1) = mkPref Z nTerm := by
    dsimp only [dagAxiomForm, mkPref, sigmaB0RenameStr, SigmaB0Form.iff, SigmaB0Form.imp]
    rw [numTermRenameStr_unused 1 Z nTerm h1n,
      dagForm_toSigmaB0_renameStr 1 Z (.var iVar) rfl (by omega) node hnode0]; simp [Z, numTermRenameStr]
  rw [hRenAx]
  exact soV0ExtSingle (v0SubstShape x nTerm (mkPref Z (.var x)) (mkPref Z nTerm) (hPrefShape Z nTerm)).1
/-! ### 3.1: `BinaryMachine` One-Hot Tableau Encoding & Exact Standard-Model Correspondence -/

private def bmClockTerm (c d : Nat) : NumTerm :=
  let rec powTerm : Nat → NumTerm
    | 0 => .one
    | k + 1 => .mul (.add (.len 0) .one) (powTerm k)
  .mul (numConst c) (powTerm d)

private theorem bmClockTerm_eval (c d : Nat) (x : Word) :
    (bmClockTerm c d).eval (fun _ => 0) (singleStr x) = c * (x.length + 1) ^ d := by
  dsimp only [bmClockTerm, NumTerm.eval, NumTerm.evalLen]
  rw [numConst_evalLen]; congr 1
  induction d with
  | zero => rfl
  | succ k ih =>
      dsimp only [bmClockTerm.powTerm, NumTerm.evalLen]
      rw [ih, Nat.pow_succ, Nat.mul_comm]; simp [singleStr]

private theorem numConst_strZero : ∀ k : Nat, numTermMaxStrVar (numConst k) = 0
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by dsimp only [numConst, numTermMaxStrVar]; rw [numConst_strZero (k + 1)]; rfl

private theorem bmClockTerm_maxVar (c d : Nat) : (bmClockTerm c d).maxVar = 0 := by
  dsimp only [bmClockTerm, NumTerm.maxVar]
  have h1 := numConst_maxVar c
  have h2 : (bmClockTerm.powTerm d).maxVar = 0 := by
    induction d with | zero => rfl | succ k ih => dsimp only [bmClockTerm.powTerm, NumTerm.maxVar]; omega
  omega

private theorem bmClockTerm_strZero (c d : Nat) : numTermMaxStrVar (bmClockTerm c d) = 0 := by
  dsimp only [bmClockTerm, numTermMaxStrVar]
  have h1 := numConst_strZero c
  have h2 : numTermMaxStrVar (bmClockTerm.powTerm d) = 0 := by
    induction d with | zero => rfl | succ k ih => dsimp only [bmClockTerm.powTerm, numTermMaxStrVar]; omega
  omega

private def bmTapeWidthTerm (c d : Nat) : NumTerm :=
  .add (.add (bmClockTerm c d) (bmClockTerm c d)) (.add (.len 0) (numConst 2))

private def bmRowWidthTerm (p : BinaryMachine.Program) (c d : Nat) : NumTerm :=
  .add (numConst (p.length + 1)) (.mul (numConst 3) (bmTapeWidthTerm c d))

private def bmTotLenTerm (p : BinaryMachine.Program) (c d : Nat) : NumTerm :=
  .mul (.add (bmClockTerm c d) (numConst 2)) (bmRowWidthTerm p c d)

private def bmOutStartTerm (p : BinaryMachine.Program) (c d : Nat) : NumTerm :=
  .mul (.add (bmClockTerm c d) .one) (bmRowWidthTerm p c d)

private theorem bmTerms_meta (p : BinaryMachine.Program) (c d : Nat) :
    (bmTapeWidthTerm c d).maxVar = 0 ∧ numTermMaxStrVar (bmTapeWidthTerm c d) = 0 ∧
    (bmRowWidthTerm p c d).maxVar = 0 ∧ numTermMaxStrVar (bmRowWidthTerm p c d) = 0 ∧
    (bmTotLenTerm p c d).maxVar = 0 ∧ numTermMaxStrVar (bmTotLenTerm p c d) = 0 ∧
    (bmOutStartTerm p c d).maxVar = 0 ∧ numTermMaxStrVar (bmOutStartTerm p c d) = 0 := by
  have hTm := bmClockTerm_maxVar c d; have hTs := bmClockTerm_strZero c d
  have hQm := numConst_maxVar (p.length + 1); have hQs := numConst_strZero (p.length + 1)
  have h2m := numConst_maxVar 2; have h2s := numConst_strZero 2
  have h3m := numConst_maxVar 3; have h3s := numConst_strZero 3
  refine ⟨by dsimp only [bmTapeWidthTerm, NumTerm.maxVar]; omega,
    by dsimp only [bmTapeWidthTerm, numTermMaxStrVar]; omega,
    by dsimp only [bmRowWidthTerm, bmTapeWidthTerm, NumTerm.maxVar]; omega,
    by dsimp only [bmRowWidthTerm, bmTapeWidthTerm, numTermMaxStrVar]; omega,
    by dsimp only [bmTotLenTerm, bmRowWidthTerm, bmTapeWidthTerm, NumTerm.maxVar]; omega,
    by dsimp only [bmTotLenTerm, bmRowWidthTerm, bmTapeWidthTerm, numTermMaxStrVar]; omega,
    by dsimp only [bmOutStartTerm, bmRowWidthTerm, bmTapeWidthTerm, NumTerm.maxVar]; omega,
    by dsimp only [bmOutStartTerm, bmRowWidthTerm, bmTapeWidthTerm, numTermMaxStrVar]; omega⟩

private def bmTrans (p : BinaryMachine.Program) (q : Nat) (sym : BinaryMachine.Symbol) :
    Option (Nat × Nat) :=
  match BinaryMachine.lookup p q sym with
  | some ins => if ins.1 < p.length ∧ 1 ≤ ins.2 ∧ ins.2 ≤ 5 then some ins else none
  | none => none

private theorem bmTrans_some_props {p : BinaryMachine.Program} {q : Nat}
    {sym : BinaryMachine.Symbol} {q' op : Nat} (h : bmTrans p q sym = some (q', op)) :
    BinaryMachine.lookup p q sym = some (q', op) ∧ q < p.length ∧ q' < p.length ∧ 1 ≤ op ∧ op ≤ 5 := by
  dsimp only [bmTrans] at h
  cases hl : BinaryMachine.lookup p q sym with
  | none => simp [hl] at h
  | some ins =>
      simp only [hl] at h
      by_cases hok : ins.1 < p.length ∧ 1 ≤ ins.2 ∧ ins.2 ≤ 5
      · simp only [hok] at h
        obtain rfl := Option.some.inj h
        have hq : q < p.length := by
          dsimp only [BinaryMachine.lookup] at hl
          cases hpg : p[q]? with
          | none => simp [hpg] at hl
          | some _ => exact (List.getElem?_eq_some_iff.mp hpg).1
        exact ⟨rfl, hq, hok.1, hok.2.1, hok.2.2⟩
      · simp [hok] at h

private theorem bmTrans_none_step {p : BinaryMachine.Program} {cfg : BinaryMachine.Config}
    (h : bmTrans p cfg.1 cfg.2.2.1 = none) : BinaryMachine.step p cfg = none := by
  dsimp only [BinaryMachine.step, bmTrans] at h ⊢
  cases hl : BinaryMachine.lookup p cfg.1 cfg.2.2.1 with
  | none => rfl
  | some ins =>
      simp only [hl, Option.bind_some] at h ⊢
      by_cases hok : ins.1 < p.length ∧ 1 ≤ ins.2 ∧ ins.2 ≤ 5
      · simp [hok] at h
      · by_cases hlt : ins.1 < p.length
        · simp only [hlt, ↓reduceIte, BinaryMachine.action]
          have : ¬(1 ≤ ins.2 ∧ ins.2 ≤ 5) := fun hm => hok ⟨hlt, hm⟩
          split_ifs <;> first | rfl | omega
        · simp [hlt]

private def dagBigOr : List DagForm → DagForm
  | [] => .const false
  | φ :: fs => .or φ (dagBigOr fs)

private theorem dagBigOr_zero (fs : List DagForm)
    (h : ∀ f ∈ fs, f.hasStrVarZeroOnly = true) : (dagBigOr fs).hasStrVarZeroOnly = true := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
      simp only [dagBigOr, DagForm.hasStrVarZeroOnly, h f List.mem_cons_self,
        ih (fun g hg => h g (List.mem_cons_of_mem _ hg))]; rfl

private theorem dagBigOr_noBind (v : Nat) (fs : List DagForm)
    (h : ∀ f ∈ fs, f.noBind v = true) : (dagBigOr fs).noBind v = true := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
      simp only [dagBigOr, DagForm.noBind, h f List.mem_cons_self,
        ih (fun g hg => h g (List.mem_cons_of_mem _ hg))]; rfl

private theorem sat_dagBigOr (Y : Nat) (iTerm : NumTerm) (ρ : Nat → Nat) (σ : Nat → Word)
    (fs : List DagForm) :
    satSigmaB0 ρ σ ((dagBigOr fs).toSigmaB0 Y iTerm) =
      fs.any (fun f => satSigmaB0 ρ σ (f.toSigmaB0 Y iTerm)) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
      dsimp only [dagBigOr, DagForm.toSigmaB0, satSigmaB0, List.any_cons]; rw [ih]

private def bmPrevSt (p : BinaryMachine.Program) (c d : Nat) (rT : NumTerm) (q : Nat) : DagForm :=
  .memPrev (.add (.mul rT (bmRowWidthTerm p c d)) (numConst q))

private def bmPrevHead (p : BinaryMachine.Program) (c d : Nat) (rT jT : NumTerm) : DagForm :=
  .memPrev (.add (.mul rT (bmRowWidthTerm p c d)) (.add (numConst (p.length + 1)) jT))

private def bmPrevPres (p : BinaryMachine.Program) (c d : Nat) (rT jT : NumTerm) : DagForm :=
  .memPrev (.add (.mul rT (bmRowWidthTerm p c d))
    (.add (numConst (p.length + 1)) (.add (bmTapeWidthTerm c d) jT)))

private def bmPrevVal (p : BinaryMachine.Program) (c d : Nat) (rT jT : NumTerm) : DagForm :=
  .memPrev (.add (.mul rT (bmRowWidthTerm p c d))
    (.add (numConst (p.length + 1)) (.add (.add (bmTapeWidthTerm c d) (bmTapeWidthTerm c d)) jT)))

private def bmScanSym (p : BinaryMachine.Program) (c d : Nat) (rT : NumTerm) :
    BinaryMachine.Symbol → DagForm
  | none => .bEx 4 (bmTapeWidthTerm c d)
      (.and (bmPrevHead p c d rT (.var 4)) (.neg (bmPrevPres p c d rT (.var 4))))
  | some false => .bEx 4 (bmTapeWidthTerm c d)
      (.and (bmPrevHead p c d rT (.var 4))
        (.and (bmPrevPres p c d rT (.var 4)) (.neg (bmPrevVal p c d rT (.var 4)))))
  | some true => .bEx 4 (bmTapeWidthTerm c d)
      (.and (bmPrevHead p c d rT (.var 4))
        (.and (bmPrevPres p c d rT (.var 4)) (bmPrevVal p c d rT (.var 4))))

private def bmFiresOp (p : BinaryMachine.Program) (c d : Nat) (rT : NumTerm) (op : Nat) : DagForm :=
  dagBigOr ((List.range p.length).flatMap fun q =>
    ([none, some false, some true] : List BinaryMachine.Symbol).filterMap fun sym =>
      match bmTrans p q sym with
      | some (_, op') => if op' = op then some (.and (bmPrevSt p c d rT q) (bmScanSym p c d rT sym)) else none
      | none => none)

private def bmFiresTo (p : BinaryMachine.Program) (c d : Nat) (rT : NumTerm) (q' : Nat) : DagForm :=
  dagBigOr ((List.range p.length).flatMap fun q =>
    ([none, some false, some true] : List BinaryMachine.Symbol).filterMap fun sym =>
      match bmTrans p q sym with
      | some (qt, _) => if qt = q' then some (.and (bmPrevSt p c d rT q) (bmScanSym p c d rT sym)) else none
      | none => none)

private def bmOutPresAt (p : BinaryMachine.Program) (c d : Nat) (kT : NumTerm) : DagForm :=
  let T := bmClockTerm c d; let M := bmTapeWidthTerm c d
  .bEx 4 M (.and (bmPrevHead p c d T (.var 4))
    (.and (.lt (.add (.var 4) kT) M) (bmPrevPres p c d T (.add (.var 4) kT))))

private def bmOutValAt (p : BinaryMachine.Program) (c d : Nat) (kT : NumTerm) : DagForm :=
  let T := bmClockTerm c d; let M := bmTapeWidthTerm c d
  .bEx 4 M (.and (bmPrevHead p c d T (.var 4))
    (.and (.lt (.add (.var 4) kT) M)
      (.and (bmPrevPres p c d T (.add (.var 4) kT)) (bmPrevVal p c d T (.add (.var 4) kT)))))

private def bmRow0 (p : BinaryMachine.Program) (c d : Nat) : DagForm :=
  let qC := numConst (p.length + 1); let T := bmClockTerm c d; let M := bmTapeWidthTerm c d
  .or (.eq (.var 1) .zero)
    (.or (.eq (.var 1) (.add qC T))
      (.or (.bEx 5 (.len 0) (.eq (.var 1) (.add qC (.add M (.add T (.var 5))))))
        (.bEx 5 (.len 0) (.and (.eq (.var 1) (.add qC (.add (.add M M) (.add T (.var 5)))))
          (.memX0 (.var 5))))))

private def bmStepSt (p : BinaryMachine.Program) (c d : Nat) : DagForm :=
  let rT := NumTerm.var 2; let W := bmRowWidthTerm p c d
  let baseNxt := NumTerm.mul (.add rT .one) W
  let doMove := DagForm.or (bmFiresOp p c d rT 1) (bmFiresOp p c d rT 2)
  let doWrite := DagForm.or (bmFiresOp p c d rT 3)
    (.or (bmFiresOp p c d rT 4) (bmFiresOp p c d rT 5))
  let doStep := DagForm.or doMove doWrite
  dagBigOr ((List.range (p.length + 1)).map fun q' =>
    .and (.eq (.var 1) (.add baseNxt (numConst q')))
      (.or (.and (.neg doStep) (bmPrevSt p c d rT q')) (bmFiresTo p c d rT q')))

private def bmStepHead (p : BinaryMachine.Program) (c d : Nat) : DagForm :=
  let rT := NumTerm.var 2; let M := bmTapeWidthTerm c d; let W := bmRowWidthTerm p c d
  let qC := numConst (p.length + 1); let baseNxt := NumTerm.mul (.add rT .one) W
  let doL := bmFiresOp p c d rT 1; let doR := bmFiresOp p c d rT 2
  let doMove := DagForm.or doL doR
  .bEx 3 M (.and (.eq (.var 1) (.add baseNxt (.add qC (.var 3))))
    (.or (.and doL (.and (.lt (.add (.var 3) .one) M) (bmPrevHead p c d rT (.add (.var 3) .one))))
      (.or (.and doR (.bEx 5 (.var 3)
              (.and (.eq (.add (.var 5) .one) (.var 3)) (bmPrevHead p c d rT (.var 5)))))
        (.and (.neg doMove) (bmPrevHead p c d rT (.var 3))))))

private def bmStepPres (p : BinaryMachine.Program) (c d : Nat) : DagForm :=
  let rT := NumTerm.var 2; let M := bmTapeWidthTerm c d; let W := bmRowWidthTerm p c d
  let qC := numConst (p.length + 1); let baseNxt := NumTerm.mul (.add rT .one) W
  let doWrite01 := DagForm.or (bmFiresOp p c d rT 4) (bmFiresOp p c d rT 5)
  let doWrite := DagForm.or (bmFiresOp p c d rT 3) doWrite01
  .bEx 3 M (.and (.eq (.var 1) (.add baseNxt (.add qC (.add M (.var 3)))))
    (.or (.and (bmPrevHead p c d rT (.var 3)) (.and doWrite doWrite01))
      (.and (.neg (.and (bmPrevHead p c d rT (.var 3)) doWrite)) (bmPrevPres p c d rT (.var 3)))))

private def bmStepVal (p : BinaryMachine.Program) (c d : Nat) : DagForm :=
  let rT := NumTerm.var 2; let M := bmTapeWidthTerm c d; let W := bmRowWidthTerm p c d
  let qC := numConst (p.length + 1); let baseNxt := NumTerm.mul (.add rT .one) W
  let doWT := bmFiresOp p c d rT 5
  let doWrite := DagForm.or (bmFiresOp p c d rT 3) (.or (bmFiresOp p c d rT 4) doWT)
  .bEx 3 M (.and (.eq (.var 1) (.add baseNxt (.add qC (.add (.add M M) (.var 3)))))
    (.or (.and (bmPrevHead p c d rT (.var 3)) (.and doWrite doWT))
      (.and (.neg (.and (bmPrevHead p c d rT (.var 3)) doWrite)) (bmPrevVal p c d rT (.var 3)))))

private def bmStepBody (p : BinaryMachine.Program) (c d : Nat) : DagForm :=
  .or (bmStepSt p c d) (.or (bmStepHead p c d) (.or (bmStepPres p c d) (bmStepVal p c d)))

private def bmOutRow (p : BinaryMachine.Program) (c d : Nat) : DagForm :=
  .bEx 5 (bmTapeWidthTerm c d) (.and (.eq (.var 1) (.add (bmOutStartTerm p c d) (.var 5)))
    (.or (.and (.bAll 6 (.add (.var 5) .one) (bmOutPresAt p c d (.var 6))) (bmOutValAt p c d (.var 5)))
      (.and (.bAll 6 (.var 5) (bmOutPresAt p c d (.var 6))) (.neg (bmOutPresAt p c d (.var 5))))))

/-- `DagForm` specification of a clocked `BinaryMachine.Program` tableau with `T + 2` rows:
row `0` encodes `BinaryMachine.initial X₀`, rows `1..T` execute `boundedRun p r`, and row `T + 1`
writes `encodeVarWord (tapeWord finalTape) M` in columns `0..M-1`. -/
private def bmDagNode (p : BinaryMachine.Program) (c d : Nat) : DagForm :=
  .or (.and (.lt (.var 1) (bmRowWidthTerm p c d)) (bmRow0 p c d))
    (.or (.bEx 2 (bmClockTerm c d) (bmStepBody p c d)) (bmOutRow p c d))

private theorem bmDagNode_props (p : BinaryMachine.Program) (c d : Nat) :
    (bmDagNode p c d).hasStrVarZeroOnly = true ∧ (bmDagNode p c d).noBind 1 = true := by
  have ⟨_, hMs, _, hWs, _, _, _, hOSs⟩ := bmTerms_meta p c d
  have hTs := bmClockTerm_strZero c d; have hQs := numConst_strZero (p.length + 1)
  have hScan0 : ∀ sym, (bmScanSym p c d (.var 2) sym).hasStrVarZeroOnly = true ∧
      (bmScanSym p c d (.var 2) sym).noBind 1 = true := fun sym => by
    cases sym with
    | none => simp [bmScanSym, bmPrevHead, bmPrevPres, DagForm.hasStrVarZeroOnly,
        DagForm.noBind, numTermMaxStrVar, hMs, hWs, hQs]
    | some b => cases b <;> simp [bmScanSym, bmPrevHead, bmPrevPres, bmPrevVal,
        DagForm.hasStrVarZeroOnly, DagForm.noBind, numTermMaxStrVar, hMs, hWs, hQs]
  have hOp : ∀ op, (bmFiresOp p c d (.var 2) op).hasStrVarZeroOnly = true ∧
      (bmFiresOp p c d (.var 2) op).noBind 1 = true := fun op => by
    refine ⟨dagBigOr_zero _ fun f hf => ?_, dagBigOr_noBind 1 _ fun f hf => ?_⟩
    · obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp hf
      obtain ⟨sym, _, hsym⟩ := List.mem_filterMap.mp hq
      cases hb : bmTrans p q sym with
      | none => simp [hb] at hsym
      | some ins =>
          simp only [hb] at hsym
          split_ifs at hsym
          obtain rfl := Option.some.inj hsym
          simp [bmPrevSt, DagForm.hasStrVarZeroOnly, numTermMaxStrVar, hWs, numConst_strZero,
            (hScan0 sym).1]
    · obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp hf
      obtain ⟨sym, _, hsym⟩ := List.mem_filterMap.mp hq
      cases hb : bmTrans p q sym with
      | none => simp [hb] at hsym
      | some ins =>
          simp only [hb] at hsym
          split_ifs at hsym
          obtain rfl := Option.some.inj hsym
          simp [bmPrevSt, DagForm.noBind, (hScan0 sym).2]
  have hTo : ∀ q', (bmFiresTo p c d (.var 2) q').hasStrVarZeroOnly = true ∧
      (bmFiresTo p c d (.var 2) q').noBind 1 = true := fun q' => by
    refine ⟨dagBigOr_zero _ fun f hf => ?_, dagBigOr_noBind 1 _ fun f hf => ?_⟩
    · obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp hf
      obtain ⟨sym, _, hsym⟩ := List.mem_filterMap.mp hq
      cases hb : bmTrans p q sym with
      | none => simp [hb] at hsym
      | some ins =>
          simp only [hb] at hsym
          split_ifs at hsym
          obtain rfl := Option.some.inj hsym
          simp [bmPrevSt, DagForm.hasStrVarZeroOnly, numTermMaxStrVar, hWs, numConst_strZero,
            (hScan0 sym).1]
    · obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp hf
      obtain ⟨sym, _, hsym⟩ := List.mem_filterMap.mp hq
      cases hb : bmTrans p q sym with
      | none => simp [hb] at hsym
      | some ins =>
          simp only [hb] at hsym
          split_ifs at hsym
          obtain rfl := Option.some.inj hsym
          simp [bmPrevSt, DagForm.noBind, (hScan0 sym).2]
  constructor
  · dsimp only [bmDagNode, bmRow0, bmStepBody, bmStepSt, bmStepHead, bmStepPres, bmStepVal, bmOutRow]
    simp only [bmOutPresAt, bmOutValAt, bmPrevHead, bmPrevPres, bmPrevVal,
      DagForm.hasStrVarZeroOnly, numTermMaxStrVar, hTs, hMs, hWs, hQs, hOSs,
      (hOp 1).1, (hOp 2).1, (hOp 3).1, (hOp 4).1, (hOp 5).1, Bool.and_self, Bool.and_true,
      Bool.true_and, beq_self_eq_true, max_self]
    refine dagBigOr_zero _ fun f hf => ?_
    obtain ⟨q', _, rfl⟩ := List.mem_map.mp hf
    simp [bmPrevSt, DagForm.hasStrVarZeroOnly, numTermMaxStrVar, hWs, numConst_strZero,
      (hOp 1).1, (hOp 2).1, (hOp 3).1, (hOp 4).1, (hOp 5).1, (hTo q').1]
  · dsimp only [bmDagNode, bmRow0, bmStepBody, bmStepSt, bmStepHead, bmStepPres, bmStepVal, bmOutRow]
    simp [bmOutPresAt, bmOutValAt, bmPrevHead, bmPrevPres, bmPrevVal, DagForm.noBind,
      (hOp 1).2, (hOp 2).2, (hOp 3).2, (hOp 4).2, (hOp 5).2]
    refine dagBigOr_noBind 1 _ fun f hf => ?_
    obtain ⟨q', _, rfl⟩ := List.mem_map.mp hf
    simp [bmPrevSt, DagForm.noBind, (hOp 1).2, (hOp 2).2, (hOp 3).2, (hOp 4).2, (hOp 5).2, (hTo q').2]

/-- Indexed view of `BinaryMachine.TapeData` centered at numeric head offset `h`. -/
private def bmTapeAt (t : BinaryMachine.TapeData) (h j : Nat) : BinaryMachine.Symbol :=
  if j = h then t.2.1
  else if j < h then t.1[h - 1 - j]?.getD none
  else t.2.2[j - h - 1]?.getD none

private theorem bmTapeAt_head_add (t : BinaryMachine.TapeData) (h k : Nat) :
    bmTapeAt t h (h + k) = ((t.2.1 :: t.2.2).getD k none) := by
  cases k with
  | zero => simp [bmTapeAt]
  | succ k' =>
      dsimp only [bmTapeAt]
      simp only [show ¬(h + (k' + 1) = h) by omega, show ¬(h + (k' + 1) < h) by omega,
        ↓reduceIte, show h + (k' + 1) - h - 1 = k' by omega, List.getD_eq_getElem?_getD,
        List.getElem?_cons_succ]

private theorem readTapePrefix_spec : ∀ (s : List BinaryMachine.Symbol),
    (∀ k < (readTapePrefix s).length,
      s.getD k none = some ((readTapePrefix s).getD k false)) ∧
    s.getD (readTapePrefix s).length none = none
  | [] => ⟨(fun _ h => by cases h), rfl⟩
  | none :: _ => ⟨(fun _ h => by cases h), rfl⟩
  | some b :: rest => by
      obtain ⟨h1, h2⟩ := readTapePrefix_spec rest
      refine ⟨fun k hk => ?_, ?_⟩
      · cases k with
        | zero => rfl
        | succ k' =>
            simp only [readTapePrefix, List.length_cons] at hk
            simp only [readTapePrefix, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
            simpa only [List.getD_eq_getElem?_getD] using h1 k' (by omega)
      · simp only [readTapePrefix, List.length_cons, List.getD_eq_getElem?_getD,
          List.getElem?_cons_succ]
        simpa only [List.getD_eq_getElem?_getD] using h2

private theorem bmTapeAt_left (t : BinaryMachine.TapeData) {h : Nat} (hh : 0 < h) (j : Nat) :
    bmTapeAt (BinaryMachine.left t) (h - 1) j = bmTapeAt t h j := by
  obtain ⟨l, a, r⟩ := t
  dsimp only [bmTapeAt, BinaryMachine.left]
  by_cases h1 : j = h - 1
  · subst h1
    simp only [↓reduceIte, show ¬(h - 1 = h) by omega, show h - 1 < h by omega,
      show h - 1 - (h - 1) = 0 by omega]
    cases l <;> rfl
  · by_cases h2 : j < h - 1
    · simp only [h1, h2, ↓reduceIte, show ¬(j = h) by omega, show j < h by omega]
      cases l with
      | nil => simp
      | cons b ls =>
          have hsub : h - 1 - j = (h - 1 - 1 - j) + 1 := by omega
          rw [hsub]; rfl
    · by_cases h3 : j = h
      · subst j
        simp only [h1, h2, ↓reduceIte, show h - (h - 1) - 1 = 0 by omega]; rfl
      · simp only [h1, h2, h3, ↓reduceIte, show ¬(j < h) by omega]
        have hsub : j - (h - 1) - 1 = (j - h - 1) + 1 := by omega
        rw [hsub]; rfl

private theorem bmTapeAt_right (t : BinaryMachine.TapeData) (h j : Nat) :
    bmTapeAt (BinaryMachine.right t) (h + 1) j = bmTapeAt t h j := by
  obtain ⟨l, a, r⟩ := t
  dsimp only [bmTapeAt, BinaryMachine.right]
  by_cases h1 : j = h + 1
  · subst h1
    simp only [↓reduceIte, show ¬(h + 1 = h) by omega, show ¬(h + 1 < h) by omega,
      show h + 1 - h - 1 = 0 by omega]
    cases r <;> rfl
  · by_cases h2 : j = h
    · subst j
      simp only [h1, ↓reduceIte, show h < h + 1 by omega, show h + 1 - 1 - h = 0 by omega]; rfl
    · by_cases h3 : j < h
      · simp only [h1, h2, h3, ↓reduceIte, show j < h + 1 by omega]
        have hsub : h + 1 - 1 - j = (h - 1 - j) + 1 := by omega
        rw [hsub]; rfl
      · simp only [h1, h2, h3, ↓reduceIte, show ¬(j < h + 1) by omega]
        cases r with
        | nil => simp
        | cons b rs =>
            have hsub : j - h - 1 = (j - (h + 1) - 1) + 1 := by omega
            rw [hsub]; rfl

private theorem bmTapeAt_write (s : BinaryMachine.Symbol) (t : BinaryMachine.TapeData) (h j : Nat) :
    bmTapeAt (BinaryMachine.write s t) h j = if j = h then s else bmTapeAt t h j := by
  dsimp only [bmTapeAt, BinaryMachine.write]; split_ifs <;> rfl

private theorem bmTapeAt_initial (x : Word) (T j : Nat) :
    bmTapeAt (BinaryMachine.initial x).2 T j =
      if h : T ≤ j ∧ j < T + x.length then some (x[j - T]'(by omega)) else none := by
  dsimp only [bmTapeAt, BinaryMachine.initial]
  cases x with
  | nil =>
      simp only [List.map_nil, List.head?_nil, Option.getD_none, List.tail_nil, List.length_nil,
        Nat.add_zero, List.getElem?_nil]
      split_ifs <;> first | rfl | omega
  | cons b xs =>
      simp only [List.map_cons, List.head?_cons, Option.getD_some, List.tail_cons, List.length_cons]
      split_ifs with h1 hcond1 h2 hcond2 hcond3
      · subst j; simp only [Nat.sub_self, List.getElem_cons_zero]
      · omega
      · omega
      · rfl
      · have hlt : j - T - 1 < xs.length := by omega
        have hsub : j - T = (j - T - 1) + 1 := by omega
        simp only [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
        congr 1
        let x' := b :: xs
        have hx'l : x'.length = xs.length + 1 := rfl
        have hidx : x'[j - T]'(by omega) = x'[(j - T - 1) + 1]'(by omega) := by congr 1
        have hsucc : x'[(j - T - 1) + 1]'(by omega) = xs[j - T - 1]'hlt :=
          List.getElem_cons_succ (a := b) (as := xs) (i := j - T - 1) (h := by simp; omega)
        exact (hidx.trans hsucc).symm
      · rw [List.getElem?_map, List.getElem?_eq_none (by omega)]; rfl

/-- Head trajectory `h_r` of `BinaryMachine.boundedRun p r (BinaryMachine.initial x)` centered at `T`. -/
private def bmHeadPos (p : BinaryMachine.Program) (x : Word) (T : Nat) : Nat → Nat
  | 0 => T
  | r + 1 =>
      let cfg := (BinaryMachine.boundedRun p r (BinaryMachine.initial x)).1
      match bmTrans p cfg.1 cfg.2.2.1 with
      | some (_, 1) => bmHeadPos p x T r - 1
      | some (_, 2) => bmHeadPos p x T r + 1
      | _ => bmHeadPos p x T r

private theorem bmHeadPos_bounds (p : BinaryMachine.Program) (x : Word) (T : Nat) :
    ∀ r ≤ T,
      T - r ≤ bmHeadPos p x T r ∧ bmHeadPos p x T r ≤ T + r ∧
      (BinaryMachine.boundedRun p r (BinaryMachine.initial x)).1.1 ≤ p.length ∧
      ∀ j, T + x.length + r ≤ j →
        bmTapeAt (BinaryMachine.boundedRun p r (BinaryMachine.initial x)).1.2
          (bmHeadPos p x T r) j = none := by
  intro r hr
  induction r with
  | zero =>
      have hrun0 : (BinaryMachine.boundedRun p 0 (BinaryMachine.initial x)).1 = BinaryMachine.initial x := rfl
      rw [hrun0]; dsimp only [bmHeadPos]
      refine ⟨by omega, by omega, Nat.zero_le _, fun j hj => ?_⟩
      rw [bmTapeAt_initial]; split_ifs <;> first | rfl | omega
  | succ r ihr =>
      obtain ⟨hlo, hhi, hq, hbl⟩ := ihr (Nat.le_of_succ_le hr)
      set cfg := (BinaryMachine.boundedRun p r (BinaryMachine.initial x)).1
      have htick : (BinaryMachine.boundedRun p (r + 1) (BinaryMachine.initial x)).1 =
          match BinaryMachine.step p cfg with | none => cfg | some c' => c' := by
        rw [BinaryMachine.boundedRun_succ]; dsimp only [BinaryMachine.tick, cfg]
        cases BinaryMachine.step p cfg <;> rfl
      dsimp only [bmHeadPos]
      cases htr : bmTrans p cfg.1 cfg.2.2.1 with
      | none =>
          dsimp only
          rw [htick, bmTrans_none_step htr]
          exact ⟨by omega, by omega, hq, fun j hj => hbl j (by omega)⟩
      | some ins =>
          obtain ⟨q', op⟩ := ins
          obtain ⟨hlu, _, hq', hop1, hop5⟩ := bmTrans_some_props htr
          have hstep_eq : BinaryMachine.step p cfg =
              (BinaryMachine.action op cfg.2).map (q', ·) := by
            simp only [BinaryMachine.step, hlu, Option.bind_some, hq', ↓reduceIte]
          rw [htick, hstep_eq]
          have : op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl
          · simp only [BinaryMachine.action, ↓reduceIte, Option.map_some]
            refine ⟨by omega, by omega, Nat.le_of_lt hq', fun j hj => ?_⟩
            rw [bmTapeAt_left cfg.2 (by omega)]; exact hbl j (by omega)
          · simp only [BinaryMachine.action, show (2 : Nat) ≠ 1 by decide, ↓reduceIte, Option.map_some]
            refine ⟨by omega, by omega, Nat.le_of_lt hq', fun j hj => ?_⟩
            rw [bmTapeAt_right]; exact hbl j (by omega)
          · simp only [BinaryMachine.action, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide,
              ↓reduceIte, Option.map_some]
            refine ⟨by omega, by omega, Nat.le_of_lt hq', fun j hj => ?_⟩
            rw [bmTapeAt_write]
            by_cases hjh : j = bmHeadPos p x T r
            · simp [hjh]
            · simp only [hjh, ↓reduceIte]; exact hbl j (by omega)
          · simp only [BinaryMachine.action, show (4 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 2 by decide,
              show (4 : Nat) ≠ 3 by decide, ↓reduceIte, Option.map_some]
            refine ⟨by omega, by omega, Nat.le_of_lt hq', fun j hj => ?_⟩
            rw [bmTapeAt_write]
            have hne : j ≠ bmHeadPos p x T r := by omega
            simp only [hne, ↓reduceIte]; exact hbl j (by omega)
          · simp only [BinaryMachine.action, show (5 : Nat) ≠ 1 by decide, show (5 : Nat) ≠ 2 by decide,
              show (5 : Nat) ≠ 3 by decide, show (5 : Nat) ≠ 4 by decide, ↓reduceIte, Option.map_some]
            refine ⟨by omega, by omega, Nat.le_of_lt hq', fun j hj => ?_⟩
            rw [bmTapeAt_write]
            have hne : j ≠ bmHeadPos p x T r := by omega
            simp only [hne, ↓reduceIte]; exact hbl j (by omega)

/-- Exact row-by-row soundness of `bmDagNode`: any standard-model witness `y` satisfying
`dagAxiomForm (bmTotLenTerm p c d) 1 (bmDagNode p c d) 1` encodes the exact `BinaryMachine`
trajectory `(boundedRun p r (initial x)).1` in rows `0..T` and `encodeVarWord (tapeWord final) M`
in row `T + 1`. -/
private theorem bmDag_sat_spec (p : BinaryMachine.Program) (c d : Nat) (x y : Word)
    (hlen : y.length = (bmTotLenTerm p c d).eval (fun _ => 0) (singleStr x))
    (hsat : satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 y)
      (dagAxiomForm (bmTotLenTerm p c d) 1 (bmDagNode p c d) 1) = true) :
    let T := c * (x.length + 1) ^ d
    let M := 2 * T + x.length + 2
    let W := (p.length + 1) + 3 * M
    let final := (BinaryMachine.boundedRun p T (BinaryMachine.initial x)).1
    (∀ r ≤ T,
      let cfg := (BinaryMachine.boundedRun p r (BinaryMachine.initial x)).1
      let h := bmHeadPos p x T r
      (∀ q < p.length + 1, OracleCircuit.lookup y (r * W + q) = decide (cfg.1 = q)) ∧
      (∀ j < M, OracleCircuit.lookup y (r * W + (p.length + 1) + j) = decide (h = j)) ∧
      (∀ j < M, OracleCircuit.lookup y (r * W + (p.length + 1) + M + j) = (bmTapeAt cfg.2 h j).isSome) ∧
      (∀ j < M, OracleCircuit.lookup y (r * W + (p.length + 1) + 2 * M + j) =
        (bmTapeAt cfg.2 h j).getD false)) ∧
    ((y.drop ((T + 1) * W)).take M = encodeVarWord (tapeWord final.2) M ∧
      (tapeWord final.2).length < M) := by
  intro T M W final
  set σ := updateEnv (singleStr x) 1 y
  have hX0_len : σ 0 = x := by simp [σ, singleStr]
  have hT_ev : ∀ ρ, (bmClockTerm c d).eval ρ σ = T := fun ρ => by
    dsimp only [bmClockTerm, NumTerm.eval, NumTerm.evalLen, T]
    rw [numConst_evalLen]; congr 1
    have hpow : ∀ k, (bmClockTerm.powTerm k).evalLen ρ (fun U => (σ U).length) = (x.length + 1) ^ k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
          dsimp only [bmClockTerm.powTerm, NumTerm.evalLen]
          rw [ih, hX0_len, Nat.pow_succ, Nat.mul_comm]
    exact hpow d
  have hM_ev : ∀ ρ, (bmTapeWidthTerm c d).eval ρ σ = M := fun ρ => by
    dsimp only [bmTapeWidthTerm, NumTerm.eval, NumTerm.evalLen]
    have hT := hT_ev ρ; dsimp only [NumTerm.eval] at hT
    rw [hT, numConst_evalLen]
    simp only [σ, updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 1), singleStr, ↓reduceIte]; omega
  have hW_ev : ∀ ρ, (bmRowWidthTerm p c d).eval ρ σ = W := fun ρ => by
    dsimp only [bmRowWidthTerm, NumTerm.eval, NumTerm.evalLen]
    have hM := hM_ev ρ; dsimp only [NumTerm.eval] at hM
    rw [hM, numConst_evalLen, numConst_evalLen]
  have hTot_ev : ∀ ρ, (bmTotLenTerm p c d).eval ρ σ = (T + 2) * W := fun ρ => by
    dsimp only [bmTotLenTerm, NumTerm.eval, NumTerm.evalLen]
    have hT := hT_ev ρ; have hW := hW_ev ρ; dsimp only [NumTerm.eval] at hT hW
    rw [hT, hW, numConst_evalLen]
  have hOS_ev : ∀ ρ, (bmOutStartTerm p c d).eval ρ σ = (T + 1) * W := fun ρ => by
    dsimp only [bmOutStartTerm, NumTerm.eval, NumTerm.evalLen]
    have hT := hT_ev ρ; have hW := hW_ev ρ; dsimp only [NumTerm.eval] at hT hW
    rw [hT, hW]
  have hT_ev' : ∀ ρ, (bmClockTerm c d).evalLen ρ (fun U => (σ U).length) = T := hT_ev
  have hM_ev' : ∀ ρ, (bmTapeWidthTerm c d).evalLen ρ (fun U => (σ U).length) = M := hM_ev
  have hW_ev' : ∀ ρ, (bmRowWidthTerm p c d).evalLen ρ (fun U => (σ U).length) = W := hW_ev
  have hTot_ev' : ∀ ρ, (bmTotLenTerm p c d).evalLen ρ (fun U => (σ U).length) = (T + 2) * W := hTot_ev
  have hOS_ev' : ∀ ρ, (bmOutStartTerm p c d).evalLen ρ (fun U => (σ U).length) = (T + 1) * W := hOS_ev
  have hY_eq : σ 1 = y := by simp [σ]
  have hBit : ∀ i < (T + 2) * W,
      OracleCircuit.lookup y i = satSigmaB0 (updateEnv (fun _ => 0) 1 i) σ
        ((bmDagNode p c d).toSigmaB0 1 (.var 1)) := by
    intro i hi
    dsimp only [dagAxiomForm, satSigmaB0] at hsat
    rw [List.all_eq_true] at hsat
    have h1 := hsat i (List.mem_range.mpr (by rw [hTot_ev]; exact hi))
    rw [satSigmaB0_iff] at h1
    have hbi := eq_of_beq h1
    dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen] at hbi
    rw [updateEnv_same, hY_eq] at hbi
    exact hbi
  -- Helper: lane-exclusion lemmas for `bmStepSt`, `bmStepHead`, `bmStepPres`, `bmStepVal`.
  have hStOff : ∀ (ρ : Nat → Nat),
      (∀ q' < p.length + 1, ρ 1 ≠ (ρ 2 + 1) * W + q') →
      satSigmaB0 ρ σ ((bmStepSt p c d).toSigmaB0 1 (.var 1)) = false := by
    intro ρ hne
    dsimp only [bmStepSt]; rw [sat_dagBigOr, List.any_eq_false]; intro f hf
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hf
    dsimp only [DagForm.toSigmaB0, satSigmaB0, NumTerm.eval, NumTerm.evalLen]
    simp only [hW_ev', numConst_evalLen, hne q' (List.mem_range.mp hq'),
      decide_false, Bool.false_and, Bool.false_eq_true, not_false_eq_true]
  have hHdOff : ∀ (ρ : Nat → Nat),
      (∀ j < M, ρ 1 ≠ (ρ 2 + 1) * W + (p.length + 1 + j)) →
      satSigmaB0 ρ σ ((bmStepHead p c d).toSigmaB0 1 (.var 1)) = false := by
    intro ρ hne
    dsimp only [bmStepHead, DagForm.toSigmaB0, satSigmaB0]; rw [hM_ev, List.any_eq_false]
    intro j hj
    dsimp only [NumTerm.eval, NumTerm.evalLen]
    simp only [updateEnv_ne _ _ (by decide : (1 : Nat) ≠ 3), updateEnv_ne _ _ (by decide : (2 : Nat) ≠ 3),
      updateEnv_same, hW_ev', numConst_evalLen, hne j (List.mem_range.mp hj),
      decide_false, Bool.false_and, Bool.false_eq_true, not_false_eq_true]
  have hPrOff : ∀ (ρ : Nat → Nat),
      (∀ j < M, ρ 1 ≠ (ρ 2 + 1) * W + (p.length + 1 + (M + j))) →
      satSigmaB0 ρ σ ((bmStepPres p c d).toSigmaB0 1 (.var 1)) = false := by
    intro ρ hne
    dsimp only [bmStepPres, DagForm.toSigmaB0, satSigmaB0]; rw [hM_ev, List.any_eq_false]
    intro j hj
    dsimp only [NumTerm.eval, NumTerm.evalLen]
    simp only [updateEnv_ne _ _ (by decide : (1 : Nat) ≠ 3), updateEnv_ne _ _ (by decide : (2 : Nat) ≠ 3),
      updateEnv_same, hW_ev', hM_ev', numConst_evalLen, hne j (List.mem_range.mp hj),
      decide_false, Bool.false_and, Bool.false_eq_true, not_false_eq_true]
  have hVlOff : ∀ (ρ : Nat → Nat),
      (∀ j < M, ρ 1 ≠ (ρ 2 + 1) * W + (p.length + 1 + (M + M + j))) →
      satSigmaB0 ρ σ ((bmStepVal p c d).toSigmaB0 1 (.var 1)) = false := by
    intro ρ hne
    dsimp only [bmStepVal, DagForm.toSigmaB0, satSigmaB0]; rw [hM_ev, List.any_eq_false]
    intro j hj
    dsimp only [NumTerm.eval, NumTerm.evalLen]
    simp only [updateEnv_ne _ _ (by decide : (1 : Nat) ≠ 3), updateEnv_ne _ _ (by decide : (2 : Nat) ≠ 3),
      updateEnv_same, hW_ev', hM_ev', numConst_evalLen, hne j (List.mem_range.mp hj),
      decide_false, Bool.false_and, Bool.false_eq_true, not_false_eq_true]
  have hStepBodyOff : ∀ (ρ : Nat → Nat),
      (∀ v < W, ρ 1 ≠ (ρ 2 + 1) * W + v) →
      satSigmaB0 ρ σ ((bmStepBody p c d).toSigmaB0 1 (.var 1)) = false := by
    intro ρ hne
    dsimp only [bmStepBody, DagForm.toSigmaB0, satSigmaB0]
    rw [hStOff ρ (fun q' hq' => hne q' (by omega)),
      hHdOff ρ (fun j hj => hne (p.length + 1 + j) (by omega)),
      hPrOff ρ (fun j hj => hne (p.length + 1 + (M + j)) (by omega)),
      hVlOff ρ (fun j hj => hne (p.length + 1 + (M + M + j)) (by omega))]; rfl
  have hOutOff : ∀ (ρ : Nat → Nat), (∀ k < M, ρ 1 ≠ (T + 1) * W + k) →
      satSigmaB0 ρ σ ((bmOutRow p c d).toSigmaB0 1 (.var 1)) = false := by
    intro ρ hne
    dsimp only [bmOutRow, DagForm.toSigmaB0, satSigmaB0]; rw [hM_ev, List.any_eq_false]
    intro k hk
    dsimp only [NumTerm.eval, NumTerm.evalLen]
    simp only [updateEnv_ne _ _ (by decide : (1 : Nat) ≠ 5), updateEnv_same, hOS_ev',
      hne k (List.mem_range.mp hk),
      decide_false, Bool.false_and, Bool.false_eq_true, not_false_eq_true]
  have hUniqM : ∀ (j : Nat) (pF gF : Nat → Bool), j < M →
      (∀ j' ∈ List.range M, pF j' = decide (j = j')) →
      ((List.range M).any fun j' => pF j' && gF j') = gF j := fun j pF gF hj hp => by
    apply Bool.eq_iff_iff.mpr; rw [List.any_eq_true]
    constructor
    · rintro ⟨j', hj', h1⟩
      rw [Bool.and_eq_true, hp j' hj', decide_eq_true_iff] at h1
      have hje := h1.1; subst hje; exact h1.2
    · intro hg
      exact ⟨j, List.mem_range.mpr hj, by
        rw [Bool.and_eq_true, hp j (List.mem_range.mpr hj)]; exact ⟨by simp, hg⟩⟩
  -- Prove row-by-row correspondence for `0 ≤ r ≤ T` by induction on `r`.
  have hRows : ∀ r ≤ T,
      let cfg := (BinaryMachine.boundedRun p r (BinaryMachine.initial x)).1
      let h := bmHeadPos p x T r
      (∀ q < p.length + 1, OracleCircuit.lookup y (r * W + q) = decide (cfg.1 = q)) ∧
      (∀ j < M, OracleCircuit.lookup y (r * W + (p.length + 1) + j) = decide (h = j)) ∧
      (∀ j < M, OracleCircuit.lookup y (r * W + (p.length + 1) + M + j) = (bmTapeAt cfg.2 h j).isSome) ∧
      (∀ j < M, OracleCircuit.lookup y (r * W + (p.length + 1) + 2 * M + j) =
        (bmTapeAt cfg.2 h j).getD false) := by
    intro r hr
    induction r with
    | zero =>
        have hRow0 : ∀ i < W, OracleCircuit.lookup y i =
            (decide (i = 0) || decide (i = p.length + 1 + T) ||
              (List.range x.length).any (fun k => decide (i = p.length + 1 + (M + (T + k)))) ||
              (List.range x.length).any (fun k =>
                decide (i = p.length + 1 + (M + M + (T + k))) && OracleCircuit.lookup x k)) := by
          intro i hi
          rw [hBit i (by have : W ≤ (T + 2) * W := Nat.le_mul_of_pos_left W (by omega); omega)]
          dsimp only [bmDagNode, DagForm.toSigmaB0, satSigmaB0]
          have hSteps0 : ((List.range ((bmClockTerm c d).eval (updateEnv (fun _ => 0) 1 i) σ)).any
              fun r' => satSigmaB0 (updateEnv (updateEnv (fun _ => 0) 1 i) 2 r') σ
                ((bmStepBody p c d).toSigmaB0 1 (.var 1))) = false := by
            rw [List.any_eq_false]; intro r' _
            rw [hStepBodyOff (updateEnv (updateEnv (fun _ => 0) 1 i) 2 r') fun v _ => by
              simp only [updateEnv_ne _ _ (by decide : (1 : Nat) ≠ 2), updateEnv_same]
              have : W ≤ (r' + 1) * W := Nat.le_mul_of_pos_left W (Nat.succ_pos r'); omega]
            simp
          have hOut0 := hOutOff (updateEnv (fun _ => 0) 1 i) (fun k _ => by
            simp only [updateEnv_same]
            have : W ≤ (T + 1) * W := Nat.le_mul_of_pos_left W (Nat.succ_pos T); omega)
          rw [hSteps0, hOut0, Bool.or_false, Bool.or_false, hW_ev]
          dsimp only [bmRow0, DagForm.toSigmaB0, satSigmaB0, NumTerm.eval, NumTerm.evalLen]
          simp only [updateEnv_same, updateEnv_ne _ _ (by decide : (1 : Nat) ≠ 5), decide_eq_true hi,
            Bool.true_and, hX0_len, numConst_evalLen, hT_ev', hM_ev', Bool.or_assoc]
        have hrun0 : (BinaryMachine.boundedRun p 0 (BinaryMachine.initial x)).1 = BinaryMachine.initial x := rfl
        rw [hrun0]; dsimp only [bmHeadPos]
        refine ⟨fun q hq => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
        · simp only [Nat.zero_mul, Nat.zero_add]; rw [hRow0 q (by omega)]
          have h1 : ¬(q = p.length + 1 + T) := by omega
          have h2 : ((List.range x.length).any fun k => decide (q = p.length + 1 + (M + (T + k)))) = false := by
            rw [List.any_eq_false]; intro k _; simp [show q ≠ p.length + 1 + (M + (T + k)) by omega]
          have h3 : ((List.range x.length).any fun k =>
              decide (q = p.length + 1 + (M + M + (T + k))) && OracleCircuit.lookup x k) = false := by
            rw [List.any_eq_false]; intro k _; simp [show q ≠ p.length + 1 + (M + M + (T + k)) by omega]
          simp only [h1, decide_false, h2, h3, Bool.or_false]
          change decide (q = 0) = decide (0 = q); simp [eq_comm]
        · simp only [Nat.zero_mul, Nat.zero_add]; rw [hRow0 (p.length + 1 + j) (by omega)]
          have h0 : ¬(p.length + 1 + j = 0) := by omega
          have h2 : ((List.range x.length).any fun k =>
              decide (p.length + 1 + j = p.length + 1 + (M + (T + k)))) = false := by
            rw [List.any_eq_false]; intro k _; simp only [decide_eq_true_eq]; omega
          have h3 : ((List.range x.length).any fun k =>
              decide (p.length + 1 + j = p.length + 1 + (M + M + (T + k))) && OracleCircuit.lookup x k) = false := by
            rw [List.any_eq_false]; intro k _; simp only [Bool.and_eq_true, decide_eq_true_eq]; intro h; omega
          simp only [h0, decide_false, Bool.false_or, h2, h3, Bool.or_false]
          change decide (p.length + 1 + j = p.length + 1 + T) = decide (T = j)
          apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_iff]; omega
        · simp only [Nat.zero_mul, Nat.zero_add]
          rw [hRow0 (p.length + 1 + M + j) (by omega), bmTapeAt_initial]
          have h0 : ¬(p.length + 1 + M + j = 0) := by omega
          have h1 : ¬(p.length + 1 + M + j = p.length + 1 + T) := by omega
          have h3 : ((List.range x.length).any fun k =>
              decide (p.length + 1 + M + j = p.length + 1 + (M + M + (T + k))) &&
                OracleCircuit.lookup x k) = false := by
            rw [List.any_eq_false]; intro k _
            simp [show p.length + 1 + M + j ≠ p.length + 1 + (M + M + (T + k)) by omega]
          simp only [h0, h1, decide_false, Bool.false_or, h3, Bool.or_false]
          apply Bool.eq_iff_iff.mpr; rw [List.any_eq_true]
          split_ifs with hlt
          · simp only [Option.isSome_some, iff_true]
            exact ⟨j - T, List.mem_range.mpr (by omega), decide_eq_true (by omega)⟩
          · simp only [Option.isSome_none, Bool.false_eq_true, iff_false]
            rintro ⟨k, hk, hkeq⟩; have := List.mem_range.mp hk; have := of_decide_eq_true hkeq; omega
        · simp only [Nat.zero_mul, Nat.zero_add]
          rw [hRow0 (p.length + 1 + 2 * M + j) (by omega), bmTapeAt_initial]
          have h0 : ¬(p.length + 1 + 2 * M + j = 0) := by omega
          have h1 : ¬(p.length + 1 + 2 * M + j = p.length + 1 + T) := by omega
          have h2 : ((List.range x.length).any fun k =>
              decide (p.length + 1 + 2 * M + j = p.length + 1 + (M + (T + k)))) = false := by
            rw [List.any_eq_false]; intro k hk
            have hklt := List.mem_range.mp hk; simp only [decide_eq_true_eq]; omega
          simp only [h0, h1, decide_false, Bool.false_or, h2]
          apply Bool.eq_iff_iff.mpr; rw [List.any_eq_true]
          split_ifs with hlt
          · simp only [Option.getD_some]
            constructor
            · rintro ⟨k, hk, hkb⟩
              simp only [Bool.and_eq_true, decide_eq_true_iff] at hkb
              have hklt := List.mem_range.mp hk
              have hkeq : k = j - T := by omega
              subst hkeq; have hlu := hkb.2
              dsimp only [OracleCircuit.lookup] at hlu
              rw [List.getElem?_eq_getElem hklt, Option.getD_some] at hlu; exact hlu
            · intro hxj
              refine ⟨j - T, List.mem_range.mpr (by omega), ?_⟩
              simp only [Bool.and_eq_true, decide_eq_true_iff]; refine ⟨by omega, ?_⟩
              dsimp only [OracleCircuit.lookup]
              rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; exact hxj
          · simp only [Option.getD_none, Bool.false_eq_true, iff_false]
            rintro ⟨k, hk, hkb⟩; simp only [Bool.and_eq_true, decide_eq_true_iff] at hkb
            have := List.mem_range.mp hk; omega
    | succ r ihr =>
        obtain ⟨hSt, hHd, hPr, hVl⟩ := ihr (Nat.le_of_succ_le hr)
        obtain ⟨hlo, hhi, hq_le, _⟩ := bmHeadPos_bounds p x T r (Nat.le_of_succ_le hr)
        set cfg := (BinaryMachine.boundedRun p r (BinaryMachine.initial x)).1
        set h := bmHeadPos p x T r
        have hlt_M : h < M := by omega
        -- Evaluate `bmScanSym`, `bmFiresOp`, `bmFiresTo` for ANY `ρ` with `(r + 1) * W ≤ ρ 1` and `ρ 2 = r`.
        have hScan_ev : ∀ (ρ : Nat → Nat), (r + 1) * W ≤ ρ 1 → ρ 2 = r →
            ∀ (sym : BinaryMachine.Symbol),
              satSigmaB0 ρ σ ((bmScanSym p c d (.var 2) sym).toSigmaB0 1 (.var 1)) =
                decide (cfg.2.2.1 = sym) := by
          intro ρ hρ1 hρ2 sym
          have hhead_at : bmTapeAt cfg.2 h h = cfg.2.2.1 := by simp [bmTapeAt]
          have hPrev_lt : ∀ u < W, r * W + u < ρ 1 := fun u hu => by
            have : (r + 1) * W = r * W + W := by rw [Nat.add_mul, Nat.one_mul]
            omega
          cases sym with
          | none =>
              dsimp only [bmScanSym, bmPrevHead, bmPrevPres, DagForm.toSigmaB0, satSigmaB0]
              apply Bool.eq_iff_iff.mpr; rw [List.any_eq_true, decide_eq_true_iff]
              simp only [List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
                NumTerm.eval, NumTerm.evalLen, updateEnv_same,
                updateEnv_ne _ _ (by decide : (1 : Nat) ≠ 4), updateEnv_ne _ _ (by decide : (2 : Nat) ≠ 4),
                hρ2, hW_ev', hM_ev', numConst_evalLen, hY_eq]
              constructor
              · rintro ⟨j, hj, ⟨_, hhj⟩, hnj⟩
                rw [show r * W + (p.length + 1 + j) = r * W + (p.length + 1) + j by omega, hHd j hj] at hhj
                have hjeq : h = j := of_decide_eq_true hhj; subst hjeq
                rw [decide_eq_true (hPrev_lt (p.length + 1 + (M + h)) (by omega)), Bool.true_and,
                  show r * W + (p.length + 1 + (M + h)) = r * W + (p.length + 1) + M + h by omega,
                  hPr h hlt_M, hhead_at] at hnj
                cases hsym : cfg.2.2.1 <;> simp [hsym] at hnj ⊢
              · intro hnone
                refine ⟨h, hlt_M, ⟨decide_eq_true (hPrev_lt (p.length + 1 + h) (by omega)), ?_⟩, ?_⟩
                · rw [show r * W + (p.length + 1 + h) = r * W + (p.length + 1) + h by omega, hHd h hlt_M]; simp
                · rw [decide_eq_true (hPrev_lt (p.length + 1 + (M + h)) (by omega)), Bool.true_and,
                    show r * W + (p.length + 1 + (M + h)) = r * W + (p.length + 1) + M + h by omega,
                    hPr h hlt_M, hhead_at, hnone]; rfl
          | some b =>
              cases b with
              | false =>
                  dsimp only [bmScanSym, bmPrevHead, bmPrevPres, bmPrevVal, DagForm.toSigmaB0, satSigmaB0]
                  apply Bool.eq_iff_iff.mpr; rw [List.any_eq_true, decide_eq_true_iff]
                  simp only [List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
                    NumTerm.eval, NumTerm.evalLen, updateEnv_same,
                    updateEnv_ne _ _ (by decide : (1 : Nat) ≠ 4), updateEnv_ne _ _ (by decide : (2 : Nat) ≠ 4),
                    hρ2, hW_ev', hM_ev', numConst_evalLen, hY_eq]
                  constructor
                  · rintro ⟨j, hj, ⟨_, hhj⟩, ⟨_, hpj⟩, hnj⟩
                    rw [show r * W + (p.length + 1 + j) = r * W + (p.length + 1) + j by omega, hHd j hj] at hhj
                    have hjeq : h = j := of_decide_eq_true hhj; subst hjeq
                    rw [show r * W + (p.length + 1 + (M + h)) = r * W + (p.length + 1) + M + h by omega,
                      hPr h hlt_M, hhead_at] at hpj
                    rw [decide_eq_true (hPrev_lt (p.length + 1 + (M + M + h)) (by omega)), Bool.true_and,
                      show r * W + (p.length + 1 + (M + M + h)) = r * W + (p.length + 1) + 2 * M + h by omega,
                      hVl h hlt_M, hhead_at] at hnj
                    cases hsym : cfg.2.2.1 with
                    | none => simp [hsym] at hpj
                    | some v => cases v <;> simp [hsym] at hnj ⊢
                  · intro hsf
                    refine ⟨h, hlt_M, ⟨decide_eq_true (hPrev_lt (p.length + 1 + h) (by omega)), ?_⟩,
                      ⟨decide_eq_true (hPrev_lt (p.length + 1 + (M + h)) (by omega)), ?_⟩, ?_⟩
                    · rw [show r * W + (p.length + 1 + h) = r * W + (p.length + 1) + h by omega, hHd h hlt_M]; simp
                    · rw [show r * W + (p.length + 1 + (M + h)) = r * W + (p.length + 1) + M + h by omega,
                        hPr h hlt_M, hhead_at, hsf]; rfl
                    · rw [decide_eq_true (hPrev_lt (p.length + 1 + (M + M + h)) (by omega)), Bool.true_and,
                        show r * W + (p.length + 1 + (M + M + h)) = r * W + (p.length + 1) + 2 * M + h by omega,
                        hVl h hlt_M, hhead_at, hsf]; rfl
              | true =>
                  dsimp only [bmScanSym, bmPrevHead, bmPrevPres, bmPrevVal, DagForm.toSigmaB0, satSigmaB0]
                  apply Bool.eq_iff_iff.mpr; rw [List.any_eq_true, decide_eq_true_iff]
                  simp only [List.mem_range, Bool.and_eq_true,
                    NumTerm.eval, NumTerm.evalLen, updateEnv_same,
                    updateEnv_ne _ _ (by decide : (1 : Nat) ≠ 4), updateEnv_ne _ _ (by decide : (2 : Nat) ≠ 4),
                    hρ2, hW_ev', hM_ev', numConst_evalLen, hY_eq]
                  constructor
                  · rintro ⟨j, hj, ⟨_, hhj⟩, ⟨_, hpj⟩, ⟨_, hvj⟩⟩
                    rw [show r * W + (p.length + 1 + j) = r * W + (p.length + 1) + j by omega, hHd j hj] at hhj
                    have hjeq : h = j := of_decide_eq_true hhj; subst hjeq
                    rw [show r * W + (p.length + 1 + (M + h)) = r * W + (p.length + 1) + M + h by omega,
                      hPr h hlt_M, hhead_at] at hpj
                    rw [show r * W + (p.length + 1 + (M + M + h)) = r * W + (p.length + 1) + 2 * M + h by omega,
                      hVl h hlt_M, hhead_at] at hvj
                    cases hsym : cfg.2.2.1 with
                    | none => simp [hsym] at hpj
                    | some v => cases v <;> simp [hsym] at hvj ⊢
                  · intro hst
                    refine ⟨h, hlt_M, ⟨decide_eq_true (hPrev_lt (p.length + 1 + h) (by omega)), ?_⟩,
                      ⟨decide_eq_true (hPrev_lt (p.length + 1 + (M + h)) (by omega)), ?_⟩,
                      ⟨decide_eq_true (hPrev_lt (p.length + 1 + (M + M + h)) (by omega)), ?_⟩⟩
                    · rw [show r * W + (p.length + 1 + h) = r * W + (p.length + 1) + h by omega, hHd h hlt_M]; simp
                    · rw [show r * W + (p.length + 1 + (M + h)) = r * W + (p.length + 1) + M + h by omega,
                        hPr h hlt_M, hhead_at, hst]; rfl
                    · rw [show r * W + (p.length + 1 + (M + M + h)) = r * W + (p.length + 1) + 2 * M + h by omega,
                        hVl h hlt_M, hhead_at, hst]; rfl
        have hmem_all : cfg.2.2.1 ∈ ([none, some false, some true] : List BinaryMachine.Symbol) := by
          cases cfg.2.2.1 with | none => simp | some b => cases b <;> simp
        have hFiresOp_ev : ∀ (ρ : Nat → Nat), (r + 1) * W ≤ ρ 1 → ρ 2 = r → ∀ (op : Nat),
            satSigmaB0 ρ σ ((bmFiresOp p c d (.var 2) op).toSigmaB0 1 (.var 1)) =
              match bmTrans p cfg.1 cfg.2.2.1 with
              | some (_, op') => decide (op' = op)
              | none => false := by
          intro ρ hρ1 hρ2 op
          dsimp only [bmFiresOp]; rw [sat_dagBigOr]
          apply Bool.eq_iff_iff.mpr; rw [List.any_eq_true]
          constructor
          · rintro ⟨f, hf, hfsat⟩
            obtain ⟨q, hqr, hq⟩ := List.mem_flatMap.mp hf
            have hqlt : q < p.length := List.mem_range.mp hqr
            obtain ⟨sym, _, hsym⟩ := List.mem_filterMap.mp hq
            cases hb : bmTrans p q sym with
            | none => simp [hb] at hsym
            | some ins =>
                simp only [hb] at hsym; split_ifs at hsym with hop
                obtain rfl := Option.some.inj hsym
                dsimp only [DagForm.toSigmaB0, satSigmaB0, bmPrevSt, NumTerm.eval, NumTerm.evalLen] at hfsat
                simp only [Bool.and_eq_true, hρ2, hW_ev', numConst_evalLen, hY_eq, hSt q (by omega),
                  hScan_ev ρ hρ1 hρ2 sym] at hfsat
                have hqeq : cfg.1 = q := of_decide_eq_true hfsat.1.2
                have hsymeq : cfg.2.2.1 = sym := of_decide_eq_true hfsat.2
                rw [hqeq, hsymeq, hb]; exact decide_eq_true hop
          · cases hb : bmTrans p cfg.1 cfg.2.2.1 with
            | none => intro hm; cases hm
            | some ins =>
                intro hop
                have hopeq : ins.2 = op := of_decide_eq_true hop
                obtain ⟨_, hqlt, _, _, _⟩ := bmTrans_some_props hb
                refine ⟨.and (bmPrevSt p c d (.var 2) cfg.1) (bmScanSym p c d (.var 2) cfg.2.2.1),
                  List.mem_flatMap.mpr ⟨cfg.1, List.mem_range.mpr hqlt,
                    List.mem_filterMap.mpr ⟨cfg.2.2.1, hmem_all, by simp [hb, hopeq]⟩⟩, ?_⟩
                dsimp only [DagForm.toSigmaB0, satSigmaB0, bmPrevSt, NumTerm.eval, NumTerm.evalLen]
                simp only [hρ2, hW_ev', numConst_evalLen, hY_eq, hSt cfg.1 (by omega),
                  hScan_ev ρ hρ1 hρ2 cfg.2.2.1]
                have hlt_i : r * W + cfg.1 < ρ 1 := by
                  have : (r + 1) * W = r * W + W := by rw [Nat.add_mul, Nat.one_mul]
                  omega
                simp [hlt_i]
        have hFiresTo_ev : ∀ (ρ : Nat → Nat), (r + 1) * W ≤ ρ 1 → ρ 2 = r → ∀ (q' : Nat),
            satSigmaB0 ρ σ ((bmFiresTo p c d (.var 2) q').toSigmaB0 1 (.var 1)) =
              match bmTrans p cfg.1 cfg.2.2.1 with
              | some (qt, _) => decide (qt = q')
              | none => false := by
          intro ρ hρ1 hρ2 q'
          dsimp only [bmFiresTo]; rw [sat_dagBigOr]
          apply Bool.eq_iff_iff.mpr; rw [List.any_eq_true]
          constructor
          · rintro ⟨f, hf, hfsat⟩
            obtain ⟨q, hqr, hq⟩ := List.mem_flatMap.mp hf
            have hqlt : q < p.length := List.mem_range.mp hqr
            obtain ⟨sym, _, hsym⟩ := List.mem_filterMap.mp hq
            cases hb : bmTrans p q sym with
            | none => simp [hb] at hsym
            | some ins =>
                simp only [hb] at hsym; split_ifs at hsym with hqt
                obtain rfl := Option.some.inj hsym
                dsimp only [DagForm.toSigmaB0, satSigmaB0, bmPrevSt, NumTerm.eval, NumTerm.evalLen] at hfsat
                simp only [Bool.and_eq_true, hρ2, hW_ev', numConst_evalLen, hY_eq, hSt q (by omega),
                  hScan_ev ρ hρ1 hρ2 sym] at hfsat
                have hqeq : cfg.1 = q := of_decide_eq_true hfsat.1.2
                have hsymeq : cfg.2.2.1 = sym := of_decide_eq_true hfsat.2
                rw [hqeq, hsymeq, hb]; exact decide_eq_true hqt
          · cases hb : bmTrans p cfg.1 cfg.2.2.1 with
            | none => intro hm; cases hm
            | some ins =>
                intro hqt
                have hqteq : ins.1 = q' := of_decide_eq_true hqt
                obtain ⟨_, hqlt, _, _, _⟩ := bmTrans_some_props hb
                refine ⟨.and (bmPrevSt p c d (.var 2) cfg.1) (bmScanSym p c d (.var 2) cfg.2.2.1),
                  List.mem_flatMap.mpr ⟨cfg.1, List.mem_range.mpr hqlt,
                    List.mem_filterMap.mpr ⟨cfg.2.2.1, hmem_all, by simp [hb, hqteq]⟩⟩, ?_⟩
                dsimp only [DagForm.toSigmaB0, satSigmaB0, bmPrevSt, NumTerm.eval, NumTerm.evalLen]
                simp only [hρ2, hW_ev', numConst_evalLen, hY_eq, hSt cfg.1 (by omega),
                  hScan_ev ρ hρ1 hρ2 cfg.2.2.1]
                have hlt_i : r * W + cfg.1 < ρ 1 := by
                  have : (r + 1) * W = r * W + W := by rw [Nat.add_mul, Nat.one_mul]
                  omega
                simp [hlt_i]
        -- At `i = (r + 1) * W + u` (`u < W`), `bmDagNode` selects `bmStepBody` at `r' = r`.
        have hStepPick : ∀ u < W,
            OracleCircuit.lookup y ((r + 1) * W + u) =
              satSigmaB0 (updateEnv (updateEnv (fun _ => 0) 1 ((r + 1) * W + u)) 2 r) σ
                ((bmStepBody p c d).toSigmaB0 1 (.var 1)) := by
          intro u hu
          have hilt : (r + 1) * W + u < (T + 2) * W := by
            have hmul : (r + 2) * W ≤ (T + 2) * W := Nat.mul_le_mul_right W (by omega)
            have hadd : (r + 2) * W = (r + 1) * W + W := by
              rw [show r + 2 = (r + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
            omega
          rw [hBit _ hilt]
          dsimp only [bmDagNode, DagForm.toSigmaB0, satSigmaB0]
          have hnot0 : ¬((r + 1) * W + u < W) := by
            have : W ≤ (r + 1) * W := Nat.le_mul_of_pos_left W (Nat.succ_pos r); omega
          have houtF := hOutOff (updateEnv (fun _ => 0) 1 ((r + 1) * W + u)) (fun k _ => by
            simp only [updateEnv_same]
            have hle : (r + 2) * W ≤ (T + 1) * W := Nat.mul_le_mul_right W (by omega)
            have hadd : (r + 2) * W = (r + 1) * W + W := by
              rw [show r + 2 = (r + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
            omega)
          rw [show (NumTerm.var 1).eval (updateEnv (fun _ => 0) 1 ((r + 1) * W + u)) σ =
              (r + 1) * W + u from by simp [NumTerm.eval, NumTerm.evalLen],
            hW_ev, decide_eq_false hnot0, Bool.false_and, Bool.false_or, hT_ev, houtF, Bool.or_false]
          apply Bool.eq_iff_iff.mpr; rw [List.any_eq_true]
          constructor
          · rintro ⟨r', _, hsatr'⟩
            have hr'eq : r' = r := by
              by_contra hne
              have hF := hStepBodyOff (updateEnv (updateEnv (fun _ => 0) 1 ((r + 1) * W + u)) 2 r')
                (fun v hv => by
                  simp only [updateEnv_ne _ _ (by decide : (1 : Nat) ≠ 2), updateEnv_same]
                  rcases Nat.lt_or_gt_of_ne hne with h1 | h1
                  · have hle : (r' + 2) * W ≤ (r + 1) * W := Nat.mul_le_mul_right W (by omega)
                    have hadd : (r' + 2) * W = (r' + 1) * W + W := by
                      rw [show r' + 2 = (r' + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
                    omega
                  · have hle : (r + 2) * W ≤ (r' + 1) * W := Nat.mul_le_mul_right W (by omega)
                    have hadd : (r + 2) * W = (r + 1) * W + W := by
                      rw [show r + 2 = (r + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
                    omega)
              rw [hF] at hsatr'; cases hsatr'
            subst hr'eq; exact hsatr'
          · intro hsatr; exact ⟨r, List.mem_range.mpr (by omega), hsatr⟩
        have htick : (BinaryMachine.boundedRun p (r + 1) (BinaryMachine.initial x)).1 =
            match BinaryMachine.step p cfg with | none => cfg | some c' => c' := by
          rw [BinaryMachine.boundedRun_succ]; dsimp only [BinaryMachine.tick, cfg]
          cases BinaryMachine.step p cfg <;> rfl
        have hPrev_lt : ∀ (u v : Nat), v < W → r * W + v < (r + 1) * W + u := fun u v hv => by
          have : (r + 1) * W = r * W + W := by rw [Nat.add_mul, Nat.one_mul]
          omega
        -- Lane 1: state bits
        have hLaneSt : ∀ q' < p.length + 1,
            OracleCircuit.lookup y ((r + 1) * W + q') =
              match bmTrans p cfg.1 cfg.2.2.1 with
              | none => decide (cfg.1 = q')
              | some (qt, _) => decide (qt = q') := by
          intro q' hq'
          rw [hStepPick q' (by omega)]
          set ρq := updateEnv (updateEnv (fun _ => 0) 1 ((r + 1) * W + q')) 2 r
          dsimp only [bmStepBody, DagForm.toSigmaB0, satSigmaB0]
          rw [hHdOff ρq (fun j _ => by simp [ρq, updateEnv]; omega),
            hPrOff ρq (fun j _ => by simp [ρq, updateEnv]; omega),
            hVlOff ρq (fun j _ => by simp [ρq, updateEnv]; omega),
            Bool.or_false, Bool.or_false, Bool.or_false]
          dsimp only [bmStepSt]; rw [sat_dagBigOr]
          have hρ1 : (r + 1) * W ≤ ρq 1 := by simp [ρq, updateEnv]
          have hρ2 : ρq 2 = r := by simp [ρq]
          have hbody : satSigmaB0 ρq σ
              ((DagForm.or (.and (.neg (.or (.or (bmFiresOp p c d (.var 2) 1) (bmFiresOp p c d (.var 2) 2))
                (.or (bmFiresOp p c d (.var 2) 3) (.or (bmFiresOp p c d (.var 2) 4) (bmFiresOp p c d (.var 2) 5)))))
                  (bmPrevSt p c d (.var 2) q'))
                (bmFiresTo p c d (.var 2) q')).toSigmaB0 1 (.var 1)) =
              (match bmTrans p cfg.1 cfg.2.2.1 with
               | none => decide (cfg.1 = q') | some (qt, _) => decide (qt = q')) := by
            dsimp only [DagForm.toSigmaB0, satSigmaB0]
            rw [hFiresOp_ev ρq hρ1 hρ2 1, hFiresOp_ev ρq hρ1 hρ2 2, hFiresOp_ev ρq hρ1 hρ2 3,
              hFiresOp_ev ρq hρ1 hρ2 4, hFiresOp_ev ρq hρ1 hρ2 5, hFiresTo_ev ρq hρ1 hρ2 q']
            dsimp only [bmPrevSt, DagForm.toSigmaB0, satSigmaB0, NumTerm.eval, NumTerm.evalLen]
            simp only [hρ2, show ρq 1 = (r + 1) * W + q' from by simp [ρq],
              hW_ev', numConst_evalLen, hY_eq, decide_eq_true (hPrev_lt q' q' (by omega)),
              Bool.true_and, hSt q' hq']
            cases htr : bmTrans p cfg.1 cfg.2.2.1 with
            | none => simp
            | some ins =>
                obtain ⟨_, _, _, hop1, hop5⟩ := bmTrans_some_props htr
                have : ins.2 = 1 ∨ ins.2 = 2 ∨ ins.2 = 3 ∨ ins.2 = 4 ∨ ins.2 = 5 := by omega
                rcases this with h1 | h1 | h1 | h1 | h1 <;> simp [h1]
          apply Bool.eq_iff_iff.mpr; rw [List.any_eq_true]
          constructor
          · rintro ⟨f, hf, hfs⟩; obtain ⟨q'', _, rfl⟩ := List.mem_map.mp hf
            dsimp only [DagForm.toSigmaB0, satSigmaB0, NumTerm.eval, NumTerm.evalLen] at hfs
            simp only [Bool.and_eq_true, decide_eq_true_iff, hρ2,
              show ρq 1 = (r + 1) * W + q' from by simp [ρq],
              hW_ev', numConst_evalLen] at hfs
            have hqq : q'' = q' := by omega
            subst hqq; exact hbody.symm.trans hfs.2
          · intro hgoal
            refine ⟨_, List.mem_map.mpr ⟨q', List.mem_range.mpr hq', rfl⟩, ?_⟩
            dsimp only [DagForm.toSigmaB0, satSigmaB0, NumTerm.eval, NumTerm.evalLen]
            simp only [Bool.and_eq_true, decide_eq_true_iff, hρ2,
              show ρq 1 = (r + 1) * W + q' from by simp [ρq],
              hW_ev', numConst_evalLen]
            exact ⟨trivial, hbody.trans hgoal⟩
        -- Lane 2: head position bits
        have hLaneHd : ∀ j < M,
            OracleCircuit.lookup y ((r + 1) * W + (p.length + 1) + j) =
              decide (bmHeadPos p x T (r + 1) = j) := by
          intro j hj
          rw [show (r + 1) * W + (p.length + 1) + j = (r + 1) * W + (p.length + 1 + j) by omega,
            hStepPick (p.length + 1 + j) (by omega)]
          set ρh := updateEnv (updateEnv (fun _ => 0) 1 ((r + 1) * W + (p.length + 1 + j))) 2 r
          dsimp only [bmStepBody, DagForm.toSigmaB0, satSigmaB0]
          rw [hStOff ρh (fun q' hq' => by simp [ρh, updateEnv]; omega),
            hPrOff ρh (fun j' _ => by simp [ρh, updateEnv]; omega),
            hVlOff ρh (fun j' _ => by simp [ρh, updateEnv]; omega),
            Bool.false_or, Bool.or_false, Bool.or_false]
          dsimp only [bmStepHead, DagForm.toSigmaB0, satSigmaB0]; rw [hM_ev]
          rw [hUniqM j _ _ hj fun j' _ => by
            dsimp only [NumTerm.eval, NumTerm.evalLen]
            simp only [show (updateEnv ρh 3 j') 1 = (r + 1) * W + (p.length + 1 + j) from by
                simp [ρh, updateEnv],
              show (updateEnv ρh 3 j') 2 = r from by simp [ρh, updateEnv],
              show (updateEnv ρh 3 j') 3 = j' from by simp, hW_ev', numConst_evalLen]
            apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_iff]; omega]
          set ρj := updateEnv ρh 3 j
          have hρj1 : ρj 1 = (r + 1) * W + (p.length + 1 + j) := by simp [ρj, ρh, updateEnv]
          have hρj2 : ρj 2 = r := by simp [ρj, ρh, updateEnv]
          have hρj3 : ρj 3 = j := by simp [ρj]
          have hρj1_ge : (r + 1) * W ≤ ρj 1 := by omega
          rw [hFiresOp_ev ρj hρj1_ge hρj2 1, hFiresOp_ev ρj hρj1_ge hρj2 2]
          have hPrevJ : satSigmaB0 ρj σ ((bmPrevHead p c d (.var 2) (.var 3)).toSigmaB0 1 (.var 1)) =
              decide (h = j) := by
            dsimp only [bmPrevHead, DagForm.toSigmaB0, satSigmaB0, NumTerm.eval, NumTerm.evalLen]
            simp only [hρj1, hρj2, hρj3, hW_ev', numConst_evalLen, hY_eq,
              show r * W + (p.length + 1 + j) = r * W + (p.length + 1) + j by omega, hHd j hj,
              decide_eq_true (show r * W + (p.length + 1) + j < (r + 1) * W + (p.length + 1 + j) by
                have := hPrev_lt (p.length + 1 + j) (p.length + 1 + j) (by omega); omega), Bool.true_and]
          have hLeft : satSigmaB0 ρj σ ((DagForm.and (.lt (.add (.var 3) .one) (bmTapeWidthTerm c d))
              (bmPrevHead p c d (.var 2) (.add (.var 3) .one))).toSigmaB0 1 (.var 1)) =
              decide (h - 1 = j) := by
            dsimp only [bmPrevHead, DagForm.toSigmaB0, satSigmaB0, NumTerm.eval, NumTerm.evalLen]
            simp only [hρj1, hρj2, hρj3, hW_ev', hM_ev', numConst_evalLen, hY_eq]
            by_cases hjm : j + 1 < M
            · rw [decide_eq_true hjm, Bool.true_and,
                decide_eq_true (hPrev_lt (p.length + 1 + j) (p.length + 1 + (j + 1)) (by omega)),
                Bool.true_and, show r * W + (p.length + 1 + (j + 1)) = r * W + (p.length + 1) + (j + 1) by omega,
                hHd (j + 1) hjm]
              apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_iff]; omega
            · rw [decide_eq_false hjm, Bool.false_and]
              exact (decide_eq_false (by omega)).symm
          have hRight : satSigmaB0 ρj σ ((DagForm.bEx 5 (.var 3)
              (.and (.eq (.add (.var 5) .one) (.var 3)) (bmPrevHead p c d (.var 2) (.var 5)))).toSigmaB0 1 (.var 1)) =
              decide (h + 1 = j) := by
            dsimp only [bmPrevHead, DagForm.toSigmaB0, satSigmaB0, NumTerm.eval, NumTerm.evalLen]
            rw [hρj3]
            apply Bool.eq_iff_iff.mpr; rw [List.any_eq_true, decide_eq_true_iff]
            simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_iff, updateEnv_same,
              updateEnv_ne _ _ (by decide : (1 : Nat) ≠ 5), updateEnv_ne _ _ (by decide : (2 : Nat) ≠ 5),
              updateEnv_ne _ _ (by decide : (3 : Nat) ≠ 5), hρj1, hρj2, hρj3,
              hW_ev', numConst_evalLen, hY_eq]
            constructor
            · rintro ⟨k, hk, hk1, _, hhk⟩
              rw [show r * W + (p.length + 1 + k) = r * W + (p.length + 1) + k by omega,
                hHd k (by omega)] at hhk
              have := of_decide_eq_true hhk; omega
            · intro hhj
              refine ⟨h, by omega, hhj, hPrev_lt (p.length + 1 + j) (p.length + 1 + h) (by omega), ?_⟩
              rw [show r * W + (p.length + 1 + h) = r * W + (p.length + 1) + h by omega, hHd h hlt_M]; simp
          dsimp only [DagForm.toSigmaB0, satSigmaB0] at hLeft hRight
          rw [hLeft, hRight, hPrevJ]
          dsimp only [bmHeadPos]
          rcases Option.eq_none_or_eq_some (bmTrans p cfg.1 cfg.2.2.1) with htr | ⟨⟨qt, op⟩, htr⟩
          · simp [cfg, h] at htr ⊢; simp [htr]
          · obtain ⟨_, _, _, hop1, hop5⟩ := bmTrans_some_props htr
            dsimp only [cfg] at htr
            have : op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [cfg, h, htr]
        -- Lane 3: presence bits
        have hLanePr : ∀ j < M,
            OracleCircuit.lookup y ((r + 1) * W + (p.length + 1) + M + j) =
              match bmTrans p cfg.1 cfg.2.2.1 with
              | some (_, 3) => if j = h then false else (bmTapeAt cfg.2 h j).isSome
              | some (_, 4) => if j = h then true else (bmTapeAt cfg.2 h j).isSome
              | some (_, 5) => if j = h then true else (bmTapeAt cfg.2 h j).isSome
              | _ => (bmTapeAt cfg.2 h j).isSome := by
          intro j hj
          rw [show (r + 1) * W + (p.length + 1) + M + j = (r + 1) * W + (p.length + 1 + (M + j)) by omega,
            hStepPick (p.length + 1 + (M + j)) (by omega)]
          set ρp := updateEnv (updateEnv (fun _ => 0) 1 ((r + 1) * W + (p.length + 1 + (M + j)))) 2 r
          dsimp only [bmStepBody, DagForm.toSigmaB0, satSigmaB0]
          rw [hStOff ρp (fun q' hq' => by simp [ρp, updateEnv]; omega),
            hHdOff ρp (fun j' hj' => by simp [ρp, updateEnv]; omega),
            hVlOff ρp (fun j' _ => by simp [ρp, updateEnv]; omega),
            Bool.false_or, Bool.false_or, Bool.or_false]
          dsimp only [bmStepPres, DagForm.toSigmaB0, satSigmaB0]; rw [hM_ev]
          rw [hUniqM j _ _ hj fun j' _ => by
            dsimp only [NumTerm.eval, NumTerm.evalLen]
            simp only [show (updateEnv ρp 3 j') 1 = (r + 1) * W + (p.length + 1 + (M + j)) from by
                simp [ρp, updateEnv],
              show (updateEnv ρp 3 j') 2 = r from by simp [ρp, updateEnv],
              show (updateEnv ρp 3 j') 3 = j' from by simp, hW_ev', hM_ev', numConst_evalLen]
            apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_iff]; omega]
          set ρj := updateEnv ρp 3 j
          have hρj1 : ρj 1 = (r + 1) * W + (p.length + 1 + (M + j)) := by simp [ρj, ρp, updateEnv]
          have hρj2 : ρj 2 = r := by simp [ρj, ρp, updateEnv]
          have hρj3 : ρj 3 = j := by simp [ρj]
          have hρj1_ge : (r + 1) * W ≤ ρj 1 := by omega
          rw [hFiresOp_ev ρj hρj1_ge hρj2 3, hFiresOp_ev ρj hρj1_ge hρj2 4, hFiresOp_ev ρj hρj1_ge hρj2 5]
          have hPrevHJ : satSigmaB0 ρj σ ((bmPrevHead p c d (.var 2) (.var 3)).toSigmaB0 1 (.var 1)) =
              decide (h = j) := by
            dsimp only [bmPrevHead, DagForm.toSigmaB0, satSigmaB0, NumTerm.eval, NumTerm.evalLen]
            simp only [hρj1, hρj2, hρj3, hW_ev', numConst_evalLen, hY_eq,
              show r * W + (p.length + 1 + j) = r * W + (p.length + 1) + j by omega, hHd j hj,
              decide_eq_true (show r * W + (p.length + 1) + j < (r + 1) * W + (p.length + 1 + (M + j)) by
                have := hPrev_lt (p.length + 1 + (M + j)) (p.length + 1 + j) (by omega); omega),
              Bool.true_and]
          have hPrevPJ : satSigmaB0 ρj σ ((bmPrevPres p c d (.var 2) (.var 3)).toSigmaB0 1 (.var 1)) =
              (bmTapeAt cfg.2 h j).isSome := by
            dsimp only [bmPrevPres, DagForm.toSigmaB0, satSigmaB0, NumTerm.eval, NumTerm.evalLen]
            simp only [hρj1, hρj2, hρj3, hW_ev', hM_ev', numConst_evalLen, hY_eq,
              show r * W + (p.length + 1 + (M + j)) = r * W + (p.length + 1) + M + j by omega, hPr j hj,
              decide_eq_true (show r * W + (p.length + 1) + M + j < (r + 1) * W + (p.length + 1 + (M + j)) by
                have := hPrev_lt (p.length + 1 + (M + j)) (p.length + 1 + (M + j)) (by omega); omega),
              Bool.true_and]
          rw [hPrevHJ, hPrevPJ]
          cases htr : bmTrans p cfg.1 cfg.2.2.1 with
          | none => simp
          | some ins =>
              obtain ⟨qt, op⟩ := ins
              obtain ⟨_, _, _, hop1, hop5⟩ := bmTrans_some_props htr
              have : op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 := by omega
              rcases this with rfl | rfl | rfl | rfl | rfl
              · simp
              · simp
              · by_cases hjeq : j = h
                · subst hjeq; simp
                · simp [hjeq, Ne.symm hjeq]
              · by_cases hjeq : j = h
                · subst hjeq; simp
                · simp [hjeq, Ne.symm hjeq]
              · by_cases hjeq : j = h
                · subst hjeq; simp
                · simp [hjeq, Ne.symm hjeq]
        -- Lane 4: value bits
        have hLaneVl : ∀ j < M,
            OracleCircuit.lookup y ((r + 1) * W + (p.length + 1) + 2 * M + j) =
              match bmTrans p cfg.1 cfg.2.2.1 with
              | some (_, 3) => if j = h then false else (bmTapeAt cfg.2 h j).getD false
              | some (_, 4) => if j = h then false else (bmTapeAt cfg.2 h j).getD false
              | some (_, 5) => if j = h then true else (bmTapeAt cfg.2 h j).getD false
              | _ => (bmTapeAt cfg.2 h j).getD false := by
          intro j hj
          rw [show (r + 1) * W + (p.length + 1) + 2 * M + j = (r + 1) * W + (p.length + 1 + (M + M + j)) by omega,
            hStepPick (p.length + 1 + (M + M + j)) (by omega)]
          set ρv := updateEnv (updateEnv (fun _ => 0) 1 ((r + 1) * W + (p.length + 1 + (M + M + j)))) 2 r
          dsimp only [bmStepBody, DagForm.toSigmaB0, satSigmaB0]
          rw [hStOff ρv (fun q' hq' => by simp [ρv, updateEnv]; omega),
            hHdOff ρv (fun j' hj' => by simp [ρv, updateEnv]; omega),
            hPrOff ρv (fun j' hj' => by simp [ρv, updateEnv]; omega),
            Bool.false_or, Bool.false_or, Bool.false_or]
          dsimp only [bmStepVal, DagForm.toSigmaB0, satSigmaB0]; rw [hM_ev]
          rw [hUniqM j _ _ hj fun j' _ => by
            dsimp only [NumTerm.eval, NumTerm.evalLen]
            simp only [show (updateEnv ρv 3 j') 1 = (r + 1) * W + (p.length + 1 + (M + M + j)) from by
                simp [ρv, updateEnv],
              show (updateEnv ρv 3 j') 2 = r from by simp [ρv, updateEnv],
              show (updateEnv ρv 3 j') 3 = j' from by simp, hW_ev', hM_ev', numConst_evalLen]
            apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_iff]; omega]
          set ρj := updateEnv ρv 3 j
          have hρj1 : ρj 1 = (r + 1) * W + (p.length + 1 + (M + M + j)) := by
            simp [ρj, ρv, updateEnv]
          have hρj2 : ρj 2 = r := by simp [ρj, ρv, updateEnv]
          have hρj3 : ρj 3 = j := by simp [ρj]
          have hρj1_ge : (r + 1) * W ≤ ρj 1 := by omega
          rw [hFiresOp_ev ρj hρj1_ge hρj2 3, hFiresOp_ev ρj hρj1_ge hρj2 4, hFiresOp_ev ρj hρj1_ge hρj2 5]
          have hPrevHJ : satSigmaB0 ρj σ ((bmPrevHead p c d (.var 2) (.var 3)).toSigmaB0 1 (.var 1)) =
              decide (h = j) := by
            dsimp only [bmPrevHead, DagForm.toSigmaB0, satSigmaB0, NumTerm.eval, NumTerm.evalLen]
            simp only [hρj1, hρj2, hρj3, hW_ev', numConst_evalLen, hY_eq,
              show r * W + (p.length + 1 + j) = r * W + (p.length + 1) + j by omega, hHd j hj,
              decide_eq_true (show r * W + (p.length + 1) + j < (r + 1) * W + (p.length + 1 + (M + M + j)) by
                have := hPrev_lt (p.length + 1 + (M + M + j)) (p.length + 1 + j) (by omega); omega),
              Bool.true_and]
          have hPrevVJ : satSigmaB0 ρj σ ((bmPrevVal p c d (.var 2) (.var 3)).toSigmaB0 1 (.var 1)) =
              (bmTapeAt cfg.2 h j).getD false := by
            dsimp only [bmPrevVal, DagForm.toSigmaB0, satSigmaB0, NumTerm.eval, NumTerm.evalLen]
            simp only [hρj1, hρj2, hρj3, hW_ev', hM_ev', numConst_evalLen, hY_eq,
              show r * W + (p.length + 1 + (M + M + j)) = r * W + (p.length + 1) + 2 * M + j by omega, hVl j hj,
              decide_eq_true (show r * W + (p.length + 1) + 2 * M + j <
                  (r + 1) * W + (p.length + 1 + (M + M + j)) by
                have := hPrev_lt (p.length + 1 + (M + M + j)) (p.length + 1 + (M + M + j)) (by omega); omega),
              Bool.true_and]
          rw [hPrevHJ, hPrevVJ]
          cases htr : bmTrans p cfg.1 cfg.2.2.1 with
          | none => simp
          | some ins =>
              obtain ⟨qt, op⟩ := ins
              obtain ⟨_, _, _, hop1, hop5⟩ := bmTrans_some_props htr
              have : op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 := by omega
              rcases this with rfl | rfl | rfl | rfl | rfl
              · simp
              · simp
              · by_cases hjeq : j = h
                · subst hjeq; simp
                · simp [hjeq, Ne.symm hjeq]
              · by_cases hjeq : j = h
                · subst hjeq; simp
                · simp [hjeq, Ne.symm hjeq]
              · by_cases hjeq : j = h
                · subst hjeq; simp
                · simp [hjeq, Ne.symm hjeq]
        -- Combine all 4 lanes across the 6 cases of `bmTrans p cfg.1 cfg.2.2.1`!
        cases htr : bmTrans p cfg.1 cfg.2.2.1 with
        | none =>
            have hnext : (BinaryMachine.boundedRun p (r + 1) (BinaryMachine.initial x)).1 = cfg := by
              rw [htick, bmTrans_none_step htr]
            have hheadN : bmHeadPos p x T (r + 1) = h := by dsimp only [bmHeadPos]; rw [htr]
            refine ⟨fun q' hq' => by rw [hLaneSt q' hq', htr, hnext],
              fun j hj => hLaneHd j hj,
              fun j hj => by rw [hLanePr j hj, htr, hnext, hheadN],
              fun j hj => by rw [hLaneVl j hj, htr, hnext, hheadN]⟩
        | some ins =>
            obtain ⟨qt, op⟩ := ins
            obtain ⟨hlu, _, hqt, hop1, hop5⟩ := bmTrans_some_props htr
            have hstep_eq : BinaryMachine.step p cfg = (BinaryMachine.action op cfg.2).map (qt, ·) := by
              simp only [BinaryMachine.step, hlu, Option.bind_some, hqt, ↓reduceIte]
            have : op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl
            · have hnext : (BinaryMachine.boundedRun p (r + 1) (BinaryMachine.initial x)).1 =
                  (qt, BinaryMachine.left cfg.2) := by
                rw [htick, hstep_eq]; simp [BinaryMachine.action]
              have hheadN : bmHeadPos p x T (r + 1) = h - 1 := by dsimp only [bmHeadPos]; rw [htr]; rfl
              refine ⟨fun q' hq' => by rw [hLaneSt q' hq', htr, hnext],
                fun j hj => hLaneHd j hj,
                fun j hj => by rw [hLanePr j hj, htr, hnext, hheadN, bmTapeAt_left cfg.2 (by omega)]; rfl,
                fun j hj => by rw [hLaneVl j hj, htr, hnext, hheadN, bmTapeAt_left cfg.2 (by omega)]; rfl⟩
            · have hnext : (BinaryMachine.boundedRun p (r + 1) (BinaryMachine.initial x)).1 =
                  (qt, BinaryMachine.right cfg.2) := by
                rw [htick, hstep_eq]; simp [BinaryMachine.action]
              have hheadN : bmHeadPos p x T (r + 1) = h + 1 := by dsimp only [bmHeadPos]; rw [htr]; rfl
              refine ⟨fun q' hq' => by rw [hLaneSt q' hq', htr, hnext],
                fun j hj => hLaneHd j hj,
                fun j hj => by rw [hLanePr j hj, htr, hnext, hheadN, bmTapeAt_right]; rfl,
                fun j hj => by rw [hLaneVl j hj, htr, hnext, hheadN, bmTapeAt_right]; rfl⟩
            · have hnext : (BinaryMachine.boundedRun p (r + 1) (BinaryMachine.initial x)).1 =
                  (qt, BinaryMachine.write none cfg.2) := by
                rw [htick, hstep_eq]; simp [BinaryMachine.action]
              have hheadN : bmHeadPos p x T (r + 1) = h := by dsimp only [bmHeadPos]; rw [htr]; rfl
              refine ⟨fun q' hq' => by rw [hLaneSt q' hq', htr, hnext],
                fun j hj => hLaneHd j hj,
                fun j hj => by rw [hLanePr j hj, htr, hnext, hheadN, bmTapeAt_write]; split_ifs <;> rfl,
                fun j hj => by rw [hLaneVl j hj, htr, hnext, hheadN, bmTapeAt_write]; split_ifs <;> rfl⟩
            · have hnext : (BinaryMachine.boundedRun p (r + 1) (BinaryMachine.initial x)).1 =
                  (qt, BinaryMachine.write (some false) cfg.2) := by
                rw [htick, hstep_eq]; simp [BinaryMachine.action]
              have hheadN : bmHeadPos p x T (r + 1) = h := by dsimp only [bmHeadPos]; rw [htr]; rfl
              refine ⟨fun q' hq' => by rw [hLaneSt q' hq', htr, hnext],
                fun j hj => hLaneHd j hj,
                fun j hj => by rw [hLanePr j hj, htr, hnext, hheadN, bmTapeAt_write]; split_ifs <;> rfl,
                fun j hj => by rw [hLaneVl j hj, htr, hnext, hheadN, bmTapeAt_write]; split_ifs <;> rfl⟩
            · have hnext : (BinaryMachine.boundedRun p (r + 1) (BinaryMachine.initial x)).1 =
                  (qt, BinaryMachine.write (some true) cfg.2) := by
                rw [htick, hstep_eq]; simp [BinaryMachine.action]
              have hheadN : bmHeadPos p x T (r + 1) = h := by dsimp only [bmHeadPos]; rw [htr]; rfl
              refine ⟨fun q' hq' => by rw [hLaneSt q' hq', htr, hnext],
                fun j hj => hLaneHd j hj,
                fun j hj => by rw [hLanePr j hj, htr, hnext, hheadN, bmTapeAt_write]; split_ifs <;> rfl,
                fun j hj => by rw [hLaneVl j hj, htr, hnext, hheadN, bmTapeAt_write]; split_ifs <;> rfl⟩
  -- Now prove row `T + 1` equals `encodeVarWord (tapeWord final.2) M` and `(tapeWord final.2).length < M`.
  refine ⟨hRows, ?_⟩
  obtain ⟨_, hHdT, hPrT, hVlT⟩ := hRows T (Nat.le_refl T)
  obtain ⟨_, hhiT, _, hblT⟩ := bmHeadPos_bounds p x T T (Nat.le_refl T)
  set hT := bmHeadPos p x T T
  set wOut := tapeWord final.2
  have hT_lt_M : hT < M := by omega
  obtain ⟨hPref_some, hPref_none⟩ := readTapePrefix_spec (final.2.2.1 :: final.2.2.2)
  have hwLen_bound : hT + wOut.length ≤ 2 * T + x.length := by
    by_contra hgt
    have hk0 : 2 * T + x.length - hT < wOut.length := by omega
    have h1 := hPref_some (2 * T + x.length - hT) hk0
    have h2 := bmTapeAt_head_add final.2 hT (2 * T + x.length - hT)
    rw [show hT + (2 * T + x.length - hT) = 2 * T + x.length by omega, h1] at h2
    have h3 := hblT (2 * T + x.length) (by omega)
    rw [h2] at h3; cases h3
  have hwLen_lt_M : wOut.length < M := by omega
  have hOutPres_ev : ∀ (v : Nat), v ≠ 1 → v ≠ 4 → ∀ (ρ : Nat → Nat), (T + 1) * W ≤ ρ 1 →
      satSigmaB0 ρ σ ((bmOutPresAt p c d (.var v)).toSigmaB0 1 (.var 1)) =
        (decide (hT + ρ v < M) && (bmTapeAt final.2 hT (hT + ρ v)).isSome) := by
    intro v hv1 hv4 ρ hρ1
    dsimp only [bmOutPresAt, bmPrevHead, bmPrevPres, DagForm.toSigmaB0, satSigmaB0]
    have hPrevT : ∀ u < W, T * W + u < ρ 1 := fun u hu => by
      have : (T + 1) * W = T * W + W := by rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [hM_ev]
    apply Bool.eq_iff_iff.mpr; rw [List.any_eq_true, Bool.and_eq_true, decide_eq_true_iff]
    constructor
    · rintro ⟨j, hj, hsatj⟩
      have hjlt : j < M := List.mem_range.mp hj
      dsimp only [NumTerm.eval, NumTerm.evalLen] at hsatj
      simp only [Bool.and_eq_true, decide_eq_true_iff, updateEnv_same,
        updateEnv_ne _ _ (by decide : (1 : Nat) ≠ 4), updateEnv_ne _ _ hv4,
        hT_ev', hW_ev', hM_ev', numConst_evalLen, hY_eq] at hsatj
      rw [show T * W + (p.length + 1 + j) = T * W + (p.length + 1) + j by omega, hHdT j hjlt] at hsatj
      have hjeq : hT = j := of_decide_eq_true hsatj.1.2
      subst hjeq
      have hltM : hT + ρ v < M := hsatj.2.1
      rw [show T * W + (p.length + 1 + (M + (hT + ρ v))) =
        T * W + (p.length + 1) + M + (hT + ρ v) by omega, hPrT (hT + ρ v) hltM] at hsatj
      exact ⟨hltM, hsatj.2.2.2⟩
    · rintro ⟨hltM, hsome⟩
      refine ⟨hT, List.mem_range.mpr hT_lt_M, ?_⟩
      dsimp only [NumTerm.eval, NumTerm.evalLen]
      simp only [Bool.and_eq_true, decide_eq_true_iff, updateEnv_same,
        updateEnv_ne _ _ (by decide : (1 : Nat) ≠ 4), updateEnv_ne _ _ hv4,
        hT_ev', hW_ev', hM_ev', numConst_evalLen, hY_eq]
      refine ⟨⟨hPrevT (p.length + 1 + hT) (by omega), ?_⟩, hltM,
        hPrevT (p.length + 1 + (M + (hT + ρ v))) (by omega), ?_⟩
      · rw [show T * W + (p.length + 1 + hT) = T * W + (p.length + 1) + hT by omega, hHdT hT hT_lt_M]; simp
      · rw [show T * W + (p.length + 1 + (M + (hT + ρ v))) =
          T * W + (p.length + 1) + M + (hT + ρ v) by omega, hPrT (hT + ρ v) hltM]; exact hsome
  have hOutVal_ev : ∀ (ρ : Nat → Nat), (T + 1) * W ≤ ρ 1 →
      satSigmaB0 ρ σ ((bmOutValAt p c d (.var 5)).toSigmaB0 1 (.var 1)) =
        (decide (hT + ρ 5 < M) && (bmTapeAt final.2 hT (hT + ρ 5)).isSome &&
          (bmTapeAt final.2 hT (hT + ρ 5)).getD false) := by
    intro ρ hρ1
    dsimp only [bmOutValAt, bmPrevHead, bmPrevPres, bmPrevVal, DagForm.toSigmaB0, satSigmaB0]
    have hPrevT : ∀ u < W, T * W + u < ρ 1 := fun u hu => by
      have : (T + 1) * W = T * W + W := by rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [hM_ev]
    apply Bool.eq_iff_iff.mpr; rw [List.any_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff]
    constructor
    · rintro ⟨j, hj, hsatj⟩
      have hjlt : j < M := List.mem_range.mp hj
      dsimp only [NumTerm.eval, NumTerm.evalLen] at hsatj
      simp only [Bool.and_eq_true, decide_eq_true_iff, updateEnv_same,
        updateEnv_ne _ _ (by decide : (1 : Nat) ≠ 4), updateEnv_ne _ _ (by decide : (5 : Nat) ≠ 4),
        hT_ev', hW_ev', hM_ev', numConst_evalLen, hY_eq] at hsatj
      rw [show T * W + (p.length + 1 + j) = T * W + (p.length + 1) + j by omega, hHdT j hjlt] at hsatj
      have hjeq : hT = j := of_decide_eq_true hsatj.1.2
      subst hjeq
      have hltM : hT + ρ 5 < M := hsatj.2.1
      rw [show T * W + (p.length + 1 + (M + (hT + ρ 5))) =
        T * W + (p.length + 1) + M + (hT + ρ 5) by omega, hPrT (hT + ρ 5) hltM,
        show T * W + (p.length + 1 + (M + M + (hT + ρ 5))) =
        T * W + (p.length + 1) + 2 * M + (hT + ρ 5) by omega, hVlT (hT + ρ 5) hltM] at hsatj
      exact ⟨⟨hltM, hsatj.2.2.1.2⟩, hsatj.2.2.2.2⟩
    · rintro ⟨⟨hltM, hsome⟩, hval⟩
      refine ⟨hT, List.mem_range.mpr hT_lt_M, ?_⟩
      dsimp only [NumTerm.eval, NumTerm.evalLen]
      simp only [Bool.and_eq_true, decide_eq_true_iff, updateEnv_same,
        updateEnv_ne _ _ (by decide : (1 : Nat) ≠ 4), updateEnv_ne _ _ (by decide : (5 : Nat) ≠ 4),
        hT_ev', hW_ev', hM_ev', numConst_evalLen, hY_eq]
      refine ⟨⟨hPrevT (p.length + 1 + hT) (by omega), ?_⟩, hltM,
        ⟨hPrevT (p.length + 1 + (M + (hT + ρ 5))) (by omega), ?_⟩,
        hPrevT (p.length + 1 + (M + M + (hT + ρ 5))) (by omega), ?_⟩
      · rw [show T * W + (p.length + 1 + hT) = T * W + (p.length + 1) + hT by omega, hHdT hT hT_lt_M]; simp
      · rw [show T * W + (p.length + 1 + (M + (hT + ρ 5))) =
          T * W + (p.length + 1) + M + (hT + ρ 5) by omega, hPrT (hT + ρ 5) hltM]; exact hsome
      · rw [show T * W + (p.length + 1 + (M + M + (hT + ρ 5))) =
          T * W + (p.length + 1) + 2 * M + (hT + ρ 5) by omega, hVlT (hT + ρ 5) hltM]; exact hval
  have hTape_lt : ∀ k < wOut.length,
      hT + k < M ∧ bmTapeAt final.2 hT (hT + k) = some (wOut.getD k false) := fun k hk => by
    refine ⟨by omega, ?_⟩
    rw [bmTapeAt_head_add, hPref_some k hk]; rfl
  have hTape_eq : hT + wOut.length < M ∧ bmTapeAt final.2 hT (hT + wOut.length) = none := by
    refine ⟨by omega, ?_⟩
    dsimp only [wOut, tapeWord]
    rw [bmTapeAt_head_add, hPref_none]
  have hOutBit : ∀ k < M,
      OracleCircuit.lookup y ((T + 1) * W + k) = OracleCircuit.lookup (encodeVarWord wOut M) k := by
    intro k hk
    have hklt : (T + 1) * W + k < (T + 2) * W := by
      have : (T + 2) * W = (T + 1) * W + W := by
        rw [show T + 2 = (T + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
      omega
    rw [hBit _ hklt]
    dsimp only [bmDagNode, DagForm.toSigmaB0, satSigmaB0]
    have hnot0 : ¬((T + 1) * W + k < W) := by
      have : W ≤ (T + 1) * W := Nat.le_mul_of_pos_left W (Nat.succ_pos T); omega
    have hSteps0 : ((List.range ((bmClockTerm c d).eval (updateEnv (fun _ => 0) 1 ((T + 1) * W + k)) σ)).any
        fun r' => satSigmaB0 (updateEnv (updateEnv (fun _ => 0) 1 ((T + 1) * W + k)) 2 r') σ
          ((bmStepBody p c d).toSigmaB0 1 (.var 1))) = false := by
      rw [hT_ev, List.any_eq_false]; intro r' hr'
      have hr'lt : r' < T := List.mem_range.mp hr'
      rw [hStepBodyOff (updateEnv (updateEnv (fun _ => 0) 1 ((T + 1) * W + k)) 2 r') fun v hv => by
        simp only [updateEnv_ne _ _ (by decide : (1 : Nat) ≠ 2), updateEnv_same]
        have hle : (r' + 2) * W ≤ (T + 1) * W := Nat.mul_le_mul_right W (by omega)
        have hadd : (r' + 2) * W = (r' + 1) * W + W := by
          rw [show r' + 2 = (r' + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
        omega]
      simp
    rw [show (NumTerm.var 1).eval (updateEnv (fun _ => 0) 1 ((T + 1) * W + k)) σ =
        (T + 1) * W + k from by simp [NumTerm.eval, NumTerm.evalLen],
      hW_ev, decide_eq_false hnot0, Bool.false_and, Bool.false_or, hSteps0, Bool.false_or]
    dsimp only [bmOutRow, DagForm.toSigmaB0, satSigmaB0]; rw [hM_ev]
    rw [hUniqM k _ _ hk fun k' _ => by
      dsimp only [NumTerm.eval, NumTerm.evalLen]
      simp only [updateEnv_ne _ _ (by decide : (1 : Nat) ≠ 5), updateEnv_same, hOS_ev']
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_iff]; omega]
    set ρk := updateEnv (updateEnv (fun _ => 0) 1 ((T + 1) * W + k)) 5 k
    have hρk1 : (T + 1) * W ≤ ρk 1 := by
      simp only [ρk, updateEnv_ne _ _ (by decide : (1 : Nat) ≠ 5), updateEnv_same]; omega
    have hρk5 : ρk 5 = k := by simp [ρk]
    dsimp only [DagForm.toSigmaB0, satSigmaB0, NumTerm.eval, NumTerm.evalLen]
    rw [hρk5, hOutVal_ev ρk hρk1, hOutPres_ev 5 (by decide) (by decide) ρk hρk1, hρk5,
      encodeVarWord_lookup wOut hwLen_lt_M k]
    have hAllPres : ∀ (m : Nat), m ≤ wOut.length →
        ((List.range m).all fun k' =>
          satSigmaB0 (updateEnv ρk 6 k') σ ((bmOutPresAt p c d (.var 6)).toSigmaB0 1 (.var 1))) = true := by
      intro m hm; rw [List.all_eq_true]; intro k' hk'
      have hk'lt : k' < m := List.mem_range.mp hk'
      rw [hOutPres_ev 6 (by decide) (by decide) (updateEnv ρk 6 k')
        (by simp [hρk1])]
      simp only [updateEnv_same, (hTape_lt k' (by omega)).1, (hTape_lt k' (by omega)).2,
        decide_true, Option.isSome_some, Bool.and_self]
    have hAllPresF : ∀ (m : Nat), wOut.length < m →
        ((List.range m).all fun k' =>
          satSigmaB0 (updateEnv ρk 6 k') σ ((bmOutPresAt p c d (.var 6)).toSigmaB0 1 (.var 1))) = false := by
      intro m hm
      cases hall : ((List.range m).all fun k' =>
          satSigmaB0 (updateEnv ρk 6 k') σ ((bmOutPresAt p c d (.var 6)).toSigmaB0 1 (.var 1))) with
      | false => rfl
      | true =>
          rw [List.all_eq_true] at hall
          have hw := hall wOut.length (List.mem_range.mpr hm)
          rw [hOutPres_ev 6 (by decide) (by decide) (updateEnv ρk 6 wOut.length)
            (by simp [hρk1])] at hw
          simp only [updateEnv_same, hTape_eq.2, Option.isSome_none, Bool.and_false] at hw
          cases hw
    by_cases hk1 : k < wOut.length
    · simp only [hk1, ↓reduceIte, hAllPres (k + 1) (by omega), hAllPres k (by omega),
        (hTape_lt k hk1).1, (hTape_lt k hk1).2, decide_true, Option.isSome_some, Option.getD_some,
        Bool.true_and, Bool.not_true, Bool.and_false, Bool.or_false]
      dsimp only [OracleCircuit.lookup]; rw [List.getD_eq_getElem?_getD]
    · by_cases hk2 : k = wOut.length
      · subst hk2
        simp only [Nat.lt_irrefl, ↓reduceIte, hAllPresF (wOut.length + 1) (by omega),
          hAllPres wOut.length (Nat.le_refl _), hTape_eq.2, Option.isSome_none, Bool.and_false,
          Bool.false_and, Bool.false_or, Bool.not_false, Bool.true_and]
      · simp only [hk1, hk2, ↓reduceIte, hAllPresF (k + 1) (by omega), hAllPresF k (by omega),
          Bool.false_and, Bool.or_self]
  refine ⟨?_, hwLen_lt_M⟩
  have hylen : y.length = (T + 2) * W := by
    rw [hlen]; dsimp only [bmTotLenTerm, bmRowWidthTerm, bmTapeWidthTerm, NumTerm.eval, NumTerm.evalLen]
    have hc := bmClockTerm_eval c d x; dsimp only [NumTerm.eval] at hc
    rw [hc, numConst_evalLen, numConst_evalLen, numConst_evalLen]; simp only [singleStr, ↓reduceIte]
    dsimp only [T, M, W]; congr 1; omega
  have haddW : (T + 2) * W = (T + 1) * W + W := by
    rw [show T + 2 = (T + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
  have hwin_len : ((y.drop ((T + 1) * W)).take M).length = M := by
    rw [List.length_take, List.length_drop, hylen]; omega
  apply List.ext_getElem (by rw [hwin_len, encodeVarWord_length wOut hwLen_lt_M])
  intro k hk1 hk2
  have hkM : k < M := by omega
  let win := (y.drop ((T + 1) * W)).take M
  let enc := encodeVarWord wOut M
  have h1 : win[k]'hk1 = OracleCircuit.lookup y ((T + 1) * W + k) := by
    dsimp only [win, OracleCircuit.lookup]
    rw [List.getElem_take, List.getElem_drop, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have h2 : enc[k]'hk2 = OracleCircuit.lookup enc k := by
    dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem hk2, Option.getD_some]
  change win[k]'hk1 = enc[k]'hk2
  rw [h1, h2, hOutBit k hkM]

/-- **Cook–Nguyen (`2010`) Converse `FP → V¹` Definability:**
Every polynomial-time `BinaryMachine` word function `f : Word → Word` (`InBM_FP f`) is provably
total in `V¹`, with a `V¹`-provable bounded `Σ^B_1` tableau witness whose designated output window
decodes via `decodeVarWord` to `f x` for every `x : Word`. -/
theorem bm_fp_definable_in_v1 {f : Word → Word} (hf : InBM_FP f) :
    ∃ (lenTerm outStart outLen : NumTerm) (φ : SigmaB0Form),
      lenTerm.maxVar = 0 ∧ (∀ U, U ≠ 0 → lenTerm.hasStrVar U = false) ∧
      outStart.maxVar = 0 ∧ (∀ U, U ≠ 0 → outStart.hasStrVar U = false) ∧
      outLen.maxVar = 0 ∧ (∀ U, U ≠ 0 → outLen.hasStrVar U = false) ∧
      Nonempty (V1Proof [] [] [.bExStr 1 lenTerm φ]) ∧
      ∀ (x y : Word), y.length = lenTerm.eval (fun _ => 0) (singleStr x) →
        satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 y) φ = true →
        decodeVarWord ((y.drop (outStart.eval (fun _ => 0) (singleStr x))).take
          (outLen.eval (fun _ => 0) (singleStr x))) = f x := by
  rcases hf with ⟨w⟩
  have ⟨hMm, hMs, _, _, hTm, hTs, hOSm, hOSs⟩ := bmTerms_meta w.prog w.coeff w.deg
  have ⟨hN0, hNo1⟩ := bmDagNode_props w.prog w.coeff w.deg
  refine ⟨bmTotLenTerm w.prog w.coeff w.deg, bmOutStartTerm w.prog w.coeff w.deg,
    bmTapeWidthTerm w.coeff w.deg, dagAxiomForm (bmTotLenTerm w.prog w.coeff w.deg) 1
      (bmDagNode w.prog w.coeff w.deg) 1,
    hTm, fun U hU => numTerm_hasStrVar_of_maxZero _ hTs hU,
    hOSm, fun U hU => numTerm_hasStrVar_of_maxZero _ hOSs hU,
    hMm, fun U hU => numTerm_hasStrVar_of_maxZero _ hMs hU,
    ⟨v1_dag_from_ind (bmTotLenTerm w.prog w.coeff w.deg) 1 (bmDagNode w.prog w.coeff w.deg)
      hTs (by omega) hN0 hNo1⟩,
    fun x y hlen hsat => ?_⟩
  obtain ⟨_, hwin, hwlt⟩ := bmDag_sat_spec w.prog w.coeff w.deg x y hlen hsat
  have hOS : (bmOutStartTerm w.prog w.coeff w.deg).eval (fun _ => 0) (singleStr x) =
      (w.coeff * (x.length + 1) ^ w.deg + 1) *
        ((w.prog.length + 1) + 3 * (2 * (w.coeff * (x.length + 1) ^ w.deg) + x.length + 2)) := by
    dsimp only [bmOutStartTerm, bmRowWidthTerm, bmTapeWidthTerm, NumTerm.eval, NumTerm.evalLen]
    have hc := bmClockTerm_eval w.coeff w.deg x; dsimp only [NumTerm.eval] at hc
    rw [hc, numConst_evalLen, numConst_evalLen, numConst_evalLen]
    simp only [singleStr, ↓reduceIte]; congr 1; omega
  have hM : (bmTapeWidthTerm w.coeff w.deg).eval (fun _ => 0) (singleStr x) =
      2 * (w.coeff * (x.length + 1) ^ w.deg) + x.length + 2 := by
    dsimp only [bmTapeWidthTerm, NumTerm.eval, NumTerm.evalLen]
    have hc := bmClockTerm_eval w.coeff w.deg x; dsimp only [NumTerm.eval] at hc
    rw [hc, numConst_evalLen]; simp only [singleStr, ↓reduceIte]; omega
  rw [hOS, hM, hwin, decodeVarWord_encodeVarWord _ hwlt]
  have hsp := w.spec x
  dsimp only [evalTransducer, haltWordOutput] at hsp
  by_cases hh : isHaltConfig w.prog (BinaryMachine.boundedRun w.prog (w.coeff * (x.length + 1) ^ w.deg)
      (BinaryMachine.initial x)).1 = true
  · simp only [hh, ↓reduceIte] at hsp; exact Option.some.inj hsp
  · simp [hh] at hsp

/-- **Cook–Nguyen (`2010`) Converse `P → V¹` Definability:**
Every polynomial-time clocked `BinaryMachine` Boolean language `L` (`InBM_P L`) is `V¹`-provably
defined (`ProvablyDefinesLang .v1 L`). -/
theorem bm_decider_definable_in_v1 {L : Word → Bool} (hL : InBM_P L) :
    ProvablyDefinesLang .v1 L := by
  rcases hL with ⟨w⟩
  have ⟨_, _, _, _, hTm, hTs, hOSm, hOSs⟩ := bmTerms_meta w.prog w.coeff w.deg
  have ⟨hN0, hNo1⟩ := bmDagNode_props w.prog w.coeff w.deg
  refine ⟨bmTotLenTerm w.prog w.coeff w.deg, bmOutStartTerm w.prog w.coeff w.deg,
    dagAxiomForm (bmTotLenTerm w.prog w.coeff w.deg) 1 (bmDagNode w.prog w.coeff w.deg) 1,
    hTm, fun U hU => numTerm_hasStrVar_of_maxZero _ hTs hU,
    hOSm, fun U hU => numTerm_hasStrVar_of_maxZero _ hOSs hU,
    ⟨v1_dag_from_ind (bmTotLenTerm w.prog w.coeff w.deg) 1 (bmDagNode w.prog w.coeff w.deg)
      hTs (by omega) hN0 hNo1⟩,
    fun x y hlen hsat => ?_⟩
  obtain ⟨_, hwin, hwlt⟩ := bmDag_sat_spec w.prog w.coeff w.deg x y hlen hsat
  set T := w.coeff * (x.length + 1) ^ w.deg
  set M := 2 * T + x.length + 2
  set W := (w.prog.length + 1) + 3 * M
  set final := (BinaryMachine.boundedRun w.prog T (BinaryMachine.initial x)).1
  have hOS : (bmOutStartTerm w.prog w.coeff w.deg).eval (fun _ => 0) (singleStr x) = (T + 1) * W := by
    dsimp only [bmOutStartTerm, bmRowWidthTerm, bmTapeWidthTerm, NumTerm.eval, NumTerm.evalLen]
    have hc := bmClockTerm_eval w.coeff w.deg x; dsimp only [NumTerm.eval] at hc
    rw [hc, numConst_evalLen, numConst_evalLen, numConst_evalLen]; simp only [singleStr, ↓reduceIte]
    dsimp only [T, M, W]; congr 1; omega
  rw [hOS]
  have hsp := w.spec x
  dsimp only [BinaryMachine.evaluate, BinaryMachine.haltOutput] at hsp
  have hhead : final.2.2.1 = some (L x) := by
    cases hl : BinaryMachine.lookup w.prog final.1 final.2.2.1 with
    | none => simp [final, T, hl] at hsp
    | some ins =>
        simp only [final, T, hl, Option.bind_some] at hsp
        by_cases h0 : ins.2 = 0
        · simp only [h0, ↓reduceIte] at hsp; exact hsp
        · simp [h0] at hsp
  have htw : tapeWord final.2 = L x :: readTapePrefix final.2.2.2 := by
    dsimp only [tapeWord]; rw [hhead]; rfl
  have hlu0 : OracleCircuit.lookup y ((T + 1) * W) =
      OracleCircuit.lookup ((y.drop ((T + 1) * W)).take M) 0 := by
    dsimp only [OracleCircuit.lookup]
    have hMpos : 0 < M := by omega
    rw [List.getElem?_take_of_lt hMpos, List.getElem?_drop]; rfl
  rw [hlu0, hwin, encodeVarWord_lookup _ hwlt 0, htw]
  simp [OracleCircuit.lookup]

/-- **Cook–Nguyen (`2010`) Exact `V¹ ↔ P` Characterization:**
A Boolean language `L` is decidable in polynomial time by a clocked `BinaryMachine` (`InBM_P L`)
if and only if `L` is `V¹`-provably defined (`ProvablyDefinesLang .v1 L`). -/
theorem inBM_P_iff_provablyDefinesLang_v1 (L : Word → Bool) :
    InBM_P L ↔ ProvablyDefinesLang .v1 L :=
  ⟨bm_decider_definable_in_v1, v1_provablyDefinesLang_to_inBM_P⟩

/-! ## Section 4: Unconditional Separation `V⁰ ⊊ VTC⁰`, Complexity Hierarchy, & Reverse-Math Collapses -/

/-- The unified second-order calculus `V⁰` (`V0CalcProof`) cannot prove bounded parity-prefix
comprehension (`∃Y ≤ |X₀|, isParityPrefixForm(X₀, Y)`), unconditionally by the Hastad / Ajtai
`AC⁰` parity lower bound (`parity_not_inAC0NoXor`). -/
theorem v0_cannot_prove_parity_calc :
    IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) := by
  refine ⟨fun π => ?_⟩
  obtain ⟨G, hAC0, hsat⟩ := v0Calc_sigmaB1_witnessing_in_ac0 (.len 0) isParityPrefixForm π
  obtain ⟨_, d, k, F, hF⟩ := hAC0
  let D (n : Nat) : AC02FregeWRPBarrier.AC02Formula n :=
    if h : n = 0 then .const false else F n (n - 1)
  have hPar : InAC0NoXor AC0ParityLowerBound.parityWord := by
    refine ⟨d, k, D, fun n => ?_, fun n => ?_, fun n => ?_, fun n x hx => ?_⟩
    · dsimp only [D]; split_ifs with h0; · rfl
      · exact (hF n (n - 1) (by dsimp only [NumTerm.evalLen, singleLen]; simp; omega)).1
    · dsimp only [D]; split_ifs with h0; · exact Nat.zero_le _
      · exact (hF n (n - 1) (by dsimp only [NumTerm.evalLen, singleLen]; simp; omega)).2.1
    · dsimp only [D]; split_ifs with h0; · exact Nat.pow_pos (by omega)
      · exact (hF n (n - 1) (by dsimp only [NumTerm.evalLen, singleLen]; simp; omega)).2.2.1
    · dsimp only [D]
      split_ifs with h0
      · subst h0
        have hxnil : x = [] := List.eq_nil_of_length_eq_zero hx
        subst hxnil; rfl
      · have hlt : n - 1 < (NumTerm.len 0).evalLen (fun _ => 0) (singleLen n) := by
          dsimp only [NumTerm.evalLen, singleLen]; simp; omega
        rw [(hF n (n - 1) hlt).2.2.2 x hx,
          isParityPrefixForm_bit_eq x (G x) (hsat x) (n - 1) (by omega),
          show n - 1 + 1 = x.length by omega, List.take_length]
  exact parity_not_inAC0NoXor hPar

/-- **Unconditional Separation `V⁰ ⊊ VTC⁰` (Cook–Nguyen 2010):**
Every `V⁰` theorem translates syntactically into `VTC⁰` (`v0_to_vtc0` / `v0Calc_to_theory .vtc0`),
`VTC⁰` proves bounded parity-prefix comprehension (`vtc0_proves_parity_comprehension`), and neither
`V0CalcProof` nor `V0SigmaB1Proof` can prove it. -/
theorem v0_strictly_below_vtc0 :
    (∀ L Γ Δ, Nonempty (V0SigmaB1Proof L Γ Δ) → Nonempty (VTC0Proof L Γ Δ)) ∧
    (∀ L Γ Δ, Nonempty (V0CalcProof L Γ Δ) → Nonempty (VTC0Proof L Γ Δ)) ∧
    Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
    IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
    IsEmpty (V0SigmaB1Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) :=
  ⟨fun _ _ _ => Nonempty.map v0_to_vtc0, fun _ _ _ => Nonempty.map (v0Calc_to_theory .vtc0),
    ⟨vtc0_proves_parity_comprehension⟩,
    v0_cannot_prove_parity_calc,
    ParisWilkieAC0FregeIndependence.v0_cannot_prove_parity_comprehension⟩

private theorem countOnesPrefix_mod2_eq_parityWord (x : Word) :
    decide (countOnesPrefix x x.length % 2 = 1) = AC0ParityLowerBound.parityWord x := by
  have haux : ∀ (n : Nat), n ≤ x.length →
      decide (countOnesPrefix x n % 2 = 1) = AC0ParityLowerBound.parityWord (x.take n) := by
    intro n hn
    induction n with
    | zero => simp [countOnesPrefix, AC0ParityLowerBound.parityWord]
    | succ k ih =>
        have hk : k < x.length := by omega
        have htake : x.take (k + 1) = x.take k ++ [x[k]'hk] := List.take_succ_eq_append_getElem hk
        have hpar : AC0ParityLowerBound.parityWord (x.take k ++ [x[k]'hk]) =
            xor (AC0ParityLowerBound.parityWord (x.take k)) (x[k]'hk) := by
          dsimp only [AC0ParityLowerBound.parityWord]
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hlu : OracleCircuit.lookup x k = x[k]'hk := by
          dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem hk, Option.getD_some]
        rw [htake, hpar, ← ih (Nat.le_of_succ_le hn), countOnesPrefix, hlu]
        cases x[k]'hk <;> simp only [↓reduceIte, Bool.bne_false, Bool.bne_true] <;>
          (have hmod : countOnesPrefix x k % 2 = 0 ∨ countOnesPrefix x k % 2 = 1 := by omega
           rcases hmod with hm | hm <;> simp [hm, Nat.add_mod])
  simpa [List.take_length] using haux x.length (Nat.le_refl _)

/-- Parity lies in `InUniformTC0`: witnessed in `VTC⁰` directly by `NUMONES` at width `1`. -/
theorem parity_in_uniform_tc0 : InUniformTC0 AC0ParityLowerBound.parityWord := by
  have hProv : ProvablyDefinesLang .vtc0 AC0ParityLowerBound.parityWord := by
    refine ⟨.mul (.add (.len 0) .one) .one, .len 0, numOnesForm 0 1 (.len 0) .one,
      rfl, fun U hU => by simp [NumTerm.hasStrVar, Ne.symm hU],
      rfl, fun U hU => by simp [NumTerm.hasStrVar, Ne.symm hU],
      ⟨.numOnesAx rfl 0 1 (.len 0) .one (by decide) rfl rfl⟩,
      fun x y _ hsat => ?_⟩
    have hrow := numOnesForm_row_evalNat 0 1 (.len 0) .one (fun _ => 0)
      (updateEnv (singleStr x) 1 y) hsat x.length (by
        simp [NumTerm.eval, NumTerm.evalLen, singleStr, updateEnv])
    dsimp only [BitVecForm.evalNat, rowBV, satSigmaB0, NumTerm.eval, NumTerm.evalLen] at hrow ⊢
    simp only [numConst_evalLen, singleStr, updateEnv, show (0 : Nat) ≠ 1 by decide, ↓reduceIte,
      Nat.mul_one, Nat.pow_one, Nat.add_zero, Nat.pow_zero, Nat.zero_add] at hrow ⊢
    rw [← countOnesPrefix_mod2_eq_parityWord x, ← hrow]
    cases OracleCircuit.lookup y x.length <;> rfl
  refine ⟨?_, hProv⟩
  rcases hProv with ⟨lenTerm, outTerm, φ, _, _, _, _, ⟨π⟩, hcorr⟩
  obtain ⟨G, hTC0, hsat⟩ := vtc0_sigmaB1_witnessing_in_tc0 lenTerm φ π
  have hIn := tc0Witnessable_lookup_inTC0
    (idxFn := fun n => outTerm.evalLen (fun _ => 0) (singleLen n)) hTC0
  obtain ⟨d, A, k, C, hwf, hvc, hdep, hsz, hwt, hev⟩ := hIn
  refine ⟨d, A, k, C, hwf, hvc, hdep, hsz, hwt, fun n x hx => ?_⟩
  rw [hev n x hx]
  have hlen : (G x).length = lenTerm.eval (fun _ => 0) (singleStr x) := by
    rw [hTC0.1 x]; dsimp only [NumTerm.eval]; rw [singleStr_len]
  have hout : outTerm.evalLen (fun _ => 0) (singleLen x.length) =
      outTerm.eval (fun _ => 0) (singleStr x) := by
    dsimp only [NumTerm.eval]; rw [singleStr_len]
  dsimp only; rw [hout, hcorr x (G x) hlen (hsat x)]

/-- **Uniform Circuit/Machine Complexity Hierarchy (`AC⁰ ⊊ TC⁰ ⊆ NC¹ ⊆ P`):**
Proves `InUniformAC0 ⊆ InUniformTC0 ⊆ InUniformNC1 ⊆ InBM_P` and the unconditional strict
separation `parityWord ∈ InUniformTC0 \ InUniformAC0`. -/
theorem ac0_strictly_below_tc0_sub_nc1_sub_p :
    (∀ L, InUniformAC0 L → InUniformTC0 L) ∧
    (∀ L, InUniformTC0 L → InUniformNC1 L) ∧
    (∀ L, InUniformNC1 L → InBM_P L) ∧
    (InUniformTC0 AC0ParityLowerBound.parityWord ∧ ¬ InUniformAC0 AC0ParityLowerBound.parityWord) := by
  refine ⟨fun L hL => ?_, fun L hL => ?_, fun L hL => ?_,
    parity_in_uniform_tc0, fun h => parity_not_inAC0NoXor h.1⟩
  · rcases hL.2 with ⟨lenTerm, outTerm, φ, hlm, hls, hom, hos, ⟨π⟩, hcorr⟩
    have πtc : VTC0Proof [] [] [.bExStr 1 lenTerm φ] := v0Calc_to_theory .vtc0 π
    obtain ⟨G, hTC0, hsat⟩ := vtc0_sigmaB1_witnessing_in_tc0 lenTerm φ πtc
    obtain ⟨d, A, k, C, hwf, hvc, hdep, hsz, hwt, hev⟩ :=
      tc0Witnessable_lookup_inTC0 (idxFn := fun n => outTerm.evalLen (fun _ => 0) (singleLen n)) hTC0
    refine ⟨⟨d, A, k, C, hwf, hvc, hdep, hsz, hwt, fun n x hx => ?_⟩,
      ⟨lenTerm, outTerm, φ, hlm, hls, hom, hos, ⟨πtc⟩, hcorr⟩⟩
    rw [hev n x hx]
    have hlen : (G x).length = lenTerm.eval (fun _ => 0) (singleStr x) := by
      rw [hTC0.1 x]; dsimp only [NumTerm.eval]; rw [singleStr_len]
    have hout : outTerm.evalLen (fun _ => 0) (singleLen x.length) =
        outTerm.eval (fun _ => 0) (singleStr x) := by
      dsimp only [NumTerm.eval]; rw [singleStr_len]
    dsimp only; rw [hout, hcorr x (G x) hlen (hsat x)]
  · rcases hL.2 with ⟨lenTerm, outTerm, φ, hlm, hls, hom, hos, ⟨π⟩, hcorr⟩
    have πnc : VNC1Proof [] [] [.bExStr 1 lenTerm φ] := vtc0_to_vnc1 π
    obtain ⟨G, hNC1, hsat⟩ := vnc1_sigmaB1_witnessing_in_nc1 lenTerm φ πnc
    obtain ⟨c, d, A, k, F, hwf, hdep, hsz, hev⟩ :=
      nc1Witnessable_lookup_inNC1 (idxFn := fun n => outTerm.evalLen (fun _ => 0) (singleLen n)) hNC1
    refine ⟨⟨c, d, A, k, F, hwf, hdep, hsz, fun n x hx => ?_⟩,
      ⟨lenTerm, outTerm, φ, hlm, hls, hom, hos, ⟨πnc⟩, hcorr⟩⟩
    rw [hev n x hx]
    have hlen : (G x).length = lenTerm.eval (fun _ => 0) (singleStr x) := by
      rw [hNC1.1 x]; dsimp only [NumTerm.eval]; rw [singleStr_len]
    have hout : outTerm.evalLen (fun _ => 0) (singleLen x.length) =
        outTerm.eval (fun _ => 0) (singleStr x) := by
      dsimp only [NumTerm.eval]; rw [singleStr_len]
    dsimp only; rw [hout, hcorr x (G x) hlen (hsat x)]
  · rcases hL.2 with ⟨lenTerm, outTerm, φ, hlm, hls, hom, hos, ⟨π⟩, hcorr⟩
    exact v1_provablyDefinesLang_to_inBM_P
      ⟨lenTerm, outTerm, φ, hlm, hls, hom, hos, ⟨vnc1_to_v1 π⟩, hcorr⟩

/-- **Bounded Reverse-Mathematics Collapse (`VTC⁰ =_{Σ^B_1} V¹ → P = TC⁰`):**
If `VTC⁰` proves every `V¹`-provable bounded `Σ^B_1` string-existence sentence, then every
polynomial-time clocked `BinaryMachine` language (`InBM_P L`) lies in `InUniformTC0 L` (hence
`InTC0 L`). -/
theorem vtc0_eq_v1_implies_p_eq_tc0
    (hEq : ∀ (lenTerm : NumTerm) (φ : SigmaB0Form),
      Nonempty (V1Proof [] [] [.bExStr 1 lenTerm φ]) →
      Nonempty (VTC0Proof [] [] [.bExStr 1 lenTerm φ])) :
    ∀ L : Word → Bool, InBM_P L → InUniformTC0 L ∧ InTC0 L := by
  intro L hL
  obtain ⟨lenTerm, outTerm, φ, hlm, hls, hom, hos, hπ1, hcorr⟩ := bm_decider_definable_in_v1 hL
  obtain ⟨πtc⟩ := hEq lenTerm φ hπ1
  obtain ⟨G, hTC0, hsat⟩ := vtc0_sigmaB1_witnessing_in_tc0 lenTerm φ πtc
  obtain ⟨d, A, k, C, hwf, hvc, hdep, hsz, hwt, hev⟩ :=
    tc0Witnessable_lookup_inTC0 (idxFn := fun n => outTerm.evalLen (fun _ => 0) (singleLen n)) hTC0
  have hInTC0 : InTC0 L := ⟨d, A, k, C, hwf, hvc, hdep, hsz, hwt, fun n x hx => by
    rw [hev n x hx]
    have hlen : (G x).length = lenTerm.eval (fun _ => 0) (singleStr x) := by
      rw [hTC0.1 x]; dsimp only [NumTerm.eval]; rw [singleStr_len]
    have hout : outTerm.evalLen (fun _ => 0) (singleLen x.length) =
        outTerm.eval (fun _ => 0) (singleStr x) := by
      dsimp only [NumTerm.eval]; rw [singleStr_len]
    dsimp only; rw [hout, hcorr x (G x) hlen (hsat x)]⟩
  exact ⟨⟨hInTC0, ⟨lenTerm, outTerm, φ, hlm, hls, hom, hos, ⟨πtc⟩, hcorr⟩⟩, hInTC0⟩

/-- **Bounded Reverse-Mathematics Collapse (`VNC¹ =_{Σ^B_1} V¹ → P = NC¹`):**
If `VNC¹` proves every `V¹`-provable bounded `Σ^B_1` string-existence sentence, then every
polynomial-time clocked `BinaryMachine` language (`InBM_P L`) lies in `InUniformNC1 L` (hence
`InNC1 L`). -/
theorem vnc1_eq_v1_implies_p_eq_nc1
    (hEq : ∀ (lenTerm : NumTerm) (φ : SigmaB0Form),
      Nonempty (V1Proof [] [] [.bExStr 1 lenTerm φ]) →
      Nonempty (VNC1Proof [] [] [.bExStr 1 lenTerm φ])) :
    ∀ L : Word → Bool, InBM_P L → InUniformNC1 L ∧ InNC1 L := by
  intro L hL
  obtain ⟨lenTerm, outTerm, φ, hlm, hls, hom, hos, hπ1, hcorr⟩ := bm_decider_definable_in_v1 hL
  obtain ⟨πnc⟩ := hEq lenTerm φ hπ1
  obtain ⟨G, hNC1, hsat⟩ := vnc1_sigmaB1_witnessing_in_nc1 lenTerm φ πnc
  obtain ⟨c, d, A, k, F, hwf, hdep, hsz, hev⟩ :=
    nc1Witnessable_lookup_inNC1 (idxFn := fun n => outTerm.evalLen (fun _ => 0) (singleLen n)) hNC1
  have hInNC1 : InNC1 L := ⟨c, d, A, k, F, hwf, hdep, hsz, fun n x hx => by
    rw [hev n x hx]
    have hlen : (G x).length = lenTerm.eval (fun _ => 0) (singleStr x) := by
      rw [hNC1.1 x]; dsimp only [NumTerm.eval]; rw [singleStr_len]
    have hout : outTerm.evalLen (fun _ => 0) (singleLen x.length) =
        outTerm.eval (fun _ => 0) (singleStr x) := by
      dsimp only [NumTerm.eval]; rw [singleStr_len]
    dsimp only; rw [hout, hcorr x (G x) hlen (hsat x)]⟩
  exact ⟨⟨hInNC1, ⟨lenTerm, outTerm, φ, hlm, hls, hom, hos, ⟨πnc⟩, hcorr⟩⟩, hInNC1⟩

/-- **Bounded Reverse-Mathematics Collapse (`VTC⁰ =_{Σ^B_1} VNC¹ → NC¹ = TC⁰`):**
If `VTC⁰` proves every `VNC¹`-provable bounded `Σ^B_1` string-existence sentence, then every
`VNC¹`-uniform `NC¹` language (`InUniformNC1 L`) lies in `InUniformTC0 L` (hence `InTC0 L`). -/
theorem vtc0_eq_vnc1_implies_nc1_eq_tc0
    (hEq : ∀ (lenTerm : NumTerm) (φ : SigmaB0Form),
      Nonempty (VNC1Proof [] [] [.bExStr 1 lenTerm φ]) →
      Nonempty (VTC0Proof [] [] [.bExStr 1 lenTerm φ])) :
    ∀ L : Word → Bool, InUniformNC1 L → InUniformTC0 L ∧ InTC0 L := by
  intro L hL
  obtain ⟨lenTerm, outTerm, φ, hlm, hls, hom, hos, hπnc, hcorr⟩ := hL.2
  obtain ⟨πtc⟩ := hEq lenTerm φ hπnc
  obtain ⟨G, hTC0, hsat⟩ := vtc0_sigmaB1_witnessing_in_tc0 lenTerm φ πtc
  obtain ⟨d, A, k, C, hwf, hvc, hdep, hsz, hwt, hev⟩ :=
    tc0Witnessable_lookup_inTC0 (idxFn := fun n => outTerm.evalLen (fun _ => 0) (singleLen n)) hTC0
  have hInTC0 : InTC0 L := ⟨d, A, k, C, hwf, hvc, hdep, hsz, hwt, fun n x hx => by
    rw [hev n x hx]
    have hlen : (G x).length = lenTerm.eval (fun _ => 0) (singleStr x) := by
      rw [hTC0.1 x]; dsimp only [NumTerm.eval]; rw [singleStr_len]
    have hout : outTerm.evalLen (fun _ => 0) (singleLen x.length) =
        outTerm.eval (fun _ => 0) (singleStr x) := by
      dsimp only [NumTerm.eval]; rw [singleStr_len]
    dsimp only; rw [hout, hcorr x (G x) hlen (hsat x)]⟩
  exact ⟨⟨hInTC0, ⟨lenTerm, outTerm, φ, hlm, hls, hom, hos, ⟨πtc⟩, hcorr⟩⟩, hInTC0⟩

/-- If `VTC⁰` proves every instance of the `BFV` axiom (`bfvForm spec Y`), then every `VNC¹`
sequent derivation translates into a `VTC⁰` derivation. -/
theorem vnc1_to_vtc0_of_bfv
    (hBFV : ∀ (spec : BFVSpec) (Y : Nat), spec.hasStrVar Y = false →
      Nonempty (VTC0Proof [] [] [.bExStr Y spec.lenTerm (bfvForm spec Y)]))
    {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
    (π : VNC1Proof L Γ Δ) : Nonempty (VTC0Proof L Γ Δ) := by
  induction π with
  | ofV0 p => exact ⟨.ofV0 p⟩
  | ofV0Ext p => exact ⟨.ofV0Ext p⟩
  | lenAx X t h => exact ⟨.lenAx X t h⟩
  | weakLen p _ ih => exact ih.map (.weakLen p)
  | weakL φ _ ih => exact ih.map (.weakL φ)
  | weakR δ _ ih => exact ih.map (.weakR δ)
  | contrL φ _ ih => exact ih.map (.contrL φ)
  | contrR δ _ ih => exact ih.map (.contrR δ)
  | exchL φ ψ _ ih => exact ih.map (.exchL φ ψ)
  | exchR δ₁ δ₂ _ ih => exact ih.map (.exchR δ₁ δ₂)
  | exStrR Y t φ F hlen _ ih => exact ih.map (.exStrR Y t φ F hlen)
  | exStrRename Y Z t φ h _ ih => exact ih.map (.exStrRename Y Z t φ h)
  | comp Y t ψ x hx hYt hYψ => exact ⟨.comp Y t ψ x hx hYt hYψ⟩
  | cutSigmaB0 φ _ _ ih1 ih2 =>
      rcases ih1 with ⟨p1⟩; rcases ih2 with ⟨p2⟩; exact ⟨.cutSigmaB0 φ p1 p2⟩
  | cutSigmaB1 Y Z t φ hZL hZt hZΓ hZΔ hZφ _ _ ih1 ih2 =>
      rcases ih1 with ⟨p1⟩; rcases ih2 with ⟨p2⟩
      exact ⟨.cutSigmaB1 Y Z t φ hZL hZt hZΓ hZΔ hZφ p1 p2⟩
  | numOnesAx hT => cases hT
  | @bfvAx L' Γ' Δ' _ spec Y hY =>
      rcases hBFV spec Y hY with ⟨pb⟩
      exact ⟨soLiftSingleton L' Γ' Δ' pb⟩
  | indSigmaB1 hT => cases hT

/-- **Axiomatic Collapse (`VTC⁰ ⊢ BFV → NC¹ = TC⁰`):**
If `VTC⁰` proves the balanced Boolean formula value axiom `BFV`, then `VTC⁰` proves every
`VNC¹`-provable theorem and hence every `VNC¹`-uniform `NC¹` language collapses into `TC⁰`. -/
theorem vtc0_proves_bfv_implies_nc1_eq_tc0
    (hBFV : ∀ (spec : BFVSpec) (Y : Nat), spec.hasStrVar Y = false →
      Nonempty (VTC0Proof [] [] [.bExStr Y spec.lenTerm (bfvForm spec Y)])) :
    ∀ L : Word → Bool, InUniformNC1 L → InUniformTC0 L ∧ InTC0 L :=
  vtc0_eq_vnc1_implies_nc1_eq_tc0 fun _ _ ⟨π⟩ => vnc1_to_vtc0_of_bfv hBFV π

/-- **Cook–Nguyen (`2010`, Chapters V–IX) Second-Order Bounded Reverse Mathematics Grand Synthesis:**
Bundles the entire verified hierarchy:
1. Syntactic theory chain `V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹` with standard-model soundness for all four
   theories;
2. Constructive syntactic `VTC⁰` proofs of Parity comprehension, Majority, and the Pigeonhole
   Principle (`vtc0_proves_parity_comprehension`, `vtc0_proves_majority`, `vtc0_proves_php`),
   contrasting unconditionally with `V⁰ ⊬ Parity` (`v0_strictly_below_vtc0`);
3. Exact complexity-class witnessing for all four theories (`V⁰ → AC⁰`, `VTC⁰ → TC⁰`,
   `VNC¹ → NC¹`, `V¹ ↔ BinaryMachine FP / P`);
4. The uniform complexity hierarchy `InUniformAC0 ⊊ InUniformTC0 ⊆ InUniformNC1 ⊆ InBM_P`;
5. All three bounded reverse-mathematics collapse implications (`VTC⁰ = V¹ → P = TC⁰`,
   `VNC¹ = V¹ → P = NC¹`, and `VTC⁰ = VNC¹ / VTC⁰ ⊢ BFV → NC¹ = TC⁰`). -/
theorem cook_nguyen_bounded_reverse_math_synthesis :
    -- (1) Syntactic inclusions & unconditional `V⁰ ⊊ VTC⁰`
    ((∀ L Γ Δ, Nonempty (V0SigmaB1Proof L Γ Δ) → Nonempty (VTC0Proof L Γ Δ)) ∧
     (∀ L Γ Δ, Nonempty (V0CalcProof L Γ Δ) → Nonempty (VTC0Proof L Γ Δ)) ∧
     (∀ L Γ Δ, Nonempty (VTC0Proof L Γ Δ) → Nonempty (VNC1Proof L Γ Δ)) ∧
     (∀ L Γ Δ, Nonempty (VNC1Proof L Γ Δ) → Nonempty (V1Proof L Γ Δ)) ∧
     Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
     IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
     IsEmpty (V0SigmaB1Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm])) ∧
    -- (2) Standard-model soundness for all four theories
    ((∀ L Γ Δ, V0CalcProof L Γ Δ → ∀ ρ σ, satSigmaB1Sequent ρ σ L Γ Δ) ∧
     (∀ L Γ Δ, VTC0Proof L Γ Δ → ∀ ρ σ, satSigmaB1Sequent ρ σ L Γ Δ) ∧
     (∀ L Γ Δ, VNC1Proof L Γ Δ → ∀ ρ σ, satSigmaB1Sequent ρ σ L Γ Δ) ∧
     (∀ L Γ Δ, V1Proof L Γ Δ → ∀ ρ σ, satSigmaB1Sequent ρ σ L Γ Δ)) ∧
    -- (3) Classic `VTC⁰` theorems: Parity, Majority, & Pigeonhole Principle
    (Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
     Nonempty (VTC0Proof [] [] [.bExStr 1 majLenTerm isMajorityWitnessForm]) ∧
     Nonempty (VTC0Proof [] [] [.s0 (.neg phpSigmaB0Form)])) ∧
    -- (4) Exact witnessing (`V⁰ → AC⁰`, `VTC⁰ → TC⁰`, `VNC¹ → NC¹`, `V¹ ↔ FP / P`)
    ((∀ lenTerm φ, V0CalcProof [] [] [.bExStr 1 lenTerm φ] →
        ∃ G, AC0Witnessable G (fun n => lenTerm.evalLen (fun _ => 0) (singleLen n)) ∧
          ∀ x, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) φ = true) ∧
     (∀ lenTerm φ, VTC0Proof [] [] [.bExStr 1 lenTerm φ] →
        ∃ G, TC0Witnessable G (fun n => lenTerm.evalLen (fun _ => 0) (singleLen n)) ∧
          ∀ x, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) φ = true) ∧
     (∀ lenTerm φ, VNC1Proof [] [] [.bExStr 1 lenTerm φ] →
        ∃ G, NC1Witnessable G (fun n => lenTerm.evalLen (fun _ => 0) (singleLen n)) ∧
          ∀ x, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) φ = true) ∧
     (∀ lenTerm φ, V1Proof [] [] [.bExStr 1 lenTerm φ] →
        ∃ G, InBM_FP G ∧
          (∀ x, (G x).length = lenTerm.eval (fun _ => 0) (singleStr x)) ∧
          ∀ x, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) φ = true) ∧
     (∀ L, InBM_P L ↔ ProvablyDefinesLang .v1 L)) ∧
    -- (5) Uniform hierarchy `AC⁰ ⊊ TC⁰ ⊆ NC¹ ⊆ P` & Reverse-Math Collapses
    (((∀ L, InUniformAC0 L → InUniformTC0 L) ∧
      (∀ L, InUniformTC0 L → InUniformNC1 L) ∧
      (∀ L, InUniformNC1 L → InBM_P L) ∧
      (InUniformTC0 AC0ParityLowerBound.parityWord ∧ ¬ InUniformAC0 AC0ParityLowerBound.parityWord)) ∧
     ((∀ lenTerm φ, Nonempty (V1Proof [] [] [.bExStr 1 lenTerm φ]) →
        Nonempty (VTC0Proof [] [] [.bExStr 1 lenTerm φ])) →
        ∀ L, InBM_P L → InUniformTC0 L ∧ InTC0 L) ∧
     ((∀ lenTerm φ, Nonempty (V1Proof [] [] [.bExStr 1 lenTerm φ]) →
        Nonempty (VNC1Proof [] [] [.bExStr 1 lenTerm φ])) →
        ∀ L, InBM_P L → InUniformNC1 L ∧ InNC1 L) ∧
     ((∀ spec Y, spec.hasStrVar Y = false →
        Nonempty (VTC0Proof [] [] [.bExStr Y spec.lenTerm (bfvForm spec Y)])) →
        ∀ L, InUniformNC1 L → InUniformTC0 L ∧ InTC0 L)) :=
  ⟨⟨fun _ _ _ => Nonempty.map v0_to_vtc0, fun _ _ _ => Nonempty.map (v0Calc_to_theory .vtc0),
    fun _ _ _ => Nonempty.map vtc0_to_vnc1, fun _ _ _ => Nonempty.map vnc1_to_v1,
    ⟨vtc0_proves_parity_comprehension⟩,
    v0_cannot_prove_parity_calc,
    ParisWilkieAC0FregeIndependence.v0_cannot_prove_parity_comprehension⟩,
   ⟨fun _ _ _ => v0_sound, fun _ _ _ => vtc0_sound,
    fun _ _ _ => vnc1_sound, fun _ _ _ => v1_sound⟩,
   ⟨⟨vtc0_proves_parity_comprehension⟩, ⟨vtc0_proves_majority⟩, ⟨vtc0_proves_php⟩⟩,
   ⟨v0Calc_sigmaB1_witnessing_in_ac0, vtc0_sigmaB1_witnessing_in_tc0,
    vnc1_sigmaB1_witnessing_in_nc1, v1_sigmaB1_witnessing_in_bm_fp,
    inBM_P_iff_provablyDefinesLang_v1⟩,
   ⟨ac0_strictly_below_tc0_sub_nc1_sub_p,
    vtc0_eq_v1_implies_p_eq_tc0, vnc1_eq_v1_implies_p_eq_nc1,
    vtc0_proves_bfv_implies_nc1_eq_tc0⟩⟩

end PNP.SecondOrderBoundedArith
