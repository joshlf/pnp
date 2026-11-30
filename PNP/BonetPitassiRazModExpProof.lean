/-
Copyright 2026 Josh Liebow-Feeser.
Licensed under the Apache License, Version 2.0 or the MIT License, at your option.
-/

import PNP.BonetPitassiRazCRTModExp

/-!
# Complete `ℤ / 2^W ℤ` Ring Laws, Unsigned Order, Subtraction, & `ZeroAbove` in Pure Frege

This module builds on `PNP.BonetPitassiRazCRTModExp` to complete the choice-free
(`[propext, Quot.sound]`) polynomial-size `DAGFregeProof` binary ring and unsigned order library
supporting the Bonet–Pitassi–Raz (2000) Diffie–Hellman non-interpolation barrier:

1. **Section 1 — Complete `ℤ / 2^W ℤ` Multiplication Ring Laws:**
   Proves `frege_mulVecW_sumVecsW_left`, `frege_mulVecW_singleBit_left`, `frege_mulVecW_comm`,
   `frege_mulVecW_distribR`, `frege_mulVecW_oneR`, `frege_mulVecW_oneL`,
   `frege_shiftLVec_sumVecsW`, `frege_mulVecW_shiftL`, and `frege_mulVecW_assoc`.
2. **Section 2 — Unsigned Order, Subtraction, & No-Overflow `ZeroAbove` Certificates:**
   Proves `frege_ltVecAux_iff_borrowBit`, `frege_ltVecAux_add_iff_carryBit`, `frege_subVecW_add`,
   `frege_ltVec_cong`, `frege_not_lt_not_gt_eq`, `frege_ltVec_trans`, `frege_ltVec_irrefl`,
   `frege_zeroAbove_addVecW`, `frege_zeroAbove_of_le`, `frege_zeroAboveForm_add`,
   `frege_zeroAboveForm_of_fveceq`, and `frege_zeroAbove_mulVecW`.
-/

namespace PNP.BonetPitassiRazModExpProof

open PNP.FregeTreeAndDepth
open PNP.BonetPitassiRazModExpCore
open PNP.BonetPitassiRazCRTModExp

/-! ### Section 1: Complete `ℤ / 2^W ℤ` Multiplication Ring Laws -/

/-- `M ≤ mulSz W M`, `addSz W M ≤ mulSz W M`, and `1 ≤ mulSz W M`. -/
theorem le_mulSz (W M : Nat) :
    M ≤ mulSz W M ∧ addSz W M ≤ mulSz W M ∧ 1 ≤ mulSz W M := by
  dsimp only [mulSz, addSz]
  have hp : W + 2 ≤ 2 * (W + 1) ^ 17 := by
    have h1 : W + 1 ≤ (W + 1) ^ 17 := by
      have : (W + 1) ^ 1 ≤ (W + 1) ^ 17 := Nat.pow_le_pow_right (by omega) (by omega)
      simpa [Nat.pow_one] using this
    omega
  have h2 : 16 * (W + 2) ≤ 4 * (26 * 256 ^ 2) * (W + 1) ^ 17 := by
    have ha : 16 * (W + 2) ≤ 16 * (2 * (W + 1) ^ 17) := Nat.mul_le_mul_left 16 hp
    have hb : 16 * (2 * (W + 1) ^ 17) = 32 * (W + 1) ^ 17 := by rw [← Nat.mul_assoc]
    have hc : 32 * (W + 1) ^ 17 ≤ 4 * (26 * 256 ^ 2) * (W + 1) ^ 17 :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hadd : 16 * (W + 2) * (M + 2) ≤ 4 * (26 * 256 ^ 2) * (W + 1) ^ 17 * (M + 2) :=
    Nat.mul_le_mul_right (M + 2) h2
  have hm : M ≤ 16 * (W + 2) * (M + 2) := (le_addSz W M).1
  have h1' : 1 ≤ 16 * (W + 2) * (M + 2) := (le_addSz W M).2
  exact ⟨Nat.le_trans hm hadd, hadd, Nat.le_trans h1' hadd⟩

/-- Bit-size bound for `mulVecW A B` expressed with `mulSz`. -/
theorem maxSz_mulVecW_simple {W M : Nat} {A B : BVec W}
    (hA : A.maxSz M) (hB : B.maxSz M) : (mulVecW A B).maxSz (mulSz W M) :=
  maxSz_mulVecW hA hB

/-- Monotonicity of `mulStep W M` in `M`. -/
theorem mulStep_mono {W M₁ M₂ : Nat} (h : M₁ ≤ M₂) : mulStep W M₁ ≤ mulStep W M₂ := by
  dsimp only [mulStep]
  have hm2 : addSz W (addSz W (2 * M₁ + 2)) ≤ addSz W (addSz W (2 * M₂ + 2)) :=
    addSz_mono (addSz_mono (by omega))
  have hb := sumBound_mono (W := W) (Nat.le_refl W) hm2
  have hmc : sumMoveCost W W (addSz W (addSz W (2 * M₁ + 2))) ≤
      sumMoveCost W W (addSz W (addSz W (2 * M₂ + 2))) := by
    dsimp only [sumMoveCost]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (sumStep_mono (Nat.le_refl W) hm2)
      (vecStep_mono (addSz_mono hb)))
  exact Nat.mul_le_mul_left _ (Nat.add_le_add hmc (vecStep_mono (addSz_mono (addSz_mono hb))))

/-- `vecStep W M ≤ mulStep W M` and `sumMoveCost W W M ≤ mulStep W M`. -/
theorem vecStep_le_mulStep (W M : Nat) :
    vecStep W M ≤ mulStep W M ∧ sumMoveCost W W M ≤ mulStep W M := by
  let M2 := addSz W (addSz W (2 * M + 2))
  have hM_M2 : M ≤ M2 := Nat.le_trans (by omega) (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1)
  have hM2_B2 : M2 ≤ addSz W (addSz W (sumBound W W M2)) :=
    Nat.le_trans (le_sumBound W W M2) (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1)
  have hv : vecStep W M ≤ vecStep W (addSz W (addSz W (sumBound W W M2))) :=
    vecStep_mono (Nat.le_trans hM_M2 hM2_B2)
  have hmc : sumMoveCost W W M ≤ sumMoveCost W W M2 := by
    dsimp only [sumMoveCost]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (sumStep_mono (Nat.le_refl W) hM_M2)
      (vecStep_mono (addSz_mono (sumBound_mono (Nat.le_refl W) hM_M2))))
  have hpos : 1 ≤ 100 * (W + 16) ^ 5 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  dsimp only [mulStep]
  exact ⟨Nat.le_trans (Nat.le_trans hv (Nat.le_add_left _ _)) (Nat.le_mul_of_pos_left _ hpos),
         Nat.le_trans (Nat.le_trans hmc (Nat.le_add_right _ _)) (Nat.le_mul_of_pos_left _ hpos)⟩

/-- Uniform-unit `mulVecW` congruence combinator tracking integer multiples of `V`. -/
theorem frege_mulVecW_cong_u {W M V c₁ c₂ : Nat} {Γ : BForm} {A A' B B' : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hA' : A'.maxSz M)
    (hB : B.maxSz M) (hB' : B'.maxSz M) (hM : 1 ≤ M) (hV : mulStep W M ≤ V)
    (hAA : FVecEq Γ A A' (c₁ * V)) (hBB : FVecEq Γ B B' (c₂ * V)) :
    FVecEq Γ (mulVecW A B) (mulVecW A' B') (((W + 4) * (W + 12) ^ 2 * (c₁ + c₂) + 1) * V) := by
  refine fveceq_mono (frege_mulVecW_cong hΓ hA hA' hB hB' hM hAA hBB) ?_
  rw [Nat.add_mul _ 1 V, Nat.one_mul, ← Nat.add_mul c₁ c₂ V, ← Nat.mul_assoc]
  exact Nat.add_le_add_left hV _

/-- Uniform polynomial cost ceiling for all `mulVecW` ring laws (`comm`, `distribR`, `one`, `shiftL`, `assoc`). -/
def ringStep (W M : Nat) : Nat :=
  let M1 := mulSz W (addSz W M)
  let B := sumBound W W (mulSz W (addSz W (sumBound W W M1)))
  1000 * (W + 16) ^ 8 * (mulStep W B + sumMoveCost W W B + vecStep W (addSz W (addSz W B)))

/-- Monotonicity of `ringStep W M` in `M`. -/
theorem ringStep_mono {W M₁ M₂ : Nat} (h : M₁ ≤ M₂) : ringStep W M₁ ≤ ringStep W M₂ := by
  dsimp only [ringStep]
  have hm1 : mulSz W (addSz W M₁) ≤ mulSz W (addSz W M₂) := mulSz_mono (addSz_mono h)
  have hb1 : sumBound W W (mulSz W (addSz W M₁)) ≤ sumBound W W (mulSz W (addSz W M₂)) :=
    sumBound_mono (Nat.le_refl W) hm1
  have hb : sumBound W W (mulSz W (addSz W (sumBound W W (mulSz W (addSz W M₁))))) ≤
      sumBound W W (mulSz W (addSz W (sumBound W W (mulSz W (addSz W M₂))))) :=
    sumBound_mono (Nat.le_refl W) (mulSz_mono (addSz_mono hb1))
  have hmc : sumMoveCost W W (sumBound W W (mulSz W (addSz W (sumBound W W (mulSz W (addSz W M₁)))))) ≤
      sumMoveCost W W (sumBound W W (mulSz W (addSz W (sumBound W W (mulSz W (addSz W M₂)))))) := by
    dsimp only [sumMoveCost]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (sumStep_mono (Nat.le_refl W) hb)
      (vecStep_mono (addSz_mono (sumBound_mono (Nat.le_refl W) hb))))
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add (mulStep_mono hb) hmc)
    (vecStep_mono (addSz_mono (addSz_mono hb))))

/-- Helper: `List.reverseAux` length identity (core-only, choice-free). -/
private theorem list_len_reverseAux {α : Type} :
    ∀ (l acc : List α), (l.reverseAux acc).length = l.length + acc.length
  | [], acc => by simp [List.reverseAux]
  | a :: l, acc => by
      dsimp only [List.reverseAux, List.length_cons]
      rw [list_len_reverseAux l (a :: acc), List.length_cons]
      omega

/-- Helper arithmetic bound for base case of `frege_mulVecW_sumVecsW_left`. -/
private theorem mulSumLeft_nil_arith (W : Nat) :
    ((W + 12) * (1 + (((W + 4) * (W + 12) ^ 2 * (1 + 1) + 1) + 1 + 1)) + 1) + 1 + 1 ≤
    1 * (4 * (W + 16) ^ 4) := by
  have hp3 : (W + 16) ^ 3 = (W + 16) * (W + 16) ^ 2 := by
    rw [show (3 : Nat) = 2 + 1 from rfl, Nat.pow_succ, Nat.mul_comm]
  have hp4 : (W + 16) ^ 4 = (W + 16) * (W + 16) ^ 3 := by
    rw [show (4 : Nat) = 3 + 1 from rfl, Nat.pow_succ, Nat.mul_comm]
  have h1 : (W + 4) * (W + 12) ^ 2 * 2 + 4 ≤ 3 * (W + 16) ^ 3 := by
    have ha : (W + 4) * (W + 12) ^ 2 ≤ (W + 16) * (W + 16) ^ 2 :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
    have hb : 4 ≤ (W + 16) ^ 3 :=
      Nat.le_trans (by decide : 4 ≤ 2 ^ 3) (Nat.pow_le_pow_left (by omega) 3)
    rw [hp3]; omega
  have h2 : (W + 12) * ((W + 4) * (W + 12) ^ 2 * 2 + 4) ≤ 3 * (W + 16) ^ 4 := by
    calc (W + 12) * ((W + 4) * (W + 12) ^ 2 * 2 + 4)
        ≤ (W + 16) * (3 * (W + 16) ^ 3) := Nat.mul_le_mul (by omega) h1
      _ = 3 * ((W + 16) * (W + 16) ^ 3) := Nat.mul_left_comm ..
      _ = 3 * (W + 16) ^ 4 := by rw [hp4]
  have h3 : 3 ≤ (W + 16) ^ 4 :=
    Nat.le_trans (by decide : 3 ≤ 2 ^ 4) (Nat.pow_le_pow_left (by omega) 4)
  have h4 : (W + 12) * (1 + (((W + 4) * (W + 12) ^ 2 * (1 + 1) + 1) + 1 + 1)) =
      (W + 12) * ((W + 4) * (W + 12) ^ 2 * 2 + 4) := by congr 1; omega
  rw [h4, Nat.one_mul]; omega

/-- Helper arithmetic bound for one step of `frege_mulVecW_sumVecsW_left`. -/
private theorem mulSumLeft_step_arith (W n : Nat) :
    ((W + 12) * (1 + (((W + 4) * (W + 12) ^ 2 * (1 + 1) + 1) + 1 + 1)) + 1) +
      (1 + 1) + 1 +
      ((W + 12) * ((1 + (1 + 1) + 1) + 1) + 1) + 1 +
      (n + 1) * (4 * (W + 16) ^ 4) + 1 ≤
    (n + 1 + 1) * (4 * (W + 16) ^ 4) := by
  have hp3 : (W + 16) ^ 3 = (W + 16) * (W + 16) ^ 2 := by
    rw [show (3 : Nat) = 2 + 1 from rfl, Nat.pow_succ, Nat.mul_comm]
  have hp4 : (W + 16) ^ 4 = (W + 16) * (W + 16) ^ 3 := by
    rw [show (4 : Nat) = 3 + 1 from rfl, Nat.pow_succ, Nat.mul_comm]
  have h1 : (W + 4) * (W + 12) ^ 2 * 2 + 4 ≤ 3 * (W + 16) ^ 3 := by
    have ha : (W + 4) * (W + 12) ^ 2 ≤ (W + 16) * (W + 16) ^ 2 :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
    have hb : 4 ≤ (W + 16) ^ 3 :=
      Nat.le_trans (by decide : 4 ≤ 2 ^ 3) (Nat.pow_le_pow_left (by omega) 3)
    rw [hp3]; omega
  have h2 : (W + 12) * ((W + 4) * (W + 12) ^ 2 * 2 + 4) ≤ 3 * (W + 16) ^ 4 := by
    calc (W + 12) * ((W + 4) * (W + 12) ^ 2 * 2 + 4)
        ≤ (W + 16) * (3 * (W + 16) ^ 3) := Nat.mul_le_mul (by omega) h1
      _ = 3 * ((W + 16) * (W + 16) ^ 3) := Nat.mul_left_comm ..
      _ = 3 * (W + 16) ^ 4 := by rw [hp4]
  have h3 : 5 * (W + 12) + 8 ≤ (W + 16) ^ 4 := by
    have ha : 5 * (W + 16) ≤ (W + 16) * (W + 16) := Nat.mul_le_mul_right _ (by omega)
    have hb : (W + 16) ^ 2 ≤ (W + 16) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.pow_two] at hb; omega
  have htot : (n + 1 + 1) * (4 * (W + 16) ^ 4) =
      (n + 1) * (4 * (W + 16) ^ 4) + 4 * (W + 16) ^ 4 := by
    rw [Nat.add_mul (n + 1) 1, Nat.one_mul]
  rw [htot]
  have h4 : (W + 12) * (1 + (((W + 4) * (W + 12) ^ 2 * (1 + 1) + 1) + 1 + 1)) =
      (W + 12) * ((W + 4) * (W + 12) ^ 2 * 2 + 4) := by congr 1; omega
  have h5 : (W + 12) * ((1 + (1 + 1) + 1) + 1) = 5 * (W + 12) := by rw [Nat.mul_comm]
  rw [h4, h5]; omega

/-- Helper arithmetic bound for the final step of `frege_mulVecW_sumVecsW_left`. -/
private theorem mulSumLeft_final_arith (W L : Nat) :
    (1 + 1) + ((W + 12) * ((1 + 1) + 1) + 1) + 1 +
      (L + 1) * (4 * (W + 16) ^ 4) + 1 +
      ((L + 2) * (8 * W + 129) + 1) + 1 ≤
    (2 * L + 6) * (4 * (W + 16) ^ 4) := by
  have hp2 : (W + 16) ^ 2 = (W + 16) * (W + 16) := Nat.pow_two _
  have hge2 : 8 * W + 129 ≤ (W + 16) ^ 2 := by
    rw [hp2]
    have ha : 9 * (W + 16) ≤ (W + 16) * (W + 16) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hge4 : (W + 16) ^ 2 ≤ (W + 16) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : (L + 2) * (8 * W + 129) ≤ (L + 2) * (4 * (W + 16) ^ 4) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : (W + 12) * ((1 + 1) + 1) + 8 ≤ 3 * (4 * (W + 16) ^ 4) := by
    have : W + 16 ≤ (W + 16) ^ 4 := by
      have := Nat.pow_le_pow_right (n := W + 16) (by omega) (show 1 ≤ 4 by omega)
      simpa [Nat.pow_one] using this
    omega
  have htot : (2 * L + 6) * (4 * (W + 16) ^ 4) =
      (L + 2) * (4 * (W + 16) ^ 4) + (L + 1) * (4 * (W + 16) ^ 4) + 3 * (4 * (W + 16) ^ 4) := by
    rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
  rw [htot]; omega

/-- Left distributivity of `mulVecW` over `sumVecsW`:
`Γ ⊢ mulVecW (sumVecsW xs) B = sumVecsW (xs.map (fun X => mulVecW X B))`
in polynomial Frege size strictly linear in `xs.length`. -/
theorem frege_mulVecW_sumVecsW_left {W M : Nat} {Γ : BForm} (hM : 1 ≤ M) (hΓ : Γ.bSize ≤ M)
    (xs : List (BVec W)) (B : BVec W) (hxs : ∀ X ∈ xs, X.maxSz M) (hB : B.maxSz M) :
    FVecEq Γ (mulVecW (sumVecsW xs) B) (sumVecsW (xs.map (fun X => mulVecW X B)))
      ((2 * xs.length + 6) * (4 * (W + 16) ^ 4) *
        (mulStep W (addSz W (sumBound W xs.length M)) +
          sumStep W xs.length (mulSz W M) +
          vecStep W (addSz W (addSz W (sumBound W xs.length (mulSz W (addSz W (sumBound W xs.length M)))))))) := by
  let L := xs.length
  let Bs := addSz W (sumBound W L M)
  let M' := mulSz W M
  let K := sumBound W L (mulSz W Bs)
  let V := mulStep W Bs + sumStep W L M' + vecStep W (addSz W (addSz W K))
  have hM_Bs0 : M ≤ sumBound W L M := le_sumBound W L M
  have hBs0_Bs : sumBound W L M ≤ Bs := (le_addSz W _).1
  have hM_Bs : M ≤ Bs := Nat.le_trans hM_Bs0 hBs0_Bs
  have hM_M' : M ≤ M' := (le_mulSz W M).1
  have hM'_ge1 : 1 ≤ M' := (le_mulSz W M).2.2
  have hBs_mBs : Bs ≤ mulSz W Bs := (le_mulSz W Bs).1
  have hM'_mBs : M' ≤ mulSz W Bs := mulSz_mono hM_Bs
  have hmBs_K : mulSz W Bs ≤ K := le_sumBound W L (mulSz W Bs)
  have hBs_K : Bs ≤ K := Nat.le_trans hBs_mBs hmBs_K
  have hM'_K : M' ≤ K := Nat.le_trans hM'_mBs hmBs_K
  have hM_K : M ≤ K := Nat.le_trans hM_Bs hBs_K
  have hK1 : K ≤ addSz W K := (le_addSz W K).1
  have hK2 : addSz W K ≤ addSz W (addSz W K) := (le_addSz W _).1
  have hK_K2 : K ≤ addSz W (addSz W K) := Nat.le_trans hK1 hK2
  have hBs_K2 : Bs ≤ addSz W (addSz W K) := Nat.le_trans hBs_K hK_K2
  have hΓBs : Γ.bSize ≤ Bs := Nat.le_trans hΓ hM_Bs
  have hΓM' : Γ.bSize ≤ M' := Nat.le_trans hΓ hM_M'
  have hΓK : Γ.bSize ≤ K := Nat.le_trans hΓ hM_K
  have hΓK1 : Γ.bSize ≤ addSz W K := Nat.le_trans hΓK hK1
  have hΓK2 : Γ.bSize ≤ addSz W (addSz W K) := Nat.le_trans hΓK1 hK2
  have hV_K2 : vecStep W (addSz W (addSz W K)) ≤ V := Nat.le_add_left _ _
  have hV_K1 : vecStep W (addSz W K) ≤ V := Nat.le_trans (vecStep_mono hK2) hV_K2
  have hV_K : vecStep W K ≤ V := Nat.le_trans (vecStep_mono hK_K2) hV_K2
  have hV_Bs : vecStep W Bs ≤ V := Nat.le_trans (vecStep_mono hBs_K2) hV_K2
  have hV_M : vecStep W M ≤ V := Nat.le_trans (vecStep_mono (Nat.le_trans hM_Bs hBs_K2)) hV_K2
  have hMS_V : mulStep W Bs ≤ V := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hSS_M'_V : sumStep W L M' ≤ V := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have hSS_M_V : sumStep W L M ≤ V := Nat.le_trans (sumStep_mono (Nat.le_refl L) hM_M') hSS_M'_V
  have hB_Bs : B.maxSz Bs := maxSz_mono hB hM_Bs
  have hBs_ge1 : 1 ≤ Bs := Nat.le_trans hM hM_Bs
  have hK_ge1 : 1 ≤ K := Nat.le_trans hM hM_K
  have hZBs : (zeroVec W).maxSz Bs := maxSz_mono (maxSz_zeroVec W) hBs_ge1
  have hZ_K : (zeroVec W).maxSz K := maxSz_mono hZBs hBs_K
  have aux : ∀ (s r : List (BVec W)),
      r.length + s.length ≤ L → (∀ X ∈ r, X.maxSz M') → (∀ X ∈ s, X.maxSz M) →
      FVecEq Γ (addVecW (sumVecsW r) (mulVecW (sumVecsW s) B))
        (sumVecsW ((s.map (fun X => mulVecW X B)).reverseAux r))
        ((s.length + 1) * (4 * (W + 16) ^ 4) * V) := by
    intro s
    induction s with
    | nil =>
        intro r hrl hr _
        dsimp only [List.map, List.reverseAux, List.length_nil]
        have hSr : (sumVecsW r).maxSz K :=
          maxSz_mono (maxSz_sumVecsW_le_sumBound hM'_ge1 (by omega) hr)
            (sumBound_mono (Nat.le_refl L) hM'_mBs)
        have hSn : (sumVecsW []).maxSz Bs :=
          maxSz_mono (maxSz_sumVecsW_le_sumBound hM (by simp) (fun _ h => by cases h)) hBs0_Bs
        have hnil : FVecEq Γ (sumVecsW []) (zeroVec W) (1 * V) := by
          rw [Nat.one_mul]; exact fveceq_mono (frege_sumVecsW_nil hM hΓ) hV_M
        have hm1 := frege_mulVecW_cong_u hΓBs hSn hZBs hB_Bs hB_Bs hBs_ge1 hMS_V
          hnil (fveceq_refl_u B hΓBs hB_Bs hV_Bs)
        have hm2 : FVecEq Γ (mulVecW (zeroVec W) B) (zeroVec W) (1 * V) := by
          rw [Nat.one_mul]; exact fveceq_mono (frege_mulVecW_zeroL hΓBs hB_Bs hBs_ge1) hMS_V
        have hm := fveceq_trans_u (M := K) hΓK1
          (maxSz_mono (maxSz_mulVecW_simple hSn hB_Bs) (Nat.le_trans hmBs_K hK1))
          (maxSz_mono (maxSz_mulVecW_simple hZBs hB_Bs) (Nat.le_trans hmBs_K hK1))
          (maxSz_mono hZ_K hK1) hV_K hm1 hm2
        have h1 := frege_addVecW_cong_u hΓK hSr hSr
          (maxSz_mono (maxSz_mulVecW_simple hSn hB_Bs) hmBs_K) hZ_K hV_K
          (fveceq_refl_u _ hΓK hSr hV_K) hm
        have h2 : FVecEq Γ (addVecW (sumVecsW r) (zeroVec W)) (sumVecsW r) (1 * V) := by
          rw [Nat.one_mul]; exact fveceq_mono (frege_addVecW_zeroR_step hΓK hSr hK_ge1) hV_K
        have h3 := fveceq_trans_u (M := K) hΓK1
          (maxSz_addVecW_simple hSr (maxSz_mono (maxSz_mulVecW_simple hSn hB_Bs) hmBs_K))
          (maxSz_addVecW_simple hSr hZ_K) (maxSz_mono hSr hK1) hV_K h1 h2
        exact fveceq_mono h3 (Nat.mul_le_mul_right V (mulSumLeft_nil_arith W))
    | cons A s' ih =>
        intro r hrl hr hs
        dsimp only [List.map, List.reverseAux, List.length_cons] at hrl ⊢
        have hA : A.maxSz M := hs A (List.mem_cons_self ..)
        have hs' : ∀ X ∈ s', X.maxSz M := fun X hX => hs X (List.mem_cons_of_mem A hX)
        have hAB : (mulVecW A B).maxSz M' := maxSz_mulVecW_simple hA hB
        have hABr : ∀ X ∈ mulVecW A B :: r, X.maxSz M' := fun X hX =>
          (List.mem_cons.mp hX).elim (fun h => h ▸ hAB) (hr X)
        have hABs : A.maxSz (sumBound W L M) := maxSz_mono hA hM_Bs0
        have hSs0 : (sumVecsW (A :: s')).maxSz (sumBound W L M) :=
          maxSz_sumVecsW_le_sumBound hM (by dsimp only [List.length_cons]; omega) hs
        have hSs'0 : (sumVecsW s').maxSz (sumBound W L M) :=
          maxSz_sumVecsW_le_sumBound hM (by omega) hs'
        have hSs : (sumVecsW (A :: s')).maxSz Bs := maxSz_mono hSs0 hBs0_Bs
        have hASs' : (addVecW A (sumVecsW s')).maxSz Bs := maxSz_addVecW_simple hABs hSs'0
        have hSr : (sumVecsW r).maxSz K :=
          maxSz_mono (maxSz_sumVecsW_le_sumBound hM'_ge1 (by omega) hr)
            (sumBound_mono (Nat.le_refl L) hM'_mBs)
        have hSABr : (sumVecsW (mulVecW A B :: r)).maxSz K :=
          maxSz_mono (maxSz_sumVecsW_le_sumBound hM'_ge1 (by dsimp only [List.length_cons]; omega) hABr)
            (sumBound_mono (Nat.le_refl L) hM'_mBs)
        have hAB_K : (mulVecW A B).maxSz K := maxSz_mono hAB hM'_K
        have hMSs : (mulVecW (sumVecsW (A :: s')) B).maxSz K :=
          maxSz_mono (maxSz_mulVecW_simple hSs hB_Bs) hmBs_K
        have hMASs' : (mulVecW (addVecW A (sumVecsW s')) B).maxSz K :=
          maxSz_mono (maxSz_mulVecW_simple hASs' hB_Bs) hmBs_K
        have hMSs' : (mulVecW (sumVecsW s') B).maxSz K :=
          maxSz_mono (maxSz_mulVecW_simple (maxSz_mono hSs'0 hBs0_Bs) hB_Bs) hmBs_K
        have hSfin : (sumVecsW ((s'.map (fun X => mulVecW X B)).reverseAux (mulVecW A B :: r))).maxSz K := by
          refine maxSz_mono (maxSz_sumVecsW_le_sumBound hM'_ge1 ?_ ?_) (sumBound_mono (Nat.le_refl L) hM'_mBs)
          · rw [list_len_reverseAux, List.length_map, List.length_cons]; omega
          · intro X hX
            refine (List.mem_reverseAux.mp hX).elim ?_ (hABr X)
            intro hm; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hm
            exact maxSz_mulVecW_simple (hs' Y hY) hB
        -- s1: `sumVecsW (A :: s') = addVecW A (sumVecsW s')`
        have s1 : FVecEq Γ (sumVecsW (A :: s')) (addVecW A (sumVecsW s')) (1 * V) := by
          rw [Nat.one_mul]
          exact fveceq_mono (frege_sumVecsW_cons hM hΓ A s' hA hs')
            (Nat.le_trans (sumStep_mono (by omega) (Nat.le_refl M)) hSS_M_V)
        -- s2: `mulVecW (sumVecsW (A :: s')) B = mulVecW (addVecW A (sumVecsW s')) B`
        have s2 := frege_mulVecW_cong_u hΓBs hSs hASs' hB_Bs hB_Bs hBs_ge1 hMS_V
          s1 (fveceq_refl_u B hΓBs hB_Bs hV_Bs)
        -- s3: `mulVecW (addVecW A (sumVecsW s')) B = addVecW (mulVecW A B) (mulVecW (sumVecsW s') B)`
        have s3 : FVecEq Γ (mulVecW (addVecW A (sumVecsW s')) B)
            (addVecW (mulVecW A B) (mulVecW (sumVecsW s') B)) (1 * V) := by
          rw [Nat.one_mul]
          exact fveceq_mono (frege_mulVecW_distribL hΓBs (maxSz_mono hABs hBs0_Bs)
            (maxSz_mono hSs'0 hBs0_Bs) hB_Bs hBs_ge1) hMS_V
        have s23 := fveceq_trans_u (M := K) hΓK1 (maxSz_mono hMSs hK1) (maxSz_mono hMASs' hK1)
          (maxSz_addVecW_simple hAB_K hMSs') hV_K s2 s3
        -- step1: `Sr + (S(A::s') * B) = Sr + (A*B + S(s') * B)`
        have step1 := frege_addVecW_cong_u (M := addSz W K) hΓK1
          (maxSz_mono hSr hK1) (maxSz_mono hSr hK1)
          (maxSz_mono hMSs hK1) (maxSz_addVecW_simple hAB_K hMSs') hV_K1
          (fveceq_refl_u _ hΓK1 (maxSz_mono hSr hK1) hV_K1) s23
        -- step2: reassociate to `(Sr + A*B) + S(s')*B`
        have step2 := fveceq_symm_u (M := addSz W K) hΓK2
          (maxSz_addVecW_simple (maxSz_addVecW_simple hSr hAB_K) (maxSz_mono hMSs' hK1))
          (maxSz_addVecW_simple (maxSz_mono hSr hK1) (maxSz_addVecW_simple hAB_K hMSs')) hV_K1
          (frege_addVecW_assoc_u hΓK hSr hAB_K hMSs' hV_K)
        -- step3: `Sr + A*B = A*B + Sr = S(A*B :: r)`
        have sc1 := frege_addVecW_comm_u hΓK hSr hAB_K hV_K
        have sc2 := fveceq_symm_u (M := K) hΓK1 (maxSz_mono hSABr hK1)
          (maxSz_addVecW_simple hAB_K hSr) hV_K (by
            rw [Nat.one_mul]
            exact fveceq_mono (frege_sumVecsW_cons hM'_ge1 hΓM' (mulVecW A B) r hAB hr)
              (Nat.le_trans (sumStep_mono (by omega) (Nat.le_refl M')) hSS_M'_V))
        have sc := fveceq_trans_u (M := K) hΓK1 (maxSz_addVecW_simple hSr hAB_K)
          (maxSz_addVecW_simple hAB_K hSr) (maxSz_mono hSABr hK1) hV_K sc1 sc2
        have step3 := frege_addVecW_cong_u (M := addSz W K) hΓK1
          (maxSz_addVecW_simple hSr hAB_K) (maxSz_mono hSABr hK1)
          (maxSz_mono hMSs' hK1) (maxSz_mono hMSs' hK1) hV_K1
          sc (fveceq_refl_u _ hΓK1 (maxSz_mono hMSs' hK1) hV_K1)
        have hih := ih (mulVecW A B :: r) (by dsimp only [List.length_cons]; omega) hABr hs'
        have t1 := fveceq_trans_u (M := addSz W K) hΓK2
          (maxSz_addVecW_simple (maxSz_mono hSr hK1) (maxSz_mono hMSs hK1))
          (maxSz_addVecW_simple (maxSz_mono hSr hK1) (maxSz_addVecW_simple hAB_K hMSs'))
          (maxSz_addVecW_simple (maxSz_addVecW_simple hSr hAB_K) (maxSz_mono hMSs' hK1)) hV_K1 step1 step2
        have t2 := fveceq_trans_u (M := addSz W K) hΓK2
          (maxSz_addVecW_simple (maxSz_mono hSr hK1) (maxSz_mono hMSs hK1))
          (maxSz_addVecW_simple (maxSz_addVecW_simple hSr hAB_K) (maxSz_mono hMSs' hK1))
          (maxSz_addVecW_simple (maxSz_mono hSABr hK1) (maxSz_mono hMSs' hK1)) hV_K1 t1 step3
        have t3 := fveceq_trans_u (M := addSz W K) hΓK2
          (maxSz_addVecW_simple (maxSz_mono hSr hK1) (maxSz_mono hMSs hK1))
          (maxSz_addVecW_simple (maxSz_mono hSABr hK1) (maxSz_mono hMSs' hK1))
          (maxSz_mono hSfin hK_K2) hV_K1 t2 hih
        exact fveceq_mono t3 (Nat.mul_le_mul_right V (mulSumLeft_step_arith W s'.length))
  have hmain := aux xs [] (by dsimp only [L, List.length_nil]; omega) (fun _ h => by cases h) hxs
  have hrev_eq : (xs.map (fun X => mulVecW X B)).reverseAux [] =
      (xs.map (fun X => mulVecW X B)).reverse := rfl
  rw [hrev_eq] at hmain
  have hMapM' : ∀ X ∈ xs.map (fun X => mulVecW X B), X.maxSz M' := by
    intro X hX; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX; exact maxSz_mulVecW_simple (hxs Y hY) hB
  have hSxs : (sumVecsW xs).maxSz Bs :=
    maxSz_mono (maxSz_sumVecsW_le_sumBound hM (by omega) hxs) hBs0_Bs
  have hMSxs : (mulVecW (sumVecsW xs) B).maxSz K := maxSz_mono (maxSz_mulVecW_simple hSxs hB_Bs) hmBs_K
  have hSn : (sumVecsW []).maxSz K :=
    maxSz_mono (maxSz_sumVecsW_le_sumBound hM (by simp) (fun _ h => by cases h))
      (Nat.le_trans hBs0_Bs hBs_K)
  have hSmap : (sumVecsW (xs.map (fun X => mulVecW X B))).maxSz K :=
    maxSz_mono (maxSz_sumVecsW_le_sumBound hM'_ge1 (by rw [List.length_map]; omega) hMapM')
      (sumBound_mono (Nat.le_refl L) hM'_mBs)
  have hSmapR : (sumVecsW (xs.map (fun X => mulVecW X B)).reverse).maxSz K :=
    maxSz_mono (maxSz_sumVecsW_le_sumBound hM'_ge1 (by rw [List.length_reverse, List.length_map]; omega)
      (fun X hX => hMapM' X (List.mem_reverse.mp hX))) (sumBound_mono (Nat.le_refl L) hM'_mBs)
  have hzl := fveceq_symm_u (M := K) hΓK1 (maxSz_addVecW_simple hZ_K hMSxs) (maxSz_mono hMSxs hK1) hV_K
    (by rw [Nat.one_mul]; exact fveceq_mono (frege_addVecW_zeroL hΓK hMSxs hK_ge1) hV_K)
  have hnil_sym := fveceq_symm_u (M := K) hΓK1 (maxSz_mono hSn hK1) (maxSz_mono hZ_K hK1) hV_K
    (by rw [Nat.one_mul]; exact fveceq_mono (frege_sumVecsW_nil hM hΓ) hV_M)
  have hc1 := frege_addVecW_cong_u hΓK hZ_K hSn hMSxs hMSxs hV_K hnil_sym (fveceq_refl_u _ hΓK hMSxs hV_K)
  have hrev := frege_sumVecsW_rev hM'_ge1 hΓM' (xs.map (fun X => mulVecW X B)) hMapM'
  rw [List.length_map] at hrev
  have hrev_u : FVecEq Γ (sumVecsW (xs.map (fun X => mulVecW X B)))
      (sumVecsW (xs.map (fun X => mulVecW X B)).reverse) ((L + 2) * (8 * W + 129) * V) := by
    refine fveceq_mono hrev ?_
    dsimp only [sumMoveCost]
    have hBm_K : sumBound W L M' ≤ K := sumBound_mono (Nat.le_refl L) hM'_mBs
    have hv1 : vecStep W (addSz W (sumBound W L M')) ≤ V :=
      Nat.le_trans (vecStep_mono (addSz_mono hBm_K)) hV_K1
    have h1 : sumStep W L M' + vecStep W (addSz W (sumBound W L M')) ≤ V := by
      dsimp only [V]
      have hvb : vecStep W (addSz W (sumBound W L M')) ≤ vecStep W (addSz W (addSz W K)) :=
        vecStep_mono (Nat.le_trans (addSz_mono hBm_K) hK2)
      omega
    have h2 : (8 * W + 128) * (sumStep W L M' + vecStep W (addSz W (sumBound W L M'))) +
        vecStep W (addSz W (sumBound W L M')) ≤ (8 * W + 129) * V := by
      have ha := Nat.mul_le_mul_left (8 * W + 128) h1
      have hb : (8 * W + 128) * V + V = (8 * W + 129) * V := by
        conv => lhs; rhs; rw [← Nat.one_mul V]
        rw [← Nat.add_mul]
      omega
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h2
  have hrev_sym := fveceq_symm_u (M := K) hΓK1 (maxSz_mono hSmap hK1) (maxSz_mono hSmapR hK1) hV_K hrev_u
  have t1 := fveceq_trans_u (M := K) hΓK1 (maxSz_mono hMSxs hK1) (maxSz_addVecW_simple hZ_K hMSxs)
    (maxSz_addVecW_simple hSn hMSxs) hV_K hzl hc1
  have t2 := fveceq_trans_u (M := K) hΓK1 (maxSz_mono hMSxs hK1) (maxSz_addVecW_simple hSn hMSxs)
    (maxSz_mono hSmapR hK1) hV_K t1 hmain
  have t3 := fveceq_trans_u (M := K) hΓK1 (maxSz_mono hMSxs hK1) (maxSz_mono hSmapR hK1)
    (maxSz_mono hSmap hK1) hV_K t2 hrev_sym
  exact fveceq_mono t3 (Nat.mul_le_mul_right V (mulSumLeft_final_arith W L))

/-- Helper: `sumVecsW (L₁ ++ L₂) = sumVecsW L₁` when every element of `L₂` equals `zeroVec W`. -/
private theorem frege_sumVecsW_drop_zeroR {W M S : Nat} {Γ : BForm} (hM : 1 ≤ M) (hΓ : Γ.bSize ≤ M)
    (L₁ L₂ : List (BVec W)) (hL₁ : ∀ X ∈ L₁, X.maxSz M) (hL₂ : ∀ X ∈ L₂, X.maxSz M)
    (hz : ∀ X ∈ L₂, FVecEq Γ X (zeroVec W) S) :
    FVecEq Γ (sumVecsW (L₁ ++ L₂)) (sumVecsW L₁)
      ((W + 12) * ((L₂.length + 1) * ((W + 12) * S + sumMoveCost W L₂.length M)) +
        (2 * W + 36) * (L₁.length + 4) *
          (sumMoveCost W (L₁.length + L₂.length) M +
            vecStep W (addSz W (sumBound W (L₁.length + L₂.length) M)))) := by
  let L := L₁.length + L₂.length
  let B := sumBound W L M
  let V := sumMoveCost W L M + vecStep W (addSz W B)
  have hM_B : M ≤ B := le_sumBound W L M
  have hB1 : B ≤ addSz W B := (le_addSz W B).1
  have hΓB : Γ.bSize ≤ B := Nat.le_trans hΓ hM_B
  have hΓB1 : Γ.bSize ≤ addSz W B := Nat.le_trans hΓB hB1
  have hV_B1 : vecStep W (addSz W B) ≤ V := Nat.le_add_left _ _
  have hV_B : vecStep W B ≤ V := Nat.le_trans (vecStep_mono hB1) hV_B1
  have hSL12 : (sumVecsW (L₁ ++ L₂)).maxSz B :=
    maxSz_sumVecsW_le_sumBound hM (by rw [List.length_append]; omega)
      (fun X hX => (List.mem_append.mp hX).elim (hL₁ X) (hL₂ X))
  have hSL1 : (sumVecsW L₁).maxSz B := maxSz_sumVecsW_le_sumBound hM (by omega) hL₁
  have hSL2 : (sumVecsW L₂).maxSz B := maxSz_sumVecsW_le_sumBound hM (by omega) hL₂
  have hB_ge1 : 1 ≤ B := Nat.le_trans hM hM_B
  have hZ : (zeroVec W).maxSz B := maxSz_mono (maxSz_zeroVec W) hB_ge1
  have happ := frege_sumVecsW_append hM hΓ L₁ L₂ hL₁ hL₂
  have hzero := frege_sumVecsW_zero hM hΓ L₂ hL₂ hz
  have hcong := frege_addVecW_cong_step hΓB hSL1 hSL1 hSL2 hZ (fveceq_refl Γ _ hΓB hSL1) hzero
  have hzr := frege_addVecW_zeroR_step hΓB hSL1 hB_ge1
  have t1 := fveceq_trans_add (M := B) hΓB1 (maxSz_mono hSL12 hB1)
    (maxSz_addVecW_simple hSL1 hSL2) (maxSz_addVecW_simple hSL1 hZ) happ hcong
  have t2 := fveceq_trans_add (M := B) hΓB1 (maxSz_mono hSL12 hB1)
    (maxSz_addVecW_simple hSL1 hZ) (maxSz_mono hSL1 hB1) t1 hzr
  refine fveceq_mono t2 ?_
  have hrB : ruleCost B ≤ V := Nat.le_trans (ruleCost_le_vecStep W B).1 hV_B
  have harith : ∀ (z0 rb vb v : Nat), rb ≤ v → vb ≤ v →
      (2 * W + 32) * (L₁.length + 3) * v + ((W + 12) * (rb + z0) + vb) + vb + vb + vb ≤
      (W + 12) * z0 + (2 * W + 36) * (L₁.length + 4) * v := by
    intro z0 rb vb v hrb hvb
    rw [Nat.mul_add (W + 12) rb z0]
    have ha : (W + 12) * rb ≤ (W + 12) * v := Nat.mul_le_mul_left _ hrb
    have hb : (2 * W + 32) * (L₁.length + 3) + (W + 12) + 4 ≤ (2 * W + 36) * (L₁.length + 4) := by
      have hc : (2 * W + 36) * (L₁.length + 4) =
          (2 * W + 36) * (L₁.length + 3) + (2 * W + 36) := by
        rw [show L₁.length + 4 = (L₁.length + 3) + 1 by omega, Nat.mul_add, Nat.mul_one]
      have hd : (2 * W + 32) * (L₁.length + 3) ≤ (2 * W + 36) * (L₁.length + 3) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have he : (2 * W + 32) * (L₁.length + 3) * v + (W + 12) * v + 4 * v =
        ((2 * W + 32) * (L₁.length + 3) + (W + 12) + 4) * v := by
      rw [← Nat.add_mul, ← Nat.add_mul]
    have hf := Nat.mul_le_mul_right v hb
    omega
  exact harith ((L₂.length + 1) * ((W + 12) * S + sumMoveCost W L₂.length M))
    (ruleCost B) (vecStep W B) V hrB hV_B

/-- Helper: `sumVecsW (L₁ ++ L₂) = sumVecsW L₂` when every element of `L₁` equals `zeroVec W`. -/
private theorem frege_sumVecsW_drop_zeroL {W M S : Nat} {Γ : BForm} (hM : 1 ≤ M) (hΓ : Γ.bSize ≤ M)
    (L₁ L₂ : List (BVec W)) (hL₁ : ∀ X ∈ L₁, X.maxSz M) (hL₂ : ∀ X ∈ L₂, X.maxSz M)
    (hz : ∀ X ∈ L₁, FVecEq Γ X (zeroVec W) S) :
    FVecEq Γ (sumVecsW (L₁ ++ L₂)) (sumVecsW L₂)
      ((W + 12) * ((L₁.length + 1) * ((W + 12) * S + sumMoveCost W L₁.length M)) +
        (2 * W + 36) * (L₁.length + 4) *
          (sumMoveCost W (L₁.length + L₂.length) M +
            vecStep W (addSz W (sumBound W (L₁.length + L₂.length) M)))) := by
  let L := L₁.length + L₂.length
  let B := sumBound W L M
  let V := sumMoveCost W L M + vecStep W (addSz W B)
  have hM_B : M ≤ B := le_sumBound W L M
  have hB1 : B ≤ addSz W B := (le_addSz W B).1
  have hΓB : Γ.bSize ≤ B := Nat.le_trans hΓ hM_B
  have hΓB1 : Γ.bSize ≤ addSz W B := Nat.le_trans hΓB hB1
  have hV_B1 : vecStep W (addSz W B) ≤ V := Nat.le_add_left _ _
  have hV_B : vecStep W B ≤ V := Nat.le_trans (vecStep_mono hB1) hV_B1
  have hSL12 : (sumVecsW (L₁ ++ L₂)).maxSz B :=
    maxSz_sumVecsW_le_sumBound hM (by rw [List.length_append]; omega)
      (fun X hX => (List.mem_append.mp hX).elim (hL₁ X) (hL₂ X))
  have hSL1 : (sumVecsW L₁).maxSz B := maxSz_sumVecsW_le_sumBound hM (by omega) hL₁
  have hSL2 : (sumVecsW L₂).maxSz B := maxSz_sumVecsW_le_sumBound hM (by omega) hL₂
  have hB_ge1 : 1 ≤ B := Nat.le_trans hM hM_B
  have hZ : (zeroVec W).maxSz B := maxSz_mono (maxSz_zeroVec W) hB_ge1
  have happ := frege_sumVecsW_append hM hΓ L₁ L₂ hL₁ hL₂
  have hzero := frege_sumVecsW_zero hM hΓ L₁ hL₁ hz
  have hcong := frege_addVecW_cong_step hΓB hSL1 hZ hSL2 hSL2 hzero (fveceq_refl Γ _ hΓB hSL2)
  have hzl := frege_addVecW_zeroL hΓB hSL2 hB_ge1
  have t1 := fveceq_trans_add (M := B) hΓB1 (maxSz_mono hSL12 hB1)
    (maxSz_addVecW_simple hSL1 hSL2) (maxSz_addVecW_simple hZ hSL2) happ hcong
  have t2 := fveceq_trans_add (M := B) hΓB1 (maxSz_mono hSL12 hB1)
    (maxSz_addVecW_simple hZ hSL2) (maxSz_mono hSL2 hB1) t1 hzl
  refine fveceq_mono t2 ?_
  have hrB : ruleCost B ≤ V := Nat.le_trans (ruleCost_le_vecStep W B).1 hV_B
  have harith : ∀ (z0 rb vb v : Nat), rb ≤ v → vb ≤ v →
      (2 * W + 32) * (L₁.length + 3) * v + ((W + 12) * (z0 + rb) + vb) + vb + vb + vb ≤
      (W + 12) * z0 + (2 * W + 36) * (L₁.length + 4) * v := by
    intro z0 rb vb v hrb hvb
    rw [Nat.mul_add (W + 12) z0 rb]
    have ha : (W + 12) * rb ≤ (W + 12) * v := Nat.mul_le_mul_left _ hrb
    have hb : (2 * W + 32) * (L₁.length + 3) + (W + 12) + 4 ≤ (2 * W + 36) * (L₁.length + 4) := by
      have hc : (2 * W + 36) * (L₁.length + 4) =
          (2 * W + 36) * (L₁.length + 3) + (2 * W + 36) := by
        rw [show L₁.length + 4 = (L₁.length + 3) + 1 by omega, Nat.mul_add, Nat.mul_one]
      have hd : (2 * W + 32) * (L₁.length + 3) ≤ (2 * W + 36) * (L₁.length + 3) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have he : (2 * W + 32) * (L₁.length + 3) * v + (W + 12) * v + 4 * v =
        ((2 * W + 32) * (L₁.length + 3) + (W + 12) + 4) * v := by
      rw [← Nat.add_mul, ← Nat.add_mul]
    have hf := Nat.mul_le_mul_right v hb
    omega
  exact harith ((L₁.length + 1) * ((W + 12) * S + sumMoveCost W L₁.length M))
    (ruleCost B) (vecStep W B) V hrB hV_B

/-- Helper: `mulVecW (singleBitVec W k (A k)) B = mulRowW B A k` in polynomial Frege size. -/
theorem frege_mulVecW_singleBit_left {W M : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hM : 1 ≤ M) (k : Fin W) :
    FVecEq Γ (mulVecW (singleBitVec W k (A k)) B) (mulRowW B A k) (2 * mulStep W (addSz W M)) := by
  let S := singleBitVec W k (A k)
  let M1 := 2 * M + 2
  have hM_M1 : M ≤ M1 := by dsimp only [M1]; omega
  have hS : S.maxSz M := maxSz_singleBitVec k (hA k) hM
  have hR : (mulRowW B A k).maxSz M1 := maxSz_mono (maxSz_mulRowW hB hA k) (by dsimp only [M1]; omega)
  let L := mulRowsW S B
  let L₁ := L.take (W - k.val)
  let L₂ := L.drop (W - k.val)
  let R := singleBitList (mulRowW B A k)
  let R₁ := R.take k.val
  let R₂ := R.drop k.val
  have hLlen : L.length = W := by simp [L, mulRowsW]
  have hRlen : R.length = W := by simp [R, singleBitList]
  have hL_eq : L₁ ++ L₂ = L := List.take_append_drop (W - k.val) L
  have hR_eq : R₁ ++ R₂ = R := List.take_append_drop k.val R
  have hLM1 : ∀ X ∈ L, X.maxSz M1 := by
    intro X hX; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hX
    exact maxSz_mono (maxSz_mulRowW hS hB j) (by dsimp only [M1]; omega)
  have hRM1 : ∀ X ∈ R, X.maxSz M1 := by
    intro X hX; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hX
    exact maxSz_singleBitVec j (hR j) (by omega)
  have hL1M : ∀ X ∈ L₁, X.maxSz M1 := fun X hX => hLM1 X (List.mem_of_mem_take hX)
  have hL2M : ∀ X ∈ L₂, X.maxSz M1 := fun X hX => hLM1 X (List.mem_of_mem_drop hX)
  have hR1M : ∀ X ∈ R₁, X.maxSz M1 := fun X hX => hRM1 X (List.mem_of_mem_take hX)
  have hR2M : ∀ X ∈ R₂, X.maxSz M1 := fun X hX => hRM1 X (List.mem_of_mem_drop hX)
  -- Helper tautology: `.and .bot b ↔ .bot`
  have handBot : ∀ (b : BForm), b.bSize ≤ M → FDerives Γ (BForm.iff (.and .bot b) .bot) (ruleCost M) := by
    intro b hb
    let σ : Nat → BForm := fun | 0 => b | _ => .bot
    let T : BForm := BForm.iff (.and .bot (.var 0)) .bot
    have ht : FProves (BForm.iff (.and .bot b) .bot) (10 ^ 10 * (M + 1)) :=
      fproves_of_small_taut 1 M σ T (by decide) (by decide)
        (fun i hi => by match i with | 0 => exact hb | _ + 1 => omega)
        (varsLt_of_bool T (by decide))
        (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> rfl)
    refine (fderives_weaken Γ ht).mono ?_
    dsimp only [ruleCost, BForm.iff, BForm.bSize]; omega
  -- Every entry of `L₂` equals `zeroVec W`.
  have hL2Z : ∀ X ∈ L₂, FVecEq Γ X (zeroVec W) (ruleCost M) := by
    intro X hX
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hX
    have hidx' : W - k.val + idx < W := by
      dsimp only [L₂] at hidx; rw [List.length_drop, hLlen] at hidx; omega
    have hget : L₂[idx]'hidx = mulRowW S B ⟨W - k.val + idx, hidx'⟩ := by
      simp only [L₂, L, mulRowsW, List.getElem_drop, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    rw [hget]
    intro i; dsimp only [mulRowW, zeroVec]
    if hij : W - k.val + idx ≤ i.val then
      simp only [hij, ↓reduceDIte]
      have hne : ¬(i.val - (W - k.val + idx) = k.val) := by omega
      dsimp only [S, singleBitVec]; simp only [hne, ↓reduceIte]
      exact handBot (B ⟨W - k.val + idx, hidx'⟩) (hB _)
    else
      simp only [hij, ↓reduceDIte]
      exact (fderives_iff_refl Γ .bot).mono (by dsimp only [ruleCost, BForm.bSize]; omega)
  -- Every entry of `R₁` equals `zeroVec W`.
  have hR1Z : ∀ X ∈ R₁, FVecEq Γ X (zeroVec W) (ruleCost M) := by
    intro X hX
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hX
    have hidx' : idx < k.val := by
      dsimp only [R₁] at hidx; rw [List.length_take, hRlen] at hidx; omega
    have hget : R₁[idx]'hidx = singleBitVec W ⟨idx, by omega⟩ ((mulRowW B A k) ⟨idx, by omega⟩) := by
      simp only [R₁, R, singleBitList, List.getElem_take, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    rw [hget]
    intro i; dsimp only [singleBitVec, mulRowW, zeroVec]
    have hnk : ¬(k.val ≤ idx) := by omega
    simp only [hnk, ↓reduceDIte]
    split <;> exact (fderives_iff_refl Γ .bot).mono (by dsimp only [ruleCost, BForm.bSize]; omega)
  -- Pointwise equality between `L₁` and `R₂` (both of length `W - k.val`).
  have hlen12 : L₁.length = R₂.length := by
    dsimp only [L₁, R₂]; rw [List.length_take, List.length_drop, hLlen, hRlen]; omega
  have hL1R2 : ∀ (j : Nat) (h1 : j < L₁.length) (h2 : j < R₂.length),
      FVecEq Γ L₁[j] R₂[j] (ruleCost M) := by
    intro j h1 h2
    have hjW : j < W - k.val := by dsimp only [L₁] at h1; rw [List.length_take, hLlen] at h1; omega
    have hjkW : k.val + j < W := by omega
    have hgetL : L₁[j]'h1 = mulRowW S B ⟨j, by omega⟩ := by
      simp only [L₁, L, mulRowsW, List.getElem_take, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    have hgetR : R₂[j]'h2 = singleBitVec W ⟨k.val + j, hjkW⟩ ((mulRowW B A k) ⟨k.val + j, hjkW⟩) := by
      simp only [R₂, R, singleBitList, List.getElem_drop, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    rw [hgetL, hgetR]
    intro i; dsimp only [mulRowW, singleBitVec]
    have hkj : k.val ≤ k.val + j := by omega
    simp only [hkj, ↓reduceDIte]
    if hikj : i.val = k.val + j then
      have hji : j ≤ i.val := by omega
      have hsub2 : k.val + j - k.val = j := by omega
      simp only [hji, ↓reduceDIte]
      dsimp only [S, singleBitVec]
      simp only [hikj, Nat.add_sub_cancel, ↓reduceIte]
      have hfin : (⟨k.val + j - k.val, by omega⟩ : Fin W) = ⟨j, by omega⟩ := Fin.ext hsub2
      rw [hfin]
      let σ : Nat → BForm := fun | 0 => A k | 1 => B ⟨j, by omega⟩ | _ => .bot
      let T : BForm := BForm.iff (.and (.var 0) (.var 1)) (.and (.var 1) (.var 0))
      have ht : FProves (BForm.iff (.and (A k) (B ⟨j, by omega⟩)) (.and (B ⟨j, by omega⟩) (A k)))
          (10 ^ 10 * (M + 1)) :=
        fproves_of_small_taut 2 M σ T (by decide) (by decide)
          (fun idx hidx => by match idx with | 0 => exact hA k | 1 => exact hB _ | _ + 2 => omega)
          (varsLt_of_bool T (by decide))
          (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> rfl)
      refine (fderives_weaken Γ ht).mono ?_
      have := hA k; have := hB ⟨j, by omega⟩; dsimp only [ruleCost, BForm.iff, BForm.bSize]; omega
    else
      simp only [hikj, ↓reduceIte]
      if hji : j ≤ i.val then
        simp only [hji, ↓reduceDIte]
        have hne : ¬(i.val - j = k.val) := by omega
        dsimp only [S, singleBitVec]; simp only [hne, ↓reduceIte]
        exact handBot (B ⟨j, by omega⟩) (hB _)
      else
        simp only [hji, ↓reduceDIte]
        exact (fderives_iff_refl Γ .bot).mono (by dsimp only [ruleCost, BForm.bSize]; omega)
  have hM1_ge1 : 1 ≤ M1 := Nat.le_trans hM hM_M1
  have h1 := frege_sumVecsW_drop_zeroR (M := M1) hM1_ge1 (Nat.le_trans hΓ hM_M1) L₁ L₂ hL1M hL2M hL2Z
  rw [hL_eq] at h1
  have h2 := frege_sumVecsW_cong (M := M1) hM1_ge1 (Nat.le_trans hΓ hM_M1) L₁ R₂ hlen12 hL1M hR2M hL1R2
  have h3_raw := frege_sumVecsW_drop_zeroL (M := M1) hM1_ge1 (Nat.le_trans hΓ hM_M1) R₁ R₂ hR1M hR2M hR1Z
  rw [hR_eq] at h3_raw
  have h4_raw := frege_vec_decomp (M := M1) (Nat.le_trans hΓ hM_M1) hR hM1_ge1
  -- Chain `mulVecW S B = sumVecsW L = sumVecsW L₁ = sumVecsW R₂ = sumVecsW R = mulRowW B A k`.
  let M2 := addSz W (2 * addSz W M + 2)
  let M3 := addSz W M2
  let B3 := sumBound W W M3
  have hM1_M3 : M1 ≤ M3 := by
    have ha : M1 ≤ 2 * addSz W M + 2 := by have := (le_addSz W M).1; dsimp only [M1]; omega
    exact Nat.le_trans ha (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1)
  have hB1_B3 : sumBound W W M1 ≤ B3 := sumBound_mono (Nat.le_refl W) hM1_M3
  have hSL : (sumVecsW L).maxSz B3 :=
    maxSz_mono (maxSz_sumVecsW_le_sumBound hM1_ge1 (by omega) hLM1) hB1_B3
  have hSL1 : (sumVecsW L₁).maxSz B3 :=
    maxSz_mono (maxSz_sumVecsW_le_sumBound hM1_ge1
      (by dsimp only [L₁]; rw [List.length_take, hLlen]; omega) hL1M) hB1_B3
  have hSR2 : (sumVecsW R₂).maxSz B3 :=
    maxSz_mono (maxSz_sumVecsW_le_sumBound hM1_ge1
      (by dsimp only [R₂]; rw [List.length_drop, hRlen]; omega) hR2M) hB1_B3
  have hSR : (sumVecsW R).maxSz B3 :=
    maxSz_mono (maxSz_sumVecsW_le_sumBound hM1_ge1 (by omega) hRM1) hB1_B3
  have hR_B3 : (mulRowW B A k).maxSz B3 := maxSz_mono hR (Nat.le_trans hM1_M3 (le_sumBound W W M3))
  have hΓB3 : Γ.bSize ≤ B3 := Nat.le_trans hΓ (Nat.le_trans hM_M1 (Nat.le_trans hM1_M3 (le_sumBound W W M3)))
  have h3 := fveceq_symm hΓB3 hSR hSR2 h3_raw
  have h4 := fveceq_symm hΓB3 hR_B3 hSR h4_raw
  have t1 := fveceq_trans hΓB3 hSL hSL1 hSR2 h1 h2
  have t2 := fveceq_trans hΓB3 hSL hSR2 hSR t1 h3
  have t3 := fveceq_trans hΓB3 hSL hSR hR_B3 t2 h4
  change FVecEq Γ (sumVecsW L) (mulRowW B A k) _
  refine fveceq_mono t3 ?_
  -- Bound every piece by `mulStep W (addSz W M)`.
  let V := sumMoveCost W W M3 + vecStep W (addSz W (addSz W B3))
  have hL1len : L₁.length ≤ W := by dsimp only [L₁]; rw [List.length_take, hLlen]; omega
  have hL2len : L₂.length ≤ W := by dsimp only [L₂]; rw [List.length_drop, hLlen]; omega
  have hR1len : R₁.length ≤ W := by dsimp only [R₁]; rw [List.length_take, hRlen]; omega
  have hL12len : L₁.length + L₂.length ≤ W := by
    rw [← List.length_append, hL_eq, hLlen]; exact Nat.le_refl W
  have hR12len : R₁.length + R₂.length ≤ W := by
    rw [← List.length_append, hR_eq, hRlen]; exact Nat.le_refl W
  have hmc_mono : ∀ (l : Nat), l ≤ W → sumMoveCost W l M1 ≤ sumMoveCost W W M3 := by
    intro l hl; dsimp only [sumMoveCost]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (sumStep_mono hl hM1_M3)
      (vecStep_mono (addSz_mono (sumBound_mono hl hM1_M3))))
  have hv_mono : ∀ (l : Nat), l ≤ W →
      vecStep W (addSz W (sumBound W l M1)) ≤ vecStep W (addSz W (addSz W B3)) := fun l hl =>
    vecStep_mono (Nat.le_trans (addSz_mono (sumBound_mono hl hM1_M3)) (le_addSz W _).1)
  have hrM_le : ruleCost M ≤ V :=
    Nat.le_trans (ruleCost_le_vecStep W M).1
      (Nat.le_trans (vecStep_mono (Nat.le_trans (Nat.le_trans hM_M1 (Nat.le_trans hM1_M3 (le_sumBound W W M3)))
        (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1))) (Nat.le_add_left _ _))
  have hrB3_le : ruleCost B3 ≤ V :=
    Nat.le_trans (ruleCost_le_vecStep W B3).1
      (Nat.le_trans (vecStep_mono (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1)) (Nat.le_add_left _ _))
  have hmcL2 : sumMoveCost W L₂.length M1 ≤ V := Nat.le_trans (hmc_mono _ hL2len) (Nat.le_add_right _ _)
  have hmcL1 : sumMoveCost W L₁.length M1 ≤ V := Nat.le_trans (hmc_mono _ hL1len) (Nat.le_add_right _ _)
  have hmcR1 : sumMoveCost W R₁.length M1 ≤ V := Nat.le_trans (hmc_mono _ hR1len) (Nat.le_add_right _ _)
  have hL12V : sumMoveCost W (L₁.length + L₂.length) M1 +
      vecStep W (addSz W (sumBound W (L₁.length + L₂.length) M1)) ≤ V :=
    Nat.add_le_add (hmc_mono _ hL12len) (hv_mono _ hL12len)
  have hR12V : sumMoveCost W (R₁.length + R₂.length) M1 +
      vecStep W (addSz W (sumBound W (R₁.length + R₂.length) M1)) ≤ V :=
    Nat.add_le_add (hmc_mono _ hR12len) (hv_mono _ hR12len)
  have hmM1_le : mulStep W M1 ≤ 100 * (W + 16) ^ 5 * V := by
    exact mulStep_mono (W := W) (show M1 ≤ addSz W M by
      dsimp only [M1, addSz]
      have : 32 * (M + 2) ≤ 16 * (W + 2) * (M + 2) := Nat.mul_le_mul_right _ (by omega)
      omega)
  have hbound : ∀ (l1 l2 r1 rm rb3 ml2 ml1 mr1 vl12 vr12 mm1 v : Nat),
      l1 ≤ W → l2 ≤ W → r1 ≤ W →
      rm ≤ v → rb3 ≤ v → ml2 ≤ v → ml1 ≤ v → mr1 ≤ v → vl12 ≤ v → vr12 ≤ v →
      mm1 ≤ 100 * (W + 16) ^ 5 * v →
      ((W + 12) * ((l2 + 1) * ((W + 12) * rm + ml2)) +
        (2 * W + 36) * (l1 + 4) * vl12) +
      ((l1 + 4) * ((W + 12) ^ 2 * rm + (10 * W + 144) * ml1)) + rb3 +
      (((W + 12) * ((r1 + 1) * ((W + 12) * rm + mr1)) +
        (2 * W + 36) * (r1 + 4) * vr12) + rb3) + rb3 +
      (mm1 + rb3) + rb3 ≤ 2 * (100 * (W + 16) ^ 5 * v) := by
    intro l1 l2 r1 rm rb3 ml2 ml1 mr1 vl12 vr12 mm1 v hl1 hl2 hr1 hrm hrb3 hml2 hml1 hmr1 hvl12 hvr12 hmm1
    have hp2 : (W + 16) ^ 2 = (W + 16) * (W + 16) := Nat.pow_two _
    have hp3 : (W + 16) ^ 3 = (W + 16) * (W + 16) ^ 2 := by
      rw [show (3 : Nat) = 2 + 1 from rfl, Nat.pow_succ, Nat.mul_comm]
    have hp35 : (W + 16) ^ 3 ≤ (W + 16) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have hp25 : (W + 16) ^ 2 ≤ (W + 16) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have ha : (W + 12) * ((l2 + 1) * ((W + 12) * rm + ml2)) ≤ (W + 16) ^ 3 * v := by
      have s1 : (W + 12) * rm + ml2 ≤ (W + 13) * v := by
        have := Nat.mul_le_mul_left (W + 12) hrm
        have h' : (W + 12) * v + v = (W + 13) * v := by
          conv => lhs; rhs; rw [← Nat.one_mul v]
          rw [← Nat.add_mul]
        omega
      calc (W + 12) * ((l2 + 1) * ((W + 12) * rm + ml2))
          ≤ (W + 16) * ((W + 16) * ((W + 16) * v)) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega)
              (Nat.le_trans s1 (Nat.mul_le_mul_right v (by omega))))
        _ = (W + 16) ^ 3 * v := by rw [hp3, hp2, Nat.mul_assoc, Nat.mul_assoc]
    have hb : (W + 12) * ((r1 + 1) * ((W + 12) * rm + mr1)) ≤ (W + 16) ^ 3 * v := by
      have s1 : (W + 12) * rm + mr1 ≤ (W + 13) * v := by
        have := Nat.mul_le_mul_left (W + 12) hrm
        have h' : (W + 12) * v + v = (W + 13) * v := by
          conv => lhs; rhs; rw [← Nat.one_mul v]
          rw [← Nat.add_mul]
        omega
      calc (W + 12) * ((r1 + 1) * ((W + 12) * rm + mr1))
          ≤ (W + 16) * ((W + 16) * ((W + 16) * v)) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega)
              (Nat.le_trans s1 (Nat.mul_le_mul_right v (by omega))))
        _ = (W + 16) ^ 3 * v := by rw [hp3, hp2, Nat.mul_assoc, Nat.mul_assoc]
    have hc : (2 * W + 36) * (l1 + 4) * vl12 ≤ 3 * (W + 16) ^ 2 * v := by
      have s1 : (2 * W + 36) * (l1 + 4) ≤ 3 * (W + 16) ^ 2 := by
        rw [hp2, ← Nat.mul_assoc]
        exact Nat.mul_le_mul (by omega) (by omega)
      exact Nat.mul_le_mul s1 hvl12
    have hd : (2 * W + 36) * (r1 + 4) * vr12 ≤ 3 * (W + 16) ^ 2 * v := by
      have s1 : (2 * W + 36) * (r1 + 4) ≤ 3 * (W + 16) ^ 2 := by
        rw [hp2, ← Nat.mul_assoc]
        exact Nat.mul_le_mul (by omega) (by omega)
      exact Nat.mul_le_mul s1 hvr12
    have he : (l1 + 4) * ((W + 12) ^ 2 * rm + (10 * W + 144) * ml1) ≤
        11 * (W + 16) ^ 3 * v := by
      have s1 : (W + 12) ^ 2 * rm + (10 * W + 144) * ml1 ≤ 11 * (W + 16) ^ 2 * v := by
        have x1 : (W + 12) ^ 2 * rm ≤ (W + 16) ^ 2 * v :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) hrm
        have x2 : (10 * W + 144) * ml1 ≤ 10 * (W + 16) ^ 2 * v := by
          have y1 : 10 * W + 144 ≤ 10 * (W + 16) ^ 2 := by
            rw [hp2]; have : W + 16 ≤ (W + 16) * (W + 16) := Nat.le_mul_of_pos_right _ (by omega); omega
          exact Nat.mul_le_mul y1 hml1
        have x3 : (W + 16) ^ 2 * v + 10 * (W + 16) ^ 2 * v = 11 * (W + 16) ^ 2 * v := by
          conv => lhs; lhs; rw [← Nat.one_mul ((W + 16) ^ 2)]
          rw [← Nat.add_mul, ← Nat.add_mul]
        omega
      calc (l1 + 4) * ((W + 12) ^ 2 * rm + (10 * W + 144) * ml1)
          ≤ (W + 16) * (11 * (W + 16) ^ 2 * v) := Nat.mul_le_mul (by omega) s1
        _ = 11 * (W + 16) ^ 3 * v := by
            rw [hp3, ← Nat.mul_assoc, Nat.mul_left_comm (W + 16) 11, Nat.mul_assoc, Nat.mul_assoc]
    have hsum : (W + 16) ^ 3 * v + (W + 16) ^ 3 * v + 3 * (W + 16) ^ 2 * v +
        3 * (W + 16) ^ 2 * v + 11 * (W + 16) ^ 3 * v + 5 * v ≤ 100 * (W + 16) ^ 5 * v := by
      have h13 : 13 * (W + 16) ^ 3 * v ≤ 13 * (W + 16) ^ 5 * v :=
        Nat.mul_le_mul_right v (Nat.mul_le_mul_left 13 hp35)
      have h6 : 6 * (W + 16) ^ 2 * v ≤ 6 * (W + 16) ^ 5 * v :=
        Nat.mul_le_mul_right v (Nat.mul_le_mul_left 6 hp25)
      have h5 : 5 * v ≤ 5 * (W + 16) ^ 5 * v :=
        Nat.mul_le_mul_right v (Nat.le_mul_of_pos_right 5 (Nat.pow_pos (by omega)))
      have hc1 : (W + 16) ^ 3 * v + (W + 16) ^ 3 * v + 11 * (W + 16) ^ 3 * v =
          13 * (W + 16) ^ 3 * v := by
        conv => lhs; lhs; lhs; rw [← Nat.one_mul ((W + 16) ^ 3)]
        conv => lhs; lhs; rhs; rw [← Nat.one_mul ((W + 16) ^ 3)]
        rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
      have hc2 : 3 * (W + 16) ^ 2 * v + 3 * (W + 16) ^ 2 * v = 6 * (W + 16) ^ 2 * v := by
        rw [← Nat.add_mul, ← Nat.add_mul]
      have hc3 : 13 * (W + 16) ^ 5 * v + 6 * (W + 16) ^ 5 * v + 5 * (W + 16) ^ 5 * v =
          24 * (W + 16) ^ 5 * v := by
        rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
      have hc4 : 24 * (W + 16) ^ 5 * v ≤ 100 * (W + 16) ^ 5 * v :=
        Nat.mul_le_mul_right v (Nat.mul_le_mul_right _ (by omega))
      omega
    omega
  dsimp only [mulStep]
  exact hbound L₁.length L₂.length R₁.length (ruleCost M) (ruleCost B3) (sumMoveCost W L₂.length M1)
    (sumMoveCost W L₁.length M1) (sumMoveCost W R₁.length M1)
    (sumMoveCost W (L₁.length + L₂.length) M1 + vecStep W (addSz W (sumBound W (L₁.length + L₂.length) M1)))
    (sumMoveCost W (R₁.length + R₂.length) M1 + vecStep W (addSz W (sumBound W (R₁.length + R₂.length) M1)))
    (mulStep W M1) V hL1len hL2len hR1len hrM_le hrB3_le hmcL2 hmcL1 hmcR1 hL12V hR12V hmM1_le

/-- Commutativity of `mulVecW` in Frege: `Γ ⊢ mulVecW A B = mulVecW B A`. -/
theorem frege_mulVecW_comm {W M : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hM : 1 ≤ M) :
    FVecEq Γ (mulVecW A B) (mulVecW B A) (ringStep W M) := by
  let M1 := mulSz W (addSz W M)
  let B0 := sumBound W W (mulSz W (addSz W (sumBound W W M1)))
  let U := mulStep W B0 + sumMoveCost W W B0 + vecStep W (addSz W (addSz W B0))
  have hM_aM : M ≤ addSz W M := (le_addSz W M).1
  have haM_M1 : addSz W M ≤ M1 := (le_mulSz W (addSz W M)).1
  have hM_M1 : M ≤ M1 := Nat.le_trans hM_aM haM_M1
  have hM1_B1 : M1 ≤ sumBound W W M1 := le_sumBound W W M1
  have hB1_aB1 : sumBound W W M1 ≤ addSz W (sumBound W W M1) := (le_addSz W _).1
  have haB1_mB1 : addSz W (sumBound W W M1) ≤ mulSz W (addSz W (sumBound W W M1)) := (le_mulSz W _).1
  have hmB1_B0 : mulSz W (addSz W (sumBound W W M1)) ≤ B0 := le_sumBound W W _
  have hB1_B0 : sumBound W W M1 ≤ B0 := Nat.le_trans hB1_aB1 (Nat.le_trans haB1_mB1 hmB1_B0)
  have hM1_B0 : M1 ≤ B0 := Nat.le_trans hM1_B1 hB1_B0
  have hM_B0 : M ≤ B0 := Nat.le_trans hM_M1 hM1_B0
  have hB01 : B0 ≤ addSz W B0 := (le_addSz W B0).1
  have hB02 : addSz W B0 ≤ addSz W (addSz W B0) := (le_addSz W _).1
  have hΓB0 : Γ.bSize ≤ B0 := Nat.le_trans hΓ hM_B0
  have hSBL_M : ∀ X ∈ singleBitList A, X.maxSz M := by
    intro X hX; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hX; exact maxSz_singleBitVec k (hA k) hM
  have hSBL_len : (singleBitList A).length = W := by simp [singleBitList]
  have hSSBL : (sumVecsW (singleBitList A)).maxSz (sumBound W W M) :=
    maxSz_sumVecsW_le_sumBound hM (by omega) hSBL_M
  have hdec := frege_vec_decomp hΓ hA hM
  have hBsM_B0 : sumBound W W M ≤ B0 :=
    Nat.le_trans (sumBound_mono (Nat.le_refl W) hM_M1) hB1_B0
  have h1 := frege_mulVecW_cong hΓB0 (maxSz_mono hA hM_B0) (maxSz_mono hSSBL hBsM_B0)
    (maxSz_mono hB hM_B0) (maxSz_mono hB hM_B0) (Nat.le_trans hM hM_B0) hdec
    (fveceq_refl Γ B hΓB0 (maxSz_mono hB hM_B0))
  have h2 := frege_mulVecW_sumVecsW_left hM hΓ (singleBitList A) B hSBL_M hB
  rw [hSBL_len] at h2
  have hMapM1 : ∀ X ∈ (singleBitList A).map (fun X => mulVecW X B), X.maxSz M1 := by
    intro X hX; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
    exact maxSz_mono (maxSz_mulVecW_simple (hSBL_M Y hY) hB) (mulSz_mono hM_aM)
  have hRowsM1 : ∀ X ∈ mulRowsW B A, X.maxSz M1 := by
    intro X hX; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hX
    exact maxSz_mono (maxSz_mulRowW hB hA k) (by
      have ha : 2 * M + 1 ≤ addSz W M := by
        dsimp only [addSz]
        have : 32 * (M + 2) ≤ 16 * (W + 2) * (M + 2) := Nat.mul_le_mul_right _ (by omega); omega
      exact Nat.le_trans ha haM_M1)
  have hlen3 : ((singleBitList A).map (fun X => mulVecW X B)).length = (mulRowsW B A).length := by
    simp [singleBitList, mulRowsW]
  have h3 := frege_sumVecsW_cong (M := M1) (Nat.le_trans hM hM_M1) (Nat.le_trans hΓ hM_M1)
    ((singleBitList A).map (fun X => mulVecW X B)) (mulRowsW B A) hlen3 hMapM1 hRowsM1
    (fun j h1' h2' => by
      have hjW : j < W := by simp [singleBitList] at h1'; exact h1'
      have hg1 : ((singleBitList A).map (fun X => mulVecW X B))[j]'h1' =
          mulVecW (singleBitVec W ⟨j, hjW⟩ (A ⟨j, hjW⟩)) B := by
        simp only [singleBitList, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      have hg2 : (mulRowsW B A)[j]'h2' = mulRowW B A ⟨j, hjW⟩ := by
        simp only [mulRowsW, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      rw [hg1, hg2]
      exact frege_mulVecW_singleBit_left hΓ hA hB hM ⟨j, hjW⟩)
  have hlenMap : ((singleBitList A).map (fun X => mulVecW X B)).length = W := by simp [singleBitList]
  rw [hlenMap] at h3
  have hMAB : (mulVecW A B).maxSz B0 :=
    maxSz_mono (maxSz_mulVecW_simple hA hB) (Nat.le_trans (mulSz_mono hM_aM) hM1_B0)
  have hMS : (mulVecW (sumVecsW (singleBitList A)) B).maxSz B0 :=
    maxSz_mono (maxSz_mulVecW_simple hSSBL (maxSz_mono hB (le_sumBound W W M)))
      (Nat.le_trans (mulSz_mono (Nat.le_trans (sumBound_mono (Nat.le_refl W) hM_M1) hB1_aB1)) hmB1_B0)
  have hSmap : (sumVecsW ((singleBitList A).map (fun X => mulVecW X B))).maxSz B0 :=
    maxSz_mono (maxSz_sumVecsW_le_sumBound (Nat.le_trans hM hM_M1) (by omega) hMapM1) hB1_B0
  have hMBA : (mulVecW B A).maxSz B0 :=
    maxSz_mono (maxSz_mulVecW_simple hB hA) (Nat.le_trans (mulSz_mono hM_aM) hM1_B0)
  have t1 := fveceq_trans hΓB0 hMAB hMS hSmap h1 h2
  have t2 := fveceq_trans hΓB0 hMAB hSmap hMBA t1 h3
  refine fveceq_mono t2 ?_
  have hmsB0 : mulStep W B0 ≤ U := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hmsM : mulStep W M ≤ U := Nat.le_trans (mulStep_mono hM_B0) hmsB0
  have hmsA : mulStep W (addSz W M) ≤ U :=
    Nat.le_trans (mulStep_mono (Nat.le_trans haM_M1 hM1_B0)) hmsB0
  have haSB : addSz W (sumBound W W M) ≤ addSz W (sumBound W W M1) :=
    addSz_mono (sumBound_mono (Nat.le_refl W) hM_M1)
  have hmsSB : mulStep W (addSz W (sumBound W W M)) ≤ U :=
    Nat.le_trans (mulStep_mono (Nat.le_trans haSB (Nat.le_trans haB1_mB1 hmB1_B0))) hmsB0
  have hssMM : sumStep W W (mulSz W M) ≤ U := by
    have ha : mulSz W M ≤ B0 := Nat.le_trans (mulSz_mono hM_aM) hM1_B0
    have hb : sumStep W W (mulSz W M) ≤ sumMoveCost W W B0 := by
      dsimp only [sumMoveCost]
      exact Nat.le_trans (sumStep_mono (Nat.le_refl W) ha)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by omega)))
    exact Nat.le_trans hb (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
  have hvK : vecStep W (addSz W (addSz W (sumBound W W (mulSz W (addSz W (sumBound W W M)))))) ≤ U :=
    Nat.le_trans (vecStep_mono (addSz_mono (addSz_mono (sumBound_mono (Nat.le_refl W) (mulSz_mono haSB)))))
      (Nat.le_add_left _ _)
  have hmcM1 : sumMoveCost W W M1 ≤ U := by
    have hb : sumMoveCost W W M1 ≤ sumMoveCost W W B0 := by
      dsimp only [sumMoveCost]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add (sumStep_mono (Nat.le_refl W) hM1_B0)
        (vecStep_mono (addSz_mono (sumBound_mono (Nat.le_refl W) hM1_B0))))
    exact Nat.le_trans hb (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
  have hrB0 : ruleCost B0 ≤ U :=
    Nat.le_trans (ruleCost_le_vecStep W B0).1
      (Nat.le_trans (vecStep_mono (Nat.le_trans hB01 hB02)) (Nat.le_add_left _ _))
  have harith : ∀ (mm ma mb ms ss vk mc rb u : Nat),
      mm ≤ u → ma ≤ u → mb ≤ u → ms ≤ u → ss ≤ u → vk ≤ u → mc ≤ u → rb ≤ u →
      ((W + 4) * (W + 12) ^ 2 * (mm + rb) + mb) +
        (2 * W + 6) * (4 * (W + 16) ^ 4) * (ms + ss + vk) + rb +
        (W + 4) * ((W + 12) ^ 2 * (2 * ma) + (10 * W + 144) * mc) + rb ≤
      1000 * (W + 16) ^ 8 * u := by
    intro mm ma mb ms ss vk mc rb u hmm hma hmb hms hss hvk hmc hrb
    have hp2 : (W + 16) ^ 2 = (W + 16) * (W + 16) := Nat.pow_two _
    have hp3 : (W + 16) ^ 3 = (W + 16) * (W + 16) ^ 2 := by
      rw [show (3 : Nat) = 2 + 1 from rfl, Nat.pow_succ, Nat.mul_comm]
    have hp5 : (W + 16) ^ 5 = (W + 16) * (W + 16) ^ 4 := by
      rw [show (5 : Nat) = 4 + 1 from rfl, Nat.pow_succ, Nat.mul_comm]
    have hp38 : (W + 16) ^ 3 ≤ (W + 16) ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    have hp58 : (W + 16) ^ 5 ≤ (W + 16) ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    have h1' : (W + 4) * (W + 12) ^ 2 * (mm + rb) ≤ 2 * (W + 16) ^ 3 * u := by
      have ha : (W + 4) * (W + 12) ^ 2 ≤ (W + 16) ^ 3 := by
        rw [hp3]; exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
      calc (W + 4) * (W + 12) ^ 2 * (mm + rb)
          ≤ (W + 16) ^ 3 * (2 * u) := Nat.mul_le_mul ha (by omega)
        _ = 2 * (W + 16) ^ 3 * u := by rw [← Nat.mul_assoc, Nat.mul_comm ((W + 16) ^ 3) 2]
    have h2' : (2 * W + 6) * (4 * (W + 16) ^ 4) * (ms + ss + vk) ≤ 24 * (W + 16) ^ 5 * u := by
      have ha : (2 * W + 6) * (4 * (W + 16) ^ 4) ≤ 8 * (W + 16) ^ 5 := by
        calc (2 * W + 6) * (4 * (W + 16) ^ 4)
            ≤ (2 * (W + 16)) * (4 * (W + 16) ^ 4) := Nat.mul_le_mul_right _ (by omega)
          _ = 8 * ((W + 16) * (W + 16) ^ 4) := by
              rw [Nat.mul_assoc 2, Nat.mul_left_comm (W + 16) 4, ← Nat.mul_assoc 2 4]
          _ = 8 * (W + 16) ^ 5 := by rw [hp5]
      calc (2 * W + 6) * (4 * (W + 16) ^ 4) * (ms + ss + vk)
          ≤ (8 * (W + 16) ^ 5) * (3 * u) := Nat.mul_le_mul ha (by omega)
        _ = 24 * (W + 16) ^ 5 * u := by
            rw [Nat.mul_assoc 8, Nat.mul_left_comm ((W + 16) ^ 5) 3, ← Nat.mul_assoc 8 3, ← Nat.mul_assoc]
    have h3' : (W + 4) * ((W + 12) ^ 2 * (2 * ma) + (10 * W + 144) * mc) ≤ 12 * (W + 16) ^ 3 * u := by
      have hb1 : (W + 12) ^ 2 * (2 * ma) ≤ 2 * (W + 16) ^ 2 * u := by
        calc (W + 12) ^ 2 * (2 * ma)
            ≤ (W + 16) ^ 2 * (2 * u) := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)
          _ = 2 * (W + 16) ^ 2 * u := by rw [← Nat.mul_assoc, Nat.mul_comm ((W + 16) ^ 2) 2]
      have hb2 : (10 * W + 144) * mc ≤ 10 * (W + 16) ^ 2 * u := by
        have : 10 * W + 144 ≤ 10 * (W + 16) ^ 2 := by
          rw [hp2]; have := Nat.le_mul_of_pos_right (W + 16) (show 0 < W + 16 by omega); omega
        exact Nat.mul_le_mul this hmc
      have hb3 : 2 * (W + 16) ^ 2 * u + 10 * (W + 16) ^ 2 * u = 12 * (W + 16) ^ 2 * u := by
        rw [← Nat.add_mul, ← Nat.add_mul]
      calc (W + 4) * ((W + 12) ^ 2 * (2 * ma) + (10 * W + 144) * mc)
          ≤ (W + 16) * (12 * (W + 16) ^ 2 * u) := Nat.mul_le_mul (by omega) (by omega)
        _ = 12 * (W + 16) ^ 3 * u := by
            rw [hp3, ← Nat.mul_assoc, Nat.mul_left_comm (W + 16) 12, Nat.mul_assoc, Nat.mul_assoc]
    have h14 : 14 * (W + 16) ^ 3 * u ≤ 14 * (W + 16) ^ 8 * u :=
      Nat.mul_le_mul_right u (Nat.mul_le_mul_left 14 hp38)
    have h24 : 24 * (W + 16) ^ 5 * u ≤ 24 * (W + 16) ^ 8 * u :=
      Nat.mul_le_mul_right u (Nat.mul_le_mul_left 24 hp58)
    have h3u : 3 * u ≤ 3 * (W + 16) ^ 8 * u :=
      Nat.mul_le_mul_right u (Nat.le_mul_of_pos_right 3 (Nat.pow_pos (by omega)))
    have htot : 14 * (W + 16) ^ 8 * u + 24 * (W + 16) ^ 8 * u + 3 * (W + 16) ^ 8 * u ≤
        1000 * (W + 16) ^ 8 * u := by
      rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
      exact Nat.mul_le_mul_right u (Nat.mul_le_mul_right _ (by omega))
    have hc1 : 2 * (W + 16) ^ 3 * u + 12 * (W + 16) ^ 3 * u = 14 * (W + 16) ^ 3 * u := by
      rw [← Nat.add_mul, ← Nat.add_mul]
    omega
  dsimp only [ringStep]
  exact harith (mulStep W M) (mulStep W (addSz W M)) (mulStep W B0)
    (mulStep W (addSz W (sumBound W W M))) (sumStep W W (mulSz W M))
    (vecStep W (addSz W (addSz W (sumBound W W (mulSz W (addSz W (sumBound W W M)))))))
    (sumMoveCost W W M1) (ruleCost B0) U hmsM hmsA hmsB0 hmsSB hssMM hvK hmcM1 hrB0

/-- Right distributivity of `mulVecW` over `addVecW` in Frege:
`Γ ⊢ mulVecW A (addVecW B C) = addVecW (mulVecW A B) (mulVecW A C)`. -/
theorem frege_mulVecW_distribR {W M : Nat} {Γ : BForm} {A B C : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M) (hM : 1 ≤ M) :
    FVecEq Γ (mulVecW A (addVecW B C)) (addVecW (mulVecW A B) (mulVecW A C))
      (4 * (W + 16) * ringStep W (addSz W M)) := by
  let M1 := addSz W M
  let M2 := mulSz W M1
  let M3 := addSz W M2
  have hM_M1 : M ≤ M1 := (le_addSz W M).1
  have hM1_M2 : M1 ≤ M2 := (le_mulSz W M1).1
  have hM2_M3 : M2 ≤ M3 := (le_addSz W M2).1
  have hΓ1 : Γ.bSize ≤ M1 := Nat.le_trans hΓ hM_M1
  have hΓ2 : Γ.bSize ≤ M2 := Nat.le_trans hΓ1 hM1_M2
  have hΓ3 : Γ.bSize ≤ M3 := Nat.le_trans hΓ2 hM2_M3
  have hA1 : A.maxSz M1 := maxSz_mono hA hM_M1
  have hB1 : B.maxSz M1 := maxSz_mono hB hM_M1
  have hC1 : C.maxSz M1 := maxSz_mono hC hM_M1
  have hBC : (addVecW B C).maxSz M1 := maxSz_addVecW_simple hB hC
  have hAB : (mulVecW A B).maxSz M2 := maxSz_mulVecW_simple hA1 hB1
  have hAC : (mulVecW A C).maxSz M2 := maxSz_mulVecW_simple hA1 hC1
  have hBA : (mulVecW B A).maxSz M2 := maxSz_mulVecW_simple hB1 hA1
  have hCA : (mulVecW C A).maxSz M2 := maxSz_mulVecW_simple hC1 hA1
  have h1 := frege_mulVecW_comm hΓ1 hA1 hBC (Nat.le_trans hM hM_M1)
  have h2 := frege_mulVecW_distribL hΓ hB hC hA hM
  have h3 := frege_addVecW_cong_step hΓ2 hBA hAB hCA hAC
    (frege_mulVecW_comm hΓ hB hA hM) (frege_mulVecW_comm hΓ hC hA hM)
  have t1 := fveceq_trans hΓ3 (maxSz_mono (maxSz_mulVecW_simple hA1 hBC) hM2_M3)
    (maxSz_mono (maxSz_mulVecW_simple hBC hA1) hM2_M3)
    (maxSz_addVecW_simple hBA hCA) h1 h2
  have t2 := fveceq_trans hΓ3 (maxSz_mono (maxSz_mulVecW_simple hA1 hBC) hM2_M3)
    (maxSz_addVecW_simple hBA hCA) (maxSz_addVecW_simple hAB hAC) t1 h3
  refine fveceq_mono t2 ?_
  have hrM : ringStep W M ≤ ringStep W M1 := ringStep_mono hM_M1
  have hM1_B0 : M1 ≤ sumBound W W (mulSz W (addSz W (sumBound W W (mulSz W (addSz W M1))))) := by
    have a1 : M1 ≤ mulSz W (addSz W M1) := Nat.le_trans (le_addSz W M1).1 (le_mulSz W _).1
    exact Nat.le_trans a1 (Nat.le_trans (le_sumBound W W _)
      (Nat.le_trans (le_addSz W _).1 (Nat.le_trans (le_mulSz W _).1 (le_sumBound W W _))))
  have hM2_B0 : M2 ≤ sumBound W W (mulSz W (addSz W (sumBound W W (mulSz W (addSz W M1))))) := by
    have a1 : M2 ≤ mulSz W (addSz W M1) := mulSz_mono (le_addSz W M1).1
    exact Nat.le_trans a1 (Nat.le_trans (le_sumBound W W _)
      (Nat.le_trans (le_addSz W _).1 (Nat.le_trans (le_mulSz W _).1 (le_sumBound W W _))))
  have hpos : 1 ≤ 1000 * (W + 16) ^ 8 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hmM : mulStep W M ≤ ringStep W M1 := by
    dsimp only [ringStep]
    exact Nat.le_trans (mulStep_mono (Nat.le_trans hM_M1 hM1_B0))
      (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_mul_of_pos_left _ hpos))
  have hvM2 : vecStep W M2 ≤ ringStep W M1 := by
    dsimp only [ringStep]
    exact Nat.le_trans (vecStep_mono (Nat.le_trans hM2_B0 (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1)))
      (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ hpos))
  have hrM3 : ruleCost M3 ≤ ringStep W M1 := by
    dsimp only [ringStep]
    exact Nat.le_trans (ruleCost_le_vecStep W M3).1
      (Nat.le_trans (vecStep_mono (Nat.le_trans (addSz_mono hM2_B0) (le_addSz W _).1))
        (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ hpos)))
  have harith : ∀ (r0 r1 mm v2 rc : Nat), r0 ≤ r1 → mm ≤ r1 → v2 ≤ r1 → rc ≤ r1 →
      r1 + mm + rc + ((W + 12) * (r0 + r0) + v2) + rc ≤ 4 * (W + 16) * r1 := by
    intro r0 r1 mm v2 rc hr0 hmm hv2 hrc
    have h1' : (W + 12) * (r0 + r0) ≤ (2 * W + 24) * r1 := by
      have ha : (W + 12) * (r0 + r0) ≤ (W + 12) * (2 * r1) := Nat.mul_le_mul_left _ (by omega)
      have hb : (W + 12) * (2 * r1) = (2 * W + 24) * r1 := by rw [← Nat.mul_assoc]; congr 1; omega
      omega
    have h2' : (2 * W + 24) * r1 + 5 * r1 ≤ 4 * (W + 16) * r1 := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right r1 (by omega)
    omega
  exact harith (ringStep W M) (ringStep W M1) (mulStep W M) (vecStep W M2) (ruleCost M3)
    hrM hmM hvM2 hrM3

/-- Right identity of `mulVecW`: `Γ ⊢ mulVecW A (oneVec W) = A`. -/
theorem frege_mulVecW_oneR {W M : Nat} {Γ : BForm} {A : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hM : 1 ≤ M) :
    FVecEq Γ (mulVecW A (oneVec W)) A (mulStep W M) := by
  cases W with
  | zero => intro j; exact Fin.elim0 j
  | succ W' =>
      let W := W' + 1
      let M1 := 2 * M + 2
      have hM_M1 : M ≤ M1 := by dsimp only [M1]; omega
      have hO : (oneVec W).maxSz M := maxSz_mono (maxSz_constVec W 1) hM
      have hR : ∀ X ∈ mulRowsW A (oneVec W), X.maxSz M1 := by
        intro X hX; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hX
        exact maxSz_mono (maxSz_mulRowW hA hO j) (by dsimp only [M1]; omega)
      have hcons : mulRowsW A (oneVec W) =
          mulRowW A (oneVec W) ⟨0, by omega⟩ :: (mulRowsW A (oneVec W)).drop 1 := by
        have hlen : 0 < (mulRowsW A (oneVec W)).length := by simp [mulRowsW, W]
        have h := List.drop_eq_getElem_cons hlen
        rw [List.drop_zero] at h
        rw [h]; congr 1
        simp only [mulRowsW, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      have hrow0 : FVecEq Γ (mulRowW A (oneVec W) ⟨0, by omega⟩) A (ruleCost M) := by
        intro i; dsimp only [mulRowW, oneVec, constVec]
        have h0 : 0 ≤ i.val := Nat.zero_le _
        have htb : (1 : Nat).testBit 0 = true := rfl
        simp only [h0, htb, Nat.sub_zero, ↓reduceDIte, ↓reduceIte]
        let σ : Nat → BForm := fun | 0 => A i | _ => .bot
        let T : BForm := BForm.iff (.and (.var 0) .top) (.var 0)
        have ht : FProves (BForm.iff (.and (A i) .top) (A i)) (10 ^ 10 * (M + 1)) :=
          fproves_of_small_taut 1 M σ T (by decide) (by decide)
            (fun k hk => by match k with | 0 => exact hA i | _ + 1 => omega)
            (varsLt_of_bool T (by decide))
            (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> rfl)
        refine (fderives_weaken Γ ht).mono ?_
        have := hA i; dsimp only [ruleCost, BForm.iff, BForm.bSize]; omega
      have hdropZ : ∀ X ∈ (mulRowsW A (oneVec W)).drop 1, FVecEq Γ X (zeroVec W) (ruleCost M) := by
        intro X hX
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hX
        have hlen : (mulRowsW A (oneVec W)).length = W := by simp [mulRowsW, W]
        have hidx' : 1 + idx < W := by rw [List.length_drop, hlen] at hidx; omega
        have hg : ((mulRowsW A (oneVec W)).drop 1)[idx]'hidx =
            mulRowW A (oneVec W) ⟨1 + idx, hidx'⟩ := by
          simp only [mulRowsW, List.getElem_drop, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
        rw [hg]
        intro i; dsimp only [mulRowW, oneVec, constVec, zeroVec]
        have htb : (1 : Nat).testBit (1 + idx) = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have h2 : 2 ≤ 2 ^ (1 + idx) := by
            have := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ 1 + idx by omega)
            simpa [Nat.pow_one] using this
          rw [Nat.div_eq_of_lt (by omega)]; rfl
        if hij : 1 + idx ≤ i.val then
          simp only [hij, htb, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
          let σ : Nat → BForm := fun | 0 => A ⟨i.val - (1 + idx), by omega⟩ | _ => .bot
          let T : BForm := BForm.iff (.and (.var 0) .bot) .bot
          have ht : FProves (BForm.iff (.and (A ⟨i.val - (1 + idx), by omega⟩) .bot) .bot)
              (10 ^ 10 * (M + 1)) :=
            fproves_of_small_taut 1 M σ T (by decide) (by decide)
              (fun k hk => by match k with | 0 => exact hA _ | _ + 1 => omega)
              (varsLt_of_bool T (by decide))
              (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> rfl)
          refine (fderives_weaken Γ ht).mono ?_
          have := hA ⟨i.val - (1 + idx), by omega⟩; dsimp only [ruleCost, BForm.iff, BForm.bSize]; omega
        else
          simp only [hij, ↓reduceDIte]
          exact (fderives_iff_refl Γ .bot).mono (by dsimp only [ruleCost, BForm.bSize]; omega)
      let rest := (mulRowsW A (oneVec W)).drop 1
      have hrestM1 : ∀ X ∈ rest, X.maxSz M1 := fun X hX => hR X (List.mem_of_mem_drop hX)
      have hrestLen : rest.length = W' := by dsimp only [rest]; rw [List.length_drop]; simp [mulRowsW, W]
      have h0M1 : (mulRowW A (oneVec W) ⟨0, by omega⟩).maxSz M1 :=
        maxSz_mono (maxSz_mulRowW hA hO ⟨0, by omega⟩) (by dsimp only [M1]; omega)
      have s1 := frege_sumVecsW_cons (M := M1) (by omega) (Nat.le_trans hΓ hM_M1)
        (mulRowW A (oneVec W) ⟨0, by omega⟩) rest h0M1 hrestM1
      have s2 := frege_sumVecsW_zero (M := M1) (by omega) (Nat.le_trans hΓ hM_M1) rest hrestM1 hdropZ
      let M2 := addSz W M1; let M3 := addSz W M2; let B3 := sumBound W W M3
      have hM1_B3 : M1 ≤ B3 := Nat.le_trans (le_addSz W M1).1 (Nat.le_trans (le_addSz W M2).1 (le_sumBound W W M3))
      have hΓB3 : Γ.bSize ≤ B3 := Nat.le_trans hΓ (Nat.le_trans hM_M1 hM1_B3)
      have hM1_ge1 : 1 ≤ M1 := Nat.le_trans hM hM_M1
      have hB3_ge1 : 1 ≤ B3 := Nat.le_trans hM1_ge1 hM1_B3
      have hSrest : (sumVecsW rest).maxSz B3 :=
        maxSz_mono (maxSz_sumVecsW_le_sumBound hM1_ge1 (by omega) hrestM1)
          (sumBound_mono (Nat.le_refl W) (Nat.le_trans (le_addSz W M1).1 (le_addSz W M2).1))
      have hZ : (zeroVec W).maxSz B3 := maxSz_mono (maxSz_zeroVec W) hB3_ge1
      have hA_B3 : A.maxSz B3 := maxSz_mono hA (Nat.le_trans hM_M1 hM1_B3)
      have h0_B3 : (mulRowW A (oneVec W) ⟨0, by omega⟩).maxSz B3 := maxSz_mono h0M1 hM1_B3
      have hScons : (sumVecsW (mulRowW A (oneVec W) ⟨0, by omega⟩ :: rest)).maxSz B3 :=
        maxSz_mono (maxSz_sumVecsW_le_sumBound hM1_ge1 (by rw [List.length_cons, hrestLen]; omega)
          (fun X hX => (List.mem_cons.mp hX).elim (fun h => h ▸ h0M1) (hrestM1 X)))
          (sumBound_mono (Nat.le_refl W) (Nat.le_trans (le_addSz W M1).1 (le_addSz W M2).1))
      have s3 := frege_addVecW_cong_step hΓB3 h0_B3 hA_B3 hSrest hZ hrow0 s2
      have s4 := frege_addVecW_zeroR_step hΓB3 hA_B3 hB3_ge1
      have hB31 : B3 ≤ addSz W B3 := (le_addSz W B3).1
      have t1 := fveceq_trans_add (M := B3) (Nat.le_trans hΓB3 hB31) (maxSz_mono hScons hB31)
        (maxSz_addVecW_simple h0_B3 hSrest) (maxSz_addVecW_simple hA_B3 hZ) s1 s3
      have t2 := fveceq_trans_add (M := B3) (Nat.le_trans hΓB3 hB31) (maxSz_mono hScons hB31)
        (maxSz_addVecW_simple hA_B3 hZ) (maxSz_mono hA_B3 hB31) t1 s4
      change FVecEq Γ (sumVecsW (mulRowsW A (oneVec W))) A _
      rw [hcons]
      refine fveceq_mono t2 ?_
      let V := sumMoveCost W W M3 + vecStep W (addSz W (addSz W B3))
      have hM1_M3 : M1 ≤ M3 := Nat.le_trans (le_addSz W M1).1 (le_addSz W M2).1
      have hss : sumStep W rest.length M1 ≤ V := by
        have h1 : sumStep W rest.length M1 ≤ sumMoveCost W W M3 := by
          dsimp only [sumMoveCost]
          exact Nat.le_trans (sumStep_mono (by omega) hM1_M3)
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by omega)))
        exact Nat.le_trans h1 (Nat.le_add_right _ _)
      have hmc : sumMoveCost W rest.length M1 ≤ V := by
        have h1 : sumMoveCost W rest.length M1 ≤ sumMoveCost W W M3 := by
          dsimp only [sumMoveCost]
          exact Nat.mul_le_mul_left _ (Nat.add_le_add (sumStep_mono (by omega) hM1_M3)
            (vecStep_mono (addSz_mono (sumBound_mono (by omega) hM1_M3))))
        exact Nat.le_trans h1 (Nat.le_add_right _ _)
      have hrM : ruleCost M ≤ V :=
        Nat.le_trans (ruleCost_le_vecStep W M).1
          (Nat.le_trans (vecStep_mono (Nat.le_trans (Nat.le_trans hM_M1 hM1_B3)
            (Nat.le_trans hB31 (le_addSz W _).1))) (Nat.le_add_left _ _))
      have hvB3 : vecStep W B3 ≤ V :=
        Nat.le_trans (vecStep_mono (Nat.le_trans hB31 (le_addSz W _).1)) (Nat.le_add_left _ _)
      have hvB31 : vecStep W (addSz W B3) ≤ V :=
        Nat.le_trans (vecStep_mono (le_addSz W _).1) (Nat.le_add_left _ _)
      have harith : ∀ (ss mc rm vb v : Nat),
          ss ≤ v → mc ≤ v → rm ≤ v → vb ≤ v →
          ss + ((W + 12) * (rm + (rest.length + 1) * ((W + 12) * rm + mc)) + vb) + vb + vb + vb ≤
          100 * (W + 16) ^ 5 * v := by
        intro ss mc rm vb v h1 h2 h3 h4
        have hp2 : (W + 16) ^ 2 = (W + 16) * (W + 16) := Nat.pow_two _
        have hp3 : (W + 16) ^ 3 = (W + 16) * (W + 16) ^ 2 := by
          rw [show (3 : Nat) = 2 + 1 from rfl, Nat.pow_succ, Nat.mul_comm]
        have hp35 : (W + 16) ^ 3 ≤ (W + 16) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
        have ha : (W + 12) * rm + mc ≤ (W + 13) * v := by
          have := Nat.mul_le_mul_left (W + 12) h3
          have heq : (W + 12) * v + v = (W + 13) * v := by
            conv => lhs; rhs; rw [← Nat.one_mul v]
            rw [← Nat.add_mul]
          omega
        have hb : rm + (rest.length + 1) * ((W + 12) * rm + mc) ≤ (W + 16) ^ 2 * v := by
          have x1 : (rest.length + 1) * ((W + 12) * rm + mc) ≤ (W + 1) * ((W + 13) * v) :=
            Nat.mul_le_mul (by omega) ha
          have x2 : (W + 1) * ((W + 13) * v) + v ≤ (W + 16) ^ 2 * v := by
            rw [← Nat.mul_assoc]
            have y1 : (W + 1) * (W + 13) * v + v = ((W + 1) * (W + 13) + 1) * v := by
              conv => lhs; rhs; rw [← Nat.one_mul v]
              rw [← Nat.add_mul]
            rw [y1]; refine Nat.mul_le_mul_right v ?_
            rw [hp2]
            have z1 : (W + 1) * (W + 13) ≤ (W + 15) * (W + 15) := Nat.mul_le_mul (by omega) (by omega)
            have z2 : (W + 15) * (W + 15) + 1 ≤ (W + 16) * (W + 16) := by
              have : (W + 16) * (W + 16) = (W + 15) * (W + 15) + 2 * (W + 15) + 1 := by
                rw [show W + 16 = (W + 15) + 1 by omega, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
                omega
              omega
            omega
          omega
        have hc : (W + 12) * (rm + (rest.length + 1) * ((W + 12) * rm + mc)) ≤ (W + 16) ^ 3 * v := by
          calc (W + 12) * (rm + (rest.length + 1) * ((W + 12) * rm + mc))
              ≤ (W + 16) * ((W + 16) ^ 2 * v) := Nat.mul_le_mul (by omega) hb
            _ = (W + 16) ^ 3 * v := by rw [hp3, Nat.mul_assoc]
        have hd : (W + 16) ^ 3 * v + 5 * v ≤ 100 * (W + 16) ^ 5 * v := by
          have x1 : (W + 16) ^ 3 * v ≤ (W + 16) ^ 5 * v := Nat.mul_le_mul_right v hp35
          have x2 : 5 * v ≤ 5 * (W + 16) ^ 5 * v :=
            Nat.mul_le_mul_right v (Nat.le_mul_of_pos_right 5 (Nat.pow_pos (by omega)))
          have x3 : (W + 16) ^ 5 * v + 5 * (W + 16) ^ 5 * v ≤ 100 * (W + 16) ^ 5 * v := by
            conv => lhs; lhs; rw [← Nat.one_mul ((W + 16) ^ 5)]
            rw [← Nat.add_mul, ← Nat.add_mul]
            exact Nat.mul_le_mul_right v (Nat.mul_le_mul_right _ (by omega))
          omega
        omega
      dsimp only [mulStep]
      exact harith (sumStep W rest.length M1) (sumMoveCost W rest.length M1) (ruleCost M)
        (vecStep W B3) V hss hmc hrM hvB3

/-- Left identity of `mulVecW`: `Γ ⊢ mulVecW (oneVec W) A = A`. -/
theorem frege_mulVecW_oneL {W M : Nat} {Γ : BForm} {A : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hM : 1 ≤ M) :
    FVecEq Γ (mulVecW (oneVec W) A) A (2 * ringStep W M) := by
  have hO : (oneVec W).maxSz M := maxSz_mono (maxSz_constVec W 1) hM
  have h1 := frege_mulVecW_comm hΓ hO hA hM
  have h2 := frege_mulVecW_oneR hΓ hA hM
  let M1 := mulSz W M
  have hM_M1 : M ≤ M1 := (le_mulSz W M).1
  have ht := fveceq_trans (M := M1) (Nat.le_trans hΓ hM_M1) (maxSz_mulVecW_simple hO hA)
    (maxSz_mulVecW_simple hA hO) (maxSz_mono hA hM_M1) h1 h2
  refine fveceq_mono ht ?_
  have hM1_B0 : M1 ≤ sumBound W W (mulSz W (addSz W (sumBound W W (mulSz W (addSz W M))))) :=
    Nat.le_trans (mulSz_mono (le_addSz W M).1) (Nat.le_trans (le_sumBound W W _)
      (Nat.le_trans (le_addSz W _).1 (Nat.le_trans (le_mulSz W _).1 (le_sumBound W W _))))
  have hboth : mulStep W M + ruleCost M1 ≤ ringStep W M := by
    dsimp only [ringStep]
    let B0 := sumBound W W (mulSz W (addSz W (sumBound W W (mulSz W (addSz W M)))))
    let U := mulStep W B0 + sumMoveCost W W B0 + vecStep W (addSz W (addSz W B0))
    have ha : mulStep W M ≤ U :=
      Nat.le_trans (mulStep_mono (Nat.le_trans hM_M1 hM1_B0))
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have hb : ruleCost M1 ≤ U :=
      Nat.le_trans (ruleCost_le_vecStep W M1).1
        (Nat.le_trans (vecStep_mono (Nat.le_trans hM1_B0 (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1)))
          (Nat.le_add_left _ _))
    have h2u : 2 * U ≤ 1000 * (W + 16) ^ 8 * U :=
      Nat.mul_le_mul_right U (by have : 1 ≤ (W + 16) ^ 8 := Nat.pow_pos (by omega); omega)
    exact Nat.le_trans (Nat.le_trans (Nat.add_le_add ha hb) (by rw [Nat.two_mul]; exact Nat.le_refl _)) h2u
  rw [Nat.add_assoc, Nat.two_mul]
  exact Nat.add_le_add_left hboth (ringStep W M)

/-- Left-shift distributes over `sumVecsW`:
`Γ ⊢ shiftLVec (sumVecsW xs) s = sumVecsW (xs.map (fun X => shiftLVec X s))`. -/
theorem frege_shiftLVec_sumVecsW {W M : Nat} {Γ : BForm} (hM : 1 ≤ M) (hΓ : Γ.bSize ≤ M)
    (xs : List (BVec W)) (s : Nat) (hxs : ∀ X ∈ xs, X.maxSz M) :
    FVecEq Γ (shiftLVec (sumVecsW xs) s) (sumVecsW (xs.map (fun X => shiftLVec X s)))
      ((2 * xs.length + 6) * (16 * (W + 16) ^ 2) *
        (sumStep W xs.length M + vecStep W (addSz W (addSz W (sumBound W xs.length M))))) := by
  let L := xs.length
  let B := sumBound W L M
  let V := sumStep W L M + vecStep W (addSz W (addSz W B))
  have hM_B : M ≤ B := le_sumBound W L M
  have hB1 : B ≤ addSz W B := (le_addSz W B).1
  have hB2 : addSz W B ≤ addSz W (addSz W B) := (le_addSz W _).1
  have hB_B2 : B ≤ addSz W (addSz W B) := Nat.le_trans hB1 hB2
  have hΓB : Γ.bSize ≤ B := Nat.le_trans hΓ hM_B
  have hΓB1 : Γ.bSize ≤ addSz W B := Nat.le_trans hΓB hB1
  have hΓB2 : Γ.bSize ≤ addSz W (addSz W B) := Nat.le_trans hΓB1 hB2
  have hV_B2 : vecStep W (addSz W (addSz W B)) ≤ V := Nat.le_add_left _ _
  have hV_B1 : vecStep W (addSz W B) ≤ V := Nat.le_trans (vecStep_mono hB2) hV_B2
  have hV_B : vecStep W B ≤ V := Nat.le_trans (vecStep_mono hB_B2) hV_B2
  have hV_M : vecStep W M ≤ V := Nat.le_trans (vecStep_mono (Nat.le_trans hM_B hB_B2)) hV_B2
  have hSS_V : sumStep W L M ≤ V := Nat.le_add_right _ _
  have hrM_V : ruleCost M ≤ V := Nat.le_trans (ruleCost_le_vecStep W M).1 hV_M
  have hZ : (zeroVec W).maxSz B := maxSz_mono (maxSz_zeroVec W) (by omega)
  have hshift_cong_u : ∀ {c : Nat} {X Y : BVec W},
      FVecEq Γ X Y (c * V) → FVecEq Γ (shiftLVec X s) (shiftLVec Y s) ((c + 1) * V) := by
    intro c X Y hXY
    refine fveceq_mono (frege_shiftLVec_cong hΓ hXY s) ?_
    rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_left hrM_V _
  have aux : ∀ (l r : List (BVec W)),
      r.length + l.length ≤ L → (∀ X ∈ r, X.maxSz M) → (∀ X ∈ l, X.maxSz M) →
      FVecEq Γ (addVecW (sumVecsW r) (shiftLVec (sumVecsW l) s))
        (sumVecsW ((l.map (fun X => shiftLVec X s)).reverseAux r))
        ((l.length + 1) * (16 * (W + 16) ^ 2) * V) := by
    intro l
    induction l with
    | nil =>
        intro r hrl hr _
        dsimp only [List.map, List.reverseAux, List.length_nil]
        have hSr : (sumVecsW r).maxSz B := maxSz_sumVecsW_le_sumBound hM (by omega) hr
        have hSn : (sumVecsW []).maxSz B := maxSz_sumVecsW_le_sumBound hM (by simp) (fun _ h => by cases h)
        have hnil : FVecEq Γ (sumVecsW []) (zeroVec W) (1 * V) := by
          rw [Nat.one_mul]; exact fveceq_mono (frege_sumVecsW_nil hM hΓ) hV_M
        have hs1 := hshift_cong_u hnil
        have hs2 : FVecEq Γ (shiftLVec (zeroVec W) s) (zeroVec W) (1 * V) := by
          rw [Nat.one_mul]; exact fveceq_mono (frege_shiftLVec_zero hΓ s) hrM_V
        have hs12 := fveceq_trans_u (M := B) hΓB1
          (maxSz_mono (maxSz_shiftLVec hSn (by omega) s) hB1)
          (maxSz_mono (maxSz_shiftLVec hZ (by omega) s) hB1)
          (maxSz_mono hZ hB1) hV_B hs1 hs2
        have hc := frege_addVecW_cong_u hΓB hSr hSr (maxSz_shiftLVec hSn (by omega) s) hZ hV_B
          (fveceq_refl_u _ hΓB hSr hV_B) hs12
        have hzr : FVecEq Γ (addVecW (sumVecsW r) (zeroVec W)) (sumVecsW r) (1 * V) := by
          rw [Nat.one_mul]; exact fveceq_mono (frege_addVecW_zeroR_step hΓB hSr (by omega)) hV_B
        have t := fveceq_trans_u (M := B) hΓB1
          (maxSz_addVecW_simple hSr (maxSz_shiftLVec hSn (by omega) s))
          (maxSz_addVecW_simple hSr hZ) (maxSz_mono hSr hB1) hV_B hc hzr
        refine fveceq_mono t (Nat.mul_le_mul_right V ?_)
        have hsq : W + 16 ≤ (W + 16) ^ 2 := by
          rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
        omega
    | cons A l' ih =>
        intro r hrl hr hl
        dsimp only [List.map, List.reverseAux, List.length_cons] at hrl ⊢
        have hA : A.maxSz M := hl A (List.mem_cons_self ..)
        have hl' : ∀ X ∈ l', X.maxSz M := fun X hX => hl X (List.mem_cons_of_mem A hX)
        have hAs : (shiftLVec A s).maxSz M := maxSz_shiftLVec hA hM s
        have hAsr : ∀ X ∈ shiftLVec A s :: r, X.maxSz M := fun X hX =>
          (List.mem_cons.mp hX).elim (fun h => h ▸ hAs) (hr X)
        have hSr : (sumVecsW r).maxSz B := maxSz_sumVecsW_le_sumBound hM (by omega) hr
        have hSAsr : (sumVecsW (shiftLVec A s :: r)).maxSz B :=
          maxSz_sumVecsW_le_sumBound hM (by dsimp only [List.length_cons]; omega) hAsr
        have hSl : (sumVecsW (A :: l')).maxSz B :=
          maxSz_sumVecsW_le_sumBound hM (by dsimp only [List.length_cons]; omega) hl
        have hSl' : (sumVecsW l').maxSz B := maxSz_sumVecsW_le_sumBound hM (by omega) hl'
        have hAB : A.maxSz B := maxSz_mono hA hM_B
        have hAsB : (shiftLVec A s).maxSz B := maxSz_mono hAs hM_B
        have hSl's : (shiftLVec (sumVecsW l') s).maxSz B := maxSz_shiftLVec hSl' (by omega) s
        have hSls : (shiftLVec (sumVecsW (A :: l')) s).maxSz B := maxSz_shiftLVec hSl (by omega) s
        have hSfin : (sumVecsW ((l'.map (fun X => shiftLVec X s)).reverseAux (shiftLVec A s :: r))).maxSz B := by
          refine maxSz_sumVecsW_le_sumBound hM ?_ ?_
          · rw [list_len_reverseAux, List.length_map, List.length_cons]; omega
          · intro X hX
            refine (List.mem_reverseAux.mp hX).elim ?_ (hAsr X)
            intro hm; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hm
            exact maxSz_shiftLVec (hl' Y hY) hM s
        have s1 : FVecEq Γ (sumVecsW (A :: l')) (addVecW A (sumVecsW l')) (1 * V) := by
          rw [Nat.one_mul]
          exact fveceq_mono (frege_sumVecsW_cons hM hΓ A l' hA hl')
            (Nat.le_trans (sumStep_mono (by omega) (Nat.le_refl M)) hSS_V)
        have s2 := hshift_cong_u s1
        have s3 : FVecEq Γ (shiftLVec (addVecW A (sumVecsW l')) s)
            (addVecW (shiftLVec A s) (shiftLVec (sumVecsW l') s)) (1 * V) := by
          rw [Nat.one_mul]
          exact fveceq_mono (frege_shiftLVec_add hΓB hAB hSl' (by omega) s) hV_B
        have s23 := fveceq_trans_u (M := B) hΓB1 (maxSz_mono hSls hB1)
          (maxSz_shiftLVec (maxSz_addVecW_simple hAB hSl') (by omega) s)
          (maxSz_addVecW_simple hAsB hSl's) hV_B s2 s3
        have step1 := frege_addVecW_cong_u (M := addSz W B) hΓB1
          (maxSz_mono hSr hB1) (maxSz_mono hSr hB1)
          (maxSz_mono hSls hB1) (maxSz_addVecW_simple hAsB hSl's) hV_B1
          (fveceq_refl_u _ hΓB1 (maxSz_mono hSr hB1) hV_B1) s23
        have step2 := fveceq_symm_u (M := addSz W B) hΓB2
          (maxSz_addVecW_simple (maxSz_addVecW_simple hSr hAsB) (maxSz_mono hSl's hB1))
          (maxSz_addVecW_simple (maxSz_mono hSr hB1) (maxSz_addVecW_simple hAsB hSl's)) hV_B1
          (frege_addVecW_assoc_u hΓB hSr hAsB hSl's hV_B)
        have sc1 := frege_addVecW_comm_u hΓB hSr hAsB hV_B
        have sc2 := fveceq_symm_u (M := B) hΓB1 (maxSz_mono hSAsr hB1)
          (maxSz_addVecW_simple hAsB hSr) hV_B (by
            rw [Nat.one_mul]
            exact fveceq_mono (frege_sumVecsW_cons hM hΓ (shiftLVec A s) r hAs hr)
              (Nat.le_trans (sumStep_mono (by omega) (Nat.le_refl M)) hSS_V))
        have sc := fveceq_trans_u (M := B) hΓB1 (maxSz_addVecW_simple hSr hAsB)
          (maxSz_addVecW_simple hAsB hSr) (maxSz_mono hSAsr hB1) hV_B sc1 sc2
        have step3 := frege_addVecW_cong_u (M := addSz W B) hΓB1
          (maxSz_addVecW_simple hSr hAsB) (maxSz_mono hSAsr hB1)
          (maxSz_mono hSl's hB1) (maxSz_mono hSl's hB1) hV_B1
          sc (fveceq_refl_u _ hΓB1 (maxSz_mono hSl's hB1) hV_B1)
        have hih := ih (shiftLVec A s :: r) (by dsimp only [List.length_cons]; omega) hAsr hl'
        have t1 := fveceq_trans_u (M := addSz W B) hΓB2
          (maxSz_addVecW_simple (maxSz_mono hSr hB1) (maxSz_mono hSls hB1))
          (maxSz_addVecW_simple (maxSz_mono hSr hB1) (maxSz_addVecW_simple hAsB hSl's))
          (maxSz_addVecW_simple (maxSz_addVecW_simple hSr hAsB) (maxSz_mono hSl's hB1)) hV_B1 step1 step2
        have t2 := fveceq_trans_u (M := addSz W B) hΓB2
          (maxSz_addVecW_simple (maxSz_mono hSr hB1) (maxSz_mono hSls hB1))
          (maxSz_addVecW_simple (maxSz_addVecW_simple hSr hAsB) (maxSz_mono hSl's hB1))
          (maxSz_addVecW_simple (maxSz_mono hSAsr hB1) (maxSz_mono hSl's hB1)) hV_B1 t1 step3
        have t3 := fveceq_trans_u (M := addSz W B) hΓB2
          (maxSz_addVecW_simple (maxSz_mono hSr hB1) (maxSz_mono hSls hB1))
          (maxSz_addVecW_simple (maxSz_mono hSAsr hB1) (maxSz_mono hSl's hB1))
          (maxSz_mono hSfin hB_B2) hV_B1 t2 hih
        refine fveceq_mono t3 (Nat.mul_le_mul_right V ?_)
        have htot : (l'.length + 1 + 1) * (16 * (W + 16) ^ 2) =
            (l'.length + 1) * (16 * (W + 16) ^ 2) + 16 * (W + 16) ^ 2 := by
          rw [Nat.add_mul (l'.length + 1) 1, Nat.one_mul]
        have hsq : W + 16 ≤ (W + 16) ^ 2 := by
          rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
        rw [htot]; omega
  have hmain := aux xs [] (by dsimp only [L, List.length_nil]; omega) (fun _ h => by cases h) hxs
  have hrev_eq : (xs.map (fun X => shiftLVec X s)).reverseAux [] =
      (xs.map (fun X => shiftLVec X s)).reverse := rfl
  rw [hrev_eq] at hmain
  have hMapM : ∀ X ∈ xs.map (fun X => shiftLVec X s), X.maxSz M := by
    intro X hX; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX; exact maxSz_shiftLVec (hxs Y hY) hM s
  have hSxs : (shiftLVec (sumVecsW xs) s).maxSz B :=
    maxSz_shiftLVec (maxSz_sumVecsW_le_sumBound hM (by omega) hxs) (by omega) s
  have hSn : (sumVecsW []).maxSz B := maxSz_sumVecsW_le_sumBound hM (by simp) (fun _ h => by cases h)
  have hSmap : (sumVecsW (xs.map (fun X => shiftLVec X s))).maxSz B :=
    maxSz_sumVecsW_le_sumBound hM (by rw [List.length_map]; omega) hMapM
  have hSmapR : (sumVecsW (xs.map (fun X => shiftLVec X s)).reverse).maxSz B :=
    maxSz_sumVecsW_le_sumBound hM (by rw [List.length_reverse, List.length_map]; omega)
      (fun X hX => hMapM X (List.mem_reverse.mp hX))
  have hzl := fveceq_symm_u (M := B) hΓB1 (maxSz_addVecW_simple hZ hSxs) (maxSz_mono hSxs hB1) hV_B
    (by rw [Nat.one_mul]; exact fveceq_mono (frege_addVecW_zeroL hΓB hSxs (by omega)) hV_B)
  have hnil_sym := fveceq_symm_u (M := B) hΓB1 (maxSz_mono hSn hB1) (maxSz_mono hZ hB1) hV_B
    (by rw [Nat.one_mul]; exact fveceq_mono (frege_sumVecsW_nil hM hΓ) hV_M)
  have hc1 := frege_addVecW_cong_u hΓB hZ hSn hSxs hSxs hV_B hnil_sym (fveceq_refl_u _ hΓB hSxs hV_B)
  have hrev := frege_sumVecsW_rev hM hΓ (xs.map (fun X => shiftLVec X s)) hMapM
  rw [List.length_map] at hrev
  have hrev_u : FVecEq Γ (sumVecsW (xs.map (fun X => shiftLVec X s)))
      (sumVecsW (xs.map (fun X => shiftLVec X s)).reverse) ((L + 2) * (8 * W + 129) * V) := by
    refine fveceq_mono hrev ?_
    dsimp only [sumMoveCost]
    have h1 : sumStep W L M + vecStep W (addSz W B) ≤ V := Nat.add_le_add_left (vecStep_mono hB2) _
    have h2 : (8 * W + 128) * (sumStep W L M + vecStep W (addSz W B)) + vecStep W (addSz W B) ≤
        (8 * W + 129) * V := by
      have ha := Nat.mul_le_mul_left (8 * W + 128) h1
      have hb : (8 * W + 128) * V + V = (8 * W + 129) * V := by
        conv => lhs; rhs; rw [← Nat.one_mul V]
        rw [← Nat.add_mul]
      omega
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h2
  have hrev_sym := fveceq_symm_u (M := B) hΓB1 (maxSz_mono hSmap hB1) (maxSz_mono hSmapR hB1) hV_B hrev_u
  have t1 := fveceq_trans_u (M := B) hΓB1 (maxSz_mono hSxs hB1) (maxSz_addVecW_simple hZ hSxs)
    (maxSz_addVecW_simple hSn hSxs) hV_B hzl hc1
  have t2 := fveceq_trans_u (M := B) hΓB1 (maxSz_mono hSxs hB1) (maxSz_addVecW_simple hSn hSxs)
    (maxSz_mono hSmapR hB1) hV_B t1 hmain
  have t3 := fveceq_trans_u (M := B) hΓB1 (maxSz_mono hSxs hB1) (maxSz_mono hSmapR hB1)
    (maxSz_mono hSmap hB1) hV_B t2 hrev_sym
  refine fveceq_mono t3 (Nat.mul_le_mul_right V ?_)
  have hp2 : (W + 16) ^ 2 = (W + 16) * (W + 16) := Nat.pow_two _
  have hge1 : 8 * W + 129 ≤ 16 * (W + 16) ^ 2 := by
    rw [hp2]; have : W + 16 ≤ (W + 16) * (W + 16) := Nat.le_mul_of_pos_right _ (by omega); omega
  have hge2 : (W + 12) * ((1 + 1) + 1) + 16 ≤ 3 * (16 * (W + 16) ^ 2) := by
    rw [hp2]; have : W + 16 ≤ (W + 16) * (W + 16) := Nat.le_mul_of_pos_right _ (by omega); omega
  have h1 : (L + 2) * (8 * W + 129) ≤ (L + 2) * (16 * (W + 16) ^ 2) := Nat.mul_le_mul_left _ hge1
  have htot : (2 * L + 6) * (16 * (W + 16) ^ 2) =
      (L + 2) * (16 * (W + 16) ^ 2) + (L + 1) * (16 * (W + 16) ^ 2) + 3 * (16 * (W + 16) ^ 2) := by
    rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
  have hL : xs.length = L := rfl
  rw [hL, htot]; omega

/-- Shift-compatibility of `mulVecW`:
`Γ ⊢ mulVecW (shiftLVec A s) B = shiftLVec (mulVecW A B) s`. -/
theorem frege_mulVecW_shiftL {W M : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hM : 1 ≤ M) (s : Nat) :
    FVecEq Γ (mulVecW (shiftLVec A s) B) (shiftLVec (mulVecW A B) s) (ringStep W M) := by
  let M1 := 2 * M + 2
  have hM_M1 : M ≤ M1 := by dsimp only [M1]; omega
  have hAs : (shiftLVec A s).maxSz M := maxSz_shiftLVec hA hM s
  have hR1 : ∀ X ∈ mulRowsW (shiftLVec A s) B, X.maxSz M1 := by
    intro X hX; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hX
    exact maxSz_mono (maxSz_mulRowW hAs hB j) (by dsimp only [M1]; omega)
  have hR2 : ∀ X ∈ (mulRowsW A B).map (fun X => shiftLVec X s), X.maxSz M1 := by
    intro X hX; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hY
    exact maxSz_shiftLVec (maxSz_mono (maxSz_mulRowW hA hB j) (by dsimp only [M1]; omega)) (by omega) s
  have hR0 : ∀ X ∈ mulRowsW A B, X.maxSz M1 := by
    intro X hX; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hX
    exact maxSz_mono (maxSz_mulRowW hA hB j) (by dsimp only [M1]; omega)
  have hlen : (mulRowsW (shiftLVec A s) B).length = ((mulRowsW A B).map (fun X => shiftLVec X s)).length := by
    simp [mulRowsW]
  have hrow : ∀ (idx : Nat) (h1 : idx < (mulRowsW (shiftLVec A s) B).length)
      (h2 : idx < ((mulRowsW A B).map (fun X => shiftLVec X s)).length),
      FVecEq Γ (mulRowsW (shiftLVec A s) B)[idx] ((mulRowsW A B).map (fun X => shiftLVec X s))[idx]
        (ruleCost M) := by
    intro idx h1 h2
    have hidxW : idx < W := by simp [mulRowsW] at h1; exact h1
    have hg1 : (mulRowsW (shiftLVec A s) B)[idx]'h1 = mulRowW (shiftLVec A s) B ⟨idx, hidxW⟩ := by
      simp only [mulRowsW, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    have hg2 : ((mulRowsW A B).map (fun X => shiftLVec X s))[idx]'h2 =
        shiftLVec (mulRowW A B ⟨idx, hidxW⟩) s := by
      simp only [mulRowsW, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    rw [hg1, hg2]
    intro i; dsimp only [mulRowW, shiftLVec]
    if hij : idx ≤ i.val then
      simp only [hij, ↓reduceDIte]
      if hs1 : s ≤ i.val - idx then
        have hsi : s ≤ i.val := by omega
        have hij2 : idx ≤ i.val - s := by omega
        simp only [hs1, hsi, hij2, ↓reduceDIte]
        have hfin : (⟨i.val - idx - s, by omega⟩ : Fin W) = ⟨i.val - s - idx, by omega⟩ :=
          Fin.ext (Nat.sub_right_comm i.val idx s)
        rw [hfin]
        have h1' := hA ⟨i.val - s - idx, by omega⟩; have h2' := hB ⟨idx, hidxW⟩
        exact (fderives_iff_refl Γ _).mono (by dsimp only [ruleCost, BForm.bSize]; omega)
      else
        simp only [hs1, ↓reduceDIte]
        have hbot : (if h : s ≤ i.val then
            if h' : idx ≤ i.val - s then BForm.and (A ⟨i.val - s - idx, by omega⟩) (B ⟨idx, hidxW⟩)
            else BForm.bot else BForm.bot) = BForm.bot := by
          split
          · split
            · omega
            · rfl
          · rfl
        rw [hbot]
        let σ : Nat → BForm := fun | 0 => B ⟨idx, hidxW⟩ | _ => .bot
        let T : BForm := BForm.iff (.and .bot (.var 0)) .bot
        have ht : FProves (BForm.iff (.and .bot (B ⟨idx, hidxW⟩)) .bot) (10 ^ 10 * (M + 1)) :=
          fproves_of_small_taut 1 M σ T (by decide) (by decide)
            (fun k hk => by match k with | 0 => exact hB _ | _ + 1 => omega)
            (varsLt_of_bool T (by decide))
            (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> rfl)
        refine (fderives_weaken Γ ht).mono ?_
        have := hB ⟨idx, hidxW⟩; dsimp only [ruleCost, BForm.iff, BForm.bSize]; omega
    else
      simp only [hij, ↓reduceDIte]
      have hbot : (if h : s ≤ i.val then
          if h' : idx ≤ i.val - s then BForm.and (A ⟨i.val - s - idx, by omega⟩) (B ⟨idx, hidxW⟩)
          else BForm.bot else BForm.bot) = BForm.bot := by
        split
        · split
          · omega
          · rfl
        · rfl
      rw [hbot]
      exact (fderives_iff_refl Γ .bot).mono (by dsimp only [ruleCost, BForm.bSize]; omega)
  have hM1_ge1 : 1 ≤ M1 := Nat.le_trans hM hM_M1
  have hc := frege_sumVecsW_cong (M := M1) hM1_ge1 (Nat.le_trans hΓ hM_M1)
    (mulRowsW (shiftLVec A s) B) ((mulRowsW A B).map (fun X => shiftLVec X s)) hlen hR1 hR2 hrow
  have hsh := frege_shiftLVec_sumVecsW (M := M1) hM1_ge1 (Nat.le_trans hΓ hM_M1) (mulRowsW A B) s hR0
  have hlen1 : (mulRowsW (shiftLVec A s) B).length = W := by simp [mulRowsW]
  have hlen0 : (mulRowsW A B).length = W := by simp [mulRowsW]
  rw [hlen1] at hc; rw [hlen0] at hsh
  let M0 := mulSz W (addSz W M)
  let B0a := sumBound W W M0
  let B0b := addSz W B0a
  let B0c := mulSz W B0b
  let B0 := sumBound W W B0c
  have hM1_aM : M1 ≤ addSz W M := by
    dsimp only [M1, addSz]
    have : 32 * (M + 2) ≤ 16 * (W + 2) * (M + 2) := Nat.mul_le_mul_right _ (by omega); omega
  have hM1_M0 : M1 ≤ M0 := Nat.le_trans hM1_aM (le_mulSz W (addSz W M)).1
  have hB0a_B0 : B0a ≤ B0 :=
    Nat.le_trans (le_addSz W B0a).1 (Nat.le_trans (le_mulSz W B0b).1 (le_sumBound W W B0c))
  have hB1_B0 : sumBound W W M1 ≤ B0 :=
    Nat.le_trans (sumBound_mono (Nat.le_refl W) hM1_M0) hB0a_B0
  have hM1_B0 : M1 ≤ B0 := Nat.le_trans (le_sumBound W W M1) hB1_B0
  have hB0_ge1 : 1 ≤ B0 := Nat.le_trans hM1_ge1 hM1_B0
  have hΓB0 : Γ.bSize ≤ B0 := Nat.le_trans hΓ (Nat.le_trans hM_M1 hM1_B0)
  have hS1 : (mulVecW (shiftLVec A s) B).maxSz B0 :=
    maxSz_mono (maxSz_sumVecsW_le_sumBound hM1_ge1 (by omega) hR1) hB1_B0
  have hS2 : (sumVecsW ((mulRowsW A B).map (fun X => shiftLVec X s))).maxSz B0 :=
    maxSz_mono (maxSz_sumVecsW_le_sumBound hM1_ge1 (by rw [List.length_map]; omega) hR2) hB1_B0
  have hS3 : (shiftLVec (mulVecW A B) s).maxSz B0 :=
    maxSz_shiftLVec (maxSz_mono (maxSz_sumVecsW_le_sumBound hM1_ge1 (by omega) hR0) hB1_B0) hB0_ge1 s
  have hsh_sym := fveceq_symm hΓB0 hS3 hS2 hsh
  have ht := fveceq_trans hΓB0 hS1 hS2 hS3 hc hsh_sym
  refine fveceq_mono ht ?_
  let U := mulStep W B0 + sumMoveCost W W B0 + vecStep W (addSz W (addSz W B0))
  have hrM : ruleCost M ≤ U :=
    Nat.le_trans (ruleCost_le_vecStep W M).1
      (Nat.le_trans (vecStep_mono (Nat.le_trans (Nat.le_trans hM_M1 hM1_B0)
        (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1))) (Nat.le_add_left _ _))
  have hrB0 : ruleCost B0 ≤ U :=
    Nat.le_trans (ruleCost_le_vecStep W B0).1
      (Nat.le_trans (vecStep_mono (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1)) (Nat.le_add_left _ _))
  have hmc1 : sumMoveCost W W M1 ≤ U := by
    have ha : sumMoveCost W W M1 ≤ sumMoveCost W W B0 := by
      dsimp only [sumMoveCost]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add (sumStep_mono (Nat.le_refl W) hM1_B0)
        (vecStep_mono (addSz_mono (sumBound_mono (Nat.le_refl W) hM1_B0))))
    exact Nat.le_trans ha (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
  have hss1 : sumStep W W M1 ≤ U := by
    have ha : sumStep W W M1 ≤ sumMoveCost W W B0 := by
      dsimp only [sumMoveCost]
      exact Nat.le_trans (sumStep_mono (Nat.le_refl W) hM1_B0)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by omega)))
    exact Nat.le_trans ha (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
  have hv1 : vecStep W (addSz W (addSz W (sumBound W W M1))) ≤ U :=
    Nat.le_trans (vecStep_mono (addSz_mono (addSz_mono hB1_B0))) (Nat.le_add_left _ _)
  have harith : ∀ (rm rb mc ss vv u : Nat), rm ≤ u → rb ≤ u → mc ≤ u → ss ≤ u → vv ≤ u →
      (W + 4) * ((W + 12) ^ 2 * rm + (10 * W + 144) * mc) +
        ((2 * W + 6) * (16 * (W + 16) ^ 2) * (ss + vv) + rb) + rb ≤
      1000 * (W + 16) ^ 8 * u := by
    intro rm rb mc ss vv u hrm hrb hmc hss hvv
    have hp2 : (W + 16) ^ 2 = (W + 16) * (W + 16) := Nat.pow_two _
    have hp3 : (W + 16) ^ 3 = (W + 16) * (W + 16) ^ 2 := by
      rw [show (3 : Nat) = 2 + 1 from rfl, Nat.pow_succ, Nat.mul_comm]
    have hp38 : (W + 16) ^ 3 ≤ (W + 16) ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    have ha : (W + 4) * ((W + 12) ^ 2 * rm + (10 * W + 144) * mc) ≤ 11 * (W + 16) ^ 3 * u := by
      have x1 : (W + 12) ^ 2 * rm ≤ (W + 16) ^ 2 * u :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) hrm
      have x2 : (10 * W + 144) * mc ≤ 10 * (W + 16) ^ 2 * u := by
        have : 10 * W + 144 ≤ 10 * (W + 16) ^ 2 := by
          rw [hp2]; have := Nat.le_mul_of_pos_right (W + 16) (show 0 < W + 16 by omega); omega
        exact Nat.mul_le_mul this hmc
      have x3 : (W + 16) ^ 2 * u + 10 * (W + 16) ^ 2 * u = 11 * (W + 16) ^ 2 * u := by
        conv => lhs; lhs; rw [← Nat.one_mul ((W + 16) ^ 2)]
        rw [← Nat.add_mul, ← Nat.add_mul]
      calc (W + 4) * ((W + 12) ^ 2 * rm + (10 * W + 144) * mc)
          ≤ (W + 16) * (11 * (W + 16) ^ 2 * u) := Nat.mul_le_mul (by omega) (by omega)
        _ = 11 * (W + 16) ^ 3 * u := by
            rw [hp3, ← Nat.mul_assoc, Nat.mul_left_comm (W + 16) 11, Nat.mul_assoc, Nat.mul_assoc]
    have hb : (2 * W + 6) * (16 * (W + 16) ^ 2) * (ss + vv) ≤ 64 * (W + 16) ^ 3 * u := by
      have x1 : (2 * W + 6) * (16 * (W + 16) ^ 2) ≤ 32 * (W + 16) ^ 3 := by
        calc (2 * W + 6) * (16 * (W + 16) ^ 2)
            ≤ (2 * (W + 16)) * (16 * (W + 16) ^ 2) := Nat.mul_le_mul_right _ (by omega)
          _ = 32 * ((W + 16) * (W + 16) ^ 2) := by
              rw [Nat.mul_assoc 2, Nat.mul_left_comm (W + 16) 16, ← Nat.mul_assoc 2 16]
          _ = 32 * (W + 16) ^ 3 := by rw [hp3]
      calc (2 * W + 6) * (16 * (W + 16) ^ 2) * (ss + vv)
          ≤ (32 * (W + 16) ^ 3) * (2 * u) := Nat.mul_le_mul x1 (by omega)
        _ = 64 * (W + 16) ^ 3 * u := by
            rw [Nat.mul_assoc 32, Nat.mul_left_comm ((W + 16) ^ 3) 2, ← Nat.mul_assoc 32 2, ← Nat.mul_assoc]
    have hc : 11 * (W + 16) ^ 3 * u + 64 * (W + 16) ^ 3 * u + 2 * u ≤ 1000 * (W + 16) ^ 8 * u := by
      have y1 : 75 * (W + 16) ^ 3 * u ≤ 75 * (W + 16) ^ 8 * u :=
        Nat.mul_le_mul_right u (Nat.mul_le_mul_left 75 hp38)
      have y2 : 2 * u ≤ 2 * (W + 16) ^ 8 * u :=
        Nat.mul_le_mul_right u (Nat.le_mul_of_pos_right 2 (Nat.pow_pos (by omega)))
      have y3 : 11 * (W + 16) ^ 3 * u + 64 * (W + 16) ^ 3 * u = 75 * (W + 16) ^ 3 * u := by
        rw [← Nat.add_mul, ← Nat.add_mul]
      have y4 : 75 * (W + 16) ^ 8 * u + 2 * (W + 16) ^ 8 * u ≤ 1000 * (W + 16) ^ 8 * u := by
        rw [← Nat.add_mul, ← Nat.add_mul]
        exact Nat.mul_le_mul_right u (Nat.mul_le_mul_right _ (by omega))
      omega
    omega
  dsimp only [ringStep]
  exact harith (ruleCost M) (ruleCost B0) (sumMoveCost W W M1) (sumStep W W M1)
    (vecStep W (addSz W (addSz W (sumBound W W M1)))) U hrM hrB0 hmc1 hss1 hv1

/-- Helper: `addSz W (mulSz W M) ≤ mulSz W (addSz W M)`. -/
private theorem addSz_mulSz_le_mulSz_addSz (W M : Nat) :
    addSz W (mulSz W M) ≤ mulSz W (addSz W M) := by
  dsimp only [addSz, mulSz]
  have haux : ∀ (c a b : Nat), 2 * a ≤ 2 * c → a * (c * b + 2) ≤ c * (a * b + 2) := fun c a b hac => by
    rw [Nat.mul_add a, Nat.mul_add c, Nat.mul_left_comm a c b]
    exact Nat.add_le_add_left (by rw [Nat.mul_comm a 2, Nat.mul_comm c 2]; exact hac) _
  refine haux (4 * (26 * 256 ^ 2) * (W + 1) ^ 17) (16 * (W + 2)) (M + 2) ?_
  have h1 : W + 2 ≤ 2 * (W + 1) ^ 17 := by
    have : (W + 1) ^ 1 ≤ (W + 1) ^ 17 := Nat.pow_le_pow_right (by omega) (by omega)
    simp only [Nat.pow_one] at this; omega
  have h2 : 16 * (W + 2) ≤ 32 * (W + 1) ^ 17 := by
    have := Nat.mul_le_mul_left 16 h1; rw [← Nat.mul_assoc] at this; exact this
  exact Nat.mul_le_mul_left 2 (Nat.le_trans h2 (Nat.mul_le_mul_right _ (by omega)))

/-- Associativity of `mulVecW` in Frege:
`Γ ⊢ mulVecW (mulVecW A B) C = mulVecW A (mulVecW B C)`. -/
theorem frege_mulVecW_assoc {W M : Nat} {Γ : BForm} {A B C : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M) (_hM : 1 ≤ M) :
    FVecEq Γ (mulVecW (mulVecW A B) C) (mulVecW A (mulVecW B C))
      (16 * (W + 16) ^ 6 * ringStep W (mulSz W (addSz W M))) := by
  let M1 := mulSz W M
  let M2 := 2 * M1 + 2
  let M3 := mulSz W (addSz W M)
  have hM_M1 : M ≤ M1 := (le_mulSz W M).1
  have hM1_M2 : M1 ≤ M2 := by dsimp only [M2]; omega
  have hM1_M3 : M1 ≤ M3 := mulSz_mono (le_addSz W M).1
  have hM_M3 : M ≤ M3 := Nat.le_trans hM_M1 hM1_M3
  have hM2_M3 : M2 ≤ addSz W M3 := by
    have ha : M2 ≤ addSz W M1 := by
      dsimp only [M2, addSz]
      have : 32 * (M1 + 2) ≤ 16 * (W + 2) * (M1 + 2) := Nat.mul_le_mul_right _ (by omega); omega
    exact Nat.le_trans ha (addSz_mono hM1_M3)
  have hAB : (mulVecW A B).maxSz M1 := maxSz_mulVecW_simple hA hB
  have hBC : (mulVecW B C).maxSz M1 := maxSz_mulVecW_simple hB hC
  have hA1 : A.maxSz M1 := maxSz_mono hA hM_M1
  have hB1 : B.maxSz M1 := maxSz_mono hB hM_M1
  have hC1 : C.maxSz M1 := maxSz_mono hC hM_M1
  -- Key row identity by case-split on `C j`: `mulRowW (mulVecW A B) C j = mulVecW (mulRowW B C j) A`.
  have hrow_eq : ∀ j : Fin W,
      FVecEq Γ (mulRowW (mulVecW A B) C j) (mulVecW (mulRowW B C j) A)
        (8 * (W + 16) ^ 3 * ringStep W M3) := by
    intro j
    let M2' := addSz W M1
    have hM1_M2' : M1 ≤ M2' := (le_addSz W M1).1
    have hM2_M2' : M2 ≤ M2' := by
      dsimp only [M2, M2', addSz]
      have : 32 * (M1 + 2) ≤ 16 * (W + 2) * (M1 + 2) := Nat.mul_le_mul_right _ (by omega); omega
    have hΓt : (BForm.and Γ (C j)).bSize ≤ M2' := by
      have ha := hΓ; have hb := hC j; have hc : 2 * M + 1 ≤ M2' := by
        have := (le_addSz W M1).1; dsimp only [M2']; omega
      dsimp only [BForm.bSize]; omega
    have hΓf : (BForm.and Γ (.neg (C j))).bSize ≤ M2' := by
      have ha := hΓ; have hb := hC j; have hc : 2 * M + 2 ≤ M2' := by
        have := (le_addSz W M1).1; dsimp only [M2']; omega
      dsimp only [BForm.bSize]; omega
    have hrowT : ∀ (X : BVec W), X.maxSz M1 →
        FVecEq (.and Γ (C j)) (mulRowW X C j) (shiftLVec X j.val) (ruleCost M2') := by
      intro X hX i; dsimp only [mulRowW, shiftLVec]
      if hij : j.val ≤ i.val then
        simp only [hij, ↓reduceDIte]
        have hx := hX ⟨i.val - j.val, by omega⟩; have hc := hC1 j
        let σ : Nat → BForm := fun | 0 => Γ | 1 => C j | 2 => X ⟨i.val - j.val, by omega⟩ | _ => .bot
        let T : BForm := .imp (.and (.var 0) (.var 1)) (BForm.iff (.and (.var 2) (.var 1)) (.var 2))
        have ht : FProves (.imp (.and Γ (C j)) (BForm.iff (.and (X ⟨i.val - j.val, by omega⟩) (C j))
            (X ⟨i.val - j.val, by omega⟩))) (10 ^ 10 * (M2' + 1)) :=
          fproves_of_small_taut 3 M2' σ T (by decide) (by decide)
            (fun idx hidx => by
              match idx with
              | 0 => exact Nat.le_trans hΓ (Nat.le_trans hM_M1 hM1_M2')
              | 1 => exact Nat.le_trans hc hM1_M2'
              | 2 => exact Nat.le_trans hx hM1_M2'
              | _ + 3 => omega)
            (varsLt_of_bool T (by decide))
            (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)
        exact ht.mono (by dsimp only [ruleCost]; omega)
      else
        simp only [hij, ↓reduceDIte]
        exact (fderives_iff_refl _ .bot).mono (by have := hΓt; dsimp only [ruleCost, BForm.bSize] at this ⊢; omega)
    have hrowF : ∀ (X : BVec W), X.maxSz M1 →
        FVecEq (.and Γ (.neg (C j))) (mulRowW X C j) (zeroVec W) (ruleCost M2') := by
      intro X hX i; dsimp only [mulRowW, zeroVec]
      if hij : j.val ≤ i.val then
        simp only [hij, ↓reduceDIte]
        have hx := hX ⟨i.val - j.val, by omega⟩; have hc := hC1 j
        let σ : Nat → BForm := fun | 0 => Γ | 1 => C j | 2 => X ⟨i.val - j.val, by omega⟩ | _ => .bot
        let T : BForm := .imp (.and (.var 0) (.neg (.var 1))) (BForm.iff (.and (.var 2) (.var 1)) .bot)
        have ht : FProves (.imp (.and Γ (.neg (C j))) (BForm.iff (.and (X ⟨i.val - j.val, by omega⟩) (C j))
            .bot)) (10 ^ 10 * (M2' + 1)) :=
          fproves_of_small_taut 3 M2' σ T (by decide) (by decide)
            (fun idx hidx => by
              match idx with
              | 0 => exact Nat.le_trans hΓ (Nat.le_trans hM_M1 hM1_M2')
              | 1 => exact Nat.le_trans hc hM1_M2'
              | 2 => exact Nat.le_trans hx hM1_M2'
              | _ + 3 => omega)
            (varsLt_of_bool T (by decide))
            (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)
        exact ht.mono (by dsimp only [ruleCost]; omega)
      else
        simp only [hij, ↓reduceDIte]
        exact (fderives_iff_refl _ .bot).mono (by have := hΓf; dsimp only [ruleCost, BForm.bSize] at this ⊢; omega)
    let M4 := mulSz W M2'
    have hM2'_M4 : M2' ≤ M4 := (le_mulSz W M2').1
    have hM2'_ge1 : 1 ≤ M2' := (le_addSz W M1).2
    have hM4_ge1 : 1 ≤ M4 := (le_mulSz W M2').2.2
    have hA2' : A.maxSz M2' := maxSz_mono hA1 hM1_M2'
    have hB2' : B.maxSz M2' := maxSz_mono hB1 hM1_M2'
    have hAB2' : (mulVecW A B).maxSz M2' := maxSz_mono hAB hM1_M2'
    have hZ2' : (zeroVec W).maxSz M2' := maxSz_mono (maxSz_zeroVec W) hM2'_ge1
    have hRowB2' : (mulRowW B C j).maxSz M2' :=
      maxSz_mono (maxSz_mulRowW hB1 hC1 j) (Nat.le_trans (by dsimp only [M2]; omega) hM2_M2')
    have hRowAB4 : (mulRowW (mulVecW A B) C j).maxSz M4 :=
      maxSz_mono (maxSz_mulRowW hAB hC1 j) (Nat.le_trans (by dsimp only [M2]; omega) (Nat.le_trans hM2_M2' hM2'_M4))
    have hShB2' : (shiftLVec B j.val).maxSz M2' := maxSz_shiftLVec hB2' hM2'_ge1 j.val
    -- True branch: `mulRowW (A*B) C j = shiftLVec (A*B) j = shiftLVec (B*A) j = (shiftLVec B j)*A = (mulRowW B C j)*A`.
    have ht1 := hrowT (mulVecW A B) hAB
    have ht2 := frege_shiftLVec_cong hΓt (frege_mulVecW_comm hΓt hA2' hB2' hM2'_ge1) j.val
    have ht3 := fveceq_symm (M := M4) (Nat.le_trans hΓt hM2'_M4)
      (maxSz_mulVecW_simple hShB2' hA2')
      (maxSz_shiftLVec (maxSz_mulVecW_simple hB2' hA2') hM4_ge1 j.val)
      (frege_mulVecW_shiftL hΓt hB2' hA2' hM2'_ge1 j.val)
    have ht4 := frege_mulVecW_cong hΓt hShB2' hRowB2' hA2' hA2' hM2'_ge1
      (fveceq_symm hΓt hRowB2' hShB2' (hrowT B hB1)) (fveceq_refl _ A hΓt hA2')
    have hbt1 := fveceq_trans (M := M4) (Nat.le_trans hΓt hM2'_M4) hRowAB4
      (maxSz_shiftLVec (maxSz_mono hAB2' hM2'_M4) hM4_ge1 j.val)
      (maxSz_shiftLVec (maxSz_mulVecW_simple hB2' hA2') hM4_ge1 j.val) ht1 ht2
    have hbt2 := fveceq_trans (M := M4) (Nat.le_trans hΓt hM2'_M4) hRowAB4
      (maxSz_shiftLVec (maxSz_mulVecW_simple hB2' hA2') hM4_ge1 j.val)
      (maxSz_mulVecW_simple hShB2' hA2') hbt1 ht3
    have hbranchT := fveceq_trans (M := M4) (Nat.le_trans hΓt hM2'_M4) hRowAB4
      (maxSz_mulVecW_simple hShB2' hA2') (maxSz_mulVecW_simple hRowB2' hA2') hbt2 ht4
    -- False branch: `mulRowW (A*B) C j = 0 = 0 * A = (mulRowW B C j) * A`.
    have hf1 := hrowF (mulVecW A B) hAB
    have hf2 := fveceq_symm (M := M4) (Nat.le_trans hΓf hM2'_M4)
      (maxSz_mulVecW_simple hZ2' hA2') (maxSz_mono hZ2' hM2'_M4)
      (frege_mulVecW_zeroL hΓf hA2' hM2'_ge1)
    have hf3 := frege_mulVecW_cong hΓf hZ2' hRowB2' hA2' hA2' hM2'_ge1
      (fveceq_symm hΓf hRowB2' hZ2' (hrowF B hB1)) (fveceq_refl _ A hΓf hA2')
    have hbf1 := fveceq_trans (M := M4) (Nat.le_trans hΓf hM2'_M4) hRowAB4
      (maxSz_mono hZ2' hM2'_M4) (maxSz_mulVecW_simple hZ2' hA2') hf1 hf2
    have hbranchF := fveceq_trans (M := M4) (Nat.le_trans hΓf hM2'_M4) hRowAB4
      (maxSz_mulVecW_simple hZ2' hA2') (maxSz_mulVecW_simple hRowB2' hA2') hbf1 hf3
    have hcs := fveceq_caseSplit (M := M4) (Nat.le_trans hΓ (Nat.le_trans hM_M1 (Nat.le_trans hM1_M2' hM2'_M4)))
      (maxSz_mono hC1 (Nat.le_trans hM1_M2' hM2'_M4) j) hRowAB4 (maxSz_mulVecW_simple hRowB2' hA2')
      hbranchT hbranchF
    refine fveceq_mono hcs ?_
    have hM2'_le_M3 : M2' ≤ addSz W M3 := addSz_mono hM1_M3
    have hM4_le_B0 : M4 ≤ sumBound W W (mulSz W (addSz W (sumBound W W (mulSz W (addSz W M3))))) := by
      have ha : M4 ≤ mulSz W (addSz W M3) := mulSz_mono hM2'_le_M3
      exact Nat.le_trans ha (Nat.le_trans (le_sumBound W W _)
        (Nat.le_trans (le_addSz W _).1 (Nat.le_trans (le_mulSz W _).1 (le_sumBound W W _))))
    have hM2'_B0 : M2' ≤ sumBound W W (mulSz W (addSz W (sumBound W W (mulSz W (addSz W M3))))) :=
      Nat.le_trans hM2'_M4 hM4_le_B0
    have hpos : 1 ≤ 1000 * (W + 16) ^ 8 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    have hM2'_M3_direct : M2' ≤ M3 := addSz_mulSz_le_mulSz_addSz W M
    have hr2' : ringStep W M2' ≤ ringStep W M3 := ringStep_mono hM2'_M3_direct
    have hm2' : mulStep W M2' ≤ ringStep W M3 := by
      dsimp only [ringStep]
      exact Nat.le_trans (mulStep_mono hM2'_B0)
        (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_mul_of_pos_left _ hpos))
    have hrc2' : ruleCost M2' ≤ ringStep W M3 := by
      dsimp only [ringStep]
      exact Nat.le_trans (ruleCost_le_vecStep W M2').1
        (Nat.le_trans (vecStep_mono (Nat.le_trans hM2'_B0 (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1)))
          (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ hpos)))
    have hrc4 : ruleCost M4 ≤ ringStep W M3 := by
      dsimp only [ringStep]
      exact Nat.le_trans (ruleCost_le_vecStep W M4).1
        (Nat.le_trans (vecStep_mono (Nat.le_trans hM4_le_B0 (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1)))
          (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ hpos)))
    have harith : ∀ (r2 r3 m2 c2 c4 : Nat), r2 ≤ r3 → m2 ≤ r3 → c2 ≤ r3 → c4 ≤ r3 →
        (c2 + (r2 + c2) + c4 + (r2 + c4) + c4 + ((W + 4) * (W + 12) ^ 2 * ((c2 + c2) + c2) + m2) + c4) +
        (c2 + (m2 + c4) + c4 + ((W + 4) * (W + 12) ^ 2 * ((c2 + c2) + c2) + m2) + c4) + c4 ≤
        8 * (W + 16) ^ 3 * r3 := by
      intro r2 r3 m2 c2 c4 hr2 hm2 hc2 hc4
      have hp3 : (W + 16) ^ 3 = (W + 16) * (W + 16) ^ 2 := by
        rw [show (3 : Nat) = 2 + 1 from rfl, Nat.pow_succ, Nat.mul_comm]
      have ha : (W + 4) * (W + 12) ^ 2 * (c2 + c2 + c2) ≤ 3 * (W + 16) ^ 3 * r3 := by
        have x1 : (W + 4) * (W + 12) ^ 2 ≤ (W + 16) ^ 3 := by
          rw [hp3]; exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
        calc (W + 4) * (W + 12) ^ 2 * (c2 + c2 + c2)
            ≤ (W + 16) ^ 3 * (3 * r3) := Nat.mul_le_mul x1 (by omega)
          _ = 3 * (W + 16) ^ 3 * r3 := by rw [← Nat.mul_assoc, Nat.mul_comm ((W + 16) ^ 3) 3]
      have hb : 16 * r3 ≤ (W + 16) ^ 3 * r3 :=
        Nat.mul_le_mul_right r3 (Nat.le_trans (by decide : 16 ≤ 16 ^ 3) (Nat.pow_le_pow_left (by omega) 3))
      have hc : 3 * (W + 16) ^ 3 * r3 + 3 * (W + 16) ^ 3 * r3 + (W + 16) ^ 3 * r3 ≤
          8 * (W + 16) ^ 3 * r3 := by
        conv => lhs; rhs; rw [← Nat.one_mul ((W + 16) ^ 3)]
        rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
        exact Nat.mul_le_mul_right r3 (Nat.mul_le_mul_right _ (by omega))
      omega
    exact harith (ringStep W M2') (ringStep W M3) (mulStep W M2') (ruleCost M2') (ruleCost M4)
      hr2' hm2' hrc2' hrc4
  -- Sum over all `W` rows and apply `frege_mulVecW_sumVecsW_left` + `frege_mulVecW_comm`!
  have hRowM3 : ∀ X ∈ mulRowsW (mulVecW A B) C, X.maxSz (addSz W M3) := by
    intro X hX; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hX
    exact maxSz_mono (maxSz_mulRowW hAB hC1 j) (Nat.le_trans (by dsimp only [M2]; omega) hM2_M3)
  have hRowsB_M3 : ∀ X ∈ mulRowsW B C, X.maxSz M3 := by
    intro X hX; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hX
    have ha : 2 * M + 1 ≤ addSz W M := by
      dsimp only [addSz]
      have : 32 * (M + 2) ≤ 16 * (W + 2) * (M + 2) := Nat.mul_le_mul_right _ (by omega); omega
    exact maxSz_mono (maxSz_mulRowW hB hC j) (Nat.le_trans ha (le_mulSz W (addSz W M)).1)
  have hMapM3 : ∀ X ∈ (mulRowsW B C).map (fun X => mulVecW X A), X.maxSz (mulSz W M3) := by
    intro X hX; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
    exact maxSz_mulVecW_simple (hRowsB_M3 Y hY) (maxSz_mono hA hM_M3)
  have hM3_aM3 : M3 ≤ addSz W M3 := (le_addSz W M3).1
  have haM3_mM3 : addSz W M3 ≤ mulSz W M3 := (le_mulSz W M3).2.1
  have hM3_mM3 : M3 ≤ mulSz W M3 := Nat.le_trans hM3_aM3 haM3_mM3
  have hRowM4 : ∀ X ∈ mulRowsW (mulVecW A B) C, X.maxSz (mulSz W M3) :=
    fun X hX => maxSz_mono (hRowM3 X hX) haM3_mM3
  have hlen12 : (mulRowsW (mulVecW A B) C).length = ((mulRowsW B C).map (fun X => mulVecW X A)).length := by
    simp [mulRowsW]
  have hstep1 := frege_sumVecsW_cong (M := mulSz W M3) (le_mulSz W M3).2.2
    (Nat.le_trans hΓ (Nat.le_trans hM_M3 hM3_mM3))
    (mulRowsW (mulVecW A B) C) ((mulRowsW B C).map (fun X => mulVecW X A)) hlen12 hRowM4 hMapM3
    (fun idx h1' h2' => by
      have hidxW : idx < W := by simp [mulRowsW] at h1'; exact h1'
      have hg1 : (mulRowsW (mulVecW A B) C)[idx]'h1' = mulRowW (mulVecW A B) C ⟨idx, hidxW⟩ := by
        simp only [mulRowsW, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      have hg2 : ((mulRowsW B C).map (fun X => mulVecW X A))[idx]'h2' =
          mulVecW (mulRowW B C ⟨idx, hidxW⟩) A := by
        simp only [mulRowsW, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      rw [hg1, hg2]; exact hrow_eq ⟨idx, hidxW⟩)
  have hlenA : (mulRowsW (mulVecW A B) C).length = W := by simp [mulRowsW]
  have hlenB : (mulRowsW B C).length = W := by simp [mulRowsW]
  rw [hlenA] at hstep1
  have hstep2_raw := frege_mulVecW_sumVecsW_left (M := M3) (le_mulSz W _).2.2 (Nat.le_trans hΓ hM_M3)
    (mulRowsW B C) A hRowsB_M3 (maxSz_mono hA hM_M3)
  rw [hlenB] at hstep2_raw
  have hstep3 := frege_mulVecW_comm (M := M3) (Nat.le_trans hΓ hM_M3)
    (maxSz_mono hBC hM1_M3) (maxSz_mono hA hM_M3) (le_mulSz W _).2.2
  let B0 := sumBound W W (mulSz W (addSz W (sumBound W W (mulSz W (addSz W M3)))))
  have hmM3_B0 : mulSz W M3 ≤ B0 := by
    have ha : mulSz W M3 ≤ mulSz W (addSz W M3) := mulSz_mono hM3_aM3
    exact Nat.le_trans ha (Nat.le_trans (le_sumBound W W _)
      (Nat.le_trans (le_addSz W _).1 (Nat.le_trans (le_mulSz W _).1 (le_sumBound W W _))))
  have hSBmM3_B0 : sumBound W W (mulSz W M3) ≤ B0 := by
    have ha : mulSz W M3 ≤ mulSz W (addSz W M3) := mulSz_mono hM3_aM3
    exact Nat.le_trans (sumBound_mono (Nat.le_refl W) ha)
      (Nat.le_trans (le_addSz W _).1 (Nat.le_trans (le_mulSz W _).1 (le_sumBound W W _)))
  have hΓB0 : Γ.bSize ≤ B0 := Nat.le_trans hΓ (Nat.le_trans hM_M3 (Nat.le_trans hM3_mM3 hmM3_B0))
  have hL1 : (mulVecW (mulVecW A B) C).maxSz B0 :=
    maxSz_mono (maxSz_sumVecsW_le_sumBound (le_mulSz W M3).2.2 (by omega) hRowM4) hSBmM3_B0
  have hL2 : (sumVecsW ((mulRowsW B C).map (fun X => mulVecW X A))).maxSz B0 :=
    maxSz_mono (maxSz_sumVecsW_le_sumBound (le_mulSz W M3).2.2 (by rw [List.length_map]; omega) hMapM3) hSBmM3_B0
  have hL3 : (mulVecW (mulVecW B C) A).maxSz B0 :=
    maxSz_mono (maxSz_mulVecW_simple (maxSz_mono hBC hM1_M3) (maxSz_mono hA hM_M3)) hmM3_B0
  have hL4 : (mulVecW A (mulVecW B C)).maxSz B0 :=
    maxSz_mono (maxSz_mulVecW_simple (maxSz_mono hA hM_M3) (maxSz_mono hBC hM1_M3)) hmM3_B0
  have hstep2 := fveceq_symm hΓB0 hL3 hL2 hstep2_raw
  have t1 := fveceq_trans hΓB0 hL1 hL2 hL3 hstep1 hstep2
  have t2 := fveceq_trans hΓB0 hL1 hL3 hL4 t1 hstep3
  refine fveceq_mono t2 ?_
  let U := mulStep W B0 + sumMoveCost W W B0 + vecStep W (addSz W (addSz W B0))
  have hR3 : ringStep W M3 = 1000 * (W + 16) ^ 8 * U := rfl
  have hpos : 1 ≤ 1000 * (W + 16) ^ 8 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hmc : sumMoveCost W W (mulSz W M3) ≤ U := by
    have ha : sumMoveCost W W (mulSz W M3) ≤ sumMoveCost W W B0 := by
      dsimp only [sumMoveCost]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add (sumStep_mono (Nat.le_refl W) hmM3_B0)
        (vecStep_mono (addSz_mono (sumBound_mono (Nat.le_refl W) hmM3_B0))))
    exact Nat.le_trans ha (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
  have haSB3 : addSz W (sumBound W W M3) ≤ addSz W (sumBound W W (mulSz W (addSz W M3))) :=
    addSz_mono (sumBound_mono (Nat.le_refl W) (Nat.le_trans hM3_aM3 (le_mulSz W _).1))
  have hmsSB3 : mulStep W (addSz W (sumBound W W M3)) ≤ U :=
    Nat.le_trans (mulStep_mono (Nat.le_trans haSB3 (Nat.le_trans (le_mulSz W _).1 (le_sumBound W W _))))
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hss3 : sumStep W W (mulSz W M3) ≤ U := by
    have ha : sumStep W W (mulSz W M3) ≤ sumMoveCost W W B0 := by
      dsimp only [sumMoveCost]
      exact Nat.le_trans (sumStep_mono (Nat.le_refl W) hmM3_B0)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by omega)))
    exact Nat.le_trans ha (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
  have hv3 : vecStep W (addSz W (addSz W (sumBound W W (mulSz W (addSz W (sumBound W W M3)))))) ≤ U :=
    Nat.le_trans (vecStep_mono (addSz_mono (addSz_mono (sumBound_mono (Nat.le_refl W) (mulSz_mono haSB3)))))
      (Nat.le_add_left _ _)
  have hrcB0 : ruleCost B0 ≤ U :=
    Nat.le_trans (ruleCost_le_vecStep W B0).1
      (Nat.le_trans (vecStep_mono (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1)) (Nat.le_add_left _ _))
  have hU_R3 : U ≤ ringStep W M3 := by rw [hR3]; exact Nat.le_mul_of_pos_left U hpos
  have harith : ∀ (r3 mc ms ss vv rc u : Nat),
      mc ≤ u → ms ≤ u → ss ≤ u → vv ≤ u → rc ≤ u → u ≤ r3 →
      (W + 4) * ((W + 12) ^ 2 * (8 * (W + 16) ^ 3 * r3) + (10 * W + 144) * mc) +
        ((2 * W + 6) * (4 * (W + 16) ^ 4) * (ms + ss + vv) + rc) + rc + r3 + rc ≤
      16 * (W + 16) ^ 6 * r3 := by
    intro r3 mc ms ss vv rc u hmc' hms' hss' hvv' hrc' hur
    have hp2 : (W + 16) ^ 2 = (W + 16) * (W + 16) := Nat.pow_two _
    have hp3 : (W + 16) ^ 3 = (W + 16) * (W + 16) ^ 2 := by
      rw [show (3 : Nat) = 2 + 1 from rfl, Nat.pow_succ, Nat.mul_comm]
    have hp5 : (W + 16) ^ 5 = (W + 16) * (W + 16) ^ 4 := by
      rw [show (5 : Nat) = 4 + 1 from rfl, Nat.pow_succ, Nat.mul_comm]
    have hp6 : (W + 16) ^ 6 = (W + 16) ^ 3 * (W + 16) ^ 3 := by
      rw [← Nat.pow_add]
    have hp36 : (W + 16) ^ 3 ≤ (W + 16) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    have hp56 : (W + 16) ^ 5 ≤ (W + 16) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    have ha : (W + 4) * ((W + 12) ^ 2 * (8 * (W + 16) ^ 3 * r3)) ≤ 8 * (W + 16) ^ 6 * r3 := by
      have x1 : (W + 4) * (W + 12) ^ 2 ≤ (W + 16) ^ 3 := by
        rw [hp3]; exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
      calc (W + 4) * ((W + 12) ^ 2 * (8 * (W + 16) ^ 3 * r3))
          = ((W + 4) * (W + 12) ^ 2) * (8 * (W + 16) ^ 3 * r3) := by rw [← Nat.mul_assoc]
        _ ≤ (W + 16) ^ 3 * (8 * (W + 16) ^ 3 * r3) := Nat.mul_le_mul_right _ x1
        _ = 8 * ((W + 16) ^ 3 * (W + 16) ^ 3) * r3 := by
            rw [← Nat.mul_assoc, Nat.mul_left_comm ((W + 16) ^ 3) 8, Nat.mul_assoc 8]
        _ = 8 * (W + 16) ^ 6 * r3 := by rw [hp6]
    have hb : (W + 4) * ((10 * W + 144) * mc) ≤ (W + 16) ^ 6 * r3 := by
      have x1 : 10 * W + 144 ≤ 10 * (W + 16) ^ 2 := by
        rw [hp2]; have := Nat.le_mul_of_pos_right (W + 16) (show 0 < W + 16 by omega); omega
      have x2 : (W + 4) * (10 * (W + 16) ^ 2) ≤ 10 * (W + 16) ^ 3 := by
        calc (W + 4) * (10 * (W + 16) ^ 2)
            ≤ (W + 16) * (10 * (W + 16) ^ 2) := Nat.mul_le_mul_right _ (by omega)
          _ = 10 * ((W + 16) * (W + 16) ^ 2) := Nat.mul_left_comm ..
          _ = 10 * (W + 16) ^ 3 := by rw [hp3]
      have x3 : 10 * (W + 16) ^ 3 ≤ (W + 16) ^ 6 := by
        rw [hp6]; exact Nat.mul_le_mul_right _
          (Nat.le_trans (by decide : 10 ≤ 16 ^ 3) (Nat.pow_le_pow_left (by omega) 3))
      calc (W + 4) * ((10 * W + 144) * mc)
          = (W + 4) * (10 * W + 144) * mc := by rw [Nat.mul_assoc]
        _ ≤ (W + 4) * (10 * (W + 16) ^ 2) * r3 := Nat.mul_le_mul (Nat.mul_le_mul_left _ x1) (by omega)
        _ ≤ (W + 16) ^ 6 * r3 := Nat.mul_le_mul_right r3 (Nat.le_trans x2 x3)
    have hc : (2 * W + 6) * (4 * (W + 16) ^ 4) * (ms + ss + vv) ≤ 2 * (W + 16) ^ 6 * r3 := by
      have x1 : (2 * W + 6) * (4 * (W + 16) ^ 4) ≤ 8 * (W + 16) ^ 5 := by
        calc (2 * W + 6) * (4 * (W + 16) ^ 4)
            ≤ (2 * (W + 16)) * (4 * (W + 16) ^ 4) := Nat.mul_le_mul_right _ (by omega)
          _ = 8 * ((W + 16) * (W + 16) ^ 4) := by
              rw [Nat.mul_assoc 2, Nat.mul_left_comm (W + 16) 4, ← Nat.mul_assoc 2 4]
          _ = 8 * (W + 16) ^ 5 := by rw [hp5]
      have x2 : 24 * (W + 16) ^ 5 ≤ 2 * (W + 16) ^ 6 := by
        rw [show (6 : Nat) = 5 + 1 from rfl, Nat.pow_succ _ 5, Nat.mul_comm ((W + 16) ^ 5), ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right ((W + 16) ^ 5) (by omega)
      calc (2 * W + 6) * (4 * (W + 16) ^ 4) * (ms + ss + vv)
          ≤ (8 * (W + 16) ^ 5) * (3 * r3) := Nat.mul_le_mul x1 (by omega)
        _ = 24 * (W + 16) ^ 5 * r3 := by
            rw [Nat.mul_assoc 8, Nat.mul_left_comm ((W + 16) ^ 5) 3, ← Nat.mul_assoc 8 3, ← Nat.mul_assoc]
        _ ≤ 2 * (W + 16) ^ 6 * r3 := Nat.mul_le_mul_right r3 x2
    have hd : 4 * r3 ≤ (W + 16) ^ 6 * r3 :=
      Nat.mul_le_mul_right r3 (Nat.le_trans (by decide : 4 ≤ 16 ^ 6) (Nat.pow_le_pow_left (by omega) 6))
    rw [Nat.mul_add (W + 4)]
    have hsum : 8 * (W + 16) ^ 6 * r3 + (W + 16) ^ 6 * r3 + 2 * (W + 16) ^ 6 * r3 + (W + 16) ^ 6 * r3 ≤
        16 * (W + 16) ^ 6 * r3 := by
      have heq : 8 * (W + 16) ^ 6 * r3 + (W + 16) ^ 6 * r3 + 2 * (W + 16) ^ 6 * r3 + (W + 16) ^ 6 * r3 =
          12 * (W + 16) ^ 6 * r3 := by
        conv => lhs; lhs; lhs; rhs; rw [← Nat.one_mul ((W + 16) ^ 6)]
        conv => lhs; rhs; rw [← Nat.one_mul ((W + 16) ^ 6)]
        rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
      rw [heq]; exact Nat.mul_le_mul_right r3 (Nat.mul_le_mul_right _ (by omega))
    omega
  exact harith (ringStep W M3) (sumMoveCost W W (mulSz W M3)) (mulStep W (addSz W (sumBound W W M3)))
    (sumStep W W (mulSz W M3))
    (vecStep W (addSz W (addSz W (sumBound W W (mulSz W (addSz W (sumBound W W M3)))))))
    (ruleCost B0) U hmc hmsSB3 hss3 hv3 hrcB0 hU_R3

/-! ### Section 2: Unsigned Order, Subtraction, `ZeroAbove`, Euclidean Uniqueness, & `FModEq` -/

/-- Uniform-size cost ceiling for `ltVec` / `borrowBit` / `carryBit` / `subVecW` inductions. -/
def orderBound (W M : Nat) : Nat := (W + 1) * (8 * M + 18) + 20

/-- Monotonicity of `orderBound W M` in `M`. -/
theorem orderBound_mono {W M₁ M₂ : Nat} (h : M₁ ≤ M₂) : orderBound W M₁ ≤ orderBound W M₂ := by
  dsimp only [orderBound]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 20

/-- Elementary bounds: `M ≤ orderBound W M`, `carryBound W M ≤ orderBound W M`,
`orderBound W M ≤ addSz W M`. -/
theorem orderBound_bounds (W M : Nat) :
    M ≤ orderBound W M ∧ carryBound W M ≤ orderBound W M ∧ orderBound W M ≤ addSz W M := by
  dsimp only [orderBound, carryBound, addSz]
  have h1 : W * (4 * M + 5) + (8 * M + 18) ≤ (W + 1) * (8 * M + 18) := by
    rw [Nat.add_mul W 1, Nat.one_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left W (by omega)) _
  have h2 : (W + 1) * (8 * M + 18) + 20 ≤ 16 * (W + 2) * (M + 2) := by
    have ha : (W + 1) * (8 * M + 18) ≤ (W + 1) * (16 * (M + 2)) := Nat.mul_le_mul_left _ (by omega)
    have hb : (W + 1) * (16 * (M + 2)) = 16 * (W + 1) * (M + 2) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (W + 1) 16]
    have hc : 16 * (W + 2) * (M + 2) = 16 * (W + 1) * (M + 2) + 16 * (M + 2) := by
      rw [show W + 2 = (W + 1) + 1 by omega, Nat.mul_add 16, Nat.mul_one, Nat.add_mul]
    omega
  exact ⟨by omega, by omega, h2⟩

private theorem bSize_carryBit_le_orderBound {W M : Nat} {A B : BVec W}
    (hA : A.maxSz M) (hB : B.maxSz M) {k : Nat} (hk : k ≤ W) :
    (carryBit A B k).bSize ≤ orderBound W M := by
  have h1 := bSize_carryBit_le hA hB k
  have h2 : k * (4 * M + 5) ≤ W * (4 * M + 5) := Nat.mul_le_mul_right _ hk
  have h3 := (orderBound_bounds W M).2.1
  dsimp only [carryBound] at h3; omega

private theorem bSize_ltVecAux_le_orderBound {W M : Nat} {A B : BVec W}
    (hA : A.maxSz M) (hB : B.maxSz M) {k : Nat} (hk : k ≤ W) :
    (ltVecAux A B k).bSize ≤ orderBound W M :=
  Nat.le_trans (bSize_ltVecAux_le hA hB k) (by
    dsimp only [orderBound]
    have := Nat.mul_le_mul (show k ≤ W + 1 by omega) (show 6 * M + 9 ≤ 8 * M + 18 by omega); omega)

private theorem bSize_borrowBit_le_orderBound {W M : Nat} {A B : BVec W}
    (hA : A.maxSz M) (hB : B.maxSz M) {k : Nat} (hk : k ≤ W) :
    (borrowBit A B k).bSize ≤ orderBound W M :=
  Nat.le_trans (bSize_borrowBit_le hA hB k) (by
    dsimp only [orderBound]
    have := Nat.mul_le_mul (show k ≤ W + 1 by omega) (show 4 * M + 7 ≤ 8 * M + 18 by omega); omega)

private theorem apply1_cost_le {a b c d : Nat} (h : a + c + 25 ≤ d) :
    b + a + c + 25 ≤ b + d := by omega

private theorem apply2_step_le {s1 s2 a k e d : Nat} (h : a + e + 50 ≤ d) :
    s1 + (s2 + k * (s1 + d)) + a + e + 50 ≤ s2 + (k * (s1 + d) + (s1 + d)) := by omega

private theorem apply3_step_le {s1 s2 a k e d : Nat} (h : a + e + 80 ≤ d) :
    s1 + s2 + k * (s1 + s2 + d) + a + e + 80 ≤ k * (s1 + s2 + d) + (s1 + s2 + d) := by omega

private theorem apply2_end_le {s1 s2 a e d : Nat} (h : e + 50 ≤ d) :
    s1 + s2 + a + e + 50 ≤ s1 + s2 + (a + d) := by omega

private theorem add2_le_2mul {s a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) :
    s + a + b ≤ s + 2 * c := by omega

private theorem apply2_cur_le {s1 s2 a b c d : Nat} (ha : a + 50 ≤ d) (hb : b + d ≤ c) :
    s1 + s2 + b + a + 50 ≤ s1 + s2 + c := by omega

private theorem sub_zeroAbove_end_le {s1 s2 a j k e1 e2 e3 e4 d : Nat} (hj : j ≤ k)
    (h : a + e1 + 80 + (e2 + e3 + e4 + 50) ≤ d) :
    s1 + (s2 + k) + (s2 + k + j + e2 + e3 + e4 + 50) + a + e1 + 80 ≤
      2 * s2 + (k + k + k + (s1 + d) + (s1 + d)) := by omega

/-- Ex-falso in Frege: from `Γ ⊢ φ` and `Γ ⊢ ¬ φ`, derive any `ψ`. -/
theorem fderives_exfalso {Γ φ ψ : BForm} {M S₁ S₂ : Nat}
    (hΓ : Γ.bSize ≤ M) (hφ : φ.bSize ≤ M) (hψ : ψ.bSize ≤ M)
    (h1 : FDerives Γ φ S₁) (h2 : FDerives Γ (.neg φ) S₂) :
    FDerives Γ ψ (S₁ + S₂ + ruleCost M) := by
  let σ : Nat → BForm := fun | 0 => φ | 1 => ψ | _ => .bot
  let T : BForm := .imp (.var 0) (.imp (.neg (.var 0)) (.var 1))
  have ht : FProves (.imp φ (.imp (.neg φ) ψ)) (10 ^ 10 * (M + 1)) :=
    fproves_of_small_taut 2 M σ T (by decide) (by decide)
      (fun i hi => by match i with | 0 => exact hφ | 1 => exact hψ | _ + 2 => omega)
      (varsLt_of_bool T (by decide))
      (fun v => by simp only [T, BForm.bEval]; cases v 0 <;> cases v 1 <;> rfl)
  refine (fderives_apply2 ht h1 h2).mono ?_
  dsimp only [ruleCost, BForm.bSize]; omega

/-- Negation introduction in Frege: from `Γ ∧ φ ⊢ ψ` and `Γ ∧ φ ⊢ ¬ ψ`, derive `Γ ⊢ ¬ φ`. -/
theorem fderives_neg_intro {Γ φ ψ : BForm} {M S₁ S₂ : Nat}
    (hΓ : Γ.bSize ≤ M) (hφ : φ.bSize ≤ M) (hψ : ψ.bSize ≤ M)
    (h1 : FDerives (.and Γ φ) ψ S₁) (h2 : FDerives (.and Γ φ) (.neg ψ) S₂) :
    FDerives Γ (.neg φ) (S₁ + S₂ + ruleCost M) := by
  have c1 := fderives_curry h1
  have c2 := fderives_curry h2
  let σ : Nat → BForm := fun | 0 => φ | 1 => ψ | _ => .bot
  let T : BForm := .imp (.imp (.var 0) (.var 1)) (.imp (.imp (.var 0) (.neg (.var 1))) (.neg (.var 0)))
  have ht : FProves (.imp (.imp φ ψ) (.imp (.imp φ (.neg ψ)) (.neg φ))) (10 ^ 10 * (M + 1)) :=
    fproves_of_small_taut 2 M σ T (by decide) (by decide)
      (fun i hi => by match i with | 0 => exact hφ | 1 => exact hψ | _ + 2 => omega)
      (varsLt_of_bool T (by decide))
      (fun v => by simp only [T, BForm.bEval]; cases v 0 <;> cases v 1 <;> rfl)
  refine (fderives_apply2 ht c1 c2).mono ?_
  dsimp only [ruleCost, BForm.bSize]; omega

/-- Derive `Γ ⊢ φ ↔ ⊥` from `Γ ⊢ ¬ φ`. -/
theorem fderives_iff_bot_of_neg {Γ φ : BForm} {M S : Nat}
    (hΓ : Γ.bSize ≤ M) (hφ : φ.bSize ≤ M) (h : FDerives Γ (.neg φ) S) :
    FDerives Γ (φ.iff .bot) (S + ruleCost M) := by
  let σ : Nat → BForm := fun | 0 => φ | _ => .bot
  let T : BForm := .imp (.neg (.var 0)) (BForm.iff (.var 0) .bot)
  have ht : FProves (.imp (.neg φ) (φ.iff .bot)) (10 ^ 10 * (M + 1)) :=
    fproves_of_small_taut 1 M σ T (by decide) (by decide)
      (fun i hi => by match i with | 0 => exact hφ | _ + 1 => omega)
      (varsLt_of_bool T (by decide))
      (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> rfl)
  refine (fderives_apply1 ht h).mono ?_
  dsimp only [ruleCost, BForm.iff, BForm.bSize]; omega

/-- Derive `Γ ⊢ ¬ φ` from `Γ ⊢ φ ↔ ⊥`. -/
theorem fderives_neg_of_iff_bot {Γ φ : BForm} {M S : Nat}
    (hΓ : Γ.bSize ≤ M) (hφ : φ.bSize ≤ M) (h : FDerives Γ (φ.iff .bot) S) :
    FDerives Γ (.neg φ) (S + ruleCost M) := by
  let σ : Nat → BForm := fun | 0 => φ | _ => .bot
  let T : BForm := .imp (BForm.iff (.var 0) .bot) (.neg (.var 0))
  have ht : FProves (.imp (φ.iff .bot) (.neg φ)) (10 ^ 10 * (M + 1)) :=
    fproves_of_small_taut 1 M σ T (by decide) (by decide)
      (fun i hi => by match i with | 0 => exact hφ | _ + 1 => omega)
      (varsLt_of_bool T (by decide))
      (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> rfl)
  refine (fderives_apply1 ht h).mono ?_
  dsimp only [ruleCost, BForm.iff, BForm.bSize]; omega

/-- Propositional zero-prefix certificate: every bit `j ≥ K` of `A` is provably `⊥` under `Γ`. -/
def ZeroAbove {W : Nat} (Γ : BForm) (A : BVec W) (K S : Nat) : Prop :=
  ∀ j : Fin W, K ≤ j.val → FDerives Γ (BForm.iff (A j) .bot) S

/-- Monotonicity of `ZeroAbove` in both bit threshold `K` and Frege proof budget `S`. -/
theorem zeroAbove_mono {W : Nat} {Γ : BForm} {A : BVec W} {K₁ K₂ S₁ S₂ : Nat}
    (h : ZeroAbove Γ A K₁ S₁) (hK : K₁ ≤ K₂) (hS : S₁ ≤ S₂) : ZeroAbove Γ A K₂ S₂ :=
  fun j hj => (h j (Nat.le_trans hK hj)).mono hS

/-- Transfer `ZeroAbove` across `FVecEq`. -/
theorem zeroAbove_of_fveceq {W M S₁ S₂ : Nat} {Γ : BForm} {A B : BVec W} {K : Nat}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hM : 1 ≤ M)
    (heq : FVecEq Γ A B S₁) (hz : ZeroAbove Γ B K S₂) :
    ZeroAbove Γ A K (S₁ + S₂ + ruleCost M) := fun j hj =>
  fderives_iff_trans hΓ (hA j) (hB j) (by dsimp only [BForm.bSize]; omega) (heq j) (hz j hj)

/-- `constVec W n` satisfies `ZeroAbove` at `K` whenever `n < 2 ^ K`. -/
theorem zeroAbove_constVec {W M : Nat} {Γ : BForm} (hΓ : Γ.bSize ≤ M)
    (n K : Nat) (hn : n < 2 ^ K) : ZeroAbove Γ (constVec W n) K (ruleCost M) := fun j hj => by
  dsimp only [constVec]
  have htb : n.testBit j.val = false := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ K ≤ 2 ^ j.val := Nat.pow_le_pow_right (by omega) hj
    rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hn hpow)]; rfl
  simp only [htb, Bool.false_eq_true, ↓reduceIte]
  exact (fderives_iff_refl Γ .bot).mono (by dsimp only [ruleCost, BForm.bSize]; omega)

/-- `zeroVec W` satisfies `ZeroAbove` at `0`. -/
theorem zeroAbove_zeroVec {W M : Nat} {Γ : BForm} (hΓ : Γ.bSize ≤ M) :
    ZeroAbove Γ (zeroVec W) 0 (ruleCost M) := fun _ _ =>
  (fderives_iff_refl Γ .bot).mono (by dsimp only [ruleCost, BForm.bSize]; omega)

/-- If `ZeroAbove Γ A K` and `ZeroAbove Γ B K`, then `carryBit A B r ↔ ⊥` for all `K < r ≤ W`
and `ZeroAbove Γ (addVecW A B) (K + 1)`. -/
theorem frege_zeroAbove_addVecW {W M S₁ S₂ : Nat} {Γ : BForm} {A B : BVec W} {K : Nat}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M)
    (hzA : ZeroAbove Γ A K S₁) (hzB : ZeroAbove Γ B K S₂) :
    (∀ r : Nat, K < r → r ≤ W →
      FDerives Γ (BForm.iff (carryBit A B r) .bot)
        (S₁ + S₂ + ruleCost7 (orderBound W M))) ∧
    ZeroAbove Γ (addVecW A B) (K + 1)
      (2 * (S₁ + S₂) + 2 * ruleCost7 (orderBound W M)) := by
  let Mc := orderBound W M
  have hM_Mc : M ≤ Mc := (orderBound_bounds W M).1
  have hcar : ∀ (r : Nat), K < r → r ≤ W →
      FDerives Γ (BForm.iff (carryBit A B r) .bot) (S₁ + S₂ + ruleCost7 Mc) := by
    intro r hlt hrW
    cases r with
    | zero => exact False.elim (Nat.not_lt_zero _ hlt)
    | succ q =>
        have hltW : q < W := by omega
        dsimp only [carryBit]; simp only [hltW, ↓reduceDIte]
        have hAq := hzA ⟨q, hltW⟩ (show K ≤ q by omega)
        have hBq := hzB ⟨q, hltW⟩ (show K ≤ q by omega)
        have hcq : (carryBit A B q).bSize ≤ Mc := bSize_carryBit_le_orderBound hA hB (by omega)
        let σ : Nat → BForm := fun | 0 => A ⟨q, hltW⟩ | 1 => B ⟨q, hltW⟩ | 2 => carryBit A B q | _ => .bot
        let T : BForm := .imp (BForm.iff (.var 0) .bot) (.imp (BForm.iff (.var 1) .bot)
          (BForm.iff (.or (.and (.var 0) (.var 1)) (.and (.or (.var 0) (.var 1)) (.var 2))) .bot))
        have ht : FProves (.imp (BForm.iff (A ⟨q, hltW⟩) .bot) (.imp (BForm.iff (B ⟨q, hltW⟩) .bot)
            (BForm.iff (.or (.and (A ⟨q, hltW⟩) (B ⟨q, hltW⟩))
              (.and (.or (A ⟨q, hltW⟩) (B ⟨q, hltW⟩)) (carryBit A B q))) .bot)))
            (10 ^ 12 * (Mc + 1)) :=
          fproves_of_taut7 3 Mc σ T (by decide) (by decide)
            (fun i hi => by
              match i with
              | 0 => exact Nat.le_trans (hA _) hM_Mc
              | 1 => exact Nat.le_trans (hB _) hM_Mc
              | 2 => exact hcq
              | _ + 3 => omega)
            (varsLt_of_bool T (by decide))
            (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)
        refine (fderives_apply2 ht hAq hBq).mono ?_
        have ha := hA ⟨q, hltW⟩; have hb := hB ⟨q, hltW⟩
        dsimp only [ruleCost7, BForm.iff, BForm.bSize]; omega
  refine ⟨hcar, fun j hj => ?_⟩
  have hAj := hzA j (by omega)
  have hBj := hzB j (by omega)
  have hcj := hcar j.val (by omega) (Nat.le_of_lt j.isLt)
  have hcSz : (carryBit A B j.val).bSize ≤ Mc := bSize_carryBit_le_orderBound hA hB (Nat.le_of_lt j.isLt)
  dsimp only [addVecW]
  let σ : Nat → BForm := fun | 0 => A j | 1 => B j | 2 => carryBit A B j.val | _ => .bot
  let T : BForm := .imp (BForm.iff (.var 0) .bot) (.imp (BForm.iff (.var 1) .bot)
    (.imp (BForm.iff (.var 2) .bot) (BForm.iff (xor3 (.var 0) (.var 1) (.var 2)) .bot)))
  have ht : FProves (.imp (BForm.iff (A j) .bot) (.imp (BForm.iff (B j) .bot)
      (.imp (BForm.iff (carryBit A B j.val) .bot) (BForm.iff (xor3 (A j) (B j) (carryBit A B j.val)) .bot))))
      (10 ^ 12 * (Mc + 1)) :=
    fproves_of_taut7 3 Mc σ T (by decide) (by decide)
      (fun i hi => by
        match i with
        | 0 => exact Nat.le_trans (hA j) hM_Mc
        | 1 => exact Nat.le_trans (hB j) hM_Mc
        | 2 => exact hcSz
        | _ + 3 => omega)
      (varsLt_of_bool T (by decide))
      (fun v => by
        simp only [T, BForm.bEval, BForm.bEval_iff, bEval_xor3]
        cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)
  refine (fderives_apply3 ht hAj hBj hcj).mono ?_
  have ha := hA j; have hb := hB j; have hx := bSize_xor3 (A j) (B j) (carryBit A B j.val)
  dsimp only [ruleCost7, BForm.iff, BForm.bSize] at hx ⊢; omega

/-- Exact Frege equivalence `ltVecAux A B k ↔ borrowBit A B k` for all `k ≤ W`. -/
theorem frege_ltVecAux_iff_borrowBit {W M : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) :
    ∀ k ≤ W, FDerives Γ (BForm.iff (ltVecAux A B k) (borrowBit A B k))
      ((k + 1) * ruleCost7 (orderBound W M))
  | 0, _ => by
      dsimp only [ltVecAux, borrowBit]
      refine (fderives_iff_refl Γ .bot).mono ?_
      have hM := (orderBound_bounds W M).1
      dsimp only [ruleCost7, BForm.bSize]; omega
  | k + 1, hk => by
      have ih := frege_ltVecAux_iff_borrowBit hΓ hA hB k (by omega)
      have hltW : k < W := by omega
      dsimp only [ltVecAux, borrowBit]; simp only [hltW, ↓reduceDIte]
      let Mc := orderBound W M
      have hM_Mc : M ≤ Mc := (orderBound_bounds W M).1
      have hltSz : (ltVecAux A B k).bSize ≤ Mc := bSize_ltVecAux_le_orderBound hA hB (by omega)
      have hbrSz : (borrowBit A B k).bSize ≤ Mc := bSize_borrowBit_le_orderBound hA hB (by omega)
      let σ : Nat → BForm := fun
        | 0 => A ⟨k, hltW⟩ | 1 => B ⟨k, hltW⟩ | 2 => ltVecAux A B k | 3 => borrowBit A B k | _ => .bot
      let T : BForm := .imp (BForm.iff (.var 2) (.var 3))
        (BForm.iff
          (.or (.and (.neg (.var 0)) (.var 1)) (.and (BForm.iff (.var 0) (.var 1)) (.var 2)))
          (.or (.and (.neg (.var 0)) (.var 1)) (.and (.or (.neg (.var 0)) (.var 1)) (.var 3))))
      have ht : FProves (.imp (BForm.iff (ltVecAux A B k) (borrowBit A B k))
          (BForm.iff
            (.or (.and (.neg (A ⟨k, hltW⟩)) (B ⟨k, hltW⟩))
              (.and (BForm.iff (A ⟨k, hltW⟩) (B ⟨k, hltW⟩)) (ltVecAux A B k)))
            (.or (.and (.neg (A ⟨k, hltW⟩)) (B ⟨k, hltW⟩))
              (.and (.or (.neg (A ⟨k, hltW⟩)) (B ⟨k, hltW⟩)) (borrowBit A B k)))))
          (10 ^ 12 * (Mc + 1)) :=
        fproves_of_taut7 4 Mc σ T (by decide) (by decide)
          (fun i hi => by
            match i with
            | 0 => exact Nat.le_trans (hA _) hM_Mc
            | 1 => exact Nat.le_trans (hB _) hM_Mc
            | 2 => exact hltSz
            | 3 => exact hbrSz
            | _ + 4 => omega)
          (varsLt_of_bool T (by decide))
          (fun v => by
            simp only [T, BForm.bEval, BForm.bEval_iff]
            cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> rfl)
      refine (fderives_apply1 ht ih).mono ?_
      have ha := hA ⟨k, hltW⟩; have hb := hB ⟨k, hltW⟩
      have hrc : 10 ^ 12 * (Mc + 1) + 12 * (Γ.bSize +
          (BForm.iff (ltVecAux A B k) (borrowBit A B k)).bSize +
          (BForm.iff
            (.or (.and (.neg (A ⟨k, hltW⟩)) (B ⟨k, hltW⟩))
              (.and (BForm.iff (A ⟨k, hltW⟩) (B ⟨k, hltW⟩)) (ltVecAux A B k)))
            (.or (.and (.neg (A ⟨k, hltW⟩)) (B ⟨k, hltW⟩))
              (.and (.or (.neg (A ⟨k, hltW⟩)) (B ⟨k, hltW⟩)) (borrowBit A B k)))).bSize) + 25 ≤
          ruleCost7 Mc := by
        dsimp only [ruleCost7, BForm.iff, BForm.bSize]; omega
      rw [Nat.add_mul (k + 1) 1, Nat.one_mul]
      exact apply1_cost_le hrc

/-- Exact Frege equivalence `ltVecAux (addVecW A B) A k ↔ carryBit A B k` for all `k ≤ W`. -/
theorem frege_ltVecAux_add_iff_carryBit {W M : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) :
    ∀ k ≤ W, FDerives Γ (BForm.iff (ltVecAux (addVecW A B) A k) (carryBit A B k))
      ((k + 1) * ruleCost7 (orderBound W (addSz W M)))
  | 0, _ => by
      dsimp only [ltVecAux, carryBit]
      refine (fderives_iff_refl Γ .bot).mono ?_
      have hM := Nat.le_trans (le_addSz W M).1 (orderBound_bounds W (addSz W M)).1
      dsimp only [ruleCost7, BForm.bSize]; omega
  | k + 1, hk => by
      have ih := frege_ltVecAux_add_iff_carryBit hΓ hA hB k (by omega)
      have hltW : k < W := by omega
      dsimp only [ltVecAux, carryBit]; simp only [hltW, ↓reduceDIte]
      let M1 := addSz W M
      let Mc := orderBound W M1
      have hM_M1 : M ≤ M1 := (le_addSz W M).1
      have hM1_Mc : M1 ≤ Mc := (orderBound_bounds W M1).1
      have hM_Mc : M ≤ Mc := Nat.le_trans hM_M1 hM1_Mc
      have hAdd : (addVecW A B).maxSz M1 := maxSz_addVecW_simple hA hB
      have hltSz : (ltVecAux (addVecW A B) A k).bSize ≤ Mc :=
        bSize_ltVecAux_le_orderBound hAdd (maxSz_mono hA hM_M1) (by omega)
      have hcbSz : (carryBit A B k).bSize ≤ Mc :=
        Nat.le_trans (bSize_carryBit_le_orderBound hA hB (by omega)) (orderBound_mono hM_M1)
      let σ : Nat → BForm := fun
        | 0 => A ⟨k, hltW⟩ | 1 => B ⟨k, hltW⟩ | 2 => carryBit A B k
        | 3 => ltVecAux (addVecW A B) A k | _ => .bot
      let T : BForm := .imp (BForm.iff (.var 3) (.var 2))
        (BForm.iff
          (.or (.and (.neg (xor3 (.var 0) (.var 1) (.var 2))) (.var 0))
            (.and (BForm.iff (xor3 (.var 0) (.var 1) (.var 2)) (.var 0)) (.var 3)))
          (.or (.and (.var 0) (.var 1)) (.and (.or (.var 0) (.var 1)) (.var 2))))
      have ht : FProves (.imp (BForm.iff (ltVecAux (addVecW A B) A k) (carryBit A B k))
          (BForm.iff
            (.or (.and (.neg (addVecW A B ⟨k, hltW⟩)) (A ⟨k, hltW⟩))
              (.and (BForm.iff (addVecW A B ⟨k, hltW⟩) (A ⟨k, hltW⟩)) (ltVecAux (addVecW A B) A k)))
            (.or (.and (A ⟨k, hltW⟩) (B ⟨k, hltW⟩))
              (.and (.or (A ⟨k, hltW⟩) (B ⟨k, hltW⟩)) (carryBit A B k)))))
          (10 ^ 12 * (Mc + 1)) :=
        fproves_of_taut7 4 Mc σ T (by decide) (by decide)
          (fun i hi => by
            match i with
            | 0 => exact Nat.le_trans (hA _) hM_Mc
            | 1 => exact Nat.le_trans (hB _) hM_Mc
            | 2 => exact hcbSz
            | 3 => exact hltSz
            | _ + 4 => omega)
          (varsLt_of_bool T (by decide))
          (fun v => by
            simp only [T, BForm.bEval, BForm.bEval_iff, bEval_xor3]
            cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> rfl)
      refine (fderives_apply1 ht ih).mono ?_
      have ha := Nat.le_trans (hA ⟨k, hltW⟩) hM_Mc
      have hb := Nat.le_trans (hB ⟨k, hltW⟩) hM_Mc
      have haddj := Nat.le_trans (hAdd ⟨k, hltW⟩) hM1_Mc
      have hrc : 10 ^ 12 * (Mc + 1) + 12 * (Γ.bSize +
          (BForm.iff (ltVecAux (addVecW A B) A k) (carryBit A B k)).bSize +
          (BForm.iff
            (.or (.and (.neg (addVecW A B ⟨k, hltW⟩)) (A ⟨k, hltW⟩))
              (.and (BForm.iff (addVecW A B ⟨k, hltW⟩) (A ⟨k, hltW⟩)) (ltVecAux (addVecW A B) A k)))
            (.or (.and (A ⟨k, hltW⟩) (B ⟨k, hltW⟩))
              (.and (.or (A ⟨k, hltW⟩) (B ⟨k, hltW⟩)) (carryBit A B k)))).bSize) + 25 ≤
          ruleCost7 Mc := by
        dsimp only [ruleCost7, BForm.iff, BForm.bSize]; omega
      rw [Nat.add_mul (k + 1) 1, Nat.one_mul]
      exact apply1_cost_le hrc

/-- Unconditional subtraction-addition identity in Frege:
`Γ ⊢ addVecW A (subVecW B A) = B` and `Γ ⊢ carryBit A (subVecW B A) k ↔ borrowBit B A k`. -/
theorem frege_subVecW_add {W M : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) :
    (∀ k ≤ W, FDerives Γ (BForm.iff (carryBit A (subVecW B A) k) (borrowBit B A k))
      ((k + 1) * ruleCost7 (orderBound W (addSz W M)))) ∧
    FVecEq Γ (addVecW A (subVecW B A)) B
      ((W + 2) * ruleCost7 (orderBound W (addSz W M))) := by
  let M1 := addSz W M
  let Mc := orderBound W M1
  have hM_M1 : M ≤ M1 := (le_addSz W M).1
  have hM1_Mc : M1 ≤ Mc := (orderBound_bounds W M1).1
  have hM_Mc : M ≤ Mc := Nat.le_trans hM_M1 hM1_Mc
  have hSub : (subVecW B A).maxSz M1 := maxSz_subVecW_simple hB hA
  have hcbSz : ∀ k ≤ W, (carryBit A (subVecW B A) k).bSize ≤ Mc := fun k hk =>
    bSize_carryBit_le_orderBound (maxSz_mono hA hM_M1) hSub hk
  have hbrSz : ∀ k ≤ W, (borrowBit B A k).bSize ≤ Mc := fun k hk =>
    Nat.le_trans (bSize_borrowBit_le_orderBound hB hA hk) (orderBound_mono hM_M1)
  have hcar : ∀ k ≤ W, FDerives Γ (BForm.iff (carryBit A (subVecW B A) k) (borrowBit B A k))
      ((k + 1) * ruleCost7 Mc) := by
    intro k hk
    induction k with
    | zero =>
        dsimp only [carryBit, borrowBit]
        exact (fderives_iff_refl Γ .bot).mono (by dsimp only [ruleCost7, BForm.bSize]; omega)
    | succ r ih =>
        have hrW : r < W := by omega
        have hih := ih (by omega)
        dsimp only [carryBit, borrowBit]; simp only [hrW, ↓reduceDIte]
        let σ : Nat → BForm := fun
          | 0 => B ⟨r, hrW⟩ | 1 => A ⟨r, hrW⟩ | 2 => borrowBit B A r
          | 3 => carryBit A (subVecW B A) r | _ => .bot
        let T : BForm := .imp (BForm.iff (.var 3) (.var 2))
          (BForm.iff
            (.or (.and (.var 1) (xor3 (.var 0) (.var 1) (.var 2)))
              (.and (.or (.var 1) (xor3 (.var 0) (.var 1) (.var 2))) (.var 3)))
            (.or (.and (.neg (.var 0)) (.var 1))
              (.and (.or (.neg (.var 0)) (.var 1)) (.var 2))))
        have ht : FProves (.imp (BForm.iff (carryBit A (subVecW B A) r) (borrowBit B A r))
            (BForm.iff
              (.or (.and (A ⟨r, hrW⟩) (subVecW B A ⟨r, hrW⟩))
                (.and (.or (A ⟨r, hrW⟩) (subVecW B A ⟨r, hrW⟩)) (carryBit A (subVecW B A) r)))
              (.or (.and (.neg (B ⟨r, hrW⟩)) (A ⟨r, hrW⟩))
                (.and (.or (.neg (B ⟨r, hrW⟩)) (A ⟨r, hrW⟩)) (borrowBit B A r)))))
            (10 ^ 12 * (Mc + 1)) :=
          fproves_of_taut7 4 Mc σ T (by decide) (by decide)
            (fun i hi => by
              match i with
              | 0 => exact Nat.le_trans (hB _) hM_Mc
              | 1 => exact Nat.le_trans (hA _) hM_Mc
              | 2 => exact hbrSz r (by omega)
              | 3 => exact hcbSz r (by omega)
              | _ + 4 => omega)
            (varsLt_of_bool T (by decide))
            (fun v => by
              simp only [T, BForm.bEval, BForm.bEval_iff, bEval_xor3]
              cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> rfl)
        refine (fderives_apply1 ht hih).mono ?_
        have ha := Nat.le_trans (hA ⟨r, hrW⟩) hM_Mc
        have hb := Nat.le_trans (hB ⟨r, hrW⟩) hM_Mc
        have hsub := Nat.le_trans (hSub ⟨r, hrW⟩) hM1_Mc
        have hc := hcbSz r (by omega); have hd := hbrSz r (by omega)
        have hrc : 10 ^ 12 * (Mc + 1) + 12 * (Γ.bSize +
            (BForm.iff (carryBit A (subVecW B A) r) (borrowBit B A r)).bSize +
            (BForm.iff
              (.or (.and (A ⟨r, hrW⟩) (subVecW B A ⟨r, hrW⟩))
                (.and (.or (A ⟨r, hrW⟩) (subVecW B A ⟨r, hrW⟩)) (carryBit A (subVecW B A) r)))
              (.or (.and (.neg (B ⟨r, hrW⟩)) (A ⟨r, hrW⟩))
                (.and (.or (.neg (B ⟨r, hrW⟩)) (A ⟨r, hrW⟩)) (borrowBit B A r)))).bSize) + 25 ≤
            ruleCost7 Mc := by
          dsimp only [ruleCost7, BForm.iff, BForm.bSize]; omega
        rw [Nat.add_mul (r + 1) 1, Nat.one_mul]
        exact apply1_cost_le hrc
  refine ⟨hcar, fun j => ?_⟩
  have hcj := hcar j.val (Nat.le_of_lt j.isLt)
  dsimp only [addVecW]
  let σ : Nat → BForm := fun
    | 0 => B j | 1 => A j | 2 => borrowBit B A j.val | 3 => carryBit A (subVecW B A) j.val | _ => .bot
  let T : BForm := .imp (BForm.iff (.var 3) (.var 2))
    (BForm.iff (xor3 (.var 1) (xor3 (.var 0) (.var 1) (.var 2)) (.var 3)) (.var 0))
  have ht : FProves (.imp (BForm.iff (carryBit A (subVecW B A) j.val) (borrowBit B A j.val))
      (BForm.iff (xor3 (A j) (subVecW B A j) (carryBit A (subVecW B A) j.val)) (B j)))
      (10 ^ 12 * (Mc + 1)) :=
    fproves_of_taut7 4 Mc σ T (by decide) (by decide)
      (fun i hi => by
        match i with
        | 0 => exact Nat.le_trans (hB j) hM_Mc
        | 1 => exact Nat.le_trans (hA j) hM_Mc
        | 2 => exact hbrSz j.val (Nat.le_of_lt j.isLt)
        | 3 => exact hcbSz j.val (Nat.le_of_lt j.isLt)
        | _ + 4 => omega)
      (varsLt_of_bool T (by decide))
      (fun v => by
        simp only [T, BForm.bEval, BForm.bEval_iff, bEval_xor3]
        cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> rfl)
  refine (fderives_apply1 ht hcj).mono ?_
  have ha := Nat.le_trans (hA j) hM_Mc
  have hb := Nat.le_trans (hB j) hM_Mc
  have hsub := Nat.le_trans (hSub j) hM1_Mc
  have hc := hcbSz j.val (Nat.le_of_lt j.isLt); have hd := hbrSz j.val (Nat.le_of_lt j.isLt)
  have hx := bSize_xor3 (A j) (subVecW B A j) (carryBit A (subVecW B A) j.val)
  have hrc : 10 ^ 12 * (Mc + 1) + 12 * (Γ.bSize +
      (BForm.iff (carryBit A (subVecW B A) j.val) (borrowBit B A j.val)).bSize +
      (BForm.iff (xor3 (A j) (subVecW B A j) (carryBit A (subVecW B A) j.val)) (B j)).bSize) + 25 ≤
      ruleCost7 Mc := by
    dsimp only [ruleCost7, BForm.iff, BForm.bSize] at hx ⊢; omega
  have hjle : (j.val + 1) * ruleCost7 Mc + ruleCost7 Mc ≤ (W + 2) * ruleCost7 Mc := by
    conv => lhs; rhs; rw [← Nat.one_mul (ruleCost7 Mc)]
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  exact Nat.le_trans (apply1_cost_le hrc) hjle

/-- Congruence of `ltVec` in Frege: `Γ ⊢ A = A' → Γ ⊢ B = B' → Γ ⊢ ltVec A B ↔ ltVec A' B'`. -/
theorem frege_ltVec_cong {W M S₁ S₂ : Nat} {Γ : BForm} {A A' B B' : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hA' : A'.maxSz M)
    (hB : B.maxSz M) (hB' : B'.maxSz M)
    (hAA : FVecEq Γ A A' S₁) (hBB : FVecEq Γ B B' S₂) :
    FDerives Γ (BForm.iff (ltVec A B) (ltVec A' B'))
      ((W + 1) * (S₁ + S₂ + ruleCost7 (orderBound W M))) := by
  let Mc := orderBound W M
  have hM_Mc : M ≤ Mc := (orderBound_bounds W M).1
  have aux : ∀ k ≤ W, FDerives Γ (BForm.iff (ltVecAux A B k) (ltVecAux A' B' k))
      ((k + 1) * (S₁ + S₂ + ruleCost7 Mc)) := by
    intro k hk
    induction k with
    | zero =>
        dsimp only [ltVecAux]
        exact (fderives_iff_refl Γ .bot).mono (by dsimp only [ruleCost7, BForm.bSize]; omega)
    | succ r ih =>
        have hrW : r < W := by omega
        have hih := ih (by omega)
        dsimp only [ltVecAux]; simp only [hrW, ↓reduceDIte]
        have hlt1 : (ltVecAux A B r).bSize ≤ Mc := bSize_ltVecAux_le_orderBound hA hB (by omega)
        have hlt2 : (ltVecAux A' B' r).bSize ≤ Mc := bSize_ltVecAux_le_orderBound hA' hB' (by omega)
        let σ : Nat → BForm := fun
          | 0 => A ⟨r, hrW⟩ | 1 => A' ⟨r, hrW⟩ | 2 => B ⟨r, hrW⟩ | 3 => B' ⟨r, hrW⟩
          | 4 => ltVecAux A B r | 5 => ltVecAux A' B' r | _ => .bot
        let T : BForm := .imp (BForm.iff (.var 0) (.var 1)) (.imp (BForm.iff (.var 2) (.var 3))
          (.imp (BForm.iff (.var 4) (.var 5))
            (BForm.iff
              (.or (.and (.neg (.var 0)) (.var 2)) (.and (BForm.iff (.var 0) (.var 2)) (.var 4)))
              (.or (.and (.neg (.var 1)) (.var 3)) (.and (BForm.iff (.var 1) (.var 3)) (.var 5))))))
        have ht : FProves (.imp (BForm.iff (A ⟨r, hrW⟩) (A' ⟨r, hrW⟩))
            (.imp (BForm.iff (B ⟨r, hrW⟩) (B' ⟨r, hrW⟩))
              (.imp (BForm.iff (ltVecAux A B r) (ltVecAux A' B' r))
                (BForm.iff
                  (.or (.and (.neg (A ⟨r, hrW⟩)) (B ⟨r, hrW⟩))
                    (.and (BForm.iff (A ⟨r, hrW⟩) (B ⟨r, hrW⟩)) (ltVecAux A B r)))
                  (.or (.and (.neg (A' ⟨r, hrW⟩)) (B' ⟨r, hrW⟩))
                    (.and (BForm.iff (A' ⟨r, hrW⟩) (B' ⟨r, hrW⟩)) (ltVecAux A' B' r)))))))
            (10 ^ 12 * (Mc + 1)) :=
          fproves_of_taut7 6 Mc σ T (by decide) (by decide)
            (fun i hi => by
              match i with
              | 0 => exact Nat.le_trans (hA _) hM_Mc | 1 => exact Nat.le_trans (hA' _) hM_Mc
              | 2 => exact Nat.le_trans (hB _) hM_Mc | 3 => exact Nat.le_trans (hB' _) hM_Mc
              | 4 => exact hlt1 | 5 => exact hlt2 | _ + 6 => omega)
            (varsLt_of_bool T (by decide))
            (fun v => by
              simp only [T, BForm.bEval, BForm.bEval_iff]
              cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> cases v 4 <;> cases v 5 <;> rfl)
        refine (fderives_apply3 ht (hAA ⟨r, hrW⟩) (hBB ⟨r, hrW⟩) hih).mono ?_
        have ha1 := Nat.le_trans (hA ⟨r, hrW⟩) hM_Mc; have ha2 := Nat.le_trans (hA' ⟨r, hrW⟩) hM_Mc
        have hb1 := Nat.le_trans (hB ⟨r, hrW⟩) hM_Mc; have hb2 := Nat.le_trans (hB' ⟨r, hrW⟩) hM_Mc
        have hrc : 10 ^ 12 * (Mc + 1) + 30 * (Γ.bSize +
            (BForm.iff (A ⟨r, hrW⟩) (A' ⟨r, hrW⟩)).bSize +
            (BForm.iff (B ⟨r, hrW⟩) (B' ⟨r, hrW⟩)).bSize +
            (BForm.iff (ltVecAux A B r) (ltVecAux A' B' r)).bSize +
            (BForm.iff
              (.or (.and (.neg (A ⟨r, hrW⟩)) (B ⟨r, hrW⟩))
                (.and (BForm.iff (A ⟨r, hrW⟩) (B ⟨r, hrW⟩)) (ltVecAux A B r)))
              (.or (.and (.neg (A' ⟨r, hrW⟩)) (B' ⟨r, hrW⟩))
                (.and (BForm.iff (A' ⟨r, hrW⟩) (B' ⟨r, hrW⟩)) (ltVecAux A' B' r)))).bSize) + 80 ≤
            ruleCost7 Mc := by
          dsimp only [ruleCost7, BForm.iff, BForm.bSize]; omega
        rw [Nat.add_mul (r + 1) 1, Nat.one_mul]
        exact apply3_step_le hrc
  exact aux W (Nat.le_refl W)

/-- Antisymmetry of `ltVec` in Frege: `Γ ⊢ ¬ ltVec A B → Γ ⊢ ¬ ltVec B A → FVecEq Γ A B`. -/
theorem frege_not_lt_not_gt_eq {W M S₁ S₂ : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M)
    (h1 : FDerives Γ (.neg (ltVec A B)) S₁) (h2 : FDerives Γ (.neg (ltVec B A)) S₂) :
    FVecEq Γ A B (S₁ + S₂ + (W + 1) * ruleCost7 (orderBound W M)) := by
  let Mc := orderBound W M
  have hM_Mc : M ≤ Mc := (orderBound_bounds W M).1
  have hltSz : ∀ (X Y : BVec W) (k : Nat), X.maxSz M → Y.maxSz M → k ≤ W →
      (ltVecAux X Y k).bSize ≤ Mc := fun _ _ _ hX hY hk => bSize_ltVecAux_le_orderBound hX hY hk
  -- Backward induction on `d ≤ W` (`k = W - d`): derive `¬ ltVecAux A B k ∧ ¬ ltVecAux B A k`.
  have aux : ∀ d ≤ W,
      FDerives Γ (.and (.neg (ltVecAux A B (W - d))) (.neg (ltVecAux B A (W - d))))
        (S₁ + S₂ + (d + 1) * ruleCost7 Mc) ∧
      (∀ j : Fin W, W - d ≤ j.val → FDerives Γ (BForm.iff (A j) (B j))
        (S₁ + S₂ + (d + 1) * ruleCost7 Mc)) := by
    intro d hd
    induction d with
    | zero =>
        rw [Nat.sub_zero]
        refine ⟨(fderives_andI h1 h2).mono ?_, fun j hj => absurd hj (Nat.not_le_of_gt j.isLt)⟩
        have h1s := hltSz A B W hA hB (Nat.le_refl W)
        have h2s := hltSz B A W hB hA (Nat.le_refl W)
        dsimp only [ltVec, ruleCost7, BForm.bSize] at h1s h2s ⊢; omega
    | succ r ih =>
        obtain ⟨hneg, hbits⟩ := ih (by omega)
        let k := W - (r + 1)
        have hkW : k < W := by dsimp only [k]; omega
        have hk1 : W - r = k + 1 := by dsimp only [k]; omega
        rw [hk1] at hneg hbits
        have hstep_neg : FDerives Γ (.and (.neg (ltVecAux A B k)) (.neg (ltVecAux B A k)))
            (S₁ + S₂ + (r + 1 + 1) * ruleCost7 Mc) := by
          dsimp only [ltVecAux] at hneg; simp only [hkW, ↓reduceDIte] at hneg
          let σ : Nat → BForm := fun
            | 0 => A ⟨k, hkW⟩ | 1 => B ⟨k, hkW⟩ | 2 => ltVecAux A B k | 3 => ltVecAux B A k | _ => .bot
          let T : BForm := .imp
            (.and
              (.neg (.or (.and (.neg (.var 0)) (.var 1)) (.and (BForm.iff (.var 0) (.var 1)) (.var 2))))
              (.neg (.or (.and (.neg (.var 1)) (.var 0)) (.and (BForm.iff (.var 1) (.var 0)) (.var 3)))))
            (.and (.neg (.var 2)) (.neg (.var 3)))
          have ht : FProves (.imp
              (.and
                (.neg (.or (.and (.neg (A ⟨k, hkW⟩)) (B ⟨k, hkW⟩))
                  (.and (BForm.iff (A ⟨k, hkW⟩) (B ⟨k, hkW⟩)) (ltVecAux A B k))))
                (.neg (.or (.and (.neg (B ⟨k, hkW⟩)) (A ⟨k, hkW⟩))
                  (.and (BForm.iff (B ⟨k, hkW⟩) (A ⟨k, hkW⟩)) (ltVecAux B A k)))))
              (.and (.neg (ltVecAux A B k)) (.neg (ltVecAux B A k)))) (10 ^ 12 * (Mc + 1)) :=
            fproves_of_taut7 4 Mc σ T (by decide) (by decide)
              (fun i hi => by
                match i with
                | 0 => exact Nat.le_trans (hA _) hM_Mc | 1 => exact Nat.le_trans (hB _) hM_Mc
                | 2 => exact hltSz A B k hA hB (by omega)
                | 3 => exact hltSz B A k hB hA (by omega) | _ + 4 => omega)
              (varsLt_of_bool T (by decide))
              (fun v => by
                simp only [T, BForm.bEval, BForm.bEval_iff]
                cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> rfl)
          refine (fderives_apply1 ht hneg).mono ?_
          have ha := Nat.le_trans (hA ⟨k, hkW⟩) hM_Mc; have hb := Nat.le_trans (hB ⟨k, hkW⟩) hM_Mc
          have hc := hltSz A B k hA hB (by omega); have hd' := hltSz B A k hB hA (by omega)
          have hrc : 10 ^ 12 * (Mc + 1) + 12 * (Γ.bSize +
              (BForm.and
                (.neg (.or (.and (.neg (A ⟨k, hkW⟩)) (B ⟨k, hkW⟩))
                  (.and (BForm.iff (A ⟨k, hkW⟩) (B ⟨k, hkW⟩)) (ltVecAux A B k))))
                (.neg (.or (.and (.neg (B ⟨k, hkW⟩)) (A ⟨k, hkW⟩))
                  (.and (BForm.iff (B ⟨k, hkW⟩) (A ⟨k, hkW⟩)) (ltVecAux B A k))))).bSize +
              (BForm.and (.neg (ltVecAux A B k)) (.neg (ltVecAux B A k))).bSize) + 25 ≤ ruleCost7 Mc := by
            dsimp only [ruleCost7, BForm.iff, BForm.bSize]; omega
          rw [Nat.add_mul (r + 1) 1, Nat.one_mul, ← Nat.add_assoc]
          exact apply1_cost_le hrc
        have hstep_bit : FDerives Γ (BForm.iff (A ⟨k, hkW⟩) (B ⟨k, hkW⟩))
            (S₁ + S₂ + (r + 1 + 1) * ruleCost7 Mc) := by
          dsimp only [ltVecAux] at hneg; simp only [hkW, ↓reduceDIte] at hneg
          let σ : Nat → BForm := fun
            | 0 => A ⟨k, hkW⟩ | 1 => B ⟨k, hkW⟩ | 2 => ltVecAux A B k | 3 => ltVecAux B A k | _ => .bot
          let T : BForm := .imp
            (.and
              (.neg (.or (.and (.neg (.var 0)) (.var 1)) (.and (BForm.iff (.var 0) (.var 1)) (.var 2))))
              (.neg (.or (.and (.neg (.var 1)) (.var 0)) (.and (BForm.iff (.var 1) (.var 0)) (.var 3)))))
            (BForm.iff (.var 0) (.var 1))
          have ht : FProves (.imp
              (.and
                (.neg (.or (.and (.neg (A ⟨k, hkW⟩)) (B ⟨k, hkW⟩))
                  (.and (BForm.iff (A ⟨k, hkW⟩) (B ⟨k, hkW⟩)) (ltVecAux A B k))))
                (.neg (.or (.and (.neg (B ⟨k, hkW⟩)) (A ⟨k, hkW⟩))
                  (.and (BForm.iff (B ⟨k, hkW⟩) (A ⟨k, hkW⟩)) (ltVecAux B A k)))))
              (BForm.iff (A ⟨k, hkW⟩) (B ⟨k, hkW⟩))) (10 ^ 12 * (Mc + 1)) :=
            fproves_of_taut7 4 Mc σ T (by decide) (by decide)
              (fun i hi => by
                match i with
                | 0 => exact Nat.le_trans (hA _) hM_Mc | 1 => exact Nat.le_trans (hB _) hM_Mc
                | 2 => exact hltSz A B k hA hB (by omega)
                | 3 => exact hltSz B A k hB hA (by omega) | _ + 4 => omega)
              (varsLt_of_bool T (by decide))
              (fun v => by
                simp only [T, BForm.bEval, BForm.bEval_iff]
                cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> rfl)
          refine (fderives_apply1 ht hneg).mono ?_
          have ha := Nat.le_trans (hA ⟨k, hkW⟩) hM_Mc; have hb := Nat.le_trans (hB ⟨k, hkW⟩) hM_Mc
          have hc := hltSz A B k hA hB (by omega); have hd' := hltSz B A k hB hA (by omega)
          have hrc : 10 ^ 12 * (Mc + 1) + 12 * (Γ.bSize +
              (BForm.and
                (.neg (.or (.and (.neg (A ⟨k, hkW⟩)) (B ⟨k, hkW⟩))
                  (.and (BForm.iff (A ⟨k, hkW⟩) (B ⟨k, hkW⟩)) (ltVecAux A B k))))
                (.neg (.or (.and (.neg (B ⟨k, hkW⟩)) (A ⟨k, hkW⟩))
                  (.and (BForm.iff (B ⟨k, hkW⟩) (A ⟨k, hkW⟩)) (ltVecAux B A k))))).bSize +
              (BForm.iff (A ⟨k, hkW⟩) (B ⟨k, hkW⟩)).bSize) + 25 ≤ ruleCost7 Mc := by
            dsimp only [ruleCost7, BForm.iff, BForm.bSize]; omega
          rw [Nat.add_mul (r + 1) 1, Nat.one_mul, ← Nat.add_assoc]
          exact apply1_cost_le hrc
        refine ⟨hstep_neg, fun j hj => ?_⟩
        if hjeq : j.val = k then
          have hfin : j = ⟨k, hkW⟩ := Fin.ext hjeq; rw [hfin]; exact hstep_bit
        else
          exact (hbits j (by omega)).mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  intro j
  have hfull := (aux W (Nat.le_refl W)).2 j (by omega)
  exact hfull

/-- Downward closure of `ZeroAbove` under `≤` (`¬ ltVec B A`): if `ZeroAbove Γ B K` and
`Γ ⊢ ¬ ltVec B A`, then `ZeroAbove Γ A K` and `∀ j ≥ K, borrowBit B A j ↔ ⊥`. -/
theorem frege_zeroAbove_of_le {W M S₁ S₂ : Nat} {Γ : BForm} {A B : BVec W} {K : Nat}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M)
    (hzB : ZeroAbove Γ B K S₁) (hle : FDerives Γ (.neg (ltVec B A)) S₂) :
    ZeroAbove Γ A K (S₂ + (W + 1) * (S₁ + ruleCost7 (orderBound W M))) ∧
    ZeroAbove Γ (subVecW B A) K (2 * S₂ + (3 * W + 5) * (S₁ + ruleCost7 (orderBound W M))) := by
  let Mc := orderBound W M
  have hM_Mc : M ≤ Mc := (orderBound_bounds W M).1
  have hltSz : ∀ k ≤ W, (ltVecAux B A k).bSize ≤ Mc := fun _ hk => bSize_ltVecAux_le_orderBound hB hA hk
  have hbrSz : ∀ k ≤ W, (borrowBit B A k).bSize ≤ Mc := fun _ hk => bSize_borrowBit_le_orderBound hB hA hk
  -- Backward induction on `d ≤ W - K`: `¬ ltVecAux B A (W - d)` and `A j ↔ ⊥` for `W - d ≤ j`.
  have aux : ∀ d ≤ W - K,
      FDerives Γ (.neg (ltVecAux B A (W - d))) (S₂ + (d + 1) * (S₁ + ruleCost7 Mc)) ∧
      (∀ j : Fin W, W - d ≤ j.val →
        FDerives Γ (BForm.iff (A j) .bot) (S₂ + (d + 1) * (S₁ + ruleCost7 Mc))) := by
    intro d hd
    induction d with
    | zero =>
        rw [Nat.sub_zero]
        exact ⟨hle.mono (by omega), fun j hj => absurd hj (Nat.not_le_of_gt j.isLt)⟩
    | succ r ih =>
        obtain ⟨hneg, hbits⟩ := ih (by omega)
        let k := W - (r + 1)
        have hkW : k < W := by dsimp only [k]; omega
        have hkK : K ≤ k := by dsimp only [k]; omega
        have hk1 : W - r = k + 1 := by dsimp only [k]; omega
        rw [hk1] at hneg hbits
        dsimp only [ltVecAux] at hneg; simp only [hkW, ↓reduceDIte] at hneg
        have hBk := hzB ⟨k, hkW⟩ hkK
        let σ : Nat → BForm := fun | 0 => B ⟨k, hkW⟩ | 1 => A ⟨k, hkW⟩ | 2 => ltVecAux B A k | _ => .bot
        let T1 : BForm := .imp (BForm.iff (.var 0) .bot)
          (.imp (.neg (.or (.and (.neg (.var 0)) (.var 1)) (.and (BForm.iff (.var 0) (.var 1)) (.var 2))))
            (BForm.iff (.var 1) .bot))
        let T2 : BForm := .imp (BForm.iff (.var 0) .bot)
          (.imp (.neg (.or (.and (.neg (.var 0)) (.var 1)) (.and (BForm.iff (.var 0) (.var 1)) (.var 2))))
            (.neg (.var 2)))
        have ht1 : FProves (.imp (BForm.iff (B ⟨k, hkW⟩) .bot)
            (.imp (.neg (.or (.and (.neg (B ⟨k, hkW⟩)) (A ⟨k, hkW⟩))
              (.and (BForm.iff (B ⟨k, hkW⟩) (A ⟨k, hkW⟩)) (ltVecAux B A k))))
              (BForm.iff (A ⟨k, hkW⟩) .bot))) (10 ^ 12 * (Mc + 1)) :=
          fproves_of_taut7 3 Mc σ T1 (by decide) (by decide)
            (fun i hi => by
              match i with
              | 0 => exact Nat.le_trans (hB _) hM_Mc | 1 => exact Nat.le_trans (hA _) hM_Mc
              | 2 => exact hltSz k (by omega) | _ + 3 => omega)
            (varsLt_of_bool T1 (by decide))
            (fun v => by simp only [T1, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)
        have ht2 : FProves (.imp (BForm.iff (B ⟨k, hkW⟩) .bot)
            (.imp (.neg (.or (.and (.neg (B ⟨k, hkW⟩)) (A ⟨k, hkW⟩))
              (.and (BForm.iff (B ⟨k, hkW⟩) (A ⟨k, hkW⟩)) (ltVecAux B A k))))
              (.neg (ltVecAux B A k)))) (10 ^ 12 * (Mc + 1)) :=
          fproves_of_taut7 3 Mc σ T2 (by decide) (by decide)
            (fun i hi => by
              match i with
              | 0 => exact Nat.le_trans (hB _) hM_Mc | 1 => exact Nat.le_trans (hA _) hM_Mc
              | 2 => exact hltSz k (by omega) | _ + 3 => omega)
            (varsLt_of_bool T2 (by decide))
            (fun v => by simp only [T2, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)
        have ha := Nat.le_trans (hA ⟨k, hkW⟩) hM_Mc; have hb := Nat.le_trans (hB ⟨k, hkW⟩) hM_Mc
        have hl := hltSz k (by omega)
        have hstepA : FDerives Γ (BForm.iff (A ⟨k, hkW⟩) .bot) (S₂ + (r + 1 + 1) * (S₁ + ruleCost7 Mc)) := by
          refine (fderives_apply2 ht1 hBk hneg).mono ?_
          have hrc : 10 ^ 12 * (Mc + 1) + 20 * (Γ.bSize + (BForm.iff (B ⟨k, hkW⟩) .bot).bSize +
              (BForm.neg (.or (.and (.neg (B ⟨k, hkW⟩)) (A ⟨k, hkW⟩))
                (.and (BForm.iff (B ⟨k, hkW⟩) (A ⟨k, hkW⟩)) (ltVecAux B A k)))).bSize +
              (BForm.iff (A ⟨k, hkW⟩) .bot).bSize) + 50 ≤ ruleCost7 Mc := by
            dsimp only [ruleCost7, BForm.iff, BForm.bSize]; omega
          rw [Nat.add_mul (r + 1) 1, Nat.one_mul]
          exact apply2_step_le hrc
        have hstepN : FDerives Γ (.neg (ltVecAux B A k)) (S₂ + (r + 1 + 1) * (S₁ + ruleCost7 Mc)) := by
          refine (fderives_apply2 ht2 hBk hneg).mono ?_
          have hrc : 10 ^ 12 * (Mc + 1) + 20 * (Γ.bSize + (BForm.iff (B ⟨k, hkW⟩) .bot).bSize +
              (BForm.neg (.or (.and (.neg (B ⟨k, hkW⟩)) (A ⟨k, hkW⟩))
                (.and (BForm.iff (B ⟨k, hkW⟩) (A ⟨k, hkW⟩)) (ltVecAux B A k)))).bSize +
              (BForm.neg (ltVecAux B A k)).bSize) + 50 ≤ ruleCost7 Mc := by
            dsimp only [ruleCost7, BForm.iff, BForm.bSize]; omega
          rw [Nat.add_mul (r + 1) 1, Nat.one_mul]
          exact apply2_step_le hrc
        refine ⟨hstepN, fun j hj => ?_⟩
        if hjeq : j.val = k then
          have hfin : j = ⟨k, hkW⟩ := Fin.ext hjeq; rw [hfin]; exact hstepA
        else
          exact (hbits j (by omega)).mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  have hzA : ZeroAbove Γ A K (S₂ + (W + 1) * (S₁ + ruleCost7 Mc)) := fun j hj => by
    if hKW : K ≤ W then
      have h := (aux (W - K) (Nat.le_refl _)).2 j (by omega)
      exact h.mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
    else
      exact False.elim (hKW (Nat.le_trans hj (Nat.le_of_lt j.isLt)))
  refine ⟨hzA, fun j hj => ?_⟩
  have hAj := hzA j hj
  have hBj := hzB j hj
  have hneg_j : FDerives Γ (.neg (ltVecAux B A j.val)) (S₂ + (W + 1) * (S₁ + ruleCost7 Mc)) := by
    have hd : W - j.val ≤ W - K := by omega
    have h := (aux (W - j.val) hd).1
    have hsub : W - (W - j.val) = j.val := by omega
    rw [hsub] at h
    exact h.mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  have hiff := frege_ltVecAux_iff_borrowBit hΓ hB hA j.val (Nat.le_of_lt j.isLt)
  dsimp only [subVecW]
  let σ : Nat → BForm := fun | 0 => B j | 1 => A j | 2 => ltVecAux B A j.val | 3 => borrowBit B A j.val | _ => .bot
  let T : BForm := .imp (BForm.iff (.var 0) .bot) (.imp (BForm.iff (.var 1) .bot)
    (.imp (.and (.neg (.var 2)) (BForm.iff (.var 2) (.var 3))) (BForm.iff (xor3 (.var 0) (.var 1) (.var 3)) .bot)))
  have ht : FProves (.imp (BForm.iff (B j) .bot) (.imp (BForm.iff (A j) .bot)
      (.imp (.and (.neg (ltVecAux B A j.val)) (BForm.iff (ltVecAux B A j.val) (borrowBit B A j.val)))
        (BForm.iff (xor3 (B j) (A j) (borrowBit B A j.val)) .bot)))) (10 ^ 12 * (Mc + 1)) :=
    fproves_of_taut7 4 Mc σ T (by decide) (by decide)
      (fun i hi => by
        match i with
        | 0 => exact Nat.le_trans (hB j) hM_Mc | 1 => exact Nat.le_trans (hA j) hM_Mc
        | 2 => exact hltSz j.val (Nat.le_of_lt j.isLt) | 3 => exact hbrSz j.val (Nat.le_of_lt j.isLt)
        | _ + 4 => omega)
      (varsLt_of_bool T (by decide))
      (fun v => by
        simp only [T, BForm.bEval, BForm.bEval_iff, bEval_xor3]
        cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> rfl)
  have hand := fderives_andI hneg_j hiff
  refine (fderives_apply3 ht hBj hAj hand).mono ?_
  have ha := Nat.le_trans (hA j) hM_Mc; have hb := Nat.le_trans (hB j) hM_Mc
  have hl := hltSz j.val (Nat.le_of_lt j.isLt); have hr := hbrSz j.val (Nat.le_of_lt j.isLt)
  have hx := bSize_xor3 (B j) (A j) (borrowBit B A j.val)
  have hrc : 10 ^ 12 * (Mc + 1) + 30 * (Γ.bSize + (BForm.iff (B j) .bot).bSize +
      (BForm.iff (A j) .bot).bSize +
      (BForm.and (.neg (ltVecAux B A j.val)) (BForm.iff (ltVecAux B A j.val) (borrowBit B A j.val))).bSize +
      (BForm.iff (xor3 (B j) (A j) (borrowBit B A j.val)) .bot).bSize) + 80 +
      (20 * Γ.bSize + 24 * (BForm.neg (ltVecAux B A j.val)).bSize +
        24 * (BForm.iff (ltVecAux B A j.val) (borrowBit B A j.val)).bSize + 50) ≤ ruleCost7 Mc := by
    dsimp only [ruleCost7, BForm.iff, BForm.bSize] at hx ⊢; omega
  have hjl : (j.val + 1) * ruleCost7 Mc ≤ (W + 1) * (S₁ + ruleCost7 Mc) :=
    Nat.mul_le_mul (by omega) (by omega)
  have htot : (3 * W + 5) * (S₁ + ruleCost7 Mc) =
      (W + 1) * (S₁ + ruleCost7 Mc) + (W + 1) * (S₁ + ruleCost7 Mc) +
        (W + 1) * (S₁ + ruleCost7 Mc) + (S₁ + ruleCost7 Mc) + (S₁ + ruleCost7 Mc) := by
    rw [show 3 * W + 5 = (W + 1) + (W + 1) + (W + 1) + 1 + 1 by omega]
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  change _ ≤ 2 * S₂ + (3 * W + 5) * (S₁ + ruleCost7 Mc)
  rw [htot]
  exact sub_zeroAbove_end_le hjl hrc

/-- Transitivity of `ltVec` in Frege: `Γ ⊢ ltVec A B → Γ ⊢ ltVec B C → Γ ⊢ ltVec A C`. -/
theorem frege_ltVec_trans {W M S₁ S₂ : Nat} {Γ : BForm} {A B C : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M)
    (h1 : FDerives Γ (ltVec A B) S₁) (h2 : FDerives Γ (ltVec B C) S₂) :
    FDerives Γ (ltVec A C) (S₁ + S₂ + (W + 2) * ruleCost7 (orderBound W M)) := by
  let Mc := orderBound W M
  have hM_Mc : M ≤ Mc := (orderBound_bounds W M).1
  have hltSz : ∀ (X Y : BVec W) (k : Nat), X.maxSz M → Y.maxSz M → k ≤ W →
      (ltVecAux X Y k).bSize ≤ Mc := fun _ _ _ hX hY hk => bSize_ltVecAux_le_orderBound hX hY hk
  -- Prove `⊢ ltVecAux A B k → ltVecAux B C k → ltVecAux A C k` by induction on `k ≤ W`.
  have aux : ∀ k ≤ W,
      FProves (.imp (ltVecAux A B k) (.imp (ltVecAux B C k) (ltVecAux A C k)))
        ((k + 1) * ruleCost7 Mc) := by
    intro k hk
    induction k with
    | zero =>
        dsimp only [ltVecAux]
        refine (fproves_of_small_taut 0 1 (fun _ => .bot) (.imp .bot (.imp .bot .bot)) (by decide) (by decide)
          (fun _ hi => False.elim (Nat.not_lt_zero _ hi)) (varsLt_of_bool _ (by decide)) (fun _ => rfl)).mono ?_
        dsimp only [ruleCost7]; omega
    | succ r ih =>
        have hrW : r < W := by omega
        have hih := ih (by omega)
        dsimp only [ltVecAux]; simp only [hrW, ↓reduceDIte]
        let σ : Nat → BForm := fun
          | 0 => A ⟨r, hrW⟩ | 1 => B ⟨r, hrW⟩ | 2 => C ⟨r, hrW⟩
          | 3 => ltVecAux A B r | 4 => ltVecAux B C r | 5 => ltVecAux A C r | _ => .bot
        let T : BForm := .imp (.imp (.var 3) (.imp (.var 4) (.var 5)))
          (.imp
            (.or (.and (.neg (.var 0)) (.var 1)) (.and (BForm.iff (.var 0) (.var 1)) (.var 3)))
            (.imp
              (.or (.and (.neg (.var 1)) (.var 2)) (.and (BForm.iff (.var 1) (.var 2)) (.var 4)))
              (.or (.and (.neg (.var 0)) (.var 2)) (.and (BForm.iff (.var 0) (.var 2)) (.var 5)))))
        have ht : FProves (.imp (.imp (ltVecAux A B r) (.imp (ltVecAux B C r) (ltVecAux A C r)))
            (.imp
              (.or (.and (.neg (A ⟨r, hrW⟩)) (B ⟨r, hrW⟩))
                (.and (BForm.iff (A ⟨r, hrW⟩) (B ⟨r, hrW⟩)) (ltVecAux A B r)))
              (.imp
                (.or (.and (.neg (B ⟨r, hrW⟩)) (C ⟨r, hrW⟩))
                  (.and (BForm.iff (B ⟨r, hrW⟩) (C ⟨r, hrW⟩)) (ltVecAux B C r)))
                (.or (.and (.neg (A ⟨r, hrW⟩)) (C ⟨r, hrW⟩))
                  (.and (BForm.iff (A ⟨r, hrW⟩) (C ⟨r, hrW⟩)) (ltVecAux A C r))))))
            (10 ^ 12 * (Mc + 1)) :=
          fproves_of_taut7 6 Mc σ T (by decide) (by decide)
            (fun i hi => by
              match i with
              | 0 => exact Nat.le_trans (hA _) hM_Mc | 1 => exact Nat.le_trans (hB _) hM_Mc
              | 2 => exact Nat.le_trans (hC _) hM_Mc
              | 3 => exact hltSz A B r hA hB (by omega)
              | 4 => exact hltSz B C r hB hC (by omega)
              | 5 => exact hltSz A C r hA hC (by omega) | _ + 6 => omega)
            (varsLt_of_bool T (by decide))
            (fun v => by
              simp only [T, BForm.bEval, BForm.bEval_iff]
              cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> cases v 4 <;> cases v 5 <;> rfl)
        refine (fproves_mp ht hih).mono ?_
        have ha := Nat.le_trans (hA ⟨r, hrW⟩) hM_Mc; have hb := Nat.le_trans (hB ⟨r, hrW⟩) hM_Mc
        have hc := Nat.le_trans (hC ⟨r, hrW⟩) hM_Mc
        have h1' := hltSz A B r hA hB (by omega); have h2' := hltSz B C r hB hC (by omega)
        have h3' := hltSz A C r hA hC (by omega)
        have hrc : 10 ^ 12 * (Mc + 1) +
            (BForm.imp
              (.or (.and (.neg (A ⟨r, hrW⟩)) (B ⟨r, hrW⟩))
                (.and (BForm.iff (A ⟨r, hrW⟩) (B ⟨r, hrW⟩)) (ltVecAux A B r)))
              (.imp
                (.or (.and (.neg (B ⟨r, hrW⟩)) (C ⟨r, hrW⟩))
                  (.and (BForm.iff (B ⟨r, hrW⟩) (C ⟨r, hrW⟩)) (ltVecAux B C r)))
                (.or (.and (.neg (A ⟨r, hrW⟩)) (C ⟨r, hrW⟩))
                  (.and (BForm.iff (A ⟨r, hrW⟩) (C ⟨r, hrW⟩)) (ltVecAux A C r))))).bSize ≤
            ruleCost7 Mc := by
          dsimp only [ruleCost7, BForm.iff, BForm.bSize]; omega
        rw [Nat.add_mul (r + 1) 1, Nat.one_mul]
        exact (fun a b (h : a + b ≤ ruleCost7 Mc) => by omega) (10 ^ 12 * (Mc + 1)) _ hrc
  refine (fderives_apply2 (aux W (Nat.le_refl W)) h1 h2).mono ?_
  have h1' := hltSz A B W hA hB (Nat.le_refl W)
  have h2' := hltSz B C W hB hC (Nat.le_refl W)
  have h3' := hltSz A C W hA hC (Nat.le_refl W)
  have hrc : 20 * (Γ.bSize + (ltVec A B).bSize + (ltVec B C).bSize + (ltVec A C).bSize) + 50 ≤
      ruleCost7 Mc := by dsimp only [ltVec, ruleCost7, BForm.bSize] at h1' h2' h3' ⊢; omega
  change _ ≤ S₁ + S₂ + (W + 2) * ruleCost7 Mc
  rw [show W + 2 = (W + 1) + 1 by omega, Nat.add_mul (W + 1) 1, Nat.one_mul]
  exact apply2_end_le hrc

/-- Irreflexivity of `ltVec` in Frege: `Γ ⊢ ¬ ltVec A A`. -/
theorem frege_ltVec_irrefl {W M : Nat} {Γ : BForm} {A : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) :
    FDerives Γ (.neg (ltVec A A)) ((W + 1) * ruleCost7 (orderBound W M)) := by
  let Mc := orderBound W M
  have hM_Mc : M ≤ Mc := (orderBound_bounds W M).1
  have aux : ∀ k ≤ W, FDerives Γ (.neg (ltVecAux A A k)) ((k + 1) * ruleCost7 Mc) := by
    intro k hk
    induction k with
    | zero =>
        dsimp only [ltVecAux]
        refine (fderives_weaken Γ (fproves_of_small_taut 0 1 (fun _ => .bot) (.neg .bot) (by decide) (by decide)
          (fun _ hi => False.elim (Nat.not_lt_zero _ hi)) (varsLt_of_bool _ (by decide)) (fun _ => rfl))).mono ?_
        have h1 : Γ.bSize ≤ Mc := Nat.le_trans hΓ hM_Mc
        dsimp only [ruleCost7, substBForm, BForm.bSize]; omega
    | succ r ih =>
        have hrW : r < W := by omega
        have hih := ih (by omega)
        dsimp only [ltVecAux]; simp only [hrW, ↓reduceDIte]
        have hltSz : (ltVecAux A A r).bSize ≤ Mc := bSize_ltVecAux_le_orderBound hA hA (by omega)
        let σ : Nat → BForm := fun | 0 => A ⟨r, hrW⟩ | 1 => ltVecAux A A r | _ => .bot
        let T : BForm := .imp (.neg (.var 1))
          (.neg (.or (.and (.neg (.var 0)) (.var 0)) (.and (BForm.iff (.var 0) (.var 0)) (.var 1))))
        have ht : FProves (.imp (.neg (ltVecAux A A r))
            (.neg (.or (.and (.neg (A ⟨r, hrW⟩)) (A ⟨r, hrW⟩))
              (.and (BForm.iff (A ⟨r, hrW⟩) (A ⟨r, hrW⟩)) (ltVecAux A A r))))) (10 ^ 12 * (Mc + 1)) :=
          fproves_of_taut7 2 Mc σ T (by decide) (by decide)
            (fun i hi => by
              match i with | 0 => exact Nat.le_trans (hA _) hM_Mc | 1 => exact hltSz | _ + 2 => omega)
            (varsLt_of_bool T (by decide))
            (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> rfl)
        refine (fderives_apply1 ht hih).mono ?_
        have ha := Nat.le_trans (hA ⟨r, hrW⟩) hM_Mc
        have hrc : 10 ^ 12 * (Mc + 1) + 12 * (Γ.bSize + (BForm.neg (ltVecAux A A r)).bSize +
            (BForm.neg (.or (.and (.neg (A ⟨r, hrW⟩)) (A ⟨r, hrW⟩))
              (.and (BForm.iff (A ⟨r, hrW⟩) (A ⟨r, hrW⟩)) (ltVecAux A A r)))).bSize) + 25 ≤ ruleCost7 Mc := by
          dsimp only [ruleCost7, BForm.iff, BForm.bSize]; omega
        rw [Nat.add_mul (r + 1) 1, Nat.one_mul]
        exact apply1_cost_le hrc
  exact aux W (Nat.le_refl W)

/-- Single-formula zero-prefix certificate: `eqVec A (prefixVec A K)`. -/
def zeroAboveForm {W : Nat} (A : BVec W) (K : Nat) : BForm :=
  eqVec A (prefixVec A K)

/-- Size bound for `zeroAboveForm A K`. -/
theorem bSize_zeroAboveForm_le {W M : Nat} {A : BVec W} (hA : A.maxSz M) (hM : 1 ≤ M) (K : Nat) :
    (zeroAboveForm A K).bSize ≤ orderBound W M := by
  have h1 := bSize_eqVec_le hA (maxSz_prefixVec hA hM K)
  dsimp only [zeroAboveForm, orderBound]
  have h2 : W * (4 * M + 4) ≤ (W + 1) * (8 * M + 18) := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- Extract `ZeroAbove` from `zeroAboveForm A K`. -/
theorem zeroAbove_of_form {W M S : Nat} {Γ : BForm} {A : BVec W} {K : Nat}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hM : 1 ≤ M)
    (h : FDerives Γ (zeroAboveForm A K) S) :
    ZeroAbove Γ A K (S + (W + 1) * ruleCost (orderBound W M)) := fun j hj => by
  have heq := fveceq_of_eqVec hΓ hA (maxSz_prefixVec hA hM K) h j
  dsimp only [prefixVec] at heq
  have hnot : ¬(j.val < K) := by omega
  simp only [hnot, ↓reduceIte] at heq
  refine heq.mono ?_
  have h1 : 100 * (W * (4 * M + 4) + 4 * M + 6) ≤ ruleCost (orderBound W M) := by
    dsimp only [ruleCost, orderBound]
    have ha : W * (4 * M + 4) ≤ (W + 1) * (8 * M + 18) := Nat.mul_le_mul (by omega) (by omega)
    have hb : 8 * M + 18 ≤ (W + 1) * (8 * M + 18) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h2 : 100 * (W + 1) * (W * (4 * M + 4) + 4 * M + 6) =
      (W + 1) * (100 * (W * (4 * M + 4) + 4 * M + 6)) := by
    rw [Nat.mul_comm 100 (W + 1), Nat.mul_assoc]
  rw [h2]; exact Nat.add_le_add_left (Nat.mul_le_mul_left (W + 1) h1) S

/-- Pack `ZeroAbove` into `zeroAboveForm A K`. -/
theorem form_of_zeroAbove {W M S : Nat} {Γ : BForm} {A : BVec W} {K : Nat}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hM : 1 ≤ M)
    (hz : ZeroAbove Γ A K S) :
    FDerives Γ (zeroAboveForm A K) ((W + 1) * (S + 2 * ruleCost (orderBound W M))) := by
  have hfeq : FVecEq Γ A (prefixVec A K) (S + ruleCost M) := fun j => by
    dsimp only [prefixVec]
    if hlt : j.val < K then
      simp only [hlt, ↓reduceIte]
      have := hA j
      exact (fderives_iff_refl Γ (A j)).mono (by dsimp only [ruleCost]; omega)
    else
      simp only [hlt, ↓reduceIte]
      exact (hz j (by omega)).mono (by omega)
  refine (eqVec_of_fveceq hΓ hA (maxSz_prefixVec hA hM K) hfeq).mono ?_
  refine Nat.mul_le_mul_left (W + 1) ?_
  have hr : ruleCost M ≤ ruleCost (orderBound W M) := ruleCost_mono (orderBound_bounds W M).1
  have h1 : 50 * (M + W * (4 * M + 4) + 4 * M + 5) ≤ ruleCost (orderBound W M) := by
    dsimp only [ruleCost, orderBound]
    have ha : W * (4 * M + 4) ≤ (W + 1) * (8 * M + 18) := Nat.mul_le_mul (by omega) (by omega)
    have hb : 8 * M + 18 ≤ (W + 1) * (8 * M + 18) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  exact add2_le_2mul hr h1

/-- Single-use additive Frege step for `zeroAboveForm`:
`Γ ⊢ zeroAboveForm X K → Γ ⊢ zeroAboveForm Y K → Γ ⊢ zeroAboveForm (addVecW X Y) (K + 1)`
with strictly additive cost `S₁ + S₂ + ...` (no doubling of `S₁` or `S₂`). -/
theorem frege_zeroAboveForm_add {W M S₁ S₂ : Nat} {Γ : BForm} {X Y : BVec W} {K : Nat}
    (hΓ : Γ.bSize ≤ M) (hX : X.maxSz M) (hY : Y.maxSz M) (hM : 1 ≤ M)
    (h1 : FDerives Γ (zeroAboveForm X K) S₁) (h2 : FDerives Γ (zeroAboveForm Y K) S₂) :
    FDerives Γ (zeroAboveForm (addVecW X Y) (K + 1))
      (S₁ + S₂ + 16 * (W + 4) ^ 2 * ruleCost7 (orderBound W (addSz W (addSz W M)))) := by
  let M1 := addSz W M
  let M2 := addSz W M1
  let Mc := orderBound W M2
  have hM_M1 : M ≤ M1 := (le_addSz W M).1
  have hM1_M2 : M1 ≤ M2 := (le_addSz W M1).1
  have hM_M2 : M ≤ M2 := Nat.le_trans hM_M1 hM1_M2
  have hM1_ge1 : 1 ≤ M1 := (le_addSz W M).2
  have hM2_ge1 : 1 ≤ M2 := (le_addSz W M1).2
  have hM2_Mc : M2 ≤ Mc := (orderBound_bounds W M2).1
  have hφX : (zeroAboveForm X K).bSize ≤ M1 :=
    Nat.le_trans (bSize_zeroAboveForm_le hX hM K) (orderBound_bounds W M).2.2
  have hφY : (zeroAboveForm Y K).bSize ≤ M1 :=
    Nat.le_trans (bSize_zeroAboveForm_le hY hM K) (orderBound_bounds W M).2.2
  have hAdd : (addVecW X Y).maxSz M1 := maxSz_addVecW_simple hX hY
  have hφXY : (zeroAboveForm (addVecW X Y) (K + 1)).bSize ≤ M2 :=
    Nat.le_trans (bSize_zeroAboveForm_le hAdd hM1_ge1 (K + 1)) (orderBound_bounds W M1).2.2
  let Γ0 := BForm.and (zeroAboveForm X K) (zeroAboveForm Y K)
  have hΓ0 : Γ0.bSize ≤ M2 := by
    have h2m : 2 * M1 + 1 ≤ M2 := by
      dsimp only [M2, addSz]
      have : 32 * (M1 + 2) ≤ 16 * (W + 2) * (M1 + 2) := Nat.mul_le_mul_right _ (by omega); omega
    dsimp only [Γ0, BForm.bSize]; omega
  have hid := fderives_id Γ0
  have hx0 : FDerives Γ0 (zeroAboveForm X K) (ruleCost M2) := by
    refine (fderives_andEL hid).mono ?_
    dsimp only [ruleCost, Γ0, BForm.bSize] at hΓ0 ⊢; omega
  have hy0 : FDerives Γ0 (zeroAboveForm Y K) (ruleCost M2) := by
    refine (fderives_andER hid).mono ?_
    dsimp only [ruleCost, Γ0, BForm.bSize] at hΓ0 ⊢; omega
  have hzx := zeroAbove_of_form hΓ0 (maxSz_mono hX hM_M2) hM2_ge1 hx0
  have hzy := zeroAbove_of_form hΓ0 (maxSz_mono hY hM_M2) hM2_ge1 hy0
  have hzxy := (frege_zeroAbove_addVecW hΓ0 (maxSz_mono hX hM_M2) (maxSz_mono hY hM_M2) hzx hzy).2
  have hpack := form_of_zeroAbove hΓ0 (maxSz_mono hAdd hM1_M2) hM2_ge1 hzxy
  have hcur := fderives_curry hpack
  have hcur' : FProves (.imp (zeroAboveForm X K) (.imp (zeroAboveForm Y K) (zeroAboveForm (addVecW X Y) (K + 1))))
      (12 * (W + 4) ^ 2 * ruleCost7 Mc) := by
    refine hcur.mono ?_
    have hrc_M2 : ruleCost M2 ≤ ruleCost7 Mc :=
      Nat.le_trans (ruleCost_mono hM2_Mc) (by dsimp only [ruleCost, ruleCost7]; omega)
    have hrc_Mc : ruleCost Mc ≤ ruleCost7 Mc := by dsimp only [ruleCost, ruleCost7]; omega
    have hlin : 3600 * ((zeroAboveForm X K).bSize + (zeroAboveForm Y K).bSize +
        (zeroAboveForm (addVecW X Y) (K + 1)).bSize) + 7100 ≤ ruleCost7 Mc := by
      dsimp only [ruleCost7]; omega
    have harith : ∀ (r2 rm r7 lin : Nat), r2 ≤ r7 → rm ≤ r7 → lin + 7100 ≤ r7 →
        (W + 1) * (2 * ((r2 + (W + 1) * rm) + (r2 + (W + 1) * rm)) + 2 * r7 + 2 * rm) + lin + 7100 ≤
        12 * (W + 4) ^ 2 * r7 := by
      intro r2 rm r7 lin hr2 hrm hlin'
      have hinner : 2 * ((r2 + (W + 1) * rm) + (r2 + (W + 1) * rm)) + 2 * r7 + 2 * rm ≤
          (4 * W + 12) * r7 := by
        have h1' : (W + 1) * rm ≤ (W + 1) * r7 := Nat.mul_le_mul_left _ hrm
        have h2' : 4 * ((W + 1) * r7) + 8 * r7 = (4 * W + 12) * r7 := by
          rw [← Nat.mul_assoc 4, ← Nat.add_mul, show 4 * (W + 1) + 8 = 4 * W + 12 by omega]
        omega
      have hmul : (W + 1) * (2 * ((r2 + (W + 1) * rm) + (r2 + (W + 1) * rm)) + 2 * r7 + 2 * rm) ≤
          (W + 1) * ((4 * W + 12) * r7) := Nat.mul_le_mul_left _ hinner
      have hsq : (W + 1) * (4 * W + 12) + 1 ≤ 12 * (W + 4) ^ 2 := by
        rw [Nat.pow_two]
        have ha : (W + 1) * (4 * W + 12) ≤ (W + 4) * (4 * (W + 4)) := Nat.mul_le_mul (by omega) (by omega)
        have hb : (W + 4) * (4 * (W + 4)) = 4 * ((W + 4) * (W + 4)) := Nat.mul_left_comm ..
        have hc : 1 ≤ (W + 4) * (W + 4) := Nat.mul_pos (by omega) (by omega)
        omega
      have htot : (W + 1) * ((4 * W + 12) * r7) + r7 = ((W + 1) * (4 * W + 12) + 1) * r7 := by
        rw [Nat.add_mul ((W + 1) * (4 * W + 12)) 1 r7, Nat.one_mul, Nat.mul_assoc]
      have hfin := Nat.mul_le_mul_right r7 hsq
      omega
    exact harith (ruleCost M2) (ruleCost Mc) (ruleCost7 Mc) _ hrc_M2 hrc_Mc hlin
  refine (fderives_apply2 hcur' h1 h2).mono ?_
  have hlin : 20 * (Γ.bSize + (zeroAboveForm X K).bSize + (zeroAboveForm Y K).bSize +
      (zeroAboveForm (addVecW X Y) (K + 1)).bSize) + 50 ≤ ruleCost7 Mc := by
    dsimp only [ruleCost7]; omega
  have hle : 12 * (W + 4) ^ 2 * ruleCost7 Mc + ruleCost7 Mc ≤ 16 * (W + 4) ^ 2 * ruleCost7 Mc := by
    have h1' : 1 ≤ (W + 4) ^ 2 := Nat.pow_pos (by omega)
    have h2' : 12 * (W + 4) ^ 2 + 1 ≤ 16 * (W + 4) ^ 2 := by omega
    have h3' := Nat.mul_le_mul_right (ruleCost7 Mc) h2'
    rw [Nat.add_mul, Nat.one_mul] at h3'; omega
  change _ ≤ S₁ + S₂ + 16 * (W + 4) ^ 2 * ruleCost7 Mc
  exact apply2_cur_le hlin hle

private theorem add_rearr_le {x y s z u1 u2 v1 v2 w : Nat}
    (h : z + y + ((u1 + u2) + (v1 + v2)) ≤ w) :
    x + y + s + (z + u1 + u2) + v1 + v2 ≤ s + x + w := by omega

private theorem zeroAboveForm_fveceq_arith {W S₁ S₂ r2 rm l1 l2 l3 l4 : Nat}
    (hr2' : r2 ≤ rm) (hl1' : l1 ≤ rm) (hl2' : l2 ≤ rm) (hl34' : (l3 + 7100) + (l4 + 50) ≤ rm) :
    (W + 1) * (S₁ + l2) + S₂ +
      ((W + 1) * (r2 + (W + 1) * l1 + (r2 + (W + 1) * rm) + r2 + 2 * rm) + l3 + 7100) + l4 + 50 ≤
    S₂ + (W + 1) * S₁ + 12 * (W + 4) ^ 2 * rm := by
  have h100 : (W + 1) * l1 ≤ (W + 1) * rm := Nat.mul_le_mul_left (W + 1) hl1'
  have hin : r2 + (W + 1) * l1 + (r2 + (W + 1) * rm) + r2 + 2 * rm ≤ (2 * W + 7) * rm := by
    have ha : (W + 1) * rm + (W + 1) * rm + 5 * rm = (2 * W + 7) * rm := by
      rw [← Nat.add_mul, ← Nat.add_mul, show (W + 1) + (W + 1) + 5 = 2 * W + 7 by omega]
    omega
  have hmul1 := Nat.mul_le_mul_left (W + 1) hin
  have hmul2 : (W + 1) * (S₁ + l2) ≤ (W + 1) * S₁ + (W + 1) * rm := by
    rw [Nat.mul_add]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hl2') _
  have hsq : (W + 1) * (2 * W + 7) + (W + 1) + 1 ≤ 12 * (W + 4) ^ 2 := by
    rw [Nat.pow_two]
    have ha : (W + 1) * (2 * W + 7) ≤ (W + 4) * (2 * (W + 4)) := Nat.mul_le_mul (by omega) (by omega)
    have hb : (W + 4) * (2 * (W + 4)) = 2 * ((W + 4) * (W + 4)) := Nat.mul_left_comm ..
    have hc : (W + 4) ≤ (W + 4) * (W + 4) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have htot : (W + 1) * ((2 * W + 7) * rm) + (W + 1) * rm + rm =
      ((W + 1) * (2 * W + 7) + (W + 1) + 1) * rm := by
    rw [Nat.add_mul ((W + 1) * (2 * W + 7) + (W + 1)) 1 rm,
        Nat.add_mul ((W + 1) * (2 * W + 7)) (W + 1) rm, Nat.one_mul, Nat.mul_assoc]
  have hcomb := Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right hmul1 _) hl34')
    (by rw [htot]; exact Nat.mul_le_mul_right rm hsq)
  exact Nat.le_trans
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hmul2 S₂) _) l4) 50)
    (add_rearr_le hcomb)

/-- Transfer `zeroAboveForm` across `FVecEq` with strictly additive cost in `S₁` and `S₂`. -/
theorem frege_zeroAboveForm_of_fveceq {W M S₁ S₂ : Nat} {Γ : BForm} {A B : BVec W} {K : Nat}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hM : 1 ≤ M)
    (heq : FVecEq Γ A B S₁) (hz : FDerives Γ (zeroAboveForm B K) S₂) :
    FDerives Γ (zeroAboveForm A K)
      (S₂ + (W + 1) * S₁ + 12 * (W + 4) ^ 2 * ruleCost (orderBound W (addSz W (addSz W M)))) := by
  let M1 := addSz W M
  let M2 := addSz W M1
  let Mc := orderBound W M2
  have hM_M1 : M ≤ M1 := (le_addSz W M).1
  have hM1_M2 : M1 ≤ M2 := (le_addSz W M1).1
  have hM_M2 : M ≤ M2 := Nat.le_trans hM_M1 hM1_M2
  have hM2_ge1 : 1 ≤ M2 := (le_addSz W M1).2
  have hM2_Mc : M2 ≤ Mc := (orderBound_bounds W M2).1
  have hφB : (zeroAboveForm B K).bSize ≤ M1 :=
    Nat.le_trans (bSize_zeroAboveForm_le hB hM K) (orderBound_bounds W M).2.2
  have hφA : (zeroAboveForm A K).bSize ≤ M1 :=
    Nat.le_trans (bSize_zeroAboveForm_le hA hM K) (orderBound_bounds W M).2.2
  have heqSz : (eqVec A B).bSize ≤ M1 := by
    have h1 := bSize_eqVec_le hA hB
    have h2 : W * (4 * M + 4) + 1 ≤ orderBound W M := by
      dsimp only [orderBound]
      have := Nat.mul_le_mul (show W ≤ W + 1 by omega) (show 4 * M + 4 ≤ 8 * M + 18 by omega); omega
    exact Nat.le_trans h1 (Nat.le_trans h2 (orderBound_bounds W M).2.2)
  let Γ0 := BForm.and (eqVec A B) (zeroAboveForm B K)
  have hΓ0 : Γ0.bSize ≤ M2 := by
    have h2m : 2 * M1 + 1 ≤ M2 := by
      dsimp only [M2, addSz]
      have : 32 * (M1 + 2) ≤ 16 * (W + 2) * (M1 + 2) := Nat.mul_le_mul_right _ (by omega); omega
    dsimp only [Γ0, BForm.bSize]; omega
  have hid := fderives_id Γ0
  have heq0 : FDerives Γ0 (eqVec A B) (ruleCost M2) := by
    refine (fderives_andEL hid).mono ?_
    dsimp only [ruleCost, Γ0, BForm.bSize] at hΓ0 ⊢; omega
  have hzb0 : FDerives Γ0 (zeroAboveForm B K) (ruleCost M2) := by
    refine (fderives_andER hid).mono ?_
    dsimp only [ruleCost, Γ0, BForm.bSize] at hΓ0 ⊢; omega
  have hfeq0 := fveceq_of_eqVec hΓ0 (maxSz_mono hA hM_M2) (maxSz_mono hB hM_M2) heq0
  have hzb := zeroAbove_of_form hΓ0 (maxSz_mono hB hM_M2) hM2_ge1 hzb0
  have hza := zeroAbove_of_fveceq hΓ0 (maxSz_mono hA hM_M2) (maxSz_mono hB hM_M2) hM2_ge1 hfeq0 hzb
  have hpack := form_of_zeroAbove hΓ0 (maxSz_mono hA hM_M2) hM2_ge1 hza
  have hcur := fderives_curry hpack
  have heq_main := eqVec_of_fveceq hΓ hA hB heq
  refine (fderives_apply2 hcur heq_main hz).mono ?_
  have hr2 : ruleCost M2 ≤ ruleCost Mc := ruleCost_mono hM2_Mc
  have hlin1 : 100 * (W * (4 * M2 + 4) + 4 * M2 + 6) ≤ ruleCost Mc := by
    dsimp only [ruleCost, Mc, orderBound]
    have ha : W * (4 * M2 + 4) ≤ (W + 1) * (8 * M2 + 18) := Nat.mul_le_mul (by omega) (by omega)
    have hb : 8 * M2 + 18 ≤ (W + 1) * (8 * M2 + 18) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hlin2 : 50 * (M + W * (4 * M + 4) + 4 * M + 5) ≤ ruleCost Mc := by
    dsimp only [ruleCost, Mc, orderBound]
    have ha : W * (4 * M + 4) ≤ (W + 1) * (8 * M2 + 18) := Nat.mul_le_mul (by omega) (by omega)
    have hb : 8 * M2 + 18 ≤ (W + 1) * (8 * M2 + 18) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hlin3 : 3600 * ((eqVec A B).bSize + (zeroAboveForm B K).bSize + (zeroAboveForm A K).bSize) + 7100 +
      (20 * (Γ.bSize + (eqVec A B).bSize + (zeroAboveForm B K).bSize + (zeroAboveForm A K).bSize) + 50) ≤
      ruleCost Mc := by dsimp only [ruleCost]; omega
  change _ ≤ S₂ + (W + 1) * S₁ + 12 * (W + 4) ^ 2 * ruleCost Mc
  rw [show 100 * (W + 1) * (W * (4 * M2 + 4) + 4 * M2 + 6) =
      (W + 1) * (100 * (W * (4 * M2 + 4) + 4 * M2 + 6)) by rw [Nat.mul_comm 100 (W + 1), Nat.mul_assoc]]
  exact zeroAboveForm_fveceq_arith hr2 hlin1 hlin2 hlin3

/-- Multiplication preserves `ZeroAbove`: if `ZeroAbove Γ A K₁` and `ZeroAbove Γ B K₂`, then
`ZeroAbove Γ (mulVecW A B) (K₁ + K₂)` in strictly polynomial Frege size. -/
theorem frege_zeroAbove_mulVecW {W M S₁ S₂ : Nat} {Γ : BForm} {A B : BVec W} {K₁ K₂ : Nat}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hM : 1 ≤ M)
    (hzA : ZeroAbove Γ A K₁ S₁) (hzB : ZeroAbove Γ B K₂ S₂) :
    ZeroAbove Γ (mulVecW A B) (K₁ + K₂)
      ((W + 4) * (W + 16) ^ 3 * (S₁ + S₂) + (W + 4) * (32 * (W + 16) ^ 4 * ringStep W (mulSz W (addSz W M)))) := by
  let M1 := mulSz W M
  let M2 := addSz W M1
  let M3 := addSz W M2
  let Mbig := mulSz W (addSz W M)
  have hM_M1 : M ≤ M1 := (le_mulSz W M).1
  have hM1_M2 : M1 ≤ M2 := (le_addSz W M1).1
  have hM2_M3 : M2 ≤ M3 := (le_addSz W M2).1
  have hM_M3 : M ≤ M3 := Nat.le_trans hM_M1 (Nat.le_trans hM1_M2 hM2_M3)
  have hM1_ge1 : 1 ≤ M1 := (le_mulSz W M).2.2
  have hM2_ge1 : 1 ≤ M2 := (le_addSz W M1).2
  have hM3_ge1 : 1 ≤ M3 := (le_addSz W M2).2
  have hΓ1 : Γ.bSize ≤ M1 := Nat.le_trans hΓ hM_M1
  have hΓ2 : Γ.bSize ≤ M2 := Nat.le_trans hΓ1 hM1_M2
  have hΓ3 : Γ.bSize ≤ M3 := Nat.le_trans hΓ2 hM2_M3
  have hA1 : A.maxSz M1 := maxSz_mono hA hM_M1
  have hB1 : B.maxSz M1 := maxSz_mono hB hM_M1
  have hM2_Mbig : M2 ≤ Mbig := addSz_mulSz_le_mulSz_addSz W M
  have hrowZ : ∀ j : Fin W, ZeroAbove Γ (mulRowW A B j) (K₁ + j.val) (S₁ + ruleCost M) := by
    intro j i hi; dsimp only [mulRowW]
    if hji : j.val ≤ i.val then
      simp only [hji, ↓reduceDIte]
      have hAi := hzA ⟨i.val - j.val, by omega⟩ (show K₁ ≤ i.val - j.val by omega)
      have ha := hA ⟨i.val - j.val, by omega⟩; have hb := hB j
      let σ : Nat → BForm := fun | 0 => A ⟨i.val - j.val, by omega⟩ | 1 => B j | _ => .bot
      let T : BForm := .imp (BForm.iff (.var 0) .bot) (BForm.iff (.and (.var 0) (.var 1)) .bot)
      have ht : FProves (.imp (BForm.iff (A ⟨i.val - j.val, by omega⟩) .bot)
          (BForm.iff (.and (A ⟨i.val - j.val, by omega⟩) (B j)) .bot)) (10 ^ 10 * (M + 1)) :=
        fproves_of_small_taut 2 M σ T (by decide) (by decide)
          (fun k hk => by match k with | 0 => exact ha | 1 => exact hb | _ + 2 => omega)
          (varsLt_of_bool T (by decide))
          (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> rfl)
      refine (fderives_apply1 ht hAi).mono ?_
      dsimp only [ruleCost, BForm.iff, BForm.bSize]; omega
    else
      simp only [hji, ↓reduceDIte]
      exact (fderives_iff_refl Γ .bot).mono (by dsimp only [ruleCost, BForm.bSize]; omega)
  let R := ringStep W Mbig
  let B0 := sumBound W W (mulSz W (addSz W (sumBound W W (mulSz W (addSz W Mbig)))))
  have hMbig_B0 : Mbig ≤ B0 :=
    Nat.le_trans (le_addSz W Mbig).1 (Nat.le_trans (le_mulSz W _).1 (Nat.le_trans (le_sumBound W W _)
      (Nat.le_trans (le_addSz W _).1 (Nat.le_trans (le_mulSz W _).1 (le_sumBound W W _)))))
  have hposR : 1 ≤ 1000 * (W + 16) ^ 8 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hms_le_R : ∀ X, X ≤ B0 → mulStep W X ≤ R := fun X hX =>
    Nat.le_trans (mulStep_mono hX)
      (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_mul_of_pos_left _ hposR))
  have hv_le_R : ∀ X, X ≤ B0 → vecStep W X ≤ R := fun X hX =>
    Nat.le_trans (vecStep_mono (Nat.le_trans hX (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1)))
      (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ hposR))
  have hrc7_le_R : ∀ X, X ≤ addSz W (addSz W B0) → ruleCost7 (orderBound W X) ≤ R := fun X hX => by
    have h1 := Nat.le_trans (orderBound_bounds W X).2.2 (Nat.le_trans (addSz_mono hX) (addSz_le_12_csaCarryBound W _))
    have h2 : ruleCost7 (orderBound W X) ≤ vecStep W (addSz W (addSz W B0)) :=
      Nat.le_trans (ruleCost7_mono h1) (Nat.le_mul_of_pos_left _ (by omega))
    exact Nat.le_trans (Nat.le_trans h2 (Nat.le_add_left _ _)) (Nat.le_mul_of_pos_left _ hposR)
  have hrc_M3_R : ruleCost7 (orderBound W M3) ≤ R :=
    hrc7_le_R M3 (Nat.le_trans (addSz_mono hM2_Mbig) (Nat.le_trans (addSz_mono hMbig_B0) (le_addSz W _).1))
  have hrcM_R : ruleCost M ≤ R :=
    Nat.le_trans (ruleCost_mono (Nat.le_trans hM_M3 (orderBound_bounds W M3).1))
      (Nat.le_trans (by dsimp only [ruleCost, ruleCost7]; omega) hrc_M3_R)
  have hrcMc_R : ruleCost (orderBound W M3) ≤ R :=
    Nat.le_trans (by dsimp only [ruleCost, ruleCost7]; omega) hrc_M3_R
  have hringM_R : ringStep W (addSz W M) ≤ R := ringStep_mono (le_mulSz W (addSz W M)).1
  have hmsM_R : mulStep W M ≤ R :=
    hms_le_R M (Nat.le_trans hM_M1 (Nat.le_trans hM1_M2 (Nat.le_trans hM2_Mbig hMbig_B0)))
  -- Induct on `r ≤ min K₂ W`: `Γ ⊢ zeroAboveForm (mulVecW A (prefixVec B r)) (K₁ + r)` in linear size!
  let Cstep := 20 * (W + 16) ^ 4 * R
  have aux : ∀ r ≤ W,
      FDerives Γ (zeroAboveForm (mulVecW A (prefixVec B r)) (K₁ + r))
        ((r + 1) * ((W + 1) * S₁ + Cstep)) := by
    intro r hr
    induction r with
    | zero =>
        have hP0 : prefixVec B 0 = zeroVec W := by funext j; dsimp only [prefixVec, zeroVec]; simp
        rw [hP0, Nat.add_zero]
        have hz0 := form_of_zeroAbove hΓ1 (maxSz_mono (maxSz_zeroVec W) hM1_ge1) hM1_ge1
          (zeroAbove_mono (zeroAbove_zeroVec hΓ1) (Nat.zero_le K₁) (Nat.le_refl _))
        have heq := frege_mulVecW_zeroR hΓ hA hM
        have htr := frege_zeroAboveForm_of_fveceq hΓ1 (maxSz_mulVecW_simple hA (maxSz_mono (maxSz_zeroVec W) hM))
          (maxSz_mono (maxSz_zeroVec W) hM1_ge1) hM1_ge1 heq hz0
        refine htr.mono ?_
        have hr1 : ruleCost M1 ≤ R :=
          Nat.le_trans (ruleCost_mono (Nat.le_trans (Nat.le_trans hM1_M2 hM2_M3) (orderBound_bounds W M3).1)) hrcMc_R
        have har : ∀ (r1 rc1 rc3 mm r0 : Nat), r1 ≤ r0 → rc1 ≤ r0 → rc3 ≤ r0 → mm ≤ r0 →
            (W + 1) * (r1 + 2 * rc1) + (W + 1) * mm + 12 * (W + 4) ^ 2 * rc3 ≤
            1 * ((W + 1) * S₁ + 20 * (W + 16) ^ 4 * r0) := by
          intro r1 rc1 rc3 mm r0 h1 h2 h3 h4
          have hsq : (W + 4) ^ 2 ≤ (W + 16) ^ 4 :=
            Nat.le_trans (Nat.pow_le_pow_left (show W + 4 ≤ W + 16 by omega) 2)
              (Nat.pow_le_pow_right (by omega) (by omega))
          have hlin : (W + 1) ≤ (W + 16) ^ 4 := by
            have : (W + 16) ^ 1 ≤ (W + 16) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
            simp only [Nat.pow_one] at this; omega
          have ha : (W + 1) * (r1 + 2 * rc1) ≤ 3 * (W + 16) ^ 4 * r0 := by
            calc (W + 1) * (r1 + 2 * rc1) ≤ (W + 16) ^ 4 * (3 * r0) := Nat.mul_le_mul hlin (by omega)
              _ = 3 * (W + 16) ^ 4 * r0 := by rw [← Nat.mul_assoc, Nat.mul_comm ((W + 16) ^ 4) 3]
          have hb : (W + 1) * mm ≤ (W + 16) ^ 4 * r0 := Nat.mul_le_mul hlin h4
          have hc : 12 * (W + 4) ^ 2 * rc3 ≤ 12 * (W + 16) ^ 4 * r0 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 12 hsq) h3
          have htot : 3 * (W + 16) ^ 4 * r0 + (W + 16) ^ 4 * r0 + 12 * (W + 16) ^ 4 * r0 ≤
              20 * (W + 16) ^ 4 * r0 := by
            conv => lhs; lhs; rhs; rw [← Nat.one_mul ((W + 16) ^ 4)]
            rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
            exact Nat.mul_le_mul_right r0 (Nat.mul_le_mul_right _ (by omega))
          rw [Nat.one_mul]; omega
        exact har (ruleCost M1) (ruleCost (orderBound W M1)) (ruleCost (orderBound W M3)) (mulStep W M) R hr1
          (Nat.le_trans (ruleCost_mono (orderBound_mono (Nat.le_trans hM1_M2 hM2_M3))) hrcMc_R) hrcMc_R hmsM_R
    | succ q ih =>
        have hqW : q < W := by omega
        have hih := ih (by omega)
        let Pq := prefixVec B q
        let Sq := singleBitVec W ⟨q, hqW⟩ (B ⟨q, hqW⟩)
        have hPq : Pq.maxSz M := maxSz_prefixVec hB hM q
        have hPq1 : (prefixVec B (q + 1)).maxSz M := maxSz_prefixVec hB hM (q + 1)
        have hSq : Sq.maxSz M := maxSz_singleBitVec ⟨q, hqW⟩ (hB _) hM
        -- Step 1: `mulVecW A (prefixVec B (q+1)) = mulVecW A (addVecW Pq Sq) = addVecW (mulVecW A Pq) (mulVecW A Sq)`
        -- `= addVecW (mulVecW A Pq) (mulRowW A B q)`.
        have he1 := frege_mulVecW_cong (M := addSz W M) (Nat.le_trans hΓ (le_addSz W M).1)
          (maxSz_mono hA (le_addSz W M).1) (maxSz_mono hA (le_addSz W M).1)
          (maxSz_mono hPq1 (le_addSz W M).1) (maxSz_addVecW_simple hPq hSq) (le_addSz W M).2
          (fveceq_refl Γ A (Nat.le_trans hΓ (le_addSz W M).1) (maxSz_mono hA (le_addSz W M).1))
          (fveceq_symm (M := addSz W M) (Nat.le_trans hΓ (le_addSz W M).1)
            (maxSz_addVecW_simple hPq hSq) (maxSz_mono hPq1 (le_addSz W M).1)
            (frege_prefixVec_add_singleBit hΓ hB hM q hqW))
        have he2 := frege_mulVecW_distribR hΓ hA hPq hSq hM
        have hRow_M1 : (mulRowW A B ⟨q, hqW⟩).maxSz M1 :=
          maxSz_mono (maxSz_mulRowW hA hB ⟨q, hqW⟩) (by
            have : 32 * (M + 2) ≤ addSz W M := by
              dsimp only [addSz]; exact Nat.mul_le_mul_right (M + 2) (by omega)
            exact Nat.le_trans (by omega) (le_mulSz W M).2.1)
        have he3_r := fveceq_trans (M := M1) hΓ1 (maxSz_mulVecW_simple hA hSq) (maxSz_mulVecW_simple hSq hA)
          hRow_M1 (frege_mulVecW_comm hΓ hA hSq hM) (frege_mulVecW_singleBit_left hΓ hB hA hM ⟨q, hqW⟩)
        have he3 := frege_addVecW_cong_step hΓ1 (maxSz_mulVecW_simple hA hPq) (maxSz_mulVecW_simple hA hPq)
          (maxSz_mulVecW_simple hA hSq) hRow_M1 (fveceq_refl Γ _ hΓ1 (maxSz_mulVecW_simple hA hPq)) he3_r
        have hAP1 : (mulVecW A (prefixVec B (q + 1))).maxSz M2 := maxSz_mono (maxSz_mulVecW_simple hA hPq1) hM1_M2
        have hAadd : (mulVecW A (addVecW Pq Sq)).maxSz Mbig :=
          maxSz_mulVecW_simple (maxSz_mono hA (le_addSz W M).1) (maxSz_addVecW_simple hPq hSq)
        have hAdd1 : (addVecW (mulVecW A Pq) (mulVecW A Sq)).maxSz M2 :=
          maxSz_addVecW_simple (maxSz_mulVecW_simple hA hPq) (maxSz_mulVecW_simple hA hSq)
        have hAdd2 : (addVecW (mulVecW A Pq) (mulRowW A B ⟨q, hqW⟩)).maxSz M2 :=
          maxSz_addVecW_simple (maxSz_mulVecW_simple hA hPq) hRow_M1
        have hΓbig : Γ.bSize ≤ Mbig := Nat.le_trans hΓ (Nat.le_trans (le_addSz W M).1 (le_mulSz W _).1)
        have he12 := fveceq_trans hΓbig (maxSz_mono hAP1 hM2_Mbig) hAadd (maxSz_mono hAdd1 hM2_Mbig) he1 he2
        have he13 := fveceq_trans hΓbig (maxSz_mono hAP1 hM2_Mbig) (maxSz_mono hAdd1 hM2_Mbig)
          (maxSz_mono hAdd2 hM2_Mbig) he12 he3
        -- Step 2: combine `ih` (`zeroAboveForm (A * Pq) (K₁ + q)`) with `mulRowW A B q` (`zeroAboveForm ... (K₁ + q)`).
        have hrowF := form_of_zeroAbove hΓ1 hRow_M1 hM1_ge1 (hrowZ ⟨q, hqW⟩)
        have hsumF := frege_zeroAboveForm_add hΓ1 (maxSz_mulVecW_simple hA hPq) hRow_M1 hM1_ge1 hih hrowF
        have hfin := frege_zeroAboveForm_of_fveceq hΓ2 hAP1 hAdd2 hM2_ge1 he13 hsumF
        rw [show K₁ + (q + 1) = (K₁ + q) + 1 by omega]
        refine hfin.mono ?_
        -- Bound every `M1/M2/Mbig` step cost by `R` and finish via pure `Nat` arithmetic!
        have hrc_aM : ruleCost (addSz W M) ≤ R :=
          Nat.le_trans (ruleCost_mono (Nat.le_trans (Nat.le_trans (le_mulSz W M).2.1 (Nat.le_trans hM1_M2 hM2_M3))
            (orderBound_bounds W M3).1)) hrcMc_R
        have hvM : vecStep W M ≤ R := Nat.le_trans (vecStep_le_mulStep W M).1 hmsM_R
        have hms_aM : mulStep W (addSz W M) ≤ R := hms_le_R _ (Nat.le_trans (le_mulSz W _).1 hMbig_B0)
        have hring_M : ringStep W M ≤ R := ringStep_mono (Nat.le_trans (le_addSz W M).1 (le_mulSz W _).1)
        have hrc_M1 : ruleCost M1 ≤ R :=
          Nat.le_trans (ruleCost_mono (Nat.le_trans (Nat.le_trans hM1_M2 hM2_M3) (orderBound_bounds W M3).1)) hrcMc_R
        have hrc_big : ruleCost Mbig ≤ R := Nat.le_trans (ruleCost_le_vecStep W Mbig).1 (hv_le_R Mbig hMbig_B0)
        have hv_M1 : vecStep W M1 ≤ R := hv_le_R M1 (Nat.le_trans hM1_M2 (Nat.le_trans hM2_Mbig hMbig_B0))
        have hrc_oM1 : ruleCost (orderBound W M1) ≤ R :=
          Nat.le_trans (ruleCost_mono (orderBound_mono (Nat.le_trans hM1_M2 hM2_M3))) hrcMc_R
        have hrc_oM4 : ruleCost (orderBound W (addSz W (addSz W M2))) ≤ R :=
          Nat.le_trans (by dsimp only [ruleCost, ruleCost7]; omega)
            (hrc7_le_R _ (addSz_mono (addSz_mono (Nat.le_trans hM2_Mbig hMbig_B0))))
        have har_step : ∀ (rm r1 ro1 r7 ra vm msA rM rA rb v1 ro4 r0 : Nat),
            rm ≤ r0 → r1 ≤ r0 → ro1 ≤ r0 → r7 ≤ r0 → ra ≤ r0 → vm ≤ r0 →
            msA ≤ r0 → rM ≤ r0 → rA ≤ r0 → rb ≤ r0 → v1 ≤ r0 → ro4 ≤ r0 →
            (q + 1) * ((W + 1) * S₁ + 20 * (W + 16) ^ 4 * r0) + (W + 1) * (S₁ + rm + 2 * ro1) +
              16 * (W + 4) ^ 2 * r7 +
              (W + 1) * (((W + 4) * (W + 12) ^ 2 * (ra + (vm + ra)) + msA) +
                4 * (W + 16) * rA + rb +
                ((W + 12) * (r1 + (rM + 2 * msA + r1)) + v1) + rb) +
              12 * (W + 4) ^ 2 * ro4 ≤
            (q + 1 + 1) * ((W + 1) * S₁ + 20 * (W + 16) ^ 4 * r0) := by
          intro rm r1 ro1 r7 ra vm msA rM rA rb v1 ro4 r0
            h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
          have hp2 : (W + 16) ^ 2 = (W + 16) * (W + 16) := Nat.pow_two _
          have hp3 : (W + 16) ^ 3 = (W + 16) * (W + 16) ^ 2 := by
            rw [show (3 : Nat) = 2 + 1 from rfl, Nat.pow_succ, Nat.mul_comm]
          have hp4 : (W + 16) ^ 4 = (W + 16) * (W + 16) ^ 3 := by
            rw [show (4 : Nat) = 3 + 1 from rfl, Nat.pow_succ, Nat.mul_comm]
          have hp24 : (W + 16) ^ 2 ≤ (W + 16) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
          have hp34 : (W + 16) ^ 3 ≤ (W + 16) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
          have hbig : (W + 4) * (W + 12) ^ 2 * (ra + (vm + ra)) + msA + 4 * (W + 16) * rA + rb +
              ((W + 12) * (r1 + (rM + 2 * msA + r1)) + v1) + rb ≤ 10 * (W + 16) ^ 3 * r0 := by
            have a1 : (W + 4) * (W + 12) ^ 2 * (ra + (vm + ra)) ≤ 3 * (W + 16) ^ 3 * r0 := by
              have x1 : (W + 4) * (W + 12) ^ 2 ≤ (W + 16) ^ 3 := by
                rw [hp3]; exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
              calc (W + 4) * (W + 12) ^ 2 * (ra + (vm + ra))
                  ≤ (W + 16) ^ 3 * (3 * r0) := Nat.mul_le_mul x1 (by omega)
                _ = 3 * (W + 16) ^ 3 * r0 := by rw [← Nat.mul_assoc, Nat.mul_comm ((W + 16) ^ 3) 3]
            have a2 : (W + 12) * (r1 + (rM + 2 * msA + r1)) ≤ 5 * (W + 16) * r0 := by
              calc (W + 12) * (r1 + (rM + 2 * msA + r1))
                  ≤ (W + 16) * (5 * r0) := Nat.mul_le_mul (by omega) (by omega)
                _ = 5 * (W + 16) * r0 := by rw [← Nat.mul_assoc, Nat.mul_comm (W + 16) 5]
            have a3 : 4 * (W + 16) * rA ≤ 4 * (W + 16) * r0 := Nat.mul_le_mul_left _ h9
            have a4 : W + 16 ≤ (W + 16) ^ 3 := by
              have : (W + 16) ^ 1 ≤ (W + 16) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
              simp only [Nat.pow_one] at this; omega
            have a5 : 9 * (W + 16) * r0 + 4 * r0 ≤ 7 * (W + 16) ^ 3 * r0 := by
              have b1 : 9 * (W + 16) ≤ (W + 16) ^ 2 := by
                rw [hp2]; exact Nat.mul_le_mul_right _ (by omega)
              have b2 : (W + 16) ^ 2 ≤ (W + 16) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
              have b3 : 4 ≤ (W + 16) ^ 3 := Nat.le_trans (by decide : 4 ≤ 16 ^ 3) (Nat.pow_le_pow_left (by omega) 3)
              have b4 : 9 * (W + 16) * r0 + 4 * r0 = (9 * (W + 16) + 4) * r0 := (Nat.add_mul ..).symm
              rw [b4]; exact Nat.mul_le_mul_right r0 (by omega)
            have a6 : 4 * (W + 16) * r0 + 5 * (W + 16) * r0 = 9 * (W + 16) * r0 := by
              rw [← Nat.add_mul, ← Nat.add_mul]
            have a7 : 3 * (W + 16) ^ 3 * r0 + 7 * (W + 16) ^ 3 * r0 = 10 * (W + 16) ^ 3 * r0 := by
              rw [← Nat.add_mul, ← Nat.add_mul]
            omega
          have hmul : (W + 1) * (((W + 4) * (W + 12) ^ 2 * (ra + (vm + ra)) + msA) +
              4 * (W + 16) * rA + rb + ((W + 12) * (r1 + (rM + 2 * msA + r1)) + v1) + rb) ≤
              10 * (W + 16) ^ 4 * r0 := by
            calc _ ≤ (W + 16) * (10 * (W + 16) ^ 3 * r0) := Nat.mul_le_mul (by omega) (by omega)
              _ = 10 * ((W + 16) * (W + 16) ^ 3) * r0 := by
                  rw [← Nat.mul_assoc, Nat.mul_left_comm (W + 16) 10, Nat.mul_assoc 10]
              _ = 10 * (W + 16) ^ 4 * r0 := by rw [hp4]
          have hrow : (W + 1) * (S₁ + rm + 2 * ro1) ≤ (W + 1) * S₁ + 3 * (W + 16) ^ 4 * r0 := by
            rw [Nat.add_assoc S₁, Nat.mul_add (W + 1)]
            have x1 : (W + 1) * (rm + 2 * ro1) ≤ (W + 16) * (3 * r0) := Nat.mul_le_mul (by omega) (by omega)
            have x2 : (W + 16) * (3 * r0) = 3 * (W + 16) * r0 := by rw [← Nat.mul_assoc, Nat.mul_comm (W + 16) 3]
            have x3 : W + 16 ≤ (W + 16) ^ 4 := by
              have : (W + 16) ^ 1 ≤ (W + 16) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
              simp only [Nat.pow_one] at this; omega
            have x4 : 3 * (W + 16) * r0 ≤ 3 * (W + 16) ^ 4 * r0 :=
              Nat.mul_le_mul_right r0 (Nat.mul_le_mul_left 3 x3)
            omega
          have h16 : 16 * (W + 4) ^ 2 * r7 ≤ (W + 16) ^ 4 * r0 := by
            have x1 : 16 * (W + 4) ^ 2 ≤ (W + 16) ^ 3 := by
              rw [hp3]; exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
            exact Nat.mul_le_mul (Nat.le_trans x1 hp34) h4
          have h12 : 12 * (W + 4) ^ 2 * ro4 ≤ (W + 16) ^ 4 * r0 := by
            have x1 : 12 * (W + 4) ^ 2 ≤ (W + 16) ^ 3 := by
              rw [hp3]; exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
            exact Nat.mul_le_mul (Nat.le_trans x1 hp34) h12
          have hsum : 3 * (W + 16) ^ 4 * r0 + (W + 16) ^ 4 * r0 + 10 * (W + 16) ^ 4 * r0 + (W + 16) ^ 4 * r0 ≤
              20 * (W + 16) ^ 4 * r0 := by
            conv => lhs; lhs; lhs; rhs; rw [← Nat.one_mul ((W + 16) ^ 4)]
            conv => lhs; rhs; rw [← Nat.one_mul ((W + 16) ^ 4)]
            rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
            exact Nat.mul_le_mul_right r0 (Nat.mul_le_mul_right _ (by omega))
          have htot : (q + 1 + 1) * ((W + 1) * S₁ + 20 * (W + 16) ^ 4 * r0) =
              (q + 1) * ((W + 1) * S₁ + 20 * (W + 16) ^ 4 * r0) + ((W + 1) * S₁ + 20 * (W + 16) ^ 4 * r0) := by
            rw [Nat.add_mul (q + 1) 1, Nat.one_mul]
          rw [htot]; omega
        exact har_step (ruleCost M) (ruleCost M1) (ruleCost (orderBound W M1)) (ruleCost7 (orderBound W M3))
          (ruleCost (addSz W M)) (vecStep W M) (mulStep W (addSz W M)) (ringStep W M) (ringStep W (addSz W M))
          (ruleCost Mbig) (vecStep W M1) (ruleCost (orderBound W (addSz W (addSz W M2)))) R
          hrcM_R hrc_M1 hrc_oM1 hrc_M3_R hrc_aM hvM hms_aM hring_M hringM_R hrc_big hv_M1 hrc_oM4
  -- Now instantiate `aux` at `r := min K₂ W` and transfer from `mulVecW A (prefixVec B r)` to `mulVecW A B`!
  let r := min K₂ W
  have hrW : r ≤ W := Nat.min_le_right K₂ W
  have hrK2 : r ≤ K₂ := Nat.min_le_left K₂ W
  have hB_eq_Pr : FVecEq Γ B (prefixVec B r) (S₂ + ruleCost M) := fun j => by
    dsimp only [prefixVec]
    if hlt : j.val < r then
      simp only [hlt, ↓reduceIte]
      have := hB j
      exact (fderives_iff_refl Γ (B j)).mono (by dsimp only [ruleCost]; omega)
    else
      simp only [hlt, ↓reduceIte]
      have hjK2 : K₂ ≤ j.val := by
        have := j.isLt; dsimp only [r] at hlt; omega
      exact (hzB j hjK2).mono (by omega)
  have hmul_eq := frege_mulVecW_cong hΓ hA hA hB (maxSz_prefixVec hB hM r) hM
    (fveceq_refl Γ A hΓ hA) hB_eq_Pr
  have hPr_z := zeroAbove_of_form hΓ1 (maxSz_mulVecW_simple hA (maxSz_prefixVec hB hM r)) hM1_ge1 (aux r hrW)
  have hAB_z := zeroAbove_of_fveceq hΓ1 (maxSz_mulVecW_simple hA hB)
    (maxSz_mulVecW_simple hA (maxSz_prefixVec hB hM r)) hM1_ge1 hmul_eq hPr_z
  intro j hj
  have hjr : K₁ + r ≤ j.val := by omega
  refine (hAB_z j hjr).mono ?_
  have hr1 : ruleCost M1 ≤ R :=
    Nat.le_trans (ruleCost_mono (Nat.le_trans (Nat.le_trans hM1_M2 hM2_M3) (orderBound_bounds W M3).1)) hrcMc_R
  have hro1 : ruleCost (orderBound W M1) ≤ R :=
    Nat.le_trans (ruleCost_mono (orderBound_mono (Nat.le_trans hM1_M2 hM2_M3))) hrcMc_R
  have hfin_arith : ∀ (rm mm r1 ro1 r0 : Nat), rm ≤ r0 → mm ≤ r0 → r1 ≤ r0 → ro1 ≤ r0 →
      ((W + 4) * (W + 12) ^ 2 * (rm + (S₂ + rm)) + mm) +
        ((r + 1) * ((W + 1) * S₁ + 20 * (W + 16) ^ 4 * r0) + (W + 1) * ro1) + r1 ≤
      (W + 4) * (W + 16) ^ 3 * (S₁ + S₂) + (W + 4) * (32 * (W + 16) ^ 4 * r0) := by
    intro rm mm r1 ro1 r0 h1 h2 h3 h4
    have hS2 : (W + 4) * (W + 12) ^ 2 * (rm + (S₂ + rm)) ≤
        (W + 4) * (W + 16) ^ 3 * S₂ + 2 * (W + 4) * (W + 16) ^ 4 * r0 := by
      rw [show rm + (S₂ + rm) = S₂ + 2 * rm by omega, Nat.mul_add]
      have a1 : (W + 12) ^ 2 ≤ (W + 16) ^ 3 :=
        Nat.le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right (by omega) (by omega))
      have a2 : (W + 4) * (W + 12) ^ 2 * S₂ ≤ (W + 4) * (W + 16) ^ 3 * S₂ :=
        Nat.mul_le_mul_right S₂ (Nat.mul_le_mul_left _ a1)
      have a3 : (W + 12) ^ 2 ≤ (W + 16) ^ 4 :=
        Nat.le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right (by omega) (by omega))
      have a4 : (W + 4) * (W + 12) ^ 2 * (2 * rm) ≤ 2 * (W + 4) * (W + 16) ^ 4 * r0 := by
        calc (W + 4) * (W + 12) ^ 2 * (2 * rm)
            ≤ (W + 4) * (W + 16) ^ 4 * (2 * r0) := Nat.mul_le_mul (Nat.mul_le_mul_left _ a3) (by omega)
          _ = 2 * (W + 4) * (W + 16) ^ 4 * r0 := by
              rw [Nat.mul_left_comm ((W + 4) * (W + 16) ^ 4) 2, ← Nat.mul_assoc 2, ← Nat.mul_assoc]
      omega
    have hS1 : (r + 1) * ((W + 1) * S₁ + 20 * (W + 16) ^ 4 * r0) ≤
        (W + 4) * (W + 16) ^ 3 * S₁ + (W + 4) * (20 * (W + 16) ^ 4 * r0) := by
      rw [Nat.mul_add (r + 1)]
      have a1 : (r + 1) * ((W + 1) * S₁) ≤ (W + 4) * (W + 16) ^ 3 * S₁ := by
        rw [← Nat.mul_assoc]
        refine Nat.mul_le_mul_right S₁ (Nat.mul_le_mul (by omega) ?_)
        have : (W + 16) ^ 1 ≤ (W + 16) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
        simp only [Nat.pow_one] at this; omega
      have a2 : (r + 1) * (20 * (W + 16) ^ 4 * r0) ≤ (W + 4) * (20 * (W + 16) ^ 4 * r0) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hrem : mm + (W + 1) * ro1 + r1 ≤ (W + 4) * (3 * (W + 16) ^ 4 * r0) := by
      have a1 : 1 ≤ (W + 16) ^ 4 := Nat.pow_pos (by omega)
      have a2 : (W + 1) * ro1 ≤ (W + 4) * ((W + 16) ^ 4 * r0) :=
        Nat.mul_le_mul (by omega) (Nat.le_trans h4 (Nat.le_mul_of_pos_left r0 a1))
      have a3 : mm + r1 ≤ (W + 4) * (2 * (W + 16) ^ 4 * r0) := by
        have b1 : mm + r1 ≤ 2 * r0 := by omega
        have b2 : 2 * r0 ≤ 2 * (W + 16) ^ 4 * r0 :=
          Nat.mul_le_mul_right r0 (Nat.le_mul_of_pos_right 2 a1)
        exact Nat.le_trans (Nat.le_trans b1 b2) (Nat.le_mul_of_pos_left _ (by omega))
      have a4 : (W + 4) * ((W + 16) ^ 4 * r0) + (W + 4) * (2 * (W + 16) ^ 4 * r0) =
          (W + 4) * (3 * (W + 16) ^ 4 * r0) := by
        rw [← Nat.mul_add (W + 4)]
        congr 1; conv => lhs; lhs; rw [← Nat.one_mul ((W + 16) ^ 4)]
        rw [← Nat.add_mul, ← Nat.add_mul]
      omega
    have hcomb1 : (W + 4) * (W + 16) ^ 3 * S₁ + (W + 4) * (W + 16) ^ 3 * S₂ =
        (W + 4) * (W + 16) ^ 3 * (S₁ + S₂) := (Nat.mul_add ..).symm
    have hcomb2 : 2 * (W + 4) * (W + 16) ^ 4 * r0 = (W + 4) * (2 * (W + 16) ^ 4 * r0) := by
      rw [Nat.mul_comm 2 (W + 4), Nat.mul_assoc (W + 4), Nat.mul_assoc (W + 4)]
    have hcomb3 : (W + 4) * (2 * (W + 16) ^ 4 * r0) + (W + 4) * (20 * (W + 16) ^ 4 * r0) +
        (W + 4) * (3 * (W + 16) ^ 4 * r0) ≤ (W + 4) * (32 * (W + 16) ^ 4 * r0) := by
      rw [← Nat.mul_add (W + 4), ← Nat.mul_add (W + 4)]
      refine Nat.mul_le_mul_left (W + 4) ?_
      rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
      exact Nat.mul_le_mul_right r0 (Nat.mul_le_mul_right _ (by omega))
    omega
  exact hfin_arith (ruleCost M) (mulStep W M) (ruleCost M1) (ruleCost (orderBound W M1)) R
    hrcM_R hmsM_R hr1 hro1

end PNP.BonetPitassiRazModExpProof
