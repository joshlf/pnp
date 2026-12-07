/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
-/

import PNP.BonetPitassiRazCRTRecon

/-!
# Polynomial-Size Frege CRT Uniqueness, Iterated Products, and Modular Exponentiation Laws

This module completes the choice-free (`[propext, Quot.sound]`) polynomial-size `NC¹` Frege
binary modular arithmetic and exponentiation library built atop `BonetPitassiRazCRTRecon`:

1. **Propositional CRT Uniqueness (`frege_fmodeq_prodList_of_forall`, `frege_crt_unique`):**
   Chains divisibility across pairwise-distinct primes linearly via `fderives_chain_add_lt`,
   `frege_div_of_fmodeq_zero`, and `frege_coprime_cancel_mod`, deducing vector equality from
   congruence modulo every prime in `ps`.
2. **Iterated Integer and Modular Products (`intProdConst`, `modProdConst`):**
   Assembles `intProdConst` over `smallPrimes (bprB k)` (`frege_intProdConst_spec`,
   `frege_intProdConst_nil`, `frege_intProdConst_bound`, `frege_intProdConst_cons`) and reduces
   modulo `m` via `remConst` to obtain `modProdConst` (`frege_modProdConst_spec`,
   `frege_modProdConst_nil`, `frege_modProdConst_cons`, `frege_modProdConst_cong`).
-/

namespace PNP.BonetPitassiRazModExpLaws

open FregeTreeAndDepth
open PNP.BonetPitassiRazModExpCore
open PNP.BonetPitassiRazCRTModExp
open PNP.BonetPitassiRazModExpProof
open PNP.BonetPitassiRazNumberTheoryCRT
open PNP.BonetPitassiRazModExpCRT
open PNP.BonetPitassiRazSmallPrimes
open PNP.BonetPitassiRazCRTPow
open PNP.BonetPitassiRazCRTRecon

/-! ## Section 1: Propositional CRT Uniqueness in Polynomial-Size Frege -/

private theorem bSize_ltVecAux_ob {W M : Nat} {A B : BVec W} (hA : A.maxSz M) (hB : B.maxSz M)
    {k : Nat} (hk : k ≤ W) : (ltVecAux A B k).bSize ≤ orderBound W M := by
  have h1 := bSize_ltVecAux_le hA hB k
  have h2 : k * (6 * M + 9) ≤ (W + 1) * (8 * M + 18) := Nat.mul_le_mul (by omega) (by omega)
  dsimp only [orderBound]; omega

private theorem bSize_borrowBit_ob {W M : Nat} {A B : BVec W} (hA : A.maxSz M) (hB : B.maxSz M)
    {k : Nat} (hk : k ≤ W) : (borrowBit A B k).bSize ≤ orderBound W M := by
  have h1 := bSize_borrowBit_le hA hB k
  have h2 : k * (4 * M + 7) ≤ (W + 1) * (8 * M + 18) := Nat.mul_le_mul (by omega) (by omega)
  dsimp only [orderBound]; omega

private theorem bSize_carryBit_ob {W M : Nat} {A B : BVec W} (hA : A.maxSz M) (hB : B.maxSz M)
    {k : Nat} (hk : k ≤ W) : (carryBit A B k).bSize ≤ orderBound W M := by
  have h1 := bSize_carryBit_le hA hB k
  have h2 : k * (4 * M + 5) ≤ (W + 1) * (8 * M + 18) := Nat.mul_le_mul (by omega) (by omega)
  dsimp only [orderBound]; omega

/-- Positivity `0 < (W + 16) ^ n`. -/
theorem bar_pow_pos (W n : Nat) : 0 < (W + 16) ^ n := Nat.pow_pos (Nat.succ_pos _)

/-- Left conjunction elimination `Γ ∧ φ ⊢ Γ` within `ruleCost M`. -/
theorem andEL_cost_le {M : Nat} {Γ φ : BForm} (h1 : (Γ.and φ).bSize ≤ M) :
    FDerives (Γ.and φ) Γ (ruleCost M) :=
  (fderives_andEL (fderives_id (Γ.and φ))).mono (by dsimp only [ruleCost, BForm.bSize] at h1 ⊢; omega)

/-- Right conjunction elimination `Γ ∧ φ ⊢ φ` within `ruleCost M`. -/
theorem andER_cost_le {M : Nat} {Γ φ : BForm} (h1 : (Γ.and φ).bSize ≤ M) :
    FDerives (Γ.and φ) φ (ruleCost M) :=
  (fderives_andER (fderives_id (Γ.and φ))).mono (by dsimp only [ruleCost, BForm.bSize] at h1 ⊢; omega)

/-- Formula size `(ltVec A B).bSize ≤ addSz W M`. -/
theorem bSize_ltVec_addSz {W M : Nat} {A B : BVec W} (hA : A.maxSz M) (hB : B.maxSz M) :
    (ltVec A B).bSize ≤ addSz W M := by
  have h1 := bSize_ltVec_le hA hB
  have hW : W * (6 * M + 9) ≤ W * (16 * (M + 2)) := Nat.mul_le_mul_left W (by omega)
  have hre : 16 * (W + 2) * (M + 2) = W * (16 * (M + 2)) + 2 * (16 * (M + 2)) := by
    rw [Nat.mul_comm 16 (W + 2), Nat.mul_assoc, Nat.add_mul W 2]
  dsimp only [addSz]; omega

/-- Asymmetry of `ltVec` in Frege: `Γ ⊢ ltVec A B → Γ ⊢ ¬ ltVec B A`. -/
theorem frege_ltVec_asymm {W M S : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hAB : FDerives Γ (ltVec A B) S) :
    FDerives Γ (.neg (ltVec B A)) (S + (2 * W + 8) * ruleCost7 (orderBound W (addSz W M))) := by
  let M1 := addSz W M
  let Mc := orderBound W M1
  have hM_M1 : M ≤ M1 := (le_addSz W M).1
  have hM1_Mc : M1 ≤ Mc := (orderBound_bounds W M1).1
  have hltAB_M1 : (ltVec A B).bSize ≤ M1 := bSize_ltVec_addSz hA hB
  have hltBA_M1 : (ltVec B A).bSize ≤ M1 := bSize_ltVec_addSz hB hA
  let Γ' := Γ.and (ltVec B A)
  have hΓ'_M1 : Γ'.bSize ≤ M1 := by
    have h1 := bSize_ltVec_le hB hA
    have hW : W * (6 * M + 9) ≤ W * (16 * (M + 2)) := Nat.mul_le_mul_left W (by omega)
    have hre : 16 * (W + 2) * (M + 2) = W * (16 * (M + 2)) + 2 * (16 * (M + 2)) := by
      rw [Nat.mul_comm 16 (W + 2), Nat.mul_assoc, Nat.add_mul W 2]
    dsimp only [Γ', M1, addSz, BForm.bSize]; omega
  have hAB' : FDerives Γ' (ltVec A B) (S + ruleCost7 Mc) :=
    (fderives_syl (fderives_andEL (fderives_id Γ')) hAB).mono (by dsimp only [Γ', ruleCost7, BForm.bSize]; omega)
  have hBA' : FDerives Γ' (ltVec B A) (ruleCost7 Mc) :=
    (fderives_andER (fderives_id Γ')).mono (by dsimp only [Γ', ruleCost7, BForm.bSize]; omega)
  have hAA' := frege_ltVec_trans hΓ'_M1 (maxSz_mono hA hM_M1) (maxSz_mono hB hM_M1) (maxSz_mono hA hM_M1) hAB' hBA'
  have hnaa' := frege_ltVec_irrefl hΓ'_M1 (maxSz_mono hA hM_M1)
  have hbot' : FDerives Γ' .bot
      ((S + ruleCost7 Mc + ruleCost7 Mc + (W + 2) * ruleCost7 Mc) + (W + 1) * ruleCost7 Mc + ruleCost7 Mc) := by
    let σ : Nat → BForm := fun | 0 => ltVec A A | _ => .bot
    let T : BForm := .imp (.var 0) (.imp (.neg (.var 0)) .bot)
    have hAA_Mc : (ltVec A A).bSize ≤ Mc :=
        bSize_ltVecAux_ob (maxSz_mono hA hM_M1) (maxSz_mono hA hM_M1) (Nat.le_refl W)
    have ht : FProves (.imp (ltVec A A) (.imp (.neg (ltVec A A)) .bot)) (10 ^ 10 * (Mc + 1)) :=
      fproves_of_small_taut 1 Mc σ T (by decide) (by decide)
        (fun i hi => by match i with | 0 => exact hAA_Mc | _ + 1 => exact False.elim (by omega))
        (varsLt_of_bool T (by decide)) (fun v => by simp only [T, BForm.bEval]; cases v 0 <;> rfl)
    refine (fderives_apply2 ht hAA' hnaa').mono ?_
    have hrc : 10 ^ 10 * (Mc + 1) + 20 * (Γ'.bSize + (ltVec A A).bSize + (BForm.neg (ltVec A A)).bSize +
        BForm.bot.bSize) + 60 ≤ ruleCost7 Mc := by
      dsimp only [ruleCost7, BForm.bSize] at hAA_Mc ⊢; omega
    dsimp only [Mc] at hrc ⊢; omega
  have hcur := fderives_curry hbot'
  let σ : Nat → BForm := fun | 0 => ltVec B A | _ => .bot
  let T : BForm := .imp (.imp (.var 0) .bot) (.neg (.var 0))
  have ht : FProves (.imp (.imp (ltVec B A) .bot) (.neg (ltVec B A))) (10 ^ 10 * (Mc + 1)) :=
    fproves_of_small_taut 1 Mc σ T (by decide) (by decide)
      (fun i hi => by match i with | 0 => exact Nat.le_trans hltBA_M1 hM1_Mc | _ + 1 => exact False.elim (by omega))
      (varsLt_of_bool T (by decide)) (fun v => by simp only [T, BForm.bEval]; cases v 0 <;> rfl)
  refine (fderives_apply1 ht hcur).mono ?_
  have hlin : 3600 * (Γ.bSize + (ltVec B A).bSize + BForm.bot.bSize) + 7100 +
      10 ^ 10 * (Mc + 1) + 12 * (Γ.bSize + (BForm.imp (ltVec B A) .bot).bSize + (BForm.neg (ltVec B A)).bSize) + 25 ≤
      ruleCost7 Mc := by
    dsimp only [ruleCost7, BForm.bSize] at hltBA_M1 ⊢; omega
  have hfin : ∀ a b c d e r : Nat, a + b + c + d + e ≤ r →
      (S + r + r + (W + 2) * r + (W + 1) * r + r) + a + b + c + d + e ≤ S + (2 * W + 8) * r :=
    fun a b c d e r h => by
      have hre : (2 * W + 8) * r = (W + 2) * r + (W + 1) * r + 5 * r := by
        have : 2 * W + 8 = (W + 2) + (W + 1) + 5 := by omega
        rw [this, Nat.add_mul _ 5, Nat.add_mul (W + 2) (W + 1)]
      omega
  exact hfin _ _ _ _ _ (ruleCost7 Mc) hlin

/-- Zero-above propagation for subtraction `subVecW B A`: if `A` and `B` are zero above `K` and `Γ ⊢ ¬ ltVec B A`,
then `subVecW B A` is zero above `K`. -/
theorem frege_subVecW_zeroAbove {W M K S_A S_B S_le : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M)
    (hzA : ZeroAbove Γ A K S_A) (hzB : ZeroAbove Γ B K S_B)
    (hnlt : FDerives Γ (.neg (ltVec B A)) S_le) :
    ZeroAbove Γ (subVecW B A) K
      (S_le + (2 * W + 4) * (S_A + S_B + ruleCost7 (orderBound W M))) := by
  let Mc := orderBound W M
  have hM_Mc : M ≤ Mc := (orderBound_bounds W M).1
  have hbr_W : FDerives Γ ((borrowBit B A W).iff .bot) (S_le + (W + 2) * ruleCost7 Mc) := by
    have hiff := frege_ltVecAux_iff_borrowBit hΓ hB hA W (Nat.le_refl W)
    let σ : Nat → BForm := fun | 0 => ltVec B A | 1 => borrowBit B A W | _ => .bot
    let T : BForm := .imp (BForm.iff (.var 0) (.var 1)) (.imp (.neg (.var 0)) (BForm.iff (.var 1) .bot))
    have hlt_sz : (ltVec B A).bSize ≤ Mc := bSize_ltVecAux_ob hB hA (Nat.le_refl W)
    have hbr_sz : (borrowBit B A W).bSize ≤ Mc := bSize_borrowBit_ob hB hA (Nat.le_refl W)
    have ht : FProves (.imp ((ltVec B A).iff (borrowBit B A W)) (.imp (.neg (ltVec B A)) ((borrowBit B A W).iff .bot)))
        (10 ^ 10 * (Mc + 1)) :=
      fproves_of_small_taut 2 Mc σ T (by decide) (by decide)
        (fun i hi => by match i with | 0 => exact hlt_sz | 1 => exact hbr_sz | _ + 2 => exact False.elim (by omega))
        (varsLt_of_bool T (by decide))
            (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> rfl)
    refine (fderives_apply2 ht hiff hnlt).mono ?_
    have h1 : (W + 2) * ruleCost7 Mc = (W + 1) * ruleCost7 Mc + ruleCost7 Mc := by
      rw [show W + 2 = (W + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
    have hrc : 10 ^ 10 * (Mc + 1) + 20 * (Γ.bSize + ((ltVec B A).iff (borrowBit B A W)).bSize +
        (BForm.neg (ltVec B A)).bSize + ((borrowBit B A W).iff .bot).bSize) + 60 ≤ ruleCost7 Mc := by
      dsimp only [ruleCost7, BForm.iff, BForm.bSize] at hlt_sz hbr_sz ⊢; omega
    dsimp only [Mc] at h1 hrc ⊢; omega
  have aux : ∀ d ≤ W - K,
      FDerives Γ ((borrowBit B A (W - d)).iff .bot)
        (S_le + (W + 2) * ruleCost7 Mc + d * (S_A + S_B + ruleCost7 Mc)) := by
    intro d hd
    induction d with
    | zero => rw [Nat.sub_zero, Nat.zero_mul, Nat.add_zero]; exact hbr_W
    | succ r ih =>
        let k := W - (r + 1)
        have hkW : k < W := by dsimp only [k]; omega
        have hKk : K ≤ k := by dsimp only [k]; omega
        have hk1 : W - r = k + 1 := by dsimp only [k]; omega
        have hih := ih (by omega); rw [hk1] at hih
        dsimp only [borrowBit] at hih; simp only [hkW, ↓reduceDIte] at hih
        let σ : Nat → BForm := fun | 0 => B ⟨k, hkW⟩ | 1 => A ⟨k, hkW⟩ | 2 => borrowBit B A k | _ => .bot
        let b1 : BForm := .or (.and (.neg (.var 0)) (.var 1)) (.and (.or (.neg (.var 0)) (.var 1)) (.var 2))
        let T : BForm := .imp (BForm.iff (.var 0) .bot) (.imp (BForm.iff (.var 1) .bot)
          (.imp (BForm.iff b1 .bot) (BForm.iff (.var 2) .bot)))
        have hbr_sz : (borrowBit B A k).bSize ≤ Mc := bSize_borrowBit_ob hB hA (by omega)
        let lhs1 : BForm := .or (.and (.neg (B ⟨k, hkW⟩)) (A ⟨k, hkW⟩))
          (.and (.or (.neg (B ⟨k, hkW⟩)) (A ⟨k, hkW⟩)) (borrowBit B A k))
        have ht : FProves (.imp ((B ⟨k, hkW⟩).iff .bot) (.imp ((A ⟨k, hkW⟩).iff .bot)
            (.imp (lhs1.iff .bot) ((borrowBit B A k).iff .bot)))) (10 ^ 12 * (Mc + 1)) :=
          fproves_of_taut7 3 Mc σ T (by decide) (by decide)
            (fun i hi => by
              match i with
              | 0 => exact Nat.le_trans (hB _) hM_Mc | 1 => exact Nat.le_trans (hA _) hM_Mc
              | 2 => exact hbr_sz | _ + 3 => exact False.elim (by omega))
            (varsLt_of_bool T (by decide))
            (fun v => by simp only [T, b1, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)
        refine (fderives_apply3 ht (hzB ⟨k, hkW⟩ hKk) (hzA ⟨k, hkW⟩ hKk) hih).mono ?_
        have hb := hB ⟨k, hkW⟩; have ha := hA ⟨k, hkW⟩
        have hrc : 10 ^ 12 * (Mc + 1) + 30 * (Γ.bSize + ((B ⟨k, hkW⟩).iff .bot).bSize +
            ((A ⟨k, hkW⟩).iff .bot).bSize + (lhs1.iff .bot).bSize + ((borrowBit B A k).iff .bot).bSize) + 80 ≤
            ruleCost7 Mc := by
          dsimp only [lhs1, ruleCost7, BForm.iff, BForm.bSize] at hbr_sz ⊢; omega
        have hfin : ∀ a b c rc : Nat, a + b + c ≤ rc →
            S_B + S_A + (S_le + (W + 2) * rc + r * (S_A + S_B + rc)) + a + b + c ≤
              S_le + (W + 2) * rc + (r + 1) * (S_A + S_B + rc) := fun a b c rc h => by
          rw [Nat.add_mul r 1, Nat.one_mul]; omega
        exact hfin _ _ _ (ruleCost7 Mc) hrc
  intro j hKj
  have hd : W - j.1 ≤ W - K := by omega
  have hj_eq : W - (W - j.1) = j.1 := by omega
  have hbr := aux (W - j.1) hd; rw [hj_eq] at hbr
  let σ : Nat → BForm := fun | 0 => B j | 1 => A j | 2 => borrowBit B A j.1 | _ => .bot
  let T : BForm := .imp (BForm.iff (.var 0) .bot) (.imp (BForm.iff (.var 1) .bot)
    (.imp (BForm.iff (.var 2) .bot) (BForm.iff (xor3 (.var 0) (.var 1) (.var 2)) .bot)))
  have hbr_sz : (borrowBit B A j.1).bSize ≤ Mc := bSize_borrowBit_ob hB hA (Nat.le_of_lt j.2)
  have ht : FProves (.imp ((B j).iff .bot) (.imp ((A j).iff .bot)
      (.imp ((borrowBit B A j.1).iff .bot) ((subVecW B A j).iff .bot)))) (10 ^ 12 * (Mc + 1)) :=
    fproves_of_taut7 3 Mc σ T (by decide) (by decide)
      (fun i hi => by
        match i with
        | 0 => exact Nat.le_trans (hB j) hM_Mc | 1 => exact Nat.le_trans (hA j) hM_Mc
        | 2 => exact hbr_sz | _ + 3 => exact False.elim (by omega))
      (varsLt_of_bool T (by decide))
      (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff,
          bEval_xor3]; cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)
  refine (fderives_apply3 ht (hzB j hKj) (hzA j hKj) hbr).mono ?_
  have hb := hB j; have ha := hA j; have hx := bSize_xor3 (B j) (A j) (borrowBit B A j.1)
  have hrc : 10 ^ 12 * (Mc + 1) + 30 * (Γ.bSize + ((B j).iff .bot).bSize + ((A j).iff .bot).bSize +
      ((borrowBit B A j.1).iff .bot).bSize + ((subVecW B A j).iff .bot).bSize) + 80 ≤ ruleCost7 Mc := by
    dsimp only [subVecW, ruleCost7, BForm.iff, BForm.bSize] at hbr_sz hx ⊢; omega
  have hfin : ∀ a b c rc : Nat, a + b + c ≤ rc →
      S_B + S_A + (S_le + (W + 2) * rc + (W - j.1) * (S_A + S_B + rc)) + a + b + c ≤
        S_le + (2 * W + 4) * (S_A + S_B + rc) := fun a b c rc h => by
    have h1 : (W + 2) * rc ≤ (W + 2) * (S_A + S_B + rc) := Nat.mul_le_mul_left _ (by omega)
    have h2 : (W - j.1) * (S_A + S_B + rc) ≤ (W + 1) * (S_A + S_B + rc) := Nat.mul_le_mul_right _ (by omega)
    have hre : (2 * W + 4) * (S_A + S_B + rc) =
        (W + 2) * (S_A + S_B + rc) + (W + 1) * (S_A + S_B + rc) + (S_A + S_B + rc) := by
      have : 2 * W + 4 = (W + 2) + (W + 1) + 1 := by omega
      rw [this, Nat.add_mul _ 1, Nat.add_mul (W + 2) (W + 1), Nat.one_mul]
    omega
  exact hfin _ _ _ (ruleCost7 Mc) hrc

/-- Strict upper bound preserved by subtraction: `subVecW B A < P` whenever `B < P` and `¬(B < A)`. -/
theorem frege_subVecW_lt {W M S₁ S₂ U : Nat} {Γ : BForm} {A B P : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hP : P.maxSz M)
    (hltB : FDerives Γ (ltVec B P) S₁) (hnlt : FDerives Γ (.neg (ltVec B A)) S₂)
    (hS1 : S₁ ≤ U) (hS2 : S₂ ≤ U) (hU : barStep W (barSz W M) ≤ U) :
    FDerives Γ (ltVec (subVecW B A) P) ((W + 16) ^ 5 * U) := by
  let D := subVecW B A
  let M1 := addSz W M
  let M2 := addSz W M1
  let M3 := addSz W M2
  let Mt := barSz W M
  have hM_M1 : M ≤ M1 := (le_addSz W M).1
  have hM1_M2 : M1 ≤ M2 := (le_addSz W M1).1
  have hM2_M3 : M2 ≤ M3 := (le_addSz W M2).1
  have hM_M2 : M ≤ M2 := Nat.le_trans hM_M1 hM1_M2
  have hM_M3 : M ≤ M3 := Nat.le_trans hM_M2 hM2_M3
  have hM3_Mt : M3 ≤ Mt := Nat.le_trans (addSz3_le_mulSz W M) (mulSz_le_barSz W M)
  have hM_Mt : M ≤ Mt := Nat.le_trans hM_M3 hM3_Mt
  have hD_M1 : D.maxSz M1 := BonetPitassiRazCRTModExp.maxSz_subVecW_simple hB hA
  have hAD_M2 : (addVecW A D).maxSz M2 := maxSz_addVecW_simple (maxSz_mono hA hM_M1) hD_M1
  have hDA_M2 : (addVecW D A).maxSz M2 := maxSz_addVecW_simple hD_M1 (maxSz_mono hA hM_M1)
  have hrc7_M2 : ruleCost7 (orderBound W M2) ≤ U :=
    Nat.le_trans (ruleCost7_orderBound_le_barStep (Nat.le_trans hM2_M3
      (Nat.le_trans hM3_Mt (Nat.le_trans (le_barSz W Mt).1 (le_addSz W _).1)))) hU
  have hrc7_M3 : ruleCost7 (orderBound W M3) ≤ U :=
    Nat.le_trans (ruleCost7_orderBound_le_barStep (Nat.le_trans hM3_Mt
      (Nat.le_trans (le_barSz W Mt).1 (le_addSz W _).1))) hU
  have hrc_M3 : ruleCost M3 ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans hM3_Mt
      (Nat.le_trans (le_barSz W Mt).1 (le_addSz W _).1))) hU
  have hsub := frege_subVecW_add hΓ hA hB
  have hDA_B : FVecEq Γ (addVecW D A) B ((W + 16) * U) := by
    have hcomm := fveceq_add_comm_top (M := Mt) (Nat.le_trans hΓ hM_Mt)
      (maxSz_mono hD_M1 (Nat.le_trans hM1_M2 (Nat.le_trans hM2_M3 hM3_Mt))) (maxSz_mono hA hM_Mt) hU
    have hsub_eq : FVecEq Γ (addVecW A D) B ((W + 2) * U) :=
      fveceq_mono hsub.2 (Nat.mul_le_mul_left (W + 2) (Nat.le_trans (ruleCost7_mono (orderBound_mono hM1_M2)) hrc7_M2))
    refine fveceq_mono (fveceq_trans_top (M := Mt) (Nat.le_trans hΓ hM_Mt)
      (maxSz_mono hDA_M2 (Nat.le_trans hM2_M3 hM3_Mt)) (maxSz_mono hAD_M2 (Nat.le_trans hM2_M3 hM3_Mt))
      (maxSz_mono hB hM_Mt) hU hcomm hsub_eq) (Nat.mul_le_mul_right U (by omega))
  have hlt_DA_B : FDerives Γ ((ltVec (addVecW D A) D).iff (ltVec B D)) ((W + 16) ^ 3 * U) := by
    have hrefl := fveceq_refl Γ D (Nat.le_trans hΓ hM_M2) (maxSz_mono hD_M1 hM1_M2)
    have hcong := frege_ltVec_cong (M := M2) (Nat.le_trans hΓ hM_M2) hDA_M2 (maxSz_mono hB hM_M2)
      (maxSz_mono hD_M1 hM1_M2) (maxSz_mono hD_M1 hM1_M2) hDA_B hrefl
    refine hcong.mono ?_
    have hrc2 : ruleCost M2 ≤ U := Nat.le_trans (ruleCost_mono hM2_M3) hrc_M3
    have hin : (W + 16) * U + ruleCost M2 + ruleCost7 (orderBound W M2) ≤ 3 * (W + 16) * U := by
      have hU1 : U ≤ (W + 16) * U := Nat.le_mul_of_pos_left U (by omega)
      have h3 : ∀ x : Nat, x + x + x = 3 * x := fun _ => by omega
      have hle := Nat.add_le_add (Nat.add_le_add (Nat.le_refl ((W + 16) * U)) (Nat.le_trans hrc2 hU1))
        (Nat.le_trans hrc7_M2 hU1)
      rw [h3, ← Nat.mul_assoc 3] at hle; exact hle
    have h3 : 3 * (W + 16) ^ 2 ≤ (W + 16) ^ 3 :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 3 ≤ 16)) (bar_16_mul_pow W 2)
    calc (W + 1) * ((W + 16) * U + ruleCost M2 + ruleCost7 (orderBound W M2))
        ≤ (W + 16) * (3 * (W + 16) * U) := Nat.mul_le_mul (by omega) hin
      _ = 3 * (W + 16) ^ 2 * U := by rw [Nat.pow_two]; ac_rfl
      _ ≤ (W + 16) ^ 3 * U := Nat.mul_le_mul_right U h3
  have hcar_eq : FDerives Γ ((ltVec (addVecW D A) D).iff (carryBit D A W)) ((W + 16) * U) :=
    (frege_ltVecAux_add_iff_carryBit (M := M1) (Nat.le_trans hΓ hM_M1) hD_M1 (maxSz_mono hA hM_M1) W
      (Nat.le_refl W)).mono (Nat.mul_le_mul (by omega) hrc7_M2)
  have hcar_comm : FDerives Γ ((carryBit D A W).iff (carryBit A D W)) ((W + 16) * U) := by
    have h1 := frege_carryBit_comm (M := M1) (Nat.le_trans hΓ hM_M1) hD_M1 (maxSz_mono hA hM_M1) W (Nat.le_refl W)
    have hcb : carryBound W M1 ≤ orderBound W M2 := by
      have : carryBound W M1 ≤ orderBound W M1 := by
        dsimp only [carryBound, orderBound]
        have h1 : W * (4 * M1 + 5) ≤ W * (8 * M1 + 18) := Nat.mul_le_mul_left W (by omega)
        have h2 : (W + 1) * (8 * M1 + 18) = W * (8 * M1 + 18) + (8 * M1 + 18) := by rw [Nat.add_mul, Nat.one_mul]
        omega
      exact Nat.le_trans this (orderBound_mono hM1_M2)
    exact h1.mono (Nat.mul_le_mul (by omega) (Nat.le_trans (ruleCost_mono hcb)
      (Nat.le_trans (by dsimp only [ruleCost, ruleCost7]; omega : ruleCost (orderBound W M2)
          ≤ ruleCost7 (orderBound W M2)) hrc7_M2)))
  have hcar_br : FDerives Γ ((carryBit A D W).iff (borrowBit B A W)) ((W + 16) * U) :=
    (hsub.1 W (Nat.le_refl W)).mono (Nat.mul_le_mul (by omega) (Nat.le_trans (ruleCost7_mono (orderBound_mono hM1_M2))
        hrc7_M2))
  have hbr_lt : FDerives Γ ((ltVec B A).iff (borrowBit B A W)) ((W + 16) * U) :=
    (frege_ltVecAux_iff_borrowBit hΓ hB hA W (Nat.le_refl W)).mono
      (Nat.mul_le_mul (by omega) (Nat.le_trans (ruleCost7_mono (orderBound_mono hM_M2)) hrc7_M2))
  have hnlt_BD : FDerives Γ (.neg (ltVec B D)) (2 * (W + 16) ^ 3 * U) := by
    let Mc := orderBound W M2
    have hM2_Mc : M2 ≤ Mc := (orderBound_bounds W M2).1
    have hΓ_Mc : Γ.bSize ≤ Mc := Nat.le_trans hΓ (Nat.le_trans hM_M2 hM2_Mc)
    have hsz1 : (ltVec (addVecW D A) D).bSize ≤ Mc := bSize_ltVecAux_ob hDA_M2 (maxSz_mono hD_M1 hM1_M2) (Nat.le_refl W)
    have hsz2 : (ltVec B D).bSize ≤ Mc :=
        bSize_ltVecAux_ob (maxSz_mono hB hM_M2) (maxSz_mono hD_M1 hM1_M2) (Nat.le_refl W)
    have hsz3 : (carryBit D A W).bSize ≤ Mc :=
      Nat.le_trans (bSize_carryBit_ob hD_M1 (maxSz_mono hA hM_M1) (Nat.le_refl W)) (orderBound_mono hM1_M2)
    have hsz4 : (carryBit A D W).bSize ≤ Mc :=
      Nat.le_trans (bSize_carryBit_ob (maxSz_mono hA hM_M1) hD_M1 (Nat.le_refl W)) (orderBound_mono hM1_M2)
    have hsz5 : (borrowBit B A W).bSize ≤ Mc :=
      Nat.le_trans (bSize_borrowBit_ob hB hA (Nat.le_refl W)) (orderBound_mono hM_M2)
    have hsz6 : (ltVec B A).bSize ≤ Mc := bSize_ltVecAux_ob (maxSz_mono hB hM_M2) (maxSz_mono hA hM_M2) (Nat.le_refl W)
    have hchain := fderives_iff_trans hΓ_Mc hsz3 hsz4 hsz5 hcar_comm hcar_br
    have hchain2 := fderives_iff_trans hΓ_Mc hsz1 hsz3 hsz5 hcar_eq hchain
    let σ : Nat → BForm :=
        fun | 0 => ltVec (addVecW D A) D | 1 => ltVec B D | 2 => borrowBit B A W | 3 => ltVec B A | _ => .bot
    let T : BForm := .imp (BForm.iff (.var 0) (.var 1)) (.imp (BForm.iff (.var 0) (.var 2))
      (.imp (BForm.iff (.var 3) (.var 2)) (.imp (.neg (.var 3)) (.neg (.var 1)))))
    have ht : FProves (.imp ((ltVec (addVecW D A) D).iff (ltVec B D))
        (.imp ((ltVec (addVecW D A) D).iff (borrowBit B A W))
          (.imp ((ltVec B A).iff (borrowBit B A W)) (.imp (.neg (ltVec B A)) (.neg (ltVec B D))))))
        (10 ^ 12 * (Mc + 1)) :=
      fproves_of_taut7 4 Mc σ T (by decide) (by decide)
        (fun i hi => by
          match i with
          | 0 => exact hsz1 | 1 => exact hsz2 | 2 => exact hsz5 | 3 => exact hsz6
          | _ + 4 => exact False.elim (by omega))
        (varsLt_of_bool T (by decide))
        (fun v => by simp only [T, BForm.bEval,
            BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> rfl)
    have hres := fderives_mp (fderives_apply3 ht hlt_DA_B hchain2 hbr_lt) hnlt
    refine hres.mono ?_
    have hrc7_Mc : ruleCost7 Mc ≤ U := hrc7_M2
    have hrcMc : ruleCost Mc ≤ U := Nat.le_trans (by dsimp only [ruleCost, ruleCost7]; omega) hrc7_Mc
    have hrc_big : 10 ^ 12 * (Mc + 1) + 50000 * Mc + 100000 ≤ ruleCost7 Mc := by dsimp only [ruleCost7]; omega
    have h16 : 16 * (W + 16) ≤ (W + 16) ^ 3 :=
      Nat.le_trans (by simpa [Nat.pow_one] using bar_16_mul_pow W 1) (bar_pow_le (by omega))
    have h16U : 16 * ((W + 16) * U) ≤ (W + 16) ^ 3 * U := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right U h16
    have hU1 : U ≤ (W + 16) * U := Nat.le_mul_of_pos_left U (by omega)
    have h2 : 2 * (W + 16) ^ 3 * U = (W + 16) ^ 3 * U + (W + 16) ^ 3 * U := by rw [Nat.two_mul, Nat.add_mul]
    dsimp only [BForm.iff, BForm.bSize] at hsz1 hsz2 hsz3 hsz4 hsz5 hsz6 ⊢; omega
  have hltDB_M2 : (ltVec D B).bSize ≤ M2 := bSize_ltVec_addSz hD_M1 (maxSz_mono hB hM_M1)
  have hltBP_M2 : (ltVec B P).bSize ≤ M2 := bSize_ltVec_addSz (maxSz_mono hB hM_M1) (maxSz_mono hP hM_M1)
  have hltDP_M2 : (ltVec D P).bSize ≤ M2 := bSize_ltVec_addSz hD_M1 (maxSz_mono hP hM_M1)
  have hltBD_M2 : (ltVec B D).bSize ≤ M2 := bSize_ltVec_addSz (maxSz_mono hB hM_M1) hD_M1
  have hM2_4 : 4 * M2 + 5 ≤ M3 := by
    have h : 16 * (M2 + 2) ≤ M3 := by
      dsimp only [M3, addSz]; rw [Nat.mul_comm 16 (W + 2), Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hΓT : (Γ.and (ltVec D B)).bSize ≤ M3 := by
    have hΓ2 := Nat.le_trans hΓ hM_M2; dsimp only [BForm.bSize]; omega
  have hΓF : (Γ.and (.neg (ltVec D B))).bSize ≤ M3 := by
    have hΓ2 := Nat.le_trans hΓ hM_M2; dsimp only [BForm.bSize]; omega
  have hadd3_U : ∀ a b c : Nat, a ≤ U → b ≤ U → c ≤ U → a + b + c ≤ 3 * U := fun _ _ _ _ _ _ => by omega
  have hbrT : FDerives (Γ.and (ltVec D B)) (ltVec D P) ((W + 16) * U + 3 * U) := by
    have h1 : FDerives (Γ.and (ltVec D B)) (ltVec D B) U := (andER_cost_le hΓT).mono hrc_M3
    have h1L : FDerives (Γ.and (ltVec D B)) Γ U := (andEL_cost_le hΓT).mono hrc_M3
    have h2 : FDerives (Γ.and (ltVec D B)) (ltVec B P) (3 * U) :=
      (fderives_pullback hΓT (Nat.le_trans hΓ hM_M3) (Nat.le_trans hltBP_M2 hM2_M3) h1L hltB).mono
        (hadd3_U _ _ _ (Nat.le_refl U) hS1 hrc_M3)
    refine (frege_ltVec_trans (M := M3) hΓT (maxSz_mono hD_M1 (Nat.le_trans hM1_M2 hM2_M3))
      (maxSz_mono hB hM_M3) (maxSz_mono hP hM_M3) h1 h2).mono ?_
    have hW2 : (W + 2) * ruleCost7 (orderBound W M3) ≤ (W + 2) * U := Nat.mul_le_mul_left _ hrc7_M3
    have hre : (W + 16) * U = (W + 2) * U + 14 * U := by rw [show W + 16 = (W + 2) + 14 by omega, Nat.add_mul]
    have hstep : ∀ x y : Nat, x ≤ y → U + 3 * U + x ≤ y + 14 * U + 3 * U := fun _ _ _ => by omega
    rw [hre]; exact hstep _ _ hW2
  have hbrF : FDerives (Γ.and (.neg (ltVec D B))) (ltVec D P) (4 * (W + 16) ^ 4 * U) := by
    have h1 : FDerives (Γ.and (.neg (ltVec D B))) (.neg (ltVec D B)) U := (andER_cost_le hΓF).mono hrc_M3
    have h1L : FDerives (Γ.and (.neg (ltVec D B))) Γ U := (andEL_cost_le hΓF).mono hrc_M3
    have h2 : FDerives (Γ.and (.neg (ltVec D B))) (.neg (ltVec B D)) (2 * (W + 16) ^ 3 * U + 2 * U) :=
      (fderives_pullback hΓF (Nat.le_trans hΓ hM_M3) (by dsimp only [BForm.bSize]; omega) h1L hnlt_BD).mono (by
        have hg : ∀ a b : Nat, b ≤ U → U + a + b ≤ a + 2 * U := fun _ _ _ => by omega
        exact hg _ _ hrc_M3)
    have h3 : FDerives (Γ.and (.neg (ltVec D B))) (ltVec B P) (3 * U) :=
      (fderives_pullback hΓF (Nat.le_trans hΓ hM_M3) (Nat.le_trans hltBP_M2 hM2_M3) h1L hltB).mono
        (hadd3_U _ _ _ (Nat.le_refl U) hS1 hrc_M3)
    have hDB_eq := frege_not_lt_not_gt_eq (M := M3) hΓF
      (maxSz_mono hD_M1 (Nat.le_trans hM1_M2 hM2_M3)) (maxSz_mono hB hM_M3) h1 h2
    have hcong := frege_ltVec_cong (M := M3) hΓF
      (maxSz_mono hD_M1 (Nat.le_trans hM1_M2 hM2_M3)) (maxSz_mono hB hM_M3)
      (maxSz_mono hP hM_M3) (maxSz_mono hP hM_M3) hDB_eq (fveceq_refl _ P hΓF (maxSz_mono hP hM_M3))
    let σ : Nat → BForm := fun | 0 => ltVec D P | 1 => ltVec B P | _ => .bot
    let T : BForm := .imp (BForm.iff (.var 0) (.var 1)) (.imp (.var 1) (.var 0))
    have ht : FProves (.imp ((ltVec D P).iff (ltVec B P)) (.imp (ltVec B P) (ltVec D P))) (10 ^ 10 * (M3 + 1)) :=
      fproves_of_small_taut 2 M3 σ T (by decide) (by decide)
        (fun i hi => by
          match i with
          | 0 => exact Nat.le_trans hltDP_M2 hM2_M3 | 1 => exact Nat.le_trans hltBP_M2 hM2_M3
          | _ + 2 => exact False.elim (by omega))
        (varsLt_of_bool T (by decide))
            (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> rfl)
    refine (fderives_apply2 ht hcong h3).mono ?_
    have hW1 : (W + 1) * ruleCost7 (orderBound W M3) ≤ (W + 16) * U := Nat.mul_le_mul (by omega) hrc7_M3
    have hin : U + (2 * (W + 16) ^ 3 * U + 2 * U) + (W + 1) * ruleCost7 (orderBound W M3) +
        ruleCost M3 + ruleCost7 (orderBound W M3) ≤ 3 * (W + 16) ^ 3 * U := by
      have h16_1 : 16 * (W + 16) ≤ (W + 16) ^ 3 :=
        Nat.le_trans (by simpa [Nat.pow_one] using bar_16_mul_pow W 1) (bar_pow_le (by decide))
      have hU1 : U ≤ (W + 16) * U := Nat.le_mul_of_pos_left U (Nat.zero_lt_succ _)
      have hre : 3 * (W + 16) ^ 3 * U = 2 * ((W + 16) ^ 3 * U) + (W + 16) ^ 3 * U := by
        rw [show (3 : Nat) = 2 + 1 from rfl, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc 2]
      have h6 : 6 * ((W + 16) * U) ≤ (W + 16) ^ 3 * U := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right U (Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 6 ≤ 16))
            h16_1)
      have hg : ∀ a b c d e f : Nat, a ≤ d → b ≤ d → c ≤ d → e ≤ d → 6 * d ≤ f →
          a + (2 * f + 2 * a) + b + c + e ≤ 2 * f + f := fun _ _ _ _ _ _ _ _ _ _ _ => by omega
      rw [hre, Nat.mul_assoc 2 ((W + 16) ^ 3) U]
      exact hg U _ _ _ _ _ hU1 hW1 (Nat.le_trans hrc_M3 hU1) (Nat.le_trans hrc7_M3 hU1) h6
    have hmul : (W + 1) * (U + (2 * (W + 16) ^ 3 * U + 2 * U) + (W + 1) * ruleCost7 (orderBound W M3) +
        ruleCost M3 + ruleCost7 (orderBound W M3)) ≤ 3 * (W + 16) ^ 4 * U := by
      calc (W + 1) * _ ≤ (W + 16) * (3 * (W + 16) ^ 3 * U) := Nat.mul_le_mul (by omega) hin
        _ = 3 * ((W + 16) ^ 3 * (W + 16)) * U := by ac_rfl
        _ = 3 * (W + 16) ^ 4 * U := by rw [← Nat.pow_succ]
    have hlin : 10 ^ 10 * (M3 + 1) + 20 * ((Γ.and (ltVec D B).neg).bSize +
        ((ltVec D P).iff (ltVec B P)).bSize + (ltVec B P).bSize + (ltVec D P).bSize) + 50 ≤
        ruleCost M3 := by
      have hDP3 := Nat.le_trans hltDP_M2 hM2_M3
      have hBP3 := Nat.le_trans hltBP_M2 hM2_M3
      have hg : ∀ a b c m : Nat, a ≤ m → b ≤ m → c ≤ m →
          10 ^ 10 * (m + 1) + 20 * (a + (b + c + 1 + (c + b + 1) + 1) + c + b) + 50 ≤ ruleCost m :=
        fun _ _ _ _ _ _ _ => by dsimp only [ruleCost]; omega
      dsimp only [BForm.iff, BForm.bSize]; exact hg _ _ _ M3 hΓF hDP3 hBP3
    have hre4 : 4 * (W + 16) ^ 4 * U = 3 * ((W + 16) ^ 4 * U) + (W + 16) ^ 4 * U := by
      rw [show (4 : Nat) = 3 + 1 from rfl, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc 3]
    have h4U : 4 * U ≤ (W + 16) ^ 4 * U := Nat.mul_le_mul_right U
      (Nat.le_trans (by omega : 4 ≤ W + 16) (by simpa [Nat.pow_one] using bar_pow_le (W := W) (show 1 ≤ 4 by decide)))
    have hg4 : ∀ a b c d e : Nat, a ≤ 3 * e → b + c + d ≤ U → 4 * U ≤ e →
        a + 3 * U + b + c + d ≤ 3 * e + e := fun _ _ _ _ _ _ _ _ => by omega
    rw [Nat.mul_assoc 3] at hmul
    rw [hre4]; exact hg4 _ _ _ _ _ hmul (Nat.le_trans hlin hrc_M3) h4U
  refine (fderives_caseSplit hbrT hbrF).mono ?_
  have h1 : (W + 16) * U ≤ (W + 16) ^ 4 * U :=
    Nat.mul_le_mul_right U (by simpa [Nat.pow_one] using bar_pow_le (W := W) (show 1 ≤ 4 by omega))
  have hU4 : U ≤ (W + 16) ^ 4 * U := Nat.le_mul_of_pos_left U (Nat.pow_pos (Nat.succ_pos _))
  have hcs : 60000 * (Γ.bSize + (ltVec D B).bSize + (ltVec D P).bSize) + 120000 ≤ U :=
    Nat.le_trans (by dsimp only [ruleCost]; omega) hrc_M3
  have h16 : 16 * (W + 16) ^ 4 ≤ (W + 16) ^ 5 := bar_16_mul_pow W 4
  have h9 : 9 * (W + 16) ^ 4 * U ≤ (W + 16) ^ 5 * U := Nat.mul_le_mul_right U (by omega)
  have hre : 9 * (W + 16) ^ 4 * U = 4 * (W + 16) ^ 4 * U + 5 * ((W + 16) ^ 4 * U) := by
    rw [show (9 : Nat) = 4 + 5 from rfl, Nat.add_mul, Nat.add_mul, Nat.mul_assoc 5]
  omega

/-- Transfer `A ≡ B (mod p)` to `D ≡ 0 (mod p)` whenever `A + D = B`. -/
def fmodeq_sub_zero {W M K_m c₁ c₂ U p : Nat} {Γ : BForm} {A B D : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hD : D.maxSz M) (hM : 1 ≤ M)
    (hU : barStep W (barSz W M) ≤ U)
    (hAD : FVecEq Γ (addVecW A D) B (c₁ * U))
    (hmod : FModEq Γ p K_m M A B (c₂ * U)) :
    FModEq Γ p K_m M D (zeroVec W) ((W + 16) ^ 3 * (c₁ + c₂ + 1) * U) := by
  let Mt := barSz W M
  have hM_Mt : M ≤ Mt := (le_barSz W M).1
  have hM1_Mt : mulSz W M ≤ Mt := mulSz_le_barSz W M
  have hMa1_Mt : addSz W (mulSz W M) ≤ Mt := by
    dsimp only [Mt, barSz]
    exact Nat.le_trans (addSz_le_mulSz W _)
      (Nat.le_trans (mulSz_mono (mulSz_mono (Nat.le_trans (le_addSz W M).1 (le_addSz W _).1))) (le_mulSz W _).1)
  have hMa2_Mt : addSz W (addSz W (mulSz W M)) ≤ Mt := by
    dsimp only [Mt, barSz]
    exact Nat.le_trans (addSz_mono (addSz_le_mulSz W _)) (Nat.le_trans (addSz_le_mulSz W _)
      (mulSz_mono (mulSz_mono (mulSz_mono (Nat.le_trans (le_addSz W M).1 (le_addSz W _).1)))))
  have hMt1 : 1 ≤ Mt := Nat.le_trans hM hM_Mt
  have hΓt : Γ.bSize ≤ Mt := Nat.le_trans hΓ hM_Mt
  have hAt : A.maxSz Mt := maxSz_mono hA hM_Mt
  have hBt : B.maxSz Mt := maxSz_mono hB hM_Mt
  have hDt : D.maxSz Mt := maxSz_mono hD hM_Mt
  have hQ1p : (mulVecW hmod.Q₁ (constVec W p)).maxSz Mt :=
    maxSz_mono (maxSz_mulVecW_simple hmod.hQ₁ (maxSz_mono (maxSz_constVec W p) hM)) hM1_Mt
  have hQ2p : (mulVecW hmod.Q₂ (constVec W p)).maxSz Mt :=
    maxSz_mono (maxSz_mulVecW_simple hmod.hQ₂ (maxSz_mono (maxSz_constVec W p) hM)) hM1_Mt
  have h0Q1p : (addVecW (zeroVec W) (mulVecW hmod.Q₁ (constVec W p))).maxSz Mt :=
    maxSz_mono (maxSz_addVecW_simple (maxSz_mono (maxSz_zeroVec W) (le_mulSz W M).2.2)
      (maxSz_mulVecW_simple hmod.hQ₁ (maxSz_mono (maxSz_constVec W p) hM))) hMa1_Mt
  have hDQ2p : (addVecW D (mulVecW hmod.Q₂ (constVec W p))).maxSz Mt :=
    maxSz_mono (maxSz_addVecW_simple (maxSz_mono hD (le_mulSz W M).1)
      (maxSz_mulVecW_simple hmod.hQ₂ (maxSz_mono (maxSz_constVec W p) hM))) hMa1_Mt
  have hA_0Q1p : (addVecW A (addVecW (zeroVec W) (mulVecW hmod.Q₁ (constVec W p)))).maxSz Mt :=
    maxSz_mono (maxSz_addVecW_simple (maxSz_mono hA (Nat.le_trans (le_mulSz W M).1 (le_addSz W _).1))
      (maxSz_addVecW_simple (maxSz_mono (maxSz_zeroVec W) (le_mulSz W M).2.2)
        (maxSz_mulVecW_simple hmod.hQ₁ (maxSz_mono (maxSz_constVec W p) hM)))) hMa2_Mt
  have hAQ1p : (addVecW A (mulVecW hmod.Q₁ (constVec W p))).maxSz Mt :=
    maxSz_mono (maxSz_addVecW_simple (maxSz_mono hA (le_mulSz W M).1)
      (maxSz_mulVecW_simple hmod.hQ₁ (maxSz_mono (maxSz_constVec W p) hM))) hMa1_Mt
  have hBQ2p : (addVecW B (mulVecW hmod.Q₂ (constVec W p))).maxSz Mt :=
    maxSz_mono (maxSz_addVecW_simple (maxSz_mono hB (le_mulSz W M).1)
      (maxSz_mulVecW_simple hmod.hQ₂ (maxSz_mono (maxSz_constVec W p) hM))) hMa1_Mt
  have hAD_Q2p : (addVecW (addVecW A D) (mulVecW hmod.Q₂ (constVec W p))).maxSz Mt :=
    maxSz_mono (maxSz_addVecW_simple (maxSz_mono (maxSz_addVecW_simple hA hD) (addSz_le_mulSz W M))
      (maxSz_mulVecW_simple hmod.hQ₂ (maxSz_mono (maxSz_constVec W p) hM))) hMa1_Mt
  have hA_DQ2p : (addVecW A (addVecW D (mulVecW hmod.Q₂ (constVec W p)))).maxSz Mt :=
    maxSz_mono (maxSz_addVecW_simple (maxSz_mono hA (Nat.le_trans (le_mulSz W M).1 (le_addSz W _).1))
      (maxSz_addVecW_simple (maxSz_mono hD (le_mulSz W M).1)
        (maxSz_mulVecW_simple hmod.hQ₂ (maxSz_mono (maxSz_constVec W p) hM)))) hMa2_Mt
  have s1 := fveceq_add_cong_top hΓt hAt hAt h0Q1p hQ1p hU (fveceq_refl_top A hΓt hAt hU)
    (fveceq_add_zeroL_top hΓt hQ1p hMt1 hU)
  have s2 := fveceq_add_cong_top hΓt hBt (maxSz_mono (maxSz_addVecW_simple hA hD) (Nat.le_trans (addSz_le_mulSz W M)
      hM1_Mt))
    hQ2p hQ2p hU (fveceq_symm_top hΓt (maxSz_mono (maxSz_addVecW_simple hA hD) (Nat.le_trans (addSz_le_mulSz W M)
        hM1_Mt)) hBt hU hAD)
    (fveceq_refl_top _ hΓt hQ2p hU)
  have s3 := fveceq_add_assoc_top hΓt hAt hDt hQ2p hU
  have s123 := fveceq_trans_top hΓt hA_0Q1p hAD_Q2p hA_DQ2p hU
    (fveceq_trans_top hΓt hA_0Q1p hBQ2p hAD_Q2p hU
      (fveceq_trans_top hΓt hA_0Q1p hAQ1p hBQ2p hU s1 hmod.heq) s2) s3
  have hcan := fveceq_symm_top hΓt h0Q1p hDQ2p hU (fveceq_cancelL_top hΓt h0Q1p hDQ2p hAt hU s123)
  have hcost : ((W + 16) * ((((W + 16) * (1 + 1) + 1) + c₂ + 1 + ((W + 16) * ((c₁ + 1) + 1) + 1) + 1 + 1 + 1) + 1)
      + 1) * U ≤
      (W + 16) ^ 3 * (c₁ + c₂ + 1) * U := by
    refine Nat.mul_le_mul_right U ?_
    let q := W + 16
    have hq16 : 16 ≤ q := by dsimp only [q]; omega
    have hq2 : q ^ 2 = q * q := Nat.pow_two q
    have hq3 : q ^ 3 = q * q ^ 2 := by rw [show (3 : Nat) = 2 + 1 from rfl, Nat.pow_succ, Nat.mul_comm]
    have hin : (q * (1 + 1) + 1) + c₂ + 1 + (q * ((c₁ + 1) + 1) + 1) + 1 + 1 + 1 + 1 ≤ 5 * q * (c₁ + c₂ + 1) := by
      have h1 : q * ((c₁ + 1) + 1) = q * c₁ + 2 * q := by
        rw [show (c₁ + 1) + 1 = c₁ + 2 by omega, Nat.mul_add, Nat.mul_comm q 2]
      have h2 : q * (1 + 1) = 2 * q := by rw [Nat.mul_comm]
      have h3 : 5 * q * (c₁ + c₂ + 1) = 5 * (q * c₁) + 5 * (q * c₂) + 5 * q := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_assoc 5, Nat.mul_assoc 5]
      have hc2 : c₂ ≤ q * c₂ := Nat.le_mul_of_pos_left c₂ (by omega)
      omega
    have hmul : q * ((q * (1 + 1) + 1) + c₂ + 1 + (q * ((c₁ + 1) + 1) + 1) + 1 + 1 + 1 + 1) ≤
        5 * q ^ 2 * (c₁ + c₂ + 1) := by
      calc q * _ ≤ q * (5 * q * (c₁ + c₂ + 1)) := Nat.mul_le_mul_left q hin
        _ = 5 * q ^ 2 * (c₁ + c₂ + 1) := by rw [hq2]; ac_rfl
    have h1 : 1 ≤ q ^ 2 * (c₁ + c₂ + 1) := Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (by omega)
    have h6 : 6 * (q ^ 2 * (c₁ + c₂ + 1)) ≤ q ^ 3 * (c₁ + c₂ + 1) := by
      rw [hq3, Nat.mul_assoc q]; exact Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_assoc 5] at hmul
    change q * ((q * (1 + 1) + 1) + c₂ + 1 + (q * ((c₁ + 1) + 1) + 1) + 1 + 1 + 1 + 1) + 1 ≤
      q ^ 3 * (c₁ + c₂ + 1)
    omega
  have hc2_le : c₂ * U ≤ (W + 16) ^ 3 * (c₁ + c₂ + 1) * U := Nat.mul_le_mul_right U
    (Nat.le_trans (by omega : c₂ ≤ c₁ + c₂ + 1) (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _))))
  exact ⟨hmod.Q₂, hmod.Q₁, hmod.hQ₂, hmod.hQ₁,
    zeroAbove_mono hmod.hzQ₂ (Nat.le_refl K_m) hc2_le,
    zeroAbove_mono hmod.hzQ₁ (Nat.le_refl K_m) hc2_le,
    fveceq_mono hcan hcost⟩

/-- Prefix product divisibility: `prodList (ps.take t) ∣ prodList ps`. -/
theorem prodList_take_dvd (ps : List Nat) (t : Nat) : prodList (ps.take t) ∣ prodList ps := by
  have h := congrArg prodList (List.take_append_drop t ps).symm
  rw [prodList_append] at h
  exact ⟨prodList (ps.drop t), h⟩

/-- In a duplicate-free list `ps`, `ps[t]` does not appear in `ps.take t`. -/
theorem not_mem_take_of_nodup : ∀ {ps : List Nat}, ps.Nodup → ∀ {t : Nat} (ht : t < ps.length),
    ps[t] ∉ ps.take t
  | [], _, _, ht => False.elim (by simp at ht)
  | _ :: _, _, 0, _ => by simp
  | _ :: rest, hnd, t + 1, ht => by
      rcases List.nodup_cons.mp hnd with ⟨hnm, hnd'⟩
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.mem_cons, not_or]
      exact ⟨fun heq => hnm (heq ▸ List.getElem_mem (by simp at ht; omega)),
        not_mem_take_of_nodup hnd' (by simp at ht; omega)⟩

/-- Iterated `barSz`: `barSzN W n M` applies `barSz W` `n` times to `M`. -/
def barSzN (W : Nat) : Nat → Nat → Nat
  | 0, M => M
  | n + 1, M => barSz W (barSzN W n M)

/-- Monotonicity of `barSzN` in `M`. -/
theorem barSzN_mono {W M₁ M₂ : Nat} : ∀ n, M₁ ≤ M₂ → barSzN W n M₁ ≤ barSzN W n M₂
  | 0, h => h
  | n + 1, h => barSz_mono (barSzN_mono n h)

/-- Step inflation `barSzN W n M ≤ barSzN W (n + k) M`. -/
theorem barSzN_le_add (W M n : Nat) : ∀ k, barSzN W n M ≤ barSzN W (n + k) M
  | 0 => Nat.le_refl _
  | k + 1 => Nat.le_trans (barSzN_le_add W M n k) (le_barSz W _).1

/-- `mulSz W (mulSz W M) ≤ barSz W M`. -/
theorem mulSz2_le_barSz (W M : Nat) : mulSz W (mulSz W M) ≤ barSz W M := by
  dsimp only [barSz]
  exact Nat.le_trans (mulSz_mono (mulSz_mono (Nat.le_trans (le_addSz W M).1 (le_addSz W _).1))) (le_mulSz W _).1

/-- `addSz W (mulSz W (mulSz W M)) ≤ barSz W M`. -/
theorem addSz_mulSz2_le_barSz (W M : Nat) : addSz W (mulSz W (mulSz W M)) ≤ barSz W M := by
  dsimp only [barSz]
  exact Nat.le_trans (addSz_le_mulSz W _)
    (mulSz_mono (mulSz_mono (mulSz_mono (Nat.le_trans (le_addSz W M).1 (le_addSz W _).1))))

/-- Additive composition of `barSzN`: `barSzN W a (barSzN W b M) = barSzN W (a + b) M`. -/
theorem barSzN_add (W M b : Nat) : ∀ a, barSzN W a (barSzN W b M) = barSzN W (a + b) M
  | 0 => by simp [barSzN]
  | a + 1 => by simp [barSzN, Nat.succ_add, barSzN_add W M b a]

/-- `addSz W (mulSz W M) ≤ barSz W M`. -/
theorem addSz_mulSz_le_barSz (W M : Nat) : addSz W (mulSz W M) ≤ barSz W M :=
  Nat.le_trans (addSz_le_mulSz W _) (mulSz2_le_barSz W M)

/-- `addSz W (addSz W (mulSz W M)) ≤ barSz W M`. -/
theorem addSz2_mulSz_le_barSz (W M : Nat) : addSz W (addSz W (mulSz W M)) ≤ barSz W M := by
  dsimp only [barSz]
  exact Nat.le_trans (addSz_mono (addSz_le_mulSz W _)) (Nat.le_trans (addSz_le_mulSz W _)
    (mulSz_mono (mulSz_mono (mulSz_mono (Nat.le_trans (le_addSz W M).1 (le_addSz W _).1)))))

/-- `4 * M + 5 ≤ addSz W M`. -/
theorem four_add_five_le_addSz (W M : Nat) : 4 * M + 5 ≤ addSz W M := by
  have h : 16 * (M + 2) ≤ addSz W M := by
    dsimp only [addSz]
    rw [Nat.mul_comm 16 (W + 2), Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- `orderBound W M ≤ addSz W M`. -/
theorem orderBound_le_addSz (W M : Nat) : orderBound W M ≤ addSz W M := by
  dsimp only [orderBound, addSz]
  have hmul : (W + 1) * (8 * M + 18) ≤ (W + 2) * (16 * (M + 2)) := Nat.mul_le_mul (by omega) (by omega)
  have hre : 16 * (W + 2) * (M + 2) = (W + 2) * (16 * (M + 2)) := by
    rw [Nat.mul_comm 16 (W + 2), Nat.mul_assoc]
  have h20 : (W + 1) * (8 * M + 18) + 20 ≤ (W + 2) * (16 * (M + 2)) := by
    have h2 : (W + 2) * (16 * (M + 2)) = (W + 1) * (16 * (M + 2)) + 16 * (M + 2) := by
      rw [show W + 2 = (W + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
    have h1 : (W + 1) * (8 * M + 18) ≤ (W + 1) * (16 * (M + 2)) := Nat.mul_le_mul_left _ (by omega)
    omega
  omega

/-- `(φ.and ψ).bSize ≤ addSz W M` when `φ.bSize ≤ M` and `ψ.bSize ≤ M`. -/
theorem bSize_and_le_addSz {W M : Nat} {φ ψ : BForm} (h1 : φ.bSize ≤ M) (h2 : ψ.bSize ≤ M) :
    (φ.and ψ).bSize ≤ addSz W M := by
  have h := four_add_five_le_addSz W M; dsimp only [BForm.bSize]; omega

private theorem sum3_le_bar1 {W a b c U : Nat} (ha : a ≤ U) (hb : b ≤ U) (hc : c ≤ U) :
    a + b + c ≤ (W + 16) ^ 1 * U := by
  rw [Nat.pow_one]
  exact Nat.le_trans (by omega : a + b + c ≤ 3 * U) (Nat.mul_le_mul_right U (by omega))

/-- Opaque-unit core of `frege_fmodeq_prodList_of_forall`: strictly linear in `ps.length` via
`fderives_chain_add_lt`. -/
private def frege_fmodeq_prodList_of_forall_core {W M M' K_P K_m S₀ S U : Nat} {Γ : BForm} {D : BVec W}
    (ps : List Nat) (hΓ : Γ.bSize ≤ M) (hD : D.maxSz M) (hM : 1 ≤ M) (hMM' : mulSz W M ≤ M')
    (hpr : ∀ p ∈ ps, IsPrime p) (hnd : ps.Nodup)
    (hP_KP : prodList ps < 2 ^ K_P) (hKM : K_P + 1 ≤ K_m)
    (hKPW : 4 * (K_P + 1) + 8 ≤ W) (hKmW : 2 * (K_m + 3 * K_P + 5) + 8 ≤ W)
    (hzD : ZeroAbove Γ D K_P S₀)
    (hmods : ∀ i (hi : i < ps.length), FModEq Γ ps[i] K_m M' D (zeroVec W) S)
    (hS0_U : S₀ ≤ U) (hS_U : S ≤ U)
    (hBar_U : barStep W (barSzN W 6 M') ≤ U) :
    FModEq Γ (prodList ps) (K_P + 1) (mulSz W M) D (zeroVec W)
      ((ps.length + 2) * (W + 16) ^ 195 * ((W + 16) ^ 150 * U)) := by
  have h4KPW : 4 * K_P + 8 ≤ W := by omega
  have h2KP1W : 2 * (K_P + 1) + 8 ≤ W := by omega
  have h2KP2W : 2 * (K_P + 2) + 8 ≤ W := by omega
  have h2KmW : 2 * (K_m + 3 * K_P + 4) + 8 ≤ W := by omega
  have hKP1_Km : (K_P + 1) + 1 ≤ K_m + 3 * K_P + 4 := by omega
  have hcut_le : (K_m + 1) + K_P + (K_P + 1) + K_P + 2 ≤ K_m + 3 * K_P + 4 := by omega
  have hKP_W : K_P ≤ W := by omega
  have h2KP_lt : ∀ a b : Nat, a < 2 ^ K_P → b < 2 ^ K_P → a * b + 1 < 2 ^ W := fun a b ha hb => by
    have h1 : (a + 1) * (b + 1) ≤ 2 ^ K_P * 2 ^ K_P := Nat.mul_le_mul ha hb
    rw [← Nat.pow_add] at h1
    have h2 : 2 ^ (K_P + K_P) + 2 ^ (K_P + K_P) ≤ 2 ^ W := by
      rw [← Nat.two_mul, Nat.mul_comm 2, ← Nat.pow_succ]; exact two_pow_le_two_pow (by omega)
    have hpos : 1 ≤ 2 ^ (K_P + K_P) := Nat.pow_pos (Nat.succ_pos _)
    have h3 : (a + 1) * (b + 1) = a * b + a + b + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    omega
  have hP_pos : 1 ≤ prodList ps := prodList_pos ps (fun p hp => by have := (hpr p hp).1; omega)
  let M_inv := addSz W (addSz W (mulSz W M'))
  let M_top := addSz W M_inv
  let M_top1 := mulSz W M_top
  let M_top2 := mulSz W M_top1
  let M_top3 := addSz W M_top2
  let M_top4 := addSz W (mulSz W M_top3)
  let M_top5 := barSzN W 5 M'
  have hM_M' : M ≤ M' := Nat.le_trans (le_mulSz W M).1 hMM'
  have hM'_1 : 1 ≤ M' := Nat.le_trans hM hM_M'
  have hM'_Minv : M' ≤ M_inv := Nat.le_trans (le_mulSz W M').1 (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1)
  have hMinv_top : M_inv ≤ M_top := (le_addSz W M_inv).1
  have hM_top : M ≤ M_top := Nat.le_trans hM_M' (Nat.le_trans hM'_Minv hMinv_top)
  have hM'_top : M' ≤ M_top := Nat.le_trans hM'_Minv hMinv_top
  have htop1 : 1 ≤ M_top := Nat.le_trans hM hM_top
  have htop_top1 : M_top ≤ M_top1 := (le_mulSz W M_top).1
  have htop1_1 : 1 ≤ M_top1 := (le_mulSz W M_top).2.2
  have htop1_top2 : M_top1 ≤ M_top2 := (le_mulSz W M_top1).1
  have htop2_1 : 1 ≤ M_top2 := (le_mulSz W M_top1).2.2
  have htop2_top3 : M_top2 ≤ M_top3 := (le_addSz W M_top2).1
  have htop3_1 : 1 ≤ M_top3 := Nat.le_trans htop2_1 htop2_top3
  have htop3_top4 : M_top3 ≤ M_top4 := Nat.le_trans (le_mulSz W M_top3).1 (le_addSz W _).1
  have hMinv_b1 : M_inv ≤ barSzN W 1 M' := addSz2_mulSz_le_barSz W M'
  have htop1_b2 : M_top1 ≤ barSzN W 2 M' :=
    Nat.le_trans (mulSz_mono (addSz_mono hMinv_b1)) (Nat.le_trans (mulSz_mono (le_addSz W _).1)
      (mulSz_addSz2_le_barSz W (barSzN W 1 M')))
  have htop3_b3 : M_top3 ≤ barSzN W 3 M' :=
    Nat.le_trans (addSz_mono (mulSz_mono htop1_b2)) (addSz_mulSz_le_barSz W (barSzN W 2 M'))
  have htop2_b3 : M_top2 ≤ barSzN W 3 M' := Nat.le_trans htop2_top3 htop3_b3
  have htop4_b4 : M_top4 ≤ barSzN W 4 M' :=
    Nat.le_trans (addSz_mono (mulSz_mono htop3_b3)) (addSz_mulSz_le_barSz W (barSzN W 3 M'))
  have hbarN : ∀ k ≤ 6, barStep W (barSzN W k M') ≤ U := fun k hk =>
    Nat.le_trans (barStep_mono (by
      have h := barSzN_le_add W M' k (6 - k); rw [show k + (6 - k) = 6 by omega] at h; exact h)) hBar_U
  have hdiv_le_U : ∀ {X : Nat}, X ≤ barSzN W 4 M' → barStep W (barSz W (mulSz W (mulSz W X))) ≤ U := fun hX =>
    Nat.le_trans (barStep_mono (barSz_mono (Nat.le_trans (mulSz_mono (mulSz_mono hX))
      (mulSz2_le_barSz W (barSzN W 4 M'))))) (hbarN 6 (by decide))
  have hrc_b4 : ruleCost (barSzN W 4 M') ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (barSzN_le_add W M' 4 2)
      (Nat.le_trans (le_barSz W _).1 (le_addSz W _).1))) (hbarN 6 (by decide))
  have hvs_b4 : vecStep W (barSzN W 4 M') ≤ U :=
    Nat.le_trans (vecStep_le_barStep (Nat.le_trans (barSzN_le_add W M' 4 1)
      (Nat.le_trans (le_barSz W _).1 (le_addSz W _).1))) (hbarN 5 (by decide))
  have hbar5 : barStep W M_top5 ≤ U := hbarN 5 (by decide)
  have htop5_1 : 1 ≤ M_top5 := Nat.le_trans hM'_1 (barSzN_le_add W M' 0 5)
  have hM'_b4 : M' ≤ barSzN W 4 M' := barSzN_le_add W M' 0 4
  have hM_b4 : M ≤ barSzN W 4 M' := Nat.le_trans hM_M' hM'_b4
  have htop_b4 : M_top ≤ barSzN W 4 M' := Nat.le_trans htop_top1 (Nat.le_trans htop1_b2 (barSzN_le_add W M' 2 2))
  have htop1_b4 : M_top1 ≤ barSzN W 4 M' := Nat.le_trans htop1_b2 (barSzN_le_add W M' 2 2)
  have htop2_b4 : M_top2 ≤ barSzN W 4 M' := Nat.le_trans htop2_b3 (barSzN_le_add W M' 3 1)
  have htop3_b4 : M_top3 ≤ barSzN W 4 M' := Nat.le_trans htop3_b3 (barSzN_le_add W M' 3 1)
  have hdivU_pow : ∀ {X Sx a : Nat}, X ≤ barSzN W 4 M' → Sx ≤ (W + 16) ^ a * U →
      divConstUnit W X Sx ≤ (W + 16) ^ (a + 1) * U := fun {X Sx a} hX hSx => by
    dsimp only [divConstUnit]
    have hUa : U ≤ (W + 16) ^ a * U := Nat.le_mul_of_pos_left U (Nat.pow_pos (Nat.succ_pos _))
    have h2 : Sx + barStep W (barSz W (mulSz W (mulSz W X))) ≤ 2 * (W + 16) ^ a * U := by
      rw [Nat.two_mul, Nat.add_mul]; exact Nat.add_le_add hSx (Nat.le_trans (hdiv_le_U hX) hUa)
    exact Nat.le_trans h2 (small_mul_pow_le (by decide))
  let inv : Nat → BForm := fun t => modEqForm W K_P (prodList (ps.take t)) D (zeroVec W)
  have hinv_sz : ∀ t ≤ ps.length, (inv t).bSize ≤ M_inv := fun t _ =>
    Nat.le_trans (bSize_modEqForm_le hD (maxSz_mono (maxSz_zeroVec W) hM) hM K_P _)
      (addSz_mono (addSz_mono (mulSz_mono hMM')))
  have hbase : FDerives Γ (inv 0) ((W + 16) ^ 85 * U) := by
    dsimp only [inv]; simp only [List.take_zero, prodList]
    have hD_b1 : D.maxSz (barSzN W 1 M') := maxSz_mono hD (Nat.le_trans hM_M' (barSzN_le_add W M' 0 1))
    have h0_b1 : (zeroVec W).maxSz (barSzN W 1 M') :=
      maxSz_mono (maxSz_zeroVec W) (Nat.le_trans hM'_1 (barSzN_le_add W M' 0 1))
    have hΓ_b1 : Γ.bSize ≤ barSzN W 1 M' := Nat.le_trans hΓ (Nat.le_trans hM_M' (barSzN_le_add W M' 0 1))
    have hb1_1 : 1 ≤ barSzN W 1 M' := Nat.le_trans hM'_1 (barSzN_le_add W M' 0 1)
    have hbar1 : barStep W (barSzN W 1 M') ≤ U := hbarN 1 (by decide)
    have h01 : (mulVecW (zeroVec W) (constVec W 1)).maxSz (barSzN W 1 M') :=
      maxSz_mono (maxSz_mulVecW_simple (maxSz_mono (maxSz_zeroVec W) hM'_1) (maxSz_mono (maxSz_constVec W 1) hM'_1))
        (mulSz_le_barSz W M')
    have hD1 : (mulVecW D (constVec W 1)).maxSz (barSzN W 1 M') :=
      maxSz_mono (maxSz_mulVecW_simple (maxSz_mono hD hM_M') (maxSz_mono (maxSz_constVec W 1) hM'_1))
        (mulSz_le_barSz W M')
    have hD01 : (addVecW D (mulVecW (zeroVec W) (constVec W 1))).maxSz (barSzN W 1 M') :=
      maxSz_mono (maxSz_addVecW_simple (maxSz_mono hD (Nat.le_trans hM_M' (le_mulSz W M').1))
        (maxSz_mulVecW_simple (maxSz_mono (maxSz_zeroVec W) hM'_1) (maxSz_mono (maxSz_constVec W 1) hM'_1)))
        (addSz_mulSz_le_barSz W M')
    have hD0 : (addVecW D (zeroVec W)).maxSz (barSzN W 1 M') :=
      maxSz_mono (maxSz_addVecW_simple (maxSz_mono hD hM_M') (maxSz_mono (maxSz_zeroVec W) hM'_1))
        (Nat.le_trans (addSz_le_mulSz W M') (mulSz_le_barSz W M'))
    have h0D1 : (addVecW (zeroVec W) (mulVecW D (constVec W 1))).maxSz (barSzN W 1 M') :=
      maxSz_mono (maxSz_addVecW_simple (maxSz_mono (maxSz_zeroVec W) (le_mulSz W M').2.2)
        (maxSz_mulVecW_simple (maxSz_mono hD hM_M') (maxSz_mono (maxSz_constVec W 1) hM'_1)))
        (addSz_mulSz_le_barSz W M')
    have h0D : (addVecW (zeroVec W) D).maxSz (barSzN W 1 M') :=
      maxSz_mono (maxSz_addVecW_simple (maxSz_mono (maxSz_zeroVec W) hM'_1) (maxSz_mono hD hM_M'))
        (Nat.le_trans (addSz_le_mulSz W M') (mulSz_le_barSz W M'))
    have sL := fveceq_trans_top hΓ_b1 hD01 hD0 hD_b1 hbar1
      (fveceq_add_cong_top hΓ_b1 hD_b1 hD_b1 h01 h0_b1 hbar1 (fveceq_refl_top D hΓ_b1 hD_b1 hbar1)
        (fveceq_mul_zeroL_top hΓ_b1 (maxSz_mono (maxSz_constVec W 1) hb1_1) hb1_1 hbar1))
      (fveceq_add_zeroR_top hΓ_b1 hD_b1 hb1_1 hbar1)
    have sR := fveceq_trans_top hΓ_b1 h0D1 h0D hD_b1 hbar1
      (fveceq_add_cong_top hΓ_b1 h0_b1 h0_b1 hD1 hD_b1 hbar1 (fveceq_refl_top _ hΓ_b1 h0_b1 hbar1)
        (fveceq_mul_oneR_top hΓ_b1 hD_b1 hb1_1 hbar1))
      (fveceq_add_zeroL_top hΓ_b1 hD_b1 hb1_1 hbar1)
    have sLR := fveceq_trans_top hΓ_b1 hD01 hD_b1 h0D1 hbar1 sL (fveceq_symm_top hΓ_b1 h0D1 hD_b1 hbar1 sR)
    have h1_mod : FModEq Γ 1 (K_P + 1) M' D (zeroVec W) ((W + 16) ^ 2 * U) :=
      ⟨zeroVec W, D, maxSz_mono (maxSz_zeroVec W) hM'_1, maxSz_mono hD hM_M',
        zeroAbove_mono (zeroAbove_zeroVec hΓ) (Nat.zero_le _)
          (Nat.le_trans (Nat.le_trans (ruleCost_mono hM_b4) hrc_b4)
              (Nat.le_mul_of_pos_left U (Nat.pow_pos (Nat.succ_pos _)))),
        zeroAbove_mono hzD (Nat.le_succ K_P)
            (Nat.le_trans hS0_U (Nat.le_mul_of_pos_left U (Nat.pow_pos (Nat.succ_pos _)))),
        fveceq_mono sLR (Nat.mul_le_mul_right U (by
          have h16 : 16 * (W + 16) ≤ (W + 16) ^ 2 := by simpa [Nat.pow_one] using bar_16_mul_pow W 1
          have h2m : (W + 16) * (1 + 1) = 2 * (W + 16) := by rw [Nat.mul_comm]
          omega))⟩
    have hpk := fmodeq_pack_rem hΓ hD (maxSz_mono (maxSz_zeroVec W) hM) hM hMM' (Nat.le_refl 1)
      (Nat.lt_of_le_of_lt hP_pos hP_KP) (Nat.le_refl _) h4KPW h2KP1W
      (zeroAbove_mono hzD (Nat.le_refl K_P) hS0_U)
      (zeroAbove_mono (zeroAbove_zeroVec hΓ) (Nat.zero_le K_P) (Nat.le_trans (ruleCost_mono hM_b4) hrc_b4)) h1_mod
    refine hpk.mono ?_
    have hd : divConstUnit W M' U ≤ (W + 16) ^ 1 * U :=
      hdivU_pow hM'_b4 (by rw [Nat.pow_zero, Nat.one_mul]; exact Nat.le_refl U)
    have hin : (W + 16) ^ 2 * U + divConstUnit W M' U ≤ 2 * (W + 16) ^ 2 * U := by
      rw [Nat.two_mul, Nat.add_mul]
      exact Nat.add_le_add_left (Nat.le_trans hd (Nat.mul_le_mul_right U (bar_pow_le (by decide)))) _
    exact Nat.le_trans (Nat.mul_le_mul_left _ hin) (pow_mul_small_le (a := 2) (b := 82) (by decide))
  have hstep : ∀ t < ps.length, FDerives (Γ.and (inv t)) (inv (t + 1)) ((W + 16) ^ 150 * ((W + 16) ^ 150 * U)) := by
    intro t ht
    let Γ' := Γ.and (inv t)
    let P_t := prodList (ps.take t)
    let q := ps[t]
    have hq_pr : IsPrime q := hpr q (List.getElem_mem ht)
    have hq_pos : 1 ≤ q := Nat.le_trans (by decide : 1 ≤ 2) hq_pr.1
    have hPt_dvd : P_t ∣ prodList ps := prodList_take_dvd ps t
    have hPt_pos : 1 ≤ P_t := prodList_pos _ (fun p hp => by have := (hpr p (List.mem_of_mem_take hp)).1; omega)
    have hPt_KP : P_t < 2 ^ K_P := Nat.lt_of_le_of_lt (Nat.le_of_dvd hP_pos hPt_dvd) hP_KP
    have hq_KP : q < 2 ^ K_P :=
        Nat.lt_of_le_of_lt (Nat.le_of_dvd hP_pos (dvd_prodList_of_mem (List.getElem_mem ht))) hP_KP
    have hq_KP1 : q < 2 ^ (K_P + 1) := Nat.lt_of_lt_of_le hq_KP (two_pow_le_two_pow (Nat.le_succ K_P))
    have hPtq_eq : prodList (ps.take (t + 1)) = P_t * q := by
      rw [List.take_succ_eq_append_getElem ht, prodList_append]; simp [prodList, P_t, q]
    have hPtq_KP : P_t * q < 2 ^ K_P :=
      Nat.lt_of_le_of_lt (Nat.le_of_dvd hP_pos (hPtq_eq ▸ prodList_take_dvd ps (t + 1))) hP_KP
    have hPtq_pos : 1 ≤ P_t * q := Nat.mul_pos hPt_pos hq_pos
    have hPtq_W : P_t * q < 2 ^ W := Nat.lt_of_lt_of_le hPtq_KP (two_pow_le_two_pow hKP_W)
    have hΓ'_top : Γ'.bSize ≤ M_top :=
      bSize_and_le_addSz (Nat.le_trans hΓ (Nat.le_trans hM_M' hM'_Minv)) (hinv_sz t (Nat.le_of_lt ht))
    have hΓ'_to_Γ : FDerives Γ' Γ (ruleCost M_top) := andEL_cost_le hΓ'_top
    have hΓ'_inv : FDerives Γ' (modEqForm W K_P P_t D (zeroVec W)) U :=
      (andER_cost_le hΓ'_top).mono (Nat.le_trans (ruleCost_mono htop_b4) hrc_b4)
    have hrc_top : ruleCost M_top ≤ U := Nat.le_trans (ruleCost_mono htop_b4) hrc_b4
    have hrc_4top : ruleCost (4 * M_top + 5) ≤ U :=
      Nat.le_trans (ruleCost_mono (Nat.le_trans (four_add_five_le_addSz W M_top)
        (Nat.le_trans (addSz_le_mulSz W M_top) htop1_b4))) hrc_b4
    have hzD' : ZeroAbove Γ' D K_P ((W + 16) ^ 1 * U) :=
      zeroAbove_mono (zeroAbove_pullback hΓ'_top (Nat.le_trans hΓ hM_top) (maxSz_mono hD hM_top) hΓ'_to_Γ hzD)
        (Nat.le_refl K_P) (sum3_le_bar1 hrc_top hS0_U hrc_4top)
    have hz0' : ZeroAbove Γ' (zeroVec W) K_P ((W + 16) ^ 1 * U) :=
      zeroAbove_mono (zeroAbove_zeroVec hΓ'_top) (Nat.zero_le K_P)
        (Nat.le_trans hrc_top (Nat.le_mul_of_pos_left U (bar_pow_pos W 1)))
    have hmod_Pt : FModEq Γ' P_t (K_P + 1) M_top1 D (zeroVec W) ((W + 16) ^ 43 * U) :=
      fmodeq_mono (fmodeq_unpack_rem (M := M_top) hΓ'_top (maxSz_mono hD hM_top) (maxSz_mono (maxSz_zeroVec W) htop1)
        htop1 hPt_pos hPt_KP h4KPW hzD' hz0' hΓ'_inv) (Nat.le_refl (K_P + 1)) (Nat.le_refl M_top1) (by
          have hd := hdivU_pow htop_b4 (Nat.le_refl ((W + 16) ^ 1 * U))
          have hin : U + divConstUnit W M_top ((W + 16) ^ 1 * U) ≤ 2 * (W + 16) ^ 2 * U := by
            have hU2 : U ≤ (W + 16) ^ 2 * U := Nat.le_mul_of_pos_left U (bar_pow_pos W 2)
            rw [Nat.two_mul, Nat.add_mul]; exact Nat.add_le_add hU2 hd
          exact Nat.le_trans (Nat.mul_le_mul_left _ hin) (pow_mul_small_le (a := 2) (b := 40) (by decide)))
    let Q := divConst W K_P P_t D
    have hQ_sz : Q.maxSz M_top1 := maxSz_divConst (maxSz_mono hD hM_top) htop1 K_P P_t
    have hdivQ := frege_div_of_fmodeq_zero (M := M_top) (M' := M_top1) hΓ'_top (maxSz_mono hD hM_top) htop1
      (Nat.le_refl M_top1) hPt_pos hPt_KP (Nat.le_refl _) h4KPW h2KP1W hzD' hmod_Pt
    have hzQ : ZeroAbove Γ' Q (K_P + 1) ((W + 16) ^ 38 * U) :=
      zeroAbove_mono hdivQ.1 (Nat.le_refl _) (Nat.le_trans (Nat.mul_le_mul_left _ (hdivU_pow htop_b4 (Nat.le_refl _)))
        (by rw [← Nat.mul_assoc, ← Nat.pow_add]; exact Nat.le_refl _))
    have hQPt_D : FVecEq Γ' (mulVecW Q (constVec W P_t)) D ((W + 16) ^ 114 * U) :=
      fveceq_mono hdivQ.2 (by
        have hd := hdivU_pow htop1_b4 (Nat.le_refl ((W + 16) ^ 1 * U))
        have hin : (W + 16) ^ 43 * U + divConstUnit W M_top1 ((W + 16) ^ 1 * U) ≤ 2 * (W + 16) ^ 43 * U := by
          rw [Nat.two_mul, Nat.add_mul]
          exact Nat.add_le_add_left (Nat.le_trans hd (Nat.mul_le_mul_right U (bar_pow_le (by decide)))) _
        exact Nat.le_trans (Nat.mul_le_mul_left _ hin) (pow_mul_small_le (a := 43) (b := 70) (by decide)))
    have hQPt_sz : (mulVecW Q (constVec W P_t)).maxSz M_top2 :=
      maxSz_mulVecW_simple hQ_sz (maxSz_mono (maxSz_constVec W P_t) htop1_1)
    have hΓ'_top2 : Γ'.bSize ≤ M_top2 := Nat.le_trans hΓ'_top (Nat.le_trans htop_top1 htop1_top2)
    have hD_top2 : D.maxSz M_top2 := maxSz_mono hD (Nat.le_trans hM_top (Nat.le_trans htop_top1 htop1_top2))
    have hD_q : FModEq Γ' q K_m M_top2 D (zeroVec W) ((W + 16) ^ 1 * U) :=
      fmodeq_mono (fmodeq_pullback (M := M_top2) hΓ'_top2
        (Nat.le_trans hΓ (Nat.le_trans hM_top (Nat.le_trans htop_top1 htop1_top2)))
        hD_top2 (maxSz_mono (maxSz_zeroVec W) htop2_1)
        (Nat.le_trans hM'_top (Nat.le_trans htop_top1 htop1_top2)) htop2_1 hΓ'_to_Γ (hmods t ht))
        (Nat.le_refl K_m) (Nat.le_trans hM'_top (Nat.le_trans htop_top1 htop1_top2))
        (sum3_le_bar1 hrc_top hS_U (Nat.le_trans (ruleCost_mono
          (Nat.le_trans (four_add_five_le_addSz W _) (Nat.le_trans (addSz2_mulSz_le_barSz W M_top2)
            (barSz_mono htop2_b3)))) hrc_b4))
    have hQPt_D_mod : FModEq Γ' q K_m M_top2 (mulVecW Q (constVec W P_t)) D ((W + 16) ^ 116 * U) :=
      fmodeq_of_fveceq_u hΓ'_top2 hQPt_sz hD_top2 htop2_1
        (Nat.le_trans (ruleCost_mono (Nat.le_trans (mulSz_mono htop2_b3) (mulSz_le_barSz W _))) hrc_b4)
        (Nat.le_trans (vecStep_mono (Nat.le_trans (mulSz_mono htop2_b3) (mulSz_le_barSz W _))) hvs_b4) hQPt_D
    have hQPt_q : FModEq Γ' q (K_m + 1) M_top3 (mulVecW Q (constVec W P_t)) (zeroVec W) ((W + 16) ^ 125 * U) :=
      fmodeq_mono (fmodeq_trans_u hΓ'_top2 hQPt_sz hD_top2 (maxSz_mono (maxSz_zeroVec W) htop2_1) htop2_1
        (Nat.le_trans (barStep_mono (Nat.le_trans (mulSz_mono htop3_b3) (mulSz_le_barSz W _))) (hbarN 4 (by decide)))
        hQPt_D_mod hD_q) (Nat.le_refl _) (Nat.le_refl _) (Nat.mul_le_mul_right U (bar_pow_le (by decide)))
    have hcop : Nat.gcd P_t q = 1 := by
      rw [Nat.gcd_comm]
      exact isPrime_coprime_prodList hq_pr (fun p hp => hpr p (List.mem_of_mem_take hp))
        (fun p hp heq => not_mem_take_of_nodup hnd ht (by dsimp only [q] at heq; rwa [← heq]))
    have hbez := bezoutPos_coprime hPt_pos hq_pos hcop
    let u := (bezoutPos P_t q).1; let v := (bezoutPos P_t q).2.1
    have hu_KP : u < 2 ^ K_P := Nat.lt_of_le_of_lt hbez.1 hq_KP
    have hv_KP : v < 2 ^ K_P := Nat.lt_of_le_of_lt hbez.2.1 hPt_KP
    have hQ_q : FModEq Γ' q (K_m + 3 * K_P + 4) M_top4 Q (zeroVec W) ((W + 16) ^ 140 * U) :=
      fmodeq_mono (frege_coprime_cancel_mod (M := M_top3) (Nat.le_trans hΓ'_top2 htop2_top3)
        (maxSz_mono hQ_sz (Nat.le_trans htop1_top2 htop2_top3)) htop3_1 hzQ hu_KP hv_KP
        (h2KP_lt u P_t hu_KP hPt_KP) (h2KP_lt v q hv_KP hq_KP) hbez.2.2 hQPt_q) hcut_le (Nat.le_refl _) (by
          have hbar_c : barStep W (barSz W (mulSz W M_top3)) ≤ U :=
            Nat.le_trans (barStep_mono (barSz_mono (Nat.le_trans (mulSz_mono htop3_b3) (mulSz_le_barSz W _)))) hbar5
          have h38 : (W + 16) ^ 38 * U ≤ (W + 16) ^ 125 * U := Nat.mul_le_mul_right U (bar_pow_le (by decide))
          have hU125 : U ≤ (W + 16) ^ 125 * U := Nat.le_mul_of_pos_left U (bar_pow_pos W 125)
          have hin : (W + 16) ^ 125 * U + (W + 16) ^ 38 * U + barStep W (barSz W (mulSz W M_top3)) ≤
              3 * (W + 16) ^ 125 * U := by
            have h3 : ∀ x : Nat, x + x + x = 3 * x := fun _ => by omega
            have hle := Nat.add_le_add (Nat.add_le_add (Nat.le_refl ((W + 16) ^ 125 * U)) h38)
                (Nat.le_trans hbar_c hU125)
            rw [h3, ← Nat.mul_assoc 3] at hle; exact hle
          exact Nat.le_trans (Nat.mul_le_mul_left _ hin) (pow_mul_small_le (a := 125) (b := 14) (by decide)))
    let R := divConst W (K_P + 1) q Q
    have hR_sz : R.maxSz M_top2 := maxSz_divConst hQ_sz htop1_1 (K_P + 1) q
    have hdivR := frege_div_of_fmodeq_zero (M := M_top1) (M' := M_top4)
      (Nat.le_trans hΓ'_top htop_top1) hQ_sz htop1_1 (Nat.le_trans htop2_top3 htop3_top4)
      hq_pos hq_KP1 hKP1_Km hKPW h2KmW hzQ hQ_q
    have hzR : ZeroAbove Γ' R (K_P + 2) ((W + 16) ^ 75 * U) :=
      zeroAbove_mono hdivR.1 (Nat.le_refl _) (Nat.le_trans (Nat.mul_le_mul_left _ (hdivU_pow htop1_b4 (Nat.le_refl _)))
        (by rw [← Nat.mul_assoc, ← Nat.pow_add]; exact Nat.le_refl _))
    have hRq_Q : FVecEq Γ' (mulVecW R (constVec W q)) Q ((W + 16) ^ 211 * U) :=
      fveceq_mono hdivR.2 (by
        have hd := hdivU_pow htop4_b4 (Nat.le_refl ((W + 16) ^ 38 * U))
        have hin : (W + 16) ^ 140 * U + divConstUnit W M_top4 ((W + 16) ^ 38 * U) ≤ 2 * (W + 16) ^ 140 * U := by
          rw [Nat.two_mul, Nat.add_mul]
          exact Nat.add_le_add_left (Nat.le_trans hd (Nat.mul_le_mul_right U (bar_pow_le (by decide)))) _
        exact Nat.le_trans (Nat.mul_le_mul_left _ hin) (pow_mul_small_le (a := 140) (b := 70) (by decide)))
    have hΓ'_5 : Γ'.bSize ≤ M_top5 := Nat.le_trans hΓ'_top (Nat.le_trans htop_b4 (barSzN_le_add W M' 4 1))
    have hR_5 : R.maxSz M_top5 := maxSz_mono hR_sz (Nat.le_trans htop2_b3 (barSzN_le_add W M' 3 2))
    have hQ_5 : Q.maxSz M_top5 := maxSz_mono hQ_sz (Nat.le_trans htop1_b4 (barSzN_le_add W M' 4 1))
    have hD_5 : D.maxSz M_top5 := maxSz_mono hD (Nat.le_trans hM_b4 (barSzN_le_add W M' 4 1))
    have h0_5 : (zeroVec W).maxSz M_top5 := maxSz_mono (maxSz_zeroVec W) htop5_1
    have hq_5 : (constVec W q).maxSz M_top5 := maxSz_mono (maxSz_constVec W q) htop5_1
    have hPt_5 : (constVec W P_t).maxSz M_top5 := maxSz_mono (maxSz_constVec W P_t) htop5_1
    have hPtq_5 : (constVec W (P_t * q)).maxSz M_top5 := maxSz_mono (maxSz_constVec W (P_t * q)) htop5_1
    have hqPt_5 : (mulVecW (constVec W q) (constVec W P_t)).maxSz M_top5 :=
      maxSz_mono (maxSz_mulVecW_simple (maxSz_constVec W q) (maxSz_constVec W P_t))
        (Nat.le_trans (mulSz_mono hM'_1) (Nat.le_trans (mulSz_le_barSz W M') (barSzN_le_add W M' 1 4)))
    have hRq_5 : (mulVecW R (constVec W q)).maxSz M_top5 :=
      maxSz_mono (maxSz_mulVecW_simple hR_sz (maxSz_mono (maxSz_constVec W q) htop2_1))
        (Nat.le_trans (mulSz_mono htop2_b3) (Nat.le_trans (mulSz_le_barSz W _) (barSzN_le_add W M' 4 1)))
    have hRPtq_5 : (mulVecW R (constVec W (P_t * q))).maxSz M_top5 :=
      maxSz_mono (maxSz_mulVecW_simple hR_sz (maxSz_mono (maxSz_constVec W (P_t * q)) htop2_1))
        (Nat.le_trans (mulSz_mono htop2_b3) (Nat.le_trans (mulSz_le_barSz W _) (barSzN_le_add W M' 4 1)))
    have hR_qPt_5 : (mulVecW R (mulVecW (constVec W q) (constVec W P_t))).maxSz M_top5 :=
      maxSz_mono (maxSz_mulVecW_simple hR_sz (maxSz_mono (maxSz_mulVecW_simple (maxSz_mono (maxSz_constVec W q) htop1_1)
        (maxSz_mono (maxSz_constVec W P_t) htop1_1)) (Nat.le_refl M_top2)))
        (Nat.le_trans (mulSz_mono htop2_b3) (Nat.le_trans (mulSz_le_barSz W _) (barSzN_le_add W M' 4 1)))
    have hRq_Pt_5 : (mulVecW (mulVecW R (constVec W q)) (constVec W P_t)).maxSz M_top5 :=
      maxSz_mono (maxSz_mulVecW_simple (maxSz_mulVecW_simple hR_sz (maxSz_mono (maxSz_constVec W q) htop2_1))
        (maxSz_mono (maxSz_constVec W P_t) (le_mulSz W M_top2).2.2))
        (Nat.le_trans (mulSz_mono (mulSz_mono htop2_b3)) (Nat.le_trans (mulSz2_le_barSz W _) (barSzN_le_add W M' 4 1)))
    have hQPt_5 : (mulVecW Q (constVec W P_t)).maxSz M_top5 :=
      maxSz_mono hQPt_sz (Nat.le_trans htop2_b3 (barSzN_le_add W M' 3 2))
    have hc_qp : FVecEq Γ' (mulVecW (constVec W q) (constVec W P_t)) (constVec W (P_t * q)) (1 * U) := by
      have h0 := frege_mulVecW_constVec (W := W) (M :=
          M_top4) (Nat.le_trans hΓ'_top2 (Nat.le_trans htop2_top3 htop3_top4))
        (Nat.le_trans htop3_1 htop3_top4) q P_t
      rw [Nat.mul_comm q P_t, Nat.mod_eq_of_lt hPtq_W] at h0
      exact fveceq_mono h0 (by
        rw [Nat.one_mul]
        exact Nat.le_trans (constCost_le_barStep (Nat.le_trans (mulSz_mono htop4_b4) (mulSz_le_barSz W _)))
          (hbarN 4 (by decide)))
    have h1 := fveceq_mul_cong_top hΓ'_5 hR_5 hR_5 hPtq_5 hqPt_5 htop5_1 hbar5
      (fveceq_refl_top R hΓ'_5 hR_5 hbar5) (fveceq_symm_top hΓ'_5 hqPt_5 hPtq_5 hbar5 hc_qp)
    have h2 := fveceq_symm_top hΓ'_5 hRq_Pt_5 hR_qPt_5 hbar5 (fveceq_mul_assoc_top hΓ'_5 hR_5 hq_5 hPt_5 htop5_1 hbar5)
    have h3 := fveceq_mul_cong_top hΓ'_5 hRq_5 hQ_5 hPt_5 hPt_5 htop5_1 hbar5 hRq_Q
      (fveceq_refl_top _ hΓ'_5 hPt_5 hbar5)
    have hRPtq_D : FVecEq Γ' (mulVecW R (constVec W (P_t * q))) D ((W + 16) ^ 216 * U) := by
      have h12 := fveceq_trans_top hΓ'_5 hRPtq_5 hR_qPt_5 hRq_Pt_5 hbar5 h1 h2
      have h123 := fveceq_trans_top hΓ'_5 hRPtq_5 hRq_Pt_5 hQPt_5 hbar5 h12 h3
      refine fveceq_mono (fveceq_trans_top hΓ'_5 hRPtq_5 hQPt_5 hD_5 hbar5 h123 hQPt_D) (Nat.mul_le_mul_right U ?_)
      have h211 : (W + 16) ^ 3 * ((W + 16) ^ 211 + 1) ≤ 2 * (W + 16) ^ 214 := by
        rw [Nat.mul_add, Nat.mul_one, ← Nat.pow_add, Nat.two_mul]
        exact Nat.add_le_add_left (bar_pow_le (by decide)) _
      have h114 : (W + 16) ^ 114 ≤ (W + 16) ^ 214 := bar_pow_le (by decide)
      have h3_le : (W + 16) ^ 3 * (1 + (1 + 1)) ≤ 3 * (W + 16) ^ 214 := by
        rw [Nat.mul_comm _ 3]; exact Nat.mul_le_mul_left 3 (bar_pow_le (by decide))
      have h1_le : 1 ≤ (W + 16) ^ 214 := bar_pow_pos W 214
      have h16_1 : 16 * (W + 16) ^ 214 ≤ (W + 16) ^ 215 := bar_16_mul_pow W 214
      have h215 : (W + 16) ^ 215 ≤ (W + 16) ^ 216 := bar_pow_le (by decide)
      omega
    have h0Ptq_5 : (mulVecW (zeroVec W) (constVec W (P_t * q))).maxSz M_top5 :=
      maxSz_mono (maxSz_mulVecW_simple (maxSz_zeroVec W) (maxSz_constVec W (P_t * q)))
        (Nat.le_trans (mulSz_mono hM'_1) (Nat.le_trans (mulSz_le_barSz W M') (barSzN_le_add W M' 1 4)))
    have hD_0Ptq_5 : (addVecW D (mulVecW (zeroVec W) (constVec W (P_t * q)))).maxSz M_top5 :=
      maxSz_mono (maxSz_addVecW_simple (maxSz_mono hD (Nat.le_trans hM_b4 (le_mulSz W _).1))
        (maxSz_mulVecW_simple (maxSz_mono (maxSz_zeroVec W) (Nat.le_trans hM'_1 hM'_b4))
          (maxSz_mono (maxSz_constVec W (P_t * q)) (Nat.le_trans hM'_1 hM'_b4)))) (addSz_mulSz_le_barSz W _)
    have hD0_5 : (addVecW D (zeroVec W)).maxSz M_top5 :=
      maxSz_mono (maxSz_addVecW_simple (maxSz_mono hD hM_b4) (maxSz_mono (maxSz_zeroVec W) (Nat.le_trans hM'_1 hM'_b4)))
        (Nat.le_trans (addSz_le_mulSz W _) (mulSz_le_barSz W _))
    have h0_RPtq_5 : (addVecW (zeroVec W) (mulVecW R (constVec W (P_t * q)))).maxSz M_top5 :=
      maxSz_mono (maxSz_addVecW_simple (maxSz_mono (maxSz_zeroVec W) (le_mulSz W M_top2).2.2)
        (maxSz_mulVecW_simple hR_sz (maxSz_mono (maxSz_constVec W (P_t * q)) htop2_1)))
        (Nat.le_trans (addSz_mono (mulSz_mono htop2_b3)) (Nat.le_trans (addSz_mulSz_le_barSz W _)
            (barSzN_le_add W M' 4 1)))
    have sL := fveceq_trans_top hΓ'_5 hD_0Ptq_5 hD0_5 hD_5 hbar5
      (fveceq_add_cong_top hΓ'_5 hD_5 hD_5 h0Ptq_5 h0_5 hbar5 (fveceq_refl_top D hΓ'_5 hD_5 hbar5)
        (fveceq_mul_zeroL_top hΓ'_5 hPtq_5 htop5_1 hbar5)) (fveceq_add_zeroR_top hΓ'_5 hD_5 htop5_1 hbar5)
    have sR := fveceq_trans_top hΓ'_5 h0_RPtq_5 hRPtq_5 hD_5 hbar5
      (fveceq_add_zeroL_top hΓ'_5 hRPtq_5 htop5_1 hbar5) hRPtq_D
    have sLR := fveceq_trans_top hΓ'_5 hD_0Ptq_5 hD_5 h0_RPtq_5 hbar5 sL (fveceq_symm_top hΓ'_5 h0_RPtq_5 hD_5 hbar5 sR)
    have hmod_Ptq : FModEq Γ' (P_t * q) (K_P + 2) M_top2 D (zeroVec W) ((W + 16) ^ 217 * U) :=
      ⟨zeroVec W, R, maxSz_mono (maxSz_zeroVec W) htop2_1, hR_sz,
        zeroAbove_mono (zeroAbove_zeroVec hΓ'_top) (Nat.zero_le _)
          (Nat.le_trans hrc_top (Nat.le_mul_of_pos_left U (bar_pow_pos W 217))),
        zeroAbove_mono hzR (Nat.le_refl _) (Nat.mul_le_mul_right U (bar_pow_le (by decide))),
        fveceq_mono sLR (Nat.mul_le_mul_right U (by
          have h1 : (W + 16) * (1 + 1) ≤ 2 * (W + 16) ^ 216 := by
            rw [Nat.mul_comm _ 2]
            exact Nat.mul_le_mul_left 2
              (by simpa [Nat.pow_one] using bar_pow_le (W := W) (show 1 ≤ 216 by decide))
          have h1_le : 1 ≤ (W + 16) ^ 216 := bar_pow_pos W 216
          have h16 : 16 * (W + 16) ^ 216 ≤ (W + 16) ^ 217 := bar_16_mul_pow W 216
          omega))⟩
    have hpk := fmodeq_pack_rem (M := M_top) (M' := M_top2) hΓ'_top (maxSz_mono hD hM_top)
      (maxSz_mono (maxSz_zeroVec W) htop1) htop1 htop1_top2 hPtq_pos hPtq_KP (Nat.le_succ _) h4KPW h2KP2W
      hzD' hz0' hmod_Ptq
    have hpk' : FDerives Γ' (inv (t + 1)) ((W + 16) ^ 150 * ((W + 16) ^ 150 * U)) := by
      dsimp only [inv]; rw [hPtq_eq]
      refine hpk.mono ?_
      have hd := hdivU_pow htop2_b4 (Nat.le_refl ((W + 16) ^ 1 * U))
      have hin : (W + 16) ^ 217 * U + divConstUnit W M_top2 ((W + 16) ^ 1 * U) ≤ 2 * (W + 16) ^ 217 * U := by
        rw [Nat.two_mul, Nat.add_mul]
        exact Nat.add_le_add_left (Nat.le_trans hd (Nat.mul_le_mul_right U (bar_pow_le (by decide)))) _
      have hsplit : (W + 16) ^ 217 = (W + 16) ^ 67 * (W + 16) ^ 150 := by rw [← Nat.pow_add]
      have hre : ∀ a b c : Nat, 2 * (a * b) * c = 2 * a * (b * c) := fun _ _ _ => by ac_rfl
      have hin' : (W + 16) ^ 217 * U + divConstUnit W M_top2 ((W + 16) ^ 1 * U) ≤
          2 * (W + 16) ^ 67 * ((W + 16) ^ 150 * U) := by
        refine Nat.le_trans hin ?_; rw [hsplit, hre]; exact Nat.le_refl _
      exact Nat.le_trans (Nat.mul_le_mul_left _ hin') (pow_mul_small_le (a := 67) (b := 82) (by decide))
    exact hpk'
  have hchain := fderives_chain_add_lt inv hΓ hinv_sz hbase hstep ps.length (Nat.le_refl _)
  let U150 := (W + 16) ^ 150 * U
  have hU_U150 : U ≤ U150 := Nat.le_mul_of_pos_left U (bar_pow_pos W 150)
  have hchain_fin : FDerives Γ (modEqForm W K_P (prodList ps) D (zeroVec W)) ((ps.length + 1) * (W + 16) ^ 151 * U150)
      := by
    dsimp only [inv] at hchain; rw [List.take_length] at hchain
    refine hchain.mono ?_
    have hlin : 3610 * (M + 2 * M_inv) + 7120 ≤ U :=
      Nat.le_trans (by
        have h1 : M ≤ barSzN W 4 M' := hM_b4
        have h2 : M_inv ≤ barSzN W 4 M' := Nat.le_trans hMinv_b1 (barSzN_le_add W M' 1 3)
        dsimp only [ruleCost]; omega : 3610 * (M + 2 * M_inv) + 7120 ≤ ruleCost (barSzN W 4 M')) hrc_b4
    have hstep_le : (W + 16) ^ 150 * U150 + 3610 * (M + 2 * M_inv) + 7120 ≤ (W + 16) ^ 151 * U150 := by
      have hU_hi : U ≤ (W + 16) ^ 150 * U150 := Nat.le_trans hU_U150 (Nat.le_mul_of_pos_left U150 (bar_pow_pos W 150))
      have h2 : (W + 16) ^ 150 * U150 + (3610 * (M + 2 * M_inv) + 7120) ≤ 2 * (W + 16) ^ 150 * U150 := by
        rw [Nat.two_mul ((W + 16) ^ 150), Nat.add_mul ((W + 16) ^ 150) _ U150]
        exact Nat.add_le_add_left (Nat.le_trans hlin hU_hi) _
      rw [Nat.add_assoc]
      exact Nat.le_trans h2 (small_mul_pow_le (by decide))
    have h85 : (W + 16) ^ 85 * U ≤ (W + 16) ^ 151 * U150 :=
      Nat.le_trans (Nat.mul_le_mul_right U (bar_pow_le (by decide))) (Nat.mul_le_mul_left _ hU_U150)
    have hsum_eq : (W + 16) ^ 151 * U150 + ps.length * ((W + 16) ^ 151 * U150) = (ps.length + 1) * (W + 16)
        ^ 151 * U150 := by
      rw [Nat.add_mul ps.length 1, Nat.one_mul, Nat.add_mul, Nat.mul_assoc ps.length, Nat.add_comm]
    exact Nat.le_trans (Nat.add_le_add h85 (Nat.mul_le_mul_left _ hstep_le)) (Nat.le_of_eq hsum_eq)
  have hun := fmodeq_unpack_rem (M := M) hΓ hD (maxSz_mono (maxSz_zeroVec W) hM) hM hP_pos hP_KP h4KPW
    (zeroAbove_mono hzD (Nat.le_refl K_P) hS0_U)
    (zeroAbove_mono (zeroAbove_zeroVec hΓ) (Nat.zero_le K_P) (Nat.le_trans (ruleCost_mono hM_b4) hrc_b4)) hchain_fin
  refine fmodeq_mono hun (Nat.le_refl _) (Nat.le_refl _) ?_
  have hd : divConstUnit W M U ≤ (W + 16) ^ 1 * U :=
    hdivU_pow hM_b4 (by rw [Nat.pow_zero, Nat.one_mul]; exact Nat.le_refl U)
  have hd151 : divConstUnit W M U ≤ (W + 16) ^ 151 * U150 :=
    Nat.le_trans hd (Nat.le_trans (Nat.mul_le_mul_right U (bar_pow_le (by decide))) (Nat.mul_le_mul_left _ hU_U150))
  have hsum : (ps.length + 1) * (W + 16) ^ 151 * U150 + divConstUnit W M U ≤ (ps.length + 2) * (W + 16)
      ^ 151 * U150 := by
    have hre : (ps.length + 2) * (W + 16) ^ 151 * U150 = (ps.length + 1) * (W + 16) ^ 151 * U150 + (W + 16)
        ^ 151 * U150 := by
      rw [show ps.length + 2 = (ps.length + 1) + 1 by omega, Nat.add_mul _ 1, Nat.one_mul, Nat.add_mul]
    rw [hre]; exact Nat.add_le_add_left hd151 _
  calc (W + 16) ^ 40 * ((ps.length + 1) * (W + 16) ^ 151 * U150 + divConstUnit W M U)
      ≤ (W + 16) ^ 40 * ((ps.length + 2) * (W + 16) ^ 151 * U150) := Nat.mul_le_mul_left _ hsum
    _ = (ps.length + 2) * (W + 16) ^ 191 * U150 := by
        rw [← Nat.mul_assoc ((W + 16) ^ 40), Nat.mul_left_comm ((W + 16) ^ 40), ← Nat.pow_add]
    _ ≤ (ps.length + 2) * (W + 16) ^ 195 * U150 :=
        Nat.mul_le_mul_right U150 (Nat.mul_le_mul_left _ (bar_pow_le (by decide)))

/-- Propositional product divisibility in Frege: if `D` is zero above `K_P` and `D ≡ 0 (mod ps[i])`
for every prime `ps[i]` in a duplicate-free prime list `ps`, then `D ≡ 0 (mod prodList ps)` with
proof size linear in `ps.length` and polynomial in `W`. -/
def frege_fmodeq_prodList_of_forall {W M M' K_P K_m S₀ S : Nat} {Γ : BForm} {D : BVec W}
    (ps : List Nat) (hΓ : Γ.bSize ≤ M) (hD : D.maxSz M) (hM : 1 ≤ M) (hMM' : mulSz W M ≤ M')
    (hpr : ∀ p ∈ ps, IsPrime p) (hnd : ps.Nodup)
    (hP_KP : prodList ps < 2 ^ K_P) (hKM : K_P + 1 ≤ K_m)
    (hKPW : 4 * (K_P + 1) + 8 ≤ W) (hKmW : 2 * (K_m + 3 * K_P + 5) + 8 ≤ W)
    (hzD : ZeroAbove Γ D K_P S₀)
    (hmods : ∀ i (hi : i < ps.length), FModEq Γ ps[i] K_m M' D (zeroVec W) S) :
    let U := S₀ + S + barStep W (barSzN W 6 M')
    FModEq Γ (prodList ps) (K_P + 1) (mulSz W M) D (zeroVec W)
      ((ps.length + 2) * (W + 16) ^ 195 * ((W + 16) ^ 150 * U)) :=
  frege_fmodeq_prodList_of_forall_core ps hΓ hD hM hMM' hpr hnd hP_KP hKM hKPW hKmW hzD hmods
    (Nat.le_trans (Nat.le_add_right S₀ S) (Nat.le_add_right _ _))
    (Nat.le_trans (Nat.le_add_left S S₀) (Nat.le_add_right _ _))
    (Nat.le_add_left _ _)

/-- Ordered branch of CRT uniqueness: under `Γ ∧ ltVec A B`, congruence modulo every prime in `ps`
and bounds `< prodList ps` imply `FVecEq (Γ.and (ltVec A B)) A B`. -/
private theorem crt_unique_ordered {W M M' K_P K_m S₁ S₂ U : Nat} {Γ : BForm} {A B : BVec W}
    (ps : List Nat) (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hM : 1 ≤ M)
    (hMM' : mulSz W M ≤ M') (hpr : ∀ p ∈ ps, IsPrime p) (hnd : ps.Nodup)
    (hP_KP : prodList ps < 2 ^ K_P) (hKM : K_P + 1 ≤ K_m)
    (hKPW : 4 * (K_P + 1) + 8 ≤ W) (hKmW : 2 * (K_m + 3 * K_P + 5) + 8 ≤ W)
    (hAlt : FDerives Γ (ltVec A (constVec W (prodList ps))) S₁)
    (hBlt : FDerives Γ (ltVec B (constVec W (prodList ps))) S₁)
    (hmods : ∀ i (hi : i < ps.length), FModEq Γ ps[i] K_m M' A B S₂)
    (hS1 : S₁ ≤ U) (hS2 : S₂ ≤ U) (hBar8 : barStep W (barSzN W 8 M') ≤ U) :
    FVecEq (Γ.and (ltVec A B)) A B ((ps.length + 2) * (W + 16) ^ 220 * ((W + 16) ^ 150 * U)) := by
  have hKP_W : K_P ≤ W := by omega
  have h2KP1_W : 2 * (K_P + 1) + 4 ≤ W := by omega
  have hP_pos : 1 ≤ prodList ps := prodList_pos ps (fun p hp => by have := (hpr p hp).1; omega)
  have hP_KP1 : prodList ps < 2 ^ (K_P + 1) := Nat.lt_of_lt_of_le hP_KP (two_pow_le_two_pow (Nat.le_succ K_P))
  have hP_W : prodList ps < 2 ^ W := Nat.lt_of_lt_of_le hP_KP (two_pow_le_two_pow hKP_W)
  let Γ' := Γ.and (ltVec A B)
  let D := subVecW B A
  let M1 := addSz W M
  let M2 := addSz W M1
  let M_sub := barSzN W 1 M'
  let M'_sub := barSzN W 2 M'
  let M3 := barSzN W 3 M'
  have hM_M' : M ≤ M' := Nat.le_trans (le_mulSz W M).1 hMM'
  have hM'_1 : 1 ≤ M' := Nat.le_trans hM hM_M'
  have hM1_M' : M1 ≤ M' := Nat.le_trans (addSz_le_mulSz W M) hMM'
  have hM2_sub : M2 ≤ M_sub :=
    Nat.le_trans (addSz_mono hM1_M') (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSz W M'))
  have hMsub_1 : 1 ≤ M_sub := Nat.le_trans hM'_1 (barSzN_le_add W M' 0 1)
  have hMsub_M'sub : mulSz W M_sub ≤ M'_sub := mulSz_le_barSz W M_sub
  have hM'sub_1 : 1 ≤ M'_sub := Nat.le_trans hM'_1 (barSzN_le_add W M' 0 2)
  have hM'sub_M3 : M'_sub ≤ M3 := barSzN_le_add W M' 2 1
  have hM3_1 : 1 ≤ M3 := Nat.le_trans hM'_1 (barSzN_le_add W M' 0 3)
  have hM_M2 : M ≤ M2 := Nat.le_trans (le_addSz W M).1 (le_addSz W M1).1
  have hM_sub : M ≤ M_sub := Nat.le_trans hM_M2 hM2_sub
  have hM_M'sub : M ≤ M'_sub := Nat.le_trans hM_sub (barSzN_le_add W M' 1 1)
  have hM_M3 : M ≤ M3 := Nat.le_trans hM_M'sub hM'sub_M3
  have hbarN : ∀ k ≤ 8, barStep W (barSzN W k M') ≤ U := fun k hk =>
    Nat.le_trans (barStep_mono (by
      have h := barSzN_le_add W M' k (8 - k); rw [show k + (8 - k) = 8 by omega] at h; exact h)) hBar8
  have hrc_M3 : ruleCost M3 ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (barSzN_le_add W M' 3 1)
      (Nat.le_trans (le_barSz W _).1 (le_addSz W _).1))) (hbarN 4 (by decide))
  have hrc7_M3 : ruleCost7 (orderBound W M3) ≤ U :=
    Nat.le_trans (ruleCost7_orderBound_le_barStep (Nat.le_trans (barSzN_le_add W M' 3 1)
      (Nat.le_trans (le_barSz W _).1 (le_addSz W _).1))) (hbarN 4 (by decide))
  have hltAB_M1 : (ltVec A B).bSize ≤ M1 := bSize_ltVec_addSz hA hB
  have hΓ'_M2 : Γ'.bSize ≤ M2 := bSize_and_le_addSz (Nat.le_trans hΓ (le_addSz W M).1) hltAB_M1
  have hΓ'_sub : Γ'.bSize ≤ M_sub := Nat.le_trans hΓ'_M2 hM2_sub
  have hΓ'_M'sub : Γ'.bSize ≤ M'_sub := Nat.le_trans hΓ'_sub (barSzN_le_add W M' 1 1)
  have hΓ'_M3 : Γ'.bSize ≤ M3 := Nat.le_trans hΓ'_M'sub hM'sub_M3
  have hD_M1 : D.maxSz M1 := BonetPitassiRazCRTModExp.maxSz_subVecW_simple hB hA
  have hD_sub : D.maxSz M_sub := maxSz_mono hD_M1 (Nat.le_trans hM1_M' (barSzN_le_add W M' 0 1))
  have hD_M'sub : D.maxSz M'_sub := maxSz_mono hD_sub (barSzN_le_add W M' 1 1)
  have hD_M3 : D.maxSz M3 := maxSz_mono hD_M'sub hM'sub_M3
  have hΓ'_Γ : FDerives Γ' Γ U :=
    (andEL_cost_le hΓ'_M2).mono
      (Nat.le_trans (ruleCost_mono (Nat.le_trans hM2_sub (barSzN_le_add W M' 1 2))) hrc_M3)
  have hAB : FDerives Γ' (ltVec A B) U :=
    (andER_cost_le hΓ'_M2).mono
      (Nat.le_trans (ruleCost_mono (Nat.le_trans hM2_sub (barSzN_le_add W M' 1 2))) hrc_M3)
  have hW1_16 : W + 1 ≤ W + 16 := Nat.add_le_add_left (by decide) W
  have h2W4_16 : 2 * W + 4 ≤ 2 * (W + 16) := by
    have : 2 * (W + 16) = 2 * W + 32 := by rw [Nat.mul_add]
    omega
  have hnBA : FDerives Γ' (.neg (ltVec B A)) ((W + 16) ^ 2 * U) := by
    refine (frege_ltVec_asymm hΓ'_M2 (maxSz_mono hA hM_M2) (maxSz_mono hB hM_M2) hAB).mono ?_
    have hrc7 : ruleCost7 (orderBound W (addSz W M2)) ≤ U :=
      Nat.le_trans (ruleCost7_mono (orderBound_mono (Nat.le_trans (addSz_mono hM2_sub)
        (Nat.le_trans (le_addSz W _).1 (Nat.le_trans (addSz2_le_barSz W M_sub) (barSzN_le_add W M' 2 1)))))) hrc7_M3
    have h1 : U + (2 * W + 8) * ruleCost7 (orderBound W (addSz W M2)) ≤ (2 * W + 9) * U := by
      have hm := Nat.mul_le_mul_left (2 * W + 8) hrc7
      have hre : (2 * W + 9) * U = U + (2 * W + 8) * U := by
        rw [show 2 * W + 9 = 1 + (2 * W + 8) by omega, Nat.add_mul 1 (2 * W + 8), Nat.one_mul]
      rw [hre]; exact Nat.add_le_add_left hm U
    have h2 : 2 * W + 9 ≤ (W + 16) ^ 2 := by
      have h16 : 16 * (W + 16) ≤ (W + 16) ^ 2 := by simpa [Nat.pow_one] using bar_16_mul_pow W 1
      omega
    exact Nat.le_trans h1 (Nat.mul_le_mul_right U h2)
  have hAlt' : FDerives Γ' (ltVec A (constVec W (prodList ps))) ((W + 16) ^ 1 * U) :=
    (fderives_pullback hΓ'_M2 (Nat.le_trans hΓ hM_M2)
      (Nat.le_trans (bSize_ltVec_addSz hA (maxSz_mono (maxSz_constVec W _) hM)) (le_addSz W M1).1) hΓ'_Γ hAlt).mono
      (sum3_le_bar1 (Nat.le_refl U) hS1 (Nat.le_trans (ruleCost_mono (Nat.le_trans hM2_sub (barSzN_le_add W M' 1 2)))
          hrc_M3))
  have hBlt' : FDerives Γ' (ltVec B (constVec W (prodList ps))) ((W + 16) ^ 1 * U) :=
    (fderives_pullback hΓ'_M2 (Nat.le_trans hΓ hM_M2)
      (Nat.le_trans (bSize_ltVec_addSz hB (maxSz_mono (maxSz_constVec W _) hM)) (le_addSz W M1).1) hΓ'_Γ hBlt).mono
      (sum3_le_bar1 (Nat.le_refl U) hS1 (Nat.le_trans (ruleCost_mono (Nat.le_trans hM2_sub (barSzN_le_add W M' 1 2)))
          hrc_M3))
  have hzA' : ZeroAbove Γ' A K_P ((W + 16) ^ 2 * U) :=
    zeroAbove_mono (zeroAbove_of_lt_constVec_strict hΓ'_M2 (maxSz_mono hA hM_M2) (Nat.le_trans hM hM_M2)
      hP_KP hKP_W hAlt') (Nat.le_refl K_P) (by
        have hrc7 : ruleCost7 (orderBound W M2) ≤ U :=
          Nat.le_trans (ruleCost7_mono (orderBound_mono (Nat.le_trans hM2_sub (barSzN_le_add W M' 1 2)))) hrc7_M3
        have h1 : (W + 16) ^ 1 * U + (W + 1) * ruleCost7 (orderBound W M2) ≤ 2 * (W + 16) * U := by
          rw [Nat.pow_one, Nat.two_mul (W + 16), Nat.add_mul (W + 16) (W + 16) U]
          exact Nat.add_le_add_left (Nat.mul_le_mul hW1_16 hrc7) _
        exact Nat.le_trans h1
          (by simpa [Nat.pow_one] using small_mul_pow_le (W := W) (a := 1) (c := 2) (U := U) (by decide)))
  have hzB' : ZeroAbove Γ' B K_P ((W + 16) ^ 2 * U) :=
    zeroAbove_mono (zeroAbove_of_lt_constVec_strict hΓ'_M2 (maxSz_mono hB hM_M2) (Nat.le_trans hM hM_M2)
      hP_KP hKP_W hBlt') (Nat.le_refl K_P) (by
        have hrc7 : ruleCost7 (orderBound W M2) ≤ U :=
          Nat.le_trans (ruleCost7_mono (orderBound_mono (Nat.le_trans hM2_sub (barSzN_le_add W M' 1 2)))) hrc7_M3
        have h1 : (W + 16) ^ 1 * U + (W + 1) * ruleCost7 (orderBound W M2) ≤ 2 * (W + 16) * U := by
          rw [Nat.pow_one, Nat.two_mul (W + 16), Nat.add_mul (W + 16) (W + 16) U]
          exact Nat.add_le_add_left (Nat.mul_le_mul hW1_16 hrc7) _
        exact Nat.le_trans h1
          (by simpa [Nat.pow_one] using small_mul_pow_le (W := W) (a := 1) (c := 2) (U := U) (by decide)))
  have hzD' : ZeroAbove Γ' D K_P ((W + 16) ^ 4 * U) :=
    zeroAbove_mono (frege_subVecW_zeroAbove hΓ'_M2 (maxSz_mono hA hM_M2) (maxSz_mono hB hM_M2) hzA' hzB' hnBA)
      (Nat.le_refl K_P) (by
        have hrc7 : ruleCost7 (orderBound W M2) ≤ (W + 16) ^ 2 * U :=
          Nat.le_trans (Nat.le_trans (ruleCost7_mono (orderBound_mono (Nat.le_trans hM2_sub (barSzN_le_add W M' 1
              2)))) hrc7_M3)
            (Nat.le_mul_of_pos_left U (Nat.pow_pos (a := W + 16) (Nat.zero_lt_succ _)))
        have hin : (W + 16) ^ 2 * U + (W + 16) ^ 2 * U + ruleCost7 (orderBound W M2) ≤ 3 * (W + 16) ^ 2 * U := by
          have h3 : ∀ x : Nat, x + x + x = 3 * x := fun _ => by omega
          have hle := Nat.add_le_add (Nat.le_refl ((W + 16) ^ 2 * U + (W + 16) ^ 2 * U)) hrc7
          rw [h3, ← Nat.mul_assoc 3] at hle; exact hle
        have hmul : (2 * W + 4) * ((W + 16) ^ 2 * U + (W + 16) ^ 2 * U + ruleCost7 (orderBound W M2)) ≤
            6 * (W + 16) ^ 3 * U := by
          calc (2 * W + 4) * _ ≤ (2 * (W + 16)) * (3 * (W + 16) ^ 2 * U) := Nat.mul_le_mul h2W4_16 hin
            _ = 6 * ((W + 16) ^ 2 * (W + 16)) * U := by rw [show (6 : Nat) = 2 * 3 from rfl]; ac_rfl
            _ = 6 * (W + 16) ^ 3 * U := by rw [← Nat.pow_succ]
        have h23 : (W + 16) ^ 2 * U ≤ (W + 16) ^ 3 * U := Nat.mul_le_mul_right U (bar_pow_le (by decide))
        have h7 : (W + 16) ^ 2 * U + 6 * (W + 16) ^ 3 * U ≤ 7 * (W + 16) ^ 3 * U := by
          rw [show (7 : Nat) = 1 + 6 from rfl, Nat.add_mul, Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_right h23 _
        exact Nat.le_trans (Nat.add_le_add_left hmul _) (Nat.le_trans h7 (small_mul_pow_le (by decide))))
  have hDlt' : FDerives Γ' (ltVec D (constVec W (prodList ps))) ((W + 16) ^ 7 * U) := by
    have hlt := frege_subVecW_lt (U := (W + 16) ^ 2 * U) hΓ'_M2 (maxSz_mono hA hM_M2) (maxSz_mono hB hM_M2)
      (maxSz_mono (maxSz_constVec W _) (Nat.le_trans hM hM_M2)) hBlt' hnBA
      (Nat.mul_le_mul_right U (bar_pow_le (by decide))) (Nat.le_refl _)
      (Nat.le_trans (Nat.le_trans (barStep_mono (barSz_mono hM2_sub)) (hbarN 2 (by decide)))
        (Nat.le_mul_of_pos_left U (Nat.pow_pos (Nat.succ_pos _))))
    refine hlt.mono ?_
    rw [← Nat.mul_assoc, ← Nat.pow_add]; exact Nat.le_refl _
  have hAD_B : FVecEq Γ' (addVecW A D) B ((W + 16) ^ 1 * U) :=
    fveceq_mono (frege_subVecW_add hΓ'_M2 (maxSz_mono hA hM_M2) (maxSz_mono hB hM_M2)).2 (by
      rw [Nat.pow_one]
      have hrc7 : ruleCost7 (orderBound W (addSz W M2)) ≤ U :=
        Nat.le_trans (ruleCost7_mono (orderBound_mono (Nat.le_trans (addSz_mono hM2_sub)
          (Nat.le_trans (le_addSz W _).1 (Nat.le_trans (addSz2_le_barSz W M_sub) (barSzN_le_add W M' 2 1)))))) hrc7_M3
      exact Nat.mul_le_mul (by omega) hrc7)
  have hD_mods : ∀ i (hi : i < ps.length), FModEq Γ' ps[i] K_m M'_sub D (zeroVec W) ((W + 16) ^ 5 * U) := fun i hi => by
    have hmi_pb : FModEq Γ' ps[i] K_m M'_sub A B ((W + 16) ^ 1 * U) :=
      fmodeq_mono (fmodeq_pullback (M := M'_sub) hΓ'_M'sub (Nat.le_trans hΓ hM_M'sub)
        (maxSz_mono hA hM_M'sub) (maxSz_mono hB hM_M'sub) (barSzN_le_add W M' 0 2) hM'sub_1 hΓ'_Γ (hmods i hi))
        (Nat.le_refl _) (barSzN_le_add W M' 0 2)
        (sum3_le_bar1 (Nat.le_refl U) hS2 (Nat.le_trans (ruleCost_mono
          (Nat.le_trans (four_add_five_le_addSz W _) (addSz2_mulSz_le_barSz W M'_sub))) hrc_M3))
    have hsub := fmodeq_sub_zero (M := M'_sub) (c₁ := (W + 16) ^ 1) (c₂ := (W + 16) ^ 1)
      hΓ'_M'sub (maxSz_mono hA hM_M'sub) (maxSz_mono hB hM_M'sub) hD_M'sub hM'sub_1 (hbarN 3 (by decide)) hAD_B hmi_pb
    refine fmodeq_mono hsub (Nat.le_refl _) (Nat.le_refl _) (Nat.mul_le_mul_right U ?_)
    have h1 : (W + 16) ^ 1 + (W + 16) ^ 1 + 1 ≤ 3 * (W + 16) := by rw [Nat.pow_one]; omega
    have h2 : (W + 16) ^ 3 * ((W + 16) ^ 1 + (W + 16) ^ 1 + 1) ≤ 3 * (W + 16) ^ 4 := by
      calc (W + 16) ^ 3 * _ ≤ (W + 16) ^ 3 * (3 * (W + 16)) := Nat.mul_le_mul_left _ h1
        _ = 3 * ((W + 16) ^ 3 * (W + 16)) := by ac_rfl
        _ = 3 * (W + 16) ^ 4 := by rw [← Nat.pow_succ]
    exact Nat.le_trans h2 (Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 3 ≤ 16)) (bar_16_mul_pow W 4))
  let U150 := (W + 16) ^ 150 * U
  have hU_U150 : U ≤ U150 := Nat.le_mul_of_pos_left U (bar_pow_pos W 150)
  have hD_P : FModEq Γ' (prodList ps) (K_P + 1) M'_sub D (zeroVec W) ((ps.length + 2) * (W + 16) ^ 200 * U150) := by
    have hcore := frege_fmodeq_prodList_of_forall_core (U := (W + 16) ^ 5 * U) ps hΓ'_sub hD_sub hMsub_1 hMsub_M'sub
      hpr hnd hP_KP hKM hKPW hKmW hzD' hD_mods
      (Nat.mul_le_mul_right U (bar_pow_le (by decide))) (Nat.le_refl _)
      (Nat.le_trans (by rw [barSzN_add]; exact hBar8) (Nat.le_mul_of_pos_left U (bar_pow_pos W 5)))
    refine fmodeq_mono hcore (Nat.le_refl _) hMsub_M'sub ?_
    have hre : ∀ a b c d e : Nat, a * b * (c * (d * e)) = a * (b * d) * (c * e) := fun _ _ _ _ _ => by ac_rfl
    rw [hre, ← Nat.pow_add]; exact Nat.le_refl _
  have h0lt' : FDerives Γ' (ltVec (zeroVec W) (constVec W (prodList ps))) ((W + 16) ^ 7 * U) := by
    have h0eq : constVec W 0 = zeroVec W := funext fun j => by simp [constVec, zeroVec]
    have hlt0 := frege_ltVec_constVec_true (W := W) (M := M'_sub) hΓ'_M'sub hM'sub_1 hP_pos hP_W
    rw [h0eq] at hlt0
    refine hlt0.mono (Nat.le_trans ?_ (Nat.le_mul_of_pos_left U (bar_pow_pos W 7)))
    have hob : orderBound W M'_sub ≤ mulSz W M'_sub :=
      Nat.le_trans (orderBound_le_addSz W M'_sub) (addSz_le_mulSz W M'_sub)
    have hsq : 10 ^ 12 * ((orderBound W M'_sub) ^ 2 + 1) ≤ 10 ^ 12 * ((mulSz W M'_sub) ^ 2 + 1) := by
      rw [Nat.pow_two, Nat.pow_two]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul hob hob) 1)
    exact Nat.le_trans hsq (Nat.le_trans (constCost_le_barStep (mulSz_le_barSz W M'_sub)) (hbarN 2 (by decide)))
  have hD_0 : FVecEq Γ' D (zeroVec W) ((ps.length + 2) * (W + 16) ^ 218 * U150) := by
    have huq := fmodeq_unique_lt hΓ'_M'sub hD_M'sub (maxSz_mono (maxSz_zeroVec W) hM'sub_1) hM'sub_1
      hP_KP1 h2KP1_W hDlt' h0lt' hD_P
    refine fveceq_mono huq ?_
    let S2 := (ps.length + 2) * (W + 16) ^ 200 * U150
    have hU_S2 : U ≤ S2 :=
      Nat.le_trans hU_U150 (Nat.le_mul_of_pos_left U150 (Nat.mul_pos (Nat.succ_pos _) (bar_pow_pos W 200)))
    have hrc_S2 : ruleCost M'_sub ≤ S2 := Nat.le_trans (Nat.le_trans (ruleCost_mono hM'sub_M3) hrc_M3) hU_S2
    have h7_S2 : (W + 16) ^ 7 * U ≤ S2 :=
      Nat.le_trans (Nat.mul_le_mul_right U (bar_pow_le (by decide)))
        (Nat.le_trans (Nat.mul_le_mul_left _ hU_U150)
          (Nat.mul_le_mul_right U150 (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))
    have hvs_S2 : vecStep W (mulSz W M'_sub) ≤ S2 :=
      Nat.le_trans (vecStep_le_barStep (Nat.le_trans (mulSz_le_barSz W M'_sub) (le_addSz W _).1))
        (Nat.le_trans (hbarN 2 (by decide)) hU_S2)
    have hrca_S2 : ruleCost (addSz W (mulSz W M'_sub)) ≤ S2 :=
      Nat.le_trans (ruleCost_mono (addSz_mulSz_le_barSz W M'_sub)) (Nat.le_trans hrc_M3 hU_S2)
    have hrg_S2 : ringStep W (mulSz W (addSz W (addSz W (addSz W M'_sub)))) ≤ S2 :=
      Nat.le_trans (ringStep_le_barStep (Nat.le_trans (mulSz_mono (addSz3_le_mulSz W M'_sub))
          (mulSz2_le_barSz W M'_sub)))
        (Nat.le_trans (hbarN 2 (by decide)) hU_S2)
    have hsum9 : ∀ a b c d e s : Nat, a ≤ s → b ≤ s → c ≤ s → d ≤ s → e ≤ s →
        (s + a) + b + (s + 2 * c + 2 * d) + e ≤ 9 * s := fun _ _ _ _ _ _ _ _ _ _ _ => by omega
    have hsum := hsum9 _ _ _ _ _ S2 hrc_S2 h7_S2 hvs_S2 hrca_S2 hrg_S2
    have h900 : 100 * 9 ≤ (W + 16) ^ 3 :=
      Nat.le_trans (by decide : 100 * 9 ≤ 16 ^ 3) (Nat.pow_le_pow_left (Nat.le_add_left 16 W) 3)
    have hre_a : ∀ a b c : Nat, a * (100 * b * (9 * c)) = (100 * 9) * (a * b) * c := fun _ _ _ => by ac_rfl
    have hre_b : ∀ a b c d : Nat, a * (b * c * d) = b * (a * c) * d := fun _ _ _ _ => by ac_rfl
    calc (W + 16) ^ 6 * (100 * (W + 16) ^ 9 * _)
        ≤ (W + 16) ^ 6 * (100 * (W + 16) ^ 9 * (9 * S2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsum)
      _ = (100 * 9) * ((W + 16) ^ 6 * (W + 16) ^ 9) * S2 := hre_a _ _ _
      _ = (100 * 9) * (W + 16) ^ 15 * S2 := by rw [← Nat.pow_add]
      _ ≤ (W + 16) ^ 3 * (W + 16) ^ 15 * S2 := Nat.mul_le_mul_right S2 (Nat.mul_le_mul_right _ h900)
      _ = (W + 16) ^ 18 * S2 := by rw [← Nat.pow_add]
      _ = (ps.length + 2) * ((W + 16) ^ 18 * (W + 16) ^ 200) * U150 :=
            hre_b ((W + 16) ^ 18) (ps.length + 2) ((W + 16) ^ 200) U150
      _ = (ps.length + 2) * (W + 16) ^ 218 * U150 := by rw [← Nat.pow_add]
  have hA_M3 : A.maxSz M3 := maxSz_mono hA hM_M3
  have hB_M3 : B.maxSz M3 := maxSz_mono hB hM_M3
  have h0_M3 : (zeroVec W).maxSz M3 := maxSz_mono (maxSz_zeroVec W) hM3_1
  have hA0_M3 : (addVecW A (zeroVec W)).maxSz M3 :=
    maxSz_mono (maxSz_addVecW_simple (maxSz_mono hA hM_M'sub) (maxSz_mono (maxSz_zeroVec W) hM'sub_1))
      (Nat.le_trans (addSz_le_mulSz W _) (mulSz_le_barSz W _))
  have hAD_M3 : (addVecW A D).maxSz M3 :=
    maxSz_mono (maxSz_addVecW_simple (maxSz_mono hA hM_M'sub) hD_M'sub)
      (Nat.le_trans (addSz_le_mulSz W _) (mulSz_le_barSz W _))
  have hbar3 : barStep W M3 ≤ U150 := Nat.le_trans (hbarN 3 (by decide)) hU_U150
  have hAD_B' : FVecEq Γ' (addVecW A D) B ((W + 16) ^ 1 * U150) :=
    fveceq_mono hAD_B (Nat.mul_le_mul_left _ hU_U150)
  have s1 := fveceq_symm_top hΓ'_M3 hA0_M3 hA_M3 hbar3 (fveceq_add_zeroR_top hΓ'_M3 hA_M3 hM3_1 hbar3)
  have s2 := fveceq_add_cong_top hΓ'_M3 hA_M3 hA_M3 h0_M3 hD_M3 hbar3 (fveceq_refl_top A hΓ'_M3 hA_M3 hbar3)
    (fveceq_symm_top hΓ'_M3 hD_M3 h0_M3 hbar3 hD_0)
  have s12 := fveceq_trans_top hΓ'_M3 hA_M3 hA0_M3 hAD_M3 hbar3 s1 s2
  refine fveceq_mono (fveceq_trans_top hΓ'_M3 hA_M3 hAD_M3 hB_M3 hbar3 s12 hAD_B') (Nat.mul_le_mul_right U150 ?_)
  let Q := (ps.length + 2) * (W + 16) ^ 218
  have hW_16 : 16 ≤ W + 16 := Nat.le_add_left 16 W
  have hW_Q : W + 16 ≤ Q :=
    Nat.le_trans (by simpa [Nat.pow_one] using bar_pow_le (W := W) (show 1 ≤ 218 by decide))
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have h16_Q : 16 ≤ Q := Nat.le_trans hW_16 hW_Q
  have hmul_gen : ∀ w q : Nat, 16 ≤ w → 16 ≤ q →
      (1 + 1) + (w * (1 + (q + 1)) + 1) + 1 + w + 1 ≤ 4 * w * q := fun w q hw hq => by
    have hre1 : w * (1 + (q + 1)) = w * q + 2 * w := by
      rw [show 1 + (q + 1) = q + 2 by omega, Nat.mul_add, Nat.mul_comm w 2]
    have hre2 : 4 * w * q = w * q + 3 * (w * q) := by
      rw [show (4 : Nat) = 1 + 3 from rfl, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc 3]
    have h16w : 16 * w ≤ w * q := by rw [Nat.mul_comm 16 w]; exact Nat.mul_le_mul_left w hq
    omega
  have hmul : (1 + 1) + ((W + 16) * (1 + (Q + 1)) + 1) + 1 + (W + 16) ^ 1 + 1 ≤ 4 * (W + 16) * Q := by
    rw [Nat.pow_one]
    exact hmul_gen (W + 16) Q hW_16 h16_Q
  have hQ_pow : 4 * (W + 16) * Q ≤ (ps.length + 2) * (W + 16) ^ 220 := by
    dsimp only [Q]
    have h16 : 4 * (W + 16) ^ 219 ≤ (W + 16) ^ 220 :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 4 ≤ 16)) (bar_16_mul_pow W 219)
    have hp : (W + 16) * (W + 16) ^ 218 = (W + 16) ^ 219 := by rw [Nat.mul_comm, ← Nat.pow_succ]
    have hre : ∀ a b c : Nat, 4 * a * (b * c) = b * (4 * (a * c)) := fun _ _ _ => by ac_rfl
    calc 4 * (W + 16) * ((ps.length + 2) * (W + 16) ^ 218)
        = (ps.length + 2) * (4 * ((W + 16) * (W + 16) ^ 218)) := hre _ _ _
      _ = (ps.length + 2) * (4 * (W + 16) ^ 219) := by rw [hp]
      _ ≤ (ps.length + 2) * (W + 16) ^ 220 := Nat.mul_le_mul_left _ h16
  exact Nat.le_trans hmul hQ_pow

/-- Propositional CRT uniqueness in Frege: if `A < prodList ps`, `B < prodList ps`, and
`A ≡ B (mod ps[i])` for every prime `ps[i]` in a duplicate-free prime list `ps`, then `A = B`
with proof size linear in `ps.length` and polynomial in `W`. -/
theorem frege_crt_unique {W M M' K_P K_m S₁ S₂ : Nat} {Γ : BForm} {A B : BVec W}
    (ps : List Nat) (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hM : 1 ≤ M)
    (hMM' : mulSz W M ≤ M') (hpr : ∀ p ∈ ps, IsPrime p) (hnd : ps.Nodup)
    (hP_KP : prodList ps < 2 ^ K_P) (hKM : K_P + 1 ≤ K_m)
    (hKPW : 4 * (K_P + 1) + 8 ≤ W) (hKmW : 2 * (K_m + 3 * K_P + 5) + 8 ≤ W)
    (hAlt : FDerives Γ (ltVec A (constVec W (prodList ps))) S₁)
    (hBlt : FDerives Γ (ltVec B (constVec W (prodList ps))) S₁)
    (hmods : ∀ i (hi : i < ps.length), FModEq Γ ps[i] K_m M' A B S₂) :
    let U := S₁ + S₂ + barStep W (barSzN W 8 M')
    FVecEq Γ A B ((ps.length + 2) * (W + 16) ^ 222 * ((W + 16) ^ 150 * U)) := by
  intro U
  let U150 := (W + 16) ^ 150 * U
  have hU_U150 : U ≤ U150 := Nat.le_mul_of_pos_left U (bar_pow_pos W 150)
  have hS1 : S₁ ≤ U := Nat.le_trans (Nat.le_add_right S₁ S₂) (Nat.le_add_right _ _)
  have hS2 : S₂ ≤ U := Nat.le_trans (Nat.le_add_left S₂ S₁) (Nat.le_add_right _ _)
  have hBar8 : barStep W (barSzN W 8 M') ≤ U := Nat.le_add_left _ _
  have hM_M' : M ≤ M' := Nat.le_trans (le_mulSz W M).1 hMM'
  have hM'_1 : 1 ≤ M' := Nat.le_trans hM hM_M'
  let M1 := addSz W M
  let M2 := addSz W M1
  let M3 := addSz W M2
  have hM1_M' : M1 ≤ M' := Nat.le_trans (addSz_le_mulSz W M) hMM'
  have hM2_b1 : M2 ≤ barSzN W 1 M' :=
      Nat.le_trans (addSz_mono hM1_M') (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSz W M'))
  have hM3_b2 : M3 ≤ barSzN W 2 M' :=
      Nat.le_trans (addSz_mono hM2_b1) (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSz W _))
  have hrc_b3 : ruleCost (barSzN W 3 M') ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (barSzN_le_add W M' 3 5)
      (Nat.le_trans (le_barSz W _).1 (le_addSz W _).1))) hBar8
  have hrc7_b3 : ruleCost7 (orderBound W (barSzN W 3 M')) ≤ U :=
    Nat.le_trans (ruleCost7_orderBound_le_barStep (Nat.le_trans (barSzN_le_add W M' 3 5)
      (Nat.le_trans (le_barSz W _).1 (le_addSz W _).1))) hBar8
  have hltAB_M1 : (ltVec A B).bSize ≤ M1 := bSize_ltVec_addSz hA hB
  have hltBA_M1 : (ltVec B A).bSize ≤ M1 := bSize_ltVec_addSz hB hA
  have hbr1 : FVecEq (Γ.and (ltVec A B)) A B ((ps.length + 2) * (W + 16) ^ 220 * U150) :=
    crt_unique_ordered ps hΓ hA hB hM hMM' hpr hnd hP_KP hKM hKPW hKmW hAlt hBlt hmods hS1 hS2 hBar8
  have hmods_sym : ∀ i (hi : i < ps.length), FModEq Γ ps[i] K_m M' B A (2 * U) := fun i hi =>
    fmodeq_mono (fmodeq_symm (Nat.le_trans hΓ hM_M') (maxSz_mono hA hM_M') (maxSz_mono hB hM_M')
      hM'_1 (Nat.le_refl M') (hmods i hi)) (Nat.le_refl _) (Nat.le_refl _) (by
        rw [Nat.two_mul]
        exact Nat.add_le_add hS2 (Nat.le_trans (ruleCost_mono
          (Nat.le_trans (addSz_mulSz_le_barSz W M') (barSzN_le_add W M' 1 2))) hrc_b3))
  have hbr2a_raw : FVecEq (Γ.and (ltVec B A)) A B ((ps.length + 2) * (W + 16) ^ 221 * U150) := by
    have hBA := crt_unique_ordered (U := 2 * U) ps hΓ hB hA hM hMM' hpr hnd hP_KP hKM hKPW hKmW hBlt hAlt
      hmods_sym (Nat.le_trans hS1 (by rw [Nat.two_mul]; exact Nat.le_add_right U U)) (Nat.le_refl _)
      (Nat.le_trans hBar8 (by rw [Nat.two_mul]; exact Nat.le_add_right U U))
    have hΓBA : (Γ.and (ltVec B A)).bSize ≤ M2 := bSize_and_le_addSz (Nat.le_trans hΓ (le_addSz W M).1) hltBA_M1
    refine fveceq_mono (fveceq_symm hΓBA (maxSz_mono hB (Nat.le_trans (le_addSz W M).1 (le_addSz W M1).1))
      (maxSz_mono hA (Nat.le_trans (le_addSz W M).1 (le_addSz W M1).1)) hBA) ?_
    have hrc2 : ruleCost M2 ≤ U := Nat.le_trans (ruleCost_mono (Nat.le_trans hM2_b1 (barSzN_le_add W M' 1 2))) hrc_b3
    have hU220 : U ≤ (ps.length + 2) * (W + 16) ^ 220 * U150 :=
      Nat.le_trans hU_U150 (Nat.le_mul_of_pos_left U150 (Nat.mul_pos (Nat.succ_pos _) (bar_pow_pos W 220)))
    have hre1 : ∀ a b c d : Nat, a * b * (c * (2 * d)) = 2 * (a * b * (c * d)) := fun _ _ _ _ => by ac_rfl
    have hre2 : ∀ a b c : Nat, 3 * (a * b * c) = a * (3 * b) * c := fun _ _ _ => by ac_rfl
    have h3 : (ps.length + 2) * (W + 16) ^ 220 * ((W + 16) ^ 150 * (2 * U)) + ruleCost M2 ≤
        3 * ((ps.length + 2) * (W + 16) ^ 220 * U150) := by
      have h3x : ∀ x : Nat, 2 * x + x = 3 * x := fun _ => by omega
      rw [hre1]; exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans hrc2 hU220) _) (Nat.le_of_eq (h3x _))
    have h16 := bar_16_mul_pow W 220
    calc _ ≤ 3 * ((ps.length + 2) * (W + 16) ^ 220 * U150) := h3
      _ = (ps.length + 2) * (3 * (W + 16) ^ 220) * U150 := hre2 _ _ _
      _ ≤ (ps.length + 2) * (W + 16) ^ 221 * U150 :=
          Nat.mul_le_mul_right U150 (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 3 ≤ 16))
              h16))
  let Γ₁ := Γ.and (.neg (ltVec A B))
  have hΓ₁_M2 : Γ₁.bSize ≤ M2 := by
    have h4 := four_add_five_le_addSz W M1; have hΓ1 := Nat.le_trans hΓ (le_addSz W M).1
    dsimp only [Γ₁, M2, BForm.bSize]; omega
  have hΓ₁BA_M3 : (Γ₁.and (ltVec B A)).bSize ≤ M3 := bSize_and_le_addSz hΓ₁_M2 (Nat.le_trans hltBA_M1 (le_addSz W M1).1)
  have hΓ₁nBA_M3 : (Γ₁.and (.neg (ltVec B A))).bSize ≤ M3 := by
    have h4 := four_add_five_le_addSz W M2; have h1 := Nat.le_trans hltBA_M1 (le_addSz W M1).1
    dsimp only [M3, BForm.bSize]; omega
  have hadd3 : ∀ a b c : Nat, a ≤ U → b ≤ U → c ≤ U → a + b + c ≤ 3 * U := fun _ _ _ _ _ _ => by omega
  have hbr2a : FVecEq (Γ₁.and (ltVec B A)) A B ((ps.length + 2) * (W + 16) ^ 221 * U150 + 6 * U) := by
    have h1 : FDerives (Γ₁.and (ltVec B A)) Γ (3 * U) := by
      have ha := andEL_cost_le hΓ₁BA_M3
      have hb := andEL_cost_le hΓ₁_M2
      refine (fderives_pullback hΓ₁BA_M3 (Nat.le_trans hΓ₁_M2 (le_addSz W M2).1)
        (Nat.le_trans hΓ (Nat.le_trans (le_addSz W M).1 (Nat.le_trans (le_addSz W M1).1 (le_addSz W M2).1)))
            ha hb).mono ?_
      have hr2 : ruleCost M2 ≤ U := Nat.le_trans (ruleCost_mono (Nat.le_trans hM2_b1 (barSzN_le_add W M' 1 2))) hrc_b3
      have hr3 : ruleCost M3 ≤ U := Nat.le_trans (ruleCost_mono (Nat.le_trans hM3_b2 (barSzN_le_add W M' 2 1))) hrc_b3
      exact hadd3 _ _ _ hr3 hr2 hr3
    have h2 : FDerives (Γ₁.and (ltVec B A)) (ltVec B A) U :=
      (andER_cost_le hΓ₁BA_M3).mono
        (Nat.le_trans (ruleCost_mono (Nat.le_trans hM3_b2 (barSzN_le_add W M' 2 1))) hrc_b3)
    have h12 : FDerives (Γ₁.and (ltVec B A)) (Γ.and (ltVec B A)) (5 * U) :=
      (fderives_andI h1 h2).mono (by
        have hΓ3 := Nat.le_trans hΓ (Nat.le_trans (le_addSz W M).1 (Nat.le_trans (le_addSz W M1).1 (le_addSz W M2).1))
        have hBA3 := Nat.le_trans hltBA_M1 (Nat.le_trans (le_addSz W M1).1 (le_addSz W M2).1)
        have hrc_gen : ∀ a b c m : Nat, a ≤ m → b ≤ m → c ≤ m →
            20 * a + 24 * b + 24 * c + 50 ≤ ruleCost m := fun _ _ _ _ _ _ _ => by dsimp only [ruleCost]; omega
        have h10 := hrc_gen _ _ _ M3 hΓ₁BA_M3 hΓ3 hBA3
        have hr3 : ruleCost M3 ≤ U := Nat.le_trans (ruleCost_mono (Nat.le_trans hM3_b2 (barSzN_le_add W M' 2 1))) hrc_b3
        have hstep5 : ∀ a b c d : Nat, a + b + c + d ≤ U → 3 * U + U + a + b + c + d ≤ 5 * U :=
          fun _ _ _ _ _ => by omega
        exact hstep5 _ _ _ _ (Nat.le_trans h10 hr3))
    refine fveceq_mono (fveceq_pullback hΓ₁BA_M3
      (Nat.le_trans (bSize_and_le_addSz (Nat.le_trans hΓ (le_addSz W M).1) hltBA_M1) (le_addSz W M2).1)
      (maxSz_mono hA (Nat.le_trans (le_addSz W M).1 (Nat.le_trans (le_addSz W M1).1 (le_addSz W M2).1)))
      (maxSz_mono hB (Nat.le_trans (le_addSz W M).1 (Nat.le_trans (le_addSz W M1).1 (le_addSz W M2).1)))
          h12 hbr2a_raw) ?_
    have hr4 : ruleCost (4 * M3 + 5) ≤ U :=
      Nat.le_trans (ruleCost_mono (Nat.le_trans (four_add_five_le_addSz W M3)
        (Nat.le_trans (addSz_mono hM3_b2) (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSz W _))))) hrc_b3
    have hstep6 : ∀ x y : Nat, y ≤ U → 5 * U + x + y ≤ x + 6 * U := fun _ _ _ => by omega
    exact hstep6 _ _ hr4
  have hbr2b : FVecEq (Γ₁.and (.neg (ltVec B A))) A B ((W + 16) * U) := by
    have h1 : FDerives (Γ₁.and (.neg (ltVec B A))) (.neg (ltVec A B)) (3 * U) := by
      have ha := andEL_cost_le hΓ₁nBA_M3
      have hb := andER_cost_le hΓ₁_M2
      refine (fderives_pullback hΓ₁nBA_M3 (Nat.le_trans hΓ₁_M2 (le_addSz W M2).1)
        (Nat.le_trans (by have h4 := four_add_five_le_addSz W M1; dsimp only [M2, BForm.bSize]; omega :
          (BForm.neg (ltVec A B)).bSize ≤ M2) (le_addSz W M2).1) ha hb).mono ?_
      have hr2 : ruleCost M2 ≤ U := Nat.le_trans (ruleCost_mono (Nat.le_trans hM2_b1 (barSzN_le_add W M' 1 2))) hrc_b3
      have hr3 : ruleCost M3 ≤ U := Nat.le_trans (ruleCost_mono (Nat.le_trans hM3_b2 (barSzN_le_add W M' 2 1))) hrc_b3
      exact hadd3 _ _ _ hr3 hr2 hr3
    have h2 : FDerives (Γ₁.and (.neg (ltVec B A))) (.neg (ltVec B A)) U :=
      (andER_cost_le hΓ₁nBA_M3).mono
        (Nat.le_trans (ruleCost_mono (Nat.le_trans hM3_b2 (barSzN_le_add W M' 2 1))) hrc_b3)
    refine fveceq_mono (frege_not_lt_not_gt_eq hΓ₁nBA_M3
      (maxSz_mono hA (Nat.le_trans (le_addSz W M).1 (Nat.le_trans (le_addSz W M1).1 (le_addSz W M2).1)))
      (maxSz_mono hB (Nat.le_trans (le_addSz W M).1 (Nat.le_trans (le_addSz W M1).1 (le_addSz W M2).1))) h1 h2) ?_
    have hrc7 : ruleCost7 (orderBound W M3) ≤ U :=
      Nat.le_trans (ruleCost7_mono (orderBound_mono (Nat.le_trans hM3_b2 (barSzN_le_add W M' 2 1)))) hrc7_b3
    have hm : (W + 1) * ruleCost7 (orderBound W M3) ≤ (W + 1) * U := Nat.mul_le_mul_left _ hrc7
    have hre : (W + 16) * U = (W + 1) * U + 15 * U := by
      rw [show W + 16 = (W + 1) + 15 by omega, Nat.add_mul]
    have hgen : ∀ a b : Nat, a ≤ b → 3 * U + U + a ≤ b + 15 * U := fun _ _ _ => by omega
    rw [hre]; exact hgen _ _ hm
  have hbr2 := fveceq_caseSplit hΓ₁_M2 (Nat.le_trans hltBA_M1 (le_addSz W M1).1)
    (maxSz_mono hA (Nat.le_trans (le_addSz W M).1 (le_addSz W M1).1))
    (maxSz_mono hB (Nat.le_trans (le_addSz W M).1 (le_addSz W M1).1)) hbr2a hbr2b
  have hfin := fveceq_caseSplit (Nat.le_trans hΓ (le_addSz W M).1) hltAB_M1
    (maxSz_mono hA (le_addSz W M).1) (maxSz_mono hB (le_addSz W M).1) hbr1 hbr2
  refine fveceq_mono hfin ?_
  have hr1 : ruleCost M1 ≤ U := Nat.le_trans (ruleCost_mono (Nat.le_trans hM1_M' (barSzN_le_add W M' 0 3))) hrc_b3
  have hr2 : ruleCost M2 ≤ U := Nat.le_trans (ruleCost_mono (Nat.le_trans hM2_b1 (barSzN_le_add W M' 1 2))) hrc_b3
  let P := (ps.length + 2) * (W + 16) ^ 221 * U150
  have h220 : (ps.length + 2) * (W + 16) ^ 220 * U150 ≤ P :=
    Nat.mul_le_mul_right U150 (Nat.mul_le_mul_left _ (bar_pow_le (by decide)))
  have hWU : (W + 16) * U ≤ P :=
    Nat.le_trans (Nat.mul_le_mul_right U (by simpa [Nat.pow_one] using bar_pow_le (W := W) (show 1 ≤ 221 by decide)))
      (Nat.le_trans (Nat.mul_le_mul_left _ hU_U150)
        (Nat.mul_le_mul_right U150 (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))
  have hU_P : U ≤ P :=
    Nat.le_trans hU_U150 (Nat.le_mul_of_pos_left U150 (Nat.mul_pos (Nat.succ_pos _) (bar_pow_pos W 221)))
  have h16 := bar_16_mul_pow W 221
  have hre_p : ∀ a b c : Nat, 12 * (a * b * c) = a * (12 * b) * c := fun _ _ _ => by ac_rfl
  have h12P : 12 * P ≤ (ps.length + 2) * (W + 16) ^ 222 * U150 := by
    dsimp only [P]
    calc 12 * ((ps.length + 2) * (W + 16) ^ 221 * U150)
        = (ps.length + 2) * (12 * (W + 16) ^ 221) * U150 := hre_p _ _ _
      _ ≤ (ps.length + 2) * (W + 16) ^ 222 * U150 :=
          Nat.mul_le_mul_right U150 (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 12 ≤
              16)) h16))
  have hcomb : ∀ a b c d e p : Nat, a ≤ p → b ≤ p → c ≤ p → d ≤ p → e ≤ p →
      a + (p + 6 * b + c + d) + e ≤ 12 * p := fun _ _ _ _ _ _ _ _ _ _ _ => by omega
  exact Nat.le_trans (hcomb _ _ _ _ _ P h220 hU_P hWU (Nat.le_trans hr2 hU_P) (Nat.le_trans hr1 hU_P)) h12P

/-! ## Section 2: Iterated Products, Binary Modular Exponentiation, and Polynomial Ceilings -/

/-- Uniform polynomial scaling factor `(W + 16) ^ 200` keeping all exponents well below Lean's
numeral reduction threshold while remaining explicitly polynomial in `W`. -/
def bprScale (W : Nat) : Nat := (W + 16) ^ 200

/-- Positivity of `bprScale W`. -/
theorem bprScale_pos (W : Nat) : 0 < bprScale W := bar_pow_pos W 200

/-- Any power `(W + 16) ^ a` with `a ≤ 200` is bounded by `bprScale W`. -/
theorem bar_pow_le_bprScale {W a : Nat} (ha : a ≤ 200) : (W + 16) ^ a ≤ bprScale W :=
  bar_pow_le ha

/-- `1 ≤ bprScale W ^ d` for every `d`. -/
theorem one_le_bprScale_pow (W d : Nat) : 1 ≤ bprScale W ^ d :=
  Nat.pow_pos (bprScale_pos W)

/-- Monotonicity of `bprScale W ^ d` in `d`. -/
theorem bprScale_pow_le {W d₁ d₂ : Nat} (h : d₁ ≤ d₂) : bprScale W ^ d₁ ≤ bprScale W ^ d₂ :=
  Nat.pow_le_pow_right (bprScale_pos W) h

/-- Absorbing `(W + 16) ^ a * (bprScale W ^ d * U)` into `bprScale W ^ (d + 1) * U` (`a ≤ 200`). -/
theorem bar_mul_bprScale_le {W a d U : Nat} (ha : a ≤ 200) :
    (W + 16) ^ a * (bprScale W ^ d * U) ≤ bprScale W ^ (d + 1) * U := by
  have h1 : (W + 16) ^ a ≤ bprScale W := bar_pow_le_bprScale ha
  have h2 : bprScale W * bprScale W ^ d = bprScale W ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [← Nat.mul_assoc, ← h2]
  exact Nat.mul_le_mul_right U (Nat.mul_le_mul_right _ h1)

/-- Absorbing `(W + 1) * c ≤ bprScale W` for `c ≤ 16`. -/
theorem mul_W_succ_le_bprScale {W c : Nat} (hc : c ≤ 16) : (W + 1) * c ≤ bprScale W := by
  refine Nat.le_trans (Nat.mul_le_mul (by omega : W + 1 ≤ W + 16) hc) ?_
  rw [Nat.mul_comm]
  exact Nat.le_trans (by simpa [Nat.pow_one] using bar_16_mul_pow W 1) (bar_pow_le_bprScale (by decide))

/-- Absorbing `3 * W + 4 ≤ bprScale W`. -/
theorem three_W_add_four_le_bprScale (W : Nat) : 3 * W + 4 ≤ bprScale W := by
  have h1 : 3 * W + 4 ≤ 16 * (W + 16) := by omega
  exact Nat.le_trans h1
    (Nat.le_trans (by simpa [Nat.pow_one] using bar_16_mul_pow W 1) (bar_pow_le_bprScale (by decide)))

attribute [irreducible] bprScale

/-- Structural bit-scan helper for `hiBit` with zero division and zero choice axioms. -/
def hiBitAux : Nat → Nat → Nat
  | 0, _ => 0
  | j + 1, N => match decide (2 ^ (j + 1) ≤ N) with
    | true => j + 1
    | false => hiBitAux j N

private theorem lt_two_pow_succ : ∀ n : Nat, n < 2 ^ (n + 1)
  | 0 => by decide
  | n + 1 => by
      have ih := lt_two_pow_succ n
      rw [Nat.pow_succ 2 (n + 1)]
      omega

private theorem hiBitAux_spec : ∀ j N : Nat, 1 ≤ N → N < 2 ^ (j + 1) →
    2 ^ hiBitAux j N ≤ N ∧ N < 2 ^ (hiBitAux j N + 1)
  | 0, _, h1, hlt => ⟨h1, hlt⟩
  | j + 1, N, h1, hlt => by
      dsimp only [hiBitAux]
      rcases Nat.lt_or_ge N (2 ^ (j + 1)) with hlt' | hge'
      · have hd : decide (2 ^ (j + 1) ≤ N) = false := decide_eq_false (Nat.not_le.mpr hlt')
        rw [hd]
        exact hiBitAux_spec j N h1 hlt'
      · have hd : decide (2 ^ (j + 1) ≤ N) = true := decide_eq_true hge'
        rw [hd]
        exact ⟨hge', hlt⟩

/-- Highest set-bit index of a positive natural number (`hiBit 0 = 0`, `2 ^ hiBit N ≤ N < 2 ^ (hiBit N + 1)`). -/
def hiBit (N : Nat) : Nat := hiBitAux N N

/-- Specification of `hiBit`: for `1 ≤ N`, `2 ^ hiBit N ≤ N < 2 ^ (hiBit N + 1)`. -/
theorem hiBit_spec (N : Nat) (hN : 1 ≤ N) : 2 ^ hiBit N ≤ N ∧ N < 2 ^ (hiBit N + 1) :=
  hiBitAux_spec N N hN (lt_two_pow_succ N)

/-- Upper-bound bridge in Frege: if `X` is provably zero above `K` and `2 ^ K ≤ N < 2 ^ W`, then
`Γ ⊢ ltVec X (constVec W N)` in `(W + 1) * (S + ruleCost7 (orderBound W M))`. -/
theorem frege_ltVec_of_zeroAbove {W M K N S : Nat} {Γ : BForm} {X : BVec W}
    (hΓ : Γ.bSize ≤ M) (hX : X.maxSz M) (hM : 1 ≤ M)
    (hKN : 2 ^ K ≤ N) (hNW : N < 2 ^ W) (hzX : ZeroAbove Γ X K S) :
    FDerives Γ (ltVec X (constVec W N)) ((W + 1) * (S + ruleCost7 (orderBound W M))) := by
  let Mc := orderBound W M
  have hM_Mc : M ≤ Mc := (orderBound_bounds W M).1
  have hC : (constVec W N).maxSz M := maxSz_mono (maxSz_constVec W N) hM
  have hNpos : 1 ≤ N := Nat.le_trans (Nat.pow_pos (Nat.succ_pos _)) hKN
  let j₀ := hiBit N
  have hj₀ : 2 ^ j₀ ≤ N ∧ N < 2 ^ (j₀ + 1) := hiBit_spec N hNpos
  have hKj₀ : K ≤ j₀ :=
    if h : K ≤ j₀ then h else False.elim (by
      have h2 : 2 ^ (j₀ + 1) ≤ 2 ^ K := two_pow_le_two_pow (by omega)
      omega)
  have hj₀W : j₀ < W :=
    if h : j₀ < W then h else False.elim (by
      have h2 : 2 ^ W ≤ 2 ^ j₀ := two_pow_le_two_pow (by omega)
      omega)
  have htb_j0 : N.testBit j₀ = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hdiv1 : N / 2 ^ j₀ = 1 := by
      have hpos : 0 < 2 ^ j₀ := Nat.pow_pos (Nat.succ_pos _)
      have hlo : 1 ≤ N / 2 ^ j₀ := Nat.le_div_iff_mul_le hpos |>.mpr (by rw [Nat.one_mul]; exact hj₀.1)
      have hhi : N / 2 ^ j₀ < 2 := Nat.div_lt_iff_lt_mul hpos |>.mpr (by
        rw [Nat.mul_comm, ← Nat.pow_succ]; exact hj₀.2)
      generalize N / 2 ^ j₀ = q at hlo hhi ⊢
      omega
    rw [hdiv1]; decide
  have htb_gt : ∀ r, j₀ < r → N.testBit r = false := fun r hr => by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hlt : N < 2 ^ r := Nat.lt_of_lt_of_le hj₀.2 (two_pow_le_two_pow hr)
    rw [Nat.div_eq_of_lt hlt]; decide
  have hbase : FDerives Γ (ltVecAux X (constVec W N) (j₀ + 1)) (S + ruleCost7 Mc) := by
    dsimp only [ltVecAux]; simp only [hj₀W, ↓reduceDIte, constVec, htb_j0, ↓reduceIte]
    let σ : Nat → BForm := fun | 0 => X ⟨j₀, hj₀W⟩ | 1 => ltVecAux X (constVec W N) j₀ | _ => .bot
    let T : BForm := .imp (BForm.iff (.var 0) .bot)
      (.or (.and (.neg (.var 0)) .top) (.and (BForm.iff (.var 0) .top) (.var 1)))
    have hsz1 : (ltVecAux X (constVec W N) j₀).bSize ≤ Mc := bSize_ltVecAux_ob hX hC (Nat.le_of_lt hj₀W)
    have ht : FProves (.imp ((X ⟨j₀, hj₀W⟩).iff .bot)
        (.or (.and (.neg (X ⟨j₀, hj₀W⟩)) .top)
          (.and ((X ⟨j₀, hj₀W⟩).iff .top) (ltVecAux X (constVec W N) j₀)))) (10 ^ 10 * (Mc + 1)) :=
      fproves_of_small_taut 2 Mc σ T (by decide) (by decide)
        (fun i hi => by
          match i with
          | 0 => exact Nat.le_trans (hX _) hM_Mc | 1 => exact hsz1
          | _ + 2 => exact False.elim (by omega))
        (varsLt_of_bool T (by decide))
        (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> rfl)
    refine (fderives_apply1 ht (hzX ⟨j₀, hj₀W⟩ hKj₀)).mono ?_
    have hx := hX ⟨j₀, hj₀W⟩
    have hrc : 10 ^ 10 * (Mc + 1) + 12 * (Γ.bSize + ((X ⟨j₀, hj₀W⟩).iff .bot).bSize +
        ((BForm.and (.neg (X ⟨j₀, hj₀W⟩)) .top).or
          (.and ((X ⟨j₀, hj₀W⟩).iff .top) (ltVecAux X (constVec W N) j₀))).bSize) + 25 ≤ ruleCost7 Mc := by
      dsimp only [ruleCost7, BForm.iff, BForm.bSize] at hsz1 ⊢; omega
    have hfin : ∀ s a b c rc : Nat, a + b + c ≤ rc → s + a + b + c ≤ s + rc := fun _ _ _ _ _ _ => by omega
    exact hfin S _ _ _ (ruleCost7 Mc) hrc
  have hstep : ∀ d ≤ W - (j₀ + 1),
      FDerives Γ (ltVecAux X (constVec W N) (j₀ + 1 + d)) ((d + 1) * (S + ruleCost7 Mc)) := by
    intro d hd
    induction d with
    | zero => rw [Nat.add_zero, Nat.one_mul]; exact hbase
    | succ d ih =>
        have hrW : j₀ + 1 + d < W := by omega
        have hKr : K ≤ j₀ + 1 + d := by omega
        have hih := ih (by omega)
        rw [show j₀ + 1 + (d + 1) = (j₀ + 1 + d) + 1 by omega]
        dsimp only [ltVecAux]; simp only [hrW, ↓reduceDIte, constVec, htb_gt (j₀ + 1 + d) (by omega)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        let r := j₀ + 1 + d
        let σ : Nat → BForm := fun | 0 => X ⟨r, hrW⟩ | 1 => ltVecAux X (constVec W N) r | _ => .bot
        let T : BForm := .imp (BForm.iff (.var 0) .bot) (.imp (.var 1)
          (.or (.and (.neg (.var 0)) .bot) (.and (BForm.iff (.var 0) .bot) (.var 1))))
        have hsz1 : (ltVecAux X (constVec W N) r).bSize ≤ Mc := bSize_ltVecAux_ob hX hC (Nat.le_of_lt hrW)
        have ht : FProves (.imp ((X ⟨r, hrW⟩).iff .bot) (.imp (ltVecAux X (constVec W N) r)
            (.or (.and (.neg (X ⟨r, hrW⟩)) .bot)
              (.and ((X ⟨r, hrW⟩).iff .bot) (ltVecAux X (constVec W N) r))))) (10 ^ 10 * (Mc + 1)) :=
          fproves_of_small_taut 2 Mc σ T (by decide) (by decide)
            (fun i hi => by
              match i with
              | 0 => exact Nat.le_trans (hX _) hM_Mc | 1 => exact hsz1
              | _ + 2 => exact False.elim (by omega))
            (varsLt_of_bool T (by decide))
            (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> rfl)
        refine (fderives_apply2 ht (hzX ⟨r, hrW⟩ hKr) hih).mono ?_
        have hx := hX ⟨r, hrW⟩
        have hrc : 10 ^ 10 * (Mc + 1) + 20 * (Γ.bSize + ((X ⟨r, hrW⟩).iff .bot).bSize +
            (ltVecAux X (constVec W N) r).bSize +
            ((BForm.and (.neg (X ⟨r, hrW⟩)) .bot).or
              (.and ((X ⟨r, hrW⟩).iff .bot) (ltVecAux X (constVec W N) r))).bSize) + 50 ≤ ruleCost7 Mc := by
          dsimp only [ruleCost7, BForm.iff, BForm.bSize] at hsz1 ⊢; omega
        have hfin : ∀ a b c rc : Nat, a + b + c ≤ rc →
            S + (d + 1) * (S + rc) + a + b + c ≤ (d + 1 + 1) * (S + rc) := fun a b c rc h => by
          rw [Nat.add_mul (d + 1) 1, Nat.one_mul]; omega
        exact hfin _ _ _ (ruleCost7 Mc) hrc
  have hW := hstep (W - (j₀ + 1)) (Nat.le_refl _)
  rw [show j₀ + 1 + (W - (j₀ + 1)) = W by omega] at hW
  exact hW.mono (Nat.mul_le_mul_right _ (by omega))

/-- Prefix conjunction asserting `(X j) ↔ ⊥` for all `K ≤ j < r`. -/
def zeroAboveFormAux {W : Nat} (X : BVec W) (K : Nat) : Nat → BForm
  | 0 => .top
  | r + 1 =>
      if hr : r < W then
        if K ≤ r then (zeroAboveFormAux X K r).and ((X ⟨r, hr⟩).iff .bot)
        else zeroAboveFormAux X K r
      else zeroAboveFormAux X K r

/-- Single propositional formula asserting `ZeroAbove` for `X` above cutoff `K`. -/
def zeroAboveForm {W : Nat} (X : BVec W) (K : Nat) : BForm :=
  zeroAboveFormAux X K W

/-- Formula size bound for `zeroAboveFormAux`. -/
theorem bSize_zeroAboveFormAux {W M : Nat} {X : BVec W} (hX : X.maxSz M) (K : Nat) :
    ∀ r, (zeroAboveFormAux X K r).bSize ≤ r * (2 * M + 6) + 1
  | 0 => by simp [zeroAboveFormAux, BForm.bSize]
  | r + 1 => by
      have ih := bSize_zeroAboveFormAux hX K r
      have hstep : (r + 1) * (2 * M + 6) = r * (2 * M + 6) + (2 * M + 6) := by rw [Nat.add_mul, Nat.one_mul]
      dsimp only [zeroAboveFormAux]
      if hr : r < W then
        simp only [hr, ↓reduceDIte]
        if hKr : K ≤ r then
          simp only [hKr, ↓reduceIte]
          have hx := hX ⟨r, hr⟩
          dsimp only [BForm.iff, BForm.bSize]; omega
        else
          simp only [hKr, ↓reduceIte]; omega
      else
        simp only [hr, ↓reduceDIte]; omega

/-- Formula size bound `(zeroAboveForm X K).bSize ≤ addSz W M`. -/
theorem bSize_zeroAboveForm {W M : Nat} {X : BVec W} (hX : X.maxSz M) (K : Nat) :
    (zeroAboveForm X K).bSize ≤ addSz W M := by
  have h1 := bSize_zeroAboveFormAux hX K W
  have h2 : W * (2 * M + 6) ≤ W * (16 * (M + 2)) := Nat.mul_le_mul_left W (by omega)
  have hre : 16 * (W + 2) * (M + 2) = W * (16 * (M + 2)) + 2 * (16 * (M + 2)) := by
    rw [Nat.mul_comm 16 (W + 2), Nat.mul_assoc, Nat.add_mul W 2]
  dsimp only [zeroAboveForm, addSz]; omega

/-- Pack `ZeroAbove Γ X K S` into `FDerives Γ (zeroAboveForm X K)`. -/
theorem zeroAbove_pack {W M K S : Nat} {Γ : BForm} {X : BVec W}
    (hΓ : Γ.bSize ≤ M) (hX : X.maxSz M) (hzX : ZeroAbove Γ X K S) :
    FDerives Γ (zeroAboveForm X K) ((W + 1) * (S + ruleCost (addSz W M))) := by
  let M1 := addSz W M
  have hM_M1 : M ≤ M1 := (le_addSz W M).1
  have haux : ∀ r ≤ W, FDerives Γ (zeroAboveFormAux X K r) ((r + 1) * (S + ruleCost M1)) := by
    intro r hr
    induction r with
    | zero =>
        rw [Nat.zero_add, Nat.one_mul]
        dsimp only [zeroAboveFormAux]
        refine (fderives_weaken Γ (fproves_ax .axTop)).mono ?_
        have hΓ1 := Nat.le_trans hΓ hM_M1
        dsimp only [FregeAxiom.formula, ruleCost, BForm.bSize] at hΓ1 ⊢; omega
    | succ r ih =>
        have hih := ih (by omega)
        dsimp only [zeroAboveFormAux]
        if hrW : r < W then
          simp only [hrW, ↓reduceDIte]
          if hKr : K ≤ r then
            simp only [hKr, ↓reduceIte]
            have hsz_r : (zeroAboveFormAux X K r).bSize ≤ M1 := by
              have h1 := bSize_zeroAboveFormAux hX K r
              have h2 : r * (2 * M + 6) ≤ W * (16 * (M + 2)) := Nat.mul_le_mul (by omega) (by omega)
              have hre : 16 * (W + 2) * (M + 2) = W * (16 * (M + 2)) + 2 * (16 * (M + 2)) := by
                rw [Nat.mul_comm 16 (W + 2), Nat.mul_assoc, Nat.add_mul W 2]
              dsimp only [M1, addSz]; omega
            have hx_M1 : ((X ⟨r, hrW⟩).iff .bot).bSize ≤ M1 := by
              have hx := hX ⟨r, hrW⟩; have h4 := four_add_five_le_addSz W M
              dsimp only [M1, BForm.iff, BForm.bSize]; omega
            refine (fderives_andI hih (hzX ⟨r, hrW⟩ hKr)).mono ?_
            have hΓ1 := Nat.le_trans hΓ hM_M1
            have hrc : 20 * Γ.bSize + 24 * (zeroAboveFormAux X K r).bSize +
                24 * ((X ⟨r, hrW⟩).iff .bot).bSize + 50 ≤ ruleCost M1 := by
              dsimp only [ruleCost]; omega
            have hfin : ∀ a b c d rc : Nat, a + b + c + d ≤ rc →
                (r + 1) * (S + rc) + S + a + b + c + d ≤ (r + 1 + 1) * (S + rc) := fun _ _ _ _ _ _ => by
              rw [Nat.add_mul (r + 1) 1, Nat.one_mul]; omega
            exact hfin _ _ _ _ (ruleCost M1) hrc
          else
            simp only [hKr, ↓reduceIte]
            exact hih.mono (Nat.mul_le_mul_right _ (by omega))
        else
          exact False.elim (hrW (by omega))
  exact haux W (Nat.le_refl W)

/-- Unpack `FDerives Γ (zeroAboveForm X K) S` back into `ZeroAbove Γ X K`. -/
theorem zeroAbove_unpack {W M K S : Nat} {Γ : BForm} {X : BVec W}
    (hΓ : Γ.bSize ≤ M) (hX : X.maxSz M) (hF : FDerives Γ (zeroAboveForm X K) S) :
    ZeroAbove Γ X K (S + (W + 1) * ruleCost (addSz W M)) := by
  let M1 := addSz W M
  have hM_M1 : M ≤ M1 := (le_addSz W M).1
  have hsz : ∀ r ≤ W, (zeroAboveFormAux X K r).bSize ≤ M1 := fun r hr => by
    have h1 := bSize_zeroAboveFormAux hX K r
    have h2 : r * (2 * M + 6) ≤ W * (16 * (M + 2)) := Nat.mul_le_mul (by omega) (by omega)
    have hre : 16 * (W + 2) * (M + 2) = W * (16 * (M + 2)) + 2 * (16 * (M + 2)) := by
      rw [Nat.mul_comm 16 (W + 2), Nat.mul_assoc, Nat.add_mul W 2]
    dsimp only [M1, addSz]; omega
  have hdown : ∀ d ≤ W, FDerives Γ (zeroAboveFormAux X K (W - d)) (S + d * ruleCost M1) := by
    intro d hd
    induction d with
    | zero => rw [Nat.sub_zero, Nat.zero_mul, Nat.add_zero]; exact hF
    | succ d ih =>
        have hih := ih (by omega)
        have hsub : W - d = (W - (d + 1)) + 1 := by omega
        rw [hsub] at hih
        dsimp only [zeroAboveFormAux] at hih
        have hrW : W - (d + 1) < W := by omega
        simp only [hrW, ↓reduceDIte] at hih
        if hKr : K ≤ W - (d + 1) then
          simp only [hKr, ↓reduceIte] at hih
          refine (fderives_andEL hih).mono ?_
          have hΓ1 := Nat.le_trans hΓ hM_M1
          have h1 := hsz (W - (d + 1)) (by omega)
          have h2 : ((X ⟨W - (d + 1), hrW⟩).iff .bot).bSize ≤ M1 := by
            have hx := hX ⟨W - (d + 1), hrW⟩; have h4 := four_add_five_le_addSz W M
            dsimp only [M1, BForm.iff, BForm.bSize]; omega
          have hrc : 10 * Γ.bSize + 18 * (zeroAboveFormAux X K (W - (d + 1))).bSize +
              10 * ((X ⟨W - (d + 1), hrW⟩).iff .bot).bSize + 30 ≤ ruleCost M1 := by
            dsimp only [ruleCost]; omega
          have hfin : ∀ a b c e rc : Nat, a + b + c + e ≤ rc →
              S + d * rc + a + b + c + e ≤ S + (d + 1) * rc := fun _ _ _ _ _ _ => by
            rw [Nat.add_mul d 1, Nat.one_mul]; omega
          exact hfin _ _ _ _ (ruleCost M1) hrc
        else
          simp only [hKr, ↓reduceIte] at hih
          exact hih.mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) S)
  intro j hKj
  have hd := hdown (W - (j.1 + 1)) (by omega)
  have hsub : W - (W - (j.1 + 1)) = j.1 + 1 := by omega
  rw [hsub] at hd
  dsimp only [zeroAboveFormAux] at hd
  simp only [j.2, ↓reduceDIte, hKj, ↓reduceIte] at hd
  refine (fderives_andER hd).mono ?_
  have hΓ1 := Nat.le_trans hΓ hM_M1
  have h1 := hsz j.1 (Nat.le_of_lt j.2)
  have h2 : ((X j).iff .bot).bSize ≤ M1 := by
    have hx := hX j; have h4 := four_add_five_le_addSz W M
    dsimp only [M1, BForm.iff, BForm.bSize]; omega
  have hrc : 10 * Γ.bSize + 10 * (zeroAboveFormAux X K j.1).bSize +
      18 * ((X j).iff .bot).bSize + 30 ≤ ruleCost M1 := by
    dsimp only [ruleCost]; omega
  have hfin : ∀ a b c e rc : Nat, a + b + c + e ≤ rc →
      S + (W - (j.1 + 1)) * rc + a + b + c + e ≤ S + (W + 1) * rc := fun _ _ _ _ rc _ => by
    have hle : (W - (j.1 + 1)) * rc ≤ W * rc := Nat.mul_le_mul_right rc (by omega)
    rw [Nat.add_mul W 1, Nat.one_mul]; omega
  exact hfin _ _ _ _ (ruleCost M1) hrc

/-- Bit budget `bprB k = 2 * k^2 + 2 * k + 8` covering exact products of `≤ 2 * k` `k`-bit integers. -/
def bprB (k : Nat) : Nat := 2 * k ^ 2 + 2 * k + 8

/-- Small prime list `bprPs k` whose product exceeds `2 ^ (bprB k)`. -/
def bprPs (k : Nat) : List Nat := smallPrimes (bprB k)

/-- Product of the small prime modulus base `bprP k = prodList (bprPs k)`. -/
def bprP (k : Nat) : Nat := prodList (bprPs k)

/-- Upper bound `bprPMax k` on every prime in `bprPs k`. -/
def bprPMax (k : Nat) : Nat := smallPrimesBound (bprB k)

/-- Bit bound `bprKp k` exceeding every prime `p ∈ bprPs k` (`p < 2 ^ bprKp k`). -/
def bprKp (k : Nat) : Nat := bprB k + 6

/-- Bit bound `bprKP k` exceeding the full prime product `bprP k < 2 ^ bprKP k`. -/
def bprKP (k : Nat) : Nat := bprB k + bprKp k

/-- Inner modular-reduction cutoff `bprK k` for `prodModPrime`. -/
def bprK (k : Nat) : Nat := 2 * bprKp k + 2

/-- Discrete-log exponent cutoff `bprKe k` for `prodModPrime` on lists of length `≤ 2 * k`. -/
def bprKe (k : Nat) : Nat := bprKp k + 2 * k + 4

/-- CRT Lagrange-sum cutoff `bprKM k` for `crtReconstruct`. -/
def bprKM (k : Nat) : Nat := bprKp k + bprKP k + bprB k + 4

/-- Working bit-width `bprW k` (`O(k^2)`) satisfying all modular-arithmetic width preconditions. -/
def bprW (k : Nat) : Nat := 16 * (bprKM k + bprK k + bprKe k + 4)

/-- Master arithmetic specification of the BPR parameter family for `1 ≤ k`. -/
theorem bprParams_spec {k : Nat} (hk : 1 ≤ k) :
    (∀ p ∈ bprPs k, IsPrime p) ∧
    (bprPs k).Nodup ∧
    (∀ p ∈ bprPs k, p ≤ bprPMax k) ∧
    (∀ p ∈ bprPs k, p < 2 ^ bprKp k) ∧
    2 ^ bprB k ≤ bprP k ∧
    bprP k < 2 ^ bprKP k ∧
    (bprPs k).length ≤ bprB k ∧
    bprPMax k + 1 ≤ 2 ^ bprKp k := by
  have hs := smallPrimes_spec (bprB k)
  rcases hs with ⟨hpr, hpw, hle, hge, hlt, hlen⟩
  have hnd : (bprPs k).Nodup := hpw.imp (fun h => Nat.ne_of_lt h)
  have hpm : bprPMax k + 1 ≤ 2 ^ bprKp k := by
    have h1 := smallPrimesBound_le_two_pow (bprB k)
    have h2 : 2 ^ (bprB k + 5) + 1 ≤ 2 ^ (bprB k + 6) := by
      rw [show bprB k + 6 = (bprB k + 5) + 1 by omega, Nat.pow_succ 2 (bprB k + 5), Nat.mul_two]
      have hpos : 1 ≤ 2 ^ (bprB k + 5) := Nat.pow_pos (Nat.succ_pos _)
      omega
    dsimp only [bprPMax, bprKp]; omega
  have hplt : ∀ p ∈ bprPs k, p < 2 ^ bprKp k := fun p hp =>
    Nat.lt_of_le_of_lt (hle p hp) (by dsimp only [bprPMax] at hpm; omega)
  have hPKP : bprP k < 2 ^ bprKP k := by
    dsimp only [bprP, bprKP]; rw [Nat.pow_add]
    exact Nat.lt_of_lt_of_le hlt (Nat.mul_le_mul_left _ hpm)
  have _ := hk
  exact ⟨hpr, hnd, hle, hplt, hge, hPKP, hlen, hpm⟩

/-- `k ≤ bprW k`. -/
theorem k_le_bprW (k : Nat) : k ≤ bprW k := by
  unfold bprW bprKe; omega

/-- `2 * k ≤ bprW k`. -/
theorem two_mul_k_le_bprW (k : Nat) : 2 * k ≤ bprW k := by
  unfold bprW bprKe; omega

/-- `(bprPs k).length + 4 ≤ bprW k + 16`. -/
theorem bprPs_len_add_four_le (k : Nat) : (bprPs k).length + 4 ≤ bprW k + 16 := by
  have h := (smallPrimes_spec (bprB k)).2.2.2.2.2
  unfold bprPs; unfold bprW bprKM bprKP bprKp; omega

/-- `(bprPs k).length + 2 ≤ bprW k + 16`. -/
theorem bprPs_len_add_two_le (k : Nat) : (bprPs k).length + 2 ≤ bprW k + 16 :=
  Nat.le_trans (by omega) (bprPs_len_add_four_le k)

/-- Width guard `4 * bprKe k + 8 ≤ bprW k`. -/
theorem bprKe_width (k : Nat) : 4 * bprKe k + 8 ≤ bprW k := by unfold bprW; omega

/-- Width guard `4 * bprKe k + 18 ≤ bprW k` for `frege_prodModPrime_cons`. -/
theorem bprKe_cons_width (k : Nat) : 4 * bprKe k + 18 ≤ bprW k := by unfold bprW; omega

/-- Width guard `4 * bprK k + 8 ≤ bprW k`. -/
theorem bprK_width (k : Nat) : 4 * bprK k + 8 ≤ bprW k := by unfold bprW; omega

/-- Width guard `4 * bprKM k + 8 ≤ bprW k`. -/
theorem bprKM_width (k : Nat) : 4 * bprKM k + 8 ≤ bprW k := by unfold bprW; omega

/-- Width guard `4 * (bprKP k + 1) + 8 ≤ bprW k`. -/
theorem bprKP_succ_width (k : Nat) : 4 * (bprKP k + 1) + 8 ≤ bprW k := by
  unfold bprW bprKM; omega

/-- Width guard `bprKP k ≤ bprW k`. -/
theorem bprKP_le_bprW (k : Nat) : bprKP k ≤ bprW k := by unfold bprW bprKM; omega

/-- Width guard for CRT uniqueness in `frege_intProdConst_nil`. -/
theorem bpr_crt_nil_width (k : Nat) :
    2 * ((bprKM k + bprKP k + 3) + 3 * bprKP k + 5) + 8 ≤ bprW k := by
  unfold bprW bprKM; omega

/-- Width guard for CRT uniqueness in `intProdConst_cons_core`. -/
theorem bpr_crt_cons_width (k : Nat) :
    2 * ((bprKM k + bprKP k + 2 * bprK k + bprKp k + k + 7) + 3 * bprKP k + 5) + 8 ≤ bprW k := by
  unfold bprW bprKM bprKe; omega

/-- Width guard `4 * bprB k + 8 ≤ bprW k` for `modProdConst`. -/
theorem bprB_width (k : Nat) : 4 * bprB k + 8 ≤ bprW k := by unfold bprW bprKM; omega

/-- Width guard `2 * (bprB k + 16) + 8 ≤ bprW k` for `FModEq` modulo `m < 2^k`. -/
theorem bprB_mod_width (k : Nat) : 2 * (bprB k + 16) + 8 ≤ bprW k := by unfold bprW bprKM; omega

/-- Width guard `4 * (2 * k + 4) + 8 ≤ bprW k` for `2 * k`-bit exponents. -/
theorem bprExp_width (k : Nat) : 4 * (2 * k + 4) + 8 ≤ bprW k := by unfold bprW bprKe; omega

/-- Intermediate CRT quotient cutoff `bprKs k` for `intProdConst_cons_core`. -/
def bprKs (k : Nat) : Nat := bprKM k + bprKP k + 2 * bprK k + bprKp k + k + 5

/-- Width guard for CRT uniqueness in `intProdConst_cons_core` via `bprKs`. -/
theorem bpr_crt_cons_ks_width (k : Nat) :
    2 * ((bprKs k + 2) + 3 * bprKP k + 5) + 8 ≤ bprW k := by
  unfold bprKs bprW bprKM bprKe; omega

/-- `1 ≤ bprB k`. -/
theorem one_le_bprB (k : Nat) : 1 ≤ bprB k := by unfold bprB; omega

/-- `k + 2 ≤ bprB k`. -/
theorem k_add_two_le_bprB (k : Nat) : k + 2 ≤ bprB k := by unfold bprB; omega

/-- `k * n + 1 ≤ bprB k` whenever `n ≤ 2 * k`. -/
theorem mul_len_succ_le_bprB {k n : Nat} (hn : n ≤ 2 * k) : k * n + 1 ≤ bprB k := by
  have h1 : k * n ≤ k * (2 * k) := Nat.mul_le_mul_left k hn
  have h2 : k * (2 * k) = 2 * k ^ 2 := by rw [Nat.pow_two]; ac_rfl
  unfold bprB; omega

/-- `k + (k * n + 1) ≤ bprB k` whenever `n + 1 ≤ 2 * k`. -/
theorem cons_len_le_bprB {k n : Nat} (hn : n + 1 ≤ 2 * k) : k + (k * n + 1) ≤ bprB k := by
  have h1 : k * n ≤ k * (2 * k) := Nat.mul_le_mul_left k (Nat.le_of_succ_le hn)
  have h2 : k * (2 * k) = 2 * k ^ 2 := by rw [Nat.pow_two]; ac_rfl
  unfold bprB; omega

/-- `bprKp k ≤ bprKe k`. -/
theorem bprKp_le_bprKe (k : Nat) : bprKp k ≤ bprKe k := by unfold bprKe; omega

/-- `bprKp k + n ≤ bprKe k` whenever `n ≤ 2 * k`. -/
theorem bprKp_add_le_bprKe {k n : Nat} (hn : n ≤ 2 * k) : bprKp k + n ≤ bprKe k := by
  unfold bprKe; omega

/-- `2 * bprKp k ≤ bprK k`. -/
theorem two_bprKp_le_bprK (k : Nat) : 2 * bprKp k ≤ bprK k := by unfold bprK; omega

/-- `k ≤ bprK k`. -/
theorem k_le_bprK (k : Nat) : k ≤ bprK k := by unfold bprK bprKp bprB; omega

/-- `bprKp k + bprKP k + n ≤ bprKM k` whenever `n ≤ bprB k`. -/
theorem bprKp_KP_add_le_bprKM {k n : Nat} (hn : n ≤ bprB k) : bprKp k + bprKP k + n ≤ bprKM k := by
  unfold bprKM; omega

/-- `bprKP k ≤ bprKM k`. -/
theorem bprKP_le_bprKM (k : Nat) : bprKP k ≤ bprKM k := by unfold bprKM; omega

/-- `bprKP k + 1 ≤ bprKM k + bprKP k + 3`. -/
theorem bprKP_succ_le_nil_Km (k : Nat) : bprKP k + 1 ≤ bprKM k + bprKP k + 3 := by omega

/-- `bprKM k + bprKP k + 2 ≤ bprKs k`. -/
theorem bprKs_ge_spec (k : Nat) : bprKM k + bprKP k + 2 ≤ bprKs k := by unfold bprKs; omega

/-- `2 * bprK k + bprKp k + 4 ≤ bprKs k`. -/
theorem bprKs_ge_cons (k : Nat) : 2 * bprK k + bprKp k + 4 ≤ bprKs k := by unfold bprKs; omega

/-- `(bprKM k + bprKP k + 2) + k + bprKp k + 1 ≤ bprKs k`. -/
theorem bprKs_ge_mul (k : Nat) : (bprKM k + bprKP k + 2) + k + bprKp k + 1 ≤ bprKs k := by unfold bprKs; omega

/-- `bprKP k + 1 ≤ bprKs k + 2`. -/
theorem bprKP_succ_le_bprKs (k : Nat) : bprKP k + 1 ≤ bprKs k + 2 := by unfold bprKs; omega

/-- `m < 2 ^ bprB k` whenever `m ≤ 2 ^ k`. -/
theorem le_two_pow_lt_bprB {k m : Nat} (hm : m ≤ 2 ^ k) : m < 2 ^ bprB k := by
  have hk_lt : 2 ^ k < 2 ^ (k + 1) := by
    rw [Nat.pow_succ 2 k]
    have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
    omega
  exact Nat.lt_of_le_of_lt hm (Nat.lt_of_lt_of_le hk_lt (two_pow_le_two_pow (by unfold bprB; omega)))

/-- `1 < 2 ^ bprB k`. -/
theorem one_lt_two_pow_bprB (k : Nat) : 1 < 2 ^ bprB k :=
  le_two_pow_lt_bprB (Nat.pow_pos (by decide))

/-- Cutoff bound `(bprB k + 1) + k + bprB k + 1 ≤ 3 * bprB k`. -/
theorem modProd_cons_cut_le (k : Nat) : (bprB k + 1) + k + bprB k + 1 ≤ 3 * bprB k := by
  unfold bprB; omega

/-- Width guard `2 * (3 * bprB k + 8) + 8 ≤ bprW k` for `modProdConst`. -/
theorem bpr_modProd_width (k : Nat) : 2 * (3 * bprB k + 8) + 8 ≤ bprW k := by
  unfold bprW bprKM; omega

/-- Width guard `4 * (2 * k + 2) + 8 ≤ bprW k` for `2 * k + 2`-bit products. -/
theorem bpr_exp2_width (k : Nat) : 4 * (2 * k + 2) + 8 ≤ bprW k := by unfold bprW bprKe; omega

/-- Width guard `4 * (3 * k + 2) + 8 ≤ bprW k` for `3 * k + 2`-bit triple products. -/
theorem bpr_exp3_width (k : Nat) : 4 * (3 * k + 2) + 8 ≤ bprW k := by unfold bprW bprKe; omega

/-- Width guard `2 * (12 * k + 24) + 8 ≤ bprW k` for modular exponentiation congruence steps. -/
theorem bpr_exp_mod_width (k : Nat) : 2 * (12 * k + 24) + 8 ≤ bprW k := by unfold bprW bprKe; omega

/-- Overflow guard `a + b < 2 ^ bprW k` whenever `a, b < 2 ^ (3 * k + 2)`. -/
theorem exp3_add_lt_bprW {k a b : Nat} (ha : a < 2 ^ (3 * k + 2)) (hb : b < 2 ^ (3 * k + 2)) :
    a + b < 2 ^ bprW k := by
  have h1 : a + b < 2 ^ (3 * k + 3) := by rw [Nat.pow_succ, Nat.mul_two]; omega
  exact Nat.lt_of_lt_of_le h1 (two_pow_le_two_pow (by unfold bprW bprKe; omega))

/-- Strict width guard `2 * k < bprW k`. -/
theorem two_mul_k_lt_bprW (k : Nat) : 2 * k < bprW k := by unfold bprW bprKe; omega

attribute [irreducible] bprB bprKp bprKP bprK bprKe bprKM bprKs bprW

/-- Monotonicity of `prodModPrimeSz` in `p`. -/
theorem prodModPrimeSz_mono_p {W Llen p₁ p₂ M : Nat} (hp : p₁ ≤ p₂) :
    prodModPrimeSz W Llen p₁ M ≤ prodModPrimeSz W Llen p₂ M := by
  dsimp only [prodModPrimeSz]
  have hdl : p₁ * addSz W (addSz W (mulSz W (mulSz W M))) ≤ p₂ * addSz W (addSz W (mulSz W (mulSz W M))) :=
    Nat.mul_le_mul_right _ hp
  have hsum : sumBound W Llen (p₁ * addSz W (addSz W (mulSz W (mulSz W M)))) ≤
      sumBound W Llen (p₂ * addSz W (addSz W (mulSz W (mulSz W M)))) :=
    sumBound_mono (Nat.le_refl Llen) hdl
  have he := addSz_mono (W := W) (mulSz_mono (W := W) (mulSz_mono (W := W) hsum))
  have hpow : p₁ * addSz W (addSz W (mulSz W (mulSz W (sumBound W Llen (p₁ * addSz W (addSz W (mulSz W (mulSz W
      M)))))))) ≤
      p₂ * addSz W (addSz W (mulSz W (mulSz W (sumBound W Llen (p₂ * addSz W (addSz W (mulSz W (mulSz W M)))))))) :=
    Nat.mul_le_mul hp (addSz_mono (W := W) he)
  omega

/-- Monotonicity of `prodPrimeBase` in `p`. -/
theorem prodPrimeBase_mono_p {W Llen p₁ p₂ M : Nat} (hp : p₁ ≤ p₂) :
    prodPrimeBase W Llen p₁ M ≤ prodPrimeBase W Llen p₂ M := by
  dsimp only [prodPrimeBase]
  exact Nat.add_le_add (sumStep_mono (Nat.le_refl _) (Nat.mul_le_mul_right _ hp))
    (barStep_mono (barSz_mono (mulSz_mono (mulSz_mono (addSz_mono (addSz_mono (prodModPrimeSz_mono_p hp)))))))

/-- Monotonicity of `prodPrimeUnit` in `Llen` and `p`. -/
theorem prodPrimeUnit_mono {W L₁ L₂ p₁ p₂ M : Nat} (hL : L₁ ≤ L₂) (hp : p₁ ≤ p₂) :
    prodPrimeUnit W L₁ p₁ M ≤ prodPrimeUnit W L₂ p₂ M := by
  dsimp only [prodPrimeUnit]
  have hb : prodPrimeBase W L₁ p₁ M ≤ prodPrimeBase W L₂ p₂ M :=
    Nat.le_trans (prodPrimeBase_mono_len hL) (prodPrimeBase_mono_p hp)
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 4) (Nat.pow_le_pow_left (by omega) 2)) hb

/-- Monotonicity of `prodConsUnit` in `Llen` and `p`. -/
theorem prodConsUnit_mono {W L₁ L₂ p₁ p₂ M S₀ : Nat} (hL : L₁ ≤ L₂) (hp : p₁ ≤ p₂) :
    prodConsUnit W L₁ p₁ M S₀ ≤ prodConsUnit W L₂ p₂ M S₀ := by
  dsimp only [prodConsUnit, prodConsBase]
  have hsz : prodModPrimeSz W L₁ p₁ M ≤ prodModPrimeSz W L₂ p₂ M :=
    Nat.le_trans (prodModPrimeSz_mono_len hL) (prodModPrimeSz_mono_p hp)
  have hb : prodPrimeBase W L₁ p₁ M ≤ prodPrimeBase W L₂ p₂ M :=
    Nat.le_trans (prodPrimeBase_mono_len hL) (prodPrimeBase_mono_p hp)
  have hbar := barStep_mono (W := W) (barSz_mono (W := W)
    (barSz_mono (W := W) (barSz_mono (W := W) (addSz_mono (W := W) (addSz_mono (W := W) hsz)))))
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 6) (Nat.pow_le_pow_left (by omega) 2))
    (Nat.add_le_add (Nat.add_le_add_left hb S₀) hbar)

/-- Monotonicity of `crtReconSz` in `L` and `M`. -/
theorem crtReconSz_mono {W L₁ L₂ M₁ M₂ : Nat} (hL : L₁ ≤ L₂) (hM : M₁ ≤ M₂) :
    crtReconSz W L₁ M₁ ≤ crtReconSz W L₂ M₂ :=
  addSz_mono (mulSz_mono (mulSz_mono (sumBound_mono hL (mulSz_mono hM))))

/-- Monotonicity of `crtReconBase` in `L` and `S₀`. -/
theorem crtReconBase_mono {W L₁ L₂ M S₁ S₂ : Nat} (hL : L₁ ≤ L₂) (hS : S₁ ≤ S₂) :
    crtReconBase W L₁ M S₁ ≤ crtReconBase W L₂ M S₂ := by
  dsimp only [crtReconBase]
  have hB1 : sumBound W L₁ (mulSz W M) ≤ sumBound W L₂ (mulSz W M) := sumBound_mono hL (Nat.le_refl _)
  have hM2 := addSz_mono (W := W) (mulSz_mono (W := W) (mulSz_mono (W := W) (addSz_mono (W := W) hB1)))
  have hB2' : sumBound W L₁ (addSz W (mulSz W (mulSz W (addSz W (sumBound W L₁ (mulSz W M)))))) ≤
      sumBound W L₂ (addSz W (mulSz W (mulSz W (addSz W (sumBound W L₂ (mulSz W M)))))) :=
    sumBound_mono hL hM2
  have hmc : sumMoveCost W L₁ (addSz W (mulSz W (mulSz W (addSz W (sumBound W L₁ (mulSz W M)))))) ≤
      sumMoveCost W L₂ (addSz W (mulSz W (mulSz W (addSz W (sumBound W L₂ (mulSz W M)))))) := by
    dsimp only [sumMoveCost]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (sumStep_mono hL hM2) (vecStep_mono (addSz_mono (W := W) hB2')))
  exact Nat.add_le_add (Nat.add_le_add hS hmc)
    (barStep_mono (barSz_mono (barSz_mono (barSz_mono (addSz_mono (addSz_mono hB2'))))))

/-- Choice-free `NC¹` iterated integer product via CRT over `bprPs k`. -/
def intProdConst (k : Nat) (L : List (BVec (bprW k))) : BVec (bprW k) :=
  crtReconstruct (bprW k) (bprKM k) (bprPs k)
    ((bprPs k).map fun p => prodModPrime (bprW k) (bprK k) (bprKe k) p L)

/-- Formula size bound on each per-prime residue inside `intProdConst k L`. -/
def intProdResSz (k M : Nat) : Nat := prodModPrimeSz (bprW k) (2 * k) (bprPMax k) M

/-- Formula size bound on `intProdConst k L` for `L.length ≤ 2 * k`. -/
def intProdSz (k M : Nat) : Nat := crtReconSz (bprW k) (bprB k) (intProdResSz k M)

/-- Uniform `FModEq` witness-size bound for `intProdConst k L`. -/
def intProdModSz (k M : Nat) : Nat := barSzN (bprW k) 4 (intProdSz k M)

/-- Uniform proof-cost unit for `intProdConst k L` operations. -/
def intProdUnit (k M S₀ : Nat) : Nat :=
  let M_res := intProdResSz k M
  S₀ + prodConsUnit (bprW k) (2 * k) (bprPMax k) M S₀ +
    crtReconBase (bprW k) (bprB k) M_res (((bprW k) + 16) ^ 45 * prodPrimeUnit (bprW k) (2 * k) (bprPMax k) M) +
    barStep (bprW k) (barSzN (bprW k) 14 (intProdSz k M))

/-- `M ≤ intProdResSz k M`. -/
theorem le_intProdResSz (k M : Nat) (hM : 1 ≤ M) : M ≤ intProdResSz k M := by
  dsimp only [intProdResSz, prodModPrimeSz]
  have h1 : M ≤ addSz (bprW k) (mulSz (bprW k) (mulSz (bprW k) M)) :=
    Nat.le_trans (le_mulSz _ M).1 (Nat.le_trans (le_mulSz _ _).1 (le_addSz _ _).1)
  have h2 : 1 ≤ bprPMax k :=
      by dsimp only [bprPMax, smallPrimesBound]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have h3 : addSz (bprW k) (mulSz (bprW k) (mulSz (bprW k) M)) ≤
      (2 * k + 1) * addSz (bprW k) (addSz (bprW k) (mulSz (bprW k) (mulSz (bprW k) M))) :=
    Nat.le_trans (le_addSz _ _).1 (Nat.le_mul_of_pos_left _ (by omega))
  have _ := hM; omega

/-- `intProdResSz k M ≤ intProdSz k M`. -/
theorem intProdResSz_le_intProdSz (k M : Nat) : intProdResSz k M ≤ intProdSz k M :=
  Nat.le_trans (le_mulSz _ _).1 (Nat.le_trans (le_sumBound _ _ _)
    (Nat.le_trans (le_mulSz _ _).1 (Nat.le_trans (le_mulSz _ _).1 (le_addSz _ _).1)))

/-- `M ≤ intProdSz k M`. -/
theorem le_intProdSz (k M : Nat) (hM : 1 ≤ M) : M ≤ intProdSz k M :=
  Nat.le_trans (le_intProdResSz k M hM) (intProdResSz_le_intProdSz k M)

/-- Formula size bound for `intProdConst k L` (`L.length ≤ 2 * k`). -/
theorem maxSz_intProdConst {k M : Nat} {L : List (BVec (bprW k))}
    (hL : ∀ A ∈ L, A.maxSz M) (hM : 1 ≤ M) (hlen : L.length ≤ 2 * k) :
    (intProdConst k L).maxSz (intProdSz k M) := by
  have hs := smallPrimes_spec (bprB k)
  have hMres : 1 ≤ intProdResSz k M := Nat.le_trans hM (le_intProdResSz k M hM)
  refine maxSz_mono (maxSz_crtReconstruct (bprKM k) (bprPs k) _ hMres ?_)
    (crtReconSz_mono hs.2.2.2.2.2 (Nat.le_refl _))
  intro X hX
  rcases List.mem_map.mp hX with ⟨p, hp, rfl⟩
  have hpr := hs.1 p hp
  have hple := hs.2.2.1 p hp
  exact maxSz_mono (maxSz_prodModPrime hL hM (bprK k) (bprKe k) (by have := hpr.1; omega))
    (Nat.le_trans (prodModPrimeSz_mono_len hlen) (prodModPrimeSz_mono_p hple))

/-- Base CRT specification of `intProdConst k L`: `< bprP k`, `ZeroAbove ... (bprKP k)`, and
congruent to `prodModPrime ... ps[i] L` modulo each `ps[i]`. -/
def frege_intProdConst_spec {k M S₀ : Nat} {Γ : BForm} (L : List (BVec (bprW k)))
    (hk : 1 ≤ k) (hΓ : Γ.bSize ≤ M) (hL : ∀ A ∈ L, A.maxSz M) (hM : 1 ≤ M) (hlen : L.length ≤ 2 * k) :
      let U := intProdUnit k M S₀
    PProd (PProd (FDerives Γ (ltVec (intProdConst k L) (constVec (bprW k) (bprP k))) (bprScale (bprW k) * U))
                 (ZeroAbove Γ (intProdConst k L) (bprKP k) (bprScale (bprW k) * U)))
          (∀ i (hi : i < (bprPs k).length),
            FModEq Γ (bprPs k)[i] (bprKM k + bprKP k + 2) (intProdModSz k M)
              (intProdConst k L) (prodModPrime (bprW k) (bprK k) (bprKe k) (bprPs k)[i] L) (bprScale (bprW k) * U)) :=
                  by
  intro U
  rcases bprParams_spec hk with ⟨hpr, hnd, hple, hplt, _, hPKP, hpslen, _⟩
  let M_res := intProdResSz k M
  have hM_res : M ≤ M_res := le_intProdResSz k M hM
  have hMres_1 : 1 ≤ M_res := Nat.le_trans hM hM_res
  let rs := (bprPs k).map fun p => prodModPrime (bprW k) (bprK k) (bprKe k) p L
  have hrs_sz : ∀ X ∈ rs, X.maxSz M_res := fun X hX => by
    rcases List.mem_map.mp hX with ⟨p, hp, rfl⟩
    exact maxSz_mono (maxSz_prodModPrime hL hM (bprK k) (bprKe k) (by have := (hpr p hp).1; omega))
      (Nat.le_trans (prodModPrimeSz_mono_len hlen) (prodModPrimeSz_mono_p (hple p hp)))
  let S_r := ((bprW k) + 16) ^ 45 * prodPrimeUnit (bprW k) (2 * k) (bprPMax k) M
  have hzr : ∀ X ∈ rs, ZeroAbove Γ X (bprKp k) S_r := fun X hX => by
    rcases List.mem_map.mp hX with ⟨p, hp, rfl⟩
    have hlt := frege_prodModPrime_lt (W := bprW k) (K := bprK k) (K_p := bprKp k) (K_e := bprKe k) L hΓ hL hM
      (hpr p hp) (Nat.le_of_lt (hplt p hp))
      (Nat.lt_of_lt_of_le (hplt p hp) (two_pow_le_two_pow (bprKp_le_bprKe k)))
      (bprKp_add_le_bprKe hlen) (bprKe_width k)
    exact zeroAbove_mono hlt.2 (Nat.le_refl _)
      (Nat.mul_le_mul_left _ (prodPrimeUnit_mono hlen (hple p hp)))
  have hKP_KM : bprKp k + bprKP k + (bprPs k).length ≤ bprKM k := bprKp_KP_add_le_bprKM hpslen
  have hP_KM : bprP k < 2 ^ bprKM k := Nat.lt_of_lt_of_le hPKP (two_pow_le_two_pow (bprKP_le_bprKM k))
  have hKMW : 4 * bprKM k + 8 ≤ (bprW k) := bprKM_width k
  have hrec := frege_crtReconstruct_spec (M := M_res) (K_r := bprKp k) (K_P := bprKP k) (K_M := bprKM k)
    (bprPs k) rs (Nat.le_trans hΓ hM_res) hMres_1 hrs_sz hpr hnd hPKP hKP_KM hP_KM hKMW hzr
  have hbase_U : crtReconBase (bprW k) (bprPs k).length M_res S_r ≤ U :=
    Nat.le_trans (crtReconBase_mono hpslen (Nat.le_refl S_r))
      (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
  have hlen_W : (bprPs k).length + 4 ≤ (bprW k) + 16 := bprPs_len_add_four_le k
  have hMQ : barSz (bprW k) (barSz (bprW k) (crtReconSz (bprW k) (bprPs k).length M_res)) ≤ intProdModSz k M :=
    Nat.le_trans (barSz_mono (barSz_mono (crtReconSz_mono hpslen (Nat.le_refl M_res))))
      (barSzN_le_add (bprW k) (intProdSz k M) 2 2)
  have hcost : ∀ a, a ≤ 199 → ((bprW k) + 16) ^ a * ((bprPs k).length + 4) * crtReconBase (bprW k)
      (bprPs k).length M_res S_r ≤
      bprScale (bprW k) * U := fun a ha => by
    have h1 : ((bprW k) + 16) ^ a * ((bprPs k).length + 4) ≤ ((bprW k) + 16) ^ (a + 1) := by
      rw [Nat.pow_succ]; exact Nat.mul_le_mul_left _ hlen_W
    exact Nat.mul_le_mul (Nat.le_trans h1 (bar_pow_le_bprScale (by omega))) hbase_U
  refine ⟨⟨hrec.1.1.mono (hcost 46 (by decide)), zeroAbove_mono hrec.1.2 (Nat.le_refl _) (hcost 47 (by decide))⟩,
    fun i hi => ?_⟩
  have hi' := hrec.2 i hi
  have hget : rs.getD i (zeroVec (bprW k)) = prodModPrime (bprW k) (bprK k) (bprKe k) (bprPs k)[i] L := by
    have hlen_rs : i < rs.length := by dsimp only [rs]; simp [hi]
    simp only [List.getD, List.getElem?_eq_getElem hlen_rs, Option.getD_some, rs, List.getElem_map]
  rw [hget] at hi'
  exact fmodeq_mono hi' (Nat.le_refl _) hMQ (hcost 67 (by decide))

attribute [irreducible] intProdSz

private theorem crt_unique_bpr_cost {k X S₁ S₂ U : Nat} (hk : 1 ≤ k)
    (hS1 : S₁ ≤ 3 * (bprScale (bprW k) ^ 2 * U)) (hS2 : S₂ ≤ 3 * (bprScale (bprW k) ^ 2 * U))
    (hBar : barStep (bprW k) X ≤ U) :
    ((bprPs k).length + 2) * (bprW k + 16) ^ 222 * ((bprW k + 16) ^ 150 * (S₁ + S₂ + barStep (bprW k) X)) ≤
      bprScale (bprW k) ^ 4 * U := by
  have _ := hk
  have h2 : U ≤ bprScale (bprW k) ^ 2 * U := Nat.le_mul_of_pos_left U (one_le_bprScale_pow (bprW k) 2)
  have h7x : ∀ x : Nat, 3 * x + 3 * x + x = 7 * x := fun _ => by omega
  have hU_tot : S₁ + S₂ + barStep (bprW k) X ≤ 7 * (bprScale (bprW k) ^ 2 * U) :=
    Nat.le_trans (Nat.add_le_add (Nat.add_le_add hS1 hS2) (Nat.le_trans hBar h2)) (Nat.le_of_eq (h7x _))
  have hlen_W : (bprPs k).length + 2 ≤ bprW k + 16 := bprPs_len_add_two_le k
  have ha : ((bprPs k).length + 2) * (bprW k + 16) ^ 180 ≤ bprScale (bprW k) := by
    have hmul : ∀ a q : Nat, a ≤ q → a * q ^ 180 ≤ q ^ 181 := fun a q h => by
      rw [Nat.pow_succ q 180, Nat.mul_comm (q ^ 180) q]; exact Nat.mul_le_mul_right _ h
    exact Nat.le_trans (hmul _ _ hlen_W) (bar_pow_le_bprScale (by decide))
  have hb : ((bprW k + 16) ^ 42 * (bprW k + 16) ^ 150) * 7 ≤ bprScale (bprW k) := by
    rw [← Nat.pow_add (bprW k + 16) 42 150]
    have h1 : (bprW k + 16) ^ 192 * 7 ≤ (bprW k + 16) ^ 193 := by
      rw [Nat.mul_comm]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 7 ≤ 16)) (bar_16_mul_pow (bprW k) 192)
    exact Nat.le_trans h1 (bar_pow_le_bprScale (by decide))
  have hcoeff : ((bprPs k).length + 2) * (bprW k + 16) ^ 222 * ((bprW k + 16) ^ 150 * 7) ≤
      bprScale (bprW k) ^ 2 := by
    rw [show (222 : Nat) = 180 + 42 from rfl, Nat.pow_add (bprW k + 16) 180 42]
    have hre : ∀ a b c d : Nat, a * (b * c) * (d * 7) = (a * b) * ((c * d) * 7) := fun _ _ _ _ => by ac_rfl
    rw [hre, Nat.pow_two]
    exact Nat.mul_le_mul ha hb
  have hre2 : ∀ a b c d : Nat, a * b * (c * (7 * d)) = (a * b * (c * 7)) * d := fun _ _ _ _ => by ac_rfl
  calc ((bprPs k).length + 2) * (bprW k + 16) ^ 222 * ((bprW k + 16) ^ 150 * _)
      ≤ ((bprPs k).length + 2) * (bprW k + 16) ^ 222 * ((bprW k + 16) ^ 150 * (7 * (bprScale (bprW k) ^ 2 * U))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hU_tot)
    _ = (((bprPs k).length + 2) * (bprW k + 16) ^ 222 * ((bprW k + 16) ^ 150 * 7)) * (bprScale (bprW k) ^ 2 * U) :=
          hre2 _ _ _ _
    _ ≤ bprScale (bprW k) ^ 2 * (bprScale (bprW k) ^ 2 * U) := Nat.mul_le_mul_right _ hcoeff
    _ = bprScale (bprW k) ^ 4 * U := by rw [← Nat.mul_assoc, ← Nat.pow_add]

/-- Empty-list identity for `intProdConst`: `FVecEq Γ (intProdConst k []) (oneVec (bprW k))`. -/
theorem frege_intProdConst_nil {k M S₀ : Nat} {Γ : BForm}
    (hk : 1 ≤ k) (hΓ : Γ.bSize ≤ M) (hM : 1 ≤ M) :
      FVecEq Γ (intProdConst k []) (oneVec (bprW k)) (bprScale (bprW k) ^ 4 * intProdUnit k M S₀) := by
  let U := intProdUnit k M S₀
  rcases bprParams_spec hk with ⟨hpr, hnd, hple, hplt, hgeP, hPKP, hpslen, _⟩
  have hsp := frege_intProdConst_spec (M := M) (S₀ := S₀) [] hk hΓ
    (fun _ h => False.elim (List.not_mem_nil h)) hM (Nat.zero_le _)
  let M_ip := intProdSz k M
  let M_mod := intProdModSz k M
  have hM_ip : M ≤ M_ip := le_intProdSz k M hM
  have hMip_1 : 1 ≤ M_ip := Nat.le_trans hM hM_ip
  have hMip_mod : mulSz (bprW k) M_ip ≤ M_mod :=
    Nat.le_trans (mulSz_le_barSz (bprW k) M_ip) (barSzN_le_add (bprW k) M_ip 1 3)
  have hbar14 : barStep (bprW k) (barSzN (bprW k) 14 M_ip) ≤ U := Nat.le_add_left _ _
  have hbarN : ∀ n ≤ 14, barStep (bprW k) (barSzN (bprW k) n M_ip) ≤ U := fun n hn =>
    Nat.le_trans (barStep_mono (by
      have h := barSzN_le_add (bprW k) M_ip n (14 - n); rw [show n + (14 - n) = 14 by omega] at h; exact h)) hbar14
  have h1lt : FDerives Γ (ltVec (oneVec (bprW k)) (constVec (bprW k) (bprP k))) (bprScale (bprW k) * U) := by
    have h1P : 1 < bprP k := Nat.lt_of_lt_of_le (by
      have : 2 ^ 1 ≤ 2 ^ bprB k := two_pow_le_two_pow (one_le_bprB k)
      omega) hgeP
    have hPW : bprP k < 2 ^ (bprW k) := Nat.lt_of_lt_of_le hPKP (two_pow_le_two_pow (bprKP_le_bprW k))
    refine (frege_ltVec_constVec_true (W := bprW k) (M := M_ip) (Nat.le_trans hΓ hM_ip) hMip_1 h1P hPW).mono ?_
    have hob : orderBound (bprW k) M_ip ≤ mulSz (bprW k) M_ip :=
        Nat.le_trans (orderBound_le_addSz (bprW k) M_ip) (addSz_le_mulSz (bprW k) M_ip)
    have hsq : 10 ^ 12 * ((orderBound (bprW k) M_ip) ^ 2 + 1) ≤ 10 ^ 12 * ((mulSz (bprW k) M_ip) ^ 2 + 1) := by
      rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul hob hob) 1)
    exact Nat.le_trans hsq (Nat.le_trans (constCost_le_barStep (mulSz_le_barSz (bprW k) M_ip))
      (Nat.le_trans (hbarN 0 (by decide)) (Nat.le_mul_of_pos_left U (bprScale_pos (bprW k)))))
  let K_m := bprKM k + bprKP k + 3
  have hmods : ∀ i (hi : i < (bprPs k).length),
      FModEq Γ (bprPs k)[i] K_m (barSzN (bprW k) 5 M_ip) (intProdConst k []) (oneVec (bprW k)) (bprScale (bprW k)
          ^ 2 * U) := fun i hi => by
    let p := (bprPs k)[i]
    have hp := hpr p (List.getElem_mem hi)
    have hnil := frege_prodModPrime_nil (W := bprW k) (K := bprK k) (K_p := bprKp k) (K_e := bprKe k) hΓ hM hp
      (Nat.le_of_lt (hplt p (List.getElem_mem hi)))
      (Nat.lt_of_lt_of_le (hplt p (List.getElem_mem hi)) (two_pow_le_two_pow (bprKp_le_bprKe k)))
      (bprKp_le_bprKe k) (bprKe_width k)
    have hppu : prodPrimeUnit (bprW k) 0 p M ≤ U := by
      have h1 : prodPrimeUnit (bprW k) 0 p M ≤ prodConsUnit (bprW k) (2 * k) (bprPMax k) M S₀ := by
        have h1a := prodPrimeUnit_mono (W := bprW k) (M := M) (Nat.zero_le (2 * k)) (hple p (List.getElem_mem hi))
        dsimp only [prodPrimeUnit, prodConsUnit, prodConsBase] at h1a ⊢
        have hp46 : (bprPMax k + 2) ^ 4 ≤ (bprPMax k + 2) ^ 6 := by
          rw [show (6 : Nat)
              = 4 + 2 from rfl, Nat.pow_add]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
        exact Nat.le_trans h1a (Nat.mul_le_mul (Nat.mul_le_mul_right _ hp46)
          (Nat.le_trans (Nat.le_add_left _ S₀) (Nat.le_add_right _ _)))
      exact Nat.le_trans h1 (Nat.le_trans (Nat.le_add_left _ S₀) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_add_right _ _)))
    have hnil' : FVecEq Γ (prodModPrime (bprW k) (bprK k) (bprKe k) p []) (oneVec (bprW k)) (((bprW k) + 16) ^ 76 * U)
        :=
      fveceq_mono hnil (Nat.mul_le_mul_left _ hppu)
    have hP0_sz : (prodModPrime (bprW k) (bprK k) (bprKe k) p []).maxSz M_mod :=
      maxSz_mono (maxSz_prodModPrime (fun _ h => False.elim (List.not_mem_nil h)) hM (bprK k) (bprKe k)
        (Nat.le_of_lt hp.1))
        (Nat.le_trans (Nat.le_trans (prodModPrimeSz_mono_len (Nat.zero_le _))
            (prodModPrimeSz_mono_p (hple p (List.getElem_mem hi))))
          (Nat.le_trans (intProdResSz_le_intProdSz k M) (barSzN_le_add (bprW k) M_ip 0 4)))
    have hmod_1 : FModEq Γ p (bprKM k + bprKP k + 2) M_mod (prodModPrime (bprW k) (bprK k) (bprKe k) p [])
        (oneVec (bprW k))
        (bprScale (bprW k) * U) :=
      fmodeq_mono (fmodeq_of_fveceq_u (Nat.le_trans hΓ (Nat.le_trans hM_ip (barSzN_le_add (bprW k) M_ip 0 4)))
        hP0_sz (maxSz_mono (maxSz_constVec (bprW k) 1) (Nat.le_trans hMip_1 (barSzN_le_add (bprW k) M_ip 0 4)))
        (Nat.le_trans hMip_1 (barSzN_le_add (bprW k) M_ip 0 4))
        (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (mulSz_le_barSz (bprW k) M_mod)
            (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1)))
          (hbarN 5 (by decide)))
        (Nat.le_trans (vecStep_le_barStep (Nat.le_trans (mulSz_le_barSz (bprW k) M_mod) (le_addSz (bprW k) _).1))
          (hbarN 4 (by decide))) hnil') (Nat.le_refl _) (Nat.le_refl _)
        (Nat.mul_le_mul_right U (bar_pow_le_bprScale (by decide)))
    have htr := fmodeq_trans_u (a := 0) (b := 0) (U := bprScale (bprW k) * U)
      (Nat.le_trans hΓ (Nat.le_trans hM_ip (barSzN_le_add (bprW k) M_ip 0 4)))
      (maxSz_mono (maxSz_intProdConst (fun _ h => False.elim (List.not_mem_nil h)) hM (Nat.zero_le _))
        (barSzN_le_add (bprW k) M_ip 0 4))
      hP0_sz (maxSz_mono (maxSz_constVec (bprW k) 1) (Nat.le_trans hMip_1 (barSzN_le_add (bprW k) M_ip 0 4)))
      (Nat.le_trans hMip_1 (barSzN_le_add (bprW k) M_ip 0 4))
      (Nat.le_trans (barStep_mono (Nat.le_trans (mulSz_mono (le_addSz (bprW k) (addSz (bprW k) M_mod)).1)
          (mulSz_addSz2_le_barSz (bprW k) M_mod)))
        (Nat.le_trans (hbarN 5 (by decide)) (Nat.le_mul_of_pos_left U (bprScale_pos (bprW k)))))
      (fmodeq_mono (hsp.2 i hi) (Nat.le_refl _) (Nat.le_refl _)
          (by rw [Nat.pow_zero, Nat.one_mul]; exact Nat.le_refl _))
      (fmodeq_mono hmod_1 (Nat.le_refl _) (Nat.le_refl _) (by rw [Nat.pow_zero, Nat.one_mul]; exact Nat.le_refl _))
    refine fmodeq_mono htr (Nat.le_refl K_m) (Nat.le_trans (le_addSz (bprW k) _).1 (addSz2_le_barSz (bprW k) M_mod)) ?_
    have h9 : ((bprW k) + 16) ^ (max 0 0 + 9) ≤ bprScale (bprW k) := bar_pow_le_bprScale (by decide)
    rw [Nat.pow_two (bprScale (bprW k)), ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right U (Nat.mul_le_mul_right _ h9)
  have huq := frege_crt_unique (M := M_ip) (M' := barSzN (bprW k) 5 M_ip) (K_P := bprKP k) (K_m := K_m)
    (bprPs k) (Nat.le_trans hΓ hM_ip)
    (maxSz_intProdConst (fun _ h => False.elim (List.not_mem_nil h)) hM (Nat.zero_le _))
    (maxSz_mono (maxSz_constVec (bprW k) 1) hMip_1) hMip_1 (Nat.le_trans hMip_mod (barSzN_le_add (bprW k) M_ip 4 1))
    hpr hnd hPKP (bprKP_succ_le_nil_Km k) (bprKP_succ_width k)
    (bpr_crt_nil_width k) hsp.1.1 h1lt hmods
  have h1_le_3sc2 : bprScale (bprW k) * U ≤ 3 * (bprScale (bprW k) ^ 2 * U) :=
    Nat.le_trans (Nat.mul_le_mul_right U
      (by simpa [Nat.pow_one] using bprScale_pow_le (W := bprW k) (show 1 ≤ 2 by decide)))
      (Nat.le_mul_of_pos_left _ (by decide))
  have h2_le_3sc2 : bprScale (bprW k) ^ 2 * U ≤ 3 * (bprScale (bprW k) ^ 2 * U) :=
    Nat.le_mul_of_pos_left _ (by decide)
  exact fveceq_mono huq (crt_unique_bpr_cost (X := barSzN (bprW k) 8 (barSzN (bprW k) 5 M_ip))
    (S₁ := bprScale (bprW k) * U) (S₂ := bprScale (bprW k) ^ 2 * U)
    hk h1_le_3sc2 h2_le_3sc2 (by rw [barSzN_add]; exact hbarN 13 (by decide)))

/-- Pullback-capable cons step for `intProdConst`: derives `intProdConst k (A :: L) = mulVecW A (intProdConst k L)`
and `ZeroAbove Γ' (intProdConst k (A :: L)) (k + K_L)` under an extended context `Γ'` (`FDerives Γ' Γ U`)
without inflating the base element size `M`. -/
private theorem intProdConst_cons_core {k M K_L S₀ S_L U : Nat} {Γ Γ' : BForm}
    (A : BVec (bprW k)) (L : List (BVec (bprW k)))
    (hk : 1 ≤ k) (hΓ : Γ.bSize ≤ M) (hΓ' : Γ'.bSize ≤ barSzN (bprW k) 1 (intProdSz k M))
    (hpb : FDerives Γ' Γ U)
    (hA : A.maxSz M) (hL : ∀ X ∈ L, X.maxSz M) (hM : 1 ≤ M)
    (hlen : L.length + 1 ≤ 2 * k) (hK_B : k + K_L ≤ bprB k)
    (hzA : ZeroAbove Γ A k S₀) (hzL : ZeroAbove Γ' (intProdConst k L) K_L S_L)
    (hU_ip : intProdUnit k M S₀ ≤ U) (hU_L : S_L ≤ U) :
      FVecEq Γ' (intProdConst k (A :: L)) (mulVecW A (intProdConst k L)) (bprScale (bprW k) ^ 4 * U) ∧
    ZeroAbove Γ' (intProdConst k (A :: L)) (k + K_L) (bprScale (bprW k) ^ 5 * U) := by
  rcases bprParams_spec hk with ⟨hpr, hnd, hple, hplt, hgeP, hPKP, hpslen, _⟩
  have hAL : ∀ X ∈ A :: L, X.maxSz M := fun X hX => by rcases List.mem_cons.mp hX with rfl | h; exact hA; exact hL X h
  have hsp_AL := frege_intProdConst_spec (M := M) (S₀ := S₀) (A :: L) hk hΓ hAL hM hlen
  have hsp_L := frege_intProdConst_spec (M := M) (S₀ := S₀) L hk hΓ hL hM (Nat.le_of_succ_le hlen)
  let M_ip := intProdSz k M
  let M_mod := intProdModSz k M
  have hM_ip : M ≤ M_ip := le_intProdSz k M hM
  have hMip_1 : 1 ≤ M_ip := Nat.le_trans hM hM_ip
  have hbar14 : barStep (bprW k) (barSzN (bprW k) 14 M_ip) ≤ U := Nat.le_trans (Nat.le_add_left _ _) hU_ip
  have hbarN : ∀ n ≤ 14, barStep (bprW k) (barSzN (bprW k) n M_ip) ≤ U := fun n hn =>
    Nat.le_trans (barStep_mono (by
      have h := barSzN_le_add (bprW k) M_ip n (14 - n); rw [show n + (14 - n) = 14 by omega] at h; exact h)) hbar14
  have hrc_b2 : ruleCost (barSzN (bprW k) 2 M_ip) ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1))
        (hbarN 2 (by decide))
  have hrc_b8 : ruleCost (barSzN (bprW k) 8 M_ip) ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1))
        (hbarN 8 (by decide))
  have hS0_U : S₀ ≤ U :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_right S₀ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
        hU_ip
  have hAL_sz : (intProdConst k (A :: L)).maxSz M_ip := maxSz_intProdConst hAL hM hlen
  have hL_sz : (intProdConst k L).maxSz M_ip := maxSz_intProdConst hL hM (Nat.le_of_succ_le hlen)
  have hMul_b1 : (mulVecW A (intProdConst k L)).maxSz (barSzN (bprW k) 1 M_ip) :=
    maxSz_mono (maxSz_mulVecW_simple (maxSz_mono hA hM_ip) hL_sz) (mulSz_le_barSz (bprW k) M_ip)
  have hzA' : ZeroAbove Γ' A k (3 * U) :=
    zeroAbove_mono (zeroAbove_pullback (M := barSzN (bprW k) 1 M_ip) hΓ'
      (Nat.le_trans hΓ (Nat.le_trans hM_ip (barSzN_le_add (bprW k) M_ip 0 1)))
      (maxSz_mono hA (Nat.le_trans hM_ip (barSzN_le_add (bprW k) M_ip 0 1))) hpb hzA) (Nat.le_refl k) (by
        have hr4 : ruleCost (4 * barSzN (bprW k) 1 M_ip + 5) ≤ U :=
          Nat.le_trans (ruleCost_mono (Nat.le_trans (four_add_five_le_addSz (bprW k) _)
            (Nat.le_trans (le_addSz (bprW k) _).1 (addSz2_le_barSz (bprW k) _)))) hrc_b2
        have hg : ∀ a b : Nat, a ≤ U → b ≤ U → U + a + b ≤ 3 * U := fun _ _ _ _ => by omega
        exact hg _ _ hS0_U hr4)
  have hzMul : ZeroAbove Γ' (mulVecW A (intProdConst k L)) (k + K_L) (((bprW k) + 16) ^ 5 * U) := by
    have hz := zeroAbove_mulVecW_u (M := barSzN (bprW k) 1 M_ip) (c₁ := 3) (c₂ := 1) (U := U)
      hΓ' (maxSz_mono hA (Nat.le_trans hM_ip (barSzN_le_add (bprW k) M_ip 0 1)))
      (maxSz_mono hL_sz (barSzN_le_add (bprW k) M_ip 0 1)) (Nat.le_trans hMip_1 (barSzN_le_add (bprW k) M_ip 0 1))
      (hbarN 1 (by decide)) hzA' (zeroAbove_mono hzL (Nat.le_refl K_L) (by rw [Nat.one_mul]; exact hU_L))
    refine zeroAbove_mono hz (Nat.le_refl _) (Nat.mul_le_mul_right U ?_)
    have hq : ∀ q : Nat, 1 ≤ q ^ 4 → 16 * q ^ 4 ≤ q ^ 5 → q ^ 4 * (3 + 1) + 1 ≤ q ^ 5 :=
      fun _ _ _ => by omega
    exact hq (bprW k + 16) (bar_pow_pos (bprW k) 4) (bar_16_mul_pow (bprW k) 4)
  have h1_le_sc2 : bprScale (bprW k) * U ≤ 3 * (bprScale (bprW k) ^ 2 * U) :=
    Nat.le_trans (Nat.mul_le_mul_right U
      (by simpa [Nat.pow_one] using bprScale_pow_le (W := bprW k) (show 1 ≤ 2 by decide)))
      (Nat.le_mul_of_pos_left _ (by decide))
  have hMul_lt : FDerives Γ' (ltVec (mulVecW A (intProdConst k L)) (constVec (bprW k) (bprP k)))
      (3 * (bprScale (bprW k) ^ 2 * U)) := by
    have hKN : 2 ^ (k + K_L) ≤ bprP k := Nat.le_trans (two_pow_le_two_pow hK_B) hgeP
    have hPW : bprP k < 2 ^ (bprW k) := Nat.lt_of_lt_of_le hPKP (two_pow_le_two_pow (bprKP_le_bprW k))
    refine (frege_ltVec_of_zeroAbove (M := barSzN (bprW k) 1 M_ip) hΓ'
      hMul_b1 (Nat.le_trans hMip_1 (barSzN_le_add (bprW k) M_ip 0 1)) hKN hPW hzMul).mono (Nat.le_trans ?_ h1_le_sc2)
    have hrc7 : ruleCost7 (orderBound (bprW k) (barSzN (bprW k) 1 M_ip)) ≤ U :=
      Nat.le_trans (ruleCost7_orderBound_le_barStep (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1))
          (hbarN 1 (by decide))
    have hin : ((bprW k) + 16) ^ 5 * U + ruleCost7 (orderBound (bprW k) (barSzN (bprW k) 1 M_ip)) ≤ 2 * ((bprW k)
        + 16) ^ 5 * U := by
      rw [Nat.two_mul (((bprW k) + 16) ^ 5), Nat.add_mul]
      exact Nat.add_le_add_left (Nat.le_trans hrc7 (Nat.le_mul_of_pos_left U (bar_pow_pos (bprW k) 5))) _
    exact Nat.le_trans (Nat.mul_le_mul (Nat.add_le_add_left (by decide : 1 ≤ 16) (bprW k)) hin) (by
      have h1 : ((bprW k) + 16) * (2 * ((bprW k) + 16) ^ 5 * U) = 2 * ((bprW k) + 16) ^ 6 * U := by
        rw [← Nat.mul_assoc ((bprW k) + 16), Nat.mul_left_comm ((bprW k) + 16) 2, Nat.mul_comm ((bprW k)
            + 16), ← Nat.pow_succ]
      rw [h1]
      exact Nat.le_trans (small_mul_pow_le (by decide)) (Nat.mul_le_mul_right U (bar_pow_le_bprScale (by decide))))
  have hAL_lt' : FDerives Γ' (ltVec (intProdConst k (A :: L)) (constVec (bprW k) (bprP k))) (3 * (bprScale (bprW k)
      ^ 2 * U)) := by
    have h0 := hsp_AL.1.1.mono (Nat.mul_le_mul_left _ hU_ip)
    have hraw := fderives_pullback (M := barSzN (bprW k) 1 M_ip) hΓ'
      (Nat.le_trans hΓ (Nat.le_trans hM_ip (barSzN_le_add (bprW k) M_ip 0 1)))
      (Nat.le_trans (bSize_ltVec_addSz hAL_sz (maxSz_mono (maxSz_constVec (bprW k) _) hMip_1))
        (Nat.le_trans (le_addSz (bprW k) _).1 (addSz2_le_barSz (bprW k) M_ip))) hpb h0
    refine hraw.mono ?_
    have hU2 : U ≤ bprScale (bprW k) ^ 2 * U := Nat.le_mul_of_pos_left U (one_le_bprScale_pow (bprW k) 2)
    have h12 : bprScale (bprW k) * U ≤ bprScale (bprW k) ^ 2 * U :=
      Nat.mul_le_mul_right U (by simpa [Nat.pow_one] using bprScale_pow_le (W := bprW k) (show 1 ≤ 2 by decide))
    have hr1 : ruleCost (barSzN (bprW k) 1 M_ip) ≤ bprScale (bprW k) ^ 2 * U :=
      Nat.le_trans (ruleCost_mono (barSzN_le_add (bprW k) M_ip 1 1)) (Nat.le_trans hrc_b2 hU2)
    have h3 : ∀ x : Nat, x + x + x = 3 * x := fun _ => by omega
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hU2 h12) hr1) (Nat.le_of_eq (h3 _))
  have hmods : ∀ i (hi : i < (bprPs k).length),
      FModEq Γ' (bprPs k)[i] (bprKs k + 2) (barSzN (bprW k) 6 M_ip)
        (intProdConst k (A :: L)) (mulVecW A (intProdConst k L)) (3 * (bprScale (bprW k) ^ 2 * U)) := fun i hi => by
    let p := (bprPs k)[i]
    have hp := hpr p (List.getElem_mem hi)
    have hpc_U : prodConsUnit (bprW k) (L.length + 1) p M S₀ ≤ U :=
      Nat.le_trans (prodConsUnit_mono hlen (hple p (List.getElem_mem hi)))
        (Nat.le_trans (Nat.le_add_left _ S₀) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
            hU_ip)))
    have hcons := frege_prodModPrime_cons (W := bprW k) (K := bprK k) (K_p := bprKp k) (K_e :=
        bprKe k) A L hΓ hA hL hM hp
      (Nat.le_of_lt (hplt p (List.getElem_mem hi)))
      (Nat.lt_of_lt_of_le (hplt p (List.getElem_mem hi)) (two_pow_le_two_pow (bprKp_le_bprKe k)))
      (bprKp_add_le_bprKe hlen) (two_bprKp_le_bprK k)
      (bprK_width k) (bprKe_cons_width k)
      (zeroAbove_mono hzA (k_le_bprK k) (Nat.le_refl S₀))
    have hMp_mod : barSz (bprW k) (barSz (bprW k) (barSz (bprW k) (addSz (bprW k) (addSz (bprW k)
        (prodModPrimeSz (bprW k) (L.length + 1) p M))))) ≤ M_mod := by
      have h1 : prodModPrimeSz (bprW k) (L.length + 1) p M ≤ M_ip :=
        Nat.le_trans (Nat.le_trans (prodModPrimeSz_mono_len hlen)
            (prodModPrimeSz_mono_p (hple p (List.getElem_mem hi))))
          (intProdResSz_le_intProdSz k M)
      exact barSz_mono (barSz_mono (barSz_mono (Nat.le_trans (addSz_mono (addSz_mono h1)) (addSz2_le_barSz (bprW k)
          M_ip))))
    have hAL_P : FModEq Γ p (bprKs k) M_mod (intProdConst k (A :: L)) (prodModPrime (bprW k) (bprK k) (bprKe k)
        p (A :: L))
        (bprScale (bprW k) * U) :=
      fmodeq_mono (hsp_AL.2 i hi) (bprKs_ge_spec k) (Nat.le_refl M_mod) (Nat.mul_le_mul_left _ hU_ip)
    have hP_AP : FModEq Γ p (bprKs k) M_mod (prodModPrime (bprW k) (bprK k) (bprKe k) p (A :: L))
        (mulVecW A (prodModPrime (bprW k) (bprK k) (bprKe k) p L)) (bprScale (bprW k) * U) :=
      fmodeq_mono hcons (bprKs_ge_cons k) hMp_mod
        (Nat.mul_le_mul (bar_pow_le_bprScale (by decide)) hpc_U)
    have hPL_sz : (prodModPrime (bprW k) (bprK k) (bprKe k) p L).maxSz M_mod :=
      maxSz_mono (maxSz_prodModPrime hL hM (bprK k) (bprKe k) (Nat.le_of_lt hp.1))
        (Nat.le_trans (Nat.le_trans (prodModPrimeSz_mono_len (Nat.le_of_succ_le hlen))
            (prodModPrimeSz_mono_p (hple p (List.getElem_mem hi))))
          (Nat.le_trans (intProdResSz_le_intProdSz k M) (barSzN_le_add (bprW k) M_ip 0 4)))
    have hPA_sz : (prodModPrime (bprW k) (bprK k) (bprKe k) p (A :: L)).maxSz M_mod :=
      maxSz_mono (maxSz_prodModPrime hAL hM (bprK k) (bprKe k) (Nat.le_of_lt hp.1))
        (Nat.le_trans (Nat.le_trans (prodModPrimeSz_mono_len hlen)
            (prodModPrimeSz_mono_p (hple p (List.getElem_mem hi))))
          (Nat.le_trans (intProdResSz_le_intProdSz k M) (barSzN_le_add (bprW k) M_ip 0 4)))
    have hΓ_m : Γ.bSize ≤ M_mod := Nat.le_trans hΓ (Nat.le_trans hM_ip (barSzN_le_add (bprW k) M_ip 0 4))
    have hA_m : A.maxSz M_mod := maxSz_mono hA (Nat.le_trans hM_ip (barSzN_le_add (bprW k) M_ip 0 4))
    have hL_m : (intProdConst k L).maxSz M_mod := maxSz_mono hL_sz (barSzN_le_add (bprW k) M_ip 0 4)
    have hAL_m : (intProdConst k (A :: L)).maxSz M_mod := maxSz_mono hAL_sz (barSzN_le_add (bprW k) M_ip 0 4)
    have hMm1 : 1 ≤ M_mod := Nat.le_trans hMip_1 (barSzN_le_add (bprW k) M_ip 0 4)
    have hL_PL := fmodeq_mono (hsp_L.2 i hi) (Nat.le_refl _) (Nat.le_refl M_mod) (Nat.mul_le_mul_left _ hU_ip)
    have hPL_L : FModEq Γ p (bprKM k + bprKP k + 2) M_mod (prodModPrime (bprW k) (bprK k) (bprKe k) p L)
        (intProdConst k L)
        (((bprW k) + 16) ^ 1 * (bprScale (bprW k) * U)) :=
      fmodeq_symm_u (a := 0) (U := bprScale (bprW k) * U) hΓ_m hL_m hPL_sz hMm1
        (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (addSz_mulSz_le_barSz (bprW k) M_mod)
          (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1))) (Nat.le_trans (hbarN 5 (by decide))
              (Nat.le_mul_of_pos_left U (bprScale_pos (bprW k)))))
        (fmodeq_mono hL_PL (Nat.le_refl _) (Nat.le_refl _) (by rw [Nat.pow_zero, Nat.one_mul]; exact Nat.le_refl _))
    have hA_refl : FModEq Γ p (bprKM k + bprKP k + 2) M_mod A A (((bprW k) + 16) ^ 2 * (bprScale (bprW k) * U)) :=
      fmodeq_of_fveceq_u (a := 0) (U := bprScale (bprW k) * U) hΓ_m hA_m hA_m hMm1
        (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (mulSz_le_barSz (bprW k) M_mod)
            (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1)))
          (Nat.le_trans (hbarN 5 (by decide)) (Nat.le_mul_of_pos_left U (bprScale_pos (bprW k)))))
        (Nat.le_trans (vecStep_le_barStep (Nat.le_trans (mulSz_le_barSz (bprW k) M_mod) (le_addSz (bprW k) _).1))
          (Nat.le_trans (hbarN 4 (by decide)) (Nat.le_mul_of_pos_left U (bprScale_pos (bprW k)))))
        (fveceq_mono (fveceq_refl Γ A hΓ_m hA_m) (by
          rw [Nat.pow_zero, Nat.one_mul]
          exact Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz (bprW k) M_mod).1 (le_addSz (bprW k) _).1))
            (Nat.le_trans (hbarN 4 (by decide)) (Nat.le_mul_of_pos_left U (bprScale_pos (bprW k))))))
    have hzPL : ZeroAbove Γ (prodModPrime (bprW k) (bprK k) (bprKe k) p L) (bprKp k) (((bprW k) + 16)
        ^ 0 * (bprScale (bprW k) * U)) := by
      have hlt := frege_prodModPrime_lt (W := bprW k) (K := bprK k) (K_p := bprKp k) (K_e := bprKe k) L hΓ hL hM hp
        (Nat.le_of_lt (hplt p (List.getElem_mem hi)))
        (Nat.lt_of_lt_of_le (hplt p (List.getElem_mem hi)) (two_pow_le_two_pow (bprKp_le_bprKe k)))
        (bprKp_add_le_bprKe (Nat.le_of_succ_le hlen)) (bprKe_width k)
      have hpu : prodPrimeUnit (bprW k) L.length p M ≤ U := by
        have h1 := prodPrimeUnit_mono (W := bprW k) (M := M) (Nat.le_succ L.length) (Nat.le_refl p)
        have h2 : prodPrimeUnit (bprW k) (L.length + 1) p M ≤ prodConsUnit (bprW k) (L.length + 1) p M S₀ := by
          dsimp only [prodPrimeUnit, prodConsUnit, prodConsBase]
          have hp46 : (p + 2) ^ 4 ≤ (p + 2) ^ 6 := by
            rw [show (6 : Nat)
                = 4 + 2 from rfl, Nat.pow_add]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
          exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hp46) (Nat.le_trans (Nat.le_add_left _ S₀)
              (Nat.le_add_right _ _))
        exact Nat.le_trans h1 (Nat.le_trans h2 hpc_U)
      exact zeroAbove_mono hlt.2 (Nat.le_refl _) (by
        rw [Nat.pow_zero, Nat.one_mul]; exact Nat.mul_le_mul (bar_pow_le_bprScale (by decide)) hpu)
    have hAP_AL := fmodeq_mul_u (a := 2) (b := 1) (c := 0) (U := bprScale (bprW k) * U)
      hΓ_m hA_m hA_m hPL_sz hL_m hMm1
      (Nat.le_trans (hbarN 5 (by decide)) (Nat.le_mul_of_pos_left U (bprScale_pos (bprW k))))
      (zeroAbove_mono hzA (Nat.le_refl k)
          (by rw [Nat.pow_zero,
          Nat.one_mul]; exact Nat.le_trans hS0_U (Nat.le_mul_of_pos_left U (bprScale_pos (bprW k)))))
      hzPL hA_refl hPL_L
    have hM5 : addSz (bprW k) (mulSz (bprW k) M_mod) ≤ barSzN (bprW k) 5 M_ip := addSz_mulSz_le_barSz (bprW k) M_mod
    have hAP_AL' : FModEq Γ p (bprKs k) (barSzN (bprW k) 5 M_ip)
        (mulVecW A (prodModPrime (bprW k) (bprK k) (bprKe k) p L)) (mulVecW A (intProdConst k L))
        (((bprW k) + 16) ^ 21 * (bprScale (bprW k) * U)) :=
      fmodeq_mono hAP_AL (bprKs_ge_mul k) hM5 (Nat.mul_le_mul_right _ (bar_pow_le (by decide)))
    have hΓ5 : Γ.bSize ≤ barSzN (bprW k) 5 M_ip := Nat.le_trans hΓ_m (barSzN_le_add (bprW k) M_ip 4 1)
    have hAL5 : (intProdConst k (A :: L)).maxSz (barSzN (bprW k) 5 M_ip) :=
        maxSz_mono hAL_m (barSzN_le_add (bprW k) M_ip 4 1)
    have hPA5 : (prodModPrime (bprW k) (bprK k) (bprKe k) p (A :: L)).maxSz (barSzN (bprW k) 5 M_ip) :=
      maxSz_mono hPA_sz (barSzN_le_add (bprW k) M_ip 4 1)
    have hAPL5 : (mulVecW A (prodModPrime (bprW k) (bprK k) (bprKe k) p L)).maxSz (barSzN (bprW k) 5 M_ip) :=
      maxSz_mono (maxSz_mulVecW_simple hA_m hPL_sz) (mulSz_le_barSz (bprW k) M_mod)
    have hMul5 : (mulVecW A (intProdConst k L)).maxSz (barSzN (bprW k) 5 M_ip) :=
      maxSz_mono hMul_b1 (barSzN_le_add (bprW k) M_ip 1 4)
    have h5_1 : 1 ≤ barSzN (bprW k) 5 M_ip := Nat.le_trans hMm1 (barSzN_le_add (bprW k) M_ip 4 1)
    let M5 := barSzN (bprW k) 5 M_ip
    have htr1 : FModEq Γ p (bprKs k + 1) (addSz (bprW k) M5)
        (intProdConst k (A :: L)) (mulVecW A (prodModPrime (bprW k) (bprK k) (bprKe k) p L))
        (((bprW k) + 16) ^ 9 * (bprScale (bprW k) * U)) :=
      fmodeq_trans_u (W := bprW k) (M := M5) (a := 0) (b := 0) (U := bprScale (bprW k) * U)
        hΓ5 hAL5 hPA5 hAPL5 h5_1
        (Nat.le_trans (barStep_mono (Nat.le_trans
            (mulSz_mono (le_addSz (bprW k) (addSz (bprW k) M5)).1)
            (mulSz_addSz2_le_barSz (bprW k) M5)))
          (Nat.le_trans (hbarN 6 (by decide)) (Nat.le_mul_of_pos_left U (bprScale_pos (bprW k)))))
        (fmodeq_mono hAL_P (Nat.le_refl _) (barSzN_le_add (bprW k) M_ip 4 1)
            (by rw [Nat.pow_zero, Nat.one_mul]; exact Nat.le_refl _))
        (fmodeq_mono hP_AP (Nat.le_refl _) (barSzN_le_add (bprW k) M_ip 4 1)
            (by rw [Nat.pow_zero, Nat.one_mul]; exact Nat.le_refl _))
    have htr2 : FModEq Γ p (bprKs k + 2) (addSz (bprW k) (addSz (bprW k) M5))
        (intProdConst k (A :: L)) (mulVecW A (intProdConst k L))
        (((bprW k) + 16) ^ 30 * (bprScale (bprW k) * U)) :=
      fmodeq_trans_u (W := bprW k) (M := addSz (bprW k) M5) (a := 9) (b := 21) (U := bprScale (bprW k) * U)
        (Nat.le_trans hΓ5 (le_addSz (bprW k) M5).1) (maxSz_mono hAL5 (le_addSz (bprW k) M5).1)
        (maxSz_mono hAPL5 (le_addSz (bprW k) M5).1) (maxSz_mono hMul5 (le_addSz (bprW k) M5).1)
        (Nat.le_trans h5_1 (le_addSz (bprW k) M5).1)
        (Nat.le_trans (barStep_mono (mulSz_addSz2_le_barSz (bprW k) M5))
          (Nat.le_trans (hbarN 6 (by decide)) (Nat.le_mul_of_pos_left U (bprScale_pos (bprW k)))))
        htr1
        (fmodeq_mono hAP_AL' (Nat.le_succ (bprKs k)) (le_addSz (bprW k) M5).1 (Nat.le_refl _))
    have hmod_Γ : FModEq Γ p (bprKs k + 2) (barSzN (bprW k) 6 M_ip) (intProdConst k (A :: L))
        (mulVecW A (intProdConst k L))
        (bprScale (bprW k) ^ 2 * U) :=
      fmodeq_mono htr2 (Nat.le_refl (bprKs k + 2)) (addSz2_le_barSz (bprW k) M5) (by
        have h30 : ((bprW k) + 16) ^ 30 ≤ bprScale (bprW k) := bar_pow_le_bprScale (by decide)
        rw [Nat.pow_two (bprScale (bprW k)),
            ← Nat.mul_assoc]; exact Nat.mul_le_mul_right U (Nat.mul_le_mul_right _ h30))
    have hpb_mod := fmodeq_pullback (M := barSzN (bprW k) 6 M_ip)
      (Nat.le_trans hΓ' (barSzN_le_add (bprW k) M_ip 1 5))
      (Nat.le_trans hΓ5 (barSzN_le_add (bprW k) M_ip 5 1))
      (maxSz_mono hAL5 (barSzN_le_add (bprW k) M_ip 5 1))
      (maxSz_mono hMul5 (barSzN_le_add (bprW k) M_ip 5 1))
      (Nat.le_refl _) (Nat.le_trans h5_1 (barSzN_le_add (bprW k) M_ip 5 1)) hpb hmod_Γ
    refine fmodeq_mono hpb_mod (Nat.le_refl _) (Nat.le_refl _) ?_
    have hU2 : U ≤ bprScale (bprW k) ^ 2 * U := Nat.le_mul_of_pos_left U (one_le_bprScale_pow (bprW k) 2)
    have hr7 : ruleCost (4 * addSz (bprW k) (mulSz (bprW k) (barSzN (bprW k) 6 M_ip)) + 5) ≤ bprScale (bprW k)
        ^ 2 * U :=
      Nat.le_trans (ruleCost_mono (Nat.le_trans (four_add_five_le_addSz (bprW k) _)
        (Nat.le_trans (addSz2_mulSz_le_barSz (bprW k) (barSzN (bprW k) 6 M_ip)) (barSzN_le_add (bprW k) M_ip 7 1))))
        (Nat.le_trans hrc_b8 hU2)
    have h3x : ∀ x : Nat, x + x + x = 3 * x := fun _ => by omega
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hU2 (Nat.le_refl _)) hr7) (Nat.le_of_eq (h3x _))
  have huq := frege_crt_unique (W := bprW k) (M := barSzN (bprW k) 1 M_ip) (M' := barSzN (bprW k) 6 M_ip) (K_P :=
      bprKP k) (K_m := bprKs k + 2)
    (bprPs k) hΓ' (maxSz_mono hAL_sz (barSzN_le_add (bprW k) M_ip 0 1)) hMul_b1
    (Nat.le_trans hMip_1 (barSzN_le_add (bprW k) M_ip 0 1))
    (Nat.le_trans (mulSz_le_barSz (bprW k) _) (barSzN_le_add (bprW k) M_ip 2 4))
    hpr hnd hPKP (bprKP_succ_le_bprKs k) (bprKP_succ_width k)
    (bpr_crt_cons_ks_width k)
    hAL_lt' hMul_lt hmods
  have heq : FVecEq Γ' (intProdConst k (A :: L)) (mulVecW A (intProdConst k L)) (bprScale (bprW k) ^ 4 * U) :=
    fveceq_mono huq (crt_unique_bpr_cost (X := barSzN (bprW k) 8 (barSzN (bprW k) 6 M_ip))
      (S₁ := 3 * (bprScale (bprW k) ^ 2 * U)) (S₂ := 3 * (bprScale (bprW k) ^ 2 * U))
      hk (Nat.le_refl _) (Nat.le_refl _) (by rw [barSzN_add]; exact hbarN 14 (by decide)))
  refine ⟨heq, fun j hj => ?_⟩
  have htr := fderives_iff_trans (M := barSzN (bprW k) 1 M_ip) hΓ'
    (maxSz_mono hAL_sz (barSzN_le_add (bprW k) M_ip 0 1) j) (hMul_b1 j)
    (Nat.le_trans (show BForm.bot.bSize ≤ 1 by decide) (Nat.le_trans hMip_1 (barSzN_le_add (bprW k) M_ip 0 1)))
    (heq j) (hzMul j hj)
  refine htr.mono ?_
  have h5 : ((bprW k) + 16) ^ 5 * U ≤ bprScale (bprW k) ^ 4 * U :=
    Nat.mul_le_mul_right U (Nat.le_trans (bar_pow_le_bprScale (by decide))
      (by simpa [Nat.pow_one] using bprScale_pow_le (W := bprW k) (show 1 ≤ 4 by decide)))
  have hrc : ruleCost (barSzN (bprW k) 1 M_ip) ≤ bprScale (bprW k) ^ 4 * U :=
    Nat.le_trans (ruleCost_mono (barSzN_le_add (bprW k) M_ip 1 1))
      (Nat.le_trans hrc_b2 (Nat.le_mul_of_pos_left U (one_le_bprScale_pow (bprW k) 4)))
  have h3x : ∀ x : Nat, x + x + x = 3 * x := fun _ => by omega
  have hle := Nat.add_le_add (Nat.add_le_add (Nat.le_refl (bprScale (bprW k) ^ 4 * U)) h5) hrc
  rw [h3x] at hle
  refine Nat.le_trans hle ?_
  have h3_sc : 3 ≤ bprScale (bprW k) :=
    Nat.le_trans (Nat.le_mul_of_pos_left 3 (Nat.succ_pos (bprW k))) (mul_W_succ_le_bprScale (by decide))
  rw [show (5 : Nat) = 1 + 4 from rfl, Nat.pow_add, Nat.pow_one, Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ h3_sc

/-- Linearly chained bit-width bound for `intProdConst k L` (`L.length ≤ 2 * k`):
`ZeroAbove Γ (intProdConst k L) (k * L.length + 1)` in strictly polynomial Frege proof size. -/
theorem frege_intProdConst_bound {k M S₀ : Nat} {Γ : BForm} (L : List (BVec (bprW k)))
    (hk : 1 ≤ k) (hΓ : Γ.bSize ≤ M) (hL : ∀ A ∈ L, A.maxSz M) (hM : 1 ≤ M) (hlen : L.length ≤ 2 * k)
    (hzL : ∀ A ∈ L, ZeroAbove Γ A k S₀) :
      ZeroAbove Γ (intProdConst k L) (k * L.length + 1) (bprScale (bprW k) ^ 8 * intProdUnit k M S₀) := by
  let U := intProdUnit k M S₀
  let M_ip := intProdSz k M
  have hM_ip : M ≤ M_ip := le_intProdSz k M hM
  have hMip_1 : 1 ≤ M_ip := Nat.le_trans hM hM_ip
  let M_inv := addSz (bprW k) M_ip
  let M_g := addSz (bprW k) M_inv
  have hM_inv : M ≤ M_inv := Nat.le_trans hM_ip (le_addSz (bprW k) M_ip).1
  have hMinv_g : M_inv ≤ M_g := (le_addSz (bprW k) M_inv).1
  have hMg_b1 : M_g ≤ barSzN (bprW k) 1 M_ip := addSz2_le_barSz (bprW k) M_ip
  have hbar14 : barStep (bprW k) (barSzN (bprW k) 14 M_ip) ≤ U := Nat.le_add_left _ _
  have hbarN : ∀ n ≤ 14, barStep (bprW k) (barSzN (bprW k) n M_ip) ≤ U := fun n hn =>
    Nat.le_trans (barStep_mono (by
      have h := barSzN_le_add (bprW k) M_ip n (14 - n); rw [show n + (14 - n) = 14 by omega] at h; exact h)) hbar14
  have hrc_b1 : ruleCost (barSzN (bprW k) 1 M_ip) ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1))
        (hbarN 1 (by decide))
  have hrc_inv : ruleCost M_inv ≤ U := Nat.le_trans (ruleCost_mono (Nat.le_trans hMinv_g hMg_b1)) hrc_b1
  let inv : Nat → BForm := fun t => zeroAboveForm (intProdConst k (L.drop (L.length - t))) (k * t + 1)
  have hdrop_sz : ∀ t, (intProdConst k (L.drop (L.length - t))).maxSz M_ip := fun t =>
    maxSz_intProdConst (fun A hA => hL A (List.mem_of_mem_drop hA)) hM
      (by rw [List.length_drop]; omega)
  have hinv_sz : ∀ t ≤ L.length, (inv t).bSize ≤ M_inv := fun t _ => bSize_zeroAboveForm (hdrop_sz t) _
  have hbase : FDerives Γ (inv 0) (bprScale (bprW k) ^ 5 * U) := by
    dsimp only [inv]
    rw [Nat.sub_zero, List.drop_length, Nat.mul_zero, Nat.zero_add]
    have hnil := frege_intProdConst_nil (M := M) (S₀ := S₀) hk hΓ hM
    have hz1 : ZeroAbove Γ (oneVec (bprW k)) 1 U :=
      zeroAbove_mono (zeroAbove_constVec hΓ 1 1 (by decide)) (Nat.le_refl 1)
        (Nat.le_trans (ruleCost_mono (Nat.le_trans hM_inv (Nat.le_trans hMinv_g hMg_b1))) hrc_b1)
    have hz0 : ZeroAbove Γ (intProdConst k []) 1 (3 * (bprScale (bprW k) ^ 4 * U)) := fun j hj => by
      refine (fderives_iff_trans (Nat.le_trans hΓ hM_ip)
        (maxSz_intProdConst (fun _ h => False.elim (List.not_mem_nil h)) hM (Nat.zero_le _) j)
        (maxSz_mono (maxSz_constVec (bprW k) 1) hMip_1 j)
        (Nat.le_trans (show BForm.bot.bSize ≤ 1 by decide) hMip_1) (hnil j) (hz1 j hj)).mono ?_
      have hU4 : U ≤ bprScale (bprW k) ^ 4 * U := Nat.le_mul_of_pos_left U (one_le_bprScale_pow (bprW k) 4)
      have hrc4 : ruleCost M_ip ≤ bprScale (bprW k) ^ 4 * U :=
        Nat.le_trans (ruleCost_mono (Nat.le_trans (le_addSz (bprW k) M_ip).1 (Nat.le_trans hMinv_g hMg_b1)))
          (Nat.le_trans hrc_b1 hU4)
      have h3 : ∀ x : Nat, x + x + x = 3 * x := fun _ => by omega
      exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) hU4) hrc4) (Nat.le_of_eq (h3 _))
    refine (zeroAbove_pack (Nat.le_trans hΓ hM_ip)
      (maxSz_intProdConst (fun _ h => False.elim (List.not_mem_nil h)) hM (Nat.zero_le _)) hz0).mono ?_
    have hrc4 : ruleCost M_inv ≤ bprScale (bprW k) ^ 4 * U :=
      Nat.le_trans hrc_inv (Nat.le_mul_of_pos_left U (one_le_bprScale_pow (bprW k) 4))
    have hin : 3 * (bprScale (bprW k) ^ 4 * U) + ruleCost M_inv ≤ 4 * (bprScale (bprW k) ^ 4 * U) := by
      have h4 : ∀ x : Nat, 3 * x + x = 4 * x := fun _ => by omega
      exact Nat.le_trans (Nat.add_le_add_left hrc4 _) (Nat.le_of_eq (h4 _))
    have hsc : ((bprW k) + 1) * 4 ≤ bprScale (bprW k) := mul_W_succ_le_bprScale (by decide)
    calc ((bprW k) + 1) * (3 * (bprScale (bprW k) ^ 4 * U) + ruleCost M_inv)
        ≤ ((bprW k) + 1) * (4 * (bprScale (bprW k) ^ 4 * U)) := Nat.mul_le_mul_left _ hin
      _ = (((bprW k) + 1) * 4) * (bprScale (bprW k) ^ 4 * U) := (Nat.mul_assoc ..).symm
      _ ≤ bprScale (bprW k) * (bprScale (bprW k) ^ 4 * U) := Nat.mul_le_mul_right _ hsc
      _ = bprScale (bprW k) ^ 5 * U := by rw [← Nat.mul_assoc, Nat.mul_comm (bprScale (bprW k)), ← Nat.pow_succ]
  have hstep : ∀ t < L.length, FDerives (Γ.and (inv t)) (inv (t + 1)) (bprScale (bprW k) ^ 7 * U) := by
    intro t ht
    let Γ' := Γ.and (inv t)
    let idx := L.length - (t + 1)
    have hidx : idx < L.length := by dsimp only [idx]; omega
    let A := L[idx]'hidx
    let tail := L.drop (L.length - t)
    have hdrop_eq : L.drop idx = A :: tail := by
      have h1 := List.drop_eq_getElem_cons hidx
      have h2 : idx + 1 = L.length - t := by dsimp only [idx]; omega
      rw [h2] at h1; exact h1
    have hΓ'_g : Γ'.bSize ≤ M_g := bSize_and_le_addSz (Nat.le_trans hΓ hM_inv) (hinv_sz t (Nat.le_of_lt ht))
    have hΓ'_b1 : Γ'.bSize ≤ barSzN (bprW k) 1 M_ip := Nat.le_trans hΓ'_g hMg_b1
    have hΓ'_Γ : FDerives Γ' Γ (bprScale (bprW k) * U) :=
      (andEL_cost_le hΓ'_b1).mono (Nat.le_trans hrc_b1 (Nat.le_mul_of_pos_left U (bprScale_pos (bprW k))))
    have hΓ'_inv : FDerives Γ' (inv t) U := (andER_cost_le hΓ'_b1).mono hrc_b1
    have hz_tail : ZeroAbove Γ' (intProdConst k tail) (k * t + 1) (bprScale (bprW k) * U) := by
      refine zeroAbove_mono (zeroAbove_unpack (M := M_g) hΓ'_g
        (maxSz_mono (hdrop_sz t) (Nat.le_trans (le_addSz (bprW k) M_ip).1 hMinv_g)) hΓ'_inv) (Nat.le_refl _) ?_
      have hrc_ag : ruleCost (addSz (bprW k) M_g) ≤ U :=
        Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (addSz_mono hMg_b1)
          (Nat.le_trans (le_addSz (bprW k) _).1 (Nat.le_trans (addSz2_le_barSz (bprW k) _)
              (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1)))))
          (hbarN 2 (by decide))
      have h1 : U + ((bprW k) + 1) * ruleCost (addSz (bprW k) M_g) ≤ ((bprW k) + 16) * U := by
        have hre : ((bprW k) + 16) * U = 15 * U + ((bprW k) + 1) * U := by
          rw [show (bprW k) + 16 = 15 + ((bprW k) + 1) by omega, Nat.add_mul 15 ((bprW k) + 1)]
        have hm := Nat.mul_le_mul_left ((bprW k) + 1) hrc_ag
        have hg : ∀ a : Nat, a ≤ ((bprW k) + 1) * U → U + a ≤ 15 * U + ((bprW k) + 1) * U := fun _ _ => by omega
        rw [hre]; exact hg _ hm
      exact Nat.le_trans h1 (Nat.mul_le_mul_right U
        (by simpa [Nat.pow_one] using bar_pow_le_bprScale (W := bprW k) (show 1 ≤ 200 by decide)))
    have hK_B : k + (k * t + 1) ≤ bprB k := cons_len_le_bprB (Nat.le_trans ht hlen)
    have htail_len : tail.length + 1 ≤ 2 * k := by dsimp only [tail]; rw [List.length_drop]; omega
    have hcons := intProdConst_cons_core (U := bprScale (bprW k) * U) A tail hk hΓ hΓ'_b1 hΓ'_Γ
      (hL A (List.getElem_mem hidx)) (fun X hX => hL X (List.mem_of_mem_drop hX)) hM
      htail_len hK_B (hzL A (List.getElem_mem hidx)) hz_tail
      (Nat.le_mul_of_pos_left U (bprScale_pos (bprW k))) (Nat.le_refl _)
    have hz_next : ZeroAbove Γ' (intProdConst k (L.drop idx)) (k * (t + 1) + 1) (bprScale (bprW k) ^ 6 * U) := by
      have hkeq : k + (k * t + 1) = k * (t + 1) + 1 := by rw [Nat.mul_add, Nat.mul_one]; omega
      have hz5 := hcons.2
      rw [← hdrop_eq, hkeq] at hz5
      exact zeroAbove_mono hz5 (Nat.le_refl _)
        (by rw [← Nat.mul_assoc, ← Nat.pow_succ]; exact Nat.le_refl _)
    have hpk := zeroAbove_pack (M := barSzN (bprW k) 1 M_ip) hΓ'_b1
      (maxSz_mono (hdrop_sz (t + 1)) (barSzN_le_add (bprW k) M_ip 0 1)) hz_next
    dsimp only [inv, idx] at hpk ⊢
    refine hpk.mono ?_
    have hrc6 : ruleCost (addSz (bprW k) (barSzN (bprW k) 1 M_ip)) ≤ bprScale (bprW k) ^ 6 * U :=
      Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_addSz (bprW k) _).1
        (Nat.le_trans (addSz2_le_barSz (bprW k) _) (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1))))
        (Nat.le_trans (hbarN 2 (by decide)) (Nat.le_mul_of_pos_left U (one_le_bprScale_pow (bprW k) 6)))
    have hin : bprScale (bprW k) ^ 6 * U + ruleCost (addSz (bprW k) (barSzN (bprW k) 1 M_ip)) ≤ 2 * (bprScale (bprW k)
        ^ 6 * U) := by
      rw [Nat.two_mul (bprScale (bprW k) ^ 6 * U)]; exact Nat.add_le_add_left hrc6 _
    have hsc : ((bprW k) + 1) * 2 ≤ bprScale (bprW k) := mul_W_succ_le_bprScale (by decide)
    calc ((bprW k) + 1) * (bprScale (bprW k) ^ 6 * U + _)
        ≤ ((bprW k) + 1) * (2 * (bprScale (bprW k) ^ 6 * U)) := Nat.mul_le_mul_left _ hin
      _ = (((bprW k) + 1) * 2) * (bprScale (bprW k) ^ 6 * U) := (Nat.mul_assoc ..).symm
      _ ≤ bprScale (bprW k) * (bprScale (bprW k) ^ 6 * U) := Nat.mul_le_mul_right _ hsc
      _ = bprScale (bprW k) ^ 7 * U := by rw [← Nat.mul_assoc, Nat.mul_comm (bprScale (bprW k)), ← Nat.pow_succ]
  have hchain := fderives_chain_add_lt inv hΓ hinv_sz hbase hstep L.length (Nat.le_refl _)
  dsimp only [inv] at hchain
  rw [Nat.sub_self, List.drop_zero] at hchain
  have hun := zeroAbove_unpack (M := M_ip) (Nat.le_trans hΓ hM_ip)
    (maxSz_intProdConst hL hM hlen) hchain
  refine zeroAbove_mono hun (Nat.le_refl _) ?_
  have hU7 : U ≤ bprScale (bprW k) ^ 7 * U := Nat.le_mul_of_pos_left U (one_le_bprScale_pow (bprW k) 7)
  have h57 : bprScale (bprW k) ^ 5 * U ≤ bprScale (bprW k) ^ 7 * U :=
    Nat.mul_le_mul_right U (bprScale_pow_le (by decide))
  have hlin : 3610 * (M + 2 * M_inv) + 7120 ≤ bprScale (bprW k) ^ 7 * U :=
    Nat.le_trans (Nat.le_trans (by
      have hm1 : M ≤ barSzN (bprW k) 1 M_ip := Nat.le_trans hM_ip (barSzN_le_add (bprW k) M_ip 0 1)
      have hm2 : M_inv ≤ barSzN (bprW k) 1 M_ip := Nat.le_trans hMinv_g hMg_b1
      dsimp only [ruleCost]; omega : 3610 * (M + 2 * M_inv) + 7120 ≤ ruleCost (barSzN (bprW k) 1 M_ip)) hrc_b1) hU7
  have hstep2 : bprScale (bprW k) ^ 7 * U + 3610 * (M + 2 * M_inv) + 7120 ≤ 2 * (bprScale (bprW k) ^ 7 * U) := by
    have hg2 : ∀ x y z : Nat, y + z ≤ x → x + y + z ≤ 2 * x := fun _ _ _ _ => by omega
    exact hg2 _ _ _ hlin
  have hL_W : L.length ≤ (bprW k) := Nat.le_trans hlen (two_mul_k_le_bprW k)
  have hrcW : ((bprW k) + 1) * ruleCost M_inv ≤ ((bprW k) + 1) * (bprScale (bprW k) ^ 7 * U) :=
    Nat.mul_le_mul_left _ (Nat.le_trans hrc_inv hU7)
  have hsc : 3 * (bprW k) + 4 ≤ bprScale (bprW k) := three_W_add_four_le_bprScale (bprW k)
  have hsum : bprScale (bprW k) ^ 5 * U + L.length * (bprScale (bprW k) ^ 7 * U + 3610 * (M + 2 * M_inv) + 7120) +
      ((bprW k) + 1) * ruleCost M_inv ≤ (3 * (bprW k) + 4) * (bprScale (bprW k) ^ 7 * U) := by
    have hm1 : L.length * (bprScale (bprW k) ^ 7 * U + 3610 * (M + 2 * M_inv) + 7120) ≤
        2 * (bprW k) * (bprScale (bprW k) ^ 7 * U) := by
      calc L.length * _ ≤ (bprW k) * (2 * (bprScale (bprW k) ^ 7 * U)) := Nat.mul_le_mul hL_W hstep2
        _ = (2 * (bprW k)) * (bprScale (bprW k) ^ 7 * U) := by rw [← Nat.mul_assoc, Nat.mul_comm (bprW k) 2]
    have hg : ∀ (n a b c x : Nat), a ≤ x → b ≤ (2 * n) * x → c ≤ (n + 1) * x →
        a + b + c ≤ (3 * n + 4) * x := fun n _ _ _ x ha hb hc => by
      have hre : (3 * n + 4) * x = x + (2 * n) * x + (n + 1) * x + 2 * x := by
        rw [show 3 * n + 4 = 1 + 2 * n + (n + 1) + 2 by omega]
        simp only [Nat.add_mul, Nat.one_mul]
      rw [hre]
      exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add ha hb) hc) (Nat.le_add_right _ _)
    exact hg (bprW k) _ _ _ _ h57 hm1 hrcW
  calc _ ≤ (3 * (bprW k) + 4) * (bprScale (bprW k) ^ 7 * U) := hsum
    _ ≤ bprScale (bprW k) * (bprScale (bprW k) ^ 7 * U) := Nat.mul_le_mul_right _ hsc
    _ = bprScale (bprW k) ^ 8 * U := by rw [← Nat.mul_assoc, Nat.mul_comm (bprScale (bprW k)), ← Nat.pow_succ]

/-- Cons recurrence for `intProdConst` (`(A :: L).length ≤ 2 * k`, `ZeroAbove ... k`):
`FVecEq Γ (intProdConst k (A :: L)) (mulVecW A (intProdConst k L))` in polynomial Frege proof size. -/
theorem frege_intProdConst_cons {k M S₀ : Nat} {Γ : BForm}
    (A : BVec (bprW k)) (L : List (BVec (bprW k)))
    (hk : 1 ≤ k) (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hL : ∀ X ∈ L, X.maxSz M) (hM : 1 ≤ M)
    (hlen : L.length + 1 ≤ 2 * k) (hzA : ZeroAbove Γ A k S₀) (hzL : ∀ X ∈ L, ZeroAbove Γ X k S₀) :
      FVecEq Γ (intProdConst k (A :: L)) (mulVecW A (intProdConst k L))
      (bprScale (bprW k) ^ 12 * intProdUnit k M S₀) := by
  let U := intProdUnit k M S₀
  let M_ip := intProdSz k M
  have hM_ip : M ≤ M_ip := le_intProdSz k M hM
  have hbar14 : barStep (bprW k) (barSzN (bprW k) 14 M_ip) ≤ U := Nat.le_add_left _ _
  have hrc : ruleCost M ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans hM_ip
      (Nat.le_trans (barSzN_le_add (bprW k) M_ip 0 14) (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k)
          _).1)))) hbar14
  have hz_bound := frege_intProdConst_bound L hk hΓ hL hM (by omega) hzL
  have hK_B : k + (k * L.length + 1) ≤ bprB k := cons_len_le_bprB hlen
  have hpb : FDerives Γ Γ (bprScale (bprW k) ^ 8 * U) :=
    (fderives_id Γ).mono (Nat.le_trans (by dsimp only [ruleCost] at hrc ⊢; omega)
      (Nat.le_trans hrc (Nat.le_mul_of_pos_left U (one_le_bprScale_pow (bprW k) 8))))
  have hcore := intProdConst_cons_core (U := bprScale (bprW k) ^ 8 * U) A L hk hΓ
    (Nat.le_trans hΓ (Nat.le_trans hM_ip (barSzN_le_add (bprW k) M_ip 0 1))) hpb hA hL hM hlen hK_B hzA hz_bound
    (Nat.le_mul_of_pos_left U (one_le_bprScale_pow (bprW k) 8)) (Nat.le_refl _)
  refine fveceq_mono hcore.1 ?_
  rw [← Nat.mul_assoc, ← Nat.pow_add]; exact Nat.le_refl _

/-! ### Section 2D: Modular Iterated Products (`modProdConst`) and Binary Modular Exponentiation (`modExpConst`) -/

/-- Uniform-unit wrapper around `fmodeq_unique_lt`: if `A, B < m < 2 ^ K` (`2 * K + 4 ≤ W`) and
`A ≡ B (mod m)`, then `FVecEq Γ A B (bprScale W * U)`. -/
theorem fmodeq_unique_lt_u {W M K S₁ S₂ U m : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hM : 1 ≤ M)
    (hmK : m < 2 ^ K) (hKW : 2 * K + 4 ≤ W)
    (hAlt : FDerives Γ (ltVec A (constVec W m)) S₁)
    (hBlt : FDerives Γ (ltVec B (constVec W m)) S₁)
    (hmod : FModEq Γ m K M A B S₂)
    (hS1 : S₁ ≤ U) (hS2 : S₂ ≤ U) (hBar : barStep W (barSzN W 1 M) ≤ U) :
    FVecEq Γ A B (bprScale W * U) := by
  have huq := fmodeq_unique_lt hΓ hA hB hM hmK hKW hAlt hBlt hmod
  refine fveceq_mono huq ?_
  have hBar0 : barStep W M ≤ U := Nat.le_trans (barStep_mono (W := W) (le_barSz W M).1) hBar
  have hrcM : ruleCost M ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W M).1 (le_addSz W _).1)) hBar0
  have hvs1 : vecStep W (mulSz W M) ≤ U :=
    Nat.le_trans (vecStep_le_barStep (Nat.le_trans (mulSz_le_barSz W M) (le_addSz W _).1)) hBar0
  have hrc1 : ruleCost (addSz W (mulSz W M)) ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (addSz_mulSz_le_barSz W M)
      (Nat.le_trans (le_barSz W _).1 (le_addSz W _).1))) hBar
  have hBar' : barStep W (barSz W M) ≤ U := hBar
  have hring : ringStep W (mulSz W (addSz W (addSz W (addSz W M)))) ≤ U := by
    have hB0 : mulSz W (addSz W (addSz W (addSz W M))) ≤ barSz W (barSz W M) :=
      Nat.le_trans (mulSz_mono (W := W) (addSz_mono (W := W) (addSz2_le_barSz W M)))
        (Nat.le_trans (mulSz_mono (W := W) (le_addSz W (addSz W (barSz W M))).1)
          (mulSz_addSz2_le_barSz W (barSz W M)))
    exact Nat.le_trans (ringStep_le_barStep hB0) hBar'
  have h9U : (S₂ + ruleCost M) + S₁ +
      (S₂ + 2 * vecStep W (mulSz W M) + 2 * ruleCost (addSz W (mulSz W M))) +
      ringStep W (mulSz W (addSz W (addSz W (addSz W M)))) ≤ 9 * U := by
    have hg : ∀ s1 s2 a b c d u : Nat, s1 ≤ u → s2 ≤ u → a ≤ u → b ≤ u → c ≤ u → d ≤ u →
        (s2 + a) + s1 + (s2 + 2 * b + 2 * c) + d ≤ 9 * u := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by omega
    exact hg S₁ S₂ _ _ _ _ U hS1 hS2 hrcM hvs1 hrc1 hring
  have h900 : ∀ q u : Nat, 16 * q ^ 15 ≤ q ^ 16 → 16 * q ^ 16 ≤ q ^ 17 → 16 * q ^ 17 ≤ q ^ 18 →
      q ^ 6 * (100 * q ^ 9 * (9 * u)) ≤ q ^ 18 * u := fun q u h15 h16 h17 => by
    have hpow : q ^ 6 * (100 * q ^ 9 * (9 * u)) = 100 * (9 * q ^ 15) * u := by
      have h69 : q ^ 6 * q ^ 9 = q ^ 15 := (Nat.pow_add q 6 9).symm
      have hr : ∀ a b : Nat, a * (100 * b * (9 * u)) = 100 * (9 * (a * b)) * u :=
        fun _ _ => by ac_rfl
      rw [hr, h69]
    have hle : 100 * (9 * q ^ 15) ≤ q ^ 18 := by
      have ha : 100 * (9 * q ^ 15) ≤ 16 * (16 * (16 * q ^ 15)) := by omega
      have hb : 16 * (16 * (16 * q ^ 15)) ≤ 16 * (16 * q ^ 16) :=
        Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left 16 h15)
      have hc : 16 * (16 * q ^ 16) ≤ 16 * q ^ 17 := Nat.mul_le_mul_left 16 h16
      exact Nat.le_trans ha (Nat.le_trans hb (Nat.le_trans hc h17))
    rw [hpow]; exact Nat.mul_le_mul_right u hle
  have hstep1 := Nat.mul_le_mul_left ((W + 16) ^ 6) (Nat.mul_le_mul_left (100 * (W + 16) ^ 9) h9U)
  have hstep2 := h900 (W + 16) U (bar_16_mul_pow W 15) (bar_16_mul_pow W 16) (bar_16_mul_pow W 17)
  exact Nat.le_trans hstep1 (Nat.le_trans hstep2 (Nat.mul_le_mul_right U (bar_pow_le_bprScale (by decide))))

/-- Uniform-unit wrapper around `fveceq_pack`. -/
theorem fveceq_pack_u {W M S U : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M)
    (hS : S ≤ U) (hrc : ruleCost (addSz W M) ≤ U) (h : FVecEq Γ A B S) :
    FDerives Γ (vecEqForm A B) (bprScale W * U) := by
  refine (fveceq_pack hΓ hA hB h).mono ?_
  have hov : 50 * (M + W * (4 * M + 6) + (4 * M + 5) + 2) ≤ ruleCost (addSz W M) := by
    have h1 : W * (4 * M + 6) ≤ W * (16 * (M + 2)) := Nat.mul_le_mul_left W (by omega)
    have h2 : (W + 2) * (16 * (M + 2)) = W * (16 * (M + 2)) + 32 * (M + 2) := by
      rw [Nat.add_mul W 2, Nat.mul_assoc 2 16]
    have h3 : 16 * (W + 2) * (M + 2) = (W + 2) * (16 * (M + 2)) := by
      rw [Nat.mul_comm 16 (W + 2), Nat.mul_assoc]
    dsimp only [ruleCost, addSz]; omega
  have hin : S + 50 * (M + W * (4 * M + 6) + (4 * M + 5) + 2) ≤ 2 * U := by
    have hg : ∀ a b u : Nat, a ≤ u → b ≤ u → a + b ≤ 2 * u := fun _ _ _ _ _ => by omega
    exact hg _ _ U hS (Nat.le_trans hov hrc)
  have hsc : (W + 1) * 2 ≤ bprScale W := mul_W_succ_le_bprScale (by decide)
  calc (W + 1) * _ ≤ (W + 1) * (2 * U) := Nat.mul_le_mul_left _ hin
    _ = ((W + 1) * 2) * U := (Nat.mul_assoc ..).symm
    _ ≤ bprScale W * U := Nat.mul_le_mul_right U hsc

/-- Uniform-unit wrapper around `fveceq_unpack`. -/
theorem fveceq_unpack_u {W M S U : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M)
    (hBar : barStep W M ≤ U) (h : FDerives Γ (vecEqForm A B) S) :
    FVecEq Γ A B (S + U) := by
  have hrc : ruleCost (mulSz W (addSz W M)) ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans
      (Nat.le_trans (mulSz_mono (le_addSz W (addSz W M)).1) (mulSz_addSz2_le_barSz W M))
      (le_addSz W _).1)) hBar
  have h1 : W * (4 * M + 6) + (4 * M + 5) + 2 ≤ addSz W M := by
    have ha : W * (4 * M + 6) ≤ W * (16 * (M + 2)) := Nat.mul_le_mul_left W (by omega)
    have hb : 16 * (W + 2) * (M + 2) = W * (16 * (M + 2)) + 32 * (M + 2) := by
      rw [Nat.mul_comm 16 (W + 2), Nat.mul_assoc, Nat.add_mul W 2, Nat.mul_assoc 2 16]
    dsimp only [addSz]; omega
  have h2 : (W + 1) * (W * (4 * M + 6) + (4 * M + 5) + 2) ≤ (W + 1) * addSz W M :=
    Nat.mul_le_mul_left _ h1
  have h3 : (W + 1) * addSz W M ≤ mulSz W (addSz W M) := by
    let X := addSz W M
    have ha : (W + 1) * X ≤ addSz W X := by
      have hm : (W + 1) * X ≤ (W + 2) * (16 * (X + 2)) := Nat.mul_le_mul (by omega) (by omega)
      dsimp only [addSz]; rw [Nat.mul_comm 16 (W + 2), Nat.mul_assoc]; exact hm
    exact Nat.le_trans ha (addSz_le_mulSz W X)
  have h4 : M ≤ addSz W M := (le_addSz W M).1
  have h5 : addSz W M ≤ mulSz W (addSz W M) := (le_mulSz W (addSz W M)).1
  have h23 : 50 * (W + 1) * (W * (4 * M + 6) + (4 * M + 5) + 2) ≤ 50 * mulSz W (addSz W M) := by
    rw [Nat.mul_assoc 50]
    exact Nat.mul_le_mul_left 50 (Nat.le_trans h2 h3)
  have hg : ∀ s a b m x y u : Nat, a ≤ 50 * y → x ≤ y → m ≤ x → b = 4 * m + 5 →
      2 * 10 ^ 10 * (y + 1) ≤ u →
      s + a + 10 * m + 8 * x + 8 * b + 20 ≤ s + u :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ => by omega
  have hrc' : 2 * 10 ^ 10 * (mulSz W (addSz W M) + 1) ≤ U := hrc
  exact fveceq_mono (fveceq_unpack hΓ hA hB h)
    (hg S _ (4 * M + 5) M (addSz W M) (mulSz W (addSz W M)) U h23 h5 h4 rfl hrc')

/-- Choice-free `NC¹` modular iterated product `(∏_{A ∈ L} A) mod m` (`L.length ≤ 2 * k`, `m ≤ 2 ^ k`). -/
def modProdConst (k m : Nat) (L : List (BVec (bprW k))) : BVec (bprW k) :=
  remConst (bprW k) (bprB k) m (intProdConst k L)

/-- Formula size bound on `modProdConst k m L`. -/
def modProdSz (k M : Nat) : Nat :=
  addSz (bprW k) (mulSz (bprW k) (mulSz (bprW k) (intProdSz k M)))

/-- Uniform proof-cost unit for `modProdConst k m L`. -/
def modProdUnit (k M S₀ : Nat) : Nat :=
  bprScale (bprW k) ^ 8 * intProdUnit k M S₀ + barStep (bprW k) (barSzN (bprW k) 12 (intProdSz k M))

/-- `M ≤ modProdSz k M`. -/
theorem le_modProdSz (k M : Nat) (hM : 1 ≤ M) : M ≤ modProdSz k M :=
  Nat.le_trans (le_intProdSz k M hM)
    (Nat.le_trans (le_mulSz _ _).1 (Nat.le_trans (le_mulSz _ _).1 (le_addSz _ _).1))

/-- `modProdSz k M ≤ barSzN (bprW k) 1 (intProdSz k M)`. -/
theorem modProdSz_le_bar1 (k M : Nat) : modProdSz k M ≤ barSzN (bprW k) 1 (intProdSz k M) :=
  addSz_mulSz2_le_barSz (bprW k) (intProdSz k M)

/-- Formula size bound for `modProdConst k m L`. -/
theorem maxSz_modProdConst {k M m : Nat} {L : List (BVec (bprW k))}
    (hL : ∀ A ∈ L, A.maxSz M) (hM : 1 ≤ M) (hlen : L.length ≤ 2 * k) :
    (modProdConst k m L).maxSz (modProdSz k M) :=
  maxSz_remConst (maxSz_intProdConst hL hM hlen) (Nat.le_trans hM (le_intProdSz k M hM)) (bprB k) m

attribute [irreducible] modProdSz

/-- Dominates `divConstUnit` at size `barSzN (bprW k) n (intProdSz k M)` (`n ≤ 10`) by `2 * modProdUnit`. -/
theorem divConstUnit_le_modProdUnit {k M S₀ M' S' n : Nat}
    (hn : n ≤ 10) (hM' : M' ≤ barSzN (bprW k) n (intProdSz k M))
    (hS' : S' ≤ bprScale (bprW k) ^ 8 * intProdUnit k M S₀) :
    divConstUnit (bprW k) M' S' ≤ 2 * modProdUnit k M S₀ := by
  dsimp only [divConstUnit]
  have h1 : S' ≤ modProdUnit k M S₀ := Nat.le_trans hS' (Nat.le_add_right _ _)
  have h2 : barSz (bprW k) (mulSz (bprW k) (mulSz (bprW k) M')) ≤
      barSzN (bprW k) 12 (intProdSz k M) := by
    have ha : barSz (bprW k) (mulSz (bprW k) (mulSz (bprW k) M')) ≤ barSzN (bprW k) 2 M' :=
      barSz_mono (mulSz2_le_barSz (bprW k) M')
    have hb : barSzN (bprW k) 2 M' ≤ barSzN (bprW k) 2 (barSzN (bprW k) n (intProdSz k M)) :=
      barSzN_mono 2 hM'
    rw [barSzN_add] at hb
    have hc : barSzN (bprW k) (2 + n) (intProdSz k M) ≤ barSzN (bprW k) 12 (intProdSz k M) := by
      have hd := barSzN_le_add (bprW k) (intProdSz k M) (2 + n) (10 - n)
      rw [show (2 + n) + (10 - n) = 12 by omega] at hd; exact hd
    exact Nat.le_trans ha (Nat.le_trans hb hc)
  have h3 : barStep (bprW k) (barSz (bprW k) (mulSz (bprW k) (mulSz (bprW k) M'))) ≤ modProdUnit k M S₀ :=
    Nat.le_trans (barStep_mono h2) (Nat.le_add_left _ _)
  have hg : ∀ a b u : Nat, a ≤ u → b ≤ u → a + b ≤ 2 * u := fun _ _ _ _ _ => by omega
  exact hg _ _ _ h1 h3

/-- Specification of `modProdConst k m L`: `< m`, `ZeroAbove ... k`, and congruent to `intProdConst k L` mod `m`. -/
def frege_modProdConst_spec {k M S₀ m : Nat} {Γ : BForm} (L : List (BVec (bprW k)))
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k)
    (hΓ : Γ.bSize ≤ M) (hL : ∀ A ∈ L, A.maxSz M) (hM : 1 ≤ M) (hlen : L.length ≤ 2 * k)
    (hzL : ∀ A ∈ L, ZeroAbove Γ A k S₀) :
    let U := modProdUnit k M S₀
    PProd (PProd (FDerives Γ (ltVec (modProdConst k m L) (constVec (bprW k) m)) (bprScale (bprW k) * U))
                 (ZeroAbove Γ (modProdConst k m L) k (bprScale (bprW k) * U)))
          (FModEq Γ m (bprB k + 1) (barSzN (bprW k) 1 (intProdSz k M))
            (modProdConst k m L) (intProdConst k L) (bprScale (bprW k) * U)) := by
  intro U
  let M_ip := intProdSz k M
  have hM_ip : M ≤ M_ip := le_intProdSz k M hM
  have hMip_1 : 1 ≤ M_ip := Nat.le_trans hM hM_ip
  have hbar12 : barStep (bprW k) (barSzN (bprW k) 12 M_ip) ≤ U := Nat.le_add_left _ _
  have hbarN : ∀ n ≤ 12, barStep (bprW k) (barSzN (bprW k) n M_ip) ≤ U := fun n hn =>
    Nat.le_trans (barStep_mono (by
      have h := barSzN_le_add (bprW k) M_ip n (12 - n); rw [show n + (12 - n) = 12 by omega] at h; exact h)) hbar12
  have hz_ip : ZeroAbove Γ (intProdConst k L) (bprB k) (bprScale (bprW k) ^ 8 * intProdUnit k M S₀) :=
    zeroAbove_mono (frege_intProdConst_bound L hk hΓ hL hM hlen hzL) (mul_len_succ_le_bprB hlen) (Nat.le_refl _)
  have hm1 : 1 ≤ m := Nat.le_of_lt hm2
  have hmB : m < 2 ^ bprB k := le_two_pow_lt_bprB hmk
  have hdc_U : divConstUnit (bprW k) M_ip (bprScale (bprW k) ^ 8 * intProdUnit k M S₀) ≤ 2 * U :=
    divConstUnit_le_modProdUnit (n := 0) (by decide) (Nat.le_refl M_ip) (Nat.le_refl _)
  have hsp := frege_divConst_spec (Nat.le_trans hΓ hM_ip) (maxSz_intProdConst hL hM hlen)
    hMip_1 hm1 hmB (bprB_width k) hz_ip
  have hlt_raw : FDerives Γ (ltVec (modProdConst k m L) (constVec (bprW k) m))
      (2 * ((bprW k) + 16) ^ 36 * U) :=
    hsp.2.2.1.mono (by
      have hr : ∀ a u : Nat, a * (2 * u) = 2 * a * u := fun _ _ => by ac_rfl
      rw [← hr]; exact Nat.mul_le_mul_left _ hdc_U)
  have hlt : FDerives Γ (ltVec (modProdConst k m L) (constVec (bprW k) m)) (bprScale (bprW k) * U) :=
    hlt_raw.mono (Nat.le_trans (small_mul_pow_le (by decide))
      (Nat.mul_le_mul_right U (bar_pow_le_bprScale (by decide))))
  have hz_out : ZeroAbove Γ (modProdConst k m L) k (bprScale (bprW k) * U) := by
    let M_mp := modProdSz k M
    have hM_mp : M ≤ M_mp := le_modProdSz k M hM
    have hrc7 : ruleCost7 (orderBound (bprW k) M_mp) ≤ U :=
      Nat.le_trans (ruleCost7_orderBound_le_barStep
        (Nat.le_trans (modProdSz_le_bar1 k M) (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1)))
        (hbarN 1 (by decide))
    have hz0 := zeroAbove_of_lt_constVec_le (Nat.le_trans hΓ hM_mp) (maxSz_modProdConst hL hM hlen)
      (Nat.le_trans hM hM_mp) hmk (k_le_bprW k) hlt_raw
    refine zeroAbove_mono hz0 (Nat.le_refl k) ?_
    have h1 : 2 * ((bprW k) + 16) ^ 36 * U ≤ ((bprW k) + 16) ^ 37 * U := small_mul_pow_le (by decide)
    have h2 : ((bprW k) + 1) * ruleCost7 (orderBound (bprW k) M_mp) ≤ ((bprW k) + 16) ^ 37 * U :=
      Nat.le_trans (Nat.mul_le_mul (Nat.add_le_add_left (by decide : 1 ≤ 16) (bprW k)) hrc7)
        (Nat.mul_le_mul_right U (by simpa [Nat.pow_one] using bar_pow_le (W := bprW k) (show 1 ≤ 37 by decide)))
    have h3 : ((bprW k) + 16) ^ 37 * U + ((bprW k) + 16) ^ 37 * U ≤ 2 * ((bprW k) + 16) ^ 37 * U := by
      have hg : ∀ a u : Nat, a * u + a * u = 2 * a * u := fun a u => by rw [Nat.two_mul, Nat.add_mul]
      exact Nat.le_of_eq (hg _ U)
    exact Nat.le_trans (Nat.add_le_add h1 h2)
      (Nat.le_trans h3 (Nat.le_trans (small_mul_pow_le (by decide))
        (Nat.mul_le_mul_right U (bar_pow_le_bprScale (by decide)))))
  have hm_raw := fmodeq_of_remConst (Nat.le_trans hΓ hM_ip) (maxSz_intProdConst hL hM hlen)
    hMip_1 hm1 hmB (bprB_width k) hz_ip
  have hm_39 : FModEq Γ m (bprB k + 1) (barSzN (bprW k) 1 M_ip) (intProdConst k L) (modProdConst k m L)
      (((bprW k) + 16) ^ 39 * U) :=
    fmodeq_mono hm_raw (Nat.le_refl _) (mulSz_le_barSz (bprW k) M_ip) (by
      have hr : ∀ a u : Nat, a * (2 * u) = 2 * a * u := fun _ _ => by ac_rfl
      exact Nat.le_trans (by rw [← hr]; exact Nat.mul_le_mul_left _ hdc_U) (small_mul_pow_le (by decide)))
  have hsym := fmodeq_symm_u (W := bprW k) (M := barSzN (bprW k) 1 M_ip) (a := 39) (U := U)
    (Nat.le_trans hΓ (Nat.le_trans hM_ip (barSzN_le_add (bprW k) M_ip 0 1)))
    (maxSz_mono (maxSz_intProdConst hL hM hlen) (barSzN_le_add (bprW k) M_ip 0 1))
    (maxSz_mono (maxSz_modProdConst hL hM hlen) (modProdSz_le_bar1 k M))
    (Nat.le_trans hMip_1 (barSzN_le_add (bprW k) M_ip 0 1))
    (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (addSz_mulSz_le_barSz (bprW k) _)
      (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1))) (hbarN 2 (by decide)))
    hm_39
  exact ⟨⟨hlt, hz_out⟩, fmodeq_mono hsym (Nat.le_refl _) (Nat.le_refl _)
    (Nat.mul_le_mul_right U (bar_pow_le_bprScale (by decide)))⟩

/-- Empty-list identity for `modProdConst`: `FVecEq Γ (modProdConst k m []) (oneVec (bprW k))`. -/
theorem frege_modProdConst_nil {k M S₀ m : Nat} {Γ : BForm}
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k) (hΓ : Γ.bSize ≤ M) (hM : 1 ≤ M) :
    FVecEq Γ (modProdConst k m []) (oneVec (bprW k)) (bprScale (bprW k) * modProdUnit k M S₀) := by
  let U := modProdUnit k M S₀
  let M_ip := intProdSz k M
  have hM_ip : M ≤ M_ip := le_intProdSz k M hM
  have hnil := frege_intProdConst_nil (M := M) (S₀ := S₀) hk hΓ hM
  have hnil_U : FVecEq Γ (intProdConst k []) (constVec (bprW k) 1) U :=
    fveceq_mono hnil (Nat.le_trans (Nat.mul_le_mul_right _ (bprScale_pow_le (show 4 ≤ 8 by decide)))
      (Nat.le_add_right _ _))
  have hrem := frege_remConst_eq_const_of_fveceq (W := bprW k) (M := M_ip) (K := bprB k) (P := m) (a := 1)
    (Nat.le_trans hΓ hM_ip) (maxSz_intProdConst (fun _ h => False.elim (List.not_mem_nil h)) hM (Nat.zero_le _))
    (Nat.le_trans hM hM_ip) (Nat.le_of_lt hm2) (le_two_pow_lt_bprB hmk) (one_lt_two_pow_bprB k)
    (bprB_width k) hnil_U
  rw [Nat.mod_eq_of_lt hm2] at hrem
  have hdc : divConstUnit (bprW k) (mulSz (bprW k) M_ip) 0 ≤ 2 * U :=
    divConstUnit_le_modProdUnit (n := 1) (by decide) (mulSz_le_barSz (bprW k) M_ip) (Nat.zero_le _)
  have h3U : U + divConstUnit (bprW k) (mulSz (bprW k) M_ip) 0 ≤ 3 * U := by
    have hg : ∀ b u : Nat, b ≤ 2 * u → u + b ≤ 3 * u := fun _ _ _ => by omega
    exact hg _ U hdc
  refine fveceq_mono hrem ?_
  have hr : ∀ a u : Nat, a * (3 * u) = 3 * a * u := fun _ _ => by ac_rfl
  calc ((bprW k) + 16) ^ 80 * _ ≤ ((bprW k) + 16) ^ 80 * (3 * U) := Nat.mul_le_mul_left _ h3U
    _ = 3 * ((bprW k) + 16) ^ 80 * U := hr _ U
    _ ≤ ((bprW k) + 16) ^ 81 * U := small_mul_pow_le (by decide)
    _ ≤ bprScale (bprW k) * U := Nat.mul_le_mul_right U (bar_pow_le_bprScale (by decide))

/-- Cons recurrence for `modProdConst`: `modProdConst k m (A :: L) ≡ mulVecW A (modProdConst k m L) (mod m)`. -/
def frege_modProdConst_cons {k M S₀ m : Nat} {Γ : BForm}
    (A : BVec (bprW k)) (L : List (BVec (bprW k)))
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k)
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hL : ∀ X ∈ L, X.maxSz M) (hM : 1 ≤ M)
    (hlen : L.length + 1 ≤ 2 * k) (hzA : ZeroAbove Γ A k S₀) (hzL : ∀ X ∈ L, ZeroAbove Γ X k S₀) :
    FModEq Γ m (3 * bprB k + 2) (barSzN (bprW k) 3 (intProdSz k M))
      (modProdConst k m (A :: L)) (mulVecW A (modProdConst k m L))
      (bprScale (bprW k) ^ 6 * modProdUnit k M S₀) := by
  let U := modProdUnit k M S₀
  let M_ip := intProdSz k M
  have hM_ip : M ≤ M_ip := le_intProdSz k M hM
  have hMip_1 : 1 ≤ M_ip := Nat.le_trans hM hM_ip
  have hbar12 : barStep (bprW k) (barSzN (bprW k) 12 M_ip) ≤ U := Nat.le_add_left _ _
  have hbarN : ∀ n ≤ 12, barStep (bprW k) (barSzN (bprW k) n M_ip) ≤ U := fun n hn =>
    Nat.le_trans (barStep_mono (by
      have h := barSzN_le_add (bprW k) M_ip n (12 - n); rw [show n + (12 - n) = 12 by omega] at h; exact h)) hbar12
  have hS0_U : S₀ ≤ U :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_right S₀ _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
      (Nat.le_trans (Nat.le_mul_of_pos_left _ (one_le_bprScale_pow (bprW k) 8)) (Nat.le_add_right _ _))
  have hAL : ∀ X ∈ A :: L, X.maxSz M := fun X hX => by rcases List.mem_cons.mp hX with rfl | h; exact hA; exact hL X h
  have hzAL : ∀ X ∈ A :: L, ZeroAbove Γ X k S₀ := fun X hX => by
    rcases List.mem_cons.mp hX with rfl | h; exact hzA; exact hzL X h
  let V := bprScale (bprW k) ^ 4 * U
  have hU_V : U ≤ V := Nat.le_mul_of_pos_left U (one_le_bprScale_pow (bprW k) 4)
  have hsp_AL := frege_modProdConst_spec (A :: L) hk hm2 hmk hΓ hAL hM hlen hzAL
  have hsp_L := frege_modProdConst_spec L hk hm2 hmk hΓ hL hM (Nat.le_of_succ_le hlen) hzL
  let M1 := barSzN (bprW k) 1 M_ip
  let M2 := barSzN (bprW k) 2 M_ip
  have hΓ1 : Γ.bSize ≤ M1 := Nat.le_trans hΓ (Nat.le_trans hM_ip (barSzN_le_add (bprW k) M_ip 0 1))
  have hM1_1 : 1 ≤ M1 := Nat.le_trans hMip_1 (barSzN_le_add (bprW k) M_ip 0 1)
  have hAL_ip1 : (intProdConst k (A :: L)).maxSz M1 :=
    maxSz_mono (maxSz_intProdConst hAL hM hlen) (barSzN_le_add (bprW k) M_ip 0 1)
  have hL_ip1 : (intProdConst k L).maxSz M1 :=
    maxSz_mono (maxSz_intProdConst hL hM (Nat.le_of_succ_le hlen)) (barSzN_le_add (bprW k) M_ip 0 1)
  have hA1 : A.maxSz M1 := maxSz_mono hA (Nat.le_trans hM_ip (barSzN_le_add (bprW k) M_ip 0 1))
  have hMul_ip1 : (mulVecW A (intProdConst k L)).maxSz M1 :=
    maxSz_mono (maxSz_mulVecW_simple (maxSz_mono hA hM_ip) (maxSz_intProdConst hL hM (Nat.le_of_succ_le hlen)))
      (mulSz_le_barSz (bprW k) M_ip)
  have hcons_eq : FVecEq Γ (intProdConst k (A :: L)) (mulVecW A (intProdConst k L)) V :=
    fveceq_mono (frege_intProdConst_cons A L hk hΓ hA hL hM hlen hzA hzL) (by
      have hr : bprScale (bprW k) ^ 12 * intProdUnit k M S₀ =
          bprScale (bprW k) ^ 4 * (bprScale (bprW k) ^ 8 * intProdUnit k M S₀) := by
        rw [← Nat.mul_assoc, ← Nat.pow_add]
      rw [hr]; exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  have h2_mod : FModEq Γ m (3 * bprB k) M2 (intProdConst k (A :: L)) (mulVecW A (intProdConst k L))
      (((bprW k) + 16) ^ 2 * V) :=
    fmodeq_mono (fmodeq_of_fveceq_u (W := bprW k) (M := M1) (a := 0) (U := V)
      hΓ1 hAL_ip1 hMul_ip1 hM1_1
      (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (mulSz_le_barSz (bprW k) M1)
        (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1))) (Nat.le_trans (hbarN 2 (by decide)) hU_V))
      (Nat.le_trans (vecStep_le_barStep (Nat.le_trans (mulSz_le_barSz (bprW k) M1) (le_addSz (bprW k) _).1))
        (Nat.le_trans (hbarN 1 (by decide)) hU_V))
      (fveceq_mono hcons_eq (by rw [Nat.pow_zero, Nat.one_mul]; exact Nat.le_refl V)))
      (Nat.zero_le _) (barSzN_le_add (bprW k) M_ip 1 1) (Nat.le_refl _)
  have hL_mp1 : (modProdConst k m L).maxSz M1 :=
    maxSz_mono (maxSz_modProdConst hL hM (Nat.le_of_succ_le hlen)) (modProdSz_le_bar1 k M)
  have hsym_L := fmodeq_symm_u (W := bprW k) (M := M1) (a := 0) (U := bprScale (bprW k) * U)
    hΓ1 hL_mp1 hL_ip1 hM1_1
    (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (addSz_mulSz_le_barSz (bprW k) M1)
      (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1)))
      (Nat.le_trans (hbarN 2 (by decide)) (Nat.le_mul_of_pos_left U (bprScale_pos (bprW k)))))
    (fmodeq_mono hsp_L.2 (Nat.le_refl _) (Nat.le_refl _) (by rw [Nat.pow_zero, Nat.one_mul]; exact Nat.le_refl _))
  have hA_refl := fmodeq_of_fveceq_u (W := bprW k) (M := M1) (m := m) (K := 0) (a := 0)
    (U := bprScale (bprW k) * U)
    hΓ1 hA1 hA1 hM1_1
    (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (mulSz_le_barSz (bprW k) M1)
      (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1)))
      (Nat.le_trans (hbarN 2 (by decide)) (Nat.le_mul_of_pos_left U (bprScale_pos (bprW k)))))
    (Nat.le_trans (vecStep_le_barStep (Nat.le_trans (mulSz_le_barSz (bprW k) M1) (le_addSz (bprW k) _).1))
      (Nat.le_trans (hbarN 1 (by decide)) (Nat.le_mul_of_pos_left U (bprScale_pos (bprW k)))))
    (fveceq_mono (fveceq_refl Γ A hΓ1 hA1) (by
      rw [Nat.pow_zero, Nat.one_mul]
      exact Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz (bprW k) M1).1 (le_addSz (bprW k) _).1))
        (Nat.le_trans (hbarN 1 (by decide)) (Nat.le_mul_of_pos_left U (bprScale_pos (bprW k))))))
  have hz_ip_L : ZeroAbove Γ (intProdConst k L) (bprB k) (((bprW k) + 16) ^ 0 * (bprScale (bprW k) * U)) :=
    zeroAbove_mono (frege_intProdConst_bound L hk hΓ hL hM (Nat.le_of_succ_le hlen) hzL)
      (mul_len_succ_le_bprB (Nat.le_of_succ_le hlen)) (by
        rw [Nat.pow_zero, Nat.one_mul]
        exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left U (bprScale_pos (bprW k))))
  have hmul_3 := fmodeq_mul_u (W := bprW k) (M := M1) (a := 2) (b := 1) (c := 0) (U := bprScale (bprW k) * U)
    hΓ1 hA1 hA1 hL_ip1 hL_mp1 hM1_1
    (Nat.le_trans (hbarN 2 (by decide)) (Nat.le_mul_of_pos_left U (bprScale_pos (bprW k))))
    (zeroAbove_mono hzA (Nat.le_refl k)
      (by rw [Nat.pow_zero, Nat.one_mul]; exact Nat.le_trans hS0_U (Nat.le_mul_of_pos_left U (bprScale_pos (bprW k)))))
    hz_ip_L
    (fmodeq_mono hA_refl (Nat.zero_le _) (Nat.le_refl _) (Nat.le_refl _))
    hsym_L
  have hsc1_V : bprScale (bprW k) * U ≤ V :=
    Nat.mul_le_mul_right U (by simpa [Nat.pow_one] using bprScale_pow_le (W := bprW k) (show 1 ≤ 4 by decide))
  have h3_mod : FModEq Γ m (3 * bprB k) M2
      (mulVecW A (intProdConst k L)) (mulVecW A (modProdConst k m L)) (((bprW k) + 16) ^ 21 * V) :=
    fmodeq_mono hmul_3 (modProd_cons_cut_le k) (addSz_mulSz_le_barSz (bprW k) M1)
      (Nat.mul_le_mul_left _ hsc1_V)
  have h1_mod : FModEq Γ m (3 * bprB k) M2 (modProdConst k m (A :: L)) (intProdConst k (A :: L))
      (((bprW k) + 16) ^ 0 * V) :=
    fmodeq_mono hsp_AL.2 (Nat.le_trans (Nat.le_add_left (bprB k + 1) (bprB k + k + 1)) (by
      have hg : ∀ b kk : Nat, b + kk + 1 + (b + 1) ≤ b + 1 + kk + b + 1 := fun _ _ => by omega
      exact Nat.le_trans (hg (bprB k) k) (modProd_cons_cut_le k)))
      (barSzN_le_add (bprW k) M_ip 1 1) (by rw [Nat.pow_zero, Nat.one_mul]; exact hsc1_V)
  have hΓ2 : Γ.bSize ≤ M2 := Nat.le_trans hΓ1 (barSzN_le_add (bprW k) M_ip 1 1)
  have hM2_1 : 1 ≤ M2 := Nat.le_trans hM1_1 (barSzN_le_add (bprW k) M_ip 1 1)
  have hMP_AL2 : (modProdConst k m (A :: L)).maxSz M2 :=
    maxSz_mono (maxSz_modProdConst hAL hM hlen)
      (Nat.le_trans (modProdSz_le_bar1 k M) (barSzN_le_add (bprW k) M_ip 1 1))
  have hIP_AL2 : (intProdConst k (A :: L)).maxSz M2 := maxSz_mono hAL_ip1 (barSzN_le_add (bprW k) M_ip 1 1)
  have hMul_IP2 : (mulVecW A (intProdConst k L)).maxSz M2 := maxSz_mono hMul_ip1 (barSzN_le_add (bprW k) M_ip 1 1)
  have hMul_MP2 : (mulVecW A (modProdConst k m L)).maxSz M2 :=
    maxSz_mono (maxSz_mulVecW_simple hA1 hL_mp1) (mulSz_le_barSz (bprW k) M1)
  have htr1 : FModEq Γ m (3 * bprB k + 1) (addSz (bprW k) M2)
      (modProdConst k m (A :: L)) (mulVecW A (intProdConst k L)) (((bprW k) + 16) ^ 11 * V) :=
    fmodeq_trans_u (W := bprW k) (M := M2) (a := 0) (b := 2) (U := V)
      hΓ2 hMP_AL2 hIP_AL2 hMul_IP2 hM2_1
      (Nat.le_trans (barStep_mono (Nat.le_trans (mulSz_mono (le_addSz (bprW k) (addSz (bprW k) M2)).1)
        (mulSz_addSz2_le_barSz (bprW k) M2))) (Nat.le_trans (hbarN 3 (by decide)) hU_V))
      h1_mod h2_mod
  have htr2 : FModEq Γ m (3 * bprB k + 2) (addSz (bprW k) (addSz (bprW k) M2))
      (modProdConst k m (A :: L)) (mulVecW A (modProdConst k m L)) (((bprW k) + 16) ^ 30 * V) :=
    fmodeq_trans_u (W := bprW k) (M := addSz (bprW k) M2) (a := 11) (b := 21) (U := V)
      (Nat.le_trans hΓ2 (le_addSz (bprW k) M2).1) (maxSz_mono hMP_AL2 (le_addSz (bprW k) M2).1)
      (maxSz_mono hMul_IP2 (le_addSz (bprW k) M2).1) (maxSz_mono hMul_MP2 (le_addSz (bprW k) M2).1)
      (Nat.le_trans hM2_1 (le_addSz (bprW k) M2).1)
      (Nat.le_trans (barStep_mono (mulSz_addSz2_le_barSz (bprW k) M2))
        (Nat.le_trans (hbarN 3 (by decide)) hU_V))
      htr1 (fmodeq_mono h3_mod (Nat.le_succ _) (le_addSz (bprW k) M2).1 (Nat.le_refl _))
  refine fmodeq_mono htr2 (Nat.le_refl _) (addSz2_le_barSz (bprW k) M2) ?_
  have h30 : ((bprW k) + 16) ^ 30 ≤ bprScale (bprW k) := bar_pow_le_bprScale (by decide)
  have h1 : ((bprW k) + 16) ^ 30 * V ≤ bprScale (bprW k) * V := Nat.mul_le_mul_right V h30
  have h2 : bprScale (bprW k) * V = bprScale (bprW k) ^ 5 * U := by
    dsimp only [V]; rw [← Nat.mul_assoc, Nat.mul_comm (bprScale (bprW k)), ← Nat.pow_succ]
  exact Nat.le_trans h1 (by rw [h2]; exact Nat.mul_le_mul_right U (bprScale_pow_le (by decide)))

end PNP.BonetPitassiRazModExpLaws
