/-
Copyright 2026 Josh Liebow-Feeser.

Licensed under the Apache License, Version 2.0 <LICENSE-APACHE or
https://www.apache.org/licenses/LICENSE-2.0> or the MIT license
<LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according
to those terms.
-/

import PNP.BonetPitassiRazNumberTheoryCRT

/-!
# Bonet–Pitassi–Raz (2000) Exact `NC¹` Constant Division & `FModEq` Ring Calculus in Frege

This module builds the choice-free (`[propext, Quot.sound]`) exact constant-division and modular
congruence calculus in unrestricted Frege:

1. **Uniform Ring-Calculus Combinators (`Section 0`):**
   Defines `barSz` and `barStep`, single-ceiling ring-calculus laws (`fveceq_*_top`), and
   `ZeroAbove` propagation combinators (`zeroAbove_{addVecW,mulVecW}_u`).
2. **Exact `NC¹` Constant Division (`Section 1a`):**
   Proves `frege_divConst_spec`: exact zero-branch quotient/remainder specification for
   `divConst`/`remConst` in polynomial-size pure Frege.
3. **Full `FModEq` Congruence Calculus & Quotient Reset (`Section 1b`):**
   Proves `fmodeq_of_remConst`, `fmodeq_trans`, `fmodeq_add`, `fmodeq_mul_right`,
   `fmodeq_mul_left`, `fmodeq_mul`, additive cut (`fderives_cut_and`), vector packing
   (`vecEqForm`, `zeroAboveForm`), quotient reset (`fmodeq_reset`), and exact zero-congruence
   divisibility (`frege_div_of_fmodeq_zero`).
-/

namespace PNP.BonetPitassiRazModExpCRT

open PNP.BonetPitassiRazModExpCore
open PNP.BonetPitassiRazCRTModExp
open PNP.BonetPitassiRazModExpProof
open PNP.BonetPitassiRazNumberTheoryCRT
open PNP.FregeTreeAndDepth

/-! ## Section 0: Uniform Ring-Calculus Size Unit (`barStep`) & Combinators -/

/-- Choice-free strict monotonicity of `2 ^ n`. -/
theorem two_pow_lt_two_pow {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  have h1 : 2 ^ a < 2 ^ (a + 1) := by
    rw [Nat.pow_succ 2 a, Nat.mul_two]; have := Nat.two_pow_pos a; omega
  exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))

/-- Uniform size ceiling after three multiplications and three additions at width `W`. -/
def barSz (W M : Nat) : Nat :=
  mulSz W (mulSz W (mulSz W (addSz W (addSz W M))))

/-- Uniform single-step Frege ring-calculus cost dominating all arithmetic laws up to `barSz W M`. -/
def barStep (W M : Nat) : Nat :=
  (W + 16) ^ 12 * (ringStep W (barSz W M) + 10 ^ 12 * ((barSz W M) ^ 2 + 1))

/-- Monotonicity of `barSz W M` in `M`. -/
theorem barSz_mono {W M₁ M₂ : Nat} (h : M₁ ≤ M₂) : barSz W M₁ ≤ barSz W M₂ :=
  mulSz_mono (mulSz_mono (mulSz_mono (addSz_mono (addSz_mono h))))

/-- Lower bound `M ≤ barSz W M` and `1 ≤ barSz W M`. -/
theorem le_barSz (W M : Nat) : M ≤ barSz W M ∧ 1 ≤ barSz W M := by
  have h1 : M ≤ addSz W (addSz W M) := Nat.le_trans (le_addSz W M).1 (le_addSz W _).1
  have h2 : addSz W (addSz W M) ≤ barSz W M :=
    Nat.le_trans (le_mulSz W _).1 (Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1)
  exact ⟨Nat.le_trans h1 h2, (le_mulSz W _).2.2⟩

/-- Monotonicity of `barStep W M` in `M`. -/
theorem barStep_mono {W M₁ M₂ : Nat} (h : M₁ ≤ M₂) : barStep W M₁ ≤ barStep W M₂ :=
  Nat.mul_le_mul_left _ (Nat.add_le_add (ringStep_mono (barSz_mono h))
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.pow_le_pow_left (barSz_mono h) 2) 1)))

/-- Helper: `ringStep W X ≤ barStep W M` whenever `X ≤ barSz W M`. -/
theorem ringStep_le_barStep {W M X : Nat} (hX : X ≤ barSz W M) :
    ringStep W X ≤ barStep W M :=
  Nat.le_trans (Nat.le_trans (ringStep_mono hX) (Nat.le_add_right _ _))
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (show 0 < W + 16 by omega)))

/-- Helper: `10 ^ 12 * (X ^ 2 + 1) ≤ barStep W M` whenever `X ≤ barSz W M`. -/
theorem constCost_le_barStep {W M X : Nat} (hX : X ≤ barSz W M) :
    10 ^ 12 * (X ^ 2 + 1) ≤ barStep W M :=
  Nat.le_trans (Nat.le_trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.pow_le_pow_left hX 2) 1))
      (Nat.le_add_left _ _))
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (show 0 < W + 16 by omega)))

/-- Helper: `vecStep W X ≤ barStep W M` whenever `X ≤ addSz W (barSz W M)`. -/
theorem vecStep_le_barStep {W M X : Nat} (hX : X ≤ addSz W (barSz W M)) :
    vecStep W X ≤ barStep W M :=
  Nat.le_trans (vecStep_le_ringStep hX) (ringStep_le_barStep (Nat.le_refl _))

/-- Helper: `ruleCost7 (orderBound W X) ≤ barStep W M` whenever `X ≤ addSz W (barSz W M)`. -/
theorem ruleCost7_orderBound_le_barStep {W M X : Nat} (hX : X ≤ addSz W (barSz W M)) :
    ruleCost7 (orderBound W X) ≤ barStep W M :=
  Nat.le_trans (ruleCost7_orderBound_le_ringStep hX) (ringStep_le_barStep (Nat.le_refl _))

/-- Helper: `ruleCost X ≤ barStep W M` whenever `X ≤ addSz W (barSz W M)`. -/
theorem ruleCost_le_barStep {W M X : Nat} (hX : X ≤ addSz W (barSz W M)) :
    ruleCost X ≤ barStep W M :=
  Nat.le_trans (Nat.le_trans (by dsimp only [ruleCost, ruleCost7]; omega)
    (ruleCost7_mono (orderBound_bounds W X).1)) (ruleCost7_orderBound_le_barStep hX)

/-- Helper: `mulStep W X ≤ ringStep W X`. -/
theorem mulStep_le_ringStep (W X : Nat) : mulStep W X ≤ ringStep W X := by
  let B0 := sumBound W W (mulSz W (addSz W (sumBound W W (mulSz W (addSz W X)))))
  have hX_B0 : X ≤ B0 := Nat.le_trans (le_addSz W X).1 (Nat.le_trans (le_mulSz W _).1
    (Nat.le_trans (le_sumBound W W _) (Nat.le_trans (le_addSz W _).1
      (Nat.le_trans (le_mulSz W _).1 (le_sumBound W W _)))))
  have h1 : mulStep W X ≤ mulStep W B0 := mulStep_mono hX_B0
  have h2 : mulStep W B0 ≤ mulStep W B0 + sumMoveCost W W B0 + vecStep W (addSz W (addSz W B0)) :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  exact Nat.le_trans (Nat.le_trans h1 h2)
    (Nat.le_mul_of_pos_left _ (by have : 1 ≤ (W + 16) ^ 8 := Nat.pow_pos (by omega); omega))

/-- Helper: `mulStep W X ≤ barStep W M` whenever `X ≤ barSz W M`. -/
theorem mulStep_le_barStep {W M X : Nat} (hX : X ≤ barSz W M) :
    mulStep W X ≤ barStep W M :=
  Nat.le_trans (mulStep_le_ringStep W X) (ringStep_le_barStep hX)

/-- Helper: `addSz W X ≤ mulSz W X`. -/
theorem addSz_le_mulSz (W X : Nat) : addSz W X ≤ mulSz W X := by
  dsimp only [addSz, mulSz]
  have h1 : (W + 2) ≤ 2 * (W + 1) := by omega
  have h2 : (W + 1) ≤ (W + 1) ^ 17 := by
    have hp := Nat.pow_le_pow_right (show 1 ≤ W + 1 by omega) (show 1 ≤ 17 by omega)
    simpa [Nat.pow_one] using hp
  have h3 : 16 * (W + 2) ≤ 4 * (26 * 256 ^ 2) * (W + 1) ^ 17 := by
    have ha : 16 * (W + 2) ≤ 32 * (W + 1) := by omega
    have hb : 32 * (W + 1) ≤ 4 * (26 * 256 ^ 2) * (W + 1) ^ 17 :=
      Nat.mul_le_mul (by omega) h2
    omega
  exact Nat.mul_le_mul_right (X + 2) h3

/-- Helper: `addSz W A + 2 ≤ 18 * (W + 2) * (A + 2)`. -/
private theorem addSz_add2_le (W A : Nat) : addSz W A + 2 ≤ 18 * (W + 2) * (A + 2) := by
  dsimp only [addSz]
  have h1 : 1 ≤ (W + 2) * (A + 2) := Nat.mul_pos (by omega) (by omega)
  rw [Nat.mul_assoc 16, Nat.mul_assoc 18]
  omega

/-- Helper: three nested `addSz`s are absorbed by a single `mulSz`. -/
theorem addSz3_le_mulSz (W X : Nat) : addSz W (addSz W (addSz W X)) ≤ mulSz W X := by
  have h1 : addSz W X + 2 ≤ 18 * (W + 2) * (X + 2) := addSz_add2_le W X
  have h2 : addSz W (addSz W X) + 2 ≤ 18 * 18 * (W + 2) ^ 2 * (X + 2) := by
    have ha := addSz_add2_le W (addSz W X)
    have hb := Nat.mul_le_mul_left (18 * (W + 2)) h1
    have heq : 18 * (W + 2) * (18 * (W + 2) * (X + 2)) = 18 * 18 * (W + 2) ^ 2 * (X + 2) := by
      calc 18 * (W + 2) * (18 * (W + 2) * (X + 2))
          = (18 * (W + 2) * (18 * (W + 2))) * (X + 2) := (Nat.mul_assoc ..).symm
        _ = (18 * ((W + 2) * (18 * (W + 2)))) * (X + 2) := by rw [Nat.mul_assoc 18]
        _ = (18 * (18 * ((W + 2) * (W + 2)))) * (X + 2) := by rw [Nat.mul_left_comm (W + 2) 18]
        _ = 18 * 18 * (W + 2) ^ 2 * (X + 2) := by rw [← Nat.mul_assoc 18 18, ← Nat.pow_two (W + 2)]
    exact Nat.le_trans ha (heq ▸ hb)
  have h3 : addSz W (addSz W (addSz W X)) ≤ 16 * 18 * 18 * (W + 2) ^ 3 * (X + 2) := by
    dsimp only [addSz]
    have hb := Nat.mul_le_mul_left (16 * (W + 2)) h2
    have heq : 16 * (W + 2) * (18 * 18 * (W + 2) ^ 2 * (X + 2)) =
        16 * 18 * 18 * (W + 2) ^ 3 * (X + 2) := by
      have hp3 : (W + 2) * (W + 2) ^ 2 = (W + 2) ^ 3 := by
        rw [show (3 : Nat) = 2 + 1 from rfl, Nat.pow_succ (W + 2) 2, Nat.mul_comm]
      calc 16 * (W + 2) * (18 * 18 * (W + 2) ^ 2 * (X + 2))
          = 16 * (W + 2) * (18 * 18 * (W + 2) ^ 2) * (X + 2) := (Nat.mul_assoc ..).symm
        _ = 16 * ((W + 2) * (18 * 18 * (W + 2) ^ 2)) * (X + 2) := by rw [Nat.mul_assoc 16]
        _ = 16 * (18 * 18 * ((W + 2) * (W + 2) ^ 2)) * (X + 2) := by rw [Nat.mul_left_comm (W + 2)]
        _ = 16 * 18 * 18 * (W + 2) ^ 3 * (X + 2) := by rw [hp3, ← Nat.mul_assoc 16, ← Nat.mul_assoc 16]
    exact heq ▸ hb
  have hpow : (W + 2) ^ 3 ≤ 8 * (W + 1) ^ 17 := by
    have ha : (W + 2) ^ 3 ≤ (2 * (W + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    rw [Nat.mul_pow] at ha
    have hb : (W + 1) ^ 3 ≤ (W + 1) ^ 17 := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.le_trans ha (Nat.mul_le_mul_left 8 hb)
  have h4 : 16 * 18 * 18 * (W + 2) ^ 3 ≤ 4 * (26 * 256 ^ 2) * (W + 1) ^ 17 := by
    have hc := Nat.mul_le_mul_left (16 * 18 * 18) hpow
    rw [← Nat.mul_assoc] at hc
    exact Nat.le_trans hc (Nat.mul_le_mul_right _ (by omega))
  exact Nat.le_trans h3 (Nat.mul_le_mul_right (X + 2) h4)

/-- Helper: `16 * (W + 16) ^ k ≤ (W + 16) ^ (k + 1)`. -/
theorem bar_16_mul_pow (W k : Nat) : 16 * (W + 16) ^ k ≤ (W + 16) ^ (k + 1) := by
  rw [Nat.pow_succ, Nat.mul_comm ((W + 16) ^ k) (W + 16)]
  exact Nat.mul_le_mul_right _ (by omega)

/-- Helper: `(W + 16) ^ a ≤ (W + 16) ^ b` for `a ≤ b`. -/
theorem bar_pow_le {W a b : Nat} (h : a ≤ b) : (W + 16) ^ a ≤ (W + 16) ^ b :=
  Nat.pow_le_pow_right (by omega) h

/-- Left distributivity in Frege: `(A + B) * C = A * C + B * C`. -/
theorem frege_mulVecW_distribL {W M : Nat} {Γ : BForm} {A B C : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M) (hM : 1 ≤ M) :
    FVecEq Γ (mulVecW (addVecW A B) C) (addVecW (mulVecW A C) (mulVecW B C)) (barStep W M) := by
  let U := ringStep W (barSz W M)
  let M1 := addSz W M
  let M2 := mulSz W M1
  have hM_M1 : M ≤ M1 := (le_addSz W M).1
  have hM1_M2 : M1 ≤ M2 := (le_mulSz W M1).1
  have hM2_B : M2 ≤ barSz W M := by
    dsimp only [barSz, M2, M1]
    exact Nat.le_trans (mulSz_mono (le_addSz W _).1)
      (Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1)
  have hV2 : vecStep W M2 ≤ U := vecStep_le_ringStep (Nat.le_trans hM2_B (le_addSz W _).1)
  have hAB : (addVecW A B).maxSz M1 := maxSz_addVecW_simple hA hB
  have hC1 : C.maxSz M1 := maxSz_mono hC hM_M1
  have hΓ1 : Γ.bSize ≤ M1 := Nat.le_trans hΓ hM_M1
  have hM1_1 : 1 ≤ M1 := Nat.le_trans hM hM_M1
  have h1 : FVecEq Γ (mulVecW (addVecW A B) C) (mulVecW C (addVecW A B)) (1 * U) := by
    rw [Nat.one_mul]
    exact fveceq_mono (frege_mulVecW_comm hΓ1 hAB hC1 hM1_1)
      (ringStep_mono (Nat.le_trans hM1_M2 hM2_B))
  have h2 : FVecEq Γ (mulVecW C (addVecW A B)) (addVecW (mulVecW C A) (mulVecW C B))
      ((4 * (W + 16)) * U) :=
    fveceq_mono (frege_mulVecW_distribR hΓ hC hA hB hM)
      (Nat.mul_le_mul_left _ (ringStep_mono (Nat.le_trans hM1_M2 hM2_B)))
  have h3a : FVecEq Γ (mulVecW C A) (mulVecW A C) (1 * U) := by
    rw [Nat.one_mul]
    exact fveceq_mono (frege_mulVecW_comm hΓ hC hA hM)
      (ringStep_mono (Nat.le_trans (Nat.le_trans hM_M1 hM1_M2) hM2_B))
  have h3b : FVecEq Γ (mulVecW C B) (mulVecW B C) (1 * U) := by
    rw [Nat.one_mul]
    exact fveceq_mono (frege_mulVecW_comm hΓ hC hB hM)
      (ringStep_mono (Nat.le_trans (Nat.le_trans hM_M1 hM1_M2) hM2_B))
  have hCA : (mulVecW C A).maxSz M2 := maxSz_mono (maxSz_mulVecW_simple hC hA) (mulSz_mono hM_M1)
  have hAC : (mulVecW A C).maxSz M2 := maxSz_mono (maxSz_mulVecW_simple hA hC) (mulSz_mono hM_M1)
  have hCB : (mulVecW C B).maxSz M2 := maxSz_mono (maxSz_mulVecW_simple hC hB) (mulSz_mono hM_M1)
  have hBC : (mulVecW B C).maxSz M2 := maxSz_mono (maxSz_mulVecW_simple hB hC) (mulSz_mono hM_M1)
  have hΓ2 : Γ.bSize ≤ M2 := Nat.le_trans hΓ1 hM1_M2
  have h3 := frege_addVecW_cong_u hΓ2 hCA hAC hCB hBC hV2 h3a h3b
  have hΓ3 : Γ.bSize ≤ addSz W M2 := Nat.le_trans hΓ2 (le_addSz W M2).1
  have h12 := fveceq_trans_u hΓ3 (maxSz_mono (maxSz_mulVecW_simple hAB hC1) (le_addSz W M2).1)
    (maxSz_mono (maxSz_mulVecW_simple hC1 hAB) (le_addSz W M2).1)
    (maxSz_addVecW_simple hCA hCB) hV2 h1 h2
  have h123 := fveceq_trans_u hΓ3 (maxSz_mono (maxSz_mulVecW_simple hAB hC1) (le_addSz W M2).1)
    (maxSz_addVecW_simple hCA hCB) (maxSz_addVecW_simple hAC hBC) hV2 h12 h3
  have hP2 : 16 * (W + 16) ≤ (W + 16) ^ 2 := by simpa [Nat.pow_one] using bar_16_mul_pow W 1
  have hP12 : (W + 16) ^ 2 ≤ (W + 16) ^ 12 := bar_pow_le (by omega)
  have hU_le : U ≤ ringStep W (barSz W M) + 10 ^ 12 * ((barSz W M) ^ 2 + 1) := Nat.le_add_right _ _
  have h1 : 1 + (4 * (W + 16) + 1) + ((W + 12) * (1 + 1) + 1) + 1 ≤ (W + 16) ^ 12 := by omega
  exact fveceq_mono h123 (Nat.mul_le_mul h1 hU_le)

/-- Helper: `c * ringStep W X ≤ barStep W M` whenever `c ≤ (W + 16) ^ 12` and `X ≤ barSz W M`. -/
theorem mul_ringStep_le_barStep {W M X c : Nat} (hc : c ≤ (W + 16) ^ 12) (hX : X ≤ barSz W M) :
    c * ringStep W X ≤ barStep W M :=
  Nat.mul_le_mul hc (Nat.le_trans (ringStep_mono hX) (Nat.le_add_right _ _))

/-- Helper: `c * ruleCost7 (orderBound W X) ≤ barStep W M` whenever `c ≤ (W + 16) ^ 12`
and `X ≤ addSz W (barSz W M)`. -/
theorem mul_ruleCost7_le_barStep {W M X c : Nat} (hc : c ≤ (W + 16) ^ 12)
    (hX : X ≤ addSz W (barSz W M)) :
    c * ruleCost7 (orderBound W X) ≤ barStep W M :=
  Nat.mul_le_mul hc (Nat.le_trans (ruleCost7_orderBound_le_ringStep hX) (Nat.le_add_right _ _))

/-- Helper: `ruleCost X ≤ ringStep W M` whenever `X ≤ addSz W M`. -/
theorem ruleCost_le_ringStep {W M X : Nat} (hX : X ≤ addSz W M) :
    ruleCost X ≤ ringStep W M :=
  Nat.le_trans (Nat.le_trans (by dsimp only [ruleCost, ruleCost7]; omega)
    (ruleCost7_mono (orderBound_bounds W X).1)) (ruleCost7_orderBound_le_ringStep hX)

/-- Uniform-unit weakening under `Γ ∧ χ` for `FDerives`. -/
theorem fderives_weaken_andL {W M S U : Nat} {Γ χ φ : BForm}
    (hΓ : Γ.bSize ≤ M) (hχ : χ.bSize ≤ M) (hφ : φ.bSize ≤ M)
    (hU : barStep W M ≤ U) (h : FDerives Γ φ S) :
    FDerives (.and Γ χ) φ (S + U) := by
  have hel := fderives_andEL (fderives_id (.and Γ χ))
  refine (fderives_syl hel h).mono ?_
  have hrc : ruleCost (barSz W M) ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (le_addSz W _).1) hU
  have hMB : M ≤ barSz W M := (le_barSz W M).1
  have hlin : (25 * (BForm.and Γ χ).bSize + 20 +
      (2 * (BForm.and Γ χ).bSize + 2 * Γ.bSize + 3 +
       (6 * (BForm.and Γ χ).bSize + 4 * (BForm.and Γ χ).bSize + 4 * Γ.bSize + 10))) +
      10 * (BForm.and Γ χ).bSize + 8 * Γ.bSize + 8 * φ.bSize + 20 ≤ ruleCost (barSz W M) := by
    dsimp only [ruleCost, BForm.bSize] at hΓ hχ hφ ⊢; omega
  have hsz_andEL : (fderives_andEL (fderives_id (.and Γ χ))) = hel := rfl
  have hre : ∀ a b c d e : Nat, a + b + c + d + e ≤ U → a + S + b + c + d + e ≤ S + U :=
    fun _ _ _ _ _ _ => by omega
  dsimp only [BForm.bSize, ruleCost] at hrc hlin hΓ hχ hφ ⊢
  omega

/-- Uniform-unit weakening under `Γ ∧ χ` for `FVecEq`. -/
theorem fveceq_weaken_andL {W M S U : Nat} {Γ χ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hχ : χ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M)
    (hU : barStep W (addSz W M) ≤ U) (h : FVecEq Γ A B S) :
    FVecEq (.and Γ χ) A B (S + U) := fun j =>
  fderives_weaken_andL (M := addSz W M)
    (Nat.le_trans hΓ (le_addSz W M).1) (Nat.le_trans hχ (le_addSz W M).1)
    (by
      have ha := hA j; have hb := hB j
      have h32 : 32 * (M + 2) ≤ 16 * (W + 2) * (M + 2) := Nat.mul_le_mul_right _ (by omega)
      dsimp only [BForm.iff, BForm.bSize, addSz]; omega)
    hU (h j)

/-- Uniform-unit weakening under `Γ ∧ χ` for `ZeroAbove`. -/
theorem zeroAbove_weaken_andL {W M S U K : Nat} {Γ χ : BForm} {A : BVec W}
    (hΓ : Γ.bSize ≤ M) (hχ : χ.bSize ≤ M) (hA : A.maxSz M)
    (hU : barStep W (addSz W M) ≤ U) (h : ZeroAbove Γ A K S) :
    ZeroAbove (.and Γ χ) A K (S + U) := fun j hj =>
  fderives_weaken_andL (M := addSz W M)
    (Nat.le_trans hΓ (le_addSz W M).1) (Nat.le_trans hχ (le_addSz W M).1)
    (by
      have ha := hA j
      have h32 : 32 * (M + 2) ≤ 16 * (W + 2) * (M + 2) := Nat.mul_le_mul_right _ (by omega)
      dsimp only [BForm.iff, BForm.bSize, addSz]; omega)
    hU (h j hj)

/-- Uniform-unit `ZeroAbove` for `addVecW`: `K + 1` in `(2 * (c₁ + c₂ + 1)) * U`. -/
theorem zeroAbove_addVecW_u {W M c₁ c₂ U : Nat} {Γ : BForm} {A B : BVec W} {K : Nat}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M)
    (hU : barStep W M ≤ U)
    (hzA : ZeroAbove Γ A K (c₁ * U)) (hzB : ZeroAbove Γ B K (c₂ * U)) :
    ZeroAbove Γ (addVecW A B) (K + 1) ((2 * (c₁ + c₂ + 1)) * U) := by
  have hraw := (frege_zeroAbove_addVecW hΓ hA hB hzA hzB).2
  refine zeroAbove_mono hraw (Nat.le_refl _) ?_
  have hrc : ruleCost7 (orderBound W M) ≤ U :=
    Nat.le_trans (ruleCost7_orderBound_le_barStep (Nat.le_trans (le_barSz W M).1 (le_addSz W _).1)) hU
  have heq : 2 * (c₁ + c₂ + 1) * U = 2 * (c₁ * U + c₂ * U) + 2 * U := by
    rw [Nat.mul_assoc 2, Nat.add_mul (c₁ + c₂) 1 U, Nat.add_mul c₁ c₂ U, Nat.one_mul, Nat.mul_add]
  rw [heq]; exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 hrc) _

/-- Uniform-unit `ZeroAbove` for `mulVecW`: `K₁ + K₂` in `((W + 16) ^ 4 * (c₁ + c₂) + 1) * U`. -/
theorem zeroAbove_mulVecW_u {W M c₁ c₂ U : Nat} {Γ : BForm} {A B : BVec W} {K₁ K₂ : Nat}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hM : 1 ≤ M)
    (hU : barStep W M ≤ U)
    (hzA : ZeroAbove Γ A K₁ (c₁ * U)) (hzB : ZeroAbove Γ B K₂ (c₂ * U)) :
    ZeroAbove Γ (mulVecW A B) (K₁ + K₂) (((W + 16) ^ 4 * (c₁ + c₂) + 1) * U) := by
  have hraw := frege_zeroAbove_mulVecW hΓ hA hB hM hzA hzB
  refine zeroAbove_mono hraw (Nat.le_refl _) ?_
  have hr : (W + 4) * (32 * (W + 16) ^ 4 * ringStep W (mulSz W (addSz W M))) ≤ U := by
    have hms : mulSz W (addSz W M) ≤ barSz W M := by
      dsimp only [barSz]
      exact Nat.le_trans (mulSz_mono (le_addSz W _).1)
        (Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1)
    have hcoeff : (W + 4) * (32 * (W + 16) ^ 4) ≤ (W + 16) ^ 12 := by
      have h1 : (W + 4) * (32 * (W + 16) ^ 4) ≤ 32 * (W + 16) ^ 5 := by
        have hp5 : (W + 16) ^ 5 = (W + 16) * (W + 16) ^ 4 := by
          rw [show (5 : Nat) = 4 + 1 from rfl, Nat.pow_succ, Nat.mul_comm]
        rw [Nat.mul_left_comm (W + 4) 32, hp5]
        exact Nat.mul_le_mul_left 32 (Nat.mul_le_mul_right _ (by omega))
      have h2 : 32 * (W + 16) ^ 5 ≤ 2 * (W + 16) ^ 6 := by
        rw [show (32 : Nat) = 2 * 16 from rfl, Nat.mul_assoc]
        exact Nat.mul_le_mul_left 2 (bar_16_mul_pow W 5)
      have h3 : 2 * (W + 16) ^ 6 ≤ (W + 16) ^ 7 :=
        Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ 16)) (bar_16_mul_pow W 6)
      exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 (bar_pow_le (by omega))))
    have hmul : (W + 4) * (32 * (W + 16) ^ 4 * ringStep W (mulSz W (addSz W M))) =
        (W + 4) * (32 * (W + 16) ^ 4) * ringStep W (mulSz W (addSz W M)) := (Nat.mul_assoc ..).symm
    rw [hmul]
    exact Nat.le_trans (mul_ringStep_le_barStep hcoeff hms) hU
  have h1 : (W + 4) * (W + 16) ^ 3 * (c₁ * U + c₂ * U) ≤ (W + 16) ^ 4 * (c₁ + c₂) * U := by
    have hp4 : (W + 16) ^ 4 = (W + 16) * (W + 16) ^ 3 := by
      rw [show (4 : Nat) = 3 + 1 from rfl, Nat.pow_succ, Nat.mul_comm]
    rw [← Nat.add_mul c₁ c₂ U, ← Nat.mul_assoc, hp4]
    exact Nat.mul_le_mul_right U (Nat.mul_le_mul_right (c₁ + c₂)
      (Nat.mul_le_mul_right _ (by omega)))
  have hadd : ((W + 16) ^ 4 * (c₁ + c₂) + 1) * U = (W + 16) ^ 4 * (c₁ + c₂) * U + U := by
    rw [Nat.add_mul ((W + 16) ^ 4 * (c₁ + c₂)) 1 U, Nat.one_mul]
  rw [hadd]
  exact Nat.add_le_add h1 hr

/-- Single-ceiling `FVecEq` transitivity under `barStep W M ≤ U`. -/
theorem fveceq_trans_top {W M c₁ c₂ U : Nat} {Γ : BForm} {A B C : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M)
    (hU : barStep W M ≤ U) (h1 : FVecEq Γ A B (c₁ * U)) (h2 : FVecEq Γ B C (c₂ * U)) :
    FVecEq Γ A C ((c₁ + c₂ + 1) * U) :=
  fveceq_trans_u (M := M) (Nat.le_trans hΓ (le_addSz W M).1) (maxSz_mono hA (le_addSz W M).1)
    (maxSz_mono hB (le_addSz W M).1) (maxSz_mono hC (le_addSz W M).1)
    (Nat.le_trans (vecStep_le_barStep (Nat.le_trans (le_barSz W M).1 (le_addSz W _).1)) hU) h1 h2

/-- Single-ceiling `FVecEq` symmetry under `barStep W M ≤ U`. -/
theorem fveceq_symm_top {W M c U : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M)
    (hU : barStep W M ≤ U) (h : FVecEq Γ A B (c * U)) :
    FVecEq Γ B A ((c + 1) * U) :=
  fveceq_symm_u (M := M) (Nat.le_trans hΓ (le_addSz W M).1) (maxSz_mono hA (le_addSz W M).1)
    (maxSz_mono hB (le_addSz W M).1)
    (Nat.le_trans (vecStep_le_barStep (Nat.le_trans (le_barSz W M).1 (le_addSz W _).1)) hU) h

/-- Single-ceiling `FVecEq` reflexivity under `barStep W M ≤ U`. -/
theorem fveceq_refl_top {W M U : Nat} {Γ : BForm} (A : BVec W)
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hU : barStep W M ≤ U) :
    FVecEq Γ A A (1 * U) :=
  fveceq_refl_u A hΓ hA
    (Nat.le_trans (vecStep_le_barStep (Nat.le_trans (le_barSz W M).1 (le_addSz W _).1)) hU)

/-- Single-ceiling `addVecW` congruence under `barStep W M ≤ U`. -/
theorem fveceq_add_cong_top {W M c₁ c₂ U : Nat} {Γ : BForm} {A A' B B' : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hA' : A'.maxSz M) (hB : B.maxSz M) (hB' : B'.maxSz M)
    (hU : barStep W M ≤ U) (h1 : FVecEq Γ A A' (c₁ * U)) (h2 : FVecEq Γ B B' (c₂ * U)) :
    FVecEq Γ (addVecW A B) (addVecW A' B') (((W + 16) * (c₁ + c₂) + 1) * U) :=
  fveceq_mono (frege_addVecW_cong_u hΓ hA hA' hB hB'
    (Nat.le_trans (vecStep_le_barStep (Nat.le_trans (le_barSz W M).1 (le_addSz W _).1)) hU) h1 h2)
    (Nat.mul_le_mul_right U (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1))

/-- Single-ceiling `mulVecW` congruence under `barStep W M ≤ U`. -/
theorem fveceq_mul_cong_top {W M c₁ c₂ U : Nat} {Γ : BForm} {A A' B B' : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hA' : A'.maxSz M) (hB : B.maxSz M) (hB' : B'.maxSz M)
    (hM : 1 ≤ M) (hU : barStep W M ≤ U) (h1 : FVecEq Γ A A' (c₁ * U)) (h2 : FVecEq Γ B B' (c₂ * U)) :
    FVecEq Γ (mulVecW A B) (mulVecW A' B') (((W + 16) ^ 3 * (c₁ + c₂) + 1) * U) := by
  refine fveceq_mono (frege_mulVecW_cong_u hΓ hA hA' hB hB' hM
    (Nat.le_trans (mulStep_le_barStep (le_barSz W M).1) hU) h1 h2)
    (Nat.mul_le_mul_right U (Nat.add_le_add_right (Nat.mul_le_mul_right _ ?_) 1))
  have hp3 : (W + 16) ^ 3 = (W + 16) * (W + 16) ^ 2 := by
    rw [show (3 : Nat) = 2 + 1 from rfl, Nat.pow_succ, Nat.mul_comm]
  rw [hp3]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)

/-- Single-ceiling `addVecW` associativity in `1 * U`. -/
theorem fveceq_add_assoc_top {W M U : Nat} {Γ : BForm} {A B C : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M)
    (hU : barStep W M ≤ U) :
    FVecEq Γ (addVecW (addVecW A B) C) (addVecW A (addVecW B C)) (1 * U) :=
  frege_addVecW_assoc_u hΓ hA hB hC
    (Nat.le_trans (vecStep_le_barStep (Nat.le_trans (le_barSz W M).1 (le_addSz W _).1)) hU)

/-- Single-ceiling `addVecW` commutativity in `1 * U`. -/
theorem fveceq_add_comm_top {W M U : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hU : barStep W M ≤ U) :
    FVecEq Γ (addVecW A B) (addVecW B A) (1 * U) :=
  frege_addVecW_comm_u hΓ hA hB
    (Nat.le_trans (vecStep_le_barStep (Nat.le_trans (le_barSz W M).1 (le_addSz W _).1)) hU)

/-- Single-ceiling `mulVecW` commutativity in `1 * U`. -/
theorem fveceq_mul_comm_top {W M U : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hM : 1 ≤ M) (hU : barStep W M ≤ U) :
    FVecEq Γ (mulVecW A B) (mulVecW B A) (1 * U) := by
  rw [Nat.one_mul]
  exact fveceq_mono (frege_mulVecW_comm hΓ hA hB hM)
    (Nat.le_trans (ringStep_le_barStep (le_barSz W M).1) hU)

/-- Single-ceiling `mulVecW` associativity in `1 * U`. -/
theorem fveceq_mul_assoc_top {W M U : Nat} {Γ : BForm} {A B C : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M) (hM : 1 ≤ M)
    (hU : barStep W M ≤ U) :
    FVecEq Γ (mulVecW (mulVecW A B) C) (mulVecW A (mulVecW B C)) (1 * U) := by
  rw [Nat.one_mul]
  refine fveceq_mono (frege_mulVecW_assoc hΓ hA hB hC hM) ?_
  have hms : mulSz W (addSz W M) ≤ barSz W M := by
    dsimp only [barSz]
    exact Nat.le_trans (mulSz_mono (le_addSz W _).1) (Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1)
  have hc : 16 * (W + 16) ^ 6 ≤ (W + 16) ^ 12 :=
    Nat.le_trans (bar_16_mul_pow W 6) (bar_pow_le (by omega))
  exact Nat.le_trans (mul_ringStep_le_barStep hc hms) hU

/-- Single-ceiling right distributivity `A * (B + C) = A * B + A * C` in `1 * U`. -/
theorem fveceq_distribR_top {W M U : Nat} {Γ : BForm} {A B C : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M) (hM : 1 ≤ M)
    (hU : barStep W M ≤ U) :
    FVecEq Γ (mulVecW A (addVecW B C)) (addVecW (mulVecW A B) (mulVecW A C)) (1 * U) := by
  rw [Nat.one_mul]
  refine fveceq_mono (frege_mulVecW_distribR hΓ hA hB hC hM) ?_
  have hms : addSz W M ≤ barSz W M := by
    dsimp only [barSz]
    exact Nat.le_trans (le_addSz W _).1 (Nat.le_trans (le_mulSz W _).1
      (Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1))
  have hc : 4 * (W + 16) ≤ (W + 16) ^ 12 :=
    Nat.le_trans (Nat.le_trans (by omega : 4 * (W + 16) ≤ 16 * (W + 16))
      (by simpa [Nat.pow_one] using bar_16_mul_pow W 1)) (bar_pow_le (by omega))
  exact Nat.le_trans (mul_ringStep_le_barStep hc hms) hU

/-- Single-ceiling left distributivity `(A + B) * C = A * C + B * C` in `1 * U`. -/
theorem fveceq_distribL_top {W M U : Nat} {Γ : BForm} {A B C : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M) (hM : 1 ≤ M)
    (hU : barStep W M ≤ U) :
    FVecEq Γ (mulVecW (addVecW A B) C) (addVecW (mulVecW A C) (mulVecW B C)) (1 * U) := by
  rw [Nat.one_mul]
  exact fveceq_mono (frege_mulVecW_distribL hΓ hA hB hC hM) hU

/-- Single-ceiling left cancellation: `C + A = C + B` implies `A = B` in `((W + 16) * (c + 1)) * U`. -/
theorem fveceq_cancelL_top {W M c U : Nat} {Γ : BForm} {A B C : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M)
    (hU : barStep W M ≤ U) (h : FVecEq Γ (addVecW C A) (addVecW C B) (c * U)) :
    FVecEq Γ A B (((W + 16) * (c + 1)) * U) := by
  refine fveceq_mono (frege_addVecW_cancelL hΓ hA hB hC h) ?_
  have hv : vecStep W M ≤ U :=
    Nat.le_trans (vecStep_le_barStep (Nat.le_trans (le_barSz W M).1 (le_addSz W _).1)) hU
  have heq : (W + 16) * (c + 1) * U = (W + 16) * (c * U) + (W + 16) * U := by
    rw [Nat.mul_assoc, Nat.add_mul c 1 U, Nat.one_mul, Nat.mul_add]
  rw [heq]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul (by omega) hv)

/-- Single-ceiling `addVecW` zero-right law `A + 0 = A` in `1 * U`. -/
theorem fveceq_add_zeroR_top {W M U : Nat} {Γ : BForm} {A : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hM : 1 ≤ M) (hU : barStep W M ≤ U) :
    FVecEq Γ (addVecW A (zeroVec W)) A (1 * U) := by
  rw [Nat.one_mul]
  exact fveceq_mono (frege_addVecW_zeroR_step hΓ hA hM)
    (Nat.le_trans (vecStep_le_barStep (Nat.le_trans (le_barSz W M).1 (le_addSz W _).1)) hU)

/-- Single-ceiling `addVecW` zero-left law `0 + A = A` in `1 * U`. -/
theorem fveceq_add_zeroL_top {W M U : Nat} {Γ : BForm} {A : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hM : 1 ≤ M) (hU : barStep W M ≤ U) :
    FVecEq Γ (addVecW (zeroVec W) A) A (1 * U) := by
  rw [Nat.one_mul]
  exact fveceq_mono (frege_addVecW_zeroL hΓ hA hM)
    (Nat.le_trans (vecStep_le_barStep (Nat.le_trans (le_barSz W M).1 (le_addSz W _).1)) hU)

/-- Single-ceiling `mulVecW` one-left law `1 * A = A` in `1 * U`. -/
theorem fveceq_mul_oneL_top {W M U : Nat} {Γ : BForm} {A : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hM : 1 ≤ M) (hU : barStep W M ≤ U) :
    FVecEq Γ (mulVecW (constVec W 1) A) A (1 * U) := by
  rw [Nat.one_mul]
  have h2 : 2 ≤ (W + 16) ^ 12 :=
    Nat.le_trans (by omega : 2 ≤ W + 16)
      (by simpa [Nat.pow_one] using bar_pow_le (W := W) (show 1 ≤ 12 by omega))
  exact fveceq_mono (frege_mulVecW_oneL hΓ hA hM)
    (Nat.le_trans (mul_ringStep_le_barStep h2 (le_barSz W M).1) hU)

/-- Single-ceiling `mulVecW` one-right law `A * 1 = A` in `1 * U`. -/
theorem fveceq_mul_oneR_top {W M U : Nat} {Γ : BForm} {A : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hM : 1 ≤ M) (hU : barStep W M ≤ U) :
    FVecEq Γ (mulVecW A (constVec W 1)) A (1 * U) := by
  rw [Nat.one_mul]
  exact fveceq_mono (frege_mulVecW_oneR hΓ hA hM)
    (Nat.le_trans (mulStep_le_barStep (le_barSz W M).1) hU)

/-- Single-ceiling `mulVecW` zero-left law `0 * A = 0` in `1 * U`. -/
theorem fveceq_mul_zeroL_top {W M U : Nat} {Γ : BForm} {A : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hM : 1 ≤ M) (hU : barStep W M ≤ U) :
    FVecEq Γ (mulVecW (zeroVec W) A) (zeroVec W) (1 * U) := by
  rw [Nat.one_mul]
  exact fveceq_mono (frege_mulVecW_zeroL hΓ hA hM)
    (Nat.le_trans (mulStep_le_barStep (le_barSz W M).1) hU)

/-- Single-ceiling `mulVecW` zero-right law `A * 0 = 0` in `1 * U`. -/
theorem fveceq_mul_zeroR_top {W M U : Nat} {Γ : BForm} {A : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hM : 1 ≤ M) (hU : barStep W M ≤ U) :
    FVecEq Γ (mulVecW A (zeroVec W)) (zeroVec W) (1 * U) := by
  rw [Nat.one_mul]
  exact fveceq_mono (frege_mulVecW_zeroR hΓ hA hM)
    (Nat.le_trans (mulStep_le_barStep (le_barSz W M).1) hU)

/-- Helper: `subVecW` formula size bounded by `addSz W M`. -/
theorem maxSz_subVecW_simple {W M : Nat} {A B : BVec W} (hA : A.maxSz M) (hB : B.maxSz M) :
    (subVecW A B).maxSz (addSz W M) :=
  maxSz_mono (maxSz_subVecW hA hB) (by
    change W * (8 * M + 14) + 8 * M + 18 ≤ 16 * (W + 2) * (M + 2)
    have h1 : W * (8 * M + 14) ≤ W * (16 * (M + 2)) := Nat.mul_le_mul_left W (by omega)
    have h2 : (W + 2) * (16 * (M + 2)) = 16 * (W + 2) * (M + 2) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (W + 2) 16]
    rw [← h2, Nat.add_mul W 2]; omega)

/-! ## Section 1: Exact `NC¹` Constant Division (`frege_divConst_spec`) & `FModEq` Calculus -/

/-- Uniform size unit for `frege_divConst_spec` at width `W` and bound `M`. -/
def divConstUnit (W M S₀ : Nat) : Nat :=
  S₀ + barStep W (barSz W (mulSz W (mulSz W M)))

/-- Helper: algebraic identity `D * 2 ^ S + D * δ = (Q * P) * 2 ^ S + R_z * P` for `divConst`. -/
private theorem frege_divConst_key_eq {W M S₀ K P : Nat} {Γ : BForm} {D : BVec W}
    (hΓ : Γ.bSize ≤ M) (hD : D.maxSz M) (hM : 1 ≤ M) (hP : 1 ≤ P) (hPK : P < 2 ^ K)
    (hKW : 4 * K + 8 ≤ W) :
    let S := 2 * K + 1
    let C := divConstMul K P
    let δ := C * P - 2 ^ S
    let Q := divConst W K P D
    let Rz := lowBitsVec (mulVecW D (constVec W C)) S
    let U := divConstUnit W M S₀
    FVecEq Γ (addVecW (mulVecW D (constVec W (2 ^ S))) (mulVecW D (constVec W δ)))
      (addVecW (mulVecW (mulVecW Q (constVec W P)) (constVec W (2 ^ S)))
        (mulVecW Rz (constVec W P)))
      (20 * (W + 16) ^ 4 * U) := by
  intro S C δ Q Rz U
  have hCspec := divConstMul_spec (K := K) hP
  have hCP_eq : C * P = 2 ^ S + δ := by
    have h1 := hCspec.1
    change divConstMul K P * P = 2 ^ (2 * K + 1) + (divConstMul K P * P - 2 ^ (2 * K + 1))
    omega
  have h2S_W : 2 ^ S < 2 ^ W := by
    have hlt : 2 ^ S < 2 ^ (S + 1) := by
      rw [Nat.pow_succ 2 S, Nat.mul_two]; have := Nat.two_pow_pos S; omega
    exact Nat.lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by omega) (show S + 1 ≤ W by change 2 * K + 1 + 1 ≤ W; omega))
  have hδ_K : δ < 2 ^ K := by
    have h2 := hCspec.2.1
    change divConstMul K P * P - 2 ^ (2 * K + 1) < 2 ^ K; omega
  have hCP_W : C * P < 2 ^ W := by
    have h1 : 2 ^ S + δ < 2 ^ (S + 1) := by
      have hK_S : 2 ^ K ≤ 2 ^ S := Nat.pow_le_pow_right (by omega) (show K ≤ S by change K ≤ 2 * K + 1; omega)
      have h2S : 2 ^ (S + 1) = 2 ^ S + 2 ^ S := by rw [Nat.pow_succ, Nat.mul_two]
      omega
    exact Nat.lt_of_lt_of_le (hCP_eq ▸ h1)
      (Nat.pow_le_pow_right (by omega) (show S + 1 ≤ W by change 2 * K + 1 + 1 ≤ W; omega))
  let Z := mulVecW D (constVec W C)
  let M1 := mulSz W M
  let M2 := mulSz W M1
  let M3 := addSz W M2
  let M_base := addSz W M3
  have hM_M1 : M ≤ M1 := (le_mulSz W M).1
  have hM1_M2 : M1 ≤ M2 := (le_mulSz W M1).1
  have hM2_M3 : M2 ≤ M3 := (le_addSz W M2).1
  have hM3_base : M3 ≤ M_base := (le_addSz W M3).1
  have hM2_base : M2 ≤ M_base := Nat.le_trans hM2_M3 hM3_base
  have hbase_top : M_base ≤ barSz W M2 := by
    dsimp only [M_base, M3, barSz]
    exact Nat.le_trans (le_mulSz W _).1 (Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1)
  have hM3_bar : M3 ≤ barSz W M_base := Nat.le_trans hM3_base (le_barSz W M_base).1
  have hU_bar : barStep W M_base ≤ U := Nat.le_trans (barStep_mono hbase_top) (Nat.le_add_left _ S₀)
  have hV_M3 : vecStep W M3 ≤ U :=
    Nat.le_trans (vecStep_le_barStep (Nat.le_trans hM3_bar (le_addSz W _).1)) hU_bar
  have hV_M2 : vecStep W M2 ≤ U := Nat.le_trans (vecStep_mono hM2_M3) hV_M3
  have hV_M1 : vecStep W M1 ≤ U := Nat.le_trans (vecStep_mono hM1_M2) hV_M2
  have hmU_M2 : mulStep W M2 ≤ U :=
    Nat.le_trans (mulStep_le_barStep (Nat.le_trans hM2_M3 hM3_bar)) hU_bar
  have hrU_M2 : ringStep W M2 ≤ U :=
    Nat.le_trans (ringStep_le_barStep (Nat.le_trans hM2_M3 hM3_bar)) hU_bar
  have hΓ1 : Γ.bSize ≤ M1 := Nat.le_trans hΓ hM_M1
  have hΓ2 : Γ.bSize ≤ M2 := Nat.le_trans hΓ1 hM1_M2
  have hΓ3 : Γ.bSize ≤ M3 := Nat.le_trans hΓ2 hM2_M3
  have hM1_1 : 1 ≤ M1 := (le_mulSz W M).2.2
  have hM2_1 : 1 ≤ M2 := (le_mulSz W M1).2.2
  have hD1 : D.maxSz M1 := maxSz_mono hD hM_M1
  have hP1 : (constVec W P).maxSz M1 := maxSz_mono (maxSz_constVec W P) hM1_1
  have h2S1 : (constVec W (2 ^ S)).maxSz M1 := maxSz_mono (maxSz_constVec W (2 ^ S)) hM1_1
  have hδ1 : (constVec W δ).maxSz M1 := maxSz_mono (maxSz_constVec W δ) hM1_1
  have hZ1 : Z.maxSz M1 := maxSz_mulVecW_simple hD (maxSz_mono (maxSz_constVec W C) hM)
  have hQ1 : Q.maxSz M1 := maxSz_divConst hD hM K P
  have hRz1 : Rz.maxSz M1 := maxSz_lowBitsVec hZ1 hM1_1 S
  -- Step A: `Z * P = D * 2 ^ S + D * δ`
  have hZP_assoc : FVecEq Γ (mulVecW Z (constVec W P))
      (mulVecW D (mulVecW (constVec W C) (constVec W P))) (1 * U) := by
    rw [Nat.one_mul]
    refine fveceq_mono (frege_mulVecW_assoc hΓ hD (maxSz_mono (maxSz_constVec W C) hM)
      (maxSz_mono (maxSz_constVec W P) hM) hM) ?_
    have hms : mulSz W (addSz W M) ≤ barSz W M_base :=
      Nat.le_trans (mulSz_mono (addSz_le_mulSz W M)) (Nat.le_trans hM2_base (le_barSz W M_base).1)
    have hc : 16 * (W + 16) ^ 6 ≤ (W + 16) ^ 12 :=
      Nat.le_trans (bar_16_mul_pow W 6) (bar_pow_le (by omega))
    exact Nat.le_trans (mul_ringStep_le_barStep hc hms) hU_bar
  have hCP_mul : FVecEq Γ (mulVecW (constVec W C) (constVec W P)) (constVec W (C * P)) (1 * U) := by
    rw [Nat.one_mul]
    have hraw := frege_mulVecW_constVec (W := W) hΓ hM C P
    rw [Nat.mod_eq_of_lt hCP_W] at hraw
    exact fveceq_mono hraw (Nat.le_trans (constCost_le_barStep
      (Nat.le_trans (Nat.le_trans hM1_M2 hM2_M3) hM3_bar)) hU_bar)
  have hCP_add : FVecEq Γ (constVec W (C * P))
      (addVecW (constVec W (2 ^ S)) (constVec W δ)) (1 * U) := by
    rw [Nat.one_mul, hCP_eq]
    have hadd := frege_addVecW_constVec (W := W) hΓ hM (2 ^ S) δ
    rw [Nat.mod_eq_of_lt (hCP_eq ▸ hCP_W)] at hadd
    have hsym := fveceq_symm (M := addSz W M) (Nat.le_trans hΓ (le_addSz W M).1)
      (maxSz_addVecW_simple (maxSz_mono (maxSz_constVec W _) hM) (maxSz_mono (maxSz_constVec W _) hM))
      (maxSz_mono (maxSz_constVec W _) (le_addSz W M).2) hadd
    refine fveceq_mono hsym ?_
    have hAM_bar : addSz W M ≤ barSz W M_base :=
      Nat.le_trans (addSz_le_mulSz W M) (Nat.le_trans (Nat.le_trans hM1_M2 hM2_base) (le_barSz W M_base).1)
    have hrc : ruleCost (addSz W M) ≤ ringStep W (barSz W M_base) :=
      ruleCost_le_ringStep (Nat.le_trans hAM_bar (le_addSz W _).1)
    have hcc : 10 ^ 12 * ((addSz W M) ^ 2 + 1) ≤ 10 ^ 12 * ((barSz W M_base) ^ 2 + 1) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.pow_le_pow_left hAM_bar 2) 1)
    have hpos : 1 ≤ (W + 16) ^ 12 := Nat.pow_pos (show 0 < W + 16 by omega)
    exact Nat.le_trans (Nat.add_le_add hcc hrc)
      (Nat.le_trans (by rw [Nat.add_comm]; exact Nat.le_mul_of_pos_left _ hpos) hU_bar)
  have hCP_eq2 := fveceq_trans_u (M := M1) (Nat.le_trans hΓ1 (le_addSz W M1).1)
    (maxSz_mono (maxSz_mulVecW_simple (maxSz_mono (maxSz_constVec W C) hM) (maxSz_mono (maxSz_constVec W P) hM))
      (le_addSz W M1).1)
    (maxSz_mono (maxSz_constVec W (C * P)) (le_addSz W M1).2)
    (maxSz_addVecW_simple h2S1 hδ1) hV_M1 hCP_mul hCP_add
  have hD_cong := frege_mulVecW_cong_u (M := addSz W M1) (Nat.le_trans hΓ1 (le_addSz W M1).1)
    (maxSz_mono hD1 (le_addSz W M1).1) (maxSz_mono hD1 (le_addSz W M1).1)
    (maxSz_mono (maxSz_mulVecW_simple (maxSz_mono (maxSz_constVec W C) hM) (maxSz_mono (maxSz_constVec W P) hM))
      (le_addSz W M1).1)
    (maxSz_addVecW_simple h2S1 hδ1) (le_addSz W M1).2
    (Nat.le_trans (mulStep_mono (addSz_le_mulSz W M1)) hmU_M2)
    (fveceq_refl_u D (Nat.le_trans hΓ1 (le_addSz W M1).1) (maxSz_mono hD1 (le_addSz W M1).1)
      (Nat.le_trans (vecStep_mono (addSz_le_mulSz W M1)) hV_M2))
    hCP_eq2
  have hD_dist : FVecEq Γ (mulVecW D (addVecW (constVec W (2 ^ S)) (constVec W δ)))
      (addVecW (mulVecW D (constVec W (2 ^ S))) (mulVecW D (constVec W δ))) (1 * U) := by
    rw [Nat.one_mul]
    refine fveceq_mono (frege_mulVecW_distribR hΓ hD (maxSz_mono (maxSz_constVec W _) hM)
      (maxSz_mono (maxSz_constVec W _) hM) hM) ?_
    have h1 : addSz W M ≤ barSz W M_base :=
      Nat.le_trans (addSz_le_mulSz W M) (Nat.le_trans (Nat.le_trans hM1_M2 hM2_base) (le_barSz W M_base).1)
    have h2 : 4 * (W + 16) ≤ (W + 16) ^ 12 :=
      Nat.le_trans (Nat.le_trans (by omega : 4 * (W + 16) ≤ 16 * (W + 16))
        (by simpa [Nat.pow_one] using bar_16_mul_pow W 1)) (bar_pow_le (by omega))
    exact Nat.le_trans (mul_ringStep_le_barStep h2 h1) hU_bar
  -- Combine Step A: `Z * P = D * 2 ^ S + D * δ`
  have hM_ZP : (mulVecW Z (constVec W P)).maxSz M2 := maxSz_mulVecW_simple hZ1 hP1
  have hM_DCP : (mulVecW D (mulVecW (constVec W C) (constVec W P))).maxSz M2 :=
    maxSz_mulVecW_simple hD1 (maxSz_mulVecW_simple (maxSz_mono (maxSz_constVec W C) hM)
      (maxSz_mono (maxSz_constVec W P) hM))
  have hM_Dsum : (mulVecW D (addVecW (constVec W (2 ^ S)) (constVec W δ))).maxSz M2 :=
    maxSz_mulVecW_simple hD1 (maxSz_mono (maxSz_addVecW_simple (maxSz_mono (maxSz_constVec W _) hM)
      (maxSz_mono (maxSz_constVec W _) hM)) (addSz_le_mulSz W M))
  have hM_LHS : (addVecW (mulVecW D (constVec W (2 ^ S))) (mulVecW D (constVec W δ))).maxSz M3 :=
    maxSz_addVecW_simple (maxSz_mono (maxSz_mulVecW_simple hD (maxSz_mono (maxSz_constVec W _) hM)) hM1_M2)
      (maxSz_mono (maxSz_mulVecW_simple hD (maxSz_mono (maxSz_constVec W _) hM)) hM1_M2)
  have hLHS_1 := fveceq_trans_u hΓ3 (maxSz_mono hM_ZP hM2_M3) (maxSz_mono hM_DCP hM2_M3)
    (maxSz_mono hM_Dsum hM2_M3) hV_M2 hZP_assoc hD_cong
  have hLHS_eq := fveceq_trans_u hΓ3 (maxSz_mono hM_ZP hM2_M3) (maxSz_mono hM_Dsum hM2_M3)
    hM_LHS hV_M2 hLHS_1 hD_dist
  -- Step B: `Z = Q * 2 ^ S + Rz`, so `Z * P = (Q * P) * 2 ^ S + Rz * P`
  have hZ_sh : FVecEq Γ Z (addVecW (shiftLVec Q S) Rz) (1 * U) := by
    rw [Nat.one_mul]
    have hsym := fveceq_symm (M := addSz W M1) (Nat.le_trans hΓ1 (le_addSz W M1).1)
      (maxSz_addVecW_simple (maxSz_shiftLVec hQ1 hM1_1 S) hRz1)
      (maxSz_mono hZ1 (le_addSz W M1).1) (frege_shift_add_lowBits hΓ1 hZ1 hM1_1 S)
    refine fveceq_mono hsym ?_
    have hcb : carryBound W M1 ≤ orderBound W M1 := by
      dsimp only [carryBound, orderBound]
      have h1 : W * (4 * M1 + 5) ≤ W * (8 * M1 + 18) := Nat.mul_le_mul_left W (by omega)
      have h2 : (W + 1) * (8 * M1 + 18) = W * (8 * M1 + 18) + (8 * M1 + 18) := by
        rw [Nat.add_mul W 1, Nat.one_mul]
      omega
    have hr1 : ruleCost7 (carryBound W M1) ≤ ringStep W (barSz W M_base) :=
      Nat.le_trans (ruleCost7_mono hcb)
        (ruleCost7_orderBound_le_ringStep (Nat.le_trans (Nat.le_trans hM1_M2 hM2_M3)
          (Nat.le_trans hM3_bar (le_addSz W _).1)))
    have hr2 : ruleCost (addSz W M1) ≤ ringStep W (barSz W M_base) :=
      ruleCost_le_ringStep (addSz_mono (Nat.le_trans hM1_M2 (Nat.le_trans hM2_base (le_barSz W M_base).1)))
    have hsum : (W + 2) * ruleCost7 (carryBound W M1) + ruleCost (addSz W M1) ≤
        (W + 3) * ringStep W (barSz W M_base) := by
      have heq : (W + 3) * ringStep W (barSz W M_base) =
          (W + 2) * ringStep W (barSz W M_base) + ringStep W (barSz W M_base) := by
        rw [show W + 3 = (W + 2) + 1 by omega, Nat.add_mul (W + 2) 1, Nat.one_mul]
      rw [heq]; exact Nat.add_le_add (Nat.mul_le_mul_left _ hr1) hr2
    have h1 : W + 3 ≤ (W + 16) ^ 12 :=
      Nat.le_trans (by omega : W + 3 ≤ W + 16)
        (by simpa [Nat.pow_one] using bar_pow_le (W := W) (show 1 ≤ 12 by omega))
    exact Nat.le_trans hsum (Nat.le_trans (mul_ringStep_le_barStep h1 (Nat.le_refl _)) hU_bar)
  have hQ_pow2 : FVecEq Γ (shiftLVec Q S) (mulVecW Q (constVec W (2 ^ S))) (1 * U) := by
    rw [Nat.one_mul]
    have hsym := fveceq_symm (M := M2) hΓ2 (maxSz_mono (maxSz_mulVecW_simple hQ1 h2S1) (Nat.le_refl _))
      (maxSz_mono (maxSz_shiftLVec hQ1 hM1_1 S) hM1_M2) (frege_mulVecW_pow2 hΓ1 hQ1 hM1_1 S)
    refine fveceq_mono hsym ?_
    have ha : ringStep W M1 ≤ ringStep W (barSz W M_base) :=
      ringStep_mono (Nat.le_trans (Nat.le_trans hM1_M2 hM2_M3) hM3_bar)
    have hb : ruleCost M2 ≤ ringStep W (barSz W M_base) :=
      ruleCost_le_ringStep (Nat.le_trans (Nat.le_trans hM2_M3 hM3_bar) (le_addSz W _).1)
    have h8 : 8 ≤ (W + 16) ^ 12 :=
      Nat.le_trans (by omega : 8 ≤ W + 16)
        (by simpa [Nat.pow_one] using bar_pow_le (W := W) (show 1 ≤ 12 by omega))
    have h71 : ∀ a b c : Nat, a ≤ c → b ≤ c → 7 * a + b ≤ 8 * c := fun _ _ _ _ _ => by omega
    exact Nat.le_trans (h71 _ _ _ ha hb) (Nat.le_trans (mul_ringStep_le_barStep h8 (Nat.le_refl _)) hU_bar)
  have hZ_sum_cong := frege_addVecW_cong_u hΓ2 (maxSz_mono (maxSz_shiftLVec hQ1 hM1_1 S) hM1_M2)
    (maxSz_mulVecW_simple hQ1 h2S1) (maxSz_mono hRz1 hM1_M2) (maxSz_mono hRz1 hM1_M2) hV_M2
    hQ_pow2 (fveceq_refl_u Rz hΓ2 (maxSz_mono hRz1 hM1_M2) hV_M2)
  have hZ_eq := fveceq_trans_u hΓ3 (maxSz_mono hZ1 (Nat.le_trans hM1_M2 hM2_M3))
    (maxSz_addVecW_simple (maxSz_mono (maxSz_shiftLVec hQ1 hM1_1 S) hM1_M2) (maxSz_mono hRz1 hM1_M2))
    (maxSz_addVecW_simple (maxSz_mulVecW_simple hQ1 h2S1) (maxSz_mono hRz1 hM1_M2))
    hV_M2 hZ_sh hZ_sum_cong
  have hM3_1 : 1 ≤ M3 := (le_addSz W M2).2
  have hZP_cong := frege_mulVecW_cong_u hΓ3 (maxSz_mono hZ1 (Nat.le_trans hM1_M2 hM2_M3))
    (maxSz_addVecW_simple (maxSz_mulVecW_simple hQ1 h2S1) (maxSz_mono hRz1 hM1_M2))
    (maxSz_mono hP1 (Nat.le_trans hM1_M2 hM2_M3)) (maxSz_mono hP1 (Nat.le_trans hM1_M2 hM2_M3))
    hM3_1 (Nat.le_trans (mulStep_le_barStep hM3_bar) hU_bar)
    hZ_eq (fveceq_refl_u (constVec W P) hΓ3 (maxSz_mono hP1 (Nat.le_trans hM1_M2 hM2_M3)) hV_M3)
  have hdistL : FVecEq Γ (mulVecW (addVecW (mulVecW Q (constVec W (2 ^ S))) Rz) (constVec W P))
      (addVecW (mulVecW (mulVecW Q (constVec W (2 ^ S))) (constVec W P)) (mulVecW Rz (constVec W P)))
      (1 * U) := by
    rw [Nat.one_mul]
    exact fveceq_mono (frege_mulVecW_distribL hΓ2 (maxSz_mulVecW_simple hQ1 h2S1)
      (maxSz_mono hRz1 hM1_M2) (maxSz_mono hP1 hM1_M2) hM2_1)
      (Nat.le_trans (barStep_mono hM2_base) hU_bar)
  -- Reassociate `(Q * 2 ^ S) * P = (Q * P) * 2 ^ S`
  have hQ2SP_1 : FVecEq Γ (mulVecW (mulVecW Q (constVec W (2 ^ S))) (constVec W P))
      (mulVecW Q (mulVecW (constVec W (2 ^ S)) (constVec W P))) (1 * U) := by
    rw [Nat.one_mul]
    refine fveceq_mono (frege_mulVecW_assoc hΓ1 hQ1 h2S1 hP1 hM1_1) ?_
    have hms : mulSz W (addSz W M1) ≤ barSz W M_base := by
      have h1 : addSz W M1 ≤ M2 := Nat.le_trans (addSz_le_mulSz W M1) (Nat.le_refl _)
      exact Nat.le_trans (mulSz_mono (Nat.le_trans h1 hM2_base))
        (Nat.le_trans (mulSz_mono (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1))
          (Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1))
    have hc : 16 * (W + 16) ^ 6 ≤ (W + 16) ^ 12 :=
      Nat.le_trans (bar_16_mul_pow W 6) (bar_pow_le (by omega))
    exact Nat.le_trans (mul_ringStep_le_barStep hc hms) hU_bar
  have h2SP_comm : FVecEq Γ (mulVecW (constVec W (2 ^ S)) (constVec W P))
      (mulVecW (constVec W P) (constVec W (2 ^ S))) (1 * U) := by
    rw [Nat.one_mul]
    exact fveceq_mono (frege_mulVecW_comm hΓ1 h2S1 hP1 hM1_1)
      (Nat.le_trans (ringStep_mono hM1_M2) hrU_M2)
  have hQ2SP_2 := frege_mulVecW_cong_u hΓ2 (maxSz_mono hQ1 hM1_M2) (maxSz_mono hQ1 hM1_M2)
    (maxSz_mulVecW_simple h2S1 hP1) (maxSz_mulVecW_simple hP1 h2S1) hM2_1 hmU_M2
    (fveceq_refl_u Q hΓ2 (maxSz_mono hQ1 hM1_M2) hV_M2) h2SP_comm
  have hQ2SP_3 : FVecEq Γ (mulVecW Q (mulVecW (constVec W P) (constVec W (2 ^ S))))
      (mulVecW (mulVecW Q (constVec W P)) (constVec W (2 ^ S))) (1 * U) := by
    rw [Nat.one_mul]
    have hsym := fveceq_symm (M := mulSz W M2) (Nat.le_trans hΓ2 (le_mulSz W M2).1)
      (maxSz_mulVecW_simple (maxSz_mulVecW_simple hQ1 hP1) (maxSz_mono h2S1 hM1_M2))
      (maxSz_mulVecW_simple (maxSz_mono hQ1 hM1_M2) (maxSz_mulVecW_simple hP1 h2S1))
      (frege_mulVecW_assoc hΓ1 hQ1 hP1 h2S1 hM1_1)
    refine fveceq_mono hsym ?_
    have hms : mulSz W (addSz W M1) ≤ barSz W M_base := by
      have h1 : addSz W M1 ≤ M2 := Nat.le_trans (addSz_le_mulSz W M1) (Nat.le_refl _)
      exact Nat.le_trans (mulSz_mono (Nat.le_trans h1 hM2_base))
        (Nat.le_trans (mulSz_mono (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1))
          (Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1))
    have hrc : ruleCost (mulSz W M2) ≤ ringStep W (barSz W M_base) :=
      ruleCost_le_ringStep (Nat.le_trans (mulSz_mono hM2_base)
        (Nat.le_trans (Nat.le_trans (mulSz_mono (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1))
          (Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1)) (le_addSz W _).1))
    have hc : 16 * (W + 16) ^ 6 + 1 ≤ (W + 16) ^ 12 := by
      have ha : 16 * (W + 16) ^ 6 ≤ (W + 16) ^ 7 := bar_16_mul_pow W 6
      have hb : 16 * (W + 16) ^ 7 ≤ (W + 16) ^ 8 := bar_16_mul_pow W 7
      have hpos : 1 ≤ (W + 16) ^ 7 := Nat.pow_pos (show 0 < W + 16 by omega)
      have hc2 : (W + 16) ^ 8 ≤ (W + 16) ^ 12 := bar_pow_le (by omega)
      omega
    have hsum : 16 * (W + 16) ^ 6 * ringStep W (mulSz W (addSz W M1)) + ruleCost (mulSz W M2) ≤
        (16 * (W + 16) ^ 6 + 1) * ringStep W (barSz W M_base) := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (ringStep_mono hms)) hrc
    exact Nat.le_trans hsum (Nat.le_trans (mul_ringStep_le_barStep hc (Nat.le_refl _)) hU_bar)
  let M4 := mulSz W M3
  have hM4_bar : M4 ≤ barSz W M_base := by
    dsimp only [M4, M3, barSz]
    exact mulSz_mono (Nat.le_trans (addSz_le_mulSz W M2)
      (mulSz_mono (Nat.le_trans hM2_base
        (Nat.le_trans (le_addSz W _).1 (Nat.le_trans (le_addSz W _).1 (le_mulSz W _).1)))))
  have hΓ4 : Γ.bSize ≤ M4 := Nat.le_trans hΓ3 (le_mulSz W M3).1
  have hV4 : vecStep W M4 ≤ U :=
    Nat.le_trans (vecStep_le_barStep (Nat.le_trans hM4_bar (le_addSz W _).1)) hU_bar
  have hΓ4a : Γ.bSize ≤ addSz W M4 := Nat.le_trans hΓ4 (le_addSz W M4).1
  have hM2_M4 : M2 ≤ M4 := Nat.le_trans hM2_M3 (le_mulSz W M3).1
  have hM_Q2SP : (mulVecW (mulVecW Q (constVec W (2 ^ S))) (constVec W P)).maxSz M4 :=
    maxSz_mono (maxSz_mulVecW_simple (maxSz_mulVecW_simple hQ1 h2S1) (maxSz_mono hP1 hM1_M2))
      (mulSz_mono hM2_M3)
  have hM_Q_2SP : (mulVecW Q (mulVecW (constVec W (2 ^ S)) (constVec W P))).maxSz M4 :=
    maxSz_mono (maxSz_mulVecW_simple (maxSz_mono hQ1 hM1_M2) (maxSz_mulVecW_simple h2S1 hP1))
      (mulSz_mono hM2_M3)
  have hM_Q_P2S : (mulVecW Q (mulVecW (constVec W P) (constVec W (2 ^ S)))).maxSz M4 :=
    maxSz_mono (maxSz_mulVecW_simple (maxSz_mono hQ1 hM1_M2) (maxSz_mulVecW_simple hP1 h2S1))
      (mulSz_mono hM2_M3)
  have hM_QP2S : (mulVecW (mulVecW Q (constVec W P)) (constVec W (2 ^ S))).maxSz M4 :=
    maxSz_mono (maxSz_mulVecW_simple (maxSz_mulVecW_simple hQ1 hP1) (maxSz_mono h2S1 hM1_M2))
      (mulSz_mono hM2_M3)
  have hM_RzP : (mulVecW Rz (constVec W P)).maxSz M4 :=
    maxSz_mono (maxSz_mulVecW_simple hRz1 hP1) hM2_M4
  have hQ2SP_12 := fveceq_trans_u hΓ4a (maxSz_mono hM_Q2SP (le_addSz W M4).1)
    (maxSz_mono hM_Q_2SP (le_addSz W M4).1) (maxSz_mono hM_Q_P2S (le_addSz W M4).1)
    hV4 hQ2SP_1 hQ2SP_2
  have hQ2SP_all := fveceq_trans_u hΓ4a (maxSz_mono hM_Q2SP (le_addSz W M4).1)
    (maxSz_mono hM_Q_P2S (le_addSz W M4).1) (maxSz_mono hM_QP2S (le_addSz W M4).1)
    hV4 hQ2SP_12 hQ2SP_3
  have hRHS_cong := frege_addVecW_cong_u hΓ4 hM_Q2SP hM_QP2S hM_RzP hM_RzP hV4
    hQ2SP_all (fveceq_refl_u (mulVecW Rz (constVec W P)) hΓ4 hM_RzP hV4)
  have hM_ZsumP : (mulVecW (addVecW (mulVecW Q (constVec W (2 ^ S))) Rz) (constVec W P)).maxSz M4 :=
    maxSz_mulVecW_simple (maxSz_addVecW_simple (maxSz_mulVecW_simple hQ1 h2S1) (maxSz_mono hRz1 hM1_M2))
      (maxSz_mono hP1 (Nat.le_trans hM1_M2 hM2_M3))
  have hRHS_1 := fveceq_trans_u hΓ4a (maxSz_mono hM_ZP (Nat.le_trans hM2_M4 (le_addSz W M4).1))
    (maxSz_mono hM_ZsumP (le_addSz W M4).1) (maxSz_addVecW_simple hM_Q2SP hM_RzP)
    hV4 hZP_cong hdistL
  have hRHS_eq := fveceq_trans_u hΓ4a (maxSz_mono hM_ZP (Nat.le_trans hM2_M4 (le_addSz W M4).1))
    (maxSz_addVecW_simple hM_Q2SP hM_RzP) (maxSz_addVecW_simple hM_QP2S hM_RzP)
    hV4 hRHS_1 hRHS_cong
  have hLHS_sym := fveceq_symm_u hΓ4a (maxSz_mono hM_ZP (Nat.le_trans hM2_M4 (le_addSz W M4).1))
    (maxSz_mono hM_LHS (Nat.le_trans (le_mulSz W M3).1 (le_addSz W M4).1)) hV4 hLHS_eq
  have hfin := fveceq_trans_u hΓ4a
    (maxSz_mono hM_LHS (Nat.le_trans (le_mulSz W M3).1 (le_addSz W M4).1))
    (maxSz_mono hM_ZP (Nat.le_trans hM2_M4 (le_addSz W M4).1))
    (maxSz_addVecW_simple hM_QP2S hM_RzP) hV4 hLHS_sym hRHS_eq
  refine fveceq_mono hfin (Nat.mul_le_mul_right U ?_)
  -- Bound the explicit polynomial coefficient by `20 * (W + 16) ^ 4`.
  let p := W + 16
  have hp16 : 16 ≤ p := by dsimp only [p]; omega
  have hp2 : p * p = p ^ 2 := (Nat.pow_two p).symm
  have hp3 : p * p ^ 2 = p ^ 3 := by rw [show (3 : Nat) = 2 + 1 from rfl, Nat.pow_succ p 2, Nat.mul_comm]
  have hp4 : p * p ^ 3 = p ^ 4 := by rw [show (4 : Nat) = 3 + 1 from rfl, Nat.pow_succ p 3, Nat.mul_comm]
  have h16p : 16 * p ≤ p ^ 2 := by rw [← hp2]; exact Nat.mul_le_mul_right p hp16
  have h16p2 : 16 * p ^ 2 ≤ p ^ 3 := by rw [← hp3]; exact Nat.mul_le_mul_right (p ^ 2) hp16
  have h16p3 : 16 * p ^ 3 ≤ p ^ 4 := by rw [← hp4]; exact Nat.mul_le_mul_right (p ^ 3) hp16
  have ha : (W + 4) * (W + 12) ^ 2 ≤ p ^ 3 := by
    have hsq : (W + 12) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by dsimp only [p]; omega) 2
    rw [← hp3]; exact Nat.mul_le_mul (by dsimp only [p]; omega) hsq
  have hb : (W + 12) * (1 + 1) + 1 + 1 ≤ 3 * p := by dsimp only [p]; omega
  have hc1 : (W + 4) * (W + 12) ^ 2 * (1 + (1 + 1 + 1)) + 1 ≤ 5 * p ^ 3 := by
    have := Nat.mul_le_mul_right 4 ha; omega
  have hc2 : (W + 4) * (W + 12) ^ 2 * (1 + ((W + 12) * (1 + 1) + 1) + 1 + 1) ≤ 4 * p ^ 4 := by
    have hinner : 1 + ((W + 12) * (1 + 1) + 1) + 1 + 1 ≤ 4 * p := by dsimp only [p]; omega
    have hmul := Nat.mul_le_mul ha hinner
    rw [Nat.mul_left_comm (p ^ 3) 4 p, Nat.mul_comm (p ^ 3) p, hp4] at hmul; exact hmul
  have hc3 : (W + 12) * (1 + ((W + 4) * (W + 12) ^ 2 * (1 + 1) + 1) + 1 + 1 + 1 + 1) ≤ 3 * p ^ 4 := by
    have hinner : 1 + ((W + 4) * (W + 12) ^ 2 * (1 + 1) + 1) + 1 + 1 + 1 + 1 ≤ 3 * p ^ 3 := by
      have := Nat.mul_le_mul_right 2 ha; omega
    have hmul := Nat.mul_le_mul (show W + 12 ≤ p by dsimp only [p]; omega) hinner
    rw [Nat.mul_left_comm p 3 (p ^ 3), hp4] at hmul; exact hmul
  have hfin_c : ∀ x y z : Nat, x ≤ 5 * p ^ 3 → y ≤ 4 * p ^ 4 → z ≤ 3 * p ^ 4 →
      16 * p ^ 3 ≤ p ^ 4 → 16 * p ^ 2 ≤ p ^ 3 → 16 * p ≤ p ^ 2 → 16 ≤ p →
      1 + x + 1 + 1 + 1 + 1 + (y + 1 + 1 + 1 + (z + 1) + 1) + 1 ≤ 20 * p ^ 4 := by
    intro _ _ _ _ _ _ _ _ _ _; omega
  exact hfin_c _ _ _ hc1 hc2 hc3 h16p3 h16p2 h16p hp16

/-- Helper: `(A + B) + C = (A + C) + B` in Frege at uniform cost `(W + 16) ^ 2 * U`. -/
private theorem frege_add_rcomm_u {W M U : Nat} {Γ : BForm} {A B C : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M)
    (hV : vecStep W (addSz W M) ≤ U) :
    FVecEq Γ (addVecW (addVecW A B) C) (addVecW (addVecW A C) B) ((W + 16) ^ 2 * U) := by
  let M1 := addSz W M
  have hM_M1 : M ≤ M1 := (le_addSz W M).1
  have hV0 : vecStep W M ≤ U := Nat.le_trans (vecStep_mono hM_M1) hV
  have hΓ1 : Γ.bSize ≤ M1 := Nat.le_trans hΓ hM_M1
  have hΓ2 : Γ.bSize ≤ addSz W M1 := Nat.le_trans hΓ1 (le_addSz W M1).1
  have h1 := frege_addVecW_assoc_u hΓ hA hB hC hV0
  have h2 := frege_addVecW_cong_u hΓ1 (maxSz_mono hA hM_M1) (maxSz_mono hA hM_M1)
    (maxSz_addVecW_simple hB hC) (maxSz_addVecW_simple hC hB) hV
    (fveceq_refl_u A hΓ1 (maxSz_mono hA hM_M1) hV) (frege_addVecW_comm_u hΓ hB hC hV0)
  have h3 := fveceq_symm_u hΓ2
    (maxSz_addVecW_simple (maxSz_addVecW_simple hA hC) (maxSz_mono hB hM_M1))
    (maxSz_addVecW_simple (maxSz_mono hA hM_M1) (maxSz_addVecW_simple hC hB)) hV
    (frege_addVecW_assoc_u hΓ hA hC hB hV0)
  have h12 := fveceq_trans_u hΓ2
    (maxSz_addVecW_simple (maxSz_addVecW_simple hA hB) (maxSz_mono hC hM_M1))
    (maxSz_addVecW_simple (maxSz_mono hA hM_M1) (maxSz_addVecW_simple hB hC))
    (maxSz_addVecW_simple (maxSz_mono hA hM_M1) (maxSz_addVecW_simple hC hB)) hV h1 h2
  have h123 := fveceq_trans_u hΓ2
    (maxSz_addVecW_simple (maxSz_addVecW_simple hA hB) (maxSz_mono hC hM_M1))
    (maxSz_addVecW_simple (maxSz_mono hA hM_M1) (maxSz_addVecW_simple hC hB))
    (maxSz_addVecW_simple (maxSz_addVecW_simple hA hC) (maxSz_mono hB hM_M1)) hV h12 h3
  refine fveceq_mono h123 (Nat.mul_le_mul_right U ?_)
  have h16 : 16 * (W + 16) ≤ (W + 16) ^ 2 := by simpa [Nat.pow_one] using bar_16_mul_pow W 1
  omega

/-- Helper: `ZeroAbove Γ (divConst W K P D) (K + 1)` in `4 * (W + 16) ^ 4 * divConstUnit W M S₀`. -/
private theorem frege_divConst_zeroAbove_Q {W M S₀ K P : Nat} {Γ : BForm} {D : BVec W}
    (hΓ : Γ.bSize ≤ M) (hD : D.maxSz M) (hM : 1 ≤ M) (hP : 1 ≤ P)
    (hzD : ZeroAbove Γ D K S₀) :
    ZeroAbove Γ (divConst W K P D) (K + 1) (4 * (W + 16) ^ 4 * divConstUnit W M S₀) := by
  let S := 2 * K + 1
  let C := divConstMul K P
  let U := divConstUnit W M S₀
  let M1 := mulSz W M
  let M2 := mulSz W M1
  let M_base := addSz W (addSz W M2)
  have hM_base : M ≤ M_base :=
    Nat.le_trans (le_mulSz W M).1 (Nat.le_trans (le_mulSz W M1).1
      (Nat.le_trans (le_addSz W M2).1 (le_addSz W _).1))
  have hbase_top : M_base ≤ barSz W M2 := by
    dsimp only [M_base, barSz]
    exact Nat.le_trans (le_mulSz W _).1 (Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1)
  have hU_bar : barStep W M_base ≤ U := Nat.le_trans (barStep_mono hbase_top) (Nat.le_add_left _ S₀)
  have hS0U : S₀ ≤ U := Nat.le_add_right S₀ _
  have hC_lt : C < 2 ^ (2 * K + 2) :=
    Nat.lt_of_le_of_lt (divConstMul_spec (K := K) hP).2.2 (two_pow_lt_two_pow (by omega))
  have hzC : ZeroAbove Γ (constVec W C) (2 * K + 2) (1 * U) := by
    rw [Nat.one_mul]
    exact zeroAbove_mono (zeroAbove_constVec hΓ C (2 * K + 2) hC_lt) (Nat.le_refl _)
      (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (Nat.le_trans hM_base (le_barSz W M_base).1)
        (le_addSz W _).1)) hU_bar)
  have hzD1 : ZeroAbove Γ D K (1 * U) := by rw [Nat.one_mul]; exact zeroAbove_mono hzD (Nat.le_refl K) hS0U
  have hzZ := zeroAbove_mulVecW_u hΓ hD (maxSz_mono (maxSz_constVec W C) hM) hM
    (Nat.le_trans (barStep_mono hM_base) hU_bar) hzD1 hzC
  have hsh := zeroAbove_shiftRightVec hΓ hzZ S
  have hcut : K + (2 * K + 2) - S = K + 1 := by dsimp only [S]; omega
  rw [hcut] at hsh
  refine zeroAbove_mono hsh (Nat.le_refl _) ?_
  have hrc : ruleCost M ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (Nat.le_trans hM_base (le_barSz W M_base).1)
      (le_addSz W _).1)) hU_bar
  have h1 : ((W + 16) ^ 4 * (1 + 1) + 1) * U + ruleCost M ≤ ((W + 16) ^ 4 * 2 + 2) * U := by
    have heq : ((W + 16) ^ 4 * 2 + 2) * U = ((W + 16) ^ 4 * (1 + 1) + 1) * U + U := by
      rw [show (W + 16) ^ 4 * 2 + 2 = ((W + 16) ^ 4 * (1 + 1) + 1) + 1 by omega,
          Nat.add_mul _ 1 U, Nat.one_mul]
    rw [heq]; exact Nat.add_le_add_left hrc _
  have h2 : (W + 16) ^ 4 * 2 + 2 ≤ 4 * (W + 16) ^ 4 := by
    have hpos : 1 ≤ (W + 16) ^ 4 := Nat.pow_pos (show 0 < W + 16 by omega); omega
  exact Nat.le_trans h1 (Nat.mul_le_mul_right U h2)

/-- Helper: `M + orderBound W M + 1 ≤ addSz W M`. -/
private theorem bar_m_add_orderBound_le_addSz (W M : Nat) :
    M + orderBound W M + 1 ≤ addSz W M := by
  dsimp only [orderBound, addSz]
  have h1 : (W + 1) * (8 * M + 18) ≤ (W + 2) * (8 * M + 18) := Nat.mul_le_mul_right _ (by omega)
  have h2 : (W + 2) * (8 * M + 18) ≤ 10 * (W + 2) * (M + 2) := by
    rw [Nat.mul_assoc 10, Nat.mul_left_comm 10 (W + 2) (M + 2)]
    exact Nat.mul_le_mul_left (W + 2) (by omega)
  have h3 : 2 * (M + 2) ≤ (W + 2) * (M + 2) := Nat.mul_le_mul_right _ (by omega)
  have h4 : 16 * (W + 2) * (M + 2) = 10 * (W + 2) * (M + 2) + 6 * ((W + 2) * (M + 2)) := by
    rw [Nat.mul_assoc 16, Nat.mul_assoc 10, ← Nat.add_mul 10 6]
  omega

/-- Helper: `addSz W (addSz W (mulSz W (mulSz W (addSz W (addSz W X))))) ≤ barSz W X`. -/
private theorem addSz2_mulSz2_le_barSz (W X : Nat) :
    addSz W (addSz W (mulSz W (mulSz W (addSz W (addSz W X))))) ≤ barSz W X := by
  dsimp only [barSz]
  exact Nat.le_trans (le_addSz W _).1 (addSz3_le_mulSz W _)

/-- Helper: algebraic cancellation step for `frege_divConst_not_lt` at opaque ceiling `Mtop` and unit `U`. -/
private theorem frege_divConst_cancel_eq {W Mtop U : Nat} {Γ' : BForm} {D QP E Rz c2S cδ cP : BVec W}
    (hΓ' : Γ'.bSize ≤ Mtop) (hMtop_1 : 1 ≤ Mtop) (hU_top : barStep W Mtop ≤ U)
    (hDt : D.maxSz Mtop) (hQPt : QP.maxSz Mtop) (hEt : E.maxSz Mtop)
    (h2St : c2S.maxSz Mtop) (hRzP_t : (mulVecW Rz cP).maxSz Mtop)
    (h1E_t : (addVecW (constVec W 1) E).maxSz Mtop)
    (hD_1E_t : (addVecW D (addVecW (constVec W 1) E)).maxSz Mtop)
    (hD2S_t : (mulVecW D c2S).maxSz Mtop) (hDδ_t : (mulVecW D cδ).maxSz Mtop)
    (hQP2S_t : (mulVecW QP c2S).maxSz Mtop) (hE2S_t : (mulVecW E c2S).maxSz Mtop)
    (h1_2S_t : (mulVecW (constVec W 1) c2S).maxSz Mtop)
    (h1E_2S_t : (mulVecW (addVecW (constVec W 1) E) c2S).maxSz Mtop)
    (hD_1E_2S_t : (mulVecW (addVecW D (addVecW (constVec W 1) E)) c2S).maxSz Mtop)
    (h2S_E2S_t : (addVecW c2S (mulVecW E c2S)).maxSz Mtop)
    (h12S_E2S_t : (addVecW (mulVecW (constVec W 1) c2S) (mulVecW E c2S)).maxSz Mtop)
    (hD2S_2SE2S_t : (addVecW (mulVecW D c2S) (addVecW c2S (mulVecW E c2S))).maxSz Mtop)
    (h2SE2S_RzP_t : (addVecW (addVecW c2S (mulVecW E c2S)) (mulVecW Rz cP)).maxSz Mtop)
    (hRest_t : (addVecW c2S (addVecW (mulVecW E c2S) (mulVecW Rz cP))).maxSz Mtop)
    (hKeyL_t : (addVecW (mulVecW D c2S) (mulVecW D cδ)).maxSz Mtop)
    (hKeyR_t : (addVecW (mulVecW QP c2S) (mulVecW Rz cP)).maxSz Mtop)
    (hQP_eq : FVecEq Γ' QP (addVecW D (addVecW (constVec W 1) E)) ((W + 16) ^ 14 * U))
    (hKey' : FVecEq Γ' (addVecW (mulVecW D c2S) (mulVecW D cδ))
      (addVecW (mulVecW QP c2S) (mulVecW Rz cP)) ((20 * (W + 16) ^ 4 + 1) * U)) :
    FVecEq Γ' (mulVecW D cδ)
      (addVecW c2S (addVecW (mulVecW E c2S) (mulVecW Rz cP))) ((W + 16) ^ 20 * U) := by
  have h1t : (constVec W 1).maxSz Mtop := maxSz_mono (maxSz_constVec W 1) hMtop_1
  have hVtop : vecStep W Mtop ≤ U :=
    Nat.le_trans (vecStep_le_barStep (Nat.le_trans (le_barSz W Mtop).1 (le_addSz W _).1)) hU_top
  have hS1 := fveceq_mul_cong_top hΓ' hQPt hD_1E_t h2St h2St hMtop_1 hU_top
    hQP_eq (fveceq_refl_top c2S hΓ' h2St hU_top)
  have hS2 := fveceq_distribL_top hΓ' hDt h1E_t h2St hMtop_1 hU_top
  have hS3a := fveceq_distribL_top hΓ' h1t hEt h2St hMtop_1 hU_top
  have hS3b := fveceq_add_cong_top hΓ' h1_2S_t h2St hE2S_t hE2S_t hU_top
    (fveceq_mul_oneL_top hΓ' h2St hMtop_1 hU_top) (fveceq_refl_top _ hΓ' hE2S_t hU_top)
  have hS3 := fveceq_trans_top hΓ' h1E_2S_t h12S_E2S_t h2S_E2S_t hU_top hS3a hS3b
  have hS4 := fveceq_add_cong_top hΓ' hD2S_t hD2S_t h1E_2S_t h2S_E2S_t hU_top
    (fveceq_refl_top _ hΓ' hD2S_t hU_top) hS3
  have hM_D2S_1E2S := maxSz_addVecW_simple hD2S_t h1E_2S_t
  have hS12 := fveceq_trans_u (M := Mtop) (Nat.le_trans hΓ' (le_addSz W Mtop).1)
    (maxSz_mono hQP2S_t (le_addSz W Mtop).1) (maxSz_mono hD_1E_2S_t (le_addSz W Mtop).1)
    hM_D2S_1E2S hVtop hS1 hS2
  have hQP2S_exp := fveceq_trans_u (M := Mtop) (Nat.le_trans hΓ' (le_addSz W Mtop).1)
    (maxSz_mono hQP2S_t (le_addSz W Mtop).1) hM_D2S_1E2S
    (maxSz_mono hD2S_2SE2S_t (le_addSz W Mtop).1) hVtop hS12 hS4
  have hRHS_sub := fveceq_add_cong_top hΓ' hQP2S_t hD2S_2SE2S_t hRzP_t hRzP_t hU_top
    hQP2S_exp (fveceq_refl_top _ hΓ' hRzP_t hU_top)
  have hA1 := fveceq_add_assoc_top hΓ' hD2S_t h2S_E2S_t hRzP_t hU_top
  have hA2 := fveceq_add_cong_top hΓ' hD2S_t hD2S_t h2SE2S_RzP_t hRest_t hU_top
    (fveceq_refl_top _ hΓ' hD2S_t hU_top) (fveceq_add_assoc_top hΓ' h2St hE2S_t hRzP_t hU_top)
  have hC1 := fveceq_trans_u (M := Mtop) (Nat.le_trans hΓ' (le_addSz W Mtop).1)
    (maxSz_mono hKeyL_t (le_addSz W Mtop).1) (maxSz_mono hKeyR_t (le_addSz W Mtop).1)
    (maxSz_addVecW_simple hD2S_2SE2S_t hRzP_t) hVtop hKey' hRHS_sub
  have hC2 := fveceq_trans_u (M := Mtop) (Nat.le_trans hΓ' (le_addSz W Mtop).1)
    (maxSz_mono hKeyL_t (le_addSz W Mtop).1) (maxSz_addVecW_simple hD2S_2SE2S_t hRzP_t)
    (maxSz_addVecW_simple hD2S_t h2SE2S_RzP_t) hVtop hC1 hA1
  have hC3 := fveceq_trans_u (M := Mtop) (Nat.le_trans hΓ' (le_addSz W Mtop).1)
    (maxSz_mono hKeyL_t (le_addSz W Mtop).1) (maxSz_addVecW_simple hD2S_t h2SE2S_RzP_t)
    (maxSz_addVecW_simple hD2S_t hRest_t) hVtop hC2 hA2
  have hCan := fveceq_cancelL_top hΓ' hDδ_t hRest_t hD2S_t hU_top hC3
  refine fveceq_mono hCan (Nat.mul_le_mul_right U ?_)
  let p := W + 16
  have hp16 : 16 ≤ p := by dsimp only [p]; omega
  have hmul_pow : ∀ a b, p ^ a * p ^ b = p ^ (a + b) := fun a b => (Nat.pow_add p a b).symm
  have hle1 : (p ^ 3 * (p ^ 14 + 1) + 1) + 1 + 1 + ((p * (1 + ((1 + (p * (1 + 1) + 1) + 1))) + 1)) + 1 ≤
      2 * p ^ 17 := by
    have hc : p ^ 3 * (p ^ 14 + 1) = p ^ 17 + p ^ 3 := by rw [Nat.mul_add, Nat.mul_one, hmul_pow 3 14]
    have hd : p * (1 + (1 + (p * (1 + 1) + 1) + 1)) ≤ 4 * p ^ 2 := by
      have h1 : 1 + (1 + (p * (1 + 1) + 1) + 1) ≤ 4 * p := by omega
      have h2 := Nat.mul_le_mul_left p h1
      rw [Nat.mul_left_comm p 4 p, ← Nat.pow_two p] at h2; exact h2
    have h3_17 : 16 * p ^ 3 ≤ p ^ 17 := Nat.le_trans (bar_16_mul_pow W 3) (bar_pow_le (by omega))
    have h2_17 : 16 * p ^ 2 ≤ p ^ 17 := Nat.le_trans (bar_16_mul_pow W 2) (bar_pow_le (by omega))
    have hpos17 : 16 ≤ p ^ 17 :=
      Nat.le_trans hp16 (by simpa [Nat.pow_one] using bar_pow_le (W := W) (show 1 ≤ 17 by omega))
    omega
  have hle2 : p * (2 * p ^ 17 + 1) + 1 ≤ 3 * p ^ 18 := by
    have h1 : p * (2 * p ^ 17 + 1) = 2 * p ^ 18 + p := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm p 2, show (18 : Nat) = 17 + 1 from rfl,
          Nat.pow_succ p 17, Nat.mul_comm (p ^ 17) p]
    have h1_18 : 16 * p ≤ p ^ 18 :=
      Nat.le_trans (by simpa [Nat.pow_one] using bar_16_mul_pow W 1) (bar_pow_le (by omega))
    omega
  have hle3 : (20 * p ^ 4 + 1) + (3 * p ^ 18) + 1 + 1 + 1 + (p * (1 + 1) + 1) + 1 + 1 ≤ 4 * p ^ 18 := by
    have h4_18 : 20 * p ^ 4 ≤ 2 * p ^ 5 := by
      have h16 : 16 * p ^ 4 ≤ p ^ 5 := bar_16_mul_pow W 4
      omega
    have h5_18 : 16 * p ^ 5 ≤ p ^ 18 := Nat.le_trans (bar_16_mul_pow W 5) (bar_pow_le (by omega))
    have h1_18 : 16 * p ≤ p ^ 18 :=
      Nat.le_trans (by simpa [Nat.pow_one] using bar_16_mul_pow W 1) (bar_pow_le (by omega))
    omega
  have hle4 : p * (4 * p ^ 18 + 1) ≤ p ^ 20 := by
    have h1 : 4 * p ^ 18 + 1 ≤ 5 * p ^ 18 := by have := Nat.pow_pos (show 0 < p by omega) (n := 18); omega
    have h2 : p * (4 * p ^ 18 + 1) ≤ 5 * p ^ 19 := by
      have hp19 : p * p ^ 18 = p ^ 19 := by rw [show (19 : Nat) = 18 + 1 from rfl, Nat.pow_succ p 18, Nat.mul_comm]
      have ha := Nat.mul_le_mul_left p h1
      rw [Nat.mul_left_comm p 5, hp19] at ha; exact ha
    exact Nat.le_trans h2 (Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 5 ≤ 16)) (bar_16_mul_pow W 19))
  have hstep : 20 * p ^ 4 + 1 + (p * (((p ^ 3 * (p ^ 14 + 1) + 1) + 1 + 1 +
        (p * (1 + (1 + (p * (1 + 1) + 1) + 1)) + 1) + 1) + 1) + 1) + 1 + 1 + 1 +
        (p * (1 + 1) + 1) + 1 ≤ 4 * p ^ 18 := by
    have ha1 : p * (((p ^ 3 * (p ^ 14 + 1) + 1) + 1 + 1 +
        (p * (1 + (1 + (p * (1 + 1) + 1) + 1)) + 1) + 1) + 1) + 1 ≤ 3 * p ^ 18 :=
      Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left p (Nat.add_le_add_right hle1 1)) 1) hle2
    omega
  exact Nat.le_trans (Nat.mul_le_mul_left p (Nat.add_le_add_right hstep 1)) hle4

/-- Helper: `Γ ⊢ ¬ ltVec D (mulVecW (divConst W K P D) (constVec W P))` (zero underflow). -/
private theorem frege_divConst_not_lt {W M S₀ K P : Nat} {Γ : BForm} {D : BVec W}
    (hΓ : Γ.bSize ≤ M) (hD : D.maxSz M) (hM : 1 ≤ M) (hP : 1 ≤ P) (hPK : P < 2 ^ K)
    (hKW : 4 * K + 8 ≤ W) (hzD : ZeroAbove Γ D K S₀) :
    FDerives Γ (.neg (ltVec D (mulVecW (divConst W K P D) (constVec W P))))
      ((W + 16) ^ 24 * divConstUnit W M S₀) := by
  let S := 2 * K + 1
  let C := divConstMul K P
  let δ := C * P - 2 ^ S
  let Z := mulVecW D (constVec W C)
  let Q := divConst W K P D
  let Rz := lowBitsVec Z S
  let QP := mulVecW Q (constVec W P)
  let U := divConstUnit W M S₀
  let M1 := mulSz W M
  let M2 := mulSz W M1
  let M3 := addSz W M2
  let Msub := mulSz W (addSz W (addSz W M2))
  let Mtop := barSz W M2
  have hCspec := divConstMul_spec (K := K) hP
  have hδ_K : δ < 2 ^ K := by
    have h2 := hCspec.2.1; change divConstMul K P * P - 2 ^ (2 * K + 1) < 2 ^ K; omega
  have hM_M1 : M ≤ M1 := (le_mulSz W M).1
  have hM1_M2 : M1 ≤ M2 := (le_mulSz W M1).1
  have hM2_M3 : M2 ≤ M3 := (le_addSz W M2).1
  have hM3_sub : M3 ≤ Msub := Nat.le_trans (le_addSz W M3).1 (le_mulSz W _).1
  have hsub_mul_a2 : addSz W (addSz W (mulSz W Msub)) ≤ Mtop := addSz2_mulSz2_le_barSz W M2
  have hsub_mul_a1 : addSz W (mulSz W Msub) ≤ Mtop := Nat.le_trans (le_addSz W _).1 hsub_mul_a2
  have hsub_mul : mulSz W Msub ≤ Mtop := Nat.le_trans (le_addSz W _).1 hsub_mul_a1
  have hsub_top : Msub ≤ Mtop := Nat.le_trans (le_mulSz W Msub).1 hsub_mul
  have hM3_top : M3 ≤ Mtop := Nat.le_trans hM3_sub hsub_top
  have hM2_top : M2 ≤ Mtop := Nat.le_trans hM2_M3 hM3_top
  have hM_top : M ≤ Mtop := Nat.le_trans (Nat.le_trans hM_M1 hM1_M2) hM2_top
  have hU_top : barStep W Mtop ≤ U := Nat.le_add_left _ S₀
  have hS0U : S₀ ≤ U := Nat.le_add_right S₀ _
  have hM1_1 : 1 ≤ M1 := (le_mulSz W M).2.2
  have hM2_1 : 1 ≤ M2 := (le_mulSz W M1).2.2
  have hM3_1 : 1 ≤ M3 := (le_addSz W M2).2
  have hMsub_1 : 1 ≤ Msub := (le_mulSz W _).2.2
  have hMtop_1 : 1 ≤ Mtop := (le_barSz W M2).2
  have hD1 : D.maxSz M1 := maxSz_mono hD hM_M1
  have hD2 : D.maxSz M2 := maxSz_mono hD1 hM1_M2
  have hD3 : D.maxSz M3 := maxSz_mono hD2 hM2_M3
  have hDt : D.maxSz Mtop := maxSz_mono hD3 hM3_top
  have hZ1 : Z.maxSz M1 := maxSz_mulVecW_simple hD (maxSz_mono (maxSz_constVec W C) hM)
  have hQ1 : Q.maxSz M1 := maxSz_divConst hD hM K P
  have hRz1 : Rz.maxSz M1 := maxSz_lowBitsVec hZ1 hM1_1 S
  have hP1 : (constVec W P).maxSz M1 := maxSz_mono (maxSz_constVec W P) hM1_1
  have hQP2 : QP.maxSz M2 := maxSz_mulVecW_simple hQ1 hP1
  have hQP3 : QP.maxSz M3 := maxSz_mono hQP2 hM2_M3
  have hQPt : QP.maxSz Mtop := maxSz_mono hQP3 hM3_top
  have h2St : (constVec W (2 ^ S)).maxSz Mtop := maxSz_mono (maxSz_constVec W (2 ^ S)) hMtop_1
  have hδt : (constVec W δ).maxSz Mtop := maxSz_mono (maxSz_constVec W δ) hMtop_1
  let χ := ltVec D QP
  let Γ' := BForm.and Γ χ
  have hχ_sz : χ.bSize ≤ orderBound W M2 :=
    Nat.le_trans (bSize_ltVec_le hD2 hQP2) (by
      dsimp only [orderBound]
      have := Nat.mul_le_mul (show W ≤ W + 1 by omega) (show 6 * M2 + 9 ≤ 8 * M2 + 18 by omega); omega)
  have hχ_M3 : χ.bSize ≤ M3 := Nat.le_trans hχ_sz (orderBound_bounds W M2).2.2
  have hΓ'_M3 : Γ'.bSize ≤ M3 := by
    have h1 := bar_m_add_orderBound_le_addSz W M2
    have hΓ2 : Γ.bSize ≤ M2 := Nat.le_trans hΓ (Nat.le_trans hM_M1 hM1_M2)
    dsimp only [Γ', M3, BForm.bSize]; omega
  have hΓ'_top : Γ'.bSize ≤ Mtop := Nat.le_trans hΓ'_M3 hM3_top
  have hU_M3a : barStep W (addSz W M3) ≤ U :=
    Nat.le_trans (barStep_mono (Nat.le_trans (le_mulSz W _).1 hsub_top)) hU_top
  have hzD' : ZeroAbove Γ' D K (2 * U) :=
    zeroAbove_mono (zeroAbove_weaken_andL (M := M3) (Nat.le_trans hΓ (Nat.le_trans hM_M1 (Nat.le_trans hM1_M2 hM2_M3)))
      hχ_M3 hD3 hU_M3a hzD) (Nat.le_refl K) (by rw [Nat.two_mul]; exact Nat.add_le_add_right hS0U U)
  have hzQ' : ZeroAbove Γ' Q (K + 1) (5 * (W + 16) ^ 4 * U) := by
    have hraw := zeroAbove_weaken_andL (M := M3) (Nat.le_trans hΓ (Nat.le_trans hM_M1 (Nat.le_trans hM1_M2 hM2_M3)))
      hχ_M3 (maxSz_mono hQ1 (Nat.le_trans hM1_M2 hM2_M3)) hU_M3a (frege_divConst_zeroAbove_Q hΓ hD hM hP hzD)
    refine zeroAbove_mono hraw (Nat.le_refl _) ?_
    have hpos : 1 ≤ (W + 16) ^ 4 := Nat.pow_pos (show 0 < W + 16 by omega)
    have heq : 5 * (W + 16) ^ 4 * U = 4 * (W + 16) ^ 4 * U + (W + 16) ^ 4 * U := by
      rw [show (5 : Nat) = 4 + 1 from rfl, Nat.add_mul 4 1, Nat.one_mul, Nat.add_mul _ _ U]
    rw [heq]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_left U hpos) _
  have hzP' : ZeroAbove Γ' (constVec W P) K (1 * U) := by
    rw [Nat.one_mul]
    exact zeroAbove_mono (zeroAbove_constVec hΓ'_top P K hPK) (Nat.le_refl K)
      (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W Mtop).1 (le_addSz W _).1)) hU_top)
  have hzQP' : ZeroAbove Γ' QP (2 * K + 1) (7 * (W + 16) ^ 8 * U) := by
    have hraw := zeroAbove_mulVecW_u hΓ'_top (maxSz_mono hQ1 (Nat.le_trans hM1_M2 hM2_top))
      (maxSz_mono hP1 (Nat.le_trans hM1_M2 hM2_top)) hMtop_1 hU_top hzQ' hzP'
    have hcut : (K + 1) + K = 2 * K + 1 := by omega
    rw [hcut] at hraw
    refine zeroAbove_mono hraw (Nat.le_refl _) (Nat.mul_le_mul_right U ?_)
    have hpos4 : 1 ≤ (W + 16) ^ 4 := Nat.pow_pos (show 0 < W + 16 by omega)
    have hpos8 : 1 ≤ (W + 16) ^ 8 := Nat.pow_pos (show 0 < W + 16 by omega)
    have hp8 : (W + 16) ^ 4 * (W + 16) ^ 4 = (W + 16) ^ 8 := (Nat.pow_add (W + 16) 4 4).symm
    have h1 : (W + 16) ^ 4 * (5 * (W + 16) ^ 4 + 1) ≤ 6 * (W + 16) ^ 8 := by
      have ha : 5 * (W + 16) ^ 4 + 1 ≤ 6 * (W + 16) ^ 4 := by omega
      have hb := Nat.mul_le_mul_left ((W + 16) ^ 4) ha
      rw [Nat.mul_left_comm ((W + 16) ^ 4) 6, hp8] at hb; exact hb
    omega
  have hlt' : FDerives Γ' χ (1 * U) := by
    rw [Nat.one_mul]
    refine (fderives_andER (fderives_id Γ')).mono ?_
    have hrc : ruleCost M3 ≤ U :=
      Nat.le_trans (ruleCost_le_barStep (Nat.le_trans hM3_top
        (Nat.le_trans (le_barSz W Mtop).1 (le_addSz W _).1))) hU_top
    dsimp only [ruleCost, BForm.bSize] at hrc hΓ'_M3 hχ_M3 ⊢; omega
  have hdec := frege_lt_decomp hΓ'_M3 hD3 hQP3 hM3_1 (by omega : 1 ≤ W) hzQP' hlt'
  let E := subVecW (subVecW QP D) (constVec W 1)
  have hdecU : 7 * (W + 16) ^ 8 * U + 1 * U + ringStep W (addSz W (addSz W M3)) ≤ 9 * (W + 16) ^ 8 * U := by
    have hr : ringStep W (addSz W (addSz W M3)) ≤ U :=
      Nat.le_trans (ringStep_le_barStep (Nat.le_trans (addSz_mono (Nat.le_trans (le_mulSz W _).1 hsub_top))
        (Nat.le_trans (le_addSz W _).1 (Nat.le_trans (le_mulSz W _).1
          (Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1))))) hU_top
    have hpos8 : 1 ≤ (W + 16) ^ 8 := Nat.pow_pos (show 0 < W + 16 by omega)
    have h1 : 1 * U ≤ (W + 16) ^ 8 * U := Nat.mul_le_mul_right U hpos8
    have h2 : ringStep W (addSz W (addSz W M3)) ≤ (W + 16) ^ 8 * U :=
      Nat.le_trans hr (Nat.le_mul_of_pos_left U hpos8)
    have heq : 9 * (W + 16) ^ 8 * U = 7 * (W + 16) ^ 8 * U + (W + 16) ^ 8 * U + (W + 16) ^ 8 * U := by
      rw [show (9 : Nat) = 7 + 1 + 1 from rfl, Nat.add_mul 8 1, Nat.add_mul 7 1, Nat.one_mul,
          Nat.add_mul _ _ U, Nat.add_mul _ _ U]
    rw [heq]; exact Nat.add_le_add (Nat.add_le_add_left h1 _) h2
  have h900 : 100 * (W + 16) ^ 3 * (9 * (W + 16) ^ 8 * U) ≤ (W + 16) ^ 14 * U := by
    have h1 : 100 * (W + 16) ^ 3 * (9 * (W + 16) ^ 8) = 900 * (W + 16) ^ 11 := by
      have hp : (W + 16) ^ 3 * (W + 16) ^ 8 = (W + 16) ^ 11 := (Nat.pow_add (W + 16) 3 8).symm
      rw [← Nat.mul_assoc, Nat.mul_right_comm 100 ((W + 16) ^ 3) 9, Nat.mul_assoc (100 * 9), hp]
    have h2 : 900 * (W + 16) ^ 11 ≤ (W + 16) ^ 14 := by
      have ha := bar_16_mul_pow W 11; have hb := bar_16_mul_pow W 12; have hc := bar_16_mul_pow W 13
      have hle : 900 * (W + 16) ^ 11 ≤ 16 * (16 * (16 * (W + 16) ^ 11)) := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
      exact Nat.le_trans hle (Nat.le_trans (Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left 16 ha))
        (Nat.le_trans (Nat.mul_le_mul_left 16 hb) hc))
    rw [← Nat.mul_assoc, h1]; exact Nat.mul_le_mul_right U h2
  have hzE : ZeroAbove Γ' E (2 * K + 1) ((W + 16) ^ 14 * U) :=
    zeroAbove_mono hdec.1 (Nat.le_refl _) (Nat.le_trans (Nat.mul_le_mul_left _ hdecU) h900)
  have hQP_eq : FVecEq Γ' QP (addVecW D (addVecW (constVec W 1) E)) ((W + 16) ^ 14 * U) :=
    fveceq_mono hdec.2 (Nat.le_trans (Nat.mul_le_mul_left _ hdecU) h900)
  -- Size bounds (ZERO `barSz` unfolding!)
  have hE_sub : E.maxSz Msub :=
    maxSz_mono (maxSz_subVecW_simple (maxSz_subVecW_simple hQP3 hD3)
      (maxSz_mono (maxSz_constVec W 1) (le_addSz W M3).2)) (addSz_le_mulSz W _)
  have h1E_m : (addVecW (constVec W 1) E).maxSz (addSz W Msub) :=
    maxSz_addVecW_simple (maxSz_mono (maxSz_constVec W 1) hMsub_1) hE_sub
  have hD_1E_m : (addVecW D (addVecW (constVec W 1) E)).maxSz (mulSz W Msub) :=
    maxSz_mono (maxSz_addVecW_simple (maxSz_mono hD3 (Nat.le_trans hM3_sub (le_addSz W Msub).1)) h1E_m)
      (Nat.le_trans (le_addSz W (addSz W (addSz W Msub))).1 (addSz3_le_mulSz W Msub))
  have hD2S_s : (mulVecW D (constVec W (2 ^ S))).maxSz Msub :=
    maxSz_mono (maxSz_mulVecW_simple hD (maxSz_mono (maxSz_constVec W (2 ^ S)) hM))
      (Nat.le_trans hM1_M2 (Nat.le_trans hM2_M3 hM3_sub))
  have hDδ_s : (mulVecW D (constVec W δ)).maxSz Msub :=
    maxSz_mono (maxSz_mulVecW_simple hD (maxSz_mono (maxSz_constVec W δ) hM))
      (Nat.le_trans hM1_M2 (Nat.le_trans hM2_M3 hM3_sub))
  have hRzP_s : (mulVecW Rz (constVec W P)).maxSz Msub :=
    maxSz_mono (maxSz_mulVecW_simple hRz1 hP1) (Nat.le_trans hM2_M3 hM3_sub)
  have hQP2S_m : (mulVecW QP (constVec W (2 ^ S))).maxSz (mulSz W Msub) :=
    maxSz_mulVecW_simple (maxSz_mono hQP3 hM3_sub) (maxSz_mono (maxSz_constVec W (2 ^ S)) hMsub_1)
  have hE2S_m : (mulVecW E (constVec W (2 ^ S))).maxSz (mulSz W Msub) :=
    maxSz_mulVecW_simple hE_sub (maxSz_mono (maxSz_constVec W (2 ^ S)) hMsub_1)
  have h2S_E2S_m : (addVecW (constVec W (2 ^ S)) (mulVecW E (constVec W (2 ^ S)))).maxSz (addSz W (mulSz W Msub)) :=
    maxSz_addVecW_simple (maxSz_mono (maxSz_constVec W (2 ^ S)) (le_mulSz W Msub).2.2) hE2S_m
  have hE2S_RzP_m : (addVecW (mulVecW E (constVec W (2 ^ S))) (mulVecW Rz (constVec W P))).maxSz
      (addSz W (mulSz W Msub)) :=
    maxSz_addVecW_simple hE2S_m (maxSz_mono hRzP_s (le_mulSz W Msub).1)
  have hKeyL_m : (addVecW (mulVecW D (constVec W (2 ^ S))) (mulVecW D (constVec W δ))).maxSz (mulSz W Msub) :=
    maxSz_mono (maxSz_addVecW_simple hD2S_s hDδ_s) (addSz_le_mulSz W Msub)
  have hKeyR_m : (addVecW (mulVecW QP (constVec W (2 ^ S))) (mulVecW Rz (constVec W P))).maxSz
      (addSz W (mulSz W Msub)) :=
    maxSz_addVecW_simple hQP2S_m (maxSz_mono hRzP_s (le_mulSz W Msub).1)
  have hKey' : FVecEq Γ' (addVecW (mulVecW D (constVec W (2 ^ S))) (mulVecW D (constVec W δ)))
      (addVecW (mulVecW QP (constVec W (2 ^ S))) (mulVecW Rz (constVec W P)))
      ((20 * (W + 16) ^ 4 + 1) * U) := by
    have hraw := fveceq_weaken_andL (M := addSz W (mulSz W Msub))
      (Nat.le_trans hΓ (Nat.le_trans (Nat.le_trans hM_M1 (Nat.le_trans hM1_M2 (Nat.le_trans hM2_M3 hM3_sub)))
        (Nat.le_trans (le_mulSz W Msub).1 (le_addSz W _).1)))
      (Nat.le_trans hχ_M3 (Nat.le_trans hM3_sub (Nat.le_trans (le_mulSz W Msub).1 (le_addSz W _).1)))
      (maxSz_mono hKeyL_m (le_addSz W _).1) hKeyR_m (Nat.le_trans (barStep_mono hsub_mul_a2) hU_top)
      (frege_divConst_key_eq (S₀ := S₀) hΓ hD hM hP hPK hKW)
    refine fveceq_mono hraw ?_
    rw [Nat.add_mul (20 * (W + 16) ^ 4) 1 U, Nat.one_mul]; exact Nat.le_refl _
  have hDδ_t : (mulVecW D (constVec W δ)).maxSz Mtop := maxSz_mono hDδ_s hsub_top
  have hE2S_RzP_t : (addVecW (mulVecW E (constVec W (2 ^ S))) (mulVecW Rz (constVec W P))).maxSz Mtop :=
    maxSz_mono hE2S_RzP_m hsub_mul_a1
  have hCan_b := frege_divConst_cancel_eq hΓ'_top hMtop_1 hU_top hDt hQPt (maxSz_mono hE_sub hsub_top)
    h2St (maxSz_mono hRzP_s hsub_top)
    (maxSz_mono h1E_m (Nat.le_trans (addSz_le_mulSz W Msub) hsub_mul))
    (maxSz_mono hD_1E_m hsub_mul) (maxSz_mono hD2S_s hsub_top) hDδ_t
    (maxSz_mono hQP2S_m hsub_mul) (maxSz_mono hE2S_m hsub_mul)
    (maxSz_mono (maxSz_mulVecW_simple (maxSz_mono (maxSz_constVec W 1) hM)
      (maxSz_mono (maxSz_constVec W (2 ^ S)) hM)) (Nat.le_trans hM1_M2 hM2_top))
    (maxSz_mono (maxSz_mulVecW_simple (maxSz_mono h1E_m (addSz_le_mulSz W Msub))
      (maxSz_mono (maxSz_constVec W (2 ^ S)) (le_mulSz W Msub).2.2))
      (by dsimp only [Mtop, Msub, barSz]; exact Nat.le_refl _))
    (maxSz_mono (maxSz_mulVecW_simple hD_1E_m (maxSz_mono (maxSz_constVec W (2 ^ S)) (le_mulSz W Msub).2.2))
      (by dsimp only [Mtop, Msub, barSz]; exact Nat.le_refl _))
    (maxSz_mono h2S_E2S_m hsub_mul_a1)
    (maxSz_mono (maxSz_addVecW_simple (maxSz_mono (maxSz_mulVecW_simple (maxSz_mono (maxSz_constVec W 1) hM)
        (maxSz_mono (maxSz_constVec W (2 ^ S)) hM)) (Nat.le_trans hM1_M2 (Nat.le_trans hM2_M3
        (Nat.le_trans hM3_sub (le_mulSz W Msub).1)))) hE2S_m) hsub_mul_a1)
    (maxSz_mono (maxSz_addVecW_simple (maxSz_mono hD2S_s (Nat.le_trans (le_mulSz W Msub).1 (le_addSz W _).1))
      h2S_E2S_m) hsub_mul_a2)
    (maxSz_mono (maxSz_addVecW_simple h2S_E2S_m (maxSz_mono hRzP_s (Nat.le_trans (le_mulSz W Msub).1 (le_addSz W _).1)))
      hsub_mul_a2)
    (maxSz_mono (maxSz_addVecW_simple (maxSz_mono (maxSz_constVec W (2 ^ S)) (le_addSz W _).2) hE2S_RzP_m) hsub_mul_a2)
    (maxSz_mono hKeyL_m hsub_mul) (maxSz_mono hKeyR_m hsub_mul_a1) hQP_eq hKey'
  have hEt : E.maxSz Mtop := maxSz_mono hE_sub hsub_top
  have hE2S_t : (mulVecW E (constVec W (2 ^ S))).maxSz Mtop := maxSz_mono hE2S_m hsub_mul
  have hRzP_t : (mulVecW Rz (constVec W P)).maxSz Mtop := maxSz_mono hRzP_s hsub_top
  -- Now prove `ltVec (D * δ) (2 ^ S)` and `ZeroAbove` bounds on `2 ^ S` and `E * 2 ^ S + Rz * P`!
  have hzδ' : ZeroAbove Γ' (constVec W δ) K (1 * U) := by
    rw [Nat.one_mul]
    exact zeroAbove_mono (zeroAbove_constVec hΓ'_top δ K hδ_K) (Nat.le_refl K)
      (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W Mtop).1 (le_addSz W _).1)) hU_top)
  have hzDδ' : ZeroAbove Γ' (mulVecW D (constVec W δ)) (2 * K) (4 * (W + 16) ^ 4 * U) := by
    have hraw := zeroAbove_mulVecW_u hΓ'_top hDt hδt hMtop_1 hU_top hzD' hzδ'
    have hcut : K + K = 2 * K := by omega
    rw [hcut] at hraw
    refine zeroAbove_mono hraw (Nat.le_refl _) (Nat.mul_le_mul_right U ?_)
    have hpos : 1 ≤ (W + 16) ^ 4 := Nat.pow_pos (show 0 < W + 16 by omega); omega
  have hltDδ : FDerives Γ' (ltVec (mulVecW D (constVec W δ)) (constVec W (2 ^ S))) ((W + 16) ^ 20 * U) := by
    have hraw := frege_lt_of_zeroAbove hΓ'_top hDδ_t hMtop_1 (K := S) (S := 4 * (W + 16) ^ 4 * U)
      (by dsimp only [S]; omega) (zeroAbove_mono hzDδ' (by dsimp only [S]; omega) (Nat.le_refl _))
    refine hraw.mono ?_
    have hrc7 : ruleCost7 (orderBound W Mtop) ≤ U :=
      Nat.le_trans (ruleCost7_orderBound_le_barStep (Nat.le_trans (le_barSz W Mtop).1 (le_addSz W _).1)) hU_top
    have h1 : 4 * (W + 16) ^ 4 * U + ruleCost7 (orderBound W Mtop) ≤ 5 * (W + 16) ^ 4 * U := by
      have hpos : 1 ≤ (W + 16) ^ 4 := Nat.pow_pos (show 0 < W + 16 by omega)
      have heq : 5 * (W + 16) ^ 4 * U = 4 * (W + 16) ^ 4 * U + (W + 16) ^ 4 * U := by
        rw [show (5 : Nat) = 4 + 1 from rfl, Nat.add_mul 4 1, Nat.one_mul, Nat.add_mul _ _ U]
      rw [heq]; exact Nat.add_le_add_left (Nat.le_trans hrc7 (Nat.le_mul_of_pos_left U hpos)) _
    have h2 : (W + 1) * (5 * (W + 16) ^ 4 * U) ≤ 5 * (W + 16) ^ 5 * U := by
      rw [← Nat.mul_assoc, Nat.mul_left_comm (W + 1) 5, show (5 : Nat) = 4 + 1 from rfl,
          Nat.pow_succ (W + 16) 4, Nat.mul_comm ((W + 16) ^ 4) (W + 16)]
      exact Nat.mul_le_mul_right U (Nat.mul_le_mul_left 5 (Nat.mul_le_mul_right _ (by omega)))
    have h3 : 5 * (W + 16) ^ 5 ≤ (W + 16) ^ 20 :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 5 ≤ 16))
        (Nat.le_trans (bar_16_mul_pow W 5) (bar_pow_le (by omega)))
    exact Nat.le_trans (Nat.mul_le_mul_left (W + 1) h1) (Nat.le_trans h2 (Nat.mul_le_mul_right U h3))
  have hz2S' : ZeroAbove Γ' (constVec W (2 ^ S)) (2 * K + 2) (1 * U) := by
    rw [Nat.one_mul]
    have hlt : 2 ^ S < 2 ^ (2 * K + 2) := two_pow_lt_two_pow (by dsimp only [S]; omega)
    exact zeroAbove_mono (zeroAbove_constVec hΓ'_top (2 ^ S) (2 * K + 2) hlt) (Nat.le_refl _)
      (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W Mtop).1 (le_addSz W _).1)) hU_top)
  have hzRz' : ZeroAbove Γ' Rz (2 * K + 1) (1 * U) := by
    rw [Nat.one_mul]
    exact zeroAbove_mono (zeroAbove_lowBitsVec Z hΓ'_top S) (Nat.le_refl _)
      (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W Mtop).1 (le_addSz W _).1)) hU_top)
  have hzE2S' : ZeroAbove Γ' (mulVecW E (constVec W (2 ^ S))) (4 * K + 3) (3 * (W + 16) ^ 18 * U) := by
    have hraw := zeroAbove_mulVecW_u hΓ'_top hEt h2St hMtop_1 hU_top hzE hz2S'
    have hcut : (2 * K + 1) + (2 * K + 2) = 4 * K + 3 := by omega
    rw [hcut] at hraw
    refine zeroAbove_mono hraw (Nat.le_refl _) (Nat.mul_le_mul_right U ?_)
    have hp18 : (W + 16) ^ 4 * (W + 16) ^ 14 = (W + 16) ^ 18 := (Nat.pow_add (W + 16) 4 14).symm
    have hpos14 : 1 ≤ (W + 16) ^ 14 := Nat.pow_pos (show 0 < W + 16 by omega)
    have hpos18 : 1 ≤ (W + 16) ^ 18 := Nat.pow_pos (show 0 < W + 16 by omega)
    have h1 : (W + 16) ^ 4 * ((W + 16) ^ 14 + 1) ≤ 2 * (W + 16) ^ 18 := by
      have ha : (W + 16) ^ 14 + 1 ≤ 2 * (W + 16) ^ 14 := by omega
      have hb := Nat.mul_le_mul_left ((W + 16) ^ 4) ha
      rw [Nat.mul_left_comm ((W + 16) ^ 4) 2, hp18] at hb; exact hb
    omega
  have hzRzP' : ZeroAbove Γ' (mulVecW Rz (constVec W P)) (4 * K + 3) (3 * (W + 16) ^ 18 * U) := by
    have hraw := zeroAbove_mulVecW_u hΓ'_top (maxSz_mono hRz1 (Nat.le_trans hM1_M2 hM2_top))
      (maxSz_mono hP1 (Nat.le_trans hM1_M2 hM2_top)) hMtop_1 hU_top hzRz' hzP'
    refine zeroAbove_mono hraw (by omega) (Nat.mul_le_mul_right U ?_)
    have hpos4 : 1 ≤ (W + 16) ^ 4 := Nat.pow_pos (show 0 < W + 16 by omega)
    have h4_18 : (W + 16) ^ 4 ≤ (W + 16) ^ 18 := bar_pow_le (by omega)
    omega
  have hzSum' : ZeroAbove Γ' (addVecW (mulVecW E (constVec W (2 ^ S))) (mulVecW Rz (constVec W P)))
      (4 * K + 4) ((W + 16) ^ 20 * U) := by
    have hraw := zeroAbove_addVecW_u hΓ'_top hE2S_t hRzP_t hU_top hzE2S' hzRzP'
    refine zeroAbove_mono hraw (Nat.le_refl _) (Nat.mul_le_mul_right U ?_)
    have hpos18 : 1 ≤ (W + 16) ^ 18 := Nat.pow_pos (show 0 < W + 16 by omega)
    have h1 : 2 * (3 * (W + 16) ^ 18 + 3 * (W + 16) ^ 18 + 1) ≤ 14 * (W + 16) ^ 18 := by omega
    exact Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 14 ≤ 16))
      (Nat.le_trans (bar_16_mul_pow W 18) (bar_pow_le (by omega))))
  have hz2S_4 : ZeroAbove Γ' (constVec W (2 ^ S)) (4 * K + 4) ((W + 16) ^ 20 * U) :=
    zeroAbove_mono hz2S' (by omega) (Nat.mul_le_mul_right U (Nat.pow_pos (show 0 < W + 16 by omega)))
  have hcontra := frege_contra_of_lt_eq_add hΓ'_top hDδ_t h2St hE2S_RzP_t hMtop_1
    (by omega : 4 * K + 4 < W) hz2S_4 hzSum' hltDδ hCan_b
  have hltSz : (ltVec (mulVecW D (constVec W δ)) (constVec W (2 ^ S))).bSize ≤ orderBound W Mtop :=
    Nat.le_trans (bSize_ltVec_le hDδ_t h2St) (by
      dsimp only [orderBound]
      have := Nat.mul_le_mul (show W ≤ W + 1 by omega) (show 6 * Mtop + 9 ≤ 8 * Mtop + 18 by omega); omega)
  have hni := fderives_neg_intro (M := orderBound W Mtop)
    (Nat.le_trans hΓ (Nat.le_trans hM_top (orderBound_bounds W Mtop).1))
    (Nat.le_trans hχ_M3 (Nat.le_trans hM3_top (orderBound_bounds W Mtop).1))
    hltSz hcontra.1 hcontra.2
  refine hni.mono ?_
  have hrc : ruleCost (orderBound W Mtop) ≤ U :=
    Nat.le_trans (by dsimp only [ruleCost, ruleCost7]; omega)
      (Nat.le_trans (ruleCost7_orderBound_le_barStep (Nat.le_trans (le_barSz W Mtop).1 (le_addSz W _).1)) hU_top)
  have hrc7 : ruleCost7 (orderBound W (addSz W Mtop)) ≤ U :=
    Nat.le_trans (ruleCost7_orderBound_le_barStep (addSz_mono (le_barSz W Mtop).1)) hU_top
  let p := W + 16
  have hpos20 : 1 ≤ p ^ 20 := Nat.pow_pos (show 0 < p by dsimp only [p]; omega)
  have h1 : 2 * (p ^ 20 * U) + 4 * ruleCost7 (orderBound W (addSz W Mtop)) ≤ 6 * p ^ 20 * U := by
    have h4 : 4 * ruleCost7 (orderBound W (addSz W Mtop)) ≤ 4 * p ^ 20 * U := by
      rw [Nat.mul_assoc 4]; exact Nat.mul_le_mul_left 4 (Nat.le_trans hrc7 (Nat.le_mul_of_pos_left U hpos20))
    have heq : 6 * p ^ 20 * U = 2 * (p ^ 20 * U) + 4 * p ^ 20 * U := by
      rw [show (6 : Nat) = 2 + 4 from rfl, Nat.add_mul 2 4, Nat.add_mul _ _ U, Nat.mul_assoc 2]
    rw [heq]; exact Nat.add_le_add_left h4 _
  have h2 : (W + 4) * (6 * p ^ 20 * U) ≤ 6 * p ^ 21 * U := by
    rw [← Nat.mul_assoc, Nat.mul_left_comm (W + 4) 6, show (21 : Nat) = 20 + 1 from rfl,
        Nat.pow_succ p 20, Nat.mul_comm (p ^ 20) p]
    exact Nat.mul_le_mul_right U (Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right _ (by dsimp only [p]; omega)))
  have h3 : p ^ 20 * U + 6 * p ^ 21 * U + ruleCost (orderBound W Mtop) ≤ 8 * p ^ 21 * U := by
    have ha : p ^ 20 * U ≤ p ^ 21 * U := Nat.mul_le_mul_right U (bar_pow_le (by omega))
    have hb : ruleCost (orderBound W Mtop) ≤ p ^ 21 * U :=
      Nat.le_trans hrc (Nat.le_mul_of_pos_left U (Nat.pow_pos (show 0 < p by dsimp only [p]; omega)))
    have heq : 8 * p ^ 21 * U = p ^ 21 * U + 6 * p ^ 21 * U + p ^ 21 * U := by
      rw [show (8 : Nat) = 1 + 6 + 1 from rfl, Nat.add_mul 7 1, Nat.add_mul 1 6, Nat.one_mul,
          Nat.add_mul _ _ U, Nat.add_mul _ _ U]
    rw [heq]; exact Nat.add_le_add (Nat.add_le_add ha (Nat.le_refl _)) hb
  have h4 : 8 * p ^ 21 ≤ p ^ 24 :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 8 ≤ 16))
      (Nat.le_trans (bar_16_mul_pow W 21) (bar_pow_le (by omega)))
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_trans (Nat.mul_le_mul_left _ h1) h2) _) _)
    (Nat.le_trans h3 (Nat.mul_le_mul_right U h4))

/-- Helper: algebraic double-cancellation for `frege_divConst_lt_rem` at opaque `Mtop` and `U`. -/
private theorem frege_divConst_lt_rem_eq {W Mtop U : Nat} {Γ'' : BForm}
    {D QP R F Rz G c2S cδ cP : BVec W}
    (hΓ : Γ''.bSize ≤ Mtop) (hM1 : 1 ≤ Mtop) (hU : barStep W Mtop ≤ U)
    (hDt : D.maxSz Mtop) (hQPt : QP.maxSz Mtop) (hRt : R.maxSz Mtop) (hFt : F.maxSz Mtop)
    (hRzt : Rz.maxSz Mtop) (hGt : G.maxSz Mtop) (h2St : c2S.maxSz Mtop) (hPt : cP.maxSz Mtop)
    (hPF_t : (addVecW cP F).maxSz Mtop) (hQPR_t : (addVecW QP R).maxSz Mtop)
    (hQP_PF_t : (addVecW QP (addVecW cP F)).maxSz Mtop)
    (hD2S_t : (mulVecW D c2S).maxSz Mtop) (hDδ_t : (mulVecW D cδ).maxSz Mtop)
    (hQP2S_t : (mulVecW QP c2S).maxSz Mtop) (hP2S_t : (mulVecW cP c2S).maxSz Mtop)
    (hF2S_t : (mulVecW F c2S).maxSz Mtop) (hRzP_t : (mulVecW Rz cP).maxSz Mtop)
    (hPRz_t : (mulVecW cP Rz).maxSz Mtop) (hP1_t : (mulVecW cP (constVec W 1)).maxSz Mtop)
    (hPG_t : (mulVecW cP G).maxSz Mtop)
    (hPF2S_t : (mulVecW (addVecW cP F) c2S).maxSz Mtop)
    (hQPPF_2S_t : (mulVecW (addVecW QP (addVecW cP F)) c2S).maxSz Mtop)
    (hP2S_F2S_t : (addVecW (mulVecW cP c2S) (mulVecW F c2S)).maxSz Mtop)
    (hF2S_Dδ_t : (addVecW (mulVecW F c2S) (mulVecW D cδ)).maxSz Mtop)
    (hP2S_FD_t : (addVecW (mulVecW cP c2S) (addVecW (mulVecW F c2S) (mulVecW D cδ))).maxSz Mtop)
    (hQP2S_P2SF2S_t : (addVecW (mulVecW QP c2S) (addVecW (mulVecW cP c2S) (mulVecW F c2S))).maxSz Mtop)
    (hP2SF2S_Dδ_t : (addVecW (addVecW (mulVecW cP c2S) (mulVecW F c2S)) (mulVecW D cδ)).maxSz Mtop)
    (hKeyL_t : (addVecW (mulVecW D c2S) (mulVecW D cδ)).maxSz Mtop)
    (hKeyR_t : (addVecW (mulVecW QP c2S) (mulVecW Rz cP)).maxSz Mtop)
    (h1G_t : (addVecW (constVec W 1) G).maxSz Mtop)
    (hRz_1G_t : (addVecW Rz (addVecW (constVec W 1) G)).maxSz Mtop)
    (hP_1G_t : (mulVecW cP (addVecW (constVec W 1) G)).maxSz Mtop)
    (hP_Rz1G_t : (mulVecW cP (addVecW Rz (addVecW (constVec W 1) G))).maxSz Mtop)
    (hP1_PG_t : (addVecW (mulVecW cP (constVec W 1)) (mulVecW cP G)).maxSz Mtop)
    (hP_PG_t : (addVecW cP (mulVecW cP G)).maxSz Mtop)
    (hPRz_PPG_t : (addVecW (mulVecW cP Rz) (addVecW cP (mulVecW cP G))).maxSz Mtop)
    (hRzP_PPG_t : (addVecW (mulVecW Rz cP) (addVecW cP (mulVecW cP G))).maxSz Mtop)
    (hPPG_FD_t : (addVecW (addVecW cP (mulVecW cP G)) (addVecW (mulVecW F c2S) (mulVecW D cδ))).maxSz Mtop)
    (hPTail_t : (addVecW cP (addVecW (mulVecW cP G) (addVecW (mulVecW F c2S) (mulVecW D cδ)))).maxSz Mtop)
    (hD_eq : FVecEq Γ'' (addVecW QP R) D (1 * U))
    (hR_eq : FVecEq Γ'' (addVecW cP F) R (1 * U))
    (h2S_eq : FVecEq Γ'' c2S (addVecW Rz (addVecW (constVec W 1) G)) ((W + 16) ^ 8 * U))
    (hKey'' : FVecEq Γ'' (addVecW (mulVecW D c2S) (mulVecW D cδ))
      (addVecW (mulVecW QP c2S) (mulVecW Rz cP)) ((20 * (W + 16) ^ 4 + 1) * U)) :
    FVecEq Γ'' (zeroVec W)
      (addVecW cP (addVecW (mulVecW cP G) (addVecW (mulVecW F c2S) (mulVecW D cδ))))
      ((W + 16) ^ 20 * U) := by
  have h1t : (constVec W 1).maxSz Mtop := maxSz_mono (maxSz_constVec W 1) hM1
  have h0t : (zeroVec W).maxSz Mtop := maxSz_mono (maxSz_zeroVec W) hM1
  have hVtop : vecStep W Mtop ≤ U :=
    Nat.le_trans (vecStep_le_barStep (Nat.le_trans (le_barSz W Mtop).1 (le_addSz W _).1)) hU
  have hΓa : Γ''.bSize ≤ addSz W Mtop := Nat.le_trans hΓ (le_addSz W Mtop).1
  -- Step 1: `D = QP + (P + F)` -> `D * c2S = QP * c2S + (P * c2S + F * c2S)`.
  have hD_PF : FVecEq Γ'' D (addVecW QP (addVecW cP F)) (((W + 16) * (1 + (1 + 1)) + 1 + (1 + 1) + 1) * U) := by
    have hs1 := fveceq_symm_top hΓ hQPR_t hDt hU hD_eq
    have hs2 := fveceq_add_cong_top hΓ hQPt hQPt hRt hPF_t hU
      (fveceq_refl_top QP hΓ hQPt hU) (fveceq_symm_top hΓ hPF_t hRt hU hR_eq)
    have ht := fveceq_trans_top hΓ hDt hQPR_t hQP_PF_t hU hs1 hs2
    exact fveceq_mono ht (Nat.mul_le_mul_right U (by omega))
  have hD1 := fveceq_mul_cong_top hΓ hDt hQP_PF_t h2St h2St hM1 hU hD_PF (fveceq_refl_top c2S hΓ h2St hU)
  have hD2 := fveceq_distribL_top hΓ hQPt hPF_t h2St hM1 hU
  have hD3 := fveceq_add_cong_top hΓ hQP2S_t hQP2S_t hPF2S_t hP2S_F2S_t hU
    (fveceq_refl_top _ hΓ hQP2S_t hU) (fveceq_distribL_top hΓ hPt hFt h2St hM1 hU)
  have hD12 := fveceq_trans_u (M := Mtop) hΓa (maxSz_mono hD2S_t (le_addSz W Mtop).1)
    (maxSz_mono hQPPF_2S_t (le_addSz W Mtop).1) (maxSz_addVecW_simple hQP2S_t hPF2S_t) hVtop hD1 hD2
  have hD2S_exp := fveceq_trans_u (M := Mtop) hΓa (maxSz_mono hD2S_t (le_addSz W Mtop).1)
    (maxSz_addVecW_simple hQP2S_t hPF2S_t) (maxSz_mono hQP2S_P2SF2S_t (le_addSz W Mtop).1) hVtop hD12 hD3
  -- Add `D * δ` and cancel `QP * 2 ^ S`: `Rz * P = P * 2 ^ S + (F * 2 ^ S + D * δ)`.
  have hE1 := fveceq_add_cong_top hΓ hD2S_t hQP2S_P2SF2S_t hDδ_t hDδ_t hU
    hD2S_exp (fveceq_refl_top _ hΓ hDδ_t hU)
  have hE2 := fveceq_add_assoc_top hΓ hQP2S_t hP2S_F2S_t hDδ_t hU
  have hE3 := fveceq_add_cong_top hΓ hQP2S_t hQP2S_t hP2SF2S_Dδ_t hP2S_FD_t hU
    (fveceq_refl_top _ hΓ hQP2S_t hU) (fveceq_add_assoc_top hΓ hP2S_t hF2S_t hDδ_t hU)
  have hK1 := fveceq_trans_u (M := Mtop) hΓa (maxSz_mono hKeyR_t (le_addSz W Mtop).1)
    (maxSz_mono hKeyL_t (le_addSz W Mtop).1) (maxSz_addVecW_simple hQP2S_P2SF2S_t hDδ_t)
    hVtop (fveceq_symm_top hΓ hKeyL_t hKeyR_t hU hKey'') hE1
  have hK2 := fveceq_trans_u (M := Mtop) hΓa (maxSz_mono hKeyR_t (le_addSz W Mtop).1)
    (maxSz_addVecW_simple hQP2S_P2SF2S_t hDδ_t) (maxSz_addVecW_simple hQP2S_t hP2SF2S_Dδ_t) hVtop hK1 hE2
  have hK3 := fveceq_trans_u (M := Mtop) hΓa (maxSz_mono hKeyR_t (le_addSz W Mtop).1)
    (maxSz_addVecW_simple hQP2S_t hP2SF2S_Dδ_t) (maxSz_addVecW_simple hQP2S_t hP2S_FD_t) hVtop hK2 hE3
  have hCan1 := fveceq_cancelL_top hΓ hRzP_t hP2S_FD_t hQP2S_t hU hK3
  -- Bound `hCan1` cleanly by `(W + 16) ^ 8 * U`!
  have hCan1_b : FVecEq Γ'' (mulVecW Rz cP)
      (addVecW (mulVecW cP c2S) (addVecW (mulVecW F c2S) (mulVecW D cδ))) ((W + 16) ^ 8 * U) := by
    refine fveceq_mono hCan1 (Nat.mul_le_mul_right U ?_)
    let p := W + 16
    have hp2 : p * p = p ^ 2 := (Nat.pow_two p).symm
    have h1 : p * (1 + (1 + 1)) + 1 + (1 + 1) + 1 + 1 ≤ 4 * p := by dsimp only [p]; omega
    have h2 : p ^ 3 * (p * (1 + (1 + 1)) + 1 + (1 + 1) + 1 + 1) ≤ 4 * p ^ 4 := by
      have ha := Nat.mul_le_mul_left (p ^ 3) h1
      have hp4 : p ^ 3 * p = p ^ 4 := by rw [show (4 : Nat) = 3 + 1 from rfl, Nat.pow_succ p 3]
      rw [Nat.mul_left_comm (p ^ 3) 4 p, hp4] at ha; exact ha
    have h3 : p * (p ^ 3 * (p * (1 + (1 + 1)) + 1 + (1 + 1) + 1 + 1) + 1 + 1 + 1 +
        (p * (1 + 1) + 1) + 1 + 1) ≤ 5 * p ^ 5 := by
      have ha : p ^ 3 * (p * (1 + (1 + 1)) + 1 + (1 + 1) + 1 + 1) + 1 + 1 + 1 + (p * (1 + 1) + 1) + 1 + 1 ≤
          5 * p ^ 4 := by
        have h1_4 : 16 * p ≤ p ^ 4 :=
          Nat.le_trans (by simpa [Nat.pow_one] using bar_16_mul_pow W 1) (bar_pow_le (by omega))
        have h16 : 16 ≤ p := by dsimp only [p]; omega
        omega
      have hb := Nat.mul_le_mul_left p ha
      have hp5 : p * p ^ 4 = p ^ 5 := by rw [show (5 : Nat) = 4 + 1 from rfl, Nat.pow_succ p 4, Nat.mul_comm]
      rw [Nat.mul_left_comm p 5, hp5] at hb; exact hb
    have h4 : 20 * p ^ 4 + 1 + 1 + (5 * p ^ 5 + 1) + 1 + 1 + 1 + (p * (1 + 1) + 1) + 1 + 1 ≤ 8 * p ^ 5 := by
      have h4_5 : 20 * p ^ 4 ≤ 2 * p ^ 5 := by
        have h16 : 16 * p ^ 4 ≤ p ^ 5 := bar_16_mul_pow W 4; omega
      have h1_5 : 16 * p ≤ p ^ 5 :=
        Nat.le_trans (by simpa [Nat.pow_one] using bar_16_mul_pow W 1) (bar_pow_le (by omega))
      have h16 : 16 ≤ p := by dsimp only [p]; omega
      omega
    have h5 : p * (8 * p ^ 5) ≤ p ^ 8 := by
      have hp6 : p * p ^ 5 = p ^ 6 := by rw [show (6 : Nat) = 5 + 1 from rfl, Nat.pow_succ p 5, Nat.mul_comm]
      rw [Nat.mul_left_comm p 8, hp6]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 8 ≤ 16))
        (Nat.le_trans (bar_16_mul_pow W 6) (bar_pow_le (by omega)))
    change p * (20 * p ^ 4 + 1 + 1 + (p * (p ^ 3 * (p * (1 + (1 + 1)) + 1 + (1 + 1) + 1 + 1) + 1 + 1 + 1 +
      (p * (1 + 1) + 1) + 1 + 1) + 1) + 1 + 1 + 1 + (p * (1 + 1) + 1) + 1 + 1) ≤ p ^ 8
    exact Nat.le_trans (Nat.mul_le_mul_left p (by omega)) h5
  -- Step 2: `P * 2 ^ S = Rz * P + (P + P * G)` from `h2S_eq : 2 ^ S = Rz + (1 + G)`.
  have hP1 := fveceq_mul_cong_top hΓ hPt hPt h2St hRz_1G_t hM1 hU (fveceq_refl_top cP hΓ hPt hU) h2S_eq
  have hP2 := fveceq_distribR_top hΓ hPt hRzt h1G_t hM1 hU
  have hP3a := fveceq_distribR_top hΓ hPt h1t hGt hM1 hU
  have hP3b := fveceq_add_cong_top hΓ hP1_t hPt hPG_t hPG_t hU
    (fveceq_mul_oneR_top hΓ hPt hM1 hU) (fveceq_refl_top _ hΓ hPG_t hU)
  have hP3 := fveceq_trans_top hΓ hP_1G_t hP1_PG_t hP_PG_t hU hP3a hP3b
  have hP4 := fveceq_add_cong_top hΓ hPRz_t hPRz_t hP_1G_t hP_PG_t hU (fveceq_refl_top _ hΓ hPRz_t hU) hP3
  have hP5 := fveceq_add_cong_top hΓ hPRz_t hRzP_t hP_PG_t hP_PG_t hU
    (fveceq_mul_comm_top hΓ hPt hRzt hM1 hU) (fveceq_refl_top _ hΓ hP_PG_t hU)
  have hP12 := fveceq_trans_u (M := Mtop) hΓa (maxSz_mono hP2S_t (le_addSz W Mtop).1)
    (maxSz_mono hP_Rz1G_t (le_addSz W Mtop).1) (maxSz_addVecW_simple hPRz_t hP_1G_t) hVtop hP1 hP2
  have hP124 := fveceq_trans_u (M := Mtop) hΓa (maxSz_mono hP2S_t (le_addSz W Mtop).1)
    (maxSz_addVecW_simple hPRz_t hP_1G_t) (maxSz_mono hPRz_PPG_t (le_addSz W Mtop).1) hVtop hP12 hP4
  have hP2S_exp := fveceq_trans_top hΓ hP2S_t hPRz_PPG_t hRzP_PPG_t hU hP124 hP5
  -- Substitute `P * 2 ^ S` into `hCan1_b`, reassociate, and cancel `Rz * P` against `Rz * P + 0 = Rz * P`!
  have hQ1 := fveceq_add_cong_top hΓ hP2S_t hRzP_PPG_t hF2S_Dδ_t hF2S_Dδ_t hU
    hP2S_exp (fveceq_refl_top _ hΓ hF2S_Dδ_t hU)
  have hQ2 := fveceq_add_assoc_top hΓ hRzP_t hP_PG_t hF2S_Dδ_t hU
  have hQ3 := fveceq_add_cong_top hΓ hRzP_t hRzP_t hPPG_FD_t hPTail_t hU
    (fveceq_refl_top _ hΓ hRzP_t hU) (fveceq_add_assoc_top hΓ hPt hPG_t hF2S_Dδ_t hU)
  have hZ0 := fveceq_add_zeroR_top hΓ hRzP_t hM1 hU
  have hR1 := fveceq_trans_u (M := Mtop) hΓa (maxSz_addVecW_simple hRzP_t h0t)
    (maxSz_mono hRzP_t (le_addSz W Mtop).1) (maxSz_mono hP2S_FD_t (le_addSz W Mtop).1) hVtop hZ0 hCan1_b
  have hR2 := fveceq_trans_u (M := Mtop) hΓa (maxSz_addVecW_simple hRzP_t h0t)
    (maxSz_mono hP2S_FD_t (le_addSz W Mtop).1) (maxSz_addVecW_simple hRzP_PPG_t hF2S_Dδ_t) hVtop hR1 hQ1
  have hR3 := fveceq_trans_u (M := Mtop) hΓa (maxSz_addVecW_simple hRzP_t h0t)
    (maxSz_addVecW_simple hRzP_PPG_t hF2S_Dδ_t) (maxSz_addVecW_simple hRzP_t hPPG_FD_t) hVtop hR2 hQ2
  have hR4 := fveceq_trans_u (M := Mtop) hΓa (maxSz_addVecW_simple hRzP_t h0t)
    (maxSz_addVecW_simple hRzP_t hPPG_FD_t) (maxSz_addVecW_simple hRzP_t hPTail_t) hVtop hR3 hQ3
  have hCan2 := fveceq_cancelL_top hΓ h0t hPTail_t hRzP_t hU hR4
  refine fveceq_mono hCan2 (Nat.mul_le_mul_right U ?_)
  let p := W + 16
  have hp16 : 16 ≤ p := by dsimp only [p]; omega
  have hmul_pow : ∀ a b, p ^ a * p ^ b = p ^ (a + b) := fun a b => (Nat.pow_add p a b).symm
  have ha : p ^ 3 * (1 + p ^ 8) + 1 + 1 + 1 + (p * (1 + (1 + (p * (1 + 1) + 1) + 1)) + 1) + 1 +
      (p * (1 + 1) + 1) + 1 ≤ 2 * p ^ 11 := by
    have h1 : p ^ 3 * (1 + p ^ 8) = p ^ 3 + p ^ 11 := by rw [Nat.mul_add, Nat.mul_one, hmul_pow 3 8]
    have hd : p * (1 + (1 + (p * (1 + 1) + 1) + 1)) ≤ 4 * p ^ 2 := by
      have h0 : 1 + (1 + (p * (1 + 1) + 1) + 1) ≤ 4 * p := by omega
      have hm := Nat.mul_le_mul_left p h0
      rw [Nat.mul_left_comm p 4 p, ← Nat.pow_two p] at hm; exact hm
    have h3_11 : 16 * p ^ 3 ≤ p ^ 11 := Nat.le_trans (bar_16_mul_pow W 3) (bar_pow_le (by omega))
    have h2_11 : 16 * p ^ 2 ≤ p ^ 11 := Nat.le_trans (bar_16_mul_pow W 2) (bar_pow_le (by omega))
    have h1_11 : 16 * p ≤ p ^ 11 :=
      Nat.le_trans (by simpa [Nat.pow_one] using bar_16_mul_pow W 1) (bar_pow_le (by omega))
    omega
  have hb : p * (2 * p ^ 11 + 1) + 1 ≤ 3 * p ^ 12 := by
    have h1 : p * (2 * p ^ 11 + 1) = 2 * p ^ 12 + p := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm p 2, show (12 : Nat) = 11 + 1 from rfl,
          Nat.pow_succ p 11, Nat.mul_comm (p ^ 11) p]
    have h1_12 : 16 * p ≤ p ^ 12 :=
      Nat.le_trans (by simpa [Nat.pow_one] using bar_16_mul_pow W 1) (bar_pow_le (by omega))
    omega
  have hc : 1 + p ^ 8 + 1 + (3 * p ^ 12) + 1 + 1 + 1 + (p * (1 + 1) + 1) + 1 + 1 ≤ 4 * p ^ 12 := by
    have h8_12 : 16 * p ^ 8 ≤ p ^ 12 := Nat.le_trans (bar_16_mul_pow W 8) (bar_pow_le (by omega))
    have h1_12 : 16 * p ≤ p ^ 12 :=
      Nat.le_trans (by simpa [Nat.pow_one] using bar_16_mul_pow W 1) (bar_pow_le (by omega))
    omega
  have hd : p * (4 * p ^ 12) ≤ p ^ 20 := by
    have hp13 : p * p ^ 12 = p ^ 13 := by rw [show (13 : Nat) = 12 + 1 from rfl, Nat.pow_succ p 12, Nat.mul_comm]
    rw [Nat.mul_left_comm p 4, hp13]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 4 ≤ 16))
      (Nat.le_trans (bar_16_mul_pow W 13) (bar_pow_le (by omega)))
  have hmid : p * ((p ^ 3 * (1 + p ^ 8) + 1 + 1 + 1 +
      (p * (1 + (1 + (p * (1 + 1) + 1) + 1)) + 1) + 1 + (p * (1 + 1) + 1) + 1) + 1) + 1 ≤ 3 * p ^ 12 :=
    Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left p (Nat.add_le_add_right ha 1)) 1) hb
  change p * (1 + p ^ 8 + 1 + (p * ((p ^ 3 * (1 + p ^ 8) + 1 + 1 + 1 +
      (p * (1 + (1 + (p * (1 + 1) + 1) + 1)) + 1) + 1 + (p * (1 + 1) + 1) + 1) + 1) + 1) +
      1 + 1 + 1 + (p * (1 + 1) + 1) + 1 + 1) ≤ p ^ 20
  exact Nat.le_trans (Nat.mul_le_mul_left p (by omega)) hd

/-- Helper: `Γ ⊢ ltVec (remConst W K P D) (constVec W P)` (exact remainder `< P`, zero branch). -/
private theorem frege_divConst_lt_rem {W M S₀ K P : Nat} {Γ : BForm} {D : BVec W}
    (hΓ : Γ.bSize ≤ M) (hD : D.maxSz M) (hM : 1 ≤ M) (hP : 1 ≤ P) (hPK : P < 2 ^ K)
    (hKW : 4 * K + 8 ≤ W) (hzD : ZeroAbove Γ D K S₀) :
    FDerives Γ (ltVec (remConst W K P D) (constVec W P))
      ((W + 16) ^ 36 * divConstUnit W M S₀) := by
  let S := 2 * K + 1
  let C := divConstMul K P
  let δ := C * P - 2 ^ S
  let Z := mulVecW D (constVec W C)
  let Q := divConst W K P D
  let Rz := lowBitsVec Z S
  let QP := mulVecW Q (constVec W P)
  let R := remConst W K P D
  let U := divConstUnit W M S₀
  let M1 := mulSz W M
  let M2 := mulSz W M1
  let M3 := addSz W M2
  let Msub := mulSz W (addSz W (addSz W M2))
  let Mtop := barSz W M2
  have hCspec := divConstMul_spec (K := K) hP
  have hδ_K : δ < 2 ^ K := by
    have h2 := hCspec.2.1; change divConstMul K P * P - 2 ^ (2 * K + 1) < 2 ^ K; omega
  have hM_M1 : M ≤ M1 := (le_mulSz W M).1
  have hM1_M2 : M1 ≤ M2 := (le_mulSz W M1).1
  have hM2_M3 : M2 ≤ M3 := (le_addSz W M2).1
  have hM3_sub : M3 ≤ Msub := Nat.le_trans (le_addSz W M3).1 (le_mulSz W _).1
  have hsub_mul_a2 : addSz W (addSz W (mulSz W Msub)) ≤ Mtop := addSz2_mulSz2_le_barSz W M2
  have hsub_mul_a1 : addSz W (mulSz W Msub) ≤ Mtop := Nat.le_trans (le_addSz W _).1 hsub_mul_a2
  have hsub_mul : mulSz W Msub ≤ Mtop := Nat.le_trans (le_addSz W _).1 hsub_mul_a1
  have hsub_top : Msub ≤ Mtop := Nat.le_trans (le_mulSz W Msub).1 hsub_mul
  have hM3_top : M3 ≤ Mtop := Nat.le_trans hM3_sub hsub_top
  have hM2_top : M2 ≤ Mtop := Nat.le_trans hM2_M3 hM3_top
  have hM_top : M ≤ Mtop := Nat.le_trans (Nat.le_trans hM_M1 hM1_M2) hM2_top
  have hU_top : barStep W Mtop ≤ U := Nat.le_add_left _ S₀
  have hS0U : S₀ ≤ U := Nat.le_add_right S₀ _
  have hM1_1 : 1 ≤ M1 := (le_mulSz W M).2.2
  have hM2_1 : 1 ≤ M2 := (le_mulSz W M1).2.2
  have hM3_1 : 1 ≤ M3 := (le_addSz W M2).2
  have hMsub_1 : 1 ≤ Msub := (le_mulSz W _).2.2
  have hMtop_1 : 1 ≤ Mtop := (le_barSz W M2).2
  have hD2 : D.maxSz M2 := maxSz_mono hD (Nat.le_trans hM_M1 hM1_M2)
  have hD3 : D.maxSz M3 := maxSz_mono hD2 hM2_M3
  have hDt : D.maxSz Mtop := maxSz_mono hD3 hM3_top
  have hZ1 : Z.maxSz M1 := maxSz_mulVecW_simple hD (maxSz_mono (maxSz_constVec W C) hM)
  have hQ1 : Q.maxSz M1 := maxSz_divConst hD hM K P
  have hRz1 : Rz.maxSz M1 := maxSz_lowBitsVec hZ1 hM1_1 S
  have hP1 : (constVec W P).maxSz M1 := maxSz_mono (maxSz_constVec W P) hM1_1
  have hQP2 : QP.maxSz M2 := maxSz_mulVecW_simple hQ1 hP1
  have hQP3 : QP.maxSz M3 := maxSz_mono hQP2 hM2_M3
  have hR3 : R.maxSz M3 := maxSz_remConst hD hM K P
  have hP3 : (constVec W P).maxSz M3 := maxSz_mono hP1 (Nat.le_trans hM1_M2 hM2_M3)
  -- First derive `ZeroAbove Γ R K` from `frege_divConst_not_lt` + `frege_zeroAbove_of_le`!
  have hnotlt := frege_divConst_not_lt hΓ hD hM hP hPK hKW hzD
  have hzR_Γ : ZeroAbove Γ R K (3 * (W + 16) ^ 24 * U) := by
    have hraw := (frege_zeroAbove_of_le (M := M2) (Nat.le_trans hΓ (Nat.le_trans hM_M1 hM1_M2))
      hQP2 hD2 hzD hnotlt).2
    refine zeroAbove_mono hraw (Nat.le_refl K) ?_
    have hrc7 : ruleCost7 (orderBound W M2) ≤ U :=
      Nat.le_trans (ruleCost7_orderBound_le_barStep (Nat.le_trans hM2_top
        (Nat.le_trans (le_barSz W Mtop).1 (le_addSz W _).1))) hU_top
    have h1 : (3 * W + 5) * (S₀ + ruleCost7 (orderBound W M2)) ≤ (W + 16) ^ 24 * U := by
      have ha : S₀ + ruleCost7 (orderBound W M2) ≤ 2 * U := by rw [Nat.two_mul]; exact Nat.add_le_add hS0U hrc7
      have hb : (3 * W + 5) * (2 * U) ≤ 6 * (W + 16) * U := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right U (by omega)
      have hc : 6 * (W + 16) ≤ (W + 16) ^ 24 :=
        Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 6 ≤ 16))
          (Nat.le_trans (by simpa [Nat.pow_one] using bar_16_mul_pow W 1) (bar_pow_le (by omega)))
      exact Nat.le_trans (Nat.mul_le_mul_left _ ha) (Nat.le_trans hb (Nat.mul_le_mul_right U hc))
    have heq : 3 * (W + 16) ^ 24 * U = 2 * ((W + 16) ^ 24 * U) + (W + 16) ^ 24 * U := by
      rw [show (3 : Nat) = 2 + 1 from rfl, Nat.add_mul 2 1, Nat.one_mul, Nat.add_mul _ _ U, Nat.mul_assoc 2]
    rw [heq]; exact Nat.add_le_add_left h1 _
  -- Context `Γ'' := Γ ∧ ¬ ltVec R (constVec W P)`.
  let χ := BForm.neg (ltVec R (constVec W P))
  let Γ'' := BForm.and Γ χ
  have hχ_sz : χ.bSize ≤ orderBound W M3 + 1 := by
    have h1 : (ltVec R (constVec W P)).bSize ≤ orderBound W M3 :=
      Nat.le_trans (bSize_ltVec_le hR3 hP3) (by
        dsimp only [orderBound]
        have := Nat.mul_le_mul (show W ≤ W + 1 by omega) (show 6 * M3 + 9 ≤ 8 * M3 + 18 by omega); omega)
    dsimp only [χ, BForm.bSize]; omega
  have hχ_sub : χ.bSize ≤ Msub :=
    Nat.le_trans hχ_sz (Nat.le_trans (by
      have := bar_m_add_orderBound_le_addSz W M3; omega : orderBound W M3 + 1 ≤ addSz W M3) (le_mulSz W _).1)
  have hΓ''_sub : Γ''.bSize ≤ Msub := by
    have h1 := bar_m_add_orderBound_le_addSz W M3
    have h2 : addSz W M3 + 1 ≤ mulSz W (addSz W M3) := by
      have ha : addSz W M3 ≤ mulSz W (addSz W M3) := (le_mulSz W _).1
      dsimp only [mulSz]; have hpos : 1 ≤ (W + 1) ^ 17 := Nat.pow_pos (by omega)
      have hmul : 2 * (addSz W M3 + 2) ≤ 4 * (26 * 256 ^ 2) * (W + 1) ^ 17 * (addSz W M3 + 2) :=
        Nat.mul_le_mul_right _ (Nat.le_trans (by omega : 2 ≤ 4 * (26 * 256 ^ 2))
          (Nat.le_mul_of_pos_right _ hpos))
      omega
    have hΓ3 : Γ.bSize ≤ M3 := Nat.le_trans hΓ (Nat.le_trans hM_M1 (Nat.le_trans hM1_M2 hM2_M3))
    have h2' : addSz W M3 + 1 ≤ Msub := h2
    dsimp only [Γ'', BForm.bSize]; omega
  have hΓ''_top : Γ''.bSize ≤ Mtop := Nat.le_trans hΓ''_sub hsub_top
  -- Derive `F := subVecW R P` with `P + F = R`, `ZeroAbove Γ'' F K`, and `G := (2^S - Rz) - 1`.
  let F := subVecW R (constVec W P)
  let G := subVecW (subVecW (constVec W (2 ^ S)) Rz) (constVec W 1)
  have hD_eq : FVecEq Γ'' (addVecW QP R) D (1 * U) := by
    rw [Nat.one_mul]
    refine fveceq_mono (frege_subVecW_add (M := Msub) hΓ''_sub (maxSz_mono hQP3 hM3_sub)
      (maxSz_mono hD3 hM3_sub)).2 ?_
    have hW2 : W + 2 ≤ (W + 16) ^ 12 :=
      Nat.le_trans (by omega : W + 2 ≤ W + 16)
        (by simpa [Nat.pow_one] using bar_pow_le (W := W) (show 1 ≤ 12 by omega))
    exact Nat.le_trans (mul_ruleCost7_le_barStep hW2
      (addSz_mono (Nat.le_trans hsub_top (le_barSz W Mtop).1))) hU_top
  have hR_eq : FVecEq Γ'' (addVecW (constVec W P) F) R (1 * U) := by
    rw [Nat.one_mul]
    refine fveceq_mono (frege_subVecW_add (M := Msub) hΓ''_sub (maxSz_mono hP3 hM3_sub)
      (maxSz_mono hR3 hM3_sub)).2 ?_
    have hW2 : W + 2 ≤ (W + 16) ^ 12 :=
      Nat.le_trans (by omega : W + 2 ≤ W + 16)
        (by simpa [Nat.pow_one] using bar_pow_le (W := W) (show 1 ≤ 12 by omega))
    exact Nat.le_trans (mul_ruleCost7_le_barStep hW2
      (addSz_mono (Nat.le_trans hsub_top (le_barSz W Mtop).1))) hU_top
  have hnotltR : FDerives Γ'' χ (1 * U) := by
    rw [Nat.one_mul]
    refine (fderives_andER (fderives_id Γ'')).mono ?_
    have hrc : ruleCost Msub ≤ U :=
      Nat.le_trans (ruleCost_le_barStep (Nat.le_trans hsub_top
        (Nat.le_trans (le_barSz W Mtop).1 (le_addSz W _).1))) hU_top
    dsimp only [ruleCost, BForm.bSize] at hrc hΓ''_sub hχ_sub ⊢; omega
  have hzR'' : ZeroAbove Γ'' R K (4 * (W + 16) ^ 24 * U) := by
    have hraw := zeroAbove_weaken_andL (M := Msub)
      (Nat.le_trans hΓ (Nat.le_trans hM_M1 (Nat.le_trans hM1_M2 (Nat.le_trans hM2_M3 hM3_sub))))
      hχ_sub (maxSz_mono hR3 hM3_sub)
      (Nat.le_trans (barStep_mono (Nat.le_trans (addSz_le_mulSz W Msub) hsub_mul)) hU_top) hzR_Γ
    refine zeroAbove_mono hraw (Nat.le_refl K) ?_
    have hpos : 1 ≤ (W + 16) ^ 24 := Nat.pow_pos (show 0 < W + 16 by omega)
    have heq : 4 * (W + 16) ^ 24 * U = 3 * (W + 16) ^ 24 * U + (W + 16) ^ 24 * U := by
      rw [show (4 : Nat) = 3 + 1 from rfl, Nat.add_mul 3 1, Nat.one_mul, Nat.add_mul _ _ U]
    rw [heq]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_left U hpos) _
  have hzF : ZeroAbove Γ'' F K ((W + 16) ^ 26 * U) := by
    have hraw := (frege_zeroAbove_of_le (M := Msub) hΓ''_sub (maxSz_mono hP3 hM3_sub)
      (maxSz_mono hR3 hM3_sub) hzR'' hnotltR).2
    refine zeroAbove_mono hraw (Nat.le_refl K) ?_
    have hrc7 : ruleCost7 (orderBound W Msub) ≤ U :=
      Nat.le_trans (ruleCost7_orderBound_le_barStep (Nat.le_trans hsub_top
        (Nat.le_trans (le_barSz W Mtop).1 (le_addSz W _).1))) hU_top
    have hpos24 : 1 ≤ (W + 16) ^ 24 := Nat.pow_pos (show 0 < W + 16 by omega)
    have h1 : 4 * (W + 16) ^ 24 * U + ruleCost7 (orderBound W Msub) ≤ 5 * (W + 16) ^ 24 * U := by
      have heq : 5 * (W + 16) ^ 24 * U = 4 * (W + 16) ^ 24 * U + (W + 16) ^ 24 * U := by
        rw [show (5 : Nat) = 4 + 1 from rfl, Nat.add_mul 4 1, Nat.one_mul, Nat.add_mul _ _ U]
      rw [heq]; exact Nat.add_le_add_left (Nat.le_trans hrc7 (Nat.le_mul_of_pos_left U hpos24)) _
    have h2 : (3 * W + 5) * (5 * (W + 16) ^ 24 * U) ≤ 15 * (W + 16) ^ 25 * U := by
      have hp25 : (W + 16) ^ 25 = (W + 16) * (W + 16) ^ 24 := by
        rw [show (25 : Nat) = 24 + 1 from rfl, Nat.pow_succ (W + 16) 24, Nat.mul_comm]
      have h3w : (3 * W + 5) * 5 ≤ 15 * (W + 16) := by omega
      rw [← Nat.mul_assoc, ← Nat.mul_assoc (3 * W + 5) 5, hp25, ← Nat.mul_assoc 15]
      exact Nat.mul_le_mul_right U (Nat.mul_le_mul_right ((W + 16) ^ 24) h3w)
    have ha : 2 * (1 * U) ≤ (W + 16) ^ 25 * U := by
      rw [Nat.one_mul]; exact Nat.mul_le_mul_right U (Nat.le_trans (by omega : 2 ≤ W + 16)
        (by simpa [Nat.pow_one] using bar_pow_le (W := W) (show 1 ≤ 25 by omega)))
    have heq : 16 * (W + 16) ^ 25 * U = (W + 16) ^ 25 * U + 15 * (W + 16) ^ 25 * U := by
      rw [show (16 : Nat) = 1 + 15 from rfl, Nat.add_mul 1 15, Nat.one_mul, Nat.add_mul _ _ U]
    exact Nat.le_trans (Nat.add_le_add ha (Nat.le_trans (Nat.mul_le_mul_left _ h1) h2))
      (by rw [← heq]; exact Nat.mul_le_mul_right U (bar_16_mul_pow W 25))
  -- Decompose `Rz < 2 ^ S` via `frege_lt_of_zeroAbove` + `frege_lt_decomp`: `2 ^ S = Rz + (1 + G)`.
  have hzRz : ZeroAbove Γ'' Rz S (1 * U) := by
    rw [Nat.one_mul]
    exact zeroAbove_mono (zeroAbove_lowBitsVec Z hΓ''_top S) (Nat.le_refl S)
      (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W Mtop).1 (le_addSz W _).1)) hU_top)
  have hltRz : FDerives Γ'' (ltVec Rz (constVec W (2 ^ S))) ((W + 16) ^ 2 * U) := by
    have hraw := frege_lt_of_zeroAbove hΓ''_top (maxSz_mono hRz1 (Nat.le_trans hM1_M2 hM2_top)) hMtop_1
      (K := S) (S := 1 * U) (by dsimp only [S]; omega) hzRz
    refine hraw.mono ?_
    have hrc7 : ruleCost7 (orderBound W Mtop) ≤ U :=
      Nat.le_trans (ruleCost7_orderBound_le_barStep (Nat.le_trans (le_barSz W Mtop).1 (le_addSz W _).1)) hU_top
    have h1 : 1 * U + ruleCost7 (orderBound W Mtop) ≤ 2 * U := by
      rw [Nat.one_mul, Nat.two_mul]; exact Nat.add_le_add_left hrc7 U
    have h2 : (W + 1) * (2 * U) ≤ 2 * (W + 16) * U := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right U (by omega)
    have h3 : 2 * (W + 16) ≤ (W + 16) ^ 2 :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ 16)) (by simpa [Nat.pow_one] using bar_16_mul_pow W 1)
    exact Nat.le_trans (Nat.mul_le_mul_left (W + 1) h1) (Nat.le_trans h2 (Nat.mul_le_mul_right U h3))
  have hz2S : ZeroAbove Γ'' (constVec W (2 ^ S)) (2 * K + 2) (1 * U) := by
    rw [Nat.one_mul]
    have hlt : 2 ^ S < 2 ^ (2 * K + 2) := two_pow_lt_two_pow (by dsimp only [S]; omega)
    exact zeroAbove_mono (zeroAbove_constVec hΓ''_top (2 ^ S) (2 * K + 2) hlt) (Nat.le_refl _)
      (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W Mtop).1 (le_addSz W _).1)) hU_top)
  have hdecG := frege_lt_decomp hΓ''_sub (maxSz_mono hRz1 (Nat.le_trans hM1_M2 (Nat.le_trans hM2_M3 hM3_sub)))
    (maxSz_mono (maxSz_constVec W (2 ^ S)) hMsub_1) hMsub_1 (by omega : 1 ≤ W) hz2S hltRz
  have hdecG_b : 100 * (W + 16) ^ 3 * (1 * U + (W + 16) ^ 2 * U + ringStep W (addSz W (addSz W Msub))) ≤
      (W + 16) ^ 8 * U := by
    have hr : ringStep W (addSz W (addSz W Msub)) ≤ U :=
      Nat.le_trans (ringStep_le_barStep (Nat.le_trans (addSz_mono (addSz_mono hsub_top))
        (Nat.le_trans (le_mulSz W _).1 (Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1)))) hU_top
    have hpos2 : 1 ≤ (W + 16) ^ 2 := Nat.pow_pos (show 0 < W + 16 by omega)
    have hsum : 1 * U + (W + 16) ^ 2 * U + ringStep W (addSz W (addSz W Msub)) ≤ 3 * (W + 16) ^ 2 * U := by
      have heq : 3 * (W + 16) ^ 2 * U = (W + 16) ^ 2 * U + (W + 16) ^ 2 * U + (W + 16) ^ 2 * U := by
        rw [show (3 : Nat) = 1 + 1 + 1 from rfl, Nat.add_mul 2 1, Nat.add_mul 1 1, Nat.one_mul,
            Nat.add_mul _ _ U, Nat.add_mul _ _ U]
      rw [heq]
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right U hpos2) (Nat.le_refl _))
        (Nat.le_trans hr (Nat.le_mul_of_pos_left U hpos2))
    have hmul : 100 * (W + 16) ^ 3 * (3 * (W + 16) ^ 2) = 300 * (W + 16) ^ 5 := by
      have hp : (W + 16) ^ 3 * (W + 16) ^ 2 = (W + 16) ^ 5 := (Nat.pow_add (W + 16) 3 2).symm
      rw [← Nat.mul_assoc, Nat.mul_right_comm 100 ((W + 16) ^ 3) 3, Nat.mul_assoc (100 * 3), hp]
    have h300 : 300 * (W + 16) ^ 5 ≤ (W + 16) ^ 8 := by
      have ha := bar_16_mul_pow W 5; have hb := bar_16_mul_pow W 6; have hc := bar_16_mul_pow W 7
      have hle : 300 * (W + 16) ^ 5 ≤ 16 * (16 * (16 * (W + 16) ^ 5)) := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
      exact Nat.le_trans hle (Nat.le_trans (Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left 16 ha))
        (Nat.le_trans (Nat.mul_le_mul_left 16 hb) hc))
    exact Nat.le_trans (Nat.mul_le_mul_left _ hsum)
      (by rw [← Nat.mul_assoc, hmul]; exact Nat.mul_le_mul_right U h300)
  have hzG : ZeroAbove Γ'' G (2 * K + 2) ((W + 16) ^ 8 * U) :=
    zeroAbove_mono hdecG.1 (Nat.le_refl _) hdecG_b
  have h2S_eq : FVecEq Γ'' (constVec W (2 ^ S)) (addVecW Rz (addVecW (constVec W 1) G)) ((W + 16) ^ 8 * U) :=
    fveceq_mono hdecG.2 hdecG_b
  -- Size bounds at `Msub` / `mulSz W Msub` / `Mtop` (ZERO `barSz` unfolding!)
  have hF_sub : F.maxSz Msub :=
    maxSz_mono (maxSz_subVecW_simple hR3 hP3) (le_mulSz W _).1
  have hG_sub : G.maxSz Msub :=
    maxSz_mono (maxSz_subVecW_simple (maxSz_subVecW_simple (maxSz_mono (maxSz_constVec W (2 ^ S)) hM3_1)
      (maxSz_mono hRz1 (Nat.le_trans hM1_M2 hM2_M3))) (maxSz_mono (maxSz_constVec W 1) (le_addSz W M3).2))
      (addSz_le_mulSz W _)
  have hD2S_s : (mulVecW D (constVec W (2 ^ S))).maxSz Msub :=
    maxSz_mono (maxSz_mulVecW_simple hD (maxSz_mono (maxSz_constVec W (2 ^ S)) hM))
      (Nat.le_trans hM1_M2 (Nat.le_trans hM2_M3 hM3_sub))
  have hDδ_s : (mulVecW D (constVec W δ)).maxSz Msub :=
    maxSz_mono (maxSz_mulVecW_simple hD (maxSz_mono (maxSz_constVec W δ) hM))
      (Nat.le_trans hM1_M2 (Nat.le_trans hM2_M3 hM3_sub))
  have hRzP_s : (mulVecW Rz (constVec W P)).maxSz Msub :=
    maxSz_mono (maxSz_mulVecW_simple hRz1 hP1) (Nat.le_trans hM2_M3 hM3_sub)
  have hPRz_s : (mulVecW (constVec W P) Rz).maxSz Msub :=
    maxSz_mono (maxSz_mulVecW_simple hP1 hRz1) (Nat.le_trans hM2_M3 hM3_sub)
  have hP2S_s : (mulVecW (constVec W P) (constVec W (2 ^ S))).maxSz Msub :=
    maxSz_mono (maxSz_mulVecW_simple hP1 (maxSz_mono (maxSz_constVec W (2 ^ S)) hM1_1))
      (Nat.le_trans hM2_M3 hM3_sub)
  have hP1_s : (mulVecW (constVec W P) (constVec W 1)).maxSz Msub :=
    maxSz_mono (maxSz_mulVecW_simple hP1 (maxSz_mono (maxSz_constVec W 1) hM1_1))
      (Nat.le_trans hM2_M3 hM3_sub)
  have hQP2S_m : (mulVecW QP (constVec W (2 ^ S))).maxSz (mulSz W Msub) :=
    maxSz_mulVecW_simple (maxSz_mono hQP3 hM3_sub) (maxSz_mono (maxSz_constVec W (2 ^ S)) hMsub_1)
  have hF2S_m : (mulVecW F (constVec W (2 ^ S))).maxSz (mulSz W Msub) :=
    maxSz_mulVecW_simple hF_sub (maxSz_mono (maxSz_constVec W (2 ^ S)) hMsub_1)
  have hPG_m : (mulVecW (constVec W P) G).maxSz (mulSz W Msub) :=
    maxSz_mulVecW_simple (maxSz_mono hP3 hM3_sub) hG_sub
  have hPF_m : (addVecW (constVec W P) F).maxSz (addSz W Msub) :=
    maxSz_addVecW_simple (maxSz_mono hP3 hM3_sub) hF_sub
  have hQPPF_m : (addVecW QP (addVecW (constVec W P) F)).maxSz (mulSz W Msub) :=
    maxSz_mono (maxSz_addVecW_simple (maxSz_mono hQP3 (Nat.le_trans hM3_sub (le_addSz W Msub).1)) hPF_m)
      (Nat.le_trans (le_addSz W (addSz W (addSz W Msub))).1 (addSz3_le_mulSz W Msub))
  have h1G_m : (addVecW (constVec W 1) G).maxSz (addSz W Msub) :=
    maxSz_addVecW_simple (maxSz_mono (maxSz_constVec W 1) hMsub_1) hG_sub
  have hRz1G_m : (addVecW Rz (addVecW (constVec W 1) G)).maxSz (mulSz W Msub) :=
    maxSz_mono (maxSz_addVecW_simple (maxSz_mono hRz1 (Nat.le_trans hM1_M2
        (Nat.le_trans hM2_M3 (Nat.le_trans hM3_sub (le_addSz W Msub).1)))) h1G_m)
      (Nat.le_trans (le_addSz W (addSz W (addSz W Msub))).1 (addSz3_le_mulSz W Msub))
  have hF2S_Dδ_m : (addVecW (mulVecW F (constVec W (2 ^ S))) (mulVecW D (constVec W δ))).maxSz
      (addSz W (mulSz W Msub)) :=
    maxSz_addVecW_simple hF2S_m (maxSz_mono hDδ_s (le_mulSz W Msub).1)
  have hP2S_F2S_m : (addVecW (mulVecW (constVec W P) (constVec W (2 ^ S)))
      (mulVecW F (constVec W (2 ^ S)))).maxSz (addSz W (mulSz W Msub)) :=
    maxSz_addVecW_simple (maxSz_mono hP2S_s (le_mulSz W Msub).1) hF2S_m
  have hP_PG_m : (addVecW (constVec W P) (mulVecW (constVec W P) G)).maxSz (addSz W (mulSz W Msub)) :=
    maxSz_addVecW_simple (maxSz_mono hP3 (Nat.le_trans hM3_sub (le_mulSz W Msub).1)) hPG_m
  have hTail_m : (addVecW (mulVecW (constVec W P) G)
      (addVecW (mulVecW F (constVec W (2 ^ S))) (mulVecW D (constVec W δ)))).maxSz
      (addSz W (addSz W (mulSz W Msub))) :=
    maxSz_addVecW_simple (maxSz_mono hPG_m (le_addSz W _).1) hF2S_Dδ_m
  have hKeyL_m : (addVecW (mulVecW D (constVec W (2 ^ S))) (mulVecW D (constVec W δ))).maxSz (mulSz W Msub) :=
    maxSz_mono (maxSz_addVecW_simple hD2S_s hDδ_s) (addSz_le_mulSz W Msub)
  have hKeyR_m : (addVecW (mulVecW QP (constVec W (2 ^ S))) (mulVecW Rz (constVec W P))).maxSz
      (addSz W (mulSz W Msub)) :=
    maxSz_addVecW_simple hQP2S_m (maxSz_mono hRzP_s (le_mulSz W Msub).1)
  have hKey'' : FVecEq Γ'' (addVecW (mulVecW D (constVec W (2 ^ S))) (mulVecW D (constVec W δ)))
      (addVecW (mulVecW QP (constVec W (2 ^ S))) (mulVecW Rz (constVec W P)))
      ((20 * (W + 16) ^ 4 + 1) * U) := by
    have hraw := fveceq_weaken_andL (M := addSz W (mulSz W Msub))
      (Nat.le_trans hΓ (Nat.le_trans (Nat.le_trans hM_M1 (Nat.le_trans hM1_M2 (Nat.le_trans hM2_M3 hM3_sub)))
        (Nat.le_trans (le_mulSz W Msub).1 (le_addSz W _).1)))
      (Nat.le_trans hχ_sub (Nat.le_trans (le_mulSz W Msub).1 (le_addSz W _).1))
      (maxSz_mono hKeyL_m (le_addSz W _).1) hKeyR_m (Nat.le_trans (barStep_mono hsub_mul_a2) hU_top)
      (frege_divConst_key_eq (S₀ := S₀) hΓ hD hM hP hPK hKW)
    refine fveceq_mono hraw ?_
    rw [Nat.add_mul (20 * (W + 16) ^ 4) 1 U, Nat.one_mul]; exact Nat.le_refl _
  -- Apply `frege_divConst_lt_rem_eq` at `Mtop`!
  have hMsub_mul_eq : mulSz W (mulSz W Msub) = Mtop := rfl
  have hPTail_t : (addVecW (constVec W P) (addVecW (mulVecW (constVec W P) G)
      (addVecW (mulVecW F (constVec W (2 ^ S))) (mulVecW D (constVec W δ))))).maxSz Mtop :=
    maxSz_mono (maxSz_addVecW_simple (maxSz_mono hP3 (Nat.le_trans hM3_sub
        (Nat.le_trans (le_mulSz W Msub).1 (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1)))) hTail_m)
      (hMsub_mul_eq ▸ addSz3_le_mulSz W (mulSz W Msub))
  have hCan0 := frege_divConst_lt_rem_eq hΓ''_top hMtop_1 hU_top hDt (maxSz_mono hQP3 hM3_top)
    (maxSz_mono hR3 hM3_top) (maxSz_mono hF_sub hsub_top) (maxSz_mono hRz1 (Nat.le_trans hM1_M2 hM2_top))
    (maxSz_mono hG_sub hsub_top) (maxSz_mono (maxSz_constVec W (2 ^ S)) hMtop_1) (maxSz_mono hP3 hM3_top)
    (maxSz_mono hPF_m (Nat.le_trans (addSz_le_mulSz W Msub) hsub_mul))
    (maxSz_mono (maxSz_addVecW_simple hQP3 hR3) (Nat.le_trans (le_mulSz W _).1 hsub_top))
    (maxSz_mono hQPPF_m hsub_mul) (maxSz_mono hD2S_s hsub_top) (maxSz_mono hDδ_s hsub_top)
    (maxSz_mono hQP2S_m hsub_mul) (maxSz_mono hP2S_s hsub_top) (maxSz_mono hF2S_m hsub_mul)
    (maxSz_mono hRzP_s hsub_top) (maxSz_mono hPRz_s hsub_top) (maxSz_mono hP1_s hsub_top)
    (maxSz_mono hPG_m hsub_mul)
    (maxSz_mono (maxSz_mulVecW_simple (maxSz_mono hPF_m (addSz_le_mulSz W Msub))
      (maxSz_mono (maxSz_constVec W (2 ^ S)) (le_mulSz W Msub).2.2)) (Nat.le_of_eq hMsub_mul_eq))
    (maxSz_mono (maxSz_mulVecW_simple hQPPF_m (maxSz_mono (maxSz_constVec W (2 ^ S)) (le_mulSz W Msub).2.2))
      (Nat.le_of_eq hMsub_mul_eq))
    (maxSz_mono hP2S_F2S_m hsub_mul_a1) (maxSz_mono hF2S_Dδ_m hsub_mul_a1)
    (maxSz_mono (maxSz_addVecW_simple (maxSz_mono hP2S_s (Nat.le_trans (le_mulSz W Msub).1 (le_addSz W _).1))
      hF2S_Dδ_m) hsub_mul_a2)
    (maxSz_mono (maxSz_addVecW_simple (maxSz_mono hQP2S_m (le_addSz W _).1) hP2S_F2S_m) hsub_mul_a2)
    (maxSz_mono (maxSz_addVecW_simple hP2S_F2S_m (maxSz_mono hDδ_s (Nat.le_trans (le_mulSz W Msub).1 (le_addSz W _).1)))
      hsub_mul_a2)
    (maxSz_mono hKeyL_m hsub_mul) (maxSz_mono hKeyR_m hsub_mul_a1)
    (maxSz_mono h1G_m (Nat.le_trans (addSz_le_mulSz W Msub) hsub_mul)) (maxSz_mono hRz1G_m hsub_mul)
    (maxSz_mono (maxSz_mulVecW_simple (maxSz_mono hP3 (Nat.le_trans hM3_sub (le_mulSz W Msub).1))
      (maxSz_mono h1G_m (addSz_le_mulSz W Msub))) (Nat.le_of_eq hMsub_mul_eq))
    (maxSz_mono (maxSz_mulVecW_simple (maxSz_mono hP3 (Nat.le_trans hM3_sub (le_mulSz W Msub).1)) hRz1G_m)
      (Nat.le_of_eq hMsub_mul_eq))
    (maxSz_mono (maxSz_addVecW_simple (maxSz_mono hP1_s (le_mulSz W Msub).1) hPG_m) hsub_mul_a1)
    (maxSz_mono hP_PG_m hsub_mul_a1)
    (maxSz_mono (maxSz_addVecW_simple (maxSz_mono hPRz_s (Nat.le_trans (le_mulSz W Msub).1 (le_addSz W _).1))
      hP_PG_m) hsub_mul_a2)
    (maxSz_mono (maxSz_addVecW_simple (maxSz_mono hRzP_s (Nat.le_trans (le_mulSz W Msub).1 (le_addSz W _).1))
      hP_PG_m) hsub_mul_a2)
    (maxSz_mono (maxSz_addVecW_simple hP_PG_m hF2S_Dδ_m) hsub_mul_a2)
    hPTail_t hD_eq hR_eq h2S_eq hKey''
  -- `ZeroAbove` for `Tail := P * G + (F * 2 ^ S + D * δ)` at cutoff `3 * K + 4 < W`:
  have hzP'' : ZeroAbove Γ'' (constVec W P) K (1 * U) := by
    rw [Nat.one_mul]
    exact zeroAbove_mono (zeroAbove_constVec hΓ''_top P K hPK) (Nat.le_refl K)
      (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W Mtop).1 (le_addSz W _).1)) hU_top)
  have hzD'' : ZeroAbove Γ'' D K (2 * U) :=
    zeroAbove_mono (zeroAbove_weaken_andL (M := Msub)
      (Nat.le_trans hΓ (Nat.le_trans hM_M1 (Nat.le_trans hM1_M2 (Nat.le_trans hM2_M3 hM3_sub))))
      hχ_sub (maxSz_mono hD3 hM3_sub)
      (Nat.le_trans (barStep_mono (Nat.le_trans (addSz_le_mulSz W Msub) hsub_mul)) hU_top) hzD)
      (Nat.le_refl K) (by rw [Nat.two_mul]; exact Nat.add_le_add_right hS0U U)
  have hzδ'' : ZeroAbove Γ'' (constVec W δ) K (1 * U) := by
    rw [Nat.one_mul]
    exact zeroAbove_mono (zeroAbove_constVec hΓ''_top δ K hδ_K) (Nat.le_refl K)
      (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W Mtop).1 (le_addSz W _).1)) hU_top)
  have hzDδ'' : ZeroAbove Γ'' (mulVecW D (constVec W δ)) (3 * K + 2) (4 * (W + 16) ^ 30 * U) := by
    have hraw := zeroAbove_mulVecW_u hΓ''_top hDt (maxSz_mono (maxSz_constVec W δ) hMtop_1) hMtop_1 hU_top hzD'' hzδ''
    refine zeroAbove_mono hraw (by omega) (Nat.mul_le_mul_right U ?_)
    have h4_30 : (W + 16) ^ 4 ≤ (W + 16) ^ 30 := bar_pow_le (by omega)
    have hpos : 1 ≤ (W + 16) ^ 30 := Nat.pow_pos (show 0 < W + 16 by omega); omega
  have hzF2S'' : ZeroAbove Γ'' (mulVecW F (constVec W (2 ^ S))) (3 * K + 2) (4 * (W + 16) ^ 30 * U) := by
    have hraw := zeroAbove_mulVecW_u hΓ''_top (maxSz_mono hF_sub hsub_top)
      (maxSz_mono (maxSz_constVec W (2 ^ S)) hMtop_1) hMtop_1 hU_top hzF hz2S
    refine zeroAbove_mono hraw (by omega) (Nat.mul_le_mul_right U ?_)
    have hp30 : (W + 16) ^ 4 * (W + 16) ^ 26 = (W + 16) ^ 30 := (Nat.pow_add (W + 16) 4 26).symm
    have hpos26 : 1 ≤ (W + 16) ^ 26 := Nat.pow_pos (show 0 < W + 16 by omega)
    have hpos30 : 1 ≤ (W + 16) ^ 30 := Nat.pow_pos (show 0 < W + 16 by omega)
    have h1 : (W + 16) ^ 4 * ((W + 16) ^ 26 + 1) ≤ 2 * (W + 16) ^ 30 := by
      have ha : (W + 16) ^ 26 + 1 ≤ 2 * (W + 16) ^ 26 := by omega
      have hb := Nat.mul_le_mul_left ((W + 16) ^ 4) ha
      rw [Nat.mul_left_comm ((W + 16) ^ 4) 2, hp30] at hb; exact hb
    omega
  have hzFD'' : ZeroAbove Γ'' (addVecW (mulVecW F (constVec W (2 ^ S))) (mulVecW D (constVec W δ)))
      (3 * K + 3) (2 * (W + 16) ^ 31 * U) := by
    have hraw := zeroAbove_addVecW_u hΓ''_top (maxSz_mono hF2S_m hsub_mul) (maxSz_mono hDδ_s hsub_top)
      hU_top hzF2S'' hzDδ''
    refine zeroAbove_mono hraw (Nat.le_refl _) (Nat.mul_le_mul_right U ?_)
    have hpos30 : 1 ≤ (W + 16) ^ 30 := Nat.pow_pos (show 0 < W + 16 by omega)
    have h16 : 16 * (W + 16) ^ 30 ≤ (W + 16) ^ 31 := bar_16_mul_pow W 30
    omega
  have hzPG'' : ZeroAbove Γ'' (mulVecW (constVec W P) G) (3 * K + 3) (2 * (W + 16) ^ 31 * U) := by
    have hraw := zeroAbove_mulVecW_u hΓ''_top (maxSz_mono hP3 hM3_top) (maxSz_mono hG_sub hsub_top)
      hMtop_1 hU_top hzP'' hzG
    refine zeroAbove_mono hraw (by omega) (Nat.mul_le_mul_right U ?_)
    have hp12 : (W + 16) ^ 4 * (W + 16) ^ 8 = (W + 16) ^ 12 := (Nat.pow_add (W + 16) 4 8).symm
    have hpos8 : 1 ≤ (W + 16) ^ 8 := Nat.pow_pos (show 0 < W + 16 by omega)
    have h1 : (W + 16) ^ 4 * (1 + (W + 16) ^ 8) ≤ 2 * (W + 16) ^ 12 := by
      have ha : 1 + (W + 16) ^ 8 ≤ 2 * (W + 16) ^ 8 := by omega
      have hb := Nat.mul_le_mul_left ((W + 16) ^ 4) ha
      rw [Nat.mul_left_comm ((W + 16) ^ 4) 2, hp12] at hb; exact hb
    have h12_31 : 16 * (W + 16) ^ 12 ≤ (W + 16) ^ 31 :=
      Nat.le_trans (bar_16_mul_pow W 12) (bar_pow_le (by omega))
    have hpos31 : 1 ≤ (W + 16) ^ 31 := Nat.pow_pos (show 0 < W + 16 by omega)
    omega
  have hzTail : ZeroAbove Γ'' (addVecW (mulVecW (constVec W P) G)
      (addVecW (mulVecW F (constVec W (2 ^ S))) (mulVecW D (constVec W δ))))
      (3 * K + 4) ((W + 16) ^ 32 * U) := by
    have hraw := zeroAbove_addVecW_u hΓ''_top (maxSz_mono hPG_m hsub_mul) (maxSz_mono hF2S_Dδ_m hsub_mul_a1)
      hU_top hzPG'' hzFD''
    refine zeroAbove_mono hraw (Nat.le_refl _) (Nat.mul_le_mul_right U ?_)
    have hpos31 : 1 ≤ (W + 16) ^ 31 := Nat.pow_pos (show 0 < W + 16 by omega)
    have h16 : 16 * (W + 16) ^ 31 ≤ (W + 16) ^ 32 := bar_16_mul_pow W 31
    omega
  have hzP_4 : ZeroAbove Γ'' (constVec W P) (3 * K + 4) ((W + 16) ^ 32 * U) :=
    zeroAbove_mono hzP'' (by omega) (Nat.mul_le_mul_right U (Nat.pow_pos (show 0 < W + 16 by omega)))
  -- `Γ'' ⊢ ltVec (zeroVec W) (constVec W P)` via `frege_ltVec_constVec_true`!
  have hlt0P : FDerives Γ'' (ltVec (zeroVec W) (constVec W P)) ((W + 16) ^ 32 * U) := by
    have h0eq : constVec W 0 = zeroVec W := by funext j; simp [constVec, zeroVec]
    have hPW : P < 2 ^ W := Nat.lt_trans hPK (two_pow_lt_two_pow (by omega))
    have hraw := frege_ltVec_constVec_true (W := W) (a := 0) (b := P) hΓ''_top hMtop_1 (by omega) hPW
    rw [h0eq] at hraw
    refine hraw.mono ?_
    have h1 : 10 ^ 12 * ((orderBound W Mtop) ^ 2 + 1) ≤ U :=
      Nat.le_trans (constCost_le_barStep (Nat.le_trans (orderBound_bounds W Mtop).2.2
        (Nat.le_trans (le_addSz W _).1 (Nat.le_trans (le_mulSz W _).1
          (Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1))))) hU_top
    exact Nat.le_trans h1 (Nat.le_mul_of_pos_left U (Nat.pow_pos (show 0 < W + 16 by omega)))
  have hCan0_32 : FVecEq Γ'' (zeroVec W) (addVecW (constVec W P) (addVecW (mulVecW (constVec W P) G)
      (addVecW (mulVecW F (constVec W (2 ^ S))) (mulVecW D (constVec W δ))))) ((W + 16) ^ 32 * U) :=
    fveceq_mono hCan0 (Nat.mul_le_mul_right U (bar_pow_le (by omega)))
  have hcontra := frege_contra_of_lt_eq_add hΓ''_top (maxSz_mono (maxSz_zeroVec W) hMtop_1)
    (maxSz_mono hP3 hM3_top) (maxSz_mono hTail_m hsub_mul_a2) hMtop_1
    (by omega : 3 * K + 4 < W) hzP_4 hzTail hlt0P hCan0_32
  have hlt0PSz : (ltVec (zeroVec W) (constVec W P)).bSize ≤ orderBound W Mtop :=
    Nat.le_trans (bSize_ltVec_le (maxSz_mono (maxSz_zeroVec W) hMtop_1) (maxSz_mono hP3 hM3_top)) (by
      dsimp only [orderBound]
      have := Nat.mul_le_mul (show W ≤ W + 1 by omega) (show 6 * Mtop + 9 ≤ 8 * Mtop + 18 by omega); omega)
  have hni := fderives_neg_intro (M := orderBound W Mtop)
    (Nat.le_trans hΓ (Nat.le_trans hM_top (orderBound_bounds W Mtop).1))
    (Nat.le_trans hχ_sub (Nat.le_trans hsub_top (orderBound_bounds W Mtop).1))
    hlt0PSz hcontra.1 hcontra.2
  have hdne := fderives_dne hni
  refine hdne.mono ?_
  have hrc : ruleCost (orderBound W Mtop) ≤ U :=
    Nat.le_trans (by dsimp only [ruleCost, ruleCost7]; omega)
      (Nat.le_trans (ruleCost7_orderBound_le_barStep (Nat.le_trans (le_barSz W Mtop).1 (le_addSz W _).1)) hU_top)
  have hrc7 : ruleCost7 (orderBound W (addSz W Mtop)) ≤ U :=
    Nat.le_trans (ruleCost7_orderBound_le_barStep (addSz_mono (le_barSz W Mtop).1)) hU_top
  have hltR_sz : (ltVec R (constVec W P)).bSize ≤ orderBound W Mtop :=
    Nat.le_trans (bSize_ltVec_le (maxSz_mono hR3 hM3_top) (maxSz_mono hP3 hM3_top)) (by
      dsimp only [orderBound]
      have := Nat.mul_le_mul (show W ≤ W + 1 by omega) (show 6 * Mtop + 9 ≤ 8 * Mtop + 18 by omega); omega)
  have hlin_dne : 20 * Γ.bSize + 20 * (ltVec R (constVec W P)).bSize + 40 ≤ U := by
    have hΓo : Γ.bSize ≤ orderBound W Mtop := Nat.le_trans hΓ (Nat.le_trans hM_top (orderBound_bounds W Mtop).1)
    exact Nat.le_trans (by dsimp only [ruleCost]; omega : _ ≤ ruleCost (orderBound W Mtop)) hrc
  let p := W + 16
  have hpos32 : 1 ≤ p ^ 32 := Nat.pow_pos (show 0 < p by dsimp only [p]; omega)
  have hpos33 : 1 ≤ p ^ 33 := Nat.pow_pos (show 0 < p by dsimp only [p]; omega)
  have h1 : 2 * (p ^ 32 * U) + 4 * ruleCost7 (orderBound W (addSz W Mtop)) ≤ 6 * p ^ 32 * U := by
    have h4 : 4 * ruleCost7 (orderBound W (addSz W Mtop)) ≤ 4 * p ^ 32 * U := by
      rw [Nat.mul_assoc 4]; exact Nat.mul_le_mul_left 4 (Nat.le_trans hrc7 (Nat.le_mul_of_pos_left U hpos32))
    have heq : 6 * p ^ 32 * U = 2 * (p ^ 32 * U) + 4 * p ^ 32 * U := by
      rw [show (6 : Nat) = 2 + 4 from rfl, Nat.add_mul 2 4, Nat.add_mul _ _ U, Nat.mul_assoc 2]
    rw [heq]; exact Nat.add_le_add_left h4 _
  have h2 : (W + 4) * (6 * p ^ 32 * U) ≤ 6 * p ^ 33 * U := by
    rw [← Nat.mul_assoc, Nat.mul_left_comm (W + 4) 6, show (33 : Nat) = 32 + 1 from rfl,
        Nat.pow_succ p 32, Nat.mul_comm (p ^ 32) p]
    exact Nat.mul_le_mul_right U (Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right _ (by dsimp only [p]; omega)))
  have h3 : p ^ 32 * U + 6 * p ^ 33 * U + ruleCost (orderBound W Mtop) +
      (20 * Γ.bSize + 20 * (ltVec R (constVec W P)).bSize + 40) ≤ 9 * p ^ 33 * U := by
    have ha : p ^ 32 * U ≤ p ^ 33 * U := Nat.mul_le_mul_right U (bar_pow_le (by omega))
    have hb : ruleCost (orderBound W Mtop) ≤ p ^ 33 * U := Nat.le_trans hrc (Nat.le_mul_of_pos_left U hpos33)
    have hc : 20 * Γ.bSize + 20 * (ltVec R (constVec W P)).bSize + 40 ≤ p ^ 33 * U :=
      Nat.le_trans hlin_dne (Nat.le_mul_of_pos_left U hpos33)
    have heq : 9 * p ^ 33 * U = p ^ 33 * U + 6 * p ^ 33 * U + p ^ 33 * U + p ^ 33 * U := by
      rw [show (9 : Nat) = 1 + 6 + 1 + 1 from rfl, Nat.add_mul 8 1, Nat.add_mul 7 1, Nat.add_mul 1 6,
          Nat.one_mul, Nat.add_mul _ _ U, Nat.add_mul _ _ U, Nat.add_mul _ _ U]
    rw [heq]; exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha (Nat.le_refl _)) hb) hc
  have h4 : 9 * p ^ 33 ≤ p ^ 36 :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 9 ≤ 16))
      (Nat.le_trans (bar_16_mul_pow W 33) (bar_pow_le (by omega)))
  have hre : ∀ a b c d e f : Nat, a + b + c + (d + e + f) ≤ p ^ 36 * U →
      a + b + c + d + e + f ≤ p ^ 36 * U := fun _ _ _ _ _ _ h => by omega
  exact hre _ _ _ _ _ _ (Nat.le_trans (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_trans (Nat.mul_le_mul_left _ h1) h2) _) _) _)
    (Nat.le_trans h3 (Nat.mul_le_mul_right U h4)))

/-- **Exact Zero-Branch `NC¹` Constant Division Specification in Frege (`frege_divConst_spec`):**
For any constant `1 ≤ P < 2 ^ K` and `K`-bit vector `D` (`4 * K + 8 ≤ W`), `Q := divConst W K P D`
and `R := remConst W K P D` satisfy:
1. `ZeroAbove Γ Q (K + 1)`,
2. `ZeroAbove Γ R K`,
3. `Γ ⊢ ltVec R (constVec W P)` (exact `< P` with zero correction branch), and
4. `FVecEq Γ (addVecW (mulVecW Q (constVec W P)) R) D`. -/
theorem frege_divConst_spec {W M S₀ K P : Nat} {Γ : BForm} {D : BVec W}
    (hΓ : Γ.bSize ≤ M) (hD : D.maxSz M) (hM : 1 ≤ M) (hP : 1 ≤ P) (hPK : P < 2 ^ K)
    (hKW : 4 * K + 8 ≤ W) (hzD : ZeroAbove Γ D K S₀) :
    let B := (W + 16) ^ 36 * divConstUnit W M S₀
    ZeroAbove Γ (divConst W K P D) (K + 1) B ∧
    ZeroAbove Γ (remConst W K P D) K B ∧
    FDerives Γ (ltVec (remConst W K P D) (constVec W P)) B ∧
    FVecEq Γ (addVecW (mulVecW (divConst W K P D) (constVec W P)) (remConst W K P D)) D B := by
  intro B
  let U := divConstUnit W M S₀
  let M1 := mulSz W M
  let M2 := mulSz W M1
  let Mtop := barSz W M2
  have hM_M1 : M ≤ M1 := (le_mulSz W M).1
  have hM1_M2 : M1 ≤ M2 := (le_mulSz W M1).1
  have hM2_top : M2 ≤ Mtop := (le_barSz W M2).1
  have hU_top : barStep W Mtop ≤ U := Nat.le_add_left _ S₀
  have hS0U : S₀ ≤ U := Nat.le_add_right S₀ _
  have hΓ2 : Γ.bSize ≤ M2 := Nat.le_trans hΓ (Nat.le_trans hM_M1 hM1_M2)
  have hD2 : D.maxSz M2 := maxSz_mono hD (Nat.le_trans hM_M1 hM1_M2)
  have hQP2 : (mulVecW (divConst W K P D) (constVec W P)).maxSz M2 :=
    maxSz_mulVecW_simple (maxSz_divConst hD hM K P) (maxSz_mono (maxSz_constVec W P) (le_mulSz W M).2.2)
  have h1 : ZeroAbove Γ (divConst W K P D) (K + 1) B :=
    zeroAbove_mono (frege_divConst_zeroAbove_Q hΓ hD hM hP hzD) (Nat.le_refl _)
      (Nat.mul_le_mul_right U (Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 4 ≤ 16))
        (Nat.le_trans (bar_16_mul_pow W 4) (bar_pow_le (by omega)))))
  have h2 : ZeroAbove Γ (remConst W K P D) K B := by
    have hraw := (frege_zeroAbove_of_le (M := M2) hΓ2 hQP2 hD2 hzD
      (frege_divConst_not_lt hΓ hD hM hP hPK hKW hzD)).2
    refine zeroAbove_mono hraw (Nat.le_refl K) ?_
    have hrc7 : ruleCost7 (orderBound W M2) ≤ U :=
      Nat.le_trans (ruleCost7_orderBound_le_barStep (Nat.le_trans hM2_top
        (Nat.le_trans (le_barSz W Mtop).1 (le_addSz W _).1))) hU_top
    have ha : (3 * W + 5) * (S₀ + ruleCost7 (orderBound W M2)) ≤ (W + 16) ^ 24 * U := by
      have hs : S₀ + ruleCost7 (orderBound W M2) ≤ 2 * U := by rw [Nat.two_mul]; exact Nat.add_le_add hS0U hrc7
      have hb : (3 * W + 5) * (2 * U) ≤ 6 * (W + 16) * U := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right U (by omega)
      have hc : 6 * (W + 16) ≤ (W + 16) ^ 24 :=
        Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 6 ≤ 16))
          (Nat.le_trans (by simpa [Nat.pow_one] using bar_16_mul_pow W 1) (bar_pow_le (by omega)))
      exact Nat.le_trans (Nat.mul_le_mul_left _ hs) (Nat.le_trans hb (Nat.mul_le_mul_right U hc))
    have heq : 3 * (W + 16) ^ 24 * U = 2 * ((W + 16) ^ 24 * U) + (W + 16) ^ 24 * U := by
      rw [show (3 : Nat) = 2 + 1 from rfl, Nat.add_mul 2 1, Nat.one_mul, Nat.add_mul _ _ U, Nat.mul_assoc 2]
    have h3 : 3 * (W + 16) ^ 24 ≤ (W + 16) ^ 36 :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 3 ≤ 16))
        (Nat.le_trans (bar_16_mul_pow W 24) (bar_pow_le (by omega)))
    exact Nat.le_trans (Nat.add_le_add_left ha _) (by rw [← heq]; exact Nat.mul_le_mul_right U h3)
  have h3 : FDerives Γ (ltVec (remConst W K P D) (constVec W P)) B :=
    frege_divConst_lt_rem hΓ hD hM hP hPK hKW hzD
  have h4 : FVecEq Γ (addVecW (mulVecW (divConst W K P D) (constVec W P)) (remConst W K P D)) D B := by
    refine fveceq_mono (frege_subVecW_add (M := M2) hΓ2 hQP2 hD2).2 ?_
    have hW2 : W + 2 ≤ (W + 16) ^ 12 :=
      Nat.le_trans (by omega : W + 2 ≤ W + 16)
        (by simpa [Nat.pow_one] using bar_pow_le (W := W) (show 1 ≤ 12 by omega))
    exact Nat.le_trans (Nat.le_trans (mul_ruleCost7_le_barStep hW2
      (addSz_mono (Nat.le_trans hM2_top (le_barSz W Mtop).1))) hU_top)
      (Nat.le_mul_of_pos_left U (Nat.pow_pos (show 0 < W + 16 by omega)))
  exact ⟨h1, h2, h3, h4⟩

/-! ### Section 1b: Full `FModEq` Congruence Calculus & Coprime Divisibility -/

/-- Four-term abelian pair swap: `(A + X) + (B + Y) = (A + B) + (X + Y)` at `barStep W M`. -/
theorem fveceq_add_pair_swap_top {W M U : Nat} {Γ : BForm} {A X B Y : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hX : X.maxSz M) (hB : B.maxSz M) (hY : Y.maxSz M)
    (hM : 1 ≤ M) (hU : barStep W M ≤ U) :
    FVecEq Γ (addVecW (addVecW A X) (addVecW B Y)) (addVecW (addVecW A B) (addVecW X Y))
      ((W + 16) ^ 4 * U) := by
  let M1 := addSz W M
  let M2 := addSz W M1
  have hM_M1 : M ≤ M1 := (le_addSz W M).1
  have hM1_M2 : M1 ≤ M2 := (le_addSz W M1).1
  have hM2_bar : M2 ≤ barSz W M := by
    dsimp only [M2, M1, barSz]
    exact Nat.le_trans (le_mulSz W _).1 (Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1)
  have hV2 : vecStep W M2 ≤ U :=
    Nat.le_trans (vecStep_le_barStep (Nat.le_trans hM2_bar (le_addSz W _).1)) hU
  have hV1 : vecStep W M1 ≤ U := Nat.le_trans (vecStep_mono hM1_M2) hV2
  have hΓ2 : Γ.bSize ≤ M2 := Nat.le_trans hΓ (Nat.le_trans hM_M1 hM1_M2)
  have hΓ3 : Γ.bSize ≤ addSz W M2 := Nat.le_trans hΓ2 (le_addSz W M2).1
  have hZ : (zeroVec W).maxSz M := maxSz_mono (maxSz_zeroVec W) hM
  have hAX_BY : (addVecW (addVecW A X) (addVecW B Y)).maxSz M2 :=
    maxSz_addVecW_simple (maxSz_addVecW_simple hA hX) (maxSz_addVecW_simple hB hY)
  have hAB : (addVecW A B).maxSz M1 := maxSz_addVecW_simple hA hB
  have hXY : (addVecW X Y).maxSz M1 := maxSz_addVecW_simple hX hY
  have hAB_XY : (addVecW (addVecW A B) (addVecW X Y)).maxSz M2 := maxSz_addVecW_simple hAB hXY
  have hAB0 : (addVecW (addVecW A B) (zeroVec W)).maxSz M2 :=
    maxSz_addVecW_simple hAB (maxSz_mono hZ hM_M1)
  have h1 : FVecEq Γ (addVecW (addVecW A X) (addVecW B Y))
      (addVecW (zeroVec W) (addVecW (addVecW A X) (addVecW B Y))) (2 * U) := by
    have h0 := fveceq_symm_u (M := M2) hΓ3
      (maxSz_addVecW_simple (maxSz_mono hZ (Nat.le_trans hM_M1 hM1_M2)) hAX_BY)
      (maxSz_mono hAX_BY (le_addSz W M2).1) hV2
      (fveceq_mono (frege_addVecW_zeroL hΓ2 hAX_BY (le_addSz W M1).2) (by rw [Nat.one_mul]; exact hV2))
    exact fveceq_mono h0 (by rw [show (2 : Nat) = 1 + 1 from rfl]; exact Nat.le_refl _)
  have h2 := frege_addVecW_abel4 hΓ hZ hA hB hX hY hV2
  have h3 := frege_addVecW_cong_u (M := M2) hΓ2 hAB0 (maxSz_mono hAB hM1_M2)
    (maxSz_mono hXY hM1_M2) (maxSz_mono hXY hM1_M2) hV2
    (fveceq_mono (frege_addVecW_zeroR_step (Nat.le_trans hΓ hM_M1) hAB (le_addSz W M).2)
      (by rw [Nat.one_mul]; exact hV1))
    (fveceq_refl_u (addVecW X Y) hΓ2 (maxSz_mono hXY hM1_M2) hV2)
  have h12 := fveceq_trans_u (M := M2) hΓ3 (maxSz_mono hAX_BY (le_addSz W M2).1)
    (maxSz_addVecW_simple (maxSz_mono hZ (Nat.le_trans hM_M1 hM1_M2)) hAX_BY)
    (maxSz_addVecW_simple hAB0 (maxSz_mono hXY hM1_M2)) hV2 h1 h2
  have h123 := fveceq_trans_u (M := M2) hΓ3 (maxSz_mono hAX_BY (le_addSz W M2).1)
    (maxSz_addVecW_simple hAB0 (maxSz_mono hXY hM1_M2))
    (maxSz_mono hAB_XY (le_addSz W M2).1) hV2 h12 h3
  refine fveceq_mono h123 (Nat.mul_le_mul_right U ?_)
  have h16_3 : 16 * (W + 16) ^ 3 ≤ (W + 16) ^ 4 := bar_16_mul_pow W 3
  have h16_1 : 16 * (W + 16) ≤ (W + 16) ^ 3 :=
    Nat.le_trans (by simpa [Nat.pow_one] using bar_16_mul_pow W 1) (bar_pow_le (by omega))
  omega

/-- Congruence of a vector with its exact constant remainder: `D ≡ remConst W K P D (mod P)`. -/
def fmodeq_of_remConst {W M S₀ K P : Nat} {Γ : BForm} {D : BVec W}
    (hΓ : Γ.bSize ≤ M) (hD : D.maxSz M) (hM : 1 ≤ M) (hP : 1 ≤ P) (hPK : P < 2 ^ K)
    (hKW : 4 * K + 8 ≤ W) (hzD : ZeroAbove Γ D K S₀) :
    FModEq Γ P (K + 1) (mulSz W M) D (remConst W K P D)
      ((W + 16) ^ 38 * divConstUnit W M S₀) := by
  let U := divConstUnit W M S₀
  let Q := divConst W K P D
  let R := remConst W K P D
  let M1 := mulSz W M
  let M2 := mulSz W M1
  let Mtop := barSz W M2
  have hspec := frege_divConst_spec hΓ hD hM hP hPK hKW hzD
  have hM_M1 : M ≤ M1 := (le_mulSz W M).1
  have hM1_M2 : M1 ≤ M2 := (le_mulSz W M1).1
  have hM2_top : M2 ≤ Mtop := (le_barSz W M2).1
  have hM3_top : addSz W M2 ≤ Mtop := by
    dsimp only [Mtop, barSz]
    exact Nat.le_trans (le_addSz W _).1
      (Nat.le_trans (le_mulSz W _).1 (Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1))
  have hU_top : barStep W Mtop ≤ U := Nat.le_add_left _ S₀
  have hΓt : Γ.bSize ≤ Mtop := Nat.le_trans hΓ (Nat.le_trans hM_M1 (Nat.le_trans hM1_M2 hM2_top))
  have hMt1 : 1 ≤ Mtop := (le_barSz W M2).2
  have hDt : D.maxSz Mtop := maxSz_mono hD (Nat.le_trans hM_M1 (Nat.le_trans hM1_M2 hM2_top))
  have hQ1 : Q.maxSz M1 := maxSz_divConst hD hM K P
  have hR_t : R.maxSz Mtop := maxSz_mono (maxSz_remConst hD hM K P) hM3_top
  have h0t : (zeroVec W).maxSz Mtop := maxSz_mono (maxSz_zeroVec W) hMt1
  have hPt : (constVec W P).maxSz Mtop := maxSz_mono (maxSz_constVec W P) hMt1
  have h0Pt : (mulVecW (zeroVec W) (constVec W P)).maxSz Mtop :=
    maxSz_mono (maxSz_mulVecW_simple (maxSz_mono (maxSz_zeroVec W) hM) (maxSz_mono (maxSz_constVec W P) hM))
      (Nat.le_trans hM1_M2 hM2_top)
  have hQPt : (mulVecW Q (constVec W P)).maxSz Mtop :=
    maxSz_mono (maxSz_mulVecW_simple hQ1 (maxSz_mono (maxSz_constVec W P) (le_mulSz W M).2.2)) hM2_top
  have h1 := fveceq_add_cong_top hΓt hDt hDt h0Pt h0t hU_top
    (fveceq_refl_top D hΓt hDt hU_top) (fveceq_mul_zeroL_top hΓt hPt hMt1 hU_top)
  have h2 := fveceq_add_zeroR_top hΓt hDt hMt1 hU_top
  have h3 := fveceq_symm_top hΓt (maxSz_mono (maxSz_addVecW_simple
      (maxSz_mono (maxSz_mulVecW_simple hQ1 (maxSz_mono (maxSz_constVec W P) (le_mulSz W M).2.2)) (le_addSz W M2).1)
      (maxSz_remConst hD hM K P)) (by
        dsimp only [Mtop, barSz]
        exact Nat.le_trans (le_mulSz W _).1 (Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1)))
    hDt hU_top hspec.2.2.2
  have h4 := fveceq_add_comm_top hΓt hQPt hR_t hU_top
  have hVtop : vecStep W Mtop ≤ U :=
    Nat.le_trans (vecStep_le_barStep (Nat.le_trans (le_barSz W Mtop).1 (le_addSz W _).1)) hU_top
  have hΓa : Γ.bSize ≤ addSz W Mtop := Nat.le_trans hΓt (le_addSz W Mtop).1
  have h12 := fveceq_trans_u (M := Mtop) hΓa (maxSz_addVecW_simple hDt h0Pt)
    (maxSz_addVecW_simple hDt h0t) (maxSz_mono hDt (le_addSz W Mtop).1) hVtop h1 h2
  have h123 := fveceq_trans_u (M := Mtop) hΓa (maxSz_addVecW_simple hDt h0Pt)
    (maxSz_mono hDt (le_addSz W Mtop).1) (maxSz_addVecW_simple hQPt hR_t) hVtop h12 h3
  have h1234 := fveceq_trans_u (M := Mtop) hΓa (maxSz_addVecW_simple hDt h0Pt)
    (maxSz_addVecW_simple hQPt hR_t) (maxSz_addVecW_simple hR_t hQPt) hVtop h123 h4
  have hB36 : (W + 16) ^ 36 ≤ (W + 16) ^ 38 := bar_pow_le (by omega)
  have hfin : FVecEq Γ (addVecW D (mulVecW (zeroVec W) (constVec W P)))
      (addVecW R (mulVecW Q (constVec W P))) ((W + 16) ^ 38 * U) := by
    refine fveceq_mono h1234 (Nat.mul_le_mul_right U ?_)
    have h16_1 : 16 * (W + 16) ≤ (W + 16) ^ 36 :=
      Nat.le_trans (by simpa [Nat.pow_one] using bar_16_mul_pow W 1) (bar_pow_le (by omega))
    have h16_36 : 16 * (W + 16) ^ 36 ≤ (W + 16) ^ 38 :=
      Nat.le_trans (bar_16_mul_pow W 36) (bar_pow_le (by omega))
    omega
  exact ⟨zeroVec W, Q, maxSz_mono (maxSz_zeroVec W) (le_mulSz W M).2.2, hQ1,
    zeroAbove_mono (zeroAbove_zeroVec hΓ) (Nat.zero_le _)
      (Nat.le_trans (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (Nat.le_trans hM_M1
        (Nat.le_trans hM1_M2 hM2_top)) (Nat.le_trans (le_barSz W Mtop).1 (le_addSz W _).1))) hU_top)
        (Nat.le_mul_of_pos_left U (Nat.pow_pos (show 0 < W + 16 by omega)))),
    zeroAbove_mono hspec.1 (Nat.le_refl _) (Nat.mul_le_mul_right U hB36), hfin⟩

/-- Opaque-ceiling equational core for `fmodeq_trans`. -/
private theorem fmodeq_trans_eq {W M Mtop U K S : Nat} {Γ : BForm} {A B C : BVec W} {m : Nat}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M)
    (hM_top : M ≤ Mtop) (hMt1 : 1 ≤ Mtop) (hU_top : barStep W Mtop ≤ U) (hSU : S ≤ U)
    (h1 : FModEq Γ m K M A B S) (h2 : FModEq Γ m K M B C S)
    (hQ1m : (mulVecW h1.Q₁ (constVec W m)).maxSz Mtop)
    (hQ2m : (mulVecW h1.Q₂ (constVec W m)).maxSz Mtop)
    (hQ3m : (mulVecW h2.Q₁ (constVec W m)).maxSz Mtop)
    (hQ4m : (mulVecW h2.Q₂ (constVec W m)).maxSz Mtop)
    (hQ13m : (mulVecW (addVecW h1.Q₁ h2.Q₁) (constVec W m)).maxSz Mtop)
    (hQ24m : (mulVecW (addVecW h1.Q₂ h2.Q₂) (constVec W m)).maxSz Mtop) :
    FVecEq Γ (addVecW A (mulVecW (addVecW h1.Q₁ h2.Q₁) (constVec W m)))
      (addVecW C (mulVecW (addVecW h1.Q₂ h2.Q₂) (constVec W m))) ((W + 16) ^ 8 * U) := by
  have hΓt : Γ.bSize ≤ Mtop := Nat.le_trans hΓ hM_top
  have hAt : A.maxSz Mtop := maxSz_mono hA hM_top
  have hBt : B.maxSz Mtop := maxSz_mono hB hM_top
  have hCt : C.maxSz Mtop := maxSz_mono hC hM_top
  have hQ1t : h1.Q₁.maxSz Mtop := maxSz_mono h1.hQ₁ hM_top
  have hQ2t : h1.Q₂.maxSz Mtop := maxSz_mono h1.hQ₂ hM_top
  have hQ3t : h2.Q₁.maxSz Mtop := maxSz_mono h2.hQ₁ hM_top
  have hQ4t : h2.Q₂.maxSz Mtop := maxSz_mono h2.hQ₂ hM_top
  have hmt : (constVec W m).maxSz Mtop := maxSz_mono (maxSz_constVec W m) hMt1
  have hAQ1 : (addVecW A (mulVecW h1.Q₁ (constVec W m))).maxSz (addSz W Mtop) := maxSz_addVecW_simple hAt hQ1m
  have hBQ2 : (addVecW B (mulVecW h1.Q₂ (constVec W m))).maxSz (addSz W Mtop) := maxSz_addVecW_simple hBt hQ2m
  have hBQ3 : (addVecW B (mulVecW h2.Q₁ (constVec W m))).maxSz (addSz W Mtop) := maxSz_addVecW_simple hBt hQ3m
  have hCQ4 : (addVecW C (mulVecW h2.Q₂ (constVec W m))).maxSz (addSz W Mtop) := maxSz_addVecW_simple hCt hQ4m
  have hV_a : vecStep W (addSz W Mtop) ≤ U :=
    Nat.le_trans (vecStep_le_barStep (addSz_mono (le_barSz W Mtop).1)) hU_top
  have hΓa : Γ.bSize ≤ addSz W Mtop := Nat.le_trans hΓt (le_addSz W Mtop).1
  have hΓaa : Γ.bSize ≤ addSz W (addSz W Mtop) := Nat.le_trans hΓa (le_addSz W _).1
  have hsum := frege_addVecW_cong_u hΓa hAQ1 hBQ2 hBQ3 hCQ4 hV_a
    (fveceq_mono h1.heq (by rw [Nat.one_mul]; exact hSU))
    (fveceq_mono h2.heq (by rw [Nat.one_mul]; exact hSU))
  have hswL := fveceq_add_pair_swap_top hΓt hAt hQ1m hBt hQ3m hMt1 hU_top
  have hswR := fveceq_add_pair_swap_top hΓt hBt hQ2m hCt hQ4m hMt1 hU_top
  have hL1 := frege_addVecW_cong_u hΓa (maxSz_addVecW_simple hAt hBt) (maxSz_addVecW_simple hBt hAt)
    (maxSz_addVecW_simple hQ1m hQ3m) (maxSz_addVecW_simple hQ1m hQ3m) hV_a
    (fveceq_add_comm_top hΓt hAt hBt hU_top) (fveceq_refl_u _ hΓa (maxSz_addVecW_simple hQ1m hQ3m) hV_a)
  have hL2 := frege_addVecW_assoc_u hΓa (maxSz_mono hBt (le_addSz W Mtop).1)
    (maxSz_mono hAt (le_addSz W Mtop).1) (maxSz_addVecW_simple hQ1m hQ3m) hV_a
  have hR2 := frege_addVecW_assoc_u hΓa (maxSz_mono hBt (le_addSz W Mtop).1)
    (maxSz_mono hCt (le_addSz W Mtop).1) (maxSz_addVecW_simple hQ2m hQ4m) hV_a
  have hV_aa : vecStep W (addSz W (addSz W Mtop)) ≤ U :=
    Nat.le_trans (vecStep_le_barStep (addSz_mono (by
      dsimp only [barSz]
      exact Nat.le_trans (le_addSz W _).1
        (Nat.le_trans (le_mulSz W _).1 (Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1))))) hU_top
  have hΓaaa : Γ.bSize ≤ addSz W (addSz W (addSz W Mtop)) := Nat.le_trans hΓaa (le_addSz W _).1
  have hBA_Q13 := maxSz_mono (maxSz_addVecW_simple (maxSz_addVecW_simple hBt hAt) (maxSz_addVecW_simple hQ1m hQ3m))
    (le_addSz W _).1
  have hAB_Q13 := maxSz_mono (maxSz_addVecW_simple (maxSz_addVecW_simple hAt hBt) (maxSz_addVecW_simple hQ1m hQ3m))
    (le_addSz W _).1
  have hBC_Q24 := maxSz_mono (maxSz_addVecW_simple (maxSz_addVecW_simple hBt hCt) (maxSz_addVecW_simple hQ2m hQ4m))
    (le_addSz W _).1
  have hAQ1_BQ3 := maxSz_mono (maxSz_addVecW_simple hAQ1 hBQ3) (le_addSz W _).1
  have hBQ2_CQ4 := maxSz_mono (maxSz_addVecW_simple hBQ2 hCQ4) (le_addSz W _).1
  have hB_AQ13 := maxSz_addVecW_simple (maxSz_mono hBt (Nat.le_trans (le_addSz W Mtop).1 (le_addSz W _).1))
    (maxSz_addVecW_simple (maxSz_mono hAt (le_addSz W Mtop).1) (maxSz_addVecW_simple hQ1m hQ3m))
  have hB_CQ24 := maxSz_addVecW_simple (maxSz_mono hBt (Nat.le_trans (le_addSz W Mtop).1 (le_addSz W _).1))
    (maxSz_addVecW_simple (maxSz_mono hCt (le_addSz W Mtop).1) (maxSz_addVecW_simple hQ2m hQ4m))
  have hL_tot := fveceq_trans_u (M := addSz W (addSz W Mtop)) hΓaaa hAQ1_BQ3 hAB_Q13 hB_AQ13 hV_aa
    hswL (fveceq_trans_u (M := addSz W (addSz W Mtop)) hΓaaa hAB_Q13 hBA_Q13 hB_AQ13 hV_aa hL1 hL2)
  have hR_tot := fveceq_trans_u (M := addSz W (addSz W Mtop)) hΓaaa hBQ2_CQ4 hBC_Q24 hB_CQ24 hV_aa
    hswR hR2
  have hB_eq := fveceq_trans_u (M := addSz W (addSz W Mtop)) hΓaaa hB_AQ13 hAQ1_BQ3 hB_CQ24 hV_aa
    (fveceq_symm_u (M := addSz W (addSz W Mtop)) hΓaaa hAQ1_BQ3 hB_AQ13 hV_aa hL_tot)
    (fveceq_trans_u (M := addSz W (addSz W Mtop)) hΓaaa hAQ1_BQ3 hBQ2_CQ4 hB_CQ24 hV_aa hsum hR_tot)
  have hCan := frege_addVecW_cancelL hΓaa
    (maxSz_addVecW_simple (maxSz_mono hAt (le_addSz W Mtop).1) (maxSz_addVecW_simple hQ1m hQ3m))
    (maxSz_addVecW_simple (maxSz_mono hCt (le_addSz W Mtop).1) (maxSz_addVecW_simple hQ2m hQ4m))
    (maxSz_mono hBt (Nat.le_trans (le_addSz W Mtop).1 (le_addSz W _).1)) hB_eq
  have hdL := fveceq_distribL_top hΓt hQ1t hQ3t hmt hMt1 hU_top
  have hdR := fveceq_symm_u (M := Mtop) hΓa (maxSz_mono hQ24m (le_addSz W Mtop).1)
    (maxSz_addVecW_simple hQ2m hQ4m) (Nat.le_trans (vecStep_mono (le_addSz W Mtop).1) hV_a)
    (fveceq_distribL_top hΓt hQ2t hQ4t hmt hMt1 hU_top)
  have hAL := frege_addVecW_cong_u hΓa (maxSz_mono hAt (le_addSz W Mtop).1) (maxSz_mono hAt (le_addSz W Mtop).1)
    (maxSz_mono hQ13m (le_addSz W Mtop).1) (maxSz_addVecW_simple hQ1m hQ3m) hV_a
    (fveceq_refl_u A hΓa (maxSz_mono hAt (le_addSz W Mtop).1) hV_a) hdL
  have hCR := frege_addVecW_cong_u hΓa (maxSz_mono hCt (le_addSz W Mtop).1) (maxSz_mono hCt (le_addSz W Mtop).1)
    (maxSz_addVecW_simple hQ2m hQ4m) (maxSz_mono hQ24m (le_addSz W Mtop).1) hV_a
    (fveceq_refl_u C hΓa (maxSz_mono hCt (le_addSz W Mtop).1) hV_a) hdR
  have hCan_u : FVecEq Γ (addVecW A (addVecW (mulVecW h1.Q₁ (constVec W m)) (mulVecW h2.Q₁ (constVec W m))))
      (addVecW C (addVecW (mulVecW h1.Q₂ (constVec W m)) (mulVecW h2.Q₂ (constVec W m))))
      ((W + 16) ^ 6 * U) := by
    refine fveceq_mono hCan ?_
    let p := W + 16
    have hp16 : 16 ≤ p := by dsimp only [p]; omega
    have h16_4 : 16 * p ^ 4 ≤ p ^ 5 := bar_16_mul_pow W 4
    have h16_5 : 16 * p ^ 5 ≤ p ^ 6 := bar_16_mul_pow W 5
    have h16_1 : 16 * p ≤ p ^ 4 :=
      Nat.le_trans (by simpa [Nat.pow_one] using bar_16_mul_pow W 1) (bar_pow_le (by omega))
    have hc : (p ^ 4 + ((W + 12) * (1 + 1) + 1 + 1 + 1) + 1 + 1) +
        ((W + 12) * (1 + 1) + 1 + (p ^ 4 + 1 + 1) + 1) + 1 ≤ 3 * p ^ 4 := by
      dsimp only [p] at hp16 h16_1 ⊢; omega
    have hmul : (W + 2) * (3 * p ^ 4 * U) + (W + 4) * vecStep W (addSz W (addSz W Mtop)) ≤ p ^ 6 * U := by
      have ha : (W + 2) * (3 * p ^ 4) ≤ 3 * p ^ 5 := by
        have hp5 : p * p ^ 4 = p ^ 5 := by rw [show (5 : Nat) = 4 + 1 from rfl, Nat.pow_succ p 4, Nat.mul_comm]
        rw [Nat.mul_left_comm (W + 2) 3, ← hp5]
        exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ (by dsimp only [p]; omega))
      have hb : (W + 4) * vecStep W (addSz W (addSz W Mtop)) ≤ p ^ 5 * U :=
        Nat.mul_le_mul (show W + 4 ≤ p ^ 5 by
          dsimp only [p]
          exact Nat.le_trans (show W + 4 ≤ W + 16 by omega)
            (by simpa [Nat.pow_one] using bar_pow_le (W := W) (show 1 ≤ 5 by omega))) hV_aa
      have hsum4 : 3 * p ^ 5 * U + p ^ 5 * U = 4 * p ^ 5 * U := by
        rw [← Nat.add_mul (3 * p ^ 5) (p ^ 5) U, show 3 * p ^ 5 + p ^ 5 = 4 * p ^ 5 by omega]
      rw [← Nat.mul_assoc]
      refine Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right U ha) hb) ?_
      rw [hsum4]
      exact Nat.mul_le_mul_right U (Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 4 ≤ 16)) h16_5)
    exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left (W + 2) (Nat.mul_le_mul_right U hc)) _) hmul
  have hfin1 := fveceq_trans_u (M := addSz W Mtop) hΓaa
    (maxSz_mono (maxSz_addVecW_simple hAt hQ13m) (le_addSz W _).1)
    (maxSz_addVecW_simple (maxSz_mono hAt (le_addSz W Mtop).1) (maxSz_addVecW_simple hQ1m hQ3m))
    (maxSz_addVecW_simple (maxSz_mono hCt (le_addSz W Mtop).1) (maxSz_addVecW_simple hQ2m hQ4m)) hV_a hAL hCan_u
  have hfin := fveceq_trans_u (M := addSz W Mtop) hΓaa
    (maxSz_mono (maxSz_addVecW_simple hAt hQ13m) (le_addSz W _).1)
    (maxSz_addVecW_simple (maxSz_mono hCt (le_addSz W Mtop).1) (maxSz_addVecW_simple hQ2m hQ4m))
    (maxSz_mono (maxSz_addVecW_simple hCt hQ24m) (le_addSz W _).1) hV_a hfin1 hCR
  have h6_8 : (W + 12) * (1 + 1) + 1 + (W + 16) ^ 6 + 1 + ((W + 12) * (1 + (1 + 1)) + 1) + 1 ≤ (W + 16) ^ 8 := by
    have h16_6 : 16 * (W + 16) ^ 6 ≤ (W + 16) ^ 8 :=
      Nat.le_trans (bar_16_mul_pow W 6) (bar_pow_le (by omega))
    have h16_1 : 16 * (W + 16) ≤ (W + 16) ^ 6 :=
      Nat.le_trans (by simpa [Nat.pow_one] using bar_16_mul_pow W 1) (bar_pow_le (by omega))
    omega
  exact fveceq_mono hfin (Nat.mul_le_mul_right U h6_8)

/-- Transitivity of `FModEq`: `A ≡ B` and `B ≡ C (mod m)` imply `A ≡ C (mod m)`. -/
def fmodeq_trans {W M K S : Nat} {Γ : BForm} {A B C : BVec W} {m : Nat}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M) (hM : 1 ≤ M)
    (h1 : FModEq Γ m K M A B S) (h2 : FModEq Γ m K M B C S) :
    FModEq Γ m (K + 1) (addSz W M) A C ((W + 16) ^ 8 * (S + barStep W (mulSz W (addSz W M)))) := by
  let Mtop := mulSz W (addSz W M)
  let U := S + barStep W Mtop
  have hM_top : M ≤ Mtop := Nat.le_trans (le_addSz W M).1 (le_mulSz W _).1
  have hMt1 : 1 ≤ Mtop := (le_mulSz W _).2.2
  have hU_top : barStep W Mtop ≤ U := Nat.le_add_left _ S
  have hSU : S ≤ U := Nat.le_add_right S _
  have hQ1m : (mulVecW h1.Q₁ (constVec W m)).maxSz Mtop :=
    maxSz_mono (maxSz_mulVecW_simple h1.hQ₁ (maxSz_mono (maxSz_constVec W m) hM)) (mulSz_mono (le_addSz W M).1)
  have hQ2m : (mulVecW h1.Q₂ (constVec W m)).maxSz Mtop :=
    maxSz_mono (maxSz_mulVecW_simple h1.hQ₂ (maxSz_mono (maxSz_constVec W m) hM)) (mulSz_mono (le_addSz W M).1)
  have hQ3m : (mulVecW h2.Q₁ (constVec W m)).maxSz Mtop :=
    maxSz_mono (maxSz_mulVecW_simple h2.hQ₁ (maxSz_mono (maxSz_constVec W m) hM)) (mulSz_mono (le_addSz W M).1)
  have hQ4m : (mulVecW h2.Q₂ (constVec W m)).maxSz Mtop :=
    maxSz_mono (maxSz_mulVecW_simple h2.hQ₂ (maxSz_mono (maxSz_constVec W m) hM)) (mulSz_mono (le_addSz W M).1)
  have hQ13m : (mulVecW (addVecW h1.Q₁ h2.Q₁) (constVec W m)).maxSz Mtop :=
    maxSz_mulVecW_simple (maxSz_addVecW_simple h1.hQ₁ h2.hQ₁) (maxSz_mono (maxSz_constVec W m) (le_addSz W M).2)
  have hQ24m : (mulVecW (addVecW h1.Q₂ h2.Q₂) (constVec W m)).maxSz Mtop :=
    maxSz_mulVecW_simple (maxSz_addVecW_simple h1.hQ₂ h2.hQ₂) (maxSz_mono (maxSz_constVec W m) (le_addSz W M).2)
  have heq := fmodeq_trans_eq hΓ hA hB hC hM_top hMt1 hU_top hSU h1 h2 hQ1m hQ2m hQ3m hQ4m hQ13m hQ24m
  have hz1 := zeroAbove_addVecW_u hΓ h1.hQ₁ h2.hQ₁ (Nat.le_trans (barStep_mono hM_top) hU_top)
    (zeroAbove_mono h1.hzQ₁ (Nat.le_refl K) (by rw [Nat.one_mul]; exact hSU))
    (zeroAbove_mono h2.hzQ₁ (Nat.le_refl K) (by rw [Nat.one_mul]; exact hSU))
  have hz2 := zeroAbove_addVecW_u hΓ h1.hQ₂ h2.hQ₂ (Nat.le_trans (barStep_mono hM_top) hU_top)
    (zeroAbove_mono h1.hzQ₂ (Nat.le_refl K) (by rw [Nat.one_mul]; exact hSU))
    (zeroAbove_mono h2.hzQ₂ (Nat.le_refl K) (by rw [Nat.one_mul]; exact hSU))
  have h6u : 2 * (1 + 1 + 1) ≤ (W + 16) ^ 8 :=
    Nat.le_trans (by omega : 6 ≤ W + 16) (by simpa [Nat.pow_one] using bar_pow_le (W := W) (show 1 ≤ 8 by omega))
  exact ⟨addVecW h1.Q₁ h2.Q₁, addVecW h1.Q₂ h2.Q₂,
    maxSz_addVecW_simple h1.hQ₁ h2.hQ₁, maxSz_addVecW_simple h1.hQ₂ h2.hQ₂,
    zeroAbove_mono hz1 (Nat.le_refl _) (Nat.mul_le_mul_right U h6u),
    zeroAbove_mono hz2 (Nat.le_refl _) (Nat.mul_le_mul_right U h6u), heq⟩

/-- Addition congruence of `FModEq`: `A ≡ B` and `C ≡ D (mod m)` imply `A + C ≡ B + D (mod m)`. -/
def fmodeq_add {W M K S : Nat} {Γ : BForm} {A B C D : BVec W} {m : Nat}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M) (hD : D.maxSz M) (hM : 1 ≤ M)
    (h1 : FModEq Γ m K M A B S) (h2 : FModEq Γ m K M C D S) :
    FModEq Γ m (K + 1) (addSz W M) (addVecW A C) (addVecW B D)
      ((W + 16) ^ 6 * (S + barStep W (mulSz W (addSz W M)))) := by
  let Mtop := mulSz W (addSz W M)
  let U := S + barStep W Mtop
  have hM_top : M ≤ Mtop := Nat.le_trans (le_addSz W M).1 (le_mulSz W _).1
  have hMt1 : 1 ≤ Mtop := (le_mulSz W _).2.2
  have hU_top : barStep W Mtop ≤ U := Nat.le_add_left _ S
  have hSU : S ≤ U := Nat.le_add_right S _
  have hΓt : Γ.bSize ≤ Mtop := Nat.le_trans hΓ hM_top
  have hΓa : Γ.bSize ≤ addSz W Mtop := Nat.le_trans hΓt (le_addSz W Mtop).1
  have hΓaa : Γ.bSize ≤ addSz W (addSz W Mtop) := Nat.le_trans hΓa (le_addSz W _).1
  have hV_a : vecStep W (addSz W Mtop) ≤ U :=
    Nat.le_trans (vecStep_le_barStep (addSz_mono (le_barSz W Mtop).1)) hU_top
  have hAt : A.maxSz Mtop := maxSz_mono hA hM_top
  have hBt : B.maxSz Mtop := maxSz_mono hB hM_top
  have hCt : C.maxSz Mtop := maxSz_mono hC hM_top
  have hDt : D.maxSz Mtop := maxSz_mono hD hM_top
  have hmt : (constVec W m).maxSz Mtop := maxSz_mono (maxSz_constVec W m) hMt1
  have hQ1m : (mulVecW h1.Q₁ (constVec W m)).maxSz Mtop :=
    maxSz_mono (maxSz_mulVecW_simple h1.hQ₁ (maxSz_mono (maxSz_constVec W m) hM)) (mulSz_mono (le_addSz W M).1)
  have hQ2m : (mulVecW h1.Q₂ (constVec W m)).maxSz Mtop :=
    maxSz_mono (maxSz_mulVecW_simple h1.hQ₂ (maxSz_mono (maxSz_constVec W m) hM)) (mulSz_mono (le_addSz W M).1)
  have hQ3m : (mulVecW h2.Q₁ (constVec W m)).maxSz Mtop :=
    maxSz_mono (maxSz_mulVecW_simple h2.hQ₁ (maxSz_mono (maxSz_constVec W m) hM)) (mulSz_mono (le_addSz W M).1)
  have hQ4m : (mulVecW h2.Q₂ (constVec W m)).maxSz Mtop :=
    maxSz_mono (maxSz_mulVecW_simple h2.hQ₂ (maxSz_mono (maxSz_constVec W m) hM)) (mulSz_mono (le_addSz W M).1)
  have hQ13m : (mulVecW (addVecW h1.Q₁ h2.Q₁) (constVec W m)).maxSz Mtop :=
    maxSz_mulVecW_simple (maxSz_addVecW_simple h1.hQ₁ h2.hQ₁) (maxSz_mono (maxSz_constVec W m) (le_addSz W M).2)
  have hQ24m : (mulVecW (addVecW h1.Q₂ h2.Q₂) (constVec W m)).maxSz Mtop :=
    maxSz_mulVecW_simple (maxSz_addVecW_simple h1.hQ₂ h2.hQ₂) (maxSz_mono (maxSz_constVec W m) (le_addSz W M).2)
  have hsum := frege_addVecW_cong_u hΓa (maxSz_addVecW_simple hAt hQ1m) (maxSz_addVecW_simple hBt hQ2m)
    (maxSz_addVecW_simple hCt hQ3m) (maxSz_addVecW_simple hDt hQ4m) hV_a
    (fveceq_mono h1.heq (by rw [Nat.one_mul]; exact hSU))
    (fveceq_mono h2.heq (by rw [Nat.one_mul]; exact hSU))
  have hswL := fveceq_add_pair_swap_top hΓt hAt hQ1m hCt hQ3m hMt1 hU_top
  have hswR := fveceq_add_pair_swap_top hΓt hBt hQ2m hDt hQ4m hMt1 hU_top
  have hdL := frege_addVecW_cong_u hΓa (maxSz_addVecW_simple hAt hCt) (maxSz_addVecW_simple hAt hCt)
    (maxSz_mono hQ13m (le_addSz W Mtop).1) (maxSz_addVecW_simple hQ1m hQ3m) hV_a
    (fveceq_refl_u _ hΓa (maxSz_addVecW_simple hAt hCt) hV_a)
    (fveceq_distribL_top hΓt (maxSz_mono h1.hQ₁ hM_top) (maxSz_mono h2.hQ₁ hM_top) hmt hMt1 hU_top)
  have hdR := frege_addVecW_cong_u hΓa (maxSz_addVecW_simple hBt hDt) (maxSz_addVecW_simple hBt hDt)
    (maxSz_addVecW_simple hQ2m hQ4m) (maxSz_mono hQ24m (le_addSz W Mtop).1) hV_a
    (fveceq_refl_u _ hΓa (maxSz_addVecW_simple hBt hDt) hV_a)
    (fveceq_symm_u (M := Mtop) hΓa (maxSz_mono hQ24m (le_addSz W Mtop).1)
      (maxSz_addVecW_simple hQ2m hQ4m) (Nat.le_trans (vecStep_mono (le_addSz W Mtop).1) hV_a)
      (fveceq_distribL_top hΓt (maxSz_mono h1.hQ₂ hM_top) (maxSz_mono h2.hQ₂ hM_top) hmt hMt1 hU_top))
  have hAC_Q13 := maxSz_addVecW_simple (maxSz_addVecW_simple hAt hCt) (maxSz_mono hQ13m (le_addSz W Mtop).1)
  have hAC_s := maxSz_addVecW_simple (maxSz_addVecW_simple hAt hCt) (maxSz_addVecW_simple hQ1m hQ3m)
  have hBD_s := maxSz_addVecW_simple (maxSz_addVecW_simple hBt hDt) (maxSz_addVecW_simple hQ2m hQ4m)
  have hBD_Q24 := maxSz_addVecW_simple (maxSz_addVecW_simple hBt hDt) (maxSz_mono hQ24m (le_addSz W Mtop).1)
  have hmid := fveceq_trans_u (M := addSz W Mtop) hΓaa hAC_s
    (maxSz_addVecW_simple (maxSz_addVecW_simple hAt hQ1m) (maxSz_addVecW_simple hCt hQ3m)) hBD_s hV_a
    (fveceq_symm_u (M := addSz W Mtop) hΓaa
      (maxSz_addVecW_simple (maxSz_addVecW_simple hAt hQ1m) (maxSz_addVecW_simple hCt hQ3m)) hAC_s hV_a hswL)
    (fveceq_trans_u (M := addSz W Mtop) hΓaa
      (maxSz_addVecW_simple (maxSz_addVecW_simple hAt hQ1m) (maxSz_addVecW_simple hCt hQ3m))
      (maxSz_addVecW_simple (maxSz_addVecW_simple hBt hQ2m) (maxSz_addVecW_simple hDt hQ4m)) hBD_s hV_a hsum hswR)
  have hfin := fveceq_trans_u (M := addSz W Mtop) hΓaa hAC_Q13 hAC_s hBD_Q24 hV_a hdL
    (fveceq_trans_u (M := addSz W Mtop) hΓaa hAC_s hBD_s hBD_Q24 hV_a hmid hdR)
  have hz1 := zeroAbove_addVecW_u hΓ h1.hQ₁ h2.hQ₁ (Nat.le_trans (barStep_mono hM_top) hU_top)
    (zeroAbove_mono h1.hzQ₁ (Nat.le_refl K) (by rw [Nat.one_mul]; exact hSU))
    (zeroAbove_mono h2.hzQ₁ (Nat.le_refl K) (by rw [Nat.one_mul]; exact hSU))
  have hz2 := zeroAbove_addVecW_u hΓ h1.hQ₂ h2.hQ₂ (Nat.le_trans (barStep_mono hM_top) hU_top)
    (zeroAbove_mono h1.hzQ₂ (Nat.le_refl K) (by rw [Nat.one_mul]; exact hSU))
    (zeroAbove_mono h2.hzQ₂ (Nat.le_refl K) (by rw [Nat.one_mul]; exact hSU))
  have h6 : (W + 12) * (1 + 1) + 1 + ((W + 16) ^ 4 + 1 + ((W + 12) * (1 + 1) + 1 + (W + 16) ^ 4 + 1) + 1 +
      ((W + 12) * (1 + (1 + 1)) + 1) + 1) + 1 ≤ (W + 16) ^ 6 := by
    have h16_4 : 16 * (W + 16) ^ 4 ≤ (W + 16) ^ 6 :=
      Nat.le_trans (bar_16_mul_pow W 4) (bar_pow_le (by omega))
    have h16_1 : 16 * (W + 16) ≤ (W + 16) ^ 4 :=
      Nat.le_trans (by simpa [Nat.pow_one] using bar_16_mul_pow W 1) (bar_pow_le (by omega))
    omega
  have h6u : 2 * (1 + 1 + 1) ≤ (W + 16) ^ 6 :=
    Nat.le_trans (by omega : 6 ≤ W + 16) (by simpa [Nat.pow_one] using bar_pow_le (W := W) (show 1 ≤ 6 by omega))
  exact ⟨addVecW h1.Q₁ h2.Q₁, addVecW h1.Q₂ h2.Q₂,
    maxSz_addVecW_simple h1.hQ₁ h2.hQ₁, maxSz_addVecW_simple h1.hQ₂ h2.hQ₂,
    zeroAbove_mono hz1 (Nat.le_refl _) (Nat.mul_le_mul_right U h6u),
    zeroAbove_mono hz2 (Nat.le_refl _) (Nat.mul_le_mul_right U h6u),
    fveceq_mono hfin (Nat.mul_le_mul_right U h6)⟩

/-- Right multiplication of `FModEq`: `A ≡ B (mod m)` implies `A * C ≡ B * C (mod m)`. -/
def fmodeq_mul_right {W M K K_C S : Nat} {Γ : BForm} {A B C : BVec W} {m : Nat}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M) (hM : 1 ≤ M)
    (hzC : ZeroAbove Γ C K_C S) (h1 : FModEq Γ m K M A B S) :
    FModEq Γ m (K + K_C) (mulSz W M) (mulVecW A C) (mulVecW B C)
      ((W + 16) ^ 8 * (S + barStep W (barSz W M))) := by
  let M1 := mulSz W M
  let M2 := mulSz W M1
  let Mtop := barSz W M
  let U := S + barStep W Mtop
  have hM_M1 : M ≤ M1 := (le_mulSz W M).1
  have hM1_M2 : M1 ≤ M2 := (le_mulSz W M1).1
  have hM2_top : M2 ≤ Mtop := by
    dsimp only [M2, M1, Mtop, barSz]
    exact Nat.le_trans (mulSz_mono (mulSz_mono (Nat.le_trans (le_addSz W M).1 (le_addSz W _).1)))
      (le_mulSz W _).1
  have hM_top : M ≤ Mtop := (le_barSz W M).1
  have hM1_top : M1 ≤ Mtop := Nat.le_trans hM1_M2 hM2_top
  have hM1_1 : 1 ≤ M1 := (le_mulSz W M).2.2
  have hMt1 : 1 ≤ Mtop := (le_barSz W M).2
  have hU_top : barStep W Mtop ≤ U := Nat.le_add_left _ S
  have hSU : S ≤ U := Nat.le_add_right S _
  have hΓt : Γ.bSize ≤ Mtop := Nat.le_trans hΓ hM_top
  have hAt : A.maxSz Mtop := maxSz_mono hA hM_top
  have hBt : B.maxSz Mtop := maxSz_mono hB hM_top
  have hCt : C.maxSz Mtop := maxSz_mono hC hM_top
  have hmt : (constVec W m).maxSz Mtop := maxSz_mono (maxSz_constVec W m) hMt1
  -- Helper: `(X + Q * m) * C = X * C + (Q * C) * m` in `((W + 16) ^ 5) * U`.
  have hside : ∀ (X Q : BVec W), X.maxSz M → Q.maxSz M →
      FVecEq Γ (mulVecW (addVecW X (mulVecW Q (constVec W m))) C)
        (addVecW (mulVecW X C) (mulVecW (mulVecW Q C) (constVec W m))) ((W + 16) ^ 5 * U) := by
    intro X Q hX hQ
    have hXt : X.maxSz Mtop := maxSz_mono hX hM_top
    have hQt : Q.maxSz Mtop := maxSz_mono hQ hM_top
    have hQm1 : (mulVecW Q (constVec W m)).maxSz M1 :=
      maxSz_mulVecW_simple hQ (maxSz_mono (maxSz_constVec W m) hM)
    have hQmt : (mulVecW Q (constVec W m)).maxSz Mtop := maxSz_mono hQm1 hM1_top
    have hXC1 : (mulVecW X C).maxSz M1 := maxSz_mulVecW_simple hX hC
    have hXC : (mulVecW X C).maxSz Mtop := maxSz_mono hXC1 hM1_top
    have hQmC2 : (mulVecW (mulVecW Q (constVec W m)) C).maxSz M2 :=
      maxSz_mulVecW_simple hQm1 (maxSz_mono hC hM_M1)
    have hQmC : (mulVecW (mulVecW Q (constVec W m)) C).maxSz Mtop := maxSz_mono hQmC2 hM2_top
    have hQCm2 : (mulVecW (mulVecW Q C) (constVec W m)).maxSz M2 :=
      maxSz_mulVecW_simple (maxSz_mulVecW_simple hQ hC) (maxSz_mono (maxSz_constVec W m) hM1_1)
    have hQCm : (mulVecW (mulVecW Q C) (constVec W m)).maxSz Mtop := maxSz_mono hQCm2 hM2_top
    have hQ_mC : (mulVecW Q (mulVecW (constVec W m) C)).maxSz Mtop :=
      maxSz_mono (maxSz_mulVecW_simple (maxSz_mono hQ hM_M1)
        (maxSz_mulVecW_simple (maxSz_mono (maxSz_constVec W m) hM) hC)) hM2_top
    have hQ_Cm : (mulVecW Q (mulVecW C (constVec W m))).maxSz Mtop :=
      maxSz_mono (maxSz_mulVecW_simple (maxSz_mono hQ hM_M1)
        (maxSz_mulVecW_simple hC (maxSz_mono (maxSz_constVec W m) hM))) hM2_top
    have hXQm_M2 : (addVecW X (mulVecW Q (constVec W m))).maxSz (mulSz W (mulSz W (addSz W (addSz W M)))) :=
      maxSz_mono (maxSz_addVecW_simple (maxSz_mono hX hM_M1) hQm1)
        (Nat.le_trans (addSz_le_mulSz W M1) (mulSz_mono (mulSz_mono
          (Nat.le_trans (le_addSz W M).1 (le_addSz W _).1))))
    have hXQmC : (mulVecW (addVecW X (mulVecW Q (constVec W m))) C).maxSz Mtop :=
      maxSz_mulVecW_simple hXQm_M2
        (maxSz_mono hC (Nat.le_trans (Nat.le_trans (le_addSz W M).1 (le_addSz W _).1)
          (Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1)))
    have hXC_QmC : (addVecW (mulVecW X C) (mulVecW (mulVecW Q (constVec W m)) C)).maxSz Mtop :=
      maxSz_mono (maxSz_addVecW_simple (maxSz_mono hXC1 hM1_M2) hQmC2)
        (Nat.le_trans (addSz_le_mulSz W M2)
          (mulSz_mono (mulSz_mono (mulSz_mono (Nat.le_trans (le_addSz W M).1 (le_addSz W _).1)))))
    have hXC_QCm : (addVecW (mulVecW X C) (mulVecW (mulVecW Q C) (constVec W m))).maxSz Mtop :=
      maxSz_mono (maxSz_addVecW_simple (maxSz_mono hXC1 hM1_M2) hQCm2)
        (Nat.le_trans (addSz_le_mulSz W M2)
          (mulSz_mono (mulSz_mono (mulSz_mono (Nat.le_trans (le_addSz W M).1 (le_addSz W _).1)))))
    have h_sw : FVecEq Γ (mulVecW (mulVecW Q (constVec W m)) C) (mulVecW (mulVecW Q C) (constVec W m))
        (((W + 16) ^ 3 * (1 + 1) + 1 + 1 + 1 + 1 + 1 + 1) * U) := by
      have s1 := fveceq_mul_assoc_top hΓt hQt hmt hCt hMt1 hU_top
      have s2 := fveceq_mul_cong_top hΓt hQt hQt
        (maxSz_mono (maxSz_mulVecW_simple (maxSz_mono (maxSz_constVec W m) hM) hC) hM1_top)
        (maxSz_mono (maxSz_mulVecW_simple hC (maxSz_mono (maxSz_constVec W m) hM)) hM1_top) hMt1 hU_top
        (fveceq_refl_top Q hΓt hQt hU_top) (fveceq_mul_comm_top hΓt hmt hCt hMt1 hU_top)
      have s3 := fveceq_symm_top hΓt hQCm hQ_Cm hU_top (fveceq_mul_assoc_top hΓt hQt hCt hmt hMt1 hU_top)
      have s12 := fveceq_trans_top hΓt hQmC hQ_mC hQ_Cm hU_top s1 s2
      have s123 := fveceq_trans_top hΓt hQmC hQ_Cm hQCm hU_top s12 s3
      exact fveceq_mono s123 (Nat.mul_le_mul_right U (by omega))
    have hd := fveceq_distribL_top hΓt hXt hQmt hCt hMt1 hU_top
    have hc := fveceq_add_cong_top hΓt hXC hXC hQmC hQCm hU_top (fveceq_refl_top _ hΓt hXC hU_top) h_sw
    have htot := fveceq_trans_top hΓt hXQmC hXC_QmC hXC_QCm hU_top hd hc
    refine fveceq_mono htot (Nat.mul_le_mul_right U ?_)
    have h16_4 : 16 * (W + 16) ^ 4 ≤ (W + 16) ^ 5 := bar_16_mul_pow W 4
    have h16_1 : 16 * (W + 16) ≤ (W + 16) ^ 4 :=
      Nat.le_trans (by simpa [Nat.pow_one] using bar_16_mul_pow W 1) (bar_pow_le (by omega))
    have hp4 : (W + 16) * ((W + 16) ^ 3 * 2) = 2 * (W + 16) ^ 4 := by
      have hp : (W + 16) * (W + 16) ^ 3 = (W + 16) ^ 4 := by
        rw [show (4 : Nat) = 3 + 1 from rfl, Nat.pow_succ (W + 16) 3, Nat.mul_comm]
      rw [← Nat.mul_assoc, hp, Nat.mul_comm]
    have hmul : (W + 16) * (1 + ((W + 16) ^ 3 * (1 + 1) + 1 + 1 + 1 + 1 + 1 + 1)) =
        2 * (W + 16) ^ 4 + 7 * (W + 16) := by
      have harg : (1 : Nat) + ((W + 16) ^ 3 * (1 + 1) + 1 + 1 + 1 + 1 + 1 + 1) =
          (W + 16) ^ 3 * 2 + 7 := by omega
      rw [harg, Nat.mul_add, hp4, Nat.mul_comm (W + 16) 7]
    omega
  have hL := hside A h1.Q₁ hA h1.hQ₁
  have hR := hside B h1.Q₂ hB h1.hQ₂
  have hAQ1 : (addVecW A (mulVecW h1.Q₁ (constVec W m))).maxSz Mtop :=
    maxSz_mono (maxSz_addVecW_simple (maxSz_mono hA hM_M1)
      (maxSz_mulVecW_simple h1.hQ₁ (maxSz_mono (maxSz_constVec W m) hM)))
      (Nat.le_trans (addSz_le_mulSz W M1) hM2_top)
  have hBQ2 : (addVecW B (mulVecW h1.Q₂ (constVec W m))).maxSz Mtop :=
    maxSz_mono (maxSz_addVecW_simple (maxSz_mono hB hM_M1)
      (maxSz_mulVecW_simple h1.hQ₂ (maxSz_mono (maxSz_constVec W m) hM)))
      (Nat.le_trans (addSz_le_mulSz W M1) hM2_top)
  have hmid := fveceq_mul_cong_top hΓt hAQ1 hBQ2 hCt hCt hMt1 hU_top
    (fveceq_mono h1.heq (by rw [Nat.one_mul]; exact hSU)) (fveceq_refl_top C hΓt hCt hU_top)
  have hXQmC : ∀ (X Q : BVec W), X.maxSz M → Q.maxSz M →
      (mulVecW (addVecW X (mulVecW Q (constVec W m))) C).maxSz Mtop := fun X Q hX hQ =>
    maxSz_mulVecW_simple
      (maxSz_mono (maxSz_addVecW_simple (maxSz_mono hX hM_M1)
        (maxSz_mulVecW_simple hQ (maxSz_mono (maxSz_constVec W m) hM)))
        (Nat.le_trans (addSz_le_mulSz W M1) (mulSz_mono (mulSz_mono
          (Nat.le_trans (le_addSz W M).1 (le_addSz W _).1)))))
      (maxSz_mono hC (Nat.le_trans (Nat.le_trans (le_addSz W M).1 (le_addSz W _).1)
        (Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1)))
  have hXC_QCm : ∀ (X Q : BVec W), X.maxSz M → Q.maxSz M →
      (addVecW (mulVecW X C) (mulVecW (mulVecW Q C) (constVec W m))).maxSz Mtop := fun X Q hX hQ =>
    maxSz_mono (maxSz_addVecW_simple (maxSz_mono (maxSz_mulVecW_simple hX hC) hM1_M2)
      (maxSz_mulVecW_simple (maxSz_mulVecW_simple hQ hC) (maxSz_mono (maxSz_constVec W m) hM1_1)))
      (Nat.le_trans (addSz_le_mulSz W M2)
        (mulSz_mono (mulSz_mono (mulSz_mono (Nat.le_trans (le_addSz W M).1 (le_addSz W _).1)))))
  have hch1 := fveceq_trans_top hΓt (hXC_QCm A h1.Q₁ hA h1.hQ₁) (hXQmC A h1.Q₁ hA h1.hQ₁)
    (hXQmC B h1.Q₂ hB h1.hQ₂) hU_top
    (fveceq_symm_top hΓt (hXQmC A h1.Q₁ hA h1.hQ₁) (hXC_QCm A h1.Q₁ hA h1.hQ₁) hU_top hL) hmid
  have hfin := fveceq_trans_top hΓt (hXC_QCm A h1.Q₁ hA h1.hQ₁) (hXQmC B h1.Q₂ hB h1.hQ₂)
    (hXC_QCm B h1.Q₂ hB h1.hQ₂) hU_top hch1 hR
  have hz1 := zeroAbove_mulVecW_u hΓ h1.hQ₁ hC hM (Nat.le_trans (barStep_mono hM_top) hU_top)
    (zeroAbove_mono h1.hzQ₁ (Nat.le_refl K) (by rw [Nat.one_mul]; exact hSU))
    (zeroAbove_mono hzC (Nat.le_refl K_C) (by rw [Nat.one_mul]; exact hSU))
  have hz2 := zeroAbove_mulVecW_u hΓ h1.hQ₂ hC hM (Nat.le_trans (barStep_mono hM_top) hU_top)
    (zeroAbove_mono h1.hzQ₂ (Nat.le_refl K) (by rw [Nat.one_mul]; exact hSU))
    (zeroAbove_mono hzC (Nat.le_refl K_C) (by rw [Nat.one_mul]; exact hSU))
  have h8 : (W + 16) ^ 5 + 1 + ((W + 16) ^ 3 * (1 + 1) + 1) + 1 + (W + 16) ^ 5 + 1 ≤ (W + 16) ^ 8 := by
    have h16_5 : 16 * (W + 16) ^ 5 ≤ (W + 16) ^ 8 :=
      Nat.le_trans (bar_16_mul_pow W 5) (bar_pow_le (by omega))
    have h3_5 : (W + 16) ^ 3 ≤ (W + 16) ^ 5 := bar_pow_le (by omega)
    have h1_5 : 1 ≤ (W + 16) ^ 5 := Nat.pow_pos (by omega)
    omega
  have hz8 : (W + 16) ^ 4 * (1 + 1) + 1 ≤ (W + 16) ^ 8 := by
    have h16_4 : 16 * (W + 16) ^ 4 ≤ (W + 16) ^ 8 :=
      Nat.le_trans (bar_16_mul_pow W 4) (bar_pow_le (by omega))
    have h1_4 : 1 ≤ (W + 16) ^ 4 := Nat.pow_pos (by omega)
    omega
  exact ⟨mulVecW h1.Q₁ C, mulVecW h1.Q₂ C,
    maxSz_mulVecW_simple h1.hQ₁ hC, maxSz_mulVecW_simple h1.hQ₂ hC,
    zeroAbove_mono hz1 (Nat.le_refl _) (Nat.mul_le_mul_right U hz8),
    zeroAbove_mono hz2 (Nat.le_refl _) (Nat.mul_le_mul_right U hz8),
    fveceq_mono hfin (Nat.mul_le_mul_right U h8)⟩

/-- Left multiplication of `FModEq`: `A ≡ B (mod m)` implies `C * A ≡ C * B (mod m)`. -/
def fmodeq_mul_left {W M K K_C S : Nat} {Γ : BForm} {A B C : BVec W} {m : Nat}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M) (hM : 1 ≤ M)
    (hzC : ZeroAbove Γ C K_C S) (h1 : FModEq Γ m K M A B S) :
    FModEq Γ m (K + K_C) (mulSz W M) (mulVecW C A) (mulVecW C B)
      ((W + 16) ^ 9 * (S + barStep W (barSz W M))) := by
  let M1 := mulSz W M
  let M2 := mulSz W M1
  let Mtop := barSz W M
  let U := S + barStep W Mtop
  have hr := fmodeq_mul_right hΓ hA hB hC hM hzC h1
  have hM_M1 : M ≤ M1 := (le_mulSz W M).1
  have hM1_M2 : M1 ≤ M2 := (le_mulSz W M1).1
  have hM2_top : M2 ≤ Mtop := by
    dsimp only [M2, M1, Mtop, barSz]
    exact Nat.le_trans (mulSz_mono (mulSz_mono (Nat.le_trans (le_addSz W M).1 (le_addSz W _).1)))
      (le_mulSz W _).1
  have hM_top : M ≤ Mtop := (le_barSz W M).1
  have hM1_top : M1 ≤ Mtop := Nat.le_trans hM1_M2 hM2_top
  have hM1_1 : 1 ≤ M1 := (le_mulSz W M).2.2
  have hMt1 : 1 ≤ Mtop := (le_barSz W M).2
  have hU_top : barStep W Mtop ≤ U := Nat.le_add_left _ S
  have hΓt : Γ.bSize ≤ Mtop := Nat.le_trans hΓ hM_top
  have hAt : A.maxSz Mtop := maxSz_mono hA hM_top
  have hBt : B.maxSz Mtop := maxSz_mono hB hM_top
  have hCt : C.maxSz Mtop := maxSz_mono hC hM_top
  have hQ1m : (mulVecW hr.Q₁ (constVec W m)).maxSz M2 :=
    maxSz_mulVecW_simple hr.hQ₁ (maxSz_mono (maxSz_constVec W m) hM1_1)
  have hQ2m : (mulVecW hr.Q₂ (constVec W m)).maxSz M2 :=
    maxSz_mulVecW_simple hr.hQ₂ (maxSz_mono (maxSz_constVec W m) hM1_1)
  have hQ1mt : (mulVecW hr.Q₁ (constVec W m)).maxSz Mtop := maxSz_mono hQ1m hM2_top
  have hQ2mt : (mulVecW hr.Q₂ (constVec W m)).maxSz Mtop := maxSz_mono hQ2m hM2_top
  have hCA : (mulVecW C A).maxSz Mtop := maxSz_mono (maxSz_mulVecW_simple hC hA) hM1_top
  have hAC : (mulVecW A C).maxSz Mtop := maxSz_mono (maxSz_mulVecW_simple hA hC) hM1_top
  have hCB : (mulVecW C B).maxSz Mtop := maxSz_mono (maxSz_mulVecW_simple hC hB) hM1_top
  have hBC : (mulVecW B C).maxSz Mtop := maxSz_mono (maxSz_mulVecW_simple hB hC) hM1_top
  have hadd_top : ∀ {X Y : BVec W}, X.maxSz M2 → Y.maxSz M2 → (addVecW X Y).maxSz Mtop := fun hX hY =>
    maxSz_mono (maxSz_addVecW_simple hX hY)
      (Nat.le_trans (addSz_le_mulSz W M2)
        (mulSz_mono (mulSz_mono (mulSz_mono (Nat.le_trans (le_addSz W M).1 (le_addSz W _).1)))))
  have hL := fveceq_add_cong_top hΓt hCA hAC hQ1mt hQ1mt hU_top
    (fveceq_mul_comm_top hΓt hCt hAt hMt1 hU_top) (fveceq_refl_top _ hΓt hQ1mt hU_top)
  have hR := fveceq_add_cong_top hΓt hBC hCB hQ2mt hQ2mt hU_top
    (fveceq_mul_comm_top hΓt hBt hCt hMt1 hU_top) (fveceq_refl_top _ hΓt hQ2mt hU_top)
  have h12 := fveceq_trans_top hΓt
    (hadd_top (maxSz_mono (maxSz_mulVecW_simple hC hA) hM1_M2) hQ1m)
    (hadd_top (maxSz_mono (maxSz_mulVecW_simple hA hC) hM1_M2) hQ1m)
    (hadd_top (maxSz_mono (maxSz_mulVecW_simple hB hC) hM1_M2) hQ2m) hU_top hL hr.heq
  have h123 := fveceq_trans_top hΓt
    (hadd_top (maxSz_mono (maxSz_mulVecW_simple hC hA) hM1_M2) hQ1m)
    (hadd_top (maxSz_mono (maxSz_mulVecW_simple hB hC) hM1_M2) hQ2m)
    (hadd_top (maxSz_mono (maxSz_mulVecW_simple hC hB) hM1_M2) hQ2m) hU_top h12 hR
  have h9 : (W + 16) * (1 + 1) + 1 + (W + 16) ^ 8 + 1 + ((W + 16) * (1 + 1) + 1) + 1 ≤ (W + 16) ^ 9 := by
    have h16_8 : 16 * (W + 16) ^ 8 ≤ (W + 16) ^ 9 := bar_16_mul_pow W 8
    have h16_1 : 16 * (W + 16) ≤ (W + 16) ^ 8 :=
      Nat.le_trans (by simpa [Nat.pow_one] using bar_16_mul_pow W 1) (bar_pow_le (by omega))
    omega
  exact ⟨hr.Q₁, hr.Q₂, hr.hQ₁, hr.hQ₂,
    zeroAbove_mono hr.hzQ₁ (Nat.le_refl _) (Nat.mul_le_mul_right U (bar_pow_le (by omega))),
    zeroAbove_mono hr.hzQ₂ (Nat.le_refl _) (Nat.mul_le_mul_right U (bar_pow_le (by omega))),
    fveceq_mono h123 (Nat.mul_le_mul_right U h9)⟩

/-- Full multiplication congruence of `FModEq`: `A ≡ B` and `C ≡ D (mod m)` imply `A * C ≡ B * D (mod m)`. -/
def fmodeq_mul {W M K K_B K_C S : Nat} {Γ : BForm} {A B C D : BVec W} {m : Nat}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M) (hD : D.maxSz M) (hM : 1 ≤ M)
    (hzB : ZeroAbove Γ B K_B S) (hzC : ZeroAbove Γ C K_C S)
    (h1 : FModEq Γ m K M A B S) (h2 : FModEq Γ m K M C D S) :
    FModEq Γ m (K + K_B + K_C + 1) (addSz W (mulSz W M)) (mulVecW A C) (mulVecW B D)
      ((W + 16) ^ 18 * (S + barStep W (barSz W M))) := by
  let M1 := mulSz W M
  let U := S + barStep W (barSz W M)
  have hM_M1 : M ≤ M1 := (le_mulSz W M).1
  have hM1_1 : 1 ≤ M1 := (le_mulSz W M).2.2
  have hAC : (mulVecW A C).maxSz M1 := maxSz_mulVecW_simple hA hC
  have hBC : (mulVecW B C).maxSz M1 := maxSz_mulVecW_simple hB hC
  have hBD : (mulVecW B D).maxSz M1 := maxSz_mulVecW_simple hB hD
  have hL := fmodeq_mono (fmodeq_mul_right hΓ hA hB hC hM hzC h1)
    (by omega : K + K_C ≤ K + K_B + K_C) (Nat.le_refl M1)
    (Nat.mul_le_mul_right U (bar_pow_le (by omega : 8 ≤ 9)))
  have hR := fmodeq_mono (fmodeq_mul_left hΓ hC hD hB hM hzB h2)
    (by omega : K + K_B ≤ K + K_B + K_C) (Nat.le_refl M1) (Nat.le_refl _)
  have htr := fmodeq_trans (Nat.le_trans hΓ hM_M1) hAC hBC hBD hM1_1 hL hR
  refine fmodeq_mono htr (Nat.le_refl _) (Nat.le_refl _) ?_
  have hbar : barStep W (mulSz W (addSz W M1)) ≤ barStep W (barSz W M) :=
    barStep_mono (by
      dsimp only [M1, barSz]
      exact Nat.le_trans (mulSz_mono (addSz_le_mulSz W (mulSz W M)))
        (mulSz_mono (mulSz_mono (mulSz_mono (Nat.le_trans (le_addSz W M).1 (le_addSz W _).1)))))
  have hbarU : barStep W (mulSz W (addSz W M1)) ≤ U := Nat.le_trans hbar (Nat.le_add_left _ S)
  have hsum : (W + 16) ^ 9 * U + barStep W (mulSz W (addSz W M1)) ≤ 2 * (W + 16) ^ 9 * U := by
    have h1U : 1 * U ≤ (W + 16) ^ 9 * U :=
      Nat.mul_le_mul_right U (Nat.pow_pos (show 0 < W + 16 by omega))
    rw [Nat.one_mul] at h1U
    have h2 : 2 * (W + 16) ^ 9 * U = (W + 16) ^ 9 * U + (W + 16) ^ 9 * U := by
      rw [Nat.mul_assoc 2, Nat.two_mul]
    rw [h2]; exact Nat.add_le_add_left (Nat.le_trans hbarU h1U) _
  have hmul : (W + 16) ^ 8 * (2 * (W + 16) ^ 9 * U) ≤ (W + 16) ^ 18 * U := by
    have hp : (W + 16) ^ 8 * (2 * (W + 16) ^ 9) = 2 * (W + 16) ^ 17 := by
      rw [Nat.mul_left_comm ((W + 16) ^ 8) 2, ← Nat.pow_add]
    rw [← Nat.mul_assoc, hp]
    exact Nat.mul_le_mul_right U
      (Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ 16)) (bar_16_mul_pow W 17))
  exact Nat.le_trans (Nat.mul_le_mul_left _ hsum) hmul

/-- Additive cut under shared context `Γ`: from `Γ ⊢ ψ` (size `S₁`) and `Γ ∧ ψ ⊢ φ` (size `S₂`),
derive `Γ ⊢ φ` in strictly additive size `S₁ + S₂ + 3610 * (Γ.bSize + ψ.bSize + φ.bSize) + 7120`. -/
theorem fderives_cut_and {Γ ψ φ : BForm} {S₁ S₂ : Nat}
    (h₁ : FDerives Γ ψ S₁) (h₂ : FDerives (.and Γ ψ) φ S₂) :
    FDerives Γ φ (S₁ + S₂ + 3610 * (Γ.bSize + ψ.bSize + φ.bSize) + 7120) :=
  (fderives_mp (fderives_curry h₂) h₁).mono (by omega)

/-- Single packed formula asserting bit-by-bit equality of two `W`-bit vectors `A` and `B`. -/
def vecEqForm {W : Nat} (A B : BVec W) : BForm :=
  conjList (List.ofFn fun j : Fin W => (A j).iff (B j))

/-- Formula size bound on `vecEqForm A B`: bounded by `addSz W M`. -/
theorem bSize_vecEqForm_le {W M : Nat} {A B : BVec W} (hA : A.maxSz M) (hB : B.maxSz M) :
    (vecEqForm A B).bSize ≤ addSz W M := by
  have hmem : ∀ φ ∈ (List.ofFn fun j : Fin W => (A j).iff (B j)), φ.bSize ≤ 4 * M + 5 := by
    intro φ hφ
    rcases List.mem_ofFn.mp hφ with ⟨j, rfl⟩
    have ha := hA j
    have hb := hB j
    dsimp only [BForm.iff, BForm.bSize]
    omega
  have hb := bSize_conjList_le _ (4 * M + 5) hmem
  rw [List.length_ofFn] at hb
  have h1 : W * (4 * M + 5 + 1) + 1 ≤ 16 * (W + 2) * (M + 2) := by
    have h2 : W * (4 * M + 5 + 1) ≤ 4 * W * (M + 2) := by
      have hm : 4 * M + 5 + 1 ≤ 4 * (M + 2) := by omega
      have hmul := Nat.mul_le_mul_left W hm
      rw [Nat.mul_left_comm W 4] at hmul
      rw [Nat.mul_assoc 4 W (M + 2)]
      exact hmul
    have h3 : 4 * W * (M + 2) + 1 ≤ 16 * (W + 2) * (M + 2) := by
      have h4 : (4 * W + 1) * (M + 2) ≤ 16 * (W + 2) * (M + 2) :=
        Nat.mul_le_mul_right (M + 2) (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h4
      omega
    omega
  exact Nat.le_trans hb h1

/-- Pack `FVecEq Γ A B S` into a single `FDerives Γ (vecEqForm A B)`. -/
theorem fveceq_pack {W M S : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (h : FVecEq Γ A B S) :
    FDerives Γ (vecEqForm A B) ((W + 1) * (S + 50 * (M + W * (4 * M + 6) + (4 * M + 5) + 2))) := by
  have hmem : ∀ φ ∈ (List.ofFn fun j : Fin W => (A j).iff (B j)), φ.bSize ≤ 4 * M + 5 := by
    intro φ hφ
    rcases List.mem_ofFn.mp hφ with ⟨j, rfl⟩
    have ha := hA j; have hb := hB j; dsimp only [BForm.iff, BForm.bSize]; omega
  have hd : ∀ φ ∈ (List.ofFn fun j : Fin W => (A j).iff (B j)), FDerives Γ φ S := by
    intro φ hφ
    rcases List.mem_ofFn.mp hφ with ⟨j, rfl⟩
    exact h j
  have hi := fderives_conjList_intro Γ (4 * M + 5) S _ hmem hd
  rw [List.length_ofFn, show 4 * M + 5 + 1 = 4 * M + 6 by omega] at hi
  exact hi.mono (Nat.mul_le_mul_left _ (by omega))

/-- Unpack `FDerives Γ (vecEqForm A B) S` into `FVecEq Γ A B` with coefficient `1` on `S`. -/
theorem fveceq_unpack {W M S : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (h : FDerives Γ (vecEqForm A B) S) :
    FVecEq Γ A B (S + 50 * (W + 1) * (W * (4 * M + 6) + (4 * M + 5) + 2) +
      10 * M + 8 * addSz W M + 8 * (4 * M + 5) + 20) := by
  intro j
  have hmem : ∀ φ ∈ (List.ofFn fun i : Fin W => (A i).iff (B i)), φ.bSize ≤ 4 * M + 5 := by
    intro φ hφ
    rcases List.mem_ofFn.mp hφ with ⟨i, rfl⟩
    have ha := hA i; have hb := hB i; dsimp only [BForm.iff, BForm.bSize]; omega
  have hin : (A j).iff (B j) ∈ (List.ofFn fun i : Fin W => (A i).iff (B i)) :=
    List.mem_ofFn.mpr ⟨j, rfl⟩
  have he := fderives_conjList_elim (4 * M + 5) _ hmem ((A j).iff (B j)) hin
  rw [List.length_ofFn, show 4 * M + 5 + 1 = 4 * M + 6 by omega] at he
  have hs := fderives_syl h he
  have hsz := bSize_vecEqForm_le hA hB
  have hbj : ((A j).iff (B j)).bSize ≤ 4 * M + 5 := hmem _ hin
  exact hs.mono (by omega)

/-- Single packed formula asserting `A[j] ↔ ⊥` for all `K ≤ j < W`. -/
def zeroAboveForm {W : Nat} (A : BVec W) (K : Nat) : BForm :=
  conjList (List.ofFn fun j : Fin W => if K ≤ j.1 then (A j).iff .bot else .top)

/-- Formula size bound on `zeroAboveForm A K`: bounded by `addSz W M`. -/
theorem bSize_zeroAboveForm_le {W M : Nat} {A : BVec W} (hA : A.maxSz M) (K : Nat) :
    (zeroAboveForm A K).bSize ≤ addSz W M := by
  have hmem : ∀ φ ∈ (List.ofFn fun j : Fin W => if K ≤ j.1 then (A j).iff .bot else .top),
      φ.bSize ≤ 4 * M + 5 := by
    intro φ hφ
    rcases List.mem_ofFn.mp hφ with ⟨j, rfl⟩
    have ha := hA j
    split <;> dsimp only [BForm.iff, BForm.bSize] <;> omega
  have hb := bSize_conjList_le _ (4 * M + 5) hmem
  rw [List.length_ofFn] at hb
  have h1 : W * (4 * M + 5 + 1) + 1 ≤ 16 * (W + 2) * (M + 2) := by
    have h2 : W * (4 * M + 5 + 1) ≤ 4 * W * (M + 2) := by
      have hm : 4 * M + 5 + 1 ≤ 4 * (M + 2) := by omega
      have hmul := Nat.mul_le_mul_left W hm
      rw [Nat.mul_left_comm W 4] at hmul
      rw [Nat.mul_assoc 4 W (M + 2)]
      exact hmul
    have h3 : 4 * W * (M + 2) + 1 ≤ 16 * (W + 2) * (M + 2) := by
      have h4 : (4 * W + 1) * (M + 2) ≤ 16 * (W + 2) * (M + 2) :=
        Nat.mul_le_mul_right (M + 2) (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h4
      omega
    omega
  exact Nat.le_trans hb h1

/-- Pack `ZeroAbove Γ A K S` into a single `FDerives Γ (zeroAboveForm A K)`. -/
theorem zeroAbove_pack {W M K S : Nat} {Γ : BForm} {A : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hz : ZeroAbove Γ A K S) :
    FDerives Γ (zeroAboveForm A K)
      ((W + 1) * ((S + 4 * M + 12) + 50 * (M + W * (4 * M + 6) + (4 * M + 5) + 2))) := by
  have hmem : ∀ φ ∈ (List.ofFn fun j : Fin W => if K ≤ j.1 then (A j).iff .bot else .top),
      φ.bSize ≤ 4 * M + 5 := by
    intro φ hφ
    rcases List.mem_ofFn.mp hφ with ⟨j, rfl⟩
    have ha := hA j; split <;> dsimp only [BForm.iff, BForm.bSize] <;> omega
  have hd : ∀ φ ∈ (List.ofFn fun j : Fin W => if K ≤ j.1 then (A j).iff .bot else .top),
      FDerives Γ φ (S + 4 * M + 12) := by
    intro φ hφ
    rcases List.mem_ofFn.mp hφ with ⟨j, rfl⟩
    if hj : K ≤ j.1 then
      rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hj))]
      exact (hz j hj).mono (by omega)
    else
      rw [ite_eq_right_iff.mpr (fun hy => False.elim (hj hy))]
      exact (fderives_weaken Γ (fproves_ax .axTop)).mono
        (by dsimp only [FregeAxiom.formula, BForm.bSize]; omega)
  have hi := fderives_conjList_intro Γ (4 * M + 5) (S + 4 * M + 12) _ hmem hd
  rw [List.length_ofFn, show 4 * M + 5 + 1 = 4 * M + 6 by omega] at hi
  exact hi.mono (Nat.mul_le_mul_left _ (by omega))

/-- Unpack `FDerives Γ (zeroAboveForm A K) S` into `ZeroAbove Γ A K` with coefficient `1` on `S`. -/
theorem zeroAbove_unpack {W M K S : Nat} {Γ : BForm} {A : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (h : FDerives Γ (zeroAboveForm A K) S) :
    ZeroAbove Γ A K (S + 50 * (W + 1) * (W * (4 * M + 6) + (4 * M + 5) + 2) +
      10 * M + 8 * addSz W M + 8 * (4 * M + 5) + 20) := by
  intro j hKj
  have hmem : ∀ φ ∈ (List.ofFn fun i : Fin W => if K ≤ i.1 then (A i).iff .bot else .top),
      φ.bSize ≤ 4 * M + 5 := by
    intro φ hφ
    rcases List.mem_ofFn.mp hφ with ⟨i, rfl⟩
    have ha := hA i; split <;> dsimp only [BForm.iff, BForm.bSize] <;> omega
  have hin : (A j).iff .bot ∈ (List.ofFn fun i : Fin W => if K ≤ i.1 then (A i).iff .bot else .top) :=
    List.mem_ofFn.mpr ⟨j, by rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hKj))]⟩
  have he := fderives_conjList_elim (4 * M + 5) _ hmem ((A j).iff .bot) hin
  rw [List.length_ofFn, show 4 * M + 5 + 1 = 4 * M + 6 by omega] at he
  have hs := fderives_syl h he
  have hsz := bSize_zeroAboveForm_le hA K
  have hbj : ((A j).iff .bot).bSize ≤ 4 * M + 5 := hmem _ hin
  exact hs.mono (by omega)

/-- Helper for `fmodeq_reset`: given `RA = RB` and the `divConst` decompositions of `A` and `B`,
derive `A + QB * P = B + QA * P` under an opaque ceiling `Mtop` and unit `U`. -/
private theorem fmodeq_reset_combine {W M M1 Mtop U K P : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hM : 1 ≤ M)
    (hM1 : M1 = mulSz W M) (hM_M1 : M ≤ M1) (hM1_top : M1 ≤ Mtop)
    (hM2_top : mulSz W M1 ≤ Mtop) (hM3_top : addSz W (mulSz W M1) ≤ Mtop)
    (hM3a_top : addSz W (addSz W (mulSz W M1)) ≤ Mtop)
    (hM3aa_top : addSz W (addSz W (addSz W (mulSz W M1))) ≤ Mtop)
    (hU_top : barStep W Mtop ≤ U)
    (hDecompA : FVecEq Γ (addVecW (mulVecW (divConst W K P A) (constVec W P)) (remConst W K P A))
      A ((W + 16) ^ 36 * U))
    (hDecompB : FVecEq Γ (addVecW (mulVecW (divConst W K P B) (constVec W P)) (remConst W K P B))
      B ((W + 16) ^ 36 * U))
    (hRA_RB : FVecEq Γ (remConst W K P A) (remConst W K P B) ((W + 16) ^ 76 * U)) :
    FVecEq Γ (addVecW A (mulVecW (divConst W K P B) (constVec W P)))
      (addVecW B (mulVecW (divConst W K P A) (constVec W P))) ((W + 16) ^ 80 * U) := by
  let QA := divConst W K P A
  let RA := remConst W K P A
  let QB := divConst W K P B
  let RB := remConst W K P B
  have hQA1 : QA.maxSz M1 := by rw [hM1]; exact maxSz_divConst hA hM K P
  have hQB1 : QB.maxSz M1 := by rw [hM1]; exact maxSz_divConst hB hM K P
  have hRA_sz : RA.maxSz (addSz W (mulSz W M1)) := by rw [hM1]; exact maxSz_remConst hA hM K P
  have hRB_sz : RB.maxSz (addSz W (mulSz W M1)) := by rw [hM1]; exact maxSz_remConst hB hM K P
  have hM1_1 : 1 ≤ M1 := Nat.le_trans hM hM_M1
  have hΓt : Γ.bSize ≤ Mtop := Nat.le_trans hΓ (Nat.le_trans hM_M1 hM1_top)
  have hAt : A.maxSz Mtop := maxSz_mono hA (Nat.le_trans hM_M1 hM1_top)
  have hBt : B.maxSz Mtop := maxSz_mono hB (Nat.le_trans hM_M1 hM1_top)
  have hRAt : RA.maxSz Mtop := maxSz_mono hRA_sz hM3_top
  have hRBt : RB.maxSz Mtop := maxSz_mono hRB_sz hM3_top
  have hQAP_2 : (mulVecW QA (constVec W P)).maxSz (mulSz W M1) :=
    maxSz_mulVecW_simple hQA1 (maxSz_mono (maxSz_constVec W P) hM1_1)
  have hQBP_2 : (mulVecW QB (constVec W P)).maxSz (mulSz W M1) :=
    maxSz_mulVecW_simple hQB1 (maxSz_mono (maxSz_constVec W P) hM1_1)
  have hQAP_s : (mulVecW QA (constVec W P)).maxSz (addSz W (mulSz W M1)) :=
    maxSz_mono hQAP_2 (le_addSz W _).1
  have hQBP_s : (mulVecW QB (constVec W P)).maxSz (addSz W (mulSz W M1)) :=
    maxSz_mono hQBP_2 (le_addSz W _).1
  have hQAP : (mulVecW QA (constVec W P)).maxSz Mtop := maxSz_mono hQAP_2 hM2_top
  have hQBP : (mulVecW QB (constVec W P)).maxSz Mtop := maxSz_mono hQBP_2 hM2_top
  have hQAP_RA : (addVecW (mulVecW QA (constVec W P)) RA).maxSz Mtop :=
    maxSz_mono (maxSz_addVecW_simple hQAP_s hRA_sz) hM3a_top
  have hQBP_RB : (addVecW (mulVecW QB (constVec W P)) RB).maxSz Mtop :=
    maxSz_mono (maxSz_addVecW_simple hQBP_s hRB_sz) hM3a_top
  have hsz3 : ∀ (X Y Z : BVec W), X.maxSz (addSz W (mulSz W M1)) → Y.maxSz (addSz W (mulSz W M1)) →
      Z.maxSz (addSz W (mulSz W M1)) → (addVecW (addVecW X Y) Z).maxSz Mtop := fun X Y Z hX hY hZ =>
    maxSz_mono (maxSz_addVecW_simple (maxSz_addVecW_simple hX hY) (maxSz_mono hZ (le_addSz W _).1)) hM3aa_top
  have hswap3 : ∀ (X Y Z : BVec W), X.maxSz (addSz W (mulSz W M1)) → Y.maxSz (addSz W (mulSz W M1)) →
      Z.maxSz (addSz W (mulSz W M1)) →
      FVecEq Γ (addVecW (addVecW X Y) Z) (addVecW (addVecW X Z) Y) ((W + 16) ^ 3 * U) := by
    intro X Y Z hX hY hZ
    have hXt : X.maxSz Mtop := maxSz_mono hX hM3_top
    have hYt : Y.maxSz Mtop := maxSz_mono hY hM3_top
    have hZt : Z.maxSz Mtop := maxSz_mono hZ hM3_top
    have hYZ : (addVecW Y Z).maxSz Mtop := maxSz_mono (maxSz_addVecW_simple hY hZ) hM3a_top
    have hZY : (addVecW Z Y).maxSz Mtop := maxSz_mono (maxSz_addVecW_simple hZ hY) hM3a_top
    have hX_YZ : (addVecW X (addVecW Y Z)).maxSz Mtop :=
      maxSz_mono (maxSz_addVecW_simple (maxSz_mono hX (le_addSz W _).1) (maxSz_addVecW_simple hY hZ)) hM3aa_top
    have hX_ZY : (addVecW X (addVecW Z Y)).maxSz Mtop :=
      maxSz_mono (maxSz_addVecW_simple (maxSz_mono hX (le_addSz W _).1) (maxSz_addVecW_simple hZ hY)) hM3aa_top
    have s1 := fveceq_add_assoc_top hΓt hXt hYt hZt hU_top
    have s2 := fveceq_add_cong_top hΓt hXt hXt hYZ hZY hU_top
      (fveceq_refl_top X hΓt hXt hU_top) (fveceq_add_comm_top hΓt hYt hZt hU_top)
    have s3 := fveceq_symm_top hΓt (hsz3 X Z Y hX hZ hY) hX_ZY hU_top (fveceq_add_assoc_top hΓt hXt hZt hYt hU_top)
    have s12 := fveceq_trans_top hΓt (hsz3 X Y Z hX hY hZ) hX_YZ hX_ZY hU_top s1 s2
    have s123 := fveceq_trans_top hΓt (hsz3 X Y Z hX hY hZ) hX_ZY (hsz3 X Z Y hX hZ hY) hU_top s12 s3
    refine fveceq_mono s123 (Nat.mul_le_mul_right U ?_)
    have h16_1 : 16 * (W + 16) ≤ (W + 16) ^ 3 :=
      Nat.le_trans (by simpa [Nat.pow_one] using bar_16_mul_pow W 1) (bar_pow_le (by omega))
    omega
  have hA_QBP : (addVecW A (mulVecW QB (constVec W P))).maxSz Mtop :=
    maxSz_mono (maxSz_addVecW_simple (maxSz_mono hA
      (Nat.le_trans hM_M1 (Nat.le_trans (le_mulSz W M1).1 (le_addSz W _).1))) hQBP_s) hM3a_top
  have hB_QAP : (addVecW B (mulVecW QA (constVec W P))).maxSz Mtop :=
    maxSz_mono (maxSz_addVecW_simple (maxSz_mono hB
      (Nat.le_trans hM_M1 (Nat.le_trans (le_mulSz W M1).1 (le_addSz W _).1))) hQAP_s) hM3a_top
  have he1 := fveceq_add_cong_top hΓt hAt hQAP_RA hQBP hQBP hU_top
    (fveceq_symm_top hΓt hQAP_RA hAt hU_top hDecompA) (fveceq_refl_top _ hΓt hQBP hU_top)
  have he2 := hswap3 (mulVecW QA (constVec W P)) RA (mulVecW QB (constVec W P)) hQAP_s hRA_sz hQBP_s
  have he3 := fveceq_add_cong_top hΓt
    (maxSz_mono (maxSz_addVecW_simple hQAP_s hQBP_s) hM3a_top)
    (maxSz_mono (maxSz_addVecW_simple hQBP_s hQAP_s) hM3a_top) hRAt hRBt hU_top
    (fveceq_add_comm_top hΓt hQAP hQBP hU_top) hRA_RB
  have he4 := fveceq_symm_top hΓt
    (hsz3 (mulVecW QB (constVec W P)) RB (mulVecW QA (constVec W P)) hQBP_s hRB_sz hQAP_s)
    (hsz3 (mulVecW QB (constVec W P)) (mulVecW QA (constVec W P)) RB hQBP_s hQAP_s hRB_sz)
    hU_top (hswap3 (mulVecW QB (constVec W P)) RB (mulVecW QA (constVec W P)) hQBP_s hRB_sz hQAP_s)
  have he5 := fveceq_add_cong_top hΓt hQBP_RB hBt hQAP hQAP hU_top hDecompB (fveceq_refl_top _ hΓt hQAP hU_top)
  have hc12 := fveceq_trans_top hΓt hA_QBP
    (hsz3 (mulVecW QA (constVec W P)) RA (mulVecW QB (constVec W P)) hQAP_s hRA_sz hQBP_s)
    (hsz3 (mulVecW QA (constVec W P)) (mulVecW QB (constVec W P)) RA hQAP_s hQBP_s hRA_sz) hU_top he1 he2
  have hc13 := fveceq_trans_top hΓt hA_QBP
    (hsz3 (mulVecW QA (constVec W P)) (mulVecW QB (constVec W P)) RA hQAP_s hQBP_s hRA_sz)
    (hsz3 (mulVecW QB (constVec W P)) (mulVecW QA (constVec W P)) RB hQBP_s hQAP_s hRB_sz) hU_top hc12 he3
  have hc14 := fveceq_trans_top hΓt hA_QBP
    (hsz3 (mulVecW QB (constVec W P)) (mulVecW QA (constVec W P)) RB hQBP_s hQAP_s hRB_sz)
    (hsz3 (mulVecW QB (constVec W P)) RB (mulVecW QA (constVec W P)) hQBP_s hRB_sz hQAP_s) hU_top hc13 he4
  have hc15 := fveceq_trans_top hΓt hA_QBP
    (hsz3 (mulVecW QB (constVec W P)) RB (mulVecW QA (constVec W P)) hQBP_s hRB_sz hQAP_s) hB_QAP hU_top hc14 he5
  refine fveceq_mono hc15 (Nat.mul_le_mul_right U ?_)
  let p := W + 16
  have hp77 : p * p ^ 76 = p ^ 77 := by
    rw [show (77 : Nat) = 76 + 1 from rfl, Nat.pow_succ p 76, Nat.mul_comm]
  have hp37 : p * p ^ 36 = p ^ 37 := by
    rw [show (37 : Nat) = 36 + 1 from rfl, Nat.pow_succ p 36, Nat.mul_comm]
  have h16_77 : 16 * p ^ 77 ≤ p ^ 80 := Nat.le_trans (bar_16_mul_pow W 77) (bar_pow_le (by omega))
  have h37_77 : p ^ 37 ≤ p ^ 77 := bar_pow_le (by omega)
  have h3_77 : p ^ 3 ≤ p ^ 77 := bar_pow_le (by omega)
  have h1_77 : p ≤ p ^ 77 := by simpa [Nat.pow_one] using bar_pow_le (W := W) (show 1 ≤ 77 by omega)
  have h16 : 16 ≤ p := by dsimp only [p]; omega
  have hm1 : p * (p ^ 36 + 1 + 1) = p ^ 37 + 2 * p := by
    rw [show p ^ 36 + 1 + 1 = p ^ 36 + 2 by omega, Nat.mul_add, hp37, Nat.mul_comm p 2]
  have hm2 : p * (1 + p ^ 76) = p + p ^ 77 := by rw [Nat.mul_add, Nat.mul_one, hp77]
  have hm3 : p * (p ^ 36 + 1) = p ^ 37 + p := by rw [Nat.mul_add, Nat.mul_one, hp37]
  dsimp only [p] at hm1 hm2 hm3 hp77 hp37 h16_77 h37_77 h3_77 h1_77 h16 ⊢
  omega

/-- Opaque-unit helper for `fmodeq_reset`: proves `remConst A = remConst B` under opaque `U`. -/
private theorem fmodeq_reset_ra_rb {W M M' M2 M3 M4 K K' S U0 U P : Nat}
    {Γ : BForm} {A B : BVec W}
    (hΓ2 : Γ.bSize ≤ M2) (hA2 : A.maxSz M2) (hB2 : B.maxSz M2)
    (hRA_2 : (remConst W K P A).maxSz M2) (hRB_2 : (remConst W K P B).maxSz M2)
    (hM2_1 : 1 ≤ M2) (hM2_M3 : M2 ≤ M3) (hM3_1 : 1 ≤ M3) (hM3_M4 : M3 ≤ M4) (hM4_1 : 1 ≤ M4)
    (hM3_eq : M3 = addSz W M2) (hM4_eq : M4 = addSz W M3)
    (hMM' : mulSz W M ≤ M') (hM'_M2 : M' ≤ M2) (hPK : P < 2 ^ K) (hKK' : K + 1 ≤ K')
    (hK'W : 2 * K' + 8 ≤ W) (hU0_U : U0 ≤ U) (hSU : S ≤ U)
    (hrc2 : ruleCost (addSz W (mulSz W M2)) ≤ U)
    (hbar2 : barStep W (mulSz W (addSz W M2)) ≤ U)
    (hbar3 : barStep W (mulSz W (addSz W M3)) ≤ U)
    (hring4 : ringStep W (mulSz W (addSz W (addSz W (addSz W M4)))) ≤ U)
    (hrcM4 : ruleCost M4 ≤ U) (hrcAM4 : ruleCost (addSz W (mulSz W M4)) ≤ U)
    (hvsM4 : vecStep W (mulSz W M4) ≤ U)
    (hmA : FModEq Γ P (K + 1) (mulSz W M) A (remConst W K P A) ((W + 16) ^ 38 * U0))
    (hmB : FModEq Γ P (K + 1) (mulSz W M) B (remConst W K P B) ((W + 16) ^ 38 * U0))
    (hAlt : FDerives Γ (ltVec (remConst W K P A) (constVec W P)) ((W + 16) ^ 36 * U0))
    (hBlt : FDerives Γ (ltVec (remConst W K P B) (constVec W P)) ((W + 16) ^ 36 * U0))
    (hEq : FModEq Γ P K' M' A B S) :
    FVecEq Γ (remConst W K P A) (remConst W K P B) ((W + 16) ^ 76 * U) := by
  let RA := remConst W K P A
  let RB := remConst W K P B
  have hmRA : FModEq Γ P K' M2 RA A ((W + 16) ^ 39 * U) := by
    have hs := fmodeq_symm hΓ2 hA2 hRA_2 hM2_1 (Nat.le_refl M2)
      (fmodeq_mono hmA hKK' (Nat.le_trans hMM' hM'_M2) (Nat.mul_le_mul_left _ hU0_U))
    refine fmodeq_mono hs (Nat.le_refl _) (Nat.le_refl _) ?_
    have h38 : (W + 16) ^ 38 * U + U ≤ (W + 16) ^ 39 * U := by
      rw [← Nat.add_one_mul]
      exact Nat.mul_le_mul_right U (by
        have h16 : 16 * (W + 16) ^ 38 ≤ (W + 16) ^ 39 := bar_16_mul_pow W 38
        have h1 : 1 ≤ (W + 16) ^ 38 := Nat.pow_pos (by omega)
        omega)
    exact Nat.le_trans (Nat.add_le_add_left hrc2 _) h38
  have htr1 := fmodeq_trans hΓ2 hRA_2 hA2 hB2 hM2_1 hmRA
    (fmodeq_mono hEq (Nat.le_refl K') hM'_M2
      (Nat.le_trans hSU (Nat.le_mul_of_pos_left U (Nat.pow_pos (show 0 < W + 16 by omega)))))
  have htr1_u : FModEq Γ P (K' + 1) M3 RA B ((W + 16) ^ 48 * U) := by
    rw [hM3_eq]
    refine fmodeq_mono htr1 (Nat.le_refl _) (Nat.le_refl _) ?_
    have h1 : (W + 16) ^ 39 * U + barStep W (mulSz W (addSz W M2)) ≤ 2 * (W + 16) ^ 39 * U := by
      have hU1 : 1 * U ≤ (W + 16) ^ 39 * U := Nat.mul_le_mul_right U (Nat.pow_pos (by omega))
      rw [Nat.one_mul] at hU1
      rw [Nat.mul_assoc 2, Nat.two_mul]
      exact Nat.add_le_add_left (Nat.le_trans hbar2 hU1) _
    have h2 : (W + 16) ^ 8 * (2 * (W + 16) ^ 39 * U) ≤ (W + 16) ^ 48 * U := by
      rw [← Nat.mul_assoc, Nat.mul_left_comm ((W + 16) ^ 8) 2, ← Nat.pow_add]
      exact Nat.mul_le_mul_right U
        (Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ 16)) (bar_16_mul_pow W 47))
    exact Nat.le_trans (Nat.mul_le_mul_left _ h1) h2
  have htr2_raw := fmodeq_trans (Nat.le_trans hΓ2 hM2_M3) (maxSz_mono hRA_2 hM2_M3) (maxSz_mono hB2 hM2_M3)
    (maxSz_mono hRB_2 hM2_M3) hM3_1 htr1_u
    (fmodeq_mono hmB (by omega : K + 1 ≤ K' + 1) (Nat.le_trans hMM' (Nat.le_trans hM'_M2 hM2_M3))
      (Nat.le_trans (Nat.mul_le_mul_left _ hU0_U) (Nat.mul_le_mul_right U (bar_pow_le (by omega)))))
  have htr2 : FModEq Γ P (K' + 2) M4 RA RB ((W + 16) ^ 57 * U) := by
    rw [hM4_eq]
    refine fmodeq_mono htr2_raw (Nat.le_refl _) (Nat.le_refl _) ?_
    have h1 : (W + 16) ^ 48 * U + barStep W (mulSz W (addSz W M3)) ≤ 2 * (W + 16) ^ 48 * U := by
      have hU1 : 1 * U ≤ (W + 16) ^ 48 * U := Nat.mul_le_mul_right U (Nat.pow_pos (by omega))
      rw [Nat.one_mul] at hU1; rw [Nat.mul_assoc 2, Nat.two_mul]
      exact Nat.add_le_add_left (Nat.le_trans hbar3 hU1) _
    have h2 : (W + 16) ^ 8 * (2 * (W + 16) ^ 48 * U) ≤ (W + 16) ^ 57 * U := by
      rw [← Nat.mul_assoc, Nat.mul_left_comm ((W + 16) ^ 8) 2, ← Nat.pow_add]
      exact Nat.mul_le_mul_right U
        (Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ 16)) (bar_16_mul_pow W 56))
    exact Nat.le_trans (Nat.mul_le_mul_left _ h1) h2
  have hPK2 : P < 2 ^ (K' + 2) :=
    Nat.lt_of_lt_of_le hPK (Nat.pow_le_pow_right (by omega) (by omega))
  have hS_lt : (W + 16) ^ 36 * U0 ≤ (W + 16) ^ 36 * U := Nat.mul_le_mul_left _ hU0_U
  have hRA_RB_raw := fmodeq_unique_lt (Nat.le_trans hΓ2 (Nat.le_trans hM2_M3 hM3_M4))
    (maxSz_mono hRA_2 (Nat.le_trans hM2_M3 hM3_M4)) (maxSz_mono hRB_2 (Nat.le_trans hM2_M3 hM3_M4)) hM4_1
    hPK2 (by omega : 2 * (K' + 2) + 4 ≤ W)
    (hAlt.mono hS_lt) (hBlt.mono hS_lt) htr2
  refine fveceq_mono hRA_RB_raw ?_
  let p := W + 16
  have h36_57 : p ^ 36 ≤ p ^ 57 := bar_pow_le (by omega)
  have h1_57 : 1 ≤ p ^ 57 := Nat.pow_pos (by omega)
  have hinner :
      (p ^ 57 * U + ruleCost M4) + p ^ 36 * U +
        (p ^ 57 * U + 2 * vecStep W (mulSz W M4) + 2 * ruleCost (addSz W (mulSz W M4))) +
        ringStep W (mulSz W (addSz W (addSz W (addSz W M4)))) ≤ 16 * p ^ 57 * U := by
    have hU_57 : U ≤ p ^ 57 * U := Nat.le_mul_of_pos_left U h1_57
    have h36U : p ^ 36 * U ≤ p ^ 57 * U := Nat.mul_le_mul_right U h36_57
    have h16e : 16 * p ^ 57 * U = p ^ 57 * U + p ^ 57 * U + p ^ 57 * U +
        p ^ 57 * U + p ^ 57 * U + p ^ 57 * U + p ^ 57 * U + 9 * (p ^ 57 * U) := by
      have : 16 = 1 + 1 + 1 + 1 + 1 + 1 + 1 + 9 := rfl
      rw [this]; repeat rw [Nat.add_mul]
      rw [Nat.one_mul, Nat.mul_assoc 9]
    omega
  have h100 : 100 * p ^ 9 * (16 * p ^ 57 * U) ≤ p ^ 70 * U := by
    have hle : 100 * p ^ 9 * (16 * p ^ 57) ≤ p ^ 70 := by
      have hre : 100 * p ^ 9 * (16 * p ^ 57) = 1600 * p ^ 66 := by
        rw [Nat.mul_assoc 100, Nat.mul_left_comm (p ^ 9) 16, ← Nat.pow_add, ← Nat.mul_assoc]
      rw [hre]
      have h1600 : 1600 ≤ 16 ^ 3 := by omega
      have h3 : 16 ^ 3 * p ^ 66 ≤ p ^ 69 := by
        have ha := bar_16_mul_pow W 66
        have hb := bar_16_mul_pow W 67
        have hc := bar_16_mul_pow W 68
        have heq : 16 ^ 3 * p ^ 66 = 16 * (16 * (16 * p ^ 66)) := by
          rw [show (16 : Nat) ^ 3 = 16 * (16 * 16) from rfl, Nat.mul_assoc, Nat.mul_assoc]
        rw [heq]
        exact Nat.le_trans (Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left 16 ha))
          (Nat.le_trans (Nat.mul_le_mul_left 16 hb) hc)
      exact Nat.le_trans (Nat.mul_le_mul_right _ h1600) (Nat.le_trans h3 (bar_pow_le (by omega)))
    rw [← Nat.mul_assoc (100 * p ^ 9)]
    exact Nat.mul_le_mul_right U hle
  have htot : p ^ 6 * (p ^ 70 * U) = p ^ 76 * U := by rw [← Nat.mul_assoc, ← Nat.pow_add]
  exact Nat.le_trans (Nat.mul_le_mul_left (p ^ 6)
    (Nat.le_trans (Nat.mul_le_mul_left (100 * p ^ 9) hinner) h100)) (Nat.le_of_eq htot)

/-- Quotient reset for `FModEq`: replaces arbitrary `(K', M')` congruence witnesses for `A ≡ B (mod P)`
with exact `divConst` witnesses `(K + 1, mulSz W M)`, preventing formula-size growth across inductions. -/
def fmodeq_reset {W M M' K K' S₀ S : Nat} {Γ : BForm} {A B : BVec W} {P : Nat}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hM : 1 ≤ M)
    (hMM' : mulSz W M ≤ M') (hP : 1 ≤ P) (hPK : P < 2 ^ K) (hKK' : K + 1 ≤ K')
    (hKW : 4 * K + 8 ≤ W) (hK'W : 2 * K' + 8 ≤ W)
    (hzA : ZeroAbove Γ A K S₀) (hzB : ZeroAbove Γ B K S₀)
    (hEq : FModEq Γ P K' M' A B S) :
    FModEq Γ P (K + 1) (mulSz W M) A B
      ((W + 16) ^ 80 * (S + divConstUnit W M' S₀)) := by
  let M1 := mulSz W M
  let U0 := divConstUnit W M S₀
  let U := S + divConstUnit W M' S₀
  have hM_M1 : M ≤ M1 := (le_mulSz W M).1
  have hM_M' : M ≤ M' := Nat.le_trans hM_M1 hMM'
  have hM'1 : 1 ≤ M' := Nat.le_trans hM hM_M'
  have hU0_U : U0 ≤ U :=
    Nat.le_trans (Nat.add_le_add_left (barStep_mono (barSz_mono (mulSz_mono (mulSz_mono hM_M')))) S₀)
      (Nat.le_add_left _ S)
  have hSU : S ≤ U := Nat.le_add_right S _
  let QA := divConst W K P A
  let RA := remConst W K P A
  let QB := divConst W K P B
  let RB := remConst W K P B
  have hspA := frege_divConst_spec hΓ hA hM hP hPK hKW hzA
  have hspB := frege_divConst_spec hΓ hB hM hP hPK hKW hzB
  have hmA := fmodeq_of_remConst hΓ hA hM hP hPK hKW hzA
  have hmB := fmodeq_of_remConst hΓ hB hM hP hPK hKW hzB
  have hRA_sz : RA.maxSz (addSz W (mulSz W M1)) := maxSz_remConst hA hM K P
  have hRB_sz : RB.maxSz (addSz W (mulSz W M1)) := maxSz_remConst hB hM K P
  let M2 := addSz W (mulSz W M')
  let M3 := addSz W M2
  let M4 := addSz W M3
  have hM'_M2 : M' ≤ M2 := Nat.le_trans (le_mulSz W M').1 (le_addSz W _).1
  have hM2_1 : 1 ≤ M2 := Nat.le_trans hM'1 hM'_M2
  have hM2_M3 : M2 ≤ M3 := (le_addSz W M2).1
  have hM3_1 : 1 ≤ M3 := (le_addSz W M2).2
  have hM3_M4 : M3 ≤ M4 := (le_addSz W M3).1
  have hM4_1 : 1 ≤ M4 := (le_addSz W M3).2
  have hRA_2 : RA.maxSz M2 := maxSz_mono hRA_sz (addSz_mono (mulSz_mono hMM'))
  have hRB_2 : RB.maxSz M2 := maxSz_mono hRB_sz (addSz_mono (mulSz_mono hMM'))
  have hA2 : A.maxSz M2 := maxSz_mono hA (Nat.le_trans hM_M' hM'_M2)
  have hB2 : B.maxSz M2 := maxSz_mono hB (Nat.le_trans hM_M' hM'_M2)
  have hΓ2 : Γ.bSize ≤ M2 := Nat.le_trans hΓ (Nat.le_trans hM_M' hM'_M2)
  have hrc2 : ruleCost (addSz W (mulSz W M2)) ≤ U := by
    have hms : addSz W (mulSz W M2) ≤ addSz W (barSz W (barSz W (mulSz W (mulSz W M')))) := by
      have h1 : mulSz W M2 ≤ barSz W (mulSz W (mulSz W M')) := by
        dsimp only [M2, barSz]
        exact Nat.le_trans (mulSz_mono (addSz_mono (le_mulSz W _).1))
          (Nat.le_trans (mulSz_mono (le_addSz W _).1)
            (Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1))
      exact addSz_mono (Nat.le_trans h1 (le_barSz W _).1)
    exact Nat.le_trans (ruleCost_le_barStep hms) (Nat.le_trans (Nat.le_add_left _ S₀) (Nat.le_add_left _ S))
  have hbar2 : barStep W (mulSz W (addSz W M2)) ≤ U := by
    have hms : mulSz W (addSz W M2) ≤ barSz W (mulSz W (mulSz W M')) := by
      dsimp only [M2, barSz]
      exact Nat.le_trans (mulSz_mono (addSz_mono (addSz_mono (le_mulSz W _).1)))
        (Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1)
    exact Nat.le_trans (barStep_mono hms) (Nat.le_trans (Nat.le_add_left _ S₀) (Nat.le_add_left _ S))
  have hbar3 : barStep W (mulSz W (addSz W M3)) ≤ U := by
    have hms : mulSz W (addSz W M3) ≤ barSz W (mulSz W (mulSz W M')) := by
      dsimp only [M3, M2, barSz]
      exact Nat.le_trans (mulSz_mono (addSz3_le_mulSz W (mulSz W M')))
        (Nat.le_trans (mulSz_mono (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1))
          (Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1))
    exact Nat.le_trans (barStep_mono hms) (Nat.le_trans (Nat.le_add_left _ S₀) (Nat.le_add_left _ S))
  have hM4_bar : mulSz W (addSz W (addSz W (addSz W M4))) ≤ barSz W (barSz W (mulSz W (mulSz W M'))) := by
    have hM4_in : M4 ≤ barSz W (mulSz W (mulSz W M')) :=
      Nat.le_trans (addSz3_le_mulSz W (mulSz W M')) (le_barSz W (mulSz W (mulSz W M'))).1
    dsimp only [barSz]
    exact Nat.le_trans (mulSz_mono (addSz3_le_mulSz W M4))
      (Nat.le_trans (mulSz_mono (mulSz_mono (Nat.le_trans hM4_in
        (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1)))) (le_mulSz W _).1)
  have hring4 : ringStep W (mulSz W (addSz W (addSz W (addSz W M4)))) ≤ U :=
    Nat.le_trans (ringStep_le_barStep hM4_bar) (Nat.le_trans (Nat.le_add_left _ S₀) (Nat.le_add_left _ S))
  have hrcM4 : ruleCost M4 ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans
      (Nat.le_trans (le_addSz W M4).1 (Nat.le_trans (le_addSz W _).1 (Nat.le_trans (le_addSz W _).1
        (Nat.le_trans (le_mulSz W _).1 hM4_bar)))) (le_addSz W _).1))
      (Nat.le_trans (Nat.le_add_left _ S₀) (Nat.le_add_left _ S))
  have hrcAM4 : ruleCost (addSz W (mulSz W M4)) ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans
      (addSz_mono (mulSz_mono (Nat.le_trans (le_addSz W M4).1 (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1))))
      (addSz_mono hM4_bar)))
      (Nat.le_trans (Nat.le_add_left _ S₀) (Nat.le_add_left _ S))
  have hvsM4 : vecStep W (mulSz W M4) ≤ U :=
    Nat.le_trans (vecStep_le_barStep (Nat.le_trans
      (mulSz_mono (Nat.le_trans (le_addSz W M4).1 (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1)))
      (Nat.le_trans hM4_bar (le_addSz W _).1)))
      (Nat.le_trans (Nat.le_add_left _ S₀) (Nat.le_add_left _ S))
  have hRA_RB := fmodeq_reset_ra_rb hΓ2 hA2 hB2 hRA_2 hRB_2 hM2_1 hM2_M3 hM3_1 hM3_M4 hM4_1
    rfl rfl hMM' hM'_M2 hPK hKK' hK'W hU0_U hSU hrc2 hbar2 hbar3 hring4 hrcM4 hrcAM4 hvsM4
    hmA hmB hspA.2.2.1 hspB.2.2.1 hEq
  have hS_lt : (W + 16) ^ 36 * U0 ≤ (W + 16) ^ 36 * U := Nat.mul_le_mul_left _ hU0_U
  let Mtop := barSz W (mulSz W (mulSz W M'))
  have hU_top : barStep W Mtop ≤ U := Nat.le_trans (Nat.le_add_left _ S₀) (Nat.le_add_left _ S)
  have hM1_top : M1 ≤ Mtop :=
    Nat.le_trans hMM' (Nat.le_trans (le_mulSz W M').1 (Nat.le_trans (le_mulSz W _).1 (le_barSz W _).1))
  have hM2_top : mulSz W M1 ≤ Mtop :=
    Nat.le_trans (mulSz_mono hMM') (Nat.le_trans (le_mulSz W _).1 (le_barSz W _).1)
  have hM3_top : addSz W (mulSz W M1) ≤ Mtop :=
    Nat.le_trans (addSz_le_mulSz W (mulSz W M1))
      (Nat.le_trans (mulSz_mono (mulSz_mono hMM')) (le_barSz W _).1)
  have hM3a_top : addSz W (addSz W (mulSz W M1)) ≤ Mtop := by
    have h1 : addSz W (addSz W (mulSz W M1)) ≤ addSz W (addSz W (mulSz W (mulSz W M'))) :=
      addSz_mono (addSz_mono (Nat.le_trans (mulSz_mono hMM') (le_mulSz W _).1))
    dsimp only [Mtop, barSz]
    exact Nat.le_trans h1 (Nat.le_trans (le_mulSz W _).1 (Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1))
  have hM3aa_top : addSz W (addSz W (addSz W (mulSz W M1))) ≤ Mtop :=
    Nat.le_trans (addSz3_le_mulSz W _) (Nat.le_trans (mulSz_mono (mulSz_mono hMM'))
      (le_barSz W (mulSz W (mulSz W M'))).1)
  have hcomb := fmodeq_reset_combine hΓ hA hB hM rfl hM_M1 hM1_top hM2_top hM3_top hM3a_top hM3aa_top
    hU_top (fveceq_mono hspA.2.2.2 hS_lt) (fveceq_mono hspB.2.2.2 hS_lt) hRA_RB
  exact ⟨QB, QA, maxSz_divConst hB hM K P, maxSz_divConst hA hM K P,
    zeroAbove_mono hspB.1 (Nat.le_refl _) (Nat.le_trans hS_lt (Nat.mul_le_mul_right U (bar_pow_le (by omega)))),
    zeroAbove_mono hspA.1 (Nat.le_refl _) (Nat.le_trans hS_lt (Nat.mul_le_mul_right U (bar_pow_le (by omega)))),
    hcomb⟩

/-- Helper: `constVec W 0 = zeroVec W`. -/
theorem constVec_zero_eq_zeroVec (W : Nat) : constVec W 0 = zeroVec W := by
  funext j; dsimp only [constVec, zeroVec]; simp [Nat.zero_testBit]

/-- Opaque-unit helper for `frege_div_of_fmodeq_zero`: proves `remConst Q = 0` under opaque `U`. -/
private theorem frege_remConst_eq_zero_of_fmodeq_zero {W M M' M2 M3 K K' S U0 U q : Nat}
    {Γ : BForm} {Q : BVec W}
    (hΓ2 : Γ.bSize ≤ M2) (hQ2 : Q.maxSz M2) (hRQ2 : (remConst W K q Q).maxSz M2)
    (hM2_1 : 1 ≤ M2) (hM2_M3 : M2 ≤ M3) (hM3_1 : 1 ≤ M3) (hM3_eq : M3 = addSz W M2)
    (hMM' : mulSz W M ≤ M') (hM'_M2 : M' ≤ M2) (hqK : q < 2 ^ K)
    (hKK' : K + 1 ≤ K') (hK'W : 2 * K' + 8 ≤ W) (hU0_U : U0 ≤ U) (hSU : S ≤ U)
    (hrc2 : ruleCost (addSz W (mulSz W M2)) ≤ U)
    (hbar2 : barStep W (mulSz W (addSz W M2)) ≤ U)
    (h0lt : FDerives Γ (ltVec (zeroVec W) (constVec W q)) ((W + 16) ^ 36 * U))
    (hring3 : ringStep W (mulSz W (addSz W (addSz W (addSz W M3)))) ≤ U)
    (hrcM3 : ruleCost M3 ≤ U) (hrcAM3 : ruleCost (addSz W (mulSz W M3)) ≤ U)
    (hvsM3 : vecStep W (mulSz W M3) ≤ U)
    (hmQ : FModEq Γ q (K + 1) (mulSz W M) Q (remConst W K q Q) ((W + 16) ^ 38 * U0))
    (hRlt : FDerives Γ (ltVec (remConst W K q Q) (constVec W q)) ((W + 16) ^ 36 * U0))
    (hEq : FModEq Γ q K' M' Q (zeroVec W) S) :
    FVecEq Γ (remConst W K q Q) (zeroVec W) ((W + 16) ^ 67 * U) := by
  let RQ := remConst W K q Q
  have hZ2 : (zeroVec W).maxSz M2 := maxSz_mono (maxSz_zeroVec W) hM2_1
  have hmRQ : FModEq Γ q K' M2 RQ Q ((W + 16) ^ 39 * U) := by
    have hs := fmodeq_symm hΓ2 hQ2 hRQ2 hM2_1 (Nat.le_refl M2)
      (fmodeq_mono hmQ hKK' (Nat.le_trans hMM' hM'_M2) (Nat.mul_le_mul_left _ hU0_U))
    refine fmodeq_mono hs (Nat.le_refl _) (Nat.le_refl _) ?_
    have h38 : (W + 16) ^ 38 * U + U ≤ (W + 16) ^ 39 * U := by
      rw [← Nat.add_one_mul]
      exact Nat.mul_le_mul_right U (by
        have h16 : 16 * (W + 16) ^ 38 ≤ (W + 16) ^ 39 := bar_16_mul_pow W 38
        have h1 : 1 ≤ (W + 16) ^ 38 := Nat.pow_pos (by omega)
        omega)
    exact Nat.le_trans (Nat.add_le_add_left hrc2 _) h38
  have htr_raw := fmodeq_trans hΓ2 hRQ2 hQ2 hZ2 hM2_1 hmRQ
    (fmodeq_mono hEq (Nat.le_refl K') hM'_M2
      (Nat.le_trans hSU (Nat.le_mul_of_pos_left U (Nat.pow_pos (show 0 < W + 16 by omega)))))
  have htr : FModEq Γ q (K' + 1) M3 RQ (zeroVec W) ((W + 16) ^ 48 * U) := by
    rw [hM3_eq]
    refine fmodeq_mono htr_raw (Nat.le_refl _) (Nat.le_refl _) ?_
    have h1 : (W + 16) ^ 39 * U + barStep W (mulSz W (addSz W M2)) ≤ 2 * (W + 16) ^ 39 * U := by
      have hU1 : 1 * U ≤ (W + 16) ^ 39 * U := Nat.mul_le_mul_right U (Nat.pow_pos (by omega))
      rw [Nat.one_mul] at hU1; rw [Nat.mul_assoc 2, Nat.two_mul]
      exact Nat.add_le_add_left (Nat.le_trans hbar2 hU1) _
    have h2 : (W + 16) ^ 8 * (2 * (W + 16) ^ 39 * U) ≤ (W + 16) ^ 48 * U := by
      rw [← Nat.mul_assoc, Nat.mul_left_comm ((W + 16) ^ 8) 2, ← Nat.pow_add]
      exact Nat.mul_le_mul_right U
        (Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ 16)) (bar_16_mul_pow W 47))
    exact Nat.le_trans (Nat.mul_le_mul_left _ h1) h2
  have hqK1 : q < 2 ^ (K' + 1) :=
    Nat.lt_of_lt_of_le hqK (Nat.pow_le_pow_right (by omega) (by omega))
  have hraw := fmodeq_unique_lt (Nat.le_trans hΓ2 hM2_M3) (maxSz_mono hRQ2 hM2_M3)
    (maxSz_mono hZ2 hM2_M3) hM3_1 hqK1 (by omega : 2 * (K' + 1) + 4 ≤ W)
    (hRlt.mono (Nat.mul_le_mul_left _ hU0_U)) h0lt htr
  refine fveceq_mono hraw ?_
  let p := W + 16
  have h36_48 : p ^ 36 ≤ p ^ 48 := bar_pow_le (by omega)
  have h1_48 : 1 ≤ p ^ 48 := Nat.pow_pos (by omega)
  have hinner :
      (p ^ 48 * U + ruleCost M3) + p ^ 36 * U +
        (p ^ 48 * U + 2 * vecStep W (mulSz W M3) + 2 * ruleCost (addSz W (mulSz W M3))) +
        ringStep W (mulSz W (addSz W (addSz W (addSz W M3)))) ≤ 16 * p ^ 48 * U := by
    have hU_48 : U ≤ p ^ 48 * U := Nat.le_mul_of_pos_left U h1_48
    have h36U : p ^ 36 * U ≤ p ^ 48 * U := Nat.mul_le_mul_right U h36_48
    have h16e : 16 * p ^ 48 * U = p ^ 48 * U + p ^ 48 * U + p ^ 48 * U +
        p ^ 48 * U + p ^ 48 * U + p ^ 48 * U + p ^ 48 * U + 9 * (p ^ 48 * U) := by
      have : 16 = 1 + 1 + 1 + 1 + 1 + 1 + 1 + 9 := rfl
      rw [this]; repeat rw [Nat.add_mul]
      rw [Nat.one_mul, Nat.mul_assoc 9]
    omega
  have h100 : 100 * p ^ 9 * (16 * p ^ 48 * U) ≤ p ^ 61 * U := by
    have hle : 100 * p ^ 9 * (16 * p ^ 48) ≤ p ^ 61 := by
      have hre : 100 * p ^ 9 * (16 * p ^ 48) = 1600 * p ^ 57 := by
        rw [Nat.mul_assoc 100, Nat.mul_left_comm (p ^ 9) 16, ← Nat.pow_add, ← Nat.mul_assoc]
      rw [hre]
      have h1600 : 1600 ≤ 16 ^ 3 := by omega
      have h3 : 16 ^ 3 * p ^ 57 ≤ p ^ 60 := by
        have ha := bar_16_mul_pow W 57
        have hb := bar_16_mul_pow W 58
        have hc := bar_16_mul_pow W 59
        have heq : 16 ^ 3 * p ^ 57 = 16 * (16 * (16 * p ^ 57)) := by
          rw [show (16 : Nat) ^ 3 = 16 * (16 * 16) from rfl, Nat.mul_assoc, Nat.mul_assoc]
        rw [heq]
        exact Nat.le_trans (Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left 16 ha))
          (Nat.le_trans (Nat.mul_le_mul_left 16 hb) hc)
      exact Nat.le_trans (Nat.mul_le_mul_right _ h1600) (Nat.le_trans h3 (bar_pow_le (by omega)))
    rw [← Nat.mul_assoc (100 * p ^ 9)]
    exact Nat.mul_le_mul_right U hle
  have htot : p ^ 6 * (p ^ 61 * U) = p ^ 67 * U := by rw [← Nat.mul_assoc, ← Nat.pow_add]
  exact Nat.le_trans (Nat.mul_le_mul_left (p ^ 6)
    (Nat.le_trans (Nat.mul_le_mul_left (100 * p ^ 9) hinner) h100)) (Nat.le_of_eq htot)

/-- Exact divisibility from congruence to zero: if `Q ≡ 0 (mod q)` and `ZeroAbove Γ Q K S₀`,
then `divConst W K q Q` is zero above `K + 1` and satisfies `divConst W K q Q * q = Q`. -/
theorem frege_div_of_fmodeq_zero {W M M' K K' S₀ S q : Nat} {Γ : BForm} {Q : BVec W}
    (hΓ : Γ.bSize ≤ M) (hQ : Q.maxSz M) (hM : 1 ≤ M) (hMM' : mulSz W M ≤ M')
    (hq : 1 ≤ q) (hqK : q < 2 ^ K) (hKK' : K + 1 ≤ K')
    (hKW : 4 * K + 8 ≤ W) (hK'W : 2 * K' + 8 ≤ W)
    (hzQ : ZeroAbove Γ Q K S₀) (hEq : FModEq Γ q K' M' Q (zeroVec W) S) :
    ZeroAbove Γ (divConst W K q Q) (K + 1) ((W + 16) ^ 36 * divConstUnit W M S₀) ∧
    FVecEq Γ (mulVecW (divConst W K q Q) (constVec W q)) Q
      ((W + 16) ^ 70 * (S + divConstUnit W M' S₀)) := by
  let M1 := mulSz W M
  let U0 := divConstUnit W M S₀
  let U := S + divConstUnit W M' S₀
  have hM_M1 : M ≤ M1 := (le_mulSz W M).1
  have hM_M' : M ≤ M' := Nat.le_trans hM_M1 hMM'
  have hM'1 : 1 ≤ M' := Nat.le_trans hM hM_M'
  have hU0_U : U0 ≤ U :=
    Nat.le_trans (Nat.add_le_add_left (barStep_mono (barSz_mono (mulSz_mono (mulSz_mono hM_M')))) S₀)
      (Nat.le_add_left _ S)
  have hSU : S ≤ U := Nat.le_add_right S _
  have hspQ := frege_divConst_spec hΓ hQ hM hq hqK hKW hzQ
  have hmQ := fmodeq_of_remConst hΓ hQ hM hq hqK hKW hzQ
  let M2 := addSz W (mulSz W M')
  let M3 := addSz W M2
  have hM'_M2 : M' ≤ M2 := Nat.le_trans (le_mulSz W M').1 (le_addSz W _).1
  have hM2_1 : 1 ≤ M2 := Nat.le_trans hM'1 hM'_M2
  have hM2_M3 : M2 ≤ M3 := (le_addSz W M2).1
  have hM3_1 : 1 ≤ M3 := (le_addSz W M2).2
  have hRQ_sz : (remConst W K q Q).maxSz (addSz W (mulSz W M1)) := maxSz_remConst hQ hM K q
  have hRQ2 : (remConst W K q Q).maxSz M2 := maxSz_mono hRQ_sz (addSz_mono (mulSz_mono hMM'))
  have hQ2 : Q.maxSz M2 := maxSz_mono hQ (Nat.le_trans hM_M' hM'_M2)
  have hΓ2 : Γ.bSize ≤ M2 := Nat.le_trans hΓ (Nat.le_trans hM_M' hM'_M2)
  have hrc2 : ruleCost (addSz W (mulSz W M2)) ≤ U := by
    have hms : addSz W (mulSz W M2) ≤ addSz W (barSz W (barSz W (mulSz W (mulSz W M')))) := by
      have h1 : mulSz W M2 ≤ barSz W (mulSz W (mulSz W M')) := by
        dsimp only [M2, barSz]
        exact Nat.le_trans (mulSz_mono (addSz_mono (le_mulSz W _).1))
          (Nat.le_trans (mulSz_mono (le_addSz W _).1)
            (Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1))
      exact addSz_mono (Nat.le_trans h1 (le_barSz W _).1)
    exact Nat.le_trans (ruleCost_le_barStep hms) (Nat.le_trans (Nat.le_add_left _ S₀) (Nat.le_add_left _ S))
  have hbar2 : barStep W (mulSz W (addSz W M2)) ≤ U := by
    have hms : mulSz W (addSz W M2) ≤ barSz W (mulSz W (mulSz W M')) := by
      dsimp only [M2, barSz]
      exact Nat.le_trans (mulSz_mono (addSz_mono (addSz_mono (le_mulSz W _).1)))
        (Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1)
    exact Nat.le_trans (barStep_mono hms) (Nat.le_trans (Nat.le_add_left _ S₀) (Nat.le_add_left _ S))
  have hM3_bar : mulSz W (addSz W (addSz W (addSz W M3))) ≤ barSz W (barSz W (mulSz W (mulSz W M'))) := by
    have hM3_in : M3 ≤ barSz W (mulSz W (mulSz W M')) :=
      Nat.le_trans (Nat.le_trans (le_addSz W M3).1 (addSz3_le_mulSz W (mulSz W M')))
        (le_barSz W (mulSz W (mulSz W M'))).1
    dsimp only [barSz]
    exact Nat.le_trans (mulSz_mono (addSz3_le_mulSz W M3))
      (Nat.le_trans (mulSz_mono (mulSz_mono (Nat.le_trans hM3_in
        (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1)))) (le_mulSz W _).1)
  have hring3 : ringStep W (mulSz W (addSz W (addSz W (addSz W M3)))) ≤ U :=
    Nat.le_trans (ringStep_le_barStep hM3_bar) (Nat.le_trans (Nat.le_add_left _ S₀) (Nat.le_add_left _ S))
  have hrcM3 : ruleCost M3 ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans
      (Nat.le_trans (le_addSz W M3).1 (Nat.le_trans (le_addSz W _).1 (Nat.le_trans (le_addSz W _).1
        (Nat.le_trans (le_mulSz W _).1 hM3_bar)))) (le_addSz W _).1))
      (Nat.le_trans (Nat.le_add_left _ S₀) (Nat.le_add_left _ S))
  have hrcAM3 : ruleCost (addSz W (mulSz W M3)) ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans
      (addSz_mono (mulSz_mono (Nat.le_trans (le_addSz W M3).1 (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1))))
      (addSz_mono hM3_bar)))
      (Nat.le_trans (Nat.le_add_left _ S₀) (Nat.le_add_left _ S))
  have hvsM3 : vecStep W (mulSz W M3) ≤ U :=
    Nat.le_trans (vecStep_le_barStep (Nat.le_trans
      (mulSz_mono (Nat.le_trans (le_addSz W M3).1 (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1)))
      (Nat.le_trans hM3_bar (le_addSz W _).1)))
      (Nat.le_trans (Nat.le_add_left _ S₀) (Nat.le_add_left _ S))
  have h0lt : FDerives Γ (ltVec (zeroVec W) (constVec W q)) ((W + 16) ^ 36 * U) := by
    have hqW : q < 2 ^ W := Nat.lt_of_lt_of_le hqK (Nat.pow_le_pow_right (by omega) (by omega))
    have hraw := frege_ltVec_constVec_true hΓ hM (a := 0) (b := q) (by omega) hqW
    rw [constVec_zero_eq_zeroVec] at hraw
    have hob : orderBound W M ≤ barSz W (barSz W (mulSz W (mulSz W M'))) :=
      Nat.le_trans (Nat.le_trans
        (Nat.le_trans (by omega : orderBound W M ≤ M + orderBound W M + 1) (bar_m_add_orderBound_le_addSz W M))
        (Nat.le_trans (addSz_mono hM_M') (Nat.le_trans (addSz_le_mulSz W M')
          (Nat.le_trans (le_mulSz W _).1 (le_barSz W _).1)))) (le_barSz W _).1
    exact hraw.mono (Nat.le_trans (constCost_le_barStep hob)
      (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ S₀) (Nat.le_add_left _ S))
        (Nat.le_mul_of_pos_left U (Nat.pow_pos (show 0 < W + 16 by omega)))))
  have hRQ0 := frege_remConst_eq_zero_of_fmodeq_zero hΓ2 hQ2 hRQ2 hM2_1 hM2_M3 hM3_1 rfl
    hMM' hM'_M2 hqK hKK' hK'W hU0_U hSU hrc2 hbar2 h0lt hring3 hrcM3 hrcAM3 hvsM3
    hmQ hspQ.2.2.1 hEq
  let Mtop := barSz W (mulSz W (mulSz W M'))
  have hU_top : barStep W Mtop ≤ U := Nat.le_trans (Nat.le_add_left _ S₀) (Nat.le_add_left _ S)
  have hM1_top : M1 ≤ Mtop :=
    Nat.le_trans hMM' (Nat.le_trans (le_mulSz W M').1 (Nat.le_trans (le_mulSz W _).1 (le_barSz W _).1))
  have hM2_top : mulSz W M1 ≤ Mtop :=
    Nat.le_trans (mulSz_mono hMM') (Nat.le_trans (le_mulSz W _).1 (le_barSz W _).1)
  have hM3_top : addSz W (mulSz W M1) ≤ Mtop :=
    Nat.le_trans (addSz_le_mulSz W (mulSz W M1))
      (Nat.le_trans (mulSz_mono (mulSz_mono hMM')) (le_barSz W _).1)
  have hM3a_top : addSz W (addSz W (mulSz W M1)) ≤ Mtop := by
    have h1 : addSz W (addSz W (mulSz W M1)) ≤ addSz W (addSz W (mulSz W (mulSz W M'))) :=
      addSz_mono (addSz_mono (Nat.le_trans (mulSz_mono hMM') (le_mulSz W _).1))
    dsimp only [Mtop, barSz]
    exact Nat.le_trans h1 (Nat.le_trans (le_mulSz W _).1 (Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1))
  have hMt1 : 1 ≤ Mtop := (le_barSz W _).2
  have hΓt : Γ.bSize ≤ Mtop := Nat.le_trans hΓ (Nat.le_trans hM_M1 hM1_top)
  have hQt : Q.maxSz Mtop := maxSz_mono hQ (Nat.le_trans hM_M1 hM1_top)
  have hDq : (mulVecW (divConst W K q Q) (constVec W q)).maxSz (mulSz W M1) :=
    maxSz_mulVecW_simple (maxSz_divConst hQ hM K q) (maxSz_mono (maxSz_constVec W q) (le_mulSz W M).2.2)
  have hDqt : (mulVecW (divConst W K q Q) (constVec W q)).maxSz Mtop := maxSz_mono hDq hM2_top
  have hRQt : (remConst W K q Q).maxSz Mtop := maxSz_mono hRQ_sz hM3_top
  have h0t : (zeroVec W).maxSz Mtop := maxSz_mono (maxSz_zeroVec W) hMt1
  have hDq0 : (addVecW (mulVecW (divConst W K q Q) (constVec W q)) (zeroVec W)).maxSz Mtop :=
    maxSz_mono (maxSz_addVecW_simple (maxSz_mono hDq (le_addSz W _).1)
      (maxSz_mono (maxSz_zeroVec W) (le_addSz W _).2)) hM3a_top
  have hDqR : (addVecW (mulVecW (divConst W K q Q) (constVec W q)) (remConst W K q Q)).maxSz Mtop :=
    maxSz_mono (maxSz_addVecW_simple (maxSz_mono hDq (le_addSz W _).1) hRQ_sz) hM3a_top
  have s1 := fveceq_symm_top hΓt hDq0 hDqt hU_top (fveceq_add_zeroR_top hΓt hDqt hMt1 hU_top)
  have s2 := fveceq_add_cong_top hΓt hDqt hDqt h0t hRQt hU_top
    (fveceq_refl_top _ hΓt hDqt hU_top) (fveceq_symm_top hΓt hRQt h0t hU_top hRQ0)
  have s3 := fveceq_mono hspQ.2.2.2 (Nat.mul_le_mul_left _ hU0_U)
  have s12 := fveceq_trans_top hΓt hDqt hDq0 hDqR hU_top s1 s2
  have s123 := fveceq_trans_top hΓt hDqt hDqR hQt hU_top s12 s3
  refine ⟨hspQ.1, fveceq_mono s123 (Nat.mul_le_mul_right U ?_)⟩
  let p := W + 16
  have hp68 : p * p ^ 67 = p ^ 68 := by
    rw [show (68 : Nat) = 67 + 1 from rfl, Nat.pow_succ p 67, Nat.mul_comm]
  have h16_68 : 16 * p ^ 68 ≤ p ^ 70 := Nat.le_trans (bar_16_mul_pow W 68) (bar_pow_le (by omega))
  have h36_68 : p ^ 36 ≤ p ^ 68 := bar_pow_le (by omega)
  have h1_68 : p ≤ p ^ 68 := by simpa [Nat.pow_one] using bar_pow_le (W := W) (show 1 ≤ 68 by omega)
  have h16 : 16 ≤ p := by dsimp only [p]; omega
  have hm : p * (1 + (p ^ 67 + 1)) = p ^ 68 + 2 * p := by
    rw [show (1 : Nat) + (p ^ 67 + 1) = p ^ 67 + 2 by omega, Nat.mul_add, hp68, Nat.mul_comm p 2]
  dsimp only [p] at hm h16_68 h36_68 h1_68 h16 ⊢
  omega


end PNP.BonetPitassiRazModExpCRT
