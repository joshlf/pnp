/-
Copyright 2026 Josh Liebow-Feeser.
Licensed under the Apache License, Version 2.0 or the MIT License, at your option.
-/

import PNP.BonetPitassiRazModExpCore

/-!
# Polynomial-Size Frege Vector Ring Laws & Binary Multiplication Algebra

This module builds on `PNP.BonetPitassiRazModExpCore` to provide the choice-free
(`[propext, Quot.sound]`) polynomial-size `DAGFregeProof` vector addition, iterated CSA summation,
left-shift, and binary multiplication algebra supporting the Bonet–Pitassi–Raz (2000)
Diffie–Hellman non-interpolation barrier:

1. **Uniform `addVecW` & `csa42W` Combinators:**
   Establishes `addSz`, `sumSz`, `mulSz`, `vecStep`, left identity (`frege_addVecW_zeroL`),
   left cancellation (`frege_addVecW_cancelL`), and the 4-to-2 carry-save reduction
   (`frege_csa42W_eq`).
2. **Iterated Summation (`sumVecsW`) Algebra:**
   Proves `frege_sumVecsW_cons`, `frege_sumVecsW_nil`, `frege_sumVecsW_move`,
   `frege_sumVecsW_rev`, `frege_sumVecsW_append`, `frege_sumVecsW_zero`, `frege_sumVecsW_cong`,
   and the linear-size zip-addition law (`frege_sumVecsW_zipAdd`).
3. **Closed Evaluation, Semantic Soundness, & Multiplication Core:**
   Proves closed-formula and closed-vector Frege evaluation (`frege_eval_closed`,
   `frege_vec_closed`), semantic value equations (`val_sumVecsW`, `val_shiftLVec`, `val_mulRowW`,
   `val_mulVecW`), left-shift homomorphism (`frege_shiftLVec_add`), left distributivity and
   congruence for `mulVecW` (`frege_mulVecW_distribL`, `frege_mulVecW_cong`,
   `frege_mulVecW_zeroR`, `frege_mulVecW_zeroL`), and single-bit vector decomposition
   (`frege_vec_decomp`).
-/

namespace PNP.BonetPitassiRazCRTModExp

open PNP.FregeTreeAndDepth
open PNP.BonetPitassiRazModExpCore

/-! ### Section 1: Complete `ℤ / 2^W ℤ` Ring Laws, Order, & Modular Arithmetic -/

/-- Simple uniform upper bound for the bit-formula size of `addVecW A B`. -/
def addSz (W M : Nat) : Nat := 16 * (W + 2) * (M + 2)

/-- Simple uniform upper bound for the bit-formula size of `sumVecsW L`. -/
def sumSz (W L M : Nat) : Nat := 26 * 256 ^ 2 * (W + 1) * (L + 1) ^ 16 * (M + 2)

/-- Simple uniform upper bound for the bit-formula size of `mulVecW A B`. -/
def mulSz (W M : Nat) : Nat := 4 * (26 * 256 ^ 2) * (W + 1) ^ 17 * (M + 2)

/-- Uniform additive Frege step cost dominating all basic `W`-bit vector laws at bound `M`. -/
def vecStep (W M : Nat) : Nat := 200 * (W + 4) * ruleCost7 (12 * csaCarryBound W M)

/-- Monotonicity of `addSz` in `M`. -/
theorem addSz_mono {W M₁ M₂ : Nat} (h : M₁ ≤ M₂) : addSz W M₁ ≤ addSz W M₂ :=
  Nat.mul_le_mul_left _ (by omega)

/-- `M ≤ addSz W M` and `1 ≤ addSz W M`. -/
theorem le_addSz (W M : Nat) : M ≤ addSz W M ∧ 1 ≤ addSz W M := by
  dsimp only [addSz]
  have h1 : 32 * (M + 2) ≤ 16 * (W + 2) * (M + 2) :=
    Nat.mul_le_mul_right (M + 2) (by omega)
  exact ⟨by omega, by omega⟩

/-- Monotonicity of `sumSz` in list length and bit-size bound. -/
theorem sumSz_mono {W L₁ L₂ M₁ M₂ : Nat} (hL : L₁ ≤ L₂) (hM : M₁ ≤ M₂) :
    sumSz W L₁ M₁ ≤ sumSz W L₂ M₂ :=
  Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 16))
    (by omega)

/-- Monotonicity of `mulSz` in `M`. -/
theorem mulSz_mono {W M₁ M₂ : Nat} (hM : M₁ ≤ M₂) : mulSz W M₁ ≤ mulSz W M₂ :=
  Nat.mul_le_mul_left _ (by omega)

/-- Monotonicity of `csaCarryBound W M` in `M`. -/
theorem csaCarryBound_mono {W M₁ M₂ : Nat} (h : M₁ ≤ M₂) :
    csaCarryBound W M₁ ≤ csaCarryBound W M₂ := by
  dsimp only [csaCarryBound]
  have h1 : W * (32 * M₁ + 40) ≤ W * (32 * M₂ + 40) :=
    Nat.mul_le_mul_left W (Nat.add_le_add_right (Nat.mul_le_mul_left 32 h) 40)
  have h2 : (W + 1) * (W * (32 * M₁ + 40) + 80 * M₁ + 160) ≤
      (W + 1) * (W * (32 * M₂ + 40) + 80 * M₂ + 160) :=
    Nat.mul_le_mul_left (W + 1)
      (Nat.add_le_add_right (Nat.add_le_add h1 (Nat.mul_le_mul_left 80 h)) 160)
  exact Nat.add_le_add_right h2 20

/-- Elementary lower bounds on `csaCarryBound W M`. -/
theorem csaCarryBound_lb (W M : Nat) :
    M ≤ csaCarryBound W M ∧
    carryBound W M ≤ csaCarryBound W M ∧
    addSz W M ≤ 12 * csaCarryBound W M := by
  dsimp only [csaCarryBound, carryBound, addSz]
  have h1 : W * (32 * M + 40) + 80 * M + 160 ≤
      (W + 1) * (W * (32 * M + 40) + 80 * M + 160) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have h2 : W * (4 * M + 5) ≤ W * (32 * M + 40) := Nat.mul_le_mul_left W (by omega)
  have h3 : 16 * (W + 2) * (M + 2) ≤ 12 * ((W + 1) * (W * (32 * M + 40) + 80 * M + 160) + 20) := by
    have ha : 16 * (W + 2) * (M + 2) = 16 * W * (M + 2) + 32 * (M + 2) := by
      rw [Nat.mul_add 16 W 2, Nat.add_mul]
    have hb : 16 * W * (M + 2) = W * (16 * M + 32) := by
      rw [Nat.mul_comm 16 W, Nat.mul_assoc W 16 (M + 2)]; congr 1
    have hc : W * (16 * M + 32) ≤ W * (32 * M + 40) := Nat.mul_le_mul_left W (by omega)
    omega
  exact ⟨by omega, by omega, h3⟩

/-- Monotonicity of `vecStep W M` in `M`. -/
theorem vecStep_mono {W M₁ M₂ : Nat} (h : M₁ ≤ M₂) : vecStep W M₁ ≤ vecStep W M₂ := by
  dsimp only [vecStep]
  exact Nat.mul_le_mul_left _ (ruleCost7_mono (Nat.mul_le_mul_left 12 (csaCarryBound_mono h)))

/-- `ruleCost M ≤ vecStep W M` and `ruleCost7 M ≤ vecStep W M`. -/
theorem ruleCost_le_vecStep (W M : Nat) :
    ruleCost M ≤ vecStep W M ∧ ruleCost7 M ≤ vecStep W M := by
  have hcb := (csaCarryBound_lb W M).1
  have hr7 : ruleCost7 M ≤ ruleCost7 (12 * csaCarryBound W M) :=
    ruleCost7_mono (by omega)
  have hr1 : ruleCost M ≤ ruleCost7 M := by dsimp only [ruleCost, ruleCost7]; omega
  have hmul : ruleCost7 (12 * csaCarryBound W M) ≤ vecStep W M := by
    dsimp only [vecStep]
    exact Nat.le_mul_of_pos_left _ (by omega)
  exact ⟨Nat.le_trans hr1 (Nat.le_trans hr7 hmul), Nat.le_trans hr7 hmul⟩

/-- Simplified bit-formula size bound for `addVecW A B` using `addSz`. -/
theorem maxSz_addVecW_simple {W M : Nat} {A B : BVec W}
    (hA : A.maxSz M) (hB : B.maxSz M) : (addVecW A B).maxSz (addSz W M) := by
  refine maxSz_mono (maxSz_addVecW hA hB) ?_
  dsimp only [addSz]
  have h1 : W * (8 * M + 10) ≤ W * (16 * (M + 2)) := Nat.mul_le_mul_left W (by omega)
  have h2 : 16 * (W + 2) * (M + 2) = W * (16 * (M + 2)) + 32 * (M + 2) := by
    rw [Nat.mul_add 16 W 2, Nat.add_mul, Nat.mul_comm 16 W, Nat.mul_assoc W 16 (M + 2)]
  omega

/-- Simplified bit-formula size bound for `subVecW A B` using `addSz`. -/
theorem maxSz_subVecW_simple {W M : Nat} {A B : BVec W}
    (hA : A.maxSz M) (hB : B.maxSz M) : (subVecW A B).maxSz (addSz W M) := by
  refine maxSz_mono (maxSz_subVecW hA hB) ?_
  dsimp only [addSz]
  have h1 : W * (8 * M + 14) ≤ W * (16 * (M + 2)) := Nat.mul_le_mul_left W (by omega)
  have h2 : 16 * (W + 2) * (M + 2) = W * (16 * (M + 2)) + 32 * (M + 2) := by
    rw [Nat.mul_add 16 W 2, Nat.add_mul, Nat.mul_comm 16 W, Nat.mul_assoc W 16 (M + 2)]
  omega

/-- Helper: `addSz W M ≤ 12 * csaCarryBound W M`. -/
theorem addSz_le_12_csaCarryBound (W M : Nat) :
    addSz W M ≤ 12 * csaCarryBound W M :=
  (csaCarryBound_lb W M).2.2

/-- Left identity of `addVecW` in Frege: `Γ ⊢ addVecW (zeroVec W) A = A`. -/
theorem frege_addVecW_zeroL {W M : Nat} {Γ : BForm} {A : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hM : 1 ≤ M) :
    FVecEq Γ (addVecW (zeroVec W) A) A (vecStep W M) := by
  have hZ : (zeroVec W).maxSz M := maxSz_mono (maxSz_zeroVec W) hM
  have hcomm := frege_addVecW_comm hΓ hZ hA
  have hzr := frege_addVecW_zeroR hΓ hA hM
  have hM2 : M ≤ addSz W M := (le_addSz W M).1
  have hZA := maxSz_addVecW_simple hZ hA
  have hAZ := maxSz_addVecW_simple hA hZ
  have ht := fveceq_trans (M := addSz W M) (Nat.le_trans hΓ hM2) hZA hAZ (maxSz_mono hA hM2) hcomm hzr
  refine fveceq_mono ht ?_
  have hcb := (csaCarryBound_lb W M).2.1
  have hrc1 : ruleCost7 (carryBound W M) ≤ ruleCost7 (12 * csaCarryBound W M) :=
    ruleCost7_mono (by omega)
  have hrc3 : ruleCost (addSz W M) ≤ ruleCost7 (12 * csaCarryBound W M) :=
    Nat.le_trans (by dsimp only [ruleCost, ruleCost7]; omega)
      (ruleCost7_mono (addSz_le_12_csaCarryBound W M))
  have harith : ∀ (a b R : Nat), a ≤ R → b ≤ R →
      (W + 2) * a + (W + 2) * a + b ≤ 200 * (W + 4) * R := by
    intro a b R ha hb
    have h1 : (W + 2) * a ≤ (W + 2) * R := Nat.mul_le_mul_left _ ha
    have h2 : (W + 2) * R + (W + 2) * R + R = (2 * W + 5) * R := by
      have ha : (W + 2) * R + (W + 2) * R = (2 * W + 4) * R := by
        rw [← Nat.add_mul]; congr 1; omega
      have hb : (2 * W + 4) * R + R = (2 * W + 5) * R := by
        conv => lhs; rhs; rw [← Nat.one_mul R]
        rw [← Nat.add_mul]
      rw [ha, hb]
    have h3 : (2 * W + 5) * R ≤ 200 * (W + 4) * R := Nat.mul_le_mul_right R (by omega)
    omega
  exact harith _ _ _ hrc1 hrc3

/-- Left cancellation of `addVecW` in Frege: `Γ ⊢ C + A = C + B → Γ ⊢ A = B`. -/
theorem frege_addVecW_cancelL {W M S : Nat} {Γ : BForm} {A B C : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M)
    (heq : FVecEq Γ (addVecW C A) (addVecW C B) S) :
    FVecEq Γ A B ((W + 2) * S + (W + 4) * vecStep W M) := by
  have hM2 : M ≤ addSz W M := (le_addSz W M).1
  have hCA := maxSz_addVecW_simple hC hA
  have hAC := maxSz_addVecW_simple hA hC
  have hCB := maxSz_addVecW_simple hC hB
  have hBC := maxSz_addVecW_simple hB hC
  have hc1 := frege_addVecW_comm hΓ hA hC
  have hc2 := frege_addVecW_comm hΓ hC hB
  have h1 := fveceq_trans (M := addSz W M) (Nat.le_trans hΓ hM2) hAC hCA hCB hc1 heq
  have h2 := fveceq_trans (M := addSz W M) (Nat.le_trans hΓ hM2) hAC hCB hBC h1 hc2
  have hcan := frege_addVecW_cancelR hΓ hA hB hC h2
  refine fveceq_mono hcan ?_
  have hcb := (csaCarryBound_lb W M).2.1
  have hrc1 : ruleCost7 (carryBound W M) ≤ ruleCost7 (12 * csaCarryBound W M) :=
    ruleCost7_mono (by omega)
  have hrc3 : ruleCost (addSz W M) ≤ ruleCost7 (12 * csaCarryBound W M) :=
    Nat.le_trans (by dsimp only [ruleCost, ruleCost7]; omega)
      (ruleCost7_mono (addSz_le_12_csaCarryBound W M))
  have harith : ∀ (a b R : Nat), a ≤ R → b ≤ R →
      (W + 2) * (((W + 2) * a + S + b) + (W + 2) * a + b + a) ≤
      (W + 2) * S + (W + 4) * (200 * (W + 4) * R) := by
    intro a b R ha hb
    have hinner : ((W + 2) * a + S + b) + (W + 2) * a + b + a ≤ S + (2 * W + 7) * R := by
      have h1 : (W + 2) * a ≤ (W + 2) * R := Nat.mul_le_mul_left _ ha
      have h2 : (W + 2) * R + (W + 2) * R + 3 * R = (2 * W + 7) * R := by
        rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
      omega
    have hm1 := Nat.mul_le_mul_left (W + 2) hinner
    have hm1' : (W + 2) * (((W + 2) * a + S + b) + (W + 2) * a + b + a) ≤
        (W + 2) * S + (W + 2) * ((2 * W + 7) * R) := by
      rw [← Nat.mul_add]; exact hm1
    refine Nat.le_trans hm1' (Nat.add_le_add_left ?_ _)
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    refine Nat.mul_le_mul_right R ?_
    have hle1 : (W + 2) * (2 * W + 7) ≤ (W + 4) * (200 * (W + 4)) :=
      Nat.mul_le_mul (by omega) (by omega)
    exact hle1
  exact harith _ _ _ hrc1 hrc3

/-- Simplified `frege_addVecW_assoc` bounded by `vecStep W M`. -/
theorem frege_addVecW_assoc_step {W M : Nat} {Γ : BForm} {A B C : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M) :
    FVecEq Γ (addVecW (addVecW A B) C) (addVecW A (addVecW B C)) (vecStep W M) := by
  refine fveceq_mono (frege_addVecW_assoc hΓ hA hB hC) ?_
  dsimp only [vecStep]
  exact Nat.mul_le_mul (by omega) (ruleCost7_mono (by omega))

/-- Simplified `frege_addVecW_comm` bounded by `vecStep W M`. -/
theorem frege_addVecW_comm_step {W M : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) :
    FVecEq Γ (addVecW A B) (addVecW B A) (vecStep W M) := by
  refine fveceq_mono (frege_addVecW_comm hΓ hA hB) ?_
  dsimp only [vecStep]
  have hcb := (csaCarryBound_lb W M).2.1
  exact Nat.mul_le_mul (by omega) (ruleCost7_mono (by omega))

/-- Simplified `frege_addVecW_zeroR` bounded by `vecStep W M`. -/
theorem frege_addVecW_zeroR_step {W M : Nat} {Γ : BForm} {A : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hM : 1 ≤ M) :
    FVecEq Γ (addVecW A (zeroVec W)) A (vecStep W M) := by
  refine fveceq_mono (frege_addVecW_zeroR hΓ hA hM) ?_
  dsimp only [vecStep]
  have hcb := (csaCarryBound_lb W M).2.1
  exact Nat.mul_le_mul (by omega) (ruleCost7_mono (by omega))

/-- Simplified `frege_addVecW_cong` bounded by `vecStep W M`. -/
theorem frege_addVecW_cong_step {W M S₁ S₂ : Nat} {Γ : BForm} {A A' B B' : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hA' : A'.maxSz M)
    (hB : B.maxSz M) (hB' : B'.maxSz M)
    (hAA : FVecEq Γ A A' S₁) (hBB : FVecEq Γ B B' S₂) :
    FVecEq Γ (addVecW A B) (addVecW A' B') ((W + 12) * (S₁ + S₂) + vecStep W M) := by
  refine fveceq_mono (frege_addVecW_cong hΓ hA hA' hB hB' hAA hBB) ?_
  rw [Nat.mul_add (W + 12) (S₁ + S₂)]
  refine Nat.add_le_add_left ?_ _
  dsimp only [vecStep]
  have hcb := (csaCarryBound_lb W M).2.1
  have hr : ruleCost (carryBound W M) ≤ ruleCost7 (12 * csaCarryBound W M) :=
    Nat.le_trans (by dsimp only [ruleCost, ruleCost7]; omega)
      (ruleCost7_mono (by omega : carryBound W M ≤ 12 * csaCarryBound W M))
  exact Nat.mul_le_mul (by omega) hr

/-- Simplified `fveceq_trans` bounded with `+ vecStep W M`. -/
theorem fveceq_trans_step {W M S₁ S₂ : Nat} {Γ : BForm} {A B C : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M)
    (h1 : FVecEq Γ A B S₁) (h2 : FVecEq Γ B C S₂) :
    FVecEq Γ A C (S₁ + S₂ + vecStep W M) :=
  fveceq_mono (fveceq_trans hΓ hA hB hC h1 h2) (Nat.add_le_add_left (ruleCost_le_vecStep W M).1 _)

/-- Simplified `fveceq_symm` bounded with `+ vecStep W M`. -/
theorem fveceq_symm_step {W M S : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M)
    (h1 : FVecEq Γ A B S) :
    FVecEq Γ B A (S + vecStep W M) :=
  fveceq_mono (fveceq_symm hΓ hA hB h1) (Nat.add_le_add_left (ruleCost_le_vecStep W M).1 _)

/-- Simplified `frege_csa32W_eq` bounded by `vecStep W M`. -/
theorem frege_csa32W_eq_step {W M : Nat} {Γ : BForm} {A B C : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M) :
    FVecEq Γ (addVecW (csa32W A B C).1 (csa32W A B C).2) (addVecW (addVecW A B) C)
      (vecStep W M) := by
  refine fveceq_mono (frege_csa32W_eq hΓ hA hB hC) ?_
  dsimp only [vecStep]
  exact Nat.mul_le_mul (by omega) (ruleCost7_mono (by omega))

/-- Transitivity for vectors of size `≤ addSz W M` costing `+ vecStep W M`. -/
theorem fveceq_trans_add {W M S₁ S₂ : Nat} {Γ : BForm} {A B C : BVec W}
    (hΓ : Γ.bSize ≤ addSz W M) (hA : A.maxSz (addSz W M)) (hB : B.maxSz (addSz W M))
    (hC : C.maxSz (addSz W M)) (h1 : FVecEq Γ A B S₁) (h2 : FVecEq Γ B C S₂) :
    FVecEq Γ A C (S₁ + S₂ + vecStep W M) := by
  refine fveceq_mono (fveceq_trans hΓ hA hB hC h1 h2) (Nat.add_le_add_left ?_ _)
  have hr : ruleCost (addSz W M) ≤ ruleCost7 (12 * csaCarryBound W M) :=
    Nat.le_trans (by dsimp only [ruleCost, ruleCost7]; omega)
      (ruleCost7_mono (addSz_le_12_csaCarryBound W M))
  have hv : ruleCost7 (12 * csaCarryBound W M) ≤ vecStep W M := by
    dsimp only [vecStep]; exact Nat.le_mul_of_pos_left _ (by omega)
  exact Nat.le_trans hr hv

/-- Symmetry for vectors of size `≤ addSz W M` costing `+ vecStep W M`. -/
theorem fveceq_symm_add {W M S : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ addSz W M) (hA : A.maxSz (addSz W M)) (hB : B.maxSz (addSz W M))
    (h1 : FVecEq Γ A B S) :
    FVecEq Γ B A (S + vecStep W M) := by
  refine fveceq_mono (fveceq_symm hΓ hA hB h1) (Nat.add_le_add_left ?_ _)
  have hr : ruleCost (addSz W M) ≤ ruleCost7 (12 * csaCarryBound W M) :=
    Nat.le_trans (by dsimp only [ruleCost, ruleCost7]; omega)
      (ruleCost7_mono (addSz_le_12_csaCarryBound W M))
  have hv : ruleCost7 (12 * csaCarryBound W M) ≤ vecStep W M := by
    dsimp only [vecStep]; exact Nat.le_mul_of_pos_left _ (by omega)
  exact Nat.le_trans hr hv

/-- `4-to-2` CSA equivalence in Frege (`frege_csa42W_eq`):
`Γ ⊢ addVecW (csa42W A B C D).1 (csa42W A B C D).2 = addVecW (addVecW A B) (addVecW C D)`. -/
theorem frege_csa42W_eq {W M : Nat} {Γ : BForm} {A B C D : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M)
    (hC : C.maxSz M) (hD : D.maxSz M) :
    FVecEq Γ (addVecW (csa42W A B C D).1 (csa42W A B C D).2)
      (addVecW (addVecW A B) (addVecW C D))
      ((2 * W + 32) * vecStep W (addSz W (addSz W (10 * M + 15)))) := by
  let M1 := 10 * M + 15
  let M2 := addSz W M1
  let M3 := addSz W M2
  have hM_M1 : M ≤ M1 := by dsimp only [M1]; omega
  have hM1_M2 : M1 ≤ M2 := (le_addSz W M1).1
  have hM2_M3 : M2 ≤ M3 := (le_addSz W M2).1
  have hM_M2 : M ≤ M2 := Nat.le_trans hM_M1 hM1_M2
  have hM_M3 : M ≤ M3 := Nat.le_trans hM_M2 hM2_M3
  have hM3_M4 : M3 ≤ addSz W M3 := (le_addSz W M3).1
  obtain ⟨hp1, hp2⟩ := maxSz_csa32W hA hB hC
  have hD1 : D.maxSz M1 := maxSz_mono hD hM_M1
  have h1 := frege_csa32W_eq_step (M := M1) (Nat.le_trans hΓ hM_M1) hp1 hp2 hD1
  have h2 := frege_csa32W_eq_step hΓ hA hB hC
  have hA1 : A.maxSz M1 := maxSz_mono hA hM_M1
  have hB1 : B.maxSz M1 := maxSz_mono hB hM_M1
  have hC1 : C.maxSz M1 := maxSz_mono hC hM_M1
  have hAB : (addVecW A B).maxSz M2 := maxSz_addVecW_simple hA1 hB1
  have hCD : (addVecW C D).maxSz M2 := maxSz_addVecW_simple hC1 hD1
  have hp12 : (addVecW (csa32W A B C).1 (csa32W A B C).2).maxSz M2 := maxSz_addVecW_simple hp1 hp2
  have hABC : (addVecW (addVecW A B) C).maxSz M3 :=
    maxSz_addVecW_simple hAB (maxSz_mono hC1 hM1_M2)
  have hD3 : D.maxSz M3 := maxSz_mono hD hM_M3
  have hΓ3 : Γ.bSize ≤ M3 := Nat.le_trans hΓ hM_M3
  have hrefD := fveceq_refl Γ D hΓ3 hD3
  have hcong := frege_addVecW_cong_step (M := M3) hΓ3
    (maxSz_mono hp12 hM2_M3) hABC hD3 hD3 h2 hrefD
  have hassoc := frege_addVecW_assoc_step (M := M2) (Nat.le_trans hΓ hM_M2)
    hAB (maxSz_mono hC1 hM1_M2) (maxSz_mono hD1 hM1_M2)
  obtain ⟨hq1, hq2⟩ := maxSz_csa32W hp1 hp2 hD1
  have h10_M2 : 10 * M1 + 15 ≤ M2 := by
    dsimp only [M2, addSz]
    have : 32 * (M1 + 2) ≤ 16 * (W + 2) * (M1 + 2) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hL : (addVecW (csa42W A B C D).1 (csa42W A B C D).2).maxSz M3 :=
    maxSz_addVecW_simple (maxSz_mono hq1 h10_M2) (maxSz_mono hq2 h10_M2)
  have hMid1 : (addVecW (addVecW (csa32W A B C).1 (csa32W A B C).2) D).maxSz M3 :=
    maxSz_addVecW_simple hp12 (maxSz_mono hD1 hM1_M2)
  have hMid2 : (addVecW (addVecW (addVecW A B) C) D).maxSz (addSz W M3) :=
    maxSz_addVecW_simple hABC hD3
  have hR : (addVecW (addVecW A B) (addVecW C D)).maxSz M3 := maxSz_addVecW_simple hAB hCD
  have hΓ4 : Γ.bSize ≤ addSz W M3 := Nat.le_trans hΓ3 hM3_M4
  have ht1 := fveceq_trans_add (M := M3) hΓ4
    (maxSz_mono hL hM3_M4) (maxSz_mono hMid1 hM3_M4) hMid2 h1 hcong
  have ht2 := fveceq_trans_add (M := M3) hΓ4
    (maxSz_mono hL hM3_M4) hMid2 (maxSz_mono hR hM3_M4) ht1 hassoc
  refine fveceq_mono ht2 ?_
  have hv0 : vecStep W M ≤ vecStep W M3 := vecStep_mono hM_M3
  have hv1 : vecStep W M1 ≤ vecStep W M3 := vecStep_mono (Nat.le_trans hM1_M2 hM2_M3)
  have hv2 : vecStep W M2 ≤ vecStep W M3 := vecStep_mono hM2_M3
  have hrc : ruleCost M3 ≤ vecStep W M3 := (ruleCost_le_vecStep W M3).1
  have harith : ∀ (a b c r V : Nat), a ≤ V → b ≤ V → c ≤ V → r ≤ V →
      a + ((W + 12) * (b + r) + V) + V + c + V ≤ (2 * W + 32) * V := by
    intro a b c r V ha hb hc hr
    have hmul : (W + 12) * (b + r) ≤ (W + 12) * (2 * V) :=
      Nat.mul_le_mul_left _ (by omega)
    have hmul2 : (W + 12) * (2 * V) = (2 * W + 24) * V := by
      rw [← Nat.mul_assoc]; congr 1; omega
    have hsum : (2 * W + 24) * V + 5 * V = (2 * W + 29) * V := by
      rw [← Nat.add_mul]
    have hle : (2 * W + 29) * V ≤ (2 * W + 32) * V := Nat.mul_le_mul_right V (by omega)
    omega
  exact harith _ _ _ _ _ hv1 hv0 hv2 hrc

/-- Convenience abbreviation: binary sum of a `CSATree`'s carry-save pair. -/
def treeSum {W : Nat} (t : CSATree W) : BVec W :=
  addVecW t.pair.1 t.pair.2

/-- Convenience abbreviation: binary sum of a `CSAForest`'s carry-save pair. -/
def forestSum {W : Nat} (F : CSAForest W) : BVec W :=
  addVecW (forestPair F).1 (forestPair F).2

/-- Upper bound on the bit-formula size of `forestPair F` in terms of `base` and `F.length`. -/
def forestBound (base len M : Nat) : Nat :=
  256 ^ (base + 2 * len + 2) * (M + 2)

/-- Uniform Frege step cost for `sumVecsW` of length `≤ L` at bit-size bound `M`. -/
def sumStep (W L M : Nat) : Nat :=
  let K := 256 ^ 4 * (L + 2) ^ 16 * (M + 2)
  (L + 4) * (5 * (W + 30) ^ 2) * vecStep W (addSz W (addSz W (10 * K + 15)))

/-- Helper: `256 ^ (2 * k + 4) ≤ 256 ^ 4 * n ^ 16` whenever `2 ^ k ≤ n`. -/
private theorem pow256_bound4 (k n : Nat) (h : 2 ^ k ≤ n) :
    256 ^ (2 * k + 4) ≤ 256 ^ 4 * n ^ 16 := by
  have h256eq : (256 : Nat) = 2 ^ 8 := by decide
  have h16 : 256 ^ (2 * k) = (2 ^ k) ^ 16 := by
    rw [h256eq, ← Nat.pow_mul, ← Nat.pow_mul]; congr 1; omega
  have hsplit : 256 ^ (2 * k + 4) = 256 ^ 4 * (2 ^ k) ^ 16 := by
    rw [Nat.pow_add, Nat.mul_comm _ (256 ^ 4), h16]
  rw [hsplit]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 16)

/-- Helper: `(pushCSATree t F).length ≤ F.length + 1`. -/
theorem pushCSATree_length_le {W : Nat} :
    ∀ (t : CSATree W) (F : CSAForest W), (pushCSATree t F).length ≤ F.length + 1
  | _, [] => Nat.le_refl 1
  | _, none :: _ => by simp [pushCSATree]
  | t, some u :: rest => by
      have ih := pushCSATree_length_le (.node t u) rest
      simp only [pushCSATree, List.length_cons]; omega

/-- Frege proof that pushing a `CSATree` into a `CSAForest` adds its value (`frege_forestPair_push`),
with proof size strictly linear in `F.length`. -/
theorem frege_forestPair_push {W M : Nat} {Γ : BForm} (hM : 1 ≤ M) (hΓ : Γ.bSize ≤ M) :
    ∀ (base : Nat) (t : CSATree W) (F : CSAForest W),
      t.height = base → t.allMaxSz M → CSAForestOK M base F →
      FVecEq Γ (forestSum (pushCSATree t F)) (addVecW (treeSum t) (forestSum F))
        ((F.length + 1) * (5 * (W + 30) ^ 2) *
          vecStep W (addSz W (addSz W (10 * forestBound base F.length M + 15))))
  | base, t, [], ht, htM, _ => by
      let K := forestBound base 0 M
      have hK_geM : M ≤ K := by
        dsimp only [K, forestBound]
        have hp : 1 ≤ 256 ^ (base + 2 * 0 + 2) := Nat.pow_pos (by omega)
        have := Nat.le_mul_of_pos_left (M + 2) hp; omega
      have h256 : 256 ^ t.height * (M + 2) ≤ K := by
        dsimp only [K, forestBound]; rw [ht]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
      obtain ⟨ht1, ht2⟩ := maxSz_csaTree_pair_le hM t htM
      have hZK : (zeroVec W).maxSz K := maxSz_mono (maxSz_zeroVec W) (by omega)
      dsimp only [pushCSATree, forestSum, forestPair, treeSum]
      have h42 := frege_csa42W_eq (Nat.le_trans hΓ hK_geM)
        (maxSz_mono ht1 h256) (maxSz_mono ht2 h256) hZK hZK
      refine fveceq_mono h42 ?_
      have hle : 2 * W + 32 ≤ (0 + 1) * (5 * (W + 30) ^ 2) := by
        have hsq : (W + 30) ^ 2 = (W + 30) * (W + 30) := Nat.pow_two _
        have h1 : W + 30 ≤ (W + 30) * (W + 30) := Nat.le_mul_of_pos_right _ (by omega)
        rw [hsq]; omega
      exact Nat.mul_le_mul_right _ hle
  | base, t, none :: rest, ht, htM, hF => by
      let K := forestBound base (rest.length + 1) M
      have hK_geM : M ≤ K := by
        dsimp only [K, forestBound]
        have hp : 1 ≤ 256 ^ (base + 2 * (rest.length + 1) + 2) := Nat.pow_pos (by omega)
        have := Nat.le_mul_of_pos_left (M + 2) hp; omega
      have h256t : 256 ^ t.height * (M + 2) ≤ K := by
        dsimp only [K, forestBound]; rw [ht]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
      have h256r : 256 ^ (base + 1 + 2 * rest.length) * (M + 2) ≤ K := by
        dsimp only [K, forestBound]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
      obtain ⟨ht1, ht2⟩ := maxSz_csaTree_pair_le hM t htM
      obtain ⟨hr1, hr2⟩ := maxSz_forestPair hM (base + 1) rest hF
      dsimp only [pushCSATree, forestSum, forestPair, treeSum]
      have h42 := frege_csa42W_eq (Nat.le_trans hΓ hK_geM)
        (maxSz_mono ht1 h256t) (maxSz_mono ht2 h256t)
        (maxSz_mono hr1 h256r) (maxSz_mono hr2 h256r)
      refine fveceq_mono h42 ?_
      have hle : 2 * W + 32 ≤ (rest.length + 1 + 1) * (5 * (W + 30) ^ 2) := by
        have hsq : (W + 30) ^ 2 = (W + 30) * (W + 30) := Nat.pow_two _
        have h1 : W + 30 ≤ (W + 30) * (W + 30) := Nat.le_mul_of_pos_right _ (by omega)
        have h2 : 5 * (W + 30) ^ 2 ≤ (rest.length + 1 + 1) * (5 * (W + 30) ^ 2) :=
          Nat.le_mul_of_pos_left _ (by omega)
        rw [hsq] at h2 ⊢; omega
      exact Nat.mul_le_mul_right _ hle
  | base, t, some u :: rest, ht, htM, ⟨hu, huM, hrest⟩ => by
      let K := forestBound base (rest.length + 1) M
      let Krec := forestBound (base + 1) rest.length M
      let M1 := 10 * K + 15
      let M2 := addSz W M1
      let M3 := addSz W M2
      have hKrec_le : Krec ≤ K := by
        dsimp only [K, Krec, forestBound]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
      have hK_geM : M ≤ K := by
        dsimp only [K, forestBound]
        have hp : 1 ≤ 256 ^ (base + 2 * (rest.length + 1) + 2) := Nat.pow_pos (by omega)
        have := Nat.le_mul_of_pos_left (M + 2) hp; omega
      have hK_M1 : K ≤ M1 := by dsimp only [M1]; omega
      have hM1_M2 : M1 ≤ M2 := (le_addSz W M1).1
      have hM2_M3 : M2 ≤ M3 := (le_addSz W M2).1
      have hM3_M4 : M3 ≤ addSz W M3 := (le_addSz W M3).1
      have hK_M2 : K ≤ M2 := Nat.le_trans hK_M1 hM1_M2
      have hK_M3 : K ≤ M3 := Nat.le_trans hK_M2 hM2_M3
      have hΓK : Γ.bSize ≤ K := Nat.le_trans hΓ hK_geM
      have hΓ2 : Γ.bSize ≤ M2 := Nat.le_trans hΓK hK_M2
      have hΓ3 : Γ.bSize ≤ M3 := Nat.le_trans hΓK hK_M3
      have hΓ4 : Γ.bSize ≤ addSz W M3 := Nat.le_trans hΓ3 hM3_M4
      have hnode_h : (CSATree.node t u).height = base + 1 := by
        dsimp only [CSATree.height]; rw [ht, hu]; omega
      have ih := frege_forestPair_push hM hΓ (base + 1) (.node t u) rest hnode_h ⟨htM, huM⟩ hrest
      obtain ⟨ht1, ht2⟩ := maxSz_csaTree_pair_le hM t htM
      obtain ⟨hu1, hu2⟩ := maxSz_csaTree_pair_le hM u huM
      obtain ⟨hr1, hr2⟩ := maxSz_forestPair hM (base + 1) rest hrest
      have h256t : 256 ^ t.height * (M + 2) ≤ K := by
        dsimp only [K, forestBound]; rw [ht]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
      have h256u : 256 ^ u.height * (M + 2) ≤ K := by
        dsimp only [K, forestBound]; rw [hu]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
      have h256r : 256 ^ (base + 1 + 2 * rest.length) * (M + 2) ≤ K := by
        dsimp only [K, forestBound]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
      have ht1K : t.pair.1.maxSz K := maxSz_mono ht1 h256t
      have ht2K : t.pair.2.maxSz K := maxSz_mono ht2 h256t
      have hu1K : u.pair.1.maxSz K := maxSz_mono hu1 h256u
      have hu2K : u.pair.2.maxSz K := maxSz_mono hu2 h256u
      have hr1K : (forestPair rest).1.maxSz K := maxSz_mono hr1 h256r
      have hr2K : (forestPair rest).2.maxSz K := maxSz_mono hr2 h256r
      have hTt : (treeSum t).maxSz M2 :=
        maxSz_addVecW_simple (maxSz_mono ht1K hK_M1) (maxSz_mono ht2K hK_M1)
      have hTu : (treeSum u).maxSz M2 :=
        maxSz_addVecW_simple (maxSz_mono hu1K hK_M1) (maxSz_mono hu2K hK_M1)
      have hSr : (forestSum rest).maxSz M2 :=
        maxSz_addVecW_simple (maxSz_mono hr1K hK_M1) (maxSz_mono hr2K hK_M1)
      obtain ⟨hn1, hn2⟩ := maxSz_csaTree_pair_le hM (.node t u) ⟨htM, huM⟩
      have h256n : 256 ^ (CSATree.node t u).height * (M + 2) ≤ K := by
        dsimp only [K, forestBound]; rw [hnode_h]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
      have hTn : (treeSum (.node t u)).maxSz M2 :=
        maxSz_addVecW_simple (maxSz_mono hn1 (Nat.le_trans h256n hK_M1))
          (maxSz_mono hn2 (Nat.le_trans h256n hK_M1))
      have hpush_ok := csaForestOK_push (base + 1) (.node t u) rest hnode_h ⟨htM, huM⟩ hrest
      obtain ⟨hp1, hp2⟩ := maxSz_forestPair hM (base + 1) (pushCSATree (.node t u) rest) hpush_ok
      have hplen := pushCSATree_length_le (.node t u) rest
      have h256p : 256 ^ (base + 1 + 2 * (pushCSATree (.node t u) rest).length) * (M + 2) ≤ M1 := by
        have hstep : 256 ^ (base + 1 + 2 * (pushCSATree (.node t u) rest).length) * (M + 2) ≤
            256 ^ (base + 2 * (rest.length + 1) + 1) * (M + 2) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
        have hstep2 : 256 ^ (base + 2 * (rest.length + 1) + 1) * (M + 2) ≤ K := by
          dsimp only [K, forestBound]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
        exact Nat.le_trans hstep (Nat.le_trans hstep2 hK_M1)
      have hSp : (forestSum (pushCSATree (.node t u) rest)).maxSz M2 :=
        maxSz_addVecW_simple (maxSz_mono hp1 h256p) (maxSz_mono hp2 h256p)
      obtain ⟨hf1, hf2⟩ := maxSz_forestPair hM base (some u :: rest) ⟨hu, huM, hrest⟩
      have h256f : 256 ^ (base + 2 * (some u :: rest).length) * (M + 2) ≤ M1 := by
        have hstep : 256 ^ (base + 2 * (some u :: rest).length) * (M + 2) ≤ K := by
          dsimp only [K, forestBound, List.length_cons]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
        exact Nat.le_trans hstep hK_M1
      have hSf : (forestSum (some u :: rest)).maxSz M2 :=
        maxSz_addVecW_simple (maxSz_mono hf1 h256f) (maxSz_mono hf2 h256f)
      -- Step 1: treeSum (.node t u) = addVecW (treeSum t) (treeSum u)
      have hnode := frege_csa42W_eq hΓK ht1K ht2K hu1K hu2K
      have hTtTu : (addVecW (treeSum t) (treeSum u)).maxSz M3 := maxSz_addVecW_simple hTt hTu
      have hcong1 := frege_addVecW_cong_step (M := M3) hΓ3 (maxSz_mono hTn hM2_M3) hTtTu
        (maxSz_mono hSr hM2_M3) (maxSz_mono hSr hM2_M3) hnode (fveceq_refl Γ _ hΓ3 (maxSz_mono hSr hM2_M3))
      -- Step 2: assoc (treeSum t + treeSum u) + forestSum rest = treeSum t + (treeSum u + forestSum rest)
      have hassoc := frege_addVecW_assoc_step (M := M2) hΓ2 hTt hTu hSr
      -- Step 3: treeSum u + forestSum rest = forestSum (some u :: rest)
      have hu42 := frege_csa42W_eq hΓK hu1K hu2K hr1K hr2K
      have hTuSr : (addVecW (treeSum u) (forestSum rest)).maxSz M3 := maxSz_addVecW_simple hTu hSr
      have hu_sym := fveceq_symm_add (M := M3) hΓ4
        (maxSz_mono hSf (Nat.le_trans hM2_M3 hM3_M4)) (maxSz_mono hTuSr hM3_M4) hu42
      have hcong2 := frege_addVecW_cong_step (M := M3) hΓ3
        (maxSz_mono hTt hM2_M3) (maxSz_mono hTt hM2_M3) hTuSr (maxSz_mono hSf hM2_M3)
        (fveceq_refl Γ _ hΓ3 (maxSz_mono hTt hM2_M3)) hu_sym
      -- Chain all 4 equalities via fveceq_trans_add at M3:
      have hE0 : (forestSum (pushCSATree (.node t u) rest)).maxSz (addSz W M3) :=
        maxSz_mono hSp (Nat.le_trans hM2_M3 hM3_M4)
      have hE1 : (addVecW (treeSum (.node t u)) (forestSum rest)).maxSz (addSz W M3) :=
        maxSz_addVecW_simple (maxSz_mono hTn hM2_M3) (maxSz_mono hSr hM2_M3)
      have hE2 : (addVecW (addVecW (treeSum t) (treeSum u)) (forestSum rest)).maxSz (addSz W M3) :=
        maxSz_addVecW_simple hTtTu (maxSz_mono hSr hM2_M3)
      have hE3 : (addVecW (treeSum t) (addVecW (treeSum u) (forestSum rest))).maxSz (addSz W M3) :=
        maxSz_addVecW_simple (maxSz_mono hTt hM2_M3) hTuSr
      have hE4 : (addVecW (treeSum t) (forestSum (some u :: rest))).maxSz (addSz W M3) :=
        maxSz_addVecW_simple (maxSz_mono hTt hM2_M3) (maxSz_mono hSf hM2_M3)
      have c1 := fveceq_trans_add (M := M3) hΓ4 hE0 hE1 hE2 ih hcong1
      have c2 := fveceq_trans_add (M := M3) hΓ4 hE0 hE2 hE3 c1 hassoc
      have c3 := fveceq_trans_add (M := M3) hΓ4 hE0 hE3 hE4 c2 hcong2
      dsimp only [pushCSATree, forestSum, forestPair] at c3 ⊢
      refine fveceq_mono c3 ?_
      have hVrec : vecStep W (addSz W (addSz W (10 * Krec + 15))) ≤ vecStep W M3 :=
        vecStep_mono (addSz_mono (addSz_mono (by omega)))
      have hV2 : vecStep W M2 ≤ vecStep W M3 := vecStep_mono hM2_M3
      have hrc3 : ruleCost M3 ≤ vecStep W M3 := (ruleCost_le_vecStep W M3).1
      have harith : ∀ (vr v2 r V : Nat), vr ≤ V → v2 ≤ V → r ≤ V →
          (rest.length + 1) * (5 * (W + 30) ^ 2) * vr +
            ((W + 12) * ((2 * W + 32) * V + r) + V) + V + v2 + V +
            ((W + 12) * (r + ((2 * W + 32) * V + V)) + V) + V ≤
          (rest.length + 1 + 1) * (5 * (W + 30) ^ 2) * V := by
        intro vr v2 r V hvr hv2 hr
        have hih : (rest.length + 1) * (5 * (W + 30) ^ 2) * vr ≤
            (rest.length + 1) * (5 * (W + 30) ^ 2) * V := Nat.mul_le_mul_left _ hvr
        have hstep1 : (W + 12) * ((2 * W + 32) * V + r) ≤ (W + 12) * ((2 * W + 33) * V) := by
          refine Nat.mul_le_mul_left _ ?_
          have : (2 * W + 32) * V + V = (2 * W + 33) * V := by
            conv => lhs; rhs; rw [← Nat.one_mul V]
            rw [← Nat.add_mul]
          omega
        have hstep2 : (W + 12) * (r + ((2 * W + 32) * V + V)) ≤ (W + 12) * ((2 * W + 34) * V) := by
          refine Nat.mul_le_mul_left _ ?_
          have : (2 * W + 32) * V + 2 * V = (2 * W + 34) * V := by rw [← Nat.add_mul]
          omega
        have hm1 : (W + 12) * ((2 * W + 33) * V) = ((W + 12) * (2 * W + 33)) * V :=
          (Nat.mul_assoc _ _ _).symm
        have hm2 : (W + 12) * ((2 * W + 34) * V) = ((W + 12) * (2 * W + 34)) * V :=
          (Nat.mul_assoc _ _ _).symm
        have hcoeff : (W + 12) * (2 * W + 33) + (W + 12) * (2 * W + 34) + 6 ≤
            5 * (W + 30) ^ 2 := by
          have hsq : (W + 30) ^ 2 = (W + 30) * (W + 30) := Nat.pow_two _
          have ha : (W + 12) * (2 * W + 33) ≤ 2 * ((W + 30) * (W + 30)) := by
            have : 2 * ((W + 30) * (W + 30)) = (W + 30) * (2 * (W + 30)) := by
              rw [Nat.mul_left_comm]
            rw [this]; exact Nat.mul_le_mul (by omega) (by omega)
          have hb : (W + 12) * (2 * W + 34) ≤ 2 * ((W + 30) * (W + 30)) := by
            have : 2 * ((W + 30) * (W + 30)) = (W + 30) * (2 * (W + 30)) := by
              rw [Nat.mul_left_comm]
            rw [this]; exact Nat.mul_le_mul (by omega) (by omega)
          have hc : 6 ≤ (W + 30) * (W + 30) :=
            Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
          rw [hsq]; omega
        have hsumV : ((W + 12) * (2 * W + 33)) * V + ((W + 12) * (2 * W + 34)) * V + 6 * V ≤
            (5 * (W + 30) ^ 2) * V := by
          rw [← Nat.add_mul, ← Nat.add_mul]
          exact Nat.mul_le_mul_right V hcoeff
        have htot : (rest.length + 1 + 1) * (5 * (W + 30) ^ 2) * V =
            (rest.length + 1) * (5 * (W + 30) ^ 2) * V + (5 * (W + 30) ^ 2) * V := by
          rw [Nat.add_mul (rest.length + 1) 1, Nat.one_mul, Nat.add_mul]
        rw [htot]
        rw [hm1] at hstep1; rw [hm2] at hstep2
        omega
      exact harith _ _ _ _ hVrec hV2 hrc3

/-- `sumVecsW (A :: rest) = addVecW A (sumVecsW rest)` in polynomial Frege size. -/
theorem frege_sumVecsW_cons {W M : Nat} {Γ : BForm} (hM : 1 ≤ M) (hΓ : Γ.bSize ≤ M)
    (A : BVec W) (rest : List (BVec W)) (hA : A.maxSz M) (hrest : ∀ X ∈ rest, X.maxSz M) :
    FVecEq Γ (sumVecsW (A :: rest)) (addVecW A (sumVecsW rest)) (sumStep W rest.length M) := by
  have hpush := frege_forestPair_push hM hΓ 0 (.leaf A) (buildCSAForest rest) rfl hA
    (csaForestOK_build rest hrest)
  have hlen := buildCSAForest_length_le rest
  have hK : forestBound 0 (buildCSAForest rest).length M ≤
      256 ^ 4 * (rest.length + 2) ^ 16 * (M + 2) := by
    dsimp only [forestBound]
    have h2 : 0 + 2 * (buildCSAForest rest).length + 2 ≤ 2 * Nat.log2 (rest.length + 1) + 4 := by
      omega
    have hp1 := Nat.pow_le_pow_right (by omega : 1 ≤ 256) h2
    have hlog : 2 ^ Nat.log2 (rest.length + 1) ≤ rest.length + 2 :=
      Nat.le_trans (Nat.log2_self_le (Nat.succ_ne_zero _)) (by omega)
    exact Nat.mul_le_mul_right (M + 2) (Nat.le_trans hp1 (pow256_bound4 _ _ hlog))
  let K := 256 ^ 4 * (rest.length + 2) ^ 16 * (M + 2)
  let M1 := 10 * K + 15
  let M2 := addSz W M1
  let M3 := addSz W M2
  have hM_K : M ≤ K := by
    dsimp only [K]
    have hp : 1 ≤ 256 ^ 4 * (rest.length + 2) ^ 16 :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    have := Nat.le_mul_of_pos_left (M + 2) hp; omega
  have hK_M1 : K ≤ M1 := by dsimp only [M1]; omega
  have hM1_M2 : M1 ≤ M2 := (le_addSz W M1).1
  have hM2_M3 : M2 ≤ M3 := (le_addSz W M2).1
  have hM3_M4 : M3 ≤ addSz W M3 := (le_addSz W M3).1
  have hM_M3 : M ≤ M3 := Nat.le_trans hM_K (Nat.le_trans hK_M1 (Nat.le_trans hM1_M2 hM2_M3))
  have hΓ3 : Γ.bSize ≤ M3 := Nat.le_trans hΓ hM_M3
  have hΓ4 : Γ.bSize ≤ addSz W M3 := Nat.le_trans hΓ3 hM3_M4
  -- `treeSum (.leaf A) = addVecW A (zeroVec W) = A`
  have hzr := frege_addVecW_zeroR_step hΓ hA hM
  have hAZ : (addVecW A (zeroVec W)).maxSz M3 :=
    maxSz_mono (maxSz_addVecW_simple hA (maxSz_mono (maxSz_zeroVec W) hM))
      (addSz_mono (Nat.le_trans hM_K (Nat.le_trans hK_M1 hM1_M2)))
  have hSrest : (sumVecsW rest).maxSz M3 := by
    have hs := maxSz_sumVecsW hM rest hrest
    refine maxSz_mono hs ?_
    have h1 : 26 * 256 ^ 2 * (W + 1) * (rest.length + 1) ^ 16 * (M + 2) ≤
        addSz W (10 * K + 15) := by
      dsimp only [addSz, K]
      have hpow : (rest.length + 1) ^ 16 ≤ (rest.length + 2) ^ 16 :=
        Nat.pow_le_pow_left (by omega) 16
      have ha : 26 * 256 ^ 2 ≤ 16 * (10 * 256 ^ 4) := by decide
      have hb : 26 * 256 ^ 2 * (W + 1) * (rest.length + 1) ^ 16 * (M + 2) ≤
          16 * (W + 2) * (10 * (256 ^ 4 * (rest.length + 2) ^ 16 * (M + 2)) + 15 + 2) := by
        have hstep1 : 26 * 256 ^ 2 * (W + 1) ≤ 16 * (W + 2) * (10 * 256 ^ 4) := by
          have : 16 * (W + 2) * (10 * 256 ^ 4) = (16 * (10 * 256 ^ 4)) * (W + 2) := by
            rw [Nat.mul_right_comm]
          rw [this]; exact Nat.mul_le_mul ha (by omega)
        have hstep2 := Nat.mul_le_mul hstep1 hpow
        have hstep3 := Nat.mul_le_mul_right (M + 2) hstep2
        have heq : 16 * (W + 2) * (10 * 256 ^ 4) * (rest.length + 2) ^ 16 * (M + 2) =
            16 * (W + 2) * (10 * (256 ^ 4 * (rest.length + 2) ^ 16 * (M + 2))) := by
          rw [Nat.mul_assoc (16 * (W + 2)), Nat.mul_assoc (16 * (W + 2)),
              Nat.mul_assoc 10, Nat.mul_assoc 10]
        rw [heq] at hstep3
        exact Nat.le_trans hstep3 (Nat.mul_le_mul_left _ (by omega))
      exact hb
    exact Nat.le_trans h1 hM2_M3
  have hScons : (sumVecsW (A :: rest)).maxSz M3 := by
    have hs := maxSz_sumVecsW hM (A :: rest) (fun X hX => by
      rcases List.mem_cons.mp hX with rfl | hX'
      · exact hA
      · exact hrest X hX')
    refine maxSz_mono hs ?_
    simp only [List.length_cons]
    have h1 : 26 * 256 ^ 2 * (W + 1) * (rest.length + 1 + 1) ^ 16 * (M + 2) ≤
        addSz W (10 * K + 15) := by
      dsimp only [addSz, K]
      have ha : 26 * 256 ^ 2 ≤ 16 * (10 * 256 ^ 4) := by decide
      have hstep1 : 26 * 256 ^ 2 * (W + 1) ≤ 16 * (W + 2) * (10 * 256 ^ 4) := by
        have : 16 * (W + 2) * (10 * 256 ^ 4) = (16 * (10 * 256 ^ 4)) * (W + 2) := by
          rw [Nat.mul_right_comm]
        rw [this]; exact Nat.mul_le_mul ha (by omega)
      have hstep2 := Nat.mul_le_mul_right ((rest.length + 2) ^ 16) hstep1
      have hstep3 := Nat.mul_le_mul_right (M + 2) hstep2
      have heq : 16 * (W + 2) * (10 * 256 ^ 4) * (rest.length + 2) ^ 16 * (M + 2) =
          16 * (W + 2) * (10 * (256 ^ 4 * (rest.length + 2) ^ 16 * (M + 2))) := by
        rw [Nat.mul_assoc (16 * (W + 2)), Nat.mul_assoc (16 * (W + 2)),
            Nat.mul_assoc 10, Nat.mul_assoc 10]
      rw [heq] at hstep3
      exact Nat.le_trans hstep3 (Nat.mul_le_mul_left _ (by omega))
    exact Nat.le_trans h1 hM2_M3
  have hcong := frege_addVecW_cong_step (M := M3) hΓ3 hAZ (maxSz_mono hA hM_M3) hSrest hSrest
    hzr (fveceq_refl Γ _ hΓ3 hSrest)
  have htrans := fveceq_trans_add (M := M3) hΓ4
    (maxSz_mono hScons hM3_M4) (maxSz_addVecW_simple hAZ hSrest)
    (maxSz_addVecW_simple (maxSz_mono hA hM_M3) hSrest) hpush hcong
  dsimp only [sumVecsW, buildCSAForest, forestSum, treeSum, CSATree.pair] at htrans ⊢
  refine fveceq_mono htrans ?_
  have hVp : vecStep W (addSz W (addSz W (10 * forestBound 0 (buildCSAForest rest).length M + 15))) ≤
      vecStep W M3 := vecStep_mono (addSz_mono (addSz_mono (by omega)))
  have hVM : vecStep W M ≤ vecStep W M3 := vecStep_mono hM_M3
  have hrc3 : ruleCost M3 ≤ vecStep W M3 := (ruleCost_le_vecStep W M3).1
  have hfl : (buildCSAForest rest).length ≤ rest.length + 1 := by
    have hlog : Nat.log2 (rest.length + 1) ≤ rest.length := by
      cases hrl : rest.length with
      | zero => decide
      | succ k =>
          have h1 : 2 ^ Nat.log2 (k + 1 + 1) ≤ k + 1 + 1 :=
            Nat.log2_self_le (Nat.succ_ne_zero _)
          have h2 : ∀ n : Nat, n < 2 ^ n := by
            intro n; induction n with
            | zero => decide
            | succ n ih => rw [Nat.pow_succ]; omega
          have := h2 (Nat.log2 (k + 1 + 1))
          omega
    omega
  have harith : ∀ (vp vm r V : Nat), vp ≤ V → vm ≤ V → r ≤ V →
      ((buildCSAForest rest).length + 1) * (5 * (W + 30) ^ 2) * vp +
        ((W + 12) * (vm + r) + V) + V ≤
      (rest.length + 4) * (5 * (W + 30) ^ 2) * V := by
    intro vp vm r V hvp hvm hr
    have h1 : ((buildCSAForest rest).length + 1) * (5 * (W + 30) ^ 2) * vp ≤
        (rest.length + 2) * (5 * (W + 30) ^ 2) * V :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hvp
    have h2 : (W + 12) * (vm + r) ≤ (2 * W + 24) * V := by
      have : (W + 12) * (vm + r) ≤ (W + 12) * (2 * V) := Nat.mul_le_mul_left _ (by omega)
      have heq : (W + 12) * (2 * V) = (2 * W + 24) * V := by
        rw [← Nat.mul_assoc]; congr 1; omega
      omega
    have h3 : (2 * W + 24) * V + 2 * V ≤ 2 * (5 * (W + 30) ^ 2) * V := by
      rw [← Nat.add_mul]
      refine Nat.mul_le_mul_right V ?_
      have hsq : (W + 30) ^ 2 = (W + 30) * (W + 30) := Nat.pow_two _
      have hge : W + 30 ≤ (W + 30) * (W + 30) := Nat.le_mul_of_pos_right _ (by omega)
      rw [hsq]; omega
    have htot : (rest.length + 4) * (5 * (W + 30) ^ 2) * V =
        (rest.length + 2) * (5 * (W + 30) ^ 2) * V + 2 * (5 * (W + 30) ^ 2) * V := by
      rw [show rest.length + 4 = (rest.length + 2) + 2 by omega, Nat.add_mul, Nat.add_mul]
    rw [htot]; omega
  exact harith _ _ _ _ hVp hVM hrc3

/-- Uniform bit-size ceiling `sumBound W L M` dominating `sumVecsW xs` for `xs.length ≤ L`. -/
def sumBound (W L M : Nat) : Nat :=
  addSz W (addSz W (10 * (256 ^ 4 * (L + 2) ^ 16 * (M + 2)) + 15))

/-- `M ≤ sumBound W L M`. -/
theorem le_sumBound (W L M : Nat) : M ≤ sumBound W L M := by
  dsimp only [sumBound]
  have hp : 1 ≤ 256 ^ 4 * (L + 2) ^ 16 :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have h1 : M ≤ 10 * (256 ^ 4 * (L + 2) ^ 16 * (M + 2)) + 15 := by
    have := Nat.le_mul_of_pos_left (M + 2) hp; omega
  exact Nat.le_trans h1 (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1)

/-- Monotonicity of `sumBound` in `L` and `M`. -/
theorem sumBound_mono {W L₁ L₂ M₁ M₂ : Nat} (hL : L₁ ≤ L₂) (hM : M₁ ≤ M₂) :
    sumBound W L₁ M₁ ≤ sumBound W L₂ M₂ := by
  dsimp only [sumBound]
  have hpow : (L₁ + 2) ^ 16 ≤ (L₂ + 2) ^ 16 := Nat.pow_le_pow_left (by omega) 16
  have hmul : 256 ^ 4 * (L₁ + 2) ^ 16 * (M₁ + 2) ≤ 256 ^ 4 * (L₂ + 2) ^ 16 * (M₂ + 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow) (by omega)
  exact addSz_mono (addSz_mono (by omega))

/-- Monotonicity of `sumStep` in `L` and `M`. -/
theorem sumStep_mono {W L₁ L₂ M₁ M₂ : Nat} (hL : L₁ ≤ L₂) (hM : M₁ ≤ M₂) :
    sumStep W L₁ M₁ ≤ sumStep W L₂ M₂ := by
  dsimp only [sumStep]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega))
    (vecStep_mono (sumBound_mono hL hM))

/-- `vecStep W (sumBound W L M) ≤ sumStep W L M`. -/
theorem vecStep_sumBound_le_sumStep (W L M : Nat) :
    vecStep W (sumBound W L M) ≤ sumStep W L M := by
  dsimp only [sumStep, sumBound]
  have hpos : 1 ≤ (L + 4) * (5 * (W + 30) ^ 2) :=
    Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
  exact Nat.le_mul_of_pos_left _ hpos

/-- Any `sumVecsW xs` with `xs.length ≤ L + 1` and leaf bound `M` fits inside `sumBound W L M`. -/
theorem maxSz_sumVecsW_le_sumBound {W L M : Nat} (hM : 1 ≤ M) {xs : List (BVec W)}
    (hlen : xs.length ≤ L + 1) (hxs : ∀ X ∈ xs, X.maxSz M) :
    (sumVecsW xs).maxSz (sumBound W L M) := by
  refine maxSz_mono (maxSz_sumVecsW hM xs hxs) ?_
  dsimp only [sumBound]
  have hpow : (xs.length + 1) ^ 16 ≤ (L + 2) ^ 16 := Nat.pow_le_pow_left (by omega) 16
  have ha : 26 * 256 ^ 2 ≤ 16 * (10 * 256 ^ 4) := by decide
  have hstep1 : 26 * 256 ^ 2 * (W + 1) ≤ 16 * (W + 2) * (10 * 256 ^ 4) := by
    have : 16 * (W + 2) * (10 * 256 ^ 4) = (16 * (10 * 256 ^ 4)) * (W + 2) := by
      rw [Nat.mul_right_comm]
    rw [this]; exact Nat.mul_le_mul ha (by omega)
  have hstep2 := Nat.mul_le_mul_right (M + 2) (Nat.mul_le_mul hstep1 hpow)
  have heq : 16 * (W + 2) * (10 * 256 ^ 4) * (L + 2) ^ 16 * (M + 2) =
      16 * (W + 2) * (10 * (256 ^ 4 * (L + 2) ^ 16 * (M + 2))) := by
    rw [Nat.mul_assoc (16 * (W + 2)), Nat.mul_assoc (16 * (W + 2)),
        Nat.mul_assoc 10, Nat.mul_assoc 10]
  rw [heq] at hstep2
  have hinner : 16 * (W + 2) * (10 * (256 ^ 4 * (L + 2) ^ 16 * (M + 2))) ≤
      addSz W (10 * (256 ^ 4 * (L + 2) ^ 16 * (M + 2)) + 15) := by
    dsimp only [addSz]; exact Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_trans hstep2 (Nat.le_trans hinner (le_addSz W _).1)

/-- Single-element move cost for linear-size `sumVecsW` list inductions. -/
def sumMoveCost (W L M : Nat) : Nat :=
  (8 * W + 128) * (sumStep W L M + vecStep W (addSz W (sumBound W L M)))

/-- Helper: move one vector `A` from the head of `s` to the head of `r`:
`Γ ⊢ addVecW (sumVecsW r) (sumVecsW (A :: s)) = addVecW (sumVecsW (A :: r)) (sumVecsW s)`. -/
theorem frege_sumVecsW_move {W L M : Nat} {Γ : BForm} (hM : 1 ≤ M) (hΓ : Γ.bSize ≤ M)
    (A : BVec W) (r s : List (BVec W)) (hrl : r.length ≤ L) (hsl : s.length ≤ L)
    (hA : A.maxSz M) (hr : ∀ X ∈ r, X.maxSz M) (hs : ∀ X ∈ s, X.maxSz M) :
    FVecEq Γ (addVecW (sumVecsW r) (sumVecsW (A :: s)))
      (addVecW (sumVecsW (A :: r)) (sumVecsW s)) (sumMoveCost W L M) := by
  let B := sumBound W L M
  have hM_B : M ≤ B := le_sumBound W L M
  have hB_B1 : B ≤ addSz W B := (le_addSz W B).1
  have hΓB : Γ.bSize ≤ B := Nat.le_trans hΓ hM_B
  have hΓB1 : Γ.bSize ≤ addSz W B := Nat.le_trans hΓB hB_B1
  have hΓB2 : Γ.bSize ≤ addSz W (addSz W B) := Nat.le_trans hΓB1 (le_addSz W _).1
  have hAB : A.maxSz B := maxSz_mono hA hM_B
  have hSr : (sumVecsW r).maxSz B := maxSz_sumVecsW_le_sumBound hM (by omega) hr
  have hSs : (sumVecsW s).maxSz B := maxSz_sumVecsW_le_sumBound hM (by omega) hs
  have hSAs : (sumVecsW (A :: s)).maxSz B :=
    maxSz_sumVecsW_le_sumBound hM (by simp only [List.length_cons]; omega)
      (fun X hX => (List.mem_cons.mp hX).elim (fun h => h ▸ hA) (hs X))
  have hSAr : (sumVecsW (A :: r)).maxSz B :=
    maxSz_sumVecsW_le_sumBound hM (by simp only [List.length_cons]; omega)
      (fun X hX => (List.mem_cons.mp hX).elim (fun h => h ▸ hA) (hr X))
  have hc1 := fveceq_mono (frege_sumVecsW_cons hM hΓ A s hA hs) (sumStep_mono hsl (Nat.le_refl M))
  have hc2 := fveceq_mono (frege_sumVecsW_cons hM hΓ A r hA hr) (sumStep_mono hrl (Nat.le_refl M))
  have hA_Ss : (addVecW A (sumVecsW s)).maxSz (addSz W B) := maxSz_addVecW_simple hAB hSs
  have hA_Sr : (addVecW A (sumVecsW r)).maxSz (addSz W B) := maxSz_addVecW_simple hAB hSr
  have hSr_A : (addVecW (sumVecsW r) A).maxSz (addSz W B) := maxSz_addVecW_simple hSr hAB
  have s1 := frege_addVecW_cong_step (M := addSz W B) hΓB1
    (maxSz_mono hSr hB_B1) (maxSz_mono hSr hB_B1) (maxSz_mono hSAs hB_B1) hA_Ss
    (fveceq_refl Γ _ hΓB1 (maxSz_mono hSr hB_B1)) hc1
  have s2 := fveceq_symm_add (M := addSz W B) hΓB2
    (maxSz_addVecW_simple hSr_A (maxSz_mono hSs hB_B1))
    (maxSz_addVecW_simple (maxSz_mono hSr hB_B1) hA_Ss)
    (frege_addVecW_assoc_step (M := B) hΓB hSr hAB hSs)
  have hcomm := frege_addVecW_comm_step (M := B) hΓB hSr hAB
  have s3 := frege_addVecW_cong_step (M := addSz W B) hΓB1 hSr_A hA_Sr
    (maxSz_mono hSs hB_B1) (maxSz_mono hSs hB_B1) hcomm (fveceq_refl Γ _ hΓB1 (maxSz_mono hSs hB_B1))
  have hc2_sym := fveceq_symm_add (M := B) hΓB1 (maxSz_mono hSAr hB_B1) hA_Sr hc2
  have s4 := frege_addVecW_cong_step (M := addSz W B) hΓB1 hA_Sr (maxSz_mono hSAr hB_B1)
    (maxSz_mono hSs hB_B1) (maxSz_mono hSs hB_B1) hc2_sym (fveceq_refl Γ _ hΓB1 (maxSz_mono hSs hB_B1))
  have hM0 : (addVecW (sumVecsW r) (sumVecsW (A :: s))).maxSz (addSz W (addSz W B)) :=
    maxSz_addVecW_simple (maxSz_mono hSr hB_B1) (maxSz_mono hSAs hB_B1)
  have hM1 : (addVecW (sumVecsW r) (addVecW A (sumVecsW s))).maxSz (addSz W (addSz W B)) :=
    maxSz_addVecW_simple (maxSz_mono hSr hB_B1) hA_Ss
  have hM2 : (addVecW (addVecW (sumVecsW r) A) (sumVecsW s)).maxSz (addSz W (addSz W B)) :=
    maxSz_addVecW_simple hSr_A (maxSz_mono hSs hB_B1)
  have hM3 : (addVecW (addVecW A (sumVecsW r)) (sumVecsW s)).maxSz (addSz W (addSz W B)) :=
    maxSz_addVecW_simple hA_Sr (maxSz_mono hSs hB_B1)
  have hM4 : (addVecW (sumVecsW (A :: r)) (sumVecsW s)).maxSz (addSz W (addSz W B)) :=
    maxSz_addVecW_simple (maxSz_mono hSAr hB_B1) (maxSz_mono hSs hB_B1)
  have c1 := fveceq_trans_add (M := addSz W B) hΓB2 hM0 hM1 hM2 s1 s2
  have c2 := fveceq_trans_add (M := addSz W B) hΓB2 hM0 hM2 hM3 c1 s3
  have c3 := fveceq_trans_add (M := addSz W B) hΓB2 hM0 hM3 hM4 c2 s4
  refine fveceq_mono c3 ?_
  have hr1 : ruleCost (addSz W B) ≤ vecStep W (addSz W B) := (ruleCost_le_vecStep W _).1
  have hvB : vecStep W B ≤ vecStep W (addSz W B) := vecStep_mono hB_B1
  have harith : ∀ (s v0 v1 r : Nat), v0 ≤ v1 → r ≤ v1 →
      ((W + 12) * (r + s) + v1) + (v0 + v1) + v1 +
        ((W + 12) * (v0 + r) + v1) + v1 +
        ((W + 12) * ((s + v0) + r) + v1) + v1 ≤
      (8 * W + 128) * (s + v1) := by
    intro s v0 v1 r hv0 hr
    have h1 : (W + 12) * (r + s) ≤ (W + 12) * (s + v1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : (W + 12) * (v0 + r) ≤ (W + 12) * (2 * (s + v1)) := Nat.mul_le_mul_left _ (by omega)
    have h3 : (W + 12) * (s + v0 + r) ≤ (W + 12) * (2 * (s + v1)) :=
      Nat.mul_le_mul_left _ (by omega)
    have heq2 : (W + 12) * (2 * (s + v1)) = (2 * W + 24) * (s + v1) := by
      rw [← Nat.mul_assoc]; congr 1; omega
    have hsum : (W + 12) * (s + v1) + (2 * W + 24) * (s + v1) + (2 * W + 24) * (s + v1) +
        8 * (s + v1) = (5 * W + 68) * (s + v1) := by
      rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
    have hle : (5 * W + 68) * (s + v1) ≤ (8 * W + 128) * (s + v1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [heq2] at h2 h3; omega
  exact harith _ _ _ _ hvB hr1

/-- Helper: `sumVecsW [] = zeroVec W` in Frege. -/
theorem frege_sumVecsW_nil {W M : Nat} {Γ : BForm} (hM : 1 ≤ M) (hΓ : Γ.bSize ≤ M) :
    FVecEq Γ (sumVecsW []) (zeroVec W) (vecStep W M) :=
  frege_addVecW_zeroR_step hΓ (maxSz_mono (maxSz_zeroVec W) hM) hM

/-- Helper: length of `List.reverseAux`. -/
private theorem list_length_reverseAux {α : Type} :
    ∀ (a b : List α), (a.reverseAux b).length = a.length + b.length
  | [], _ => by simp [List.reverseAux]
  | _ :: xs, b => by
      dsimp only [List.reverseAux]; rw [list_length_reverseAux xs, List.length_cons, List.length_cons]
      omega

/-- Linear-size reverse-accumulator induction for `sumVecsW`:
`Γ ⊢ addVecW (sumVecsW r) (sumVecsW (s ++ L₂)) = addVecW (sumVecsW (s.reverseAux r)) (sumVecsW L₂)`. -/
theorem frege_sumVecsW_revAux {W L M : Nat} {Γ : BForm} (hM : 1 ≤ M) (hΓ : Γ.bSize ≤ M)
    (L₂ : List (BVec W)) (hL₂ : ∀ X ∈ L₂, X.maxSz M) :
    ∀ (s r : List (BVec W)),
      r.length + s.length + L₂.length ≤ L →
      (∀ X ∈ r, X.maxSz M) → (∀ X ∈ s, X.maxSz M) →
      FVecEq Γ (addVecW (sumVecsW r) (sumVecsW (s ++ L₂)))
        (addVecW (sumVecsW (s.reverseAux r)) (sumVecsW L₂))
        ((s.length + 1) * (sumMoveCost W L M + vecStep W (addSz W (sumBound W L M))))
  | [], r, hlen, hr, _ => by
      dsimp only [List.nil_append, List.reverseAux, List.length_nil]
      have hM_B : M ≤ sumBound W L M := le_sumBound W L M
      have hB_B1 : sumBound W L M ≤ addSz W (sumBound W L M) := (le_addSz W _).1
      have hΓB1 : Γ.bSize ≤ addSz W (sumBound W L M) := Nat.le_trans hΓ (Nat.le_trans hM_B hB_B1)
      have hSr : (sumVecsW r).maxSz (sumBound W L M) := maxSz_sumVecsW_le_sumBound hM (by omega) hr
      have hSL₂ : (sumVecsW L₂).maxSz (sumBound W L M) := maxSz_sumVecsW_le_sumBound hM (by omega) hL₂
      refine fveceq_mono (fveceq_refl Γ _ hΓB1 (maxSz_addVecW_simple hSr hSL₂)) ?_
      rw [Nat.zero_add, Nat.one_mul]
      exact Nat.le_trans (ruleCost_le_vecStep W (addSz W (sumBound W L M))).1 (Nat.le_add_left _ _)
  | A :: s', r, hlen, hr, hs => by
      simp only [List.cons_append, List.reverseAux, List.length_cons] at hlen ⊢
      have hA : A.maxSz M := hs A (List.mem_cons_self ..)
      have hs' : ∀ X ∈ s', X.maxSz M := fun X hX => hs X (List.mem_cons_of_mem A hX)
      have hAr : ∀ X ∈ A :: r, X.maxSz M := fun X hX =>
        (List.mem_cons.mp hX).elim (fun h => h ▸ hA) (hr X)
      have hsL₂ : ∀ X ∈ s' ++ L₂, X.maxSz M := fun X hX =>
        (List.mem_append.mp hX).elim (hs' X) (hL₂ X)
      have hmove := frege_sumVecsW_move (L := L) hM hΓ A r (s' ++ L₂) (by omega)
        (by rw [List.length_append]; omega) hA hr hsL₂
      have ih := frege_sumVecsW_revAux (L := L) hM hΓ L₂ hL₂ s' (A :: r)
        (by simp only [List.length_cons]; omega) hAr hs'
      have hM_B : M ≤ sumBound W L M := le_sumBound W L M
      have hB_B1 : sumBound W L M ≤ addSz W (sumBound W L M) := (le_addSz W _).1
      have hΓB2 : Γ.bSize ≤ addSz W (addSz W (sumBound W L M)) :=
        Nat.le_trans hΓ (Nat.le_trans hM_B (Nat.le_trans hB_B1 (le_addSz W _).1))
      have hSr : (sumVecsW r).maxSz (sumBound W L M) := maxSz_sumVecsW_le_sumBound hM (by omega) hr
      have hSAr : (sumVecsW (A :: r)).maxSz (sumBound W L M) :=
        maxSz_sumVecsW_le_sumBound hM (by simp only [List.length_cons]; omega) hAr
      have hSsL₂ : (sumVecsW (s' ++ L₂)).maxSz (sumBound W L M) :=
        maxSz_sumVecsW_le_sumBound hM (by rw [List.length_append]; omega) hsL₂
      have hSAsL₂ : (sumVecsW (A :: (s' ++ L₂))).maxSz (sumBound W L M) :=
        maxSz_sumVecsW_le_sumBound hM (by simp only [List.length_cons, List.length_append]; omega)
          (fun X hX => (List.mem_cons.mp hX).elim (fun h => h ▸ hA) (hsL₂ X))
      have hSrev : (sumVecsW (s'.reverseAux (A :: r))).maxSz (sumBound W L M) := by
        refine maxSz_sumVecsW_le_sumBound hM ?_ ?_
        · rw [list_length_reverseAux, List.length_cons]; omega
        · intro X hX
          exact (List.mem_reverseAux.mp hX).elim (hs' X) (hAr X)
      have hSL₂ : (sumVecsW L₂).maxSz (sumBound W L M) := maxSz_sumVecsW_le_sumBound hM (by omega) hL₂
      have ht := fveceq_trans_add (M := addSz W (sumBound W L M)) hΓB2
        (maxSz_mono (maxSz_addVecW_simple hSr hSAsL₂) (le_addSz W _).1)
        (maxSz_mono (maxSz_addVecW_simple hSAr hSsL₂) (le_addSz W _).1)
        (maxSz_mono (maxSz_addVecW_simple hSrev hSL₂) (le_addSz W _).1) hmove ih
      refine fveceq_mono ht ?_
      have harith : ∀ (n c v : Nat),
          c + (n + 1) * (c + v) + v ≤ (n + 1 + 1) * (c + v) := fun n c v => by
        rw [Nat.add_mul (n + 1) 1, Nat.one_mul]; omega
      exact harith s'.length (sumMoveCost W L M) (vecStep W (addSz W (sumBound W L M)))

/-- `sumVecsW L₁ = sumVecsW L₁.reverse` in linear-in-`L₁.length` Frege proof size. -/
theorem frege_sumVecsW_rev {W M : Nat} {Γ : BForm} (hM : 1 ≤ M) (hΓ : Γ.bSize ≤ M)
    (L₁ : List (BVec W)) (hL₁ : ∀ X ∈ L₁, X.maxSz M) :
    FVecEq Γ (sumVecsW L₁) (sumVecsW L₁.reverse)
      ((L₁.length + 2) * (sumMoveCost W L₁.length M +
        vecStep W (addSz W (sumBound W L₁.length M)))) := by
  let L := L₁.length
  let B := sumBound W L M
  have hM_B : M ≤ B := le_sumBound W L M
  have hB_B1 : B ≤ addSz W B := (le_addSz W B).1
  have hΓB : Γ.bSize ≤ B := Nat.le_trans hΓ hM_B
  have hΓB1 : Γ.bSize ≤ addSz W B := Nat.le_trans hΓB hB_B1
  have hΓB2 : Γ.bSize ≤ addSz W (addSz W B) := Nat.le_trans hΓB1 (le_addSz W _).1
  have hSL₁ : (sumVecsW L₁).maxSz B := maxSz_sumVecsW_le_sumBound hM (by omega) hL₁
  have hSrev : (sumVecsW L₁.reverse).maxSz B :=
    maxSz_sumVecsW_le_sumBound hM (by rw [List.length_reverse]; omega)
      (fun X hX => hL₁ X (List.mem_reverse.mp hX))
  have hSnil : (sumVecsW []).maxSz B :=
    maxSz_sumVecsW_le_sumBound hM (by simp) (fun _ h => by cases h)
  have hnil0 := frege_sumVecsW_nil (W := W) hM hΓ
  have hZ : (zeroVec W).maxSz B := maxSz_mono (maxSz_zeroVec W) (by omega)
  -- `sumVecsW L₁ = addVecW (zeroVec W) (sumVecsW L₁) = addVecW (sumVecsW []) (sumVecsW L₁)`
  have hzl := fveceq_symm_add (M := B) hΓB1 (maxSz_addVecW_simple hZ hSL₁) (maxSz_mono hSL₁ hB_B1)
    (frege_addVecW_zeroL hΓB hSL₁ (by omega))
  have hnil_sym := fveceq_symm_add (M := B) hΓB1 (maxSz_mono hSnil hB_B1) (maxSz_mono hZ hB_B1) hnil0
  have hc1 := frege_addVecW_cong_step (M := B) hΓB hZ hSnil hSL₁ hSL₁ hnil_sym (fveceq_refl Γ _ hΓB hSL₁)
  -- `addVecW (sumVecsW []) (sumVecsW (L₁ ++ [])) = addVecW (sumVecsW L₁.reverse) (sumVecsW [])`
  have haux := frege_sumVecsW_revAux (L := L) hM hΓ [] (fun _ h => by cases h) L₁ []
    (by simp [L]) (fun _ h => by cases h) hL₁
  rw [List.append_nil] at haux
  have hrev_eq : L₁.reverseAux [] = L₁.reverse := rfl
  rw [hrev_eq] at haux
  -- `addVecW (sumVecsW L₁.reverse) (sumVecsW []) = addVecW (sumVecsW L₁.reverse) (zeroVec W) = sumVecsW L₁.reverse`
  have hc2 := frege_addVecW_cong_step (M := B) hΓB hSrev hSrev hSnil hZ (fveceq_refl Γ _ hΓB hSrev) hnil0
  have hzr := frege_addVecW_zeroR_step hΓB hSrev (by omega)
  have t1 := fveceq_trans_add (M := addSz W B) hΓB2
    (maxSz_mono hSL₁ (Nat.le_trans hB_B1 (le_addSz W _).1))
    (maxSz_mono (maxSz_addVecW_simple hZ hSL₁) (le_addSz W _).1)
    (maxSz_mono (maxSz_addVecW_simple hSnil hSL₁) (le_addSz W _).1) hzl hc1
  have t2 := fveceq_trans_add (M := addSz W B) hΓB2
    (maxSz_mono hSL₁ (Nat.le_trans hB_B1 (le_addSz W _).1))
    (maxSz_mono (maxSz_addVecW_simple hSnil hSL₁) (le_addSz W _).1)
    (maxSz_mono (maxSz_addVecW_simple hSrev hSnil) (le_addSz W _).1) t1 haux
  have t3 := fveceq_trans_add (M := addSz W B) hΓB2
    (maxSz_mono hSL₁ (Nat.le_trans hB_B1 (le_addSz W _).1))
    (maxSz_mono (maxSz_addVecW_simple hSrev hSnil) (le_addSz W _).1)
    (maxSz_mono (maxSz_addVecW_simple hSrev hZ) (le_addSz W _).1) t2 hc2
  have t4 := fveceq_trans_add (M := addSz W B) hΓB2
    (maxSz_mono hSL₁ (Nat.le_trans hB_B1 (le_addSz W _).1))
    (maxSz_mono (maxSz_addVecW_simple hSrev hZ) (le_addSz W _).1)
    (maxSz_mono hSrev (Nat.le_trans hB_B1 (le_addSz W _).1)) t3 hzr
  refine fveceq_mono t4 ?_
  have hVM : vecStep W M ≤ vecStep W (addSz W B) := vecStep_mono (Nat.le_trans hM_B hB_B1)
  have hVB : vecStep W B ≤ vecStep W (addSz W B) := vecStep_mono hB_B1
  have hrB : ruleCost B ≤ vecStep W (addSz W B) :=
    Nat.le_trans (ruleCost_le_vecStep W B).1 hVB
  have hstep_le : vecStep W (addSz W B) ≤ sumMoveCost W L M := by
    dsimp only [sumMoveCost]
    have h1 : vecStep W (addSz W B) ≤ sumStep W L M + vecStep W (addSz W B) := Nat.le_add_left _ _
    exact Nat.le_trans h1 (Nat.le_mul_of_pos_left _ (by omega))
  have harith : ∀ (s v0 vm rb v1 : Nat), v0 ≤ v1 → vm ≤ v1 → rb ≤ v1 →
      (v0 + v0) + ((W + 12) * ((vm + v0) + rb) + v0) + v1 +
        (L + 1) * ((8 * W + 128) * (s + v1) + v1) + v1 +
        ((W + 12) * (rb + vm) + v0) + v1 + v0 + v1 ≤
      (L + 2) * ((8 * W + 128) * (s + v1) + v1) := by
    intro s v0 vm rb v1 hv0 hvm hrb
    have h1 : (W + 12) * (vm + v0 + rb) ≤ (3 * W + 36) * (s + v1) := by
      have ha : (W + 12) * (vm + v0 + rb) ≤ (W + 12) * (3 * (s + v1)) :=
        Nat.mul_le_mul_left _ (by omega)
      have hb : (W + 12) * (3 * (s + v1)) = (3 * W + 36) * (s + v1) := by
        rw [← Nat.mul_assoc]; congr 1; omega
      omega
    have h2 : (W + 12) * (rb + vm) ≤ (2 * W + 24) * (s + v1) := by
      have ha : (W + 12) * (rb + vm) ≤ (W + 12) * (2 * (s + v1)) :=
        Nat.mul_le_mul_left _ (by omega)
      have hb : (W + 12) * (2 * (s + v1)) = (2 * W + 24) * (s + v1) := by
        rw [← Nat.mul_assoc]; congr 1; omega
      omega
    have h3 : (3 * W + 36) * (s + v1) + (2 * W + 24) * (s + v1) + 9 * (s + v1) =
        (5 * W + 69) * (s + v1) := by
      rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
    have h4 : (5 * W + 69) * (s + v1) ≤ (8 * W + 128) * (s + v1) :=
      Nat.mul_le_mul_right _ (by omega)
    have htot : (L + 2) * ((8 * W + 128) * (s + v1) + v1) =
        (L + 1) * ((8 * W + 128) * (s + v1) + v1) + ((8 * W + 128) * (s + v1) + v1) := by
      rw [show L + 2 = (L + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
    rw [htot]; omega
  dsimp only [sumMoveCost]
  exact harith (sumStep W L M) (vecStep W B) (vecStep W M) (ruleCost B) (vecStep W (addSz W B))
    hVB hVM hrB

/-- Append law for `sumVecsW` in polynomial Frege size:
`Γ ⊢ sumVecsW (L₁ ++ L₂) = addVecW (sumVecsW L₁) (sumVecsW L₂)`. -/
theorem frege_sumVecsW_append {W M : Nat} {Γ : BForm} (hM : 1 ≤ M) (hΓ : Γ.bSize ≤ M)
    (L₁ L₂ : List (BVec W)) (hL₁ : ∀ X ∈ L₁, X.maxSz M) (hL₂ : ∀ X ∈ L₂, X.maxSz M) :
    FVecEq Γ (sumVecsW (L₁ ++ L₂)) (addVecW (sumVecsW L₁) (sumVecsW L₂))
      ((2 * W + 32) * (L₁.length + 3) * (sumMoveCost W (L₁.length + L₂.length) M +
        vecStep W (addSz W (sumBound W (L₁.length + L₂.length) M)))) := by
  let L := L₁.length + L₂.length
  let B := sumBound W L M
  have hM_B : M ≤ B := le_sumBound W L M
  have hB_B1 : B ≤ addSz W B := (le_addSz W B).1
  have hΓB : Γ.bSize ≤ B := Nat.le_trans hΓ hM_B
  have hΓB1 : Γ.bSize ≤ addSz W B := Nat.le_trans hΓB hB_B1
  have hΓB2 : Γ.bSize ≤ addSz W (addSz W B) := Nat.le_trans hΓB1 (le_addSz W _).1
  have hL₁₂ : ∀ X ∈ L₁ ++ L₂, X.maxSz M := fun X hX =>
    (List.mem_append.mp hX).elim (hL₁ X) (hL₂ X)
  have hSL₁₂ : (sumVecsW (L₁ ++ L₂)).maxSz B :=
    maxSz_sumVecsW_le_sumBound hM (by rw [List.length_append]; omega) hL₁₂
  have hSL₁ : (sumVecsW L₁).maxSz B := maxSz_sumVecsW_le_sumBound hM (by omega) hL₁
  have hSrev : (sumVecsW L₁.reverse).maxSz B :=
    maxSz_sumVecsW_le_sumBound hM (by rw [List.length_reverse]; omega)
      (fun X hX => hL₁ X (List.mem_reverse.mp hX))
  have hSL₂ : (sumVecsW L₂).maxSz B := maxSz_sumVecsW_le_sumBound hM (by omega) hL₂
  have hSnil : (sumVecsW []).maxSz B :=
    maxSz_sumVecsW_le_sumBound hM (by simp) (fun _ h => by cases h)
  have hZ : (zeroVec W).maxSz B := maxSz_mono (maxSz_zeroVec W) (by omega)
  have hnil0 := frege_sumVecsW_nil (W := W) hM hΓ
  have hzl := fveceq_symm_add (M := B) hΓB1 (maxSz_addVecW_simple hZ hSL₁₂) (maxSz_mono hSL₁₂ hB_B1)
    (frege_addVecW_zeroL hΓB hSL₁₂ (by omega))
  have hnil_sym := fveceq_symm_add (M := B) hΓB1 (maxSz_mono hSnil hB_B1) (maxSz_mono hZ hB_B1) hnil0
  have hc1 := frege_addVecW_cong_step (M := B) hΓB hZ hSnil hSL₁₂ hSL₁₂ hnil_sym
    (fveceq_refl Γ _ hΓB hSL₁₂)
  have haux := frege_sumVecsW_revAux (L := L) hM hΓ L₂ hL₂ L₁ []
    (by simp [L]) (fun _ h => by cases h) hL₁
  have hrev_eq : L₁.reverseAux [] = L₁.reverse := rfl
  rw [hrev_eq] at haux
  have hrev_sym := fveceq_symm_add (M := B) hΓB1 (maxSz_mono hSL₁ hB_B1) (maxSz_mono hSrev hB_B1)
    (frege_sumVecsW_rev hM hΓ L₁ hL₁)
  have hc2 := frege_addVecW_cong_step (M := B) hΓB hSrev hSL₁ hSL₂ hSL₂ hrev_sym
    (fveceq_refl Γ _ hΓB hSL₂)
  have t1 := fveceq_trans_add (M := addSz W B) hΓB2
    (maxSz_mono hSL₁₂ (Nat.le_trans hB_B1 (le_addSz W _).1))
    (maxSz_mono (maxSz_addVecW_simple hZ hSL₁₂) (le_addSz W _).1)
    (maxSz_mono (maxSz_addVecW_simple hSnil hSL₁₂) (le_addSz W _).1) hzl hc1
  have t2 := fveceq_trans_add (M := addSz W B) hΓB2
    (maxSz_mono hSL₁₂ (Nat.le_trans hB_B1 (le_addSz W _).1))
    (maxSz_mono (maxSz_addVecW_simple hSnil hSL₁₂) (le_addSz W _).1)
    (maxSz_mono (maxSz_addVecW_simple hSrev hSL₂) (le_addSz W _).1) t1 haux
  have t3 := fveceq_trans_add (M := addSz W B) hΓB2
    (maxSz_mono hSL₁₂ (Nat.le_trans hB_B1 (le_addSz W _).1))
    (maxSz_mono (maxSz_addVecW_simple hSrev hSL₂) (le_addSz W _).1)
    (maxSz_mono (maxSz_addVecW_simple hSL₁ hSL₂) (le_addSz W _).1) t2 hc2
  refine fveceq_mono t3 ?_
  have hL1L : L₁.length ≤ L := by dsimp only [L]; omega
  have hV_sub : vecStep W (addSz W (sumBound W L₁.length M)) ≤ vecStep W (addSz W B) :=
    vecStep_mono (addSz_mono (sumBound_mono hL1L (Nat.le_refl M)))
  have hMC_sub : sumMoveCost W L₁.length M ≤ sumMoveCost W L M := by
    dsimp only [sumMoveCost]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (sumStep_mono hL1L (Nat.le_refl M)) hV_sub)
  have hVM : vecStep W M ≤ vecStep W (addSz W B) := vecStep_mono (Nat.le_trans hM_B hB_B1)
  have hVB : vecStep W B ≤ vecStep W (addSz W B) := vecStep_mono hB_B1
  have hrB : ruleCost B ≤ vecStep W (addSz W B) := Nat.le_trans (ruleCost_le_vecStep W B).1 hVB
  have hv1mc : vecStep W (addSz W B) ≤ sumMoveCost W L M := by
    dsimp only [sumMoveCost]
    exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ (by omega))
  have harith : ∀ (mc0 mc v0 vm rb v10 v1 : Nat),
      mc0 ≤ mc → v0 ≤ v1 → vm ≤ v1 → rb ≤ v1 → v10 ≤ v1 → v1 ≤ mc →
      (v0 + v0) + ((W + 12) * ((vm + v0) + rb) + v0) + v1 +
        (L₁.length + 1) * (mc + v1) + v1 +
        ((W + 12) * ((L₁.length + 2) * (mc0 + v10) + v0 + rb) + v0) + v1 ≤
      (2 * W + 32) * (L₁.length + 3) * (mc + v1) := by
    intro mc0 mc v0 vm rb v10 v1 hmc0 hv0 hvm hrb hv10 hv1mc'
    let U := mc + v1
    have h1 : (W + 12) * (vm + v0 + rb) ≤ (W + 12) * (2 * U) :=
      Nat.mul_le_mul_left _ (by dsimp only [U]; omega)
    have h2 : (W + 12) * ((L₁.length + 2) * (mc0 + v10) + v0 + rb) ≤
        (W + 12) * ((L₁.length + 3) * U) := by
      refine Nat.mul_le_mul_left _ ?_
      have ha : (L₁.length + 2) * (mc0 + v10) ≤ (L₁.length + 2) * U :=
        Nat.mul_le_mul_left _ (by dsimp only [U]; omega)
      have hb : (L₁.length + 3) * U = (L₁.length + 2) * U + U := by
        rw [show L₁.length + 3 = (L₁.length + 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
      rw [hb]; dsimp only [U] at ha ⊢; omega
    have h3 : (L₁.length + 1) * U ≤ (L₁.length + 3) * U := Nat.mul_le_mul_right U (by omega)
    have h4 : (W + 12) * (2 * U) = (2 * W + 24) * U := by
      rw [← Nat.mul_assoc]; congr 1; omega
    have h5 : (W + 12) * ((L₁.length + 3) * U) = (W + 12) * (L₁.length + 3) * U :=
      (Nat.mul_assoc _ _ _).symm
    have h6 : (2 * W + 24) * U + 7 * U ≤ (W + 18) * (L₁.length + 3) * U := by
      rw [← Nat.add_mul]
      refine Nat.mul_le_mul_right U ?_
      have ha : 3 * (W + 18) ≤ (W + 18) * (L₁.length + 3) := by
        rw [Nat.mul_comm 3 (W + 18)]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    have h7 : (W + 12) * (L₁.length + 3) * U + (L₁.length + 3) * U +
        (W + 18) * (L₁.length + 3) * U ≤ (2 * W + 32) * (L₁.length + 3) * U := by
      have ha : (W + 12) * (L₁.length + 3) * U + (L₁.length + 3) * U =
          (W + 13) * (L₁.length + 3) * U := by
        have : (W + 12) * (L₁.length + 3) + (L₁.length + 3) = (W + 13) * (L₁.length + 3) := by
          conv => lhs; rhs; rw [← Nat.one_mul (L₁.length + 3)]
          rw [← Nat.add_mul]
        rw [← Nat.add_mul, this]
      rw [ha, ← Nat.add_mul, ← Nat.add_mul]
      exact Nat.mul_le_mul_right U (Nat.mul_le_mul_right _ (by omega))
    rw [h4] at h1; rw [h5] at h2
    dsimp only [U] at h1 h2 h3 h6 h7 ⊢
    omega
  exact harith (sumMoveCost W L₁.length M) (sumMoveCost W L M) (vecStep W B) (vecStep W M)
    (ruleCost B) (vecStep W (addSz W (sumBound W L₁.length M))) (vecStep W (addSz W B))
    hMC_sub hVB hVM hrB hV_sub hv1mc

/-- Zero list sum in Frege: if every element of `L` equals `zeroVec W`, then `sumVecsW L = zeroVec W`. -/
theorem frege_sumVecsW_zero {W M S : Nat} {Γ : BForm} (hM : 1 ≤ M) (hΓ : Γ.bSize ≤ M) :
    ∀ (L : List (BVec W)), (∀ X ∈ L, X.maxSz M) → (∀ X ∈ L, FVecEq Γ X (zeroVec W) S) →
      FVecEq Γ (sumVecsW L) (zeroVec W)
        ((L.length + 1) * ((W + 12) * S + sumMoveCost W L.length M))
  | [], _, _ => by
      refine fveceq_mono (frege_sumVecsW_nil (W := W) hM hΓ) ?_
      simp only [List.length_nil, Nat.zero_add, Nat.one_mul]
      have h1 : vecStep W M ≤ vecStep W (addSz W (sumBound W 0 M)) :=
        vecStep_mono (Nat.le_trans (le_sumBound W 0 M) (le_addSz W _).1)
      have h2 : vecStep W (addSz W (sumBound W 0 M)) ≤ sumMoveCost W 0 M := by
        dsimp only [sumMoveCost]
        exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ (by omega))
      omega
  | A :: rest, hL, hZ => by
      have hA : A.maxSz M := hL A (List.mem_cons_self ..)
      have hrest : ∀ X ∈ rest, X.maxSz M := fun X hX => hL X (List.mem_cons_of_mem A hX)
      have hAZ : FVecEq Γ A (zeroVec W) S := hZ A (List.mem_cons_self ..)
      have ih := frege_sumVecsW_zero hM hΓ rest hrest (fun X hX => hZ X (List.mem_cons_of_mem A hX))
      have hcons := frege_sumVecsW_cons hM hΓ A rest hA hrest
      let B := sumBound W (rest.length + 1) M
      have hM_B : M ≤ B := le_sumBound W _ M
      have hB_B1 : B ≤ addSz W B := (le_addSz W B).1
      have hΓB : Γ.bSize ≤ B := Nat.le_trans hΓ hM_B
      have hΓB1 : Γ.bSize ≤ addSz W B := Nat.le_trans hΓB hB_B1
      have hScons : (sumVecsW (A :: rest)).maxSz B :=
        maxSz_sumVecsW_le_sumBound hM (by simp) hL
      have hSrest : (sumVecsW rest).maxSz B :=
        maxSz_sumVecsW_le_sumBound hM (by omega) hrest
      have hZV : (zeroVec W).maxSz B := maxSz_mono (maxSz_zeroVec W) (by omega)
      have hcong := frege_addVecW_cong_step (M := B) hΓB (maxSz_mono hA hM_B) hZV hSrest hSrest
        hAZ (fveceq_refl Γ _ hΓB hSrest)
      have hzl := frege_addVecW_zeroL hΓB hSrest (by omega)
      have t1 := fveceq_trans_add (M := B) hΓB1 (maxSz_mono hScons hB_B1)
        (maxSz_addVecW_simple (maxSz_mono hA hM_B) hSrest)
        (maxSz_addVecW_simple hZV hSrest) hcons hcong
      have t2 := fveceq_trans_add (M := B) hΓB1 (maxSz_mono hScons hB_B1)
        (maxSz_addVecW_simple hZV hSrest) (maxSz_mono hSrest hB_B1) t1 hzl
      have t3 := fveceq_trans_add (M := B) hΓB1 (maxSz_mono hScons hB_B1)
        (maxSz_mono hSrest hB_B1) (maxSz_mono hZV hB_B1) t2 ih
      refine fveceq_mono t3 ?_
      have hss : sumStep W rest.length M ≤ sumStep W (rest.length + 1) M :=
        sumStep_mono (by omega) (Nat.le_refl M)
      have hmc : sumMoveCost W rest.length M ≤ sumMoveCost W (rest.length + 1) M := by
        dsimp only [sumMoveCost]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add hss
          (vecStep_mono (addSz_mono (sumBound_mono (by omega) (Nat.le_refl M)))))
      have hVB : vecStep W B ≤ vecStep W (addSz W B) := vecStep_mono hB_B1
      have hrB : ruleCost B ≤ vecStep W (addSz W B) :=
        Nat.le_trans (ruleCost_le_vecStep W B).1 hVB
      have harith : ∀ (s0 s1 mc0 v0 rb v1 : Nat),
          s0 ≤ s1 → v0 ≤ v1 → rb ≤ v1 → mc0 ≤ (8 * W + 128) * (s1 + v1) →
          s0 + ((W + 12) * (S + rb) + v0) + v0 + v0 + v0 +
            (rest.length + 1) * ((W + 12) * S + mc0) + v0 ≤
          (rest.length + 1 + 1) * ((W + 12) * S + (8 * W + 128) * (s1 + v1)) := by
        intro s0 s1 mc0 v0 rb v1 hs0 hv0 hrb hmc0
        have hih : (rest.length + 1) * ((W + 12) * S + mc0) ≤
            (rest.length + 1) * ((W + 12) * S + (8 * W + 128) * (s1 + v1)) :=
          Nat.mul_le_mul_left _ (by omega)
        have hmul : (W + 12) * (S + rb) = (W + 12) * S + (W + 12) * rb := Nat.mul_add ..
        have hrb_le : (W + 12) * rb ≤ (W + 12) * (s1 + v1) :=
          Nat.mul_le_mul_left _ (by omega)
        have hstep : (W + 12) * (s1 + v1) + 6 * (s1 + v1) ≤ (8 * W + 128) * (s1 + v1) := by
          rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
        have htot : (rest.length + 1 + 1) * ((W + 12) * S + (8 * W + 128) * (s1 + v1)) =
            (rest.length + 1) * ((W + 12) * S + (8 * W + 128) * (s1 + v1)) +
              ((W + 12) * S + (8 * W + 128) * (s1 + v1)) := by
          rw [Nat.add_mul (rest.length + 1) 1, Nat.one_mul]
        rw [htot]; rw [hmul]; omega
      simp only [List.length_cons]
      dsimp only [sumMoveCost]
      exact harith (sumStep W rest.length M) (sumStep W (rest.length + 1) M)
        (sumMoveCost W rest.length M) (vecStep W B) (ruleCost B) (vecStep W (addSz W B))
        hss hVB hrB hmc

/-- Pairwise congruence for `sumVecsW`: if `L₁[i] = L₂[i]` in size `S`, then `sumVecsW L₁ = sumVecsW L₂`
in linear-in-`L₁.length` Frege proof size. -/
theorem frege_sumVecsW_cong {W M S : Nat} {Γ : BForm} (hM : 1 ≤ M) (hΓ : Γ.bSize ≤ M)
    (L₁ L₂ : List (BVec W)) (hlen : L₁.length = L₂.length)
    (hL₁ : ∀ X ∈ L₁, X.maxSz M) (hL₂ : ∀ X ∈ L₂, X.maxSz M)
    (heq : ∀ (i : Nat) (h1 : i < L₁.length) (h2 : i < L₂.length), FVecEq Γ L₁[i] L₂[i] S) :
    FVecEq Γ (sumVecsW L₁) (sumVecsW L₂)
      ((L₁.length + 4) * ((W + 12) ^ 2 * S + (10 * W + 144) * sumMoveCost W L₁.length M)) := by
  let L := L₁.length
  let B := sumBound W L M
  have hM_B : M ≤ B := le_sumBound W L M
  have hB_B1 : B ≤ addSz W B := (le_addSz W B).1
  have hΓB : Γ.bSize ≤ B := Nat.le_trans hΓ hM_B
  have hΓB1 : Γ.bSize ≤ addSz W B := Nat.le_trans hΓB hB_B1
  have hΓB2 : Γ.bSize ≤ addSz W (addSz W B) := Nat.le_trans hΓB1 (le_addSz W _).1
  have hvB_le : vecStep W B ≤ vecStep W (addSz W B) := vecStep_mono hB_B1
  have hv1_mc : vecStep W (addSz W B) ≤ sumMoveCost W L M := by
    dsimp only [sumMoveCost]
    exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ (by omega))
  have hs_mc : sumStep W L M ≤ sumMoveCost W L M := by
    dsimp only [sumMoveCost]
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by omega))
  have hrB : ruleCost B ≤ vecStep W (addSz W B) := Nat.le_trans (ruleCost_le_vecStep W B).1 hvB_le
  have hVM : vecStep W M ≤ vecStep W (addSz W B) := vecStep_mono (Nat.le_trans hM_B hB_B1)
  have aux : ∀ (s₁ s₂ r : List (BVec W)),
      s₁.length = s₂.length → r.length + s₁.length ≤ L →
      (∀ X ∈ r, X.maxSz M) → (∀ X ∈ s₁, X.maxSz M) → (∀ X ∈ s₂, X.maxSz M) →
      (∀ (i : Nat) (h1 : i < s₁.length) (h2 : i < s₂.length), FVecEq Γ s₁[i] s₂[i] S) →
      FVecEq Γ (addVecW (sumVecsW r) (sumVecsW s₁))
        (addVecW (sumVecsW (s₂.reverseAux r)) (sumVecsW []))
        ((s₁.length + 1) * ((W + 12) ^ 2 * S + (10 * W + 140) * sumMoveCost W L M)) := by
    intro s₁
    induction s₁ with
    | nil =>
        intro s₂ r hs _ hr _ _ _
        cases s₂ with
        | nil =>
            dsimp only [List.reverseAux, List.length_nil]
            have hSr : (sumVecsW r).maxSz B := maxSz_sumVecsW_le_sumBound hM (by omega) hr
            have hSn : (sumVecsW []).maxSz B :=
              maxSz_sumVecsW_le_sumBound hM (by simp) (fun _ h => by cases h)
            refine fveceq_mono (fveceq_refl Γ _ hΓB1 (maxSz_addVecW_simple hSr hSn)) ?_
            have hr1 := (ruleCost_le_vecStep W (addSz W B)).1
            have h1 : vecStep W (addSz W B) ≤ (10 * W + 140) * sumMoveCost W L M :=
              Nat.le_trans hv1_mc (Nat.le_mul_of_pos_left _ (by omega))
            rw [Nat.zero_add, Nat.one_mul]; omega
        | cons _ _ => cases hs
    | cons A s₁' ih =>
        intro s₂ r hs hrl hr hs₁ hs₂ hpeq
        cases s₂ with
        | nil => cases hs
        | cons C s₂' =>
            simp only [List.length_cons] at hs hrl
            have hA : A.maxSz M := hs₁ A (List.mem_cons_self ..)
            have hC : C.maxSz M := hs₂ C (List.mem_cons_self ..)
            have hs₁' : ∀ X ∈ s₁', X.maxSz M := fun X hX => hs₁ X (List.mem_cons_of_mem A hX)
            have hs₂' : ∀ X ∈ s₂', X.maxSz M := fun X hX => hs₂ X (List.mem_cons_of_mem C hX)
            have hAC : FVecEq Γ A C S := hpeq 0 (by simp) (by simp)
            have hpeq' : ∀ (i : Nat) (h1 : i < s₁'.length) (h2 : i < s₂'.length),
                FVecEq Γ s₁'[i] s₂'[i] S := fun i h1 h2 =>
              hpeq (i + 1) (by simp; omega) (by simp; omega)
            have hCr : ∀ X ∈ C :: r, X.maxSz M := fun X hX =>
              (List.mem_cons.mp hX).elim (fun h => h ▸ hC) (hr X)
            have hAr : ∀ X ∈ A :: r, X.maxSz M := fun X hX =>
              (List.mem_cons.mp hX).elim (fun h => h ▸ hA) (hr X)
            have hmove := frege_sumVecsW_move (L := L) hM hΓ A r s₁' (by omega) (by omega) hA hr hs₁'
            have hcA := fveceq_mono (frege_sumVecsW_cons hM hΓ A r hA hr)
              (sumStep_mono (L₂ := L) (by omega) (Nat.le_refl M))
            have hcC := fveceq_mono (frege_sumVecsW_cons hM hΓ C r hC hr)
              (sumStep_mono (L₂ := L) (by omega) (Nat.le_refl M))
            have hSr : (sumVecsW r).maxSz B := maxSz_sumVecsW_le_sumBound hM (by omega) hr
            have hSAr : (sumVecsW (A :: r)).maxSz B :=
              maxSz_sumVecsW_le_sumBound hM (by simp; omega) hAr
            have hSCr : (sumVecsW (C :: r)).maxSz B :=
              maxSz_sumVecsW_le_sumBound hM (by simp; omega) hCr
            have hSs₁ : (sumVecsW (A :: s₁')).maxSz B :=
              maxSz_sumVecsW_le_sumBound hM (by simp; omega) hs₁
            have hSs₁' : (sumVecsW s₁').maxSz B := maxSz_sumVecsW_le_sumBound hM (by omega) hs₁'
            have hSn : (sumVecsW []).maxSz B :=
              maxSz_sumVecsW_le_sumBound hM (by simp) (fun _ h => by cases h)
            have hSrev : (sumVecsW (s₂'.reverseAux (C :: r))).maxSz B := by
              refine maxSz_sumVecsW_le_sumBound hM ?_ ?_
              · rw [list_length_reverseAux, List.length_cons]; omega
              · intro X hX; exact (List.mem_reverseAux.mp hX).elim (hs₂' X) (hCr X)
            have hAB : A.maxSz B := maxSz_mono hA hM_B
            have hCB : C.maxSz B := maxSz_mono hC hM_B
            have hrep1 := frege_addVecW_cong_step (M := B) hΓB hAB hCB hSr hSr hAC (fveceq_refl Γ _ hΓB hSr)
            have hcC_sym := fveceq_symm_add (M := B) hΓB1 (maxSz_mono hSCr hB_B1)
              (maxSz_addVecW_simple hCB hSr) hcC
            have hrep2 := fveceq_trans_add (M := B) hΓB1 (maxSz_mono hSAr hB_B1)
              (maxSz_addVecW_simple hAB hSr) (maxSz_addVecW_simple hCB hSr) hcA hrep1
            have hrep3 := fveceq_trans_add (M := B) hΓB1 (maxSz_mono hSAr hB_B1)
              (maxSz_addVecW_simple hCB hSr) (maxSz_mono hSCr hB_B1) hrep2 hcC_sym
            have hcong := frege_addVecW_cong_step (M := B) hΓB hSAr hSCr hSs₁' hSs₁' hrep3
              (fveceq_refl Γ _ hΓB hSs₁')
            have hih := ih s₂' (C :: r) (by omega) (by simp; omega) hCr hs₁' hs₂' hpeq'
            have t1 := fveceq_trans_add (M := addSz W B) hΓB2
              (maxSz_mono (maxSz_addVecW_simple hSr hSs₁) (le_addSz W _).1)
              (maxSz_mono (maxSz_addVecW_simple hSAr hSs₁') (le_addSz W _).1)
              (maxSz_mono (maxSz_addVecW_simple hSCr hSs₁') (le_addSz W _).1) hmove hcong
            have t2 := fveceq_trans_add (M := addSz W B) hΓB2
              (maxSz_mono (maxSz_addVecW_simple hSr hSs₁) (le_addSz W _).1)
              (maxSz_mono (maxSz_addVecW_simple hSCr hSs₁') (le_addSz W _).1)
              (maxSz_mono (maxSz_addVecW_simple hSrev hSn) (le_addSz W _).1) t1 hih
            refine fveceq_mono t2 ?_
            have hstep_le : ∀ (s v0 rb v1 mc : Nat),
                s ≤ mc → v0 ≤ v1 → rb ≤ v1 → (W + 12) * v1 ≤ mc →
                mc + ((W + 12) * ((s + ((W + 12) * (S + rb) + v0) + v0 + (s + v0) + v0) + rb) + v0) + v1 +
                  (s₁'.length + 1) * ((W + 12) ^ 2 * S + (10 * W + 140) * mc) + v1 ≤
                (s₁'.length + 1 + 1) * ((W + 12) ^ 2 * S + (10 * W + 140) * mc) := by
              intro s v0 rb v1 mc hsle hv0 hrb hv1w
              have hv1mc : v1 ≤ mc := Nat.le_trans (Nat.le_mul_of_pos_left v1 (by omega)) hv1w
              have hinner : s + ((W + 12) * (S + rb) + v0) + v0 + (s + v0) + v0 + rb ≤
                  (W + 12) * S + 8 * mc := by
                rw [Nat.mul_add (W + 12) S rb]
                have := Nat.mul_le_mul_left (W + 12) hrb; omega
              have houter : (W + 12) * (s + ((W + 12) * (S + rb) + v0) + v0 + (s + v0) + v0 + rb) ≤
                  (W + 12) ^ 2 * S + (8 * W + 96) * mc := by
                calc (W + 12) * (s + ((W + 12) * (S + rb) + v0) + v0 + (s + v0) + v0 + rb)
                    ≤ (W + 12) * ((W + 12) * S + 8 * mc) := Nat.mul_le_mul_left (W + 12) hinner
                  _ = (W + 12) * ((W + 12) * S) + (W + 12) * (8 * mc) := Nat.mul_add ..
                  _ = (W + 12) ^ 2 * S + (8 * W + 96) * mc := by
                      rw [← Nat.mul_assoc, ← Nat.pow_two, ← Nat.mul_assoc]
                      congr 2; omega
              have htot : (s₁'.length + 1 + 1) * ((W + 12) ^ 2 * S + (10 * W + 140) * mc) =
                  (s₁'.length + 1) * ((W + 12) ^ 2 * S + (10 * W + 140) * mc) +
                    ((W + 12) ^ 2 * S + (10 * W + 140) * mc) := by
                rw [Nat.add_mul (s₁'.length + 1) 1, Nat.one_mul]
              have hmc4 : (8 * W + 96) * mc + 4 * mc ≤ (10 * W + 140) * mc := by
                rw [← Nat.add_mul]; exact Nat.mul_le_mul_right mc (by omega)
              rw [htot]; omega
            have hv1w : (W + 12) * vecStep W (addSz W B) ≤ sumMoveCost W L M := by
              dsimp only [sumMoveCost]
              exact Nat.mul_le_mul (by omega) (Nat.le_add_left _ _)
            exact hstep_le (sumStep W L M) (vecStep W B) (ruleCost B)
              (vecStep W (addSz W B)) (sumMoveCost W L M) hs_mc hvB_le hrB hv1w
  -- Instantiate `aux` at `r = []` and strip `sumVecsW []` on both ends + `frege_sumVecsW_rev`.
  have hmain := aux L₁ L₂ [] hlen (by dsimp only [L, List.length_nil]; omega) (fun _ h => by cases h) hL₁ hL₂ heq
  have hrev_eq : L₂.reverseAux [] = L₂.reverse := rfl
  rw [hrev_eq] at hmain
  have hSL₁ : (sumVecsW L₁).maxSz B := maxSz_sumVecsW_le_sumBound hM (by omega) hL₁
  have hSL₂ : (sumVecsW L₂).maxSz B := maxSz_sumVecsW_le_sumBound hM (by omega) hL₂
  have hSL₂r : (sumVecsW L₂.reverse).maxSz B :=
    maxSz_sumVecsW_le_sumBound hM (by rw [List.length_reverse]; omega)
      (fun X hX => hL₂ X (List.mem_reverse.mp hX))
  have hSn : (sumVecsW []).maxSz B := maxSz_sumVecsW_le_sumBound hM (by simp) (fun _ h => by cases h)
  have hZ : (zeroVec W).maxSz B := maxSz_mono (maxSz_zeroVec W) (by omega)
  have hnil0 := frege_sumVecsW_nil (W := W) hM hΓ
  have hzl := fveceq_symm_add (M := B) hΓB1 (maxSz_addVecW_simple hZ hSL₁) (maxSz_mono hSL₁ hB_B1)
    (frege_addVecW_zeroL hΓB hSL₁ (by omega))
  have hnil_sym := fveceq_symm_add (M := B) hΓB1 (maxSz_mono hSn hB_B1) (maxSz_mono hZ hB_B1) hnil0
  have hc1 := frege_addVecW_cong_step (M := B) hΓB hZ hSn hSL₁ hSL₁ hnil_sym (fveceq_refl Γ _ hΓB hSL₁)
  have hc2 := frege_addVecW_cong_step (M := B) hΓB hSL₂r hSL₂r hSn hZ (fveceq_refl Γ _ hΓB hSL₂r) hnil0
  have hzr := frege_addVecW_zeroR_step hΓB hSL₂r (by omega)
  have hrev2 := fveceq_symm_add (M := B) hΓB1 (maxSz_mono hSL₂ hB_B1) (maxSz_mono hSL₂r hB_B1)
    (by
      have hr := frege_sumVecsW_rev hM hΓ L₂ hL₂
      rw [← hlen] at hr; exact hr)
  have hB2 : B ≤ addSz W (addSz W B) := Nat.le_trans hB_B1 (le_addSz W _).1
  have t1 := fveceq_trans_add (M := addSz W B) hΓB2 (maxSz_mono hSL₁ hB2)
    (maxSz_mono (maxSz_addVecW_simple hZ hSL₁) (le_addSz W _).1)
    (maxSz_mono (maxSz_addVecW_simple hSn hSL₁) (le_addSz W _).1) hzl hc1
  have t2 := fveceq_trans_add (M := addSz W B) hΓB2 (maxSz_mono hSL₁ hB2)
    (maxSz_mono (maxSz_addVecW_simple hSn hSL₁) (le_addSz W _).1)
    (maxSz_mono (maxSz_addVecW_simple hSL₂r hSn) (le_addSz W _).1) t1 hmain
  have t3 := fveceq_trans_add (M := addSz W B) hΓB2 (maxSz_mono hSL₁ hB2)
    (maxSz_mono (maxSz_addVecW_simple hSL₂r hSn) (le_addSz W _).1)
    (maxSz_mono (maxSz_addVecW_simple hSL₂r hZ) (le_addSz W _).1) t2 hc2
  have t4 := fveceq_trans_add (M := addSz W B) hΓB2 (maxSz_mono hSL₁ hB2)
    (maxSz_mono (maxSz_addVecW_simple hSL₂r hZ) (le_addSz W _).1)
    (maxSz_mono hSL₂r hB2) t3 hzr
  have t5 := fveceq_trans_add (M := addSz W B) hΓB2 (maxSz_mono hSL₁ hB2)
    (maxSz_mono hSL₂r hB2) (maxSz_mono hSL₂ hB2) t4 hrev2
  refine fveceq_mono t5 ?_
  have hv1w : (W + 12) * vecStep W (addSz W B) ≤ sumMoveCost W L M := by
    dsimp only [sumMoveCost]
    exact Nat.mul_le_mul (by omega) (Nat.le_add_left _ _)
  have harith : ∀ (v0 vm rb v1 mc : Nat),
      v0 ≤ v1 → vm ≤ v1 → rb ≤ v1 → (W + 12) * v1 ≤ mc →
      (v0 + v0) + ((W + 12) * ((vm + v0) + rb) + v0) + v1 +
        (L + 1) * ((W + 12) ^ 2 * S + (10 * W + 140) * mc) + v1 +
        ((W + 12) * (rb + vm) + v0) + v1 + v0 + v1 +
        ((L + 2) * (mc + v1) + v0) + v1 ≤
      (L + 4) * ((W + 12) ^ 2 * S + (10 * W + 144) * mc) := by
    intro v0 vm rb v1 mc hv0 hvm hrb hv1w'
    have hv1mc : v1 ≤ mc := Nat.le_trans (Nat.le_mul_of_pos_left v1 (by omega)) hv1w'
    have h1 : (W + 12) * (vm + v0 + rb) ≤ 3 * mc := by
      have ha : (W + 12) * (vm + v0 + rb) ≤ (W + 12) * (3 * v1) := Nat.mul_le_mul_left _ (by omega)
      have hb : (W + 12) * (3 * v1) = 3 * ((W + 12) * v1) := by rw [Nat.mul_left_comm]
      omega
    have h2 : (W + 12) * (rb + vm) ≤ 2 * mc := by
      have ha : (W + 12) * (rb + vm) ≤ (W + 12) * (2 * v1) := Nat.mul_le_mul_left _ (by omega)
      have hb : (W + 12) * (2 * v1) = 2 * ((W + 12) * v1) := by rw [Nat.mul_left_comm]
      omega
    have h3 : (L + 2) * (mc + v1) ≤ (L + 2) * (2 * mc) := Nat.mul_le_mul_left _ (by omega)
    have h4 : (L + 1) * ((W + 12) ^ 2 * S + (10 * W + 140) * mc) + (L + 2) * (2 * mc) + 20 * mc ≤
        (L + 4) * ((W + 12) ^ 2 * S + (10 * W + 144) * mc) := by
      have ha : (L + 1) * ((W + 12) ^ 2 * S + (10 * W + 140) * mc) ≤
          (L + 1) * ((W + 12) ^ 2 * S + (10 * W + 144) * mc) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right mc (by omega)) _)
      have hb : (L + 2) * (2 * mc) ≤ (L + 1) * (4 * mc) + 4 * mc := by
        rw [show L + 2 = (L + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
        have := Nat.mul_le_mul_left (L + 1) (by omega : 2 * mc ≤ 4 * mc); omega
      have hc : (L + 1) * ((W + 12) ^ 2 * S + (10 * W + 140) * mc) + (L + 1) * (4 * mc) =
          (L + 1) * ((W + 12) ^ 2 * S + (10 * W + 144) * mc) := by
        rw [← Nat.mul_add]; congr 1
        have : (10 * W + 140) * mc + 4 * mc = (10 * W + 144) * mc := by rw [← Nat.add_mul]
        omega
      have hd : (L + 4) * ((W + 12) ^ 2 * S + (10 * W + 144) * mc) =
          (L + 1) * ((W + 12) ^ 2 * S + (10 * W + 144) * mc) +
            3 * ((W + 12) ^ 2 * S + (10 * W + 144) * mc) := by
        rw [show L + 4 = (L + 1) + 3 by omega, Nat.add_mul]
      have he : 24 * mc ≤ 3 * ((10 * W + 144) * mc) := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right mc (by omega)
      rw [hd]; omega
    omega
  exact harith (vecStep W B) (vecStep W M) (ruleCost B) (vecStep W (addSz W B))
    (sumMoveCost W L M) hvB_le hVM hrB hv1w

/-- Uniform-unit reflexivity: `Γ ⊢ A = A` in `1 * V` for any `V ≥ vecStep W M`. -/
theorem fveceq_refl_u {W M V : Nat} {Γ : BForm} (A : BVec W)
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hV : vecStep W M ≤ V) :
    FVecEq Γ A A (1 * V) := by
  rw [Nat.one_mul]
  exact fveceq_mono (fveceq_refl Γ A hΓ hA) (Nat.le_trans (ruleCost_le_vecStep W M).1 hV)

/-- Uniform-unit symmetry: `c * V` becomes `(c + 1) * V`. -/
theorem fveceq_symm_u {W M c V : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ addSz W M) (hA : A.maxSz (addSz W M)) (hB : B.maxSz (addSz W M))
    (hV : vecStep W M ≤ V) (h1 : FVecEq Γ A B (c * V)) :
    FVecEq Γ B A ((c + 1) * V) := by
  refine fveceq_mono (fveceq_symm_add hΓ hA hB h1) ?_
  rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_left hV _

/-- Uniform-unit transitivity: `c₁ * V` and `c₂ * V` combine to `(c₁ + c₂ + 1) * V`. -/
theorem fveceq_trans_u {W M c₁ c₂ V : Nat} {Γ : BForm} {A B C : BVec W}
    (hΓ : Γ.bSize ≤ addSz W M) (hA : A.maxSz (addSz W M)) (hB : B.maxSz (addSz W M))
    (hC : C.maxSz (addSz W M)) (hV : vecStep W M ≤ V)
    (h1 : FVecEq Γ A B (c₁ * V)) (h2 : FVecEq Γ B C (c₂ * V)) :
    FVecEq Γ A C ((c₁ + c₂ + 1) * V) := by
  refine fveceq_mono (fveceq_trans_add hΓ hA hB hC h1 h2) ?_
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_left hV _

/-- Uniform-unit `addVecW` congruence: `c₁ * V` and `c₂ * V` give `((W + 12) * (c₁ + c₂) + 1) * V`. -/
theorem frege_addVecW_cong_u {W M c₁ c₂ V : Nat} {Γ : BForm} {A A' B B' : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hA' : A'.maxSz M)
    (hB : B.maxSz M) (hB' : B'.maxSz M) (hV : vecStep W M ≤ V)
    (h1 : FVecEq Γ A A' (c₁ * V)) (h2 : FVecEq Γ B B' (c₂ * V)) :
    FVecEq Γ (addVecW A B) (addVecW A' B') (((W + 12) * (c₁ + c₂) + 1) * V) := by
  refine fveceq_mono (frege_addVecW_cong_step hΓ hA hA' hB hB' h1 h2) ?_
  rw [← Nat.add_mul c₁ c₂ V, ← Nat.mul_assoc, Nat.add_mul ((W + 12) * (c₁ + c₂)) 1 V, Nat.one_mul]
  exact Nat.add_le_add_left hV _

/-- Uniform-unit `addVecW` associativity in `1 * V`. -/
theorem frege_addVecW_assoc_u {W M V : Nat} {Γ : BForm} {A B C : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M)
    (hV : vecStep W M ≤ V) :
    FVecEq Γ (addVecW (addVecW A B) C) (addVecW A (addVecW B C)) (1 * V) := by
  rw [Nat.one_mul]; exact fveceq_mono (frege_addVecW_assoc_step hΓ hA hB hC) hV

/-- Uniform-unit `addVecW` commutativity in `1 * V`. -/
theorem frege_addVecW_comm_u {W M V : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hV : vecStep W M ≤ V) :
    FVecEq Γ (addVecW A B) (addVecW B A) (1 * V) := by
  rw [Nat.one_mul]; exact fveceq_mono (frege_addVecW_comm_step hΓ hA hB) hV

/-- Helper: `16 * (W + 16) ≤ (W + 16) ^ 2` and `16 * (W + 16) ^ 2 ≤ (W + 16) ^ 3`. -/
private theorem pow_W16_lb (W : Nat) :
    16 * (W + 16) ≤ (W + 16) ^ 2 ∧ 16 * (W + 16) ^ 2 ≤ (W + 16) ^ 3 := by
  have h1 : 16 * (W + 16) ≤ (W + 16) * (W + 16) := Nat.mul_le_mul_right _ (by omega)
  have h2 : 16 * (W + 16) ^ 2 ≤ (W + 16) * (W + 16) ^ 2 := Nat.mul_le_mul_right _ (by omega)
  have hp2 : (W + 16) * (W + 16) = (W + 16) ^ 2 := (Nat.pow_two _).symm
  have hp3 : (W + 16) * (W + 16) ^ 2 = (W + 16) ^ 3 := by
    rw [show (3 : Nat) = 2 + 1 from rfl, Nat.pow_succ (W + 16) 2, Nat.mul_comm]
  exact ⟨hp2 ▸ h1, hp3 ▸ h2⟩

/-- Helper arithmetic bound for `frege_addVecW_abel4`. -/
private theorem abel4_coeff_le (W : Nat) :
    (W + 12) * (1 + (1 + ((W + 12) * (1 + (1 + 1 + ((W + 12) * (1 + 1) + 1) + 1 + 1 + 1)) + 1) +
        1 + (1 + 1) + 1)) + 1 + (1 + 1) + 1 + ((W + 12) * (1 + 1) + 1) + 1 ≤
      5 * (W + 16) ^ 3 := by
  obtain ⟨hge1, hge2⟩ := pow_W16_lb W
  have hsq : (W + 16) * (W + 16) = (W + 16) ^ 2 := (Nat.pow_two _).symm
  have hp3 : (W + 16) * (W + 16) ^ 2 = (W + 16) ^ 3 := by
    rw [show (3 : Nat) = 2 + 1 from rfl, Nat.pow_succ (W + 16) 2, Nat.mul_comm]
  have h2 : (W + 12) * (1 + (1 + 1 + ((W + 12) * (1 + 1) + 1) + 1 + 1 + 1)) ≤ 4 * (W + 16) ^ 2 := by
    have ha : (W + 12) * (1 + (1 + 1 + ((W + 12) * (1 + 1) + 1) + 1 + 1 + 1)) ≤
        (W + 16) * (4 * (W + 16)) := Nat.mul_le_mul (by omega) (by omega)
    rw [Nat.mul_left_comm (W + 16) 4 (W + 16), hsq] at ha; exact ha
  have h2' : 1 + (1 + ((W + 12) * (1 + (1 + 1 + ((W + 12) * (1 + 1) + 1) + 1 + 1 + 1)) + 1) +
      1 + (1 + 1) + 1) ≤ 4 * (W + 16) ^ 2 + 8 :=
    (fun (x y : Nat) (h : x ≤ y) => (by omega : 1 + (1 + (x + 1) + 1 + (1 + 1) + 1) ≤ y + 8)) _ _ h2
  have h3 : (W + 12) * (1 + (1 + ((W + 12) * (1 + (1 + 1 + ((W + 12) * (1 + 1) + 1) + 1 + 1 + 1)) +
      1) + 1 + (1 + 1) + 1)) ≤ (W + 16) * (4 * (W + 16) ^ 2 + 8) :=
    Nat.mul_le_mul (by omega) h2'
  have hmul : (W + 16) * (4 * (W + 16) ^ 2 + 8) = 4 * (W + 16) ^ 3 + 8 * (W + 16) := by
    rw [Nat.mul_add, Nat.mul_left_comm, hp3, Nat.mul_comm (W + 16) 8]
  rw [hmul] at h3
  have hfin : ∀ (p1 p2 p3 x : Nat), W + 16 = p1 → 16 * p1 ≤ p2 → 16 * p2 ≤ p3 →
      x ≤ 4 * p3 + 8 * p1 → x + 1 + (1 + 1) + 1 + ((W + 12) * (1 + 1) + 1) + 1 ≤ 5 * p3 := by
    intro p1 p2 p3 x hp1 h1 h2 hx; omega
  exact hfin (W + 16) ((W + 16) ^ 2) ((W + 16) ^ 3) _ rfl hge1 hge2 h3

/-- Helper arithmetic bound for `frege_sumVecsW_zipAdd` base case. -/
private theorem zipAdd_base_coeff_le (W : Nat) :
    (W + 12) * (1 + ((W + 12) * (1 + 1) + 1 + 1 + 1)) + 1 + 1 + 1 ≤
      (0 + 1) * (8 * (W + 16) ^ 3) := by
  obtain ⟨hge1, hge2⟩ := pow_W16_lb W
  have hsq : (W + 16) * (W + 16) = (W + 16) ^ 2 := (Nat.pow_two _).symm
  have h1 : (W + 12) * (1 + ((W + 12) * (1 + 1) + 1 + 1 + 1)) ≤ 3 * (W + 16) ^ 2 := by
    have ha : (W + 12) * (1 + ((W + 12) * (1 + 1) + 1 + 1 + 1)) ≤ (W + 16) * (3 * (W + 16)) :=
      Nat.mul_le_mul (by omega) (by omega)
    rw [Nat.mul_left_comm (W + 16) 3 (W + 16), hsq] at ha; exact ha
  have hfin : ∀ (p1 p2 p3 x : Nat), 16 ≤ p1 → 16 * p1 ≤ p2 → 16 * p2 ≤ p3 → x ≤ 3 * p2 →
      x + 1 + 1 + 1 ≤ (0 + 1) * (8 * p3) := by intro _ _ _ _ _ _ _ _; omega
  exact hfin (W + 16) ((W + 16) ^ 2) ((W + 16) ^ 3) _ (by omega) hge1 hge2 h1

/-- Helper arithmetic bound for `frege_sumVecsW_zipAdd` step case. -/
private theorem zipAdd_step_coeff_le (W n : Nat) :
    (W + 12) * (1 + ((W + 12) * (1 + 1) + 1)) + 1 + 5 * (W + 16) ^ 3 + 1 +
        ((W + 12) * (1 + 1 + 1) + 1) + 1 + (n + 1) * (8 * (W + 16) ^ 3) + 1 ≤
      (n + 1 + 1) * (8 * (W + 16) ^ 3) := by
  obtain ⟨hge1, hge2⟩ := pow_W16_lb W
  have hsq : (W + 16) * (W + 16) = (W + 16) ^ 2 := (Nat.pow_two _).symm
  have h1 : (W + 12) * (1 + ((W + 12) * (1 + 1) + 1)) ≤ 3 * (W + 16) ^ 2 := by
    have ha : (W + 12) * (1 + ((W + 12) * (1 + 1) + 1)) ≤ (W + 16) * (3 * (W + 16)) :=
      Nat.mul_le_mul (by omega) (by omega)
    rw [Nat.mul_left_comm (W + 16) 3 (W + 16), hsq] at ha; exact ha
  have hfin : ∀ (p1 p2 p3 x : Nat), W + 16 = p1 → 16 * p1 ≤ p2 → 16 * p2 ≤ p3 → x ≤ 3 * p2 →
      x + 1 + 5 * p3 + 1 + ((W + 12) * (1 + 1 + 1) + 1) + 1 + (n + 1) * (8 * p3) + 1 ≤
        (n + 1 + 1) * (8 * p3) := by
    intro p1 p2 p3 x _ _ _ _
    rw [Nat.add_mul (n + 1) 1 (8 * p3), Nat.one_mul]; omega
  exact hfin (W + 16) ((W + 16) ^ 2) ((W + 16) ^ 3) _ rfl hge1 hge2 h1

/-- Helper arithmetic bound for `frege_sumVecsW_zipAdd` final wrap-up. -/
private theorem zipAdd_final_coeff_le (W L : Nat) :
    (L + 2) * (8 * W + 129) + ((L + 1) * (8 * (W + 16) ^ 3) + 1) + 1 +
        ((W + 12) * (1 + 1) + 1) + 1 + 1 + 1 ≤
      (2 * L + 6) * (8 * (W + 16) ^ 3) := by
  obtain ⟨hge1, hge2⟩ := pow_W16_lb W
  have hfin : ∀ (p1 p2 p3 : Nat), W + 16 = p1 → 16 * p1 ≤ p2 → 16 * p2 ≤ p3 →
      (L + 2) * (8 * W + 129) + ((L + 1) * (8 * p3) + 1) + 1 +
        ((W + 12) * (1 + 1) + 1) + 1 + 1 + 1 ≤ (2 * L + 6) * (8 * p3) := by
    intro p1 p2 p3 hp1 h1 h2
    have ha : (L + 2) * (8 * W + 129) ≤ (L + 2) * (8 * p3) := Nat.mul_le_mul_left _ (by omega)
    have hb : (L + 2) * (8 * p3) + (L + 1) * (8 * p3) + 3 * (8 * p3) ≤ (2 * L + 6) * (8 * p3) := by
      rw [← Nat.add_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have hc : 1 + 1 + ((W + 12) * (1 + 1) + 1) + 1 + 1 + 1 ≤ 3 * (8 * p3) := by omega
    have hcomb : ∀ (a b c d e f : Nat), a ≤ b → 1 + 1 + d + 1 + 1 + 1 ≤ e → b + c + e ≤ f →
        a + (c + 1) + 1 + d + 1 + 1 + 1 ≤ f := fun _ _ _ _ _ _ _ _ _ => by omega
    exact hcomb ((L + 2) * (8 * W + 129)) ((L + 2) * (8 * p3)) ((L + 1) * (8 * p3))
      ((W + 12) * (1 + 1) + 1) (3 * (8 * p3)) ((2 * L + 6) * (8 * p3)) ha hc hb
  exact hfin (W + 16) ((W + 16) ^ 2) ((W + 16) ^ 3) rfl hge1 hge2

/-- Four-term abelian rearrangement in Frege:
`Γ ⊢ R + ((A + X) + (B + Y)) = ((A + B) + R) + (X + Y)`. -/
theorem frege_addVecW_abel4 {W M V : Nat} {Γ : BForm} {R A B X Y : BVec W}
    (hΓ : Γ.bSize ≤ M) (hR : R.maxSz M) (hA : A.maxSz M) (hB : B.maxSz M)
    (hX : X.maxSz M) (hY : Y.maxSz M) (hV : vecStep W (addSz W (addSz W M)) ≤ V) :
    FVecEq Γ (addVecW R (addVecW (addVecW A X) (addVecW B Y)))
      (addVecW (addVecW (addVecW A B) R) (addVecW X Y))
      ((5 * (W + 16) ^ 3) * V) := by
  let M1 := addSz W M
  let M2 := addSz W M1
  have hM_M1 : M ≤ M1 := (le_addSz W M).1
  have hM1_M2 : M1 ≤ M2 := (le_addSz W M1).1
  have hM_M2 : M ≤ M2 := Nat.le_trans hM_M1 hM1_M2
  have hM2_M3 : M2 ≤ addSz W M2 := (le_addSz W M2).1
  have hV0 : vecStep W M ≤ V := Nat.le_trans (vecStep_mono hM_M2) hV
  have hV1 : vecStep W M1 ≤ V := Nat.le_trans (vecStep_mono hM1_M2) hV
  have hΓ1 : Γ.bSize ≤ M1 := Nat.le_trans hΓ hM_M1
  have hΓ2 : Γ.bSize ≤ M2 := Nat.le_trans hΓ hM_M2
  have hΓ3 : Γ.bSize ≤ addSz W M2 := Nat.le_trans hΓ2 hM2_M3
  have hR1 : R.maxSz M1 := maxSz_mono hR hM_M1
  have hA1 : A.maxSz M1 := maxSz_mono hA hM_M1
  have hB1 : B.maxSz M1 := maxSz_mono hB hM_M1
  have hX1 : X.maxSz M1 := maxSz_mono hX hM_M1
  have hY1 : Y.maxSz M1 := maxSz_mono hY hM_M1
  have hAX : (addVecW A X).maxSz M1 := maxSz_addVecW_simple hA hX
  have hBY : (addVecW B Y).maxSz M1 := maxSz_addVecW_simple hB hY
  have hAB : (addVecW A B).maxSz M1 := maxSz_addVecW_simple hA hB
  have hXY : (addVecW X Y).maxSz M1 := maxSz_addVecW_simple hX hY
  have hXB : (addVecW X B).maxSz M1 := maxSz_addVecW_simple hX hB
  have hBX : (addVecW B X).maxSz M1 := maxSz_addVecW_simple hB hX
  have hXBY : (addVecW X (addVecW B Y)).maxSz M2 := maxSz_addVecW_simple hX1 hBY
  have hXBY' : (addVecW (addVecW X B) Y).maxSz M2 := maxSz_addVecW_simple hXB hY1
  have hBXY' : (addVecW (addVecW B X) Y).maxSz M2 := maxSz_addVecW_simple hBX hY1
  have hBXY : (addVecW B (addVecW X Y)).maxSz M2 := maxSz_addVecW_simple hB1 hXY
  have i1 := frege_addVecW_assoc_u (M := M1) hΓ1 hA1 hX1 hBY hV1
  have i2 := fveceq_symm_u (M := M1) hΓ2 hXBY' hXBY hV1 (frege_addVecW_assoc_u hΓ hX hB hY hV0)
  have i3 := frege_addVecW_cong_u (M := M1) hΓ1 hXB hBX hY1 hY1 hV1
    (frege_addVecW_comm_u hΓ hX hB hV0) (fveceq_refl_u Y hΓ1 hY1 hV1)
  have i4 := frege_addVecW_assoc_u hΓ hB hX hY hV0
  have i23 := fveceq_trans_u (M := M2) hΓ3 (maxSz_mono hXBY hM2_M3) (maxSz_mono hXBY' hM2_M3)
    (maxSz_mono hBXY' hM2_M3) hV i2 i3
  have i24 := fveceq_trans_u (M := M2) hΓ3 (maxSz_mono hXBY hM2_M3) (maxSz_mono hBXY' hM2_M3)
    (maxSz_mono hBXY hM2_M3) hV i23 i4
  have i5 := frege_addVecW_cong_u (M := M2) hΓ2 (maxSz_mono hA hM_M2) (maxSz_mono hA hM_M2)
    hXBY hBXY hV (fveceq_refl_u A hΓ2 (maxSz_mono hA hM_M2) hV) i24
  have i6 := fveceq_symm_u (M := M2) hΓ3
    (maxSz_addVecW_simple (maxSz_mono hAB hM1_M2) (maxSz_mono hXY hM1_M2))
    (maxSz_addVecW_simple (maxSz_mono hA hM_M2) hBXY) hV
    (frege_addVecW_assoc_u (M := M1) hΓ1 hA1 hB1 hXY hV1)
  have hAXBY : (addVecW (addVecW A X) (addVecW B Y)).maxSz M2 := maxSz_addVecW_simple hAX hBY
  have hABXY : (addVecW (addVecW A B) (addVecW X Y)).maxSz M2 := maxSz_addVecW_simple hAB hXY
  have hA_XBY : (addVecW A (addVecW X (addVecW B Y))).maxSz (addSz W M2) :=
    maxSz_addVecW_simple (maxSz_mono hA hM_M2) hXBY
  have hA_BXY : (addVecW A (addVecW B (addVecW X Y))).maxSz (addSz W M2) :=
    maxSz_addVecW_simple (maxSz_mono hA hM_M2) hBXY
  have inner1 := fveceq_trans_u (M := M2) hΓ3 (maxSz_mono hAXBY hM2_M3) hA_XBY hA_BXY hV i1 i5
  have inner := fveceq_trans_u (M := M2) hΓ3 (maxSz_mono hAXBY hM2_M3) hA_BXY
    (maxSz_mono hABXY hM2_M3) hV inner1 i6
  have o1 := frege_addVecW_cong_u (M := M2) hΓ2 (maxSz_mono hR hM_M2) (maxSz_mono hR hM_M2)
    hAXBY hABXY hV (fveceq_refl_u R hΓ2 (maxSz_mono hR hM_M2) hV) inner
  have o2 := fveceq_symm_u (M := M2) hΓ3
    (maxSz_addVecW_simple (maxSz_addVecW_simple hR1 hAB) (maxSz_mono hXY hM1_M2))
    (maxSz_addVecW_simple (maxSz_mono hR hM_M2) hABXY) hV
    (frege_addVecW_assoc_u (M := M1) hΓ1 hR1 hAB hXY hV1)
  have o3 := frege_addVecW_cong_u (M := M2) hΓ2
    (maxSz_addVecW_simple hR1 hAB) (maxSz_addVecW_simple hAB hR1)
    (maxSz_mono hXY hM1_M2) (maxSz_mono hXY hM1_M2) hV
    (frege_addVecW_comm_u (M := M1) hΓ1 hR1 hAB hV1)
    (fveceq_refl_u _ hΓ2 (maxSz_mono hXY hM1_M2) hV)
  have t1 := fveceq_trans_u (M := M2) hΓ3
    (maxSz_addVecW_simple (maxSz_mono hR hM_M2) hAXBY)
    (maxSz_addVecW_simple (maxSz_mono hR hM_M2) hABXY)
    (maxSz_addVecW_simple (maxSz_addVecW_simple hR1 hAB) (maxSz_mono hXY hM1_M2)) hV o1 o2
  have t2 := fveceq_trans_u (M := M2) hΓ3
    (maxSz_addVecW_simple (maxSz_mono hR hM_M2) hAXBY)
    (maxSz_addVecW_simple (maxSz_addVecW_simple hR1 hAB) (maxSz_mono hXY hM1_M2))
    (maxSz_addVecW_simple (maxSz_addVecW_simple hAB hR1) (maxSz_mono hXY hM1_M2)) hV t1 o3
  exact fveceq_mono t2 (Nat.mul_le_mul_right V (abel4_coeff_le W))

/-- Zip-addition law for `sumVecsW`:
`Γ ⊢ sumVecsW (List.zipWith addVecW L₁ L₂) = addVecW (sumVecsW L₁) (sumVecsW L₂)`
in polynomial Frege size strictly linear in `L₁.length`. -/
theorem frege_sumVecsW_zipAdd {W M : Nat} {Γ : BForm} (hM : 1 ≤ M) (hΓ : Γ.bSize ≤ M)
    (L₁ L₂ : List (BVec W)) (hlen : L₁.length = L₂.length)
    (hL₁ : ∀ X ∈ L₁, X.maxSz M) (hL₂ : ∀ X ∈ L₂, X.maxSz M) :
    FVecEq Γ (sumVecsW (List.zipWith addVecW L₁ L₂)) (addVecW (sumVecsW L₁) (sumVecsW L₂))
      ((2 * L₁.length + 6) * (8 * (W + 16) ^ 3) *
        (sumStep W L₁.length (addSz W M) +
          vecStep W (addSz W (addSz W (sumBound W L₁.length (addSz W M)))))) := by
  let L := L₁.length
  let M' := addSz W M
  let B := sumBound W L M'
  let V := sumStep W L M' + vecStep W (addSz W (addSz W B))
  have hM_M' : M ≤ M' := (le_addSz W M).1
  have hM'_ge1 : 1 ≤ M' := (le_addSz W M).2
  have hM'_B : M' ≤ B := le_sumBound W L M'
  have hB1 : B ≤ addSz W B := (le_addSz W B).1
  have hB2 : addSz W B ≤ addSz W (addSz W B) := (le_addSz W _).1
  have hB_B2 : B ≤ addSz W (addSz W B) := Nat.le_trans hB1 hB2
  have hM_B : M ≤ B := Nat.le_trans hM_M' hM'_B
  have hΓM' : Γ.bSize ≤ M' := Nat.le_trans hΓ hM_M'
  have hΓB : Γ.bSize ≤ B := Nat.le_trans hΓM' hM'_B
  have hΓB1 : Γ.bSize ≤ addSz W B := Nat.le_trans hΓB hB1
  have hΓB2 : Γ.bSize ≤ addSz W (addSz W B) := Nat.le_trans hΓB1 hB2
  have hΓB3 : Γ.bSize ≤ addSz W (addSz W (addSz W B)) := Nat.le_trans hΓB2 (le_addSz W _).1
  have hV_B2 : vecStep W (addSz W (addSz W B)) ≤ V := Nat.le_add_left _ _
  have hV_B1 : vecStep W (addSz W B) ≤ V := Nat.le_trans (vecStep_mono hB2) hV_B2
  have hV_B : vecStep W B ≤ V := Nat.le_trans (vecStep_mono hB_B2) hV_B2
  have hV_M' : vecStep W M' ≤ V := Nat.le_trans (vecStep_mono (Nat.le_trans hM'_B hB_B2)) hV_B2
  have hV_M : vecStep W M ≤ V := Nat.le_trans (vecStep_mono hM_M') hV_M'
  have hS_V : sumStep W L M' ≤ V := Nat.le_add_right _ _
  have hM'L₁ : ∀ X ∈ L₁, X.maxSz M' := fun X hX => maxSz_mono (hL₁ X hX) hM_M'
  have hM'L₂ : ∀ X ∈ L₂, X.maxSz M' := fun X hX => maxSz_mono (hL₂ X hX) hM_M'
  -- Reverse-accumulator induction: `Sr + (S(s₁) + S(s₂)) = S((zipWith addVecW s₁ s₂).reverseAux r)`.
  have aux : ∀ (s₁ s₂ r : List (BVec W)),
      s₁.length = s₂.length → r.length + s₁.length ≤ L →
      (∀ X ∈ r, X.maxSz M') → (∀ X ∈ s₁, X.maxSz M) → (∀ X ∈ s₂, X.maxSz M) →
      FVecEq Γ (addVecW (sumVecsW r) (addVecW (sumVecsW s₁) (sumVecsW s₂)))
        (sumVecsW ((List.zipWith addVecW s₁ s₂).reverseAux r))
        ((s₁.length + 1) * (8 * (W + 16) ^ 3) * V) := by
    intro s₁
    induction s₁ with
    | nil =>
        intro s₂ r hs _ hr _ _
        cases s₂ with
        | nil =>
            dsimp only [List.zipWith, List.reverseAux, List.length_nil]
            have hSr : (sumVecsW r).maxSz B := maxSz_sumVecsW_le_sumBound hM'_ge1 (by omega) hr
            have hSn : (sumVecsW []).maxSz B :=
              maxSz_sumVecsW_le_sumBound hM'_ge1 (by simp) (fun _ h => by cases h)
            have hZ : (zeroVec W).maxSz B := maxSz_mono (maxSz_zeroVec W) (by omega)
            have hn0 : FVecEq Γ (sumVecsW []) (zeroVec W) (1 * V) := by
              rw [Nat.one_mul]; exact fveceq_mono (frege_sumVecsW_nil hM hΓ) hV_M
            have h1 := frege_addVecW_cong_u hΓB hSn hZ hSn hZ hV_B hn0 hn0
            have h2 : FVecEq Γ (addVecW (zeroVec W) (zeroVec W)) (zeroVec W) (1 * V) := by
              rw [Nat.one_mul]
              exact fveceq_mono (frege_addVecW_zeroR_step hΓB hZ (by omega)) hV_B
            have h3 := fveceq_trans_u (M := B) hΓB1 (maxSz_addVecW_simple hSn hSn)
              (maxSz_addVecW_simple hZ hZ) (maxSz_mono hZ hB1) hV_B h1 h2
            have h4 := frege_addVecW_cong_u (M := addSz W B) hΓB1 (maxSz_mono hSr hB1)
              (maxSz_mono hSr hB1) (maxSz_addVecW_simple hSn hSn) (maxSz_mono hZ hB1) hV_B1
              (fveceq_refl_u _ hΓB1 (maxSz_mono hSr hB1) hV_B1) h3
            have h5 : FVecEq Γ (addVecW (sumVecsW r) (zeroVec W)) (sumVecsW r) (1 * V) := by
              rw [Nat.one_mul]; exact fveceq_mono (frege_addVecW_zeroR_step hΓB hSr (by omega)) hV_B
            have h6 := fveceq_trans_u (M := addSz W B) hΓB2
              (maxSz_addVecW_simple (maxSz_mono hSr hB1) (maxSz_addVecW_simple hSn hSn))
              (maxSz_mono (maxSz_addVecW_simple hSr hZ) hB2) (maxSz_mono hSr hB_B2) hV_B1 h4 h5
            exact fveceq_mono h6 (Nat.mul_le_mul_right V (zipAdd_base_coeff_le W))
        | cons _ _ => cases hs
    | cons A s₁' ih =>
        intro s₂ r hs hrl hr hs₁ hs₂
        cases s₂ with
        | nil => cases hs
        | cons C s₂' =>
            simp only [List.zipWith, List.reverseAux, List.length_cons] at hs hrl ⊢
            have hA : A.maxSz M := hs₁ A (List.mem_cons_self ..)
            have hC : C.maxSz M := hs₂ C (List.mem_cons_self ..)
            have hs₁' : ∀ X ∈ s₁', X.maxSz M := fun X hX => hs₁ X (List.mem_cons_of_mem A hX)
            have hs₂' : ∀ X ∈ s₂', X.maxSz M := fun X hX => hs₂ X (List.mem_cons_of_mem C hX)
            have hAC : (addVecW A C).maxSz M' := maxSz_addVecW_simple hA hC
            have hACr : ∀ X ∈ addVecW A C :: r, X.maxSz M' := fun X hX =>
              (List.mem_cons.mp hX).elim (fun h => h ▸ hAC) (hr X)
            have hSr : (sumVecsW r).maxSz B := maxSz_sumVecsW_le_sumBound hM'_ge1 (by omega) hr
            have hSs₁' : (sumVecsW s₁').maxSz B :=
              maxSz_sumVecsW_le_sumBound hM'_ge1 (by omega) (fun X hX => maxSz_mono (hs₁' X hX) hM_M')
            have hSs₂' : (sumVecsW s₂').maxSz B :=
              maxSz_sumVecsW_le_sumBound hM'_ge1 (by omega) (fun X hX => maxSz_mono (hs₂' X hX) hM_M')
            have hSs₁ : (sumVecsW (A :: s₁')).maxSz B :=
              maxSz_sumVecsW_le_sumBound hM'_ge1 (by simp; omega) (fun X hX => maxSz_mono (hs₁ X hX) hM_M')
            have hSs₂ : (sumVecsW (C :: s₂')).maxSz B :=
              maxSz_sumVecsW_le_sumBound hM'_ge1 (by simp; omega) (fun X hX => maxSz_mono (hs₂ X hX) hM_M')
            have hSACr : (sumVecsW (addVecW A C :: r)).maxSz B :=
              maxSz_sumVecsW_le_sumBound hM'_ge1 (by simp; omega) hACr
            have hSres : (sumVecsW ((List.zipWith addVecW s₁' s₂').reverseAux (addVecW A C :: r))).maxSz B := by
              refine maxSz_sumVecsW_le_sumBound hM'_ge1 ?_ ?_
              · rw [list_length_reverseAux, List.length_zipWith, List.length_cons]; omega
              · intro X hX
                refine (List.mem_reverseAux.mp hX).elim ?_ (hACr X)
                intro hzip
                obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hzip
                rw [List.length_zipWith] at hi
                rw [List.getElem_zipWith]
                exact maxSz_addVecW_simple (hs₁' _ (List.getElem_mem _)) (hs₂' _ (List.getElem_mem _))
            -- 1: expand `sumVecsW (A :: s₁')` and `sumVecsW (C :: s₂')`
            have hc1 : FVecEq Γ (sumVecsW (A :: s₁')) (addVecW A (sumVecsW s₁')) (1 * V) := by
              rw [Nat.one_mul]
              exact fveceq_mono (frege_sumVecsW_cons hM'_ge1 hΓM' A s₁' (maxSz_mono hA hM_M')
                (fun X hX => maxSz_mono (hs₁' X hX) hM_M'))
                (Nat.le_trans (sumStep_mono (by omega) (Nat.le_refl M')) hS_V)
            have hc2 : FVecEq Γ (sumVecsW (C :: s₂')) (addVecW C (sumVecsW s₂')) (1 * V) := by
              rw [Nat.one_mul]
              exact fveceq_mono (frege_sumVecsW_cons hM'_ge1 hΓM' C s₂' (maxSz_mono hC hM_M')
                (fun X hX => maxSz_mono (hs₂' X hX) hM_M'))
                (Nat.le_trans (sumStep_mono (by omega) (Nat.le_refl M')) hS_V)
            have hAB : A.maxSz B := maxSz_mono hA hM_B
            have hCB : C.maxSz B := maxSz_mono hC hM_B
            have hstep1a := frege_addVecW_cong_u (M := addSz W B) hΓB1
              (maxSz_mono hSs₁ hB1) (maxSz_addVecW_simple hAB hSs₁')
              (maxSz_mono hSs₂ hB1) (maxSz_addVecW_simple hCB hSs₂') hV_B1 hc1 hc2
            have hstep1 := frege_addVecW_cong_u (M := addSz W (addSz W B)) hΓB2
              (maxSz_mono hSr hB_B2) (maxSz_mono hSr hB_B2)
              (maxSz_mono (maxSz_addVecW_simple hSs₁ hSs₂) hB2)
              (maxSz_addVecW_simple (maxSz_addVecW_simple hAB hSs₁') (maxSz_addVecW_simple hCB hSs₂'))
              hV_B2 (fveceq_refl_u _ hΓB2 (maxSz_mono hSr hB_B2) hV_B2) hstep1a
            -- 2: `frege_addVecW_abel4`: `Sr + ((A + Ss₁') + (C + Ss₂')) = ((A + C) + Sr) + (Ss₁' + Ss₂')`
            have hstep2 := frege_addVecW_abel4 (M := B) hΓB hSr hAB hCB hSs₁' hSs₂' hV_B2
            -- 3: `(A + C) + Sr = sumVecsW (addVecW A C :: r)`
            have hc3 : FVecEq Γ (sumVecsW (addVecW A C :: r)) (addVecW (addVecW A C) (sumVecsW r)) (1 * V) := by
              rw [Nat.one_mul]
              exact fveceq_mono (frege_sumVecsW_cons hM'_ge1 hΓM' (addVecW A C) r hAC hr)
                (Nat.le_trans (sumStep_mono (by omega) (Nat.le_refl M')) hS_V)
            have hc3_sym := fveceq_symm_u (M := B) hΓB1 (maxSz_mono hSACr hB1)
              (maxSz_addVecW_simple (maxSz_mono hAC hM'_B) hSr) hV_B hc3
            have hstep3 := frege_addVecW_cong_u (M := addSz W B) hΓB1
              (maxSz_addVecW_simple (maxSz_mono hAC hM'_B) hSr) (maxSz_mono hSACr hB1)
              (maxSz_addVecW_simple hSs₁' hSs₂') (maxSz_addVecW_simple hSs₁' hSs₂') hV_B1
              hc3_sym (fveceq_refl_u _ hΓB1 (maxSz_addVecW_simple hSs₁' hSs₂') hV_B1)
            -- 4: IH
            have hih := ih s₂' (addVecW A C :: r) (by omega) (by simp; omega) hACr hs₁' hs₂'
            -- Chain steps 1, 2, 3, 4 at `addSz W (addSz W B)`:
            have hE0 : (addVecW (sumVecsW r) (addVecW (sumVecsW (A :: s₁')) (sumVecsW (C :: s₂')))).maxSz
                (addSz W (addSz W (addSz W B))) :=
              maxSz_mono (maxSz_addVecW_simple (maxSz_mono hSr hB1) (maxSz_addVecW_simple hSs₁ hSs₂)) (le_addSz W _).1
            have hE1 : (addVecW (sumVecsW r)
                (addVecW (addVecW A (sumVecsW s₁')) (addVecW C (sumVecsW s₂')))).maxSz
                (addSz W (addSz W (addSz W B))) :=
              maxSz_addVecW_simple (maxSz_mono hSr hB_B2)
                (maxSz_addVecW_simple (maxSz_addVecW_simple hAB hSs₁') (maxSz_addVecW_simple hCB hSs₂'))
            have hE2 : (addVecW (addVecW (addVecW A C) (sumVecsW r))
                (addVecW (sumVecsW s₁') (sumVecsW s₂'))).maxSz
                (addSz W (addSz W (addSz W B))) :=
              maxSz_mono (maxSz_addVecW_simple
                (maxSz_addVecW_simple (maxSz_mono hAC hM'_B) hSr)
                (maxSz_addVecW_simple hSs₁' hSs₂')) (le_addSz W _).1
            have hE3 : (addVecW (sumVecsW (addVecW A C :: r))
                (addVecW (sumVecsW s₁') (sumVecsW s₂'))).maxSz
                (addSz W (addSz W (addSz W B))) :=
              maxSz_mono (maxSz_addVecW_simple (maxSz_mono hSACr hB1)
                (maxSz_addVecW_simple hSs₁' hSs₂')) (le_addSz W _).1
            have hE4 : (sumVecsW ((List.zipWith addVecW s₁' s₂').reverseAux (addVecW A C :: r))).maxSz
                (addSz W (addSz W (addSz W B))) :=
              maxSz_mono hSres (Nat.le_trans hB_B2 (le_addSz W _).1)
            have c1 := fveceq_trans_u (M := addSz W (addSz W B)) hΓB3 hE0 hE1 hE2 hV_B2 hstep1 hstep2
            have c2 := fveceq_trans_u (M := addSz W (addSz W B)) hΓB3 hE0 hE2 hE3 hV_B2 c1 hstep3
            have c3 := fveceq_trans_u (M := addSz W (addSz W B)) hΓB3 hE0 hE3 hE4 hV_B2 c2 hih
            exact fveceq_mono c3 (Nat.mul_le_mul_right V (zipAdd_step_coeff_le W s₁'.length))
  -- Instantiate `aux` at `r = []` and connect to `sumVecsW (List.zipWith addVecW L₁ L₂)`.
  have hmain := aux L₁ L₂ [] hlen (by dsimp only [L, List.length_nil]; omega) (fun _ h => by cases h) hL₁ hL₂
  have hrev_eq : (List.zipWith addVecW L₁ L₂).reverseAux [] = (List.zipWith addVecW L₁ L₂).reverse := rfl
  rw [hrev_eq] at hmain
  have hzipM' : ∀ X ∈ List.zipWith addVecW L₁ L₂, X.maxSz M' := by
    intro X hX
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hX
    rw [List.length_zipWith] at hi
    rw [List.getElem_zipWith]
    exact maxSz_addVecW_simple (hL₁ _ (List.getElem_mem _)) (hL₂ _ (List.getElem_mem _))
  have hzipLen : (List.zipWith addVecW L₁ L₂).length = L := by rw [List.length_zipWith]; omega
  have hSL₁ : (sumVecsW L₁).maxSz B := maxSz_sumVecsW_le_sumBound hM'_ge1 (by omega) hM'L₁
  have hSL₂ : (sumVecsW L₂).maxSz B := maxSz_sumVecsW_le_sumBound hM'_ge1 (by omega) hM'L₂
  have hSzip : (sumVecsW (List.zipWith addVecW L₁ L₂)).maxSz B :=
    maxSz_sumVecsW_le_sumBound hM'_ge1 (by omega) hzipM'
  have hSzipR : (sumVecsW (List.zipWith addVecW L₁ L₂).reverse).maxSz B :=
    maxSz_sumVecsW_le_sumBound hM'_ge1 (by rw [List.length_reverse]; omega)
      (fun X hX => hzipM' X (List.mem_reverse.mp hX))
  have hSn : (sumVecsW []).maxSz B :=
    maxSz_sumVecsW_le_sumBound hM'_ge1 (by simp) (fun _ h => by cases h)
  have hZ : (zeroVec W).maxSz B := maxSz_mono (maxSz_zeroVec W) (by omega)
  have hrev_zip := frege_sumVecsW_rev hM'_ge1 hΓM' (List.zipWith addVecW L₁ L₂) hzipM'
  rw [hzipLen] at hrev_zip
  have hrev_u : FVecEq Γ (sumVecsW (List.zipWith addVecW L₁ L₂))
      (sumVecsW (List.zipWith addVecW L₁ L₂).reverse) ((L + 2) * (8 * W + 129) * V) := by
    refine fveceq_mono hrev_zip ?_
    dsimp only [sumMoveCost]
    have h1 : sumStep W L M' + vecStep W (addSz W B) ≤ V := by
      dsimp only [V]; exact Nat.add_le_add_left (vecStep_mono hB2) _
    have h2 : (8 * W + 128) * (sumStep W L M' + vecStep W (addSz W B)) + vecStep W (addSz W B) ≤
        (8 * W + 129) * V := by
      have ha : (8 * W + 128) * (sumStep W L M' + vecStep W (addSz W B)) ≤ (8 * W + 128) * V :=
        Nat.mul_le_mul_left _ h1
      have hb : (8 * W + 128) * V + V = (8 * W + 129) * V := by
        conv => lhs; rhs; rw [← Nat.one_mul V]
        rw [← Nat.add_mul]
      omega
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h2
  have hmain_sym := fveceq_symm_u (M := addSz W B) hΓB2
    (maxSz_addVecW_simple (maxSz_mono hSn hB1) (maxSz_addVecW_simple hSL₁ hSL₂))
    (maxSz_mono hSzipR hB_B2) hV_B1 hmain
  have hn0 : FVecEq Γ (sumVecsW []) (zeroVec W) (1 * V) := by
    rw [Nat.one_mul]; exact fveceq_mono (frege_sumVecsW_nil hM hΓ) hV_M
  have hstrip1 := frege_addVecW_cong_u (M := addSz W B) hΓB1
    (maxSz_mono hSn hB1) (maxSz_mono hZ hB1)
    (maxSz_addVecW_simple hSL₁ hSL₂) (maxSz_addVecW_simple hSL₁ hSL₂) hV_B1
    hn0 (fveceq_refl_u _ hΓB1 (maxSz_addVecW_simple hSL₁ hSL₂) hV_B1)
  have hstrip2 : FVecEq Γ (addVecW (zeroVec W) (addVecW (sumVecsW L₁) (sumVecsW L₂)))
      (addVecW (sumVecsW L₁) (sumVecsW L₂)) (1 * V) := by
    rw [Nat.one_mul]
    exact fveceq_mono (frege_addVecW_zeroL hΓB1 (maxSz_addVecW_simple hSL₁ hSL₂) (by omega)) hV_B1
  have c1 := fveceq_trans_u (M := addSz W B) hΓB2 (maxSz_mono hSzip hB_B2) (maxSz_mono hSzipR hB_B2)
    (maxSz_addVecW_simple (maxSz_mono hSn hB1) (maxSz_addVecW_simple hSL₁ hSL₂)) hV_B1 hrev_u hmain_sym
  have c2 := fveceq_trans_u (M := addSz W B) hΓB2 (maxSz_mono hSzip hB_B2)
    (maxSz_addVecW_simple (maxSz_mono hSn hB1) (maxSz_addVecW_simple hSL₁ hSL₂))
    (maxSz_addVecW_simple (maxSz_mono hZ hB1) (maxSz_addVecW_simple hSL₁ hSL₂)) hV_B1 c1 hstrip1
  have c3 := fveceq_trans_u (M := addSz W B) hΓB2 (maxSz_mono hSzip hB_B2)
    (maxSz_addVecW_simple (maxSz_mono hZ hB1) (maxSz_addVecW_simple hSL₁ hSL₂))
    (maxSz_mono (maxSz_addVecW_simple hSL₁ hSL₂) hB2) hV_B1 c2 hstrip2
  exact fveceq_mono c3 (Nat.mul_le_mul_right V (zipAdd_final_coeff_le W L))

/-! #### Closed-Formula Evaluation & Exact Semantics of `csa32W`, `sumVecsW`, `mulVecW`, `subVecW` -/

/-- Helper: every `BForm` has `bSize ≥ 1`. -/
private theorem bform_bSize_pos (φ : BForm) : 1 ≤ φ.bSize := by
  cases φ <;> dsimp only [BForm.bSize] <;> omega

/-- Helper: binary connective closure rule for `frege_eval_closed`. -/
private theorem frege_eval_closed_bin (op : BForm → BForm → BForm) (bop : Bool → Bool → Bool)
    (hop : ∀ ρ x y, (op x y).bEval ρ = bop (x.bEval ρ) (y.bEval ρ))
    (hsz : ∀ x y, (op x y).bSize ≤ x.bSize + y.bSize + 1)
    (hsub : ∀ σ x y, substBForm σ (op x y) = op (substBForm σ x) (substBForm σ y))
    (hvop : varsLt 2 (op (.var 0) (.var 1)))
    (φ ψ : BForm)
    (h1 : FProves (φ.iff (if φ.bEval (fun _ => false) then .top else .bot))
      (10 ^ 11 * φ.bSize ^ 2))
    (h2 : FProves (ψ.iff (if ψ.bEval (fun _ => false) then .top else .bot))
      (10 ^ 11 * ψ.bSize ^ 2)) :
    FProves ((op φ ψ).iff (if bop (φ.bEval (fun _ => false)) (ψ.bEval (fun _ => false)) then .top else .bot))
      (10 ^ 11 * (φ.bSize + ψ.bSize + 1) ^ 2) := by
  have hpos1 := bform_bSize_pos φ; have hpos2 := bform_bSize_pos ψ
  let σ : Nat → BForm := fun | 0 => φ | 1 => ψ | _ => .bot
  have hσ : ∀ i < 2, (σ i).bSize ≤ φ.bSize + ψ.bSize := fun i hi => by
    match i with
    | 0 => change φ.bSize ≤ φ.bSize + ψ.bSize; omega
    | 1 => change ψ.bSize ≤ φ.bSize + ψ.bSize; omega
    | _ + 2 => omega
  have hstep : ∀ (b1 b2 : Bool), φ.bEval (fun _ => false) = b1 → ψ.bEval (fun _ => false) = b2 →
      FProves ((op φ ψ).iff (if bop b1 b2 then .top else .bot))
        (10 ^ 11 * (φ.bSize + ψ.bSize + 1) ^ 2) := by
    intro b1 b2 hb1 hb2
    rw [hb1] at h1; rw [hb2] at h2
    let c1 : BForm := if b1 then .top else .bot
    let c2 : BForm := if b2 then .top else .bot
    let c12 : BForm := if bop b1 b2 then .top else .bot
    let T : BForm := .imp (BForm.iff (.var 0) c1)
      (.imp (BForm.iff (.var 1) c2) (BForm.iff (op (.var 0) (.var 1)) c12))
    have hTsz : T.bSize ≤ 80 := by
      have hop0 : (op (.var 0) (.var 1)).bSize ≤ 3 := by
        have := hsz (.var 0) (.var 1); dsimp only [BForm.bSize] at this; omega
      have hc1 : c1.bSize = 1 := by dsimp only [c1]; cases b1 <;> rfl
      have hc2 : c2.bSize = 1 := by dsimp only [c2]; cases b2 <;> rfl
      have hc12 : c12.bSize = 1 := by dsimp only [c12]; cases bop b1 b2 <;> rfl
      dsimp only [T, BForm.iff, BForm.bSize]; omega
    have hTvars : varsLt 2 T := by
      have hv : ∀ b : Bool, varsLt 2 (if b then BForm.top else BForm.bot) := fun b => by
        cases b <;> trivial
      refine ⟨⟨⟨(by omega : 0 < 2), hv b1⟩, ⟨hv b1, (by omega : 0 < 2)⟩⟩,
        ⟨⟨⟨(by omega : 1 < 2), hv b2⟩, ⟨hv b2, (by omega : 1 < 2)⟩⟩,
          ⟨⟨hvop, hv _⟩, ⟨hv _, hvop⟩⟩⟩⟩
    have hTtaut : ∀ v : Nat → Bool, T.bEval v = true := fun v => by
      dsimp only [T, c1, c2, c12]
      simp only [BForm.bEval, BForm.bEval_iff, hop]
      have hcb : ∀ b : Bool, (if b = true then BForm.top else BForm.bot).bEval v = b := fun b => by
        cases b <;> rfl
      rw [hcb b1, hcb b2, hcb (bop b1 b2)]
      cases v 0 <;> cases v 1 <;> cases b1 <;> cases b2 <;> cases bop _ _ <;> rfl
    have hsubT : substBForm σ T =
        .imp (φ.iff c1) (.imp (ψ.iff c2) ((op φ ψ).iff c12)) := by
      have hsc : ∀ b : Bool, substBForm σ (if b then BForm.top else BForm.bot) =
          if b then BForm.top else BForm.bot := fun b => by cases b <;> rfl
      dsimp only [T, BForm.iff, c1, c2, c12]
      simp only [substBForm, hsub, hsc, σ]
    have hcomb := fproves_of_small_taut 2 (φ.bSize + ψ.bSize) σ T (by decide) hTsz hσ hTvars hTtaut
    rw [hsubT] at hcomb
    have hmp := fproves_mp (fproves_mp hcomb h1) h2
    have hsz1 : (φ.iff c1).bSize ≤ 2 * φ.bSize + 10 := by
      have hc1 : c1.bSize = 1 := by dsimp only [c1]; cases b1 <;> rfl
      dsimp only [BForm.iff, BForm.bSize]; omega
    have hsz2 : (ψ.iff c2).bSize ≤ 2 * ψ.bSize + 10 := by
      have hc2 : c2.bSize = 1 := by dsimp only [c2]; cases b2 <;> rfl
      dsimp only [BForm.iff, BForm.bSize]; omega
    have hsz12 : ((op φ ψ).iff c12).bSize ≤ 2 * (φ.bSize + ψ.bSize) + 12 := by
      have hc12 : c12.bSize = 1 := by dsimp only [c12]; cases bop b1 b2 <;> rfl
      have := hsz φ ψ
      dsimp only [BForm.iff, BForm.bSize]; omega
    have hsq : φ.bSize ^ 2 + ψ.bSize ^ 2 + (φ.bSize + ψ.bSize + 1) ≤ (φ.bSize + ψ.bSize + 1) ^ 2 := by
      have aux : ∀ a b : Nat, a ^ 2 + b ^ 2 + (a + b + 1) ≤ (a + b + 1) ^ 2 := fun a b => by
        rw [Nat.pow_two, Nat.pow_two, Nat.pow_two]
        have : (a + b + 1) * (a + b + 1) = a * a + b * b + 2 * (a * b) + 2 * a + 2 * b + 1 := by
          rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
            Nat.one_mul, Nat.mul_one, Nat.mul_one, Nat.mul_comm b a]
          omega
        omega
      exact aux φ.bSize ψ.bSize
    refine hmp.mono ?_
    dsimp only [BForm.bSize]
    have h1' : 10 ^ 10 * (φ.bSize + ψ.bSize + 1) +
        (ψ.iff c2).bSize + ((op φ ψ).iff c12).bSize + 1 + ((op φ ψ).iff c12).bSize ≤
        10 ^ 11 * (φ.bSize + ψ.bSize + 1) := by omega
    have h2' : 10 ^ 11 * (φ.bSize ^ 2 + ψ.bSize ^ 2 + (φ.bSize + ψ.bSize + 1)) ≤
        10 ^ 11 * (φ.bSize + ψ.bSize + 1) ^ 2 := Nat.mul_le_mul_left _ hsq
    rw [Nat.mul_add, Nat.mul_add] at h2'
    omega
  exact hstep _ _ rfl rfl

/-- Constructive evaluation of any variable-free (`varsLt 0`) `BForm` inside Frege:
`⊢ φ ↔ (if φ.bEval (fun _ => false) then ⊤ else ⊥)` in size `≤ 10 ^ 11 * φ.bSize ^ 2`. -/
theorem frege_eval_closed : ∀ (φ : BForm), varsLt 0 φ →
    FProves (φ.iff (if φ.bEval (fun _ => false) then .top else .bot)) (10 ^ 11 * φ.bSize ^ 2)
  | .var _, h => False.elim (Nat.not_lt_zero _ h)
  | .top, _ => by
      dsimp only [BForm.bEval, BForm.bSize]
      refine (fproves_of_small_taut 0 1 (fun _ => .bot) (BForm.iff .top .top) (by decide) (by decide)
        (fun _ hi => by omega) (varsLt_of_bool _ (by decide)) (fun _ => rfl)).mono ?_
      decide
  | .bot, _ => by
      dsimp only [BForm.bEval, BForm.bSize]
      refine (fproves_of_small_taut 0 1 (fun _ => .bot) (BForm.iff .bot .bot) (by decide) (by decide)
        (fun _ hi => by omega) (varsLt_of_bool _ (by decide)) (fun _ => rfl)).mono ?_
      decide
  | .neg φ, h => by
      have ih := frege_eval_closed φ h
      have hpos := bform_bSize_pos φ
      have hsq : φ.bSize ^ 2 + (φ.bSize + 1) ≤ (φ.bSize + 1) ^ 2 := by
        rw [Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      have h2' : 10 ^ 11 * φ.bSize ^ 2 + 10 ^ 11 * (φ.bSize + 1) ≤ 10 ^ 11 * (φ.bSize + 1) ^ 2 := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hsq
      rcases Bool.eq_false_or_eq_true (φ.bEval (fun _ => false)) with hbe | hbe
      · rw [hbe] at ih
        have heval : (BForm.neg φ).bEval (fun _ => false) = false := by
          dsimp only [BForm.bEval]; rw [hbe]; rfl
        rw [heval]
        have hstep := fproves_of_small_taut 1 φ.bSize (fun _ => φ)
          (.imp (BForm.iff (.var 0) .top) (BForm.iff (.neg (.var 0)) .bot)) (by decide) (by decide)
          (fun _ _ => Nat.le_refl _) (varsLt_of_bool _ (by decide))
          (fun v => by simp only [BForm.bEval, BForm.bEval_iff]; cases v 0 <;> rfl)
        change FProves (.imp (φ.iff .top) ((BForm.neg φ).iff .bot)) _ at hstep
        refine (fproves_mp hstep ih).mono ?_
        dsimp only [BForm.iff, BForm.bSize]; omega
      · rw [hbe] at ih
        have heval : (BForm.neg φ).bEval (fun _ => false) = true := by
          dsimp only [BForm.bEval]; rw [hbe]; rfl
        rw [heval]
        have hstep := fproves_of_small_taut 1 φ.bSize (fun _ => φ)
          (.imp (BForm.iff (.var 0) .bot) (BForm.iff (.neg (.var 0)) .top)) (by decide) (by decide)
          (fun _ _ => Nat.le_refl _) (varsLt_of_bool _ (by decide))
          (fun v => by simp only [BForm.bEval, BForm.bEval_iff]; cases v 0 <;> rfl)
        change FProves (.imp (φ.iff .bot) ((BForm.neg φ).iff .top)) _ at hstep
        refine (fproves_mp hstep ih).mono ?_
        dsimp only [BForm.iff, BForm.bSize]; omega
  | .and φ ψ, ⟨h1, h2⟩ =>
      frege_eval_closed_bin BForm.and (· && ·) (fun _ _ _ => rfl) (fun _ _ => Nat.le_refl _)
        (fun _ _ _ => rfl) ⟨(by omega : 0 < 2), (by omega : 1 < 2)⟩ φ ψ
        (frege_eval_closed φ h1) (frege_eval_closed ψ h2)
  | .or φ ψ, ⟨h1, h2⟩ =>
      frege_eval_closed_bin BForm.or (· || ·) (fun _ _ _ => rfl) (fun _ _ => Nat.le_refl _)
        (fun _ _ _ => rfl) ⟨(by omega : 0 < 2), (by omega : 1 < 2)⟩ φ ψ
        (frege_eval_closed φ h1) (frege_eval_closed ψ h2)
  | .imp φ ψ, ⟨h1, h2⟩ =>
      frege_eval_closed_bin BForm.imp (fun a b => !a || b) (fun _ _ _ => rfl) (fun _ _ => Nat.le_refl _)
        (fun _ _ _ => rfl) ⟨(by omega : 0 < 2), (by omega : 1 < 2)⟩ φ ψ
        (frege_eval_closed φ h1) (frege_eval_closed ψ h2)

/-- Maximum bit-formula size of a `W`-bit vector (at least `1`). -/
def bvecMaxSz {W : Nat} (A : BVec W) : Nat :=
  (List.finRange W).foldl (fun acc j => max acc (A j).bSize) 1

/-- Every bit of `A` has `bSize ≤ bvecMaxSz A`. -/
theorem bvec_maxSz_self {W : Nat} (A : BVec W) : A.maxSz (bvecMaxSz A) := by
  have hfold : ∀ (l : List (Fin W)) (acc : Nat),
      (acc ≤ l.foldl (fun a j => max a (A j).bSize) acc) ∧
      (∀ j ∈ l, (A j).bSize ≤ l.foldl (fun a k => max a (A k).bSize) acc) := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
    | cons x xs ih =>
        intro acc
        obtain ⟨h1, h2⟩ := ih (max acc (A x).bSize)
        refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun j hj => ?_⟩
        rcases List.mem_cons.mp hj with rfl | hj'
        · exact Nat.le_trans (Nat.le_max_right _ _) h1
        · exact h2 j hj'
  intro j
  exact (hfold (List.finRange W) 1).2 j (List.mem_finRange j)

/-- `1 ≤ bvecMaxSz A`. -/
theorem one_le_bvecMaxSz {W : Nat} (A : BVec W) : 1 ≤ bvecMaxSz A := by
  have hfold : ∀ (l : List (Fin W)) (acc : Nat),
      acc ≤ l.foldl (fun a j => max a (A j).bSize) acc := by
    intro l
    induction l with
    | nil => intro acc; exact Nat.le_refl _
    | cons x xs ih => intro acc; exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
  exact hfold (List.finRange W) 1

/-- Soundness extraction: `FVecEq Γ A B S` implies `A.val ρ = B.val ρ` whenever `Γ.bEval ρ = true`. -/
theorem val_eq_of_fveceq {W S : Nat} {Γ : BForm} {A B : BVec W}
    (heq : FVecEq Γ A B S) (ρ : Nat → Bool) (hΓ : Γ.bEval ρ = true) :
    A.val ρ = B.val ρ := by
  have hbit : ∀ j : Fin W, (A j).bEval ρ = (B j).bEval ρ := by
    intro j
    obtain ⟨π, _⟩ := heq j
    have ht := dagFrege_sound π ρ
    simp only [BForm.bEval, BForm.bEval_iff, hΓ, Bool.not_true, Bool.false_or] at ht
    exact beq_iff_eq.mp ht
  have aux : ∀ k ≤ W, bvecValAux ρ A k = bvecValAux ρ B k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ r ih =>
        dsimp only [bvecValAux]
        have hlt : r < W := by omega
        simp only [hlt, ↓reduceDIte]
        rw [ih (by omega), hbit ⟨r, hlt⟩]
  exact aux W (Nat.le_refl W)

/-- Closed-vector evaluation in Frege: any `BVec W` with `varsLt 0` bits equals
`constVec W (A.val (fun _ => false))`. -/
theorem frege_vec_closed {W M : Nat} {Γ : BForm} {A : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hcl : ∀ j : Fin W, varsLt 0 (A j)) :
    FVecEq Γ A (constVec W (A.val (fun _ => false))) (10 ^ 12 * (M ^ 2 + 1)) := by
  intro j
  have hcl_j := frege_eval_closed (A j) (hcl j)
  have hbit : (A.val (fun _ => false)).testBit j.val = (A j).bEval (fun _ => false) := by
    have aux : ∀ (k : Nat) (hk : k ≤ W),
        (bvecValAux (fun _ => false) A k).testBit j.val =
          if j.val < k then (A j).bEval (fun _ => false) else false := by
      intro k hk
      induction k with
      | zero => simp [bvecValAux]
      | succ r ih =>
          have hltW : r < W := by omega
          dsimp only [bvecValAux]
          simp only [hltW, ↓reduceDIte]
          have hprev : bvecValAux (fun _ => false) A r < 2 ^ r := bvecValAux_lt _ A r
          cases hb : (A ⟨r, hltW⟩).bEval (fun _ => false)
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            rw [ih (by omega)]
            if hjr : j.val < r then
              have h1 : j.val < r + 1 := by omega
              simp only [hjr, h1, ↓reduceIte]
            else if hjr' : j.val = r then
              have h1 : j.val < r + 1 := by omega
              simp only [hjr, h1, ↓reduceIte]
              have hfin : j = ⟨r, hltW⟩ := Fin.ext hjr'
              rw [hfin, hb]
            else
              have h1 : ¬(j.val < r + 1) := by omega
              simp only [hjr, h1, ↓reduceIte]
          · simp only [↓reduceIte]
            rw [Nat.testBit_eq_decide_div_mod_eq]
            if hjr : j.val < r then
              have h1 : j.val < r + 1 := by omega
              simp only [h1, ↓reduceIte]
              have hpow : 2 ^ r = 2 ^ j.val * 2 ^ (r - j.val) := by
                rw [← Nat.pow_add]; congr 1; omega
              have hge1 : 1 ≤ r - j.val := by omega
              have heven : 2 ^ (r - j.val) = 2 * 2 ^ (r - j.val - 1) := by
                conv => lhs; rw [show r - j.val = (r - j.val - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
              have hdiv : (bvecValAux (fun _ => false) A r + 2 ^ r) / 2 ^ j.val =
                  bvecValAux (fun _ => false) A r / 2 ^ j.val + 2 * 2 ^ (r - j.val - 1) := by
                rw [hpow, heven, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j.val)]
              rw [hdiv, Nat.add_mul_mod_self_left, ← Nat.testBit_eq_decide_div_mod_eq, ih (by omega)]
              simp only [hjr, ↓reduceIte]
            else if hjr' : j.val = r then
              have h1 : j.val < r + 1 := by omega
              simp only [h1, ↓reduceIte]
              rw [hjr', Nat.add_div_right _ (Nat.two_pow_pos r), Nat.div_eq_of_lt hprev]
              have hfin : j = ⟨r, hltW⟩ := Fin.ext hjr'
              rw [hfin, hb]; rfl
            else
              have h1 : ¬(j.val < r + 1) := by omega
              simp only [h1, ↓reduceIte]
              have hlt2 : bvecValAux (fun _ => false) A r + 2 ^ r < 2 ^ j.val := by
                have h2 : 2 ^ (r + 1) ≤ 2 ^ j.val := Nat.pow_le_pow_right (by omega) (by omega)
                rw [Nat.pow_succ] at h2; omega
              rw [Nat.div_eq_of_lt hlt2]; rfl
    have h := aux W (Nat.le_refl W)
    simp only [j.isLt, ↓reduceIte] at h
    exact h
  dsimp only [constVec]
  rw [hbit]
  refine (fderives_weaken Γ hcl_j).mono ?_
  have haj := hA j
  have hsq : (A j).bSize ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left haj 2
  have hle : M ≤ M ^ 2 + 1 := by
    rw [Nat.pow_two]; cases M with | zero => omega | succ k =>
      have : k + 1 ≤ (k + 1) * (k + 1) := Nat.le_mul_of_pos_right _ (by omega); omega
  have hc : (if (A j).bEval (fun _ => false) = true then BForm.top else BForm.bot).bSize = 1 := by
    cases (A j).bEval (fun _ => false) <;> rfl
  dsimp only [BForm.iff, BForm.bSize] at ⊢
  omega

/-- Semantic value of `sumVecsW L` modulo `2 ^ W`. -/
theorem val_sumVecsW {W : Nat} (ρ : Nat → Bool) :
    ∀ L : List (BVec W), (sumVecsW L).val ρ = (L.map (fun X => X.val ρ)).sum % 2 ^ W
  | [] => by
      have heq := val_eq_of_fveceq (frege_sumVecsW_nil (W := W) (M := 1) (Γ := .top) (by omega)
        (by dsimp only [BForm.bSize]; omega)) ρ rfl
      rw [heq, val_zeroVec]; simp
  | A :: rest => by
      let M := max (bvecMaxSz A) (rest.foldl (fun a X => max a (bvecMaxSz X)) 1)
      have hM : 1 ≤ M := Nat.le_trans (one_le_bvecMaxSz A) (Nat.le_max_left _ _)
      have hA : A.maxSz M := maxSz_mono (bvec_maxSz_self A) (Nat.le_max_left _ _)
      have hrest : ∀ X ∈ rest, X.maxSz M := by
        have hf : ∀ (l : List (BVec W)) (acc : Nat),
            (acc ≤ l.foldl (fun a X => max a (bvecMaxSz X)) acc) ∧
            (∀ X ∈ l, bvecMaxSz X ≤ l.foldl (fun a Y => max a (bvecMaxSz Y)) acc) := by
          intro l; induction l with
          | nil => intro acc; exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
          | cons y ys ih =>
              intro acc; obtain ⟨h1, h2⟩ := ih (max acc (bvecMaxSz y))
              refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun X hX => ?_⟩
              rcases List.mem_cons.mp hX with rfl | hX'
              · exact Nat.le_trans (Nat.le_max_right _ _) h1
              · exact h2 X hX'
        intro X hX
        exact maxSz_mono (bvec_maxSz_self X) (Nat.le_trans ((hf rest 1).2 X hX) (Nat.le_max_right _ _))
      have heq := val_eq_of_fveceq (frege_sumVecsW_cons (Γ := .top) hM
        (by dsimp only [BForm.bSize]; omega) A rest hA hrest) ρ rfl
      rw [heq, val_addVecW, val_sumVecsW ρ rest]
      simp only [List.map_cons, List.sum_cons, Nat.add_mod_mod]

/-- Semantic value of `shiftLVec A s` modulo `2 ^ W`. -/
theorem val_shiftLVec {W : Nat} (ρ : Nat → Bool) (A : BVec W) (s : Nat) :
    (shiftLVec A s).val ρ = (A.val ρ * 2 ^ s) % 2 ^ W := by
  have aux : ∀ (k : Nat) (hk : k ≤ W),
      bvecValAux ρ (shiftLVec A s) k =
        if k ≤ s then 0 else bvecValAux ρ A (k - s) * 2 ^ s := by
    intro k hk
    induction k with
    | zero => simp [bvecValAux]
    | succ r ih =>
        have hltW : r < W := by omega
        dsimp only [bvecValAux]
        simp only [hltW, ↓reduceDIte]
        rw [ih (by omega)]
        if hrs : r + 1 ≤ s then
          have h1 : r ≤ s := by omega
          have h2 : ¬(s ≤ r) := by omega
          simp only [hrs, h1, ↓reduceIte, shiftLVec, h2, ↓reduceDIte, BForm.bEval,
            Bool.false_eq_true, Nat.add_zero]
        else
          have hge : s ≤ r := by omega
          simp only [hrs, ↓reduceIte, shiftLVec, hge, ↓reduceDIte]
          have hsub : r + 1 - s = (r - s) + 1 := by omega
          have hlt2 : r - s < W := by omega
          rw [hsub]
          dsimp only [bvecValAux]
          simp only [hlt2, ↓reduceDIte]
          if hr_eq : r ≤ s then
            have hrs_eq : r = s := by omega
            have h0 : r - s = 0 := by omega
            simp only [hr_eq, ↓reduceIte, h0, bvecValAux, Nat.zero_add]
            cases (A ⟨0, by omega⟩).bEval ρ
            · simp
            · simp only [↓reduceIte, Nat.pow_zero, Nat.one_mul, hrs_eq]
          else
            simp only [hr_eq, ↓reduceIte, Nat.add_mul]
            congr 1
            cases (A ⟨r - s, hlt2⟩).bEval ρ
            · simp
            · simp only [↓reduceIte, ← Nat.pow_add]; congr 1; omega
  have hW := aux W (Nat.le_refl W)
  dsimp only [BVec.val]
  rw [hW]
  if hWs : W ≤ s then
    simp only [hWs, ↓reduceIte]
    have hpow : 2 ^ s = 2 ^ W * 2 ^ (s - W) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hpow, ← Nat.mul_assoc, Nat.mul_comm (bvecValAux ρ A W) (2 ^ W), Nat.mul_assoc, Nat.mul_mod_right]
  else
    simp only [hWs, ↓reduceIte]
    have hsplit : ∀ k ≤ W, W - s ≤ k → ∃ q, bvecValAux ρ A k = bvecValAux ρ A (W - s) + 2 ^ (W - s) * q := by
      intro k hk hge
      induction k with
      | zero => have h0 : W - s = 0 := by omega
                rw [h0]; exact ⟨0, by simp⟩
      | succ r ih =>
          if hEq : W - s = r + 1 then
            rw [hEq]; exact ⟨0, by simp⟩
          else
            obtain ⟨q, hq⟩ := ih (by omega) (by omega)
            have hltW : r < W := by omega
            dsimp only [bvecValAux]
            simp only [hltW, ↓reduceDIte]
            rw [hq]
            have hpow : 2 ^ r = 2 ^ (W - s) * 2 ^ (r - (W - s)) := by
              rw [← Nat.pow_add]; congr 1; omega
            cases (A ⟨r, hltW⟩).bEval ρ
            · exact ⟨q, by simp⟩
            · refine ⟨q + 2 ^ (r - (W - s)), ?_⟩
              simp only [↓reduceIte, hpow, Nat.mul_add, Nat.add_assoc]
    obtain ⟨q, hq⟩ := hsplit W (Nat.le_refl W) (by omega)
    conv => rhs; rw [hq]
    rw [Nat.add_mul, Nat.mul_right_comm (2 ^ (W - s)) q (2 ^ s), ← Nat.pow_add,
      show W - s + s = W by omega, Nat.mul_comm (2 ^ W), Nat.add_mul_mod_self_right]
    have hlt : bvecValAux ρ A (W - s) * 2 ^ s < 2 ^ W := by
      have h1 := bvecValAux_lt ρ A (W - s)
      have h2 : 2 ^ (W - s) * 2 ^ s = 2 ^ W := by rw [← Nat.pow_add]; congr 1; omega
      have := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos s)
      omega
    exact (Nat.mod_eq_of_lt hlt).symm

/-- Semantic value of `mulRowW A B j`: `(if B j then A.val * 2 ^ j else 0) % 2 ^ W`. -/
theorem val_mulRowW {W : Nat} (ρ : Nat → Bool) (A B : BVec W) (j : Fin W) :
    (mulRowW A B j).val ρ = (if (B j).bEval ρ then A.val ρ * 2 ^ j.val else 0) % 2 ^ W := by
  cases hb : (B j).bEval ρ
  · have hz : ∀ k ≤ W, bvecValAux ρ (mulRowW A B j) k = 0 := by
      intro k hk; induction k with
      | zero => rfl
      | succ r ih =>
          have hltW : r < W := by omega
          dsimp only [bvecValAux, mulRowW]
          simp only [hltW, ↓reduceDIte]
          rw [ih (by omega)]
          split <;> simp [BForm.bEval, hb]
    dsimp only [BVec.val]; rw [hz W (Nat.le_refl W)]; simp
  · have hs : ∀ k ≤ W, bvecValAux ρ (mulRowW A B j) k = bvecValAux ρ (shiftLVec A j.val) k := by
      intro k hk; induction k with
      | zero => rfl
      | succ r ih =>
          have hltW : r < W := by omega
          dsimp only [bvecValAux, mulRowW, shiftLVec]
          simp only [hltW, ↓reduceDIte]
          rw [ih (by omega)]
          split <;> simp [BForm.bEval, hb]
    dsimp only [BVec.val]; rw [hs W (Nat.le_refl W)]; exact val_shiftLVec ρ A j.val

/-- Semantic value of `mulVecW A B`: `(A.val ρ * B.val ρ) % 2 ^ W`. -/
theorem val_mulVecW {W : Nat} (ρ : Nat → Bool) (A B : BVec W) :
    (mulVecW A B).val ρ = (A.val ρ * B.val ρ) % 2 ^ W := by
  dsimp only [mulVecW, mulRowsW]
  rw [val_sumVecsW]
  have hsum : ∀ (k : Nat) (hk : k ≤ W),
      (((List.finRange W).take k).map (fun j => (mulRowW A B j).val ρ)).sum % 2 ^ W =
        (A.val ρ * bvecValAux ρ B k) % 2 ^ W := by
    intro k hk
    induction k with
    | zero => simp [bvecValAux]
    | succ r ih =>
        have hltW : r < W := by omega
        have htake : (List.finRange W).take (r + 1) = (List.finRange W).take r ++ [⟨r, hltW⟩] := by
          have hlen : r < (List.finRange W).length := by simp [hltW]
          rw [List.take_succ_eq_append_getElem hlen]; simp
        rw [htake, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          Nat.add_mod, ih (by omega), val_mulRowW]
        dsimp only [bvecValAux]
        simp only [hltW, ↓reduceDIte]
        cases (B ⟨r, hltW⟩).bEval ρ
        · simp
        · simp only [↓reduceIte, Nat.mul_add, Nat.mod_add_mod, Nat.add_mod_mod]
  have h := hsum W (Nat.le_refl W)
  have htakeW : (List.finRange W).take W = List.finRange W := List.take_of_length_le (by simp)
  rw [htakeW] at h
  rw [List.map_map]; exact h

/-! #### `shiftLVec` and `mulVecW` Ring Laws in Polynomial-Size Frege -/

/-- Helper: `10 ^ 12 * (M + 1) + k ≤ ruleCost7 M` whenever `k ≤ 10 ^ 12 * (M + 1)`. -/
private theorem ruleCost7_ge_step' {M k : Nat} (hk : k ≤ 10 ^ 12 * (M + 1)) :
    10 ^ 12 * (M + 1) + k ≤ ruleCost7 M := by
  dsimp only [ruleCost7]; omega

/-- `shiftLVec` preserves `FVecEq` with zero overhead. -/
theorem frege_shiftLVec_cong {W M S : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (h1 : FVecEq Γ A B S) (s : Nat) :
    FVecEq Γ (shiftLVec A s) (shiftLVec B s) (S + ruleCost M) := by
  intro j
  dsimp only [shiftLVec]
  if h : s ≤ j.val then
    simp only [h, ↓reduceDIte]
    exact (h1 ⟨j.val - s, by omega⟩).mono (by omega)
  else
    simp only [h, ↓reduceDIte]
    exact (fderives_iff_refl Γ .bot).mono (by dsimp only [BForm.bSize, ruleCost]; omega)

/-- `shiftLVec (zeroVec W) s = zeroVec W` in Frege. -/
theorem frege_shiftLVec_zero {W M : Nat} {Γ : BForm} (hΓ : Γ.bSize ≤ M) (s : Nat) :
    FVecEq Γ (shiftLVec (zeroVec W) s) (zeroVec W) (ruleCost M) := by
  intro j
  dsimp only [shiftLVec, zeroVec]
  split <;> exact (fderives_iff_refl Γ .bot).mono (by dsimp only [BForm.bSize, ruleCost]; omega)

/-- `shiftLVec (shiftLVec A s₁) s₂ = shiftLVec A (s₁ + s₂)` in Frege. -/
theorem frege_shiftLVec_shiftLVec {W M : Nat} {Γ : BForm} {A : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (s₁ s₂ : Nat) :
    FVecEq Γ (shiftLVec (shiftLVec A s₁) s₂) (shiftLVec A (s₁ + s₂)) (ruleCost M) := by
  intro j
  dsimp only [shiftLVec]
  if h2 : s₂ ≤ j.val then
    simp only [h2, ↓reduceDIte]
    if h1 : s₁ ≤ j.val - s₂ then
      have h12 : s₁ + s₂ ≤ j.val := by omega
      simp only [h1, h12, ↓reduceDIte]
      have hsub : j.val - s₂ - s₁ = j.val - (s₁ + s₂) := by omega
      have hfin : (⟨j.val - s₂ - s₁, by omega⟩ : Fin W) = ⟨j.val - (s₁ + s₂), by omega⟩ :=
        Fin.ext hsub
      rw [hfin]
      exact (fderives_iff_refl Γ (A ⟨j.val - (s₁ + s₂), by omega⟩)).mono
        (by have := hA ⟨j.val - (s₁ + s₂), by omega⟩; dsimp only [ruleCost]; omega)
    else
      have h12 : ¬(s₁ + s₂ ≤ j.val) := by omega
      simp only [h1, h12, ↓reduceDIte]
      exact (fderives_iff_refl Γ .bot).mono (by dsimp only [BForm.bSize, ruleCost]; omega)
  else
    have h12 : ¬(s₁ + s₂ ≤ j.val) := by omega
    simp only [h2, h12, ↓reduceDIte]
    exact (fderives_iff_refl Γ .bot).mono (by dsimp only [BForm.bSize, ruleCost]; omega)

/-- `shiftLVec` distributes over `addVecW` in Frege:
`Γ ⊢ shiftLVec (addVecW A B) s = addVecW (shiftLVec A s) (shiftLVec B s)`. -/
theorem frege_shiftLVec_add {W M : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hM : 1 ≤ M) (s : Nat) :
    FVecEq Γ (shiftLVec (addVecW A B) s) (addVecW (shiftLVec A s) (shiftLVec B s))
      (vecStep W M) := by
  have hAs : (shiftLVec A s).maxSz M := maxSz_shiftLVec hA hM s
  have hBs : (shiftLVec B s).maxSz M := maxSz_shiftLVec hB hM s
  let Mc := carryBound W M
  have hMc_ge : M ≤ Mc := by dsimp only [Mc, carryBound]; omega
  have hcb : ∀ j : Nat, j ≤ W →
      FDerives Γ ((carryBit (shiftLVec A s) (shiftLVec B s) j).iff
        (if s ≤ j then carryBit A B (j - s) else .bot))
        ((j + 1) * ruleCost7 Mc) := by
    intro j hj
    induction j with
    | zero =>
        dsimp only [carryBit]
        if hs : s ≤ 0 then
          have h0 : 0 - s = 0 := by omega
          simp only [hs, h0, ↓reduceIte, carryBit]
          exact (fderives_iff_refl Γ .bot).mono (by dsimp only [BForm.bSize, ruleCost7]; omega)
        else
          simp only [hs, ↓reduceIte]
          exact (fderives_iff_refl Γ .bot).mono (by dsimp only [BForm.bSize, ruleCost7]; omega)
    | succ r ih =>
        have hrW : r < W := by omega
        have hih := ih (by omega)
        dsimp only [carryBit]
        simp only [hrW, ↓reduceDIte]
        if hs : s ≤ r then
          have hs1 : s ≤ r + 1 := by omega
          have hsub : r + 1 - s = (r - s) + 1 := by omega
          have hrsW : r - s < W := by omega
          simp only [hs, hs1, hsub, ↓reduceIte] at hih ⊢
          dsimp only [carryBit]
          simp only [hrsW, ↓reduceDIte, shiftLVec, hs]
          have hc1 : (carryBit (shiftLVec A s) (shiftLVec B s) r).bSize ≤ Mc :=
            Nat.le_trans (bSize_carryBit_le hAs hBs r) (by
              dsimp only [Mc, carryBound]
              have := Nat.mul_le_mul_right (4 * M + 5) (Nat.le_of_lt hrW); omega)
          have hc2 : (carryBit A B (r - s)).bSize ≤ Mc :=
            Nat.le_trans (bSize_carryBit_le hA hB (r - s)) (by
              dsimp only [Mc, carryBound]
              have := Nat.mul_le_mul_right (4 * M + 5) (by omega : r - s ≤ W); omega)
          have ha : (A ⟨r - s, hrsW⟩).bSize ≤ Mc := Nat.le_trans (hA ⟨r - s, hrsW⟩) hMc_ge
          have hb : (B ⟨r - s, hrsW⟩).bSize ≤ Mc := Nat.le_trans (hB ⟨r - s, hrsW⟩) hMc_ge
          let σ : Nat → BForm := fun
            | 0 => A ⟨r - s, hrsW⟩ | 1 => B ⟨r - s, hrsW⟩
            | 2 => carryBit (shiftLVec A s) (shiftLVec B s) r
            | 3 => carryBit A B (r - s) | _ => .bot
          let T : BForm := .imp (BForm.iff (.var 2) (.var 3))
            (BForm.iff (carryStep (.var 0) (.var 1) (.var 2)) (carryStep (.var 0) (.var 1) (.var 3)))
          have ht : FProves (.imp (BForm.iff (carryBit (shiftLVec A s) (shiftLVec B s) r)
                (carryBit A B (r - s)))
              (BForm.iff (carryStep (A ⟨r - s, hrsW⟩) (B ⟨r - s, hrsW⟩)
                (carryBit (shiftLVec A s) (shiftLVec B s) r))
                (carryStep (A ⟨r - s, hrsW⟩) (B ⟨r - s, hrsW⟩) (carryBit A B (r - s)))))
              (10 ^ 12 * (Mc + 1)) :=
            fproves_of_taut7 4 Mc σ T (by decide) (by decide)
              (fun i hi => by
                match i with
                | 0 => exact ha | 1 => exact hb | 2 => exact hc1 | 3 => exact hc2
                | _ + 4 => omega)
              (varsLt_of_bool T (by decide))
              (fun v => by
                simp only [T, carryStep, BForm.bEval, BForm.bEval_iff]
                cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> rfl)
          have hmp := fderives_mp (fderives_weaken Γ ht) hih
          refine hmp.mono ?_
          have hcs1 : (carryStep (A ⟨r - s, hrsW⟩) (B ⟨r - s, hrsW⟩)
              (carryBit (shiftLVec A s) (shiftLVec B s) r)).bSize ≤ 5 * Mc + 6 := by
            dsimp only [carryStep, BForm.bSize]; omega
          have hcs2 : (carryStep (A ⟨r - s, hrsW⟩) (B ⟨r - s, hrsW⟩)
              (carryBit A B (r - s))).bSize ≤ 5 * Mc + 6 := by
            dsimp only [carryStep, BForm.bSize]; omega
          have hlin : 10 * Γ.bSize +
              10 * (BForm.iff (carryBit (shiftLVec A s) (shiftLVec B s) r) (carryBit A B (r - s))).bSize +
              10 * (BForm.iff (carryStep (A ⟨r - s, hrsW⟩) (B ⟨r - s, hrsW⟩)
                (carryBit (shiftLVec A s) (shiftLVec B s) r))
                (carryStep (A ⟨r - s, hrsW⟩) (B ⟨r - s, hrsW⟩) (carryBit A B (r - s)))).bSize + 20 ≤
              10 ^ 12 * (Mc + 1) := by dsimp only [BForm.iff, BForm.bSize]; omega
          have hrc7 := ruleCost7_ge_step' hlin
          have hstep : (r + 1) * ruleCost7 Mc + ruleCost7 Mc = (r + 1 + 1) * ruleCost7 Mc := by
            rw [Nat.add_mul (r + 1) 1, Nat.one_mul]
          dsimp only [BForm.bSize]; omega
        else
          simp only [hs, ↓reduceIte] at hih
          have hEq : (if s ≤ r + 1 then carryBit A B (r + 1 - s) else .bot) = .bot := by
            if hs1 : s ≤ r + 1 then
              have h0 : r + 1 - s = 0 := by omega
              simp only [hs1, h0, ↓reduceIte, carryBit]
            else simp only [hs1, ↓reduceIte]
          rw [hEq]
          dsimp only [shiftLVec]
          simp only [hs, ↓reduceDIte]
          have hc1 : (carryBit (shiftLVec A s) (shiftLVec B s) r).bSize ≤ Mc :=
            Nat.le_trans (bSize_carryBit_le hAs hBs r) (by
              dsimp only [Mc, carryBound]
              have := Nat.mul_le_mul_right (4 * M + 5) (Nat.le_of_lt hrW); omega)
          let σ : Nat → BForm := fun | 0 => carryBit (shiftLVec A s) (shiftLVec B s) r | _ => .bot
          let T : BForm := .imp (BForm.iff (.var 0) .bot) (BForm.iff (carryStep .bot .bot (.var 0)) .bot)
          have ht : FProves (.imp (BForm.iff (carryBit (shiftLVec A s) (shiftLVec B s) r) .bot)
              (BForm.iff (carryStep .bot .bot (carryBit (shiftLVec A s) (shiftLVec B s) r)) .bot))
              (10 ^ 12 * (Mc + 1)) :=
            fproves_of_taut7 1 Mc σ T (by decide) (by decide)
              (fun i hi => by match i with | 0 => exact hc1 | _ + 1 => omega)
              (varsLt_of_bool T (by decide))
              (fun v => by simp only [T, carryStep, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> rfl)
          have hmp := fderives_mp (fderives_weaken Γ ht) hih
          refine hmp.mono ?_
          have hlin : 10 * Γ.bSize +
              10 * (BForm.iff (carryBit (shiftLVec A s) (shiftLVec B s) r) .bot).bSize +
              10 * (BForm.iff (carryStep .bot .bot (carryBit (shiftLVec A s) (shiftLVec B s) r)) .bot).bSize + 20 ≤
              10 ^ 12 * (Mc + 1) := by dsimp only [carryStep, BForm.iff, BForm.bSize]; omega
          have hrc7 := ruleCost7_ge_step' hlin
          have hstep : (r + 1) * ruleCost7 Mc + ruleCost7 Mc = (r + 1 + 1) * ruleCost7 Mc := by
            rw [Nat.add_mul (r + 1) 1, Nat.one_mul]
          dsimp only [BForm.bSize]; omega
  intro j
  have hcj := hcb j.val (Nat.le_of_lt j.isLt)
  dsimp only [shiftLVec, addVecW]
  have hc1 : (carryBit (shiftLVec A s) (shiftLVec B s) j.val).bSize ≤ Mc :=
    Nat.le_trans (bSize_carryBit_le hAs hBs j.val) (by
      dsimp only [Mc, carryBound]
      have := Nat.mul_le_mul_right (4 * M + 5) (Nat.le_of_lt j.isLt); omega)
  if hs : s ≤ j.val then
    simp only [hs, ↓reduceDIte, ↓reduceIte] at hcj ⊢
    have hjW : j.val - s < W := by omega
    have hc2 : (carryBit A B (j.val - s)).bSize ≤ Mc :=
      Nat.le_trans (bSize_carryBit_le hA hB (j.val - s)) (by
        dsimp only [Mc, carryBound]
        have := Nat.mul_le_mul_right (4 * M + 5) (by omega : j.val - s ≤ W); omega)
    let σ : Nat → BForm := fun
      | 0 => A ⟨j.val - s, hjW⟩ | 1 => B ⟨j.val - s, hjW⟩
      | 2 => carryBit (shiftLVec A s) (shiftLVec B s) j.val
      | 3 => carryBit A B (j.val - s) | _ => .bot
    let T : BForm := .imp (BForm.iff (.var 2) (.var 3))
      (BForm.iff (xor3 (.var 0) (.var 1) (.var 3)) (xor3 (.var 0) (.var 1) (.var 2)))
    have ht : FProves (.imp (BForm.iff (carryBit (shiftLVec A s) (shiftLVec B s) j.val)
          (carryBit A B (j.val - s)))
        (BForm.iff (xor3 (A ⟨j.val - s, hjW⟩) (B ⟨j.val - s, hjW⟩) (carryBit A B (j.val - s)))
          (xor3 (A ⟨j.val - s, hjW⟩) (B ⟨j.val - s, hjW⟩)
            (carryBit (shiftLVec A s) (shiftLVec B s) j.val))))
        (10 ^ 12 * (Mc + 1)) :=
      fproves_of_taut7 4 Mc σ T (by decide) (by decide)
        (fun i hi => by
          match i with
          | 0 => exact Nat.le_trans (hA ⟨j.val - s, hjW⟩) hMc_ge
          | 1 => exact Nat.le_trans (hB ⟨j.val - s, hjW⟩) hMc_ge
          | 2 => exact hc1 | 3 => exact hc2 | _ + 4 => omega)
        (varsLt_of_bool T (by decide))
        (fun v => by
          simp only [T, BForm.bEval, BForm.bEval_iff, bEval_xor3]
          cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> rfl)
    refine (fderives_mp (fderives_weaken Γ ht) hcj).mono ?_
    have hx1 := bSize_xor3 (A ⟨j.val - s, hjW⟩) (B ⟨j.val - s, hjW⟩) (carryBit A B (j.val - s))
    have hx2 := bSize_xor3 (A ⟨j.val - s, hjW⟩) (B ⟨j.val - s, hjW⟩)
      (carryBit (shiftLVec A s) (shiftLVec B s) j.val)
    have ha := hA ⟨j.val - s, hjW⟩; have hb := hB ⟨j.val - s, hjW⟩
    have hlin : 10 * Γ.bSize +
        10 * (BForm.iff (carryBit (shiftLVec A s) (shiftLVec B s) j.val) (carryBit A B (j.val - s))).bSize +
        10 * (BForm.iff (xor3 (A ⟨j.val - s, hjW⟩) (B ⟨j.val - s, hjW⟩) (carryBit A B (j.val - s)))
          (xor3 (A ⟨j.val - s, hjW⟩) (B ⟨j.val - s, hjW⟩)
            (carryBit (shiftLVec A s) (shiftLVec B s) j.val))).bSize + 20 ≤
        10 ^ 12 * (Mc + 1) := by dsimp only [BForm.iff, BForm.bSize]; omega
    have hrc7 := ruleCost7_ge_step' hlin
    have hle1 : (j.val + 1) * ruleCost7 Mc + ruleCost7 Mc ≤ (W + 2) * ruleCost7 Mc := by
      conv => lhs; rhs; rw [← Nat.one_mul (ruleCost7 Mc)]
      rw [← Nat.add_mul (j.val + 1) 1]; exact Nat.mul_le_mul_right _ (by omega)
    have hle2 : (W + 2) * ruleCost7 Mc ≤ vecStep W M := by
      dsimp only [vecStep, Mc]
      have hcb_le := (csaCarryBound_lb W M).2.1
      exact Nat.mul_le_mul (by omega) (ruleCost7_mono (by omega))
    dsimp only [BForm.bSize]; omega
  else
    simp only [hs, ↓reduceDIte, ↓reduceIte] at hcj ⊢
    let σ : Nat → BForm := fun | 0 => carryBit (shiftLVec A s) (shiftLVec B s) j.val | _ => .bot
    let T : BForm := .imp (BForm.iff (.var 0) .bot) (BForm.iff .bot (xor3 .bot .bot (.var 0)))
    have ht : FProves (.imp (BForm.iff (carryBit (shiftLVec A s) (shiftLVec B s) j.val) .bot)
        (BForm.iff .bot (xor3 .bot .bot (carryBit (shiftLVec A s) (shiftLVec B s) j.val))))
        (10 ^ 12 * (Mc + 1)) :=
      fproves_of_taut7 1 Mc σ T (by decide) (by decide)
        (fun i hi => by match i with | 0 => exact hc1 | _ + 1 => omega)
        (varsLt_of_bool T (by decide))
        (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff, bEval_xor3]; cases v 0 <;> rfl)
    refine (fderives_mp (fderives_weaken Γ ht) hcj).mono ?_
    have hx := bSize_xor3 .bot .bot (carryBit (shiftLVec A s) (shiftLVec B s) j.val)
    have hlin : 10 * Γ.bSize +
        10 * (BForm.iff (carryBit (shiftLVec A s) (shiftLVec B s) j.val) .bot).bSize +
        10 * (BForm.iff .bot (xor3 .bot .bot (carryBit (shiftLVec A s) (shiftLVec B s) j.val))).bSize + 20 ≤
        10 ^ 12 * (Mc + 1) := by dsimp only [BForm.iff, BForm.bSize] at hx ⊢; omega
    have hrc7 := ruleCost7_ge_step' hlin
    have hle1 : (j.val + 1) * ruleCost7 Mc + ruleCost7 Mc ≤ (W + 2) * ruleCost7 Mc := by
      conv => lhs; rhs; rw [← Nat.one_mul (ruleCost7 Mc)]
      rw [← Nat.add_mul (j.val + 1) 1]; exact Nat.mul_le_mul_right _ (by omega)
    have hle2 : (W + 2) * ruleCost7 Mc ≤ vecStep W M := by
      dsimp only [vecStep, Mc]
      have hcb_le := (csaCarryBound_lb W M).2.1
      exact Nat.mul_le_mul (by omega) (ruleCost7_mono (by omega))
    dsimp only [BForm.bSize]; omega

/-- `mulRowW A B j` distributes over `addVecW` on the left in Frege. -/
theorem frege_mulRowW_addL {W M : Nat} {Γ : BForm} {A B C : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M) (hM : 1 ≤ M)
    (j : Fin W) :
    FVecEq Γ (mulRowW (addVecW A B) C j) (addVecW (mulRowW A C j) (mulRowW B C j))
      (16 * (W + 16) * vecStep W (addSz W (2 * M + 2))) := by
  let M1 := 2 * M + 2
  let M2 := addSz W M1
  let V := vecStep W M2
  have hM_M1 : M ≤ M1 := by dsimp only [M1]; omega
  have hM1_M2 : M1 ≤ M2 := (le_addSz W M1).1
  have hM_M2 : M ≤ M2 := Nat.le_trans hM_M1 hM1_M2
  have hM2_M3 : M2 ≤ addSz W M2 := (le_addSz W M2).1
  have hV1 : vecStep W M1 ≤ V := vecStep_mono hM1_M2
  have hV0 : vecStep W M ≤ V := vecStep_mono hM_M2
  have hΓ2 : Γ.bSize ≤ M2 := Nat.le_trans hΓ hM_M2
  have hΓ3 : Γ.bSize ≤ addSz W M2 := Nat.le_trans hΓ2 hM2_M3
  have hAB : (addVecW A B).maxSz (addSz W M) := maxSz_addVecW_simple hA hB
  have hA2 : A.maxSz M2 := maxSz_mono hA hM_M2
  have hB2 : B.maxSz M2 := maxSz_mono hB hM_M2
  have hC2 : C.maxSz M2 := maxSz_mono hC hM_M2
  have hZ2 : (zeroVec W).maxSz M2 := maxSz_mono (maxSz_zeroVec W) (by omega)
  have hAB2 : (addVecW A B).maxSz M2 := maxSz_mono hAB (addSz_mono hM_M1)
  have hM2_ge1 : 1 ≤ M2 := (le_addSz W M1).2
  have hΓt : (BForm.and Γ (C j)).bSize ≤ M2 := by
    have := hC j; dsimp only [BForm.bSize]; omega
  have hΓf : (BForm.and Γ (.neg (C j))).bSize ≤ M2 := by
    have := hC j; dsimp only [BForm.bSize]; omega
  -- Helper: under `Γ ∧ C j`, `mulRowW X C j = shiftLVec X j`; under `Γ ∧ ¬ C j`, `mulRowW X C j = zeroVec W`.
  have hrowT : ∀ (X : BVec W), X.maxSz M2 →
      FVecEq (.and Γ (C j)) (mulRowW X C j) (shiftLVec X j.val) (1 * V) := by
    intro X hX i
    dsimp only [mulRowW, shiftLVec]
    if hij : j.val ≤ i.val then
      simp only [hij, ↓reduceDIte]
      have h1 := hX ⟨i.val - j.val, by omega⟩; have h2 := hC2 j
      let σ : Nat → BForm := fun | 0 => Γ | 1 => C j | 2 => X ⟨i.val - j.val, by omega⟩ | _ => .bot
      let T : BForm := .imp (.and (.var 0) (.var 1)) (BForm.iff (.and (.var 2) (.var 1)) (.var 2))
      have ht := fproves_of_small_taut 3 M2 σ T (by decide) (by decide)
        (fun k hk => by match k with | 0 => exact hΓ2 | 1 => exact h2 | 2 => exact h1 | _ + 3 => omega)
        (varsLt_of_bool T (by decide))
        (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)
      rw [Nat.one_mul]
      exact ht.mono (Nat.le_trans (by dsimp only [ruleCost]; omega) (ruleCost_le_vecStep W M2).1)
    else
      simp only [hij, ↓reduceDIte]
      rw [Nat.one_mul]
      have h2 := hC2 j
      exact (fderives_iff_refl _ .bot).mono
        (Nat.le_trans (by dsimp only [ruleCost, BForm.bSize]; omega) (ruleCost_le_vecStep W M2).1)
  have hrowF : ∀ (X : BVec W), X.maxSz M2 →
      FVecEq (.and Γ (.neg (C j))) (mulRowW X C j) (zeroVec W) (1 * V) := by
    intro X hX i
    dsimp only [mulRowW, zeroVec]
    if hij : j.val ≤ i.val then
      simp only [hij, ↓reduceDIte]
      have h1 := hX ⟨i.val - j.val, by omega⟩; have h2 := hC2 j
      let σ : Nat → BForm := fun | 0 => Γ | 1 => C j | 2 => X ⟨i.val - j.val, by omega⟩ | _ => .bot
      let T : BForm := .imp (.and (.var 0) (.neg (.var 1))) (BForm.iff (.and (.var 2) (.var 1)) .bot)
      have ht := fproves_of_small_taut 3 M2 σ T (by decide) (by decide)
        (fun k hk => by match k with | 0 => exact hΓ2 | 1 => exact h2 | 2 => exact h1 | _ + 3 => omega)
        (varsLt_of_bool T (by decide))
        (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)
      rw [Nat.one_mul]
      exact ht.mono (Nat.le_trans (by dsimp only [ruleCost]; omega) (ruleCost_le_vecStep W M2).1)
    else
      simp only [hij, ↓reduceDIte]
      rw [Nat.one_mul]
      have h2 := hC2 j
      exact (fderives_iff_refl _ .bot).mono
        (Nat.le_trans (by dsimp only [ruleCost, BForm.bSize]; omega) (ruleCost_le_vecStep W M2).1)
  have hAs : (shiftLVec A j.val).maxSz M2 := maxSz_shiftLVec hA2 hM2_ge1 j.val
  have hBs : (shiftLVec B j.val).maxSz M2 := maxSz_shiftLVec hB2 hM2_ge1 j.val
  have hABs : (shiftLVec (addVecW A B) j.val).maxSz M2 := maxSz_shiftLVec hAB2 hM2_ge1 j.val
  have hmA : (mulRowW A C j).maxSz M2 :=
    maxSz_mono (maxSz_mulRowW hA hC j) (Nat.le_trans (by dsimp only [M1]; omega) hM1_M2)
  have hmB : (mulRowW B C j).maxSz M2 :=
    maxSz_mono (maxSz_mulRowW hB hC j) (Nat.le_trans (by dsimp only [M1]; omega) hM1_M2)
  have hmAB : (mulRowW (addVecW A B) C j).maxSz (addSz W M2) :=
    maxSz_mono (maxSz_mulRowW hAB2 hC2 j) (by
      dsimp only [addSz]
      have : 32 * (M2 + 2) ≤ 16 * (W + 2) * (M2 + 2) := Nat.mul_le_mul_right _ (by omega)
      omega)
  have hV_M2 : vecStep W M2 ≤ V := Nat.le_refl V
  have ht1 := hrowT (addVecW A B) hAB2
  have ht2 : FVecEq (.and Γ (C j)) (shiftLVec (addVecW A B) j.val)
      (addVecW (shiftLVec A j.val) (shiftLVec B j.val)) (1 * V) := by
    rw [Nat.one_mul]
    exact fveceq_mono (frege_shiftLVec_add hΓt hA2 hB2 hM2_ge1 j.val) hV_M2
  have ht3 := fveceq_symm_u (M := M2) (Nat.le_trans hΓt hM2_M3)
    (maxSz_addVecW_simple hmA hmB) (maxSz_addVecW_simple hAs hBs) hV_M2
    (frege_addVecW_cong_u hΓt hmA hAs hmB hBs hV_M2 (hrowT A hA2) (hrowT B hB2))
  have ht12 := fveceq_trans_u (M := M2) (Nat.le_trans hΓt hM2_M3) hmAB (maxSz_mono hABs hM2_M3)
    (maxSz_addVecW_simple hAs hBs) hV_M2 ht1 ht2
  have hbranchT := fveceq_trans_u (M := M2) (Nat.le_trans hΓt hM2_M3) hmAB
    (maxSz_addVecW_simple hAs hBs) (maxSz_addVecW_simple hmA hmB) hV_M2 ht12 ht3
  have hf1 := hrowF (addVecW A B) hAB2
  have hf2 := fveceq_symm_u (M := M2) (Nat.le_trans hΓf hM2_M3) (maxSz_addVecW_simple hZ2 hZ2)
    (maxSz_mono hZ2 hM2_M3) hV_M2 (by
      rw [Nat.one_mul]; exact frege_addVecW_zeroR_step hΓf hZ2 hM2_ge1)
  have hf3 := fveceq_symm_u (M := M2) (Nat.le_trans hΓf hM2_M3)
    (maxSz_addVecW_simple hmA hmB) (maxSz_addVecW_simple hZ2 hZ2) hV_M2
    (frege_addVecW_cong_u hΓf hmA hZ2 hmB hZ2 hV_M2 (hrowF A hA2) (hrowF B hB2))
  have hf12 := fveceq_trans_u (M := M2) (Nat.le_trans hΓf hM2_M3) hmAB (maxSz_mono hZ2 hM2_M3)
    (maxSz_addVecW_simple hZ2 hZ2) hV_M2 hf1 hf2
  have hbranchF := fveceq_trans_u (M := M2) (Nat.le_trans hΓf hM2_M3) hmAB
    (maxSz_addVecW_simple hZ2 hZ2) (maxSz_addVecW_simple hmA hmB) hV_M2 hf12 hf3
  have hcs := fveceq_caseSplit (M := addSz W M2) hΓ3 (maxSz_mono hC2 hM2_M3 j) hmAB
    (maxSz_addVecW_simple hmA hmB) hbranchT hbranchF
  refine fveceq_mono hcs ?_
  have hrc : ruleCost (addSz W M2) ≤ V := by
    have hr : ruleCost (addSz W M2) ≤ ruleCost7 (12 * csaCarryBound W M2) :=
      Nat.le_trans (by dsimp only [ruleCost, ruleCost7]; omega)
        (ruleCost7_mono (addSz_le_12_csaCarryBound W M2))
    exact Nat.le_trans hr (by dsimp only [V, vecStep]; exact Nat.le_mul_of_pos_left _ (by omega))
  have harith : ∀ (v r : Nat), r ≤ v →
      (1 + 1 + 1 + ((W + 12) * (1 + 1) + 1 + 1) + 1) * v +
        (1 + (1 + 1) + 1 + ((W + 12) * (1 + 1) + 1 + 1) + 1) * v + r ≤
      16 * (W + 16) * v := by
    intro v r hr
    rw [← Nat.add_mul]
    have h1 : (1 + 1 + 1 + ((W + 12) * (1 + 1) + 1 + 1) + 1) +
        (1 + (1 + 1) + 1 + ((W + 12) * (1 + 1) + 1 + 1) + 1) + 1 ≤ 16 * (W + 16) := by omega
    have h2 : ((1 + 1 + 1 + ((W + 12) * (1 + 1) + 1 + 1) + 1) +
        (1 + (1 + 1) + 1 + ((W + 12) * (1 + 1) + 1 + 1) + 1)) * v + v =
        ((1 + 1 + 1 + ((W + 12) * (1 + 1) + 1 + 1) + 1) +
        (1 + (1 + 1) + 1 + ((W + 12) * (1 + 1) + 1 + 1) + 1) + 1) * v := by
      conv => lhs; rhs; rw [← Nat.one_mul v]
      rw [← Nat.add_mul]
    have h3 := Nat.mul_le_mul_right v h1
    omega
  exact harith V (ruleCost (addSz W M2)) hrc

/-- Uniform polynomial cost ceiling `mulStep W M` for all `mulVecW` ring laws. -/
def mulStep (W M : Nat) : Nat :=
  let M1 := addSz W (2 * M + 2)
  let M2 := addSz W M1
  let B := sumBound W W M2
  100 * (W + 16) ^ 5 * (sumMoveCost W W M2 + vecStep W (addSz W (addSz W B)))

/-- Left distributivity of `mulVecW` over `addVecW` in Frege:
`Γ ⊢ mulVecW (addVecW A B) C = addVecW (mulVecW A C) (mulVecW B C)`. -/
theorem frege_mulVecW_distribL {W M : Nat} {Γ : BForm} {A B C : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M) (hM : 1 ≤ M) :
    FVecEq Γ (mulVecW (addVecW A B) C) (addVecW (mulVecW A C) (mulVecW B C)) (mulStep W M) := by
  let M1 := addSz W (2 * M + 2)
  let M2 := addSz W M1
  let Bnd := sumBound W W M2
  have hM_M1 : M ≤ M1 := Nat.le_trans (by omega) (le_addSz W (2 * M + 2)).1
  have hM1_M2 : M1 ≤ M2 := (le_addSz W M1).1
  have hM2_ge1 : 1 ≤ M2 := (le_addSz W M1).2
  have hΓM2 : Γ.bSize ≤ M2 := Nat.le_trans hΓ (Nat.le_trans hM_M1 hM1_M2)
  have hAB : (addVecW A B).maxSz M1 := maxSz_mono (maxSz_addVecW_simple hA hB) (addSz_mono (by omega))
  have hR1 : ∀ X ∈ mulRowsW (addVecW A B) C, X.maxSz M2 := by
    intro X hX; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hX
    refine maxSz_mono (maxSz_mulRowW hAB (maxSz_mono hC hM_M1) j) ?_
    dsimp only [M2, addSz]
    have : 32 * (M1 + 2) ≤ 16 * (W + 2) * (M1 + 2) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hRA : ∀ X ∈ mulRowsW A C, X.maxSz M1 := by
    intro X hX; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hX
    exact maxSz_mono (maxSz_mulRowW hA hC j) (Nat.le_trans (by omega) (le_addSz W (2 * M + 2)).1)
  have hRB : ∀ X ∈ mulRowsW B C, X.maxSz M1 := by
    intro X hX; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hX
    exact maxSz_mono (maxSz_mulRowW hB hC j) (Nat.le_trans (by omega) (le_addSz W (2 * M + 2)).1)
  have hRzip : ∀ X ∈ List.zipWith addVecW (mulRowsW A C) (mulRowsW B C), X.maxSz M2 := by
    intro X hX; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hX
    rw [List.length_zipWith] at hi; rw [List.getElem_zipWith]
    exact maxSz_addVecW_simple (hRA _ (List.getElem_mem _)) (hRB _ (List.getElem_mem _))
  have hlen1 : (mulRowsW (addVecW A B) C).length = W := by simp [mulRowsW]
  have hlenA : (mulRowsW A C).length = W := by simp [mulRowsW]
  have hlenB : (mulRowsW B C).length = W := by simp [mulRowsW]
  have hlenZ : (List.zipWith addVecW (mulRowsW A C) (mulRowsW B C)).length = W := by
    rw [List.length_zipWith, hlenA, hlenB]; omega
  have hcong := frege_sumVecsW_cong (M := M2) hM2_ge1 hΓM2
    (mulRowsW (addVecW A B) C) (List.zipWith addVecW (mulRowsW A C) (mulRowsW B C))
    (by omega) hR1 hRzip (fun i h1 h2 => by
      have hiW : i < W := by rw [hlen1] at h1; exact h1
      rw [List.getElem_zipWith]
      simp only [mulRowsW, List.getElem_map, List.getElem_finRange]
      exact frege_mulRowW_addL hΓ hA hB hC hM ⟨i, hiW⟩)
  have hzip := frege_sumVecsW_zipAdd (M := M1) (le_addSz W (2 * M + 2)).2 (Nat.le_trans hΓ hM_M1)
    (mulRowsW A C) (mulRowsW B C) (by omega) hRA hRB
  have hM2_B : M2 ≤ Bnd := le_sumBound W W M2
  have hB1 : Bnd ≤ addSz W Bnd := (le_addSz W Bnd).1
  have hΓB1 : Γ.bSize ≤ addSz W Bnd := Nat.le_trans hΓM2 (Nat.le_trans hM2_B hB1)
  have hS1 : (mulVecW (addVecW A B) C).maxSz Bnd :=
    maxSz_sumVecsW_le_sumBound hM2_ge1 (by omega) hR1
  have hSZ : (sumVecsW (List.zipWith addVecW (mulRowsW A C) (mulRowsW B C))).maxSz Bnd :=
    maxSz_sumVecsW_le_sumBound hM2_ge1 (by omega) hRzip
  have hSA : (mulVecW A C).maxSz Bnd :=
    maxSz_sumVecsW_le_sumBound hM2_ge1 (by omega) (fun X hX => maxSz_mono (hRA X hX) hM1_M2)
  have hSB : (mulVecW B C).maxSz Bnd :=
    maxSz_sumVecsW_le_sumBound hM2_ge1 (by omega) (fun X hX => maxSz_mono (hRB X hX) hM1_M2)
  have ht := fveceq_trans_add (M := Bnd) hΓB1 (maxSz_mono hS1 hB1) (maxSz_mono hSZ hB1)
    (maxSz_addVecW_simple hSA hSB) hcong hzip
  dsimp only [mulVecW] at ht ⊢
  rw [hlen1, hlenA] at ht
  refine fveceq_mono ht ?_
  have hV1 : vecStep W M1 ≤ vecStep W (addSz W (addSz W Bnd)) :=
    vecStep_mono (Nat.le_trans hM1_M2 (Nat.le_trans hM2_B (Nat.le_trans hB1 (le_addSz W _).1)))
  have hVB : vecStep W Bnd ≤ vecStep W (addSz W (addSz W Bnd)) :=
    vecStep_mono (Nat.le_trans hB1 (le_addSz W _).1)
  have hS_mc : sumStep W W M2 ≤ sumMoveCost W W M2 := by
    dsimp only [sumMoveCost]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by omega))
  have harith : ∀ (v1 vb s mc v2 : Nat), v1 ≤ v2 → vb ≤ v2 → s ≤ mc →
      (W + 4) * ((W + 12) ^ 2 * (16 * (W + 16) * v1) + (10 * W + 144) * mc) +
        (2 * W + 6) * (8 * (W + 16) ^ 3) * (s + v2) + vb ≤
      100 * (W + 16) ^ 5 * (mc + v2) := by
    intro v1 vb s mc v2 hv1 hvb hsmc
    let U := mc + v2
    have hp2 : (W + 16) ^ 2 = (W + 16) * (W + 16) := Nat.pow_two _
    have hp3 : (W + 16) ^ 3 = (W + 16) * (W + 16) ^ 2 := by
      rw [show (3 : Nat) = 2 + 1 from rfl, Nat.pow_succ (W + 16) 2, Nat.mul_comm]
    have hp4 : (W + 16) ^ 4 = (W + 16) * (W + 16) ^ 3 := by
      rw [show (4 : Nat) = 3 + 1 from rfl, Nat.pow_succ (W + 16) 3, Nat.mul_comm]
    have hp5 : (W + 16) ^ 5 = (W + 16) * (W + 16) ^ 4 := by
      rw [show (5 : Nat) = 4 + 1 from rfl, Nat.pow_succ (W + 16) 4, Nat.mul_comm]
    have hge1 : 16 * (W + 16) ≤ (W + 16) ^ 2 := by rw [hp2]; exact Nat.mul_le_mul_right _ (by omega)
    have hge2 : 16 * (W + 16) ^ 2 ≤ (W + 16) ^ 3 := by rw [hp3]; exact Nat.mul_le_mul_right _ (by omega)
    have hge3 : 16 * (W + 16) ^ 3 ≤ (W + 16) ^ 4 := by rw [hp4]; exact Nat.mul_le_mul_right _ (by omega)
    have hge4 : 16 * (W + 16) ^ 4 ≤ (W + 16) ^ 5 := by rw [hp5]; exact Nat.mul_le_mul_right _ (by omega)
    have h1 : (W + 12) ^ 2 ≤ (W + 16) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (W + 12) ^ 2 * (16 * (W + 16) * v1) ≤ (16 * (W + 16) ^ 3) * U := by
      have ha : (W + 12) ^ 2 * (16 * (W + 16) * v1) ≤ (W + 16) ^ 2 * (16 * (W + 16) * U) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ (by dsimp only [U]; omega))
      have hb : (W + 16) ^ 2 * (16 * (W + 16) * U) = (16 * (W + 16) ^ 3) * U := by
        rw [← Nat.mul_assoc, Nat.mul_left_comm ((W + 16) ^ 2) 16 (W + 16),
          Nat.mul_comm ((W + 16) ^ 2) (W + 16), ← hp3]
      exact hb ▸ ha
    have h3 : (10 * W + 144) * mc ≤ (10 * (W + 16)) * U :=
      Nat.mul_le_mul (by omega) (by dsimp only [U]; omega)
    have h4 : (W + 4) * ((W + 12) ^ 2 * (16 * (W + 16) * v1) + (10 * W + 144) * mc) ≤
        17 * (W + 16) ^ 4 * U := by
      have ha : (W + 12) ^ 2 * (16 * (W + 16) * v1) + (10 * W + 144) * mc ≤
          (17 * (W + 16) ^ 3) * U := by
        have h10 : 10 * (W + 16) ≤ (W + 16) ^ 3 := by omega
        have hsum : (16 * (W + 16) ^ 3) * U + (10 * (W + 16)) * U ≤ (17 * (W + 16) ^ 3) * U := by
          rw [← Nat.add_mul]; exact Nat.mul_le_mul_right U (by omega)
        omega
      have hb := Nat.mul_le_mul (by omega : W + 4 ≤ W + 16) ha
      have heq : (W + 16) * (17 * (W + 16) ^ 3 * U) = 17 * (W + 16) ^ 4 * U := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (W + 16) 17, Nat.mul_assoc 17, ← hp4]
      exact heq ▸ hb
    have h5 : (2 * W + 6) * (8 * (W + 16) ^ 3) * (s + v2) ≤ 16 * (W + 16) ^ 4 * U := by
      have ha : (2 * W + 6) * (8 * (W + 16) ^ 3) ≤ 16 * (W + 16) ^ 4 := by
        have := Nat.mul_le_mul (by omega : 2 * W + 6 ≤ 2 * (W + 16)) (Nat.le_refl (8 * (W + 16) ^ 3))
        have heq : 2 * (W + 16) * (8 * (W + 16) ^ 3) = 16 * (W + 16) ^ 4 := by
          rw [Nat.mul_assoc 2, Nat.mul_left_comm (W + 16) 8, ← hp4, ← Nat.mul_assoc]
        exact heq ▸ this
      exact Nat.mul_le_mul ha (by dsimp only [U]; omega)
    have h6 : 17 * (W + 16) ^ 4 * U + 16 * (W + 16) ^ 4 * U + U ≤ 100 * (W + 16) ^ 5 * U := by
      have ha : 17 * (W + 16) ^ 4 + 16 * (W + 16) ^ 4 + 1 ≤ 100 * (W + 16) ^ 5 := by
        have hpos : 1 ≤ (W + 16) ^ 4 := Nat.pow_pos (by omega)
        omega
      have hb : 17 * (W + 16) ^ 4 * U + 16 * (W + 16) ^ 4 * U + U =
          (17 * (W + 16) ^ 4 + 16 * (W + 16) ^ 4 + 1) * U := by
        conv => lhs; rhs; rw [← Nat.one_mul U]
        rw [← Nat.add_mul, ← Nat.add_mul]
      rw [hb]; exact Nat.mul_le_mul_right U ha
    dsimp only [U] at h4 h5 h6 ⊢; omega
  exact harith (vecStep W M1) (vecStep W Bnd) (sumStep W W M2) (sumMoveCost W W M2)
    (vecStep W (addSz W (addSz W Bnd))) hV1 hVB hS_mc

/-- Congruence of `mulVecW`: `Γ ⊢ A = A' → Γ ⊢ B = B' → Γ ⊢ mulVecW A B = mulVecW A' B'`. -/
theorem frege_mulVecW_cong {W M S₁ S₂ : Nat} {Γ : BForm} {A A' B B' : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hA' : A'.maxSz M)
    (hB : B.maxSz M) (hB' : B'.maxSz M) (hM : 1 ≤ M)
    (hAA : FVecEq Γ A A' S₁) (hBB : FVecEq Γ B B' S₂) :
    FVecEq Γ (mulVecW A B) (mulVecW A' B')
      ((W + 4) * (W + 12) ^ 2 * (S₁ + S₂) + mulStep W M) := by
  let M1 := 2 * M + 2
  have hM_M1 : M ≤ M1 := by dsimp only [M1]; omega
  have hR1 : ∀ X ∈ mulRowsW A B, X.maxSz M1 := by
    intro X hX; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hX
    exact maxSz_mono (maxSz_mulRowW hA hB j) (by dsimp only [M1]; omega)
  have hR2 : ∀ X ∈ mulRowsW A' B', X.maxSz M1 := by
    intro X hX; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hX
    exact maxSz_mono (maxSz_mulRowW hA' hB' j) (by dsimp only [M1]; omega)
  have hrow : ∀ j : Fin W, FVecEq Γ (mulRowW A B j) (mulRowW A' B' j) (S₁ + S₂ + ruleCost M) := by
    intro j i
    dsimp only [mulRowW]
    if hij : j.val ≤ i.val then
      simp only [hij, ↓reduceDIte]
      have h1 := hAA ⟨i.val - j.val, by omega⟩
      have h2 := hBB j
      exact (fderives_cong_and hΓ (hA _) (hA' _) (hB j) (hB' j) h1 h2).mono (by omega)
    else
      simp only [hij, ↓reduceDIte]
      exact (fderives_iff_refl Γ .bot).mono (by dsimp only [ruleCost, BForm.bSize]; omega)
  have hcong := frege_sumVecsW_cong (M := M1) (by omega) (Nat.le_trans hΓ hM_M1)
    (mulRowsW A B) (mulRowsW A' B') (by simp [mulRowsW]) hR1 hR2 (fun i h1 _ => by
      have hiW : i < W := by simp [mulRowsW] at h1; exact h1
      simp only [mulRowsW, List.getElem_map, List.getElem_finRange]
      exact hrow ⟨i, hiW⟩)
  dsimp only [mulVecW]
  have hlen : (mulRowsW A B).length = W := by simp [mulRowsW]
  rw [hlen] at hcong
  refine fveceq_mono hcong ?_
  let M1' := addSz W (2 * M + 2)
  let M2' := addSz W M1'
  have hM1_M2' : M1 ≤ M2' := Nat.le_trans (le_addSz W M1).1 (le_addSz W M1').1
  have hmc_le : sumMoveCost W W M1 ≤ sumMoveCost W W M2' := by
    dsimp only [sumMoveCost]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (sumStep_mono (Nat.le_refl W) hM1_M2')
      (vecStep_mono (addSz_mono (sumBound_mono (Nat.le_refl W) hM1_M2'))))
  have hr_le : ruleCost M ≤ vecStep W (addSz W (addSz W (sumBound W W M2'))) :=
    Nat.le_trans (ruleCost_le_vecStep W M).1
      (vecStep_mono (Nat.le_trans (Nat.le_trans hM_M1 hM1_M2')
        (Nat.le_trans (le_sumBound W W M2') (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1))))
  have harith : ∀ (r mc0 mc v : Nat), r ≤ v → mc0 ≤ mc →
      (W + 4) * ((W + 12) ^ 2 * (S₁ + S₂ + r) + (10 * W + 144) * mc0) ≤
      (W + 4) * (W + 12) ^ 2 * (S₁ + S₂) + 100 * (W + 16) ^ 5 * (mc + v) := by
    intro r mc0 mc v hr hmc
    rw [Nat.mul_add ((W + 12) ^ 2) (S₁ + S₂) r, Nat.add_assoc, Nat.mul_add (W + 4), ← Nat.mul_assoc]
    refine Nat.add_le_add_left ?_ _
    have hp2 : (W + 16) ^ 2 = (W + 16) * (W + 16) := Nat.pow_two _
    have hp3 : (W + 16) ^ 3 = (W + 16) * (W + 16) ^ 2 := by
      rw [show (3 : Nat) = 2 + 1 from rfl, Nat.pow_succ (W + 16) 2, Nat.mul_comm]
    have hp4 : (W + 16) ^ 4 = (W + 16) * (W + 16) ^ 3 := by
      rw [show (4 : Nat) = 3 + 1 from rfl, Nat.pow_succ (W + 16) 3, Nat.mul_comm]
    have hp5 : (W + 16) ^ 5 = (W + 16) * (W + 16) ^ 4 := by
      rw [show (5 : Nat) = 4 + 1 from rfl, Nat.pow_succ (W + 16) 4, Nat.mul_comm]
    have hge1 : 16 * (W + 16) ≤ (W + 16) ^ 2 := by rw [hp2]; exact Nat.mul_le_mul_right _ (by omega)
    have hge2 : 16 * (W + 16) ^ 2 ≤ (W + 16) ^ 3 := by rw [hp3]; exact Nat.mul_le_mul_right _ (by omega)
    have hge3 : 16 * (W + 16) ^ 3 ≤ (W + 16) ^ 4 := by rw [hp4]; exact Nat.mul_le_mul_right _ (by omega)
    have hge4 : 16 * (W + 16) ^ 4 ≤ (W + 16) ^ 5 := by rw [hp5]; exact Nat.mul_le_mul_right _ (by omega)
    have h1 : (W + 12) ^ 2 * r ≤ (W + 16) ^ 2 * (mc + v) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)
    have h2 : (10 * W + 144) * mc0 ≤ (10 * (W + 16)) * (mc + v) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h3 : (W + 4) * ((W + 12) ^ 2 * r + (10 * W + 144) * mc0) ≤
        (W + 16) * ((2 * (W + 16) ^ 2) * (mc + v)) := by
      refine Nat.mul_le_mul (by omega) ?_
      have : (W + 16) ^ 2 * (mc + v) + 10 * (W + 16) * (mc + v) ≤ 2 * (W + 16) ^ 2 * (mc + v) := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    have h4 : (W + 16) * (2 * (W + 16) ^ 2 * (mc + v)) ≤ 100 * (W + 16) ^ 5 * (mc + v) := by
      rw [← Nat.mul_assoc, Nat.mul_left_comm (W + 16) 2, ← hp3]
      exact Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_trans h3 h4
  exact harith (ruleCost M) (sumMoveCost W W M1) (sumMoveCost W W M2')
    (vecStep W (addSz W (addSz W (sumBound W W M2')))) hr_le hmc_le

/-- Right annihilation of `mulVecW` by `zeroVec W`. -/
theorem frege_mulVecW_zeroR {W M : Nat} {Γ : BForm} {A : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hM : 1 ≤ M) :
    FVecEq Γ (mulVecW A (zeroVec W)) (zeroVec W) (mulStep W M) := by
  let M1 := 2 * M + 2
  have hM_M1 : M ≤ M1 := by dsimp only [M1]; omega
  have hZ : (zeroVec W).maxSz M := maxSz_mono (maxSz_zeroVec W) hM
  have hR : ∀ X ∈ mulRowsW A (zeroVec W), X.maxSz M1 := by
    intro X hX; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hX
    exact maxSz_mono (maxSz_mulRowW hA hZ j) (by dsimp only [M1]; omega)
  have hRZ : ∀ X ∈ mulRowsW A (zeroVec W), FVecEq Γ X (zeroVec W) (ruleCost M) := by
    intro X hX; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hX
    intro i; dsimp only [mulRowW, zeroVec]
    if hij : j.val ≤ i.val then
      simp only [hij, ↓reduceDIte]
      let σ : Nat → BForm := fun | 0 => A ⟨i.val - j.val, by omega⟩ | _ => .bot
      let T : BForm := BForm.iff (.and (.var 0) .bot) .bot
      have ht : FProves (BForm.iff (.and (A ⟨i.val - j.val, by omega⟩) .bot) .bot)
          (10 ^ 10 * (M + 1)) :=
        fproves_of_small_taut 1 M σ T (by decide) (by decide)
          (fun k hk => by match k with | 0 => exact hA _ | _ + 1 => omega)
          (varsLt_of_bool T (by decide))
          (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> rfl)
      refine (fderives_weaken Γ ht).mono ?_
      have := hA ⟨i.val - j.val, by omega⟩; dsimp only [ruleCost, BForm.iff, BForm.bSize]; omega
    else
      simp only [hij, ↓reduceDIte]
      exact (fderives_iff_refl Γ .bot).mono (by dsimp only [ruleCost, BForm.bSize]; omega)
  have hz := frege_sumVecsW_zero (M := M1) (by omega) (Nat.le_trans hΓ hM_M1)
    (mulRowsW A (zeroVec W)) hR hRZ
  dsimp only [mulVecW]; have hlen : (mulRowsW A (zeroVec W)).length = W := by simp [mulRowsW]
  rw [hlen] at hz
  refine fveceq_mono hz ?_
  let M1' := addSz W (2 * M + 2); let M2' := addSz W M1'
  have hM1_M2' : M1 ≤ M2' := Nat.le_trans (le_addSz W M1).1 (le_addSz W M1').1
  have hmc_le : sumMoveCost W W M1 ≤ sumMoveCost W W M2' := by
    dsimp only [sumMoveCost]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (sumStep_mono (Nat.le_refl W) hM1_M2')
      (vecStep_mono (addSz_mono (sumBound_mono (Nat.le_refl W) hM1_M2'))))
  have hr_le : ruleCost M ≤ vecStep W (addSz W (addSz W (sumBound W W M2'))) :=
    Nat.le_trans (ruleCost_le_vecStep W M).1
      (vecStep_mono (Nat.le_trans (Nat.le_trans hM_M1 hM1_M2')
        (Nat.le_trans (le_sumBound W W M2') (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1))))
  have harith : ∀ (r mc0 mc v : Nat), r ≤ v → mc0 ≤ mc →
      (W + 1) * ((W + 12) * r + mc0) ≤ 100 * (W + 16) ^ 5 * (mc + v) := by
    intro r mc0 mc v hr hmc
    have hp2 : (W + 16) ^ 2 = (W + 16) * (W + 16) := Nat.pow_two _
    have hge2 : (W + 1) * (W + 13) ≤ (W + 16) ^ 2 := by
      rw [hp2]; exact Nat.mul_le_mul (by omega) (by omega)
    have hpow : (W + 16) ^ 2 ≤ (W + 16) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : (W + 12) * r + mc0 ≤ (W + 13) * (mc + v) := by
      have ha : (W + 12) * r ≤ (W + 12) * (mc + v) := Nat.mul_le_mul_left _ (by omega)
      have hb : (W + 12) * (mc + v) + (mc + v) = (W + 13) * (mc + v) := by
        conv => lhs; rhs; rw [← Nat.one_mul (mc + v)]
        rw [← Nat.add_mul]
      omega
    have h2 : (W + 1) * ((W + 12) * r + mc0) ≤ ((W + 1) * (W + 13)) * (mc + v) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h1
    exact Nat.le_trans h2 (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_trans hge2 hpow)
      (Nat.le_mul_of_pos_left _ (by omega))))
  exact harith (ruleCost M) (sumMoveCost W W M1) (sumMoveCost W W M2')
    (vecStep W (addSz W (addSz W (sumBound W W M2')))) hr_le hmc_le

/-- Left annihilation of `mulVecW` by `zeroVec W`. -/
theorem frege_mulVecW_zeroL {W M : Nat} {Γ : BForm} {B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hB : B.maxSz M) (hM : 1 ≤ M) :
    FVecEq Γ (mulVecW (zeroVec W) B) (zeroVec W) (mulStep W M) := by
  let M1 := 2 * M + 2
  have hM_M1 : M ≤ M1 := by dsimp only [M1]; omega
  have hZ : (zeroVec W).maxSz M := maxSz_mono (maxSz_zeroVec W) hM
  have hR : ∀ X ∈ mulRowsW (zeroVec W) B, X.maxSz M1 := by
    intro X hX; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hX
    exact maxSz_mono (maxSz_mulRowW hZ hB j) (by dsimp only [M1]; omega)
  have hRZ : ∀ X ∈ mulRowsW (zeroVec W) B, FVecEq Γ X (zeroVec W) (ruleCost M) := by
    intro X hX; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hX
    intro i; dsimp only [mulRowW, zeroVec]
    if hij : j.val ≤ i.val then
      simp only [hij, ↓reduceDIte]
      let σ : Nat → BForm := fun | 0 => B j | _ => .bot
      let T : BForm := BForm.iff (.and .bot (.var 0)) .bot
      have ht : FProves (BForm.iff (.and .bot (B j)) .bot) (10 ^ 10 * (M + 1)) :=
        fproves_of_small_taut 1 M σ T (by decide) (by decide)
          (fun k hk => by match k with | 0 => exact hB j | _ + 1 => omega)
          (varsLt_of_bool T (by decide))
          (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> rfl)
      refine (fderives_weaken Γ ht).mono ?_
      have := hB j; dsimp only [ruleCost, BForm.iff, BForm.bSize]; omega
    else
      simp only [hij, ↓reduceDIte]
      exact (fderives_iff_refl Γ .bot).mono (by dsimp only [ruleCost, BForm.bSize]; omega)
  have hz := frege_sumVecsW_zero (M := M1) (by omega) (Nat.le_trans hΓ hM_M1)
    (mulRowsW (zeroVec W) B) hR hRZ
  dsimp only [mulVecW]; have hlen : (mulRowsW (zeroVec W) B).length = W := by simp [mulRowsW]
  rw [hlen] at hz
  refine fveceq_mono hz ?_
  let M1' := addSz W (2 * M + 2); let M2' := addSz W M1'
  have hM1_M2' : M1 ≤ M2' := Nat.le_trans (le_addSz W M1).1 (le_addSz W M1').1
  have hmc_le : sumMoveCost W W M1 ≤ sumMoveCost W W M2' := by
    dsimp only [sumMoveCost]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (sumStep_mono (Nat.le_refl W) hM1_M2')
      (vecStep_mono (addSz_mono (sumBound_mono (Nat.le_refl W) hM1_M2'))))
  have hr_le : ruleCost M ≤ vecStep W (addSz W (addSz W (sumBound W W M2'))) :=
    Nat.le_trans (ruleCost_le_vecStep W M).1
      (vecStep_mono (Nat.le_trans (Nat.le_trans hM_M1 hM1_M2')
        (Nat.le_trans (le_sumBound W W M2') (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1))))
  have harith : ∀ (r mc0 mc v : Nat), r ≤ v → mc0 ≤ mc →
      (W + 1) * ((W + 12) * r + mc0) ≤ 100 * (W + 16) ^ 5 * (mc + v) := by
    intro r mc0 mc v hr hmc
    have hp2 : (W + 16) ^ 2 = (W + 16) * (W + 16) := Nat.pow_two _
    have hge2 : (W + 1) * (W + 13) ≤ (W + 16) ^ 2 := by
      rw [hp2]; exact Nat.mul_le_mul (by omega) (by omega)
    have hpow : (W + 16) ^ 2 ≤ (W + 16) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : (W + 12) * r + mc0 ≤ (W + 13) * (mc + v) := by
      have ha : (W + 12) * r ≤ (W + 12) * (mc + v) := Nat.mul_le_mul_left _ (by omega)
      have hb : (W + 12) * (mc + v) + (mc + v) = (W + 13) * (mc + v) := by
        conv => lhs; rhs; rw [← Nat.one_mul (mc + v)]
        rw [← Nat.add_mul]
      omega
    have h2 : (W + 1) * ((W + 12) * r + mc0) ≤ ((W + 1) * (W + 13)) * (mc + v) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h1
    exact Nat.le_trans h2 (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_trans hge2 hpow)
      (Nat.le_mul_of_pos_left _ (by omega))))
  exact harith (ruleCost M) (sumMoveCost W W M1) (sumMoveCost W W M2')
    (vecStep W (addSz W (addSz W (sumBound W W M2')))) hr_le hmc_le

/-- Single-bit vector placing formula `b` at bit position `k : Fin W` and `.bot` elsewhere. -/
def singleBitVec (W : Nat) (k : Fin W) (b : BForm) : BVec W :=
  fun j => if j.val = k.val then b else .bot

/-- Prefix truncation of `A : BVec W` keeping only bits `< n`. -/
def prefixVec {W : Nat} (A : BVec W) (n : Nat) : BVec W :=
  fun j => if j.val < n then A j else .bot

/-- Bit-size bound for `singleBitVec`. -/
theorem maxSz_singleBitVec {W M : Nat} (k : Fin W) {b : BForm} (hb : b.bSize ≤ M) (hM : 1 ≤ M) :
    (singleBitVec W k b).maxSz M := fun j => by
  dsimp only [singleBitVec]
  split
  · exact hb
  · dsimp only [BForm.bSize]; omega

/-- Bit-size bound for `prefixVec`. -/
theorem maxSz_prefixVec {W M : Nat} {A : BVec W} (hA : A.maxSz M) (hM : 1 ≤ M) (n : Nat) :
    (prefixVec A n).maxSz M := fun j => by
  dsimp only [prefixVec]
  split
  · exact hA j
  · dsimp only [BForm.bSize]; omega

/-- Disjoint-bit addition in Frege: adding `prefixVec A n` and `singleBitVec W ⟨n, hn⟩ (A ⟨n, hn⟩)`
has zero carries and equals `prefixVec A (n + 1)`. -/
theorem frege_prefixVec_add_singleBit {W M : Nat} {Γ : BForm} {A : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hM : 1 ≤ M) (n : Nat) (hn : n < W) :
    FVecEq Γ (addVecW (prefixVec A n) (singleBitVec W ⟨n, hn⟩ (A ⟨n, hn⟩)))
      (prefixVec A (n + 1)) (vecStep W M) := by
  let P := prefixVec A n
  let Q := singleBitVec W ⟨n, hn⟩ (A ⟨n, hn⟩)
  have hP : P.maxSz M := maxSz_prefixVec hA hM n
  have hQ : Q.maxSz M := maxSz_singleBitVec ⟨n, hn⟩ (hA ⟨n, hn⟩) hM
  let Mc := carryBound W M
  have hMc_ge : M ≤ Mc := by dsimp only [Mc, carryBound]; omega
  -- Every carry bit is equivalent to `.bot` because `P j` and `Q j` are never simultaneously non-`.bot`.
  have hcb : ∀ j ≤ W, FDerives Γ ((carryBit P Q j).iff .bot) ((j + 1) * ruleCost7 Mc) := by
    intro j hj
    induction j with
    | zero =>
        dsimp only [carryBit]
        exact (fderives_iff_refl Γ .bot).mono (by dsimp only [BForm.bSize, ruleCost7]; omega)
    | succ r ih =>
        have hrW : r < W := by omega
        have hih := ih (by omega)
        dsimp only [carryBit]; simp only [hrW, ↓reduceDIte]
        have hc1 : (carryBit P Q r).bSize ≤ Mc :=
          Nat.le_trans (bSize_carryBit_le hP hQ r) (by
            dsimp only [Mc, carryBound]
            have := Nat.mul_le_mul_right (4 * M + 5) (Nat.le_of_lt hrW); omega)
        have hstep : (r + 1) * ruleCost7 Mc + ruleCost7 Mc = (r + 1 + 1) * ruleCost7 Mc := by
          rw [Nat.add_mul (r + 1) 1, Nat.one_mul]
        if hrn : r < n then
          have hne : ¬(r = n) := by omega
          have hQr : Q ⟨r, hrW⟩ = .bot := by dsimp only [Q, singleBitVec]; simp only [hne, ↓reduceIte]
          rw [hQr]
          let σ : Nat → BForm := fun | 0 => P ⟨r, hrW⟩ | 1 => carryBit P Q r | _ => .bot
          let T : BForm := .imp (BForm.iff (.var 1) .bot) (BForm.iff (carryStep (.var 0) .bot (.var 1)) .bot)
          have ht : FProves (.imp (BForm.iff (carryBit P Q r) .bot)
              (BForm.iff (carryStep (P ⟨r, hrW⟩) .bot (carryBit P Q r)) .bot)) (10 ^ 12 * (Mc + 1)) :=
            fproves_of_taut7 2 Mc σ T (by decide) (by decide)
              (fun i hi => by
                match i with | 0 => exact Nat.le_trans (hP _) hMc_ge | 1 => exact hc1 | _ + 2 => omega)
              (varsLt_of_bool T (by decide))
              (fun v => by simp only [T, carryStep, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> rfl)
          refine (fderives_mp (fderives_weaken Γ ht) hih).mono ?_
          have hp := hP ⟨r, hrW⟩
          have hlin : 10 * Γ.bSize + 10 * (BForm.iff (carryBit P Q r) .bot).bSize +
              10 * (BForm.iff (carryStep (P ⟨r, hrW⟩) .bot (carryBit P Q r)) .bot).bSize + 20 ≤
              10 ^ 12 * (Mc + 1) := by dsimp only [carryStep, BForm.iff, BForm.bSize]; omega
          have hrc7 := ruleCost7_ge_step' hlin
          dsimp only [BForm.bSize]; omega
        else
          have hPr : P ⟨r, hrW⟩ = .bot := by dsimp only [P, prefixVec]; simp only [hrn, ↓reduceIte]
          rw [hPr]
          let σ : Nat → BForm := fun | 0 => Q ⟨r, hrW⟩ | 1 => carryBit P Q r | _ => .bot
          let T : BForm := .imp (BForm.iff (.var 1) .bot) (BForm.iff (carryStep .bot (.var 0) (.var 1)) .bot)
          have ht : FProves (.imp (BForm.iff (carryBit P Q r) .bot)
              (BForm.iff (carryStep .bot (Q ⟨r, hrW⟩) (carryBit P Q r)) .bot)) (10 ^ 12 * (Mc + 1)) :=
            fproves_of_taut7 2 Mc σ T (by decide) (by decide)
              (fun i hi => by
                match i with | 0 => exact Nat.le_trans (hQ _) hMc_ge | 1 => exact hc1 | _ + 2 => omega)
              (varsLt_of_bool T (by decide))
              (fun v => by simp only [T, carryStep, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> rfl)
          refine (fderives_mp (fderives_weaken Γ ht) hih).mono ?_
          have hq := hQ ⟨r, hrW⟩
          have hlin : 10 * Γ.bSize + 10 * (BForm.iff (carryBit P Q r) .bot).bSize +
              10 * (BForm.iff (carryStep .bot (Q ⟨r, hrW⟩) (carryBit P Q r)) .bot).bSize + 20 ≤
              10 ^ 12 * (Mc + 1) := by dsimp only [carryStep, BForm.iff, BForm.bSize]; omega
          have hrc7 := ruleCost7_ge_step' hlin
          dsimp only [BForm.bSize]; omega
  intro j
  have hcj := hcb j.val (Nat.le_of_lt j.isLt)
  have hc1 : (carryBit P Q j.val).bSize ≤ Mc :=
    Nat.le_trans (bSize_carryBit_le hP hQ j.val) (by
      dsimp only [Mc, carryBound]
      have := Nat.mul_le_mul_right (4 * M + 5) (Nat.le_of_lt j.isLt); omega)
  have hle1 : (j.val + 1) * ruleCost7 Mc + ruleCost7 Mc ≤ (W + 2) * ruleCost7 Mc := by
    conv => lhs; rhs; rw [← Nat.one_mul (ruleCost7 Mc)]
    rw [← Nat.add_mul (j.val + 1) 1]; exact Nat.mul_le_mul_right _ (by omega)
  have hle2 : (W + 2) * ruleCost7 Mc ≤ vecStep W M := by
    dsimp only [vecStep, Mc]
    have hcb_le := (csaCarryBound_lb W M).2.1
    exact Nat.mul_le_mul (by omega) (ruleCost7_mono (by omega))
  dsimp only [addVecW, prefixVec]
  if hjn : j.val < n then
    have hjn1 : j.val < n + 1 := by omega
    have hne : ¬(j.val = n) := by omega
    have hPj : P j = A j := by dsimp only [P, prefixVec]; simp only [hjn, ↓reduceIte]
    have hQj : Q j = .bot := by dsimp only [Q, singleBitVec]; simp only [hne, ↓reduceIte]
    simp only [hjn1, ↓reduceIte]
    change FDerives Γ ((xor3 (P j) (Q j) (carryBit P Q j.val)).iff (A j)) _
    rw [hPj, hQj]
    let σ : Nat → BForm := fun | 0 => A j | 1 => carryBit P Q j.val | _ => .bot
    let T : BForm := .imp (BForm.iff (.var 1) .bot) (BForm.iff (xor3 (.var 0) .bot (.var 1)) (.var 0))
    have ht : FProves (.imp (BForm.iff (carryBit P Q j.val) .bot)
        (BForm.iff (xor3 (A j) .bot (carryBit P Q j.val)) (A j))) (10 ^ 12 * (Mc + 1)) :=
      fproves_of_taut7 2 Mc σ T (by decide) (by decide)
        (fun i hi => by
          match i with | 0 => exact Nat.le_trans (hA j) hMc_ge | 1 => exact hc1 | _ + 2 => omega)
        (varsLt_of_bool T (by decide))
        (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff, bEval_xor3]; cases v 0 <;> cases v 1 <;> rfl)
    refine (fderives_mp (fderives_weaken Γ ht) hcj).mono ?_
    have ha := hA j; have hx := bSize_xor3 (A j) .bot (carryBit P Q j.val)
    have hlin : 10 * Γ.bSize + 10 * (BForm.iff (carryBit P Q j.val) .bot).bSize +
        10 * (BForm.iff (xor3 (A j) .bot (carryBit P Q j.val)) (A j)).bSize + 20 ≤
        10 ^ 12 * (Mc + 1) := by dsimp only [BForm.iff, BForm.bSize] at hx ⊢; omega
    have hrc7 := ruleCost7_ge_step' hlin; dsimp only [BForm.bSize]; omega
  else if hjeq : j.val = n then
    have hjn1 : j.val < n + 1 := by omega
    have hPj : P j = .bot := by dsimp only [P, prefixVec]; simp only [hjn, ↓reduceIte]
    have hQj : Q j = A j := by
      dsimp only [Q, singleBitVec]; simp only [hjeq, ↓reduceIte]
      have hfin : (⟨n, hn⟩ : Fin W) = j := Fin.ext hjeq.symm; rw [hfin]
    simp only [hjn1, ↓reduceIte]
    change FDerives Γ ((xor3 (P j) (Q j) (carryBit P Q j.val)).iff (A j)) _
    rw [hPj, hQj]
    let σ : Nat → BForm := fun | 0 => A j | 1 => carryBit P Q j.val | _ => .bot
    let T : BForm := .imp (BForm.iff (.var 1) .bot) (BForm.iff (xor3 .bot (.var 0) (.var 1)) (.var 0))
    have ht : FProves (.imp (BForm.iff (carryBit P Q j.val) .bot)
        (BForm.iff (xor3 .bot (A j) (carryBit P Q j.val)) (A j))) (10 ^ 12 * (Mc + 1)) :=
      fproves_of_taut7 2 Mc σ T (by decide) (by decide)
        (fun i hi => by
          match i with | 0 => exact Nat.le_trans (hA j) hMc_ge | 1 => exact hc1 | _ + 2 => omega)
        (varsLt_of_bool T (by decide))
        (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff, bEval_xor3]; cases v 0 <;> cases v 1 <;> rfl)
    refine (fderives_mp (fderives_weaken Γ ht) hcj).mono ?_
    have ha := hA j; have hx := bSize_xor3 .bot (A j) (carryBit P Q j.val)
    have hlin : 10 * Γ.bSize + 10 * (BForm.iff (carryBit P Q j.val) .bot).bSize +
        10 * (BForm.iff (xor3 .bot (A j) (carryBit P Q j.val)) (A j)).bSize + 20 ≤
        10 ^ 12 * (Mc + 1) := by dsimp only [BForm.iff, BForm.bSize] at hx ⊢; omega
    have hrc7 := ruleCost7_ge_step' hlin; dsimp only [BForm.bSize]; omega
  else
    have hjn1 : ¬(j.val < n + 1) := by omega
    have hPj : P j = .bot := by dsimp only [P, prefixVec]; simp only [hjn, ↓reduceIte]
    have hQj : Q j = .bot := by dsimp only [Q, singleBitVec]; simp only [hjeq, ↓reduceIte]
    simp only [hjn1, ↓reduceIte]
    change FDerives Γ ((xor3 (P j) (Q j) (carryBit P Q j.val)).iff .bot) _
    rw [hPj, hQj]
    let σ : Nat → BForm := fun | 0 => carryBit P Q j.val | _ => .bot
    let T : BForm := .imp (BForm.iff (.var 0) .bot) (BForm.iff (xor3 .bot .bot (.var 0)) .bot)
    have ht : FProves (.imp (BForm.iff (carryBit P Q j.val) .bot)
        (BForm.iff (xor3 .bot .bot (carryBit P Q j.val)) .bot)) (10 ^ 12 * (Mc + 1)) :=
      fproves_of_taut7 1 Mc σ T (by decide) (by decide)
        (fun i hi => by match i with | 0 => exact hc1 | _ + 1 => omega)
        (varsLt_of_bool T (by decide))
        (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff, bEval_xor3]; cases v 0 <;> rfl)
    refine (fderives_mp (fderives_weaken Γ ht) hcj).mono ?_
    have hx := bSize_xor3 .bot .bot (carryBit P Q j.val)
    have hlin : 10 * Γ.bSize + 10 * (BForm.iff (carryBit P Q j.val) .bot).bSize +
        10 * (BForm.iff (xor3 .bot .bot (carryBit P Q j.val)) .bot).bSize + 20 ≤
        10 ^ 12 * (Mc + 1) := by dsimp only [BForm.iff, BForm.bSize] at hx ⊢; omega
    have hrc7 := ruleCost7_ge_step' hlin; dsimp only [BForm.bSize]; omega

/-- Single-bit decomposition list of `A : BVec W`. -/
def singleBitList {W : Nat} (A : BVec W) : List (BVec W) :=
  (List.finRange W).map (fun k => singleBitVec W k (A k))

/-- Single-bit decomposition in Frege: `Γ ⊢ A = sumVecsW (singleBitList A)`. -/
theorem frege_vec_decomp {W M : Nat} {Γ : BForm} {A : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hM : 1 ≤ M) :
    FVecEq Γ A (sumVecsW (singleBitList A)) (mulStep W M) := by
  let B := sumBound W W M
  let V := sumStep W W M + vecStep W (addSz W (addSz W B))
  have hM_B : M ≤ B := le_sumBound W W M
  have hB1 : B ≤ addSz W B := (le_addSz W B).1
  have hB2 : addSz W B ≤ addSz W (addSz W B) := (le_addSz W _).1
  have hB_B2 : B ≤ addSz W (addSz W B) := Nat.le_trans hB1 hB2
  have hM_B2 : M ≤ addSz W (addSz W B) := Nat.le_trans hM_B hB_B2
  have hΓB : Γ.bSize ≤ B := Nat.le_trans hΓ hM_B
  have hΓB1 : Γ.bSize ≤ addSz W B := Nat.le_trans hΓB hB1
  have hΓB2 : Γ.bSize ≤ addSz W (addSz W B) := Nat.le_trans hΓB1 hB2
  have hV_B2 : vecStep W (addSz W (addSz W B)) ≤ V := Nat.le_add_left _ _
  have hV_B1 : vecStep W (addSz W B) ≤ V := Nat.le_trans (vecStep_mono hB2) hV_B2
  have hV_B : vecStep W B ≤ V := Nat.le_trans (vecStep_mono hB_B2) hV_B2
  have hV_M : vecStep W M ≤ V := Nat.le_trans (vecStep_mono hM_B2) hV_B2
  have hS_V : sumStep W W M ≤ V := Nat.le_add_right _ _
  have hAB : A.maxSz B := maxSz_mono hA hM_B
  have hAB1 : A.maxSz (addSz W B) := maxSz_mono hAB hB1
  have hAB2 : A.maxSz (addSz W (addSz W B)) := maxSz_mono hAB1 hB2
  have hZ : (zeroVec W).maxSz B := maxSz_mono (maxSz_zeroVec W) (by omega)
  have hAll : ∀ X ∈ singleBitList A, X.maxSz M := by
    intro X hX; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hX
    exact maxSz_singleBitVec k (hA k) hM
  have hlenSBL : (singleBitList A).length = W := by simp [singleBitList]
  have hP_W : prefixVec A W = A := by
    funext j; dsimp only [prefixVec]; simp [j.isLt]
  have hP_0 : prefixVec A 0 = zeroVec W := by
    funext j; dsimp only [prefixVec, zeroVec]; simp
  -- Drop/suffix induction on `d ≤ W`: `addVecW (prefixVec A (W - d)) (sumVecsW (drop (W - d))) = A`.
  have aux : ∀ (d : Nat) (hd : d ≤ W),
      FVecEq Γ (addVecW (prefixVec A (W - d)) (sumVecsW ((singleBitList A).drop (W - d)))) A
        ((d + 1) * (4 * (W + 16)) * V) := by
    intro d hd
    induction d with
    | zero =>
        rw [Nat.sub_zero, hP_W]
        have hdropW : (singleBitList A).drop W = [] := List.drop_eq_nil_of_le (by omega)
        rw [hdropW]
        have hSn : (sumVecsW []).maxSz B :=
          maxSz_sumVecsW_le_sumBound hM (by simp) (fun _ h => by cases h)
        have hnil : FVecEq Γ (sumVecsW []) (zeroVec W) (1 * V) := by
          rw [Nat.one_mul]; exact fveceq_mono (frege_sumVecsW_nil hM hΓ) hV_M
        have s1 := frege_addVecW_cong_u hΓB hAB hAB hSn hZ hV_B (fveceq_refl_u A hΓB hAB hV_B) hnil
        have s2 : FVecEq Γ (addVecW A (zeroVec W)) A (1 * V) := by
          rw [Nat.one_mul]; exact fveceq_mono (frege_addVecW_zeroR_step hΓB hAB (by omega)) hV_B
        have t := fveceq_trans_u (M := B) hΓB1 (maxSz_addVecW_simple hAB hSn)
          (maxSz_addVecW_simple hAB hZ) hAB1 hV_B s1 s2
        refine fveceq_mono t (Nat.mul_le_mul_right V ?_)
        omega
    | succ r ih =>
        have hrW : r ≤ W := by omega
        let k := W - (r + 1)
        have hkW : k < W := by dsimp only [k]; omega
        have hk1 : W - r = k + 1 := by dsimp only [k]; omega
        have hih := ih hrW
        rw [hk1] at hih
        change FVecEq Γ (addVecW (prefixVec A k) (sumVecsW ((singleBitList A).drop k))) A _
        let sk := singleBitVec W ⟨k, hkW⟩ (A ⟨k, hkW⟩)
        let rest := (singleBitList A).drop (k + 1)
        have hdrop : (singleBitList A).drop k = sk :: rest := by
          dsimp only [sk, rest, singleBitList]
          rw [List.drop_eq_getElem_cons (by simp [hkW])]
          simp
        rw [hdrop]
        have hsk : sk.maxSz M := maxSz_singleBitVec ⟨k, hkW⟩ (hA _) hM
        have hskB : sk.maxSz B := maxSz_mono hsk hM_B
        have hrestM : ∀ X ∈ rest, X.maxSz M := fun X hX => hAll X (List.mem_of_mem_drop hX)
        have hrestLen : rest.length ≤ W := by
          dsimp only [rest]; rw [List.length_drop, hlenSBL]; omega
        have hSrest : (sumVecsW rest).maxSz B := maxSz_sumVecsW_le_sumBound hM (by omega) hrestM
        have hScons : (sumVecsW (sk :: rest)).maxSz B :=
          maxSz_sumVecsW_le_sumBound hM (by dsimp only [List.length_cons]; omega)
            (fun X hX => by
              rcases List.mem_cons.mp hX with rfl | hX'
              · exact hsk
              · exact hrestM X hX')
        have hPk : (prefixVec A k).maxSz B := maxSz_mono (maxSz_prefixVec hA hM k) hM_B
        have hPk1 : (prefixVec A (k + 1)).maxSz B := maxSz_mono (maxSz_prefixVec hA hM (k + 1)) hM_B
        -- s1: `sumVecsW (sk :: rest) = addVecW sk (sumVecsW rest)`
        have s1 : FVecEq Γ (sumVecsW (sk :: rest)) (addVecW sk (sumVecsW rest)) (1 * V) := by
          rw [Nat.one_mul]
          exact fveceq_mono (frege_sumVecsW_cons hM hΓ sk rest hsk hrestM)
            (Nat.le_trans (sumStep_mono hrestLen (Nat.le_refl M)) hS_V)
        -- s2: `addVecW (prefixVec A k) (sumVecsW (sk :: rest)) = addVecW (prefixVec A k) (addVecW sk (sumVecsW rest))`
        have s2 := frege_addVecW_cong_u (M := addSz W B) hΓB1
          (maxSz_mono hPk hB1) (maxSz_mono hPk hB1)
          (maxSz_mono hScons hB1) (maxSz_addVecW_simple hskB hSrest) hV_B1
          (fveceq_refl_u _ hΓB1 (maxSz_mono hPk hB1) hV_B1) s1
        -- s3: reassociate `prefixVec A k + (sk + sumVecsW rest)` to `(prefixVec A k + sk) + sumVecsW rest`
        have s3 := fveceq_symm_u (M := addSz W B) hΓB2
          (maxSz_addVecW_simple (maxSz_addVecW_simple hPk hskB) (maxSz_mono hSrest hB1))
          (maxSz_addVecW_simple (maxSz_mono hPk hB1) (maxSz_addVecW_simple hskB hSrest)) hV_B1
          (frege_addVecW_assoc_u hΓB hPk hskB hSrest hV_B)
        -- s4: `addVecW (addVecW (prefixVec A k) sk) (sumVecsW rest) = addVecW (prefixVec A (k + 1)) (sumVecsW rest)`
        have hstep_pk : FVecEq Γ (addVecW (prefixVec A k) sk) (prefixVec A (k + 1)) (1 * V) := by
          rw [Nat.one_mul]
          exact fveceq_mono (frege_prefixVec_add_singleBit hΓ hA hM k hkW) hV_M
        have s4 := frege_addVecW_cong_u (M := addSz W B) hΓB1
          (maxSz_addVecW_simple hPk hskB) (maxSz_mono hPk1 hB1)
          (maxSz_mono hSrest hB1) (maxSz_mono hSrest hB1) hV_B1
          hstep_pk (fveceq_refl_u _ hΓB1 (maxSz_mono hSrest hB1) hV_B1)
        have t1 := fveceq_trans_u (M := addSz W B) hΓB2
          (maxSz_addVecW_simple (maxSz_mono hPk hB1) (maxSz_mono hScons hB1))
          (maxSz_addVecW_simple (maxSz_mono hPk hB1) (maxSz_addVecW_simple hskB hSrest))
          (maxSz_addVecW_simple (maxSz_addVecW_simple hPk hskB) (maxSz_mono hSrest hB1))
          hV_B1 s2 s3
        have t2 := fveceq_trans_u (M := addSz W B) hΓB2
          (maxSz_addVecW_simple (maxSz_mono hPk hB1) (maxSz_mono hScons hB1))
          (maxSz_addVecW_simple (maxSz_addVecW_simple hPk hskB) (maxSz_mono hSrest hB1))
          (maxSz_addVecW_simple (maxSz_mono hPk1 hB1) (maxSz_mono hSrest hB1))
          hV_B1 t1 s4
        have t3 := fveceq_trans_u (M := addSz W B) hΓB2
          (maxSz_addVecW_simple (maxSz_mono hPk hB1) (maxSz_mono hScons hB1))
          (maxSz_addVecW_simple (maxSz_mono hPk1 hB1) (maxSz_mono hSrest hB1))
          hAB2 hV_B1 t2 hih
        refine fveceq_mono t3 (Nat.mul_le_mul_right V ?_)
        have hstep : (r + 1 + 1) * (4 * (W + 16)) =
            (r + 1) * (4 * (W + 16)) + 4 * (W + 16) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
  have hfull := aux W (Nat.le_refl W)
  rw [Nat.sub_self, hP_0, List.drop_zero] at hfull
  have hSall : (sumVecsW (singleBitList A)).maxSz B :=
    maxSz_sumVecsW_le_sumBound hM (by omega) hAll
  have hzl : FVecEq Γ (addVecW (zeroVec W) (sumVecsW (singleBitList A)))
      (sumVecsW (singleBitList A)) (1 * V) := by
    rw [Nat.one_mul]; exact fveceq_mono (frege_addVecW_zeroL hΓB hSall (by omega)) hV_B
  have hfin := fveceq_trans_u (M := B) hΓB1 hAB1 (maxSz_addVecW_simple hZ hSall)
    (maxSz_mono hSall hB1) hV_B
    (fveceq_symm_u (M := B) hΓB1 (maxSz_addVecW_simple hZ hSall) hAB1 hV_B hfull) hzl
  refine fveceq_mono hfin ?_
  let M1 := addSz W (2 * M + 2)
  let M2 := addSz W M1
  have hM_M2 : M ≤ M2 := Nat.le_trans (by omega) (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1)
  have hV_le : V ≤ sumMoveCost W W M2 + vecStep W (addSz W (addSz W (sumBound W W M2))) := by
    dsimp only [V]
    have h1 : sumStep W W M ≤ sumMoveCost W W M2 := by
      dsimp only [sumMoveCost]
      exact Nat.le_trans (sumStep_mono (Nat.le_refl W) hM_M2)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by omega)))
    have h2 : vecStep W (addSz W (addSz W B)) ≤
        vecStep W (addSz W (addSz W (sumBound W W M2))) :=
      vecStep_mono (addSz_mono (addSz_mono (sumBound_mono (Nat.le_refl W) hM_M2)))
    exact Nat.add_le_add h1 h2
  have harith : ∀ (v1 v2 : Nat), v1 ≤ v2 →
      ((W + 1) * (4 * (W + 16)) + 1 + 1 + 1) * v1 ≤ 100 * (W + 16) ^ 5 * v2 := by
    intro v1 v2 hv
    have hp2 : (W + 16) ^ 2 = (W + 16) * (W + 16) := Nat.pow_two _
    have h1 : (W + 1) * (4 * (W + 16)) + 3 ≤ 5 * (W + 16) ^ 2 := by
      rw [hp2]
      have ha : (W + 1) * (4 * (W + 16)) = 4 * ((W + 1) * (W + 16)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (W + 1) 4, Nat.mul_assoc]
      have hb : (W + 1) * (W + 16) ≤ (W + 16) * (W + 16) := Nat.mul_le_mul_right _ (by omega)
      have hc : 3 ≤ (W + 16) * (W + 16) := Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
      omega
    have hpow : (W + 16) ^ 2 ≤ (W + 16) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.mul_le_mul (Nat.le_trans h1 (Nat.mul_le_mul (by omega) hpow)) hv
  dsimp only [mulStep]
  exact harith V _ hV_le

end PNP.BonetPitassiRazCRTModExp
