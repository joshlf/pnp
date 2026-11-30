/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
-/

import PNP.BonetPitassiRazCRTPow

/-!
# Polynomial-Size Frege `prodModPrime` Recurrence and Lagrange CRT Reconstruction

This module builds the choice-free (`[propext, Quot.sound]`) polynomial-size `NC¹` Frege
CRT reconstruction layer atop `BonetPitassiRazCRTPow`:

1. **Uniform-Unit Combinators & `prodModPrime` Cons Recurrence (`fmodeq_trans_u`, `fmodeq_add_u`,
   `fmodeq_mul_u`, `frege_prodModPrime_cons_rem`, `frege_prodModPrime_cons`):**
   Provides uniform `(W + 16) ^ a * U` proof combinators and proves the cons recurrence for
   `prodModPrime W K K_e p (A :: L)`.
2. **Lagrange CRT Reconstruction (`invMod`, `crtCoeff`, `crtReconstruct`,
   `frege_crtReconstruct_spec`):**
   Constructs explicit choice-free modular inverses and CRT Lagrange coefficients from `bezoutPos`,
   and proves in a single loop-free Frege derivation that `crtReconstruct` is `< prodList ps` and
   matches every residue `rs[i]` modulo `ps[i]`.
-/

namespace PNP.BonetPitassiRazCRTRecon

open FregeTreeAndDepth
open PNP.BonetPitassiRazModExpCore
open PNP.BonetPitassiRazCRTModExp
open PNP.BonetPitassiRazModExpProof
open PNP.BonetPitassiRazNumberTheoryCRT
open PNP.BonetPitassiRazModExpCRT
open PNP.BonetPitassiRazSmallPrimes
open PNP.BonetPitassiRazCRTPow

/-! ## Section 1: Uniform-Unit Combinators & `prodModPrime` Cons Recurrence -/

/-- Helper: `addSz W (addSz W M) ≤ barSz W M`. -/
theorem addSz2_le_barSz (W M : Nat) : addSz W (addSz W M) ≤ barSz W M := by
  dsimp only [barSz]
  exact Nat.le_trans (le_mulSz W _).1 (Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1)

/-- Helper: `mulSz W (addSz W (addSz W M)) ≤ barSz W M`. -/
theorem mulSz_addSz2_le_barSz (W M : Nat) : mulSz W (addSz W (addSz W M)) ≤ barSz W M := by
  dsimp only [barSz]
  exact Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1

/-- Helper: `mulSz W M ≤ barSz W M`. -/
theorem mulSz_le_barSz (W M : Nat) : mulSz W M ≤ barSz W M := by
  dsimp only [barSz]
  exact Nat.le_trans (mulSz_mono (Nat.le_trans (le_addSz W M).1 (le_addSz W _).1))
    (Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1)

/-- Helper: four nested `mulSz` applications sit inside two nested `barSz` applications. -/
theorem mulSz4_le_barSz2 (W M : Nat) :
    mulSz W (mulSz W (mulSz W (mulSz W M))) ≤ barSz W (barSz W M) := by
  have h1 : mulSz W M ≤ barSz W M := mulSz_le_barSz W M
  have h2 : mulSz W (mulSz W (mulSz W (mulSz W M))) ≤
      mulSz W (mulSz W (mulSz W (barSz W M))) :=
    mulSz_mono (mulSz_mono (mulSz_mono h1))
  dsimp only [barSz] at h2 ⊢
  exact Nat.le_trans h2
    (mulSz_mono (mulSz_mono (mulSz_mono
      (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1))))

/-- Helper: `M ≤ barSz W (barSz W (barSz W M))`. -/
theorem le_barSz3 (W M : Nat) : M ≤ barSz W (barSz W (barSz W M)) :=
  Nat.le_trans (le_barSz W M).1 (Nat.le_trans (le_barSz W _).1 (le_barSz W _).1)

/-- Helper: `10 ^ 10 * (M + 1) ≤ ruleCost M`. -/
theorem taut_cost_le_ruleCost (M : Nat) : 10 ^ 10 * (M + 1) ≤ ruleCost M := by
  dsimp only [ruleCost]; omega

/-- Helper: `mulStep W M ≤ barStep W M`. -/
theorem mulStep_le_barStep_barSz (W M : Nat) : mulStep W M ≤ barStep W (barSz W M) :=
  Nat.le_trans (mulStep_le_ringStep W M)
    (Nat.le_trans (ringStep_le_barStep (le_barSz W M).1) (barStep_mono (le_barSz W M).1))

/-- Arithmetic helper: `(W + 16) ^ b * (c * (W + 16) ^ a * U) ≤ (W + 16) ^ (a + b + 1) * U` (`c ≤ 16`). -/
theorem pow_mul_small_le {W a b c U : Nat} (hc : c ≤ 16) :
    (W + 16) ^ b * (c * (W + 16) ^ a * U) ≤ (W + 16) ^ (a + b + 1) * U := by
  have hre : (W + 16) ^ b * (c * (W + 16) ^ a * U) = c * (W + 16) ^ (a + b) * U := by
    rw [← Nat.mul_assoc ((W + 16) ^ b), Nat.mul_left_comm ((W + 16) ^ b) c,
        ← Nat.pow_add, Nat.add_comm b a]
  rw [hre]
  have h16 : 16 * (W + 16) ^ (a + b) ≤ (W + 16) ^ (a + b + 1) := bar_16_mul_pow W (a + b)
  exact Nat.mul_le_mul_right U (Nat.le_trans (Nat.mul_le_mul_right _ hc) h16)

/-- Arithmetic helper: `c * (W + 16) ^ a * U ≤ (W + 16) ^ (a + 1) * U` (`c ≤ 16`). -/
theorem small_mul_pow_le {W a c U : Nat} (hc : c ≤ 16) :
    c * (W + 16) ^ a * U ≤ (W + 16) ^ (a + 1) * U := by
  have h16 : 16 * (W + 16) ^ a ≤ (W + 16) ^ (a + 1) := bar_16_mul_pow W a
  exact Nat.mul_le_mul_right U (Nat.le_trans (Nat.mul_le_mul_right _ hc) h16)

/-- Arithmetic helper: `(W + 16) ^ b * ((W + 16) ^ a * U + x) ≤ (W + 16) ^ (a + b + 1) * U` when `x ≤ U`. -/
theorem pow_mul_add_U_le {W a b U x : Nat} (hx : x ≤ U) :
    (W + 16) ^ b * ((W + 16) ^ a * U + x) ≤ (W + 16) ^ (a + b + 1) * U := by
  have hUa : U ≤ (W + 16) ^ a * U := Nat.le_mul_of_pos_left U (Nat.pow_pos (by omega))
  have hin : (W + 16) ^ a * U + x ≤ 2 * (W + 16) ^ a * U := by
    rw [Nat.two_mul, Nat.add_mul]; exact Nat.add_le_add_left (Nat.le_trans hx hUa) _
  exact Nat.le_trans (Nat.mul_le_mul_left _ hin) (pow_mul_small_le (by omega))

/-- Pull back a Frege derivation along `FDerives Γ' Γ S₁`. -/
theorem fderives_pullback {Γ' Γ φ : BForm} {M S₁ S₂ : Nat}
    (hΓ' : Γ'.bSize ≤ M) (hΓ : Γ.bSize ≤ M) (hφ : φ.bSize ≤ M)
    (h1 : FDerives Γ' Γ S₁) (h2 : FDerives Γ φ S₂) :
    FDerives Γ' φ (S₁ + S₂ + ruleCost M) := by
  let σ : Nat → BForm := fun | 0 => Γ' | 1 => Γ | 2 => φ | _ => .bot
  let T : BForm := .imp (.imp (.var 0) (.var 1)) (.imp (.imp (.var 1) (.var 2)) (.imp (.var 0) (.var 2)))
  have ht : FProves (.imp (.imp Γ' Γ) (.imp (.imp Γ φ) (.imp Γ' φ))) (10 ^ 10 * (M + 1)) :=
    fproves_of_small_taut 3 M σ T (by decide) (by decide)
      (fun i hi => by match i with | 0 => exact hΓ' | 1 => exact hΓ | 2 => exact hφ | _ + 3 => omega)
      (varsLt_of_bool T (by decide))
      (fun v => by simp only [T, BForm.bEval]; cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)
  refine (fproves_mp (fproves_mp ht h1) h2).mono ?_
  dsimp only [ruleCost, BForm.bSize]; omega

/-- Pull back `FVecEq Γ A B S₂` along `FDerives Γ' Γ S₁`. -/
theorem fveceq_pullback {W M S₁ S₂ : Nat} {Γ' Γ : BForm} {A B : BVec W}
    (hΓ' : Γ'.bSize ≤ M) (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M)
    (h1 : FDerives Γ' Γ S₁) (h2 : FVecEq Γ A B S₂) :
    FVecEq Γ' A B (S₁ + S₂ + ruleCost (4 * M + 5)) := fun j =>
  fderives_pullback (M := 4 * M + 5) (by omega) (by omega)
    (by have := hA j; have := hB j; dsimp only [BForm.iff, BForm.bSize]; omega) h1 (h2 j)

/-- Pull back `ZeroAbove Γ A K S₂` along `FDerives Γ' Γ S₁`. -/
theorem zeroAbove_pullback {W M K S₁ S₂ : Nat} {Γ' Γ : BForm} {A : BVec W}
    (hΓ' : Γ'.bSize ≤ M) (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M)
    (h1 : FDerives Γ' Γ S₁) (h2 : ZeroAbove Γ A K S₂) :
    ZeroAbove Γ' A K (S₁ + S₂ + ruleCost (4 * M + 5)) := fun j hj =>
  fderives_pullback (M := 4 * M + 5) (by omega) (by omega)
    (by have := hA j; dsimp only [BForm.iff, BForm.bSize]; omega) h1 (h2 j hj)

/-- Pull back `FModEq Γ m K M_Q A B S₂` along `FDerives Γ' Γ S₁`. -/
def fmodeq_pullback {W M M_Q K S₁ S₂ m : Nat} {Γ' Γ : BForm} {A B : BVec W}
    (hΓ' : Γ'.bSize ≤ M) (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M)
    (hMQ : M_Q ≤ M) (hM : 1 ≤ M)
    (h1 : FDerives Γ' Γ S₁) (h2 : FModEq Γ m K M_Q A B S₂) :
    FModEq Γ' m K M_Q A B (S₁ + S₂ + ruleCost (4 * addSz W (mulSz W M) + 5)) :=
  let M1 := addSz W (mulSz W M)
  have hM_M1 : M ≤ M1 := Nat.le_trans (le_mulSz W M).1 (le_addSz W _).1
  have hCm : (constVec W m).maxSz M := maxSz_mono (maxSz_constVec W m) hM
  have hQ1 : h2.Q₁.maxSz M := maxSz_mono h2.hQ₁ hMQ
  have hQ2 : h2.Q₂.maxSz M := maxSz_mono h2.hQ₂ hMQ
  ⟨h2.Q₁, h2.Q₂, h2.hQ₁, h2.hQ₂,
   zeroAbove_mono (zeroAbove_pullback (M := M) hΓ' hΓ hQ1 h1 h2.hzQ₁) (Nat.le_refl K)
     (Nat.add_le_add_left (ruleCost_mono (by omega)) _),
   zeroAbove_mono (zeroAbove_pullback (M := M) hΓ' hΓ hQ2 h1 h2.hzQ₂) (Nat.le_refl K)
     (Nat.add_le_add_left (ruleCost_mono (by omega)) _),
   fveceq_pullback (M := M1) (Nat.le_trans hΓ' hM_M1) (Nat.le_trans hΓ hM_M1)
     (maxSz_addVecW_simple (maxSz_mono hA (le_mulSz W M).1) (maxSz_mulVecW_simple hQ1 hCm))
     (maxSz_addVecW_simple (maxSz_mono hB (le_mulSz W M).1) (maxSz_mulVecW_simple hQ2 hCm))
     h1 h2.heq⟩

/-- Helper: weaken `FVecEq Γ A B S` to `Γ.and χ` with additive `ruleCost M` overhead. -/
theorem fveceq_weaken_andL {W M S : Nat} {Γ χ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hχ : χ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M)
    (h : FVecEq Γ A B S) : FVecEq (Γ.and χ) A B (S + ruleCost M) := fun j =>
  (fderives_syl (fderives_andEL (fderives_id (.and Γ χ))) (h j)).mono (by
    have := hA j; have := hB j; dsimp only [ruleCost, BForm.iff, BForm.bSize]; omega)

/-- Uniform-unit `FVecEq` transitivity: `(W + 16) ^ a * U` and `(W + 16) ^ b * U` yield `max a b + 1`. -/
theorem fveceq_trans_u {W M a b U : Nat} {Γ : BForm} {A B C : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M)
    (hrc : ruleCost M ≤ U)
    (h1 : FVecEq Γ A B ((W + 16) ^ a * U)) (h2 : FVecEq Γ B C ((W + 16) ^ b * U)) :
    FVecEq Γ A C ((W + 16) ^ (max a b + 1) * U) := by
  refine fveceq_mono (fveceq_trans hΓ hA hB hC h1 h2) ?_
  let d := max a b
  have ha : (W + 16) ^ a * U ≤ (W + 16) ^ d * U := Nat.mul_le_mul_right U (bar_pow_le (Nat.le_max_left a b))
  have hb : (W + 16) ^ b * U ≤ (W + 16) ^ d * U := Nat.mul_le_mul_right U (bar_pow_le (Nat.le_max_right a b))
  have hUd : U ≤ (W + 16) ^ d * U := Nat.le_mul_of_pos_left U (Nat.pow_pos (by omega))
  have h3 : ∀ x : Nat, x + x + x = 3 * x := fun _ => by omega
  have hle := Nat.add_le_add (Nat.add_le_add ha hb) (Nat.le_trans hrc hUd)
  rw [h3, ← Nat.mul_assoc 3] at hle
  exact Nat.le_trans hle (small_mul_pow_le (by omega))

/-- Uniform-unit `FVecEq` symmetry: `(W + 16) ^ a * U` yields `(W + 16) ^ (a + 1) * U`. -/
theorem fveceq_symm_u {W M a U : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hrc : ruleCost M ≤ U)
    (h : FVecEq Γ A B ((W + 16) ^ a * U)) : FVecEq Γ B A ((W + 16) ^ (a + 1) * U) := by
  refine fveceq_mono (fveceq_symm hΓ hA hB h) ?_
  have hUa : U ≤ (W + 16) ^ a * U := Nat.le_mul_of_pos_left U (Nat.pow_pos (by omega))
  have hle : (W + 16) ^ a * U + ruleCost M ≤ 2 * (W + 16) ^ a * U := by
    rw [Nat.two_mul, Nat.add_mul]; exact Nat.add_le_add_left (Nat.le_trans hrc hUa) _
  exact Nat.le_trans hle (small_mul_pow_le (by omega))

/-- Uniform-unit `FVecEq` lifting into `FModEq`: `(W + 16) ^ a * U` yields `(W + 16) ^ (a + 2) * U`. -/
def fmodeq_of_fveceq_u {W M K a U m : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hM : 1 ≤ M)
    (hrc : ruleCost (mulSz W M) ≤ U) (hvs : vecStep W (mulSz W M) ≤ U)
    (h : FVecEq Γ A B ((W + 16) ^ a * U)) :
    FModEq Γ m K M A B ((W + 16) ^ (a + 2) * U) :=
  fmodeq_mono (fmodeq_of_fveceq m hΓ hA hB hM h) (Nat.zero_le K) hM (by
    have hUa : U ≤ (W + 16) ^ a * U := Nat.le_mul_of_pos_left U (Nat.pow_pos (by omega))
    have hs1 : (W + 16) ^ a * U + ruleCost (mulSz W M) ≤ 2 * (W + 16) ^ a * U := by
      rw [Nat.two_mul, Nat.add_mul]; exact Nat.add_le_add_left (Nat.le_trans hrc hUa) _
    have hs2 : (W + 12) * ((W + 16) ^ a * U + ruleCost (mulSz W M)) ≤
        2 * (W + 16) ^ (a + 1) * U := by
      refine Nat.le_trans (Nat.mul_le_mul (show W + 12 ≤ W + 16 by omega) hs1) ?_
      rw [← Nat.mul_assoc (W + 16), Nat.mul_left_comm (W + 16) 2, Nat.mul_comm (W + 16), ← Nat.pow_succ]
      exact Nat.le_refl _
    have hUa1 : U ≤ (W + 16) ^ (a + 1) * U := Nat.le_mul_of_pos_left U (Nat.pow_pos (by omega))
    have h3 : ∀ x : Nat, 2 * x + x = 3 * x := fun _ => by omega
    have hle := Nat.add_le_add hs2 (Nat.le_trans hvs hUa1)
    rw [Nat.mul_assoc 2] at hle
    have hle' : _ ≤ 3 * ((W + 16) ^ (a + 1) * U) := Nat.le_trans hle (Nat.le_of_eq (h3 _))
    rw [← Nat.mul_assoc 3] at hle'
    exact Nat.le_trans hle' (small_mul_pow_le (by omega)))

/-- Uniform-unit `FModEq` symmetry: `(W + 16) ^ a * U` yields `(W + 16) ^ (a + 1) * U`. -/
def fmodeq_symm_u {W M K a U m : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hM : 1 ≤ M)
    (hrc : ruleCost (addSz W (mulSz W M)) ≤ U)
    (h : FModEq Γ m K M A B ((W + 16) ^ a * U)) :
    FModEq Γ m K M B A ((W + 16) ^ (a + 1) * U) :=
  fmodeq_mono (fmodeq_symm hΓ hA hB hM (Nat.le_refl M) h) (Nat.le_refl K) (Nat.le_refl M) (by
    have hUa : U ≤ (W + 16) ^ a * U := Nat.le_mul_of_pos_left U (Nat.pow_pos (by omega))
    have hle : (W + 16) ^ a * U + ruleCost (addSz W (mulSz W M)) ≤ 2 * (W + 16) ^ a * U := by
      rw [Nat.two_mul, Nat.add_mul]; exact Nat.add_le_add_left (Nat.le_trans hrc hUa) _
    exact Nat.le_trans hle (small_mul_pow_le (by omega)))

/-- Uniform-unit `FModEq` transitivity: `(W + 16) ^ a * U` and `(W + 16) ^ b * U` yield `max a b + 9`. -/
def fmodeq_trans_u {W M K a b U m : Nat} {Γ : BForm} {A B C : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M) (hM : 1 ≤ M)
    (hbar : barStep W (mulSz W (addSz W M)) ≤ U)
    (h1 : FModEq Γ m K M A B ((W + 16) ^ a * U))
    (h2 : FModEq Γ m K M B C ((W + 16) ^ b * U)) :
    FModEq Γ m (K + 1) (addSz W M) A C ((W + 16) ^ (max a b + 9) * U) :=
  let d := max a b
  have h1' := fmodeq_mono h1 (Nat.le_refl K) (Nat.le_refl M) (Nat.mul_le_mul_right U (bar_pow_le (Nat.le_max_left a b)))
  have h2' := fmodeq_mono h2 (Nat.le_refl K) (Nat.le_refl M)
    (Nat.mul_le_mul_right U (bar_pow_le (Nat.le_max_right a b)))
  fmodeq_mono (fmodeq_trans hΓ hA hB hC hM h1' h2') (Nat.le_refl _) (Nat.le_refl _)
    (pow_mul_add_U_le (a := d) (b := 8) hbar)

/-- Uniform-unit `FModEq` addition congruence: `(W + 16) ^ a * U` and `(W + 16) ^ b * U` yield `max a b + 9`. -/
def fmodeq_add_u {W M K a b U m : Nat} {Γ : BForm} {A B C D : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M) (hD : D.maxSz M) (hM : 1 ≤ M)
    (hbar : barStep W (mulSz W (addSz W M)) ≤ U)
    (h1 : FModEq Γ m K M A B ((W + 16) ^ a * U))
    (h2 : FModEq Γ m K M C D ((W + 16) ^ b * U)) :
    FModEq Γ m (K + 1) (addSz W M) (addVecW A C) (addVecW B D) ((W + 16) ^ (max a b + 9) * U) :=
  let d := max a b
  have h1' := fmodeq_mono h1 (Nat.le_refl K) (Nat.le_refl M) (Nat.mul_le_mul_right U (bar_pow_le (Nat.le_max_left a b)))
  have h2' := fmodeq_mono h2 (Nat.le_refl K) (Nat.le_refl M)
    (Nat.mul_le_mul_right U (bar_pow_le (Nat.le_max_right a b)))
  fmodeq_mono (fmodeq_add hΓ hA hB hC hD hM h1' h2') (Nat.le_refl _) (Nat.le_refl _)
    (Nat.le_trans (pow_mul_add_U_le (a := d) (b := 6) hbar)
      (Nat.mul_le_mul_right U (bar_pow_le (by omega))))

/-- Uniform-unit `FModEq` multiplication congruence: yields `max (max a b) c + 19`. -/
def fmodeq_mul_u {W M K K_B K_C a b c U m : Nat} {Γ : BForm} {A B C D : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M) (hD : D.maxSz M) (hM : 1 ≤ M)
    (hbar : barStep W (barSz W M) ≤ U)
    (hzB : ZeroAbove Γ B K_B ((W + 16) ^ c * U))
    (hzC : ZeroAbove Γ C K_C ((W + 16) ^ c * U))
    (h1 : FModEq Γ m K M A B ((W + 16) ^ a * U))
    (h2 : FModEq Γ m K M C D ((W + 16) ^ b * U)) :
    FModEq Γ m (K + K_B + K_C + 1) (addSz W (mulSz W M)) (mulVecW A C) (mulVecW B D)
      ((W + 16) ^ (max (max a b) c + 19) * U) :=
  let d := max (max a b) c
  have h1' := fmodeq_mono h1 (Nat.le_refl K) (Nat.le_refl M)
    (Nat.mul_le_mul_right U (bar_pow_le (Nat.le_trans (Nat.le_max_left a b) (Nat.le_max_left _ c))))
  have h2' := fmodeq_mono h2 (Nat.le_refl K) (Nat.le_refl M)
    (Nat.mul_le_mul_right U (bar_pow_le (Nat.le_trans (Nat.le_max_right a b) (Nat.le_max_left _ c))))
  have hzB' := zeroAbove_mono hzB (Nat.le_refl K_B) (Nat.mul_le_mul_right U (bar_pow_le (Nat.le_max_right _ c)))
  have hzC' := zeroAbove_mono hzC (Nat.le_refl K_C) (Nat.mul_le_mul_right U (bar_pow_le (Nat.le_max_right _ c)))
  fmodeq_mono (fmodeq_mul hΓ hA hB hC hD hM hzB' hzC' h1' h2') (Nat.le_refl _) (Nat.le_refl _)
    (pow_mul_add_U_le (a := d) (b := 18) hbar)

/-- Uniform-unit `mulVecW` congruence: `(W + 16) ^ a * U` and `(W + 16) ^ b * U` yield `max a b + 4`. -/
theorem frege_mulVecW_cong_pow {W M a b U : Nat} {Γ : BForm} {A A' B B' : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hA' : A'.maxSz M)
    (hB : B.maxSz M) (hB' : B'.maxSz M) (hM : 1 ≤ M) (hms : mulStep W M ≤ U)
    (h1 : FVecEq Γ A A' ((W + 16) ^ a * U)) (h2 : FVecEq Γ B B' ((W + 16) ^ b * U)) :
    FVecEq Γ (mulVecW A B) (mulVecW A' B') ((W + 16) ^ (max a b + 4) * U) := by
  refine fveceq_mono (frege_mulVecW_cong hΓ hA hA' hB hB' hM h1 h2) ?_
  let d := max a b
  have hsum : (W + 16) ^ a * U + (W + 16) ^ b * U ≤ 2 * (W + 16) ^ d * U := by
    rw [Nat.two_mul, Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right U (bar_pow_le (Nat.le_max_left a b)))
      (Nat.mul_le_mul_right U (bar_pow_le (Nat.le_max_right a b)))
  have hcoef : (W + 4) * (W + 12) ^ 2 ≤ (W + 16) ^ 3 := by
    rw [show (3 : Nat) = 1 + 2 from rfl, Nat.pow_add, Nat.pow_one]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
  have hp1 : (W + 4) * (W + 12) ^ 2 * ((W + 16) ^ a * U + (W + 16) ^ b * U) ≤
      2 * (W + 16) ^ (d + 3) * U := by
    refine Nat.le_trans (Nat.mul_le_mul hcoef hsum) ?_
    rw [← Nat.mul_assoc ((W + 16) ^ 3), Nat.mul_left_comm ((W + 16) ^ 3) 2,
        ← Nat.pow_add, Nat.add_comm 3 d]
    exact Nat.le_refl _
  have hUd3 : U ≤ (W + 16) ^ (d + 3) * U := Nat.le_mul_of_pos_left U (Nat.pow_pos (by omega))
  have h3 : ∀ x : Nat, 2 * x + x = 3 * x := fun _ => by omega
  have hle := Nat.add_le_add hp1 (Nat.le_trans hms hUd3)
  rw [Nat.mul_assoc 2] at hle
  have hle' : _ ≤ 3 * ((W + 16) ^ (d + 3) * U) := Nat.le_trans hle (Nat.le_of_eq (h3 _))
  rw [← Nat.mul_assoc 3] at hle'
  exact Nat.le_trans hle' (small_mul_pow_le (a := d + 3) (by omega))

/-- Extended base cost unit for `prodModPrime` cons-step derivations. -/
def prodConsBase (W Llen p M S₀ : Nat) : Nat :=
  let M_p := prodModPrimeSz W Llen p M
  S₀ + prodPrimeBase W Llen p M +
    barStep W (barSz W (barSz W (barSz W (addSz W (addSz W M_p)))))

/-- Uniform polynomial cost unit for `prodModPrime` cons-step derivations. -/
def prodConsUnit (W Llen p M S₀ : Nat) : Nat :=
  (p + 2) ^ 6 * (Llen + 2) ^ 2 * prodConsBase W Llen p M S₀

/-- Monotonicity of `prodPrimeBase` in `Llen`. -/
theorem prodPrimeBase_mono_len {W L₁ L₂ p M : Nat} (h : L₁ ≤ L₂) :
    prodPrimeBase W L₁ p M ≤ prodPrimeBase W L₂ p M := by
  dsimp only [prodPrimeBase]
  exact Nat.add_le_add (sumStep_mono (by omega) (Nat.le_refl _))
    (barStep_mono (barSz_mono (mulSz_mono (mulSz_mono (addSz_mono (addSz_mono
      (prodModPrimeSz_mono_len h)))))))

/-- Helper: `M_r = addSz W (mulSz W (mulSz W M)) ≤ prodModPrimeSz W Llen p M` (`1 ≤ p`). -/
theorem mr_le_prodModPrimeSz (W Llen p M : Nat) (hp : 1 ≤ p) :
    addSz W (mulSz W (mulSz W M)) ≤ prodModPrimeSz W Llen p M := by
  let M_r := addSz W (mulSz W (mulSz W M))
  have h1 : M_r ≤ addSz W M_r := (le_addSz W M_r).1
  have h2 : addSz W M_r ≤ p * addSz W M_r := Nat.le_mul_of_pos_left _ hp
  have h3 : p * addSz W M_r ≤ sumBound W Llen (p * addSz W M_r) := le_sumBound W Llen _
  have h4 : sumBound W Llen (p * addSz W M_r) ≤ prodModPrimeSz W Llen p M := by
    have h4a : sumBound W Llen (p * addSz W M_r) ≤
        addSz W (mulSz W (mulSz W (sumBound W Llen (p * addSz W M_r)))) :=
      Nat.le_trans (le_mulSz W _).1 (Nat.le_trans (le_mulSz W _).1 (le_addSz W _).1)
    have h4b : addSz W (mulSz W (mulSz W (sumBound W Llen (p * addSz W M_r)))) ≤
        p * addSz W (addSz W (mulSz W (mulSz W (sumBound W Llen (p * addSz W M_r))))) :=
      Nat.le_trans (le_addSz W _).1 (Nat.le_mul_of_pos_left _ hp)
    dsimp only [prodModPrimeSz, M_r] at h4b ⊢
    exact Nat.le_trans h4a (Nat.le_trans h4b (by omega))
  exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 h4))

/-- Helper: `M ≤ prodModPrimeSz W Llen p M` (`1 ≤ p`). -/
theorem le_prodModPrimeSz (W Llen p M : Nat) (hp : 1 ≤ p) :
    M ≤ prodModPrimeSz W Llen p M :=
  Nat.le_trans (le_mulSz W M).1
    (Nat.le_trans (le_mulSz W _).1
      (Nat.le_trans (le_addSz W _).1 (mr_le_prodModPrimeSz W Llen p M hp)))

/-- Helper: `eqVec (remConst W K p A) (zeroVec W)` has size `≤ prodModPrimeSz W (Llen + 1) p M`. -/
theorem bSize_remConst_eq_zero_le_prodModPrimeSz {W M K Llen p : Nat} {A : BVec W}
    (hA : A.maxSz M) (hM : 1 ≤ M) :
    (eqVec (remConst W K p A) (zeroVec W)).bSize ≤ prodModPrimeSz W (Llen + 1) p M := by
  let M_r := addSz W (mulSz W (mulSz W M))
  have h1 : (eqVec (remConst W K p A) (zeroVec W)).bSize ≤ W * (4 * M_r + 4) + 1 :=
    bSize_eqVec_le (maxSz_remConst hA hM K p) (maxSz_mono (maxSz_zeroVec W) (le_addSz W _).2)
  have h2 : W * (4 * M_r + 4) + 1 ≤ addSz W M_r := by
    dsimp only [addSz]
    have hW : W * (4 * M_r + 4) ≤ W * (16 * (M_r + 2)) := Nat.mul_le_mul_left W (by omega)
    have hre : 16 * (W + 2) * (M_r + 2) = W * (16 * (M_r + 2)) + 2 * (16 * (M_r + 2)) := by
      rw [Nat.mul_comm 16 (W + 2), Nat.mul_assoc, Nat.add_mul W 2]
    omega
  have h3 : addSz W M_r ≤ (Llen + 1 + 1) * addSz W M_r := Nat.le_mul_of_pos_left _ (by omega)
  dsimp only [prodModPrimeSz, M_r] at h1 h2 h3 ⊢; omega

/-- Helper: `hasZeroMod W K p L` has size `≤ prodModPrimeSz W L.length p M`. -/
theorem bSize_hasZeroMod_le_prodModPrimeSz {W M K p : Nat} {L : List (BVec W)}
    (hL : ∀ X ∈ L, X.maxSz M) (hM : 1 ≤ M) :
    (hasZeroMod W K p L).bSize ≤ prodModPrimeSz W L.length p M := by
  have h1 := bSize_hasZeroMod_le (K := K) (p := p) hL hM
  dsimp only [prodModPrimeSz]; omega

/-- Helper: `powPrimVec` of the `dlogSumVec` remainder has size `≤ prodModPrimeSz W L.length p M`. -/
theorem maxSz_powPrim_dlogSum {W M K K_e p : Nat} {L : List (BVec W)}
    (hL : ∀ X ∈ L, X.maxSz M) (hM : 1 ≤ M) (hp : 1 ≤ p) :
    (powPrimVec W p (remConst W K_e (p - 1) (dlogSumVec W K p L))).maxSz
      (prodModPrimeSz W L.length p M) := by
  let M_r := addSz W (mulSz W (mulSz W M))
  let M_dl := p * addSz W M_r
  have hMdl1 : 1 ≤ M_dl := Nat.le_trans (le_addSz W M_r).2 (Nat.le_mul_of_pos_left _ hp)
  have hdl : ∀ X ∈ L.map (fun Y => dlogVec W p (remConst W K p Y)), X.maxSz M_dl := by
    intro X hX; rcases List.mem_map.mp hX with ⟨Y, hY, rfl⟩
    exact maxSz_dlogVec_simple (maxSz_remConst (hL Y hY) hM K p) (le_addSz W _).2 hp
  have hs : (dlogSumVec W K p L).maxSz (sumBound W L.length M_dl) :=
    maxSz_sumVecsW_le_sumBound hMdl1 (by simp) hdl
  have hE := maxSz_remConst hs (Nat.le_trans hMdl1 (le_sumBound W L.length M_dl)) K_e (p - 1)
  exact maxSz_mono (maxSz_powPrimVec_simple hE (le_addSz W _).2 hp)
    (pow_le_prodModPrimeSz W L.length p M)

/-- Helper: `fveceq_of_eqVec` linear overhead sits inside `(W + 16) ^ 2 * ruleCost M`. -/
theorem fveceq_of_eqVec_overhead_le (W M : Nat) :
    100 * (W + 1) * (W * (4 * M + 4) + 4 * M + 6) ≤ (W + 16) ^ 2 * ruleCost M := by
  have h1 : W * (4 * M + 4) + 4 * M + 6 ≤ (W + 2) * (4 * M + 6) := by
    rw [Nat.add_mul W 2, Nat.two_mul]
    have : W * (4 * M + 4) ≤ W * (4 * M + 6) := Nat.mul_le_mul_left W (by omega)
    omega
  have h2 : 100 * (4 * M + 6) ≤ ruleCost M := by dsimp only [ruleCost]; omega
  calc 100 * (W + 1) * (W * (4 * M + 4) + 4 * M + 6)
      ≤ 100 * (W + 1) * ((W + 2) * (4 * M + 6)) := Nat.mul_le_mul_left _ h1
    _ = ((W + 1) * (W + 2)) * (100 * (4 * M + 6)) := by
        rw [Nat.mul_comm 100 (W + 1), Nat.mul_assoc (W + 1),
            Nat.mul_left_comm 100 (W + 2), ← Nat.mul_assoc (W + 1)]
    _ ≤ (W + 16) ^ 2 * ruleCost M := by
        rw [Nat.pow_two]; exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) h2

/-- Shared combiner for zero-factor branches of `frege_prodModPrime_cons_rem`. -/
private theorem prodModPrime_cons_zero_combine {W M_top U K p : Nat} {Γ' : BForm}
    {P_c R_A P_L : BVec W}
    (hΓ' : Γ'.bSize ≤ M_top) (hPc : P_c.maxSz M_top) (hRA : R_A.maxSz M_top) (hPL : P_L.maxSz M_top)
    (htop1 : 1 ≤ M_top) (hp : 1 ≤ p) (hpK : p < 2 ^ K) (hKW : 4 * K + 8 ≤ W)
    (hBar : barStep W (barSz W (barSz W (barSz W (addSz W M_top)))) ≤ U)
    (hPc_z : FVecEq Γ' P_c (zeroVec W) ((W + 16) ^ 1 * U))
    (hmul_z : FVecEq Γ' (mulVecW R_A P_L) (constVec W 0) ((W + 16) ^ 8 * U)) :
    FVecEq Γ' P_c (remConst W K p (mulVecW R_A P_L)) ((W + 16) ^ 91 * U) := by
  let M_top2 := addSz W M_top
  let M_mul := mulSz W M_top
  let M_rem := addSz W (mulSz W (mulSz W M_mul))
  have htop_top2 : M_top ≤ M_top2 := (le_addSz W M_top).1
  have hmul1 : 1 ≤ M_mul := Nat.le_trans htop1 (le_mulSz W M_top).1
  have htop_rem : M_top ≤ M_rem :=
    Nat.le_trans (le_mulSz W M_top).1 (Nat.le_trans (le_mulSz W _).1
      (Nat.le_trans (le_mulSz W _).1 (le_addSz W _).1))
  have hrem1 : 1 ≤ M_rem := Nat.le_trans htop1 htop_rem
  have hM_mul_sz : (mulVecW R_A P_L).maxSz M_mul := maxSz_mulVecW_simple hRA hPL
  have hRprod_sz : (remConst W K p (mulVecW R_A P_L)).maxSz M_rem :=
    maxSz_remConst hM_mul_sz hmul1 K p
  have hdiv_mul : divConstUnit W (mulSz W M_mul) 0 ≤ U := by
    have h1 : mulSz W (mulSz W (mulSz W M_mul)) ≤ barSz W (barSz W M_top2) :=
      Nat.le_trans (mulSz_mono (mulSz_mono (mulSz_mono (mulSz_mono htop_top2))))
        (mulSz4_le_barSz2 W M_top2)
    dsimp only [divConstUnit]; rw [Nat.zero_add]; exact Nat.le_trans (barStep_mono (barSz_mono h1)) hBar
  have hrc_rem : ruleCost M_rem ≤ U := by
    have hMrem_sz : M_rem ≤ barSz W (barSz W M_top2) :=
      Nat.le_trans (addSz_le_mulSz W _)
        (Nat.le_trans (mulSz_mono (mulSz_mono (mulSz_mono (mulSz_mono htop_top2))))
          (mulSz4_le_barSz2 W M_top2))
    exact Nat.le_trans (ruleCost_le_barStep (Nat.le_trans hMrem_sz
      (Nat.le_trans (le_barSz W _).1 (Nat.le_trans (le_barSz W _).1 (le_addSz W _).1)))) hBar
  have hrem_z := frege_remConst_eq_const_of_fveceq (M := M_mul)
    (Nat.le_trans hΓ' (le_mulSz W M_top).1) hM_mul_sz hmul1 hp hpK (Nat.pow_pos (by omega)) hKW hmul_z
  rw [Nat.zero_mod, constVec_zero_eq_zeroVec W] at hrem_z
  have hrem_z_U : FVecEq Γ' (remConst W K p (mulVecW R_A P_L)) (zeroVec W) ((W + 16) ^ 89 * U) :=
    fveceq_mono hrem_z (pow_mul_add_U_le (a := 8) (b := 80) hdiv_mul)
  exact fveceq_mono (fveceq_trans_u (M := M_rem) (Nat.le_trans hΓ' htop_rem) (maxSz_mono hPc htop_rem)
    (maxSz_mono (maxSz_zeroVec W) hrem1) hRprod_sz hrc_rem hPc_z
    (fveceq_symm_u (Nat.le_trans hΓ' htop_rem) hRprod_sz (maxSz_mono (maxSz_zeroVec W) hrem1) hrc_rem hrem_z_U))
    (Nat.mul_le_mul_right U (bar_pow_le (by omega)))

/-- Pointwise nonzero case `(r, e)` of `frege_prodModPrime_cons_rem` (`1 ≤ r < p`, `e < p - 1`). -/
private theorem prodModPrime_cons_nonzero_case {W M M_p B0 U K K_p K_e p r e : Nat}
    {Γ : BForm} (A : BVec W) (L : List (BVec W))
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hL : ∀ X ∈ L, X.maxSz M) (hM : 1 ≤ M)
    (hp : IsPrime p) (hpKp : p ≤ 2 ^ K_p) (hpKe : p < 2 ^ K_e)
    (hKpKe : K_p + (L.length + 1) ≤ K_e) (h2KpK : 2 * K_p ≤ K)
    (hKW : 4 * K + 8 ≤ W) (hKeW : 4 * K_e + 18 ≤ W)
    (hr1 : 1 ≤ r) (hrp : r < p) (hep : e < p - 1)
    (hMp : prodModPrimeSz W (L.length + 1) p M ≤ M_p)
    (hB0 : prodPrimeBase W (L.length + 1) p M ≤ B0)
    (hB0_U : (p + 2) ^ 2 * (L.length + 3) * B0 ≤ U)
    (hBar_U : (p + 2) ^ 2 * barStep W (barSz W (barSz W (barSz W (addSz W (addSz W M_p))))) ≤ U) :
    let R_A := remConst W K p A
    let E_L := remConst W K_e (p - 1) (dlogSumVec W K p L)
    let Γ₃ := (Γ.and (eqVec R_A (zeroVec W)).neg).and (hasZeroMod W K p L).neg
    let Γ₃re := (Γ₃.and (eqVec R_A (constVec W r))).and (eqVec E_L (constVec W e))
    FVecEq Γ₃re (prodModPrime W K K_e p (A :: L))
      (remConst W K p (mulVecW R_A (prodModPrime W K K_e p L))) ((W + 16) ^ 163 * U) := by
  intro R_A E_L Γ₃ Γ₃re
  have hp2 := hp.1
  have hKp1 : 1 ≤ K_p := by cases K_p with | zero => simp at hpKp; omega | succ _ => omega
  have hpK : p < 2 ^ K := by
    have h1 : 2 ^ K_p < 2 ^ (K_p + 1) := by
      rw [Nat.pow_succ]; have := Nat.pow_pos (a := 2) (n := K_p) (by omega); omega
    exact Nat.lt_of_le_of_lt hpKp (Nat.lt_of_lt_of_le h1 (two_pow_le_two_pow (by omega)))
  have hpW : p < 2 ^ W := Nat.lt_of_lt_of_le hpK (two_pow_le_two_pow (by omega))
  let M_r := addSz W (mulSz W (mulSz W M))
  let M_dl := p * addSz W M_r
  let M_sum := sumBound W (L.length + 1) M_dl
  let M_sumL := sumBound W L.length M_dl
  let M_e := addSz W (mulSz W (mulSz W M_sum))
  let M_top := addSz W M_p
  let M_top2 := addSz W M_top
  let M_top3 := addSz W M_top2
  let M_mul := mulSz W M_top2
  let M_rem := addSz W (mulSz W (mulSz W M_mul))
  have hMp_top : M_p ≤ M_top := (le_addSz W M_p).1
  have htop_top2 : M_top ≤ M_top2 := (le_addSz W M_top).1
  have htop2_top3 : M_top2 ≤ M_top3 := (le_addSz W M_top2).1
  have hM_Mp : M ≤ M_p := Nat.le_trans (le_prodModPrimeSz W (L.length + 1) p M (by omega)) hMp
  have hM_top : M ≤ M_top := Nat.le_trans hM_Mp hMp_top
  have htop1 : 1 ≤ M_top := Nat.le_trans hM hM_top
  have htop2_1 : 1 ≤ M_top2 := Nat.le_trans htop1 htop_top2
  have hmul1 : 1 ≤ M_mul := Nat.le_trans htop2_1 (le_mulSz W M_top2).1
  have htop2_rem : M_top2 ≤ M_rem :=
    Nat.le_trans (le_mulSz W M_top2).1 (Nat.le_trans (le_mulSz W _).1
      (Nat.le_trans (le_mulSz W _).1 (le_addSz W _).1))
  have hAL : ∀ X ∈ A :: L, X.maxSz M := fun X hX => by
    rcases List.mem_cons.mp hX with rfl | hX'; exact hA; exact hL X hX'
  have hMr_Mp : M_r ≤ M_p := Nat.le_trans (mr_le_prodModPrimeSz W (L.length + 1) p M (by omega)) hMp
  have hMdl_Msum : M_dl ≤ M_sum := le_sumBound W (L.length + 1) M_dl
  have hMsumL_Msum : M_sumL ≤ M_sum := sumBound_mono (Nat.le_succ L.length) (Nat.le_refl M_dl)
  have hMe_Mp : M_e ≤ M_p := Nat.le_trans (me_le_prodModPrimeSz W (L.length + 1) p M hp2) hMp
  have hMsum_Mp : M_sum ≤ M_p :=
    Nat.le_trans (le_mulSz W M_sum).1 (Nat.le_trans (le_mulSz W _).1 (Nat.le_trans (le_addSz W _).1 hMe_Mp))
  have hMsumL_Mp : M_sumL ≤ M_p := Nat.le_trans hMsumL_Msum hMsum_Mp
  have hMdl_1 : 1 ≤ M_dl := Nat.le_trans (le_addSz W M_r).2 (Nat.le_mul_of_pos_left _ (by omega : 0 < p))
  have hMsum_1 : 1 ≤ M_sum := Nat.le_trans hMdl_1 hMdl_Msum
  have hZA_Mp : (eqVec R_A (zeroVec W)).bSize ≤ M_p :=
    Nat.le_trans (bSize_remConst_eq_zero_le_prodModPrimeSz hA hM) hMp
  have hZL_Mp : (hasZeroMod W K p L).bSize ≤ M_p :=
    Nat.le_trans (bSize_hasZeroMod_le_prodModPrimeSz hL hM)
      (Nat.le_trans (prodModPrimeSz_mono_len (Nat.le_succ L.length)) hMp)
  have hZc_Mp : (hasZeroMod W K p (A :: L)).bSize ≤ M_p :=
    Nat.le_trans (bSize_hasZeroMod_le_prodModPrimeSz hAL hM) hMp
  have hRA_Mr : R_A.maxSz M_r := maxSz_remConst hA hM K p
  have hRA_Mp : R_A.maxSz M_p := maxSz_mono hRA_Mr hMr_Mp
  have hdl_vec : ∀ X ∈ (A :: L).map (fun Y => dlogVec W p (remConst W K p Y)), X.maxSz M_dl := by
    intro X hX; rcases List.mem_map.mp hX with ⟨Y, hY, rfl⟩
    exact maxSz_dlogVec_simple (maxSz_remConst (hAL Y hY) hM K p) (le_addSz W _).2 (by omega)
  have hdl_L : ∀ X ∈ L.map (fun Y => dlogVec W p (remConst W K p Y)), X.maxSz M_dl :=
    fun X hX => hdl_vec X (List.mem_cons_of_mem _ hX)
  have hdlogSum_L_sz : (dlogSumVec W K p L).maxSz M_sumL :=
    maxSz_sumVecsW_le_sumBound hMdl_1 (by simp) hdl_L
  have hdlogSum_c_sz : (dlogSumVec W K p (A :: L)).maxSz M_sum :=
    maxSz_sumVecsW_le_sumBound hMdl_1 (by simp) hdl_vec
  have hEL_Mp : E_L.maxSz M_p :=
    maxSz_mono (maxSz_remConst hdlogSum_L_sz (Nat.le_trans hMdl_1 (le_sumBound W L.length M_dl)) K_e (p - 1))
      (Nat.le_trans (addSz_mono (mulSz_mono (mulSz_mono hMsumL_Msum))) hMe_Mp)
  let E_c := remConst W K_e (p - 1) (dlogSumVec W K p (A :: L))
  have hEc_Mp : E_c.maxSz M_p := maxSz_mono (maxSz_remConst hdlogSum_c_sz hMsum_1 K_e (p - 1)) hMe_Mp
  have hPL_Mp : (prodModPrime W K K_e p L).maxSz M_p :=
    maxSz_mono (maxSz_prodModPrime hL hM K K_e (by omega))
      (Nat.le_trans (prodModPrimeSz_mono_len (Nat.le_succ L.length)) hMp)
  have hPc_Mp : (prodModPrime W K K_e p (A :: L)).maxSz M_p :=
    maxSz_mono (maxSz_prodModPrime hAL hM K K_e (by omega)) hMp
  have hPowL_Mp : (powPrimVec W p E_L).maxSz M_p :=
    maxSz_mono (maxSz_powPrim_dlogSum hL hM (by omega))
      (Nat.le_trans (prodModPrimeSz_mono_len (Nat.le_succ L.length)) hMp)
  have hPowC_Mp : (powPrimVec W p E_c).maxSz M_p := maxSz_mono (maxSz_powPrim_dlogSum hAL hM (by omega)) hMp
  have hadd_eq : ∀ {X : BVec W} {v : Nat}, X.maxSz M_p → (eqVec X (constVec W v)).bSize ≤ M_top := by
    intro X v hX
    have h1 := bSize_eqVec_le hX (maxSz_mono (maxSz_constVec W v) (Nat.le_trans hM hM_Mp))
    dsimp only [M_top, addSz]
    have hW : W * (4 * M_p + 4) ≤ W * (16 * (M_p + 2)) := Nat.mul_le_mul_left W (by omega)
    have hre : 16 * (W + 2) * (M_p + 2) = W * (16 * (M_p + 2)) + 2 * (16 * (M_p + 2)) := by
      rw [Nat.mul_comm 16 (W + 2), Nat.mul_assoc, Nat.add_mul W 2]
    omega
  have heqRA_top : (eqVec R_A (constVec W r)).bSize ≤ M_top := hadd_eq hRA_Mp
  have heqEL_top : (eqVec E_L (constVec W e)).bSize ≤ M_top := hadd_eq hEL_Mp
  let Γ₃r := Γ₃.and (eqVec R_A (constVec W r))
  have hMp_le_top16 : 16 * (M_p + 2) ≤ M_top := by
    dsimp only [M_top, addSz]; exact Nat.mul_le_mul_right (M_p + 2) (by omega)
  have hMtop_le_top2_16 : 16 * (M_top + 2) ≤ M_top2 := by
    dsimp only [M_top2, addSz]; exact Nat.mul_le_mul_right (M_top + 2) (by omega)
  have hΓ₃_top : Γ₃.bSize ≤ M_top := by dsimp only [Γ₃, BForm.bSize]; omega
  have hΓ₃r_top2 : Γ₃r.bSize ≤ M_top2 := by dsimp only [Γ₃r, BForm.bSize]; omega
  have hΓ₃re_top2 : Γ₃re.bSize ≤ M_top2 := by dsimp only [Γ₃re, BForm.bSize]; omega
  let B_bar := barStep W (barSz W (barSz W (barSz W M_top2)))
  have hBbar_U : B_bar ≤ U := Nat.le_trans (Nat.le_mul_of_pos_left B_bar (Nat.pow_pos (by omega))) hBar_U
  have hB0_le_U : B0 ≤ U :=
    Nat.le_trans (Nat.le_mul_of_pos_left B0 (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega))) hB0_U
  have htop2_b3 : M_top2 ≤ barSz W (barSz W (barSz W M_top2)) := le_barSz3 W M_top2
  have htop3_b3 : M_top3 ≤ barSz W (barSz W (barSz W M_top2)) :=
    Nat.le_trans (addSz_le_mulSz W M_top2)
      (Nat.le_trans (mulSz_le_barSz W M_top2) (Nat.le_trans (le_barSz W _).1 (le_barSz W _).1))
  have hbar_top2 : barStep W M_top2 ≤ U := Nat.le_trans (barStep_mono htop2_b3) hBbar_U
  have hrc_top2 : ruleCost M_top2 ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans htop2_b3
      (Nat.le_trans (le_barSz W _).1 (le_addSz W _).1))) hBbar_U
  have hrc_top : ruleCost M_top ≤ U := Nat.le_trans (ruleCost_mono htop_top2) hrc_top2
  have hrc_top3_B : ruleCost M_top3 ≤ B_bar :=
    ruleCost_le_barStep (Nat.le_trans htop3_b3 (Nat.le_trans (le_barSz W _).1 (le_addSz W _).1))
  have hrc7_top2_B : ruleCost7 (orderBound W M_top2) ≤ B_bar :=
    ruleCost7_orderBound_le_barStep (Nat.le_trans htop2_b3 (Nat.le_trans (le_barSz W _).1 (le_addSz W _).1))
  have hrc7_top3_B : ruleCost7 (orderBound W M_top3) ≤ B_bar :=
    ruleCost7_orderBound_le_barStep (Nat.le_trans htop3_b3 (Nat.le_trans (le_barSz W _).1 (le_addSz W _).1))
  have hhit_U : (p + 2) * (((W + 2) ^ 2 * ruleCost7 (orderBound W M_top2) + 2 * ruleCost M_top3) +
      4 * ruleCost7 ((p + 1) * (2 * M_top3 + 3))) ≤ (W + 16) ^ 4 * U := by
    have h6 : 6 * (W + 16) ^ 2 ≤ (W + 16) ^ 4 :=
      Nat.le_trans (by omega : 6 * (W + 16) ^ 2 ≤ 16 * (W + 16) ^ 2)
        (Nat.le_trans (bar_16_mul_pow W 2) (bar_pow_le (by omega)))
    refine Nat.le_trans (selectHit_bound_core (p := p) hrc7_top2_B hrc_top3_B hrc7_top3_B) ?_
    rw [Nat.mul_assoc (6 * (W + 16) ^ 2)]; exact Nat.mul_le_mul h6 hBar_U
  have hbar_Mmul : barStep W (barSz W (mulSz W (mulSz W (addSz W M_mul)))) ≤ U :=
    Nat.le_trans (barStep_mono (barSz_mono (Nat.le_trans
      (mulSz_mono (mulSz_mono (addSz_le_mulSz W M_mul))) (mulSz4_le_barSz2 W M_top2)))) hBbar_U
  have hbar_Mmul2 : barStep W (barSz W (mulSz W (mulSz W (mulSz W M_mul)))) ≤ U :=
    Nat.le_trans (barStep_mono (barSz_mono (mulSz4_le_barSz2 W M_top2))) hBbar_U
  have hrc_4top2 : ruleCost (4 * addSz W (mulSz W M_top2) + 5) ≤ U := by
    have h1 : 4 * addSz W (mulSz W M_top2) + 5 ≤ mulSz W (mulSz W M_top2) := by
      have hb : 4 * addSz W (mulSz W M_top2) + 5 ≤ addSz W (addSz W (mulSz W M_top2)) := by
        dsimp only [addSz]
        have := Nat.mul_le_mul_right (16 * (W + 2) * (mulSz W M_top2 + 2) + 2) (show 16 ≤ 16 * (W + 2) by omega)
        omega
      exact Nat.le_trans hb (Nat.le_trans (le_addSz W _).1 (addSz3_le_mulSz W (mulSz W M_top2)))
    exact Nat.le_trans (ruleCost_le_barStep (Nat.le_trans h1
      (Nat.le_trans (le_mulSz W _).1 (Nat.le_trans (le_mulSz W _).1
        (Nat.le_trans (mulSz4_le_barSz2 W M_top2)
          (Nat.le_trans (le_barSz W _).1 (Nat.le_trans (le_barSz W _).1 (le_addSz W _).1))))))) hBbar_U
  have hrc_mul2 : ruleCost M_mul ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (mulSz_le_barSz W M_top2)
      (Nat.le_trans (le_barSz W _).1 (Nat.le_trans (le_barSz W _).1
        (Nat.le_trans (le_barSz W _).1 (le_addSz W _).1))))) hBbar_U
  have hvs_mul2 : vecStep W M_mul ≤ U :=
    Nat.le_trans (vecStep_le_barStep (Nat.le_trans (mulSz_le_barSz W M_top2)
      (Nat.le_trans (le_barSz W _).1 (Nat.le_trans (le_barSz W _).1
        (Nat.le_trans (le_barSz W _).1 (le_addSz W _).1))))) hBbar_U
  have hrc_rem : ruleCost M_rem ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (Nat.le_trans (addSz_le_mulSz W _)
      (mulSz4_le_barSz2 W M_top2)) (Nat.le_trans (le_barSz W _).1
        (Nat.le_trans (le_barSz W _).1 (le_addSz W _).1)))) hBbar_U
  have hms_top2 : mulStep W M_top2 ≤ U :=
    Nat.le_trans (mulStep_le_barStep_barSz W M_top2)
      (Nat.le_trans (barStep_mono (Nat.le_trans (le_barSz W _).1 (le_barSz W _).1)) hBbar_U)
  -- Pullbacks & branch assumptions from `Γ₃re`:
  have hZAneg_t2 : (eqVec R_A (zeroVec W)).neg.bSize ≤ M_top2 := by dsimp only [BForm.bSize]; omega
  have hZLneg_t2 : (hasZeroMod W K p L).neg.bSize ≤ M_top2 := by dsimp only [BForm.bSize]; omega
  have hZcneg_t2 : (hasZeroMod W K p (A :: L)).neg.bSize ≤ M_top2 := by dsimp only [BForm.bSize]; omega
  have hΓre_to_Γ : FDerives Γ₃re Γ (ruleCost M_top2) := by
    let σ : Nat → BForm := fun
      | 0 => Γ | 1 => (eqVec R_A (zeroVec W)).neg | 2 => (hasZeroMod W K p L).neg
      | 3 => eqVec R_A (constVec W r) | 4 => eqVec E_L (constVec W e) | _ => .bot
    let T : BForm := .imp (.and (.and (.and (.and (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4)) (.var 0)
    refine (fproves_of_small_taut 5 M_top2 σ T (by decide) (by decide)
      (fun i hi => by
        match i with
        | 0 => exact Nat.le_trans hΓ (Nat.le_trans hM_top htop_top2)
        | 1 => exact hZAneg_t2 | 2 => exact hZLneg_t2
        | 3 => exact Nat.le_trans heqRA_top htop_top2 | 4 => exact Nat.le_trans heqEL_top htop_top2
        | _ + 5 => exact False.elim (by omega))
      (varsLt_of_bool T (by decide))
      (fun v => by
        simp only [T, BForm.bEval]
        cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> cases v 4 <;> rfl)).mono
      (taut_cost_le_ruleCost M_top2)
  have hΓre_to_Γ3 : FDerives Γ₃re Γ₃ (ruleCost M_top2) := by
    let σ : Nat → BForm := fun | 0 => Γ₃ | 1 => eqVec R_A (constVec W r) | 2 => eqVec E_L (constVec W e) | _ => .bot
    let T : BForm := .imp (.and (.and (.var 0) (.var 1)) (.var 2)) (.var 0)
    refine (fproves_of_small_taut 3 M_top2 σ T (by decide) (by decide)
      (fun i hi => by
        match i with
        | 0 => exact Nat.le_trans hΓ₃_top htop_top2
        | 1 => exact Nat.le_trans heqRA_top htop_top2 | 2 => exact Nat.le_trans heqEL_top htop_top2
        | _ + 3 => exact False.elim (by omega))
      (varsLt_of_bool T (by decide))
      (fun v => by simp only [T, BForm.bEval]; cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)).mono
      (taut_cost_le_ruleCost M_top2)
  have hnotZc_re : FDerives Γ₃re (hasZeroMod W K p (A :: L)).neg (3 * U) :=
    (fderives_pullback (M := M_top2) hΓ₃re_top2 (Nat.le_trans hΓ₃_top htop_top2) hZcneg_t2 hΓre_to_Γ3
      ((frege_not_hasZeroMod_cons (M := M_top) A L (Nat.le_trans hΓ hM_top)
        (Nat.le_trans hZA_Mp hMp_top) (Nat.le_trans hZL_Mp hMp_top)).mono (taut_cost_le_ruleCost M_top))).mono
      (by have h3 : ∀ x : Nat, x + x + x = 3 * x := fun _ => by omega
          have hle := Nat.add_le_add (Nat.add_le_add hrc_top2 hrc_top) hrc_top2; rw [h3] at hle; exact hle)
  have hPc_pow : FVecEq Γ₃re (prodModPrime W K K_e p (A :: L)) (powPrimVec W p E_c) ((W + 16) ^ 1 * U) :=
    fveceq_mono (fveceq_iteVec_false (M := M_top2) hΓ₃re_top2
      (Nat.le_trans hZc_Mp (Nat.le_trans hMp_top htop_top2)) (maxSz_mono (maxSz_zeroVec W) htop2_1)
      (maxSz_mono hPowC_Mp (Nat.le_trans hMp_top htop_top2)) hnotZc_re)
      (by
        have h4 : 3 * U + U = 4 * U := by omega
        exact Nat.le_trans (Nat.add_le_add_left hrc_top2 (3 * U))
          (by rw [h4, Nat.pow_one]; exact Nat.mul_le_mul_right U (by omega)))
  have hnotZL_re : FDerives Γ₃re (hasZeroMod W K p L).neg (ruleCost M_top2) := by
    have h0sz : (Γ.and (eqVec R_A (zeroVec W)).neg).bSize ≤ M_top2 := by
      dsimp only [BForm.bSize]; omega
    let σ : Nat → BForm := fun
      | 0 => Γ.and (eqVec R_A (zeroVec W)).neg | 1 => (hasZeroMod W K p L).neg
      | 2 => eqVec R_A (constVec W r) | 3 => eqVec E_L (constVec W e) | _ => .bot
    let T : BForm := .imp (.and (.and (.and (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 1)
    refine (fproves_of_small_taut 4 M_top2 σ T (by decide) (by decide)
      (fun i hi => by
        match i with
        | 0 => exact h0sz
        | 1 => exact hZLneg_t2 | 2 => exact Nat.le_trans heqRA_top htop_top2
        | 3 => exact Nat.le_trans heqEL_top htop_top2 | _ + 4 => exact False.elim (by omega))
      (varsLt_of_bool T (by decide))
      (fun v => by simp only [T, BForm.bEval]; cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> rfl)).mono
      (taut_cost_le_ruleCost M_top2)
  have hPL_pow : FVecEq Γ₃re (prodModPrime W K K_e p L) (powPrimVec W p E_L) ((W + 16) ^ 1 * U) :=
    fveceq_mono (fveceq_iteVec_false (M := M_top2) hΓ₃re_top2
      (Nat.le_trans hZL_Mp (Nat.le_trans hMp_top htop_top2)) (maxSz_mono (maxSz_zeroVec W) htop2_1)
      (maxSz_mono hPowL_Mp (Nat.le_trans hMp_top htop_top2)) hnotZL_re)
      (by rw [Nat.pow_one]; have h2 : U + U = 2 * U := by omega
          exact Nat.le_trans (Nat.add_le_add hrc_top2 hrc_top2)
            (by rw [h2]; exact Nat.mul_le_mul_right U (by omega)))
  -- Extract `R_A = r`, `E_L = e`, `dlogVec R_A = dlog p r`, `P_L = g^e mod p`:
  have hRA_eq_r_re : FVecEq Γ₃re R_A (constVec W r) ((W + 16) ^ 3 * U) := by
    have hd : FDerives Γ₃re (eqVec R_A (constVec W r)) (ruleCost M_top2) := by
      let σ : Nat → BForm := fun | 0 => Γ₃ | 1 => eqVec R_A (constVec W r) | 2 => eqVec E_L (constVec W e) | _ => .bot
      let T : BForm := .imp (.and (.and (.var 0) (.var 1)) (.var 2)) (.var 1)
      refine (fproves_of_small_taut 3 M_top2 σ T (by decide) (by decide)
        (fun i hi => by
          match i with
          | 0 => exact Nat.le_trans hΓ₃_top htop_top2
          | 1 => exact Nat.le_trans heqRA_top htop_top2 | 2 => exact Nat.le_trans heqEL_top htop_top2
          | _ + 3 => exact False.elim (by omega))
        (varsLt_of_bool T (by decide))
        (fun v => by simp only [T, BForm.bEval]; cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)).mono
        (taut_cost_le_ruleCost M_top2)
    refine fveceq_mono (fveceq_of_eqVec (M := M_top2) hΓ₃re_top2
      (maxSz_mono hRA_Mp (Nat.le_trans hMp_top htop_top2)) (maxSz_mono (maxSz_constVec W r) htop2_1) hd) ?_
    have hU2 : U ≤ (W + 16) ^ 2 * U := Nat.le_mul_of_pos_left U (Nat.pow_pos (n := 2) (by omega))
    have hle := Nat.add_le_add (Nat.le_trans hrc_top2 hU2)
      (Nat.le_trans (fveceq_of_eqVec_overhead_le W M_top2) (Nat.mul_le_mul_left _ hrc_top2))
    rw [← Nat.two_mul, ← Nat.mul_assoc 2] at hle; exact Nat.le_trans hle (small_mul_pow_le (by omega))
  have hEL_eq_e_re : FVecEq Γ₃re E_L (constVec W e) ((W + 16) ^ 3 * U) := by
    have hd := fderives_andER_u (W := W) (M := M_top2) hΓ₃r_top2 (Nat.le_trans heqEL_top htop_top2) hbar_top2
    refine fveceq_mono (fveceq_of_eqVec (M := M_top2) hΓ₃re_top2
      (maxSz_mono hEL_Mp (Nat.le_trans hMp_top htop_top2)) (maxSz_mono (maxSz_constVec W e) htop2_1) hd) ?_
    have hU2 : U ≤ (W + 16) ^ 2 * U := Nat.le_mul_of_pos_left U (Nat.pow_pos (n := 2) (by omega))
    have hle := Nat.add_le_add hU2
      (Nat.le_trans (fveceq_of_eqVec_overhead_le W M_top2) (Nat.mul_le_mul_left _ hrc_top2))
    rw [← Nat.two_mul, ← Nat.mul_assoc 2] at hle; exact Nat.le_trans hle (small_mul_pow_le (by omega))
  have hdlog_hit : FVecEq Γ₃re (dlogVec W p R_A) (constVec W (dlog p r)) ((W + 16) ^ 5 * U) := by
    have h1 := frege_dlogVec_hit (M := M_top2) (Nat.le_trans hΓ₃_top htop_top2)
      (maxSz_mono hRA_Mp (Nat.le_trans hMp_top htop_top2)) htop2_1 hr1 hrp hpW
    have h2 := fveceq_weaken_andL (M := M_top2) hΓ₃r_top2 (Nat.le_trans heqEL_top htop_top2)
      (maxSz_mono (maxSz_dlogVec_simple hRA_Mr (le_addSz W _).2 (by omega))
        (Nat.le_trans (Nat.le_trans hMdl_Msum hMsum_Mp) (Nat.le_trans hMp_top htop_top2)))
      (maxSz_mono (maxSz_constVec W (dlog p r)) htop2_1) h1
    refine fveceq_mono h2 (Nat.le_trans (Nat.add_le_add hhit_U (Nat.le_refl _)) ?_)
    have h := pow_mul_add_U_le (W := W) (a := 4) (b := 0) hrc_top2
    rw [Nat.pow_zero, Nat.one_mul, Nat.add_zero] at h; exact h
  have hPL_const : FVecEq Γ₃re (prodModPrime W K K_e p L)
      (constVec W (powMod (primRoot p) e p)) ((W + 16) ^ 5 * U) :=
    fveceq_mono (fveceq_trans_u hΓ₃re_top2 (maxSz_mono hPL_Mp (Nat.le_trans hMp_top htop_top2))
      (maxSz_mono hPowL_Mp (Nat.le_trans hMp_top htop_top2)) (maxSz_mono (maxSz_constVec W _) htop2_1)
      hrc_top2 hPL_pow
      (fveceq_mono (frege_powPrimVec_hit (M := M_top2) hΓ₃r_top2
        (maxSz_mono hEL_Mp (Nat.le_trans hMp_top htop_top2)) htop2_1 hep hpW) hhit_U))
      (Nat.mul_le_mul_right U (bar_pow_le (by omega)))
  -- RHS: `R_prod = constVec W ((r * powMod (primRoot p) e p) % p)`
  have hprod_ltK : r * powMod (primRoot p) e p < 2 ^ K := by
    have h2 : r * powMod (primRoot p) e p < p * p := Nat.mul_lt_mul'' hrp (powMod_lt (by omega))
    have h3 : p * p ≤ 2 ^ K_p * 2 ^ K_p := Nat.mul_le_mul hpKp hpKp
    have h4 : 2 ^ K_p * 2 ^ K_p = 2 ^ (2 * K_p) := by rw [← Nat.pow_add, Nat.two_mul]
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h2 h3) (by rw [h4]; exact two_pow_le_two_pow h2KpK)
  have hmul_const : FVecEq Γ₃re (mulVecW R_A (prodModPrime W K K_e p L))
      (constVec W (r * powMod (primRoot p) e p)) ((W + 16) ^ 10 * U) := by
    have hprod_W : r * powMod (primRoot p) e p < 2 ^ W :=
      Nat.lt_of_lt_of_le hprod_ltK (two_pow_le_two_pow (by omega))
    have hc1 : FVecEq Γ₃re (mulVecW R_A (prodModPrime W K K_e p L))
        (mulVecW (constVec W r) (constVec W (powMod (primRoot p) e p))) ((W + 16) ^ 9 * U) :=
      fveceq_mono (frege_mulVecW_cong_pow (M := M_top2) hΓ₃re_top2
        (maxSz_mono hRA_Mp (Nat.le_trans hMp_top htop_top2)) (maxSz_mono (maxSz_constVec W r) htop2_1)
        (maxSz_mono hPL_Mp (Nat.le_trans hMp_top htop_top2)) (maxSz_mono (maxSz_constVec W _) htop2_1)
        htop2_1 hms_top2 hRA_eq_r_re hPL_const) (Nat.mul_le_mul_right U (bar_pow_le (by omega)))
    have hc2 : FVecEq Γ₃re (mulVecW (constVec W r) (constVec W (powMod (primRoot p) e p)))
        (constVec W (r * powMod (primRoot p) e p)) ((W + 16) ^ 0 * U) := by
      rw [Nat.pow_zero, Nat.one_mul]
      have h0 := frege_mulVecW_constVec (W := W) (M := M_top2) hΓ₃re_top2 htop2_1 r (powMod (primRoot p) e p)
      rw [Nat.mod_eq_of_lt hprod_W] at h0
      exact fveceq_mono h0 (Nat.le_trans (constCost_le_barStep (Nat.le_trans (mulSz_le_barSz W M_top2)
        (Nat.le_trans (le_barSz W _).1 (Nat.le_trans (le_barSz W _).1 (le_barSz W _).1)))) hBbar_U)
    exact fveceq_mono (fveceq_trans_u (M := M_mul) (Nat.le_trans hΓ₃re_top2 (le_mulSz W M_top2).1)
      (maxSz_mulVecW_simple (maxSz_mono hRA_Mp (Nat.le_trans hMp_top htop_top2))
        (maxSz_mono hPL_Mp (Nat.le_trans hMp_top htop_top2)))
      (maxSz_mulVecW_simple (maxSz_mono (maxSz_constVec W r) htop2_1)
        (maxSz_mono (maxSz_constVec W _) htop2_1))
      (maxSz_mono (maxSz_constVec W _) hmul1) hrc_mul2 hc1 hc2)
      (Nat.mul_le_mul_right U (bar_pow_le (by omega)))
  have hRprod_const : FVecEq Γ₃re (remConst W K p (mulVecW R_A (prodModPrime W K K_e p L)))
      (constVec W ((r * powMod (primRoot p) e p) % p)) ((W + 16) ^ 91 * U) := by
    have h1 := frege_remConst_eq_const_of_fveceq (M := M_mul)
      (Nat.le_trans hΓ₃re_top2 (le_mulSz W M_top2).1)
      (maxSz_mulVecW_simple (maxSz_mono hRA_Mp (Nat.le_trans hMp_top htop_top2))
        (maxSz_mono hPL_Mp (Nat.le_trans hMp_top htop_top2)))
      hmul1 (by omega : 1 ≤ p) hpK hprod_ltK hKW hmul_const
    have hdiv : divConstUnit W (mulSz W M_mul) 0 ≤ U := by
      dsimp only [divConstUnit]; rw [Nat.zero_add]; exact hbar_Mmul2
    exact fveceq_mono h1 (pow_mul_add_U_le (a := 10) (b := 80) hdiv)
  -- LHS: `dlogSumVec (A :: L) ≡ dlog p r + e (mod p - 1)` via `_u` combinators!
  have hdl_cons_re : FVecEq Γ₃re (dlogSumVec W K p (A :: L))
      (addVecW (dlogVec W p R_A) (dlogSumVec W K p L)) ((W + 16) ^ 1 * U) := by
    have hM_Mdl : M ≤ M_dl :=
      Nat.le_trans (le_mulSz W M).1 (Nat.le_trans (le_mulSz W _).1
        (Nat.le_trans (le_addSz W _).1 (Nat.le_trans (le_addSz W _).1 (Nat.le_mul_of_pos_left _ (by omega)))))
    have h1 := frege_sumVecsW_cons (M := M_dl) (Nat.le_trans hM hM_Mdl) (Nat.le_trans hΓ hM_Mdl)
      (dlogVec W p R_A) (L.map fun Y => dlogVec W p (remConst W K p Y)) (hdl_vec _ List.mem_cons_self) hdl_L
    rw [List.length_map] at h1
    have h1U : FVecEq Γ (dlogSumVec W K p (A :: L)) (addVecW (dlogVec W p R_A) (dlogSumVec W K p L)) U :=
      fveceq_mono h1 (Nat.le_trans (sumStep_mono (by omega : L.length ≤ L.length + 1 + 1) (Nat.le_refl M_dl))
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hB0 hB0_le_U)))
    have hpb := fveceq_pullback (M := M_top2) hΓ₃re_top2 (Nat.le_trans hΓ (Nat.le_trans hM_top htop_top2))
      (maxSz_mono hdlogSum_c_sz (Nat.le_trans hMsum_Mp (Nat.le_trans hMp_top htop_top2)))
      (maxSz_mono (maxSz_addVecW_simple
        (maxSz_mono (hdl_vec _ List.mem_cons_self) (Nat.le_trans hMdl_Msum hMsum_Mp))
        (maxSz_mono hdlogSum_L_sz hMsumL_Mp)) htop_top2) hΓre_to_Γ h1U
    refine fveceq_mono hpb ?_
    have hrc4 : ruleCost (4 * M_top2 + 5) ≤ U :=
      Nat.le_trans (ruleCost_mono (by have := Nat.le_trans (le_mulSz W M_top2).1 (le_addSz W _).1; omega)) hrc_4top2
    have h3 : ∀ x : Nat, x + x + x = 3 * x := fun _ => by omega
    have hle := Nat.add_le_add (Nat.add_le_add hrc_top2 (Nat.le_refl U)) hrc4
    rw [h3] at hle; rw [Nat.pow_one]; exact Nat.le_trans hle (Nat.mul_le_mul_right U (by omega))
  have hsumL_EL : FModEq Γ₃re (p - 1) (K_e + 1) M_top2 (dlogSumVec W K p L) E_L ((W + 16) ^ 43 * U) := by
    have hsp := frege_dlogSumVec_divSpec (K := K) L hΓ hL hM hp hpKp hpKe (by omega) (by omega)
    have hMsumL_mul : mulSz W M_sumL ≤ M_top2 :=
      Nat.le_trans (mulSz_mono hMsumL_Msum)
        (Nat.le_trans (Nat.le_trans (le_mulSz W _).1 (Nat.le_trans (le_addSz W _).1 hMe_Mp))
          (Nat.le_trans hMp_top htop_top2))
    have hpb := fmodeq_pullback (M := M_top2) hΓ₃re_top2 (Nat.le_trans hΓ (Nat.le_trans hM_top htop_top2))
      (maxSz_mono hdlogSum_L_sz (Nat.le_trans hMsumL_Mp (Nat.le_trans hMp_top htop_top2)))
      (maxSz_mono hEL_Mp (Nat.le_trans hMp_top htop_top2)) hMsumL_mul htop2_1 hΓre_to_Γ hsp.2
    refine fmodeq_mono hpb (Nat.le_refl _) hMsumL_mul ?_
    have hp1 : p + 2 ≤ (p + 2) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
    have hsp_U : (W + 16) ^ 42 * (p + 2) * (L.length + 2) * prodPrimeBase W L.length p M ≤ (W + 16) ^ 42 * U := by
      rw [Nat.mul_assoc ((W + 16) ^ 42), Nat.mul_assoc ((W + 16) ^ 42)]
      exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul hp1 (by omega))
        (Nat.le_trans (prodPrimeBase_mono_len (Nat.le_succ L.length)) hB0)) hB0_U)
    have hU42 : U ≤ (W + 16) ^ 42 * U := Nat.le_mul_of_pos_left U (Nat.pow_pos (by omega))
    have h3 : ∀ x : Nat, x + x + x = 3 * x := fun _ => by omega
    have hle := Nat.add_le_add (Nat.add_le_add (Nat.le_trans hrc_top2 hU42) hsp_U) (Nat.le_trans hrc_4top2 hU42)
    rw [h3, ← Nat.mul_assoc 3] at hle; exact Nat.le_trans hle (small_mul_pow_le (by omega))
  have hbar_mt2 : barStep W (mulSz W (addSz W M_top2)) ≤ U :=
    Nat.le_trans (barStep_mono (Nat.le_trans (mulSz_mono (addSz_le_mulSz W M_top2))
      (Nat.le_trans (le_mulSz W _).1 (Nat.le_trans (le_mulSz W _).1
        (Nat.le_trans (mulSz4_le_barSz2 W M_top2) (le_barSz W _).1))))) hBbar_U
  have hbar_mt3 : barStep W (mulSz W (addSz W M_top3)) ≤ U :=
    Nat.le_trans (barStep_mono (Nat.le_trans (mulSz_mono (addSz_mono (addSz_le_mulSz W M_top2)))
      (Nat.le_trans (mulSz_mono (addSz_le_mulSz W _))
        (Nat.le_trans (le_mulSz W _).1 (Nat.le_trans (mulSz4_le_barSz2 W M_top2) (le_barSz W _).1))))) hBbar_U
  let M_a4 := addSz W M_top3
  let M_a5 := addSz W M_a4
  have ha5_mul : M_a5 ≤ M_mul := addSz3_le_mulSz W M_top2
  have hbar_a4 : barStep W (mulSz W (addSz W M_a4)) ≤ U :=
    Nat.le_trans (barStep_mono (Nat.le_trans (mulSz_mono ha5_mul)
      (Nat.le_trans (le_mulSz W _).1 (Nat.le_trans (le_mulSz W _).1
        (Nat.le_trans (mulSz4_le_barSz2 W M_top2) (le_barSz W _).1))))) hBbar_U
  have hbar_a5 : barStep W (mulSz W (addSz W M_a5)) ≤ U :=
    Nat.le_trans (barStep_mono (Nat.le_trans (mulSz_mono (addSz_mono ha5_mul))
      (Nat.le_trans (mulSz_mono (addSz_le_mulSz W M_mul))
        (Nat.le_trans (le_mulSz W _).1 (Nat.le_trans (mulSz4_le_barSz2 W M_top2) (le_barSz W _).1))))) hBbar_U
  have htop3_1 : 1 ≤ M_top3 := Nat.le_trans htop2_1 htop2_top3
  have ha4_1 : 1 ≤ M_a4 := Nat.le_trans htop3_1 (le_addSz W M_top3).1
  have ha5_1 : 1 ≤ M_a5 := Nat.le_trans ha4_1 (le_addSz W M_a4).1
  have htop2_a4 : M_top2 ≤ M_a4 := Nat.le_trans htop2_top3 (le_addSz W M_top3).1
  have htop2_a5 : M_top2 ≤ M_a5 := Nat.le_trans htop2_a4 (le_addSz W M_a4).1
  have hsumL_e := fmodeq_trans_u hΓ₃re_top2
    (maxSz_mono hdlogSum_L_sz (Nat.le_trans hMsumL_Mp (Nat.le_trans hMp_top htop_top2)))
    (maxSz_mono hEL_Mp (Nat.le_trans hMp_top htop_top2)) (maxSz_mono (maxSz_constVec W e) htop2_1)
    htop2_1 hbar_mt2 hsumL_EL
    (fmodeq_of_fveceq_u hΓ₃re_top2 (maxSz_mono hEL_Mp (Nat.le_trans hMp_top htop_top2))
      (maxSz_mono (maxSz_constVec W e) htop2_1) htop2_1 hrc_mul2 hvs_mul2 hEL_eq_e_re)
  have hdlog_mod := fmodeq_mono (fmodeq_of_fveceq_u (K := K_e + 2) (m := p - 1) hΓ₃re_top2
    (maxSz_mono (hdl_vec _ List.mem_cons_self)
      (Nat.le_trans (Nat.le_trans hMdl_Msum hMsum_Mp) (Nat.le_trans hMp_top htop_top2)))
    (maxSz_mono (maxSz_constVec W _) htop2_1) htop2_1 hrc_mul2 hvs_mul2 hdlog_hit)
    (Nat.le_refl _) htop2_top3 (Nat.le_refl _)
  have hadd_mod := fmodeq_add_u (M := M_top3) (Nat.le_trans hΓ₃re_top2 htop2_top3)
    (maxSz_mono (hdl_vec _ List.mem_cons_self)
      (Nat.le_trans (Nat.le_trans hMdl_Msum hMsum_Mp) (Nat.le_trans hMp_top (Nat.le_trans htop_top2 htop2_top3))))
    (maxSz_mono (maxSz_constVec W _) htop3_1)
    (maxSz_mono hdlogSum_L_sz (Nat.le_trans hMsumL_Mp (Nat.le_trans hMp_top (Nat.le_trans htop_top2 htop2_top3))))
    (maxSz_mono (maxSz_constVec W e) htop3_1) htop3_1 hbar_mt3 hdlog_mod hsumL_e
  have hdl_add_lt : dlog p r + e < 2 ^ K_e := by
    have hr_ne : r % p ≠ 0 := by rw [Nat.mod_eq_of_lt hrp]; omega
    have hdl_lt : dlog p r < p - 1 := (dlog_spec hp hr_ne).1
    have h2p : 2 * p ≤ 2 ^ (K_p + 1) := by rw [Nat.pow_succ, Nat.mul_comm _ 2]; exact Nat.mul_le_mul_left 2 hpKp
    exact Nat.lt_of_lt_of_le (by omega : dlog p r + e < 2 * p) (Nat.le_trans h2p (two_pow_le_two_pow (by omega)))
  have hadd_const_eq : FVecEq Γ₃re (addVecW (constVec W (dlog p r)) (constVec W e))
      (constVec W (dlog p r + e)) ((W + 16) ^ 0 * U) := by
    rw [Nat.pow_zero, Nat.one_mul]
    have h1 := frege_addVecW_constVec (W := W) (M := M_top2) hΓ₃re_top2 htop2_1 (dlog p r) e
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hdl_add_lt (two_pow_le_two_pow (by omega)))] at h1
    exact fveceq_mono h1 (Nat.le_trans (constCost_le_barStep (Nat.le_trans htop3_b3 (le_barSz W _).1)) hBbar_U)
  have htr1 := fmodeq_trans_u (M := M_a4) (Nat.le_trans hΓ₃re_top2 htop2_a4)
    (maxSz_mono (maxSz_addVecW_simple
      (maxSz_mono (hdl_vec _ List.mem_cons_self) (Nat.le_trans hMdl_Msum hMsum_Mp))
      (maxSz_mono hdlogSum_L_sz hMsumL_Mp)) (Nat.le_trans htop_top2 htop2_a4))
    (maxSz_mono (maxSz_addVecW_simple (maxSz_mono (maxSz_constVec W _) htop2_1)
      (maxSz_mono (maxSz_constVec W _) htop2_1)) (le_addSz W M_top3).1)
    (maxSz_mono (maxSz_constVec W _) ha4_1) ha4_1 hbar_a4 hadd_mod
    (fmodeq_mono (fmodeq_of_fveceq_u (K := K_e + 3) (m := p - 1) hΓ₃re_top2
      (maxSz_mono (maxSz_addVecW_simple (maxSz_constVec W _) (maxSz_constVec W _)) (addSz_mono htop1))
      (maxSz_mono (maxSz_constVec W _) htop2_1) htop2_1 hrc_mul2 hvs_mul2 hadd_const_eq)
      (Nat.le_refl _) htop2_a4 (Nat.le_refl _))
  have hsumc_mod : FModEq Γ₃re (p - 1) (K_e + 5) (addSz W M_mul)
      (dlogSumVec W K p (A :: L)) (constVec W (dlog p r + e)) ((W + 16) ^ 79 * U) :=
    fmodeq_mono (fmodeq_trans_u (M := M_a5) (Nat.le_trans hΓ₃re_top2 htop2_a5)
      (maxSz_mono hdlogSum_c_sz (Nat.le_trans hMsum_Mp (Nat.le_trans hMp_top (Nat.le_trans htop_top2 htop2_a5))))
      (maxSz_mono (maxSz_addVecW_simple
        (maxSz_mono (hdl_vec _ List.mem_cons_self) (Nat.le_trans hMdl_Msum hMsum_Mp))
        (maxSz_mono hdlogSum_L_sz hMsumL_Mp)) (Nat.le_trans htop_top2 htop2_a5))
      (maxSz_mono (maxSz_constVec W _) ha5_1) ha5_1 hbar_a5
      (fmodeq_mono (fmodeq_of_fveceq_u (K := K_e + 4) (m := p - 1) hΓ₃re_top2
        (maxSz_mono hdlogSum_c_sz (Nat.le_trans hMsum_Mp (Nat.le_trans hMp_top htop_top2)))
        (maxSz_mono (maxSz_addVecW_simple
          (maxSz_mono (hdl_vec _ List.mem_cons_self) (Nat.le_trans hMdl_Msum hMsum_Mp))
          (maxSz_mono hdlogSum_L_sz hMsumL_Mp)) htop_top2) htop2_1 hrc_mul2 hvs_mul2 hdl_cons_re)
        (Nat.le_refl _) htop2_a5 (Nat.le_refl _)) htr1)
      (Nat.le_refl _) (addSz_mono ha5_mul) (Nat.mul_le_mul_right U (bar_pow_le (by omega)))
  have hz_sumc_re : ZeroAbove Γ₃re (dlogSumVec W K p (A :: L)) K_e ((W + 16) ^ 5 * U) := by
    have hpb := zeroAbove_pullback (M := M_top2) hΓ₃re_top2 (Nat.le_trans hΓ (Nat.le_trans hM_top htop_top2))
      (maxSz_mono hdlogSum_c_sz (Nat.le_trans hMsum_Mp (Nat.le_trans hMp_top htop_top2))) hΓre_to_Γ
      (zeroAbove_dlogSumVec (K := K) (A :: L) hΓ hAL hM hp hpKp)
    refine zeroAbove_mono hpb (by simpa [List.length_cons] using hKpKe) ?_
    have hrc_dl : ruleCost (p * (2 * addSz W M_r + 4)) ≤ B0 := by
      have h1 : p * (2 * addSz W M_r + 4) ≤ 6 * M_dl := by
        have h1_a : 1 ≤ addSz W M_r := (le_addSz W M_r).2
        have h2 := Nat.mul_le_mul_left p (show 2 * addSz W M_r + 4 ≤ 6 * addSz W M_r by omega)
        rw [Nat.mul_left_comm p 6] at h2; exact h2
      have h2 : 6 * M_dl ≤ addSz W M_sum := by
        dsimp only [addSz]
        have := Nat.mul_le_mul_right (M_sum + 2) (show 16 ≤ 16 * (W + 2) by omega)
        omega
      let Mp0 := prodModPrimeSz W (L.length + 1) p M
      have hMsum_Mp0 : M_sum ≤ Mp0 :=
        Nat.le_trans (Nat.le_trans (le_mulSz W M_sum).1 (Nat.le_trans (le_mulSz W _).1 (le_addSz W _).1))
          (me_le_prodModPrimeSz W (L.length + 1) p M hp2)
      have hMsum_t : M_sum ≤ addSz W (addSz W Mp0) :=
        Nat.le_trans hMsum_Mp0 (Nat.le_trans (le_addSz W Mp0).1 (le_addSz W _).1)
      have hbar_B0 : barStep W (barSz W (mulSz W (mulSz W (addSz W (addSz W Mp0))))) ≤ B0 :=
        Nat.le_trans (Nat.le_add_left _ _) hB0
      exact Nat.le_trans (ruleCost_le_barStep (Nat.le_trans h1 (Nat.le_trans h2
        (addSz_mono (Nat.le_trans hMsum_t (Nat.le_trans (le_mulSz W _).1
          (Nat.le_trans (le_mulSz W _).1
            (Nat.le_trans (le_barSz W _).1 (le_barSz W _).1)))))))) hbar_B0
    have hbar_sum : barStep W (addSz W (addSz W (sumBound W (A :: L).length M_dl))) ≤ B0 := by
      let Mp0 := prodModPrimeSz W (L.length + 1) p M
      have hMsum_Mp0 : sumBound W (A :: L).length M_dl ≤ Mp0 := by
        rw [List.length_cons]
        exact Nat.le_trans (Nat.le_trans (le_mulSz W M_sum).1 (Nat.le_trans (le_mulSz W _).1 (le_addSz W _).1))
          (me_le_prodModPrimeSz W (L.length + 1) p M hp2)
      have h1 : addSz W (addSz W (sumBound W (A :: L).length M_dl)) ≤ addSz W (addSz W Mp0) :=
        addSz_mono (addSz_mono hMsum_Mp0)
      have hbar_B0 : barStep W (barSz W (mulSz W (mulSz W (addSz W (addSz W Mp0))))) ≤ B0 :=
        Nat.le_trans (Nat.le_add_left _ _) hB0
      exact Nat.le_trans (barStep_mono (Nat.le_trans h1 (Nat.le_trans (le_mulSz W _).1
        (Nat.le_trans (le_mulSz W _).1 (le_barSz W _).1)))) hbar_B0
    have hsum_B0 : sumStep W (A :: L).length M_dl ≤ B0 :=
      Nat.le_trans (sumStep_mono (by simp) (Nat.le_refl M_dl)) (Nat.le_trans (Nat.le_add_right _ _) hB0)
    have hinner : p * ruleCost (p * (2 * addSz W M_r + 4)) + sumStep W (A :: L).length M_dl +
        barStep W (addSz W (addSz W (sumBound W (A :: L).length M_dl))) ≤ (p + 2) * B0 := by
      have h1 := Nat.mul_le_mul_left p hrc_dl
      rw [Nat.add_mul p 2 B0, Nat.two_mul B0, ← Nat.add_assoc]
      exact Nat.add_le_add (Nat.add_le_add h1 hsum_B0) hbar_sum
    have hp1 : p + 2 ≤ (p + 2) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
    have hz_U : (W + 16) ^ 3 * ((A :: L).length + 1) *
        (p * ruleCost (p * (2 * addSz W M_r + 4)) + sumStep W (A :: L).length M_dl +
          barStep W (addSz W (addSz W (sumBound W (A :: L).length M_dl)))) ≤ (W + 16) ^ 3 * U := by
      refine Nat.le_trans (Nat.mul_le_mul_left _ hinner) ?_
      rw [List.length_cons, Nat.mul_assoc ((W + 16) ^ 3), Nat.mul_left_comm (L.length + 1 + 1) (p + 2),
          ← Nat.mul_assoc (p + 2)]
      exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul hp1 (by omega))
        (Nat.le_refl B0)) hB0_U)
    have hrc4 : ruleCost (4 * M_top2 + 5) ≤ U :=
      Nat.le_trans (ruleCost_mono (by have := Nat.le_trans (le_mulSz W M_top2).1 (le_addSz W _).1; omega)) hrc_4top2
    have hU3 : U ≤ (W + 16) ^ 3 * U := Nat.le_mul_of_pos_left U (Nat.pow_pos (by omega))
    have h3 : ∀ x : Nat, x + x + x = 3 * x := fun _ => by omega
    have hle := Nat.add_le_add (Nat.add_le_add (Nat.le_trans hrc_top2 hU3) hz_U) (Nat.le_trans hrc4 hU3)
    rw [h3, ← Nat.mul_assoc 3] at hle
    exact Nat.le_trans hle (Nat.le_trans (small_mul_pow_le (by omega))
      (Nat.mul_le_mul_right U (bar_pow_le (by omega))))
  have hEc_eq_const : FVecEq Γ₃re E_c (constVec W ((dlog p r + e) % (p - 1))) ((W + 16) ^ 158 * U) := by
    have h1 := frege_remConst_eq_const_of_fmodeq (M := M_top2) (M' := addSz W M_mul)
      hΓ₃re_top2 (maxSz_mono hdlogSum_c_sz (Nat.le_trans hMsum_Mp (Nat.le_trans hMp_top htop_top2)))
      htop2_1 (le_addSz W M_mul).1 (by omega : 1 ≤ p - 1) (by omega : p - 1 < 2 ^ K_e)
      hdl_add_lt (by omega : K_e + 1 ≤ K_e + 5) (by omega) (by omega) hz_sumc_re hsumc_mod
    refine fveceq_mono h1 ?_
    have hdiv_le : divConstUnit W (addSz W M_mul) ((W + 16) ^ 5 * U) ≤ (W + 16) ^ 79 * U := by
      have hU5 : U ≤ (W + 16) ^ 5 * U := Nat.le_mul_of_pos_left U (Nat.pow_pos (by omega))
      dsimp only [divConstUnit]
      have h2 : (W + 16) ^ 5 * U + barStep W (barSz W (mulSz W (mulSz W (addSz W M_mul)))) ≤ 2 * (W + 16) ^ 5 * U := by
        rw [Nat.two_mul, Nat.add_mul]; exact Nat.add_le_add_left (Nat.le_trans hbar_Mmul hU5) _
      exact Nat.le_trans h2
        (Nat.le_trans (small_mul_pow_le (by omega)) (Nat.mul_le_mul_right U (bar_pow_le (by omega))))
    have hin : (W + 16) ^ 79 * U + divConstUnit W (addSz W M_mul) ((W + 16) ^ 5 * U) ≤ 2 * (W + 16) ^ 79 * U := by
      rw [Nat.two_mul, Nat.add_mul]; exact Nat.add_le_add_left hdiv_le _
    exact Nat.le_trans (Nat.mul_le_mul_left _ hin) (pow_mul_small_le (a := 79) (b := 78) (by omega))
  -- Combine `P_c = pow(E_c) = constVec (g^e' mod p) = constVec ((r * g^e) % p) = R_prod`!
  let e' := (dlog p r + e) % (p - 1)
  have heq_Ec := eqVec_of_fveceq (M := M_top2) hΓ₃re_top2
    (maxSz_mono hEc_Mp (Nat.le_trans hMp_top htop_top2)) (maxSz_mono (maxSz_constVec W e') htop2_1) hEc_eq_const
  have hhit_Ec := frege_powPrimVec_hit (M := M_top2) hΓ₃re_top2
    (maxSz_mono hEc_Mp (Nat.le_trans hMp_top htop_top2)) htop2_1 (Nat.mod_lt (dlog p r + e) (by omega)) hpW
  have hpowC_const : FVecEq Γ₃re (powPrimVec W p E_c) (constVec W (powMod (primRoot p) e' p))
      ((W + 16) ^ 160 * U) := fun j => by
    refine (fderives_cut_and heq_Ec (hhit_Ec j)).mono ?_
    have hrc_top3 : ruleCost M_top3 ≤ U := Nat.le_trans hrc_top3_B hBbar_U
    have hpack_lin : 50 * (M_top2 + W * (4 * M_top2 + 4) + 4 * M_top2 + 5) ≤ (W + 16) * U := by
      have hW1 : M_top2 + W * (4 * M_top2 + 4) + 4 * M_top2 + 5 ≤ (W + 2) * (5 * M_top2 + 9) := by
        rw [Nat.add_mul W 2, Nat.two_mul]
        have : W * (4 * M_top2 + 4) ≤ W * (5 * M_top2 + 9) := Nat.mul_le_mul_left W (by omega)
        omega
      calc 50 * (M_top2 + W * (4 * M_top2 + 4) + 4 * M_top2 + 5)
          ≤ 50 * ((W + 2) * (5 * M_top2 + 9)) := Nat.mul_le_mul_left 50 hW1
        _ = (W + 2) * (50 * (5 * M_top2 + 9)) := by rw [Nat.mul_left_comm]
        _ ≤ (W + 16) * U := Nat.mul_le_mul (by omega) (Nat.le_trans (ruleCost_ge_50 M_top2) hrc_top2)
    have hcut_lin : 3610 * (Γ₃re.bSize + (eqVec E_c (constVec W e')).bSize +
        ((powPrimVec W p E_c j).iff (constVec W (powMod (primRoot p) e' p) j)).bSize) + 7120 ≤ U := by
      have h2 : (eqVec E_c (constVec W e')).bSize ≤ M_top3 :=
        Nat.le_trans (hadd_eq hEc_Mp) (Nat.le_trans htop_top2 htop2_top3)
      have h3 : ((powPrimVec W p E_c j).iff (constVec W (powMod (primRoot p) e' p) j)).bSize ≤ M_top3 := by
        have := hPowC_Mp j; have := maxSz_constVec W (powMod (primRoot p) e' p) j
        dsimp only [BForm.iff, BForm.bSize]; omega
      exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3610
        (Nat.add_le_add (Nat.add_le_add (Nat.le_trans hΓ₃re_top2 htop2_top3) h2) h3)) 7120)
        (Nat.le_trans (ruleCost_ge_3610 M_top3) hrc_top3)
    have hW158 : (W + 1) * ((W + 16) ^ 158 * U + 50 * (M_top2 + W * (4 * M_top2 + 4) + 4 * M_top2 + 5)) ≤
        2 * (W + 16) ^ 159 * U := by
      have h1 : (W + 16) * U ≤ (W + 16) ^ 158 * U :=
        Nat.mul_le_mul_right U (by simpa [Nat.pow_one] using bar_pow_le (W := W) (show 1 ≤ 158 by omega))
      have h2 : (W + 16) ^ 158 * U + 50 * (M_top2 + W * (4 * M_top2 + 4) + 4 * M_top2 + 5) ≤
          2 * ((W + 16) ^ 158 * U) :=
        Nat.le_trans (Nat.add_le_add_left (Nat.le_trans hpack_lin h1) _) (by rw [Nat.two_mul]; exact Nat.le_refl _)
      refine Nat.le_trans (Nat.mul_le_mul (show W + 1 ≤ W + 16 by omega) h2) ?_
      rw [Nat.mul_left_comm (W + 16) 2, ← Nat.mul_assoc (W + 16), Nat.mul_comm (W + 16),
          ← Nat.pow_succ, ← Nat.mul_assoc]; exact Nat.le_refl _
    have h4eq : ∀ x : Nat, 2 * x + x + x = 4 * x := fun _ => by omega
    have hle := Nat.add_le_add (Nat.add_le_add hW158
      (Nat.le_trans hhit_U (Nat.mul_le_mul_right U (bar_pow_le (show 4 ≤ 159 by omega)))))
      (Nat.le_trans hcut_lin (Nat.le_mul_of_pos_left U (Nat.pow_pos (a := W + 16) (n := 159) (by omega))))
    rw [Nat.mul_assoc 2] at hle
    have hle' : _ ≤ 4 * ((W + 16) ^ 159 * U) := Nat.le_trans hle (Nat.le_of_eq (h4eq _))
    rw [← Nat.mul_assoc 4] at hle'
    have hre_cut : ∀ a b c d : Nat, a + b + c + d = a + b + (c + d) := fun _ _ _ _ => by omega
    rw [hre_cut]; exact Nat.le_trans hle' (small_mul_pow_le (by omega))
  rw [powMod_primRoot_dlog_add hp hr1 hrp] at hpowC_const
  have hPc_const := fveceq_trans_u hΓ₃re_top2 (maxSz_mono hPc_Mp (Nat.le_trans hMp_top htop_top2))
    (maxSz_mono hPowC_Mp (Nat.le_trans hMp_top htop_top2)) (maxSz_mono (maxSz_constVec W _) htop2_1)
    hrc_top2 hPc_pow hpowC_const
  have hRprod_sz : (remConst W K p (mulVecW R_A (prodModPrime W K K_e p L))).maxSz M_rem :=
    maxSz_remConst (maxSz_mulVecW_simple (maxSz_mono hRA_Mp (Nat.le_trans hMp_top htop_top2))
      (maxSz_mono hPL_Mp (Nat.le_trans hMp_top htop_top2))) hmul1 K p
  have hrem1 : 1 ≤ M_rem := Nat.le_trans htop2_1 htop2_rem
  exact fveceq_mono (fveceq_trans_u (M := M_rem) (Nat.le_trans hΓ₃re_top2 htop2_rem)
    (maxSz_mono hPc_Mp (Nat.le_trans hMp_top (Nat.le_trans htop_top2 htop2_rem)))
    (maxSz_mono (maxSz_constVec W _) hrem1) hRprod_sz hrc_rem hPc_const
    (fveceq_symm_u (Nat.le_trans hΓ₃re_top2 htop2_rem) hRprod_sz
      (maxSz_mono (maxSz_constVec W _) hrem1) hrc_rem hRprod_const))
    (Nat.mul_le_mul_right U (bar_pow_le (by omega)))

/-- Opaque-unit core of `frege_prodModPrime_cons_rem`. -/
private theorem frege_prodModPrime_cons_rem_core {W M M_p B0 U0 U K K_p K_e p S₀ : Nat}
    {Γ : BForm} (A : BVec W) (L : List (BVec W))
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hL : ∀ X ∈ L, X.maxSz M) (hM : 1 ≤ M)
    (hp : IsPrime p) (hpKp : p ≤ 2 ^ K_p) (hpKe : p < 2 ^ K_e)
    (hKpKe : K_p + (L.length + 1) ≤ K_e) (h2KpK : 2 * K_p ≤ K)
    (hKW : 4 * K + 8 ≤ W) (hKeW : 4 * K_e + 18 ≤ W)
    (hzA : ZeroAbove Γ A K S₀)
    (hMp : prodModPrimeSz W (L.length + 1) p M ≤ M_p)
    (hB0 : prodPrimeBase W (L.length + 1) p M ≤ B0)
    (hS0_U0 : S₀ ≤ U0)
    (hB0_U0 : (p + 2) ^ 2 * (L.length + 3) * B0 ≤ U0)
    (hBar_U0 : (p + 2) ^ 2 * barStep W (barSz W (barSz W (barSz W (addSz W (addSz W M_p))))) ≤ U0)
    (hU0_U : (p + 2) ^ 2 * U0 ≤ U) :
    FVecEq Γ (prodModPrime W K K_e p (A :: L))
      (remConst W K p (mulVecW (remConst W K p A) (prodModPrime W K K_e p L)))
      ((W + 16) ^ 167 * U) := by
  have hp2 := hp.1
  have hKp1 : 1 ≤ K_p := by cases K_p with | zero => simp at hpKp; omega | succ _ => omega
  have hpK : p < 2 ^ K := by
    have h1 : 2 ^ K_p < 2 ^ (K_p + 1) := by
      rw [Nat.pow_succ]; have := Nat.pow_pos (a := 2) (n := K_p) (by omega); omega
    exact Nat.lt_of_le_of_lt hpKp (Nat.lt_of_lt_of_le h1 (two_pow_le_two_pow (by omega)))
  have hpW : p < 2 ^ W := Nat.lt_of_lt_of_le hpK (two_pow_le_two_pow (by omega))
  let R_A := remConst W K p A
  let Z_A := eqVec R_A (zeroVec W)
  let Z_L := hasZeroMod W K p L
  let Z_c := hasZeroMod W K p (A :: L)
  let E_L := remConst W K_e (p - 1) (dlogSumVec W K p L)
  let P_L := prodModPrime W K K_e p L
  let P_c := prodModPrime W K K_e p (A :: L)
  let R_prod := remConst W K p (mulVecW R_A P_L)
  let M_top := addSz W M_p
  let M_top2 := addSz W M_top
  let M_mul := mulSz W M_top
  let M_rem := addSz W (mulSz W (mulSz W M_mul))
  have hMp_top : M_p ≤ M_top := (le_addSz W M_p).1
  have htop_top2 : M_top ≤ M_top2 := (le_addSz W M_top).1
  have hM_Mp : M ≤ M_p := Nat.le_trans (le_prodModPrimeSz W (L.length + 1) p M (by omega)) hMp
  have hM_top : M ≤ M_top := Nat.le_trans hM_Mp hMp_top
  have htop1 : 1 ≤ M_top := Nat.le_trans hM hM_top
  have hmul1 : 1 ≤ M_mul := Nat.le_trans htop1 (le_mulSz W M_top).1
  have htop_rem : M_top ≤ M_rem :=
    Nat.le_trans (le_mulSz W M_top).1 (Nat.le_trans (le_mulSz W _).1
      (Nat.le_trans (le_mulSz W _).1 (le_addSz W _).1))
  have hAL : ∀ X ∈ A :: L, X.maxSz M := fun X hX => by
    rcases List.mem_cons.mp hX with rfl | hX'; exact hA; exact hL X hX'
  have hZA_Mp : Z_A.bSize ≤ M_p := Nat.le_trans (bSize_remConst_eq_zero_le_prodModPrimeSz hA hM) hMp
  have hZL_Mp : Z_L.bSize ≤ M_p :=
    Nat.le_trans (bSize_hasZeroMod_le_prodModPrimeSz hL hM)
      (Nat.le_trans (prodModPrimeSz_mono_len (Nat.le_succ L.length)) hMp)
  have hZc_Mp : Z_c.bSize ≤ M_p := Nat.le_trans (bSize_hasZeroMod_le_prodModPrimeSz hAL hM) hMp
  have hRA_Mp : R_A.maxSz M_p :=
    maxSz_mono (maxSz_remConst hA hM K p) (Nat.le_trans (mr_le_prodModPrimeSz W (L.length + 1) p M (by omega)) hMp)
  have hPL_Mp : P_L.maxSz M_p :=
    maxSz_mono (maxSz_prodModPrime hL hM K K_e (by omega))
      (Nat.le_trans (prodModPrimeSz_mono_len (Nat.le_succ L.length)) hMp)
  have hPc_Mp : P_c.maxSz M_p := maxSz_mono (maxSz_prodModPrime hAL hM K K_e (by omega)) hMp
  have hPowL_Mp : (powPrimVec W p E_L).maxSz M_p :=
    maxSz_mono (maxSz_powPrim_dlogSum hL hM (by omega))
      (Nat.le_trans (prodModPrimeSz_mono_len (Nat.le_succ L.length)) hMp)
  have hPowC_Mp : (powPrimVec W p (remConst W K_e (p - 1) (dlogSumVec W K p (A :: L)))).maxSz M_p :=
    maxSz_mono (maxSz_powPrim_dlogSum hAL hM (by omega)) hMp
  have hEL_Mp : E_L.maxSz M_p := by
    let M_dl := p * addSz W (addSz W (mulSz W (mulSz W M)))
    have hMdl_1 : 1 ≤ M_dl := Nat.le_trans (le_addSz W _).2 (Nat.le_mul_of_pos_left _ (by omega : 0 < p))
    have hdl : ∀ X ∈ L.map (fun Y => dlogVec W p (remConst W K p Y)), X.maxSz M_dl := by
      intro X hX; rcases List.mem_map.mp hX with ⟨Y, hY, rfl⟩
      exact maxSz_dlogVec_simple (maxSz_remConst (hL Y hY) hM K p) (le_addSz W _).2 (by omega)
    have hs : (dlogSumVec W K p L).maxSz (sumBound W L.length M_dl) :=
      maxSz_sumVecsW_le_sumBound hMdl_1 (by simp) hdl
    exact maxSz_mono (maxSz_remConst hs (Nat.le_trans hMdl_1 (le_sumBound W L.length M_dl)) K_e (p - 1))
      (Nat.le_trans (me_le_prodModPrimeSz W L.length p M hp2)
        (Nat.le_trans (prodModPrimeSz_mono_len (Nat.le_succ L.length)) hMp))
  have hRprod_sz : R_prod.maxSz M_rem :=
    maxSz_remConst (maxSz_mulVecW_simple (maxSz_mono hRA_Mp hMp_top) (maxSz_mono hPL_Mp hMp_top)) hmul1 K p
  have hBar_U0_plain : barStep W (barSz W (barSz W (barSz W M_top2))) ≤ U0 :=
    Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))) hBar_U0
  have hU0_le_U : U0 ≤ U := Nat.le_trans (Nat.le_mul_of_pos_left U0 (Nat.pow_pos (by omega))) hU0_U
  have htop2_b3 : M_top2 ≤ barSz W (barSz W (barSz W M_top2)) := le_barSz3 W M_top2
  have hrc_top : ruleCost M_top ≤ U0 :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans htop_top2
      (Nat.le_trans htop2_b3 (Nat.le_trans (le_barSz W _).1 (le_addSz W _).1)))) hBar_U0_plain
  have hrc_mul : ruleCost M_mul ≤ U0 :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (mulSz_mono htop_top2)
      (Nat.le_trans (mulSz_le_barSz W M_top2) (Nat.le_trans (le_barSz W _).1
        (Nat.le_trans (le_barSz W _).1 (Nat.le_trans (le_barSz W _).1 (le_addSz W _).1)))))) hBar_U0_plain
  have hms_top : mulStep W M_top ≤ U0 :=
    Nat.le_trans (mulStep_le_barStep_barSz W M_top)
      (Nat.le_trans (barStep_mono (barSz_mono htop_top2))
        (Nat.le_trans (barStep_mono (Nat.le_trans (le_barSz W _).1 (le_barSz W _).1)) hBar_U0_plain))
  have hMrem_b2 : M_rem ≤ barSz W (barSz W M_top2) :=
    Nat.le_trans (addSz_le_mulSz W _)
      (Nat.le_trans (mulSz_mono (mulSz_mono (mulSz_mono (mulSz_mono htop_top2)))) (mulSz4_le_barSz2 W M_top2))
  have hrc_rem : ruleCost M_rem ≤ U0 :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans hMrem_b2
      (Nat.le_trans (le_barSz W _).1 (Nat.le_trans (le_barSz W _).1 (le_addSz W _).1)))) hBar_U0_plain
  have hrc7_rem : ruleCost7 (orderBound W (4 * M_rem + 3)) ≤ U0 := by
    have h4 : 4 * M_rem + 3 ≤ barSz W (barSz W (barSz W M_top2)) := by
      have h1 : 4 * M_rem + 3 ≤ addSz W M_rem := by
        dsimp only [addSz]; have := Nat.mul_le_mul_right (M_rem + 2) (show 16 ≤ 16 * (W + 2) by omega); omega
      exact Nat.le_trans h1 (Nat.le_trans (addSz_mono hMrem_b2)
        (Nat.le_trans (addSz_le_mulSz W _) (mulSz_le_barSz W _)))
    exact Nat.le_trans (ruleCost7_orderBound_le_barStep (Nat.le_trans h4
      (Nat.le_trans (le_barSz W _).1 (le_addSz W _).1))) hBar_U0_plain
  have hMp16 : 16 * (M_p + 2) ≤ M_top := by dsimp only [M_top, addSz]; exact Nat.mul_le_mul_right _ (by omega)
  have hMt16 : 16 * (M_top + 2) ≤ M_top2 := by dsimp only [M_top2, addSz]; exact Nat.mul_le_mul_right _ (by omega)
  -- Branch 1: `Γ₁ := Γ.and Z_A`
  let Γ₁ := Γ.and Z_A
  have hΓ₁_top : Γ₁.bSize ≤ M_top := by dsimp only [Γ₁, BForm.bSize]; omega
  have hbr1 : FVecEq Γ₁ P_c R_prod ((W + 16) ^ 91 * U0) := by
    have hPc_z : FVecEq Γ₁ P_c (zeroVec W) ((W + 16) ^ 1 * U0) :=
      fveceq_mono (fveceq_iteVec_true (M := M_top) hΓ₁_top (Nat.le_trans hZc_Mp hMp_top)
        (maxSz_mono (maxSz_zeroVec W) htop1) (maxSz_mono hPowC_Mp hMp_top)
        ((frege_hasZeroMod_cons_of_head (M := M_top) A L (Nat.le_trans hΓ hM_top)
          (Nat.le_trans hZA_Mp hMp_top) (Nat.le_trans hZL_Mp hMp_top)).mono (taut_cost_le_ruleCost M_top)))
        (by rw [Nat.pow_one]; have h2 : U0 + U0 = 2 * U0 := by omega
            exact Nat.le_trans (Nat.add_le_add hrc_top hrc_top) (by rw [h2]; exact Nat.mul_le_mul_right U0 (by omega)))
    have hRA_z : FVecEq Γ₁ R_A (zeroVec W) ((W + 16) ^ 3 * U0) := by
      have h1 := fveceq_of_eqVec hΓ₁_top (maxSz_mono hRA_Mp hMp_top) (maxSz_mono (maxSz_zeroVec W) htop1)
        (fderives_andER_u (W := W) (M := M_top) (Nat.le_trans hΓ hM_top) (Nat.le_trans hZA_Mp hMp_top)
          (Nat.le_trans (barStep_mono (Nat.le_trans htop_top2 htop2_b3)) hBar_U0_plain))
      refine fveceq_mono h1 ?_
      have hU2 : U0 ≤ (W + 16) ^ 2 * U0 := Nat.le_mul_of_pos_left U0 (Nat.pow_pos (n := 2) (by omega))
      have hle := Nat.add_le_add hU2
        (Nat.le_trans (fveceq_of_eqVec_overhead_le W M_top) (Nat.mul_le_mul_left _ hrc_top))
      rw [← Nat.two_mul, ← Nat.mul_assoc 2] at hle; exact Nat.le_trans hle (small_mul_pow_le (by omega))
    have hmul_z : FVecEq Γ₁ (mulVecW R_A P_L) (constVec W 0) ((W + 16) ^ 8 * U0) := by
      rw [constVec_zero_eq_zeroVec W]
      have hc := frege_mulVecW_cong_pow (M := M_top) hΓ₁_top
        (maxSz_mono hRA_Mp hMp_top) (maxSz_mono (maxSz_zeroVec W) htop1)
        (maxSz_mono hPL_Mp hMp_top) (maxSz_mono hPL_Mp hMp_top) htop1 hms_top hRA_z
        (fveceq_mono (fveceq_refl Γ₁ _ hΓ₁_top (maxSz_mono hPL_Mp hMp_top))
          (by rw [Nat.pow_zero, Nat.one_mul]; exact hrc_top))
      have hz := fveceq_mono (frege_mulVecW_zeroL (M := M_top) hΓ₁_top (maxSz_mono hPL_Mp hMp_top) htop1)
        (by rw [Nat.pow_zero, Nat.one_mul]; exact hms_top : mulStep W M_top ≤ (W + 16) ^ 0 * U0)
      exact fveceq_mono (fveceq_trans_u (M := M_mul) (Nat.le_trans hΓ₁_top (le_mulSz W M_top).1)
        (maxSz_mulVecW_simple (maxSz_mono hRA_Mp hMp_top) (maxSz_mono hPL_Mp hMp_top))
        (maxSz_mulVecW_simple (maxSz_mono (maxSz_zeroVec W) htop1) (maxSz_mono hPL_Mp hMp_top))
        (maxSz_mono (maxSz_zeroVec W) hmul1) hrc_mul hc hz)
        (Nat.mul_le_mul_right U0 (bar_pow_le (by omega)))
    exact prodModPrime_cons_zero_combine hΓ₁_top (maxSz_mono hPc_Mp hMp_top)
      (maxSz_mono hRA_Mp hMp_top) (maxSz_mono hPL_Mp hMp_top) htop1 (by omega) hpK hKW
      hBar_U0_plain hPc_z hmul_z
  -- Branch 2: `Γ₂ := (Γ.and Z_A.neg).and Z_L`
  let Γ₀ := Γ.and Z_A.neg
  let Γ₂ := Γ₀.and Z_L
  have hΓ₀_top : Γ₀.bSize ≤ M_top := by dsimp only [Γ₀, BForm.bSize]; omega
  have hΓ₂_top : Γ₂.bSize ≤ M_top := by dsimp only [Γ₂, Γ₀, BForm.bSize]; omega
  have hbr2 : FVecEq Γ₂ P_c R_prod ((W + 16) ^ 91 * U0) := by
    have hPc_z : FVecEq Γ₂ P_c (zeroVec W) ((W + 16) ^ 1 * U0) :=
      fveceq_mono (fveceq_iteVec_true (M := M_top) hΓ₂_top (Nat.le_trans hZc_Mp hMp_top)
        (maxSz_mono (maxSz_zeroVec W) htop1) (maxSz_mono hPowC_Mp hMp_top)
        ((frege_hasZeroMod_cons_of_tail (M := M_top) A L hΓ₀_top
          (Nat.le_trans hZA_Mp hMp_top) (Nat.le_trans hZL_Mp hMp_top)).mono (taut_cost_le_ruleCost M_top)))
        (by rw [Nat.pow_one]; have h2 : U0 + U0 = 2 * U0 := by omega
            exact Nat.le_trans (Nat.add_le_add hrc_top hrc_top) (by rw [h2]; exact Nat.mul_le_mul_right U0 (by omega)))
    have hPL_z : FVecEq Γ₂ P_L (zeroVec W) ((W + 16) ^ 1 * U0) :=
      fveceq_mono (fveceq_iteVec_true (M := M_top) hΓ₂_top (Nat.le_trans hZL_Mp hMp_top)
        (maxSz_mono (maxSz_zeroVec W) htop1) (maxSz_mono hPowL_Mp hMp_top)
        (fderives_andER_u (W := W) (M := M_top) hΓ₀_top (Nat.le_trans hZL_Mp hMp_top)
          (Nat.le_trans (barStep_mono (Nat.le_trans htop_top2 htop2_b3)) hBar_U0_plain)))
        (by rw [Nat.pow_one]; have h2 : U0 + U0 = 2 * U0 := by omega
            exact Nat.le_trans (Nat.add_le_add (Nat.le_refl U0) hrc_top)
              (by rw [h2]; exact Nat.mul_le_mul_right U0 (by omega)))
    have hmul_z : FVecEq Γ₂ (mulVecW R_A P_L) (constVec W 0) ((W + 16) ^ 8 * U0) := by
      rw [constVec_zero_eq_zeroVec W]
      have hc := frege_mulVecW_cong_pow (M := M_top) hΓ₂_top
        (maxSz_mono hRA_Mp hMp_top) (maxSz_mono hRA_Mp hMp_top)
        (maxSz_mono hPL_Mp hMp_top) (maxSz_mono (maxSz_zeroVec W) htop1) htop1 hms_top
        (fveceq_mono (fveceq_refl Γ₂ _ hΓ₂_top (maxSz_mono hRA_Mp hMp_top))
          (by rw [Nat.pow_zero, Nat.one_mul]; exact hrc_top)) hPL_z
      have hz := fveceq_mono (frege_mulVecW_zeroR (M := M_top) hΓ₂_top (maxSz_mono hRA_Mp hMp_top) htop1)
        (by rw [Nat.pow_zero, Nat.one_mul]; exact hms_top : mulStep W M_top ≤ (W + 16) ^ 0 * U0)
      exact fveceq_mono (fveceq_trans_u (M := M_mul) (Nat.le_trans hΓ₂_top (le_mulSz W M_top).1)
        (maxSz_mulVecW_simple (maxSz_mono hRA_Mp hMp_top) (maxSz_mono hPL_Mp hMp_top))
        (maxSz_mulVecW_simple (maxSz_mono hRA_Mp hMp_top) (maxSz_mono (maxSz_zeroVec W) htop1))
        (maxSz_mono (maxSz_zeroVec W) hmul1) hrc_mul hc hz)
        (Nat.mul_le_mul_right U0 (bar_pow_le (by omega)))
    exact prodModPrime_cons_zero_combine hΓ₂_top (maxSz_mono hPc_Mp hMp_top)
      (maxSz_mono hRA_Mp hMp_top) (maxSz_mono hPL_Mp hMp_top) htop1 (by omega) hpK hKW
      hBar_U0_plain hPc_z hmul_z
  -- Branch 3: `Γ₃ := (Γ.and Z_A.neg).and Z_L.neg`
  let Γ₃ := Γ₀.and Z_L.neg
  have hΓ₃_top : Γ₃.bSize ≤ M_top := by dsimp only [Γ₃, Γ₀, BForm.bSize]; omega
  have hΓ₃_to_Γ : FDerives Γ₃ Γ (ruleCost M_top) := by
    have h1sz : Z_A.neg.bSize ≤ M_top := by dsimp only [BForm.bSize]; omega
    have h2sz : Z_L.neg.bSize ≤ M_top := by dsimp only [BForm.bSize]; omega
    let σ : Nat → BForm := fun | 0 => Γ | 1 => Z_A.neg | 2 => Z_L.neg | _ => .bot
    let T : BForm := .imp (.and (.and (.var 0) (.var 1)) (.var 2)) (.var 0)
    refine (fproves_of_small_taut 3 M_top σ T (by decide) (by decide)
      (fun i hi => by
        match i with
        | 0 => exact Nat.le_trans hΓ hM_top
        | 1 => exact h1sz
        | 2 => exact h2sz
        | _ + 3 => exact False.elim (by omega))
      (varsLt_of_bool T (by decide))
      (fun v => by simp only [T, BForm.bEval]; cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)).mono
      (taut_cost_le_ruleCost M_top)
  have hlt_RA_3 : FDerives Γ₃ (ltVec R_A (constVec W p)) ((W + 16) ^ 37 * U0) := by
    have hsz_lt : (ltVec R_A (constVec W p)).bSize ≤ M_top2 := by
      have h1 := bSize_ltVec_le (maxSz_mono hRA_Mp hMp_top) (maxSz_mono (maxSz_constVec W p) htop1)
      dsimp only [M_top2, addSz]
      have hW : W * (6 * M_top + 9) ≤ W * (16 * (M_top + 2)) := Nat.mul_le_mul_left W (by omega)
      have hre : 16 * (W + 2) * (M_top + 2) = W * (16 * (M_top + 2)) + 2 * (16 * (M_top + 2)) := by
        rw [Nat.mul_comm 16 (W + 2), Nat.mul_assoc, Nat.add_mul W 2]
      omega
    have hpb := fderives_pullback (M := M_top2) (Nat.le_trans hΓ₃_top htop_top2)
      (Nat.le_trans hΓ (Nat.le_trans hM_top htop_top2)) hsz_lt hΓ₃_to_Γ
      (frege_divConst_spec hΓ hA hM (by omega : 1 ≤ p) hpK hKW hzA).2.2.1
    refine hpb.mono ?_
    have hdiv_U0 : divConstUnit W M S₀ ≤ 2 * U0 := by
      have hbar_M : barStep W (barSz W (mulSz W (mulSz W M))) ≤ U0 :=
        Nat.le_trans (barStep_mono (barSz_mono (Nat.le_trans
          (mulSz_mono (mulSz_mono (Nat.le_trans hM_top htop_top2)))
          (Nat.le_trans (le_mulSz W _).1 (Nat.le_trans (le_mulSz W _).1 (mulSz4_le_barSz2 W M_top2))))))
          hBar_U0_plain
      dsimp only [divConstUnit]; rw [Nat.two_mul]; exact Nat.add_le_add hS0_U0 hbar_M
    have hrc_top2 : ruleCost M_top2 ≤ U0 :=
      Nat.le_trans (ruleCost_le_barStep (Nat.le_trans htop2_b3
        (Nat.le_trans (le_barSz W _).1 (le_addSz W _).1))) hBar_U0_plain
    have hU36 : U0 ≤ (W + 16) ^ 36 * U0 := Nat.le_mul_of_pos_left U0 (Nat.pow_pos (by omega))
    have h1_le : (W + 16) ^ 36 * divConstUnit W M S₀ ≤ 2 * ((W + 16) ^ 36 * U0) := by
      rw [Nat.mul_left_comm 2]; exact Nat.mul_le_mul_left _ hdiv_U0
    have h4 : ∀ x : Nat, x + 2 * x + x = 4 * x := fun _ => by omega
    have hle := Nat.add_le_add (Nat.add_le_add (Nat.le_trans hrc_top hU36) h1_le) (Nat.le_trans hrc_top2 hU36)
    rw [h4, ← Nat.mul_assoc 4] at hle; exact Nat.le_trans hle (small_mul_pow_le (by omega))
  have hlt_EL_Γ := (frege_dlogSumVec_divSpec (K := K) L hΓ hL hM hp hpKp hpKe (by omega) (by omega)).1
  have h200_le : 200 * (W + 4) ^ 3 * ruleCost7 (orderBound W (4 * M_rem + 3)) ≤ (W + 16) ^ 6 * U0 := by
    have h1 : 200 * (W + 4) ^ 3 ≤ (W + 16) ^ 6 := by
      have h3 : (W + 4) ^ 3 ≤ (W + 16) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have h5 : 16 * (16 * (W + 16) ^ 3) ≤ (W + 16) ^ 5 :=
        Nat.le_trans (Nat.mul_le_mul_left 16 (bar_16_mul_pow W 3)) (bar_16_mul_pow W 4)
      have hre : 200 * (W + 4) ^ 3 ≤ 16 * (16 * (W + 16) ^ 3) := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul (by omega) h3
      exact Nat.le_trans hre (Nat.le_trans h5 (bar_pow_le (by omega)))
    exact Nat.mul_le_mul h1 hrc7_rem
  have hbr3 : FVecEq Γ₃ P_c R_prod ((W + 16) ^ 166 * U) := by
    have hcs1 := frege_caseSplit_lt_range_vec (M := M_rem) (Nat.le_trans hΓ₃_top htop_rem)
      (maxSz_mono hRA_Mp (Nat.le_trans hMp_top htop_rem))
      (maxSz_mono hPc_Mp (Nat.le_trans hMp_top htop_rem)) hRprod_sz
      (Nat.le_trans htop1 htop_rem) hpW hlt_RA_3 (S₁ := (p + 2) * ((W + 16) ^ 164 * U0))
      (fun r hrp => by
        if hr0 : r = 0 then
          subst hr0; rw [constVec_zero_eq_zeroVec W]; intro j
          let σ : Nat → BForm := fun | 0 => Γ | 1 => Z_A | 2 => Z_L.neg | 3 => (P_c j).iff (R_prod j) | _ => .bot
          let T : BForm := .imp (.and (.and (.and (.var 0) (.neg (.var 1))) (.var 2)) (.var 1)) (.var 3)
          have hMp_rem : M_p ≤ M_rem := Nat.le_trans hMp_top htop_rem
          have h2sz : Z_L.neg.bSize ≤ 4 * M_rem + 3 := by dsimp only [BForm.bSize]; omega
          have h3sz : ((P_c j).iff (R_prod j)).bSize ≤ 4 * M_rem + 3 := by
            have := hPc_Mp j; have := hRprod_sz j; dsimp only [BForm.iff, BForm.bSize]; omega
          have ht : FDerives (Γ₃.and Z_A) ((P_c j).iff (R_prod j)) (10 ^ 10 * (4 * M_rem + 3 + 1)) :=
            fproves_of_small_taut 4 (4 * M_rem + 3) σ T (by decide) (by decide)
              (fun i hi => by
                match i with
                | 0 => exact Nat.le_trans hΓ (Nat.le_trans hM_Mp (Nat.le_trans hMp_rem (by omega)))
                | 1 => exact Nat.le_trans hZA_Mp (Nat.le_trans hMp_rem (by omega))
                | 2 => exact h2sz
                | 3 => exact h3sz
                | _ + 4 => exact False.elim (by omega))
              (varsLt_of_bool T (by decide))
              (fun v => by simp only [T, BForm.bEval]; cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> rfl)
          refine ht.mono (Nat.le_trans
            (by have := (orderBound_bounds W (4 * M_rem + 3)).1; dsimp only [ruleCost7]; omega)
            (Nat.le_trans hrc7_rem (Nat.le_trans (Nat.le_mul_of_pos_left U0 (Nat.pow_pos (by omega)))
              (Nat.le_mul_of_pos_left _ (by omega)))))
        else
          have hr1 : 1 ≤ r := by omega
          let Γ₃r := Γ₃.and (eqVec R_A (constVec W r))
          have heqRA_top : (eqVec R_A (constVec W r)).bSize ≤ M_top := by
            have h1 := bSize_eqVec_le hRA_Mp (maxSz_mono (maxSz_constVec W r) (Nat.le_trans hM hM_Mp))
            dsimp only [M_top, addSz]
            have hW : W * (4 * M_p + 4) ≤ W * (16 * (M_p + 2)) := Nat.mul_le_mul_left W (by omega)
            have hre : 16 * (W + 2) * (M_p + 2) = W * (16 * (M_p + 2)) + 2 * (16 * (M_p + 2)) := by
              rw [Nat.mul_comm 16 (W + 2), Nat.mul_assoc, Nat.add_mul W 2]
            omega
          have hΓ₃r_top2 : Γ₃r.bSize ≤ M_top2 := by dsimp only [Γ₃r, BForm.bSize]; omega
          have hΓ₃r_to_Γ : FDerives Γ₃r Γ (ruleCost M_top2) := by
            have h1sz : Z_A.neg.bSize ≤ M_top2 := by dsimp only [BForm.bSize]; omega
            have h2sz : Z_L.neg.bSize ≤ M_top2 := by dsimp only [BForm.bSize]; omega
            let σ : Nat → BForm := fun
              | 0 => Γ | 1 => Z_A.neg | 2 => Z_L.neg | 3 => eqVec R_A (constVec W r) | _ => .bot
            let T : BForm := .imp (.and (.and (.and (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 0)
            refine (fproves_of_small_taut 4 M_top2 σ T (by decide) (by decide)
              (fun i hi => by
                match i with
                | 0 => exact Nat.le_trans hΓ (Nat.le_trans hM_top htop_top2)
                | 1 => exact h1sz | 2 => exact h2sz
                | 3 => exact Nat.le_trans heqRA_top htop_top2 | _ + 4 => exact False.elim (by omega))
              (varsLt_of_bool T (by decide))
              (fun v => by
                simp only [T, BForm.bEval]; cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> rfl)).mono
              (taut_cost_le_ruleCost M_top2)
          have hlt_EL_3r : FDerives Γ₃r (ltVec E_L (constVec W (p - 1))) ((W + 16) ^ 41 * U0) := by
            have hsz_lt : (ltVec E_L (constVec W (p - 1))).bSize ≤ M_top2 := by
              have h1 := bSize_ltVec_le (maxSz_mono hEL_Mp hMp_top) (maxSz_mono (maxSz_constVec W (p - 1)) htop1)
              dsimp only [M_top2, addSz]
              have hW : W * (6 * M_top + 9) ≤ W * (16 * (M_top + 2)) := Nat.mul_le_mul_left W (by omega)
              have hre : 16 * (W + 2) * (M_top + 2) = W * (16 * (M_top + 2)) + 2 * (16 * (M_top + 2)) := by
                rw [Nat.mul_comm 16 (W + 2), Nat.mul_assoc, Nat.add_mul W 2]
              omega
            have hpb := fderives_pullback (M := M_top2) hΓ₃r_top2
              (Nat.le_trans hΓ (Nat.le_trans hM_top htop_top2)) hsz_lt hΓ₃r_to_Γ hlt_EL_Γ
            refine hpb.mono ?_
            have hp1 : p + 2 ≤ (p + 2) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
            have hsp_U0 : (W + 16) ^ 40 * (p + 2) * (L.length + 2) * prodPrimeBase W L.length p M ≤
                (W + 16) ^ 40 * U0 := by
              rw [Nat.mul_assoc ((W + 16) ^ 40), Nat.mul_assoc ((W + 16) ^ 40)]
              exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul hp1 (by omega))
                (Nat.le_trans (prodPrimeBase_mono_len (Nat.le_succ L.length)) hB0)) hB0_U0)
            have hrc_top2 : ruleCost M_top2 ≤ U0 :=
              Nat.le_trans (ruleCost_le_barStep (Nat.le_trans htop2_b3
                (Nat.le_trans (le_barSz W _).1 (le_addSz W _).1))) hBar_U0_plain
            have hU40 : U0 ≤ (W + 16) ^ 40 * U0 := Nat.le_mul_of_pos_left U0 (Nat.pow_pos (by omega))
            have h3 : ∀ x : Nat, x + x + x = 3 * x := fun _ => by omega
            have hle := Nat.add_le_add (Nat.add_le_add (Nat.le_trans hrc_top2 hU40) hsp_U0) (Nat.le_trans hrc_top2 hU40)
            rw [h3, ← Nat.mul_assoc 3] at hle; exact Nat.le_trans hle (small_mul_pow_le (by omega))
          have htop2_rem : M_top2 ≤ M_rem :=
            Nat.le_trans (addSz_le_mulSz W M_top) (Nat.le_trans (le_mulSz W M_mul).1
              (Nat.le_trans (le_mulSz W _).1 (le_addSz W _).1))
          have hcs2 := frege_caseSplit_lt_range_vec (M := M_rem) (Nat.le_trans hΓ₃r_top2 htop2_rem)
            (maxSz_mono hEL_Mp (Nat.le_trans hMp_top htop_rem))
            (maxSz_mono hPc_Mp (Nat.le_trans hMp_top htop_rem)) hRprod_sz
            (Nat.le_trans htop1 htop_rem) (by omega : p - 1 < 2 ^ W) hlt_EL_3r
            (fun e hep => prodModPrime_cons_nonzero_case A L hΓ hA hL hM hp hpKp hpKe hKpKe h2KpK
              hKW hKeW hr1 hrp hep hMp hB0 hB0_U0 hBar_U0)
          refine fveceq_mono hcs2 ?_
          have hin : (W + 16) ^ 163 * U0 + 200 * (W + 4) ^ 3 * ruleCost7 (orderBound W (4 * M_rem + 3)) ≤
              2 * (W + 16) ^ 163 * U0 := by
            rw [Nat.two_mul, Nat.add_mul]
            exact Nat.add_le_add_left (Nat.le_trans h200_le (Nat.mul_le_mul_right U0 (bar_pow_le (by omega)))) _
          have h41 : (W + 16) ^ 41 * U0 ≤ (p + 2) * ((W + 16) ^ 163 * U0) :=
            Nat.le_trans (Nat.mul_le_mul_right U0 (bar_pow_le (by omega))) (Nat.le_mul_of_pos_left _ (by omega))
          have hmul : (p - 1 + 2) * ((W + 16) ^ 163 * U0 +
              200 * (W + 4) ^ 3 * ruleCost7 (orderBound W (4 * M_rem + 3))) ≤
              2 * ((p + 2) * ((W + 16) ^ 163 * U0)) := by
            refine Nat.le_trans (Nat.mul_le_mul (by omega : p - 1 + 2 ≤ p + 2) hin) ?_
            rw [Nat.mul_assoc 2, Nat.mul_left_comm (p + 2) 2]; exact Nat.le_refl _
          have h3 : ∀ x : Nat, x + 2 * x = 3 * x := fun _ => by omega
          have hle := Nat.add_le_add h41 hmul
          rw [h3, Nat.mul_left_comm 3 (p + 2), ← Nat.mul_assoc 3] at hle
          exact Nat.le_trans hle (Nat.mul_le_mul_left (p + 2) (small_mul_pow_le (by omega))))
    refine fveceq_mono hcs1 ?_
    have hin : (p + 2) * ((W + 16) ^ 164 * U0) +
        200 * (W + 4) ^ 3 * ruleCost7 (orderBound W (4 * M_rem + 3)) ≤
        2 * ((p + 2) * ((W + 16) ^ 164 * U0)) := by
      rw [Nat.two_mul]
      exact Nat.add_le_add_left (Nat.le_trans h200_le
        (Nat.le_trans (Nat.mul_le_mul_right U0 (bar_pow_le (by omega))) (Nat.le_mul_of_pos_left _ (by omega)))) _
    have hmul : (p + 2) * ((p + 2) * ((W + 16) ^ 164 * U0) +
        200 * (W + 4) ^ 3 * ruleCost7 (orderBound W (4 * M_rem + 3))) ≤ 2 * ((W + 16) ^ 164 * U) := by
      refine Nat.le_trans (Nat.mul_le_mul_left (p + 2) hin) ?_
      rw [Nat.mul_left_comm (p + 2) 2, ← Nat.mul_assoc (p + 2), ← Nat.pow_two (p + 2),
          Nat.mul_left_comm ((p + 2) ^ 2) ((W + 16) ^ 164)]
      exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left ((W + 16) ^ 164) hU0_U)
    have h3 : ∀ x : Nat, x + 2 * x = 3 * x := fun _ => by omega
    have hle := Nat.add_le_add (Nat.mul_le_mul (bar_pow_le (W := W) (show 37 ≤ 164 by omega)) hU0_le_U) hmul
    rw [h3, ← Nat.mul_assoc 3] at hle
    exact Nat.le_trans hle (Nat.le_trans (small_mul_pow_le (by omega)) (Nat.mul_le_mul_right U (bar_pow_le (by omega))))
  -- Combine all 3 branches:
  have hbr23 := fveceq_caseSplit (M := M_rem) (Nat.le_trans hΓ₀_top htop_rem)
    (Nat.le_trans hZL_Mp (Nat.le_trans hMp_top htop_rem))
    (maxSz_mono hPc_Mp (Nat.le_trans hMp_top htop_rem)) hRprod_sz hbr2 hbr3
  have hbr123 := fveceq_caseSplit (M := M_rem) (Nat.le_trans hΓ (Nat.le_trans hM_top htop_rem))
    (Nat.le_trans hZA_Mp (Nat.le_trans hMp_top htop_rem))
    (maxSz_mono hPc_Mp (Nat.le_trans hMp_top htop_rem)) hRprod_sz hbr1 hbr23
  refine fveceq_mono hbr123 ?_
  have h91 : (W + 16) ^ 91 * U0 ≤ (W + 16) ^ 166 * U := Nat.mul_le_mul (bar_pow_le (by omega)) hU0_le_U
  have hU166 : U0 ≤ (W + 16) ^ 166 * U := Nat.le_trans hU0_le_U (Nat.le_mul_of_pos_left U (Nat.pow_pos (by omega)))
  have h5 : ∀ x : Nat, x + (x + x + x) + x = 5 * x := fun _ => by omega
  have hle := Nat.add_le_add (Nat.add_le_add h91 (Nat.add_le_add (Nat.add_le_add h91
    (Nat.le_refl ((W + 16) ^ 166 * U))) (Nat.le_trans hrc_rem hU166))) (Nat.le_trans hrc_rem hU166)
  rw [h5, ← Nat.mul_assoc 5] at hle; exact Nat.le_trans hle (small_mul_pow_le (by omega))

/-- Remainder-form cons recurrence for `prodModPrime`:
`prodModPrime W K K_e p (A :: L) = remConst W K p (mulVecW (remConst W K p A) (prodModPrime W K K_e p L))`. -/
theorem frege_prodModPrime_cons_rem {W M K K_p K_e p S₀ : Nat} {Γ : BForm}
    (A : BVec W) (L : List (BVec W))
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hL : ∀ X ∈ L, X.maxSz M) (hM : 1 ≤ M)
    (hp : IsPrime p) (hpKp : p ≤ 2 ^ K_p) (hpKe : p < 2 ^ K_e)
    (hKpKe : K_p + (L.length + 1) ≤ K_e) (h2KpK : 2 * K_p ≤ K)
    (hKW : 4 * K + 8 ≤ W) (hKeW : 4 * K_e + 18 ≤ W)
    (hzA : ZeroAbove Γ A K S₀) :
    FVecEq Γ (prodModPrime W K K_e p (A :: L))
      (remConst W K p (mulVecW (remConst W K p A) (prodModPrime W K K_e p L)))
      ((W + 16) ^ 167 * prodConsUnit W (L.length + 1) p M S₀) :=
  let U0 := (p + 2) ^ 4 * (L.length + 3) ^ 2 * prodConsBase W (L.length + 1) p M S₀
  frege_prodModPrime_cons_rem_core (M_p := prodModPrimeSz W (L.length + 1) p M)
    (B0 := prodPrimeBase W (L.length + 1) p M) (U0 := U0)
    (U := prodConsUnit W (L.length + 1) p M S₀)
    A L hΓ hA hL hM hp hpKp hpKe hKpKe h2KpK hKW hKeW hzA
    (Nat.le_refl _) (Nat.le_refl _)
    (by
      dsimp only [U0, prodConsBase]
      exact Nat.le_trans (Nat.le_trans (Nat.le_add_right S₀ _) (Nat.le_add_right _ _))
        (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))))
    (by
      dsimp only [U0, prodConsBase]
      have hp24 : (p + 2) ^ 2 ≤ (p + 2) ^ 4 := by
        rw [show (4 : Nat) = 2 + 2 from rfl, Nat.pow_add]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
      have hL12 : L.length + 3 ≤ (L.length + 3) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
      exact Nat.mul_le_mul (Nat.mul_le_mul hp24 hL12) (Nat.le_trans (Nat.le_add_left _ S₀) (Nat.le_add_right _ _)))
    (by
      dsimp only [U0, prodConsBase]
      have hp24 : (p + 2) ^ 2 ≤ (p + 2) ^ 4 * (L.length + 3) ^ 2 := by
        rw [show (4 : Nat) = 2 + 2 from rfl, Nat.pow_add, Nat.mul_assoc]
        exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
      exact Nat.mul_le_mul hp24 (Nat.le_add_left _ _))
    (by
      dsimp only [U0, prodConsUnit]
      rw [← Nat.mul_assoc ((p + 2) ^ 2), ← Nat.mul_assoc ((p + 2) ^ 2), ← Nat.pow_add,
          show 2 + 4 = 6 from rfl, show L.length + 1 + 2 = L.length + 3 by omega]
      exact Nat.le_refl _)

/-- Opaque-unit core of `frege_prodModPrime_cons`. -/
private def frege_prodModPrime_cons_core {W M M_p U K K_p K_e p S₀ : Nat} {Γ : BForm}
    (A : BVec W) (L : List (BVec W))
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hL : ∀ X ∈ L, X.maxSz M) (hM : 1 ≤ M)
    (hp : IsPrime p) (hpKp : p ≤ 2 ^ K_p) (hpKe : p < 2 ^ K_e)
    (hKpKe : K_p + (L.length + 1) ≤ K_e) (h2KpK : 2 * K_p ≤ K)
    (hKW : 4 * K + 8 ≤ W) (hKeW : 4 * K_e + 18 ≤ W)
    (hzA : ZeroAbove Γ A K S₀)
    (hMp : prodModPrimeSz W (L.length + 1) p M ≤ M_p)
    (hS0_U : S₀ ≤ U) (hPUnit_U : prodPrimeUnit W L.length p M ≤ U)
    (hCUnit_U : prodConsUnit W (L.length + 1) p M S₀ ≤ U)
    (hBar_U : barStep W (barSz W (barSz W (barSz W (addSz W (addSz W M_p))))) ≤ U) :
    FModEq Γ p (2 * K + K_p + 4) (barSz W (barSz W (barSz W (addSz W (addSz W M_p)))))
      (prodModPrime W K K_e p (A :: L)) (mulVecW A (prodModPrime W K K_e p L))
      ((W + 16) ^ 187 * U) := by
  have hp2 := hp.1
  have hKp1 : 1 ≤ K_p := by cases K_p with | zero => simp at hpKp; omega | succ _ => omega
  have hpK : p < 2 ^ K := by
    have h1 : 2 ^ K_p < 2 ^ (K_p + 1) := by
      rw [Nat.pow_succ]; have := Nat.pow_pos (a := 2) (n := K_p) (by omega); omega
    exact Nat.lt_of_le_of_lt hpKp (Nat.lt_of_lt_of_le h1 (two_pow_le_two_pow (by omega)))
  let R_A := remConst W K p A
  let P_L := prodModPrime W K K_e p L
  let P_c := prodModPrime W K K_e p (A :: L)
  let R_prod := remConst W K p (mulVecW R_A P_L)
  let M_top := addSz W M_p
  let M_top2 := addSz W M_top
  let M_mul := mulSz W M_top
  let M_rem := addSz W (mulSz W (mulSz W M_mul))
  have hMp_top : M_p ≤ M_top := (le_addSz W M_p).1
  have htop_top2 : M_top ≤ M_top2 := (le_addSz W M_top).1
  have hM_Mp : M ≤ M_p := Nat.le_trans (le_prodModPrimeSz W (L.length + 1) p M (by omega)) hMp
  have hM_top : M ≤ M_top := Nat.le_trans hM_Mp hMp_top
  have htop1 : 1 ≤ M_top := Nat.le_trans hM hM_top
  have hmul1 : 1 ≤ M_mul := Nat.le_trans htop1 (le_mulSz W M_top).1
  have htop_rem : M_top ≤ M_rem :=
    Nat.le_trans (le_mulSz W M_top).1 (Nat.le_trans (le_mulSz W _).1
      (Nat.le_trans (le_mulSz W _).1 (le_addSz W _).1))
  have hrem1 : 1 ≤ M_rem := Nat.le_trans htop1 htop_rem
  have hAL : ∀ X ∈ A :: L, X.maxSz M := fun X hX => by
    rcases List.mem_cons.mp hX with rfl | hX'; exact hA; exact hL X hX'
  have hRA_Mp : R_A.maxSz M_p :=
    maxSz_mono (maxSz_remConst hA hM K p) (Nat.le_trans (mr_le_prodModPrimeSz W (L.length + 1) p M (by omega)) hMp)
  have hPL_Mp : P_L.maxSz M_p :=
    maxSz_mono (maxSz_prodModPrime hL hM K K_e (by omega))
      (Nat.le_trans (prodModPrimeSz_mono_len (Nat.le_succ L.length)) hMp)
  have hPc_Mp : P_c.maxSz M_p := maxSz_mono (maxSz_prodModPrime hAL hM K K_e (by omega)) hMp
  have hMmul_sz : (mulVecW R_A P_L).maxSz M_mul :=
    maxSz_mulVecW_simple (maxSz_mono hRA_Mp hMp_top) (maxSz_mono hPL_Mp hMp_top)
  have hAMul_sz : (mulVecW A P_L).maxSz M_mul :=
    maxSz_mulVecW_simple (maxSz_mono hA hM_top) (maxSz_mono hPL_Mp hMp_top)
  have hRprod_sz : R_prod.maxSz M_rem := maxSz_remConst hMmul_sz hmul1 K p
  have hMrem_b2 : M_rem ≤ barSz W (barSz W M_top2) :=
    Nat.le_trans (addSz_le_mulSz W _)
      (Nat.le_trans (mulSz_mono (mulSz_mono (mulSz_mono (mulSz_mono htop_top2)))) (mulSz4_le_barSz2 W M_top2))
  have hbar_top : barStep W M_top ≤ U :=
    Nat.le_trans (barStep_mono (Nat.le_trans htop_top2 (le_barSz3 W M_top2))) hBar_U
  have hbar_bMmul : barStep W (barSz W M_mul) ≤ U :=
    Nat.le_trans (barStep_mono (barSz_mono (Nat.le_trans (mulSz_mono htop_top2)
      (Nat.le_trans (mulSz_le_barSz W M_top2) (le_barSz W _).1)))) hBar_U
  have hbar_Mrem2 : barStep W (mulSz W (addSz W (addSz W M_rem))) ≤ U :=
    Nat.le_trans (barStep_mono (Nat.le_trans (mulSz_mono (addSz_mono (addSz_mono hMrem_b2)))
      (mulSz_addSz2_le_barSz W _))) hBar_U
  have hbar_Mrem : barStep W (mulSz W (addSz W M_rem)) ≤ U :=
    Nat.le_trans (barStep_mono (mulSz_mono (le_addSz W _).1)) hbar_Mrem2
  have hrc_mul_rem : ruleCost (mulSz W M_rem) ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (mulSz_mono hMrem_b2)
      (Nat.le_trans (mulSz_le_barSz W _) (Nat.le_trans (le_barSz W _).1 (le_addSz W _).1)))) hBar_U
  have hvs_mul_rem : vecStep W (mulSz W M_rem) ≤ U :=
    Nat.le_trans (vecStep_le_barStep (Nat.le_trans (mulSz_mono hMrem_b2)
      (Nat.le_trans (mulSz_le_barSz W _) (Nat.le_trans (le_barSz W _).1 (le_addSz W _).1)))) hBar_U
  have hrc_add_rem : ruleCost (addSz W (mulSz W M_rem)) ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (addSz_mono (Nat.le_trans (mulSz_mono hMrem_b2)
      (Nat.le_trans (mulSz_le_barSz W _) (le_barSz W _).1)))) hBar_U
  have hrc7_top : ruleCost7 (orderBound W M_top) ≤ U :=
    Nat.le_trans (ruleCost7_orderBound_le_barStep (Nat.le_trans htop_top2
      (Nat.le_trans (le_barSz3 W M_top2) (Nat.le_trans (le_barSz W _).1 (le_addSz W _).1)))) hBar_U
  have hbar_Mmul2 : barStep W (barSz W (mulSz W (mulSz W M_mul))) ≤ U :=
    Nat.le_trans (barStep_mono (barSz_mono (Nat.le_trans
      (mulSz_mono (mulSz_mono (mulSz_mono htop_top2)))
      (Nat.le_trans (le_mulSz W _).1 (mulSz4_le_barSz2 W M_top2))))) hBar_U
  have hbar_M : barStep W (barSz W (mulSz W (mulSz W M))) ≤ U :=
    Nat.le_trans (barStep_mono (barSz_mono (Nat.le_trans
      (mulSz_mono (mulSz_mono (Nat.le_trans hM_top htop_top2)))
      (Nat.le_trans (le_mulSz W _).1 (Nat.le_trans (le_mulSz W _).1 (mulSz4_le_barSz2 W M_top2)))))) hBar_U
  -- 1. `P_c ≡ R_prod (mod p)` (`(W + 16)^169 * U`)
  have h1_mod : FModEq Γ p (K + 1) M_rem P_c R_prod ((W + 16) ^ 169 * U) :=
    fmodeq_of_fveceq_u (M := M_rem) (K := K + 1) (m := p)
      (Nat.le_trans hΓ (Nat.le_trans hM_top htop_rem))
      (maxSz_mono hPc_Mp (Nat.le_trans hMp_top htop_rem)) hRprod_sz hrem1 hrc_mul_rem hvs_mul_rem
      (fveceq_mono (frege_prodModPrime_cons_rem A L hΓ hA hL hM hp hpKp hpKe hKpKe h2KpK hKW hKeW hzA)
        (Nat.mul_le_mul_left _ hCUnit_U))
  -- 2. `R_prod ≡ mulVecW R_A P_L (mod p)` (`(W + 16)^108 * U`)
  have hlt_RA := (frege_divConst_spec hΓ hA hM (by omega : 1 ≤ p) hpK hKW hzA).2.2.1
  have hz_RA : ZeroAbove Γ R_A K_p ((W + 16) ^ 37 * U) := by
    refine zeroAbove_mono (zeroAbove_of_lt_constVec_le (M := M_top) (Nat.le_trans hΓ hM_top)
      (maxSz_mono hRA_Mp hMp_top) htop1 hpKp (by omega) hlt_RA) (Nat.le_refl K_p) ?_
    have hdiv : divConstUnit W M S₀ ≤ 2 * U := by
      dsimp only [divConstUnit]; rw [Nat.two_mul]; exact Nat.add_le_add hS0_U hbar_M
    have h1 : (W + 16) ^ 36 * divConstUnit W M S₀ ≤ 2 * ((W + 16) ^ 36 * U) := by
      rw [Nat.mul_left_comm 2]; exact Nat.mul_le_mul_left _ hdiv
    have h2 : (W + 1) * ruleCost7 (orderBound W M_top) ≤ (W + 16) ^ 36 * U :=
      Nat.mul_le_mul (Nat.le_trans (by omega : W + 1 ≤ W + 16)
        (by simpa [Nat.pow_one] using bar_pow_le (W := W) (show 1 ≤ 36 by omega))) hrc7_top
    have h3 : ∀ x : Nat, 2 * x + x = 3 * x := fun _ => by omega
    have hle := Nat.add_le_add h1 h2; rw [h3, ← Nat.mul_assoc 3] at hle
    exact Nat.le_trans hle (small_mul_pow_le (by omega))
  have hz_PL : ZeroAbove Γ P_L K_p ((W + 16) ^ 63 * U) :=
    zeroAbove_mono (frege_prodModPrime_lt L hΓ hL hM hp hpKp hpKe (by omega) (by omega)).2
      (Nat.le_refl K_p) (Nat.mul_le_mul (bar_pow_le (show 45 ≤ 63 by omega)) hPUnit_U)
  have hz_mul : ZeroAbove Γ (mulVecW R_A P_L) K ((W + 16) ^ 68 * U) :=
    zeroAbove_mono (zeroAbove_mulVecW_u (Nat.le_trans hΓ hM_top) (maxSz_mono hRA_Mp hMp_top)
      (maxSz_mono hPL_Mp hMp_top) htop1 hbar_top
      (zeroAbove_mono hz_RA (Nat.le_refl K_p) (Nat.mul_le_mul_right U (bar_pow_le (show 37 ≤ 63 by omega)))) hz_PL)
      (by omega : K_p + K_p ≤ K) (Nat.mul_le_mul_right U (by
        rw [Nat.mul_add, ← Nat.pow_add, show 4 + 63 = 67 from rfl]
        have h16 : 16 * (W + 16) ^ 67 ≤ (W + 16) ^ 68 := bar_16_mul_pow W 67
        have h1 : 1 ≤ (W + 16) ^ 67 := Nat.pow_pos (by omega)
        omega))
  have h2_mod : FModEq Γ p (K + 1) M_rem R_prod (mulVecW R_A P_L) ((W + 16) ^ 108 * U) :=
    fmodeq_symm_u (M := M_rem) (Nat.le_trans hΓ (Nat.le_trans hM_top htop_rem))
      (maxSz_mono hMmul_sz (Nat.le_trans (le_mulSz W M_mul).1 (Nat.le_trans (le_mulSz W _).1 (le_addSz W _).1)))
      hRprod_sz hrem1 hrc_add_rem
      (fmodeq_mono (fmodeq_of_remConst (M := M_mul) (Nat.le_trans hΓ (Nat.le_trans hM_top (le_mulSz W M_top).1))
        hMmul_sz hmul1 (by omega : 1 ≤ p) hpK hKW hz_mul) (Nat.le_refl _)
        (Nat.le_trans (le_mulSz W _).1 (le_addSz W _).1)
        (pow_mul_add_U_le (a := 68) (b := 38) hbar_Mmul2))
  -- 3. `mulVecW R_A P_L ≡ mulVecW A P_L (mod p)` (`(W + 16)^83 * U`)
  have hRA_mod : FModEq Γ p (K + 1) M_mul R_A A ((W + 16) ^ 40 * U) :=
    fmodeq_symm_u (M := M_mul) (Nat.le_trans hΓ (Nat.le_trans hM_top (le_mulSz W M_top).1))
      (maxSz_mono hA (Nat.le_trans hM_top (le_mulSz W M_top).1))
      (maxSz_mono hRA_Mp (Nat.le_trans hMp_top (le_mulSz W M_top).1)) hmul1
      (Nat.le_trans (ruleCost_mono (addSz_mono (mulSz_mono (Nat.le_trans (le_mulSz W M_mul).1
        (Nat.le_trans (le_mulSz W _).1 (le_addSz W _).1))))) hrc_add_rem)
      (fmodeq_mono (fmodeq_of_remConst hΓ hA hM (by omega : 1 ≤ p) hpK hKW hzA) (Nat.le_refl _)
        (mulSz_mono hM_top) (by
          have hdiv : divConstUnit W M S₀ ≤ 2 * U := by
            dsimp only [divConstUnit]; rw [Nat.two_mul]; exact Nat.add_le_add hS0_U hbar_M
          have h1 : (W + 16) ^ 38 * divConstUnit W M S₀ ≤ 2 * (W + 16) ^ 38 * U := by
            rw [Nat.mul_assoc 2, Nat.mul_left_comm 2]; exact Nat.mul_le_mul_left _ hdiv
          exact Nat.le_trans h1 (small_mul_pow_le (by omega))))
  have hPL_refl : FModEq Γ p (K + 1) M_mul P_L P_L ((W + 16) ^ 0 * U) :=
    fmodeq_mono (fmodeq_refl (m := p)
      (Nat.le_trans hΓ (Nat.le_trans hM_top (le_mulSz W M_top).1))
      (maxSz_mono hPL_Mp (Nat.le_trans hMp_top (le_mulSz W M_top).1)) hmul1)
      (Nat.zero_le (K + 1)) hmul1 (by
        rw [Nat.pow_zero, Nat.one_mul]
        exact Nat.le_trans (ruleCost_mono (addSz_mono (mulSz_mono (Nat.le_trans (le_mulSz W M_mul).1
          (Nat.le_trans (le_mulSz W _).1 (le_addSz W _).1))))) hrc_add_rem)
  have h3_mod : FModEq Γ p (K + 1 + K + K_p + 1) (addSz W (mulSz W M_mul))
      (mulVecW R_A P_L) (mulVecW A P_L) ((W + 16) ^ 82 * U) :=
    fmodeq_mono (fmodeq_mul_u (M := M_mul) (Nat.le_trans hΓ (Nat.le_trans hM_top (le_mulSz W M_top).1))
      (maxSz_mono hRA_Mp (Nat.le_trans hMp_top (le_mulSz W M_top).1))
      (maxSz_mono hA (Nat.le_trans hM_top (le_mulSz W M_top).1))
      (maxSz_mono hPL_Mp (Nat.le_trans hMp_top (le_mulSz W M_top).1))
      (maxSz_mono hPL_Mp (Nat.le_trans hMp_top (le_mulSz W M_top).1)) hmul1 hbar_bMmul
      (zeroAbove_mono hzA (Nat.le_refl K)
        (Nat.le_trans hS0_U (Nat.le_mul_of_pos_left U (Nat.pow_pos (n := 63) (by omega)))))
      hz_PL hRA_mod hPL_refl) (Nat.le_refl _) (Nat.le_refl _) (Nat.mul_le_mul_right U (bar_pow_le (by omega)))
  -- Combine `h1_mod` + `h2_mod` + `h3_mod`:
  have h12 : FModEq Γ p (K + 1 + 1) (addSz W M_rem) P_c (mulVecW R_A P_L) ((W + 16) ^ 178 * U) :=
    fmodeq_mono (fmodeq_trans_u (M := M_rem) (Nat.le_trans hΓ (Nat.le_trans hM_top htop_rem))
      (maxSz_mono hPc_Mp (Nat.le_trans hMp_top htop_rem)) hRprod_sz
      (maxSz_mono hMmul_sz (Nat.le_trans (le_mulSz W M_mul).1 (Nat.le_trans (le_mulSz W _).1 (le_addSz W _).1)))
      hrem1 hbar_Mrem h1_mod h2_mod) (Nat.le_refl _) (Nat.le_refl _) (Nat.mul_le_mul_right U (bar_pow_le (by omega)))
  have h123 : FModEq Γ p (K + 1 + K + K_p + 1 + 1) (addSz W (addSz W M_rem))
      P_c (mulVecW A P_L) ((W + 16) ^ 187 * U) :=
    fmodeq_mono (fmodeq_trans_u (M := addSz W M_rem)
      (Nat.le_trans hΓ (Nat.le_trans hM_top (Nat.le_trans htop_rem (le_addSz W M_rem).1)))
      (maxSz_mono hPc_Mp (Nat.le_trans hMp_top (Nat.le_trans htop_rem (le_addSz W M_rem).1)))
      (maxSz_mono hMmul_sz (Nat.le_trans (le_mulSz W M_mul).1 (Nat.le_trans (le_mulSz W _).1
        (Nat.le_trans (le_addSz W _).1 (le_addSz W M_rem).1))))
      (maxSz_mono hAMul_sz (Nat.le_trans (le_mulSz W M_mul).1 (Nat.le_trans (le_mulSz W _).1
        (Nat.le_trans (le_addSz W _).1 (le_addSz W M_rem).1))))
      (Nat.le_trans hrem1 (le_addSz W M_rem).1) hbar_Mrem2
      (fmodeq_mono h12 (by omega : K + 1 + 1 ≤ K + 1 + K + K_p + 1) (Nat.le_refl _) (Nat.le_refl _))
      (fmodeq_mono h3_mod (Nat.le_refl _)
        (Nat.le_trans (addSz_mono (le_mulSz W (mulSz W M_mul)).1) (le_addSz W M_rem).1)
        (Nat.le_refl _))) (Nat.le_refl _) (Nat.le_refl _) (Nat.mul_le_mul_right U (bar_pow_le (by omega)))
  exact fmodeq_mono h123 (by omega)
    (Nat.le_trans (addSz_mono (addSz_mono hMrem_b2)) (addSz2_le_barSz W _)) (Nat.le_refl _)

/-- Modular congruence cons recurrence for `prodModPrime`:
`FModEq Γ p (2 * K + K_p + 4) ... (prodModPrime W K K_e p (A :: L)) (mulVecW A (prodModPrime W K K_e p L))`. -/
def frege_prodModPrime_cons {W M K K_p K_e p S₀ : Nat} {Γ : BForm}
    (A : BVec W) (L : List (BVec W))
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hL : ∀ X ∈ L, X.maxSz M) (hM : 1 ≤ M)
    (hp : IsPrime p) (hpKp : p ≤ 2 ^ K_p) (hpKe : p < 2 ^ K_e)
    (hKpKe : K_p + (L.length + 1) ≤ K_e) (h2KpK : 2 * K_p ≤ K)
    (hKW : 4 * K + 8 ≤ W) (hKeW : 4 * K_e + 18 ≤ W)
    (hzA : ZeroAbove Γ A K S₀) :
    FModEq Γ p (2 * K + K_p + 4)
      (barSz W (barSz W (barSz W (addSz W (addSz W (prodModPrimeSz W (L.length + 1) p M))))))
      (prodModPrime W K K_e p (A :: L)) (mulVecW A (prodModPrime W K K_e p L))
      ((W + 16) ^ 187 * prodConsUnit W (L.length + 1) p M S₀) :=
  frege_prodModPrime_cons_core (M_p := prodModPrimeSz W (L.length + 1) p M)
    (U := prodConsUnit W (L.length + 1) p M S₀)
    A L hΓ hA hL hM hp hpKp hpKe hKpKe h2KpK hKW hKeW hzA (Nat.le_refl _)
    (by
      dsimp only [prodConsUnit, prodConsBase]
      exact Nat.le_trans (Nat.le_trans (Nat.le_add_right S₀ _) (Nat.le_add_right _ _))
        (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))))
    (by
      dsimp only [prodPrimeUnit, prodConsUnit, prodConsBase]
      have hp46 : (p + 2) ^ 4 ≤ (p + 2) ^ 6 := by
        rw [show (6 : Nat) = 4 + 2 from rfl, Nat.pow_add]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
      have hL2 : (L.length + 2) ^ 2 ≤ (L.length + 1 + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hB : prodPrimeBase W L.length p M ≤
          S₀ + prodPrimeBase W (L.length + 1) p M +
            barStep W (barSz W (barSz W (barSz W (addSz W (addSz W (prodModPrimeSz W (L.length + 1) p M)))))) :=
        Nat.le_trans (prodPrimeBase_mono_len (Nat.le_succ L.length))
          (Nat.le_trans (Nat.le_add_left _ S₀) (Nat.le_add_right _ _))
      exact Nat.mul_le_mul (Nat.mul_le_mul hp46 hL2) hB)
    (Nat.le_refl _)
    (by
      dsimp only [prodConsUnit, prodConsBase]
      exact Nat.le_trans (Nat.le_add_left _ _)
        (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))))

/-! ## Section 2: CRT Lagrange Reconstruction (`invMod`, `crtCoeff`, `crtReconstruct`) -/

/-- Choice-free modular multiplicative inverse of `a` modulo `m` via `bezoutPos`. -/
def invMod (a m : Nat) : Nat :=
  let r := bezoutPos a m
  if r.2.2 then r.1 % m else (m - r.1 % m) % m

/-- Specification of `invMod`: for `1 ≤ a`, `2 ≤ m`, `Nat.gcd a m = 1`,
`invMod a m < m` and `(a * invMod a m) % m = 1`. -/
theorem invMod_spec {a m : Nat} (ha : 1 ≤ a) (hm : 2 ≤ m) (hcop : Nat.gcd a m = 1) :
    invMod a m < m ∧ (a * invMod a m) % m = 1 := by
  have hs := bezoutPos_spec a m
  dsimp only [invMod] at hs ⊢
  rw [hcop] at hs
  have hu : (bezoutPos a m).1 ≤ m := hs.2.1 (by omega)
  have hv : (bezoutPos a m).2.1 ≤ a := hs.2.2 ha (by omega)
  have heq := hs.1
  cases hdir : (bezoutPos a m).2.2 with
  | true =>
      rw [hdir] at heq
      let u := (bezoutPos a m).1; let v := (bezoutPos a m).2.1
      refine ⟨Nat.mod_lt u (by omega), ?_⟩
      calc (a * (u % m)) % m = ((a % m) * ((u % m) % m)) % m := Nat.mul_mod a (u % m) m
        _ = ((a % m) * (u % m)) % m := by rw [Nat.mod_mod]
        _ = (a * u) % m := (Nat.mul_mod a u m).symm
        _ = (u * a) % m := by rw [Nat.mul_comm]
        _ = (v * m + 1) % m := by rw [heq]
        _ = (1 + m * v) % m := by rw [Nat.add_comm, Nat.mul_comm]
        _ = 1 % m := Nat.add_mul_mod_self_left 1 m v
        _ = 1 := Nat.mod_eq_of_lt (by omega)
  | false =>
      rw [hdir] at heq
      let u := (bezoutPos a m).1; let v := (bezoutPos a m).2.1
      have heq' : v * m = u * a + 1 := heq
      refine ⟨Nat.mod_lt _ (by omega), ?_⟩
      have hu_lt : u < m := by
        if h : u = m then
          have h1 : (v * m) % m = (m * a + 1) % m := by
            have h0 := congrArg (· % m) heq'; rw [h] at h0; exact h0
          rw [Nat.mul_mod_left, Nat.add_comm, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt (by omega : 1 < m)] at h1
          exact False.elim (by omega)
        else omega
      rw [Nat.mod_eq_of_lt hu_lt]
      have hmul : (m - u) * a = (a - v) * m + 1 := by
        have h1 : (m - u) * a + u * a = m * a := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hu_lt)]
        have h2 : (a - v) * m + v * m = a * m := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hv]
        rw [Nat.mul_comm a m] at h2; omega
      calc (a * ((m - u) % m)) % m
          = ((a % m) * (((m - u) % m) % m)) % m := Nat.mul_mod a ((m - u) % m) m
        _ = ((a % m) * ((m - u) % m)) % m := by rw [Nat.mod_mod]
        _ = (a * (m - u)) % m := (Nat.mul_mod a (m - u) m).symm
        _ = ((m - u) * a) % m := by rw [Nat.mul_comm]
        _ = ((a - v) * m + 1) % m := by rw [hmul]
        _ = (1 + m * (a - v)) % m := by rw [Nat.add_comm, Nat.mul_comm]
        _ = 1 % m := Nat.add_mul_mod_self_left 1 m (a - v)
        _ = 1 := Nat.mod_eq_of_lt (by omega)

/-- Product splitting at index `i`: `ps[i] * prodList (ps.eraseIdx i) = prodList ps`. -/
theorem prodList_eraseIdx_mul : ∀ (ps : List Nat) (i : Nat) (hi : i < ps.length),
    ps[i] * prodList (ps.eraseIdx i) = prodList ps
  | [], _, hi => False.elim (by simp at hi)
  | p :: rest, 0, _ => by simp [prodList]
  | p :: rest, i + 1, hi => by
      simp only [List.eraseIdx_cons_succ, prodList, List.getElem_cons_succ]
      rw [Nat.mul_left_comm, prodList_eraseIdx_mul rest i (by simp at hi; omega)]

/-- Quotient of `prodList ps` by `ps[i]` equals `prodList (ps.eraseIdx i)`. -/
theorem prodList_div_eq {ps : List Nat} {i : Nat} (hi : i < ps.length) (hpos : 0 < ps[i]) :
    prodList ps / ps[i] = prodList (ps.eraseIdx i) := by
  rw [← prodList_eraseIdx_mul ps i hi, Nat.mul_div_cancel_left _ hpos]

/-- In a duplicate-free list, `ps[i]` is not a member of `ps.eraseIdx i`. -/
theorem not_mem_eraseIdx_of_nodup : ∀ {ps : List Nat}, ps.Nodup → ∀ {i : Nat} (hi : i < ps.length),
    ps[i] ∉ ps.eraseIdx i
  | [], _, _, hi => False.elim (by simp at hi)
  | _ :: _, hnd, 0, _ => by
      rcases List.nodup_cons.mp hnd with ⟨hnm, _⟩; simpa using hnm
  | _ :: rest, hnd, i + 1, hi => by
      rcases List.nodup_cons.mp hnd with ⟨hnm, hnd'⟩
      simp only [List.eraseIdx_cons_succ, List.getElem_cons_succ, List.mem_cons, not_or]
      refine ⟨fun heq => hnm (heq ▸ List.getElem_mem (by simp at hi; omega)),
        not_mem_eraseIdx_of_nodup hnd' (by simp at hi; omega)⟩

/-- For distinct indices `i ≠ j` in `ps`, `ps[i] ∈ ps.eraseIdx j`. -/
theorem mem_eraseIdx_of_ne : ∀ {ps : List Nat} {i j : Nat} (hi : i < ps.length),
    j < ps.length → i ≠ j → ps[i] ∈ ps.eraseIdx j
  | [], _, _, hi, _, _ => False.elim (by simp at hi)
  | _ :: _, 0, 0, _, _, hne => False.elim (hne rfl)
  | _ :: _, 0, _ + 1, _, _, _ => by simp
  | _ :: _, i + 1, 0, hi, _, _ => by simp [List.getElem_mem (by simp at hi; omega)]
  | _ :: _, i + 1, j + 1, hi, hj, hne => by
      simp only [List.eraseIdx_cons_succ, List.getElem_cons_succ, List.mem_cons]
      exact Or.inr (mem_eraseIdx_of_ne (by simp at hi; omega) (by simp at hj; omega) (by omega))

/-- For a duplicate-free list of primes `ps`, `prodList ps / ps[i]` is coprime to `ps[i]`. -/
theorem prodList_div_coprime {ps : List Nat} (hpr : ∀ p ∈ ps, IsPrime p) (hnd : ps.Nodup)
    {i : Nat} (hi : i < ps.length) : Nat.gcd (prodList ps / ps[i]) ps[i] = 1 := by
  have hpi : IsPrime ps[i] := hpr _ (List.getElem_mem hi)
  rw [prodList_div_eq hi (by have := hpi.1; omega), Nat.gcd_comm]
  exact isPrime_coprime_prodList hpi (fun q hq => hpr q (List.mem_of_mem_eraseIdx hq))
    (fun q hq heq => not_mem_eraseIdx_of_nodup hnd hi (heq ▸ hq))

/-- For distinct indices `i ≠ j`, `ps[i]` divides `prodList ps / ps[j]`. -/
theorem dvd_prodList_div_of_ne {ps : List Nat} {i j : Nat}
    (hi : i < ps.length) (hj : j < ps.length) (hne : i ≠ j) (hpos : 0 < ps[j]) :
    ps[i] ∣ prodList ps / ps[j] := by
  rw [prodList_div_eq hj hpos]
  exact dvd_prodList_of_mem (mem_eraseIdx_of_ne hi hj hne)

/-- Lagrange CRT basis coefficient `c_i = (P / p_i) * invMod (P / p_i) p_i`. -/
def crtCoeff (ps : List Nat) (i : Nat) : Nat :=
  let P := prodList ps
  let p := ps.getD i 1
  let M_i := P / p
  M_i * invMod M_i p

/-- Specification of `crtCoeff`: for distinct primes `ps` and `i < ps.length`,
`crtCoeff ps i < prodList ps`, `crtCoeff ps i % ps[i] = 1`, and `ps[j] ∣ crtCoeff ps i` for `j ≠ i`. -/
theorem crtCoeff_spec {ps : List Nat} (hpr : ∀ p ∈ ps, IsPrime p) (hnd : ps.Nodup)
    {i : Nat} (hi : i < ps.length) :
    crtCoeff ps i < prodList ps ∧ crtCoeff ps i % ps[i] = 1 ∧
      ∀ j (hj : j < ps.length), j ≠ i → ps[j] ∣ crtCoeff ps i := by
  have hpi : IsPrime ps[i] := hpr _ (List.getElem_mem hi)
  have hget : ps.getD i 1 = ps[i] := by simp [List.getD, hi]
  dsimp only [crtCoeff]; rw [hget]
  have hMi_pos : 0 < prodList ps / ps[i] := by
    rw [prodList_div_eq hi (by have := hpi.1; omega)]
    exact prodList_pos _ (fun q hq => by have := (hpr q (List.mem_of_mem_eraseIdx hq)).1; omega)
  have hinv := invMod_spec (by omega : 1 ≤ prodList ps / ps[i]) hpi.1 (prodList_div_coprime hpr hnd hi)
  refine ⟨?_, hinv.2, fun j hj hne => Nat.dvd_mul_right_of_dvd
    (dvd_prodList_div_of_ne hj hi hne (by have := hpi.1; omega)) _⟩
  calc (prodList ps / ps[i]) * invMod (prodList ps / ps[i]) ps[i]
      < (prodList ps / ps[i]) * ps[i] := Nat.mul_lt_mul_of_pos_left hinv.1 hMi_pos
    _ = prodList ps := by rw [Nat.mul_comm, prodList_div_eq hi (by have := hpi.1; omega),
                              prodList_eraseIdx_mul ps i hi]

/-- List of weighted CRT residue terms `rs[j] * crtCoeff ps j`. -/
def crtTerms (W : Nat) (ps : List Nat) (rs : List (BVec W)) : List (BVec W) :=
  List.ofFn fun j : Fin ps.length => mulVecW (rs.getD j.1 (zeroVec W)) (constVec W (crtCoeff ps j.1))

/-- Explicit polynomial-size CRT reconstruction formula vector:
`(∑_j rs[j] * crtCoeff ps j) mod (prodList ps)`. -/
def crtReconstruct (W K_M : Nat) (ps : List Nat) (rs : List (BVec W)) : BVec W :=
  remConst W K_M (prodList ps) (sumVecsW (crtTerms W ps rs))

/-- Formula size bound for `sumVecsW (crtTerms W ps rs)`. -/
def crtSumSz (W L M : Nat) : Nat := sumBound W L (mulSz W M)

/-- Formula size bound for `crtReconstruct W K_M ps rs`. -/
def crtReconSz (W L M : Nat) : Nat := addSz W (mulSz W (mulSz W (crtSumSz W L M)))

/-- Size bound for `sumVecsW (crtTerms W ps rs)`. -/
theorem maxSz_crtSum {W M : Nat} (ps : List Nat) (rs : List (BVec W))
    (hM : 1 ≤ M) (hrs : ∀ X ∈ rs, X.maxSz M) :
    (sumVecsW (crtTerms W ps rs)).maxSz (crtSumSz W ps.length M) := by
  refine maxSz_sumVecsW_le_sumBound (le_mulSz W M).2.2 (by dsimp only [crtTerms]; simp) ?_
  intro X hX; rcases List.mem_ofFn.mp hX with ⟨j, rfl⟩
  have hr : (rs.getD j.1 (zeroVec W)).maxSz M := by
    if hj : j.1 < rs.length then
      simp only [List.getD, List.getElem?_eq_getElem hj, Option.getD_some]; exact hrs _ (List.getElem_mem hj)
    else
      have hge : rs.length ≤ j.1 := by omega
      simp only [List.getD, List.getElem?_eq_none hge, Option.getD_none]; exact maxSz_mono (maxSz_zeroVec W) hM
  exact maxSz_mulVecW_simple hr (maxSz_mono (maxSz_constVec W _) hM)

/-- Size bound for `crtReconstruct W K_M ps rs`. -/
theorem maxSz_crtReconstruct {W M : Nat} (K_M : Nat) (ps : List Nat) (rs : List (BVec W))
    (hM : 1 ≤ M) (hrs : ∀ X ∈ rs, X.maxSz M) :
    (crtReconstruct W K_M ps rs).maxSz (crtReconSz W ps.length M) :=
  maxSz_remConst (maxSz_crtSum ps rs hM hrs)
    (Nat.le_trans (le_mulSz W M).2.2 (le_sumBound W ps.length (mulSz W M))) K_M (prodList ps)

/-- Helper: a list whose entries are all `zeroVec W` sums to `zeroVec W` in linear cost. -/
private theorem frege_sumVecsW_all_zero {W M Lmax U : Nat} {Γ : BForm} (xs : List (BVec W))
    (hM : 1 ≤ M) (hΓ : Γ.bSize ≤ M) (hlen : xs.length ≤ Lmax)
    (hzero : ∀ X ∈ xs, X = zeroVec W)
    (hrcM : ruleCost M ≤ U) (hU_mc : sumMoveCost W Lmax M ≤ U) :
    FVecEq Γ (sumVecsW xs) (zeroVec W) ((Lmax + 4) * (W + 16) * U) := by
  have hxs : ∀ X ∈ xs, X.maxSz M := fun X hX => by rw [hzero X hX]; exact maxSz_mono (maxSz_zeroVec W) hM
  have h1 := frege_sumVecsW_zero (S := ruleCost M) hM hΓ xs hxs (fun X hX => by
    rw [hzero X hX]; exact fveceq_refl Γ (zeroVec W) hΓ (maxSz_mono (maxSz_zeroVec W) hM))
  refine fveceq_mono h1 ?_
  have hmc : sumMoveCost W xs.length M ≤ U := by
    have hle : sumMoveCost W xs.length M ≤ sumMoveCost W Lmax M := by
      dsimp only [sumMoveCost]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add (sumStep_mono hlen (Nat.le_refl M))
        (vecStep_mono (addSz_mono (sumBound_mono hlen (Nat.le_refl M)))))
    exact Nat.le_trans hle hU_mc
  have hin : (W + 12) * ruleCost M + sumMoveCost W xs.length M ≤ (W + 16) * U := by
    have hre : (W + 12) * U + U = (W + 13) * U := by rw [Nat.add_mul (W + 12) 1 U, Nat.one_mul]
    exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left (W + 12) hrcM) hmc)
      (by rw [hre]; exact Nat.mul_le_mul_right U (by omega))
  exact Nat.le_trans (Nat.mul_le_mul (by omega : xs.length + 1 ≤ Lmax + 4) hin)
    (by rw [Nat.mul_assoc]; exact Nat.le_refl _)

/-- Single-nonzero summation: if `L[j] = zeroVec W` for every `j ≠ i`, then `sumVecsW L = L[i]`. -/
theorem frege_sumVecsW_single {W M U : Nat} {Γ : BForm} (L : List (BVec W)) (i : Nat) (hi : i < L.length)
    (hM : 1 ≤ M) (hΓ : Γ.bSize ≤ M) (hL : ∀ X ∈ L, X.maxSz M)
    (hzero : ∀ j (hj : j < L.length), j ≠ i → L[j] = zeroVec W)
    (hU_mc : sumMoveCost W L.length M ≤ U)
    (hU_bar : barStep W (addSz W (sumBound W L.length M)) ≤ U) :
    FVecEq Γ (sumVecsW L) L[i] ((L.length + 4) * (W + 16) ^ 4 * U) := by
  let xi := L[i]'hi
  let L₁ := L.take i
  let L₂ := L.drop (i + 1)
  have hsplit : L = L₁ ++ (xi :: L₂) := by
    have h1 := (List.take_append_drop i L).symm
    rw [List.drop_eq_getElem_cons hi] at h1; exact h1
  have hL₁ : ∀ X ∈ L₁, X.maxSz M := fun X hX => hL X (List.mem_of_mem_take hX)
  have hL₂ : ∀ X ∈ L₂, X.maxSz M := fun X hX => hL X (List.mem_of_mem_drop hX)
  have hLi : xi.maxSz M := hL _ (List.getElem_mem hi)
  have hL₁_len : L₁.length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hL₂_len : L₂.length = L.length - (i + 1) := List.length_drop
  have hlen_eq : L₁.length + (xi :: L₂).length = L.length := by simp [hL₁_len, hL₂_len]; omega
  let B := sumBound W L.length M
  let B1 := addSz W B
  let Mtop := addSz W B1
  have hM_B : M ≤ B := le_sumBound W L.length M
  have hB_B1 : B ≤ B1 := (le_addSz W B).1
  have hM_B1 : M ≤ B1 := Nat.le_trans hM_B hB_B1
  have hB1_t : B1 ≤ Mtop := (le_addSz W B1).1
  have hΓ1 : Γ.bSize ≤ B1 := Nat.le_trans hΓ hM_B1
  have hB1_1 : 1 ≤ B1 := Nat.le_trans hM hM_B1
  have hS1_sz : (sumVecsW L₁).maxSz B1 :=
    maxSz_mono (maxSz_sumVecsW_le_sumBound (L := L.length) hM (by omega) hL₁) hB_B1
  have hS2_sz : (sumVecsW L₂).maxSz B1 :=
    maxSz_mono (maxSz_sumVecsW_le_sumBound (L := L.length) hM (by omega) hL₂) hB_B1
  have hSc_sz : (sumVecsW (xi :: L₂)).maxSz B1 :=
    maxSz_mono (maxSz_sumVecsW_le_sumBound (L := L.length) hM (by simp [hL₂_len])
      (fun X hX => by rcases List.mem_cons.mp hX with rfl | h; exact hLi; exact hL₂ X h)) hB_B1
  have hLi_1 : xi.maxSz B1 := maxSz_mono hLi hM_B1
  have hZ_1 : (zeroVec W).maxSz B1 := maxSz_mono (maxSz_zeroVec W) hB1_1
  have hrcM : ruleCost M ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans hM_B1 (Nat.le_trans (le_barSz W B1).1 (le_addSz W _).1))) hU_bar
  have hvsB1 : vecStep W B1 ≤ U :=
    Nat.le_trans (vecStep_le_barStep (Nat.le_trans (le_barSz W B1).1 (le_addSz W _).1)) hU_bar
  have hrc_Mtop : ruleCost Mtop ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (addSz_mono (le_barSz W B1).1)) hU_bar
  have hss2 : sumStep W L₂.length M ≤ U := by
    have h1 : sumStep W L₂.length M ≤ sumStep W L.length M := sumStep_mono (by omega) (Nat.le_refl M)
    have h2 : sumStep W L.length M ≤ sumMoveCost W L.length M := by
      dsimp only [sumMoveCost]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by omega))
    exact Nat.le_trans h1 (Nat.le_trans h2 hU_mc)
  have happ : FVecEq Γ (sumVecsW L) (addVecW (sumVecsW L₁) (sumVecsW (xi :: L₂)))
      ((L.length + 4) * (W + 16) ^ 2 * U) := by
    have h1 := frege_sumVecsW_append hM hΓ L₁ (xi :: L₂) hL₁
      (fun X hX => by rcases List.mem_cons.mp hX with rfl | h; exact hLi; exact hL₂ X h)
    rw [hlen_eq] at h1
    have h1' : FVecEq Γ (sumVecsW L) (addVecW (sumVecsW L₁) (sumVecsW (xi :: L₂)))
        ((2 * W + 32) * (L₁.length + 3) * (sumMoveCost W L.length M + vecStep W B1)) := by
      have heq : sumVecsW L = sumVecsW (L₁ ++ xi :: L₂) := congrArg sumVecsW hsplit
      rw [heq]; exact h1
    refine fveceq_mono h1' ?_
    have hsum : sumMoveCost W L.length M + vecStep W B1 ≤ 2 * U := by
      rw [Nat.two_mul]; exact Nat.add_le_add hU_mc hvsB1
    have hc : (2 * W + 32) * (L₁.length + 3) * 2 ≤ (L.length + 4) * (W + 16) ^ 2 := by
      have hW2 : 2 * W + 32 = 2 * (W + 16) := by omega
      have h4 : 4 * (W + 16) ≤ (W + 16) ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (by omega)
      calc (2 * W + 32) * (L₁.length + 3) * 2
          = (L₁.length + 3) * (4 * (W + 16)) := by
              rw [hW2, show (4 : Nat) = 2 * 2 from rfl]; ac_rfl
        _ ≤ (L.length + 4) * (W + 16) ^ 2 := Nat.mul_le_mul (by omega) h4
    exact Nat.le_trans (Nat.mul_le_mul_left _ hsum)
      (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right U hc)
  have hz1 : FVecEq Γ (sumVecsW L₁) (zeroVec W) ((L.length + 4) * (W + 16) * U) :=
    frege_sumVecsW_all_zero L₁ hM hΓ (by omega)
      (fun X hX => by
        rcases List.mem_iff_getElem.mp hX with ⟨k, hk, rfl⟩
        rw [List.getElem_take]; exact hzero k (by omega) (by omega)) hrcM hU_mc
  have hz2 : FVecEq Γ (sumVecsW L₂) (zeroVec W) ((L.length + 4) * (W + 16) * U) :=
    frege_sumVecsW_all_zero L₂ hM hΓ (by omega)
      (fun X hX => by
        rcases List.mem_iff_getElem.mp hX with ⟨k, hk, rfl⟩
        rw [List.getElem_drop]; exact hzero (i + 1 + k) (by omega) (by omega)) hrcM hU_mc
  have hcons : FVecEq Γ (sumVecsW (xi :: L₂)) (addVecW xi (sumVecsW L₂)) (1 * U) :=
    fveceq_mono (frege_sumVecsW_cons hM hΓ xi L₂ hLi hL₂) (by rw [Nat.one_mul]; exact hss2)
  have hLiS2_sz : (addVecW xi (sumVecsW L₂)).maxSz B1 :=
    maxSz_addVecW_simple (maxSz_mono hLi hM_B) (maxSz_sumVecsW_le_sumBound (L := L.length) hM (by omega) hL₂)
  have hLiZ_sz : (addVecW xi (zeroVec W)).maxSz B1 :=
    maxSz_addVecW_simple (maxSz_mono hLi hM_B) (maxSz_mono (maxSz_zeroVec W) (Nat.le_trans hM hM_B))
  have hSc_Li : FVecEq Γ (sumVecsW (xi :: L₂)) xi
      (((W + 16) * (1 + (L.length + 4) * (W + 16)) + 5) * U) := by
    have s1 := fveceq_add_cong_top hΓ1 hLi_1 hLi_1 hS2_sz hZ_1 hU_bar (fveceq_refl_top xi hΓ1 hLi_1 hU_bar) hz2
    have s2 := fveceq_add_zeroR_top hΓ1 hLi_1 hB1_1 hU_bar
    have s0 := fveceq_trans_top hΓ1 hSc_sz hLiS2_sz hLiZ_sz hU_bar hcons s1
    have s02 := fveceq_trans_top hΓ1 hSc_sz hLiZ_sz hLi_1 hU_bar s0 s2
    exact fveceq_mono s02 (Nat.mul_le_mul_right U (by omega))
  have hAdd_sz : (addVecW (sumVecsW L₁) (sumVecsW (xi :: L₂))).maxSz Mtop := maxSz_addVecW_simple hS1_sz hSc_sz
  have hZLi_sz : (addVecW (zeroVec W) xi).maxSz Mtop := maxSz_addVecW_simple hZ_1 hLi_1
  have htop_step := fveceq_add_cong_top hΓ1 hS1_sz hZ_1 hSc_sz hLi_1 hU_bar hz1 hSc_Li
  have h0Li : FVecEq Γ (addVecW (zeroVec W) xi) xi (1 * U) := fveceq_add_zeroL_top hΓ1 hLi_1 hB1_1 hU_bar
  have hSL_sz : (sumVecsW L).maxSz Mtop :=
    maxSz_mono (maxSz_sumVecsW_le_sumBound (L := L.length) hM (by omega) hL) (Nat.le_trans hB_B1 hB1_t)
  have ht1 := fveceq_trans (Nat.le_trans hΓ1 hB1_t) hSL_sz hAdd_sz hZLi_sz happ htop_step
  have ht2 := fveceq_trans (Nat.le_trans hΓ1 hB1_t) hSL_sz hZLi_sz (maxSz_mono hLi_1 hB1_t) ht1 h0Li
  refine fveceq_mono ht2 ?_
  let p := W + 16
  let n := L.length + 4
  have hp16 : 16 ≤ p := by dsimp only [p]; omega
  have hp1 : 1 ≤ p := by omega
  have hp2 : p ^ 2 = p * p := Nat.pow_two p
  have hp3 : p ^ 3 = p * p ^ 2 := by rw [show (3 : Nat) = 2 + 1 from rfl, Nat.pow_succ, Nat.mul_comm]
  have hp4 : p ^ 4 = p * p ^ 3 := by rw [show (4 : Nat) = 3 + 1 from rfl, Nat.pow_succ, Nat.mul_comm]
  have hn4 : 4 ≤ n := by dsimp only [n]; omega
  have h1p3 : 1 ≤ p ^ 3 := Nat.pow_pos hp1
  have hA : p * (1 + n * p) + 5 ≤ 2 * (n * p ^ 2) := by
    have h1 : p * (1 + n * p) = p + n * p ^ 2 := by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm p n, Nat.mul_assoc, ← hp2]
    have h2 : p ≤ p ^ 2 := by rw [hp2]; exact Nat.le_mul_of_pos_left p hp1
    have h5p : 5 ≤ p ^ 2 := by rw [hp2]; exact Nat.le_trans (by omega : 5 ≤ p) (Nat.le_mul_of_pos_right p hp1)
    have h2np : 2 * p ^ 2 ≤ n * p ^ 2 := Nat.mul_le_mul_right _ (by omega)
    omega
  have hB : n * p + (p * (1 + n * p) + 5) ≤ 3 * (n * p ^ 2) := by
    have : n * p ≤ n * p ^ 2 := Nat.mul_le_mul_left n (by rw [hp2]; exact Nat.le_mul_of_pos_left p hp1)
    omega
  have hC : p * (n * p + (p * (1 + n * p) + 5)) + 1 ≤ 4 * (n * p ^ 3) := by
    have h1 : p * (n * p + (p * (1 + n * p) + 5)) ≤ 3 * (n * p ^ 3) := by
      calc p * (n * p + (p * (1 + n * p) + 5))
          ≤ p * (3 * (n * p ^ 2)) := Nat.mul_le_mul_left p hB
        _ = 3 * (n * p ^ 3) := by rw [hp3]; ac_rfl
    have h2 : 1 ≤ n * p ^ 3 := Nat.mul_pos (by omega) h1p3
    omega
  have hD : n * p ^ 2 + (p * (n * p + (p * (1 + n * p) + 5)) + 1) + 3 ≤ n * p ^ 4 := by
    have h1 : n * p ^ 2 ≤ n * p ^ 3 := Nat.mul_le_mul_left n (bar_pow_le (W := W) (show 2 ≤ 3 by omega))
    have h2 : 3 ≤ n * p ^ 3 := Nat.le_trans (by omega : 3 ≤ n) (Nat.le_mul_of_pos_right n h1p3)
    have h3 : 6 * (n * p ^ 3) ≤ n * p ^ 4 := by
      rw [hp4, ← Nat.mul_assoc n, Nat.mul_comm n p, Nat.mul_assoc p]
      exact Nat.mul_le_mul_right (n * p ^ 3) (by omega)
    omega
  have hUsum : n * p ^ 2 * U + (p * (n * p + (p * (1 + n * p) + 5)) + 1) * U + U + 1 * U + U ≤ n * p ^ 4 * U := by
    have hre : ∀ a b : Nat, a * U + b * U + U + 1 * U + U = (a + b + 3) * U := fun a b => by
      rw [Nat.one_mul, Nat.add_mul (a + b) 3 U, Nat.add_mul a b U]; omega
    rw [hre]; exact Nat.mul_le_mul_right U hD
  have hlin_bound : n * p ^ 2 * U + (p * (n * p + (p * (1 + n * p) + 5)) + 1) * U +
      ruleCost Mtop + 1 * U + ruleCost Mtop ≤
      n * p ^ 2 * U + (p * (n * p + (p * (1 + n * p) + 5)) + 1) * U + U + 1 * U + U :=
    Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left hrc_Mtop _) _) hrc_Mtop
  exact Nat.le_trans hlin_bound hUsum

/-- Uniform cost unit for CRT reconstruction over `L` primes and bit-size bound `M`. -/
def crtReconBase (W L M S₀ : Nat) : Nat :=
  let M1 := mulSz W M
  let B1 := sumBound W L M1
  let M2 := addSz W (mulSz W (mulSz W (addSz W B1)))
  let B2 := sumBound W L M2
  S₀ + sumMoveCost W L M2 + barStep W (barSz W (barSz W (barSz W (addSz W (addSz W B2)))))

/-- Algebraic per-term decomposition for CRT reconstruction modulo `p`:
- If `c % p = 1`, `X * c = X + (X * (c / p)) * p`.
- If `p ∣ c`, `X * c = 0 + (X * (c / p)) * p`. -/
private theorem frege_crtTerm_decomp {W Mtop U p c : Nat} {Γ : BForm} (X : BVec W)
    (hΓ : Γ.bSize ≤ Mtop) (hX : X.maxSz Mtop) (hM : 1 ≤ Mtop) (hcW : c < 2 ^ W)
    (hU : barStep W (barSz W Mtop) ≤ U) :
    (c % p = 1 → FVecEq Γ (mulVecW X (constVec W c))
      (addVecW X (mulVecW (mulVecW X (constVec W (c / p))) (constVec W p))) ((W + 16) ^ 8 * U)) ∧
    (p ∣ c → FVecEq Γ (mulVecW X (constVec W c))
      (addVecW (zeroVec W) (mulVecW (mulVecW X (constVec W (c / p))) (constVec W p)))
      ((W + 16) ^ 8 * U)) := by
  let Mt := barSz W Mtop
  have hM_Mt : Mtop ≤ Mt := (le_barSz W Mtop).1
  have hM1_Mt : mulSz W Mtop ≤ Mt := mulSz_le_barSz W Mtop
  have hM2_Mt : mulSz W (mulSz W Mtop) ≤ Mt := by
    dsimp only [Mt, barSz]
    exact Nat.le_trans (mulSz_mono (mulSz_mono (Nat.le_trans (le_addSz W Mtop).1 (le_addSz W _).1)))
      (le_mulSz W _).1
  have hMa1_Mt : addSz W (mulSz W Mtop) ≤ Mt := by
    dsimp only [Mt, barSz]
    exact Nat.le_trans (addSz_le_mulSz W _)
      (Nat.le_trans (mulSz_mono (mulSz_mono (Nat.le_trans (le_addSz W Mtop).1 (le_addSz W _).1))) (le_mulSz W _).1)
  have hMa2_Mt : addSz W (mulSz W (mulSz W Mtop)) ≤ Mt := by
    dsimp only [Mt, barSz]
    exact Nat.le_trans (addSz_le_mulSz W _)
      (mulSz_mono (mulSz_mono (mulSz_mono (Nat.le_trans (le_addSz W Mtop).1 (le_addSz W _).1))))
  have hMt1 : 1 ≤ Mt := Nat.le_trans hM hM_Mt
  have hΓt : Γ.bSize ≤ Mt := Nat.le_trans hΓ hM_Mt
  have hXt : X.maxSz Mt := maxSz_mono hX hM_Mt
  have h1t : (constVec W 1).maxSz Mt := maxSz_mono (maxSz_constVec W 1) hMt1
  have h0t : (zeroVec W).maxSz Mt := maxSz_mono (maxSz_zeroVec W) hMt1
  have hct : (constVec W c).maxSz Mt := maxSz_mono (maxSz_constVec W c) hMt1
  have hqt : (constVec W (c / p)).maxSz Mt := maxSz_mono (maxSz_constVec W (c / p)) hMt1
  have hpt : (constVec W p).maxSz Mt := maxSz_mono (maxSz_constVec W p) hMt1
  have hXc : (mulVecW X (constVec W c)).maxSz Mt :=
    maxSz_mono (maxSz_mulVecW_simple hX (maxSz_mono (maxSz_constVec W c) hM)) hM1_Mt
  have hqp : (mulVecW (constVec W (c / p)) (constVec W p)).maxSz Mt :=
    maxSz_mono (maxSz_mulVecW_simple (maxSz_mono (maxSz_constVec W _) hM)
      (maxSz_mono (maxSz_constVec W _) hM)) hM1_Mt
  have hXqp : (mulVecW (mulVecW X (constVec W (c / p))) (constVec W p)).maxSz Mt :=
    maxSz_mono (maxSz_mulVecW_simple (maxSz_mulVecW_simple hX (maxSz_mono (maxSz_constVec W _) hM))
      (maxSz_mono (maxSz_constVec W _) (le_mulSz W Mtop).2.2)) hM2_Mt
  have hX_qp : (mulVecW X (mulVecW (constVec W (c / p)) (constVec W p))).maxSz Mt :=
    maxSz_mono (maxSz_mulVecW_simple (maxSz_mono hX (le_mulSz W Mtop).1)
      (maxSz_mulVecW_simple (maxSz_mono (maxSz_constVec W _) hM) (maxSz_mono (maxSz_constVec W _) hM))) hM2_Mt
  have hmul_qp : FVecEq Γ (mulVecW (constVec W (c / p)) (constVec W p)) (constVec W ((c / p) * p)) (1 * U) := by
    rw [Nat.one_mul]
    have h0 := frege_mulVecW_constVec (W := W) (M := Mtop) hΓ hM (c / p) p
    have hlt : (c / p) * p < 2 ^ W := Nat.lt_of_le_of_lt (Nat.div_mul_le_self c p) hcW
    rw [Nat.mod_eq_of_lt hlt] at h0
    exact fveceq_mono h0 (Nat.le_trans (constCost_le_barStep (Nat.le_trans hM1_Mt (le_barSz W Mt).1)) hU)
  refine ⟨fun hmod => ?_, fun hdvd => ?_⟩
  · have hc_eq : 1 + (c / p) * p = c := by have := Nat.div_add_mod c p; rw [Nat.mul_comm p (c / p)] at this; omega
    have hadd_c : FVecEq Γ (addVecW (constVec W 1) (constVec W ((c / p) * p))) (constVec W c) (1 * U) := by
      rw [Nat.one_mul]
      have h0 := frege_addVecW_constVec (W := W) (M := Mtop) hΓ hM 1 ((c / p) * p)
      rw [hc_eq, Nat.mod_eq_of_lt hcW] at h0
      exact fveceq_mono h0 (Nat.le_trans (constCost_le_barStep
        (Nat.le_trans (Nat.le_trans (addSz_le_mulSz W Mtop) hM1_Mt) (le_barSz W Mt).1)) hU)
    have h1qp : (addVecW (constVec W 1) (mulVecW (constVec W (c / p)) (constVec W p))).maxSz Mt :=
      maxSz_mono (maxSz_addVecW_simple (maxSz_mono (maxSz_constVec W 1) (le_mulSz W Mtop).2.2)
        (maxSz_mulVecW_simple (maxSz_mono (maxSz_constVec W _) hM) (maxSz_mono (maxSz_constVec W _) hM))) hMa1_Mt
    have h1c_sz : (addVecW (constVec W 1) (constVec W ((c / p) * p))).maxSz Mt :=
      maxSz_mono (maxSz_addVecW_simple (maxSz_mono (maxSz_constVec W 1) hM)
        (maxSz_mono (maxSz_constVec W _) hM)) (Nat.le_trans (addSz_le_mulSz W Mtop) hM1_Mt)
    have hc_decomp := fveceq_symm_top hΓt h1qp hct hU
      (fveceq_trans_top hΓt h1qp h1c_sz hct hU
        (fveceq_add_cong_top hΓt h1t h1t hqp (maxSz_mono (maxSz_constVec W _) hMt1) hU
          (fveceq_refl_top _ hΓt h1t hU) hmul_qp) hadd_c)
    have hX1qp : (mulVecW X (addVecW (constVec W 1) (mulVecW (constVec W (c / p)) (constVec W p)))).maxSz Mt := by
      have h1 : (addVecW (constVec W 1) (mulVecW (constVec W (c / p)) (constVec W p))).maxSz
          (addSz W (mulSz W Mtop)) :=
        maxSz_addVecW_simple (maxSz_mono (maxSz_constVec W 1) (le_mulSz W Mtop).2.2)
          (maxSz_mulVecW_simple (maxSz_mono (maxSz_constVec W _) hM) (maxSz_mono (maxSz_constVec W _) hM))
      have h2 := maxSz_mulVecW_simple (maxSz_mono hX (Nat.le_trans (le_mulSz W Mtop).1 (le_addSz W _).1)) h1
      have h3 : mulSz W (addSz W (mulSz W Mtop)) ≤ Mt := by
        dsimp only [Mt, barSz]
        exact Nat.le_trans (mulSz_mono (addSz_le_mulSz W _))
          (mulSz_mono (mulSz_mono (mulSz_mono (Nat.le_trans (le_addSz W Mtop).1 (le_addSz W _).1))))
      exact maxSz_mono h2 h3
    have hX1 : (mulVecW X (constVec W 1)).maxSz Mt :=
      maxSz_mono (maxSz_mulVecW_simple hX (maxSz_mono (maxSz_constVec W 1) hM)) hM1_Mt
    have hA1 : (addVecW (mulVecW X (constVec W 1))
        (mulVecW X (mulVecW (constVec W (c / p)) (constVec W p)))).maxSz Mt :=
      maxSz_mono (maxSz_addVecW_simple (maxSz_mono (maxSz_mulVecW_simple hX (maxSz_mono (maxSz_constVec W 1) hM))
        (le_mulSz W _).1)
        (maxSz_mulVecW_simple (maxSz_mono hX (le_mulSz W Mtop).1)
          (maxSz_mulVecW_simple (maxSz_mono (maxSz_constVec W _) hM) (maxSz_mono (maxSz_constVec W _) hM)))) hMa2_Mt
    have hA2 : (addVecW X (mulVecW (mulVecW X (constVec W (c / p))) (constVec W p))).maxSz Mt :=
      maxSz_mono (maxSz_addVecW_simple (maxSz_mono hX (Nat.le_trans (le_mulSz W Mtop).1 (le_mulSz W _).1))
        (maxSz_mulVecW_simple (maxSz_mulVecW_simple hX (maxSz_mono (maxSz_constVec W _) hM))
          (maxSz_mono (maxSz_constVec W _) (le_mulSz W Mtop).2.2))) hMa2_Mt
    have s1 := fveceq_mul_cong_top hΓt hXt hXt hct h1qp hMt1 hU (fveceq_refl_top X hΓt hXt hU) hc_decomp
    have s2 := fveceq_distribR_top hΓt hXt h1t hqp hMt1 hU
    have s3 := fveceq_add_cong_top hΓt hX1 hXt hX_qp hXqp hU (fveceq_mul_oneR_top hΓt hXt hMt1 hU)
      (fveceq_symm_top hΓt hXqp hX_qp hU (fveceq_mul_assoc_top hΓt hXt hqt hpt hMt1 hU))
    have s123 := fveceq_trans_top hΓt hXc hA1 hA2 hU (fveceq_trans_top hΓt hXc hX1qp hA1 hU s1 s2) s3
    refine fveceq_mono s123 (Nat.mul_le_mul_right U ?_)
    have h1 : 16 * (W + 16) ^ 4 ≤ (W + 16) ^ 8 := Nat.le_trans (bar_16_mul_pow W 4) (bar_pow_le (by omega))
    have h2 : (W + 16) ^ 4 = (W + 16) ^ 3 * (W + 16) := by rw [Nat.pow_succ]
    have h3 : (W + 16) ^ 3 * (1 + ((W + 16) * (1 + 1) + 1 + 1 + 1 + 1)) =
        2 * (W + 16) ^ 4 + 5 * (W + 16) ^ 3 := by
      have ha : 1 + ((W + 16) * (1 + 1) + 1 + 1 + 1 + 1) = 2 * (W + 16) + 5 := by
        rw [show (1 : Nat) + 1 = 2 from rfl, Nat.mul_comm (W + 16) 2]; omega
      rw [ha, Nat.mul_add, Nat.mul_left_comm ((W + 16) ^ 3) 2, ← h2, Nat.mul_comm ((W + 16) ^ 3) 5]
    have h4 : (W + 16) ≤ (W + 16) ^ 4 := by simpa [Nat.pow_one] using bar_pow_le (W := W) (show 1 ≤ 4 by omega)
    have h5 : (W + 16) ^ 3 ≤ (W + 16) ^ 4 := bar_pow_le (by omega)
    have h6 : 1 ≤ (W + 16) ^ 4 := Nat.pow_pos (by omega)
    have h7 : (W + 16) * (1 + (1 + 1)) = 3 * (W + 16) := by rw [Nat.mul_comm]
    omega
  · have hc_eq : (c / p) * p = c := Nat.div_mul_cancel hdvd
    rw [hc_eq] at hmul_qp
    have s1 := fveceq_mul_cong_top hΓt hXt hXt hct hqp hMt1 hU (fveceq_refl_top X hΓt hXt hU)
      (fveceq_symm_top hΓt hqp hct hU hmul_qp)
    have s2 := fveceq_symm_top hΓt hXqp hX_qp hU (fveceq_mul_assoc_top hΓt hXt hqt hpt hMt1 hU)
    have h0Xqp : (addVecW (zeroVec W) (mulVecW (mulVecW X (constVec W (c / p))) (constVec W p))).maxSz Mt :=
      maxSz_mono (maxSz_addVecW_simple (maxSz_mono (maxSz_zeroVec W) (le_mulSz W (mulSz W Mtop)).2.2)
        (maxSz_mulVecW_simple (maxSz_mulVecW_simple hX (maxSz_mono (maxSz_constVec W _) hM))
          (maxSz_mono (maxSz_constVec W _) (le_mulSz W Mtop).2.2))) hMa2_Mt
    have s3 := fveceq_symm_top hΓt h0Xqp hXqp hU (fveceq_add_zeroL_top hΓt hXqp hMt1 hU)
    have s123 := fveceq_trans_top hΓt hXc hXqp h0Xqp hU (fveceq_trans_top hΓt hXc hX_qp hXqp hU s1 s2) s3
    refine fveceq_mono s123 (Nat.mul_le_mul_right U ?_)
    have h1 : 16 * (W + 16) ^ 3 ≤ (W + 16) ^ 8 := Nat.le_trans (bar_16_mul_pow W 3) (bar_pow_le (by omega))
    have h2 : 1 ≤ (W + 16) ^ 3 := Nat.pow_pos (by omega)
    have h3 : (W + 16) ^ 3 * (1 + (1 + 1)) = 3 * (W + 16) ^ 3 := by rw [Nat.mul_comm]
    omega

/-- Opaque-unit core of `frege_crtReconstruct_spec`. -/
private def frege_crtReconstruct_spec_core {W M K_r K_P K_M S₀ U : Nat} {Γ : BForm}
    (ps : List Nat) (rs : List (BVec W))
    (hΓ : Γ.bSize ≤ M) (hM : 1 ≤ M) (hrs : ∀ X ∈ rs, X.maxSz M)
    (hpr : ∀ p ∈ ps, IsPrime p) (hnd : ps.Nodup)
    (hP_KP : prodList ps < 2 ^ K_P) (hKP_KM : K_r + K_P + ps.length ≤ K_M)
    (hP_KM : prodList ps < 2 ^ K_M) (hKMW : 4 * K_M + 8 ≤ W)
    (hzr : ∀ X ∈ rs, ZeroAbove Γ X K_r S₀)
    (hU : crtReconBase W ps.length M S₀ ≤ U) :
    let X := crtReconstruct W K_M ps rs
    let M_Q := barSz W (barSz W (crtReconSz W ps.length M))
    PProd (PProd (FDerives Γ (ltVec X (constVec W (prodList ps))) ((W + 16) ^ 46 * (ps.length + 4) * U))
                 (ZeroAbove Γ X K_P ((W + 16) ^ 47 * (ps.length + 4) * U)))
          (∀ i (hi : i < ps.length),
            FModEq Γ ps[i] (K_M + K_P + 2) M_Q X (rs.getD i (zeroVec W))
              ((W + 16) ^ 67 * (ps.length + 4) * U)) := by
  let L := ps.length
  let P := prodList ps
  let M1 := mulSz W M
  let B1 := sumBound W L M1
  let M2 := addSz W (mulSz W (mulSz W (addSz W B1)))
  let B2 := sumBound W L M2
  let B2t := addSz W (addSz W B2)
  let M_rec := crtReconSz W L M
  let M_Q := barSz W (barSz W M_rec)
  have hP_pos : 1 ≤ P := prodList_pos ps (fun p hp => by have := (hpr p hp).1; omega)
  have hP_W : P < 2 ^ W := Nat.lt_of_lt_of_le hP_KM (two_pow_le_two_pow (by omega))
  have hM_M1 : M ≤ M1 := (le_mulSz W M).1
  have hM1_1 : 1 ≤ M1 := (le_mulSz W M).2.2
  have hM1_B1 : M1 ≤ B1 := le_sumBound W L M1
  have hB1_1 : 1 ≤ B1 := Nat.le_trans hM1_1 hM1_B1
  have hM_B1 : M ≤ B1 := Nat.le_trans hM_M1 hM1_B1
  have hB1_rec : B1 ≤ M_rec := Nat.le_trans (le_mulSz W B1).1 (Nat.le_trans (le_mulSz W _).1 (le_addSz W _).1)
  have hM_rec : M ≤ M_rec := Nat.le_trans hM_B1 hB1_rec
  have hrec1 : 1 ≤ M_rec := Nat.le_trans hM hM_rec
  have hrec_M2 : M_rec ≤ M2 := addSz_mono (mulSz_mono (mulSz_mono (le_addSz W B1).1))
  have hB1_M2 : B1 ≤ M2 := Nat.le_trans hB1_rec hrec_M2
  have hM1_M2 : M1 ≤ M2 := Nat.le_trans hM1_B1 hB1_M2
  have hM_M2 : M ≤ M2 := Nat.le_trans hM_M1 hM1_M2
  have hM2_B2 : M2 ≤ B2 := le_sumBound W L M2
  have hB2_t : B2 ≤ B2t := Nat.le_trans (le_addSz W B2).1 (le_addSz W _).1
  have hM2_t : M2 ≤ B2t := Nat.le_trans hM2_B2 hB2_t
  have hrec_t : M_rec ≤ B2t := Nat.le_trans hrec_M2 hM2_t
  have hM_t : M ≤ B2t := Nat.le_trans hM_M2 hM2_t
  have hB2t_1 : 1 ≤ B2t := Nat.le_trans hM hM_t
  have hS0_U : S₀ ≤ U := Nat.le_trans (Nat.le_trans (Nat.le_add_right S₀ _) (Nat.le_add_right _ _)) hU
  have hmc_U : sumMoveCost W L M2 ≤ U :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_left _ S₀) (Nat.le_add_right _ _)) hU
  have hbar3_U : barStep W (barSz W (barSz W (barSz W B2t))) ≤ U := Nat.le_trans (Nat.le_add_left _ _) hU
  have hbar_M : barStep W M ≤ U :=
    Nat.le_trans (barStep_mono (Nat.le_trans hM_t (le_barSz3 W B2t))) hbar3_U
  have hbar_bM : barStep W (barSz W M) ≤ U :=
    Nat.le_trans (barStep_mono (barSz_mono
      (Nat.le_trans hM_t (Nat.le_trans (le_barSz W _).1 (le_barSz W _).1)))) hbar3_U
  have hrc_M : ruleCost M ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans hM_t
      (Nat.le_trans (le_barSz3 W B2t) (Nat.le_trans (le_barSz W _).1 (le_addSz W _).1)))) hbar3_U
  have hbar_B1 : barStep W (barSz W (mulSz W (mulSz W B1))) ≤ U :=
    Nat.le_trans (barStep_mono (barSz_mono (Nat.le_trans (le_addSz W _).1
      (Nat.le_trans hrec_t (Nat.le_trans (le_barSz W _).1 (le_barSz W _).1))))) hbar3_U
  have hbar_B2t : barStep W B2t ≤ U := Nat.le_trans (barStep_mono (le_barSz3 W B2t)) hbar3_U
  have hrc7_rec : ruleCost7 (orderBound W M_rec) ≤ U :=
    Nat.le_trans (ruleCost7_orderBound_le_barStep (Nat.le_trans hrec_t
      (Nat.le_trans (le_barSz3 W B2t) (Nat.le_trans (le_barSz W _).1 (le_addSz W _).1)))) hbar3_U
  have hrs_getD : ∀ j : Nat, (rs.getD j (zeroVec W)).maxSz M := fun j => by
    if hj : j < rs.length then
      simp only [List.getD, List.getElem?_eq_getElem hj, Option.getD_some]; exact hrs _ (List.getElem_mem hj)
    else
      have hge : rs.length ≤ j := by omega
      simp only [List.getD, List.getElem?_eq_none hge, Option.getD_none]; exact maxSz_mono (maxSz_zeroVec W) hM
  have hzr_getD : ∀ j : Nat, ZeroAbove Γ (rs.getD j (zeroVec W)) K_r U := fun j => by
    if hj : j < rs.length then
      simp only [List.getD, List.getElem?_eq_getElem hj, Option.getD_some]
      exact zeroAbove_mono (hzr _ (List.getElem_mem hj)) (Nat.le_refl K_r) hS0_U
    else
      have hge : rs.length ≤ j := by omega
      simp only [List.getD, List.getElem?_eq_none hge, Option.getD_none]
      exact zeroAbove_mono (zeroAbove_zeroVec hΓ) (Nat.zero_le K_r) hrc_M
  have hss_M2_U : sumStep W L M2 ≤ U := by
    have h1 : sumStep W L M2 ≤ sumMoveCost W L M2 := by
      dsimp only [sumMoveCost]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by omega))
    exact Nat.le_trans h1 hmc_U
  have hz_weighted : ∀ (f : Nat → Nat), (∀ j < L, f j < 2 ^ K_P) →
      let terms := List.ofFn fun j : Fin L => mulVecW (rs.getD j.1 (zeroVec W)) (constVec W (f j.1))
      ZeroAbove Γ (sumVecsW terms) (K_r + K_P + L) ((W + 16) ^ 9 * (L + 4) * U) := by
    intro f hf terms
    have hlen_t : terms.length = L := List.length_ofFn
    have hts : ∀ X ∈ terms, X.maxSz M1 := fun X hX => by
      rcases List.mem_ofFn.mp hX with ⟨j, rfl⟩
      exact maxSz_mulVecW_simple (hrs_getD j.1) (maxSz_mono (maxSz_constVec W _) hM)
    have htz : ∀ X ∈ terms, ZeroAbove Γ X (K_r + K_P) ((W + 16) ^ 5 * U) := fun X hX => by
      rcases List.mem_ofFn.mp hX with ⟨j, rfl⟩
      have h1 := zeroAbove_mulVecW_u hΓ (hrs_getD j.1) (maxSz_mono (maxSz_constVec W _) hM) hM hbar_M
        (zeroAbove_mono (hzr_getD j.1) (Nat.le_refl _) (by rw [Nat.one_mul]; exact Nat.le_refl _))
        (zeroAbove_mono (zeroAbove_constVec hΓ (f j.1) K_P (hf j.1 j.2)) (Nat.le_refl _)
          (by rw [Nat.one_mul]; exact hrc_M))
      refine zeroAbove_mono h1 (Nat.le_refl _) (Nat.mul_le_mul_right U ?_)
      have h16 : 16 * (W + 16) ^ 4 ≤ (W + 16) ^ 5 := bar_16_mul_pow W 4
      have h4 : 1 ≤ (W + 16) ^ 4 := Nat.pow_pos (by omega); omega
    have hz_s := zeroAbove_sumVecsW terms (Nat.le_trans hΓ hM_M1) hM1_1 hts htz
    rw [hlen_t] at hz_s
    refine zeroAbove_mono hz_s (Nat.le_refl _) ?_
    have hss : sumStep W L M1 ≤ U := Nat.le_trans (sumStep_mono (Nat.le_refl L) hM1_M2) hss_M2_U
    have hbar2 : barStep W (addSz W (addSz W B1)) ≤ U :=
      Nat.le_trans (barStep_mono (Nat.le_trans (addSz_mono (addSz_mono hB1_M2))
        (Nat.le_trans (addSz_mono (addSz_mono hM2_B2)) (le_barSz3 W B2t)))) hbar3_U
    have hin : (W + 16) ^ 5 * U + sumStep W L M1 + barStep W (addSz W (addSz W B1)) ≤ 3 * (W + 16) ^ 5 * U := by
      have hU5 : U ≤ (W + 16) ^ 5 * U := Nat.le_mul_of_pos_left U (Nat.pow_pos (by omega))
      have h3 : ∀ x : Nat, x + x + x = 3 * x := fun _ => by omega
      have hle := Nat.add_le_add (Nat.add_le_add (Nat.le_refl ((W + 16) ^ 5 * U)) (Nat.le_trans hss hU5))
        (Nat.le_trans hbar2 hU5)
      rw [h3, ← Nat.mul_assoc 3] at hle; exact hle
    calc (W + 16) ^ 3 * (L + 1) * ((W + 16) ^ 5 * U + sumStep W L M1 + barStep W (addSz W (addSz W B1)))
        ≤ (W + 16) ^ 3 * (L + 4) * (3 * (W + 16) ^ 5 * U) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hin
      _ = 3 * (W + 16) ^ 8 * ((L + 4) * U) := by
          rw [show (8 : Nat) = 3 + 5 from rfl, Nat.pow_add]; ac_rfl
      _ ≤ (W + 16) ^ 9 * ((L + 4) * U) := small_mul_pow_le (by omega)
      _ = (W + 16) ^ 9 * (L + 4) * U := (Nat.mul_assoc _ _ _).symm
  let S_all := sumVecsW (crtTerms W ps rs)
  let X := crtReconstruct W K_M ps rs
  have hS_sz : S_all.maxSz B1 := maxSz_crtSum ps rs hM hrs
  have hX_sz : X.maxSz M_rec := maxSz_crtReconstruct K_M ps rs hM hrs
  have hz_S : ZeroAbove Γ S_all K_M ((W + 16) ^ 9 * (L + 4) * U) :=
    zeroAbove_mono (hz_weighted (crtCoeff ps) (fun j hj => Nat.lt_trans (crtCoeff_spec hpr hnd hj).1 hP_KP))
      hKP_KM (Nat.le_refl _)
  have hdiv_U : divConstUnit W B1 ((W + 16) ^ 9 * (L + 4) * U) ≤ (W + 16) ^ 10 * (L + 4) * U := by
    dsimp only [divConstUnit]
    have hU9 : U ≤ (W + 16) ^ 9 * (L + 4) * U :=
      Nat.le_mul_of_pos_left U (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega))
    have h2 : (W + 16) ^ 9 * (L + 4) * U + barStep W (barSz W (mulSz W (mulSz W B1))) ≤
        2 * (W + 16) ^ 9 * ((L + 4) * U) := by
      rw [Nat.mul_assoc 2, Nat.two_mul, ← Nat.mul_assoc ((W + 16) ^ 9)]
      exact Nat.add_le_add_left (Nat.le_trans hbar_B1 hU9) _
    exact Nat.le_trans h2 (by rw [Nat.mul_assoc ((W + 16) ^ 10)]; exact small_mul_pow_le (by omega))
  have hdiv := frege_divConst_spec (M := B1) (Nat.le_trans hΓ hM_B1) hS_sz hB1_1 hP_pos hP_KM hKMW hz_S
  have hrem := fmodeq_of_remConst (M := B1) (Nat.le_trans hΓ hM_B1) hS_sz hB1_1 hP_pos hP_KM hKMW hz_S
  have hlt_X : FDerives Γ (ltVec X (constVec W P)) ((W + 16) ^ 46 * (L + 4) * U) :=
    hdiv.2.2.1.mono (by
      refine Nat.le_trans (Nat.mul_le_mul_left _ hdiv_U) ?_
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_add]; exact Nat.le_refl _)
  have hz_X : ZeroAbove Γ X K_P ((W + 16) ^ 47 * (L + 4) * U) := by
    refine zeroAbove_mono (zeroAbove_of_lt_constVec_strict (M := M_rec)
      (Nat.le_trans hΓ hM_rec) hX_sz hrec1 hP_KP (by omega : K_P ≤ W) hlt_X) (Nat.le_refl K_P) ?_
    have hW1 : (W + 1) * ruleCost7 (orderBound W M_rec) ≤ (W + 16) ^ 46 * (L + 4) * U := by
      have h1 : W + 1 ≤ (W + 16) ^ 46 := Nat.le_trans (show W + 1 ≤ W + 16 by omega)
        (by simpa [Nat.pow_one] using bar_pow_le (W := W) (show 1 ≤ 46 by omega))
      exact Nat.le_trans (Nat.mul_le_mul h1 hrc7_rec)
        (Nat.mul_le_mul_right U (Nat.le_mul_of_pos_right _ (by omega)))
    have h2 : (W + 16) ^ 46 * (L + 4) * U + (W + 1) * ruleCost7 (orderBound W M_rec) ≤
        2 * (W + 16) ^ 46 * ((L + 4) * U) := by
      rw [Nat.mul_assoc 2, Nat.two_mul, ← Nat.mul_assoc ((W + 16) ^ 46)]; exact Nat.add_le_add_left hW1 _
    exact Nat.le_trans h2 (by rw [Nat.mul_assoc ((W + 16) ^ 47)]; exact small_mul_pow_le (by omega))
  refine ⟨⟨hlt_X, hz_X⟩, fun i hi => ?_⟩
  let p := ps[i]
  let ri := rs.getD i (zeroVec W)
  have hpi : IsPrime p := hpr p (List.getElem_mem hi)
  have hp2 : 2 ≤ p := hpi.1
  have hp_dvd : p ∣ P := dvd_prodList_of_mem (List.getElem_mem hi)
  have hPdiv_KP : P / p < 2 ^ K_P := Nat.lt_of_le_of_lt (Nat.div_le_self P p) hP_KP
  -- Step 1: `X ≡ S_all (mod p)` via `fmodeq_symm_u` + `fmodeq_of_dvd`:
  let U' := (L + 4) * U
  have hU_U' : U ≤ U' := Nat.le_mul_of_pos_left U (by omega)
  have hrem_U' : FModEq Γ P (K_M + 1) M_rec S_all X ((W + 16) ^ 48 * U') :=
    fmodeq_mono hrem (Nat.le_refl _) (Nat.le_trans (le_mulSz W _).1 (le_addSz W _).1) (by
      refine Nat.le_trans (Nat.mul_le_mul_left _ hdiv_U) ?_
      dsimp only [U']
      rw [← Nat.mul_assoc ((W + 16) ^ 38), ← Nat.mul_assoc ((W + 16) ^ 38), ← Nat.pow_add,
          Nat.mul_assoc ((W + 16) ^ 48)]; exact Nat.le_refl _)
  have hrc_add_rec : ruleCost (addSz W (mulSz W M_rec)) ≤ U' :=
    Nat.le_trans (ruleCost_le_barStep (addSz_mono (Nat.le_trans (mulSz_mono hrec_t)
      (Nat.le_trans (mulSz_le_barSz W B2t)
        (Nat.le_trans (le_barSz W _).1 (Nat.le_trans (le_barSz W _).1 (le_barSz W _).1))))))
      (Nat.le_trans hbar3_U hU_U')
  have hX_S_P : FModEq Γ P (K_M + 1) M_rec X S_all ((W + 16) ^ 49 * U') :=
    fmodeq_symm_u (M := M_rec) (Nat.le_trans hΓ hM_rec) (maxSz_mono hS_sz hB1_rec) hX_sz hrec1 hrc_add_rec hrem_U'
  have hbar_brec : barStep W (barSz W M_rec) ≤ U' :=
    Nat.le_trans (barStep_mono (barSz_mono (Nat.le_trans hrec_t (Nat.le_trans (le_barSz W _).1 (le_barSz W _).1))))
      (Nat.le_trans hbar3_U hU_U')
  have h1_mod : FModEq Γ p (K_M + 1 + K_P) (mulSz W M_rec) X S_all ((W + 16) ^ 58 * U') :=
    fmodeq_mono (fmodeq_of_dvd (M := M_rec) (Nat.le_trans hΓ hM_rec) hX_sz (maxSz_mono hS_sz hB1_rec)
      hrec1 hp_dvd hPdiv_KP hP_W hX_S_P) (Nat.le_refl _) (Nat.le_refl _)
      (pow_mul_add_U_le (a := 49) (b := 8) hbar_brec)
  -- Step 2: `S_all = ri + (sumVecsW quotList) * p` via `remList` + `quotList`!
  let remList : List (BVec W) := List.ofFn fun j : Fin L => if j.1 = i then ri else zeroVec W
  let quotList : List (BVec W) :=
    List.ofFn fun j : Fin L => mulVecW (rs.getD j.1 (zeroVec W)) (constVec W (crtCoeff ps j.1 / p))
  let quotMul : List (BVec W) := quotList.map (fun Q => mulVecW Q (constVec W p))
  let decompList : List (BVec W) := List.zipWith addVecW remList quotMul
  have hrem_len : remList.length = L := List.length_ofFn
  have hquot_len : quotList.length = L := List.length_ofFn
  have hqmul_len : quotMul.length = L := by simp [quotMul, hquot_len]
  have hdec_len : decompList.length = L := by simp [decompList, hrem_len, hqmul_len]
  have hrem_sz : ∀ Y ∈ remList, Y.maxSz M := fun Y hY => by
    rcases List.mem_ofFn.mp hY with ⟨j, rfl⟩
    split; exact hrs_getD i; exact maxSz_mono (maxSz_zeroVec W) hM
  have hquot_sz : ∀ Y ∈ quotList, Y.maxSz M1 := fun Y hY => by
    rcases List.mem_ofFn.mp hY with ⟨j, rfl⟩
    exact maxSz_mulVecW_simple (hrs_getD j.1) (maxSz_mono (maxSz_constVec W _) hM)
  have hqmul_sz : ∀ Y ∈ quotMul, Y.maxSz (mulSz W M1) := fun Y hY => by
    rcases List.mem_map.mp hY with ⟨Q, hQ, rfl⟩
    exact maxSz_mulVecW_simple (hquot_sz Q hQ) (maxSz_mono (maxSz_constVec W p) hM1_1)
  have hM1m_M2 : mulSz W M1 ≤ M2 :=
    Nat.le_trans (mulSz_mono hM1_B1) (Nat.le_trans (le_mulSz W _).1
      (Nat.le_trans (mulSz_mono (mulSz_mono (le_addSz W B1).1)) (le_addSz W _).1))
  have hct_sz : ∀ Y ∈ crtTerms W ps rs, Y.maxSz (addSz W (mulSz W M1)) := fun Y hY => by
    rcases List.mem_ofFn.mp hY with ⟨j, rfl⟩
    exact maxSz_mono (maxSz_mulVecW_simple (hrs_getD j.1) (maxSz_mono (maxSz_constVec W _) hM))
      (Nat.le_trans (le_mulSz W M1).1 (le_addSz W _).1)
  have hdec_sz : ∀ Y ∈ decompList, Y.maxSz (addSz W (mulSz W M1)) := fun Y hY => by
    rcases List.mem_iff_getElem.mp hY with ⟨k, hk, rfl⟩
    have hkL : k < L := by rw [hdec_len] at hk; exact hk
    rw [List.getElem_zipWith]
    exact maxSz_addVecW_simple
      (maxSz_mono (hrem_sz _ (List.getElem_mem (by omega))) (Nat.le_trans hM_M1 (le_mulSz W M1).1))
      (hqmul_sz _ (List.getElem_mem (by omega)))
  have haM1_M2 : addSz W (mulSz W M1) ≤ M2 :=
    addSz_mono (Nat.le_trans (mulSz_mono hM1_B1)
      (Nat.le_trans (le_mulSz W _).1 (mulSz_mono (mulSz_mono (le_addSz W B1).1))))
  have hcong : FVecEq Γ S_all (sumVecsW decompList) ((W + 16) ^ 11 * U') := by
    have h1 := frege_sumVecsW_cong (M := addSz W (mulSz W M1)) (S := (W + 16) ^ 8 * U)
      (le_addSz W _).2 (Nat.le_trans hΓ (Nat.le_trans hM_M1 (Nat.le_trans (le_mulSz W M1).1 (le_addSz W _).1)))
      (crtTerms W ps rs) decompList (by dsimp only [crtTerms]; simp [hdec_len, L]) hct_sz hdec_sz
      (fun j hj1 hj2 => by
        have hjL : j < L := by dsimp only [crtTerms] at hj1; simp at hj1; exact hj1
        have hsp := crtCoeff_spec hpr hnd hjL
        have hdc := frege_crtTerm_decomp (Mtop := M) (p := p) (c := crtCoeff ps j) (rs.getD j (zeroVec W))
          hΓ (hrs_getD j) hM (Nat.lt_trans hsp.1 hP_W) hbar_bM
        simp only [crtTerms, decompList, remList, quotMul, quotList, List.getElem_zipWith,
          List.getElem_ofFn, List.getElem_map]
        if hji : j = i then
          subst hji; simp only [↓reduceIte]; exact hdc.1 hsp.2.1
        else
          simp only [hji, ↓reduceIte]; exact hdc.2 (hsp.2.2 i hi (Ne.symm hji)))
    have hct_len : (crtTerms W ps rs).length = L := List.length_ofFn
    rw [hct_len] at h1
    refine fveceq_mono h1 ?_
    have hmc1 : sumMoveCost W L (addSz W (mulSz W M1)) ≤ U := by
      have hle : sumMoveCost W L (addSz W (mulSz W M1)) ≤ sumMoveCost W L M2 := by
        dsimp only [sumMoveCost]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add (sumStep_mono (Nat.le_refl L) haM1_M2)
          (vecStep_mono (addSz_mono (sumBound_mono (Nat.le_refl L) haM1_M2))))
      exact Nat.le_trans hle hmc_U
    have hin : (W + 12) ^ 2 * ((W + 16) ^ 8 * U) + (10 * W + 144) * sumMoveCost W L (addSz W (mulSz W M1)) ≤
        (W + 16) ^ 11 * U := by
      have h1a : (W + 12) ^ 2 * ((W + 16) ^ 8 * U) ≤ (W + 16) ^ 10 * U := by
        rw [← Nat.mul_assoc]
        refine Nat.mul_le_mul_right U ?_
        rw [show (10 : Nat) = 2 + 8 from rfl, Nat.pow_add]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
      have h1b : 10 * W + 144 ≤ 10 * (W + 16) ^ 10 := by
        have h16 : W + 16 ≤ (W + 16) ^ 10 := by simpa [Nat.pow_one] using bar_pow_le (W := W) (show 1 ≤ 10 by omega)
        omega
      have h2 := Nat.add_le_add h1a (Nat.mul_le_mul h1b hmc1)
      have h11 : 11 * (W + 16) ^ 10 ≤ (W + 16) ^ 11 :=
        Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 11 ≤ 16)) (bar_16_mul_pow W 10)
      have hre : (W + 16) ^ 10 * U + 10 * (W + 16) ^ 10 * U = 11 * (W + 16) ^ 10 * U := by
        have h11' : ∀ x : Nat, x * U + 10 * x * U = 11 * x * U := fun x => by
          rw [← Nat.add_mul]; exact congrArg (· * U) (by omega)
        exact h11' ((W + 16) ^ 10)
      rw [hre] at h2; exact Nat.le_trans h2 (Nat.mul_le_mul_right U h11)
    calc (L + 4) * ((W + 12) ^ 2 * ((W + 16) ^ 8 * U) + (10 * W + 144) * sumMoveCost W L (addSz W (mulSz W M1)))
        ≤ (L + 4) * ((W + 16) ^ 11 * U) := Nat.mul_le_mul_left (L + 4) hin
      _ = (W + 16) ^ 11 * U' := by dsimp only [U']; ac_rfl
  have hzip : FVecEq Γ (sumVecsW decompList) (addVecW (sumVecsW remList) (sumVecsW quotMul)) ((W + 16) ^ 5 * U') := by
    have h1 := frege_sumVecsW_zipAdd (M := mulSz W M1) (le_mulSz W M1).2.2
      (Nat.le_trans hΓ (Nat.le_trans hM_M1 (le_mulSz W M1).1)) remList quotMul (by rw [hrem_len, hqmul_len])
      (fun Y hY => maxSz_mono (hrem_sz Y hY) (Nat.le_trans hM_M1 (le_mulSz W M1).1)) hqmul_sz
    rw [hrem_len] at h1
    refine fveceq_mono h1 ?_
    have hss : sumStep W L (addSz W (mulSz W M1)) ≤ U := Nat.le_trans (sumStep_mono (Nat.le_refl L) haM1_M2) hss_M2_U
    have hvs : vecStep W (addSz W (addSz W (sumBound W L (addSz W (mulSz W M1))))) ≤ U :=
      Nat.le_trans (vecStep_mono (addSz_mono (addSz_mono (sumBound_mono (Nat.le_refl L) haM1_M2))))
        (Nat.le_trans (vecStep_le_barStep (Nat.le_trans (le_barSz3 W B2t)
          (Nat.le_trans (le_barSz W _).1 (le_addSz W _).1))) hbar3_U)
    have hsum : sumStep W L (addSz W (mulSz W M1)) +
        vecStep W (addSz W (addSz W (sumBound W L (addSz W (mulSz W M1))))) ≤ 2 * U := by
      rw [Nat.two_mul]; exact Nat.add_le_add hss hvs
    have h2L : 2 * L + 6 ≤ 2 * (L + 4) := by omega
    have h32 : 32 * (W + 16) ^ 3 ≤ (W + 16) ^ 5 :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 32 ≤ 16 * 16))
        (by rw [Nat.mul_assoc]; exact Nat.le_trans (Nat.mul_le_mul_left 16 (bar_16_mul_pow W 3)) (bar_16_mul_pow W 4))
    calc (2 * L + 6) * (8 * (W + 16) ^ 3) * (sumStep W L (addSz W (mulSz W M1)) +
            vecStep W (addSz W (addSz W (sumBound W L (addSz W (mulSz W M1))))))
        ≤ (2 * (L + 4)) * (8 * (W + 16) ^ 3) * (2 * U) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ h2L) hsum
      _ = (32 * (W + 16) ^ 3) * U' := by
          dsimp only [U']; rw [show (32 : Nat) = 2 * 8 * 2 from rfl]; ac_rfl
      _ ≤ (W + 16) ^ 5 * U' := Nat.mul_le_mul_right U' h32
  have hsingle : FVecEq Γ (sumVecsW remList) ri ((W + 16) ^ 4 * U') := by
    have hmc0 : sumMoveCost W L M ≤ U := by
      have h1 : sumMoveCost W L M ≤ sumMoveCost W L M2 := by
        dsimp only [sumMoveCost]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add (sumStep_mono (Nat.le_refl L) hM_M2)
          (vecStep_mono (addSz_mono (sumBound_mono (Nat.le_refl L) hM_M2))))
      exact Nat.le_trans h1 hmc_U
    have hbar0 : barStep W (addSz W (sumBound W L M)) ≤ U :=
      Nat.le_trans (barStep_mono (Nat.le_trans (addSz_mono (sumBound_mono (Nat.le_refl L) hM_M2))
        (Nat.le_trans (le_addSz W _).1 (le_barSz3 W B2t)))) hbar3_U
    have h1 := frege_sumVecsW_single remList i (by rw [hrem_len]; exact hi) hM hΓ hrem_sz
      (fun j hj hne => by simp only [remList, List.getElem_ofFn, hne, ↓reduceIte])
      (by rw [hrem_len]; exact hmc0) (by rw [hrem_len]; exact hbar0)
    simp only [remList, List.getElem_ofFn, ↓reduceIte, hrem_len] at h1
    exact fveceq_mono h1 (Nat.le_of_eq (by dsimp only [U']; ac_rfl))
  have hdist : FVecEq Γ (sumVecsW quotMul) (mulVecW (sumVecsW quotList) (constVec W p)) ((W + 16) ^ 7 * U') := by
    have h1 := frege_mulVecW_sumVecsW_left (M := M1) hM1_1 (Nat.le_trans hΓ hM_M1) quotList (constVec W p)
      hquot_sz (maxSz_mono (maxSz_constVec W p) hM1_1)
    rw [hquot_len] at h1
    have hms : mulStep W (addSz W B1) ≤ U :=
      Nat.le_trans (mulStep_le_barStep (Nat.le_trans (le_mulSz W (addSz W B1)).1
        (Nat.le_trans (le_mulSz W _).1 (Nat.le_trans (le_addSz W _).1
          (Nat.le_trans hM2_t (Nat.le_trans (le_barSz3 W B2t) (le_barSz W _).1)))))) hbar3_U
    have hss : sumStep W L (mulSz W M1) ≤ U := Nat.le_trans (sumStep_mono (Nat.le_refl L) hM1m_M2) hss_M2_U
    have hvs : vecStep W (addSz W (addSz W (sumBound W L (mulSz W (addSz W B1))))) ≤ U :=
      Nat.le_trans (vecStep_mono (addSz_mono (addSz_mono (sumBound_mono (Nat.le_refl L)
        (Nat.le_trans (le_mulSz W _).1 (le_addSz W _).1)))))
        (Nat.le_trans (vecStep_le_barStep (Nat.le_trans (le_barSz3 W B2t)
          (Nat.le_trans (le_barSz W _).1 (le_addSz W _).1))) hbar3_U)
    have h3U : mulStep W (addSz W B1) + sumStep W L (mulSz W M1) +
        vecStep W (addSz W (addSz W (sumBound W L (mulSz W (addSz W B1))))) ≤ 3 * U := by
      have h3 : ∀ x : Nat, x + x + x = 3 * x := fun _ => by omega
      have hle := Nat.add_le_add (Nat.add_le_add hms hss) hvs; rw [h3] at hle; exact hle
    have hsym := fveceq_symm_top (M := B2t) (Nat.le_trans hΓ hM_t)
      (maxSz_mono (maxSz_mulVecW_simple (maxSz_sumVecsW_le_sumBound (L := L) hM1_1 (by omega) hquot_sz)
        (maxSz_mono (maxSz_constVec W p) hB1_1))
        (Nat.le_trans (mulSz_mono (le_addSz W B1).1)
          (Nat.le_trans (le_mulSz W _).1 (Nat.le_trans (le_addSz W _).1 hM2_t))))
      (maxSz_mono (maxSz_sumVecsW_le_sumBound (L := L) (le_mulSz W M1).2.2 (by rw [hqmul_len]; omega) hqmul_sz)
        (Nat.le_trans (sumBound_mono (Nat.le_refl L) hM1m_M2) hB2_t))
      (Nat.le_trans hbar_B2t hU_U')
      (fveceq_mono h1 (by
        have h2L : 2 * L + 6 ≤ 2 * (L + 4) := by omega
        have h24 : 24 * (W + 16) ^ 4 ≤ (W + 16) ^ 6 :=
          Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 24 ≤ 16 * 16))
            (by
              rw [Nat.mul_assoc]
              exact Nat.le_trans (Nat.mul_le_mul_left 16 (bar_16_mul_pow W 4)) (bar_16_mul_pow W 5))
        calc (2 * L + 6) * (4 * (W + 16) ^ 4) * (mulStep W (addSz W B1) + sumStep W L (mulSz W M1) +
                vecStep W (addSz W (addSz W (sumBound W L (mulSz W (addSz W B1))))))
            ≤ (2 * (L + 4)) * (4 * (W + 16) ^ 4) * (3 * U) :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ h2L) h3U
          _ = (24 * (W + 16) ^ 4) * U' := by
              dsimp only [U']; rw [show (24 : Nat) = 2 * 4 * 3 from rfl]; ac_rfl
          _ ≤ (W + 16) ^ 6 * U' := Nat.mul_le_mul_right U' h24))
    refine fveceq_mono hsym (Nat.mul_le_mul_right U' ?_)
    have h16 : 16 * (W + 16) ^ 6 ≤ (W + 16) ^ 7 := bar_16_mul_pow W 6
    have h1p : 1 ≤ (W + 16) ^ 6 := Nat.pow_pos (by omega); omega
  -- Combine `hcong`, `hzip`, `hsingle`, `hdist` into `S_all = ri + (sumVecsW quotList) * p`:
  have hQsum_sz : (sumVecsW quotList).maxSz B1 := maxSz_sumVecsW_le_sumBound hM1_1 (by omega) hquot_sz
  have hQsum_p_sz : (mulVecW (sumVecsW quotList) (constVec W p)).maxSz M2 :=
    maxSz_mono (maxSz_mulVecW_simple hQsum_sz (maxSz_mono (maxSz_constVec W p) hB1_1))
      (Nat.le_trans (mulSz_mono (le_addSz W B1).1) (Nat.le_trans (le_mulSz W _).1 (le_addSz W _).1))
  have hS_t : S_all.maxSz B2t := maxSz_mono hS_sz (Nat.le_trans hB1_M2 hM2_t)
  have hdec_t : (sumVecsW decompList).maxSz B2t :=
    maxSz_mono (maxSz_sumVecsW_le_sumBound (le_addSz W _).2 (by rw [hdec_len]; omega) hdec_sz)
      (Nat.le_trans (sumBound_mono (Nat.le_refl L) haM1_M2) hB2_t)
  have hrem_sum_t : (sumVecsW remList).maxSz B2 :=
    maxSz_mono (maxSz_sumVecsW_le_sumBound hM (by omega) hrem_sz) (sumBound_mono (Nat.le_refl L) hM_M2)
  have hqmul_sum_t : (sumVecsW quotMul).maxSz B2 :=
    maxSz_mono (maxSz_sumVecsW_le_sumBound (le_mulSz W M1).2.2 (by rw [hqmul_len]; omega) hqmul_sz)
      (sumBound_mono (Nat.le_refl L) hM1m_M2)
  have hadd_mid : (addVecW (sumVecsW remList) (sumVecsW quotMul)).maxSz B2t :=
    maxSz_mono (maxSz_addVecW_simple hrem_sum_t hqmul_sum_t) (le_addSz W _).1
  have hri_Qp_t : (addVecW ri (mulVecW (sumVecsW quotList) (constVec W p))).maxSz B2t :=
    maxSz_mono (maxSz_addVecW_simple (maxSz_mono (hrs_getD i) hM_M2) hQsum_p_sz)
      (Nat.le_trans (addSz_mono hM2_B2) (le_addSz W _).1)
  have hS_eq_riQp : FVecEq Γ S_all (addVecW ri (mulVecW (sumVecsW quotList) (constVec W p))) ((W + 16) ^ 12 * U') := by
    have s1 := fveceq_trans_top (M := B2t) (Nat.le_trans hΓ hM_t) hS_t hdec_t hadd_mid
      (Nat.le_trans hbar_B2t hU_U') hcong hzip
    have s2 := fveceq_add_cong_top (M := B2t) (Nat.le_trans hΓ hM_t)
      (maxSz_mono hrem_sum_t hB2_t) (maxSz_mono (hrs_getD i) hM_t)
      (maxSz_mono hqmul_sum_t hB2_t) (maxSz_mono hQsum_p_sz hM2_t)
      (Nat.le_trans hbar_B2t hU_U') hsingle hdist
    have s12 := fveceq_trans_top (M := B2t) (Nat.le_trans hΓ hM_t) hS_t hadd_mid hri_Qp_t
      (Nat.le_trans hbar_B2t hU_U') s1 s2
    refine fveceq_mono s12 (Nat.mul_le_mul_right U' ?_)
    have h4_11 : (W + 16) ^ 4 ≤ (W + 16) ^ 11 := bar_pow_le (by omega)
    have h5_11 : (W + 16) ^ 5 ≤ (W + 16) ^ 11 := bar_pow_le (by omega)
    have h7_11 : (W + 16) ^ 7 ≤ (W + 16) ^ 11 := bar_pow_le (by omega)
    have h8_11 : (W + 16) ^ 8 ≤ (W + 16) ^ 11 := bar_pow_le (by omega)
    have h1_11 : 1 ≤ (W + 16) ^ 11 := Nat.pow_pos (by omega)
    have h16 : 16 * (W + 16) ^ 11 ≤ (W + 16) ^ 12 := bar_16_mul_pow W 11
    have hmul : (W + 16) * ((W + 16) ^ 4 + (W + 16) ^ 7) ≤ 2 * (W + 16) ^ 8 := by
      have ha : (W + 16) ^ 4 + (W + 16) ^ 7 ≤ 2 * (W + 16) ^ 7 := by
        have : (W + 16) ^ 4 ≤ (W + 16) ^ 7 := bar_pow_le (by omega); omega
      calc (W + 16) * ((W + 16) ^ 4 + (W + 16) ^ 7)
          ≤ (W + 16) * (2 * (W + 16) ^ 7) := Nat.mul_le_mul_left _ ha
        _ = 2 * ((W + 16) ^ 7 * (W + 16)) := by ac_rfl
        _ = 2 * (W + 16) ^ 8 := by rw [← Nat.pow_succ]
    omega
  have hS0p : FVecEq Γ (addVecW S_all (mulVecW (zeroVec W) (constVec W p))) S_all ((W + 16) ^ 2 * U') := by
    have h0p : (mulVecW (zeroVec W) (constVec W p)).maxSz B2t :=
      maxSz_mono (maxSz_mulVecW_simple (maxSz_mono (maxSz_zeroVec W) hM) (maxSz_mono (maxSz_constVec W p) hM))
        (Nat.le_trans hM1_M2 hM2_t)
    have hS0p_t : (addVecW S_all (mulVecW (zeroVec W) (constVec W p))).maxSz B2t :=
      maxSz_mono (maxSz_addVecW_simple (maxSz_mono hS_sz hB1_M2)
        (maxSz_mono (maxSz_mulVecW_simple (maxSz_mono (maxSz_zeroVec W) hM)
          (maxSz_mono (maxSz_constVec W p) hM)) hM1_M2))
        (Nat.le_trans (addSz_mono hM2_B2) (le_addSz W _).1)
    have hS0_t : (addVecW S_all (zeroVec W)).maxSz B2t :=
      maxSz_mono (maxSz_addVecW_simple (maxSz_mono hS_sz hB1_M2) (maxSz_mono (maxSz_zeroVec W) (Nat.le_trans hM hM_M2)))
        (Nat.le_trans (addSz_mono hM2_B2) (le_addSz W _).1)
    have s1 := fveceq_add_cong_top (M := B2t) (Nat.le_trans hΓ hM_t) hS_t hS_t h0p (maxSz_mono (maxSz_zeroVec W) hB2t_1)
      (Nat.le_trans hbar_B2t hU_U') (fveceq_refl_top S_all (Nat.le_trans hΓ hM_t) hS_t (Nat.le_trans hbar_B2t hU_U'))
      (fveceq_mul_zeroL_top (Nat.le_trans hΓ hM_t) (maxSz_mono (maxSz_constVec W p) hB2t_1) hB2t_1
        (Nat.le_trans hbar_B2t hU_U'))
    have s2 := fveceq_add_zeroR_top (Nat.le_trans hΓ hM_t) hS_t hB2t_1 (Nat.le_trans hbar_B2t hU_U')
    refine fveceq_mono (fveceq_trans_top (M := B2t) (Nat.le_trans hΓ hM_t) hS0p_t hS0_t hS_t
      (Nat.le_trans hbar_B2t hU_U') s1 s2) (Nat.mul_le_mul_right U' ?_)
    have h16 : 16 * (W + 16) ≤ (W + 16) ^ 2 := by simpa [Nat.pow_one] using bar_16_mul_pow W 1
    have h2m : (W + 16) * (1 + 1) = 2 * (W + 16) := by rw [Nat.mul_comm]
    omega
  have hS_ri_eq : FVecEq Γ (addVecW S_all (mulVecW (zeroVec W) (constVec W p)))
      (addVecW ri (mulVecW (sumVecsW quotList) (constVec W p))) ((W + 16) ^ 13 * U') := by
    have hS0p_t : (addVecW S_all (mulVecW (zeroVec W) (constVec W p))).maxSz B2t :=
      maxSz_mono (maxSz_addVecW_simple (maxSz_mono hS_sz hB1_M2)
        (maxSz_mono (maxSz_mulVecW_simple (maxSz_mono (maxSz_zeroVec W) hM)
          (maxSz_mono (maxSz_constVec W p) hM)) hM1_M2))
        (Nat.le_trans (addSz_mono hM2_B2) (le_addSz W _).1)
    refine fveceq_mono (fveceq_trans_top (M := B2t) (Nat.le_trans hΓ hM_t) hS0p_t hS_t hri_Qp_t
      (Nat.le_trans hbar_B2t hU_U') hS0p hS_eq_riQp) (Nat.mul_le_mul_right U' ?_)
    have h2_12 : (W + 16) ^ 2 ≤ (W + 16) ^ 12 := bar_pow_le (by omega)
    have h1_12 : 1 ≤ (W + 16) ^ 12 := Nat.pow_pos (by omega)
    have h16 : 16 * (W + 16) ^ 12 ≤ (W + 16) ^ 13 := bar_16_mul_pow W 12; omega
  have hz_Qsum : ZeroAbove Γ (sumVecsW quotList) (K_M + 1 + K_P) ((W + 16) ^ 13 * U') := by
    have hcost : (W + 16) ^ 9 * (L + 4) * U ≤ (W + 16) ^ 13 * U' := by
      dsimp only [U']; rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right U (Nat.mul_le_mul_right (L + 4) (bar_pow_le (by omega)))
    exact zeroAbove_mono (hz_weighted (fun j => crtCoeff ps j / p)
      (fun j hj => Nat.lt_of_le_of_lt (Nat.div_le_self _ p) (Nat.lt_trans (crtCoeff_spec hpr hnd hj).1 hP_KP)))
      (by omega : K_r + K_P + L ≤ K_M + 1 + K_P) hcost
  have h2_mod : FModEq Γ p (K_M + 1 + K_P) (mulSz W M_rec) S_all ri ((W + 16) ^ 13 * U') :=
    ⟨zeroVec W, sumVecsW quotList,
      maxSz_mono (maxSz_zeroVec W) (le_mulSz W M_rec).2.2,
      maxSz_mono hQsum_sz (Nat.le_trans hB1_rec (le_mulSz W M_rec).1),
      zeroAbove_mono (zeroAbove_zeroVec hΓ) (Nat.zero_le (K_M + 1 + K_P))
        (Nat.le_trans hrc_M (Nat.le_trans hU_U' (Nat.le_mul_of_pos_left U' (Nat.pow_pos (by omega))))),
      hz_Qsum, hS_ri_eq⟩
  have hbar_mrec : barStep W (mulSz W (addSz W (mulSz W M_rec))) ≤ U' :=
    Nat.le_trans (barStep_mono (Nat.le_trans (mulSz_mono (addSz_mono (mulSz_mono hrec_t)))
      (Nat.le_trans (mulSz_mono (addSz_le_mulSz W _))
        (Nat.le_trans (le_mulSz W _).1 (Nat.le_trans (mulSz4_le_barSz2 W B2t) (le_barSz W _).1)))))
      (Nat.le_trans hbar3_U hU_U')
  have hcomb := fmodeq_trans_u (M := mulSz W M_rec) (Nat.le_trans hΓ (Nat.le_trans hM_rec (le_mulSz W M_rec).1))
    (maxSz_mono hX_sz (le_mulSz W M_rec).1)
    (maxSz_mono hS_sz (Nat.le_trans hB1_rec (le_mulSz W M_rec).1))
    (maxSz_mono (hrs_getD i) (Nat.le_trans hM_rec (le_mulSz W M_rec).1))
    (le_mulSz W M_rec).2.2 hbar_mrec h1_mod h2_mod
  have hfin_cost : (W + 16) ^ (max 58 13 + 9) * U' ≤ (W + 16) ^ 67 * (L + 4) * U := by
    dsimp only [U']; rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right U (Nat.mul_le_mul_right (L + 4) (bar_pow_le (by omega)))
  exact fmodeq_mono hcomb (by omega : K_M + 1 + K_P + 1 ≤ K_M + K_P + 2)
    (Nat.le_trans (addSz_le_mulSz W _) (Nat.le_trans (mulSz_mono (mulSz_le_barSz W M_rec)) (mulSz_le_barSz W _)))
    hfin_cost

/-- Full Lagrange CRT reconstruction theorem in polynomial-size Frege:
`crtReconstruct W K_M ps rs` is strictly below `prodList ps`, zero above `K_P`, and satisfies
`FModEq Γ ps[i] (K_M + K_P + 2) ... (crtReconstruct W K_M ps rs) (rs.getD i (zeroVec W))` for every `i < ps.length`. -/
def frege_crtReconstruct_spec {W M K_r K_P K_M S₀ : Nat} {Γ : BForm}
    (ps : List Nat) (rs : List (BVec W))
    (hΓ : Γ.bSize ≤ M) (hM : 1 ≤ M) (hrs : ∀ X ∈ rs, X.maxSz M)
    (hpr : ∀ p ∈ ps, IsPrime p) (hnd : ps.Nodup)
    (hP_KP : prodList ps < 2 ^ K_P) (hKP_KM : K_r + K_P + ps.length ≤ K_M)
    (hP_KM : prodList ps < 2 ^ K_M) (hKMW : 4 * K_M + 8 ≤ W)
    (hzr : ∀ X ∈ rs, ZeroAbove Γ X K_r S₀) :
    let X := crtReconstruct W K_M ps rs
    let M_Q := barSz W (barSz W (crtReconSz W ps.length M))
    let U := crtReconBase W ps.length M S₀
    PProd (PProd (FDerives Γ (ltVec X (constVec W (prodList ps))) ((W + 16) ^ 46 * (ps.length + 4) * U))
                 (ZeroAbove Γ X K_P ((W + 16) ^ 47 * (ps.length + 4) * U)))
          (∀ i (hi : i < ps.length),
            FModEq Γ ps[i] (K_M + K_P + 2) M_Q X (rs.getD i (zeroVec W))
              ((W + 16) ^ 67 * (ps.length + 4) * U)) :=
  frege_crtReconstruct_spec_core ps rs hΓ hM hrs hpr hnd hP_KP hKP_KM hP_KM hKMW hzr (Nat.le_refl _)

end PNP.BonetPitassiRazCRTRecon
